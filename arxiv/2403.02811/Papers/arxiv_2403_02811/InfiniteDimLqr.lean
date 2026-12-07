module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edoardo Caldarelli, Antoine Chatalic, Adrià
   Colomé, Cesare Molinari, Carlos Ocampo-Martinez, Carme Torras, Lorenzo Rosasco, "Linear
   quadratic control of nonlinear systems with Koopman operator learning and the Nyström
   method", arXiv:2403.02811, https://arxiv.org/abs/2403.02811v4, DOI:
   https://doi.org/10.1016/j.automatica.2025.112302. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_02811.LqrObjective

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.UniformSpace.Cauchy
import TauCeti.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.Normed.Operator.Basic

/-!
# Infinite-Dimensional Koopman LQR Existence, Uniqueness, Stability, and Optimality

Formalizes the infinite-dimensional linear-quadratic regulator problem (`Section 4`,
,
)
and standing system-theoretic hypotheses (`Section 5.1`, ,
, ) of Caldarelli, Chatalic, Colomé, Molinari,
Ocampo-Martinez, Torras, and Rosasco, *Linear quadratic control of nonlinear systems with Koopman
operator learning and the Nyström method* (`arXiv:2403.02811`), together with the cited
Hager–Horowitz (1976) discrete-time infinite-dimensional Riccati existence, uniqueness, closed-loop
exponential stability, and open- and closed-loop optimality theorems under standard Lean axioms.

## Main declarations

- `IsStabilizable`, `IsDetectable`, `isDetectable_of_smul_one_le`,
  `isDetectable_of_gelfandRadius_lt_one`: operator stabilizability and detectability predicates.
- `exists_counterexample_detectability_nonstrict`: genuine-carrier counterexample showing that
  allowing `b ≥ 1` or `d = 0` in detectability breaks DARE uniqueness and closed-loop stability.
- `controlHessian_smul`, `riccatiGain_smul`, `riccatiOp_smul`, `dare_rescaling_one_le`:
  positive scalar rescaling invariance of the Riccati gain and DARE.
- `tendsto_zero_of_summable_openLoop_stageCost`,
  `gelfandRadius_closedLoop_lt_one_of_isDetectable`, `eq_of_isDetectable_dare`:
  asymptotic state decay from summable stage cost, closed-loop exponential stability, and
  uniqueness of positive semidefinite DARE solutions under detectability.
- `lqrTrajectory`, `isMinOn_lqrObjective_riccatiGain`, `lqrObjective_riccatiGain_le_tsum_openLoop`,
  `isMinOn_openLoop_tsum_riccatiGain`, `existsUnique_dare_of_stabilizable_detectable`:
  global optimality over stabilizing feedback gains and open-loop control sequences, and Vigier
  strong-operator-topology existence and uniqueness of the DARE solution.

## Source correspondence

*  (`document.tex`, lines 586–594):
  `Papers.arxiv_2403_02811.KoopmanLQR.IsStabilizable`.
*  (`document.tex`, lines 596–607):
  `Papers.arxiv_2403_02811.KoopmanLQR.IsDetectable`.
*  (`document.tex`, lines 611–618):
  `Papers.arxiv_2403_02811.KoopmanLQR.riccatiGain_smul`,
  `Papers.arxiv_2403_02811.KoopmanLQR.riccatiOp_smul`,
  `Papers.arxiv_2403_02811.KoopmanLQR.dare_rescaling_one_le`.
* ,
   (`document.tex`, lines 496–527):
  `Papers.arxiv_2403_02811.KoopmanLQR.gelfandRadius_closedLoop_lt_one_of_isDetectable`,
  `Papers.arxiv_2403_02811.KoopmanLQR.eq_of_isDetectable_dare`,
  `Papers.arxiv_2403_02811.KoopmanLQR.isMinOn_lqrObjective_riccatiGain`,
  `Papers.arxiv_2403_02811.KoopmanLQR.isMinOn_openLoop_tsum_riccatiGain`,
  `Papers.arxiv_2403_02811.KoopmanLQR.existsUnique_dare_of_stabilizable_detectable`.

## Formalization Notes

1. **Strict inequalities `0 ≤ b < 1` and `d > 0` in  (`document.tex`,
   lines 600–606)**: the display writes $\exists t, s, b, d \ge 0$ without $b < 1$ and $d > 0$
   (contrast Hager and Horowitz 1976, p. 299). On `H₁ = U = EuclideanSpace ℝ (Fin 1)` with
   `A = 2 • 1`, `B = 1`, `Q = 0`, `R = 1`, the system is stabilizable and satisfies the relaxed
   implication both for `(b, d) = (1/2, 0)` and for `(b, d) = (3, 1)`, yet `riccatiOp A B Q R P = P`
   admits two distinct positive semidefinite solutions `P₀ = 0` and `P₁ = 3 • 1`, with unstable
   closed loop `gelfandRadius (A + B ∘L riccatiGain A B R P₀) = 2 > 1`
   (`exists_counterexample_detectability_nonstrict`).
-/

public section
noncomputable section

open Filter Topology
open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2403_02811.KoopmanLQR

section LocalPositiveHelpers

private lemma nonneg_of_pos_smul_one_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {T : E →L[ℝ] E} {μ : ℝ} (hμ : 0 ≤ μ)
    (hT : μ • (1 : E →L[ℝ] E) ≤ T) : 0 ≤ T :=
  (ContinuousLinearMap.nonneg_iff_isPositive.mpr
    (ContinuousLinearMap.isPositive_one.smul_of_nonneg hμ)).trans hT

private lemma isSelfAdjoint_of_nonneg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {T : E →L[ℝ] E} (hT : 0 ≤ T) :
    IsSelfAdjoint T :=
  (ContinuousLinearMap.nonneg_iff_isPositive.mp hT).isSelfAdjoint

private lemma isSelfAdjoint_of_pos_smul_one_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {T : E →L[ℝ] E} {μ : ℝ} (hμ : 0 ≤ μ)
    (hT : μ • (1 : E →L[ℝ] E) ≤ T) : IsSelfAdjoint T :=
  isSelfAdjoint_of_nonneg (nonneg_of_pos_smul_one_le hμ hT)

private lemma mul_norm_sq_le_inner_of_smul_one_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {T : E →L[ℝ] E} {μ : ℝ}
    (hT : μ • (1 : E →L[ℝ] E) ≤ T) (x : E) :
    μ * ‖x‖ ^ 2 ≤ ⟪x, T x⟫_ℝ := by
  have hdiff := (ContinuousLinearMap.nonneg_iff_isPositive.mp
    (sub_nonneg.mpr hT)).inner_nonneg_right x
  rw [sub_apply, smul_apply, one_apply_eq_self, inner_sub_right, inner_smul_right,
    real_inner_self_eq_norm_sq] at hdiff
  linarith

private lemma inner_apply_le_opNorm_mul_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (T : E →L[ℝ] E) (x : E) : ⟪x, T x⟫_ℝ ≤ ‖T‖ * ‖x‖ ^ 2 :=
  (real_inner_le_norm _ _).trans <|
    (mul_le_mul_of_nonneg_left (T.le_opNorm x) (norm_nonneg x)).trans_eq (by ring)

end LocalPositiveHelpers

/-! ### Stabilizability, Detectability, and Non-Strictness Counterexample -/

section StabilizabilityDetectability

/-- Discrete-time exponential stabilizability of `(A, B)`: existence of a bounded linear state
feedback gain `M : H₁ →L[ℝ] U` with closed-loop spectral radius `gelfandRadius (A + B ∘L M) < 1`. -/
def IsStabilizable {H₁ U : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    (A : H₁ →L[ℝ] H₁) (B : U →L[ℝ] H₁) : Prop :=
  ∃ M : H₁ →L[ℝ] U, gelfandRadius (A + B ∘L M) < 1

/-- Definitional characterization of `KoopmanLQR.IsStabilizable`. -/
theorem isStabilizable_def {H₁ U : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    (A : H₁ →L[ℝ] H₁) (B : U →L[ℝ] H₁) :
    IsStabilizable A B ↔ ∃ M : H₁ →L[ℝ] U, gelfandRadius (A + B ∘L M) < 1 :=
  Iff.rfl

/-- Discrete-time detectability of `(A, Q)` in the sense of Hager–Horowitz: there exist horizons
`t, s : ℕ` and constants `0 ≤ b < 1`, `0 < d` such that every state `z` satisfying
`b * ‖z‖ ≤ ‖(A ^ t) z‖` has finite-horizon observability energy at least `d * ⟪z, z⟫_ℝ`. -/
def IsDetectable {H₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    (A Q : H₁ →L[ℝ] H₁) : Prop :=
  ∃ (t s : ℕ) (b d : ℝ), 0 ≤ b ∧ b < 1 ∧ 0 < d ∧
    ∀ z : H₁, b * ‖z‖ ≤ ‖(A ^ t) z‖ →
      d * ⟪z, z⟫_ℝ ≤
        ⟪z, (∑ i ∈ Finset.range (s + 1), (A.adjoint ^ i) ∘L Q ∘L (A ^ i)) z⟫_ℝ

/-- Definitional characterization of `KoopmanLQR.IsDetectable`. -/
theorem isDetectable_def {H₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [CompleteSpace H₁] (A Q : H₁ →L[ℝ] H₁) :
    IsDetectable A Q ↔
      ∃ (t s : ℕ) (b d : ℝ), 0 ≤ b ∧ b < 1 ∧ 0 < d ∧
        ∀ z : H₁, b * ‖z‖ ≤ ‖(A ^ t) z‖ →
          d * ⟪z, z⟫_ℝ ≤
            ⟪z, (∑ i ∈ Finset.range (s + 1), (A.adjoint ^ i) ∘L Q ∘L (A ^ i)) z⟫_ℝ :=
  Iff.rfl

/-- Coercive state cost `d • 1 ≤ Q` (`0 < d`) implies `IsDetectable A Q` for every `A`. -/
theorem isDetectable_of_smul_one_le {H₁ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [CompleteSpace H₁] (A : H₁ →L[ℝ] H₁) {Q : H₁ →L[ℝ] H₁} {d : ℝ}
    (hd : 0 < d) (hQ : d • (1 : H₁ →L[ℝ] H₁) ≤ Q) :
    IsDetectable A Q := by
  rw [isDetectable_def]
  refine ⟨1, 0, 0, d, le_rfl, zero_lt_one, hd, fun z _ ↦ ?_⟩
  simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero,
    ContinuousLinearMap.comp_apply, one_apply_eq_self]
  have hle := mul_norm_sq_le_inner_of_smul_one_le hQ z
  rwa [real_inner_self_eq_norm_sq]

/-- Open-loop exponential stability `gelfandRadius A < 1` implies `IsDetectable A Q` for every `Q`.
-/
theorem isDetectable_of_gelfandRadius_lt_one {H₁ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [CompleteSpace H₁] {A : H₁ →L[ℝ] H₁} (hA : gelfandRadius A < 1)
    (Q : H₁ →L[ℝ] H₁) :
    IsDetectable A Q := by
  rw [isDetectable_def]
  set r : ℝ := (gelfandRadius A + 1) / 2
  have hr_gt : gelfandRadius A < r := by dsimp [r]; linarith
  have hr0 : 0 ≤ r := (gelfandRadius_nonneg A).trans hr_gt.le
  have hr1 : r < 1 := by dsimp [r]; linarith
  obtain ⟨C, _, hC⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt A hr_gt
  have hlim : Tendsto (fun n : ℕ ↦ C * r ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul C
  obtain ⟨t, ht⟩ := (hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists
  have hAt : ‖A ^ t‖ < 1 := (hC t).trans_lt (ht.trans (by norm_num))
  refine ⟨t, 0, (‖A ^ t‖ + 1) / 2, 1, by positivity, by linarith, zero_lt_one, fun z hz ↦ ?_⟩
  have hle : ‖(A ^ t) z‖ ≤ ‖A ^ t‖ * ‖z‖ := (A ^ t).le_opNorm z
  have hz0 : ‖z‖ ≤ 0 := by nlinarith
  have hz_eq : z = 0 := norm_eq_zero.mp (le_antisymm hz0 (norm_nonneg z))
  simp [hz_eq]

/-- Genuine-carrier counterexample on `EuclideanSpace ℝ (Fin 1)` demonstrating that relaxing
`0 < d` to `0 ≤ d` or `b < 1` to `0 ≤ b` in `IsDetectable` allows multiple positive semidefinite
DARE solutions and an unstable closed-loop operator. -/
theorem exists_counterexample_detectability_nonstrict :
    let H₁ := EuclideanSpace ℝ (Fin 1)
    let A : H₁ →L[ℝ] H₁ := (2 : ℝ) • 1
    let B : H₁ →L[ℝ] H₁ := 1
    let Q : H₁ →L[ℝ] H₁ := 0
    let R : H₁ →L[ℝ] H₁ := 1
    let P₀ : H₁ →L[ℝ] H₁ := 0
    let P₁ : H₁ →L[ℝ] H₁ := (3 : ℝ) • 1
    IsStabilizable A B ∧
      (∃ (t s : ℕ) (b d : ℝ), 0 ≤ b ∧ b < 1 ∧ 0 ≤ d ∧
        ∀ z : H₁, b * ‖z‖ ≤ ‖(A ^ t) z‖ →
          d * ⟪z, z⟫_ℝ ≤
            ⟪z, (∑ i ∈ Finset.range (s + 1), (A.adjoint ^ i) ∘L Q ∘L (A ^ i)) z⟫_ℝ) ∧
      (∃ (t s : ℕ) (b d : ℝ), 0 ≤ b ∧ 0 < d ∧
        ∀ z : H₁, b * ‖z‖ ≤ ‖(A ^ t) z‖ →
          d * ⟪z, z⟫_ℝ ≤
            ⟪z, (∑ i ∈ Finset.range (s + 1), (A.adjoint ^ i) ∘L Q ∘L (A ^ i)) z⟫_ℝ) ∧
      0 ≤ P₀ ∧ 0 ≤ P₁ ∧ P₀ ≠ P₁ ∧
      riccatiOp A B Q R P₀ = P₀ ∧ riccatiOp A B Q R P₁ = P₁ ∧
      gelfandRadius (A + B ∘L riccatiGain A B R P₀) = 2 := by
  intro H₁ A B Q R P₀ P₁
  have hv_ne : (WithLp.toLp 2 (![1] : Fin 1 → ℝ) : H₁) ≠ 0 := fun h ↦ by
    have := congrArg (fun v : H₁ ↦ v.ofLp 0) h; simp at this
  have hnt : Nontrivial H₁ := ⟨0, WithLp.toLp 2 (![1] : Fin 1 → ℝ), hv_ne.symm⟩
  have hStab : IsStabilizable A B := by
    refine ⟨(-2 : ℝ) • 1, ?_⟩
    have hzero : A + B ∘L ((-2 : ℝ) • (1 : H₁ →L[ℝ] H₁)) = 0 := by ext x; simp [A, B]
    rw [hzero, gelfandRadius_zero]; exact zero_lt_one
  have hrel_d : ∃ (t s : ℕ) (b d : ℝ), 0 ≤ b ∧ b < 1 ∧ 0 ≤ d ∧
      ∀ z : H₁, b * ‖z‖ ≤ ‖(A ^ t) z‖ →
        d * ⟪z, z⟫_ℝ ≤
          ⟪z, (∑ i ∈ Finset.range (s + 1), (A.adjoint ^ i) ∘L Q ∘L (A ^ i)) z⟫_ℝ :=
    ⟨1, 0, 1 / 2, 0, by norm_num, by norm_num, le_rfl, fun z _ ↦ by simp [Q]⟩
  have hrel_b : ∃ (t s : ℕ) (b d : ℝ), 0 ≤ b ∧ 0 < d ∧
      ∀ z : H₁, b * ‖z‖ ≤ ‖(A ^ t) z‖ →
        d * ⟪z, z⟫_ℝ ≤
          ⟪z, (∑ i ∈ Finset.range (s + 1), (A.adjoint ^ i) ∘L Q ∘L (A ^ i)) z⟫_ℝ := by
    refine ⟨1, 0, 3, 1, by norm_num, zero_lt_one, fun z hz ↦ ?_⟩
    rw [pow_one] at hz
    have hAz : ‖A z‖ = 2 * ‖z‖ := by
      simp only [A, smul_apply, one_apply_eq_self, norm_smul, Real.norm_eq_abs]; norm_num
    have hz0 : z = 0 := norm_eq_zero.mp (le_antisymm (by linarith) (norm_nonneg z))
    simp [hz0]
  have hP₁_nonneg : 0 ≤ P₁ := nonneg_of_pos_smul_one_le (by norm_num : (0 : ℝ) ≤ 3) le_rfl
  have hne : P₀ ≠ P₁ := fun heq ↦ by
    have happ := DFunLike.congr_fun heq (WithLp.toLp 2 (![1] : Fin 1 → ℝ))
    simp only [P₀, P₁, zero_apply, smul_apply, one_apply_eq_self] at happ
    exact smul_ne_zero (by norm_num : (3 : ℝ) ≠ 0) hv_ne happ.symm
  have hdare₀ : riccatiOp A B Q R P₀ = P₀ := by ext x; simp [riccatiOp_apply, Q, P₀]
  have hH₁ : controlHessian B R P₁ = (4 : ℝ) • (1 : H₁ →L[ℝ] H₁) := by
    refine ContinuousLinearMap.ext fun x ↦ ?_
    simp only [controlHessian_apply, B, R, P₁, ContinuousLinearMap.one_def,
      ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply, smul_apply]
    module
  have hinv₄ : Ring.inverse ((4 : ℝ) • (1 : H₁ →L[ℝ] H₁)) = (4⁻¹ : ℝ) • 1 := by
    have hu : IsUnit ((4 : ℝ) • (1 : H₁ →L[ℝ] H₁)) :=
      ⟨⟨(4 : ℝ) • 1, (4⁻¹ : ℝ) • 1, by ext x; simp, by ext x; simp⟩, rfl⟩
    calc Ring.inverse ((4 : ℝ) • (1 : H₁ →L[ℝ] H₁))
        = (Ring.inverse ((4 : ℝ) • 1) * ((4 : ℝ) • 1)) * ((4⁻¹ : ℝ) • 1) := by
          rw [mul_assoc]; ext x; simp
      _ = (4⁻¹ : ℝ) • 1 := by rw [Ring.inverse_mul_cancel _ hu, one_mul]
  have hA_adj : A.adjoint = A := by
    rw [eq_comm, ContinuousLinearMap.eq_adjoint_iff]
    intro x y; simp [A, inner_smul_left, inner_smul_right]
  have hdare₁ : riccatiOp A B Q R P₁ = P₁ := by
    refine ContinuousLinearMap.ext fun x ↦ ?_
    rw [riccatiOp_apply, hH₁, hinv₄, hA_adj]
    simp only [A, B, Q, P₁, zero_apply, smul_apply, zero_add, map_smul,
      ContinuousLinearMap.one_def, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply,
      smul_smul, ← sub_smul]
    exact congrArg (· • x) (by norm_num)
  have hrad₀ : gelfandRadius (A + B ∘L riccatiGain A B R P₀) = 2 := by
    have hK₀ : riccatiGain A B R P₀ = 0 := by ext x; simp [riccatiGain_apply, P₀]
    rw [hK₀, ContinuousLinearMap.comp_zero, add_zero, gelfandRadius_smul, gelfandRadius_one]
    norm_num
  exact ⟨hStab, hrel_d, hrel_b, le_rfl, hP₁_nonneg, hne, hdare₀, hdare₁, hrad₀⟩

end StabilizabilityDetectability

/-! ### Positive Rescaling Invariance of the Riccati Gain and Operator -/

section DareRescaling

variable {H₁ U : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

private lemma ringInverse_smul_of_isUnit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : E →L[ℝ] E} {η : ℝ} (hT : IsUnit T) (hη : η ≠ 0) :
    Ring.inverse (η • T) = η⁻¹ • Ring.inverse T := by
  have hu : IsUnit (η • T) := by
    obtain ⟨u, rfl⟩ := hT
    exact ⟨⟨η • (u : E →L[ℝ] E), η⁻¹ • (↑u⁻¹ : E →L[ℝ] E),
      by rw [smul_mul_smul_comm, mul_inv_cancel₀ hη, one_smul, Units.mul_inv],
      by rw [smul_mul_smul_comm, inv_mul_cancel₀ hη, one_smul, Units.inv_mul]⟩, rfl⟩
  calc Ring.inverse (η • T)
      = (Ring.inverse (η • T) * (η • T)) * (η⁻¹ • Ring.inverse T) := by
        rw [mul_assoc, smul_mul_smul_comm, mul_inv_cancel₀ hη, one_smul,
          Ring.mul_inverse_cancel T hT, mul_one]
    _ = η⁻¹ • Ring.inverse T := by rw [Ring.inverse_mul_cancel _ hu, one_mul]

/-- Linearity of `controlHessian` under joint scalar multiplication of `(R, P)`. -/
theorem controlHessian_smul (B : U →L[ℝ] H₁) (R : U →L[ℝ] U) (P : H₁ →L[ℝ] H₁) (η : ℝ) :
    controlHessian B (η • R) (η • P) = η • controlHessian B R P := by
  ext u
  simp [controlHessian_apply, smul_add]

/-- Scale invariance of `riccatiGain` under positive rescaling `(R, P) ↦ (η • R, η • P)`. -/
theorem riccatiGain_smul (A : H₁ →L[ℝ] H₁) (B : U →L[ℝ] H₁)
    {R : U →L[ℝ] U} {P : H₁ →L[ℝ] H₁} {η μ : ℝ}
    (hη : 0 < η) (hP : 0 ≤ P) (hμ : 0 < μ) (hR : μ • (1 : U →L[ℝ] U) ≤ R) :
    riccatiGain A B (η • R) (η • P) = riccatiGain A B R P := by
  have hH : IsUnit (controlHessian B R P) := isUnit_controlHessian B hP hμ hR
  ext z
  simp only [riccatiGain_apply, controlHessian_smul, ringInverse_smul_of_isUnit hH hη.ne',
    smul_apply, map_smul, smul_smul, mul_inv_cancel₀ hη.ne', one_smul]

/-- Homogeneity of `riccatiOp` of degree one under positive rescaling
`(Q, R, P) ↦ (η • Q, η • R, η • P)`. -/
theorem riccatiOp_smul (A : H₁ →L[ℝ] H₁) (B : U →L[ℝ] H₁) (Q : H₁ →L[ℝ] H₁)
    {R : U →L[ℝ] U} {P : H₁ →L[ℝ] H₁} {η μ : ℝ}
    (hη : 0 < η) (hP : 0 ≤ P) (hμ : 0 < μ) (hR : μ • (1 : U →L[ℝ] U) ≤ R) :
    riccatiOp A B (η • Q) (η • R) (η • P) = η • riccatiOp A B Q R P := by
  have hH : IsUnit (controlHessian B R P) := isUnit_controlHessian B hP hμ hR
  have hηP : 0 ≤ η • P :=
    ContinuousLinearMap.nonneg_iff_isPositive.mpr
      ((ContinuousLinearMap.nonneg_iff_isPositive.mp hP).smul_of_nonneg hη.le)
  have hηR : (η * μ) • (1 : U →L[ℝ] U) ≤ η • R := by
    rw [mul_smul]
    exact ContinuousLinearMap.le_def.mpr
      (by simpa only [smul_sub] using
        (ContinuousLinearMap.le_def.mp hR).smul_of_nonneg hη.le)
  have hηH : IsUnit (controlHessian B (η • R) (η • P)) :=
    isUnit_controlHessian B hηP (mul_pos hη hμ) hηR
  have hj₁ := riccatiOp_eq_joseph A B (η • Q) (η • R) (η • P) hηH
  have hj₂ := riccatiOp_eq_joseph A B Q R P hH
  dsimp only at hj₁ hj₂
  rw [riccatiGain_smul A B hη hP hμ hR] at hj₁
  rw [hj₁, hj₂]
  ext z
  simp [smul_add]

/-- Normalization of a coercive DARE solution `c • 1 ≤ P` (`0 < c`) to `1 ≤ c⁻¹ • P` by rescaling
`(Q, R, P)` by `c⁻¹`. -/
theorem dare_rescaling_one_le (A : H₁ →L[ℝ] H₁) (B : U →L[ℝ] H₁) (Q : H₁ →L[ℝ] H₁)
    {R : U →L[ℝ] U} {P : H₁ →L[ℝ] H₁} {c μ : ℝ}
    (hc : 0 < c) (hPc : c • (1 : H₁ →L[ℝ] H₁) ≤ P)
    (hμ : 0 < μ) (hR : μ • (1 : U →L[ℝ] U) ≤ R)
    (hdare : riccatiOp A B Q R P = P) :
    (1 : H₁ →L[ℝ] H₁) ≤ c⁻¹ • P ∧
      riccatiOp A B (c⁻¹ • Q) (c⁻¹ • R) (c⁻¹ • P) = c⁻¹ • P ∧
      riccatiGain A B (c⁻¹ • R) (c⁻¹ • P) = riccatiGain A B R P := by
  have hP0 : 0 ≤ P := nonneg_of_pos_smul_one_le hc.le hPc
  have h1le : (1 : H₁ →L[ℝ] H₁) ≤ c⁻¹ • P := by
    have hpos := (ContinuousLinearMap.le_def.mp hPc).smul_of_nonneg (inv_nonneg.mpr hc.le)
    rw [smul_sub, inv_smul_smul₀ hc.ne'] at hpos
    exact ContinuousLinearMap.le_def.mpr hpos
  refine ⟨h1le, ?_, riccatiGain_smul A B (inv_pos.mpr hc) hP0 hμ hR⟩
  rw [riccatiOp_smul A B Q (inv_pos.mpr hc) hP0 hμ hR, hdare]

end DareRescaling

/-! ### Closed-Loop Exponential Stability and DARE Uniqueness under Detectability -/

section DuhamelAndQuadHelpers

private lemma openLoop_duhamel {H₁ U : Type*} [NormedAddCommGroup H₁] [NormedSpace ℝ H₁]
    [NormedAddCommGroup U] [NormedSpace ℝ U] (A : H₁ →L[ℝ] H₁) (B : U →L[ℝ] H₁)
    {z : ℕ → H₁} {u : ℕ → U} (hz : ∀ k, z (k + 1) = A (z k) + B (u k)) (k i : ℕ) :
    z (k + i) = (A ^ i) (z k) + ∑ r ∈ Finset.range i, (A ^ (i - 1 - r)) (B (u (k + r))) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [← add_assoc, hz (k + i), ih, map_add, map_sum, add_assoc]
    congr 1
    · rw [pow_succ', mul_apply_eq_comp]
    · rw [Finset.sum_range_succ]
      congr 1
      · refine Finset.sum_congr rfl fun r hr ↦ ?_
        have hidx : i + 1 - 1 - r = (i - 1 - r) + 1 := by
          rw [Finset.mem_range] at hr; omega
        rw [hidx, pow_succ', mul_apply_eq_comp]
      · simp

private lemma inner_quad_sub_le {H₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    (Q : H₁ →L[ℝ] H₁) (x y : H₁) :
    ⟪y, Q y⟫_ℝ - ⟪x, Q x⟫_ℝ ≤ ‖Q‖ * ‖y - x‖ * (‖x‖ + ‖y‖) := by
  have hid : ⟪y, Q y⟫_ℝ - ⟪x, Q x⟫_ℝ = ⟪y - x, Q y⟫_ℝ + ⟪x, Q (y - x)⟫_ℝ := by
    rw [map_sub, inner_sub_left, inner_sub_right]
    ring
  rw [hid]
  have h1 : ⟪y - x, Q y⟫_ℝ ≤ ‖y - x‖ * (‖Q‖ * ‖y‖) :=
    (real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (Q.le_opNorm y) (norm_nonneg _))
  have h2 : ⟪x, Q (y - x)⟫_ℝ ≤ ‖x‖ * (‖Q‖ * ‖y - x‖) :=
    (real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (Q.le_opNorm (y - x)) (norm_nonneg _))
  linarith [show ‖y - x‖ * (‖Q‖ * ‖y‖) + ‖x‖ * (‖Q‖ * ‖y - x‖) =
    ‖Q‖ * ‖y - x‖ * (‖x‖ + ‖y‖) by ring]

private lemma sum_range_mul_eq {f : ℕ → ℝ} (M t₁ : ℕ) :
    ∑ n ∈ Finset.range (M * t₁), f n =
      ∑ m ∈ Finset.range M, ∑ j ∈ Finset.range t₁, f (m * t₁ + j) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

private lemma sum_double_shift_le {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n)
    {t₁ : ℕ} (ht₁ : 1 ≤ t₁) (M N : ℕ) :
    ∑ m ∈ Finset.range M, ∑ r ∈ Finset.range N, f (m * t₁ + r) ≤
      (N : ℝ) * ∑ n ∈ Finset.range (M * t₁ + N), f n := by
  rw [Finset.sum_comm]
  have hterm (r : ℕ) (hr : r ∈ Finset.range N) :
      ∑ m ∈ Finset.range M, f (m * t₁ + r) ≤ ∑ n ∈ Finset.range (M * t₁ + N), f n := by
    have hinj : Set.InjOn (fun m : ℕ ↦ m * t₁ + r) (Finset.range M) := by
      intro m₁ _ m₂ _ heq
      have hmul : m₁ * t₁ = m₂ * t₁ := Nat.add_right_cancel heq
      exact Nat.eq_of_mul_eq_mul_right (by omega) hmul
    rw [← Finset.sum_image hinj]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun n _ _ ↦ hf n)
    intro n hn
    rcases Finset.mem_image.mp hn with ⟨m, hm, rfl⟩
    rw [Finset.mem_range] at hm hr ⊢
    have hle : m * t₁ + t₁ ≤ M * t₁ := by
      simpa only [Nat.succ_mul] using Nat.mul_le_mul_right t₁ hm
    omega
  calc ∑ r ∈ Finset.range N, ∑ m ∈ Finset.range M, f (m * t₁ + r)
      ≤ ∑ _r ∈ Finset.range N, ∑ n ∈ Finset.range (M * t₁ + N), f n :=
        Finset.sum_le_sum hterm
    _ = (N : ℝ) * ∑ n ∈ Finset.range (M * t₁ + N), f n := by
        simp [Finset.sum_const, nsmul_eq_mul]

end DuhamelAndQuadHelpers

section StabilityAndUniqueness

variable {H₁ U : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U]

private lemma adjoint_pow_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (A : E →L[ℝ] E) (i : ℕ) :
    A.adjoint ^ i = (A ^ i).adjoint := by
  induction i with
  | zero => simp [ContinuousLinearMap.adjoint_one]
  | succ i ih =>
    have h1 : A ^ (i + 1) = (A ^ i) ∘L A := by rw [pow_succ, ContinuousLinearMap.mul_def]
    have h2 : A.adjoint ^ (i + 1) = A.adjoint ∘L (A.adjoint ^ i) := by
      rw [pow_succ', ContinuousLinearMap.mul_def]
    rw [h1, h2, ContinuousLinearMap.adjoint_comp, ih]

private lemma inner_sum_observability_eq (A Q : H₁ →L[ℝ] H₁) (s : ℕ) (w : H₁) :
    ⟪w, (∑ i ∈ Finset.range (s + 1), (A.adjoint ^ i) ∘L Q ∘L (A ^ i)) w⟫_ℝ =
      ∑ i ∈ Finset.range (s + 1), ⟪(A ^ i) w, Q ((A ^ i) w)⟫_ℝ := by
  rw [sum_apply, inner_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, adjoint_pow_eq,
    ContinuousLinearMap.adjoint_inner_right]

private lemma trajectory_step_bounds (A : H₁ →L[ℝ] H₁) (B : U →L[ℝ] H₁)
    {Q : H₁ →L[ℝ] H₁} {R : U →L[ℝ] U} {μ : ℝ}
    (hQ : 0 ≤ Q) (hμ : 0 < μ) (hR : μ • (1 : U →L[ℝ] U) ≤ R) (hDet : IsDetectable A Q) :
    ∃ (t₁ N : ℕ) (q M_A C_u C₂ : ℝ),
      1 ≤ t₁ ∧ t₁ ≤ N ∧ 0 ≤ q ∧ q < 1 ∧ 1 ≤ M_A ∧ 0 ≤ C_u ∧ 0 ≤ C₂ ∧
      ∀ (z : ℕ → H₁) (u : ℕ → U), (∀ k, z (k + 1) = A (z k) + B (u k)) →
        (∀ k j, j ≤ N →
          ‖z (k + j)‖ ^ 2 ≤ 2 * M_A ^ 2 * ‖z k‖ ^ 2 +
            C_u * ∑ r ∈ Finset.range N, (⟪z (k + r), Q (z (k + r))⟫_ℝ +
              ⟪u (k + r), R (u (k + r))⟫_ℝ)) ∧
        (∀ k,
          ‖z (k + t₁)‖ ^ 2 ≤ q ^ 2 * ‖z k‖ ^ 2 +
            C₂ * ∑ r ∈ Finset.range N, (⟪z (k + r), Q (z (k + r))⟫_ℝ +
              ⟪u (k + r), R (u (k + r))⟫_ℝ)) := by
  obtain ⟨t, s, b, d, hb0, hb1, hd, hDet_imp⟩ := hDet
  set t₁ : ℕ := max t 1
  have ht₁_ge : 1 ≤ t₁ := le_max_right t 1
  set N : ℕ := max t₁ (s + 1)
  have hN_pos : 0 < (N : ℝ) := by positivity
  have ht₁_le_N : t₁ ≤ N := le_max_left _ _
  have hs_le_N : s + 1 ≤ N := le_max_right _ _
  obtain ⟨M_A, hMA_pos, hApow_le⟩ : ∃ M_A : ℝ, 1 ≤ M_A ∧ ∀ j ≤ N, ‖A ^ j‖ ≤ M_A := by
    refine ⟨1 + ∑ j ∈ Finset.range (N + 1), ‖A ^ j‖,
      le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _), fun j hj ↦ ?_⟩
    have hmem : j ∈ Finset.range (N + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
    linarith [Finset.single_le_sum (f := fun l ↦ ‖A ^ l‖) (fun _ _ ↦ norm_nonneg _) hmem]
  have hMA0 : 0 < M_A := zero_lt_one.trans_le hMA_pos
  obtain ⟨D, hD_pos, hD_ge⟩ : ∃ D : ℝ, 1 ≤ D ∧ M_A * ‖B‖ ≤ D :=
    ⟨M_A * ‖B‖ + 1, le_add_of_nonneg_left (by positivity), le_add_of_nonneg_right zero_le_one⟩
  have hD0 : 0 < D := zero_lt_one.trans_le hD_pos
  obtain ⟨δ, hδ_pos, hδ1, hδ_Q, hδ_D⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ((s + 1 : ℕ) : ℝ) * ‖Q‖ * D * (2 * M_A + D) * δ < d / 4 ∧ D * δ ≤ (1 - b) / 2 := by
    set K_Q : ℝ := ((s + 1 : ℕ) : ℝ) * ‖Q‖ * D * (2 * M_A + D) + 1
    have hKQ0 : 0 < K_Q := by positivity
    set δ₀ : ℝ := min 1 (min (d / (4 * K_Q)) ((1 - b) / (2 * D)))
    have hδ₀_pos : 0 < δ₀ :=
      lt_min zero_lt_one
        (lt_min (div_pos hd (by positivity)) (div_pos (by linarith) (by positivity)))
    refine ⟨δ₀, hδ₀_pos, min_le_left _ _, ?_, ?_⟩
    · have hlt : ((s + 1 : ℕ) : ℝ) * ‖Q‖ * D * (2 * M_A + D) < K_Q := by dsimp [K_Q]; linarith
      have hle : δ₀ ≤ d / (4 * K_Q) := (min_le_right _ _).trans (min_le_left _ _)
      calc ((s + 1 : ℕ) : ℝ) * ‖Q‖ * D * (2 * M_A + D) * δ₀
          < K_Q * δ₀ := mul_lt_mul_of_pos_right hlt hδ₀_pos
        _ ≤ K_Q * (d / (4 * K_Q)) := mul_le_mul_of_nonneg_left hle hKQ0.le
        _ = d / 4 := by field_simp [hKQ0.ne']
    · have hle : δ₀ ≤ (1 - b) / (2 * D) := (min_le_right _ _).trans (min_le_right _ _)
      calc D * δ₀ ≤ D * ((1 - b) / (2 * D)) := mul_le_mul_of_nonneg_left hle hD0.le
        _ = (1 - b) / 2 := by field_simp [hD0.ne']
  set q : ℝ := (1 + b) / 2
  have hq0 : 0 ≤ q := by dsimp [q]; linarith
  have hq1 : q < 1 := by dsimp [q]; linarith
  set c₀ : ℝ := min (d / 2) (μ * δ ^ 2 / (N : ℝ))
  have hc₀_pos : 0 < c₀ := lt_min (half_pos hd) (by positivity)
  set C_u : ℝ := 2 * D ^ 2 * (N : ℝ) / μ
  have hCu_nn : 0 ≤ C_u := by positivity
  set C₂ : ℝ := 2 * M_A ^ 2 / c₀ + C_u
  have hC₂_nn : 0 ≤ C₂ := by positivity
  refine ⟨t₁, N, q, M_A, C_u, C₂, ht₁_ge, ht₁_le_N, hq0, hq1, hMA_pos, hCu_nn, hC₂_nn,
    fun z u hz ↦ ?_⟩
  set stage : ℕ → ℝ := fun k ↦ ⟪z k, Q (z k)⟫_ℝ + ⟪u k, R (u k)⟫_ℝ
  have hQ_nn (k : ℕ) : 0 ≤ ⟪z k, Q (z k)⟫_ℝ :=
    (ContinuousLinearMap.nonneg_iff_isPositive.mp hQ).inner_nonneg_right (z k)
  have hR_lb (k : ℕ) : μ * ‖u k‖ ^ 2 ≤ ⟪u k, R (u k)⟫_ℝ :=
    mul_norm_sq_le_inner_of_smul_one_le hR (u k)
  have hstage_nn (k : ℕ) : 0 ≤ stage k :=
    add_nonneg (hQ_nn k) ((by positivity : 0 ≤ μ * ‖u k‖ ^ 2).trans (hR_lb k))
  have hduh_bound (k i : ℕ) (hi : i ≤ N) :
      ‖z (k + i) - (A ^ i) (z k)‖ ≤ D * ∑ r ∈ Finset.range N, ‖u (k + r)‖ := by
    have heq : z (k + i) - (A ^ i) (z k) =
        ∑ r ∈ Finset.range i, (A ^ (i - 1 - r)) (B (u (k + r))) := by
      rw [openLoop_duhamel A B hz k i, add_sub_cancel_left]
    rw [heq]
    have h1 : ‖∑ r ∈ Finset.range i, (A ^ (i - 1 - r)) (B (u (k + r)))‖ ≤
        ∑ r ∈ Finset.range i, D * ‖u (k + r)‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r hr ↦ ?_)
      rw [Finset.mem_range] at hr
      calc ‖(A ^ (i - 1 - r)) (B (u (k + r)))‖
          ≤ ‖A ^ (i - 1 - r)‖ * (‖B‖ * ‖u (k + r)‖) :=
            ((A ^ (i - 1 - r)).le_opNorm _).trans
              (mul_le_mul_of_nonneg_left (B.le_opNorm _) (norm_nonneg _))
        _ ≤ M_A * (‖B‖ * ‖u (k + r)‖) :=
            mul_le_mul_of_nonneg_right (hApow_le _ (by omega)) (by positivity)
        _ = (M_A * ‖B‖) * ‖u (k + r)‖ := (mul_assoc _ _ _).symm
        _ ≤ D * ‖u (k + r)‖ := mul_le_mul_of_nonneg_right hD_ge (norm_nonneg _)
    exact h1.trans ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hi)
      fun _ _ _ ↦ mul_nonneg hD0.le (norm_nonneg _)).trans_eq (Finset.mul_sum _ _ _).symm)
  have hU_sq_le (k : ℕ) :
      (∑ r ∈ Finset.range N, ‖u (k + r)‖) ^ 2 ≤
        ((N : ℝ) / μ) * ∑ r ∈ Finset.range N, stage (k + r) := by
    have hcs : (∑ r ∈ Finset.range N, ‖u (k + r)‖) ^ 2 ≤
        (N : ℝ) * ∑ r ∈ Finset.range N, ‖u (k + r)‖ ^ 2 := by
      simpa [Finset.card_range] using
        (sq_sum_le_card_mul_sum_sq (s := Finset.range N) (f := fun r ↦ ‖u (k + r)‖))
    have hmu_sum : μ * ∑ r ∈ Finset.range N, ‖u (k + r)‖ ^ 2 ≤
        ∑ r ∈ Finset.range N, stage (k + r) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun r _ ↦ (hR_lb (k + r)).trans (le_add_of_nonneg_left (hQ_nn _))
    calc (∑ r ∈ Finset.range N, ‖u (k + r)‖) ^ 2
        ≤ (N : ℝ) * ((∑ r ∈ Finset.range N, stage (k + r)) / μ) :=
          hcs.trans (mul_le_mul_of_nonneg_left ((le_div_iff₀' hμ).mpr hmu_sum) (Nat.cast_nonneg N))
      _ = ((N : ℝ) / μ) * ∑ r ∈ Finset.range N, stage (k + r) := by ring
  have hstep_j (k j : ℕ) (hj : j ≤ N) :
      ‖z (k + j)‖ ^ 2 ≤ 2 * M_A ^ 2 * ‖z k‖ ^ 2 + C_u * ∑ r ∈ Finset.range N, stage (k + r) := by
    have h1 : ‖z (k + j)‖ ≤ ‖(A ^ j) (z k)‖ + ‖z (k + j) - (A ^ j) (z k)‖ := by
      simpa [add_sub_cancel] using norm_add_le ((A ^ j) (z k)) (z (k + j) - (A ^ j) (z k))
    have h2 : ‖(A ^ j) (z k)‖ ≤ M_A * ‖z k‖ :=
      ((A ^ j).le_opNorm (z k)).trans (mul_le_mul_of_nonneg_right (hApow_le j hj) (norm_nonneg _))
    have h3 := h1.trans (add_le_add h2 (hduh_bound k j hj))
    have hsq : ‖z (k + j)‖ ^ 2 ≤
        2 * M_A ^ 2 * ‖z k‖ ^ 2 + 2 * D ^ 2 * (∑ r ∈ Finset.range N, ‖u (k + r)‖) ^ 2 := by
      have hle := pow_le_pow_left₀ (norm_nonneg _) h3 2
      nlinarith [sq_nonneg (M_A * ‖z k‖ - D * ∑ r ∈ Finset.range N, ‖u (k + r)‖)]
    calc ‖z (k + j)‖ ^ 2
        ≤ 2 * M_A ^ 2 * ‖z k‖ ^ 2 +
            2 * D ^ 2 * (((N : ℝ) / μ) * ∑ r ∈ Finset.range N, stage (k + r)) :=
          hsq.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hU_sq_le k) (by positivity)))
      _ = 2 * M_A ^ 2 * ‖z k‖ ^ 2 + C_u * ∑ r ∈ Finset.range N, stage (k + r) := by
          dsimp [C_u]; ring
  refine ⟨hstep_j, fun k ↦ ?_⟩
  set U_k : ℝ := ∑ r ∈ Finset.range N, ‖u (k + r)‖
  set Q_k : ℝ := ∑ i ∈ Finset.range (s + 1), ⟪z (k + i), Q (z (k + i))⟫_ℝ
  set W_k : ℝ := ∑ r ∈ Finset.range N, stage (k + r)
  have hWk_nn : 0 ≤ W_k := Finset.sum_nonneg fun r _ ↦ hstage_nn (k + r)
  by_cases hcase : U_k ≤ δ * ‖z k‖ ∧ Q_k ≤ (d / 2) * ‖z k‖ ^ 2
  · rcases hcase with ⟨hU_small, hQ_small⟩
    rcases eq_or_ne (z k) 0 with hz0 | hz_ne
    · have hUk0 : U_k ≤ 0 := by simpa [hz0] using hU_small
      have hu_zero (r : ℕ) (hr : r ∈ Finset.range t₁) : u (k + r) = 0 := by
        have hle := Finset.single_le_sum (f := fun l ↦ ‖u (k + l)‖)
          (fun _ _ ↦ norm_nonneg _) (Finset.range_mono ht₁_le_N hr)
        exact norm_eq_zero.mp (le_antisymm (hle.trans hUk0) (norm_nonneg _))
      have hzt0 : z (k + t₁) = 0 := by
        rw [openLoop_duhamel A B hz k t₁, hz0, map_zero, zero_add]
        exact Finset.sum_eq_zero fun r hr ↦ by simp [hu_zero r hr]
      rw [hzt0, norm_zero, zero_pow two_ne_zero]
      exact add_nonneg (by positivity) (mul_nonneg hC₂_nn hWk_nn)
    · have hzk_pos : 0 < ‖z k‖ := norm_pos_iff.mpr hz_ne
      have hobs_term (i : ℕ) (hi : i ∈ Finset.range (s + 1)) :
          ⟪(A ^ i) (z k), Q ((A ^ i) (z k))⟫_ℝ ≤
            ⟪z (k + i), Q (z (k + i))⟫_ℝ + ‖Q‖ * D * (2 * M_A + D) * δ * ‖z k‖ ^ 2 := by
        have hiN : i ≤ N := by rw [Finset.mem_range] at hi; omega
        have hdiff_i : ‖(A ^ i) (z k) - z (k + i)‖ ≤ D * δ * ‖z k‖ := by
          rw [norm_sub_rev]
          exact (hduh_bound k i hiN).trans
            ((mul_le_mul_of_nonneg_left hU_small hD0.le).trans_eq (by ring))
        have hAi : ‖(A ^ i) (z k)‖ ≤ M_A * ‖z k‖ :=
          ((A ^ i).le_opNorm (z k)).trans (mul_le_mul_of_nonneg_right (hApow_le i hiN) hzk_pos.le)
        have hzi : ‖z (k + i)‖ ≤ (M_A + D) * ‖z k‖ := by
          have h1 : ‖z (k + i)‖ ≤ ‖(A ^ i) (z k)‖ + ‖z (k + i) - (A ^ i) (z k)‖ := by
            simpa [add_sub_cancel] using norm_add_le ((A ^ i) (z k)) (z (k + i) - (A ^ i) (z k))
          rw [norm_sub_rev] at hdiff_i
          have hDδ : D * δ * ‖z k‖ ≤ D * ‖z k‖ :=
            mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hδ1 hD0.le).trans_eq (mul_one D))
              hzk_pos.le
          linarith
        have hqsub := inner_quad_sub_le Q (z (k + i)) ((A ^ i) (z k))
        have hsum_le : ‖z (k + i)‖ + ‖(A ^ i) (z k)‖ ≤ (2 * M_A + D) * ‖z k‖ := by linarith
        have hprod : ‖Q‖ * ‖(A ^ i) (z k) - z (k + i)‖ * (‖z (k + i)‖ + ‖(A ^ i) (z k)‖) ≤
            ‖Q‖ * (D * δ * ‖z k‖) * ((2 * M_A + D) * ‖z k‖) := by gcongr
        linarith [show ‖Q‖ * (D * δ * ‖z k‖) * ((2 * M_A + D) * ‖z k‖) =
          ‖Q‖ * D * (2 * M_A + D) * δ * ‖z k‖ ^ 2 by ring]
      have hobs_lt :
          ⟪z k, (∑ i ∈ Finset.range (s + 1), (A.adjoint ^ i) ∘L Q ∘L (A ^ i)) (z k)⟫_ℝ <
            d * ⟪z k, z k⟫_ℝ := by
        rw [inner_sum_observability_eq, real_inner_self_eq_norm_sq]
        have hsum_le : ∑ i ∈ Finset.range (s + 1), ⟪(A ^ i) (z k), Q ((A ^ i) (z k))⟫_ℝ ≤
            Q_k + ((s + 1 : ℕ) : ℝ) * (‖Q‖ * D * (2 * M_A + D) * δ * ‖z k‖ ^ 2) :=
          (Finset.sum_le_sum hobs_term).trans_eq (by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul])
        nlinarith [sq_pos_of_pos hzk_pos]
      have hAt_lt : ‖(A ^ t) (z k)‖ < b * ‖z k‖ := by
        by_contra! hge; exact hobs_lt.not_ge (hDet_imp (z k) hge)
      have ht_pos : 1 ≤ t := by
        by_contra! ht0
        have ht_eq : t = 0 := by omega
        rw [ht_eq, pow_zero, one_apply_eq_self] at hAt_lt; nlinarith
      have ht₁_eq : t₁ = t := max_eq_left ht_pos
      have hzt_le : ‖z (k + t₁)‖ ≤ q * ‖z k‖ := by
        rw [ht₁_eq]
        have h1 : ‖z (k + t)‖ ≤ ‖(A ^ t) (z k)‖ + ‖z (k + t) - (A ^ t) (z k)‖ := by
          simpa [add_sub_cancel] using norm_add_le ((A ^ t) (z k)) (z (k + t) - (A ^ t) (z k))
        have h2 : ‖z (k + t) - (A ^ t) (z k)‖ ≤ D * δ * ‖z k‖ :=
          (hduh_bound k t (ht₁_eq ▸ ht₁_le_N)).trans
            ((mul_le_mul_of_nonneg_left hU_small hD0.le).trans_eq (by ring))
        have h3 : D * δ * ‖z k‖ ≤ ((1 - b) / 2) * ‖z k‖ :=
          mul_le_mul_of_nonneg_right hδ_D hzk_pos.le
        dsimp [q]; linarith
      calc ‖z (k + t₁)‖ ^ 2 ≤ (q * ‖z k‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hzt_le 2
        _ = q ^ 2 * ‖z k‖ ^ 2 := mul_pow _ _ 2
        _ ≤ q ^ 2 * ‖z k‖ ^ 2 + C₂ * W_k := le_add_of_nonneg_right (mul_nonneg hC₂_nn hWk_nn)
  · have hc₀_le : c₀ * ‖z k‖ ^ 2 ≤ W_k := by
      rcases not_and_or.mp hcase with hU_big | hQ_big
      · push Not at hU_big
        have hsq : δ ^ 2 * ‖z k‖ ^ 2 ≤ ((N : ℝ) / μ) * W_k := by
          calc δ ^ 2 * ‖z k‖ ^ 2 = (δ * ‖z k‖) ^ 2 := (mul_pow _ _ 2).symm
            _ ≤ U_k ^ 2 := pow_le_pow_left₀ (mul_nonneg hδ_pos.le (norm_nonneg _)) hU_big.le 2
            _ ≤ ((N : ℝ) / μ) * W_k := hU_sq_le k
        have h1 : (μ * δ ^ 2 / (N : ℝ)) * ‖z k‖ ^ 2 ≤ W_k := by
          rw [div_mul_eq_mul_div, div_le_iff₀ hN_pos]
          have hmul := mul_le_mul_of_nonneg_left hsq hμ.le
          have hcancel : μ * (((N : ℝ) / μ) * W_k) = W_k * (N : ℝ) := by field_simp [hμ.ne']
          linarith
        exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans h1
      · push Not at hQ_big
        have hQW : Q_k ≤ W_k :=
          (Finset.sum_le_sum fun i _ ↦ le_add_of_nonneg_right
            ((by positivity : 0 ≤ μ * ‖u (k + i)‖ ^ 2).trans (hR_lb (k + i)))).trans
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hs_le_N)
              fun i _ _ ↦ hstage_nn (k + i))
        exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans
          (hQ_big.le.trans hQW)
    have hzk_sq : ‖z k‖ ^ 2 ≤ W_k / c₀ := (le_div_iff₀' hc₀_pos).mpr hc₀_le
    calc ‖z (k + t₁)‖ ^ 2 ≤ 2 * M_A ^ 2 * ‖z k‖ ^ 2 + C_u * W_k := hstep_j k t₁ ht₁_le_N
      _ ≤ 2 * M_A ^ 2 * (W_k / c₀) + C_u * W_k := by gcongr
      _ = C₂ * W_k := by dsimp [C₂]; ring
      _ ≤ q ^ 2 * ‖z k‖ ^ 2 + C₂ * W_k := le_add_of_nonneg_left (by positivity)

private lemma trajectory_sum_norm_sq_le (A : H₁ →L[ℝ] H₁) (B : U →L[ℝ] H₁)
    {Q : H₁ →L[ℝ] H₁} {R : U →L[ℝ] U} {μ : ℝ}
    (hQ : 0 ≤ Q) (hμ : 0 < μ) (hR : μ • (1 : U →L[ℝ] U) ≤ R) (hDet : IsDetectable A Q) :
    ∃ (C_traj : ℝ) (S_pad : ℕ), 1 ≤ C_traj ∧
      ∀ (z : ℕ → H₁) (u : ℕ → U), (∀ k, z (k + 1) = A (z k) + B (u k)) →
        ∀ K_len : ℕ,
          ∑ n ∈ Finset.range K_len, ‖z n‖ ^ 2 ≤
            C_traj * (‖z 0‖ ^ 2 +
              ∑ n ∈ Finset.range (K_len * S_pad + S_pad),
                (⟪z n, Q (z n)⟫_ℝ + ⟪u n, R (u n)⟫_ℝ)) := by
  obtain ⟨t₁, N, q, M_A, C_u, C₂, ht₁_ge, ht₁_le_N, hq0, hq1, hMA_pos, hCu_nn, hC₂_nn,
    hsteps⟩ := trajectory_step_bounds A B hQ hμ hR hDet
  have h1q2 : 0 < 1 - q ^ 2 := by nlinarith
  set C_step : ℝ := (2 * (t₁ : ℝ) * M_A ^ 2) / (1 - q ^ 2)
  have hCstep_nn : 0 ≤ C_step := by positivity
  set C_traj : ℝ := max 1 (max C_step ((C_step * C₂ + (t₁ : ℝ) * C_u) * (N : ℝ)))
  refine ⟨C_traj, N, le_max_left _ _, fun z u hz K_len ↦ ?_⟩
  obtain ⟨hstep_j, hstep_t1⟩ := hsteps z u hz
  set stage : ℕ → ℝ := fun k ↦ ⟪z k, Q (z k)⟫_ℝ + ⟪u k, R (u k)⟫_ℝ
  have hstage_nn (k : ℕ) : 0 ≤ stage k :=
    add_nonneg ((ContinuousLinearMap.nonneg_iff_isPositive.mp hQ).inner_nonneg_right _)
      ((by positivity : 0 ≤ μ * ‖u k‖ ^ 2).trans (mul_norm_sq_le_inner_of_smul_one_le hR _))
  set S_grid : ℝ := ∑ m ∈ Finset.range K_len, ‖z (m * t₁)‖ ^ 2
  set S_win : ℝ := ∑ m ∈ Finset.range K_len, ∑ r ∈ Finset.range N, stage (m * t₁ + r)
  have hSwin_nn : 0 ≤ S_win :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hstage_nn _
  have hgrid_bound : S_grid ≤ (‖z 0‖ ^ 2 + C₂ * S_win) / (1 - q ^ 2) := by
    have hle : S_grid ≤ ∑ m ∈ Finset.range (K_len + 1), ‖z (m * t₁)‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (Nat.le_succ K_len)) fun _ _ _ ↦ sq_nonneg _
    rw [Finset.sum_range_succ' (fun m ↦ ‖z (m * t₁)‖ ^ 2) K_len, zero_mul] at hle
    have hsum_step : ∑ m ∈ Finset.range K_len, ‖z ((m + 1) * t₁)‖ ^ 2 ≤
        q ^ 2 * S_grid + C₂ * S_win := by
      calc ∑ m ∈ Finset.range K_len, ‖z ((m + 1) * t₁)‖ ^ 2
          = ∑ m ∈ Finset.range K_len, ‖z (m * t₁ + t₁)‖ ^ 2 :=
            Finset.sum_congr rfl fun m _ ↦ by rw [Nat.succ_mul]
        _ ≤ ∑ m ∈ Finset.range K_len,
              (q ^ 2 * ‖z (m * t₁)‖ ^ 2 + C₂ * ∑ r ∈ Finset.range N, stage (m * t₁ + r)) :=
            Finset.sum_le_sum fun m _ ↦ hstep_t1 (m * t₁)
        _ = q ^ 2 * S_grid + C₂ * S_win := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [le_div_iff₀ h1q2]; linarith
  have hwin_le : S_win ≤ (N : ℝ) * ∑ n ∈ Finset.range (K_len * N + N), stage n := by
    have h1 := sum_double_shift_le hstage_nn ht₁_ge K_len N
    have h2 := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Nat.add_le_add_right (Nat.mul_le_mul_left K_len ht₁_le_N) N))
      fun n _ _ ↦ hstage_nn n
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg N))
  have hfull_le : ∑ n ∈ Finset.range K_len, ‖z n‖ ^ 2 ≤
      C_step * ‖z 0‖ ^ 2 + (C_step * C₂ + (t₁ : ℝ) * C_u) * S_win := by
    have hsub : ∑ n ∈ Finset.range K_len, ‖z n‖ ^ 2 ≤
        ∑ n ∈ Finset.range (K_len * t₁), ‖z n‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (Nat.le_mul_of_pos_right K_len ht₁_ge)) fun _ _ _ ↦ sq_nonneg _
    rw [sum_range_mul_eq K_len t₁] at hsub
    have hinner (m : ℕ) :
        ∑ j ∈ Finset.range t₁, ‖z (m * t₁ + j)‖ ^ 2 ≤
          (t₁ : ℝ) * (2 * M_A ^ 2 * ‖z (m * t₁)‖ ^ 2 +
            C_u * ∑ r ∈ Finset.range N, stage (m * t₁ + r)) := by
      calc ∑ j ∈ Finset.range t₁, ‖z (m * t₁ + j)‖ ^ 2
          ≤ ∑ _j ∈ Finset.range t₁,
              (2 * M_A ^ 2 * ‖z (m * t₁)‖ ^ 2 +
                C_u * ∑ r ∈ Finset.range N, stage (m * t₁ + r)) :=
            Finset.sum_le_sum fun j hj ↦ by
              rw [Finset.mem_range] at hj; exact hstep_j (m * t₁) j (by omega)
        _ = (t₁ : ℝ) * (2 * M_A ^ 2 * ‖z (m * t₁)‖ ^ 2 +
              C_u * ∑ r ∈ Finset.range N, stage (m * t₁ + r)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hblocks : ∑ m ∈ Finset.range K_len, ∑ j ∈ Finset.range t₁, ‖z (m * t₁ + j)‖ ^ 2 ≤
        2 * (t₁ : ℝ) * M_A ^ 2 * S_grid + (t₁ : ℝ) * C_u * S_win := by
      calc ∑ m ∈ Finset.range K_len, ∑ j ∈ Finset.range t₁, ‖z (m * t₁ + j)‖ ^ 2
          ≤ ∑ m ∈ Finset.range K_len,
              (t₁ : ℝ) * (2 * M_A ^ 2 * ‖z (m * t₁)‖ ^ 2 +
                C_u * ∑ r ∈ Finset.range N, stage (m * t₁ + r)) :=
            Finset.sum_le_sum fun m _ ↦ hinner m
        _ = 2 * (t₁ : ℝ) * M_A ^ 2 * S_grid + (t₁ : ℝ) * C_u * S_win := by
            simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
    have hgrid_mul : 2 * (t₁ : ℝ) * M_A ^ 2 * S_grid ≤ C_step * (‖z 0‖ ^ 2 + C₂ * S_win) := by
      calc 2 * (t₁ : ℝ) * M_A ^ 2 * S_grid
          ≤ 2 * (t₁ : ℝ) * M_A ^ 2 * ((‖z 0‖ ^ 2 + C₂ * S_win) / (1 - q ^ 2)) :=
            mul_le_mul_of_nonneg_left hgrid_bound (by positivity)
        _ = C_step * (‖z 0‖ ^ 2 + C₂ * S_win) := by dsimp [C_step]; ring
    linarith
  set S_tot : ℝ := ∑ n ∈ Finset.range (K_len * N + N), stage n
  have hStot_nn : 0 ≤ S_tot := Finset.sum_nonneg fun n _ ↦ hstage_nn n
  have hc1 : C_step ≤ C_traj := (le_max_left _ _).trans (le_max_right _ _)
  have hc2 : (C_step * C₂ + (t₁ : ℝ) * C_u) * (N : ℝ) ≤ C_traj :=
    (le_max_right _ _).trans (le_max_right _ _)
  calc ∑ n ∈ Finset.range K_len, ‖z n‖ ^ 2
      ≤ C_step * ‖z 0‖ ^ 2 + (C_step * C₂ + (t₁ : ℝ) * C_u) * S_win := hfull_le
    _ ≤ C_step * ‖z 0‖ ^ 2 + (C_step * C₂ + (t₁ : ℝ) * C_u) * ((N : ℝ) * S_tot) := by gcongr
    _ = C_step * ‖z 0‖ ^ 2 + ((C_step * C₂ + (t₁ : ℝ) * C_u) * (N : ℝ)) * S_tot := by ring
    _ ≤ C_traj * ‖z 0‖ ^ 2 + C_traj * S_tot := by gcongr
    _ = C_traj * (‖z 0‖ ^ 2 + S_tot) := by ring

/-- Under `0 ≤ Q`, `0 < μ`, `μ • 1 ≤ R`, and `IsDetectable A Q`, any open-loop state-control
trajectory `z (k + 1) = A (z k) + B (u k)` with summable stage costs converges to zero. -/
theorem tendsto_zero_of_summable_openLoop_stageCost (A : H₁ →L[ℝ] H₁) (B : U →L[ℝ] H₁)
    {Q : H₁ →L[ℝ] H₁} {R : U →L[ℝ] U} {μ : ℝ}
    (hQ : 0 ≤ Q) (hμ : 0 < μ) (hR : μ • (1 : U →L[ℝ] U) ≤ R) (hDet : IsDetectable A Q)
    {z : ℕ → H₁} {u : ℕ → U} (hz : ∀ k, z (k + 1) = A (z k) + B (u k))
    (hsum : Summable fun k : ℕ ↦ ⟪z k, Q (z k)⟫_ℝ + ⟪u k, R (u k)⟫_ℝ) :
    Tendsto z atTop (𝓝 0) := by
  obtain ⟨C_traj, S_pad, _, hbound⟩ := trajectory_sum_norm_sq_le A B hQ hμ hR hDet
  have hstage_nn (n : ℕ) : 0 ≤ ⟪z n, Q (z n)⟫_ℝ + ⟪u n, R (u n)⟫_ℝ :=
    add_nonneg ((ContinuousLinearMap.nonneg_iff_isPositive.mp hQ).inner_nonneg_right _)
      ((by positivity : 0 ≤ μ * ‖u n‖ ^ 2).trans (mul_norm_sq_le_inner_of_smul_one_le hR _))
  have hnorm_sum : Summable fun n : ℕ ↦ ‖z n‖ ^ 2 := by
    refine summable_of_sum_range_le
      (c := C_traj * (‖z 0‖ ^ 2 + ∑' n : ℕ, (⟪z n, Q (z n)⟫_ℝ + ⟪u n, R (u n)⟫_ℝ)))
      (fun n ↦ sq_nonneg _) fun K_len ↦ ?_
    have hpart : ∑ n ∈ Finset.range (K_len * S_pad + S_pad),
        (⟪z n, Q (z n)⟫_ℝ + ⟪u n, R (u n)⟫_ℝ) ≤
        ∑' n : ℕ, (⟪z n, Q (z n)⟫_ℝ + ⟪u n, R (u n)⟫_ℝ) :=
      hsum.sum_le_tsum _ fun n _ ↦ hstage_nn n
    exact (hbound z u hz K_len).trans (by gcongr)
  have hsq_zero : Tendsto (fun n : ℕ ↦ ‖z n‖ ^ 2) atTop (𝓝 0) := hnorm_sum.tendsto_atTop_zero
  have hnorm_zero : Tendsto (fun n : ℕ ↦ ‖z n‖) atTop (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_zero
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun n ↦ Real.sqrt_sq (norm_nonneg (z n))
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm_zero

variable [CompleteSpace U]

/-- Closed-loop exponential stability for positive semidefinite DARE solutions under detectability:
if `0 ≤ Q`, `0 < μ`, `μ • 1 ≤ R`, `0 ≤ P`, `riccatiOp A B Q R P = P`, and `IsDetectable A Q`,
then `gelfandRadius (A + B ∘L riccatiGain A B R P) < 1`. -/
theorem gelfandRadius_closedLoop_lt_one_of_isDetectable (A : H₁ →L[ℝ] H₁) (B : U →L[ℝ] H₁)
    {Q P : H₁ →L[ℝ] H₁} {R : U →L[ℝ] U} {μ : ℝ}
    (hQ : 0 ≤ Q) (hμ : 0 < μ) (hR : μ • (1 : U →L[ℝ] U) ≤ R)
    (hP : 0 ≤ P) (hdare : riccatiOp A B Q R P = P) (hDet : IsDetectable A Q) :
    gelfandRadius (A + B ∘L riccatiGain A B R P) < 1 := by
  set K := riccatiGain A B R P
  set L := A + B ∘L K
  obtain ⟨C_traj, S_pad, hCtraj1, hbound⟩ := trajectory_sum_norm_sq_le A B hQ hμ hR hDet
  have hH : IsUnit (controlHessian B R P) := isUnit_controlHessian B hP hμ hR
  have hjoseph := riccatiOp_eq_joseph A B Q R P hH
  dsimp only at hjoseph
  rw [hdare] at hjoseph
  have htel_step (w : H₁) :
      ⟪w, Q w⟫_ℝ + ⟪K w, R (K w)⟫_ℝ = ⟪w, P w⟫_ℝ - ⟪L w, P (L w)⟫_ℝ := by
    have hP_inner : ⟪w, P w⟫_ℝ = ⟪w, (Q + K.adjoint ∘L R ∘L K + L.adjoint ∘L P ∘L L) w⟫_ℝ := by
      nth_rw 1 [hjoseph]
    rw [hP_inner]
    simp only [add_apply, ContinuousLinearMap.comp_apply, inner_add_right,
      ContinuousLinearMap.adjoint_inner_right]
    ring
  have hstage_sum_le (y : H₁) (T : ℕ) :
      ∑ n ∈ Finset.range T,
        (⟪(L ^ n) y, Q ((L ^ n) y)⟫_ℝ + ⟪K ((L ^ n) y), R (K ((L ^ n) y))⟫_ℝ) ≤
        ‖P‖ * ‖y‖ ^ 2 := by
    have hterm (n : ℕ) :
        ⟪(L ^ n) y, Q ((L ^ n) y)⟫_ℝ + ⟪K ((L ^ n) y), R (K ((L ^ n) y))⟫_ℝ =
          ⟪(L ^ n) y, P ((L ^ n) y)⟫_ℝ - ⟪(L ^ (n + 1)) y, P ((L ^ (n + 1)) y)⟫_ℝ := by
      simpa only [pow_succ', mul_apply_eq_comp] using htel_step ((L ^ n) y)
    simp_rw [hterm]
    rw [Finset.sum_range_sub' (fun n ↦ ⟪(L ^ n) y, P ((L ^ n) y)⟫_ℝ) T]
    simp only [pow_zero, one_apply_eq_self]
    have hnn : 0 ≤ ⟪(L ^ T) y, P ((L ^ T) y)⟫_ℝ :=
      (ContinuousLinearMap.nonneg_iff_isPositive.mp hP).inner_nonneg_right _
    linarith [inner_apply_le_opNorm_mul_sq P y]
  set C₅ : ℝ := C_traj * (1 + ‖P‖)
  have hC₅_ge : 1 ≤ C₅ := by
    have : 1 ≤ 1 + ‖P‖ := le_add_of_nonneg_right (norm_nonneg P)
    nlinarith
  have hl2 (M : ℕ) (y : H₁) : ∑ n ∈ Finset.range M, ‖(L ^ n) y‖ ^ 2 ≤ C₅ * ‖y‖ ^ 2 := by
    have hdyn (k : ℕ) : (L ^ (k + 1)) y = A ((L ^ k) y) + B (K ((L ^ k) y)) := by
      rw [pow_succ', mul_apply_eq_comp]; simp [L]
    have hb := hbound (fun k ↦ (L ^ k) y) (fun k ↦ K ((L ^ k) y)) hdyn M
    simp only [pow_zero, one_apply_eq_self] at hb
    have hst := hstage_sum_le y (M * S_pad + S_pad)
    calc ∑ n ∈ Finset.range M, ‖(L ^ n) y‖ ^ 2
        ≤ C_traj * (‖y‖ ^ 2 + ‖P‖ * ‖y‖ ^ 2) := hb.trans (by gcongr)
      _ = C₅ * ‖y‖ ^ 2 := by dsimp [C₅]; ring
  have hpt (j : ℕ) (y : H₁) : ‖(L ^ j) y‖ ^ 2 ≤ C₅ * ‖y‖ ^ 2 := by
    have hmem : j ∈ Finset.range (j + 1) := Finset.mem_range.mpr (Nat.lt_succ_self j)
    exact (Finset.single_le_sum (f := fun n ↦ ‖(L ^ n) y‖ ^ 2)
      (fun n _ ↦ sq_nonneg _) hmem).trans (hl2 (j + 1) y)
  have hdatko (m : ℕ) (y : H₁) : (m : ℝ) * ‖(L ^ m) y‖ ^ 2 ≤ C₅ ^ 2 * ‖y‖ ^ 2 := by
    have hsplit (k : ℕ) (hk : k ∈ Finset.range m) :
        ‖(L ^ m) y‖ ^ 2 ≤ C₅ * ‖(L ^ k) y‖ ^ 2 := by
      rw [Finset.mem_range] at hk
      have hm_eq : m = (m - k) + k := by omega
      have hpow_eq : (L ^ m) y = (L ^ (m - k)) ((L ^ k) y) := by
        nth_rw 1 [hm_eq, pow_add, mul_apply_eq_comp]
      rw [hpow_eq]; exact hpt (m - k) ((L ^ k) y)
    calc (m : ℝ) * ‖(L ^ m) y‖ ^ 2
        = ∑ _k ∈ Finset.range m, ‖(L ^ m) y‖ ^ 2 := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ k ∈ Finset.range m, C₅ * ‖(L ^ k) y‖ ^ 2 := Finset.sum_le_sum hsplit
      _ = C₅ * ∑ k ∈ Finset.range m, ‖(L ^ k) y‖ ^ 2 := (Finset.mul_sum _ _ _).symm
      _ ≤ C₅ * (C₅ * ‖y‖ ^ 2) := mul_le_mul_of_nonneg_left (hl2 m y) (by positivity)
      _ = C₅ ^ 2 * ‖y‖ ^ 2 := by ring
  set m : ℕ := Nat.ceil (4 * C₅ ^ 2) + 1
  have hm_ne : m ≠ 0 := Nat.succ_ne_zero _
  have hm_gt : 4 * C₅ ^ 2 < (m : ℝ) := by
    have hceil : 4 * C₅ ^ 2 ≤ (Nat.ceil (4 * C₅ ^ 2) : ℝ) := Nat.le_ceil _
    dsimp [m]
    push_cast
    linarith
  have hnorm_half : ‖L ^ m‖ ≤ 1 / 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun y ↦ ?_
    have hd := hdatko m y
    have h4 : (4 * C₅ ^ 2) * ‖(L ^ m) y‖ ^ 2 ≤ C₅ ^ 2 * ‖y‖ ^ 2 :=
      (mul_le_mul_of_nonneg_right hm_gt.le (sq_nonneg _)).trans hd
    have hsq : ‖(L ^ m) y‖ ^ 2 ≤ ((1 / 2 : ℝ) * ‖y‖) ^ 2 := by
      have hpos : 0 < C₅ ^ 2 := by positivity
      nlinarith
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  by_contra! hge
  have h1 : 1 ≤ gelfandRadius L ^ m := one_le_pow₀ hge
  have h2 : gelfandRadius L ^ m ≤ ‖L ^ m‖ := gelfandRadius_pow_le_norm_pow L hm_ne
  linarith

/-- Uniqueness of positive semidefinite solutions to the discrete algebraic Riccati equation under
`0 ≤ Q`, `0 < μ`, `μ • 1 ≤ R`, and `IsDetectable A Q`. -/
theorem eq_of_isDetectable_dare (A : H₁ →L[ℝ] H₁) (B : U →L[ℝ] H₁)
    {Q P₁ P₂ : H₁ →L[ℝ] H₁} {R : U →L[ℝ] U} {μ : ℝ}
    (hQ : 0 ≤ Q) (hμ : 0 < μ) (hR : μ • (1 : U →L[ℝ] U) ≤ R) (hDet : IsDetectable A Q)
    (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂)
    (hdare₁ : riccatiOp A B Q R P₁ = P₁) (hdare₂ : riccatiOp A B Q R P₂ = P₂) :
    P₁ = P₂ := by
  have hL₁ := gelfandRadius_closedLoop_lt_one_of_isDetectable A B hQ hμ hR hP₁ hdare₁ hDet
  have hL₂ := gelfandRadius_closedLoop_lt_one_of_isDetectable A B hQ hμ hR hP₂ hdare₂ hDet
  have hle_quad {Pa Pb : H₁ →L[ℝ] H₁} (hPa : 0 ≤ Pa) (hdare_a : riccatiOp A B Q R Pa = Pa)
      (hLa : gelfandRadius (A + B ∘L riccatiGain A B R Pa) < 1)
      (hPb : 0 ≤ Pb) (hdare_b : riccatiOp A B Q R Pb = Pb)
      (hLb : gelfandRadius (A + B ∘L riccatiGain A B R Pb) < 1) (z : H₁) :
      ⟪z, Pa z⟫_ℝ ≤ ⟪z, Pb z⟫_ℝ := by
    rw [← lqrObjective_eq_inner_dare A B Q hPa hμ hR hdare_a hLa z,
      ← lqrObjective_eq_inner_dare A B Q hPb hμ hR hdare_b hLb z]
    have hpd := hasSum_performanceDifference A B Q hPa hμ hR hdare_a hLa
      (riccatiGain A B R Pb) hLb z
    have hH_nn : 0 ≤ controlHessian B R Pa :=
      nonneg_of_pos_smul_one_le hμ.le (smul_one_le_controlHessian B hPa hR)
    have hdiff_nn : 0 ≤ lqrObjective A B Q R (riccatiGain A B R Pb) z -
        lqrObjective A B Q R (riccatiGain A B R Pa) z :=
      hpd.nonneg fun i ↦
        (ContinuousLinearMap.nonneg_iff_isPositive.mp hH_nn).inner_nonneg_right _
    linarith
  set S : H₁ →L[ℝ] H₁ := P₁ - P₂
  have hS_sa : IsSelfAdjoint S :=
    (isSelfAdjoint_of_nonneg hP₁).sub (isSelfAdjoint_of_nonneg hP₂)
  have hS_diag (z : H₁) : ⟪z, S z⟫_ℝ = 0 := by
    rw [sub_apply, inner_sub_right]
    linarith [hle_quad hP₁ hdare₁ hL₁ hP₂ hdare₂ hL₂ z,
      hle_quad hP₂ hdare₂ hL₂ hP₁ hdare₁ hL₁ z]
  have hS_zero : S = 0 := by
    ext y
    have hpol (x : H₁) : ⟪x, S y⟫_ℝ = 0 := by
      have hsym : ⟪y, S x⟫_ℝ = ⟪x, S y⟫_ℝ :=
        (hS_sa.isSymmetric y x).symm.trans (real_inner_comm _ _)
      have hexp : ⟪x + y, S (x + y)⟫_ℝ = ⟪x, S x⟫_ℝ + 2 * ⟪x, S y⟫_ℝ + ⟪y, S y⟫_ℝ := by
        rw [map_add, inner_add_left, inner_add_right, inner_add_right, hsym]
        ring
      linarith [hS_diag (x + y), hS_diag x, hS_diag y]
    simpa only [zero_apply] using inner_self_eq_zero.mp (hpol (S y))
  exact sub_eq_zero.mp hS_zero

end StabilityAndUniqueness

/-! ### Feedback and Open-Loop Optimality and Vigier Existence of the DARE Solution -/

section LqrTrajectoryDef

variable {H₁ U : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- State trajectory `z : ℕ → H₁` generated from initial state `z₀` by open-loop controls
`u : ℕ → U` via `z 0 = z₀` and `z (i + 1) = A (z i) + B (u i)`. -/
def lqrTrajectory (A : H₁ →L[ℝ] H₁) (B : U →L[ℝ] H₁) (z₀ : H₁) (u : ℕ → U) : ℕ → H₁
  | 0 => z₀
  | i + 1 => A (lqrTrajectory A B z₀ u i) + B (u i)

/-- Definitional recursion formula for `KoopmanLQR.lqrTrajectory`. -/
theorem lqrTrajectory_def (A : H₁ →L[ℝ] H₁) (B : U →L[ℝ] H₁) (z₀ : H₁) (u : ℕ → U) :
    lqrTrajectory A B z₀ u 0 = z₀ ∧
      ∀ i : ℕ, lqrTrajectory A B z₀ u (i + 1) = A (lqrTrajectory A B z₀ u i) + B (u i) :=
  ⟨by rw [lqrTrajectory], fun _ ↦ by rw [lqrTrajectory]⟩

@[simp, grind =]
theorem lqrTrajectory_zero (A : H₁ →L[ℝ] H₁) (B : U →L[ℝ] H₁) (z₀ : H₁) (u : ℕ → U) :
    lqrTrajectory A B z₀ u 0 = z₀ := by
  rw [lqrTrajectory]

@[simp, grind =]
theorem lqrTrajectory_succ (A : H₁ →L[ℝ] H₁) (B : U →L[ℝ] H₁) (z₀ : H₁) (u : ℕ → U) (i : ℕ) :
    lqrTrajectory A B z₀ u (i + 1) = A (lqrTrajectory A B z₀ u i) + B (u i) := by
  rw [lqrTrajectory]

/-- Along a linear feedback control sequence `u i = K' (((A + B ∘L K') ^ i) z₀)`, `lqrTrajectory`
agrees with the closed-loop powers `((A + B ∘L K') ^ i) z₀`. -/
theorem lqrTrajectory_feedback (A : H₁ →L[ℝ] H₁) (B : U →L[ℝ] H₁) (K' : H₁ →L[ℝ] U)
    (z₀ : H₁) (i : ℕ) :
    lqrTrajectory A B z₀ (fun k ↦ K' (((A + B ∘L K') ^ k) z₀)) i =
      ((A + B ∘L K') ^ i) z₀ := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [lqrTrajectory_succ, ih, pow_succ', mul_apply_eq_comp]
    simp

end LqrTrajectoryDef

section OptimalityAndExistence

variable {H₁ U : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

/-- Global optimality of `riccatiGain A B R P` among all exponentially stabilizing feedback gains
`{K' : H₁ →L[ℝ] U | gelfandRadius (A + B ∘L K') < 1}`. -/
theorem isMinOn_lqrObjective_riccatiGain (A : H₁ →L[ℝ] H₁) (B : U →L[ℝ] H₁)
    {Q P : H₁ →L[ℝ] H₁} {R : U →L[ℝ] U} {μ : ℝ}
    (hQ : 0 ≤ Q) (hμ : 0 < μ) (hR : μ • (1 : U →L[ℝ] U) ≤ R)
    (hP : 0 ≤ P) (hdare : riccatiOp A B Q R P = P) (hDet : IsDetectable A Q) (z₀ : H₁) :
    riccatiGain A B R P ∈ {K' : H₁ →L[ℝ] U | gelfandRadius (A + B ∘L K') < 1} ∧
      IsMinOn (fun K' : H₁ →L[ℝ] U ↦ lqrObjective A B Q R K' z₀)
        {K' : H₁ →L[ℝ] U | gelfandRadius (A + B ∘L K') < 1} (riccatiGain A B R P) := by
  have hL := gelfandRadius_closedLoop_lt_one_of_isDetectable A B hQ hμ hR hP hdare hDet
  refine ⟨hL, ?_⟩
  rw [isMinOn_iff]
  intro K' hK'
  have hpd := hasSum_performanceDifference A B Q hP hμ hR hdare hL K' hK' z₀
  have hH_nn : 0 ≤ controlHessian B R P :=
    nonneg_of_pos_smul_one_le hμ.le (smul_one_le_controlHessian B hP hR)
  have hnn : 0 ≤ lqrObjective A B Q R K' z₀ - lqrObjective A B Q R (riccatiGain A B R P) z₀ :=
    hpd.nonneg fun i ↦
      (ContinuousLinearMap.nonneg_iff_isPositive.mp hH_nn).inner_nonneg_right _
  linarith

private lemma singleStep_bellman_le (A : H₁ →L[ℝ] H₁) (B : U →L[ℝ] H₁)
    (Q : H₁ →L[ℝ] H₁) {R : U →L[ℝ] U} {P : H₁ →L[ℝ] H₁} {μ : ℝ}
    (hP : 0 ≤ P) (hμ : 0 < μ) (hR : μ • (1 : U →L[ℝ] U) ≤ R) (w : H₁) (v : U) :
    ⟪w, riccatiOp A B Q R P w⟫_ℝ ≤
      ⟪w, Q w⟫_ℝ + ⟪v, R v⟫_ℝ + ⟪A w + B v, P (A w + B v)⟫_ℝ := by
  set K := riccatiGain A B R P
  have hH : IsUnit (controlHessian B R P) := isUnit_controlHessian B hP hμ hR
  have hjoseph := riccatiOp_eq_joseph A B Q R P hH
  dsimp only at hjoseph
  have hmin : stateActionVal A B R P (K w) w ≤ stateActionVal A B R P v w :=
    ((isMinOn_stateActionVal_iff A B hP hμ hR (K w) w).mpr rfl) (Set.mem_univ v)
  have hjos_val : ⟪w, riccatiOp A B Q R P w⟫_ℝ =
      ⟪w, Q w⟫_ℝ + 2 * stateActionVal A B R P (K w) w := by
    rw [hjoseph]
    simp only [add_apply, ContinuousLinearMap.comp_apply, inner_add_right,
      ContinuousLinearMap.adjoint_inner_right, stateActionVal_def]
    ring
  rw [hjos_val, stateActionVal_def]
  simp only [stateActionVal_def] at hmin
  linarith

/-- Lower bound
`lqrObjective A B Q R (riccatiGain A B R P) z₀ ≤ ∑' i, (⟪z i, Q (z i)⟫ + ⟪u i, R (u i)⟫)`
over every open-loop state-control trajectory `z 0 = z₀`, `z (i + 1) = A (z i) + B (u i)` with
`Tendsto z atTop (𝓝 0)` and summable stage costs. -/
theorem lqrObjective_riccatiGain_le_tsum_openLoop (A : H₁ →L[ℝ] H₁) (B : U →L[ℝ] H₁)
    {Q P : H₁ →L[ℝ] H₁} {R : U →L[ℝ] U} {μ : ℝ}
    (hQ : 0 ≤ Q) (hμ : 0 < μ) (hR : μ • (1 : U →L[ℝ] U) ≤ R)
    (hP : 0 ≤ P) (hdare : riccatiOp A B Q R P = P) (hDet : IsDetectable A Q)
    {z₀ : H₁} {z : ℕ → H₁} {u : ℕ → U}
    (hz₀ : z 0 = z₀) (hz : ∀ i, z (i + 1) = A (z i) + B (u i))
    (hz_lim : Tendsto z atTop (𝓝 0))
    (hsum : Summable fun i : ℕ ↦ ⟪z i, Q (z i)⟫_ℝ + ⟪u i, R (u i)⟫_ℝ) :
    lqrObjective A B Q R (riccatiGain A B R P) z₀ ≤
      ∑' i : ℕ, (⟪z i, Q (z i)⟫_ℝ + ⟪u i, R (u i)⟫_ℝ) := by
  have hL := gelfandRadius_closedLoop_lt_one_of_isDetectable A B hQ hμ hR hP hdare hDet
  rw [lqrObjective_eq_inner_dare A B Q hP hμ hR hdare hL z₀]
  have hpart (T : ℕ) :
      ⟪z₀, P z₀⟫_ℝ - ⟪z T, P (z T)⟫_ℝ ≤
        ∑ i ∈ Finset.range T, (⟪z i, Q (z i)⟫_ℝ + ⟪u i, R (u i)⟫_ℝ) := by
    have hstep (i : ℕ) :
        ⟪z i, P (z i)⟫_ℝ - ⟪z (i + 1), P (z (i + 1))⟫_ℝ ≤
          ⟪z i, Q (z i)⟫_ℝ + ⟪u i, R (u i)⟫_ℝ := by
      have hb := singleStep_bellman_le A B Q hP hμ hR (z i) (u i)
      rw [hdare, ← hz i] at hb
      linarith
    have htel : ∑ i ∈ Finset.range T, (⟪z i, P (z i)⟫_ℝ - ⟪z (i + 1), P (z (i + 1))⟫_ℝ) =
        ⟪z₀, P z₀⟫_ℝ - ⟪z T, P (z T)⟫_ℝ := by
      rw [Finset.sum_range_sub' (fun i ↦ ⟪z i, P (z i)⟫_ℝ) T, hz₀]
    exact htel ▸ Finset.sum_le_sum fun i _ ↦ hstep i
  have hP_zero : Tendsto (fun T : ℕ ↦ ⟪z T, P (z T)⟫_ℝ) atTop (𝓝 0) := by
    have hcont : Continuous fun v : H₁ ↦ ⟪v, P v⟫_ℝ := continuous_id.inner P.continuous
    have h0 : ⟪(0 : H₁), P 0⟫_ℝ = 0 := by simp
    exact h0 ▸ hcont.continuousAt.tendsto.comp hz_lim
  have hlim_lhs : Tendsto (fun T : ℕ ↦ ⟪z₀, P z₀⟫_ℝ - ⟪z T, P (z T)⟫_ℝ)
      atTop (𝓝 ⟪z₀, P z₀⟫_ℝ) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hP_zero
  exact le_of_tendsto_of_tendsto hlim_lhs hsum.hasSum.tendsto_sum_nat
    (Filter.Eventually.of_forall hpart)

/-- Global open-loop optimality of the closed-loop Riccati control sequence
`u^* i = riccatiGain A B R P (((A + B ∘L riccatiGain A B R P) ^ i) z₀)` over all open-loop
control sequences `u : ℕ → U` with summable infinite-horizon stage cost (which automatically
satisfy `Tendsto (lqrTrajectory A B z₀ u) atTop (𝓝 0)` under `IsDetectable A Q`). -/
theorem isMinOn_openLoop_tsum_riccatiGain (A : H₁ →L[ℝ] H₁) (B : U →L[ℝ] H₁)
    {Q P : H₁ →L[ℝ] H₁} {R : U →L[ℝ] U} {μ : ℝ}
    (hQ : 0 ≤ Q) (hμ : 0 < μ) (hR : μ • (1 : U →L[ℝ] U) ≤ R)
    (hP : 0 ≤ P) (hdare : riccatiOp A B Q R P = P) (hDet : IsDetectable A Q) (z₀ : H₁) :
    let K := riccatiGain A B R P
    let L := A + B ∘L K
    let uStar : ℕ → U := fun i ↦ K ((L ^ i) z₀)
    let J_open : (ℕ → U) → ℝ := fun u ↦
      ∑' i : ℕ, (⟪lqrTrajectory A B z₀ u i, Q (lqrTrajectory A B z₀ u i)⟫_ℝ + ⟪u i, R (u i)⟫_ℝ)
    let adm := {u : ℕ → U |
      Summable fun i : ℕ ↦
        ⟪lqrTrajectory A B z₀ u i, Q (lqrTrajectory A B z₀ u i)⟫_ℝ + ⟪u i, R (u i)⟫_ℝ}
    uStar ∈ adm ∧
      Tendsto (lqrTrajectory A B z₀ uStar) atTop (𝓝 0) ∧
      J_open uStar = lqrObjective A B Q R K z₀ ∧
      IsMinOn J_open adm uStar ∧
      IsMinOn J_open {u ∈ adm | Tendsto (lqrTrajectory A B z₀ u) atTop (𝓝 0)} uStar := by
  intro K L uStar J_open adm
  have hL := gelfandRadius_closedLoop_lt_one_of_isDetectable A B hQ hμ hR hP hdare hDet
  have htraj_eq (i : ℕ) : lqrTrajectory A B z₀ uStar i = (L ^ i) z₀ :=
    lqrTrajectory_feedback A B K z₀ i
  have hstage_eq : (fun i : ℕ ↦
      ⟪lqrTrajectory A B z₀ uStar i, Q (lqrTrajectory A B z₀ uStar i)⟫_ℝ +
        ⟪uStar i, R (uStar i)⟫_ℝ) =
      fun i : ℕ ↦ lqrStageCost Q R K ((L ^ i) z₀) := by
    ext i
    simp [htraj_eq i, uStar, lqrStageCost_def]
  have hu_mem : uStar ∈ adm := by
    change Summable _
    rw [hstage_eq]
    exact summable_lqrStageCost_of_gelfandRadius_lt_one A B Q R K z₀ hL
  have hu_tendsto : Tendsto (lqrTrajectory A B z₀ uStar) atTop (𝓝 0) :=
    tendsto_zero_of_summable_openLoop_stageCost A B hQ hμ hR hDet
      (fun k ↦ lqrTrajectory_succ A B z₀ uStar k) hu_mem
  have hJ_eq : J_open uStar = lqrObjective A B Q R K z₀ := by
    dsimp only [J_open]
    rw [hstage_eq, lqrObjective_def]
  have hmin_adm : IsMinOn J_open adm uStar := by
    rw [isMinOn_iff]
    intro u hu
    rw [hJ_eq]
    have hz_lim := tendsto_zero_of_summable_openLoop_stageCost A B hQ hμ hR hDet
      (fun k ↦ lqrTrajectory_succ A B z₀ u k) hu
    exact lqrObjective_riccatiGain_le_tsum_openLoop A B hQ hμ hR hP hdare hDet
      (lqrTrajectory_zero A B z₀ u) (fun i ↦ lqrTrajectory_succ A B z₀ u i) hz_lim hu
  refine ⟨hu_mem, hu_tendsto, hJ_eq, hmin_adm, ?_⟩
  exact fun u hu ↦ hmin_adm hu.1

private lemma isSelfAdjoint_riccatiOp_of_nonneg (A : H₁ →L[ℝ] H₁) (B : U →L[ℝ] H₁)
    {Q P : H₁ →L[ℝ] H₁} {R : U →L[ℝ] U} {μ : ℝ}
    (hQ : 0 ≤ Q) (hP : 0 ≤ P) (hμ : 0 < μ) (hR : μ • (1 : U →L[ℝ] U) ≤ R) :
    IsSelfAdjoint (riccatiOp A B Q R P) := by
  have hjoseph := riccatiOp_eq_joseph A B Q R P (isUnit_controlHessian B hP hμ hR)
  dsimp only at hjoseph
  rw [hjoseph]
  have hQ_sa := isSelfAdjoint_of_nonneg hQ
  have hR_sa := isSelfAdjoint_of_pos_smul_one_le hμ.le hR
  have hP_sa := isSelfAdjoint_of_nonneg hP
  exact (hQ_sa.add (hR_sa.adjoint_conj _)).add (hP_sa.adjoint_conj _)

private lemma riccatiOp_le_quadForm (A : H₁ →L[ℝ] H₁) (B : U →L[ℝ] H₁)
    {Q P : H₁ →L[ℝ] H₁} {R : U →L[ℝ] U} {μ : ℝ}
    (hQ : 0 ≤ Q) (hP : 0 ≤ P) (hμ : 0 < μ) (hR : μ • (1 : U →L[ℝ] U) ≤ R)
    (M : H₁ →L[ℝ] U) :
    riccatiOp A B Q R P ≤
      Q + M.adjoint ∘L R ∘L M + (A + B ∘L M).adjoint ∘L P ∘L (A + B ∘L M) := by
  set T := Q + M.adjoint ∘L R ∘L M + (A + B ∘L M).adjoint ∘L P ∘L (A + B ∘L M)
  have hT_sa : IsSelfAdjoint T :=
    ((isSelfAdjoint_of_nonneg hQ).add
      ((isSelfAdjoint_of_pos_smul_one_le hμ.le hR).adjoint_conj M)).add
      ((isSelfAdjoint_of_nonneg hP).adjoint_conj (A + B ∘L M))
  have hric_sa := isSelfAdjoint_riccatiOp_of_nonneg A B hQ hP hμ hR
  rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_def']
  refine ⟨hT_sa.sub hric_sa, fun z ↦ ?_⟩
  rw [ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_real, real_inner_comm,
    sub_apply, inner_sub_right]
  have hTz : ⟪z, T z⟫_ℝ =
      ⟪z, Q z⟫_ℝ + ⟪M z, R (M z)⟫_ℝ + ⟪A z + B (M z), P (A z + B (M z))⟫_ℝ := by
    simp only [T, add_apply, ContinuousLinearMap.comp_apply, inner_add_right,
      ContinuousLinearMap.adjoint_inner_right]
  rw [hTz]
  linarith [singleStep_bellman_le A B Q hP hμ hR z (M z)]

private lemma riccatiOp_mono (A : H₁ →L[ℝ] H₁) (B : U →L[ℝ] H₁)
    {Q P₁ P₂ : H₁ →L[ℝ] H₁} {R : U →L[ℝ] U} {μ : ℝ}
    (hQ : 0 ≤ Q) (hμ : 0 < μ) (hR : μ • (1 : U →L[ℝ] U) ≤ R)
    (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) (hle : P₁ ≤ P₂) :
    riccatiOp A B Q R P₁ ≤ riccatiOp A B Q R P₂ := by
  set K₂ := riccatiGain A B R P₂
  set L₂ := A + B ∘L K₂
  have h1 := riccatiOp_le_quadForm A B hQ hP₁ hμ hR K₂
  have hjoseph₂ := riccatiOp_eq_joseph A B Q R P₂ (isUnit_controlHessian B hP₂ hμ hR)
  dsimp only at hjoseph₂
  have hconj : L₂.adjoint ∘L P₁ ∘L L₂ ≤ L₂.adjoint ∘L P₂ ∘L L₂ := by
    have hpos := (ContinuousLinearMap.le_def.mp hle).adjoint_conj L₂
    have hsub : L₂.adjoint ∘L P₂ ∘L L₂ - L₂.adjoint ∘L P₁ ∘L L₂ =
        L₂.adjoint ∘L (P₂ - P₁) ∘L L₂ := by
      simp only [ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp]
    exact ContinuousLinearMap.le_def.mpr (hsub ▸ hpos)
  calc riccatiOp A B Q R P₁
      ≤ Q + K₂.adjoint ∘L R ∘L K₂ + L₂.adjoint ∘L P₁ ∘L L₂ := h1
    _ ≤ Q + K₂.adjoint ∘L R ∘L K₂ + L₂.adjoint ∘L P₂ ∘L L₂ := add_le_add le_rfl hconj
    _ = riccatiOp A B Q R P₂ := hjoseph₂.symm

private lemma norm_apply_sq_le_opNorm_mul_inner {S : H₁ →L[ℝ] H₁} (hS : 0 ≤ S) (x : H₁) :
    ‖S x‖ ^ 2 ≤ ‖S‖ * ⟪x, S x⟫_ℝ := by
  have hS_le : S ≤ ‖S‖ • (1 : H₁ →L[ℝ] H₁) :=
    (ContinuousLinearMap.opNorm_le_iff_le_smul_one_of_nonneg hS (norm_nonneg S)).mp le_rfl
  have hsqrt_norm : ‖CFC.sqrt S‖ ≤ Real.sqrt ‖S‖ :=
    ContinuousLinearMap.opNorm_cfcSqrt_le hS_le
  have hSx : S x = CFC.sqrt S (CFC.sqrt S x) := by
    rw [← ContinuousLinearMap.comp_apply, ContinuousLinearMap.cfcSqrt_comp_cfcSqrt hS]
  calc ‖S x‖ ^ 2
      = ‖CFC.sqrt S (CFC.sqrt S x)‖ ^ 2 := by rw [hSx]
    _ ≤ (‖CFC.sqrt S‖ * ‖CFC.sqrt S x‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) ((CFC.sqrt S).le_opNorm _) 2
    _ ≤ (Real.sqrt ‖S‖ * ‖CFC.sqrt S x‖) ^ 2 := by gcongr
    _ = (Real.sqrt ‖S‖) ^ 2 * ‖CFC.sqrt S x‖ ^ 2 := mul_pow _ _ 2
    _ = ‖S‖ * ⟪CFC.sqrt S x, CFC.sqrt S x⟫_ℝ := by
        rw [Real.sq_sqrt (norm_nonneg S), real_inner_self_eq_norm_sq]
    _ = ‖S‖ * ⟪x, S x⟫_ℝ := by
        rw [← ContinuousLinearMap.inner_apply_eq_inner_cfcSqrt hS x x]

private lemma opNorm_ringInverse_le_inv_of_smul_one_le {S : U →L[ℝ] U} {μ : ℝ}
    (hμ : 0 < μ) (hS : μ • (1 : U →L[ℝ] U) ≤ S) :
    ‖Ring.inverse S‖ ≤ μ⁻¹ := by
  have hS_sp : _root_.IsStrictlyPositive S :=
    ContinuousLinearMap.isStrictlyPositive_of_smul_one_le
      (isSelfAdjoint_of_pos_smul_one_le hμ.le hS) hμ hS
  rw [← ContinuousLinearMap.invSqrt_comp_invSqrt_eq_inv hS_sp]
  have hinv_sqrt : ‖ContinuousLinearMap.invSqrt S‖ ≤ (Real.sqrt μ)⁻¹ :=
    ContinuousLinearMap.opNorm_invSqrt_le hμ hS
  calc ‖ContinuousLinearMap.invSqrt S ∘L ContinuousLinearMap.invSqrt S‖
      ≤ ‖ContinuousLinearMap.invSqrt S‖ * ‖ContinuousLinearMap.invSqrt S‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (Real.sqrt μ)⁻¹ * (Real.sqrt μ)⁻¹ := by gcongr
    _ = μ⁻¹ := by rw [← mul_inv, Real.mul_self_sqrt hμ.le]

private lemma tendsto_apply_of_sot_of_norm_le {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {T_seq : ℕ → E →L[ℝ] F} {T : E →L[ℝ] F} {C : ℝ}
    (hnorm : ∀ n, ‖T_seq n‖ ≤ C)
    (hsot : ∀ w : E, Tendsto (fun n ↦ T_seq n w) atTop (𝓝 (T w)))
    {v : ℕ → E} {v₀ : E} (hv : Tendsto v atTop (𝓝 v₀)) :
    Tendsto (fun n ↦ T_seq n (v n)) atTop (𝓝 (T v₀)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hbound (n : ℕ) :
      ‖T_seq n (v n) - T v₀‖ ≤ C * ‖v n - v₀‖ + ‖T_seq n v₀ - T v₀‖ := by
    have hsplit : T_seq n (v n) - T v₀ = T_seq n (v n - v₀) + (T_seq n v₀ - T v₀) := by
      rw [map_sub]; abel
    rw [hsplit]
    exact (norm_add_le _ _).trans (add_le_add
      (((T_seq n).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hnorm n) (norm_nonneg _)))
      le_rfl)
  have hlim0 : Tendsto (fun n ↦ C * ‖v n - v₀‖ + ‖T_seq n v₀ - T v₀‖) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n ↦ C * ‖v n - v₀‖) atTop (𝓝 0) := by
      simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hv).const_mul C
    have h2 : Tendsto (fun n ↦ ‖T_seq n v₀ - T v₀‖) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp (hsot v₀)
    simpa using h1.add h2
  exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound hlim0

/-- Existence and uniqueness of a positive semidefinite solution to the discrete algebraic Riccati
equation on complete real Hilbert spaces: under `0 ≤ Q`, `0 < μ`, `μ • 1 ≤ R`,
`IsStabilizable A B`, and `IsDetectable A Q`, there exists a unique operator `P : H₁ →L[ℝ] H₁`
satisfying `0 ≤ P` and `riccatiOp A B Q R P = P`. -/
theorem existsUnique_dare_of_stabilizable_detectable (A : H₁ →L[ℝ] H₁) (B : U →L[ℝ] H₁)
    {Q : H₁ →L[ℝ] H₁} {R : U →L[ℝ] U} {μ : ℝ}
    (hQ : 0 ≤ Q) (hμ : 0 < μ) (hR : μ • (1 : U →L[ℝ] U) ≤ R)
    (hStab : IsStabilizable A B) (hDet : IsDetectable A Q) :
    ∃! P : H₁ →L[ℝ] H₁, 0 ≤ P ∧ riccatiOp A B Q R P = P := by
  obtain ⟨M, hM⟩ := hStab
  set L_M := A + B ∘L M; set Q_M := Q + M.adjoint ∘L R ∘L M
  have hR_nn : 0 ≤ R := nonneg_of_pos_smul_one_le hμ.le hR
  have hQM_nn : 0 ≤ Q_M := add_nonneg hQ (ContinuousLinearMap.nonneg_iff_isPositive.mpr
    ((ContinuousLinearMap.nonneg_iff_isPositive.mp hR_nn).adjoint_conj M))
  set P_top := ContinuousLinearMap.steinInv L_M Q_M
  have hPtop_nn : 0 ≤ P_top := ContinuousLinearMap.nonneg_steinInv hM hQM_nn
  have hPtop_stein : Q_M + L_M.adjoint ∘L P_top ∘L L_M = P_top := by
    have hcomp := DFunLike.congr_fun (ContinuousLinearMap.steinOp_comp_steinInv hM) Q_M
    rw [ContinuousLinearMap.comp_apply, one_apply_eq_self,
      ContinuousLinearMap.steinOp_apply] at hcomp
    rw [← hcomp, sub_add_cancel]
  let P_seq : ℕ → H₁ →L[ℝ] H₁ := Nat.rec 0 fun _ Pn ↦ riccatiOp A B Q R Pn
  have hPseq_zero : P_seq 0 = 0 := rfl
  have hPseq_succ (n : ℕ) : P_seq (n + 1) = riccatiOp A B Q R (P_seq n) := rfl
  have hPseq_step (n : ℕ) : 0 ≤ P_seq n ∧ P_seq n ≤ P_seq (n + 1) := by
    induction n with
    | zero =>
      rw [hPseq_succ 0, hPseq_zero]
      have hric0 : riccatiOp A B Q R 0 = Q := by ext z; simp [riccatiOp_apply]
      rw [hric0]; exact ⟨le_rfl, hQ⟩
    | succ n ih =>
      refine ⟨ih.1.trans ih.2, ?_⟩
      rw [hPseq_succ (n + 1), hPseq_succ n]
      exact riccatiOp_mono A B hQ hμ hR ih.1 (ih.1.trans ih.2) ih.2
  have hPseq_nn (n : ℕ) : 0 ≤ P_seq n := (hPseq_step n).1
  have hPseq_mono : Monotone P_seq := monotone_nat_of_le_succ fun n ↦ (hPseq_step n).2
  have hPseq_le_top (n : ℕ) : P_seq n ≤ P_top := by
    induction n with
    | zero => rw [hPseq_zero]; exact hPtop_nn
    | succ n ih =>
      rw [hPseq_succ]
      have h1 := riccatiOp_le_quadForm A B hQ (hPseq_nn n) hμ hR M
      have hpos := (ContinuousLinearMap.le_def.mp ih).adjoint_conj L_M
      have hsub : L_M.adjoint ∘L P_top ∘L L_M - L_M.adjoint ∘L P_seq n ∘L L_M =
          L_M.adjoint ∘L (P_top - P_seq n) ∘L L_M := by
        simp only [ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp]
      have hconj : L_M.adjoint ∘L P_seq n ∘L L_M ≤ L_M.adjoint ∘L P_top ∘L L_M :=
        ContinuousLinearMap.le_def.mpr (hsub ▸ hpos)
      exact h1.trans ((add_le_add le_rfl hconj).trans_eq hPtop_stein)
  have hPseq_norm (n : ℕ) : ‖P_seq n‖ ≤ ‖P_top‖ := by
    have htop_le : P_top ≤ ‖P_top‖ • (1 : H₁ →L[ℝ] H₁) :=
      (ContinuousLinearMap.opNorm_le_iff_le_smul_one_of_nonneg hPtop_nn (norm_nonneg _)).mp le_rfl
    exact (ContinuousLinearMap.opNorm_le_iff_le_smul_one_of_nonneg (hPseq_nn n)
      (norm_nonneg P_top)).mpr ((hPseq_le_top n).trans htop_le)
  have hcauchy (x : H₁) : CauchySeq fun n : ℕ ↦ P_seq n x := by
    set a : ℕ → ℝ := fun n ↦ ⟪x, P_seq n x⟫_ℝ
    have ha_mono : Monotone a := fun m n hmn ↦ by
      have hnn := (ContinuousLinearMap.le_def.mp (hPseq_mono hmn)).inner_nonneg_right x
      rw [sub_apply, inner_sub_right] at hnn; dsimp only [a]; linarith
    have ha_bdd : BddAbove (Set.range a) := ⟨⟪x, P_top x⟫_ℝ, by
      rintro _ ⟨n, rfl⟩
      have hnn := (ContinuousLinearMap.le_def.mp (hPseq_le_top n)).inner_nonneg_right x
      rw [sub_apply, inner_sub_right] at hnn; dsimp only [a]; linarith⟩
    have ha_cauchy : CauchySeq a := (tendsto_atTop_ciSup ha_mono ha_bdd).cauchySeq
    rw [Metric.cauchySeq_iff]; intro ε hε
    set K_top : ℝ := 2 * ‖P_top‖ + 1
    have hKtop_pos : 0 < K_top := by positivity
    obtain ⟨N₀, hN₀⟩ := Metric.cauchySeq_iff.mp ha_cauchy (ε ^ 2 / K_top) (by positivity)
    have hdiff_bound {p q_idx : ℕ} (hp : N₀ ≤ p) (hq : N₀ ≤ q_idx) (hpq : q_idx ≤ p) :
        dist (P_seq p x) (P_seq q_idx x) < ε := by
      set S := P_seq p - P_seq q_idx
      have hS_nn : 0 ≤ S := sub_nonneg.mpr (hPseq_mono hpq)
      have hS_norm : ‖S‖ ≤ 2 * ‖P_top‖ :=
        (norm_sub_le _ _).trans (by linarith [hPseq_norm p, hPseq_norm q_idx])
      have hsq := norm_apply_sq_le_opNorm_mul_inner hS_nn x
      rw [dist_eq_norm, ← sub_apply]
      have hinner : ⟪x, S x⟫_ℝ = a p - a q_idx := by simp [S, a, inner_sub_right]
      have ha_lt : |a p - a q_idx| < ε ^ 2 / K_top := by
        simpa [Real.dist_eq] using hN₀ p hp q_idx hq
      have ha_nn : 0 ≤ a p - a q_idx := sub_nonneg.mpr (ha_mono hpq)
      have hlt_sq : ‖S x‖ ^ 2 < ε ^ 2 := by
        calc ‖S x‖ ^ 2 ≤ ‖S‖ * (a p - a q_idx) := by rwa [hinner] at hsq
          _ ≤ K_top * |a p - a q_idx| := by
              rw [abs_of_nonneg ha_nn]
              exact mul_le_mul_of_nonneg_right (by dsimp [K_top]; linarith) ha_nn
          _ < K_top * (ε ^ 2 / K_top) := mul_lt_mul_of_pos_left ha_lt hKtop_pos
          _ = ε ^ 2 := mul_div_cancel₀ _ hKtop_pos.ne'
      nlinarith [norm_nonneg (S x)]
    refine ⟨N₀, fun m hm n hn ↦ ?_⟩
    rcases le_total n m with hnm | hmn
    · exact hdiff_bound hm hn hnm
    · rw [dist_comm]; exact hdiff_bound hn hm hmn
  let P_fun : H₁ → H₁ := fun x ↦ (cauchySeq_tendsto_of_complete (hcauchy x)).choose
  have hP_lim (x : H₁) : Tendsto (fun n ↦ P_seq n x) atTop (𝓝 (P_fun x)) :=
    (cauchySeq_tendsto_of_complete (hcauchy x)).choose_spec
  let P_lin : H₁ →ₗ[ℝ] H₁ :=
    { toFun := P_fun
      map_add' := fun x y ↦ tendsto_nhds_unique
        (by simpa only [map_add] using hP_lim (x + y)) ((hP_lim x).add (hP_lim y))
      map_smul' := fun c x ↦ tendsto_nhds_unique
        (by simpa only [map_smul] using hP_lim (c • x)) ((hP_lim x).const_smul c) }
  have hP_bound (x : H₁) : ‖P_lin x‖ ≤ ‖P_top‖ * ‖x‖ :=
    le_of_tendsto (hP_lim x).norm (Filter.Eventually.of_forall fun n ↦
      ((P_seq n).le_opNorm x).trans (mul_le_mul_of_nonneg_right (hPseq_norm n) (norm_nonneg x)))
  let P : H₁ →L[ℝ] H₁ := P_lin.mkContinuous ‖P_top‖ hP_bound
  have hsot (x : H₁) : Tendsto (fun n ↦ P_seq n x) atTop (𝓝 (P x)) := hP_lim x
  have hP_sa : IsSelfAdjoint P := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun x y ↦
    tendsto_nhds_unique (((hsot x).inner tendsto_const_nhds).congr fun n ↦
      (isSelfAdjoint_of_nonneg (hPseq_nn n)).isSymmetric x y) (tendsto_const_nhds.inner (hsot y))
  have hP_nn : 0 ≤ P := by
    rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_def']
    refine ⟨hP_sa, fun x ↦ ?_⟩
    rw [ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_real]
    exact ge_of_tendsto ((hsot x).inner tendsto_const_nhds) (Filter.Eventually.of_forall fun n ↦ by
      rw [real_inner_comm]
      exact (ContinuousLinearMap.nonneg_iff_isPositive.mp (hPseq_nn n)).inner_nonneg_right x)
  set H_seq : ℕ → U →L[ℝ] U := fun n ↦ controlHessian B R (P_seq n)
  set H := controlHessian B R P
  have hH_sot (u : U) : Tendsto (fun n ↦ H_seq n u) atTop (𝓝 (H u)) := by
    simp only [H_seq, H, controlHessian_apply]
    exact tendsto_const_nhds.add (B.adjoint.continuous.tendsto _ |>.comp (hsot (B u)))
  have hHinv_norm (n : ℕ) : ‖Ring.inverse (H_seq n)‖ ≤ μ⁻¹ :=
    opNorm_ringInverse_le_inv_of_smul_one_le hμ (smul_one_le_controlHessian B (hPseq_nn n) hR)
  have hHinv_sot (u : U) :
      Tendsto (fun n ↦ Ring.inverse (H_seq n) u) atTop (𝓝 (Ring.inverse H u)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    set w : U := Ring.inverse H u
    have hH_unit : IsUnit H := isUnit_controlHessian B hP_nn hμ hR
    have hbound (n : ℕ) :
        ‖Ring.inverse (H_seq n) u - Ring.inverse H u‖ ≤ μ⁻¹ * ‖H_seq n w - H w‖ := by
      have hn_unit : IsUnit (H_seq n) := isUnit_controlHessian B (hPseq_nn n) hμ hR
      have hHw : H w = u := by
        simpa [w, mul_apply_eq_comp] using DFunLike.congr_fun (Ring.mul_inverse_cancel H hH_unit) u
      have hHn_w : Ring.inverse (H_seq n) (H_seq n w) = w := by
        simpa [mul_apply_eq_comp] using
          DFunLike.congr_fun (Ring.inverse_mul_cancel (H_seq n) hn_unit) w
      have hident : Ring.inverse (H_seq n) u - Ring.inverse H u =
          Ring.inverse (H_seq n) (H w - H_seq n w) := by rw [map_sub, hHw, hHn_w]
      rw [hident, norm_sub_rev (H_seq n w) (H w)]
      exact ((Ring.inverse (H_seq n)).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hHinv_norm n) (norm_nonneg _))
    have hlim0 : Tendsto (fun n ↦ μ⁻¹ * ‖H_seq n w - H w‖) atTop (𝓝 0) := by
      simpa using (tendsto_iff_norm_sub_tendsto_zero.mp (hH_sot w)).const_mul μ⁻¹
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound hlim0
  have hdare : riccatiOp A B Q R P = P := by
    ext x
    have hv₁ := hsot (A x)
    have hv₂ := (B.adjoint.continuous.tendsto _).comp hv₁
    have hv₃ := tendsto_apply_of_sot_of_norm_le hHinv_norm hHinv_sot hv₂
    have hv₄ := (B.continuous.tendsto _).comp hv₃
    have hv₅ := tendsto_apply_of_sot_of_norm_le hPseq_norm hsot hv₄
    have hric_lim : Tendsto (fun n ↦ riccatiOp A B Q R (P_seq n) x)
        atTop (𝓝 (riccatiOp A B Q R P x)) := by
      simp only [riccatiOp_apply]
      exact (tendsto_const_nhds.add ((A.adjoint.continuous.tendsto _).comp hv₁)).sub
        ((A.adjoint.continuous.tendsto _).comp hv₅)
    have hshift_lim : Tendsto (fun n ↦ riccatiOp A B Q R (P_seq n) x) atTop (𝓝 (P x)) :=
      ((hsot x).comp (tendsto_add_atTop_nat 1)).congr fun n ↦ congrArg (· x) (hPseq_succ n)
    exact tendsto_nhds_unique hric_lim hshift_lim
  exact ⟨P, ⟨hP_nn, hdare⟩, fun P' ⟨hP'_nn, hdare'⟩ ↦
    eq_of_isDetectable_dare A B hQ hμ hR hDet hP'_nn hP_nn hdare' hdare⟩

end OptimalityAndExistence

end Papers.arxiv_2403_02811.KoopmanLQR
