module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feijie Wu, Xingchen Wang, Yaqing Wang,
   Tianci Liu, Lu Su, Jing Gao, "FIARSE: Model-Heterogeneous Federated Learning via
   Importance-Aware Submodel Extraction", arXiv:2407.19389 (v3),
   https://arxiv.org/abs/2407.19389. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Data.PNat.Basic
public import Papers.arxiv_2407_19389.ConvergenceTheorem

import Mathlib.Analysis.Asymptotics.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Non-Convex Convergence Corollary and Model-Homogeneous Specializations of FIARSE

Formalization of the stepsize specialization `η_s = 1`, `η_l = 1 / (K √T)` for FIARSE
(`main/convergence.tex` §5, Corollary 5.5 `\label{theorem}`, Eq. (5) `\label{eq:corollary}`) in
both explicit non-asymptotic and `Asymptotics.IsBigO` forms (for both the time-averaged expected
squared gradient norm and the minimum over rounds `minExpectedGradNormSq`), together with the
zero-masking (`δ_t = 0`, `θ_i = 0`) and full-participation (`A = N`) specializations of Remark 5.6
(`main/convergence.tex:57-65`).

## Main declarations

- **Minimum expected squared gradient norm over `t < T` (`main/convergence.tex` §5, Eq. (5)
  `\label{eq:corollary}`)**:
  `Papers.«arxiv-2407.19389».minExpectedGradNormSq`,
  `Papers.«arxiv-2407.19389».minExpectedGradNormSq_def`,
  `Papers.«arxiv-2407.19389».minExpectedGradNormSq_le_of_lt`,
  `Papers.«arxiv-2407.19389».exists_lt_eq_minExpectedGradNormSq`,
  `Papers.«arxiv-2407.19389».minExpectedGradNormSq_nonneg`,
  `Papers.«arxiv-2407.19389».minExpectedGradNormSq_le_avg`.
- **Repaired Corollary 5.5 (`main/convergence.tex` §5, `\label{theorem}`, Eq. (5)
  `\label{eq:corollary}`)**:
  `Papers.«arxiv-2407.19389».fiarse_corollary_stepsize_bounds`,
  `Papers.«arxiv-2407.19389».fiarse_corollary_explicit_bound`,
  `Papers.«arxiv-2407.19389».fiarse_corollary_min_explicit_bound`,
  `Papers.«arxiv-2407.19389».fiarse_corollary_isBigO`,
  `Papers.«arxiv-2407.19389».fiarse_corollary_min_isBigO`.
- **Remark 5.6 homogeneous (`δ_t = 0`, `θ_i = 0`) and full-participation (`A = N`) bounds
  (`main/convergence.tex:57-65`)**:
  `Papers.«arxiv-2407.19389».isMaskedReductionAt_zero_of_thresholdMask_zero`,
  `Papers.«arxiv-2407.19389».fiarse_homogeneous_delta_zero_bound`,
  `Papers.«arxiv-2407.19389».fiarse_homogeneous_delta_zero_min_bound`,
  `Papers.«arxiv-2407.19389».fiarse_full_participation_bound`,
  `Papers.«arxiv-2407.19389».fiarse_full_participation_min_bound`.

## Source correspondence

Formalizes `main/convergence.tex` §5, Corollary 5.5 (`\label{theorem}`, Eq. (5)
`\label{eq:corollary}`) and Remark 5.6 (`main/convergence.tex:57-65`) of
`arXiv:2407.19389v3`. Under the repaired local stepsize constraints of Theorem 5.4
(`ConvergenceTheorem.lean`), substituting `η_s = 1` and `η_l = 1 / (K √T)` cancels `K` from
every constraint and yields the `K`-independent communication-horizon threshold
`T ≥ max(8 L^2, 36 A L^2, 81 A^2 L^2, 144 N L^2, (32 N L / A)^2)` (which for `1 ≤ A` reduces to
`max(81 A^2 L^2, (32 N L / A)^2)`), together with the active-block gradient consistency condition
`IsBlockGradConsistent` and block nonemptiness `(Nset t xt b).Nonempty`. See
`README.md#formalization-notes`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace Papers.arxiv_2407_19389

/-! ### Minimum expected squared gradient norm across communication rounds -/

section MinExpectedGradNorm

/-- Minimum over communication rounds `t < T` (`1 ≤ T`) of the expected squared global gradient
norm `𝔼[‖∇F(x_t)‖^2]` along `fiarseTrajectory`. -/
def minExpectedGradNormSq {κ ι β : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    (s : ℕ → EuclideanSpace ℝ ι → Finset β)
    (B : ℕ → EuclideanSpace ℝ ι → β → Finset ι)
    (Nset : ℕ → EuclideanSpace ℝ ι → β → Finset κ)
    (g : κ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (M : ℕ → κ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (θ : ℕ → κ → ℝ) (A K : ℕ) (ηs ηl : ℝ)
    (x0 : EuclideanSpace ℝ ι) (T : ℕ) (hT : 1 ≤ T) : ℝ :=
  (Finset.range T).inf' (Finset.nonempty_range_iff.mpr (Nat.ne_of_gt hT)) fun t ↦
    ∫ ω, ‖globalGrad g (fiarseTrajectory s B Nset g M θ K ηs ηl x0 ω t)‖ ^ 2
      ∂(fiarseUniformRunMeasure κ A T)

/-- Definitional unfolding of `minExpectedGradNormSq`. -/
theorem minExpectedGradNormSq_def {κ ι β : Type*}
    [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    (s : ℕ → EuclideanSpace ℝ ι → Finset β)
    (B : ℕ → EuclideanSpace ℝ ι → β → Finset ι)
    (Nset : ℕ → EuclideanSpace ℝ ι → β → Finset κ)
    (g : κ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (M : ℕ → κ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (θ : ℕ → κ → ℝ) (A K : ℕ) (ηs ηl : ℝ)
    (x0 : EuclideanSpace ℝ ι) (T : ℕ) (hT : 1 ≤ T) :
    minExpectedGradNormSq s B Nset g M θ A K ηs ηl x0 T hT =
      (Finset.range T).inf' (Finset.nonempty_range_iff.mpr (Nat.ne_of_gt hT)) fun t ↦
        ∫ ω, ‖globalGrad g (fiarseTrajectory s B Nset g M θ K ηs ηl x0 ω t)‖ ^ 2
          ∂(fiarseUniformRunMeasure κ A T) := by
  rfl

/-- `minExpectedGradNormSq` is bounded above by the expected squared gradient norm at any round
`t < T`. -/
theorem minExpectedGradNormSq_le_of_lt {κ ι β : Type*}
    [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    (s : ℕ → EuclideanSpace ℝ ι → Finset β)
    (B : ℕ → EuclideanSpace ℝ ι → β → Finset ι)
    (Nset : ℕ → EuclideanSpace ℝ ι → β → Finset κ)
    (g : κ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (M : ℕ → κ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (θ : ℕ → κ → ℝ) (A K : ℕ) (ηs ηl : ℝ)
    (x0 : EuclideanSpace ℝ ι) (T : ℕ) (hT : 1 ≤ T) {t : ℕ} (ht : t < T) :
    minExpectedGradNormSq s B Nset g M θ A K ηs ηl x0 T hT ≤
      ∫ ω, ‖globalGrad g (fiarseTrajectory s B Nset g M θ K ηs ηl x0 ω t)‖ ^ 2
        ∂(fiarseUniformRunMeasure κ A T) := by
  rw [minExpectedGradNormSq_def]
  exact Finset.inf'_le _ (Finset.mem_range.mpr ht)

/-- For every `1 ≤ T`, some communication round `t < T` attains `minExpectedGradNormSq`. -/
theorem exists_lt_eq_minExpectedGradNormSq {κ ι β : Type*}
    [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    (s : ℕ → EuclideanSpace ℝ ι → Finset β)
    (B : ℕ → EuclideanSpace ℝ ι → β → Finset ι)
    (Nset : ℕ → EuclideanSpace ℝ ι → β → Finset κ)
    (g : κ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (M : ℕ → κ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (θ : ℕ → κ → ℝ) (A K : ℕ) (ηs ηl : ℝ)
    (x0 : EuclideanSpace ℝ ι) (T : ℕ) (hT : 1 ≤ T) :
    ∃ t < T,
      (∫ ω, ‖globalGrad g (fiarseTrajectory s B Nset g M θ K ηs ηl x0 ω t)‖ ^ 2
          ∂(fiarseUniformRunMeasure κ A T)) =
        minExpectedGradNormSq s B Nset g M θ A K ηs ηl x0 T hT := by
  rw [minExpectedGradNormSq_def]
  obtain ⟨t, ht, heq⟩ :=
    Finset.exists_mem_eq_inf' (s := Finset.range T)
      (Finset.nonempty_range_iff.mpr (Nat.ne_of_gt hT)) fun t ↦
        ∫ ω, ‖globalGrad g (fiarseTrajectory s B Nset g M θ K ηs ηl x0 ω t)‖ ^ 2
          ∂(fiarseUniformRunMeasure κ A T)
  exact ⟨t, Finset.mem_range.mp ht, heq.symm⟩

/-- `minExpectedGradNormSq` is nonnegative for every `1 ≤ T`. -/
theorem minExpectedGradNormSq_nonneg {κ ι β : Type*}
    [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    (s : ℕ → EuclideanSpace ℝ ι → Finset β)
    (B : ℕ → EuclideanSpace ℝ ι → β → Finset ι)
    (Nset : ℕ → EuclideanSpace ℝ ι → β → Finset κ)
    (g : κ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (M : ℕ → κ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (θ : ℕ → κ → ℝ) (A K : ℕ) (ηs ηl : ℝ)
    (x0 : EuclideanSpace ℝ ι) (T : ℕ) (hT : 1 ≤ T) :
    0 ≤ minExpectedGradNormSq s B Nset g M θ A K ηs ηl x0 T hT := by
  rw [minExpectedGradNormSq_def, Finset.le_inf'_iff]
  intro t _
  exact integral_nonneg fun _ ↦ sq_nonneg _

/-- The minimum expected squared gradient norm across rounds `t < T` is at most the time-averaged
expected squared gradient norm over `Finset.range T`. -/
theorem minExpectedGradNormSq_le_avg {κ ι β : Type*}
    [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    (s : ℕ → EuclideanSpace ℝ ι → Finset β)
    (B : ℕ → EuclideanSpace ℝ ι → β → Finset ι)
    (Nset : ℕ → EuclideanSpace ℝ ι → β → Finset κ)
    (g : κ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (M : ℕ → κ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (θ : ℕ → κ → ℝ) (A K : ℕ) (ηs ηl : ℝ)
    (x0 : EuclideanSpace ℝ ι) (T : ℕ) (hT : 1 ≤ T) :
    minExpectedGradNormSq s B Nset g M θ A K ηs ηl x0 T hT ≤
      (T : ℝ)⁻¹ *
        ∑ t ∈ Finset.range T,
          ∫ ω, ‖globalGrad g (fiarseTrajectory s B Nset g M θ K ηs ηl x0 ω t)‖ ^ 2
            ∂(fiarseUniformRunMeasure κ A T) := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hsum :
      (T : ℝ) * minExpectedGradNormSq s B Nset g M θ A K ηs ηl x0 T hT ≤
        ∑ t ∈ Finset.range T,
          ∫ ω, ‖globalGrad g (fiarseTrajectory s B Nset g M θ K ηs ηl x0 ω t)‖ ^ 2
            ∂(fiarseUniformRunMeasure κ A T) := by
    have hle := Finset.sum_le_sum fun t ht ↦
      minExpectedGradNormSq_le_of_lt s B Nset g M θ A K ηs ηl x0 T hT (Finset.mem_range.mp ht)
    rwa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hle
  have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hT_pos.le)
  rwa [← mul_assoc, inv_mul_cancel₀ hT_pos.ne', one_mul] at hmul

end MinExpectedGradNorm

/-! ### Stepsize schedule `η_s = 1`, `η_l = 1 / (K √T)` and convergence rate bounds -/

section CorollaryBounds

private lemma fiarse_horizon_bounds_of_two {A N T : ℕ} {L : ℝ} (hA1 : 1 ≤ A)
    (hT3 : 81 * (A : ℝ) ^ 2 * L ^ 2 ≤ (T : ℝ))
    (hT5 : (32 * (N : ℝ) * L / (A : ℝ)) ^ 2 ≤ (T : ℝ)) :
    8 * L ^ 2 ≤ (T : ℝ) ∧
      36 * (A : ℝ) * L ^ 2 ≤ (T : ℝ) ∧
      144 * (N : ℝ) * L ^ 2 ≤ (T : ℝ) := by
  have hA_ge : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA1
  have hA_pos : (0 : ℝ) < (A : ℝ) := by positivity
  have hA_sq : (A : ℝ) ≤ (A : ℝ) ^ 2 := by nlinarith
  have h2 : 36 * (A : ℝ) * L ^ 2 ≤ (T : ℝ) := by
    have hmul : 36 * (A : ℝ) * L ^ 2 ≤ 81 * (A : ℝ) ^ 2 * L ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_right hA_sq (sq_nonneg L), sq_nonneg ((A : ℝ) * L)]
    exact hmul.trans hT3
  have h1 : 8 * L ^ 2 ≤ (T : ℝ) := by
    have hmul : 8 * L ^ 2 ≤ 36 * (A : ℝ) * L ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_right hA_ge (sq_nonneg L), sq_nonneg L]
    exact hmul.trans h2
  have h4 : 144 * (N : ℝ) * L ^ 2 ≤ (T : ℝ) := by
    let u : ℝ := 9 * (A : ℝ) * L
    let v : ℝ := 32 * (N : ℝ) * L / (A : ℝ)
    have hu2 : u ^ 2 = 81 * (A : ℝ) ^ 2 * L ^ 2 := by dsimp [u]; ring
    have huv : u * v = 288 * (N : ℝ) * L ^ 2 := by
      dsimp [u, v]
      field_simp [hA_pos.ne']
      ring
    have hnl : 0 ≤ (N : ℝ) * L ^ 2 := by positivity
    nlinarith [sq_nonneg (u - v), hu2, huv, hT3, hT5, hnl]
  exact ⟨h1, h2, h4⟩

/-- Under the stepsize schedule `η_s = 1` and `η_l = 1 / (K √T)`, once `T` satisfies the five
`K`-independent lower bounds `8 L^2 ≤ T`, `36 A L^2 ≤ T`, `81 A^2 L^2 ≤ T`, `144 N L^2 ≤ T`, and
`(32 N L / A)^2 ≤ T` for `1 ≤ A`, `1 ≤ N`, `1 ≤ K`, and `0 < L`, `η_l` is positive and satisfies
all five local stepsize upper bounds simultaneously. -/
theorem fiarse_corollary_stepsize_bounds {A K N T : ℕ} {L : ℝ}
    (hA1 : 1 ≤ A) (hN1 : 1 ≤ N) (hK : 1 ≤ K) (hL : 0 < L)
    (hT1 : 8 * L ^ 2 ≤ (T : ℝ))
    (hT2 : 36 * (A : ℝ) * L ^ 2 ≤ (T : ℝ))
    (hT3 : 81 * (A : ℝ) ^ 2 * L ^ 2 ≤ (T : ℝ))
    (hT4 : 144 * (N : ℝ) * L ^ 2 ≤ (T : ℝ))
    (hT5 : (32 * (N : ℝ) * L / (A : ℝ)) ^ 2 ≤ (T : ℝ)) :
    let ηl := 1 / ((K : ℝ) * Real.sqrt (T : ℝ))
    0 < ηl ∧
      ηl ≤ 1 / (2 * L * Real.sqrt ((K : ℝ) * ((K : ℝ) + 1))) ∧
      ηl ≤ 1 / (6 * (K : ℝ) * L * Real.sqrt (A : ℝ)) ∧
      ηl ≤ 1 / (9 * (A : ℝ) * (K : ℝ) * L) ∧
      ηl ≤ 1 / (12 * (K : ℝ) * L * Real.sqrt (N : ℝ)) ∧
      ηl ≤ (A : ℝ) / (32 * (K : ℝ) * (N : ℝ) * L * 1) := by
  dsimp only
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hA_pos : (0 : ℝ) < (A : ℝ) := Nat.cast_pos.mpr hA1
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hT_pos : (0 : ℝ) < (T : ℝ) := lt_of_lt_of_le (by positivity) hT1
  have hsqrtT_pos : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.mpr hT_pos
  have hK_ge : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  refine ⟨by positivity, ?_, ?_, ?_, ?_, ?_⟩
  · rw [one_div_le_one_div (by positivity) (by positivity)]
    have hsq : (2 * L * Real.sqrt ((K : ℝ) * ((K : ℝ) + 1))) ^ 2 ≤
        ((K : ℝ) * Real.sqrt (T : ℝ)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt hT_pos.le]
      have hK1_le : (K : ℝ) + 1 ≤ 2 * (K : ℝ) := by linarith
      have hKK : (K : ℝ) * ((K : ℝ) + 1) ≤ 2 * (K : ℝ) ^ 2 := by nlinarith
      nlinarith [sq_nonneg L, sq_nonneg (K : ℝ)]
    exact (Real.sqrt_sq (by positivity)).symm.trans_le
      ((Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity)))
  · rw [one_div_le_one_div (by positivity) (by positivity)]
    have hsq : (6 * (K : ℝ) * L * Real.sqrt (A : ℝ)) ^ 2 ≤
        ((K : ℝ) * Real.sqrt (T : ℝ)) ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hA_pos.le, mul_pow, Real.sq_sqrt hT_pos.le]
      nlinarith [sq_nonneg (K : ℝ)]
    exact (Real.sqrt_sq (by positivity)).symm.trans_le
      ((Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity)))
  · rw [one_div_le_one_div (by positivity) (by positivity)]
    have hsq : (9 * (A : ℝ) * (K : ℝ) * L) ^ 2 ≤ ((K : ℝ) * Real.sqrt (T : ℝ)) ^ 2 := by
      simp_rw [mul_pow, Real.sq_sqrt hT_pos.le]
      nlinarith [sq_nonneg (K : ℝ)]
    exact (Real.sqrt_sq (by positivity)).symm.trans_le
      ((Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity)))
  · rw [one_div_le_one_div (by positivity) (by positivity)]
    have hsq : (12 * (K : ℝ) * L * Real.sqrt (N : ℝ)) ^ 2 ≤
        ((K : ℝ) * Real.sqrt (T : ℝ)) ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hN_pos.le, mul_pow, Real.sq_sqrt hT_pos.le]
      nlinarith [sq_nonneg (K : ℝ)]
    exact (Real.sqrt_sq (by positivity)).symm.trans_le
      ((Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity)))
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hsq : (1 * (32 * (K : ℝ) * (N : ℝ) * L * 1)) ^ 2 ≤
        ((A : ℝ) * ((K : ℝ) * Real.sqrt (T : ℝ))) ^ 2 := by
      have hT5' : (32 * (N : ℝ) * L) ^ 2 ≤ (A : ℝ) ^ 2 * (T : ℝ) := by
        rw [div_pow] at hT5
        exact ((div_le_iff₀ (sq_pos_of_pos hA_pos)).mp hT5).trans_eq (mul_comm _ _)
      calc (1 * (32 * (K : ℝ) * (N : ℝ) * L * 1)) ^ 2
          = (K : ℝ) ^ 2 * (32 * (N : ℝ) * L) ^ 2 := by ring
        _ ≤ (K : ℝ) ^ 2 * ((A : ℝ) ^ 2 * (T : ℝ)) :=
            mul_le_mul_of_nonneg_left hT5' (sq_nonneg _)
        _ = ((A : ℝ) * ((K : ℝ) * Real.sqrt (T : ℝ))) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt hT_pos.le]
            ring
    exact (Real.sqrt_sq (by positivity)).symm.trans_le
      ((Real.sqrt_le_sqrt hsq).trans_eq
        (Real.sqrt_sq (by positivity : 0 ≤ (A : ℝ) * ((K : ℝ) * Real.sqrt (T : ℝ)))))

/-- Explicit non-asymptotic average-iterate convergence bound under `η_s = 1` and
`η_l = 1 / (K √T)`: for `T` satisfying the five `K`-independent horizon lower bounds, the
time-averaged expected squared gradient norm is bounded by
`(8 * (globalObjective F x0 - FStar) + 64 * L * sigmaTotSq) * (Fintype.card κ / (A * √T)) +
(32 * Fintype.card κ / T) * ∑ t ∈ Finset.range T, δSq t * 𝔼[‖x_t‖^2]`. -/
theorem fiarse_corollary_explicit_bound {κ ι β : Type*}
    [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    {s : ℕ → EuclideanSpace ℝ ι → Finset β}
    {B : ℕ → EuclideanSpace ℝ ι → β → Finset ι}
    {Nset : ℕ → EuclideanSpace ℝ ι → β → Finset κ}
    {F : κ → EuclideanSpace ℝ ι → ℝ}
    {g : κ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {M : ℕ → κ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {θ : ℕ → κ → ℝ} {σSq : ℕ → β → ℝ} {δSq : ℕ → ℝ}
    {A K T : ℕ} {L FStar sigmaTotSq : ℝ} {x0 : EuclideanSpace ℝ ι}
    (hA1 : 1 ≤ A) (hAN : A ≤ Fintype.card κ) (hK : 1 ≤ K) (hL : 0 < L)
    (hT1 : 8 * L ^ 2 ≤ (T : ℝ))
    (hT2 : 36 * (A : ℝ) * L ^ 2 ≤ (T : ℝ))
    (hT3 : 81 * (A : ℝ) ^ 2 * L ^ 2 ≤ (T : ℝ))
    (hT4 : 144 * (Fintype.card κ : ℝ) * L ^ 2 ≤ (T : ℝ))
    (hT5 : (32 * (Fintype.card κ : ℝ) * L / (A : ℝ)) ^ 2 ≤ (T : ℝ))
    (hFStar : ∀ x : EuclideanSpace ℝ ι, FStar ≤ globalObjective F x)
    (hFsmooth : ∀ i : κ, TauCeti.HasLipschitzGrad L (F i) (g i))
    (hsigma_tot : ∀ t < T, ∀ ω : Fin T → Finset κ,
      let xt := fiarseTrajectory s B Nset g M θ K 1 (1 / ((K : ℝ) * Real.sqrt (T : ℝ))) x0 ω t
      ∑ b ∈ s t xt, σSq t b ≤ sigmaTotSq)
    (hN : ∀ t < T, ∀ ω : Fin T → Finset κ,
      let xt := fiarseTrajectory s B Nset g M θ K 1 (1 / ((K : ℝ) * Real.sqrt (T : ℝ))) x0 ω t
      ∀ b ∈ s t xt, (Nset t xt b).Nonempty)
    (hsmooth : ∀ t < T, IsMaskedLSmooth L g (M t) (θ t))
    (hvar : ∀ t < T, ∀ ω : Fin T → Finset κ,
      let xt := fiarseTrajectory s B Nset g M θ K 1 (1 / ((K : ℝ) * Real.sqrt (T : ℝ))) x0 ω t
      IsBoundedBlockVariance (s t xt) (B t xt) (Nset t xt) g (σSq t))
    (hred : ∀ t < T, ∀ ω : Fin T → Finset κ,
      let xt := fiarseTrajectory s B Nset g M θ K 1 (1 / ((K : ℝ) * Real.sqrt (T : ℝ))) x0 ω t
      IsMaskedReductionAt g (M t) (θ t) (δSq t) xt)
    (halign : ∀ t < T, ∀ ω : Fin T → Finset κ,
      let xt := fiarseTrajectory s B Nset g M θ K 1 (1 / ((K : ℝ) * Real.sqrt (T : ℝ))) x0 ω t
      IsBlockMaskAligned (s t xt) (B t xt) (Nset t xt) (M t) xt)
    (hcons : ∀ t < T, ∀ ω : Fin T → Finset κ,
      let xt := fiarseTrajectory s B Nset g M θ K 1 (1 / ((K : ℝ) * Real.sqrt (T : ℝ))) x0 ω t
      IsBlockGradConsistent (s t xt) (B t xt) (Nset t xt) g xt) :
    let ηl := 1 / ((K : ℝ) * Real.sqrt (T : ℝ))
    (T : ℝ)⁻¹ *
        ∑ t ∈ Finset.range T,
          ∫ ω, ‖globalGrad g (fiarseTrajectory s B Nset g M θ K 1 ηl x0 ω t)‖ ^ 2
            ∂(fiarseUniformRunMeasure κ A T) ≤
      (8 * (globalObjective F x0 - FStar) + 64 * L * sigmaTotSq) *
          ((Fintype.card κ : ℝ) / ((A : ℝ) * Real.sqrt (T : ℝ))) +
        (32 * (Fintype.card κ : ℝ) / (T : ℝ)) *
          ∑ t ∈ Finset.range T,
            (δSq t) *
              ∫ ω, ‖fiarseTrajectory s B Nset g M θ K 1 ηl x0 ω t‖ ^ 2
                ∂(fiarseUniformRunMeasure κ A T) := by
  dsimp only
  have hcard_ge : 1 ≤ Fintype.card κ := hA1.trans hAN
  have : Nonempty κ := Fintype.card_pos_iff.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hcard_ge)
  have hT_pos_real : (0 : ℝ) < (T : ℝ) := lt_of_lt_of_le (by positivity) hT1
  have hT : 1 ≤ T := Nat.cast_pos.mp hT_pos_real
  obtain ⟨hηl_pos, hηl1, hηl2, hηl3, hηl4, hηl5⟩ :=
    fiarse_corollary_stepsize_bounds (K := K) hA1 hcard_ge hK hL hT1 hT2 hT3 hT4 hT5
  have hthm := fiarse_nonconvex_convergence_avg hT hA1 hAN hK hL zero_lt_one hηl_pos
    hηl1 hηl2 hηl3 hηl4 hηl5 hFStar hFsmooth hsigma_tot
    hN hsmooth hvar hred halign hcons
  have hA_pos : (0 : ℝ) < (A : ℝ) := Nat.cast_pos.mpr hA1
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hsqrtT_pos : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.mpr hT_pos_real
  have hT_eq : Real.sqrt (T : ℝ) * Real.sqrt (T : ℝ) = (T : ℝ) := Real.mul_self_sqrt hT_pos_real.le
  have hrhs_eq :
      (8 * (globalObjective F x0 - FStar) * (Fintype.card κ : ℝ)) /
          (1 * (1 / ((K : ℝ) * Real.sqrt (T : ℝ))) * (K : ℝ) * (A : ℝ) * (T : ℝ)) +
        (64 * (Fintype.card κ : ℝ) / (A : ℝ)) * 1 *
          (1 / ((K : ℝ) * Real.sqrt (T : ℝ))) * (K : ℝ) * L * sigmaTotSq =
      (8 * (globalObjective F x0 - FStar) + 64 * L * sigmaTotSq) *
        ((Fintype.card κ : ℝ) / ((A : ℝ) * Real.sqrt (T : ℝ))) := by
    calc (8 * (globalObjective F x0 - FStar) * (Fintype.card κ : ℝ)) /
            (1 * (1 / ((K : ℝ) * Real.sqrt (T : ℝ))) * (K : ℝ) * (A : ℝ) * (T : ℝ)) +
          (64 * (Fintype.card κ : ℝ) / (A : ℝ)) * 1 *
            (1 / ((K : ℝ) * Real.sqrt (T : ℝ))) * (K : ℝ) * L * sigmaTotSq
        = (8 * (globalObjective F x0 - FStar) * (Fintype.card κ : ℝ) * Real.sqrt (T : ℝ)) /
            ((A : ℝ) * (Real.sqrt (T : ℝ) * Real.sqrt (T : ℝ))) +
          (64 * L * sigmaTotSq) * ((Fintype.card κ : ℝ) / ((A : ℝ) * Real.sqrt (T : ℝ))) := by
          rw [hT_eq]
          field_simp [hK_pos.ne', hA_pos.ne', hsqrtT_pos.ne']
      _ = (8 * (globalObjective F x0 - FStar) + 64 * L * sigmaTotSq) *
            ((Fintype.card κ : ℝ) / ((A : ℝ) * Real.sqrt (T : ℝ))) := by
          field_simp [hA_pos.ne', hsqrtT_pos.ne']
  refine hthm.trans_eq ?_
  rw [hrhs_eq]

/-- Explicit non-asymptotic minimum-over-rounds convergence bound under `η_s = 1` and
`η_l = 1 / (K √T)`: under the hypotheses of `fiarse_corollary_explicit_bound`,
`minExpectedGradNormSq` satisfies the same `O(N / (A √T)) + O((N / T) ∑_{t < T} δ_t^2 𝔼[‖x_t‖^2])`
upper bound. -/
theorem fiarse_corollary_min_explicit_bound {κ ι β : Type*}
    [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    {s : ℕ → EuclideanSpace ℝ ι → Finset β}
    {B : ℕ → EuclideanSpace ℝ ι → β → Finset ι}
    {Nset : ℕ → EuclideanSpace ℝ ι → β → Finset κ}
    {F : κ → EuclideanSpace ℝ ι → ℝ}
    {g : κ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {M : ℕ → κ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {θ : ℕ → κ → ℝ} {σSq : ℕ → β → ℝ} {δSq : ℕ → ℝ}
    {A K T : ℕ} {L FStar sigmaTotSq : ℝ} {x0 : EuclideanSpace ℝ ι}
    (hA1 : 1 ≤ A) (hAN : A ≤ Fintype.card κ) (hK : 1 ≤ K) (hL : 0 < L)
    (hT1 : 8 * L ^ 2 ≤ (T : ℝ))
    (hT2 : 36 * (A : ℝ) * L ^ 2 ≤ (T : ℝ))
    (hT3 : 81 * (A : ℝ) ^ 2 * L ^ 2 ≤ (T : ℝ))
    (hT4 : 144 * (Fintype.card κ : ℝ) * L ^ 2 ≤ (T : ℝ))
    (hT5 : (32 * (Fintype.card κ : ℝ) * L / (A : ℝ)) ^ 2 ≤ (T : ℝ))
    (hFStar : ∀ x : EuclideanSpace ℝ ι, FStar ≤ globalObjective F x)
    (hFsmooth : ∀ i : κ, TauCeti.HasLipschitzGrad L (F i) (g i))
    (hsigma_tot : ∀ t < T, ∀ ω : Fin T → Finset κ,
      let xt := fiarseTrajectory s B Nset g M θ K 1 (1 / ((K : ℝ) * Real.sqrt (T : ℝ))) x0 ω t
      ∑ b ∈ s t xt, σSq t b ≤ sigmaTotSq)
    (hN : ∀ t < T, ∀ ω : Fin T → Finset κ,
      let xt := fiarseTrajectory s B Nset g M θ K 1 (1 / ((K : ℝ) * Real.sqrt (T : ℝ))) x0 ω t
      ∀ b ∈ s t xt, (Nset t xt b).Nonempty)
    (hsmooth : ∀ t < T, IsMaskedLSmooth L g (M t) (θ t))
    (hvar : ∀ t < T, ∀ ω : Fin T → Finset κ,
      let xt := fiarseTrajectory s B Nset g M θ K 1 (1 / ((K : ℝ) * Real.sqrt (T : ℝ))) x0 ω t
      IsBoundedBlockVariance (s t xt) (B t xt) (Nset t xt) g (σSq t))
    (hred : ∀ t < T, ∀ ω : Fin T → Finset κ,
      let xt := fiarseTrajectory s B Nset g M θ K 1 (1 / ((K : ℝ) * Real.sqrt (T : ℝ))) x0 ω t
      IsMaskedReductionAt g (M t) (θ t) (δSq t) xt)
    (halign : ∀ t < T, ∀ ω : Fin T → Finset κ,
      let xt := fiarseTrajectory s B Nset g M θ K 1 (1 / ((K : ℝ) * Real.sqrt (T : ℝ))) x0 ω t
      IsBlockMaskAligned (s t xt) (B t xt) (Nset t xt) (M t) xt)
    (hcons : ∀ t < T, ∀ ω : Fin T → Finset κ,
      let xt := fiarseTrajectory s B Nset g M θ K 1 (1 / ((K : ℝ) * Real.sqrt (T : ℝ))) x0 ω t
      IsBlockGradConsistent (s t xt) (B t xt) (Nset t xt) g xt) :
    let ηl := 1 / ((K : ℝ) * Real.sqrt (T : ℝ))
    minExpectedGradNormSq s B Nset g M θ A K 1 ηl x0 T
        (Nat.cast_pos.mp ((mul_pos Nat.ofNat_pos (sq_pos_of_pos hL)).trans_le hT1)) ≤
      (8 * (globalObjective F x0 - FStar) + 64 * L * sigmaTotSq) *
          ((Fintype.card κ : ℝ) / ((A : ℝ) * Real.sqrt (T : ℝ))) +
        (32 * (Fintype.card κ : ℝ) / (T : ℝ)) *
          ∑ t ∈ Finset.range T,
            (δSq t) *
              ∫ ω, ‖fiarseTrajectory s B Nset g M θ K 1 ηl x0 ω t‖ ^ 2
                ∂(fiarseUniformRunMeasure κ A T) := by
  exact (minExpectedGradNormSq_le_avg s B Nset g M θ A K 1
    (1 / ((K : ℝ) * Real.sqrt (T : ℝ))) x0 T
    (Nat.cast_pos.mp ((mul_pos Nat.ofNat_pos (sq_pos_of_pos hL)).trans_le hT1))).trans
    (fiarse_corollary_explicit_bound hA1 hAN hK hL hT1 hT2 hT3 hT4 hT5
      hFStar hFsmooth hsigma_tot hN hsmooth hvar hred halign hcons)

/-- Asymptotic `=O[atTop]` bound on the time-averaged expected squared gradient norm as `T → ∞`
under `η_s = 1` and `η_l = 1 / (K √T)`: if the trajectory assumptions hold for all sufficiently
large `T : ℕ`, then the time-averaged expected squared gradient norm is
`=O[atTop]` of `N / (A √T) + (N / T) ∑_{t < T} δ_t^2 𝔼[‖x_t‖^2]`. -/
theorem fiarse_corollary_isBigO {κ ι β : Type*}
    [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    {s : ℕ → EuclideanSpace ℝ ι → Finset β}
    {B : ℕ → EuclideanSpace ℝ ι → β → Finset ι}
    {Nset : ℕ → EuclideanSpace ℝ ι → β → Finset κ}
    {F : κ → EuclideanSpace ℝ ι → ℝ}
    {g : κ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {M : ℕ → κ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {θ : ℕ → κ → ℝ} {σSq : ℕ → β → ℝ} {δSq : ℕ → ℝ}
    {A K : ℕ} {L FStar sigmaTotSq : ℝ} {x0 : EuclideanSpace ℝ ι}
    (hA1 : 1 ≤ A) (hAN : A ≤ Fintype.card κ) (hK : 1 ≤ K) (hL : 0 < L)
    (hFStar : ∀ x : EuclideanSpace ℝ ι, FStar ≤ globalObjective F x)
    (hFsmooth : ∀ i : κ, TauCeti.HasLipschitzGrad L (F i) (g i))
    (h_ev : ∀ᶠ T : ℕ in atTop,
      let ηl := 1 / ((K : ℝ) * Real.sqrt (T : ℝ))
      (∀ t < T, ∀ ω : Fin T → Finset κ,
        let xt := fiarseTrajectory s B Nset g M θ K 1 ηl x0 ω t
        ∑ b ∈ s t xt, σSq t b ≤ sigmaTotSq) ∧
      (∀ t < T, ∀ ω : Fin T → Finset κ,
        let xt := fiarseTrajectory s B Nset g M θ K 1 ηl x0 ω t
        ∀ b ∈ s t xt, (Nset t xt b).Nonempty) ∧
      (∀ t < T, IsMaskedLSmooth L g (M t) (θ t)) ∧
      (∀ t < T, ∀ ω : Fin T → Finset κ,
        let xt := fiarseTrajectory s B Nset g M θ K 1 ηl x0 ω t
        IsBoundedBlockVariance (s t xt) (B t xt) (Nset t xt) g (σSq t)) ∧
      (∀ t < T, ∀ ω : Fin T → Finset κ,
        let xt := fiarseTrajectory s B Nset g M θ K 1 ηl x0 ω t
        IsMaskedReductionAt g (M t) (θ t) (δSq t) xt) ∧
      (∀ t < T, ∀ ω : Fin T → Finset κ,
        let xt := fiarseTrajectory s B Nset g M θ K 1 ηl x0 ω t
        IsBlockMaskAligned (s t xt) (B t xt) (Nset t xt) (M t) xt) ∧
      (∀ t < T, ∀ ω : Fin T → Finset κ,
        let xt := fiarseTrajectory s B Nset g M θ K 1 ηl x0 ω t
        IsBlockGradConsistent (s t xt) (B t xt) (Nset t xt) g xt)) :
    (fun T : ℕ ↦
        let ηl := 1 / ((K : ℝ) * Real.sqrt (T : ℝ))
        (T : ℝ)⁻¹ *
          ∑ t ∈ Finset.range T,
            ∫ ω, ‖globalGrad g (fiarseTrajectory s B Nset g M θ K 1 ηl x0 ω t)‖ ^ 2
              ∂(fiarseUniformRunMeasure κ A T)) =O[atTop]
      (fun T : ℕ ↦
        let ηl := 1 / ((K : ℝ) * Real.sqrt (T : ℝ))
        (Fintype.card κ : ℝ) / ((A : ℝ) * Real.sqrt (T : ℝ)) +
          ((Fintype.card κ : ℝ) / (T : ℝ)) *
            ∑ t ∈ Finset.range T,
              (δSq t) *
                ∫ ω, ‖fiarseTrajectory s B Nset g M θ K 1 ηl x0 ω t‖ ^ 2
                  ∂(fiarseUniformRunMeasure κ A T)) := by
  let M0 : ℝ := max (81 * (A : ℝ) ^ 2 * L ^ 2)
    ((32 * (Fintype.card κ : ℝ) * L / (A : ℝ)) ^ 2)
  let T0 : ℕ := Nat.ceil M0 + 1
  let c : ℝ := max (max (8 * (globalObjective F x0 - FStar) + 64 * L * sigmaTotSq) 32) 1
  rw [Asymptotics.isBigO_iff]
  refine ⟨c, ?_⟩
  filter_upwards [h_ev, eventually_ge_atTop T0] with T hT_cond hT_ge
  rcases hT_cond with ⟨hsig, hN, hsm, hvar, hred, halign, hcons⟩
  have hM0_le : M0 ≤ (T : ℝ) := by
    have h1 : (T0 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT_ge
    have hceil := Nat.le_ceil M0
    have hceil' : M0 ≤ (T0 : ℝ) := by
      dsimp only [T0]
      push_cast
      linarith
    exact hceil'.trans h1
  have hT3 : 81 * (A : ℝ) ^ 2 * L ^ 2 ≤ (T : ℝ) := (le_max_left _ _).trans hM0_le
  have hT5 : (32 * (Fintype.card κ : ℝ) * L / (A : ℝ)) ^ 2 ≤ (T : ℝ) :=
    (le_max_right _ _).trans hM0_le
  obtain ⟨hT1, hT2, hT4⟩ := fiarse_horizon_bounds_of_two hA1 hT3 hT5
  have hexp := fiarse_corollary_explicit_bound hA1 hAN hK hL hT1 hT2 hT3 hT4 hT5
    hFStar hFsmooth hsig hN hsm hvar hred halign hcons
  dsimp only
  have hT_pos : (0 : ℝ) < (T : ℝ) := lt_of_lt_of_le (by positivity) hT1
  have hlhs_nonneg :
      0 ≤ (T : ℝ)⁻¹ *
        ∑ t ∈ Finset.range T,
          ∫ ω, ‖globalGrad g (fiarseTrajectory s B Nset g M θ K 1
            (1 / ((K : ℝ) * Real.sqrt (T : ℝ))) x0 ω t)‖ ^ 2
            ∂(fiarseUniformRunMeasure κ A T) := by
    refine mul_nonneg (inv_nonneg.mpr hT_pos.le) (Finset.sum_nonneg fun t _ ↦ ?_)
    exact integral_nonneg fun _ ↦ sq_nonneg _
  have hterm1_nonneg :
      0 ≤ (Fintype.card κ : ℝ) / ((A : ℝ) * Real.sqrt (T : ℝ)) := by positivity
  have hterm2_nonneg :
      0 ≤ ((Fintype.card κ : ℝ) / (T : ℝ)) *
        ∑ t ∈ Finset.range T,
          (δSq t) *
            ∫ ω, ‖fiarseTrajectory s B Nset g M θ K 1
              (1 / ((K : ℝ) * Real.sqrt (T : ℝ))) x0 ω t‖ ^ 2
              ∂(fiarseUniformRunMeasure κ A T) := by
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun t ht_mem ↦ ?_)
    have ht : t < T := Finset.mem_range.mp ht_mem
    have hδ_nonneg : 0 ≤ δSq t := (hred t ht (fun _ ↦ ∅)).1
    exact mul_nonneg hδ_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
  have hc1 : 8 * (globalObjective F x0 - FStar) + 64 * L * sigmaTotSq ≤ c :=
    (le_max_left _ _).trans (le_max_left _ _)
  have hc2 : (32 : ℝ) ≤ c :=
    (le_max_right _ _).trans (le_max_left _ _)
  rw [Real.norm_of_nonneg hlhs_nonneg, Real.norm_of_nonneg (add_nonneg hterm1_nonneg hterm2_nonneg)]
  refine hexp.trans ?_
  calc (8 * (globalObjective F x0 - FStar) + 64 * L * sigmaTotSq) *
          ((Fintype.card κ : ℝ) / ((A : ℝ) * Real.sqrt (T : ℝ))) +
        (32 * (Fintype.card κ : ℝ) / (T : ℝ)) *
          ∑ t ∈ Finset.range T,
            (δSq t) *
              ∫ ω, ‖fiarseTrajectory s B Nset g M θ K 1
                (1 / ((K : ℝ) * Real.sqrt (T : ℝ))) x0 ω t‖ ^ 2
                ∂(fiarseUniformRunMeasure κ A T)
      ≤ c * ((Fintype.card κ : ℝ) / ((A : ℝ) * Real.sqrt (T : ℝ))) +
          c * (((Fintype.card κ : ℝ) / (T : ℝ)) *
            ∑ t ∈ Finset.range T,
              (δSq t) *
                ∫ ω, ‖fiarseTrajectory s B Nset g M θ K 1
                  (1 / ((K : ℝ) * Real.sqrt (T : ℝ))) x0 ω t‖ ^ 2
                  ∂(fiarseUniformRunMeasure κ A T)) := by
        refine add_le_add (mul_le_mul_of_nonneg_right hc1 hterm1_nonneg) ?_
        have hrew2 :
            (32 * (Fintype.card κ : ℝ) / (T : ℝ)) *
              ∑ t ∈ Finset.range T,
                (δSq t) *
                  ∫ ω, ‖fiarseTrajectory s B Nset g M θ K 1
                    (1 / ((K : ℝ) * Real.sqrt (T : ℝ))) x0 ω t‖ ^ 2
                    ∂(fiarseUniformRunMeasure κ A T) =
            32 * (((Fintype.card κ : ℝ) / (T : ℝ)) *
              ∑ t ∈ Finset.range T,
                (δSq t) *
                  ∫ ω, ‖fiarseTrajectory s B Nset g M θ K 1
                    (1 / ((K : ℝ) * Real.sqrt (T : ℝ))) x0 ω t‖ ^ 2
                    ∂(fiarseUniformRunMeasure κ A T)) := by ring
        rw [hrew2]
        exact mul_le_mul_of_nonneg_right hc2 hterm2_nonneg
    _ = _ := by ring

/-- Asymptotic `=O[atTop]` bound on `minExpectedGradNormSq` over positive horizons `T : ℕ+` under
`η_s = 1` and `η_l = 1 / (K √T)`: if the trajectory assumptions hold for all sufficiently large
`T : ℕ+`, then `minExpectedGradNormSq` is `=O[atTop]` of
`N / (A √T) + (N / T) ∑_{t < T} δ_t^2 𝔼[‖x_t‖^2]`. -/
theorem fiarse_corollary_min_isBigO {κ ι β : Type*}
    [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    {s : ℕ → EuclideanSpace ℝ ι → Finset β}
    {B : ℕ → EuclideanSpace ℝ ι → β → Finset ι}
    {Nset : ℕ → EuclideanSpace ℝ ι → β → Finset κ}
    {F : κ → EuclideanSpace ℝ ι → ℝ}
    {g : κ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {M : ℕ → κ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {θ : ℕ → κ → ℝ} {σSq : ℕ → β → ℝ} {δSq : ℕ → ℝ}
    {A K : ℕ} {L FStar sigmaTotSq : ℝ} {x0 : EuclideanSpace ℝ ι}
    (hA1 : 1 ≤ A) (hAN : A ≤ Fintype.card κ) (hK : 1 ≤ K) (hL : 0 < L)
    (hFStar : ∀ x : EuclideanSpace ℝ ι, FStar ≤ globalObjective F x)
    (hFsmooth : ∀ i : κ, TauCeti.HasLipschitzGrad L (F i) (g i))
    (h_ev : ∀ᶠ T : ℕ+ in atTop,
      let ηl := 1 / ((K : ℝ) * Real.sqrt (T : ℝ))
      (∀ t < (T : ℕ), ∀ ω : Fin (T : ℕ) → Finset κ,
        let xt := fiarseTrajectory s B Nset g M θ K 1 ηl x0 ω t
        ∑ b ∈ s t xt, σSq t b ≤ sigmaTotSq) ∧
      (∀ t < (T : ℕ), ∀ ω : Fin (T : ℕ) → Finset κ,
        let xt := fiarseTrajectory s B Nset g M θ K 1 ηl x0 ω t
        ∀ b ∈ s t xt, (Nset t xt b).Nonempty) ∧
      (∀ t < (T : ℕ), IsMaskedLSmooth L g (M t) (θ t)) ∧
      (∀ t < (T : ℕ), ∀ ω : Fin (T : ℕ) → Finset κ,
        let xt := fiarseTrajectory s B Nset g M θ K 1 ηl x0 ω t
        IsBoundedBlockVariance (s t xt) (B t xt) (Nset t xt) g (σSq t)) ∧
      (∀ t < (T : ℕ), ∀ ω : Fin (T : ℕ) → Finset κ,
        let xt := fiarseTrajectory s B Nset g M θ K 1 ηl x0 ω t
        IsMaskedReductionAt g (M t) (θ t) (δSq t) xt) ∧
      (∀ t < (T : ℕ), ∀ ω : Fin (T : ℕ) → Finset κ,
        let xt := fiarseTrajectory s B Nset g M θ K 1 ηl x0 ω t
        IsBlockMaskAligned (s t xt) (B t xt) (Nset t xt) (M t) xt) ∧
      (∀ t < (T : ℕ), ∀ ω : Fin (T : ℕ) → Finset κ,
        let xt := fiarseTrajectory s B Nset g M θ K 1 ηl x0 ω t
        IsBlockGradConsistent (s t xt) (B t xt) (Nset t xt) g xt)) :
    (fun T : ℕ+ ↦
        let ηl := 1 / ((K : ℝ) * Real.sqrt (T : ℝ))
        minExpectedGradNormSq s B Nset g M θ A K 1 ηl x0 (T : ℕ) T.pos) =O[atTop]
      (fun T : ℕ+ ↦
        let ηl := 1 / ((K : ℝ) * Real.sqrt (T : ℝ))
        (Fintype.card κ : ℝ) / ((A : ℝ) * Real.sqrt (T : ℝ)) +
          ((Fintype.card κ : ℝ) / (T : ℝ)) *
            ∑ t ∈ Finset.range (T : ℕ),
              (δSq t) *
                ∫ ω, ‖fiarseTrajectory s B Nset g M θ K 1 ηl x0 ω t‖ ^ 2
                  ∂(fiarseUniformRunMeasure κ A (T : ℕ))) := by
  let M0 : ℝ := max (81 * (A : ℝ) ^ 2 * L ^ 2)
    ((32 * (Fintype.card κ : ℝ) * L / (A : ℝ)) ^ 2)
  let T0 : ℕ+ := ⟨Nat.ceil M0 + 1, Nat.succ_pos _⟩
  let c : ℝ := max (max (8 * (globalObjective F x0 - FStar) + 64 * L * sigmaTotSq) 32) 1
  rw [Asymptotics.isBigO_iff]
  refine ⟨c, ?_⟩
  filter_upwards [h_ev, eventually_ge_atTop T0] with T hT_cond hT_ge
  rcases hT_cond with ⟨hsig, hN, hsm, hvar, hred, halign, hcons⟩
  have hT_ge_nat : (T0 : ℕ) ≤ (T : ℕ) := Subtype.coe_le_coe.mpr hT_ge
  have hM0_le : M0 ≤ ((T : ℕ) : ℝ) := by
    have h1 : ((T0 : ℕ) : ℝ) ≤ ((T : ℕ) : ℝ) := by exact_mod_cast hT_ge_nat
    have hceil := Nat.le_ceil M0
    have hceil' : M0 ≤ ((T0 : ℕ) : ℝ) := by
      change M0 ≤ ((Nat.ceil M0 + 1 : ℕ) : ℝ)
      push_cast
      linarith
    exact hceil'.trans h1
  have hT3 : 81 * (A : ℝ) ^ 2 * L ^ 2 ≤ ((T : ℕ) : ℝ) := (le_max_left _ _).trans hM0_le
  have hT5 : (32 * (Fintype.card κ : ℝ) * L / (A : ℝ)) ^ 2 ≤ ((T : ℕ) : ℝ) :=
    (le_max_right _ _).trans hM0_le
  obtain ⟨hT1, hT2, hT4⟩ := fiarse_horizon_bounds_of_two hA1 hT3 hT5
  have hmin_exp := fiarse_corollary_min_explicit_bound hA1 hAN hK hL hT1 hT2 hT3 hT4 hT5
    hFStar hFsmooth hsig hN hsm hvar hred halign hcons
  dsimp only at hmin_exp ⊢
  have hlhs_nonneg := minExpectedGradNormSq_nonneg s B Nset g M θ A K 1
    (1 / ((K : ℝ) * Real.sqrt ((T : ℕ) : ℝ))) x0 (T : ℕ) T.pos
  have hterm1_nonneg :
      0 ≤ (Fintype.card κ : ℝ) / ((A : ℝ) * Real.sqrt ((T : ℕ) : ℝ)) := by positivity
  have hterm2_nonneg :
      0 ≤ ((Fintype.card κ : ℝ) / ((T : ℕ) : ℝ)) *
        ∑ t ∈ Finset.range (T : ℕ),
          (δSq t) *
            ∫ ω, ‖fiarseTrajectory s B Nset g M θ K 1
              (1 / ((K : ℝ) * Real.sqrt ((T : ℕ) : ℝ))) x0 ω t‖ ^ 2
              ∂(fiarseUniformRunMeasure κ A (T : ℕ)) := by
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun t ht_mem ↦ ?_)
    have ht : t < (T : ℕ) := Finset.mem_range.mp ht_mem
    have hδ_nonneg : 0 ≤ δSq t := (hred t ht (fun _ ↦ ∅)).1
    exact mul_nonneg hδ_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
  have hc1 : 8 * (globalObjective F x0 - FStar) + 64 * L * sigmaTotSq ≤ c :=
    (le_max_left _ _).trans (le_max_left _ _)
  have hc2 : (32 : ℝ) ≤ c :=
    (le_max_right _ _).trans (le_max_left _ _)
  rw [Real.norm_of_nonneg hlhs_nonneg, Real.norm_of_nonneg (add_nonneg hterm1_nonneg hterm2_nonneg)]
  refine hmin_exp.trans ?_
  calc (8 * (globalObjective F x0 - FStar) + 64 * L * sigmaTotSq) *
          ((Fintype.card κ : ℝ) / ((A : ℝ) * Real.sqrt ((T : ℕ) : ℝ))) +
        (32 * (Fintype.card κ : ℝ) / ((T : ℕ) : ℝ)) *
          ∑ t ∈ Finset.range (T : ℕ),
            (δSq t) *
              ∫ ω, ‖fiarseTrajectory s B Nset g M θ K 1
                (1 / ((K : ℝ) * Real.sqrt ((T : ℕ) : ℝ))) x0 ω t‖ ^ 2
                ∂(fiarseUniformRunMeasure κ A (T : ℕ))
      ≤ c * ((Fintype.card κ : ℝ) / ((A : ℝ) * Real.sqrt ((T : ℕ) : ℝ))) +
          c * (((Fintype.card κ : ℝ) / ((T : ℕ) : ℝ)) *
            ∑ t ∈ Finset.range (T : ℕ),
              (δSq t) *
                ∫ ω, ‖fiarseTrajectory s B Nset g M θ K 1
                  (1 / ((K : ℝ) * Real.sqrt ((T : ℕ) : ℝ))) x0 ω t‖ ^ 2
                  ∂(fiarseUniformRunMeasure κ A (T : ℕ))) := by
        refine add_le_add (mul_le_mul_of_nonneg_right hc1 hterm1_nonneg) ?_
        have hrew2 :
            (32 * (Fintype.card κ : ℝ) / ((T : ℕ) : ℝ)) *
              ∑ t ∈ Finset.range (T : ℕ),
                (δSq t) *
                  ∫ ω, ‖fiarseTrajectory s B Nset g M θ K 1
                    (1 / ((K : ℝ) * Real.sqrt ((T : ℕ) : ℝ))) x0 ω t‖ ^ 2
                    ∂(fiarseUniformRunMeasure κ A (T : ℕ)) =
            32 * (((Fintype.card κ : ℝ) / ((T : ℕ) : ℝ)) *
              ∑ t ∈ Finset.range (T : ℕ),
                (δSq t) *
                  ∫ ω, ‖fiarseTrajectory s B Nset g M θ K 1
                    (1 / ((K : ℝ) * Real.sqrt ((T : ℕ) : ℝ))) x0 ω t‖ ^ 2
                    ∂(fiarseUniformRunMeasure κ A (T : ℕ))) := by ring
        rw [hrew2]
        exact mul_le_mul_of_nonneg_right hc2 hterm2_nonneg
    _ = _ := by ring

end CorollaryBounds

/-! ### Zero-masking (`δ_t = 0`, `θ_i = 0`) and full-participation (`A = N`) specializations -/

section HomogeneousAndFullParticipation

/-- When every client sets its importance threshold to `θ_i = 0` and uses `thresholdMask 0` (the
all-ones full-model mask), the mask-incurred gradient error vanishes identically (`δSq = 0`). -/
theorem isMaskedReductionAt_zero_of_thresholdMask_zero {κ ι : Type*} [Fintype ι]
    (g : κ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ ι) :
    IsMaskedReductionAt g (fun _ ↦ thresholdMask 0) (fun _ ↦ 0) 0 x := by
  rw [isMaskedReductionAt_iff]
  refine ⟨le_rfl, zero_lt_one, fun i ↦ ?_⟩
  have hones : ∀ j : ι, thresholdMask 0 x j = 1 := fun j ↦ by simp
  have hhad : hadamard (g i x) (thresholdMask 0 x) = g i x := by
    ext j
    simp
  rw [hhad, tcbGrad_eq_of_mask_one (g i) (thresholdMask 0) hones, sub_self]
  simp

/-- Zero-masking specialization for the time-averaged expected squared gradient norm: when
`IsMaskedReductionAt g (M t) (θ t) 0 xt` holds along the trajectory, the mask-error sum vanishes
and the time-averaged expected squared gradient norm is bounded by
`(8 * (globalObjective F x0 - FStar) + 64 * L * sigmaTotSq) * (Fintype.card κ / (A * √T))`. -/
theorem fiarse_homogeneous_delta_zero_bound {κ ι β : Type*}
    [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    {s : ℕ → EuclideanSpace ℝ ι → Finset β}
    {B : ℕ → EuclideanSpace ℝ ι → β → Finset ι}
    {Nset : ℕ → EuclideanSpace ℝ ι → β → Finset κ}
    {F : κ → EuclideanSpace ℝ ι → ℝ}
    {g : κ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {M : ℕ → κ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {θ : ℕ → κ → ℝ} {σSq : ℕ → β → ℝ}
    {A K T : ℕ} {L FStar sigmaTotSq : ℝ} {x0 : EuclideanSpace ℝ ι}
    (hA1 : 1 ≤ A) (hAN : A ≤ Fintype.card κ) (hK : 1 ≤ K) (hL : 0 < L)
    (hT1 : 8 * L ^ 2 ≤ (T : ℝ))
    (hT2 : 36 * (A : ℝ) * L ^ 2 ≤ (T : ℝ))
    (hT3 : 81 * (A : ℝ) ^ 2 * L ^ 2 ≤ (T : ℝ))
    (hT4 : 144 * (Fintype.card κ : ℝ) * L ^ 2 ≤ (T : ℝ))
    (hT5 : (32 * (Fintype.card κ : ℝ) * L / (A : ℝ)) ^ 2 ≤ (T : ℝ))
    (hFStar : ∀ x : EuclideanSpace ℝ ι, FStar ≤ globalObjective F x)
    (hFsmooth : ∀ i : κ, TauCeti.HasLipschitzGrad L (F i) (g i))
    (hsigma_tot : ∀ t < T, ∀ ω : Fin T → Finset κ,
      let xt := fiarseTrajectory s B Nset g M θ K 1 (1 / ((K : ℝ) * Real.sqrt (T : ℝ))) x0 ω t
      ∑ b ∈ s t xt, σSq t b ≤ sigmaTotSq)
    (hN : ∀ t < T, ∀ ω : Fin T → Finset κ,
      let xt := fiarseTrajectory s B Nset g M θ K 1 (1 / ((K : ℝ) * Real.sqrt (T : ℝ))) x0 ω t
      ∀ b ∈ s t xt, (Nset t xt b).Nonempty)
    (hsmooth : ∀ t < T, IsMaskedLSmooth L g (M t) (θ t))
    (hvar : ∀ t < T, ∀ ω : Fin T → Finset κ,
      let xt := fiarseTrajectory s B Nset g M θ K 1 (1 / ((K : ℝ) * Real.sqrt (T : ℝ))) x0 ω t
      IsBoundedBlockVariance (s t xt) (B t xt) (Nset t xt) g (σSq t))
    (hred0 : ∀ t < T, ∀ ω : Fin T → Finset κ,
      let xt := fiarseTrajectory s B Nset g M θ K 1 (1 / ((K : ℝ) * Real.sqrt (T : ℝ))) x0 ω t
      IsMaskedReductionAt g (M t) (θ t) 0 xt)
    (halign : ∀ t < T, ∀ ω : Fin T → Finset κ,
      let xt := fiarseTrajectory s B Nset g M θ K 1 (1 / ((K : ℝ) * Real.sqrt (T : ℝ))) x0 ω t
      IsBlockMaskAligned (s t xt) (B t xt) (Nset t xt) (M t) xt)
    (hcons : ∀ t < T, ∀ ω : Fin T → Finset κ,
      let xt := fiarseTrajectory s B Nset g M θ K 1 (1 / ((K : ℝ) * Real.sqrt (T : ℝ))) x0 ω t
      IsBlockGradConsistent (s t xt) (B t xt) (Nset t xt) g xt) :
    let ηl := 1 / ((K : ℝ) * Real.sqrt (T : ℝ))
    (T : ℝ)⁻¹ *
        ∑ t ∈ Finset.range T,
          ∫ ω, ‖globalGrad g (fiarseTrajectory s B Nset g M θ K 1 ηl x0 ω t)‖ ^ 2
            ∂(fiarseUniformRunMeasure κ A T) ≤
      (8 * (globalObjective F x0 - FStar) + 64 * L * sigmaTotSq) *
        ((Fintype.card κ : ℝ) / ((A : ℝ) * Real.sqrt (T : ℝ))) := by
  have hexp := fiarse_corollary_explicit_bound (δSq := fun _ ↦ 0)
    hA1 hAN hK hL hT1 hT2 hT3 hT4 hT5
    hFStar hFsmooth hsigma_tot hN hsmooth hvar hred0 halign hcons
  dsimp only at hexp ⊢
  simpa using hexp

/-- Zero-masking specialization for `minExpectedGradNormSq`: under the hypotheses of
`fiarse_homogeneous_delta_zero_bound`, `minExpectedGradNormSq` is bounded by
`(8 * (globalObjective F x0 - FStar) + 64 * L * sigmaTotSq) * (Fintype.card κ / (A * √T))`. -/
theorem fiarse_homogeneous_delta_zero_min_bound {κ ι β : Type*}
    [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    {s : ℕ → EuclideanSpace ℝ ι → Finset β}
    {B : ℕ → EuclideanSpace ℝ ι → β → Finset ι}
    {Nset : ℕ → EuclideanSpace ℝ ι → β → Finset κ}
    {F : κ → EuclideanSpace ℝ ι → ℝ}
    {g : κ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {M : ℕ → κ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {θ : ℕ → κ → ℝ} {σSq : ℕ → β → ℝ}
    {A K T : ℕ} {L FStar sigmaTotSq : ℝ} {x0 : EuclideanSpace ℝ ι}
    (hA1 : 1 ≤ A) (hAN : A ≤ Fintype.card κ) (hK : 1 ≤ K) (hL : 0 < L)
    (hT1 : 8 * L ^ 2 ≤ (T : ℝ))
    (hT2 : 36 * (A : ℝ) * L ^ 2 ≤ (T : ℝ))
    (hT3 : 81 * (A : ℝ) ^ 2 * L ^ 2 ≤ (T : ℝ))
    (hT4 : 144 * (Fintype.card κ : ℝ) * L ^ 2 ≤ (T : ℝ))
    (hT5 : (32 * (Fintype.card κ : ℝ) * L / (A : ℝ)) ^ 2 ≤ (T : ℝ))
    (hFStar : ∀ x : EuclideanSpace ℝ ι, FStar ≤ globalObjective F x)
    (hFsmooth : ∀ i : κ, TauCeti.HasLipschitzGrad L (F i) (g i))
    (hsigma_tot : ∀ t < T, ∀ ω : Fin T → Finset κ,
      let xt := fiarseTrajectory s B Nset g M θ K 1 (1 / ((K : ℝ) * Real.sqrt (T : ℝ))) x0 ω t
      ∑ b ∈ s t xt, σSq t b ≤ sigmaTotSq)
    (hN : ∀ t < T, ∀ ω : Fin T → Finset κ,
      let xt := fiarseTrajectory s B Nset g M θ K 1 (1 / ((K : ℝ) * Real.sqrt (T : ℝ))) x0 ω t
      ∀ b ∈ s t xt, (Nset t xt b).Nonempty)
    (hsmooth : ∀ t < T, IsMaskedLSmooth L g (M t) (θ t))
    (hvar : ∀ t < T, ∀ ω : Fin T → Finset κ,
      let xt := fiarseTrajectory s B Nset g M θ K 1 (1 / ((K : ℝ) * Real.sqrt (T : ℝ))) x0 ω t
      IsBoundedBlockVariance (s t xt) (B t xt) (Nset t xt) g (σSq t))
    (hred0 : ∀ t < T, ∀ ω : Fin T → Finset κ,
      let xt := fiarseTrajectory s B Nset g M θ K 1 (1 / ((K : ℝ) * Real.sqrt (T : ℝ))) x0 ω t
      IsMaskedReductionAt g (M t) (θ t) 0 xt)
    (halign : ∀ t < T, ∀ ω : Fin T → Finset κ,
      let xt := fiarseTrajectory s B Nset g M θ K 1 (1 / ((K : ℝ) * Real.sqrt (T : ℝ))) x0 ω t
      IsBlockMaskAligned (s t xt) (B t xt) (Nset t xt) (M t) xt)
    (hcons : ∀ t < T, ∀ ω : Fin T → Finset κ,
      let xt := fiarseTrajectory s B Nset g M θ K 1 (1 / ((K : ℝ) * Real.sqrt (T : ℝ))) x0 ω t
      IsBlockGradConsistent (s t xt) (B t xt) (Nset t xt) g xt) :
    let ηl := 1 / ((K : ℝ) * Real.sqrt (T : ℝ))
    minExpectedGradNormSq s B Nset g M θ A K 1 ηl x0 T
        (Nat.cast_pos.mp ((mul_pos Nat.ofNat_pos (sq_pos_of_pos hL)).trans_le hT1)) ≤
      (8 * (globalObjective F x0 - FStar) + 64 * L * sigmaTotSq) *
        ((Fintype.card κ : ℝ) / ((A : ℝ) * Real.sqrt (T : ℝ))) := by
  exact (minExpectedGradNormSq_le_avg s B Nset g M θ A K 1
    (1 / ((K : ℝ) * Real.sqrt (T : ℝ))) x0 T
    (Nat.cast_pos.mp ((mul_pos Nat.ofNat_pos (sq_pos_of_pos hL)).trans_le hT1))).trans
    (fiarse_homogeneous_delta_zero_bound hA1 hAN hK hL hT1 hT2 hT3 hT4 hT5
      hFStar hFsmooth hsigma_tot hN hsmooth hvar hred0 halign hcons)

/-- Full-client participation (`A = Fintype.card κ`) and zero-masking (`δSq = 0`) specialization
for the time-averaged expected squared gradient norm: once `81 * (Fintype.card κ)^2 * L^2 ≤ T` and
`1024 * L^2 ≤ T`, the client-ratio factor `N / A` cancels to `1`, yielding
`(8 * (globalObjective F x0 - FStar) + 64 * L * sigmaTotSq) / √T`. -/
theorem fiarse_full_participation_bound {κ ι β : Type*}
    [Fintype κ] [Nonempty κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    {s : ℕ → EuclideanSpace ℝ ι → Finset β}
    {B : ℕ → EuclideanSpace ℝ ι → β → Finset ι}
    {Nset : ℕ → EuclideanSpace ℝ ι → β → Finset κ}
    {F : κ → EuclideanSpace ℝ ι → ℝ}
    {g : κ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {M : ℕ → κ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {θ : ℕ → κ → ℝ} {σSq : ℕ → β → ℝ}
    {K T : ℕ} {L FStar sigmaTotSq : ℝ} {x0 : EuclideanSpace ℝ ι}
    (hK : 1 ≤ K) (hL : 0 < L)
    (hT_part : 81 * (Fintype.card κ : ℝ) ^ 2 * L ^ 2 ≤ (T : ℝ))
    (hT_base : 1024 * L ^ 2 ≤ (T : ℝ))
    (hFStar : ∀ x : EuclideanSpace ℝ ι, FStar ≤ globalObjective F x)
    (hFsmooth : ∀ i : κ, TauCeti.HasLipschitzGrad L (F i) (g i))
    (hsigma_tot : ∀ t < T, ∀ ω : Fin T → Finset κ,
      let xt := fiarseTrajectory s B Nset g M θ K 1 (1 / ((K : ℝ) * Real.sqrt (T : ℝ))) x0 ω t
      ∑ b ∈ s t xt, σSq t b ≤ sigmaTotSq)
    (hN : ∀ t < T, ∀ ω : Fin T → Finset κ,
      let xt := fiarseTrajectory s B Nset g M θ K 1 (1 / ((K : ℝ) * Real.sqrt (T : ℝ))) x0 ω t
      ∀ b ∈ s t xt, (Nset t xt b).Nonempty)
    (hsmooth : ∀ t < T, IsMaskedLSmooth L g (M t) (θ t))
    (hvar : ∀ t < T, ∀ ω : Fin T → Finset κ,
      let xt := fiarseTrajectory s B Nset g M θ K 1 (1 / ((K : ℝ) * Real.sqrt (T : ℝ))) x0 ω t
      IsBoundedBlockVariance (s t xt) (B t xt) (Nset t xt) g (σSq t))
    (hred0 : ∀ t < T, ∀ ω : Fin T → Finset κ,
      let xt := fiarseTrajectory s B Nset g M θ K 1 (1 / ((K : ℝ) * Real.sqrt (T : ℝ))) x0 ω t
      IsMaskedReductionAt g (M t) (θ t) 0 xt)
    (halign : ∀ t < T, ∀ ω : Fin T → Finset κ,
      let xt := fiarseTrajectory s B Nset g M θ K 1 (1 / ((K : ℝ) * Real.sqrt (T : ℝ))) x0 ω t
      IsBlockMaskAligned (s t xt) (B t xt) (Nset t xt) (M t) xt)
    (hcons : ∀ t < T, ∀ ω : Fin T → Finset κ,
      let xt := fiarseTrajectory s B Nset g M θ K 1 (1 / ((K : ℝ) * Real.sqrt (T : ℝ))) x0 ω t
      IsBlockGradConsistent (s t xt) (B t xt) (Nset t xt) g xt) :
    let ηl := 1 / ((K : ℝ) * Real.sqrt (T : ℝ))
    (T : ℝ)⁻¹ *
        ∑ t ∈ Finset.range T,
          ∫ ω, ‖globalGrad g (fiarseTrajectory s B Nset g M θ K 1 ηl x0 ω t)‖ ^ 2
            ∂(fiarseUniformRunMeasure κ (Fintype.card κ) T) ≤
      (8 * (globalObjective F x0 - FStar) + 64 * L * sigmaTotSq) / Real.sqrt (T : ℝ) := by
  have hN1 : 1 ≤ Fintype.card κ := Fintype.card_pos
  have hN_pos : (0 : ℝ) < (Fintype.card κ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hT5 : (32 * (Fintype.card κ : ℝ) * L / (Fintype.card κ : ℝ)) ^ 2 ≤ (T : ℝ) := by
    have heq : (32 * (Fintype.card κ : ℝ) * L / (Fintype.card κ : ℝ)) ^ 2 = 1024 * L ^ 2 := by
      field_simp [hN_pos.ne']
      ring
    exact heq.trans_le hT_base
  obtain ⟨hT1, hT2, hT4⟩ := fiarse_horizon_bounds_of_two hN1 hT_part hT5
  have hhom := fiarse_homogeneous_delta_zero_bound hN1 le_rfl hK hL hT1 hT2 hT_part hT4 hT5
    hFStar hFsmooth hsigma_tot hN hsmooth hvar hred0 halign hcons
  dsimp only at hhom ⊢
  have hT_pos : (0 : ℝ) < (T : ℝ) := lt_of_lt_of_le (by positivity) hT_base
  have hsqrtT_pos : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.mpr hT_pos
  refine hhom.trans_eq ?_
  field_simp [hN_pos.ne', hsqrtT_pos.ne']

/-- Full-client participation (`A = Fintype.card κ`) and zero-masking (`δSq = 0`) specialization
for `minExpectedGradNormSq`, yielding
`(8 * (globalObjective F x0 - FStar) + 64 * L * sigmaTotSq) / √T`. -/
theorem fiarse_full_participation_min_bound {κ ι β : Type*}
    [Fintype κ] [Nonempty κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    {s : ℕ → EuclideanSpace ℝ ι → Finset β}
    {B : ℕ → EuclideanSpace ℝ ι → β → Finset ι}
    {Nset : ℕ → EuclideanSpace ℝ ι → β → Finset κ}
    {F : κ → EuclideanSpace ℝ ι → ℝ}
    {g : κ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {M : ℕ → κ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {θ : ℕ → κ → ℝ} {σSq : ℕ → β → ℝ}
    {K T : ℕ} {L FStar sigmaTotSq : ℝ} {x0 : EuclideanSpace ℝ ι}
    (hK : 1 ≤ K) (hL : 0 < L)
    (hT_part : 81 * (Fintype.card κ : ℝ) ^ 2 * L ^ 2 ≤ (T : ℝ))
    (hT_base : 1024 * L ^ 2 ≤ (T : ℝ))
    (hFStar : ∀ x : EuclideanSpace ℝ ι, FStar ≤ globalObjective F x)
    (hFsmooth : ∀ i : κ, TauCeti.HasLipschitzGrad L (F i) (g i))
    (hsigma_tot : ∀ t < T, ∀ ω : Fin T → Finset κ,
      let xt := fiarseTrajectory s B Nset g M θ K 1 (1 / ((K : ℝ) * Real.sqrt (T : ℝ))) x0 ω t
      ∑ b ∈ s t xt, σSq t b ≤ sigmaTotSq)
    (hN : ∀ t < T, ∀ ω : Fin T → Finset κ,
      let xt := fiarseTrajectory s B Nset g M θ K 1 (1 / ((K : ℝ) * Real.sqrt (T : ℝ))) x0 ω t
      ∀ b ∈ s t xt, (Nset t xt b).Nonempty)
    (hsmooth : ∀ t < T, IsMaskedLSmooth L g (M t) (θ t))
    (hvar : ∀ t < T, ∀ ω : Fin T → Finset κ,
      let xt := fiarseTrajectory s B Nset g M θ K 1 (1 / ((K : ℝ) * Real.sqrt (T : ℝ))) x0 ω t
      IsBoundedBlockVariance (s t xt) (B t xt) (Nset t xt) g (σSq t))
    (hred0 : ∀ t < T, ∀ ω : Fin T → Finset κ,
      let xt := fiarseTrajectory s B Nset g M θ K 1 (1 / ((K : ℝ) * Real.sqrt (T : ℝ))) x0 ω t
      IsMaskedReductionAt g (M t) (θ t) 0 xt)
    (halign : ∀ t < T, ∀ ω : Fin T → Finset κ,
      let xt := fiarseTrajectory s B Nset g M θ K 1 (1 / ((K : ℝ) * Real.sqrt (T : ℝ))) x0 ω t
      IsBlockMaskAligned (s t xt) (B t xt) (Nset t xt) (M t) xt)
    (hcons : ∀ t < T, ∀ ω : Fin T → Finset κ,
      let xt := fiarseTrajectory s B Nset g M θ K 1 (1 / ((K : ℝ) * Real.sqrt (T : ℝ))) x0 ω t
      IsBlockGradConsistent (s t xt) (B t xt) (Nset t xt) g xt) :
    let ηl := 1 / ((K : ℝ) * Real.sqrt (T : ℝ))
    minExpectedGradNormSq s B Nset g M θ (Fintype.card κ) K 1 ηl x0 T
        (Nat.cast_pos.mp ((mul_pos Nat.ofNat_pos (sq_pos_of_pos hL)).trans_le hT_base)) ≤
      (8 * (globalObjective F x0 - FStar) + 64 * L * sigmaTotSq) / Real.sqrt (T : ℝ) := by
  exact (minExpectedGradNormSq_le_avg s B Nset g M θ (Fintype.card κ) K 1
    (1 / ((K : ℝ) * Real.sqrt (T : ℝ))) x0 T
    (Nat.cast_pos.mp ((mul_pos Nat.ofNat_pos (sq_pos_of_pos hL)).trans_le hT_base))).trans
    (fiarse_full_participation_bound hK hL hT_part hT_base
      hFStar hFsmooth hsigma_tot hN hsmooth hvar hred0 halign hcons)

end HomogeneousAndFullParticipation

end Papers.arxiv_2407_19389
