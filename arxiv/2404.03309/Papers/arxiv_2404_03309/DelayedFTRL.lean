module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Naram Mhaisen and George Iosifidis, "Optimistic Online Non-stochastic Control via FTRL",
arXiv:2404.03309 (v2), https://arxiv.org/abs/2404.03309. Original paper copyright (c) 2024
Naram Mhaisen and George Iosifidis, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2404_03309/README.md. -/

public import PaperLib.Analysis.Matrix.OperatorNormFrobenius
public import TauCeti.Analysis.Matrix.Frobenius

/-!
# Optimistic Follow the Regularized Leader with Delayed Feedback (`OptFTRL-C`)

This module formalizes the `OptFTRL-C` optimization update step, the adaptive strong-convexity
regularization schedule `\lambda_{t+1}`, and the delayed optimistic FTRL regret bound (Theorem 2,
citing Flaspohler et al., 2021, Theorem 11) in an arbitrary real inner product space `E` over the
Frobenius/Euclidean ball `Metric.closedBall 0 κ_M`.

## Main declarations

* `Papers.arxiv_2404_03309.optFtrlMinimizer`, `Papers.arxiv_2404_03309.optFtrlMinimizer_def`,
  `Papers.arxiv_2404_03309.optFtrlMinimizer_mem_closedBall`,
  `Papers.arxiv_2404_03309.optFtrlMinimizer_variational`,
  `Papers.arxiv_2404_03309.optFtrlMinimizer_strong_convex_le`,
  `Papers.arxiv_2404_03309.optFtrlMinimizer_isMinOn`:
  closed-form projection/shrinkage solution and strong-convexity optimality on
  `Metric.closedBall (0 : E) κ_M`.
* `Papers.arxiv_2404_03309.rangeMax`, `Papers.arxiv_2404_03309.blockSum`,
  `Papers.arxiv_2404_03309.optFtrlRegParam`, `Papers.arxiv_2404_03309.optFtrlRegParam_def`,
  `Papers.arxiv_2404_03309.optFtrlRegParam_nonneg`,
  `Papers.arxiv_2404_03309.optFtrlRegParam_mono`: adaptive regularization parameter `\lambda_s`
  combining the running maximum of `d` consecutive prediction errors with the cumulative `\ell^2`
  prediction error.
* `Papers.arxiv_2404_03309.optFtrlIter`, `Papers.arxiv_2404_03309.optFtrlIter_def`,
  `Papers.arxiv_2404_03309.optFtrlIter_mem_closedBall`,
  `Papers.arxiv_2404_03309.optFtrlIter_isMinOn`: `OptFTRL-C` decision iterate minimizing the
  delayed gradient plus hybrid hint plus quadratic regularizer.
* `Papers.arxiv_2404_03309.delayed_oftrl_regret_bound`,
  `Papers.arxiv_2404_03309.delayed_oftrl_regret_bound_l2`:
  complete proof of the delayed optimistic FTRL regret bound (`8 \kappa_M \max_{t \in [T]}
  \Delta_{t-d:t-1} + 2\sqrt{5} \kappa_M \sqrt{\sum_{t=1}^T \Delta_t^2}`) and its `\ell^2`-error
  corollary.

## Source correspondence

* `arXiv:2404.03309v2`:
  - Update step and Algorithm 1 (`OptFTRL-C`, Section IV):
    `Papers.arxiv_2404_03309.optFtrlMinimizer`, `Papers.arxiv_2404_03309.optFtrlMinimizer_isMinOn`,
    `Papers.arxiv_2404_03309.optFtrlIter`, `Papers.arxiv_2404_03309.optFtrlIter_isMinOn`.
  - Adaptive regularization schedule (Section IV): `Papers.arxiv_2404_03309.rangeMax`,
    `Papers.arxiv_2404_03309.blockSum`, `Papers.arxiv_2404_03309.optFtrlRegParam`.
  - Theorem 2 (citing Flaspohler et al., 2021, Theorem 11, Section IV-B):
    `Papers.arxiv_2404_03309.delayed_oftrl_regret_bound`,
    `Papers.arxiv_2404_03309.delayed_oftrl_regret_bound_l2`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2404_03309

open scoped InnerProductSpace

/-! ### 1. Closed-Form Ball Minimizer and Strong-Convexity Optimality -/

section BallMinimizer

/-- Closed-form minimizer of `x ↦ ⟪v, x⟫_ℝ + (lam / 2) * ‖x‖ ^ 2` on `Metric.closedBall (0 : E) κ_M`
for `0 ≤ κ_M` and `0 ≤ lam`. -/
def optFtrlMinimizer {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (κ_M lam : ℝ) (v : E) : E :=
  -(κ_M / max (κ_M * lam) ‖v‖) • v

/-- Definitional unfolding of `optFtrlMinimizer`. -/
lemma optFtrlMinimizer_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (κ_M lam : ℝ) (v : E) :
    optFtrlMinimizer κ_M lam v = -(κ_M / max (κ_M * lam) ‖v‖) • v := rfl

/-- When `v = 0`, `optFtrlMinimizer` vanishes identically. -/
@[simp]
lemma optFtrlMinimizer_zero_vec {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (κ_M lam : ℝ) :
    optFtrlMinimizer κ_M lam (0 : E) = 0 := by
  simp [optFtrlMinimizer_def]

/-- When `κ_M = 0`, `optFtrlMinimizer` vanishes identically. -/
@[simp]
lemma optFtrlMinimizer_zero_radius {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (lam : ℝ) (v : E) :
    optFtrlMinimizer 0 lam v = 0 := by
  simp [optFtrlMinimizer_def]

/-- `optFtrlMinimizer κ_M lam v` belongs to `Metric.closedBall (0 : E) κ_M` whenever `0 ≤ κ_M`
and `0 ≤ lam`. -/
theorem optFtrlMinimizer_mem_closedBall {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {κ_M : ℝ} (hκM : 0 ≤ κ_M) (lam : ℝ) (v : E) :
    optFtrlMinimizer κ_M lam v ∈ Metric.closedBall (0 : E) κ_M := by
  rw [Metric.mem_closedBall, dist_zero_right]
  by_cases hv : v = 0
  · subst hv
    simpa using hκM
  · rw [optFtrlMinimizer_def]
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hD_ge : ‖v‖ ≤ max (κ_M * lam) ‖v‖ := le_max_right _ _
    have hD_pos : 0 < max (κ_M * lam) ‖v‖ := lt_of_lt_of_le hv_pos hD_ge
    have hκ_div_nonneg : 0 ≤ κ_M / max (κ_M * lam) ‖v‖ := div_nonneg hκM hD_pos.le
    rw [norm_smul, norm_neg, Real.norm_of_nonneg hκ_div_nonneg]
    calc
      (κ_M / max (κ_M * lam) ‖v‖) * ‖v‖
          ≤ (κ_M / ‖v‖) * ‖v‖ := by
            gcongr
      _ = κ_M := div_mul_cancel₀ κ_M hv_pos.ne'

/-- First-order variational inequality characterizing `optFtrlMinimizer κ_M lam v` on
`Metric.closedBall (0 : E) κ_M`. -/
theorem optFtrlMinimizer_variational {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {κ_M lam : ℝ} (hκM : 0 ≤ κ_M) (hlam : 0 ≤ lam) (v : E)
    {y : E} (hy : y ∈ Metric.closedBall (0 : E) κ_M) :
    0 ≤ ⟪v + lam • optFtrlMinimizer κ_M lam v, y - optFtrlMinimizer κ_M lam v⟫_ℝ := by
  rw [Metric.mem_closedBall, dist_zero_right] at hy
  by_cases hv : v = 0
  · subst hv
    simp
  · rw [optFtrlMinimizer_def]
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    by_cases hcase : κ_M * lam ≤ ‖v‖
    · have hmax : max (κ_M * lam) ‖v‖ = ‖v‖ := max_eq_right hcase
      rw [hmax]
      have hvec :
          v + lam • (-(κ_M / ‖v‖) • v) = (1 - lam * κ_M / ‖v‖) • v := by
        calc
          v + lam • (-(κ_M / ‖v‖) • v)
              = (1 : ℝ) • v + (lam * -(κ_M / ‖v‖)) • v := by rw [one_smul, smul_smul]
          _ = (1 + lam * -(κ_M / ‖v‖)) • v := (add_smul _ _ _).symm
          _ = (1 - lam * κ_M / ‖v‖) • v := by
              congr 1
              ring
      rw [hvec, real_inner_smul_left]
      have hcoeff_nonneg : 0 ≤ 1 - lam * κ_M / ‖v‖ := by
        have hdiv : lam * κ_M / ‖v‖ ≤ 1 := (div_le_one hv_pos).mpr (by linarith)
        linarith
      have hinner_nonneg : 0 ≤ ⟪v, y - -(κ_M / ‖v‖) • v⟫_ℝ := by
        rw [neg_smul, sub_neg_eq_add, inner_add_right, real_inner_smul_right,
          real_inner_self_eq_norm_sq]
        have hcancel : (κ_M / ‖v‖) * ‖v‖ ^ 2 = κ_M * ‖v‖ := by
          field_simp [hv_pos.ne']
        rw [hcancel]
        have hcs : -⟪v, y⟫_ℝ ≤ ‖v‖ * ‖y‖ := by
          simpa [real_inner_comm] using (neg_le_abs ⟪v, y⟫_ℝ).trans (abs_real_inner_le_norm v y)
        have hvy : ‖v‖ * ‖y‖ ≤ κ_M * ‖v‖ := by
          calc
            ‖v‖ * ‖y‖ ≤ ‖v‖ * κ_M := mul_le_mul_of_nonneg_left hy hv_pos.le
            _ = κ_M * ‖v‖ := mul_comm _ _
        linarith
      exact mul_nonneg hcoeff_nonneg hinner_nonneg
    · push Not at hcase
      have hmax : max (κ_M * lam) ‖v‖ = κ_M * lam := max_eq_left hcase.le
      have hκlam_pos : 0 < κ_M * lam := lt_trans hv_pos hcase
      have hκ_pos : 0 < κ_M := by
        rcases eq_or_lt_of_le hκM with rfl | hpos
        · simp at hκlam_pos
        · exact hpos
      have hlam_pos : 0 < lam := by
        rcases eq_or_lt_of_le hlam with rfl | hpos
        · simp at hκlam_pos
        · exact hpos
      rw [hmax]
      have hzero : v + lam • (-(κ_M / (κ_M * lam)) • v) = 0 := by
        have hcoef : (1 : ℝ) + lam * -(κ_M / (κ_M * lam)) = 0 := by
          field_simp [hκ_pos.ne', hlam_pos.ne']
          ring
        calc
          v + lam • (-(κ_M / (κ_M * lam)) • v)
              = (1 : ℝ) • v + (lam * -(κ_M / (κ_M * lam))) • v := by rw [one_smul, smul_smul]
          _ = ((1 : ℝ) + lam * -(κ_M / (κ_M * lam))) • v := (add_smul _ _ _).symm
          _ = 0 := by rw [hcoef, zero_smul]
      rw [hzero, inner_zero_left]

/-- Strong-convexity optimality bound for `optFtrlMinimizer κ_M lam v` on
`Metric.closedBall (0 : E) κ_M`. -/
theorem optFtrlMinimizer_strong_convex_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {κ_M lam : ℝ} (hκM : 0 ≤ κ_M) (hlam : 0 ≤ lam) (v : E)
    {y : E} (hy : y ∈ Metric.closedBall (0 : E) κ_M) :
    ⟪v, optFtrlMinimizer κ_M lam v⟫_ℝ + (lam / 2) * ‖optFtrlMinimizer κ_M lam v‖ ^ 2 +
        (lam / 2) * ‖y - optFtrlMinimizer κ_M lam v‖ ^ 2 ≤
      ⟪v, y⟫_ℝ + (lam / 2) * ‖y‖ ^ 2 := by
  set x := optFtrlMinimizer κ_M lam v
  have hvar := optFtrlMinimizer_variational hκM hlam v hy
  have hid :
      (⟪v, y⟫_ℝ + (lam / 2) * ‖y‖ ^ 2) -
        (⟪v, x⟫_ℝ + (lam / 2) * ‖x‖ ^ 2 + (lam / 2) * ‖y - x‖ ^ 2) =
      ⟪v + lam • x, y - x⟫_ℝ := by
    rw [norm_sub_sq_real, inner_add_left, real_inner_smul_left, inner_sub_right,
      inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm x y]
    ring
  linarith

/-- `optFtrlMinimizer κ_M lam v` is a global minimizer (`IsMinOn`) of
`x ↦ ⟪v, x⟫_ℝ + (lam / 2) * ‖x‖ ^ 2` over `Metric.closedBall (0 : E) κ_M`. -/
theorem optFtrlMinimizer_isMinOn {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {κ_M lam : ℝ} (hκM : 0 ≤ κ_M) (hlam : 0 ≤ lam) (v : E) :
    IsMinOn (fun x : E ↦ ⟪v, x⟫_ℝ + (lam / 2) * ‖x‖ ^ 2)
      (Metric.closedBall (0 : E) κ_M) (optFtrlMinimizer κ_M lam v) := by
  intro y hy
  have hsc := optFtrlMinimizer_strong_convex_le hκM hlam v hy
  have hquad : 0 ≤ (lam / 2) * ‖y - optFtrlMinimizer κ_M lam v‖ ^ 2 := by positivity
  exact (le_add_of_nonneg_right hquad).trans hsc

end BallMinimizer

/-! ### 2. Adaptive Regularization Schedule and `OptFTRL-C` Iterates -/

section ScheduleAndIterates

/-- Maximum of `g : ℤ → ℝ` over the integer interval `[a, b]`, totalized to `0` when `b < a`. -/
def rangeMax (g : ℤ → ℝ) (a b : ℤ) : ℝ :=
  if h : a ≤ b then (Finset.Icc a b).sup' ⟨a, Finset.left_mem_Icc.mpr h⟩ g else 0

/-- Definitional unfolding of `rangeMax`. -/
lemma rangeMax_def (g : ℤ → ℝ) (a b : ℤ) :
    rangeMax g a b =
      if h : a ≤ b then (Finset.Icc a b).sup' ⟨a, Finset.left_mem_Icc.mpr h⟩ g else 0 := rfl

/-- When `b < a`, `rangeMax g a b = 0`. -/
lemma rangeMax_of_lt (g : ℤ → ℝ) {a b : ℤ} (h : b < a) :
    rangeMax g a b = 0 := by
  rw [rangeMax_def, dite_eq_right (not_le.mpr h)]

/-- Any point `x ∈ Finset.Icc a b` satisfies `g x ≤ rangeMax g a b`. -/
lemma le_rangeMax (g : ℤ → ℝ) {a b x : ℤ} (hx : x ∈ Finset.Icc a b) :
    g x ≤ rangeMax g a b := by
  have hab : a ≤ b := (Finset.mem_Icc.mp hx).1.trans (Finset.mem_Icc.mp hx).2
  rw [rangeMax_def, dite_eq_left hab]
  exact Finset.le_sup' g hx

/-- If `a ≤ b` and `g x ≤ B` for all `x ∈ Finset.Icc a b`, then `rangeMax g a b ≤ B`. -/
lemma rangeMax_le (g : ℤ → ℝ) {a b : ℤ} (hab : a ≤ b) {B : ℝ}
    (hB : ∀ x ∈ Finset.Icc a b, g x ≤ B) :
    rangeMax g a b ≤ B := by
  rw [rangeMax_def, dite_eq_left hab]
  exact (Finset.sup'_le_iff ⟨a, Finset.left_mem_Icc.mpr hab⟩ g).mpr hB

/-- If `0 ≤ g a`, then `0 ≤ rangeMax g a b`. -/
lemma rangeMax_nonneg_of_nonneg (g : ℤ → ℝ) {a : ℤ} (ha : 0 ≤ g a) (b : ℤ) :
    0 ≤ rangeMax g a b := by
  by_cases hab : a ≤ b
  · exact ha.trans (le_rangeMax g (Finset.left_mem_Icc.mpr hab))
  · rw [rangeMax_of_lt g (not_le.mp hab)]

/-- Monotonicity of `rangeMax` in the upper endpoint when `0 ≤ g a`. -/
lemma rangeMax_mono_right (g : ℤ → ℝ) {a : ℤ} (ha : 0 ≤ g a) {b₁ b₂ : ℤ} (hb : b₁ ≤ b₂) :
    rangeMax g a b₁ ≤ rangeMax g a b₂ := by
  by_cases hab₁ : a ≤ b₁
  · exact rangeMax_le g hab₁ fun x hx ↦
      le_rangeMax g (Finset.Icc_subset_Icc_right hb hx)
  · rw [rangeMax_of_lt g (not_le.mp hab₁)]
    exact rangeMax_nonneg_of_nonneg g ha b₂

/-- `d`-step block sum `\Delta_{j-d+1:j} = \sum_{\tau = j - d + 1}^{j} \Delta_\tau`. -/
def blockSum (Δ : ℤ → ℝ) (d : ℕ) (j : ℤ) : ℝ :=
  ∑ τ ∈ Finset.Icc (j - (d : ℤ) + 1) j, Δ τ

/-- Definitional unfolding of `blockSum`. -/
lemma blockSum_def (Δ : ℤ → ℝ) (d : ℕ) (j : ℤ) :
    blockSum Δ d j = ∑ τ ∈ Finset.Icc (j - (d : ℤ) + 1) j, Δ τ := rfl

/-- Adaptive strong-convexity regularization parameter `\lambda_s` built from the maximum
`d`-step block prediction error and cumulative squared prediction errors up to `s - 1 - d`. -/
def optFtrlRegParam (κ_M : ℝ) (Δ : ℤ → ℝ) (d : ℕ) (s : ℤ) : ℝ :=
  (4 / κ_M) * rangeMax (blockSum Δ d) 0 (s - (d : ℤ) - 2) +
    (Real.sqrt 5 / κ_M) * Real.sqrt (∑ i ∈ Finset.Icc 1 (s - 1 - (d : ℤ)), Δ i ^ 2)

/-- Definitional unfolding of `optFtrlRegParam`. -/
lemma optFtrlRegParam_def (κ_M : ℝ) (Δ : ℤ → ℝ) (d : ℕ) (s : ℤ) :
    optFtrlRegParam κ_M Δ d s =
      (4 / κ_M) * rangeMax (blockSum Δ d) 0 (s - (d : ℤ) - 2) +
        (Real.sqrt 5 / κ_M) * Real.sqrt (∑ i ∈ Finset.Icc 1 (s - 1 - (d : ℤ)), Δ i ^ 2) := rfl

/-- Nonnegativity of `optFtrlRegParam` when `0 ≤ κ_M` and `Δ` vanishes on `τ ≤ 0`. -/
theorem optFtrlRegParam_nonneg {κ_M : ℝ} (hκM : 0 ≤ κ_M) {Δ : ℤ → ℝ}
    (hΔ_init : ∀ τ : ℤ, τ ≤ 0 → Δ τ = 0) (d : ℕ) (s : ℤ) :
    0 ≤ optFtrlRegParam κ_M Δ d s := by
  have h0 : blockSum Δ d 0 = 0 := by
    rw [blockSum_def]
    refine Finset.sum_eq_zero fun τ hτ ↦ ?_
    exact hΔ_init τ (Finset.mem_Icc.mp hτ).2
  rw [optFtrlRegParam_def]
  have h1 : 0 ≤ (4 / κ_M) * rangeMax (blockSum Δ d) 0 (s - (d : ℤ) - 2) :=
    mul_nonneg (by positivity) (rangeMax_nonneg_of_nonneg (blockSum Δ d) (by simp [h0]) _)
  have h2 : 0 ≤ (Real.sqrt 5 / κ_M) * Real.sqrt (∑ i ∈ Finset.Icc 1 (s - 1 - (d : ℤ)), Δ i ^ 2) :=
    by positivity
  exact add_nonneg h1 h2

/-- Monotonicity of `optFtrlRegParam` in the time index `s`. -/
theorem optFtrlRegParam_mono {κ_M : ℝ} (hκM : 0 ≤ κ_M) {Δ : ℤ → ℝ}
    (hΔ_init : ∀ τ : ℤ, τ ≤ 0 → Δ τ = 0) (d : ℕ) (s : ℤ) :
    optFtrlRegParam κ_M Δ d s ≤ optFtrlRegParam κ_M Δ d (s + 1) := by
  have h0 : blockSum Δ d 0 = 0 := by
    rw [blockSum_def]
    refine Finset.sum_eq_zero fun τ hτ ↦ ?_
    exact hΔ_init τ (Finset.mem_Icc.mp hτ).2
  rw [optFtrlRegParam_def, optFtrlRegParam_def]
  refine add_le_add ?_ ?_
  · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact rangeMax_mono_right (blockSum Δ d) (by simp [h0]) (by omega)
  · refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity)
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.Icc_subset_Icc_right (by omega)) (fun _ _ _ ↦ sq_nonneg _)

/-- `OptFTRL-C` iterate `M_s`, minimizing
`x ↦ ⟪∑_{i=1}^{s-1-d} G_i + H_s, x⟫_ℝ + (λ_s / 2) * ‖x‖ ^ 2`
over `Metric.closedBall (0 : E) κ_M`. -/
def optFtrlIter {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (κ_M : ℝ) (G H : ℤ → E) (d : ℕ) (s : ℤ) : E :=
  optFtrlMinimizer κ_M
    (optFtrlRegParam κ_M (fun τ ↦ ‖(∑ r ∈ Finset.Icc (τ - (d : ℤ)) τ, G r) - H τ‖) d s)
    ((∑ i ∈ Finset.Icc 1 (s - 1 - (d : ℤ)), G i) + H s)

/-- Definitional unfolding of `optFtrlIter`. -/
lemma optFtrlIter_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (κ_M : ℝ) (G H : ℤ → E) (d : ℕ) (s : ℤ) :
    optFtrlIter κ_M G H d s =
      optFtrlMinimizer κ_M
        (optFtrlRegParam κ_M (fun τ ↦ ‖(∑ r ∈ Finset.Icc (τ - (d : ℤ)) τ, G r) - H τ‖) d s)
        ((∑ i ∈ Finset.Icc 1 (s - 1 - (d : ℤ)), G i) + H s) := rfl

/-- Every `OptFTRL-C` iterate lies in `Metric.closedBall (0 : E) κ_M`. -/
theorem optFtrlIter_mem_closedBall {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {κ_M : ℝ} (hκM : 0 ≤ κ_M) (G H : ℤ → E) (d : ℕ) (s : ℤ) :
    optFtrlIter κ_M G H d s ∈ Metric.closedBall (0 : E) κ_M := by
  rw [optFtrlIter_def]
  exact optFtrlMinimizer_mem_closedBall hκM _ _

/-- Global constrained optimality (`IsMinOn`) of `optFtrlIter κ_M G H d (t + 1)` over
`Metric.closedBall (0 : E) κ_M`. -/
theorem optFtrlIter_isMinOn {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {κ_M : ℝ} (hκM : 0 ≤ κ_M)
    {G H : ℤ → E} (hGH_init : ∀ s : ℤ, s ≤ 0 → G s = 0 ∧ H s = 0)
    (d : ℕ) (t : ℤ) :
    IsMinOn
      (fun x : E ↦
        ⟪(∑ i ∈ Finset.Icc 1 (t - (d : ℤ)), G i) + H (t + 1), x⟫_ℝ +
          (optFtrlRegParam κ_M
            (fun τ ↦ ‖(∑ r ∈ Finset.Icc (τ - (d : ℤ)) τ, G r) - H τ‖) d (t + 1) / 2) *
            ‖x‖ ^ 2)
      (Metric.closedBall (0 : E) κ_M)
      (optFtrlIter κ_M G H d (t + 1)) := by
  have hΔ_init : ∀ τ : ℤ, τ ≤ 0 → ‖(∑ r ∈ Finset.Icc (τ - (d : ℤ)) τ, G r) - H τ‖ = 0 := by
    intro τ hτ
    have hsum : ∑ r ∈ Finset.Icc (τ - (d : ℤ)) τ, G r = 0 :=
      Finset.sum_eq_zero fun r hr ↦ (hGH_init r ((Finset.mem_Icc.mp hr).2.trans hτ)).1
    rw [hsum, (hGH_init τ hτ).2, sub_self, norm_zero]
  have hidx : (t + 1) - 1 - (d : ℤ) = t - (d : ℤ) := by omega
  have heq :
      optFtrlIter κ_M G H d (t + 1) =
        optFtrlMinimizer κ_M
          (optFtrlRegParam κ_M
            (fun τ ↦ ‖(∑ r ∈ Finset.Icc (τ - (d : ℤ)) τ, G r) - H τ‖) d (t + 1))
          ((∑ i ∈ Finset.Icc 1 (t - (d : ℤ)), G i) + H (t + 1)) := by
    rw [optFtrlIter_def, hidx]
  rw [heq]
  exact optFtrlMinimizer_isMinOn hκM (optFtrlRegParam_nonneg hκM hΔ_init d (t + 1)) _

end ScheduleAndIterates

/-! ### 3. Delayed Optimistic FTRL Regret Bound (Theorem 2) -/

section DelayedRegret

private def stepTerm (κ_M lam δ : ℝ) : ℝ :=
  if lam = 0 then 2 * κ_M * δ else min (2 * κ_M * δ) (δ ^ 2 / (2 * lam))

private lemma stepTerm_zero {κ_M lam : ℝ} :
    stepTerm κ_M lam 0 = 0 := by
  rw [stepTerm]
  split_ifs <;> simp

private lemma stepTerm_le_two_mul {κ_M lam δ : ℝ} :
    stepTerm κ_M lam δ ≤ 2 * κ_M * δ := by
  rw [stepTerm]
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _

private lemma stepTerm_le_div {κ_M lam δ : ℝ} (hlam : 0 < lam) :
    stepTerm κ_M lam δ ≤ δ ^ 2 / (2 * lam) := by
  rw [stepTerm, ite_eq_right hlam.ne']
  exact min_le_right _ _

private lemma inner_sub_quad_le_stepTerm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {κ_M lam : ℝ} (hlam : 0 ≤ lam)
    {err x y : E} (hx : ‖x‖ ≤ κ_M) (hy : ‖y‖ ≤ κ_M) :
    ⟪err, x - y⟫_ℝ - (lam / 2) * ‖y - x‖ ^ 2 ≤ stepTerm κ_M lam ‖err‖ := by
  set r : ℝ := ‖y - x‖
  set δ : ℝ := ‖err‖
  have hr_nonneg : 0 ≤ r := norm_nonneg _
  have hr_le : r ≤ 2 * κ_M := by
    calc
      ‖y - x‖ ≤ ‖y‖ + ‖x‖ := norm_sub_le y x
      _ ≤ κ_M + κ_M := add_le_add hy hx
      _ = 2 * κ_M := by ring
  have hcs : ⟪err, x - y⟫_ℝ ≤ δ * r := by
    calc
      ⟪err, x - y⟫_ℝ ≤ |⟪err, x - y⟫_ℝ| := le_abs_self _
      _ ≤ ‖err‖ * ‖x - y‖ := abs_real_inner_le_norm err (x - y)
      _ = δ * r := by rw [norm_sub_rev]
  have hlin : δ * r - (lam / 2) * r ^ 2 ≤ 2 * κ_M * δ := by
    have hquad_nonneg : 0 ≤ (lam / 2) * r ^ 2 := by positivity
    have hmul : δ * r ≤ δ * (2 * κ_M) := mul_le_mul_of_nonneg_left hr_le (norm_nonneg _)
    linarith
  rcases eq_or_lt_of_le hlam with rfl | hlam_pos
  · rw [stepTerm, ite_eq_left rfl]
    linarith
  · rw [stepTerm, ite_eq_right hlam_pos.ne']
    refine le_min (by linarith) ?_
    have hsq : 2 * lam * (δ * r - (lam / 2) * r ^ 2) ≤ δ ^ 2 := by
      have hid : 2 * lam * (δ * r - (lam / 2) * r ^ 2) = δ ^ 2 - (δ - lam * r) ^ 2 := by ring
      linarith [sq_nonneg (δ - lam * r)]
    have hdiv : δ * r - (lam / 2) * r ^ 2 ≤ δ ^ 2 / (2 * lam) :=
      (le_div_iff₀' (by positivity)).mpr hsq
    linarith

private lemma sum_Icc_int_one_nat (n : ℕ) (g : ℤ → ℝ) :
    ∑ i ∈ Finset.Icc (1 : ℤ) (n : ℤ), g i = ∑ i ∈ Finset.Icc 1 n, g (i : ℤ) := by
  have hmap : (Finset.Icc 1 n).map Nat.castEmbedding = Finset.Icc (1 : ℤ) (n : ℤ) := by
    ext z
    simp only [Finset.mem_map, Finset.mem_Icc, Nat.castEmbedding_apply]
    constructor
    · rintro ⟨k, ⟨hk1, hkn⟩, rfl⟩
      exact ⟨by omega, by omega⟩
    · rintro ⟨hz1, hzn⟩
      refine ⟨z.toNat, ⟨by omega, by omega⟩, by omega⟩
  rw [← hmap, Finset.sum_map]
  rfl

private lemma sum_Icc_split_delayed {E : Type*} [AddCommMonoid E] (G : ℤ → E)
    (hG_init : ∀ s : ℤ, s ≤ 0 → G s = 0) (d : ℕ) {t : ℕ} (ht : 1 ≤ t) :
    (∑ i ∈ Finset.Icc 1 ((t : ℤ) - 1 - (d : ℤ)), G i) +
      (∑ τ ∈ Finset.Icc ((t : ℤ) - (d : ℤ)) (t : ℤ), G τ) =
      ∑ i ∈ Finset.Icc 1 (t : ℤ), G i := by
  by_cases htd : 1 ≤ (t : ℤ) - (d : ℤ)
  · have hunion :
        Finset.Icc (1 : ℤ) ((t : ℤ) - 1 - (d : ℤ)) ∪
          Finset.Icc ((t : ℤ) - (d : ℤ)) (t : ℤ) =
        Finset.Icc (1 : ℤ) (t : ℤ) := by
      ext i
      simp only [Finset.mem_union, Finset.mem_Icc]
      omega
    have hdisj :
        Disjoint (Finset.Icc (1 : ℤ) ((t : ℤ) - 1 - (d : ℤ)))
          (Finset.Icc ((t : ℤ) - (d : ℤ)) (t : ℤ)) := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      rw [Finset.mem_Icc] at hi1 hi2
      omega
    rw [← Finset.sum_union hdisj, hunion]
  · have hemp : Finset.Icc (1 : ℤ) ((t : ℤ) - 1 - (d : ℤ)) = ∅ :=
      Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty, zero_add]
    have hunion :
        Finset.Icc ((t : ℤ) - (d : ℤ)) 0 ∪ Finset.Icc (1 : ℤ) (t : ℤ) =
          Finset.Icc ((t : ℤ) - (d : ℤ)) (t : ℤ) := by
      ext i
      simp only [Finset.mem_union, Finset.mem_Icc]
      omega
    have hdisj :
        Disjoint (Finset.Icc ((t : ℤ) - (d : ℤ)) 0) (Finset.Icc (1 : ℤ) (t : ℤ)) := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      rw [Finset.mem_Icc] at hi1 hi2
      omega
    rw [← hunion, Finset.sum_union hdisj,
      Finset.sum_eq_zero (fun i hi ↦ hG_init i (Finset.mem_Icc.mp hi).2), zero_add]

private lemma sum_Icc_insert_succ {E : Type*} [AddCommMonoid E] (G : ℤ → E) (T : ℕ) :
    ∑ i ∈ Finset.Icc 1 ((T + 1 : ℕ) : ℤ), G i =
      (∑ i ∈ Finset.Icc 1 (T : ℤ), G i) + G ((T + 1 : ℕ) : ℤ) := by
  have hunion :
      Finset.Icc (1 : ℤ) ((T + 1 : ℕ) : ℤ) =
        insert ((T + 1 : ℕ) : ℤ) (Finset.Icc (1 : ℤ) (T : ℤ)) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnotmem : ((T + 1 : ℕ) : ℤ) ∉ Finset.Icc (1 : ℤ) (T : ℤ) := by
    simp only [Finset.mem_Icc]
    omega
  rw [hunion, Finset.sum_insert hnotmem, add_comm]

private lemma sum_Icc_nat_insert_succ {α : Type*} [AddCommMonoid α] (f : ℕ → α) {T : ℕ}
    (hT : 1 ≤ T) :
    ∑ t ∈ Finset.Icc 1 (T + 1), f t = (∑ t ∈ Finset.Icc 1 T, f t) + f (T + 1) := by
  have hunion : Finset.Icc 1 (T + 1) = insert (T + 1) (Finset.Icc 1 T) := by
    ext t
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnotmem : T + 1 ∉ Finset.Icc 1 T := by
    simp only [Finset.mem_Icc]
    omega
  rw [hunion, Finset.sum_insert hnotmem, add_comm]

private lemma abel_sum_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (G : ℤ → E) (x : ℤ → E) (u : E) :
    ∀ {T : ℕ}, 1 ≤ T →
      ∑ t ∈ Finset.Icc 1 T,
        ⟪∑ i ∈ Finset.Icc 1 (t : ℤ), G i,
          x (t : ℤ) - (if t < T then x ((t : ℤ) + 1) else u)⟫_ℝ =
      ∑ t ∈ Finset.Icc 1 T, ⟪G (t : ℤ), x (t : ℤ) - u⟫_ℝ := by
  intro T hT
  induction T with
  | zero => omega
  | succ T ih =>
      rcases eq_or_lt_of_le (Nat.zero_le T) with rfl | hT_pos
      · simp
      · have hT1 : 1 ≤ T := hT_pos
        rw [sum_Icc_nat_insert_succ _ hT1, sum_Icc_nat_insert_succ _ hT1,
          ite_eq_right (lt_irrefl _)]
        have hprev :
            ∑ t ∈ Finset.Icc 1 T,
              ⟪∑ i ∈ Finset.Icc 1 (t : ℤ), G i,
                x (t : ℤ) - (if t < T + 1 then x ((t : ℤ) + 1) else u)⟫_ℝ =
            (∑ t ∈ Finset.Icc 1 T,
              ⟪∑ i ∈ Finset.Icc 1 (t : ℤ), G i,
                x (t : ℤ) - (if t < T then x ((t : ℤ) + 1) else u)⟫_ℝ) -
              ⟪∑ i ∈ Finset.Icc 1 (T : ℤ), G i, x ((T : ℤ) + 1) - u⟫_ℝ := by
          have hsub :
              ∑ t ∈ Finset.Icc 1 T,
                ⟪∑ i ∈ Finset.Icc 1 (t : ℤ), G i,
                  x (t : ℤ) - (if t < T + 1 then x ((t : ℤ) + 1) else u)⟫_ℝ -
              ∑ t ∈ Finset.Icc 1 T,
                ⟪∑ i ∈ Finset.Icc 1 (t : ℤ), G i,
                  x (t : ℤ) - (if t < T then x ((t : ℤ) + 1) else u)⟫_ℝ =
              -⟪∑ i ∈ Finset.Icc 1 (T : ℤ), G i, x ((T : ℤ) + 1) - u⟫_ℝ := by
            rw [← Finset.sum_sub_distrib,
              Finset.sum_eq_single T
                (fun t ht hne ↦ by
                  have ht_lt : t < T := by
                    rw [Finset.mem_Icc] at ht
                    omega
                  have ht_lt1 : t < T + 1 := by omega
                  simp [ht_lt, ht_lt1])
                (fun hnot ↦ absurd (Finset.right_mem_Icc.mpr hT1) hnot)]
            rw [ite_eq_left (Nat.lt_succ_self T), ite_eq_right (lt_irrefl T), ← inner_sub_right]
            have hvec :
                (x (T : ℤ) - x ((T : ℤ) + 1)) - (x (T : ℤ) - u) =
                  -(x ((T : ℤ) + 1) - u) := by abel
            rw [hvec, inner_neg_right]
          linarith
        rw [hprev, ih hT1, sum_Icc_insert_succ]
        have hcast : ((T + 1 : ℕ) : ℤ) = (T : ℤ) + 1 := by omega
        rw [hcast, inner_add_left]
        ring

private lemma telescope_reg_quad {E : Type*} [NormedAddCommGroup E]
    (lam : ℤ → ℝ) (hlam_nonneg : ∀ s : ℤ, 0 ≤ lam s)
    (hlam_mono : ∀ s : ℤ, lam s ≤ lam (s + 1))
    (x : ℤ → E) (u : E) :
    ∀ {T : ℕ}, 1 ≤ T →
      ∑ t ∈ Finset.Icc 1 T,
        ((lam (t : ℤ) / 2) * ‖if t < T then x ((t : ℤ) + 1) else u‖ ^ 2 -
          (lam (t : ℤ) / 2) * ‖x (t : ℤ)‖ ^ 2) ≤
      (lam (T : ℤ) / 2) * ‖u‖ ^ 2 := by
  intro T hT
  induction T with
  | zero => omega
  | succ T ih =>
      rcases eq_or_lt_of_le (Nat.zero_le T) with rfl | hT_pos
      · simp only [zero_add, Finset.Icc_self, Finset.sum_singleton, lt_irrefl, ↓reduceIte,
          Nat.cast_one]
        have hquad : 0 ≤ (lam 1 / 2) * ‖x 1‖ ^ 2 :=
          mul_nonneg (div_nonneg (hlam_nonneg 1) (by norm_num)) (sq_nonneg _)
        linarith
      · have hT1 : 1 ≤ T := hT_pos
        rw [sum_Icc_nat_insert_succ _ hT1, ite_eq_right (lt_irrefl _)]
        have hprev :
            ∑ t ∈ Finset.Icc 1 T,
              ((lam (t : ℤ) / 2) * ‖if t < T + 1 then x ((t : ℤ) + 1) else u‖ ^ 2 -
                (lam (t : ℤ) / 2) * ‖x (t : ℤ)‖ ^ 2) =
            (∑ t ∈ Finset.Icc 1 T,
              ((lam (t : ℤ) / 2) * ‖if t < T then x ((t : ℤ) + 1) else u‖ ^ 2 -
                (lam (t : ℤ) / 2) * ‖x (t : ℤ)‖ ^ 2)) +
              ((lam (T : ℤ) / 2) * ‖x ((T : ℤ) + 1)‖ ^ 2 -
                (lam (T : ℤ) / 2) * ‖u‖ ^ 2) := by
          have hsub :
              ∑ t ∈ Finset.Icc 1 T,
                ((lam (t : ℤ) / 2) * ‖if t < T + 1 then x ((t : ℤ) + 1) else u‖ ^ 2 -
                  (lam (t : ℤ) / 2) * ‖x (t : ℤ)‖ ^ 2) -
              ∑ t ∈ Finset.Icc 1 T,
                ((lam (t : ℤ) / 2) * ‖if t < T then x ((t : ℤ) + 1) else u‖ ^ 2 -
                  (lam (t : ℤ) / 2) * ‖x (t : ℤ)‖ ^ 2) =
              (lam (T : ℤ) / 2) * ‖x ((T : ℤ) + 1)‖ ^ 2 -
                (lam (T : ℤ) / 2) * ‖u‖ ^ 2 := by
            rw [← Finset.sum_sub_distrib,
              Finset.sum_eq_single T
                (fun t ht hne ↦ by
                  have ht_lt : t < T := by
                    rw [Finset.mem_Icc] at ht
                    omega
                  have ht_lt1 : t < T + 1 := by omega
                  simp [ht_lt, ht_lt1])
                (fun hnot ↦ absurd (Finset.right_mem_Icc.mpr hT1) hnot)]
            rw [ite_eq_left (Nat.lt_succ_self T), ite_eq_right (lt_irrefl T)]
            ring
          linarith
        have hcast : ((T + 1 : ℕ) : ℤ) = (T : ℤ) + 1 := by omega
        have hstep := ih hT1
        have hmono : 0 ≤ ((lam ((T : ℤ) + 1) - lam (T : ℤ)) / 2) * ‖x ((T : ℤ) + 1)‖ ^ 2 :=
          mul_nonneg (div_nonneg (sub_nonneg.mpr (hlam_mono (T : ℤ))) (by norm_num)) (sq_nonneg _)
        rw [hprev, hcast]
        linarith

private lemma rangeMax_blockSum_le_windowMax (Δ : ℤ → ℝ) (hΔ_nonneg : ∀ τ : ℤ, 0 ≤ Δ τ)
    (hΔ_init : ∀ τ : ℤ, τ ≤ 0 → Δ τ = 0) (d : ℕ) {r T : ℕ} (hrT : r ≤ T) :
    rangeMax (blockSum Δ d) 0 ((r : ℤ) - (d : ℤ) - 2) ≤
      rangeMax (fun t : ℤ ↦ ∑ τ ∈ Finset.Icc (t - (d : ℤ)) (t - 1), Δ τ) 1 (T : ℤ) := by
  set M := rangeMax (fun t : ℤ ↦ ∑ τ ∈ Finset.Icc (t - (d : ℤ)) (t - 1), Δ τ) 1 (T : ℤ)
  have hM_nonneg : 0 ≤ M :=
    rangeMax_nonneg_of_nonneg _ (Finset.sum_nonneg fun τ _ ↦ hΔ_nonneg τ) (T : ℤ)
  by_cases hcond : (0 : ℤ) ≤ (r : ℤ) - (d : ℤ) - 2
  · refine rangeMax_le (blockSum Δ d) hcond fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    by_cases hj0 : j = 0
    · subst hj0
      rw [blockSum_def, Finset.sum_eq_zero (fun τ hτ ↦ hΔ_init τ (Finset.mem_Icc.mp hτ).2)]
      exact hM_nonneg
    · have hj1 : 1 ≤ j := by omega
      have hmem : j + 1 ∈ Finset.Icc (1 : ℤ) (T : ℤ) := by
        rw [Finset.mem_Icc]
        omega
      have hblock_eq :
          blockSum Δ d j = ∑ τ ∈ Finset.Icc ((j + 1) - (d : ℤ)) ((j + 1) - 1), Δ τ := by
        rw [blockSum_def]
        congr 1
        ext τ
        simp only [Finset.mem_Icc]
        omega
      rw [hblock_eq]
      exact le_rangeMax (fun t : ℤ ↦ ∑ τ ∈ Finset.Icc (t - (d : ℤ)) (t - 1), Δ τ) hmem
  · rw [rangeMax_of_lt (blockSum Δ d) (not_le.mp hcond)]
    exact hM_nonneg

private lemma terminal_reg_bound {κ_M : ℝ} (hκM : 0 < κ_M)
    {Δ : ℤ → ℝ} (hΔ_nonneg : ∀ τ : ℤ, 0 ≤ Δ τ) (hΔ_init : ∀ τ : ℤ, τ ≤ 0 → Δ τ = 0)
    (d T : ℕ) :
    (optFtrlRegParam κ_M Δ d (T : ℤ) / 2) * κ_M ^ 2 ≤
      2 * κ_M * rangeMax (fun t : ℤ ↦ ∑ τ ∈ Finset.Icc (t - (d : ℤ)) (t - 1), Δ τ) 1 (T : ℤ) +
        (Real.sqrt 5 / 2) * κ_M * Real.sqrt (∑ i ∈ Finset.Icc (1 : ℤ) (T : ℤ), Δ i ^ 2) := by
  have hmax := rangeMax_blockSum_le_windowMax Δ hΔ_nonneg hΔ_init d (le_refl T)
  have hsum :
      Real.sqrt (∑ i ∈ Finset.Icc (1 : ℤ) ((T : ℤ) - 1 - (d : ℤ)), Δ i ^ 2) ≤
        Real.sqrt (∑ i ∈ Finset.Icc (1 : ℤ) (T : ℤ), Δ i ^ 2) :=
    Real.sqrt_le_sqrt
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (by omega))
        (fun _ _ _ ↦ sq_nonneg _))
  rw [optFtrlRegParam_def]
  have hle :
      (((4 / κ_M) * rangeMax (blockSum Δ d) 0 ((T : ℤ) - (d : ℤ) - 2) +
          (Real.sqrt 5 / κ_M) *
            Real.sqrt (∑ i ∈ Finset.Icc (1 : ℤ) ((T : ℤ) - 1 - (d : ℤ)), Δ i ^ 2)) / 2) *
        κ_M ^ 2 ≤
      (((4 / κ_M) *
          rangeMax (fun t : ℤ ↦ ∑ τ ∈ Finset.Icc (t - (d : ℤ)) (t - 1), Δ τ) 1 (T : ℤ) +
          (Real.sqrt 5 / κ_M) *
            Real.sqrt (∑ i ∈ Finset.Icc (1 : ℤ) (T : ℤ), Δ i ^ 2)) / 2) *
        κ_M ^ 2 := by
    gcongr
  refine hle.trans_eq ?_
  field_simp [hκM.ne']
  ring

private lemma sum_good_steps_le {κ_M : ℝ} (hκM : 0 < κ_M)
    {Δ lam : ℤ → ℝ} (hΔ_nonneg : ∀ τ : ℤ, 0 ≤ Δ τ) (hlam_nonneg : ∀ s : ℤ, 0 ≤ lam s)
    (T : ℕ) (G_set : Finset ℕ) (hG_sub : G_set ⊆ Finset.Icc 1 T)
    (hG_cond : ∀ s ∈ G_set, 0 < Δ (s : ℤ) →
      (1 / 2) * Real.sqrt (∑ i ∈ Finset.Icc (1 : ℤ) (s : ℤ), Δ i ^ 2) ≤ κ_M * lam (s : ℤ)) :
    ∑ s ∈ G_set, stepTerm κ_M (lam (s : ℤ)) (Δ (s : ℤ)) ≤
      2 * κ_M * Real.sqrt (∑ s ∈ G_set, Δ (s : ℤ) ^ 2) := by
  let a : ℕ → ℝ := fun n ↦
    Real.sqrt (∑ i ∈ Finset.Icc 1 n, if i ∈ G_set then Δ (i : ℤ) ^ 2 else 0)
  have ha0 : a 0 = 0 := by simp [a]
  have haT : a T = Real.sqrt (∑ s ∈ G_set, Δ (s : ℤ) ^ 2) := by
    simp only [a]
    congr 1
    rw [← Finset.sum_filter]
    congr 1
    ext s
    simp only [Finset.mem_filter]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hG_sub h, h⟩⟩
  have ha_nonneg : ∀ n : ℕ, 0 ≤ a n := fun _ ↦ Real.sqrt_nonneg _
  have ha_succ_sq : ∀ k : ℕ,
      a (k + 1) ^ 2 = a k ^ 2 + (if k + 1 ∈ G_set then Δ ((k + 1 : ℕ) : ℤ) ^ 2 else 0) := by
    intro k
    simp only [a]
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity),
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity)]
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · rw [zero_add, Finset.Icc_self, Finset.sum_singleton, Finset.Icc_eq_empty (by omega),
        Finset.sum_empty, zero_add]
    · rw [sum_Icc_nat_insert_succ _ hk_pos]
  have ha_mono : ∀ k : ℕ, a k ≤ a (k + 1) := by
    intro k
    refine Real.sqrt_le_sqrt ?_
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · rw [zero_add, Finset.Icc_self, Finset.sum_singleton, Finset.Icc_eq_empty (by omega),
        Finset.sum_empty]
      split_ifs <;> positivity
    · rw [sum_Icc_nat_insert_succ _ hk_pos]
      exact le_add_of_nonneg_right (by split_ifs <;> positivity)
  have hstep : ∀ k ∈ Finset.range T,
      (if k + 1 ∈ G_set then stepTerm κ_M (lam ((k + 1 : ℕ) : ℤ)) (Δ ((k + 1 : ℕ) : ℤ)) else 0) ≤
        2 * κ_M * (a (k + 1) - a k) := by
    intro k hk
    by_cases hkG : k + 1 ∈ G_set
    · rw [ite_eq_left hkG]
      rcases eq_or_lt_of_le (hΔ_nonneg ((k + 1 : ℕ) : ℤ)) with hΔ0 | hΔ_pos
      · rw [← hΔ0, stepTerm_zero]
        exact mul_nonneg (by positivity) (sub_nonneg.mpr (ha_mono k))
      · have hcond := hG_cond (k + 1) hkG hΔ_pos
        have ha_le_sig :
            a (k + 1) ≤ Real.sqrt (∑ i ∈ Finset.Icc (1 : ℤ) ((k + 1 : ℕ) : ℤ), Δ i ^ 2) := by
          rw [sum_Icc_int_one_nat (k + 1)]
          refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
          split_ifs
          · exact le_rfl
          · exact sq_nonneg _
        have hsq_eq : a (k + 1) ^ 2 - a k ^ 2 = Δ ((k + 1 : ℕ) : ℤ) ^ 2 := by
          have := ha_succ_sq k
          rw [ite_eq_left hkG] at this
          linarith
        have ha_pos : 0 < a (k + 1) := by
          have hsq_pos : 0 < a (k + 1) ^ 2 := by
            have : 0 ≤ a k ^ 2 := sq_nonneg _
            have : 0 < Δ ((k + 1 : ℕ) : ℤ) ^ 2 := sq_pos_of_pos hΔ_pos
            linarith
          nlinarith [ha_nonneg (k + 1)]
        have hlam_ge : (1 / 2) * a (k + 1) ≤ κ_M * lam ((k + 1 : ℕ) : ℤ) := by
          linarith
        have hlam_pos : 0 < lam ((k + 1 : ℕ) : ℤ) := by
          have : 0 < κ_M * lam ((k + 1 : ℕ) : ℤ) := by linarith
          rcases eq_or_lt_of_le (hlam_nonneg ((k + 1 : ℕ) : ℤ)) with h0 | hpos
          · rw [← h0, mul_zero] at this
            exact absurd this (lt_irrefl _)
          · exact hpos
        refine (stepTerm_le_div hlam_pos).trans ?_
        have hdiv1 :
            Δ ((k + 1 : ℕ) : ℤ) ^ 2 / (2 * lam ((k + 1 : ℕ) : ℤ)) ≤
              κ_M * (Δ ((k + 1 : ℕ) : ℤ) ^ 2 / a (k + 1)) := by
          rw [div_le_iff₀ (by positivity)]
          have h1 :
              Δ ((k + 1 : ℕ) : ℤ) ^ 2 ≤
                (κ_M * (Δ ((k + 1 : ℕ) : ℤ) ^ 2 / a (k + 1))) * (2 * lam ((k + 1 : ℕ) : ℤ)) := by
            have hid :
                (κ_M * (Δ ((k + 1 : ℕ) : ℤ) ^ 2 / a (k + 1))) * (2 * lam ((k + 1 : ℕ) : ℤ)) =
                  (Δ ((k + 1 : ℕ) : ℤ) ^ 2 / a (k + 1)) * (2 * (κ_M * lam ((k + 1 : ℕ) : ℤ))) := by
              ring
            rw [hid]
            calc
              Δ ((k + 1 : ℕ) : ℤ) ^ 2
                  = (Δ ((k + 1 : ℕ) : ℤ) ^ 2 / a (k + 1)) * a (k + 1) := by
                    field_simp [ha_pos.ne']
              _ ≤ (Δ ((k + 1 : ℕ) : ℤ) ^ 2 / a (k + 1)) * (2 * (κ_M * lam ((k + 1 : ℕ) : ℤ))) := by
                    gcongr
                    linarith
          exact h1
        have hdiff_le : Δ ((k + 1 : ℕ) : ℤ) ^ 2 / a (k + 1) ≤ 2 * (a (k + 1) - a k) := by
          rw [div_le_iff₀ ha_pos]
          have hsum_le : a (k + 1) + a k ≤ 2 * a (k + 1) := by linarith [ha_mono k]
          have hsub_nonneg : 0 ≤ a (k + 1) - a k := sub_nonneg.mpr (ha_mono k)
          nlinarith
        exact hdiv1.trans ((mul_le_mul_of_nonneg_left hdiff_le hκM.le).trans_eq (by ring))
    · rw [ite_eq_right hkG]
      exact mul_nonneg (by positivity) (sub_nonneg.mpr (ha_mono k))
  have hsum_eq :
      ∑ s ∈ G_set, stepTerm κ_M (lam (s : ℤ)) (Δ (s : ℤ)) =
        ∑ k ∈ Finset.range T,
          if k + 1 ∈ G_set then
            stepTerm κ_M (lam ((k + 1 : ℕ) : ℤ)) (Δ ((k + 1 : ℕ) : ℤ))
          else 0 := by
    have hfilter :
        ∑ s ∈ G_set, stepTerm κ_M (lam (s : ℤ)) (Δ (s : ℤ)) =
          ∑ s ∈ Finset.Icc 1 T,
            if s ∈ G_set then stepTerm κ_M (lam (s : ℤ)) (Δ (s : ℤ)) else 0 := by
      rw [← Finset.sum_filter]
      congr 1
      ext s
      simp only [Finset.mem_filter]
      exact ⟨fun h ↦ ⟨hG_sub h, h⟩, fun h ↦ h.2⟩
    rw [hfilter]
    refine Finset.sum_bij (fun s hs ↦ s - 1) ?_ ?_ ?_ ?_
    · intro s hs
      rw [Finset.mem_Icc] at hs
      rw [Finset.mem_range]
      omega
    · intro s₁ hs₁ s₂ hs₂ h
      rw [Finset.mem_Icc] at hs₁ hs₂
      omega
    · intro k hk
      rw [Finset.mem_range] at hk
      refine ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro s hs
      rw [Finset.mem_Icc] at hs
      have hnat : s - 1 + 1 = s := by omega
      simp [hnat]
  rw [hsum_eq]
  refine (Finset.sum_le_sum hstep).trans ?_
  rw [← Finset.mul_sum, Finset.sum_range_sub a T, haT, ha0, sub_zero]

private lemma sqrt_five_bounds :
    (223 / 100 : ℝ) < Real.sqrt 5 ∧ Real.sqrt 5 < 5 / 2 := by
  constructor
  · have hsq : ((223 / 100 : ℝ)) ^ 2 < 5 := by norm_num
    calc
      (223 / 100 : ℝ) = Real.sqrt ((223 / 100 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ < Real.sqrt 5 := Real.sqrt_lt_sqrt (by norm_num) hsq
  · have hsq : (5 : ℝ) < (5 / 2 : ℝ) ^ 2 := by norm_num
    calc
      Real.sqrt 5 < Real.sqrt ((5 / 2 : ℝ) ^ 2) := Real.sqrt_lt_sqrt (by norm_num) hsq
      _ = 5 / 2 := Real.sqrt_sq (by norm_num)

private lemma sum_bad_steps_induction {κ_M : ℝ} (hκM : 0 < κ_M)
    {Δ : ℤ → ℝ} (hΔ_nonneg : ∀ τ : ℤ, 0 ≤ Δ τ) (hΔ_init : ∀ τ : ℤ, τ ≤ 0 → Δ τ = 0)
    (d : ℕ) :
    ∀ (n : ℕ) (K : Finset ℕ), K.card = n →
      (hKne : K.Nonempty) →
      (∀ s ∈ K, 1 ≤ s ∧ 0 < Δ (s : ℤ) ∧
        κ_M * optFtrlRegParam κ_M Δ d (s : ℤ) <
          (1 / 2) * Real.sqrt (∑ i ∈ Finset.Icc (1 : ℤ) (s : ℤ), Δ i ^ 2)) →
      ∑ s ∈ K, Δ (s : ℤ) ≤
        rangeMax (fun t : ℤ ↦ ∑ τ ∈ Finset.Icc (t - (d : ℤ)) (t - 1), Δ τ) 1 (K.max' hKne : ℤ) +
          (1 + (1 / 2) / (Real.sqrt 5 - 1 / 2)) *
            Real.sqrt (∑ i ∈ Finset.Icc (1 : ℤ) (K.max' hKne : ℤ), Δ i ^ 2) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro K hcard hKne hK
    set r : ℕ := K.max' hKne
    have hr_mem : r ∈ K := Finset.max'_mem K hKne
    obtain ⟨hr1, hr_pos, hr_cond⟩ := hK r hr_mem
    set C : ℝ := (1 / 2) / (Real.sqrt 5 - 1 / 2)
    obtain ⟨hsqrt5_lo, hsqrt5_hi⟩ := sqrt_five_bounds
    have hdenom_pos : 0 < Real.sqrt 5 - 1 / 2 := by linarith
    have hC_pos : 0 < C := by positivity
    let I : Finset ℕ := K.filter (fun s : ℕ ↦ r ≤ s + d)
    let K' : Finset ℕ := K.filter (fun s : ℕ ↦ ¬ (r ≤ s + d))
    have hsplit : ∑ s ∈ K, Δ (s : ℤ) = (∑ s ∈ I, Δ (s : ℤ)) + (∑ s ∈ K', Δ (s : ℤ)) :=
      (Finset.sum_filter_add_sum_filter_not K (fun s : ℕ ↦ r ≤ s + d) (fun s ↦ Δ (s : ℤ))).symm
    have hI_le :
        ∑ s ∈ I, Δ (s : ℤ) ≤
          Δ (r : ℤ) +
            rangeMax (fun t : ℤ ↦ ∑ τ ∈ Finset.Icc (t - (d : ℤ)) (t - 1), Δ τ) 1 (r : ℤ) := by
      have hr_in_I : r ∈ I := Finset.mem_filter.mpr ⟨hr_mem, by omega⟩
      have hI_split : ∑ s ∈ I, Δ (s : ℤ) = Δ (r : ℤ) + ∑ s ∈ I.erase r, Δ (s : ℤ) := by
        rw [← Finset.add_sum_erase I (fun s ↦ Δ (s : ℤ)) hr_in_I]
      rw [hI_split]
      have herase_le :
          ∑ s ∈ I.erase r, Δ (s : ℤ) ≤
            ∑ τ ∈ Finset.Icc ((r : ℤ) - (d : ℤ)) ((r : ℤ) - 1), Δ τ := by
        have hmap_eq :
            ∑ s ∈ I.erase r, Δ (s : ℤ) =
              ∑ τ ∈ (I.erase r).map Nat.castEmbedding, Δ τ := by
          rw [Finset.sum_map]
          rfl
        rw [hmap_eq]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun τ _ _ ↦ hΔ_nonneg τ)
        intro τ hτ
        rw [Finset.mem_map] at hτ
        obtain ⟨s, hs, rfl⟩ := hτ
        rw [Finset.mem_erase, Finset.mem_filter] at hs
        have hs_le : s ≤ r := Finset.le_max' K s hs.2.1
        rw [Finset.mem_Icc]
        simp only [Nat.castEmbedding_apply]
        omega
      refine add_le_add_right (herase_le.trans ?_) _
      exact le_rangeMax (fun t : ℤ ↦ ∑ τ ∈ Finset.Icc (t - (d : ℤ)) (t - 1), Δ τ)
        (Finset.right_mem_Icc.mpr (by exact_mod_cast hr1))
    have hK'_le :
        ∑ s ∈ K', Δ (s : ℤ) ≤
          C * Real.sqrt (∑ i ∈ Finset.Icc (1 : ℤ) (r : ℤ), Δ i ^ 2) := by
      by_cases hK'ne : K'.Nonempty
      · have hK'_ssubset : K' ⊂ K := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ K, ?_⟩
          intro heq
          have hr_in : r ∈ K' := heq.symm ▸ hr_mem
          rw [Finset.mem_filter] at hr_in
          omega
        have hK'_card : K'.card < n := by
          rw [← hcard]
          exact Finset.card_lt_card hK'_ssubset
        have hK'_cond : ∀ s ∈ K', 1 ≤ s ∧ 0 < Δ (s : ℤ) ∧
            κ_M * optFtrlRegParam κ_M Δ d (s : ℤ) <
              (1 / 2) * Real.sqrt (∑ i ∈ Finset.Icc (1 : ℤ) (s : ℤ), Δ i ^ 2) :=
          fun s hs ↦ hK s (Finset.filter_subset _ K hs)
        have hih := ih K'.card hK'_card K' rfl hK'ne hK'_cond
        set r' : ℕ := K'.max' hK'ne
        have hr'_mem : r' ∈ K' := Finset.max'_mem K' hK'ne
        have hr'_lt : r' + d < r := by
          have := (Finset.mem_filter.mp hr'_mem).2
          omega
        have hr'1 : 1 ≤ r' := (hK'_cond r' hr'_mem).1
        have hM_r' :
            rangeMax (fun t : ℤ ↦ ∑ τ ∈ Finset.Icc (t - (d : ℤ)) (t - 1), Δ τ) 1 (r' : ℤ) ≤
              rangeMax (blockSum Δ d) 0 ((r : ℤ) - (d : ℤ) - 2) := by
          refine rangeMax_le _ (by exact_mod_cast hr'1) fun t ht ↦ ?_
          rw [Finset.mem_Icc] at ht
          have hmem : t - 1 ∈ Finset.Icc 0 ((r : ℤ) - (d : ℤ) - 2) := by
            rw [Finset.mem_Icc]
            omega
          have hbeq :
              (∑ τ ∈ Finset.Icc (t - (d : ℤ)) (t - 1), Δ τ) = blockSum Δ d (t - 1) := by
            rw [blockSum_def]
            congr 1
            ext τ
            simp only [Finset.mem_Icc]
            omega
          rw [hbeq]
          exact le_rangeMax (blockSum Δ d) hmem
        have hsig_r' :
            Real.sqrt (∑ i ∈ Finset.Icc (1 : ℤ) (r' : ℤ), Δ i ^ 2) ≤
              Real.sqrt (∑ i ∈ Finset.Icc (1 : ℤ) ((r : ℤ) - 1 - (d : ℤ)), Δ i ^ 2) :=
          Real.sqrt_le_sqrt
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (by omega))
              (fun _ _ _ ↦ sq_nonneg _))
        have h0 : blockSum Δ d 0 = 0 := by
          rw [blockSum_def]
          exact Finset.sum_eq_zero fun τ hτ ↦ hΔ_init τ (Finset.mem_Icc.mp hτ).2
        have hrmax_nonneg : 0 ≤ rangeMax (blockSum Δ d) 0 ((r : ℤ) - (d : ℤ) - 2) :=
          rangeMax_nonneg_of_nonneg (blockSum Δ d) (by simp [h0]) _
        have hsqrt5_pos : 0 < Real.sqrt 5 := by linarith
        set γ : ℝ := (1 + C) / Real.sqrt 5
        have hγ_nonneg : 0 ≤ γ := by positivity
        have h4γ : 1 ≤ 4 * γ := by
          have : Real.sqrt 5 ≤ 4 * (1 + C) := by linarith
          rw [show 4 * γ = (4 * (1 + C)) / Real.sqrt 5 by ring, le_div_iff₀ hsqrt5_pos]
          linarith
        have hκlam_eq :
            κ_M * optFtrlRegParam κ_M Δ d (r : ℤ) =
              4 * rangeMax (blockSum Δ d) 0 ((r : ℤ) - (d : ℤ) - 2) +
                Real.sqrt 5 *
                  Real.sqrt (∑ i ∈ Finset.Icc (1 : ℤ) ((r : ℤ) - 1 - (d : ℤ)), Δ i ^ 2) := by
          rw [optFtrlRegParam_def]
          field_simp [hκM.ne']
        have hC_id : ((1 / 2) * (1 + C)) / Real.sqrt 5 = C := by
          have h1C : 1 + C = Real.sqrt 5 / (Real.sqrt 5 - 1 / 2) := by
            simp only [C]
            rw [one_add_div hdenom_pos.ne']
            ring
          rw [h1C]
          simp only [C]
          field_simp [hsqrt5_pos.ne', hdenom_pos.ne']
        calc
          ∑ s ∈ K', Δ (s : ℤ)
              ≤ rangeMax (fun t : ℤ ↦ ∑ τ ∈ Finset.Icc (t - (d : ℤ)) (t - 1), Δ τ) 1 (r' : ℤ) +
                  (1 + C) * Real.sqrt (∑ i ∈ Finset.Icc (1 : ℤ) (r' : ℤ), Δ i ^ 2) := hih
          _ ≤ 1 * rangeMax (blockSum Δ d) 0 ((r : ℤ) - (d : ℤ) - 2) +
                (1 + C) *
                  Real.sqrt (∑ i ∈ Finset.Icc (1 : ℤ) ((r : ℤ) - 1 - (d : ℤ)), Δ i ^ 2) := by
                rw [one_mul]
                exact add_le_add hM_r' (mul_le_mul_of_nonneg_left hsig_r' (by positivity))
          _ ≤ (4 * γ) * rangeMax (blockSum Δ d) 0 ((r : ℤ) - (d : ℤ) - 2) +
                (γ * Real.sqrt 5) *
                  Real.sqrt (∑ i ∈ Finset.Icc (1 : ℤ) ((r : ℤ) - 1 - (d : ℤ)), Δ i ^ 2) := by
                refine add_le_add (mul_le_mul_of_nonneg_right h4γ hrmax_nonneg) ?_
                have hγ5 : 1 + C = γ * Real.sqrt 5 := by
                  simp only [γ]
                  field_simp [hsqrt5_pos.ne']
                rw [hγ5]
          _ = γ * (κ_M * optFtrlRegParam κ_M Δ d (r : ℤ)) := by
                rw [hκlam_eq]
                ring
          _ ≤ γ * ((1 / 2) * Real.sqrt (∑ i ∈ Finset.Icc (1 : ℤ) (r : ℤ), Δ i ^ 2)) :=
                mul_le_mul_of_nonneg_left hr_cond.le hγ_nonneg
          _ = C * Real.sqrt (∑ i ∈ Finset.Icc (1 : ℤ) (r : ℤ), Δ i ^ 2) := by
                have hmul :
                    γ * ((1 / 2) * Real.sqrt (∑ i ∈ Finset.Icc (1 : ℤ) (r : ℤ), Δ i ^ 2)) =
                      (((1 / 2) * (1 + C)) / Real.sqrt 5) *
                        Real.sqrt (∑ i ∈ Finset.Icc (1 : ℤ) (r : ℤ), Δ i ^ 2) := by
                  simp only [γ]
                  ring
                rw [hmul, hC_id]
      · rw [Finset.not_nonempty_iff_eq_empty] at hK'ne
        rw [hK'ne, Finset.sum_empty]
        positivity
    have hΔr_le_sig : Δ (r : ℤ) ≤ Real.sqrt (∑ i ∈ Finset.Icc (1 : ℤ) (r : ℤ), Δ i ^ 2) := by
      have hr_in : (r : ℤ) ∈ Finset.Icc (1 : ℤ) (r : ℤ) :=
        Finset.right_mem_Icc.mpr (by exact_mod_cast hr1)
      have hsq : Δ (r : ℤ) ^ 2 ≤ ∑ i ∈ Finset.Icc (1 : ℤ) (r : ℤ), Δ i ^ 2 :=
        Finset.single_le_sum (fun i _ ↦ sq_nonneg (Δ i)) hr_in
      calc
        Δ (r : ℤ) = Real.sqrt (Δ (r : ℤ) ^ 2) := (Real.sqrt_sq (hΔ_nonneg (r : ℤ))).symm
        _ ≤ Real.sqrt (∑ i ∈ Finset.Icc (1 : ℤ) (r : ℤ), Δ i ^ 2) := Real.sqrt_le_sqrt hsq
    calc
      ∑ s ∈ K, Δ (s : ℤ)
          = (∑ s ∈ I, Δ (s : ℤ)) + (∑ s ∈ K', Δ (s : ℤ)) := hsplit
      _ ≤ (Δ (r : ℤ) +
            rangeMax (fun t : ℤ ↦ ∑ τ ∈ Finset.Icc (t - (d : ℤ)) (t - 1), Δ τ) 1 (r : ℤ)) +
            C * Real.sqrt (∑ i ∈ Finset.Icc (1 : ℤ) (r : ℤ), Δ i ^ 2) := add_le_add hI_le hK'_le
      _ ≤ (Real.sqrt (∑ i ∈ Finset.Icc (1 : ℤ) (r : ℤ), Δ i ^ 2) +
            rangeMax (fun t : ℤ ↦ ∑ τ ∈ Finset.Icc (t - (d : ℤ)) (t - 1), Δ τ) 1 (r : ℤ)) +
            C * Real.sqrt (∑ i ∈ Finset.Icc (1 : ℤ) (r : ℤ), Δ i ^ 2) := by
            linarith
      _ = rangeMax (fun t : ℤ ↦ ∑ τ ∈ Finset.Icc (t - (d : ℤ)) (t - 1), Δ τ) 1 (r : ℤ) +
            (1 + C) * Real.sqrt (∑ i ∈ Finset.Icc (1 : ℤ) (r : ℤ), Δ i ^ 2) := by ring

private lemma sum_sq_le_sq_sum (s : Finset ℤ) (f : ℤ → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∑ i ∈ s, f i ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have ha_nonneg : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
      have hs_nonneg : 0 ≤ ∑ i ∈ s, f i :=
        Finset.sum_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      have ih' := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      nlinarith

private lemma sum_bad_steps_le {κ_M : ℝ} (hκM : 0 < κ_M)
    {Δ : ℤ → ℝ} (hΔ_nonneg : ∀ τ : ℤ, 0 ≤ Δ τ) (hΔ_init : ∀ τ : ℤ, τ ≤ 0 → Δ τ = 0)
    (d T : ℕ) (B : Finset ℕ) (hB_sub : B ⊆ Finset.Icc 1 T)
    (hB_cond : ∀ s ∈ B, 0 < Δ (s : ℤ) ∧
      κ_M * optFtrlRegParam κ_M Δ d (s : ℤ) <
        (1 / 2) * Real.sqrt (∑ i ∈ Finset.Icc (1 : ℤ) (s : ℤ), Δ i ^ 2)) :
    ∃ r : ℕ,
      (B.Nonempty → r ∈ B) ∧
      ∑ s ∈ B, stepTerm κ_M (optFtrlRegParam κ_M Δ d (s : ℤ)) (Δ (s : ℤ)) ≤
        6 * κ_M *
          rangeMax (fun t : ℤ ↦ ∑ τ ∈ Finset.Icc (t - (d : ℤ)) (t - 1), Δ τ) 1 (T : ℤ) +
          (8697 / 3287) * κ_M * (if B.Nonempty then Δ (r : ℤ) else 0) := by
  set M := rangeMax (fun t : ℤ ↦ ∑ τ ∈ Finset.Icc (t - (d : ℤ)) (t - 1), Δ τ) 1 (T : ℤ)
  have hM_nonneg : 0 ≤ M :=
    rangeMax_nonneg_of_nonneg _ (Finset.sum_nonneg fun τ _ ↦ hΔ_nonneg τ) (T : ℤ)
  by_cases hBne : B.Nonempty
  · set r : ℕ := B.max' hBne
    have hr_mem : r ∈ B := Finset.max'_mem B hBne
    have hr_Icc : r ∈ Finset.Icc 1 T := hB_sub hr_mem
    obtain ⟨hr1, hrT⟩ := Finset.mem_Icc.mp hr_Icc
    obtain ⟨hr_pos, hr_cond⟩ := hB_cond r hr_mem
    have hK_cond : ∀ s ∈ B, 1 ≤ s ∧ 0 < Δ (s : ℤ) ∧
        κ_M * optFtrlRegParam κ_M Δ d (s : ℤ) <
          (1 / 2) * Real.sqrt (∑ i ∈ Finset.Icc (1 : ℤ) (s : ℤ), Δ i ^ 2) := by
      intro s hs
      exact ⟨(Finset.mem_Icc.mp (hB_sub hs)).1, hB_cond s hs⟩
    have hind := sum_bad_steps_induction hκM hΔ_nonneg hΔ_init d B.card B rfl hBne hK_cond
    have hM_r_le :
        rangeMax (fun t : ℤ ↦ ∑ τ ∈ Finset.Icc (t - (d : ℤ)) (t - 1), Δ τ) 1 (r : ℤ) ≤ M :=
      rangeMax_mono_right _ (Finset.sum_nonneg fun τ _ ↦ hΔ_nonneg τ) (by exact_mod_cast hrT)
    have hsqrt5_lo := sqrt_five_bounds.1
    have hdenom_pos : 0 < Real.sqrt 5 - 1 / 2 := by linarith
    have h1C_le : 1 + (1 / 2) / (Real.sqrt 5 - 1 / 2) ≤ 223 / 173 := by
      have hid : 1 + (1 / 2) / (Real.sqrt 5 - 1 / 2) = Real.sqrt 5 / (Real.sqrt 5 - 1 / 2) := by
        rw [one_add_div hdenom_pos.ne']
        ring
      rw [hid, div_le_div_iff₀ hdenom_pos (by norm_num)]
      linarith
    set sigR := Real.sqrt (∑ i ∈ Finset.Icc (1 : ℤ) (r : ℤ), Δ i ^ 2)
    set sigPrev := Real.sqrt (∑ i ∈ Finset.Icc (1 : ℤ) ((r : ℤ) - 1 - (d : ℤ)), Δ i ^ 2)
    have hsigR_nonneg : 0 ≤ sigR := Real.sqrt_nonneg _
    have hsigPrev_nonneg : 0 ≤ sigPrev := Real.sqrt_nonneg _
    have hκlam_ge : Real.sqrt 5 * sigPrev ≤ κ_M * optFtrlRegParam κ_M Δ d (r : ℤ) := by
      have h0 : blockSum Δ d 0 = 0 := by
        rw [blockSum_def]
        exact Finset.sum_eq_zero fun τ hτ ↦ hΔ_init τ (Finset.mem_Icc.mp hτ).2
      have hrmax_nonneg : 0 ≤ rangeMax (blockSum Δ d) 0 ((r : ℤ) - (d : ℤ) - 2) :=
        rangeMax_nonneg_of_nonneg (blockSum Δ d) (by simp [h0]) _
      rw [optFtrlRegParam_def]
      have heq :
          κ_M * ((4 / κ_M) * rangeMax (blockSum Δ d) 0 ((r : ℤ) - (d : ℤ) - 2) +
            (Real.sqrt 5 / κ_M) * sigPrev) =
            4 * rangeMax (blockSum Δ d) 0 ((r : ℤ) - (d : ℤ) - 2) + Real.sqrt 5 * sigPrev := by
        field_simp [hκM.ne']
      rw [heq]
      linarith
    have hprev_sq : 5 * sigPrev ^ 2 ≤ (1 / 4) * sigR ^ 2 := by
      have hle : Real.sqrt 5 * sigPrev ≤ (1 / 2) * sigR := hκlam_ge.trans hr_cond.le
      have hsq := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg 5) hsigPrev_nonneg) hle 2
      rw [mul_pow, Real.sq_sqrt (by norm_num), mul_pow] at hsq
      linarith
    have hdiff_sq : sigR ^ 2 - sigPrev ^ 2 ≤ (M + Δ (r : ℤ)) ^ 2 := by
      have hsigR_sq : sigR ^ 2 = ∑ i ∈ Finset.Icc (1 : ℤ) (r : ℤ), Δ i ^ 2 :=
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      have hsigPrev_sq : sigPrev ^ 2 = ∑ i ∈ Finset.Icc (1 : ℤ) ((r : ℤ) - 1 - (d : ℤ)), Δ i ^ 2 :=
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      have hsub_le :
          ∑ i ∈ Finset.Icc (1 : ℤ) (r : ℤ), Δ i ^ 2 ≤
            (∑ i ∈ Finset.Icc (1 : ℤ) ((r : ℤ) - 1 - (d : ℤ)), Δ i ^ 2) +
              (∑ i ∈ Finset.Icc ((r : ℤ) - (d : ℤ)) (r : ℤ), Δ i ^ 2) := by
        rw [← Finset.sum_union_inter]
        refine le_add_of_le_of_nonneg (Finset.sum_le_sum_of_subset_of_nonneg ?_
          (fun _ _ _ ↦ sq_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        intro i hi
        rw [Finset.mem_Icc] at hi
        rw [Finset.mem_union, Finset.mem_Icc, Finset.mem_Icc]
        omega
      have htail_split :
          ∑ i ∈ Finset.Icc ((r : ℤ) - (d : ℤ)) (r : ℤ), Δ i ^ 2 =
            Δ (r : ℤ) ^ 2 + ∑ i ∈ Finset.Icc ((r : ℤ) - (d : ℤ)) ((r : ℤ) - 1), Δ i ^ 2 := by
        have hunion :
            Finset.Icc ((r : ℤ) - (d : ℤ)) (r : ℤ) =
              insert (r : ℤ) (Finset.Icc ((r : ℤ) - (d : ℤ)) ((r : ℤ) - 1)) := by
          ext i
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        have hnot : (r : ℤ) ∉ Finset.Icc ((r : ℤ) - (d : ℤ)) ((r : ℤ) - 1) := by
          simp only [Finset.mem_Icc]
          omega
        rw [hunion, Finset.sum_insert hnot]
      have hwin_le_M :
          ∑ i ∈ Finset.Icc ((r : ℤ) - (d : ℤ)) ((r : ℤ) - 1), Δ i ^ 2 ≤ M ^ 2 := by
        have h1 := sum_sq_le_sq_sum (Finset.Icc ((r : ℤ) - (d : ℤ)) ((r : ℤ) - 1)) Δ
          (fun i _ ↦ hΔ_nonneg i)
        have h2 : ∑ i ∈ Finset.Icc ((r : ℤ) - (d : ℤ)) ((r : ℤ) - 1), Δ i ≤ M :=
          le_rangeMax (fun t : ℤ ↦ ∑ τ ∈ Finset.Icc (t - (d : ℤ)) (t - 1), Δ τ)
            (Finset.mem_Icc.mpr ⟨by exact_mod_cast hr1, by exact_mod_cast hrT⟩)
        have hsum_nonneg : 0 ≤ ∑ i ∈ Finset.Icc ((r : ℤ) - (d : ℤ)) ((r : ℤ) - 1), Δ i :=
          Finset.sum_nonneg fun i _ ↦ hΔ_nonneg i
        exact h1.trans (pow_le_pow_left₀ hsum_nonneg h2 2)
      have hsq_add : M ^ 2 + Δ (r : ℤ) ^ 2 ≤ (M + Δ (r : ℤ)) ^ 2 := by
        nlinarith [hΔ_nonneg (r : ℤ)]
      linarith
    have hsigR_le : sigR ≤ (39 / 38) * (M + Δ (r : ℤ)) := by
      have hquad : ((38 / 39) * sigR) ^ 2 ≤ (M + Δ (r : ℤ)) ^ 2 := by nlinarith
      have hnonneg1 : 0 ≤ (38 / 39) * sigR := by positivity
      have hnonneg2 : 0 ≤ M + Δ (r : ℤ) := add_nonneg hM_nonneg (hΔ_nonneg (r : ℤ))
      nlinarith
    have hsumB_Δ :
        ∑ s ∈ B, Δ (s : ℤ) ≤ (15271 / 6574) * M + (8697 / 6574) * Δ (r : ℤ) := by
      have h1 :
          (1 + (1 / 2) / (Real.sqrt 5 - 1 / 2)) * sigR ≤
            (223 / 173) * ((39 / 38) * (M + Δ (r : ℤ))) := by
        exact mul_le_mul h1C_le hsigR_le hsigR_nonneg (by norm_num)
      linarith
    refine ⟨r, fun _ ↦ hr_mem, ?_⟩
    rw [ite_eq_left hBne]
    calc
      ∑ s ∈ B, stepTerm κ_M (optFtrlRegParam κ_M Δ d (s : ℤ)) (Δ (s : ℤ))
          ≤ ∑ s ∈ B, 2 * κ_M * Δ (s : ℤ) :=
            Finset.sum_le_sum fun s _ ↦ stepTerm_le_two_mul
      _ = 2 * κ_M * ∑ s ∈ B, Δ (s : ℤ) := by rw [← Finset.mul_sum]
      _ ≤ 2 * κ_M * ((15271 / 6574) * M + (8697 / 6574) * Δ (r : ℤ)) :=
            mul_le_mul_of_nonneg_left hsumB_Δ (by positivity)
      _ ≤ 6 * κ_M * M + (8697 / 3287) * κ_M * Δ (r : ℤ) := by
            have hκM_nonneg : 0 ≤ κ_M * M := mul_nonneg hκM.le hM_nonneg
            nlinarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hBne
    refine ⟨0, fun h ↦ absurd (Finset.not_nonempty_iff_eq_empty.mpr hBne) (not_not.mpr h), ?_⟩
    rw [ite_eq_right (Finset.not_nonempty_iff_eq_empty.mpr hBne), hBne, Finset.sum_empty, mul_zero,
      add_zero]
    positivity

private lemma combine_bad_and_good_le {κ_M : ℝ} (hκM : 0 ≤ κ_M)
    {Δ : ℤ → ℝ} (hΔ_nonneg : ∀ τ : ℤ, 0 ≤ Δ τ)
    (T : ℕ) (B G_set : Finset ℕ) (hBG_disj : Disjoint B G_set)
    (hBG_union : B ∪ G_set = Finset.Icc 1 T)
    (r : ℕ) (hr : B.Nonempty → r ∈ B) :
    (8697 / 3287) * κ_M * (if B.Nonempty then Δ (r : ℤ) else 0) +
        2 * κ_M * Real.sqrt (∑ s ∈ G_set, Δ (s : ℤ) ^ 2) ≤
      (3 * Real.sqrt 5 / 2) * κ_M * Real.sqrt (∑ i ∈ Finset.Icc (1 : ℤ) (T : ℤ), Δ i ^ 2) := by
  set S_G := Real.sqrt (∑ s ∈ G_set, Δ (s : ℤ) ^ 2)
  set S := Real.sqrt (∑ i ∈ Finset.Icc (1 : ℤ) (T : ℤ), Δ i ^ 2)
  have hSG_nonneg : 0 ≤ S_G := Real.sqrt_nonneg _
  have hS_nonneg : 0 ≤ S := Real.sqrt_nonneg _
  have hS_sq : S ^ 2 = ∑ s ∈ Finset.Icc 1 T, Δ (s : ℤ) ^ 2 := by
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), sum_Icc_int_one_nat T]
  have hSG_sq : S_G ^ 2 = ∑ s ∈ G_set, Δ (s : ℤ) ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  by_cases hBne : B.Nonempty
  · rw [ite_eq_left hBne]
    have hrB : r ∈ B := hr hBne
    have hr_not_G : r ∉ G_set := Finset.disjoint_left.mp hBG_disj hrB
    have hsub : insert r G_set ⊆ Finset.Icc 1 T := by
      rw [← hBG_union]
      intro s hs
      rcases Finset.mem_insert.mp hs with rfl | hsG
      · exact Finset.mem_union_left _ hrB
      · exact Finset.mem_union_right _ hsG
    have hsq_sum : Δ (r : ℤ) ^ 2 + S_G ^ 2 ≤ S ^ 2 := by
      rw [hS_sq, hSG_sq, ← Finset.sum_insert (f := fun s : ℕ ↦ Δ (s : ℤ) ^ 2) hr_not_G]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ sq_nonneg _)
    have hcs : (8697 / 3287) * Δ (r : ℤ) + 2 * S_G ≤ (3 * Real.sqrt 5 / 2) * S := by
      have hquad : ((8697 / 3287) * Δ (r : ℤ) + 2 * S_G) ^ 2 ≤ ((3 * Real.sqrt 5 / 2) * S) ^ 2 := by
        have hrhs : ((3 * Real.sqrt 5 / 2) * S) ^ 2 = (45 / 4) * S ^ 2 := by
          rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
          ring
        rw [hrhs]
        nlinarith [sq_nonneg ((8697 / 3287) * S_G - 2 * Δ (r : ℤ))]
      have h1 : 0 ≤ (8697 / 3287) * Δ (r : ℤ) + 2 * S_G :=
        add_nonneg (mul_nonneg (by norm_num) (hΔ_nonneg (r : ℤ)))
          (mul_nonneg (by norm_num) hSG_nonneg)
      have h2 : 0 ≤ (3 * Real.sqrt 5 / 2) * S := by positivity
      nlinarith
    have hmul := mul_le_mul_of_nonneg_left hcs hκM
    linarith
  · rw [ite_eq_right hBne, mul_zero, zero_add]
    have hG_sub : G_set ⊆ Finset.Icc 1 T := by
      rw [← hBG_union]
      exact Finset.subset_union_right
    have hSG_le_S : S_G ≤ S := by
      rw [Real.sqrt_le_sqrt_iff (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), sum_Icc_int_one_nat T]
      exact Finset.sum_le_sum_of_subset_of_nonneg hG_sub (fun _ _ _ ↦ sq_nonneg _)
    have h2_le : (2 : ℝ) ≤ 3 * Real.sqrt 5 / 2 := by
      have := sqrt_five_bounds.1
      linarith
    calc
      2 * κ_M * S_G
          ≤ (3 * Real.sqrt 5 / 2) * κ_M * S_G :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2_le hκM) hSG_nonneg
      _ ≤ (3 * Real.sqrt 5 / 2) * κ_M * S :=
            mul_le_mul_of_nonneg_left hSG_le_S (by positivity)

/-- Delayed optimistic FTRL regret bound for `optFtrlIter` over `Metric.closedBall (0 : E) κ_M`:
`∑_{t=1}^T ⟪G_t, M_t - u⟫_ℝ ≤ 8 κ_M max_{t ∈ [T]} Δ_{t-d:t-1} + 2√5 κ_M √(∑_{t=1}^T Δ_t^2)`,
where `Δ_t = ‖G_{t-d:t} - H_t‖`. -/
theorem delayed_oftrl_regret_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {κ_M : ℝ} (hκM : 0 ≤ κ_M)
    {G H : ℤ → E} (hGH_init : ∀ s : ℤ, s ≤ 0 → G s = 0 ∧ H s = 0)
    (d T : ℕ) {u : E} (hu : u ∈ Metric.closedBall (0 : E) κ_M) :
    ∑ t ∈ Finset.Icc 1 T, ⟪G (t : ℤ), optFtrlIter κ_M G H d (t : ℤ) - u⟫_ℝ ≤
      8 * κ_M *
        rangeMax (fun t : ℤ ↦
          ∑ τ ∈ Finset.Icc (t - (d : ℤ)) (t - 1),
            ‖(∑ r ∈ Finset.Icc (τ - (d : ℤ)) τ, G r) - H τ‖) 1 (T : ℤ) +
      2 * Real.sqrt 5 * κ_M *
        Real.sqrt (∑ t ∈ Finset.Icc 1 T,
          ‖(∑ r ∈ Finset.Icc ((t : ℤ) - (d : ℤ)) (t : ℤ), G r) - H (t : ℤ)‖ ^ 2) := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simp [rangeMax_of_lt]
  · rcases eq_or_lt_of_le hκM with rfl | hκM_pos
    · rw [Metric.mem_closedBall, dist_zero_right] at hu
      have hu0 : u = 0 := norm_le_zero_iff.mp hu
      have hterm0 : ∀ t ∈ Finset.Icc 1 T,
          ⟪G (t : ℤ), optFtrlIter 0 G H d (t : ℤ) - u⟫_ℝ = 0 := by
        intro t _
        rw [optFtrlIter_def, optFtrlMinimizer_zero_radius, hu0, sub_zero, inner_zero_right]
      rw [Finset.sum_eq_zero hterm0]
      simp
    · set Δ : ℤ → ℝ := fun τ ↦ ‖(∑ r ∈ Finset.Icc (τ - (d : ℤ)) τ, G r) - H τ‖
      set lam : ℤ → ℝ := optFtrlRegParam κ_M Δ d
      set x : ℤ → E := optFtrlIter κ_M G H d
      have hΔ_nonneg : ∀ τ : ℤ, 0 ≤ Δ τ := fun _ ↦ norm_nonneg _
      have hΔ_init : ∀ τ : ℤ, τ ≤ 0 → Δ τ = 0 := by
        intro τ hτ
        have hsum : ∑ r ∈ Finset.Icc (τ - (d : ℤ)) τ, G r = 0 :=
          Finset.sum_eq_zero fun r hr ↦ (hGH_init r ((Finset.mem_Icc.mp hr).2.trans hτ)).1
        simp only [Δ, hsum, (hGH_init τ hτ).2, sub_self, norm_zero]
      have hlam_nonneg : ∀ s : ℤ, 0 ≤ lam s := optFtrlRegParam_nonneg hκM_pos.le hΔ_init d
      have hlam_mono : ∀ s : ℤ, lam s ≤ lam (s + 1) := optFtrlRegParam_mono hκM_pos.le hΔ_init d
      have hx_ball : ∀ s : ℤ, x s ∈ Metric.closedBall (0 : E) κ_M :=
        optFtrlIter_mem_closedBall hκM_pos.le G H d
      have hx_norm : ∀ s : ℤ, ‖x s‖ ≤ κ_M := by
        intro s
        simpa [Metric.mem_closedBall, dist_zero_right] using hx_ball s
      have hu_norm : ‖u‖ ≤ κ_M := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hu
      let y : ℕ → E := fun t ↦ if t < T then x ((t : ℤ) + 1) else u
      have hy_ball : ∀ t : ℕ, y t ∈ Metric.closedBall (0 : E) κ_M := by
        intro t
        simp only [y]
        split_ifs
        · exact hx_ball _
        · exact hu
      have hy_norm : ∀ t : ℕ, ‖y t‖ ≤ κ_M := by
        intro t
        simpa [Metric.mem_closedBall, dist_zero_right] using hy_ball t
      have hone_step : ∀ t ∈ Finset.Icc 1 T,
          ⟪∑ i ∈ Finset.Icc 1 (t : ℤ), G i, x (t : ℤ) - y t⟫_ℝ ≤
            ((lam (t : ℤ) / 2) * ‖y t‖ ^ 2 - (lam (t : ℤ) / 2) * ‖x (t : ℤ)‖ ^ 2) +
              stepTerm κ_M (lam (t : ℤ)) (Δ (t : ℤ)) := by
        intro t ht
        have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
        set v : E := (∑ i ∈ Finset.Icc 1 ((t : ℤ) - 1 - (d : ℤ)), G i) + H (t : ℤ)
        set err : E := (∑ τ ∈ Finset.Icc ((t : ℤ) - (d : ℤ)) (t : ℤ), G τ) - H (t : ℤ)
        have hsc := optFtrlMinimizer_strong_convex_le hκM_pos.le (hlam_nonneg (t : ℤ)) v (hy_ball t)
        have hv_add : v + err = ∑ i ∈ Finset.Icc 1 (t : ℤ), G i := by
          have hsplit := sum_Icc_split_delayed G (fun s hs ↦ (hGH_init s hs).1) d ht1
          calc
            v + err =
                ((∑ i ∈ Finset.Icc 1 ((t : ℤ) - 1 - (d : ℤ)), G i) +
                  (∑ τ ∈ Finset.Icc ((t : ℤ) - (d : ℤ)) (t : ℤ), G τ)) + H (t : ℤ) - H (t : ℤ) := by
              simp only [v, err]
              abel
            _ = ∑ i ∈ Finset.Icc 1 (t : ℤ), G i := by
              rw [hsplit, add_sub_cancel_right]
        have hinner_split :
            ⟪∑ i ∈ Finset.Icc 1 (t : ℤ), G i, x (t : ℤ) - y t⟫_ℝ =
              ⟪v, x (t : ℤ) - y t⟫_ℝ + ⟪err, x (t : ℤ) - y t⟫_ℝ := by
          rw [← hv_add, inner_add_left]
        have herr_le :
            ⟪err, x (t : ℤ) - y t⟫_ℝ - (lam (t : ℤ) / 2) * ‖y t - x (t : ℤ)‖ ^ 2 ≤
              stepTerm κ_M (lam (t : ℤ)) (Δ (t : ℤ)) :=
          inner_sub_quad_le_stepTerm (hlam_nonneg (t : ℤ))
            (hx_norm (t : ℤ)) (hy_norm t)
        have hsc' :
            ⟪v, x (t : ℤ)⟫_ℝ + (lam (t : ℤ) / 2) * ‖x (t : ℤ)‖ ^ 2 +
                (lam (t : ℤ) / 2) * ‖y t - x (t : ℤ)‖ ^ 2 ≤
              ⟪v, y t⟫_ℝ + (lam (t : ℤ) / 2) * ‖y t‖ ^ 2 := hsc
        have hv_inner :
            ⟪v, x (t : ℤ) - y t⟫_ℝ ≤
              (lam (t : ℤ) / 2) * ‖y t‖ ^ 2 - (lam (t : ℤ) / 2) * ‖x (t : ℤ)‖ ^ 2 -
                (lam (t : ℤ) / 2) * ‖y t - x (t : ℤ)‖ ^ 2 := by
          rw [inner_sub_right]
          linarith
        linarith
      have hsum_all :
          ∑ t ∈ Finset.Icc 1 T, ⟪G (t : ℤ), x (t : ℤ) - u⟫_ℝ ≤
            (lam (T : ℤ) / 2) * κ_M ^ 2 +
              ∑ t ∈ Finset.Icc 1 T, stepTerm κ_M (lam (t : ℤ)) (Δ (t : ℤ)) := by
        rw [← abel_sum_inner G x u hT]
        have h1 := Finset.sum_le_sum hone_step
        rw [Finset.sum_add_distrib] at h1
        have h2 := telescope_reg_quad lam hlam_nonneg hlam_mono x u hT
        have h3 : (lam (T : ℤ) / 2) * ‖u‖ ^ 2 ≤ (lam (T : ℤ) / 2) * κ_M ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg u) hu_norm 2)
            (div_nonneg (hlam_nonneg (T : ℤ)) (by norm_num))
        linarith
      let B : Finset ℕ := (Finset.Icc 1 T).filter (fun s : ℕ ↦
        0 < Δ (s : ℤ) ∧
          κ_M * lam (s : ℤ) < (1 / 2) * Real.sqrt (∑ i ∈ Finset.Icc (1 : ℤ) (s : ℤ), Δ i ^ 2))
      let G_set : Finset ℕ := (Finset.Icc 1 T) \ B
      have hBG_disj : Disjoint B G_set := Finset.sdiff_disjoint.symm
      have hBG_union : B ∪ G_set = Finset.Icc 1 T :=
        Finset.union_sdiff_of_subset (Finset.filter_subset _ _)
      have hstep_split :
          ∑ t ∈ Finset.Icc 1 T, stepTerm κ_M (lam (t : ℤ)) (Δ (t : ℤ)) =
            (∑ s ∈ B, stepTerm κ_M (lam (s : ℤ)) (Δ (s : ℤ))) +
              (∑ s ∈ G_set, stepTerm κ_M (lam (s : ℤ)) (Δ (s : ℤ))) := by
        rw [← hBG_union, Finset.sum_union hBG_disj]
      have hB_cond : ∀ s ∈ B, 0 < Δ (s : ℤ) ∧
          κ_M * lam (s : ℤ) < (1 / 2) * Real.sqrt (∑ i ∈ Finset.Icc (1 : ℤ) (s : ℤ), Δ i ^ 2) :=
        fun s hs ↦ (Finset.mem_filter.mp hs).2
      have hG_cond : ∀ s ∈ G_set, 0 < Δ (s : ℤ) →
          (1 / 2) * Real.sqrt (∑ i ∈ Finset.Icc (1 : ℤ) (s : ℤ), Δ i ^ 2) ≤ κ_M * lam (s : ℤ) := by
        intro s hs hΔ_pos
        rw [Finset.mem_sdiff, Finset.mem_filter] at hs
        by_contra hlt
        push Not at hlt
        exact hs.2 ⟨hs.1, hΔ_pos, hlt⟩
      obtain ⟨r, hr_mem, hB_le⟩ :=
        sum_bad_steps_le hκM_pos hΔ_nonneg hΔ_init d T B (Finset.filter_subset _ _) hB_cond
      have hG_le := sum_good_steps_le hκM_pos hΔ_nonneg hlam_nonneg T G_set
        Finset.sdiff_subset hG_cond
      have hcomb := combine_bad_and_good_le hκM_pos.le hΔ_nonneg T B G_set hBG_disj
        hBG_union r hr_mem
      have hterm := terminal_reg_bound hκM_pos hΔ_nonneg hΔ_init d T
      have hsqrt_eq :
          Real.sqrt (∑ i ∈ Finset.Icc (1 : ℤ) (T : ℤ), Δ i ^ 2) =
            Real.sqrt (∑ t ∈ Finset.Icc 1 T, Δ (t : ℤ) ^ 2) := by
        rw [sum_Icc_int_one_nat T]
      set M := rangeMax (fun t : ℤ ↦ ∑ τ ∈ Finset.Icc (t - (d : ℤ)) (t - 1), Δ τ) 1 (T : ℤ)
      set S := Real.sqrt (∑ t ∈ Finset.Icc 1 T, Δ (t : ℤ) ^ 2)
      have hterm' : (lam (T : ℤ) / 2) * κ_M ^ 2 ≤ 2 * κ_M * M + (Real.sqrt 5 / 2) * κ_M * S := by
        simpa only [M, S, hsqrt_eq] using hterm
      have hcomb' :
          (8697 / 3287) * κ_M * (if B.Nonempty then Δ (r : ℤ) else 0) +
              2 * κ_M * Real.sqrt (∑ s ∈ G_set, Δ (s : ℤ) ^ 2) ≤
            (3 * Real.sqrt 5 / 2) * κ_M * S := by
        simpa only [S, hsqrt_eq] using hcomb
      have hfinal :
          (lam (T : ℤ) / 2) * κ_M ^ 2 +
            ∑ t ∈ Finset.Icc 1 T, stepTerm κ_M (lam (t : ℤ)) (Δ (t : ℤ)) ≤
          8 * κ_M * M + 2 * Real.sqrt 5 * κ_M * S := by
        linarith
      exact hsum_all.trans hfinal

private lemma sum_sq_le_card_mul_sum_sq (s : Finset ℕ) (f : ℕ → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, f i ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
      push_cast
      have hcs :
          2 * f a * ∑ i ∈ s, f i ≤
            (s.card : ℝ) * f a ^ 2 + ∑ i ∈ s, f i ^ 2 := by
        have hnonneg : 0 ≤ ∑ i ∈ s, (f a - f i) ^ 2 :=
          Finset.sum_nonneg fun i _ ↦ sq_nonneg _
        have hid :
            ∑ i ∈ s, (f a - f i) ^ 2 =
              (s.card : ℝ) * f a ^ 2 - 2 * f a * ∑ i ∈ s, f i + ∑ i ∈ s, f i ^ 2 := by
          simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
            nsmul_eq_mul, ← Finset.mul_sum]
        linarith
      nlinarith

/-- `\ell^2`-error corollary of `delayed_oftrl_regret_bound`: bounding the `d`-step window maximum
by `√d * √(∑_{t=1}^T Δ_t^2)` yields a pure cumulative-squared-error regret bound. -/
theorem delayed_oftrl_regret_bound_l2 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {κ_M : ℝ} (hκM : 0 ≤ κ_M)
    {G H : ℤ → E} (hGH_init : ∀ s : ℤ, s ≤ 0 → G s = 0 ∧ H s = 0)
    (d T : ℕ) {u : E} (hu : u ∈ Metric.closedBall (0 : E) κ_M) :
    ∑ t ∈ Finset.Icc 1 T, ⟪G (t : ℤ), optFtrlIter κ_M G H d (t : ℤ) - u⟫_ℝ ≤
      (8 * Real.sqrt (d : ℝ) + 2 * Real.sqrt 5) * κ_M *
        Real.sqrt (∑ t ∈ Finset.Icc 1 T,
          ‖(∑ r ∈ Finset.Icc ((t : ℤ) - (d : ℤ)) (t : ℤ), G r) - H (t : ℤ)‖ ^ 2) := by
  set Δ : ℤ → ℝ := fun τ ↦ ‖(∑ r ∈ Finset.Icc (τ - (d : ℤ)) τ, G r) - H τ‖
  set S : ℝ := Real.sqrt (∑ t ∈ Finset.Icc 1 T, Δ (t : ℤ) ^ 2)
  have hΔ_nonneg : ∀ τ : ℤ, 0 ≤ Δ τ := fun _ ↦ norm_nonneg _
  have hΔ_init : ∀ τ : ℤ, τ ≤ 0 → Δ τ = 0 := by
    intro τ hτ
    have hsum : ∑ r ∈ Finset.Icc (τ - (d : ℤ)) τ, G r = 0 :=
      Finset.sum_eq_zero fun r hr ↦ (hGH_init r ((Finset.mem_Icc.mp hr).2.trans hτ)).1
    simp only [Δ, hsum, (hGH_init τ hτ).2, sub_self, norm_zero]
  have hM_le :
      rangeMax (fun t : ℤ ↦ ∑ τ ∈ Finset.Icc (t - (d : ℤ)) (t - 1), Δ τ) 1 (T : ℤ) ≤
        Real.sqrt (d : ℝ) * S := by
    rcases Nat.eq_zero_or_pos T with rfl | hT
    · rw [rangeMax_of_lt _ (by norm_num)]
      positivity
    · refine rangeMax_le _ (by exact_mod_cast hT) fun t ht ↦ ?_
      rw [Finset.mem_Icc] at ht
      let S_sub : Finset ℕ :=
        (Finset.Icc 1 T).filter (fun s : ℕ ↦ t - (d : ℤ) ≤ (s : ℤ) ∧ (s : ℤ) ≤ t - 1)
      have hsum_eq :
          ∑ τ ∈ Finset.Icc (t - (d : ℤ)) (t - 1), Δ τ = ∑ s ∈ S_sub, Δ (s : ℤ) := by
        have hpos_part :
            ∑ τ ∈ Finset.Icc (t - (d : ℤ)) (t - 1), Δ τ =
              ∑ τ ∈ (Finset.Icc (t - (d : ℤ)) (t - 1)).filter (fun τ : ℤ ↦ 1 ≤ τ), Δ τ := by
          rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc (t - (d : ℤ)) (t - 1))
            (fun τ : ℤ ↦ 1 ≤ τ) Δ]
          have hzero :
              ∑ τ ∈ (Finset.Icc (t - (d : ℤ)) (t - 1)).filter (fun τ : ℤ ↦ ¬ (1 ≤ τ)), Δ τ = 0 := by
            refine Finset.sum_eq_zero fun τ hτ ↦ ?_
            rw [Finset.mem_filter] at hτ
            exact hΔ_init τ (by omega)
          rw [hzero, add_zero]
        rw [hpos_part]
        refine Finset.sum_bij (fun τ hτ ↦ τ.toNat) ?_ ?_ ?_ ?_
        · intro τ hτ
          rw [Finset.mem_filter, Finset.mem_Icc] at hτ
          simp only [S_sub, Finset.mem_filter, Finset.mem_Icc]
          omega
        · intro τ₁ hτ₁ τ₂ hτ₂ h
          rw [Finset.mem_filter] at hτ₁ hτ₂
          omega
        · intro s hs
          simp only [S_sub, Finset.mem_filter, Finset.mem_Icc] at hs
          refine ⟨(s : ℤ), Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hs.2.1, hs.2.2⟩, by omega⟩,
            by omega⟩
        · intro τ hτ
          rw [Finset.mem_filter] at hτ
          congr 1
          omega
      have hcard_le : S_sub.card ≤ d := by
        have hsub : S_sub ⊆ Finset.Icc (t - (d : ℤ)).toNat (t - 1).toNat := by
          intro s hs
          simp only [S_sub, Finset.mem_filter, Finset.mem_Icc] at hs ⊢
          omega
        refine (Finset.card_le_card hsub).trans ?_
        rw [Nat.card_Icc]
        omega
      have hsq :
          (∑ s ∈ S_sub, Δ (s : ℤ)) ^ 2 ≤ (d : ℝ) * ∑ s ∈ Finset.Icc 1 T, Δ (s : ℤ) ^ 2 := by
        have h1 := sum_sq_le_card_mul_sum_sq S_sub (fun s ↦ Δ (s : ℤ))
        have h2 : ∑ s ∈ S_sub, Δ (s : ℤ) ^ 2 ≤ ∑ s ∈ Finset.Icc 1 T, Δ (s : ℤ) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ ↦ sq_nonneg _)
        have hcard_real : (S_sub.card : ℝ) ≤ (d : ℝ) := by exact_mod_cast hcard_le
        calc
          (∑ s ∈ S_sub, Δ (s : ℤ)) ^ 2
              ≤ (S_sub.card : ℝ) * ∑ s ∈ S_sub, Δ (s : ℤ) ^ 2 := h1
          _ ≤ (d : ℝ) * ∑ s ∈ Finset.Icc 1 T, Δ (s : ℤ) ^ 2 :=
                mul_le_mul hcard_real h2 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
                  (Nat.cast_nonneg d)
      have hsum_nonneg : 0 ≤ ∑ s ∈ S_sub, Δ (s : ℤ) :=
        Finset.sum_nonneg fun s _ ↦ hΔ_nonneg (s : ℤ)
      rw [hsum_eq]
      calc
        ∑ s ∈ S_sub, Δ (s : ℤ)
            = Real.sqrt ((∑ s ∈ S_sub, Δ (s : ℤ)) ^ 2) := (Real.sqrt_sq hsum_nonneg).symm
        _ ≤ Real.sqrt ((d : ℝ) * ∑ s ∈ Finset.Icc 1 T, Δ (s : ℤ) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = Real.sqrt (d : ℝ) * S := Real.sqrt_mul (Nat.cast_nonneg d) _
  have hbase := delayed_oftrl_regret_bound hκM hGH_init d T hu
  have hS_nonneg : 0 ≤ S := Real.sqrt_nonneg _
  calc
    ∑ t ∈ Finset.Icc 1 T, ⟪G (t : ℤ), optFtrlIter κ_M G H d (t : ℤ) - u⟫_ℝ
        ≤ 8 * κ_M *
            rangeMax (fun t : ℤ ↦ ∑ τ ∈ Finset.Icc (t - (d : ℤ)) (t - 1), Δ τ) 1 (T : ℤ) +
          2 * Real.sqrt 5 * κ_M * S := hbase
    _ ≤ 8 * κ_M * (Real.sqrt (d : ℝ) * S) + 2 * Real.sqrt 5 * κ_M * S := by
          gcongr
    _ = (8 * Real.sqrt (d : ℝ) + 2 * Real.sqrt 5) * κ_M * S := by ring

end DelayedRegret

end Papers.arxiv_2404_03309
