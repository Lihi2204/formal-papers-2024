module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hedy Attouch, Jalal Fadili, and Vyacheslav
   Kungurtsev, "The stochastic Ravine accelerated gradient method with general extrapolation
   coefficients", arXiv:2403.04860 (v2), https://arxiv.org/abs/2403.04860. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2403_04860.ExtrapolationDefs
public import Papers.arxiv_2403_04860.WeakOpial

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Convergence of the Stochastic Nesterov Accelerated Gradient Method (`arxiv-2403.04860`)

Stochastic Lyapunov functionals, thresholded (`K₀ ≥ 1`) convergence engine for `snagGenIter`, and
convergence of `(SNAG)_{\alpha_k}` (`snagIter`) under standard Lean axioms from Section 4.1 of
Hedy Attouch, Jalal Fadili, and Vyacheslav Kungurtsev, *"The stochastic Ravine accelerated
gradient method with general extrapolation coefficients"* (`arXiv:2403.04860v2`).

## Source correspondence

From `main.tex` (`arXiv:2403.04860v2`):
- Anchor `z_k` and energies `V_k`, `W_k` (`\label{eq:zkrec}`, lines 896–898, 923, 1000):
  `snagAnchor`, `snagAnchor_succ_sub`, `snagLyapunovV`, `snagLyapunovW`.
- Theorem 4.1 (`\label{thm:SNAG}`, claims `(i)`–`(iii)`, lines 833–1117):
  `SatisfiesK2Plus.ae_summable_mul_norm_of_from`, `snagGenIter_claim1_from`,
  `snagGenIter_claim2_from`, `snagGenIter_ae_bdd`, `snagGenIter_claim3_from`,
  `snag_suboptimality_isBigO_and_expectation_le`, `snag_expectation_le_tsum`,
  `snag_summable_and_isLittleO`, `snag_ae_tendsto_toWeakSpace`.

-/

public section
noncomputable section

open Asymptotics Filter Finset MeasureTheory Set Topology
open scoped ENNReal NNReal ProbabilityTheory InnerProductSpace

namespace Papers.arxiv_2403_04860

section DeterministicLyapunov

/-- Extrapolated anchor sequence `z_k = x_{k-1} + t_k • (x_k - x_{k-1})`. -/
def snagAnchor {H : Type*} [AddCommGroup H] [Module ℝ H] (α : ℕ → ℝ) (x : ℕ → H) (k : ℕ) : H :=
  x (k - 1) + extrapWeight α k • (x k - x (k - 1))

theorem snagAnchor_def {H : Type*} [AddCommGroup H] [Module ℝ H] (α : ℕ → ℝ) (x : ℕ → H) :
    snagAnchor α x = fun k ↦ x (k - 1) + extrapWeight α k • (x k - x (k - 1)) := by rfl

@[simp, grind =]
theorem snagAnchor_apply {H : Type*} [AddCommGroup H] [Module ℝ H] (α : ℕ → ℝ) (x : ℕ → H)
    (k : ℕ) : snagAnchor α x k = x (k - 1) + extrapWeight α k • (x k - x (k - 1)) := by rfl

/-- Stochastic Nesterov Lyapunov functional `V_k`. -/
def snagLyapunovV {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : H → ℝ) (s α : ℕ → ℝ) (x : ℕ → H) (k : ℕ) : ℝ :=
  s k * extrapWeight α k ^ 2 * (f (x k) - ⨅ z, f z) +
    (1 / 2 : ℝ) * Metric.infDist (snagAnchor α x k) {u : H | IsMinOn f Set.univ u} ^ 2

theorem snagLyapunovV_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : H → ℝ) (s α : ℕ → ℝ) (x : ℕ → H) :
    snagLyapunovV f s α x = fun k ↦ s k * extrapWeight α k ^ 2 * (f (x k) - ⨅ z, f z) +
      (1 / 2 : ℝ) * Metric.infDist (snagAnchor α x k) {u : H | IsMinOn f Set.univ u} ^ 2 := by rfl

@[simp, grind =]
theorem snagLyapunovV_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : H → ℝ) (s α : ℕ → ℝ) (x : ℕ → H) (k : ℕ) :
    snagLyapunovV f s α x k = s k * extrapWeight α k ^ 2 * (f (x k) - ⨅ z, f z) +
      (1 / 2 : ℝ) * Metric.infDist (snagAnchor α x k) {u : H | IsMinOn f Set.univ u} ^ 2 := by rfl

/-- Auxiliary step-difference Lyapunov functional `W_k`. -/
def snagLyapunovW {H : Type*} [SeminormedAddCommGroup H] (f : H → ℝ) (s : ℕ → ℝ) (x : ℕ → H)
    (k : ℕ) : ℝ := s k * (f (x k) - ⨅ z, f z) + (1 / 2 : ℝ) * ‖x k - x (k - 1)‖ ^ 2

theorem snagLyapunovW_def {H : Type*} [SeminormedAddCommGroup H] (f : H → ℝ) (s : ℕ → ℝ)
    (x : ℕ → H) : snagLyapunovW f s x =
      fun k ↦ s k * (f (x k) - ⨅ z, f z) + (1 / 2 : ℝ) * ‖x k - x (k - 1)‖ ^ 2 := by rfl

@[simp, grind =]
theorem snagLyapunovW_apply {H : Type*} [SeminormedAddCommGroup H] (f : H → ℝ) (s : ℕ → ℝ)
    (x : ℕ → H) (k : ℕ) : snagLyapunovW f s x k =
      s k * (f (x k) - ⨅ z, f z) + (1 / 2 : ℝ) * ‖x k - x (k - 1)‖ ^ 2 := by rfl

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma snagAnchor_eq_add_extrap {α : ℕ → ℝ} (x : ℕ → H) {k : ℕ} (hk : 1 ≤ k)
    (hsum : Summable fun m : ℕ ↦ ∏ j ∈ Finset.Icc (k + 1) (k + 1 + m), α j) :
    (extrapWeight α (k + 1) - 1) • (snagExtrap α x k - x k) + snagExtrap α x k =
      snagAnchor α x k := by
  rw [snagExtrap_of_one_le α x hk, snagAnchor_apply, extrapWeight_eq_one_add_mul hk hsum,
    add_sub_cancel_left]
  set d := x k - x (k - 1); rw [(sub_add_cancel (x k) (x (k - 1))).symm, smul_smul,
    show (1 : ℝ) + α k * extrapWeight α (k + 1) =
      1 + ((extrapWeight α (k + 1) - 1) * α k + α k) by ring, add_smul, add_smul, one_smul]
  dsimp only [d]; abel

/-- Anchor difference recurrence `z_{k+1} - z_k = -(s_k t_{k+1}) • (∇f(y_k) + e_k)` for `k ≥ 1`. -/
theorem snagAnchor_succ_sub {f : H → ℝ} {s α : ℕ → ℝ} {e x : ℕ → H} {k : ℕ} (hk : 1 ≤ k)
    (hsum : Summable fun m : ℕ ↦ ∏ j ∈ Finset.Icc (k + 1) (k + 1 + m), α j)
    (hstep : x (k + 1) = snagExtrap α x k - s k • (gradient f (snagExtrap α x k) + e k)) :
    snagAnchor α x (k + 1) - snagAnchor α x k =
      -(s k * extrapWeight α (k + 1)) • (gradient f (snagExtrap α x k) + e k) := by
  rw [snagAnchor_apply α x (k + 1), Nat.add_sub_cancel, hstep, ← snagAnchor_eq_add_extrap x hk hsum,
    sub_right_comm (snagExtrap α x k) _ (x k), smul_sub, sub_smul, one_smul, smul_smul,
    mul_comm (extrapWeight α (k + 1)) (s k), neg_smul]; abel

private lemma tilted_step_sub_le {f : H → ℝ} {L : ℝ≥0} (hf : IsConvexLSmoothMin f L)
    {s : ℝ} {y e x1 : H} (hs : s ∈ Set.Ioc 0 (1 / (L : ℝ)))
    (hx1 : x1 = y - s • (gradient f y + e)) (u : H) :
    (f x1 - f u) + ⟪e, x1 - u⟫_ℝ ≤
      ⟪gradient f y + e, y - u⟫_ℝ - (s / 2) * ‖gradient f y + e‖ ^ 2 := by
  have hgk := gradient_tiltedObj hf.differentiable e y
  have hd := hf.extended_descent_tiltedObj_le hs e u y
  rw [hgk, ← hx1] at hd; rw [← tiltedObj_sub_tiltedObj]
  linarith [mul_nonneg (half_pos hs.1).le
    (sq_nonneg ‖gradient (tiltedObj f e) u - (gradient f y + e)‖)]

private lemma snag_anchor_energy_step_le {f : H → ℝ} {L : ℝ≥0} (hf : IsConvexLSmoothMin f L)
    {s α : ℕ → ℝ} {e x : ℕ → H} {k : ℕ} (hk : 1 ≤ k) (hs_k : s k ∈ Set.Ioc 0 (1 / (L : ℝ)))
    (hs_le : s (k + 1) ≤ s k)
    (hsum : Summable fun m : ℕ ↦ ∏ j ∈ Finset.Icc (k + 1) (k + 1 + m), α j)
    (htk1 : 1 ≤ extrapWeight α (k + 1))
    (hstep : x (k + 1) = snagExtrap α x k - s k • (gradient f (snagExtrap α x k) + e k))
    {x_star : H} (hx_star : IsMinOn f Set.univ x_star) :
    s (k + 1) * extrapWeight α (k + 1) ^ 2 * (f (x (k + 1)) - ⨅ z, f z) +
        (1 / 2 : ℝ) * ‖snagAnchor α x (k + 1) - x_star‖ ^ 2 ≤
      s k * extrapWeight α k ^ 2 * (f (x k) - ⨅ z, f z) +
        (1 / 2 : ℝ) * ‖snagAnchor α x k - x_star‖ ^ 2 +
        s k * (extrapWeight α (k + 1) ^ 2 - extrapWeight α (k + 1) - extrapWeight α k ^ 2) *
          (f (x k) - ⨅ z, f z) -
        s k * extrapWeight α (k + 1) * ⟪e k, snagAnchor α x (k + 1) - x_star⟫_ℝ := by
  set yk := snagExtrap α x k; set zk := snagAnchor α x k; set zk1 := snagAnchor α x (k + 1)
  set tk1 := extrapWeight α (k + 1); set gk := gradient f yk + e k
  have htk1_nn : 0 ≤ tk1 := zero_le_one.trans htk1
  have hd1 := tilted_step_sub_le hf hs_k hstep (x k)
  have hd2 := tilted_step_sub_le hf hs_k hstep x_star
  have hfx_sub : f (x (k + 1)) - f (x k) = (f (x (k + 1)) - f x_star) - (f (x k) - f x_star) := by
    ring
  have hex_sub : ⟪e k, x (k + 1) - x k⟫_ℝ = ⟪e k, x (k + 1) - x_star⟫_ℝ - ⟪e k, x k - x_star⟫_ℝ :=
    by rw [← inner_sub_right, sub_sub_sub_cancel_right]
  rw [hfx_sub, hex_sub] at hd1
  have hin : (tk1 - 1) * ⟪gk, yk - x k⟫_ℝ + ⟪gk, yk - x_star⟫_ℝ = ⟪gk, zk - x_star⟫_ℝ := by
    rw [← real_inner_smul_right, ← inner_add_right, ← add_sub_assoc,
      snagAnchor_eq_add_extrap x hk hsum]
  have hmul := mul_le_mul_of_nonneg_left (show tk1 * ((f (x (k + 1)) - f x_star) +
      ⟪e k, x (k + 1) - x_star⟫_ℝ) ≤ (tk1 - 1) * ((f (x k) - f x_star) + ⟪e k, x k - x_star⟫_ℝ) +
      ⟪gk, zk - x_star⟫_ℝ - (s k / 2) * tk1 * ‖gk‖ ^ 2 by
    linarith [mul_le_mul_of_nonneg_left hd1 (sub_nonneg.mpr htk1)]) (mul_nonneg hs_k.1.le htk1_nn)
  have hzk_norm : (1 / 2 : ℝ) * ‖zk1 - x_star‖ ^ 2 = (1 / 2 : ℝ) * ‖zk - x_star‖ ^ 2 -
      s k * tk1 * ⟪gk, zk - x_star⟫_ℝ + (1 / 2 : ℝ) * (s k * tk1) ^ 2 * ‖gk‖ ^ 2 := by
    rw [show zk1 - x_star = (zk - x_star) - (s k * tk1) • gk by
      rw [← sub_add_sub_cancel zk1 zk x_star, snagAnchor_succ_sub hk hsum hstep, neg_smul]; abel,
      norm_sub_sq_real, real_inner_smul_right, real_inner_comm (zk - x_star) gk, norm_smul,
      Real.norm_of_nonneg (mul_nonneg hs_k.1.le htk1_nn), mul_pow]; ring
  have hin_e : ⟪e k, zk1 - x_star⟫_ℝ =
      ⟪e k, x k - x_star⟫_ℝ + tk1 * (⟪e k, x (k + 1) - x_star⟫_ℝ - ⟪e k, x k - x_star⟫_ℝ) := by
    rw [show zk1 - x_star = (x k - x_star) + tk1 • ((x (k + 1) - x_star) - (x k - x_star)) by
      dsimp only [zk1]; rw [snagAnchor_apply, Nat.add_sub_cancel, sub_sub_sub_cancel_right]; abel,
      inner_add_right, real_inner_smul_right,
      inner_sub_right (e k) (x (k + 1) - x_star) (x k - x_star)]
  rw [← hf.iInf_eq_of_mem_argmin hx_star] at hmul
  have hstep_le : s (k + 1) * tk1 ^ 2 * (f (x (k + 1)) - ⨅ z, f z) ≤
      s k * tk1 ^ 2 * (f (x (k + 1)) - ⨅ z, f z) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs_le (sq_nonneg tk1))
      (hf.sub_iInf_nonneg (x (k + 1)))
  linear_combination hstep_le + hmul + hzk_norm + s k * tk1 * hin_e

private lemma snagLyapunovW_succ_le {f : H → ℝ} {L : ℝ≥0} (hf : IsConvexLSmoothMin f L)
    {s α : ℕ → ℝ} {e x : ℕ → H} {k : ℕ} (hk : 1 ≤ k) (hs_k : s k ∈ Set.Ioc 0 (1 / (L : ℝ)))
    (hs_le : s (k + 1) ≤ s k)
    (hstep : x (k + 1) = snagExtrap α x k - s k • (gradient f (snagExtrap α x k) + e k)) :
    snagLyapunovW f s x (k + 1) ≤ snagLyapunovW f s x k -
      ((1 - α k ^ 2) / 2) * ‖x k - x (k - 1)‖ ^ 2 - s k * ⟪e k, x (k + 1) - x k⟫_ℝ := by
  set yk := snagExtrap α x k; set gk := gradient f yk + e k
  have hy_sub : yk - x k = α k • (x k - x (k - 1)) := by
    dsimp only [yk]; rw [snagExtrap_of_one_le α x hk, add_sub_cancel_left]
  have hmul := mul_le_mul_of_nonneg_left (tilted_step_sub_le hf hs_k hstep (x k)) hs_k.1.le
  have hstep_norm : (1 / 2 : ℝ) * ‖x (k + 1) - x k‖ ^ 2 = (α k ^ 2 / 2) * ‖x k - x (k - 1)‖ ^ 2 -
      s k * ⟪gk, yk - x k⟫_ℝ + (s k ^ 2 / 2) * ‖gk‖ ^ 2 := by
    rw [show x (k + 1) - x k = (yk - x k) - s k • gk by rw [hstep, sub_right_comm],
      norm_sub_sq_real, hy_sub, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ← hy_sub,
      real_inner_smul_right, real_inner_comm (yk - x k) gk, norm_smul,
      Real.norm_of_nonneg hs_k.1.le, mul_pow]; ring
  rw [snagLyapunovW_apply, snagLyapunovW_apply, Nat.add_sub_cancel]
  linarith [mul_le_mul_of_nonneg_right hs_le (hf.sub_iInf_nonneg (x (k + 1)))]

private lemma snag_half_norm_sub_three_point_le {f : H → ℝ} {L : ℝ≥0} (hf : IsConvexLSmoothMin f L)
    {s α : ℕ → ℝ} {e x : ℕ → H} {k : ℕ} (hk : 1 ≤ k) (hs_k : s k ∈ Set.Ioc 0 (1 / (L : ℝ)))
    (hα_k : α k ∈ Set.Icc 0 1)
    (hstep : x (k + 1) = snagExtrap α x k - s k • (gradient f (snagExtrap α x k) + e k))
    {x_star : H} (hx_star : IsMinOn f Set.univ x_star) :
    (1 / 2 : ℝ) * ‖x (k + 1) - x_star‖ ^ 2 - (1 / 2 : ℝ) * ‖x k - x_star‖ ^ 2 -
        α k * ((1 / 2 : ℝ) * ‖x k - x_star‖ ^ 2 - (1 / 2 : ℝ) * ‖x (k - 1) - x_star‖ ^ 2) ≤
      ‖x k - x (k - 1)‖ ^ 2 + s k * ‖e k‖ * ‖x (k + 1) - x_star‖ := by
  set yk := snagExtrap α x k; set gk := gradient f yk + e k
  set u := x k - x_star; set v := x (k - 1) - x_star
  have huv : u - v = x k - x (k - 1) := sub_sub_sub_cancel_right (x k) (x (k - 1)) x_star
  have hy_star : yk - x_star = (1 + α k) • u - α k • v := by
    dsimp only [yk]; rw [snagExtrap_of_one_le α x hk, ← huv, add_sub_right_comm, smul_sub,
      add_smul, one_smul]; dsimp only [u]; abel
  have hy_norm : ‖yk - x_star‖ ^ 2 =
      (1 + α k) * ‖u‖ ^ 2 - α k * ‖v‖ ^ 2 + α k * (1 + α k) * ‖x k - x (k - 1)‖ ^ 2 := by
    have huv_in : 2 * ⟪u, v⟫_ℝ = ‖u‖ ^ 2 + ‖v‖ ^ 2 - ‖u - v‖ ^ 2 := by
      linarith [norm_sub_sq_real u v]
    rw [← huv, hy_star, norm_sub_sq_real, norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs,
      Real.norm_eq_abs, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right]
    linear_combination -(1 + α k) * α k * huv_in
  have hx1_norm : (1 / 2 : ℝ) * ‖x (k + 1) - x_star‖ ^ 2 - (1 / 2 : ℝ) * ‖yk - x_star‖ ^ 2 =
      -s k * ⟪gk, yk - x_star⟫_ℝ + (s k ^ 2 / 2) * ‖gk‖ ^ 2 := by
    rw [show x (k + 1) - x_star = (yk - x_star) - s k • gk by rw [hstep, sub_right_comm],
      norm_sub_sq_real, real_inner_smul_right, real_inner_comm (yk - x_star) gk, norm_smul,
      Real.norm_of_nonneg hs_k.1.le, mul_pow]; ring
  have hmul := mul_le_mul_of_nonneg_left (tilted_step_sub_le hf hs_k hstep x_star) hs_k.1.le
  have herr_le : -s k * ⟪e k, x (k + 1) - x_star⟫_ℝ ≤ s k * ‖e k‖ * ‖x (k + 1) - x_star‖ := by
    linarith [mul_le_mul_of_nonneg_left
      ((neg_le_abs _).trans (abs_real_inner_le_norm (e k) (x (k + 1) - x_star))) hs_k.1.le]
  have hquad_le : (α k * (1 + α k) / 2) * ‖x k - x (k - 1)‖ ^ 2 ≤ ‖x k - x (k - 1)‖ ^ 2 := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (show α k * (1 + α k) / 2 ≤ 1 by nlinarith [hα_k.1, hα_k.2]) (sq_nonneg _)
  linarith [mul_nonneg hs_k.1.le (sub_nonneg.mpr (hx_star (Set.mem_univ (x (k + 1)))))]

end DeterministicLyapunov

section FilteredHelpers

variable {Ω H : Type*} {mΩ : MeasurableSpace Ω}

private lemma extrapWeight_from_bounds {K₀ : ℕ} {α : ℕ → ℝ} (hα_nn : ∀ k ≥ K₀, 0 ≤ α k)
    (hk1 : SatisfiesK1From K₀ α) {k : ℕ} (hk : K₀ ≤ k) :
    1 ≤ extrapWeight α k ∧ 1 ≤ extrapWeight α (k + 1) ∧
      extrapWeight α (k + 1) ≤ 2 * extrapWeight α k := by
  have htk := one_le_extrapWeight_of_nonneg (α := α) (k := k) fun j hj ↦ hα_nn j (hk.trans hj)
  have htk1 := one_le_extrapWeight_of_nonneg (α := α) (k := k + 1) fun j hj ↦ hα_nn j (by omega)
  exact ⟨htk, htk1, extrapWeight_succ_le_two_mul htk (satisfiesK1From_iff.mp hk1 k hk)⟩

private def shiftFiltration (ℱ : Filtration ℕ mΩ) (K₀ : ℕ) : Filtration ℕ mΩ :=
  ⟨fun n ↦ ℱ (n + K₀), fun _ _ h ↦ ℱ.mono (Nat.add_le_add_right h K₀), fun n ↦ ℱ.le (n + K₀)⟩

private lemma robbins_siegmund_from {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ : Filtration ℕ mΩ}
    {K₀ : ℕ} {r a z : ℕ → Ω → ℝ} (hr_sm : ∀ k ≥ K₀, StronglyMeasurable[ℱ k] (r k))
    (hr_nn : ∀ k ≥ K₀, 0 ≤ᵐ[μ] r k) (hr_int : ∀ k ≥ K₀, Integrable (r k) μ)
    (ha_sm : ∀ k ≥ K₀, StronglyMeasurable[ℱ k] (a k)) (ha_nn : ∀ k ≥ K₀, 0 ≤ᵐ[μ] a k)
    (hz_sm : ∀ k ≥ K₀, StronglyMeasurable[ℱ k] (z k)) (hz_nn : ∀ k ≥ K₀, 0 ≤ᵐ[μ] z k)
    (hz_sum : ∀ᵐ ω ∂μ, Summable fun k ↦ z k ω)
    (hineq : ∀ k ≥ K₀, (fun ω ↦ μ[r (k + 1) | ℱ k] ω - r k ω) ≤ᵐ[μ] fun ω ↦ -a k ω + z k ω) :
    (∀ᵐ ω ∂μ, Summable fun k ↦ a k ω) ∧
      ∀ᵐ ω ∂μ, ∃ r_inf ≥ 0, Tendsto (fun k ↦ r k ω) atTop (𝓝 r_inf) := by
  let ℛ := shiftFiltration ℱ K₀; have hle : ∀ n : ℕ, K₀ ≤ n + K₀ := Nat.le_add_left K₀
  have hz'_sum : ∀ᵐ ω ∂μ, Summable fun n ↦ z (n + K₀) ω := by
    filter_upwards [hz_sum] with ω hω using (summable_nat_add_iff K₀).mpr hω
  obtain ⟨ha'_lp, hr'_lim⟩ := robbins_siegmund_ae_summable_and_tendsto (ℛ := ℛ)
    (isAdaptedNonnegSeq_iff.mpr ⟨fun n ↦ hr_sm _ (hle n), fun n ↦ hr_nn _ (hle n)⟩)
    (fun n ↦ hr_int _ (hle n))
    (isAdaptedNonnegSeq_iff.mpr ⟨fun n ↦ ha_sm _ (hle n), fun n ↦ ha_nn _ (hle n)⟩)
    (isAdaptedLpSummable_one_iff.mpr ⟨isAdaptedNonnegSeq_iff.mpr
      ⟨fun n ↦ hz_sm _ (hle n), fun n ↦ hz_nn _ (hle n)⟩, hz'_sum⟩) fun n ↦ by
      change (fun ω ↦ μ[r (n + 1 + K₀) | ℱ (n + K₀)] ω - r (n + K₀) ω) ≤ᵐ[μ] _
      rw [Nat.add_right_comm n 1 K₀]; exact hineq (n + K₀) (hle n)
  refine ⟨?_, ?_⟩
  · filter_upwards [ha'_lp.ae_summable] with ω hω using (summable_nat_add_iff K₀).mp hω
  · filter_upwards [hr'_lim] with ω ⟨r_inf, hr0, hlim⟩
    exact ⟨r_inf, hr0, (tendsto_add_atTop_iff_nat K₀).mp hlim⟩

/-- Under `SatisfiesK2Plus ℱ μ s α e`, if `0 ≤ s k * extrapWeight α k` holds for `k ≥ K₀`, then
`s k * extrapWeight α k * ‖e k ω‖` is almost surely summable across all `k : ℕ`. -/
theorem SatisfiesK2Plus.ae_summable_mul_norm_of_from [NormedAddCommGroup H] [NormedSpace ℝ H]
    {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ] {s α : ℕ → ℝ} {e : ℕ → Ω → H}
    (h : SatisfiesK2Plus ℱ μ s α e) {K₀ : ℕ} (hw : ∀ k ≥ K₀, 0 ≤ s k * extrapWeight α k) :
    ∀ᵐ ω ∂μ, Summable fun k ↦ s k * extrapWeight α k * ‖e k ω‖ :=
  (h.satisfiesK2PlusFrom K₀).ae_summable_mul_norm hw

private lemma ae_summable_noise_var_of_satisfiesK2From [NormedAddCommGroup H] [NormedSpace ℝ H]
    {K₀ : ℕ} {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} {s α : ℕ → ℝ} {e : ℕ → Ω → H}
    (hk2 : SatisfiesK2From K₀ ℱ μ s α e) :
    ∀ᵐ ω ∂μ, Summable fun k ↦ 4 * s k ^ 2 * extrapWeight α k ^ 2 * condNoiseVar ℱ μ e k ω := by
  obtain ⟨-, hlp2⟩ := satisfiesK2From_iff.mp hk2
  have hsq : ∀ k, (fun ω ↦ (s k * extrapWeight α k * condNoiseStd ℱ μ e k ω) ^ 2) =ᵐ[μ]
      fun ω ↦ s k ^ 2 * extrapWeight α k ^ 2 * condNoiseVar ℱ μ e k ω := fun k ↦ by
    filter_upwards [sq_condNoiseStd_ae_eq ℱ μ e k] with ω hω; rw [mul_pow, mul_pow, hω]
  filter_upwards [ae_all_iff.mpr hsq, hlp2.ae_summable_sq] with ω heq hsum
  have htail : Summable fun n ↦
      4 * s (n + K₀) ^ 2 * extrapWeight α (n + K₀) ^ 2 * condNoiseVar ℱ μ e (n + K₀) ω := by
    have h1 := ((summable_nat_add_iff K₀).mpr hsum).congr fun n ↦ by
      have hk : K₀ ≤ n + K₀ := Nat.le_add_left K₀ n
      simp only [hk, ↓reduceIte]
      exact heq (n + K₀)
    simpa only [mul_assoc] using h1.mul_left 4
  exact (summable_nat_add_iff K₀).mp htail

variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma condExp_inner_step_eq {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ : Filtration ℕ mΩ}
    {e : ℕ → Ω → H} (hmd : IsMartingaleDiffNoise ℱ μ e) {k : ℕ} {u₁ u₂ w : Ω → H}
    (hu₁_sm : StronglyMeasurable[ℱ k] u₁) (hu₁_L2 : MemLp u₁ 2 μ)
    (hu₂_sm : StronglyMeasurable[ℱ k] u₂) (hu₂_L2 : MemLp u₂ 2 μ)
    (a c : ℝ) (hw : ∀ ω, w ω = u₁ ω - c • (u₂ ω + e k ω)) :
    Integrable (fun ω ↦ -a * ⟪e k ω, w ω⟫_ℝ) μ ∧
      μ[fun ω ↦ -a * ⟪e k ω, w ω⟫_ℝ | ℱ k] =ᵐ[μ] fun ω ↦ a * c * condNoiseVar ℱ μ e k ω := by
  obtain ⟨_, he_L2, he_cond0⟩ := isMartingaleDiffNoise_iff.mp hmd
  let u : Ω → H := fun ω ↦ u₁ ω - c • u₂ ω
  have hu_sm : StronglyMeasurable[ℱ k] u := hu₁_sm.sub (hu₂_sm.const_smul c)
  have hu_L2 : MemLp u 2 μ := hu₁_L2.sub (hu₂_L2.const_smul c)
  have hin_int : Integrable (fun ω ↦ ⟪e k ω, u ω⟫_ℝ) μ :=
    (((he_L2 k).norm.fun_mul hu_L2.norm).integrable le_rfl).mono'
      ((he_L2 k).aestronglyMeasurable.inner hu_L2.aestronglyMeasurable)
      (ae_of_all _ fun _ ↦ by rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _)
  have hpull := condExp_bilin_of_stronglyMeasurable_right (B := innerSL ℝ) (m := ℱ k) hu_sm hin_int
    ((he_L2 k).integrable one_le_two)
  rw [show (fun ω ↦ (innerSL ℝ (e k ω)) (u ω)) = fun ω ↦ ⟪e k ω, u ω⟫_ℝ from
    funext fun ω ↦ innerSL_apply_apply (𝕜 := ℝ) (e k ω) (u ω)] at hpull
  have hnorm_int : Integrable (fun ω ↦ ‖e k ω‖ ^ 2) μ := (he_L2 k).integrable_norm_pow (by norm_num)
  have hdecomp : (fun ω ↦ -a * ⟪e k ω, w ω⟫_ℝ) =
      ((-a) • fun ω ↦ ⟪e k ω, u ω⟫_ℝ) + ((a * c) • fun ω ↦ ‖e k ω‖ ^ 2) := by
    ext ω; simp only [u, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hw ω, inner_sub_right,
      real_inner_smul_right, inner_add_right, real_inner_self_eq_norm_sq]; ring
  refine ⟨hdecomp ▸ (hin_int.smul (-a)).add (hnorm_int.smul (a * c)), ?_⟩; rw [hdecomp]
  filter_upwards [condExp_add (hin_int.smul (-a)) (hnorm_int.smul (a * c)) (ℱ k),
    condExp_smul (μ := μ) (-a) (fun ω ↦ ⟪e k ω, u ω⟫_ℝ) (ℱ k),
    condExp_smul (μ := μ) (a * c) (fun ω ↦ ‖e k ω‖ ^ 2) (ℱ k), hpull, he_cond0 k]
    with ω ha1 hs1 hs2 hp h0
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at ha1 hs1 hs2
  rw [ha1, hs1, hs2, hp, h0, Pi.zero_apply, map_zero, zero_apply, mul_zero, zero_add,
    ← condNoiseVar_apply]

private lemma snagGenIter_adapted_props {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ : Filtration ℕ mΩ}
    {f : H → ℝ} {L : ℝ≥0} (hf : IsConvexLSmoothMin f L) {s α : ℕ → ℝ} {e : ℕ → Ω → H}
    {x₀ x₁ : Ω → H} (hx₀_sm : StronglyMeasurable[ℱ 0] x₀) (hx₁_sm : StronglyMeasurable[ℱ 1] x₁)
    (hx₀_L2 : MemLp x₀ 2 μ) (hx₁_L2 : MemLp x₁ 2 μ) (hmd : IsMartingaleDiffNoise ℱ μ e) :
    let Xpath := fun ω ↦ snagGenIter f s α (fun m ↦ e m ω) (x₀ ω) (x₁ ω)
    StronglyAdapted ℱ (fun n ω ↦ Xpath ω n) ∧ (∀ n, MemLp (fun ω ↦ Xpath ω n) 2 μ) ∧
      StronglyAdapted ℱ (fun n ω ↦ snagAnchor α (Xpath ω) n) ∧
      (∀ n, MemLp (fun ω ↦ snagAnchor α (Xpath ω) n) 2 μ) ∧
      StronglyAdapted ℱ (fun n ω ↦ f (Xpath ω n) - ⨅ z, f z) ∧
      (∀ n, Integrable (fun ω ↦ f (Xpath ω n) - ⨅ z, f z) μ) ∧
      StronglyAdapted ℱ (fun n ω ↦ ‖Xpath ω n - Xpath ω (n - 1)‖ ^ 2) ∧
      (∀ n, Integrable (fun ω ↦ ‖Xpath ω n - Xpath ω (n - 1)‖ ^ 2) μ) ∧
      ∀ k ≥ 1, StronglyMeasurable[ℱ k] (fun ω ↦ snagExtrap α (Xpath ω) k) ∧
        MemLp (fun ω ↦ snagExtrap α (Xpath ω) k) 2 μ := by
  intro Xpath; obtain ⟨he_sm, he_L2, -⟩ := isMartingaleDiffNoise_iff.mp hmd
  have hX_sm := stronglyAdapted_snagGenIter hf s α hx₀_sm hx₁_sm he_sm
  have hX_L2 := memLp_snagGenIter hf s α hx₀_L2 hx₁_L2 he_L2
  have hXp : ∀ n, StronglyMeasurable[ℱ n] (fun ω ↦ Xpath ω (n - 1)) :=
    fun n ↦ (hX_sm (n - 1)).mono (ℱ.mono (Nat.sub_le n 1))
  refine ⟨hX_sm, hX_L2, fun n ↦ (hXp n).add (((hX_sm n).sub (hXp n)).const_smul (extrapWeight α n)),
    fun n ↦ (hX_L2 (n - 1)).add (((hX_L2 n).sub (hX_L2 (n - 1))).const_smul (extrapWeight α n)),
    fun n ↦ (hf.continuous.sub continuous_const).comp_stronglyMeasurable (hX_sm n),
    fun n ↦ hf.integrable_sub_iInf_comp (hX_L2 n),
    fun n ↦ ((hX_sm n).sub (hXp n)).norm.pow 2,
    fun n ↦ ((hX_L2 n).sub (hX_L2 (n - 1))).integrable_norm_pow (by norm_num), fun k hk ↦ ?_⟩
  rw [show (fun ω ↦ snagExtrap α (Xpath ω) k) =
    fun ω ↦ Xpath ω k + α k • (Xpath ω k - Xpath ω (k - 1)) from
      funext fun ω ↦ snagExtrap_of_one_le α (Xpath ω) hk]
  exact ⟨(hX_sm k).add (((hX_sm k).sub (hXp k)).const_smul (α k)),
    (hX_L2 k).add (((hX_L2 k).sub (hX_L2 (k - 1))).const_smul (α k))⟩

private lemma snag_filtered_rs {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {f : H → ℝ} {L : ℝ≥0} (hf : IsConvexLSmoothMin f L) {s α : ℕ → ℝ} {e : ℕ → Ω → H}
    {x₀ x₁ : Ω → H} (hx₀_sm : StronglyMeasurable[ℱ 0] x₀) (hx₁_sm : StronglyMeasurable[ℱ 1] x₁)
    (hx₀_L2 : MemLp x₀ 2 μ) (hx₁_L2 : MemLp x₁ 2 μ) {K₀ : ℕ} (hK₀ : 1 ≤ K₀)
    (hα_nn : ∀ k ≥ K₀, 0 ≤ α k) (hk1 : SatisfiesK1From K₀ α)
    (hk2 : SatisfiesK2From K₀ ℱ μ s α e)
    {r a b : ℕ → Ω → ℝ} {u₁ w : ℕ → Ω → H} {c₁ c₂ : ℕ → ℝ}
    (hr_sm : ∀ k ≥ K₀, StronglyMeasurable[ℱ k] (r k)) (hr_nn : ∀ k ≥ K₀, ∀ ω, 0 ≤ r k ω)
    (hr_int : ∀ n, Integrable (r n) μ)
    (ha_sm : ∀ k ≥ K₀, StronglyMeasurable[ℱ k] (a k)) (ha_nn : ∀ k ≥ K₀, ∀ ω, 0 ≤ a k ω)
    (ha_int : ∀ k ≥ K₀, Integrable (a k) μ)
    (hb_sm : ∀ k ≥ K₀, StronglyMeasurable[ℱ k] (b k)) (hb_nn : ∀ k ≥ K₀, ∀ ω, 0 ≤ b k ω)
    (hb_int : ∀ k ≥ K₀, Integrable (b k) μ) (hb_sum : ∀ᵐ ω ∂μ, Summable fun k ↦ b k ω)
    (hu₁_sm : ∀ k ≥ K₀, StronglyMeasurable[ℱ k] (u₁ k)) (hu₁_L2 : ∀ k ≥ K₀, MemLp (u₁ k) 2 μ)
    (hw : ∀ k ≥ K₀, ∀ ω, w k ω = u₁ k ω - c₂ k •
      (gradient f (snagExtrap α (snagGenIter f s α (fun m ↦ e m ω) (x₀ ω) (x₁ ω)) k) + e k ω))
    (hc_eq : ∀ k ≥ K₀, c₁ k * c₂ k = s k ^ 2 * extrapWeight α (k + 1) ^ 2)
    (hstep : ∀ k ≥ K₀, ∀ ω, r (k + 1) ω ≤ r k ω - a k ω + b k ω - c₁ k * ⟪e k ω, w k ω⟫_ℝ) :
    (∀ᵐ ω ∂μ, Summable fun k ↦ a k ω) ∧
      (∀ᵐ ω ∂μ, ∃ r_inf ≥ 0, Tendsto (fun k ↦ r k ω) atTop (𝓝 r_inf)) ∧
      ∀ i ≥ K₀, ∫ ω, r (i + 1) ω ∂μ ≤ ∫ ω, r i ω ∂μ + ∫ ω, b i ω ∂μ +
        4 * (s i ^ 2 * extrapWeight α i ^ 2 * ∫ ω, ‖e i ω‖ ^ 2 ∂μ) := by
  obtain ⟨hmd, -⟩ := satisfiesK2From_iff.mp hk2
  obtain ⟨_, _, _, _, _, _, _, _, hY_props⟩ :=
    snagGenIter_adapted_props hf hx₀_sm hx₁_sm hx₀_L2 hx₁_L2 hmd
  let z_n : ℕ → Ω → ℝ := fun k ω ↦ 4 * s k ^ 2 * extrapWeight α k ^ 2 * condNoiseVar ℱ μ e k ω
  let z : ℕ → Ω → ℝ := fun k ω ↦ b k ω + z_n k ω
  have hce_ineq : ∀ k ≥ K₀, (fun ω ↦ μ[r (k + 1) | ℱ k] ω - r k ω) ≤ᵐ[μ]
      fun ω ↦ -a k ω + z k ω := fun k hk ↦ by
    obtain ⟨_, htk1, htk1_le⟩ := extrapWeight_from_bounds hα_nn hk1 hk
    have hc_le : c₁ k * c₂ k ≤ 4 * s k ^ 2 * extrapWeight α k ^ 2 := by
      have hpow := pow_le_pow_left₀ (zero_le_one.trans htk1) htk1_le 2
      rw [hc_eq k hk]; nlinarith [sq_nonneg (s k)]
    obtain ⟨hm_int, hm_cond⟩ := condExp_inner_step_eq hmd (hu₁_sm k hk) (hu₁_L2 k hk)
      (hf.continuous_gradient.comp_stronglyMeasurable (hY_props k (hK₀.trans hk)).1)
      (hf.memLp_gradient_comp (hY_props k (hK₀.trans hk)).2) (c₁ k) (c₂ k) (hw k hk)
    let g : Ω → ℝ := fun ω ↦ r k ω - a k ω + b k ω
    have hg_int : Integrable g μ := ((hr_int k).sub (ha_int k hk)).add (hb_int k hk)
    have hg_sm : StronglyMeasurable[ℱ k] g := ((hr_sm k hk).sub (ha_sm k hk)).add (hb_sm k hk)
    have hmono : μ[r (k + 1) | ℱ k] ≤ᵐ[μ] μ[g + fun ω ↦ -c₁ k * ⟪e k ω, w k ω⟫_ℝ | ℱ k] :=
      condExp_mono (hr_int (k + 1)) (hg_int.add hm_int)
        (ae_of_all _ fun ω ↦ by dsimp only [g, Pi.add_apply]; linarith [hstep k hk ω])
    have hid := condExp_of_stronglyMeasurable (ℱ.le k) hg_sm hg_int
    filter_upwards [hmono, condExp_add hg_int hm_int (ℱ k), hm_cond,
      condNoiseVar_ae_nonneg ℱ μ e k] with ω hm ha hmc hvn
    rw [hid] at ha; simp only [Pi.add_apply, Pi.zero_apply] at hm ha hvn
    dsimp only [g, z, z_n] at ha ⊢; linarith [mul_le_mul_of_nonneg_right hc_le hvn]
  have hz_sum : ∀ᵐ ω ∂μ, Summable fun k ↦ z k ω := by
    filter_upwards [hb_sum, ae_summable_noise_var_of_satisfiesK2From hk2] with ω hs1 hs2
    exact hs1.add hs2
  obtain ⟨ha_sum, hr_lim⟩ := robbins_siegmund_from hr_sm (fun k hk ↦ ae_of_all _ (hr_nn k hk))
    (fun k _ ↦ hr_int k) ha_sm (fun k hk ↦ ae_of_all _ (ha_nn k hk))
    (fun k hk ↦ (hb_sm k hk).add (stronglyMeasurable_const.mul
      (stronglyAdapted_condNoiseVar ℱ μ e k)))
    (fun k hk ↦ by
      filter_upwards [condNoiseVar_ae_nonneg ℱ μ e k] with ω hvn
      exact add_nonneg (hb_nn k hk ω) (mul_nonneg (by positivity) hvn)) hz_sum hce_ineq
  refine ⟨ha_sum, hr_lim, fun i hi ↦ ?_⟩
  have hzn_int : Integrable (z_n i) μ :=
    (condNoiseVar_def ℱ μ e i ▸ integrable_condExp).const_mul (4 * s i ^ 2 * extrapWeight α i ^ 2)
  have hrb_int : Integrable (fun ω ↦ r i ω + b i ω) μ := (hr_int i).add (hb_int i hi)
  have hint_mono : ∫ ω, μ[r (i + 1) | ℱ i] ω ∂μ ≤ ∫ ω, (r i ω + b i ω) + z_n i ω ∂μ :=
    integral_mono_ae integrable_condExp (hrb_int.add hzn_int) (by
      filter_upwards [hce_ineq i hi] with ω hω; dsimp only [z] at hω; linarith [ha_nn i hi ω])
  rw [integral_condExp (ℱ.le i), integral_add hrb_int hzn_int,
    integral_add (hr_int i) (hb_int i hi)] at hint_mono
  have hzn_eval : ∫ ω, z_n i ω ∂μ =
      4 * (s i ^ 2 * extrapWeight α i ^ 2 * ∫ ω, ‖e i ω‖ ^ 2 ∂μ) := by
    dsimp only [z_n]; rw [mul_assoc 4, integral_const_mul, condNoiseVar_def,
      integral_condExp (ℱ.le i)]; ring
  linarith

private lemma snagAnchorEnergy_robbins_siegmund {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {f : H → ℝ} {L : ℝ≥0} (hf : IsConvexLSmoothMin f L) {s α : ℕ → ℝ}
    {e : ℕ → Ω → H} {x₀ x₁ : Ω → H} (hx₀_sm : StronglyMeasurable[ℱ 0] x₀)
    (hx₁_sm : StronglyMeasurable[ℱ 1] x₁) (hx₀_L2 : MemLp x₀ 2 μ) (hx₁_L2 : MemLp x₁ 2 μ)
    (hs_mem : ∀ k ≥ 1, s k ∈ Set.Ioc 0 (1 / (L : ℝ))) (hs_anti : AntitoneOn s (Set.Ici 1))
    {K₀ : ℕ} (hK₀ : 1 ≤ K₀) (hα_nn : ∀ k ≥ K₀, 0 ≤ α k) (hk0 : SatisfiesK0From K₀ α)
    {m : ℝ} (hm_le : m ≤ 1) (hk1m : ∀ k ≥ K₀,
      extrapWeight α (k + 1) ^ 2 - extrapWeight α k ^ 2 ≤ m * extrapWeight α (k + 1))
    (hk2 : SatisfiesK2From K₀ ℱ μ s α e) {proj : H → H} (hproj_lip : LipschitzWith 1 proj)
    (hproj_min : ∀ z, IsMinOn f Set.univ (proj z))
    (hproj_opt : ∀ z w, ‖z - proj z‖ ≤ ‖z - proj w‖) :
    let Xpath := fun ω ↦ snagGenIter f s α (fun m ↦ e m ω) (x₀ ω) (x₁ ω)
    let E := fun k ω ↦ s k * extrapWeight α k ^ 2 * (f (Xpath ω k) - ⨅ z, f z) +
      (1 / 2 : ℝ) * ‖snagAnchor α (Xpath ω) k - proj (snagAnchor α (Xpath ω) k)‖ ^ 2
    (∀ᵐ ω ∂μ, Summable fun k ↦ (1 - m) * s k * extrapWeight α (k + 1) *
        (f (Xpath ω k) - ⨅ z, f z)) ∧
      (∀ᵐ ω ∂μ, ∃ v_inf ≥ 0, Tendsto (fun k ↦ E k ω) atTop (𝓝 v_inf)) ∧
      ∀ i ≥ K₀, ∫ ω, E (i + 1) ω ∂μ ≤ ∫ ω, E i ω ∂μ +
        4 * (s i ^ 2 * extrapWeight α i ^ 2 * ∫ ω, ‖e i ω‖ ^ 2 ∂μ) := by
  intro Xpath E; obtain ⟨hmd, -⟩ := satisfiesK2From_iff.mp hk2
  obtain ⟨_, _, hZ_sm, hZ_L2, hSub_sm, hSub_int, -⟩ :=
    snagGenIter_adapted_props hf hx₀_sm hx₁_sm hx₀_L2 hx₁_L2 hmd
  have hk1 : SatisfiesK1From K₀ α := satisfiesK1From_iff.mpr fun k hk ↦ (hk1m k hk).trans
    (mul_le_of_le_one_left (zero_le_one.trans
      (one_le_extrapWeight_of_nonneg fun j hj ↦ hα_nn j (by omega))) hm_le)
  have hP_sm : ∀ n, StronglyMeasurable[ℱ n] (fun ω ↦ proj (snagAnchor α (Xpath ω) n)) :=
    fun n ↦ hproj_lip.continuous.comp_stronglyMeasurable (hZ_sm n)
  have hP_L2 : ∀ n, MemLp (fun ω ↦ proj (snagAnchor α (Xpath ω) n)) 2 μ := fun n ↦ by
    refine (((((hZ_L2 n).sub (memLp_const 0)).norm).add (memLp_const ‖proj 0‖)).mono'
      ((hP_sm n).mono (ℱ.le n)).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_))
    have hlip := hproj_lip.dist_le_mul (snagAnchor α (Xpath ω) n) 0
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm] at hlip
    exact (sub_add_cancel (proj (snagAnchor α (Xpath ω) n)) (proj 0)) ▸
      (norm_add_le _ _).trans (add_le_add hlip le_rfl)
  obtain ⟨ha_sum, hE_lim, hexp⟩ := snag_filtered_rs hf hx₀_sm hx₁_sm hx₀_L2 hx₁_L2 hK₀ hα_nn hk1 hk2
    (r := E) (a := fun k ω ↦ (1 - m) * s k * extrapWeight α (k + 1) * (f (Xpath ω k) - ⨅ z, f z))
    (b := fun _ _ ↦ 0) (u₁ := fun k ω ↦ snagAnchor α (Xpath ω) k - proj (snagAnchor α (Xpath ω) k))
    (w := fun k ω ↦ snagAnchor α (Xpath ω) (k + 1) - proj (snagAnchor α (Xpath ω) k))
    (c₁ := fun k ↦ s k * extrapWeight α (k + 1)) (c₂ := fun k ↦ s k * extrapWeight α (k + 1))
    (fun n _ ↦ (stronglyMeasurable_const.mul (hSub_sm n)).add
      (stronglyMeasurable_const.mul (((hZ_sm n).sub (hP_sm n)).norm.pow 2)))
    (fun k hk ω ↦ by
      dsimp only [E]; have hs0 := (hs_mem k (hK₀.trans hk)).1.le
      positivity [hf.sub_iInf_nonneg (Xpath ω k)])
    (fun n ↦ ((hSub_int n).const_mul _).add
      ((((hZ_L2 n).sub (hP_L2 n)).integrable_norm_pow (by norm_num)).const_mul (1 / 2 : ℝ)))
    (fun k _ ↦ stronglyMeasurable_const.mul (hSub_sm k))
    (fun k hk ω ↦ by
      have hm0 := sub_nonneg.mpr hm_le; have hs0 := (hs_mem k (hK₀.trans hk)).1.le
      have htk1 := (extrapWeight_from_bounds hα_nn hk1 hk).2.1
      positivity [hf.sub_iInf_nonneg (Xpath ω k)])
    (fun k _ ↦ (hSub_int k).const_mul _) (fun _ _ ↦ stronglyMeasurable_const)
    (fun _ _ _ ↦ le_rfl) (fun _ _ ↦ integrable_zero _ _ _) (ae_of_all _ fun _ ↦ summable_zero)
    (fun k _ ↦ (hZ_sm k).sub (hP_sm k)) (fun k _ ↦ (hZ_L2 k).sub (hP_L2 k))
    (fun k hk ω ↦ by
      have hk1_ge := hK₀.trans hk
      rw [← sub_add_sub_cancel (snagAnchor α (Xpath ω) (k + 1)) (snagAnchor α (Xpath ω) k)
        (proj (snagAnchor α (Xpath ω) k)), snagAnchor_succ_sub (f := f) (s := s) (α := α)
          (e := fun m ↦ e m ω) (x := Xpath ω) hk1_ge
          (satisfiesK0_iff.mp hk0.satisfiesK0 (k + 1) (by omega))
          (snagGenIter_succ_of_one_le hk1_ge), neg_smul]; abel)
    (fun _ _ ↦ by ring)
    (fun k hk ω ↦ by
      have hk1_ge := hK₀.trans hk
      have hstep := snag_anchor_energy_step_le hf (s := s) (α := α) (e := fun m ↦ e m ω)
        (x := Xpath ω) hk1_ge (hs_mem k hk1_ge)
        (hs_anti hk1_ge (by change 1 ≤ k + 1; omega) k.le_succ)
        (satisfiesK0_iff.mp hk0.satisfiesK0 (k + 1) (by omega))
        (extrapWeight_from_bounds hα_nn hk1 hk).2.1 (snagGenIter_succ_of_one_le hk1_ge)
        (hproj_min (snagAnchor α (Xpath ω) k))
      have hopt_sq := pow_le_pow_left₀ (norm_nonneg _)
        (hproj_opt (snagAnchor α (Xpath ω) (k + 1)) (snagAnchor α (Xpath ω) k)) 2
      have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (show extrapWeight α (k + 1) ^ 2 - extrapWeight α (k + 1) - extrapWeight α k ^ 2 ≤
          -(1 - m) * extrapWeight α (k + 1) by linarith [hk1m k hk]) (hs_mem k hk1_ge).1.le)
        (hf.sub_iInf_nonneg (Xpath ω k))
      dsimp only [E]; linarith)
  exact ⟨ha_sum, hE_lim, fun i hi ↦ by
    have h := hexp i hi; rw [integral_zero, add_zero] at h; exact h⟩

end FilteredHelpers

section ThresholdedEngine

variable {Ω H : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Thresholded `(SNAG)` objective-rate engine (`K₀ ≥ 1`)**: under `SatisfiesK0From K₀ α`,
`SatisfiesK1From K₀ α`, and `SatisfiesK2From K₀ ℱ μ s α e`, `V_k` converges almost surely,
`f(X_k) - ⨅ z, f z = O(1 / (s_k t_k^2))` almost surely, and the expected suboptimality satisfies
the finite-sum telescoping bound from `K₀`. -/
theorem snagGenIter_claim1_from {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {f : H → ℝ} {L : ℝ≥0} (hf : IsConvexLSmoothMin f L) {s α : ℕ → ℝ} {e : ℕ → Ω → H}
    {x₀ x₁ : Ω → H} (hx₀_sm : StronglyMeasurable[ℱ 0] x₀) (hx₁_sm : StronglyMeasurable[ℱ 1] x₁)
    (hx₀_L2 : MemLp x₀ 2 μ) (hx₁_L2 : MemLp x₁ 2 μ)
    (hs_mem : ∀ k ≥ 1, s k ∈ Set.Ioc 0 (1 / (L : ℝ))) (hs_anti : AntitoneOn s (Set.Ici 1))
    {K₀ : ℕ} (hK₀ : 1 ≤ K₀) (hα_nn : ∀ k ≥ K₀, 0 ≤ α k)
    (hk0 : SatisfiesK0From K₀ α) (hk1 : SatisfiesK1From K₀ α)
    (hk2 : SatisfiesK2From K₀ ℱ μ s α e) :
    let X := fun k ω ↦ snagGenIter f s α (fun m ↦ e m ω) (x₀ ω) (x₁ ω) k
    (∀ᵐ ω ∂μ, ∃ v_inf ≥ 0, Tendsto (fun k ↦ snagLyapunovV f s α (X · ω) k) atTop (𝓝 v_inf)) ∧
      (∀ᵐ ω ∂μ, (fun k ↦ f (X k ω) - ⨅ z, f z) =O[atTop]
        (fun k ↦ 1 / (s k * extrapWeight α k ^ 2))) ∧
      ∀ k ≥ K₀, s k * extrapWeight α k ^ 2 * ∫ ω, (f (X k ω) - ⨅ z, f z) ∂μ ≤
        ∫ ω, snagLyapunovV f s α (X · ω) K₀ ∂μ +
          4 * ∑ i ∈ Finset.Ico K₀ k, s i ^ 2 * extrapWeight α i ^ 2 * ∫ ω, ‖e i ω‖ ^ 2 ∂μ := by
  intro X
  have hE_eq : ∀ k ω,
      s k * extrapWeight α k ^ 2 * (f (snagGenIter f s α (fun m ↦ e m ω) (x₀ ω) (x₁ ω) k) -
        ⨅ z, f z) + (1 / 2 : ℝ) * ‖snagAnchor α (snagGenIter f s α (fun m ↦ e m ω) (x₀ ω) (x₁ ω)) k
          - hf.projArgmin (snagAnchor α (snagGenIter f s α (fun m ↦ e m ω) (x₀ ω) (x₁ ω)) k)‖ ^ 2 =
      snagLyapunovV f s α (X · ω) k := fun k ω ↦ by
    rw [hf.norm_sub_projArgmin]; exact (snagLyapunovV_apply f s α (X · ω) k).symm
  obtain ⟨-, hV_lim_raw, hexp_raw⟩ := snagAnchorEnergy_robbins_siegmund hf hx₀_sm hx₁_sm hx₀_L2
    hx₁_L2 hs_mem hs_anti hK₀ hα_nn hk0 (m := 1) le_rfl
    (fun k hk ↦ by simpa only [one_mul] using satisfiesK1From_iff.mp hk1 k hk) hk2
    hf.lipschitzWith_projArgmin hf.projArgmin_mem
    (fun z w ↦ (hf.norm_sub_projArgmin z).trans_le (hf.infDist_le_norm_sub (hf.projArgmin_mem w)))
  have hV_lim : ∀ᵐ ω ∂μ,
      ∃ v_inf ≥ 0, Tendsto (fun k ↦ snagLyapunovV f s α (X · ω) k) atTop (𝓝 v_inf) := by
    filter_upwards [hV_lim_raw] with ω ⟨v_inf, hv0, hlim⟩
    exact ⟨v_inf, hv0, hlim.congr fun k ↦ hE_eq k ω⟩
  obtain ⟨hmd, -⟩ := satisfiesK2From_iff.mp hk2
  obtain ⟨-, -, -, hZ_L2, -, hSub_int, -⟩ :=
    snagGenIter_adapted_props hf hx₀_sm hx₁_sm hx₀_L2 hx₁_L2 hmd
  have hV_sub_le : ∀ k ω,
      s k * extrapWeight α k ^ 2 * (f (X k ω) - ⨅ z, f z) ≤ snagLyapunovV f s α (X · ω) k :=
    fun k ω ↦ by
      rw [snagLyapunovV_apply]; linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)
        (sq_nonneg (Metric.infDist (snagAnchor α (X · ω) k) {u : H | IsMinOn f Set.univ u}))]
  have hbigO : ∀ᵐ ω ∂μ, (fun k ↦ f (X k ω) - ⨅ z, f z) =O[atTop]
      (fun k ↦ 1 / (s k * extrapWeight α k ^ 2)) := by
    filter_upwards [hV_lim] with ω ⟨v_inf, _, hv_lim⟩
    obtain ⟨M, hM⟩ := hv_lim.bddAbove_range
    rw [isBigO_iff]; refine ⟨max M 0, eventually_atTop.mpr ⟨K₀, fun k hk ↦ ?_⟩⟩
    have hden_pos : 0 < s k * extrapWeight α k ^ 2 := mul_pos (hs_mem k (hK₀.trans hk)).1
      (pow_pos (zero_lt_one.trans_le (extrapWeight_from_bounds hα_nn hk1 hk).1) 2)
    have hle_M := (hV_sub_le k ω).trans ((hM (Set.mem_range_self k)).trans (le_max_left M 0))
    rw [Real.norm_of_nonneg (hf.sub_iInf_nonneg (X k ω)),
      Real.norm_of_nonneg (one_div_nonneg.mpr hden_pos.le), mul_one_div]
    exact (le_div_iff₀ hden_pos).mpr (by linarith)
  refine ⟨hV_lim, hbigO, fun k hk ↦ ?_⟩
  have hV_iter : ∫ ω, snagLyapunovV f s α (X · ω) k ∂μ ≤ ∫ ω, snagLyapunovV f s α (X · ω) K₀ ∂μ +
      4 * ∑ i ∈ Finset.Ico K₀ k, s i ^ 2 * extrapWeight α i ^ 2 * ∫ ω, ‖e i ω‖ ^ 2 ∂μ := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk; induction d with
    | zero => simp
    | succ n ih =>
      have hstep := hexp_raw (K₀ + n) (Nat.le_add_right K₀ n)
      simp only [fun ω ↦ hE_eq (K₀ + n + 1) ω, fun ω ↦ hE_eq (K₀ + n) ω] at hstep
      rw [show K₀ + (n + 1) = K₀ + n + 1 by omega,
        Finset.sum_Ico_succ_top (Nat.le_add_right K₀ n), mul_add]
      linarith [ih (Nat.le_add_right K₀ n)]
  refine le_trans ?_ hV_iter; rw [← integral_const_mul]
  exact integral_mono ((hSub_int k).const_mul _) (((hSub_int k).const_mul _).add
    ((hf.integrable_infDist_argmin_sq_comp (hZ_L2 k)).const_mul (1 / 2 : ℝ))) (hV_sub_le k)

private lemma isLittleO_one_div_of_tendsto_mul_zero {K₀ : ℕ} {u d : ℕ → ℝ}
    (hu : ∀ k ≥ K₀, 0 ≤ u k) (hd : ∀ k ≥ K₀, 0 < d k)
    (hlim : Tendsto (fun k ↦ d k * u k) atTop (𝓝 0)) : u =o[atTop] (fun k ↦ 1 / d k) := by
  rw [isLittleO_iff]; intro c hc
  filter_upwards [eventually_ge_atTop K₀, (tendsto_order.mp hlim).2 c hc] with k hk hlt
  rw [Real.norm_of_nonneg (hu k hk), Real.norm_of_nonneg (one_div_nonneg.mpr (hd k hk).le),
    mul_one_div]
  exact (le_div_iff₀ (hd k hk)).mpr (by linarith)

/-- **Thresholded `(SNAG)` summability and `o(...)` engine (`K₀ ≥ 1`)**: under
`SatisfiesK0From K₀ α`, `SatisfiesK1PlusFrom K₀ m α`, and `SatisfiesK2From K₀ ℱ μ s α e`, both
`∑_k s_k t_{k+1} (f(X_k) - ⨅ z, f z) < ∞` and `∑_k t_k ‖X_k - X_{k-1}‖^2 < ∞` hold almost surely,
`t_k^2 W_k` converges almost surely, and `¬ Summable (t_{k+1} / t_k^2)` yields both `o(...)` rates
almost surely. -/
theorem snagGenIter_claim2_from {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {f : H → ℝ} {L : ℝ≥0} (hf : IsConvexLSmoothMin f L) {s α : ℕ → ℝ} {e : ℕ → Ω → H}
    {x₀ x₁ : Ω → H} (hx₀_sm : StronglyMeasurable[ℱ 0] x₀) (hx₁_sm : StronglyMeasurable[ℱ 1] x₁)
    (hx₀_L2 : MemLp x₀ 2 μ) (hx₁_L2 : MemLp x₁ 2 μ)
    (hs_mem : ∀ k ≥ 1, s k ∈ Set.Ioc 0 (1 / (L : ℝ))) (hs_anti : AntitoneOn s (Set.Ici 1))
    {K₀ : ℕ} (hK₀ : 1 ≤ K₀) (hα_nn : ∀ k ≥ K₀, 0 ≤ α k) (hk0 : SatisfiesK0From K₀ α)
    {m : ℝ} (hk1p : SatisfiesK1PlusFrom K₀ m α) (hk2 : SatisfiesK2From K₀ ℱ μ s α e) :
    let X := fun k ω ↦ snagGenIter f s α (fun n ↦ e n ω) (x₀ ω) (x₁ ω) k
    (∀ᵐ ω ∂μ, Summable fun k ↦ s k * extrapWeight α (k + 1) * (f (X k ω) - ⨅ z, f z)) ∧
      (∀ᵐ ω ∂μ, Summable fun k ↦ extrapWeight α k * ‖X k ω - X (k - 1) ω‖ ^ 2) ∧
      (∀ᵐ ω ∂μ, ∃ w_inf ≥ 0,
        Tendsto (fun k ↦ extrapWeight α k ^ 2 * snagLyapunovW f s (X · ω) k) atTop (𝓝 w_inf)) ∧
      (¬ Summable (fun k ↦ extrapWeight α (k + 1) / extrapWeight α k ^ 2) →
        (∀ᵐ ω ∂μ, (fun k ↦ f (X k ω) - ⨅ z, f z) =o[atTop]
          (fun k ↦ 1 / (s k * extrapWeight α k ^ 2))) ∧
          (∀ᵐ ω ∂μ, (fun k ↦ ‖X k ω - X (k - 1) ω‖) =o[atTop]
            (fun k ↦ 1 / extrapWeight α k))) := by
  intro X; let Xpath := fun ω ↦ snagGenIter f s α (fun n ↦ e n ω) (x₀ ω) (x₁ ω)
  obtain ⟨hm_mem, hk1p_ineq⟩ := satisfiesK1PlusFrom_iff.mp hk1p
  have hk1 : SatisfiesK1From K₀ α := hk1p.satisfiesK1From fun k hk ↦
    zero_le_one.trans (one_le_extrapWeight_of_nonneg fun j hj ↦ hα_nn j (by omega))
  obtain ⟨ha_sub_raw, -, -⟩ := snagAnchorEnergy_robbins_siegmund hf hx₀_sm hx₁_sm hx₀_L2 hx₁_L2
    hs_mem hs_anti hK₀ hα_nn hk0 hm_mem.2.le hk1p_ineq hk2 hf.lipschitzWith_projArgmin
    hf.projArgmin_mem
    (fun z w ↦ (hf.norm_sub_projArgmin z).trans_le (hf.infDist_le_norm_sub (hf.projArgmin_mem w)))
  have hm_pos : 0 < 1 - m := sub_pos.mpr hm_mem.2
  have hsum_sub : ∀ᵐ ω ∂μ,
      Summable fun k ↦ s k * extrapWeight α (k + 1) * (f (X k ω) - ⨅ z, f z) := by
    filter_upwards [ha_sub_raw] with ω hω
    exact (hω.mul_left (1 - m)⁻¹).congr fun k ↦ by
      dsimp only [X]; rw [mul_assoc (1 - m), mul_assoc (1 - m), inv_mul_cancel_left₀ hm_pos.ne']
  obtain ⟨hmd, -⟩ := satisfiesK2From_iff.mp hk2
  obtain ⟨hX_sm, hX_L2, _, _, hSub_sm, hSub_int, hDiff_sm, hDiff_int, hY_props⟩ :=
    snagGenIter_adapted_props hf hx₀_sm hx₁_sm hx₀_L2 hx₁_L2 hmd
  let rW : ℕ → Ω → ℝ := fun k ω ↦ extrapWeight α k ^ 2 * snagLyapunovW f s (Xpath ω) k
  let aW : ℕ → Ω → ℝ := fun k ω ↦ (extrapWeight α k / 2) * ‖Xpath ω k - Xpath ω (k - 1)‖ ^ 2
  obtain ⟨haW_sum_raw, hrW_lim, -⟩ := snag_filtered_rs hf hx₀_sm hx₁_sm hx₀_L2 hx₁_L2 hK₀ hα_nn
    hk1 hk2 (r := rW) (a := aW)
    (b := fun k ω ↦ m * (s k * extrapWeight α (k + 1) * (f (Xpath ω k) - ⨅ z, f z)))
    (u₁ := fun k ω ↦ snagExtrap α (Xpath ω) k - Xpath ω k)
    (w := fun k ω ↦ Xpath ω (k + 1) - Xpath ω k)
    (c₁ := fun k ↦ extrapWeight α (k + 1) ^ 2 * s k) (c₂ := s)
    (fun k _ ↦ stronglyMeasurable_const.mul ((stronglyMeasurable_const.mul (hSub_sm k)).add
      (stronglyMeasurable_const.mul (hDiff_sm k))))
    (fun k hk ω ↦ by
      dsimp only [rW]; rw [snagLyapunovW_apply]; have hs0 := (hs_mem k (hK₀.trans hk)).1.le
      positivity [hf.sub_iInf_nonneg (Xpath ω k)])
    (fun n ↦ (((hSub_int n).const_mul (s n)).add ((hDiff_int n).const_mul (1 / 2 : ℝ))).const_mul _)
    (fun k _ ↦ stronglyMeasurable_const.mul (hDiff_sm k))
    (fun k hk _ ↦ by
      dsimp only [aW]; have htk := (extrapWeight_from_bounds hα_nn hk1 hk).1; positivity)
    (fun k _ ↦ (hDiff_int k).const_mul _)
    (fun k _ ↦ stronglyMeasurable_const.mul (stronglyMeasurable_const.mul (hSub_sm k)))
    (fun k hk _ ↦ mul_nonneg hm_mem.1 (mul_nonneg (mul_nonneg (hs_mem k (hK₀.trans hk)).1.le
      (zero_le_one.trans (extrapWeight_from_bounds hα_nn hk1 hk).2.1)) (hf.sub_iInf_nonneg _)))
    (fun k _ ↦ ((hSub_int k).const_mul _).const_mul m)
    (by filter_upwards [hsum_sub] with ω hω using hω.mul_left m)
    (fun k hk ↦ (hY_props k (hK₀.trans hk)).1.sub (hX_sm k))
    (fun k hk ↦ (hY_props k (hK₀.trans hk)).2.sub (hX_L2 k))
    (fun k hk _ ↦ by
      dsimp only [Xpath]; rw [snagGenIter_succ_of_one_le (hK₀.trans hk), sub_right_comm])
    (fun _ _ ↦ by ring)
    (fun k hk ω ↦ by
      have hk1_ge := hK₀.trans hk; set tk := extrapWeight α k; set tk1 := extrapWeight α (k + 1)
      have htk := (extrapWeight_from_bounds hα_nn hk1 hk).1
      have hw_step := snagLyapunovW_succ_le hf (s := s) (α := α) (e := fun n ↦ e n ω)
        (x := Xpath ω) hk1_ge (hs_mem k hk1_ge)
        (hs_anti hk1_ge (by change 1 ≤ k + 1; omega) k.le_succ) (snagGenIter_succ_of_one_le hk1_ge)
      have hmul := mul_le_mul_of_nonneg_left hw_step (sq_nonneg tk1)
      have hf_sub_le := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hk1p_ineq k hk) (hs_mem k hk1_ge).1.le)
        (hf.sub_iInf_nonneg (Xpath ω k))
      have hα_mul : α k * tk1 = tk - 1 := (extrapWeight_sub_one_eq_mul hk1_ge
        (satisfiesK0_iff.mp hk0.satisfiesK0 (k + 1) (by omega))).symm
      have hcoef_norm : (tk1 ^ 2 - tk ^ 2 - tk1 ^ 2 * (1 - α k ^ 2)) / 2 ≤ -(tk / 2) := by
        rw [show tk1 ^ 2 - tk ^ 2 - tk1 ^ 2 * (1 - α k ^ 2) = (α k * tk1) ^ 2 - tk ^ 2 by ring,
          hα_mul]; linarith
      have hnorm_le :=
        mul_le_mul_of_nonneg_right hcoef_norm (sq_nonneg ‖Xpath ω k - Xpath ω (k - 1)‖)
      dsimp only [rW, aW, tk, tk1] at hmul ⊢
      simp only [snagLyapunovW_apply, Nat.add_sub_cancel] at hmul ⊢; linarith)
  have hsum_diff : ∀ᵐ ω ∂μ, Summable fun k ↦ extrapWeight α k * ‖X k ω - X (k - 1) ω‖ ^ 2 := by
    filter_upwards [haW_sum_raw] with ω hω
    exact (hω.mul_left 2).congr fun k ↦ by dsimp only [aW, X, Xpath]; ring
  refine ⟨hsum_sub, hsum_diff, hrW_lim, fun hdiv ↦ ?_⟩
  have hrW_zero : ∀ᵐ ω ∂μ, Tendsto (fun k ↦ rW k ω) atTop (𝓝 0) := by
    filter_upwards [hsum_sub, hsum_diff, hrW_lim] with ω hsubω hdiffω ⟨w_inf, hw0, hw_lim⟩
    have hw_eq0 : w_inf = 0 := by
      by_contra hne; have hw_pos : 0 < w_inf := lt_of_le_of_ne hw0 (Ne.symm hne)
      obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp ((tendsto_order.mp hw_lim).1 _ (half_lt_self hw_pos))
      let N := max N₁ K₀
      let D : ℕ → ℝ := fun k ↦
        s k * extrapWeight α (k + 1) * (f (X k ω) - ⨅ z, f z) +
          extrapWeight α k * ‖X k ω - X (k - 1) ω‖ ^ 2
      have hdiv_tail : Summable fun n ↦
          (w_inf / 2) * (extrapWeight α (n + N + 1) / extrapWeight α (n + N) ^ 2) := by
        refine Summable.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_)
          ((summable_nat_add_iff N).mpr (hsubω.add hdiffω))
        · have htk1 := (extrapWeight_from_bounds hα_nn hk1
            ((le_max_right N₁ K₀).trans (Nat.le_add_left N n))).2.1
          positivity
        · set k := n + N
          obtain ⟨htk, htk1, htk1_le⟩ := extrapWeight_from_bounds hα_nn hk1
            ((le_max_right N₁ K₀).trans (Nat.le_add_left N n))
          have h1 : (w_inf / 2) * (extrapWeight α (k + 1) / extrapWeight α k ^ 2) ≤
              extrapWeight α (k + 1) * snagLyapunovW f s (Xpath ω) k :=
            (mul_le_mul_of_nonneg_right
              (hN₁ k ((le_max_left N₁ K₀).trans (Nat.le_add_left N n))).le
              (div_nonneg (zero_le_one.trans htk1) (sq_nonneg _))).trans_eq
              (by
                dsimp only [rW, k]
                have hne : extrapWeight α (n + N) ≠ 0 := (zero_lt_one.trans_le htk).ne'
                field_simp)
          rw [snagLyapunovW_apply] at h1; dsimp only [D, X, Xpath]
          nlinarith [sq_nonneg ‖Xpath ω k - Xpath ω (k - 1)‖]
      exact hdiv ((summable_nat_add_iff N).mp ((hdiv_tail.mul_left (w_inf / 2)⁻¹).congr
        fun n ↦ inv_mul_cancel_left₀ (half_pos hw_pos).ne' _))
    exact hw_eq0 ▸ hw_lim
  refine ⟨?_, ?_⟩
  · filter_upwards [hrW_zero] with ω hω
    exact isLittleO_one_div_of_tendsto_mul_zero (fun k _ ↦ hf.sub_iInf_nonneg _)
      (fun k hk ↦ mul_pos (hs_mem k (hK₀.trans hk)).1
        (pow_pos (zero_lt_one.trans_le (extrapWeight_from_bounds hα_nn hk1 hk).1) 2))
      (squeeze_zero' (eventually_atTop.mpr ⟨K₀, fun k hk ↦ mul_nonneg
        (mul_nonneg (hs_mem k (hK₀.trans hk)).1.le (sq_nonneg _)) (hf.sub_iInf_nonneg _)⟩)
        (eventually_atTop.mpr ⟨K₀, fun k _ ↦ by
          dsimp only [rW, X, Xpath]; rw [snagLyapunovW_apply]
          nlinarith [sq_nonneg ‖Xpath ω k - Xpath ω (k - 1)‖, sq_nonneg (extrapWeight α k)]⟩) hω)
  · filter_upwards [hrW_zero] with ω hω
    rw [isLittleO_iff]; intro c hc
    filter_upwards [eventually_ge_atTop K₀,
      (tendsto_order.mp (by simpa only [mul_zero] using hω.const_mul 2)).2 (c ^ 2)
        (pow_pos hc 2)] with k hk hlt
    have htk := (extrapWeight_from_bounds hα_nn hk1 hk).1
    have htk_pos : 0 < extrapWeight α k := zero_lt_one.trans_le htk
    have hsq : (extrapWeight α k * ‖X k ω - X (k - 1) ω‖) ^ 2 ≤ c ^ 2 := by
      dsimp only [rW, X, Xpath] at hlt ⊢; rw [snagLyapunovW_apply] at hlt
      have hs0 := (hs_mem k (hK₀.trans hk)).1.le
      have hf0 : 0 ≤ extrapWeight α k ^ 2 * (s k * (f (Xpath ω k) - ⨅ z, f z)) := by
        positivity [hf.sub_iInf_nonneg (Xpath ω k)]
      nlinarith
    rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (one_div_nonneg.mpr htk_pos.le),
      mul_one_div, le_div_iff₀ htk_pos, mul_comm]
    exact (abs_le_of_sq_le_sq' hsq hc.le).2

/-- **Almost-sure trajectory boundedness of `snagGenIter` (`K₀ ≥ 1`)**: under
`SatisfiesK0From K₀ α`, `SatisfiesK1PlusFrom K₀ m α`, and `SatisfiesK2From K₀ ℱ μ s α e`, the
rollout `k ↦ X k ω` is almost surely bounded in `H`. -/
theorem snagGenIter_ae_bdd {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {f : H → ℝ} {L : ℝ≥0} (hf : IsConvexLSmoothMin f L) {s α : ℕ → ℝ} {e : ℕ → Ω → H}
    {x₀ x₁ : Ω → H} (hx₀_sm : StronglyMeasurable[ℱ 0] x₀) (hx₁_sm : StronglyMeasurable[ℱ 1] x₁)
    (hx₀_L2 : MemLp x₀ 2 μ) (hx₁_L2 : MemLp x₁ 2 μ)
    (hs_mem : ∀ k ≥ 1, s k ∈ Set.Ioc 0 (1 / (L : ℝ))) (hs_anti : AntitoneOn s (Set.Ici 1))
    {K₀ : ℕ} (hK₀ : 1 ≤ K₀) (hα_nn : ∀ k ≥ K₀, 0 ≤ α k) (hk0 : SatisfiesK0From K₀ α)
    {m : ℝ} (hk1p : SatisfiesK1PlusFrom K₀ m α) (hk2 : SatisfiesK2From K₀ ℱ μ s α e) :
    ∀ᵐ ω ∂μ, Bornology.IsBounded
      (Set.range fun k ↦ snagGenIter f s α (fun n ↦ e n ω) (x₀ ω) (x₁ ω) k) := by
  let Xpath := fun ω ↦ snagGenIter f s α (fun n ↦ e n ω) (x₀ ω) (x₁ ω)
  obtain ⟨x_star, hx_star⟩ := hf.argmin_nonempty
  obtain ⟨hm_mem, hk1p_ineq⟩ := satisfiesK1PlusFrom_iff.mp hk1p
  obtain ⟨-, hVx_lim, -⟩ := snagAnchorEnergy_robbins_siegmund hf hx₀_sm hx₁_sm hx₀_L2 hx₁_L2
    hs_mem hs_anti hK₀ hα_nn hk0 hm_mem.2.le hk1p_ineq hk2
    (LipschitzWith.of_dist_le_mul fun _ _ ↦ by simp : LipschitzWith 1 (fun _ : H ↦ x_star))
    (fun _ ↦ hx_star) (fun _ _ ↦ le_rfl)
  filter_upwards [hVx_lim, (snagGenIter_claim2_from hf hx₀_sm hx₁_sm hx₀_L2 hx₁_L2 hs_mem hs_anti
    hK₀ hα_nn hk0 hk1p hk2).2.2.1] with ω ⟨_, _, hv_lim⟩ ⟨_, _, hw_lim⟩
  obtain ⟨Mv, hMv⟩ := hv_lim.bddAbove_range; obtain ⟨Mw, hMw⟩ := hw_lim.bddAbove_range
  let C_init : ℝ := ∑ j ∈ Finset.range K₀, ‖Xpath ω j‖
  let C_tail : ℝ := Real.sqrt (2 * max Mv 0) + Real.sqrt (2 * max Mw 0) + ‖x_star‖
  refine isBounded_iff_forall_norm_le.mpr ⟨C_init + C_tail, ?_⟩; rintro _ ⟨k, rfl⟩
  have hinit_nn : 0 ≤ C_init := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  rcases lt_or_ge k K₀ with hlt | hge
  · linarith [Finset.single_le_sum (f := fun j ↦ ‖Xpath ω j‖) (fun _ _ ↦ norm_nonneg _)
      (Finset.mem_range.mpr hlt), (by positivity : 0 ≤ C_tail)]
  · have hs0 := (hs_mem k (hK₀.trans hge)).1.le
    have htk := one_le_extrapWeight_of_nonneg (α := α) (k := k) fun j hj ↦ hα_nn j (hge.trans hj)
    have hznorm : ‖snagAnchor α (Xpath ω) k - x_star‖ ≤ Real.sqrt (2 * max Mv 0) := by
      have hv_k := (hMv (Set.mem_range_self k)).trans (le_max_left Mv 0)
      have hf0 : 0 ≤ s k * extrapWeight α k ^ 2 * (f (Xpath ω k) - ⨅ z, f z) := by
        positivity [hf.sub_iInf_nonneg (Xpath ω k)]
      rw [← Real.sqrt_sq (norm_nonneg _)]; exact Real.sqrt_le_sqrt (by linarith)
    have hdnorm : ‖(extrapWeight α k - 1) • (Xpath ω k - Xpath ω (k - 1))‖ ≤
        Real.sqrt (2 * max Mw 0) := by
      have hw_k := (hMw (Set.mem_range_self k)).trans (le_max_left Mw 0)
      rw [snagLyapunovW_apply] at hw_k
      have hf0 : 0 ≤ extrapWeight α k ^ 2 * (s k * (f (Xpath ω k) - ⨅ z, f z)) := by
        positivity [hf.sub_iInf_nonneg (Xpath ω k)]
      rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr htk)]
      refine (mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) (norm_nonneg _)).trans ?_
      rw [← Real.sqrt_sq (mul_nonneg (zero_le_one.trans htk) (norm_nonneg _))]
      exact Real.sqrt_le_sqrt (by nlinarith)
    have hx_le : ‖Xpath ω k‖ ≤ C_tail := by
      rw [show Xpath ω k = (snagAnchor α (Xpath ω) k - x_star) -
        (extrapWeight α k - 1) • (Xpath ω k - Xpath ω (k - 1)) + x_star by
          rw [snagAnchor_apply, sub_smul, one_smul]; abel]
      exact ((norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)).trans
        (by dsimp [C_tail]; linarith)
    linarith

private lemma exists_tendsto_of_nonneg_of_summable_max_sub {h : ℕ → ℝ} (h_nn : ∀ k, 0 ≤ h k)
    (h_pos_sum : Summable fun k ↦ max (h (k + 1) - h k) 0) : ∃ l : ℝ, Tendsto h atTop (𝓝 l) := by
  let p : ℕ → ℝ := fun j ↦ max (h (j + 1) - h j) 0; let q : ℕ → ℝ := fun j ↦ max (h j - h (j + 1)) 0
  have hpq : ∀ j, p j - q j = h (j + 1) - h j := fun j ↦ by
    dsimp only [p, q]; rcases le_total (h j) (h (j + 1)) with hle | hge
    · rw [max_eq_left (sub_nonneg.mpr hle), max_eq_right (sub_nonpos.mpr hle), sub_zero]
    · rw [max_eq_right (sub_nonpos.mpr hge), max_eq_left (sub_nonneg.mpr hge), zero_sub, neg_sub]
  have htel : ∀ k, h k = h 0 + (∑ j ∈ Finset.range k, p j) - ∑ j ∈ Finset.range k, q j := fun k ↦ by
    have hs : ∑ j ∈ Finset.range k, p j - ∑ j ∈ Finset.range k, q j = h k - h 0 := by
      rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl fun j _ ↦ hpq j, Finset.sum_range_sub]
    linarith
  have hq_sum : Summable q := summable_of_sum_range_le (fun _ ↦ le_max_right _ _)
    (c := h 0 + ∑' j, p j) fun k ↦ by
      linarith [h_nn k, htel k, h_pos_sum.sum_le_tsum (Finset.range k) fun _ _ ↦ le_max_right _ _]
  exact ⟨h 0 + (∑' j, p j) - ∑' j, q j, ((tendsto_const_nhds.add
    h_pos_sum.hasSum.tendsto_sum_nat).sub hq_sum.hasSum.tendsto_sum_nat).congr fun k ↦
      (htel k).symm⟩

/-- **Thresholded `(SNAG)` weak-convergence engine (`K₀ ≥ 1`)**: on a separable Borel real Hilbert
space, under `α_k ∈ [0, 1]` for `k ≥ K₀`, `0 < ⨅ k : {k // 1 ≤ k}, s k`, `SatisfiesK0From K₀ α`,
`SatisfiesK1PlusFrom K₀ m α`, and `SatisfiesK2PlusFrom K₀ ℱ μ s α e`, `snagGenIter` converges
weakly almost surely to a Borel-measurable `argmin f`-valued random variable. -/
theorem snagGenIter_claim3_from [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {f : H → ℝ} {L : ℝ≥0}
    (hf : IsConvexLSmoothMin f L) {s α : ℕ → ℝ} {e : ℕ → Ω → H} {x₀ x₁ : Ω → H}
    (hx₀_sm : StronglyMeasurable[ℱ 0] x₀) (hx₁_sm : StronglyMeasurable[ℱ 1] x₁)
    (hx₀_L2 : MemLp x₀ 2 μ) (hx₁_L2 : MemLp x₁ 2 μ)
    (hs_mem : ∀ k ≥ 1, s k ∈ Set.Ioc 0 (1 / (L : ℝ))) (hs_anti : AntitoneOn s (Set.Ici 1))
    (hs_inf : 0 < ⨅ k : {k : ℕ // 1 ≤ k}, s k) {K₀ : ℕ} (hK₀ : 1 ≤ K₀)
    (hα_mem : ∀ k ≥ K₀, α k ∈ Set.Icc 0 1) (hk0 : SatisfiesK0From K₀ α)
    {m : ℝ} (hk1p : SatisfiesK1PlusFrom K₀ m α) (hk2p : SatisfiesK2PlusFrom K₀ ℱ μ s α e) :
    ∃ x_inf : Ω → H, Measurable x_inf ∧ (∀ ω, IsMinOn f Set.univ (x_inf ω)) ∧
      ∀ᵐ ω ∂μ, Tendsto
        (fun k ↦ toWeakSpace ℝ H (snagGenIter f s α (fun n ↦ e n ω) (x₀ ω) (x₁ ω) k))
        atTop (𝓝 (toWeakSpace ℝ H (x_inf ω))) := by
  let Xpath := fun ω ↦ snagGenIter f s α (fun n ↦ e n ω) (x₀ ω) (x₁ ω)
  have hα_nn : ∀ k ≥ K₀, 0 ≤ α k := fun k hk ↦ (hα_mem k hk).1
  have hk2 := hk2p.satisfiesK2From
  have hk1 : SatisfiesK1From K₀ α := hk1p.satisfiesK1From fun k hk ↦
    zero_le_one.trans (one_le_extrapWeight_of_nonneg fun j hj ↦ hα_nn j (by omega))
  obtain ⟨hmd, -⟩ := satisfiesK2From_iff.mp hk2
  obtain ⟨he_sm, -, -⟩ := isMartingaleDiffNoise_iff.mp hmd
  have hX_sm := stronglyAdapted_snagGenIter hf s α hx₀_sm hx₁_sm he_sm
  have hX_bdd := snagGenIter_ae_bdd hf hx₀_sm hx₁_sm hx₀_L2 hx₁_L2 hs_mem hs_anti hK₀ hα_nn hk0
    hk1p hk2
  obtain ⟨hsum_sub, hsum_diff, -⟩ :=
    snagGenIter_claim2_from hf hx₀_sm hx₁_sm hx₀_L2 hx₁_L2 hs_mem hs_anti hK₀ hα_nn hk0 hk1p hk2
  have hs_bdd_below : BddBelow (Set.range fun k : {k : ℕ // 1 ≤ k} ↦ s k) :=
    ⟨0, Set.forall_mem_range.mpr fun ⟨k, hk⟩ ↦ (hs_mem k hk).1.le⟩
  have hf_lim : ∀ᵐ ω ∂μ, Tendsto (fun k ↦ f (Xpath ω k)) atTop (𝓝 (⨅ z, f z)) := by
    filter_upwards [hsum_sub] with ω hω
    set s_min := ⨅ k : {k : ℕ // 1 ≤ k}, s k
    have hdom : Summable fun n ↦ s_min * (f (Xpath ω (n + K₀)) - ⨅ z, f z) :=
      Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg hs_inf.le (hf.sub_iInf_nonneg _)) (fun n ↦ by
        have hge := Nat.le_add_left K₀ n; have hge1 : 1 ≤ n + K₀ := hK₀.trans hge
        exact mul_le_mul_of_nonneg_right ((ciInf_le hs_bdd_below ⟨n + K₀, hge1⟩).trans
          (le_mul_of_one_le_right (hs_mem _ hge1).1.le
            (extrapWeight_from_bounds hα_nn hk1 hge).2.1)) (hf.sub_iInf_nonneg _))
        ((summable_nat_add_iff K₀).mpr hω)
    have hsub_sum : Summable fun k ↦ f (Xpath ω k) - ⨅ z, f z := (summable_nat_add_iff K₀).mp
      ((hdom.mul_left s_min⁻¹).congr fun n ↦ inv_mul_cancel_left₀ hs_inf.ne' _)
    simpa only [zero_add, sub_add_cancel] using hsub_sum.tendsto_atTop_zero.add_const (⨅ z, f z)
  have hsum_noise := hk2p.ae_summable_mul_norm fun k hk ↦
    mul_nonneg (hs_mem k (hK₀.trans hk)).1.le
      (zero_le_one.trans (extrapWeight_from_bounds hα_nn hk1 hk).1)
  have hanchor : ∀ x_star ∈ {z : H | IsMinOn f Set.univ z},
      ∀ᵐ ω ∂μ, ∃ l : ℝ, Tendsto (fun k ↦ ‖Xpath ω k - x_star‖) atTop (𝓝 l) := by
    intro x_star hx_star
    filter_upwards [hX_bdd, hsum_diff, hsum_noise] with ω hbddω hdiffω hnoiseω
    obtain ⟨C₀, hC₀⟩ := isBounded_iff_forall_norm_le.mp hbddω
    let η : ℝ := max C₀ 0 + ‖x_star‖; have hη_nn : 0 ≤ η := by positivity
    have hnorm_le_η : ∀ n, ‖Xpath ω n - x_star‖ ≤ η := fun n ↦ (norm_sub_le _ _).trans
      (add_le_add ((hC₀ (Xpath ω n) (Set.mem_range_self n)).trans (le_max_left C₀ 0)) le_rfl)
    let h : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) * ‖Xpath ω k - x_star‖ ^ 2
    let q : ℕ → ℝ := fun n ↦ max (h (n + K₀) - h (n + K₀ - 1)) 0
    let T : ℕ → ℝ := fun n ↦ extrapWeight α (n + K₀)
    let B : ℕ → ℝ := fun n ↦
      2 * (extrapWeight α (n + K₀) * ‖Xpath ω (n + K₀) - Xpath ω (n + K₀ - 1)‖ ^ 2) +
        2 * η * (s (n + K₀) * extrapWeight α (n + K₀) * ‖e (n + K₀) ω‖)
    have hB_sum : Summable B := (((summable_nat_add_iff K₀).mpr hdiffω).mul_left 2).add
      (((summable_nat_add_iff K₀).mpr hnoiseω).mul_left (2 * η))
    have hB_nn : ∀ n, 0 ≤ B n := fun n ↦ by
      dsimp only [B]; have hge := Nat.le_add_left K₀ n
      have hs0 := (hs_mem _ (hK₀.trans hge)).1.le
      have htk := (extrapWeight_from_bounds hα_nn hk1 hge).1; positivity
    have hq_step : ∀ n, q n + (T (n + 1) * q (n + 1) - T n * q n) ≤ B n := fun n ↦ by
      set k := n + K₀; have hk : K₀ ≤ k := Nat.le_add_left K₀ n; have hk1_ge : 1 ≤ k := hK₀.trans hk
      obtain ⟨_, htk1, htk1_le⟩ := extrapWeight_from_bounds hα_nn hk1 hk
      have htp := snag_half_norm_sub_three_point_le hf (s := s) (α := α) (e := fun m ↦ e m ω)
        (x := Xpath ω) hk1_ge (hs_mem k hk1_ge) (hα_mem k hk)
        (snagGenIter_succ_of_one_le hk1_ge) hx_star
      have hq_succ : q (n + 1) = max (h (k + 1) - h k) 0 := by
        dsimp only [q]; rw [show n + 1 + K₀ = k + 1 by omega, Nat.add_sub_cancel]
      have hα_le : α k * (h k - h (k - 1)) ≤ α k * q n :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) (hα_nn k hk)
      have herr_η := mul_le_mul_of_nonneg_left (hnorm_le_η (k + 1))
        (mul_nonneg (hs_mem k hk1_ge).1.le (norm_nonneg (e k ω)))
      have hp_bound : q (n + 1) ≤ α k * q n + ‖Xpath ω k - Xpath ω (k - 1)‖ ^ 2 +
          η * s k * ‖e k ω‖ := by
        rw [hq_succ]; refine max_le (by dsimp only [h] at hα_le ⊢; linarith) ?_
        have hqn_nn : 0 ≤ q n := le_max_right _ _; have hs0 := (hs_mem k hk1_ge).1.le
        have hα0 := hα_nn k hk; positivity
      have hmul_tk1 := mul_le_mul_of_nonneg_left hp_bound (zero_le_one.trans htk1)
      have hα_mul : extrapWeight α (k + 1) * (α k * q n) = (extrapWeight α k - 1) * q n := by
        rw [← mul_assoc, mul_comm (extrapWeight α (k + 1)) (α k), ← extrapWeight_sub_one_eq_mul
          hk1_ge (satisfiesK0_iff.mp hk0.satisfiesK0 (k + 1) (by omega))]
      have h1 : extrapWeight α (k + 1) * ‖Xpath ω k - Xpath ω (k - 1)‖ ^ 2 ≤
          2 * (extrapWeight α k * ‖Xpath ω k - Xpath ω (k - 1)‖ ^ 2) := by
        nlinarith [sq_nonneg ‖Xpath ω k - Xpath ω (k - 1)‖]
      have h2 := mul_le_mul_of_nonneg_right htk1_le
        (mul_nonneg (mul_nonneg hη_nn (hs_mem k hk1_ge).1.le) (norm_nonneg (e k ω)))
      rw [show T (n + 1) = extrapWeight α (k + 1) by dsimp only [T]; rw [Nat.add_right_comm]]
      dsimp only [T, B]; linarith
    have hq_sum : Summable q := summable_of_sum_range_le (fun _ ↦ le_max_right _ _)
      (c := T 0 * q 0 + ∑' n, B n) fun N ↦ by
        have hs := Finset.sum_le_sum fun n (_ : n ∈ Finset.range N) ↦ hq_step n
        rw [Finset.sum_add_distrib, Finset.sum_range_sub (fun n ↦ T n * q n)] at hs
        have hTN_nn := mul_nonneg
          (zero_le_one.trans (extrapWeight_from_bounds hα_nn hk1 (Nat.le_add_left K₀ N)).1)
          (le_max_right _ _ : 0 ≤ q N)
        linarith [hTN_nn, hB_sum.sum_le_tsum (Finset.range N) fun n _ ↦ hB_nn n]
    have hp_sum : Summable fun k ↦ max (h (k + 1) - h k) 0 := (summable_nat_add_iff K₀).mp
      (((summable_nat_add_iff 1).mpr hq_sum).congr fun n ↦ by
        dsimp only [q]; rw [show n + 1 + K₀ = n + K₀ + 1 by omega, Nat.add_sub_cancel])
    obtain ⟨l, hl⟩ := exists_tendsto_of_nonneg_of_summable_max_sub
      (fun k ↦ by dsimp [h]; positivity) hp_sum
    have hsq_lim : Tendsto (fun k ↦ ‖Xpath ω k - x_star‖ ^ 2) atTop (𝓝 (2 * l)) := by
      simpa only [h, show ∀ u : ℝ, 2 * ((1 / 2 : ℝ) * u) = u from fun _ ↦ by ring] using
        hl.const_mul 2
    exact ⟨Real.sqrt (2 * l), (Real.continuous_sqrt.tendsto (2 * l) |>.comp hsq_lim).congr
      fun k ↦ Real.sqrt_sq (norm_nonneg _)⟩
  exact ae_exists_measurable_argmin_tendsto_toWeakSpace hf
    (fun k ↦ ((hX_sm k).mono (ℱ.le k)).measurable) hX_bdd hf_lim hanchor

end ThresholdedEngine

section SnagConvergence

variable {Ω H : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma Ico_one_subset_image_range (k : ℕ) :
    Finset.Ico 1 k ⊆ (Finset.range k).image (fun j ↦ j + 1) := fun i hi ↦ by
  rw [Finset.mem_Ico] at hi
  exact Finset.mem_image.mpr ⟨i - 1, Finset.mem_range.mpr (by omega), by omega⟩

private lemma integral_snagLyapunovV_one_snagIter {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : H → ℝ} {L : ℝ≥0} (hf : IsConvexLSmoothMin f L) (s α : ℕ → ℝ) (e : ℕ → Ω → H)
    {x₀ : Ω → H} (hx₀_L2 : MemLp x₀ 2 μ) :
    ∫ ω, snagLyapunovV f s α (snagIter f s α (fun m ↦ e m ω) (x₀ ω)) 1 ∂μ =
      s 1 * extrapWeight α 1 ^ 2 * ∫ ω, (f (x₀ ω) - ⨅ z, f z) ∂μ +
        (1 / 2 : ℝ) * ∫ ω, Metric.infDist (x₀ ω) {u : H | IsMinOn f Set.univ u} ^ 2 ∂μ := by
  rw [show (fun ω ↦ snagLyapunovV f s α (snagIter f s α (fun m ↦ e m ω) (x₀ ω)) 1) = fun ω ↦
    s 1 * extrapWeight α 1 ^ 2 * (f (x₀ ω) - ⨅ z, f z) +
      (1 / 2 : ℝ) * Metric.infDist (x₀ ω) {u : H | IsMinOn f Set.univ u} ^ 2 by
        ext ω; simp [snagLyapunovV_apply, snagAnchor_apply],
    integral_add ((hf.integrable_sub_iInf_comp hx₀_L2).const_mul _)
      ((hf.integrable_infDist_argmin_sq_comp hx₀_L2).const_mul _),
    integral_const_mul, integral_const_mul]

/-- Almost-sure `O(1 / (s_k t_k^2))` objective rate and mean suboptimality bounds (both finite-sum
in `ℝ` and unconditional infinite-series in `ℝ≥0∞`) for `(SNAG)_{\alpha_k}` (`snagIter`) under
`SatisfiesK0 α`, `SatisfiesK1 α`, and `SatisfiesK2 ℱ μ s α e`. -/
theorem snag_suboptimality_isBigO_and_expectation_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {f : H → ℝ} {L : ℝ≥0} (hf : IsConvexLSmoothMin f L)
    {s α : ℕ → ℝ} {e : ℕ → Ω → H} {x₀ : Ω → H}
    (hx₀_sm : StronglyMeasurable[ℱ 0] x₀) (hx₀_L2 : MemLp x₀ 2 μ)
    (hs_mem : ∀ k ≥ 1, s k ∈ Set.Ioc 0 (1 / (L : ℝ))) (hs_anti : AntitoneOn s (Set.Ici 1))
    (hα_nn : ∀ k ≥ 1, 0 ≤ α k) (hk0 : SatisfiesK0 α) (hk1 : SatisfiesK1 α)
    (hk2 : SatisfiesK2 ℱ μ s α e) :
    let X := fun k ω ↦ snagIter f s α (fun m ↦ e m ω) (x₀ ω) k
    (∀ᵐ ω ∂μ, (fun k ↦ f (X k ω) - ⨅ z, f z) =O[atTop]
        (fun k ↦ 1 / (s k * extrapWeight α k ^ 2))) ∧
      (∀ k ≥ 1, ∫ ω, (f (X k ω) - ⨅ z, f z) ∂μ ≤
        (s 1 * extrapWeight α 1 ^ 2 * ∫ ω, (f (x₀ ω) - ⨅ z, f z) ∂μ +
          (1 / 2 : ℝ) * ∫ ω, Metric.infDist (x₀ ω) {u : H | IsMinOn f Set.univ u} ^ 2 ∂μ +
          4 * ∑ i ∈ Finset.Ico 1 k, s i ^ 2 * extrapWeight α i ^ 2 * ∫ ω, ‖e i ω‖ ^ 2 ∂μ) /
          (s k * extrapWeight α k ^ 2)) ∧
      ∀ k ≥ 1, ∫⁻ ω, ENNReal.ofReal (f (X k ω) - ⨅ z, f z) ∂μ ≤
        (ENNReal.ofReal (s 1 * extrapWeight α 1 ^ 2) *
            ∫⁻ ω, ENNReal.ofReal (f (x₀ ω) - ⨅ z, f z) ∂μ +
          ENNReal.ofReal (1 / 2 : ℝ) *
            ∫⁻ ω, ENNReal.ofReal
              (Metric.infDist (x₀ ω) {u : H | IsMinOn f Set.univ u} ^ 2) ∂μ +
          4 * ∑' i : ℕ, ENNReal.ofReal (s (i + 1) ^ 2 * extrapWeight α (i + 1) ^ 2) *
            ∫⁻ ω, ENNReal.ofReal (‖e (i + 1) ω‖ ^ 2) ∂μ) /
          ENNReal.ofReal (s k * extrapWeight α k ^ 2) := by
  intro X
  obtain ⟨-, hbigO, hexp_gen⟩ := snagGenIter_claim1_from hf hx₀_sm
    (hx₀_sm.mono (ℱ.mono (Nat.zero_le 1))) hx₀_L2 hx₀_L2 hs_mem hs_anti le_rfl hα_nn
    (satisfiesK0From_iff.mpr (satisfiesK0_iff.mp hk0))
    (satisfiesK1From_iff.mpr (satisfiesK1_iff.mp hk1)) (hk2.satisfiesK2From 1)
  have hX_eq : ∀ k ω, X k ω = snagGenIter f s α (fun m ↦ e m ω) (x₀ ω) (x₀ ω) k :=
    fun k ω ↦ congrFun (snagIter_def f s α (fun m ↦ e m ω) (x₀ ω)) k
  have hexp_mul : ∀ k ≥ 1, s k * extrapWeight α k ^ 2 * ∫ ω, (f (X k ω) - ⨅ z, f z) ∂μ ≤
      s 1 * extrapWeight α 1 ^ 2 * ∫ ω, (f (x₀ ω) - ⨅ z, f z) ∂μ +
        (1 / 2 : ℝ) * ∫ ω, Metric.infDist (x₀ ω) {u : H | IsMinOn f Set.univ u} ^ 2 ∂μ +
        4 * ∑ i ∈ Finset.Ico 1 k, s i ^ 2 * extrapWeight α i ^ 2 * ∫ ω, ‖e i ω‖ ^ 2 ∂μ := by
    intro k hk; have hgen := hexp_gen k hk; simp_rw [← hX_eq] at hgen
    linarith [integral_snagLyapunovV_one_snagIter hf s α e hx₀_L2]
  have hden_pos : ∀ k ≥ 1, 0 < s k * extrapWeight α k ^ 2 := fun k hk ↦ mul_pos (hs_mem k hk).1
    (pow_pos (zero_lt_one.trans_le
      (one_le_extrapWeight_of_nonneg fun j hj ↦ hα_nn j (hk.trans hj))) 2)
  refine ⟨by simpa only [← hX_eq] using hbigO,
    fun k hk ↦ (le_div_iff₀ (hden_pos k hk)).mpr (by rw [mul_comm]; exact hexp_mul k hk),
    fun k hk ↦ ?_⟩
  obtain ⟨hmd, -⟩ := satisfiesK2_iff.mp hk2
  obtain ⟨_, he_L2, -⟩ := isMartingaleDiffNoise_iff.mp hmd
  have hX_L2 : MemLp (fun ω ↦ X k ω) 2 μ := by
    simp_rw [hX_eq]; exact memLp_snagGenIter hf s α hx₀_L2 hx₀_L2 he_L2 k
  have hterm_nn : ∀ i, 0 ≤ s i ^ 2 * extrapWeight α i ^ 2 * ∫ ω, ‖e i ω‖ ^ 2 ∂μ := fun i ↦
    mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)
  have hofReal := (ENNReal.ofReal_le_ofReal (hexp_mul k hk)).trans
    (ENNReal.ofReal_add_le.trans (add_le_add ENNReal.ofReal_add_le le_rfl))
  rw [ENNReal.ofReal_mul (hden_pos k hk).le, ofReal_integral_eq_lintegral_ofReal
      (hf.integrable_sub_iInf_comp hX_L2) (ae_of_all _ fun _ ↦ hf.sub_iInf_nonneg _),
    ENNReal.ofReal_mul (hden_pos 1 le_rfl).le, ofReal_integral_eq_lintegral_ofReal
      (hf.integrable_sub_iInf_comp hx₀_L2) (ae_of_all _ fun _ ↦ hf.sub_iInf_nonneg _),
    ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 1 / 2), ofReal_integral_eq_lintegral_ofReal
      (hf.integrable_infDist_argmin_sq_comp hx₀_L2) (ae_of_all _ fun _ ↦ sq_nonneg _),
    ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 4), show ENNReal.ofReal 4 = 4 by norm_num,
    ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hterm_nn i] at hofReal
  let g_enn : ℕ → ℝ≥0∞ := fun i ↦
    ENNReal.ofReal (s i ^ 2 * extrapWeight α i ^ 2) * ∫⁻ ω, ENNReal.ofReal (‖e i ω‖ ^ 2) ∂μ
  rw [Finset.sum_congr rfl (g := g_enn) fun i _ ↦ by
    rw [ENNReal.ofReal_mul (by positivity), ofReal_integral_eq_lintegral_ofReal
      ((he_L2 i).integrable_norm_pow (by norm_num)) (ae_of_all _ fun _ ↦ sq_nonneg _)]] at hofReal
  have hsum_le_tsum : ∑ i ∈ Finset.Ico 1 k, g_enn i ≤ ∑' j : ℕ, g_enn (j + 1) :=
    (Finset.sum_le_sum_of_subset (Ico_one_subset_image_range k)).trans
      ((Finset.sum_image fun _ _ _ _ h ↦ by omega).trans_le (sum_le_tsum (Finset.range k)))
  rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr (hden_pos k hk)).ne')
    (Or.inl ENNReal.ofReal_ne_top), mul_comm]
  exact hofReal.trans (by gcongr)

/-- Companion `ℝ`-valued infinite-series expectation bound for `(SNAG)_{\alpha_k}` (`snagIter`)
when `∑_{i=1}^∞ s_i^2 t_i^2 E[‖e_i‖^2] < ∞`. -/
theorem snag_expectation_le_tsum {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {f : H → ℝ} {L : ℝ≥0} (hf : IsConvexLSmoothMin f L) {s α : ℕ → ℝ} {e : ℕ → Ω → H}
    {x₀ : Ω → H} (hx₀_sm : StronglyMeasurable[ℱ 0] x₀) (hx₀_L2 : MemLp x₀ 2 μ)
    (hs_mem : ∀ k ≥ 1, s k ∈ Set.Ioc 0 (1 / (L : ℝ))) (hs_anti : AntitoneOn s (Set.Ici 1))
    (hα_nn : ∀ k ≥ 1, 0 ≤ α k) (hk0 : SatisfiesK0 α) (hk1 : SatisfiesK1 α)
    (hk2 : SatisfiesK2 ℱ μ s α e)
    (hsum_var : Summable fun i : ℕ ↦
      s (i + 1) ^ 2 * extrapWeight α (i + 1) ^ 2 * ∫ ω, ‖e (i + 1) ω‖ ^ 2 ∂μ)
    {k : ℕ} (hk : 1 ≤ k) :
    ∫ ω, (f (snagIter f s α (fun m ↦ e m ω) (x₀ ω) k) - ⨅ z, f z) ∂μ ≤
      (s 1 * extrapWeight α 1 ^ 2 * ∫ ω, (f (x₀ ω) - ⨅ z, f z) ∂μ +
        (1 / 2 : ℝ) * ∫ ω, Metric.infDist (x₀ ω) {u : H | IsMinOn f Set.univ u} ^ 2 ∂μ +
        4 * ∑' i : ℕ,
          s (i + 1) ^ 2 * extrapWeight α (i + 1) ^ 2 * ∫ ω, ‖e (i + 1) ω‖ ^ 2 ∂μ) /
        (s k * extrapWeight α k ^ 2) := by
  have hfin := (snag_suboptimality_isBigO_and_expectation_le hf hx₀_sm hx₀_L2 hs_mem hs_anti
    hα_nn hk0 hk1 hk2).2.1 k hk
  have hden_pos : 0 < s k * extrapWeight α k ^ 2 := mul_pos (hs_mem k hk).1
    (pow_pos (zero_lt_one.trans_le
      (one_le_extrapWeight_of_nonneg fun j hj ↦ hα_nn j (hk.trans hj))) 2)
  let g : ℕ → ℝ := fun i ↦ s i ^ 2 * extrapWeight α i ^ 2 * ∫ ω, ‖e i ω‖ ^ 2 ∂μ
  have hg_nn : ∀ i, 0 ≤ g i :=
    fun i ↦ mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)
  have hsum_le : ∑ i ∈ Finset.Ico 1 k, g i ≤ ∑' j : ℕ, g (j + 1) :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Ico_one_subset_image_range k) fun i _ _ ↦ hg_nn i).trans
      ((Finset.sum_image fun _ _ _ _ h ↦ by omega).trans_le
        (hsum_var.sum_le_tsum (Finset.range k) fun j _ ↦ hg_nn (j + 1)))
  exact hfin.trans (div_le_div_of_nonneg_right (by dsimp [g] at hsum_le; linarith) hden_pos.le)

/-- Almost-sure summability of `s_k t_{k+1} (f(x_k) - ⨅ z, f z)` and `t_k ‖x_k - x_{k-1}‖^2`,
together with `o(1 / (s_k t_k^2))` and `o(1 / t_k)` decay under `¬ Summable (t_{k+1} / t_k^2)`,
for `(SNAG)_{\alpha_k}` (`snagIter`) under `SatisfiesK0 α`, `SatisfiesK1Plus m α`, and
`SatisfiesK2 ℱ μ s α e`. -/
theorem snag_summable_and_isLittleO {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {f : H → ℝ} {L : ℝ≥0} (hf : IsConvexLSmoothMin f L) {s α : ℕ → ℝ} {e : ℕ → Ω → H}
    {x₀ : Ω → H} (hx₀_sm : StronglyMeasurable[ℱ 0] x₀) (hx₀_L2 : MemLp x₀ 2 μ)
    (hs_mem : ∀ k ≥ 1, s k ∈ Set.Ioc 0 (1 / (L : ℝ))) (hs_anti : AntitoneOn s (Set.Ici 1))
    (hα_nn : ∀ k ≥ 1, 0 ≤ α k) (hk0 : SatisfiesK0 α) {m : ℝ} (hk1p : SatisfiesK1Plus m α)
    (hk2 : SatisfiesK2 ℱ μ s α e) :
    let X := fun k ω ↦ snagIter f s α (fun n ↦ e n ω) (x₀ ω) k
    (∀ᵐ ω ∂μ, Summable fun k ↦ s k * extrapWeight α (k + 1) * (f (X k ω) - ⨅ z, f z)) ∧
      (∀ᵐ ω ∂μ, Summable fun k ↦ extrapWeight α k * ‖X k ω - X (k - 1) ω‖ ^ 2) ∧
      (¬ Summable (fun k ↦ extrapWeight α (k + 1) / extrapWeight α k ^ 2) →
        (∀ᵐ ω ∂μ, (fun k ↦ f (X k ω) - ⨅ z, f z) =o[atTop]
          (fun k ↦ 1 / (s k * extrapWeight α k ^ 2))) ∧
          (∀ᵐ ω ∂μ, (fun k ↦ ‖X k ω - X (k - 1) ω‖) =o[atTop]
            (fun k ↦ 1 / extrapWeight α k))) := by
  intro X
  obtain ⟨hs1, hs2, -, ho⟩ := snagGenIter_claim2_from hf hx₀_sm
    (hx₀_sm.mono (ℱ.mono (Nat.zero_le 1))) hx₀_L2 hx₀_L2 hs_mem hs_anti le_rfl hα_nn
    (satisfiesK0From_iff.mpr (satisfiesK0_iff.mp hk0))
    (satisfiesK1PlusFrom_iff.mpr (satisfiesK1Plus_iff.mp hk1p)) (hk2.satisfiesK2From 1)
  have hX_eq : ∀ k ω, X k ω = snagGenIter f s α (fun n ↦ e n ω) (x₀ ω) (x₀ ω) k :=
    fun k ω ↦ congrFun (snagIter_def f s α (fun n ↦ e n ω) (x₀ ω)) k
  simp_rw [← hX_eq] at hs1 hs2 ho; exact ⟨hs1, hs2, ho⟩

/-- Almost-sure weak convergence of `(SNAG)_{\alpha_k}` (`snagIter`) to a Borel-measurable
`argmin f`-valued random variable on a separable Borel real Hilbert space under `α_k ∈ [0, 1]`,
`0 < ⨅ k : {k // 1 ≤ k}, s k`, `SatisfiesK0 α`, `SatisfiesK1Plus m α`, and
`SatisfiesK2Plus ℱ μ s α e`. -/
theorem snag_ae_tendsto_toWeakSpace [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {f : H → ℝ} {L : ℝ≥0}
    (hf : IsConvexLSmoothMin f L) {s α : ℕ → ℝ} {e : ℕ → Ω → H} {x₀ : Ω → H}
    (hx₀_sm : StronglyMeasurable[ℱ 0] x₀) (hx₀_L2 : MemLp x₀ 2 μ)
    (hs_mem : ∀ k ≥ 1, s k ∈ Set.Ioc 0 (1 / (L : ℝ))) (hs_anti : AntitoneOn s (Set.Ici 1))
    (hs_inf : 0 < ⨅ k : {k : ℕ // 1 ≤ k}, s k) (hα_mem : ∀ k ≥ 1, α k ∈ Set.Icc 0 1)
    (hk0 : SatisfiesK0 α) {m : ℝ} (hk1p : SatisfiesK1Plus m α)
    (hk2p : SatisfiesK2Plus ℱ μ s α e) :
    ∃ x_inf : Ω → H, Measurable x_inf ∧ (∀ ω, IsMinOn f Set.univ (x_inf ω)) ∧
      ∀ᵐ ω ∂μ, Tendsto
        (fun k ↦ toWeakSpace ℝ H (snagIter f s α (fun n ↦ e n ω) (x₀ ω) k))
        atTop (𝓝 (toWeakSpace ℝ H (x_inf ω))) := by
  obtain ⟨x_inf, hmeas, hmin, hlim⟩ := snagGenIter_claim3_from hf hx₀_sm
    (hx₀_sm.mono (ℱ.mono (Nat.zero_le 1))) hx₀_L2 hx₀_L2 hs_mem hs_anti hs_inf le_rfl hα_mem
    (satisfiesK0From_iff.mpr (satisfiesK0_iff.mp hk0))
    (satisfiesK1PlusFrom_iff.mpr (satisfiesK1Plus_iff.mp hk1p)) (hk2p.satisfiesK2PlusFrom 1)
  refine ⟨x_inf, hmeas, hmin, ?_⟩
  filter_upwards [hlim] with ω hω using hω.congr fun k ↦ by rw [← snagIter_def]

end SnagConvergence

end Papers.arxiv_2403_04860
