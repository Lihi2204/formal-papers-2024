module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youngsik Hwang, Dong-Young Lim, "Dual Cone
   Gradient Descent for Training Physics-Informed Neural Networks", arXiv:2409.18426 (v2),
   https://arxiv.org/abs/2409.18426. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.FirstOrder.Adam
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.ClusterPt
public import Papers.arxiv_2409_18426.DualCone

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import TauCeti.Analysis.Calculus.Gradient

/-!
# Nonconvex Convergence Analysis and Algorithms for Dual Cone Gradient Descent

Nonconvex convergence theory, step-descent estimates, condition verification for Projection,
Average, and Center directions, and algorithmic rollouts (Base, Projection, Average, Center,
DCGD-Adam, and DCGD with loss balancing) over complete inner product spaces and
`EuclideanSpace ℝ ι`.

## Main declarations

- Smoothness & descent: `hasLipschitzGrad_of_lipschitz_grad`,
  `dcgd_one_step_descent_of_cond_one`, `dcgd_one_step_descent_of_cond_one_two`.
- General convergence: `dcgd_weighted_sum_sq_varying`, `dcgd_ergodic_rate_varying_bound`,
  `dcgd_ergodic_rate`, `dcgd_convergence_nonconvex`, `dcgd_summable_dir_sq_of_cond_one`,
  `dcgd_tendsto_dir_norm_zero_of_cond_one`, `dcgd_summable_grad_sq`,
  `dcgd_tendsto_grad_norm_zero`, `clusterPt_isParetoStationary_of_tendsto_grad_add_zero`,
  `dcgd_clusterPt_isParetoStationary`.
- Condition verification & corollaries: `two_mul_inner_add_sub_norm_sq_dcgdProjDir`,
  `two_mul_inner_add_sub_norm_sq_dcgdAvgDir`, `two_mul_inner_add_sub_norm_sq_dcgdCenterDir`,
  `norm_perpProj_eq_norm_mul_sin_angle`, `inner_perpProj_add_nonneg_of_inner_neg`,
  `norm_dcgdCenterDir_eq`, `norm_dcgdProjDir_ge`, `norm_dcgdAvgDir_ge`, `norm_dcgdCenterDir_ge`,
  `dcgdProj_summable_dir_sq`, `dcgdAvg_summable_dir_sq`, `dcgdCenter_summable_dir_sq`,
  `dcgdProj_convergence_nonconvex`, `dcgdAvg_convergence_nonconvex`,
  `dcgdCenter_convergence_nonconvex`, `dcgdProj_clusterPt_isParetoStationary`,
  `dcgdAvg_clusterPt_isParetoStationary`, `dcgdCenter_clusterPt_isParetoStationary`.
- Rollouts & erratum: `dcgdBaseRollout`, `IsDCGDStopCond`, `dcgdStoppedDir`,
  `dcgdStoppedRollout`, `dcgdProjRollout`, `dcgdAvgRollout`, `dcgdCenterRollout`,
  `dcgdAdamGrad`, `dcgdAdamRollout`, `dualCone_gradRayCone_smul_eq`,
  `dcgdLossBalancingRollout`, `exists_counterexample_paper_thm_4_5`,
  `exists_dcgd_convergence_and_adam_witness`.

## Source correspondence

Anchored to `main_neurips.tex` (arXiv:2409.18426v2):
Sec. 4.1, Sec. 4.2,
Sec. 4.3, App. A, and App. E.

## Formalization Notes

- `\label{thm:convergence_nonconvex}` (`\label{eq:4}`, Sec. 4.2 / App. A): reversed Cauchy-Schwarz
  yields `2 (L(θ_0) - L(θ^*)) / (λ M (T + 1))`, which fails (`exists_counterexample_paper_thm_4_5`);
  Conditions (i)--(ii) give `4 (L(θ_0) - inf L) / (λ M^2 (T + 1))`, changing App. A's decaying
  `α_t = O(t^{-γ})` remark from `O(T^{-(1-γ)})` (`γ < 1`) to `O(T^{-(1-2γ)})` (`γ < 1/2`).
- App. A: writes `c_1=0, c_2=0` for `c_1=0, c_2=1`, drops `2`
  on the RHS of `2 ∇_t L_{‖ L_r^⊥} - ∇ L`, writes `ψ_t = φ_t - π/2` instead of `≤`, allows
  `α ≥ 0` (`M = 0` at `α = 0`), and writes `|cos(φ_t) - π| < α` (never met for `α < π - 1`);
  `\label{alg:DCGD_base}` writes `G_t^*`, `\label{alg:proj}` swaps `∉ K^*` / `∈ K^*` and omits the
  update line, and `\label{thm:convergence_nonconvex}` writes `θ^* := inf L(θ)` and omits `0 < λ`.
-/

@[expose] public section

namespace Papers.arxiv_2409_18426

open Filter Topology
open scoped RealInnerProductSpace Gradient

/-! ### Smoothness bridge and one-step descent -/

section SmoothnessAndDescent

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Global differentiability with an `L_smooth`-Lipschitz gradient yields `HasLipschitzGrad`. -/
theorem hasLipschitzGrad_of_lipschitz_grad {L_smooth : ℝ} {f : E → ℝ} (hL : 0 ≤ L_smooth)
    (hf : Differentiable ℝ f) (hlip : ∀ x y : E, ‖∇ f x - ∇ f y‖ ≤ L_smooth * ‖x - y‖) :
    TauCeti.HasLipschitzGrad L_smooth f (∇ f) :=
  TauCeti.hasLipschitzGrad_iff.mpr ⟨hL, fun x ↦ (hf x).hasGradientAt.hasFDerivAt, hlip⟩

/-- One-step quadratic descent under Condition (i): `0 ≤ 2 * ⟪∇ L θ, gDual⟫ - ‖gDual‖ ^ 2`. -/
theorem dcgd_one_step_descent_of_cond_one {L_smooth lam : ℝ} {L : E → ℝ} {θ gDual : E}
    (hsmooth : TauCeti.HasLipschitzGrad L_smooth L (∇ L)) (hL : 0 < L_smooth)
    (hlam_pos : 0 < lam) (hlam_le : lam ≤ 1 / (2 * L_smooth))
    (hcond1 : 0 ≤ 2 * ⟪∇ L θ, gDual⟫ - ‖gDual‖ ^ 2) :
    L (θ - lam • gDual) - L θ ≤ -(lam / 2) * ⟪∇ L θ, gDual⟫ ∧
      L (θ - lam • gDual) - L θ ≤ -(lam / 4) * ‖gDual‖ ^ 2 := by
  have hquad := hsmooth.apply_le_add_inner_add_div_norm_sq θ (θ - lam • gDual)
  have hsub : θ - lam • gDual - θ = -(lam • gDual) := by abel
  rw [hsub, inner_neg_right, real_inner_smul_right, norm_neg, norm_smul, Real.norm_eq_abs,
    abs_of_pos hlam_pos, mul_pow] at hquad
  have h2L : lam * (2 * L_smooth) ≤ 1 := (le_div_iff₀ (by positivity)).mp hlam_le
  have hstep_sq : L_smooth / 2 * (lam ^ 2 * ‖gDual‖ ^ 2) ≤ (lam / 4) * ‖gDual‖ ^ 2 := by
    have hcoeff : L_smooth / 2 * lam ^ 2 ≤ lam / 4 := by nlinarith [hlam_pos]
    simpa [mul_assoc] using mul_le_mul_of_nonneg_right hcoeff (sq_nonneg ‖gDual‖)
  have hbase : L (θ - lam • gDual) - L θ ≤ -lam * ⟪∇ L θ, gDual⟫ + (lam / 4) * ‖gDual‖ ^ 2 := by
    linarith
  constructor <;> nlinarith [hlam_pos, hcond1]

/-- One-step quadratic descent combining Conditions (i) and (ii). -/
theorem dcgd_one_step_descent_of_cond_one_two {L_smooth lam M : ℝ} {L : E → ℝ} {θ gDual : E}
    (hsmooth : TauCeti.HasLipschitzGrad L_smooth L (∇ L)) (hL : 0 < L_smooth)
    (hlam_pos : 0 < lam) (hlam_le : lam ≤ 1 / (2 * L_smooth)) (hM : 0 ≤ M)
    (hcond1 : 0 ≤ 2 * ⟪∇ L θ, gDual⟫ - ‖gDual‖ ^ 2) (hcond2 : M * ‖∇ L θ‖ ≤ ‖gDual‖) :
    L (θ - lam • gDual) - L θ ≤ -(lam * M ^ 2 / 4) * ‖∇ L θ‖ ^ 2 := by
  have hdesc := (dcgd_one_step_descent_of_cond_one hsmooth hL hlam_pos hlam_le hcond1).2
  have hnorm_sq : (M * ‖∇ L θ‖) ^ 2 ≤ ‖gDual‖ ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hM (norm_nonneg _)) hcond2 2
  nlinarith [hlam_pos, hnorm_sq]

end SmoothnessAndDescent

/-! ### General nonconvex convergence -/

section GeneralConvergence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] in
private lemma telescoping_sum_le_sub_inf {L : E → ℝ} {f : ℕ → ℝ} {θ : ℕ → E} {lam : ℝ} {n : ℕ}
    (hlam_pos : 0 < lam) (hbdd : BddBelow (Set.range L))
    (hterm : ∀ t < n, (lam / 4) * f t ≤ L (θ t) - L (θ (t + 1))) :
    ∑ t ∈ Finset.range n, f t ≤ 4 * (L (θ 0) - ⨅ x, L x) / lam := by
  have hsum : (lam / 4) * ∑ t ∈ Finset.range n, f t ≤ L (θ 0) - L (θ n) := by
    rw [Finset.mul_sum]
    calc ∑ t ∈ Finset.range n, (lam / 4) * f t
        ≤ ∑ t ∈ Finset.range n, (L (θ t) - L (θ (t + 1))) :=
          Finset.sum_le_sum fun t ht ↦ hterm t (Finset.mem_range.mp ht)
      _ = L (θ 0) - L (θ n) := by simpa using Finset.sum_range_sub' (fun t ↦ L (θ t)) n
  have hinf : ⨅ x, L x ≤ L (θ n) := ciInf_le hbdd (θ n)
  rw [le_div_iff₀ hlam_pos]; nlinarith [hsum, hinf]

/-- Telescoping descent sum bound with time-varying lower-bound sequence `M_seq : ℕ → ℝ`. -/
theorem dcgd_weighted_sum_sq_varying {L_r L_b : E → ℝ} {θ gDual : ℕ → E} {M_seq : ℕ → ℝ}
    {L_smooth lam : ℝ} {T : ℕ} (hr : Differentiable ℝ L_r) (hb : Differentiable ℝ L_b)
    (hL : 0 < L_smooth) (hlip : ∀ x y, ‖∇ (L_r + L_b) x - ∇ (L_r + L_b) y‖ ≤ L_smooth * ‖x - y‖)
    (hlam_pos : 0 < lam) (hlam_le : lam ≤ 1 / (2 * L_smooth))
    (hbdd : BddBelow (Set.range (L_r + L_b))) (hstep : ∀ t ≤ T, θ (t + 1) = θ t - lam • gDual t)
    (hcond1 : ∀ t ≤ T, 0 ≤ 2 * ⟪∇ (L_r + L_b) (θ t), gDual t⟫ - ‖gDual t‖ ^ 2)
    (hM : ∀ t ≤ T, 0 ≤ M_seq t) (hcond2 : ∀ t ≤ T, M_seq t * ‖∇ (L_r + L_b) (θ t)‖ ≤ ‖gDual t‖) :
    ∑ t ∈ Finset.range (T + 1), (M_seq t) ^ 2 * ‖∇ (L_r + L_b) (θ t)‖ ^ 2 ≤
      4 * ((L_r + L_b) (θ 0) - ⨅ x, (L_r + L_b) x) / lam := by
  have hsmooth := hasLipschitzGrad_of_lipschitz_grad hL.le (hr.add hb) hlip
  refine telescoping_sum_le_sub_inf hlam_pos hbdd fun t ht ↦ ?_
  have htT : t ≤ T := Nat.lt_succ_iff.mp ht
  have hdesc := dcgd_one_step_descent_of_cond_one_two hsmooth hL hlam_pos hlam_le
    (hM t htT) (hcond1 t htT) (hcond2 t htT)
  rw [← hstep t htT] at hdesc; linarith

/-- Time-varying ergodic convergence rate when `0 < M_min ≤ M_seq t` for all `t ≤ T`. -/
theorem dcgd_ergodic_rate_varying_bound {L_r L_b : E → ℝ} {θ gDual : ℕ → E} {M_seq : ℕ → ℝ}
    {L_smooth lam M_min : ℝ} {T : ℕ} (hr : Differentiable ℝ L_r) (hb : Differentiable ℝ L_b)
    (hL : 0 < L_smooth) (hlip : ∀ x y, ‖∇ (L_r + L_b) x - ∇ (L_r + L_b) y‖ ≤ L_smooth * ‖x - y‖)
    (hlam_pos : 0 < lam) (hlam_le : lam ≤ 1 / (2 * L_smooth)) (hM_pos : 0 < M_min)
    (hbdd : BddBelow (Set.range (L_r + L_b))) (hstep : ∀ t ≤ T, θ (t + 1) = θ t - lam • gDual t)
    (hcond1 : ∀ t ≤ T, 0 ≤ 2 * ⟪∇ (L_r + L_b) (θ t), gDual t⟫ - ‖gDual t‖ ^ 2)
    (hM_min : ∀ t ≤ T, M_min ≤ M_seq t)
    (hcond2 : ∀ t ≤ T, M_seq t * ‖∇ (L_r + L_b) (θ t)‖ ≤ ‖gDual t‖) :
    ((T + 1 : ℝ)⁻¹) * ∑ t ∈ Finset.range (T + 1), ‖∇ (L_r + L_b) (θ t)‖ ^ 2 ≤
      4 * ((L_r + L_b) (θ 0) - ⨅ x, (L_r + L_b) x) / (lam * M_min ^ 2 * (T + 1)) := by
  have hw := dcgd_weighted_sum_sq_varying hr hb hL hlip hlam_pos hlam_le hbdd hstep hcond1
    (fun t ht ↦ hM_pos.le.trans (hM_min t ht)) hcond2
  have hsum_le : M_min ^ 2 * ∑ t ∈ Finset.range (T + 1), ‖∇ (L_r + L_b) (θ t)‖ ^ 2 ≤
      ∑ t ∈ Finset.range (T + 1), (M_seq t) ^ 2 * ‖∇ (L_r + L_b) (θ t)‖ ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun t ht ↦ mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hM_pos.le (hM_min t (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht))) 2)
      (sq_nonneg _)
  have hT : (0 : ℝ) < (T : ℝ) + 1 := by positivity
  have hden : 0 < lam * M_min ^ 2 * ((T : ℝ) + 1) := by positivity
  rw [inv_mul_eq_div, div_le_div_iff₀ hT hden]
  have hbound : (M_min ^ 2 * ∑ t ∈ Finset.range (T + 1), ‖∇ (L_r + L_b) (θ t)‖ ^ 2) * lam ≤
      4 * ((L_r + L_b) (θ 0) - ⨅ x, (L_r + L_b) x) := (le_div_iff₀ hlam_pos).mp (hsum_le.trans hw)
  nlinarith [hT, hbound]

/-- Repaired ergodic `O(1 / (λ M^2 T))` gradient-norm convergence rate for constant `M > 0`. -/
theorem dcgd_ergodic_rate {L_r L_b : E → ℝ} {θ gDual : ℕ → E} {L_smooth lam M : ℝ} {T : ℕ}
    (hr : Differentiable ℝ L_r) (hb : Differentiable ℝ L_b) (hL : 0 < L_smooth)
    (hlip : ∀ x y, ‖∇ (L_r + L_b) x - ∇ (L_r + L_b) y‖ ≤ L_smooth * ‖x - y‖)
    (hlam_pos : 0 < lam) (hlam_le : lam ≤ 1 / (2 * L_smooth)) (hM : 0 < M)
    (hbdd : BddBelow (Set.range (L_r + L_b))) (hstep : ∀ t ≤ T, θ (t + 1) = θ t - lam • gDual t)
    (hcond1 : ∀ t ≤ T, 0 ≤ 2 * ⟪∇ (L_r + L_b) (θ t), gDual t⟫ - ‖gDual t‖ ^ 2)
    (hcond2 : ∀ t ≤ T, M * ‖∇ (L_r + L_b) (θ t)‖ ≤ ‖gDual t‖) :
    ((T + 1 : ℝ)⁻¹) * ∑ t ∈ Finset.range (T + 1), ‖∇ (L_r + L_b) (θ t)‖ ^ 2 ≤
      4 * ((L_r + L_b) (θ 0) - ⨅ x, (L_r + L_b) x) / (lam * M ^ 2 * (T + 1)) :=
  dcgd_ergodic_rate_varying_bound hr hb hL hlip hlam_pos hlam_le hM hbdd hstep hcond1
    (fun _ _ ↦ le_rfl) hcond2

/-- Finite-horizon convergence dichotomy for nonconvex DCGD. -/
theorem dcgd_convergence_nonconvex {L_r L_b : E → ℝ} {θ gDual : ℕ → E} {L_smooth lam M : ℝ}
    {T : ℕ} (hr : Differentiable ℝ L_r) (hb : Differentiable ℝ L_b) (hL : 0 < L_smooth)
    (hlip : ∀ x y, ‖∇ (L_r + L_b) x - ∇ (L_r + L_b) y‖ ≤ L_smooth * ‖x - y‖)
    (hlam_pos : 0 < lam) (hlam_le : lam ≤ 1 / (2 * L_smooth)) (hM : 0 < M)
    (hbdd : BddBelow (Set.range (L_r + L_b)))
    (hstep : ∀ t ≤ T, IsParetoStationary L_r L_b (θ t) ∨ (θ (t + 1) = θ t - lam • gDual t ∧
      0 ≤ 2 * ⟪∇ (L_r + L_b) (θ t), gDual t⟫ - ‖gDual t‖ ^ 2 ∧
      M * ‖∇ (L_r + L_b) (θ t)‖ ≤ ‖gDual t‖)) :
    (∃ t ≤ T, IsParetoStationary L_r L_b (θ t)) ∨
      ((T + 1 : ℝ)⁻¹) * ∑ t ∈ Finset.range (T + 1), ‖∇ (L_r + L_b) (θ t)‖ ^ 2 ≤
        4 * ((L_r + L_b) (θ 0) - ⨅ x, (L_r + L_b) x) / (lam * M ^ 2 * (T + 1)) := by
  by_cases hps : ∃ t ≤ T, IsParetoStationary L_r L_b (θ t)
  · exact Or.inl hps
  · have hall : ∀ t ≤ T, θ (t + 1) = θ t - lam • gDual t ∧
        0 ≤ 2 * ⟪∇ (L_r + L_b) (θ t), gDual t⟫ - ‖gDual t‖ ^ 2 ∧
        M * ‖∇ (L_r + L_b) (θ t)‖ ≤ ‖gDual t‖ :=
      fun t ht ↦ (hstep t ht).resolve_left fun hs ↦ hps ⟨t, ht, hs⟩
    exact Or.inr (dcgd_ergodic_rate hr hb hL hlip hlam_pos hlam_le hM hbdd
      (fun t ht ↦ (hall t ht).1) (fun t ht ↦ (hall t ht).2.1) (fun t ht ↦ (hall t ht).2.2))

/-- Unconditional summability of `‖gDual t‖ ^ 2` under Condition (i) alone. -/
theorem dcgd_summable_dir_sq_of_cond_one {L : E → ℝ} {θ gDual : ℕ → E} {L_smooth lam : ℝ}
    (hL : 0 < L_smooth) (hd : Differentiable ℝ L)
    (hlip : ∀ x y, ‖∇ L x - ∇ L y‖ ≤ L_smooth * ‖x - y‖) (hlam_pos : 0 < lam)
    (hlam_le : lam ≤ 1 / (2 * L_smooth)) (hbdd : BddBelow (Set.range L))
    (hstep : ∀ t : ℕ, θ (t + 1) = θ t - lam • gDual t)
    (hcond1 : ∀ t : ℕ, 0 ≤ 2 * ⟪∇ L (θ t), gDual t⟫ - ‖gDual t‖ ^ 2) :
    Summable (fun t ↦ ‖gDual t‖ ^ 2) := by
  have hsmooth := hasLipschitzGrad_of_lipschitz_grad hL.le hd hlip
  refine summable_of_sum_range_le (fun _ ↦ sq_nonneg _)
    (c := 4 * (L (θ 0) - ⨅ x, L x) / lam) fun n ↦ telescoping_sum_le_sub_inf hlam_pos hbdd ?_
  intro t _
  have hdesc := (dcgd_one_step_descent_of_cond_one hsmooth hL hlam_pos hlam_le (hcond1 t)).2
  rw [← hstep t] at hdesc; linarith

private lemma tendsto_norm_zero_of_summable_sq {α : Type*} [NormedAddCommGroup α] {u : ℕ → α}
    (hs : Summable (fun t ↦ ‖u t‖ ^ 2)) : Tendsto (fun t ↦ ‖u t‖) atTop (𝓝 0) := by
  have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hs.tendsto_atTop_zero
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt

/-- Unconditional convergence `‖gDual t‖ → 0` under Condition (i) alone. -/
theorem dcgd_tendsto_dir_norm_zero_of_cond_one {L : E → ℝ} {θ gDual : ℕ → E} {L_smooth lam : ℝ}
    (hL : 0 < L_smooth) (hd : Differentiable ℝ L)
    (hlip : ∀ x y, ‖∇ L x - ∇ L y‖ ≤ L_smooth * ‖x - y‖) (hlam_pos : 0 < lam)
    (hlam_le : lam ≤ 1 / (2 * L_smooth)) (hbdd : BddBelow (Set.range L))
    (hstep : ∀ t : ℕ, θ (t + 1) = θ t - lam • gDual t)
    (hcond1 : ∀ t : ℕ, 0 ≤ 2 * ⟪∇ L (θ t), gDual t⟫ - ‖gDual t‖ ^ 2) :
    Tendsto (fun t ↦ ‖gDual t‖) atTop (𝓝 0) :=
  tendsto_norm_zero_of_summable_sq
    (dcgd_summable_dir_sq_of_cond_one hL hd hlip hlam_pos hlam_le hbdd hstep hcond1)

/-- Summability of squared total-gradient norms under Conditions (i) and (ii). -/
theorem dcgd_summable_grad_sq {L_r L_b : E → ℝ} {θ gDual : ℕ → E} {L_smooth lam M : ℝ}
    (hr : Differentiable ℝ L_r) (hb : Differentiable ℝ L_b) (hL : 0 < L_smooth)
    (hlip : ∀ x y, ‖∇ (L_r + L_b) x - ∇ (L_r + L_b) y‖ ≤ L_smooth * ‖x - y‖)
    (hlam_pos : 0 < lam) (hlam_le : lam ≤ 1 / (2 * L_smooth)) (hM : 0 < M)
    (hbdd : BddBelow (Set.range (L_r + L_b))) (hstep : ∀ t : ℕ, θ (t + 1) = θ t - lam • gDual t)
    (hcond1 : ∀ t : ℕ, 0 ≤ 2 * ⟪∇ (L_r + L_b) (θ t), gDual t⟫ - ‖gDual t‖ ^ 2)
    (hcond2 : ∀ t : ℕ, M * ‖∇ (L_r + L_b) (θ t)‖ ≤ ‖gDual t‖) :
    Summable (fun t ↦ ‖∇ (L_r + L_b) (θ t)‖ ^ 2) := by
  have hsum := dcgd_summable_dir_sq_of_cond_one hL (hr.add hb) hlip hlam_pos hlam_le hbdd
    hstep hcond1
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun t ↦ ?_) (hsum.mul_left (M ^ 2)⁻¹)
  rw [le_inv_mul_iff₀ (sq_pos_of_pos hM)]
  simpa [mul_pow] using pow_le_pow_left₀ (mul_nonneg hM.le (norm_nonneg _)) (hcond2 t) 2

/-- Asymptotic gradient convergence `‖∇ (L_r + L_b) (θ t)‖ → 0` under Conditions (i) and (ii). -/
theorem dcgd_tendsto_grad_norm_zero {L_r L_b : E → ℝ} {θ gDual : ℕ → E} {L_smooth lam M : ℝ}
    (hr : Differentiable ℝ L_r) (hb : Differentiable ℝ L_b) (hL : 0 < L_smooth)
    (hlip : ∀ x y, ‖∇ (L_r + L_b) x - ∇ (L_r + L_b) y‖ ≤ L_smooth * ‖x - y‖)
    (hlam_pos : 0 < lam) (hlam_le : lam ≤ 1 / (2 * L_smooth)) (hM : 0 < M)
    (hbdd : BddBelow (Set.range (L_r + L_b))) (hstep : ∀ t : ℕ, θ (t + 1) = θ t - lam • gDual t)
    (hcond1 : ∀ t : ℕ, 0 ≤ 2 * ⟪∇ (L_r + L_b) (θ t), gDual t⟫ - ‖gDual t‖ ^ 2)
    (hcond2 : ∀ t : ℕ, M * ‖∇ (L_r + L_b) (θ t)‖ ≤ ‖gDual t‖) :
    Tendsto (fun t ↦ ‖∇ (L_r + L_b) (θ t)‖) atTop (𝓝 0) :=
  tendsto_norm_zero_of_summable_sq
    (dcgd_summable_grad_sq hr hb hL hlip hlam_pos hlam_le hM hbdd hstep hcond1 hcond2)

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
private lemma eq_zero_of_mapClusterPt_of_tendsto_norm_zero {F : E → E} {θ : ℕ → E} {θStar : E}
    (hcont : ContinuousAt F θStar) (hclust : MapClusterPt θStar atTop θ)
    (htend : Tendsto (fun t ↦ ‖F (θ t)‖) atTop (𝓝 0)) : F θStar = 0 := by
  by_contra hne
  have hpos : 0 < ‖F θStar‖ / 2 := div_pos (norm_pos_iff.mpr hne) two_pos
  have hlt : ‖F θStar‖ / 2 < ‖F θStar‖ := by linarith
  have hfreq := hclust.frequently (hcont.norm.eventually (Ioi_mem_nhds hlt))
  obtain ⟨t, ht1, ht2⟩ := (hfreq.and_eventually (htend.eventually (Iio_mem_nhds hpos))).exists
  linarith

/-- Any cluster point `θStar` with `‖∇ (L_r + L_b) (θ t)‖ → 0` and continuous component
gradients at `θStar` is Pareto-stationary. -/
theorem clusterPt_isParetoStationary_of_tendsto_grad_add_zero {L_r L_b : E → ℝ} {θ : ℕ → E}
    {θStar : E} (hr : Differentiable ℝ L_r) (hb : Differentiable ℝ L_b)
    (hcr : ContinuousAt (∇ L_r) θStar) (hcb : ContinuousAt (∇ L_b) θStar)
    (hclust : MapClusterPt θStar atTop θ)
    (htend : Tendsto (fun t ↦ ‖∇ (L_r + L_b) (θ t)‖) atTop (𝓝 0)) :
    IsParetoStationary L_r L_b θStar := by
  have hcont : ContinuousAt (fun y ↦ ∇ L_r y + ∇ L_b y) θStar := hcr.add hcb
  have htend' : Tendsto (fun t ↦ ‖∇ L_r (θ t) + ∇ L_b (θ t)‖) atTop (𝓝 0) := by
    refine htend.congr fun t ↦ ?_
    rw [TauCeti.gradient_add (hr (θ t)) (hb (θ t))]
  exact isParetoStationary_of_grad_add_eq_zero
    (eq_zero_of_mapClusterPt_of_tendsto_norm_zero (F := fun y ↦ ∇ L_r y + ∇ L_b y)
      hcont hclust htend')

/-- Under Conditions (i) and (ii) for all `t : ℕ` with fixed `M > 0`, every cluster point `θStar`
is Pareto-stationary. -/
theorem dcgd_clusterPt_isParetoStationary {L_r L_b : E → ℝ} {θ gDual : ℕ → E} {L_smooth lam M : ℝ}
    {θStar : E} (hr : Differentiable ℝ L_r) (hb : Differentiable ℝ L_b) (hL : 0 < L_smooth)
    (hlip : ∀ x y, ‖∇ (L_r + L_b) x - ∇ (L_r + L_b) y‖ ≤ L_smooth * ‖x - y‖)
    (hlam_pos : 0 < lam) (hlam_le : lam ≤ 1 / (2 * L_smooth)) (hM : 0 < M)
    (hbdd : BddBelow (Set.range (L_r + L_b))) (hstep : ∀ t : ℕ, θ (t + 1) = θ t - lam • gDual t)
    (hcond1 : ∀ t : ℕ, 0 ≤ 2 * ⟪∇ (L_r + L_b) (θ t), gDual t⟫ - ‖gDual t‖ ^ 2)
    (hcond2 : ∀ t : ℕ, M * ‖∇ (L_r + L_b) (θ t)‖ ≤ ‖gDual t‖)
    (hclust : MapClusterPt θStar atTop θ) : IsParetoStationary L_r L_b θStar :=
  isParetoStationary_of_gradient_add_eq_zero (hr θStar) (hb θStar)
    (eq_zero_of_mapClusterPt_of_tendsto_norm_zero
      (hasLipschitzGrad_of_lipschitz_grad hL.le (hr.add hb) hlip).continuous_grad.continuousAt
      hclust (dcgd_tendsto_grad_norm_zero hr hb hL hlip hlam_pos hlam_le hM hbdd hstep hcond1
        hcond2))

end GeneralConvergence

/-! ### Verification of Conditions (i) and (ii) for Projection, Average, and Center -/

section ConditionVerification

section CondOne

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma two_mul_inner_perpProj_sub_norm_sq (u v : E) :
    2 * ⟪v, perpProj u v⟫ - ‖perpProj u v‖ ^ 2 = ‖perpProj u v‖ ^ 2 := by
  rw [real_inner_comm, inner_perpProj_left]; ring

/-- Unconditional verification of Condition (i) for `dcgdProjDir`. -/
theorem two_mul_inner_add_sub_norm_sq_dcgdProjDir (gR gB : E) :
    0 ≤ 2 * ⟪gR + gB, dcgdProjDir gR gB⟫ - ‖dcgdProjDir gR gB‖ ^ 2 := by
  rw [dcgdProjDir_def]; split_ifs
  · rw [real_inner_self_eq_norm_sq]; nlinarith [sq_nonneg ‖gR + gB‖]
  · rw [two_mul_inner_perpProj_sub_norm_sq]; exact sq_nonneg _
  · rw [two_mul_inner_perpProj_sub_norm_sq]; exact sq_nonneg _

/-- Unconditional verification of Condition (i) for `dcgdAvgDir`. -/
theorem two_mul_inner_add_sub_norm_sq_dcgdAvgDir (gR gB : E) :
    0 ≤ 2 * ⟪gR + gB, dcgdAvgDir gR gB⟫ - ‖dcgdAvgDir gR gB‖ ^ 2 := by
  rw [dcgdAvgDir_def]; split_ifs
  · rw [real_inner_self_eq_norm_sq]; nlinarith [sq_nonneg ‖gR + gB‖]
  · set p₁ := perpProj gR (gR + gB); set p₂ := perpProj gB (gR + gB)
    have hp1 : ⟪gR + gB, p₁⟫ = ‖p₁‖ ^ 2 := by rw [real_inner_comm, inner_perpProj_left]
    have hp2 : ⟪gR + gB, p₂⟫ = ‖p₂‖ ^ 2 := by rw [real_inner_comm, inner_perpProj_left]
    rw [real_inner_smul_right, inner_add_right, hp1, hp2, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_pow, norm_add_sq_real]
    have hsub : 0 ≤ ‖p₁ - p₂‖ ^ 2 := sq_nonneg _
    rw [norm_sub_sq_real] at hsub
    have hq : (1 / 2 : ℝ) ^ 2 = 1 / 4 := by norm_num
    rw [hq]; linarith [sq_nonneg ‖p₁‖, sq_nonneg ‖p₂‖]

/-- Unconditional verification of Condition (i) for `dcgdCenterDir`. -/
theorem two_mul_inner_add_sub_norm_sq_dcgdCenterDir (gR gB : E) :
    0 ≤ 2 * ⟪gR + gB, dcgdCenterDir gR gB⟫ - ‖dcgdCenterDir gR gB‖ ^ 2 := by
  rw [dcgdCenterDir_def]; set b := dcgdBisector gR gB; set v := gR + gB
  by_cases hb : b = 0
  · simp [hb]
  · have hbn : ‖b‖ ≠ 0 := norm_ne_zero_iff.mpr hb
    have hcomm : ⟪v, b⟫ = ⟪b, v⟫ := real_inner_comm b v
    have hinner : ⟪v, (⟪b, v⟫ / ‖b‖ ^ 2) • b⟫ = ⟪b, v⟫ ^ 2 / ‖b‖ ^ 2 := by
      rw [real_inner_smul_right, hcomm]; ring
    have hnorm : ‖(⟪b, v⟫ / ‖b‖ ^ 2) • b‖ ^ 2 = ⟪b, v⟫ ^ 2 / ‖b‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; field_simp [hbn]
    rw [hinner, hnorm]; linarith [div_nonneg (sq_nonneg ⟪b, v⟫) (sq_nonneg ‖b‖)]

end CondOne

section GeometryAndCondTwo

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Norm of `perpProj u v` expressed as `‖v‖ * sin (angle u v)` for all `u, v : E`. -/
theorem norm_perpProj_eq_norm_mul_sin_angle (u v : E) :
    ‖perpProj u v‖ = ‖v‖ * Real.sin (InnerProductGeometry.angle u v) := by
  by_cases hu : u = 0
  · subst hu; simp [InnerProductGeometry.angle_zero_left]
  have hn : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
  have hsq : ‖perpProj u v‖ ^ 2 = (‖v‖ * Real.sin (InnerProductGeometry.angle u v)) ^ 2 := by
    rw [norm_sq_perpProj]
    have hcos : ⟪v, u⟫ = Real.cos (InnerProductGeometry.angle u v) * (‖u‖ * ‖v‖) := by
      rw [real_inner_comm, InnerProductGeometry.cos_angle_mul_norm_mul_norm]
    rw [hcos, mul_pow, mul_pow, div_eq_mul_inv]
    have hcancel : (Real.cos (InnerProductGeometry.angle u v)) ^ 2 * (‖u‖ ^ 2 * ‖v‖ ^ 2) *
        (‖u‖ ^ 2)⁻¹ = (Real.cos (InnerProductGeometry.angle u v)) ^ 2 * ‖v‖ ^ 2 := by
      field_simp [hn]
    have htrig : 1 - Real.cos (InnerProductGeometry.angle u v) ^ 2 =
        Real.sin (InnerProductGeometry.angle u v) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq (InnerProductGeometry.angle u v)]
    rw [hcancel]
    calc ‖v‖ ^ 2 - Real.cos (InnerProductGeometry.angle u v) ^ 2 * ‖v‖ ^ 2
        = ‖v‖ ^ 2 * (1 - Real.cos (InnerProductGeometry.angle u v) ^ 2) := by ring
      _ = ‖v‖ ^ 2 * Real.sin (InnerProductGeometry.angle u v) ^ 2 := by rw [htrig]
      _ = (‖v‖ * Real.sin (InnerProductGeometry.angle u v)) ^ 2 := by ring
  exact (sq_eq_sq₀ (norm_nonneg _)
    (mul_nonneg (norm_nonneg v) (InnerProductGeometry.sin_angle_nonneg u v))).mp hsq

/-- If `⟪gR + gB, gR⟫ < 0`, then `‖gR + gB‖ < ‖gB‖`, `gR ≠ 0`, `gB ≠ 0`, and `⟪gR, gB⟫ < 0`. -/
theorem norm_add_lt_norm_right_of_inner_add_left_neg {gR gB : E} (h : ⟪gR + gB, gR⟫ < 0) :
    ‖gR + gB‖ < ‖gB‖ ∧ gR ≠ 0 ∧ gB ≠ 0 ∧ ⟪gR, gB⟫ < 0 := by
  have hinner : ⟪gR + gB, gR⟫ = ‖gR‖ ^ 2 + ⟪gR, gB⟫ := by
    rw [inner_add_left, real_inner_self_eq_norm_sq, real_inner_comm]
  rw [hinner] at h
  have hgR : gR ≠ 0 := by rintro rfl; simp at h
  have hconf : ⟪gR, gB⟫ < 0 := by nlinarith [sq_nonneg ‖gR‖]
  have hgB : gB ≠ 0 := by rintro rfl; simp at hconf
  have hsq : ‖gR + gB‖ ^ 2 < ‖gB‖ ^ 2 := by
    rw [norm_add_sq_real]; nlinarith [sq_pos_of_pos (norm_pos_iff.mpr hgR)]
  exact ⟨by nlinarith [norm_nonneg (gR + gB), norm_nonneg gB], hgR, hgB, hconf⟩

/-- When `⟪gR, gB⟫ < 0`, `⟪perpProj gR (gR + gB), perpProj gB (gR + gB)⟫ ≥ 0`. -/
theorem inner_perpProj_add_nonneg_of_inner_neg {gR gB : E} (h : ⟪gR, gB⟫ < 0) :
    0 ≤ ⟪perpProj gR (gR + gB), perpProj gB (gR + gB)⟫ := by
  have hgR : gR ≠ 0 := by rintro rfl; simp at h
  have hgB : gB ≠ 0 := by rintro rfl; simp at h
  have hnR : ‖gR‖ ≠ 0 := norm_ne_zero_iff.mpr hgR
  have hnB : ‖gB‖ ≠ 0 := norm_ne_zero_iff.mpr hgB
  have hcomm : ⟪gB, gR⟫ = ⟪gR, gB⟫ := real_inner_comm gR gB
  rw [perpProj_add_left, perpProj_add_right, perpProj_eq_sub, perpProj_eq_sub, inner_sub_left,
    inner_sub_right, inner_sub_right, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, hcomm]
  have hid : (⟪gR, gB⟫ - ⟪gR, gB⟫ / ‖gB‖ ^ 2 * ‖gB‖ ^ 2) - (⟪gR, gB⟫ / ‖gR‖ ^ 2 * ‖gR‖ ^ 2 -
      ⟪gR, gB⟫ / ‖gR‖ ^ 2 * (⟪gR, gB⟫ / ‖gB‖ ^ 2 * ⟪gR, gB⟫)) =
      -⟪gR, gB⟫ * (1 - ⟪gR, gB⟫ ^ 2 / (‖gR‖ ^ 2 * ‖gB‖ ^ 2)) := by
    field_simp [hnR, hnB]; ring
  rw [hid]
  have hcs : ⟪gR, gB⟫ ^ 2 ≤ ‖gR‖ ^ 2 * ‖gB‖ ^ 2 := by
    simpa [sq_abs, mul_pow] using pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm gR gB) 2
  exact mul_nonneg (neg_nonneg.mpr h.le) (sub_nonneg.mpr ((div_le_one (by positivity)).mpr hcs))

/-- Exact norm identity for DCGD (Center): `‖dcgdCenterDir gR gB‖ = (‖gR‖ + ‖gB‖) * cos (φ / 2)`
whenever `gR ≠ 0`, `gB ≠ 0`, and `angle gR gB < π`. -/
theorem norm_dcgdCenterDir_eq {gR gB : E} (hgR : gR ≠ 0) (hgB : gB ≠ 0)
    (hφ : InnerProductGeometry.angle gR gB < Real.pi) :
    ‖dcgdCenterDir gR gB‖ =
      (‖gR‖ + ‖gB‖) * Real.cos (InnerProductGeometry.angle gR gB / 2) := by
  set φ := InnerProductGeometry.angle gR gB
  have hnR : 0 < ‖gR‖ := norm_pos_iff.mpr hgR
  have hnB : 0 < ‖gB‖ := norm_pos_iff.mpr hgB
  have hφ0 : 0 ≤ φ := InnerProductGeometry.angle_nonneg gR gB
  have hcos_half_pos : 0 < Real.cos (φ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have hcos_double : Real.cos φ = 2 * Real.cos (φ / 2) ^ 2 - 1 := by
    simpa [two_mul] using Real.cos_two_mul (φ / 2)
  have hcos_mul : ⟪gR, gB⟫ = Real.cos φ * (‖gR‖ * ‖gB‖) :=
    (InnerProductGeometry.cos_angle_mul_norm_mul_norm gR gB).symm
  have hcomm : ⟪gB, gR⟫ = ⟪gR, gB⟫ := real_inner_comm gR gB
  have hbis_sq : ‖dcgdBisector gR gB‖ ^ 2 = (2 * Real.cos (φ / 2)) ^ 2 := by
    rw [dcgdBisector_def, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hnB.le),
      abs_of_nonneg (inv_nonneg.mpr hnR.le), inv_mul_cancel₀ hnB.ne', inv_mul_cancel₀ hnR.ne',
      real_inner_smul_left, real_inner_smul_right, hcomm, hcos_mul]
    have hcancel : ‖gB‖⁻¹ * (‖gR‖⁻¹ * (Real.cos φ * (‖gR‖ * ‖gB‖))) = Real.cos φ := by
      field_simp [hnR.ne', hnB.ne']
    rw [hcancel, hcos_double]; ring
  have hbis_norm : ‖dcgdBisector gR gB‖ = 2 * Real.cos (φ / 2) :=
    (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hbis_sq
  have hinner_add :
      ⟪dcgdBisector gR gB, gR + gB⟫ = (‖gR‖ + ‖gB‖) * (2 * Real.cos (φ / 2) ^ 2) := by
    rw [dcgdBisector_def, inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hcomm, hcos_mul]
    calc ‖gB‖⁻¹ * (Real.cos φ * (‖gR‖ * ‖gB‖)) + ‖gB‖⁻¹ * ‖gB‖ ^ 2 +
          (‖gR‖⁻¹ * ‖gR‖ ^ 2 + ‖gR‖⁻¹ * (Real.cos φ * (‖gR‖ * ‖gB‖)))
        = (‖gR‖ + ‖gB‖) * (1 + Real.cos φ) := by field_simp [hnR.ne', hnB.ne']; ring
      _ = (‖gR‖ + ‖gB‖) * (2 * Real.cos (φ / 2) ^ 2) := by rw [hcos_double]; ring
  rw [dcgdCenterDir_def, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (inner_dcgdBisector_add_nonneg gR gB) (sq_nonneg _)),
    hinner_add, hbis_norm]
  field_simp [hcos_half_pos.ne']

private lemma cos_sub_mul_norm_add_le_norm_perpProj {u v : E} {α : ℝ} (hα0 : 0 ≤ α)
    (hneg : ⟪u + v, u⟫ < 0) (hφ : InnerProductGeometry.angle u v ≤ Real.pi - α) :
    Real.cos (Real.pi / 2 - α) * ‖u + v‖ ≤ ‖perpProj u (u + v)‖ := by
  obtain ⟨hnorm, -, -, hconf⟩ := norm_add_lt_norm_right_of_inner_add_left_neg hneg
  have hφ_lo : Real.pi / 2 < InnerProductGeometry.angle u v :=
    InnerProductGeometry.inner_neg_iff_pi_div_two_lt_angle.mp hconf
  have hsin_eq : Real.sin (InnerProductGeometry.angle u v) =
      Real.cos (InnerProductGeometry.angle u v - Real.pi / 2) := by
    rw [← Real.cos_pi_div_two_sub, ← Real.cos_neg]; congr 1; ring
  have hsin_ge : Real.cos (Real.pi / 2 - α) ≤ Real.sin (InnerProductGeometry.angle u v) := by
    rw [hsin_eq]; exact Real.strictAntiOn_cos.antitoneOn
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  rw [perpProj_add_left, norm_perpProj_eq_norm_mul_sin_angle]
  calc Real.cos (Real.pi / 2 - α) * ‖u + v‖
      ≤ Real.sin (InnerProductGeometry.angle u v) * ‖u + v‖ :=
        mul_le_mul_of_nonneg_right hsin_ge (norm_nonneg _)
    _ ≤ Real.sin (InnerProductGeometry.angle u v) * ‖v‖ :=
        mul_le_mul_of_nonneg_left hnorm.le (InnerProductGeometry.sin_angle_nonneg u v)
    _ = ‖v‖ * Real.sin (InnerProductGeometry.angle u v) := mul_comm _ _

/-- Lower bound for `dcgdProjDir` under conflict threshold `0 ≤ α`. -/
theorem norm_dcgdProjDir_ge {gR gB : E} {α : ℝ} (hα0 : 0 ≤ α)
    (hφ : InnerProductGeometry.angle gR gB ≤ Real.pi - α) :
    Real.cos (Real.pi / 2 - α) * ‖gR + gB‖ ≤ ‖dcgdProjDir gR gB‖ := by
  rw [dcgdProjDir_def]; split_ifs with hdual hleft
  · exact (mul_le_mul_of_nonneg_right (Real.cos_le_one _) (norm_nonneg _)).trans_eq (one_mul _)
  · exact cos_sub_mul_norm_add_le_norm_perpProj hα0 hleft hφ
  · have hright : ⟪gB + gR, gB⟫ < 0 := by
      rw [add_comm]; by_contra hge; push Not at hge; exact hdual ⟨not_lt.mp hleft, hge⟩
    rw [add_comm gR gB]; rw [InnerProductGeometry.angle_comm] at hφ
    exact cos_sub_mul_norm_add_le_norm_perpProj hα0 hright hφ

/-- Lower bound for `dcgdAvgDir` under conflict threshold `0 ≤ α`. -/
theorem norm_dcgdAvgDir_ge {gR gB : E} {α : ℝ} (hα0 : 0 ≤ α)
    (hφ : InnerProductGeometry.angle gR gB ≤ Real.pi - α) :
    (1 / 2 * Real.cos (Real.pi / 2 - α)) * ‖gR + gB‖ ≤ ‖dcgdAvgDir gR gB‖ := by
  have hhalf_proj : (1 / 2 * Real.cos (Real.pi / 2 - α)) * ‖gR + gB‖ ≤
      (1 / 2 : ℝ) * ‖dcgdProjDir gR gB‖ := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (norm_dcgdProjDir_ge hα0 hφ) (by norm_num)
  rw [dcgdAvgDir_def]; split_ifs with hdual
  · have hproj_eq : dcgdProjDir gR gB = gR + gB := by simp [dcgdProjDir_def, hdual]
    rw [hproj_eq] at hhalf_proj; nlinarith [norm_nonneg (gR + gB)]
  · have hconf : ⟪gR, gB⟫ < 0 := by
      by_contra hnonneg; push Not at hnonneg
      have hcomm : 0 ≤ ⟪gB, gR⟫ := by rwa [real_inner_comm]
      exact hdual ⟨by rw [inner_add_left, real_inner_self_eq_norm_sq]; linarith [sq_nonneg ‖gR‖],
        by rw [inner_add_left, real_inner_self_eq_norm_sq]; linarith [sq_nonneg ‖gB‖]⟩
    have hinner := inner_perpProj_add_nonneg_of_inner_neg hconf
    set p₁ := perpProj gR (gR + gB); set p₂ := perpProj gB (gR + gB)
    have h1 : ‖p₁‖ ≤ ‖p₁ + p₂‖ := by
      have hsq : ‖p₁‖ ^ 2 ≤ ‖p₁ + p₂‖ ^ 2 := by rw [norm_add_sq_real]; nlinarith [sq_nonneg ‖p₂‖]
      nlinarith [norm_nonneg p₁, norm_nonneg (p₁ + p₂)]
    have h2 : ‖p₂‖ ≤ ‖p₁ + p₂‖ := by
      have hsq : ‖p₂‖ ^ 2 ≤ ‖p₁ + p₂‖ ^ 2 := by rw [norm_add_sq_real]; nlinarith [sq_nonneg ‖p₁‖]
      nlinarith [norm_nonneg p₂, norm_nonneg (p₁ + p₂)]
    have hproj_le : ‖dcgdProjDir gR gB‖ ≤ ‖p₁ + p₂‖ := by
      rw [dcgdProjDir_def]; simp only [hdual, ↓reduceIte]; split_ifs; exacts [h1, h2]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]; linarith

/-- Lower bound for `dcgdCenterDir` under conflict threshold `0 ≤ α`. -/
theorem norm_dcgdCenterDir_ge {gR gB : E} {α : ℝ} (hα0 : 0 ≤ α)
    (hφ : InnerProductGeometry.angle gR gB ≤ Real.pi - α) :
    Real.cos ((Real.pi - α) / 2) * ‖gR + gB‖ ≤ ‖dcgdCenterDir gR gB‖ := by
  have hcos_nonneg : 0 ≤ Real.cos ((Real.pi - α) / 2) := Real.cos_nonneg_of_mem_Icc
    ⟨by linarith [InnerProductGeometry.angle_nonneg gR gB], by linarith [Real.pi_pos]⟩
  have hzero_case : ∀ x : E, Real.cos ((Real.pi - α) / 2) * ‖x‖ ≤ ‖dcgdCenterDir 0 x‖ := by
    intro x; by_cases hx : x = 0
    · subst hx; simp
    · have hbis : dcgdBisector (0 : E) x = ‖x‖⁻¹ • x := by simp [dcgdBisector_def]
      have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
      have hcent : dcgdCenterDir (0 : E) x = x := by
        rw [dcgdCenterDir_def, zero_add, hbis, real_inner_smul_left, real_inner_self_eq_norm_sq,
          norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg x)), smul_smul]
        have hcoeff : ‖x‖⁻¹ * ‖x‖ ^ 2 / (‖x‖⁻¹ * ‖x‖) ^ 2 * ‖x‖⁻¹ = 1 := by field_simp [hn]
        rw [hcoeff, one_smul]
      rw [hcent]
      simpa using mul_le_mul_of_nonneg_right (Real.cos_le_one ((Real.pi - α) / 2)) (norm_nonneg x)
  by_cases hgR : gR = 0
  · subst hgR; simpa using hzero_case gB
  by_cases hgB : gB = 0
  · subst hgB; rw [dcgdCenterDir_comm, add_zero]; exact hzero_case gR
  rcases (InnerProductGeometry.angle_le_pi gR gB).eq_or_lt with hpi | hlt
  · have hα_zero : α = 0 := by linarith
    subst hα_zero; simp [norm_nonneg]
  · rw [norm_dcgdCenterDir_eq hgR hgB hlt]
    have hcos_ge : Real.cos ((Real.pi - α) / 2) ≤
        Real.cos (InnerProductGeometry.angle gR gB / 2) := Real.strictAntiOn_cos.antitoneOn
      ⟨div_nonneg (InnerProductGeometry.angle_nonneg gR gB) (by norm_num),
        by linarith [Real.pi_pos]⟩
      ⟨by linarith [InnerProductGeometry.angle_nonneg gR gB], by linarith [Real.pi_pos]⟩
      (by linarith)
    calc Real.cos ((Real.pi - α) / 2) * ‖gR + gB‖
        ≤ Real.cos ((Real.pi - α) / 2) * (‖gR‖ + ‖gB‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le gR gB) hcos_nonneg
      _ ≤ Real.cos (InnerProductGeometry.angle gR gB / 2) * (‖gR‖ + ‖gB‖) :=
          mul_le_mul_of_nonneg_right hcos_ge (add_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = (‖gR‖ + ‖gB‖) * Real.cos (InnerProductGeometry.angle gR gB / 2) := mul_comm _ _

end GeometryAndCondTwo

section UnconditionalSummability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma dcgd_dir_summable_of_cond_one {L_r L_b : E → ℝ} {θ : ℕ → E} {dir : E → E → E}
    {L_smooth lam : ℝ} (hr : Differentiable ℝ L_r) (hb : Differentiable ℝ L_b)
    (hL : 0 < L_smooth) (hlip : ∀ x y, ‖∇ (L_r + L_b) x - ∇ (L_r + L_b) y‖ ≤ L_smooth * ‖x - y‖)
    (hlam_pos : 0 < lam) (hlam_le : lam ≤ 1 / (2 * L_smooth))
    (hbdd : BddBelow (Set.range (L_r + L_b)))
    (hstep : ∀ t : ℕ, θ (t + 1) = θ t - lam • dir (∇ L_r (θ t)) (∇ L_b (θ t)))
    (hcond1 : ∀ gR gB : E, 0 ≤ 2 * ⟪gR + gB, dir gR gB⟫ - ‖dir gR gB‖ ^ 2) :
    Summable (fun t ↦ ‖dir (∇ L_r (θ t)) (∇ L_b (θ t))‖ ^ 2) ∧
      Tendsto (fun t ↦ ‖dir (∇ L_r (θ t)) (∇ L_b (θ t))‖) atTop (𝓝 0) := by
  have hcond1' : ∀ t : ℕ, 0 ≤ 2 * ⟪∇ (L_r + L_b) (θ t), dir (∇ L_r (θ t)) (∇ L_b (θ t))⟫ -
      ‖dir (∇ L_r (θ t)) (∇ L_b (θ t))‖ ^ 2 := fun t ↦ by
    rw [TauCeti.gradient_add (hr (θ t)) (hb (θ t))]; exact hcond1 _ _
  exact ⟨dcgd_summable_dir_sq_of_cond_one hL (hr.add hb) hlip hlam_pos hlam_le hbdd hstep hcond1',
    dcgd_tendsto_dir_norm_zero_of_cond_one hL (hr.add hb) hlip hlam_pos hlam_le hbdd hstep hcond1'⟩

variable {L_r L_b : E → ℝ} {θ : ℕ → E} {L_smooth lam : ℝ}

/-- Unconditional summability of squared DCGD (Projection) step norms without `α > 0`. -/
theorem dcgdProj_summable_dir_sq (hr : Differentiable ℝ L_r) (hb : Differentiable ℝ L_b)
    (hL : 0 < L_smooth) (hlip : ∀ x y, ‖∇ (L_r + L_b) x - ∇ (L_r + L_b) y‖ ≤ L_smooth * ‖x - y‖)
    (hlam_pos : 0 < lam) (hlam_le : lam ≤ 1 / (2 * L_smooth))
    (hbdd : BddBelow (Set.range (L_r + L_b)))
    (hstep : ∀ t, θ (t + 1) = θ t - lam • dcgdProjDir (∇ L_r (θ t)) (∇ L_b (θ t))) :
    Summable (fun t ↦ ‖dcgdProjDir (∇ L_r (θ t)) (∇ L_b (θ t))‖ ^ 2) :=
  (dcgd_dir_summable_of_cond_one hr hb hL hlip hlam_pos hlam_le hbdd hstep
    two_mul_inner_add_sub_norm_sq_dcgdProjDir).1
/-- Unconditional convergence `‖dcgdProjDir (∇ L_r (θ t)) (∇ L_b (θ t))‖ → 0`. -/
theorem dcgdProj_tendsto_dir_norm_zero (hr : Differentiable ℝ L_r) (hb : Differentiable ℝ L_b)
    (hL : 0 < L_smooth) (hlip : ∀ x y, ‖∇ (L_r + L_b) x - ∇ (L_r + L_b) y‖ ≤ L_smooth * ‖x - y‖)
    (hlam_pos : 0 < lam) (hlam_le : lam ≤ 1 / (2 * L_smooth))
    (hbdd : BddBelow (Set.range (L_r + L_b)))
    (hstep : ∀ t, θ (t + 1) = θ t - lam • dcgdProjDir (∇ L_r (θ t)) (∇ L_b (θ t))) :
    Tendsto (fun t ↦ ‖dcgdProjDir (∇ L_r (θ t)) (∇ L_b (θ t))‖) atTop (𝓝 0) :=
  (dcgd_dir_summable_of_cond_one hr hb hL hlip hlam_pos hlam_le hbdd hstep
    two_mul_inner_add_sub_norm_sq_dcgdProjDir).2
/-- Unconditional summability of squared DCGD (Average) step norms without `α > 0`. -/
theorem dcgdAvg_summable_dir_sq (hr : Differentiable ℝ L_r) (hb : Differentiable ℝ L_b)
    (hL : 0 < L_smooth) (hlip : ∀ x y, ‖∇ (L_r + L_b) x - ∇ (L_r + L_b) y‖ ≤ L_smooth * ‖x - y‖)
    (hlam_pos : 0 < lam) (hlam_le : lam ≤ 1 / (2 * L_smooth))
    (hbdd : BddBelow (Set.range (L_r + L_b)))
    (hstep : ∀ t, θ (t + 1) = θ t - lam • dcgdAvgDir (∇ L_r (θ t)) (∇ L_b (θ t))) :
    Summable (fun t ↦ ‖dcgdAvgDir (∇ L_r (θ t)) (∇ L_b (θ t))‖ ^ 2) :=
  (dcgd_dir_summable_of_cond_one hr hb hL hlip hlam_pos hlam_le hbdd hstep
    two_mul_inner_add_sub_norm_sq_dcgdAvgDir).1
/-- Unconditional convergence `‖dcgdAvgDir (∇ L_r (θ t)) (∇ L_b (θ t))‖ → 0`. -/
theorem dcgdAvg_tendsto_dir_norm_zero (hr : Differentiable ℝ L_r) (hb : Differentiable ℝ L_b)
    (hL : 0 < L_smooth) (hlip : ∀ x y, ‖∇ (L_r + L_b) x - ∇ (L_r + L_b) y‖ ≤ L_smooth * ‖x - y‖)
    (hlam_pos : 0 < lam) (hlam_le : lam ≤ 1 / (2 * L_smooth))
    (hbdd : BddBelow (Set.range (L_r + L_b)))
    (hstep : ∀ t, θ (t + 1) = θ t - lam • dcgdAvgDir (∇ L_r (θ t)) (∇ L_b (θ t))) :
    Tendsto (fun t ↦ ‖dcgdAvgDir (∇ L_r (θ t)) (∇ L_b (θ t))‖) atTop (𝓝 0) :=
  (dcgd_dir_summable_of_cond_one hr hb hL hlip hlam_pos hlam_le hbdd hstep
    two_mul_inner_add_sub_norm_sq_dcgdAvgDir).2
/-- Unconditional summability of squared DCGD (Center) step norms without `α > 0`. -/
theorem dcgdCenter_summable_dir_sq (hr : Differentiable ℝ L_r) (hb : Differentiable ℝ L_b)
    (hL : 0 < L_smooth) (hlip : ∀ x y, ‖∇ (L_r + L_b) x - ∇ (L_r + L_b) y‖ ≤ L_smooth * ‖x - y‖)
    (hlam_pos : 0 < lam) (hlam_le : lam ≤ 1 / (2 * L_smooth))
    (hbdd : BddBelow (Set.range (L_r + L_b)))
    (hstep : ∀ t, θ (t + 1) = θ t - lam • dcgdCenterDir (∇ L_r (θ t)) (∇ L_b (θ t))) :
    Summable (fun t ↦ ‖dcgdCenterDir (∇ L_r (θ t)) (∇ L_b (θ t))‖ ^ 2) :=
  (dcgd_dir_summable_of_cond_one hr hb hL hlip hlam_pos hlam_le hbdd hstep
    two_mul_inner_add_sub_norm_sq_dcgdCenterDir).1
/-- Unconditional convergence `‖dcgdCenterDir (∇ L_r (θ t)) (∇ L_b (θ t))‖ → 0`. -/
theorem dcgdCenter_tendsto_dir_norm_zero (hr : Differentiable ℝ L_r) (hb : Differentiable ℝ L_b)
    (hL : 0 < L_smooth) (hlip : ∀ x y, ‖∇ (L_r + L_b) x - ∇ (L_r + L_b) y‖ ≤ L_smooth * ‖x - y‖)
    (hlam_pos : 0 < lam) (hlam_le : lam ≤ 1 / (2 * L_smooth))
    (hbdd : BddBelow (Set.range (L_r + L_b)))
    (hstep : ∀ t, θ (t + 1) = θ t - lam • dcgdCenterDir (∇ L_r (θ t)) (∇ L_b (θ t))) :
    Tendsto (fun t ↦ ‖dcgdCenterDir (∇ L_r (θ t)) (∇ L_b (θ t))‖) atTop (𝓝 0) :=
  (dcgd_dir_summable_of_cond_one hr hb hL hlip hlam_pos hlam_le hbdd hstep
    two_mul_inner_add_sub_norm_sq_dcgdCenterDir).2

end UnconditionalSummability

end ConditionVerification

/-! ### Convergence corollaries for Projection, Average, and Center -/

section AlgorithmConvergence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma dcgd_dir_convergence_nonconvex {L_r L_b : E → ℝ} {θ : ℕ → E} {dir : E → E → E}
    {L_smooth lam alpha M : ℝ} {T : ℕ} (hr : Differentiable ℝ L_r) (hb : Differentiable ℝ L_b)
    (hL : 0 < L_smooth) (hlip : ∀ x y, ‖∇ (L_r + L_b) x - ∇ (L_r + L_b) y‖ ≤ L_smooth * ‖x - y‖)
    (hlam_pos : 0 < lam) (hlam_le : lam ≤ 1 / (2 * L_smooth)) (hM : 0 < M)
    (hbdd : BddBelow (Set.range (L_r + L_b)))
    (hcond1 : ∀ gR gB : E, 0 ≤ 2 * ⟪gR + gB, dir gR gB⟫ - ‖dir gR gB‖ ^ 2)
    (hcond2 : ∀ gR gB : E, InnerProductGeometry.angle gR gB ≤ Real.pi - alpha →
      M * ‖gR + gB‖ ≤ ‖dir gR gB‖)
    (hstep : ∀ t ≤ T, IsParetoStationary L_r L_b (θ t) ∨
      Real.pi - alpha < InnerProductGeometry.angle (∇ L_r (θ t)) (∇ L_b (θ t)) ∨
      θ (t + 1) = θ t - lam • dir (∇ L_r (θ t)) (∇ L_b (θ t))) :
    (∃ t ≤ T, IsParetoStationary L_r L_b (θ t) ∨
      Real.pi - alpha < InnerProductGeometry.angle (∇ L_r (θ t)) (∇ L_b (θ t))) ∨
      ((T + 1 : ℝ)⁻¹) * ∑ t ∈ Finset.range (T + 1), ‖∇ (L_r + L_b) (θ t)‖ ^ 2 ≤
        4 * ((L_r + L_b) (θ 0) - ⨅ x, (L_r + L_b) x) / (lam * M ^ 2 * (T + 1)) := by
  by_cases hstop : ∃ t ≤ T, IsParetoStationary L_r L_b (θ t) ∨
      Real.pi - alpha < InnerProductGeometry.angle (∇ L_r (θ t)) (∇ L_b (θ t))
  · exact Or.inl hstop
  · refine Or.inr ?_
    have hall : ∀ t ≤ T, θ (t + 1) = θ t - lam • dir (∇ L_r (θ t)) (∇ L_b (θ t)) ∧
        0 ≤ 2 * ⟪∇ (L_r + L_b) (θ t), dir (∇ L_r (θ t)) (∇ L_b (θ t))⟫ -
          ‖dir (∇ L_r (θ t)) (∇ L_b (θ t))‖ ^ 2 ∧
        M * ‖∇ (L_r + L_b) (θ t)‖ ≤ ‖dir (∇ L_r (θ t)) (∇ L_b (θ t))‖ := by
      intro t ht
      have hnot_stat : ¬ IsParetoStationary L_r L_b (θ t) := fun h ↦ hstop ⟨t, ht, Or.inl h⟩
      have hnot_ang : ¬ Real.pi - alpha < InnerProductGeometry.angle (∇ L_r (θ t)) (∇ L_b (θ t)) :=
        fun h ↦ hstop ⟨t, ht, Or.inr h⟩
      have hstep_t : θ (t + 1) = θ t - lam • dir (∇ L_r (θ t)) (∇ L_b (θ t)) := by
        rcases hstep t ht with h | h | h; exacts [absurd h hnot_stat, absurd h hnot_ang, h]
      refine ⟨hstep_t, ?_, ?_⟩
      · rw [TauCeti.gradient_add (hr (θ t)) (hb (θ t))]; exact hcond1 _ _
      · rw [TauCeti.gradient_add (hr (θ t)) (hb (θ t))]; exact hcond2 _ _ (not_lt.mp hnot_ang)
    exact dcgd_ergodic_rate hr hb hL hlip hlam_pos hlam_le hM hbdd
      (fun t ht ↦ (hall t ht).1) (fun t ht ↦ (hall t ht).2.1) (fun t ht ↦ (hall t ht).2.2)

omit [CompleteSpace E] in
private lemma continuousAt_angle_pair {gR gB : E → E} {x : E} (hR : ContinuousAt gR x)
    (hB : ContinuousAt gB x) (hgR : gR x ≠ 0) (hgB : gB x ≠ 0) :
    ContinuousAt (fun y ↦ InnerProductGeometry.angle (gR y) (gB y)) x := by
  have hpair : ContinuousAt (fun y ↦ (gR y, gB y)) x := hR.prodMk hB
  have hang : ContinuousAt (fun p : E × E ↦ InnerProductGeometry.angle p.1 p.2) (gR x, gB x) :=
    InnerProductGeometry.continuousAt_angle hgR hgB
  exact ContinuousAt.comp (g := fun p : E × E ↦ InnerProductGeometry.angle p.1 p.2)
    (f := fun y ↦ (gR y, gB y)) hang hpair

omit [CompleteSpace E] in
private lemma clusterPt_dir_lower_contradiction {gR gB : E → E} {θ : ℕ → E} {dir : E → E → E}
    {θStar : E} (hgR : gR θStar ≠ 0) (hgB : gB θStar ≠ 0) (hsum : gR θStar + gB θStar ≠ 0)
    (hlt_pi : InnerProductGeometry.angle (gR θStar) (gB θStar) < Real.pi)
    (hbound : ∀ α : ℝ, 0 < α → α ≤ Real.pi / 2 → ∃ M > 0,
      ∀ u v : E, InnerProductGeometry.angle u v ≤ Real.pi - α → M * ‖u + v‖ ≤ ‖dir u v‖)
    (htend : Tendsto (fun t ↦ ‖dir (gR (θ t)) (gB (θ t))‖) atTop (𝓝 0))
    (hclust : MapClusterPt θStar atTop θ)
    (hcr : ContinuousAt gR θStar) (hcb : ContinuousAt gB θStar) : False := by
  let φStar := InnerProductGeometry.angle (gR θStar) (gB θStar)
  let α := min (Real.pi / 2) ((Real.pi - φStar) / 2)
  have hα_pos : 0 < α := lt_min (by positivity) (by linarith)
  have hφ_lt : φStar < Real.pi - α := by
    have : α ≤ (Real.pi - φStar) / 2 := min_le_right _ _; linarith
  obtain ⟨M, hM, hdir_ge⟩ := hbound α hα_pos (min_le_left _ _)
  have hnorm_half_pos : 0 < M * ‖gR θStar + gB θStar‖ / 2 := by
    have hn : 0 < ‖gR θStar + gB θStar‖ := norm_pos_iff.mpr hsum; positivity
  have hnorm_lt : M * ‖gR θStar + gB θStar‖ / 2 < M * ‖gR θStar + gB θStar‖ := by linarith
  have hcont_ang := continuousAt_angle_pair hcr hcb hgR hgB
  have hcont_norm : ContinuousAt (fun y : E ↦ M * ‖gR y + gB y‖) θStar :=
    continuousAt_const.mul (hcr.add hcb).norm
  have hnhds : ∀ᶠ y in 𝓝 θStar, InnerProductGeometry.angle (gR y) (gB y) < Real.pi - α ∧
      M * ‖gR θStar + gB θStar‖ / 2 < M * ‖gR y + gB y‖ :=
    (hcont_ang.eventually (Iio_mem_nhds hφ_lt)).and (hcont_norm.eventually (Ioi_mem_nhds hnorm_lt))
  have hfreq := hclust.frequently hnhds
  have hev : ∀ᶠ t in atTop, ‖dir (gR (θ t)) (gB (θ t))‖ < M * ‖gR θStar + gB θStar‖ / 2 :=
    htend.eventually (Iio_mem_nhds hnorm_half_pos)
  obtain ⟨t, ⟨ht_ang, ht_norm⟩, ht_dir⟩ := (hfreq.and_eventually hev).exists
  have hge := hdir_ge (gR (θ t)) (gB (θ t)) ht_ang.le
  linarith only [ht_norm, ht_dir, hge]

private lemma clusterPt_isParetoStationary_of_dir {L_r L_b : E → ℝ} {θ : ℕ → E}
    {dir : E → E → E} {θStar : E}
    (hbound : ∀ α : ℝ, 0 < α → α ≤ Real.pi / 2 → ∃ M > 0,
      ∀ gR gB : E, InnerProductGeometry.angle gR gB ≤ Real.pi - α → M * ‖gR + gB‖ ≤ ‖dir gR gB‖)
    (htend : Tendsto (fun t ↦ ‖dir (∇ L_r (θ t)) (∇ L_b (θ t))‖) atTop (𝓝 0))
    (hclust : MapClusterPt θStar atTop θ)
    (hcr : ContinuousAt (∇ L_r) θStar) (hcb : ContinuousAt (∇ L_b) θStar) :
    IsParetoStationary L_r L_b θStar := by
  by_contra hnot
  exact clusterPt_dir_lower_contradiction
    (fun h0 ↦ hnot (isParetoStationary_of_grad_eq_zero (Or.inl h0)))
    (fun h0 ↦ hnot (isParetoStationary_of_grad_eq_zero (Or.inr h0)))
    (fun h0 ↦ hnot (isParetoStationary_of_grad_add_eq_zero h0))
    (lt_of_le_of_ne (InnerProductGeometry.angle_le_pi _ _)
      fun hpi ↦ hnot (isParetoStationary_of_angle_eq_pi hpi))
    hbound htend hclust hcr hcb

variable {L_r L_b : E → ℝ} {θ : ℕ → E} {L_smooth lam : ℝ}

/-- Finite-horizon convergence dichotomy for DCGD (Projection) with `0 < α ≤ π / 2`. -/
theorem dcgdProj_convergence_nonconvex {α : ℝ} {T : ℕ} (hr : Differentiable ℝ L_r)
    (hb : Differentiable ℝ L_b) (hL : 0 < L_smooth)
    (hlip : ∀ x y, ‖∇ (L_r + L_b) x - ∇ (L_r + L_b) y‖ ≤ L_smooth * ‖x - y‖)
    (hlam_pos : 0 < lam) (hlam_le : lam ≤ 1 / (2 * L_smooth)) (hα0 : 0 < α)
    (hαpi : α ≤ Real.pi / 2) (hbdd : BddBelow (Set.range (L_r + L_b)))
    (hstep : ∀ t ≤ T, IsParetoStationary L_r L_b (θ t) ∨
      Real.pi - α < InnerProductGeometry.angle (∇ L_r (θ t)) (∇ L_b (θ t)) ∨
      θ (t + 1) = θ t - lam • dcgdProjDir (∇ L_r (θ t)) (∇ L_b (θ t))) :
    (∃ t ≤ T, IsParetoStationary L_r L_b (θ t) ∨
      Real.pi - α < InnerProductGeometry.angle (∇ L_r (θ t)) (∇ L_b (θ t))) ∨
      ((T + 1 : ℝ)⁻¹) * ∑ t ∈ Finset.range (T + 1), ‖∇ (L_r + L_b) (θ t)‖ ^ 2 ≤
        4 * ((L_r + L_b) (θ 0) - ⨅ x, (L_r + L_b) x) /
          (lam * (Real.cos (Real.pi / 2 - α)) ^ 2 * (T + 1)) :=
  dcgd_dir_convergence_nonconvex hr hb hL hlip hlam_pos hlam_le
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hαpi], by linarith⟩) hbdd
    two_mul_inner_add_sub_norm_sq_dcgdProjDir (fun _ _ hφ ↦ norm_dcgdProjDir_ge hα0.le hφ)
    hstep
/-- Finite-horizon convergence dichotomy for DCGD (Average) with `0 < α ≤ π / 2`. -/
theorem dcgdAvg_convergence_nonconvex {α : ℝ} {T : ℕ} (hr : Differentiable ℝ L_r)
    (hb : Differentiable ℝ L_b) (hL : 0 < L_smooth)
    (hlip : ∀ x y, ‖∇ (L_r + L_b) x - ∇ (L_r + L_b) y‖ ≤ L_smooth * ‖x - y‖)
    (hlam_pos : 0 < lam) (hlam_le : lam ≤ 1 / (2 * L_smooth)) (hα0 : 0 < α)
    (hαpi : α ≤ Real.pi / 2) (hbdd : BddBelow (Set.range (L_r + L_b)))
    (hstep : ∀ t ≤ T, IsParetoStationary L_r L_b (θ t) ∨
      Real.pi - α < InnerProductGeometry.angle (∇ L_r (θ t)) (∇ L_b (θ t)) ∨
      θ (t + 1) = θ t - lam • dcgdAvgDir (∇ L_r (θ t)) (∇ L_b (θ t))) :
    (∃ t ≤ T, IsParetoStationary L_r L_b (θ t) ∨
      Real.pi - α < InnerProductGeometry.angle (∇ L_r (θ t)) (∇ L_b (θ t))) ∨
      ((T + 1 : ℝ)⁻¹) * ∑ t ∈ Finset.range (T + 1), ‖∇ (L_r + L_b) (θ t)‖ ^ 2 ≤
        4 * ((L_r + L_b) (θ 0) - ⨅ x, (L_r + L_b) x) /
          (lam * (1 / 2 * Real.cos (Real.pi / 2 - α)) ^ 2 * (T + 1)) :=
  dcgd_dir_convergence_nonconvex hr hb hL hlip hlam_pos hlam_le
    (mul_pos (by norm_num)
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hαpi], by linarith⟩))
    hbdd two_mul_inner_add_sub_norm_sq_dcgdAvgDir (fun _ _ hφ ↦ norm_dcgdAvgDir_ge hα0.le hφ)
    hstep
/-- Finite-horizon convergence dichotomy for DCGD (Center) with `0 < α ≤ π / 2`. -/
theorem dcgdCenter_convergence_nonconvex {α : ℝ} {T : ℕ} (hr : Differentiable ℝ L_r)
    (hb : Differentiable ℝ L_b) (hL : 0 < L_smooth)
    (hlip : ∀ x y, ‖∇ (L_r + L_b) x - ∇ (L_r + L_b) y‖ ≤ L_smooth * ‖x - y‖)
    (hlam_pos : 0 < lam) (hlam_le : lam ≤ 1 / (2 * L_smooth)) (hα0 : 0 < α)
    (hαpi : α ≤ Real.pi / 2) (hbdd : BddBelow (Set.range (L_r + L_b)))
    (hstep : ∀ t ≤ T, IsParetoStationary L_r L_b (θ t) ∨
      Real.pi - α < InnerProductGeometry.angle (∇ L_r (θ t)) (∇ L_b (θ t)) ∨
      θ (t + 1) = θ t - lam • dcgdCenterDir (∇ L_r (θ t)) (∇ L_b (θ t))) :
    (∃ t ≤ T, IsParetoStationary L_r L_b (θ t) ∨
      Real.pi - α < InnerProductGeometry.angle (∇ L_r (θ t)) (∇ L_b (θ t))) ∨
      ((T + 1 : ℝ)⁻¹) * ∑ t ∈ Finset.range (T + 1), ‖∇ (L_r + L_b) (θ t)‖ ^ 2 ≤
        4 * ((L_r + L_b) (θ 0) - ⨅ x, (L_r + L_b) x) /
          (lam * (Real.cos ((Real.pi - α) / 2)) ^ 2 * (T + 1)) :=
  dcgd_dir_convergence_nonconvex hr hb hL hlip hlam_pos hlam_le
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hαpi], by linarith⟩) hbdd
    two_mul_inner_add_sub_norm_sq_dcgdCenterDir (fun _ _ hφ ↦ norm_dcgdCenterDir_ge hα0.le hφ)
    hstep
/-- Unconditional cluster-point convergence for DCGD (Projection) with `α = 0`. -/
theorem dcgdProj_clusterPt_isParetoStationary {θStar : E} (hr : Differentiable ℝ L_r)
    (hb : Differentiable ℝ L_b) (hL : 0 < L_smooth)
    (hlip : ∀ x y, ‖∇ (L_r + L_b) x - ∇ (L_r + L_b) y‖ ≤ L_smooth * ‖x - y‖)
    (hlam_pos : 0 < lam) (hlam_le : lam ≤ 1 / (2 * L_smooth))
    (hbdd : BddBelow (Set.range (L_r + L_b)))
    (hstep : ∀ t, θ (t + 1) = θ t - lam • dcgdProjDir (∇ L_r (θ t)) (∇ L_b (θ t)))
    (hclust : MapClusterPt θStar atTop θ) (hcr : ContinuousAt (∇ L_r) θStar)
    (hcb : ContinuousAt (∇ L_b) θStar) : IsParetoStationary L_r L_b θStar :=
  clusterPt_isParetoStationary_of_dir (fun α hα0 hαpi ↦ ⟨Real.cos (Real.pi / 2 - α),
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hαpi], by linarith⟩,
      fun _ _ hφ ↦ norm_dcgdProjDir_ge hα0.le hφ⟩)
    (dcgdProj_tendsto_dir_norm_zero hr hb hL hlip hlam_pos hlam_le hbdd hstep) hclust hcr hcb
/-- Unconditional cluster-point convergence for DCGD (Average) with `α = 0`. -/
theorem dcgdAvg_clusterPt_isParetoStationary {θStar : E} (hr : Differentiable ℝ L_r)
    (hb : Differentiable ℝ L_b) (hL : 0 < L_smooth)
    (hlip : ∀ x y, ‖∇ (L_r + L_b) x - ∇ (L_r + L_b) y‖ ≤ L_smooth * ‖x - y‖)
    (hlam_pos : 0 < lam) (hlam_le : lam ≤ 1 / (2 * L_smooth))
    (hbdd : BddBelow (Set.range (L_r + L_b)))
    (hstep : ∀ t, θ (t + 1) = θ t - lam • dcgdAvgDir (∇ L_r (θ t)) (∇ L_b (θ t)))
    (hclust : MapClusterPt θStar atTop θ) (hcr : ContinuousAt (∇ L_r) θStar)
    (hcb : ContinuousAt (∇ L_b) θStar) : IsParetoStationary L_r L_b θStar :=
  clusterPt_isParetoStationary_of_dir (fun α hα0 hαpi ↦ ⟨1 / 2 * Real.cos (Real.pi / 2 - α),
      mul_pos (by norm_num)
        (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hαpi], by linarith⟩),
      fun _ _ hφ ↦ norm_dcgdAvgDir_ge hα0.le hφ⟩)
    (dcgdAvg_tendsto_dir_norm_zero hr hb hL hlip hlam_pos hlam_le hbdd hstep) hclust hcr hcb
/-- Unconditional cluster-point convergence for DCGD (Center) with `α = 0`. -/
theorem dcgdCenter_clusterPt_isParetoStationary {θStar : E} (hr : Differentiable ℝ L_r)
    (hb : Differentiable ℝ L_b) (hL : 0 < L_smooth)
    (hlip : ∀ x y, ‖∇ (L_r + L_b) x - ∇ (L_r + L_b) y‖ ≤ L_smooth * ‖x - y‖)
    (hlam_pos : 0 < lam) (hlam_le : lam ≤ 1 / (2 * L_smooth))
    (hbdd : BddBelow (Set.range (L_r + L_b)))
    (hstep : ∀ t, θ (t + 1) = θ t - lam • dcgdCenterDir (∇ L_r (θ t)) (∇ L_b (θ t)))
    (hclust : MapClusterPt θStar atTop θ) (hcr : ContinuousAt (∇ L_r) θStar)
    (hcb : ContinuousAt (∇ L_b) θStar) : IsParetoStationary L_r L_b θStar :=
  clusterPt_isParetoStationary_of_dir (fun α hα0 hαpi ↦ ⟨Real.cos ((Real.pi - α) / 2),
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hαpi], by linarith⟩,
      fun _ _ hφ ↦ norm_dcgdCenterDir_ge hα0.le hφ⟩)
    (dcgdCenter_tendsto_dir_norm_zero hr hb hL hlip hlam_pos hlam_le hbdd hstep) hclust hcr hcb

end AlgorithmConvergence

/-! ### Algorithmic rollouts: Base, Projection, Average, Center, Adam, and Loss Balancing -/

section Rollouts

section BaseAndStopping

/-- Base DCGD rollout iterating `θ (t + 1) = θ t - lam • dir t (θ t)` from `θ₀`. -/
def dcgdBaseRollout {E : Type*} [Sub E] [SMul ℝ E]
    (lam : ℝ) (dir : ℕ → E → E) (θ₀ : E) : ℕ → E := Nat.rec θ₀ fun t θ ↦ θ - lam • dir t θ
theorem dcgdBaseRollout_def {E : Type*} [Sub E] [SMul ℝ E] (lam : ℝ) (dir : ℕ → E → E) (θ₀ : E) :
    dcgdBaseRollout lam dir θ₀ = Nat.rec θ₀ (fun t θ ↦ θ - lam • dir t θ) := rfl
@[simp, grind =] theorem dcgdBaseRollout_zero {E : Type*} [Sub E] [SMul ℝ E]
    (lam : ℝ) (dir : ℕ → E → E) (θ₀ : E) : dcgdBaseRollout lam dir θ₀ 0 = θ₀ := rfl
@[simp, grind =] theorem dcgdBaseRollout_succ {E : Type*} [Sub E] [SMul ℝ E]
    (lam : ℝ) (dir : ℕ → E → E) (θ₀ : E) (t : ℕ) : dcgdBaseRollout lam dir θ₀ (t + 1) =
      dcgdBaseRollout lam dir θ₀ t - lam • dir t (dcgdBaseRollout lam dir θ₀ t) := rfl

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- When `dir` selects from `subConeG`, every step of `dcgdBaseRollout` lies in `dualCone`. -/
theorem dcgdBaseRollout_mem_dualCone (L_r L_b : E → ℝ) (lam : ℝ) (dir : ℕ → E → E) (θ₀ : E)
    (hdir : ∀ t θ, dir t θ ∈ subConeG (∇ L_r θ) (∇ L_b θ)) (t : ℕ) :
    dir t (dcgdBaseRollout lam dir θ₀ t) ∈ dualCone (gradRayCone
      (∇ L_r (dcgdBaseRollout lam dir θ₀ t)) (∇ L_b (dcgdBaseRollout lam dir θ₀ t))) :=
  subConeG_subset_dualCone _ _ (hdir t _)

/-- Nonconvex convergence dichotomy applied directly to `dcgdBaseRollout`. -/
theorem dcgdBaseRollout_convergence_nonconvex {L_r L_b : E → ℝ} {dir : ℕ → E → E} {θ₀ : E}
    {L_smooth lam M : ℝ} {T : ℕ} (hr : Differentiable ℝ L_r) (hb : Differentiable ℝ L_b)
    (hL : 0 < L_smooth) (hlip : ∀ x y, ‖∇ (L_r + L_b) x - ∇ (L_r + L_b) y‖ ≤ L_smooth * ‖x - y‖)
    (hlam_pos : 0 < lam) (hlam_le : lam ≤ 1 / (2 * L_smooth)) (hM : 0 < M)
    (hbdd : BddBelow (Set.range (L_r + L_b)))
    (hcond1 : ∀ t ≤ T, 0 ≤ 2 * ⟪∇ (L_r + L_b) (dcgdBaseRollout lam dir θ₀ t),
        dir t (dcgdBaseRollout lam dir θ₀ t)⟫ - ‖dir t (dcgdBaseRollout lam dir θ₀ t)‖ ^ 2)
    (hcond2 : ∀ t ≤ T, M * ‖∇ (L_r + L_b) (dcgdBaseRollout lam dir θ₀ t)‖ ≤
        ‖dir t (dcgdBaseRollout lam dir θ₀ t)‖) :
    (∃ t ≤ T, IsParetoStationary L_r L_b (dcgdBaseRollout lam dir θ₀ t)) ∨
      ((T + 1 : ℝ)⁻¹) * ∑ t ∈ Finset.range (T + 1),
          ‖∇ (L_r + L_b) (dcgdBaseRollout lam dir θ₀ t)‖ ^ 2 ≤
        4 * ((L_r + L_b) θ₀ - ⨅ x, (L_r + L_b) x) / (lam * M ^ 2 * (T + 1)) :=
  dcgd_convergence_nonconvex (gDual := fun t ↦ dir t (dcgdBaseRollout lam dir θ₀ t)) hr hb hL hlip
    hlam_pos hlam_le hM hbdd
    (fun t ht ↦ Or.inr ⟨dcgdBaseRollout_succ lam dir θ₀ t, hcond1 t ht, hcond2 t ht⟩)

/-- Stopping predicate for DCGD rollouts (`π - alpha < angle` or `‖∇ (L_r + L_b) θ‖ < eps`). -/
noncomputable def IsDCGDStopCond (L_r L_b : E → ℝ) (eps alpha : ℝ) (θ : E) : Prop :=
  Real.pi - alpha < InnerProductGeometry.angle (∇ L_r θ) (∇ L_b θ) ∨ ‖∇ (L_r + L_b) θ‖ < eps
theorem isDCGDStopCond_def (L_r L_b : E → ℝ) (eps alpha : ℝ) (θ : E) :
    IsDCGDStopCond L_r L_b eps alpha θ = (Real.pi - alpha <
      InnerProductGeometry.angle (∇ L_r θ) (∇ L_b θ) ∨ ‖∇ (L_r + L_b) θ‖ < eps) := rfl
@[simp, grind =] theorem isDCGDStopCond_iff {L_r L_b : E → ℝ} {eps alpha : ℝ} {θ : E} :
    IsDCGDStopCond L_r L_b eps alpha θ ↔ Real.pi - alpha <
      InnerProductGeometry.angle (∇ L_r θ) (∇ L_b θ) ∨ ‖∇ (L_r + L_b) θ‖ < eps := Iff.rfl
theorem isDCGDStopCond_iff_le_pi (L_r L_b : E → ℝ) (eps alpha : ℝ) (θ : E) :
    IsDCGDStopCond L_r L_b eps alpha θ ↔
      (Real.pi - alpha < InnerProductGeometry.angle (∇ L_r θ) (∇ L_b θ) ∧
          InnerProductGeometry.angle (∇ L_r θ) (∇ L_b θ) ≤ Real.pi) ∨
        ‖∇ (L_r + L_b) θ‖ < eps := by
  simp only [isDCGDStopCond_iff, InnerProductGeometry.angle_le_pi, and_true]
theorem not_isDCGDStopCond_zero (L_r L_b : E → ℝ) (θ : E) :
    ¬ IsDCGDStopCond L_r L_b 0 0 θ := by
  rw [isDCGDStopCond_iff, sub_zero]; rintro (hang | hnorm)
  · exact absurd hang (not_lt.mpr (InnerProductGeometry.angle_le_pi _ _))
  · exact absurd hnorm (not_lt.mpr (norm_nonneg _))
theorem isDCGDStopCond_zero_eq_false (L_r L_b : E → ℝ) (θ : E) :
    IsDCGDStopCond L_r L_b 0 0 θ = False := eq_false (not_isDCGDStopCond_zero L_r L_b θ)

/-- Direction selector guarded by `IsDCGDStopCond`: freezes at `0` once stopped. -/
noncomputable def dcgdStoppedDir (L_r L_b : E → ℝ) (eps alpha : ℝ) (dir : E → E → E) (θ : E) :
    E := @ite E (IsDCGDStopCond L_r L_b eps alpha θ) (Classical.propDecidable _) 0
    (dir (∇ L_r θ) (∇ L_b θ))
theorem dcgdStoppedDir_def (L_r L_b : E → ℝ) (eps alpha : ℝ) (dir : E → E → E) (θ : E)
    [Decidable (IsDCGDStopCond L_r L_b eps alpha θ)] : dcgdStoppedDir L_r L_b eps alpha dir θ =
      if IsDCGDStopCond L_r L_b eps alpha θ then 0 else dir (∇ L_r θ) (∇ L_b θ) := by
  dsimp [dcgdStoppedDir]; congr
/-- Evaluation of `dcgdStoppedDir` when the stopping condition holds. -/
theorem dcgdStoppedDir_of_stop {L_r L_b : E → ℝ} {eps alpha : ℝ} (dir : E → E → E) {θ : E}
    (h : IsDCGDStopCond L_r L_b eps alpha θ) : dcgdStoppedDir L_r L_b eps alpha dir θ = 0 := by
  classical rw [dcgdStoppedDir_def, ite_eq_left_iff]; exact fun hc ↦ absurd h hc
/-- Evaluation of `dcgdStoppedDir` when the stopping condition does not hold. -/
theorem dcgdStoppedDir_of_not_stop {L_r L_b : E → ℝ} {eps alpha : ℝ} (dir : E → E → E) {θ : E}
    (h : ¬ IsDCGDStopCond L_r L_b eps alpha θ) :
    dcgdStoppedDir L_r L_b eps alpha dir θ = dir (∇ L_r θ) (∇ L_b θ) := by
  classical rw [dcgdStoppedDir_def, ite_eq_right_iff]; exact fun hc ↦ absurd hc h
@[simp, grind =] theorem dcgdStoppedDir_zero_threshold (L_r L_b : E → ℝ) (dir : E → E → E)
    (θ : E) : dcgdStoppedDir L_r L_b 0 0 dir θ = dir (∇ L_r θ) (∇ L_b θ) :=
  dcgdStoppedDir_of_not_stop dir (not_isDCGDStopCond_zero L_r L_b θ)
/-- If `dir` always lies in `dualCone`, then so does `dcgdStoppedDir`. -/
theorem dcgdStoppedDir_mem_dualCone {L_r L_b : E → ℝ} (eps alpha : ℝ) {dir : E → E → E}
    (hdir : ∀ gR gB : E, dir gR gB ∈ dualCone (gradRayCone gR gB)) (θ : E) :
    dcgdStoppedDir L_r L_b eps alpha dir θ ∈ dualCone (gradRayCone (∇ L_r θ) (∇ L_b θ)) := by
  classical rw [dcgdStoppedDir_def]; split_ifs; exacts [(dualCone _).zero_mem, hdir _ _]

/-- Stopped DCGD rollout iterating `dcgdStoppedDir` under `dcgdBaseRollout`. -/
noncomputable def dcgdStoppedRollout (L_r L_b : E → ℝ) (lam eps alpha : ℝ)
    (dir : E → E → E) (θ₀ : E) : ℕ → E :=
  dcgdBaseRollout lam (fun _ θ ↦ dcgdStoppedDir L_r L_b eps alpha dir θ) θ₀
private lemma dcgdStoppedRollout_succ_of_stop (L_r L_b : E → ℝ) (lam eps alpha : ℝ)
    (dir : E → E → E) (θ₀ : E) {t : ℕ}
    (h : IsDCGDStopCond L_r L_b eps alpha (dcgdStoppedRollout L_r L_b lam eps alpha dir θ₀ t)) :
    dcgdStoppedRollout L_r L_b lam eps alpha dir θ₀ (t + 1) =
      dcgdStoppedRollout L_r L_b lam eps alpha dir θ₀ t := by
  have hs := dcgdStoppedDir_of_stop dir h
  rw [dcgdStoppedRollout, dcgdBaseRollout_succ] at *; rw [hs, smul_zero, sub_zero]
private lemma dcgdStoppedRollout_succ_of_not_stop (L_r L_b : E → ℝ) (lam eps alpha : ℝ)
    (dir : E → E → E) (θ₀ : E) {t : ℕ}
    (h : ¬ IsDCGDStopCond L_r L_b eps alpha (dcgdStoppedRollout L_r L_b lam eps alpha dir θ₀ t)) :
    dcgdStoppedRollout L_r L_b lam eps alpha dir θ₀ (t + 1) =
      dcgdStoppedRollout L_r L_b lam eps alpha dir θ₀ t - lam •
        dir (∇ L_r (dcgdStoppedRollout L_r L_b lam eps alpha dir θ₀ t))
          (∇ L_b (dcgdStoppedRollout L_r L_b lam eps alpha dir θ₀ t)) := by
  have hs := dcgdStoppedDir_of_not_stop dir h
  rw [dcgdStoppedRollout, dcgdBaseRollout_succ] at *; rw [hs]
private lemma dcgdStoppedRollout_convergence {L_r L_b : E → ℝ} {dir : E → E → E} {θ₀ : E}
    {L_smooth lam eps alpha M : ℝ} {T : ℕ} (hr : Differentiable ℝ L_r) (hb : Differentiable ℝ L_b)
    (hL : 0 < L_smooth) (hlip : ∀ x y, ‖∇ (L_r + L_b) x - ∇ (L_r + L_b) y‖ ≤ L_smooth * ‖x - y‖)
    (hlam_pos : 0 < lam) (hlam_le : lam ≤ 1 / (2 * L_smooth)) (hM : 0 < M)
    (hbdd : BddBelow (Set.range (L_r + L_b)))
    (hcond1 : ∀ gR gB : E, 0 ≤ 2 * ⟪gR + gB, dir gR gB⟫ - ‖dir gR gB‖ ^ 2)
    (hcond2 : ∀ gR gB : E, InnerProductGeometry.angle gR gB ≤ Real.pi - alpha →
      M * ‖gR + gB‖ ≤ ‖dir gR gB‖) :
    (∃ t ≤ T, IsParetoStationary L_r L_b (dcgdStoppedRollout L_r L_b lam eps alpha dir θ₀ t) ∨
      IsDCGDStopCond L_r L_b eps alpha (dcgdStoppedRollout L_r L_b lam eps alpha dir θ₀ t)) ∨
      ((T + 1 : ℝ)⁻¹) * ∑ t ∈ Finset.range (T + 1), ‖∇ (L_r + L_b)
          (dcgdStoppedRollout L_r L_b lam eps alpha dir θ₀ t)‖ ^ 2 ≤
        4 * ((L_r + L_b) θ₀ - ⨅ x, (L_r + L_b) x) / (lam * M ^ 2 * (T + 1)) := by
  set θ := dcgdStoppedRollout L_r L_b lam eps alpha dir θ₀
  by_cases hstop :
      ∃ t ≤ T, IsParetoStationary L_r L_b (θ t) ∨ IsDCGDStopCond L_r L_b eps alpha (θ t)
  · exact Or.inl hstop
  · refine Or.inr ?_
    have hall : ∀ t ≤ T, θ (t + 1) = θ t - lam • dir (∇ L_r (θ t)) (∇ L_b (θ t)) ∧
        0 ≤ 2 * ⟪∇ (L_r + L_b) (θ t), dir (∇ L_r (θ t)) (∇ L_b (θ t))⟫ -
          ‖dir (∇ L_r (θ t)) (∇ L_b (θ t))‖ ^ 2 ∧
        M * ‖∇ (L_r + L_b) (θ t)‖ ≤ ‖dir (∇ L_r (θ t)) (∇ L_b (θ t))‖ := by
      intro t ht
      have hnot : ¬ IsDCGDStopCond L_r L_b eps alpha (θ t) := fun hs ↦ hstop ⟨t, ht, Or.inr hs⟩
      have hang : InnerProductGeometry.angle (∇ L_r (θ t)) (∇ L_b (θ t)) ≤ Real.pi - alpha :=
        not_lt.mp (fun hlt ↦ hnot (Or.inl hlt))
      refine ⟨dcgdStoppedRollout_succ_of_not_stop L_r L_b lam eps alpha dir θ₀ hnot, ?_, ?_⟩
      · rw [TauCeti.gradient_add (hr (θ t)) (hb (θ t))]; exact hcond1 _ _
      · rw [TauCeti.gradient_add (hr (θ t)) (hb (θ t))]; exact hcond2 _ _ hang
    exact dcgd_ergodic_rate hr hb hL hlip hlam_pos hlam_le hM hbdd
      (fun t ht ↦ (hall t ht).1) (fun t ht ↦ (hall t ht).2.1) (fun t ht ↦ (hall t ht).2.2)

end BaseAndStopping

section SpecificRollouts

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {L_r L_b : E → ℝ}

/-- DCGD (Projection) rollout with learning rate `lam` and stopping thresholds `eps`, `alpha`. -/
noncomputable def dcgdProjRollout (L_r L_b : E → ℝ) (lam eps alpha : ℝ) (θ₀ : E) : ℕ → E :=
  dcgdStoppedRollout L_r L_b lam eps alpha dcgdProjDir θ₀
theorem dcgdProjRollout_def (L_r L_b : E → ℝ) (lam eps alpha : ℝ) (θ₀ : E) :
    dcgdProjRollout L_r L_b lam eps alpha θ₀ =
      dcgdStoppedRollout L_r L_b lam eps alpha dcgdProjDir θ₀ := rfl
@[simp, grind =] theorem dcgdProjRollout_zero (L_r L_b : E → ℝ) (lam eps alpha : ℝ) (θ₀ : E) :
    dcgdProjRollout L_r L_b lam eps alpha θ₀ 0 = θ₀ := rfl
theorem dcgdProjRollout_succ_of_stop (lam eps alpha : ℝ) (θ₀ : E) {t : ℕ}
    (h : IsDCGDStopCond L_r L_b eps alpha (dcgdProjRollout L_r L_b lam eps alpha θ₀ t)) :
    dcgdProjRollout L_r L_b lam eps alpha θ₀ (t + 1) = dcgdProjRollout L_r L_b lam eps alpha θ₀ t :=
  dcgdStoppedRollout_succ_of_stop L_r L_b lam eps alpha dcgdProjDir θ₀ h
theorem dcgdProjRollout_succ_of_not_stop (lam eps alpha : ℝ) (θ₀ : E) {t : ℕ}
    (h : ¬ IsDCGDStopCond L_r L_b eps alpha (dcgdProjRollout L_r L_b lam eps alpha θ₀ t)) :
    dcgdProjRollout L_r L_b lam eps alpha θ₀ (t + 1) =
      dcgdProjRollout L_r L_b lam eps alpha θ₀ t - lam • dcgdProjDir
        (∇ L_r (dcgdProjRollout L_r L_b lam eps alpha θ₀ t))
        (∇ L_b (dcgdProjRollout L_r L_b lam eps alpha θ₀ t)) :=
  dcgdStoppedRollout_succ_of_not_stop L_r L_b lam eps alpha dcgdProjDir θ₀ h
@[simp, grind =] theorem dcgdProjRollout_succ_zero_threshold (L_r L_b : E → ℝ) (lam : ℝ)
    (θ₀ : E) (t : ℕ) : dcgdProjRollout L_r L_b lam 0 0 θ₀ (t + 1) =
      dcgdProjRollout L_r L_b lam 0 0 θ₀ t - lam • dcgdProjDir
        (∇ L_r (dcgdProjRollout L_r L_b lam 0 0 θ₀ t))
        (∇ L_b (dcgdProjRollout L_r L_b lam 0 0 θ₀ t)) := by
  simp [dcgdProjRollout, dcgdStoppedRollout]
/-- Every step of `dcgdProjRollout` uses a direction in `dualCone`. -/
theorem dcgdProjRollout_dir_mem_dualCone (lam eps alpha : ℝ) (θ₀ : E) (t : ℕ) :
    dcgdStoppedDir L_r L_b eps alpha dcgdProjDir (dcgdProjRollout L_r L_b lam eps alpha θ₀ t) ∈
      dualCone (gradRayCone (∇ L_r (dcgdProjRollout L_r L_b lam eps alpha θ₀ t))
        (∇ L_b (dcgdProjRollout L_r L_b lam eps alpha θ₀ t))) :=
  dcgdStoppedDir_mem_dualCone eps alpha dcgdProjDir_mem_dualCone _
/-- Finite-horizon convergence dichotomy for `dcgdProjRollout`. -/
theorem dcgdProjRollout_convergence_nonconvex {L_smooth lam eps alpha : ℝ} {θ₀ : E} {T : ℕ}
    (hr : Differentiable ℝ L_r) (hb : Differentiable ℝ L_b) (hL : 0 < L_smooth)
    (hlip : ∀ x y, ‖∇ (L_r + L_b) x - ∇ (L_r + L_b) y‖ ≤ L_smooth * ‖x - y‖)
    (hlam_pos : 0 < lam) (hlam_le : lam ≤ 1 / (2 * L_smooth)) (hα0 : 0 < alpha)
    (hαpi : alpha ≤ Real.pi / 2) (hbdd : BddBelow (Set.range (L_r + L_b))) :
    (∃ t ≤ T, IsParetoStationary L_r L_b (dcgdProjRollout L_r L_b lam eps alpha θ₀ t) ∨
        IsDCGDStopCond L_r L_b eps alpha (dcgdProjRollout L_r L_b lam eps alpha θ₀ t)) ∨
      ((T + 1 : ℝ)⁻¹) * ∑ t ∈ Finset.range (T + 1),
          ‖∇ (L_r + L_b) (dcgdProjRollout L_r L_b lam eps alpha θ₀ t)‖ ^ 2 ≤
        4 * ((L_r + L_b) θ₀ - ⨅ x, (L_r + L_b) x) /
          (lam * (Real.cos (Real.pi / 2 - alpha)) ^ 2 * (T + 1)) :=
  dcgdStoppedRollout_convergence hr hb hL hlip hlam_pos hlam_le
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hαpi], by linarith⟩) hbdd
    two_mul_inner_add_sub_norm_sq_dcgdProjDir (fun _ _ hφ ↦ norm_dcgdProjDir_ge hα0.le hφ)
/-- Cluster-point convergence of `dcgdProjRollout` at zero thresholds `eps = 0, alpha = 0`. -/
theorem dcgdProjRollout_clusterPt_isParetoStationary {L_smooth lam : ℝ} {θ₀ θStar : E}
    (hr : Differentiable ℝ L_r) (hb : Differentiable ℝ L_b) (hL : 0 < L_smooth)
    (hlip : ∀ x y, ‖∇ (L_r + L_b) x - ∇ (L_r + L_b) y‖ ≤ L_smooth * ‖x - y‖)
    (hlam_pos : 0 < lam) (hlam_le : lam ≤ 1 / (2 * L_smooth))
    (hbdd : BddBelow (Set.range (L_r + L_b)))
    (hclust : MapClusterPt θStar atTop (dcgdProjRollout L_r L_b lam 0 0 θ₀))
    (hcr : ContinuousAt (∇ L_r) θStar) (hcb : ContinuousAt (∇ L_b) θStar) :
    IsParetoStationary L_r L_b θStar :=
  dcgdProj_clusterPt_isParetoStationary hr hb hL hlip hlam_pos hlam_le hbdd
    (dcgdProjRollout_succ_zero_threshold L_r L_b lam θ₀) hclust hcr hcb

/-- DCGD (Average) rollout with learning rate `lam` and stopping thresholds `eps`, `alpha`. -/
noncomputable def dcgdAvgRollout (L_r L_b : E → ℝ) (lam eps alpha : ℝ) (θ₀ : E) : ℕ → E :=
  dcgdStoppedRollout L_r L_b lam eps alpha dcgdAvgDir θ₀
theorem dcgdAvgRollout_def (L_r L_b : E → ℝ) (lam eps alpha : ℝ) (θ₀ : E) :
    dcgdAvgRollout L_r L_b lam eps alpha θ₀ =
      dcgdStoppedRollout L_r L_b lam eps alpha dcgdAvgDir θ₀ := rfl
@[simp, grind =] theorem dcgdAvgRollout_zero (L_r L_b : E → ℝ) (lam eps alpha : ℝ) (θ₀ : E) :
    dcgdAvgRollout L_r L_b lam eps alpha θ₀ 0 = θ₀ := rfl
theorem dcgdAvgRollout_succ_of_stop (lam eps alpha : ℝ) (θ₀ : E) {t : ℕ}
    (h : IsDCGDStopCond L_r L_b eps alpha (dcgdAvgRollout L_r L_b lam eps alpha θ₀ t)) :
    dcgdAvgRollout L_r L_b lam eps alpha θ₀ (t + 1) = dcgdAvgRollout L_r L_b lam eps alpha θ₀ t :=
  dcgdStoppedRollout_succ_of_stop L_r L_b lam eps alpha dcgdAvgDir θ₀ h
theorem dcgdAvgRollout_succ_of_not_stop (lam eps alpha : ℝ) (θ₀ : E) {t : ℕ}
    (h : ¬ IsDCGDStopCond L_r L_b eps alpha (dcgdAvgRollout L_r L_b lam eps alpha θ₀ t)) :
    dcgdAvgRollout L_r L_b lam eps alpha θ₀ (t + 1) =
      dcgdAvgRollout L_r L_b lam eps alpha θ₀ t - lam • dcgdAvgDir
        (∇ L_r (dcgdAvgRollout L_r L_b lam eps alpha θ₀ t))
        (∇ L_b (dcgdAvgRollout L_r L_b lam eps alpha θ₀ t)) :=
  dcgdStoppedRollout_succ_of_not_stop L_r L_b lam eps alpha dcgdAvgDir θ₀ h
@[simp, grind =] theorem dcgdAvgRollout_succ_zero_threshold (L_r L_b : E → ℝ) (lam : ℝ)
    (θ₀ : E) (t : ℕ) : dcgdAvgRollout L_r L_b lam 0 0 θ₀ (t + 1) =
      dcgdAvgRollout L_r L_b lam 0 0 θ₀ t - lam • dcgdAvgDir
        (∇ L_r (dcgdAvgRollout L_r L_b lam 0 0 θ₀ t))
        (∇ L_b (dcgdAvgRollout L_r L_b lam 0 0 θ₀ t)) := by
  simp [dcgdAvgRollout, dcgdStoppedRollout]
/-- Every step of `dcgdAvgRollout` uses a direction in `dualCone`. -/
theorem dcgdAvgRollout_dir_mem_dualCone (lam eps alpha : ℝ) (θ₀ : E) (t : ℕ) :
    dcgdStoppedDir L_r L_b eps alpha dcgdAvgDir (dcgdAvgRollout L_r L_b lam eps alpha θ₀ t) ∈
      dualCone (gradRayCone (∇ L_r (dcgdAvgRollout L_r L_b lam eps alpha θ₀ t))
        (∇ L_b (dcgdAvgRollout L_r L_b lam eps alpha θ₀ t))) :=
  dcgdStoppedDir_mem_dualCone eps alpha dcgdAvgDir_mem_dualCone _
/-- Finite-horizon convergence dichotomy for `dcgdAvgRollout`. -/
theorem dcgdAvgRollout_convergence_nonconvex {L_smooth lam eps alpha : ℝ} {θ₀ : E} {T : ℕ}
    (hr : Differentiable ℝ L_r) (hb : Differentiable ℝ L_b) (hL : 0 < L_smooth)
    (hlip : ∀ x y, ‖∇ (L_r + L_b) x - ∇ (L_r + L_b) y‖ ≤ L_smooth * ‖x - y‖)
    (hlam_pos : 0 < lam) (hlam_le : lam ≤ 1 / (2 * L_smooth)) (hα0 : 0 < alpha)
    (hαpi : alpha ≤ Real.pi / 2) (hbdd : BddBelow (Set.range (L_r + L_b))) :
    (∃ t ≤ T, IsParetoStationary L_r L_b (dcgdAvgRollout L_r L_b lam eps alpha θ₀ t) ∨
        IsDCGDStopCond L_r L_b eps alpha (dcgdAvgRollout L_r L_b lam eps alpha θ₀ t)) ∨
      ((T + 1 : ℝ)⁻¹) * ∑ t ∈ Finset.range (T + 1),
          ‖∇ (L_r + L_b) (dcgdAvgRollout L_r L_b lam eps alpha θ₀ t)‖ ^ 2 ≤
        4 * ((L_r + L_b) θ₀ - ⨅ x, (L_r + L_b) x) /
          (lam * (1 / 2 * Real.cos (Real.pi / 2 - alpha)) ^ 2 * (T + 1)) :=
  dcgdStoppedRollout_convergence hr hb hL hlip hlam_pos hlam_le
    (mul_pos (by norm_num)
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hαpi], by linarith⟩))
    hbdd two_mul_inner_add_sub_norm_sq_dcgdAvgDir (fun _ _ hφ ↦ norm_dcgdAvgDir_ge hα0.le hφ)
/-- Cluster-point convergence of `dcgdAvgRollout` at zero thresholds `eps = 0, alpha = 0`. -/
theorem dcgdAvgRollout_clusterPt_isParetoStationary {L_smooth lam : ℝ} {θ₀ θStar : E}
    (hr : Differentiable ℝ L_r) (hb : Differentiable ℝ L_b) (hL : 0 < L_smooth)
    (hlip : ∀ x y, ‖∇ (L_r + L_b) x - ∇ (L_r + L_b) y‖ ≤ L_smooth * ‖x - y‖)
    (hlam_pos : 0 < lam) (hlam_le : lam ≤ 1 / (2 * L_smooth))
    (hbdd : BddBelow (Set.range (L_r + L_b)))
    (hclust : MapClusterPt θStar atTop (dcgdAvgRollout L_r L_b lam 0 0 θ₀))
    (hcr : ContinuousAt (∇ L_r) θStar) (hcb : ContinuousAt (∇ L_b) θStar) :
    IsParetoStationary L_r L_b θStar :=
  dcgdAvg_clusterPt_isParetoStationary hr hb hL hlip hlam_pos hlam_le hbdd
    (dcgdAvgRollout_succ_zero_threshold L_r L_b lam θ₀) hclust hcr hcb

/-- DCGD (Center) rollout with learning rate `lam` and stopping thresholds `eps`, `alpha`. -/
noncomputable def dcgdCenterRollout (L_r L_b : E → ℝ) (lam eps alpha : ℝ) (θ₀ : E) : ℕ → E :=
  dcgdStoppedRollout L_r L_b lam eps alpha dcgdCenterDir θ₀
theorem dcgdCenterRollout_def (L_r L_b : E → ℝ) (lam eps alpha : ℝ) (θ₀ : E) :
    dcgdCenterRollout L_r L_b lam eps alpha θ₀ =
      dcgdStoppedRollout L_r L_b lam eps alpha dcgdCenterDir θ₀ := rfl
@[simp, grind =] theorem dcgdCenterRollout_zero (L_r L_b : E → ℝ) (lam eps alpha : ℝ) (θ₀ : E) :
    dcgdCenterRollout L_r L_b lam eps alpha θ₀ 0 = θ₀ := rfl
theorem dcgdCenterRollout_succ_of_stop (lam eps alpha : ℝ) (θ₀ : E) {t : ℕ}
    (h : IsDCGDStopCond L_r L_b eps alpha (dcgdCenterRollout L_r L_b lam eps alpha θ₀ t)) :
    dcgdCenterRollout L_r L_b lam eps alpha θ₀ (t + 1) =
      dcgdCenterRollout L_r L_b lam eps alpha θ₀ t :=
  dcgdStoppedRollout_succ_of_stop L_r L_b lam eps alpha dcgdCenterDir θ₀ h
theorem dcgdCenterRollout_succ_of_not_stop (lam eps alpha : ℝ) (θ₀ : E) {t : ℕ}
    (h : ¬ IsDCGDStopCond L_r L_b eps alpha (dcgdCenterRollout L_r L_b lam eps alpha θ₀ t)) :
    dcgdCenterRollout L_r L_b lam eps alpha θ₀ (t + 1) =
      dcgdCenterRollout L_r L_b lam eps alpha θ₀ t - lam • dcgdCenterDir
        (∇ L_r (dcgdCenterRollout L_r L_b lam eps alpha θ₀ t))
        (∇ L_b (dcgdCenterRollout L_r L_b lam eps alpha θ₀ t)) :=
  dcgdStoppedRollout_succ_of_not_stop L_r L_b lam eps alpha dcgdCenterDir θ₀ h
@[simp, grind =] theorem dcgdCenterRollout_succ_zero_threshold (L_r L_b : E → ℝ) (lam : ℝ)
    (θ₀ : E) (t : ℕ) : dcgdCenterRollout L_r L_b lam 0 0 θ₀ (t + 1) =
      dcgdCenterRollout L_r L_b lam 0 0 θ₀ t - lam • dcgdCenterDir
        (∇ L_r (dcgdCenterRollout L_r L_b lam 0 0 θ₀ t))
        (∇ L_b (dcgdCenterRollout L_r L_b lam 0 0 θ₀ t)) := by
  simp [dcgdCenterRollout, dcgdStoppedRollout]
/-- Every step of `dcgdCenterRollout` uses a direction in `dualCone`. -/
theorem dcgdCenterRollout_dir_mem_dualCone (lam eps alpha : ℝ) (θ₀ : E) (t : ℕ) :
    dcgdStoppedDir L_r L_b eps alpha dcgdCenterDir
        (dcgdCenterRollout L_r L_b lam eps alpha θ₀ t) ∈
      dualCone (gradRayCone (∇ L_r (dcgdCenterRollout L_r L_b lam eps alpha θ₀ t))
        (∇ L_b (dcgdCenterRollout L_r L_b lam eps alpha θ₀ t))) :=
  dcgdStoppedDir_mem_dualCone eps alpha dcgdCenterDir_mem_dualCone _
/-- Finite-horizon convergence dichotomy for `dcgdCenterRollout`. -/
theorem dcgdCenterRollout_convergence_nonconvex {L_smooth lam eps alpha : ℝ} {θ₀ : E} {T : ℕ}
    (hr : Differentiable ℝ L_r) (hb : Differentiable ℝ L_b) (hL : 0 < L_smooth)
    (hlip : ∀ x y, ‖∇ (L_r + L_b) x - ∇ (L_r + L_b) y‖ ≤ L_smooth * ‖x - y‖)
    (hlam_pos : 0 < lam) (hlam_le : lam ≤ 1 / (2 * L_smooth)) (hα0 : 0 < alpha)
    (hαpi : alpha ≤ Real.pi / 2) (hbdd : BddBelow (Set.range (L_r + L_b))) :
    (∃ t ≤ T, IsParetoStationary L_r L_b (dcgdCenterRollout L_r L_b lam eps alpha θ₀ t) ∨
        IsDCGDStopCond L_r L_b eps alpha (dcgdCenterRollout L_r L_b lam eps alpha θ₀ t)) ∨
      ((T + 1 : ℝ)⁻¹) * ∑ t ∈ Finset.range (T + 1),
          ‖∇ (L_r + L_b) (dcgdCenterRollout L_r L_b lam eps alpha θ₀ t)‖ ^ 2 ≤
        4 * ((L_r + L_b) θ₀ - ⨅ x, (L_r + L_b) x) /
          (lam * (Real.cos ((Real.pi - alpha) / 2)) ^ 2 * (T + 1)) :=
  dcgdStoppedRollout_convergence hr hb hL hlip hlam_pos hlam_le
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hαpi], by linarith⟩) hbdd
    two_mul_inner_add_sub_norm_sq_dcgdCenterDir (fun _ _ hφ ↦ norm_dcgdCenterDir_ge hα0.le hφ)
/-- Cluster-point convergence of `dcgdCenterRollout` at zero thresholds `eps = 0, alpha = 0`. -/
theorem dcgdCenterRollout_clusterPt_isParetoStationary {L_smooth lam : ℝ} {θ₀ θStar : E}
    (hr : Differentiable ℝ L_r) (hb : Differentiable ℝ L_b) (hL : 0 < L_smooth)
    (hlip : ∀ x y, ‖∇ (L_r + L_b) x - ∇ (L_r + L_b) y‖ ≤ L_smooth * ‖x - y‖)
    (hlam_pos : 0 < lam) (hlam_le : lam ≤ 1 / (2 * L_smooth))
    (hbdd : BddBelow (Set.range (L_r + L_b)))
    (hclust : MapClusterPt θStar atTop (dcgdCenterRollout L_r L_b lam 0 0 θ₀))
    (hcr : ContinuousAt (∇ L_r) θStar) (hcb : ContinuousAt (∇ L_b) θStar) :
    IsParetoStationary L_r L_b θStar :=
  dcgdCenter_clusterPt_isParetoStationary hr hb hL hlip hlam_pos hlam_le hbdd
    (dcgdCenterRollout_succ_zero_threshold L_r L_b lam θ₀) hclust hcr hcb

end SpecificRollouts

section DcgdAdam

variable {ι : Type*} [Fintype ι]

/-- Coordinate gradient vector passed to `Optimization.adamStep` in DCGD with Adam. -/
noncomputable def dcgdAdamGrad (L_r L_b : EuclideanSpace ℝ ι → ℝ)
    (dir : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (θ : ι → ℝ) : ι → ℝ :=
  (dir (∇ L_r (WithLp.toLp 2 θ)) (∇ L_b (WithLp.toLp 2 θ))).ofLp

theorem dcgdAdamGrad_def (L_r L_b : EuclideanSpace ℝ ι → ℝ)
    (dir : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (θ : ι → ℝ) :
    dcgdAdamGrad L_r L_b dir θ =
      (dir (∇ L_r (WithLp.toLp 2 θ)) (∇ L_b (WithLp.toLp 2 θ))).ofLp := rfl
@[simp, grind =] theorem dcgdAdamGrad_apply (L_r L_b : EuclideanSpace ℝ ι → ℝ)
    (dir : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (θ : ι → ℝ) (i : ι) :
    dcgdAdamGrad L_r L_b dir θ i = dir (∇ L_r (WithLp.toLp 2 θ)) (∇ L_b (WithLp.toLp 2 θ)) i := rfl

/-- Closed-loop rollout of DCGD with Adam on `EuclideanSpace ℝ ι`. -/
noncomputable def dcgdAdamRollout (cfg : Optimization.AdamParams) (L_r L_b : EuclideanSpace ℝ ι → ℝ)
    (dir : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (n : ℕ) (θ₀ : EuclideanSpace ℝ ι) : Optimization.AdamState ι :=
  Optimization.adamFeedback cfg (dcgdAdamGrad L_r L_b dir) n θ₀.ofLp

theorem dcgdAdamRollout_def (cfg : Optimization.AdamParams) (L_r L_b : EuclideanSpace ℝ ι → ℝ)
    (dir : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (n : ℕ)
    (θ₀ : EuclideanSpace ℝ ι) : dcgdAdamRollout cfg L_r L_b dir n θ₀ =
      Optimization.adamFeedback cfg (dcgdAdamGrad L_r L_b dir) n θ₀.ofLp := rfl
@[simp, grind =] theorem dcgdAdamRollout_zero (cfg : Optimization.AdamParams)
    (L_r L_b : EuclideanSpace ℝ ι → ℝ)
    (dir : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (θ₀ : EuclideanSpace ℝ ι) :
    dcgdAdamRollout cfg L_r L_b dir 0 θ₀ = Optimization.AdamState.init θ₀.ofLp := rfl
@[simp, grind =] theorem dcgdAdamRollout_succ (cfg : Optimization.AdamParams)
    (L_r L_b : EuclideanSpace ℝ ι → ℝ)
    (dir : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (n : ℕ)
    (θ₀ : EuclideanSpace ℝ ι) : dcgdAdamRollout cfg L_r L_b dir (n + 1) θ₀ =
      Optimization.adamStep cfg (dcgdAdamRollout cfg L_r L_b dir n θ₀)
        (dcgdAdamGrad L_r L_b dir (dcgdAdamRollout cfg L_r L_b dir n θ₀).params) := rfl
@[simp, grind =] theorem dcgdAdamRollout_step (cfg : Optimization.AdamParams)
    (L_r L_b : EuclideanSpace ℝ ι → ℝ)
    (dir : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (n : ℕ)
    (θ₀ : EuclideanSpace ℝ ι) :
    (dcgdAdamRollout cfg L_r L_b dir n θ₀).step = n := by simp [dcgdAdamRollout_def]

/-- Dual-cone membership of the gradient passed to `Optimization.adamStep`. -/
theorem dcgdAdamGrad_toLp_mem_dualCone (L_r L_b : EuclideanSpace ℝ ι → ℝ)
    {dir : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hdir : ∀ gR gB : EuclideanSpace ℝ ι, dir gR gB ∈ dualCone (gradRayCone gR gB)) (θ : ι → ℝ) :
    WithLp.toLp 2 (dcgdAdamGrad L_r L_b dir θ) ∈
      dualCone (gradRayCone (∇ L_r (WithLp.toLp 2 θ)) (∇ L_b (WithLp.toLp 2 θ))) := by
  rw [dcgdAdamGrad_def, WithLp.toLp_ofLp]; exact hdir _ _

/-- Second-moment nonnegativity along `dcgdAdamRollout` under admissible hyperparameters. -/
theorem dcgdAdamRollout_secondMoment_nonneg {cfg : Optimization.AdamParams}
    (hcfg : cfg.IsAdmissible) (L_r L_b : EuclideanSpace ℝ ι → ℝ)
    (dir : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (n : ℕ) (θ₀ : EuclideanSpace ℝ ι) (i : ι) :
    0 ≤ (dcgdAdamRollout cfg L_r L_b dir n θ₀).secondMoment i :=
  Optimization.adamFeedback_secondMoment_nonneg cfg (dcgdAdamGrad L_r L_b dir) n θ₀.ofLp i
    hcfg.beta2_nonneg hcfg.beta2_lt_one.le

/-- Bias-corrected second-moment nonnegativity along `dcgdAdamRollout` (`n ≠ 0`). -/
theorem dcgdAdamRollout_secondMomentHat_nonneg {cfg : Optimization.AdamParams}
    (hcfg : cfg.IsAdmissible) (L_r L_b : EuclideanSpace ℝ ι → ℝ)
    (dir : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    {n : ℕ} (hn : n ≠ 0) (θ₀ : EuclideanSpace ℝ ι) (i : ι) :
    0 ≤ Optimization.adamSecondMomentHat cfg (dcgdAdamRollout cfg L_r L_b dir n θ₀) i :=
  Optimization.adamSecondMomentHat_rollout_init_nonneg cfg (fun _ ↦ dcgdAdamGrad L_r L_b dir)
    n θ₀.ofLp i hcfg.beta2_nonneg hcfg.beta2_lt_one hn

/-- Under equal decay `β₁ = β₂`, every `dcgdAdamRollout` coordinate step stays `< cfg.lr`. -/
theorem dcgdAdamRollout_step_lt_lr_of_beta_eq {cfg : Optimization.AdamParams}
    (hcfg : cfg.IsAdmissible) (hβ : cfg.beta1 = cfg.beta2) (L_r L_b : EuclideanSpace ℝ ι → ℝ)
    (dir : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (n : ℕ) (θ₀ : EuclideanSpace ℝ ι) (i : ι) :
    |(dcgdAdamRollout cfg L_r L_b dir (n + 1) θ₀).params i -
        (dcgdAdamRollout cfg L_r L_b dir n θ₀).params i| < cfg.lr :=
  Optimization.abs_adamRollout_init_step_lt_lr_of_beta_eq cfg
    (fun _ ↦ dcgdAdamGrad L_r L_b dir) n θ₀.ofLp i hcfg hβ

end DcgdAdam

section LossBalancing

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Positive loss balancing weights preserve `dualCone (gradRayCone (β_r • gR) (β_b • gB))`. -/
theorem dualCone_gradRayCone_smul_eq {β_r β_b : ℝ} (hβr : 0 < β_r) (hβb : 0 < β_b) (gR gB : E) :
    dualCone (gradRayCone (β_r • gR) (β_b • gB)) = dualCone (gradRayCone gR gB) := by
  ext v; simp only [mem_dualCone_gradRayCone_iff, real_inner_smul_right]
  constructor <;> rintro ⟨h1, h2⟩
  · exact ⟨nonneg_of_mul_nonneg_right h1 hβr, nonneg_of_mul_nonneg_right h2 hβb⟩
  · exact ⟨mul_nonneg hβr.le h1, mul_nonneg hβb.le h2⟩

/-- DCGD combined with an adaptive loss balancing operator `lb : ℕ → E → ℝ × ℝ`. -/
noncomputable def dcgdLossBalancingRollout (lam : ℝ) (L_r L_b : E → ℝ) (lb : ℕ → E → ℝ × ℝ)
    (dir : E → E → E) (θ₀ : E) : ℕ → E :=
  dcgdBaseRollout lam (fun t θ ↦ let w := lb t θ; dir (w.1 • ∇ L_r θ) (w.2 • ∇ L_b θ)) θ₀
theorem dcgdLossBalancingRollout_def (lam : ℝ) (L_r L_b : E → ℝ) (lb : ℕ → E → ℝ × ℝ)
    (dir : E → E → E) (θ₀ : E) : dcgdLossBalancingRollout lam L_r L_b lb dir θ₀ = dcgdBaseRollout
      lam (fun t θ ↦ let w := lb t θ; dir (w.1 • ∇ L_r θ) (w.2 • ∇ L_b θ)) θ₀ := rfl
@[simp, grind =] theorem dcgdLossBalancingRollout_zero (lam : ℝ) (L_r L_b : E → ℝ)
    (lb : ℕ → E → ℝ × ℝ) (dir : E → E → E) (θ₀ : E) :
    dcgdLossBalancingRollout lam L_r L_b lb dir θ₀ 0 = θ₀ := rfl
@[simp, grind =] theorem dcgdLossBalancingRollout_succ (lam : ℝ) (L_r L_b : E → ℝ)
    (lb : ℕ → E → ℝ × ℝ) (dir : E → E → E) (θ₀ : E) (t : ℕ) :
    dcgdLossBalancingRollout lam L_r L_b lb dir θ₀ (t + 1) =
      dcgdLossBalancingRollout lam L_r L_b lb dir θ₀ t - lam •
        (let w := lb t (dcgdLossBalancingRollout lam L_r L_b lb dir θ₀ t)
         dir (w.1 • ∇ L_r (dcgdLossBalancingRollout lam L_r L_b lb dir θ₀ t))
           (w.2 • ∇ L_b (dcgdLossBalancingRollout lam L_r L_b lb dir θ₀ t))) := rfl

/-- At each step of `dcgdLossBalancingRollout`, a dual-cone selector lies in the weighted cone. -/
theorem dcgdLossBalancing_dir_mem_weighted_dualCone (L_r L_b : E → ℝ) (lb : ℕ → E → ℝ × ℝ)
    {dir : E → E → E} (hdir : ∀ gR gB : E, dir gR gB ∈ dualCone (gradRayCone gR gB))
    (t : ℕ) (θ : E) : dir ((lb t θ).1 • ∇ L_r θ) ((lb t θ).2 • ∇ L_b θ) ∈
      dualCone (gradRayCone ((lb t θ).1 • ∇ L_r θ) ((lb t θ).2 • ∇ L_b θ)) := hdir _ _

/-- Under strictly positive weights, `dcgdLossBalancingRollout` picks directions in `dualCone`. -/
theorem dcgdLossBalancing_dir_mem_dualCone (L_r L_b : E → ℝ) (lb : ℕ → E → ℝ × ℝ)
    {dir : E → E → E} (hdir : ∀ gR gB : E, dir gR gB ∈ dualCone (gradRayCone gR gB))
    {t : ℕ} {θ : E} (hβr : 0 < (lb t θ).1) (hβb : 0 < (lb t θ).2) :
    dir ((lb t θ).1 • ∇ L_r θ) ((lb t θ).2 • ∇ L_b θ) ∈
      dualCone (gradRayCone (∇ L_r θ) (∇ L_b θ)) := by
  rw [← dualCone_gradRayCone_smul_eq hβr hβb]; exact hdir _ _

end LossBalancing

end Rollouts

/-! ### Erratum counterexample and concrete non-vacuity witnesses -/

section CounterexampleAndWitnesses

private lemma hasGradientAt_mul_coord_sq (i : Fin 2) (c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ c * (y i) ^ 2)
      ((2 * c * x i) • EuclideanSpace.single i (1 : ℝ)) x := by
  have h0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y i)
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i).hasFDerivAt
  rw [hasGradientAt_iff_hasFDerivAt]
  refine ((h0.pow 2).const_mul c).congr_fderiv ?_; ext v; simp [EuclideanSpace.inner_single_left]
  ring

/-- Counterexample falsifying the literal `2 / (λ M (T + 1))` bound stated in the paper under all
standing hypotheses. -/
theorem exists_counterexample_paper_thm_4_5 :
    ∃ (L_r L_b : EuclideanSpace ℝ (Fin 2) → ℝ) (θ gDual : ℕ → EuclideanSpace ℝ (Fin 2))
      (L_smooth lam M : ℝ) (T : ℕ),
      Differentiable ℝ L_r ∧ Differentiable ℝ L_b ∧ 0 < L_smooth ∧
        (∀ x y, ‖∇ (L_r + L_b) x - ∇ (L_r + L_b) y‖ ≤ L_smooth * ‖x - y‖) ∧
        0 < lam ∧ lam ≤ 1 / (2 * L_smooth) ∧ 0 < M ∧ BddBelow (Set.range (L_r + L_b)) ∧
        (∀ t ≤ T, θ (t + 1) = θ t - lam • gDual t) ∧
        (∀ t ≤ T, 0 ≤ 2 * ⟪∇ (L_r + L_b) (θ t), gDual t⟫ - ‖gDual t‖ ^ 2) ∧
        (∀ t ≤ T, M * ‖∇ (L_r + L_b) (θ t)‖ ≤ ‖gDual t‖) ∧
        (∀ t ≤ T, ¬ IsParetoStationary L_r L_b (θ t)) ∧
        2 * ((L_r + L_b) (θ 0) - ⨅ x, (L_r + L_b) x) / (lam * M * (T + 1)) <
          ((T + 1 : ℝ)⁻¹) * ∑ t ∈ Finset.range (T + 1), ‖∇ (L_r + L_b) (θ t)‖ ^ 2 := by
  let L_r : EuclideanSpace ℝ (Fin 2) → ℝ := fun θ ↦ (1 / 4 : ℝ) * (θ 0) ^ 2
  let L_b : EuclideanSpace ℝ (Fin 2) → ℝ := fun θ ↦ (1 / 4 : ℝ) * (θ 0) ^ 2
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  let stepDir : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun v ↦ (v 0 * (50 / 169 : ℝ)) • e0 + (v 0 * (120 / 169 : ℝ)) • e1
  let θ : ℕ → EuclideanSpace ℝ (Fin 2) := Nat.rec e0 fun _ v ↦ v - (1 / 2 : ℝ) • stepDir v
  let gDual : ℕ → EuclideanSpace ℝ (Fin 2) := fun t ↦ stepDir (θ t)
  have hr : Differentiable ℝ L_r := fun x ↦
    (hasGradientAt_mul_coord_sq 0 (1 / 4) x).differentiableAt
  have hb : Differentiable ℝ L_b := fun x ↦
    (hasGradientAt_mul_coord_sq 0 (1 / 4) x).differentiableAt
  have hgrad_r : ∀ x, ∇ L_r x = ((1 / 2 : ℝ) * x 0) • e0 := fun x ↦ by
    have h := (hasGradientAt_mul_coord_sq 0 (1 / 4) x).gradient
    have hc : 2 * (1 / 4 : ℝ) * x 0 = (1 / 2 : ℝ) * x 0 := by ring
    rwa [hc] at h
  have hgrad_add : ∀ x, ∇ (L_r + L_b) x = (x 0) • e0 := fun x ↦ by
    rw [TauCeti.gradient_add (hr x) (hb x), hgrad_r x, ← add_smul]; congr 1; ring
  have he00 : ⟪e0, e0⟫ = 1 := by simp [e0]
  have he01 : ⟪e0, e1⟫ = 0 := by simp [e0, e1, EuclideanSpace.inner_single_left]
  have he0_norm : ‖e0‖ = 1 := by simp [e0]
  have he1_norm : ‖e1‖ = 1 := by simp [e1]
  have hcoord0 : ∀ v : EuclideanSpace ℝ (Fin 2), v 0 = ⟪e0, v⟫ := fun v ↦ by
    simpa [e0] using (EuclideanSpace.inner_single_left (𝕜 := ℝ) (0 : Fin 2) (1 : ℝ) v).symm
  have hlip : ∀ x y, ‖∇ (L_r + L_b) x - ∇ (L_r + L_b) y‖ ≤ (1 : ℝ) * ‖x - y‖ := fun x y ↦ by
    rw [hgrad_add x, hgrad_add y, ← sub_smul, norm_smul, Real.norm_eq_abs, he0_norm, mul_one,
      one_mul]
    simpa [PiLp.sub_apply] using (PiLp.norm_apply_le (p := 2) (x - y) 0)
  have hbdd : BddBelow (Set.range (L_r + L_b)) :=
    ⟨0, by rintro _ ⟨x, rfl⟩; simp only [Pi.add_apply]; positivity⟩
  have hinf : ⨅ x, (L_r + L_b) x = 0 := le_antisymm
    ((ciInf_le hbdd 0).trans_eq (by simp [L_r, L_b]))
    (le_ciInf fun x ↦ by simp only [Pi.add_apply]; positivity)
  have hθ0_coord : ∀ t : ℕ, (θ t) 0 = (144 / 169 : ℝ) ^ t := fun t ↦ by
    induction t with
    | zero => rw [hcoord0, show θ 0 = e0 from rfl, he00, pow_zero]
    | succ t ih =>
      change (θ t - (1 / 2 : ℝ) • stepDir (θ t)) 0 = (144 / 169 : ℝ) ^ (t + 1)
      rw [hcoord0, inner_sub_right, real_inner_smul_right, inner_add_right, real_inner_smul_right,
        real_inner_smul_right, he00, he01, ← hcoord0, ih, pow_succ]; ring
  have hgnorm_sq : ∀ t : ℕ, ‖gDual t‖ ^ 2 = ((144 / 169 : ℝ) ^ t) ^ 2 * (100 / 169 : ℝ) :=
    fun t ↦ by
      dsimp only [gDual, stepDir]
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, he0_norm,
        he1_norm, mul_one, mul_one, real_inner_smul_left, real_inner_smul_right, he01, mul_zero,
        mul_zero, sq_abs, sq_abs, hθ0_coord t]; ring
  refine ⟨L_r, L_b, θ, gDual, 1, 1 / 2, 10 / 13, 3, hr, hb, one_pos, hlip, by norm_num,
    by norm_num, by norm_num, hbdd, fun _ _ ↦ rfl, ?_, ?_, ?_, ?_⟩
  · intro t _; rw [hgrad_add (θ t), hθ0_coord t, hgnorm_sq t]
    have hinner : ⟪((144 / 169 : ℝ) ^ t) • e0, gDual t⟫ =
        ((144 / 169 : ℝ) ^ t) ^ 2 * (50 / 169 : ℝ) := by
      simp only [gDual, stepDir, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        he00, he01, mul_one, mul_zero, add_zero, hθ0_coord t]; ring
    rw [hinner]; linarith
  · intro t _; rw [hgrad_add (θ t), hθ0_coord t, norm_smul, Real.norm_eq_abs, he0_norm, mul_one,
      abs_of_nonneg (by positivity)]
    have hsq : ((10 / 13 : ℝ) * (144 / 169 : ℝ) ^ t) ^ 2 ≤ ‖gDual t‖ ^ 2 := by
      rw [hgnorm_sq t]; ring_nf; exact le_rfl
    nlinarith [norm_nonneg (gDual t)]
  · intro t _ ⟨α₁, α₂, h1, h2, hsum, hzero⟩
    rw [hgrad_r (θ t), ← add_smul, hsum, one_smul, hθ0_coord t] at hzero
    have hval := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ ⟪e0, v⟫) hzero
    rw [real_inner_smul_right, he00, mul_one, inner_zero_right] at hval
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) * (144 / 169 : ℝ) ^ t := by positivity
    linarith
  · have hL0 : (L_r + L_b) (θ 0) = 1 / 2 := by
      change (1 / 4 : ℝ) * (θ 0 0) ^ 2 + (1 / 4 : ℝ) * (θ 0 0) ^ 2 = 1 / 2
      rw [hθ0_coord 0]; norm_num
    have hsum_eq : ∑ t ∈ Finset.range (3 + 1), ‖∇ (L_r + L_b) (θ t)‖ ^ 2 =
        ∑ t ∈ Finset.range 4, ((144 / 169 : ℝ) ^ t) ^ 2 := Finset.sum_congr rfl fun t _ ↦ by
      rw [hgrad_add (θ t), hθ0_coord t, norm_smul, Real.norm_eq_abs, he0_norm, mul_one, sq_abs]
    rw [hinf, hL0, hsum_eq, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]; norm_num

/-- Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` for `dcgdProjRollout`, `dcgdAvgRollout`,
`dcgdCenterRollout`, `dcgdAdamRollout`, and `dcgdLossBalancingRollout`. -/
theorem exists_dcgd_convergence_and_adam_witness :
    ∃ (L_r L_b : EuclideanSpace ℝ (Fin 2) → ℝ) (θ₀ : EuclideanSpace ℝ (Fin 2)),
      Differentiable ℝ L_r ∧ Differentiable ℝ L_b ∧
      (∀ x y, ‖∇ (L_r + L_b) x - ∇ (L_r + L_b) y‖ ≤ (2 : ℝ) * ‖x - y‖) ∧
      BddBelow (Set.range (L_r + L_b)) ∧
      Summable (fun t ↦ ‖dcgdProjDir (∇ L_r (dcgdProjRollout L_r L_b (1 / 4) 0 0 θ₀ t))
        (∇ L_b (dcgdProjRollout L_r L_b (1 / 4) 0 0 θ₀ t))‖ ^ 2) ∧
      Summable (fun t ↦ ‖dcgdAvgDir (∇ L_r (dcgdAvgRollout L_r L_b (1 / 4) 0 0 θ₀ t))
        (∇ L_b (dcgdAvgRollout L_r L_b (1 / 4) 0 0 θ₀ t))‖ ^ 2) ∧
      Summable (fun t ↦ ‖dcgdCenterDir (∇ L_r (dcgdCenterRollout L_r L_b (1 / 4) 0 0 θ₀ t))
        (∇ L_b (dcgdCenterRollout L_r L_b (1 / 4) 0 0 θ₀ t))‖ ^ 2) ∧
      (∀ n i, 0 ≤ (dcgdAdamRollout Optimization.adamDefaultParams L_r L_b
        dcgdCenterDir n θ₀).secondMoment i) ∧
      (∀ (t : ℕ) (θ : EuclideanSpace ℝ (Fin 2)),
        (let w := (fun (_ : ℕ) (_ : EuclideanSpace ℝ (Fin 2)) ↦ ((1 : ℝ), (2 : ℝ))) t θ
         dcgdCenterDir (w.1 • ∇ L_r θ) (w.2 • ∇ L_b θ)) ∈
          dualCone (gradRayCone (∇ L_r θ) (∇ L_b θ))) := by
  let L_r : EuclideanSpace ℝ (Fin 2) → ℝ := fun θ ↦ (1 / 2 : ℝ) * (θ 0) ^ 2
  let L_b : EuclideanSpace ℝ (Fin 2) → ℝ := fun θ ↦ (1 / 2 : ℝ) * (θ 1) ^ 2
  let θ₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  have hr : Differentiable ℝ L_r := fun x ↦
    (hasGradientAt_mul_coord_sq 0 (1 / 2) x).differentiableAt
  have hb : Differentiable ℝ L_b := fun x ↦
    (hasGradientAt_mul_coord_sq 1 (1 / 2) x).differentiableAt
  have hgrad_add : ∀ x, ∇ (L_r + L_b) x = x := fun x ↦ by
    rw [TauCeti.gradient_add (hr x) (hb x)]
    have h0 : ∇ L_r x = (x 0) • EuclideanSpace.single 0 (1 : ℝ) := by
      have h := (hasGradientAt_mul_coord_sq 0 (1 / 2) x).gradient
      have hc : 2 * (1 / 2 : ℝ) * x 0 = x 0 := by ring
      rwa [hc] at h
    have h1 : ∇ L_b x = (x 1) • EuclideanSpace.single 1 (1 : ℝ) := by
      have h := (hasGradientAt_mul_coord_sq 1 (1 / 2) x).gradient
      have hc : 2 * (1 / 2 : ℝ) * x 1 = x 1 := by ring
      rwa [hc] at h
    rw [h0, h1]; refine ext_inner_right ℝ fun y ↦ ?_
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
      EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left,
      EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, Fin.sum_univ_two]; ring
  have hlip : ∀ x y, ‖∇ (L_r + L_b) x - ∇ (L_r + L_b) y‖ ≤ (2 : ℝ) * ‖x - y‖ := fun x y ↦ by
    rw [hgrad_add x, hgrad_add y]; linarith [norm_nonneg (x - y)]
  have hbdd : BddBelow (Set.range (L_r + L_b)) :=
    ⟨0, by rintro _ ⟨x, rfl⟩; simp only [Pi.add_apply]; positivity⟩
  exact ⟨L_r, L_b, θ₀, hr, hb, hlip, hbdd,
    dcgdProj_summable_dir_sq hr hb (by norm_num) hlip (by norm_num) (by norm_num) hbdd
      (dcgdProjRollout_succ_zero_threshold L_r L_b (1 / 4) θ₀),
    dcgdAvg_summable_dir_sq hr hb (by norm_num) hlip (by norm_num) (by norm_num) hbdd
      (dcgdAvgRollout_succ_zero_threshold L_r L_b (1 / 4) θ₀),
    dcgdCenter_summable_dir_sq hr hb (by norm_num) hlip (by norm_num) (by norm_num) hbdd
      (dcgdCenterRollout_succ_zero_threshold L_r L_b (1 / 4) θ₀),
    fun n i ↦ dcgdAdamRollout_secondMoment_nonneg Optimization.adamDefaultParams_isAdmissible
      L_r L_b dcgdCenterDir n θ₀ i,
    fun t θ ↦ dcgdLossBalancing_dir_mem_dualCone L_r L_b
      (fun (_ : ℕ) (_ : EuclideanSpace ℝ (Fin 2)) ↦ ((1 : ℝ), (2 : ℝ)))
      dcgdCenterDir_mem_dualCone (t := t) (θ := θ) (by norm_num) (by norm_num)⟩

end CounterexampleAndWitnesses

end Papers.arxiv_2409_18426
