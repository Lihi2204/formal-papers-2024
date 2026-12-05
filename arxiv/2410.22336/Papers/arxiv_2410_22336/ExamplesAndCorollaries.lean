module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yong Xia, Yanhao Zhang, Zhihan Zhu,
   "Lipschitz-free Projected Subgradient Method with Time-varying Step-size", arXiv:2410.22336,
   https://arxiv.org/abs/2410.22336, DOI: https://doi.org/10.1007/s40305-025-00629-5. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_22336.WeakErgodicConvergence

import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Examples, Corollaries, and Remarks (`arXiv:2410.22336`)

Formalizes Example 1, Remarks 1–2 and 4–8, and a concrete joint non-vacuity witness on
`EuclideanSpace ℝ (Fin 2)` from Yong Xia, Yanhao Zhang, and Zhihan Zhu,
*Lipschitz-free Projected Subgradient Method with Time-varying Step-size* (`arXiv:2410.22336`):

- **Example 1 & Remark 1**: `f(x) = -√x` on `[0, 1]` is convex (`example1_convexOn`),
  has unique global minimizer `x^* = 1` with `R = 1` (`example1_minimizer`,
  `example1_inClosedBall`), violates Assumption 1 for every `L > 0`
  (`example1_unbounded_subgradients`), yet attains the optimal `O(1/√t)` ergodic rate for any
  initial `x_1 ∈ (0, 1]` (`remark1_example1_ergodic_convergence`).
- **Remark 2**: `0 ∈ ∂f(x_s)` certifies global optimality (`remark2_zero_subgrad_isMinimizerOn`),
  and choosing minimal-norm subgradients tightens the Theorem 1 bound
  (`remark2_minimal_norm_subgrad_tighter_bound`).
- **Remark 4**: Under Assumption 1 (`HasBoundedSubgradientsOn f 𝒳 L`), Theorem 1
  recovers the optimal rate `3RL / (2√t)` (`\eqref{conv}`).
- **Remark 5**: Sub-`√s` subgradient growth `‖g_s‖ ≤ C s^α` (`α < 1/2`) still
  yields explicit ergodic convergence `O(t^{max α 0 - 1/2})` without Assumption 1.
- **Remark 6**: Setting `k = -1` in Theorem 2 under Assumption 1 recovers
  Nesterov's sub-optimal rate `(2RL + RL log t) / (4(√(t + 1) - 1))` (`\eqref{Nessub}`).
- **Remark 7**: Setting `k = 0` in Theorem 2 recovers Theorem 1 (`\eqref{conver}`).
- **Remark 8**: Every `k > -1` achieves the optimal `O(1/√t)` weak ergodic rate
  (`remark8_optimal_rate_for_gt_neg_one`), and for fixed `t ≥ 1` the weak ergodic average
  converges to the last iterate `x_t` as `k → +∞` (`remark8_tendsto_last_iterate`).
- **Non-vacuity witness**: Concrete PSG trajectories on `EuclideanSpace ℝ (Fin 2)` for `f(x) = ‖x‖`
  on the unit ball (`euclidean2_witness_ergodic_and_weak_ergodic`).
-/

public section

namespace Papers.arxiv_2410_22336

open Finset Filter Topology
open scoped RealInnerProductSpace

section Example1AndRemark1

/-- Extended-real representation of Example 1: `f(x) = -√x` on `[0, 1]` and `+∞`
outside `[0, 1]`. -/
noncomputable def example1ExtFun (x : ℝ) : EReal :=
  if x ∈ Set.Icc (0 : ℝ) 1 then ((-Real.sqrt x : ℝ) : EReal) else ⊤

/-- **Example 1 (`\label{e1}`, convexity)**: `f(x) = -√x` is convex on `[0, 1]`. -/
theorem example1_convexOn : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun x : ℝ ↦ -Real.sqrt x) := by
  refine ⟨convex_Icc 0 1, ?_⟩
  intro x hx y hy a b ha hb hab
  have hx0 : 0 ≤ x := hx.1
  have hy0 : 0 ≤ y := hy.1
  have hxy_nonneg : 0 ≤ a * x + b * y := by positivity
  have hlin_nonneg : 0 ≤ a * Real.sqrt x + b * Real.sqrt y := by positivity
  have hsqrt_le : a * Real.sqrt x + b * Real.sqrt y ≤ Real.sqrt (a * x + b * y) := by
    have hsq_diff : 0 ≤ (Real.sqrt x - Real.sqrt y) ^ 2 := sq_nonneg _
    have h2xy : 2 * (Real.sqrt x * Real.sqrt y) ≤ x + y := by
      have hsqx : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx0
      have hsqy : Real.sqrt y ^ 2 = y := Real.sq_sqrt hy0
      nlinarith
    have hsq_le : (a * Real.sqrt x + b * Real.sqrt y) ^ 2 ≤ Real.sqrt (a * x + b * y) ^ 2 := by
      rw [Real.sq_sqrt hxy_nonneg]
      have hsqx : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx0
      have hsqy : Real.sqrt y ^ 2 = y := Real.sq_sqrt hy0
      have hmul : 2 * a * b * (Real.sqrt x * Real.sqrt y) ≤ a * b * (x + y) := by
        have := mul_le_mul_of_nonneg_left h2xy (mul_nonneg ha hb)
        linarith
      calc (a * Real.sqrt x + b * Real.sqrt y) ^ 2
          = a ^ 2 * Real.sqrt x ^ 2 + b ^ 2 * Real.sqrt y ^ 2 +
              2 * a * b * (Real.sqrt x * Real.sqrt y) := by ring
        _ ≤ a ^ 2 * x + b ^ 2 * y + a * b * (x + y) := by rw [hsqx, hsqy]; linarith
        _ = (a + b) * (a * x + b * y) := by ring
        _ = a * x + b * y := by rw [hab, one_mul]
    nlinarith [Real.sqrt_nonneg (a * x + b * y)]
  simp only [smul_eq_mul]
  linarith

/-- Global minimizer of `f(x) = -√x` on `[0, 1]` is `x^* = 1`. -/
theorem example1_minimizer : IsMinimizerOn (fun x : ℝ ↦ -Real.sqrt x) (Set.Icc (0 : ℝ) 1) 1 := by
  rw [isMinimizerOn_iff]
  refine ⟨⟨zero_le_one, le_rfl⟩, fun x hx ↦ ?_⟩
  have h1 : Real.sqrt x ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hx.2
  rw [Real.sqrt_one] at h1 ⊢
  linarith

/-- `[0, 1]` is enclosed in the closed ball of radius `R = 1` around `x^* = 1`. -/
theorem example1_inClosedBall : InClosedBallOn (Set.Icc (0 : ℝ) 1) (1 : ℝ) 1 := by
  rw [inClosedBallOn_iff]
  intro x hx
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith [hx.1, hx.2]

/-- At any `x ∈ (0, 1]`, `g = -(2 √x)⁻¹` belongs to the extended-real convex subdifferential of
`example1ExtFun`. -/
theorem example1_subgrad_mem {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    -(2 * Real.sqrt x)⁻¹ ∈ TauCeti.subdifferential (innerₗ ℝ) example1ExtFun x := by
  rw [TauCeti.mem_subdifferential_iff]
  have hx_mem : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx0.le, hx1⟩
  refine ⟨by simp [example1ExtFun, hx_mem], by simp [example1ExtFun, hx_mem], fun y ↦ ?_⟩
  simp only [example1ExtFun, hx_mem, ↓reduceIte, innerₗ_apply_apply]
  by_cases hy : y ∈ Set.Icc (0 : ℝ) 1
  · simp only [hy, ↓reduceIte]
    norm_cast
    rw [RCLike.inner_apply, conj_trivial, mul_comm]
    have hsqrt_x : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
    have hsq_diff : 0 ≤ (Real.sqrt x - Real.sqrt y) ^ 2 := sq_nonneg _
    have h2xy : 2 * (Real.sqrt x * Real.sqrt y) ≤ x + y := by
      have hsqx : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx0.le
      have hsqy : Real.sqrt y ^ 2 = y := Real.sq_sqrt hy.1
      nlinarith
    have hmul_le :
        (2 * Real.sqrt x) * (-Real.sqrt x + (y - x) * -(2 * Real.sqrt x)⁻¹) ≤
          (2 * Real.sqrt x) * (-Real.sqrt y) := by
      have hcancel : (2 * Real.sqrt x) * ((y - x) * -(2 * Real.sqrt x)⁻¹) = -(y - x) := by
        field_simp [hsqrt_x.ne']
      have hsqx : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx0.le
      calc (2 * Real.sqrt x) * (-Real.sqrt x + (y - x) * -(2 * Real.sqrt x)⁻¹)
          = -2 * Real.sqrt x ^ 2 + (2 * Real.sqrt x) * ((y - x) * -(2 * Real.sqrt x)⁻¹) := by
            ring
        _ = -2 * x - (y - x) := by rw [hsqx, hcancel]; ring
        _ = -(x + y) := by ring
        _ ≤ -2 * (Real.sqrt x * Real.sqrt y) := by linarith
        _ = (2 * Real.sqrt x) * (-Real.sqrt y) := by ring
    exact le_of_mul_le_mul_left hmul_le (by positivity)
  · simp [hy]

/-- **Example 1 (`\label{e1}`, failure of Assumption 1)**: For every `L > 0`, there exist
`x ∈ [0, 1]` and `g ∈ ∂example1ExtFun(x)` with `L < ‖g‖`. -/
theorem example1_unbounded_subgradients {L : ℝ} (hL : 0 < L) :
    ∃ x ∈ Set.Icc (0 : ℝ) 1,
      ∃ g ∈ TauCeti.subdifferential (innerₗ ℝ) example1ExtFun x, L < ‖g‖ := by
  set x := min (1 / 2 : ℝ) (1 / (8 * L ^ 2))
  have hx0 : 0 < x := lt_min (by norm_num) (by positivity)
  have hx1 : x ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hx_le : x ≤ 1 / (8 * L ^ 2) := min_le_right _ _
  refine ⟨x, ⟨hx0.le, hx1⟩, -(2 * Real.sqrt x)⁻¹, example1_subgrad_mem hx0 hx1, ?_⟩
  have hsqrt_x : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  rw [norm_neg, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by positivity))]
  rw [lt_inv_comm₀ hL (by positivity)]
  have hsq : (2 * Real.sqrt x) ^ 2 < L⁻¹ ^ 2 := by
    have hsqx : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx0.le
    have h1 : (2 * Real.sqrt x) ^ 2 = 4 * x := by
      calc (2 * Real.sqrt x) ^ 2 = 4 * Real.sqrt x ^ 2 := by ring
        _ = 4 * x := by rw [hsqx]
    have h2 : 4 * x ≤ 1 / (2 * L ^ 2) := by
      calc 4 * x ≤ 4 * (1 / (8 * L ^ 2)) := by linarith
        _ = 1 / (2 * L ^ 2) := by field_simp [hL.ne']; ring
    have h3 : 1 / (2 * L ^ 2) < L⁻¹ ^ 2 := by
      rw [inv_pow, one_div]
      exact inv_strictAnti₀ (by positivity) (by nlinarith [sq_pos_of_pos hL])
    linarith
  nlinarith [inv_nonneg.mpr hL.le]

/-- **Remark 1**: For Example 1 (`f(x) = -√x` on `𝒳 = [0, 1]`), any PSG trajectory starting at
`x_1 ∈ (0, 1]` with `g_s ∈ ∂example1ExtFun(x_s)` achieves the optimal `O(1/√t)` ergodic rate
`(3 / (2√t)) max_{s=1..t} ‖g_s‖` for all `a ∈ [0, 1]`. -/
theorem remark1_example1_ergodic_convergence {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    {g x : ℕ → ℝ} {t : ℕ} (ht : 1 ≤ t) (hx1_pos : 0 < x 1) (hx1_le : x 1 ≤ 1)
    (hstep : ∀ s ∈ Icc 1 t,
      g s ∈ TauCeti.subdifferential (innerₗ ℝ) example1ExtFun (x s) ∧
        x (s + 1) = projOn (Set.Icc (0 : ℝ) 1)
          (x s - lipschitzFreeStepSize 1 a g s • g s)) :
    (-Real.sqrt (ergodicAvg x t)) - (-Real.sqrt 1) ≤
      (3 / (2 * Real.sqrt (t : ℝ))) * maxSubgradNorm g t := by
  set 𝒳 := Set.Icc (0 : ℝ) 1
  have h𝒳_ne : 𝒳.Nonempty := ⟨1, zero_le_one, le_rfl⟩
  have h𝒳_closed : IsClosed 𝒳 := isClosed_Icc
  have h𝒳_conv : Convex ℝ 𝒳 := convex_Icc 0 1
  set η := lipschitzFreeStepSize 1 a g
  have hx_mem : ∀ s ∈ Icc 1 (t + 1), x s ∈ 𝒳 := by
    intro s hs
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (mem_Icc.mp hs).1
    induction m with
    | zero => simpa using ⟨hx1_pos.le, hx1_le⟩
    | succ m ih =>
      have hm : 1 + m ∈ Icc 1 t := mem_Icc.mpr ⟨by omega, by have := (mem_Icc.mp hs).2; omega⟩
      rw [show 1 + (m + 1) = (1 + m) + 1 by ring, (hstep (1 + m) hm).2]
      exact projOn_mem h𝒳_ne h𝒳_closed h𝒳_conv _
  have hdom_sub : ∀ s ∈ Icc 1 t,
      (-Real.sqrt (x s)) - (-Real.sqrt 1) ≤ ⟪g s, x s - 1⟫ := by
    intro s hs
    have hxs_mem : x s ∈ 𝒳 :=
      hx_mem s (mem_Icc.mpr ⟨(mem_Icc.mp hs).1, (mem_Icc.mp hs).2.trans (Nat.le_succ t)⟩)
    have h1_mem : (1 : ℝ) ∈ 𝒳 := ⟨zero_le_one, le_rfl⟩
    have hsub := ((TauCeti.mem_subdifferential_iff (innerₗ ℝ)).mp (hstep s hs).1).2.2 1
    simp only [example1ExtFun, 𝒳, hxs_mem, h1_mem, ↓reduceIte, innerₗ_apply_apply] at hsub
    norm_cast at hsub
    have hcomm : ⟪(1 : ℝ) - x s, g s⟫ = -⟪g s, x s - 1⟫ := by
      rw [real_inner_comm, show (1 : ℝ) - x s = -(x s - 1) by ring, inner_neg_right]
    linarith
  have hjensen :
      (t : ℝ) * ((-Real.sqrt (ergodicAvg x t)) - (-Real.sqrt 1)) ≤
        ∑ s ∈ Icc 1 t, ((-Real.sqrt (x s)) - (-Real.sqrt 1)) := by
    have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
    have hw_sum : ∑ _s ∈ Icc 1 t, (1 : ℝ) = (t : ℝ) := by simp [Nat.card_Icc]
    have havg : ∑ s ∈ Icc 1 t, ((1 : ℝ) / (t : ℝ)) • x s = ergodicAvg x t := by
      rw [ergodicAvg_def]
      simp_rw [div_eq_inv_mul, mul_smul, one_smul]
      rw [← smul_sum]
    have hj := example1_convexOn.map_sum_le
      (fun _ _ ↦ div_nonneg zero_le_one ht_pos.le)
      (by rw [← sum_div, hw_sum, div_self ht_pos.ne'])
      (fun s hs ↦ hx_mem s (mem_Icc.mp hs |> fun h ↦ mem_Icc.mpr ⟨h.1, h.2.trans (Nat.le_succ t)⟩))
    rw [havg] at hj
    have hmul := mul_le_mul_of_nonneg_left hj ht_pos.le
    rw [mul_sum] at hmul
    simp_rw [smul_eq_mul] at hmul
    have hsimp :
        ∑ s ∈ Icc 1 t, (t : ℝ) * ((1 / (t : ℝ)) * -Real.sqrt (x s)) =
          ∑ s ∈ Icc 1 t, -Real.sqrt (x s) := by
      refine sum_congr rfl fun s _ ↦ ?_
      field_simp [ht_pos.ne']
    have hsub :
        ∑ s ∈ Icc 1 t, ((-Real.sqrt (x s)) - (-Real.sqrt 1)) =
          (∑ s ∈ Icc 1 t, -Real.sqrt (x s)) - (t : ℝ) * (-Real.sqrt 1) := by
      simp_rw [sum_sub_distrib, sum_const, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul]
    linarith
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  by_cases hM0 : maxSubgradNorm g t = 0
  · have hsum_nonpos : ∑ s ∈ Icc 1 t, ((-Real.sqrt (x s)) - (-Real.sqrt 1)) ≤ 0 := by
      refine sum_nonpos fun s hs ↦ ?_
      have h1 : ‖g s‖ ≤ maxSubgradNorm g t := norm_le_maxSubgradNorm g hs
      rw [hM0] at h1
      have hg0 : g s = 0 := norm_le_zero_iff.mp h1
      have hsub := hdom_sub s hs
      rw [hg0, inner_zero_left] at hsub
      exact hsub
    rw [hM0, mul_zero]
    exact nonpos_of_mul_nonpos_right (hjensen.trans hsum_nonpos) ht_pos
  · have hM_pos : 0 < maxSubgradNorm g t :=
      lt_of_le_of_ne (maxSubgradNorm_nonneg g t) (Ne.symm hM0)
    have hex_ne : ∃ s, s ∈ Icc 1 t ∧ g s ≠ 0 := by
      by_contra hall
      push Not at hall
      have : maxSubgradNorm g t ≤ 0 := by
        rw [maxSubgradNorm_def]
        simp only [ht, ↓reduceDIte, sup'_le_iff]
        intro s hs
        simp [hall s hs]
      linarith
    set r := Nat.find hex_ne
    have hr_spec : r ∈ Icc 1 t ∧ g r ≠ 0 := Nat.find_spec hex_ne
    have hr_mem : r ∈ Icc 1 t := hr_spec.1
    have hgr : g r ≠ 0 := hr_spec.2
    have hr1 : 1 ≤ r := (mem_Icc.mp hr_mem).1
    have hrt : r ≤ t := (mem_Icc.mp hr_mem).2
    have hg_zero_before : ∀ s ∈ Icc 1 (r - 1), g s = 0 := by
      intro s hs
      by_contra hgs
      have hs_lt : s < r := by have := (mem_Icc.mp hs).2; omega
      exact Nat.find_min hex_ne hs_lt ⟨mem_Icc.mpr ⟨(mem_Icc.mp hs).1, by omega⟩, hgs⟩
    have hG_pos : ∀ s ∈ Icc r t, 0 < cumGradScale a g s := fun s hs ↦
      cumGradScale_pos_of_exists_ne_zero a g ⟨r, mem_Icc.mpr ⟨hr1, (mem_Icc.mp hs).1⟩, hgr⟩
    have hη_pos : ∀ s ∈ Icc r t, 0 < η s := fun s hs ↦
      lipschitzFreeStepSize_pos zero_lt_one a g (by have := (mem_Icc.mp hs).1; omega) (hG_pos s hs)
    have hstep_le : ∀ s ∈ Icc r t,
        (-Real.sqrt (x s)) - (-Real.sqrt 1) ≤
          (1 / (2 * η s)) * (‖x s - 1‖ ^ 2 - ‖x (s + 1) - 1‖ ^ 2) + (η s / 2) * ‖g s‖ ^ 2 := by
      intro s hs
      have hs_mem : s ∈ Icc 1 t :=
        mem_Icc.mpr ⟨by have := (mem_Icc.mp hs).1; omega, (mem_Icc.mp hs).2⟩
      set y_next := x s - η s • g s
      have hinner_id :
          ⟪g s, x s - 1⟫ =
            (1 / (2 * η s)) * (‖x s - 1‖ ^ 2 - ‖y_next - 1‖ ^ 2) + (η s / 2) * ‖g s‖ ^ 2 := by
        have hsq :
            ‖y_next - 1‖ ^ 2 =
              ‖x s - 1‖ ^ 2 - 2 * η s * ⟪g s, x s - 1⟫ + η s ^ 2 * ‖g s‖ ^ 2 := by
          have hrew : y_next - 1 = (x s - 1) - η s • g s := by dsimp [y_next]; ring
          rw [hrew, norm_sub_sq_real, inner_smul_right, norm_smul,
            Real.norm_of_nonneg (hη_pos s hs).le, real_inner_comm]
          ring
        have hη_ne : η s ≠ 0 := (hη_pos s hs).ne'
        rw [hsq]
        field_simp
        ring
      have hproj : ‖x (s + 1) - 1‖ ^ 2 ≤ ‖y_next - 1‖ ^ 2 := by
        rw [(hstep s hs_mem).2]
        exact norm_projOn_sub_sq_le h𝒳_ne h𝒳_closed h𝒳_conv y_next ⟨zero_le_one, le_rfl⟩
      have hproj_scaled :
          (1 / (2 * η s)) * (‖x s - 1‖ ^ 2 - ‖y_next - 1‖ ^ 2) ≤
            (1 / (2 * η s)) * (‖x s - 1‖ ^ 2 - ‖x (s + 1) - 1‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith)
          (div_nonneg zero_le_one (by linarith [hη_pos s hs]))
      linarith [hdom_sub s hs_mem]
    have hbefore_nonpos : ∑ s ∈ Icc 1 (r - 1), ((-Real.sqrt (x s)) - (-Real.sqrt 1)) ≤ 0 := by
      refine sum_nonpos fun s hs ↦ ?_
      have hs_mem : s ∈ Icc 1 t :=
        mem_Icc.mpr ⟨(mem_Icc.mp hs).1, by have := (mem_Icc.mp hs).2; omega⟩
      have hsub := hdom_sub s hs_mem
      rw [hg_zero_before s hs, inner_zero_left] at hsub
      exact hsub
    have hsplit_sum :
        ∑ s ∈ Icc 1 t, ((-Real.sqrt (x s)) - (-Real.sqrt 1)) =
          (∑ s ∈ Icc 1 (r - 1), ((-Real.sqrt (x s)) - (-Real.sqrt 1))) +
            ∑ s ∈ Icc r t, ((-Real.sqrt (x s)) - (-Real.sqrt 1)) := by
      have hdisj : Disjoint (Icc 1 (r - 1)) (Icc r t) := by
        rw [disjoint_left]
        intro s hs1 hs2
        have := (mem_Icc.mp hs1).2
        have := (mem_Icc.mp hs2).1
        omega
      have hunion : Icc 1 (r - 1) ∪ Icc r t = Icc 1 t := by
        ext s
        simp only [mem_union, mem_Icc]
        omega
      rw [← sum_union hdisj, hunion]
    have htail_tele :
        ∑ s ∈ Icc r t, ((-Real.sqrt (x s)) - (-Real.sqrt 1)) ≤
          (1 ^ 2 * 1) / (2 * η t) + ∑ s ∈ Icc r t, (1 * η s / 2) * ‖g s‖ ^ 2 := by
      suffices hinv :
          ∑ s ∈ Icc r t, ((-Real.sqrt (x s)) - (-Real.sqrt 1)) ≤
            1 / (2 * η t) - (1 / (2 * η t)) * ‖x (t + 1) - 1‖ ^ 2 +
              ∑ s ∈ Icc r t, (1 * η s / 2) * ‖g s‖ ^ 2 by
        have hrem : 0 ≤ (1 / (2 * η t)) * ‖x (t + 1) - 1‖ ^ 2 := by
          have := hη_pos t (right_mem_Icc.mpr hrt)
          positivity
        linarith
      have h_ind : ∀ k : ℕ, r + k ≤ t →
          ∑ s ∈ Icc r (r + k), ((-Real.sqrt (x s)) - (-Real.sqrt 1)) ≤
            1 / (2 * η (r + k)) - (1 / (2 * η (r + k))) * ‖x (r + k + 1) - 1‖ ^ 2 +
              ∑ s ∈ Icc r (r + k), (1 * η s / 2) * ‖g s‖ ^ 2 := by
        intro k
        induction k with
        | zero =>
          intro _
          simp only [add_zero, Icc_self, sum_singleton]
          have hr_rt : r ∈ Icc r t := mem_Icc.mpr ⟨le_rfl, hrt⟩
          have h1 := hstep_le r hr_rt
          have hb := (inClosedBallOn_iff.mp example1_inClosedBall) (x r)
            (hx_mem r (mem_Icc.mpr ⟨hr1, by omega⟩))
          have hxr_sq : ‖x r - 1‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (x r - 1)]
          have hηr := hη_pos r hr_rt
          have hR : (1 / (2 * η r)) * ‖x r - 1‖ ^ 2 ≤ 1 / (2 * η r) := by
            simpa using mul_le_mul_of_nonneg_left hxr_sq (by positivity : 0 ≤ 1 / (2 * η r))
          linarith
        | succ k ih =>
          intro hkt
          set u := r + k
          have hru : r ≤ u := Nat.le_add_right r k
          have ih' := ih (by omega)
          rw [show r + (k + 1) = u + 1 by ring, sum_Icc_succ_top (by omega : r ≤ u + 1),
            sum_Icc_succ_top (by omega : r ≤ u + 1)]
          have hu1_rt : u + 1 ∈ Icc r t := mem_Icc.mpr ⟨by omega, by omega⟩
          have hs_u1 := hstep_le (u + 1) hu1_rt
          have hη_anti : η (u + 1) ≤ η u :=
            lipschitzFreeStepSize_anti zero_le_one ha0 g (by omega) (by omega)
              (hG_pos u (mem_Icc.mpr ⟨hru, by omega⟩))
          have hηu := hη_pos u (mem_Icc.mpr ⟨hru, by omega⟩)
          have hηu1 := hη_pos (u + 1) hu1_rt
          have hmono : 1 / (2 * η u) ≤ 1 / (2 * η (u + 1)) :=
            div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
          have hbu1 := (inClosedBallOn_iff.mp example1_inClosedBall) (x (u + 1))
            (hx_mem (u + 1) (mem_Icc.mpr ⟨by omega, by omega⟩))
          have hxu1_sq : ‖x (u + 1) - 1‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (x (u + 1) - 1)]
          have hjump :
              (1 / (2 * η (u + 1)) - 1 / (2 * η u)) * ‖x (u + 1) - 1‖ ^ 2 ≤
                (1 / (2 * η (u + 1)) - 1 / (2 * η u)) * 1 :=
            mul_le_mul_of_nonneg_left hxu1_sq (by linarith)
          have halg :
              1 / (2 * η u) + (1 / (2 * η (u + 1)) - 1 / (2 * η u)) * 1 =
                1 / (2 * η (u + 1)) := by ring
          linarith
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hrt
      have hres := h_ind m (by omega)
      rwa [← hm] at hres
    have hsub_tail : Icc r t ⊆ Icc 1 t := fun s hs ↦
      mem_Icc.mpr ⟨by have := (mem_Icc.mp hs).1; omega, (mem_Icc.mp hs).2⟩
    have htail_sum_le :
        ∑ s ∈ Icc r t, (1 * η s / 2) * ‖g s‖ ^ 2 ≤
          ∑ s ∈ Icc 1 t, (1 * η s / 2) * ‖g s‖ ^ 2 :=
      sum_le_sum_of_subset_of_nonneg hsub_tail fun s _ _ ↦ by
        have := lipschitzFreeStepSize_nonneg zero_le_one a g s
        positivity
    have hsum_le :
        ∑ s ∈ Icc 1 t, ((-Real.sqrt (x s)) - (-Real.sqrt 1)) ≤
          (1 ^ 2 * 1) / (2 * η t) + ∑ s ∈ Icc 1 t, (1 * η s / 2) * ‖g s‖ ^ 2 := by
      linarith
    have hsqrt_pos : 0 < Real.sqrt (t : ℝ) := Real.sqrt_pos.mpr ht_pos
    have hterm1 : (1 ^ 2 * 1) / (2 * η t) ≤ (1 / 2) * maxSubgradNorm g t * Real.sqrt (t : ℝ) := by
      dsimp [η]
      rw [lipschitzFreeStepSize_def]
      have hGt := cumGradScale_le_maxSubgradNorm_mul ha1 g (right_mem_Icc.mpr ht)
      have hDt :
          cumGradScale a g t * (t : ℝ) ^ (a / 2) ≤ maxSubgradNorm g t * Real.sqrt (t : ℝ) := by
        calc cumGradScale a g t * (t : ℝ) ^ (a / 2)
            ≤ (maxSubgradNorm g t * (t : ℝ) ^ ((1 - a) / 2)) * (t : ℝ) ^ (a / 2) :=
              mul_le_mul_of_nonneg_right hGt (Real.rpow_nonneg ht_pos.le _)
          _ = maxSubgradNorm g t * ((t : ℝ) ^ ((1 - a) / 2) * (t : ℝ) ^ (a / 2)) := by ring
          _ = maxSubgradNorm g t * Real.sqrt (t : ℝ) := by
              rw [← Real.rpow_add ht_pos, Real.sqrt_eq_rpow]
              congr 2
              ring
      have heq : (1 ^ 2 * 1) / (2 * (1 / (cumGradScale a g t * (t : ℝ) ^ (a / 2)))) =
          (1 / 2) * (cumGradScale a g t * (t : ℝ) ^ (a / 2)) := by
        field_simp
      rw [heq]
      linarith
    have hterm2 :
        ∑ s ∈ Icc 1 t, (1 * η s / 2) * ‖g s‖ ^ 2 ≤
          maxSubgradNorm g t * Real.sqrt (t : ℝ) := by
      have hstep_bound :
          ∑ s ∈ Icc 1 t, (1 * η s / 2) * ‖g s‖ ^ 2 ≤
            ((1 / 2) * maxSubgradNorm g t) * ∑ s ∈ Icc 1 t, (s : ℝ) ^ (-1 / 2 : ℝ) := by
        rw [mul_sum]
        refine sum_le_sum fun s hs ↦ ?_
        have hs1 : 1 ≤ s := (mem_Icc.mp hs).1
        have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
        dsimp [η]
        rw [lipschitzFreeStepSize_def]
        rcases eq_or_lt_of_le (norm_nonneg (g s)) with hgs0 | hgs_pos
        · rw [Real.norm_eq_abs] at hgs0
          rw [← hgs0]
          simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
          exact mul_nonneg (mul_nonneg (by norm_num) (maxSubgradNorm_nonneg g t))
            (Real.rpow_nonneg hs_pos.le _)
        · have hGs := mul_rpow_le_cumGradScale a g (right_mem_Icc.mpr hs1)
          have hden_ge :
              ‖g s‖ * (s : ℝ) ^ (1 / 2 : ℝ) ≤ cumGradScale a g s * (s : ℝ) ^ (a / 2) := by
            calc ‖g s‖ * (s : ℝ) ^ (1 / 2 : ℝ)
                = (‖g s‖ * (s : ℝ) ^ ((1 - a) / 2)) * (s : ℝ) ^ (a / 2) := by
                  rw [mul_assoc, ← Real.rpow_add hs_pos]
                  congr 2
                  ring
              _ ≤ cumGradScale a g s * (s : ℝ) ^ (a / 2) :=
                  mul_le_mul_of_nonneg_right hGs (Real.rpow_nonneg hs_pos.le _)
          have hden_pos : 0 < ‖g s‖ * (s : ℝ) ^ (1 / 2 : ℝ) :=
            mul_pos hgs_pos (Real.rpow_pos_of_pos hs_pos _)
          have hdiv := div_le_div_of_nonneg_left zero_le_one hden_pos hden_ge
          have hinv : ((s : ℝ) ^ (1 / 2 : ℝ))⁻¹ = (s : ℝ) ^ (-1 / 2 : ℝ) := by
            rw [← Real.rpow_neg hs_pos.le]
            congr 1
            norm_num
          have hcancel :
              (1 * (1 / (‖g s‖ * (s : ℝ) ^ (1 / 2 : ℝ))) / 2) * ‖g s‖ ^ 2 =
                ((1 / 2) * ‖g s‖) * (s : ℝ) ^ (-1 / 2 : ℝ) := by
            rw [← hinv, sq]
            field_simp [hgs_pos.ne']
          calc (1 * (1 / (cumGradScale a g s * (s : ℝ) ^ (a / 2))) / 2) * ‖g s‖ ^ 2
              ≤ (1 * (1 / (‖g s‖ * (s : ℝ) ^ (1 / 2 : ℝ))) / 2) * ‖g s‖ ^ 2 := by
                nlinarith [sq_nonneg ‖g s‖]
            _ = ((1 / 2) * ‖g s‖) * (s : ℝ) ^ (-1 / 2 : ℝ) := hcancel
            _ ≤ ((1 / 2) * maxSubgradNorm g t) * (s : ℝ) ^ (-1 / 2 : ℝ) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left (norm_le_maxSubgradNorm g hs) (by norm_num))
                  (Real.rpow_nonneg hs_pos.le _)
      have hsum_rpow := sum_rpow_neg_half_le t
      have hnonneg : 0 ≤ (1 / 2) * maxSubgradNorm g t := by positivity
      nlinarith
    have htotal :
        (t : ℝ) * ((-Real.sqrt (ergodicAvg x t)) - (-Real.sqrt 1)) ≤
          (3 / 2) * maxSubgradNorm g t * Real.sqrt (t : ℝ) := by
      linarith
    refine le_of_mul_le_mul_right ?_ ht_pos
    have hsq_t : Real.sqrt (t : ℝ) ^ 2 = (t : ℝ) := Real.sq_sqrt ht_pos.le
    calc (-Real.sqrt (ergodicAvg x t) - -Real.sqrt 1) * (t : ℝ)
        = (t : ℝ) * ((-Real.sqrt (ergodicAvg x t)) - (-Real.sqrt 1)) := by ring
      _ ≤ (3 / 2) * maxSubgradNorm g t * Real.sqrt (t : ℝ) := htotal
      _ = ((3 / (2 * Real.sqrt (t : ℝ))) * maxSubgradNorm g t) *
            (Real.sqrt (t : ℝ) * Real.sqrt (t : ℝ)) := by
          field_simp [hsqrt_pos.ne']
      _ = ((3 / (2 * Real.sqrt (t : ℝ))) * maxSubgradNorm g t) * (t : ℝ) := by
          rw [← sq, hsq_t]

end Example1AndRemark1

section RemarksAndCorollaries

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
/-- **Remark 2 (stopping criterion)**: If `x_s ∈ 𝒳` has a subgradient `g_s ∈ ∂f(x_s)` with
`‖g_s‖ = 0`, then `x_s` is already a global minimizer of `f` on `𝒳`. -/
theorem remark2_zero_subgrad_isMinimizerOn {f : H → ℝ} {𝒳 : Set H} {x_s g_s : H}
    (hx : x_s ∈ 𝒳) (hg : g_s ∈ convexSubdiff f x_s) (hnorm : ‖g_s‖ = 0) :
    IsMinimizerOn f 𝒳 x_s := by
  rw [isMinimizerOn_iff]
  refine ⟨hx, fun y _ ↦ ?_⟩
  have hg0 : g_s = 0 := norm_eq_zero.mp hnorm
  have hsub := (mem_convexSubdiff_iff.mp hg) y
  rw [hg0, inner_zero_right, add_zero] at hsub
  exact hsub

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
/-- **Remark 2 (minimal-norm subgradient selection)**: Selecting subgradients `g_min` of smaller
norm (`‖g_min s‖ ≤ ‖g s‖`) yields a tighter Theorem 1 convergence upper bound. -/
theorem remark2_minimal_norm_subgrad_tighter_bound {R : ℝ} (hR : 0 ≤ R) {g_min g : ℕ → H}
    {t : ℕ} (ht : 1 ≤ t) (hle : ∀ s ∈ Icc 1 t, ‖g_min s‖ ≤ ‖g s‖) :
    ((3 * R) / (2 * Real.sqrt (t : ℝ))) * maxSubgradNorm g_min t ≤
      ((3 * R) / (2 * Real.sqrt (t : ℝ))) * maxSubgradNorm g t := by
  have hM_le : maxSubgradNorm g_min t ≤ maxSubgradNorm g t := by
    rw [maxSubgradNorm_def, maxSubgradNorm_def]
    simp only [ht, ↓reduceDIte, sup'_le_iff]
    intro s hs
    exact (hle s hs).trans (le_sup' (fun j ↦ ‖g j‖) hs)
  exact mul_le_mul_of_nonneg_left hM_le (by positivity)

/-- **Remark 4**: Under Assumption 1 (`HasBoundedSubgradientsOn f 𝒳 L`),
Theorem 1 immediately yields the optimal ergodic rate `(3 R L) / (2 √t)` (`\eqref{conv}`). -/
theorem remark4_lipschitz_ergodic_convergence {f : H → ℝ} {𝒳 : Set H} (h𝒳_ne : 𝒳.Nonempty)
    (h𝒳_closed : IsClosed 𝒳) (h𝒳_conv : Convex ℝ 𝒳) (hf_conv : ConvexOn ℝ 𝒳 f)
    {xStar : H} (hxStar : xStar ∈ 𝒳) {R L a : ℝ} (hR : 0 ≤ R)
    (hball : InClosedBallOn 𝒳 xStar R) (hLip : HasBoundedSubgradientsOn f 𝒳 L)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) {g x : ℕ → H} {t : ℕ} (ht : 1 ≤ t)
    (htraj : IsPSGTrajectory f 𝒳 (lipschitzFreeStepSize R a g) g x t) :
    f (ergodicAvg x t) - f xStar ≤ (3 * R * L) / (2 * Real.sqrt (t : ℝ)) := by
  have hthm1 := ergodic_convergence_hilbert h𝒳_ne h𝒳_closed h𝒳_conv hf_conv hxStar hR hball
    ha0 ha1 ht htraj
  have hM_le : maxSubgradNorm g t ≤ L := by
    rw [maxSubgradNorm_def]
    simp only [ht, ↓reduceDIte, sup'_le_iff]
    intro s hs
    have hxs : x s ∈ 𝒳 := htraj.mem_feasible h𝒳_ne h𝒳_closed h𝒳_conv
      (mem_Icc.mpr ⟨(mem_Icc.mp hs).1, (mem_Icc.mp hs).2.trans (Nat.le_succ t)⟩)
    have hgs : g s ∈ convexSubdiff f (x s) :=
      (((isPSGTrajectory_def _ _ _ _ _ _).mp htraj).2 s hs).1
    exact (hasBoundedSubgradientsOn_iff.mp hLip).2 (x s) hxs (g s) hgs
  calc f (ergodicAvg x t) - f xStar
      ≤ ((3 * R) / (2 * Real.sqrt (t : ℝ))) * maxSubgradNorm g t := hthm1
    _ ≤ ((3 * R) / (2 * Real.sqrt (t : ℝ))) * L :=
        mul_le_mul_of_nonneg_left hM_le (by positivity)
    _ = (3 * R * L) / (2 * Real.sqrt (t : ℝ)) := by ring

/-- **Remark 5**: Even without Assumption 1, if `‖g_s‖ ≤ C s^α` with `α < 1/2`,
Theorem 1 yields explicit ergodic convergence `((3 R C) / 2) * t^{max α 0 - 1/2}` (which vanishes
as `t → ∞` since `max α 0 - 1/2 < 0`). -/
theorem remark5_sub_sqrt_growth_convergence {f : H → ℝ} {𝒳 : Set H} (h𝒳_ne : 𝒳.Nonempty)
    (h𝒳_closed : IsClosed 𝒳) (h𝒳_conv : Convex ℝ 𝒳) (hf_conv : ConvexOn ℝ 𝒳 f)
    {xStar : H} (hxStar : xStar ∈ 𝒳) {R C α a : ℝ} (hR : 0 ≤ R) (hC : 0 ≤ C)
    (hball : InClosedBallOn 𝒳 xStar R) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    {g x : ℕ → H} {t : ℕ} (ht : 1 ≤ t)
    (hgrowth : ∀ s ∈ Icc 1 t, ‖g s‖ ≤ C * (s : ℝ) ^ α)
    (htraj : IsPSGTrajectory f 𝒳 (lipschitzFreeStepSize R a g) g x t) :
    f (ergodicAvg x t) - f xStar ≤
      ((3 * R * C) / 2) * (t : ℝ) ^ (max α 0 - 1 / 2) := by
  have hthm1 := ergodic_convergence_hilbert h𝒳_ne h𝒳_closed h𝒳_conv hf_conv hxStar hR hball
    ha0 ha1 ht htraj
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt (t : ℝ) := Real.sqrt_pos.mpr ht_pos
  have hM_le : maxSubgradNorm g t ≤ C * (t : ℝ) ^ (max α 0) := by
    rw [maxSubgradNorm_def]
    simp only [ht, ↓reduceDIte, sup'_le_iff]
    intro s hs
    have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (mem_Icc.mp hs).1
    have hst : (s : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr (mem_Icc.mp hs).2
    calc ‖g s‖ ≤ C * (s : ℝ) ^ α := hgrowth s hs
      _ ≤ C * (s : ℝ) ^ (max α 0) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hs1 (le_max_left α 0)) hC
      _ ≤ C * (t : ℝ) ^ (max α 0) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (by linarith) hst (le_max_right α 0)) hC
  calc f (ergodicAvg x t) - f xStar
      ≤ ((3 * R) / (2 * Real.sqrt (t : ℝ))) * maxSubgradNorm g t := hthm1
    _ ≤ ((3 * R) / (2 * Real.sqrt (t : ℝ))) * (C * (t : ℝ) ^ (max α 0)) :=
        mul_le_mul_of_nonneg_left hM_le (by positivity)
    _ = ((3 * R * C) / 2) * ((t : ℝ) ^ (max α 0) * ((t : ℝ) ^ (1 / 2 : ℝ))⁻¹) := by
        rw [Real.sqrt_eq_rpow]
        ring
    _ = ((3 * R * C) / 2) * (t : ℝ) ^ (max α 0 - 1 / 2) := by
        rw [← Real.rpow_neg ht_pos.le, ← Real.rpow_add ht_pos, sub_eq_add_neg]

/-- **Remark 6**: Setting `k = -1` in Theorem 2 under Assumption 1 recovers
Nesterov's sub-optimal ergodic convergence rate `(2RL + RL log t) / (4(√(t + 1) - 1))`
(`\eqref{Nessub}`). -/
theorem remark6_nesterov_suboptimal_rate {f : H → ℝ} {𝒳 : Set H} (h𝒳_ne : 𝒳.Nonempty)
    (h𝒳_closed : IsClosed 𝒳) (h𝒳_conv : Convex ℝ 𝒳) (hf_conv : ConvexOn ℝ 𝒳 f)
    {xStar : H} (hxStar : xStar ∈ 𝒳) {R L a : ℝ} (hR : 0 < R)
    (hball : InClosedBallOn 𝒳 xStar R) (hLip : HasBoundedSubgradientsOn f 𝒳 L)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) {g x : ℕ → H} {t : ℕ} (ht : 1 ≤ t) (hg1 : g 1 ≠ 0)
    (htraj : IsPSGTrajectory f 𝒳 (lipschitzFreeStepSize R a g) g x t) :
    f (weightedErgodicAvg (weakErgodicWeight R a g (-1)) x t) - f xStar ≤
      (2 * R * L + R * L * Real.log (t : ℝ)) /
        (4 * (Real.sqrt ((t + 1 : ℕ) : ℝ) - 1)) := by
  have hthm2 := weak_ergodic_convergence_hilbert h𝒳_ne h𝒳_closed h𝒳_conv hf_conv hxStar hR.le hball
    ha0 ha1 le_rfl ht (fun _ ↦ ⟨hR, hg1⟩) htraj
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  have ht1_gt1 : (1 : ℝ) < ((t + 1 : ℕ) : ℝ) := by
    have : 2 ≤ t + 1 := by omega
    exact_mod_cast this
  have hsqrt_gt1 : 1 < Real.sqrt ((t + 1 : ℕ) : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one ht1_gt1
  have hden_pos : 0 < 4 * (Real.sqrt ((t + 1 : ℕ) : ℝ) - 1) := by linarith
  have hnum_le :
      (t : ℝ) ^ (((-1 : ℝ) + 1) / 2) + ∑ s ∈ Icc 1 t, (s : ℝ) ^ (((-1 : ℝ) - 1) / 2) ≤
        2 + Real.log (t : ℝ) := by
    have ht0 : (t : ℝ) ^ (((-1 : ℝ) + 1) / 2) = 1 := by
      rw [show ((-1 : ℝ) + 1) / 2 = 0 by norm_num, Real.rpow_zero]
    have hsum_inv :
        ∑ s ∈ Icc 1 t, (s : ℝ) ^ (((-1 : ℝ) - 1) / 2) = ∑ s ∈ Icc 1 t, (s : ℝ)⁻¹ := by
      refine sum_congr rfl fun s _ ↦ ?_
      rw [show ((-1 : ℝ) - 1) / 2 = (-1 : ℝ) by norm_num, Real.rpow_neg_one]
    rw [ht0, hsum_inv]
    linarith [sum_inv_le_one_add_log ht]
  have hden_ge :
      4 * (Real.sqrt ((t + 1 : ℕ) : ℝ) - 1) ≤
        2 * ∑ s ∈ Icc 1 t, (s : ℝ) ^ ((-1 : ℝ) / 2) := by
    have hsum := two_mul_sqrt_sub_one_le_sum_rpow_neg_half t
    have heq :
        ∑ s ∈ Icc 1 t, (s : ℝ) ^ ((-1 : ℝ) / 2) = ∑ s ∈ Icc 1 t, (s : ℝ) ^ (-1 / 2 : ℝ) := by
      refine sum_congr rfl fun s _ ↦ ?_
      rw [show (-1 : ℝ) / 2 = (-1 / 2 : ℝ) by norm_num]
    rw [heq]
    linarith
  have hM_le : maxSubgradNorm g t ≤ L := by
    rw [maxSubgradNorm_def]
    simp only [ht, ↓reduceDIte, sup'_le_iff]
    intro s hs
    have hxs : x s ∈ 𝒳 := htraj.mem_feasible h𝒳_ne h𝒳_closed h𝒳_conv
      (mem_Icc.mpr ⟨(mem_Icc.mp hs).1, (mem_Icc.mp hs).2.trans (Nat.le_succ t)⟩)
    have hgs : g s ∈ convexSubdiff f (x s) :=
      (((isPSGTrajectory_def _ _ _ _ _ _).mp htraj).2 s hs).1
    exact (hasBoundedSubgradientsOn_iff.mp hLip).2 (x s) hxs (g s) hgs
  have hlog_nonneg : 0 ≤ Real.log (t : ℝ) := Real.log_nonneg (by exact_mod_cast ht)
  have hratio_le :
      ((t : ℝ) ^ (((-1 : ℝ) + 1) / 2) + ∑ s ∈ Icc 1 t, (s : ℝ) ^ (((-1 : ℝ) - 1) / 2)) /
          (2 * ∑ s ∈ Icc 1 t, (s : ℝ) ^ ((-1 : ℝ) / 2)) ≤
        (2 + Real.log (t : ℝ)) / (4 * (Real.sqrt ((t + 1 : ℕ) : ℝ) - 1)) :=
    div_le_div₀ (by positivity) hnum_le hden_pos hden_ge
  have hfrac_nonneg :
      0 ≤ (2 + Real.log (t : ℝ)) / (4 * (Real.sqrt ((t + 1 : ℕ) : ℝ) - 1)) := by positivity
  calc f (weightedErgodicAvg (weakErgodicWeight R a g (-1)) x t) - f xStar
      ≤ (((t : ℝ) ^ (((-1 : ℝ) + 1) / 2) + ∑ s ∈ Icc 1 t, (s : ℝ) ^ (((-1 : ℝ) - 1) / 2)) /
          (2 * ∑ s ∈ Icc 1 t, (s : ℝ) ^ ((-1 : ℝ) / 2))) * R * maxSubgradNorm g t := hthm2
    _ ≤ ((2 + Real.log (t : ℝ)) / (4 * (Real.sqrt ((t + 1 : ℕ) : ℝ) - 1))) *
          R * maxSubgradNorm g t := by
        refine mul_le_mul_of_nonneg_right ?_ (maxSubgradNorm_nonneg g t)
        exact mul_le_mul_of_nonneg_right hratio_le hR.le
    _ ≤ ((2 + Real.log (t : ℝ)) / (4 * (Real.sqrt ((t + 1 : ℕ) : ℝ) - 1))) * R * L :=
        mul_le_mul_of_nonneg_left hM_le (mul_nonneg hfrac_nonneg hR.le)
    _ = (2 * R * L + R * L * Real.log (t : ℝ)) /
          (4 * (Real.sqrt ((t + 1 : ℕ) : ℝ) - 1)) := by ring

/-- **Remark 7**: Theorem 1 (`\eqref{conver}`) is recovered as the `k = 0`
specialization of Theorem 2 (`weak_ergodic_convergence`). -/
theorem remark7_theorem1_from_theorem2 {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin n))} (h𝒳_ne : 𝒳.Nonempty) (h𝒳_compact : IsCompact 𝒳)
    (h𝒳_conv : Convex ℝ 𝒳) (hf_conv : ConvexOn ℝ 𝒳 f) {xStar : EuclideanSpace ℝ (Fin n)}
    (hxStar : xStar ∈ 𝒳) {R a : ℝ} (hR : 0 ≤ R) (hball : InClosedBallOn 𝒳 xStar R)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) {g x : ℕ → EuclideanSpace ℝ (Fin n)} {t : ℕ} (ht : 1 ≤ t)
    (htraj : IsPSGTrajectory f 𝒳 (lipschitzFreeStepSize R a g) g x t) :
    f (ergodicAvg x t) - f xStar ≤
      ((3 * R) / (2 * Real.sqrt (t : ℝ))) * maxSubgradNorm g t :=
  ergodic_convergence h𝒳_ne h𝒳_compact h𝒳_conv hf_conv hxStar hR hball ha0 ha1 ht htraj

/-- Sharp lower bound `2^{-(k+2)/2} * t^{(k+2)/2} ≤ ∑_{s=1}^t s^{k/2}` for `k > -1` and `1 ≤ t`. -/
private lemma two_rpow_mul_rpow_k2_le_sum_rpow_half {k : ℝ} (hk : -1 < k) {t : ℕ} (ht : 1 ≤ t) :
    (2 : ℝ) ^ (-(k + 2) / 2) * (t : ℝ) ^ ((k + 2) / 2) ≤ ∑ s ∈ Icc 1 t, (s : ℝ) ^ (k / 2) := by
  by_cases hk0 : 0 ≤ k
  · rcases eq_or_lt_of_le ht with rfl | ht2
    · simp only [Icc_self, sum_singleton, Nat.cast_one, Real.one_rpow, mul_one]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
    · set m := t / 2
      have hm1 : 1 ≤ m := by omega
      have hsub : Icc (m + 1) t ⊆ Icc 1 t := fun s hs ↦
        mem_Icc.mpr ⟨by have := (mem_Icc.mp hs).1; omega, (mem_Icc.mp hs).2⟩
      have hsum_ge :
          ∑ s ∈ Icc (m + 1) t, (s : ℝ) ^ (k / 2) ≤ ∑ s ∈ Icc 1 t, (s : ℝ) ^ (k / 2) :=
        sum_le_sum_of_subset_of_nonneg hsub fun s _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg s) _
      have hhalf_le : (t : ℝ) / 2 ≤ ((m + 1 : ℕ) : ℝ) := by
        have : t ≤ 2 * m + 1 := by omega
        have : (t : ℝ) ≤ 2 * (m : ℝ) + 1 := by exact_mod_cast this
        push_cast
        linarith
      have hterm : ∀ s ∈ Icc (m + 1) t, ((t : ℝ) / 2) ^ (k / 2) ≤ (s : ℝ) ^ (k / 2) := by
        intro s hs
        have hms : ((m + 1 : ℕ) : ℝ) ≤ (s : ℝ) := Nat.cast_le.mpr (mem_Icc.mp hs).1
        exact Real.rpow_le_rpow (by positivity) (hhalf_le.trans hms) (by linarith)
      have hcard : (t : ℝ) / 2 ≤ ((t - m : ℕ) : ℝ) := by
        have : t ≤ 2 * (t - m) := by omega
        have : (t : ℝ) ≤ 2 * ((t - m : ℕ) : ℝ) := by exact_mod_cast this
        linarith
      have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
      calc (2 : ℝ) ^ (-(k + 2) / 2) * (t : ℝ) ^ ((k + 2) / 2)
          = ((t : ℝ) / 2) ^ ((k + 2) / 2) := by
            have h1 : (2 : ℝ) ^ (-(k + 2) / 2) = ((2 : ℝ)⁻¹) ^ ((k + 2) / 2) := by
              rw [Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
              congr 1
              ring
            rw [h1, mul_comm, ← Real.mul_rpow ht_pos.le (by positivity), ← div_eq_mul_inv]
        _ = ((t : ℝ) / 2) * ((t : ℝ) / 2) ^ (k / 2) := by
            rw [show (k + 2) / 2 = 1 + k / 2 by ring, Real.rpow_add (by positivity), Real.rpow_one]
        _ ≤ ((t - m : ℕ) : ℝ) * ((t : ℝ) / 2) ^ (k / 2) :=
            mul_le_mul_of_nonneg_right hcard (Real.rpow_nonneg (by positivity) _)
        _ = ∑ _s ∈ Icc (m + 1) t, ((t : ℝ) / 2) ^ (k / 2) := by simp [Nat.card_Icc]
        _ ≤ ∑ s ∈ Icc (m + 1) t, (s : ℝ) ^ (k / 2) := sum_le_sum hterm
        _ ≤ ∑ s ∈ Icc 1 t, (s : ℝ) ^ (k / 2) := hsum_ge
  · push Not at hk0
    have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsum_ge : (t : ℝ) ^ ((k + 2) / 2) ≤ ∑ s ∈ Icc 1 t, (s : ℝ) ^ (k / 2) := by
      have hterm : ∀ s ∈ Icc 1 t, (t : ℝ) ^ (k / 2) ≤ (s : ℝ) ^ (k / 2) := by
        intro s hs
        have hs_pos : (0 : ℝ) < (s : ℝ) :=
          Nat.cast_pos.mpr (by have := (mem_Icc.mp hs).1; omega)
        exact Real.rpow_le_rpow_of_nonpos hs_pos (Nat.cast_le.mpr (mem_Icc.mp hs).2) (by linarith)
      calc (t : ℝ) ^ ((k + 2) / 2)
          = (t : ℝ) * (t : ℝ) ^ (k / 2) := by
            rw [show (k + 2) / 2 = 1 + k / 2 by ring, Real.rpow_add ht_pos, Real.rpow_one]
        _ = ∑ _s ∈ Icc 1 t, (t : ℝ) ^ (k / 2) := by simp [Nat.card_Icc]
        _ ≤ ∑ s ∈ Icc 1 t, (s : ℝ) ^ (k / 2) := sum_le_sum hterm
    have hle1 : (2 : ℝ) ^ (-(k + 2) / 2) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
    calc (2 : ℝ) ^ (-(k + 2) / 2) * (t : ℝ) ^ ((k + 2) / 2)
        ≤ 1 * (t : ℝ) ^ ((k + 2) / 2) :=
          mul_le_mul_of_nonneg_right hle1 (Real.rpow_nonneg ht_pos.le _)
      _ = (t : ℝ) ^ ((k + 2) / 2) := one_mul _
      _ ≤ ∑ s ∈ Icc 1 t, (s : ℝ) ^ (k / 2) := hsum_ge

/-- **Remark 8 (`\label{r7}`, optimal `O(1/√t)` rate for any `k > -1`)**: For any fixed `k > -1`,
Theorem 2 achieves the optimal `O(1/√t)` weak ergodic convergence rate. -/
theorem remark8_optimal_rate_for_gt_neg_one {f : H → ℝ} {𝒳 : Set H} (h𝒳_ne : 𝒳.Nonempty)
    (h𝒳_closed : IsClosed 𝒳) (h𝒳_conv : Convex ℝ 𝒳) (hf_conv : ConvexOn ℝ 𝒳 f)
    {xStar : H} (hxStar : xStar ∈ 𝒳) {R a k : ℝ} (hR : 0 ≤ R)
    (hball : InClosedBallOn 𝒳 xStar R) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hk : -1 < k)
    {g x : ℕ → H} {t : ℕ} (ht : 1 ≤ t) (hk_neg : k < 0 → 0 < R ∧ g 1 ≠ 0)
    (htraj : IsPSGTrajectory f 𝒳 (lipschitzFreeStepSize R a g) g x t) :
    f (weightedErgodicAvg (weakErgodicWeight R a g k) x t) - f xStar ≤
      (((1 + max (2 / (k + 1)) 1) / (2 * (2 : ℝ) ^ (-(k + 2) / 2))) /
        Real.sqrt (t : ℝ)) * R * maxSubgradNorm g t := by
  have hthm2 := weak_ergodic_convergence_hilbert h𝒳_ne h𝒳_closed h𝒳_conv hf_conv hxStar hR hball
    ha0 ha1 hk.le ht hk_neg htraj
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt (t : ℝ) := Real.sqrt_pos.mpr ht_pos
  set C_k := 1 + max (2 / (k + 1)) 1
  have hCk_pos : 0 < C_k := by
    have : (1 : ℝ) ≤ max (2 / (k + 1)) 1 := le_max_right _ _
    dsimp [C_k]
    linarith
  have hnum_le :
      (t : ℝ) ^ ((k + 1) / 2) + ∑ s ∈ Icc 1 t, (s : ℝ) ^ ((k - 1) / 2) ≤
        C_k * (t : ℝ) ^ ((k + 1) / 2) := by
    have hsum := sum_rpow_sub_one_half_le hk ht
    dsimp [C_k]
    linarith
  have hden_ge :
      2 * (2 : ℝ) ^ (-(k + 2) / 2) * (t : ℝ) ^ ((k + 2) / 2) ≤
        2 * ∑ s ∈ Icc 1 t, (s : ℝ) ^ (k / 2) := by
    have := two_rpow_mul_rpow_k2_le_sum_rpow_half hk ht
    linarith
  have hden_pos : 0 < 2 * (2 : ℝ) ^ (-(k + 2) / 2) * (t : ℝ) ^ ((k + 2) / 2) := by positivity
  have hratio_le :
      ((t : ℝ) ^ ((k + 1) / 2) + ∑ s ∈ Icc 1 t, (s : ℝ) ^ ((k - 1) / 2)) /
          (2 * ∑ s ∈ Icc 1 t, (s : ℝ) ^ (k / 2)) ≤
        (C_k / (2 * (2 : ℝ) ^ (-(k + 2) / 2))) / Real.sqrt (t : ℝ) := by
    calc ((t : ℝ) ^ ((k + 1) / 2) + ∑ s ∈ Icc 1 t, (s : ℝ) ^ ((k - 1) / 2)) /
            (2 * ∑ s ∈ Icc 1 t, (s : ℝ) ^ (k / 2))
        ≤ (C_k * (t : ℝ) ^ ((k + 1) / 2)) /
            (2 * (2 : ℝ) ^ (-(k + 2) / 2) * (t : ℝ) ^ ((k + 2) / 2)) :=
          div_le_div₀ (by positivity) hnum_le hden_pos hden_ge
      _ = (C_k / (2 * (2 : ℝ) ^ (-(k + 2) / 2))) *
            ((t : ℝ) ^ ((k + 1) / 2) / (t : ℝ) ^ ((k + 2) / 2)) := by ring
      _ = (C_k / (2 * (2 : ℝ) ^ (-(k + 2) / 2))) / Real.sqrt (t : ℝ) := by
          have hpow :
              (t : ℝ) ^ ((k + 1) / 2) / (t : ℝ) ^ ((k + 2) / 2) = (Real.sqrt (t : ℝ))⁻¹ := by
            rw [← Real.rpow_sub ht_pos, Real.sqrt_eq_rpow, ← Real.rpow_neg ht_pos.le]
            congr 1
            ring
          rw [hpow, div_eq_mul_inv]
          ring
  calc f (weightedErgodicAvg (weakErgodicWeight R a g k) x t) - f xStar
      ≤ (((t : ℝ) ^ ((k + 1) / 2) + ∑ s ∈ Icc 1 t, (s : ℝ) ^ ((k - 1) / 2)) /
          (2 * ∑ s ∈ Icc 1 t, (s : ℝ) ^ (k / 2))) * R * maxSubgradNorm g t := hthm2
    _ ≤ ((C_k / (2 * (2 : ℝ) ^ (-(k + 2) / 2))) / Real.sqrt (t : ℝ)) *
          R * maxSubgradNorm g t := by
        refine mul_le_mul_of_nonneg_right ?_ (maxSubgradNorm_nonneg g t)
        exact mul_le_mul_of_nonneg_right hratio_le hR

/-- Finite sum of functions converging to `0` along `atTop` converges to `0`. -/
private lemma tendsto_sum_zero_atTop {M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    [ContinuousAdd M] {ι : Type*} (s : Finset ι) {f : ι → ℝ → M}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (nhds 0)) :
    Tendsto (fun k : ℝ ↦ ∑ i ∈ s, f i k) atTop (nhds 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert a s ha ih =>
    simp_rw [sum_insert ha]
    rw [← zero_add (0 : M)]
    exact (hf a (mem_insert_self a s)).add (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

omit [CompleteSpace H] in
/-- **Remark 8 (`\label{r7}`, asymptotic convergence to the last iterate as `k → +∞`)**:
For any fixed `t ≥ 1`, the weak ergodic average `weightedErgodicAvg (weakErgodicWeight R a g k) x t`
converges to the last iterate `x t` as `k → +∞`. -/
theorem remark8_tendsto_last_iterate (R a : ℝ) (g : ℕ → H) (x : ℕ → H) {t : ℕ} (ht : 1 ≤ t) :
    Tendsto (fun k : ℝ ↦ weightedErgodicAvg (weakErgodicWeight R a g k) x t)
      atTop (nhds (x t)) := by
  rcases eq_or_lt_of_le ht with rfl | ht2
  · have hev :
        (fun k : ℝ ↦ weightedErgodicAvg (weakErgodicWeight R a g k) x 1) =ᶠ[atTop]
          fun _ ↦ x 1 := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with k hk
      rw [weightedErgodicAvg_def]
      simp [weakErgodicWeight_of_pos R a g hk 1]
    exact tendsto_const_nhds.congr' hev.symm
  · have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
    have hcoeff_zero : ∀ s ∈ Icc 1 (t - 1),
        Tendsto (fun k : ℝ ↦
          weakErgodicWeight R a g k s / ∑ j ∈ Icc 1 t, weakErgodicWeight R a g k j)
          atTop (nhds 0) := by
      intro s hs
      have hs1 : 1 ≤ s := (mem_Icc.mp hs).1
      have hst : s < t := by have := (mem_Icc.mp hs).2; omega
      have hbase_lt : (s : ℝ) / (t : ℝ) < 1 := (div_lt_one ht_pos).mpr (Nat.cast_lt.mpr hst)
      have hbase_nn : 0 ≤ (s : ℝ) / (t : ℝ) := div_nonneg (Nat.cast_nonneg s) ht_pos.le
      have hfloor_atTop : Tendsto (fun k : ℝ ↦ ⌊k / 2⌋₊) atTop atTop :=
        Filter.tendsto_atTop_atTop.mpr fun n : ℕ ↦
          ⟨2 * (n : ℝ), fun k hk ↦ Nat.le_floor (by linarith)⟩
      have hfloor_lim : Tendsto (fun k : ℝ ↦ ((s : ℝ) / (t : ℝ)) ^ ⌊k / 2⌋₊) atTop (nhds 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one hbase_nn hbase_lt).comp hfloor_atTop
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hfloor_lim ?_ ?_
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with k hk
        rw [weakErgodicWeight_of_pos R a g hk s]
        have hden_eq :
            ∑ j ∈ Icc 1 t, weakErgodicWeight R a g k j = ∑ j ∈ Icc 1 t, (j : ℝ) ^ (k / 2) :=
          sum_congr rfl fun j _ ↦ weakErgodicWeight_of_pos R a g hk j
        rw [hden_eq]
        exact div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg s) _)
          (sum_nonneg fun j _ ↦ Real.rpow_nonneg (Nat.cast_nonneg j) _)
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with k hk
        rw [weakErgodicWeight_of_pos R a g hk s]
        have hden_eq :
            ∑ j ∈ Icc 1 t, weakErgodicWeight R a g k j = ∑ j ∈ Icc 1 t, (j : ℝ) ^ (k / 2) :=
          sum_congr rfl fun j _ ↦ weakErgodicWeight_of_pos R a g hk j
        rw [hden_eq]
        have hden_ge : (t : ℝ) ^ (k / 2) ≤ ∑ j ∈ Icc 1 t, (j : ℝ) ^ (k / 2) :=
          single_le_sum (fun j _ ↦ Real.rpow_nonneg (Nat.cast_nonneg j) _) (right_mem_Icc.mpr ht)
        have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
        calc (s : ℝ) ^ (k / 2) / ∑ j ∈ Icc 1 t, (j : ℝ) ^ (k / 2)
            ≤ (s : ℝ) ^ (k / 2) / (t : ℝ) ^ (k / 2) :=
              div_le_div_of_nonneg_left (Real.rpow_nonneg (Nat.cast_nonneg s) _)
                (Real.rpow_pos_of_pos ht_pos _) hden_ge
          _ = ((s : ℝ) / (t : ℝ)) ^ (k / 2) :=
              (Real.div_rpow (Nat.cast_nonneg s) ht_pos.le (k / 2)).symm
          _ ≤ ((s : ℝ) / (t : ℝ)) ^ (⌊k / 2⌋₊ : ℝ) :=
              Real.rpow_le_rpow_of_exponent_ge (by positivity) hbase_lt.le
                (Nat.floor_le (by positivity))
          _ = ((s : ℝ) / (t : ℝ)) ^ ⌊k / 2⌋₊ := Real.rpow_natCast _ _
    have hcoeff_last :
        Tendsto (fun k : ℝ ↦
          weakErgodicWeight R a g k t / ∑ j ∈ Icc 1 t, weakErgodicWeight R a g k j)
          atTop (nhds 1) := by
      have hsum_lim :
          Tendsto (fun k : ℝ ↦
            ∑ s ∈ Icc 1 (t - 1),
              weakErgodicWeight R a g k s / ∑ j ∈ Icc 1 t, weakErgodicWeight R a g k j)
            atTop (nhds 0) :=
        tendsto_sum_zero_atTop (Icc 1 (t - 1)) hcoeff_zero
      have hev :
          (fun k : ℝ ↦
            weakErgodicWeight R a g k t / ∑ j ∈ Icc 1 t, weakErgodicWeight R a g k j) =ᶠ[atTop]
            fun k : ℝ ↦ 1 - ∑ s ∈ Icc 1 (t - 1),
              weakErgodicWeight R a g k s / ∑ j ∈ Icc 1 t, weakErgodicWeight R a g k j := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with k hk
        have hden_eq :
            ∑ j ∈ Icc 1 t, weakErgodicWeight R a g k j = ∑ j ∈ Icc 1 t, (j : ℝ) ^ (k / 2) :=
          sum_congr rfl fun j _ ↦ weakErgodicWeight_of_pos R a g hk j
        have hden_pos : 0 < ∑ j ∈ Icc 1 t, weakErgodicWeight R a g k j := by
          rw [hden_eq]
          exact sum_pos (fun j hj ↦ Real.rpow_pos_of_pos
            (Nat.cast_pos.mpr (by have := (mem_Icc.mp hj).1; omega)) _) (nonempty_Icc.mpr ht)
        have hsplit :
            (∑ s ∈ Icc 1 (t - 1), weakErgodicWeight R a g k s) + weakErgodicWeight R a g k t =
              ∑ j ∈ Icc 1 t, weakErgodicWeight R a g k j := by
          have ht_eq : (t - 1) + 1 = t := Nat.sub_add_cancel ht
          conv_rhs => rw [← ht_eq, sum_Icc_succ_top (by omega : 1 ≤ (t - 1) + 1), ht_eq]
        rw [← sum_div, eq_sub_iff_add_eq, add_comm, ← add_div, hsplit, div_self hden_pos.ne']
      simpa using (tendsto_const_nhds.sub hsum_lim).congr' hev.symm
    have hsum_vec :
        Tendsto (fun k : ℝ ↦
          ∑ s ∈ Icc 1 (t - 1),
            (weakErgodicWeight R a g k s / ∑ j ∈ Icc 1 t, weakErgodicWeight R a g k j) • x s)
          atTop (nhds 0) :=
      tendsto_sum_zero_atTop (Icc 1 (t - 1)) fun s hs ↦ by
        simpa using (hcoeff_zero s hs).smul_const (x s)
    have htotal_lim :
        Tendsto (fun k : ℝ ↦
          (∑ s ∈ Icc 1 (t - 1),
              (weakErgodicWeight R a g k s / ∑ j ∈ Icc 1 t, weakErgodicWeight R a g k j) • x s) +
            (weakErgodicWeight R a g k t / ∑ j ∈ Icc 1 t, weakErgodicWeight R a g k j) • x t)
          atTop (nhds (0 + (1 : ℝ) • x t)) :=
      hsum_vec.add (hcoeff_last.smul_const (x t))
    rw [zero_add, one_smul] at htotal_lim
    refine htotal_lim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with k _
    rw [weightedErgodicAvg_def, smul_sum]
    have ht_eq : (t - 1) + 1 = t := Nat.sub_add_cancel ht
    conv_rhs => rw [← ht_eq, sum_Icc_succ_top (by omega : 1 ≤ (t - 1) + 1), ht_eq]
    simp_rw [div_eq_inv_mul, mul_smul]

end RemarksAndCorollaries

section NonVacuityWitness

/-- `cumGradScale a g k` depends only on `g 1, ..., g k`. -/
private lemma cumGradScale_congr (a : ℝ) {H : Type*} [NormedAddCommGroup H] {g₁ g₂ : ℕ → H}
    (k : ℕ) (h : ∀ j ∈ Icc 1 k, g₁ j = g₂ j) :
    cumGradScale a g₁ k = cumGradScale a g₂ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [cumGradScale_succ, cumGradScale_succ,
      ih fun j hj ↦ h j (mem_Icc.mpr ⟨(mem_Icc.mp hj).1, (mem_Icc.mp hj).2.trans (Nat.le_succ k)⟩),
      h (k + 1) (mem_Icc.mpr ⟨by omega, le_rfl⟩)]

/-- Explicit subgradient selector for `f(x) = ‖x‖` in any real inner product space:
`0` at `x = 0` and `‖x‖⁻¹ • x` at `x ≠ 0`. -/
noncomputable def normSubgrad {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x : H) : H := by
  classical
  exact if x = 0 then 0 else (‖x‖)⁻¹ • x

/-- `normSubgrad x` belongs to `convexSubdiff (fun z ↦ ‖z‖) x` for every `x`. -/
theorem normSubgrad_mem_convexSubdiff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x : H) : normSubgrad x ∈ convexSubdiff (fun z : H ↦ ‖z‖) x := by
  classical
  rw [mem_convexSubdiff_iff]
  intro y
  unfold normSubgrad
  split_ifs with hx
  · simp [hx]
  · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    rw [inner_sub_left, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq]
    have hcancel : ‖x‖⁻¹ * ‖x‖ ^ 2 = ‖x‖ := by
      rw [sq]
      field_simp [hx_pos.ne']
    have hcs : ‖x‖⁻¹ * ⟪y, x⟫ ≤ ‖y‖ := by
      calc ‖x‖⁻¹ * ⟪y, x⟫
          ≤ ‖x‖⁻¹ * (‖y‖ * ‖x‖) :=
            mul_le_mul_of_nonneg_left (real_inner_le_norm y x) (inv_nonneg.mpr hx_pos.le)
        _ = ‖y‖ := by field_simp [hx_pos.ne']
    linarith

/-- Recursive construction of a concrete PSG trajectory `(x, g)` on `EuclideanSpace ℝ (Fin 2)` for
`f(z) = ‖z‖` on the unit ball `Metric.closedBall 0 1` starting at `EuclideanSpace.single 0 1`. -/
noncomputable def euclidean2WitnessPair : ℕ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)
  | 0 => (EuclideanSpace.single 0 1, normSubgrad (EuclideanSpace.single 0 1))
  | 1 => (EuclideanSpace.single 0 1, normSubgrad (EuclideanSpace.single 0 1))
  | s + 2 =>
    let gPrev : ℕ → EuclideanSpace ℝ (Fin 2) :=
      fun j ↦ if _hj : j < s + 2 then (euclidean2WitnessPair j).2 else 0
    let xPrev := (euclidean2WitnessPair (s + 1)).1
    let gStep := (euclidean2WitnessPair (s + 1)).2
    let ηStep := lipschitzFreeStepSize 1 (1 / 2) gPrev (s + 1)
    let xNext :=
      projOn (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) (xPrev - ηStep • gStep)
    (xNext, normSubgrad xNext)

/-- **Joint non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`**:
For `f(z) = ‖z‖` on the compact convex unit ball `𝒳 = Metric.closedBall 0 1`, `x^* = 0`, `R = 1`,
`a = 1 / 2`, and initial point `x_1 = EuclideanSpace.single 0 1`, the concrete trajectory from
`euclidean2WitnessPair` satisfies ALL hypotheses of Theorem 1 and Theorem 2 simultaneously (with
`g 1 ≠ 0` so negative `k ∈ [-1, 0)` also holds). -/
theorem euclidean2_witness_ergodic_and_weak_ergodic {t : ℕ} (ht : 1 ≤ t) {k : ℝ} (hk : -1 ≤ k) :
    let 𝒳 : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ ‖z‖
    let x : ℕ → EuclideanSpace ℝ (Fin 2) := fun s ↦ (euclidean2WitnessPair s).1
    let g : ℕ → EuclideanSpace ℝ (Fin 2) := fun s ↦ (euclidean2WitnessPair s).2
    IsMinimizerOn f 𝒳 0 ∧
      InClosedBallOn 𝒳 0 1 ∧
      IsPSGTrajectory f 𝒳 (lipschitzFreeStepSize 1 (1 / 2) g) g x t ∧
      f (ergodicAvg x t) - f 0 ≤ ((3 * 1) / (2 * Real.sqrt (t : ℝ))) * maxSubgradNorm g t ∧
      f (weightedErgodicAvg (weakErgodicWeight 1 (1 / 2) g k) x t) - f 0 ≤
        (((t : ℝ) ^ ((k + 1) / 2) + ∑ s ∈ Icc 1 t, (s : ℝ) ^ ((k - 1) / 2)) /
          (2 * ∑ s ∈ Icc 1 t, (s : ℝ) ^ (k / 2))) * 1 * maxSubgradNorm g t := by
  intro 𝒳 f x g
  have h𝒳_ne : 𝒳.Nonempty := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have h𝒳_compact : IsCompact 𝒳 := isCompact_closedBall 0 1
  have h𝒳_conv : Convex ℝ 𝒳 := convex_closedBall 0 1
  have hf_conv : ConvexOn ℝ 𝒳 f := (convexOn_norm convex_univ).subset (Set.subset_univ 𝒳) h𝒳_conv
  have hmin : IsMinimizerOn f 𝒳 0 := by
    rw [isMinimizerOn_iff]
    exact ⟨Metric.mem_closedBall_self zero_le_one, fun z _ ↦ by simp [f]⟩
  have hball : InClosedBallOn 𝒳 0 1 := by
    rw [inClosedBallOn_iff]
    intro z hz
    simpa [𝒳] using hz
  have hx1 : x 1 = EuclideanSpace.single 0 1 := by
    simp [x, euclidean2WitnessPair]
  have hx1_mem : x 1 ∈ 𝒳 := by
    rw [hx1]
    simp [𝒳]
  have hg_def : ∀ s : ℕ, g s = normSubgrad (x s) := by
    intro s
    cases s with
    | zero => simp [x, g, euclidean2WitnessPair]
    | succ s =>
      cases s with
      | zero => simp [x, g, euclidean2WitnessPair]
      | succ s => simp [x, g, euclidean2WitnessPair]
  have hx_succ : ∀ s : ℕ, 1 ≤ s →
      x (s + 1) = projOn 𝒳 (x s - lipschitzFreeStepSize 1 (1 / 2) g s • g s) := by
    intro s hs
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hs
    rw [show 1 + m + 1 = m + 2 by ring]
    dsimp [x, g]
    rw [euclidean2WitnessPair]
    simp only [show m + 1 = 1 + m by ring]
    have hstep_eq :
        lipschitzFreeStepSize 1 (1 / 2)
            (fun j ↦ if _hj : j < m + 2 then (euclidean2WitnessPair j).2 else 0) (1 + m) =
          lipschitzFreeStepSize 1 (1 / 2) (fun j ↦ (euclidean2WitnessPair j).2) (1 + m) := by
      rw [lipschitzFreeStepSize_def, lipschitzFreeStepSize_def]
      congr 2
      exact cumGradScale_congr (1 / 2) (1 + m) fun j hj ↦ by
        rw [dite_eq_left_iff]
        intro hnot
        exfalso
        apply hnot
        have := (mem_Icc.mp hj).2
        omega
    rw [hstep_eq]
  have htraj : IsPSGTrajectory f 𝒳 (lipschitzFreeStepSize 1 (1 / 2) g) g x t := by
    rw [isPSGTrajectory_def]
    refine ⟨hx1_mem, fun s hs ↦ ?_⟩
    have hgs : g s = normSubgrad (x s) := hg_def s
    exact ⟨hgs ▸ normSubgrad_mem_convexSubdiff (x s), hx_succ s (mem_Icc.mp hs).1⟩
  have hg1 : g 1 ≠ 0 := by
    rw [hg_def 1, hx1]
    unfold normSubgrad
    have hne : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ≠ 0 := by
      intro h0
      have := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
      simp at this
    by_cases h0 : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) = 0
    · exact absurd h0 hne
    · simp [h0]
  refine ⟨hmin, hball, htraj, ?_, ?_⟩
  · exact ergodic_convergence h𝒳_ne h𝒳_compact h𝒳_conv hf_conv
      (Metric.mem_closedBall_self zero_le_one) zero_le_one hball
      (by norm_num) (by norm_num) ht htraj
  · exact weak_ergodic_convergence h𝒳_ne h𝒳_compact h𝒳_conv hf_conv
      (Metric.mem_closedBall_self zero_le_one) zero_le_one hball
      (by norm_num) (by norm_num) hk ht (fun _ ↦ ⟨zero_lt_one, hg1⟩) htraj

end NonVacuityWitness

end Papers.arxiv_2410_22336

end
