module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ya-xiang Yuan, Yi Zhang, "A Symplectic
   Discretization Based Proximal Point Algorithm for Convex Minimization", arXiv:2412.09077,
   https://arxiv.org/abs/2412.09077. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_09077.ContinuousLyapunov
public import Papers.arxiv_2412_09077.CounterexampleBounds

import PaperLib.Optimization.FirstOrder.ConvexGradient
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Counterexample to Literal Theorem 2 Without Lower Bound `c_t ≥ γ₁ a_t`

This module provides the explicit 1D symplectic ODE counterexample showing that Theorem 2
(`\label{thm:oecontinuousrate}` in `arXiv:2412.09077v1`, Section 2, lines 290–313) fails if the
lower bound `c_t ≥ γ₁ a_t` is omitted, even when `c_t` is continuous and uniformly bounded below
by `1 / 4`.

## Main declarations

* `Papers.arxiv_2412_09077.counterexample_thm2_omitted_c_lower_bound`: explicit 1D witness on
  `H = ℝ`, `L = id`, `f(x) = x² / 2`, `a(t) = 2 exp t`, `b(t) = 1 / 2`, `x₀ = 1` with continuous
  `c(t) ≥ 1 / 4` such that all stated hypotheses of literal Theorem 2 hold while
  `A_t (f(X_t) - f^*)` repeatedly reaches `r_∞² / 2 > 0` and fails to tend to `0`.

## Source correspondence

* Section 2 of `arXiv:2412.09077v1` (`Manuscript.tex`, lines 290–313):
  `Papers.arxiv_2412_09077.counterexample_thm2_omitted_c_lower_bound`.

## Formalization Notes

* `\label{thm:oecontinuousrate}` (Section 2, lines 290–313): omits a lower bound `c_t ≥ γ₁ a_t`
  (`γ₁ > 0`). See `Papers.arxiv_2412_09077.continuous_tendsto_zero_of_linear_growth` in
  `Papers.arxiv_2412_09077.ContinuousLittleOLinear` for the repaired theorem.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2412_09077

section CounterexampleThm2

private lemma ceX_hasDerivWithinAt {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt ceX
      (-(1 / 2 : ℝ) * ceX t - ceKappa t * ceU t * ceX t -
        Real.exp (-t / 2) * ceR t * Real.sin (ceTheta t) * ceVec t (ceTheta t)) (Ici 0) t := by
  have h1 : HasDerivWithinAt (fun s ↦ Real.exp (-s / 2))
      (-(1 / 2 : ℝ) * Real.exp (-t / 2)) (Ici 0) t := by
    have hlin : HasDerivWithinAt (fun s : ℝ ↦ -s / 2) (-(1 / 2 : ℝ)) (Ici 0) t := by
      simpa [neg_div] using ((hasDerivAt_id t).neg.div_const 2).hasDerivWithinAt
    convert hlin.exp using 1; ring
  have hmul := (h1.mul (hasDerivWithinAt_ceR ht)).mul (hasDerivWithinAt_ceTheta ht).cos
  convert hmul using 1
  · ext s; simp only [ceX_apply, Pi.mul_apply]
  · simp only [ceX_apply, ceU_apply, Pi.mul_apply]; ring

private lemma ceZ_hasDerivWithinAt {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt ceZ (-(2 * Real.exp t) * ceX t) (Ici 0) t := by
  have hmul := (hasDerivWithinAt_ceR ht).mul (hasDerivWithinAt_ceTheta ht).sin
  convert hmul using 1
  · ext s; simp only [ceZ_apply, Pi.mul_apply]
  · have hsin2 : Real.sin (2 * ceTheta t) = 2 * Real.sin (ceTheta t) * Real.cos (ceTheta t) :=
      Real.sin_two_mul (ceTheta t)
    have hexp : Real.exp t * Real.exp (-t / 2) = Real.exp (t / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [ceVec_apply, ceX_apply, hsin2]
    linear_combination -(2 * ceR t * Real.cos (ceTheta t)) * hexp

private lemma ce_isSymplecticODESol :
    let L : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
    let f : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * x ^ 2
    let a : ℝ → ℝ := fun t ↦ 2 * Real.exp t
    let b : ℝ → ℝ := fun _ ↦ 1 / 2
    let c : ℝ → ℝ := fun t ↦ (ceKappa t - 3 / 2) / 2
    IsSymplecticODESol L isPosDefOp_id f a b c 1 ceX ceZ := by
  intro L f a b c
  have hgrad : ∀ x : ℝ, gradient f x = x := fun x ↦ by
    have hd : HasDerivAt f x x := by
      convert (hasDerivAt_pow 2 x).const_mul (1 / 2 : ℝ) using 1
      ring
    exact hd.hasGradientAt'.gradient
  have hX_zero : ceX 0 = 1 := by
    simp only [ceX_apply, zero_div, neg_zero, Real.exp_zero, one_mul, ceR_zero, ceTheta_zero,
      Real.cos_pi_div_four]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hZ_zero : ceZ 0 = 1 := by
    simp only [ceZ_apply, ceR_zero, ceTheta_zero, Real.sin_pi_div_four]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [isSymplecticODESol_iff]
  have ha_pos : ∀ t, 0 < a t := fun t ↦ by dsimp [a]; positivity
  have hb_pos : ∀ t, 0 < b t := fun t ↦ by dsimp [b]; positivity
  have hc_pos : ∀ t, 0 < c t := fun t ↦ by dsimp [c]; linarith [two_le_ceKappa t]
  refine ⟨fun t _ ↦ ⟨ha_pos t, hb_pos t, hc_pos t⟩,
    ⟨(ha_pos 0).le, (hb_pos 0).le, (hc_pos 0).le⟩,
    ?_, fun t ht ↦ (ceX_hasDerivWithinAt ht).differentiableWithinAt,
    fun t ht ↦ (ceZ_hasDerivWithinAt ht).differentiableWithinAt,
    hX_zero, hZ_zero, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have heq : (fun s ↦ a s * b s) = fun s ↦ Real.exp s := funext fun s ↦ by dsimp [a, b]; ring
    rw [heq]; exact Real.differentiable_exp.differentiableOn
  · rw [(ceX_hasDerivWithinAt ht).derivWithin (uniqueDiffOn_Ici 0 t ht), posDefInv_id, hgrad]
    have hsin2 : Real.sin (2 * ceTheta t) = 2 * Real.sin (ceTheta t) * Real.cos (ceTheta t) :=
      Real.sin_two_mul (ceTheta t)
    have hcs := Real.sin_sq_add_cos_sq (ceTheta t)
    have hexp : Real.exp (-t / 2) * Real.exp (t / 2) = 1 := by
      rw [← Real.exp_add, show -t / 2 + t / 2 = 0 by ring, Real.exp_zero]
    dsimp [b, c, smul_eq_mul]
    rw [ceVec_apply, ceX_apply, ceZ_apply, ceU_apply, hsin2]
    linear_combination
      (1 / 2 * ceR t * Real.exp (-t / 2) * ceKappa t * Real.cos (ceTheta t)) * hcs -
      (ceR t * Real.sin (ceTheta t)) * hexp
  · rw [(ceZ_hasDerivWithinAt ht).derivWithin (uniqueDiffOn_Ici 0 t ht), posDefInv_id, hgrad]
    simp [a, smul_eq_mul]

private lemma ceU_ten_add_le (k : ℕ) :
    ceU ((10 + k : ℕ) : ℝ) ≤ Real.exp (-2 * ((10 + k : ℕ) : ℝ)) := by
  induction k with
  | zero => convert ceU_ten_le using 2; norm_num
  | succ k ih =>
    have hk := ce_step_n (n := 10 + k) (by omega) ih
    convert hk.1 using 2; push_cast; ring

private lemma ce_oscillation_points (T : ℝ) : ∃ t ≥ T, 0 ≤ t ∧ ceU t = 1 := by
  obtain ⟨k, hk⟩ := exists_nat_ge (max T 0)
  have hkT : ((10 + k : ℕ) : ℝ) ≥ T := by
    have : T ≤ (k : ℝ) := (le_max_left T 0).trans hk
    push_cast; linarith
  obtain ⟨t_k, ht_k_mem, hu_tk⟩ := (ce_step_n (n := 10 + k) (by omega) (ceU_ten_add_le k)).2.1
  have ht_k_ge : ((10 + k : ℕ) : ℝ) ≤ t_k := by simpa [Nat.cast_add] using ht_k_mem.1
  exact ⟨t_k, hkT.trans ht_k_ge, le_trans (by positivity) ht_k_ge, hu_tk⟩

private lemma ce_tail_summable :
    Summable (fun k : ℕ ↦
      2 * ceDelta (10 + k) + 6 * Real.exp (-((10 + k : ℕ) : ℝ) - 20) +
        1460 * Real.exp (-((10 + k : ℕ) : ℝ)) +
        16 * Real.exp (((10 + k : ℕ) : ℝ) + 1) / ceKn (10 + k)) := by
  have hgeom : ∀ c : ℝ, c < 0 → Summable (fun k : ℕ ↦ Real.exp (c * k)) := fun c hc ↦ by
    have heq : (fun k : ℕ ↦ Real.exp (c * k)) = fun k : ℕ ↦ Real.exp c ^ k :=
      funext fun k ↦ by rw [← Real.exp_nat_mul]; congr 1; ring
    rw [heq]; exact summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.2 hc)
  have hs1 : Summable (fun k : ℕ ↦ 2 * ceDelta (10 + k)) := by
    have h1 : (fun k : ℕ ↦ 2 * ceDelta (10 + k)) =
        fun k : ℕ ↦ (2 * Real.pi * Real.exp (-5)) * Real.exp ((-1 / 2 : ℝ) * k) := funext fun k ↦ by
      rw [ceDelta_apply]; push_cast
      rw [← mul_assoc 2 Real.pi, mul_assoc (2 * Real.pi) (Real.exp (-5)), ← Real.exp_add]
      congr 3; ring
    rw [h1]; exact (hgeom (-1 / 2) (by norm_num)).mul_left _
  have hs2 : Summable (fun k : ℕ ↦ 6 * Real.exp (-((10 + k : ℕ) : ℝ) - 20)) := by
    have h1 : (fun k : ℕ ↦ 6 * Real.exp (-((10 + k : ℕ) : ℝ) - 20)) =
        fun k : ℕ ↦ (6 * Real.exp (-30)) * Real.exp ((-1 : ℝ) * k) := funext fun k ↦ by
      push_cast
      rw [mul_assoc, ← Real.exp_add, show (-30 : ℝ) + (-1 : ℝ) * k = -(10 + k) - 20 by ring]
    rw [h1]; exact (hgeom (-1) (by norm_num)).mul_left _
  have hs3 : Summable (fun k : ℕ ↦ 1460 * Real.exp (-((10 + k : ℕ) : ℝ))) := by
    have h1 : (fun k : ℕ ↦ 1460 * Real.exp (-((10 + k : ℕ) : ℝ))) =
        fun k : ℕ ↦ (1460 * Real.exp (-10)) * Real.exp ((-1 : ℝ) * k) := funext fun k ↦ by
      push_cast; rw [mul_assoc, ← Real.exp_add, show (-10 : ℝ) + (-1 : ℝ) * k = -(10 + k) by ring]
    rw [h1]; exact (hgeom (-1) (by norm_num)).mul_left _
  have hs4 : Summable (fun k : ℕ ↦ 16 * Real.exp (((10 + k : ℕ) : ℝ) + 1) / ceKn (10 + k)) := by
    refine Summable.of_nonneg_of_le (fun k ↦ by rw [ceKn_apply]; positivity) (fun k ↦ ?_)
      ((hgeom (-2) (by norm_num)).mul_left (16 * Real.exp (-19)))
    have hKn : Real.exp (3 * ((10 + k : ℕ) : ℝ)) ≤ ceKn (10 + k) := by rw [ceKn_apply]; linarith
    have hdiv : 16 * Real.exp (((10 + k : ℕ) : ℝ) + 1) / ceKn (10 + k) ≤
        16 * Real.exp (((10 + k : ℕ) : ℝ) + 1) / Real.exp (3 * ((10 + k : ℕ) : ℝ)) :=
      div_le_div_of_nonneg_left (by positivity) (Real.exp_pos _) hKn
    have heq : 16 * Real.exp (((10 + k : ℕ) : ℝ) + 1) / Real.exp (3 * ((10 + k : ℕ) : ℝ)) =
        16 * Real.exp (-19) * Real.exp ((-2 : ℝ) * k) := by
      rw [div_eq_mul_inv, ← Real.exp_neg, mul_assoc 16 _ _, ← Real.exp_add,
        mul_assoc 16 _ _, ← Real.exp_add]; push_cast; congr 2; ring
    linarith
  exact ((hs1.add hs2).add hs3).add hs4

private lemma ceR_lower_bound : ∃ B : ℝ, ∀ t ≥ 0, Real.sqrt 2 * Real.exp (-B) ≤ ceR t := by
  set I_ten : ℝ := ∫ t in (0 : ℝ)..10, ceKappa t * ceU t
  set f_tail : ℕ → ℝ := fun k ↦
    2 * ceDelta (10 + k) + 6 * Real.exp (-((10 + k : ℕ) : ℝ) - 20) +
      1460 * Real.exp (-((10 + k : ℕ) : ℝ)) +
      16 * Real.exp (((10 + k : ℕ) : ℝ) + 1) / ceKn (10 + k)
  set S_tail : ℝ := ∑' k : ℕ, f_tail k
  have hint_0n : ∀ N : ℕ, IntervalIntegrable (fun s ↦ ceKappa s * ceU s) volume 0 (N : ℝ) :=
    fun N ↦ ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le (Nat.cast_nonneg N)]
      simpa only [ceU_apply] using continuousOn_integrand.mono Icc_subset_Ici_self)
  refine ⟨I_ten + S_tail, fun t ht ↦ ?_⟩
  have hint_le : ∫ s in (0 : ℝ)..t, ceKappa s * ceU s ≤ I_ten + S_tail := by
    rcases le_or_gt t 10 with ht10 | ht10
    · have hm : t ∈ uIcc (0 : ℝ) 10 := by rw [uIcc_of_le (by norm_num)]; exact ⟨ht, ht10⟩
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        ((hint_0n 10).mono_set (uIcc_subset_uIcc_left hm))
        ((hint_0n 10).mono_set (uIcc_subset_uIcc_right hm))
      have hnn : 0 ≤ ∫ s in t..10, ceKappa s * ceU s :=
        intervalIntegral.integral_nonneg ht10 fun s _ ↦
          mul_nonneg (by linarith [two_le_ceKappa s]) (ceU_nonneg s)
      have hS_nn : 0 ≤ S_tail := tsum_nonneg fun k ↦ by
        dsimp [f_tail]; rw [ceDelta_apply, ceKn_apply]; positivity
      dsimp [I_ten] at *; linarith
    · set m : ℕ := Nat.floor t - 10
      have hfl : Nat.floor t = 10 + m := by
        have h10 : 10 ≤ Nat.floor t := Nat.le_floor ht10.le; omega
      have htm2 : t ≤ ((10 + m + 1 : ℕ) : ℝ) := by
        have hlt := Nat.lt_floor_add_one t; rw [hfl] at hlt; push_cast at hlt ⊢; exact hlt.le
      have hsplit_t : ∫ s in (0 : ℝ)..t, ceKappa s * ceU s ≤
          ∫ s in (0 : ℝ)..((10 + m + 1 : ℕ) : ℝ), ceKappa s * ceU s := by
        have hmt : t ∈ uIcc (0 : ℝ) ((10 + m + 1 : ℕ) : ℝ) := by
          rw [uIcc_of_le (by positivity)]; exact ⟨ht, htm2⟩
        have hsp := intervalIntegral.integral_add_adjacent_intervals
          ((hint_0n (10 + m + 1)).mono_set (uIcc_subset_uIcc_left hmt))
          ((hint_0n (10 + m + 1)).mono_set (uIcc_subset_uIcc_right hmt))
        have hnn : 0 ≤ ∫ s in t..((10 + m + 1 : ℕ) : ℝ), ceKappa s * ceU s :=
          intervalIntegral.integral_nonneg htm2 fun s _ ↦
            mul_nonneg (by linarith [two_le_ceKappa s]) (ceU_nonneg s)
        linarith
      have hstep_sum : ∀ j ≤ m + 1,
          ∫ s in (0 : ℝ)..((10 + j : ℕ) : ℝ), ceKappa s * ceU s =
            I_ten + ∑ k ∈ Finset.range j,
              ∫ s in ((10 + k : ℕ) : ℝ)..((10 + k + 1 : ℕ) : ℝ), ceKappa s * ceU s := by
        intro j hj
        induction j with
        | zero => simp [I_ten]
        | succ j ih =>
          have hsub1 : ((10 + j : ℕ) : ℝ) ∈ uIcc (0 : ℝ) ((10 + (j + 1) : ℕ) : ℝ) := by
            rw [uIcc_of_le (by positivity)]; exact ⟨by positivity, by exact_mod_cast Nat.le_succ _⟩
          have hsp := intervalIntegral.integral_add_adjacent_intervals
            ((hint_0n (10 + (j + 1))).mono_set (uIcc_subset_uIcc_left hsub1))
            ((hint_0n (10 + (j + 1))).mono_set (uIcc_subset_uIcc_right hsub1))
          rw [← hsp, ih (Nat.le_of_succ_le hj), Finset.sum_range_succ, add_assoc, Nat.add_assoc]
      have hfin_le : ∑ k ∈ Finset.range (m + 1),
          ∫ s in ((10 + k : ℕ) : ℝ)..((10 + k + 1 : ℕ) : ℝ), ceKappa s * ceU s ≤ S_tail := by
        calc ∑ k ∈ Finset.range (m + 1),
              ∫ s in ((10 + k : ℕ) : ℝ)..((10 + k + 1 : ℕ) : ℝ), ceKappa s * ceU s
            ≤ ∑ k ∈ Finset.range (m + 1), f_tail k := Finset.sum_le_sum fun k _ ↦ by
              have hk := ce_step_n (n := 10 + k) (by omega) (ceU_ten_add_le k)
              simpa [f_tail, Nat.cast_add] using hk.2.2
          _ ≤ S_tail := ce_tail_summable.sum_le_tsum (Finset.range (m + 1))
              (fun k _ ↦ by dsimp [f_tail]; rw [ceDelta_apply, ceKn_apply]; positivity)
      rw [show 10 + m + 1 = 10 + (m + 1) from rfl] at hsplit_t
      linarith [hstep_sum (m + 1) le_rfl]
  rw [ceR_apply]; simp only [← ceU_apply]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg hint_le))
    (Real.sqrt_pos.2 two_pos).le

/-- **Counterexample to literal Theorem 2:** omitting the lower
bound `c_t ≥ γ₁ a_t`, all stated hypotheses of Theorem 2 hold on `H = ℝ`, `L = id`,
`f(x) = x² / 2`, `a(t) = 2 exp t`, `b(t) = 1 / 2`, `x₀ = 1` with continuous `c(t) ≥ 1 / 4`,
yet `A_t (f(X_t) - f^*)` repeatedly reaches `r_∞² / 2 > 0` and does not converge to `0`. -/
theorem counterexample_thm2_omitted_c_lower_bound :
    let L : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
    let f : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * x ^ 2
    let a : ℝ → ℝ := fun t ↦ 2 * Real.exp t
    let b : ℝ → ℝ := fun _ ↦ 1 / 2
    let x₀ : ℝ := 1
    ∃ c X Z : ℝ → ℝ, ∃ hL : IsPosDefOp L,
      Continuous c ∧ ConvexOn ℝ univ f ∧ ContDiff ℝ 1 f ∧
      (0 : ℝ) ∈ realMinimizerSet f ∧ IsSymplecticODESol L hL f a b c x₀ X Z ∧
      (∀ t ≥ 0, deriv (fun s ↦ a s * b s) t = (1 / 2 : ℝ) * a t) ∧
      (∀ t ≥ 0, (2 : ℝ) * (a t * b t) ≤ a t) ∧ (∀ t, 1 / 4 ≤ c t) ∧
      ¬ Tendsto (fun t ↦ (a t * b t) * (f (X t) - realMinValue f)) atTop (𝓝 0) := by
  intro L f a b x₀
  refine ⟨fun t ↦ (ceKappa t - 3 / 2) / 2, ceX, ceZ, isPosDefOp_id, ?_, ?_, ?_, ?_,
    ce_isSymplecticODESol, ?_, ?_, ?_, ?_⟩
  · exact (continuous_ceKappa.sub continuous_const).div_const 2
  · exact (even_two.convexOn_pow (𝕜 := ℝ)).smul (by norm_num)
  · exact contDiff_const.mul (contDiff_id.pow 2)
  · rw [mem_realMinimizerSet_iff]
    intro y; change (1 / 2 : ℝ) * (0 : ℝ) ^ 2 ≤ (1 / 2 : ℝ) * y ^ 2; norm_num; positivity
  · intro t _
    have heq : (fun s ↦ a s * b s) = fun s ↦ Real.exp s := funext fun s ↦ by dsimp [a, b]; ring
    rw [heq, Real.deriv_exp]; dsimp [a]; ring
  · intro t _; dsimp [a, b]; linarith
  · intro t; linarith [two_le_ceKappa t]
  · intro htend
    have hmin0 : (0 : ℝ) ∈ realMinimizerSet f := by
      rw [mem_realMinimizerSet_iff]
      intro y; change (1 / 2 : ℝ) * (0 : ℝ) ^ 2 ≤ (1 / 2 : ℝ) * y ^ 2; norm_num; positivity
    have hmin_val : realMinValue f = 0 := by rw [realMinValue_eq_apply hmin0]; norm_num [f]
    rw [hmin_val] at htend
    obtain ⟨B, hr_lb⟩ := ceR_lower_bound
    set ε : ℝ := Real.exp (-2 * B) / 2
    obtain ⟨T, hT⟩ :=
      eventually_atTop.1 (htend.eventually (Metric.ball_mem_nhds 0 (by positivity : 0 < ε)))
    obtain ⟨t_k, ht_k_ge, ht_k_nn, hu_tk⟩ := ce_oscillation_points T
    have hball := hT t_k ht_k_ge
    have hnn : 0 ≤ a t_k * b t_k * (f (ceX t_k) - 0) := by
      dsimp [a, b, f]
      have : 0 ≤ 2 * Real.exp t_k * (1 / 2) := by positivity
      have : 0 ≤ (1 / 2 : ℝ) * ceX t_k ^ 2 - 0 := by rw [sub_zero]; positivity
      positivity
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hball
    have hval_eq : (a t_k * b t_k) * (f (ceX t_k) - 0) = (1 / 2 : ℝ) * ceR t_k ^ 2 * ceU t_k := by
      have hexp : Real.exp t_k * (Real.exp (-t_k / 2)) ^ 2 = 1 := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; ring_nf; exact Real.exp_zero
      dsimp [a, b, f]
      rw [ceX_apply, ceU_apply]
      linear_combination (1 / 2 * ceR t_k ^ 2 * Real.cos (ceTheta t_k) ^ 2) * hexp
    have hr_sq_lb : 2 * Real.exp (-2 * B) ≤ ceR t_k ^ 2 := by
      have h1 := pow_le_pow_left₀ (by positivity) (hr_lb t_k ht_k_nn) 2
      rw [mul_pow, Real.sq_sqrt two_pos.le, ← Real.exp_nat_mul] at h1
      simpa [show (2 : ℕ) * (-B) = -2 * B by ring] using h1
    rw [hval_eq, hu_tk, mul_one] at hball
    have hexp_pos : 0 < Real.exp (-2 * B) := Real.exp_pos _
    dsimp [ε] at hball
    linarith

end CounterexampleThm2

end Papers.arxiv_2412_09077
