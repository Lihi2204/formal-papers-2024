module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxence Lamarque, Luke Bhan, Yuanyuan Shi,
   Miroslav Krstic, "Adaptive Neural-Operator Backstepping Control of a Benchmark Hyperbolic
   PDE", arXiv:2401.07862 (v1), https://arxiv.org/abs/2401.07862v1. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_07862.LyapunovAdaptiveTheorems

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Counterexample to Literal `\label{eq:w_l2_bound}` and Non-Vacuity Witnesses

Formalizes the closed-loop counterexample `not_w_l2_deriv_bound_literal` to the literal
inequality `\label{eq:w_l2_bound}` (line 793) and the concrete non-zero decaying-wave joint
non-vacuity witnesses `lyapunov_stability_nonvacuity_witness` for `exact_adaptive_stability`
(Theorem 1) and `lyapunov_adaptive_stability_of_deeponet` (Theorem 4) in Lamarque–Bhan–Shi–Krstic
(`arXiv:2401.07862v1`).

## Main declarations

- `Papers.arxiv_2401_07862.not_w_l2_deriv_bound_literal`
- `Papers.arxiv_2401_07862.lyapunov_stability_nonvacuity_witness`

## Source correspondence

- Section 5 (`\label{eq:w_l2_bound}`, line 793): `not_w_l2_deriv_bound_literal`.
- Section 2 + Section 4 + Section 7 (`arXiv:2401.07862v1`): `lyapunov_stability_nonvacuity_witness`.

## Formalization Notes

- Section 5 (`\label{eq:w_l2_bound}`, line 793) omits a factor of $2$ from
  $\frac{d}{dt}\|w(t)\|^2$ on $w(0, t)^2 / 2$ and $|w(0, t)|$ on $2B\|w\|$;
  `not_w_l2_deriv_bound_literal` exhibits a smooth closed-loop counterexample violating the
  literal inequality at $t = 0$.
-/

public section

namespace Papers.arxiv_2401_07862

open MeasureTheory Set Filter Topology intervalIntegral

/-! ### Counterexample to Literal `\label{eq:w_l2_bound}` and Non-Vacuity Witnesses -/

section LiteralBoundCounterexampleAndWitness

private noncomputable def wWave (z : ℝ) : ℝ := if z ≤ 1 then (1 - z) ^ 10 else 0

private noncomputable def wWaveDeriv (z : ℝ) : ℝ := if z ≤ 1 then -10 * (1 - z) ^ 9 else 0

private lemma continuous_wWave : Continuous wWave :=
  Continuous.if_le (by fun_prop) continuous_const continuous_id continuous_const fun z hz ↦ by
    rw [hz]; simp

private lemma continuous_wWaveDeriv : Continuous wWaveDeriv :=
  Continuous.if_le (by fun_prop) continuous_const continuous_id continuous_const fun z hz ↦ by
    rw [hz]; simp

private lemma hasDerivAt_wWave (z : ℝ) : HasDerivAt wWave (wWaveDeriv z) z := by
  rcases lt_trichotomy z 1 with hz | rfl | hz
  · have h1 : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) z :=
      ((hasDerivAt_id z).const_sub (1 : ℝ)).congr_deriv (by ring)
    simpa [wWaveDeriv, hz.le] using ((h1.pow 10).congr_deriv (by ring)).congr_of_eventuallyEq
      (Eventually.mono (Iio_mem_nhds hz) fun y hy ↦ by simp [wWave, (mem_Iio.mp hy).le])
  · rw [wWaveDeriv, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h, sub_self, zero_pow (by norm_num),
      mul_zero, ← hasDerivWithinAt_univ, ← Iic_union_Ici (a := (1 : ℝ))]
    have h1 : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) 1 :=
      ((hasDerivAt_id (1 : ℝ)).const_sub (1 : ℝ)).congr_deriv (by ring)
    exact (((h1.pow 10).congr_deriv (by norm_num)).hasDerivWithinAt.congr
      (fun y hy ↦ by simp [wWave, mem_Iic.mp hy]) (by simp [wWave])).union
      ((hasDerivWithinAt_const (1 : ℝ) (Ici 1) (0 : ℝ)).congr (fun y hy ↦ by
        rcases eq_or_lt_of_le (mem_Ici.mp hy) with rfl | h
        · simp [wWave]
        · simp [wWave, not_le.mpr h]) (by simp [wWave]))
  · simpa [wWaveDeriv, not_le.mpr hz] using (hasDerivAt_const z (0 : ℝ)).congr_of_eventuallyEq
      (Eventually.mono (Ioi_mem_nhds hz) fun y hy ↦ by simp [wWave, not_le.mpr (mem_Ioi.mp hy)])

private lemma wWave_nonneg (z : ℝ) : 0 ≤ wWave z := by
  dsimp [wWave]; split_ifs with h <;> [exact pow_nonneg (sub_nonneg.mpr h) 10; exact le_rfl]

private lemma wWave_le_one {z : ℝ} (hz : 0 ≤ z) : wWave z ≤ 1 := by
  dsimp [wWave]
  split_ifs with h <;> [exact pow_le_one₀ (sub_nonneg.mpr h) (by linarith); exact zero_le_one]

private lemma wWaveDeriv_abs_le {z : ℝ} (hz : 0 ≤ z) : |wWaveDeriv z| ≤ 10 := by
  dsimp [wWaveDeriv]; split_ifs with h
  · rw [abs_mul, abs_neg, show |(10 : ℝ)| = 10 by norm_num,
      abs_of_nonneg (pow_nonneg (sub_nonneg.mpr h) 9)]
    linarith [(pow_le_one₀ (sub_nonneg.mpr h) (by linarith) : (1 - z) ^ 9 ≤ 1)]
  · norm_num

private lemma wWave_eq_zero_of_ge {z : ℝ} (hz : 1 ≤ z) : wWave z = 0 := by
  dsimp [wWave]; split_ifs with h
  · rw [le_antisymm hz h, sub_self, zero_pow (by norm_num)]
  · rfl

private lemma integral_wWave_sq : ∫ x in (0 : ℝ)..1, (wWave x) ^ 2 = 1 / 21 := by
  have hc : ∫ x in (0 : ℝ)..1, (wWave x) ^ 2 = ∫ x in (0 : ℝ)..1, (1 - x) ^ 20 :=
    intervalIntegral.integral_congr fun x hx ↦ by
      rw [uIcc_of_le zero_le_one] at hx; simp [wWave, hx.2]; ring
  have hd : ∀ x : ℝ, HasDerivAt (fun y ↦ -(1 - y) ^ 21 / 21) ((1 - x) ^ 20) x := fun x ↦
    ((((hasDerivAt_id x).const_sub (1 : ℝ)).pow 21).neg.div_const 21).congr_deriv
      (by dsimp; ring)
  rw [hc, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hd x)
    ((by fun_prop : Continuous fun x : ℝ ↦ (1 - x) ^ 20).intervalIntegrable 0 1)]
  norm_num

private lemma exp_one_lt_three : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]

private lemma exp_half_lt_two : Real.exp (1 / 2 : ℝ) < 2 := by
  have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
  have hlt : Real.exp 1 < 4 := by linarith [exp_one_lt_three]
  nlinarith [Real.exp_pos (1 / 2 : ℝ)]

private lemma exp_small_le {x : ℝ} (hx1 : x < 1) : Real.exp x ≤ (1 - x)⁻¹ := by
  have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  rw [Real.exp_neg] at h1
  have h2 := inv_anti₀ (sub_pos.mpr hx1) h1
  rwa [inv_inv] at h2

private lemma hasDerivAt_wWave_add_right (x t : ℝ) :
    HasDerivAt (fun y ↦ wWave (y + t)) (wWaveDeriv (x + t)) x := by
  simpa [Function.comp_def, mul_one] using
    (hasDerivAt_wWave (x + t)).comp x ((hasDerivAt_id x).add_const t)

private lemma hasDerivAt_wWave_add_left (x t : ℝ) :
    HasDerivAt (fun s ↦ wWave (x + s)) (wWaveDeriv (x + t)) t := by
  simpa [Function.comp_def, mul_one] using
    (hasDerivAt_wWave (x + t)).comp t ((hasDerivAt_id t).const_add x)

private lemma waveZeroBetaSolution {B c γ : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (hγ0 : 0 < γ) (hγB : γ * Real.exp c < B) :
    let u : ℝ → ℝ → ℝ := fun x t ↦ wWave (x + t)
    let ux : ℝ → ℝ → ℝ := fun x t ↦ wWaveDeriv (x + t)
    let Wc : ℝ → ℝ := fun t ↦ weightedL2Sq01 c (fun x ↦ u x t)
    let τ : ℝ → ℝ → ℝ := fun x t ↦ (γ / (1 + Wc t)) * (Real.exp (c * x) * u x t) * u 0 t
    let βhat : ℝ → ℝ → ℝ := fun x t ↦ ∫ s in (0 : ℝ)..t, τ x s
    Continuous (Function.uncurry u) ∧ Continuous (Function.uncurry ux) ∧
    Continuous (Function.uncurry τ) ∧ Continuous (Function.uncurry βhat) ∧
    (∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0,
      HasDerivWithinAt (fun y ↦ u y t) (ux x t) (Icc (0 : ℝ) 1) x) ∧
    (∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0, HasDerivWithinAt (fun s ↦ u x s) (ux x t) (Ici (0 : ℝ)) t) ∧
    (∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0, HasDerivWithinAt (fun s ↦ βhat x s) (τ x t) (Ici (0 : ℝ)) t) ∧
    (∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0, |τ x t| ≤ γ * Real.exp c) ∧
    (∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0, |βhat x t| ≤ γ * Real.exp c) ∧
    (∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0, projOp B (τ x t) (βhat x t) = τ x t) ∧
    (∀ t ≥ 0, ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |τ x t - τ y t| ≤ (33 * γ) * |x - y|) ∧
    (∀ t ≥ 0, ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      |βhat x t - βhat y t| ≤ (33 * γ) * |x - y|) := by
  intro u ux Wc τ βhat
  have hu_c : Continuous (Function.uncurry u) :=
    continuous_wWave.comp (continuous_fst.add continuous_snd)
  have hux_c : Continuous (Function.uncurry ux) :=
    continuous_wWaveDeriv.comp (continuous_fst.add continuous_snd)
  have hWc_c : Continuous Wc := by
    have hH : Continuous (fun t x ↦ Real.exp (c * x) * (wWave (x + t)) ^ 2).uncurry :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_snd)).mul
        ((continuous_wWave.comp (continuous_snd.add continuous_fst)).pow 2)
    simpa [Wc, weightedL2Sq01_apply, u] using
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
        (μ := volume) (a₀ := 0) hH continuous_const
  have hτ_c : Continuous (Function.uncurry τ) := by
    have hden : ∀ p : ℝ × ℝ, 1 + Wc p.2 ≠ 0 := fun p ↦
      (lt_of_lt_of_le zero_lt_one (by linarith [weightedL2Sq01_nonneg c (fun x ↦ u x p.2)])).ne'
    refine ((continuous_const.div (continuous_const.add (hWc_c.comp continuous_snd)) hden).mul
      ((Real.continuous_exp.comp (continuous_const.mul continuous_fst)).mul hu_c)).mul
      (continuous_wWave.comp (by simpa using continuous_snd))
  have hβhat_c : Continuous (Function.uncurry βhat) := by
    have heq : Function.uncurry βhat = fun p : ℝ × ℝ ↦ p.2 * ∫ r in (0 : ℝ)..1, τ p.1 (p.2 * r) :=
      funext fun ⟨x, t⟩ ↦ by
        have hs := (intervalIntegral.smul_integral_comp_mul_left (f := fun s ↦ τ x s)
          (a := 0) (b := 1) t).symm
        simp only [smul_eq_mul, mul_zero, mul_one] at hs; dsimp [βhat]; rw [hs]
    have hH : Continuous (fun p : ℝ × ℝ ↦ fun r : ℝ ↦ τ p.1 (p.2 * r)).uncurry :=
      hτ_c.comp ((continuous_fst.comp continuous_fst).prodMk
        ((continuous_snd.comp continuous_fst).mul continuous_snd))
    rw [heq]; exact continuous_snd.mul
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
        (μ := volume) (a₀ := 0) hH continuous_const)
  have hτ_bdd : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0, |τ x t| ≤ γ * Real.exp c := fun x hx t ht ↦ by
    have hWc_nn := weightedL2Sq01_nonneg c (fun y ↦ u y t)
    have h1 : |γ / (1 + Wc t)| ≤ γ := by
      rw [abs_of_pos (div_pos hγ0 (by linarith))]; exact div_le_self hγ0.le (by linarith)
    have h2 : |Real.exp (c * x) * u x t| ≤ Real.exp c := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (wWave_nonneg _)]
      exact (mul_le_mul (Real.exp_le_exp.mpr (by nlinarith [hx.2, hc.le]))
        (wWave_le_one (by linarith [hx.1])) (wWave_nonneg _) (Real.exp_pos _).le).trans_eq
        (mul_one _)
    have h3 : |u 0 t| ≤ 1 := by
      dsimp [u]; rw [zero_add, abs_of_nonneg (wWave_nonneg _)]; exact wWave_le_one ht
    dsimp [τ]; rw [abs_mul, abs_mul]
    exact (mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) hγ0.le) h3 (abs_nonneg _)
      (mul_nonneg hγ0.le (Real.exp_pos _).le)).trans_eq (by ring)
  have hsplit : ∀ z t, 0 ≤ t → βhat z t = ∫ s in (0 : ℝ)..min t 1, τ z s := fun z t _ ↦ by
    rcases le_total t 1 with ht1 | ht1
    · rw [min_eq_left ht1]
    · rw [min_eq_right ht1]
      have hz : ∫ s in (1 : ℝ)..t, τ z s = 0 := (intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le ht1] at hs; dsimp [τ, u]; rw [zero_add, wWave_eq_zero_of_ge hs.1,
          mul_zero]).trans intervalIntegral.integral_zero
      have hτs : Continuous fun s ↦ τ z s := hτ_c.comp (continuous_const.prodMk continuous_id)
      dsimp [βhat]; rw [← intervalIntegral.integral_add_adjacent_intervals
        (hτs.intervalIntegrable 0 1) (hτs.intervalIntegrable 1 t), hz, add_zero]
  have hβhat_bdd : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0, |βhat x t| ≤ γ * Real.exp c := fun x hx t ht ↦ by
    rw [hsplit x t ht, ← Real.norm_eq_abs]; have hmin : 0 ≤ min t 1 := le_min ht zero_le_one
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := min t 1)
      (C := γ * Real.exp c) fun s hs ↦ by
        rw [uIoc_of_le hmin] at hs; exact (Real.norm_eq_abs _).symm ▸ hτ_bdd x hx s hs.1.le
    rw [sub_zero, abs_of_nonneg hmin] at hb
    exact hb.trans
      (mul_le_of_le_one_right (mul_nonneg hγ0.le (Real.exp_pos _).le) (min_le_right t 1))
  have hτ_lip : ∀ t ≥ 0, ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      |τ x t - τ y t| ≤ (33 * γ) * |x - y| := fun t ht x hx y hy ↦ by
    let g : ℝ → ℝ := fun z ↦ Real.exp (c * z) * wWave (z + t)
    let g' : ℝ → ℝ := fun z ↦ Real.exp (c * z) * (c * wWave (z + t) + wWaveDeriv (z + t))
    have hgd : ∀ z ∈ Icc (0 : ℝ) 1, HasDerivWithinAt g (g' z) (Icc (0 : ℝ) 1) z := fun z _ ↦
      ((((Real.hasDerivAt_exp (c * z)).comp z ((hasDerivAt_id z).const_mul c)).mul
        (hasDerivAt_wWave_add_right z t)).congr_deriv (by dsimp [g']; ring)).hasDerivWithinAt
    have hg_bd : ∀ z ∈ Icc (0 : ℝ) 1, ‖g' z‖ ≤ 33 := fun z hz ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have he : Real.exp (c * z) ≤ 3 :=
        (Real.exp_le_exp.mpr (by nlinarith [hz.2, hc.le])).trans exp_one_lt_three.le
      have hw1 : |c * wWave (z + t)| ≤ 1 := by
        rw [abs_mul, abs_of_pos hc, abs_of_nonneg (wWave_nonneg _)]
        exact (mul_le_mul hc1 (wWave_le_one (by linarith [hz.1])) (wWave_nonneg _)
          zero_le_one).trans_eq (one_mul 1)
      have hs : |c * wWave (z + t) + wWaveDeriv (z + t)| ≤ 11 :=
        (abs_add_le _ _).trans
          (by linarith [wWaveDeriv_abs_le (z := z + t) (by linarith [hz.1, ht])])
      nlinarith [abs_nonneg (c * wWave (z + t) + wWaveDeriv (z + t))]
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hgd hg_bd (convex_Icc 0 1) hy hx
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
    have hWc := weightedL2Sq01_nonneg c (fun z ↦ u z t)
    have hfac : |γ / (1 + Wc t) * u 0 t| ≤ γ := by
      rw [abs_mul, abs_of_pos (div_pos hγ0 (by linarith))]
      have h1 : γ / (1 + Wc t) ≤ γ := div_le_self hγ0.le (by linarith)
      have h2 : |u 0 t| ≤ 1 := by
        dsimp [u]; rw [zero_add, abs_of_nonneg (wWave_nonneg _)]; exact wWave_le_one ht
      exact (mul_le_mul h1 h2 (abs_nonneg _) hγ0.le).trans_eq (mul_one γ)
    rw [show τ x t - τ y t = (γ / (1 + Wc t) * u 0 t) * (g x - g y) by dsimp [τ, g, u]; ring,
      abs_mul]
    exact (mul_le_mul hfac hmvt (abs_nonneg _) hγ0.le).trans_eq (by ring)
  have hβhat_lip : ∀ t ≥ 0, ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      |βhat x t - βhat y t| ≤ (33 * γ) * |x - y| := fun t ht x hx y hy ↦ by
    have hτs : ∀ z, Continuous fun s ↦ τ z s :=
      fun z ↦ hτ_c.comp (continuous_const.prodMk continuous_id)
    rw [hsplit x t ht, hsplit y t ht, ← intervalIntegral.integral_sub
      ((hτs x).intervalIntegrable 0 (min t 1)) ((hτs y).intervalIntegrable 0 (min t 1)),
      ← Real.norm_eq_abs]
    have hmin : 0 ≤ min t 1 := le_min ht zero_le_one
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := min t 1)
      (C := 33 * γ * |x - y|) fun s hs ↦ by
        rw [uIoc_of_le hmin] at hs; exact (Real.norm_eq_abs _).symm ▸ hτ_lip s hs.1.le x hx y hy
    rw [sub_zero, abs_of_nonneg hmin] at hb
    exact hb.trans (mul_le_of_le_one_right (mul_nonneg (by positivity) (abs_nonneg _))
      (min_le_right t 1))
  refine ⟨hu_c, hux_c, hτ_c, hβhat_c,
    fun x _ t _ ↦ (hasDerivAt_wWave_add_right x t).hasDerivWithinAt,
    fun x _ t _ ↦ (hasDerivAt_wWave_add_left x t).hasDerivWithinAt,
    fun x _ t _ ↦ ?_, hτ_bdd, hβhat_bdd, fun x hx t ht ↦ ?_, hτ_lip, hβhat_lip⟩
  · have hτ_s : Continuous fun s ↦ τ x s := hτ_c.comp (continuous_const.prodMk continuous_id)
    exact (intervalIntegral.integral_hasDerivAt_right (hτ_s.intervalIntegrable 0 t)
      (hτ_s.stronglyMeasurableAtFilter volume (𝓝 t)) hτ_s.continuousAt).hasDerivWithinAt
  · rw [projOp_def, ite_eq_right_iff]; rintro ⟨habs, _⟩; linarith [hβhat_bdd x hx t ht]

/-- **Counterexample to Literal `\label{eq:w_l2_bound}` (line 793)**: exhibits an exact
closed-loop solution (`B = 1/100`, `c = 1`, `u(x, t) = wWave (x + t)`, `β = 0`, `khat = 0`,
`βhat(x, t) = ∫_0^t τ(x, s) ds`) satisfying all hypotheses of `lyapunov_vdot_bound` and
`lyapunov_vdot_bound_of_pointwise` yet violating `\label{eq:w_l2_bound}` at `t = 0`
(`|d/dt ‖w(t)‖²|_{t=0} = 1 > RHS(eq. 793)`). -/
theorem not_w_l2_deriv_bound_literal :
    ¬ (∀ {B c ε γ : ℝ} {u ux ut khat khat_t βhat : ℝ → ℝ → ℝ} {β : ℝ → ℝ},
        0 < B → 0 < c → 0 ≤ ε → ε < lyapunovEps0 B c → 0 < γ → γ < lyapunovGamma0 B c →
        ContinuousOn (Function.uncurry u) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)) →
        ContinuousOn (Function.uncurry ux) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)) →
        ContinuousOn (Function.uncurry ut) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)) →
        ContinuousOn (Function.uncurry khat) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)) →
        ContinuousOn β (Icc (0 : ℝ) 1) →
        ContinuousOn (Function.uncurry βhat) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)) →
        (∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0,
          HasDerivWithinAt (fun y ↦ u y t) (ux x t) (Icc (0 : ℝ) 1) x) →
        (∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0,
          HasDerivWithinAt (fun s ↦ u x s) (ut x t) (Ici (0 : ℝ)) t) →
        (∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0,
          HasDerivWithinAt (fun s ↦ khat x s) (khat_t x t) (Ici (0 : ℝ)) t) →
        (∀ t ≥ 0,
          AEStronglyMeasurable (fun x ↦ khat_t x t) (volume.restrict (Icc (0 : ℝ) 1))) →
        (∀ T > 0, ∃ Kt : ℝ,
          ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) T, |khat_t x t| ≤ Kt) →
        (∀ x ∈ Ico (0 : ℝ) 1, ∀ t ≥ 0, ut x t = ux x t + β x * u 0 t) →
        (∀ t ≥ 0, u 1 t = ∫ y in (0 : ℝ)..1, khat (1 - y) t * u y t) →
        (∀ x ∈ Icc (0 : ℝ) 1, |β x| ≤ B) → (∀ x ∈ Icc (0 : ℝ) 1, |βhat x 0| ≤ B) →
        (∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0,
          HasDerivWithinAt (fun s ↦ βhat x s)
            (projOp B (lyapunovTau γ c (fun y ↦ khat y t)
              (fun y ↦ backsteppingOp (fun z ↦ u z t) (fun z ↦ khat z t) y) x)
              (βhat x t)) (Ici (0 : ℝ)) t) →
        (∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0,
          |exactKernelOp (fun y ↦ βhat y t) x - khat x t| ≤ ε) →
        (∀ t ≥ 0, l2Norm01 (fun y ↦ khat_t y t) ≤
          l2Norm01 (kernelDerivOp (fun y ↦ βhat y t)
            (fun x ↦ projOp B (lyapunovTau γ c (fun y ↦ khat y t)
              (fun y ↦ backsteppingOp (fun z ↦ u z t) (fun z ↦ khat z t) y) x)
              (βhat x t))) + ε) →
        let w : ℝ → ℝ → ℝ := fun x t ↦ backsteppingOp (fun y ↦ u y t) (fun y ↦ khat y t) x
        ∀ t ≥ 0,
          |derivWithin (fun s ↦ l2Sq01 (fun x ↦ w x s)) (Ici (0 : ℝ)) t| ≤
            (w 0 t) ^ 2 / 2 + 2 * B * l2Norm01 (fun x ↦ w x t) +
            2 * kbar1 B * B * l2Norm01 (fun x ↦ w x t) * |w 0 t| +
            γ * Real.exp (c / 2) * ((w 0 t) ^ 2 / 2) * omegaBar B +
            γ * Real.exp (c / 2) * (l2Sq01 (fun x ↦ w x t) / 2) * omegaBar B +
            ε * l2Sq01 (fun x ↦ w x t) * (1 + lbar1 B) +
            deltaBar B * ε * |w 0 t| * l2Norm01 (fun x ↦ w x t)) := by
  intro hforall
  set B : ℝ := 1 / 100; set c : ℝ := 1; set ε : ℝ := lyapunovEps0 B c / 2
  have hB : 0 < B := by norm_num [B]
  have hc : 0 < c := by norm_num [c]
  have hε_pos : 0 < ε := half_pos (lyapunovEps0_pos hB hc)
  have hε_lt : ε < lyapunovEps0 B c := half_lt_self (lyapunovEps0_pos hB hc)
  set γ : ℝ := min (lyapunovGamma0 B c / 2) (min (ε / 100) (1 / 1000))
  have hγ_pos : 0 < γ :=
    lt_min (half_pos (lyapunovGamma0_pos hB hc)) (lt_min (by positivity) (by norm_num))
  have hγ_lt : γ < lyapunovGamma0 B c :=
    (min_le_left _ _).trans_lt (half_lt_self (lyapunovGamma0_pos hB hc))
  have hγB : γ * Real.exp c < B := by
    have h2 : γ * Real.exp c ≤ (1 / 1000 : ℝ) * 3 :=
      mul_le_mul ((min_le_right _ _).trans (min_le_right _ _))
        (by dsimp [c]; exact exp_one_lt_three.le) (Real.exp_pos _).le (by norm_num)
    dsimp [B] at h2 ⊢; linarith
  obtain ⟨hu_c, hux_c, _, hβhat_c, hu_dx, hu_dt, hβhat_dt', _, hβhat_bdd, hproj_eq, _, _⟩ :=
    waveZeroBetaSolution hc le_rfl hγ_pos hγB
  let u : ℝ → ℝ → ℝ := fun x t ↦ wWave (x + t)
  let ux : ℝ → ℝ → ℝ := fun x t ↦ wWaveDeriv (x + t)
  let Wc : ℝ → ℝ := fun t ↦ weightedL2Sq01 c (fun x ↦ u x t)
  let τ : ℝ → ℝ → ℝ := fun x t ↦ (γ / (1 + Wc t)) * (Real.exp (c * x) * u x t) * u 0 t
  let βhat : ℝ → ℝ → ℝ := fun x t ↦ ∫ s in (0 : ℝ)..t, τ x s
  have hw_eq : ∀ x t, backsteppingOp (fun y ↦ u y t) (fun _ ↦ (0 : ℝ)) x = u x t := fun _ _ ↦ by
    simp [backsteppingOp_apply, halfLineConv_apply]
  have hτ_eq : ∀ x t, lyapunovTau γ c (fun _ ↦ (0 : ℝ))
      (fun y ↦ backsteppingOp (fun z ↦ u z t) (fun _ ↦ (0 : ℝ)) y) x = τ x t := fun _ _ ↦ by
    simp only [hw_eq, lyapunovTau_apply, adjConv01_apply, zero_mul, intervalIntegral.integral_zero,
      sub_zero, τ, Wc]
  have hβhat_dt : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0, HasDerivWithinAt (fun s ↦ βhat x s)
      (projOp B (lyapunovTau γ c (fun _ ↦ (0 : ℝ))
        (fun y ↦ backsteppingOp (fun z ↦ u z t) (fun _ ↦ (0 : ℝ)) y) x) (βhat x t))
      (Ici (0 : ℝ)) t := fun x hx t ht ↦ by
    rw [hτ_eq, hproj_eq x hx t ht]; exact hβhat_dt' x hx t ht
  have hk_acc : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0,
      |exactKernelOp (fun y ↦ βhat y t) x - (0 : ℝ)| ≤ ε := fun x hx t ht ↦ by
    rw [sub_zero]
    have hM0 : γ * Real.exp c ≤ ε / 30 := by
      have h2 : γ * Real.exp c ≤ (ε / 100) * 3 :=
        mul_le_mul ((min_le_right _ _).trans (min_le_left _ _))
          (by dsimp [c]; exact exp_one_lt_three.le) (Real.exp_pos _).le (by positivity)
      linarith
    have hexp_le : Real.exp (γ * Real.exp c) ≤ 2 := by
      dsimp [B] at hγB
      exact (Real.exp_le_exp.mpr (by linarith)).trans exp_half_lt_two.le
    exact (abs_exactKernelOp_le_exp (by positivity : 0 ≤ γ * Real.exp c)
      (fun y hy ↦ hβhat_bdd y hy t ht) hx).trans
      ((mul_le_mul_of_nonneg_left hexp_le (by positivity)).trans (by linarith))
  have hline := hforall (B := B) (c := c) (ε := ε) (γ := γ) (u := u) (ux := ux) (ut := ux)
    (khat := fun _ _ ↦ 0) (khat_t := fun _ _ ↦ 0) (βhat := βhat) (β := fun _ ↦ 0)
    hB hc hε_pos.le hε_lt hγ_pos hγ_lt hu_c.continuousOn hux_c.continuousOn hux_c.continuousOn
    continuousOn_const continuousOn_const hβhat_c.continuousOn hu_dx hu_dt
    (fun _ _ t _ ↦ hasDerivWithinAt_const t (Ici 0) 0) (fun _ _ ↦ aestronglyMeasurable_const)
    (fun _ _ ↦ ⟨0, fun _ _ _ _ ↦ by simp⟩) (fun _ _ _ _ ↦ by ring) (fun t ht ↦ by
      simp only [zero_mul, intervalIntegral.integral_zero]; exact wWave_eq_zero_of_ge (by linarith))
    (fun _ _ ↦ by rw [abs_zero]; exact hB.le) (fun x _ ↦ by dsimp [βhat]; simp [hB.le])
    hβhat_dt hk_acc
    (fun t _ ↦ by
      simp only [l2Norm01_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        intervalIntegral.integral_zero, Real.sqrt_zero, backsteppingOp_apply, halfLineConv_apply,
        zero_mul, MeasureTheory.integral_zero, sub_zero, lyapunovTau_apply, weightedL2Sq01_apply,
        adjConv01_apply]
      exact add_nonneg (Real.sqrt_nonneg _) hε_pos.le) 0 le_rfl
  simp only [hw_eq] at hline
  have hW_deriv : HasDerivWithinAt (fun s ↦ l2Sq01 (fun x ↦ u x s)) (-1 : ℝ) (Ici (0 : ℝ)) 0 := by
    have hd := hasDerivWithinAt_weightedL2Sq01 0 hu_c.continuousOn hu_dt
      (fun _ _ ↦ (continuous_wWaveDeriv.comp (continuous_id.add
        continuous_const)).continuousOn.aestronglyMeasurable measurableSet_Icc)
      (fun T _ ↦ ⟨10, fun x hx t ht ↦ wWaveDeriv_abs_le (by linarith [hx.1, ht.1])⟩) le_rfl
    have hfun : (fun s ↦ weightedL2Sq01 0 (fun x ↦ u x s)) = fun s ↦ l2Sq01 (fun x ↦ u x s) :=
      funext fun s ↦ by simp [l2Sq01_apply, weightedL2Sq01_apply]
    have hibp := integral_exp_mul_wx_eq 0
      (continuous_wWave.comp (continuous_id.add continuous_const)).continuousOn
      (continuous_wWaveDeriv.comp (continuous_id.add continuous_const)).continuousOn
      (fun x hx ↦ hu_dx x hx 0 le_rfl)
      (by dsimp [u]; rw [add_zero]; exact wWave_eq_zero_of_ge le_rfl)
    have hu00 : wWave 0 = 1 := by simp [wWave]
    simp only [zero_mul, Real.exp_zero, one_mul, zero_div, sub_zero,
      Function.comp_def, Pi.add_apply, id_eq, zero_add] at hibp
    rw [hu00, one_pow, mul_one] at hibp; rw [hfun] at hd
    have hval : 2 * ∫ x in (0 : ℝ)..1, Real.exp (0 * x) * u x 0 * ux x 0 = -1 := by
      simp only [zero_mul, Real.exp_zero, one_mul]; dsimp [u, ux]
      simp only [add_zero] at hibp ⊢; linarith
    rwa [hval] at hd
  rw [hW_deriv.derivWithin (uniqueDiffOn_Ici 0 0 le_rfl), abs_neg, abs_one] at hline
  have hu0_val : u 0 0 = 1 := by simp [u, wWave]
  have hW0_eq : l2Sq01 (fun x ↦ u x 0) = 1 / 21 := by
    simp only [l2Sq01_apply, u, add_zero]; exact integral_wWave_sq
  have hW0_lt : l2Norm01 (fun x ↦ u x 0) ≤ 1 / 4 := by
    rw [l2Norm01_def, hW0_eq, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hW0_nn := l2Norm01_nonneg (fun x ↦ u x 0)
  have hkbar_le : kbar1 B ≤ 2 := by
    rw [kbar1_def]
    have h1 := mul_le_mul_of_nonneg_left
      ((Real.exp_le_exp.mpr (by norm_num [B] : B ≤ 1 / 2)).trans exp_half_lt_two.le) hB.le
    dsimp [B] at h1 ⊢; linarith
  have hγ_om : γ * Real.exp (c / 2) * omegaBar B ≤ 1 / 8 := by
    have hom_pos := omegaBar_pos hB.le
    have hle : γ * omegaBar B ≤ (lyapunovGamma0 B c / 2) * omegaBar B :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) hom_pos.le
    have hrhs : (lyapunovGamma0 B c / 2) * omegaBar B = Real.exp (-1) / 8 := by
      rw [lyapunovGamma0_def, min_self]; dsimp [c]; field_simp [hom_pos.ne']; norm_num
    have hprod : Real.exp (c / 2) * Real.exp (-1) = Real.exp (-1 / 2) := by
      rw [← Real.exp_add]; dsimp [c]; ring_nf
    have h3 := mul_le_mul_of_nonneg_right (hle.trans_eq hrhs) (Real.exp_pos (c / 2)).le
    have hexp_neg : Real.exp (-1 / 2 : ℝ) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    nlinarith
  have heps_bd := eps_poly_lt_div_eight hB hc hε_pos.le hε_lt
  have hD_pos : 0 < deltaBar B := by rw [deltaBar_def]; positivity
  have heps_1 : ε * (1 + lbar1 B) ≤ 1 / 8 := by
    have h1 : 0 ≤ ε ^ 2 * (deltaBar B) ^ 2 * Real.exp c := by positivity
    have h2 : 1 ≤ Real.exp (c / 2) := Real.one_le_exp (by norm_num [c])
    nlinarith [mul_le_mul_of_nonneg_left h2
      (mul_nonneg hε_pos.le (by have := lbar1_pos hB.le; linarith))]
  have heps_2 : deltaBar B * ε ≤ 1 / 2 := by
    have h1 : 0 ≤ ε * Real.exp (c / 2) * (1 + lbar1 B) := by have := lbar1_pos hB.le; positivity
    have h2 : 1 ≤ Real.exp c := Real.one_le_exp hc.le
    have hsq : (deltaBar B * ε) ^ 2 ≤ 1 / 8 := by
      nlinarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg (deltaBar B * ε))]
    nlinarith
  rw [hu0_val, hW0_eq] at hline; simp only [abs_one, one_pow, mul_one] at hline
  have hA1 : 2 * B * l2Norm01 (fun x ↦ u x 0) ≤ 1 / 200 := by dsimp [B]; nlinarith
  have hA2 : 2 * kbar1 B * B * l2Norm01 (fun x ↦ u x 0) ≤ 1 / 100 := by
    have : 2 * kbar1 B * B ≤ 4 * B := by nlinarith
    dsimp [B] at this ⊢; nlinarith
  have hA3 : γ * Real.exp (c / 2) * (1 / 2 : ℝ) * omegaBar B ≤ 1 / 16 := by nlinarith
  have hA4 : γ * Real.exp (c / 2) * ((1 / 21 : ℝ) / 2) * omegaBar B ≤ 1 / 336 := by nlinarith
  have hA5 : ε * (1 / 21 : ℝ) * (1 + lbar1 B) ≤ 1 / 168 := by nlinarith
  have hA6 : deltaBar B * ε * l2Norm01 (fun x ↦ u x 0) ≤ 1 / 8 := by nlinarith
  linarith

private lemma exactKernelOp_const_B_nonpos {B y : ℝ} (hB : 0 ≤ B) (hy : y ∈ Icc (0 : ℝ) 1) :
    exactKernelOp (fun _ ↦ B) y ≤ 0 := by
  rw [exactKernelOp_const B hy]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hB) (Real.exp_pos _).le

/-- **Non-Vacuity Witness for Theorems 1 and 4 (`lyapunov_stability_nonvacuity_witness`)**:
exhibits concrete non-zero decaying wave solutions (`u(0, 0) = 1 ≠ 0`, `Γ(0) > 0`) jointly
satisfying all hypotheses and conclusions of both `exact_adaptive_stability` (with `B = 1/1000`,
`β = βhat = B`, `w(x, t) = f(x + t)`, active boundary projection `projOp B τ B = 0`) and
`lyapunov_adaptive_stability_of_deeponet` (with a genuine single-hidden-layer `Real.tanh`
`DeepONet` `D` with `D.branch.length = 2`, `D.trunk.length = 2`, `B = M = K = 1/1000`,
`c = 1`, `ε = 1/100`, `γ = 1/10^5`). -/
theorem lyapunov_stability_nonvacuity_witness :
    (∃ (B c γ R ρ : ℝ) (u ux ut βhat : ℝ → ℝ → ℝ) (β : ℝ → ℝ),
      0 < B ∧ 0 < c ∧ 0 < γ ∧ γ < lyapunovGamma0 B c ∧ 0 < R ∧ 0 < ρ ∧
      ContinuousOn (Function.uncurry u) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)) ∧
      ContinuousOn (Function.uncurry ux) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)) ∧
      ContinuousOn (Function.uncurry ut) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)) ∧
      ContinuousOn β (Icc (0 : ℝ) 1) ∧
      ContinuousOn (Function.uncurry βhat) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0,
        HasDerivWithinAt (fun y ↦ u y t) (ux x t) (Icc (0 : ℝ) 1) x) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0,
        HasDerivWithinAt (fun s ↦ u x s) (ut x t) (Ici (0 : ℝ)) t) ∧
      (∀ x ∈ Ico (0 : ℝ) 1, ∀ t ≥ 0, ut x t = ux x t + β x * u 0 t) ∧
      (∀ t ≥ 0, u 1 t = ∫ y in (0 : ℝ)..1, exactKernelOp (fun z ↦ βhat z t) (1 - y) * u y t) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, |β x| ≤ B ∧ |βhat x 0| ≤ B) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0,
        HasDerivWithinAt (fun s ↦ βhat x s)
          (projOp B (lyapunovTau γ c (fun y ↦ exactKernelOp (fun z ↦ βhat z t) y)
            (fun y ↦ backsteppingOp (fun z ↦ u z t)
              (fun z ↦ exactKernelOp (fun q ↦ βhat q t) z) y) x) (βhat x t))
          (Ici (0 : ℝ)) t) ∧
      u 0 0 ≠ 0 ∧ 0 < lyapunovStateNormSq (fun x ↦ u x 0) β (fun x ↦ βhat x 0) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0, |βhat x t| ≤ B) ∧
      (∀ t ≥ 0, lyapunovStateNormSq (fun x ↦ u x t) β (fun x ↦ βhat x t) ≤
        R * (Real.exp (ρ * lyapunovStateNormSq (fun x ↦ u x 0) β (fun x ↦ βhat x 0)) - 1)) ∧
      (∀ δ > 0, ∃ T ≥ 0, ∀ t ≥ T, ∀ x ∈ Icc (0 : ℝ) 1, |u x t| < δ) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, Tendsto (fun t ↦ u x t) atTop (𝓝 0))) ∧
    (∃ (B c ε γ M K R ρ : ℝ) (m p : ℕ) (sensors : Fin m → Icc (0 : ℝ) 1)
      (D : DeepOperator.DeepONet m 1 1 p) (u ux ut βhat : ℝ → ℝ → ℝ) (β : ℝ → ℝ),
      0 < B ∧ 0 < c ∧ 0 < ε ∧ ε < lyapunovEps0 B c ∧ 0 < γ ∧ γ < lyapunovGamma0 B c ∧
      B ≤ M ∧ 0 < K ∧ 0 < R ∧ 0 < ρ ∧ D.branch.length = 2 ∧ D.trunk.length = 2 ∧
      (∀ ⦃α : C(Icc (0 : ℝ) 1, ℝ)⦄, α ∈ lipBoundedSet01 M K →
        ∀ ⦃α₁ : C(Icc (0 : ℝ) 1, ℝ)⦄, α₁ ∈ lipBoundedSet01 M K →
          ∀ x ∈ Icc (0 : ℝ) 1,
            |exactKernelOp (extend01 α) x - D.evalScalar Real.tanh
              (DeepOperator.scalarSensorEncode (fun j ↦ toEuclid1 (sensors j).1)
                (fun z ↦ extend01 α (z 0))) (toEuclid1 x)| +
            |kernelDerivOp (extend01 α) (extend01 α₁) x -
              fderiv ℝ (fun v : EuclideanSpace ℝ (Fin m) ↦
                D.evalScalar Real.tanh v.ofLp (toEuclid1 x))
                (WithLp.toLp 2 (DeepOperator.scalarSensorEncode
                  (fun j ↦ toEuclid1 (sensors j).1) (fun z ↦ extend01 α (z 0))))
                (WithLp.toLp 2 (DeepOperator.scalarSensorEncode
                  (fun j ↦ toEuclid1 (sensors j).1) (fun z ↦ extend01 α₁ (z 0))))| < ε) ∧
      ContinuousOn (Function.uncurry u) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)) ∧
      ContinuousOn (Function.uncurry ux) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)) ∧
      ContinuousOn (Function.uncurry ut) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)) ∧
      ContinuousOn β (Icc (0 : ℝ) 1) ∧
      ContinuousOn (Function.uncurry βhat) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0,
        HasDerivWithinAt (fun y ↦ u y t) (ux x t) (Icc (0 : ℝ) 1) x) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0,
        HasDerivWithinAt (fun s ↦ u x s) (ut x t) (Ici (0 : ℝ)) t) ∧
      (∀ x ∈ Ico (0 : ℝ) 1, ∀ t ≥ 0, ut x t = ux x t + β x * u 0 t) ∧
      (∀ t ≥ 0, u 1 t = ∫ y in (0 : ℝ)..1,
        D.evalScalar Real.tanh (fun j ↦ βhat (sensors j).1 t) (toEuclid1 (1 - y)) * u y t) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, |β x| ≤ B ∧ |βhat x 0| ≤ B) ∧
      (∀ t ≥ 0, ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
        |βhat x t - βhat y t| ≤ K * |x - y|) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0,
        HasDerivWithinAt (fun s ↦ βhat x s)
          (projOp B (lyapunovTau γ c
            (fun y ↦ D.evalScalar Real.tanh (fun j ↦ βhat (sensors j).1 t) (toEuclid1 y))
            (fun y ↦ backsteppingOp (fun z ↦ u z t)
              (fun z ↦ D.evalScalar Real.tanh (fun j ↦ βhat (sensors j).1 t)
                (toEuclid1 z)) y) x) (βhat x t))
          (Ici (0 : ℝ)) t) ∧
      (∀ t ≥ 0, ∃ α₁ : C(Icc (0 : ℝ) 1, ℝ), α₁ ∈ lipBoundedSet01 M K ∧
        EqOn (fun x ↦ projOp B (lyapunovTau γ c
            (fun y ↦ D.evalScalar Real.tanh (fun j ↦ βhat (sensors j).1 t) (toEuclid1 y))
            (fun y ↦ backsteppingOp (fun z ↦ u z t)
              (fun z ↦ D.evalScalar Real.tanh (fun j ↦ βhat (sensors j).1 t)
                (toEuclid1 z)) y) x) (βhat x t))
          (extend01 α₁) (Icc (0 : ℝ) 1)) ∧
      u 0 0 ≠ 0 ∧ 0 < lyapunovStateNormSq (fun x ↦ u x 0) β (fun x ↦ βhat x 0) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0, |βhat x t| ≤ B) ∧
      (∀ t ≥ 0, lyapunovStateNormSq (fun x ↦ u x t) β (fun x ↦ βhat x t) ≤
        R * (Real.exp (ρ * lyapunovStateNormSq (fun x ↦ u x 0) β (fun x ↦ βhat x 0)) - 1)) ∧
      (∀ δ > 0, ∃ T ≥ 0, ∀ t ≥ T, ∀ x ∈ Icc (0 : ℝ) 1, |u x t| < δ) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, Tendsto (fun t ↦ u x t) atTop (𝓝 0))) := by
  have hexp_1m : Real.exp (1 / 1000 : ℝ) ≤ 1000 / 999 := by
    have h := exp_small_le (x := (1 / 1000 : ℝ)) (by norm_num); norm_num at h ⊢; exact h
  have hexp_2m : Real.exp (2 / 1000 : ℝ) ≤ 1000 / 998 := by
    have h := exp_small_le (x := (2 / 1000 : ℝ)) (by norm_num); norm_num at h ⊢; exact h
  have hkbar_bd : kbar1 (1 / 1000 : ℝ) ≤ 1002 / 1000 := by
    rw [kbar1_def]; nlinarith [show Real.exp (1 / 1000 : ℝ) ≤ 2 by linarith]
  have hexp_kbar : Real.exp (kbar1 (1 / 1000 : ℝ)) ≤ 3 := by
    have hadd : Real.exp (1 + 2 / 1000 : ℝ) = Real.exp 1 * Real.exp (2 / 1000 : ℝ) :=
      Real.exp_add _ _
    have hprod := mul_le_mul Real.exp_one_lt_d9.le hexp_2m (Real.exp_pos _).le (by norm_num)
    nlinarith [Real.exp_le_exp.mpr (by linarith : kbar1 (1 / 1000 : ℝ) ≤ 1 + 2 / 1000)]
  have hlbar_bd : lbar1 (1 / 1000 : ℝ) ≤ 4 := by
    rw [lbar1_def]
    exact (mul_le_mul hkbar_bd hexp_kbar (Real.exp_pos _).le (by norm_num)).trans (by norm_num)
  have hγ_bd : (1 / 10 ^ 5 : ℝ) < lyapunovGamma0 (1 / 1000) 1 := by
    rw [lyapunovGamma0_def, min_self]
    have hom_le : omegaBar (1 / 1000 : ℝ) ≤ 30 := by
      rw [omegaBar_def, kernelDerivFactor_def]
      have hk_nn := (kbar1_pos (by norm_num : (0 : ℝ) ≤ 1 / 1000)).le
      have hl_nn := (lbar1_pos (by norm_num : (0 : ℝ) ≤ 1 / 1000)).le
      nlinarith [mul_le_mul (by nlinarith [Real.exp_pos (1 / 1000 : ℝ)] :
        1 + (1 / 1000 : ℝ) * Real.exp (1 / 1000) * (2 + (1 / 1000) * Real.exp (1 / 1000)) ≤ 2)
        (by linarith : 1 + kbar1 (1 / 1000) ≤ 3) (by positivity) (by norm_num)]
    have hexp_m1 : (1 / 3 : ℝ) < 1 * Real.exp (-1 : ℝ) := by
      rw [one_mul, Real.exp_neg, ← one_div]
      exact one_div_lt_one_div_of_lt (Real.exp_pos 1) exp_one_lt_three
    have hden : 4 * omegaBar (1 / 1000 : ℝ) ≤ 120 := by linarith
    have hom_pos := omegaBar_pos (by norm_num : (0 : ℝ) ≤ 1 / 1000)
    calc (1 / 10 ^ 5 : ℝ) < (1 / 3 : ℝ) / 120 := by norm_num
      _ < (1 * Real.exp (-1 : ℝ)) / (4 * omegaBar (1 / 1000 : ℝ)) := by gcongr
  set B : ℝ := 1 / 1000; set c : ℝ := 1; set γ : ℝ := 1 / 10 ^ 5
  have hB : 0 < B := by norm_num [B]
  have hc : 0 < c := by norm_num [c]
  have hγ0 : 0 < γ := by norm_num [γ]
  refine ⟨?_, ?_⟩
  · obtain ⟨_, _, _, hex⟩ := exact_adaptive_stability
    obtain ⟨R, ρ, hR, hρ, hstab⟩ := hex hB hc hγ0 hγ_bd
    let u : ℝ → ℝ → ℝ := fun x t ↦ wWave (x + t) - B * ∫ y in (0 : ℝ)..x, wWave (y + t)
    let ux : ℝ → ℝ → ℝ := fun x t ↦ wWaveDeriv (x + t) - B * wWave (x + t)
    let ut : ℝ → ℝ → ℝ := fun x t ↦ wWaveDeriv (x + t) - B * (wWave (x + t) - wWave t)
    let β : ℝ → ℝ := fun _ ↦ B; let βhat : ℝ → ℝ → ℝ := fun _ _ ↦ B
    have hu_c : ContinuousOn (Function.uncurry u) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)) := by
      have heq : Function.uncurry u = fun p : ℝ × ℝ ↦
          wWave (p.1 + p.2) - B * (p.1 * ∫ r in (0 : ℝ)..1, wWave (p.1 * r + p.2)) :=
        funext fun ⟨x, t⟩ ↦ by
          have hs := (intervalIntegral.smul_integral_comp_mul_left (f := fun z ↦ wWave (z + t))
            (a := 0) (b := 1) x).symm
          simp only [smul_eq_mul, mul_zero, mul_one] at hs; dsimp [u]; rw [hs]
      have hH : Continuous (fun p : ℝ × ℝ ↦ fun r : ℝ ↦ wWave (p.1 * r + p.2)).uncurry :=
        continuous_wWave.comp (((continuous_fst.comp continuous_fst).mul continuous_snd).add
          (continuous_snd.comp continuous_fst))
      rw [heq]; exact ((continuous_wWave.comp (continuous_fst.add continuous_snd)).sub
        (continuous_const.mul (continuous_fst.mul
          (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (μ := volume)
            (a₀ := 0) hH continuous_const)))).continuousOn
    have hux_c : ContinuousOn (Function.uncurry ux) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)) :=
      ((continuous_wWaveDeriv.comp (continuous_fst.add continuous_snd)).sub (continuous_const.mul
        (continuous_wWave.comp (continuous_fst.add continuous_snd)))).continuousOn
    have hut_c : ContinuousOn (Function.uncurry ut) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)) :=
      ((continuous_wWaveDeriv.comp (continuous_fst.add continuous_snd)).sub (continuous_const.mul
        ((continuous_wWave.comp (continuous_fst.add continuous_snd)).sub
          (continuous_wWave.comp continuous_snd)))).continuousOn
    have hu_dx : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0,
        HasDerivWithinAt (fun y ↦ u y t) (ux x t) (Icc (0 : ℝ) 1) x := fun x _ t _ ↦ by
      have hwc : Continuous fun z ↦ wWave (z + t) :=
        continuous_wWave.comp (continuous_id.add continuous_const)
      exact ((hasDerivAt_wWave_add_right x t).sub ((intervalIntegral.integral_hasDerivAt_right
        (hwc.intervalIntegrable 0 x) (hwc.stronglyMeasurableAtFilter volume (𝓝 x))
        hwc.continuousAt).const_mul B)).hasDerivWithinAt
    have hu_dt : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0,
        HasDerivWithinAt (fun s ↦ u x s) (ut x t) (Ici (0 : ℝ)) t := fun x _ t _ ↦ by
      have hrew : (fun s ↦ ∫ y in (0 : ℝ)..x, wWave (y + s)) =
          fun s ↦ (∫ r in (0 : ℝ)..(x + s), wWave r) - ∫ r in (0 : ℝ)..s, wWave r :=
        funext fun s ↦ by
          have hsh := intervalIntegral.integral_comp_add_right wWave s (a := 0) (b := x)
          simp only [zero_add] at hsh
          have hadj := intervalIntegral.integral_add_adjacent_intervals
            (continuous_wWave.intervalIntegrable (μ := volume) 0 s)
            (continuous_wWave.intervalIntegrable (μ := volume) s (x + s))
          linarith
      have hd_int : HasDerivAt (fun s ↦ ∫ y in (0 : ℝ)..x, wWave (y + s))
          (wWave (x + t) - wWave t) t := by
        rw [hrew]
        have htop : HasDerivAt (fun s ↦ ∫ r in (0 : ℝ)..(x + s), wWave r) (wWave (x + t)) t := by
          simpa [Function.comp_def, mul_one] using (intervalIntegral.integral_hasDerivAt_right
            (continuous_wWave.intervalIntegrable 0 (x + t))
            (continuous_wWave.stronglyMeasurableAtFilter volume (𝓝 (x + t)))
            continuous_wWave.continuousAt).comp t ((hasDerivAt_id t).const_add x)
        exact htop.sub (intervalIntegral.integral_hasDerivAt_right
          (continuous_wWave.intervalIntegrable 0 t)
          (continuous_wWave.stronglyMeasurableAtFilter volume (𝓝 t)) continuous_wWave.continuousAt)
      exact ((hasDerivAt_wWave_add_left x t).sub (hd_int.const_mul B)).hasDerivWithinAt
    have hpde : ∀ x ∈ Ico (0 : ℝ) 1, ∀ t ≥ 0, ut x t = ux x t + β x * u 0 t := fun _ _ t _ ↦ by
      have hu0 : u 0 t = wWave t := by simp [u]
      rw [hu0]; dsimp [ut, ux, β]; ring
    have hu_back : ∀ t ≥ 0, ∀ x ∈ Icc (0 : ℝ) 1,
        backsteppingOp (fun y ↦ u y t) (exactKernelOp β) x = wWave (x + t) := fun t ht ↦ by
      have hw_c : ContinuousOn (fun y ↦ wWave (y + t)) (Icc (0 : ℝ) 1) :=
        (continuous_wWave.comp (continuous_id.add continuous_const)).continuousOn
      have hback : EqOn (fun y ↦ u y t)
          (backsteppingOp (fun y ↦ wWave (y + t)) β) (Icc (0 : ℝ) 1) := fun x hx ↦ by
        rw [backsteppingOp_apply, halfLineConv_eq_intervalIntegral _ _ hx.1]
        have hs := intervalIntegral.integral_comp_sub_left (fun z ↦ B * wWave (z + t)) x
          (a := 0) (b := x)
        simp only [sub_self, sub_zero] at hs
        have hmul : ∫ y in (0 : ℝ)..x, β y * wWave (x - y + t) =
            B * ∫ y in (0 : ℝ)..x, wWave (y + t) := by
          dsimp [β]; rw [hs, intervalIntegral.integral_const_mul]
        dsimp [u]; rw [hmul]
      exact fun x hx ↦ (backsteppingOp_eq_iff (intervalIntegral.continuousOn_slice_left hu_c ht)
        hw_c (continuousOn_exactKernelOp continuousOn_const)).mpr (fun y hy ↦ by
          rw [hback hy]; exact backsteppingOp_congr_Icc (fun _ _ ↦ rfl)
            (exactKernelOp_involution_eqOn continuousOn_const).symm hy) hx
    have hbc : ∀ t ≥ 0, u 1 t = ∫ y in (0 : ℝ)..1,
        exactKernelOp (fun z ↦ βhat z t) (1 - y) * u y t := fun t ht ↦ by
      have h1 := hu_back t ht 1 ⟨zero_le_one, le_rfl⟩
      rw [backsteppingOp_apply, halfLineConv_comm, halfLineConv_eq_intervalIntegral _ _ zero_le_one,
        wWave_eq_zero_of_ge (by linarith)] at h1
      rw [show ∫ y in (0 : ℝ)..1, u y t * exactKernelOp β (1 - y) =
          ∫ y in (0 : ℝ)..1, exactKernelOp (fun z ↦ βhat z t) (1 - y) * u y t from
        intervalIntegral.integral_congr fun y _ ↦ mul_comm _ _] at h1
      linarith
    have hβhat_dt : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0, HasDerivWithinAt (fun s ↦ βhat x s)
        (projOp B (lyapunovTau γ c (fun y ↦ exactKernelOp (fun z ↦ βhat z t) y)
          (fun y ↦ backsteppingOp (fun z ↦ u z t)
            (fun z ↦ exactKernelOp (fun q ↦ βhat q t) z) y) x) (βhat x t))
        (Ici (0 : ℝ)) t := fun x hx t ht ↦ by
      let τ_x : ℝ := lyapunovTau γ c (fun y ↦ exactKernelOp (fun z ↦ βhat z t) y)
        (fun y ↦ backsteppingOp (fun z ↦ u z t)
          (fun z ↦ exactKernelOp (fun q ↦ βhat q t) z) y) x
      have hτ_nn : 0 ≤ τ_x := by
        dsimp [τ_x]; rw [lyapunovTau_apply]; have hw_eq := hu_back t ht
        have hadj_np : adjConv01 (exactKernelOp β)
            (fun y ↦ Real.exp (c * y) * backsteppingOp (fun z ↦ u z t)
              (exactKernelOp β) y) x ≤ 0 := by
          rw [adjConv01_apply, ← neg_nonneg, ← intervalIntegral.integral_neg]
          refine intervalIntegral.integral_nonneg hx.2 fun y hy ↦ ?_
          rw [hw_eq y ⟨hx.1.trans hy.1, hy.2⟩, neg_nonneg]
          exact mul_nonpos_of_nonpos_of_nonneg (exactKernelOp_const_B_nonpos hB.le
            ⟨sub_nonneg.mpr hy.1, (sub_le_self y hx.1).trans hy.2⟩)
            (mul_nonneg (Real.exp_pos _).le (wWave_nonneg _))
        have hWc := weightedL2Sq01_nonneg c
          (fun y ↦ backsteppingOp (fun z ↦ u z t) (exactKernelOp β) y)
        have hw0_nn : 0 ≤ backsteppingOp (fun z ↦ u z t) (exactKernelOp β) 0 := by
          rw [hw_eq 0 ⟨le_rfl, zero_le_one⟩]; exact wWave_nonneg _
        have hwx_nn : 0 ≤ backsteppingOp (fun z ↦ u z t) (exactKernelOp β) x := by
          rw [hw_eq x hx]; exact wWave_nonneg _
        exact mul_nonneg (mul_nonneg (div_nonneg hγ0.le (by linarith))
          (by linarith [mul_nonneg (Real.exp_pos (c * x)).le hwx_nn])) hw0_nn
      have hproj0 : projOp B τ_x (βhat x t) = 0 := by
        dsimp [βhat]; rw [projOp_def]
        rcases eq_or_lt_of_le hτ_nn with h0 | hpos
        · split_ifs <;> linarith
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨by rw [abs_of_pos hB], mul_pos hpos hB⟩ h]
      rw [hproj0]; exact hasDerivWithinAt_const t (Ici 0) B
    have hβ_bd : ∀ x ∈ Icc (0 : ℝ) 1, |β x| ≤ B := fun _ _ ↦ by dsimp [β]; rw [abs_of_pos hB]
    have hβ0_bd : ∀ x ∈ Icc (0 : ℝ) 1, |βhat x 0| ≤ B := fun _ _ ↦ by
      dsimp [βhat]; rw [abs_of_pos hB]
    obtain ⟨h1, h2, h3, h4⟩ := hstab hu_c hux_c hut_c continuousOn_const continuousOn_const
      hu_dx hu_dt hpde hbc hβ_bd hβ0_bd hβhat_dt
    have hΓ0_pos : 0 < lyapunovStateNormSq (fun x ↦ u x 0) β (fun x ↦ βhat x 0) := by
      rw [lyapunovStateNormSq_apply]
      have hsq : 0 < l2Sq01 (fun x ↦ u x 0) := by
        rw [l2Sq01_apply]; exact intervalIntegral.integral_pos zero_lt_one
          ((intervalIntegral.continuousOn_slice_left hu_c le_rfl).pow 2)
          (fun _ _ ↦ sq_nonneg _) ⟨0, ⟨le_rfl, zero_le_one⟩, by dsimp [u]; simp [wWave]⟩
      linarith [l2Sq01_nonneg (fun x ↦ β x - βhat x 0)]
    exact ⟨B, c, γ, R, ρ, u, ux, ut, βhat, β, hB, hc, hγ0, hγ_bd, hR, hρ, hu_c, hux_c, hut_c,
      continuousOn_const, continuousOn_const, hu_dx, hu_dt, hpde, hbc, fun x hx ↦
        ⟨hβ_bd x hx, hβ0_bd x hx⟩, hβhat_dt, by dsimp [u]; simp [wWave], hΓ0_pos, h1, h2, h3, h4⟩
  · set ε : ℝ := 1 / 100; set M : ℝ := 1 / 1000; set K : ℝ := 1 / 1000
    have hε0 : 0 < ε := by norm_num [ε]
    have hK : 0 < K := by norm_num [K]
    have hε_lt : ε < lyapunovEps0 B c := by
      rw [lyapunovEps0_def]; refine lt_min (by norm_num [ε]) ?_
      have hexp_h : 1 / 2 < Real.exp (-1 / 2 : ℝ) := by
        rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.exp_neg, ← one_div]
        exact one_div_lt_one_div_of_lt (Real.exp_pos _) exp_half_lt_two
      have hL_nn : 0 ≤ 1 + lbar1 B := by have := lbar1_pos hB.le; positivity
      have hD_le : deltaBar B ≤ 2 := by rw [deltaBar_def]; norm_num [B]
      have hD_nn : 0 ≤ deltaBar B := by rw [deltaBar_def]; positivity
      have hR_le : Real.sqrt ((1 + lbar1 B) ^ 2 + (1 / 2 : ℝ) * c * (deltaBar B) ^ 2) ≤ 6 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 6)]
        exact Real.sqrt_le_sqrt (by dsimp [c]; nlinarith)
      have hL_pos := lbar1_pos hB.le
      have hden : 4 * ((1 + lbar1 B) +
          Real.sqrt ((1 + lbar1 B) ^ 2 + (1 / 2 : ℝ) * c * (deltaBar B) ^ 2)) ≤ 44 := by linarith
      have hden_pos : 0 < 4 * ((1 + lbar1 B) +
          Real.sqrt ((1 + lbar1 B) ^ 2 + (1 / 2 : ℝ) * c * (deltaBar B) ^ 2)) := by positivity
      have hnum : (1 / 2 : ℝ) < c * Real.exp (-c / 2) := by dsimp [c]; linarith
      calc ε = 1 / 100 := rfl
        _ < (1 / 2 : ℝ) / 44 := by norm_num
        _ < c * Real.exp (-c / 2) / (4 * ((1 + lbar1 B) +
              Real.sqrt ((1 + lbar1 B) ^ 2 + (1 / 2 : ℝ) * c * (deltaBar B) ^ 2))) := by gcongr
    obtain ⟨R, ρ, hR, hρ, hstab⟩ := lyapunov_adaptive_stability_of_deeponet hB hc hγ0 hγ_bd
    let sensors : Fin 1 → Icc (0 : ℝ) 1 := fun _ ↦ ⟨0, le_rfl, zero_le_one⟩
    let D : DeepOperator.DeepONet 1 1 1 1 := DeepOperator.DeepONet.ofSingleHiddenLayer
      (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 0
    have hD_eval0 : ∀ v x, D.evalScalar Real.tanh v (toEuclid1 x) = 0 := fun v x ↦ by
      simp [D, DeepOperator.DeepONet.evalScalar_eq_eval_zero, DeepOperator.DeepONet.eval_apply,
        DeepOperator.DeepONet.ofSingleHiddenLayer_branchEval_apply]
    have hD_fderiv0 : ∀ v₀ v₁ x, fderiv ℝ (fun v : EuclideanSpace ℝ (Fin 1) ↦
        D.evalScalar Real.tanh v.ofLp (toEuclid1 x)) v₀ v₁ = 0 := fun v₀ v₁ x ↦ by
      rw [show (fun v : EuclideanSpace ℝ (Fin 1) ↦ D.evalScalar Real.tanh v.ofLp (toEuclid1 x)) =
          fun _ ↦ 0 from funext fun v ↦ hD_eval0 v.ofLp x]; simp [fderiv_const_apply]
    have hD_approx : ∀ ⦃α : C(Icc (0 : ℝ) 1, ℝ)⦄, α ∈ lipBoundedSet01 M K →
        ∀ ⦃α₁ : C(Icc (0 : ℝ) 1, ℝ)⦄, α₁ ∈ lipBoundedSet01 M K → ∀ x ∈ Icc (0 : ℝ) 1,
          |exactKernelOp (extend01 α) x - D.evalScalar Real.tanh
            (DeepOperator.scalarSensorEncode (fun j ↦ toEuclid1 (sensors j).1)
              (fun z ↦ extend01 α (z 0))) (toEuclid1 x)| +
          |kernelDerivOp (extend01 α) (extend01 α₁) x -
            fderiv ℝ (fun v : EuclideanSpace ℝ (Fin 1) ↦
              D.evalScalar Real.tanh v.ofLp (toEuclid1 x))
              (WithLp.toLp 2 (DeepOperator.scalarSensorEncode
                (fun j ↦ toEuclid1 (sensors j).1) (fun z ↦ extend01 α (z 0))))
              (WithLp.toLp 2 (DeepOperator.scalarSensorEncode
                (fun j ↦ toEuclid1 (sensors j).1) (fun z ↦ extend01 α₁ (z 0))))| < ε :=
      fun α hα α₁ hα₁ x hx ↦ by
        rw [hD_eval0, hD_fderiv0, sub_zero, sub_zero]
        have hα_b : ∀ y ∈ Icc (0 : ℝ) 1, |extend01 α y| ≤ M := fun y hy ↦ by
          rw [extend01_of_mem α hy]; exact (mem_lipBoundedSet01_iff.mp hα).1 ⟨y, hy⟩
        have hα₁_b : ∀ y ∈ Icc (0 : ℝ) 1, |extend01 α₁ y| ≤ M := fun y hy ↦ by
          rw [extend01_of_mem α₁ hy]; exact (mem_lipBoundedSet01_iff.mp hα₁).1 ⟨y, hy⟩
        have hk : |exactKernelOp (extend01 α) x| ≤ 2 * M :=
          (abs_exactKernelOp_le_exp (by norm_num [M]) hα_b hx).trans
            ((mul_le_mul_of_nonneg_left (by dsimp [M]; linarith) (by norm_num [M])).trans_eq
              (mul_comm M 2))
        have hkd_l2 : l2Norm01 (extend01 α₁) ≤ M := l2Norm01_le_of_bdd (by norm_num [M])
          ((continuousOn_extend01 α₁).aestronglyMeasurable measurableSet_Icc) hα₁_b
        have hkd : |kernelDerivOp (extend01 α) (extend01 α₁) x| ≤ 3 * M := by
          have h1 := hα₁_b x hx
          have hM2 : M * Real.exp M ≤ 2 / 1000 := by dsimp [M]; linarith
          have hMx : 0 ≤ M * Real.exp M := mul_nonneg (by norm_num [M]) (Real.exp_pos M).le
          have h2a : 2 + M * Real.exp M ≤ 3 :=
            (add_le_add le_rfl hM2).trans (by norm_num : (2 : ℝ) + 2 / 1000 ≤ 3)
          have h2 : M * Real.exp M * (2 + M * Real.exp M) ≤ 2 :=
            (mul_le_mul hM2 h2a (by positivity) (by norm_num)).trans
              (by norm_num : (2 / 1000 : ℝ) * 3 ≤ 2)
          have h3 := abs_kernelDerivOp_le (by norm_num [M]) (continuousOn_extend01 α)
            (continuousOn_extend01 α₁) hα_b hx
          nlinarith [l2Norm01_nonneg (extend01 α₁)]
        dsimp [M, ε] at hk hkd ⊢; linarith
    have hγB : γ * Real.exp c < B := by
      have := mul_le_mul_of_nonneg_left exp_one_lt_three.le hγ0.le
      dsimp [γ, c, B] at this ⊢; linarith
    obtain ⟨hu_c, hux_c, hτ_c, hβhat_c, hu_dx, hu_dt, hβhat_dt', hτ_bdd, hβhat_bdd, hproj_eq,
      hτ_lip', hβhat_lip'⟩ := waveZeroBetaSolution hc le_rfl hγ0 hγB
    let u : ℝ → ℝ → ℝ := fun x t ↦ wWave (x + t)
    let ux : ℝ → ℝ → ℝ := fun x t ↦ wWaveDeriv (x + t)
    let Wc : ℝ → ℝ := fun t ↦ weightedL2Sq01 c (fun x ↦ u x t)
    let τ : ℝ → ℝ → ℝ := fun x t ↦ (γ / (1 + Wc t)) * (Real.exp (c * x) * u x t) * u 0 t
    let βhat : ℝ → ℝ → ℝ := fun x t ↦ ∫ s in (0 : ℝ)..t, τ x s
    have hτ_lip : ∀ t ≥ 0, ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
        |τ x t - τ y t| ≤ K * |x - y| := fun t ht x hx y hy ↦
      (hτ_lip' t ht x hx y hy).trans (mul_le_mul_of_nonneg_right (by dsimp [γ, K]; norm_num)
        (abs_nonneg _))
    have hβhat_lip : ∀ t ≥ 0, ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
        |βhat x t - βhat y t| ≤ K * |x - y| := fun t ht x hx y hy ↦
      (hβhat_lip' t ht x hx y hy).trans (mul_le_mul_of_nonneg_right (by dsimp [γ, K]; norm_num)
        (abs_nonneg _))
    have hw_eq : ∀ x t, backsteppingOp (fun y ↦ u y t)
        (fun y ↦ D.evalScalar Real.tanh (fun j ↦ βhat (sensors j).1 t) (toEuclid1 y)) x = u x t :=
      fun _ _ ↦ by simp [backsteppingOp_apply, halfLineConv_apply, hD_eval0]
    have hτ_eq : ∀ x t, lyapunovTau γ c
        (fun y ↦ D.evalScalar Real.tanh (fun j ↦ βhat (sensors j).1 t) (toEuclid1 y))
        (fun y ↦ backsteppingOp (fun z ↦ u z t)
          (fun z ↦ D.evalScalar Real.tanh (fun j ↦ βhat (sensors j).1 t) (toEuclid1 z)) y) x =
        τ x t := fun _ _ ↦ by
      simp_rw [hw_eq]; simp only [hD_eval0, lyapunovTau_apply, adjConv01_apply, zero_mul,
        intervalIntegral.integral_zero, sub_zero, τ, Wc]
    have hβhat_dt : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0, HasDerivWithinAt (fun s ↦ βhat x s)
        (projOp B (lyapunovTau γ c
          (fun y ↦ D.evalScalar Real.tanh (fun j ↦ βhat (sensors j).1 t) (toEuclid1 y))
          (fun y ↦ backsteppingOp (fun z ↦ u z t)
            (fun z ↦ D.evalScalar Real.tanh (fun j ↦ βhat (sensors j).1 t) (toEuclid1 z)) y) x)
          (βhat x t)) (Ici (0 : ℝ)) t := fun x hx t ht ↦ by
      rw [hτ_eq, hproj_eq x hx t ht]; exact hβhat_dt' x hx t ht
    have hβhat_t_H : ∀ t ≥ 0, ∃ α₁ : C(Icc (0 : ℝ) 1, ℝ), α₁ ∈ lipBoundedSet01 M K ∧
        EqOn (fun x ↦ projOp B (lyapunovTau γ c
            (fun y ↦ D.evalScalar Real.tanh (fun j ↦ βhat (sensors j).1 t) (toEuclid1 y))
            (fun y ↦ backsteppingOp (fun z ↦ u z t)
              (fun z ↦ D.evalScalar Real.tanh (fun j ↦ βhat (sensors j).1 t) (toEuclid1 z)) y) x)
            (βhat x t)) (extend01 α₁) (Icc (0 : ℝ) 1) := fun t ht ↦ by
      refine ⟨⟨fun z ↦ τ z.1 t, (hτ_c.comp (continuous_id.prodMk continuous_const)).comp
        continuous_subtype_val⟩, mem_lipBoundedSet01_iff.mpr ⟨fun z ↦ (hτ_bdd z.1 z.2 t ht).trans
          (by have := mul_le_mul_of_nonneg_left exp_one_lt_three.le hγ0.le
              dsimp [γ, c, M] at this ⊢; linarith), fun z₁ z₂ ↦ hτ_lip t ht z₁.1 z₁.2 z₂.1 z₂.2⟩,
        fun x hx ↦ by dsimp only; rw [hτ_eq, hproj_eq x hx t ht, extend01_of_mem _ hx]; rfl⟩
    have hpde : ∀ x ∈ Ico (0 : ℝ) 1, ∀ t ≥ 0, ux x t = ux x t + (0 : ℝ) * u 0 t :=
      fun _ _ _ _ ↦ by ring
    have hbc : ∀ t ≥ 0, u 1 t = ∫ y in (0 : ℝ)..1,
        D.evalScalar Real.tanh (fun j ↦ βhat (sensors j).1 t) (toEuclid1 (1 - y)) * u y t :=
      fun _ ht ↦ by
        simp only [hD_eval0, zero_mul, intervalIntegral.integral_zero]
        exact wWave_eq_zero_of_ge (by linarith)
    have hβ_bd : ∀ x ∈ Icc (0 : ℝ) 1, |(0 : ℝ)| ≤ B := fun _ _ ↦ by rw [abs_zero]; exact hB.le
    have hβ0_bd : ∀ x ∈ Icc (0 : ℝ) 1, |βhat x 0| ≤ B := fun _ _ ↦ by dsimp [βhat]; simp [hB.le]
    obtain ⟨h1, h2, h3, h4⟩ := hstab (u := u) (ux := ux) (ut := ux) (βhat := βhat) (β := fun _ ↦ 0)
      hε0 hε_lt le_rfl hD_approx hu_c.continuousOn hux_c.continuousOn hux_c.continuousOn
      continuousOn_const hβhat_c.continuousOn hu_dx hu_dt hpde hbc hβ_bd hβ0_bd
      hβhat_lip hβhat_dt hβhat_t_H
    have hΓ0_pos : 0 < lyapunovStateNormSq (fun x ↦ u x 0) (fun _ ↦ (0 : ℝ))
        (fun x ↦ βhat x 0) := by
      rw [lyapunovStateNormSq_apply]
      have hsq : l2Sq01 (fun x ↦ u x 0) = 1 / 21 := by
        simp only [l2Sq01_apply, u, add_zero]; exact integral_wWave_sq
      linarith [l2Sq01_nonneg (fun x ↦ (0 : ℝ) - βhat x 0)]
    exact ⟨B, c, ε, γ, M, K, R, ρ, 1, 1, sensors, D, u, ux, ux, βhat, fun _ ↦ 0,
      hB, hc, hε0, hε_lt, hγ0, hγ_bd, le_rfl, hK, hR, hρ,
      DeepOperator.DeepONet.ofSingleHiddenLayer_branch_length ..,
      DeepOperator.DeepONet.ofSingleHiddenLayer_trunk_length .., hD_approx,
      hu_c.continuousOn, hux_c.continuousOn, hux_c.continuousOn, continuousOn_const,
      hβhat_c.continuousOn, hu_dx, hu_dt, hpde, hbc, fun x hx ↦ ⟨hβ_bd x hx, hβ0_bd x hx⟩,
      hβhat_lip, hβhat_dt, hβhat_t_H, by dsimp [u]; simp [wWave], hΓ0_pos, h1, h2, h3, h4⟩

end LiteralBoundCounterexampleAndWitness

end Papers.arxiv_2401_07862
