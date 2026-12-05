module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Barvinok, "On the zeros of
   partition functions with multi-spin interactions", arXiv:2406.04179,
   https://arxiv.org/abs/2406.04179, DOI: https://doi.org/10.4171/aihpd/228. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Trigonometric Power, Sine Dilation, Gaussian Cosine, and Scaling-Limit Bounds

Real-analytic inequalities for the discrete and Gaussian partition-function zero-free proofs:
1. Cosine power inequality `cos α ≤ (cos (α / √k)) ^ k` for `0 ≤ α ≤ π / 2` and `1 ≤ k`,
   sine concavity dilation `τ * sin α ≤ sin (τ * α)`, and sine monotonicity inversion on
   `[0, π / 2]`.
2. Gaussian cosine and square-root exponential comparison bounds.
3. The Rademacher-to-Gaussian scaling limit
   `(cos (π / (4 √(r N - 1)))) ^ (n N) → exp (-π^2 n / (32 r))` as `N → ∞`.

## Main declarations

* `Papers.arxiv_2406_04179.rpow_cos_div_sqrt_ge_cos`,
  `Papers.arxiv_2406_04179.pow_cos_div_sqrt_ge_cos`: cosine power bounds.
* `Papers.arxiv_2406_04179.mul_sin_le_sin_mul`, `Papers.arxiv_2406_04179.le_of_sin_le`:
  sine dilation and inversion bounds on `[0, π / 2]`.
* `Papers.arxiv_2406_04179.cos_le_exp_neg_sq_div_two`,
  `Papers.arxiv_2406_04179.cos_half_le_exp_neg_sq_div_eight`,
  `Papers.arxiv_2406_04179.exp_neg_pi_sq_div_thirtytwo_le_sqrt_gaussian`: Gaussian trigonometric
  and exponential comparison bounds.
* `Papers.arxiv_2406_04179.tendsto_pow_cos_pi_div_four_sqrt`: scaling limit as `N → ∞`.

## Source correspondence

In `main.tex` (`arXiv:2406.04179`):
* Lemma (2.2)(1) (lines 189–190, 197): `rpow_cos_div_sqrt_ge_cos`, `pow_cos_div_sqrt_ge_cos`.
* Lemma (2.2)(2) (lines 191–192, 197–201): `mul_sin_le_sin_mul`, `le_of_sin_le`.
* Section (3.1) scaling limit (lines 343–345) and Theorem (1.2) Gaussian constant `(1.2.2)`:
  `cos_le_exp_neg_sq_div_two`, `cos_half_le_exp_neg_sq_div_eight`,
  `exp_neg_pi_sq_div_thirtytwo_le_sqrt_gaussian`, `tendsto_pow_cos_pi_div_four_sqrt`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_04179

open Filter Set
open scoped Topology

/-! ### Trigonometric Power, Dilation, and Sine Inversion Inequalities -/

/-- For `0 ≤ α ≤ π / 2` and real `1 ≤ k`, `Real.cos α ≤ (Real.cos (α / Real.sqrt k)) ^ k`. -/
theorem rpow_cos_div_sqrt_ge_cos {α k : ℝ} (hα₀ : 0 ≤ α) (hα : α ≤ Real.pi / 2)
    (hk : 1 ≤ k) : Real.cos α ≤ (Real.cos (α / Real.sqrt k)) ^ k := by
  rcases eq_or_lt_of_le hk with rfl | hk_gt
  · simp
  have hk_pos : 0 < k := by linarith
  rcases eq_or_lt_of_le hα₀ with rfl | hα_pos
  · simp
  rcases eq_or_lt_of_le hα with rfl | hα_lt
  · rw [Real.cos_pi_div_two]
    have hs_gt : 1 < Real.sqrt k := by
      nlinarith [Real.sq_sqrt hk_pos.le, Real.sqrt_nonneg k]
    have hcos_nn : 0 ≤ Real.cos (Real.pi / 2 / Real.sqrt k) := by
      have hs_pos : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk_pos
      have hdiv_nn : 0 ≤ Real.pi / 2 / Real.sqrt k := by positivity
      exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],
        by rw [div_le_iff₀ hs_pos]; nlinarith [Real.pi_pos]⟩
    exact Real.rpow_nonneg hcos_nn k
  let s : ℝ := Real.sqrt k
  have hs_sq : s ^ 2 = k := Real.sq_sqrt hk_pos.le
  have hs_gt : 1 < s := by nlinarith [Real.sqrt_nonneg k]
  have hs_pos : 0 < s := by linarith
  let q : ℝ → ℝ := fun t ↦ s * Real.cos t * Real.sin (t / s) - Real.sin t * Real.cos (t / s)
  have hq_deriv : ∀ t, HasDerivAt q ((s⁻¹ - s) * Real.sin t * Real.sin (t / s)) t := fun t ↦ by
    have h1 : HasDerivAt (fun x ↦ s * Real.cos x) (-s * Real.sin t) t := by
      simpa [neg_mul] using (Real.hasDerivAt_cos t).const_mul s
    have h2 := (Real.hasDerivAt_sin (t / s)).comp t ((hasDerivAt_id' t).div_const s)
    have h3 := (Real.hasDerivAt_cos (t / s)).comp t ((hasDerivAt_id' t).div_const s)
    refine ((h1.mul h2).sub ((Real.hasDerivAt_sin t).mul h3)).congr_deriv ?_
    simp only [Function.comp_apply]
    field_simp
    ring
  have hq_anti : AntitoneOn q (Set.Icc 0 α) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 α)
    · exact Continuous.continuousOn (by fun_prop)
    · exact Differentiable.differentiableOn (fun t ↦ (hq_deriv t).differentiableAt)
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hq_deriv t).deriv]
      have hsin1 : 0 ≤ Real.sin t :=
        Real.sin_nonneg_of_nonneg_of_le_pi ht.1.le (by linarith [ht.2, hα_lt, Real.pi_pos])
      have hsin2 : 0 ≤ Real.sin (t / s) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (div_nonneg ht.1.le hs_pos.le)
          (by rw [div_le_iff₀ hs_pos]; nlinarith [ht.2, hα_lt, Real.pi_pos, hs_gt])
      have hcoef : s⁻¹ - s ≤ 0 := by
        have : s⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs_gt.le
        linarith
      exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hcoef hsin1) hsin2
  have hq_nonpos : ∀ t ∈ Set.Icc 0 α, q t ≤ 0 := fun t ht ↦ by
    have hq0 : q 0 = 0 := by simp [q]
    rw [← hq0]
    exact hq_anti ⟨le_rfl, hα_pos.le⟩ ht ht.1
  have hcos_pos : ∀ t ∈ Set.Icc 0 α, 0 < Real.cos t := fun t ht ↦
    Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], by linarith [ht.2]⟩
  have hcos_div_pos : ∀ t ∈ Set.Icc 0 α, 0 < Real.cos (t / s) := fun t ht ↦
    Real.cos_pos_of_mem_Ioo ⟨by
      have : 0 ≤ t / s := div_nonneg ht.1 hs_pos.le
      linarith [Real.pi_pos],
      by
        rw [div_lt_iff₀ hs_pos]
        nlinarith [ht.2]⟩
  let h : ℝ → ℝ := fun t ↦ k * Real.log (Real.cos (t / s)) - Real.log (Real.cos t)
  have hh_deriv : ∀ t ∈ Set.Ioo 0 α,
      HasDerivAt h (-q t / (Real.cos t * Real.cos (t / s))) t := fun t ht ↦ by
    have ht_icc : t ∈ Set.Icc 0 α := Ioo_subset_Icc_self ht
    have hcos_ne : Real.cos t ≠ 0 := (hcos_pos t ht_icc).ne'
    have hcos_div_ne : Real.cos (t / s) ≠ 0 := (hcos_div_pos t ht_icc).ne'
    have hlog1 : HasDerivAt (fun x ↦ k * Real.log (Real.cos (x / s)))
        (k * (-Real.sin (t / s) * (1 / s) / Real.cos (t / s))) t := by
      have hc := (Real.hasDerivAt_cos (t / s)).comp t ((hasDerivAt_id' t).div_const s)
      exact (hc.log hcos_div_ne).const_mul k
    have hlog2 : HasDerivAt (fun x ↦ Real.log (Real.cos x)) (-Real.sin t / Real.cos t) t :=
      (Real.hasDerivAt_cos t).log hcos_ne
    convert hlog1.sub hlog2 using 1
    dsimp [q]
    rw [← hs_sq]
    field_simp
    ring
  have hh_mono : MonotoneOn h (Set.Icc 0 α) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 α)
    · refine ContinuousOn.sub ?_ ?_
      · refine ContinuousOn.const_smul ?_ k
        exact ContinuousOn.log (by fun_prop) (fun t ht ↦ (hcos_div_pos t ht).ne')
      · exact ContinuousOn.log (by fun_prop) (fun t ht ↦ (hcos_pos t ht).ne')
    · intro t ht
      rw [interior_Icc] at ht
      exact (hh_deriv t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hh_deriv t ht).deriv]
      have hden : 0 < Real.cos t * Real.cos (t / s) :=
        mul_pos (hcos_pos t (Ioo_subset_Icc_self ht)) (hcos_div_pos t (Ioo_subset_Icc_self ht))
      exact div_nonneg (neg_nonneg.mpr (hq_nonpos t (Ioo_subset_Icc_self ht))) hden.le
  have hh0 : h 0 = 0 := by simp [h]
  have hh_nonneg : 0 ≤ h α := hh0 ▸ hh_mono ⟨le_rfl, hα_pos.le⟩ ⟨hα_pos.le, le_rfl⟩ hα_pos.le
  have hlog_le : Real.log (Real.cos α) ≤ Real.log ((Real.cos (α / s)) ^ k) := by
    rw [Real.log_rpow (hcos_div_pos α ⟨hα_pos.le, le_rfl⟩)]
    dsimp [h] at hh_nonneg
    linarith
  exact (Real.log_le_log_iff (hcos_pos α ⟨hα_pos.le, le_rfl⟩)
    (Real.rpow_pos_of_pos (hcos_div_pos α ⟨hα_pos.le, le_rfl⟩) k)).mp hlog_le

/-- Natural-exponent form of `rpow_cos_div_sqrt_ge_cos`: for `0 ≤ α ≤ π / 2` and `1 ≤ k`,
`Real.cos α ≤ (Real.cos (α / Real.sqrt k)) ^ k`. -/
theorem pow_cos_div_sqrt_ge_cos {α : ℝ} {k : ℕ} (hα₀ : 0 ≤ α) (hα : α ≤ Real.pi / 2)
    (hk : 1 ≤ k) : Real.cos α ≤ (Real.cos (α / Real.sqrt k)) ^ k := by
  have hk_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  simpa [Real.rpow_natCast] using rpow_cos_div_sqrt_ge_cos hα₀ hα hk_real

/-- Concavity dilation inequality: for `0 ≤ α ≤ π / 2` and `0 ≤ τ ≤ 1`,
`τ * Real.sin α ≤ Real.sin (τ * α)`. -/
theorem mul_sin_le_sin_mul {α τ : ℝ} (hα₀ : 0 ≤ α) (hα : α ≤ Real.pi / 2)
    (hτ₀ : 0 ≤ τ) (hτ : τ ≤ 1) : τ * Real.sin α ≤ Real.sin (τ * α) := by
  let g : ℝ → ℝ := fun t ↦ Real.sin (τ * t) - τ * Real.sin t
  have hg_deriv : ∀ t, HasDerivAt g (τ * (Real.cos (τ * t) - Real.cos t)) t := fun t ↦ by
    have h1 : HasDerivAt (fun x ↦ Real.sin (τ * x)) (Real.cos (τ * t) * (τ * 1)) t :=
      (Real.hasDerivAt_sin (τ * t)).comp t ((hasDerivAt_id' t).const_mul τ)
    have h2 : HasDerivAt (fun x ↦ τ * Real.sin x) (τ * Real.cos t) t :=
      (Real.hasDerivAt_sin t).const_mul τ
    convert h1.sub h2 using 1
    ring
  have hg_mono : MonotoneOn g (Set.Icc 0 (Real.pi / 2)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (Real.pi / 2))
    · exact Continuous.continuousOn (by fun_prop)
    · exact Differentiable.differentiableOn (fun t ↦ (hg_deriv t).differentiableAt)
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hg_deriv t).deriv]
      have hτt_le : τ * t ≤ t := mul_le_of_le_one_left ht.1.le hτ
      have hcos_le : Real.cos t ≤ Real.cos (τ * t) :=
        Real.cos_le_cos_of_nonneg_of_le_pi (mul_nonneg hτ₀ ht.1.le)
          (by linarith [ht.2, Real.pi_pos]) hτt_le
      exact mul_nonneg hτ₀ (sub_nonneg.mpr hcos_le)
  have hg0 : g 0 = 0 := by simp [g]
  have hga : 0 ≤ g α := hg0 ▸ hg_mono ⟨le_rfl, Real.pi_div_two_pos.le⟩ ⟨hα₀, hα⟩ hα₀
  dsimp [g] at hga
  linarith

/-- Sine inversion on `[0, π / 2]`: if `0 ≤ α, θ ≤ π / 2` and `Real.sin α ≤ Real.sin θ`, then
`α ≤ θ`. -/
theorem le_of_sin_le {α θ : ℝ} (hα₀ : 0 ≤ α) (hα : α ≤ Real.pi / 2)
    (hθ₀ : 0 ≤ θ) (hθ : θ ≤ Real.pi / 2) (hsin : Real.sin α ≤ Real.sin θ) : α ≤ θ :=
  (Real.strictMonoOn_sin.le_iff_le ⟨by linarith [Real.pi_pos], hα⟩
    ⟨by linarith [Real.pi_pos], hθ⟩).mp hsin

/-! ### Gaussian Trigonometric and Exponential Comparison Bounds -/

/-- For `|u| ≤ 3 * Real.pi / 2`, `Real.cos u ≤ Real.exp (-u ^ 2 / 2)`. -/
theorem cos_le_exp_neg_sq_div_two {u : ℝ} (hu : |u| ≤ 3 * Real.pi / 2) :
    Real.cos u ≤ Real.exp (-u ^ 2 / 2) := by
  wlog hu₀ : 0 ≤ u
  · have := this (by rwa [abs_neg]) (neg_nonneg.mpr (le_of_not_ge hu₀))
    simpa [Real.cos_neg, neg_sq] using this
  rw [abs_of_nonneg hu₀] at hu
  rcases le_or_gt u (Real.pi / 2) with hpi | hpi
  · let g : ℝ → ℝ := fun t ↦ Real.exp (t ^ 2 / 2) * Real.cos t
    have hg_deriv : ∀ t, HasDerivAt g (Real.exp (t ^ 2 / 2) * (t * Real.cos t - Real.sin t)) t :=
      fun t ↦ by
        have h1 : HasDerivAt (fun x ↦ Real.exp (x ^ 2 / 2)) (Real.exp (t ^ 2 / 2) * t) t := by
          have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) t t := by
            convert ((hasDerivAt_pow 2 t).div_const 2) using 1
            ring
          exact hsq.exp
        convert h1.mul (Real.hasDerivAt_cos t) using 1
        ring
    have hg_anti : AntitoneOn g (Set.Icc 0 (Real.pi / 2)) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc 0 (Real.pi / 2))
      · exact Continuous.continuousOn (by fun_prop)
      · exact Differentiable.differentiableOn (fun t ↦ (hg_deriv t).differentiableAt)
      · intro t ht
        rw [interior_Icc] at ht
        rw [(hg_deriv t).deriv]
        have htan := Real.lt_tan ht.1 ht.2
        have hcos_pos : 0 < Real.cos t :=
          Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩
        rw [Real.tan_eq_sin_div_cos, lt_div_iff₀ hcos_pos] at htan
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr htan.le)
    have hg0 : g 0 = 1 := by simp [g]
    have hgu : g u ≤ 1 := hg0 ▸ hg_anti ⟨le_rfl, Real.pi_div_two_pos.le⟩ ⟨hu₀, hpi⟩ hu₀
    dsimp [g] at hgu
    calc
      Real.cos u = Real.exp (-u ^ 2 / 2) * (Real.exp (u ^ 2 / 2) * Real.cos u) := by
        rw [← mul_assoc, ← Real.exp_add]
        simp [show -u ^ 2 / 2 + u ^ 2 / 2 = 0 by ring]
      _ ≤ Real.exp (-u ^ 2 / 2) * 1 := mul_le_mul_of_nonneg_left hgu (Real.exp_pos _).le
      _ = Real.exp (-u ^ 2 / 2) := mul_one _
  · exact (Real.cos_nonpos_of_pi_div_two_le_of_le hpi.le (by linarith)).trans (Real.exp_pos _).le

/-- Half-angle corollary of `cos_le_exp_neg_sq_div_two`: for `0 ≤ θ ≤ 2 * Real.pi / 3`,
`Real.cos (θ / 2) ≤ Real.exp (-θ ^ 2 / 8)`. -/
theorem cos_half_le_exp_neg_sq_div_eight {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ : θ ≤ 2 * Real.pi / 3) :
    Real.cos (θ / 2) ≤ Real.exp (-θ ^ 2 / 8) := by
  have h := cos_le_exp_neg_sq_div_two (u := θ / 2)
    (by rw [abs_of_nonneg (by positivity)]; linarith [Real.pi_pos])
  convert h using 2
  ring

private lemma exp_neg_four_sq_le_one_sub_sq_mul {t : ℝ} (ht₀ : 0 ≤ t) (ht : t ≤ Real.pi / 6) :
    0 < 1 - t ^ 2 * (1 + t) ^ 2 ∧ Real.exp (-4 * t ^ 2) ≤ 1 - t ^ 2 * (1 + t) ^ 2 := by
  have ht_ub : t ≤ 0.524 := ht.trans (by linarith [Real.pi_lt_d4])
  have hu_nn : 0 ≤ t ^ 2 := sq_nonneg t
  have hu_ub : t ^ 2 ≤ 0.275 := by nlinarith
  have h1t_sq : (1 + t) ^ 2 ≤ 2.33 := by nlinarith
  have hpoly_le : 1 - 2.33 * t ^ 2 ≤ 1 - t ^ 2 * (1 + t) ^ 2 := by nlinarith
  have hpos_233 : 0 < 1 - 2.33 * t ^ 2 := by linarith
  refine ⟨lt_of_lt_of_le hpos_233 hpoly_le, ?_⟩
  let x : ℝ := 4 * t ^ 2
  have hx_nn : 0 ≤ x := by positivity
  have hsum_le_exp : 1 + x + x ^ 2 / 2 + x ^ 3 / 6 ≤ Real.exp x := by
    have hsum := Real.sum_le_exp_of_nonneg hx_nn 4
    norm_num [Finset.sum_range_succ, Nat.factorial] at hsum
    linarith
  have hden_pos : 0 < 1 + x + x ^ 2 / 2 + x ^ 3 / 6 := by positivity
  have hinv_le : Real.exp (-4 * t ^ 2) ≤ (1 + x + x ^ 2 / 2 + x ^ 3 / 6)⁻¹ := by
    rw [show -4 * t ^ 2 = -x by dsimp [x]; ring, Real.exp_neg]
    exact inv_anti₀ hden_pos hsum_le_exp
  have hprod : 1 ≤ (1 + x + x ^ 2 / 2 + x ^ 3 / 6) * (1 - 2.33 * t ^ 2) := by
    set u : ℝ := t ^ 2
    have hpoly_fac : (1 + (4 * u) + (4 * u) ^ 2 / 2 + (4 * u) ^ 3 / 6) * (1 - 2.33 * u) - 1 =
        u * (1.67 - 1.32 * u - (23.92 / 3) * u ^ 2 - (74.56 / 3) * u ^ 3) := by ring
    have hrem_nn : 0 ≤ 1.67 - 1.32 * u - (23.92 / 3) * u ^ 2 - (74.56 / 3) * u ^ 3 := by
      have hu2 : u ^ 2 ≤ 0.275 ^ 2 := by nlinarith
      have hu3 : u ^ 3 ≤ 0.275 ^ 3 := by nlinarith
      linarith
    have hmul_nn : 0 ≤ u * (1.67 - 1.32 * u - (23.92 / 3) * u ^ 2 - (74.56 / 3) * u ^ 3) :=
      mul_nonneg hu_nn hrem_nn
    dsimp [x]
    linarith
  have hdiv_le : (1 + x + x ^ 2 / 2 + x ^ 3 / 6)⁻¹ ≤ 1 - 2.33 * t ^ 2 := by
    rw [inv_eq_one_div, div_le_iff₀ hden_pos, mul_comm]
    exact hprod
  exact hinv_le.trans (hdiv_le.trans hpoly_le)

private lemma exp_neg_two_sq_le_sqrt_one_sub_sq_mul {t : ℝ} (ht₀ : 0 ≤ t) (ht : t ≤ Real.pi / 6) :
    Real.exp (-2 * t ^ 2) ≤ Real.sqrt (1 - t ^ 2 * (1 + t) ^ 2) := by
  refine Real.le_sqrt_of_sq_le ?_
  rw [← Real.exp_nat_mul]
  convert (exp_neg_four_sq_le_one_sub_sq_mul ht₀ ht).2 using 2
  ring

/-- Gaussian parameter bound for `2 ≤ r`: with
`Θ = (1 / (6 * Real.sqrt (r - 1))) * Real.exp ((r - 1) * Real.pi ^ 2 / (32 * r))`,
we have `0 ≤ Θ ≤ Real.pi / 6` and
`Real.exp (-Real.pi ^ 2 / (32 * r)) ≤ Real.sqrt (1 - Θ ^ 2 * (1 + Θ) ^ 2)`. -/
theorem exp_neg_pi_sq_div_thirtytwo_le_sqrt_gaussian {r : ℕ} (hr : 2 ≤ r) :
    let Θ := (1 / (6 * Real.sqrt ((r : ℝ) - 1))) *
      Real.exp (((r : ℝ) - 1) * Real.pi ^ 2 / (32 * r))
    0 ≤ Θ ∧ Θ ≤ Real.pi / 6 ∧
      Real.exp (-Real.pi ^ 2 / (32 * r)) ≤ Real.sqrt (1 - Θ ^ 2 * (1 + Θ) ^ 2) := by
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr1_ge : (1 : ℝ) ≤ (r : ℝ) - 1 := by linarith
  have hs_ge : 1 ≤ Real.sqrt ((r : ℝ) - 1) := Real.one_le_sqrt.mpr hr1_ge
  have hs_pos : 0 < Real.sqrt ((r : ℝ) - 1) := by linarith
  set t : ℝ := ((r : ℝ) - 1) * Real.pi ^ 2 / (32 * (r : ℝ))
  have ht_nn : 0 ≤ t := by positivity
  have hpi_ub : Real.pi < 3.2 := lt_trans Real.pi_lt_d4 (by norm_num)
  have hpi_sq_ub : Real.pi ^ 2 < 32 / 3 := by nlinarith [Real.pi_pos]
  have ht_ub : t < 1 / 3 := by
    have hfrac : ((r : ℝ) - 1) / (r : ℝ) ≤ 1 := by
      rw [div_le_one (by linarith)]
      linarith
    calc
      t = (((r : ℝ) - 1) / (r : ℝ)) * (Real.pi ^ 2 / 32) := by dsimp [t]; ring
      _ ≤ 1 * (Real.pi ^ 2 / 32) := mul_le_mul_of_nonneg_right hfrac (by positivity)
      _ < 1 / 3 := by linarith
  have hexp_t_ub : Real.exp t < 3 / 2 := by
    have h1 : (2 : ℝ) / 3 < 1 - t := by linarith
    have h2 : 1 - t ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
    rw [Real.exp_neg] at h2
    have hinv : (Real.exp t)⁻¹ > 2 / 3 := lt_of_lt_of_le h1 h2
    rw [gt_iff_lt, lt_inv_comm₀ (by norm_num) (Real.exp_pos t)] at hinv
    linarith
  set Θ : ℝ := (1 / (6 * Real.sqrt ((r : ℝ) - 1))) * Real.exp t
  have hΘ_nn : 0 ≤ Θ := by positivity
  have hΘ_lt : Θ < 1 / (4 * Real.sqrt ((r : ℝ) - 1)) := by
    dsimp [Θ]
    have hpre : 0 < 1 / (6 * Real.sqrt ((r : ℝ) - 1)) := by positivity
    calc
      (1 / (6 * Real.sqrt ((r : ℝ) - 1))) * Real.exp t <
          (1 / (6 * Real.sqrt ((r : ℝ) - 1))) * (3 / 2) := mul_lt_mul_of_pos_left hexp_t_ub hpre
      _ = 1 / (4 * Real.sqrt ((r : ℝ) - 1)) := by ring
  have hΘ_le_pi : Θ ≤ Real.pi / 6 := by
    have h1 : Θ ≤ 1 / 4 := by
      have : 1 / (4 * Real.sqrt ((r : ℝ) - 1)) ≤ 1 / 4 := by
        rw [div_le_div_iff_of_pos_left (by norm_num) (by positivity) (by norm_num)]
        linarith
      exact hΘ_lt.le.trans this
    linarith [Real.pi_gt_three]
  have h2Θ_sq : 2 * Θ ^ 2 ≤ Real.pi ^ 2 / (32 * (r : ℝ)) := by
    have hsq : Θ ^ 2 ≤ (1 / (4 * Real.sqrt ((r : ℝ) - 1))) ^ 2 := by
      nlinarith [hΘ_nn, hΘ_lt.le]
    have hsimp : (1 / (4 * Real.sqrt ((r : ℝ) - 1))) ^ 2 = 1 / (16 * ((r : ℝ) - 1)) := by
      rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (by linarith)]
      ring
    have hr_le : (r : ℝ) ≤ 2 * ((r : ℝ) - 1) := by linarith
    have hinv_r : 1 / (8 * ((r : ℝ) - 1)) ≤ 1 / (4 * (r : ℝ)) := by
      rw [div_le_div_iff_of_pos_left (by norm_num) (by positivity) (by positivity)]
      linarith
    have hpi_sq_lb : 9 < Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
    have hmul2 : 2 * (1 / (16 * ((r : ℝ) - 1))) = 1 / (8 * ((r : ℝ) - 1)) := by
      field_simp
      ring
    calc
      2 * Θ ^ 2 ≤ 2 * (1 / (16 * ((r : ℝ) - 1))) := by linarith
      _ = 1 / (8 * ((r : ℝ) - 1)) := hmul2
      _ ≤ 1 / (4 * (r : ℝ)) := hinv_r
      _ = 8 / (32 * (r : ℝ)) := by ring
      _ ≤ Real.pi ^ 2 / (32 * (r : ℝ)) := by gcongr; linarith
  have hexp_cmp : Real.exp (-Real.pi ^ 2 / (32 * (r : ℝ))) ≤ Real.exp (-2 * Θ ^ 2) := by
    apply Real.exp_le_exp.mpr
    rw [neg_div]
    linarith
  exact ⟨hΘ_nn, hΘ_le_pi, hexp_cmp.trans (exp_neg_two_sq_le_sqrt_one_sub_sq_mul hΘ_nn hΘ_le_pi)⟩

/-! ### Scaling Limit -/

/-- Scaling limit used in the Gaussian reduction: for `1 ≤ r` and `n : ℕ`,
`(Real.cos (Real.pi / (4 * Real.sqrt ((r * N : ℝ) - 1)))) ^ (n * N)` converges to
`Real.exp (-Real.pi ^ 2 * n / (32 * r))` as `N → ∞`. -/
theorem tendsto_pow_cos_pi_div_four_sqrt {r n : ℕ} (hr : 1 ≤ r) :
    Filter.Tendsto
      (fun N : ℕ ↦ (Real.cos (Real.pi / (4 * Real.sqrt ((r * N : ℝ) - 1)))) ^ (n * N))
      Filter.atTop (nhds (Real.exp (-Real.pi ^ 2 * n / (32 * r)))) := by
  by_cases hn : n = 0
  · subst hn
    simp
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  have hr_ge : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  let a : ℕ → ℝ := fun N ↦ Real.pi / (4 * Real.sqrt ((r * N : ℝ) - 1))
  let u : ℕ → ℝ := fun N ↦ Real.pi ^ 2 / (32 * ((r * N : ℝ) - 1))
  have ha_sq : ∀ N : ℕ, 2 ≤ N → a N ^ 2 / 2 = u N := fun N hN ↦ by
    have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hsub_pos : 0 < (r * N : ℝ) - 1 := by nlinarith
    dsimp [a, u]
    rw [div_pow, mul_pow, Real.sq_sqrt hsub_pos.le]
    field_simp
    ring
  have hu_bound : ∀ N : ℕ, 2 ≤ N → 0 < u N ∧ u N < 1 / 2 := fun N hN ↦ by
    have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hsub_ge : (1 : ℝ) ≤ (r * N : ℝ) - 1 := by nlinarith
    dsimp [u]
    refine ⟨by positivity, ?_⟩
    have hpi_sq_ub : Real.pi ^ 2 < 16 := by nlinarith [Real.pi_pos, Real.pi_lt_four]
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have ha_bound : ∀ N : ℕ, 2 ≤ N → 0 < a N ∧ a N ≤ Real.pi / 4 := fun N hN ↦ by
    have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hsub_ge : (1 : ℝ) ≤ (r * N : ℝ) - 1 := by nlinarith
    have hs_ge : 1 ≤ Real.sqrt ((r * N : ℝ) - 1) := Real.one_le_sqrt.mpr hsub_ge
    dsimp [a]
    refine ⟨by positivity, ?_⟩
    rw [div_le_div_iff_of_pos_left Real.pi_pos (by positivity) (by norm_num)]
    linarith
  have hcos_pos : ∀ N : ℕ, 2 ≤ N → 0 < Real.cos (a N) := fun N hN ↦
    Real.cos_pos_of_mem_Ioo ⟨by linarith [(ha_bound N hN).1, Real.pi_pos],
      by linarith [(ha_bound N hN).2, Real.pi_pos]⟩
  have hu_tendsto : Filter.Tendsto u Filter.atTop (nhds 0) := by
    have hmul : Filter.Tendsto (fun N : ℕ ↦ (r * N : ℝ)) Filter.atTop Filter.atTop := by
      simpa [Nat.cast_mul] using Filter.Tendsto.const_mul_atTop hr_pos tendsto_natCast_atTop_atTop
    have hsub : Filter.Tendsto (fun N : ℕ ↦ (r * N : ℝ) - 1) Filter.atTop Filter.atTop := by
      simpa [sub_eq_add_neg] using Filter.tendsto_atTop_add_const_right Filter.atTop (-1 : ℝ) hmul
    have hden : Filter.Tendsto (fun N : ℕ ↦ 32 * ((r * N : ℝ) - 1)) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop (by norm_num) hsub
    exact tendsto_const_nhds.div_atTop hden
  have h_inv_ratio : Filter.Tendsto (fun N : ℕ ↦ (N : ℝ) / ((r * N : ℝ) - 1))
      Filter.atTop (nhds (1 / (r : ℝ))) := by
    have h1 : ∀ᶠ N : ℕ in Filter.atTop,
        ((r : ℝ) - (N : ℝ)⁻¹)⁻¹ = (N : ℝ) / ((r * N : ℝ) - 1) := by
      filter_upwards [Filter.eventually_ge_atTop 2] with N hN
      have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
      have hsub_ne : (r * N : ℝ) - 1 ≠ 0 := by
        have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        nlinarith
      field_simp [hN_pos.ne', hsub_ne]
    refine Filter.Tendsto.congr' h1 ?_
    have hsub : Filter.Tendsto (fun N : ℕ ↦ (r : ℝ) - (N : ℝ)⁻¹) Filter.atTop
        (nhds ((r : ℝ) - 0)) :=
      tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    rw [sub_zero] at hsub
    simpa [one_div] using hsub.inv₀ hr_pos.ne'
  have h_upper_tendsto : Filter.Tendsto (fun N : ℕ ↦ -((n * N : ℝ) * u N)) Filter.atTop
      (nhds (-Real.pi ^ 2 * n / (32 * r))) := by
    have hrew : (fun N : ℕ ↦ -((n * N : ℝ) * u N)) =
        fun N : ℕ ↦ (-(Real.pi ^ 2 * (n : ℝ) / 32)) * ((N : ℝ) / ((r * N : ℝ) - 1)) := by
      ext N
      have hN_ne : (r * N : ℝ) - 1 ≠ 0 → -((n * N : ℝ) * u N) =
          (-(Real.pi ^ 2 * (n : ℝ) / 32)) * ((N : ℝ) / ((r * N : ℝ) - 1)) := fun hne ↦ by
        dsimp [u]
        field_simp [hne]
      by_cases hne : (r * N : ℝ) - 1 = 0
      · dsimp [u]
        rw [hne]
        simp
      · exact hN_ne hne
    rw [hrew]
    have hlim := Filter.Tendsto.const_mul (-(Real.pi ^ 2 * (n : ℝ) / 32)) h_inv_ratio
    convert hlim using 1
    field_simp
  have h_lower_tendsto : Filter.Tendsto (fun N : ℕ ↦ -((n * N : ℝ) * u N) / (1 - u N))
      Filter.atTop (nhds (-Real.pi ^ 2 * n / (32 * r))) := by
    have hden : Filter.Tendsto (fun N : ℕ ↦ 1 - u N) Filter.atTop (nhds (1 - 0)) :=
      tendsto_const_nhds.sub hu_tendsto
    rw [sub_zero] at hden
    have hdiv := h_upper_tendsto.div hden one_ne_zero
    rw [div_one] at hdiv
    exact hdiv
  have hlog_bounds : ∀ᶠ N : ℕ in Filter.atTop,
      -((n * N : ℝ) * u N) / (1 - u N) ≤ (n * N : ℝ) * Real.log (Real.cos (a N)) ∧
        (n * N : ℝ) * Real.log (Real.cos (a N)) ≤ -((n * N : ℝ) * u N) := by
    filter_upwards [Filter.eventually_ge_atTop 2] with N hN
    have hu_b := hu_bound N hN
    have ha_b := ha_bound N hN
    have h1u_pos : 0 < 1 - u N := by linarith [hu_b.2]
    have hcos_lb : 1 - u N ≤ Real.cos (a N) := by
      rw [← ha_sq N hN]
      exact Real.one_sub_sq_div_two_le_cos
    have hcos_ub : Real.cos (a N) ≤ Real.exp (-u N) := by
      rw [← ha_sq N hN, ← neg_div]
      exact cos_le_exp_neg_sq_div_two
        (by rw [abs_of_nonneg ha_b.1.le]; linarith [ha_b.2, Real.pi_pos])
    have hlog_ub : Real.log (Real.cos (a N)) ≤ -u N := by
      have h := Real.log_le_log (hcos_pos N hN) hcos_ub
      rwa [Real.log_exp] at h
    have hlog_lb : -u N / (1 - u N) ≤ Real.log (Real.cos (a N)) := by
      have h1 : Real.log ((1 - u N)⁻¹) ≤ (1 - u N)⁻¹ - 1 :=
        Real.log_le_sub_one_of_pos (inv_pos.mpr h1u_pos)
      rw [Real.log_inv] at h1
      have h2 : -u N / (1 - u N) ≤ Real.log (1 - u N) := by
        have hid : -((1 - u N)⁻¹ - 1) = -u N / (1 - u N) := by
          field_simp [h1u_pos.ne']
          ring
        linarith
      exact h2.trans (Real.log_le_log h1u_pos hcos_lb)
    have hnN_nn : 0 ≤ (n * N : ℝ) := by positivity
    constructor
    · calc
        -((n * N : ℝ) * u N) / (1 - u N) = (n * N : ℝ) * (-u N / (1 - u N)) := by ring
        _ ≤ (n * N : ℝ) * Real.log (Real.cos (a N)) := mul_le_mul_of_nonneg_left hlog_lb hnN_nn
    · calc
        (n * N : ℝ) * Real.log (Real.cos (a N)) ≤ (n * N : ℝ) * (-u N) :=
          mul_le_mul_of_nonneg_left hlog_ub hnN_nn
        _ = -((n * N : ℝ) * u N) := by ring
  have hlog_tendsto :
      Filter.Tendsto (fun N : ℕ ↦ (n * N : ℝ) * Real.log (Real.cos (a N))) Filter.atTop
        (nhds (-Real.pi ^ 2 * n / (32 * r))) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' h_lower_tendsto h_upper_tendsto
      (hlog_bounds.mono fun _ h ↦ h.1) (hlog_bounds.mono fun _ h ↦ h.2)
  have hexp_tendsto :
      Filter.Tendsto (fun N : ℕ ↦ Real.exp ((n * N : ℝ) * Real.log (Real.cos (a N)))) Filter.atTop
        (nhds (Real.exp (-Real.pi ^ 2 * n / (32 * r)))) :=
    Real.continuous_exp.continuousAt.tendsto.comp hlog_tendsto
  refine hexp_tendsto.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with N hN
  rw [← Real.rpow_natCast (Real.cos (a N)) (n * N), Real.rpow_def_of_pos (hcos_pos N hN),
    Nat.cast_mul, mul_comm (Real.log (Real.cos (a N))) _]

end Papers.arxiv_2406_04179
