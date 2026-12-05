module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prachi Prajna Dash, Jugal Kishore Prajapat,
   Naveen Kumari, "Radii for sections of functions convex in one direction", arXiv:2406.13328,
   https://arxiv.org/abs/2406.13328. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_13328.Defs

import PaperLib.Analysis.UnivalentFunctions.Rogosinski
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Second-Order and Derivative Subordination Bounds for $\mathcal{G}(\alpha)$

Formalization of Lemma 2.2(a) and Lemma 2.2(b) and
their radial, univalence, and growth consequences (`\eqref{inq-convex}`, `\eqref{ez}`,
`\eqref{ctcg(a)re}`, `\eqref{2.11}`) from *"Radii for sections of functions convex in one
direction"* (`arXiv:2406.13328`).

## Main declarations

- `Papers.arxiv_2406_13328.norm_mul_deriv_deriv_div_add_le` (Lemma 2.2(a), `\eqref{lemma2.2d}`)
- `Papers.arxiv_2406_13328.norm_mul_deriv_deriv_div_le` (`\eqref{inq-convex}`)
- `Papers.arxiv_2406_13328.isSubordinate_deriv_one_sub_cpow` (Lemma 2.2(b), `\eqref{lemma2.2b}`)
- `Papers.arxiv_2406_13328.one_sub_norm_rpow_le_norm_deriv`,
  `Papers.arxiv_2406_13328.one_sub_norm_rpow_le_re_deriv`,
  `Papers.arxiv_2406_13328.InClassGAlpha.isSchlicht`,
  `Papers.arxiv_2406_13328.InClassGAlpha.dslope_ne_zero`,
  `Papers.arxiv_2406_13328.norm_ge_of_inClassGAlpha` (`\eqref{2.11}`)

## Source correspondence

In `maing.tex`:
- Section 2: second-order logarithmic derivative disk
  bound and derivative subordination for $f \in \mathcal{G}(\alpha)$.
- Section 3 (`\eqref{inq-convex}`, `\eqref{ez}`, `\eqref{2.11}`, `\eqref{ctcg(a)re}`): radial
  and growth bounds derived from Lemma 2.2(a)--(b).

## Formalization Notes

None for Lemma 2.2(a)--(b) (see `QuotientSubordination.lean` for Lemma 2.2(c) under
$0 < \alpha \le 2$ with its $\alpha = 100$ disproof, and `LogDerivSubordination.lean` for
Lemma 2.2(d) under $0 < \alpha \le 1$ with its $\alpha = 2$ disproof).
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped Interval Real

namespace Papers.arxiv_2406_13328

/-! ### 1. Second-order logarithmic derivative disk and radial bounds (Lemma 2.2(a)) -/

section SecondDerivBound

private lemma isNormalizedCaratheodory_one_sub_two_div_alpha {α : ℝ} {f : ℂ → ℂ}
    (hf : InClassGAlpha α f) :
    Complex.IsNormalizedCaratheodory
      (fun z ↦ 1 - (2 / (α : ℂ)) * (z * deriv (deriv f) z / deriv f z)) := by
  have hα : 0 < α := hf.alpha_pos
  have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
  rw [Complex.isNormalizedCaratheodory_iff, Complex.isCaratheodoryOnDisc_iff]
  refine ⟨⟨?_, ?_⟩, by simp⟩
  · have hd1 : DifferentiableOn ℂ (deriv f) (Metric.ball 0 1) :=
      hf.isNormalizedAnalytic.differentiableOn.deriv isOpen_ball
    have hd2 : DifferentiableOn ℂ (deriv (deriv f)) (Metric.ball 0 1) := hd1.deriv isOpen_ball
    exact (differentiableOn_const 1).sub ((differentiableOn_const (2 / (α : ℂ))).mul
      ((differentiableOn_id.mul hd2).div hd1 fun z hz ↦ hf.deriv_ne_zero hz))
  · intro z hz
    have hlt := hf.re_one_add_mul_deriv_div_lt hz
    have hre1 : (1 + z * deriv (deriv f) z / deriv f z).re =
        1 + (z * deriv (deriv f) z / deriv f z).re := by simp
    have hre2 : (1 - (2 / (α : ℂ)) * (z * deriv (deriv f) z / deriv f z)).re =
        1 - (2 / α) * (z * deriv (deriv f) z / deriv f z).re := by
      simp only [Complex.sub_re, Complex.one_re, Complex.mul_re]
      have hdiv : ((2 : ℂ) / (α : ℂ)) = ((2 / α : ℝ) : ℂ) := by push_cast; rfl
      rw [hdiv]
      simp
    rw [hre1] at hlt
    rw [hre2]
    have hdiv_lt : (z * deriv (deriv f) z / deriv f z).re < α / 2 := by linarith
    have hmul_lt : (2 / α) * (z * deriv (deriv f) z / deriv f z).re < 1 := by
      calc
        (2 / α) * (z * deriv (deriv f) z / deriv f z).re < (2 / α) * (α / 2) :=
          mul_lt_mul_of_pos_left hdiv_lt (div_pos two_pos hα)
        _ = 1 := by field_simp [hα.ne']
    linarith

/-- **Lemma 2.2(a)** (`\label{lemma2.2d}`, `maing.tex:110`): for `f ∈ InClassGAlpha α` and
`z ∈ Metric.ball (0 : ℂ) 1`,
`‖z * f'' z / (α * f' z) + ‖z‖ ^ 2 / (1 - ‖z‖ ^ 2)‖ ≤ ‖z‖ / (1 - ‖z‖ ^ 2)`. -/
theorem norm_mul_deriv_deriv_div_add_le {α : ℝ} {f : ℂ → ℂ} (hf : InClassGAlpha α f)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖z * deriv (deriv f) z / ((α : ℂ) * deriv f z) +
        ((‖z‖ ^ 2 / (1 - ‖z‖ ^ 2) : ℝ) : ℂ)‖ ≤ ‖z‖ / (1 - ‖z‖ ^ 2) := by
  have hα : 0 < α := hf.alpha_pos
  have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
  set P : ℂ → ℂ := fun w ↦ 1 - (2 / (α : ℂ)) * (w * deriv (deriv f) w / deriv f w)
  have hP : Complex.IsNormalizedCaratheodory P := isNormalizedCaratheodory_one_sub_two_div_alpha hf
  obtain ⟨_, _, hω_le, hP_eq⟩ := hP.cayleySchwarzMap_spec
  set w : ℂ := Complex.cayleySchwarzMap P z
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hw_le : ‖w‖ ≤ ‖z‖ := hω_le z hz
  have hw1 : ‖w‖ < 1 := hw_le.trans_lt hz1
  have h1w : 1 - w ≠ 0 := (isUnit_one_sub_of_norm_lt_one hw1).ne_zero
  have hr2 : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hP_val : P z = (1 + w) / (1 - w) := hP_eq z hz
  have hq : z * deriv (deriv f) z / ((α : ℂ) * deriv f z) = -w / (1 - w) := by
    have h1 : 1 - (2 / (α : ℂ)) * (z * deriv (deriv f) z / deriv f z) = (1 + w) / (1 - w) :=
      hP_val
    have h2 : (2 / (α : ℂ)) * (z * deriv (deriv f) z / deriv f z) = -2 * w / (1 - w) := by
      have hsub := congrArg (fun u : ℂ ↦ 1 - u) h1
      rw [show (1 : ℂ) - (1 - (2 / (α : ℂ)) * (z * deriv (deriv f) z / deriv f z)) =
          (2 / (α : ℂ)) * (z * deriv (deriv f) z / deriv f z) by ring] at hsub
      rw [hsub]
      field_simp [h1w]
      ring
    have h3 : z * deriv (deriv f) z / ((α : ℂ) * deriv f z) =
        ((2 / (α : ℂ)) * (z * deriv (deriv f) z / deriv f z)) / 2 := by
      field_simp [hαc]
    rw [h3, h2]
    field_simp [h1w]
  rw [hq]
  set r : ℝ := ‖z‖
  have hsum : -w / (1 - w) + ((r ^ 2 / (1 - r ^ 2) : ℝ) : ℂ) =
      (((r ^ 2 : ℝ) : ℂ) - w) / ((1 - w) * ((1 - r ^ 2 : ℝ) : ℂ)) := by
    have hr2c : ((1 - r ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr2.ne'
    have hsubc : ((1 - r ^ 2 : ℝ) : ℂ) = 1 - (r : ℂ) ^ 2 := by push_cast; rfl
    push_cast
    rw [← hsubc]
    field_simp [h1w, hr2c]
    rw [hsubc]
    ring
  rw [hsum, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr2.le]
  have hden_pos : 0 < ‖1 - w‖ * (1 - r ^ 2) := mul_pos (norm_pos_iff.mpr h1w) hr2
  rw [div_le_div_iff₀ hden_pos hr2]
  have hkey : ‖((r ^ 2 : ℝ) : ℂ) - w‖ ≤ r * ‖1 - w‖ := by
    have hsq : ‖((r ^ 2 : ℝ) : ℂ) - w‖ ^ 2 ≤ (r * ‖1 - w‖) ^ 2 := by
      have hid : ‖((r ^ 2 : ℝ) : ℂ) - w‖ ^ 2 - (r * ‖1 - w‖) ^ 2 =
          -(1 - r ^ 2) * (r ^ 2 - ‖w‖ ^ 2) := by
        simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re,
          Complex.ofReal_re, Complex.one_re, Complex.sub_im, Complex.ofReal_im, zero_sub,
          Complex.one_im, mul_pow]
        ring
      have hw_sq : ‖w‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg w) hw_le 2
      nlinarith
    have h1 : 0 ≤ r * ‖1 - w‖ := mul_nonneg (norm_nonneg z) (norm_nonneg _)
    nlinarith [norm_nonneg (((r ^ 2 : ℝ) : ℂ) - w)]
  calc
    ‖((r ^ 2 : ℝ) : ℂ) - w‖ * (1 - r ^ 2) ≤ (r * ‖1 - w‖) * (1 - r ^ 2) :=
      mul_le_mul_of_nonneg_right hkey hr2.le
    _ = r * (‖1 - w‖ * (1 - r ^ 2)) := by ring

/-- Radial bound `\eqref{inq-convex}` (`maing.tex:216`): for `f ∈ InClassGAlpha α` and
`z ∈ Metric.ball (0 : ℂ) 1`, `‖z * f'' z / f' z‖ ≤ α * ‖z‖ / (1 - ‖z‖)`. -/
theorem norm_mul_deriv_deriv_div_le {α : ℝ} {f : ℂ → ℂ} (hf : InClassGAlpha α f)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖z * deriv (deriv f) z / deriv f z‖ ≤ α * ‖z‖ / (1 - ‖z‖) := by
  have hα : 0 < α := hf.alpha_pos
  have h1 : ‖z * deriv (deriv f) z / ((α : ℂ) * deriv f z)‖ ≤
      ‖z‖ / (1 - ‖z‖ ^ 2) + ‖z‖ ^ 2 / (1 - ‖z‖ ^ 2) := by
    have hle := norm_mul_deriv_deriv_div_add_le hf hz
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hr2 : 0 ≤ ‖z‖ ^ 2 / (1 - ‖z‖ ^ 2) :=
      div_nonneg (sq_nonneg _) (by nlinarith [norm_nonneg z])
    calc
      ‖z * deriv (deriv f) z / ((α : ℂ) * deriv f z)‖
          = ‖(z * deriv (deriv f) z / ((α : ℂ) * deriv f z) +
              ((‖z‖ ^ 2 / (1 - ‖z‖ ^ 2) : ℝ) : ℂ)) -
              ((‖z‖ ^ 2 / (1 - ‖z‖ ^ 2) : ℝ) : ℂ)‖ := by ring_nf
      _ ≤ ‖z * deriv (deriv f) z / ((α : ℂ) * deriv f z) +
              ((‖z‖ ^ 2 / (1 - ‖z‖ ^ 2) : ℝ) : ℂ)‖ +
              ‖((‖z‖ ^ 2 / (1 - ‖z‖ ^ 2) : ℝ) : ℂ)‖ := norm_sub_le _ _
      _ ≤ ‖z‖ / (1 - ‖z‖ ^ 2) + ‖z‖ ^ 2 / (1 - ‖z‖ ^ 2) := by
          gcongr
          rw [Complex.norm_real, Real.norm_of_nonneg hr2]
  have h2 : ‖z * deriv (deriv f) z / deriv f z‖ =
      α * ‖z * deriv (deriv f) z / ((α : ℂ) * deriv f z)‖ := by
    rw [show z * deriv (deriv f) z / deriv f z =
        (α : ℂ) * (z * deriv (deriv f) z / ((α : ℂ) * deriv f z)) by
      have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
      field_simp [hαc], norm_mul, Complex.norm_real, Real.norm_of_nonneg hα.le]
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1mz : 1 - ‖z‖ ≠ 0 := sub_ne_zero.mpr hz1.ne'
  have h1pz : 1 + ‖z‖ ≠ 0 := by linarith [norm_nonneg z]
  have hfrac : α * (‖z‖ / (1 - ‖z‖ ^ 2) + ‖z‖ ^ 2 / (1 - ‖z‖ ^ 2)) =
      α * ‖z‖ / (1 - ‖z‖) := by
    have : 1 - ‖z‖ ^ 2 = (1 - ‖z‖) * (1 + ‖z‖) := by ring
    rw [this]
    field_simp [h1mz, h1pz]
  calc
    ‖z * deriv (deriv f) z / deriv f z‖
        = α * ‖z * deriv (deriv f) z / ((α : ℂ) * deriv f z)‖ := h2
    _ ≤ α * (‖z‖ / (1 - ‖z‖ ^ 2) + ‖z‖ ^ 2 / (1 - ‖z‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left h1 hα.le
    _ = α * ‖z‖ / (1 - ‖z‖) := hfrac

end SecondDerivBound

/-! ### 2. Holomorphic logarithms and Lemma 2.2(b) -/

section DerivSubordination

private lemma exists_holomorphic_log_deriv_of_inClassGAlpha {α : ℝ} {f : ℂ → ℂ}
    (hf : InClassGAlpha α f) :
    ∃ L : ℂ → ℂ, DifferentiableOn ℂ L (Metric.ball 0 1) ∧ L 0 = 0 ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, HasDerivAt L (deriv (deriv f) z / deriv f z) z) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, Complex.exp (L z) = deriv f z := by
  have hd1 : DifferentiableOn ℂ (deriv f) (Metric.ball 0 1) :=
    hf.isNormalizedAnalytic.differentiableOn.deriv isOpen_ball
  have hd2 : DifferentiableOn ℂ (deriv (deriv f)) (Metric.ball 0 1) := hd1.deriv isOpen_ball
  obtain ⟨L₀, hL₀⟩ := (hd2.div hd1 fun z hz ↦ hf.deriv_ne_zero hz).isExactOn_ball
  let L : ℂ → ℂ := fun z ↦ L₀ z - L₀ 0
  have hL : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasDerivAt L (deriv (deriv f) z / deriv f z) z :=
    fun z hz ↦ (hL₀ z hz).sub_const (L₀ 0)
  let k : ℂ → ℂ := fun z ↦ deriv f z * Complex.exp (-L z)
  have hk : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasDerivAt k 0 z := fun z hz ↦
    ((hd1.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt.mul
      (hL z hz).neg.cexp).congr_deriv (by
      have hne := hf.deriv_ne_zero hz
      field_simp [hne]
      ring)
  have hk0 : k 0 = 1 := by
    simp [k, L, hf.isNormalizedAnalytic.deriv_zero]
  refine ⟨L, fun z hz ↦ (hL z hz).differentiableAt.differentiableWithinAt, sub_self _, hL, ?_⟩
  intro z hz
  have hkz : deriv f z * Complex.exp (-L z) = 1 := (isOpen_ball.is_const_of_deriv_eq_zero
    (convex_ball (0 : ℂ) 1).isPreconnected
    (fun w hw ↦ (hk w hw).differentiableAt.differentiableWithinAt)
    (fun w hw ↦ (hk w hw).deriv) hz (mem_ball_self one_pos)).trans hk0
  rw [← one_mul (Complex.exp (L z)), ← hkz, mul_assoc, ← Complex.exp_add, neg_add_cancel,
    Complex.exp_zero, mul_one]

private lemma re_div_one_sub_of_norm_eq_one {w : ℂ} (hw : ‖w‖ = 1) (hw1 : w ≠ 1) :
    (w / (1 - w)).re = -(1 / 2 : ℝ) := by
  have h1w : 1 - w ≠ 0 := sub_ne_zero.mpr hw1.symm
  have hnsq : Complex.normSq w = 1 := by rw [Complex.normSq_eq_norm_sq, hw, one_pow]
  have hnsq_d : Complex.normSq (1 - w) = 2 * (1 - w.re) := by
    rw [Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub]
    rw [Complex.normSq_apply] at hnsq
    nlinarith
  have hre_pos : 0 < 1 - w.re := by
    have := Complex.normSq_pos.mpr h1w
    linarith
  have hdiv : (w / (1 - w)).re = (w.re * (1 - w.re) - w.im * w.im) / Complex.normSq (1 - w) := by
    rw [Complex.div_re]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub]
    ring
  rw [hdiv, hnsq_d]
  rw [Complex.normSq_apply] at hnsq
  have hnum : w.re * (1 - w.re) - w.im * w.im = -(1 - w.re) := by nlinarith
  rw [hnum]
  field_simp [hre_pos.ne']

/-- **Lemma 2.2(b)** (`\label{lemma2.2b}`, `maing.tex:111`): for `f ∈ InClassGAlpha α`,
`f'` is subordinate to `z ↦ (1 - z) ^ (α : ℂ)` on `Metric.ball (0 : ℂ) 1`. -/
theorem isSubordinate_deriv_one_sub_cpow {α : ℝ} {f : ℂ → ℂ} (hf : InClassGAlpha α f) :
    Complex.IsSubordinate (deriv f) (fun z ↦ (1 - z) ^ (α : ℂ)) := by
  have hα : 0 < α := hf.alpha_pos
  have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
  obtain ⟨L, hL_diff, hL0, hL_deriv, hL_exp⟩ := exists_holomorphic_log_deriv_of_inClassGAlpha hf
  let q : ℂ → ℂ := fun z ↦ -(L z / (α : ℂ))
  let ω : ℂ → ℂ := fun z ↦ 1 - Complex.exp (-q z)
  have hq_deriv : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasDerivAt q (-(deriv (deriv f) z / deriv f z) / (α : ℂ)) z := fun z hz ↦ by
    have hd := ((hL_deriv z hz).div_const (α : ℂ)).neg
    refine hd.congr_deriv ?_
    ring
  have hq_diff : DifferentiableOn ℂ q (Metric.ball 0 1) :=
    fun z hz ↦ (hq_deriv z hz).differentiableAt.differentiableWithinAt
  have hω_deriv : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasDerivAt ω (-(Complex.exp (-q z) * ((deriv (deriv f) z / deriv f z) / (α : ℂ)))) z := by
    intro z hz
    have he := (hq_deriv z hz).neg.cexp.const_sub 1
    refine he.congr_deriv ?_
    simp [Pi.neg_apply]
    ring
  have hω_diff : DifferentiableOn ℂ ω (Metric.ball 0 1) :=
    fun z hz ↦ (hω_deriv z hz).differentiableAt.differentiableWithinAt
  have hω0 : ω 0 = 0 := by simp [ω, q, hL0]
  have h1ω_eq : ∀ z : ℂ, 1 - ω z = Complex.exp (-q z) := fun z ↦ by simp [ω]
  have h1ω_ne : ∀ z : ℂ, 1 - ω z ≠ 0 := fun z ↦ by rw [h1ω_eq]; exact Complex.exp_ne_zero _
  have hω_norm_lt : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖ω z‖ < 1 := by
    by_contra hnot
    push Not at hnot
    obtain ⟨z₁, hz₁, hge1⟩ := hnot
    let r₁ : ℝ := ‖z₁‖
    have hr₁ : r₁ < 1 := mem_ball_zero_iff.mp hz₁
    let K : Set ℂ := Metric.closedBall (0 : ℂ) r₁ ∩ {z | 1 ≤ ‖ω z‖}
    have hK_closed : IsClosed K := by
      have hc : ContinuousOn (fun z ↦ ‖ω z‖) (Metric.closedBall 0 r₁) :=
        (hω_diff.mono (Metric.closedBall_subset_ball hr₁)).continuousOn.norm
      exact hc.preimage_isClosed_of_isClosed isClosed_closedBall isClosed_Ici
    have hK_compact : IsCompact K :=
      (isCompact_closedBall (0 : ℂ) r₁).of_isClosed_subset hK_closed Set.inter_subset_left
    have hK_ne : K.Nonempty := ⟨z₁, mem_closedBall_zero_iff.mpr le_rfl, hge1⟩
    obtain ⟨z₀, hz₀K, hz₀_min⟩ := hK_compact.exists_isMinOn hK_ne continuous_norm.continuousOn
    have hz₀_cb : z₀ ∈ Metric.closedBall (0 : ℂ) r₁ := hz₀K.1
    have hz₀_ge : 1 ≤ ‖ω z₀‖ := hz₀K.2
    have hz₀_ball : z₀ ∈ Metric.ball (0 : ℂ) 1 := Metric.closedBall_subset_ball hr₁ hz₀_cb
    have hz₀_ne : z₀ ≠ 0 := by
      rintro rfl
      rw [hω0, norm_zero] at hz₀_ge
      linarith
    set r₀ : ℝ := ‖z₀‖
    have hr₀_pos : 0 < r₀ := norm_pos_iff.mpr hz₀_ne
    have hr₀_lt : r₀ < 1 := mem_ball_zero_iff.mp hz₀_ball
    have hnorm_lt_interior : ∀ z ∈ Metric.ball (0 : ℂ) r₀, ‖ω z‖ < 1 := by
      intro z hz
      by_contra hge
      push Not at hge
      have hz_cb : z ∈ Metric.closedBall (0 : ℂ) r₁ :=
        mem_closedBall_zero_iff.mpr ((mem_ball_zero_iff.mp hz).le.trans
          (mem_closedBall_zero_iff.mp hz₀_cb))
      exact (mem_ball_zero_iff.mp hz).not_ge (hz₀_min ⟨hz_cb, hge⟩)
    have hωz₀_le : ‖ω z₀‖ ≤ 1 := by
      have hcont : ContinuousWithinAt (fun z ↦ ‖ω z‖) (Metric.ball 0 r₀) z₀ :=
        ((hω_diff.continuousOn.continuousWithinAt hz₀_ball).mono_left
          (nhdsWithin_mono z₀ (Metric.ball_subset_ball hr₀_lt.le))).norm
      have hz₀_cl : z₀ ∈ closure (Metric.ball (0 : ℂ) r₀) := by
        rw [closure_ball (0 : ℂ) hr₀_pos.ne', mem_closedBall_zero_iff]
      have hne : NeBot (𝓝[Metric.ball 0 r₀] z₀) := mem_closure_iff_nhdsWithin_neBot.mp hz₀_cl
      exact le_of_tendsto hcont
        (eventually_nhdsWithin_of_forall fun z hz ↦ (hnorm_lt_interior z hz).le)
    have hωz₀_eq : ‖ω z₀‖ = 1 := le_antisymm hωz₀_le hz₀_ge
    have hmax : ∀ z ∈ Metric.closedBall (0 : ℂ) r₀, ‖ω z‖ ≤ ‖ω z₀‖ := by
      intro z hz
      rw [hωz₀_eq]
      have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 :=
        Metric.closedBall_subset_ball hr₀_lt hz
      have hcont : ContinuousWithinAt (fun w ↦ ‖ω w‖) (Metric.ball 0 r₀) z :=
        ((hω_diff.continuousOn.continuousWithinAt hz_ball).mono_left
          (nhdsWithin_mono z (Metric.ball_subset_ball hr₀_lt.le))).norm
      have hz_cl : z ∈ closure (Metric.ball (0 : ℂ) r₀) := by
        rw [closure_ball (0 : ℂ) hr₀_pos.ne', mem_closedBall_zero_iff]
        exact mem_closedBall_zero_iff.mp hz
      have hne : NeBot (𝓝[Metric.ball 0 r₀] z) := mem_closure_iff_nhdsWithin_neBot.mp hz_cl
      exact le_of_tendsto hcont
        (eventually_nhdsWithin_of_forall fun w hw ↦ (hnorm_lt_interior w hw).le)
    obtain ⟨k, hk1, hjack⟩ := Complex.exists_real_ge_one_mul_deriv_eq_of_isMaxOn_norm
      hr₀_pos hr₀_lt hω_diff hω0 (mem_sphere_zero_iff_norm.mpr rfl)
      (norm_pos_iff.mp (hωz₀_eq ▸ one_pos)) hmax
    have hω_eq_deriv : deriv ω z₀ =
        -(1 - ω z₀) * ((deriv (deriv f) z₀ / deriv f z₀) / (α : ℂ)) := by
      rw [(hω_deriv z₀ hz₀_ball).deriv, h1ω_eq]
      ring
    have hrel : (k : ℂ) * (ω z₀ / (1 - ω z₀)) =
        -(z₀ * deriv (deriv f) z₀ / ((α : ℂ) * deriv f z₀)) := by
      have h1ne := h1ω_ne z₀
      have hmul : z₀ * deriv ω z₀ =
          (1 - ω z₀) * (-(z₀ * deriv (deriv f) z₀ / ((α : ℂ) * deriv f z₀))) := by
        rw [hω_eq_deriv]
        field_simp [hαc, hf.deriv_ne_zero hz₀_ball]
      rw [hjack] at hmul
      field_simp [h1ne] at hmul ⊢
      exact hmul
    have hωz₀_ne1 : ω z₀ ≠ 1 := by
      intro h1
      have := h1ω_ne z₀
      rw [h1, sub_self] at this
      exact this rfl
    have hre_lhs : ((k : ℂ) * (ω z₀ / (1 - ω z₀))).re = -k / 2 := by
      rw [Complex.re_ofReal_mul, re_div_one_sub_of_norm_eq_one hωz₀_eq hωz₀_ne1]
      ring
    have hre_rhs : (-(z₀ * deriv (deriv f) z₀ / ((α : ℂ) * deriv f z₀))).re =
        -(z₀ * deriv (deriv f) z₀ / deriv f z₀).re / α := by
      rw [show -(z₀ * deriv (deriv f) z₀ / ((α : ℂ) * deriv f z₀)) =
          (((-α⁻¹ : ℝ) : ℂ) * (z₀ * deriv (deriv f) z₀ / deriv f z₀)) by
        push_cast
        field_simp [hαc], Complex.re_ofReal_mul]
      field_simp [hα.ne']
    have hre_lt : (z₀ * deriv (deriv f) z₀ / deriv f z₀).re < α / 2 := by
      have hlt := hf.re_one_add_mul_deriv_div_lt hz₀_ball
      have h1 : (1 + z₀ * deriv (deriv f) z₀ / deriv f z₀).re =
          1 + (z₀ * deriv (deriv f) z₀ / deriv f z₀).re := by simp
      linarith
    have hdiv_gt : -(1 / 2 : ℝ) < -(z₀ * deriv (deriv f) z₀ / deriv f z₀).re / α := by
      rw [neg_div, neg_lt_neg_iff, div_lt_iff₀ hα]
      linarith
    have hre_eq := congrArg Complex.re hrel
    rw [hre_lhs, hre_rhs] at hre_eq
    linarith
  have hω_schwarz : Complex.IsSchwarzMap ω :=
    Complex.isSchwarzMap_iff.mpr
      ⟨hω_diff, fun z hz ↦ mem_ball_zero_iff.mpr (hω_norm_lt z hz), hω0⟩
  have hslit : ∀ z ∈ Metric.ball (0 : ℂ) 1, 1 - ω z ∈ Complex.slitPlane :=
    fun z hz ↦ Complex.one_sub_mem_slitPlane_iff.mpr
      (Complex.ball_zero_one_subset_slitPlaneOne (hω_schwarz.mapsTo hz))
  have hlog_eq : Set.EqOn (fun z ↦ Complex.log (1 - ω z)) (fun z ↦ -q z) (Metric.ball 0 1) := by
    have hlog_deriv : ∀ z ∈ Metric.ball (0 : ℂ) 1,
        HasDerivAt (fun w ↦ Complex.log (1 - ω w)) ((1 - ω z)⁻¹ * (-deriv ω z)) z := by
      intro z hz
      have h1' : HasDerivAt (fun w ↦ 1 - ω w) (-deriv ω z) z := by
        simpa using (hω_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt.const_sub 1
      exact (Complex.hasDerivAt_log (hslit z hz)).comp z h1'
    refine isOpen_ball.eqOn_of_deriv_eq (convex_ball (0 : ℂ) 1).isPreconnected
      (fun z hz ↦ (hlog_deriv z hz).differentiableAt.differentiableWithinAt) hq_diff.neg
      (fun z hz ↦ ?_) (mem_ball_self one_pos) (by simp [hω0, q, hL0])
    have hqd : HasDerivAt (fun w ↦ -q w)
        ((deriv (deriv f) z / deriv f z) / (α : ℂ)) z := by
      have := (hq_deriv z hz).neg
      refine this.congr_deriv ?_
      ring
    rw [(hlog_deriv z hz).deriv, hqd.deriv, (hω_deriv z hz).deriv, h1ω_eq]
    have hexp_ne := Complex.exp_ne_zero (-q z)
    field_simp [hexp_ne, hαc]
  refine Complex.isSubordinate_iff.mpr ⟨ω, hω_schwarz, fun z hz ↦ ?_⟩
  have h1z : 1 - ω z ≠ 0 := h1ω_ne z
  have hpow : (1 - ω z) ^ (α : ℂ) = Complex.exp (Complex.log (1 - ω z) * (α : ℂ)) :=
    Complex.cpow_def_of_ne_zero h1z (α : ℂ)
  rw [Function.comp_apply, hpow, show Complex.log (1 - ω z) = -q z from hlog_eq hz]
  have hexp_arg : -q z * (α : ℂ) = L z := by
    simp only [q, neg_neg]
    field_simp [hαc]
  rw [hexp_arg, hL_exp z hz]

/-- Pointwise lower bound `\eqref{ez}` (`maing.tex:220`): for `f ∈ InClassGAlpha α` and
`z ∈ Metric.ball (0 : ℂ) 1`, `(1 - ‖z‖) ^ α ≤ ‖deriv f z‖`. -/
theorem one_sub_norm_rpow_le_norm_deriv {α : ℝ} {f : ℂ → ℂ} (hf : InClassGAlpha α f)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) : (1 - ‖z‖) ^ α ≤ ‖deriv f z‖ := by
  have hα : 0 < α := hf.alpha_pos
  obtain ⟨ω, hω, heq⟩ := Complex.isSubordinate_iff.mp (isSubordinate_deriv_one_sub_cpow hf)
  rw [heq hz, Function.comp_apply]
  set w : ℂ := ω z
  have hw_le : ‖w‖ ≤ ‖z‖ := hω.norm_le_norm hz
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1w : 1 - w ≠ 0 := fun h ↦ by
    have hre : (1 - w).re = 0 := congrArg Complex.re h
    have hwre : w.re ≤ ‖w‖ := Complex.re_le_norm w
    simp only [Complex.sub_re, Complex.one_re] at hre
    linarith
  have hnorm_ge : 1 - ‖z‖ ≤ ‖1 - w‖ := by
    have htri : ‖(1 : ℂ)‖ ≤ ‖1 - w‖ + ‖w‖ := by
      simpa using norm_add_le (1 - w) w
    simp only [norm_one] at htri
    linarith
  have harg : (1 - w).arg * ((α : ℂ)).im = 0 := by simp
  rw [Complex.norm_cpow_of_ne_zero h1w, Complex.ofReal_re, harg, Real.exp_zero, div_one]
  exact Real.rpow_le_rpow (by linarith) hnorm_ge hα.le

private lemma ascPochhammer_neg_nonpos_of_le_one {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (k : ℕ) : (ascPochhammer ℝ (k + 1)).eval (-α) ≤ 0 := by
  induction k with
  | zero =>
      rw [ascPochhammer_one, Polynomial.eval_X]
      linarith
  | succ k ih =>
      rw [ascPochhammer_succ_eval]
      have hfac : 0 ≤ -α + ((k + 1 : ℕ) : ℝ) := by
        push_cast
        linarith
      exact mul_nonpos_of_nonpos_of_nonneg ih hfac

private lemma one_sub_norm_rpow_le_re_one_sub_cpow {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    (1 - ‖w‖) ^ α ≤ ((1 - w) ^ (α : ℂ)).re := by
  have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have hnorm_ball : ((‖w‖ : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg w)]
    exact hw1
  have hsum_w := Complex.hasSum_one_sub_cpow_neg (-α) hw
  have hsum_r := Complex.hasSum_one_sub_cpow_neg (-α) hnorm_ball
  simp only [Complex.ofReal_neg, neg_neg] at hsum_w hsum_r
  have hre_w : HasSum (fun n : ℕ ↦
      (((ascPochhammer ℝ n).eval (-α) / (n.factorial : ℝ)) * (w ^ n).re))
      ((1 - w) ^ (α : ℂ)).re := by
    have h := Complex.reCLM.hasSum hsum_w
    refine h.congr_fun fun n ↦ ?_
    simp [Complex.reCLM_apply]
  have hre_r : HasSum (fun n : ℕ ↦
      (((ascPochhammer ℝ n).eval (-α) / (n.factorial : ℝ)) * ‖w‖ ^ n))
      (((1 - (‖w‖ : ℂ)) ^ (α : ℂ)).re) := by
    have h := Complex.reCLM.hasSum hsum_r
    refine h.congr_fun fun n ↦ ?_
    simp only [Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, ← Complex.ofReal_pow]
  have hval_r : ((1 - (‖w‖ : ℂ)) ^ (α : ℂ)).re = (1 - ‖w‖) ^ α := by
    have h1w_pos : 0 < 1 - ‖w‖ := by linarith
    rw [show (1 : ℂ) - (‖w‖ : ℂ) = ((1 - ‖w‖ : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow h1w_pos.le, Complex.ofReal_re]
  rw [hval_r] at hre_r
  rw [← hre_r.tsum_eq, ← hre_w.tsum_eq]
  refine hre_r.summable.tsum_le_tsum (fun n ↦ ?_) hre_w.summable
  cases n with
  | zero => simp
  | succ k =>
      have hc : (ascPochhammer ℝ (k + 1)).eval (-α) / ((k + 1).factorial : ℝ) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (ascPochhammer_neg_nonpos_of_le_one hα0 hα1 k)
          (Nat.cast_nonneg _)
      have hre_le : (w ^ (k + 1)).re ≤ ‖w‖ ^ (k + 1) :=
        (Complex.re_le_norm _).trans (norm_pow_le w (k + 1))
      exact mul_le_mul_of_nonpos_left hre_le hc

/-- Pointwise real-part lower bound (`\eqref{ctcg(a)re}`, `maing.tex:402`): for
`f ∈ InClassGAlpha α` with `α ≤ 1` and `z ∈ Metric.ball (0 : ℂ) 1`,
`(1 - ‖z‖) ^ α ≤ (deriv f z).re`. -/
theorem one_sub_norm_rpow_le_re_deriv {α : ℝ} {f : ℂ → ℂ} (hf : InClassGAlpha α f)
    (hα : α ≤ 1) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (1 - ‖z‖) ^ α ≤ (deriv f z).re := by
  have hα0 : 0 < α := hf.alpha_pos
  obtain ⟨ω, hω, heq⟩ := Complex.isSubordinate_iff.mp (isSubordinate_deriv_one_sub_cpow hf)
  rw [heq hz, Function.comp_apply]
  have h1 := one_sub_norm_rpow_le_re_one_sub_cpow hα0 hα (hω.mapsTo hz)
  have h2 : (1 - ‖z‖) ^ α ≤ (1 - ‖ω z‖) ^ α :=
    Real.rpow_le_rpow (by linarith [mem_ball_zero_iff.mp hz])
      (by linarith [hω.norm_le_norm hz]) hα0.le
  exact h2.trans h1

/-- Every `f ∈ InClassGAlpha α` with `α ≤ 1` belongs to the Noshiro–Warschawski class and is
therefore univalent (`Complex.IsSchlicht f`). -/
theorem InClassGAlpha.isSchlicht {α : ℝ} {f : ℂ → ℂ} (hf : InClassGAlpha α f) (hα : α ≤ 1) :
    Complex.IsSchlicht f := by
  refine (Complex.isNoshiroWarschawski_iff_deriv_re_pos.mpr
    ⟨hf.isNormalizedAnalytic, ?_⟩).isSchlicht
  intro z hz
  have hpos : 0 < (1 - ‖z‖) ^ α := Real.rpow_pos_of_pos (by linarith [mem_ball_zero_iff.mp hz]) α
  exact hpos.trans_le (one_sub_norm_rpow_le_re_deriv hf hα hz)

/-- For `f ∈ InClassGAlpha α` with `α ≤ 1`, `dslope f 0 z ≠ 0` on `Metric.ball (0 : ℂ) 1`. -/
theorem InClassGAlpha.dslope_ne_zero {α : ℝ} {f : ℂ → ℂ} (hf : InClassGAlpha α f)
    (hα : α ≤ 1) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) : dslope f 0 z ≠ 0 := by
  have hs := hf.isSchlicht hα
  rcases eq_or_ne z 0 with rfl | hz0
  · simp [dslope_same, hs.deriv_zero]
  · rw [hs.isNormalizedAnalytic.dslope_eq_div hz0]
    refine div_ne_zero (fun hfz ↦ hz0 ?_) hz0
    exact hs.injOn hz (mem_ball_self one_pos) (hfz.trans hs.map_zero.symm)

private lemma intervalIntegral_one_sub_mul_rpow {α r : ℝ} (hα : 0 < α) (hr0 : 0 < r) (hr1 : r < 1) :
    (∫ t in (0 : ℝ)..1, (1 - t * r) ^ α) = (1 - (1 - r) ^ (1 + α)) / ((1 + α) * r) := by
  have hanti : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ -(1 - s * r) ^ (1 + α) / ((1 + α) * r)) ((1 - t * r) ^ α) t := by
    intro t ht
    have hpos : 0 < 1 - t * r := by
      have : t * r ≤ r := mul_le_of_le_one_left hr0.le ht.2
      linarith
    have hlin : HasDerivAt (fun s : ℝ ↦ 1 - s * r) (-r) t := by
      simpa using ((hasDerivAt_id' t).mul_const r).const_sub 1
    have hpow := hlin.rpow_const (Or.inl hpos.ne') (p := 1 + α)
    have hdiv := (hpow.neg).div_const ((1 + α) * r)
    refine hdiv.congr_deriv ?_
    have hden : (1 + α) * r ≠ 0 := mul_ne_zero (by linarith) hr0.ne'
    have hexp : 1 + α - 1 = α := by ring
    rw [hexp]
    field_simp [hden]
  have hint : IntervalIntegrable (fun t : ℝ ↦ (1 - t * r) ^ α) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable_of_Icc zero_le_one ?_
    refine ContinuousOn.rpow_const (by fun_prop) fun t ht ↦ Or.inl ?_
    have : t * r ≤ r := mul_le_of_le_one_left hr0.le ht.2
    linarith
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (fun t ht ↦ (hanti t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ hanti t (Ioo_subset_Icc_self ht)) hint]
  simp only [zero_mul, sub_zero, Real.one_rpow, one_mul]
  ring

/-- Growth lower bound `\eqref{2.11}` (`maing.tex:321`): for `f ∈ InClassGAlpha α` with
`α ≤ 1` and `z ∈ Metric.ball (0 : ℂ) 1`, `(1 - (1 - ‖z‖) ^ (1 + α)) / (1 + α) ≤ ‖f z‖`. -/
theorem norm_ge_of_inClassGAlpha {α : ℝ} {f : ℂ → ℂ} (hf : InClassGAlpha α f) (hα : α ≤ 1)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (1 - (1 - ‖z‖) ^ (1 + α)) / (1 + α) ≤ ‖f z‖ := by
  have hα0 : 0 < α := hf.alpha_pos
  rcases eq_or_ne z 0 with rfl | hz0
  · simp [hf.isNormalizedAnalytic.map_zero]
  · have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hr0 : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, (t : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 := fun t ht ↦ by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left hr0.le ht.2).trans_lt hz1
    have hdiff_seg : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ f ((s : ℂ) * z)) (z * deriv f ((t : ℂ) * z)) t := fun t ht ↦ by
      have hf_at := hf.isNormalizedAnalytic.differentiableOn.differentiableAt
        (isOpen_ball.mem_nhds (hseg t ht))
      have hlin : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * z) z t := by
        simpa using (hasDerivAt_id' t).ofReal_comp.mul_const z
      exact (hf_at.hasDerivAt.comp t hlin).congr_deriv (by ring)
    have hcont_deriv : ContinuousOn (fun t : ℝ ↦ z * deriv f ((t : ℂ) * z)) (Set.Icc 0 1) := by
      have hd1 := (hf.isNormalizedAnalytic.differentiableOn.deriv isOpen_ball).continuousOn
      exact continuousOn_const.mul
        (hd1.comp (Complex.continuous_ofReal.mul continuous_const).continuousOn hseg)
    have hint_c : IntervalIntegrable (fun t : ℝ ↦ deriv f ((t : ℂ) * z)) volume 0 1 := by
      refine ContinuousOn.intervalIntegrable_of_Icc zero_le_one ?_
      have hd1 := (hf.isNormalizedAnalytic.differentiableOn.deriv isOpen_ball).continuousOn
      exact hd1.comp (Complex.continuous_ofReal.mul continuous_const).continuousOn hseg
    have hf_int : f z = z * ∫ t in (0 : ℝ)..1, deriv f ((t : ℂ) * z) := by
      have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
        (fun t ht ↦ (hdiff_seg t ht).continuousAt.continuousWithinAt)
        (fun t ht ↦ hdiff_seg t (Ioo_subset_Icc_self ht))
        (hcont_deriv.intervalIntegrable_of_Icc zero_le_one)
      simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul,
        hf.isNormalizedAnalytic.map_zero, sub_zero] at hsub
      rw [← hsub, intervalIntegral.integral_const_mul]
    have hre_int : (∫ t in (0 : ℝ)..1, (1 - t * ‖z‖) ^ α) ≤
        (∫ t in (0 : ℝ)..1, (deriv f ((t : ℂ) * z)).re) := by
      refine intervalIntegral.integral_mono_on zero_le_one ?_ ?_ fun t ht ↦ ?_
      · refine ContinuousOn.intervalIntegrable_of_Icc zero_le_one ?_
        refine ContinuousOn.rpow_const (by fun_prop) fun t ht ↦ Or.inl ?_
        have : t * ‖z‖ ≤ ‖z‖ := mul_le_of_le_one_left hr0.le ht.2
        linarith
      · exact (Complex.reCLM.continuous.comp_continuousOn
          ((hf.isNormalizedAnalytic.differentiableOn.deriv isOpen_ball).continuousOn.comp
            (Complex.continuous_ofReal.mul continuous_const).continuousOn
            hseg)).intervalIntegrable_of_Icc zero_le_one
      · have hnorm_tz : ‖(t : ℂ) * z‖ = t * ‖z‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
        have hle := one_sub_norm_rpow_le_re_deriv hf hα (hseg t ht)
        rwa [hnorm_tz] at hle
    have hre_eq : (∫ t in (0 : ℝ)..1, (deriv f ((t : ℂ) * z)).re) =
        (∫ t in (0 : ℝ)..1, deriv f ((t : ℂ) * z)).re := by
      simpa using intervalIntegral.intervalIntegral_re hint_c
    have hdslope_re : (1 - (1 - ‖z‖) ^ (1 + α)) / ((1 + α) * ‖z‖) ≤ (f z / z).re := by
      rw [hf_int, mul_div_cancel_left₀ _ hz0, ← hre_eq,
        ← intervalIntegral_one_sub_mul_rpow hα0 hr0 hz1]
      exact hre_int
    have hnorm_div : (f z / z).re ≤ ‖f z‖ / ‖z‖ :=
      (Complex.re_le_norm _).trans (by rw [norm_div])
    calc
      (1 - (1 - ‖z‖) ^ (1 + α)) / (1 + α)
          = ‖z‖ * ((1 - (1 - ‖z‖) ^ (1 + α)) / ((1 + α) * ‖z‖)) := by
              field_simp [hr0.ne']
      _ ≤ ‖z‖ * (‖f z‖ / ‖z‖) := mul_le_mul_of_nonneg_left (hdslope_re.trans hnorm_div) hr0.le
      _ = ‖f z‖ := by field_simp [hr0.ne']

end DerivSubordination

end Papers.arxiv_2406_13328
