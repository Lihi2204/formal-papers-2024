module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Obradovic, N. Tuneski, "Some
   differential inequalities and criteria for univalency in the unit disk", arXiv:2406.04044,
   https://arxiv.org/abs/2406.04044. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_04044.Preliminaries

import PaperLib.Analysis.Complex.PositiveRealPart
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Differential Inequalities for Carathéodory Functions

Formalizes the three main differential inequality theorems of M. Obradovic and N. Tuneski,
*Some differential inequalities and criteria for univalency in the unit disk* (`arXiv:2406.04044`,
Section 2):

- `Papers.arxiv_2406_04044.re_pos_of_norm_mul_deriv_add_add_sq_sub_two_lt` (Theorem 1):
  if `p` is analytic on `Metric.ball (0 : ℂ) 1` with `p 0 = 1` and
  `‖z * deriv p z + p z + p z ^ 2 - 2‖ < 5 / 2` for all `z ∈ Metric.ball 0 1`, then
  `0 < (p z).re` for all `z ∈ Metric.ball 0 1`.
- `Papers.arxiv_2406_04044.re_pos_of_norm_mul_deriv_add_sub_sq_lt` (Theorem 2):
  if `p` is analytic on `Metric.ball (0 : ℂ) 1` with `p 0 = 1` and
  `‖z * deriv p z + p z - p z ^ 2‖ < 1 / 2` for all `z ∈ Metric.ball 0 1`, then
  `0 < (p z).re` for all `z ∈ Metric.ball 0 1`.
- `Papers.arxiv_2406_04044.re_gt_of_norm_mul_deriv_add_sub_sq_lt` (Theorem 3):
  for `0 ≤ α < 1`, if `p` is analytic on `Metric.ball (0 : ℂ) 1` with `p 0 = 1` and
  `‖z * p'(z) + ((1 + α) / (1 - α)) p(z) - (1 / (1 - α)) p(z)^2 - α / (1 - α)‖ < (1 - α) / 2`
  for all `z ∈ Metric.ball 0 1`, then `α < (p z).re` for all `z ∈ Metric.ball 0 1`.

We also prove `re_gt_of_norm_mul_deriv_add_sub_sq_lt` for all `α < 1` (not only `0 ≤ α`) and
deduce `IsNormalizedCaratheodory` membership corollaries.

## Main declarations

- `Papers.arxiv_2406_04044.re_pos_of_norm_mul_deriv_add_add_sq_sub_two_lt`
- `Papers.arxiv_2406_04044.re_pos_of_norm_mul_deriv_add_sub_sq_lt`
- `Papers.arxiv_2406_04044.re_gt_of_norm_mul_deriv_add_sub_sq_lt`
- `Papers.arxiv_2406_04044.isNormalizedCaratheodory_of_norm_mul_deriv_add_add_sq_sub_two_lt`
- `Papers.arxiv_2406_04044.isNormalizedCaratheodory_of_norm_mul_deriv_add_sub_sq_lt`

## Source correspondence

In `main.tex` (`arXiv:2406.04044`, Section 2):

- Theorem 1:
  `Papers.arxiv_2406_04044.re_pos_of_norm_mul_deriv_add_add_sq_sub_two_lt`
- Theorem 2:
  `Papers.arxiv_2406_04044.re_pos_of_norm_mul_deriv_add_sub_sq_lt`
- Theorem 3:
  `Papers.arxiv_2406_04044.re_gt_of_norm_mul_deriv_add_sub_sq_lt`

## Formalization Notes

None for Theorems 1–3; in Theorem 1's proof we note that `φ(t, k)` is handled on `t ∈ [-1, 1)`
(where `1 - t > 0` since `ω(z₀) ≠ 1` whenever `(p z₀).re = 0`), avoiding division by zero at
`t = 1`.
-/

public section

open Filter Metric Set Topology

namespace Papers.arxiv_2406_04044

private lemma exists_boundary_cayley_jack {p : ℂ → ℂ}
    (hp : DifferentiableOn ℂ p (Metric.ball 0 1)) (hp0 : p 0 = 1)
    (hnot : ∃ z ∈ Metric.ball (0 : ℂ) 1, (p z).re ≤ 0) :
    ∃ (z₀ w : ℂ) (k : ℝ), z₀ ∈ Metric.ball (0 : ℂ) 1 ∧ z₀ ≠ 0 ∧ ‖w‖ = 1 ∧ w ≠ 1 ∧
      1 ≤ k ∧ p z₀ = (1 + w) / (1 - w) ∧
      z₀ * deriv p z₀ = (2 : ℂ) * (k : ℂ) * w / (1 - w) ^ 2 := by
  obtain ⟨z₀, hz₀, hz₀_pos, hre_ball, hre_z₀⟩ :=
    exists_min_norm_re_nonpos_of_not_re_pos hp hp0 hnot
  set r : ℝ := ‖z₀‖
  have hr1 : r < 1 := mem_ball_zero_iff.mp hz₀
  have hz₀_ne : z₀ ≠ 0 := norm_pos_iff.mp hz₀_pos
  have hre_cb : ∀ z ∈ Metric.closedBall (0 : ℂ) r, 0 ≤ (p z).re := fun z hz ↦ by
    have hcont : ContinuousOn (fun u ↦ (p u).re) (Metric.closedBall 0 r) :=
      Complex.continuous_re.comp_continuousOn
        (hp.mono (Metric.closedBall_subset_ball hr1)).continuousOn
    obtain ⟨u, hu_mem, hu_tend⟩ := mem_closure_iff_seq_limit.mp
      ((closure_ball (0 : ℂ) hz₀_pos.ne').symm ▸ hz)
    exact ge_of_tendsto
      ((hcont z hz).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_tend
          (Eventually.of_forall fun n ↦ Metric.ball_subset_closedBall (hu_mem n))))
      (Eventually.of_forall fun n ↦ (hre_ball (u n) (hu_mem n)).le)
  have hshrunk : ∃ R : ℝ, r < R ∧ R < 1 ∧ ∀ z ∈ Metric.ball (0 : ℂ) R, p z + 1 ≠ 0 := by
    let r₁ : ℝ := (r + 1) / 2
    have hr₁ : r < r₁ ∧ r₁ < 1 := by dsimp only [r₁]; constructor <;> linarith
    let S₁ : Set ℂ := {z ∈ Metric.closedBall (0 : ℂ) r₁ | (p z + 1).re ≤ 0}
    by_cases hne : S₁.Nonempty
    · have hp_cont₁ : ContinuousOn (fun z ↦ (p z + 1).re) (Metric.closedBall 0 r₁) :=
        Complex.continuous_re.comp_continuousOn
          ((hp.mono (Metric.closedBall_subset_ball hr₁.2)).add
            (differentiableOn_const 1)).continuousOn
      have hS₁_compact : IsCompact S₁ := (isCompact_closedBall (0 : ℂ) r₁).of_isClosed_subset
        (hp_cont₁.preimage_isClosed_of_isClosed isClosed_closedBall isClosed_Iic) fun _ hz ↦ hz.1
      obtain ⟨w₀, hw₀_S, hw₀_min⟩ := hS₁_compact.exists_isMinOn hne continuous_norm.continuousOn
      have hr_lt_w₀ : r < ‖w₀‖ := by
        by_contra hle; push Not at hle
        have hpos : 0 ≤ (p w₀).re := hre_cb w₀ (mem_closedBall_zero_iff.mpr hle)
        have hbad := hw₀_S.2
        rw [Complex.add_re, Complex.one_re] at hbad
        linarith
      have hw₀_le : ‖w₀‖ ≤ r₁ := mem_closedBall_zero_iff.mp hw₀_S.1
      refine ⟨(r + ‖w₀‖) / 2, by linarith, by linarith, fun z hz h0 ↦ ?_⟩
      have hz_lt : ‖z‖ < ‖w₀‖ := (mem_ball_zero_iff.mp hz).trans (by linarith)
      have hz_S : z ∈ S₁ :=
        ⟨mem_closedBall_zero_iff.mpr (hz_lt.le.trans hw₀_le), by rw [h0, Complex.zero_re]⟩
      exact hz_lt.not_ge (hw₀_min hz_S)
    · refine ⟨r₁, hr₁.1, hr₁.2, fun z hz h0 ↦ hne ⟨z, ?_⟩⟩
      exact ⟨Metric.ball_subset_closedBall hz, by rw [h0, Complex.zero_re]⟩
  obtain ⟨R, hrR, hR1, hden⟩ := hshrunk
  let ω : ℂ → ℂ := fun z ↦ (p z - 1) / (p z + 1)
  have hω_diff : DifferentiableOn ℂ ω (Metric.ball 0 R) :=
    ((hp.mono (Metric.ball_subset_ball hR1.le)).sub (differentiableOn_const 1)).div
      ((hp.mono (Metric.ball_subset_ball hR1.le)).add (differentiableOn_const 1)) hden
  have hω0 : ω 0 = 0 := by simp [ω, hp0]
  have hnorm_diff : ∀ u : ℂ, Complex.normSq (u + 1) - Complex.normSq (u - 1) = 4 * u.re := by
    intro u
    simp only [Complex.normSq_apply, Complex.add_re, Complex.sub_re, Complex.one_re,
      Complex.add_im, Complex.sub_im, Complex.one_im]
    ring
  have hω_le : ∀ z ∈ Metric.closedBall (0 : ℂ) r, ‖ω z‖ ≤ 1 := fun z hz ↦ by
    have hzR : z ∈ Metric.ball (0 : ℂ) R := Metric.closedBall_subset_ball hrR hz
    have hpos : 0 < Complex.normSq (p z + 1) := Complex.normSq_pos.mpr (hden z hzR)
    have hns_le : Complex.normSq (p z - 1) ≤ Complex.normSq (p z + 1) := by
      linarith [hnorm_diff (p z), hre_cb z hz]
    have hns_div : Complex.normSq (ω z) ≤ 1 := by
      dsimp only [ω]; rw [map_div₀]; exact (div_le_one hpos).mpr hns_le
    rw [Complex.normSq_eq_norm_sq] at hns_div
    nlinarith [norm_nonneg (ω z)]
  have hw_norm : ‖ω z₀‖ = 1 := by
    have hz₀R : z₀ ∈ Metric.ball (0 : ℂ) R := mem_ball_zero_iff.mpr hrR
    have hpos : 0 < Complex.normSq (p z₀ + 1) := Complex.normSq_pos.mpr (hden z₀ hz₀R)
    have hns_eq : Complex.normSq (p z₀ - 1) = Complex.normSq (p z₀ + 1) := by
      linarith [hnorm_diff (p z₀), hre_z₀]
    have hns_div : Complex.normSq (ω z₀) = 1 := by
      dsimp only [ω]; rw [map_div₀, hns_eq, div_self hpos.ne']
    rw [Complex.normSq_eq_norm_sq] at hns_div
    nlinarith [norm_nonneg (ω z₀)]
  have hmax : IsMaxOn (fun z ↦ ‖ω z‖) (Metric.closedBall 0 r) z₀ := fun z hz ↦
    (hω_le z hz).trans_eq hw_norm.symm
  have hw_ne : ω z₀ ≠ 0 := norm_pos_iff.mp (by linarith)
  obtain ⟨k, hk1, hk_eq⟩ := Complex.jacks_lemma hz₀_pos hrR hω_diff hω0 rfl hmax hw_ne
  have hden0 : p z₀ + 1 ≠ 0 := hden z₀ (mem_ball_zero_iff.mpr hrR)
  have hw_ne_one : ω z₀ ≠ 1 := fun h1 ↦ by
    have hsub : p z₀ - 1 = p z₀ + 1 := (div_eq_one_iff_eq hden0).mp h1
    have : (-1 : ℂ) = 1 := by linear_combination hsub
    norm_num at this
  have h1w_ne : 1 - ω z₀ ≠ 0 := sub_ne_zero.mpr hw_ne_one.symm
  have hp_eq : p z₀ = (1 + ω z₀) / (1 - ω z₀) := by
    dsimp only [ω]
    field_simp [hden0]
    ring
  have hp_at : HasDerivAt p (deriv p z₀) z₀ :=
    (hp.differentiableAt (isOpen_ball.mem_nhds hz₀)).hasDerivAt
  have hdω : deriv ω z₀ = 2 * deriv p z₀ / (p z₀ + 1) ^ 2 := by
    have hq := (hp_at.sub_const 1).fun_div (hp_at.add_const 1) hden0
    dsimp only [ω]
    rw [hq.deriv]
    ring
  have hmul : z₀ * deriv ω z₀ = (k : ℂ) * ω z₀ := (div_eq_iff hw_ne).mp hk_eq
  have h1p : p z₀ + 1 = 2 / (1 - ω z₀) := by
    rw [hp_eq]; field_simp [h1w_ne]; ring
  have hdp_eq : z₀ * deriv p z₀ = (2 : ℂ) * (k : ℂ) * ω z₀ / (1 - ω z₀) ^ 2 := by
    have hmul' : z₀ * (2 * deriv p z₀ / (p z₀ + 1) ^ 2) = (k : ℂ) * ω z₀ := by
      rwa [← hdω]
    rw [h1p] at hmul'
    have h2 : (2 : ℂ) ≠ 0 := by norm_num
    field_simp [h1w_ne, h2] at hmul' ⊢
    linear_combination hmul'
  exact ⟨z₀, ω z₀, k, hz₀, hz₀_ne, hw_norm, hw_ne_one, hk1, hp_eq, hdp_eq⟩

private lemma cayley_circle_data {w : ℂ} (hw : ‖w‖ = 1) (hw1 : w ≠ 1) :
    let t : ℝ := w.re
    0 < 1 - t ∧ -1 ≤ t ∧ w.re ^ 2 + w.im ^ 2 = 1 ∧
      ‖(1 - w) ^ 2‖ ^ 2 = (2 * (1 - t)) ^ 2 := by
  intro t
  have hns_w : w.re ^ 2 + w.im ^ 2 = 1 := by
    have := Complex.normSq_apply w
    rw [Complex.normSq_eq_norm_sq, hw, one_pow] at this
    nlinarith
  have h1t_pos : 0 < 1 - t := by
    have hre_le : t ≤ 1 := by simpa [t, hw] using Complex.re_le_norm w
    rcases lt_or_eq_of_le hre_le with hlt | heq
    · linarith
    · exfalso
      have him0 : w.im = 0 := by
        rw [show w.re = t from rfl, heq, one_pow] at hns_w
        nlinarith [sq_nonneg w.im]
      exact hw1 (Complex.ext heq him0)
  have ht_ge : -1 ≤ t := by
    have h := Complex.abs_re_le_norm w
    rw [hw] at h
    exact (abs_le.mp h).1
  have hden_sq : ‖(1 - w) ^ 2‖ ^ 2 = (2 * (1 - t)) ^ 2 := by
    rw [norm_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub]
    have h1 : (1 - w.re) * (1 - w.re) + -w.im * -w.im = 2 * (1 - t) := by
      dsimp [t]; linarith
    rw [h1]
  exact ⟨h1t_pos, ht_ge, hns_w, hden_sq⟩

private lemma five_half_sq_le_of_cayley {w : ℂ} {k : ℝ}
    (hw : ‖w‖ = 1) (hw1 : w ≠ 1) (hk : 1 ≤ k) :
    (5 / 2 : ℝ) ≤ ‖2 * w * ((k : ℂ) + 3 - w) / (1 - w) ^ 2‖ := by
  set t : ℝ := w.re
  obtain ⟨h1t_pos, ht_ge, hns_w, hden_sq⟩ := cayley_circle_data hw hw1
  have hnum_sq : ‖(2 : ℂ) * w * ((k : ℂ) + 3 - w)‖ ^ 2 =
      4 * ((k + 3) ^ 2 - 2 * (k + 3) * t + 1) := by
    rw [norm_mul, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num, hw, mul_one, mul_pow,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.re_ofNat,
      Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.im_ofNat]
    dsimp [t]
    nlinarith [hns_w]
  have hdiff_nonneg : 0 ≤ 4 * ((k + 3) ^ 2 - 2 * (k + 3) * t + 1) - 25 * (1 - t) ^ 2 := by
    have h3 : 0 ≤ 4 * (k - 1) * (k + 7 - 2 * t) := by
      have hk7 : 0 ≤ k + 7 - 2 * t := by linarith
      have hk1' : 0 ≤ k - 1 := by linarith
      positivity
    have h43 : 0 ≤ 43 - 25 * t := by linarith
    have h1t : 0 ≤ 1 + t := by linarith
    have hid : 4 * ((k + 3) ^ 2 - 2 * (k + 3) * t + 1) - 25 * (1 - t) ^ 2 =
        4 * (k - 1) * (k + 7 - 2 * t) + (1 + t) * (43 - 25 * t) := by ring
    rw [hid]
    nlinarith
  have h1w_ne : 1 - w ≠ 0 := sub_ne_zero.mpr hw1.symm
  have hden_pos : 0 < ‖(1 - w) ^ 2‖ := norm_pos_iff.mpr (pow_ne_zero 2 h1w_ne)
  rw [norm_div, le_div_iff₀ hden_pos]
  rw [← sq_le_sq₀ (by positivity) (norm_nonneg _), mul_pow, hnum_sq, hden_sq]
  linarith

private lemma half_le_of_cayley {w : ℂ} {k : ℝ}
    (hw : ‖w‖ = 1) (hw1 : w ≠ 1) (hk : 1 ≤ k) :
    (1 / 2 : ℝ) ≤ ‖2 * w * ((k : ℂ) - 1 - w) / (1 - w) ^ 2‖ := by
  set t : ℝ := w.re
  obtain ⟨h1t_pos, ht_ge, hns_w, hden_sq⟩ := cayley_circle_data hw hw1
  have hnum_sq : ‖(2 : ℂ) * w * ((k : ℂ) - 1 - w)‖ ^ 2 =
      4 * ((k - 1) ^ 2 - 2 * (k - 1) * t + 1) := by
    rw [norm_mul, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num, hw, mul_one, mul_pow,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.one_re, Complex.sub_im,
      Complex.ofReal_im, Complex.one_im, sub_zero, zero_sub]
    dsimp [t]
    nlinarith [hns_w]
  have hdiff_nonneg : 0 ≤ 4 * ((k - 1) ^ 2 - 2 * (k - 1) * t + 1) - (1 - t) ^ 2 := by
    have hk1' : 0 ≤ k - 1 := by linarith
    have h1t : 0 ≤ 1 - t := h1t_pos.le
    have ht1 : 0 ≤ 1 + t := by linarith
    rcases le_or_gt t 0 with ht0 | ht0
    · have hid : 4 * ((k - 1) ^ 2 - 2 * (k - 1) * t + 1) - (1 - t) ^ 2 =
          4 * (k - 1) ^ 2 + 8 * (k - 1) * (-t) + (1 + t) * (3 - t) := by ring
      have h3t : 0 ≤ 3 - t := by linarith
      have hnt : 0 ≤ -t := neg_nonneg.mpr ht0
      rw [hid]
      positivity
    · have hid : 4 * ((k - 1) ^ 2 - 2 * (k - 1) * t + 1) - (1 - t) ^ 2 =
          4 * (k - 1 - t) ^ 2 + (1 - t) * (3 + 5 * t) := by ring
      have h35 : 0 ≤ 3 + 5 * t := by linarith
      rw [hid]
      positivity
  have h1w_ne : 1 - w ≠ 0 := sub_ne_zero.mpr hw1.symm
  have hden_pos : 0 < ‖(1 - w) ^ 2‖ := norm_pos_iff.mpr (pow_ne_zero 2 h1w_ne)
  rw [norm_div, le_div_iff₀ hden_pos]
  rw [← sq_le_sq₀ (by positivity) (norm_nonneg _), mul_pow, hnum_sq, hden_sq]
  linarith

/-- **Quadratic differential inequality (`‖z p'(z) + p(z) + p(z)^2 - 2‖ < 5 / 2`).**
Let `p : ℂ → ℂ` be holomorphic on the open unit disc `Metric.ball (0 : ℂ) 1` with `p 0 = 1`.
If `‖z * deriv p z + p z + p z ^ 2 - 2‖ < 5 / 2` for all `z ∈ Metric.ball (0 : ℂ) 1`, then
`0 < (p z).re` for all `z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem re_pos_of_norm_mul_deriv_add_add_sq_sub_two_lt {p : ℂ → ℂ}
    (hp : DifferentiableOn ℂ p (Metric.ball 0 1)) (hp0 : p 0 = 1)
    (hlt : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖z * deriv p z + p z + p z ^ 2 - 2‖ < 5 / 2) :
    ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (p z).re := by
  by_contra hnot
  push Not at hnot
  obtain ⟨z₀, w, k, hz₀, _, hw, hw1, hk1, hp_eq, hdp_eq⟩ := exists_boundary_cayley_jack hp hp0 hnot
  have h1w_ne : 1 - w ≠ 0 := sub_ne_zero.mpr hw1.symm
  have hexpr : z₀ * deriv p z₀ + p z₀ + p z₀ ^ 2 - 2 =
      2 * w * ((k : ℂ) + 3 - w) / (1 - w) ^ 2 := by
    rw [hp_eq, hdp_eq]
    field_simp [h1w_ne]
    ring
  have hge := five_half_sq_le_of_cayley hw hw1 hk1
  rw [← hexpr] at hge
  linarith [hlt z₀ hz₀]

/-- Carathéodory membership criterion via `‖z * deriv p z + p z + p z ^ 2 - 2‖ < 5 / 2`: under
the hypotheses of `re_pos_of_norm_mul_deriv_add_add_sq_sub_two_lt`, `p` belongs to
`Complex.IsNormalizedCaratheodory`. -/
theorem isNormalizedCaratheodory_of_norm_mul_deriv_add_add_sq_sub_two_lt {p : ℂ → ℂ}
    (hp : DifferentiableOn ℂ p (Metric.ball 0 1)) (hp0 : p 0 = 1)
    (hlt : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖z * deriv p z + p z + p z ^ 2 - 2‖ < 5 / 2) :
    Complex.IsNormalizedCaratheodory p :=
  Complex.isNormalizedCaratheodory_iff.mpr
    ⟨Complex.isCaratheodoryOnDisc_iff.mpr
      ⟨hp, fun z hz ↦ (re_pos_of_norm_mul_deriv_add_add_sq_sub_two_lt hp hp0 hlt z hz).le⟩, hp0⟩

/-- **Quadratic differential inequality (`‖z p'(z) + p(z) - p(z)^2‖ < 1 / 2`).**
Let `p : ℂ → ℂ` be holomorphic on the open unit disc `Metric.ball (0 : ℂ) 1` with `p 0 = 1`.
If `‖z * deriv p z + p z - p z ^ 2‖ < 1 / 2` for all `z ∈ Metric.ball (0 : ℂ) 1`, then
`0 < (p z).re` for all `z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem re_pos_of_norm_mul_deriv_add_sub_sq_lt {p : ℂ → ℂ}
    (hp : DifferentiableOn ℂ p (Metric.ball 0 1)) (hp0 : p 0 = 1)
    (hlt : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖z * deriv p z + p z - p z ^ 2‖ < 1 / 2) :
    ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (p z).re := by
  by_contra hnot
  push Not at hnot
  obtain ⟨z₀, w, k, hz₀, _, hw, hw1, hk1, hp_eq, hdp_eq⟩ := exists_boundary_cayley_jack hp hp0 hnot
  have h1w_ne : 1 - w ≠ 0 := sub_ne_zero.mpr hw1.symm
  have hexpr : z₀ * deriv p z₀ + p z₀ - p z₀ ^ 2 =
      2 * w * ((k : ℂ) - 1 - w) / (1 - w) ^ 2 := by
    rw [hp_eq, hdp_eq]
    field_simp [h1w_ne]
    ring
  have hge := half_le_of_cayley hw hw1 hk1
  rw [← hexpr] at hge
  linarith [hlt z₀ hz₀]

/-- Carathéodory membership criterion via `‖z * deriv p z + p z - p z ^ 2‖ < 1 / 2`: under the
hypotheses of `re_pos_of_norm_mul_deriv_add_sub_sq_lt`, `p` belongs to
`Complex.IsNormalizedCaratheodory`. -/
theorem isNormalizedCaratheodory_of_norm_mul_deriv_add_sub_sq_lt {p : ℂ → ℂ}
    (hp : DifferentiableOn ℂ p (Metric.ball 0 1)) (hp0 : p 0 = 1)
    (hlt : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖z * deriv p z + p z - p z ^ 2‖ < 1 / 2) :
    Complex.IsNormalizedCaratheodory p :=
  Complex.isNormalizedCaratheodory_iff.mpr
    ⟨Complex.isCaratheodoryOnDisc_iff.mpr
      ⟨hp, fun z hz ↦ (re_pos_of_norm_mul_deriv_add_sub_sq_lt hp hp0 hlt z hz).le⟩, hp0⟩

/-- **Parameterized quadratic differential inequality (`Re p(z) > α` for `α < 1`).**
Let `p : ℂ → ℂ` be holomorphic on `Metric.ball (0 : ℂ) 1` with `p 0 = 1`, and let `α < 1`. If
`‖z * deriv p z + ((1 + α) / (1 - α)) * p z - (1 / (1 - α)) * p z ^ 2 - α / (1 - α)‖ < (1 - α) / 2`
for all `z ∈ Metric.ball (0 : ℂ) 1`, then `α < (p z).re` for all `z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem re_gt_of_norm_mul_deriv_add_sub_sq_lt {p : ℂ → ℂ} {α : ℝ} (hα1 : α < 1)
    (hp : DifferentiableOn ℂ p (Metric.ball 0 1)) (hp0 : p 0 = 1)
    (hlt : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      ‖z * deriv p z + (((1 + α) / (1 - α) : ℝ) : ℂ) * p z -
        ((1 / (1 - α) : ℝ) : ℂ) * p z ^ 2 - ((α / (1 - α) : ℝ) : ℂ)‖ < (1 - α) / 2) :
    ∀ z ∈ Metric.ball (0 : ℂ) 1, α < (p z).re := by
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hα1
  have h1α_ne : (1 - (α : ℂ)) ≠ 0 := by exact_mod_cast h1α_pos.ne'
  let q : ℂ → ℂ := fun z ↦ (p z - (α : ℂ)) / ((1 - α : ℝ) : ℂ)
  have hq_diff : DifferentiableOn ℂ q (Metric.ball 0 1) :=
    (hp.sub (differentiableOn_const _)).div_const _
  have hq0 : q 0 = 1 := by
    simp only [q, hp0, Complex.ofReal_sub, Complex.ofReal_one]
    exact div_self h1α_ne
  have hq_deriv : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv q z = deriv p z / ((1 - α : ℝ) : ℂ) :=
    fun z hz ↦ by
      have hp_at := (hp.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
      exact ((hp_at.sub_const (α : ℂ)).div_const ((1 - α : ℝ) : ℂ)).deriv
  have hq_lt : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖z * deriv q z + q z - q z ^ 2‖ < 1 / 2 :=
    fun z hz ↦ by
      have hid : z * deriv q z + q z - q z ^ 2 =
          (z * deriv p z + (((1 + α) / (1 - α) : ℝ) : ℂ) * p z -
            ((1 / (1 - α) : ℝ) : ℂ) * p z ^ 2 - ((α / (1 - α) : ℝ) : ℂ)) /
            ((1 - α : ℝ) : ℂ) := by
        rw [hq_deriv z hz]
        dsimp only [q]
        push_cast
        field_simp [h1α_ne]
        ring
      rw [hid, norm_div, Complex.norm_real, Real.norm_of_nonneg h1α_pos.le,
        div_lt_iff₀ h1α_pos]
      simpa [mul_comm, div_eq_mul_inv, mul_assoc] using (hlt z hz).trans_eq (by ring)
  have hq_pos := re_pos_of_norm_mul_deriv_add_sub_sq_lt hq_diff hq0 hq_lt
  intro z hz
  have hz_pos := hq_pos z hz
  dsimp only [q] at hz_pos
  rw [Complex.div_ofReal_re, Complex.sub_re, Complex.ofReal_re,
    div_pos_iff_of_pos_right h1α_pos] at hz_pos
  linarith

end Papers.arxiv_2406_04044
