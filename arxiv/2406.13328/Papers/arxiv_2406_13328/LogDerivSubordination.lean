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
import Papers.arxiv_2406_13328.SubordinationBounds
import TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected

/-!
# Logarithmic-Derivative Subordination and Radial Bounds for $\mathcal{G}(\alpha)$

Formalization of Lemma 2.2(d) under its exact validity regime
$\alpha \in (0, 1]$, together with the radial bounds `\eqref{2.9}`--`\eqref{2.10}` and an
explicit counterexample showing that `\eqref{lemma2.2a}` fails at $\alpha = 2 > 1$, from
*"Radii for sections of functions convex in one direction"* (`arXiv:2406.13328`).

## Main declarations

- `Papers.arxiv_2406_13328.isSubordinate_logDerivNormalized` (Lemma 2.2(d), `\eqref{lemma2.2a}`)
- `Papers.arxiv_2406_13328.one_add_alpha_mul_one_sub_norm_div_le_re_logDerivNormalized`
  (`\eqref{2.9}`)
- `Papers.arxiv_2406_13328.norm_logDerivNormalized_le` (`\eqref{2.10}`)
- `Papers.arxiv_2406_13328.not_isSubordinate_logDerivNormalized_extremalTwo_two` ($\alpha = 2$
  disproof of `\eqref{lemma2.2a}`)

## Source correspondence

In `maing.tex`:
- Section 2 (`\label{lemma2.2a}`, `maing.tex:113`): `isSubordinate_logDerivNormalized`.
- Section 3.1 (`\eqref{2.8}`--`\eqref{2.10}`, `maing.tex:308-318`):
  `one_add_alpha_mul_one_sub_norm_div_le_re_logDerivNormalized`, `norm_logDerivNormalized_le`.

## Formalization Notes

In `maing.tex` (`arXiv:2406.13328v1`), Lemma 2.2 states
`\eqref{lemma2.2a}` for $f \in \mathcal{G}(\alpha)$ without restricting $\alpha \le 1$. At
$\alpha = 2$, $f_{2,2}(z) = (1 - (1 - z)^3)/3 \in \mathcal{G}(2)$ has
$\Re(z f_{2,2}'(z)/f_{2,2}(z)) < 0$ at $z = 4/5 + i/2 \in \mathbb{D}$, whereas
$\Re(3(1 - w)/(3 - w)) > 0$ for all $|w| < 1$
(`not_isSubordinate_logDerivNormalized_extremalTwo_two`).
-/

public section

open Filter Metric Set Topology
open scoped Real

namespace Papers.arxiv_2406_13328

/-! ### 1. Logarithmic-derivative subordination (Lemma 2.2(d), $0 < \alpha \le 1$) -/

section Lemma22d

private noncomputable def moebiusQ (α : ℝ) (z : ℂ) : ℂ :=
  (1 + (α : ℂ)) * (1 - z) / (1 + (α : ℂ) - z)

private lemma one_add_alpha_sub_moebiusQ_ne_zero {α : ℝ} (hα : 0 < α) {z : ℂ}
    (hz : 1 + (α : ℂ) - z ≠ 0) :
    1 + (α : ℂ) - moebiusQ α z ≠ 0 := by
  have h1α : 1 + (α : ℂ) ≠ 0 := by
    intro h
    have hre : (1 + (α : ℂ)).re = 0 := congrArg Complex.re h
    simp only [Complex.add_re, Complex.one_re, Complex.ofReal_re] at hre
    linarith
  have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
  have hid : 1 + (α : ℂ) - moebiusQ α z = (1 + (α : ℂ)) * (α : ℂ) / (1 + (α : ℂ) - z) := by
    dsimp only [moebiusQ]
    field_simp [hz]
    ring
  rw [hid]
  exact div_ne_zero (mul_ne_zero h1α hαc) hz

private lemma moebiusQ_invol {α : ℝ} (hα : 0 < α) {z : ℂ} (hz : 1 + (α : ℂ) - z ≠ 0) :
    moebiusQ α (moebiusQ α z) = z := by
  have h1α : 1 + (α : ℂ) ≠ 0 := by
    intro h
    have hre : (1 + (α : ℂ)).re = 0 := congrArg Complex.re h
    simp only [Complex.add_re, Complex.one_re, Complex.ofReal_re] at hre
    linarith
  have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
  have h1m : 1 - moebiusQ α z = (α : ℂ) * z / (1 + (α : ℂ) - z) := by
    dsimp only [moebiusQ]
    field_simp [hz]
    ring
  have hden_eq : 1 + (α : ℂ) - moebiusQ α z = (1 + (α : ℂ)) * (α : ℂ) / (1 + (α : ℂ) - z) := by
    dsimp only [moebiusQ]
    field_simp [hz]
    ring
  rw [show moebiusQ α (moebiusQ α z) =
    (1 + (α : ℂ)) * (1 - moebiusQ α z) / (1 + (α : ℂ) - moebiusQ α z) from rfl, h1m, hden_eq]
  field_simp [h1α, hαc, hz]

private lemma injOn_moebiusQ {α : ℝ} (hα : 0 < α) :
    Set.InjOn (moebiusQ α) {z : ℂ | 1 + (α : ℂ) - z ≠ 0} := by
  intro z₁ hz₁ z₂ hz₂ heq
  calc
    z₁ = moebiusQ α (moebiusQ α z₁) := (moebiusQ_invol hα hz₁).symm
    _ = moebiusQ α (moebiusQ α z₂) := by rw [heq]
    _ = z₂ := moebiusQ_invol hα hz₂

private lemma one_add_alpha_sub_ne_zero_of_norm_le_one {α : ℝ} (hα : 0 < α) {w : ℂ}
    (hw : w ∈ Metric.closedBall (0 : ℂ) 1) :
    1 + (α : ℂ) - w ≠ 0 := by
  intro h
  have hre : (1 + (α : ℂ) - w).re = 0 := congrArg Complex.re h
  have hw_re : w.re ≤ 1 := (Complex.re_le_norm w).trans (mem_closedBall_zero_iff.mp hw)
  simp only [Complex.sub_re, Complex.add_re, Complex.one_re, Complex.ofReal_re] at hre
  linarith

private lemma hasDerivAt_moebiusQ {α : ℝ} {z : ℂ} (hz : 1 + (α : ℂ) - z ≠ 0) :
    HasDerivAt (moebiusQ α) (-(1 + (α : ℂ)) * (α : ℂ) / (1 + (α : ℂ) - z) ^ 2) z := by
  have hnum : HasDerivAt (fun w : ℂ ↦ (1 + (α : ℂ)) * (1 - w)) (-(1 + (α : ℂ))) z := by
    simpa using ((hasDerivAt_id' z).const_sub (1 : ℂ)).const_mul (1 + (α : ℂ))
  have hden : HasDerivAt (fun w : ℂ ↦ 1 + (α : ℂ) - w) (-1) z := by
    simpa using (hasDerivAt_id' z).const_sub (1 + (α : ℂ))
  refine (hnum.div hden hz).congr_deriv ?_
  field_simp [hz]
  ring

private lemma boundary_moebiusQ_re_bounds {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {ζ : ℂ} (hζ : ‖ζ‖ = 1) (hζ1 : ζ ≠ 1) :
    0 < (ζ * deriv (moebiusQ α) ζ / moebiusQ α ζ).re ∧
      1 + α / 2 ≤ (moebiusQ α ζ + ζ * deriv (moebiusQ α) ζ / moebiusQ α ζ).re := by
  have hden_ne : 1 + (α : ℂ) - ζ ≠ 0 :=
    one_add_alpha_sub_ne_zero_of_norm_le_one hα0 (mem_closedBall_zero_iff.mpr hζ.le)
  have h1ζ : 1 - ζ ≠ 0 := sub_ne_zero.mpr hζ1.symm
  have h1α : 1 + (α : ℂ) ≠ 0 := by
    intro h
    have hre : (1 + (α : ℂ)).re = 0 := congrArg Complex.re h
    simp only [Complex.add_re, Complex.one_re, Complex.ofReal_re] at hre
    linarith
  have hQ_ne : moebiusQ α ζ ≠ 0 := div_ne_zero (mul_ne_zero h1α h1ζ) hden_ne
  have hdQ : deriv (moebiusQ α) ζ = -(1 + (α : ℂ)) * (α : ℂ) / (1 + (α : ℂ) - ζ) ^ 2 :=
    (hasDerivAt_moebiusQ hden_ne).deriv
  have hnsq_ζ : ζ.re ^ 2 + ζ.im ^ 2 = 1 := by
    rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hζ, one_pow]
  have hnsq_den : Complex.normSq (1 + (α : ℂ) - ζ) =
      (1 + α) ^ 2 + 1 - 2 * (1 + α) * ζ.re := by
    rw [Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.add_re, Complex.one_re, Complex.ofReal_re,
      Complex.sub_im, Complex.add_im, Complex.one_im, Complex.ofReal_im, zero_add, zero_sub]
    linear_combination hnsq_ζ
  have hnsq_den_pos : 0 < Complex.normSq (1 + (α : ℂ) - ζ) := Complex.normSq_pos.mpr hden_ne
  have hnsq_1ζ : Complex.normSq (1 - ζ) = 2 * (1 - ζ.re) := by
    rw [Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub]
    linear_combination hnsq_ζ
  have h1ζ_re_pos : 0 < 1 - ζ.re := by
    have := Complex.normSq_pos.mpr h1ζ
    linarith
  have hsplit : ζ * deriv (moebiusQ α) ζ / moebiusQ α ζ =
      ζ / (1 + (α : ℂ) - ζ) - ζ / (1 - ζ) := by
    rw [hdQ]
    dsimp only [moebiusQ]
    field_simp [hden_ne, h1ζ, h1α]
    ring
  have hre_sub1 : (-ζ / (1 - ζ)).re = 1 / 2 := by
    rw [Complex.div_re]
    simp only [Complex.neg_re, Complex.neg_im, Complex.sub_re, Complex.one_re,
      Complex.sub_im, Complex.one_im, zero_sub]
    rw [hnsq_1ζ, ← add_div]
    have hnum : -ζ.re * (1 - ζ.re) + -ζ.im * (-ζ.im) = 1 - ζ.re := by
      linear_combination hnsq_ζ
    rw [hnum]
    field_simp [h1ζ_re_pos.ne']
  have hre_sub2 : (ζ / (1 - ζ)).re = -(1 / 2 : ℝ) := by
    rw [← neg_neg (ζ / (1 - ζ)), Complex.neg_re, ← neg_div, hre_sub1]
  have hre_term2 : (ζ / (1 + (α : ℂ) - ζ)).re =
      ((1 + α) * ζ.re - 1) / Complex.normSq (1 + (α : ℂ) - ζ) := by
    rw [Complex.div_re]
    simp only [Complex.sub_re, Complex.add_re, Complex.one_re, Complex.ofReal_re,
      Complex.sub_im, Complex.add_im, Complex.one_im, Complex.ofReal_im, zero_add, zero_sub]
    rw [← add_div]
    have hnum : ζ.re * (1 + α - ζ.re) + ζ.im * (-ζ.im) = (1 + α) * ζ.re - 1 := by
      linear_combination -hnsq_ζ
    rw [hnum]
  have hre_logd : (ζ * deriv (moebiusQ α) ζ / moebiusQ α ζ).re =
      α * (2 + α) / (2 * Complex.normSq (1 + (α : ℂ) - ζ)) := by
    rw [hsplit, Complex.sub_re, hre_term2, hre_sub2]
    field_simp [hnsq_den_pos.ne']
    rw [hnsq_den]
    ring
  have hre_Q : (moebiusQ α ζ).re =
      (1 + α) * (2 + α) * (1 - ζ.re) / Complex.normSq (1 + (α : ℂ) - ζ) := by
    dsimp only [moebiusQ]
    have hmul_div : (1 + (α : ℂ)) * (1 - ζ) / (1 + (α : ℂ) - ζ) =
        ((1 + α : ℝ) : ℂ) * ((1 - ζ) / (1 + (α : ℂ) - ζ)) := by
      push_cast; ring
    rw [hmul_div, Complex.re_ofReal_mul, Complex.div_re]
    simp only [Complex.sub_re, Complex.add_re, Complex.one_re, Complex.ofReal_re,
      Complex.sub_im, Complex.add_im, Complex.one_im, Complex.ofReal_im, zero_add, zero_sub]
    rw [← add_div]
    have hnum : (1 - ζ.re) * (1 + α - ζ.re) + (-ζ.im) * (-ζ.im) = (2 + α) * (1 - ζ.re) := by
      linear_combination hnsq_ζ
    rw [hnum]
    ring
  have hlogd_pos : 0 < (ζ * deriv (moebiusQ α) ζ / moebiusQ α ζ).re := by
    rw [hre_logd]
    exact div_pos (by positivity) (by positivity)
  have hdiff_nn : 0 ≤ (moebiusQ α ζ + ζ * deriv (moebiusQ α) ζ / moebiusQ α ζ).re -
      (1 + α / 2) := by
    rw [Complex.add_re, hre_Q, hre_logd]
    have h1α_nn : 0 ≤ 1 - α := sub_nonneg.mpr hα1
    have hid :
        (1 + α) * (2 + α) * (1 - ζ.re) / Complex.normSq (1 + (α : ℂ) - ζ) +
          α * (2 + α) / (2 * Complex.normSq (1 + (α : ℂ) - ζ)) - (1 + α / 2) =
          (2 + α) * α * (1 - α) / (2 * Complex.normSq (1 + (α : ℂ) - ζ)) := by
      field_simp [hnsq_den_pos.ne']
      rw [hnsq_den]
      ring
    rw [hid]
    exact div_nonneg (by positivity) (by positivity)
  exact ⟨hlogd_pos, by linarith⟩

/-- **Lemma 2.2(d)** (`\label{lemma2.2a}`, `maing.tex:113`): for `f ∈ InClassGAlpha α` with
`α ≤ 1`, `Complex.logDerivNormalized f` is subordinate to
`z ↦ (1 + (α : ℂ)) * (1 - z) / (1 + (α : ℂ) - z)` on `Metric.ball (0 : ℂ) 1`
(for `z ≠ 0`, `z * f'(z) / f(z) ≺ (1 + α)(1 - z) / (1 + α - z)`). -/
theorem isSubordinate_logDerivNormalized {α : ℝ} {f : ℂ → ℂ} (hf : InClassGAlpha α f)
    (hα : α ≤ 1) :
    Complex.IsSubordinate (Complex.logDerivNormalized f)
      (fun z ↦ (1 + (α : ℂ)) * (1 - z) / (1 + (α : ℂ) - z)) := by
  have hα0 : 0 < α := hf.alpha_pos
  have h1α : 1 + (α : ℂ) ≠ 0 := by
    intro h
    have hre : (1 + (α : ℂ)).re = 0 := congrArg Complex.re h
    simp only [Complex.add_re, Complex.one_re, Complex.ofReal_re] at hre
    linarith
  have hnorm := hf.isNormalizedAnalytic
  let p : ℂ → ℂ := Complex.logDerivNormalized f
  have hp_diff : DifferentiableOn ℂ p (Metric.ball 0 1) :=
    Complex.differentiableOn_logDerivNormalized isOpen_ball (mem_ball_self one_pos)
      hnorm.differentiableOn fun z hz ↦ hf.dslope_ne_zero hα hz
  have hdsl_mul : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      dslope f 0 z * p z = dslope f 0 z + z * deriv (dslope f 0) z := fun z hz ↦ by
    have hdsl_ne := hf.dslope_ne_zero hα hz
    dsimp only [p]
    rw [Complex.logDerivNormalized_def]
    field_simp [hdsl_ne]
  have hderiv_eq : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z = dslope f 0 z * p z := fun z hz ↦ by
    have hq_diff : DifferentiableOn ℂ (dslope f 0) (Metric.ball 0 1) :=
      hnorm.differentiableOn_dslope
    have heq_f : f = fun w ↦ w * dslope f 0 w := funext hnorm.eq_mul_dslope
    have hmul : HasDerivAt (fun w ↦ w * dslope f 0 w)
        (1 * dslope f 0 z + z * deriv (dslope f 0) z) z :=
      (hasDerivAt_id' z).mul (hq_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    rw [← heq_f] at hmul
    rw [hmul.deriv, one_mul, hdsl_mul z hz]
  have hp_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, p z ≠ 0 := fun z hz ↦ by
    have h := hderiv_eq z hz
    intro hp0
    rw [hp0, mul_zero] at h
    exact hf.deriv_ne_zero hz h
  have hp_ode : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      p z + z * deriv p z / p z = 1 + z * deriv (deriv f) z / deriv f z := fun z hz ↦ by
    have hq_diff : DifferentiableOn ℂ (dslope f 0) (Metric.ball 0 1) :=
      hnorm.differentiableOn_dslope
    have hev : deriv f =ᶠ[𝓝 z] fun w ↦ dslope f 0 w * p w :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) hderiv_eq
    have hq_at := (hq_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have hp_at := (hp_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have hd2 : deriv (deriv f) z = deriv (dslope f 0) z * p z + dslope f 0 z * deriv p z := by
      rw [hev.deriv_eq]
      exact (hq_at.mul hp_at).deriv
    rw [hd2, hderiv_eq z hz]
    have hdsl_ne := hf.dslope_ne_zero hα hz
    have hp_z_ne := hp_ne z hz
    have hsum : dslope f 0 z + z * deriv (dslope f 0) z = dslope f 0 z * p z :=
      (hdsl_mul z hz).symm
    have hnum : dslope f 0 z * p z + z * (deriv (dslope f 0) z * p z + dslope f 0 z * deriv p z) =
        (dslope f 0 z + z * deriv (dslope f 0) z) * p z + dslope f 0 z * z * deriv p z := by
      ring
    rw [show 1 + z * (deriv (dslope f 0) z * p z + dslope f 0 z * deriv p z) /
        (dslope f 0 z * p z) =
        (dslope f 0 z * p z + z * (deriv (dslope f 0) z * p z + dslope f 0 z * deriv p z)) /
          (dslope f 0 z * p z) by field_simp [hdsl_ne, hp_z_ne]]
    rw [hnum, hsum]
    field_simp [hdsl_ne, hp_z_ne]
  have hQ_eq : (fun z ↦ (1 + (α : ℂ)) * (1 - z) / (1 + (α : ℂ) - z)) = moebiusQ α := rfl
  rw [hQ_eq]
  have hQ_diff_big : DifferentiableOn ℂ (moebiusQ α) (Metric.ball 0 (1 + α / 2)) := fun z hz ↦ by
    have hne : 1 + (α : ℂ) - z ≠ 0 := by
      intro h
      have hre : (1 + (α : ℂ) - z).re = 0 := congrArg Complex.re h
      have hzn : z.re ≤ ‖z‖ := Complex.re_le_norm z
      have hlt : ‖z‖ < 1 + α / 2 := mem_ball_zero_iff.mp hz
      simp only [Complex.sub_re, Complex.add_re, Complex.one_re, Complex.ofReal_re] at hre
      linarith
    exact (hasDerivAt_moebiusQ hne).differentiableAt.differentiableWithinAt
  have hQ_inj_big : Set.InjOn (moebiusQ α) (Metric.ball 0 (1 + α / 2)) := by
    refine (injOn_moebiusQ hα0).mono fun z hz ↦ ?_
    intro h
    have hre : (1 + (α : ℂ) - z).re = 0 := congrArg Complex.re h
    have hzn : z.re ≤ ‖z‖ := Complex.re_le_norm z
    have hlt : ‖z‖ < 1 + α / 2 := mem_ball_zero_iff.mp hz
    simp only [Complex.sub_re, Complex.add_re, Complex.one_re, Complex.ofReal_re] at hre
    linarith
  have h1_lt : (1 : ℝ) < 1 + α / 2 := by linarith
  have hQ_diff : DifferentiableOn ℂ (moebiusQ α) (Metric.ball 0 1) :=
    hQ_diff_big.mono (Metric.ball_subset_ball h1_lt.le)
  have hQ_inj : Set.InjOn (moebiusQ α) (Metric.ball 0 1) :=
    hQ_inj_big.mono (Metric.ball_subset_ball h1_lt.le)
  have hQ0 : moebiusQ α 0 = 1 := by
    simp only [moebiusQ, sub_zero, mul_one]
    exact div_self h1α
  refine Complex.isSubordinate_of_injOn hp_diff hQ_diff hQ_inj ?_ ?_
  · change p 0 = moebiusQ α 0
    rw [show p 0 = 1 from Complex.logDerivNormalized_zero f, hQ0]
  · by_contra hsub
    rw [Set.not_subset] at hsub
    obtain ⟨y₁, ⟨z₁, hz₁, rfl⟩, hy₁⟩ := hsub
    let U : Set ℂ := moebiusQ α '' Metric.ball 0 1
    have hU_open : IsOpen U :=
      TauCeti.isOpen_image_of_differentiableOn_of_injOn isOpen_ball hQ_diff hQ_inj
    have hr₁ : ‖z₁‖ < 1 := mem_ball_zero_iff.mp hz₁
    let K : Set ℂ := Metric.closedBall (0 : ℂ) ‖z₁‖ ∩ {z | p z ∉ U}
    have hK_closed : IsClosed K :=
      (hp_diff.mono (Metric.closedBall_subset_ball hr₁)).continuousOn.preimage_isClosed_of_isClosed
        isClosed_closedBall hU_open.isClosed_compl
    have hK_comp : IsCompact K :=
      (isCompact_closedBall (0 : ℂ) ‖z₁‖).of_isClosed_subset hK_closed Set.inter_subset_left
    have hK_ne : K.Nonempty := ⟨z₁, mem_closedBall_zero_iff.mpr le_rfl, hy₁⟩
    obtain ⟨z₀, hz₀K, hz₀_min⟩ := hK_comp.exists_isMinOn hK_ne continuous_norm.continuousOn
    have hz₀_cb : z₀ ∈ Metric.closedBall (0 : ℂ) ‖z₁‖ := hz₀K.1
    have hz₀_notU : p z₀ ∉ U := hz₀K.2
    have hz₀_ball : z₀ ∈ Metric.ball (0 : ℂ) 1 := Metric.closedBall_subset_ball hr₁ hz₀_cb
    have hz₀_ne : z₀ ≠ 0 := by
      rintro rfl
      have h0U : p 0 ∈ U := ⟨0, mem_ball_self one_pos, by
        rw [hQ0]; exact (Complex.logDerivNormalized_zero f).symm⟩
      exact hz₀_notU h0U
    set ρ₀ : ℝ := ‖z₀‖
    have hρ₀_pos : 0 < ρ₀ := norm_pos_iff.mpr hz₀_ne
    have hρ₀_lt : ρ₀ < 1 := mem_ball_zero_iff.mp hz₀_ball
    have hball_U : ∀ z ∈ Metric.ball (0 : ℂ) ρ₀, p z ∈ U := fun z hz ↦ by
      by_contra hnotU
      have hz_cb : z ∈ Metric.closedBall (0 : ℂ) ‖z₁‖ :=
        mem_closedBall_zero_iff.mpr ((mem_ball_zero_iff.mp hz).le.trans
          (mem_closedBall_zero_iff.mp hz₀_cb))
      exact (mem_ball_zero_iff.mp hz).not_ge (hz₀_min ⟨hz_cb, hnotU⟩)
    have hcb_clU : ∀ z ∈ Metric.closedBall (0 : ℂ) ρ₀, p z ∈ closure U := fun z hz ↦ by
      have hz_ball1 : z ∈ Metric.ball (0 : ℂ) 1 := Metric.closedBall_subset_ball hρ₀_lt hz
      have hcont : ContinuousWithinAt p (Metric.ball 0 ρ₀) z :=
        (hp_diff.continuousOn.continuousWithinAt hz_ball1).mono_left
          (nhdsWithin_mono z (Metric.ball_subset_ball hρ₀_lt.le))
      have hz_cl : z ∈ closure (Metric.ball (0 : ℂ) ρ₀) := by
        rw [closure_ball (0 : ℂ) hρ₀_pos.ne', mem_closedBall_zero_iff]
        exact mem_closedBall_zero_iff.mp hz
      have : NeBot (𝓝[Metric.ball 0 ρ₀] z) := mem_closure_iff_nhdsWithin_neBot.mp hz_cl
      exact mem_closure_of_tendsto hcont (eventually_nhdsWithin_of_forall hball_U)
    have hclU_sub : closure U ⊆ moebiusQ α '' Metric.closedBall 0 1 := by
      have hcomp_im : IsCompact (moebiusQ α '' Metric.closedBall 0 1) :=
        (isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn
          (hQ_diff_big.continuousOn.mono (Metric.closedBall_subset_ball h1_lt))
      exact closure_minimal (Set.image_mono Metric.ball_subset_closedBall) hcomp_im.isClosed
    have hcb_ne : ∀ z ∈ Metric.closedBall (0 : ℂ) ρ₀, p z ∈ {u : ℂ | 1 + (α : ℂ) - u ≠ 0} :=
      fun z hz ↦ by
        obtain ⟨w, hw_cb, hqw⟩ := hclU_sub (hcb_clU z hz)
        rw [← hqw]
        exact one_add_alpha_sub_moebiusQ_ne_zero hα0
          (one_add_alpha_sub_ne_zero_of_norm_le_one hα0 hw_cb)
    have hW_open : IsOpen {u : ℂ | 1 + (α : ℂ) - u ≠ 0} := by
      have hc : Continuous (fun u : ℂ ↦ 1 + (α : ℂ) - u) := continuous_const.sub continuous_id
      exact isOpen_ne.preimage hc
    obtain ⟨R, hρ₀_R, hR_lt, hball_ne⟩ : ∃ R : ℝ, ρ₀ < R ∧ R < 1 ∧
        ∀ z ∈ Metric.ball (0 : ℂ) R, p z ∈ {u : ℂ | 1 + (α : ℂ) - u ≠ 0} := by
      let Rmid : ℝ := (ρ₀ + 1) / 2
      have hρ₀_mid : ρ₀ < Rmid := by dsimp [Rmid]; linarith
      have hmid_lt : Rmid < 1 := by dsimp [Rmid]; linarith
      let B : Set ℂ := Metric.closedBall (0 : ℂ) Rmid ∩ {z | ¬ (1 + (α : ℂ) - p z ≠ 0)}
      have hB_closed : IsClosed B := by
        have hcont := (hp_diff.mono (Metric.closedBall_subset_ball hmid_lt)).continuousOn
        exact hcont.preimage_isClosed_of_isClosed isClosed_closedBall hW_open.isClosed_compl
      have hB_comp : IsCompact B :=
        (isCompact_closedBall (0 : ℂ) Rmid).of_isClosed_subset hB_closed Set.inter_subset_left
      by_cases hB_ne : B.Nonempty
      · obtain ⟨w₀, hw₀B, hw₀_min⟩ := hB_comp.exists_isMinOn hB_ne continuous_norm.continuousOn
        have hw₀_gt : ρ₀ < ‖w₀‖ := by
          by_contra hle; push Not at hle
          exact hw₀B.2 (hcb_ne w₀ (mem_closedBall_zero_iff.mpr hle))
        refine ⟨(ρ₀ + ‖w₀‖) / 2, by linarith, by
          have : ‖w₀‖ ≤ Rmid := mem_closedBall_zero_iff.mp hw₀B.1
          linarith, fun z hz ↦ ?_⟩
        by_contra hzW
        have hzm : z ∈ Metric.closedBall (0 : ℂ) Rmid := by
          have : ‖z‖ < (ρ₀ + ‖w₀‖) / 2 := mem_ball_zero_iff.mp hz
          have hw₀_le : ‖w₀‖ ≤ Rmid := mem_closedBall_zero_iff.mp hw₀B.1
          rw [mem_closedBall_zero_iff]; linarith
        have hlt : ‖z‖ < ‖w₀‖ := by
          have : ‖z‖ < (ρ₀ + ‖w₀‖) / 2 := mem_ball_zero_iff.mp hz
          linarith
        exact hlt.not_ge (hw₀_min ⟨hzm, hzW⟩)
      · rw [Set.not_nonempty_iff_eq_empty] at hB_ne
        refine ⟨Rmid, hρ₀_mid, hmid_lt, fun z hz ↦ ?_⟩
        by_contra hzW
        have hmem : z ∈ B := ⟨Metric.ball_subset_closedBall hz, hzW⟩
        rw [hB_ne] at hmem
        exact hmem
    let ω : ℂ → ℂ := moebiusQ α ∘ p
    have hω_diff : DifferentiableOn ℂ ω (Metric.ball 0 R) := fun z hz ↦ by
      have hp_at := (hp_diff.differentiableAt (isOpen_ball.mem_nhds
        (Metric.ball_subset_ball hR_lt.le hz))).hasDerivAt
      have hQ_at := hasDerivAt_moebiusQ (α := α) (hball_ne z hz)
      exact (hQ_at.comp z hp_at).differentiableAt.differentiableWithinAt
    have hω_0 : ω 0 = 0 := by simp [ω, p, moebiusQ]
    have hω_ball : ∀ z ∈ Metric.ball (0 : ℂ) ρ₀, ‖ω z‖ < 1 := fun z hz ↦ by
      obtain ⟨w, hw_b, hqw⟩ := hball_U z hz
      have hw_ne := one_add_alpha_sub_ne_zero_of_norm_le_one hα0
        (Metric.ball_subset_closedBall hw_b)
      have hω_eq : ω z = w := by
        change moebiusQ α (p z) = w
        rw [← hqw, moebiusQ_invol hα0 hw_ne]
      rw [hω_eq]
      exact mem_ball_zero_iff.mp hw_b
    have hω_max : ∀ z ∈ Metric.closedBall (0 : ℂ) ρ₀, ‖ω z‖ ≤ 1 := fun z hz ↦ by
      have hz_ball : z ∈ Metric.ball (0 : ℂ) R := Metric.closedBall_subset_ball hρ₀_R hz
      have hcont : ContinuousWithinAt (fun u ↦ ‖ω u‖) (Metric.ball 0 ρ₀) z :=
        ((hω_diff.continuousOn.continuousWithinAt hz_ball).mono_left
          (nhdsWithin_mono z (Metric.ball_subset_ball hρ₀_R.le))).norm
      have hz_cl : z ∈ closure (Metric.ball (0 : ℂ) ρ₀) := by
        rw [closure_ball (0 : ℂ) hρ₀_pos.ne', mem_closedBall_zero_iff]
        exact mem_closedBall_zero_iff.mp hz
      have : NeBot (𝓝[Metric.ball 0 ρ₀] z) := mem_closure_iff_nhdsWithin_neBot.mp hz_cl
      exact le_of_tendsto hcont
        (eventually_nhdsWithin_of_forall fun u hu ↦ (hω_ball u hu).le)
    obtain ⟨ζ₀, hζ₀_cb, hq_ζ₀⟩ := hclU_sub (hcb_clU z₀ (mem_closedBall_zero_iff.mpr le_rfl))
    have hζ₀_den : 1 + (α : ℂ) - ζ₀ ≠ 0 := one_add_alpha_sub_ne_zero_of_norm_le_one hα0 hζ₀_cb
    have hω_z₀ : ω z₀ = ζ₀ := by
      change moebiusQ α (p z₀) = ζ₀
      rw [← hq_ζ₀, moebiusQ_invol hα0 hζ₀_den]
    have hζ₀_not_ball : ζ₀ ∉ Metric.ball (0 : ℂ) 1 := fun hmem ↦ hz₀_notU ⟨ζ₀, hmem, hq_ζ₀⟩
    have hζ₀_norm : ‖ζ₀‖ = 1 := by
      have hle : ‖ζ₀‖ ≤ 1 := mem_closedBall_zero_iff.mp hζ₀_cb
      have hge : 1 ≤ ‖ζ₀‖ := by simpa [mem_ball_zero_iff] using hζ₀_not_ball
      exact le_antisymm hle hge
    have hζ₀_ne1 : ζ₀ ≠ 1 := by
      rintro rfl
      have h0 : moebiusQ α 1 = 0 := by simp [moebiusQ]
      rw [h0] at hq_ζ₀
      exact hp_ne z₀ hz₀_ball hq_ζ₀.symm
    have hω_z₀_ne : ω z₀ ≠ 0 := by
      rw [hω_z₀]
      exact norm_pos_iff.mp (hζ₀_norm ▸ one_pos)
    obtain ⟨k, hk1, hjack⟩ := Complex.exists_real_ge_one_mul_deriv_eq_of_isMaxOn_norm
      hρ₀_pos hρ₀_R hω_diff hω_0 (mem_sphere_zero_iff_norm.mpr rfl) hω_z₀_ne
      (fun z hz ↦ (hω_max z hz).trans_eq (by rw [hω_z₀, hζ₀_norm]))
    have hp_eq_comp : ∀ z ∈ Metric.ball (0 : ℂ) R, p z = moebiusQ α (ω z) := fun z hz ↦
      (moebiusQ_invol hα0 (hball_ne z hz)).symm
    have hev : p =ᶠ[𝓝 z₀] moebiusQ α ∘ ω :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hρ₀_R)) hp_eq_comp
    have hderiv_p : deriv p z₀ = deriv (moebiusQ α) ζ₀ * deriv ω z₀ := by
      have hQ_at := hasDerivAt_moebiusQ (α := α) hζ₀_den
      have hω_at := (hω_diff.differentiableAt
        (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hρ₀_R))).hasDerivAt
      have hQ_at' : HasDerivAt (moebiusQ α) (deriv (moebiusQ α) (ω z₀)) (ω z₀) := by
        rw [hω_z₀, hQ_at.deriv]
        exact hQ_at
      rw [hev.deriv_eq, (hQ_at'.comp z₀ hω_at).deriv, hω_z₀]
    have hid_expr : p z₀ + z₀ * deriv p z₀ / p z₀ =
        moebiusQ α ζ₀ + (k : ℂ) * (ζ₀ * deriv (moebiusQ α) ζ₀ / moebiusQ α ζ₀) := by
      rw [← hq_ζ₀, hderiv_p]
      have hmul : z₀ * (deriv (moebiusQ α) ζ₀ * deriv ω z₀) =
          (k : ℂ) * (ζ₀ * deriv (moebiusQ α) ζ₀) := by
        calc
          z₀ * (deriv (moebiusQ α) ζ₀ * deriv ω z₀) =
              (z₀ * deriv ω z₀) * deriv (moebiusQ α) ζ₀ := by ring
          _ = ((k : ℂ) * ω z₀) * deriv (moebiusQ α) ζ₀ := by rw [hjack]
          _ = (k : ℂ) * (ζ₀ * deriv (moebiusQ α) ζ₀) := by rw [hω_z₀]; ring
      rw [hmul]
      ring
    obtain ⟨hlogd_pos, hbd⟩ := boundary_moebiusQ_re_bounds hα0 hα hζ₀_norm hζ₀_ne1
    have hre_ge : 1 + α / 2 ≤ (p z₀ + z₀ * deriv p z₀ / p z₀).re := by
      rw [hid_expr, Complex.add_re, Complex.re_ofReal_mul]
      have hmul_le : 1 * (ζ₀ * deriv (moebiusQ α) ζ₀ / moebiusQ α ζ₀).re ≤
          k * (ζ₀ * deriv (moebiusQ α) ζ₀ / moebiusQ α ζ₀).re :=
        mul_le_mul_of_nonneg_right hk1 hlogd_pos.le
      rw [Complex.add_re] at hbd
      linarith
    have hlt := hf.re_one_add_mul_deriv_div_lt hz₀_ball
    rw [← hp_ode z₀ hz₀_ball] at hlt
    linarith

private lemma norm_moebius_frac_le {α : ℝ} (hα : 0 < α) {w z : ℂ} (hw : ‖w‖ ≤ ‖z‖)
    (hz1 : ‖z‖ < 1) :
    ‖(α : ℂ) * w / (1 + (α : ℂ) - w)‖ ≤ α * ‖z‖ / (1 + α - ‖z‖) := by
  have h1αz : 0 < 1 + α - ‖z‖ := by linarith
  have h1αw : 0 < 1 + α - ‖w‖ := by linarith
  have hden_ge : 1 + α - ‖w‖ ≤ ‖1 + (α : ℂ) - w‖ := by
    have h1 : ‖1 + (α : ℂ)‖ = 1 + α := by
      rw [show (1 : ℂ) + (α : ℂ) = ((1 + α : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
        Real.norm_of_nonneg (by linarith)]
    linarith [norm_sub_norm_le (1 + (α : ℂ)) w]
  rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hα.le]
  calc
    α * ‖w‖ / ‖1 + (α : ℂ) - w‖ ≤ α * ‖w‖ / (1 + α - ‖w‖) :=
      div_le_div_of_nonneg_left (mul_nonneg hα.le (norm_nonneg w)) h1αw hden_ge
    _ ≤ α * ‖z‖ / (1 + α - ‖z‖) :=
      div_le_div₀ (mul_nonneg hα.le (norm_nonneg z)) (mul_le_mul_of_nonneg_left hw hα.le)
        h1αz (by linarith)

/-- Radial real-part lower bound `\eqref{2.9}` (`maing.tex:313`): for `f ∈ InClassGAlpha α` with
`α ≤ 1` and `z ∈ Metric.ball (0 : ℂ) 1`,
`(1 + α) * (1 - ‖z‖) / (1 + α - ‖z‖) ≤ (Complex.logDerivNormalized f z).re`. -/
theorem one_add_alpha_mul_one_sub_norm_div_le_re_logDerivNormalized {α : ℝ} {f : ℂ → ℂ}
    (hf : InClassGAlpha α f) (hα : α ≤ 1) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (1 + α) * (1 - ‖z‖) / (1 + α - ‖z‖) ≤ (Complex.logDerivNormalized f z).re := by
  have hα0 : 0 < α := hf.alpha_pos
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  obtain ⟨ω, hω, heq⟩ := Complex.isSubordinate_iff.mp (isSubordinate_logDerivNormalized hf hα)
  rw [heq hz, Function.comp_apply]
  have hden : 1 + (α : ℂ) - ω z ≠ 0 :=
    one_add_alpha_sub_ne_zero_of_norm_le_one hα0
      (Metric.ball_subset_closedBall (hω.mapsTo hz))
  have hsplit : (1 + (α : ℂ)) * (1 - ω z) / (1 + (α : ℂ) - ω z) =
      1 - (α : ℂ) * ω z / (1 + (α : ℂ) - ω z) := by
    field_simp [hden]
    ring
  rw [hsplit, Complex.sub_re, Complex.one_re]
  have hre_le : ((α : ℂ) * ω z / (1 + (α : ℂ) - ω z)).re ≤
      ‖(α : ℂ) * ω z / (1 + (α : ℂ) - ω z)‖ := Complex.re_le_norm _
  have hbd := hre_le.trans (norm_moebius_frac_le hα0 (hω.norm_le_norm hz) hz1)
  have h1αz : 1 + α - ‖z‖ ≠ 0 := by linarith
  have hid : 1 - α * ‖z‖ / (1 + α - ‖z‖) = (1 + α) * (1 - ‖z‖) / (1 + α - ‖z‖) := by
    field_simp [h1αz]
    ring
  linarith

/-- Radial modulus upper bound `\eqref{2.10}` (`maing.tex:317`): for `f ∈ InClassGAlpha α` with
`α ≤ 1` and `z ∈ Metric.ball (0 : ℂ) 1`,
`‖Complex.logDerivNormalized f z‖ ≤ (1 + α - (1 - α) * ‖z‖) / (1 + α - ‖z‖)`. -/
theorem norm_logDerivNormalized_le {α : ℝ} {f : ℂ → ℂ} (hf : InClassGAlpha α f) (hα : α ≤ 1)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖Complex.logDerivNormalized f z‖ ≤ (1 + α - (1 - α) * ‖z‖) / (1 + α - ‖z‖) := by
  have hα0 : 0 < α := hf.alpha_pos
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  obtain ⟨ω, hω, heq⟩ := Complex.isSubordinate_iff.mp (isSubordinate_logDerivNormalized hf hα)
  rw [heq hz, Function.comp_apply]
  have hden : 1 + (α : ℂ) - ω z ≠ 0 :=
    one_add_alpha_sub_ne_zero_of_norm_le_one hα0
      (Metric.ball_subset_closedBall (hω.mapsTo hz))
  have hsplit : (1 + (α : ℂ)) * (1 - ω z) / (1 + (α : ℂ) - ω z) =
      1 - (α : ℂ) * ω z / (1 + (α : ℂ) - ω z) := by
    field_simp [hden]
    ring
  rw [hsplit]
  have htri : ‖1 - (α : ℂ) * ω z / (1 + (α : ℂ) - ω z)‖ ≤
      1 + ‖(α : ℂ) * ω z / (1 + (α : ℂ) - ω z)‖ := by
    simpa using norm_sub_le (1 : ℂ) ((α : ℂ) * ω z / (1 + (α : ℂ) - ω z))
  have hbd := htri.trans (add_le_add le_rfl (norm_moebius_frac_le hα0 (hω.norm_le_norm hz) hz1))
  have h1αz : 1 + α - ‖z‖ ≠ 0 := by linarith
  have hid : 1 + α * ‖z‖ / (1 + α - ‖z‖) = (1 + α - (1 - α) * ‖z‖) / (1 + α - ‖z‖) := by
    field_simp [h1αz]
    ring
  linarith

end Lemma22d

/-! ### 2. Counterexample to Lemma 2.2(d) for $\alpha = 2 > 1$ -/

section CounterexampleAlphaTwo

private lemma extremalTwo_two_eq (z : ℂ) :
    extremalTwo 2 z = z - z ^ 2 + (1 / 3 : ℂ) * z ^ 3 := by
  rw [extremalTwo_apply]
  have hexp : (1 : ℂ) + ((2 : ℝ) : ℂ) = ((3 : ℕ) : ℂ) := by norm_num
  rw [hexp, Complex.cpow_natCast]
  ring

private lemma deriv_extremalTwo_two_eq {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    deriv (extremalTwo 2) z = 1 - 2 * z + z ^ 2 := by
  rw [deriv_extremalTwo (by norm_num : (2 : ℝ) ≠ -1) hz]
  have hexp : ((2 : ℝ) : ℂ) = ((2 : ℕ) : ℂ) := by norm_num
  rw [hexp, Complex.cpow_natCast]
  ring

private lemma re_moebius_two_pos {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    0 < ((1 + (2 : ℂ)) * (1 - w) / (1 + (2 : ℂ) - w)).re := by
  have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have hden : (3 : ℂ) - w ≠ 0 := by
    intro h
    have hre : ((3 : ℂ) - w).re = 0 := congrArg Complex.re h
    have hwn : w.re ≤ ‖w‖ := Complex.re_le_norm w
    simp only [Complex.sub_re, Complex.re_ofNat] at hre
    linarith
  have hnum_re : ((1 - w) / (3 - w)).re =
      ((1 - w.re) * (3 - w.re) + w.im ^ 2) / Complex.normSq (3 - w) := by
    rw [Complex.div_re]
    simp only [Complex.sub_re, Complex.one_re, Complex.re_ofNat, Complex.sub_im,
      Complex.one_im, Complex.im_ofNat, zero_sub]
    rw [← add_div]
    ring_nf
  have hmul : (1 + (2 : ℂ)) * (1 - w) / (1 + (2 : ℂ) - w) =
      ((3 : ℝ) : ℂ) * ((1 - w) / (3 - w)) := by
    push_cast; ring
  rw [hmul, Complex.re_ofReal_mul, hnum_re]
  have hnsq_pos : 0 < Complex.normSq (3 - w) := Complex.normSq_pos.mpr hden
  have hw_abs : w.re < 1 := lt_of_le_of_lt (Complex.re_le_norm w) hw1
  have hpos_num : 0 < (1 - w.re) * (3 - w.re) + w.im ^ 2 := by
    have h1 : 0 < 1 - w.re := by linarith
    have h2 : 0 < 3 - w.re := by linarith
    have h3 : 0 ≤ w.im ^ 2 := sq_nonneg w.im
    positivity
  exact mul_pos (by norm_num) (div_pos hpos_num hnsq_pos)

/-- Disproof of Lemma 2.2(d) (`\eqref{lemma2.2a}`) when `α = 2 > 1`:
`extremalTwo 2 ∈ InClassGAlpha 2`, yet `Complex.logDerivNormalized (extremalTwo 2)` is not
subordinate to `z ↦ (1 + (2 : ℂ)) * (1 - z) / (1 + (2 : ℂ) - z)` on `Metric.ball (0 : ℂ) 1`
(because at `z₀ = 4 / 5 + (1 / 2) * I ∈ Metric.ball 0 1`, `(z₀ * f'(z₀) / f(z₀)).re < 0`,
while the target maps `Metric.ball 0 1` into `{u : ℂ | 0 < u.re}`). -/
theorem not_isSubordinate_logDerivNormalized_extremalTwo_two :
    InClassGAlpha 2 (extremalTwo 2) ∧
      ¬ Complex.IsSubordinate (Complex.logDerivNormalized (extremalTwo 2))
        (fun z ↦ (1 + (2 : ℂ)) * (1 - z) / (1 + (2 : ℂ) - z)) := by
  have hf := inClassGAlpha_extremalTwo (by norm_num : (0 : ℝ) < 2)
  refine ⟨hf, fun hsub ↦ ?_⟩
  let z₀ : ℂ := ((4 / 5 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.I
  have hz₀_re : z₀.re = 4 / 5 := by simp [z₀]
  have hz₀_im : z₀.im = 1 / 2 := by simp [z₀]
  have hz₀ : z₀ ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]
    have hnsq : Complex.normSq z₀ < 1 := by
      rw [Complex.normSq_apply, hz₀_re, hz₀_im]
      norm_num
    rw [Complex.normSq_eq_norm_sq] at hnsq
    nlinarith [norm_nonneg z₀]
  have hz₀_ne : z₀ ≠ 0 := by
    intro h
    have hre : z₀.re = 0 := congrArg Complex.re h
    rw [hz₀_re] at hre
    norm_num at hre
  have hf_z₀ : extremalTwo 2 z₀ ≠ 0 := by
    rw [extremalTwo_two_eq]
    intro h
    have hre : (z₀ - z₀ ^ 2 + (1 / 3 : ℂ) * z₀ ^ 3).re = 0 := congrArg Complex.re h
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, pow_two, pow_three,
      Complex.div_re, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat,
      Complex.normSq_ofNat, Complex.mul_im] at hre
    rw [hz₀_re, hz₀_im] at hre
    norm_num at hre
  have hda : DifferentiableAt ℂ (extremalTwo 2) z₀ :=
    hf.isNormalizedAnalytic.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz₀)
  have hld_eq : Complex.logDerivNormalized (extremalTwo 2) z₀ =
      z₀ * deriv (extremalTwo 2) z₀ / extremalTwo 2 z₀ :=
    Complex.logDerivNormalized_eq_mul_deriv_div hda hf.isNormalizedAnalytic.map_zero hz₀_ne hf_z₀
  have hre_neg : (Complex.logDerivNormalized (extremalTwo 2) z₀).re < 0 := by
    rw [hld_eq, deriv_extremalTwo_two_eq hz₀, extremalTwo_two_eq z₀]
    have hval : z₀ * (1 - 2 * z₀ + z₀ ^ 2) / (z₀ - z₀ ^ 2 + (1 / 3 : ℂ) * z₀ ^ 3) =
        ((-2037 / 14701 : ℝ) : ℂ) + ((-10350 / 14701 : ℝ) : ℂ) * Complex.I := by
      have hdenom : z₀ - z₀ ^ 2 + (1 / 3 : ℂ) * z₀ ^ 3 ≠ 0 := by
        simpa only [extremalTwo_two_eq] using hf_z₀
      rw [div_eq_iff hdenom]
      apply Complex.ext
      · simp only [Complex.mul_re, Complex.sub_re, Complex.add_re, Complex.one_re,
          Complex.re_ofNat, Complex.div_re, Complex.normSq_ofNat, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im, pow_two, pow_three, Complex.mul_im,
          Complex.sub_im, Complex.add_im, Complex.one_im, Complex.im_ofNat]
        rw [hz₀_re, hz₀_im]
        norm_num
      · simp only [Complex.mul_im, Complex.sub_im, Complex.add_im, Complex.one_im,
          Complex.im_ofNat, Complex.div_im, Complex.normSq_ofNat, Complex.ofReal_im,
          Complex.ofReal_re, Complex.I_im, Complex.I_re, pow_two, pow_three, Complex.mul_re,
          Complex.sub_re, Complex.add_re, Complex.one_re, Complex.re_ofNat]
        rw [hz₀_re, hz₀_im]
        norm_num
    rw [hval]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, mul_zero]
    norm_num
  obtain ⟨ω, hω, heq⟩ := Complex.isSubordinate_iff.mp hsub
  have hpos := re_moebius_two_pos (hω.mapsTo hz₀)
  rw [← Function.comp_apply (f := fun z ↦ (1 + (2 : ℂ)) * (1 - z) / (1 + (2 : ℂ) - z)) (g := ω),
    ← heq hz₀] at hpos
  linarith

end CounterexampleAlphaTwo

end Papers.arxiv_2406_13328
