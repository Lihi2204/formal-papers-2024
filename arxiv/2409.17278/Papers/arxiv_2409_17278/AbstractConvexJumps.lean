module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joan Ponce, Horst R. Thieme, "A
   Kermack--McKendrick type epidemic model with double threshold phenomenon (and a possible
   application to Covid-19)", arXiv:2409.17278 (v1), https://arxiv.org/abs/2409.17278v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_17278.AbstractJumps
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Darboux

/-!
# Behavior at Zero and Convexity-Induced Jump Discontinuities of the Final-Size Curve

This module formalizes the second-order behavior at $0$ and the convexity-induced jump
discontinuity theorems for the abstract final-size curve $z(x) = F(z(x)) + x$ in Joan Ponce and
Horst R. Thieme, *"A Kermack--McKendrick type epidemic model with double threshold phenomenon
(and a possible application to Covid-19)"* (`arXiv:2409.17278v1`), under standard Lean axioms.

## Main declarations

- `contDiffOn_one_Ico_iff_derivWithin`: characterization of $C^1$ regularity on $[0, \delta)$ in
  terms of `DifferentiableOn` and continuity of `derivWithin F (Ici 0)`.
- `behav_zero_printed_false`, `behav_zero_repaired`, `behav_zero_repaired_of_contDiffOn_two`,
  `behav_zero_of_deriv_zero`: genuine-carrier counterexample to the printed nonzero-slope
  quadratic ratio at $0$, repaired general Taylor expansion
  $(z(x) - (1 - F'_+(0))^{-1} x) / x^2 \to \frac{1}{2} (1 - F'_+(0))^{-3} F''_+(0)$, and the
  zero-slope specialization $(z(x) - x) / x^2 \to F''_+(0) / 2$ when $F'_+(0) = 0$.
- `monotoneOn_derivWithin_Ici_of_convexOn`, `continuousOn_derivWithin_Ici_of_convexOn`:
  monotonicity and Darboux-based continuity of $F'_+$ on convex subsets of $[0, \infty)$.
- `sol_jumps_convex_app`, `sol_jumps_convex_sup_eq`, `sol_jumps_convex_app1`: convexity-induced
  blow-up of $z'(x)$ as $x \to x_1^-$ at $x_1 = E(z_1)$ where $F'_+(z_1) = 1$, coincidence of
  $E(z_1)$ with $\sup E([0, z_2])$, and lower bounds $z(x) \ge z_3$ and $z(x) > z_2$ for
  $x > x_1$.

## Source correspondence

- `main.tex`, Subsections `subsec:abs-jumps` and
  `subsec:abs-convexity`: `re:behav-zero`, `re:sol-jumps-convex-app` (`(eq:blow-up-prep)`), the
  unnumbered remark comparing $x_1 = E(z_1)$ with $\sup E([0, z_2])$ (lines 1910--1920), and
  `re:sol-jumps-convex-app1`.

## Formalization Notes

- In `re:behav-zero` (compiled `main.tex`, lines 1753--1776), the printed limit
  $(z(x) - x) / x^2 \to \frac{1}{2} (1 - F(0))^{-3} F''(0)$ and formula
  $z''(x) = (1 - F(x))^{-3} F''(z(x))$ write $F$ instead of $F'$ inside $(1 - F'(z(x)))^{-3}$ and
  subtract $x$ rather than the tangent $(1 - F'(0))^{-1} x$. When $F'(0) \ne 0$, the linear term
  $((1 - F'(0))^{-1} - 1) x$ dominates and $(z(x) - x) / x^2$ diverges, as witnessed on the
  resistance-free Kermack--McKendrick kernel `fixedKernel (1 / 2) 0` in
  `behav_zero_printed_false`. The sharp general expansion is proved in `behav_zero_repaired`, and
  the zero-slope case $F'_+(0) = 0$ (where the printed limit holds since $F(0) = F'_+(0) = 0$) is
  proved in `behav_zero_of_deriv_zero`.
-/

public section

namespace Papers.arxiv_2409_17278

open Filter Set Topology

/-! ### Behavior of the final-size curve at zero -/

private lemma eqOn_derivWithin_Ico_Ici {F : ℝ → ℝ} {δ : ℝ} :
    EqOn (derivWithin F (Ico 0 δ)) (derivWithin F (Ici 0)) (Ico 0 δ) := fun x hx ↦ by
  have hnhds : Ico 0 δ ∈ 𝓝[Ici 0] x :=
    mem_nhdsWithin.mpr ⟨Iio δ, isOpen_Iio, hx.2, fun u hu ↦ ⟨hu.2, hu.1⟩⟩
  by_cases hd : DifferentiableWithinAt ℝ F (Ico 0 δ) x
  · exact ((hd.hasDerivWithinAt.mono_of_mem_nhdsWithin hnhds).derivWithin
      (uniqueDiffOn_Ici 0 x hx.1)).symm
  · have hd' : ¬ DifferentiableWithinAt ℝ F (Ici 0) x := fun h ↦ hd (h.mono Ico_subset_Ici_self)
    rw [derivWithin_zero_of_not_differentiableWithinAt hd,
      derivWithin_zero_of_not_differentiableWithinAt hd']

/-- A function $F$ is $C^1$ on $[0, \delta)$ if and only if $F$ is differentiable on $[0, \delta)$
and its right-hand derivative `derivWithin F (Ici 0)` is continuous on $[0, \delta)$. -/
theorem contDiffOn_one_Ico_iff_derivWithin {F : ℝ → ℝ} {δ : ℝ} :
    ContDiffOn ℝ 1 F (Ico 0 δ) ↔
      DifferentiableOn ℝ F (Ico 0 δ) ∧ ContinuousOn (derivWithin F (Ici 0)) (Ico 0 δ) := by
  rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ico 0 δ)]
  exact and_congr_right' (continuousOn_congr eqOn_derivWithin_Ico_Ici)

private lemma tendsto_quadratic_of_hasDerivWithinAt_deriv {z z' : ℝ → ℝ} {δ₁ a c : ℝ}
    (hδ₁ : 0 < δ₁) (hz0 : z 0 = 0) (hz_cont : ContinuousOn z (Ico 0 δ₁))
    (hz_deriv : ∀ t ∈ Ico 0 δ₁, HasDerivWithinAt z (z' t) (Ici 0) t)
    (ha : z' 0 = a) (hz'' : HasDerivWithinAt z' c (Ici 0) 0) :
    Tendsto (fun x ↦ (z x - a * x) / x ^ 2) (𝓝[>] 0) (𝓝 ((1 / 2 : ℝ) * c)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hslope : Tendsto (slope z' 0) (𝓝[>] 0) (𝓝 c) :=
    (hasDerivWithinAt_iff_tendsto_slope.mp hz'').mono_left
      (nhdsWithin_mono 0 fun t (ht : 0 < t) ↦ ⟨ht.le, ht.ne'⟩)
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), c - ε < slope z' 0 t ∧ slope z' 0 t < c + ε :=
    hslope.eventually (Ioo_mem_nhds (by linarith) (by linarith))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨r₀, hr₀, hball⟩ := hev
  set r := min r₀ (δ₁ / 2)
  have hr_pos : 0 < r := lt_min hr₀ (half_pos hδ₁)
  have hr_lt : r < δ₁ := (min_le_right _ _).trans_lt (half_lt_self hδ₁)
  filter_upwards [Ioo_mem_nhdsGT hr_pos] with x hx
  have hx_lt_δ₁ : x < δ₁ := hx.2.trans hr_lt
  have hIcc_sub : Icc 0 x ⊆ Ico 0 δ₁ := fun t ht ↦ ⟨ht.1, ht.2.trans_lt hx_lt_δ₁⟩
  have hbd : ∀ t ∈ Ioo 0 x, (c - ε) * t < z' t - a ∧ z' t - a < (c + ε) * t := fun t ht ↦ by
    have ht_dist : dist t 0 < r₀ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]
      exact (ht.2.trans hx.2).trans_le (min_le_left _ _)
    have hsl := hball ht_dist ht.1
    rw [slope_def_field, sub_zero, ha] at hsl
    exact ⟨(lt_div_iff₀ ht.1).mp hsl.1, (div_lt_iff₀ ht.1).mp hsl.2⟩
  have hlow : (c - ε) * (x ^ 2 / 2) ≤ z x - a * x := by
    set φ₁ : ℝ → ℝ := fun t ↦ z t - a * t - (c - ε) * (t ^ 2 / 2)
    have hφ₁_cont : ContinuousOn φ₁ (Icc 0 x) :=
      ((hz_cont.mono hIcc_sub).sub (continuousOn_const.mul continuousOn_id)).sub
        (continuousOn_const.mul ((continuousOn_pow 2).div_const 2))
    have hφ₁_hd : ∀ t ∈ Ioo 0 x, HasDerivAt φ₁ (z' t - a - (c - ε) * t) t := fun t ht ↦ by
      have hzt := (hz_deriv t ⟨ht.1.le, ht.2.trans hx_lt_δ₁⟩).hasDerivAt (Ici_mem_nhds ht.1)
      have hqt : HasDerivAt (fun u : ℝ ↦ (c - ε) * (u ^ 2 / 2)) ((c - ε) * t) t := by
        convert ((hasDerivAt_pow 2 t).div_const (2 : ℝ)).const_mul (c - ε) using 1
        ring
      have hat : HasDerivAt (fun u : ℝ ↦ a * u) a t := by
        simpa using (hasDerivAt_id t).const_mul a
      exact (hzt.sub hat).sub hqt
    have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 x) hφ₁_cont
      (by rw [interior_Icc]; exact fun t ht ↦ (hφ₁_hd t ht).differentiableAt.differentiableWithinAt)
      (by rw [interior_Icc]; intro t ht; rw [(hφ₁_hd t ht).deriv]; linarith [(hbd t ht).1])
    have h0x : φ₁ 0 ≤ φ₁ x := hmono ⟨le_rfl, hx.1.le⟩ ⟨hx.1.le, le_rfl⟩ hx.1.le
    dsimp only [φ₁] at h0x
    rw [hz0] at h0x
    linarith
  have hhigh : z x - a * x ≤ (c + ε) * (x ^ 2 / 2) := by
    set φ₂ : ℝ → ℝ := fun t ↦ (c + ε) * (t ^ 2 / 2) - (z t - a * t)
    have hφ₂_cont : ContinuousOn φ₂ (Icc 0 x) :=
      (continuousOn_const.mul ((continuousOn_pow 2).div_const 2)).sub
        ((hz_cont.mono hIcc_sub).sub (continuousOn_const.mul continuousOn_id))
    have hφ₂_hd : ∀ t ∈ Ioo 0 x, HasDerivAt φ₂ ((c + ε) * t - (z' t - a)) t := fun t ht ↦ by
      have hzt := (hz_deriv t ⟨ht.1.le, ht.2.trans hx_lt_δ₁⟩).hasDerivAt (Ici_mem_nhds ht.1)
      have hqt : HasDerivAt (fun u : ℝ ↦ (c + ε) * (u ^ 2 / 2)) ((c + ε) * t) t := by
        convert ((hasDerivAt_pow 2 t).div_const (2 : ℝ)).const_mul (c + ε) using 1
        ring
      have hat : HasDerivAt (fun u : ℝ ↦ a * u) a t := by
        simpa using (hasDerivAt_id t).const_mul a
      exact hqt.sub (hzt.sub hat)
    have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 x) hφ₂_cont
      (by rw [interior_Icc]; exact fun t ht ↦ (hφ₂_hd t ht).differentiableAt.differentiableWithinAt)
      (by rw [interior_Icc]; intro t ht; rw [(hφ₂_hd t ht).deriv]; linarith [(hbd t ht).2])
    have h0x : φ₂ 0 ≤ φ₂ x := hmono ⟨le_rfl, hx.1.le⟩ ⟨hx.1.le, le_rfl⟩ hx.1.le
    dsimp only [φ₂] at h0x
    rw [hz0] at h0x
    linarith
  have hx2 : 0 < x ^ 2 := sq_pos_of_pos hx.1
  have hdiv_low : (c - ε) / 2 ≤ (z x - a * x) / x ^ 2 := by
    rw [le_div_iff₀ hx2]; linarith
  have hdiv_high : (z x - a * x) / x ^ 2 ≤ (c + ε) / 2 := by
    rw [div_le_iff₀ hx2]; linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Genuine-carrier counterexample to the printed quadratic ratio at $0$ when $F'(0) \ne 0$: the
smooth resistance-free Kermack--McKendrick kernel $G(y) = \frac{1}{2} f(y)$, which agrees with
`fixedKernel (1 / 2) 0` on $[0, \infty)$, satisfies all standing and $C^2$ regularity hypotheses
with $G'(0) = \frac{1}{2} < 1$ and $G''(0) = -\frac{1}{2}$, yet $(z(x) - x) / x^2 \to +\infty$ as
$x \to 0^+$ rather than converging to $\frac{1}{2} (1 - F(0))^{-3} F''(0)$ or any real limit. -/
theorem behav_zero_printed_false :
    let F := fixedKernel (1 / 2) 0
    let G : ℝ → ℝ := fun y ↦ (1 / 2 : ℝ) * skellam y
    EqOn G F (Ici 0) ∧
      EqOn (finalSizeCurve G) (finalSizeCurve F) (Ici 0) ∧
      ContinuousOn G (Ici 0) ∧
      MonotoneOn G (Ici 0) ∧
      BddAbove (G '' Ici 0) ∧
      G 0 = 0 ∧
      ContDiff ℝ 2 G ∧
      deriv G 0 = 1 / 2 ∧
      deriv G 0 < 1 ∧
      DifferentiableAt ℝ (deriv G) 0 ∧
      deriv (deriv G) 0 = -1 / 2 ∧
      Tendsto (fun x ↦ (finalSizeCurve F x - x) / x ^ 2) (𝓝[>] 0) atTop ∧
      (∀ L : ℝ, ¬ Tendsto (fun x ↦ (finalSizeCurve F x - x) / x ^ 2) (𝓝[>] 0) (𝓝 L)) ∧
      ¬ Tendsto (fun x ↦ (finalSizeCurve F x - x) / x ^ 2) (𝓝[>] 0)
          (𝓝 ((1 / 2 : ℝ) * (1 - F 0)⁻¹ ^ 3 * (-1 / 2))) ∧
      ¬ Tendsto (fun x ↦ (finalSizeCurve G x - x) / x ^ 2) (𝓝[>] 0)
          (𝓝 ((1 / 2 : ℝ) * (1 - G 0)⁻¹ ^ 3 * deriv (deriv G) 0)) := by
  intro F G
  have hGF : EqOn G F (Ici 0) := fun y (hy : 0 ≤ y) ↦ by
    dsimp only [G, F]
    rw [fixedKernel_apply, sub_zero, posPart_of_nonneg hy]
  have hG_cont : ContinuousOn G (Ici 0) :=
    (continuous_const.mul continuous_skellam).continuousOn
  have hG_mono : MonotoneOn G (Ici 0) := fun _ _ _ _ hle ↦
    mul_le_mul_of_nonneg_left (skellam_mono hle) (by norm_num)
  have hG_bdd : BddAbove (G '' Ici 0) := ⟨1 / 2, by
    rintro _ ⟨y, _, rfl⟩
    exact mul_le_of_le_one_right (by norm_num) (skellam_le_one y)⟩
  have hG0 : G 0 = 0 := by simp [G]
  have hiter_eq : ∀ n, EqOn (finalSizeIter G n) (finalSizeIter F n) (Ici 0) := fun n ↦ by
    induction n with
    | zero => intro x _; simp
    | succ k ih =>
      intro x hx
      rw [finalSizeIter_succ, finalSizeIter_succ, ← ih hx]
      have hnn := finalSizeIter_nonneg hG_mono hG0 k hx
      rw [hGF hnn]
  have hz_eq : EqOn (finalSizeCurve G) (finalSizeCurve F) (Ici 0) := fun x hx ↦ by
    rw [finalSizeCurve_apply, finalSizeCurve_apply]
    simp_rw [hiter_eq _ hx]
  have hG_c2 : ContDiff ℝ 2 G := by
    have hG_def : G = fun y ↦ (1 / 2 : ℝ) * (1 - Real.exp (-y)) := by
      ext y; simp [G, skellam_apply]
    rw [hG_def]
    fun_prop
  have hG_hd : ∀ y, HasDerivAt G ((1 / 2 : ℝ) * Real.exp (-y)) y := fun y ↦
    (hasDerivAt_skellam y).const_mul (1 / 2 : ℝ)
  have hG'_eq : deriv G = fun y ↦ (1 / 2 : ℝ) * Real.exp (-y) :=
    funext fun y ↦ (hG_hd y).deriv
  have hG'0 : deriv G 0 = 1 / 2 := by simp [hG'_eq]
  have hG''_hd : HasDerivAt (deriv G) (-1 / 2 : ℝ) 0 := by
    rw [hG'_eq]
    convert ((Real.hasDerivAt_exp (-0)).comp (0 : ℝ) (hasDerivAt_neg 0)).const_mul
      (1 / 2 : ℝ) using 1
    · rfl
    · rw [neg_zero, Real.exp_zero]; ring
  have hG_dw : ∀ y ∈ Ici (0 : ℝ), derivWithin G (Ici 0) y = (1 / 2 : ℝ) * Real.exp (-y) :=
    fun y hy ↦ ((hG_hd y).hasDerivWithinAt).derivWithin (uniqueDiffOn_Ici 0 y hy)
  have hG_lt1 : ∀ y ∈ Ici (0 : ℝ), derivWithin G (Ici 0) y < 1 := fun y (hy : 0 ≤ y) ↦ by
    rw [hG_dw y hy]
    have hexp : Real.exp (-y) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hy)
    linarith
  have hno := sol_nojumps_app hG_cont hG_mono hG_bdd hG0
    (fun y _ ↦ (hG_hd y).differentiableAt.differentiableWithinAt) hG_lt1
  have hzG_hdw0 : HasDerivWithinAt (finalSizeCurve G) 2 (Ici 0) 0 := by
    have h0 := (hno.2.2.2.2.1 0 le_rfl).1
    have hE0 : derivWithin (excessMap G) (Ici 0) 0 = 1 / 2 := by
      have hEd : HasDerivWithinAt (excessMap G) (1 - (1 / 2 : ℝ) * Real.exp (-0)) (Ici 0) 0 := by
        rw [excessMap_def]
        exact (hasDerivWithinAt_id 0 (Ici 0)).sub (hG_hd 0).hasDerivWithinAt
      have hEq := hEd.derivWithin (uniqueDiffOn_Ici 0 0 le_rfl)
      norm_num at hEq
      exact hEq
    rwa [finalSizeCurve_zero hG0, hE0, show ((1 / 2 : ℝ)⁻¹ : ℝ) = 2 by norm_num] at h0
  have hzG_slope : Tendsto (fun x ↦ (finalSizeCurve G x - x) / x) (𝓝[>] 0) (𝓝 1) := by
    have hsl : Tendsto (slope (finalSizeCurve G) 0) (𝓝[>] 0) (𝓝 2) :=
      (hasDerivWithinAt_iff_tendsto_slope.mp hzG_hdw0).mono_left
        (nhdsWithin_mono 0 fun x (hx : 0 < x) ↦ ⟨hx.le, hx.ne'⟩)
    have hsl' : Tendsto (fun x ↦ finalSizeCurve G x / x - 1) (𝓝[>] 0) (𝓝 (2 - 1)) := by
      refine (hsl.sub tendsto_const_nhds).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x _
      simp [slope_def_field, finalSizeCurve_zero hG0]
    norm_num at hsl'
    refine hsl'.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    field_simp
  have hdiv_G : Tendsto (fun x ↦ (finalSizeCurve G x - x) / x ^ 2) (𝓝[>] 0) atTop := by
    refine (Filter.Tendsto.pos_mul_atTop (by norm_num : (0 : ℝ) < 1) hzG_slope
      tendsto_inv_nhdsGT_zero).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    field_simp
  have hdiv_F : Tendsto (fun x ↦ (finalSizeCurve F x - x) / x ^ 2) (𝓝[>] 0) atTop := by
    refine hdiv_G.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    rw [hz_eq hx.le]
  have hnot_L : ∀ L : ℝ,
      ¬ Tendsto (fun x ↦ (finalSizeCurve F x - x) / x ^ 2) (𝓝[>] 0) (𝓝 L) :=
    fun L hL ↦ not_tendsto_nhds_of_tendsto_atTop hdiv_F L hL
  have hnot_G : ¬ Tendsto (fun x ↦ (finalSizeCurve G x - x) / x ^ 2) (𝓝[>] 0)
      (𝓝 ((1 / 2 : ℝ) * (1 - G 0)⁻¹ ^ 3 * deriv (deriv G) 0)) :=
    fun hL ↦ not_tendsto_nhds_of_tendsto_atTop hdiv_G _ hL
  exact ⟨hGF, hz_eq, hG_cont, hG_mono, hG_bdd, hG0, hG_c2, hG'0, by linarith,
    hG''_hd.differentiableAt, hG''_hd.deriv, hdiv_F, hnot_L, hnot_L _, hnot_G⟩

/-- Repaired second-order behavior of the final-size curve $z$ at $0$: if $F$ is $C^1$ on
$[0, \delta)$ with $F'_+(0) < 1$ and $F'_+$ has right-hand derivative $f''$ at $0$, then $z$ is
$C^1$ on $[0, \delta_1)$ for some $\delta_1 > 0$ with $z'_+(x) = (1 - F'_+(z(x)))^{-1}$, $z'_+$
has right-hand derivative $(1 - F'_+(0))^{-3} f''$ at $0$, and
$(z(x) - (1 - F'_+(0))^{-1} x) / x^2 \to \frac{1}{2} (1 - F'_+(0))^{-3} f''$ as $x \to 0^+$. -/
theorem behav_zero_repaired {F : ℝ → ℝ} (hF_cont : ContinuousOn F (Ici 0))
    (hF_mono : MonotoneOn F (Ici 0)) (hF_bdd : BddAbove (F '' Ici 0)) (hF0 : F 0 = 0)
    {δ f'' : ℝ} (hδ : 0 < δ) (hF_c1 : ContDiffOn ℝ 1 F (Ico 0 δ))
    (hF'0 : derivWithin F (Ici 0) 0 < 1)
    (hF''0 : HasDerivWithinAt (derivWithin F (Ici 0)) f'' (Ici 0) 0) :
    (∃ δ₁ > 0, ContDiffOn ℝ 1 (finalSizeCurve F) (Ico 0 δ₁) ∧
      ∀ x ∈ Ico 0 δ₁, HasDerivWithinAt (finalSizeCurve F)
        ((1 - derivWithin F (Ici 0) (finalSizeCurve F x))⁻¹) (Ici 0) x) ∧
    HasDerivWithinAt (derivWithin (finalSizeCurve F) (Ici 0))
      ((1 - derivWithin F (Ici 0) 0)⁻¹ ^ 3 * f'') (Ici 0) 0 ∧
    Tendsto (fun x ↦
        (finalSizeCurve F x - (1 - derivWithin F (Ici 0) 0)⁻¹ * x) / x ^ 2)
      (𝓝[>] 0) (𝓝 ((1 / 2 : ℝ) * (1 - derivWithin F (Ici 0) 0)⁻¹ ^ 3 * f'')) := by
  obtain ⟨hF_diff_δ, hg_cont⟩ := contDiffOn_one_Ico_iff_derivWithin.mp hF_c1
  set g := derivWithin F (Ici 0)
  set z := finalSizeCurve F
  have hg_ev : ∀ᶠ y in 𝓝[Ico 0 δ] 0, g y < 1 :=
    (hg_cont 0 ⟨le_rfl, hδ⟩).eventually (Iio_mem_nhds hF'0)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hg_ev
  obtain ⟨r, hr, hball⟩ := hg_ev
  set b := min r (δ / 2)
  have hb_pos : 0 < b := lt_min hr (half_pos hδ)
  have hb_lt_δ : b < δ := (min_le_right _ _).trans_lt (half_lt_self hδ)
  have hg_lt_b : ∀ y ∈ Ico 0 b, g y < 1 := fun y hy ↦ by
    apply hball _ ⟨hy.1, hy.2.trans hb_lt_δ⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hy.1]
    exact hy.2.trans_le (min_le_left _ _)
  have hF_diff_b : DifferentiableOn ℝ F (Ico 0 b) :=
    hF_diff_δ.mono (Ico_subset_Ico_right hb_lt_δ.le)
  set δ₁ := excessMap F b
  obtain ⟨hδ₁, hz_cont_Icc, _, hz_lt_b⟩ :=
    continuousOn_finalSizeCurve_Icc_excessMap hF_cont hF_mono hF_bdd hF0 hb_pos hF_diff_b hg_lt_b
  have hz_hdw : ∀ x ∈ Ico 0 δ₁, HasDerivWithinAt z ((1 - g (z x))⁻¹) (Ici 0) x :=
    fun x hx ↦ hasDerivWithinAt_finalSizeCurve_Ico hF_cont hF_mono hF_bdd hF0 hb_pos
      hF_diff_b hg_lt_b hx
  have hz'_eq : ∀ x ∈ Ico 0 δ₁, derivWithin z (Ici 0) x = (1 - g (z x))⁻¹ :=
    fun x hx ↦ (hz_hdw x hx).derivWithin (uniqueDiffOn_Ici 0 x hx.1)
  have hz_diff_δ₁ : DifferentiableOn ℝ z (Ico 0 δ₁) :=
    fun x hx ↦ (hz_hdw x hx).differentiableWithinAt.mono Ico_subset_Ici_self
  have hz_maps : MapsTo z (Ico 0 δ₁) (Ico 0 δ) := fun x hx ↦
    ⟨finalSizeCurve_nonneg hF_mono hF_bdd hF0 hx.1, (hz_lt_b x hx).trans hb_lt_δ⟩
  have hz'_cont : ContinuousOn (derivWithin z (Ici 0)) (Ico 0 δ₁) := by
    refine ContinuousOn.congr ?_ hz'_eq
    exact (continuousOn_const.sub (hg_cont.comp (hz_cont_Icc.mono Ico_subset_Icc_self)
      hz_maps)).inv₀ fun x hx ↦ sub_ne_zero.mpr (hg_lt_b (z x)
        ⟨finalSizeCurve_nonneg hF_mono hF_bdd hF0 hx.1, hz_lt_b x hx⟩).ne'
  have hz_c1 : ContDiffOn ℝ 1 z (Ico 0 δ₁) :=
    contDiffOn_one_Ico_iff_derivWithin.mpr ⟨hz_diff_δ₁, hz'_cont⟩
  have hz0 : z 0 = 0 := finalSizeCurve_zero hF0
  have hz0_hdw : HasDerivWithinAt z ((1 - g 0)⁻¹) (Ici 0) 0 := by
    simpa [hz0] using hz_hdw 0 ⟨le_rfl, hδ₁⟩
  have h1g0_ne : 1 - g 0 ≠ 0 := sub_ne_zero.mpr hF'0.ne'
  have hz''_formula : HasDerivWithinAt (fun x ↦ (1 - g (z x))⁻¹)
      ((1 - g 0)⁻¹ ^ 3 * f'') (Ici 0) 0 := by
    have hcomp : HasDerivWithinAt (fun x ↦ g (z x)) (f'' * (1 - g 0)⁻¹) (Ici 0) 0 := by
      have hg0 : HasDerivWithinAt g f'' (Ici 0) (z 0) := by rwa [hz0]
      exact hg0.comp 0 hz0_hdw fun x hx ↦ finalSizeCurve_nonneg hF_mono hF_bdd hF0 hx
    have hsub : HasDerivWithinAt (fun x ↦ 1 - g (z x)) (-(f'' * (1 - g 0)⁻¹)) (Ici 0) 0 :=
      hcomp.const_sub 1
    have hinv := hsub.inv (by rwa [hz0])
    convert hinv using 1
    rw [hz0]
    field_simp
  have hz''_hdw : HasDerivWithinAt (derivWithin z (Ici 0))
      ((1 - g 0)⁻¹ ^ 3 * f'') (Ici 0) 0 := by
    refine hz''_formula.congr_of_eventuallyEq ?_ (hz'_eq 0 ⟨le_rfl, hδ₁⟩)
    have hnhds : Ico 0 δ₁ ∈ 𝓝[Ici 0] (0 : ℝ) :=
      mem_nhdsWithin.mpr ⟨Iio δ₁, isOpen_Iio, hδ₁, fun u hu ↦ ⟨hu.2, hu.1⟩⟩
    filter_upwards [hnhds] with x hx using hz'_eq x hx
  have hquad := tendsto_quadratic_of_hasDerivWithinAt_deriv hδ₁ hz0
    (hz_cont_Icc.mono Ico_subset_Icc_self)
    (fun t ht ↦ hz'_eq t ht ▸ hz_hdw t ht)
    (by rw [hz'_eq 0 ⟨le_rfl, hδ₁⟩, hz0]) hz''_hdw
  refine ⟨⟨δ₁, hδ₁, hz_c1, hz_hdw⟩, hz''_hdw, ?_⟩
  simpa [mul_assoc] using hquad

/-- Specialization of `behav_zero_repaired` when $F$ is $C^2$ on $[0, \delta)$ with
$F'_+(0) < 1$. -/
theorem behav_zero_repaired_of_contDiffOn_two {F : ℝ → ℝ} (hF_cont : ContinuousOn F (Ici 0))
    (hF_mono : MonotoneOn F (Ici 0)) (hF_bdd : BddAbove (F '' Ici 0)) (hF0 : F 0 = 0)
    {δ : ℝ} (hδ : 0 < δ) (hF_c2 : ContDiffOn ℝ 2 F (Ico 0 δ))
    (hF'0 : derivWithin F (Ici 0) 0 < 1) :
    (∃ δ₁ > 0, ContDiffOn ℝ 1 (finalSizeCurve F) (Ico 0 δ₁) ∧
      ∀ x ∈ Ico 0 δ₁, HasDerivWithinAt (finalSizeCurve F)
        ((1 - derivWithin F (Ici 0) (finalSizeCurve F x))⁻¹) (Ici 0) x) ∧
    HasDerivWithinAt (derivWithin (finalSizeCurve F) (Ici 0))
      ((1 - derivWithin F (Ici 0) 0)⁻¹ ^ 3 *
        derivWithin (derivWithin F (Ici 0)) (Ici 0) 0) (Ici 0) 0 ∧
    Tendsto (fun x ↦
        (finalSizeCurve F x - (1 - derivWithin F (Ici 0) 0)⁻¹ * x) / x ^ 2)
      (𝓝[>] 0) (𝓝 ((1 / 2 : ℝ) * (1 - derivWithin F (Ici 0) 0)⁻¹ ^ 3 *
        derivWithin (derivWithin F (Ici 0)) (Ici 0) 0)) := by
  have hF_c1 : ContDiffOn ℝ 1 F (Ico 0 δ) := hF_c2.of_le one_le_two
  have hg_c1 : ContDiffOn ℝ 1 (derivWithin F (Ico 0 δ)) (Ico 0 δ) :=
    hF_c2.derivWithin (uniqueDiffOn_Ico 0 δ) (by norm_num)
  have hg_diff0 : DifferentiableWithinAt ℝ (derivWithin F (Ico 0 δ)) (Ico 0 δ) 0 :=
    (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ico 0 δ)).mp hg_c1 |>.1 0 ⟨le_rfl, hδ⟩
  have hnhds : Ico 0 δ ∈ 𝓝[Ici 0] (0 : ℝ) :=
    mem_nhdsWithin.mpr ⟨Iio δ, isOpen_Iio, hδ, fun u hu ↦ ⟨hu.2, hu.1⟩⟩
  have hg_dwa : DifferentiableWithinAt ℝ (derivWithin F (Ici 0)) (Ici 0) 0 := by
    refine (hg_diff0.mono_of_mem_nhdsWithin hnhds).congr_of_eventuallyEq ?_
      (eqOn_derivWithin_Ico_Ici ⟨le_rfl, hδ⟩).symm
    filter_upwards [hnhds] with u hu using (eqOn_derivWithin_Ico_Ici hu).symm
  exact behav_zero_repaired hF_cont hF_mono hF_bdd hF0 hδ hF_c1 hF'0 hg_dwa.hasDerivWithinAt

/-- Zero-slope behavior of the final-size curve $z$ at $0$: when $F'_+(0) = 0$ and $F'_+$ has
right-hand derivative $f''$ at $0$, we have $z'_+(0) = 1$, $z''_+(0) = f''$, and
$(z(x) - x) / x^2 \to f'' / 2$ as $x \to 0^+$. -/
theorem behav_zero_of_deriv_zero {F : ℝ → ℝ} (hF_cont : ContinuousOn F (Ici 0))
    (hF_mono : MonotoneOn F (Ici 0)) (hF_bdd : BddAbove (F '' Ici 0)) (hF0 : F 0 = 0)
    {δ f'' : ℝ} (hδ : 0 < δ) (hF_c1 : ContDiffOn ℝ 1 F (Ico 0 δ))
    (hF'0_eq : derivWithin F (Ici 0) 0 = 0)
    (hF''0 : HasDerivWithinAt (derivWithin F (Ici 0)) f'' (Ici 0) 0) :
    HasDerivWithinAt (finalSizeCurve F) 1 (Ici 0) 0 ∧
      HasDerivWithinAt (derivWithin (finalSizeCurve F) (Ici 0)) f'' (Ici 0) 0 ∧
      Tendsto (fun x ↦ (finalSizeCurve F x - x) / x ^ 2) (𝓝[>] 0) (𝓝 (f'' / 2)) := by
  have hF'0 : derivWithin F (Ici 0) 0 < 1 := by rw [hF'0_eq]; norm_num
  obtain ⟨⟨δ₁, hδ₁, _, hz_hdw⟩, hz'', hlim⟩ :=
    behav_zero_repaired hF_cont hF_mono hF_bdd hF0 hδ hF_c1 hF'0 hF''0
  have hz'0 : HasDerivWithinAt (finalSizeCurve F) 1 (Ici 0) 0 := by
    have h0 := hz_hdw 0 ⟨le_rfl, hδ₁⟩
    rwa [finalSizeCurve_zero hF0, hF'0_eq, sub_zero, inv_one] at h0
  have hz''0 : HasDerivWithinAt (derivWithin (finalSizeCurve F) (Ici 0)) f'' (Ici 0) 0 := by
    simpa [hF'0_eq] using hz''
  have hlim0 : Tendsto (fun x ↦ (finalSizeCurve F x - x) / x ^ 2) (𝓝[>] 0) (𝓝 (f'' / 2)) := by
    simpa [hF'0_eq, div_eq_inv_mul] using hlim
  exact ⟨hz'0, hz''0, hlim0⟩

/-! ### Derivatives of convex differentiable kernels and jump discontinuities -/

/-- If $F$ is differentiable on $[0, \infty)$ and convex on a subset $s \subseteq [0, \infty)$
with unique differentials, then `derivWithin F (Ici 0)` is monotone increasing on $s$. -/
theorem monotoneOn_derivWithin_Ici_of_convexOn {F : ℝ → ℝ} {s : Set ℝ} (hs : s ⊆ Ici 0)
    (hs_ud : UniqueDiffOn ℝ s) (hF_diff : DifferentiableOn ℝ F (Ici 0))
    (hF_conv : ConvexOn ℝ s F) : MonotoneOn (derivWithin F (Ici 0)) s := by
  have hdiff_s : DifferentiableOn ℝ F s := fun y hy ↦ (hF_diff y (hs hy)).mono hs
  have heq : EqOn (derivWithin F s) (derivWithin F (Ici 0)) s := fun y hy ↦
    ((hF_diff y (hs hy)).hasDerivWithinAt.mono hs).derivWithin (hs_ud y hy)
  exact (hF_conv.monotoneOn_derivWithin hdiff_s).congr heq

private lemma exists_derivWithin_Ici_eq_of_gt_of_lt {F : ℝ → ℝ}
    (hF_diff : DifferentiableOn ℝ F (Ici 0)) {u v m : ℝ} (hu : 0 ≤ u) (huv : u ≤ v)
    (hmu : derivWithin F (Ici 0) u < m) (hmv : m < derivWithin F (Ici 0) v) :
    ∃ y ∈ Ioo u v, derivWithin F (Ici 0) y = m := by
  have hhdw : ∀ y ∈ Icc u v, HasDerivWithinAt F (derivWithin F (Ici 0) y) (Icc u v) y :=
    fun y hy ↦ (hF_diff y (hu.trans hy.1)).hasDerivWithinAt.mono fun w hw ↦ hu.trans hw.1
  obtain ⟨y, hy, rfl⟩ := exists_hasDerivWithinAt_eq_of_gt_of_lt huv hhdw hmu hmv
  exact ⟨y, hy, rfl⟩

/-- If $F$ is differentiable on $[0, \infty)$ and convex on a subset $s \subseteq [0, \infty)$
with unique differentials, then `derivWithin F (Ici 0)` is continuous on $s$. -/
theorem continuousOn_derivWithin_Ici_of_convexOn {F : ℝ → ℝ} {s : Set ℝ} (hs : s ⊆ Ici 0)
    (hs_ud : UniqueDiffOn ℝ s) (hF_diff : DifferentiableOn ℝ F (Ici 0))
    (hF_conv : ConvexOn ℝ s F) : ContinuousOn (derivWithin F (Ici 0)) s := by
  set g := derivWithin F (Ici 0)
  have hmono : MonotoneOn g s := monotoneOn_derivWithin_Ici_of_convexOn hs hs_ud hF_diff hF_conv
  intro y hy
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hleft : ∃ δL > 0, ∀ w ∈ s, y - δL < w → w ≤ y → g y - ε / 2 ≤ g w := by
    by_cases hex : ∃ u ∈ s, u < y
    · obtain ⟨u, hu, huy⟩ := hex
      by_cases hgu : g y - ε / 2 ≤ g u
      · exact ⟨y - u, sub_pos.mpr huy, fun w hw hwu _ ↦
          hgu.trans (hmono hu hw (by linarith))⟩
      · push Not at hgu
        obtain ⟨u₁, hu₁_mem, hu₁_eq⟩ := exists_derivWithin_Ici_eq_of_gt_of_lt hF_diff
          (hs hu) huy.le hgu (by linarith)
        have hu₁_s : u₁ ∈ s := hF_conv.1.ordConnected.out hu hy ⟨hu₁_mem.1.le, hu₁_mem.2.le⟩
        exact ⟨y - u₁, sub_pos.mpr hu₁_mem.2, fun w hw hwu _ ↦
          hu₁_eq.symm.le.trans (hmono hu₁_s hw (by linarith))⟩
    · push Not at hex
      exact ⟨1, zero_lt_one, fun w hw _ hwy ↦ by
        rw [le_antisymm hwy (hex w hw)]; linarith⟩
  have hright : ∃ δR > 0, ∀ w ∈ s, y ≤ w → w < y + δR → g w ≤ g y + ε / 2 := by
    by_cases hex : ∃ v ∈ s, y < v
    · obtain ⟨v, hv, hyv⟩ := hex
      by_cases hgv : g v ≤ g y + ε / 2
      · exact ⟨v - y, sub_pos.mpr hyv, fun w hw _ hwv ↦
          (hmono hw hv (by linarith)).trans hgv⟩
      · push Not at hgv
        obtain ⟨v₁, hv₁_mem, hv₁_eq⟩ := exists_derivWithin_Ici_eq_of_gt_of_lt hF_diff
          (hs hy) hyv.le (by linarith) hgv
        have hv₁_s : v₁ ∈ s := hF_conv.1.ordConnected.out hy hv ⟨hv₁_mem.1.le, hv₁_mem.2.le⟩
        exact ⟨v₁ - y, sub_pos.mpr hv₁_mem.1, fun w hw _ hwv ↦
          (hmono hw hv₁_s (by linarith)).trans hv₁_eq.le⟩
    · push Not at hex
      exact ⟨1, zero_lt_one, fun w hw hyw _ ↦ by
        rw [le_antisymm (hex w hw) hyw]; linarith⟩
  obtain ⟨δL, hδL, hL⟩ := hleft
  obtain ⟨δR, hδR, hR⟩ := hright
  refine ⟨min δL δR, lt_min hδL hδR, fun w hw hdist ↦ ?_⟩
  rw [Real.dist_eq, abs_lt] at hdist ⊢
  have hL' : y - δL < w := by linarith [min_le_left δL δR]
  have hR' : w < y + δR := by linarith [min_le_right δL δR]
  rcases le_total w y with hwy | hyw
  · have h1 := hL w hw hL' hwy
    have h2 := hmono hw hy hwy
    constructor <;> linarith
  · have h1 := hmono hy hw hyw
    have h2 := hR w hw hyw hR'
    constructor <;> linarith

private lemma exists_least_derivWithin_eq_one {F : ℝ → ℝ} (hF_diff : DifferentiableOn ℝ F (Ici 0))
    {z₂ : ℝ} (hz₂ : 0 < z₂) (hF_conv : ConvexOn ℝ (Icc 0 z₂) F)
    (hF'0 : derivWithin F (Ici 0) 0 < 1) (hF'z₂ : 1 ≤ derivWithin F (Ici 0) z₂) :
    ∃ z₁ ∈ Ioc 0 z₂, derivWithin F (Ici 0) z₁ = 1 ∧
      ∀ y ∈ Ico 0 z₁, derivWithin F (Ici 0) y < 1 := by
  set g := derivWithin F (Ici 0)
  have hg_cont : ContinuousOn g (Icc 0 z₂) :=
    continuousOn_derivWithin_Ici_of_convexOn Icc_subset_Ici_self (uniqueDiffOn_Icc hz₂)
      hF_diff hF_conv
  set T := {y ∈ Icc 0 z₂ | 1 ≤ g y}
  have hT_closed : IsClosed T :=
    hg_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hT_ne : T.Nonempty := ⟨z₂, ⟨hz₂.le, le_rfl⟩, hF'z₂⟩
  have hT_bdd : BddBelow T := ⟨0, fun y hy ↦ hy.1.1⟩
  set z₁ := sInf T
  have hz₁_least : IsLeast T z₁ := hT_closed.isLeast_csInf hT_ne hT_bdd
  have hz₁_pos : 0 < z₁ := lt_of_le_of_ne hz₁_least.1.1.1 fun h0 ↦
    hF'0.not_ge (h0 ▸ hz₁_least.1.2)
  have hg_lt : ∀ y ∈ Ico 0 z₁, g y < 1 := fun y hy ↦ by
    by_contra! hge
    exact hy.2.not_ge (hz₁_least.2 ⟨⟨hy.1, hy.2.le.trans hz₁_least.1.1.2⟩, hge⟩)
  have hg_le1 : g z₁ ≤ 1 := by
    have hlim : Tendsto g (𝓝[<] z₁) (𝓝 (g z₁)) := by
      rw [← nhdsWithin_Ioo_eq_nhdsLT hz₁_pos]
      exact (hg_cont z₁ hz₁_least.1.1).tendsto.mono_left
        (nhdsWithin_mono z₁ fun u hu ↦ ⟨hu.1.le, hu.2.le.trans hz₁_least.1.1.2⟩)
    exact le_of_tendsto hlim (eventually_of_mem (Ioo_mem_nhdsLT hz₁_pos) fun y hy ↦
      (hg_lt y ⟨hy.1.le, hy.2⟩).le)
  exact ⟨z₁, ⟨hz₁_pos, hz₁_least.1.1.2⟩, le_antisymm hg_le1 hz₁_least.1.2, hg_lt⟩

private lemma pre_jump_convex_properties {F : ℝ → ℝ} (hF_cont : ContinuousOn F (Ici 0))
    (hF_mono : MonotoneOn F (Ici 0)) (hF_bdd : BddAbove (F '' Ici 0)) (hF0 : F 0 = 0)
    (hF_diff : DifferentiableOn ℝ F (Ici 0)) {z₁ : ℝ} (hz₁ : 0 < z₁)
    (hF_conv : ConvexOn ℝ (Icc 0 z₁) F) (hg_z₁ : derivWithin F (Ici 0) z₁ = 1)
    (hg_lt : ∀ y ∈ Ico 0 z₁, derivWithin F (Ici 0) y < 1) :
    0 < excessMap F z₁ ∧ DifferentiableOn ℝ (finalSizeCurve F) (Ico 0 (excessMap F z₁)) ∧
      HasDerivWithinAt (finalSizeCurve F) ((1 - derivWithin F (Ici 0) 0)⁻¹) (Ici 0) 0 ∧
      ConvexOn ℝ (Icc 0 (excessMap F z₁)) (finalSizeCurve F) ∧
      ContinuousOn (finalSizeCurve F) (Icc 0 (excessMap F z₁)) ∧
      Tendsto (deriv (finalSizeCurve F)) (𝓝[<] (excessMap F z₁)) atTop ∧
      (∀ x ∈ Ico 0 (excessMap F z₁), finalSizeCurve F x < z₁) ∧
      finalSizeCurve F (excessMap F z₁) = z₁ ∧ finalSizeCurve F 0 = 0 ∧
      (∀ x ∈ Ico 0 (excessMap F z₁), HasDerivWithinAt (finalSizeCurve F)
        ((1 - derivWithin F (Ici 0) (finalSizeCurve F x))⁻¹) (Ici 0) x) := by
  set x₁ := excessMap F z₁
  set g := derivWithin F (Ici 0)
  set z := finalSizeCurve F
  have hF_diff_z₁ : DifferentiableOn ℝ F (Ico 0 z₁) := hF_diff.mono Ico_subset_Ici_self
  obtain ⟨hx₁_pos, hz_cont, hz_x₁, hz_lt⟩ :=
    continuousOn_finalSizeCurve_Icc_excessMap hF_cont hF_mono hF_bdd hF0 hz₁ hF_diff_z₁ hg_lt
  have hz_hdw : ∀ x ∈ Ico 0 x₁, HasDerivWithinAt z ((1 - g (z x))⁻¹) (Ici 0) x :=
    fun x hx ↦ hasDerivWithinAt_finalSizeCurve_Ico hF_cont hF_mono hF_bdd hF0 hz₁
      hF_diff_z₁ hg_lt hx
  have hz0 : z 0 = 0 := finalSizeCurve_zero hF0
  have hz_hdw0 : HasDerivWithinAt z ((1 - g 0)⁻¹) (Ici 0) 0 := by
    simpa [hz0] using hz_hdw 0 ⟨le_rfl, hx₁_pos⟩
  have hz_diff : DifferentiableOn ℝ z (Ico 0 x₁) :=
    fun x hx ↦ (hz_hdw x hx).differentiableWithinAt.mono Ico_subset_Ici_self
  have hz_conv : ConvexOn ℝ (Icc 0 x₁) z :=
    (convexOn_finalSizeCurve_Icc hF_mono hF_bdd hF0 le_rfl (hz_x₁.symm ▸ hF_conv)).1
  have hg_cont : ContinuousOn g (Icc 0 z₁) :=
    continuousOn_derivWithin_Ici_of_convexOn Icc_subset_Ici_self (uniqueDiffOn_Icc hz₁)
      hF_diff hF_conv
  have hz_lim_Icc : Tendsto z (𝓝[<] x₁) (𝓝[Icc 0 z₁] z₁) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, eventually_of_mem (Ioo_mem_nhdsLT hx₁_pos) fun x hx ↦
      ⟨finalSizeCurve_nonneg hF_mono hF_bdd hF0 hx.1.le, (hz_lt x ⟨hx.1.le, hx.2⟩).le⟩⟩
    have hcwa : Tendsto z (𝓝[Icc 0 x₁] x₁) (𝓝 (finalSizeCurve F x₁)) :=
      (hz_cont x₁ ⟨hx₁_pos.le, le_rfl⟩).tendsto
    rw [show finalSizeCurve F x₁ = z₁ from hz_x₁] at hcwa
    rw [← nhdsWithin_Ioo_eq_nhdsLT hx₁_pos]
    exact hcwa.mono_left (nhdsWithin_mono x₁ Ioo_subset_Icc_self)
  have h1g_lim : Tendsto (fun x ↦ 1 - g (z x)) (𝓝[<] x₁) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, eventually_of_mem (Ioo_mem_nhdsLT hx₁_pos) fun x hx ↦
      sub_pos.mpr (hg_lt (z x) ⟨finalSizeCurve_nonneg hF_mono hF_bdd hF0 hx.1.le,
        hz_lt x ⟨hx.1.le, hx.2⟩⟩)⟩
    have hglim := (hg_cont z₁ ⟨hz₁.le, le_rfl⟩).tendsto.comp hz_lim_Icc
    simpa [hg_z₁] using (tendsto_const_nhds (x := (1 : ℝ))).sub hglim
  have hz'_blowup : Tendsto (deriv z) (𝓝[<] x₁) atTop := by
    refine (tendsto_inv_nhdsGT_zero.comp h1g_lim).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hx₁_pos] with x hx
    dsimp only [Function.comp_def]
    have hda := hasDerivAt_finalSizeCurve_Ioo hF_cont hF_mono hF_bdd hF0 hz₁
      hF_diff_z₁ hg_lt hx
    have hzx_pos : 0 < z x := hx.1.trans_le (le_finalSizeCurve hF_mono hF_bdd hF0 hx.1.le)
    rw [hda.deriv, ← derivWithin_of_mem_nhds (Ici_mem_nhds hzx_pos)]
  exact ⟨hx₁_pos, hz_diff, hz_hdw0, hz_conv, hz_cont, hz'_blowup, hz_lt, hz_x₁, hz0, hz_hdw⟩

private lemma antitoneOn_excessMap_of_one_le_deriv {F : ℝ → ℝ}
    (hF_diff : DifferentiableOn ℝ F (Ici 0)) {D : Set ℝ} (hD_conv : Convex ℝ D)
    (hD_sub : D ⊆ Ici 0) (hD_int : interior D ⊆ Ioi 0)
    (hg_ge : ∀ y ∈ interior D, 1 ≤ derivWithin F (Ici 0) y) :
    AntitoneOn (excessMap F) D := by
  have hE_cont : ContinuousOn (excessMap F) D := by
    rw [excessMap_def]; exact (continuousOn_id.sub hF_diff.continuousOn).mono hD_sub
  have hE_hd : ∀ y ∈ interior D, HasDerivAt (excessMap F) (1 - derivWithin F (Ici 0) y) y := by
    intro y hy
    have hy_pos : 0 < y := hD_int hy
    have hF_at : DifferentiableAt ℝ F y :=
      (hF_diff y hy_pos.le).differentiableAt (Ici_mem_nhds hy_pos)
    rw [derivWithin_of_mem_nhds (Ici_mem_nhds hy_pos), excessMap_def]
    exact (hasDerivAt_id y).sub hF_at.hasDerivAt
  exact antitoneOn_of_deriv_nonpos hD_conv hE_cont
    (fun y hy ↦ (hE_hd y hy).differentiableAt.differentiableWithinAt)
    (fun y hy ↦ by rw [(hE_hd y hy).deriv]; linarith [hg_ge y hy])

/-- Convexity-induced jump discontinuity on $[0, z_3)$: if $F$ is differentiable on $[0, \infty)$
and convex on $[0, z_3)$ with $0 < z_2 < z_3$, $F'_+(0) < 1$, and $F'_+(z_2) \ge 1$, then there
exists $z_1 \in (0, z_2]$ with $F'_+(z_1) = 1$ (and $F'_+ < 1$ on $[0, z_1)$) such that at
$x_1 = E(z_1) > 0$, $z$ is differentiable on $[0, x_1)$, convex and continuous on $[0, x_1]$,
satisfies $z'(x) \to +\infty$ as $x \to x_1^-$, $z(x) < z_1$ on $[0, x_1)$, $z(x_1) = z_1$,
$z(x) \ge z_3$ for $x > x_1$, and solves $z(0) = 0$, $z'_+(x) = (1 - F'_+(z(x)))^{-1}$ on
$[0, x_1)$. -/
theorem sol_jumps_convex_app {F : ℝ → ℝ} (hF_cont : ContinuousOn F (Ici 0))
    (hF_mono : MonotoneOn F (Ici 0)) (hF_bdd : BddAbove (F '' Ici 0)) (hF0 : F 0 = 0)
    (hF_diff : DifferentiableOn ℝ F (Ici 0)) {z₂ z₃ : ℝ} (hz₂ : 0 < z₂) (hz₂₃ : z₂ < z₃)
    (hF_conv : ConvexOn ℝ (Ico 0 z₃) F) (hF'0 : derivWithin F (Ici 0) 0 < 1)
    (hF'z₂ : 1 ≤ derivWithin F (Ici 0) z₂) :
    ∃ z₁ ∈ Ioc 0 z₂,
      let x₁ := excessMap F z₁
      derivWithin F (Ici 0) z₁ = 1 ∧
        (∀ y ∈ Ico 0 z₁, derivWithin F (Ici 0) y < 1) ∧
        0 < x₁ ∧
        DifferentiableOn ℝ (finalSizeCurve F) (Ico 0 x₁) ∧
        HasDerivWithinAt (finalSizeCurve F) ((1 - derivWithin F (Ici 0) 0)⁻¹) (Ici 0) 0 ∧
        ConvexOn ℝ (Icc 0 x₁) (finalSizeCurve F) ∧
        ContinuousOn (finalSizeCurve F) (Icc 0 x₁) ∧
        Tendsto (deriv (finalSizeCurve F)) (𝓝[<] x₁) atTop ∧
        (∀ x ∈ Ico 0 x₁, finalSizeCurve F x < z₁) ∧
        finalSizeCurve F x₁ = z₁ ∧
        (∀ x > x₁, z₃ ≤ finalSizeCurve F x) ∧
        finalSizeCurve F 0 = 0 ∧
        (∀ x ∈ Ico 0 x₁, HasDerivWithinAt (finalSizeCurve F)
          ((1 - derivWithin F (Ici 0) (finalSizeCurve F x))⁻¹) (Ici 0) x) := by
  have hconv_z₂ : ConvexOn ℝ (Icc 0 z₂) F :=
    hF_conv.subset (fun y hy ↦ ⟨hy.1, hy.2.trans_lt hz₂₃⟩) (convex_Icc 0 z₂)
  obtain ⟨z₁, hz₁_mem, hg_z₁, hg_lt⟩ :=
    exists_least_derivWithin_eq_one hF_diff hz₂ hconv_z₂ hF'0 hF'z₂
  have hconv_z₁ : ConvexOn ℝ (Icc 0 z₁) F :=
    hconv_z₂.subset (Icc_subset_Icc_right hz₁_mem.2) (convex_Icc 0 z₁)
  obtain ⟨hx₁_pos, hz_diff, hz_hdw0, hz_conv, hz_cont, hz'_blowup, hz_lt, hz_x₁, hz0, hz_hdw⟩ :=
    pre_jump_convex_properties hF_cont hF_mono hF_bdd hF0 hF_diff hz₁_mem.1 hconv_z₁ hg_z₁ hg_lt
  have hg_mono : MonotoneOn (derivWithin F (Ici 0)) (Ico 0 z₃) :=
    monotoneOn_derivWithin_Ici_of_convexOn Ico_subset_Ici_self (uniqueDiffOn_Ico 0 z₃)
      hF_diff hF_conv
  have hE_anti : AntitoneOn (excessMap F) (Ico z₁ z₃) :=
    antitoneOn_excessMap_of_one_le_deriv hF_diff (convex_Ico z₁ z₃)
      (fun y hy ↦ hz₁_mem.1.le.trans hy.1)
      (by rw [interior_Ico]; exact fun y hy ↦ hz₁_mem.1.trans hy.1)
      (by
        rw [interior_Ico]
        intro y hy
        rw [← hg_z₁]
        exact hg_mono ⟨hz₁_mem.1.le, hz₁_mem.2.trans_lt hz₂₃⟩
          ⟨(hz₁_mem.1.trans hy.1).le, hy.2⟩ hy.1.le)
  have hE_sm : StrictMonoOn (excessMap F) (Icc 0 z₁) :=
    strictMonoOn_excessMap_Icc hF_cont (hF_diff.mono Ico_subset_Ici_self) hg_lt
  have hE_le : ∀ y ∈ Ico 0 z₃, excessMap F y ≤ excessMap F z₁ := fun y hy ↦ by
    rcases le_total y z₁ with hyz₁ | hz₁y
    · exact hE_sm.monotoneOn ⟨hy.1, hyz₁⟩ ⟨hz₁_mem.1.le, le_rfl⟩ hyz₁
    · exact hE_anti ⟨le_rfl, hz₁_mem.2.trans_lt hz₂₃⟩ ⟨hz₁y, hy.2⟩ hz₁y
  have hz_ge_z₃ : ∀ x > excessMap F z₁, z₃ ≤ finalSizeCurve F x := fun x hx ↦ by
    by_contra! hlt
    have hx0 : 0 ≤ x := (hx₁_pos.trans hx).le
    have hle := hE_le (finalSizeCurve F x)
      ⟨finalSizeCurve_nonneg hF_mono hF_bdd hF0 hx0, hlt⟩
    rw [excessMap_finalSizeCurve hF_cont hF_mono hF_bdd hF0 hx0] at hle
    exact hx.not_ge hle
  exact ⟨z₁, hz₁_mem, hg_z₁, hg_lt, hx₁_pos, hz_diff, hz_hdw0, hz_conv, hz_cont, hz'_blowup,
    hz_lt, hz_x₁, hz_ge_z₃, hz0, hz_hdw⟩

/-- When $F$ is differentiable on $[0, \infty)$ and convex on $[0, z_2]$, any threshold point
$z_1 \in [0, z_2]$ with $F'_+(z_1) = 1$ and $F'_+ < 1$ on $[0, z_1)$ maximizes $E$ over $[0, z_2]$,
so $x_1 = E(z_1) = \sup E([0, z_2])$. -/
theorem sol_jumps_convex_sup_eq {F : ℝ → ℝ} (hF_diff : DifferentiableOn ℝ F (Ici 0))
    {z₁ z₂ : ℝ} (hF_conv : ConvexOn ℝ (Icc 0 z₂) F) (hz₁ : z₁ ∈ Icc 0 z₂)
    (hF'z₁ : derivWithin F (Ici 0) z₁ = 1)
    (hF'_lt : ∀ y ∈ Ico 0 z₁, derivWithin F (Ici 0) y < 1) :
    excessMap F z₁ = sSup (excessMap F '' Icc 0 z₂) := by
  rcases (hz₁.1.trans hz₁.2).eq_or_lt with hz₂0 | hz₂_pos
  · have hz₁0 : z₁ = 0 := le_antisymm (hz₁.2.trans hz₂0.symm.le) hz₁.1
    subst hz₁0
    rw [← hz₂0, Icc_self, image_singleton, csSup_singleton]
  · have hg_mono : MonotoneOn (derivWithin F (Ici 0)) (Icc 0 z₂) :=
      monotoneOn_derivWithin_Ici_of_convexOn Icc_subset_Ici_self (uniqueDiffOn_Icc hz₂_pos)
        hF_diff hF_conv
    have hE_anti : AntitoneOn (excessMap F) (Icc z₁ z₂) :=
      antitoneOn_excessMap_of_one_le_deriv hF_diff (convex_Icc z₁ z₂)
        (fun y hy ↦ hz₁.1.trans hy.1)
        (by rw [interior_Icc]; exact fun y hy ↦ hz₁.1.trans_lt hy.1)
        (by
          rw [interior_Icc]
          intro y hy
          rw [← hF'z₁]
          exact hg_mono hz₁ ⟨hz₁.1.trans hy.1.le, hy.2.le⟩ hy.1.le)
    have hE_sm : StrictMonoOn (excessMap F) (Icc 0 z₁) :=
      strictMonoOn_excessMap_Icc hF_diff.continuousOn (hF_diff.mono Ico_subset_Ici_self) hF'_lt
    have hgreat : IsGreatest (excessMap F '' Icc 0 z₂) (excessMap F z₁) := by
      refine ⟨⟨z₁, hz₁, rfl⟩, ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      rcases le_total y z₁ with hyz₁ | hz₁y
      · exact hE_sm.monotoneOn ⟨hy.1, hyz₁⟩ ⟨hz₁.1, le_rfl⟩ hyz₁
      · exact hE_anti ⟨le_rfl, hz₁.2⟩ ⟨hz₁y, hy.2⟩ hz₁y
    exact hgreat.csSup_eq.symm

/-- Convexity-induced jump discontinuity on $[0, z_2]$: if $F$ is differentiable on $[0, \infty)$
and convex on $[0, z_2]$ with $z_2 > 0$, $F'_+(0) < 1$, and $F'_+(z_2) > 1$, then there exists
$z_1 \in (0, z_2)$ with $F'_+(z_1) = 1$ (and $F'_+ < 1$ on $[0, z_1)$) such that at
$x_1 = E(z_1) > 0$, $z$ is differentiable on $[0, x_1)$, convex and continuous on $[0, x_1]$,
satisfies $z'(x) \to +\infty$ as $x \to x_1^-$, $z(x) < z_1$ on $[0, x_1)$, $z(x_1) = z_1$,
$z(x) > z_2$ for $x > x_1$, and solves $z(0) = 0$, $z'_+(x) = (1 - F'_+(z(x)))^{-1}$ on
$[0, x_1)$. -/
theorem sol_jumps_convex_app1 {F : ℝ → ℝ} (hF_cont : ContinuousOn F (Ici 0))
    (hF_mono : MonotoneOn F (Ici 0)) (hF_bdd : BddAbove (F '' Ici 0)) (hF0 : F 0 = 0)
    (hF_diff : DifferentiableOn ℝ F (Ici 0)) {z₂ : ℝ} (hz₂ : 0 < z₂)
    (hF_conv : ConvexOn ℝ (Icc 0 z₂) F) (hF'0 : derivWithin F (Ici 0) 0 < 1)
    (hF'z₂ : 1 < derivWithin F (Ici 0) z₂) :
    ∃ z₁ ∈ Ioo 0 z₂,
      let x₁ := excessMap F z₁
      derivWithin F (Ici 0) z₁ = 1 ∧
        (∀ y ∈ Ico 0 z₁, derivWithin F (Ici 0) y < 1) ∧
        0 < x₁ ∧
        DifferentiableOn ℝ (finalSizeCurve F) (Ico 0 x₁) ∧
        HasDerivWithinAt (finalSizeCurve F) ((1 - derivWithin F (Ici 0) 0)⁻¹) (Ici 0) 0 ∧
        ConvexOn ℝ (Icc 0 x₁) (finalSizeCurve F) ∧
        ContinuousOn (finalSizeCurve F) (Icc 0 x₁) ∧
        Tendsto (deriv (finalSizeCurve F)) (𝓝[<] x₁) atTop ∧
        (∀ x ∈ Ico 0 x₁, finalSizeCurve F x < z₁) ∧
        finalSizeCurve F x₁ = z₁ ∧
        (∀ x > x₁, z₂ < finalSizeCurve F x) ∧
        finalSizeCurve F 0 = 0 ∧
        (∀ x ∈ Ico 0 x₁, HasDerivWithinAt (finalSizeCurve F)
          ((1 - derivWithin F (Ici 0) (finalSizeCurve F x))⁻¹) (Ici 0) x) := by
  obtain ⟨z₁, hz₁_mem, hg_z₁, hg_lt⟩ :=
    exists_least_derivWithin_eq_one hF_diff hz₂ hF_conv hF'0 hF'z₂.le
  have hz₁_lt : z₁ < z₂ := lt_of_le_of_ne hz₁_mem.2 fun h ↦ hF'z₂.ne (h ▸ hg_z₁).symm
  have hconv_z₁ : ConvexOn ℝ (Icc 0 z₁) F :=
    hF_conv.subset (Icc_subset_Icc_right hz₁_mem.2) (convex_Icc 0 z₁)
  obtain ⟨hx₁_pos, hz_diff, hz_hdw0, hz_conv, hz_cont, hz'_blowup, hz_lt, hz_x₁, hz0, hz_hdw⟩ :=
    pre_jump_convex_properties hF_cont hF_mono hF_bdd hF0 hF_diff hz₁_mem.1 hconv_z₁ hg_z₁ hg_lt
  have hsup_eq := sol_jumps_convex_sup_eq hF_diff hF_conv ⟨hz₁_mem.1.le, hz₁_mem.2⟩ hg_z₁ hg_lt
  have hE_cont_Icc : ContinuousOn (excessMap F) (Icc 0 z₂) := by
    rw [excessMap_def]; exact (continuousOn_id.sub hF_cont).mono Icc_subset_Ici_self
  have hbdd_Icc : BddAbove (excessMap F '' Icc 0 z₂) :=
    (isCompact_Icc.image_of_continuousOn hE_cont_Icc).bddAbove
  have hz_gt_z₂ : ∀ x > excessMap F z₁, z₂ < finalSizeCurve F x := fun x hx ↦ by
    by_contra! hle
    have hx0 : 0 ≤ x := (hx₁_pos.trans hx).le
    have hEy_le : excessMap F (finalSizeCurve F x) ≤ excessMap F z₁ := by
      rw [hsup_eq]
      exact le_csSup hbdd_Icc ⟨finalSizeCurve F x,
        ⟨finalSizeCurve_nonneg hF_mono hF_bdd hF0 hx0, hle⟩, rfl⟩
    rw [excessMap_finalSizeCurve hF_cont hF_mono hF_bdd hF0 hx0] at hEy_le
    exact hx.not_ge hEy_le
  exact ⟨z₁, ⟨hz₁_mem.1, hz₁_lt⟩, hg_z₁, hg_lt, hx₁_pos, hz_diff, hz_hdw0, hz_conv, hz_cont,
    hz'_blowup, hz_lt, hz_x₁, hz_gt_z₂, hz0, hz_hdw⟩

end Papers.arxiv_2409_17278
