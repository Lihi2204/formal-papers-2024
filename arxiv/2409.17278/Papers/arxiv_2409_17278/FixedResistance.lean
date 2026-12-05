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
public import Papers.arxiv_2409_17278.InfectivityAge
public import Papers.arxiv_2409_17278.VolterraModel
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Monotone

/-!
# Double-Threshold Final-Size Theory for Fixed Host Resistance

This module formalizes the basic reproduction number interpretation, the susceptible threshold
$S^\sharp$, the first and second final-size threshold theorems for fixed host resistance $m$,
the excess-map and convexity/concavity analysis of the fixed-resistance final-size curve, and a
concrete non-vacuity witness in Joan Ponce and Horst R. Thieme, *"A Kermack--McKendrick type
epidemic model with double threshold phenomenon (and a possible application to Covid-19)"*
(`arXiv:2409.17278v1`), under standard Lean axioms.

## Main declarations

- `basicReproductionNumber_eq_freshInfective`, `susceptibleThreshold_pos`,
  `basicReproductionNumber_cmp_iff`: survival-normalized interpretation of $\mathcal{R}_0$ and
  sign equivalence between $\mathcal{R}_0 - 1$ and $S_0 - S^\sharp$.
- `threshold_one_elab`: first threshold regime $J_0^\infty \le m$, where $J(t) = J_0(t)$ and
  $S(t) = S_0 e^{-J_0(t)} \ge S_0 e^{-m}$ for all $t \ge 0$.
- `fixedKernel_eq_zero_of_le`, `fixedKernel_zero_of_nonneg`, `continuous_fixedKernel`,
  `monotone_fixedKernel`, `bddAbove_image_fixedKernel`, `tendsto_skellam_posPart_atTop`,
  `kernelLimit_fixedKernel`: regularity, monotonicity, and asymptotic limit $F(\infty) =
  \mathcal{R}_0$ of `fixedKernel R₀ m`.
- `excessMap_fixedKernel_of_le`, `hasDerivAt_excessMap_fixedKernel_of_lt`,
  `hasDerivAt_excessMap_fixedKernel_of_gt`, `strictMonoOn_excessMap_fixedKernel_iff`,
  `not_continuousOn_finalSizeCurve_fixedKernel_iff`: piecewise derivative and jump criterion
  $\mathcal{R}_0 > 1$ for `excessMap (fixedKernel R₀ m)` and `finalSizeCurve (fixedKernel R₀ m)`.
- `exp_fixed_not_convex_global`, `exp_fixed_subthreshold`, `exp_fixed_superthreshold`:
  counterexample to global convexity/concavity across $m > 0$ when $0 < \mathcal{R}_0 \le 1$,
  sharp subthreshold analysis on $[0, \infty)$ and $[m, \infty)$, and superthreshold jump and
  concavity analysis for $\mathcal{R}_0 > 1$.
- `tendsto_fixedCumForce_and_susceptibles_atTop`, `threshold_two_elab`, `threshold_susc`,
  `remark_fixed_at_m_printed_false`, `remark_fixed_at_m_repaired`, `remark_fixed_below_m`:
  second threshold theorems in terms of $\mathcal{R}_0$ and $S^\sharp$, together with the boundary
  and subthreshold solution structure at and below $m$.
- `fixedResistance_intended_domain_witness`: concrete exponential-survival witness verifying all
  superthreshold double-threshold hypotheses and conclusions on genuine model carriers.

## Source correspondence

- `main.tex`, Subsection `subsec:preview`:
  `re:threshold-one-init-force` and `re:threshold-susc` (`(eq:force-cum-final)`--
  `(eq:final-size-sus)`).
- `main.tex`, Section `sec:final-size`:
  `(eq:cum-init-infec-influ-fin)`, `(eq:model-Volt-int-final)`, `(eq:bas-rep-no)`,
  `def:R0interpret`, `re:threshold-one-elab`, `re:threshold-two-elab`, the unnumbered remark on
  lines 913--936, and `(eq:susc-thresh)`.
- `main.tex`, Section `sec:abst-fin-size`: `(eq:F-fixed)`,
  `re:F-R0` (`(eq:F-dist-R0)`), and Subsection `exp:fixed` (`(eq:final-size-curve-fixed)`).

## Formalization Notes

- In the unnumbered remark after `re:threshold-two-elab` (compiled `main.tex`, line 914), the
  displayed equations $0 < x = f(x)$ and $z = f([z - m]_+) + m$ omit the factor $\mathcal{R}_0$;
  see `remark_fixed_at_m_printed_false` and the repaired statement `remark_fixed_at_m_repaired`.
- In Subsection `exp:fixed` (compiled `main.tex`, lines 1521--1525), for $m > 0$ and
  $0 < \mathcal{R}_0 \le 1$ the excess map $E$ is convex on $[m, \infty)$ rather than globally on
  $\mathbb{R}_+ = [0, \infty)$ (its slope drops from $1$ on $[0, m)$ to $1 - \mathcal{R}_0$ at
  $m^+$), and correspondingly the inverse final-size curve $z$ is concave on $[m, \infty)$ rather
  than globally on $[0, \infty)$; see `exp_fixed_not_convex_global` and `exp_fixed_subthreshold`.
-/

public section

namespace Papers.arxiv_2409_17278

open Filter MeasureTheory Set Topology

/-! ### Basic reproduction number and threshold susceptibles -/

/-- When $P(0) = 1$, the expected secondary infections $S_0 \int_0^\infty (P(a) / P(0)) \kappa(a)
\, da$ of a freshly infective host in a resistance-free population of size $S_0$ equals
`basicReproductionNumber S₀ P κ`. -/
theorem basicReproductionNumber_eq_freshInfective {S₀ : ℝ} {P κ : ℝ → ℝ} (hP0 : P 0 = 1) :
    S₀ * (∫ a in Ici (0 : ℝ), (P a / P 0) * κ a) = basicReproductionNumber S₀ P κ := by
  rw [hP0, basicReproductionNumber_def]; simp only [div_one]

/-- When $\int_0^\infty P(a) \kappa(a) \, da > 0$, the threshold susceptible population size
$S^\sharp = (\int_0^\infty P(a) \kappa(a) \, da)^{-1}$ is strictly positive. -/
theorem susceptibleThreshold_pos {P κ : ℝ → ℝ}
    (hPK : 0 < ∫ a in Ici (0 : ℝ), P a * κ a) : 0 < susceptibleThreshold P κ :=
  susceptibleThreshold_def P κ ▸ inv_pos.mpr hPK

/-- When $\int_0^\infty P(a) \kappa(a) \, da > 0$, comparing $\mathcal{R}_0$ against $1$ is
equivalent to comparing $S_0$ against `susceptibleThreshold P κ` in the same order. -/
theorem basicReproductionNumber_cmp_iff (S₀ : ℝ) {P κ : ℝ → ℝ}
    (hPK : 0 < ∫ a in Ici (0 : ℝ), P a * κ a) :
    (basicReproductionNumber S₀ P κ < 1 ↔ S₀ < susceptibleThreshold P κ) ∧
      (basicReproductionNumber S₀ P κ = 1 ↔ S₀ = susceptibleThreshold P κ) ∧
      (1 < basicReproductionNumber S₀ P κ ↔ susceptibleThreshold P κ < S₀) ∧
      (basicReproductionNumber S₀ P κ ≤ 1 ↔ S₀ ≤ susceptibleThreshold P κ) := by
  rw [basicReproductionNumber_def, susceptibleThreshold_def]
  have h1 : (1 : ℝ) = (∫ a in Ici (0 : ℝ), P a * κ a)⁻¹ * ∫ a in Ici (0 : ℝ), P a * κ a :=
    (inv_mul_cancel₀ hPK.ne').symm
  exact ⟨by (conv_lhs => rw [h1]); exact mul_lt_mul_iff_left₀ hPK,
    by (conv_lhs => rw [h1]); exact mul_left_inj' hPK.ne',
    by (conv_lhs => rw [h1]); exact mul_lt_mul_iff_left₀ hPK,
    by (conv_lhs => rw [h1]); exact mul_le_mul_iff_left₀ hPK⟩

/-! ### First threshold theorem -/

/-- When $J_0$ is monotone increasing on $[0, \infty)$ with limit $J_0^\infty \le m$ and
$S_0 \ge 0$, no newly infected hosts cross the resistance $m$: for all $t \ge 0$, $J(t) = J_0(t)$
and $S(t) = S_0 e^{-J_0(t)} \ge S_0 e^{-m}$. -/
theorem threshold_one_elab (ξ : ℝ → ℝ) {J₀ : ℝ → ℝ} {S₀ m J₀_inf t : ℝ}
    (hJ₀_mono : MonotoneOn J₀ (Ici 0)) (hJ₀_lim : Tendsto J₀ atTop (𝓝 J₀_inf))
    (hm : J₀_inf ≤ m) (hS₀ : 0 ≤ S₀) (ht : 0 ≤ t) :
    fixedCumForce ξ m J₀ t = J₀ t ∧
      susceptibles S₀ (fixedCumForce ξ m J₀) t = S₀ * Real.exp (-J₀ t) ∧
      S₀ * Real.exp (-m) ≤ susceptibles S₀ (fixedCumForce ξ m J₀) t := by
  have hJ₀_le_m : ∀ s ≥ 0, J₀ s ≤ m := fun s hs ↦
    (ge_of_tendsto hJ₀_lim (eventually_ge_atTop s |>.mono fun u hu ↦
      hJ₀_mono hs (hs.trans hu) hu)).trans hm
  have hJ : fixedCumForce ξ m J₀ t = J₀ t := fixedCumForce_eq_of_le_resistance hJ₀_le_m ht
  have hS : susceptibles S₀ (fixedCumForce ξ m J₀) t = S₀ * Real.exp (-J₀ t) := by
    rw [susceptibles_apply, hJ]
  exact ⟨hJ, hS, hS ▸ mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (neg_le_neg (hJ₀_le_m t ht))) hS₀⟩

/-! ### Fixed-resistance kernel and excess map -/

/-- The fixed-resistance kernel $F(y) = \mathcal{R}_0 f([y - m]_+)$ vanishes for all $y \le m$. -/
theorem fixedKernel_eq_zero_of_le (R₀ : ℝ) {m y : ℝ} (hy : y ≤ m) : fixedKernel R₀ m y = 0 := by
  rw [fixedKernel_apply, posPart_of_nonpos (sub_nonpos.mpr hy), skellam_zero, mul_zero]

/-- For $m \ge 0$, the fixed-resistance kernel satisfies $F(0) = 0$. -/
theorem fixedKernel_zero_of_nonneg (R₀ : ℝ) {m : ℝ} (hm : 0 ≤ m) : fixedKernel R₀ m 0 = 0 :=
  fixedKernel_eq_zero_of_le R₀ hm

private lemma fixedKernel_of_ge (R₀ : ℝ) {m y : ℝ} (hy : m ≤ y) :
    fixedKernel R₀ m y = R₀ * skellam (y - m) := by
  rw [fixedKernel_apply, posPart_of_nonneg (sub_nonneg.mpr hy)]

/-- The fixed-resistance kernel $y \mapsto \mathcal{R}_0 f([y - m]_+)$ is continuous on
$\mathbb{R}$. -/
theorem continuous_fixedKernel (R₀ m : ℝ) : Continuous (fixedKernel R₀ m) :=
  fixedKernel_def R₀ m ▸ continuous_const.mul (lipschitzWith_skellam_posPart m).continuous

/-- For $\mathcal{R}_0 \ge 0$, `fixedKernel R₀ m` is monotone increasing on $\mathbb{R}$. -/
theorem monotone_fixedKernel {R₀ : ℝ} (hR₀ : 0 ≤ R₀) (m : ℝ) :
    Monotone (fixedKernel R₀ m) := fun _ _ h12 ↦ by
  rw [fixedKernel_apply, fixedKernel_apply]
  exact mul_le_mul_of_nonneg_left (skellam_mono (posPart_mono (sub_le_sub_right h12 m))) hR₀

/-- For $\mathcal{R}_0 \ge 0$, `fixedKernel R₀ m` is bounded above on $[0, \infty)$. -/
theorem bddAbove_image_fixedKernel {R₀ : ℝ} (hR₀ : 0 ≤ R₀) (m : ℝ) :
    BddAbove (fixedKernel R₀ m '' Ici 0) :=
  ⟨R₀, by rintro _ ⟨y, _, rfl⟩; rw [fixedKernel_apply]; exact
    mul_le_of_le_one_right hR₀ (skellam_le_one _)⟩

/-- As $y \to \infty$, the normalized fixed-resistance response $f([y - m]_+)$ converges to $1$. -/
theorem tendsto_skellam_posPart_atTop (m : ℝ) :
    Tendsto (fun y ↦ skellam (posPart (y - m))) atTop (𝓝 1) :=
  (tendsto_skellam_atTop.comp (tendsto_atTop_add_const_right atTop (-m) tendsto_id)).congr' <| by
    filter_upwards [Ici_mem_atTop m] with y hy
    simp only [Function.comp_apply, id_eq, ← sub_eq_add_neg, posPart_of_nonneg (sub_nonneg.mpr hy)]

/-- For $\mathcal{R}_0 \ge 0$, the asymptotic limit of `fixedKernel R₀ m` on $[0, \infty)$ is
$\mathcal{R}_0$. -/
theorem kernelLimit_fixedKernel {R₀ : ℝ} (hR₀ : 0 ≤ R₀) (m : ℝ) :
    kernelLimit (fixedKernel R₀ m) = R₀ :=
  tendsto_nhds_unique
    (tendsto_kernelLimit ((monotone_fixedKernel hR₀ m).monotoneOn (Ici 0))
      (bddAbove_image_fixedKernel hR₀ m))
    (fixedKernel_def R₀ m ▸ by simpa only [mul_one] using
      (tendsto_skellam_posPart_atTop m).const_mul R₀)

/-- For $y \le m$, the fixed-resistance excess map satisfies $E(y) = y$. -/
theorem excessMap_fixedKernel_of_le (R₀ : ℝ) {m y : ℝ} (hy : y ≤ m) :
    excessMap (fixedKernel R₀ m) y = y := by
  rw [excessMap_apply, fixedKernel_eq_zero_of_le R₀ hy, sub_zero]

private lemma excessMap_fixedKernel_of_ge (R₀ : ℝ) {m y : ℝ} (hy : m ≤ y) :
    excessMap (fixedKernel R₀ m) y = y - R₀ * skellam (y - m) := by
  rw [excessMap_apply, fixedKernel_of_ge R₀ hy]

private lemma continuous_excessMap_fixedKernel (R₀ m : ℝ) :
    Continuous (excessMap (fixedKernel R₀ m)) :=
  excessMap_def (fixedKernel R₀ m) ▸ continuous_id.sub (continuous_fixedKernel R₀ m)

/-- For $y < m$, the fixed-resistance excess map $E$ is differentiable at $y$ with $E'(y) = 1$. -/
theorem hasDerivAt_excessMap_fixedKernel_of_lt (R₀ : ℝ) {m y : ℝ} (hy : y < m) :
    HasDerivAt (excessMap (fixedKernel R₀ m)) 1 y :=
  (hasDerivAt_id y).congr_of_eventuallyEq <| by
    filter_upwards [Iio_mem_nhds hy] with u hu using excessMap_fixedKernel_of_le R₀ hu.le

/-- For $y > m$, the fixed-resistance excess map $E$ is differentiable at $y$ with
$E'(y) = 1 - \mathcal{R}_0 e^{m - y}$. -/
theorem hasDerivAt_excessMap_fixedKernel_of_gt (R₀ : ℝ) {m y : ℝ} (hy : m < y) :
    HasDerivAt (excessMap (fixedKernel R₀ m)) (1 - R₀ * Real.exp (m - y)) y := by
  have hsk : HasDerivAt (fun u ↦ skellam (u - m)) (Real.exp (m - y)) y := by
    simpa only [Function.comp_def, id_eq, neg_sub, mul_one] using
      (hasDerivAt_skellam (y - m)).comp y ((hasDerivAt_id y).sub_const m)
  refine ((hasDerivAt_id y).sub (hsk.const_mul R₀)).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hy] with u hu using excessMap_fixedKernel_of_ge R₀ hu.le

/-- For $m \ge 0$, the excess map $E(y) = y - \mathcal{R}_0 f([y - m]_+)$ is strictly increasing on
$[0, \infty)$ if and only if $\mathcal{R}_0 \le 1$. -/
theorem strictMonoOn_excessMap_fixedKernel_iff {R₀ m : ℝ} (hm : 0 ≤ m) :
    StrictMonoOn (excessMap (fixedKernel R₀ m)) (Ici 0) ↔ R₀ ≤ 1 := by
  constructor
  · intro hsm
    by_contra! hgt
    have hR₀_pos : 0 < R₀ := zero_lt_one.trans hgt
    have hlog_pos : 0 < Real.log R₀ := Real.log_pos hgt
    have hlt_y : m < m + Real.log R₀ := lt_add_of_pos_right m hlog_pos
    have hEm_lt := hsm hm (hm.trans hlt_y.le) hlt_y
    rw [excessMap_fixedKernel_of_le R₀ le_rfl, excessMap_fixedKernel_of_ge R₀ hlt_y.le,
      add_sub_cancel_left, skellam_apply, Real.exp_neg, Real.exp_log hR₀_pos] at hEm_lt
    have hmul : R₀ * (1 - R₀⁻¹) = R₀ - 1 := by rw [mul_sub, mul_one, mul_inv_cancel₀ hR₀_pos.ne']
    have hexp := Real.add_one_lt_exp hlog_pos.ne'
    rw [Real.exp_log hR₀_pos] at hexp; linarith
  · intro hle
    have hsm_Ici : StrictMonoOn (excessMap (fixedKernel R₀ m)) (Ici m) := by
      refine strictMonoOn_of_deriv_pos (convex_Ici m)
        (continuous_excessMap_fixedKernel R₀ m).continuousOn fun y hy ↦ ?_
      rw [interior_Ici] at hy
      rw [(hasDerivAt_excessMap_fixedKernel_of_gt R₀ hy).deriv, sub_pos]
      exact (mul_le_of_le_one_left (Real.exp_pos (m - y)).le hle).trans_lt
        (Real.exp_lt_one_iff.mpr (sub_neg.mpr hy))
    intro y₁ _ y₂ _ h12
    rcases le_or_gt y₂ m with hy₂ | hy₂
    · rwa [excessMap_fixedKernel_of_le R₀ (h12.le.trans hy₂), excessMap_fixedKernel_of_le R₀ hy₂]
    · rcases le_or_gt m y₁ with hy₁ | hy₁
      · exact hsm_Ici hy₁ hy₂.le h12
      · calc excessMap (fixedKernel R₀ m) y₁ = y₁ := excessMap_fixedKernel_of_le R₀ hy₁.le
          _ < m := hy₁
          _ = excessMap (fixedKernel R₀ m) m := (excessMap_fixedKernel_of_le R₀ le_rfl).symm
          _ < excessMap (fixedKernel R₀ m) y₂ := hsm_Ici le_rfl hy₂.le hy₂

/-- For $m \ge 0$ and $\mathcal{R}_0 \ge 0$, the final-size curve $z$ for fixed resistance $m$ has
a jump discontinuity on $[0, \infty)$ if and only if $\mathcal{R}_0 > 1$. -/
theorem not_continuousOn_finalSizeCurve_fixedKernel_iff {R₀ m : ℝ} (hm : 0 ≤ m) (hR₀ : 0 ≤ R₀) :
    ¬ ContinuousOn (finalSizeCurve (fixedKernel R₀ m)) (Ici 0) ↔ 1 < R₀ := by
  rw [jump_iff_not_strictMonoOn_excessMap (continuous_fixedKernel R₀ m).continuousOn
      ((monotone_fixedKernel hR₀ m).monotoneOn (Ici 0)) (bddAbove_image_fixedKernel hR₀ m)
      (fixedKernel_zero_of_nonneg R₀ hm),
    strictMonoOn_excessMap_fixedKernel_iff hm, not_le]

/-! ### Convexity and concavity analysis of the fixed-resistance curve -/

private lemma strictConvexOn_excessMap_fixedKernel {R₀ : ℝ} (hR₀ : 0 < R₀) (m : ℝ) :
    StrictConvexOn ℝ (Ici m) (excessMap (fixedKernel R₀ m)) := by
  refine StrictMonoOn.strictConvexOn_of_deriv (convex_Ici m)
    (continuous_excessMap_fixedKernel R₀ m).continuousOn fun y₁ hy₁ y₂ hy₂ h12 ↦ ?_
  rw [interior_Ici] at hy₁ hy₂
  rw [(hasDerivAt_excessMap_fixedKernel_of_gt R₀ hy₁).deriv,
    (hasDerivAt_excessMap_fixedKernel_of_gt R₀ hy₂).deriv, sub_lt_sub_iff_left]
  exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (sub_lt_sub_left h12 m)) hR₀

private lemma convexOn_excessMap_fixedKernel {R₀ : ℝ} (hR₀ : 0 ≤ R₀) (m : ℝ) :
    ConvexOn ℝ (Ici m) (excessMap (fixedKernel R₀ m)) := by
  rcases hR₀.eq_or_lt with rfl | hpos
  · exact (convexOn_id (convex_Ici m)).congr fun y _ ↦ by simp [excessMap_apply, fixedKernel_apply]
  · exact (strictConvexOn_excessMap_fixedKernel hpos m).convexOn

private lemma concaveOn_fixedKernel_Ici {R₀ : ℝ} (hR₀ : 0 ≤ R₀) (m : ℝ) :
    ConcaveOn ℝ (Ici m) (fixedKernel R₀ m) := by
  refine ⟨convex_Ici m, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hxy : m ≤ a * x + b * y := by
    calc m = a * m + b * m := by rw [← add_mul, hab, one_mul]
      _ ≤ a * x + b * y := add_le_add (mul_le_mul_of_nonneg_left hx ha)
          (mul_le_mul_of_nonneg_left hy hb)
  rw [fixedKernel_of_ge R₀ hx, fixedKernel_of_ge R₀ hy, fixedKernel_of_ge R₀ hxy]
  have h := @strictConcaveOn_skellam.concaveOn.2 (x - m) trivial (y - m) trivial a b ha hb hab
  simp only [smul_eq_mul] at h
  rw [show a * (x - m) + b * (y - m) = a * x + b * y - m by linear_combination -m * hab] at h
  exact (by ring : a * (R₀ * skellam (x - m)) + b * (R₀ * skellam (y - m)) =
    R₀ * (a * skellam (x - m) + b * skellam (y - m))).trans_le (mul_le_mul_of_nonneg_left h hR₀)

private lemma finalSizeCurve_fixedKernel_eq_self_of_le {R₀ m x : ℝ} (hR₀ : 0 ≤ R₀)
    (hx : x ∈ Icc 0 m) : finalSizeCurve (fixedKernel R₀ m) x = x :=
  (finalSizeCurve_eq_self_iff (continuous_fixedKernel R₀ m).continuousOn
    ((monotone_fixedKernel hR₀ m).monotoneOn (Ici 0)) (bddAbove_image_fixedKernel hR₀ m)
    (fixedKernel_zero_of_nonneg R₀ (hx.1.trans hx.2)) hx.1).mpr (fixedKernel_eq_zero_of_le R₀ hx.2)

/-- Counterexample to global convexity of $E$ and global concavity of $z$ on $[0, \infty)$ for
$m = 1 > 0$ and $\mathcal{R}_0 = 1 / 2 \in (0, 1]$: `excessMap (fixedKernel (1 / 2) 1)` is not
convex on $[0, \infty)$ and `finalSizeCurve (fixedKernel (1 / 2) 1)` is not concave on
$[0, \infty)$. -/
theorem exp_fixed_not_convex_global :
    ¬ ConvexOn ℝ (Ici 0) (excessMap (fixedKernel (1 / 2) 1)) ∧
      ¬ ConcaveOn ℝ (Ici 0) (finalSizeCurve (fixedKernel (1 / 2) 1)) := by
  set E := excessMap (fixedKernel (1 / 2) 1); set z := finalSizeCurve (fixedKernel (1 / 2) 1)
  have hE0 : E 0 = 0 := excessMap_fixedKernel_of_le (1 / 2) (by norm_num)
  have hE1 : E 1 = 1 := excessMap_fixedKernel_of_le (1 / 2) le_rfl
  have hE2_eq : E 2 = 2 - (1 / 2) * skellam 1 := by
    have h := excessMap_fixedKernel_of_ge (1 / 2) (by norm_num : (1 : ℝ) ≤ 2)
    rwa [show (2 : ℝ) - 1 = 1 by norm_num] at h
  refine ⟨fun hconv ↦ ?_, fun hconc ↦ ?_⟩
  · have hmid := @hconv.2 0 le_rfl 2 (by norm_num) (1 / 2) (1 / 2)
      (by norm_num) (by norm_num) (by norm_num)
    simp only [smul_eq_mul] at hmid
    rw [show (1 / 2 : ℝ) * 0 + (1 / 2) * 2 = 1 by norm_num, hE1, hE0, hE2_eq, skellam_apply] at hmid
    linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)]
  · have hsm : StrictMonoOn E (Ici 0) :=
      (strictMonoOn_excessMap_fixedKernel_iff (by norm_num : (0 : ℝ) ≤ 1)).mpr (by norm_num)
    have hE2_gt1 : 1 < E 2 := hE1 ▸ hsm (by norm_num) (by norm_num) (by norm_num)
    have hE2_lt2 : E 2 < 2 := by rw [hE2_eq]; linarith [skellam_pos (by norm_num : (0 : ℝ) < 1)]
    have hE2_pos : 0 < E 2 := zero_lt_one.trans hE2_gt1
    have hz0 : z 0 = 0 := finalSizeCurve_zero (fixedKernel_zero_of_nonneg (1 / 2) (by norm_num))
    have hz1 : z 1 = 1 :=
      finalSizeCurve_fixedKernel_eq_self_of_le (by norm_num) ⟨by norm_num, le_rfl⟩
    have hzE2 : z (E 2) = 2 :=
      finalSizeCurve_comp_excessMap (continuous_fixedKernel (1 / 2) 1).continuousOn
        ((monotone_fixedKernel (by norm_num) 1).monotoneOn (Ici 0))
        (bddAbove_image_fixedKernel (by norm_num) 1)
        (fixedKernel_zero_of_nonneg (1 / 2) (by norm_num)) hsm (by norm_num)
    set b := 1 / E 2
    have hb_lt1 : b < 1 := (div_lt_one hE2_pos).mpr hE2_gt1
    have hle := @hconc.2 0 le_rfl (E 2) hE2_pos.le (1 - b) b (sub_nonneg.mpr hb_lt1.le)
      (div_nonneg zero_le_one hE2_pos.le) (by ring)
    simp only [smul_eq_mul] at hle
    rw [show (1 - b) * 0 + b * E 2 = 1 by dsimp [b]; field_simp; ring,
      hz0, hz1, hzE2, mul_zero, zero_add] at hle
    have hmul := mul_le_mul_of_nonneg_right hle hE2_pos.le
    rw [show b * 2 * E 2 = 2 by dsimp [b]; field_simp, one_mul] at hmul
    linarith

/-- Sharp subthreshold properties of the fixed-resistance model ($m \ge 0$, $0 \le \mathcal{R}_0
\le 1$): $E$ and $z$ are strictly increasing, continuous mutual inverses on $[0, \infty)$ with
$z(x) = x$ on $[0, m]$, while on $[m, \infty)$ the excess map $E$ is convex (strictly convex if
$\mathcal{R}_0 > 0$) and the final-size curve $z$ is concave (strictly concave if
$\mathcal{R}_0 > 0$). -/
theorem exp_fixed_subthreshold {R₀ m : ℝ} (hm : 0 ≤ m) (hR₀_nn : 0 ≤ R₀) (hR₀_le : R₀ ≤ 1) :
    let E := excessMap (fixedKernel R₀ m); let z := finalSizeCurve (fixedKernel R₀ m)
    StrictMonoOn E (Ici 0) ∧ InvOn z E (Ici 0) (Ici 0) ∧ StrictMonoOn z (Ici 0) ∧
      ContinuousOn z (Ici 0) ∧ (∀ x ∈ Icc 0 m, z x = x) ∧ ConvexOn ℝ (Ici m) E ∧
      (0 < R₀ → StrictConvexOn ℝ (Ici m) E) ∧ ConcaveOn ℝ (Ici m) z ∧
      (0 < R₀ → StrictConcaveOn ℝ (Ici m) z) := by
  intro E z
  have hF_cont : ContinuousOn (fixedKernel R₀ m) (Ici 0) :=
    (continuous_fixedKernel R₀ m).continuousOn
  have hF_mono := (monotone_fixedKernel hR₀_nn m).monotoneOn (Ici 0)
  have hF_bdd := bddAbove_image_fixedKernel hR₀_nn m
  have hF0 := fixedKernel_zero_of_nonneg R₀ hm
  have hE_sm : StrictMonoOn E (Ici 0) := (strictMonoOn_excessMap_fixedKernel_iff hm).mpr hR₀_le
  have hz_sm : StrictMonoOn z (Ici 0) := strictMonoOn_finalSizeCurve hF_cont hF_mono hF_bdd hF0
  refine ⟨hE_sm, invOn_finalSizeCurve_excessMap hF_cont hF_mono hF_bdd hF0 hE_sm, hz_sm,
    (strictMonoOn_excessMap_iff_continuousOn_finalSizeCurve hF_cont hF_mono hF_bdd hF0).mp hE_sm,
    fun x hx ↦ finalSizeCurve_fixedKernel_eq_self_of_le hR₀_nn hx,
    convexOn_excessMap_fixedKernel hR₀_nn m, fun hpos ↦ strictConvexOn_excessMap_fixedKernel hpos m,
    (concaveOn_finalSizeCurve_Ici hF_mono hF_bdd hF0 hm (concaveOn_fixedKernel_Ici hR₀_nn m)).1,
    fun hpos ↦ ⟨convex_Ici m, fun x₁ hx₁ x₂ hx₂ hne a b ha hb hab ↦ ?_⟩⟩
  simp only [smul_eq_mul]
  have hz₁_m : m ≤ z x₁ := hx₁.trans (le_finalSizeCurve hF_mono hF_bdd hF0 (hm.trans hx₁))
  have hz₂_m : m ≤ z x₂ := hx₂.trans (le_finalSizeCurve hF_mono hF_bdd hF0 (hm.trans hx₂))
  have hz_ne : z x₁ ≠ z x₂ := fun heq ↦ hne (hz_sm.injOn (hm.trans hx₁) (hm.trans hx₂) heq)
  have hcomb_0 : 0 ≤ a * x₁ + b * x₂ := by nlinarith [mem_Ici.mp hx₁, mem_Ici.mp hx₂]
  have hE_lt : E (a * z x₁ + b * z x₂) < E (z (a * x₁ + b * x₂)) := by
    have hsc := (strictConvexOn_excessMap_fixedKernel hpos m).2 hz₁_m hz₂_m hz_ne ha hb hab
    simp only [smul_eq_mul] at hsc
    rwa [excessMap_finalSizeCurve hF_cont hF_mono hF_bdd hF0 (hm.trans hx₁),
      excessMap_finalSizeCurve hF_cont hF_mono hF_bdd hF0 (hm.trans hx₂),
      ← excessMap_finalSizeCurve hF_cont hF_mono hF_bdd hF0 hcomb_0] at hsc
  by_contra! hge
  exact hE_lt.not_ge (hE_sm.monotoneOn (finalSizeCurve_nonneg hF_mono hF_bdd hF0 hcomb_0)
    (mem_Ici.mpr (by nlinarith)) hge)

/-- Superthreshold structure of the fixed-resistance excess map and final-size curve ($m \ge 0$,
$\mathcal{R}_0 > 1$): $E(y) = y$ on $[0, m]$, $E$ is strictly convex on $[m, \infty)$, strictly
decreasing on $[m, m + \log \mathcal{R}_0]$, and strictly increasing on
$[m + \log \mathcal{R}_0, \infty)$ with $E(y) \to \infty$;
$y_1 = m + \mathrm{skellamRoot}(\mathcal{R}_0)$ is the unique $y > m$ solving $E(y) = m$; $E$ maps
$[0, m] \cup (y_1, \infty)$ bijectively onto $[0, \infty)$; and $z(x) = x$ on $[0, m]$ while
$z(x) > y_1$ solves $E(z(x)) = x$ and is strictly concave on $[m, \infty)$ (hence concave on
$(m, \infty)$). -/
theorem exp_fixed_superthreshold {R₀ m : ℝ} (hm : 0 ≤ m) (hR₀ : 1 < R₀) :
    let E := excessMap (fixedKernel R₀ m); let z := finalSizeCurve (fixedKernel R₀ m)
    let y₁ := m + skellamRoot R₀
    (∀ y ∈ Icc 0 m, E y = y) ∧ StrictConvexOn ℝ (Ici m) E ∧
      StrictAntiOn E (Icc m (m + Real.log R₀)) ∧ StrictMonoOn E (Ici (m + Real.log R₀)) ∧
      Tendsto E atTop atTop ∧ (m < y₁ ∧ E y₁ = m ∧ ∀ y > m, E y = m → y = y₁) ∧
      InjOn E (Icc 0 m ∪ Ioi y₁) ∧ E '' (Icc 0 m ∪ Ioi y₁) = Ici 0 ∧
      ((∀ x ∈ Icc 0 m, z x = x) ∧ ∀ x > m, y₁ < z x ∧ E (z x) = x) ∧
      ConcaveOn ℝ (Ioi m) z ∧ StrictConcaveOn ℝ (Ici m) z := by
  intro E z y₁
  have hR₀_pos : 0 < R₀ := zero_lt_one.trans hR₀
  have hF_cont : ContinuousOn (fixedKernel R₀ m) (Ici 0) :=
    (continuous_fixedKernel R₀ m).continuousOn
  have hF_mono := (monotone_fixedKernel hR₀_pos.le m).monotoneOn (Ici 0)
  have hF_bdd := bddAbove_image_fixedKernel hR₀_pos.le m
  have hF0 := fixedKernel_zero_of_nonneg R₀ hm; have hlog_pos : 0 < Real.log R₀ := Real.log_pos hR₀
  have hE_anti : StrictAntiOn E (Icc m (m + Real.log R₀)) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc m (m + Real.log R₀))
      (continuous_excessMap_fixedKernel R₀ m).continuousOn fun y hy ↦ ?_
    rw [interior_Icc] at hy; rw [(hasDerivAt_excessMap_fixedKernel_of_gt R₀ hy.1).deriv, sub_neg]
    have hexp := Real.exp_lt_exp.mpr (by linarith [hy.2] : -Real.log R₀ < m - y)
    rw [Real.exp_neg, Real.exp_log hR₀_pos] at hexp
    exact (mul_inv_cancel₀ hR₀_pos.ne').symm.trans_lt (mul_lt_mul_of_pos_left hexp hR₀_pos)
  have hE_mono_log : StrictMonoOn E (Ici (m + Real.log R₀)) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici (m + Real.log R₀))
      (continuous_excessMap_fixedKernel R₀ m).continuousOn fun y hy ↦ ?_
    rw [interior_Ici, mem_Ioi] at hy
    rw [(hasDerivAt_excessMap_fixedKernel_of_gt R₀ (by linarith : m < y)).deriv, sub_pos]
    have hexp := Real.exp_lt_exp.mpr (by linarith : m - y < -Real.log R₀)
    rw [Real.exp_neg, Real.exp_log hR₀_pos] at hexp
    exact (mul_lt_mul_of_pos_left hexp hR₀_pos).trans_eq (mul_inv_cancel₀ hR₀_pos.ne')
  have hy₁_gt : m < y₁ := lt_add_of_pos_right m (skellamRoot_pos hR₀)
  have hEy₁ : E y₁ = m := by
    dsimp only [E, y₁]; rw [excessMap_fixedKernel_of_ge R₀ hy₁_gt.le, add_sub_cancel_left,
      ← skellamRoot_eq hR₀, add_sub_cancel_right]
  have hy₁_uniq : ∀ y > m, E y = m → y = y₁ := fun y hy hEy ↦ by
    dsimp only [E] at hEy; rw [excessMap_fixedKernel_of_ge R₀ hy.le] at hEy
    dsimp only [y₁]; linarith [skellamRoot_unique hR₀ (sub_pos.mpr hy) (by linarith)]
  have hlog_lt_y₁ : m + Real.log R₀ < y₁ := by
    by_contra! hle
    have hlt := hE_anti ⟨le_rfl, le_add_of_nonneg_right hlog_pos.le⟩ ⟨hy₁_gt.le, hle⟩ hy₁_gt
    rw [hEy₁, show E m = m from excessMap_fixedKernel_of_le R₀ le_rfl] at hlt; exact lt_irrefl m hlt
  have hE_sm_y₁ : StrictMonoOn E (Ici y₁) := hE_mono_log.mono (Ici_subset_Ici.mpr hlog_lt_y₁.le)
  have hz_gt_m : ∀ x > m, y₁ < z x ∧ E (z x) = x := fun x hx ↦ by
    have hx0 : 0 ≤ x := hm.trans hx.le
    have hEz : E (z x) = x := excessMap_finalSizeCurve hF_cont hF_mono hF_bdd hF0 hx0
    have hzx_gt_m : m < z x := hx.trans_le (le_finalSizeCurve hF_mono hF_bdd hF0 hx0)
    refine ⟨?_, hEz⟩; by_contra! hle
    rcases le_or_gt (z x) (m + Real.log R₀) with hz_log | hz_log
    · have hlt := hE_anti ⟨le_rfl, le_add_of_nonneg_right hlog_pos.le⟩ ⟨hzx_gt_m.le, hz_log⟩
        hzx_gt_m
      rw [hEz, show E m = m from excessMap_fixedKernel_of_le R₀ le_rfl] at hlt; exact hx.not_gt hlt
    · have hle_E := hE_mono_log.monotoneOn hz_log.le hlog_lt_y₁.le hle
      rw [hEz, hEy₁] at hle_E; exact hx.not_ge hle_E
  have hinj : InjOn E (Icc 0 m ∪ Ioi y₁) := by
    rintro u (hu | hu) v (hv | hv) huv
    · dsimp only [E] at huv
      rwa [excessMap_fixedKernel_of_le R₀ hu.2, excessMap_fixedKernel_of_le R₀ hv.2] at huv
    · linarith [(excessMap_fixedKernel_of_le R₀ hu.2).trans_le hu.2,
        hEy₁ ▸ hE_sm_y₁ le_rfl hv.le hv]
    · linarith [hEy₁ ▸ hE_sm_y₁ le_rfl hu.le hu,
        (excessMap_fixedKernel_of_le R₀ hv.2).trans_le hv.2]
    · exact hE_sm_y₁.injOn hu.le hv.le huv
  have himg : E '' (Icc 0 m ∪ Ioi y₁) = Ici 0 := Subset.antisymm
    (by rintro _ ⟨u, hu | hu, rfl⟩
        · rw [show E u = u from excessMap_fixedKernel_of_le R₀ hu.2]; exact hu.1
        · exact hm.trans (hEy₁ ▸ hE_sm_y₁ le_rfl hu.le hu).le)
    fun x hx ↦ (le_or_gt x m).elim
      (fun hxm ↦ ⟨x, Or.inl ⟨hx, hxm⟩, excessMap_fixedKernel_of_le R₀ hxm⟩)
      fun hxm ↦ ⟨z x, Or.inr (hz_gt_m x hxm).1, (hz_gt_m x hxm).2⟩
  have hsc_E : StrictConvexOn ℝ (Ici m) E := strictConvexOn_excessMap_fixedKernel hR₀_pos m
  have hz_sconc : StrictConcaveOn ℝ (Ici m) z := by
    refine ⟨convex_Ici m, fun x₁ hx₁ x₂ hx₂ hne a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]; set g : ℝ → ℝ := fun x ↦ if x = m then y₁ else z x
    have hg_prop : ∀ x ∈ Ici m, y₁ ≤ g x ∧ E (g x) = x ∧ z x ≤ g x := fun x hx ↦ by
      by_cases hxm : x = m
      · subst hxm; simp only [g, ↓reduceIte, le_rfl, hEy₁, true_and]
        exact (finalSizeCurve_fixedKernel_eq_self_of_le hR₀_pos.le ⟨hm, le_rfl⟩).trans_le hy₁_gt.le
      · have hgt : m < x := lt_of_le_of_ne hx (Ne.symm hxm)
        simp only [g, hxm, ↓reduceIte]; exact ⟨(hz_gt_m x hgt).1.le, (hz_gt_m x hgt).2, le_rfl⟩
    have hcomb_gt : m < a * x₁ + b * x₂ := by
      rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith [mem_Ici.mp hx₁, mem_Ici.mp hx₂]
    have hg₁ := hg_prop x₁ hx₁; have hg₂ := hg_prop x₂ hx₂
    have hg_ne : g x₁ ≠ g x₂ := fun heq ↦ hne (by rw [← hg₁.2.1, heq, hg₂.2.1])
    have hsc := hsc_E.2 (hy₁_gt.le.trans hg₁.1) (hy₁_gt.le.trans hg₂.1) hg_ne ha hb hab
    simp only [smul_eq_mul] at hsc; rw [hg₁.2.1, hg₂.2.1, ← (hz_gt_m _ hcomb_gt).2] at hsc
    have hlt_comb : a * g x₁ + b * g x₂ < z (a * x₁ + b * x₂) := by
      by_contra! hge
      exact hsc.not_ge (hE_sm_y₁.monotoneOn (hz_gt_m _ hcomb_gt).1.le
        (mem_Ici.mpr (by nlinarith [hg₁.1, hg₂.1])) hge)
    exact (add_le_add (mul_le_mul_of_nonneg_left hg₁.2.2 ha.le)
      (mul_le_mul_of_nonneg_left hg₂.2.2 hb.le)).trans_lt hlt_comb
  exact ⟨fun y hy ↦ excessMap_fixedKernel_of_le R₀ hy.2, hsc_E, hE_anti, hE_mono_log,
    tendsto_excessMap_atTop hF_bdd, ⟨hy₁_gt, hEy₁, hy₁_uniq⟩, hinj, himg,
    ⟨fun x hx ↦ finalSizeCurve_fixedKernel_eq_self_of_le hR₀_pos.le hx, hz_gt_m⟩,
    ⟨convex_Ioi m, fun _ hx _ hy ↦ hz_sconc.concaveOn.2 hx.le hy.le⟩, hz_sconc⟩

/-! ### Second threshold theorems and boundary remarks -/

private lemma continuous_finalSusceptibles (S₀ : ℝ) : Continuous (finalSusceptibles S₀) :=
  finalSusceptibles_def ▸ continuous_const.mul (Real.continuous_exp.comp continuous_neg)

private lemma integrableOn_infectivityKernel {S₀ : ℝ} {P κ : ℝ → ℝ}
    (hPK_int : IntegrableOn (fun a ↦ P a * κ a) (Ici 0) volume) :
    IntegrableOn (infectivityKernel S₀ P κ) (Ici 0) volume :=
  (show (fun a ↦ S₀ * (P a * κ a)) = infectivityKernel S₀ P κ from
    funext fun a ↦ by rw [infectivityKernel_apply, mul_assoc]) ▸ (hPK_int.const_mul S₀)

/-- Asymptotic convergence of `fixedCumForce ξ m J₀` and `susceptibles S₀ (fixedCumForce ξ m J₀)`
as $t \to \infty$ to `finalSizeCurve (fixedKernel R₀ m) J₀_inf` and
`finalSusceptibles S₀ (finalSizeCurve (fixedKernel R₀ m) J₀_inf)`. -/
theorem tendsto_fixedCumForce_and_susceptibles_atTop {ξ J₀ : ℝ → ℝ} {S₀ m J₀_inf : ℝ}
    (hξ_nonneg : ∀ a ≥ 0, 0 ≤ ξ a) (hξ_int : IntegrableOn ξ (Ici 0) volume)
    (hJ₀_cont : ContinuousOn J₀ (Ici 0)) (hJ₀_mono : MonotoneOn J₀ (Ici 0))
    (hJ₀_lim : Tendsto J₀ atTop (𝓝 J₀_inf)) :
    let R₀ := ∫ a in Ici (0 : ℝ), ξ a
    let J_inf := finalSizeCurve (fixedKernel R₀ m) J₀_inf
    Tendsto (fixedCumForce ξ m J₀) atTop (𝓝 J_inf) ∧
      J_inf = fixedKernel R₀ m J_inf + J₀_inf ∧
      Tendsto (susceptibles S₀ (fixedCumForce ξ m J₀)) atTop (𝓝 (finalSusceptibles S₀ J_inf)) := by
  intro R₀ J_inf
  obtain ⟨hJ_lim, hJ_fp⟩ := tendsto_fixedCumForce_atTop (m := m) hξ_nonneg hξ_int hJ₀_cont
    hJ₀_mono hJ₀_lim
  exact ⟨hJ_lim, hJ_fp, by simpa only [susceptibles_def, Function.comp_def,
    finalSusceptibles_apply] using ((continuous_finalSusceptibles S₀).tendsto J_inf).comp hJ_lim⟩

/-- Second threshold theorem for fixed resistance $m \ge 0$ and $\mathcal{R}_0 \ge 0$: for every
$z_0 > m$, $z(z_0) > m$ is the unique solution $u > m$ of $u = \mathcal{R}_0 f(u - m) + z_0$ (with
$z(z_0) > z_0$ when $\mathcal{R}_0 > 0$), $z$ is concave and continuous on $(m, \infty)$,
$z(z_0) \to \infty$ and $z(z_0) - z_0 \to \mathcal{R}_0$ as $z_0 \to \infty$; if
$\mathcal{R}_0 \le 1$, then $z(z_0) \to m$ and $S^\infty \to S_0 e^{-m}$ as $z_0 \to m^+$; whereas
if $\mathcal{R}_0 > 1$, then with $x = \mathrm{skellamRoot}(\mathcal{R}_0)$ every $z_0 > m$
satisfies $z(z_0) > m + x$ and $S^\infty \le S_0 e^{-(m + x)}$ (for $S_0 \ge 0$), and
$z(z_0) \to m + x$ and $S^\infty \to S_0 e^{-(m + x)}$ as $z_0 \to m^+$. -/
theorem threshold_two_elab {R₀ m : ℝ} (hm : 0 ≤ m) (hR₀ : 0 ≤ R₀) :
    let z := finalSizeCurve (fixedKernel R₀ m)
    (∀ z₀ > m, m < z z₀ ∧ (0 < R₀ → z₀ < z z₀) ∧
        ∃! u : ℝ, m < u ∧ u = R₀ * skellam (u - m) + z₀) ∧
      (ConcaveOn ℝ (Ioi m) z ∧ ContinuousOn z (Ioi m)) ∧
      (Tendsto z atTop atTop ∧ Tendsto (fun z₀ ↦ z z₀ - z₀) atTop (𝓝 R₀)) ∧
      (R₀ ≤ 1 → ∀ S₀ : ℝ, Tendsto z (𝓝[>] m) (𝓝 m) ∧
        Tendsto (fun z₀ ↦ finalSusceptibles S₀ (z z₀)) (𝓝[>] m) (𝓝 (S₀ * Real.exp (-m)))) ∧
      (1 < R₀ → let x := skellamRoot R₀
        (∃! u : ℝ, 0 < u ∧ u = R₀ * skellam u) ∧
          (∀ z₀ > m, m + x < z z₀ ∧ ∀ {S₀ : ℝ}, 0 ≤ S₀ →
            finalSusceptibles S₀ (z z₀) ≤ S₀ * Real.exp (-(m + x))) ∧
          ∀ S₀ : ℝ, Tendsto z (𝓝[>] m) (𝓝 (m + x)) ∧
            Tendsto (fun z₀ ↦ finalSusceptibles S₀ (z z₀)) (𝓝[>] m)
              (𝓝 (S₀ * Real.exp (-(m + x))))) := by
  intro z
  have hF_cont : ContinuousOn (fixedKernel R₀ m) (Ici 0) :=
    (continuous_fixedKernel R₀ m).continuousOn
  have hF_mono := (monotone_fixedKernel hR₀ m).monotoneOn (Ici 0)
  have hF_bdd := bddAbove_image_fixedKernel hR₀ m
  have hF0 := fixedKernel_zero_of_nonneg R₀ hm
  have hz_gt : ∀ z₀ > m, m < z z₀ ∧ (0 < R₀ → z₀ < z z₀) ∧
      ∃! u : ℝ, m < u ∧ u = R₀ * skellam (u - m) + z₀ := fun z₀ hz₀ ↦ by
    have hz₀_nn : 0 ≤ z₀ := hm.trans hz₀.le
    have hm_lt : m < z z₀ := hz₀.trans_le (le_finalSizeCurve hF_mono hF_bdd hF0 hz₀_nn)
    have hfp : z z₀ = R₀ * skellam (z z₀ - m) + z₀ := by
      have h := finalSizeCurve_eq hF_cont hF_mono hF_bdd hF0 hz₀_nn
      rwa [fixedKernel_of_ge R₀ hm_lt.le] at h
    refine ⟨hm_lt, fun hpos ↦ by linarith [mul_pos hpos (skellam_pos (sub_pos.mpr hm_lt))],
      z z₀, ⟨hm_lt, hfp⟩, fun u ⟨hu_gt, hu_eq⟩ ↦ ?_⟩
    have hdiv : ∀ {w : ℝ}, 0 < w → w = R₀ * skellam w + (z₀ - m) →
        R₀ * (skellam w / w) + (z₀ - m) / w = 1 := fun {w} hw heq ↦ by
      rw [← mul_div_assoc, ← add_div, ← heq, div_self hw.ne']
    have hanti : StrictAntiOn (fun w ↦ R₀ * (skellam w / w) + (z₀ - m) / w) (Ioi 0) :=
      fun a ha b hb hab ↦ by
        linarith [mul_le_mul_of_nonneg_left (strictAntiOn_skellam_div ha hb hab).le hR₀,
          div_lt_div_of_pos_left (sub_pos.mpr hz₀) ha hab]
    linarith [hanti.injOn (sub_pos.mpr hu_gt) (sub_pos.mpr hm_lt)
      ((hdiv (sub_pos.mpr hu_gt) (by linarith)).trans
        (hdiv (sub_pos.mpr hm_lt) (by linarith)).symm)]
  have hconc_Ici := concaveOn_finalSizeCurve_Ici hF_mono hF_bdd hF0 hm
    (concaveOn_fixedKernel_Ici hR₀ m)
  have hsub : R₀ ≤ 1 → ∀ S₀ : ℝ, Tendsto z (𝓝[>] m) (𝓝 m) ∧
      Tendsto (fun z₀ ↦ finalSusceptibles S₀ (z z₀)) (𝓝[>] m) (𝓝 (S₀ * Real.exp (-m))) := by
    intro hle S₀
    have hsub_all := exp_fixed_subthreshold hm hR₀ hle
    have hcwa : ContinuousWithinAt z (Ici 0) m := hsub_all.2.2.2.1 m hm
    rw [ContinuousWithinAt, show z m = m from hsub_all.2.2.2.2.1 m ⟨hm, le_rfl⟩] at hcwa
    have hlim_z := hcwa.mono_left
      (nhdsWithin_mono m (s := Ioi m) fun u hu ↦ hm.trans (mem_Ioi.mp hu).le)
    exact ⟨hlim_z, by simpa only [Function.comp_def, finalSusceptibles_apply] using
      ((continuous_finalSusceptibles S₀).tendsto m).comp hlim_z⟩
  refine ⟨hz_gt, ⟨⟨convex_Ioi m, fun _ hx _ hy ↦ hconc_Ici.1.2 hx.le hy.le⟩, hconc_Ici.2⟩,
    ⟨tendsto_finalSizeCurve_atTop hF_mono hF_bdd hF0, kernelLimit_fixedKernel hR₀ m ▸
      tendsto_finalSizeCurve_sub_id_atTop hF_cont hF_mono hF_bdd hF0⟩, hsub, fun hgt ↦ ?_⟩
  intro x
  have hsup := exp_fixed_superthreshold hm hgt
  have hbound : ∀ z₀ > m, m + x < z z₀ ∧ ∀ {S₀ : ℝ}, 0 ≤ S₀ →
      finalSusceptibles S₀ (z z₀) ≤ S₀ * Real.exp (-(m + x)) := fun z₀ hz₀ ↦ by
    have hlt : m + x < z z₀ := (hsup.2.2.2.2.2.2.2.2.1.2 z₀ hz₀).1
    exact ⟨hlt, fun {S₀} hS₀ ↦ finalSusceptibles_apply S₀ (z z₀) ▸
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hlt.le)) hS₀⟩
  refine ⟨existsUnique_pos_skellam_fixedPoint hgt, hbound, fun S₀ ↦ ?_⟩
  have hne : (Ioo m (m + 1)).Nonempty := ⟨m + 1 / 2, by linarith, by linarith⟩
  have hbdd_Ioo : BddBelow (z '' Ioo m (m + 1)) :=
    ⟨m + x, by rintro _ ⟨u, hu, rfl⟩; exact (hbound u hu.1).1.le⟩
  set R := sInf (z '' Ioo m (m + 1))
  have hmono_Ioo : MonotoneOn z (Ioo m (m + 1)) :=
    (monotoneOn_finalSizeCurve hF_mono hF_bdd hF0).mono fun u hu ↦ hm.trans hu.1.le
  have hlim_R : Tendsto z (𝓝[>] m) (𝓝 R) := hmono_Ioo.tendsto_nhdsWithin_Ioo_right hne hbdd_Ioo
  have hmx_le_R : m + x ≤ R :=
    le_csInf (hne.image _) (by rintro _ ⟨u, hu, rfl⟩; exact (hbound u hu.1).1.le)
  have hER_eq : excessMap (fixedKernel R₀ m) R = m := tendsto_nhds_unique
    (((continuous_excessMap_fixedKernel R₀ m).tendsto R).comp hlim_R)
    ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).congr' (by
      filter_upwards [self_mem_nhdsWithin] with u (hu : m < u)
      exact (excessMap_finalSizeCurve hF_cont hF_mono hF_bdd hF0 (hm.trans hu.le)).symm))
  have hR_eq : R = m + x :=
    hsup.2.2.2.2.2.1.2.2 R ((lt_add_of_pos_right m (skellamRoot_pos hgt)).trans_le hmx_le_R) hER_eq
  rw [hR_eq] at hlim_R
  exact ⟨hlim_R, by simpa only [Function.comp_def, finalSusceptibles_apply] using
    ((continuous_finalSusceptibles S₀).tendsto (m + x)).comp hlim_R⟩

/-- Susceptible-threshold theorem comparing the initial susceptible host population $S_0 > 0$
against $S^\sharp = \mathrm{susceptibleThreshold}(P, \kappa) > 0$: connects the Volterra trajectory
$J(t)$ and $S(t)$ to their limits $z(z_0)$ and $S(\infty) = S_0 e^{-z(z_0)}$, establishes
$z(z_0) > z_0 > m$ and concavity of $z$ on $(m, \infty)$, and characterizes the continuous regime
($S_0 \le S^\sharp$) versus the jump regime ($S_0 > S^\sharp$, with positive jump size
$x = \mathrm{skellamRoot}(\mathcal{R}_0)$). -/
theorem threshold_susc {S₀ m : ℝ} {P κ : ℝ → ℝ} (hS₀ : 0 < S₀) (hm : 0 ≤ m)
    (hP_nonneg : ∀ a ≥ 0, 0 ≤ P a) (hκ_nonneg : ∀ a ≥ 0, 0 ≤ κ a)
    (hPK_int : IntegrableOn (fun a ↦ P a * κ a) (Ici 0) volume)
    (hPK_pos : 0 < ∫ a in Ici (0 : ℝ), P a * κ a) :
    let R₀ := basicReproductionNumber S₀ P κ; let z := finalSizeCurve (fixedKernel R₀ m)
    let S_sharp := susceptibleThreshold P κ
    (∀ {J₀ : ℝ → ℝ} {z₀ : ℝ}, ContinuousOn J₀ (Ici 0) → MonotoneOn J₀ (Ici 0) →
        Tendsto J₀ atTop (𝓝 z₀) →
        Tendsto (fixedCumForce (infectivityKernel S₀ P κ) m J₀) atTop (𝓝 (z z₀)) ∧
          Tendsto (susceptibles S₀ (fixedCumForce (infectivityKernel S₀ P κ) m J₀)) atTop
            (𝓝 (finalSusceptibles S₀ (z z₀)))) ∧
      0 < S_sharp ∧ ((∀ z₀ > m, z₀ < z z₀) ∧ ConcaveOn ℝ (Ioi m) z) ∧
      (S₀ ≤ S_sharp → Tendsto z (𝓝[>] m) (𝓝[>] m) ∧
        Tendsto (fun z₀ ↦ finalSusceptibles S₀ (z z₀)) (𝓝[>] m) (𝓝 (S₀ * Real.exp (-m)))) ∧
      (S_sharp < S₀ → ∃ x > 0, x = R₀ * skellam x ∧
        (∀ z₀ > m, m + x ≤ z z₀ ∧ finalSusceptibles S₀ (z z₀) ≤ S₀ * Real.exp (-(m + x))) ∧
        Tendsto z (𝓝[>] m) (𝓝 (m + x)) ∧
        Tendsto (fun z₀ ↦ finalSusceptibles S₀ (z z₀)) (𝓝[>] m)
          (𝓝 (S₀ * Real.exp (-(m + x))))) := by
  intro R₀ z S_sharp
  have hR₀_pos : 0 < R₀ := by
    dsimp [R₀]; rw [basicReproductionNumber_def]; exact mul_pos hS₀ hPK_pos
  have ht2 := threshold_two_elab hm hR₀_pos.le
  have hcmp := basicReproductionNumber_cmp_iff S₀ hPK_pos
  have hξ_nn : ∀ a ≥ 0, 0 ≤ infectivityKernel S₀ P κ a := fun a ha ↦
    infectivityKernel_apply S₀ P κ a ▸ mul_nonneg (mul_nonneg hS₀.le (hP_nonneg a ha))
      (hκ_nonneg a ha)
  refine ⟨fun {J₀ z₀} hJ₀_c hJ₀_m hJ₀_l ↦ ?_, susceptibleThreshold_pos hPK_pos,
    ⟨fun z₀ hz₀ ↦ (ht2.1 z₀ hz₀).2.1 hR₀_pos, ht2.2.1.1⟩, fun hle ↦ ?_, fun hgt ↦ ?_⟩
  · have hv := tendsto_fixedCumForce_and_susceptibles_atTop (S₀ := S₀) (m := m)
      hξ_nn (integrableOn_infectivityKernel hPK_int) hJ₀_c hJ₀_m hJ₀_l
    rw [integral_infectivityKernel] at hv; exact ⟨hv.1, hv.2.2⟩
  · have hlim := ht2.2.2.2.1 (hcmp.2.2.2.mpr hle) S₀
    refine ⟨tendsto_nhdsWithin_iff.mpr ⟨hlim.1, ?_⟩, hlim.2⟩
    filter_upwards [self_mem_nhdsWithin] with z₀ hz₀ using (ht2.1 z₀ hz₀).1
  · have hR₀_gt : 1 < R₀ := hcmp.2.2.1.mpr hgt
    have hc := ht2.2.2.2.2 hR₀_gt
    exact ⟨skellamRoot R₀, skellamRoot_pos hR₀_gt, skellamRoot_eq hR₀_gt,
      fun z₀ hz₀ ↦ ⟨(hc.2.1 z₀ hz₀).1.le, (hc.2.1 z₀ hz₀).2 hS₀.le⟩, hc.2.2 S₀⟩

/-- Counterexample to the literal equations $0 < x = f(x)$ and $z = f([z - m]_+) + m$ printed in
the remark following the second threshold theorem (where the factor $\mathcal{R}_0$ is omitted): no
$x > 0$ solves $x = f(x)$, and for $\mathcal{R}_0 > 1$ the point
$z = m + \mathrm{skellamRoot}(\mathcal{R}_0)$ does not solve $z = f([z - m]_+) + m$. -/
theorem remark_fixed_at_m_printed_false :
    (¬ ∃ x > 0, x = skellam x) ∧ ∀ {R₀ m : ℝ}, 1 < R₀ →
      m + skellamRoot R₀ ≠ skellam (posPart (m + skellamRoot R₀ - m)) + m := by
  refine ⟨fun ⟨x, hx, heq⟩ ↦ (skellam_lt_self hx).ne' heq, fun {R₀ m} hR₀ heq ↦ ?_⟩
  have hx_pos : 0 < skellamRoot R₀ := skellamRoot_pos hR₀
  rw [add_sub_cancel_left, posPart_of_nonneg hx_pos.le] at heq
  exact (skellam_lt_self hx_pos).ne' (by linarith)

/-- Repaired boundary solution set at $z_0 = m$ for $m \ge 0$ and $\mathcal{R}_0 > 1$: the
nonnegative solutions of $z = \mathcal{R}_0 f([z - m]_+) + m$ are precisely $m$ and
$m + \mathrm{skellamRoot}(\mathcal{R}_0)$, while the minimal final-size value is $z(m) = m$. -/
theorem remark_fixed_at_m_repaired {R₀ m : ℝ} (hm : 0 ≤ m) (hR₀ : 1 < R₀) :
    {z ∈ Ici 0 | z = fixedKernel R₀ m z + m} = {m, m + skellamRoot R₀} ∧
      finalSizeCurve (fixedKernel R₀ m) m = m := by
  have hsup := exp_fixed_superthreshold hm hR₀
  refine ⟨?_, hsup.2.2.2.2.2.2.2.2.1.1 m ⟨hm, le_rfl⟩⟩
  ext z; simp only [mem_ofPred_eq, mem_Ici, mem_insert_iff, mem_singleton_iff]
  refine ⟨fun ⟨_, hfix⟩ ↦ ?_, ?_⟩
  · have hEz : excessMap (fixedKernel R₀ m) z = m := by rw [excessMap_apply]; linarith
    exact (le_or_gt z m).imp (fun hle ↦ (excessMap_fixedKernel_of_le R₀ hle).symm.trans hEz)
      fun hgt ↦ hsup.2.2.2.2.2.1.2.2 z hgt hEz
  · rintro (rfl | rfl)
    · exact ⟨hm, by rw [fixedKernel_eq_zero_of_le R₀ le_rfl, zero_add]⟩
    · have hEy₁ : excessMap (fixedKernel R₀ m) (m + skellamRoot R₀) = m := hsup.2.2.2.2.2.1.2.1
      rw [excessMap_apply] at hEy₁; exact ⟨by linarith [skellamRoot_pos hR₀], by linarith⟩

/-- Sub-resistance initial force ($0 \le z_0 < m$): if $0 \le \mathcal{R}_0 \le 1$, then $z_0$ is
the unique nonnegative solution of $z = \mathcal{R}_0 f([z - m]_+) + z_0$; whereas if
$\mathcal{R}_0 > 1$ is large enough that $\mathcal{R}_0 f(1) + z_0 \ge m + 1$ and
$y_2 \ge \mathcal{R}_0 + z_0$, there also exists a second solution $y \in [m + 1, y_2]$ while the
minimal final-size value remains $z(z_0) = z_0$. -/
theorem remark_fixed_below_m {z₀ m : ℝ} (hz₀ : 0 ≤ z₀) (hz₀m : z₀ < m) :
    (∀ {R₀ : ℝ}, 0 ≤ R₀ → R₀ ≤ 1 → finalSizeCurve (fixedKernel R₀ m) z₀ = z₀ ∧
        {z ∈ Ici 0 | z = fixedKernel R₀ m z + z₀} = {z₀}) ∧
      ∀ {R₀ y₂ : ℝ}, 1 < R₀ → m + 1 ≤ R₀ * skellam 1 + z₀ → R₀ + z₀ ≤ y₂ →
        (∃ y ∈ Icc (m + 1) y₂, y = fixedKernel R₀ m y + z₀) ∧
          finalSizeCurve (fixedKernel R₀ m) z₀ = z₀ := by
  have hm : 0 ≤ m := hz₀.trans hz₀m.le
  refine ⟨fun {R₀} hR₀_nn hR₀_le ↦ ?_, fun {R₀ y₂} hR₀ hm1 hy₂ ↦ ?_⟩
  · refine ⟨finalSizeCurve_fixedKernel_eq_self_of_le hR₀_nn ⟨hz₀, hz₀m.le⟩, ?_⟩
    have hsm := (strictMonoOn_excessMap_fixedKernel_iff hm).mpr hR₀_le
    ext z; simp only [mem_ofPred_eq, mem_Ici, mem_singleton_iff]
    refine ⟨fun ⟨hz_nn, hfix⟩ ↦ hsm.injOn hz_nn hz₀ ?_, ?_⟩
    · rw [excessMap_apply, excessMap_fixedKernel_of_le R₀ hz₀m.le]; linarith
    · rintro rfl; exact ⟨hz₀, by rw [fixedKernel_eq_zero_of_le R₀ hz₀m.le, zero_add]⟩
  · have hR₀_pos : 0 < R₀ := zero_lt_one.trans hR₀
    have hm1_le_y₂ : m + 1 ≤ y₂ := by linarith [mul_lt_mul_of_pos_left (skellam_lt_one 1) hR₀_pos]
    have hEm1 : excessMap (fixedKernel R₀ m) (m + 1) ≤ z₀ := by
      rw [excessMap_fixedKernel_of_ge R₀ (by linarith : m ≤ m + 1), add_sub_cancel_left]; linarith
    have hEy₂ : z₀ ≤ excessMap (fixedKernel R₀ m) y₂ := by
      rw [excessMap_apply, fixedKernel_apply]
      linarith [mul_le_of_le_one_right hR₀_pos.le (skellam_le_one (posPart (y₂ - m)))]
    obtain ⟨y, hy_mem, hy_eq⟩ := intermediate_value_Icc hm1_le_y₂
      (continuous_excessMap_fixedKernel R₀ m).continuousOn ⟨hEm1, hEy₂⟩
    exact ⟨⟨y, hy_mem, by rw [excessMap_apply] at hy_eq; linarith⟩,
      finalSizeCurve_fixedKernel_eq_self_of_le hR₀_pos.le ⟨hz₀, hz₀m.le⟩⟩

/-! ### Concrete intended-domain non-vacuity witness -/

private lemma integrableOn_exp_neg_Ici_zero :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-x)) (Ici 0) volume :=
  (integrableOn_exp_neg_Ioi 0).congr_set_ae Ioi_ae_eq_Ici.symm

private lemma integral_exp_neg_Ici_zero : (∫ x : ℝ in Ici 0, Real.exp (-x)) = 1 :=
  (setIntegral_congr_set Ioi_ae_eq_Ici.symm).trans integral_exp_neg_Ioi_zero

/-- Concrete non-vacuity witness on genuine infectivity-age and Volterra carriers: with
$P(a) = e^{-a}$, $\kappa(a) = 2$, $S_0 = 2$, $m = 1$, and $u_0(s) = 2 e^{-s} \mathbf{1}_{s \ge 0}$,
one has $S^\sharp = 1 / 2 < S_0$, $\mathcal{R}_0 = 4 > 1$, and $J_0^\infty = 4 > m$, and the
Volterra solution $J(t)$ converges as $t \to \infty$ to $J_\infty > 1 + \mathrm{skellamRoot}(4)$
with $S(\infty) \le 2 e^{-(1 + \mathrm{skellamRoot}(4))}$. -/
theorem fixedResistance_intended_domain_witness :
    let P : ℝ → ℝ := fun a ↦ Real.exp (-a)
    let κ : ℝ → ℝ := fun _ ↦ 2
    let S₀ : ℝ := 2
    let m : ℝ := 1
    let u₀ : ℝ → ℝ := fun s ↦ if 0 ≤ s then 2 * Real.exp (-s) else 0
    let J := fixedCumForce (infectivityKernel S₀ P κ) m (initialCumForce u₀ P κ)
    let J_inf :=
      finalSizeCurve (fixedKernel (basicReproductionNumber S₀ P κ) m) (initialCumForceFinal u₀ P κ)
    susceptibleThreshold P κ = 1 / 2 ∧ susceptibleThreshold P κ < S₀ ∧
      basicReproductionNumber S₀ P κ = 4 ∧ 1 < basicReproductionNumber S₀ P κ ∧
      initialCumForceFinal u₀ P κ = 4 ∧ m < initialCumForceFinal u₀ P κ ∧
      Tendsto J atTop (𝓝 J_inf) ∧
      Tendsto (susceptibles S₀ J) atTop (𝓝 (finalSusceptibles S₀ J_inf)) ∧
      1 + skellamRoot 4 < J_inf ∧
      finalSusceptibles S₀ J_inf ≤ 2 * Real.exp (-(1 + skellamRoot 4)) := by
  intro P κ S₀ m u₀ J J_inf
  have hPK_eq : (fun a : ℝ ↦ P a * κ a) = fun a ↦ 2 * Real.exp (-a) := by ext a; dsimp [P, κ]; ring
  have hPK_int : IntegrableOn (fun a ↦ P a * κ a) (Ici 0) volume :=
    hPK_eq ▸ integrableOn_exp_neg_Ici_zero.const_mul 2
  have hPK_val : (∫ a in Ici (0 : ℝ), P a * κ a) = 2 := by
    rw [hPK_eq, integral_const_mul, integral_exp_neg_Ici_zero, mul_one]
  have hS_sharp : susceptibleThreshold P κ = 1 / 2 := by
    rw [susceptibleThreshold_def, hPK_val]; norm_num
  have hR₀_eq : basicReproductionNumber S₀ P κ = 4 := by
    rw [basicReproductionNumber_def, hPK_val]; dsimp [S₀]; norm_num
  have hu₀_meas : Measurable u₀ := Measurable.ite measurableSet_Ici
    (measurable_const.mul (Real.continuous_exp.comp continuous_neg).measurable) measurable_const
  have hu₀_nn : ∀ s ≥ 0, 0 ≤ u₀ s := fun s hs ↦ by simp only [u₀, hs, ↓reduceIte]; positivity
  have hu₀_int : IntegrableOn u₀ (Ici 0) volume :=
    IntegrableOn.congr_fun (integrableOn_exp_neg_Ici_zero.const_mul 2)
      (fun s (hs : 0 ≤ s) ↦ by simp [u₀, hs]) measurableSet_Ici
  have hP_anti : AntitoneOn P (Ici 0) := fun _ _ _ _ hab ↦ Real.exp_le_exp.mpr (neg_le_neg hab)
  have hP_nn : ∀ a ≥ 0, 0 ≤ P a := fun a _ ↦ Real.exp_nonneg (-a)
  have hκ_nn : ∀ a ≥ 0, 0 ≤ κ a := fun _ _ ↦ by dsimp [κ]; norm_num
  have hκ_le : ∀ a ≥ 0, κ a ≤ (2 : ℝ) := fun _ _ ↦ le_rfl
  have hrate_eq : ∀ r : ℝ, initialForceRate u₀ P κ r = 4 * Real.exp (-r) := fun r ↦ by
    rw [initialForceRate_apply, setIntegral_congr_fun measurableSet_Ici fun s (hs : 0 ≤ s) ↦ ?_,
      integral_const_mul, integral_exp_neg_Ici_zero, mul_one]
    simp only [u₀, hs, ↓reduceIte, P, κ]
    rw [show Real.exp (-(s + r)) / Real.exp (-s) = Real.exp (-r) by
      rw [← Real.exp_sub]; congr 1; ring]; ring
  have hJ₀_inf_eq : initialCumForceFinal u₀ P κ = 4 := by
    rw [initialCumForceFinal_def, funext hrate_eq, integral_const_mul, integral_exp_neg_Ici_zero,
      mul_one]
  have hJ₀_lim : Tendsto (initialCumForce u₀ P κ) atTop (𝓝 (initialCumForceFinal u₀ P κ)) :=
    (tendsto_initialCumForce_atTop (fun r _ ↦ by rw [hrate_eq]; positivity)
      (funext hrate_eq ▸ integrableOn_exp_neg_Ici_zero.const_mul 4)).1
  have hts := threshold_susc (S₀ := S₀) (m := m) (by dsimp [S₀]; norm_num) (by dsimp [m]; norm_num)
    hP_nn hκ_nn hPK_int (by rw [hPK_val]; norm_num)
  have hv := hts.1
    (continuousOn_initialCumForce hu₀_meas hu₀_nn hu₀_int hP_anti hP_nn measurable_const hκ_nn
      hκ_le)
    (monotoneOn_initialCumForce hu₀_meas hu₀_nn hu₀_int hP_anti hP_nn measurable_const hκ_nn hκ_le)
    hJ₀_lim
  have hc := (threshold_two_elab (R₀ := basicReproductionNumber S₀ P κ) (m := m)
    (by dsimp [m]; norm_num) (by rw [hR₀_eq]; norm_num)).2.2.2.2 (by rw [hR₀_eq]; norm_num)
  have hgt_m : m < initialCumForceFinal u₀ P κ := by rw [hJ₀_inf_eq]; dsimp [m]; norm_num
  have hbc := hc.2.1 (initialCumForceFinal u₀ P κ) hgt_m
  have hsk4 : skellamRoot (basicReproductionNumber S₀ P κ) = skellamRoot 4 :=
    congrArg skellamRoot hR₀_eq
  refine ⟨hS_sharp, by rw [hS_sharp]; dsimp [S₀]; norm_num, hR₀_eq, by rw [hR₀_eq]; norm_num,
    hJ₀_inf_eq, hgt_m, hv.1, hv.2, ?_, ?_⟩
  · have hlt : m + skellamRoot (basicReproductionNumber S₀ P κ) < J_inf := hbc.1
    rwa [hsk4] at hlt
  · have hle : finalSusceptibles S₀ J_inf ≤
        S₀ * Real.exp (-(m + skellamRoot (basicReproductionNumber S₀ P κ))) :=
      hbc.2 (S₀ := S₀) (by dsimp [S₀]; norm_num)
    rwa [hsk4] at hle

end Papers.arxiv_2409_17278
