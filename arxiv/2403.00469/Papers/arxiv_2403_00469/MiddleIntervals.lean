module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dávid Tóth, "On an estimate on Götzky's
   domain", arXiv:2403.00469, https://arxiv.org/abs/2403.00469. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_00469.EndpointEstimates

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Middle Interval Estimates on Götzky's Domain

This module formalizes the case $c = y_2 / y_1 \in [0.68, 1.48]$ of Dávid Tóth's paper
*"On an estimate on Götzky's domain"* (`arXiv:2403.00469`, Section 2.5), proved in Lean with
standard axioms.

## Main declarations

- `auxHTilde`, `auxHTilde_def`, `auxHTilde_le_auxH`, `auxHTilde_mono`: the lower bound
  $\tilde{H}_a(c)$ for $H_a(c)$ on $(0, 3/2]$ and its monotonicity in $c$.
- `vertexG₁Deriv`, `vertexG₁Deriv_def`, `vertexG₂Deriv`, `vertexG₂Deriv_def`,
  `hasDerivAt_vertexG₁`, `hasDerivAt_vertexG₂`, `monotoneOn_vertexG₁Deriv`,
  `monotoneOn_vertexG₂Deriv`: $c$-derivatives of the vertex values $g_1(a, b, c)$ and
  $g_2(a, b, c)$ and their monotonicity in $c > 0$.
- `hasDerivAt_vertexDelta`, `deriv_vertexDelta_neg`, `strictAntiOn_vertexDelta`,
  `vertexDelta_zero_one`: strict antitonicity of $\Delta_{a,b,c}$ in $c > 0$ for
  $a \in (-1, 1)$ and $b > 0$.
- `middleD`, `middleD_def`, `vertexDelta_le_middleD`, `middleD_le_vertexDelta`: the
  $b$-independent comparison function $D(a, c)$ for $b \ge 1/2$.
- `right_subinterval_strict_height_bound`, `left_subinterval_strict_height_bound`: general
  subinterval criteria yielding $\sqrt{5}/4 < y_1 y_2$ on right and left subintervals.
- `middleRightIntervals`, `middleRightIntervals_def`, `middleLeftIntervals`,
  `middleLeftIntervals_def`, `lookupParamA`, `middleParamA`, `middleParamA_def`,
  `middleParamA_mem_Ioo`, `middle_right_bound`, `middle_left_bound`, `middle_interval_bound`:
  the 20 explicit rational subintervals covering $[0.68, 1.48]$, piecewise parameter selection
  $a(c) \in (-1, 1)$, and strict height bound $\sqrt{5}/4 < y_1 y_2$.

## Source correspondence

- Section 2.5 (`2_5_proof_on_the_middle_intervals.tex`): calculus bounds for $\tilde{H}_a$,
  $g'_1$, $g'_2$, $\Delta_{a,b,c}$, and $D(a,c)$, the 10 right subintervals on $[1, 1.48]$, and
  the 10 left subintervals on $[0.68, 1]$.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2403_00469

open Set

/-! ### Section 2.5 calculus functions and monotonicity lemmas -/

/-- Auxiliary lower-bound function $\tilde{H}_a(c)$ used on $c \in (0, 3/2]$. -/
def auxHTilde (a c : ℝ) : ℝ :=
  ((1 - a) / (1 + a)) ^ 2 * c + 2 / 3 - 1 / (1 + a) ^ 2

/-- Definitional unfolding of `auxHTilde`. -/
theorem auxHTilde_def (a c : ℝ) :
    auxHTilde a c = ((1 - a) / (1 + a)) ^ 2 * c + 2 / 3 - 1 / (1 + a) ^ 2 :=
  rfl

/-- On $(0, 3/2]$, $\tilde{H}_a(c)$ is a lower bound for $H_a(c)$. -/
theorem auxHTilde_le_auxH {a c : ℝ} (hc0 : 0 < c) (hc32 : c ≤ 3 / 2) :
    auxHTilde a c ≤ auxH a c := by
  rw [auxHTilde_def, auxH_def]
  have h1c : (2 / 3 : ℝ) ≤ 1 / c := by
    rw [le_div_iff₀ hc0]
    linarith
  linarith

/-- For every $a \in \mathbb{R}$, $\tilde{H}_a$ is monotone nondecreasing in $c$. -/
theorem auxHTilde_mono (a : ℝ) : Monotone (auxHTilde a) := by
  intro c₁ c₂ hc
  rw [auxHTilde_def, auxHTilde_def]
  have hsq : 0 ≤ ((1 - a) / (1 + a)) ^ 2 := sq_nonneg _
  nlinarith

/-- Derivative $g'_1(a, b, c) = \partial_c g_1(a, b, c)$. -/
def vertexG₁Deriv (a b c : ℝ) : ℝ :=
  (((√5 * a + 2) / 4 - √5 / 4) ^ 2 - ((√5 * a + 2) / 4 + √5 / 4) ^ 2 * c ^ (-2 : ℤ)) * b

/-- Definitional unfolding of `vertexG₁Deriv`. -/
theorem vertexG₁Deriv_def (a b c : ℝ) :
    vertexG₁Deriv a b c =
      (((√5 * a + 2) / 4 - √5 / 4) ^ 2 -
        ((√5 * a + 2) / 4 + √5 / 4) ^ 2 * c ^ (-2 : ℤ)) * b :=
  rfl

/-- Derivative $g'_2(a, b, c) = \partial_c g_2(a, b, c)$. -/
def vertexG₂Deriv (a b c : ℝ) : ℝ :=
  (((√5 * a - 2) / 4 - √5 / 4) ^ 2 - ((√5 * a - 2) / 4 + √5 / 4) ^ 2 * c ^ (-2 : ℤ)) * b

/-- Definitional unfolding of `vertexG₂Deriv`. -/
theorem vertexG₂Deriv_def (a b c : ℝ) :
    vertexG₂Deriv a b c =
      (((√5 * a - 2) / 4 - √5 / 4) ^ 2 -
        ((√5 * a - 2) / 4 + √5 / 4) ^ 2 * c ^ (-2 : ℤ)) * b :=
  rfl

private lemma hasDerivAt_shiftedG_c (w b : ℝ) {c : ℝ} (hc : c ≠ 0) :
    HasDerivAt (fun x => shiftedG 5 b x w)
      (((w - √5 / 4) ^ 2 - (w + √5 / 4) ^ 2 * c ^ (-2 : ℤ)) * b) c := by
  have hfun :
      (fun x => shiftedG 5 b x w) =
        fun x => (w ^ 2 - 5 / 16) ^ 2 +
          ((w - √5 / 4) ^ 2 * x + (w + √5 / 4) ^ 2 * x⁻¹) * b := by
    ext x
    rw [shiftedG_def]
  rw [hfun]
  have h1 := (hasDerivAt_id' c).const_mul ((w - √5 / 4) ^ 2)
  have h2 := (hasDerivAt_inv hc).const_mul ((w + √5 / 4) ^ 2)
  have hd := ((h1.add h2).mul_const b).const_add ((w ^ 2 - 5 / 16) ^ 2)
  convert hd using 1
  have hz : c ^ (-2 : ℤ) = (c ^ 2)⁻¹ := by rw [zpow_neg, zpow_two, pow_two]
  rw [hz, pow_two]
  ring

/-- Derivative of `vertexG₁ a b` with respect to `c ≠ 0`. -/
theorem hasDerivAt_vertexG₁ (a b : ℝ) {c : ℝ} (hc : c ≠ 0) :
    HasDerivAt (vertexG₁ a b) (vertexG₁Deriv a b c) c := by
  have hfun : vertexG₁ a b = fun x => shiftedG 5 b x ((a * √5 + 2) / 4) := by
    ext x
    rw [vertexG₁_def]
  rw [hfun, vertexG₁Deriv_def]
  convert hasDerivAt_shiftedG_c ((a * √5 + 2) / 4) b hc using 2
  ring_nf

/-- Derivative of `vertexG₂ a b` with respect to `c ≠ 0`. -/
theorem hasDerivAt_vertexG₂ (a b : ℝ) {c : ℝ} (hc : c ≠ 0) :
    HasDerivAt (vertexG₂ a b) (vertexG₂Deriv a b c) c := by
  have hfun : vertexG₂ a b = fun x => shiftedG 5 b x ((a * √5 - 2) / 4) := by
    ext x
    rw [vertexG₂_def]
  rw [hfun, vertexG₂Deriv_def]
  convert hasDerivAt_shiftedG_c ((a * √5 - 2) / 4) b hc using 2
  ring_nf

private lemma zpow_neg_two_anti {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc : c₁ ≤ c₂) :
    c₂ ^ (-2 : ℤ) ≤ c₁ ^ (-2 : ℤ) := by
  rw [zpow_neg, zpow_two, zpow_neg, zpow_two]
  have hsq : c₁ * c₁ ≤ c₂ * c₂ := by nlinarith
  exact inv_anti₀ (mul_pos hc₁ hc₁) hsq

/-- For $b \ge 0$, `vertexG₁Deriv a b` is monotone nondecreasing on $(0, \infty)$. -/
theorem monotoneOn_vertexG₁Deriv (a : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    MonotoneOn (vertexG₁Deriv a b) (Ioi 0) := by
  intro c₁ hc₁ c₂ _ hc
  rw [vertexG₁Deriv_def, vertexG₁Deriv_def]
  have hz : c₂ ^ (-2 : ℤ) ≤ c₁ ^ (-2 : ℤ) := zpow_neg_two_anti hc₁ hc
  have hcoef : 0 ≤ ((√5 * a + 2) / 4 + √5 / 4) ^ 2 := sq_nonneg _
  have hdiff :
      ((√5 * a + 2) / 4 - √5 / 4) ^ 2 - ((√5 * a + 2) / 4 + √5 / 4) ^ 2 * c₁ ^ (-2 : ℤ) ≤
        ((√5 * a + 2) / 4 - √5 / 4) ^ 2 -
          ((√5 * a + 2) / 4 + √5 / 4) ^ 2 * c₂ ^ (-2 : ℤ) := by
    nlinarith
  exact mul_le_mul_of_nonneg_right hdiff hb

/-- For $b \ge 0$, `vertexG₂Deriv a b` is monotone nondecreasing on $(0, \infty)$. -/
theorem monotoneOn_vertexG₂Deriv (a : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    MonotoneOn (vertexG₂Deriv a b) (Ioi 0) := by
  intro c₁ hc₁ c₂ _ hc
  rw [vertexG₂Deriv_def, vertexG₂Deriv_def]
  have hz : c₂ ^ (-2 : ℤ) ≤ c₁ ^ (-2 : ℤ) := zpow_neg_two_anti hc₁ hc
  have hcoef : 0 ≤ ((√5 * a - 2) / 4 + √5 / 4) ^ 2 := sq_nonneg _
  have hdiff :
      ((√5 * a - 2) / 4 - √5 / 4) ^ 2 - ((√5 * a - 2) / 4 + √5 / 4) ^ 2 * c₁ ^ (-2 : ℤ) ≤
        ((√5 * a - 2) / 4 - √5 / 4) ^ 2 -
          ((√5 * a - 2) / 4 + √5 / 4) ^ 2 * c₂ ^ (-2 : ℤ) := by
    nlinarith
  exact mul_le_mul_of_nonneg_right hdiff hb

/-- Derivative of `vertexDelta a b` with respect to `c ≠ 0`. -/
theorem hasDerivAt_vertexDelta (a b : ℝ) {c : ℝ} (hc : c ≠ 0) :
    HasDerivAt (vertexDelta a b) ((√5 * b / 2) * ((a - 1) - (a + 1) * c ^ (-2 : ℤ))) c := by
  have hfun :
      vertexDelta a b =
        fun x => √5 * a * (5 * a ^ 2 - 1) / 16 +
          (√5 * b / 2) * ((a - 1) * x + (a + 1) * x⁻¹) := by
    ext x
    exact vertexDelta_eq a b x
  rw [hfun]
  have h1 := (hasDerivAt_id' c).const_mul (a - 1)
  have h2 := (hasDerivAt_inv hc).const_mul (a + 1)
  have hd := ((h1.add h2).const_mul (√5 * b / 2)).const_add (√5 * a * (5 * a ^ 2 - 1) / 16)
  convert hd using 1
  have hz : c ^ (-2 : ℤ) = (c ^ 2)⁻¹ := by rw [zpow_neg, zpow_two, pow_two]
  rw [hz, pow_two]
  ring

/-- For $a \in (-1, 1)$, $b > 0$, and $c > 0$, the $c$-derivative of $\Delta_{a,b,c}$ exists and is
strictly negative. -/
theorem deriv_vertexDelta_neg {a b c : ℝ} (ha : a ∈ Ioo (-1 : ℝ) 1) (hb : 0 < b) (hc : 0 < c) :
    HasDerivAt (vertexDelta a b) ((√5 * b / 2) * ((a - 1) - (a + 1) * c ^ (-2 : ℤ))) c ∧
      (√5 * b / 2) * ((a - 1) - (a + 1) * c ^ (-2 : ℤ)) < 0 := by
  refine ⟨hasDerivAt_vertexDelta a b hc.ne', ?_⟩
  have h5pos : (0 : ℝ) < √5 := by positivity
  have hpref : 0 < √5 * b / 2 := by positivity
  have ha1 : a - 1 < 0 := by linarith [ha.2]
  have ha2 : 0 < a + 1 := by linarith [ha.1]
  have hz : 0 < c ^ (-2 : ℤ) := zpow_pos hc (-2)
  have hneg : (a - 1) - (a + 1) * c ^ (-2 : ℤ) < 0 := by nlinarith
  exact mul_neg_of_pos_of_neg hpref hneg

/-- For $a \in (-1, 1)$ and $b > 0$, `vertexDelta a b` is strictly decreasing on $(0, \infty)$. -/
theorem strictAntiOn_vertexDelta {a b : ℝ} (ha : a ∈ Ioo (-1 : ℝ) 1) (hb : 0 < b) :
    StrictAntiOn (vertexDelta a b) (Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0) ?_ ?_
  · intro c hc
    exact (hasDerivAt_vertexDelta a b hc.ne').continuousAt.continuousWithinAt
  · intro c hc
    rw [interior_Ioi] at hc
    rw [(deriv_vertexDelta_neg ha hb hc).1.deriv]
    exact (deriv_vertexDelta_neg ha hb hc).2

/-- Evaluation $\Delta_{0, b, 1} = 0$. -/
theorem vertexDelta_zero_one (b : ℝ) : vertexDelta 0 b 1 = 0 := by
  rw [vertexDelta_eq]
  ring

/-- The $b$-independent comparison function $D(a, c) = \Delta_{a, 1/2, c}$. -/
def middleD (a c : ℝ) : ℝ :=
  √5 * a * (5 * a ^ 2 - 1) / 16 + (√5 / 4) * ((a - 1) * c + (a + 1) * c⁻¹)

/-- Definitional unfolding of `middleD`. -/
theorem middleD_def (a c : ℝ) :
    middleD a c = √5 * a * (5 * a ^ 2 - 1) / 16 + (√5 / 4) * ((a - 1) * c + (a + 1) * c⁻¹) :=
  rfl

private lemma middleD_eq_vertexDelta (a c : ℝ) :
    middleD a c = vertexDelta a (1 / 2) c := by
  rw [middleD_def, vertexDelta_eq]
  ring

private lemma linear_c_factor_identity {a c : ℝ} (hc : c ≠ 0) :
    (a - 1) * c + (a + 1) * c⁻¹ =
      ((c ^ 2 + 1) / c) * (a - (c ^ 2 - 1) / (c ^ 2 + 1)) := by
  have hden : c ^ 2 + 1 ≠ 0 := by positivity
  field_simp
  ring

/-- If $b \ge 1/2$, $c > 0$, and $a \le (c^2 - 1)/(c^2 + 1)$, then
$(a - 1)c + (a + 1)c^{-1} \le 0$ and $\Delta_{a,b,c} \le D(a, c)$. -/
theorem vertexDelta_le_middleD {a b c : ℝ} (hb : (1 / 2 : ℝ) ≤ b) (hc : 0 < c)
    (ha : a ≤ (c ^ 2 - 1) / (c ^ 2 + 1)) :
    (a - 1) * c + (a + 1) * c⁻¹ ≤ 0 ∧ vertexDelta a b c ≤ middleD a c := by
  have hfac : (a - 1) * c + (a + 1) * c⁻¹ ≤ 0 := by
    rw [linear_c_factor_identity hc.ne']
    have hpos : 0 ≤ (c ^ 2 + 1) / c := by positivity
    have hnonpos : a - (c ^ 2 - 1) / (c ^ 2 + 1) ≤ 0 := sub_nonpos.mpr ha
    exact mul_nonpos_of_nonneg_of_nonpos hpos hnonpos
  refine ⟨hfac, ?_⟩
  have hdiff :
      vertexDelta a b c - middleD a c =
        (√5 / 2) * (b - 1 / 2) * ((a - 1) * c + (a + 1) * c⁻¹) := by
    rw [middleD_eq_vertexDelta, vertexDelta_eq, vertexDelta_eq]
    ring
  have hnonpos : vertexDelta a b c - middleD a c ≤ 0 := by
    rw [hdiff]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by positivity) (sub_nonneg.mpr hb)) hfac
  linarith

/-- If $b \ge 1/2$, $c > 0$, and $(c^2 - 1)/(c^2 + 1) \le a$, then
$0 \le (a - 1)c + (a + 1)c^{-1}$ and $D(a, c) \le \Delta_{a,b,c}$. -/
theorem middleD_le_vertexDelta {a b c : ℝ} (hb : (1 / 2 : ℝ) ≤ b) (hc : 0 < c)
    (ha : (c ^ 2 - 1) / (c ^ 2 + 1) ≤ a) :
    0 ≤ (a - 1) * c + (a + 1) * c⁻¹ ∧ middleD a c ≤ vertexDelta a b c := by
  have hfac : 0 ≤ (a - 1) * c + (a + 1) * c⁻¹ := by
    rw [linear_c_factor_identity hc.ne']
    have hpos : 0 ≤ (c ^ 2 + 1) / c := by positivity
    have hnonneg : 0 ≤ a - (c ^ 2 - 1) / (c ^ 2 + 1) := sub_nonneg.mpr ha
    exact mul_nonneg hpos hnonneg
  refine ⟨hfac, ?_⟩
  have hdiff :
      vertexDelta a b c - middleD a c =
        (√5 / 2) * (b - 1 / 2) * ((a - 1) * c + (a + 1) * c⁻¹) := by
    rw [middleD_eq_vertexDelta, vertexDelta_eq, vertexDelta_eq]
    ring
  have hnonneg : 0 ≤ vertexDelta a b c - middleD a c := by
    rw [hdiff]
    exact mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hb)) hfac
  linarith

/-! ### General right and left subinterval height bounds -/

/-- General height bound on a right subinterval $[c_L, c_R] \subseteq [1, 3/2]$ with fixed
parameter $a \in (-1, 1)$. -/
theorem right_subinterval_strict_height_bound {a cL cR y₁ y₂ : ℝ}
    (ha : a ∈ Ioo (-1 : ℝ) 1) (hcL : 1 ≤ cL) (hcLR : cL < cR) (hcR : cR ≤ 3 / 2)
    (hH : 0 ≤ auxHTilde a cL)
    (ha_le : a ≤ (cL ^ 2 - 1) / (cL ^ 2 + 1))
    (hD : middleD a cL ≤ 0)
    (hg2' : 0 < ((√5 * a - 2) / 4 - √5 / 4) ^ 2 -
      ((√5 * a - 2) / 4 + √5 / 4) ^ 2 * cL ^ (-2 : ℤ))
    (hR : 0 < quadBoundR ((((a * √5 - 2) / 4) ^ 2 - 5 / 16) ^ 2)
      (((a * √5 - 2) / 4 - √5 / 4) ^ 2 * cR +
        ((a * √5 - 2) / 4 + √5 / 4) ^ 2 * cR⁻¹))
    (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) (hb : (54 / 100 : ℝ) < y₁ * y₂)
    (hc : y₂ / y₁ ∈ Icc cL cR)
    (hx : ∃ p ∈ parallelogramPlane a 5, 1 ≤ normSqFunc y₁ y₂ p.1 p.2) :
    √5 / 4 < y₁ * y₂ := by
  set b := y₁ * y₂
  set c := y₂ / y₁
  have hb_pos : 0 < b := mul_pos hy₁ hy₂
  have hcL_pos : 0 < cL := by linarith
  have hc_pos : 0 < c := by linarith [hc.1]
  have hcR_pos : 0 < cR := by linarith
  have hH_c : 0 ≤ auxH a c := by
    have h1 : auxHTilde a cL ≤ auxHTilde a c := auxHTilde_mono a hc.1
    have h2 : auxHTilde a c ≤ auxH a c := auxHTilde_le_auxH hc_pos (hc.2.trans hcR)
    linarith
  rcases hx with ⟨⟨x₁, x₂⟩, hp, hnorm⟩
  have hg : ∃ x₀ ∈ ({(√5 * (1 + a) - 2) / 4, (√5 * (1 + a) + 2) / 4} : Set ℝ),
      ∀ x ∈ Icc ((√5 * (1 + a) - 2) / 4) ((√5 * (1 + a) + 2) / 4),
        edgeFuncG y₁ y₂ 5 x ≤ edgeFuncG y₁ y₂ 5 x₀ := by
    obtain ⟨x₀, hx₀, h1, _⟩ := edgeFuncG_max_at_endpoint a hy₁ hy₂ hb
    exact ⟨x₀, hx₀, h1⟩
  have hh : ∃ x₀ ∈ ({(-√5 * (1 + a) - 2) / 4, (√5 * (1 + a) - 2) / 4} : Set ℝ),
      ∀ x ∈ Icc ((-√5 * (1 + a) - 2) / 4) ((√5 * (1 + a) - 2) / 4),
        edgeFuncH y₁ y₂ a x ≤ edgeFuncH y₁ y₂ a x₀ := by
    obtain ⟨x₀, hx₀, h1, _⟩ := edgeFuncH_max_at_endpoint hy₁ hy₂ hb ha hH_c
    exact ⟨x₀, hx₀, h1⟩
  have hpar :=
    parallelogram_max_le_vertices hy₁ hy₂ (by norm_num : (0 : ℝ) < 5) ha hg hh hp
  have hdelta_cL : vertexDelta a b cL ≤ 0 :=
    (vertexDelta_le_middleD (by linarith) hcL_pos ha_le).2.trans hD
  have hdelta_c : vertexDelta a b c ≤ 0 := by
    have hanti := strictAntiOn_vertexDelta ha hb_pos
    have hle : vertexDelta a b c ≤ vertexDelta a b cL :=
      hanti.antitoneOn hcL_pos hc_pos hc.1
    exact hle.trans hdelta_cL
  have hmax_eq :
      max (shiftedG 5 b c ((a * √5 + 2) / 4)) (shiftedG 5 b c ((a * √5 - 2) / 4)) =
        vertexG₂ a b c := by
    have hle : vertexG₁ a b c ≤ vertexG₂ a b c := by
      rw [vertexDelta_def] at hdelta_c
      linarith
    rw [← vertexG₁_def, ← vertexG₂_def, max_eq_right hle]
  have hmono_g2 : StrictMonoOn (vertexG₂ a b) (Icc cL cR) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc cL cR) ?_ ?_
    · intro x hx
      have hx_pos : 0 < x := by linarith [hx.1]
      exact (hasDerivAt_vertexG₂ a b hx_pos.ne').continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hx_pos : 0 < x := by linarith [hx.1]
      rw [(hasDerivAt_vertexG₂ a b hx_pos.ne').deriv]
      have hderiv_cL : 0 < vertexG₂Deriv a b cL := by
        rw [vertexG₂Deriv_def]
        exact mul_pos hg2' hb_pos
      have hle_d : vertexG₂Deriv a b cL ≤ vertexG₂Deriv a b x :=
        monotoneOn_vertexG₂Deriv a hb_pos.le hcL_pos hx_pos hx.1.le
      exact lt_of_lt_of_le hderiv_cL hle_d
  have hcR_mem : cR ∈ Icc cL cR := ⟨hcLR.le, le_rfl⟩
  have hg2_ub : vertexG₂ a b c ≤ vertexG₂ a b cR := hmono_g2.monotoneOn hc hcR_mem hc.2
  have hpar' : normSqFunc y₁ y₂ x₁ x₂ - b ^ 2 ≤ vertexG₂ a b cR := by
    have hb2 : y₁ ^ 2 * y₂ ^ 2 = b ^ 2 := by dsimp [b]; ring
    have hpar0 :
        normSqFunc y₁ y₂ x₁ x₂ - b ^ 2 ≤
          max (shiftedG 5 b c ((a * √5 + 2) / 4)) (shiftedG 5 b c ((a * √5 - 2) / 4)) := by
      rw [← hb2]
      exact hpar
    rw [hmax_eq] at hpar0
    exact hpar0.trans hg2_ub
  set lam : ℝ := (((a * √5 - 2) / 4) ^ 2 - 5 / 16) ^ 2
  set mu : ℝ :=
    ((a * √5 - 2) / 4 - √5 / 4) ^ 2 * cR + ((a * √5 - 2) / 4 + √5 / 4) ^ 2 * cR⁻¹
  have hg2_cR : vertexG₂ a b cR = lam + mu * b := by
    rw [vertexG₂_def, shiftedG_def]
  have hmu : 0 ≤ mu := by positivity
  have hquad : 0 ≤ lam - 1 + mu * b + b ^ 2 := by linarith
  exact (quadBoundR_reduction hb_pos hmu hR.le hquad).2.1 hR

/-- General height bound on a left subinterval $[c_L, c_R] \subseteq [1/2, 1]$ with fixed
parameter $a \in (-1, 1)$. -/
theorem left_subinterval_strict_height_bound {a cL cR y₁ y₂ : ℝ}
    (ha : a ∈ Ioo (-1 : ℝ) 1) (hcL : 1 / 2 ≤ cL) (hcLR : cL < cR) (hcR : cR ≤ 1)
    (hH : 0 ≤ auxHTilde a cL)
    (hle_a : (cR ^ 2 - 1) / (cR ^ 2 + 1) ≤ a)
    (hD : 0 ≤ middleD a cR)
    (hg1' : ((√5 * a + 2) / 4 - √5 / 4) ^ 2 -
      ((√5 * a + 2) / 4 + √5 / 4) ^ 2 * cR ^ (-2 : ℤ) < 0)
    (hR : 0 < quadBoundR ((((a * √5 + 2) / 4) ^ 2 - 5 / 16) ^ 2)
      (((a * √5 + 2) / 4 - √5 / 4) ^ 2 * cL +
        ((a * √5 + 2) / 4 + √5 / 4) ^ 2 * cL⁻¹))
    (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) (hb : (54 / 100 : ℝ) < y₁ * y₂)
    (hc : y₂ / y₁ ∈ Icc cL cR)
    (hx : ∃ p ∈ parallelogramPlane a 5, 1 ≤ normSqFunc y₁ y₂ p.1 p.2) :
    √5 / 4 < y₁ * y₂ := by
  set b := y₁ * y₂
  set c := y₂ / y₁
  have hb_pos : 0 < b := mul_pos hy₁ hy₂
  have hcL_pos : 0 < cL := by linarith
  have hc_pos : 0 < c := by linarith [hc.1]
  have hcR_pos : 0 < cR := by linarith
  have hH_c : 0 ≤ auxH a c := by
    have h1 : auxHTilde a cL ≤ auxHTilde a c := auxHTilde_mono a hc.1
    have h2 : auxHTilde a c ≤ auxH a c := auxHTilde_le_auxH hc_pos (by linarith [hc.2])
    linarith
  rcases hx with ⟨⟨x₁, x₂⟩, hp, hnorm⟩
  have hg : ∃ x₀ ∈ ({(√5 * (1 + a) - 2) / 4, (√5 * (1 + a) + 2) / 4} : Set ℝ),
      ∀ x ∈ Icc ((√5 * (1 + a) - 2) / 4) ((√5 * (1 + a) + 2) / 4),
        edgeFuncG y₁ y₂ 5 x ≤ edgeFuncG y₁ y₂ 5 x₀ := by
    obtain ⟨x₀, hx₀, h1, _⟩ := edgeFuncG_max_at_endpoint a hy₁ hy₂ hb
    exact ⟨x₀, hx₀, h1⟩
  have hh : ∃ x₀ ∈ ({(-√5 * (1 + a) - 2) / 4, (√5 * (1 + a) - 2) / 4} : Set ℝ),
      ∀ x ∈ Icc ((-√5 * (1 + a) - 2) / 4) ((√5 * (1 + a) - 2) / 4),
        edgeFuncH y₁ y₂ a x ≤ edgeFuncH y₁ y₂ a x₀ := by
    obtain ⟨x₀, hx₀, h1, _⟩ := edgeFuncH_max_at_endpoint hy₁ hy₂ hb ha hH_c
    exact ⟨x₀, hx₀, h1⟩
  have hpar :=
    parallelogram_max_le_vertices hy₁ hy₂ (by norm_num : (0 : ℝ) < 5) ha hg hh hp
  have hdelta_cR : 0 ≤ vertexDelta a b cR :=
    hD.trans (middleD_le_vertexDelta (by linarith) hcR_pos hle_a).2
  have hdelta_c : 0 ≤ vertexDelta a b c := by
    have hanti := strictAntiOn_vertexDelta ha hb_pos
    have hle : vertexDelta a b cR ≤ vertexDelta a b c :=
      hanti.antitoneOn hc_pos hcR_pos hc.2
    exact hdelta_cR.trans hle
  have hmax_eq :
      max (shiftedG 5 b c ((a * √5 + 2) / 4)) (shiftedG 5 b c ((a * √5 - 2) / 4)) =
        vertexG₁ a b c := by
    have hle : vertexG₂ a b c ≤ vertexG₁ a b c := by
      rw [vertexDelta_def] at hdelta_c
      linarith
    rw [← vertexG₁_def, ← vertexG₂_def, max_eq_left hle]
  have hanti_g1 : StrictAntiOn (vertexG₁ a b) (Icc cL cR) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc cL cR) ?_ ?_
    · intro x hx
      have hx_pos : 0 < x := by linarith [hx.1]
      exact (hasDerivAt_vertexG₁ a b hx_pos.ne').continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hx_pos : 0 < x := by linarith [hx.1]
      rw [(hasDerivAt_vertexG₁ a b hx_pos.ne').deriv]
      have hderiv_cR : vertexG₁Deriv a b cR < 0 := by
        rw [vertexG₁Deriv_def]
        exact mul_neg_of_neg_of_pos hg1' hb_pos
      have hle_d : vertexG₁Deriv a b x ≤ vertexG₁Deriv a b cR :=
        monotoneOn_vertexG₁Deriv a hb_pos.le hx_pos hcR_pos hx.2.le
      exact lt_of_le_of_lt hle_d hderiv_cR
  have hcL_mem : cL ∈ Icc cL cR := ⟨le_rfl, hcLR.le⟩
  have hg1_ub : vertexG₁ a b c ≤ vertexG₁ a b cL := hanti_g1.antitoneOn hcL_mem hc hc.1
  have hpar' : normSqFunc y₁ y₂ x₁ x₂ - b ^ 2 ≤ vertexG₁ a b cL := by
    have hb2 : y₁ ^ 2 * y₂ ^ 2 = b ^ 2 := by dsimp [b]; ring
    have hpar0 :
        normSqFunc y₁ y₂ x₁ x₂ - b ^ 2 ≤
          max (shiftedG 5 b c ((a * √5 + 2) / 4)) (shiftedG 5 b c ((a * √5 - 2) / 4)) := by
      rw [← hb2]
      exact hpar
    rw [hmax_eq] at hpar0
    exact hpar0.trans hg1_ub
  set lam : ℝ := (((a * √5 + 2) / 4) ^ 2 - 5 / 16) ^ 2
  set mu : ℝ :=
    ((a * √5 + 2) / 4 - √5 / 4) ^ 2 * cL + ((a * √5 + 2) / 4 + √5 / 4) ^ 2 * cL⁻¹
  have hg1_cL : vertexG₁ a b cL = lam + mu * b := by
    rw [vertexG₁_def, shiftedG_def]
  have hmu : 0 ≤ mu := by positivity
  have hquad : 0 ≤ lam - 1 + mu * b + b ^ 2 := by linarith
  exact (quadBoundR_reduction hb_pos hmu hR.le hquad).2.1 hR

/-! ### Explicit 20 subintervals, parameter selection, and middle-interval theorems -/

/-- The 10 right-half subintervals `(a, cL, cR)` covering `[1, 1.48]`. -/
def middleRightIntervals : List (ℚ × ℚ × ℚ) :=
  [(0, 1, 108 / 100), (7 / 100, 108 / 100, 115 / 100),
   (13 / 100, 115 / 100, 121 / 100), (18 / 100, 121 / 100, 127 / 100),
   (23 / 100, 127 / 100, 132 / 100), (27 / 100, 132 / 100, 137 / 100),
   (30 / 100, 137 / 100, 141 / 100), (33 / 100, 141 / 100, 144 / 100),
   (34 / 100, 144 / 100, 146 / 100), (36 / 100, 146 / 100, 148 / 100)]

/-- Definitional unfolding of `middleRightIntervals`. -/
theorem middleRightIntervals_def :
    middleRightIntervals =
      [(0, 1, 108 / 100), (7 / 100, 108 / 100, 115 / 100),
       (13 / 100, 115 / 100, 121 / 100), (18 / 100, 121 / 100, 127 / 100),
       (23 / 100, 127 / 100, 132 / 100), (27 / 100, 132 / 100, 137 / 100),
       (30 / 100, 137 / 100, 141 / 100), (33 / 100, 141 / 100, 144 / 100),
       (34 / 100, 144 / 100, 146 / 100), (36 / 100, 146 / 100, 148 / 100)] :=
  rfl

/-- The 10 left-half subintervals `(a, cL, cR)` covering `[0.68, 1]`. -/
def middleLeftIntervals : List (ℚ × ℚ × ℚ) :=
  [(0, 92 / 100, 1), (-8 / 100, 86 / 100, 92 / 100),
   (-14 / 100, 82 / 100, 86 / 100), (-19 / 100, 78 / 100, 82 / 100),
   (-24 / 100, 75 / 100, 78 / 100), (-28 / 100, 73 / 100, 75 / 100),
   (-30 / 100, 71 / 100, 73 / 100), (-32 / 100, 70 / 100, 71 / 100),
   (-34 / 100, 69 / 100, 70 / 100), (-35 / 100, 68 / 100, 69 / 100)]

/-- Definitional unfolding of `middleLeftIntervals`. -/
theorem middleLeftIntervals_def :
    middleLeftIntervals =
      [(0, 92 / 100, 1), (-8 / 100, 86 / 100, 92 / 100),
       (-14 / 100, 82 / 100, 86 / 100), (-19 / 100, 78 / 100, 82 / 100),
       (-24 / 100, 75 / 100, 78 / 100), (-28 / 100, 73 / 100, 75 / 100),
       (-30 / 100, 71 / 100, 73 / 100), (-32 / 100, 70 / 100, 71 / 100),
       (-34 / 100, 69 / 100, 70 / 100), (-35 / 100, 68 / 100, 69 / 100)] :=
  rfl

/-- Lookup the piecewise-constant parameter `a` from a list of `(a, cL, cR)` subintervals,
defaulting to `0` if none contains `c`. -/
def lookupParamA (L : List (ℚ × ℚ × ℚ)) (c : ℝ) : ℝ :=
  match L with
  | [] => 0
  | (a, cL, cR) :: rest =>
      @ite ℝ ((cL : ℝ) ≤ c ∧ c ≤ (cR : ℝ)) (Classical.propDecidable _)
        (a : ℝ) (lookupParamA rest c)

/-- Piecewise-constant parameter $a(c) \in (-1, 1)$ across the 20 subintervals covering
$[0.68, 1.48]$, and $0$ outside $[0.68, 1.48]$. -/
def middleParamA (c : ℝ) : ℝ :=
  lookupParamA (middleRightIntervals ++ middleLeftIntervals) c

/-- Definitional unfolding of `middleParamA`. -/
theorem middleParamA_def (c : ℝ) :
    middleParamA c = lookupParamA (middleRightIntervals ++ middleLeftIntervals) c :=
  rfl

private lemma lookupParamA_cons_pos {a cL cR : ℚ} {rest : List (ℚ × ℚ × ℚ)} {c : ℝ}
    (h : (cL : ℝ) ≤ c ∧ c ≤ (cR : ℝ)) :
    lookupParamA ((a, cL, cR) :: rest) c = (a : ℝ) := by
  dsimp only [lookupParamA]
  exact (@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _).mpr (fun hn => absurd h hn)

private lemma lookupParamA_cons_neg {a cL cR : ℚ} {rest : List (ℚ × ℚ × ℚ)} {c : ℝ}
    (h : ¬ ((cL : ℝ) ≤ c ∧ c ≤ (cR : ℝ))) :
    lookupParamA ((a, cL, cR) :: rest) c = lookupParamA rest c := by
  dsimp only [lookupParamA]
  exact (@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr (fun hp => absurd hp h)

private def middleRightCentis : List (ℤ × ℤ × ℤ) :=
  [(0, 100, 108), (7, 108, 115), (13, 115, 121), (18, 121, 127), (23, 127, 132),
   (27, 132, 137), (30, 137, 141), (33, 141, 144), (34, 144, 146), (36, 146, 148)]

private def middleLeftCentis : List (ℤ × ℤ × ℤ) :=
  [(0, 92, 100), (-8, 86, 92), (-14, 82, 86), (-19, 78, 82), (-24, 75, 78),
   (-28, 73, 75), (-30, 71, 73), (-32, 70, 71), (-34, 69, 70), (-35, 68, 69)]

private def centiToRatTriple (t : ℤ × ℤ × ℤ) : ℚ × ℚ × ℚ :=
  ((t.1 : ℚ) / 100, (t.2.1 : ℚ) / 100, (t.2.2 : ℚ) / 100)

private lemma middleRightIntervals_eq_map :
    middleRightIntervals = middleRightCentis.map centiToRatTriple := by
  simp only [middleRightIntervals, middleRightCentis, List.map_cons, List.map_nil,
    centiToRatTriple]
  norm_num

private lemma middleLeftIntervals_eq_map :
    middleLeftIntervals = middleLeftCentis.map centiToRatTriple := by
  simp only [middleLeftIntervals, middleLeftCentis, List.map_cons, List.map_nil,
    centiToRatTriple]
  norm_num

private abbrev Z5 := ℤ × ℤ

private def z5Eval (x : Z5) : ℝ := (x.1 : ℝ) + (x.2 : ℝ) * √5

private def z5Add (x y : Z5) : Z5 := (x.1 + y.1, x.2 + y.2)

private def z5Sub (x y : Z5) : Z5 := (x.1 - y.1, x.2 - y.2)

private def z5Scale (k : ℤ) (x : Z5) : Z5 := (k * x.1, k * x.2)

private def z5Mul (x y : Z5) : Z5 :=
  (x.1 * y.1 + 5 * x.2 * y.2, x.1 * y.2 + x.2 * y.1)

private def z5Sq (x : Z5) : Z5 := z5Mul x x

private lemma z5Eval_add (x y : Z5) : z5Eval (z5Add x y) = z5Eval x + z5Eval y := by
  simp only [z5Eval, z5Add, Int.cast_add]
  ring

private lemma z5Eval_sub (x y : Z5) : z5Eval (z5Sub x y) = z5Eval x - z5Eval y := by
  simp only [z5Eval, z5Sub, Int.cast_sub]
  ring

private lemma z5Eval_scale (k : ℤ) (x : Z5) : z5Eval (z5Scale k x) = (k : ℝ) * z5Eval x := by
  simp only [z5Eval, z5Scale, Int.cast_mul]
  ring

private lemma z5Eval_mul (x y : Z5) : z5Eval (z5Mul x y) = z5Eval x * z5Eval y := by
  have h5 : √5 ^ 2 = (5 : ℝ) := by norm_num
  rw [z5Eval, z5Eval, z5Eval]
  dsimp only [z5Mul]
  push_cast
  ring_nf
  simp only [h5]

private lemma z5Eval_sq (x : Z5) : z5Eval (z5Sq x) = (z5Eval x) ^ 2 := by
  rw [z5Sq, z5Eval_mul, sq]

private lemma s5Lo_lt_sqrt5 : (2236067 : ℝ) < 1000000 * √5 := by
  have h : (2236067 / 1000000 : ℝ) < √5 := Real.lt_sqrt_of_sq_lt (by norm_num)
  linarith

private lemma sqrt5_lt_s5Hi : 1000000 * √5 < (2236068 : ℝ) := by
  have h : √5 < (2236068 / 1000000 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  linarith

private def z5Lo (x : Z5) : ℤ :=
  1000000 * x.1 + x.2 * (if 0 ≤ x.2 then 2236067 else 2236068)

private def z5Hi (x : Z5) : ℤ :=
  1000000 * x.1 + x.2 * (if 0 ≤ x.2 then 2236068 else 2236067)

private lemma z5Lo_le_z5Eval (x : Z5) : (z5Lo x : ℝ) ≤ 1000000 * z5Eval x := by
  rw [z5Lo, z5Eval]
  push_cast
  split_ifs with h
  · have hx2 : (0 : ℝ) ≤ (x.2 : ℝ) := by exact_mod_cast h
    have hmul : (x.2 : ℝ) * (2236067 : ℝ) ≤ (x.2 : ℝ) * (1000000 * √5) :=
      mul_le_mul_of_nonneg_left s5Lo_lt_sqrt5.le hx2
    linarith
  · have hx2 : (x.2 : ℝ) ≤ 0 := by exact_mod_cast (not_le.mp h).le
    have hmul : (x.2 : ℝ) * (2236068 : ℝ) ≤ (x.2 : ℝ) * (1000000 * √5) :=
      mul_le_mul_of_nonpos_left sqrt5_lt_s5Hi.le hx2
    linarith

private lemma z5Eval_le_z5Hi (x : Z5) : 1000000 * z5Eval x ≤ (z5Hi x : ℝ) := by
  rw [z5Hi, z5Eval]
  push_cast
  split_ifs with h
  · have hx2 : (0 : ℝ) ≤ (x.2 : ℝ) := by exact_mod_cast h
    have hmul : (x.2 : ℝ) * (1000000 * √5) ≤ (x.2 : ℝ) * (2236068 : ℝ) :=
      mul_le_mul_of_nonneg_left sqrt5_lt_s5Hi.le hx2
    linarith
  · have hx2 : (x.2 : ℝ) ≤ 0 := by exact_mod_cast (not_le.mp h).le
    have hmul : (x.2 : ℝ) * (1000000 * √5) ≤ (x.2 : ℝ) * (2236067 : ℝ) :=
      mul_le_mul_of_nonpos_left s5Lo_lt_sqrt5.le hx2
    linarith

private lemma z5Eval_pos_of_lo {x : Z5} (h : (0 : ℤ) < z5Lo x) : 0 < z5Eval x := by
  have hreal : (0 : ℝ) < (z5Lo x : ℝ) := by exact_mod_cast h
  have hmul : 0 < 1000000 * z5Eval x := lt_of_lt_of_le hreal (z5Lo_le_z5Eval x)
  linarith

private lemma z5Eval_neg_of_hi {x : Z5} (h : z5Hi x < 0) : z5Eval x < 0 := by
  have hreal : (z5Hi x : ℝ) < 0 := by exact_mod_cast h
  have hmul : 1000000 * z5Eval x < 0 := lt_of_le_of_lt (z5Eval_le_z5Hi x) hreal
  linarith

private def gDerivZ5 (s a c : ℤ) : Z5 :=
  let u1 : Z5 := (200 * s, a - 100)
  let u2 : Z5 := (200 * s, a + 100)
  z5Sub (z5Scale (c ^ 2) (z5Sq u1)) (z5Scale 10000 (z5Sq u2))

private def qbZ5 (s a c : ℤ) : Z5 :=
  let u : Z5 := (200 * s, a)
  let u1 : Z5 := (200 * s, a - 100)
  let u2 : Z5 := (200 * s, a + 100)
  let lamNum := z5Sq (z5Sub (z5Sq u) (50000, 0))
  let muNum := z5Add (z5Scale (c ^ 2) (z5Sq u1)) (z5Scale 10000 (z5Sq u2))
  z5Sub (17600000000 * c, 0) (z5Add (z5Scale c lamNum) (z5Mul (0, 400) muNum))

private lemma z5Eval_gDerivZ5 (s a c : ℤ) (hc : c ≠ 0) :
    z5Eval (gDerivZ5 s a c) =
      160000 * (c : ℝ) ^ 2 *
        (((√5 * ((a : ℝ) / 100) + 2 * (s : ℝ)) / 4 - √5 / 4) ^ 2 -
          ((√5 * ((a : ℝ) / 100) + 2 * (s : ℝ)) / 4 + √5 / 4) ^ 2 *
            ((c : ℝ) / 100) ^ (-2 : ℤ)) := by
  dsimp only [gDerivZ5]
  rw [z5Eval_sub, z5Eval_scale, z5Eval_scale, z5Eval_sq, z5Eval_sq]
  simp only [z5Eval]
  push_cast
  have hc_r : (c : ℝ) ≠ 0 := by exact_mod_cast hc
  rw [zpow_neg, zpow_two]
  field_simp
  ring

private lemma z5Eval_qbZ5 (s a c : ℤ) (hc : c ≠ 0) :
    z5Eval (qbZ5 s a c) =
      1600000000 * (c : ℝ) *
        quadBoundR ((((((a : ℝ) / 100) * √5 + 2 * (s : ℝ)) / 4) ^ 2 - 5 / 16) ^ 2)
          (((((a : ℝ) / 100) * √5 + 2 * (s : ℝ)) / 4 - √5 / 4) ^ 2 * ((c : ℝ) / 100) +
            ((((a : ℝ) / 100) * √5 + 2 * (s : ℝ)) / 4 + √5 / 4) ^ 2 * ((c : ℝ) / 100)⁻¹) := by
  dsimp only [qbZ5]
  rw [z5Eval_sub, z5Eval_add, z5Eval_scale, z5Eval_mul, z5Eval_add, z5Eval_scale, z5Eval_scale,
    z5Eval_sq, z5Eval_sub, z5Eval_sq, z5Eval_sq, z5Eval_sq, quadBoundR_def]
  have h04 : z5Eval ((0, 400) : Z5) = 400 * √5 := by simp [z5Eval]
  have h50 : z5Eval ((50000, 0) : Z5) = 50000 := by simp [z5Eval]
  have h176 : z5Eval ((17600000000 * c, 0) : Z5) = 17600000000 * (c : ℝ) := by
    simp [z5Eval]
  rw [h04, h50, h176]
  simp only [z5Eval]
  push_cast
  have hc_r : (c : ℝ) ≠ 0 := by exact_mod_cast hc
  field_simp
  ring

private def validRightCenti (t : ℤ × ℤ × ℤ) : Bool :=
  let (a, cL, cR) := t
  decide (-100 < a) && decide (a < 100) &&
    decide (100 ≤ cL) && decide (cL < cR) && decide (cR ≤ 150) &&
    decide (0 ≤ 3 * (100 - a) ^ 2 * cL + 200 * (100 + a) ^ 2 - 3000000) &&
    decide (a * (cL ^ 2 + 10000) ≤ 100 * (cL ^ 2 - 10000)) &&
    decide (a * (5 * a ^ 2 - 10000) * cL + 400 * ((a - 100) * cL ^ 2 + 10000 * (a + 100)) ≤ 0) &&
    decide (0 < z5Lo (gDerivZ5 (-1) a cL)) &&
    decide (0 < z5Lo (qbZ5 (-1) a cR))

private def validLeftCenti (t : ℤ × ℤ × ℤ) : Bool :=
  let (a, cL, cR) := t
  decide (-100 < a) && decide (a < 100) &&
    decide (50 ≤ cL) && decide (cL < cR) && decide (cR ≤ 100) &&
    decide (0 ≤ 3 * (100 - a) ^ 2 * cL + 200 * (100 + a) ^ 2 - 3000000) &&
    decide (100 * (cR ^ 2 - 10000) ≤ a * (cR ^ 2 + 10000)) &&
    decide (0 ≤ a * (5 * a ^ 2 - 10000) * cR + 400 * ((a - 100) * cR ^ 2 + 10000 * (a + 100))) &&
    decide (z5Hi (gDerivZ5 1 a cR) < 0) &&
    decide (0 < z5Lo (qbZ5 1 a cL))

private def coversFromZ (lo hi : ℤ) : List (ℤ × ℤ × ℤ) → Bool
  | [] => decide (hi < lo)
  | (_, cL, cR) :: rest =>
      decide (cL ≤ lo) && decide (lo < cR) && (decide (hi ≤ cR) || coversFromZ cR hi rest)

private def coversDownZ (lo hi : ℤ) : List (ℤ × ℤ × ℤ) → Bool
  | [] => decide (hi < lo)
  | (_, cL, cR) :: rest =>
      decide (hi ≤ cR) && decide (cL < hi) && (decide (cL ≤ lo) || coversDownZ lo cL rest)

private lemma rightCentis_valid :
    (middleRightCentis.all validRightCenti &&
      coversFromZ 100 148 middleRightCentis) = true := by
  decide

private lemma leftCentis_valid :
    (middleLeftCentis.all validLeftCenti &&
      coversDownZ 68 100 middleLeftCentis &&
      middleRightCentis.all (fun t => decide (100 ≤ t.2.1))) = true := by
  decide

private lemma lookupParamA_append_of_exists (L₁ L₂ : List (ℚ × ℚ × ℚ)) (c : ℝ)
    (hex : ∃ t ∈ L₁, (t.2.1 : ℝ) ≤ c ∧ c ≤ (t.2.2 : ℝ)) :
    lookupParamA (L₁ ++ L₂) c = lookupParamA L₁ c := by
  induction L₁ with
  | nil =>
      rcases hex with ⟨_, hmem, _⟩
      cases hmem
  | cons hd tl ih =>
      rcases hd with ⟨a, cL, cR⟩
      dsimp only [List.cons_append]
      by_cases h : (cL : ℝ) ≤ c ∧ c ≤ (cR : ℝ)
      · rw [lookupParamA_cons_pos h, lookupParamA_cons_pos h]
      · rw [lookupParamA_cons_neg h, lookupParamA_cons_neg h]
        apply ih
        rcases hex with ⟨t, hmem, ht⟩
        rcases List.mem_cons.mp hmem with rfl | htl
        · exact absurd ht h
        · exact ⟨t, htl, ht⟩

private lemma lookupParamA_append_of_forall (L₁ L₂ : List (ℚ × ℚ × ℚ)) (c : ℝ)
    (hno : ∀ t ∈ L₁, ¬ ((t.2.1 : ℝ) ≤ c ∧ c ≤ (t.2.2 : ℝ))) :
    lookupParamA (L₁ ++ L₂) c = lookupParamA L₂ c := by
  induction L₁ with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨a, cL, cR⟩
      dsimp only [List.cons_append]
      have hhd : ¬ ((cL : ℝ) ≤ c ∧ c ≤ (cR : ℝ)) := hno (a, cL, cR) List.mem_cons_self
      rw [lookupParamA_cons_neg hhd]
      exact ih (fun t ht => hno t (List.mem_cons_of_mem _ ht))

private lemma lookupParamA_mem_Ioo (L : List (ℚ × ℚ × ℚ)) (c : ℝ)
    (hL : ∀ t ∈ L, (-1 : ℝ) < (t.1 : ℝ) ∧ (t.1 : ℝ) < 1) :
    lookupParamA L c ∈ Ioo (-1 : ℝ) 1 := by
  induction L with
  | nil =>
      dsimp only [lookupParamA]
      exact ⟨by norm_num, by norm_num⟩
  | cons hd tl ih =>
      rcases hd with ⟨a, cL, cR⟩
      by_cases h : (cL : ℝ) ≤ c ∧ c ≤ (cR : ℝ)
      · rw [lookupParamA_cons_pos h]
        exact hL (a, cL, cR) List.mem_cons_self
      · rw [lookupParamA_cons_neg h]
        exact ih (fun t ht => hL t (List.mem_cons_of_mem _ ht))

private lemma coversFromZ_lookup {lo hi : ℤ} {L : List (ℤ × ℤ × ℤ)}
    (hcov : coversFromZ lo hi L = true) {c : ℝ} (hlo : (lo : ℝ) ≤ 100 * c)
    (hhi : 100 * c ≤ (hi : ℝ)) :
    ∃ t ∈ L, (t.2.1 : ℝ) / 100 ≤ c ∧ c ≤ (t.2.2 : ℝ) / 100 ∧
      lookupParamA (L.map centiToRatTriple) c = (t.1 : ℝ) / 100 := by
  induction L generalizing lo with
  | nil =>
      dsimp only [coversFromZ] at hcov
      have hlt : (hi : ℝ) < (lo : ℝ) := by exact_mod_cast of_decide_eq_true hcov
      linarith
  | cons hd tl ih =>
      rcases hd with ⟨a, cL, cR⟩
      dsimp only [coversFromZ] at hcov
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hcov
      rcases hcov with ⟨⟨hcL, hcR⟩, htail⟩
      have hcL_real : (cL : ℝ) / 100 ≤ c := by
        have : (cL : ℝ) ≤ 100 * c := le_trans (by exact_mod_cast hcL) hlo
        linarith
      have hmem_cast :
          ((centiToRatTriple (a, cL, cR)).2.1 : ℝ) = (cL : ℝ) / 100 ∧
            ((centiToRatTriple (a, cL, cR)).2.2 : ℝ) = (cR : ℝ) / 100 ∧
            ((centiToRatTriple (a, cL, cR)).1 : ℝ) = (a : ℝ) / 100 := by
        dsimp [centiToRatTriple]
        push_cast
        exact ⟨rfl, rfl, rfl⟩
      by_cases hle : c ≤ (cR : ℝ) / 100
      · refine ⟨(a, cL, cR), List.mem_cons_self, hcL_real, hle, ?_⟩
        rw [List.map_cons, lookupParamA_cons_pos (by
          rw [hmem_cast.1, hmem_cast.2.1]; exact ⟨hcL_real, hle⟩), hmem_cast.2.2]
      · have hcR_lt : (cR : ℝ) < 100 * c := by linarith
        have htl : coversFromZ cR hi tl = true := by
          rcases htail with hle_hi | htl
          · have hhi_le : (hi : ℝ) ≤ (cR : ℝ) := by exact_mod_cast hle_hi
            linarith
          · exact htl
        obtain ⟨t, htmem, htcL, htcR, htlk⟩ := ih htl hcR_lt.le
        refine ⟨t, List.mem_cons_of_mem _ htmem, htcL, htcR, ?_⟩
        rw [List.map_cons, lookupParamA_cons_neg (by
          rw [hmem_cast.2.1]; exact fun h => hle h.2)]
        exact htlk

private lemma coversDownZ_lookup {lo hi : ℤ} {L : List (ℤ × ℤ × ℤ)}
    (hcov : coversDownZ lo hi L = true) {c : ℝ} (hlo : (lo : ℝ) ≤ 100 * c)
    (hhi : 100 * c ≤ (hi : ℝ)) :
    ∃ t ∈ L, (t.2.1 : ℝ) / 100 ≤ c ∧ c ≤ (t.2.2 : ℝ) / 100 ∧
      lookupParamA (L.map centiToRatTriple) c = (t.1 : ℝ) / 100 := by
  induction L generalizing hi with
  | nil =>
      dsimp only [coversDownZ] at hcov
      have hlt : (hi : ℝ) < (lo : ℝ) := by exact_mod_cast of_decide_eq_true hcov
      linarith
  | cons hd tl ih =>
      rcases hd with ⟨a, cL, cR⟩
      dsimp only [coversDownZ] at hcov
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hcov
      rcases hcov with ⟨⟨hcR, hcL⟩, htail⟩
      have hcR_real : c ≤ (cR : ℝ) / 100 := by
        have : 100 * c ≤ (cR : ℝ) := le_trans hhi (by exact_mod_cast hcR)
        linarith
      have hmem_cast :
          ((centiToRatTriple (a, cL, cR)).2.1 : ℝ) = (cL : ℝ) / 100 ∧
            ((centiToRatTriple (a, cL, cR)).2.2 : ℝ) = (cR : ℝ) / 100 ∧
            ((centiToRatTriple (a, cL, cR)).1 : ℝ) = (a : ℝ) / 100 := by
        dsimp [centiToRatTriple]
        push_cast
        exact ⟨rfl, rfl, rfl⟩
      by_cases hle : (cL : ℝ) / 100 ≤ c
      · refine ⟨(a, cL, cR), List.mem_cons_self, hle, hcR_real, ?_⟩
        rw [List.map_cons, lookupParamA_cons_pos (by
          rw [hmem_cast.1, hmem_cast.2.1]; exact ⟨hle, hcR_real⟩), hmem_cast.2.2]
      · have hc_lt : 100 * c < (cL : ℝ) := by linarith
        have htl : coversDownZ lo cL tl = true := by
          rcases htail with hle_lo | htl
          · have hlo_le : (cL : ℝ) ≤ (lo : ℝ) := by exact_mod_cast hle_lo
            linarith
          · exact htl
        obtain ⟨t, htmem, htcL, htcR, htlk⟩ := ih htl hc_lt.le
        refine ⟨t, List.mem_cons_of_mem _ htmem, htcL, htcR, ?_⟩
        rw [List.map_cons, lookupParamA_cons_neg (by
          rw [hmem_cast.1]; exact fun h => hle h.1)]
        exact htlk

private lemma middleRight_strict_height {t : ℤ × ℤ × ℤ} (ht : validRightCenti t = true)
    {y₁ y₂ : ℝ} (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) (hb : (54 / 100 : ℝ) < y₁ * y₂)
    (hc : y₂ / y₁ ∈ Icc ((t.2.1 : ℝ) / 100) ((t.2.2 : ℝ) / 100))
    (hx : ∃ p ∈ parallelogramPlane ((t.1 : ℝ) / 100) 5, 1 ≤ normSqFunc y₁ y₂ p.1 p.2) :
    √5 / 4 < y₁ * y₂ := by
  rcases t with ⟨a, cL, cR⟩
  dsimp only [validRightCenti] at ht
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
  rcases ht with ⟨⟨⟨⟨⟨⟨⟨⟨⟨ha1, ha2⟩, hcL1⟩, hcLR⟩, hcR32⟩, hH⟩, ha_le⟩, hD⟩, hg2'⟩, hR⟩
  set ar : ℝ := (a : ℝ) / 100
  set cLr : ℝ := (cL : ℝ) / 100
  set cRr : ℝ := (cR : ℝ) / 100
  have ha_mem : ar ∈ Ioo (-1 : ℝ) 1 := by
    have h1 : (-100 : ℝ) < (a : ℝ) := by exact_mod_cast ha1
    have h2 : (a : ℝ) < 100 := by exact_mod_cast ha2
    dsimp [ar]; exact ⟨by linarith, by linarith⟩
  have hcL_z : (100 : ℝ) ≤ (cL : ℝ) := by exact_mod_cast hcL1
  have hcLR_z : (cL : ℝ) < (cR : ℝ) := by exact_mod_cast hcLR
  have hcR_z : (cR : ℝ) ≤ 150 := by exact_mod_cast hcR32
  have hcL_ge : (1 : ℝ) ≤ cLr := by dsimp [cLr]; linarith
  have hcLR_r : cLr < cRr := by dsimp [cLr, cRr]; linarith
  have hcR_le : cRr ≤ 3 / 2 := by dsimp [cRr]; linarith
  have hcL_pos : (0 : ℝ) < (cL : ℝ) := by linarith
  have hcR_pos : (0 : ℝ) < (cR : ℝ) := by linarith
  have hcL_ne : cL ≠ 0 := by omega
  have hcR_ne : cR ≠ 0 := by omega
  have h100a_pos : (0 : ℝ) < 100 + (a : ℝ) := by
    have h1 : (-100 : ℝ) < (a : ℝ) := by exact_mod_cast ha1
    linarith
  have hH_r : 0 ≤ auxHTilde ar cLr := by
    have hH_z : (0 : ℝ) ≤ 3 * (100 - (a : ℝ)) ^ 2 * (cL : ℝ) +
        200 * (100 + (a : ℝ)) ^ 2 - 3000000 := by exact_mod_cast hH
    have hid :
        300 * (100 + (a : ℝ)) ^ 2 * auxHTilde ar cLr =
          3 * (100 - (a : ℝ)) ^ 2 * (cL : ℝ) + 200 * (100 + (a : ℝ)) ^ 2 - 3000000 := by
      rw [auxHTilde_def]
      dsimp [ar, cLr]
      field_simp
      ring
    have hmul : 0 ≤ 300 * (100 + (a : ℝ)) ^ 2 * auxHTilde ar cLr := by linarith
    exact nonneg_of_mul_nonneg_right hmul (by positivity)
  have ha_le_r : ar ≤ (cLr ^ 2 - 1) / (cLr ^ 2 + 1) := by
    have ha_z : (a : ℝ) * ((cL : ℝ) ^ 2 + 10000) ≤ 100 * ((cL : ℝ) ^ 2 - 10000) := by
      exact_mod_cast ha_le
    rw [le_div_iff₀ (by positivity)]
    dsimp [ar, cLr]
    nlinarith
  have hD_r : middleD ar cLr ≤ 0 := by
    have hD_z : (a : ℝ) * (5 * (a : ℝ) ^ 2 - 10000) * (cL : ℝ) +
        400 * (((a : ℝ) - 100) * (cL : ℝ) ^ 2 + 10000 * ((a : ℝ) + 100)) ≤ 0 := by
      exact_mod_cast hD
    have hid :
        16000000 * (cL : ℝ) * middleD ar cLr =
          √5 * ((a : ℝ) * (5 * (a : ℝ) ^ 2 - 10000) * (cL : ℝ) +
            400 * (((a : ℝ) - 100) * (cL : ℝ) ^ 2 + 10000 * ((a : ℝ) + 100))) := by
      rw [middleD_def]
      dsimp [ar, cLr]
      field_simp
      ring
    have hmul : 16000000 * (cL : ℝ) * middleD ar cLr ≤ 0 := by
      rw [hid]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg 5) hD_z
    exact nonpos_of_mul_nonpos_right hmul (by positivity)
  have hg2'_r :
      0 < ((√5 * ar - 2) / 4 - √5 / 4) ^ 2 -
        ((√5 * ar - 2) / 4 + √5 / 4) ^ 2 * cLr ^ (-2 : ℤ) := by
    have hq := z5Eval_pos_of_lo hg2'
    rw [z5Eval_gDerivZ5 (-1) a cL hcL_ne] at hq
    have hpos := pos_of_mul_pos_right hq (by positivity : (0 : ℝ) ≤ 160000 * (cL : ℝ) ^ 2)
    have heq :
        ((√5 * ((a : ℝ) / 100) + 2 * ((-1 : ℤ) : ℝ)) / 4 - √5 / 4) ^ 2 -
            ((√5 * ((a : ℝ) / 100) + 2 * ((-1 : ℤ) : ℝ)) / 4 + √5 / 4) ^ 2 *
              ((cL : ℝ) / 100) ^ (-2 : ℤ) =
          ((√5 * ar - 2) / 4 - √5 / 4) ^ 2 -
            ((√5 * ar - 2) / 4 + √5 / 4) ^ 2 * cLr ^ (-2 : ℤ) := by
      dsimp [ar, cLr]
      push_cast
      ring
    rwa [heq] at hpos
  have hR_r :
      0 < quadBoundR ((((ar * √5 - 2) / 4) ^ 2 - 5 / 16) ^ 2)
        (((ar * √5 - 2) / 4 - √5 / 4) ^ 2 * cRr +
          ((ar * √5 - 2) / 4 + √5 / 4) ^ 2 * cRr⁻¹) := by
    have hq := z5Eval_pos_of_lo hR
    rw [z5Eval_qbZ5 (-1) a cR hcR_ne] at hq
    have hpos := pos_of_mul_pos_right hq (by positivity : (0 : ℝ) ≤ 1600000000 * (cR : ℝ))
    have heq :
        quadBoundR
            ((((((a : ℝ) / 100) * √5 + 2 * ((-1 : ℤ) : ℝ)) / 4) ^ 2 - 5 / 16) ^ 2)
            (((((a : ℝ) / 100) * √5 + 2 * ((-1 : ℤ) : ℝ)) / 4 - √5 / 4) ^ 2 * ((cR : ℝ) / 100) +
              ((((a : ℝ) / 100) * √5 + 2 * ((-1 : ℤ) : ℝ)) / 4 + √5 / 4) ^ 2 *
                ((cR : ℝ) / 100)⁻¹) =
          quadBoundR ((((ar * √5 - 2) / 4) ^ 2 - 5 / 16) ^ 2)
            (((ar * √5 - 2) / 4 - √5 / 4) ^ 2 * cRr +
              ((ar * √5 - 2) / 4 + √5 / 4) ^ 2 * cRr⁻¹) := by
      rw [quadBoundR_def, quadBoundR_def]
      dsimp [ar, cRr]
      push_cast
      ring
    rwa [heq] at hpos
  exact right_subinterval_strict_height_bound ha_mem hcL_ge hcLR_r hcR_le hH_r ha_le_r hD_r
    hg2'_r hR_r hy₁ hy₂ hb hc hx

private lemma middleLeft_strict_height {t : ℤ × ℤ × ℤ} (ht : validLeftCenti t = true)
    {y₁ y₂ : ℝ} (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) (hb : (54 / 100 : ℝ) < y₁ * y₂)
    (hc : y₂ / y₁ ∈ Icc ((t.2.1 : ℝ) / 100) ((t.2.2 : ℝ) / 100))
    (hx : ∃ p ∈ parallelogramPlane ((t.1 : ℝ) / 100) 5, 1 ≤ normSqFunc y₁ y₂ p.1 p.2) :
    √5 / 4 < y₁ * y₂ := by
  rcases t with ⟨a, cL, cR⟩
  dsimp only [validLeftCenti] at ht
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
  rcases ht with ⟨⟨⟨⟨⟨⟨⟨⟨⟨ha1, ha2⟩, hcL12⟩, hcLR⟩, hcR1⟩, hH⟩, hle_a⟩, hD⟩, hg1'⟩, hR⟩
  set ar : ℝ := (a : ℝ) / 100
  set cLr : ℝ := (cL : ℝ) / 100
  set cRr : ℝ := (cR : ℝ) / 100
  have ha_mem : ar ∈ Ioo (-1 : ℝ) 1 := by
    have h1 : (-100 : ℝ) < (a : ℝ) := by exact_mod_cast ha1
    have h2 : (a : ℝ) < 100 := by exact_mod_cast ha2
    dsimp [ar]; exact ⟨by linarith, by linarith⟩
  have hcL_z : (50 : ℝ) ≤ (cL : ℝ) := by exact_mod_cast hcL12
  have hcLR_z : (cL : ℝ) < (cR : ℝ) := by exact_mod_cast hcLR
  have hcR_z : (cR : ℝ) ≤ 100 := by exact_mod_cast hcR1
  have hcL_ge : (1 / 2 : ℝ) ≤ cLr := by dsimp [cLr]; linarith
  have hcLR_r : cLr < cRr := by dsimp [cLr, cRr]; linarith
  have hcR_le : cRr ≤ 1 := by dsimp [cRr]; linarith
  have hcL_pos : (0 : ℝ) < (cL : ℝ) := by linarith
  have hcR_pos : (0 : ℝ) < (cR : ℝ) := by linarith
  have hcL_ne : cL ≠ 0 := by omega
  have hcR_ne : cR ≠ 0 := by omega
  have h100a_pos : (0 : ℝ) < 100 + (a : ℝ) := by
    have h1 : (-100 : ℝ) < (a : ℝ) := by exact_mod_cast ha1
    linarith
  have hH_r : 0 ≤ auxHTilde ar cLr := by
    have hH_z : (0 : ℝ) ≤ 3 * (100 - (a : ℝ)) ^ 2 * (cL : ℝ) +
        200 * (100 + (a : ℝ)) ^ 2 - 3000000 := by exact_mod_cast hH
    have hid :
        300 * (100 + (a : ℝ)) ^ 2 * auxHTilde ar cLr =
          3 * (100 - (a : ℝ)) ^ 2 * (cL : ℝ) + 200 * (100 + (a : ℝ)) ^ 2 - 3000000 := by
      rw [auxHTilde_def]
      dsimp [ar, cLr]
      field_simp
      ring
    have hmul : 0 ≤ 300 * (100 + (a : ℝ)) ^ 2 * auxHTilde ar cLr := by linarith
    exact nonneg_of_mul_nonneg_right hmul (by positivity)
  have hle_a_r : (cRr ^ 2 - 1) / (cRr ^ 2 + 1) ≤ ar := by
    have ha_z : 100 * ((cR : ℝ) ^ 2 - 10000) ≤ (a : ℝ) * ((cR : ℝ) ^ 2 + 10000) := by
      exact_mod_cast hle_a
    rw [div_le_iff₀ (by positivity)]
    dsimp [ar, cRr]
    nlinarith
  have hD_r : 0 ≤ middleD ar cRr := by
    have hD_z : 0 ≤ (a : ℝ) * (5 * (a : ℝ) ^ 2 - 10000) * (cR : ℝ) +
        400 * (((a : ℝ) - 100) * (cR : ℝ) ^ 2 + 10000 * ((a : ℝ) + 100)) := by
      exact_mod_cast hD
    have hid :
        16000000 * (cR : ℝ) * middleD ar cRr =
          √5 * ((a : ℝ) * (5 * (a : ℝ) ^ 2 - 10000) * (cR : ℝ) +
            400 * (((a : ℝ) - 100) * (cR : ℝ) ^ 2 + 10000 * ((a : ℝ) + 100))) := by
      rw [middleD_def]
      dsimp [ar, cRr]
      field_simp
      ring
    have hmul : 0 ≤ 16000000 * (cR : ℝ) * middleD ar cRr := by
      rw [hid]
      exact mul_nonneg (Real.sqrt_nonneg 5) hD_z
    exact nonneg_of_mul_nonneg_right hmul (by positivity)
  have hg1'_r :
      ((√5 * ar + 2) / 4 - √5 / 4) ^ 2 -
        ((√5 * ar + 2) / 4 + √5 / 4) ^ 2 * cRr ^ (-2 : ℤ) < 0 := by
    have hq := z5Eval_neg_of_hi hg1'
    rw [z5Eval_gDerivZ5 1 a cR hcR_ne] at hq
    have hneg := neg_of_mul_neg_right hq (by positivity : (0 : ℝ) ≤ 160000 * (cR : ℝ) ^ 2)
    have heq :
        ((√5 * ((a : ℝ) / 100) + 2 * ((1 : ℤ) : ℝ)) / 4 - √5 / 4) ^ 2 -
            ((√5 * ((a : ℝ) / 100) + 2 * ((1 : ℤ) : ℝ)) / 4 + √5 / 4) ^ 2 *
              ((cR : ℝ) / 100) ^ (-2 : ℤ) =
          ((√5 * ar + 2) / 4 - √5 / 4) ^ 2 -
            ((√5 * ar + 2) / 4 + √5 / 4) ^ 2 * cRr ^ (-2 : ℤ) := by
      dsimp [ar, cRr]
      push_cast
      ring
    rwa [heq] at hneg
  have hR_r :
      0 < quadBoundR ((((ar * √5 + 2) / 4) ^ 2 - 5 / 16) ^ 2)
        (((ar * √5 + 2) / 4 - √5 / 4) ^ 2 * cLr +
          ((ar * √5 + 2) / 4 + √5 / 4) ^ 2 * cLr⁻¹) := by
    have hq := z5Eval_pos_of_lo hR
    rw [z5Eval_qbZ5 1 a cL hcL_ne] at hq
    have hpos := pos_of_mul_pos_right hq (by positivity : (0 : ℝ) ≤ 1600000000 * (cL : ℝ))
    have heq :
        quadBoundR
            ((((((a : ℝ) / 100) * √5 + 2 * ((1 : ℤ) : ℝ)) / 4) ^ 2 - 5 / 16) ^ 2)
            (((((a : ℝ) / 100) * √5 + 2 * ((1 : ℤ) : ℝ)) / 4 - √5 / 4) ^ 2 * ((cL : ℝ) / 100) +
              ((((a : ℝ) / 100) * √5 + 2 * ((1 : ℤ) : ℝ)) / 4 + √5 / 4) ^ 2 *
                ((cL : ℝ) / 100)⁻¹) =
          quadBoundR ((((ar * √5 + 2) / 4) ^ 2 - 5 / 16) ^ 2)
            (((ar * √5 + 2) / 4 - √5 / 4) ^ 2 * cLr +
              ((ar * √5 + 2) / 4 + √5 / 4) ^ 2 * cLr⁻¹) := by
      rw [quadBoundR_def, quadBoundR_def]
      dsimp [ar, cLr]
      push_cast
      ring
    rwa [heq] at hpos
  exact left_subinterval_strict_height_bound ha_mem hcL_ge hcLR_r hcR_le hH_r hle_a_r hD_r
    hg1'_r hR_r hy₁ hy₂ hb hc hx

/-- For every `c : ℝ`, the selected parameter `middleParamA c` lies in `(-1, 1)`. -/
theorem middleParamA_mem_Ioo (c : ℝ) : middleParamA c ∈ Ioo (-1 : ℝ) 1 := by
  rw [middleParamA_def]
  apply lookupParamA_mem_Ioo
  intro t ht
  rcases List.mem_append.mp ht with hR | hL
  · rw [middleRightIntervals_eq_map] at hR
    rcases List.mem_map.mp hR with ⟨s, hs, rfl⟩
    have hv := List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp rightCentis_valid).1 s hs
    dsimp only [validRightCenti] at hv
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
    have ha1 : (-100 : ℝ) < (s.1 : ℝ) := by exact_mod_cast hv.1.1.1.1.1.1.1.1.1
    have ha2 : (s.1 : ℝ) < 100 := by exact_mod_cast hv.1.1.1.1.1.1.1.1.2
    dsimp [centiToRatTriple]
    push_cast
    exact ⟨by linarith, by linarith⟩
  · rw [middleLeftIntervals_eq_map] at hL
    rcases List.mem_map.mp hL with ⟨s, hs, rfl⟩
    have hv := List.all_eq_true.mp
      ((Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp leftCentis_valid).1).1) s hs
    dsimp only [validLeftCenti] at hv
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
    have ha1 : (-100 : ℝ) < (s.1 : ℝ) := by exact_mod_cast hv.1.1.1.1.1.1.1.1.1
    have ha2 : (s.1 : ℝ) < 100 := by exact_mod_cast hv.1.1.1.1.1.1.1.1.2
    dsimp [centiToRatTriple]
    push_cast
    exact ⟨by linarith, by linarith⟩

/-- Strict height bound on the right middle half $c \in [1, 1.48]$. -/
theorem middle_right_bound {y₁ y₂ : ℝ} (hy₁ : 0 < y₁) (hy₂ : 0 < y₂)
    (hb : (54 / 100 : ℝ) < y₁ * y₂)
    (hc : y₂ / y₁ ∈ Icc (1 : ℝ) (148 / 100))
    (hx : ∃ p ∈ parallelogramPlane (middleParamA (y₂ / y₁)) 5,
      1 ≤ normSqFunc y₁ y₂ p.1 p.2) :
    √5 / 4 < y₁ * y₂ := by
  have hval := Bool.and_eq_true _ _ |>.mp rightCentis_valid
  obtain ⟨t, htmem, htcL, htcR, hlk⟩ :=
    coversFromZ_lookup hval.2 (c := y₂ / y₁)
      (by norm_num; linarith [hc.1]) (by norm_num; linarith [hc.2])
  have hmem_map :
      centiToRatTriple t ∈ middleRightIntervals := by
    rw [middleRightIntervals_eq_map]
    exact List.mem_map_of_mem htmem
  have htc_rat :
      ((centiToRatTriple t).2.1 : ℝ) ≤ y₂ / y₁ ∧
        y₂ / y₁ ≤ ((centiToRatTriple t).2.2 : ℝ) := by
    dsimp [centiToRatTriple]
    push_cast
    exact ⟨htcL, htcR⟩
  have hparam : middleParamA (y₂ / y₁) = (t.1 : ℝ) / 100 := by
    rw [middleParamA_def,
      lookupParamA_append_of_exists middleRightIntervals middleLeftIntervals (y₂ / y₁)
        ⟨centiToRatTriple t, hmem_map, htc_rat⟩,
      middleRightIntervals_eq_map, hlk]
  rw [hparam] at hx
  exact middleRight_strict_height (List.all_eq_true.mp hval.1 t htmem)
    hy₁ hy₂ hb ⟨htcL, htcR⟩ hx

/-- Strict height bound on the left middle half $c \in [0.68, 1]$. -/
theorem middle_left_bound {y₁ y₂ : ℝ} (hy₁ : 0 < y₁) (hy₂ : 0 < y₂)
    (hb : (54 / 100 : ℝ) < y₁ * y₂)
    (hc : y₂ / y₁ ∈ Icc (68 / 100 : ℝ) 1)
    (hx : ∃ p ∈ parallelogramPlane (middleParamA (y₂ / y₁)) 5,
      1 ≤ normSqFunc y₁ y₂ p.1 p.2) :
    √5 / 4 < y₁ * y₂ := by
  rcases hc.2.eq_or_lt with h1 | hlt1
  · exact middle_right_bound hy₁ hy₂ hb ⟨h1.ge, by linarith⟩ hx
  · have hval1 := Bool.and_eq_true _ _ |>.mp leftCentis_valid
    have hval2 := Bool.and_eq_true _ _ |>.mp hval1.1
    obtain ⟨t, htmem, htcL, htcR, hlk⟩ :=
      coversDownZ_lookup hval2.2 (c := y₂ / y₁)
        (by norm_num; linarith [hc.1]) (by norm_num; linarith [hc.2])
    have hno : ∀ s ∈ middleRightIntervals,
        ¬ ((s.2.1 : ℝ) ≤ y₂ / y₁ ∧ y₂ / y₁ ≤ (s.2.2 : ℝ)) := by
      intro s hs hmem
      rw [middleRightIntervals_eq_map] at hs
      rcases List.mem_map.mp hs with ⟨u, hu, rfl⟩
      have hu1 : (100 : ℤ) ≤ u.2.1 := of_decide_eq_true (List.all_eq_true.mp hval1.2 u hu)
      have hu1_r : (100 : ℝ) ≤ (u.2.1 : ℝ) := by exact_mod_cast hu1
      dsimp [centiToRatTriple] at hmem
      push_cast at hmem
      linarith [hmem.1]
    have hparam : middleParamA (y₂ / y₁) = (t.1 : ℝ) / 100 := by
      rw [middleParamA_def,
        lookupParamA_append_of_forall middleRightIntervals middleLeftIntervals (y₂ / y₁) hno,
        middleLeftIntervals_eq_map, hlk]
    rw [hparam] at hx
    exact middleLeft_strict_height (List.all_eq_true.mp hval2.1 t htmem)
      hy₁ hy₂ hb ⟨htcL, htcR⟩ hx

/-- Strict height bound on the entire middle interval $c \in [0.68, 1.48]$. -/
theorem middle_interval_bound {y₁ y₂ : ℝ} (hy₁ : 0 < y₁) (hy₂ : 0 < y₂)
    (hb : (54 / 100 : ℝ) < y₁ * y₂)
    (hc : y₂ / y₁ ∈ Icc (68 / 100 : ℝ) (148 / 100))
    (hx : ∃ p ∈ parallelogramPlane (middleParamA (y₂ / y₁)) 5,
      1 ≤ normSqFunc y₁ y₂ p.1 p.2) :
    √5 / 4 < y₁ * y₂ := by
  rcases le_or_gt (y₂ / y₁) 1 with hle | hgt
  · exact middle_left_bound hy₁ hy₂ hb ⟨hc.1, hle⟩ hx
  · exact middle_right_bound hy₁ hy₂ hb ⟨hgt.le, hc.2⟩ hx

end Papers.arxiv_2403_00469

end
