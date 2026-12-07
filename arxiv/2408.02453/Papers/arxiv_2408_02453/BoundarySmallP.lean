module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petar Melentijević, "Best constants in
   reverse Riesz-type inequalities for analytic and co-analytic projections", arXiv:2408.02453,
   https://arxiv.org/abs/2408.02453, DOI: https://doi.org/10.1016/j.jmaa.2025.129336. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Small-Exponent Boundary Inequalities for Reverse Riesz Projections

This module proves the boundary inequalities on $(p, r)$ with $1 < p \le 2$ and $0 \le r \le 1$
corresponding to the boundary ray $t = \pi$ in the small-exponent reverse Riesz-type projection
estimate:

1. **Cotangent-sine power bound on $[4 / 3, 2]$**
   (`one_add_cot_rpow_le_two_rpow_mul_sin_rpow`):
   $$(1 + \cot(\pi / (2 p)))^{1 - p / 2} \le 2^{p - 1} \sin^p(\pi / (2 p))$$
   proved via the weighted arithmetic-geometric mean inequality, convexity of
   $\frac{p}{2}\cot^2\frac{\pi}{2p} + (1 - \frac{p}{2})\cot\frac{\pi}{2p}$ on $[4/3, 2]$, secant
   majorants on $[4/3, 3/2]$ and $[3/2, 8/5]$, and convexity of the difference on $[8/5, 2]$.
2. **Cotangent-sine quadratic bound on $(1, 4 / 3]$**
   (`cot_sq_le_one_sub_four_div_four_rpow_sin_rpow`):
   $$\cot^2(\pi / (2 p)) \le 1 - \frac{4}{4^p \sin^{2 p}(\pi / (2 p))}$$
   proved under the substitution $x = \cot(\pi / (2 p)) \in (0, \sqrt{2} - 1]$ via tangent-line
   minorants of $x \mapsto \pi / (2 (\pi / 2 - \arctan x))$ at $x = 0$ and $x = 1 / 3$ and
   concavity of the resulting logarithmic lower bounds on $[0, 1 / 3]$ and
   $[1 / 3, \sqrt{2} - 1]$.
3. **Boundary inequality for $s = p$ and power-mean extension to $s \ge p$**
   (`rieszBoundarySmall_le_zero`, `rieszBoundarySmall_le_zero_of_le`):
   $$\frac{(1 - r)^p}{2^p \sin^p(\pi / (2 p))} - \left(\frac{1 + r^s}{2}\right)^{p / s}
     + r^{p / 2} \cot(\pi / (2 p)) \le 0$$
   for all $1 < p \le 2$, $s \ge p$, and $0 \le r \le 1$.

## Main declarations

* `one_add_cot_rpow_le_two_rpow_mul_sin_rpow`: $(1 + \cot(\pi/(2p)))^{1 - p/2} \le
  2^{p - 1} \sin^p(\pi/(2p))$ for $4/3 \le p \le 2$.
* `cot_sq_le_one_sub_four_div_four_rpow_sin_rpow`: $\cot^2(\pi/(2p)) \le
  1 - 4 / (4^p \sin^{2p}(\pi/(2p)))$ for $1 < p \le 4/3$.
* `rieszBoundarySmall_le_zero`: boundary inequality for $s = p$, $1 < p \le 2$, and
  $0 \le r \le 1$.
* `rieszBoundarySmall_le_zero_of_le`: extension to all exponents $s \ge p$ via the
  power-mean inequality $((1 + r^p)/2) \le ((1 + r^s)/2)^{p/s}$.

## Source correspondence

* `main.tex` (`arXiv:2408.02453v3`):
  * Section 5, `\label{prvisl}` (lines 430–432, proved on lines 449–489):
    `one_add_cot_rpow_le_two_rpow_mul_sin_rpow`.
  * Section 5, `\label{drugisl}` (lines 444–446, proved on lines 491–525):
    `cot_sq_le_one_sub_four_div_four_rpow_sin_rpow`.
  * Section 5, main $t = \pi$ boundary estimate (lines 412–447):
    `rieszBoundarySmall_le_zero`.
  * Section 4, power-mean reduction from $s \ge p$ to $s = p$ (line 290) combined with Section 5:
    `rieszBoundarySmall_le_zero_of_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_02453

open Real Set
open scoped Real

/-! ### 1. Monotonicity, Convexity, Trigonometric, and Numerical Preliminaries -/

private lemma monotoneOn_Icc_of_hasDerivAt {f : ℝ → ℝ} (f' : ℝ → ℝ) {a b : ℝ}
    (hfc : ContinuousOn f (Icc a b))
    (hfd : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Ioo a b, 0 ≤ f' x) : MonotoneOn f (Icc a b) := by
  intro x hx y hy hxy
  rcases hxy.eq_or_lt with rfl | hlt
  · exact le_rfl
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hlt
      (hfc.mono (Icc_subset_Icc hx.1 hy.2))
      (fun z hz ↦ hfd z ⟨lt_of_le_of_lt hx.1 hz.1, lt_of_lt_of_le hz.2 hy.2⟩)
    have hnonneg : 0 ≤ (f y - f x) / (y - x) :=
      hslope ▸ hf' c ⟨lt_of_le_of_lt hx.1 hc.1, lt_of_lt_of_le hc.2 hy.2⟩
    rw [le_div_iff₀ (sub_pos.mpr hlt), zero_mul] at hnonneg
    linarith

private lemma antitoneOn_Icc_of_hasDerivAt {f : ℝ → ℝ} (f' : ℝ → ℝ) {a b : ℝ}
    (hfc : ContinuousOn f (Icc a b))
    (hfd : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Ioo a b, f' x ≤ 0) : AntitoneOn f (Icc a b) := by
  have hmono := monotoneOn_Icc_of_hasDerivAt (f := fun x ↦ -f x) (fun x ↦ -f' x)
    hfc.neg (fun x hx ↦ (hfd x hx).fun_neg) (fun x hx ↦ neg_nonneg.mpr (hf' x hx))
  exact fun x hx y hy hxy ↦ neg_le_neg_iff.mp (hmono hx hy hxy)

private lemma convexOn_Icc_of_hasDerivAt2_nonneg {f : ℝ → ℝ} (f' f'' : ℝ → ℝ) {a b : ℝ}
    (hfc : ContinuousOn f (Icc a b))
    (hf' : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hf'' : ∀ x ∈ Ioo a b, HasDerivAt f' (f'' x) x)
    (hpos : ∀ x ∈ Ioo a b, 0 ≤ f'' x) : ConvexOn ℝ (Icc a b) f := by
  refine convexOn_of_hasDerivWithinAt2_nonneg (f' := f') (f'' := f'') (convex_Icc a b) hfc
    ?_ ?_ ?_
  · rw [interior_Icc]; exact fun x hx ↦ (hf' x hx).hasDerivWithinAt
  · rw [interior_Icc]; exact fun x hx ↦ (hf'' x hx).hasDerivWithinAt
  · rw [interior_Icc]; exact hpos

private lemma concaveOn_Icc_of_hasDerivAt2_nonpos {f : ℝ → ℝ} (f' f'' : ℝ → ℝ) {a b : ℝ}
    (hfc : ContinuousOn f (Icc a b))
    (hf' : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hf'' : ∀ x ∈ Ioo a b, HasDerivAt f' (f'' x) x)
    (hneg : ∀ x ∈ Ioo a b, f'' x ≤ 0) : ConcaveOn ℝ (Icc a b) f := by
  refine concaveOn_of_hasDerivWithinAt2_nonpos (f' := f') (f'' := f'') (convex_Icc a b) hfc
    ?_ ?_ ?_
  · rw [interior_Icc]; exact fun x hx ↦ (hf' x hx).hasDerivWithinAt
  · rw [interior_Icc]; exact fun x hx ↦ (hf'' x hx).hasDerivWithinAt
  · rw [interior_Icc]; exact hneg

private lemma convexOn_le_secant_Icc {f : ℝ → ℝ} {a b x : ℝ}
    (hf : ConvexOn ℝ (Icc a b) f) (hab : a < b) (hx : x ∈ Icc a b) :
    f x ≤ (b - x) / (b - a) * f a + (x - a) / (b - a) * f b := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hw1 : 0 ≤ (b - x) / (b - a) := div_nonneg (sub_nonneg.mpr hx.2) hba.le
  have hw2 : 0 ≤ (x - a) / (b - a) := div_nonneg (sub_nonneg.mpr hx.1) hba.le
  have hw : (b - x) / (b - a) + (x - a) / (b - a) = 1 := by
    rw [← add_div, sub_add_sub_cancel, div_self hba.ne']
  have hpt : ((b - x) / (b - a)) • a + ((x - a) / (b - a)) • b = x := by
    simp only [smul_eq_mul]; field_simp [hba.ne']; ring
  have h := hf.2 (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hw1 hw2 hw
  rwa [hpt, smul_eq_mul, smul_eq_mul] at h

private lemma convexOn_le_max_Icc {f : ℝ → ℝ} {a b x : ℝ}
    (hf : ConvexOn ℝ (Icc a b) f) (hab : a < b) (hx : x ∈ Icc a b) :
    f x ≤ max (f a) (f b) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hw1 : 0 ≤ (b - x) / (b - a) := div_nonneg (sub_nonneg.mpr hx.2) hba.le
  have hw2 : 0 ≤ (x - a) / (b - a) := div_nonneg (sub_nonneg.mpr hx.1) hba.le
  calc f x ≤ (b - x) / (b - a) * f a + (x - a) / (b - a) * f b :=
        convexOn_le_secant_Icc hf hab hx
    _ ≤ (b - x) / (b - a) * max (f a) (f b) + (x - a) / (b - a) * max (f a) (f b) := by
      gcongr
      · exact le_max_left _ _
      · exact le_max_right _ _
    _ = max (f a) (f b) := by
      rw [← add_mul, ← add_div, sub_add_sub_cancel, div_self hba.ne', one_mul]

private lemma concaveOn_min_le_Icc {f : ℝ → ℝ} {a b x : ℝ}
    (hf : ConcaveOn ℝ (Icc a b) f) (hab : a < b) (hx : x ∈ Icc a b) :
    min (f a) (f b) ≤ f x := by
  have h := convexOn_le_max_Icc hf.neg hab hx
  dsimp only [Pi.neg_apply] at h
  rwa [max_neg_neg, neg_le_neg_iff] at h

private lemma one_add_cot_sq {θ : ℝ} (hsin : sin θ ≠ 0) :
    1 + cot θ ^ 2 = 1 / sin θ ^ 2 := by
  rw [cot_eq_cos_div_sin, div_pow, one_add_div (pow_ne_zero 2 hsin), sin_sq_add_cos_sq]

private lemma sin_pi_div_two_mul_pos {p : ℝ} (hp : 1 ≤ p) :
    0 < sin (π / (2 * p)) := by
  apply sin_pos_of_pos_of_lt_pi (by positivity)
  calc π / (2 * p) ≤ π / (2 * 1) := by gcongr
    _ < π := by linarith [pi_pos]

private lemma cot_pi_div_two_mul_pos {p : ℝ} (hp : 1 < p) :
    0 < cot (π / (2 * p)) := by
  rw [cot_eq_cos_div_sin]
  refine div_pos (cos_pos_of_mem_Ioo ⟨?_, ?_⟩) (sin_pi_div_two_mul_pos hp.le)
  · linarith [pi_pos, show (0 : ℝ) < π / (2 * p) by positivity]
  · rw [div_lt_div_iff₀ (by positivity) two_pos]; nlinarith [pi_pos]

private lemma cot_pi_div_four : cot (π / 4) = 1 := by
  rw [cot_eq_cos_div_sin, cos_pi_div_four, sin_pi_div_four, div_self (by positivity)]

private lemma cot_pi_div_three : cot (π / 3) = 1 / √3 := by
  rw [cot_eq_cos_div_sin, cos_pi_div_three, sin_pi_div_three]; field_simp

private lemma cot_three_pi_div_eight : cot (3 * π / 8) = √2 - 1 := by
  have hsin : sin (3 * π / 8) ≠ 0 :=
    (sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [pi_pos])).ne'
  have hcos : cos (3 * π / 8) ≠ 0 :=
    (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩).ne'
  have h2θ : 2 * (3 * π / 8) = π - π / 4 := by ring
  have hsin2 : sin (2 * (3 * π / 8)) = √2 / 2 := by rw [h2θ, sin_pi_sub, sin_pi_div_four]
  have hcos2 : cos (2 * (3 * π / 8)) = -(√2 / 2) := by rw [h2θ, cos_pi_sub, cos_pi_div_four]
  have hid : (1 + cos (2 * (3 * π / 8))) / sin (2 * (3 * π / 8)) = cot (3 * π / 8) := by
    rw [cot_eq_cos_div_sin, cos_two_mul, sin_two_mul]
    field_simp [hsin, hcos]; ring
  rw [← hid, hcos2, hsin2]
  have h2 : √2 ≠ 0 := by positivity
  field_simp [h2]
  nlinarith [sq_sqrt (zero_le_two : (0 : ℝ) ≤ 2)]

private lemma hasDerivAt_cot_pi_div_two_mul {p : ℝ} (hp : 1 ≤ p) :
    HasDerivAt (fun q ↦ cot (π / (2 * q))) (π / (2 * p ^ 2 * sin (π / (2 * p)) ^ 2)) p := by
  have hp0 : p ≠ 0 := by linarith
  have hs0 : sin (π / (2 * p)) ≠ 0 := (sin_pi_div_two_mul_pos hp).ne'
  have hθ : HasDerivAt (fun q : ℝ ↦ π / (2 * q)) (-π / (2 * p ^ 2)) p := by
    convert (hasDerivAt_inv hp0).const_mul (π / 2) using 1
    · ext q; ring
    · field_simp [hp0]
  have hcs := (hasDerivAt_cos (π / (2 * p))).fun_div (hasDerivAt_sin (π / (2 * p))) hs0
  have hfn : (fun q ↦ cot (π / (2 * q))) = ((fun θ ↦ cos θ / sin θ) ∘ fun q ↦ π / (2 * q)) := by
    ext q; exact cot_eq_cos_div_sin _
  rw [hfn]
  convert hcs.comp p hθ using 1
  have hsc : sin (π / (2 * p)) ^ 2 + cos (π / (2 * p)) ^ 2 = 1 := sin_sq_add_cos_sq _
  field_simp [hp0, hs0]
  nlinarith [hsc]

private lemma sqrt_two_gt_1414 : (1414 / 1000 : ℝ) < √2 := by
  rw [lt_sqrt (by positivity)]; norm_num

private lemma sqrt_two_lt_14143 : √2 < (14143 / 10000 : ℝ) := by
  rw [sqrt_lt' (by positivity)]; norm_num

private lemma inv_sqrt_three_lt : 1 / √3 < (5774 / 10000 : ℝ) := by
  rw [div_lt_iff₀ (by positivity)]
  have hsq : (10000 / 5774 : ℝ) < √3 := by rw [lt_sqrt (by positivity)]; norm_num
  nlinarith

private lemma lt_two_rpow_of_pow_lt {c a : ℝ} {n : ℕ}
    (h : c ^ n < (2 : ℝ) ^ (a * n)) : c < (2 : ℝ) ^ a := by
  rw [rpow_mul zero_le_two, rpow_natCast] at h
  by_contra! hle
  exact not_le_of_gt h (pow_le_pow_left₀ (by positivity) hle n)

private lemma two_rpow_one_third_gt : (251 / 200 : ℝ) < (2 : ℝ) ^ (1 / 3 : ℝ) :=
  lt_two_rpow_of_pow_lt (n := 3) (by norm_num)

private lemma two_rpow_four_thirds_gt : (251 / 100 : ℝ) < (2 : ℝ) ^ (4 / 3 : ℝ) :=
  lt_two_rpow_of_pow_lt (n := 3) (by norm_num)

private lemma two_rpow_three_fifths_lt : (2 : ℝ) ^ (3 / 5 : ℝ) < (38 / 25 : ℝ) := by
  have h1 : ((2 : ℝ) ^ (3 / 5 : ℝ)) ^ (5 : ℕ) < (38 / 25 : ℝ) ^ (5 : ℕ) := by
    rw [← rpow_natCast, ← rpow_mul zero_le_two]; norm_num
  by_contra! hle
  exact not_le_of_gt h1 (pow_le_pow_left₀ (by positivity) hle 5)

private lemma seven_add_inv_sqrt_three_div_five_lt :
    (7 + 1 / √3) / 5 < (2 : ℝ) ^ (3 / 5 : ℝ) := by
  have h1 : (7 + 1 / √3) / 5 < (37887 / 25000 : ℝ) := by linarith [inv_sqrt_three_lt]
  have h2 : (37887 / 25000 : ℝ) < (2 : ℝ) ^ (3 / 5 : ℝ) :=
    lt_two_rpow_of_pow_lt (n := 5) (by norm_num)
  exact lt_trans h1 h2

/-! ### 2. Cotangent-Sine Power Inequality on `[4 / 3, 2]` -/

private noncomputable def cotQuadAux (p : ℝ) : ℝ :=
  p / 2 * cot (π / (2 * p)) ^ 2 + (1 - p / 2) * cot (π / (2 * p))

private noncomputable def cotQuadDeriv1 (p : ℝ) : ℝ :=
  let c := cot (π / (2 * p))
  let dc := π / (2 * p ^ 2) * (1 + c ^ 2)
  (c ^ 2 - c) / 2 + (p * c + 1 - p / 2) * dc

private noncomputable def cotQuadSecondDerivNum (x : ℝ) : ℝ :=
  4 * (π - 1) + π * (2 * x - 1) * sin (π * x) + (2 * π + 4) * cos (π * x)

private lemma cotQuadAux_four_thirds : cotQuadAux (4 / 3) = 5 / 3 - √2 := by
  rw [cotQuadAux, show π / (2 * (4 / 3 : ℝ)) = 3 * π / 8 by ring, cot_three_pi_div_eight]
  nlinarith [sq_sqrt (zero_le_two : (0 : ℝ) ≤ 2)]

private lemma cotQuadAux_three_halves : cotQuadAux (3 / 2) = (1 + 1 / √3) / 4 := by
  rw [cotQuadAux, show π / (2 * (3 / 2 : ℝ)) = π / 3 by ring, cot_pi_div_three,
    div_pow, one_pow, sq_sqrt (by positivity)]
  ring

private lemma cotQuadAux_two : cotQuadAux 2 = 1 := by
  rw [cotQuadAux, show π / (2 * (2 : ℝ)) = π / 4 by ring, cot_pi_div_four]; ring

private lemma antitoneOn_cotQuadSecondDerivNum :
    AntitoneOn cotQuadSecondDerivNum (Icc (1 / 2) (3 / 4)) := by
  refine antitoneOn_Icc_of_hasDerivAt
    (fun x ↦ 0 + (2 * π * sin (π * x) + π * (2 * x - 1) * (cos (π * x) * π)) +
      (2 * π + 4) * (-sin (π * x) * π)) ?_ ?_ ?_
  · unfold cotQuadSecondDerivNum; fun_prop
  · intro x _
    unfold cotQuadSecondDerivNum
    have hpx : HasDerivAt (fun y : ℝ ↦ π * y) π x := by
      simpa using (hasDerivAt_id' x).const_mul π
    have hs := (hasDerivAt_sin (π * x)).comp x hpx
    have hc := (hasDerivAt_cos (π * x)).comp x hpx
    have hlin : HasDerivAt (fun y : ℝ ↦ π * (2 * y - 1)) (2 * π) x := by
      convert (((hasDerivAt_id' x).const_mul (2 : ℝ)).sub_const 1).const_mul π using 1; ring
    exact ((hasDerivAt_const x (4 * (π - 1))).fun_add (hlin.fun_mul hs)).fun_add
      (hc.const_mul (2 * π + 4))
  · intro x hx
    have hsin : 0 ≤ sin (π * x) :=
      sin_nonneg_of_nonneg_of_le_pi (by nlinarith [pi_pos, hx.1]) (by nlinarith [pi_pos, hx.2])
    have hcos : cos (π * x) ≤ 0 :=
      cos_nonpos_of_pi_div_two_le_of_le (by nlinarith [pi_pos, hx.1]) (by nlinarith [pi_pos, hx.2])
    have h2x : 0 ≤ 2 * x - 1 := by linarith [hx.1]
    have h1 : 0 ≤ (2 * π + 2) * π * sin (π * x) := by positivity
    have h2 : π ^ 2 * (2 * x - 1) * cos (π * x) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hcos
    linarith

private lemma cotQuadSecondDerivNum_three_fourths_pos :
    0 < cotQuadSecondDerivNum (3 / 4) := by
  unfold cotQuadSecondDerivNum
  rw [show π * (3 / 4 : ℝ) = π - π / 4 by ring, sin_pi_sub, cos_pi_sub,
    sin_pi_div_four, cos_pi_div_four]
  have hs0 : 0 < √2 := by positivity
  nlinarith [pi_gt_d2, sqrt_two_lt_14143]

private lemma cotQuadSecondDerivNum_pos_of_mem_Icc {p : ℝ} (hp : p ∈ Icc (4 / 3) 2) :
    0 < cotQuadSecondDerivNum (1 / p) := by
  have hx : 1 / p ∈ Icc (1 / 2 : ℝ) (3 / 4) :=
    ⟨by rw [div_le_div_iff₀ two_pos (by linarith [hp.1])]; linarith [hp.2],
      by rw [div_le_div_iff₀ (by linarith [hp.1]) (by positivity)]; linarith [hp.1]⟩
  exact lt_of_lt_of_le cotQuadSecondDerivNum_three_fourths_pos
    (antitoneOn_cotQuadSecondDerivNum hx ⟨by norm_num, by norm_num⟩ hx.2)

private lemma cotQuadSecondDerivNum_five_eighths_gt :
    (515 / 100 : ℝ) < cotQuadSecondDerivNum (5 / 8) := by
  have hcos2 : cos (2 * (π * (5 / 8 : ℝ))) = -(√2 / 2) := by
    rw [show 2 * (π * (5 / 8 : ℝ)) = π / 4 + π by ring, cos_add_pi, cos_pi_div_four]
  have hcsq : cos (π * (5 / 8 : ℝ)) ^ 2 = (2 - √2) / 4 := by
    have h := cos_two_mul (π * (5 / 8 : ℝ)); rw [hcos2] at h; linarith
  have hssq : sin (π * (5 / 8 : ℝ)) ^ 2 = (2 + √2) / 4 := by
    linarith [sin_sq_add_cos_sq (π * (5 / 8 : ℝ)), hcsq]
  have hsin_nonneg : 0 ≤ sin (π * (5 / 8 : ℝ)) :=
    sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [pi_pos])
  have hcos_nonpos : cos (π * (5 / 8 : ℝ)) ≤ 0 :=
    cos_nonpos_of_pi_div_two_le_of_le (by linarith [pi_pos]) (by linarith [pi_pos])
  have hsin_gt : (9 / 10 : ℝ) < sin (π * (5 / 8 : ℝ)) := by
    have hsq : (9 / 10 : ℝ) ^ 2 < sin (π * (5 / 8 : ℝ)) ^ 2 := by
      rw [hssq]; linarith [sqrt_two_gt_1414]
    nlinarith
  have hcos_gt : -(2 / 5 : ℝ) < cos (π * (5 / 8 : ℝ)) := by
    have hsq : cos (π * (5 / 8 : ℝ)) ^ 2 < (2 / 5 : ℝ) ^ 2 := by
      rw [hcsq]; linarith [sqrt_two_gt_1414]
    nlinarith
  unfold cotQuadSecondDerivNum
  nlinarith [pi_gt_d4, pi_lt_d4]

private lemma continuousOn_cotQuadAux {a b : ℝ} (ha : 1 < a) :
    ContinuousOn cotQuadAux (Icc a b) := by
  intro p hp
  have hp1 : 1 < p := lt_of_lt_of_le ha hp.1
  have hcot : ContinuousAt (fun q ↦ cot (π / (2 * q))) p :=
    (hasDerivAt_cot_pi_div_two_mul hp1.le).continuousAt
  unfold cotQuadAux
  exact (((continuousAt_id.div_const 2).mul (hcot.pow 2)).add
    ((continuousAt_const.sub (continuousAt_id.div_const 2)).mul hcot)).continuousWithinAt

private lemma hasDerivAt_cotQuadAux {p : ℝ} (hp : 1 ≤ p) :
    HasDerivAt cotQuadAux (cotQuadDeriv1 p) p := by
  have hs0 : sin (π / (2 * p)) ≠ 0 := (sin_pi_div_two_mul_pos hp).ne'
  have hp0 : p ≠ 0 := by linarith
  have hc : HasDerivAt (fun q ↦ cot (π / (2 * q)))
      (π / (2 * p ^ 2) * (1 + cot (π / (2 * p)) ^ 2)) p := by
    convert hasDerivAt_cot_pi_div_two_mul hp using 1
    rw [one_add_cot_sq hs0]; field_simp [hp0, hs0]
  have h1 : HasDerivAt (fun q : ℝ ↦ q / 2) (1 / 2) p := (hasDerivAt_id p).div_const 2
  have h2 : HasDerivAt (fun q : ℝ ↦ 1 - q / 2) (-(1 / 2)) p := h1.const_sub 1
  unfold cotQuadAux cotQuadDeriv1
  convert (h1.fun_mul (hc.fun_pow 2)).fun_add (h2.fun_mul hc) using 1
  ring

private lemma hasDerivAt_cotQuadDeriv1 {p : ℝ} (hp : 1 ≤ p) :
    HasDerivAt cotQuadDeriv1
      (π / (8 * p ^ 3 * sin (π / (2 * p)) ^ 4) * cotQuadSecondDerivNum (1 / p)) p := by
  have hp0 : p ≠ 0 := by linarith
  have hs0 : sin (π / (2 * p)) ≠ 0 := (sin_pi_div_two_mul_pos hp).ne'
  set θ := π / (2 * p)
  set c := cot θ
  set dc := π / (2 * p ^ 2) * (1 + c ^ 2)
  have hc : HasDerivAt (fun q ↦ cot (π / (2 * q))) dc p := by
    convert hasDerivAt_cot_pi_div_two_mul hp using 1
    simp only [dc, c, θ, one_add_cot_sq hs0]; field_simp [hp0, hs0]
  have hinv2 : HasDerivAt (fun q : ℝ ↦ π / (2 * q ^ 2)) (-π / p ^ 3) p := by
    have hpow := ((hasDerivAt_id' p).fun_pow 2).fun_inv (pow_ne_zero 2 hp0)
    convert hpow.const_mul (π / 2) using 1
    · ext q; ring
    · push_cast; field_simp [hp0]
  have h1c : HasDerivAt (fun q ↦ 1 + cot (π / (2 * q)) ^ 2) (2 * c * dc) p := by
    convert (hc.fun_pow 2).const_add 1 using 1; simp only [c, θ]; push_cast; ring
  have hdc := hinv2.fun_mul h1c
  have hpart1 : HasDerivAt (fun q ↦ (cot (π / (2 * q)) ^ 2 - cot (π / (2 * q))) / 2)
      ((2 * c * dc - dc) / 2) p := by
    convert ((hc.fun_pow 2).fun_sub hc).div_const 2 using 1; simp only [c, θ]; push_cast; ring
  have hpart2 : HasDerivAt (fun q ↦ q * cot (π / (2 * q)) + 1 - q / 2)
      (1 * c + p * dc - 1 / 2) p := by
    exact (((hasDerivAt_id' p).fun_mul hc).add_const 1).fun_sub ((hasDerivAt_id' p).div_const 2)
  have htotal : HasDerivAt cotQuadDeriv1
      ((2 * c * dc - dc) / 2 +
        ((1 * c + p * dc - 1 / 2) * dc +
          (p * c + 1 - p / 2) * (-π / p ^ 3 * (1 + c ^ 2) + π / (2 * p ^ 2) * (2 * c * dc))))
      p := hpart1.fun_add (hpart2.fun_mul hdc)
  convert htotal using 1
  have h2θ : π * (1 / p) = 2 * θ := by simp only [θ]; field_simp [hp0]
  have hs2 : sin (π * (1 / p)) = 2 * sin θ * cos θ := by rw [h2θ, sin_two_mul]
  have hc2 : cos (π * (1 / p)) = cos θ ^ 2 - sin θ ^ 2 := by rw [h2θ, cos_two_mul']
  have hcos_sq : cos θ ^ 2 = 1 - sin θ ^ 2 := by linarith [sin_sq_add_cos_sq θ]
  simp only [cotQuadSecondDerivNum, hs2, hc2, dc, c, cot_eq_cos_div_sin]
  have h1 : 1 + (cos θ / sin θ) ^ 2 = 1 / sin θ ^ 2 := by
    rw [div_pow, one_add_div (pow_ne_zero 2 hs0), hcos_sq]; ring
  rw [h1]
  field_simp [hp0, hs0]
  ring_nf
  simp only [hcos_sq]
  ring

private lemma convexOn_cotQuadAux : ConvexOn ℝ (Icc (4 / 3) 2) cotQuadAux := by
  refine convexOn_Icc_of_hasDerivAt2_nonneg cotQuadDeriv1
    (fun p ↦ π / (8 * p ^ 3 * sin (π / (2 * p)) ^ 4) * cotQuadSecondDerivNum (1 / p))
    (continuousOn_cotQuadAux (by norm_num))
    (fun p hp ↦ hasDerivAt_cotQuadAux (by linarith [hp.1]))
    (fun p hp ↦ hasDerivAt_cotQuadDeriv1 (by linarith [hp.1])) ?_
  intro p hp
  have hg : 0 < cotQuadSecondDerivNum (1 / p) :=
    cotQuadSecondDerivNum_pos_of_mem_Icc (Ioo_subset_Icc_self hp)
  have hs : 0 < sin (π / (2 * p)) := sin_pi_div_two_mul_pos (by linarith [hp.1])
  have hp0 : 0 < p := by linarith [hp.1]
  positivity

private lemma cotQuadAux_le_on_four_thirds_three_halves {p : ℝ}
    (hp1 : 4 / 3 ≤ p) (hp2 : p ≤ 3 / 2) :
    cotQuadAux p ≤ (2 : ℝ) ^ (p - 1) - 1 := by
  have hconv : ConvexOn ℝ (Icc (4 / 3) (3 / 2)) cotQuadAux :=
    convexOn_cotQuadAux.subset (Icc_subset_Icc_right (by norm_num)) (convex_Icc _ _)
  have hsec := convexOn_le_secant_Icc hconv (by norm_num) ⟨hp1, hp2⟩
  rw [cotQuadAux_four_thirds, cotQuadAux_three_halves,
    show (3 / 2 - p) / (3 / 2 - 4 / 3) * (5 / 3 - √2) +
      (p - 4 / 3) / (3 / 2 - 4 / 3) * ((1 + 1 / √3) / 4) =
      (9 - 6 * p) * (5 / 3 - √2) + (3 * p - 4) / 2 * (1 + 1 / √3) by ring] at hsec
  let G1 : ℝ → ℝ := fun q ↦
    (2 : ℝ) ^ (q - 1) - 1 - (9 - 6 * q) * (5 / 3 - √2) - (3 * q - 4) / 2 * (1 + 1 / √3)
  have hmono : MonotoneOn G1 (Icc (4 / 3) (3 / 2)) := by
    refine monotoneOn_Icc_of_hasDerivAt
      (fun q ↦ log 2 * 1 * (2 : ℝ) ^ (q - 1) - (-6) * (5 / 3 - √2) - 3 / 2 * (1 + 1 / √3))
      ?_ ?_ ?_
    · unfold G1; fun_prop
    · intro q _
      unfold G1
      have hrp := ((hasDerivAt_id' q).sub_const 1).const_rpow zero_lt_two
      have hl1 : HasDerivAt (fun t : ℝ ↦ (9 - 6 * t) * (5 / 3 - √2))
          ((-6) * (5 / 3 - √2)) q := by
        convert (((hasDerivAt_id' q).const_mul (6 : ℝ)).const_sub 9).mul_const (5 / 3 - √2)
          using 1
        ring
      have hl2 : HasDerivAt (fun t : ℝ ↦ (3 * t - 4) / 2 * (1 + 1 / √3))
          (3 / 2 * (1 + 1 / √3)) q := by
        convert ((((hasDerivAt_id' q).const_mul (3 : ℝ)).sub_const 4).div_const 2).mul_const
          (1 + 1 / √3) using 1
        ring
      exact ((hrp.sub_const 1).fun_sub hl1).fun_sub hl2
    · intro q hq
      have hpow : (2 : ℝ) ^ (1 / 3 : ℝ) ≤ (2 : ℝ) ^ (q - 1) :=
        rpow_le_rpow_of_exponent_le one_le_two (by linarith [hq.1])
      have h243 : (2 : ℝ) ^ (4 / 3 : ℝ) = 2 * (2 : ℝ) ^ (1 / 3 : ℝ) := by
        rw [show (4 / 3 : ℝ) = 1 + 1 / 3 by ring, rpow_add zero_lt_two, rpow_one]
      have hgt : (251 / 200 : ℝ) < (2 : ℝ) ^ (q - 1) := by linarith [two_rpow_four_thirds_gt]
      nlinarith [log_two_gt_d9, sqrt_two_lt_14143, inv_sqrt_three_lt]
  have hG1_lo : 0 < G1 (4 / 3) := by
    simp only [G1, show (4 / 3 : ℝ) - 1 = 1 / 3 by ring]
    linarith [two_rpow_one_third_gt, sqrt_two_gt_1414]
  have hG1_p : 0 < G1 p :=
    lt_of_lt_of_le hG1_lo (hmono ⟨le_rfl, by norm_num⟩ ⟨hp1, hp2⟩ hp1)
  simp only [G1] at hG1_p
  linarith

private lemma cotQuadAux_secant_three_halves_two {p : ℝ}
    (hp1 : 3 / 2 ≤ p) (hp2 : p ≤ 2) :
    cotQuadAux p ≤ (4 - 2 * p) * ((1 + 1 / √3) / 4) + 2 * p - 3 := by
  have hconv : ConvexOn ℝ (Icc (3 / 2) 2) cotQuadAux :=
    convexOn_cotQuadAux.subset (Icc_subset_Icc_left (by norm_num)) (convex_Icc _ _)
  have hsec := convexOn_le_secant_Icc hconv (by norm_num) ⟨hp1, hp2⟩
  rw [cotQuadAux_three_halves, cotQuadAux_two] at hsec
  have hlin : (2 - p) / (2 - 3 / 2) * ((1 + 1 / √3) / 4) + (p - 3 / 2) / (2 - 3 / 2) * 1 =
      (4 - 2 * p) * ((1 + 1 / √3) / 4) + 2 * p - 3 := by ring
  linarith

private lemma cotQuadAux_eight_fifths_lt :
    cotQuadAux (8 / 5) < (2 : ℝ) ^ (3 / 5 : ℝ) - 1 := by
  linarith [cotQuadAux_secant_three_halves_two (p := 8 / 5) (by norm_num) (by norm_num),
    seven_add_inv_sqrt_three_div_five_lt]

private lemma cotQuadAux_le_on_three_halves_eight_fifths {p : ℝ}
    (hp1 : 3 / 2 ≤ p) (hp2 : p ≤ 8 / 5) :
    cotQuadAux p ≤ (2 : ℝ) ^ (p - 1) - 1 := by
  have hsec := cotQuadAux_secant_three_halves_two hp1 (by linarith)
  let G2 : ℝ → ℝ := fun q ↦
    (2 : ℝ) ^ (q - 1) - 1 - ((4 - 2 * q) * ((1 + 1 / √3) / 4) + 2 * q - 3)
  have hanti : AntitoneOn G2 (Icc (3 / 2) (8 / 5)) := by
    refine antitoneOn_Icc_of_hasDerivAt
      (fun q ↦ log 2 * 1 * (2 : ℝ) ^ (q - 1) - ((-2) * ((1 + 1 / √3) / 4) + 2)) ?_ ?_ ?_
    · unfold G2; fun_prop
    · intro q _
      unfold G2
      have hrp := ((hasDerivAt_id' q).sub_const 1).const_rpow zero_lt_two
      have hlin : HasDerivAt (fun t : ℝ ↦ (4 - 2 * t) * ((1 + 1 / √3) / 4) + 2 * t - 3)
          ((-2) * ((1 + 1 / √3) / 4) + 2) q := by
        convert (((((hasDerivAt_id' q).const_mul (2 : ℝ)).const_sub 4).mul_const
          ((1 + 1 / √3) / 4)).fun_add ((hasDerivAt_id' q).const_mul 2)).sub_const 3 using 1
        ring
      exact (hrp.sub_const 1).fun_sub hlin
    · intro q hq
      have hpow : (2 : ℝ) ^ (q - 1) ≤ (2 : ℝ) ^ (3 / 5 : ℝ) :=
        rpow_le_rpow_of_exponent_le one_le_two (by linarith [hq.2])
      have hpos_pow : 0 ≤ (2 : ℝ) ^ (q - 1) := by positivity
      have hlog_pos : 0 < log 2 := log_pos one_lt_two
      nlinarith [two_rpow_three_fifths_lt, log_two_lt_d9, inv_sqrt_three_lt]
  have hG2_hi : 0 < G2 (8 / 5) := by
    simp only [G2, show (8 / 5 : ℝ) - 1 = 3 / 5 by ring]
    linarith [seven_add_inv_sqrt_three_div_five_lt]
  have hG2_p : 0 < G2 p :=
    lt_of_lt_of_le hG2_hi (hanti ⟨hp1, hp2⟩ ⟨by norm_num, le_rfl⟩ hp2)
  simp only [G2] at hG2_p
  linarith

private lemma eight_mul_pow_four_sin_le_32 {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) :
    8 * p ^ 4 * sin (π / (2 * p)) ^ 4 ≤ 32 := by
  have hp0 : 0 < p := by linarith
  have hθ_mem : π / (2 * p) ∈ Icc 0 π :=
    ⟨by positivity, by calc π / (2 * p) ≤ π / (2 * 1) := by gcongr
      _ ≤ π := by linarith [pi_pos]⟩
  have hconc := strictConcaveOn_sin_Icc.concaveOn.2
    (left_mem_Icc.mpr pi_pos.le) hθ_mem (show 0 ≤ 1 - p / 2 by linarith)
    (by positivity : 0 ≤ p / 2) (by ring)
  have hpt : (1 - p / 2) • (0 : ℝ) + (p / 2) • (π / (2 * p)) = π / 4 := by
    simp only [smul_eq_mul, mul_zero, zero_add]; field_simp [hp0.ne']; ring
  rw [hpt, sin_pi_div_four] at hconc
  simp only [smul_eq_mul, sin_zero, mul_zero, zero_add] at hconc
  have hpsin : p * sin (π / (2 * p)) ≤ √2 := by linarith
  have hnn : 0 ≤ p * sin (π / (2 * p)) :=
    mul_nonneg hp0.le (sin_pi_div_two_mul_pos hp1).le
  have hpow4 : (p * sin (π / (2 * p))) ^ 4 ≤ (√2) ^ 4 := pow_le_pow_left₀ hnn hpsin 4
  have hs4 : (√2) ^ 4 = (4 : ℝ) := by
    calc (√2) ^ 4 = ((√2) ^ 2) ^ 2 := by ring
      _ = 4 := by rw [sq_sqrt zero_le_two]; norm_num
  rw [mul_pow, hs4] at hpow4
  linarith

private lemma cotQuadAux_le_on_eight_fifths_two {p : ℝ}
    (hp1 : 8 / 5 ≤ p) (hp2 : p ≤ 2) :
    cotQuadAux p ≤ (2 : ℝ) ^ (p - 1) - 1 := by
  let H : ℝ → ℝ := fun q ↦ cotQuadAux q - (2 : ℝ) ^ (q - 1) + 1
  let H' : ℝ → ℝ := fun q ↦ cotQuadDeriv1 q - log 2 * (2 : ℝ) ^ (q - 1)
  let H'' : ℝ → ℝ := fun q ↦
    π / (8 * q ^ 3 * sin (π / (2 * q)) ^ 4) * cotQuadSecondDerivNum (1 / q) -
      log 2 ^ 2 * (2 : ℝ) ^ (q - 1)
  have hH_conv : ConvexOn ℝ (Icc (8 / 5) 2) H := by
    refine convexOn_Icc_of_hasDerivAt2_nonneg H' H'' ?_ ?_ ?_ ?_
    · exact ((continuousOn_cotQuadAux (by norm_num)).sub (by fun_prop)).add continuousOn_const
    · intro q hq
      have h1 := hasDerivAt_cotQuadAux (p := q) (by linarith [hq.1])
      have h2 : HasDerivAt (fun t : ℝ ↦ (2 : ℝ) ^ (t - 1))
          (log 2 * (2 : ℝ) ^ (q - 1)) q := by
        simpa using ((hasDerivAt_id' q).sub_const 1).const_rpow zero_lt_two
      exact (h1.fun_sub h2).add_const 1
    · intro q hq
      have h1 := hasDerivAt_cotQuadDeriv1 (p := q) (by linarith [hq.1])
      have h2 : HasDerivAt (fun t : ℝ ↦ log 2 * (2 : ℝ) ^ (t - 1))
          (log 2 ^ 2 * (2 : ℝ) ^ (q - 1)) q := by
        convert (((hasDerivAt_id' q).sub_const 1).const_rpow zero_lt_two).const_mul (log 2)
          using 1
        ring
      exact h1.fun_sub h2
    · intro q hq
      have hq0 : 0 < q := by linarith [hq.1]
      have hs0 : 0 < sin (π / (2 * q)) := sin_pi_div_two_mul_pos (by linarith [hq.1])
      have h1q : 1 / q ∈ Icc (1 / 2 : ℝ) (5 / 8) :=
        ⟨by rw [div_le_div_iff₀ two_pos hq0]; linarith [hq.2],
          by rw [div_le_div_iff₀ hq0 (by positivity)]; linarith [hq.1]⟩
      have hg_gt : (515 / 100 : ℝ) < cotQuadSecondDerivNum (1 / q) :=
        lt_of_lt_of_le cotQuadSecondDerivNum_five_eighths_gt
          (antitoneOn_cotQuadSecondDerivNum
            ⟨h1q.1, by linarith [h1q.2]⟩ ⟨by norm_num, by norm_num⟩ h1q.2)
      have hden_pos : 0 < 8 * q ^ 4 * sin (π / (2 * q)) ^ 4 := by positivity
      have hden_le : 8 * q ^ 4 * sin (π / (2 * q)) ^ 4 ≤ 32 :=
        eight_mul_pow_four_sin_le_32 (by linarith [hq.1]) hq.2.le
      have hterm1 : π * q * (515 / 100) / 32 ≤
          π / (8 * q ^ 3 * sin (π / (2 * q)) ^ 4) * cotQuadSecondDerivNum (1 / q) := by
        have heq : π / (8 * q ^ 3 * sin (π / (2 * q)) ^ 4) * cotQuadSecondDerivNum (1 / q) =
            π * q * cotQuadSecondDerivNum (1 / q) / (8 * q ^ 4 * sin (π / (2 * q)) ^ 4) := by
          field_simp [hq0.ne', hs0.ne']
        rw [heq]
        exact div_le_div₀ (by positivity)
          (mul_le_mul_of_nonneg_left hg_gt.le (by positivity)) hden_pos hden_le
      have h2conv : ConvexOn ℝ (Icc (8 / 5) 2) (fun t : ℝ ↦ (2 : ℝ) ^ (t - 1)) := by
        have hc := convexOn_rpow_left (b := (2 : ℝ)) zero_lt_two
        refine ⟨convex_Icc _ _, fun x _ y _ a b ha hb hab ↦ ?_⟩
        have hxy : a • x + b • y - 1 = a • (x - 1) + b • (y - 1) := by
          simp only [smul_eq_mul]; nlinarith
        dsimp only
        rw [hxy]
        exact hc.2 trivial trivial ha hb hab
      have h2sec := convexOn_le_secant_Icc h2conv (by norm_num) ⟨hq.1.le, hq.2.le⟩
      rw [show (8 / 5 : ℝ) - 1 = 3 / 5 by ring, show (2 : ℝ) - 1 = 1 by ring,
        show (2 : ℝ) - 8 / 5 = 2 / 5 by norm_num, rpow_one] at h2sec
      have hlog_pos : 0 < log 2 := log_pos one_lt_two
      have hlog2_lt : log 2 ^ 2 < (6932 / 10000 : ℝ) ^ 2 :=
        pow_lt_pow_left₀ (by linarith [log_two_lt_d9]) hlog_pos.le two_ne_zero
      have h2sec_lin : (2 : ℝ) ^ (q - 1) ≤
          (2 - q) / (2 / 5) * (38 / 25) + (q - 8 / 5) / (2 / 5) * 2 := by
        have hw : 0 ≤ (2 - q) / (2 / 5) := by linarith [hq.2]
        nlinarith [two_rpow_three_fifths_lt]
      dsimp only [H'']
      nlinarith [pi_gt_d4, hq.1, hq.2]
  have hmax := convexOn_le_max_Icc hH_conv (by norm_num) ⟨hp1, hp2⟩
  have hH85 : H (8 / 5) ≤ 0 := by
    simp only [H, show (8 / 5 : ℝ) - 1 = 3 / 5 by ring]
    linarith [cotQuadAux_eight_fifths_lt]
  have hH2 : H 2 ≤ 0 := by simp only [H, cotQuadAux_two]; norm_num
  have hHp : H p ≤ 0 := hmax.trans (max_le hH85 hH2)
  simp only [H] at hHp
  linarith

/-- **Cotangent-sine power inequality for `4 / 3 ≤ p ≤ 2`**:
`(1 + cot (π / (2 * p))) ^ (1 - p / 2) ≤ 2 ^ (p - 1) * sin (π / (2 * p)) ^ p`. -/
theorem one_add_cot_rpow_le_two_rpow_mul_sin_rpow {p : ℝ}
    (hp_lo : 4 / 3 ≤ p) (hp_hi : p ≤ 2) :
    (1 + Real.cot (Real.pi / (2 * p))) ^ (1 - p / 2) ≤
      (2 : ℝ) ^ (p - 1) * Real.sin (Real.pi / (2 * p)) ^ p := by
  have hp1 : 1 < p := by linarith
  have hs_pos : 0 < sin (π / (2 * p)) := sin_pi_div_two_mul_pos hp1.le
  have hc_pos : 0 < cot (π / (2 * p)) := cot_pi_div_two_mul_pos hp1
  have hF_le : cotQuadAux p ≤ (2 : ℝ) ^ (p - 1) - 1 := by
    rcases le_total p (3 / 2) with h1 | h1
    · exact cotQuadAux_le_on_four_thirds_three_halves hp_lo h1
    · rcases le_total p (8 / 5) with h2 | h2
      · exact cotQuadAux_le_on_three_halves_eight_fifths h1 h2
      · exact cotQuadAux_le_on_eight_fifths_two h2 hp_hi
  have hamgm := geom_mean_le_arith_mean2_weighted
    (w₁ := 1 - p / 2) (w₂ := p / 2)
    (p₁ := 1 + cot (π / (2 * p))) (p₂ := 1 / sin (π / (2 * p)) ^ 2)
    (by linarith) (by positivity) (by positivity) (by positivity) (by ring)
  have hrpow_inv : (1 / sin (π / (2 * p)) ^ 2) ^ (p / 2) = 1 / sin (π / (2 * p)) ^ p := by
    rw [one_div, inv_rpow (sq_nonneg _), ← rpow_natCast, ← rpow_mul hs_pos.le,
      show ((2 : ℕ) : ℝ) * (p / 2) = p by push_cast; ring, one_div]
  have hrhs_eq : (1 - p / 2) * (1 + cot (π / (2 * p))) +
      p / 2 * (1 / sin (π / (2 * p)) ^ 2) = 1 + cotQuadAux p := by
    rw [← one_add_cot_sq hs_pos.ne']; unfold cotQuadAux; ring
  rw [hrpow_inv, hrhs_eq] at hamgm
  have hprod : (1 + cot (π / (2 * p))) ^ (1 - p / 2) * (1 / sin (π / (2 * p)) ^ p) ≤
      (2 : ℝ) ^ (p - 1) := by linarith
  have hsinp_pos : 0 < sin (π / (2 * p)) ^ p := rpow_pos_of_pos hs_pos p
  have hmul := mul_le_mul_of_nonneg_right hprod hsinp_pos.le
  rwa [mul_assoc, one_div_mul_cancel hsinp_pos.ne', mul_one] at hmul

/-! ### 3. Cotangent-Sine Quadratic Inequality on `(1, 4 / 3]` -/

private noncomputable def arccotRatio (x : ℝ) : ℝ :=
  π / (2 * (π / 2 - arctan x))

private noncomputable def arccotRatioDeriv (x : ℝ) : ℝ :=
  (π / 2) / ((1 + x ^ 2) * (π / 2 - arctan x) ^ 2)

private lemma sub_arctan_pos (x : ℝ) : 0 < π / 2 - arctan x :=
  sub_pos.mpr (arctan_lt_pi_div_two x)

private lemma mul_sub_arctan_le_one {x : ℝ} (hx : 0 ≤ x) :
    x * (π / 2 - arctan x) ≤ 1 := by
  rcases hx.eq_or_lt with rfl | hpos
  · simp
  · rw [← arctan_inv_of_pos hpos]
    calc x * arctan x⁻¹ ≤ x * x⁻¹ :=
          mul_le_mul_of_nonneg_left (arctan_lt_self (inv_pos.mpr hpos)).le hx
      _ = 1 := mul_inv_cancel₀ hpos.ne'

private lemma hasDerivAt_arccotRatio (x : ℝ) :
    HasDerivAt arccotRatio (arccotRatioDeriv x) x := by
  have hψ_pos : 0 < π / 2 - arctan x := sub_arctan_pos x
  have hψ := (hasDerivAt_arctan x).const_sub (π / 2)
  have hinv := (hψ.fun_inv hψ_pos.ne').const_mul (π / 2)
  have hfn : arccotRatio = fun t ↦ (π / 2) * (π / 2 - arctan t)⁻¹ := by
    ext t; unfold arccotRatio; field_simp [(sub_arctan_pos t).ne']
  rw [hfn]
  convert hinv using 1
  unfold arccotRatioDeriv
  have h1x : 1 + x ^ 2 ≠ 0 := by positivity
  field_simp [hψ_pos.ne', h1x]

private lemma monotoneOn_arccotRatioDeriv : MonotoneOn arccotRatioDeriv (Ici 0) := by
  intro x hx y hy hxy
  rcases hxy.eq_or_lt with rfl | hlt
  · exact le_rfl
  · let D : ℝ → ℝ := fun t ↦ (1 + t ^ 2) * (π / 2 - arctan t) ^ 2
    have hD_anti : AntitoneOn D (Icc x y) := by
      refine antitoneOn_Icc_of_hasDerivAt
        (fun t ↦ 2 * t * (π / 2 - arctan t) ^ 2 +
          (1 + t ^ 2) * (2 * (π / 2 - arctan t) * -(1 / (1 + t ^ 2)))) ?_ ?_ ?_
      · unfold D; fun_prop
      · intro t _
        unfold D
        have h1 : HasDerivAt (fun u : ℝ ↦ 1 + u ^ 2) (2 * t) t := by
          convert (((hasDerivAt_id' t).fun_pow 2).const_add 1) using 1; push_cast; ring
        have h2 : HasDerivAt (fun u ↦ (π / 2 - arctan u) ^ 2)
            (2 * (π / 2 - arctan t) * -(1 / (1 + t ^ 2))) t := by
          convert (((hasDerivAt_arctan t).const_sub (π / 2)).fun_pow 2) using 1; push_cast; ring
        exact h1.fun_mul h2
      · intro t ht
        have ht0 : 0 ≤ t := le_trans hx ht.1.le
        have hψ : 0 < π / 2 - arctan t := sub_arctan_pos t
        have h1t : 1 + t ^ 2 ≠ 0 := by positivity
        have hsimp : 2 * t * (π / 2 - arctan t) ^ 2 +
            (1 + t ^ 2) * (2 * (π / 2 - arctan t) * -(1 / (1 + t ^ 2))) =
            2 * (π / 2 - arctan t) * (t * (π / 2 - arctan t) - 1) := by
          field_simp [h1t]; ring
        rw [hsimp]
        exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
          (sub_nonpos.mpr (mul_sub_arctan_le_one ht0))
    have hD_le : D y ≤ D x :=
      hD_anti (left_mem_Icc.mpr hlt.le) (right_mem_Icc.mpr hlt.le) hlt.le
    have hψy : 0 < π / 2 - arctan y := sub_arctan_pos y
    have hDy_pos : 0 < D y := by unfold D; positivity
    exact div_le_div_of_nonneg_left (by positivity) hDy_pos hD_le

private lemma arccotRatio_tangent_le {a x : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) :
    arccotRatio a + arccotRatioDeriv a * (x - a) ≤ arccotRatio x := by
  have hcont : ∀ u v : ℝ, ContinuousOn arccotRatio (Icc u v) := fun _ _ z _ ↦
    (hasDerivAt_arccotRatio z).continuousAt.continuousWithinAt
  rcases lt_trichotomy a x with hlt | rfl | hgt
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope arccotRatio arccotRatioDeriv hlt
      (hcont a x) (fun z _ ↦ hasDerivAt_arccotRatio z)
    have hmul := mul_le_mul_of_nonneg_right
      (monotoneOn_arccotRatioDeriv ha (le_trans ha hc.1.le) hc.1.le) (sub_pos.mpr hlt).le
    rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')] at hmul
    linarith
  · simp
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope arccotRatio arccotRatioDeriv hgt
      (hcont x a) (fun z _ ↦ hasDerivAt_arccotRatio z)
    have hmul := mul_le_mul_of_nonneg_right
      (monotoneOn_arccotRatioDeriv (le_trans hx hc.1.le) ha hc.2.le) (sub_pos.mpr hgt).le
    rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr hgt.ne')] at hmul
    linarith

private lemma arccotRatio_ge_at_zero {x : ℝ} (hx : 0 ≤ x) :
    1 + 2 / π * x ≤ arccotRatio x := by
  have h := arccotRatio_tangent_le le_rfl hx
  have h0 : arccotRatio 0 = 1 := by
    unfold arccotRatio; rw [arctan_zero, sub_zero]; field_simp [pi_ne_zero]
  have hd0 : arccotRatioDeriv 0 = 2 / π := by
    unfold arccotRatioDeriv; rw [arctan_zero, sub_zero]; field_simp [pi_ne_zero]; ring
  rwa [h0, hd0, sub_zero] at h

private lemma arctan_one_third_gt : π / 10 < arctan (1 / 3) := by
  let h : ℝ → ℝ := fun t ↦ arctan t - (t - t ^ 3 / 3)
  have hmono : MonotoneOn h (Icc 0 (1 / 3)) := by
    refine monotoneOn_Icc_of_hasDerivAt (fun t ↦ 1 / (1 + t ^ 2) - (1 - t ^ 2)) ?_ ?_ ?_
    · unfold h; fun_prop
    · intro t _
      unfold h
      have hp : HasDerivAt (fun u : ℝ ↦ u - u ^ 3 / 3) (1 - t ^ 2) t := by
        convert (hasDerivAt_id' t).fun_sub (((hasDerivAt_id' t).fun_pow 3).div_const 3) using 1
        push_cast; ring
      exact (hasDerivAt_arctan t).fun_sub hp
    · intro t _
      have h1t : 0 < 1 + t ^ 2 := by positivity
      have heq : 1 / (1 + t ^ 2) - (1 - t ^ 2) = t ^ 4 / (1 + t ^ 2) := by
        field_simp [h1t.ne']; ring
      rw [heq]; positivity
  have h0 : h 0 ≤ h (1 / 3) := hmono ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num)
  have hh13 : (26 / 81 : ℝ) ≤ arctan (1 / 3) := by
    have hh0 : h 0 = 0 := by simp [h]
    simp only [h] at h0 hh0; linarith
  linarith [pi_lt_d2]

private lemma arccotRatio_ge_at_one_third {x : ℝ} (hx : 1 / 3 ≤ x) :
    (45 * x + 55) / 56 ≤ arccotRatio x := by
  have h := arccotRatio_tangent_le (a := 1 / 3) (by norm_num) (by linarith)
  have hψ_pos : 0 < π / 2 - arctan (1 / 3) := sub_arctan_pos (1 / 3)
  have hψ_lt : π / 2 - arctan (1 / 3) < 2 * π / 5 := by linarith [arctan_one_third_gt]
  have hval : 5 / 4 ≤ arccotRatio (1 / 3) := by
    unfold arccotRatio; rw [le_div_iff₀ (by positivity)]; linarith
  have hder : 45 / 56 ≤ arccotRatioDeriv (1 / 3) := by
    unfold arccotRatioDeriv
    have hden_pos : 0 < (1 + (1 / 3 : ℝ) ^ 2) * (π / 2 - arctan (1 / 3)) ^ 2 := by positivity
    have hden_le : (1 + (1 / 3 : ℝ) ^ 2) * (π / 2 - arctan (1 / 3)) ^ 2 ≤
        (10 / 9) * (2 * π / 5) ^ 2 := by
      have hsq := pow_le_pow_left₀ hψ_pos.le hψ_lt.le 2; nlinarith
    calc (45 / 56 : ℝ) ≤ (π / 2) / ((10 / 9) * (2 * π / 5) ^ 2) := by
          rw [show (π / 2) / ((10 / 9) * (2 * π / 5) ^ 2) = 45 / (16 * π) by
            field_simp [pi_ne_zero]; ring, div_le_div_iff₀ (by positivity) (by positivity)]
          linarith [pi_lt_d2]
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
  have hx13 : 0 ≤ x - 1 / 3 := sub_nonneg.mpr hx
  calc (45 * x + 55) / 56 = 5 / 4 + 45 / 56 * (x - 1 / 3) := by ring
    _ ≤ arccotRatio (1 / 3) + arccotRatioDeriv (1 / 3) * (x - 1 / 3) := by gcongr
    _ ≤ arccotRatio x := h

private noncomputable def logDiffLinear (a b x : ℝ) : ℝ :=
  log ((1 - x ^ 2) / 4) - (a * x + b) * log ((1 + x ^ 2) / 4)

private lemma concaveOn_logDiffLinear {a b d : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hd1 : d < 1) :
    ConcaveOn ℝ (Icc 0 d) (logDiffLinear a b) := by
  let f' : ℝ → ℝ := fun x ↦
    -2 * x / (1 - x ^ 2) - a * log ((1 + x ^ 2) / 4) - (a * x + b) * (2 * x / (1 + x ^ 2))
  let f'' : ℝ → ℝ := fun x ↦
    -2 * (1 + x ^ 2) / (1 - x ^ 2) ^ 2 - 4 * a * x / (1 + x ^ 2) -
      (a * x + b) * (2 * (1 - x ^ 2) / (1 + x ^ 2) ^ 2)
  have hsq_lt : ∀ x ∈ Icc (0 : ℝ) d, x ^ 2 < 1 := fun x hx ↦ by
    nlinarith [hx.1, lt_of_le_of_lt hx.2 hd1]
  refine concaveOn_Icc_of_hasDerivAt2_nonpos f' f'' ?_ ?_ ?_ ?_
  · intro x hx
    have hx2 := hsq_lt x hx
    have h1m : (1 - x ^ 2) / 4 ≠ 0 := by linarith
    have h1p : (1 + x ^ 2) / 4 ≠ 0 := by positivity
    have hc1 : ContinuousAt (fun t : ℝ ↦ (1 - t ^ 2) / 4) x := by fun_prop
    have hc2 : ContinuousAt (fun t : ℝ ↦ (1 + t ^ 2) / 4) x := by fun_prop
    have hclin : ContinuousAt (fun t : ℝ ↦ a * t + b) x := by fun_prop
    unfold logDiffLinear
    exact ((hc1.log h1m).sub (hclin.mul (hc2.log h1p))).continuousWithinAt
  · intro x hx
    have hx2 := hsq_lt x (Ioo_subset_Icc_self hx)
    have h1m : 0 < 1 - x ^ 2 := by linarith
    have h1p : 0 < 1 + x ^ 2 := by positivity
    have hl1 : HasDerivAt (fun t ↦ log ((1 - t ^ 2) / 4)) (-2 * x / (1 - x ^ 2)) x := by
      have hq : HasDerivAt (fun t : ℝ ↦ (1 - t ^ 2) / 4) (-(2 * x) / 4) x := by
        convert ((((hasDerivAt_id' x).fun_pow 2).const_sub 1).div_const 4) using 1
        push_cast; ring
      convert hq.log (by positivity) using 1; field_simp [h1m.ne']
    have hl2 : HasDerivAt (fun t ↦ log ((1 + t ^ 2) / 4)) (2 * x / (1 + x ^ 2)) x := by
      have hq : HasDerivAt (fun t : ℝ ↦ (1 + t ^ 2) / 4) (2 * x / 4) x := by
        convert ((((hasDerivAt_id' x).fun_pow 2).const_add 1).div_const 4) using 1
        push_cast; ring
      convert hq.log (by positivity) using 1; field_simp [h1p.ne']
    have hlin : HasDerivAt (fun t : ℝ ↦ a * t + b) a x := by
      simpa using ((hasDerivAt_id' x).const_mul a).add_const b
    unfold logDiffLinear
    convert hl1.fun_sub (hlin.fun_mul hl2) using 1
    dsimp only [f']; ring
  · intro x hx
    have hx2 := hsq_lt x (Ioo_subset_Icc_self hx)
    have h1m : 0 < 1 - x ^ 2 := by linarith
    have h1p : 0 < 1 + x ^ 2 := by positivity
    have hd_q1 : HasDerivAt (fun t : ℝ ↦ -2 * t / (1 - t ^ 2))
        (-2 * (1 + x ^ 2) / (1 - x ^ 2) ^ 2) x := by
      have hn : HasDerivAt (fun t : ℝ ↦ -2 * t) (-2) x := by
        simpa using (hasDerivAt_id' x).const_mul (-2 : ℝ)
      have hd : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-(2 * x)) x := by
        convert (((hasDerivAt_id' x).fun_pow 2).const_sub 1) using 1; push_cast; ring
      convert hn.fun_div hd h1m.ne' using 1; field_simp [h1m.ne']; ring
    have hd_l2 : HasDerivAt (fun t ↦ a * log ((1 + t ^ 2) / 4))
        (a * (2 * x / (1 + x ^ 2))) x := by
      have hq : HasDerivAt (fun t : ℝ ↦ (1 + t ^ 2) / 4) (2 * x / 4) x := by
        convert ((((hasDerivAt_id' x).fun_pow 2).const_add 1).div_const 4) using 1
        push_cast; ring
      convert (hq.log (by positivity)).const_mul a using 1; field_simp [h1p.ne']
    have hd_q2 : HasDerivAt (fun t : ℝ ↦ 2 * t / (1 + t ^ 2))
        (2 * (1 - x ^ 2) / (1 + x ^ 2) ^ 2) x := by
      have hn : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 x := by
        simpa using (hasDerivAt_id' x).const_mul (2 : ℝ)
      have hd : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * x) x := by
        convert (((hasDerivAt_id' x).fun_pow 2).const_add 1) using 1; push_cast; ring
      convert hn.fun_div hd h1p.ne' using 1; field_simp [h1p.ne']; ring
    have hlin : HasDerivAt (fun t : ℝ ↦ a * t + b) a x := by
      simpa using ((hasDerivAt_id' x).const_mul a).add_const b
    convert (hd_q1.fun_sub hd_l2).fun_sub (hlin.fun_mul hd_q2) using 1
    dsimp only [f'']; field_simp [h1m.ne', h1p.ne']; ring
  · intro x hx
    have hx0 : 0 ≤ x := hx.1.le
    have hx2 := hsq_lt x (Ioo_subset_Icc_self hx)
    have h1m : 0 < 1 - x ^ 2 := by linarith
    dsimp only [f'']
    have ht1 : -2 * (1 + x ^ 2) / (1 - x ^ 2) ^ 2 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity)
    have ht2 : 0 ≤ 4 * a * x / (1 + x ^ 2) := by positivity
    have ht3 : 0 ≤ (a * x + b) * (2 * (1 - x ^ 2) / (1 + x ^ 2) ^ 2) := by positivity
    linarith

private lemma six_fifths_log_eighteen_fifths_gt :
    0 < (6 / 5 : ℝ) * log (18 / 5) - log (9 / 2) := by
  have hlog := log_lt_log (by positivity) (by norm_num : (9 / 2 : ℝ) ^ (5 : ℕ) < (18 / 5) ^ (6 : ℕ))
  rw [log_pow, log_pow] at hlog; push_cast at hlog; linarith

private lemma logDiffLinear_first_one_third_pos :
    0 < logDiffLinear (2 / π) 1 (1 / 3) := by
  unfold logDiffLinear
  rw [show (1 - (1 / 3 : ℝ) ^ 2) / 4 = (9 / 2 : ℝ)⁻¹ by norm_num,
    show (1 + (1 / 3 : ℝ) ^ 2) / 4 = (18 / 5 : ℝ)⁻¹ by norm_num, log_inv, log_inv]
  have hlog_pos : 0 < log (18 / 5) := log_pos (by norm_num)
  have h2p : (1 / 5 : ℝ) < 2 / (3 * π) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith [pi_lt_d2]
  have hcoef : (6 / 5 : ℝ) < 2 / π * (1 / 3) + 1 := by
    linarith [show 2 / π * (1 / 3 : ℝ) = 2 / (3 * π) by ring]
  nlinarith [six_fifths_log_eighteen_fifths_gt]

private lemma logDiffLinear_second_one_third_pos :
    0 < logDiffLinear (45 / 56) (55 / 56) (1 / 3) := by
  unfold logDiffLinear
  rw [show (1 - (1 / 3 : ℝ) ^ 2) / 4 = (9 / 2 : ℝ)⁻¹ by norm_num,
    show (1 + (1 / 3 : ℝ) ^ 2) / 4 = (18 / 5 : ℝ)⁻¹ by norm_num,
    show (45 / 56 : ℝ) * (1 / 3) + 55 / 56 = 5 / 4 by norm_num, log_inv, log_inv]
  linarith [six_fifths_log_eighteen_fifths_gt, log_pos (by norm_num : (1 : ℝ) < 18 / 5)]

private lemma logDiffLinear_second_sqrt_two_sub_one_pos :
    0 < logDiffLinear (45 / 56) (55 / 56) (√2 - 1) := by
  unfold logDiffLinear
  have hs2 : √2 ^ 2 = (2 : ℝ) := sq_sqrt zero_le_two
  have hs_pos : 0 < √2 := by positivity
  have hs1_pos : 0 < √2 + 1 := by positivity
  have harg1 : (1 - (√2 - 1) ^ 2) / 4 = (2 * (√2 + 1))⁻¹ := by
    field_simp [hs1_pos.ne']; nlinarith [hs2]
  have harg2 : (1 + (√2 - 1) ^ 2) / 4 = (√2 * (√2 + 1))⁻¹ := by
    field_simp [hs_pos.ne', hs1_pos.ne']; nlinarith [hs2]
  rw [harg1, harg2, log_inv, log_mul two_ne_zero hs1_pos.ne',
    log_inv, log_mul hs_pos.ne' hs1_pos.ne', log_sqrt zero_le_two]
  have hpow_gt : (2 : ℝ) ^ (5 : ℕ) < (√2 + 1) ^ (4 : ℕ) := by
    have h12 : (15 : ℝ) < 12 * √2 := by
      have hsq : (15 : ℝ) ^ 2 < (12 * √2) ^ 2 := by nlinarith [hs2]
      nlinarith
    nlinarith [hs2]
  have hlog_gt : 5 * log 2 < 4 * log (√2 + 1) := by
    have hl := log_lt_log (by positivity) hpow_gt
    rw [log_pow, log_pow] at hl; push_cast at hl; exact hl
  have h46 : (46 : ℝ) < 45 * √2 := by
    have hsq : (46 : ℝ) ^ 2 < (45 * √2) ^ 2 := by nlinarith [hs2]
    nlinarith
  have h62 : (62 : ℝ) < 45 * √2 := by
    have hsq : (62 : ℝ) ^ 2 < (45 * √2) ^ 2 := by nlinarith [hs2]
    nlinarith
  nlinarith [log_pos one_lt_two]

/-- **Cotangent-sine quadratic inequality for `1 < p ≤ 4 / 3`**:
`cot (π / (2 * p)) ^ 2 ≤ 1 - 4 / (4 ^ p * sin (π / (2 * p)) ^ (2 * p))`. -/
theorem cot_sq_le_one_sub_four_div_four_rpow_sin_rpow {p : ℝ}
    (hp_lo : 1 < p) (hp_hi : p ≤ 4 / 3) :
    Real.cot (Real.pi / (2 * p)) ^ 2 ≤
      1 - 4 / ((4 : ℝ) ^ p * Real.sin (Real.pi / (2 * p)) ^ (2 * p)) := by
  set θ := π / (2 * p)
  set x := cot θ
  have hp0 : 0 < p := by linarith
  have hθ_lo : 3 * π / 8 ≤ θ := by
    simp only [θ]; rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [pi_pos]
  have hs_pos : 0 < sin θ := sin_pi_div_two_mul_pos hp_lo.le
  have hx_pos : 0 < x := cot_pi_div_two_mul_pos hp_lo
  have htan_eq : tan (π / 2 - θ) = x := by
    rw [tan_eq_sin_div_cos, sin_pi_div_two_sub, cos_pi_div_two_sub, ← cot_eq_cos_div_sin]
  have hθ_hi : θ < π / 2 := by
    simp only [θ]; rw [div_lt_div_iff₀ (by positivity) two_pos]; nlinarith [pi_pos]
  have harctan_x : arctan x = π / 2 - θ := by
    rw [← htan_eq]
    exact arctan_tan (by linarith [pi_pos, show 0 < θ by positivity])
      (by linarith [show 0 < θ by positivity])
  have harctan_bound : arctan (√2 - 1) = π / 8 := by
    have ht : tan (π / 8) = √2 - 1 := by
      rw [show π / 8 = π / 2 - 3 * π / 8 by ring, tan_eq_sin_div_cos, sin_pi_div_two_sub,
        cos_pi_div_two_sub, ← cot_eq_cos_div_sin, cot_three_pi_div_eight]
    rw [← ht]; exact arctan_tan (by linarith [pi_pos]) (by linarith [pi_pos])
  have hx_hi : x ≤ √2 - 1 := by
    rw [← arctan_le_arctan_iff, harctan_x, harctan_bound]; linarith
  have hp_eq : p = arccotRatio x := by
    unfold arccotRatio
    rw [harctan_x, show π / 2 - (π / 2 - θ) = θ by ring]
    simp only [θ]; field_simp [pi_ne_zero, hp0.ne']
  have hx_lt_one : x < 1 := by linarith [sqrt_two_lt_14143]
  have hlog_neg : log ((1 + x ^ 2) / 4) ≤ 0 :=
    log_nonpos (by positivity) (by nlinarith [hx_pos])
  have hf_nonneg : 0 ≤ log ((1 - x ^ 2) / 4) - arccotRatio x * log ((1 + x ^ 2) / 4) := by
    rcases le_total x (1 / 3) with hx13 | hx13
    · have htan := arccotRatio_ge_at_zero hx_pos.le
      have hconc := concaveOn_logDiffLinear (a := 2 / π) (b := 1) (d := 1 / 3)
        (by positivity) zero_le_one (by norm_num)
      have hmin := concaveOn_min_le_Icc hconc (by norm_num) ⟨hx_pos.le, hx13⟩
      have h0 : logDiffLinear (2 / π) 1 0 = 0 := by simp [logDiffLinear]
      have hg1 : 0 ≤ logDiffLinear (2 / π) 1 x :=
        le_trans (le_min (by rw [h0]) logDiffLinear_first_one_third_pos.le) hmin
      unfold logDiffLinear at hg1
      have hmul := mul_le_mul_of_nonpos_right (show 2 / π * x + 1 ≤ arccotRatio x by linarith)
        hlog_neg
      linarith
    · have htan := arccotRatio_ge_at_one_third hx13
      have hconc := concaveOn_logDiffLinear (a := 45 / 56) (b := 55 / 56) (d := √2 - 1)
        (by positivity) (by positivity) (by linarith [sqrt_two_lt_14143])
      have hsub : ConcaveOn ℝ (Icc (1 / 3) (√2 - 1)) (logDiffLinear (45 / 56) (55 / 56)) :=
        neg_convexOn_iff.mp (hconc.neg.subset (Icc_subset_Icc_left (by norm_num)) (convex_Icc _ _))
      have hmin := concaveOn_min_le_Icc hsub (by linarith [sqrt_two_gt_1414]) ⟨hx13, hx_hi⟩
      have hg2 : 0 ≤ logDiffLinear (45 / 56) (55 / 56) x :=
        le_trans (le_min logDiffLinear_second_one_third_pos.le
          logDiffLinear_second_sqrt_two_sub_one_pos.le) hmin
      unfold logDiffLinear at hg2
      have hmul := mul_le_mul_of_nonpos_right
        (show 45 / 56 * x + 55 / 56 ≤ arccotRatio x by linarith) hlog_neg
      linarith
  rw [← hp_eq] at hf_nonneg
  have h1mx_pos : 0 < (1 - x ^ 2) / 4 := by nlinarith [hx_lt_one, hx_pos]
  have hrpow_le : ((1 + x ^ 2) / 4) ^ p ≤ (1 - x ^ 2) / 4 := by
    rw [rpow_def_of_pos (by positivity), ← exp_log h1mx_pos, exp_le_exp]; linarith
  have hrpow_eq : 4 * ((1 + x ^ 2) / 4) ^ p = 4 / ((4 : ℝ) ^ p * sin θ ^ (2 * p)) := by
    have hden : (1 + x ^ 2) / 4 = ((4 : ℝ) * sin θ ^ 2)⁻¹ := by
      rw [one_add_cot_sq hs_pos.ne']; field_simp [hs_pos.ne']
    have hmul_pow : ((4 : ℝ) * sin θ ^ 2) ^ p = (4 : ℝ) ^ p * sin θ ^ (2 * p) := by
      rw [mul_rpow (by positivity) (sq_nonneg _), ← rpow_natCast (sin θ) 2,
        ← rpow_mul hs_pos.le, show ((2 : ℕ) : ℝ) * p = 2 * p by push_cast; ring]
    rw [hden, inv_rpow (by positivity), hmul_pow, div_eq_mul_inv]
  linarith

/-! ### 4. Section 5 Main Boundary Inequality (`s = p`) and Power-Mean Extension (`s ≥ p`) -/

private lemma quad_sin_rpow_le_one_add_rpow {p r : ℝ}
    (hp1 : 1 < p) (hp2 : p ≤ 2) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ((1 - r) ^ 2 + 2 * r * sin (π / p)) ^ (p / 2) ≤ 1 + r ^ p := by
  have hp0 : 0 < p := by linarith
  have hs_pos : 0 < sin (π / p) :=
    sin_pos_of_pos_of_lt_pi (by positivity) (by rw [div_lt_iff₀ hp0]; nlinarith [pi_pos])
  have hs_le : sin (π / p) ≤ 1 := sin_le_one _
  let Q : ℝ → ℝ := fun t ↦ (1 - t) ^ 2 + 2 * t * sin (π / p)
  have hQ_pos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < Q t := by
    intro t ht; unfold Q
    rcases ht.1.eq_or_lt with rfl | ht_pos
    · norm_num
    · linarith [sq_nonneg (1 - t), show 0 < 2 * t * sin (π / p) by positivity]
  let F : ℝ → ℝ := fun t ↦ Q t ^ (p / 2) / (1 + t ^ p)
  let F' : ℝ → ℝ := fun t ↦
    p * Q t ^ (p / 2 - 1) *
      (t - t ^ (p - 1) + (t ^ p - 1) * (1 - sin (π / p))) / (1 + t ^ p) ^ 2
  have hanti : AntitoneOn F (Icc 0 1) := by
    refine antitoneOn_Icc_of_hasDerivAt F' ?_ ?_ ?_
    · intro t ht
      have hQt : Q t ≠ 0 := (hQ_pos t ht).ne'
      have hdt : 1 + t ^ p ≠ 0 := by linarith [rpow_nonneg ht.1 p]
      have hcQ : ContinuousAt Q t := by unfold Q; fun_prop
      exact ((hcQ.rpow_const (.inl hQt)).div
        (continuousAt_const.add (continuous_rpow_const hp0.le).continuousAt)
        hdt).continuousWithinAt
    · intro t ht
      have ht_pos : 0 < t := ht.1
      have hQt_pos : 0 < Q t := hQ_pos t (Ioo_subset_Icc_self ht)
      have hdQ : HasDerivAt Q (2 * (t - 1 + sin (π / p))) t := by
        unfold Q
        have h1 := ((hasDerivAt_id' t).const_sub 1).fun_pow 2
        have h2 : HasDerivAt (fun u : ℝ ↦ 2 * u * sin (π / p)) (2 * sin (π / p)) t := by
          convert ((hasDerivAt_id' t).const_mul (2 : ℝ)).mul_const (sin (π / p)) using 1; ring
        convert h1.fun_add h2 using 1; push_cast; ring
      have hnum := hdQ.rpow_const (p := p / 2) (.inl hQt_pos.ne')
      have hden := ((hasDerivAt_id' t).rpow_const (p := p) (.inl ht_pos.ne')).const_add 1
      have h1tp_pos : 0 < 1 + t ^ p := by positivity
      convert hnum.fun_div hden h1tp_pos.ne' using 1
      dsimp only [F']
      have hQ_split : Q t ^ (p / 2) = Q t ^ (p / 2 - 1) * Q t := by
        rw [← rpow_add_one hQt_pos.ne', sub_add_cancel]
      have ht_split : t * t ^ (p - 1) = t ^ p := by
        rw [mul_comm, ← rpow_add_one ht_pos.ne', sub_add_cancel]
      have h2t : t ^ 2 * t ^ (p - 1) = t * t ^ p := by
        calc t ^ 2 * t ^ (p - 1) = t * (t * t ^ (p - 1)) := by ring
          _ = t * t ^ p := by rw [ht_split]
      rw [hQ_split]; unfold Q; field_simp [h1tp_pos.ne']
      calc t - t ^ (p - 1) + (t ^ p - 1) * (1 - sin (π / p))
          = (t - 1 + sin (π / p)) * (1 + t ^ p) -
              (t ^ (p - 1) - 2 * (t * t ^ (p - 1)) + t ^ 2 * t ^ (p - 1) +
                2 * sin (π / p) * (t * t ^ (p - 1))) := by
            rw [h2t, ht_split]; ring
        _ = _ := by ring
    · intro t ht
      have ht_pos : 0 < t := ht.1
      have ht_lt : t < 1 := ht.2
      have hQt_pos : 0 < Q t := hQ_pos t (Ioo_subset_Icc_self ht)
      have ht1 : t ≤ t ^ (p - 1) := by
        conv_lhs => rw [← rpow_one t]
        exact rpow_le_rpow_of_exponent_ge ht_pos ht_lt.le (by linarith)
      have htp : t ^ p ≤ 1 := rpow_le_one ht_pos.le ht_lt.le hp0.le
      have hbr : t - t ^ (p - 1) + (t ^ p - 1) * (1 - sin (π / p)) ≤ 0 := by
        have hm := mul_nonpos_of_nonpos_of_nonneg (show t ^ p - 1 ≤ 0 by linarith)
          (show 0 ≤ 1 - sin (π / p) by linarith)
        linarith
      simp only [F']
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) hbr) (by positivity)
  have hF_le : F r ≤ F 0 := hanti ⟨le_rfl, zero_le_one⟩ ⟨hr0, hr1⟩ hr0
  have hF0 : F 0 = 1 := by simp only [F, Q, zero_rpow hp0.ne']; norm_num
  rw [hF0] at hF_le
  exact (div_le_one (by linarith [rpow_nonneg hr0 p])).mp hF_le

private lemma rieszBoundarySmall_le_zero_of_four_thirds_le {p r : ℝ}
    (hp_lo : 4 / 3 ≤ p) (hp_hi : p ≤ 2) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (1 - r) ^ p / ((2 : ℝ) ^ p * sin (π / (2 * p)) ^ p) -
      (1 + r ^ p) / 2 + r ^ (p / 2) * cot (π / (2 * p)) ≤ 0 := by
  have hp1 : 1 < p := by linarith
  have hp0 : 0 < p := by linarith
  set θ := π / (2 * p)
  set c := cot θ
  have hs_pos : 0 < sin θ := sin_pi_div_two_mul_pos hp1.le
  have hc_pos : 0 < c := cot_pi_div_two_mul_pos hp1
  have hc1_pos : 0 < 1 + c := by positivity
  set a := (1 - r) ^ 2 / (4 * sin θ ^ 2)
  have ha_nn : 0 ≤ a := by unfold a; positivity
  have hjensen := (concaveOn_rpow (p := p / 2) (by positivity) (by linarith)).2
    ha_nn hr0 (by positivity : 0 ≤ 1 / (1 + c)) (by positivity : 0 ≤ c / (1 + c))
    (by rw [← add_div, div_self hc1_pos.ne'])
  simp only [smul_eq_mul] at hjensen
  have ha_pow : a ^ (p / 2) = (1 - r) ^ p / ((2 : ℝ) ^ p * sin θ ^ p) := by
    have h1mr : 0 ≤ 1 - r := sub_nonneg.mpr hr1
    rw [show a = ((1 - r) / (2 * sin θ)) ^ 2 by unfold a; ring,
      ← rpow_natCast _ 2, ← rpow_mul (by positivity),
      show ((2 : ℕ) : ℝ) * (p / 2) = p by push_cast; ring, div_rpow h1mr (by positivity),
      mul_rpow zero_le_two hs_pos.le]
  have hrhs_pow : (1 + c) * (1 / (1 + c) * a + c / (1 + c) * r) ^ (p / 2) =
      (1 + c) ^ (1 - p / 2) * (a + c * r) ^ (p / 2) := by
    rw [show 1 / (1 + c) * a + c / (1 + c) * r = (a + c * r) / (1 + c) by field_simp [hc1_pos.ne'],
      div_rpow (by positivity) hc1_pos.le, mul_div_assoc',
      div_eq_iff (rpow_pos_of_pos hc1_pos _).ne', mul_right_comm, ← rpow_add hc1_pos,
      sub_add_cancel, rpow_one]
  have hjensen_mul := mul_le_mul_of_nonneg_left hjensen hc1_pos.le
  have hlhs_mul : (1 + c) * (1 / (1 + c) * a ^ (p / 2) + c / (1 + c) * r ^ (p / 2)) =
      a ^ (p / 2) + r ^ (p / 2) * c := by
    field_simp [hc1_pos.ne']
  rw [hlhs_mul, hrhs_pow, ha_pow] at hjensen_mul
  have hacr : a + c * r = ((1 - r) ^ 2 + 2 * r * sin (π / p)) / (4 * sin θ ^ 2) := by
    rw [show π / p = 2 * θ by simp only [θ]; field_simp [hp0.ne'], sin_two_mul]
    simp only [a, c, cot_eq_cos_div_sin]; field_simp [hs_pos.ne']; ring
  have hsp_nn : 0 ≤ sin (π / p) :=
    (sin_pos_of_pos_of_lt_pi (by positivity) (by rw [div_lt_iff₀ hp0]; nlinarith [pi_pos])).le
  have hacr_pow : (a + c * r) ^ (p / 2) =
      ((1 - r) ^ 2 + 2 * r * sin (π / p)) ^ (p / 2) / ((2 : ℝ) ^ p * sin θ ^ p) := by
    have hden_eq : (4 * sin θ ^ 2) ^ (p / 2) = (2 : ℝ) ^ p * sin θ ^ p := by
      rw [show 4 * sin θ ^ 2 = (2 * sin θ) ^ 2 by ring, ← rpow_natCast _ 2,
        ← rpow_mul (by positivity), show ((2 : ℕ) : ℝ) * (p / 2) = p by push_cast; ring,
        mul_rpow zero_le_two hs_pos.le]
    rw [hacr, div_rpow (by positivity) (by positivity), hden_eq]
  rw [hacr_pow] at hjensen_mul
  have hprod := mul_le_mul (one_add_cot_rpow_le_two_rpow_mul_sin_rpow hp_lo hp_hi)
    (quad_sin_rpow_le_one_add_rpow hp1 hp_hi hr0 hr1) (by positivity) (by positivity)
  have h2p : (2 : ℝ) ^ p = 2 * (2 : ℝ) ^ (p - 1) := by
    rw [← rpow_one_add' zero_le_two (by linarith), show 1 + (p - 1) = p by ring]
  have hdiv_le : (1 + c) ^ (1 - p / 2) *
      (((1 - r) ^ 2 + 2 * r * sin (π / p)) ^ (p / 2) / ((2 : ℝ) ^ p * sin θ ^ p)) ≤
      (1 + r ^ p) / 2 := by
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) two_pos]
    calc (1 + c) ^ (1 - p / 2) * ((1 - r) ^ 2 + 2 * r * sin (π / p)) ^ (p / 2) * 2
        ≤ ((2 : ℝ) ^ (p - 1) * sin θ ^ p) * (1 + r ^ p) * 2 := by linarith
      _ = (1 + r ^ p) * ((2 : ℝ) ^ p * sin θ ^ p) := by rw [h2p]; ring
  linarith

private lemma one_sub_rpow_le_one_sub_rpow {p r : ℝ}
    (hp1 : 1 ≤ p) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (1 - r) ^ p ≤ 1 - r ^ p := by
  have hp0 : 0 < p := by linarith
  have h1 : (1 - r) ^ p ≤ 1 - r := by
    rcases (sub_nonneg.mpr hr1).eq_or_lt with h0 | hpos
    · rw [← h0, zero_rpow hp0.ne']
    · exact (rpow_le_rpow_of_exponent_ge hpos (by linarith) hp1).trans_eq (rpow_one _)
  have h2 : r ^ p ≤ r := by
    rcases hr0.eq_or_lt with rfl | hpos
    · rw [zero_rpow hp0.ne']
    · exact (rpow_le_rpow_of_exponent_ge hpos hr1 hp1).trans_eq (rpow_one _)
  linarith

private lemma rieszBoundarySmall_le_zero_of_le_four_thirds {p r : ℝ}
    (hp_lo : 1 < p) (hp_hi : p ≤ 4 / 3) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (1 - r) ^ p / ((2 : ℝ) ^ p * sin (π / (2 * p)) ^ p) -
      (1 + r ^ p) / 2 + r ^ (p / 2) * cot (π / (2 * p)) ≤ 0 := by
  set θ := π / (2 * p)
  set A := (2 : ℝ) ^ p * sin θ ^ p
  have hs_pos : 0 < sin θ := sin_pi_div_two_mul_pos hp_lo.le
  have hA_pos : 0 < A := by unfold A; positivity
  have h1mr : (1 - r) ^ p ≤ 1 - r ^ p := one_sub_rpow_le_one_sub_rpow hp_lo.le hr0 hr1
  have hstep1 : (1 - r) ^ p / A - (1 + r ^ p) / 2 + r ^ (p / 2) * cot θ ≤
      (1 - r ^ p) / A - (1 + r ^ p) / 2 + r ^ (p / 2) * cot θ := by gcongr
  set u := r ^ (p / 2)
  have hu2 : u ^ 2 = r ^ p := by
    rw [show u ^ 2 = (r ^ (p / 2)) ^ (2 : ℕ) by rfl, ← rpow_natCast, ← rpow_mul hr0,
      show p / 2 * ((2 : ℕ) : ℝ) = p by push_cast; ring]
  have hA2 : A ^ 2 = (4 : ℝ) ^ p * sin θ ^ (2 * p) := by
    dsimp only [A]
    rw [mul_pow, ← rpow_natCast ((2 : ℝ) ^ p) 2, ← rpow_natCast (sin θ ^ p) 2,
      ← rpow_mul zero_le_two, ← rpow_mul hs_pos.le]
    have h4 : (2 : ℝ) ^ (p * (2 : ℕ)) = (4 : ℝ) ^ p := by
      rw [show p * (2 : ℕ) = (2 : ℝ) * p by push_cast; ring, rpow_mul zero_le_two]; norm_num
    rw [h4, show p * (2 : ℕ) = 2 * p by push_cast; ring]
  have hdrugisl := cot_sq_le_one_sub_four_div_four_rpow_sin_rpow hp_lo hp_hi
  rw [← hA2] at hdrugisl
  set α := 1 / 2 + 1 / A
  have hα_pos : 0 < α := by unfold α; positivity
  have hquad_eq : (1 - r ^ p) / A - (1 + r ^ p) / 2 + r ^ (p / 2) * cot θ =
      -(((2 * α * u - cot θ) ^ 2 + ((1 - 4 / A ^ 2) - cot θ ^ 2)) / (4 * α)) := by
    rw [← hu2]; unfold α; field_simp [hA_pos.ne', hα_pos.ne']; ring
  have hquad_le : (1 - r ^ p) / A - (1 + r ^ p) / 2 + r ^ (p / 2) * cot θ ≤ 0 := by
    rw [hquad_eq, neg_nonpos]
    exact div_nonneg (add_nonneg (sq_nonneg _) (sub_nonneg.mpr hdrugisl)) (by positivity)
  exact hstep1.trans hquad_le

/-- **Small-exponent boundary inequality (`s = p`)**: for `1 < p ≤ 2` and `0 ≤ r ≤ 1`,
`(1 - r) ^ p / (2 ^ p * sin (π / (2 * p)) ^ p) - (1 + r ^ p) / 2 +
  r ^ (p / 2) * cot (π / (2 * p)) ≤ 0`. -/
theorem rieszBoundarySmall_le_zero {p r : ℝ}
    (hp1 : 1 < p) (hp2 : p ≤ 2) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (1 - r) ^ p / ((2 : ℝ) ^ p * Real.sin (Real.pi / (2 * p)) ^ p) -
      (1 + r ^ p) / 2 + r ^ (p / 2) * Real.cot (Real.pi / (2 * p)) ≤ 0 := by
  rcases le_total p (4 / 3) with h | h
  · exact rieszBoundarySmall_le_zero_of_le_four_thirds hp1 h hr0 hr1
  · exact rieszBoundarySmall_le_zero_of_four_thirds_le h hp2 hr0 hr1

/-- **Power-mean extension of the small-exponent boundary inequality (`s ≥ p`)**: for
`1 < p ≤ 2`, `p ≤ s`, and `0 ≤ r ≤ 1`,
`(1 - r) ^ p / (2 ^ p * sin (π / (2 * p)) ^ p) - ((1 + r ^ s) / 2) ^ (p / s) +
  r ^ (p / 2) * cot (π / (2 * p)) ≤ 0`. -/
theorem rieszBoundarySmall_le_zero_of_le {p s r : ℝ}
    (hp1 : 1 < p) (hp2 : p ≤ 2) (hps : p ≤ s) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (1 - r) ^ p / ((2 : ℝ) ^ p * Real.sin (Real.pi / (2 * p)) ^ p) -
      ((1 + r ^ s) / 2) ^ (p / s) + r ^ (p / 2) * Real.cot (Real.pi / (2 * p)) ≤ 0 := by
  have hp0 : 0 < p := by linarith
  have hs0 : 0 < s := lt_of_lt_of_le hp0 hps
  have hconv := (convexOn_rpow ((one_le_div hp0).mpr hps)).2
    (zero_le_one : (0 : ℝ) ≤ 1) (rpow_nonneg hr0 p)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul, one_rpow, ← rpow_mul hr0, mul_div_cancel₀ _ hp0.ne'] at hconv
  rw [show (1 / 2 : ℝ) * 1 + 1 / 2 * r ^ p = (1 + r ^ p) / 2 by ring,
    show (1 / 2 : ℝ) * 1 + 1 / 2 * r ^ s = (1 + r ^ s) / 2 by ring] at hconv
  have hpmean : (1 + r ^ p) / 2 ≤ ((1 + r ^ s) / 2) ^ (p / s) := by
    have hnn : 0 ≤ (1 + r ^ p) / 2 := by linarith [rpow_nonneg hr0 p]
    have hpow := rpow_le_rpow (by positivity) hconv (div_nonneg hp0.le hs0.le)
    rwa [← rpow_mul hnn, div_mul_div_cancel₀ hp0.ne', div_self hs0.ne', rpow_one] at hpow
  linarith [rieszBoundarySmall_le_zero hp1 hp2 hr0 hr1]

end Papers.arxiv_2408_02453
