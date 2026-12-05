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

public import PaperLib.Analysis.SeveralComplexVariables.Plurisubharmonic.Basic

import Mathlib.Analysis.Analytic.Order
import Papers.arxiv_2408_02453.PoissonSubmean
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent

/-!
# Plurisubharmonic Minorants and Analytic Circle-Average Nonnegativity

Formalizes the plurisubharmonic minorants $\Phi_1$ (`rieszMinorantSmall`, for
$1 < p \le 2$) and $\Phi_2$ (`rieszMinorantLarge`, for $p > 2$) together with Kalaj's
angular profile $v_p$ (`kalajAngularProfile`), proves their continuity,
plurisubharmonicity on $\mathbb{C} \times \mathbb{C}$, and circle-average nonnegativity along
pairs of entire functions $(G, H)$ with $H(0) = 0$, and establishes the formal counterexample to
the literal un-absoluted typography in the source paper's statement for $p \ge 4$.

## Main declarations

* `rieszMinorantSmall`, `rieszMinorantSmall_def`,
  `rieszMinorantSmall_zero_left`, `rieszMinorantSmall_zero_right`,
  `rieszMinorantSmall_one_left`, `rieszMinorantSmall_eq_mul_arg`,
  `continuous_rieszMinorantSmall`: definition, algebraic evaluations, product-argument
  reduction, and joint continuity of $\Phi_1(z, w)$.
* `kalajAngularProfile`, `kalajAngularProfile_def`,
  `kalajAngularProfile_neg`, `kalajAngularProfile_le_one`,
  `abs_kalajAngularProfile_le_one`: repaired even angular profile $v_p(t)$ and bounds.
* `rieszMinorantLarge`, `rieszMinorantLarge_def`,
  `rieszMinorantLarge_zero_left`, `rieszMinorantLarge_zero_right`,
  `rieszMinorantLarge_one_left`, `rieszMinorantLarge_eq_mul_arg`,
  `continuous_rieszMinorantLarge`: definition, algebraic evaluations, product-argument
  reduction, and joint continuity of $\Phi_2(z, w)$.
* `kalajAngularProfileLiteral`, `kalajAngularProfileLiteral_def`,
  `rieszMinorantLargeLiteral`, `rieszMinorantLargeLiteral_def`,
  `not_forall_lemma32_literal`: verbatim un-absoluted profile from the printed formula and
  disproof under standard Lean axioms of the corresponding inequality at $p = 9 / 2$, $s = 9 / 7$,
  $z = w = e^{-11 \pi i / 12}$.
* `isPlurisubharmonicOn_rieszMinorantSmall`,
  `isPlurisubharmonicOn_rieszMinorantLarge`,
  `circleAverage_rieszMinorantSmall_comp_nonneg`,
  `circleAverage_rieszMinorantLarge_comp_nonneg`: plurisubharmonicity under standard Lean axioms on
  $\mathbb{C} \times \mathbb{C}$ and circle-average nonnegativity along analytic pairs $(G, H)$
  with $H(0) = 0$.

## Source correspondence

In `main.tex` (`arXiv:2408.02453v1`, Section 3, lines 220–284):

* `\label{lemma31}` (lines 228–229): `rieszMinorantSmall`.
* `\label{lemma32}` (lines 237–244): `kalajAngularProfile`, `rieszMinorantLarge`.
* Proof of Theorem 1.1 (lines 259–262, 271–278):
  `isPlurisubharmonicOn_rieszMinorantSmall`,
  `isPlurisubharmonicOn_rieszMinorantLarge`,
  `circleAverage_rieszMinorantSmall_comp_nonneg`,
  `circleAverage_rieszMinorantLarge_comp_nonneg`.

## Formalization Notes

In `main.tex`, lines 241–242, the second and
third branches of $v_p(t)$ print $2\pi - t$ instead of $2\pi - |t|$, breaking evenness in $t$ on
negative arguments $t = \arg z + \arg w \in (-2\pi, 0)$ (whereas Kalaj's cited definition uses
$|t|$ throughout via $2\pi$-periodicity on $[0, 2\pi]$). The declarations
`kalajAngularProfileLiteral` and `rieszMinorantLargeLiteral` record the verbatim
printed formula, `not_forall_lemma32_literal` disproves the resulting inequality at
$p = 9/2$, $s = 9/7$, $z = w = e^{-11\pi i/12}$, and `kalajAngularProfile` implements the
repaired even profile with $2\pi - |t|$.
-/

public section

namespace Papers.arxiv_2408_02453

open Complex Filter MeasureTheory Metric Set
open scoped Real Topology

/-! ### Argument identities and the small-exponent minorant $\Phi_1$ -/

private lemma abs_arg_neg_eq_pi_sub_abs_arg {z : ℂ} (hz : z ≠ 0) :
    |(-z).arg| = π - |z.arg| := by
  rcases lt_trichotomy z.im 0 with him | him | him
  · have harg : z.arg < 0 := arg_neg_iff.2 him
    rw [arg_neg_eq_arg_add_pi_of_im_neg him, abs_of_nonneg (by linarith [neg_pi_lt_arg z]),
      abs_of_neg harg]
    ring
  · have hre_ne : z.re ≠ 0 := fun hre ↦ hz (Complex.ext hre him)
    rcases hre_ne.lt_or_gt with hre | hre
    · rw [arg_eq_pi_iff.2 ⟨hre, him⟩, arg_eq_zero_iff.2 ⟨by simp [hre.le], by simp [him]⟩,
        abs_zero, abs_of_pos Real.pi_pos, sub_self]
    · rw [arg_eq_zero_iff.2 ⟨hre.le, him⟩, arg_eq_pi_iff.2 ⟨by simp [hre], by simp [him]⟩,
        abs_zero, sub_zero, abs_of_pos Real.pi_pos]
  · have harg : 0 ≤ z.arg := arg_nonneg_iff.2 him.le
    rw [arg_neg_eq_arg_sub_pi_of_im_pos him, abs_of_nonpos (by linarith [arg_le_pi z]),
      abs_of_nonneg harg]
    ring

private lemma continuousAt_abs_arg {z : ℂ} (hz : z ≠ 0) :
    ContinuousAt (fun w : ℂ ↦ |w.arg|) z := by
  by_cases hs : z ∈ slitPlane
  · exact continuous_abs.continuousAt.comp (continuousAt_arg hs)
  · have hns : -z ∈ slitPlane := by
      rw [mem_slitPlane_iff] at hs ⊢
      push Not at hs
      exact .inl (by simp [hs.1.lt_of_ne fun h0 ↦ hz (Complex.ext h0 hs.2)])
    have hcont : ContinuousAt (fun w : ℂ ↦ π - |(-w).arg|) z :=
      continuousAt_const.sub
        (continuous_abs.continuousAt.comp ((continuousAt_arg hns).comp continuous_neg.continuousAt))
    refine hcont.congr_of_eventuallyEq ?_
    filter_upwards [eventually_ne_nhds hz] with w hw using by
      linarith [abs_arg_neg_eq_pi_sub_abs_arg hw]

private lemma arg_exp_ofReal_mul_I_of_mem_Ioc {θ : ℝ} (hθ : θ ∈ Ioc (-π) π) :
    (exp (θ * I)).arg = θ := by
  rw [exp_mul_I]
  exact arg_cos_add_sin_mul_I hθ

private lemma abs_arg_mul_eq_or_two_pi_sub {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    |(z * w).arg| = |z.arg + w.arg| ∨ |(z * w).arg| = 2 * π - |z.arg + w.arg| := by
  have hz1 := neg_pi_lt_arg z; have hz2 := arg_le_pi z
  have hw1 := neg_pi_lt_arg w; have hw2 := arg_le_pi w
  have hprod : z * w = (‖z * w‖ : ℂ) * exp ((z.arg + w.arg : ℝ) * I) := by
    rw [Complex.norm_mul, ofReal_mul, ofReal_add, add_mul, exp_add]
    calc z * w = (‖z‖ * exp (z.arg * I)) * (‖w‖ * exp (w.arg * I)) := by
            rw [norm_mul_exp_arg_mul_I, norm_mul_exp_arg_mul_I]
      _ = (‖z‖ : ℂ) * ‖w‖ * (exp (z.arg * I) * exp (w.arg * I)) := by ring
  have hnorm_pos : 0 < ‖z * w‖ := norm_pos_iff.2 (mul_ne_zero hz hw)
  by_cases hmid : z.arg + w.arg ∈ Ioc (-π) π
  · exact .inl (by rw [arg_mul hz hw hmid])
  · right
    rw [mem_Ioc, not_and_or, not_lt, not_le] at hmid
    rcases hmid with hle | hgt
    · have hshift_mem : z.arg + w.arg + 2 * π ∈ Ioc (-π) π := ⟨by linarith, by linarith⟩
      have hexp : exp ((z.arg + w.arg : ℝ) * I) = exp ((z.arg + w.arg + 2 * π : ℝ) * I) := by
        rw [ofReal_add (z.arg + w.arg) (2 * π), ofReal_mul, ofReal_ofNat]
        exact (exp_mul_I_periodic _).symm
      rw [hprod, hexp, arg_real_mul _ hnorm_pos, arg_exp_ofReal_mul_I_of_mem_Ioc hshift_mem,
        abs_of_pos (by linarith), abs_of_nonpos (by linarith)]
      ring
    · have hshift_mem : z.arg + w.arg - 2 * π ∈ Ioc (-π) π := ⟨by linarith, by linarith⟩
      have hexp : exp ((z.arg + w.arg : ℝ) * I) = exp ((z.arg + w.arg - 2 * π : ℝ) * I) := by
        rw [ofReal_sub (z.arg + w.arg) (2 * π), ofReal_mul, ofReal_ofNat]
        exact (exp_mul_I_periodic.sub_eq _).symm
      rw [hprod, hexp, arg_real_mul _ hnorm_pos, arg_exp_ofReal_mul_I_of_mem_Ioc hshift_mem,
        abs_of_nonpos (by linarith), abs_of_pos (by linarith)]
      ring

private lemma continuous_norm_rpow_mul_of_abs_le_one {q : ℝ} (hq : 0 < q) {g : ℂ → ℝ}
    (hg_bd : ∀ u : ℂ, |g u| ≤ 1) (hg_cont : ∀ u : ℂ, u ≠ 0 → ContinuousAt g u) :
    Continuous fun u : ℂ ↦ ‖u‖ ^ q * g u := by
  rw [continuous_iff_continuousAt]
  intro u
  have hpow_cont : Continuous fun w : ℂ ↦ ‖w‖ ^ q :=
    (Real.continuous_rpow_const hq.le).comp continuous_norm
  rcases eq_or_ne u 0 with rfl | hu
  · rw [Metric.continuousAt_iff]
    intro ε hε
    have h0 : Tendsto (fun w : ℂ ↦ ‖w‖ ^ q) (𝓝 0) (𝓝 0) := by
      simpa [Real.zero_rpow hq.ne'] using (hpow_cont.continuousAt (x := (0 : ℂ))).tendsto
    obtain ⟨δ, hδ, hlt⟩ := Metric.tendsto_nhds_nhds.1 h0 ε hε
    refine ⟨δ, hδ, fun w hw ↦ ?_⟩
    have hrnn : 0 ≤ ‖w‖ ^ q := Real.rpow_nonneg (norm_nonneg w) q
    simp only [norm_zero, Real.zero_rpow hq.ne', zero_mul, dist_zero_right, Real.norm_eq_abs,
      abs_mul, abs_of_nonneg hrnn]
    calc ‖w‖ ^ q * |g w| ≤ ‖w‖ ^ q * 1 := mul_le_mul_of_nonneg_left (hg_bd w) hrnn
      _ = |‖w‖ ^ q - 0| := by rw [mul_one, sub_zero, abs_of_nonneg hrnn]
      _ < ε := hlt hw
  · exact hpow_cont.continuousAt.mul (hg_cont u hu)

/-- Plurisubharmonic minorant $\Phi_1(z, w) = |z w|^{p / 2} \cos(p (\pi - |\arg z + \arg w|) / 2)$
used in the small-exponent ($1 < p \le 2$) reverse Riesz projection inequality. -/
noncomputable def rieszMinorantSmall (p : ℝ) (z w : ℂ) : ℝ :=
  ‖z * w‖ ^ (p / 2) * Real.cos (p * (Real.pi - |z.arg + w.arg|) / 2)

/-- Explicit unfolding of `rieszMinorantSmall`. -/
theorem rieszMinorantSmall_def (p : ℝ) (z w : ℂ) :
    rieszMinorantSmall p z w =
      ‖z * w‖ ^ (p / 2) * Real.cos (p * (Real.pi - |z.arg + w.arg|) / 2) :=
  by rfl

/-- `rieszMinorantSmall p` vanishes when its first complex argument is `0` (`0 < p`). -/
@[simp]
theorem rieszMinorantSmall_zero_left {p : ℝ} (hp : 0 < p) (w : ℂ) :
    rieszMinorantSmall p 0 w = 0 := by
  simp [rieszMinorantSmall, Real.zero_rpow (half_pos hp).ne']

/-- `rieszMinorantSmall p` vanishes when its second complex argument is `0` (`0 < p`). -/
@[simp]
theorem rieszMinorantSmall_zero_right {p : ℝ} (hp : 0 < p) (z : ℂ) :
    rieszMinorantSmall p z 0 = 0 := by
  simp [rieszMinorantSmall, Real.zero_rpow (half_pos hp).ne']

/-- Evaluation of `rieszMinorantSmall p 1 w`. -/
@[simp]
theorem rieszMinorantSmall_one_left (p : ℝ) (w : ℂ) :
    rieszMinorantSmall p 1 w = ‖w‖ ^ (p / 2) * Real.cos (p * (Real.pi - |w.arg|) / 2) := by
  simp [rieszMinorantSmall]

/-- `rieszMinorantSmall p z w` depends only on the product `z * w`, replacing
`|z.arg + w.arg|` with `|(z * w).arg|`. -/
theorem rieszMinorantSmall_eq_mul_arg (p : ℝ) (z w : ℂ) :
    rieszMinorantSmall p z w =
      ‖z * w‖ ^ (p / 2) * Real.cos (p * (Real.pi - |(z * w).arg|) / 2) := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp [rieszMinorantSmall]
  · rcases eq_or_ne z 0 with rfl | hz
    · simp [rieszMinorantSmall, Real.zero_rpow (div_ne_zero hp two_ne_zero)]
    · rcases eq_or_ne w 0 with rfl | hw
      · simp [rieszMinorantSmall, Real.zero_rpow (div_ne_zero hp two_ne_zero)]
      · rw [rieszMinorantSmall]
        rcases abs_arg_mul_eq_or_two_pi_sub hz hw with h | h
        · rw [h]
        · rw [h, show p * (π - (2 * π - |z.arg + w.arg|)) / 2 =
            -(p * (π - |z.arg + w.arg|) / 2) by ring, Real.cos_neg]

private noncomputable def minorantRadialSmall (p : ℝ) (u : ℂ) : ℝ :=
  ‖u‖ ^ (p / 2) * Real.cos (p * (Real.pi - |u.arg|) / 2)

private lemma minorantRadialSmall_zero {p : ℝ} (hp : 0 < p) :
    minorantRadialSmall p 0 = 0 := by
  simp [minorantRadialSmall, Real.zero_rpow (half_pos hp).ne']

private lemma minorantRadialSmall_real_mul {p : ℝ} (hp : 0 < p) {r : ℝ} (hr : 0 ≤ r) (u : ℂ) :
    minorantRadialSmall p ((r : ℂ) * u) = r ^ (p / 2) * minorantRadialSmall p u := by
  rcases hr.eq_or_lt with rfl | hr_pos
  · simp [minorantRadialSmall_zero hp, Real.zero_rpow (half_pos hp).ne']
  · simp only [minorantRadialSmall, Complex.norm_mul, Complex.norm_of_nonneg hr,
      arg_real_mul u hr_pos, Real.mul_rpow hr (norm_nonneg u), mul_assoc]

private lemma continuous_minorantRadialSmall {p : ℝ} (hp : 0 < p) :
    Continuous (minorantRadialSmall p) :=
  continuous_norm_rpow_mul_of_abs_le_one (half_pos hp) (fun _ ↦ Real.abs_cos_le_one _)
    fun _ hu ↦ Real.continuous_cos.continuousAt.comp
      ((continuousAt_const.mul (continuousAt_const.sub (continuousAt_abs_arg hu))).div_const 2)

/-- For `0 < p`, the small-exponent minorant `rieszMinorantSmall p` is jointly continuous
on `ℂ × ℂ`. -/
theorem continuous_rieszMinorantSmall {p : ℝ} (hp : 0 < p) :
    Continuous (fun zw : ℂ × ℂ ↦ rieszMinorantSmall p zw.1 zw.2) := by
  have heq : (fun zw : ℂ × ℂ ↦ rieszMinorantSmall p zw.1 zw.2) =
      fun zw : ℂ × ℂ ↦ minorantRadialSmall p (zw.1 * zw.2) :=
    funext fun zw ↦ rieszMinorantSmall_eq_mul_arg p zw.1 zw.2
  rw [heq]
  exact (continuous_minorantRadialSmall hp).comp (continuous_fst.mul continuous_snd)

/-! ### Kalaj's angular profile $v_p$, the large-exponent minorant $\Phi_2$, and source erratum -/

/-- Kalaj's repaired even angular profile $v_p(t)$, defined with $2\pi - |t|$ on all ranges so
that $v_p(-t) = v_p(t)$ holds everywhere on `ℝ`. -/
noncomputable def kalajAngularProfile (p t : ℝ) : ℝ :=
  if |t| ≤ 2 * Real.pi / p then -Real.cos (p * t / 2)
  else if 2 * Real.pi - 2 * Real.pi / p ≤ |t| then -Real.cos (p * (2 * Real.pi - |t|) / 2)
  else max |Real.cos (p * t / 2)| |Real.cos (p * (2 * Real.pi - |t|) / 2)|

/-- Explicit unfolding of `kalajAngularProfile`. -/
theorem kalajAngularProfile_def (p t : ℝ) :
    kalajAngularProfile p t =
      if |t| ≤ 2 * Real.pi / p then -Real.cos (p * t / 2)
      else if 2 * Real.pi - 2 * Real.pi / p ≤ |t| then -Real.cos (p * (2 * Real.pi - |t|) / 2)
      else max |Real.cos (p * t / 2)| |Real.cos (p * (2 * Real.pi - |t|) / 2)| :=
  by rfl

/-- `kalajAngularProfile p` is an even function of the angle `t`. -/
@[simp]
theorem kalajAngularProfile_neg (p t : ℝ) :
    kalajAngularProfile p (-t) = kalajAngularProfile p t := by
  simp only [kalajAngularProfile, abs_neg, mul_neg, neg_div, Real.cos_neg]

/-- `|kalajAngularProfile p t|` is bounded by `1` for all `p, t : ℝ`. -/
theorem abs_kalajAngularProfile_le_one (p t : ℝ) :
    |kalajAngularProfile p t| ≤ 1 := by
  unfold kalajAngularProfile
  split_ifs
  · simpa using Real.abs_cos_le_one (p * t / 2)
  · simpa using Real.abs_cos_le_one (p * (2 * π - |t|) / 2)
  · rw [abs_of_nonneg ((abs_nonneg _).trans (le_max_left _ _))]
    exact max_le (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)

/-- `kalajAngularProfile p t` never exceeds `1`. -/
theorem kalajAngularProfile_le_one (p t : ℝ) :
    kalajAngularProfile p t ≤ 1 :=
  (le_abs_self _).trans (abs_kalajAngularProfile_le_one p t)

private lemma kalajAngularProfile_abs (p t : ℝ) :
    kalajAngularProfile p |t| = kalajAngularProfile p t := by
  rcases le_or_gt 0 t with ht | ht
  · rw [abs_of_nonneg ht]
  · rw [abs_of_neg ht, kalajAngularProfile_neg]

private lemma kalajAngularProfile_two_pi_sub {p s : ℝ} (hp : 2 ≤ p) (hs0 : 0 ≤ s)
    (hs1 : s ≤ 2 * π) :
    kalajAngularProfile p (2 * π - s) = kalajAngularProfile p s := by
  have hp_pos : 0 < p := by linarith
  have hdiv_le_pi : 2 * π / p ≤ π := (div_le_iff₀ hp_pos).2 (by nlinarith [Real.pi_pos])
  unfold kalajAngularProfile
  rw [abs_of_nonneg hs0, abs_of_nonneg (by linarith : 0 ≤ 2 * π - s),
    show 2 * π - (2 * π - s) = s by ring]
  by_cases h1 : 2 * π - s ≤ 2 * π / p
  · rw [ite_eq_left h1]
    by_cases h2 : s ≤ 2 * π / p
    · rw [ite_eq_left h2, show s = π by linarith]
      ring_nf
    · rw [ite_eq_right h2, ite_eq_left (by linarith)]
  · rw [ite_eq_right h1]
    by_cases h2 : 2 * π - 2 * π / p ≤ 2 * π - s
    · rw [ite_eq_left h2, ite_eq_left (by linarith)]
    · rw [ite_eq_right h2, ite_eq_right (by linarith), ite_eq_right (by linarith), max_comm]

private lemma cos_mul_div_two_of_abs_eq {p t : ℝ} (hp : 0 < p) (ht : |t| = 2 * π / p) :
    Real.cos (p * t / 2) = -1 := by
  have habs : |p * t / 2| = π := by
    rw [abs_div, abs_mul, abs_of_pos hp, ht, abs_of_pos two_pos]; field_simp [hp.ne']
  rcases eq_or_eq_neg_of_abs_eq habs with h | h <;> simp [h]

private lemma continuous_kalajAngularProfile {p : ℝ} (hp : 2 ≤ p) :
    Continuous (kalajAngularProfile p) := by
  have hp_pos : 0 < p := by linarith
  have hab : 2 * π / p ≤ 2 * π - 2 * π / p := by
    linarith [(div_le_iff₀ hp_pos).2 (by nlinarith [Real.pi_pos] : 2 * π ≤ π * p)]
  let f₁ : ℝ → ℝ := fun t ↦ -Real.cos (p * t / 2)
  let f₂ : ℝ → ℝ := fun t ↦ max |Real.cos (p * t / 2)| |Real.cos (p * (2 * π - |t|) / 2)|
  let f₃ : ℝ → ℝ := fun t ↦ -Real.cos (p * (2 * π - |t|) / 2)
  let g₁₂ : ℝ → ℝ := fun t ↦ if |t| ≤ 2 * π / p then f₁ t else f₂ t
  have hg₁₂_cont : Continuous g₁₂ := by
    refine Continuous.if_le (by fun_prop) (by fun_prop) (by fun_prop) continuous_const fun t ht ↦ ?_
    simp only [f₁, f₂, cos_mul_div_two_of_abs_eq hp_pos ht, neg_neg, abs_neg, abs_one]
    exact (max_eq_left (Real.abs_cos_le_one _)).symm
  have hfinal : kalajAngularProfile p =
      fun t ↦ if |t| ≤ 2 * π - 2 * π / p then g₁₂ t else f₃ t := by
    funext t; simp only [kalajAngularProfile, g₁₂, f₁, f₂, f₃]
    by_cases h1 : |t| ≤ 2 * π / p
    · rw [ite_eq_left h1, ite_eq_left (h1.trans hab), ite_eq_left h1]
    · rw [ite_eq_right h1]
      rcases lt_trichotomy |t| (2 * π - 2 * π / p) with hlt | heq | hgt
      · rw [ite_eq_right (by linarith), ite_eq_left (by linarith), ite_eq_right h1]
      · rw [ite_eq_left (by linarith), ite_eq_left (by linarith), ite_eq_right h1]
        have harg : p * (2 * π - |t|) / 2 = π := by rw [heq]; field_simp [hp_pos.ne']; ring
        simp only [harg, Real.cos_pi, neg_neg, abs_neg, abs_one]
        exact (max_eq_right (Real.abs_cos_le_one _)).symm
      · rw [ite_eq_left (by linarith), ite_eq_right (by linarith)]
  rw [hfinal]
  refine Continuous.if_le hg₁₂_cont (by fun_prop) (by fun_prop) continuous_const fun t ht ↦ ?_
  have harg : p * (2 * π - |t|) / 2 = π := by rw [ht]; field_simp [hp_pos.ne']; ring
  by_cases h1 : |t| ≤ 2 * π / p
  · have hcos_t := cos_mul_div_two_of_abs_eq hp_pos (ht.trans (le_antisymm hab (ht ▸ h1)).symm)
    simp [g₁₂, f₁, f₃, h1, hcos_t, harg]
  · simp only [g₁₂, f₂, f₃, ite_eq_right h1, harg, Real.cos_pi, abs_neg, abs_one, neg_neg]
    exact max_eq_right (Real.abs_cos_le_one _)

/-- Plurisubharmonic minorant $\Phi_2(z, w) = |z w|^{p / 2} v_p(\arg z + \arg w)$ used in the
large-exponent ($p \ge 4$) reverse Riesz projection inequality. -/
noncomputable def rieszMinorantLarge (p : ℝ) (z w : ℂ) : ℝ :=
  ‖z * w‖ ^ (p / 2) * kalajAngularProfile p (z.arg + w.arg)

/-- Explicit unfolding of `rieszMinorantLarge`. -/
theorem rieszMinorantLarge_def (p : ℝ) (z w : ℂ) :
    rieszMinorantLarge p z w = ‖z * w‖ ^ (p / 2) * kalajAngularProfile p (z.arg + w.arg) :=
  by rfl

/-- `rieszMinorantLarge p` vanishes when its first complex argument is `0` (`0 < p`). -/
@[simp]
theorem rieszMinorantLarge_zero_left {p : ℝ} (hp : 0 < p) (w : ℂ) :
    rieszMinorantLarge p 0 w = 0 := by
  simp [rieszMinorantLarge, Real.zero_rpow (half_pos hp).ne']

/-- `rieszMinorantLarge p` vanishes when its second complex argument is `0` (`0 < p`). -/
@[simp]
theorem rieszMinorantLarge_zero_right {p : ℝ} (hp : 0 < p) (z : ℂ) :
    rieszMinorantLarge p z 0 = 0 := by
  simp [rieszMinorantLarge, Real.zero_rpow (half_pos hp).ne']

/-- Evaluation of `rieszMinorantLarge p 1 w`. -/
@[simp]
theorem rieszMinorantLarge_one_left (p : ℝ) (w : ℂ) :
    rieszMinorantLarge p 1 w = ‖w‖ ^ (p / 2) * kalajAngularProfile p w.arg := by
  simp [rieszMinorantLarge]

/-- For `2 ≤ p`, `rieszMinorantLarge p z w` depends only on the product `z * w`,
replacing `z.arg + w.arg` with `(z * w).arg`. -/
theorem rieszMinorantLarge_eq_mul_arg {p : ℝ} (hp : 2 ≤ p) (z w : ℂ) :
    rieszMinorantLarge p z w = ‖z * w‖ ^ (p / 2) * kalajAngularProfile p (z * w).arg := by
  have hp_pos : 0 < p := by linarith
  rcases eq_or_ne z 0 with rfl | hz
  · simp [rieszMinorantLarge, Real.zero_rpow (half_pos hp_pos).ne']
  · rcases eq_or_ne w 0 with rfl | hw
    · simp [rieszMinorantLarge, Real.zero_rpow (half_pos hp_pos).ne']
    · rw [rieszMinorantLarge, ← kalajAngularProfile_abs p (z.arg + w.arg),
        ← kalajAngularProfile_abs p (z * w).arg]
      rcases abs_arg_mul_eq_or_two_pi_sub hz hw with h | h
      · rw [h]
      · have hsum_le : |z.arg + w.arg| ≤ 2 * π :=
          (abs_add_le _ _).trans ((add_le_add (abs_arg_le_pi z) (abs_arg_le_pi w)).trans_eq
            (two_mul π).symm)
        rw [h, kalajAngularProfile_two_pi_sub hp (abs_nonneg _) hsum_le]

private noncomputable def minorantRadialLarge (p : ℝ) (u : ℂ) : ℝ :=
  ‖u‖ ^ (p / 2) * kalajAngularProfile p u.arg

private lemma minorantRadialLarge_zero {p : ℝ} (hp : 0 < p) :
    minorantRadialLarge p 0 = 0 := by
  simp [minorantRadialLarge, Real.zero_rpow (half_pos hp).ne']

private lemma minorantRadialLarge_real_mul {p : ℝ} (hp : 0 < p) {r : ℝ} (hr : 0 ≤ r) (u : ℂ) :
    minorantRadialLarge p ((r : ℂ) * u) = r ^ (p / 2) * minorantRadialLarge p u := by
  rcases hr.eq_or_lt with rfl | hr_pos
  · simp [minorantRadialLarge_zero hp, Real.zero_rpow (half_pos hp).ne']
  · simp only [minorantRadialLarge, Complex.norm_mul, Complex.norm_of_nonneg hr,
      arg_real_mul u hr_pos, Real.mul_rpow hr (norm_nonneg u), mul_assoc]

private lemma continuous_minorantRadialLarge {p : ℝ} (hp : 2 ≤ p) :
    Continuous (minorantRadialLarge p) := by
  have heq : minorantRadialLarge p = fun u : ℂ ↦ ‖u‖ ^ (p / 2) * kalajAngularProfile p |u.arg| :=
    funext fun u ↦ by rw [minorantRadialLarge, kalajAngularProfile_abs]
  rw [heq]
  exact continuous_norm_rpow_mul_of_abs_le_one (by linarith)
    (fun u ↦ abs_kalajAngularProfile_le_one p |u.arg|) fun _ hu ↦
      (continuous_kalajAngularProfile hp).continuousAt.comp (continuousAt_abs_arg hu)

/-- For `2 ≤ p`, the large-exponent minorant `rieszMinorantLarge p` is jointly continuous
on `ℂ × ℂ`. -/
theorem continuous_rieszMinorantLarge {p : ℝ} (hp : 2 ≤ p) :
    Continuous (fun zw : ℂ × ℂ ↦ rieszMinorantLarge p zw.1 zw.2) := by
  have heq : (fun zw : ℂ × ℂ ↦ rieszMinorantLarge p zw.1 zw.2) =
      fun zw : ℂ × ℂ ↦ minorantRadialLarge p (zw.1 * zw.2) :=
    funext fun zw ↦ rieszMinorantLarge_eq_mul_arg hp zw.1 zw.2
  rw [heq]
  exact (continuous_minorantRadialLarge hp).comp (continuous_fst.mul continuous_snd)

/-- Verbatim un-absoluted angular profile from the printed display in the source paper, retaining
`2 * π - t` instead of `2 * π - |t|` in the second and third branches. -/
noncomputable def kalajAngularProfileLiteral (p t : ℝ) : ℝ :=
  if |t| ≤ 2 * Real.pi / p then -Real.cos (p * t / 2)
  else if 2 * Real.pi - 2 * Real.pi / p ≤ |t| then -Real.cos (p * (2 * Real.pi - t) / 2)
  else max |Real.cos (p * t / 2)| |Real.cos (p * (2 * Real.pi - t) / 2)|

/-- Explicit unfolding of `kalajAngularProfileLiteral`. -/
theorem kalajAngularProfileLiteral_def (p t : ℝ) :
    kalajAngularProfileLiteral p t =
      if |t| ≤ 2 * Real.pi / p then -Real.cos (p * t / 2)
      else if 2 * Real.pi - 2 * Real.pi / p ≤ |t| then -Real.cos (p * (2 * Real.pi - t) / 2)
      else max |Real.cos (p * t / 2)| |Real.cos (p * (2 * Real.pi - t) / 2)| :=
  by rfl

/-- Verbatim un-absoluted minorant built from `kalajAngularProfileLiteral`. -/
noncomputable def rieszMinorantLargeLiteral (p : ℝ) (z w : ℂ) : ℝ :=
  ‖z * w‖ ^ (p / 2) * kalajAngularProfileLiteral p (z.arg + w.arg)

/-- Explicit unfolding of `rieszMinorantLargeLiteral`. -/
theorem rieszMinorantLargeLiteral_def (p : ℝ) (z w : ℂ) :
    rieszMinorantLargeLiteral p z w =
      ‖z * w‖ ^ (p / 2) * kalajAngularProfileLiteral p (z.arg + w.arg) :=
  by rfl

/-- Disproof of the literal un-absoluted large-exponent inequality: at `p = 9 / 2`, `s = 9 / 7`,
and `z = w = exp (-(11 * π / 12) * I)`, replacing `2 * π - |t|` by `2 * π - t` makes both the
Riesz-quotient excess and the minorant term strictly positive. -/
theorem not_forall_lemma32_literal :
    ¬ ∀ (p s : ℝ), 4 ≤ p → p / (p - 1) ≤ s → ∀ z w : ℂ,
      -((‖z‖ ^ s + ‖w‖ ^ s) / 2) ^ (p / s) +
        ‖z + star w‖ ^ p / (2 ^ p * Real.cos (Real.pi / (2 * p)) ^ p) +
        Real.tan (Real.pi / (2 * p)) * rieszMinorantLargeLiteral p z w ≤ 0 := by
  intro hall
  let p : ℝ := 9 / 2
  let s : ℝ := 9 / 7
  let θ : ℝ := -(11 * π / 12)
  let z : ℂ := exp ((θ : ℝ) * I)
  have hspec := hall p s (by norm_num [p]) (by norm_num [p, s]) z z
  have hnorm_z : ‖z‖ = 1 := norm_exp_ofReal_mul_I θ
  have harg_z : z.arg = θ := by
    refine arg_exp_ofReal_mul_I_of_mem_Ioc ⟨?_, ?_⟩ <;> dsimp [θ] <;> linarith [Real.pi_pos]
  have hfirst : ((‖z‖ ^ s + ‖z‖ ^ s) / 2) ^ (p / s) = 1 := by
    rw [hnorm_z, Real.one_rpow, show ((1 : ℝ) + 1) / 2 = 1 by norm_num, Real.one_rpow]
  have hz_add_star : z + star z = ((2 * Real.cos θ : ℝ) : ℂ) := by
    change z + (starRingEnd ℂ) z = _; rw [add_conj]; simp [z, exp_ofReal_mul_I]
  have hcos_θ : Real.cos θ = -Real.cos (π / 12) := by
    rw [show θ = -(π - π / 12) by dsimp [θ]; ring, Real.cos_neg, Real.cos_pi_sub]
  have hcos_pi12_pos : 0 < Real.cos (π / 12) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hnorm_add : ‖z + star z‖ = 2 * Real.cos (π / 12) := by
    rw [hz_add_star, Complex.norm_real, Real.norm_eq_abs, hcos_θ, mul_neg, abs_neg,
      abs_of_pos (by positivity)]
  have hangle_p : π / (2 * p) = π / 9 := by dsimp [p]; ring
  have hcos_pi9_pos : 0 < Real.cos (π / 9) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hcos_lt : Real.cos (π / 9) < Real.cos (π / 12) :=
    Real.strictAntiOn_cos ⟨by positivity, by linarith [Real.pi_pos]⟩
      ⟨by positivity, by linarith [Real.pi_pos]⟩ (by linarith [Real.pi_pos])
  have hquot_gt_one : 1 < ‖z + star z‖ ^ p / (2 ^ p * Real.cos (π / (2 * p)) ^ p) := by
    rw [hnorm_add, hangle_p, ← Real.mul_rpow two_pos.le hcos_pi9_pos.le,
      lt_div_iff₀ (Real.rpow_pos_of_pos (mul_pos two_pos hcos_pi9_pos) p), one_mul]
    exact Real.rpow_lt_rpow (mul_pos two_pos hcos_pi9_pos).le
      (mul_lt_mul_of_pos_left hcos_lt two_pos) (by norm_num [p])
  have htan_pos : 0 < Real.tan (π / (2 * p)) := by
    rw [hangle_p]
    exact Real.tan_pos_of_pos_of_lt_pi_div_two (by positivity) (by linarith [Real.pi_pos])
  have hprof_pos : 0 < rieszMinorantLargeLiteral p z z := by
    rw [rieszMinorantLargeLiteral, Complex.norm_mul, hnorm_z, mul_one, Real.one_rpow, one_mul,
      harg_z, kalajAngularProfileLiteral]
    have habs_t : |θ + θ| = 11 * π / 6 := by
      rw [show θ + θ = -(11 * π / 6) by dsimp [θ]; ring, abs_neg, abs_of_pos (by positivity)]
    rw [ite_eq_right (by rw [habs_t]; dsimp [p]; linarith [Real.pi_pos]),
      ite_eq_left (by rw [habs_t]; dsimp [p]; linarith [Real.pi_pos]),
      show p * (2 * π - (θ + θ)) / 2 = 5 * π / 8 + (4 : ℕ) * (2 * π) by dsimp [p, θ]; ring,
      Real.cos_add_nat_mul_two_pi, neg_pos]
    exact Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos])
  have hprod_pos : 0 < Real.tan (π / (2 * p)) * rieszMinorantLargeLiteral p z z :=
    mul_pos htan_pos hprof_pos
  rw [hfirst] at hspec
  linarith

/-! ### Step A: Poisson integral and local-to-global circle-average principle on the unit disc -/
/-! ### Step B: Holomorphic support away from zero and vanishing-order asymptotics at zero -/

private noncomputable def holomorphicPowerBranch (q φ : ℝ) (w₀ w : ℂ) : ℂ :=
  ((‖w₀‖ ^ q : ℝ) : ℂ) * exp ((φ : ℝ) * I) * exp ((q : ℂ) * log (w / w₀))

private lemma differentiableOn_holomorphicPowerBranch (q φ : ℝ) {w₀ : ℂ} :
    DifferentiableOn ℂ (holomorphicPowerBranch q φ w₀) {w : ℂ | w / w₀ ∈ slitPlane} := by
  intro w hw
  have hdiv : DifferentiableAt ℂ (fun z : ℂ ↦ z / w₀) w := differentiableAt_id.div_const w₀
  exact ((differentiableAt_const _).mul ((hdiv.clog hw).const_mul (q : ℂ)).cexp
    ).differentiableWithinAt

private lemma re_holomorphicPowerBranch (q φ : ℝ) {w₀ w : ℂ} (hw₀ : w₀ ≠ 0)
    (hw : w / w₀ ∈ slitPlane) :
    (holomorphicPowerBranch q φ w₀ w).re = ‖w‖ ^ q * Real.cos (φ + q * (w / w₀).arg) := by
  let u : ℂ := w / w₀
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.2 (slitPlane_ne_zero hw)
  have hw₀_pos : 0 < ‖w₀‖ := norm_pos_iff.2 hw₀
  have hexp_log : exp ((q : ℂ) * log u) =
      ((‖u‖ ^ q : ℝ) : ℂ) * exp (((q * u.arg : ℝ)) * I) := by
    rw [log, mul_add, ← ofReal_mul, exp_add, ← ofReal_exp, mul_comm q,
      ← Real.rpow_def_of_pos hu_pos]
    congr 2; push_cast; ring
  have hnorm_prod : ‖w₀‖ ^ q * ‖u‖ ^ q = ‖w‖ ^ q := by
    rw [← Real.mul_rpow hw₀_pos.le hu_pos.le, ← Complex.norm_mul, mul_div_cancel₀ w hw₀]
  have hmul_eq : holomorphicPowerBranch q φ w₀ w =
      ((‖w‖ ^ q : ℝ) : ℂ) * exp ((φ + q * u.arg : ℝ) * I) := by
    change ((‖w₀‖ ^ q : ℝ) : ℂ) * exp ((φ : ℝ) * I) * exp ((q : ℂ) * log u) = _
    rw [hexp_log, ← hnorm_prod, ofReal_mul (‖w₀‖ ^ q), ofReal_add, add_mul, exp_add]
    ring
  rw [hmul_eq, re_ofReal_mul, exp_ofReal_mul_I_re]

private lemma isOpen_div_slitPlane_abs_arg_lt (w₀ : ℂ) (c : ℝ) :
    IsOpen {w : ℂ | w / w₀ ∈ slitPlane ∧ |(w / w₀).arg| < c} :=
  ((continuous_abs.comp_continuousOn continuousOn_arg).isOpen_inter_preimage
    isOpen_slitPlane isOpen_Iio).preimage (continuous_id.div_const w₀)

private lemma self_mem_div_slitPlane_abs_arg_lt {w₀ : ℂ} (hw₀ : w₀ ≠ 0) {c : ℝ} (hc : 0 < c) :
    w₀ ∈ {w : ℂ | w / w₀ ∈ slitPlane ∧ |(w / w₀).arg| < c} := by
  simp only [mem_ofPred_eq, div_self hw₀, arg_one, abs_zero]
  exact ⟨by simp [mem_slitPlane_iff], hc⟩

private lemma abs_arg_lt_pi_of_mem_slitPlane {z : ℂ} (hz : z ∈ slitPlane) :
    |z.arg| < π :=
  lt_of_le_of_ne (abs_arg_le_pi z) fun heq ↦
    slitPlane_arg_ne_pi hz ((eq_or_eq_neg_of_abs_eq heq).resolve_right fun hneg ↦
      (neg_pi_lt_arg z).ne' hneg)

private lemma arg_eq_add_div_arg {w₀ w : ℂ} (hw₀ : w₀ ≠ 0) (hw : w / w₀ ∈ slitPlane)
    (h : |(w / w₀).arg| < π - |w₀.arg|) :
    w.arg = w₀.arg + (w / w₀).arg := by
  have hmem : w₀.arg + (w / w₀).arg ∈ Ioc (-π) π := by
    have h1 := le_abs_self w₀.arg; have h2 := neg_le_abs w₀.arg; have h3 := abs_lt.1 h
    exact ⟨by linarith, by linarith⟩
  conv_lhs => rw [← mul_div_cancel₀ w hw₀]
  exact arg_mul hw₀ (slitPlane_ne_zero hw) hmem

private lemma exists_support_of_eq_abs_cos_max {ψ : ℂ → ℝ} {w₀ : ℂ} (hw₀ : w₀ ≠ 0)
    {rad : ℝ} (hrad : 0 < rad) (q φ₁ φ₂ : ℝ)
    (heq : ∀ w, w / w₀ ∈ slitPlane → |(w / w₀).arg| < rad →
      ψ w = ‖w‖ ^ q * max |Real.cos (φ₁ + q * (w / w₀).arg)|
        |Real.cos (φ₂ + q * (w / w₀).arg)|) :
    ∃ (h : ℂ → ℂ) (V : Set ℂ), IsOpen V ∧ w₀ ∈ V ∧ DifferentiableOn ℂ h V ∧
      (h w₀).re = ψ w₀ ∧ ∀ w ∈ V, (h w).re ≤ ψ w := by
  let U : Set ℂ := {w : ℂ | w / w₀ ∈ slitPlane ∧ |(w / w₀).arg| < rad}
  have hU : IsOpen U := isOpen_div_slitPlane_abs_arg_lt w₀ rad
  have hw₀_U : w₀ ∈ U := self_mem_div_slitPlane_abs_arg_lt hw₀ hrad
  let h₁ : ℂ → ℂ := holomorphicPowerBranch q φ₁ w₀
  let h₂ : ℂ → ℂ := holomorphicPowerBranch q (φ₁ + π) w₀
  let h₃ : ℂ → ℂ := holomorphicPowerBranch q φ₂ w₀
  let h₄ : ℂ → ℂ := holomorphicPowerBranch q (φ₂ + π) w₀
  have hd₁ : DifferentiableOn ℂ h₁ U :=
    (differentiableOn_holomorphicPowerBranch q φ₁).mono fun _ hw ↦ hw.1
  have hd₂ : DifferentiableOn ℂ h₂ U :=
    (differentiableOn_holomorphicPowerBranch q (φ₁ + π)).mono fun _ hw ↦ hw.1
  have hd₃ : DifferentiableOn ℂ h₃ U :=
    (differentiableOn_holomorphicPowerBranch q φ₂).mono fun _ hw ↦ hw.1
  have hd₄ : DifferentiableOn ℂ h₄ U :=
    (differentiableOn_holomorphicPowerBranch q (φ₂ + π)).mono fun _ hw ↦ hw.1
  have hmax : ∀ w ∈ U, ψ w = max (max (h₁ w).re (h₂ w).re) (max (h₃ w).re (h₄ w).re) := by
    intro w hw
    have hrnn : 0 ≤ ‖w‖ ^ q := Real.rpow_nonneg (norm_nonneg w) q
    have hc₂ : Real.cos (φ₁ + π + q * (w / w₀).arg) = -Real.cos (φ₁ + q * (w / w₀).arg) := by
      rw [show φ₁ + π + q * (w / w₀).arg = (φ₁ + q * (w / w₀).arg) + π by ring, Real.cos_add_pi]
    have hc₄ : Real.cos (φ₂ + π + q * (w / w₀).arg) = -Real.cos (φ₂ + q * (w / w₀).arg) := by
      rw [show φ₂ + π + q * (w / w₀).arg = (φ₂ + q * (w / w₀).arg) + π by ring, Real.cos_add_pi]
    rw [heq w hw.1 hw.2]
    simp only [h₁, h₂, h₃, h₄, re_holomorphicPowerBranch _ _ hw₀ hw.1, hc₂, hc₄,
      ← mul_max_of_nonneg _ _ hrnn, ← abs_eq_max_neg]
  rcases max_choice (max (h₁ w₀).re (h₂ w₀).re) (max (h₃ w₀).re (h₄ w₀).re) with htop | htop
  · rcases max_choice (h₁ w₀).re (h₂ w₀).re with h12 | h12
    · exact ⟨h₁, U, hU, hw₀_U, hd₁, by rw [hmax w₀ hw₀_U, htop, h12],
        fun w hw ↦ by rw [hmax w hw]; exact (le_max_left _ _).trans (le_max_left _ _)⟩
    · exact ⟨h₂, U, hU, hw₀_U, hd₂, by rw [hmax w₀ hw₀_U, htop, h12],
        fun w hw ↦ by rw [hmax w hw]; exact (le_max_right _ _).trans (le_max_left _ _)⟩
  · rcases max_choice (h₃ w₀).re (h₄ w₀).re with h34 | h34
    · exact ⟨h₃, U, hU, hw₀_U, hd₃, by rw [hmax w₀ hw₀_U, htop, h34],
        fun w hw ↦ by rw [hmax w hw]; exact (le_max_left _ _).trans (le_max_right _ _)⟩
    · exact ⟨h₄, U, hU, hw₀_U, hd₄, by rw [hmax w₀ hw₀_U, htop, h34],
        fun w hw ↦ by rw [hmax w hw]; exact (le_max_right _ _).trans (le_max_right _ _)⟩

private lemma exists_holomorphic_support_minorantRadialSmall {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    {w₀ : ℂ} (hw₀ : w₀ ≠ 0) :
    ∃ (h : ℂ → ℂ) (U : Set ℂ), IsOpen U ∧ w₀ ∈ U ∧ DifferentiableOn ℂ h U ∧
      (h w₀).re = minorantRadialSmall p w₀ ∧ ∀ w ∈ U, (h w).re ≤ minorantRadialSmall p w := by
  by_cases hnw₀ : -w₀ ∈ slitPlane
  · have hα_lt : |(-w₀).arg| < π := abs_arg_lt_pi_of_mem_slitPlane hnw₀
    let U : Set ℂ := {w : ℂ | w / w₀ ∈ slitPlane ∧ |(w / w₀).arg| < π - |(-w₀).arg|}
    have hw₀_U : w₀ ∈ U := self_mem_div_slitPlane_abs_arg_lt hw₀ (sub_pos.2 hα_lt)
    let h : ℂ → ℂ := holomorphicPowerBranch (p / 2) ((p / 2) * (-w₀).arg) w₀
    have hh_diff : DifferentiableOn ℂ h U :=
      (differentiableOn_holomorphicPowerBranch _ _).mono fun _ hw ↦ hw.1
    have heq_on : ∀ w ∈ U, (h w).re = minorantRadialSmall p w := by
      intro w hw
      have hw_ne : w ≠ 0 := fun h0 ↦ slitPlane_ne_zero hw.1 (by simp [h0])
      have hdiv_neg : (-w) / (-w₀) = w / w₀ := neg_div_neg_eq w w₀
      have harg_nw : (-w).arg = (-w₀).arg + (w / w₀).arg := by
        rw [← hdiv_neg]
        exact arg_eq_add_div_arg (neg_ne_zero.2 hw₀) (hdiv_neg.symm ▸ hw.1) (hdiv_neg.symm ▸ hw.2)
      rw [re_holomorphicPowerBranch _ _ hw₀ hw.1, minorantRadialSmall,
        ← abs_arg_neg_eq_pi_sub_abs_arg hw_ne, harg_nw]
      congr 1
      rcases le_or_gt 0 ((-w₀).arg + (w / w₀).arg) with hnonneg | hneg
      · rw [abs_of_nonneg hnonneg]; congr 1; ring
      · rw [abs_of_neg hneg, ← Real.cos_neg]; congr 1; ring
    exact ⟨h, U, isOpen_div_slitPlane_abs_arg_lt w₀ _, hw₀_U, hh_diff, heq_on w₀ hw₀_U,
      fun w hw ↦ (heq_on w hw).le⟩
  · have hw₀_arg : w₀.arg = 0 := by
      rw [mem_slitPlane_iff] at hnw₀
      push Not at hnw₀
      have hnonneg : 0 ≤ w₀.re := by simpa using hnw₀.1
      have him0 : w₀.im = 0 := by simpa using hnw₀.2
      exact arg_eq_zero_iff.2 ⟨(hnonneg.lt_of_ne' fun h0 ↦ hw₀ (Complex.ext h0 him0)).le, him0⟩
    let U : Set ℂ := {w : ℂ | w / w₀ ∈ slitPlane ∧ |(w / w₀).arg| < π / 2}
    have hw₀_U : w₀ ∈ U := self_mem_div_slitPlane_abs_arg_lt hw₀ Real.pi_div_two_pos
    let h : ℂ → ℂ := holomorphicPowerBranch (p / 2) (-(p * π / 2)) w₀
    refine ⟨h, U, isOpen_div_slitPlane_abs_arg_lt w₀ _, hw₀_U,
      (differentiableOn_holomorphicPowerBranch _ _).mono fun _ hw ↦ hw.1, ?_, fun w hw ↦ ?_⟩
    · rw [re_holomorphicPowerBranch _ _ hw₀ hw₀_U.1, div_self hw₀, arg_one, mul_zero, add_zero,
        Real.cos_neg, minorantRadialSmall, hw₀_arg, abs_zero, sub_zero]
    · have harg_w : w.arg = (w / w₀).arg := by
        have h := arg_eq_add_div_arg hw₀ hw.1
          (by rw [hw₀_arg, abs_zero]; linarith [hw.2, Real.pi_pos])
        rwa [hw₀_arg, zero_add] at h
      rw [re_holomorphicPowerBranch _ _ hw₀ hw.1, minorantRadialSmall, harg_w]
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (norm_nonneg w) _)
      let δ : ℝ := (w / w₀).arg
      change Real.cos (-(p * π / 2) + p / 2 * δ) ≤ Real.cos (p * (π - |δ|) / 2)
      rcases le_or_gt 0 δ with hδ | hδ
      · rw [abs_of_nonneg hδ, ← Real.cos_neg (-(p * π / 2) + p / 2 * δ)]
        exact le_of_eq (by congr 1; ring)
      · rw [abs_of_neg hδ]
        have hlhs : Real.cos (-(p * π / 2) + p / 2 * δ) =
            Real.cos (p * π / 2) * Real.cos (p * (-δ) / 2) -
              Real.sin (p * π / 2) * Real.sin (p * (-δ) / 2) := by
          rw [← Real.cos_neg (-(p * π / 2) + p / 2 * δ),
            show -(-(p * π / 2) + p / 2 * δ) = p * π / 2 + p * (-δ) / 2 by ring, Real.cos_add]
        have hrhs : Real.cos (p * (π - -δ) / 2) =
            Real.cos (p * π / 2) * Real.cos (p * (-δ) / 2) +
              Real.sin (p * π / 2) * Real.sin (p * (-δ) / 2) := by
          rw [show p * (π - -δ) / 2 = p * π / 2 - p * (-δ) / 2 by ring, Real.cos_sub]
        have hsin1 : 0 ≤ Real.sin (p * π / 2) :=
          Real.sin_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
        have hδ_lt : -δ < π / 2 := by have := (abs_lt.1 hw.2).1; dsimp [δ]; linarith
        have hsin2 : 0 ≤ Real.sin (p * (-δ) / 2) :=
          Real.sin_nonneg_of_mem_Icc ⟨by nlinarith, by nlinarith [Real.pi_pos]⟩
        rw [hlhs, hrhs]; nlinarith [mul_nonneg hsin1 hsin2]

private lemma kalajAngularProfile_arg_of_two_lt {p : ℝ} (hp : 2 < p) (w : ℂ) :
    kalajAngularProfile p w.arg =
      if |w.arg| ≤ 2 * π / p then -Real.cos (p * w.arg / 2)
      else max |Real.cos (p * w.arg / 2)| |Real.cos (p * (2 * π - |w.arg|) / 2)| := by
  have hp_pos : 0 < p := by linarith
  have hdiv_lt : 2 * π / p < π := (div_lt_iff₀ hp_pos).2 (by nlinarith [Real.pi_pos])
  have hnot_hi : ¬ 2 * π - 2 * π / p ≤ |w.arg| := by linarith [abs_arg_le_pi w]
  unfold kalajAngularProfile
  by_cases hlo : |w.arg| ≤ 2 * π / p
  · rw [ite_eq_left hlo, ite_eq_left hlo]
  · rw [ite_eq_right hlo, ite_eq_right hlo, ite_eq_right hnot_hi]

private lemma neg_cos_le_kalajAngularProfile_arg {p : ℝ} (hp : 2 < p) (w : ℂ) :
    -Real.cos (p * w.arg / 2) ≤ kalajAngularProfile p w.arg := by
  rw [kalajAngularProfile_arg_of_two_lt hp w]
  split_ifs
  · exact le_rfl
  · exact (neg_le_abs _).trans (le_max_left _ _)

private lemma support_minorantRadialLarge_of_le {p : ℝ} (hp : 2 < p) {w₀ : ℂ} (hw₀ : w₀ ≠ 0)
    (hle : |w₀.arg| ≤ 2 * π / p) :
    ∃ (h : ℂ → ℂ) (U : Set ℂ), IsOpen U ∧ w₀ ∈ U ∧ DifferentiableOn ℂ h U ∧
      (h w₀).re = minorantRadialLarge p w₀ ∧ ∀ w ∈ U, (h w).re ≤ minorantRadialLarge p w := by
  have hdiv_lt_pi : 2 * π / p < π := (div_lt_iff₀ (by linarith)).2 (by nlinarith [Real.pi_pos])
  have hw₀_slit : w₀ ∈ slitPlane :=
    mem_slitPlane_iff_arg.2 ⟨fun hpi ↦ (hle.trans_lt hdiv_lt_pi).ne
      (by rw [hpi, abs_of_pos Real.pi_pos]), hw₀⟩
  let U : Set ℂ := {w : ℂ | w / w₀ ∈ slitPlane ∧ |(w / w₀).arg| < π - |w₀.arg|}
  have hw₀_U : w₀ ∈ U := self_mem_div_slitPlane_abs_arg_lt hw₀
    (sub_pos.2 (abs_arg_lt_pi_of_mem_slitPlane hw₀_slit))
  let h : ℂ → ℂ := holomorphicPowerBranch (p / 2) (π + (p / 2) * w₀.arg) w₀
  have hre_on : ∀ w ∈ U, (h w).re = ‖w‖ ^ (p / 2) * (-Real.cos (p * w.arg / 2)) := fun w hw ↦ by
    rw [re_holomorphicPowerBranch _ _ hw₀ hw.1, arg_eq_add_div_arg hw₀ hw.1 hw.2,
      show π + p / 2 * w₀.arg + p / 2 * (w / w₀).arg =
        p * (w₀.arg + (w / w₀).arg) / 2 + π by ring, Real.cos_add_pi]
  refine ⟨h, U, isOpen_div_slitPlane_abs_arg_lt w₀ _, hw₀_U,
    (differentiableOn_holomorphicPowerBranch _ _).mono fun _ hw ↦ hw.1, ?_, fun w hw ↦ ?_⟩
  · rw [hre_on w₀ hw₀_U, minorantRadialLarge, kalajAngularProfile_arg_of_two_lt hp w₀,
      ite_eq_left hle]
  · rw [hre_on w hw, minorantRadialLarge]
    exact mul_le_mul_of_nonneg_left (neg_cos_le_kalajAngularProfile_arg hp w)
      (Real.rpow_nonneg (norm_nonneg w) _)

private lemma support_minorantRadialLarge_of_slitPlane {p : ℝ} (hp : 2 < p) {w₀ : ℂ}
    (hw₀ : w₀ ≠ 0) (hle : 2 * π / p < |w₀.arg|) (hw₀_slit : w₀ ∈ slitPlane) :
    ∃ (h : ℂ → ℂ) (U : Set ℂ), IsOpen U ∧ w₀ ∈ U ∧ DifferentiableOn ℂ h U ∧
      (h w₀).re = minorantRadialLarge p w₀ ∧ ∀ w ∈ U, (h w).re ≤ minorantRadialLarge p w := by
  let rad : ℝ := min (π - |w₀.arg|) (|w₀.arg| - 2 * π / p)
  have hrad_pos : 0 < rad :=
    lt_min (sub_pos.2 (abs_arg_lt_pi_of_mem_slitPlane hw₀_slit)) (sub_pos.2 hle)
  let sgn : ℝ := if 0 ≤ w₀.arg then 1 else -1
  have hsgn_sq : sgn * sgn = 1 := by dsimp [sgn]; split_ifs <;> norm_num
  refine exists_support_of_eq_abs_cos_max hw₀ hrad_pos (p / 2)
    (sgn * ((p / 2) * |w₀.arg|)) (-sgn * ((p / 2) * (2 * π - |w₀.arg|)))
    fun w hw_slit hw_rad ↦ ?_
  have hδ_lt_pi : |(w / w₀).arg| < π - |w₀.arg| := hw_rad.trans_le (min_le_left _ _)
  have hδ_lt_gap : |(w / w₀).arg| < |w₀.arg| - 2 * π / p := hw_rad.trans_le (min_le_right _ _)
  have harg_w : w.arg = w₀.arg + (w / w₀).arg := arg_eq_add_div_arg hw₀ hw_slit hδ_lt_pi
  have habs_w_gt : 2 * π / p < |w.arg| := by
    have htri : |w₀.arg| - |(w / w₀).arg| ≤ |w₀.arg + (w / w₀).arg| := by
      simpa [sub_neg_eq_add] using abs_sub_abs_le_abs_sub w₀.arg (-(w / w₀).arg)
    rw [harg_w]; linarith
  have habs_aff : |w.arg| = |w₀.arg| + sgn * (w / w₀).arg := by
    rw [harg_w]
    have hpos_div : 0 < 2 * π / p := div_pos Real.two_pi_pos (by linarith)
    rcases le_or_gt 0 w₀.arg with hnonneg | hneg
    · have hw0_abs : |w₀.arg| = w₀.arg := abs_of_nonneg hnonneg
      have hsum_pos : 0 < w₀.arg + (w / w₀).arg := by linarith [(abs_lt.1 hδ_lt_gap).1]
      simp [sgn, hnonneg, abs_of_pos hsum_pos, hw0_abs]
    · have hw0_abs : |w₀.arg| = -w₀.arg := abs_of_neg hneg
      have hsum_neg : w₀.arg + (w / w₀).arg < 0 := by linarith [(abs_lt.1 hδ_lt_gap).2]
      simp [sgn, hneg.not_ge, abs_of_neg hsum_neg, hw0_abs]; ring
  have hcos_sgn : ∀ x : ℝ, Real.cos (sgn * x) = Real.cos x ∧ Real.cos ((-sgn) * x) = Real.cos x :=
    fun x ↦ by dsimp [sgn]; split_ifs <;> simp
  have hcos1 : Real.cos (sgn * ((p / 2) * |w₀.arg|) + (p / 2) * (w / w₀).arg) =
      Real.cos (p * w.arg / 2) := by
    rw [← (hcos_sgn _).1, show sgn * (sgn * (p / 2 * |w₀.arg|) + p / 2 * (w / w₀).arg) =
      (sgn * sgn) * (p / 2 * |w₀.arg|) + sgn * (p / 2 * (w / w₀).arg) by ring, hsgn_sq,
      show 1 * (p / 2 * |w₀.arg|) + sgn * (p / 2 * (w / w₀).arg) =
        p * (|w₀.arg| + sgn * (w / w₀).arg) / 2 by ring, ← habs_aff]
    rcases le_or_gt 0 w.arg with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h, mul_neg, neg_div, Real.cos_neg]
  have hcos3 : Real.cos (-sgn * ((p / 2) * (2 * π - |w₀.arg|)) + (p / 2) * (w / w₀).arg) =
      Real.cos (p * (2 * π - |w.arg|) / 2) := by
    rw [← (hcos_sgn _).2,
      show -sgn * (-sgn * (p / 2 * (2 * π - |w₀.arg|)) + p / 2 * (w / w₀).arg) =
        (sgn * sgn) * (p / 2 * (2 * π - |w₀.arg|)) - sgn * (p / 2 * (w / w₀).arg) by ring,
      hsgn_sq, habs_aff]
    congr 1; ring
  rw [minorantRadialLarge, kalajAngularProfile_arg_of_two_lt hp w, ite_eq_right habs_w_gt.not_ge,
    hcos1, hcos3]

private lemma support_minorantRadialLarge_of_not_slitPlane {p : ℝ} (hp : 2 < p) {w₀ : ℂ}
    (hw₀ : w₀ ≠ 0) (hw₀_not : w₀ ∉ slitPlane) :
    ∃ (h : ℂ → ℂ) (U : Set ℂ), IsOpen U ∧ w₀ ∈ U ∧ DifferentiableOn ℂ h U ∧
      (h w₀).re = minorantRadialLarge p w₀ ∧ ∀ w ∈ U, (h w).re ≤ minorantRadialLarge p w := by
  have hdiv_lt_pi : 2 * π / p < π := (div_lt_iff₀ (by linarith)).2 (by nlinarith [Real.pi_pos])
  have hnw₀_arg : (-w₀).arg = 0 := by
    rw [mem_slitPlane_iff_arg] at hw₀_not; push Not at hw₀_not
    have hw₀_pi : w₀.arg = π := by by_contra hne; exact hw₀ (hw₀_not hne)
    obtain ⟨hre, him⟩ := arg_eq_pi_iff.1 hw₀_pi
    exact arg_eq_zero_iff.2 ⟨by simp [hre.le], by simp [him]⟩
  let rad : ℝ := min (π / 2) (π - 2 * π / p)
  have hrad_pos : 0 < rad := lt_min Real.pi_div_two_pos (sub_pos.2 hdiv_lt_pi)
  refine exists_support_of_eq_abs_cos_max hw₀ hrad_pos (p / 2) (-(p * π / 2)) (p * π / 2)
    fun w hw_slit hw_rad ↦ ?_
  have hw_ne : w ≠ 0 := fun h0 ↦ slitPlane_ne_zero hw_slit (by simp [h0])
  have hδ_lt_half : |(w / w₀).arg| < π / 2 := hw_rad.trans_le (min_le_left _ _)
  have hδ_lt_gap : |(w / w₀).arg| < π - 2 * π / p := hw_rad.trans_le (min_le_right _ _)
  have hdiv_neg : (-w) / (-w₀) = w / w₀ := neg_div_neg_eq w w₀
  have harg_nw : (-w).arg = (w / w₀).arg := by
    have h := arg_eq_add_div_arg (neg_ne_zero.2 hw₀) (hdiv_neg.symm ▸ hw_slit)
      (by rw [hdiv_neg, hnw₀_arg, abs_zero]; linarith [Real.pi_pos])
    rwa [hnw₀_arg, zero_add, hdiv_neg] at h
  have habs_w : |w.arg| = π - |(w / w₀).arg| := by
    have h := abs_arg_neg_eq_pi_sub_abs_arg hw_ne
    rw [harg_nw] at h; linarith
  have habs_w_gt : 2 * π / p < |w.arg| := by linarith
  let δ : ℝ := (w / w₀).arg
  have hc1 : Real.cos (-(p * π / 2) + p / 2 * δ) = Real.cos (p * (π - δ) / 2) := by
    rw [← Real.cos_neg (-(p * π / 2) + p / 2 * δ)]; congr 1; ring
  have hc3 : Real.cos (p * π / 2 + p / 2 * δ) = Real.cos (p * (π + δ) / 2) := by congr 1; ring
  have hcos_abs : |Real.cos (p * w.arg / 2)| = |Real.cos (p * |w.arg| / 2)| := by
    rcases le_or_gt 0 w.arg with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h, mul_neg, neg_div, Real.cos_neg]
  rw [minorantRadialLarge, kalajAngularProfile_arg_of_two_lt hp w, ite_eq_right habs_w_gt.not_ge,
    hcos_abs, habs_w, show 2 * π - (π - |δ|) = π + |δ| by ring, hc1, hc3]
  congr 1
  rcases le_or_gt 0 δ with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg h, show π - -δ = π + δ by ring, show π + -δ = π - δ by ring, max_comm]

private lemma exists_holomorphic_support_minorantRadialLarge {p : ℝ} (hp : 2 < p)
    {w₀ : ℂ} (hw₀ : w₀ ≠ 0) :
    ∃ (h : ℂ → ℂ) (U : Set ℂ), IsOpen U ∧ w₀ ∈ U ∧ DifferentiableOn ℂ h U ∧
      (h w₀).re = minorantRadialLarge p w₀ ∧ ∀ w ∈ U, (h w).re ≤ minorantRadialLarge p w := by
  by_cases hle : |w₀.arg| ≤ 2 * π / p
  · exact support_minorantRadialLarge_of_le hp hw₀ hle
  · by_cases hw₀_slit : w₀ ∈ slitPlane
    · exact support_minorantRadialLarge_of_slitPlane hp hw₀ (lt_of_not_ge hle) hw₀_slit
    · exact support_minorantRadialLarge_of_not_slitPlane hp hw₀ hw₀_slit

private lemma local_submean_of_holomorphic_support {ψ : ℂ → ℝ} (hψ_cont : Continuous ψ)
    {F : ℂ → ℂ} (hF : Differentiable ℂ F) {z₀ : ℂ}
    (hsupp : ∃ (h : ℂ → ℂ) (U : Set ℂ), IsOpen U ∧ F z₀ ∈ U ∧ DifferentiableOn ℂ h U ∧
      (h (F z₀)).re = ψ (F z₀) ∧ ∀ w ∈ U, (h w).re ≤ ψ w) :
    ∃ δ > 0, ∀ r ∈ Ioo 0 δ, ψ (F z₀) ≤ Real.circleAverage (fun z ↦ ψ (F z)) z₀ r := by
  obtain ⟨h, U, hU_open, hFz₀_U, hh_diff, hh_eq, hh_le⟩ := hsupp
  obtain ⟨δ, hδ_pos, hball_sub⟩ := Metric.isOpen_iff.1 (hU_open.preimage hF.continuous) z₀ hFz₀_U
  refine ⟨δ, hδ_pos, fun r hr ↦ ?_⟩
  have hcb_sub : closedBall z₀ |r| ⊆ F ⁻¹' U := fun z hz ↦
    hball_sub (closedBall_subset_ball hr.2 (abs_of_pos hr.1 ▸ hz))
  have hcomp_diff : DifferentiableOn ℂ (h ∘ F) (closedBall z₀ |r|) :=
    (hh_diff.comp hF.differentiableOn (mapsTo_preimage F U)).mono hcb_sub
  have hcomp_dc : DiffContOnCl ℂ (h ∘ F) (ball z₀ |r|) :=
    ⟨hcomp_diff.mono ball_subset_closedBall,
      hcomp_diff.continuousOn.mono closure_ball_subset_closedBall⟩
  have hcomp_int : CircleIntegrable (h ∘ F) z₀ r :=
    (hcomp_diff.continuousOn.mono sphere_subset_closedBall).circleIntegrable'
  have hre_int : CircleIntegrable (fun z ↦ (h (F z)).re) z₀ r :=
    ((continuous_re.comp_continuousOn hcomp_diff.continuousOn).mono
      sphere_subset_closedBall).circleIntegrable'
  have hψ_int : CircleIntegrable (fun z ↦ ψ (F z)) z₀ r :=
    (hψ_cont.comp hF.continuous).continuousOn.circleIntegrable'
  have havg_re : Real.circleAverage (fun z ↦ (h (F z)).re) z₀ r = (h (F z₀)).re := by
    change Real.circleAverage (reCLM ∘ (h ∘ F)) z₀ r = _
    rw [reCLM.circleAverage_comp_comm hcomp_int, hcomp_dc.circleAverage, Function.comp_apply,
      reCLM_apply]
  rw [← hh_eq, ← havg_re]
  exact Real.circleAverage_mono hre_int hψ_int fun z hz ↦
    hh_le (F z) (hcb_sub (sphere_subset_closedBall hz))

private lemma periodic_integral_nat_mul {g : ℝ → ℝ} (hg_cont : Continuous g)
    (hg_per : Function.Periodic g (2 * π)) (m : ℕ) :
    (∫ u in (0 : ℝ)..((m : ℝ) * (2 * π)), g u) = (m : ℝ) * ∫ u in (0 : ℝ)..(2 * π), g u := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable 0 ((k : ℝ) * (2 * π)))
      (hg_cont.intervalIntegrable ((k : ℝ) * (2 * π)) (((k + 1 : ℕ) : ℝ) * (2 * π))), ih]
    have hper_eq : (∫ u in ((k : ℝ) * (2 * π))..(((k + 1 : ℕ) : ℝ) * (2 * π)), g u) =
        ∫ u in (0 : ℝ)..(2 * π), g u := by
      rw [show ((k + 1 : ℕ) : ℝ) * (2 * π) = (k : ℝ) * (2 * π) + 2 * π by push_cast; ring]
      simpa using hg_per.intervalIntegral_add_eq ((k : ℝ) * (2 * π)) 0
    rw [hper_eq]; push_cast; ring

private lemma circleAverage_pow_mul_const {ψ : ℂ → ℝ} (hψ_cont : Continuous ψ) {q : ℝ}
    (hψ_hom : ∀ {r : ℝ}, 0 ≤ r → ∀ u : ℂ, ψ ((r : ℂ) * u) = r ^ q * ψ u)
    {m : ℕ} (hm : 1 ≤ m) (c₀ : ℂ) :
    Real.circleAverage (fun ζ ↦ ψ (ζ ^ m * c₀)) 0 1 =
      ‖c₀‖ ^ q * Real.circleAverage ψ 0 1 := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.one_le_iff_ne_zero.1 hm)
  have hpoint : ∀ θ : ℝ, ψ ((circleMap 0 1 θ) ^ m * c₀) =
      ‖c₀‖ ^ q * ψ (circleMap 0 1 ((m : ℝ) * θ + c₀.arg)) := fun θ ↦ by
    have hpow : (circleMap 0 1 θ) ^ m * c₀ =
        (‖c₀‖ : ℂ) * circleMap 0 1 ((m : ℝ) * θ + c₀.arg) := by
      calc (circleMap 0 1 θ) ^ m * c₀
          = (exp ((θ : ℝ) * I)) ^ m * ((‖c₀‖ : ℂ) * exp ((c₀.arg : ℝ) * I)) := by
            simp [circleMap, norm_mul_exp_arg_mul_I]
        _ = (‖c₀‖ : ℂ) * (exp ((m : ℂ) * ((θ : ℝ) * I)) * exp ((c₀.arg : ℝ) * I)) := by
            rw [← exp_nat_mul]; ring
        _ = (‖c₀‖ : ℂ) * exp (((m : ℝ) * θ + c₀.arg : ℝ) * I) := by
            rw [← exp_add]; congr 2; push_cast; ring
        _ = (‖c₀‖ : ℂ) * circleMap 0 1 ((m : ℝ) * θ + c₀.arg) := by simp [circleMap]
    rw [hpow, hψ_hom (norm_nonneg c₀)]
  let g : ℝ → ℝ := fun u ↦ ψ (circleMap 0 1 (u + c₀.arg))
  have hg_cont : Continuous g := by fun_prop
  have hg_per : Function.Periodic g (2 * π) := fun u ↦ by
    simp only [g, show u + 2 * π + c₀.arg = (u + c₀.arg) + 2 * π by ring,
      periodic_circleMap 0 1 (u + c₀.arg)]
  have hint_eq : (∫ θ in (0 : ℝ)..(2 * π), g ((m : ℝ) * θ)) = ∫ u in (0 : ℝ)..(2 * π), g u := by
    rw [intervalIntegral.integral_comp_mul_left g hm_ne, mul_zero,
      periodic_integral_nat_mul hg_cont hg_per m, smul_eq_mul, inv_mul_cancel_left₀ hm_ne]
  rw [Real.circleAverage_def, smul_eq_mul]
  simp_rw [hpoint, intervalIntegral.integral_const_mul]
  change (2 * π)⁻¹ * (‖c₀‖ ^ q * ∫ θ in (0 : ℝ)..(2 * π), g ((m : ℝ) * θ)) = _
  rw [hint_eq, ← mul_assoc, mul_comm (2 * π)⁻¹ (‖c₀‖ ^ q), mul_assoc]
  congr 1
  rw [Real.circleAverage_eq_integral_add c₀.arg, smul_eq_mul]

private lemma local_submean_at_zero_of_circleAverage_pos {ψ : ℂ → ℝ} (hψ_cont : Continuous ψ)
    (hψ0 : ψ 0 = 0) {q : ℝ}
    (hψ_hom : ∀ {r : ℝ}, 0 ≤ r → ∀ u : ℂ, ψ ((r : ℂ) * u) = r ^ q * ψ u)
    (hψ_avg : 0 < Real.circleAverage ψ 0 1) {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    {z₀ : ℂ} (hFz₀ : F z₀ = 0) :
    ∃ δ > 0, ∀ r ∈ Ioo 0 δ, ψ (F z₀) ≤ Real.circleAverage (fun z ↦ ψ (F z)) z₀ r := by
  rw [hFz₀, hψ0]
  have hF_an : AnalyticAt ℂ F z₀ := hF.analyticAt z₀
  have hF_cont : Continuous F := hF.continuous
  by_cases htop : analyticOrderAt F z₀ = ⊤
  · obtain ⟨δ, hδ_pos, hzero⟩ := Metric.eventually_nhds_iff.1 (analyticOrderAt_eq_top.1 htop)
    refine ⟨δ, hδ_pos, fun r hr ↦ ?_⟩
    refine le_of_eq (Real.circleAverage_const_on_circle (a := (0 : ℝ)) fun z hz ↦ ?_).symm
    rw [abs_of_pos hr.1] at hz
    rw [hzero (mem_sphere.1 hz ▸ hr.2), hψ0]
  · let m : ℕ := analyticOrderNatAt F z₀
    have hm_pos : 1 ≤ m := by
      have hne0 : analyticOrderAt F z₀ ≠ 0 := (hF_an.analyticOrderAt_ne_zero).2 hFz₀
      have hcast : (m : ℕ∞) = analyticOrderAt F z₀ := Nat.cast_analyticOrderNatAt htop
      exact Nat.one_le_iff_ne_zero.2 fun hm0 ↦ hne0 (by simpa [hm0] using hcast.symm)
    obtain ⟨g, hg_an, hg0_ne, hFg⟩ := (hF_an.analyticOrderAt_ne_top).1 htop
    let c₀ : ℂ := g z₀
    let I₀ : ℝ := ‖c₀‖ ^ q * Real.circleAverage ψ 0 1
    have hI₀_pos : 0 < I₀ := mul_pos (Real.rpow_pos_of_pos (norm_pos_iff.2 hg0_ne) q) hψ_avg
    have hK_uc : UniformContinuousOn ψ (closedBall (0 : ℂ) (‖c₀‖ + 1)) :=
      (isCompact_closedBall (0 : ℂ) (‖c₀‖ + 1)).uniformContinuousOn_of_continuous
        hψ_cont.continuousOn
    obtain ⟨η₁, hη₁_pos, hη₁⟩ := Metric.uniformContinuousOn_iff.1 hK_uc (I₀ / 2) (half_pos hI₀_pos)
    let η : ℝ := min (η₁ / 2) 1
    have hev : ∀ᶠ z in 𝓝 z₀, F z = (z - z₀) ^ m * g z ∧ ‖g z - c₀‖ < η := by
      have hg_near : ∀ᶠ z in 𝓝 z₀, dist (g z) c₀ < η :=
        Metric.tendsto_nhds.1 hg_an.continuousAt.tendsto η (lt_min (half_pos hη₁_pos) zero_lt_one)
      filter_upwards [hFg, hg_near] with z hz₁ hz₂ using ⟨hz₁, dist_eq_norm (g z) c₀ ▸ hz₂⟩
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.1 hev
    refine ⟨δ, hδ_pos, fun r hr ↦ ?_⟩
    rw [Real.circleAverage_eq_circleAverage_zero_one]
    let lowerFn : ℂ → ℝ := fun ζ ↦ (r ^ m) ^ q * (ψ (ζ ^ m * c₀) - I₀ / 2)
    have hlow_int : CircleIntegrable lowerFn 0 1 := ContinuousOn.circleIntegrable' (by fun_prop)
    have hhi_int : CircleIntegrable (fun ζ : ℂ ↦ ψ (F ((r : ℂ) * ζ + z₀))) 0 1 :=
      ContinuousOn.circleIntegrable' (by fun_prop)
    have hpoint : ∀ ζ ∈ sphere (0 : ℂ) |(1 : ℝ)|, lowerFn ζ ≤ ψ (F ((r : ℂ) * ζ + z₀)) := by
      intro ζ hζ
      have hζ_norm : ‖ζ‖ = 1 := by simpa using hζ
      have hdist : dist ((r : ℂ) * ζ + z₀) z₀ < δ := by
        rw [dist_eq_norm, add_sub_cancel_right, Complex.norm_mul, Complex.norm_of_nonneg hr.1.le,
          hζ_norm, mul_one]
        exact hr.2
      obtain ⟨hF_eq, hg_lt⟩ := hδ hdist
      have hψ_eq : ψ (F ((r : ℂ) * ζ + z₀)) =
          (r ^ m) ^ q * ψ (ζ ^ m * g ((r : ℂ) * ζ + z₀)) := by
        rw [hF_eq, add_sub_cancel_right,
          show ((r : ℂ) * ζ) ^ m * g ((r : ℂ) * ζ + z₀) =
            ((r ^ m : ℝ) : ℂ) * (ζ ^ m * g ((r : ℂ) * ζ + z₀)) by rw [mul_pow, ofReal_pow]; ring,
          hψ_hom (pow_nonneg hr.1.le m)]
      have hc_mem : ζ ^ m * c₀ ∈ closedBall (0 : ℂ) (‖c₀‖ + 1) := by
        rw [mem_closedBall_zero_iff, Complex.norm_mul, norm_pow, hζ_norm, one_pow, one_mul]
        linarith
      have hg_mem : ζ ^ m * g ((r : ℂ) * ζ + z₀) ∈ closedBall (0 : ℂ) (‖c₀‖ + 1) := by
        rw [mem_closedBall_zero_iff, Complex.norm_mul, norm_pow, hζ_norm, one_pow, one_mul]
        linarith [norm_le_insert' (g ((r : ℂ) * ζ + z₀)) c₀, min_le_right (η₁ / 2) 1]
      have huv_dist : dist (ζ ^ m * c₀) (ζ ^ m * g ((r : ℂ) * ζ + z₀)) < η₁ := by
        rw [dist_eq_norm, ← mul_sub, Complex.norm_mul, norm_pow, hζ_norm, one_pow, one_mul,
          norm_sub_rev]
        exact hg_lt.trans (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hη₁_pos))
      have hψ_diff : |ψ (ζ ^ m * c₀) - ψ (ζ ^ m * g ((r : ℂ) * ζ + z₀))| < I₀ / 2 := by
        simpa [Real.dist_eq] using hη₁ _ hc_mem _ hg_mem huv_dist
      rw [hψ_eq]
      exact mul_le_mul_of_nonneg_left (by linarith [(abs_lt.1 hψ_diff).2])
        (Real.rpow_nonneg (pow_nonneg hr.1.le m) q)
    have hlow_avg : 0 ≤ Real.circleAverage lowerFn 0 1 := by
      have hsmul : lowerFn = fun ζ ↦ (r ^ m) ^ q • (ψ (ζ ^ m * c₀) - I₀ / 2) := rfl
      have h1_int : CircleIntegrable (fun ζ : ℂ ↦ ψ (ζ ^ m * c₀)) 0 1 :=
        ContinuousOn.circleIntegrable' (by fun_prop)
      rw [hsmul, Real.circleAverage_fun_smul,
        Real.circleAverage_fun_sub (f₁ := fun ζ : ℂ ↦ ψ (ζ ^ m * c₀)) (f₂ := fun _ ↦ I₀ / 2)
          h1_int (circleIntegrable_const _ _ _),
        circleAverage_pow_mul_const hψ_cont hψ_hom hm_pos c₀, Real.circleAverage_const,
        smul_eq_mul]
      exact mul_nonneg (Real.rpow_nonneg (pow_nonneg hr.1.le m) q) (by dsimp [I₀]; linarith)
    exact hlow_avg.trans (Real.circleAverage_mono hlow_int hhi_int hpoint)

private lemma integral_cos_mul_sub_div_two {p c a b : ℝ} (hp : p ≠ 0) :
    (∫ x in a..b, Real.cos (p * (x - c) / 2)) =
      (2 / p) * Real.sin (p * (b - c) / 2) - (2 / p) * Real.sin (p * (a - c) / 2) := by
  let prim : ℝ → ℝ := fun x ↦ (2 / p) * Real.sin (p * (x - c) / 2)
  have hderiv : ∀ x ∈ uIcc a b, HasDerivAt prim (Real.cos (p * (x - c) / 2)) x := fun x _ ↦ by
    have hlin : HasDerivAt (fun y : ℝ ↦ p * (y - c) / 2) (p / 2) x := by
      simpa using (((hasDerivAt_id x).sub_const c).const_mul p).div_const 2
    have hmul := ((Real.hasDerivAt_sin (p * (x - c) / 2)).comp x hlin).const_mul (2 / p)
    have hval : (2 / p) * (Real.cos (p * (x - c) / 2) * (p / 2)) = Real.cos (p * (x - c) / 2) := by
      field_simp [hp]
    rwa [hval] at hmul
  have hf_cont : Continuous fun x : ℝ ↦ Real.cos (p * (x - c) / 2) := by fun_prop
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hf_cont.intervalIntegrable _ _)

private lemma circleAverage_minorantRadialSmall_pos {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2) :
    0 < Real.circleAverage (minorantRadialSmall p) 0 1 := by
  have hp_pos : 0 < p := by linarith
  have hcongr : ∀ θ ∈ uIcc (0 : ℝ) (2 * π),
      minorantRadialSmall p (circleMap 0 1 θ) = Real.cos (p * (θ - π) / 2) := by
    intro θ hθ
    rw [uIcc_of_le Real.two_pi_pos.le] at hθ
    rw [minorantRadialSmall, show ‖circleMap 0 1 θ‖ ^ (p / 2) = 1 by simp, one_mul]
    rcases eq_or_lt_of_le hθ.1 with rfl | hθ_gt0
    · rw [show circleMap 0 1 0 = 1 by simp [circleMap], arg_one, abs_zero, sub_zero, zero_sub,
        mul_neg, neg_div, Real.cos_neg]
    · rcases eq_or_lt_of_le hθ.2 with rfl | hθ_lt2pi
      · have hcm2pi : circleMap 0 1 (2 * π) = 1 := by
          rw [show (2 * π : ℝ) = 0 + 2 * π by ring, periodic_circleMap 0 1 0]; simp [circleMap]
        rw [hcm2pi, arg_one, abs_zero, sub_zero]; congr 1; ring
      · have hneg_cm : -circleMap 0 1 θ = exp ((θ - π : ℝ) * I) := by
          simp only [circleMap, zero_add, ofReal_one, one_mul]
          rw [ofReal_sub, sub_mul, exp_sub, exp_pi_mul_I, div_neg, div_one]
        have harg_neg : (-circleMap 0 1 θ).arg = θ - π := by
          rw [hneg_cm]; exact arg_exp_ofReal_mul_I_of_mem_Ioc ⟨by linarith, by linarith⟩
        rw [← abs_arg_neg_eq_pi_sub_abs_arg (circleMap_ne_center one_ne_zero), harg_neg]
        rcases le_or_gt 0 (θ - π) with hnn | hng
        · rw [abs_of_nonneg hnn]
        · rw [abs_of_neg hng, mul_neg, neg_div, Real.cos_neg]
  have hint_val : (∫ θ in (0 : ℝ)..(2 * π), Real.cos (p * (θ - π) / 2)) =
      (4 / p) * Real.sin (p * π / 2) := by
    rw [integral_cos_mul_sub_div_two hp_pos.ne', show p * (2 * π - π) / 2 = p * π / 2 by ring,
      show p * (0 - π) / 2 = -(p * π / 2) by ring, Real.sin_neg]
    ring
  rw [Real.circleAverage_def, smul_eq_mul, intervalIntegral.integral_congr hcongr, hint_val]
  have hsin_pos : 0 < Real.sin (p * π / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  positivity

private lemma circleAverage_minorantRadialLarge_pos {p : ℝ} (hp : 2 < p) :
    0 < Real.circleAverage (minorantRadialLarge p) 0 1 := by
  have hp_pos : 0 < p := by linarith
  let a : ℝ := 2 * π / p
  have ha_pos : 0 < a := by positivity
  have ha_lt_pi : a < π := (div_lt_iff₀ hp_pos).2 (by nlinarith [Real.pi_pos])
  have hcongr : ∀ θ ∈ uIcc (0 : ℝ) (2 * π),
      minorantRadialLarge p (circleMap 0 1 (θ + -π)) = kalajAngularProfile p (θ - π) := by
    intro θ hθ
    rw [uIcc_of_le Real.two_pi_pos.le] at hθ
    rw [minorantRadialLarge, show ‖circleMap 0 1 (θ + -π)‖ ^ (p / 2) = 1 by simp, one_mul]
    rcases eq_or_lt_of_le hθ.1 with rfl | hθ_gt0
    · rw [show circleMap 0 1 (0 + -π) = -1 by simp [circleMap, exp_neg, exp_pi_mul_I],
        arg_neg_one, zero_sub, kalajAngularProfile_neg]
    · rw [show circleMap 0 1 (θ + -π) = exp ((θ - π : ℝ) * I) by simp [circleMap, sub_eq_add_neg],
        arg_exp_ofReal_mul_I_of_mem_Ioc ⟨by linarith, by linarith [hθ.2]⟩]
  have hprof_cont : Continuous (kalajAngularProfile p) := continuous_kalajAngularProfile hp.le
  have hmid_zero : (∫ t in (-a)..a, kalajAngularProfile p t) = 0 := by
    have hmid_eq : ∀ t ∈ uIcc (-a) a, kalajAngularProfile p t = -Real.cos (p * (t - 0) / 2) := by
      intro t ht
      rw [uIcc_of_le (by linarith : -a ≤ a)] at ht
      rw [sub_zero, kalajAngularProfile, ite_eq_left (abs_le.2 ht)]
    rw [intervalIntegral.integral_congr hmid_eq, intervalIntegral.integral_neg,
      integral_cos_mul_sub_div_two hp_pos.ne']
    dsimp [a]
    rw [sub_zero, sub_zero, show p * (2 * π / p) / 2 = π by field_simp [hp_pos.ne'],
      show p * -(2 * π / p) / 2 = -π by field_simp [hp_pos.ne'],
      Real.sin_pi, Real.sin_neg, Real.sin_pi]
    ring
  have hnonneg_tail : ∀ t : ℝ, a ≤ |t| → |t| ≤ π → 0 ≤ kalajAngularProfile p t := by
    intro t hlo hhi
    unfold kalajAngularProfile
    by_cases h1 : |t| ≤ a
    · rw [ite_eq_left h1, cos_mul_div_two_of_abs_eq hp_pos (le_antisymm h1 hlo)]; norm_num
    · rw [ite_eq_right h1, ite_eq_right (by linarith : ¬ 2 * π - a ≤ |t|)]
      exact (abs_nonneg _).trans (le_max_left _ _)
  have hleft_nn : 0 ≤ ∫ t in (-π)..(-a), kalajAngularProfile p t :=
    intervalIntegral.integral_nonneg (by linarith) fun t ht ↦
      hnonneg_tail t (by rw [abs_of_neg (by linarith [ht.2])]; linarith [ht.2])
        (by rw [abs_of_neg (by linarith [ht.2])]; linarith [ht.1])
  have hright_pos : 0 < ∫ t in a..π, kalajAngularProfile p t := by
    refine intervalIntegral.integral_pos ha_lt_pi hprof_cont.continuousOn
      (fun t ht ↦ hnonneg_tail t (by rw [abs_of_pos (ha_pos.trans ht.1)]; exact ht.1.le)
        (by rw [abs_of_pos (ha_pos.trans ht.1)]; exact ht.2)) ⟨a, left_mem_Icc.2 ha_lt_pi.le, ?_⟩
    have ha_abs : |a| ≤ a := by rw [abs_of_pos ha_pos]
    have hpa : p * a / 2 = π := by dsimp [a]; field_simp [hp_pos.ne']
    rw [kalajAngularProfile, ite_eq_left ha_abs, hpa, Real.cos_pi]; norm_num
  have htotal_pos : 0 < ∫ t in (-π)..π, kalajAngularProfile p t := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hprof_cont.intervalIntegrable (-π) (-a)) (hprof_cont.intervalIntegrable (-a) π),
      ← intervalIntegral.integral_add_adjacent_intervals
      (hprof_cont.intervalIntegrable (-a) a) (hprof_cont.intervalIntegrable a π),
      hmid_zero, zero_add]
    linarith
  rw [Real.circleAverage_eq_integral_add (-π), smul_eq_mul,
    intervalIntegral.integral_congr hcongr]
  have hsub_var : (∫ θ in (0 : ℝ)..(2 * π), kalajAngularProfile p (θ - π)) =
      ∫ t in (-π)..π, kalajAngularProfile p t := by
    simp [show 2 * π - π = π by ring]
  rw [hsub_var]
  exact mul_pos (inv_pos.2 Real.two_pi_pos) htotal_pos

private lemma minorantRadialSmall_two (u : ℂ) :
    minorantRadialSmall 2 u = -u.re := by
  have hcos : Real.cos |u.arg| = Real.cos u.arg := by
    rcases le_or_gt 0 u.arg with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h, Real.cos_neg]
  rw [minorantRadialSmall, div_self two_ne_zero, Real.rpow_one,
    mul_div_cancel_left₀ _ two_ne_zero, Real.cos_pi_sub, hcos, mul_neg, norm_mul_cos_arg]

private lemma le_circleAverage_minorantRadialSmall_comp {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    {F : ℂ → ℂ} (hF : Differentiable ℂ F) :
    minorantRadialSmall p (F 0) ≤ Real.circleAverage (fun ζ ↦ minorantRadialSmall p (F ζ)) 0 1 := by
  rcases eq_or_lt_of_le hp2 with rfl | hp2_lt
  · simp_rw [minorantRadialSmall_two]
    have hneg_diff : Differentiable ℂ (-F) := hF.neg
    have hneg_int : CircleIntegrable (-F) 0 1 :=
      hneg_diff.continuous.continuousOn.circleIntegrable'
    have heq : (fun ζ : ℂ ↦ -(F ζ).re) = reCLM ∘ (-F) := rfl
    rw [heq, reCLM.circleAverage_comp_comm hneg_int,
      hneg_diff.differentiableOn.diffContOnCl.circleAverage]
    rfl
  · have hp_pos : 0 < p := by linarith
    have hψ_cont : Continuous (minorantRadialSmall p) := continuous_minorantRadialSmall hp_pos
    refine le_circleAverage_zero_one_of_local_submean
      (hψ_cont.comp hF.continuous).continuousOn fun z₀ _ ↦ ?_
    rcases eq_or_ne (F z₀) 0 with hFz₀ | hFz₀
    · exact local_submean_at_zero_of_circleAverage_pos hψ_cont
        (minorantRadialSmall_zero hp_pos) (fun hr u ↦ minorantRadialSmall_real_mul hp_pos hr u)
        (circleAverage_minorantRadialSmall_pos hp1 hp2_lt) hF hFz₀
    · exact local_submean_of_holomorphic_support hψ_cont hF
        (exists_holomorphic_support_minorantRadialSmall hp1 hp2 hFz₀)

private lemma le_circleAverage_minorantRadialLarge_comp {p : ℝ} (hp : 2 < p)
    {F : ℂ → ℂ} (hF : Differentiable ℂ F) :
    minorantRadialLarge p (F 0) ≤ Real.circleAverage (fun ζ ↦ minorantRadialLarge p (F ζ)) 0 1 := by
  have hp_pos : 0 < p := by linarith
  have hψ_cont : Continuous (minorantRadialLarge p) := continuous_minorantRadialLarge hp.le
  refine le_circleAverage_zero_one_of_local_submean
    (hψ_cont.comp hF.continuous).continuousOn fun z₀ _ ↦ ?_
  rcases eq_or_ne (F z₀) 0 with hFz₀ | hFz₀
  · exact local_submean_at_zero_of_circleAverage_pos hψ_cont
      (minorantRadialLarge_zero hp_pos) (fun hr u ↦ minorantRadialLarge_real_mul hp_pos hr u)
      (circleAverage_minorantRadialLarge_pos hp) hF hFz₀
  · exact local_submean_of_holomorphic_support hψ_cont hF
      (exists_holomorphic_support_minorantRadialLarge hp hFz₀)

/-! ### Main plurisubharmonicity and analytic circle-average nonnegativity theorems -/

/-- For `1 < p ≤ 2`, the minorant `(z, w) ↦ (rieszMinorantSmall p z w : EReal)` is
plurisubharmonic on `ℂ × ℂ` (`Set.univ`). -/
theorem isPlurisubharmonicOn_rieszMinorantSmall {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) :
    IsPlurisubharmonicOn (fun zw : ℂ × ℂ ↦ (rieszMinorantSmall p zw.1 zw.2 : EReal)) Set.univ := by
  have hcont : ContinuousOn (fun zw : ℂ × ℂ ↦ rieszMinorantSmall p zw.1 zw.2) Set.univ :=
    (continuous_rieszMinorantSmall (zero_lt_one.trans hp1)).continuousOn
  rw [isPlurisubharmonicOn_coe_iff hcont]
  intro zw _ v _
  let F : ℂ → ℂ := fun ζ ↦ (zw.1 + ζ * v.1) * (zw.2 + ζ * v.2)
  have hF : Differentiable ℂ F := by fun_prop
  have h0 : rieszMinorantSmall p zw.1 zw.2 = minorantRadialSmall p (F 0) := by
    dsimp only [F]; simp only [zero_mul, add_zero]
    exact rieszMinorantSmall_eq_mul_arg p zw.1 zw.2
  have hfn : (fun ζ : ℂ ↦ rieszMinorantSmall p (zw + ζ • v).1 (zw + ζ • v).2) =
      fun ζ : ℂ ↦ minorantRadialSmall p (F ζ) :=
    funext fun ζ ↦ rieszMinorantSmall_eq_mul_arg p (zw.1 + ζ * v.1) (zw.2 + ζ * v.2)
  rw [h0, hfn]
  exact le_circleAverage_minorantRadialSmall_comp hp1 hp2 hF

/-- For `2 < p`, the minorant `(z, w) ↦ (rieszMinorantLarge p z w : EReal)` is plurisubharmonic on
`ℂ × ℂ` (`Set.univ`). -/
theorem isPlurisubharmonicOn_rieszMinorantLarge {p : ℝ} (hp : 2 < p) :
    IsPlurisubharmonicOn (fun zw : ℂ × ℂ ↦ (rieszMinorantLarge p zw.1 zw.2 : EReal)) Set.univ := by
  have hcont : ContinuousOn (fun zw : ℂ × ℂ ↦ rieszMinorantLarge p zw.1 zw.2) Set.univ :=
    (continuous_rieszMinorantLarge hp.le).continuousOn
  rw [isPlurisubharmonicOn_coe_iff hcont]
  intro zw _ v _
  let F : ℂ → ℂ := fun ζ ↦ (zw.1 + ζ * v.1) * (zw.2 + ζ * v.2)
  have hF : Differentiable ℂ F := by fun_prop
  have h0 : rieszMinorantLarge p zw.1 zw.2 = minorantRadialLarge p (F 0) := by
    dsimp only [F]; simp only [zero_mul, add_zero]
    exact rieszMinorantLarge_eq_mul_arg hp.le zw.1 zw.2
  have hfn : (fun ζ : ℂ ↦ rieszMinorantLarge p (zw + ζ • v).1 (zw + ζ • v).2) =
      fun ζ : ℂ ↦ minorantRadialLarge p (F ζ) :=
    funext fun ζ ↦ rieszMinorantLarge_eq_mul_arg hp.le (zw.1 + ζ * v.1) (zw.2 + ζ * v.2)
  rw [h0, hfn]
  exact le_circleAverage_minorantRadialLarge_comp hp hF

/-- For `1 < p ≤ 2` and entire functions `G, H : ℂ → ℂ` with `H 0 = 0`, the unit-circle average of
`ζ ↦ rieszMinorantSmall p (G ζ) (H ζ)` is nonnegative. -/
theorem circleAverage_rieszMinorantSmall_comp_nonneg {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    {G H : ℂ → ℂ} (hG : Differentiable ℂ G) (hH : Differentiable ℂ H) (hH0 : H 0 = 0) :
    0 ≤ Real.circleAverage (fun ζ ↦ rieszMinorantSmall p (G ζ) (H ζ)) 0 1 := by
  have hF : Differentiable ℂ (fun ζ ↦ G ζ * H ζ) := hG.mul hH
  have h0 : minorantRadialSmall p (G 0 * H 0) = 0 := by
    rw [hH0, mul_zero, minorantRadialSmall_zero (zero_lt_one.trans hp1)]
  have hfn : (fun ζ : ℂ ↦ rieszMinorantSmall p (G ζ) (H ζ)) =
      fun ζ : ℂ ↦ minorantRadialSmall p (G ζ * H ζ) :=
    funext fun ζ ↦ rieszMinorantSmall_eq_mul_arg p (G ζ) (H ζ)
  rw [hfn, ← h0]
  exact le_circleAverage_minorantRadialSmall_comp hp1 hp2 hF

/-- For `2 < p` and entire functions `G, H : ℂ → ℂ` with `H 0 = 0`, the unit-circle average of
`ζ ↦ rieszMinorantLarge p (G ζ) (H ζ)` is nonnegative. -/
theorem circleAverage_rieszMinorantLarge_comp_nonneg {p : ℝ} (hp : 2 < p)
    {G H : ℂ → ℂ} (hG : Differentiable ℂ G) (hH : Differentiable ℂ H) (hH0 : H 0 = 0) :
    0 ≤ Real.circleAverage (fun ζ ↦ rieszMinorantLarge p (G ζ) (H ζ)) 0 1 := by
  have hF : Differentiable ℂ (fun ζ ↦ G ζ * H ζ) := hG.mul hH
  have h0 : minorantRadialLarge p (G 0 * H 0) = 0 := by
    rw [hH0, mul_zero, minorantRadialLarge_zero (by linarith)]
  have hfn : (fun ζ : ℂ ↦ rieszMinorantLarge p (G ζ) (H ζ)) =
      fun ζ : ℂ ↦ minorantRadialLarge p (G ζ * H ζ) :=
    funext fun ζ ↦ rieszMinorantLarge_eq_mul_arg hp.le (G ζ) (H ζ)
  rw [hfn, ← h0]
  exact le_circleAverage_minorantRadialLarge_comp hp hF

end Papers.arxiv_2408_02453

