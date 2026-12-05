module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jakub Bielawski, Thiparat Chotibut,
   Fryderyk Falniowski, Michał Misiurewicz, Georgios Piliouras, "Interval maps mimicking circle
   rotations", arXiv:2411.01495, https://arxiv.org/abs/2411.01495. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Papers.arxiv_2411_01495.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Alternative Kernel Families (Remark 4.1)

This module formalizes the symmetric kernel criterion for membership in $\mathfrak{F}$ and the two
alternative kernel families of Remark 4.1 (`rotation-arXiv.tex:568`) in Bielawski, Chotibut,
Falniowski, Misiurewicz, and Piliouras, *Interval maps mimicking circle rotations*
(`arXiv:2411.01495`):
1. the arctangent kernel $g(x) = \frac{1}{2} + \frac{1}{\pi}\arctan(ax)$ for $a > \pi$, and
2. the Gaussian / error-function kernel $g(x) = \frac{1}{2} + \frac{1}{\sqrt{\pi}} \int_0^{ax}
   e^{-t^2}\,dt$ for $a > \sqrt{\pi}$.

## Main declarations

- `Papers.arxiv_2411_01495.unit_fraction_rotation_bounds`,
  `Papers.arxiv_2411_01495.of_symmetric_kernel_bounds`: reusable sufficient criteria for
  constructing members of $\mathfrak{F}$ from odd-half symmetric kernels.
- `Papers.arxiv_2411_01495.arctanKernel`, `Papers.arxiv_2411_01495.arctanCritPlus`,
  `Papers.arxiv_2411_01495.arctanCritMinus`,
  `Papers.arxiv_2411_01495.hasNegSchwarzianOn_intervalMap_arctanKernel`,
  `Papers.arxiv_2411_01495.exists_arctanKernel_isRotationMimickingMap`: Remark 4.1 arctangent
  family.
- `Papers.arxiv_2411_01495.erfKernel`, `Papers.arxiv_2411_01495.erfCritPlus`,
  `Papers.arxiv_2411_01495.erfCritMinus`,
  `Papers.arxiv_2411_01495.hasNegSchwarzianOn_intervalMap_erfKernel`,
  `Papers.arxiv_2411_01495.exists_erfKernel_isRotationMimickingMap`: Remark 4.1 Gaussian /
  error-function family.

## Source correspondence

- `rotation-arXiv.tex`, Remark 4.1 (lines 567–569):
  - Arctangent family: `Papers.arxiv_2411_01495.arctanKernel`,
    `Papers.arxiv_2411_01495.exists_arctanKernel_isRotationMimickingMap`
  - Gaussian / error-function family: `Papers.arxiv_2411_01495.erfKernel`,
    `Papers.arxiv_2411_01495.exists_erfKernel_isRotationMimickingMap`

## Formalization notes

None.
-/

public section

open Filter MeasureTheory Topology Set Dynamics

namespace Papers.arxiv_2411_01495

/-! ### 1. Reusable symmetric kernel membership criteria -/

/-- Basic lower bounds on $n$, $k/n$, and $1 - k/n$ for $0 < k < n$. -/
theorem unit_fraction_rotation_bounds {k n : ℕ} (hk : 0 < k) (hkn : k < n) :
    (2 : ℝ) ≤ (n : ℝ) ∧ (0 : ℝ) < (n : ℝ) ∧
      1 / (n : ℝ) ≤ (k : ℝ) / (n : ℝ) ∧ 1 / (n : ℝ) ≤ 1 - (k : ℝ) / (n : ℝ) := by
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 ≤ n by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hk1 : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hkn
  refine ⟨hn_ge2, hn_pos, div_le_div_of_nonneg_right (by exact_mod_cast hk) hn_pos.le, ?_⟩
  rw [one_sub_div hn_pos.ne', div_le_div_iff_of_pos_right hn_pos]
  linarith

/-- Sufficient criterion for an odd-half symmetric kernel $g$ with critical points $\pm y_+$ to
belong to $\mathfrak{F}$ for $b = k/n$. -/
theorem of_symmetric_kernel_bounds {k n : ℕ} {g : ℝ → ℝ} {yPlus τ : ℝ}
    (hk : 0 < k) (hkn : k < n) (hcop : Nat.Coprime k n)
    (hg_mem : ∀ x : ℝ, g x ∈ Set.Ioo 0 1)
    (hg_cd : ContDiff ℝ 3 g)
    (hnegS : HasNegSchwarzianOn (intervalMap ((k : ℝ) / (n : ℝ)) g) Set.univ)
    (hsym : ∀ x : ℝ, g (-x) + g x = 1)
    (hyp_pos : 0 < yPlus)
    (hyp_lt : yPlus < 1 / (8 * (n : ℝ)))
    (hd_minus : deriv g (-yPlus) = 1)
    (hd_plus : deriv g yPlus = 1)
    (hd_left : ∀ x < -yPlus, 0 < deriv g x ∧ deriv g x < 1)
    (hd_right : ∀ x > yPlus, 0 < deriv g x ∧ deriv g x < 1)
    (hd_mid : ∀ x ∈ Set.Ioo (-yPlus) yPlus, 1 < deriv g x)
    (h1g_low : τ < 1 - g yPlus)
    (hM_low : τ < 1 / (2 * (n : ℝ)) - (1 - g yPlus + yPlus))
    (hτ_pos : 0 < τ)
    (htail : ∀ x < -(1 / (2 * (n : ℝ))), g x < τ / (2 * (n : ℝ)))
    (hgb1 : g ((k : ℝ) / (n : ℝ) - 1) < (k : ℝ) / (n : ℝ))
    (hgb : (k : ℝ) / (n : ℝ) < g ((k : ℝ) / (n : ℝ))) :
    ∃ ε > 0, IsRotationMimickingMap k n g (-yPlus) yPlus ε := by
  obtain ⟨hn_ge2, hn_pos, hb_ge, h1b_ge⟩ := unit_fraction_rotation_bounds hk hkn
  set b : ℝ := (k : ℝ) / (n : ℝ)
  have hyp_lt_n : yPlus < 1 / (n : ℝ) :=
    lt_trans hyp_lt (one_div_lt_one_div_of_lt hn_pos (by linarith))
  set M := 1 / (2 * (n : ℝ)) - (1 - g yPlus + yPlus)
  set ε := min (1 - g yPlus) M / (2 * (n : ℝ))
  have hmin_gt : τ < min (1 - g yPlus) M := lt_min h1g_low hM_low
  have hε_pos : 0 < ε := div_pos (lt_trans hτ_pos hmin_gt) (by positivity)
  have hε_gt : τ / (2 * (n : ℝ)) < ε :=
    div_lt_div_of_pos_right hmin_gt (by positivity)
  have hc1 : ∀ x < -(1 / (2 * (n : ℝ))), g x < ε :=
    fun x hx ↦ lt_trans (htail x hx) hε_gt
  have hc3_1 : ((n : ℝ) - 1) * ε < 1 - g yPlus := by
    have h1 : ((n : ℝ) - 1) * ε < (n : ℝ) * ε := mul_lt_mul_of_pos_right (by linarith) hε_pos
    have h2 : (n : ℝ) * ε = min (1 - g yPlus) M / 2 := by dsimp [ε]; field_simp
    have hmin_pos : 0 < min (1 - g yPlus) M := lt_trans hτ_pos hmin_gt
    linarith [min_le_left (1 - g yPlus) M]
  have hc3_2 : ((n : ℝ) - 1) * ε < 1 / (2 * (n : ℝ)) - (1 - g yPlus + yPlus) := by
    have h1 : ((n : ℝ) - 1) * ε < (n : ℝ) * ε := mul_lt_mul_of_pos_right (by linarith) hε_pos
    have h2 : (n : ℝ) * ε = min (1 - g yPlus) M / 2 := by dsimp [ε]; field_simp
    have hmin_pos : 0 < min (1 - g yPlus) M := lt_trans hτ_pos hmin_gt
    change ((n : ℝ) - 1) * ε < M
    linarith [min_le_right (1 - g yPlus) M]
  have hsym_props := symmetric_reflection_properties (n := n) (ε := ε) hsym
    ((hg_cd.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)).differentiable (by norm_num))
    hyp_pos hd_plus (fun x hx ↦ (hd_left x hx).2) hd_mid
  refine ⟨ε, hε_pos,
    { k_pos := hk, k_lt_n := hkn, coprime_kn := hcop,
      g_mem_Ioo := hg_mem, g_contDiff := hg_cd, neg_schwarzian := hnegS,
      yMinus_gt := by linarith, yMinus_neg := neg_lt_zero.mpr hyp_pos,
      yPlus_pos := hyp_pos, yPlus_lt := by linarith,
      deriv_g_lt_one_left := hd_left, deriv_g_lt_one_right := hd_right,
      deriv_g_yMinus := hd_minus, deriv_g_yPlus := hd_plus, deriv_g_gt_one_mid := hd_mid,
      g_b_sub_one_lt := hgb1, b_lt_g_b := hgb, eps_pos := hε_pos,
      g_lt_eps := hc1, one_sub_eps_lt_g := hsym_props.2.1.mp hc1,
      c3_first := hc3_1, c3_second := hc3_2,
      c4_first := (hsym_props.2.2.mp ⟨hc3_1, hc3_2⟩).1,
      c4_second := (hsym_props.2.2.mp ⟨hc3_1, hc3_2⟩).2 }⟩

/-! ### 2. Remark 4.1: Arctangent family -/

/-- Arctangent kernel $g(x) = \frac{1}{2} + \frac{1}{\pi}\arctan(ax)$ (Remark 4.1). -/
@[expose] noncomputable def arctanKernel (a x : ℝ) : ℝ :=
  1 / 2 + Real.arctan (a * x) / Real.pi

/-- Defining formula for `arctanKernel`. -/
theorem arctanKernel_def (a : ℝ) :
    arctanKernel a = fun x ↦ 1 / 2 + Real.arctan (a * x) / Real.pi := rfl

/-- Pointwise evaluation of `arctanKernel`. -/
@[simp]
theorem arctanKernel_apply (a x : ℝ) :
    arctanKernel a x = 1 / 2 + Real.arctan (a * x) / Real.pi := rfl

/-- Odd-half symmetry $g(-x) + g(x) = 1$ for `arctanKernel`. -/
theorem arctanKernel_neg_add_self (a x : ℝ) :
    arctanKernel a (-x) + arctanKernel a x = 1 := by
  simp only [arctanKernel_apply]
  rw [mul_neg, Real.arctan_neg]
  ring

/-- Range bound $0 < g(x) < 1$ for `arctanKernel`. -/
theorem arctanKernel_mem_Ioo (a x : ℝ) : arctanKernel a x ∈ Set.Ioo 0 1 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have h1 : -(Real.pi / 2) < Real.arctan (a * x) := Real.neg_pi_div_two_lt_arctan _
  have h2 : Real.arctan (a * x) < Real.pi / 2 := Real.arctan_lt_pi_div_two _
  rw [arctanKernel_apply, Set.mem_Ioo]
  refine ⟨?_, ?_⟩
  · calc (0 : ℝ) = 1 / 2 + -(Real.pi / 2) / Real.pi := by field_simp; ring
      _ < 1 / 2 + Real.arctan (a * x) / Real.pi := by gcongr
  · calc 1 / 2 + Real.arctan (a * x) / Real.pi < 1 / 2 + (Real.pi / 2) / Real.pi := by gcongr
      _ = 1 := by field_simp; ring

/-- Smoothness $C^m$ of `arctanKernel a` on $\mathbb{R}$ for every $m : \mathbb{N}^\infty$. -/
theorem contDiff_arctanKernel (a : ℝ) (m : ℕ∞) :
    ContDiff ℝ m (arctanKernel a) := by
  rw [arctanKernel_def]
  have hlin : ContDiff ℝ m (fun x : ℝ ↦ a * x) := contDiff_const.mul contDiff_id
  exact contDiff_const.add (hlin.arctan.div_const Real.pi)

private theorem hasDerivAt_arctanKernel (a x : ℝ) :
    HasDerivAt (arctanKernel a) (a / (Real.pi * (1 + (a * x) ^ 2))) x := by
  have hlin : HasDerivAt (fun u : ℝ ↦ a * u) a x := by
    simpa using (hasDerivAt_id x).const_mul a
  have h1 := (hasDerivAt_const x ((1 : ℝ) / 2)).add ((hlin.arctan).div_const Real.pi)
  have heq : 0 + 1 / (1 + (a * x) ^ 2) * a / Real.pi = a / (Real.pi * (1 + (a * x) ^ 2)) := by
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hq : 1 + (a * x) ^ 2 ≠ 0 := by positivity
    field_simp; ring
  exact heq ▸ h1

/-- First derivative $g'(x) = \frac{a}{\pi (1 + (ax)^2)}$ of `arctanKernel`. -/
theorem deriv_arctanKernel (a x : ℝ) :
    deriv (arctanKernel a) x = a / (Real.pi * (1 + (a * x) ^ 2)) :=
  (hasDerivAt_arctanKernel a x).deriv

/-- First derivative $F'(x) = 1 - \frac{a}{\pi (1 + (ax)^2)}$ for `arctanKernel`. -/
theorem deriv_intervalMap_arctanKernel (a b x : ℝ) :
    deriv (intervalMap b (arctanKernel a)) x = 1 - a / (Real.pi * (1 + (a * x) ^ 2)) := by
  have hd : HasDerivAt (fun u ↦ u + b - arctanKernel a u)
      (1 - a / (Real.pi * (1 + (a * x) ^ 2))) x :=
    ((hasDerivAt_id x).add_const b).sub (hasDerivAt_arctanKernel a x)
  exact hd.deriv

private theorem hasDerivAt_deriv_intervalMap_arctanKernel (a b x : ℝ) :
    HasDerivAt (deriv (intervalMap b (arctanKernel a)))
      (2 * a ^ 3 * x / (Real.pi * (1 + (a * x) ^ 2) ^ 2)) x := by
  rw [show deriv (intervalMap b (arctanKernel a)) =
      fun u : ℝ ↦ 1 - a / (Real.pi * (1 + (a * u) ^ 2)) from
    funext (deriv_intervalMap_arctanKernel a b)]
  have hlin : HasDerivAt (fun u : ℝ ↦ a * u) a x := by
    simpa using (hasDerivAt_id x).const_mul a
  have hden_ne : Real.pi * (1 + (a * x) ^ 2) ≠ 0 := by positivity [Real.pi_pos]
  have hden := (((hasDerivAt_const x (1 : ℝ)).add (hlin.pow 2)).const_mul Real.pi)
  have hsub := (hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_const x a).div hden hden_ne)
  have heq : 0 - (0 * (Real.pi * (1 + (a * x) ^ 2)) -
      a * (Real.pi * (0 + ↑(2 : ℕ) * (a * x) ^ 1 * a))) /
      (Real.pi * (1 + (a * x) ^ 2)) ^ 2 =
      2 * a ^ 3 * x / (Real.pi * (1 + (a * x) ^ 2) ^ 2) := by
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hq : 1 + (a * x) ^ 2 ≠ 0 := by positivity
    push_cast; field_simp; ring
  exact heq ▸ hsub

/-- Second derivative $F''(x) = \frac{2 a^3 x}{\pi (1 + (ax)^2)^2}$ for `arctanKernel`. -/
theorem iteratedDeriv_two_intervalMap_arctanKernel (a b x : ℝ) :
    iteratedDeriv 2 (intervalMap b (arctanKernel a)) x =
      2 * a ^ 3 * x / (Real.pi * (1 + (a * x) ^ 2) ^ 2) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact (hasDerivAt_deriv_intervalMap_arctanKernel a b x).deriv

/-- Third derivative $F'''(x) = \frac{2 a^3 (1 - 3 (ax)^2)}{\pi (1 + (ax)^2)^3}$ for
`arctanKernel`. -/
theorem iteratedDeriv_three_intervalMap_arctanKernel (a b x : ℝ) :
    iteratedDeriv 3 (intervalMap b (arctanKernel a)) x =
      2 * a ^ 3 * (1 - 3 * (a * x) ^ 2) / (Real.pi * (1 + (a * x) ^ 2) ^ 3) := by
  rw [iteratedDeriv_succ, show iteratedDeriv 2 (intervalMap b (arctanKernel a)) =
      fun u : ℝ ↦ 2 * a ^ 3 * u / (Real.pi * (1 + (a * u) ^ 2) ^ 2) from
    funext (iteratedDeriv_two_intervalMap_arctanKernel a b)]
  have hnum : HasDerivAt (fun u : ℝ ↦ 2 * a ^ 3 * u) (2 * a ^ 3) x := by
    simpa using (hasDerivAt_id x).const_mul (2 * a ^ 3)
  have hlin : HasDerivAt (fun u : ℝ ↦ a * u) a x := by
    simpa using (hasDerivAt_id x).const_mul a
  have hden_ne : Real.pi * (1 + (a * x) ^ 2) ^ 2 ≠ 0 := by positivity [Real.pi_pos]
  have hden := ((((hasDerivAt_const x (1 : ℝ)).add (hlin.pow 2)).pow 2).const_mul Real.pi)
  have hq := hnum.div hden hden_ne
  have heq : (2 * a ^ 3 * (Real.pi * (1 + (a * x) ^ 2) ^ 2) -
      2 * a ^ 3 * x * (Real.pi * (↑(2 : ℕ) * (1 + (a * x) ^ 2) ^ 1 *
        (0 + ↑(2 : ℕ) * (a * x) ^ 1 * a)))) /
      (Real.pi * (1 + (a * x) ^ 2) ^ 2) ^ 2 =
      2 * a ^ 3 * (1 - 3 * (a * x) ^ 2) / (Real.pi * (1 + (a * x) ^ 2) ^ 3) := by
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have h1 : 1 + (a * x) ^ 2 ≠ 0 := by positivity
    push_cast; field_simp; ring
  exact heq ▸ hq.deriv

/-- Negative Schwarzian derivative of `intervalMap b (arctanKernel a)` on $\mathbb{R}$ for
$a > \pi$. -/
theorem hasNegSchwarzianOn_intervalMap_arctanKernel {a : ℝ} (b : ℝ) (ha : Real.pi < a) :
    HasNegSchwarzianOn (intervalMap b (arctanKernel a)) Set.univ := by
  rw [hasNegSchwarzianOn_iff]
  refine ⟨fun x _ ↦
    ((contDiff_id.add contDiff_const).sub (contDiff_arctanKernel a 3)).contDiffAt,
    fun x _ hderiv ↦ ?_⟩
  rw [schwarzian_eq_common_denom]
  have hden_pos : 0 < 2 * deriv (intervalMap b (arctanKernel a)) x ^ 2 := by positivity
  refine div_neg_of_neg_of_pos ?_ hden_pos
  rw [deriv_intervalMap_arctanKernel, iteratedDeriv_two_intervalMap_arctanKernel,
    iteratedDeriv_three_intervalMap_arctanKernel]
  have hpi : 0 < Real.pi := Real.pi_pos
  have ha0 : 0 < a := lt_trans hpi ha
  have h1 : 1 + (a * x) ^ 2 ≠ 0 := by positivity
  have hid :
      2 * (2 * a ^ 3 * (1 - 3 * (a * x) ^ 2) / (Real.pi * (1 + (a * x) ^ 2) ^ 3)) *
          (1 - a / (Real.pi * (1 + (a * x) ^ 2))) -
        3 * (2 * a ^ 3 * x / (Real.pi * (1 + (a * x) ^ 2) ^ 2)) ^ 2 =
      4 * (a / Real.pi) * a ^ 2 *
        ((1 - a / Real.pi) - 2 * (a * x) ^ 2 - 3 * (a * x) ^ 4) / (1 + (a * x) ^ 2) ^ 4 := by
    field_simp; ring
  rw [hid]
  have hnum_neg : 4 * (a / Real.pi) * a ^ 2 *
      ((1 - a / Real.pi) - 2 * (a * x) ^ 2 - 3 * (a * x) ^ 4) < 0 := by
    have hpre : 0 < 4 * (a / Real.pi) * a ^ 2 := by positivity
    have hbr : (1 - a / Real.pi) - 2 * (a * x) ^ 2 - 3 * (a * x) ^ 4 < 0 := by
      have hratio : 1 < a / Real.pi := (one_lt_div hpi).mpr ha
      have hsq2 : 0 ≤ 2 * (a * x) ^ 2 := by positivity
      have hsq4 : 0 ≤ 3 * (a * x) ^ 4 := by positivity
      linarith
    nlinarith
  exact div_neg_of_neg_of_pos hnum_neg (by positivity)

/-- Positive critical point $y_+ = \frac{1}{a}\sqrt{a/\pi - 1}$ of `arctanKernel a` for
$a > \pi$. -/
noncomputable def arctanCritPlus (a : ℝ) : ℝ :=
  Real.sqrt (a / Real.pi - 1) / a

/-- Negative critical point $y_- = -y_+$ of `arctanKernel a` for $a > \pi$. -/
noncomputable def arctanCritMinus (a : ℝ) : ℝ :=
  -arctanCritPlus a

/-- Derivative characterization of `arctanKernel a` around $y_- < 0 < y_+$ for $a > \pi$. -/
theorem deriv_arctanKernel_crit_cases {a : ℝ} (ha : Real.pi < a) :
    0 < arctanCritPlus a ∧
      deriv (arctanKernel a) (arctanCritMinus a) = 1 ∧
      deriv (arctanKernel a) (arctanCritPlus a) = 1 ∧
      (∀ x < arctanCritMinus a, 0 < deriv (arctanKernel a) x ∧ deriv (arctanKernel a) x < 1) ∧
      (∀ x > arctanCritPlus a, 0 < deriv (arctanKernel a) x ∧ deriv (arctanKernel a) x < 1) ∧
      (∀ x ∈ Set.Ioo (arctanCritMinus a) (arctanCritPlus a), 1 < deriv (arctanKernel a) x) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have ha0 : 0 < a := lt_trans hpi ha
  have hrad : 0 < a / Real.pi - 1 := sub_pos.mpr ((one_lt_div hpi).mpr ha)
  have hyp_pos : 0 < arctanCritPlus a := div_pos (Real.sqrt_pos.mpr hrad) ha0
  have hsq : (a * arctanCritPlus a) ^ 2 = a / Real.pi - 1 := by
    rw [show a * arctanCritPlus a = Real.sqrt (a / Real.pi - 1) by
      rw [arctanCritPlus]; field_simp, Real.sq_sqrt hrad.le]
  have hd_plus : deriv (arctanKernel a) (arctanCritPlus a) = 1 := by
    rw [deriv_arctanKernel, hsq]; field_simp; ring
  have hd_minus : deriv (arctanKernel a) (arctanCritMinus a) = 1 := by
    rw [deriv_arctanKernel, arctanCritMinus, mul_neg, neg_sq, hsq]; field_simp; ring
  refine ⟨hyp_pos, hd_minus, hd_plus, ?_, ?_, ?_⟩
  · intro x hx
    rw [deriv_arctanKernel]
    have hlt : a * arctanCritPlus a < -a * x := by
      have h1 : arctanCritPlus a < -x := by
        linarith [show arctanCritMinus a = -arctanCritPlus a from rfl]
      calc a * arctanCritPlus a < a * (-x) := mul_lt_mul_of_pos_left h1 ha0
        _ = -a * x := by ring
    have hsq_gt : a / Real.pi - 1 < (a * x) ^ 2 := by rw [← hsq]; nlinarith [mul_pos ha0 hyp_pos]
    refine ⟨by positivity, (div_lt_one (by positivity)).mpr ?_⟩
    have hlt_div : a / Real.pi < 1 + (a * x) ^ 2 := by linarith
    calc a = Real.pi * (a / Real.pi) := (mul_div_cancel₀ a hpi.ne').symm
      _ < Real.pi * (1 + (a * x) ^ 2) := (mul_lt_mul_iff_of_pos_left hpi).mpr hlt_div
  · intro x hx
    rw [deriv_arctanKernel]
    have hlt : a * arctanCritPlus a < a * x := mul_lt_mul_of_pos_left hx ha0
    have hsq_gt : a / Real.pi - 1 < (a * x) ^ 2 := by rw [← hsq]; nlinarith [mul_pos ha0 hyp_pos]
    refine ⟨by positivity, (div_lt_one (by positivity)).mpr ?_⟩
    have hlt_div : a / Real.pi < 1 + (a * x) ^ 2 := by linarith
    calc a = Real.pi * (a / Real.pi) := (mul_div_cancel₀ a hpi.ne').symm
      _ < Real.pi * (1 + (a * x) ^ 2) := (mul_lt_mul_iff_of_pos_left hpi).mpr hlt_div
  · intro x hx
    rw [deriv_arctanKernel]
    have hx_abs : |x| < arctanCritPlus a := abs_lt.mpr ⟨hx.1, hx.2⟩
    have hax_abs : |a * x| < a * arctanCritPlus a := by
      rw [abs_mul, abs_of_pos ha0]; exact mul_lt_mul_of_pos_left hx_abs ha0
    have hsq_lt : (a * x) ^ 2 < a / Real.pi - 1 := by
      rw [← hsq, ← sq_abs]; nlinarith [abs_nonneg (a * x)]
    refine (one_lt_div (by positivity)).mpr ?_
    have hlt_div : 1 + (a * x) ^ 2 < a / Real.pi := by linarith
    calc Real.pi * (1 + (a * x) ^ 2) < Real.pi * (a / Real.pi) :=
          (mul_lt_mul_iff_of_pos_left hpi).mpr hlt_div
      _ = a := mul_div_cancel₀ a hpi.ne'

private theorem arctan_half_le_of_le_one {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    u / 2 ≤ Real.arctan u := by
  obtain ⟨c, hc, hderiv⟩ := exists_deriv_eq_slope Real.arctan hu0
    Real.continuous_arctan.continuousOn Real.differentiable_arctan.differentiableOn
  have hc_deriv := (Real.hasDerivAt_arctan c).deriv.symm.trans hderiv
  rw [Real.arctan_zero, sub_zero, sub_zero] at hc_deriv
  have hc_sq : c ^ 2 ≤ 1 := by nlinarith [hc.1, hc.2]
  have h12 : (1 : ℝ) / 2 ≤ (1 + c ^ 2)⁻¹ := by
    rw [one_div]; exact inv_anti₀ (by positivity) (by linarith)
  have hu_eq : Real.arctan u = u * (1 + c ^ 2)⁻¹ := by
    rw [one_div] at hc_deriv
    field_simp at hc_deriv
    calc Real.arctan u = ((1 + c ^ 2) * Real.arctan u) * (1 + c ^ 2)⁻¹ := by field_simp
      _ = u * (1 + c ^ 2)⁻¹ := by rw [← hc_deriv]
  have : u * (1 / 2) ≤ u * (1 + c ^ 2)⁻¹ := mul_le_mul_of_nonneg_left h12 hu0.le
  linarith

private theorem arctanKernel_tail_bound {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    arctanKernel a (-c) < 1 / (Real.pi * a * c) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hac : 0 < a * c := mul_pos ha hc
  have hkern_eq : arctanKernel a (-c) = Real.arctan ((a * c)⁻¹) / Real.pi := by
    have hneg : a * (-c) = -(a * c) := by ring
    have hpi2 := Real.arctan_inv_of_pos hac
    rw [arctanKernel_apply, hneg, Real.arctan_neg]
    have h1 : Real.arctan (a * c) = Real.pi / 2 - Real.arctan (a * c)⁻¹ := by linarith
    rw [h1]; field_simp; ring
  rw [hkern_eq]
  calc Real.arctan ((a * c)⁻¹) / Real.pi < (a * c)⁻¹ / Real.pi :=
        div_lt_div_of_pos_right (Real.arctan_lt_self (inv_pos.mpr hac)) hpi
    _ = 1 / (Real.pi * a * c) := by field_simp

private theorem arctanKernel_crit_gap {a : ℝ} {n : ℕ} (hn : (2 : ℝ) ≤ (n : ℝ))
    (ha_2pi : 2 * Real.pi ≤ a) (hsqrt : 32 * (n : ℝ) ^ 2 ≤ Real.sqrt (Real.pi * a)) :
    arctanCritPlus a < 1 / (8 * (n : ℝ)) ∧
      1 / (4 * Real.sqrt (Real.pi * a)) < 1 - arctanKernel a (arctanCritPlus a) ∧
      1 - arctanKernel a (arctanCritPlus a) < 1 / (4 * (n : ℝ)) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have ha0 : 0 < a := by linarith
  have hrad_ge1 : 1 ≤ a / Real.pi - 1 := by
    have : 2 ≤ a / Real.pi := (le_div_iff₀ hpi).mpr ha_2pi
    linarith
  have h8n_lt_sqrt : 8 * (n : ℝ) < Real.sqrt (Real.pi * a) := by nlinarith
  have hyp_lt_8n : arctanCritPlus a < 1 / (8 * (n : ℝ)) := by
    have h1 : arctanCritPlus a < Real.sqrt (a / Real.pi) / a := by
      dsimp [arctanCritPlus]
      exact div_lt_div_of_pos_right (Real.sqrt_lt_sqrt (by linarith) (by linarith)) ha0
    have h2 : Real.sqrt (a / Real.pi) / a = 1 / Real.sqrt (Real.pi * a) := by
      rw [Real.sqrt_div ha0.le, Real.sqrt_mul hpi.le]
      have hsqa : Real.sqrt a * Real.sqrt a = a := Real.mul_self_sqrt ha0.le
      field_simp; nlinarith [Real.sqrt_pos.mpr hpi, Real.sqrt_pos.mpr ha0]
    exact lt_trans (h2 ▸ h1) (one_div_lt_one_div_of_lt (by positivity) h8n_lt_sqrt)
  set s := Real.sqrt (a / Real.pi - 1)
  have hs1 : 1 ≤ s := Real.one_le_sqrt.mpr hrad_ge1
  have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs1
  have h1g_crit_eq : 1 - arctanKernel a (arctanCritPlus a) = Real.arctan s⁻¹ / Real.pi := by
    have harg : a * arctanCritPlus a = s := by dsimp [arctanCritPlus, s]; field_simp
    have hpi2 := Real.arctan_inv_of_pos hs_pos
    have h1 : Real.arctan s = Real.pi / 2 - Real.arctan s⁻¹ := by linarith
    rw [arctanKernel_apply, harg, h1]; field_simp; ring
  refine ⟨hyp_lt_8n, ?_, ?_⟩
  · rw [h1g_crit_eq]
    have hlow := arctan_half_le_of_le_one (inv_pos.mpr hs_pos) (inv_le_one_of_one_le₀ hs1)
    have hinv_gt : 1 / Real.sqrt (a / Real.pi) < s⁻¹ := by
      rw [one_div]; exact inv_strictAnti₀ hs_pos (Real.sqrt_lt_sqrt (by linarith) (by linarith))
    have h_id : (1 / Real.sqrt (a / Real.pi)) / 2 / Real.pi =
        1 / (2 * Real.sqrt (Real.pi * a)) := by
      rw [Real.sqrt_div ha0.le, Real.sqrt_mul hpi.le]
      have hsqpi : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi := Real.mul_self_sqrt hpi.le
      field_simp; nlinarith [Real.sqrt_pos.mpr hpi, Real.sqrt_pos.mpr ha0]
    have h_half : 1 / (4 * Real.sqrt (Real.pi * a)) < 1 / (2 * Real.sqrt (Real.pi * a)) :=
      one_div_lt_one_div_of_lt (by positivity)
        (by linarith [Real.sqrt_pos.mpr (mul_pos hpi ha0)])
    have hstep : 1 / (2 * Real.sqrt (Real.pi * a)) < Real.arctan s⁻¹ / Real.pi := by
      rw [← h_id]
      exact div_lt_div_of_pos_right
        (lt_of_lt_of_le (div_lt_div_of_pos_right hinv_gt zero_lt_two) hlow) hpi
    exact lt_trans h_half hstep
  · rw [h1g_crit_eq]
    have h1 : Real.arctan s⁻¹ / Real.pi < s⁻¹ / Real.pi :=
      div_lt_div_of_pos_right (Real.arctan_lt_self (inv_pos.mpr hs_pos)) hpi
    have hs_gt : 4 * (n : ℝ) / Real.pi < s := by
      have hsq_pia : Real.sqrt (Real.pi * a) ^ 2 = Real.pi * a :=
        Real.sq_sqrt (mul_pos hpi ha0).le
      have hsq_s : s ^ 2 = a / Real.pi - 1 := Real.sq_sqrt (by linarith)
      have h4n_lt : 4 * (n : ℝ) < Real.sqrt (Real.pi * a) := by nlinarith
      have h16 : (4 * (n : ℝ)) ^ 2 + Real.pi ^ 2 < Real.pi * a := by nlinarith
      have hdiv : (4 * (n : ℝ) / Real.pi) ^ 2 < s ^ 2 := by
        rw [hsq_s, div_pow, lt_sub_iff_add_lt]
        have h1' : ((4 * (n : ℝ)) ^ 2 + Real.pi ^ 2) / Real.pi ^ 2 <
            (Real.pi * a) / Real.pi ^ 2 :=
          div_lt_div_of_pos_right h16 (sq_pos_of_pos hpi)
        have hlhs : ((4 * (n : ℝ)) ^ 2 + Real.pi ^ 2) / Real.pi ^ 2 =
            (4 * (n : ℝ)) ^ 2 / Real.pi ^ 2 + 1 := by field_simp
        have hrhs : (Real.pi * a) / Real.pi ^ 2 = a / Real.pi := by field_simp
        linarith
      nlinarith [div_pos (by linarith : 0 < 4 * (n : ℝ)) hpi]
    have h2 : s⁻¹ / Real.pi < 1 / (4 * (n : ℝ)) := by
      calc s⁻¹ / Real.pi < (4 * (n : ℝ) / Real.pi)⁻¹ / Real.pi :=
            div_lt_div_of_pos_right (inv_strictAnti₀ (by positivity) hs_gt) hpi
        _ = 1 / (4 * (n : ℝ)) := by field_simp
    exact lt_trans h1 h2

/-- **Remark 4.1**: for every coprime $0 < k < n$, `arctanKernel a` with $b = k/n$ belongs to
$\mathfrak{F}$ for all sufficiently large $a$. -/
theorem exists_arctanKernel_isRotationMimickingMap {k n : ℕ}
    (hk : 0 < k) (hkn : k < n) (hcop : Nat.Coprime k n) :
    ∃ a₀ : ℝ, Real.pi < a₀ ∧ ∀ a ≥ a₀, ∃ ε > 0,
      IsRotationMimickingMap k n (arctanKernel a) (arctanCritMinus a) (arctanCritPlus a) ε := by
  obtain ⟨hn_ge2, hn_pos, hb_ge, h1b_ge⟩ := unit_fraction_rotation_bounds hk hkn
  have hpi : 0 < Real.pi := Real.pi_pos
  set b : ℝ := (k : ℝ) / (n : ℝ)
  refine ⟨max (2 * Real.pi) ((32 * (n : ℝ) ^ 2) ^ 2 / Real.pi),
    lt_of_lt_of_le (by linarith) (le_max_left _ _), fun a ha0 ↦ ?_⟩
  have ha_2pi : 2 * Real.pi ≤ a := le_trans (le_max_left _ _) ha0
  have ha_pi : Real.pi < a := by linarith
  have ha0_pos : 0 < a := lt_trans hpi ha_pi
  have ha_big : (32 * (n : ℝ) ^ 2) ^ 2 / Real.pi ≤ a := le_trans (le_max_right _ _) ha0
  have hsqrt_apia : 32 * (n : ℝ) ^ 2 ≤ Real.sqrt (Real.pi * a) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 32 * (n : ℝ) ^ 2)]
    refine Real.sqrt_le_sqrt ?_
    rw [div_le_iff₀ hpi] at ha_big; linarith
  have hdc := deriv_arctanKernel_crit_cases ha_pi
  obtain ⟨hyp_lt_8n, h1g_low, h1g_high⟩ := arctanKernel_crit_gap hn_ge2 ha_2pi hsqrt_apia
  have hM_low : 1 / (4 * Real.sqrt (Real.pi * a)) < 1 / (2 * (n : ℝ)) -
      (1 - arctanKernel a (arctanCritPlus a) + arctanCritPlus a) := by
    have h4n : 1 / (4 * Real.sqrt (Real.pi * a)) < 1 / (8 * (n : ℝ)) :=
      one_div_lt_one_div_of_lt (by positivity) (by nlinarith)
    have hsub : 1 / (2 * (n : ℝ)) - (1 / (4 * (n : ℝ)) + 1 / (8 * (n : ℝ))) =
        1 / (8 * (n : ℝ)) := by field_simp; ring
    linarith
  have htail : ∀ x < -(1 / (2 * (n : ℝ))),
      arctanKernel a x < (1 / (4 * Real.sqrt (Real.pi * a))) / (2 * (n : ℝ)) := by
    intro x hx
    have hx_pos : 1 / (2 * (n : ℝ)) < -x := by linarith
    have h1 : arctanKernel a (-(-x)) < 1 / (Real.pi * a * (-x)) :=
      arctanKernel_tail_bound ha0_pos (lt_trans (by positivity) hx_pos)
    rw [neg_neg] at h1
    have h2 : 1 / (Real.pi * a * (-x)) < 2 * (n : ℝ) / (Real.pi * a) := by
      calc 1 / (Real.pi * a * (-x)) < 1 / (Real.pi * a * (1 / (2 * (n : ℝ)))) :=
            one_div_lt_one_div_of_lt (by positivity)
              (mul_lt_mul_of_pos_left hx_pos (by positivity))
        _ = 2 * (n : ℝ) / (Real.pi * a) := by field_simp
    have h3 : 2 * (n : ℝ) / (Real.pi * a) <
        (1 / (4 * Real.sqrt (Real.pi * a))) / (2 * (n : ℝ)) := by
      rw [div_div, div_lt_div_iff₀ (by positivity) (by positivity)]
      have hsq_pi_a : Real.sqrt (Real.pi * a) ^ 2 = Real.pi * a :=
        Real.sq_sqrt (mul_pos hpi ha0_pos).le
      have h16 : 16 * (n : ℝ) ^ 2 < Real.sqrt (Real.pi * a) := by nlinarith [hsqrt_apia]
      nlinarith [Real.sqrt_pos.mpr (mul_pos hpi ha0_pos)]
    exact lt_trans (lt_trans h1 h2) h3
  have hsmall_n : ∀ z : ℝ, 1 / (n : ℝ) ≤ z → arctanKernel a (-z) < 1 / (n : ℝ) := by
    intro z hz
    have h1 : arctanKernel a (-z) < 1 / (Real.pi * a * z) :=
      arctanKernel_tail_bound ha0_pos (lt_of_lt_of_le (by positivity) hz)
    have hpi_a : (n : ℝ) ^ 2 < Real.pi * a := by
      have hsq_pi_a : Real.sqrt (Real.pi * a) ^ 2 = Real.pi * a :=
        Real.sq_sqrt (mul_pos hpi ha0_pos).le
      have h2n : 2 * (n : ℝ) < Real.sqrt (Real.pi * a) := by nlinarith [hsqrt_apia]
      nlinarith [Real.sqrt_pos.mpr (mul_pos hpi ha0_pos)]
    have h2 : 1 / (Real.pi * a * z) ≤ 1 / (n : ℝ) := by
      calc 1 / (Real.pi * a * z) ≤ 1 / (Real.pi * a * (1 / (n : ℝ))) :=
            one_div_le_one_div_of_le (by positivity)
              (mul_le_mul_of_nonneg_left hz (by positivity))
        _ = (n : ℝ) / (Real.pi * a) := by field_simp
        _ ≤ 1 / (n : ℝ) := by rw [div_le_div_iff₀ (by positivity) hn_pos]; nlinarith
    exact lt_of_lt_of_le h1 h2
  have hgb1 : arctanKernel a (b - 1) < b := by
    rw [show b - 1 = -(1 - b) by ring]
    exact lt_of_lt_of_le (hsmall_n (1 - b) h1b_ge) hb_ge
  have hgb : b < arctanKernel a b := by
    have hneg_lt : arctanKernel a (-b) < 1 - b := lt_of_lt_of_le (hsmall_n b hb_ge) h1b_ge
    linarith [arctanKernel_neg_add_self a b]
  exact of_symmetric_kernel_bounds hk hkn hcop (arctanKernel_mem_Ioo a) (contDiff_arctanKernel a 3)
    (hasNegSchwarzianOn_intervalMap_arctanKernel b ha_pi) (arctanKernel_neg_add_self a) hdc.1
    hyp_lt_8n hdc.2.1 hdc.2.2.1 hdc.2.2.2.1 hdc.2.2.2.2.1 hdc.2.2.2.2.2
    (τ := 1 / (4 * Real.sqrt (Real.pi * a))) h1g_low hM_low
    (by positivity) htail hgb1 hgb

/-! ### 3. Remark 4.1: Gaussian / error-function family -/

/-- Gaussian / error-function kernel
$g(x) = \frac{1}{2} + \frac{1}{\sqrt{\pi}} \int_0^{ax} e^{-t^2}\,dt$ (Remark 4.1). -/
@[expose] noncomputable def erfKernel (a x : ℝ) : ℝ :=
  1 / 2 + (∫ t in (0 : ℝ)..(a * x), Real.exp (-t ^ 2)) / Real.sqrt Real.pi

/-- Defining formula for `erfKernel`. -/
theorem erfKernel_def (a : ℝ) :
    erfKernel a = fun x ↦
      1 / 2 + (∫ t in (0 : ℝ)..(a * x), Real.exp (-t ^ 2)) / Real.sqrt Real.pi := rfl

/-- Pointwise evaluation of `erfKernel`. -/
@[simp]
theorem erfKernel_apply (a x : ℝ) :
    erfKernel a x =
      1 / 2 + (∫ t in (0 : ℝ)..(a * x), Real.exp (-t ^ 2)) / Real.sqrt Real.pi := rfl

/-- Odd-half symmetry $g(-x) + g(x) = 1$ for `erfKernel`. -/
theorem erfKernel_neg_add_self (a x : ℝ) :
    erfKernel a (-x) + erfKernel a x = 1 := by
  have hcomp := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := a * x)
    (fun t : ℝ ↦ Real.exp (-t ^ 2))
  simp only [neg_sq, neg_zero] at hcomp
  have hneg : (∫ t in (0 : ℝ)..(a * (-x)), Real.exp (-t ^ 2)) =
      -(∫ t in (0 : ℝ)..(a * x), Real.exp (-t ^ 2)) := by
    rw [show a * (-x) = -(a * x) by ring, hcomp, intervalIntegral.integral_symm]
  rw [erfKernel_apply, erfKernel_apply, hneg]
  ring

private theorem intervalIntegral_exp_neg_sq_lt_half_sqrt_pi (u : ℝ) :
    ∫ t in (0 : ℝ)..u, Real.exp (-t ^ 2) < Real.sqrt Real.pi / 2 := by
  have hgauss : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t ^ 2) = Real.sqrt Real.pi / 2 := by
    simpa using integral_gaussian_Ioi 1
  have hint_Ioi : IntegrableOn (fun t : ℝ ↦ Real.exp (-t ^ 2)) (Set.Ioi 0) := by
    simpa using (integrable_exp_neg_mul_sq (b := 1) one_pos).integrableOn
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · rw [intervalIntegral.integral_symm]
    have hpos : 0 < ∫ t in u..(0 : ℝ), Real.exp (-t ^ 2) :=
      intervalIntegral.intervalIntegral_pos_of_pos
        ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-t ^ 2)).intervalIntegrable u 0)
        (fun t ↦ Real.exp_pos _) hu
    linarith [Real.sqrt_pos.mpr Real.pi_pos]
  · simp [Real.sqrt_pos.mpr Real.pi_pos]
  · have hdisj : Disjoint (Set.Ioc (0 : ℝ) u) (Set.Ioc u (u + 1)) :=
      Set.Ioc_disjoint_Ioc_of_le le_rfl
    have hunion : Set.Ioc (0 : ℝ) (u + 1) = Set.Ioc 0 u ∪ Set.Ioc u (u + 1) :=
      (Set.Ioc_union_Ioc_eq_Ioc hu.le (by linarith)).symm
    have hint1 : IntegrableOn (fun t : ℝ ↦ Real.exp (-t ^ 2)) (Set.Ioc 0 u) :=
      hint_Ioi.mono_set Set.Ioc_subset_Ioi_self
    have hint2 : IntegrableOn (fun t : ℝ ↦ Real.exp (-t ^ 2)) (Set.Ioc u (u + 1)) :=
      hint_Ioi.mono_set (Set.Ioc_subset_Ioi_self.trans (Set.Ioi_subset_Ioi hu.le))
    have hadd : (∫ t in Set.Ioc (0 : ℝ) (u + 1), Real.exp (-t ^ 2)) =
        (∫ t in Set.Ioc (0 : ℝ) u, Real.exp (-t ^ 2)) +
          ∫ t in Set.Ioc u (u + 1), Real.exp (-t ^ 2) := by
      rw [hunion, MeasureTheory.setIntegral_union hdisj measurableSet_Ioc hint1 hint2]
    have hle : (∫ t in Set.Ioc (0 : ℝ) (u + 1), Real.exp (-t ^ 2)) ≤
        ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t ^ 2) :=
      MeasureTheory.setIntegral_mono_set hint_Ioi (ae_of_all _ fun t ↦ (Real.exp_pos _).le)
        Set.Ioc_subset_Ioi_self.eventuallySubset
    have hpos : 0 < ∫ t in u..(u + 1), Real.exp (-t ^ 2) :=
      intervalIntegral.intervalIntegral_pos_of_pos
        ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-t ^ 2)).intervalIntegrable u (u + 1))
        (fun t ↦ Real.exp_pos _) (by linarith)
    rw [intervalIntegral.integral_of_le hu.le]
    rw [intervalIntegral.integral_of_le (by linarith : u ≤ u + 1)] at hpos
    linarith

/-- Range bound $0 < g(x) < 1$ for `erfKernel` (using `integral_gaussian_Ioi`). -/
theorem erfKernel_mem_Ioo (a x : ℝ) : erfKernel a x ∈ Set.Ioo 0 1 := by
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hlt1 : erfKernel a x < 1 := by
    rw [erfKernel_apply]
    have h := intervalIntegral_exp_neg_sq_lt_half_sqrt_pi (a * x)
    have hdiv : (∫ t in (0 : ℝ)..(a * x), Real.exp (-t ^ 2)) / Real.sqrt Real.pi < 1 / 2 := by
      rw [div_lt_div_iff₀ hpi zero_lt_two]
      linarith
    linarith
  have hlt1_neg : erfKernel a (-x) < 1 := by
    rw [erfKernel_apply]
    have h := intervalIntegral_exp_neg_sq_lt_half_sqrt_pi (a * (-x))
    have hdiv : (∫ t in (0 : ℝ)..(a * (-x)), Real.exp (-t ^ 2)) / Real.sqrt Real.pi < 1 / 2 := by
      rw [div_lt_div_iff₀ hpi zero_lt_two]
      linarith
    linarith
  exact ⟨by linarith [erfKernel_neg_add_self a x], hlt1⟩

private theorem hasDerivAt_erfKernel (a x : ℝ) :
    HasDerivAt (erfKernel a) (a / Real.sqrt Real.pi * Real.exp (-(a * x) ^ 2)) x := by
  have hcont : Continuous (fun t : ℝ ↦ Real.exp (-t ^ 2)) := by fun_prop
  have hint : IntervalIntegrable (fun t : ℝ ↦ Real.exp (-t ^ 2))
      MeasureSpace.volume 0 (a * x) :=
    hcont.intervalIntegrable 0 (a * x)
  have hF : HasDerivAt (fun u : ℝ ↦ ∫ t in (0 : ℝ)..u, Real.exp (-t ^ 2))
      (Real.exp (-(a * x) ^ 2)) (a * x) :=
    intervalIntegral.integral_hasDerivAt_right hint
      (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt
  have hlin : HasDerivAt (fun u : ℝ ↦ a * u) a x := by
    simpa using (hasDerivAt_id x).const_mul a
  have h1 := ((hF.comp x hlin).div_const (Real.sqrt Real.pi)).const_add (1 / 2 : ℝ)
  have heq : Real.exp (-(a * x) ^ 2) * a / Real.sqrt Real.pi =
      a / Real.sqrt Real.pi * Real.exp (-(a * x) ^ 2) := by ring
  exact heq ▸ h1

/-- First derivative $g'(x) = \frac{a}{\sqrt{\pi}} e^{-a^2 x^2}$ of `erfKernel` via
`intervalIntegral.integral_hasDerivAt_right`. -/
theorem deriv_erfKernel (a x : ℝ) :
    deriv (erfKernel a) x = a / Real.sqrt Real.pi * Real.exp (-(a * x) ^ 2) :=
  (hasDerivAt_erfKernel a x).deriv

/-- Smoothness $C^m$ of `erfKernel a` on $\mathbb{R}$ for every $m : \mathbb{N}^\infty$. -/
theorem contDiff_erfKernel (a : ℝ) (m : ℕ∞) :
    ContDiff ℝ m (erfKernel a) := by
  have hdiff : Differentiable ℝ (erfKernel a) :=
    fun x ↦ (hasDerivAt_erfKernel a x).differentiableAt
  have hd_eq : deriv (erfKernel a) =
      fun x : ℝ ↦ a / Real.sqrt Real.pi * Real.exp (-(a * x) ^ 2) :=
    funext (deriv_erfKernel a)
  have hd_cd : ContDiff ℝ (⊤ : ℕ∞) (deriv (erfKernel a)) := by
    rw [hd_eq]
    exact contDiff_const.mul (Real.contDiff_exp.comp ((contDiff_const.mul contDiff_id).pow 2).neg)
  have hnat : ∀ n : ℕ, ContDiff ℝ n (erfKernel a) := by
    intro n
    induction n with
    | zero => exact contDiff_zero.mpr hdiff.continuous
    | succ n _ =>
      push_cast
      rw [contDiff_succ_iff_deriv]
      exact ⟨hdiff, fun h ↦ absurd h (WithTop.natCast_ne_top n),
        hd_cd.of_le (WithTop.coe_le_coe.mpr le_top)⟩
  exact (contDiff_infty.mpr hnat).of_le (WithTop.coe_le_coe.mpr le_top)

/-- First derivative $F'(x) = 1 - \frac{a}{\sqrt{\pi}} e^{-a^2 x^2}$ for `erfKernel`. -/
theorem deriv_intervalMap_erfKernel (a b x : ℝ) :
    deriv (intervalMap b (erfKernel a)) x =
      1 - a / Real.sqrt Real.pi * Real.exp (-(a * x) ^ 2) := by
  have hd : HasDerivAt (fun u ↦ u + b - erfKernel a u)
      (1 - a / Real.sqrt Real.pi * Real.exp (-(a * x) ^ 2)) x :=
    ((hasDerivAt_id x).add_const b).sub (hasDerivAt_erfKernel a x)
  exact hd.deriv

private theorem hasDerivAt_deriv_intervalMap_erfKernel (a b x : ℝ) :
    HasDerivAt (deriv (intervalMap b (erfKernel a)))
      (2 * a ^ 3 * x / Real.sqrt Real.pi * Real.exp (-(a * x) ^ 2)) x := by
  rw [show deriv (intervalMap b (erfKernel a)) =
      fun u : ℝ ↦ 1 - a / Real.sqrt Real.pi * Real.exp (-(a * u) ^ 2) from
    funext (deriv_intervalMap_erfKernel a b)]
  have hlin : HasDerivAt (fun u : ℝ ↦ a * u) a x := by
    simpa using (hasDerivAt_id x).const_mul a
  have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (-(a * u) ^ 2))
      (Real.exp (-(a * x) ^ 2) * -(↑(2 : ℕ) * (a * x) ^ 1 * a)) x :=
    ((hlin.pow 2).neg).exp
  have hsub := (hasDerivAt_const x (1 : ℝ)).sub (hexp.const_mul (a / Real.sqrt Real.pi))
  have heq : 0 - a / Real.sqrt Real.pi *
      (Real.exp (-(a * x) ^ 2) * -(↑(2 : ℕ) * (a * x) ^ 1 * a)) =
      2 * a ^ 3 * x / Real.sqrt Real.pi * Real.exp (-(a * x) ^ 2) := by
    push_cast; ring
  exact heq ▸ hsub

/-- Second derivative $F''(x) = \frac{2 a^3 x}{\sqrt{\pi}} e^{-a^2 x^2}$ for `erfKernel`. -/
theorem iteratedDeriv_two_intervalMap_erfKernel (a b x : ℝ) :
    iteratedDeriv 2 (intervalMap b (erfKernel a)) x =
      2 * a ^ 3 * x / Real.sqrt Real.pi * Real.exp (-(a * x) ^ 2) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact (hasDerivAt_deriv_intervalMap_erfKernel a b x).deriv

/-- Third derivative $F'''(x) = \frac{2 a^3 (1 - 2 a^2 x^2)}{\sqrt{\pi}} e^{-a^2 x^2}$ for
`erfKernel`. -/
theorem iteratedDeriv_three_intervalMap_erfKernel (a b x : ℝ) :
    iteratedDeriv 3 (intervalMap b (erfKernel a)) x =
      2 * a ^ 3 * (1 - 2 * (a * x) ^ 2) / Real.sqrt Real.pi * Real.exp (-(a * x) ^ 2) := by
  rw [iteratedDeriv_succ, show iteratedDeriv 2 (intervalMap b (erfKernel a)) =
      fun u : ℝ ↦ 2 * a ^ 3 * u / Real.sqrt Real.pi * Real.exp (-(a * u) ^ 2) from
    funext (iteratedDeriv_two_intervalMap_erfKernel a b)]
  have hnum : HasDerivAt (fun u : ℝ ↦ 2 * a ^ 3 * u / Real.sqrt Real.pi)
      (2 * a ^ 3 / Real.sqrt Real.pi) x := by
    simpa only [id_eq, mul_one] using
      ((hasDerivAt_id x).const_mul (2 * a ^ 3)).div_const (Real.sqrt Real.pi)
  have hlin : HasDerivAt (fun u : ℝ ↦ a * u) a x := by
    simpa using (hasDerivAt_id x).const_mul a
  have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (-(a * u) ^ 2))
      (Real.exp (-(a * x) ^ 2) * -(↑(2 : ℕ) * (a * x) ^ 1 * a)) x :=
    ((hlin.pow 2).neg).exp
  have hmul := hnum.mul hexp
  have heq : 2 * a ^ 3 / Real.sqrt Real.pi * Real.exp (-(a * x) ^ 2) +
      2 * a ^ 3 * x / Real.sqrt Real.pi *
        (Real.exp (-(a * x) ^ 2) * -(↑(2 : ℕ) * (a * x) ^ 1 * a)) =
      2 * a ^ 3 * (1 - 2 * (a * x) ^ 2) / Real.sqrt Real.pi * Real.exp (-(a * x) ^ 2) := by
    push_cast; ring
  exact heq ▸ hmul.deriv

/-- Negative Schwarzian derivative of `intervalMap b (erfKernel a)` on $\mathbb{R}$ for all
$a > \sqrt{\pi}$. -/
theorem hasNegSchwarzianOn_intervalMap_erfKernel {a : ℝ} (b : ℝ) (ha : Real.sqrt Real.pi < a) :
    HasNegSchwarzianOn (intervalMap b (erfKernel a)) Set.univ := by
  rw [hasNegSchwarzianOn_iff]
  refine ⟨fun x _ ↦
    ((contDiff_id.add contDiff_const).sub (contDiff_erfKernel a 3)).contDiffAt,
    fun x _ hderiv ↦ ?_⟩
  rw [schwarzian_eq_common_denom]
  have hden_pos : 0 < 2 * deriv (intervalMap b (erfKernel a)) x ^ 2 := by positivity
  refine div_neg_of_neg_of_pos ?_ hden_pos
  rw [deriv_intervalMap_erfKernel, iteratedDeriv_two_intervalMap_erfKernel,
    iteratedDeriv_three_intervalMap_erfKernel]
  have hsqrt_gt1 : 1 < Real.sqrt Real.pi :=
    (Real.lt_sqrt zero_le_one).mpr (by linarith [Real.pi_gt_three])
  have ha1 : 1 < a := lt_trans hsqrt_gt1 ha
  have ha0 : 0 < a := zero_lt_one.trans ha1
  set u := a * x
  set e := Real.exp (-u ^ 2)
  set c := a / Real.sqrt Real.pi * e
  have he_pos : 0 < e := Real.exp_pos _
  have hc_pos : 0 < c := by positivity
  have hid :
      2 * (2 * a ^ 3 * (1 - 2 * u ^ 2) / Real.sqrt Real.pi * e) * (1 - c) -
          3 * (2 * a ^ 3 * x / Real.sqrt Real.pi * e) ^ 2 =
        4 * a ^ 2 * c * ((1 - 2 * u ^ 2) - c * (1 + u ^ 2)) := by
    have hu_eq : u = a * x := rfl
    have hc_eq : c = a / Real.sqrt Real.pi * e := rfl
    rw [hc_eq, hu_eq]
    ring
  rw [hid]
  have hpre : 0 < 4 * a ^ 2 * c := by positivity
  have hbr : (1 - 2 * u ^ 2) - c * (1 + u ^ 2) < 0 := by
    have hfac_pos : 0 < 1 + u ^ 2 := by positivity
    rcases le_or_gt (1 / 2 : ℝ) (u ^ 2) with hu_ge | hu_lt
    · have h1 : 1 - 2 * u ^ 2 ≤ 0 := by linarith
      have h2 : 0 < c * (1 + u ^ 2) := mul_pos hc_pos hfac_pos
      linarith
    · have hexp_ge : 1 - u ^ 2 ≤ e := by
        linarith [Real.add_one_le_exp (-u ^ 2)]
      have hrem : 0 ≤ u ^ 2 * (2 - u ^ 2) := mul_nonneg (sq_nonneg u) (by linarith)
      have hpoly : 1 - 2 * u ^ 2 ≤ (1 - u ^ 2) * (1 + u ^ 2) := by
        calc 1 - 2 * u ^ 2 = (1 - u ^ 2) * (1 + u ^ 2) - u ^ 2 * (2 - u ^ 2) := by ring
          _ ≤ (1 - u ^ 2) * (1 + u ^ 2) - 0 := sub_le_sub_left hrem _
          _ = (1 - u ^ 2) * (1 + u ^ 2) := sub_zero _
      have he_ge : 1 - 2 * u ^ 2 ≤ e * (1 + u ^ 2) :=
        le_trans hpoly (mul_le_mul_of_nonneg_right hexp_ge hfac_pos.le)
      have hk_gt1 : 1 < a / Real.sqrt Real.pi := (one_lt_div (by positivity)).mpr ha
      have hefac_pos : 0 < e * (1 + u ^ 2) := mul_pos he_pos hfac_pos
      have hc_gt : e * (1 + u ^ 2) < c * (1 + u ^ 2) := by
        calc e * (1 + u ^ 2)
            = 1 * (e * (1 + u ^ 2)) := (one_mul _).symm
          _ < (a / Real.sqrt Real.pi) * (e * (1 + u ^ 2)) :=
              mul_lt_mul_of_pos_right hk_gt1 hefac_pos
          _ = c * (1 + u ^ 2) := by dsimp [c]; ring
      linarith
  exact mul_neg_of_pos_of_neg hpre hbr

/-- Positive critical point $y_+ = \frac{1}{a}\sqrt{\log(a / \sqrt{\pi})}$ of `erfKernel a` for
$a > \sqrt{\pi}$. -/
noncomputable def erfCritPlus (a : ℝ) : ℝ :=
  (1 / a) * Real.sqrt (Real.log (a / Real.sqrt Real.pi))

/-- Negative critical point $y_- = -y_+$ of `erfKernel a` for $a > \sqrt{\pi}$. -/
noncomputable def erfCritMinus (a : ℝ) : ℝ :=
  -erfCritPlus a

/-- Derivative characterization of `erfKernel a` around $y_- < 0 < y_+$ for $a > \sqrt{\pi}$. -/
theorem deriv_erfKernel_crit_cases {a : ℝ} (ha : Real.sqrt Real.pi < a) :
    0 < erfCritPlus a ∧
      deriv (erfKernel a) (erfCritMinus a) = 1 ∧
      deriv (erfKernel a) (erfCritPlus a) = 1 ∧
      (∀ x < erfCritMinus a, 0 < deriv (erfKernel a) x ∧ deriv (erfKernel a) x < 1) ∧
      (∀ x > erfCritPlus a, 0 < deriv (erfKernel a) x ∧ deriv (erfKernel a) x < 1) ∧
      (∀ x ∈ Set.Ioo (erfCritMinus a) (erfCritPlus a), 1 < deriv (erfKernel a) x) := by
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have ha0 : 0 < a := lt_trans hpi ha
  have hlog : 0 < Real.log (a / Real.sqrt Real.pi) :=
    Real.log_pos ((one_lt_div hpi).mpr ha)
  have hyp_pos : 0 < erfCritPlus a :=
    mul_pos (one_div_pos.mpr ha0) (Real.sqrt_pos.mpr hlog)
  have hsq : (a * erfCritPlus a) ^ 2 = Real.log (a / Real.sqrt Real.pi) := by
    rw [show a * erfCritPlus a = Real.sqrt (Real.log (a / Real.sqrt Real.pi)) by
      rw [erfCritPlus]; field_simp, Real.sq_sqrt hlog.le]
  have hexp_plus : Real.exp (-(a * erfCritPlus a) ^ 2) = Real.sqrt Real.pi / a := by
    rw [hsq, Real.exp_neg, Real.exp_log (div_pos ha0 hpi), inv_div]
  have hd_plus : deriv (erfKernel a) (erfCritPlus a) = 1 := by
    rw [deriv_erfKernel, hexp_plus]
    field_simp
  have hd_minus : deriv (erfKernel a) (erfCritMinus a) = 1 := by
    rw [deriv_erfKernel, erfCritMinus, mul_neg, neg_sq, hexp_plus]
    field_simp
  refine ⟨hyp_pos, hd_minus, hd_plus, ?_, ?_, ?_⟩
  · intro x hx
    rw [deriv_erfKernel]
    have hlt : a * erfCritPlus a < -a * x := by
      have h1 : erfCritPlus a < -x := by
        linarith [show erfCritMinus a = -erfCritPlus a from rfl]
      calc a * erfCritPlus a < a * (-x) := mul_lt_mul_of_pos_left h1 ha0
        _ = -a * x := by ring
    have hsq_gt : (a * erfCritPlus a) ^ 2 < (a * x) ^ 2 := by
      nlinarith [mul_pos ha0 hyp_pos]
    have hexp_lt : Real.exp (-(a * x) ^ 2) < Real.sqrt Real.pi / a := by
      rw [← hexp_plus]
      exact Real.exp_lt_exp.mpr (neg_lt_neg hsq_gt)
    refine ⟨by positivity, ?_⟩
    calc a / Real.sqrt Real.pi * Real.exp (-(a * x) ^ 2)
        < a / Real.sqrt Real.pi * (Real.sqrt Real.pi / a) :=
          mul_lt_mul_of_pos_left hexp_lt (by positivity)
      _ = 1 := by field_simp
  · intro x hx
    rw [deriv_erfKernel]
    have hlt : a * erfCritPlus a < a * x := mul_lt_mul_of_pos_left hx ha0
    have hsq_gt : (a * erfCritPlus a) ^ 2 < (a * x) ^ 2 := by
      nlinarith [mul_pos ha0 hyp_pos]
    have hexp_lt : Real.exp (-(a * x) ^ 2) < Real.sqrt Real.pi / a := by
      rw [← hexp_plus]
      exact Real.exp_lt_exp.mpr (neg_lt_neg hsq_gt)
    refine ⟨by positivity, ?_⟩
    calc a / Real.sqrt Real.pi * Real.exp (-(a * x) ^ 2)
        < a / Real.sqrt Real.pi * (Real.sqrt Real.pi / a) :=
          mul_lt_mul_of_pos_left hexp_lt (by positivity)
      _ = 1 := by field_simp
  · intro x hx
    rw [deriv_erfKernel]
    have hx_abs : |x| < erfCritPlus a := abs_lt.mpr ⟨hx.1, hx.2⟩
    have hax_abs : |a * x| < a * erfCritPlus a := by
      rw [abs_mul, abs_of_pos ha0]; exact mul_lt_mul_of_pos_left hx_abs ha0
    have hsq_lt : (a * x) ^ 2 < (a * erfCritPlus a) ^ 2 := by
      rw [← sq_abs]; nlinarith [abs_nonneg (a * x)]
    have hexp_gt : Real.sqrt Real.pi / a < Real.exp (-(a * x) ^ 2) := by
      rw [← hexp_plus]
      exact Real.exp_lt_exp.mpr (neg_lt_neg hsq_lt)
    calc (1 : ℝ) = a / Real.sqrt Real.pi * (Real.sqrt Real.pi / a) := by field_simp
      _ < a / Real.sqrt Real.pi * Real.exp (-(a * x) ^ 2) :=
          mul_lt_mul_of_pos_left hexp_gt (by positivity)

private theorem one_sub_erfKernel_eq {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) :
    1 - erfKernel a c = (∫ t in Set.Ioi (a * c), Real.exp (-t ^ 2)) / Real.sqrt Real.pi := by
  have hgauss : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t ^ 2) = Real.sqrt Real.pi / 2 := by
    simpa using integral_gaussian_Ioi 1
  have hint_Ioi : IntegrableOn (fun t : ℝ ↦ Real.exp (-t ^ 2)) (Set.Ioi 0) := by
    simpa using (integrable_exp_neg_mul_sq (b := 1) one_pos).integrableOn
  have hac : 0 ≤ a * c := mul_nonneg ha hc
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) (a * c)) (Set.Ioi (a * c)) :=
    Set.Ioc_disjoint_Ioi_same
  have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 (a * c) ∪ Set.Ioi (a * c) := by
    rw [Set.Ioc_union_Ioi (le_max_of_le_right le_rfl), min_eq_left hac]
  have hint1 : IntegrableOn (fun t : ℝ ↦ Real.exp (-t ^ 2)) (Set.Ioc 0 (a * c)) :=
    hint_Ioi.mono_set Set.Ioc_subset_Ioi_self
  have hint2 : IntegrableOn (fun t : ℝ ↦ Real.exp (-t ^ 2)) (Set.Ioi (a * c)) :=
    hint_Ioi.mono_set (Set.Ioi_subset_Ioi hac)
  have hadd : (∫ t in Set.Ioi (0 : ℝ), Real.exp (-t ^ 2)) =
      (∫ t in Set.Ioc (0 : ℝ) (a * c), Real.exp (-t ^ 2)) +
        ∫ t in Set.Ioi (a * c), Real.exp (-t ^ 2) := by
    rw [hunion, MeasureTheory.setIntegral_union hdisj measurableSet_Ioi hint1 hint2]
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  rw [erfKernel_apply, intervalIntegral.integral_of_le hac]
  have hsub : ∫ t in Set.Ioi (a * c), Real.exp (-t ^ 2) =
      Real.sqrt Real.pi / 2 - ∫ t in Set.Ioc (0 : ℝ) (a * c), Real.exp (-t ^ 2) := by linarith
  rw [hsub]
  field_simp
  ring

private theorem integral_Ioi_exp_neg_sq_le {u : ℝ} (hu : 0 < u) :
    ∫ t in Set.Ioi u, Real.exp (-t ^ 2) ≤ Real.exp (-u ^ 2) / u := by
  let F : ℝ → ℝ := fun t ↦ -Real.exp (-u * t) / u
  have hderiv : ∀ t ∈ Set.Ici u, HasDerivAt F (Real.exp (-u * t)) t := by
    intro t _
    have hlin : HasDerivAt (fun s : ℝ ↦ -u * s) (-u) t := by
      simpa using (hasDerivAt_id t).const_mul (-u)
    have hexp := ((Real.hasDerivAt_exp (-u * t)).comp t hlin).neg.div_const u
    have heq : -(Real.exp (-u * t) * -u) / u = Real.exp (-u * t) := by
      field_simp
    exact heq ▸ hexp
  have hint_lin : IntegrableOn (fun t : ℝ ↦ Real.exp (-u * t)) (Set.Ioi u) :=
    integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hu) u
  have htop : Tendsto F atTop (𝓝 0) := by
    have htend : Tendsto (fun t : ℝ ↦ -u * t) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hu)
    have hexp_top : Tendsto (fun t : ℝ ↦ Real.exp (-u * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp htend
    simpa [F] using hexp_top.neg.div_const u
  have hval : ∫ t in Set.Ioi u, Real.exp (-u * t) = Real.exp (-u ^ 2) / u := by
    rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint_lin htop]
    dsimp [F]
    rw [show -u * u = -u ^ 2 by ring]
    ring
  rw [← hval]
  refine MeasureTheory.setIntegral_mono_on ?_ hint_lin measurableSet_Ioi fun t ht ↦ ?_
  · have hint_Ioi : IntegrableOn (fun t : ℝ ↦ Real.exp (-t ^ 2)) (Set.Ioi 0) := by
      simpa using (integrable_exp_neg_mul_sq (b := 1) one_pos).integrableOn
    exact hint_Ioi.mono_set (Set.Ioi_subset_Ioi hu.le)
  · exact Real.exp_le_exp.mpr (by nlinarith [ht.out])

private theorem integral_Ioi_exp_neg_sq_ge {u : ℝ} (hu : 1 ≤ u) :
    Real.exp (-3) * Real.exp (-u ^ 2) / u ≤ ∫ t in Set.Ioi u, Real.exp (-t ^ 2) := by
  have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu
  have hint_Ioi : IntegrableOn (fun t : ℝ ↦ Real.exp (-t ^ 2)) (Set.Ioi u) := by
    have h0 : IntegrableOn (fun t : ℝ ↦ Real.exp (-t ^ 2)) (Set.Ioi 0) := by
      simpa using (integrable_exp_neg_mul_sq (b := 1) one_pos).integrableOn
    exact h0.mono_set (Set.Ioi_subset_Ioi hu_pos.le)
  have h_ioc := MeasureTheory.setIntegral_ge_of_const_le_real
    (c := Real.exp (-(u ^ 2 + 3))) measurableSet_Ioc measure_Ioc_lt_top.ne
    (fun t ht ↦ by
      have hinv : 1 / u ≤ 1 := div_le_one_of_le₀ hu hu_pos.le
      have hsq : t ^ 2 ≤ u ^ 2 + 3 := by
        have h1 : t ^ 2 ≤ (u + 1 / u) ^ 2 :=
          sq_le_sq' (by linarith [ht.1, one_div_pos.mpr hu_pos]) ht.2
        have h2 : (u + 1 / u) ^ 2 = u ^ 2 + 2 + (1 / u) ^ 2 := by
          field_simp; ring
        have h3 : (1 / u) ^ 2 ≤ 1 := by nlinarith [one_div_pos.mpr hu_pos]
        linarith
      exact Real.exp_le_exp.mpr (by linarith))
    (hint_Ioi.mono_set Set.Ioc_subset_Ioi_self)
  rw [Real.volume_real_Ioc_of_le (by linarith [one_div_pos.mpr hu_pos]),
    show u + 1 / u - u = 1 / u by ring] at h_ioc
  have h_le : (∫ t in Set.Ioc u (u + 1 / u), Real.exp (-t ^ 2)) ≤
      ∫ t in Set.Ioi u, Real.exp (-t ^ 2) :=
    MeasureTheory.setIntegral_mono_set hint_Ioi
      (ae_of_all _ fun t ↦ (Real.exp_pos _).le) Set.Ioc_subset_Ioi_self.eventuallySubset
  have heq : 1 / u * Real.exp (-(u ^ 2 + 3)) = Real.exp (-3) * Real.exp (-u ^ 2) / u := by
    rw [show -(u ^ 2 + 3) = -3 + -u ^ 2 by ring, Real.exp_add]
    ring
  linarith

private theorem erfKernel_tail_lt_of_C {n : ℕ} {a x : ℝ}
    (hn_pos : (0 : ℝ) < (n : ℝ)) (ha_gt1 : 1 < a)
    (ha_C : 128 * (n : ℝ) ^ 6 / (Real.sqrt Real.pi * Real.exp (-3)) ≤ a)
    (hx : x < -(1 / (2 * (n : ℝ)))) :
    erfKernel a x < (Real.exp (-3) / a ^ 2) / (2 * (n : ℝ)) := by
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have ha_pos : 0 < a := zero_lt_one.trans ha_gt1
  set c := -x
  have hc_gt : 1 / (2 * (n : ℝ)) < c := by linarith
  have hc_pos : 0 < c := lt_trans (by positivity) hc_gt
  set w := a * c
  have hw_gt : a / (2 * (n : ℝ)) < w := by
    dsimp [w]
    calc a / (2 * (n : ℝ)) = a * (1 / (2 * (n : ℝ))) := by ring
      _ < a * c := mul_lt_mul_of_pos_left hc_gt ha_pos
  have hw_pos : 0 < w := lt_trans (by positivity) hw_gt
  have h1 : erfKernel a x = 1 - erfKernel a c := by
    have hsym := erfKernel_neg_add_self a c
    have hxc : -c = x := neg_neg x
    rw [hxc] at hsym
    linarith
  have h2 : 1 - erfKernel a c ≤ Real.exp (-w ^ 2) / (Real.sqrt Real.pi * w) := by
    rw [one_sub_erfKernel_eq ha_pos.le hc_pos.le]
    calc (∫ t in Set.Ioi w, Real.exp (-t ^ 2)) / Real.sqrt Real.pi
        ≤ (Real.exp (-w ^ 2) / w) / Real.sqrt Real.pi :=
          div_le_div_of_nonneg_right (integral_Ioi_exp_neg_sq_le hw_pos) hpi.le
      _ = Real.exp (-w ^ 2) / (Real.sqrt Real.pi * w) := by ring
  have hexp_w2 : w ^ 4 / 2 < Real.exp (w ^ 2) := by
    have hsum := Real.sum_le_exp_of_nonneg (sq_nonneg w) 3
    simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, pow_zero,
      Nat.factorial, Nat.cast_one, ne_eq, one_ne_zero, not_false_eq_true, div_self, pow_one,
      Nat.succ_eq_add_one, zero_add, mul_one, div_one, Nat.reduceAdd, Nat.cast_ofNat] at hsum
    rw [show (w ^ 2) ^ 2 = w ^ 4 by ring] at hsum
    linarith [sq_nonneg w]
  have h3 : Real.exp (-w ^ 2) / (Real.sqrt Real.pi * w) < 2 / (Real.sqrt Real.pi * w ^ 5) := by
    have hexp_inv : Real.exp (-w ^ 2) < 2 / w ^ 4 := by
      rw [Real.exp_neg, lt_div_iff₀ (by positivity)]
      calc (Real.exp (w ^ 2))⁻¹ * w ^ 4
          < (w ^ 4 / 2)⁻¹ * w ^ 4 :=
            mul_lt_mul_of_pos_right (inv_strictAnti₀ (by positivity) hexp_w2) (by positivity)
        _ = 2 := by field_simp
    calc Real.exp (-w ^ 2) / (Real.sqrt Real.pi * w)
        < (2 / w ^ 4) / (Real.sqrt Real.pi * w) :=
          div_lt_div_of_pos_right hexp_inv (by positivity)
      _ = 2 / (Real.sqrt Real.pi * w ^ 5) := by ring
  have h4 : 2 / (Real.sqrt Real.pi * w ^ 5) < 64 * (n : ℝ) ^ 5 / (Real.sqrt Real.pi * a ^ 5) := by
    have hw5 : (a / (2 * (n : ℝ))) ^ 5 < w ^ 5 :=
      pow_lt_pow_left₀ hw_gt (by positivity) (by norm_num)
    calc 2 / (Real.sqrt Real.pi * w ^ 5)
        < 2 / (Real.sqrt Real.pi * (a / (2 * (n : ℝ))) ^ 5) :=
          div_lt_div_of_pos_left (by norm_num) (by positivity)
            (mul_lt_mul_of_pos_left hw5 hpi)
      _ = 64 * (n : ℝ) ^ 5 / (Real.sqrt Real.pi * a ^ 5) := by field_simp; ring
  have h5 : 64 * (n : ℝ) ^ 5 / (Real.sqrt Real.pi * a ^ 5) ≤
      (Real.exp (-3) / a ^ 2) / (2 * (n : ℝ)) := by
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have hC_mul : 128 * (n : ℝ) ^ 6 ≤ a * (Real.sqrt Real.pi * Real.exp (-3)) :=
      (div_le_iff₀ (by positivity)).mp ha_C
    have ha_le_a3 : a ≤ a ^ 3 := by
      calc a = a * 1 := (mul_one a).symm
        _ ≤ a * a ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith only [ha_gt1]) ha_pos.le
        _ = a ^ 3 := by ring
    have ha3_le_a5 : a ^ 3 ≤ a ^ 5 := by
      calc a ^ 3 = a * a ^ 2 := by ring
        _ ≤ a ^ 3 * a ^ 2 := mul_le_mul_of_nonneg_right ha_le_a3 (sq_nonneg a)
        _ = a ^ 5 := by ring
    calc 64 * (n : ℝ) ^ 5 * (a ^ 2 * (2 * (n : ℝ)))
        = 128 * (n : ℝ) ^ 6 * a ^ 2 := by ring
      _ ≤ a * (Real.sqrt Real.pi * Real.exp (-3)) * a ^ 2 :=
          mul_le_mul_of_nonneg_right hC_mul (by positivity)
      _ = Real.exp (-3) * Real.sqrt Real.pi * a ^ 3 := by ring
      _ ≤ Real.exp (-3) * Real.sqrt Real.pi * a ^ 5 :=
          mul_le_mul_of_nonneg_left ha3_le_a5 (by positivity)
      _ = Real.exp (-3) * (Real.sqrt Real.pi * a ^ 5) := by ring
  linarith

private theorem erfKernel_neg_lt_one_div {n : ℕ} {a z : ℝ}
    (hn_pos : (0 : ℝ) < (n : ℝ)) (ha_sq : (8 * (n : ℝ)) ^ 2 ≤ a)
    (hz : 1 / (n : ℝ) ≤ z) :
    erfKernel a (-z) < 1 / (n : ℝ) := by
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hpi_gt1 : 1 < Real.sqrt Real.pi :=
    (Real.lt_sqrt zero_le_one).mpr (by linarith [Real.pi_gt_three])
  have ha_pos : 0 < a := lt_of_lt_of_le (by positivity) ha_sq
  have hz_pos : 0 < z := lt_of_lt_of_le (by positivity) hz
  set w := a * z
  have hw_ge : a / (n : ℝ) ≤ w := by
    dsimp [w]
    calc a / (n : ℝ) = a * (1 / (n : ℝ)) := by ring
      _ ≤ a * z := mul_le_mul_of_nonneg_left hz ha_pos.le
  have hw_pos : 0 < w := lt_of_lt_of_le (by positivity) hw_ge
  have h1 : erfKernel a (-z) = 1 - erfKernel a z := by
    linarith [erfKernel_neg_add_self a z]
  have h2 : 1 - erfKernel a z ≤ Real.exp (-w ^ 2) / (Real.sqrt Real.pi * w) := by
    rw [one_sub_erfKernel_eq ha_pos.le hz_pos.le]
    calc (∫ t in Set.Ioi w, Real.exp (-t ^ 2)) / Real.sqrt Real.pi
        ≤ (Real.exp (-w ^ 2) / w) / Real.sqrt Real.pi :=
          div_le_div_of_nonneg_right (integral_Ioi_exp_neg_sq_le hw_pos) hpi.le
      _ = Real.exp (-w ^ 2) / (Real.sqrt Real.pi * w) := by ring
  have hexp_le1 : Real.exp (-w ^ 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith only [sq_nonneg w])
  have h3 : Real.exp (-w ^ 2) / (Real.sqrt Real.pi * w) ≤ 1 / (Real.sqrt Real.pi * w) :=
    div_le_div_of_nonneg_right hexp_le1 (by positivity)
  have h4 : 1 / (Real.sqrt Real.pi * w) < 1 / (n : ℝ) := by
    rw [div_lt_div_iff₀ (by positivity) hn_pos, one_mul, one_mul]
    have hn_lt_w : (n : ℝ) < w := by
      have h1' : (n : ℝ) < a / (n : ℝ) :=
        (lt_div_iff₀ hn_pos).mpr (by nlinarith only [ha_sq, hn_pos])
      linarith
    calc (n : ℝ) = 1 * (n : ℝ) := (one_mul _).symm
      _ < Real.sqrt Real.pi * (n : ℝ) := mul_lt_mul_of_pos_right hpi_gt1 hn_pos
      _ < Real.sqrt Real.pi * w := mul_lt_mul_of_pos_left hn_lt_w hpi
  linarith

/-- **Remark 4.1**: for every coprime $0 < k < n$, `erfKernel a` with $b = k/n$ belongs to
$\mathfrak{F}$ for all sufficiently large $a$. -/
theorem exists_erfKernel_isRotationMimickingMap {k n : ℕ}
    (hk : 0 < k) (hkn : k < n) (hcop : Nat.Coprime k n) :
    ∃ a₀ : ℝ, Real.sqrt Real.pi < a₀ ∧ ∀ a ≥ a₀, ∃ ε > 0,
      IsRotationMimickingMap k n (erfKernel a) (erfCritMinus a) (erfCritPlus a) ε := by
  obtain ⟨hn_ge2, hn_pos, hb_ge, h1b_ge⟩ := unit_fraction_rotation_bounds hk hkn
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hpi_gt1 : 1 < Real.sqrt Real.pi :=
    (Real.lt_sqrt zero_le_one).mpr (by linarith [Real.pi_gt_three])
  set b : ℝ := (k : ℝ) / (n : ℝ)
  set C : ℝ := 128 * (n : ℝ) ^ 6 / (Real.sqrt Real.pi * Real.exp (-3))
  refine ⟨max (3 * Real.sqrt Real.pi) (max ((8 * (n : ℝ)) ^ 2) C),
    lt_of_lt_of_le (by linarith) (le_max_left _ _), fun a ha0 ↦ ?_⟩
  have ha_3pi : 3 * Real.sqrt Real.pi ≤ a := le_trans (le_max_left _ _) ha0
  have ha_pi : Real.sqrt Real.pi < a := by linarith
  have ha_gt1 : 1 < a := lt_trans hpi_gt1 ha_pi
  have ha_pos : 0 < a := zero_lt_one.trans ha_gt1
  have ha_sq : (8 * (n : ℝ)) ^ 2 ≤ a :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) ha0
  have ha_C : C ≤ a := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) ha0
  have hsqrt_ge : 8 * (n : ℝ) ≤ Real.sqrt a := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 8 * (n : ℝ))]
    exact Real.sqrt_le_sqrt ha_sq
  have ha_ge_8n : 8 * (n : ℝ) ≤ a := by nlinarith only [hn_ge2, ha_sq]
  have hdc := deriv_erfKernel_crit_cases ha_pi
  set u := a * erfCritPlus a
  have hu_eq : u = Real.sqrt (Real.log (a / Real.sqrt Real.pi)) := by
    dsimp [u, erfCritPlus]; field_simp
  have hu_gt1 : 1 < u := by
    rw [hu_eq, Real.lt_sqrt zero_le_one, one_pow]
    have hexp_lt3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hdiv_gt : Real.exp 1 < a / Real.sqrt Real.pi := by
      rw [lt_div_iff₀ hpi]; nlinarith only [hexp_lt3, ha_3pi, hpi]
    simpa using Real.log_lt_log (Real.exp_pos 1) hdiv_gt
  have hu_pos : 0 < u := zero_lt_one.trans hu_gt1
  have hu_lt_sqrt : u < Real.sqrt a := by
    rw [hu_eq]
    refine Real.sqrt_lt_sqrt (Real.log_nonneg (by rw [le_div_iff₀ hpi]; linarith)) ?_
    have h1 : Real.log (a / Real.sqrt Real.pi) ≤ a / Real.sqrt Real.pi - 1 :=
      Real.log_le_sub_one_of_pos (div_pos ha_pos hpi)
    have h2 : a / Real.sqrt Real.pi < a := div_lt_self ha_pos hpi_gt1
    linarith
  have hu_lt_a : u < a := by
    have hsqrt_le_a : Real.sqrt a ≤ a := by
      rw [Real.sqrt_le_left ha_pos.le]; nlinarith only [ha_gt1]
    exact lt_of_lt_of_le hu_lt_sqrt hsqrt_le_a
  have hyp_lt_8n : erfCritPlus a < 1 / (8 * (n : ℝ)) := by
    have h1 : erfCritPlus a < Real.sqrt a / a := by
      calc erfCritPlus a = u / a := by dsimp [u]; field_simp
        _ < Real.sqrt a / a := div_lt_div_of_pos_right hu_lt_sqrt ha_pos
    have h2 : Real.sqrt a / a = 1 / Real.sqrt a := by
      rw [div_eq_div_iff ha_pos.ne' (Real.sqrt_ne_zero'.mpr ha_pos), one_mul,
        Real.mul_self_sqrt ha_pos.le]
    have h3 : 1 / Real.sqrt a ≤ 1 / (8 * (n : ℝ)) :=
      one_div_le_one_div_of_le (by positivity) hsqrt_ge
    linarith
  have hexp_u2 : Real.exp (-u ^ 2) = Real.sqrt Real.pi / a := by
    have hlog_pos : 0 < Real.log (a / Real.sqrt Real.pi) :=
      Real.log_pos ((one_lt_div hpi).mpr ha_pi)
    have hsq_u : u ^ 2 = Real.log (a / Real.sqrt Real.pi) := by
      rw [hu_eq, Real.sq_sqrt hlog_pos.le]
    rw [hsq_u, Real.exp_neg, Real.exp_log (div_pos ha_pos hpi), inv_div]
  have h1g_eq : 1 - erfKernel a (erfCritPlus a) =
      (∫ t in Set.Ioi u, Real.exp (-t ^ 2)) / Real.sqrt Real.pi :=
    one_sub_erfKernel_eq ha_pos.le hdc.1.le
  have h1g_lt_8n : 1 - erfKernel a (erfCritPlus a) < 1 / (8 * (n : ℝ)) := by
    rw [h1g_eq]
    have hup := integral_Ioi_exp_neg_sq_le hu_pos
    have h1 : (∫ t in Set.Ioi u, Real.exp (-t ^ 2)) / Real.sqrt Real.pi ≤ 1 / (a * u) := by
      calc (∫ t in Set.Ioi u, Real.exp (-t ^ 2)) / Real.sqrt Real.pi
          ≤ (Real.exp (-u ^ 2) / u) / Real.sqrt Real.pi := div_le_div_of_nonneg_right hup hpi.le
        _ = 1 / (a * u) := by rw [hexp_u2]; field_simp
    have h2 : 1 / (a * u) < 1 / a :=
      one_div_lt_one_div_of_lt ha_pos (by nlinarith only [ha_pos, hu_gt1])
    have h3 : 1 / a ≤ 1 / (8 * (n : ℝ)) :=
      one_div_le_one_div_of_le (by positivity) ha_ge_8n
    linarith
  set τ : ℝ := Real.exp (-3) / a ^ 2
  have hτ_pos : 0 < τ := by positivity
  have h1g_gt_τ : τ < 1 - erfKernel a (erfCritPlus a) := by
    rw [h1g_eq]
    have hlo := integral_Ioi_exp_neg_sq_ge hu_gt1.le
    have h1 : Real.exp (-3) / (a * u) ≤
        (∫ t in Set.Ioi u, Real.exp (-t ^ 2)) / Real.sqrt Real.pi := by
      calc Real.exp (-3) / (a * u)
          = (Real.exp (-3) * Real.exp (-u ^ 2) / u) / Real.sqrt Real.pi := by
              rw [hexp_u2]; field_simp
        _ ≤ (∫ t in Set.Ioi u, Real.exp (-t ^ 2)) / Real.sqrt Real.pi :=
            div_le_div_of_nonneg_right hlo hpi.le
    have h2 : τ < Real.exp (-3) / (a * u) := by
      calc τ = Real.exp (-3) / (a * a) := by dsimp [τ]; ring
        _ < Real.exp (-3) / (a * u) :=
            div_lt_div_of_pos_left (Real.exp_pos (-3)) (mul_pos ha_pos hu_pos)
              (mul_lt_mul_of_pos_left hu_lt_a ha_pos)
    linarith
  have hM_gt_τ : τ < 1 / (2 * (n : ℝ)) -
      (1 - erfKernel a (erfCritPlus a) + erfCritPlus a) := by
    have hsub : 1 / (2 * (n : ℝ)) - (1 / (8 * (n : ℝ)) + 1 / (8 * (n : ℝ))) =
        1 / (4 * (n : ℝ)) := by field_simp; ring
    have h1 : 1 / (4 * (n : ℝ)) <
        1 / (2 * (n : ℝ)) - (1 - erfKernel a (erfCritPlus a) + erfCritPlus a) := by linarith
    have hexp3_lt : Real.exp (-3) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    have ha2_gt : 4 * (n : ℝ) < a ^ 2 := by nlinarith only [ha_gt1, ha_ge_8n, hn_pos]
    have h2 : τ < 1 / (4 * (n : ℝ)) := by
      calc τ = Real.exp (-3) / a ^ 2 := rfl
        _ < 1 / a ^ 2 := div_lt_div_of_pos_right hexp3_lt (sq_pos_of_pos ha_pos)
        _ < 1 / (4 * (n : ℝ)) := one_div_lt_one_div_of_lt (by positivity) ha2_gt
    linarith
  have htail : ∀ x < -(1 / (2 * (n : ℝ))), erfKernel a x < τ / (2 * (n : ℝ)) :=
    fun x hx ↦ erfKernel_tail_lt_of_C hn_pos ha_gt1 ha_C hx
  have hsmall_n : ∀ z : ℝ, 1 / (n : ℝ) ≤ z → erfKernel a (-z) < 1 / (n : ℝ) :=
    fun z hz ↦ erfKernel_neg_lt_one_div hn_pos ha_sq hz
  have hgb1 : erfKernel a (b - 1) < b := by
    rw [show b - 1 = -(1 - b) by ring]
    exact lt_of_lt_of_le (hsmall_n (1 - b) h1b_ge) hb_ge
  have hgb : b < erfKernel a b := by
    have hneg_lt : erfKernel a (-b) < 1 - b := lt_of_lt_of_le (hsmall_n b hb_ge) h1b_ge
    linarith [erfKernel_neg_add_self a b]
  exact of_symmetric_kernel_bounds hk hkn hcop (erfKernel_mem_Ioo a) (contDiff_erfKernel a 3)
    (hasNegSchwarzianOn_intervalMap_erfKernel b ha_pi) (erfKernel_neg_add_self a) hdc.1
    hyp_lt_8n hdc.2.1 hdc.2.2.1 hdc.2.2.2.1 hdc.2.2.2.2.1 hdc.2.2.2.2.2
    h1g_gt_τ hM_gt_τ hτ_pos htail hgb1 hgb

end Papers.arxiv_2411_01495

