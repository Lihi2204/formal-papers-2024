module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giacomo Borghi, Hui Huang, Jinniao Qiu, "A
   Particle Consensus Approach to Solving Nonconvex-Nonconcave Min-Max Problems",
   arXiv:2407.17373v1, https://arxiv.org/abs/2407.17373, DOI: https://doi.org/10.1137/25m1766760.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Smooth Tensor-Product Mollifier and Generator Lower Bounds for Min-Max CBO

Formalizes the compactly supported smooth mollifier $\phi_r^{\bar y}(x, y)$ on
$\mathbb{R}^d \times \mathbb{R}^d$, its one-dimensional factor, exact first and second
derivatives, uniform derivative bounds, and the three-region pointwise generator lower bound
underlying the positive-mass propagation estimate in consensus-based min-max optimization.

## Main declarations

- **One-dimensional mollifier factor**:
  - `Papers.«arxiv-2407.17373».mollifier1D`, `mollifier1D_def`, `mollifier1D_apply`,
    `mollifier1D_eq_exp`, `mollifier1D_eq_zero_of_ge`, `mollifier1D_nonneg`,
    `mollifier1D_le_one`, `mollifier1D_center`, `mollifier1D_pos_iff`.
  - `contDiff_mollifier1D`, `contDiff_two_mollifier1D`, `deriv_mollifier1D_eq`,
    `deriv_mollifier1D_eq_zero_of_ge`, `deriv_deriv_mollifier1D_eq`,
    `deriv_deriv_mollifier1D_eq_zero_of_ge`, `exists_bound_deriv_mollifier1D`,
    `exists_bound_deriv_deriv_mollifier1D`.
- **Full $2d$-dimensional tensor-product mollifier**:
  - `Papers.«arxiv-2407.17373».mollifier`, `mollifier_def`, `mollifier_apply`,
    `mollifier_nonneg`, `mollifier_le_one`, `mollifier_center`,
    `mollifier_eq_zero_of_exists_ge_left`, `mollifier_eq_zero_of_exists_ge_right`,
    `mollifier_le_indicator_prod`, `continuous_mollifier`.
- **Three-region pointwise generator lower bound**:
  - `Papers.«arxiv-2407.17373».mollifierGen1D`, `mollifierGen1D_def`, `mollifierGen1D_apply`,
    `Papers.«arxiv-2407.17373».mollifierDecayRate1D`, `mollifierDecayRate1D_def`,
    `mollifierDecayRate1D_apply`, `mollifierDecayRate1D_pos`,
    `Papers.«arxiv-2407.17373».mollifierDecayRate`, `mollifierDecayRate_def`,
    `mollifierDecayRate_apply`, `mollifierDecayRate_nonneg`, `mollifierDecayRate_pos`,
    `mollifierGen1D_ge_neg_mul`, `mollifierGen_sum_ge_neg_mul`.

## Source correspondence

- `moli` (`CBO_for_MinMax_Problems.tex`): `mollifier1D`, `mollifier`,
  `deriv_mollifier1D_eq`, `deriv_deriv_mollifier1D_eq`, `mollifier_le_indicator_prod`.
- `propositive` & Appendix (`CBO_for_MinMax_Problems.tex`, lines 1063--1153):
  `mollifierGen1D`, `mollifierDecayRate1D`, `mollifierDecayRate`,
  `mollifierGen1D_ge_neg_mul`, `mollifierGen_sum_ge_neg_mul`.
-/

public section

open Filter Set
open scoped BigOperators ContDiff Topology

namespace Papers.arxiv_2407_17373

/-! ### One-Dimensional Mollifier Factor -/

section Mollifier1D

/-- One-dimensional smooth bump factor
`u ↦ exp (1 - r ^ 2 / (r ^ 2 - (u - a) ^ 2))` for `|u - a| < r` and `0` otherwise,
written via `expNegInvGlue` so that smoothness across `|u - a| = r` is automatic. -/
@[expose] noncomputable def mollifier1D (r a u : ℝ) : ℝ :=
  Real.exp 1 * expNegInvGlue ((r ^ 2 - (u - a) ^ 2) / r ^ 2)

lemma mollifier1D_def (r a u : ℝ) :
    mollifier1D r a u = Real.exp 1 * expNegInvGlue ((r ^ 2 - (u - a) ^ 2) / r ^ 2) :=
  rfl

@[simp, grind =]
lemma mollifier1D_apply (r a u : ℝ) :
    mollifier1D r a u = Real.exp 1 * expNegInvGlue ((r ^ 2 - (u - a) ^ 2) / r ^ 2) :=
  rfl

private lemma sub_sq_pos_of_abs_lt {r a u : ℝ} (hr : 0 < r) (hu : |u - a| < r) :
    0 < r ^ 2 - (u - a) ^ 2 := by
  have hsq : (u - a) ^ 2 < r ^ 2 := by
    rw [← sq_abs (u - a)]
    exact sq_lt_sq₀ (abs_nonneg _) hr.le |>.mpr hu
  linarith

private lemma sub_sq_nonpos_of_ge {r a u : ℝ} (hr : 0 < r) (hu : r ≤ |u - a|) :
    r ^ 2 - (u - a) ^ 2 ≤ 0 := by
  have hsq : r ^ 2 ≤ (u - a) ^ 2 := by
    rw [← sq_abs (u - a)]
    exact sq_le_sq₀ hr.le (abs_nonneg _) |>.mpr hu
  linarith

/-- Explicit exponential formula for `mollifier1D` on the open interval `|u - a| < r`. -/
theorem mollifier1D_eq_exp {r a u : ℝ} (hr : 0 < r) (hu : |u - a| < r) :
    mollifier1D r a u = Real.exp (1 - r ^ 2 / (r ^ 2 - (u - a) ^ 2)) := by
  have harg : 0 < (r ^ 2 - (u - a) ^ 2) / r ^ 2 :=
    div_pos (sub_sq_pos_of_abs_lt hr hu) (sq_pos_of_pos hr)
  rw [mollifier1D_def, expNegInvGlue, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr harg)),
    ← Real.exp_add]
  congr 1
  rw [inv_div]
  ring

/-- `mollifier1D r a u` vanishes whenever `r ≤ |u - a|`. -/
theorem mollifier1D_eq_zero_of_ge {r a u : ℝ} (hr : 0 < r) (hu : r ≤ |u - a|) :
    mollifier1D r a u = 0 := by
  have harg : (r ^ 2 - (u - a) ^ 2) / r ^ 2 ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_sq_nonpos_of_ge hr hu) (sq_nonneg r)
  rw [mollifier1D_def, expNegInvGlue.zero_of_nonpos harg, mul_zero]

/-- `mollifier1D` is everywhere nonnegative. -/
theorem mollifier1D_nonneg (r a u : ℝ) : 0 ≤ mollifier1D r a u :=
  mul_nonneg (Real.exp_pos 1).le (expNegInvGlue.nonneg _)

/-- At its center `u = a`, `mollifier1D r a a = 1` for every `r > 0`. -/
theorem mollifier1D_center {r : ℝ} (hr : 0 < r) (a : ℝ) : mollifier1D r a a = 1 := by
  rw [mollifier1D_eq_exp hr (by simpa using hr)]
  have hr2 : r ^ 2 ≠ 0 := (sq_pos_of_pos hr).ne'
  simp [hr2]

/-- `mollifier1D r a u` is bounded above by `1` for every `r > 0`. -/
theorem mollifier1D_le_one {r : ℝ} (hr : 0 < r) (a u : ℝ) : mollifier1D r a u ≤ 1 := by
  have hle : (r ^ 2 - (u - a) ^ 2) / r ^ 2 ≤ (r ^ 2 - (a - a) ^ 2) / r ^ 2 :=
    div_le_div_of_nonneg_right (by linarith [sq_nonneg (u - a)]) (sq_nonneg r)
  calc
    mollifier1D r a u ≤ mollifier1D r a a :=
      mul_le_mul_of_nonneg_left (expNegInvGlue.monotone hle) (Real.exp_pos 1).le
    _ = 1 := mollifier1D_center hr a

/-- For `r > 0`, `mollifier1D r a u` is strictly positive if and only if `|u - a| < r`. -/
theorem mollifier1D_pos_iff {r a u : ℝ} (hr : 0 < r) :
    0 < mollifier1D r a u ↔ |u - a| < r := by
  refine ⟨fun hpos ↦ by_contra fun hge ↦ ?_, fun hu ↦ ?_⟩
  · push Not at hge
    exact lt_irrefl 0 (mollifier1D_eq_zero_of_ge hr hge ▸ hpos)
  · rw [mollifier1D_eq_exp hr hu]
    exact Real.exp_pos _

/-- `mollifier1D r a` is infinitely differentiable (`C^∞`) on `ℝ`. -/
theorem contDiff_mollifier1D (r a : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (mollifier1D r a) := by
  have hinner : ContDiff ℝ (⊤ : ℕ∞) (fun u : ℝ ↦ (r ^ 2 - (u - a) ^ 2) / r ^ 2) :=
    (contDiff_const.sub ((contDiff_id.sub contDiff_const).pow 2)).div_const (r ^ 2)
  exact contDiff_const.mul (expNegInvGlue.contDiff.comp hinner)

/-- `mollifier1D r a` is twice continuously differentiable (`C^2`) on `ℝ`. -/
theorem contDiff_two_mollifier1D (r a : ℝ) : ContDiff ℝ 2 (mollifier1D r a) :=
  (contDiff_mollifier1D r a).of_le (by simp)

private lemma hasDerivAt_mollifier1D_of_abs_lt {r a u : ℝ} (hr : 0 < r) (hu : |u - a| < r) :
    HasDerivAt (mollifier1D r a)
      (-2 * r ^ 2 * ((u - a) / (r ^ 2 - (u - a) ^ 2) ^ 2) * mollifier1D r a u) u := by
  have hden_ne : r ^ 2 - (u - a) ^ 2 ≠ 0 := (sub_sq_pos_of_abs_lt hr hu).ne'
  have hev : mollifier1D r a =ᶠ[𝓝 u]
      fun t : ℝ ↦ Real.exp (1 - r ^ 2 / (r ^ 2 - (t - a) ^ 2)) := by
    have hopen : IsOpen {t : ℝ | |t - a| < r} :=
      isOpen_lt (continuous_id.sub continuous_const).abs continuous_const
    filter_upwards [hopen.mem_nhds hu] with t ht using mollifier1D_eq_exp hr ht
  have hsub : HasDerivAt (fun t : ℝ ↦ t - a) 1 u := (hasDerivAt_id u).sub_const a
  have hdenom := (hasDerivAt_const u (r ^ 2)).fun_sub (hsub.fun_pow 2)
  have hquot := (hasDerivAt_const u (r ^ 2)).fun_div hdenom hden_ne
  have hexpArg := (hasDerivAt_const u (1 : ℝ)).fun_sub hquot
  have hderiv := (hexpArg.exp).congr_of_eventuallyEq hev
  rw [← mollifier1D_eq_exp hr hu] at hderiv
  convert hderiv using 1
  simp only [Nat.reduceSub, pow_one, mul_one, zero_mul, zero_sub, Nat.cast_ofNat]
  ring

/-- First derivative formula for `mollifier1D r a` on the open support `|u - a| < r`. -/
theorem deriv_mollifier1D_eq {r a u : ℝ} (hr : 0 < r) (hu : |u - a| < r) :
    deriv (mollifier1D r a) u =
      -2 * r ^ 2 * ((u - a) / (r ^ 2 - (u - a) ^ 2) ^ 2) * mollifier1D r a u :=
  (hasDerivAt_mollifier1D_of_abs_lt hr hu).deriv

private lemma eq_zero_of_continuous_zero_outside {f : ℝ → ℝ} {r a u : ℝ}
    (hf : Continuous f) (hzero : ∀ y, r < |y - a| → f y = 0) (hu : r ≤ |u - a|) :
    f u = 0 := by
  rcases eq_or_lt_of_le hu with heq | hgt
  · rcases eq_or_eq_neg_of_abs_eq heq.symm with hpos | hneg
    · rw [show u = a + r by linarith]
      exact tendsto_nhds_unique (l := 𝓝[>] (a + r)) hf.continuousAt.continuousWithinAt
        (tendsto_const_nhds.congr' (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun y hy ↦
          (hzero y ((by linarith [show a + r < y from hy] : r < y - a).trans_le
            (le_abs_self _))).symm))
    · rw [show u = a - r by linarith]
      exact tendsto_nhds_unique (l := 𝓝[<] (a - r)) hf.continuousAt.continuousWithinAt
        (tendsto_const_nhds.congr' (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun y hy ↦
          (hzero y ((by linarith [show y < a - r from hy] : r < -(y - a)).trans_le
            (neg_le_abs _))).symm))
  · exact hzero u hgt

/-- First derivative of `mollifier1D r a` vanishes outside the open support (`r ≤ |u - a|`). -/
theorem deriv_mollifier1D_eq_zero_of_ge {r a u : ℝ} (hr : 0 < r) (hu : r ≤ |u - a|) :
    deriv (mollifier1D r a) u = 0 := by
  have hcont : Continuous (deriv (mollifier1D r a)) :=
    (contDiff_two_mollifier1D r a).continuous_deriv (by norm_num)
  refine eq_zero_of_continuous_zero_outside hcont (fun y hy ↦ ?_) hu
  have hopen : IsOpen {t : ℝ | r < |t - a|} :=
    isOpen_lt continuous_const (continuous_id.sub continuous_const).abs
  have heq : mollifier1D r a =ᶠ[𝓝 y] fun _ : ℝ ↦ (0 : ℝ) := by
    filter_upwards [hopen.mem_nhds hy] with t ht using mollifier1D_eq_zero_of_ge hr ht.le
  rw [heq.deriv_eq, deriv_const]

/-- Second derivative formula for `mollifier1D r a` on the open support `|u - a| < r`. -/
theorem deriv_deriv_mollifier1D_eq {r a u : ℝ} (hr : 0 < r) (hu : |u - a| < r) :
    deriv (deriv (mollifier1D r a)) u =
      2 * r ^ 2 *
        ((2 * (2 * (u - a) ^ 2 - r ^ 2) * (u - a) ^ 2 - (r ^ 2 - (u - a) ^ 2) ^ 2) /
          (r ^ 2 - (u - a) ^ 2) ^ 4) *
        mollifier1D r a u := by
  have hden_ne : r ^ 2 - (u - a) ^ 2 ≠ 0 := (sub_sq_pos_of_abs_lt hr hu).ne'
  have hev : deriv (mollifier1D r a) =ᶠ[𝓝 u]
      fun t : ℝ ↦ -2 * r ^ 2 * ((t - a) / (r ^ 2 - (t - a) ^ 2) ^ 2) * mollifier1D r a t := by
    have hopen : IsOpen {t : ℝ | |t - a| < r} :=
      isOpen_lt (continuous_id.sub continuous_const).abs continuous_const
    filter_upwards [hopen.mem_nhds hu] with t ht using deriv_mollifier1D_eq hr ht
  have hsub : HasDerivAt (fun t : ℝ ↦ t - a) 1 u := (hasDerivAt_id u).sub_const a
  have hdenom2 := ((hasDerivAt_const u (r ^ 2)).fun_sub (hsub.fun_pow 2)).fun_pow 2
  have hquot := hsub.fun_div hdenom2 (pow_ne_zero 2 hden_ne)
  have hfactor := hquot.const_mul (-2 * r ^ 2)
  have hprod := (hfactor.fun_mul (hasDerivAt_mollifier1D_of_abs_lt hr hu)).congr_of_eventuallyEq hev
  rw [hprod.deriv]
  simp only [Nat.reduceSub, pow_one, mul_one, zero_sub, Nat.cast_ofNat]
  field_simp [hden_ne]
  ring

/-- Second derivative of `mollifier1D r a` vanishes outside the open support (`r ≤ |u - a|`). -/
theorem deriv_deriv_mollifier1D_eq_zero_of_ge {r a u : ℝ} (hr : 0 < r) (hu : r ≤ |u - a|) :
    deriv (deriv (mollifier1D r a)) u = 0 := by
  have hcd3 : ContDiff ℝ 3 (mollifier1D r a) := (contDiff_mollifier1D r a).of_le (by simp)
  have hcd2d : ContDiff ℝ 2 (deriv (mollifier1D r a)) :=
    (contDiff_succ_iff_deriv.mp hcd3).2.2
  have hcont : Continuous (deriv (deriv (mollifier1D r a))) :=
    hcd2d.continuous_deriv (by norm_num)
  refine eq_zero_of_continuous_zero_outside hcont (fun y hy ↦ ?_) hu
  have hopen : IsOpen {t : ℝ | r < |t - a|} :=
    isOpen_lt continuous_const (continuous_id.sub continuous_const).abs
  have heq : deriv (mollifier1D r a) =ᶠ[𝓝 y] fun _ : ℝ ↦ (0 : ℝ) := by
    filter_upwards [hopen.mem_nhds hy] with t ht using deriv_mollifier1D_eq_zero_of_ge hr ht.le
  rw [heq.deriv_eq, deriv_const]

private lemma exists_bound_of_continuous_zero_outside {f : ℝ → ℝ} {r a : ℝ}
    (hr : 0 < r) (hf : Continuous f) (hzero : ∀ u, r ≤ |u - a| → f u = 0) :
    ∃ C ≥ 0, ∀ u, |f u| ≤ C := by
  have hne : (Set.Icc (a - r) (a + r)).Nonempty := ⟨a, by linarith, by linarith⟩
  obtain ⟨u0, _, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hf.abs.continuousOn
  refine ⟨|f u0|, abs_nonneg _, fun u ↦ ?_⟩
  by_cases hu : |u - a| < r
  · exact hmax ⟨by linarith [(abs_lt.mp hu).1], by linarith [(abs_lt.mp hu).2]⟩
  · push Not at hu
    rw [hzero u hu, abs_zero]
    exact abs_nonneg _

/-- The first derivative of `mollifier1D r a` is uniformly bounded on `ℝ` for every `r > 0`. -/
theorem exists_bound_deriv_mollifier1D {r : ℝ} (hr : 0 < r) (a : ℝ) :
    ∃ C ≥ 0, ∀ u, |deriv (mollifier1D r a) u| ≤ C :=
  exists_bound_of_continuous_zero_outside hr
    ((contDiff_two_mollifier1D r a).continuous_deriv (by norm_num))
    (fun _ hu ↦ deriv_mollifier1D_eq_zero_of_ge hr hu)

/-- The second derivative of `mollifier1D r a` is uniformly bounded on `ℝ` for every `r > 0`. -/
theorem exists_bound_deriv_deriv_mollifier1D {r : ℝ} (hr : 0 < r) (a : ℝ) :
    ∃ C ≥ 0, ∀ u, |deriv (deriv (mollifier1D r a)) u| ≤ C := by
  have hcd3 : ContDiff ℝ 3 (mollifier1D r a) := (contDiff_mollifier1D r a).of_le (by simp)
  have hcd2d : ContDiff ℝ 2 (deriv (mollifier1D r a)) :=
    (contDiff_succ_iff_deriv.mp hcd3).2.2
  exact exists_bound_of_continuous_zero_outside hr
    (hcd2d.continuous_deriv (by norm_num))
    (fun _ hu ↦ deriv_deriv_mollifier1D_eq_zero_of_ge hr hu)

end Mollifier1D

/-! ### Full $2d$-Dimensional Tensor-Product Mollifier -/

section MollifierFull

/-- The $2d$-dimensional tensor-product smooth mollifier centered at `(xStar, yBar)` with
$\ell^\infty$-radius `r`. -/
@[expose] noncomputable def mollifier {d : ℕ} (r : ℝ) (xStar yBar : EuclideanSpace ℝ (Fin d))
    (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (∏ k : Fin d, mollifier1D r (xStar k) (x k)) * (∏ k : Fin d, mollifier1D r (yBar k) (y k))

lemma mollifier_def {d : ℕ} (r : ℝ) (xStar yBar x y : EuclideanSpace ℝ (Fin d)) :
    mollifier r xStar yBar x y =
      (∏ k : Fin d, mollifier1D r (xStar k) (x k)) *
        (∏ k : Fin d, mollifier1D r (yBar k) (y k)) :=
  rfl

@[simp, grind =]
lemma mollifier_apply {d : ℕ} (r : ℝ) (xStar yBar x y : EuclideanSpace ℝ (Fin d)) :
    mollifier r xStar yBar x y =
      (∏ k : Fin d, mollifier1D r (xStar k) (x k)) *
        (∏ k : Fin d, mollifier1D r (yBar k) (y k)) :=
  rfl

/-- `mollifier` is everywhere nonnegative. -/
theorem mollifier_nonneg {d : ℕ} (r : ℝ) (xStar yBar x y : EuclideanSpace ℝ (Fin d)) :
    0 ≤ mollifier r xStar yBar x y :=
  mul_nonneg (Finset.prod_nonneg fun _ _ ↦ mollifier1D_nonneg _ _ _)
    (Finset.prod_nonneg fun _ _ ↦ mollifier1D_nonneg _ _ _)

/-- `mollifier` is bounded above by `1` whenever `r > 0`. -/
theorem mollifier_le_one {d : ℕ} {r : ℝ} (hr : 0 < r)
    (xStar yBar x y : EuclideanSpace ℝ (Fin d)) :
    mollifier r xStar yBar x y ≤ 1 := by
  have hx : ∏ k : Fin d, mollifier1D r (xStar k) (x k) ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ ↦ mollifier1D_nonneg _ _ _) (fun _ _ ↦ mollifier1D_le_one hr _ _)
  have hy : ∏ k : Fin d, mollifier1D r (yBar k) (y k) ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ ↦ mollifier1D_nonneg _ _ _) (fun _ _ ↦ mollifier1D_le_one hr _ _)
  have hyn : 0 ≤ ∏ k : Fin d, mollifier1D r (yBar k) (y k) :=
    Finset.prod_nonneg fun _ _ ↦ mollifier1D_nonneg _ _ _
  calc
    mollifier r xStar yBar x y
        ≤ 1 * (∏ k : Fin d, mollifier1D r (yBar k) (y k)) := mul_le_mul_of_nonneg_right hx hyn
    _ = ∏ k : Fin d, mollifier1D r (yBar k) (y k) := one_mul _
    _ ≤ 1 := hy

/-- At its center `(xStar, yBar)`, `mollifier` evaluates to `1` for every `r > 0`. -/
theorem mollifier_center {d : ℕ} {r : ℝ} (hr : 0 < r)
    (xStar yBar : EuclideanSpace ℝ (Fin d)) :
    mollifier r xStar yBar xStar yBar = 1 := by
  simp only [mollifier_def, mollifier1D_center hr, Finset.prod_const_one, mul_one]

/-- `mollifier` vanishes whenever some `x`-coordinate satisfies `r ≤ |x k - xStar k|`. -/
theorem mollifier_eq_zero_of_exists_ge_left {d : ℕ} {r : ℝ} (hr : 0 < r)
    {xStar yBar x y : EuclideanSpace ℝ (Fin d)} (h : ∃ k : Fin d, r ≤ |x k - xStar k|) :
    mollifier r xStar yBar x y = 0 := by
  rcases h with ⟨k, hk⟩
  have hzero : ∏ j : Fin d, mollifier1D r (xStar j) (x j) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ k) (mollifier1D_eq_zero_of_ge hr hk)
  rw [mollifier_def, hzero, zero_mul]

/-- `mollifier` vanishes whenever some `y`-coordinate satisfies `r ≤ |y k - yBar k|`. -/
theorem mollifier_eq_zero_of_exists_ge_right {d : ℕ} {r : ℝ} (hr : 0 < r)
    {xStar yBar x y : EuclideanSpace ℝ (Fin d)} (h : ∃ k : Fin d, r ≤ |y k - yBar k|) :
    mollifier r xStar yBar x y = 0 := by
  rcases h with ⟨k, hk⟩
  have hzero : ∏ j : Fin d, mollifier1D r (yBar j) (y j) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ k) (mollifier1D_eq_zero_of_ge hr hk)
  rw [mollifier_def, hzero, mul_zero]

/-- `mollifier r xStar yBar x y` is dominated by the indicator function of the open
$\ell^\infty$-ball product `{x | ∀ k, |x k - xStar k| < r} ×ˢ {y | ∀ k, |y k - yBar k| < r}`. -/
theorem mollifier_le_indicator_prod {d : ℕ} {r : ℝ} (hr : 0 < r)
    (xStar yBar x y : EuclideanSpace ℝ (Fin d)) :
    mollifier r xStar yBar x y ≤
      Set.indicator
        ({x' : EuclideanSpace ℝ (Fin d) | ∀ k : Fin d, |x' k - xStar k| < r} ×ˢ
          {y' : EuclideanSpace ℝ (Fin d) | ∀ k : Fin d, |y' k - yBar k| < r})
        (fun _ ↦ (1 : ℝ)) (x, y) := by
  by_cases hmem : (x, y) ∈
      {x' : EuclideanSpace ℝ (Fin d) | ∀ k : Fin d, |x' k - xStar k| < r} ×ˢ
        {y' : EuclideanSpace ℝ (Fin d) | ∀ k : Fin d, |y' k - yBar k| < r}
  · rw [Set.indicator_of_mem hmem]
    exact mollifier_le_one hr xStar yBar x y
  · rw [Set.indicator_of_notMem hmem]
    rw [Set.mem_prod, Set.mem_ofPred_eq, Set.mem_ofPred_eq] at hmem
    push Not at hmem
    by_cases hx : ∀ k : Fin d, |x k - xStar k| < r
    · rw [mollifier_eq_zero_of_exists_ge_right hr (hmem hx)]
    · push Not at hx
      rw [mollifier_eq_zero_of_exists_ge_left hr hx]

/-- `mollifier r xStar yBar` is jointly continuous on
`EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)`. -/
theorem continuous_mollifier {d : ℕ} (r : ℝ)
    (xStar yBar : EuclideanSpace ℝ (Fin d)) :
    Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      mollifier r xStar yBar p.1 p.2) := by
  have h1D : ∀ a : ℝ, Continuous (mollifier1D r a) :=
    fun a ↦ (contDiff_mollifier1D r a).continuous
  have hX : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ∏ k : Fin d, mollifier1D r (xStar k) (p.1 k)) :=
    continuous_finsetProd _ fun k _ ↦
      (h1D (xStar k)).comp ((EuclideanSpace.proj k).continuous.comp continuous_fst)
  have hY : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ∏ k : Fin d, mollifier1D r (yBar k) (p.2 k)) :=
    continuous_finsetProd _ fun k _ ↦
      (h1D (yBar k)).comp ((EuclideanSpace.proj k).continuous.comp continuous_snd)
  exact hX.mul hY

end MollifierFull

/-! ### Three-Region Pointwise Generator Lower Bound -/

section GeneratorBound

/-- One-dimensional drift-diffusion generator applied to `mollifier1D r a`:
`-lam * (u - m) * φ'(u) + (sig ^ 2 / 2) * (u - m) ^ 2 * φ''(u)`. -/
@[expose] noncomputable def mollifierGen1D (lam sig r a u m : ℝ) : ℝ :=
  -lam * (u - m) * deriv (mollifier1D r a) u +
    (sig ^ 2 / 2) * (u - m) ^ 2 * deriv (deriv (mollifier1D r a)) u

lemma mollifierGen1D_def (lam sig r a u m : ℝ) :
    mollifierGen1D lam sig r a u m =
      -lam * (u - m) * deriv (mollifier1D r a) u +
        (sig ^ 2 / 2) * (u - m) ^ 2 * deriv (deriv (mollifier1D r a)) u :=
  rfl

@[simp, grind =]
lemma mollifierGen1D_apply (lam sig r a u m : ℝ) :
    mollifierGen1D lam sig r a u m =
      -lam * (u - m) * deriv (mollifier1D r a) u +
        (sig ^ 2 / 2) * (u - m) ^ 2 * deriv (deriv (mollifier1D r a)) u :=
  rfl

/-- One-dimensional exponential decay rate constant matching `max (q₁ + q₂) q₃` in the
three-region decomposition of the generator applied to `mollifier1D`. -/
@[expose] noncomputable def mollifierDecayRate1D (lam sig r c M : ℝ) : ℝ :=
  max
    (2 * lam * (Real.sqrt c * r + M) * Real.sqrt c / ((1 - c) ^ 2 * r) +
      2 * sig ^ 2 * (c * r ^ 2 + M ^ 2) * (2 * c + 1) / ((1 - c) ^ 4 * r ^ 2))
    (4 * lam ^ 2 / ((2 * c - 1) * sig ^ 2))

lemma mollifierDecayRate1D_def (lam sig r c M : ℝ) :
    mollifierDecayRate1D lam sig r c M =
      max
        (2 * lam * (Real.sqrt c * r + M) * Real.sqrt c / ((1 - c) ^ 2 * r) +
          2 * sig ^ 2 * (c * r ^ 2 + M ^ 2) * (2 * c + 1) / ((1 - c) ^ 4 * r ^ 2))
        (4 * lam ^ 2 / ((2 * c - 1) * sig ^ 2)) :=
  rfl

@[simp, grind =]
lemma mollifierDecayRate1D_apply (lam sig r c M : ℝ) :
    mollifierDecayRate1D lam sig r c M =
      max
        (2 * lam * (Real.sqrt c * r + M) * Real.sqrt c / ((1 - c) ^ 2 * r) +
          2 * sig ^ 2 * (c * r ^ 2 + M ^ 2) * (2 * c + 1) / ((1 - c) ^ 4 * r ^ 2))
        (4 * lam ^ 2 / ((2 * c - 1) * sig ^ 2)) :=
  rfl

/-- Total $2d$-dimensional decay rate constant `ϑ` obtained by summing the `x`- and `y`-coordinate
one-dimensional decay rates at threshold parameter `c = 3 / 4`. -/
@[expose] noncomputable def mollifierDecayRate (d : ℕ) (lam sig r yStarNorm cBar2 B : ℝ) : ℝ :=
  (d : ℝ) * (mollifierDecayRate1D lam sig r (3 / 4) B +
    mollifierDecayRate1D lam sig r (3 / 4) (B + yStarNorm + cBar2))

lemma mollifierDecayRate_def (d : ℕ) (lam sig r yStarNorm cBar2 B : ℝ) :
    mollifierDecayRate d lam sig r yStarNorm cBar2 B =
      (d : ℝ) * (mollifierDecayRate1D lam sig r (3 / 4) B +
        mollifierDecayRate1D lam sig r (3 / 4) (B + yStarNorm + cBar2)) :=
  rfl

@[simp, grind =]
lemma mollifierDecayRate_apply (d : ℕ) (lam sig r yStarNorm cBar2 B : ℝ) :
    mollifierDecayRate d lam sig r yStarNorm cBar2 B =
      (d : ℝ) * (mollifierDecayRate1D lam sig r (3 / 4) B +
        mollifierDecayRate1D lam sig r (3 / 4) (B + yStarNorm + cBar2)) :=
  rfl

/-- `mollifierDecayRate1D` is strictly positive whenever `lam, sig, r > 0`, `c ∈ (1 / 2, 1)`,
and `M ≥ 0`. -/
theorem mollifierDecayRate1D_pos {lam sig r c M : ℝ}
    (hlam : 0 < lam) (hsig : 0 < sig) (hr : 0 < r) (hc1 : 1 / 2 < c) (hc2 : c < 1)
    (hM : 0 ≤ M) :
    0 < mollifierDecayRate1D lam sig r c M := by
  rw [mollifierDecayRate1D_def]
  have hc_pos : 0 < c := by linarith
  have hsqrt_pos : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc_pos
  have h1c_pos : 0 < 1 - c := by linarith
  have hq1 : 0 < 2 * lam * (Real.sqrt c * r + M) * Real.sqrt c / ((1 - c) ^ 2 * r) :=
    div_pos (by positivity) (by positivity)
  have hq2 : 0 < 2 * sig ^ 2 * (c * r ^ 2 + M ^ 2) * (2 * c + 1) / ((1 - c) ^ 4 * r ^ 2) :=
    div_pos (by positivity) (by positivity)
  exact lt_of_lt_of_le (add_pos hq1 hq2) (le_max_left _ _)

/-- `mollifierDecayRate` is nonnegative for all `d : ℕ` and valid positive parameters. -/
theorem mollifierDecayRate_nonneg (d : ℕ) {lam sig r yStarNorm cBar2 B : ℝ}
    (hlam : 0 < lam) (hsig : 0 < sig) (hr : 0 < r)
    (hy : 0 ≤ yStarNorm) (hc2 : 0 ≤ cBar2) (hB : 0 ≤ B) :
    0 ≤ mollifierDecayRate d lam sig r yStarNorm cBar2 B := by
  rw [mollifierDecayRate_def]
  have h1 : 0 < mollifierDecayRate1D lam sig r (3 / 4) B :=
    mollifierDecayRate1D_pos hlam hsig hr (by norm_num) (by norm_num) hB
  have h2 : 0 < mollifierDecayRate1D lam sig r (3 / 4) (B + yStarNorm + cBar2) :=
    mollifierDecayRate1D_pos hlam hsig hr (by norm_num) (by norm_num) (by linarith)
  exact mul_nonneg (Nat.cast_nonneg d) (by linarith)

/-- `mollifierDecayRate` is strictly positive for `d > 0` and valid positive parameters. -/
theorem mollifierDecayRate_pos {d : ℕ} (hd : 0 < d) {lam sig r yStarNorm cBar2 B : ℝ}
    (hlam : 0 < lam) (hsig : 0 < sig) (hr : 0 < r)
    (hy : 0 ≤ yStarNorm) (hc2 : 0 ≤ cBar2) (hB : 0 ≤ B) :
    0 < mollifierDecayRate d lam sig r yStarNorm cBar2 B := by
  rw [mollifierDecayRate_def]
  have h1 : 0 < mollifierDecayRate1D lam sig r (3 / 4) B :=
    mollifierDecayRate1D_pos hlam hsig hr (by norm_num) (by norm_num) hB
  have h2 : 0 < mollifierDecayRate1D lam sig r (3 / 4) (B + yStarNorm + cBar2) :=
    mollifierDecayRate1D_pos hlam hsig hr (by norm_num) (by norm_num) (by linarith)
  exact mul_pos (Nat.cast_pos.mpr hd) (by linarith)

private lemma mollifierGen1D_inner_drift_bound {lam r c M a u m : ℝ}
    (hlam : 0 < lam) (hr : 0 < r) (hc1 : 1 / 2 < c) (hc2 : c < 1)
    (hM : 0 ≤ M) (ham : |a - m| ≤ M) (hu_le : |u - a| ≤ Real.sqrt c * r) :
    -(2 * lam * (Real.sqrt c * r + M) * Real.sqrt c / ((1 - c) ^ 2 * r)) *
      mollifier1D r a u ≤
      -lam * (u - m) * deriv (mollifier1D r a) u := by
  have hc_pos : 0 < c := by linarith
  have hsqrt_lt_one : Real.sqrt c < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by linarith)
  have hu_lt : |u - a| < r := lt_of_le_of_lt hu_le (by nlinarith)
  have hsq_le : (u - a) ^ 2 ≤ c * r ^ 2 := by
    have h1 := sq_le_sq₀ (abs_nonneg _) (by positivity) |>.mpr hu_le
    rwa [sq_abs, mul_pow, Real.sq_sqrt hc_pos.le] at h1
  have hden_ge : (1 - c) * r ^ 2 ≤ r ^ 2 - (u - a) ^ 2 := by nlinarith
  have hden_pos : 0 < (1 - c) * r ^ 2 := mul_pos (by linarith) (sq_pos_of_pos hr)
  have hum_abs : |u - m| ≤ Real.sqrt c * r + M := by
    have htri := abs_add_le (u - a) (a - m)
    rw [show u - a + (a - m) = u - m by ring] at htri
    linarith
  rw [deriv_mollifier1D_eq hr hu_lt,
    show -lam * (u - m) *
        (-2 * r ^ 2 * ((u - a) / (r ^ 2 - (u - a) ^ 2) ^ 2) * mollifier1D r a u) =
      2 * r ^ 2 * lam * ((u - m) * (u - a) / (r ^ 2 - (u - a) ^ 2) ^ 2) *
        mollifier1D r a u by ring]
  refine mul_le_mul_of_nonneg_right ?_ (mollifier1D_nonneg r a u)
  have hprod_le : -(u - m) * (u - a) ≤ (Real.sqrt c * r + M) * (Real.sqrt c * r) := by
    calc
      -(u - m) * (u - a) = -((u - m) * (u - a)) := by ring
      _ ≤ |(u - m) * (u - a)| := neg_le_abs _
      _ = |u - m| * |u - a| := abs_mul _ _
      _ ≤ (Real.sqrt c * r + M) * (Real.sqrt c * r) :=
        mul_le_mul hum_abs hu_le (abs_nonneg _) (by positivity)
  have hden2_le : ((1 - c) * r ^ 2) ^ 2 ≤ (r ^ 2 - (u - a) ^ 2) ^ 2 :=
    sq_le_sq₀ hden_pos.le (by linarith) |>.mpr hden_ge
  have hdiv :
      -(u - m) * (u - a) / (r ^ 2 - (u - a) ^ 2) ^ 2 ≤
        (Real.sqrt c * r + M) * (Real.sqrt c * r) / ((1 - c) * r ^ 2) ^ 2 :=
    (div_le_div_of_nonneg_right hprod_le (sq_nonneg _)).trans
      (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hden_pos) hden2_le)
  have hscaled :
      2 * r ^ 2 * lam * (-(u - m) * (u - a) / (r ^ 2 - (u - a) ^ 2) ^ 2) ≤
        2 * lam * (Real.sqrt c * r + M) * Real.sqrt c / ((1 - c) ^ 2 * r) := by
    have hr_ne : r ≠ 0 := hr.ne'
    have h1c_ne : 1 - c ≠ 0 := by linarith
    calc
      2 * r ^ 2 * lam * (-(u - m) * (u - a) / (r ^ 2 - (u - a) ^ 2) ^ 2)
          ≤ 2 * r ^ 2 * lam *
              ((Real.sqrt c * r + M) * (Real.sqrt c * r) / ((1 - c) * r ^ 2) ^ 2) :=
        mul_le_mul_of_nonneg_left hdiv (by positivity)
      _ = 2 * lam * (Real.sqrt c * r + M) * Real.sqrt c / ((1 - c) ^ 2 * r) := by
        field_simp [hr_ne, h1c_ne]
  linarith [show 2 * r ^ 2 * lam * (-(u - m) * (u - a) / (r ^ 2 - (u - a) ^ 2) ^ 2) =
    -(2 * r ^ 2 * lam * ((u - m) * (u - a) / (r ^ 2 - (u - a) ^ 2) ^ 2)) by ring]

private lemma mollifierGen1D_inner_diff_bound {sig r c M a u m : ℝ}
    (_hsig : 0 < sig) (hr : 0 < r) (hc1 : 1 / 2 < c) (hc2 : c < 1)
    (hM : 0 ≤ M) (ham : |a - m| ≤ M) (hu_le : |u - a| ≤ Real.sqrt c * r) :
    -(2 * sig ^ 2 * (c * r ^ 2 + M ^ 2) * (2 * c + 1) / ((1 - c) ^ 4 * r ^ 2)) *
      mollifier1D r a u ≤
      (sig ^ 2 / 2) * (u - m) ^ 2 * deriv (deriv (mollifier1D r a)) u := by
  have hc_pos : 0 < c := by linarith
  have hsqrt_lt_one : Real.sqrt c < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by linarith)
  have hu_lt : |u - a| < r := lt_of_le_of_lt hu_le (by nlinarith)
  have hsq_le : (u - a) ^ 2 ≤ c * r ^ 2 := by
    have h1 := sq_le_sq₀ (abs_nonneg _) (by positivity) |>.mpr hu_le
    rwa [sq_abs, mul_pow, Real.sq_sqrt hc_pos.le] at h1
  have hden_ge : (1 - c) * r ^ 2 ≤ r ^ 2 - (u - a) ^ 2 := by nlinarith
  have hden_pos : 0 < (1 - c) * r ^ 2 := mul_pos (by linarith) (sq_pos_of_pos hr)
  have hum_sq : (u - m) ^ 2 ≤ 2 * (c * r ^ 2 + M ^ 2) := by
    have ham_sq : (a - m) ^ 2 ≤ M ^ 2 := by
      rw [← sq_abs (a - m)]
      exact sq_le_sq₀ (abs_nonneg _) hM |>.mpr ham
    have h1 : (u - m) ^ 2 ≤ 2 * ((u - a) ^ 2 + (a - m) ^ 2) := by
      have : 0 ≤ ((u - a) - (a - m)) ^ 2 := sq_nonneg _
      have : u - m = (u - a) + (a - m) := by ring
      nlinarith
    linarith
  rw [deriv_deriv_mollifier1D_eq hr hu_lt,
    show (sig ^ 2 / 2) * (u - m) ^ 2 *
        (2 * r ^ 2 *
          ((2 * (2 * (u - a) ^ 2 - r ^ 2) * (u - a) ^ 2 - (r ^ 2 - (u - a) ^ 2) ^ 2) /
            (r ^ 2 - (u - a) ^ 2) ^ 4) *
          mollifier1D r a u) =
      sig ^ 2 * r ^ 2 * (u - m) ^ 2 *
        ((2 * (2 * (u - a) ^ 2 - r ^ 2) * (u - a) ^ 2 - (r ^ 2 - (u - a) ^ 2) ^ 2) /
          (r ^ 2 - (u - a) ^ 2) ^ 4) *
        mollifier1D r a u by ring]
  refine mul_le_mul_of_nonneg_right ?_ (mollifier1D_nonneg r a u)
  have hneg_num_le :
      -(2 * (2 * (u - a) ^ 2 - r ^ 2) * (u - a) ^ 2 - (r ^ 2 - (u - a) ^ 2) ^ 2) ≤
        (2 * c + 1) * r ^ 4 := by
    have hterm1 : 0 ≤ 4 * ((u - a) ^ 2) ^ 2 := by positivity
    have hterm2 : (r ^ 2 - (u - a) ^ 2) ^ 2 ≤ r ^ 4 := by
      have h3 := sq_le_sq₀ (by linarith) (sq_nonneg r) |>.mpr
        (by linarith [sq_nonneg (u - a)] : r ^ 2 - (u - a) ^ 2 ≤ r ^ 2)
      linarith [show (r ^ 2) ^ 2 = r ^ 4 by ring]
    have hterm3 : (u - a) ^ 2 * r ^ 2 ≤ c * r ^ 4 := by
      have := mul_le_mul_of_nonneg_right hsq_le (sq_nonneg r)
      linarith [show c * r ^ 2 * r ^ 2 = c * r ^ 4 by ring]
    linarith [show 2 * (2 * (u - a) ^ 2 - r ^ 2) * (u - a) ^ 2 =
      4 * ((u - a) ^ 2) ^ 2 - 2 * ((u - a) ^ 2 * r ^ 2) by ring]
  have hdiv :
      -(2 * (2 * (u - a) ^ 2 - r ^ 2) * (u - a) ^ 2 - (r ^ 2 - (u - a) ^ 2) ^ 2) /
        (r ^ 2 - (u - a) ^ 2) ^ 4 ≤
      (2 * c + 1) * r ^ 4 / ((1 - c) * r ^ 2) ^ 4 :=
    (div_le_div_of_nonneg_right hneg_num_le (by positivity)).trans
      (div_le_div_of_nonneg_left (by positivity) (pow_pos hden_pos 4)
        (pow_le_pow_left₀ hden_pos.le hden_ge 4))
  have hscaled :
      sig ^ 2 * r ^ 2 * (u - m) ^ 2 *
        (-(2 * (2 * (u - a) ^ 2 - r ^ 2) * (u - a) ^ 2 - (r ^ 2 - (u - a) ^ 2) ^ 2) /
          (r ^ 2 - (u - a) ^ 2) ^ 4) ≤
      2 * sig ^ 2 * (c * r ^ 2 + M ^ 2) * (2 * c + 1) / ((1 - c) ^ 4 * r ^ 2) := by
    have hr_ne : r ≠ 0 := hr.ne'
    have h1c_ne : 1 - c ≠ 0 := by linarith
    calc
      sig ^ 2 * r ^ 2 * (u - m) ^ 2 *
          (-(2 * (2 * (u - a) ^ 2 - r ^ 2) * (u - a) ^ 2 - (r ^ 2 - (u - a) ^ 2) ^ 2) /
            (r ^ 2 - (u - a) ^ 2) ^ 4)
          ≤ sig ^ 2 * r ^ 2 * (u - m) ^ 2 * ((2 * c + 1) * r ^ 4 / ((1 - c) * r ^ 2) ^ 4) :=
        mul_le_mul_of_nonneg_left hdiv (by positivity)
      _ ≤ sig ^ 2 * r ^ 2 * (2 * (c * r ^ 2 + M ^ 2)) *
            ((2 * c + 1) * r ^ 4 / ((1 - c) * r ^ 2) ^ 4) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hum_sq (by positivity))
          (by positivity)
      _ = 2 * sig ^ 2 * (c * r ^ 2 + M ^ 2) * (2 * c + 1) / ((1 - c) ^ 4 * r ^ 2) := by
        field_simp [hr_ne, h1c_ne]
  linarith [show sig ^ 2 * r ^ 2 * (u - m) ^ 2 *
      (-(2 * (2 * (u - a) ^ 2 - r ^ 2) * (u - a) ^ 2 - (r ^ 2 - (u - a) ^ 2) ^ 2) /
        (r ^ 2 - (u - a) ^ 2) ^ 4) =
    -(sig ^ 2 * r ^ 2 * (u - m) ^ 2 *
      ((2 * (2 * (u - a) ^ 2 - r ^ 2) * (u - a) ^ 2 - (r ^ 2 - (u - a) ^ 2) ^ 2) /
        (r ^ 2 - (u - a) ^ 2) ^ 4)) by ring]

private lemma outer_diff_sq_le {r c a u : ℝ} (hr : 0 < r) (hc1 : 1 / 2 < c)
    (hc_quad : (1 - c) ^ 2 ≤ (2 * c - 1) * c)
    (hu_gt : Real.sqrt c * r < |u - a|) (hu_lt : |u - a| < r) :
    (r ^ 2 - (u - a) ^ 2) ^ 2 ≤ (2 * (u - a) ^ 2 - r ^ 2) * (u - a) ^ 2 := by
  have hc_pos : 0 < c := by linarith
  have hsq_gt : c * r ^ 2 < (u - a) ^ 2 := by
    have h1 := sq_lt_sq₀ (by positivity) (abs_nonneg _) |>.mpr hu_gt
    rwa [sq_abs, mul_pow, Real.sq_sqrt hc_pos.le] at h1
  have hden_pos : 0 < r ^ 2 - (u - a) ^ 2 := sub_sq_pos_of_abs_lt hr hu_lt
  have hden2_le : (r ^ 2 - (u - a) ^ 2) ^ 2 ≤ (1 - c) ^ 2 * r ^ 4 := by
    have h1 := sq_le_sq₀ hden_pos.le (by linarith) |>.mpr
      (by linarith : r ^ 2 - (u - a) ^ 2 ≤ (1 - c) * r ^ 2)
    linarith [show ((1 - c) * r ^ 2) ^ 2 = (1 - c) ^ 2 * r ^ 4 by ring]
  have hstep1 : (1 - c) ^ 2 * r ^ 4 ≤ (2 * c - 1) * r ^ 2 * (c * r ^ 2) := by
    have := mul_le_mul_of_nonneg_right hc_quad (show 0 ≤ r ^ 4 by positivity)
    linarith [show ((2 * c - 1) * c) * r ^ 4 = (2 * c - 1) * r ^ 2 * (c * r ^ 2) by ring]
  have h2c_nn : 0 ≤ (2 * c - 1) * r ^ 2 := mul_nonneg (by linarith) (sq_nonneg r)
  have h2u_ge : (2 * c - 1) * r ^ 2 ≤ 2 * (u - a) ^ 2 - r ^ 2 := by linarith
  have hstep2 := mul_le_mul h2u_ge hsq_gt.le (by positivity) (h2c_nn.trans h2u_ge)
  linarith

private lemma mollifierGen1D_outer_nonneg {lam sig r c a u m : ℝ}
    (_hlam : 0 < lam) (_hsig : 0 < sig) (hr : 0 < r)
    (hc1 : 1 / 2 < c) (_hc2 : c < 1) (hc_quad : (1 - c) ^ 2 ≤ (2 * c - 1) * c)
    (hu_gt : Real.sqrt c * r < |u - a|) (hu_lt : |u - a| < r)
    (hK2c : -lam * (u - m) * (u - a) * (r ^ 2 - (u - a) ^ 2) ^ 2 ≤
      (2 * c - 1) * r ^ 2 * (sig ^ 2 / 2) * (u - m) ^ 2 * (u - a) ^ 2) :
    0 ≤ mollifierGen1D lam sig r a u m := by
  have hc_pos : 0 < c := by linarith
  have hsq_gt : c * r ^ 2 < (u - a) ^ 2 := by
    have h1 := sq_lt_sq₀ (by positivity) (abs_nonneg _) |>.mpr hu_gt
    rwa [sq_abs, mul_pow, Real.sq_sqrt hc_pos.le] at h1
  have hden_pos : 0 < r ^ 2 - (u - a) ^ 2 := sub_sq_pos_of_abs_lt hr hu_lt
  have h1 :
      -lam * (u - m) * (u - a) * (r ^ 2 - (u - a) ^ 2) ^ 2 ≤
        (2 * (u - a) ^ 2 - r ^ 2) * (sig ^ 2 / 2) * (u - m) ^ 2 * (u - a) ^ 2 := by
    have hstep :
        (2 * c - 1) * r ^ 2 * ((sig ^ 2 / 2) * (u - m) ^ 2 * (u - a) ^ 2) ≤
          (2 * (u - a) ^ 2 - r ^ 2) * ((sig ^ 2 / 2) * (u - m) ^ 2 * (u - a) ^ 2) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith [show (2 * c - 1) * r ^ 2 * ((sig ^ 2 / 2) * (u - m) ^ 2 * (u - a) ^ 2) =
        (2 * c - 1) * r ^ 2 * (sig ^ 2 / 2) * (u - m) ^ 2 * (u - a) ^ 2 by ring,
      show (2 * (u - a) ^ 2 - r ^ 2) * ((sig ^ 2 / 2) * (u - m) ^ 2 * (u - a) ^ 2) =
        (2 * (u - a) ^ 2 - r ^ 2) * (sig ^ 2 / 2) * (u - m) ^ 2 * (u - a) ^ 2 by ring]
  have h2 := mul_le_mul_of_nonneg_left (outer_diff_sq_le hr hc1 hc_quad hu_gt hu_lt)
    (show 0 ≤ (sig ^ 2 / 2) * (u - m) ^ 2 by positivity)
  have hcomb :
      0 ≤ 2 * lam * (u - m) * (u - a) * (r ^ 2 - (u - a) ^ 2) ^ 2 +
        sig ^ 2 * (u - m) ^ 2 *
          (2 * (2 * (u - a) ^ 2 - r ^ 2) * (u - a) ^ 2 - (r ^ 2 - (u - a) ^ 2) ^ 2) := by
    linarith
  rw [mollifierGen1D_def, deriv_mollifier1D_eq hr hu_lt, deriv_deriv_mollifier1D_eq hr hu_lt]
  have hden_ne : r ^ 2 - (u - a) ^ 2 ≠ 0 := hden_pos.ne'
  have hrewrite :
      -lam * (u - m) *
        (-2 * r ^ 2 * ((u - a) / (r ^ 2 - (u - a) ^ 2) ^ 2) * mollifier1D r a u) +
      sig ^ 2 / 2 * (u - m) ^ 2 *
        (2 * r ^ 2 *
          ((2 * (2 * (u - a) ^ 2 - r ^ 2) * (u - a) ^ 2 - (r ^ 2 - (u - a) ^ 2) ^ 2) /
            (r ^ 2 - (u - a) ^ 2) ^ 4) *
          mollifier1D r a u) =
      r ^ 2 * mollifier1D r a u / (r ^ 2 - (u - a) ^ 2) ^ 4 *
        (2 * lam * (u - m) * (u - a) * (r ^ 2 - (u - a) ^ 2) ^ 2 +
          sig ^ 2 * (u - m) ^ 2 *
            (2 * (2 * (u - a) ^ 2 - r ^ 2) * (u - a) ^ 2 - (r ^ 2 - (u - a) ^ 2) ^ 2)) := by
    field_simp [hden_ne]
  rw [hrewrite]
  exact mul_nonneg
    (div_nonneg (mul_nonneg (sq_nonneg r) (mollifier1D_nonneg r a u)) (by positivity)) hcomb

private lemma mollifierGen1D_outer_K2_bound {lam sig r c a u m : ℝ}
    (hlam : 0 < lam) (hsig : 0 < sig) (hr : 0 < r)
    (hc1 : 1 / 2 < c) (_hc2 : c < 1) (hc_quad : (1 - c) ^ 2 ≤ (2 * c - 1) * c)
    (hu_gt : Real.sqrt c * r < |u - a|) (hu_lt : |u - a| < r)
    (hK2 : (2 * c - 1) * r ^ 2 * (sig ^ 2 / 2) * (u - m) ^ 2 * (u - a) ^ 2 <
      -lam * (u - m) * (u - a) * (r ^ 2 - (u - a) ^ 2) ^ 2) :
    -(4 * lam ^ 2 / ((2 * c - 1) * sig ^ 2)) * mollifier1D r a u ≤
      mollifierGen1D lam sig r a u m := by
  have hden_pos : 0 < r ^ 2 - (u - a) ^ 2 := sub_sq_pos_of_abs_lt hr hu_lt
  have hphi_nonneg : 0 ≤ mollifier1D r a u := mollifier1D_nonneg r a u
  have hT2_nonneg : 0 ≤ (sig ^ 2 / 2) * (u - m) ^ 2 * deriv (deriv (mollifier1D r a)) u := by
    rw [deriv_deriv_mollifier1D_eq hr hu_lt]
    have hpoly := outer_diff_sq_le hr hc1 hc_quad hu_gt hu_lt
    have hnn := (sq_nonneg (r ^ 2 - (u - a) ^ 2)).trans hpoly
    refine mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (by positivity)
      (div_nonneg (by linarith) (by positivity))) hphi_nonneg)
  have hT1 :
      -(4 * lam ^ 2 / ((2 * c - 1) * sig ^ 2)) * mollifier1D r a u ≤
        -lam * (u - m) * deriv (mollifier1D r a) u := by
    by_cases hum : u - m = 0
    · rw [hum, mul_zero, zero_mul]
      have hq3_nn : 0 ≤ 4 * lam ^ 2 / ((2 * c - 1) * sig ^ 2) :=
        div_nonneg (by positivity) (mul_nonneg (by linarith) (sq_nonneg sig))
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq3_nn) hphi_nonneg
    · have hua_pos : 0 < |u - a| := lt_of_le_of_lt (by positivity) hu_gt
      have hprod_pos : 0 < |u - m| * |u - a| := mul_pos (abs_pos.mpr hum) hua_pos
      have hprod_neg : (u - m) * (u - a) < 0 := by
        have h2c_pos : 0 < 2 * c - 1 := by linarith
        have hum2_pos : 0 < (u - m) ^ 2 := sq_pos_of_ne_zero hum
        have hua2_pos : 0 < (u - a) ^ 2 := sq_abs (u - a) ▸ sq_pos_of_pos hua_pos
        have hneg_rhs : 0 < (-((u - m) * (u - a))) * (lam * (r ^ 2 - (u - a) ^ 2) ^ 2) := by
          have hpos_lhs : 0 < (2 * c - 1) * r ^ 2 * (sig ^ 2 / 2) * (u - m) ^ 2 * (u - a) ^ 2 := by
            positivity
          linarith [lt_trans hpos_lhs hK2]
        have hfac_pos : 0 < lam * (r ^ 2 - (u - a) ^ 2) ^ 2 :=
          mul_pos hlam (sq_pos_of_pos hden_pos)
        linarith [pos_of_mul_pos_left hneg_rhs hfac_pos.le]
      have habs_eq : -(u - m) * (u - a) = |u - m| * |u - a| := by
        rw [← abs_mul, abs_of_neg hprod_neg]
        ring
      have hK2_lin :
          (2 * c - 1) * r ^ 2 * (sig ^ 2 / 2) * (|u - m| * |u - a|) <
            lam * (r ^ 2 - (u - a) ^ 2) ^ 2 := by
        refine lt_of_mul_lt_mul_left ?_ hprod_pos.le
        have hsq_eq :
            (|u - m| * |u - a|) *
                ((2 * c - 1) * r ^ 2 * (sig ^ 2 / 2) * (|u - m| * |u - a|)) =
              (2 * c - 1) * r ^ 2 * (sig ^ 2 / 2) * (u - m) ^ 2 * (u - a) ^ 2 := by
          have hl :
              (|u - m| * |u - a|) *
                  ((2 * c - 1) * r ^ 2 * (sig ^ 2 / 2) * (|u - m| * |u - a|)) =
                (2 * c - 1) * r ^ 2 * (sig ^ 2 / 2) * (|u - m| * |u - a|) ^ 2 := by
            ring
          rw [hl, mul_pow, sq_abs, sq_abs]
          ring
        have hrhs_eq :
            (|u - m| * |u - a|) * (lam * (r ^ 2 - (u - a) ^ 2) ^ 2) =
              -lam * (u - m) * (u - a) * (r ^ 2 - (u - a) ^ 2) ^ 2 := by
          rw [← habs_eq]
          ring
        rw [hsq_eq, hrhs_eq]
        exact hK2
      have hratio :
          |u - m| * |u - a| / (r ^ 2 - (u - a) ^ 2) ^ 2 ≤
            2 * lam / ((2 * c - 1) * r ^ 2 * sig ^ 2) := by
        rw [div_le_div_iff₀ (sq_pos_of_pos hden_pos)
          (mul_pos (mul_pos (by linarith) (sq_pos_of_pos hr)) (sq_pos_of_pos hsig))]
        linarith
      rw [deriv_mollifier1D_eq hr hu_lt,
        show -lam * (u - m) *
            (-2 * r ^ 2 * ((u - a) / (r ^ 2 - (u - a) ^ 2) ^ 2) * mollifier1D r a u) =
          -(2 * r ^ 2 * lam * (|u - m| * |u - a| / (r ^ 2 - (u - a) ^ 2) ^ 2)) *
            mollifier1D r a u by
          have hrew : (u - m) * (u - a) = -(|u - m| * |u - a|) := by linarith
          calc
            -lam * (u - m) *
                (-2 * r ^ 2 * ((u - a) / (r ^ 2 - (u - a) ^ 2) ^ 2) * mollifier1D r a u)
                = 2 * r ^ 2 * lam * (((u - m) * (u - a)) / (r ^ 2 - (u - a) ^ 2) ^ 2) *
                    mollifier1D r a u := by ring
            _ = 2 * r ^ 2 * lam * (-(|u - m| * |u - a|) / (r ^ 2 - (u - a) ^ 2) ^ 2) *
                  mollifier1D r a u := by rw [hrew]
            _ = -(2 * r ^ 2 * lam * (|u - m| * |u - a| / (r ^ 2 - (u - a) ^ 2) ^ 2)) *
                  mollifier1D r a u := by ring]
      refine mul_le_mul_of_nonneg_right ?_ hphi_nonneg
      have hr_ne : r ≠ 0 := hr.ne'
      have h2c_ne : 2 * c - 1 ≠ 0 := by linarith
      have hsig_ne : sig ≠ 0 := hsig.ne'
      have hbound :
          2 * r ^ 2 * lam * (|u - m| * |u - a| / (r ^ 2 - (u - a) ^ 2) ^ 2) ≤
            4 * lam ^ 2 / ((2 * c - 1) * sig ^ 2) := by
        calc
          2 * r ^ 2 * lam * (|u - m| * |u - a| / (r ^ 2 - (u - a) ^ 2) ^ 2)
              ≤ 2 * r ^ 2 * lam * (2 * lam / ((2 * c - 1) * r ^ 2 * sig ^ 2)) :=
            mul_le_mul_of_nonneg_left hratio (by positivity)
          _ = 4 * lam ^ 2 / ((2 * c - 1) * sig ^ 2) := by
            field_simp [hr_ne, h2c_ne, hsig_ne]
            ring
      linarith
  rw [mollifierGen1D_def]
  linarith

/-- One-dimensional three-region pointwise lower bound on `mollifierGen1D` valid for all `u : ℝ`.
Under `(1 - c) ^ 2 ≤ (2 * c - 1) * c` with `c ∈ (1 / 2, 1)` and `|a - m| ≤ M`, the generator
acting on `mollifier1D r a` is bounded below by
`-mollifierDecayRate1D lam sig r c M * mollifier1D r a u`. -/
theorem mollifierGen1D_ge_neg_mul {lam sig r c M a u m : ℝ}
    (hlam : 0 < lam) (hsig : 0 < sig) (hr : 0 < r)
    (hc1 : 1 / 2 < c) (hc2 : c < 1) (hc_quad : (1 - c) ^ 2 ≤ (2 * c - 1) * c)
    (hM : 0 ≤ M) (ham : |a - m| ≤ M) :
    -(mollifierDecayRate1D lam sig r c M) * mollifier1D r a u ≤
      mollifierGen1D lam sig r a u m := by
  have hphi_nn : 0 ≤ mollifier1D r a u := mollifier1D_nonneg r a u
  by_cases hge : r ≤ |u - a|
  · rw [mollifier1D_eq_zero_of_ge hr hge, mollifierGen1D_def,
      deriv_mollifier1D_eq_zero_of_ge hr hge, deriv_deriv_mollifier1D_eq_zero_of_ge hr hge]
    simp
  · push Not at hge
    by_cases hinner : |u - a| ≤ Real.sqrt c * r
    · have hT1 := mollifierGen1D_inner_drift_bound hlam hr hc1 hc2 hM ham hinner
      have hT2 := mollifierGen1D_inner_diff_bound hsig hr hc1 hc2 hM ham hinner
      have hmax :
          2 * lam * (Real.sqrt c * r + M) * Real.sqrt c / ((1 - c) ^ 2 * r) +
            2 * sig ^ 2 * (c * r ^ 2 + M ^ 2) * (2 * c + 1) / ((1 - c) ^ 4 * r ^ 2) ≤
          mollifierDecayRate1D lam sig r c M :=
        le_max_left _ _
      have h1 :
          -(2 * lam * (Real.sqrt c * r + M) * Real.sqrt c / ((1 - c) ^ 2 * r) +
              2 * sig ^ 2 * (c * r ^ 2 + M ^ 2) * (2 * c + 1) / ((1 - c) ^ 4 * r ^ 2)) *
              mollifier1D r a u ≤
            mollifierGen1D lam sig r a u m := by
        rw [mollifierGen1D_def]
        linarith
      exact (mul_le_mul_of_nonneg_right (neg_le_neg hmax) hphi_nn).trans h1
    · push Not at hinner
      by_cases hK2c :
          -lam * (u - m) * (u - a) * (r ^ 2 - (u - a) ^ 2) ^ 2 ≤
            (2 * c - 1) * r ^ 2 * (sig ^ 2 / 2) * (u - m) ^ 2 * (u - a) ^ 2
      · have hnonneg :=
          mollifierGen1D_outer_nonneg hlam hsig hr hc1 hc2 hc_quad hinner hge hK2c
        have hrate_pos := mollifierDecayRate1D_pos hlam hsig hr hc1 hc2 hM
        exact (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hrate_pos.le) hphi_nn).trans hnonneg
      · push Not at hK2c
        have h3 :=
          mollifierGen1D_outer_K2_bound hlam hsig hr hc1 hc2 hc_quad hinner hge hK2c
        exact (mul_le_mul_of_nonneg_right (neg_le_neg (le_max_right _ _)) hphi_nn).trans h3

private lemma abs_coord_sub_le_norm {d : ℕ} (v w : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    |v k - w k| ≤ ‖v - w‖ := by
  rw [show |v k - w k| = ‖(v - w) k‖ by simp [Real.norm_eq_abs]]
  exact PiLp.norm_apply_le (v - w) k

private lemma sum_coord_gen_ge {d : ℕ} {lam sig r M : ℝ}
    {a m v : EuclideanSpace ℝ (Fin d)} (otherProd : ℝ)
    (hlam : 0 < lam) (hsig : 0 < sig) (hr : 0 < r) (hM : 0 ≤ M)
    (hother : 0 ≤ otherProd) (ham : ∀ k : Fin d, |a k - m k| ≤ M) :
    ∑ _k : Fin d,
        -(mollifierDecayRate1D lam sig r (3 / 4) M) *
          ((∏ j : Fin d, mollifier1D r (a j) (v j)) * otherProd) ≤
      ∑ k : Fin d,
        (∏ j ∈ Finset.univ.erase k, mollifier1D r (a j) (v j)) * otherProd *
          mollifierGen1D lam sig r (a k) (v k) (m k) := by
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have h1D := mollifierGen1D_ge_neg_mul (c := 3 / 4) hlam hsig hr
    (by norm_num) (by norm_num) (by norm_num) hM (ham k) (u := v k)
  have hpref_nn : 0 ≤ (∏ j ∈ Finset.univ.erase k, mollifier1D r (a j) (v j)) * otherProd :=
    mul_nonneg (Finset.prod_nonneg fun _ _ ↦ mollifier1D_nonneg _ _ _) hother
  have hsplit := Finset.mul_prod_erase Finset.univ
    (fun j : Fin d ↦ mollifier1D r (a j) (v j)) (Finset.mem_univ k)
  calc
    -(mollifierDecayRate1D lam sig r (3 / 4) M) *
        ((∏ j : Fin d, mollifier1D r (a j) (v j)) * otherProd)
        = (∏ j ∈ Finset.univ.erase k, mollifier1D r (a j) (v j)) * otherProd *
            (-(mollifierDecayRate1D lam sig r (3 / 4) M) * mollifier1D r (a k) (v k)) := by
          rw [← hsplit]
          ring
    _ ≤ (∏ j ∈ Finset.univ.erase k, mollifier1D r (a j) (v j)) * otherProd *
          mollifierGen1D lam sig r (a k) (v k) (m k) :=
        mul_le_mul_of_nonneg_left h1D hpref_nn

/-- Full $2d$-dimensional pointwise generator lower bound summing the drift-diffusion terms
over all `x`- and `y`-coordinates. -/
theorem mollifierGen_sum_ge_neg_mul {d : ℕ} {lam sig r cBar2 B : ℝ}
    {xStar yStar yBar mX mY : EuclideanSpace ℝ (Fin d)}
    (hlam : 0 < lam) (hsig : 0 < sig) (hr : 0 < r)
    (hcBar2 : 0 ≤ cBar2) (hB : 0 ≤ B)
    (hyBar : ‖yBar‖ ≤ cBar2) (hmX : ‖xStar - mX‖ ≤ B) (hmY : ‖yStar - mY‖ ≤ B)
    (x y : EuclideanSpace ℝ (Fin d)) :
    -(mollifierDecayRate d lam sig r ‖yStar‖ cBar2 B) * mollifier r xStar yBar x y ≤
      (∑ k : Fin d, (∏ j ∈ Finset.univ.erase k, mollifier1D r (xStar j) (x j)) *
        (∏ j : Fin d, mollifier1D r (yBar j) (y j)) *
        mollifierGen1D lam sig r (xStar k) (x k) (mX k)) +
      (∑ k : Fin d, (∏ j : Fin d, mollifier1D r (xStar j) (x j)) *
        (∏ j ∈ Finset.univ.erase k, mollifier1D r (yBar j) (y j)) *
        mollifierGen1D lam sig r (yBar k) (y k) (mY k)) := by
  have hsumX := sum_coord_gen_ge (∏ j : Fin d, mollifier1D r (yBar j) (y j))
    hlam hsig hr hB (Finset.prod_nonneg fun _ _ ↦ mollifier1D_nonneg _ _ _)
    (fun k ↦ (abs_coord_sub_le_norm xStar mX k).trans hmX) (v := x)
  have hMy_nn : 0 ≤ B + ‖yStar‖ + cBar2 := by linarith [norm_nonneg yStar]
  have hy_coord : ∀ k : Fin d, |yBar k - mY k| ≤ B + ‖yStar‖ + cBar2 := fun k ↦ by
    have hnorm : ‖yBar - mY‖ ≤ B + ‖yStar‖ + cBar2 := by
      have hdecomp : yBar - mY = (yStar - mY) + (yBar - yStar) := by abel
      calc
        ‖yBar - mY‖ = ‖(yStar - mY) + (yBar - yStar)‖ := by rw [hdecomp]
        _ ≤ ‖yStar - mY‖ + ‖yBar - yStar‖ := norm_add_le _ _
        _ ≤ ‖yStar - mY‖ + (‖yBar‖ + ‖yStar‖) := by linarith [norm_sub_le yBar yStar]
        _ ≤ B + ‖yStar‖ + cBar2 := by linarith
    exact (abs_coord_sub_le_norm yBar mY k).trans hnorm
  have hsumY_raw := sum_coord_gen_ge (∏ j : Fin d, mollifier1D r (xStar j) (x j))
    hlam hsig hr hMy_nn (Finset.prod_nonneg fun _ _ ↦ mollifier1D_nonneg _ _ _)
    hy_coord (v := y)
  have hsumY :
      ∑ _k : Fin d,
          -(mollifierDecayRate1D lam sig r (3 / 4) (B + ‖yStar‖ + cBar2)) *
            mollifier r xStar yBar x y ≤
        ∑ k : Fin d, (∏ j : Fin d, mollifier1D r (xStar j) (x j)) *
          (∏ j ∈ Finset.univ.erase k, mollifier1D r (yBar j) (y j)) *
          mollifierGen1D lam sig r (yBar k) (y k) (mY k) := by
    convert hsumY_raw using 2 with k _ k _
    · rw [mollifier_def, mul_comm (∏ j : Fin d, mollifier1D r (xStar j) (x j))]
    · ring
  have hlhs :
      -(mollifierDecayRate d lam sig r ‖yStar‖ cBar2 B) * mollifier r xStar yBar x y =
        (∑ _k : Fin d, -(mollifierDecayRate1D lam sig r (3 / 4) B) *
          mollifier r xStar yBar x y) +
        (∑ _k : Fin d, -(mollifierDecayRate1D lam sig r (3 / 4) (B + ‖yStar‖ + cBar2)) *
          mollifier r xStar yBar x y) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mollifierDecayRate_def]
    ring
  rw [hlhs]
  exact add_le_add (by simpa only [mollifier_def] using hsumX) hsumY

end GeneratorBound

end Papers.arxiv_2407_17373
