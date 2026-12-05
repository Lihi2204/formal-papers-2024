module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuki Haruyama, Takiko Sasaki, Hiroyuki
   Takamura, "Note on the existence of classical solutions of derivative semilinear models for
   one dimensional wave equation", arXiv:2409.06378, https://arxiv.org/abs/2409.06378. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_06378.APriori
public import Papers.arxiv_2409_06378.System
public import Mathlib.Basic.ENNReal.Basic

import PaperLib.Analysis.PDE.NonlinearGoursat.Basic
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Topology.UniformSpace.UniformConvergence
import TauCeti.Analysis.SpecialFunctions.Pow.Holder

/-!
# Lifespan Lower Bound and Classical Existence via Picard Iteration

This module formalizes Theorem 2.1 and Remark 2.1 from Section 3 of `arXiv:2409.06378`, proving
lower bounds on the
maximal existence time (lifespan) of classical `C^2` solutions to the one-dimensional derivative
semilinear wave initial value problem
$$
  u_{tt} - u_{xx} = |u_t|^p |u_x|^q \quad \text{in } \mathbb{R} \times (0, T), \qquad
  u(x, 0) = \varepsilon f(x), \quad u_t(x, 0) = \varepsilon g(x), \quad x \in \mathbb{R},
$$
for `p > 1`, `q > 1`, and compactly supported initial data `(f, g) \in C_0^2(\mathbb{R}) \times
C_0^1(\mathbb{R})` with `supp f, supp g \subset \{x \in \mathbb{R} : |x| \le R\}` (`R \ge 1`).

## Main declarations

* `Papers.arxiv_2409_06378.normX`, `Papers.arxiv_2409_06378.normX_def`,
  `Papers.arxiv_2409_06378.normX_nonneg`: the `X`-norm
  `‖(v, w)‖_X = ‖v‖ + ‖v_x‖ + ‖w‖ + ‖w_x‖` on `ℝ × [0, T]`.
* `Papers.arxiv_2409_06378.classicalLifespan`,
  `Papers.arxiv_2409_06378.classicalLifespan_def`: the maximal classical existence time
  `T(\varepsilon)` in `ℝ≥0∞`.
* `exists_isClassicalWaveSol_of_le`: Theorem 2.1, proving existence of a classical solution on
  `ℝ × [0, T]` whenever
  `0 < \varepsilon \le \varepsilon_0` and `0 < T \le c \varepsilon^{-(p + q - 1)}`.
* `Papers.arxiv_2409_06378.classicalLifespan_ge`: Remark 2.1,
  establishing `ENNReal.ofReal (c * ε ^ (-(p + q - 1))) ≤ classicalLifespan p q ε f g`.

## Source correspondence

* `main.tex` (Sections 2–3, `arXiv:2409.06378`):
  * Theorem 2.1:
    `exists_isClassicalWaveSol_of_le`.
  * Remark 2.1: `classicalLifespan`, `classicalLifespan_ge`.
  * Section 3 iteration norm `‖(v, w)‖_X`: `normX`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2409_06378

open Filter MeasureTheory Set Topology
open scoped ContDiff ENNReal

/-! ### 1. Iteration Space Norm and Classical Lifespan -/

/-- Strip `C^1`-type supremum norm `‖(v, w)‖_X = ‖v‖ + ‖v_x‖ + ‖w‖ + ‖w_x‖` on `ℝ × [0, T]`. -/
@[expose] def normX (T : ℝ) (v w : ℝ × ℝ → ℝ) : ℝ :=
  stripSupNorm T v + stripSupNorm T (partialFst v) +
    stripSupNorm T w + stripSupNorm T (partialFst w)

/-- Definitional unfolding of `normX`. -/
theorem normX_def (T : ℝ) (v w : ℝ × ℝ → ℝ) :
    normX T v w =
      stripSupNorm T v + stripSupNorm T (partialFst v) +
        stripSupNorm T w + stripSupNorm T (partialFst w) :=
  rfl

/-- Nonnegativity of `normX T v w` when `0 ≤ T`. -/
theorem normX_nonneg {T : ℝ} (hT : 0 ≤ T) (v w : ℝ × ℝ → ℝ) : 0 ≤ normX T v w := by
  rw [normX_def]
  have := stripSupNorm_nonneg hT v
  have := stripSupNorm_nonneg hT (partialFst v)
  have := stripSupNorm_nonneg hT w
  have := stripSupNorm_nonneg hT (partialFst w)
  positivity

/-- Maximal existence time (lifespan) `T(ε)` in `ℝ≥0∞` for classical solutions of
`u_{tt} - u_{xx} = |u_t|^p |u_x|^q` with initial data `(ε f, ε g)`. -/
@[expose] def classicalLifespan (p q ε : ℝ) (f g : ℝ → ℝ) : ℝ≥0∞ :=
  ⨆ (T : ℝ) (_ : 0 < T) (_ : ∃ u, IsClassicalWaveSol p q ε T f g u), ENNReal.ofReal T

/-- Definitional unfolding of `classicalLifespan`. -/
theorem classicalLifespan_def (p q ε : ℝ) (f g : ℝ → ℝ) :
    classicalLifespan p q ε f g =
      ⨆ (T : ℝ) (_ : 0 < T) (_ : ∃ u, IsClassicalWaveSol p q ε T f g u), ENNReal.ofReal T :=
  rfl

/-! ### 2. Elementary Power and Operator Helpers -/

private lemma deriv_eq_zero_of_outside_ball {R : ℝ} {h : ℝ → ℝ}
    (hh : ∀ x : ℝ, R < |x| → h x = 0) {x : ℝ} (hx : R < |x|) :
    deriv h x = 0 := by
  have hev : h =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
    filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hx] with y hy
    exact hh y hy
  rw [hev.deriv_eq, deriv_const']

private lemma exists_global_bound_of_compact_supp {R : ℝ} {φ : ℝ → ℝ}
    (hφ : Continuous φ) (hsupp : ∀ x : ℝ, R < |x| → φ x = 0) :
    ∃ M ≥ 0, ∀ x : ℝ, |φ x| ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc : IsCompact (Set.Icc (-|R|) |R|)).bddAbove_image
    hφ.abs.continuousOn
  refine ⟨max M 0, le_max_right M 0, fun x ↦ ?_⟩
  by_cases hx : x ∈ Set.Icc (-|R|) |R|
  · exact (hM ⟨x, hx, rfl⟩).trans (le_max_left M 0)
  · have hgt : R < |x| := by
      by_contra! hle
      have habs := abs_le.mp hle
      have hR_le : R ≤ |R| := le_abs_self R
      exact hx ⟨by linarith [habs.1], by linarith [habs.2]⟩
    rw [hsupp x hgt, abs_zero]
    exact le_max_right M 0

private lemma duhamelDerivOp_sub {U₁ U₂ : ℝ × ℝ → ℝ}
    (hU₁ : Continuous U₁) (hU₂ : Continuous U₂) (z : ℝ × ℝ) :
    duhamelDerivOp U₁ z - duhamelDerivOp U₂ z = duhamelDerivOp (fun y ↦ U₁ y - U₂ y) z := by
  rw [duhamelDerivOp_def, duhamelDerivOp_def, duhamelDerivOp_def]
  have hi1 : IntervalIntegrable (fun s ↦ U₁ (z.1 + z.2 - s, s) + U₁ (z.1 - z.2 + s, s))
      volume 0 z.2 :=
    ((hU₁.comp ((continuous_const.sub continuous_id).prodMk continuous_id)).add
      (hU₁.comp ((continuous_const.add continuous_id).prodMk continuous_id))).intervalIntegrable
      0 z.2
  have hi2 : IntervalIntegrable (fun s ↦ U₂ (z.1 + z.2 - s, s) + U₂ (z.1 - z.2 + s, s))
      volume 0 z.2 :=
    ((hU₂.comp ((continuous_const.sub continuous_id).prodMk continuous_id)).add
      (hU₂.comp ((continuous_const.add continuous_id).prodMk continuous_id))).intervalIntegrable
      0 z.2
  rw [← mul_sub, ← intervalIntegral.integral_sub hi1 hi2]
  congr 1; exact intervalIntegral.integral_congr fun _ _ ↦ by ring

private lemma duhamelConjDerivOp_sub {U₁ U₂ : ℝ × ℝ → ℝ}
    (hU₁ : Continuous U₁) (hU₂ : Continuous U₂) (z : ℝ × ℝ) :
    duhamelConjDerivOp U₁ z - duhamelConjDerivOp U₂ z =
      duhamelConjDerivOp (fun y ↦ U₁ y - U₂ y) z := by
  rw [duhamelConjDerivOp_def, duhamelConjDerivOp_def, duhamelConjDerivOp_def]
  have hi1 : IntervalIntegrable (fun s ↦ U₁ (z.1 + z.2 - s, s) - U₁ (z.1 - z.2 + s, s))
      volume 0 z.2 :=
    ((hU₁.comp ((continuous_const.sub continuous_id).prodMk continuous_id)).sub
      (hU₁.comp ((continuous_const.add continuous_id).prodMk continuous_id))).intervalIntegrable
      0 z.2
  have hi2 : IntervalIntegrable (fun s ↦ U₂ (z.1 + z.2 - s, s) - U₂ (z.1 - z.2 + s, s))
      volume 0 z.2 :=
    ((hU₂.comp ((continuous_const.sub continuous_id).prodMk continuous_id)).sub
      (hU₂.comp ((continuous_const.add continuous_id).prodMk continuous_id))).intervalIntegrable
      0 z.2
  rw [← mul_sub, ← intervalIntegral.integral_sub hi1 hi2]
  congr 1; exact intervalIntegral.integral_congr fun _ _ ↦ by ring

private lemma abs_rpow_sub_two_mul_self {p : ℝ} (hp : 1 < p) (x : ℝ) :
    abs (|x| ^ (p - 2) * x) = |x| ^ (p - 1) := by
  by_cases hx : x = 0
  · subst hx; simp [Real.zero_rpow (by linarith : p - 1 ≠ 0)]
  · rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) _),
      ← Real.rpow_add_one (abs_ne_zero.mpr hx)]
    congr 1; ring

private lemma abs_rpow_sub_abs_rpow_le {p M : ℝ} (hp : 1 < p) {a b : ℝ}
    (ha : |a| ≤ M) (hb : |b| ≤ M) :
    abs (|a| ^ p - |b| ^ p) ≤ p * M ^ (p - 1) * |a - b| := by
  have hlt : ∀ {u v : ℝ}, u < v → |u| ≤ M → |v| ≤ M →
      abs (|v| ^ p - |u| ^ p) ≤ p * M ^ (p - 1) * |v - u| := by
    intro u v huv hu hv
    have hcont : Continuous (fun x : ℝ ↦ |x| ^ p) :=
      continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith)
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ ↦ |x| ^ p)
      (fun x : ℝ ↦ p * |x| ^ (p - 2) * x) huv hcont.continuousOn
      (fun x _ ↦ hasDerivAt_abs_rpow hp x)
    have heq : |v| ^ p - |u| ^ p = (p * (|ξ| ^ (p - 2) * ξ)) * (v - u) := by
      have := (div_eq_iff (sub_ne_zero.mpr huv.ne')).mp hslope.symm
      linarith
    have hξM : |ξ| ≤ M := by rw [abs_le] at hu hv ⊢; exact ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
    rw [heq, abs_mul, abs_mul, abs_of_pos (by linarith : 0 < p), abs_rpow_sub_two_mul_self hp ξ]
    gcongr
  rcases lt_trichotomy a b with hab | rfl | hba
  · rw [abs_sub_comm (|a| ^ p), abs_sub_comm a b]; exact hlt hab ha hb
  · simp
  · exact hlt hba hb ha

private lemma rpow_sub_two_mul_self_of_nonneg {p x : ℝ} (hp : 1 < p) (hx : 0 ≤ x) :
    |x| ^ (p - 2) * x = x ^ (p - 1) := by
  rcases eq_or_lt_of_le hx with rfl | hxpos
  · simp [Real.zero_rpow (by linarith : p - 1 ≠ 0)]
  · rw [abs_of_pos hxpos, ← Real.rpow_add_one hxpos.ne']; congr 1; ring

private lemma rpow_sub_two_mul_self_of_nonpos {p x : ℝ} (hp : 1 < p) (hx : x ≤ 0) :
    |x| ^ (p - 2) * x = -((-x) ^ (p - 1)) := by
  have h1 : |-x| ^ (p - 2) * (-x) = (-x) ^ (p - 1) :=
    rpow_sub_two_mul_self_of_nonneg hp (neg_nonneg.mpr hx)
  rw [abs_neg] at h1; linarith

private lemma hasDerivAt_signed_rpow {p : ℝ} (hp : 2 ≤ p) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ |y| ^ (p - 2) * y) ((p - 1) * |x| ^ (p - 2)) x := by
  have hp1 : 1 < p := by linarith
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have h_ev : (fun y : ℝ ↦ |y| ^ (p - 2) * y) =ᶠ[𝓝 x] fun y ↦ -((-y) ^ (p - 1)) := by
      filter_upwards [Iio_mem_nhds hx] with y hy; exact rpow_sub_two_mul_self_of_nonpos hp1 hy.le
    have hd := (((hasDerivAt_id x).neg).rpow_const (p := p - 1)
      (Or.inl (neg_ne_zero.mpr hx.ne))).neg
    refine (hd.congr_of_eventuallyEq h_ev).congr_deriv ?_
    dsimp only [id, Pi.neg_apply]; rw [abs_of_neg hx, show (p - 1) - 1 = p - 2 by ring]; ring
  · rcases eq_or_lt_of_le hp with rfl | hp2_gt
    · have h_eq : (fun y : ℝ ↦ |y| ^ ((2 : ℝ) - 2) * y) = id := by ext y; norm_num
      rw [h_eq]; convert hasDerivAt_id (0 : ℝ) using 1; norm_num
    · have hp2_pos : 0 < p - 2 := sub_pos.mpr hp2_gt
      rw [hasDerivAt_iff_tendsto_slope_zero]
      simp only [abs_zero, mul_zero, zero_add, sub_zero, smul_eq_mul, Real.zero_rpow hp2_pos.ne']
      have h_lim : Tendsto (fun t : ℝ ↦ |t| ^ (p - 2)) (𝓝[≠] 0) (𝓝 0) := by
        have hc : Continuous (fun t : ℝ ↦ |t| ^ (p - 2)) :=
          continuous_abs.rpow_const fun _ ↦ Or.inr hp2_pos.le
        have h0 := hc.continuousAt (x := 0)
        rw [ContinuousAt, abs_zero, Real.zero_rpow hp2_pos.ne'] at h0
        exact h0.mono_left nhdsWithin_le_nhds
      refine h_lim.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
      calc |t| ^ (p - 2) = |t| ^ (p - 2) * (t⁻¹ * t) := by rw [inv_mul_cancel₀ ht, mul_one]
        _ = t⁻¹ * (|t| ^ (p - 2) * t) := by ring
  · have h_ev : (fun y : ℝ ↦ |y| ^ (p - 2) * y) =ᶠ[𝓝 x] fun y ↦ y ^ (p - 1) := by
      filter_upwards [Ioi_mem_nhds hx] with y hy; exact rpow_sub_two_mul_self_of_nonneg hp1 hy.le
    have hd := (hasDerivAt_id x).rpow_const (p := p - 1) (Or.inl hx.ne')
    refine (hd.congr_of_eventuallyEq h_ev).congr_deriv ?_
    dsimp only [id]; rw [abs_of_pos hx, show (p - 1) - 1 = p - 2 by ring]; ring

private lemma abs_signed_rpow_sub_le {p M : ℝ} (hp : 1 < p) {a b : ℝ}
    (ha : |a| ≤ M) (hb : |b| ≤ M) :
    abs (|a| ^ (p - 2) * a - |b| ^ (p - 2) * b) ≤
      max 2 ((p - 1) * M ^ (p - 2)) * |a - b| ^ min 1 (p - 1) := by
  let C : ℝ := max 2 ((p - 1) * M ^ (p - 2))
  by_cases hp2 : 2 ≤ p
  · rw [min_eq_left (by linarith : (1 : ℝ) ≤ p - 1), Real.rpow_one]
    have hlt : ∀ {u v : ℝ}, u < v → |u| ≤ M → |v| ≤ M →
        abs (|v| ^ (p - 2) * v - |u| ^ (p - 2) * u) ≤ C * |v - u| := by
      intro u v huv hu hv
      have hcont : Continuous (fun x : ℝ ↦ |x| ^ (p - 2) * x) :=
        (continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith)).mul continuous_id
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ ↦ |x| ^ (p - 2) * x)
        (fun x : ℝ ↦ (p - 1) * |x| ^ (p - 2)) huv hcont.continuousOn
        (fun x _ ↦ hasDerivAt_signed_rpow hp2 x)
      have heq : |v| ^ (p - 2) * v - |u| ^ (p - 2) * u = ((p - 1) * |ξ| ^ (p - 2)) * (v - u) :=
        (div_eq_iff (sub_ne_zero.mpr huv.ne')).mp hslope.symm
      have hξM : |ξ| ≤ M := by
        rw [abs_le] at hu hv ⊢; exact ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
      have hd_le : |(p - 1) * |ξ| ^ (p - 2)| ≤ C := by
        rw [abs_of_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg (abs_nonneg _) _))]
        exact (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (abs_nonneg ξ) hξM (by linarith)) (by linarith)).trans
          (le_max_right _ _)
      rw [heq, abs_mul]; exact mul_le_mul_of_nonneg_right hd_le (abs_nonneg _)
    rcases lt_trichotomy a b with hab | rfl | hba
    · rw [abs_sub_comm (|a| ^ (p - 2) * a), abs_sub_comm a b]; exact hlt hab ha hb
    · simp
    · exact hlt hba hb ha
  · push Not at hp2
    rw [min_eq_right (by linarith : p - 1 ≤ 1)]
    have hr0 : 0 ≤ p - 1 := by linarith
    have hr1 : p - 1 ≤ 1 := by linarith
    have h2 : abs (|a| ^ (p - 2) * a - |b| ^ (p - 2) * b) ≤ 2 * |a - b| ^ (p - 1) := by
      rcases le_or_gt 0 a with ha0 | ha0 <;> rcases le_or_gt 0 b with hb0 | hb0
      · rw [rpow_sub_two_mul_self_of_nonneg hp ha0, rpow_sub_two_mul_self_of_nonneg hp hb0]
        calc |a ^ (p - 1) - b ^ (p - 1)| ≤ |a - b| ^ (p - 1) :=
              Real.abs_rpow_sub_rpow_le ha0 hb0 hr0 hr1
          _ ≤ 2 * |a - b| ^ (p - 1) := by linarith [Real.rpow_nonneg (abs_nonneg (a - b)) (p - 1)]
      · rw [rpow_sub_two_mul_self_of_nonneg hp ha0, rpow_sub_two_mul_self_of_nonpos hp hb0.le,
          sub_neg_eq_add,
          abs_of_nonneg (add_nonneg (Real.rpow_nonneg ha0 _)
            (Real.rpow_nonneg (neg_nonneg.mpr hb0.le) _)),
          abs_of_nonneg (by linarith : 0 ≤ a - b)]
        linarith [Real.rpow_le_rpow ha0 (by linarith : a ≤ a - b) hr0,
          Real.rpow_le_rpow (neg_nonneg.mpr hb0.le) (by linarith : -b ≤ a - b) hr0]
      · rw [rpow_sub_two_mul_self_of_nonpos hp ha0.le, rpow_sub_two_mul_self_of_nonneg hp hb0]
        have heq : -((-a) ^ (p - 1)) - b ^ (p - 1) = -((-a) ^ (p - 1) + b ^ (p - 1)) := by ring
        rw [heq, abs_neg,
          abs_of_nonneg (add_nonneg (Real.rpow_nonneg (neg_nonneg.mpr ha0.le) _)
            (Real.rpow_nonneg hb0 _)),
          abs_of_nonpos (by linarith : a - b ≤ 0)]
        linarith [Real.rpow_le_rpow (neg_nonneg.mpr ha0.le) (by linarith : -a ≤ -(a - b)) hr0,
          Real.rpow_le_rpow hb0 (by linarith : b ≤ -(a - b)) hr0]
      · rw [rpow_sub_two_mul_self_of_nonpos hp ha0.le, rpow_sub_two_mul_self_of_nonpos hp hb0.le]
        have heq : -((-a) ^ (p - 1)) - -((-b) ^ (p - 1)) =
            -(((-a) ^ (p - 1)) - (-b) ^ (p - 1)) := by ring
        have hdiff : |-a - -b| = |a - b| := by
          rw [show (-a - -b : ℝ) = -(a - b) by ring, abs_neg]
        rw [heq, abs_neg]
        calc |(-a) ^ (p - 1) - (-b) ^ (p - 1)| ≤ |-a - -b| ^ (p - 1) :=
              Real.abs_rpow_sub_rpow_le (neg_nonneg.mpr ha0.le) (neg_nonneg.mpr hb0.le) hr0 hr1
          _ = |a - b| ^ (p - 1) := by rw [hdiff]
          _ ≤ 2 * |a - b| ^ (p - 1) := by linarith [Real.rpow_nonneg (abs_nonneg (a - b)) (p - 1)]
    exact h2.trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (abs_nonneg _) _))

private lemma abs_rpow_mul_rpow_le {p q M a b : ℝ} (hp : 0 < p) (hq : 0 < q) (hM : 0 < M)
    (ha : |a| ≤ M) (hb : |b| ≤ M) :
    abs (|a| ^ p * |b| ^ q) ≤ M ^ (p + q) := by
  rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
    (Real.rpow_nonneg (abs_nonneg _) _))]
  calc |a| ^ p * |b| ^ q ≤ M ^ p * M ^ q := by gcongr
    _ = M ^ (p + q) := (Real.rpow_add hM p q).symm

private lemma abs_rpow_sub_mul_rpow_le {p q M a b w : ℝ} (hp : 1 < p) (hq : 0 < q) (hM : 0 < M)
    (ha : |a| ≤ M) (hb : |b| ≤ M) (hw : |w| ≤ M) :
    abs ((|a| ^ p - |b| ^ p) * |w| ^ q) ≤ p * M ^ (p + q - 1) * |a - b| := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  calc abs (|a| ^ p - |b| ^ p) * |w| ^ q
      ≤ (p * M ^ (p - 1) * |a - b|) * M ^ q :=
        mul_le_mul (abs_rpow_sub_abs_rpow_le hp ha hb) (by gcongr)
          (Real.rpow_nonneg (abs_nonneg _) _) (by positivity)
    _ = p * (M ^ (p - 1) * M ^ q) * |a - b| := by ring
    _ = p * M ^ (p + q - 1) * |a - b| := by
        rw [← Real.rpow_add hM, show (p - 1) + q = p + q - 1 by ring]

private lemma abs_signed_prod_le {p q M v vx w : ℝ} (hp : 1 < p) (hq : 1 < q) (hM : 0 < M)
    (hv : |v| ≤ M) (hvx : |vx| ≤ M) (hw : |w| ≤ M) :
    abs (p * (|v| ^ (p - 2) * v) * vx * |w| ^ q) ≤ p * M ^ (p + q) := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hq_pos : 0 < q := zero_lt_one.trans hq
  rw [abs_mul, abs_mul, abs_mul, abs_of_pos hp_pos, abs_rpow_sub_two_mul_self hp,
    abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  calc p * |v| ^ (p - 1) * |vx| * |w| ^ q
      ≤ p * M ^ (p - 1) * M * M ^ q :=
        mul_le_mul (mul_le_mul (by gcongr) hvx (abs_nonneg _) (by positivity))
          (by gcongr) (Real.rpow_nonneg (abs_nonneg _) _) (by positivity)
    _ = p * (M ^ (p - 1) * M ^ (1 : ℝ) * M ^ q) := by rw [Real.rpow_one]; ring
    _ = p * M ^ (p + q) := by rw [← Real.rpow_add hM, ← Real.rpow_add hM]; congr 2; ring

private lemma abs_nonlin_grad_le {p q M : ℝ} (hp : 1 < p) (hq : 1 < q) (hM : 0 < M)
    {v w vx wx : ℝ} (hv : |v| ≤ M) (hw : |w| ≤ M) (hvx : |vx| ≤ M) (hwx : |wx| ≤ M) :
    |p * |v| ^ (p - 2) * v * vx * |w| ^ q + q * |w| ^ (q - 2) * w * wx * |v| ^ p| ≤
      (p + q) * M ^ (p + q) := by
  have h1 : |p * |v| ^ (p - 2) * v * vx * |w| ^ q| ≤ p * M ^ (p + q) := by
    convert abs_signed_prod_le hp hq hM hv hvx hw using 2; ring
  have h2 : |q * |w| ^ (q - 2) * w * wx * |v| ^ p| ≤ q * M ^ (p + q) := by
    have h := abs_signed_prod_le hq hp hM hw hwx hv
    rw [show q * (|w| ^ (q - 2) * w) * wx * |v| ^ p =
        q * |w| ^ (q - 2) * w * wx * |v| ^ p by ring,
      show M ^ (q + p) = M ^ (p + q) by congr 1; ring] at h
    exact h
  exact (abs_add_le _ _).trans (by linarith)

/-! ### 3. Geometric Series and `C^1` Strip Convergence Helpers -/

private lemma geometric_rec_bound {δ : ℕ → ℝ} {K₂ r : ℝ}
    (hδ0 : ∀ j : ℕ, 0 ≤ δ j) (hK₂ : 0 ≤ K₂) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hrec : ∀ j : ℕ, δ (j + 1) ≤ (1 / 2 : ℝ) * δ j + K₂ * r ^ j) :
    ∃ K ≥ 0, ∃ ρ : ℝ, (1 / 2 : ℝ) ≤ ρ ∧ r ≤ ρ ∧ ρ < 1 ∧ ∀ j : ℕ, δ j ≤ K * ρ ^ j := by
  let ρ : ℝ := max (3 / 4 : ℝ) r
  let K : ℝ := δ 0 + 4 * K₂
  have hρ_half : (1 / 2 : ℝ) ≤ ρ := le_trans (by norm_num) (le_max_left _ _)
  have hρ0 : 0 ≤ ρ := le_trans (by norm_num) hρ_half
  have hρ1 : ρ < 1 := max_lt (by norm_num) hr1
  have hK0 : 0 ≤ K := by have := hδ0 0; positivity
  refine ⟨K, hK0, ρ, hρ_half, le_max_right _ _, hρ1, fun j ↦ ?_⟩
  induction j with
  | zero => simp [K, hK₂]
  | succ j ih =>
    have hr_le : r ^ j ≤ ρ ^ j := pow_le_pow_left₀ hr0 (le_max_right _ _) j
    have hstep : (1 / 2 : ℝ) * K + K₂ ≤ ρ * K := by
      have h34 : (1 / 2 : ℝ) * K + K₂ ≤ (3 / 4 : ℝ) * K := by dsimp [K]; linarith [hδ0 0]
      exact h34.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hK0)
    calc δ (j + 1) ≤ (1 / 2 : ℝ) * δ j + K₂ * r ^ j := hrec j
      _ ≤ (1 / 2 : ℝ) * (K * ρ ^ j) + K₂ * ρ ^ j := by gcongr
      _ = ((1 / 2 : ℝ) * K + K₂) * ρ ^ j := by ring
      _ ≤ (ρ * K) * ρ ^ j := mul_le_mul_of_nonneg_right hstep (pow_nonneg hρ0 j)
      _ = K * ρ ^ (j + 1) := by rw [pow_succ']; ring

private lemma uniformCauchySeqOn_of_geometric_step {F : ℕ → ℝ × ℝ → ℝ} {S : Set (ℝ × ℝ)}
    {C ρ : ℝ} (hC : 0 ≤ C) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hstep : ∀ j : ℕ, ∀ z ∈ S, |F (j + 1) z - F j z| ≤ C * ρ ^ j) :
    UniformCauchySeqOn F atTop S := by
  rw [Metric.uniformCauchySeqOn_iff]
  intro ε' hε'
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hgeom : ∀ k m : ℕ, k ≤ m → ∀ z ∈ S, |F m z - F k z| ≤ C * ρ ^ k / (1 - ρ) := by
    intro k m hkm z hz
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
    clear hkm
    have hd_bound : |F (k + d) z - F k z| ≤ C * ρ ^ k * (1 - ρ ^ d) / (1 - ρ) := by
      induction d with
      | zero => simp
      | succ d ih =>
        have htri : |F (k + (d + 1)) z - F k z| ≤
            |F (k + d + 1) z - F (k + d) z| + |F (k + d) z - F k z| := by
          rw [show F (k + (d + 1)) z - F k z =
            (F (k + d + 1) z - F (k + d) z) + (F (k + d) z - F k z) by rw [Nat.add_assoc]; ring]
          exact abs_add_le _ _
        calc |F (k + (d + 1)) z - F k z|
            ≤ |F (k + d + 1) z - F (k + d) z| + |F (k + d) z - F k z| := htri
          _ ≤ C * ρ ^ (k + d) + C * ρ ^ k * (1 - ρ ^ d) / (1 - ρ) :=
              add_le_add (hstep (k + d) z hz) ih
          _ = C * ρ ^ k * (1 - ρ ^ (d + 1)) / (1 - ρ) := by
              rw [pow_add, pow_succ]; field_simp; ring
    have hnum : C * ρ ^ k * (1 - ρ ^ d) ≤ C * ρ ^ k := by
      nlinarith [mul_nonneg hC (pow_nonneg hρ0 k), pow_nonneg hρ0 d]
    exact hd_bound.trans (div_le_div_of_nonneg_right hnum h1ρ.le)
  have htend : Tendsto (fun N : ℕ ↦ C * ρ ^ N / (1 - ρ)) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).const_mul C).div_const (1 - ρ)
  obtain ⟨N, hN⟩ := (Metric.tendsto_nhds.mp htend ε' hε').exists
  refine ⟨N, fun m hm n hn z hz ↦ ?_⟩
  have hN_lt : C * ρ ^ N / (1 - ρ) < ε' := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hN; exact hN
  have hmono : ∀ r : ℕ, N ≤ r → C * ρ ^ r / (1 - ρ) ≤ C * ρ ^ N / (1 - ρ) := fun r hr ↦
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hρ0 hρ1.le hr) hC) h1ρ.le
  rw [Real.dist_eq]
  rcases le_total n m with hnm | hmn
  · exact (hgeom n m hnm z hz).trans_lt ((hmono n hn).trans_lt hN_lt)
  · rw [abs_sub_comm]; exact (hgeom m n hmn z hz).trans_lt ((hmono m hm).trans_lt hN_lt)

private lemma abs_sub_le_of_mem_uIcc {a b y : ℝ} (hy : y ∈ Set.uIcc a b) :
    |y - a| ≤ |b - a| := by
  rw [Set.uIcc_eq_union] at hy
  rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [abs_of_nonneg (sub_nonneg.mpr h1), abs_of_nonneg (sub_nonneg.mpr (h1.trans h2))]; linarith
  · rw [abs_of_nonpos (sub_nonpos.mpr h2), abs_of_nonpos (sub_nonpos.mpr (h1.trans h2))]; linarith

private lemma tendsto_intervalIntegral_of_tendstoUniformlyOn
    {S : Set (ℝ × ℝ)} {G : ℕ → ℝ × ℝ → ℝ} {g : ℝ × ℝ → ℝ}
    (hG_c : ∀ j : ℕ, Continuous (G j)) (hg_c : ContinuousOn g S)
    (hG_lim : TendstoUniformlyOn G g atTop S)
    {γ : ℝ → ℝ × ℝ} (hγ_c : Continuous γ) (a b : ℝ) (hγ_mem : ∀ s ∈ Set.uIcc a b, γ s ∈ S) :
    Tendsto (fun j : ℕ ↦ ∫ s in a..b, G j (γ s)) atTop (𝓝 (∫ s in a..b, g (γ s))) := by
  rw [Metric.tendsto_nhds]; intro ε' hε'
  have hlen : 0 < |b - a| + 1 := by linarith [abs_nonneg (b - a)]
  have hη : 0 < ε' / (|b - a| + 1) := div_pos hε' hlen
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hG_lim _ hη] with j hj
  have hi_j : IntervalIntegrable (fun s ↦ G j (γ s)) volume a b :=
    ((hG_c j).comp hγ_c).intervalIntegrable a b
  have hi_l : IntervalIntegrable (fun s ↦ g (γ s)) volume a b :=
    (hg_c.comp hγ_c.continuousOn hγ_mem).intervalIntegrable
  rw [Real.dist_eq, ← intervalIntegral.integral_sub hi_j hi_l, ← Real.norm_eq_abs]
  have hnorm : ‖∫ s in a..b, (G j (γ s) - g (γ s))‖ ≤ (ε' / (|b - a| + 1)) * |b - a| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
    rw [Real.norm_eq_abs, abs_sub_comm, ← Real.dist_eq]
    exact (hj (γ s) (hγ_mem s (Set.uIoc_subset_uIcc hs))).le
  calc ‖∫ s in a..b, (G j (γ s) - g (γ s))‖
      ≤ (ε' / (|b - a| + 1)) * |b - a| := hnorm
    _ < (ε' / (|b - a| + 1)) * (|b - a| + 1) := mul_lt_mul_of_pos_left (by linarith) hη
    _ = ε' := div_mul_cancel₀ ε' hlen.ne'

private lemma contDiffOn_one_strip_of_tendstoUniformlyOn {T : ℝ} (hT : 0 < T)
    {F Fx Ft : ℕ → ℝ × ℝ → ℝ} {f fx ft : ℝ × ℝ → ℝ}
    (hF_c1 : ∀ j : ℕ, ContDiff ℝ 1 (F j))
    (hFx_eq : ∀ j : ℕ, Fx j = partialFst (F j))
    (hFt_eq : ∀ j : ℕ, Ft j = partialSnd (F j))
    (hF_lim : TendstoUniformlyOn F f atTop (Set.univ ×ˢ Set.Icc 0 T))
    (hFx_lim : TendstoUniformlyOn Fx fx atTop (Set.univ ×ˢ Set.Icc 0 T))
    (hFt_lim : TendstoUniformlyOn Ft ft atTop (Set.univ ×ˢ Set.Icc 0 T)) :
    ContDiffOn ℝ 1 f (Set.univ ×ˢ Set.Icc 0 T) := by
  let S : Set (ℝ × ℝ) := Set.univ ×ˢ Set.Icc 0 T
  have hS_ud : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT)
  have hFx_c : ∀ j : ℕ, Continuous (Fx j) := fun j ↦ by
    rw [hFx_eq j]
    have h1 : ContDiffOn ℝ ((0 : ℕ∞) + 1) (F j) Set.univ := by
      simpa using contDiffOn_univ.mpr (hF_c1 j)
    exact (contDiffOn_univ.mp (h1.partialFst isOpen_univ)).continuous
  have hFt_c : ∀ j : ℕ, Continuous (Ft j) := fun j ↦ by
    rw [hFt_eq j]
    have h1 : ContDiffOn ℝ ((0 : ℕ∞) + 1) (F j) Set.univ := by
      simpa using contDiffOn_univ.mpr (hF_c1 j)
    exact (contDiffOn_univ.mp (h1.partialSnd isOpen_univ)).continuous
  have hFx_cont : ContinuousOn fx S :=
    hFx_lim.continuousOn (Frequently.of_forall fun j ↦ (hFx_c j).continuousOn)
  have hFt_cont : ContinuousOn ft S :=
    hFt_lim.continuousOn (Frequently.of_forall fun j ↦ (hFt_c j).continuousOn)
  have huIcc : ∀ {a b : ℝ}, a ∈ Set.Icc 0 T → b ∈ Set.Icc 0 T →
      ∀ s ∈ Set.uIcc a b, s ∈ Set.Icc 0 T := by
    intro a b ha hb s hs; rw [Set.uIcc_eq_union] at hs
    rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨ha.1.trans h1, h2.trans hb.2⟩
    · exact ⟨hb.1.trans h1, h2.trans ha.2⟩
  have hftc : ∀ p ∈ S, ∀ q ∈ S,
      f q - f p = (∫ y in p.1..q.1, fx (y, q.2)) + (∫ s in p.2..q.2, ft (p.1, s)) := by
    intro p hp q hq
    have hseq : ∀ j : ℕ, F j q - F j p =
        (∫ y in p.1..q.1, Fx j (y, q.2)) + (∫ s in p.2..q.2, Ft j (p.1, s)) := by
      intro j
      have hd_fst : ∀ y ∈ Set.uIcc p.1 q.1,
          HasDerivAt (fun x ↦ F j (x, q.2)) (Fx j (y, q.2)) y := fun y _ ↦ by
        have hfd := ((hF_c1 j).differentiable one_ne_zero (y, q.2)).hasFDerivAt
        rw [hFx_eq j]; simpa [hfd.partialFst_eq] using hfd.hasDerivAt_fst
      have hd_snd : ∀ s ∈ Set.uIcc p.2 q.2,
          HasDerivAt (fun t ↦ F j (p.1, t)) (Ft j (p.1, s)) s := fun s _ ↦ by
        have hfd := ((hF_c1 j).differentiable one_ne_zero (p.1, s)).hasFDerivAt
        rw [hFt_eq j]; simpa [hfd.partialSnd_eq] using hfd.hasDerivAt_snd
      have hi1 : IntervalIntegrable (fun y ↦ Fx j (y, q.2)) volume p.1 q.1 :=
        ((hFx_c j).comp (continuous_id.prodMk continuous_const)).intervalIntegrable p.1 q.1
      have hi2 : IntervalIntegrable (fun s ↦ Ft j (p.1, s)) volume p.2 q.2 :=
        ((hFt_c j).comp (continuous_const.prodMk continuous_id)).intervalIntegrable p.2 q.2
      linarith [intervalIntegral.integral_eq_sub_of_hasDerivAt hd_fst hi1,
        intervalIntegral.integral_eq_sub_of_hasDerivAt hd_snd hi2]
    have hlim_fst := tendsto_intervalIntegral_of_tendstoUniformlyOn hFx_c hFx_cont hFx_lim
      (continuous_id.prodMk (continuous_const (y := q.2))) p.1 q.1 (fun _ _ ↦ ⟨trivial, hq.2⟩)
    have hlim_snd := tendsto_intervalIntegral_of_tendstoUniformlyOn hFt_c hFt_cont hFt_lim
      ((continuous_const (y := p.1)).prodMk continuous_id) p.2 q.2
      (fun s hs ↦ ⟨trivial, huIcc hp.2 hq.2 s hs⟩)
    exact tendsto_nhds_unique
      (((hF_lim.tendsto_at hq).sub (hF_lim.tendsto_at hp)).congr hseq) (hlim_fst.add hlim_snd)
  let L : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ :=
    fun p ↦ (fx p) • ContinuousLinearMap.fst ℝ ℝ ℝ + (ft p) • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hfd : ∀ p ∈ S, HasFDerivWithinAt f (L p) S p := by
    intro p hp
    rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro ε' hε'
    obtain ⟨δ₁, hδ₁, hball₁⟩ :=
      Metric.continuousWithinAt_iff.mp (hFx_cont p hp) (ε' / 2) (half_pos hε')
    obtain ⟨δ₂, hδ₂, hball₂⟩ :=
      Metric.continuousWithinAt_iff.mp (hFt_cont p hp) (ε' / 2) (half_pos hε')
    filter_upwards [inter_mem_nhdsWithin S (Metric.ball_mem_nhds p (lt_min hδ₁ hδ₂))] with
      q ⟨hq, hq_ball⟩
    rw [Metric.mem_ball, dist_eq_norm, Prod.norm_def] at hq_ball
    have hq1_lt : |q.1 - p.1| < min δ₁ δ₂ := lt_of_le_of_lt (le_max_left _ _) hq_ball
    have hq2_lt : |q.2 - p.2| < min δ₁ δ₂ := lt_of_le_of_lt (le_max_right _ _) hq_ball
    have hrem : f q - f p - L p (q - p) =
        (∫ y in p.1..q.1, (fx (y, q.2) - fx p)) + (∫ s in p.2..q.2, (ft (p.1, s) - ft p)) := by
      have hL : L p (q - p) = (∫ y in p.1..q.1, fx p) + (∫ s in p.2..q.2, ft p) := by
        simp [L, intervalIntegral.integral_const]; ring
      have hi1 : IntervalIntegrable (fun y ↦ fx (y, q.2)) volume p.1 q.1 :=
        (hFx_cont.comp (continuous_id.prodMk continuous_const).continuousOn
          (fun _ _ ↦ ⟨trivial, hq.2⟩)).intervalIntegrable
      have hi2 : IntervalIntegrable (fun s ↦ ft (p.1, s)) volume p.2 q.2 :=
        (hFt_cont.comp (continuous_const.prodMk continuous_id).continuousOn
          (fun s hs ↦ ⟨trivial, huIcc hp.2 hq.2 s hs⟩)).intervalIntegrable
      rw [hftc p hp q hq, hL]
      calc ((∫ y in p.1..q.1, fx (y, q.2)) + ∫ s in p.2..q.2, ft (p.1, s)) -
            ((∫ y in p.1..q.1, fx p) + ∫ s in p.2..q.2, ft p)
          = ((∫ y in p.1..q.1, fx (y, q.2)) - ∫ y in p.1..q.1, fx p) +
              ((∫ s in p.2..q.2, ft (p.1, s)) - ∫ s in p.2..q.2, ft p) := by ring
        _ = (∫ y in p.1..q.1, (fx (y, q.2) - fx p)) + (∫ s in p.2..q.2, (ft (p.1, s) - ft p)) := by
            rw [← intervalIntegral.integral_sub hi1 intervalIntegrable_const,
              ← intervalIntegral.integral_sub hi2 intervalIntegrable_const]
    rw [Real.norm_eq_abs, hrem]
    have hint1 : |∫ y in p.1..q.1, (fx (y, q.2) - fx p)| ≤ (ε' / 2) * |q.1 - p.1| := by
      rw [← Real.norm_eq_abs]
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy ↦ ?_
      have hdist : dist (y, q.2) p < δ₁ := by
        rw [dist_eq_norm, Prod.norm_def]
        exact max_lt
          (lt_of_le_of_lt (abs_sub_le_of_mem_uIcc (Set.uIoc_subset_uIcc hy))
            (lt_of_lt_of_le hq1_lt (min_le_left _ _)))
          (lt_of_lt_of_le hq2_lt (min_le_left _ _))
      rw [Real.norm_eq_abs, ← Real.dist_eq]
      exact (hball₁ (x := (y, q.2)) ⟨trivial, hq.2⟩ hdist).le
    have hint2 : |∫ s in p.2..q.2, (ft (p.1, s) - ft p)| ≤ (ε' / 2) * |q.2 - p.2| := by
      rw [← Real.norm_eq_abs]
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
      have hs_u := Set.uIoc_subset_uIcc hs
      have hdist : dist (p.1, s) p < δ₂ := by
        rw [dist_eq_norm, Prod.norm_def]
        exact max_lt (by simpa using hδ₂)
          (lt_of_le_of_lt (abs_sub_le_of_mem_uIcc hs_u) (lt_of_lt_of_le hq2_lt (min_le_right _ _)))
      rw [Real.norm_eq_abs, ← Real.dist_eq]
      exact (hball₂ (x := (p.1, s)) ⟨trivial, huIcc hp.2 hq.2 s hs_u⟩ hdist).le
    exact (abs_add_le _ _).trans (calc
      |∫ y in p.1..q.1, (fx (y, q.2) - fx p)| + |∫ s in p.2..q.2, (ft (p.1, s) - ft p)|
        ≤ (ε' / 2) * |q.1 - p.1| + (ε' / 2) * |q.2 - p.2| := add_le_add hint1 hint2
      _ ≤ (ε' / 2) * ‖q - p‖ + (ε' / 2) * ‖q - p‖ := by
          rw [Prod.norm_def]; gcongr; exacts [le_max_left _ _, le_max_right _ _]
      _ = ε' * ‖q - p‖ := by ring)
  have hL_cont : ContinuousOn L S :=
    (hFx_cont.smul continuousOn_const).add (hFt_cont.smul continuousOn_const)
  have h1 : (1 : WithTop ℕ∞) = (0 : WithTop ℕ∞) + 1 := rfl
  rw [h1, contDiffOn_succ_iff_fderivWithin hS_ud]
  exact ⟨fun p hp ↦ (hfd p hp).differentiableWithinAt, fun h ↦ absurd h (by decide),
    contDiffOn_zero.mpr (hL_cont.congr fun p hp ↦ (hfd p hp).fderivWithin (hS_ud p hp))⟩

/-! ### 4. Picard Bounds, Contraction, and Limit Passage -/

private lemma picard_bddAbove {p q ε R T : ℝ} (hp : 1 < p) (hq : 1 < q)
    {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g)
    (hf_supp : ∀ x : ℝ, R < |x| → f x = 0) (hg_supp : ∀ x : ℝ, R < |x| → g x = 0)
    (j : ℕ) :
    BddAbove ((fun z ↦ |picardV p q ε f g j z|) '' (Set.univ ×ˢ Set.Icc 0 T)) ∧
      BddAbove ((fun z ↦ |picardW p q ε f g j z|) '' (Set.univ ×ˢ Set.Icc 0 T)) ∧
      BddAbove ((fun z ↦ |partialFst (picardV p q ε f g j) z|) '' (Set.univ ×ˢ Set.Icc 0 T)) ∧
      BddAbove ((fun z ↦ |partialFst (picardW p q ε f g j) z|) '' (Set.univ ×ˢ Set.Icc 0 T)) := by
  have hc1 := contDiff_picardVW (ε := ε) hp hq hf hg j
  have hsupp : ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, t + R < |x| →
      picardV p q ε f g j (x, t) = 0 ∧ picardW p q ε f g j (x, t) = 0 ∧
        partialFst (picardV p q ε f g j) (x, t) = 0 ∧
        partialFst (picardW p q ε f g j) (x, t) = 0 :=
    fun x _ ht hx ↦ coneSupport_picardVW hp hq hf hg hf_supp hg_supp j x ht.1 hx
  have hvx_c : Continuous (partialFst (picardV p q ε f g j)) := by
    have h1 : ContDiffOn ℝ ((0 : ℕ∞) + 1) (picardV p q ε f g j) Set.univ := by
      simpa using contDiffOn_univ.mpr hc1.1
    exact (contDiffOn_univ.mp (h1.partialFst isOpen_univ)).continuous
  have hwx_c : Continuous (partialFst (picardW p q ε f g j)) := by
    have h1 : ContDiffOn ℝ ((0 : ℕ∞) + 1) (picardW p q ε f g j) Set.univ := by
      simpa using contDiffOn_univ.mpr hc1.2
    exact (contDiffOn_univ.mp (h1.partialFst isOpen_univ)).continuous
  exact ⟨bddAbove_abs_strip_of_cone_support hc1.1.continuous
      (fun x t ht hx ↦ (hsupp x t ht hx).1),
    bddAbove_abs_strip_of_cone_support hc1.2.continuous
      (fun x t ht hx ↦ (hsupp x t ht hx).2.1),
    bddAbove_abs_strip_of_cone_support hvx_c
      (fun x t ht hx ↦ (hsupp x t ht hx).2.2.1),
    bddAbove_abs_strip_of_cone_support hwx_c
      (fun x t ht hx ↦ (hsupp x t ht hx).2.2.2)⟩

private lemma picard_pt_bound_of_normX {T M : ℝ} (hT : 0 < T)
    {v w : ℝ × ℝ → ℝ}
    (hbdd : BddAbove ((fun z ↦ |v z|) '' (Set.univ ×ˢ Set.Icc 0 T)) ∧
      BddAbove ((fun z ↦ |w z|) '' (Set.univ ×ˢ Set.Icc 0 T)) ∧
      BddAbove ((fun z ↦ |partialFst v z|) '' (Set.univ ×ˢ Set.Icc 0 T)) ∧
      BddAbove ((fun z ↦ |partialFst w z|) '' (Set.univ ×ˢ Set.Icc 0 T)))
    (hnorm : normX T v w ≤ M) (y : ℝ) {s : ℝ} (hs : s ∈ Set.Icc 0 T) :
    |v (y, s)| ≤ M ∧ |w (y, s)| ≤ M ∧ |partialFst v (y, s)| ≤ M ∧ |partialFst w (y, s)| ≤ M := by
  rw [normX_def] at hnorm
  have h1 := stripSupNorm_nonneg hT.le v
  have h2 := stripSupNorm_nonneg hT.le (partialFst v)
  have h3 := stripSupNorm_nonneg hT.le w
  have h4 := stripSupNorm_nonneg hT.le (partialFst w)
  exact ⟨(abs_le_stripSupNorm hbdd.1 y hs).trans (by linarith),
    (abs_le_stripSupNorm hbdd.2.1 y hs).trans (by linarith),
    (abs_le_stripSupNorm hbdd.2.2.1 y hs).trans (by linarith),
    (abs_le_stripSupNorm hbdd.2.2.2 y hs).trans (by linarith)⟩

private lemma picard_uniform_normX_bound {p q R A₀ ε T : ℝ} (hp : 1 < p) (hq : 1 < q)
    (hA₀ : 0 < A₀) (hε : 0 < ε) (hT : 0 < T)
    {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g)
    (hf_supp : ∀ x : ℝ, R < |x| → f x = 0) (hg_supp : ∀ x : ℝ, R < |x| → g x = 0)
    (hnorm0 : normX T (picardV p q ε f g 0) (picardW p q ε f g 0) ≤ A₀ * ε)
    (hsmall : 2 * (1 + p + q) * T * (2 * A₀ * ε) ^ (p + q) ≤ A₀ * ε) (j : ℕ) :
    normX T (picardV p q ε f g j) (picardW p q ε f g j) ≤ 2 * A₀ * ε := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hq_pos : 0 < q := zero_lt_one.trans hq
  let M : ℝ := 2 * A₀ * ε
  have hM_pos : 0 < M := by positivity
  induction j with
  | zero => linarith [hnorm0, mul_pos hA₀ hε]
  | succ j ih =>
    have hbdd_j := picard_bddAbove (ε := ε) (T := T) hp hq hf hg hf_supp hg_supp j
    have hbdd_0 := picard_bddAbove (ε := ε) (T := T) hp hq hf hg hf_supp hg_supp 0
    have hpt := fun y {s} (hs : s ∈ Set.Icc 0 T) ↦ picard_pt_bound_of_normX hT hbdd_j ih y hs
    let U : ℝ × ℝ → ℝ := fun z ↦
      |picardV p q ε f g j z| ^ p * |picardW p q ε f g j z| ^ q
    let W : ℝ × ℝ → ℝ := fun z ↦
      p * |picardV p q ε f g j z| ^ (p - 2) * picardV p q ε f g j z *
        partialFst (picardV p q ε f g j) z * |picardW p q ε f g j z| ^ q +
      q * |picardW p q ε f g j z| ^ (q - 2) * picardW p q ε f g j z *
        partialFst (picardW p q ε f g j) z * |picardV p q ε f g j z| ^ p
    have hU_pt : ∀ y : ℝ, ∀ s ∈ Set.Icc 0 T, |U (y, s)| ≤ M ^ (p + q) := fun y s hs ↦ by
      obtain ⟨hv, hw, _, _⟩ := hpt y hs
      exact abs_rpow_mul_rpow_le hp_pos hq_pos hM_pos hv hw
    have hW_pt : ∀ y : ℝ, ∀ s ∈ Set.Icc 0 T, |W (y, s)| ≤ (p + q) * M ^ (p + q) := fun y s hs ↦ by
      obtain ⟨hv, hw, hvx, hwx⟩ := hpt y hs
      exact abs_nonlin_grad_le hp hq hM_pos hv hw hvx hwx
    have hv_le : stripSupNorm T (picardV p q ε f g (j + 1)) ≤
        stripSupNorm T (picardV p q ε f g 0) + T * M ^ (p + q) :=
      stripSupNorm_le hT.le fun x t ht ↦ by
        rw [picardV_succ]
        exact (abs_add_le _ _).trans (add_le_add
          (abs_le_stripSupNorm hbdd_0.1 x ht) (abs_duhamelDerivOp_le_mul ht.1 ht.2 hU_pt))
    have hw_le : stripSupNorm T (picardW p q ε f g (j + 1)) ≤
        stripSupNorm T (picardW p q ε f g 0) + T * M ^ (p + q) :=
      stripSupNorm_le hT.le fun x t ht ↦ by
        rw [picardW_succ]
        exact (abs_add_le _ _).trans (add_le_add
          (abs_le_stripSupNorm hbdd_0.2.1 x ht) (abs_duhamelConjDerivOp_le_mul ht.1 ht.2 hU_pt))
    have hvx_le : stripSupNorm T (partialFst (picardV p q ε f g (j + 1))) ≤
        stripSupNorm T (partialFst (picardV p q ε f g 0)) + T * ((p + q) * M ^ (p + q)) :=
      stripSupNorm_le hT.le fun x t ht ↦ by
        have h0eq : partialFst (picardV p q ε f g 0) (x, t) = ε * uZeroTX f g (x, t) := by
          have hfun : picardV p q ε f g 0 = fun q ↦ ε • uZeroT f g q := rfl
          rw [hfun, partialFst_const_smul, smul_eq_mul, partialFst_uZeroT hf hg]
        rw [partialFst_picardV hp hq hf hg j (x, t), ← h0eq]
        exact (abs_add_le _ _).trans (add_le_add
          (abs_le_stripSupNorm hbdd_0.2.2.1 x ht) (abs_duhamelDerivOp_le_mul ht.1 ht.2 hW_pt))
    have hwx_le : stripSupNorm T (partialFst (picardW p q ε f g (j + 1))) ≤
        stripSupNorm T (partialFst (picardW p q ε f g 0)) + T * ((p + q) * M ^ (p + q)) :=
      stripSupNorm_le hT.le fun x t ht ↦ by
        have h0eq : partialFst (picardW p q ε f g 0) (x, t) = ε * uZeroXX f g (x, t) := by
          have hfun : picardW p q ε f g 0 = fun q ↦ ε • uZeroX f g q := rfl
          rw [hfun, partialFst_const_smul, smul_eq_mul, partialFst_uZeroX hf hg]
        rw [partialFst_picardW hp hq hf hg j (x, t), ← h0eq]
        exact (abs_add_le _ _).trans (add_le_add
          (abs_le_stripSupNorm hbdd_0.2.2.2 x ht) (abs_duhamelConjDerivOp_le_mul ht.1 ht.2 hW_pt))
    rw [normX_def]; rw [normX_def] at hnorm0
    linarith [hv_le, hw_le, hvx_le, hwx_le, hnorm0, hsmall]

private lemma tendsto_duhamelOps_of_tendstoUniformlyOn {p q T M : ℝ}
    (hp : 1 < p) (hq : 1 < q) (hT : 0 < T) (hM : 0 < M)
    {v w : ℕ → ℝ × ℝ → ℝ} {vLim wLim : ℝ × ℝ → ℝ}
    (hv_cont : ∀ j : ℕ, Continuous (v j)) (hw_cont : ∀ j : ℕ, Continuous (w j))
    (hvLim_c1 : ContDiffOn ℝ 1 vLim (Set.univ ×ˢ Set.Icc 0 T))
    (hwLim_c1 : ContDiffOn ℝ 1 wLim (Set.univ ×ˢ Set.Icc 0 T))
    (hv_bound : ∀ j : ℕ, ∀ y : ℝ, ∀ s ∈ Set.Icc 0 T, |v j (y, s)| ≤ M)
    (hw_bound : ∀ j : ℕ, ∀ y : ℝ, ∀ s ∈ Set.Icc 0 T, |w j (y, s)| ≤ M)
    (hv_unif : TendstoUniformlyOn v vLim atTop (Set.univ ×ˢ Set.Icc 0 T))
    (hw_unif : TendstoUniformlyOn w wLim atTop (Set.univ ×ˢ Set.Icc 0 T))
    (x : ℝ) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    Tendsto (fun j ↦ duhamelDerivOp (fun z ↦ |v j z| ^ p * |w j z| ^ q) (x, t)) atTop
        (𝓝 (duhamelDerivOp (fun z ↦ |vLim z| ^ p * |wLim z| ^ q) (x, t))) ∧
      Tendsto (fun j ↦ duhamelConjDerivOp (fun z ↦ |v j z| ^ p * |w j z| ^ q) (x, t)) atTop
        (𝓝 (duhamelConjDerivOp (fun z ↦ |vLim z| ^ p * |wLim z| ^ q) (x, t))) := by
  let S : Set (ℝ × ℝ) := Set.univ ×ˢ Set.Icc 0 T
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hq_pos : 0 < q := zero_lt_one.trans hq
  let U : ℕ → ℝ × ℝ → ℝ := fun j z ↦ |v j z| ^ p * |w j z| ^ q
  let ULim : ℝ × ℝ → ℝ := fun z ↦ |vLim z| ^ p * |wLim z| ^ q
  have hU_cont : ∀ j : ℕ, Continuous (U j) := fun j ↦
    ((continuous_abs.comp (hv_cont j)).rpow_const fun _ ↦ Or.inr hp_pos.le).mul
      ((continuous_abs.comp (hw_cont j)).rpow_const fun _ ↦ Or.inr hq_pos.le)
  have hULim_contOn : ContinuousOn ULim S :=
    (hvLim_c1.continuousOn.abs.rpow_const fun _ _ ↦ Or.inr hp_pos.le).mul
      (hwLim_c1.continuousOn.abs.rpow_const fun _ _ ↦ Or.inr hq_pos.le)
  have hLim_bound : ∀ y : ℝ, ∀ s ∈ Set.Icc 0 T, |vLim (y, s)| ≤ M ∧ |wLim (y, s)| ≤ M :=
    fun y s hs ↦ ⟨le_of_tendsto (hv_unif.tendsto_at ⟨trivial, hs⟩).abs
        (Eventually.of_forall fun j ↦ hv_bound j y s hs),
      le_of_tendsto (hw_unif.tendsto_at ⟨trivial, hs⟩).abs
        (Eventually.of_forall fun j ↦ hw_bound j y s hs)⟩
  have hU_pt_diff : ∀ j : ℕ, ∀ y : ℝ, ∀ s ∈ Set.Icc 0 T,
      |U j (y, s) - ULim (y, s)| ≤
        (p + q) * M ^ (p + q - 1) * (|v j (y, s) - vLim (y, s)| + |w j (y, s) - wLim (y, s)|) := by
    intro j y s hs
    obtain ⟨hvl, hwl⟩ := hLim_bound y s hs
    have h1 := abs_rpow_sub_mul_rpow_le hp hq_pos hM (hv_bound j y s hs) hvl (hw_bound j y s hs)
    have h2 := abs_rpow_sub_mul_rpow_le hq hp_pos hM (hw_bound j y s hs) hwl hvl
    rw [show M ^ (q + p - 1) = M ^ (p + q - 1) by congr 1; ring] at h2
    have hsplit : U j (y, s) - ULim (y, s) =
        (|v j (y, s)| ^ p - |vLim (y, s)| ^ p) * |w j (y, s)| ^ q +
          (|w j (y, s)| ^ q - |wLim (y, s)| ^ q) * |vLim (y, s)| ^ p := by dsimp [U, ULim]; ring
    rw [hsplit]
    have htri := (abs_add_le _ _).trans (add_le_add h1 h2)
    have : 0 ≤ p * M ^ (p + q - 1) * |w j (y, s) - wLim (y, s)| := by positivity
    have : 0 ≤ q * M ^ (p + q - 1) * |v j (y, s) - vLim (y, s)| := by positivity
    linarith
  let L_lip : ℝ := (p + q) * M ^ (p + q - 1) + 1
  have hL_pos : 0 < L_lip := by positivity
  have hplus_mem : ∀ s ∈ Set.uIcc 0 t, (x + t - s, s) ∈ S := fun s hs ↦ by
    rw [Set.uIcc_of_le ht.1] at hs; exact ⟨trivial, hs.1, hs.2.trans ht.2⟩
  have hminus_mem : ∀ s ∈ Set.uIcc 0 t, (x - t + s, s) ∈ S := fun s hs ↦ by
    rw [Set.uIcc_of_le ht.1] at hs; exact ⟨trivial, hs.1, hs.2.trans ht.2⟩
  have hi_lim_p : IntervalIntegrable (fun s ↦ ULim (x + t - s, s)) volume 0 t :=
    (hULim_contOn.comp ((continuous_const.sub continuous_id).prodMk continuous_id).continuousOn
      hplus_mem).intervalIntegrable
  have hi_lim_m : IntervalIntegrable (fun s ↦ ULim (x - t + s, s)) volume 0 t :=
    (hULim_contOn.comp ((continuous_const.add continuous_id).prodMk continuous_id).continuousOn
      hminus_mem).intervalIntegrable
  have hbound_op : ∀ σ : ℝ, |σ| ≤ 1 →
      Tendsto (fun j ↦ (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..t,
          (U j (x + t - s, s) + σ * U j (x - t + s, s)))
        atTop (𝓝 ((1 / 2 : ℝ) * ∫ s in (0 : ℝ)..t,
          (ULim (x + t - s, s) + σ * ULim (x - t + s, s)))) := by
    intro σ hσ
    rw [Metric.tendsto_nhds]; intro ε' hε'
    have hη : 0 < (ε' / 2) / (2 * T * L_lip) := by positivity
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hv_unif _ hη,
      Metric.tendstoUniformlyOn_iff.mp hw_unif _ hη] with j hjv hjw
    have hi_j_p : IntervalIntegrable (fun s ↦ U j (x + t - s, s)) volume 0 t :=
      ((hU_cont j).comp ((continuous_const.sub continuous_id).prodMk
        continuous_id)).intervalIntegrable 0 t
    have hi_j_m : IntervalIntegrable (fun s ↦ U j (x - t + s, s)) volume 0 t :=
      ((hU_cont j).comp ((continuous_const.add continuous_id).prodMk
        continuous_id)).intervalIntegrable 0 t
    rw [Real.dist_eq, ← mul_sub,
      ← intervalIntegral.integral_sub (hi_j_p.add (hi_j_m.const_mul σ))
        (hi_lim_p.add (hi_lim_m.const_mul σ)),
      abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), ← Real.norm_eq_abs]
    have hpt_int : ∀ s ∈ Set.uIoc 0 t,
        ‖(U j (x + t - s, s) + σ * U j (x - t + s, s)) -
          (ULim (x + t - s, s) + σ * ULim (x - t + s, s))‖ ≤ 2 * ((ε' / 2) / T) := by
      intro s hs
      have hs_Icc : s ∈ Set.Icc 0 T := (hplus_mem s (Set.uIoc_subset_uIcc hs)).2
      have hdiff_pt : ∀ y : ℝ, |U j (y, s) - ULim (y, s)| ≤ (ε' / 2) / T := fun y ↦ by
        have hv_d := (hjv (y, s) ⟨trivial, hs_Icc⟩).le
        have hw_d := (hjw (y, s) ⟨trivial, hs_Icc⟩).le
        rw [Real.dist_eq, abs_sub_comm] at hv_d hw_d
        calc |U j (y, s) - ULim (y, s)|
            ≤ (p + q) * M ^ (p + q - 1) *
                (|v j (y, s) - vLim (y, s)| + |w j (y, s) - wLim (y, s)|) :=
              hU_pt_diff j y s hs_Icc
          _ ≤ L_lip * ((ε' / 2) / (2 * T * L_lip) + (ε' / 2) / (2 * T * L_lip)) := by
              have : (p + q) * M ^ (p + q - 1) ≤ L_lip := by dsimp [L_lip]; linarith
              gcongr
          _ = (ε' / 2) / T := by field_simp; ring
      rw [Real.norm_eq_abs, show (U j (x + t - s, s) + σ * U j (x - t + s, s)) -
          (ULim (x + t - s, s) + σ * ULim (x - t + s, s)) =
          (U j (x + t - s, s) - ULim (x + t - s, s)) +
            σ * (U j (x - t + s, s) - ULim (x - t + s, s)) by ring]
      calc abs ((U j (x + t - s, s) - ULim (x + t - s, s)) +
              σ * (U j (x - t + s, s) - ULim (x - t + s, s)))
          ≤ |U j (x + t - s, s) - ULim (x + t - s, s)| +
              |σ| * |U j (x - t + s, s) - ULim (x - t + s, s)| := by
            rw [← abs_mul]; exact abs_add_le _ _
        _ ≤ (ε' / 2) / T + 1 * ((ε' / 2) / T) := by gcongr; exacts [hdiff_pt _, hdiff_pt _]
        _ = 2 * ((ε' / 2) / T) := by ring
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hpt_int
    rw [sub_zero, abs_of_nonneg ht.1] at hnorm
    calc (1 / 2 : ℝ) * ‖∫ s in (0 : ℝ)..t, _‖
        ≤ (1 / 2 : ℝ) * (2 * ((ε' / 2) / T) * t) := mul_le_mul_of_nonneg_left hnorm (by norm_num)
      _ = ((ε' / 2) / T) * t := by ring
      _ ≤ ((ε' / 2) / T) * T := by gcongr; exact ht.2
      _ = ε' / 2 := div_mul_cancel₀ (ε' / 2) hT.ne'
      _ < ε' := half_lt_self hε'
  refine ⟨?_, ?_⟩
  · simpa only [duhamelDerivOp_def, one_mul] using hbound_op 1 (by norm_num)
  · simpa only [duhamelConjDerivOp_def, neg_one_mul, sub_eq_add_neg] using
      hbound_op (-1) (by norm_num)

/-! ### 5. Lifespan Lower Bound Theorem and Remark -/

/-- **Lifespan lower bound (`\label{thm:lower-bound}`, Theorem 2.1)**:
for `p > 1`, `q > 1`, and compactly supported initial data `(f, g) ∈ C_0^2(ℝ) × C_0^1(ℝ)` with
`supp f, supp g ⊂ {x ∈ ℝ : |x| ≤ R}` (`R ≥ 1`), there exist `ε₀ > 0` and `c > 0` (depending only on
`f, g, p, q, R`) such that a classical `C^2` solution of `u_{tt} - u_{xx} = |u_t|^p |u_x|^q` with
initial data `(ε f, ε g)` exists on `ℝ × [0, T]` whenever `0 < ε ≤ ε₀` and
`0 < T ≤ c * ε ^ (-(p + q - 1))`. -/
theorem exists_isClassicalWaveSol_of_le {p q R : ℝ} (hp : 1 < p) (hq : 1 < q) (hR : 1 ≤ R)
    {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g)
    (hf_supp : ∀ x : ℝ, R < |x| → f x = 0) (hg_supp : ∀ x : ℝ, R < |x| → g x = 0) :
    ∃ ε₀ > 0, ∃ c > 0, ∀ {ε T : ℝ}, 0 < ε → ε ≤ ε₀ → 0 < T →
      T ≤ c * ε ^ (-(p + q - 1)) →
      ∃ u : ℝ × ℝ → ℝ, IsClassicalWaveSol p q ε T f g u := by
  have _ := hR
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hq_pos : 0 < q := zero_lt_one.trans hq
  have hf1 : ContDiff ℝ ((0 : ℕ∞) + 1) (deriv f) := by
    simpa using (hf : ContDiff ℝ ((1 : ℕ∞) + 1) f).deriv'
  have hg1 : ContDiff ℝ ((0 : ℕ∞) + 1) g := by simpa using hg
  obtain ⟨M₁, hM₁_nn, hM₁⟩ := exists_global_bound_of_compact_supp hf1.continuous
    (fun _ ↦ deriv_eq_zero_of_outside_ball hf_supp)
  obtain ⟨M₂, hM₂_nn, hM₂⟩ := exists_global_bound_of_compact_supp hf1.deriv'.continuous
    (fun _ ↦ deriv_eq_zero_of_outside_ball fun _ ↦ deriv_eq_zero_of_outside_ball hf_supp)
  obtain ⟨M₃, hM₃_nn, hM₃⟩ := exists_global_bound_of_compact_supp hg.continuous hg_supp
  obtain ⟨M₄, hM₄_nn, hM₄⟩ := exists_global_bound_of_compact_supp hg1.deriv'.continuous
    (fun _ ↦ deriv_eq_zero_of_outside_ball hg_supp)
  let B : ℝ := max (max M₁ M₂) (max M₃ M₄) + 1
  have hB_pos : 0 < B := by positivity
  have hB_df : ∀ x : ℝ, |deriv f x| ≤ B := fun x ↦
    (hM₁ x).trans (((le_max_left M₁ M₂).trans (le_max_left _ _)).trans (by linarith))
  have hB_ddf : ∀ x : ℝ, |deriv (deriv f) x| ≤ B := fun x ↦
    (hM₂ x).trans (((le_max_right M₁ M₂).trans (le_max_left _ _)).trans (by linarith))
  have hB_g : ∀ x : ℝ, |g x| ≤ B := fun x ↦
    (hM₃ x).trans (((le_max_left M₃ M₄).trans (le_max_right _ _)).trans (by linarith))
  have hB_dg : ∀ x : ℝ, |deriv g x| ≤ B := fun x ↦
    (hM₄ x).trans (((le_max_right M₃ M₄).trans (le_max_right _ _)).trans (by linarith))
  have htri4 : ∀ a b c d : ℝ, |a| ≤ B → |b| ≤ B → |c| ≤ B → |d| ≤ B →
      |(1 / 2 : ℝ) * (a + b + c + d)| ≤ 2 * B := by
    intro a b c d ha hb hc hd
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    linarith [abs_add_le (a + b + c) d, abs_add_le (a + b) c, abs_add_le a b]
  have hu0_bound : ∀ z : ℝ × ℝ,
      |uZeroT f g z| ≤ 2 * B ∧ |uZeroX f g z| ≤ 2 * B ∧
        |uZeroTX f g z| ≤ 2 * B ∧ |uZeroXX f g z| ≤ 2 * B := by
    intro z
    have h1 : |uZeroT f g z| ≤ 2 * B := by
      rw [uZeroT_def, sub_eq_add_neg]
      exact htri4 _ _ _ _ (hB_df _) (by rw [abs_neg]; exact hB_df _) (hB_g _) (hB_g _)
    have h2 : |uZeroX f g z| ≤ 2 * B := by
      rw [uZeroX_def, sub_eq_add_neg]
      exact htri4 _ _ _ _ (hB_df _) (hB_df _) (hB_g _) (by rw [abs_neg]; exact hB_g _)
    have h3 : |uZeroTX f g z| ≤ 2 * B := by
      rw [uZeroTX_def, sub_eq_add_neg]
      exact htri4 _ _ _ _ (hB_ddf _) (by rw [abs_neg]; exact hB_ddf _) (hB_dg _) (hB_dg _)
    have h4 : |uZeroXX f g z| ≤ 2 * B := by
      rw [uZeroXX_eq_uZeroTT, uZeroTT_def, sub_eq_add_neg]
      exact htri4 _ _ _ _ (hB_ddf _) (hB_ddf _) (hB_dg _) (by rw [abs_neg]; exact hB_dg _)
    exact ⟨h1, h2, h3, h4⟩
  let A₀ : ℝ := 8 * B
  have hA₀_pos : 0 < A₀ := by positivity
  let D₀ : ℝ := 2 * (1 + p + q) * (2 * A₀) ^ (p + q)
  have hD₀_pos : 0 < D₀ := by positivity
  let c : ℝ := min (A₀ / D₀) (1 / (4 * (p + q) * (2 * A₀) ^ (p + q - 1)))
  have hc_pos : 0 < c := lt_min (div_pos hA₀_pos hD₀_pos) (by positivity)
  refine ⟨1, zero_lt_one, c, hc_pos, ?_⟩
  intro ε T hε _ hT hT_le
  let S : Set (ℝ × ℝ) := Set.univ ×ˢ Set.Icc 0 T
  let v : ℕ → ℝ × ℝ → ℝ := picardV p q ε f g
  let w : ℕ → ℝ × ℝ → ℝ := picardW p q ε f g
  let M : ℝ := 2 * A₀ * ε
  have hM_pos : 0 < M := by positivity
  have hTε : T * ε ^ (p + q - 1) ≤ c := by
    calc T * ε ^ (p + q - 1) ≤ (c * ε ^ (-(p + q - 1))) * ε ^ (p + q - 1) := by gcongr
      _ = c * (ε ^ (-(p + q - 1)) * ε ^ (p + q - 1)) := by ring
      _ = c := by rw [← Real.rpow_add hε]; simp
  have hsmall : 2 * (1 + p + q) * T * M ^ (p + q) ≤ A₀ * ε := by
    have hM_pq : M ^ (p + q) = (2 * A₀) ^ (p + q) * (ε ^ (p + q - 1) * ε) := by
      rw [Real.mul_rpow (by positivity) hε.le,
        show ε ^ (p + q) = ε ^ (p + q - 1) * ε by
          conv_lhs => rw [show p + q = (p + q - 1) + 1 by ring]
          rw [Real.rpow_add hε, Real.rpow_one] ]
    have hc1 : D₀ * c ≤ A₀ :=
      (mul_le_mul_of_nonneg_left (min_le_left _ _) hD₀_pos.le).trans_eq
        (mul_div_cancel₀ A₀ hD₀_pos.ne')
    rw [hM_pq]
    calc 2 * (1 + p + q) * T * ((2 * A₀) ^ (p + q) * (ε ^ (p + q - 1) * ε))
        = (D₀ * (T * ε ^ (p + q - 1))) * ε := by dsimp [D₀]; ring
      _ ≤ (D₀ * c) * ε := by gcongr
      _ ≤ A₀ * ε := by gcongr
  have hcontr : 2 * T * (p + q) * M ^ (p + q - 1) ≤ 1 / 2 := by
    have h4 : c ≤ 1 / (4 * (p + q) * (2 * A₀) ^ (p + q - 1)) := min_le_right _ _
    have hden : 0 < 4 * (p + q) * (2 * A₀) ^ (p + q - 1) := by positivity
    have hmul := mul_le_mul_of_nonneg_left h4 hden.le
    rw [mul_div_cancel₀ 1 hden.ne'] at hmul
    rw [show M ^ (p + q - 1) = (2 * A₀) ^ (p + q - 1) * ε ^ (p + q - 1) from
      Real.mul_rpow (by positivity) hε.le]
    calc 2 * T * (p + q) * ((2 * A₀) ^ (p + q - 1) * ε ^ (p + q - 1))
        = 2 * (p + q) * (2 * A₀) ^ (p + q - 1) * (T * ε ^ (p + q - 1)) := by ring
      _ ≤ 2 * (p + q) * (2 * A₀) ^ (p + q - 1) * c := by gcongr
      _ ≤ 1 / 2 := by linarith
  have hnorm0 : normX T (v 0) (w 0) ≤ A₀ * ε := by
    have hv0_le : stripSupNorm T (v 0) ≤ 2 * B * ε := stripSupNorm_le hT.le fun x t _ ↦ by
      dsimp [v]; rw [abs_mul, abs_of_pos hε]
      calc ε * |uZeroT f g (x, t)| ≤ ε * (2 * B) :=
            mul_le_mul_of_nonneg_left (hu0_bound (x, t)).1 hε.le
        _ = 2 * B * ε := by ring
    have hw0_le : stripSupNorm T (w 0) ≤ 2 * B * ε := stripSupNorm_le hT.le fun x t _ ↦ by
      dsimp [w]; rw [abs_mul, abs_of_pos hε]
      calc ε * |uZeroX f g (x, t)| ≤ ε * (2 * B) :=
            mul_le_mul_of_nonneg_left (hu0_bound (x, t)).2.1 hε.le
        _ = 2 * B * ε := by ring
    have hvx0_le : stripSupNorm T (partialFst (v 0)) ≤ 2 * B * ε :=
      stripSupNorm_le hT.le fun x t _ ↦ by
        have hfun : v 0 = fun q ↦ ε • uZeroT f g q := rfl
        rw [hfun, partialFst_const_smul, smul_eq_mul, partialFst_uZeroT hf hg, abs_mul,
          abs_of_pos hε]
        calc ε * |uZeroTX f g (x, t)| ≤ ε * (2 * B) :=
              mul_le_mul_of_nonneg_left (hu0_bound (x, t)).2.2.1 hε.le
          _ = 2 * B * ε := by ring
    have hwx0_le : stripSupNorm T (partialFst (w 0)) ≤ 2 * B * ε :=
      stripSupNorm_le hT.le fun x t _ ↦ by
        have hfun : w 0 = fun q ↦ ε • uZeroX f g q := rfl
        rw [hfun, partialFst_const_smul, smul_eq_mul, partialFst_uZeroX hf hg, abs_mul,
          abs_of_pos hε]
        calc ε * |uZeroXX f g (x, t)| ≤ ε * (2 * B) :=
              mul_le_mul_of_nonneg_left (hu0_bound (x, t)).2.2.2 hε.le
          _ = 2 * B * ε := by ring
    rw [normX_def]; dsimp [A₀]; linarith
  have hvw_c1 : ∀ j : ℕ, ContDiff ℝ 1 (v j) ∧ ContDiff ℝ 1 (w j) :=
    fun j ↦ contDiff_picardVW (ε := ε) hp hq hf hg j
  have hpt_bound : ∀ j : ℕ, ∀ y : ℝ, ∀ s ∈ Set.Icc 0 T,
      |v j (y, s)| ≤ M ∧ |w j (y, s)| ≤ M ∧
        |partialFst (v j) (y, s)| ≤ M ∧ |partialFst (w j) (y, s)| ≤ M :=
    fun j y s hs ↦ picard_pt_bound_of_normX hT
      (picard_bddAbove (ε := ε) (T := T) hp hq hf hg hf_supp hg_supp j)
      (picard_uniform_normX_bound hp hq hA₀_pos hε hT hf hg hf_supp hg_supp hnorm0 hsmall j) y hs
  let U : ℕ → ℝ × ℝ → ℝ := fun j z ↦ |v j z| ^ p * |w j z| ^ q
  let W : ℕ → ℝ × ℝ → ℝ := fun j z ↦
    p * |v j z| ^ (p - 2) * v j z * partialFst (v j) z * |w j z| ^ q +
      q * |w j z| ^ (q - 2) * w j z * partialFst (w j) z * |v j z| ^ p
  have hU_cont : ∀ j : ℕ, Continuous (U j) := fun j ↦
    ((continuous_abs.comp (hvw_c1 j).1.continuous).rpow_const fun _ ↦ Or.inr hp_pos.le).mul
      ((continuous_abs.comp (hvw_c1 j).2.continuous).rpow_const fun _ ↦ Or.inr hq_pos.le)
  have hW_cont : ∀ j : ℕ, Continuous (W j) := fun j ↦ by
    have h1 : ContDiffOn ℝ ((0 : ℕ∞) + 1) (U j) Set.univ := by
      simpa using contDiffOn_univ.mpr (contDiff_nonlinTerm hp hq (hvw_c1 j).1 (hvw_c1 j).2)
    have heq : W j = partialFst (U j) :=
      funext fun z ↦ (partialFst_nonlinTerm hp hq (hvw_c1 j).1 (hvw_c1 j).2 z).symm
    rw [heq]; exact (contDiffOn_univ.mp (h1.partialFst isOpen_univ)).continuous
  let d : ℕ → ℝ := fun j ↦
    stripSupNorm T (fun z ↦ v (j + 1) z - v j z) + stripSupNorm T fun z ↦ w (j + 1) z - w j z
  have hd_nn : ∀ j : ℕ, 0 ≤ d j := fun j ↦
    add_nonneg (stripSupNorm_nonneg hT.le _) (stripSupNorm_nonneg hT.le _)
  have hd_bdd : ∀ j : ℕ,
      BddAbove ((fun z ↦ |v (j + 1) z - v j z|) '' S) ∧
        BddAbove ((fun z ↦ |w (j + 1) z - w j z|) '' S) := by
    intro j
    have hv : BddAbove ((fun z ↦ |v (j + 1) z - v j z|) '' S) := by
      refine ⟨2 * M, ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      linarith [(hpt_bound (j + 1) z.1 z.2 hz.2).1, (hpt_bound j z.1 z.2 hz.2).1,
        abs_sub (v (j + 1) z) (v j z)]
    have hw : BddAbove ((fun z ↦ |w (j + 1) z - w j z|) '' S) := by
      refine ⟨2 * M, ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      linarith [(hpt_bound (j + 1) z.1 z.2 hz.2).2.1, (hpt_bound j z.1 z.2 hz.2).2.1,
        abs_sub (w (j + 1) z) (w j z)]
    exact ⟨hv, hw⟩
  have hU_diff : ∀ j : ℕ, ∀ y : ℝ, ∀ s ∈ Set.Icc 0 T,
      |U (j + 1) (y, s) - U j (y, s)| ≤ (p + q) * M ^ (p + q - 1) * d j := by
    intro j y s hs
    obtain ⟨hv1, hw1, _, _⟩ := hpt_bound (j + 1) y s hs
    obtain ⟨hv0, hw0, _, _⟩ := hpt_bound j y s hs
    have hdv_le : |v (j + 1) (y, s) - v j (y, s)| ≤ d j :=
      (abs_le_stripSupNorm (hd_bdd j).1 y hs).trans
        (le_add_of_nonneg_right (stripSupNorm_nonneg hT.le _))
    have hdw_le : |w (j + 1) (y, s) - w j (y, s)| ≤ d j :=
      (abs_le_stripSupNorm (hd_bdd j).2 y hs).trans
        (le_add_of_nonneg_left (stripSupNorm_nonneg hT.le _))
    have h1 : |(|v (j + 1) (y, s)| ^ p - |v j (y, s)| ^ p) * |w (j + 1) (y, s)| ^ q| ≤
        p * M ^ (p + q - 1) * d j :=
      (abs_rpow_sub_mul_rpow_le hp hq_pos hM_pos hv1 hv0 hw1).trans
        (mul_le_mul_of_nonneg_left hdv_le (by positivity))
    have h2 : |(|v j (y, s)| ^ p * (|w (j + 1) (y, s)| ^ q - |w j (y, s)| ^ q))| ≤
        q * M ^ (p + q - 1) * d j := by
      have h := (abs_rpow_sub_mul_rpow_le hq hp_pos hM_pos hw1 hw0 hv0).trans
        (mul_le_mul_of_nonneg_left hdw_le (by positivity))
      rw [show (|w (j + 1) (y, s)| ^ q - |w j (y, s)| ^ q) * |v j (y, s)| ^ p =
          |v j (y, s)| ^ p * (|w (j + 1) (y, s)| ^ q - |w j (y, s)| ^ q) by ring,
        show M ^ (q + p - 1) = M ^ (p + q - 1) by congr 1; ring] at h
      exact h
    rw [show U (j + 1) (y, s) - U j (y, s) =
        (|v (j + 1) (y, s)| ^ p - |v j (y, s)| ^ p) * |w (j + 1) (y, s)| ^ q +
          |v j (y, s)| ^ p * (|w (j + 1) (y, s)| ^ q - |w j (y, s)| ^ q) by dsimp [U]; ring]
    exact (abs_add_le _ _).trans (by linarith)
  have hd_geom : ∀ j : ℕ, d j ≤ d 0 * (1 / 2 : ℝ) ^ j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have hv_step : stripSupNorm T (fun z ↦ v (j + 2) z - v (j + 1) z) ≤
          T * ((p + q) * M ^ (p + q - 1) * d j) :=
        stripSupNorm_le hT.le fun x t ht ↦ by
          have hv2 := picardV_succ p q ε f g (j + 1) (x, t)
          have hv1 := picardV_succ p q ε f g j (x, t)
          rw [show v (j + 2) (x, t) - v (j + 1) (x, t) =
            duhamelDerivOp (fun y ↦ U (j + 1) y - U j y) (x, t) by
              rw [show v (j + 2) (x, t) = _ from hv2, show v (j + 1) (x, t) = _ from hv1,
                add_sub_add_left_eq_sub, duhamelDerivOp_sub (hU_cont (j + 1)) (hU_cont j)]]
          exact abs_duhamelDerivOp_le_mul ht.1 ht.2 (hU_diff j)
      have hw_step : stripSupNorm T (fun z ↦ w (j + 2) z - w (j + 1) z) ≤
          T * ((p + q) * M ^ (p + q - 1) * d j) :=
        stripSupNorm_le hT.le fun x t ht ↦ by
          have hw2 := picardW_succ p q ε f g (j + 1) (x, t)
          have hw1 := picardW_succ p q ε f g j (x, t)
          rw [show w (j + 2) (x, t) - w (j + 1) (x, t) =
            duhamelConjDerivOp (fun y ↦ U (j + 1) y - U j y) (x, t) by
              rw [show w (j + 2) (x, t) = _ from hw2, show w (j + 1) (x, t) = _ from hw1,
                add_sub_add_left_eq_sub, duhamelConjDerivOp_sub (hU_cont (j + 1)) (hU_cont j)]]
          exact abs_duhamelConjDerivOp_le_mul ht.1 ht.2 (hU_diff j)
      have hd_rec : d (j + 1) ≤ (1 / 2 : ℝ) * d j := by
        have hsum : d (j + 1) ≤ (2 * T * (p + q) * M ^ (p + q - 1)) * d j := by
          have : d (j + 1) ≤ T * ((p + q) * M ^ (p + q - 1) * d j) +
              T * ((p + q) * M ^ (p + q - 1) * d j) := add_le_add hv_step hw_step
          linarith
        exact hsum.trans (mul_le_mul_of_nonneg_right hcontr (hd_nn j))
      calc d (j + 1) ≤ (1 / 2 : ℝ) * (d 0 * (1 / 2 : ℝ) ^ j) :=
            hd_rec.trans (mul_le_mul_of_nonneg_left ih (by norm_num))
        _ = d 0 * (1 / 2 : ℝ) ^ (j + 1) := by rw [pow_succ']; ring
  let δ : ℕ → ℝ := fun j ↦
    stripSupNorm T (fun z ↦ partialFst (v (j + 1)) z - partialFst (v j) z) +
      stripSupNorm T (fun z ↦ partialFst (w (j + 1)) z - partialFst (w j) z)
  have hδ_nn : ∀ j : ℕ, 0 ≤ δ j := fun j ↦
    add_nonneg (stripSupNorm_nonneg hT.le _) (stripSupNorm_nonneg hT.le _)
  have hδ_bdd : ∀ j : ℕ,
      BddAbove ((fun z ↦ |partialFst (v (j + 1)) z - partialFst (v j) z|) '' S) ∧
        BddAbove ((fun z ↦ |partialFst (w (j + 1)) z - partialFst (w j) z|) '' S) := by
    intro j
    have hvx : BddAbove ((fun z ↦ |partialFst (v (j + 1)) z - partialFst (v j) z|) '' S) := by
      refine ⟨2 * M, ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      linarith [(hpt_bound (j + 1) z.1 z.2 hz.2).2.2.1, (hpt_bound j z.1 z.2 hz.2).2.2.1,
        abs_sub (partialFst (v (j + 1)) z) (partialFst (v j) z)]
    have hwx : BddAbove ((fun z ↦ |partialFst (w (j + 1)) z - partialFst (w j) z|) '' S) := by
      refine ⟨2 * M, ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      linarith [(hpt_bound (j + 1) z.1 z.2 hz.2).2.2.2, (hpt_bound j z.1 z.2 hz.2).2.2.2,
        abs_sub (partialFst (w (j + 1)) z) (partialFst (w j) z)]
    exact ⟨hvx, hwx⟩
  let α₁ : ℝ := min 1 (p - 1)
  let α₂ : ℝ := min 1 (q - 1)
  let α : ℝ := min α₁ α₂
  have hα₁_pos : 0 < α₁ := lt_min zero_lt_one (sub_pos.mpr hp)
  have hα₂_pos : 0 < α₂ := lt_min zero_lt_one (sub_pos.mpr hq)
  have hα_pos : 0 < α := lt_min hα₁_pos hα₂_pos
  let r₀ : ℝ := (1 / 2 : ℝ) ^ α
  have hr₀_pos : 0 < r₀ := by positivity
  have hr₀_lt_one : r₀ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hα_pos
  let Cp : ℝ := max 2 ((p - 1) * M ^ (p - 2))
  let Cq : ℝ := max 2 ((q - 1) * M ^ (q - 2))
  let K₁ : ℝ :=
    p * Cp * M ^ (q + 1) * (d 0) ^ α₁ + q * Cq * M ^ (p + 1) * (d 0) ^ α₂ +
      2 * p * q * M ^ (p + q - 1) * d 0
  have hK₁_nn : 0 ≤ K₁ := by have := hd_nn 0; positivity
  have hW_diff : ∀ j : ℕ, ∀ y : ℝ, ∀ s ∈ Set.Icc 0 T,
      |W (j + 1) (y, s) - W j (y, s)| ≤ (p + q) * M ^ (p + q - 1) * δ j + K₁ * r₀ ^ j := by
    intro j y s hs
    obtain ⟨hv1, hw1, _, _⟩ := hpt_bound (j + 1) y s hs
    obtain ⟨hv0, hw0, hvx0, hwx0⟩ := hpt_bound j y s hs
    have hdv_le : |v (j + 1) (y, s) - v j (y, s)| ≤ d j :=
      (abs_le_stripSupNorm (hd_bdd j).1 y hs).trans
        (le_add_of_nonneg_right (stripSupNorm_nonneg hT.le _))
    have hdw_le : |w (j + 1) (y, s) - w j (y, s)| ≤ d j :=
      (abs_le_stripSupNorm (hd_bdd j).2 y hs).trans
        (le_add_of_nonneg_left (stripSupNorm_nonneg hT.le _))
    have hdvx_le : |partialFst (v (j + 1)) (y, s) - partialFst (v j) (y, s)| ≤ δ j :=
      (abs_le_stripSupNorm (hδ_bdd j).1 y hs).trans
        (le_add_of_nonneg_right (stripSupNorm_nonneg hT.le _))
    have hdwx_le : |partialFst (w (j + 1)) (y, s) - partialFst (w j) (y, s)| ≤ δ j :=
      (abs_le_stripSupNorm (hδ_bdd j).2 y hs).trans
        (le_add_of_nonneg_left (stripSupNorm_nonneg hT.le _))
    have hdj_pow : ∀ β : ℝ, 0 < β → α ≤ β → (d j) ^ β ≤ (d 0) ^ β * r₀ ^ j := by
      intro β hβ0 hαβ
      calc (d j) ^ β ≤ (d 0 * (1 / 2 : ℝ) ^ j) ^ β :=
            Real.rpow_le_rpow (hd_nn j) (hd_geom j) hβ0.le
        _ = (d 0) ^ β * ((1 / 2 : ℝ) ^ β) ^ j := by
            rw [Real.mul_rpow (hd_nn 0) (pow_nonneg (by norm_num) j), ← Real.rpow_natCast,
              ← Real.rpow_mul (by norm_num), mul_comm (j : ℝ) β, Real.rpow_mul (by norm_num),
              Real.rpow_natCast]
        _ ≤ (d 0) ^ β * r₀ ^ j :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (Real.rpow_nonneg (by norm_num) _)
                (Real.rpow_le_rpow_of_exponent_ge
                  (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) hαβ) j)
              (Real.rpow_nonneg (hd_nn 0) _)
    have hterm1 : ∀ {p' q' a b dx : ℝ}, 1 < p' → 1 < q' → |a| ≤ M → |b| ≤ M → |dx| ≤ δ j →
        |p' * (|a| ^ (p' - 2) * a) * dx * |b| ^ q'| ≤ p' * M ^ (p' + q' - 1) * δ j := by
      intro p' q' a b dx hp' hq' ha hb hdx
      have hp'_pos : 0 < p' := zero_lt_one.trans hp'
      have hq'_pos : 0 < q' := zero_lt_one.trans hq'
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos hp'_pos, abs_rpow_sub_two_mul_self hp',
        abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      calc p' * |a| ^ (p' - 1) * |dx| * |b| ^ q'
          ≤ p' * M ^ (p' - 1) * δ j * M ^ q' := by
            have := hδ_nn j; gcongr
        _ = p' * (M ^ (p' - 1) * M ^ q') * δ j := by ring
        _ = p' * M ^ (p' + q' - 1) * δ j := by
            rw [← Real.rpow_add hM_pos, show (p' - 1) + q' = p' + q' - 1 by ring]
    have hterm2 : ∀ {p' q' a₁ a₀ ax b : ℝ}, 1 < p' → 1 < q' →
        |a₁| ≤ M → |a₀| ≤ M → |ax| ≤ M → |b| ≤ M → |a₁ - a₀| ≤ d j →
        |p' * (|a₁| ^ (p' - 2) * a₁ - |a₀| ^ (p' - 2) * a₀) * ax * |b| ^ q'| ≤
          p' * max 2 ((p' - 1) * M ^ (p' - 2)) * M ^ (q' + 1) * (d j) ^ min 1 (p' - 1) := by
      intro p' q' a₁ a₀ ax b hp' hq' ha₁ ha₀ hax hb hd_pt
      have hp'_pos : 0 < p' := zero_lt_one.trans hp'
      have hq'_pos : 0 < q' := zero_lt_one.trans hq'
      have hα'_pos : 0 < min 1 (p' - 1) := lt_min zero_lt_one (sub_pos.mpr hp')
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos hp'_pos,
        abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      have hsgn := (abs_signed_rpow_sub_le hp' ha₁ ha₀).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hd_pt hα'_pos.le)
          (le_trans zero_le_two (le_max_left _ _)))
      calc p' * abs (|a₁| ^ (p' - 2) * a₁ - |a₀| ^ (p' - 2) * a₀) * |ax| * |b| ^ q'
          ≤ p' * (max 2 ((p' - 1) * M ^ (p' - 2)) * (d j) ^ min 1 (p' - 1)) * M * M ^ q' := by
            have := hd_nn j; gcongr
        _ = p' * max 2 ((p' - 1) * M ^ (p' - 2)) * (M ^ (1 : ℝ) * M ^ q') *
              (d j) ^ min 1 (p' - 1) := by rw [Real.rpow_one]; ring
        _ = p' * max 2 ((p' - 1) * M ^ (p' - 2)) * M ^ (q' + 1) * (d j) ^ min 1 (p' - 1) := by
            rw [← Real.rpow_add hM_pos, show (1 : ℝ) + q' = q' + 1 by ring]
    have hterm3 : ∀ {p' q' a ax b₁ b₀ : ℝ}, 1 < p' → 1 < q' →
        |a| ≤ M → |ax| ≤ M → |b₁| ≤ M → |b₀| ≤ M → |b₁ - b₀| ≤ d j →
        |p' * (|a| ^ (p' - 2) * a) * ax * (|b₁| ^ q' - |b₀| ^ q')| ≤
          p' * q' * M ^ (p' + q' - 1) * d j := by
      intro p' q' a ax b₁ b₀ hp' hq' ha hax hb₁ hb₀ hd_pt
      have hp'_pos : 0 < p' := zero_lt_one.trans hp'
      have hq'_pos : 0 < q' := zero_lt_one.trans hq'
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos hp'_pos, abs_rpow_sub_two_mul_self hp']
      have hdiff := (abs_rpow_sub_abs_rpow_le hq' hb₁ hb₀).trans
        (mul_le_mul_of_nonneg_left hd_pt
          (mul_nonneg hq'_pos.le (Real.rpow_nonneg hM_pos.le _)))
      calc p' * |a| ^ (p' - 1) * |ax| * abs (|b₁| ^ q' - |b₀| ^ q')
          ≤ p' * M ^ (p' - 1) * M * (q' * M ^ (q' - 1) * d j) := by
            have := hd_nn j; gcongr
        _ = p' * q' * (M ^ (p' - 1) * M ^ (1 : ℝ) * M ^ (q' - 1)) * d j := by
            rw [Real.rpow_one]; ring
        _ = p' * q' * M ^ (p' + q' - 1) * d j := by
            rw [← Real.rpow_add hM_pos, ← Real.rpow_add hM_pos,
              show (p' - 1) + 1 + (q' - 1) = p' + q' - 1 by ring]
    let P1 := p * (|v (j + 1) (y, s)| ^ (p - 2) * v (j + 1) (y, s)) *
      (partialFst (v (j + 1)) (y, s) - partialFst (v j) (y, s)) * |w (j + 1) (y, s)| ^ q
    let P2 := p * (|v (j + 1) (y, s)| ^ (p - 2) * v (j + 1) (y, s) -
      |v j (y, s)| ^ (p - 2) * v j (y, s)) * partialFst (v j) (y, s) * |w (j + 1) (y, s)| ^ q
    let P3 := p * (|v j (y, s)| ^ (p - 2) * v j (y, s)) *
      partialFst (v j) (y, s) * (|w (j + 1) (y, s)| ^ q - |w j (y, s)| ^ q)
    let Q1 := q * (|w (j + 1) (y, s)| ^ (q - 2) * w (j + 1) (y, s)) *
      (partialFst (w (j + 1)) (y, s) - partialFst (w j) (y, s)) * |v (j + 1) (y, s)| ^ p
    let Q2 := q * (|w (j + 1) (y, s)| ^ (q - 2) * w (j + 1) (y, s) -
      |w j (y, s)| ^ (q - 2) * w j (y, s)) * partialFst (w j) (y, s) * |v (j + 1) (y, s)| ^ p
    let Q3 := q * (|w j (y, s)| ^ (q - 2) * w j (y, s)) *
      partialFst (w j) (y, s) * (|v (j + 1) (y, s)| ^ p - |v j (y, s)| ^ p)
    have hP1 := hterm1 hp hq hv1 hw1 hdvx_le
    have hQ1 : |Q1| ≤ q * M ^ (p + q - 1) * δ j := by
      have h := hterm1 hq hp hw1 hv1 hdwx_le
      rwa [show q + p - 1 = p + q - 1 by ring] at h
    have hP2 : |P2| ≤ p * Cp * M ^ (q + 1) * (d 0) ^ α₁ * r₀ ^ j :=
      (hterm2 hp hq hv1 hv0 hvx0 hw1 hdv_le).trans (by
        have := hdj_pow α₁ hα₁_pos (min_le_left _ _); have := hd_nn 0
        calc p * Cp * M ^ (q + 1) * (d j) ^ α₁
            ≤ p * Cp * M ^ (q + 1) * ((d 0) ^ α₁ * r₀ ^ j) := by gcongr
          _ = p * Cp * M ^ (q + 1) * (d 0) ^ α₁ * r₀ ^ j := by ring)
    have hQ2 : |Q2| ≤ q * Cq * M ^ (p + 1) * (d 0) ^ α₂ * r₀ ^ j :=
      (hterm2 hq hp hw1 hw0 hwx0 hv1 hdw_le).trans (by
        have := hdj_pow α₂ hα₂_pos (min_le_right _ _); have := hd_nn 0
        calc q * Cq * M ^ (p + 1) * (d j) ^ α₂
            ≤ q * Cq * M ^ (p + 1) * ((d 0) ^ α₂ * r₀ ^ j) := by gcongr
          _ = q * Cq * M ^ (p + 1) * (d 0) ^ α₂ * r₀ ^ j := by ring)
    have hP3 : |P3| ≤ p * q * M ^ (p + q - 1) * d 0 * r₀ ^ j :=
      (hterm3 hp hq hv0 hvx0 hw1 hw0 hdw_le).trans (by
        have := hdj_pow 1 zero_lt_one ((min_le_left _ _).trans (min_le_left _ _))
        rw [Real.rpow_one, Real.rpow_one] at this
        calc p * q * M ^ (p + q - 1) * d j ≤ p * q * M ^ (p + q - 1) * (d 0 * r₀ ^ j) := by gcongr
          _ = p * q * M ^ (p + q - 1) * d 0 * r₀ ^ j := by ring)
    have hQ3 : |Q3| ≤ p * q * M ^ (p + q - 1) * d 0 * r₀ ^ j :=
      (hterm3 hq hp hw0 hwx0 hv1 hv0 hdv_le).trans (by
        have := hdj_pow 1 zero_lt_one ((min_le_left _ _).trans (min_le_left _ _))
        rw [Real.rpow_one, Real.rpow_one] at this
        calc q * p * M ^ (q + p - 1) * d j ≤ q * p * M ^ (q + p - 1) * (d 0 * r₀ ^ j) := by gcongr
          _ = p * q * M ^ (p + q - 1) * d 0 * r₀ ^ j := by
              rw [show q + p - 1 = p + q - 1 by ring]; ring)
    rw [show W (j + 1) (y, s) - W j (y, s) = (P1 + P2 + P3) + (Q1 + Q2 + Q3) by
      dsimp [W, P1, P2, P3, Q1, Q2, Q3]; ring]
    have htri : |(P1 + P2 + P3) + (Q1 + Q2 + Q3)| ≤
        |P1| + |P2| + |P3| + |Q1| + |Q2| + |Q3| := by
      linarith [abs_add_le (P1 + P2 + P3) (Q1 + Q2 + Q3), abs_add_le (P1 + P2) P3,
        abs_add_le P1 P2, abs_add_le (Q1 + Q2) Q3, abs_add_le Q1 Q2]
    dsimp [K₁]; linarith
  have hδ_rec : ∀ j : ℕ, δ (j + 1) ≤ (1 / 2 : ℝ) * δ j + (2 * T * K₁) * r₀ ^ j := by
    intro j
    have hvx_step : stripSupNorm T (fun z ↦ partialFst (v (j + 2)) z - partialFst (v (j + 1)) z) ≤
        T * ((p + q) * M ^ (p + q - 1) * δ j + K₁ * r₀ ^ j) :=
      stripSupNorm_le hT.le fun x t ht ↦ by
        rw [show partialFst (v (j + 2)) (x, t) - partialFst (v (j + 1)) (x, t) =
          duhamelDerivOp (fun y ↦ W (j + 1) y - W j y) (x, t) by
            dsimp [v]; rw [partialFst_picardV hp hq hf hg (j + 1) (x, t),
              partialFst_picardV hp hq hf hg j (x, t), add_sub_add_left_eq_sub,
              duhamelDerivOp_sub (hW_cont (j + 1)) (hW_cont j)]]
        exact abs_duhamelDerivOp_le_mul ht.1 ht.2 (hW_diff j)
    have hwx_step : stripSupNorm T (fun z ↦ partialFst (w (j + 2)) z - partialFst (w (j + 1)) z) ≤
        T * ((p + q) * M ^ (p + q - 1) * δ j + K₁ * r₀ ^ j) :=
      stripSupNorm_le hT.le fun x t ht ↦ by
        rw [show partialFst (w (j + 2)) (x, t) - partialFst (w (j + 1)) (x, t) =
          duhamelConjDerivOp (fun y ↦ W (j + 1) y - W j y) (x, t) by
            dsimp [w]; rw [partialFst_picardW hp hq hf hg (j + 1) (x, t),
              partialFst_picardW hp hq hf hg j (x, t), add_sub_add_left_eq_sub,
              duhamelConjDerivOp_sub (hW_cont (j + 1)) (hW_cont j)]]
        exact abs_duhamelConjDerivOp_le_mul ht.1 ht.2 (hW_diff j)
    have hmul := mul_le_mul_of_nonneg_right hcontr (hδ_nn j)
    have hsum : δ (j + 1) ≤ (2 * T * (p + q) * M ^ (p + q - 1)) * δ j + (2 * T * K₁) * r₀ ^ j := by
      have : δ (j + 1) ≤ T * ((p + q) * M ^ (p + q - 1) * δ j + K₁ * r₀ ^ j) +
          T * ((p + q) * M ^ (p + q - 1) * δ j + K₁ * r₀ ^ j) := add_le_add hvx_step hwx_step
      linarith
    linarith
  obtain ⟨Kδ, hKδ_nn, ρ, hρ_half, hr₀_le, hρ1, hδ_geom⟩ :=
    geometric_rec_bound hδ_nn (by positivity) hr₀_pos.le hr₀_lt_one hδ_rec
  have hρ0 : 0 ≤ ρ := le_trans (by norm_num) hρ_half
  have hW_step_bound : ∀ j : ℕ,
      T * ((p + q) * M ^ (p + q - 1) * δ j + K₁ * r₀ ^ j) ≤
        ((1 / 2 : ℝ) * Kδ + T * K₁) * ρ ^ j := by
    intro j
    have hcoeff : T * (p + q) * M ^ (p + q - 1) ≤ 1 / 2 := by
      have : 0 ≤ T * (p + q) * M ^ (p + q - 1) := by positivity
      linarith
    have h1 : (T * (p + q) * M ^ (p + q - 1)) * δ j ≤ (1 / 2 : ℝ) * (Kδ * ρ ^ j) :=
      (mul_le_mul_of_nonneg_right hcoeff (hδ_nn j)).trans
        (mul_le_mul_of_nonneg_left (hδ_geom j) (by norm_num))
    have h2 : (T * K₁) * r₀ ^ j ≤ (T * K₁) * ρ ^ j :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr₀_pos.le hr₀_le j) (by positivity)
    linarith [show T * ((p + q) * M ^ (p + q - 1) * δ j + K₁ * r₀ ^ j) =
      (T * (p + q) * M ^ (p + q - 1)) * δ j + (T * K₁) * r₀ ^ j by ring,
      show ((1 / 2 : ℝ) * Kδ + T * K₁) * ρ ^ j =
        (1 / 2 : ℝ) * (Kδ * ρ ^ j) + (T * K₁) * ρ ^ j by ring]
  have hvt_formula : ∀ j : ℕ, ∀ z : ℝ × ℝ,
      partialSnd (v (j + 1)) z = ε * uZeroTT f g z + U j z + duhamelConjDerivOp (W j) z := by
    intro j z
    have hU_c1 : ContDiff ℝ 1 (U j) := contDiff_nonlinTerm hp hq (hvw_c1 j).1 (hvw_c1 j).2
    have hd1 : DifferentiableAt ℝ (fun s ↦ ε * uZeroT f g (z.1, s)) z.2 :=
      (((contDiff_uZeroT hf hg).differentiable one_ne_zero
        z).hasFDerivAt.hasDerivAt_snd.const_mul ε).differentiableAt
    have hfun : v (j + 1) = fun q ↦ ε * uZeroT f g q + duhamelDerivOp (U j) q := rfl
    rw [hfun, partialSnd_add hd1 (hasDerivAt_duhamelDerivOp_snd hU_c1 z).differentiableAt,
      show (fun q ↦ ε * uZeroT f g q) = fun q ↦ ε • uZeroT f g q from rfl,
      partialSnd_const_smul, smul_eq_mul, partialSnd_uZeroT hf hg,
      partialSnd_duhamelDerivOp hU_c1,
      show partialFst (U j) = W j from
        funext fun y ↦ partialFst_nonlinTerm hp hq (hvw_c1 j).1 (hvw_c1 j).2 y]
    ring
  have hwt_formula : ∀ j : ℕ, ∀ z : ℝ × ℝ,
      partialSnd (w (j + 1)) z = ε * uZeroTX f g z + duhamelDerivOp (W j) z := by
    intro j z
    have hU_c1 : ContDiff ℝ 1 (U j) := contDiff_nonlinTerm hp hq (hvw_c1 j).1 (hvw_c1 j).2
    have hd1 : DifferentiableAt ℝ (fun s ↦ ε * uZeroX f g (z.1, s)) z.2 :=
      (((contDiff_uZeroX hf hg).differentiable one_ne_zero
        z).hasFDerivAt.hasDerivAt_snd.const_mul ε).differentiableAt
    have hfun : w (j + 1) = fun q ↦ ε * uZeroX f g q + duhamelConjDerivOp (U j) q := rfl
    rw [hfun, partialSnd_add hd1 (hasDerivAt_duhamelConjDerivOp_snd hU_c1 z).differentiableAt,
      show (fun q ↦ ε * uZeroX f g q) = fun q ↦ ε • uZeroX f g q from rfl,
      partialSnd_const_smul, smul_eq_mul, partialSnd_uZeroX hf hg,
      partialSnd_duhamelConjDerivOp hU_c1,
      show partialFst (U j) = W j from
        funext fun y ↦ partialFst_nonlinTerm hp hq (hvw_c1 j).1 (hvw_c1 j).2 y]
  have hv_cauchy : UniformCauchySeqOn v atTop S :=
    uniformCauchySeqOn_of_geometric_step (hd_nn 0) (by norm_num) (by norm_num) fun j z hz ↦
      (abs_le_stripSupNorm (hd_bdd j).1 z.1 hz.2).trans
        ((le_add_of_nonneg_right (stripSupNorm_nonneg hT.le _)).trans (hd_geom j))
  have hw_cauchy : UniformCauchySeqOn w atTop S :=
    uniformCauchySeqOn_of_geometric_step (hd_nn 0) (by norm_num) (by norm_num) fun j z hz ↦
      (abs_le_stripSupNorm (hd_bdd j).2 z.1 hz.2).trans
        ((le_add_of_nonneg_left (stripSupNorm_nonneg hT.le _)).trans (hd_geom j))
  have hvx_cauchy : UniformCauchySeqOn (fun j z ↦ partialFst (v j) z) atTop S :=
    uniformCauchySeqOn_of_geometric_step hKδ_nn hρ0 hρ1 fun j z hz ↦
      (abs_le_stripSupNorm (hδ_bdd j).1 z.1 hz.2).trans
        ((le_add_of_nonneg_right (stripSupNorm_nonneg hT.le _)).trans (hδ_geom j))
  have hwx_cauchy : UniformCauchySeqOn (fun j z ↦ partialFst (w j) z) atTop S :=
    uniformCauchySeqOn_of_geometric_step hKδ_nn hρ0 hρ1 fun j z hz ↦
      (abs_le_stripSupNorm (hδ_bdd j).2 z.1 hz.2).trans
        ((le_add_of_nonneg_left (stripSupNorm_nonneg hT.le _)).trans (hδ_geom j))
  have hvt_cauchy : UniformCauchySeqOn (fun j z ↦ partialSnd (v j) z) atTop S := by
    let C0 := M ^ (p + q) + T * ((p + q) * M ^ (p + q))
    let C1 := ((p + q) * M ^ (p + q - 1) * d 0 + ((1 / 2 : ℝ) * Kδ + T * K₁)) / ρ
    have hC1_nn : 0 ≤ C1 := by have := hd_nn 0; positivity
    have hC_nn : 0 ≤ max C0 C1 := le_trans (by positivity) (le_max_left C0 C1)
    refine uniformCauchySeqOn_of_geometric_step hC_nn hρ0 hρ1 fun j z hz ↦ ?_
    cases j with
    | zero =>
      have h0eq : partialSnd (v 0) z = ε * uZeroTT f g z := by
        have hfun : v 0 = fun q ↦ ε • uZeroT f g q := rfl
        rw [hfun, partialSnd_const_smul, smul_eq_mul, partialSnd_uZeroT hf hg]
      rw [hvt_formula 0 z, h0eq,
        show ε * uZeroTT f g z + U 0 z + duhamelConjDerivOp (W 0) z - ε * uZeroTT f g z =
          U 0 z + duhamelConjDerivOp (W 0) z by ring,
        pow_zero, mul_one]
      have hU0 : |U 0 z| ≤ M ^ (p + q) := by
        obtain ⟨hv0, hw0, _, _⟩ := hpt_bound 0 z.1 z.2 hz.2
        exact abs_rpow_mul_rpow_le hp_pos hq_pos hM_pos hv0 hw0
      have hW0 : |duhamelConjDerivOp (W 0) z| ≤ T * ((p + q) * M ^ (p + q)) :=
        abs_duhamelConjDerivOp_le_mul hz.2.1 hz.2.2 fun y s hs ↦ by
          obtain ⟨hv0, hw0, hvx0, hwx0⟩ := hpt_bound 0 y s hs
          exact abs_nonlin_grad_le hp hq hM_pos hv0 hw0 hvx0 hwx0
      exact ((abs_add_le _ _).trans (add_le_add hU0 hW0)).trans (le_max_left C0 C1)
    | succ j =>
      rw [show partialSnd (v (j + 2)) z - partialSnd (v (j + 1)) z =
          (U (j + 1) z - U j z) + duhamelConjDerivOp (fun y ↦ W (j + 1) y - W j y) z by
        rw [hvt_formula (j + 1) z, hvt_formula j z,
          ← duhamelConjDerivOp_sub (hW_cont (j + 1)) (hW_cont j)]; ring]
      have hU_t : |U (j + 1) z - U j z| ≤ (p + q) * M ^ (p + q - 1) * d 0 * ρ ^ j := by
        have h12 : (1 / 2 : ℝ) ^ j ≤ ρ ^ j := pow_le_pow_left₀ (by norm_num) hρ_half _
        have hstep1 := (hU_diff j z.1 z.2 hz.2).trans
          (mul_le_mul_of_nonneg_left ((hd_geom j).trans
            (mul_le_mul_of_nonneg_left h12 (hd_nn 0)))
            (mul_nonneg (by linarith) (Real.rpow_nonneg hM_pos.le _)))
        linarith
      have hW_t : |duhamelConjDerivOp (fun y ↦ W (j + 1) y - W j y) z| ≤
          ((1 / 2 : ℝ) * Kδ + T * K₁) * ρ ^ j :=
        (abs_duhamelConjDerivOp_le_mul (U := fun y ↦ W (j + 1) y - W j y) (x := z.1)
          hz.2.1 hz.2.2 (hW_diff j)).trans (hW_step_bound j)
      have hsum_le : |(U (j + 1) z - U j z) +
          duhamelConjDerivOp (fun y ↦ W (j + 1) y - W j y) z| ≤ C1 * ρ ^ (j + 1) := by
        have htri := (abs_add_le (U (j + 1) z - U j z)
          (duhamelConjDerivOp (fun y ↦ W (j + 1) y - W j y) z)).trans (add_le_add hU_t hW_t)
        have hρ_ne : ρ ≠ 0 := by linarith
        have heq :
            ((p + q) * M ^ (p + q - 1) * d 0 + ((1 / 2 : ℝ) * Kδ + T * K₁)) * ρ ^ j =
              C1 * ρ ^ (j + 1) := by dsimp [C1]; rw [pow_succ']; field_simp
        linarith
      exact hsum_le.trans
        (mul_le_mul_of_nonneg_right (le_max_right C0 C1) (pow_nonneg hρ0 _))
  have hwt_cauchy : UniformCauchySeqOn (fun j z ↦ partialSnd (w j) z) atTop S := by
    let C0 := T * ((p + q) * M ^ (p + q))
    let C1 := ((1 / 2 : ℝ) * Kδ + T * K₁) / ρ
    have hC1_nn : 0 ≤ C1 := by positivity
    have hC_nn : 0 ≤ max C0 C1 := le_trans (by positivity) (le_max_left C0 C1)
    refine uniformCauchySeqOn_of_geometric_step hC_nn hρ0 hρ1 fun j z hz ↦ ?_
    cases j with
    | zero =>
      have h0eq : partialSnd (w 0) z = ε * uZeroTX f g z := by
        have hfun : w 0 = fun q ↦ ε • uZeroX f g q := rfl
        rw [hfun, partialSnd_const_smul, smul_eq_mul, partialSnd_uZeroX hf hg]
      rw [hwt_formula 0 z, h0eq, add_sub_cancel_left, pow_zero, mul_one]
      exact (abs_duhamelDerivOp_le_mul hz.2.1 hz.2.2 fun y s hs ↦ by
        obtain ⟨hv0, hw0, hvx0, hwx0⟩ := hpt_bound 0 y s hs
        exact abs_nonlin_grad_le hp hq hM_pos hv0 hw0 hvx0 hwx0).trans (le_max_left C0 C1)
    | succ j =>
      rw [show partialSnd (w (j + 2)) z - partialSnd (w (j + 1)) z =
          duhamelDerivOp (fun y ↦ W (j + 1) y - W j y) z by
        rw [hwt_formula (j + 1) z, hwt_formula j z, add_sub_add_left_eq_sub,
          ← duhamelDerivOp_sub (hW_cont (j + 1)) (hW_cont j)]]
      have hstep := (abs_duhamelDerivOp_le_mul (U := fun y ↦ W (j + 1) y - W j y) (x := z.1)
        hz.2.1 hz.2.2 (hW_diff j)).trans (hW_step_bound j)
      have hρ_ne : ρ ≠ 0 := by linarith
      have heq : ((1 / 2 : ℝ) * Kδ + T * K₁) * ρ ^ j = C1 * ρ ^ (j + 1) := by
        dsimp [C1]; rw [pow_succ']; field_simp
      rw [heq] at hstep
      exact hstep.trans (mul_le_mul_of_nonneg_right (le_max_right C0 C1) (pow_nonneg hρ0 _))
  let vLim : ℝ × ℝ → ℝ := fun z ↦ limUnder atTop fun j ↦ v j z
  let wLim : ℝ × ℝ → ℝ := fun z ↦ limUnder atTop fun j ↦ w j z
  let vxLim : ℝ × ℝ → ℝ := fun z ↦ limUnder atTop fun j ↦ partialFst (v j) z
  let vtLim : ℝ × ℝ → ℝ := fun z ↦ limUnder atTop fun j ↦ partialSnd (v j) z
  let wxLim : ℝ × ℝ → ℝ := fun z ↦ limUnder atTop fun j ↦ partialFst (w j) z
  let wtLim : ℝ × ℝ → ℝ := fun z ↦ limUnder atTop fun j ↦ partialSnd (w j) z
  have hv_unif : TendstoUniformlyOn v vLim atTop S :=
    hv_cauchy.tendstoUniformlyOn_of_tendsto fun z hz ↦ (hv_cauchy.cauchySeq hz).tendsto_limUnder
  have hw_unif : TendstoUniformlyOn w wLim atTop S :=
    hw_cauchy.tendstoUniformlyOn_of_tendsto fun z hz ↦ (hw_cauchy.cauchySeq hz).tendsto_limUnder
  have hvx_unif : TendstoUniformlyOn (fun j z ↦ partialFst (v j) z) vxLim atTop S :=
    hvx_cauchy.tendstoUniformlyOn_of_tendsto fun z hz ↦ (hvx_cauchy.cauchySeq hz).tendsto_limUnder
  have hvt_unif : TendstoUniformlyOn (fun j z ↦ partialSnd (v j) z) vtLim atTop S :=
    hvt_cauchy.tendstoUniformlyOn_of_tendsto fun z hz ↦ (hvt_cauchy.cauchySeq hz).tendsto_limUnder
  have hwx_unif : TendstoUniformlyOn (fun j z ↦ partialFst (w j) z) wxLim atTop S :=
    hwx_cauchy.tendstoUniformlyOn_of_tendsto fun z hz ↦ (hwx_cauchy.cauchySeq hz).tendsto_limUnder
  have hwt_unif : TendstoUniformlyOn (fun j z ↦ partialSnd (w j) z) wtLim atTop S :=
    hwt_cauchy.tendstoUniformlyOn_of_tendsto fun z hz ↦ (hwt_cauchy.cauchySeq hz).tendsto_limUnder
  have hvLim_c1 : ContDiffOn ℝ 1 vLim S :=
    contDiffOn_one_strip_of_tendstoUniformlyOn hT
      (fun j ↦ (hvw_c1 j).1) (fun _ ↦ rfl) (fun _ ↦ rfl) hv_unif hvx_unif hvt_unif
  have hwLim_c1 : ContDiffOn ℝ 1 wLim S :=
    contDiffOn_one_strip_of_tendstoUniformlyOn hT
      (fun j ↦ (hvw_c1 j).2) (fun _ ↦ rfl) (fun _ ↦ rfl) hw_unif hwx_unif hwt_unif
  have hv_eq : ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, vLim (x, t) =
      ε * uZeroT f g (x, t) +
        duhamelDerivOp (fun z ↦ |vLim z| ^ p * |wLim z| ^ q) (x, t) := by
    intro x t ht
    obtain ⟨hlim1, _⟩ := tendsto_duhamelOps_of_tendstoUniformlyOn hp hq hT hM_pos
      (fun j ↦ (hvw_c1 j).1.continuous) (fun j ↦ (hvw_c1 j).2.continuous)
      hvLim_c1 hwLim_c1 (fun j y s hs ↦ (hpt_bound j y s hs).1)
      (fun j y s hs ↦ (hpt_bound j y s hs).2.1) hv_unif hw_unif x ht
    have hshift : Tendsto (fun j ↦ v (j + 1) (x, t)) atTop (𝓝 (vLim (x, t))) :=
      (hv_unif.tendsto_at ⟨trivial, ht⟩).comp (tendsto_add_atTop_nat 1)
    have hrhs : Tendsto (fun j ↦ v (j + 1) (x, t)) atTop
        (𝓝 (ε * uZeroT f g (x, t) +
          duhamelDerivOp (fun z ↦ |vLim z| ^ p * |wLim z| ^ q) (x, t))) := by
      simpa only [v, picardV_succ] using hlim1.const_add (ε * uZeroT f g (x, t))
    exact tendsto_nhds_unique hshift hrhs
  have hw_eq : ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, wLim (x, t) =
      ε * uZeroX f g (x, t) +
        duhamelConjDerivOp (fun z ↦ |vLim z| ^ p * |wLim z| ^ q) (x, t) := by
    intro x t ht
    obtain ⟨_, hlim2⟩ := tendsto_duhamelOps_of_tendstoUniformlyOn hp hq hT hM_pos
      (fun j ↦ (hvw_c1 j).1.continuous) (fun j ↦ (hvw_c1 j).2.continuous)
      hvLim_c1 hwLim_c1 (fun j y s hs ↦ (hpt_bound j y s hs).1)
      (fun j y s hs ↦ (hpt_bound j y s hs).2.1) hv_unif hw_unif x ht
    have hshift : Tendsto (fun j ↦ w (j + 1) (x, t)) atTop (𝓝 (wLim (x, t))) :=
      (hw_unif.tendsto_at ⟨trivial, ht⟩).comp (tendsto_add_atTop_nat 1)
    have hrhs : Tendsto (fun j ↦ w (j + 1) (x, t)) atTop
        (𝓝 (ε * uZeroX f g (x, t) +
          duhamelConjDerivOp (fun z ↦ |vLim z| ^ p * |wLim z| ^ q) (x, t))) := by
      simpa only [w, picardW_succ] using hlim2.const_add (ε * uZeroX f g (x, t))
    exact tendsto_nhds_unique hshift hrhs
  exact ⟨_, (isClassicalWaveSol_of_integralSystem hp hq hT hf hg hvLim_c1 hwLim_c1 hv_eq hw_eq).1⟩

/-- **Lifespan lower bound (`\label{rem:lifespan}`, Remark 2.1)**:
for `p > 1`, `q > 1`, and compactly supported initial data `(f, g) ∈ C_0^2(ℝ) × C_0^1(ℝ)` with
`supp f, supp g ⊂ {x ∈ ℝ : |x| ≤ R}` (`R ≥ 1`), there exist `ε₀ > 0` and `c > 0` such that
`ENNReal.ofReal (c * ε ^ (-(p + q - 1))) ≤ classicalLifespan p q ε f g` whenever `0 < ε ≤ ε₀`. -/
theorem classicalLifespan_ge {p q R : ℝ} (hp : 1 < p) (hq : 1 < q) (hR : 1 ≤ R)
    {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g)
    (hf_supp : ∀ x : ℝ, R < |x| → f x = 0) (hg_supp : ∀ x : ℝ, R < |x| → g x = 0) :
    ∃ ε₀ > 0, ∃ c > 0, ∀ {ε : ℝ}, 0 < ε → ε ≤ ε₀ →
      ENNReal.ofReal (c * ε ^ (-(p + q - 1))) ≤ classicalLifespan p q ε f g := by
  obtain ⟨ε₀, hε₀, c, hc, hex⟩ := exists_isClassicalWaveSol_of_le hp hq hR hf hg hf_supp hg_supp
  refine ⟨ε₀, hε₀, c, hc, fun {ε} hε hε_le ↦ ?_⟩
  let T : ℝ := c * ε ^ (-(p + q - 1))
  have hT_pos : 0 < T := by positivity
  have hu : ∃ u : ℝ × ℝ → ℝ, IsClassicalWaveSol p q ε T f g u := hex hε hε_le hT_pos le_rfl
  rw [classicalLifespan_def]
  exact le_iSup_of_le T (le_iSup_of_le hT_pos (le_iSup_of_le hu le_rfl))

end Papers.arxiv_2409_06378
