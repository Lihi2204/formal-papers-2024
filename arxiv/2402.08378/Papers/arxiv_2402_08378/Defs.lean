/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Berg, "A complete Bernstein
   function related to the fractal dimension of Pascal's pyramid modulo a prime",
   arXiv:2402.08378v2, https://arxiv.org/abs/2402.08378v2. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.PickBoundary
public import PaperLib.Analysis.CompletelyMonotone.GeneralizedStieltjes
public import PaperLib.Analysis.CompletelyMonotone.LogCompletelyMonotone
public import PaperLib.Analysis.CompletelyMonotone.ThorinBernstein
public import TauCeti.Analysis.Complex.SlitPlane

import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.Complex.RealIdentity

/-!
# Definitions, Slit-Plane Properties, and Boundary Pick Setup for `arxiv-2402.08378`

This module defines the Berg quotient function `bergFn` ($f_r(z) = \mathrm{Log}(1 + r z) /
\mathrm{Log}(1 + z)$ with $f_r(0) = r$), its real restriction `bergFnReal`, and the spectral
densities `bergSigma` ($\sigma_r$) and `bergOmega` ($\omega_r$), establishes continuity at zero,
asymptotics at infinity, the functional inversion identity $f_r(x) f_{1/r}(r x) = 1$, and
constructs the Pick boundary inversion data for $0 < r < 1$.

## Main declarations

* `Papers.arxiv_2402_08378.bergFn`, `Papers.arxiv_2402_08378.bergFnReal`: complex and real
  forms of $f_r(z) = \mathrm{Log}(1 + r z) / \mathrm{Log}(1 + z)$ with removable-singularity
  extension $f_r(0) = r$.
* `Papers.arxiv_2402_08378.bergSigma`, `Papers.arxiv_2402_08378.bergOmega`: the continuous
  spectral densities $\sigma_r$ (for $0 < r < 1$) and $\omega_r$ (for $r > 1$).
* `Papers.arxiv_2402_08378.bergPhi`: the upper-half-plane boundary density $\varphi_r(t)$.
* `Papers.arxiv_2402_08378.continuousOn_bergFnReal`,
  `Papers.arxiv_2402_08378.tendsto_bergFnReal_atTop`,
  `Papers.arxiv_2402_08378.bergFnReal_mul_inv_self`: basic domain continuity, limit $1$ at
  $+\infty$, and the inversion identity $f_r(x) f_{1/r}(r x) = 1$.
* `Papers.arxiv_2402_08378.analyticOnNhd_bergFn`,
  `Papers.arxiv_2402_08378.im_bergFn_eq`,
  `Papers.arxiv_2402_08378.im_bergFn_pos`: slit-plane analyticity, the exact formula for
  $\mathrm{Im}\, f_r(z)$, and strict positivity $\mathrm{Im}\, f_r(z) > 0$ on $\mathbb{H}$ for
  $0 < r < 1$ via `Complex.eq_zero_on_or_pos_on_upperHalfPlane_of_liminf_nonneg`.

## Source correspondence

Corresponds to `berg133arxiv2.tex` (`arXiv:2402.08378v2`):
* Section 1, removable singularity at `z = 0`, `f_r(x) -> 1`, `\label{eq:Son}`.
* Theorem `\label{thm:main1}` density definition `\sigma_r` and Theorem `\label{thm:main2}`
  density definition `\omega_r`.
* Section 3 (`\label{thm:min}`, boundary limits `\varphi_r(t)`).

## Formalization Notes

None in the declarations of this module (see `README.md#formalization-notes` for
the domain errata in Equations `\label{eq:cor1}`, and the Section 5
counterexample discussion).
-/

public section

noncomputable section

open Bornology Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2402_08378

/-! ### Definitions of $f_r$, $\sigma_r$, $\omega_r$, and $\varphi_r$ -/

/-- The Berg function on $\mathbb{C}$: $f_r(z) = \mathrm{Log}(1 + r z) / \mathrm{Log}(1 + z)$ for
$z \neq 0$, extended continuously at the removable singularity $z = 0$ by $f_r(0) = r$. -/
@[expose] def bergFn (r : ℝ) (z : ℂ) : ℂ :=
  if z = 0 then (r : ℂ) else Complex.log (1 + (r : ℂ) * z) / Complex.log (1 + z)

/-- Definitional unfolding of `bergFn`. -/
theorem bergFn_def (r : ℝ) :
    bergFn r = fun z : ℂ ↦
      if z = 0 then (r : ℂ) else Complex.log (1 + (r : ℂ) * z) / Complex.log (1 + z) := rfl

@[simp, grind =]
theorem bergFn_zero (r : ℝ) : bergFn r 0 = (r : ℂ) := by
  simp [bergFn_def]

@[simp]
theorem bergFn_of_ne_zero (r : ℝ) {z : ℂ} (hz : z ≠ 0) :
    bergFn r z = Complex.log (1 + (r : ℂ) * z) / Complex.log (1 + z) := by
  simp [bergFn_def, hz]

/-- Real restriction of the Berg function: $f_r(x) = \log(1 + r x) / \log(1 + x)$ for
$x \neq 0$ and $f_r(0) = r$. -/
@[expose] def bergFnReal (r x : ℝ) : ℝ :=
  if x = 0 then r else Real.log (1 + r * x) / Real.log (1 + x)

/-- Definitional unfolding of `bergFnReal`. -/
theorem bergFnReal_def (r : ℝ) :
    bergFnReal r = fun x : ℝ ↦
      if x = 0 then r else Real.log (1 + r * x) / Real.log (1 + x) := rfl

@[simp, grind =]
theorem bergFnReal_zero (r : ℝ) : bergFnReal r 0 = r := by
  simp [bergFnReal_def]

@[simp]
theorem bergFnReal_of_ne_zero (r : ℝ) {x : ℝ} (hx : x ≠ 0) :
    bergFnReal r x = Real.log (1 + r * x) / Real.log (1 + x) := by
  simp [bergFnReal_def, hx]

/-- Spectral density $\sigma_r(t)$ for $0 < r < 1$ on $(1, \infty)$, equal to
$-\log(1 - r t) / (t (\log^2(t - 1) + \pi^2))$ on $(1, 1/r)$,
$\log((t - 1) / (r t - 1)) / (t (\log^2(t - 1) + \pi^2))$ on $(1/r, \infty)$, and $0$ elsewhere
(totalized to $0$ at the integrable logarithmic singularity $t = 1/r$ and outside $(1, \infty)$). -/
@[expose] def bergSigma (r t : ℝ) : ℝ :=
  if 1 < t ∧ t < r⁻¹ then
    -Real.log (1 - r * t) / (t * (Real.log (t - 1) ^ 2 + Real.pi ^ 2))
  else if r⁻¹ < t ∧ 1 < t then
    Real.log ((t - 1) / (r * t - 1)) / (t * (Real.log (t - 1) ^ 2 + Real.pi ^ 2))
  else 0

/-- Definitional unfolding of `bergSigma`. -/
theorem bergSigma_def (r : ℝ) :
    bergSigma r = fun t : ℝ ↦
      if 1 < t ∧ t < r⁻¹ then
        -Real.log (1 - r * t) / (t * (Real.log (t - 1) ^ 2 + Real.pi ^ 2))
      else if r⁻¹ < t ∧ 1 < t then
        Real.log ((t - 1) / (r * t - 1)) / (t * (Real.log (t - 1) ^ 2 + Real.pi ^ 2))
      else 0 := rfl

@[simp]
theorem bergSigma_of_Ioo {r t : ℝ} (ht1 : 1 < t) (ht2 : t < r⁻¹) :
    bergSigma r t = -Real.log (1 - r * t) / (t * (Real.log (t - 1) ^ 2 + Real.pi ^ 2)) := by
  simp [bergSigma_def, ht1, ht2]

@[simp]
theorem bergSigma_of_gt_inv {r t : ℝ} (ht1 : 1 < t) (ht2 : r⁻¹ < t) :
    bergSigma r t =
      Real.log ((t - 1) / (r * t - 1)) / (t * (Real.log (t - 1) ^ 2 + Real.pi ^ 2)) := by
  have hnot : ¬ (1 < t ∧ t < r⁻¹) := fun h ↦ lt_asymm ht2 h.2
  rw [bergSigma_def]
  dsimp only
  rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hnot h)),
    ite_eq_left_iff.mpr (fun h ↦ False.elim (h ⟨ht2, ht1⟩))]

theorem bergSigma_of_le_one {r t : ℝ} (ht : t ≤ 1) : bergSigma r t = 0 := by
  have h1 : ¬ (1 < t) := not_lt.mpr ht
  simp [bergSigma_def, h1]

theorem bergSigma_nonneg {r t : ℝ} (hr0 : 0 < r) (hr1 : r < 1) : 0 ≤ bergSigma r t := by
  by_cases ht1 : 1 < t
  · rcases lt_trichotomy t r⁻¹ with hlt | rfl | hgt
    · rw [bergSigma_of_Ioo ht1 hlt]
      have hrt : 1 - r * t < 1 := by nlinarith
      have hpos : 0 < 1 - r * t := by
        have hmul := mul_lt_mul_of_pos_left hlt hr0
        rw [mul_inv_cancel₀ hr0.ne'] at hmul
        linarith
      have hlog : Real.log (1 - r * t) ≤ 0 := Real.log_nonpos hpos.le hrt.le
      have hden : 0 < t * (Real.log (t - 1) ^ 2 + Real.pi ^ 2) := by positivity
      exact div_nonneg (neg_nonneg.mpr hlog) hden.le
    · simp [bergSigma_def]
    · rw [bergSigma_of_gt_inv ht1 hgt]
      have hmul := mul_lt_mul_of_pos_left hgt hr0
      rw [mul_inv_cancel₀ hr0.ne'] at hmul
      have hrt : 0 < r * t - 1 := by linarith
      have hratio : 1 ≤ (t - 1) / (r * t - 1) := by
        rw [one_le_div hrt]
        nlinarith
      have hden : 0 < t * (Real.log (t - 1) ^ 2 + Real.pi ^ 2) := by positivity
      exact div_nonneg (Real.log_nonneg hratio) hden.le
  · rw [bergSigma_of_le_one (not_lt.mp ht1)]

/-- Spectral density $\omega_r(t)$ for $r > 1$ on $[1/r, \infty)$, equal to
$-1 / \log(1 - t)$ on $[1/r, 1)$, $0$ at $t = 1$ and $t < 1/r$, and
$\log((r t - 1) / (t - 1)) / (\log^2(t - 1) + \pi^2)$ on $(1, \infty)$. -/
@[expose] def bergOmega (r t : ℝ) : ℝ :=
  if r⁻¹ ≤ t ∧ t < 1 then
    -1 / Real.log (1 - t)
  else if 1 < t ∧ r⁻¹ < 1 then
    Real.log ((r * t - 1) / (t - 1)) / (Real.log (t - 1) ^ 2 + Real.pi ^ 2)
  else 0

/-- Definitional unfolding of `bergOmega`. -/
theorem bergOmega_def (r : ℝ) :
    bergOmega r = fun t : ℝ ↦
      if r⁻¹ ≤ t ∧ t < 1 then
        -1 / Real.log (1 - t)
      else if 1 < t ∧ r⁻¹ < 1 then
        Real.log ((r * t - 1) / (t - 1)) / (Real.log (t - 1) ^ 2 + Real.pi ^ 2)
      else 0 := rfl

@[simp]
theorem bergOmega_of_Ico {r t : ℝ} (ht1 : r⁻¹ ≤ t) (ht2 : t < 1) :
    bergOmega r t = -1 / Real.log (1 - t) := by
  simp [bergOmega_def, ht1, ht2]

@[simp]
theorem bergOmega_of_gt_one {r t : ℝ} (hr : 1 < r) (ht : 1 < t) :
    bergOmega r t = Real.log ((r * t - 1) / (t - 1)) / (Real.log (t - 1) ^ 2 + Real.pi ^ 2) := by
  have hinv : r⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr
  have hnot : ¬ (r⁻¹ ≤ t ∧ t < 1) := fun h ↦ lt_asymm ht h.2
  rw [bergOmega_def]
  dsimp only
  rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hnot h)),
    ite_eq_left_iff.mpr (fun h ↦ False.elim (h ⟨ht, hinv⟩))]

@[simp]
theorem bergOmega_one (r : ℝ) : bergOmega r 1 = 0 := by
  simp [bergOmega_def]

theorem bergOmega_of_lt_inv {r t : ℝ} (ht : t < r⁻¹) : bergOmega r t = 0 := by
  have h1 : ¬ (r⁻¹ ≤ t) := not_le.mpr ht
  by_cases hgt : 1 < t ∧ r⁻¹ < 1
  · exfalso; linarith
  · simp [bergOmega_def, h1, hgt]

theorem bergOmega_nonneg {r t : ℝ} (hr : 1 < r) : 0 ≤ bergOmega r t := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hinv_pos : 0 < r⁻¹ := inv_pos.mpr hr0
  rcases lt_trichotomy t 1 with ht1 | rfl | ht1
  · by_cases hlt : r⁻¹ ≤ t
    · rw [bergOmega_of_Ico hlt ht1]
      have h1t_pos : 0 < 1 - t := sub_pos.mpr ht1
      have h1t_lt1 : 1 - t < 1 := by linarith
      have hlog_neg : Real.log (1 - t) < 0 := Real.log_neg h1t_pos h1t_lt1
      exact div_nonneg_of_nonpos (by norm_num) hlog_neg.le
    · rw [bergOmega_of_lt_inv (not_le.mp hlt)]
  · simp
  · rw [bergOmega_of_gt_one hr ht1]
    have ht_pos : 0 < t - 1 := sub_pos.mpr ht1
    have hratio : 1 ≤ (r * t - 1) / (t - 1) := by
      rw [one_le_div ht_pos]
      nlinarith
    have hden : 0 < Real.log (t - 1) ^ 2 + Real.pi ^ 2 := by positivity
    exact div_nonneg (Real.log_nonneg hratio) hden.le

/-- Boundary limit density $\varphi_r(t) = \lim_{z \to t, z \in \mathbb{H}} \frac{1}{\pi}
\mathrm{Im}\, f_r(z)$ for $0 < r < 1$ on $\mathbb{R} \setminus \{-1/r\}$ (equal to
$(-t) \sigma_r(-t)$ for $t < -1$ and $0$ for $t \ge -1$ or $t = -1/r$). -/
@[expose] def bergPhi (r t : ℝ) : ℝ :=
  if t < -r⁻¹ ∧ -r⁻¹ < -1 then
    Real.log ((-t - 1) / (-1 - r * t)) / (Real.log (-t - 1) ^ 2 + Real.pi ^ 2)
  else if -r⁻¹ < t ∧ t < -1 then
    -Real.log (1 + r * t) / (Real.log (-t - 1) ^ 2 + Real.pi ^ 2)
  else 0

/-- Definitional unfolding of `bergPhi`. -/
theorem bergPhi_def (r : ℝ) :
    bergPhi r = fun t : ℝ ↦
      if t < -r⁻¹ ∧ -r⁻¹ < -1 then
        Real.log ((-t - 1) / (-1 - r * t)) / (Real.log (-t - 1) ^ 2 + Real.pi ^ 2)
      else if -r⁻¹ < t ∧ t < -1 then
        -Real.log (1 + r * t) / (Real.log (-t - 1) ^ 2 + Real.pi ^ 2)
      else 0 := rfl

theorem bergPhi_neg_eq_mul_bergSigma {r t : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    bergPhi r (-t) = t * bergSigma r t := by
  have hinv1 : 1 < r⁻¹ := (one_lt_inv₀ hr0).mpr hr1
  have hneg1 : -r⁻¹ < -1 := by linarith
  by_cases ht1 : 1 < t
  · rcases lt_trichotomy t r⁻¹ with hlt | rfl | hgt
    · have hnot1 : ¬ (-t < -r⁻¹ ∧ -r⁻¹ < -1) := fun h ↦ by linarith
      have h1 : -r⁻¹ < -t ∧ -t < -1 := ⟨by linarith, by linarith⟩
      rw [bergSigma_of_Ioo ht1 hlt, bergPhi_def]
      dsimp only
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hnot1 h)),
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h h1))]
      have ht0 : t ≠ 0 := by linarith
      simp only [neg_neg, mul_neg]
      rw [show 1 + -(r * t) = 1 - r * t by ring]
      field_simp [ht0]
    · simp [bergPhi_def, bergSigma_def]
    · have ht_ne : -t < -r⁻¹ ∧ -r⁻¹ < -1 := ⟨by linarith, hneg1⟩
      rw [bergSigma_of_gt_inv ht1 hgt, bergPhi_def]
      dsimp only
      rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h ht_ne))]
      have ht0 : t ≠ 0 := by linarith
      have hnum : (-(-t) - 1) / (-1 - r * -t) = (t - 1) / (r * t - 1) := by ring
      simp only [neg_neg, mul_neg]
      rw [show (-1 - -(r * t)) = r * t - 1 by ring]
      field_simp [ht0]
  · have hle : t ≤ 1 := not_lt.mp ht1
    rw [bergSigma_of_le_one hle, mul_zero, bergPhi_def]
    dsimp only
    have h1 : ¬ (-t < -r⁻¹ ∧ -r⁻¹ < -1) := fun h ↦ by linarith
    have h2 : ¬ (-r⁻¹ < -t ∧ -t < -1) := fun h ↦ by linarith
    rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (h1 h)),
      ite_eq_right_iff.mpr (fun h ↦ False.elim (h2 h))]

theorem bergPhi_nonneg {r t : ℝ} (hr0 : 0 < r) (hr1 : r < 1) : 0 ≤ bergPhi r t := by
  have h := bergPhi_neg_eq_mul_bergSigma (t := -t) hr0 hr1
  rw [neg_neg] at h
  rw [h]
  by_cases ht1 : 1 < -t
  · exact mul_nonneg (by linarith) (bergSigma_nonneg hr0 hr1)
  · rw [bergSigma_of_le_one (not_lt.mp ht1), mul_zero]

/-! ### Elementary identities, real continuity, and limits -/

/-- On the intersection of their domains away from $0$, `bergFn` restricts on $\mathbb{R}$ to
`bergFnReal`. -/
theorem bergFn_ofReal {r x : ℝ} (hr : 0 < r) (hx : max (-1) (-r⁻¹) < x) :
    bergFn r (x : ℂ) = (bergFnReal r x : ℂ) := by
  have hx_gt : -1 < x := lt_of_le_of_lt (le_max_left _ _) hx
  have hrx_gt : -r⁻¹ < x := lt_of_le_of_lt (le_max_right _ _) hx
  have h1x : 0 < 1 + x := by linarith
  have h1rx : 0 < 1 + r * x := by
    have hr0 : 1 + r * (-r⁻¹) = 0 := by field_simp [hr.ne']; ring
    linarith [mul_lt_mul_of_pos_left hrx_gt hr]
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  · have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx0
    rw [bergFn_of_ne_zero r hxc, bergFnReal_of_ne_zero r hx0]
    have hcx1 : ((1 + r * x : ℝ) : ℂ) = 1 + (r : ℂ) * (x : ℂ) := by push_cast; rfl
    have hcx2 : ((1 + x : ℝ) : ℂ) = 1 + (x : ℂ) := by push_cast; rfl
    rw [← hcx1, ← hcx2, ← Complex.ofReal_log h1rx.le, ← Complex.ofReal_log h1x.le]
    push_cast; rfl

/-- At $r = 1$, $f_1(x) = 1$ on $(-1, \infty)$. -/
theorem bergFnReal_one {x : ℝ} (hx : -1 < x) : bergFnReal 1 x = 1 := by
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  · rw [bergFnReal_of_ne_zero 1 hx0, one_mul]
    have hlog : Real.log (1 + x) ≠ 0 := by
      refine Real.log_ne_zero_of_pos_of_ne_one (by linarith) ?_
      intro h; apply hx0; linarith
    exact div_self hlog

/-- Inversion functional identity (Equation `\label{eq:Son}`): $f_r(x) f_{1/r}(r x) = 1$ for
$r > 0$ and $x > 0$ (and whenever $x > \max(-1, -1/r)$). -/
theorem bergFnReal_mul_inv_self {r x : ℝ} (hr : 0 < r) (hx : max (-1) (-r⁻¹) < x) :
    bergFnReal r x * bergFnReal r⁻¹ (r * x) = 1 := by
  rcases eq_or_ne x 0 with rfl | hx0
  · simp [hr.ne']
  · have hrx0 : r * x ≠ 0 := mul_ne_zero hr.ne' hx0
    rw [bergFnReal_of_ne_zero r hx0, bergFnReal_of_ne_zero r⁻¹ hrx0]
    have hinv : r⁻¹ * (r * x) = x := by field_simp [hr.ne']
    rw [hinv]
    have hx_gt : -1 < x := lt_of_le_of_lt (le_max_left _ _) hx
    have hrx_gt : -r⁻¹ < x := lt_of_le_of_lt (le_max_right _ _) hx
    have h1x : 0 < 1 + x := by linarith
    have h1rx : 0 < 1 + r * x := by
      have hr0 : 1 + r * (-r⁻¹) = 0 := by field_simp [hr.ne']; ring
      linarith [mul_lt_mul_of_pos_left hrx_gt hr]
    have hlog1 : Real.log (1 + x) ≠ 0 :=
      Real.log_ne_zero_of_pos_of_ne_one h1x (by intro h; apply hx0; linarith)
    have hlog2 : Real.log (1 + r * x) ≠ 0 :=
      Real.log_ne_zero_of_pos_of_ne_one h1rx (by intro h; apply hrx0; linarith)
    field_simp [hlog1, hlog2]

/-- On $x > 0$, $f_r(x) = f_{1/r}(r x)^{-1}$ for $r > 0$. -/
theorem bergFnReal_eq_inv {r x : ℝ} (hr : 0 < r) (hx : max (-1) (-r⁻¹) < x) :
    bergFnReal r x = (bergFnReal r⁻¹ (r * x))⁻¹ :=
  eq_inv_of_mul_eq_one_left (bergFnReal_mul_inv_self hr hx)

/-- On the domain $\{z \in \mathbb{C} \mid \mathrm{Im}\, z \neq 0 \lor \max(-1, -1/r) <
\mathrm{Re}\, z\}$, both $1 + z$ and $1 + r z$ lie in `Complex.slitPlane`. -/
theorem one_add_mul_mem_slitPlane_of_gt {r : ℝ} (hr : 0 < r) {z : ℂ}
    (hz : z.im ≠ 0 ∨ max (-1) (-r⁻¹) < z.re) :
    1 + z ∈ Complex.slitPlane ∧ 1 + (r : ℂ) * z ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff, Complex.mem_slitPlane_iff]
  rcases hz with him | hre
  · exact ⟨Or.inr (by simpa using him), Or.inr (by simp [him, hr.ne'])⟩
  · have h1 : 0 < (1 + z).re := by
      simp only [Complex.add_re, Complex.one_re]
      linarith [le_max_left (-1 : ℝ) (-r⁻¹)]
    have h2 : 0 < (1 + (r : ℂ) * z).re := by
      simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      have hgt : -r⁻¹ < z.re := lt_of_le_of_lt (le_max_right _ _) hre
      have hr0 : 1 + r * (-r⁻¹) = 0 := by field_simp [hr.ne']; ring
      linarith [mul_lt_mul_of_pos_left hgt hr]
    exact ⟨Or.inl h1, Or.inl h2⟩

/-- `bergFn r` is analytic on the slit domain $\{z \in \mathbb{C} \mid \mathrm{Im}\, z \neq 0
\lor \max(-1, -1/r) < \mathrm{Re}\, z\}$ (including the removable singularity at $z = 0$) and on
`Complex.slitPlane`. -/
theorem analyticOnNhd_bergFn {r : ℝ} (hr : 0 < r) :
    AnalyticOnNhd ℂ (bergFn r) {z : ℂ | z.im ≠ 0 ∨ max (-1) (-r⁻¹) < z.re} := by
  let N : ℂ → ℂ := fun z ↦
    if z = 0 then (r : ℂ) else Complex.log (1 + (r : ℂ) * z) / z
  let D : ℂ → ℂ := fun z ↦
    if z = 0 then 1 else Complex.log (1 + z) / z
  have hN_an : AnalyticOnNhd ℂ N {z : ℂ | 1 + (r : ℂ) * z ∈ Complex.slitPlane} := by
    let V : Set ℂ := {z : ℂ | 1 + (r : ℂ) * z ∈ Complex.slitPlane}
    have hV_open : IsOpen V := Complex.isOpen_slitPlane.preimage (by fun_prop)
    have h0V : (0 : ℂ) ∈ V := by simp [V]
    have hdiff_off : DifferentiableOn ℂ N (V \ {0}) := fun z hz ↦ by
      have hz0 : z ≠ 0 := hz.2
      have hmem : 1 + (r : ℂ) * z ∈ Complex.slitPlane := hz.1
      have hlin : DifferentiableAt ℂ (fun w : ℂ ↦ 1 + (r : ℂ) * w) z := by fun_prop
      have hlog : DifferentiableAt ℂ (fun w : ℂ ↦ Complex.log (1 + (r : ℂ) * w)) z :=
        hlin.clog hmem
      have heq : (fun w : ℂ ↦ Complex.log (1 + (r : ℂ) * w) / w) =ᶠ[𝓝 z] N := by
        filter_upwards [isOpen_ne.mem_nhds hz0] with w hw
        simp [N, ite_eq_right_iff.mpr (fun h ↦ False.elim (hw h))]
      exact ((hlog.div differentiableAt_id hz0).congr_of_eventuallyEq
        heq.symm).differentiableWithinAt
    have hN_lim : Tendsto (fun z : ℂ ↦ Complex.log (1 + (r : ℂ) * z) / z)
        (𝓝[≠] 0) (𝓝 (r : ℂ)) := by
      have hd : HasDerivAt (fun z : ℂ ↦ Complex.log (1 + (r : ℂ) * z)) (r : ℂ) 0 := by
        have hlin : HasDerivAt (fun z : ℂ ↦ 1 + (r : ℂ) * z) (r : ℂ) 0 := by
          simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (r : ℂ)).const_add 1
        have hmem : (1 + (r : ℂ) * 0 : ℂ) ∈ Complex.slitPlane := by simp
        simpa using (hlin.clog hmem)
      rw [hasDerivAt_iff_tendsto_slope] at hd
      refine hd.congr' (by
        filter_upwards [self_mem_nhdsWithin] with z _
        simp [slope_def_field, div_eq_mul_inv])
    have hN_cont0 : ContinuousAt N 0 := by
      rw [← continuousWithinAt_compl_self]
      change Tendsto N (𝓝[≠] (0 : ℂ)) (𝓝 (N 0))
      rw [show N 0 = (r : ℂ) by simp [N]]
      refine hN_lim.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      have hz0 : z ≠ 0 := hz
      simp [N, hz0]
    have hV_diff : DifferentiableOn ℂ N V :=
      (Complex.differentiableOn_compl_singleton_and_continuousAt_iff
        (hV_open.mem_nhds h0V)).mp ⟨hdiff_off, hN_cont0⟩
    exact hV_diff.analyticOnNhd hV_open
  have hD_an : AnalyticOnNhd ℂ D {z : ℂ | 1 + z ∈ Complex.slitPlane} := by
    let V : Set ℂ := {z : ℂ | 1 + z ∈ Complex.slitPlane}
    have hV_open : IsOpen V := Complex.isOpen_slitPlane.preimage (by fun_prop)
    have h0V : (0 : ℂ) ∈ V := by simp [V]
    have hdiff_off : DifferentiableOn ℂ D (V \ {0}) := fun z hz ↦ by
      have hz0 : z ≠ 0 := hz.2
      have hmem : 1 + z ∈ Complex.slitPlane := hz.1
      have hlin : DifferentiableAt ℂ (fun w : ℂ ↦ 1 + w) z := by fun_prop
      have hlog : DifferentiableAt ℂ (fun w : ℂ ↦ Complex.log (1 + w)) z :=
        hlin.clog hmem
      have heq : (fun w : ℂ ↦ Complex.log (1 + w) / w) =ᶠ[𝓝 z] D := by
        filter_upwards [isOpen_ne.mem_nhds hz0] with w hw
        simp [D, ite_eq_right_iff.mpr (fun h ↦ False.elim (hw h))]
      exact ((hlog.div differentiableAt_id hz0).congr_of_eventuallyEq
        heq.symm).differentiableWithinAt
    have hD_lim : Tendsto (fun z : ℂ ↦ Complex.log (1 + z) / z) (𝓝[≠] 0) (𝓝 1) := by
      have hd : HasDerivAt (fun z : ℂ ↦ Complex.log (1 + z)) 1 0 := by
        have hlin : HasDerivAt (fun z : ℂ ↦ 1 + z) 1 0 := by
          simpa using (hasDerivAt_id (0 : ℂ)).const_add 1
        simpa using (hlin.clog (by simp))
      rw [hasDerivAt_iff_tendsto_slope] at hd
      refine hd.congr' (by
        filter_upwards [self_mem_nhdsWithin] with z _
        simp [slope_def_field, div_eq_mul_inv])
    have hD_cont0 : ContinuousAt D 0 := by
      rw [← continuousWithinAt_compl_self]
      change Tendsto D (𝓝[≠] (0 : ℂ)) (𝓝 (D 0))
      rw [show D 0 = 1 by simp [D]]
      refine hD_lim.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      have hz0 : z ≠ 0 := hz
      simp [D, hz0]
    have hV_diff : DifferentiableOn ℂ D V :=
      (Complex.differentiableOn_compl_singleton_and_continuousAt_iff
        (hV_open.mem_nhds h0V)).mp ⟨hdiff_off, hD_cont0⟩
    exact hV_diff.analyticOnNhd hV_open
  intro z hz
  have hz_slit := one_add_mul_mem_slitPlane_of_gt hr hz
  have hN_at : AnalyticAt ℂ N z := hN_an z hz_slit.2
  have hD_at : AnalyticAt ℂ D z := hD_an z hz_slit.1
  have hD_ne : D z ≠ 0 := by
    rcases eq_or_ne z 0 with rfl | hz0
    · simp [D]
    · simp only [D, ite_eq_right_iff.mpr (fun h ↦ False.elim (hz0 h))]
      refine div_ne_zero ?_ hz0
      intro hlog0
      have hexp := congrArg Complex.exp hlog0
      have h1z_ne : 1 + z ≠ 0 := Complex.slitPlane_ne_zero hz_slit.1
      rw [Complex.exp_log h1z_ne, Complex.exp_zero] at hexp
      exact hz0 (by linear_combination hexp)
  have hdiv : AnalyticAt ℂ (fun w ↦ N w / D w) z := hN_at.div hD_at hD_ne
  refine hdiv.congr (Eventually.of_forall fun w ↦ ?_)
  rcases eq_or_ne w 0 with rfl | hw0
  · simp [N, D, bergFn]
  · simp only [N, D, ite_eq_right_iff.mpr (fun h ↦ False.elim (hw0 h)), bergFn_of_ne_zero r hw0]
    field_simp [hw0]

/-- `bergFn r` is analytic on `Complex.slitPlane` for $r > 0$. -/
theorem analyticOnNhd_bergFn_slitPlane {r : ℝ} (hr : 0 < r) :
    AnalyticOnNhd ℂ (bergFn r) Complex.slitPlane := by
  refine (analyticOnNhd_bergFn hr).mono fun z hz ↦ ?_
  rw [Complex.mem_slitPlane_iff] at hz
  rcases hz with hre | him
  · exact Or.inr (lt_of_le_of_lt (max_le (by norm_num) (neg_nonpos.mpr (inv_pos.mpr hr).le)) hre)
  · exact Or.inl him

/-- Continuity of `bergFnReal r` on $(\max(-1, -1/r), \infty)$ for $r > 0$. -/
theorem continuousOn_bergFnReal {r : ℝ} (hr : 0 < r) :
    ContinuousOn (bergFnReal r) (Ioi (max (-1) (-r⁻¹))) := by
  have hcont_c : ContinuousOn (fun x : ℝ ↦ bergFn r (x : ℂ)) (Ioi (max (-1) (-r⁻¹))) := by
    intro x hx
    have han : AnalyticAt ℂ (bergFn r) (x : ℂ) :=
      analyticOnNhd_bergFn hr (x : ℂ) (Or.inr (by simpa using mem_Ioi.mp hx))
    exact (han.continuousAt.comp Complex.continuous_ofReal.continuousAt).continuousWithinAt
  have hre := Complex.continuous_re.continuousOn.comp hcont_c (mapsTo_univ _ _)
  refine hre.congr fun x hx ↦ ?_
  dsimp only [Function.comp_apply]
  rw [bergFn_ofReal hr (mem_Ioi.mp hx), Complex.ofReal_re]

/-- As $x \to +\infty$, $f_r(x) \to 1$ for every $r > 0$. -/
theorem tendsto_bergFnReal_atTop {r : ℝ} (hr : 0 < r) :
    Tendsto (bergFnReal r) atTop (𝓝 1) := by
  have h2 : Tendsto (fun x : ℝ ↦ Real.log ((x⁻¹ + r) / (x⁻¹ + 1)) / Real.log (1 + x))
      atTop (𝓝 0) := by
    have hnum : Tendsto (fun x : ℝ ↦ Real.log ((x⁻¹ + r) / (x⁻¹ + 1))) atTop (𝓝 (Real.log r)) := by
      have harg : Tendsto (fun x : ℝ ↦ (x⁻¹ + r) / (x⁻¹ + 1)) atTop (𝓝 r) := by
        have ha : Tendsto (fun x : ℝ ↦ x⁻¹ + r) atTop (𝓝 (0 + r)) :=
          tendsto_inv_atTop_zero.add tendsto_const_nhds
        have hb : Tendsto (fun x : ℝ ↦ x⁻¹ + 1) atTop (𝓝 (0 + 1)) :=
          tendsto_inv_atTop_zero.add tendsto_const_nhds
        simpa [Pi.div_def] using ha.div hb (by norm_num : (0 : ℝ) + 1 ≠ 0)
      exact (Real.continuousAt_log hr.ne').tendsto.comp harg
    exact hnum.div_atTop
      (Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_left atTop 1 tendsto_id))
  refine (by simpa using tendsto_const_nhds (x := (1 : ℝ)) |>.add h2 :
      Tendsto (fun x : ℝ ↦ 1 + Real.log ((x⁻¹ + r) / (x⁻¹ + 1)) / Real.log (1 + x))
        atTop (𝓝 1)).congr' ?_
  filter_upwards [eventually_gt_atTop (max 1 r⁻¹)] with x hx
  have hx1 : 1 < x := lt_of_le_of_lt (le_max_left _ _) hx
  have hx0 : x ≠ 0 := by linarith
  have h1x_gt : 1 < 1 + x := by linarith
  have hlog_ne : Real.log (1 + x) ≠ 0 := (Real.log_pos h1x_gt).ne'
  have h1rx_pos : 0 < 1 + r * x := by positivity
  have h1x_pos : 0 < 1 + x := by positivity
  rw [bergFnReal_of_ne_zero r hx0]
  have hdiv_arg : (1 + r * x) / (1 + x) = (x⁻¹ + r) / (x⁻¹ + 1) := by
    field_simp [hx0]
  have hlog_eq : Real.log (1 + r * x) = Real.log (1 + x) + Real.log ((x⁻¹ + r) / (x⁻¹ + 1)) := by
    rw [← hdiv_arg, Real.log_div h1rx_pos.ne' h1x_pos.ne']
    ring
  rw [hlog_eq]; field_simp [hlog_ne]

/-! ### Complex Pick boundary analysis on $\mathbb{H}$ (`thm:min`, `eq:Ifr`, `eq:fr4`, `eq:fr5`) -/

/-- Exact imaginary part formula on $\mathbb{H}$ (Equation `\label{eq:Ifr}`):
$\mathrm{Im}\, f_r(z) = (\log|1 + z| \mathrm{Arg}(1 + r z) - \log|1 + r z| \mathrm{Arg}(1 + z)) /
(\log^2|1 + z| + \mathrm{Arg}^2(1 + z))$. -/
theorem im_bergFn_eq {r : ℝ} {z : ℂ} (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) :
    (bergFn r z).im =
      (Real.log ‖1 + z‖ * Complex.arg (1 + (r : ℂ) * z) -
          Real.log ‖1 + (r : ℂ) * z‖ * Complex.arg (1 + z)) /
        (Real.log ‖1 + z‖ ^ 2 + Complex.arg (1 + z) ^ 2) := by
  have hz_im : 0 < z.im := hz
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz_im
  rw [bergFn_of_ne_zero r hz0, Complex.div_im, Complex.log_re, Complex.log_im,
    Complex.log_re, Complex.log_im, Complex.normSq_apply, Complex.log_re, Complex.log_im]
  ring

/-- Along `cobounded ℂ ⊓ 𝓟 ℍ`, `bergFn r z → 1` for every $r > 0$. -/
theorem tendsto_bergFn_cobounded {r : ℝ} (hr : 0 < r) :
    Tendsto (bergFn r) (cobounded ℂ ⊓ 𝓟 UpperHalfPlane.upperHalfPlaneSet) (𝓝 1) := by
  have hnorm_inf : Tendsto (fun z : ℂ ↦ ‖1 + z‖) (cobounded ℂ) atTop := by
    rw [Filter.tendsto_atTop]
    intro b
    filter_upwards [(tendsto_norm_cobounded_atTop.eventually_gt_atTop (max b 0 + 1))] with z hz
    have htri : ‖z‖ - 1 ≤ ‖1 + z‖ := by
      have h := norm_add_le (1 + z) (-1 : ℂ)
      simpa [sub_eq_add_neg, add_assoc] using h
    linarith [le_max_left b 0]
  have hlog_inf : Tendsto (fun z : ℂ ↦ Real.log ‖1 + z‖) (cobounded ℂ) atTop :=
    Real.tendsto_log_atTop.comp hnorm_inf
  have hnorm_log_inf : Tendsto (fun z : ℂ ↦ ‖Complex.log (1 + z)‖) (cobounded ℂ) atTop := by
    refine tendsto_atTop_mono (fun z ↦ ?_) hlog_inf
    calc Real.log ‖1 + z‖ ≤ |(Complex.log (1 + z)).re| := by
            rw [Complex.log_re]; exact le_abs_self _
      _ ≤ ‖Complex.log (1 + z)‖ := Complex.abs_re_le_norm _
  have hinv_zero : Tendsto (fun z : ℂ ↦ (Complex.log (1 + z))⁻¹)
      (cobounded ℂ ⊓ 𝓟 UpperHalfPlane.upperHalfPlaneSet) (𝓝 0) := by
    have hinv_norm : Tendsto (fun z : ℂ ↦ ‖(Complex.log (1 + z))⁻¹‖) (cobounded ℂ) (𝓝 0) := by
      refine hnorm_log_inf.inv_tendsto_atTop.congr (fun z ↦ ?_)
      simp [norm_inv]
    exact tendsto_zero_iff_norm_tendsto_zero.mpr (hinv_norm.mono_left inf_le_left)
  have hdiff_bdd : ∃ C : ℝ, ∀ᶠ z in (cobounded ℂ ⊓ 𝓟 UpperHalfPlane.upperHalfPlaneSet),
      ‖Complex.log (1 + (r : ℂ) * z) - Complex.log (1 + z)‖ ≤ C := by
    let R0 : ℝ := max 2 (2 * r⁻¹)
    have hmem : {z : ℂ | R0 < ‖z‖ ∧ z ∈ UpperHalfPlane.upperHalfPlaneSet} ∈
        cobounded ℂ ⊓ 𝓟 UpperHalfPlane.upperHalfPlaneSet :=
      Filter.inter_mem_inf (tendsto_norm_cobounded_atTop.eventually_gt_atTop R0)
        (Filter.mem_principal_self _)
    refine ⟨(|Real.log (r / 4)| + |Real.log (4 * r)|) + 2 * Real.pi, ?_⟩
    filter_upwards [hmem] with z ⟨hR, _⟩
    have h2 : 2 < ‖z‖ := lt_of_le_of_lt (le_max_left _ _) hR
    have h2r : 2 * r⁻¹ < ‖z‖ := lt_of_le_of_lt (le_max_right _ _) hR
    have hz_ne : ‖z‖ ≠ 0 := by linarith
    have h1z_lo : ‖z‖ / 2 ≤ ‖1 + z‖ := by
      have h := norm_add_le (1 + z) (-1 : ℂ)
      have h1 : ‖z‖ - 1 ≤ ‖1 + z‖ := by simpa [sub_eq_add_neg, add_assoc] using h
      linarith
    have h1z_hi : ‖1 + z‖ ≤ 2 * ‖z‖ := by
      calc ‖1 + z‖ ≤ ‖(1 : ℂ)‖ + ‖z‖ := norm_add_le _ _
        _ = 1 + ‖z‖ := by rw [norm_one]
        _ ≤ 2 * ‖z‖ := by linarith
    have hn_rz : ‖(r : ℂ) * z‖ = r * ‖z‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
    have hr2 : 1 < r * ‖z‖ / 2 := by
      have hm := mul_lt_mul_of_pos_left h2r hr
      rw [mul_left_comm, mul_inv_cancel₀ hr.ne', mul_one] at hm
      linarith
    have h1rz_lo : r * ‖z‖ / 2 ≤ ‖1 + (r : ℂ) * z‖ := by
      have h := norm_add_le (1 + (r : ℂ) * z) (-1 : ℂ)
      have h1 : ‖(r : ℂ) * z‖ - 1 ≤ ‖1 + (r : ℂ) * z‖ := by
        simpa [sub_eq_add_neg, add_assoc] using h
      linarith
    have h1rz_hi : ‖1 + (r : ℂ) * z‖ ≤ 2 * (r * ‖z‖) := by
      calc ‖1 + (r : ℂ) * z‖ ≤ ‖(1 : ℂ)‖ + ‖(r : ℂ) * z‖ := norm_add_le _ _
        _ = 1 + r * ‖z‖ := by rw [norm_one, hn_rz]
        _ ≤ 2 * (r * ‖z‖) := by linarith
    have h1z_pos : 0 < ‖1 + z‖ := by linarith
    have h1rz_pos : 0 < ‖1 + (r : ℂ) * z‖ := by linarith
    have hdiv1 : r / 4 ≤ ‖1 + (r : ℂ) * z‖ / ‖1 + z‖ := by
      calc r / 4 = (r * ‖z‖ / 2) / (2 * ‖z‖) := by field_simp [hz_ne]; norm_num
        _ ≤ ‖1 + (r : ℂ) * z‖ / ‖1 + z‖ :=
          div_le_div₀ (by positivity) h1rz_lo h1z_pos h1z_hi
    have hdiv2 : ‖1 + (r : ℂ) * z‖ / ‖1 + z‖ ≤ 4 * r := by
      calc ‖1 + (r : ℂ) * z‖ / ‖1 + z‖ ≤ (2 * (r * ‖z‖)) / (‖z‖ / 2) :=
            div_le_div₀ (by positivity) h1rz_hi (by linarith) h1z_lo
        _ = 4 * r := by field_simp [hz_ne]; norm_num
    have hre_bnd : |Real.log ‖1 + (r : ℂ) * z‖ - Real.log ‖1 + z‖| ≤
        |Real.log (r / 4)| + |Real.log (4 * r)| := by
      rw [← Real.log_div h1rz_pos.ne' h1z_pos.ne', abs_le]
      have hlo : Real.log (r / 4) ≤ Real.log (‖1 + (r : ℂ) * z‖ / ‖1 + z‖) :=
        Real.log_le_log (by positivity) hdiv1
      have hhi : Real.log (‖1 + (r : ℂ) * z‖ / ‖1 + z‖) ≤ Real.log (4 * r) :=
        Real.log_le_log (div_pos h1rz_pos h1z_pos) hdiv2
      refine ⟨?_, ?_⟩
      · linarith [neg_abs_le (Real.log (r / 4)), abs_nonneg (Real.log (4 * r))]
      · linarith [le_abs_self (Real.log (4 * r)), abs_nonneg (Real.log (r / 4))]
    have him_bnd : |Complex.arg (1 + (r : ℂ) * z) - Complex.arg (1 + z)| ≤ 2 * Real.pi := by
      calc |Complex.arg (1 + (r : ℂ) * z) - Complex.arg (1 + z)|
          ≤ |Complex.arg (1 + (r : ℂ) * z)| + |Complex.arg (1 + z)| := abs_sub _ _
        _ ≤ Real.pi + Real.pi := add_le_add (Complex.abs_arg_le_pi _) (Complex.abs_arg_le_pi _)
        _ = 2 * Real.pi := by ring
    have hnorm := Complex.norm_le_abs_re_add_abs_im
      (Complex.log (1 + (r : ℂ) * z) - Complex.log (1 + z))
    rw [Complex.sub_re, Complex.sub_im, Complex.log_re, Complex.log_re,
      Complex.log_im, Complex.log_im] at hnorm
    linarith
  rcases hdiff_bdd with ⟨C, hC⟩
  have hmul_zero : Tendsto
      (fun z : ℂ ↦ (Complex.log (1 + (r : ℂ) * z) - Complex.log (1 + z)) *
        (Complex.log (1 + z))⁻¹)
      (cobounded ℂ ⊓ 𝓟 UpperHalfPlane.upperHalfPlaneSet) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_nhds]
    intro ε hε
    let δ : ℝ := ε / (max C 1)
    have hδ : 0 < δ := div_pos hε (by positivity)
    have hinv_ev := (Metric.tendsto_nhds.mp
      (tendsto_zero_iff_norm_tendsto_zero.mp hinv_zero)) δ hδ
    filter_upwards [hC, hinv_ev] with z hzC hzinv
    rw [Real.dist_eq, sub_zero, norm_mul, abs_of_nonneg (by positivity)]
    have hzinv' : ‖(Complex.log (1 + z))⁻¹‖ < δ := by
      simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hzinv
    have hmax_pos : 0 < max C 1 := by positivity
    calc ‖Complex.log (1 + (r : ℂ) * z) - Complex.log (1 + z)‖ * ‖(Complex.log (1 + z))⁻¹‖
        ≤ max C 1 * ‖(Complex.log (1 + z))⁻¹‖ :=
          mul_le_mul_of_nonneg_right (hzC.trans (le_max_left C 1)) (norm_nonneg _)
      _ < max C 1 * δ := mul_lt_mul_of_pos_left hzinv' hmax_pos
      _ = ε := by simp only [δ]; field_simp [hmax_pos.ne']
  have hev_ne : ∀ᶠ z : ℂ in cobounded ℂ ⊓ 𝓟 UpperHalfPlane.upperHalfPlaneSet,
      z ≠ 0 ∧ Complex.log (1 + z) ≠ 0 := by
    have hnorm_gt2 : ∀ᶠ z : ℂ in cobounded ℂ ⊓ 𝓟 UpperHalfPlane.upperHalfPlaneSet, 2 < ‖z‖ :=
      (tendsto_norm_cobounded_atTop.eventually_gt_atTop 2).filter_mono inf_le_left
    filter_upwards [hnorm_gt2] with z hz2
    have hz0 : z ≠ 0 := norm_pos_iff.mp (by linarith)
    refine ⟨hz0, fun hlog0 ↦ ?_⟩
    have h1z_tri : ‖z‖ - 1 ≤ ‖1 + z‖ := by
      have h := norm_add_le (1 + z) (-1 : ℂ)
      simpa [sub_eq_add_neg, add_assoc] using h
    have hre_pos : 0 < Real.log ‖1 + z‖ := Real.log_pos (by linarith)
    have hre_eq := congrArg Complex.re hlog0
    rw [Complex.log_re, Complex.zero_re] at hre_eq
    linarith
  refine (by simpa using tendsto_const_nhds (x := (1 : ℂ)) |>.add hmul_zero :
      Tendsto (fun z : ℂ ↦ 1 + (Complex.log (1 + (r : ℂ) * z) - Complex.log (1 + z)) *
        (Complex.log (1 + z))⁻¹)
        (cobounded ℂ ⊓ 𝓟 UpperHalfPlane.upperHalfPlaneSet) (𝓝 1)).congr' ?_
  filter_upwards [hev_ne] with z ⟨hz0, hlog0⟩
  rw [bergFn_of_ne_zero r hz0]
  field_simp [hlog0]
  ring

/-- Along $\mathbb{H}$, `Complex.arg z → 0` as $z \to t > 0$. -/
theorem tendsto_arg_nhdsWithin_upperHalfPlane_of_pos {t : ℝ} (ht : 0 < t) :
    Tendsto Complex.arg (𝓝[UpperHalfPlane.upperHalfPlaneSet] (t : ℂ)) (𝓝 0) := by
  have hcont : ContinuousAt Complex.arg (t : ℂ) :=
    Complex.continuousAt_arg (Complex.ofReal_mem_slitPlane.mpr ht)
  rw [show (0 : ℝ) = Complex.arg (t : ℂ) from (Complex.arg_ofReal_of_nonneg ht.le).symm]
  exact hcont.tendsto.mono_left nhdsWithin_le_nhds

/-- Along $\mathbb{H}$, `Complex.arg z → π` as $z \to t < 0$. -/
theorem tendsto_arg_nhdsWithin_upperHalfPlane_of_neg {t : ℝ} (ht : t < 0) :
    Tendsto Complex.arg (𝓝[UpperHalfPlane.upperHalfPlaneSet] (t : ℂ)) (𝓝 Real.pi) := by
  have hcont : ContinuousAt (fun z : ℂ ↦ Real.pi + Complex.arg (-z)) (t : ℂ) := by
    refine continuousAt_const.add ?_
    have hneg_slit : -(t : ℂ) ∈ Complex.slitPlane := by
      rw [← Complex.ofReal_neg]
      exact Complex.ofReal_mem_slitPlane.mpr (neg_pos.mpr ht)
    exact (Complex.continuousAt_arg hneg_slit).comp continuousAt_neg
  have hval : Real.pi + Complex.arg (-(t : ℂ)) = Real.pi := by
    rw [← Complex.ofReal_neg, Complex.arg_ofReal_of_nonneg (neg_nonneg.mpr ht.le), add_zero]
  rw [← hval]
  refine (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hz_im : 0 < z.im := hz
  rw [Complex.arg_neg_eq_arg_sub_pi_of_im_pos hz_im]
  ring

end Papers.arxiv_2402_08378

end

end
