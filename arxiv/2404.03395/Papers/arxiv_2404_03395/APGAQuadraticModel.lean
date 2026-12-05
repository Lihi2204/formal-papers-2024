module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guojie Hu, Qingqing Wu, Donghui Xu, Kui Xu,
   Jiangbo Si, Yunlong Cai, Naofal Al-Dhahir, "Movable Antennas-Assisted Secure Transmission
   Without Eavesdroppers' Instantaneous CSI", arXiv:2404.03395 (v1),
   https://arxiv.org/abs/2404.03395. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_03395.APGAGradients

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section IV-B APGA Quadratic Models, Stationarity, and Smoothness Estimates

This module formalizes the quadratic minorant models `apgaQuadModelW` and `apgaQuadModelX`
(Eq. (33)), the unit-sphere projection `sphereNormalize` (Step 5 of Algorithm 2), first-order
stationarity equivalences on the sphere and moving-antenna box region, general smooth
ascent/descent bounds on convex sets, and beam-gain smoothness estimates used in the APGA
Lipschitz proofs.

## Main declarations

- `Papers.arxiv_2404_03395.apgaQuadModelW`, `Papers.arxiv_2404_03395.apgaQuadModelX`,
  `Papers.arxiv_2404_03395.sphereNormalize`: Eq. (33) quadratic minorant models and
  unit-sphere normalization.
- `Papers.arxiv_2404_03395.apgaQuadModelW_ge_self`,
  `Papers.arxiv_2404_03395.apgaQuadModelX_ge_self`: projection dominance inequalities.
- `Papers.arxiv_2404_03395.boxProj_fixed_iff`,
  `Papers.arxiv_2404_03395.sphereNormalize_fixed_iff_orthogonal`,
  `Papers.arxiv_2404_03395.apgaInner_eq_zero_of_sphereNormalize_fixed`: first-order
  stationarity equivalences for projected gradient steps.
- `Papers.arxiv_2404_03395.sub_linear_ge_neg_half_lipschitz`,
  `Papers.arxiv_2404_03395.sub_linear_le_half_lipschitz`: smooth quadratic bounds on
  convex sets.
- `Papers.arxiv_2404_03395.abs_beamGain_sub_beamGain_le`,
  `Papers.arxiv_2404_03395.norm_gradWBeamGain_le`,
  `Papers.arxiv_2404_03395.norm_gradWBeamGain_sub_le`,
  `Papers.arxiv_2404_03395.norm_smul_sub_smul_le`: beam-gain and product Lipschitz
  estimates.

## Source correspondence

- `sourcefile_two_column_revised_v1.tex` (`arXiv:2404.03395v1`):
  - Section IV-B, Eq. (33) and Algorithm 2: `apgaQuadModelW`, `apgaQuadModelX`,
    `sphereNormalize`, and quadratic minorant/stationarity properties.
-/

public section

noncomputable section

namespace Papers.arxiv_2404_03395

open Filter InnerProductSpace Matrix Real Set
open scoped BigOperators NNReal Topology

/-! ### APGA quadratic minorant models, normalization, and stationarity (Eq. 33) -/

/-- Quadratic minorant model $Q_\delta(\mathbf{y}, \mathbf{x}; \mathbf{w})$ for the unit-sphere
beamforming update in Eq. (33). -/
@[expose] def apgaQuadModelW {N : ℕ} (delta : ℝ) (f : EuclideanSpace ℂ (Fin N) → ℝ)
    (g w y : EuclideanSpace ℂ (Fin N)) : ℝ :=
  f w + apgaInner g (y - w) - (1 / delta) * ‖y - w‖ ^ 2

/-- Definitional unfolding of `apgaQuadModelW`. -/
theorem apgaQuadModelW_def {N : ℕ} (delta : ℝ) (f : EuclideanSpace ℂ (Fin N) → ℝ)
    (g w y : EuclideanSpace ℂ (Fin N)) :
    apgaQuadModelW delta f g w y = f w + apgaInner g (y - w) - (1 / delta) * ‖y - w‖ ^ 2 :=
  rfl

/-- Evaluating `apgaQuadModelW` at `y = w` equals `f w`. -/
@[simp]
theorem apgaQuadModelW_self {N : ℕ} (delta : ℝ) (f : EuclideanSpace ℂ (Fin N) → ℝ)
    (g w : EuclideanSpace ℂ (Fin N)) : apgaQuadModelW delta f g w w = f w := by
  simp [apgaQuadModelW_def, apgaInner_def]

/-- Quadratic minorant model $Q_\delta(\mathbf{w}, \mathbf{y}; \mathbf{x})$ for the antenna
position update in Algorithm 2. -/
@[expose] def apgaQuadModelX {N : ℕ} (delta : ℝ) (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (g x y : EuclideanSpace ℝ (Fin N)) : ℝ :=
  f x + inner ℝ g (y - x) - (1 / delta) * ‖y - x‖ ^ 2

/-- Definitional unfolding of `apgaQuadModelX`. -/
theorem apgaQuadModelX_def {N : ℕ} (delta : ℝ) (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (g x y : EuclideanSpace ℝ (Fin N)) :
    apgaQuadModelX delta f g x y = f x + inner ℝ g (y - x) - (1 / delta) * ‖y - x‖ ^ 2 :=
  rfl

/-- Evaluating `apgaQuadModelX` at `y = x` equals `f x`. -/
@[simp]
theorem apgaQuadModelX_self {N : ℕ} (delta : ℝ) (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (g x : EuclideanSpace ℝ (Fin N)) : apgaQuadModelX delta f g x x = f x := by
  simp [apgaQuadModelX_def]

/-- Unit-sphere normalization $\mathbf{w} / \|\mathbf{w}\|$ (Step 5 of Algorithm 2). -/
@[expose] def sphereNormalize {N : ℕ} (w : EuclideanSpace ℂ (Fin N)) : EuclideanSpace ℂ (Fin N) :=
  ((1 / ‖w‖ : ℝ) : ℂ) • w

/-- Definitional unfolding of `sphereNormalize`. -/
theorem sphereNormalize_def {N : ℕ} (w : EuclideanSpace ℂ (Fin N)) :
    sphereNormalize w = ((1 / ‖w‖ : ℝ) : ℂ) • w := rfl

/-- `sphereNormalize w` has unit Euclidean norm whenever `w ≠ 0`. -/
theorem norm_sphereNormalize {N : ℕ} {w : EuclideanSpace ℂ (Fin N)} (hw : w ≠ 0) :
    ‖sphereNormalize w‖ = 1 := by
  rw [sphereNormalize_def, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  exact one_div_mul_cancel (norm_ne_zero_iff.mpr hw)

/-- `sphereNormalize` fixes unit vectors. -/
theorem sphereNormalize_eq_self {N : ℕ} {w : EuclideanSpace ℂ (Fin N)} (hw : ‖w‖ = 1) :
    sphereNormalize w = w := by
  simp [sphereNormalize_def, hw]

/-- Variational inequality for projecting `z` with `1 ≤ ‖z‖` onto the complex unit ball. -/
theorem re_inner_sub_sphereNormalize_le_zero {N : ℕ} {z y : EuclideanSpace ℂ (Fin N)}
    (hz : 1 ≤ ‖z‖) (hy : ‖y‖ ≤ 1) :
    (inner ℂ (z - sphereNormalize z) (y - sphereNormalize z)).re ≤ 0 := by
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  set u := sphereNormalize z
  have hu : ‖u‖ = 1 := norm_sphereNormalize hz0
  have hdiff : z - u = ((‖z‖ - 1 : ℝ) : ℂ) • u := by
    change z - ((1 / ‖z‖ : ℝ) : ℂ) • z = ((‖z‖ - 1 : ℝ) : ℂ) • (((1 / ‖z‖ : ℝ) : ℂ) • z)
    rw [smul_smul, ← Complex.ofReal_mul]
    have h1 : (‖z‖ - 1) * (1 / ‖z‖) = 1 - 1 / ‖z‖ := by
      have hnz : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz0
      field_simp [hnz]
    rw [h1, Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
  have hinner : (inner ℂ (z - u) (y - u)).re = (‖z‖ - 1) * ((inner ℂ u y).re - 1) := by
    rw [hdiff, inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul, inner_sub_right,
      Complex.sub_re, inner_self_eq_norm_sq_to_K]
    change (‖z‖ - 1) * ((inner ℂ u y).re - ((‖u‖ : ℂ) ^ 2).re) = _
    rw [← Complex.ofReal_pow, Complex.ofReal_re, hu, one_pow]
  have hcs : (inner ℂ u y).re ≤ 1 :=
    (Complex.re_le_norm _).trans ((norm_inner_le_norm u y).trans (by nlinarith [hu, hy]))
  rw [hinner]
  exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hz) (sub_nonpos.mpr hcs)

/-- Unit-ball inner-product maximization of `sphereNormalize z` for all `z ≠ 0`. -/
theorem re_inner_self_sub_sphereNormalize_le_zero {N : ℕ} {z y : EuclideanSpace ℂ (Fin N)}
    (hz : z ≠ 0) (hy : ‖y‖ ≤ 1) :
    (inner ℂ z (y - sphereNormalize z)).re ≤ 0 := by
  have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hnorm_u : (inner ℂ z (sphereNormalize z)).re = ‖z‖ := by
    rw [sphereNormalize_def, inner_smul_right, Complex.re_ofReal_mul, inner_self_eq_norm_sq_to_K]
    change (1 / ‖z‖) * ((‖z‖ : ℂ) ^ 2).re = ‖z‖
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
    field_simp [hnorm_pos.ne']
  have hcs : (inner ℂ z y).re ≤ ‖z‖ :=
    (Complex.re_le_norm _).trans ((norm_inner_le_norm z y).trans (by nlinarith [hnorm_pos]))
  rw [inner_sub_right, Complex.sub_re, hnorm_u]
  linarith

/-- Exact ascent margin of `apgaQuadModelW` at `w' = sphereNormalize (w + delta • g)`. -/
theorem apgaQuadModelW_sub_self_eq {N : ℕ} {delta : ℝ} (hdelta : delta ≠ 0)
    (f : EuclideanSpace ℂ (Fin N) → ℝ) {g w : EuclideanSpace ℂ (Fin N)}
    (hw : ‖w‖ = 1) (hz : w + delta • g ≠ 0) :
    apgaQuadModelW delta f g w (sphereNormalize (w + delta • g)) - f w =
      (‖w + delta • g‖ / delta) * ‖sphereNormalize (w + delta • g) - w‖ ^ 2 := by
  set z := w + delta • g
  set w' := sphereNormalize z
  have hw' : ‖w'‖ = 1 := norm_sphereNormalize hz
  have hdg : delta • g = z - w := by simp [z]
  have hinner_d : apgaInner g (w' - w) = (1 / delta) * apgaInner (z - w) (w' - w) := by
    have hsmul : g = (1 / delta) • (z - w) := by
      rw [← hdg, smul_smul, one_div_mul_cancel hdelta, one_smul]
    conv_lhs => rw [hsmul, ← apgaInnerLM_apply, apgaInnerLM_smul, smul_apply, smul_eq_mul,
      apgaInnerLM_apply]
  have hnorm_diff : ‖w' - w‖ ^ 2 = 2 - 2 * (inner ℂ w' w).re := by
    rw [norm_sub_sq (𝕜 := ℂ) w' w, hw', hw]
    change 1 ^ 2 - 2 * (inner ℂ w' w).re + 1 ^ 2 = _
    ring
  have hzw : (inner ℂ z (w' - w)).re = ‖z‖ - (inner ℂ z w).re := by
    have hzz : (inner ℂ z w').re = ‖z‖ := by
      rw [show w' = sphereNormalize z from rfl, sphereNormalize_def, inner_smul_right,
        Complex.re_ofReal_mul, inner_self_eq_norm_sq_to_K]
      change (1 / ‖z‖) * ((‖z‖ : ℂ) ^ 2).re = ‖z‖
      rw [← Complex.ofReal_pow, Complex.ofReal_re]
      field_simp [(norm_pos_iff.mpr hz).ne']
    rw [inner_sub_right, Complex.sub_re, hzz]
  have hzw_prod : (inner ℂ z w).re = ‖z‖ * (inner ℂ w' w).re := by
    have hz_smul : z = (‖z‖ : ℂ) • w' := by
      change z = (‖z‖ : ℂ) • (((1 / ‖z‖ : ℝ) : ℂ) • z)
      rw [smul_smul, ← Complex.ofReal_mul, mul_one_div_cancel (norm_ne_zero_iff.mpr hz),
        Complex.ofReal_one, one_smul]
    conv_lhs => rw [hz_smul, inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul]
  have hww' : 2 * (inner ℂ w (w' - w)).re + ‖w' - w‖ ^ 2 = 0 := by
    rw [inner_sub_right, Complex.sub_re, inner_self_eq_norm_sq_to_K]
    have hnormw : ((‖w‖ : ℂ) ^ 2).re = 1 := by
      rw [← Complex.ofReal_pow, Complex.ofReal_re, hw, one_pow]
    have hconj : (inner ℂ w w').re = (inner ℂ w' w).re := by
      rw [← inner_conj_symm w w', Complex.conj_re]
    change 2 * ((inner ℂ w w').re - ((‖w‖ : ℂ) ^ 2).re) + ‖w' - w‖ ^ 2 = 0
    rw [hnormw, hconj, hnorm_diff]
    ring
  have hnum : apgaInner (z - w) (w' - w) - ‖w' - w‖ ^ 2 = ‖z‖ * ‖w' - w‖ ^ 2 := by
    rw [apgaInner_def, inner_sub_left, Complex.sub_re, hzw, hzw_prod]
    have hmul : ‖z‖ * (2 - 2 * (inner ℂ w' w).re) = ‖z‖ * ‖w' - w‖ ^ 2 := by
      rw [hnorm_diff]
    linarith [hww', hmul]
  rw [apgaQuadModelW_def, add_sub_assoc, add_sub_cancel_left, hinner_d,
    ← mul_sub (1 / delta), hnum]
  ring

/-- Projection dominance for `apgaQuadModelW`: for `‖w‖ = 1`, `0 < delta`, and
`w + delta • g ≠ 0`, the quadratic minorant at `sphereNormalize (w + delta • g)` is at least
`f w`. -/
theorem apgaQuadModelW_ge_self {N : ℕ} {delta : ℝ} (hdelta : 0 < delta)
    (f : EuclideanSpace ℂ (Fin N) → ℝ) {g w : EuclideanSpace ℂ (Fin N)}
    (hw : ‖w‖ = 1) (hz : w + delta • g ≠ 0) :
    f w ≤ apgaQuadModelW delta f g w (sphereNormalize (w + delta • g)) := by
  have heq := apgaQuadModelW_sub_self_eq hdelta.ne' f hw hz
  have hpos : 0 ≤ (‖w + delta • g‖ / delta) * ‖sphereNormalize (w + delta • g) - w‖ ^ 2 :=
    mul_nonneg (div_nonneg (norm_nonneg _) hdelta.le) (sq_nonneg _)
  linarith

/-- If `‖w‖ = 1` and `|delta| * ‖g‖ < 1`, then `w + delta • g ≠ 0`. -/
theorem norm_add_smul_pos_of_small {N : ℕ} {delta : ℝ} {w g : EuclideanSpace ℂ (Fin N)}
    (hw : ‖w‖ = 1) (hsmall : |delta| * ‖g‖ < 1) :
    w + delta • g ≠ 0 := by
  intro hzero
  have h1 : (1 : ℝ) ≤ ‖w + delta • g‖ + |delta| * ‖g‖ := by
    calc (1 : ℝ) = ‖w‖ := hw.symm
      _ = ‖(w + delta • g) - delta • g‖ := by simp
      _ ≤ ‖w + delta • g‖ + ‖delta • g‖ := norm_sub_le _ _
      _ = ‖w + delta • g‖ + |delta| * ‖g‖ := by rw [norm_smul, Real.norm_eq_abs]
  rw [hzero, norm_zero, zero_add] at h1
  linarith

/-- Projection dominance for `apgaQuadModelX`: for `0 < delta` and `x ∈ movingRegion L dMin`,
`f x ≤ apgaQuadModelX delta f g x (boxProj L dMin (x + delta • g))`. -/
theorem apgaQuadModelX_ge_self {N : ℕ} {L dMin delta : ℝ} (hdelta : 0 < delta)
    (f : EuclideanSpace ℝ (Fin N) → ℝ) {g x : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ movingRegion L dMin) :
    f x ≤ apgaQuadModelX delta f g x (boxProj L dMin (x + delta • g)) := by
  set p := boxProj L dMin (x + delta • g)
  have hvi := inner_sub_boxProj_le_zero (x + delta • g) hx
  change inner ℝ ((x + delta • g) - p) (x - p) ≤ 0 at hvi
  have hrew : (x + delta • g) - p = delta • g - (p - x) := by abel
  have hneg : x - p = -(p - x) := by abel
  rw [hrew, hneg, inner_neg_right, inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq,
    conj_trivial] at hvi
  have hdiv : (1 / delta) * ‖p - x‖ ^ 2 ≤ inner ℝ g (p - x) := by
    have hmul := mul_le_mul_of_nonneg_left hvi (inv_nonneg.mpr hdelta.le)
    rw [mul_zero] at hmul
    have heq : delta⁻¹ * -(delta * inner ℝ g (p - x) - ‖p - x‖ ^ 2) =
        (1 / delta) * ‖p - x‖ ^ 2 - inner ℝ g (p - x) := by
      field_simp [hdelta.ne']
      ring
    linarith [hmul, heq]
  rw [apgaQuadModelX_def]
  linarith

/-- Nonemptiness of `movingRegion L dMin` implies `((N : ℝ) - 1) * dMin ≤ L`. -/
theorem le_of_mem_movingRegion {N : ℕ} (hN : 0 < N) {L dMin : ℝ}
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ movingRegion L dMin) :
    ((N : ℝ) - 1) * dMin ≤ L := by
  let i0 : Fin N := ⟨0, hN⟩
  have hlo : movingLower L dMin i0 ≤ movingUpper L dMin i0 := (hx i0).1.trans (hx i0).2
  have hdiff := movingUpper_sub_movingLower L dMin i0
  have hdiv : 0 ≤ (L - ((N : ℝ) - 1) * dMin) / (N : ℝ) := by linarith
  have hpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [le_div_iff₀ hpos, zero_mul, sub_nonneg] at hdiv
  exact hdiv

/-- First-order box stationarity equivalence: `boxProj L dMin (x + delta • g) = x` iff `g`
satisfies the outward normal-cone variational inequality at `x`. -/
theorem boxProj_fixed_iff {N : ℕ} {L dMin delta : ℝ} (hdelta : 0 < delta)
    {g x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ movingRegion L dMin) :
    boxProj L dMin (x + delta • g) = x ↔
      ∀ y ∈ movingRegion L dMin, inner ℝ g (y - x) ≤ 0 := by
  constructor
  · intro hfix y hy
    have hvi := inner_sub_boxProj_le_zero (x + delta • g) hy
    rw [hfix, add_sub_cancel_left, inner_smul_left, conj_trivial] at hvi
    nlinarith [hdelta, hvi]
  · intro hvi
    by_cases hN : N = 0
    · subst hN
      exact Subsingleton.elim _ _
    · have hL : ((N : ℝ) - 1) * dMin ≤ L :=
        le_of_mem_movingRegion (Nat.pos_of_ne_zero hN) hx
      set p := boxProj L dMin (x + delta • g)
      have hp : p ∈ movingRegion L dMin := boxProj_mem_movingRegion hL (x + delta • g)
      have hgp : inner ℝ g (p - x) ≤ 0 := hvi p hp
      have hproj := inner_sub_boxProj_le_zero (x + delta • g) hx
      change inner ℝ ((x + delta • g) - p) (x - p) ≤ 0 at hproj
      have hrew : (x + delta • g) - p = delta • g - (p - x) := by abel
      have hneg : x - p = -(p - x) := by abel
      rw [hrew, hneg, inner_neg_right, inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq,
        conj_trivial] at hproj
      have hsq : ‖p - x‖ ^ 2 ≤ 0 := by
        nlinarith [mul_nonpos_of_nonneg_of_nonpos hdelta.le hgp]
      have hzero : ‖p - x‖ = 0 := by nlinarith [norm_nonneg (p - x)]
      exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

/-- First-order sphere fixed-point characterization: for `‖w‖ = 1` and `0 < delta`,
`sphereNormalize (w + delta • g) = w` iff `g = (c : ℂ) • w` for some real `c` with
`0 < 1 + delta * c`. -/
theorem sphereNormalize_fixed_iff_orthogonal {N : ℕ} {delta : ℝ} (hdelta : 0 < delta)
    {w g : EuclideanSpace ℂ (Fin N)} (hw : ‖w‖ = 1) :
    sphereNormalize (w + delta • g) = w ↔
      ∃ c : ℝ, 0 < 1 + delta * c ∧ g = (c : ℂ) • w := by
  constructor
  · intro hfix
    set z := w + delta • g
    have hz : z ≠ 0 := by
      intro hzero
      have h0 : sphereNormalize z = 0 := by simp [sphereNormalize_def, hzero]
      rw [h0] at hfix
      rw [← hfix, norm_zero] at hw
      norm_num at hw
    have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hzw : z = (‖z‖ : ℂ) • w := by
      calc z = (‖z‖ : ℂ) • (((1 / ‖z‖ : ℝ) : ℂ) • z) := by
            rw [smul_smul, ← Complex.ofReal_mul, mul_one_div_cancel hz_pos.ne',
              Complex.ofReal_one, one_smul]
        _ = (‖z‖ : ℂ) • sphereNormalize z := rfl
        _ = (‖z‖ : ℂ) • w := by rw [hfix]
    have hdg : ((delta : ℝ) : ℂ) • g = ((‖z‖ - 1 : ℝ) : ℂ) • w := by
      have hsub : delta • g = z - w := by simp [z]
      calc ((delta : ℝ) : ℂ) • g = delta • g := rfl
        _ = z - w := hsub
        _ = (‖z‖ : ℂ) • w - w := by conv_lhs => rw [hzw]
        _ = (‖z‖ : ℂ) • w - (1 : ℂ) • w := by rw [one_smul]
        _ = ((‖z‖ - 1 : ℝ) : ℂ) • w := by rw [← sub_smul, Complex.ofReal_sub, Complex.ofReal_one]
    refine ⟨(‖z‖ - 1) / delta, ?_, ?_⟩
    · have hc : 1 + delta * ((‖z‖ - 1) / delta) = ‖z‖ := by field_simp [hdelta.ne']; ring
      linarith
    · calc g = (((1 / delta : ℝ) : ℂ) • (((delta : ℝ) : ℂ) • g)) := by
            rw [smul_smul, ← Complex.ofReal_mul, one_div_mul_cancel hdelta.ne', Complex.ofReal_one,
              one_smul]
        _ = (((1 / delta : ℝ) : ℂ) • (((‖z‖ - 1 : ℝ) : ℂ) • w)) := by rw [hdg]
        _ = (((‖z‖ - 1) / delta : ℝ) : ℂ) • w := by
            rw [smul_smul, ← Complex.ofReal_mul]; congr 2; ring
  · rintro ⟨c, hc, rfl⟩
    have hz : w + delta • ((c : ℂ) • w) = ((1 + delta * c : ℝ) : ℂ) • w := by
      have h1 : delta • ((c : ℂ) • w) = ((delta * c : ℝ) : ℂ) • w := by
        change ((delta : ℝ) : ℂ) • ((c : ℂ) • w) = _
        rw [smul_smul, ← Complex.ofReal_mul]
      rw [h1]
      calc w + ((delta * c : ℝ) : ℂ) • w
          = (1 : ℂ) • w + ((delta * c : ℝ) : ℂ) • w := by rw [one_smul]
        _ = ((1 + delta * c : ℝ) : ℂ) • w := by
            rw [← add_smul, Complex.ofReal_add, Complex.ofReal_one]
    rw [hz]
    have hnorm : ‖((1 + delta * c : ℝ) : ℂ) • w‖ = 1 + delta * c := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hc.le, hw, mul_one]
    rw [sphereNormalize_def, hnorm, smul_smul, ← Complex.ofReal_mul, one_div_mul_cancel hc.ne',
      Complex.ofReal_one, one_smul]

/-- Any fixed point of `sphereNormalize (w + delta • g) = w` satisfies first-order tangent-space
orthogonality `apgaInner g v = 0` for all vectors `v` tangent to the unit sphere at `w`. -/
theorem apgaInner_eq_zero_of_sphereNormalize_fixed {N : ℕ} {delta : ℝ} (hdelta : 0 < delta)
    {w g : EuclideanSpace ℂ (Fin N)} (hw : ‖w‖ = 1)
    (hfix : sphereNormalize (w + delta • g) = w) :
    ∀ v : EuclideanSpace ℂ (Fin N), (inner ℂ w v).re = 0 → apgaInner g v = 0 := by
  obtain ⟨c, -, rfl⟩ := (sphereNormalize_fixed_iff_orthogonal hdelta hw).1 hfix
  intro v hv
  rw [apgaInner_def, inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul, hv]
  ring

/-! ### General smooth ascent/descent lemma and explicit beam-gain smoothness estimates -/

/-- General real-normed-space smooth ascent quadratic minorant: if `f` has `L`-Lipschitz Fréchet
derivative `f'` on a convex set `S`, then
`f y ≥ f x + f' x (y - x) - (L / 2) * ‖y - x‖ ^ 2` for all `x, y ∈ S`. -/
theorem sub_linear_ge_neg_half_lipschitz {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} (hS : Convex ℝ S) {f : E → ℝ} {f' : E → E →L[ℝ] ℝ} {L : ℝ≥0}
    (hf : ∀ z ∈ S, HasFDerivAt f (f' z) z) (hf' : LipschitzOnWith L f' S)
    {x y : E} (hx : x ∈ S) (hy : y ∈ S) :
    f x + f' x (y - x) - ((L : ℝ) / 2) * ‖y - x‖ ^ 2 ≤ f y := by
  set d := y - x
  let γ : ℝ → E := fun t ↦ x + t • d
  have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ S := fun t ht ↦ by
    have hcomb : γ t = (1 - t) • x + t • y := by
      simp only [γ, d]
      module
    rw [hcomb]
    exact hS hx hy (sub_nonneg.mpr ht.2) ht.1 (by ring)
  let φ : ℝ → ℝ := fun t ↦ f (γ t) - t * f' x d + ((L : ℝ) / 2) * ‖d‖ ^ 2 * t ^ 2
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ d t := fun t ↦ by
    dsimp only [γ]
    simpa only [id_eq, one_smul] using ((hasDerivAt_id t).smul_const d).const_add x
  have hφ_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt φ (f' (γ t) d - f' x d + (L : ℝ) * ‖d‖ ^ 2 * t) t := fun t ht ↦ by
    have hfγ := (hf (γ t) (hγ_mem t ht)).comp_hasDerivAt t (hγ_deriv t)
    have hlin : HasDerivAt (fun s : ℝ ↦ s * f' x d) (1 * f' x d) t :=
      (hasDerivAt_id t).mul_const (f' x d)
    have hquad : HasDerivAt (fun s : ℝ ↦ ((L : ℝ) / 2) * ‖d‖ ^ 2 * s ^ 2)
        (((L : ℝ) / 2) * ‖d‖ ^ 2 * (2 * t)) t :=
      ((hasDerivAt_pow 2 t).const_mul (((L : ℝ) / 2) * ‖d‖ ^ 2)).congr_deriv (by norm_num)
    refine ((hfγ.fun_sub hlin).fun_add hquad).congr_deriv ?_
    ring
  have hcont : ContinuousOn φ (Icc (0 : ℝ) 1) :=
    fun t ht ↦ (hφ_deriv t ht).continuousAt.continuousWithinAt
  have hderiv_int : ∀ t ∈ interior (Icc (0 : ℝ) 1),
      HasDerivWithinAt φ (f' (γ t) d - f' x d + (L : ℝ) * ‖d‖ ^ 2 * t)
        (interior (Icc (0 : ℝ) 1)) t :=
    fun t ht ↦ (hφ_deriv t (interior_subset ht)).hasDerivWithinAt
  have hnonneg : ∀ t ∈ interior (Icc (0 : ℝ) 1),
      0 ≤ f' (γ t) d - f' x d + (L : ℝ) * ‖d‖ ^ 2 * t := fun t ht ↦ by
    have ht_icc : t ∈ Icc (0 : ℝ) 1 := interior_subset ht
    have hlip := (lipschitzOnWith_iff_norm_sub_le.mp hf') (hγ_mem t ht_icc) hx
    have hγ_sub : ‖γ t - x‖ = t * ‖d‖ := by
      simp only [γ, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_icc.1]
    have hbd : |f' (γ t) d - f' x d| ≤ (L : ℝ) * ‖d‖ ^ 2 * t := by
      calc |f' (γ t) d - f' x d| = ‖(f' (γ t) - f' x) d‖ := rfl
        _ ≤ ‖f' (γ t) - f' x‖ * ‖d‖ := (f' (γ t) - f' x).le_opNorm d
        _ ≤ ((L : ℝ) * ‖γ t - x‖) * ‖d‖ := mul_le_mul_of_nonneg_right hlip (norm_nonneg d)
        _ = (L : ℝ) * ‖d‖ ^ 2 * t := by rw [hγ_sub]; ring
    linarith [(abs_le.mp hbd).1]
  have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (0 : ℝ) 1) hcont
    hderiv_int hnonneg
  have hle := hmono (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  have hφ0 : φ 0 = f x := by simp [φ, γ]
  have hφ1 : φ 1 = f y - f' x d + ((L : ℝ) / 2) * ‖d‖ ^ 2 := by simp [φ, γ, d]
  linarith [hle, hφ0, hφ1]

/-- General real-normed-space smooth descent quadratic majorant: if `f` has `L`-Lipschitz Fréchet
derivative `f'` on a convex set `S`, then
`f y ≤ f x + f' x (y - x) + (L / 2) * ‖y - x‖ ^ 2` for all `x, y ∈ S`. -/
theorem sub_linear_le_half_lipschitz {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} (hS : Convex ℝ S) {f : E → ℝ} {f' : E → E →L[ℝ] ℝ} {L : ℝ≥0}
    (hf : ∀ z ∈ S, HasFDerivAt f (f' z) z) (hf' : LipschitzOnWith L f' S)
    {x y : E} (hx : x ∈ S) (hy : y ∈ S) :
    f y ≤ f x + f' x (y - x) + ((L : ℝ) / 2) * ‖y - x‖ ^ 2 := by
  have hneg : ∀ z ∈ S, HasFDerivAt (fun u ↦ -f u) (-f' z) z := fun z hz ↦ (hf z hz).neg
  have hlip : LipschitzOnWith L (fun z ↦ -f' z) S := by
    rw [lipschitzOnWith_iff_norm_sub_le]
    intro u hu v hv
    simpa only [neg_sub_neg, norm_sub_rev] using (lipschitzOnWith_iff_norm_sub_le.mp hf') hv hu
  have h := sub_linear_ge_neg_half_lipschitz hS hneg hlip hx hy
  simp only [neg_apply] at h
  linarith

/-- Expanded expression for `outageThreshold`. -/
theorem outageThreshold_eq {N : ℕ} (Pa sigmaSq Rs beta0 lam theta0 : ℝ)
    (w : EuclideanSpace ℂ (Fin N)) (x : EuclideanSpace ℝ (Fin N)) :
    outageThreshold Pa sigmaSq Rs beta0 lam theta0 w x =
      (sigmaSq / Pa) *
        (Pa * beamGain (mainChannel beta0 lam theta0 x) w / (sigmaSq * (2 : ℝ) ^ Rs) +
          1 / (2 : ℝ) ^ Rs - 1) := rfl

/-- Simplified expression for `outageThreshold` when `Pa ≠ 0` and `sigmaSq ≠ 0`. -/
theorem outageThreshold_eq_simp {N : ℕ} {Pa sigmaSq : ℝ} (hPa : Pa ≠ 0)
    (hsig : sigmaSq ≠ 0) (Rs beta0 lam theta0 : ℝ) (w : EuclideanSpace ℂ (Fin N))
    (x : EuclideanSpace ℝ (Fin N)) :
    outageThreshold Pa sigmaSq Rs beta0 lam theta0 w x =
      beamGain (mainChannel beta0 lam theta0 x) w / (2 : ℝ) ^ Rs +
        (sigmaSq / Pa) * (1 / (2 : ℝ) ^ Rs - 1) := by
  have h2 : (2 : ℝ) ^ Rs ≠ 0 := (Real.rpow_pos_of_pos two_pos Rs).ne'
  rw [outageThreshold_eq]
  field_simp [hPa, hsig, h2]
  ring

/-- Uniform Euclidean norm-squared bound on `mainChannel beta0 lam theta0 x`. -/
theorem sum_normSq_mainChannel_le {N : ℕ} (beta0 lam theta0 : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    ∑ n : Fin N, ‖mainChannel beta0 lam theta0 x n‖ ^ 2 ≤ |beta0| * (N : ℝ) := by
  have h : ∀ n : Fin N, ‖mainChannel beta0 lam theta0 x n‖ ^ 2 ≤ |beta0| := fun n ↦ by
    rw [mainChannel_apply, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_steeringVec_apply, mul_one, Real.sq_sqrt']
    rcases le_or_gt 0 beta0 with hb | hb
    · rw [max_eq_left hb, abs_of_nonneg hb]
    · rw [max_eq_right hb.le]; exact abs_nonneg _
  calc ∑ n : Fin N, ‖mainChannel beta0 lam theta0 x n‖ ^ 2
      ≤ ∑ _ : Fin N, |beta0| := Finset.sum_le_sum fun n _ ↦ h n
    _ = |beta0| * (N : ℝ) := by simp [mul_comm]

private theorem norm_dotProduct_sq_le {N : ℕ} (h : Fin N → ℂ) (v : EuclideanSpace ℂ (Fin N)) :
    ‖h ⬝ᵥ (v : Fin N → ℂ)‖ ^ 2 ≤ (∑ n : Fin N, ‖h n‖ ^ 2) * ‖v‖ ^ 2 := by
  simpa only [beamGain_def] using beamGain_le_sum_normSq_mul_normSq h v

/-- Lipschitz bound on `w ↦ beamGain h w` over the closed unit ball `‖w‖ ≤ 1`. -/
theorem abs_beamGain_sub_beamGain_le {N : ℕ} {h : Fin N → ℂ} {C : ℝ}
    (hC : ∑ n : Fin N, ‖h n‖ ^ 2 ≤ C) {w₁ w₂ : EuclideanSpace ℂ (Fin N)}
    (hw₁ : ‖w₁‖ ≤ 1) (hw₂ : ‖w₂‖ ≤ 1) :
    |beamGain h w₁ - beamGain h w₂| ≤ 2 * C * ‖w₁ - w₂‖ := by
  have hC0 : 0 ≤ C := (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).trans hC
  have hS1 : ‖h ⬝ᵥ (w₁ : Fin N → ℂ)‖ ^ 2 ≤ C := by
    calc ‖h ⬝ᵥ (w₁ : Fin N → ℂ)‖ ^ 2 ≤ (∑ n, ‖h n‖ ^ 2) * ‖w₁‖ ^ 2 := norm_dotProduct_sq_le h w₁
      _ ≤ C * 1 := mul_le_mul hC (by nlinarith [norm_nonneg w₁]) (sq_nonneg _) hC0
      _ = C := mul_one C
  have hS2 : ‖h ⬝ᵥ (w₂ : Fin N → ℂ)‖ ^ 2 ≤ C := by
    calc ‖h ⬝ᵥ (w₂ : Fin N → ℂ)‖ ^ 2 ≤ (∑ n, ‖h n‖ ^ 2) * ‖w₂‖ ^ 2 := norm_dotProduct_sq_le h w₂
      _ ≤ C * 1 := mul_le_mul hC (by nlinarith [norm_nonneg w₂]) (sq_nonneg _) hC0
      _ = C := mul_one C
  have hSdiff : ‖h ⬝ᵥ ((w₁ - w₂ : EuclideanSpace ℂ (Fin N)) : Fin N → ℂ)‖ ^ 2 ≤
      C * ‖w₁ - w₂‖ ^ 2 :=
    (norm_dotProduct_sq_le h (w₁ - w₂)).trans (mul_le_mul_of_nonneg_right hC (sq_nonneg _))
  have hsum_sq : (‖h ⬝ᵥ (w₁ : Fin N → ℂ)‖ + ‖h ⬝ᵥ (w₂ : Fin N → ℂ)‖) ^ 2 ≤ 4 * C := by
    nlinarith [sq_nonneg (‖h ⬝ᵥ (w₁ : Fin N → ℂ)‖ - ‖h ⬝ᵥ (w₂ : Fin N → ℂ)‖)]
  have hdot_sub : ‖h ⬝ᵥ (w₁ : Fin N → ℂ)‖ - ‖h ⬝ᵥ (w₂ : Fin N → ℂ)‖ ≤
      ‖h ⬝ᵥ ((w₁ - w₂ : EuclideanSpace ℂ (Fin N)) : Fin N → ℂ)‖ := by
    have hcoe : (w₁ : Fin N → ℂ) - (w₂ : Fin N → ℂ) =
        ((w₁ - w₂ : EuclideanSpace ℂ (Fin N)) : Fin N → ℂ) := rfl
    refine (norm_sub_norm_le _ _).trans_eq ?_
    rw [← dotProduct_sub, hcoe]
  have hdot_sub' : ‖h ⬝ᵥ (w₂ : Fin N → ℂ)‖ - ‖h ⬝ᵥ (w₁ : Fin N → ℂ)‖ ≤
      ‖h ⬝ᵥ ((w₁ - w₂ : EuclideanSpace ℂ (Fin N)) : Fin N → ℂ)‖ := by
    have hcoe : (w₁ : Fin N → ℂ) - (w₂ : Fin N → ℂ) =
        ((w₁ - w₂ : EuclideanSpace ℂ (Fin N)) : Fin N → ℂ) := rfl
    refine (norm_sub_norm_le _ _).trans_eq ?_
    rw [norm_sub_rev, ← dotProduct_sub, hcoe]
  have habs : |‖h ⬝ᵥ (w₁ : Fin N → ℂ)‖ - ‖h ⬝ᵥ (w₂ : Fin N → ℂ)‖| ≤
      ‖h ⬝ᵥ ((w₁ - w₂ : EuclideanSpace ℂ (Fin N)) : Fin N → ℂ)‖ :=
    abs_le.mpr ⟨by linarith, hdot_sub⟩
  have hprod_sq : |beamGain h w₁ - beamGain h w₂| ^ 2 ≤ (2 * C * ‖w₁ - w₂‖) ^ 2 := by
    rw [beamGain_def, beamGain_def, show ‖h ⬝ᵥ (w₁ : Fin N → ℂ)‖ ^ 2 - ‖h ⬝ᵥ (w₂ : Fin N → ℂ)‖ ^ 2 =
        (‖h ⬝ᵥ (w₁ : Fin N → ℂ)‖ + ‖h ⬝ᵥ (w₂ : Fin N → ℂ)‖) *
          (‖h ⬝ᵥ (w₁ : Fin N → ℂ)‖ - ‖h ⬝ᵥ (w₂ : Fin N → ℂ)‖) by ring,
      abs_mul, abs_of_nonneg (by positivity), mul_pow]
    have h1 : |‖h ⬝ᵥ (w₁ : Fin N → ℂ)‖ - ‖h ⬝ᵥ (w₂ : Fin N → ℂ)‖| ^ 2 ≤ C * ‖w₁ - w₂‖ ^ 2 :=
      (pow_le_pow_left₀ (abs_nonneg _) habs 2).trans hSdiff
    calc (‖h ⬝ᵥ (w₁ : Fin N → ℂ)‖ + ‖h ⬝ᵥ (w₂ : Fin N → ℂ)‖) ^ 2 *
          |‖h ⬝ᵥ (w₁ : Fin N → ℂ)‖ - ‖h ⬝ᵥ (w₂ : Fin N → ℂ)‖| ^ 2
        ≤ (4 * C) * (C * ‖w₁ - w₂‖ ^ 2) := mul_le_mul hsum_sq h1 (sq_nonneg _) (by positivity)
      _ = (2 * C * ‖w₁ - w₂‖) ^ 2 := by ring
  exact le_of_sq_le_sq hprod_sq (by positivity)

/-- Euclidean norm bound on `gradWBeamGain h v`. -/
theorem norm_gradWBeamGain_le {N : ℕ} {h : Fin N → ℂ} {C : ℝ}
    (hC : ∑ n : Fin N, ‖h n‖ ^ 2 ≤ C) (v : EuclideanSpace ℂ (Fin N)) :
    ‖gradWBeamGain h v‖ ≤ C * ‖v‖ := by
  have hC0 : 0 ≤ C := (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).trans hC
  have hsq : ‖gradWBeamGain h v‖ ^ 2 ≤ (C * ‖v‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq (𝕜 := ℂ)]
    have hterm : ∀ n : Fin N, ‖gradWBeamGain h v n‖ ^ 2 =
        ‖h n‖ ^ 2 * ‖h ⬝ᵥ (v : Fin N → ℂ)‖ ^ 2 := fun n ↦ by
      rw [gradWBeamGain_apply, norm_mul, norm_star, mul_pow]
    simp_rw [hterm, ← Finset.sum_mul]
    calc (∑ n : Fin N, ‖h n‖ ^ 2) * ‖h ⬝ᵥ (v : Fin N → ℂ)‖ ^ 2
        ≤ C * ((∑ n : Fin N, ‖h n‖ ^ 2) * ‖v‖ ^ 2) :=
          mul_le_mul hC (norm_dotProduct_sq_le h v) (sq_nonneg _) hC0
      _ ≤ C * (C * ‖v‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hC (sq_nonneg _)) hC0
      _ = (C * ‖v‖) ^ 2 := by ring
  exact le_of_sq_le_sq hsq (by positivity)

/-- Lipschitz bound on `w ↦ gradWBeamGain h w`. -/
theorem norm_gradWBeamGain_sub_le {N : ℕ} {h : Fin N → ℂ} {C : ℝ}
    (hC : ∑ n : Fin N, ‖h n‖ ^ 2 ≤ C) (w₁ w₂ : EuclideanSpace ℂ (Fin N)) :
    ‖gradWBeamGain h w₁ - gradWBeamGain h w₂‖ ≤ C * ‖w₁ - w₂‖ := by
  have heq : gradWBeamGain h w₁ - gradWBeamGain h w₂ = gradWBeamGain h (w₁ - w₂) := by
    ext n
    have hcoe : (w₁ : Fin N → ℂ) - (w₂ : Fin N → ℂ) =
        ((w₁ - w₂ : EuclideanSpace ℂ (Fin N)) : Fin N → ℂ) := rfl
    simp only [PiLp.sub_apply, gradWBeamGain_apply, ← mul_sub, ← dotProduct_sub, hcoe]
  rw [heq]
  exact norm_gradWBeamGain_le hC (w₁ - w₂)

/-- Product-rule Lipschitz bound for `‖a • u - b • v‖`. -/
theorem norm_smul_sub_smul_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} {u v : E} {Ma La Mv Lv d : ℝ} (hLa : 0 ≤ La) (hMa : 0 ≤ Ma) (hd : 0 ≤ d)
    (hb : |b| ≤ Ma) (hab : |a - b| ≤ La * d)
    (hu : ‖u‖ ≤ Mv) (huv : ‖u - v‖ ≤ Lv * d) :
    ‖a • u - b • v‖ ≤ (La * Mv + Ma * Lv) * d := by
  have heq : a • u - b • v = (a - b) • u + b • (u - v) := by rw [sub_smul, smul_sub]; abel
  rw [heq]
  have h1 : |a - b| * ‖u‖ ≤ (La * d) * Mv :=
    mul_le_mul hab hu (norm_nonneg _) (mul_nonneg hLa hd)
  have h2 : |b| * ‖u - v‖ ≤ Ma * (Lv * d) :=
    mul_le_mul hb huv (norm_nonneg _) hMa
  calc ‖(a - b) • u + b • (u - v)‖
      ≤ ‖(a - b) • u‖ + ‖b • (u - v)‖ := norm_add_le _ _
    _ = |a - b| * ‖u‖ + |b| * ‖u - v‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ (La * d) * Mv + Ma * (Lv * d) := add_le_add h1 h2
    _ = (La * Mv + Ma * Lv) * d := by ring

end Papers.arxiv_2404_03395

end

end
