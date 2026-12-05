module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yulin Gong, Wenbo Li, Shiping Liu,
   "Discrete trace formulas and holomorphic functional calculus for the adjacency matrix of
   regular graphs", arXiv:2406.17505 (v3), https://arxiv.org/abs/2406.17505. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.NonBacktracking.ChebyshevPoly
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import TauCeti.Analysis.Complex.Laurent.Expansion

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Joukowsky Transform and Cauchy–Chebyshev Expansion

This module formalizes the complex-analytic core of Yulin Gong, Wenbo Li, and Shiping Liu,
*Discrete trace formulas and holomorphic functional calculus for the adjacency matrix of regular
graphs* (`arXiv:2406.17505v3`, Sections 2.4, 4, and 7; see
`Papers.arxiv_2406_17505.SpecialFunctionExpansions` for Section 6.1):

1. **Joukowsky transform and ellipse geometry** (Section 2.4 & Section 7):
   * `joukowsky` ($\mathcal{J}(z) = z + z^{-1}$) and the open Joukowsky ellipse
     `joukowskyEllipse ρ` ($\Omega(\rho)$).
   * Inversion symmetry `joukowskyEllipse_inv`, circle-to-ellipse bijection
     `bijOn_joukowsky_sphere`, and open annulus surjectivity `surjOn_joukowsky_annulus`.
2. **Annulus Cauchy integral invariance and Laurent expansion** (Section 7):
   * Radius independence `circleIntegral_mul_zpow_eq_of_differentiableOn_annulus`, annulus Laurent
     series `hasLaurentSeriesOnAnnulus_of_differentiableOn`, and circle radius inversion
     `circleIntegral_inv_radius`.
3. **Chebyshev contour coefficients and Cauchy–Chebyshev expansion** (Section 4 & Section 7):
   * `chebyshevContourCoeff` ($a_{r,q}(h)$), pointwise expansion
     `hasSum_chebyshevContourCoeff_mul_serreChebyshev`, and compact uniform convergence
     `tendstoUniformlyOn_chebyshevContourCoeff_mul_serreChebyshev` (Theorem 4.1).
   * Coefficient conversion identities `chebyshevContourCoeff_top_eq_sub` and
     `hasSum_chebyshevContourCoeff_natCast` (Proposition 4.1).
-/

public section

open Complex Filter MeasureTheory Metric Set Topology
open PaperLib PaperLib.Polynomial
open scoped Nat Real ENNReal

namespace Papers.arxiv_2406_17505

/-! ### 1. The Joukowsky transform and open Joukowsky ellipse -/

/-- The Joukowsky conformal map $\mathcal{J}(z) = z + z^{-1}$ on $\mathbb{C}$ (with $0 \mapsto 0$
under Mathlib's totalized inverse). -/
@[expose] noncomputable def joukowsky (z : ℂ) : ℂ := z + z⁻¹

/-- Explicit formula for `joukowsky`. -/
theorem joukowsky_def (z : ℂ) : joukowsky z = z + z⁻¹ := by rfl

/-- Inversion invariance $\mathcal{J}(z^{-1}) = \mathcal{J}(z)$. -/
@[simp]
theorem joukowsky_inv (z : ℂ) : joukowsky z⁻¹ = joukowsky z := by
  simp only [joukowsky_def, inv_inv, add_comm]

/-- Complex derivative of `joukowsky` at any nonzero $z \in \mathbb{C}$. -/
theorem hasDerivAt_joukowsky {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt joukowsky (1 - z⁻¹ ^ 2) z := by
  have h : HasDerivAt (fun w : ℂ ↦ w + w⁻¹) (1 + -z ^ (-2 : ℤ)) z :=
    (hasDerivAt_id' z).add (hasDerivAt_inv hz)
  refine h.congr_deriv ?_
  rw [zpow_neg, show z ^ (2 : ℤ) = z ^ 2 by norm_cast]; ring

/-- Complex differentiability of `joukowsky` at any nonzero $z \in \mathbb{C}$. -/
theorem differentiableAt_joukowsky {z : ℂ} (hz : z ≠ 0) :
    DifferentiableAt ℂ joukowsky z :=
  (hasDerivAt_joukowsky hz).differentiableAt

/-- The open Joukowsky ellipse $\Omega(\rho)$ for $\rho > 0$, $\rho \neq 1$. -/
def joukowskyEllipse (ρ : ℝ) : Set ℂ :=
  {w : ℂ | w.re ^ 2 / (ρ + ρ⁻¹) ^ 2 + w.im ^ 2 / (ρ - ρ⁻¹) ^ 2 < 1}

/-- Membership characterization of `joukowskyEllipse`. -/
theorem mem_joukowskyEllipse_iff {ρ : ℝ} {w : ℂ} :
    w ∈ joukowskyEllipse ρ ↔
      w.re ^ 2 / (ρ + ρ⁻¹) ^ 2 + w.im ^ 2 / (ρ - ρ⁻¹) ^ 2 < 1 := Iff.rfl

/-- Symmetry $\Omega(\rho^{-1}) = \Omega(\rho)$ of the open Joukowsky ellipse. -/
@[simp]
theorem joukowskyEllipse_inv (ρ : ℝ) : joukowskyEllipse ρ⁻¹ = joukowskyEllipse ρ := by
  ext w
  simp only [mem_joukowskyEllipse_iff, inv_inv]
  have h1 : ρ⁻¹ + ρ = ρ + ρ⁻¹ := add_comm _ _
  have h2 : (ρ⁻¹ - ρ) ^ 2 = (ρ - ρ⁻¹) ^ 2 := by ring
  rw [h1, h2]

/-- The open Joukowsky ellipse $\Omega(\rho)$ is an open subset of $\mathbb{C}$. -/
theorem isOpen_joukowskyEllipse (ρ : ℝ) : IsOpen (joukowskyEllipse ρ) := by
  have hcont : Continuous fun w : ℂ ↦
      w.re ^ 2 / (ρ + ρ⁻¹) ^ 2 + w.im ^ 2 / (ρ - ρ⁻¹) ^ 2 := by fun_prop
  exact isOpen_lt hcont continuous_const

/-- The origin $0$ lies in $\Omega(\rho)$ for every $\rho \in \mathbb{R}$. -/
theorem zero_mem_joukowskyEllipse (ρ : ℝ) : (0 : ℂ) ∈ joukowskyEllipse ρ := by
  simp [mem_joukowskyEllipse_iff]

private lemma add_inv_sq_lt_of_one_le_lt {r R : ℝ} (hr : 1 ≤ r) (hrR : r < R) :
    (r + r⁻¹) ^ 2 < (R + R⁻¹) ^ 2 := by
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  have hR_pos : 0 < R := hr_pos.trans hrR
  have hdiff : (R + R⁻¹) - (r + r⁻¹) = (R - r) * (r * R - 1) / (r * R) := by
    field_simp [hr_pos.ne', hR_pos.ne']; ring
  have hpos : 0 < (R + R⁻¹) - (r + r⁻¹) := by
    rw [hdiff]
    exact div_pos (mul_pos (sub_pos.mpr hrR) (by nlinarith)) (mul_pos hr_pos hR_pos)
  have hsum_pos : 0 < r + r⁻¹ := by positivity
  nlinarith

private lemma sub_inv_sq_lt_of_one_le_lt {r R : ℝ} (hr : 1 ≤ r) (hrR : r < R) :
    (r - r⁻¹) ^ 2 < (R - R⁻¹) ^ 2 := by
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  have hR_pos : 0 < R := hr_pos.trans hrR
  have hdiff : (R - R⁻¹) - (r - r⁻¹) = (R - r) * (r * R + 1) / (r * R) := by
    field_simp [hr_pos.ne', hR_pos.ne']; ring
  have hpos : 0 < (R - R⁻¹) - (r - r⁻¹) := by
    rw [hdiff]
    exact div_pos (mul_pos (sub_pos.mpr hrR) (by positivity)) (mul_pos hr_pos hR_pos)
  have hr_nn : 0 ≤ r - r⁻¹ := by
    have : r⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hr
    linarith
  nlinarith

/-- Nestedness $\Omega(\rho_1) \subseteq \Omega(\rho_2)$ for $1 < \rho_1 \le \rho_2$. -/
theorem joukowskyEllipse_subset_joukowskyEllipse {ρ₁ ρ₂ : ℝ} (h1 : 1 < ρ₁) (h12 : ρ₁ ≤ ρ₂) :
    joukowskyEllipse ρ₁ ⊆ joukowskyEllipse ρ₂ := by
  rcases h12.eq_or_lt with rfl | hlt
  · exact Subset.rfl
  intro w hw
  rw [mem_joukowskyEllipse_iff] at hw ⊢
  have ha1 : 0 < (ρ₁ + ρ₁⁻¹) ^ 2 := by positivity
  have hb1 : 0 < (ρ₁ - ρ₁⁻¹) ^ 2 := by
    have : ρ₁⁻¹ < 1 := inv_lt_one_of_one_lt₀ h1
    exact sq_pos_of_pos (by linarith)
  have ha2 : (ρ₁ + ρ₁⁻¹) ^ 2 < (ρ₂ + ρ₂⁻¹) ^ 2 := add_inv_sq_lt_of_one_le_lt h1.le hlt
  have hb2 : (ρ₁ - ρ₁⁻¹) ^ 2 < (ρ₂ - ρ₂⁻¹) ^ 2 := sub_inv_sq_lt_of_one_le_lt h1.le hlt
  have hterm1 : w.re ^ 2 / (ρ₂ + ρ₂⁻¹) ^ 2 ≤ w.re ^ 2 / (ρ₁ + ρ₁⁻¹) ^ 2 :=
    div_le_div_of_nonneg_left (sq_nonneg _) ha1 ha2.le
  have hterm2 : w.im ^ 2 / (ρ₂ - ρ₂⁻¹) ^ 2 ≤ w.im ^ 2 / (ρ₁ - ρ₁⁻¹) ^ 2 :=
    div_le_div_of_nonneg_left (sq_nonneg _) hb1 hb2.le
  linarith

private lemma joukowsky_re_im_of_norm_eq {z : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hz : ‖z‖ = ρ) :
    (joukowsky z).re = z.re * (ρ + ρ⁻¹) / ρ ∧
      (joukowsky z).im = z.im * (ρ - ρ⁻¹) / ρ := by
  have hnsq : Complex.normSq z = ρ ^ 2 := by
    rw [Complex.normSq_eq_norm_sq, hz]
  have hinv_re : (z⁻¹).re = z.re / ρ ^ 2 := by
    rw [Complex.inv_re, hnsq]
  have hinv_im : (z⁻¹).im = -z.im / ρ ^ 2 := by
    rw [Complex.inv_im, hnsq]
  refine ⟨?_, ?_⟩
  · simp only [joukowsky_def, Complex.add_re, hinv_re]
    field_simp [hρ.ne']
  · simp only [joukowsky_def, Complex.add_im, hinv_im]
    field_simp [hρ.ne']; ring

/-- For $\rho > 0$ and $\rho \neq 1$, the Joukowsky transform maps the circle $|z| = \rho$
bijectively onto the ellipse
$\{w \in \mathbb{C} : (\mathrm{Re}\,w)^2/(\rho+\rho^{-1})^2 +
(\mathrm{Im}\,w)^2/(\rho-\rho^{-1})^2 = 1\}$. -/
theorem bijOn_joukowsky_sphere {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≠ 1) :
    Set.BijOn joukowsky (Metric.sphere 0 ρ)
      {w : ℂ | w.re ^ 2 / (ρ + ρ⁻¹) ^ 2 + w.im ^ 2 / (ρ - ρ⁻¹) ^ 2 = 1} := by
  have ha_ne : ρ + ρ⁻¹ ≠ 0 := by positivity
  have hb_ne : ρ - ρ⁻¹ ≠ 0 := by
    intro h
    have hsq : ρ ^ 2 = 1 := by field_simp [hρ0.ne'] at h; linarith
    exact hρ1 (by nlinarith)
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    rw [mem_sphere_zero_iff_norm] at hz
    obtain ⟨hre, him⟩ := joukowsky_re_im_of_norm_eq hρ0 hz
    have hnsq : z.re ^ 2 + z.im ^ 2 = ρ ^ 2 := by
      have := Complex.normSq_apply z
      rw [Complex.normSq_eq_norm_sq, hz] at this
      linarith
    simp only [mem_ofPred_eq, hre, him]
    have hterm1 : (z.re * (ρ + ρ⁻¹) / ρ) ^ 2 / (ρ + ρ⁻¹) ^ 2 = z.re ^ 2 / ρ ^ 2 := by
      rw [div_pow, mul_pow, div_div]
      exact mul_div_mul_right (z.re ^ 2) (ρ ^ 2) (sq_pos_of_pos (by positivity)).ne'
    have hterm2 : (z.im * (ρ - ρ⁻¹) / ρ) ^ 2 / (ρ - ρ⁻¹) ^ 2 = z.im ^ 2 / ρ ^ 2 := by
      rw [div_pow, mul_pow, div_div]
      exact mul_div_mul_right (z.im ^ 2) (ρ ^ 2) (sq_pos_of_ne_zero hb_ne).ne'
    rw [hterm1, hterm2, ← add_div, hnsq, div_self (sq_pos_of_pos hρ0).ne']
  · intro z₁ hz₁ z₂ hz₂ heq
    rw [mem_sphere_zero_iff_norm] at hz₁ hz₂
    obtain ⟨hre₁, him₁⟩ := joukowsky_re_im_of_norm_eq hρ0 hz₁
    obtain ⟨hre₂, him₂⟩ := joukowsky_re_im_of_norm_eq hρ0 hz₂
    have hre_eq : z₁.re * (ρ + ρ⁻¹) / ρ = z₂.re * (ρ + ρ⁻¹) / ρ := by
      rw [← hre₁, ← hre₂, heq]
    have him_eq : z₁.im * (ρ - ρ⁻¹) / ρ = z₂.im * (ρ - ρ⁻¹) / ρ := by
      rw [← him₁, ← him₂, heq]
    apply Complex.ext
    · exact mul_right_cancel₀ ha_ne (div_left_inj₀ hρ0.ne' |>.mp hre_eq)
    · exact mul_right_cancel₀ hb_ne (div_left_inj₀ hρ0.ne' |>.mp him_eq)
  · intro w hw
    simp only [mem_ofPred_eq] at hw
    let z : ℂ := ⟨ρ * w.re / (ρ + ρ⁻¹), ρ * w.im / (ρ - ρ⁻¹)⟩
    have hnsq : Complex.normSq z = ρ ^ 2 := by
      rw [Complex.normSq_apply]
      dsimp [z]
      have hcalc : (ρ * w.re / (ρ + ρ⁻¹)) * (ρ * w.re / (ρ + ρ⁻¹)) +
          (ρ * w.im / (ρ - ρ⁻¹)) * (ρ * w.im / (ρ - ρ⁻¹)) =
          ρ ^ 2 * (w.re ^ 2 / (ρ + ρ⁻¹) ^ 2 + w.im ^ 2 / (ρ - ρ⁻¹) ^ 2) := by
        field_simp [ha_ne, hb_ne]
      rw [hcalc, hw, mul_one]
    have hnorm : ‖z‖ = ρ := by
      rw [Complex.norm_def, hnsq, Real.sqrt_sq hρ0.le]
    obtain ⟨hre, him⟩ := joukowsky_re_im_of_norm_eq hρ0 hnorm
    refine ⟨z, mem_sphere_zero_iff_norm.mpr hnorm, Complex.ext ?_ ?_⟩
    · rw [hre]; dsimp [z]
      rw [div_mul_cancel₀ (ρ * w.re) ha_ne, mul_div_cancel_left₀ w.re hρ0.ne']
    · rw [him]; dsimp [z]
      rw [div_mul_cancel₀ (ρ * w.im) hb_ne, mul_div_cancel_left₀ w.im hρ0.ne']

private lemma exists_joukowsky_of_im_zero {R : ℝ} (hR : 1 < R) {w : ℂ} (hw : w ∈ joukowskyEllipse R)
    (him : w.im = 0) : ∃ z : ℂ, 1 ≤ ‖z‖ ∧ ‖z‖ < R ∧ joukowsky z = w := by
  have hR_pos : 0 < R := zero_lt_one.trans hR
  rw [mem_joukowskyEllipse_iff, him] at hw
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, add_zero] at hw
  have ha_pos : 0 < R + R⁻¹ := by positivity
  have hre_lt : |w.re| < R + R⁻¹ := by
    have hsq : |w.re| ^ 2 < (R + R⁻¹) ^ 2 := by
      rw [sq_abs]
      exact (div_lt_one (sq_pos_of_pos ha_pos)).mp hw
    nlinarith [abs_nonneg w.re]
  by_cases hx2 : |w.re| ≤ 2
  · have hxh : (w.re / 2) ^ 2 ≤ 1 := by nlinarith [abs_le.mp hx2]
    let z : ℂ := ⟨w.re / 2, Real.sqrt (1 - (w.re / 2) ^ 2)⟩
    have hy_sq : Real.sqrt (1 - (w.re / 2) ^ 2) ^ 2 = 1 - (w.re / 2) ^ 2 :=
      Real.sq_sqrt (by linarith)
    have hnsq : Complex.normSq z = 1 := by rw [Complex.normSq_apply]; dsimp [z]; nlinarith
    have hnorm : ‖z‖ = 1 := by rw [Complex.norm_def, hnsq, Real.sqrt_one]
    have hj : joukowsky z = w := by
      apply Complex.ext
      · simp [joukowsky_def, z, Complex.inv_re, hnsq]
      · simp [joukowsky_def, z, Complex.inv_im, hnsq, him]
    exact ⟨z, hnorm.ge, hnorm ▸ hR, hj⟩
  · push Not at hx2
    have hdisc : 0 < w.re ^ 2 - 4 := by
      have : (2 : ℝ) ^ 2 < |w.re| ^ 2 := pow_lt_pow_left₀ hx2 (by positivity) two_ne_zero
      rw [sq_abs] at this; linarith
    let s : ℝ := Real.sqrt (w.re ^ 2 - 4)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hdisc
    have hs_sq : s ^ 2 = w.re ^ 2 - 4 := Real.sq_sqrt hdisc.le
    let r : ℝ := (|w.re| + s) / 2
    have hr1 : 1 < r := by change 1 < (|w.re| + s) / 2; linarith
    have hr_pos : 0 < r := zero_lt_one.trans hr1
    have hrinv : r⁻¹ = (|w.re| - s) / 2 := inv_eq_of_mul_eq_one_right
      (by change ((|w.re| + s) / 2) * ((|w.re| - s) / 2) = 1; nlinarith [sq_abs w.re])
    have hr_sum : r + r⁻¹ = |w.re| := by
      rw [hrinv]; change (|w.re| + s) / 2 + (|w.re| - s) / 2 = |w.re|; ring
    have hr_lt_R : r < R := by
      have hdiff : (R - r) * (r * R - 1) = r * R * ((R + R⁻¹) - (r + r⁻¹)) := by
        field_simp [hr_pos.ne', hR_pos.ne']; ring
      have hpos : 0 < (R - r) * (r * R - 1) :=
        hdiff ▸ mul_pos (mul_pos hr_pos hR_pos) (by linarith [hr_sum, hre_lt])
      exact sub_pos.mp (pos_of_mul_pos_left hpos (sub_nonneg.mpr (by nlinarith)))
    rcases le_or_gt 0 w.re with hre0 | hre0
    · refine ⟨(r : ℂ), ?_, ?_, Complex.ext ?_ ?_⟩
      · simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos] using hr1.le
      · simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos] using hr_lt_R
      · simp [joukowsky_def, hr_sum, abs_of_nonneg hre0]
      · simp [joukowsky_def, him]
    · refine ⟨-(r : ℂ), ?_, ?_, Complex.ext ?_ ?_⟩
      · simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos] using hr1.le
      · simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos] using hr_lt_R
      · simp [joukowsky_def]; linarith [hr_sum, abs_of_neg hre0]
      · simp [joukowsky_def, him]

/-- Every point $w \in \Omega(R)$ ($R > 1$) is the Joukowsky image of some $z \in \mathbb{C}$ with
$1 \le \|z\| < R$. -/
theorem exists_norm_ge_one_joukowsky_eq {R : ℝ} (hR : 1 < R) {w : ℂ}
    (hw : w ∈ joukowskyEllipse R) :
    ∃ z : ℂ, 1 ≤ ‖z‖ ∧ ‖z‖ < R ∧ joukowsky z = w := by
  by_cases him : w.im = 0
  · exact exists_joukowsky_of_im_zero hR hw him
  have hR_pos : 0 < R := zero_lt_one.trans hR
  have hbR : 0 < R - R⁻¹ := by
    have : R⁻¹ < 1 := inv_lt_one_of_one_lt₀ hR
    linarith
  let ψ : ℝ → ℝ := fun r ↦
    w.re ^ 2 * ((r - r⁻¹) / (r + r⁻¹)) ^ 2 + w.im ^ 2 - (r - r⁻¹) ^ 2
  have hψ_cont : ContinuousOn ψ (Icc 1 R) := by
    fun_prop (disch := intro r hr; have hr0 : 0 < r := zero_lt_one.trans_le hr.1; positivity)
  have hψ1 : 0 ≤ ψ 1 := by
    dsimp [ψ]
    norm_num
    exact sq_nonneg w.im
  have hψR : ψ R < 0 := by
    rw [mem_joukowskyEllipse_iff] at hw
    dsimp [ψ]
    have hrew : (R - R⁻¹) ^ 2 * (w.re ^ 2 / (R + R⁻¹) ^ 2 + w.im ^ 2 / (R - R⁻¹) ^ 2 - 1) =
        w.re ^ 2 * ((R - R⁻¹) / (R + R⁻¹)) ^ 2 + w.im ^ 2 - (R - R⁻¹) ^ 2 := by
      rw [mul_sub, mul_add, mul_div_cancel₀ _ (sq_pos_of_pos hbR).ne', mul_one, div_pow]; ring
    rw [← hrew]
    exact mul_neg_of_pos_of_neg (sq_pos_of_pos hbR) (sub_neg.mpr hw)
  obtain ⟨r, ⟨hr1, hrR⟩, hψr⟩ := intermediate_value_Icc' hR.le hψ_cont ⟨hψR.le, hψ1⟩
  have hr_ne_one : r ≠ 1 := by
    rintro rfl
    dsimp [ψ] at hψr
    norm_num at hψr
    exact him hψr
  have hr_gt_one : 1 < r := lt_of_le_of_ne hr1 (Ne.symm hr_ne_one)
  have hr_lt_R : r < R := by
    refine lt_of_le_of_ne hrR ?_
    rintro rfl
    linarith
  have hr_pos : 0 < r := zero_lt_one.trans hr_gt_one
  have hbr : 0 < r - r⁻¹ := by
    have : r⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr_gt_one
    linarith
  have hw_sphere : w ∈ {u : ℂ | u.re ^ 2 / (r + r⁻¹) ^ 2 + u.im ^ 2 / (r - r⁻¹) ^ 2 = 1} := by
    simp only [mem_ofPred_eq]
    dsimp [ψ] at hψr
    have hmul : (r - r⁻¹) ^ 2 * (w.re ^ 2 / (r + r⁻¹) ^ 2 + w.im ^ 2 / (r - r⁻¹) ^ 2 - 1) = 0 := by
      have hrew : (r - r⁻¹) ^ 2 * (w.re ^ 2 / (r + r⁻¹) ^ 2 + w.im ^ 2 / (r - r⁻¹) ^ 2 - 1) =
          w.re ^ 2 * ((r - r⁻¹) / (r + r⁻¹)) ^ 2 + w.im ^ 2 - (r - r⁻¹) ^ 2 := by
        rw [mul_sub, mul_add, mul_div_cancel₀ _ (sq_pos_of_pos hbr).ne', mul_one, div_pow]; ring
      rw [hrew]; exact hψr
    have hzero : w.re ^ 2 / (r + r⁻¹) ^ 2 + w.im ^ 2 / (r - r⁻¹) ^ 2 - 1 = 0 :=
      (mul_eq_zero.mp hmul).resolve_left (sq_pos_of_pos hbr).ne'
    linarith
  obtain ⟨z, hz_mem, hz_eq⟩ := (bijOn_joukowsky_sphere hr_pos hr_ne_one).surjOn hw_sphere
  rw [mem_sphere_zero_iff_norm] at hz_mem
  exact ⟨z, hz_mem ▸ hr_gt_one.le, hz_mem ▸ hr_lt_R, hz_eq⟩

/-- **Annulus surjectivity**: for $R > 1$, the Joukowsky transform maps the open annulus
$\{z \in \mathbb{C} : R^{-1} < \|z\| < R\}$ onto $\Omega(R)$. -/
theorem surjOn_joukowsky_annulus {R : ℝ} (hR : 1 < R) :
    joukowsky '' {z : ℂ | R⁻¹ < ‖z‖ ∧ ‖z‖ < R} = joukowskyEllipse R := by
  have hR_pos : 0 < R := zero_lt_one.trans hR
  ext w
  simp only [mem_image, mem_ofPred_eq]
  constructor
  · rintro ⟨z, ⟨hz1, hz2⟩, rfl⟩
    set r : ℝ := ‖z‖
    have hr_pos : 0 < r := (inv_pos.mpr hR_pos).trans hz1
    by_cases hr1 : r = 1
    · have hr_sq : r ^ 2 = 1 := by rw [hr1, one_pow]
      have hnsq : Complex.normSq z = 1 := by
        rw [Complex.normSq_eq_norm_sq]
        exact hr_sq
      have hre : (joukowsky z).re = 2 * z.re := by
        simp [joukowsky_def, Complex.inv_re, hnsq]; ring
      have him : (joukowsky z).im = 0 := by
        simp [joukowsky_def, Complex.inv_im, hnsq]
      have hre_le : |z.re| ≤ 1 := hr1 ▸ Complex.abs_re_le_norm z
      have h2lt : (2 : ℝ) < R + R⁻¹ := by
        have hdiff : (R + R⁻¹) - 2 = (R - 1) ^ 2 / R := by
          rw [eq_div_iff hR_pos.ne', sub_mul, add_mul, inv_mul_cancel₀ hR_pos.ne']; ring
        have : 0 < (R - 1) ^ 2 / R := div_pos (sq_pos_of_pos (sub_pos.mpr hR)) hR_pos
        linarith
      rw [mem_joukowskyEllipse_iff, hre, him]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, add_zero]
      have hnum : (2 * z.re) ^ 2 ≤ 4 := by nlinarith [abs_le.mp hre_le]
      have hden : (4 : ℝ) < (R + R⁻¹) ^ 2 := by nlinarith
      exact (div_lt_one (by positivity)).mpr (lt_of_le_of_lt hnum hden)
    · have hw_on := (bijOn_joukowsky_sphere hr_pos hr1).mapsTo
        (mem_sphere_zero_iff_norm.mpr rfl)
      simp only [mem_ofPred_eq] at hw_on
      set r₀ : ℝ := max r r⁻¹
      have hr₀_gt1 : 1 < r₀ := by
        rcases lt_or_gt_of_ne hr1 with hlt | hgt
        · exact ((one_lt_inv₀ hr_pos).mpr hlt).trans_le (le_max_right _ _)
        · exact hgt.trans_le (le_max_left _ _)
      have hr₀_ltR : r₀ < R := by
        refine max_lt hz2 ?_
        have hinv : r⁻¹ < (R⁻¹)⁻¹ := inv_anti₀ (inv_pos.mpr hR_pos) hz1.le |>.lt_of_ne
          (fun h ↦ hz1.ne' (inv_injective h))
        simpa using hinv
      have ha_eq : (r₀ + r₀⁻¹) ^ 2 = (r + r⁻¹) ^ 2 := by
        rcases le_total r r⁻¹ with hle | hle
        · dsimp [r₀]; rw [max_eq_right hle, inv_inv, add_comm]
        · dsimp [r₀]; rw [max_eq_left hle]
      have hb_eq : (r₀ - r₀⁻¹) ^ 2 = (r - r⁻¹) ^ 2 := by
        rcases le_total r r⁻¹ with hle | hle
        · dsimp [r₀]; rw [max_eq_right hle, inv_inv]; ring
        · dsimp [r₀]; rw [max_eq_left hle]
      rw [mem_joukowskyEllipse_iff]
      have ha1 : 0 < (r + r⁻¹) ^ 2 := by positivity
      have hb1 : 0 < (r - r⁻¹) ^ 2 := by
        rw [← hb_eq]; exact sq_pos_of_pos (by
          have : r₀⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr₀_gt1; linarith)
      have ha2 : (r + r⁻¹) ^ 2 < (R + R⁻¹) ^ 2 :=
        ha_eq ▸ add_inv_sq_lt_of_one_le_lt hr₀_gt1.le hr₀_ltR
      have hb2 : (r - r⁻¹) ^ 2 < (R - R⁻¹) ^ 2 :=
        hb_eq ▸ sub_inv_sq_lt_of_one_le_lt hr₀_gt1.le hr₀_ltR
      have h1 : (joukowsky z).re ^ 2 / (R + R⁻¹) ^ 2 ≤ (joukowsky z).re ^ 2 / (r + r⁻¹) ^ 2 :=
        div_le_div_of_nonneg_left (sq_nonneg _) ha1 ha2.le
      have h2 : (joukowsky z).im ^ 2 / (R - R⁻¹) ^ 2 ≤ (joukowsky z).im ^ 2 / (r - r⁻¹) ^ 2 :=
        div_le_div_of_nonneg_left (sq_nonneg _) hb1 hb2.le
      by_cases hre0 : (joukowsky z).re = 0
      · have him_pos : 0 < (joukowsky z).im ^ 2 := by
          rw [hre0] at hw_on
          simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
            zero_add] at hw_on
          exact (div_eq_one_iff_eq hb1.ne').mp hw_on ▸ hb1
        have h2' : (joukowsky z).im ^ 2 / (R - R⁻¹) ^ 2 < (joukowsky z).im ^ 2 / (r - r⁻¹) ^ 2 :=
          div_lt_div_of_pos_left him_pos hb1 hb2
        linarith
      · have h1' : (joukowsky z).re ^ 2 / (R + R⁻¹) ^ 2 < (joukowsky z).re ^ 2 / (r + r⁻¹) ^ 2 :=
          div_lt_div_of_pos_left (sq_pos_of_ne_zero hre0) ha1 ha2
        linarith
  · intro hw
    obtain ⟨z, hz1, hz2, hzw⟩ := exists_norm_ge_one_joukowsky_eq hR hw
    exact ⟨z, ⟨(inv_lt_one_of_one_lt₀ hR).trans_le hz1, hz2⟩, hzw⟩

private lemma exists_strict_subellipse {R : ℝ} (hR : 1 < R) {K : Set ℂ} (hK : IsCompact K)
    (hK_sub : K ⊆ joukowskyEllipse R) :
    ∃ R₁ : ℝ, 1 < R₁ ∧ R₁ < R ∧ K ⊆ joukowskyEllipse R₁ := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨(1 + R) / 2, by linarith, by linarith, empty_subset _⟩
  let f : ℂ → ℝ := fun w ↦ w.re ^ 2 / (R + R⁻¹) ^ 2 + w.im ^ 2 / (R - R⁻¹) ^ 2
  have hf_cont : Continuous f := by fun_prop
  obtain ⟨w₀, hw₀K, hw₀_max⟩ := hK.exists_isMaxOn hKne hf_cont.continuousOn
  have hM_lt : f w₀ < 1 := hK_sub hw₀K
  have hM_nn : 0 ≤ f w₀ := by dsimp [f]; positivity
  have hR_pos : 0 < R := zero_lt_one.trans hR
  have hbR : 0 < R - R⁻¹ := by
    have : R⁻¹ < 1 := inv_lt_one_of_one_lt₀ hR; linarith
  let ratio : ℝ → ℝ := fun r ↦
    max ((R + R⁻¹) ^ 2 / (r + r⁻¹) ^ 2) ((R - R⁻¹) ^ 2 / (r - r⁻¹) ^ 2)
  have hratio_cont : ContinuousAt ratio R := by
    fun_prop (disch := positivity)
  have hratio_R : ratio R = 1 := by
    dsimp [ratio]
    rw [div_self (sq_pos_of_pos (by positivity)).ne', div_self (sq_pos_of_pos hbR).ne', max_self]
  have htend : Tendsto (fun r ↦ f w₀ * ratio r) (𝓝 R) (𝓝 (f w₀)) := by
    simpa [hratio_R] using tendsto_const_nhds.mul hratio_cont.tendsto
  have hev := Metric.tendsto_nhds.mp htend ((1 - f w₀) / 2) (by linarith)
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, hδ_prop⟩ := hev
  let R₁ : ℝ := max ((1 + R) / 2) (R - δ / 2)
  have hR₁_gt1 : 1 < R₁ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hR₁_ltR : R₁ < R := max_lt (by linarith) (by linarith)
  have hdist : dist R₁ R < δ := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hR₁_ltR)]
    have : R - δ / 2 ≤ R₁ := le_max_right _ _
    linarith
  have hprod_lt : f w₀ * ratio R₁ < 1 := by
    have h1 := hδ_prop hdist
    rw [Real.dist_eq] at h1
    linarith [(abs_lt.mp h1).2]
  have hbR₁ : 0 < R₁ - R₁⁻¹ := by
    have : R₁⁻¹ < 1 := inv_lt_one_of_one_lt₀ hR₁_gt1; linarith
  refine ⟨R₁, hR₁_gt1, hR₁_ltR, fun w hwK ↦ ?_⟩
  rw [mem_joukowskyEllipse_iff]
  have hrew : w.re ^ 2 / (R₁ + R₁⁻¹) ^ 2 + w.im ^ 2 / (R₁ - R₁⁻¹) ^ 2 =
      (w.re ^ 2 / (R + R⁻¹) ^ 2) * ((R + R⁻¹) ^ 2 / (R₁ + R₁⁻¹) ^ 2) +
        (w.im ^ 2 / (R - R⁻¹) ^ 2) * ((R - R⁻¹) ^ 2 / (R₁ - R₁⁻¹) ^ 2) := by
    have hR2 : R ^ 2 - 1 ≠ 0 := by nlinarith
    have hR₁2 : R₁ ^ 2 - 1 ≠ 0 := by nlinarith
    field_simp [(by positivity : (R + R⁻¹) ≠ 0), hbR.ne',
      (by positivity : (R₁ + R₁⁻¹) ≠ 0), hbR₁.ne', hR2, hR₁2]
  rw [hrew]
  have hle1 : (w.re ^ 2 / (R + R⁻¹) ^ 2) * ((R + R⁻¹) ^ 2 / (R₁ + R₁⁻¹) ^ 2) ≤
      (w.re ^ 2 / (R + R⁻¹) ^ 2) * ratio R₁ :=
    mul_le_mul_of_nonneg_left (le_max_left _ _) (div_nonneg (sq_nonneg _) (sq_nonneg _))
  have hle2 : (w.im ^ 2 / (R - R⁻¹) ^ 2) * ((R - R⁻¹) ^ 2 / (R₁ - R₁⁻¹) ^ 2) ≤
      (w.im ^ 2 / (R - R⁻¹) ^ 2) * ratio R₁ :=
    mul_le_mul_of_nonneg_left (le_max_right _ _) (div_nonneg (sq_nonneg _) (sq_nonneg _))
  have hratio_nn : 0 ≤ ratio R₁ := le_trans (by positivity) (le_max_left _ _)
  calc
    (w.re ^ 2 / (R + R⁻¹) ^ 2) * ((R + R⁻¹) ^ 2 / (R₁ + R₁⁻¹) ^ 2) +
        (w.im ^ 2 / (R - R⁻¹) ^ 2) * ((R - R⁻¹) ^ 2 / (R₁ - R₁⁻¹) ^ 2)
      ≤ f w * ratio R₁ := by dsimp [f]; linarith
    _ ≤ f w₀ * ratio R₁ := mul_le_mul_of_nonneg_right (hw₀_max hwK) hratio_nn
    _ < 1 := hprod_lt

/-! ### 2. Annulus Cauchy integral invariance and Laurent expansion -/

/-- **Annulus Cauchy integral invariance**: if `g : ℂ → ℂ` is holomorphic on the open annulus
`{z : ℂ | r₁ < ‖z‖ ∧ ‖z‖ < r₂}` (`0 < r₁ < r₂`), then `∮ z in C(0, s), g z * z ^ n` is
independent of `s ∈ (r₁, r₂)` for every `n : ℤ`. -/
theorem circleIntegral_mul_zpow_eq_of_differentiableOn_annulus {g : ℂ → ℂ} {r₁ r₂ s₁ s₂ : ℝ}
    (hr₁ : 0 < r₁) (hs₁ : s₁ ∈ Ioo r₁ r₂) (hs₂ : s₂ ∈ Ioo r₁ r₂)
    (hg : DifferentiableOn ℂ g {z : ℂ | r₁ < ‖z‖ ∧ ‖z‖ < r₂}) (n : ℤ) :
    ∮ z in C(0, s₁), g z * z ^ n = ∮ z in C(0, s₂), g z * z ^ n := by
  have hr₂ : 0 < r₂ := hr₁.trans (hs₁.1.trans hs₁.2)
  have hann : eball (0 : ℂ) (ENNReal.ofReal r₂) \ closedBall (0 : ℂ) r₁ =
      {z : ℂ | r₁ < ‖z‖ ∧ ‖z‖ < r₂} := by
    ext z
    simp only [Set.mem_sdiff, Metric.mem_eball, edist_dist, dist_zero_right, Metric.mem_closedBall,
      not_le, mem_ofPred_eq, ENNReal.ofReal_lt_ofReal_iff hr₂, and_comm]
  have hg' : DifferentiableOn ℂ g (eball (0 : ℂ) (ENNReal.ofReal r₂) \ closedBall (0 : ℂ) r₁) :=
    hann ▸ hg
  have hcoeff := TauCeti.circleLaurentCoeff_eq_of_differentiable_on_open_annulus_off_countable
    hr₁.le hs₁.1 hs₂.1
    ((ENNReal.ofReal_lt_ofReal_iff hr₂).mpr hs₁.2)
    ((ENNReal.ofReal_lt_ofReal_iff hr₂).mpr hs₂.2)
    countable_empty hg'.continuousOn
    (fun z hz ↦ (hg' z hz.1).differentiableAt
      ((isOpen_eball.sdiff isClosed_closedBall).mem_nhds hz.1))
    (-n - 1)
  simp only [TauCeti.circleLaurentCoeff_def, sub_zero, smul_eq_mul,
    show -(-n - 1) - 1 = n by ring, mul_comm _ (g _)] at hcoeff
  exact mul_left_cancel₀ (inv_ne_zero (by simp [Real.pi_ne_zero])) hcoeff

/-- **Laurent expansion on an open annulus**: if `g : ℂ → ℂ` is holomorphic on
`{z : ℂ | r₁ < ‖z‖ ∧ ‖z‖ < r₂}` (`0 < r₁ < r₂`) and `s ∈ (r₁, r₂)`, then `g` admits a convergent
Laurent series on the annulus with coefficients `TauCeti.circleLaurentCoeff g 0 s`. -/
theorem hasLaurentSeriesOnAnnulus_of_differentiableOn {g : ℂ → ℂ} {r₁ r₂ s : ℝ}
    (hr₁ : 0 < r₁) (hs : s ∈ Ioo r₁ r₂)
    (hg : DifferentiableOn ℂ g {z : ℂ | r₁ < ‖z‖ ∧ ‖z‖ < r₂}) :
    TauCeti.HasLaurentSeriesOnAnnulus g (TauCeti.circleLaurentCoeff g 0 s)
      0 r₁ (ENNReal.ofReal r₂) := by
  have hr₂ : 0 < r₂ := hr₁.trans (hs.1.trans hs.2)
  have hann : eball (0 : ℂ) (ENNReal.ofReal r₂) \ closedBall (0 : ℂ) r₁ =
      {z : ℂ | r₁ < ‖z‖ ∧ ‖z‖ < r₂} := by
    ext z
    simp only [Set.mem_sdiff, Metric.mem_eball, edist_dist, dist_zero_right, Metric.mem_closedBall,
      not_le, mem_ofPred_eq, ENNReal.ofReal_lt_ofReal_iff hr₂, and_comm]
  exact (hann ▸ hg).hasLaurentSeriesOnAnnulus hr₁.le hs.1
    ((ENNReal.ofReal_lt_ofReal_iff hr₂).mpr hs.2)

/-- Change of variables $z \mapsto u^{-1}$ on a circle $C(0, r)$ ($r > 0$). -/
theorem circleIntegral_inv_radius (F : ℂ → ℂ) {r : ℝ} (hr : 0 < r) :
    ∮ z in C(0, r), F z = ∮ u in C(0, r⁻¹), F u⁻¹ * u⁻¹ ^ 2 := by
  simp only [circleIntegral, deriv_circleMap, smul_eq_mul]
  have hcomp := intervalIntegral.integral_comp_sub_left
    (fun θ : ℝ ↦ ((circleMap 0 r θ) * I) * F (circleMap 0 r θ)) (2 * π)
    (a := (0 : ℝ)) (b := 2 * π)
  rw [sub_self, sub_zero] at hcomp
  rw [← hcomp]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  have hu_inv : (circleMap 0 r⁻¹ θ)⁻¹ = circleMap 0 r (2 * π - θ) := by
    simp only [circleMap, zero_add, mul_inv]
    push_cast
    rw [inv_inv, ← exp_neg]
    have hper : exp (-(↑θ * I)) = exp (((2 * π - θ : ℝ) : ℂ) * I) := by
      have harg : (((2 * π - θ : ℝ) : ℂ) * I) = -(↑θ * I) + 2 * ↑π * I := by
        push_cast; ring
      rw [harg, exp_add, exp_two_pi_mul_I, mul_one]
    rw [hper]
    push_cast
    rfl
  rw [hu_inv]
  have hderiv : circleMap 0 r (2 * π - θ) * I =
      (circleMap 0 r⁻¹ θ * I) * (circleMap 0 r (2 * π - θ)) ^ 2 := by
    have h1 : circleMap 0 r⁻¹ θ * circleMap 0 r (2 * π - θ) = 1 := by
      rw [← hu_inv, mul_inv_cancel₀ (circleMap_ne_center (inv_pos.mpr hr).ne')]
    calc
      circleMap 0 r (2 * π - θ) * I
        = (circleMap 0 r⁻¹ θ * circleMap 0 r (2 * π - θ)) *
            (circleMap 0 r (2 * π - θ) * I) := by rw [h1, one_mul]
      _ = (circleMap 0 r⁻¹ θ * I) * (circleMap 0 r (2 * π - θ)) ^ 2 := by ring
  rw [hderiv]; ring

/-! ### 3. Chebyshev contour coefficients and Cauchy–Chebyshev expansion (Theorem 4.1) -/

/-- The $r$-th Chebyshev contour coefficient $a_{r,q}(h)$ of a function
$h : \mathbb{C} \to \mathbb{C}$ with respect to the Serre–Chebyshev family $X_{r,q}$
($q \in \mathbb{N}^\infty$). -/
@[expose] noncomputable def chebyshevContourCoeff (q : ℕ∞) (h : ℂ → ℂ) (r : ℕ) : ℂ :=
  (2 * Real.pi * Complex.I)⁻¹ *
    ∮ ξ in C(0, 1),
      h (joukowsky ξ) * ξ ^ ((r : ℤ) - 1) *
        ((1 - ξ ^ 2) / (1 - Polynomial.serreParamInv ℂ q * ξ ^ 2))

/-- Unfolding lemma for `chebyshevContourCoeff`. -/
theorem chebyshevContourCoeff_def (q : ℕ∞) (h : ℂ → ℂ) (r : ℕ) :
    chebyshevContourCoeff q h r =
      (2 * Real.pi * Complex.I)⁻¹ *
        ∮ ξ in C(0, 1),
          h (joukowsky ξ) * ξ ^ ((r : ℤ) - 1) *
            ((1 - ξ ^ 2) / (1 - Polynomial.serreParamInv ℂ q * ξ ^ 2)) := by rfl

private lemma norm_serreParamInv_le_one (q : ℕ∞) :
    ‖Polynomial.serreParamInv ℂ q‖ ≤ 1 := by
  induction q using ENat.recTopCoe with
  | top => simp
  | coe n =>
    simp only [Polynomial.serreParamInv_natCast, norm_inv, Complex.norm_natCast]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · exact inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr hn)

private lemma norm_serreParamInv_le_half {q : ℕ∞} (hq : q ≠ 1) :
    ‖Polynomial.serreParamInv ℂ q‖ ≤ 1 / 2 := by
  induction q using ENat.recTopCoe with
  | top => simp
  | coe n =>
    simp only [Polynomial.serreParamInv_natCast, norm_inv, Complex.norm_natCast]
    rcases n with _ | _ | m
    · simp
    · exact absurd rfl hq
    · have hm : (2 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ m + 2)
      exact (inv_anti₀ (by norm_num : (0 : ℝ) < 2) hm).trans_eq (by norm_num)

private lemma one_sub_serreParamInv_mul_sq_ne_zero (q : ℕ∞) {ξ : ℂ} (hξ : ‖ξ‖ < 1) :
    1 - Polynomial.serreParamInv ℂ q * ξ ^ 2 ≠ 0 := by
  intro h0
  have h1 : ‖Polynomial.serreParamInv ℂ q * ξ ^ 2‖ = 1 := by
    simpa [norm_mul] using congr_arg Norm.norm (sub_eq_zero.mp h0).symm
  have h2 : ‖Polynomial.serreParamInv ℂ q * ξ ^ 2‖ < 1 := by
    rw [norm_mul, norm_pow]
    have hsq : ‖ξ‖ ^ 2 < 1 := by nlinarith [norm_nonneg ξ]
    calc
      ‖Polynomial.serreParamInv ℂ q‖ * ‖ξ‖ ^ 2 ≤ 1 * ‖ξ‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (norm_serreParamInv_le_one q) (sq_nonneg _)
      _ < 1 := by linarith
  linarith

private lemma one_sub_serreParamInv_mul_sq_ne_zero_of_ne_one {q : ℕ∞} (hq : q ≠ 1) {ξ : ℂ}
    (hξ : ‖ξ‖ < 5 / 4) :
    1 - Polynomial.serreParamInv ℂ q * ξ ^ 2 ≠ 0 := by
  intro h0
  have h1 : ‖Polynomial.serreParamInv ℂ q * ξ ^ 2‖ = 1 := by
    simpa [norm_mul] using congr_arg Norm.norm (sub_eq_zero.mp h0).symm
  have h2 : ‖Polynomial.serreParamInv ℂ q * ξ ^ 2‖ < 1 := by
    rw [norm_mul, norm_pow]
    have hsq : ‖ξ‖ ^ 2 < 25 / 16 := by nlinarith [norm_nonneg ξ]
    calc
      ‖Polynomial.serreParamInv ℂ q‖ * ‖ξ‖ ^ 2 ≤ (1 / 2) * ‖ξ‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (norm_serreParamInv_le_half hq) (sq_nonneg _)
      _ < 1 := by linarith
  linarith

private lemma differentiableOn_joukowsky_comp {R : ℝ} (hR : 1 < R) {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (joukowskyEllipse R)) :
    DifferentiableOn ℂ (fun ξ ↦ h (joukowsky ξ)) {ξ : ℂ | R⁻¹ < ‖ξ‖ ∧ ‖ξ‖ < R} := by
  have hR_pos : 0 < R := zero_lt_one.trans hR
  refine hh.comp (fun ξ hξ ↦ (differentiableAt_joukowsky ?_).differentiableWithinAt) ?_
  · exact norm_ne_zero_iff.mp ((inv_pos.mpr hR_pos).trans hξ.1).ne'
  · intro ξ hξ
    rw [← surjOn_joukowsky_annulus hR]
    exact mem_image_of_mem joukowsky hξ

private lemma chebyshevContourCoeff_one_eq_circleIntegral (h : ℂ → ℂ) (r : ℕ) :
    chebyshevContourCoeff 1 h r =
      (2 * Real.pi * Complex.I)⁻¹ * ∮ ξ in C(0, 1), h (joukowsky ξ) * ξ ^ ((r : ℤ) - 1) := by
  rw [chebyshevContourCoeff_def]
  congr 1
  refine circleIntegral.circleIntegral_congr_codiscreteWithin ?_ one_ne_zero
  rw [abs_of_pos zero_lt_one]
  have hcod : ({(1 : ℂ), -1} : Set ℂ)ᶜ ∈ codiscreteWithin (sphere (0 : ℂ) 1) := by
    refine mem_codiscreteWithin.mpr fun x _ ↦ Filter.disjoint_iff.mpr ?_
    have hv : {(1 : ℂ), -1} ∈ 𝓟 (sphere (0 : ℂ) 1 \ ({(1 : ℂ), -1} : Set ℂ)ᶜ) :=
      Filter.mem_principal.mpr fun y hy ↦ by
        simp only [Set.mem_sdiff, mem_compl_iff, not_not] at hy; exact hy.2
    by_cases hx1 : x = 1
    · subst hx1
      have hneg : ({(-1 : ℂ)} : Set ℂ)ᶜ ∈ 𝓝 (1 : ℂ) :=
        isClosed_singleton.isOpen_compl.mem_nhds
          (by simp only [mem_compl_iff, mem_singleton_iff]; norm_num)
      refine ⟨_, Filter.inter_mem (nhdsWithin_le_nhds hneg) self_mem_nhdsWithin, _, hv, ?_⟩
      rw [Set.disjoint_left]
      intro y hy1 hy2
      simp only [mem_inter_iff, mem_compl_iff, mem_singleton_iff, mem_insert_iff] at hy1 hy2
      rcases hy2 with rfl | rfl <;> tauto
    · by_cases hx2 : x = -1
      · subst hx2
        have hpos : ({(1 : ℂ)} : Set ℂ)ᶜ ∈ 𝓝 (-1 : ℂ) :=
          isClosed_singleton.isOpen_compl.mem_nhds
            (by simp only [mem_compl_iff, mem_singleton_iff]; norm_num)
        refine ⟨_, Filter.inter_mem (nhdsWithin_le_nhds hpos) self_mem_nhdsWithin, _, hv, ?_⟩
        rw [Set.disjoint_left]
        intro y hy1 hy2
        simp only [mem_inter_iff, mem_compl_iff, mem_singleton_iff, mem_insert_iff] at hy1 hy2
        rcases hy2 with rfl | rfl <;> tauto
      · have hopen : IsOpen ({(1 : ℂ), -1} : Set ℂ)ᶜ :=
          (isClosed_singleton.union isClosed_singleton).isOpen_compl
        have hmem : ({(1 : ℂ), -1} : Set ℂ)ᶜ ∈ 𝓝 x := by
          refine hopen.mem_nhds ?_
          simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
          exact ⟨hx1, hx2⟩
        exact ⟨_, nhdsWithin_le_nhds hmem, _, hv, disjoint_compl_left⟩
  filter_upwards [hcod] with ξ hξ
  simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hξ
  have hne : 1 - ξ ^ 2 ≠ 0 := by
    intro h0
    have hsq : (ξ - 1) * (ξ + 1) = 0 := by linear_combination -h0
    rcases mul_eq_zero.mp hsq with h1 | h2
    · exact hξ.1 (sub_eq_zero.mp h1)
    · exact hξ.2 (add_eq_zero_iff_eq_neg.mp h2)
  rw [Polynomial.serreParamInv_one, one_mul, div_self hne, mul_one]

private lemma chebyshevContourCoeff_eq_circleIntegral_of_mem_Ioo {R τ : ℝ} (hR : 1 < R)
    (hτ : τ ∈ Ioo R⁻¹ 1) {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h (joukowskyEllipse R))
    (q : ℕ∞) (r : ℕ) :
    chebyshevContourCoeff q h r =
      (2 * Real.pi * Complex.I)⁻¹ *
        ∮ ξ in C(0, τ),
          h (joukowsky ξ) * ((1 - ξ ^ 2) / (1 - Polynomial.serreParamInv ℂ q * ξ ^ 2)) *
            ξ ^ ((r : ℤ) - 1) := by
  have hR_pos : 0 < R := zero_lt_one.trans hR
  have hr₁_pos : 0 < R⁻¹ := inv_pos.mpr hR_pos
  have h1_mem : (1 : ℝ) ∈ Ioo R⁻¹ R := ⟨inv_lt_one_of_one_lt₀ hR, hR⟩
  have hτ_mem : τ ∈ Ioo R⁻¹ R := ⟨hτ.1, hτ.2.trans hR⟩
  by_cases hq1 : q = 1
  · subst hq1
    rw [chebyshevContourCoeff_one_eq_circleIntegral]
    congr 1
    rw [circleIntegral_mul_zpow_eq_of_differentiableOn_annulus hr₁_pos h1_mem hτ_mem
      (differentiableOn_joukowsky_comp hR hh) ((r : ℤ) - 1)]
    refine circleIntegral.integral_congr (hr₁_pos.trans hτ.1).le fun ξ hξ ↦ ?_
    rw [mem_sphere_zero_iff_norm] at hξ
    have hden : 1 - Polynomial.serreParamInv ℂ 1 * ξ ^ 2 ≠ 0 :=
      one_sub_serreParamInv_mul_sq_ne_zero 1 (hξ ▸ hτ.2)
    rw [Polynomial.serreParamInv_one, one_mul, div_self (by simpa using hden), mul_one]
  · set R₂ : ℝ := min R (5 / 4)
    have h1_mem' : (1 : ℝ) ∈ Ioo R⁻¹ R₂ :=
      ⟨inv_lt_one_of_one_lt₀ hR, lt_min hR (by norm_num)⟩
    have hτ_mem' : τ ∈ Ioo R⁻¹ R₂ :=
      ⟨hτ.1, lt_min (hτ.2.trans hR) (hτ.2.trans (by norm_num))⟩
    let g : ℂ → ℂ := fun ξ ↦
      h (joukowsky ξ) * ((1 - ξ ^ 2) / (1 - Polynomial.serreParamInv ℂ q * ξ ^ 2))
    have hg : DifferentiableOn ℂ g {ξ : ℂ | R⁻¹ < ‖ξ‖ ∧ ‖ξ‖ < R₂} := by
      refine (DifferentiableOn.mono (differentiableOn_joukowsky_comp hR hh) fun ξ hξ ↦ ?_).mul ?_
      · simp only [mem_ofPred_eq] at hξ ⊢
        exact ⟨hξ.1, hξ.2.trans_le (min_le_left _ _)⟩
      · refine DifferentiableOn.div
          ((differentiableOn_const (𝕜 := ℂ) (1 : ℂ)).sub (differentiableOn_id.pow 2))
          ((differentiableOn_const (𝕜 := ℂ) (1 : ℂ)).sub
            ((differentiableOn_const (𝕜 := ℂ) _).mul (differentiableOn_id.pow 2)))
          fun ξ hξ ↦ ?_
        simp only [mem_ofPred_eq] at hξ
        exact one_sub_serreParamInv_mul_sq_ne_zero_of_ne_one hq1
          (hξ.2.trans_le (min_le_right _ _))
    rw [chebyshevContourCoeff_def]
    congr 1
    have hcongr : (∮ ξ in C(0, 1),
        h (joukowsky ξ) * ξ ^ ((r : ℤ) - 1) *
          ((1 - ξ ^ 2) / (1 - Polynomial.serreParamInv ℂ q * ξ ^ 2))) =
        ∮ ξ in C(0, 1), g ξ * ξ ^ ((r : ℤ) - 1) := by
      refine circleIntegral.integral_congr zero_le_one fun ξ _ ↦ ?_
      dsimp [g]; ring
    rw [hcongr]
    exact circleIntegral_mul_zpow_eq_of_differentiableOn_annulus hr₁_pos h1_mem' hτ_mem' hg
      ((r : ℤ) - 1)

private lemma norm_chebyshevContourCoeff_le {R τ : ℝ} (hR : 1 < R) (hτ : τ ∈ Ioo R⁻¹ 1)
    {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h (joukowskyEllipse R)) (q : ℕ∞) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℕ, ‖chebyshevContourCoeff q h r‖ ≤ C * τ ^ r := by
  have hR_pos : 0 < R := zero_lt_one.trans hR
  have hτ_pos : 0 < τ := (inv_pos.mpr hR_pos).trans hτ.1
  let F : ℂ → ℂ := fun ξ ↦
    h (joukowsky ξ) * ((1 - ξ ^ 2) / (1 - Polynomial.serreParamInv ℂ q * ξ ^ 2))
  have hF_cont : ContinuousOn F (sphere (0 : ℂ) τ) := by
    have hsub : sphere (0 : ℂ) τ ⊆ {ξ : ℂ | R⁻¹ < ‖ξ‖ ∧ ‖ξ‖ < R} := fun ξ hξ ↦ by
      rw [mem_sphere_zero_iff_norm] at hξ
      exact ⟨hξ ▸ hτ.1, hξ ▸ hτ.2.trans hR⟩
    refine ((differentiableOn_joukowsky_comp hR hh).continuousOn.mono hsub).mul ?_
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun ξ hξ ↦ ?_
    rw [mem_sphere_zero_iff_norm] at hξ
    exact one_sub_serreParamInv_mul_sq_ne_zero q (hξ ▸ hτ.2)
  obtain ⟨C₀, hC₀⟩ := (isCompact_sphere (0 : ℂ) τ).exists_bound_of_continuousOn hF_cont
  set C : ℝ := max C₀ 0
  refine ⟨C, le_max_right _ _, fun r ↦ ?_⟩
  rw [chebyshevContourCoeff_eq_circleIntegral_of_mem_Ioo hR hτ hh q r]
  have hbound : ‖(2 * Real.pi * Complex.I)⁻¹ •
      ∮ ξ in C(0, τ), F ξ * ξ ^ ((r : ℤ) - 1)‖ ≤ τ * (C * τ ^ ((r : ℤ) - 1)) := by
    refine circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hτ_pos.le
      fun ξ hξ ↦ ?_
    rw [norm_mul, norm_zpow, mem_sphere_zero_iff_norm.mp hξ]
    exact mul_le_mul_of_nonneg_right ((hC₀ ξ hξ).trans (le_max_left _ _))
      (zpow_nonneg hτ_pos.le _)
  rw [smul_eq_mul] at hbound
  have hpow : τ * (C * τ ^ ((r : ℤ) - 1)) = C * τ ^ r := by
    calc
      τ * (C * τ ^ ((r : ℤ) - 1)) = C * (τ ^ (1 : ℤ) * τ ^ ((r : ℤ) - 1)) := by
        rw [zpow_one]; ring
      _ = C * τ ^ (1 + ((r : ℤ) - 1)) := by rw [← zpow_add₀ hτ_pos.ne']
      _ = C * τ ^ r := by congr 1; simp [zpow_natCast]
  exact hbound.trans_eq hpow

private lemma summable_linear_geom {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Summable (fun r : ℕ ↦ (r + 1 : ℝ) * ρ ^ r) := by
  have hnorm : ‖ρ‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hρ0]
  have h1 : Summable (fun r : ℕ ↦ (r : ℝ) * ρ ^ r) := by
    simpa [pow_one] using summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 hnorm
  exact (h1.add (summable_geometric_of_norm_lt_one hnorm)).congr fun r ↦ by ring

private lemma norm_eval_serreChebyshev_le_of_mem_ellipse {R : ℝ} (hR : 1 < R)
    {z : ℂ} (hz : z ∈ joukowskyEllipse R) (q : ℕ∞) (r : ℕ) :
    ‖(Polynomial.serreChebyshev ℂ q r).eval z‖ ≤ (r + 1 : ℝ) * R ^ r := by
  obtain ⟨w, hw1, hwR, rfl⟩ := exists_norm_ge_one_joukowsky_eq hR hz
  have hq_bound : ‖(Polynomial.serreChebyshev ℂ q r).eval (w + w⁻¹)‖ ≤ (r + 1 : ℝ) * ‖w‖ ^ r := by
    by_cases hq0 : q = 0
    · subst hq0
      have h0 : Polynomial.serreChebyshev ℂ 0 r = Polynomial.vietaFibonacci ℂ r := by
        cases r with | zero => simp | succ n => cases n <;> simp
      rw [h0]
      exact Polynomial.norm_eval_vietaFibonacci_add_inv_le hw1 r
    · exact Polynomial.norm_eval_serreChebyshev_add_inv_le hq0 r hw1
  exact hq_bound.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg w) hwR.le r) (by positivity))

private lemma partial_fraction_joukowsky {w ξ : ℂ} (hw : w ≠ 0) (hξ0 : ξ ≠ 0)
    (hξw : ξ ≠ w) (hξwinv : ξ ≠ w⁻¹) :
    (1 - ξ ^ 2) / (ξ * (1 - (w + w⁻¹) * ξ + ξ ^ 2)) =
      ξ⁻¹ - (ξ - w)⁻¹ - (ξ - w⁻¹)⁻¹ := by
  have hfac : 1 - (w + w⁻¹) * ξ + ξ ^ 2 = (ξ - w) * (ξ - w⁻¹) := by
    field_simp [hw]; ring
  have hxw : ξ * w - 1 ≠ 0 := by
    intro h; apply hξwinv; exact (inv_eq_of_mul_eq_one_left (by linear_combination h)).symm
  rw [hfac]
  field_simp [hw, hξ0, sub_ne_zero.mpr hξw, sub_ne_zero.mpr hξwinv, hxw]
  ring

private lemma circleIntegral_joukowsky_two_circle_eval {R τ : ℝ} (hR : 1 < R)
    (hτ : τ ∈ Ioo (1 : ℝ) R) {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h (joukowskyEllipse R))
    {w : ℂ} (hw1 : 1 ≤ ‖w‖) (hwτ : ‖w‖ < τ) :
    (2 * Real.pi * Complex.I)⁻¹ *
      ∮ ξ in C(0, τ⁻¹),
        h (joukowsky ξ) * ((1 - ξ ^ 2) / (ξ * (1 - (w + w⁻¹) * ξ + ξ ^ 2))) = h (w + w⁻¹) := by
  have hR_pos : 0 < R := zero_lt_one.trans hR
  have hτ_pos : 0 < τ := zero_lt_one.trans hτ.1
  have hτinv_pos : 0 < τ⁻¹ := inv_pos.mpr hτ_pos
  have hτinv_lt1 : τ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hτ.1
  have hRinv_lt_τinv : R⁻¹ < τ⁻¹ :=
    inv_anti₀ hτ_pos hτ.2.le |>.lt_of_ne (fun h ↦ hτ.2.ne' (inv_injective h))
  have hw_pos : 0 < ‖w‖ := zero_lt_one.trans_le hw1
  have hw0 : w ≠ 0 := norm_ne_zero_iff.mp hw_pos.ne'
  have hwinv_le1 : ‖w⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ hw1
  have hτinv_lt_winv : τ⁻¹ < ‖w⁻¹‖ := by
    rw [norm_inv]
    exact inv_anti₀ hw_pos hwτ.le |>.lt_of_ne (fun h ↦ hwτ.ne' (inv_injective h))
  let g : ℂ → ℂ := fun ξ ↦ h (joukowsky ξ)
  have hg_ann : DifferentiableOn ℂ g {ξ : ℂ | R⁻¹ < ‖ξ‖ ∧ ‖ξ‖ < R} :=
    differentiableOn_joukowsky_comp hR hh
  have hsub_cl : closedBall (0 : ℂ) τ \ ball (0 : ℂ) τ⁻¹ ⊆ {ξ : ℂ | R⁻¹ < ‖ξ‖ ∧ ‖ξ‖ < R} := by
    intro ξ hξ
    simp only [Set.mem_sdiff, Metric.mem_closedBall, dist_zero_right, Metric.mem_ball, not_lt,
      mem_ofPred_eq] at hξ ⊢
    exact ⟨hRinv_lt_τinv.trans_le hξ.2, hξ.1.trans_lt hτ.2⟩
  have hg_cont : ContinuousOn g (closedBall (0 : ℂ) τ \ ball (0 : ℂ) τ⁻¹) :=
    hg_ann.continuousOn.mono hsub_cl
  have hg_diff : ∀ ξ ∈ (ball (0 : ℂ) τ \ closedBall (0 : ℂ) τ⁻¹) \ (∅ : Set ℂ),
      DifferentiableAt ℂ g ξ := by
    intro ξ hξ
    have hξ_open : ξ ∈ {u : ℂ | R⁻¹ < ‖u‖ ∧ ‖u‖ < R} := by
      simp only [Set.mem_sdiff, mem_empty_iff_false, not_false_eq_true, and_true, Metric.mem_ball,
        dist_zero_right, Metric.mem_closedBall, not_le, mem_ofPred_eq] at hξ ⊢
      exact ⟨hRinv_lt_τinv.trans hξ.2, lt_of_lt_of_le hξ.1 hτ.2.le⟩
    exact (hg_ann ξ hξ_open).differentiableAt
      ((isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const) |>.mem_nhds hξ_open)
  have hw_mem : w ∈ ball (0 : ℂ) τ \ closedBall (0 : ℂ) τ⁻¹ := by
    simp only [Set.mem_sdiff, Metric.mem_ball, Metric.mem_closedBall, dist_zero_right, not_le]
    exact ⟨hwτ, hτinv_lt1.trans_le hw1⟩
  have hwinv_mem : w⁻¹ ∈ ball (0 : ℂ) τ \ closedBall (0 : ℂ) τ⁻¹ := by
    simp only [Set.mem_sdiff, Metric.mem_ball, Metric.mem_closedBall, dist_zero_right, not_le]
    exact ⟨hwinv_le1.trans_lt hτ.1, hτinv_lt_winv⟩
  have hcauchy_w := open TauCeti in
    two_pi_I_inv_smul_circleIntegral_sub_inv_smul_sub_of_differentiable_on_annulus_off_countable
      hτinv_pos countable_empty hw_mem hg_cont hg_diff
  have hcauchy_winv := open TauCeti in
    two_pi_I_inv_smul_circleIntegral_sub_inv_smul_sub_of_differentiable_on_annulus_off_countable
      hτinv_pos countable_empty hwinv_mem hg_cont hg_diff
  have hcauchy_0 : (∮ ξ in C(0, τ), g ξ * ξ⁻¹) = ∮ ξ in C(0, τ⁻¹), g ξ * ξ⁻¹ := by
    simpa [zpow_neg_one] using circleIntegral_mul_zpow_eq_of_differentiableOn_annulus
      (inv_pos.mpr hR_pos) ⟨hRinv_lt_τinv.trans (hτinv_lt1.trans hτ.1), hτ.2⟩
      ⟨hRinv_lt_τinv, hτinv_lt1.trans hR⟩ hg_ann (-1)
  let H : ℂ → ℂ := fun ξ ↦ ξ⁻¹ - (ξ - w)⁻¹ - (ξ - w⁻¹)⁻¹
  have hcongr_inv :
      (∮ ξ in C(0, τ⁻¹), g ξ * ((1 - ξ ^ 2) / (ξ * (1 - (w + w⁻¹) * ξ + ξ ^ 2)))) =
      ∮ ξ in C(0, τ⁻¹), g ξ * H ξ := by
    refine circleIntegral.integral_congr hτinv_pos.le fun ξ hξ ↦ ?_
    rw [mem_sphere_zero_iff_norm] at hξ
    have hξ0 : ξ ≠ 0 := norm_ne_zero_iff.mp (hξ ▸ hτinv_pos.ne')
    have hξw : ξ ≠ w := fun h ↦ by linarith [h ▸ hξ, hτinv_lt1.trans_le hw1]
    have hξwinv : ξ ≠ w⁻¹ := fun h ↦ by linarith [h ▸ hξ, hτinv_lt_winv]
    rw [partial_fraction_joukowsky hw0 hξ0 hξw hξwinv]
  have hH_inv : ∀ u : ℂ, u ≠ 0 → u ≠ w → u ≠ w⁻¹ → u⁻¹ ≠ w → u⁻¹ ≠ w⁻¹ →
      H u⁻¹ * u⁻¹ ^ 2 = -H u := by
    intro u hu0 huw huwinv huinv_w huinv_winv
    have h1uw : 1 - u * w ≠ 0 := by
      intro h; apply huinv_w; exact inv_eq_of_mul_eq_one_right (by linear_combination -h)
    have h1uw' : u * w - 1 ≠ 0 := by
      intro h; apply huinv_w; exact inv_eq_of_mul_eq_one_left (by linear_combination h)
    dsimp [H]
    field_simp [hu0, hw0, sub_ne_zero.mpr huw, sub_ne_zero.mpr huwinv,
      sub_ne_zero.mpr huinv_w, sub_ne_zero.mpr huinv_winv, h1uw, h1uw']
    ring
  have hsym_int : (∮ ξ in C(0, τ), g ξ * H ξ) = -(∮ u in C(0, τ⁻¹), g u * H u) := by
    rw [circleIntegral_inv_radius (fun ξ ↦ g ξ * H ξ) hτ_pos, neg_eq_neg_one_mul,
      ← circleIntegral.integral_const_mul]
    refine circleIntegral.integral_congr hτinv_pos.le fun u hu ↦ ?_
    rw [mem_sphere_zero_iff_norm] at hu
    have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (hu ▸ hτinv_pos.ne')
    have huw : u ≠ w := fun h ↦ by linarith [h ▸ hu, hτinv_lt1.trans_le hw1]
    have huwinv : u ≠ w⁻¹ := fun h ↦ by linarith [h ▸ hu, hτinv_lt_winv]
    have huinv_norm : ‖u⁻¹‖ = τ := by rw [norm_inv, hu, inv_inv]
    have huinv_w : u⁻¹ ≠ w := fun h ↦ by linarith [h ▸ huinv_norm, hwτ]
    have huinv_winv : u⁻¹ ≠ w⁻¹ := fun h ↦ by linarith [h ▸ huinv_norm, hwinv_le1.trans_lt hτ.1]
    have hg_u : g u⁻¹ = g u := by dsimp [g]; rw [joukowsky_inv]
    calc
      g u⁻¹ * H u⁻¹ * u⁻¹ ^ 2 = g u * (H u⁻¹ * u⁻¹ ^ 2) := by rw [hg_u]; ring
      _ = -1 * (g u * H u) := by rw [hH_inv u hu0 huw huwinv huinv_w huinv_winv]; ring
  have hsp_τ : sphere (0 : ℂ) τ ⊆ closedBall (0 : ℂ) τ \ ball (0 : ℂ) τ⁻¹ := fun ξ hξ ↦ by
    rw [mem_sphere_zero_iff_norm] at hξ
    simp only [Set.mem_sdiff, Metric.mem_closedBall, dist_zero_right, Metric.mem_ball, not_lt]
    exact ⟨le_of_eq hξ, hξ ▸ (hτinv_lt1.trans hτ.1).le⟩
  have hsp_τinv : sphere (0 : ℂ) τ⁻¹ ⊆ closedBall (0 : ℂ) τ \ ball (0 : ℂ) τ⁻¹ := fun ξ hξ ↦ by
    rw [mem_sphere_zero_iff_norm] at hξ
    simp only [Set.mem_sdiff, Metric.mem_closedBall, dist_zero_right, Metric.mem_ball, not_lt]
    exact ⟨hξ ▸ (hτinv_lt1.trans hτ.1).le, le_of_eq hξ.symm⟩
  have hg_int_τ : CircleIntegrable g 0 τ := (hg_cont.mono hsp_τ).circleIntegrable hτ_pos.le
  have hg_int_τinv : CircleIntegrable g 0 τ⁻¹ :=
    (hg_cont.mono hsp_τinv).circleIntegrable hτinv_pos.le
  have hsplit_int : ∀ {s : ℝ}, 0 < s → s ≠ 1 → s ≠ ‖w‖ → s ≠ ‖w⁻¹‖ → CircleIntegrable g 0 s →
      (∮ ξ in C(0, s), g ξ * H ξ) =
        (∮ ξ in C(0, s), g ξ * ξ⁻¹) - (∮ ξ in C(0, s), (ξ - w)⁻¹ * g ξ) -
          (∮ ξ in C(0, s), (ξ - w⁻¹)⁻¹ * g ξ) := by
    intro s hs_pos _ hsw hswinv hgs
    have h0_not : (0 : ℂ) ∉ sphere (0 : ℂ) |s| := by
      rw [mem_sphere_zero_iff_norm, norm_zero, abs_of_pos hs_pos]
      exact hs_pos.ne
    have hw_not : w ∉ sphere (0 : ℂ) |s| := by
      rw [mem_sphere_zero_iff_norm, abs_of_pos hs_pos]
      exact Ne.symm hsw
    have hwinv_not : w⁻¹ ∉ sphere (0 : ℂ) |s| := by
      rw [mem_sphere_zero_iff_norm, abs_of_pos hs_pos]
      exact Ne.symm hswinv
    have h1 : CircleIntegrable (fun ξ ↦ g ξ * ξ⁻¹) 0 s := by
      simpa [zpow_neg_one, smul_eq_mul, mul_comm] using hgs.sub_zpow_smul (-1) h0_not
    have h2 : CircleIntegrable (fun ξ ↦ (ξ - w)⁻¹ * g ξ) 0 s := by
      simpa [zpow_neg_one, smul_eq_mul] using hgs.sub_zpow_smul (-1) hw_not
    have h3 : CircleIntegrable (fun ξ ↦ (ξ - w⁻¹)⁻¹ * g ξ) 0 s := by
      simpa [zpow_neg_one, smul_eq_mul] using hgs.sub_zpow_smul (-1) hwinv_not
    have hcongr : (∮ ξ in C(0, s), g ξ * H ξ) =
        ∮ ξ in C(0, s), (g ξ * ξ⁻¹ - (ξ - w)⁻¹ * g ξ) - (ξ - w⁻¹)⁻¹ * g ξ := by
      refine circleIntegral.integral_congr hs_pos.le fun ξ _ ↦ ?_
      dsimp [H]; ring
    rw [hcongr, circleIntegral.integral_sub (h1.fun_sub h2) h3, circleIntegral.integral_sub h1 h2]
  have hsplit_τ := hsplit_int hτ_pos hτ.1.ne' (ne_of_gt hwτ)
    (ne_of_gt (hwinv_le1.trans_lt hτ.1)) hg_int_τ
  have hsplit_τinv := hsplit_int hτinv_pos hτinv_lt1.ne (ne_of_lt (hτinv_lt1.trans_le hw1))
    (ne_of_lt hτinv_lt_winv) hg_int_τinv
  simp only [smul_eq_mul] at hcauchy_w hcauchy_winv
  have hg_winv : g w⁻¹ = h (w + w⁻¹) := by
    dsimp [g]; rw [joukowsky_inv]; rfl
  have hcauchy_w' : (2 * Real.pi * Complex.I)⁻¹ *
      ((∮ ξ in C(0, τ), (ξ - w)⁻¹ * g ξ) - ∮ ξ in C(0, τ⁻¹), (ξ - w)⁻¹ * g ξ) =
      h (w + w⁻¹) := by
    simpa [g, joukowsky_def] using hcauchy_w
  have hcauchy_winv' : (2 * Real.pi * Complex.I)⁻¹ *
      ((∮ ξ in C(0, τ), (ξ - w⁻¹)⁻¹ * g ξ) - ∮ ξ in C(0, τ⁻¹), (ξ - w⁻¹)⁻¹ * g ξ) =
      h (w + w⁻¹) := by
    simpa [hg_winv] using hcauchy_winv
  have htwo : 2 * ((2 * Real.pi * Complex.I)⁻¹ * ∮ ξ in C(0, τ⁻¹), g ξ * H ξ) =
      2 * h (w + w⁻¹) := by
    have hdiff : ((2 * Real.pi * Complex.I)⁻¹ * ∮ ξ in C(0, τ⁻¹), g ξ * H ξ) -
        ((2 * Real.pi * Complex.I)⁻¹ * ∮ ξ in C(0, τ), g ξ * H ξ) = 2 * h (w + w⁻¹) := by
      rw [hsplit_τinv, hsplit_τ, hcauchy_0]
      linear_combination hcauchy_w' + hcauchy_winv'
    rw [hsym_int] at hdiff
    linear_combination hdiff
  rw [hcongr_inv]
  exact mul_left_cancel₀ two_ne_zero htwo

private lemma exists_gt_one_joukowskyEllipse_eq {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≠ 1) :
    ∃ R : ℝ, 1 < R ∧ joukowskyEllipse ρ = joukowskyEllipse R := by
  refine ⟨max ρ ρ⁻¹, ?_, ?_⟩
  · rcases lt_or_gt_of_ne hρ1 with hlt | hgt
    · exact ((one_lt_inv₀ hρ0).mpr hlt).trans_le (le_max_right _ _)
    · exact hgt.trans_le (le_max_left _ _)
  · rcases le_total ρ ρ⁻¹ with hle | hle
    · rw [max_eq_right hle, joukowskyEllipse_inv]
    · rw [max_eq_left hle]

/-- **Theorem 4.1 (pointwise Cauchy–Chebyshev expansion)**: for $\rho > 0$, $\rho \neq 1$,
$h : \mathbb{C} \to \mathbb{C}$ holomorphic on $\Omega(\rho)$, $q \in \mathbb{N}^\infty$, and
$z \in \Omega(\rho)$,
$$h(z) = \sum_{r=0}^{\infty} a_{r,q}(h) X_{r,q}(z).$$ -/
theorem hasSum_chebyshevContourCoeff_mul_serreChebyshev {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≠ 1)
    {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h (joukowskyEllipse ρ))
    (q : ℕ∞) {z : ℂ} (hz : z ∈ joukowskyEllipse ρ) :
    HasSum (fun r : ℕ ↦ chebyshevContourCoeff q h r * (Polynomial.serreChebyshev ℂ q r).eval z)
      (h z) := by
  obtain ⟨R, hR, hell⟩ := exists_gt_one_joukowskyEllipse_eq hρ0 hρ1
  have hhR : DifferentiableOn ℂ h (joukowskyEllipse R) := hell ▸ hh
  have hzR : z ∈ joukowskyEllipse R := hell ▸ hz
  obtain ⟨w, hw1, hwR, rfl⟩ := exists_norm_ge_one_joukowsky_eq hR hzR
  have hw_pos : 0 < ‖w‖ := zero_lt_one.trans_le hw1
  have hw0 : w ≠ 0 := norm_ne_zero_iff.mp hw_pos.ne'
  set τ₁ : ℝ := (2 * ‖w‖ + R) / 3
  set τ₂ : ℝ := (‖w‖ + 2 * R) / 3
  have hτ₁_gt_w : ‖w‖ < τ₁ := by dsimp [τ₁]; linarith
  have hτ₁_lt_τ₂ : τ₁ < τ₂ := by dsimp [τ₁, τ₂]; linarith
  have hτ₂_ltR : τ₂ < R := by dsimp [τ₂]; linarith
  have hτ₁_gt1 : 1 < τ₁ := hw1.trans_lt hτ₁_gt_w
  have hτ₂_gt_w : ‖w‖ < τ₂ := hτ₁_gt_w.trans hτ₁_lt_τ₂
  have hτ₂_gt1 : 1 < τ₂ := hτ₁_gt1.trans hτ₁_lt_τ₂
  have hτ₂_pos : 0 < τ₂ := zero_lt_one.trans hτ₂_gt1
  have hτ₂inv_pos : 0 < τ₂⁻¹ := inv_pos.mpr hτ₂_pos
  have hτ₂inv_lt1 : τ₂⁻¹ < 1 := inv_lt_one_of_one_lt₀ hτ₂_gt1
  have hRinv_lt_τ₂inv : R⁻¹ < τ₂⁻¹ :=
    inv_anti₀ hτ₂_pos hτ₂_ltR.le |>.lt_of_ne (fun h ↦ hτ₂_ltR.ne' (inv_injective h))
  have hmin_w : min ‖w‖ ‖w‖⁻¹ = ‖w‖⁻¹ := min_eq_right ((inv_le_one_of_one_le₀ hw1).trans hw1)
  have hsp_sub : sphere (0 : ℂ) τ₂⁻¹ ⊆ ball (0 : ℂ) (min ‖w‖ ‖w‖⁻¹) := by
    intro ξ hξ
    rw [mem_sphere_zero_iff_norm] at hξ
    rw [Metric.mem_ball, dist_zero_right, hξ, hmin_w]
    exact inv_anti₀ hw_pos hτ₂_gt_w.le |>.lt_of_ne (fun h ↦ hτ₂_gt_w.ne' (inv_injective h))
  have hunif := Polynomial.tendstoUniformlyOn_eval_serreChebyshev_add_inv_mul_pow q hw0
    (isCompact_sphere (0 : ℂ) τ₂⁻¹) hsp_sub
  let W : ℂ → ℂ := fun ξ ↦
    (2 * Real.pi * Complex.I)⁻¹ *
      (h (joukowsky ξ) * ξ⁻¹ * ((1 - ξ ^ 2) / (1 - Polynomial.serreParamInv ℂ q * ξ ^ 2)))
  have hW_cont : ContinuousOn W (sphere (0 : ℂ) τ₂⁻¹) := by
    have hsub : sphere (0 : ℂ) τ₂⁻¹ ⊆ {ξ : ℂ | R⁻¹ < ‖ξ‖ ∧ ‖ξ‖ < R} := fun ξ hξ ↦ by
      rw [mem_sphere_zero_iff_norm] at hξ
      exact ⟨hξ ▸ hRinv_lt_τ₂inv, hξ ▸ hτ₂inv_lt1.trans hR⟩
    refine continuousOn_const.mul (((((differentiableOn_joukowsky_comp hR hhR).continuousOn.mono
      hsub).mul (continuousOn_id.inv₀ fun ξ hξ ↦ norm_ne_zero_iff.mp
        (mem_sphere_zero_iff_norm.mp hξ ▸ hτ₂inv_pos.ne'))).mul
      (ContinuousOn.div (by fun_prop) (by fun_prop) fun ξ hξ ↦
        one_sub_serreParamInv_mul_sq_ne_zero q (mem_sphere_zero_iff_norm.mp hξ ▸ hτ₂inv_lt1))))
  obtain ⟨M, hM⟩ := (isCompact_sphere (0 : ℂ) τ₂⁻¹).exists_bound_of_continuousOn hW_cont
  have hunif_mul : TendstoUniformlyOn
      (fun N ξ ↦ W ξ * ∑ r ∈ Finset.range N,
        (Polynomial.serreChebyshev ℂ q r).eval (w + w⁻¹) * ξ ^ r)
      (fun ξ ↦ W ξ * ((1 - Polynomial.serreParamInv ℂ q * ξ ^ 2) /
        (1 - (w + w⁻¹) * ξ + ξ ^ 2)))
      atTop (sphere (0 : ℂ) τ₂⁻¹) := by
    rw [Metric.tendstoUniformlyOn_iff] at hunif ⊢
    intro ε hε
    set M' : ℝ := max M 1
    have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    refine (hunif (ε / M') (div_pos hε hM'_pos)).mono fun N hN ξ hξ ↦ ?_
    have hN' := hN ξ hξ
    rw [dist_eq_norm] at hN'
    rw [dist_eq_norm, ← mul_sub, norm_mul]
    calc
      ‖W ξ‖ * ‖(1 - Polynomial.serreParamInv ℂ q * ξ ^ 2) / (1 - (w + w⁻¹) * ξ + ξ ^ 2) -
          ∑ r ∈ Finset.range N, (Polynomial.serreChebyshev ℂ q r).eval (w + w⁻¹) * ξ ^ r‖
        ≤ M' * ‖(1 - Polynomial.serreParamInv ℂ q * ξ ^ 2) / (1 - (w + w⁻¹) * ξ + ξ ^ 2) -
          ∑ r ∈ Finset.range N, (Polynomial.serreChebyshev ℂ q r).eval (w + w⁻¹) * ξ ^ r‖ :=
        mul_le_mul_of_nonneg_right ((hM ξ hξ).trans (le_max_left _ _)) (norm_nonneg _)
      _ < M' * (ε / M') := mul_lt_mul_of_pos_left hN' hM'_pos
      _ = ε := mul_div_cancel₀ _ hM'_pos.ne'
  have hint_lim := hunif_mul.tendsto_circleIntegral_of_continuousOn hτ₂inv_pos.le
    (Eventually.of_forall fun N ↦ hW_cont.mul (by fun_prop))
  have hlim_eq : (∮ ξ in C(0, τ₂⁻¹),
      W ξ * ((1 - Polynomial.serreParamInv ℂ q * ξ ^ 2) /
        (1 - (w + w⁻¹) * ξ + ξ ^ 2))) = h (w + w⁻¹) := by
    have hcongr : (∮ ξ in C(0, τ₂⁻¹),
        W ξ * ((1 - Polynomial.serreParamInv ℂ q * ξ ^ 2) /
          (1 - (w + w⁻¹) * ξ + ξ ^ 2))) =
        (2 * Real.pi * Complex.I)⁻¹ * ∮ ξ in C(0, τ₂⁻¹),
          h (joukowsky ξ) * ((1 - ξ ^ 2) / (ξ * (1 - (w + w⁻¹) * ξ + ξ ^ 2))) := by
      rw [← circleIntegral.integral_const_mul]
      refine circleIntegral.integral_congr hτ₂inv_pos.le fun ξ hξ ↦ ?_
      have hden : 1 - Polynomial.serreParamInv ℂ q * ξ ^ 2 ≠ 0 :=
        one_sub_serreParamInv_mul_sq_ne_zero q (mem_sphere_zero_iff_norm.mp hξ ▸ hτ₂inv_lt1)
      dsimp [W]
      rw [mul_assoc (2 * Real.pi * Complex.I)⁻¹]
      congr 1
      have hcancel :
          ξ⁻¹ * ((1 - ξ ^ 2) / (1 - Polynomial.serreParamInv ℂ q * ξ ^ 2)) *
            ((1 - Polynomial.serreParamInv ℂ q * ξ ^ 2) / (1 - (w + w⁻¹) * ξ + ξ ^ 2)) =
          (1 - ξ ^ 2) / (ξ * (1 - (w + w⁻¹) * ξ + ξ ^ 2)) := by
        rw [mul_assoc, div_mul_div_comm, mul_comm (1 - ξ ^ 2), ← div_mul_div_comm,
          div_self hden, one_mul, inv_mul_eq_div, div_div, mul_comm _ ξ]
      rw [mul_assoc (h (joukowsky ξ)), mul_assoc (h (joukowsky ξ)), hcancel]
    rw [hcongr]
    exact circleIntegral_joukowsky_two_circle_eval hR ⟨hτ₂_gt1, hτ₂_ltR⟩ hhR hw1 hτ₂_gt_w
  rw [hlim_eq] at hint_lim
  obtain ⟨C, hC0, hC⟩ := norm_chebyshevContourCoeff_le hR ⟨hRinv_lt_τ₂inv, hτ₂inv_lt1⟩ hhR q
  have hw_ell₁ : w + w⁻¹ ∈ joukowskyEllipse τ₁ := by
    rw [← surjOn_joukowsky_annulus hτ₁_gt1]
    exact ⟨w, ⟨(inv_lt_one_of_one_lt₀ hτ₁_gt1).trans_le hw1, hτ₁_gt_w⟩, rfl⟩
  have hsumm_norm : Summable (fun r : ℕ ↦
      ‖chebyshevContourCoeff q h r * (Polynomial.serreChebyshev ℂ q r).eval (w + w⁻¹)‖) := by
    have hprod_lt1 : τ₂⁻¹ * τ₁ < 1 := by
      calc
        τ₂⁻¹ * τ₁ < τ₂⁻¹ * τ₂ := mul_lt_mul_of_pos_left hτ₁_lt_τ₂ hτ₂inv_pos
        _ = 1 := inv_mul_cancel₀ hτ₂_pos.ne'
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun r ↦ ?_)
      ((summable_linear_geom (by positivity) hprod_lt1).mul_left C)
    calc
      ‖chebyshevContourCoeff q h r * (Polynomial.serreChebyshev ℂ q r).eval (w + w⁻¹)‖
        = ‖chebyshevContourCoeff q h r‖ * ‖(Polynomial.serreChebyshev ℂ q r).eval (w + w⁻¹)‖ :=
          norm_mul _ _
      _ ≤ (C * τ₂⁻¹ ^ r) * ((r + 1 : ℝ) * τ₁ ^ r) :=
          mul_le_mul (hC r) (norm_eval_serreChebyshev_le_of_mem_ellipse hτ₁_gt1 hw_ell₁ q r)
            (norm_nonneg _) (mul_nonneg hC0 (pow_nonneg hτ₂inv_pos.le r))
      _ = C * ((r + 1 : ℝ) * (τ₂⁻¹ * τ₁) ^ r) := by rw [mul_pow]; ring
  rw [joukowsky_def]
  rw [hasSum_iff_tendsto_nat_of_summable_norm hsumm_norm]
  refine hint_lim.congr fun N ↦ ?_
  have hsum_fn : (fun ξ : ℂ ↦
      (W * fun ξ' : ℂ ↦ ∑ r ∈ Finset.range N,
        (Polynomial.serreChebyshev ℂ q r).eval (w + w⁻¹) * ξ' ^ r) ξ) =
      fun ξ : ℂ ↦ ∑ r ∈ Finset.range N,
        W ξ * ((Polynomial.serreChebyshev ℂ q r).eval (w + w⁻¹) * ξ ^ r) := by
    ext ξ; simp [Pi.mul_apply, Finset.mul_sum]
  rw [hsum_fn, circleIntegral.integral_fun_sum
    (f := fun r ξ ↦ W ξ * ((Polynomial.serreChebyshev ℂ q r).eval (w + w⁻¹) * ξ ^ r))
    fun r _ ↦ (hW_cont.mul (by fun_prop)).circleIntegrable hτ₂inv_pos.le]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [chebyshevContourCoeff_eq_circleIntegral_of_mem_Ioo hR ⟨hRinv_lt_τ₂inv, hτ₂inv_lt1⟩ hhR q r]
  have hterm : (∮ ξ in C(0, τ₂⁻¹),
      W ξ * ((Polynomial.serreChebyshev ℂ q r).eval (w + w⁻¹) * ξ ^ r)) =
      (Polynomial.serreChebyshev ℂ q r).eval (w + w⁻¹) * (2 * Real.pi * Complex.I)⁻¹ *
        ∮ ξ in C(0, τ₂⁻¹),
          h (joukowsky ξ) * ((1 - ξ ^ 2) / (1 - Polynomial.serreParamInv ℂ q * ξ ^ 2)) *
            ξ ^ ((r : ℤ) - 1) := by
    rw [← circleIntegral.integral_const_mul]
    refine circleIntegral.integral_congr hτ₂inv_pos.le fun ξ hξ ↦ ?_
    have hξ0 : ξ ≠ 0 := norm_ne_zero_iff.mp (mem_sphere_zero_iff_norm.mp hξ ▸ hτ₂inv_pos.ne')
    dsimp [W]
    have hzpow : ξ⁻¹ * ξ ^ r = ξ ^ ((r : ℤ) - 1) := by
      rw [← zpow_neg_one, ← zpow_natCast, ← zpow_add₀ hξ0, neg_add_eq_sub]
    calc
      (2 * Real.pi * Complex.I)⁻¹ *
          (h (joukowsky ξ) * ξ⁻¹ * ((1 - ξ ^ 2) / (1 - Polynomial.serreParamInv ℂ q * ξ ^ 2))) *
          ((Polynomial.serreChebyshev ℂ q r).eval (w + w⁻¹) * ξ ^ r)
        = (Polynomial.serreChebyshev ℂ q r).eval (w + w⁻¹) * (2 * Real.pi * Complex.I)⁻¹ *
            (h (joukowsky ξ) * ((1 - ξ ^ 2) / (1 - Polynomial.serreParamInv ℂ q * ξ ^ 2)) *
              (ξ⁻¹ * ξ ^ r)) := by ring
      _ = (Polynomial.serreChebyshev ℂ q r).eval (w + w⁻¹) * (2 * Real.pi * Complex.I)⁻¹ *
            (h (joukowsky ξ) * ((1 - ξ ^ 2) / (1 - Polynomial.serreParamInv ℂ q * ξ ^ 2)) *
              ξ ^ ((r : ℤ) - 1)) := by rw [hzpow]
  rw [hterm]; ring

/-- **Theorem 4.1 (uniform and absolute convergence on compact subsets)**: for $\rho > 0$,
$\rho \neq 1$, $h : \mathbb{C} \to \mathbb{C}$ holomorphic on $\Omega(\rho)$,
$q \in \mathbb{N}^\infty$, and any compact subset $K \subseteq \Omega(\rho)$, the partial sums
$\sum_{r < N} a_{r,q}(h) X_{r,q}(z)$ converge uniformly to $h(z)$ on $K$. -/
theorem tendstoUniformlyOn_chebyshevContourCoeff_mul_serreChebyshev {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρ1 : ρ ≠ 1) {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h (joukowskyEllipse ρ))
    (q : ℕ∞) {K : Set ℂ} (hK : IsCompact K) (hK_sub : K ⊆ joukowskyEllipse ρ) :
    TendstoUniformlyOn
      (fun N z ↦ ∑ r ∈ Finset.range N,
        chebyshevContourCoeff q h r * (Polynomial.serreChebyshev ℂ q r).eval z)
      h atTop K := by
  obtain ⟨R, hR, hell⟩ := exists_gt_one_joukowskyEllipse_eq hρ0 hρ1
  have hhR : DifferentiableOn ℂ h (joukowskyEllipse R) := hell ▸ hh
  have hK_subR : K ⊆ joukowskyEllipse R := hell ▸ hK_sub
  obtain ⟨R₁, hR₁_gt1, hR₁_ltR, hK_sub₁⟩ := exists_strict_subellipse hR hK hK_subR
  have hR_pos : 0 < R := zero_lt_one.trans hR
  have hR₁_pos : 0 < R₁ := zero_lt_one.trans hR₁_gt1
  have hRinv_lt_R₁inv : R⁻¹ < R₁⁻¹ :=
    inv_anti₀ hR₁_pos hR₁_ltR.le |>.lt_of_ne (fun h ↦ hR₁_ltR.ne' (inv_injective h))
  have hR₁inv_lt1 : R₁⁻¹ < 1 := inv_lt_one_of_one_lt₀ hR₁_gt1
  set τ : ℝ := (R⁻¹ + R₁⁻¹) / 2
  have hτ_gt_Rinv : R⁻¹ < τ := by dsimp [τ]; linarith
  have hτ_lt_R₁inv : τ < R₁⁻¹ := by dsimp [τ]; linarith
  have hτ_pos : 0 < τ := (inv_pos.mpr hR_pos).trans hτ_gt_Rinv
  obtain ⟨C, hC0, hC⟩ := norm_chebyshevContourCoeff_le hR
    ⟨hτ_gt_Rinv, hτ_lt_R₁inv.trans hR₁inv_lt1⟩ hhR q
  have hprod_lt1 : τ * R₁ < 1 := by
    calc
      τ * R₁ < R₁⁻¹ * R₁ := mul_lt_mul_of_pos_right hτ_lt_R₁inv hR₁_pos
      _ = 1 := inv_mul_cancel₀ hR₁_pos.ne'
  have htsum := tendstoUniformlyOn_tsum_nat (s := K)
    ((summable_linear_geom (mul_nonneg hτ_pos.le hR₁_pos.le) hprod_lt1).mul_left C)
    (f := fun r z ↦ chebyshevContourCoeff q h r * (Polynomial.serreChebyshev ℂ q r).eval z)
    fun r z hzK ↦ by
      calc
        ‖chebyshevContourCoeff q h r * (Polynomial.serreChebyshev ℂ q r).eval z‖
          = ‖chebyshevContourCoeff q h r‖ * ‖(Polynomial.serreChebyshev ℂ q r).eval z‖ :=
            norm_mul _ _
        _ ≤ (C * τ ^ r) * ((r + 1 : ℝ) * R₁ ^ r) :=
            mul_le_mul (hC r) (norm_eval_serreChebyshev_le_of_mem_ellipse hR₁_gt1 (hK_sub₁ hzK) q r)
              (norm_nonneg _) (mul_nonneg hC0 (pow_nonneg hτ_pos.le r))
        _ = C * ((r + 1 : ℝ) * (τ * R₁) ^ r) := by rw [mul_pow]; ring
  exact htsum.congr_right fun z hzK ↦
    (hasSum_chebyshevContourCoeff_mul_serreChebyshev hρ0 hρ1 hh q (hK_sub hzK)).tsum_eq

/-! ### 4. Conversion identities between Chebyshev contour coefficients (Proposition 4.1) -/

/-- **Proposition 4.1 (first identity)**: $a_{r,\infty}(h) = a_{r,1}(h) - a_{r+2,1}(h)$ for every
function $h : \mathbb{C} \to \mathbb{C}$ such that $\xi \mapsto h(\mathcal{J}(\xi))$ is
circle-integrable on $C(0, 1)$. -/
theorem chebyshevContourCoeff_top_eq_sub {h : ℂ → ℂ}
    (hh : CircleIntegrable (fun ξ ↦ h (joukowsky ξ)) 0 1) (r : ℕ) :
    chebyshevContourCoeff ⊤ h r =
      chebyshevContourCoeff 1 h r - chebyshevContourCoeff 1 h (r + 2) := by
  rw [chebyshevContourCoeff_def, chebyshevContourCoeff_one_eq_circleIntegral,
    chebyshevContourCoeff_one_eq_circleIntegral, ← mul_sub]
  congr 1
  have h0_not : (0 : ℂ) ∉ sphere (0 : ℂ) |(1 : ℝ)| := by simp
  have hi₁ : CircleIntegrable (fun ξ ↦ h (joukowsky ξ) * ξ ^ ((r : ℤ) - 1)) 0 1 := by
    simpa [smul_eq_mul, mul_comm] using hh.sub_zpow_smul ((r : ℤ) - 1) h0_not
  have hi₂ : CircleIntegrable (fun ξ ↦ h (joukowsky ξ) * ξ ^ (((r + 2 : ℕ) : ℤ) - 1)) 0 1 := by
    simpa [smul_eq_mul, mul_comm] using hh.sub_zpow_smul (((r + 2 : ℕ) : ℤ) - 1) h0_not
  rw [← circleIntegral.integral_sub hi₁ hi₂]
  refine circleIntegral.integral_congr zero_le_one fun ξ hξ ↦ ?_
  have hξ0 : ξ ≠ 0 := norm_ne_zero_iff.mp (mem_sphere_zero_iff_norm.mp hξ ▸ one_ne_zero)
  simp only [Polynomial.serreParamInv_top, zero_mul, sub_zero, div_one]
  have hzpow : ξ ^ (((r + 2 : ℕ) : ℤ) - 1) = ξ ^ ((r : ℤ) - 1) * ξ ^ 2 := by
    rw [← zpow_natCast, ← zpow_add₀ hξ0]; congr 1; omega
  rw [hzpow]; ring

/-- **Proposition 4.1 (second identity)**: for $h$ holomorphic on $\Omega(\rho)$ ($\rho > 0$,
$\rho \neq 1$), $q \in \mathbb{N}$ ($q \ge 1$), and $r \in \mathbb{N}$,
$$a_{r,q}(h) = \sum_{k=0}^{\infty} q^{-k} a_{r+2k,\infty}(h).$$ -/
theorem hasSum_chebyshevContourCoeff_natCast {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≠ 1)
    {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h (joukowskyEllipse ρ))
    {q : ℕ} (hq : 1 ≤ q) (r : ℕ) :
    HasSum (fun k : ℕ ↦ ((q : ℂ)⁻¹) ^ k * chebyshevContourCoeff ⊤ h (r + 2 * k))
      (chebyshevContourCoeff (q : ℕ∞) h r) := by
  obtain ⟨R, hR, hell⟩ := exists_gt_one_joukowskyEllipse_eq hρ0 hρ1
  have hhR : DifferentiableOn ℂ h (joukowskyEllipse R) := hell ▸ hh
  have hR_pos : 0 < R := zero_lt_one.trans hR
  have h1_mem : (1 : ℝ) ∈ Ioo R⁻¹ R := ⟨inv_lt_one_of_one_lt₀ hR, hR⟩
  have hh_int : CircleIntegrable (fun ξ ↦ h (joukowsky ξ)) 0 1 := by
    have hsp : sphere (0 : ℂ) 1 ⊆ {ξ : ℂ | R⁻¹ < ‖ξ‖ ∧ ‖ξ‖ < R} := fun ξ hξ ↦ by
      rw [mem_sphere_zero_iff_norm] at hξ
      exact ⟨hξ ▸ h1_mem.1, hξ ▸ h1_mem.2⟩
    exact ((differentiableOn_joukowsky_comp hR hhR).continuousOn.mono hsp).circleIntegrable
      zero_le_one
  rcases hq.eq_or_lt with rfl | hq2
  · simp only [Nat.cast_one, inv_one, one_pow, one_mul]
    set τ : ℝ := (R⁻¹ + 1) / 2
    have hτ : τ ∈ Ioo R⁻¹ 1 :=
      ⟨by dsimp [τ]; linarith [h1_mem.1], by dsimp [τ]; linarith [h1_mem.1]⟩
    have hτ_pos : 0 < τ := (inv_pos.mpr hR_pos).trans hτ.1
    have hτsq_lt1 : τ ^ 2 < 1 := by nlinarith [hτ.2]
    obtain ⟨C, hC0, hC⟩ := norm_chebyshevContourCoeff_le hR hτ hhR 1
    have hsumm : Summable (fun k : ℕ ↦ ‖chebyshevContourCoeff ⊤ h (r + 2 * k)‖) := by
      have hgeom : Summable (fun k : ℕ ↦ (C * τ ^ r * (1 + τ ^ 2)) * (τ ^ 2) ^ k) :=
        (summable_geometric_of_lt_one (sq_nonneg τ) hτsq_lt1).mul_left _
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hgeom
      rw [chebyshevContourCoeff_top_eq_sub hh_int (r + 2 * k)]
      calc
        ‖chebyshevContourCoeff 1 h (r + 2 * k) - chebyshevContourCoeff 1 h (r + 2 * k + 2)‖
          ≤ ‖chebyshevContourCoeff 1 h (r + 2 * k)‖ +
              ‖chebyshevContourCoeff 1 h (r + 2 * k + 2)‖ := norm_sub_le _ _
        _ ≤ C * τ ^ (r + 2 * k) + C * τ ^ (r + 2 * k + 2) := add_le_add (hC _) (hC _)
        _ = (C * τ ^ r * (1 + τ ^ 2)) * (τ ^ 2) ^ k := by
            rw [pow_add (τ : ℝ) (r + 2 * k) 2, pow_add (τ : ℝ) r (2 * k), pow_mul]; ring
    rw [hasSum_iff_tendsto_nat_of_summable_norm hsumm]
    have htele : ∀ N : ℕ, (∑ k ∈ Finset.range N, chebyshevContourCoeff ⊤ h (r + 2 * k)) =
        chebyshevContourCoeff 1 h r - chebyshevContourCoeff 1 h (r + 2 * N) := by
      intro N
      have h1 : (∑ k ∈ Finset.range N, chebyshevContourCoeff ⊤ h (r + 2 * k)) =
          ∑ k ∈ Finset.range N,
            (chebyshevContourCoeff 1 h (r + 2 * k) -
              chebyshevContourCoeff 1 h (r + 2 * (k + 1))) :=
        Finset.sum_congr rfl fun k _ ↦ by
          simpa [Nat.mul_add, Nat.add_assoc] using
            chebyshevContourCoeff_top_eq_sub hh_int (r + 2 * k)
      rw [h1, Finset.sum_range_sub' (fun k ↦ chebyshevContourCoeff 1 h (r + 2 * k)) N]
      simp
    simp_rw [htele]
    have htail : Tendsto (fun N : ℕ ↦ chebyshevContourCoeff 1 h (r + 2 * N)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hbnd : Tendsto (fun N : ℕ ↦ (C * τ ^ r) * (τ ^ 2) ^ N) atTop (𝓝 0) := by
        simpa using tendsto_const_nhds.mul
          (tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg τ) hτsq_lt1)
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) hbnd
      calc
        ‖chebyshevContourCoeff 1 h (r + 2 * N)‖ ≤ C * τ ^ (r + 2 * N) := hC _
        _ = (C * τ ^ r) * (τ ^ 2) ^ N := by rw [pow_add, pow_mul]; ring
    simpa using tendsto_const_nhds.sub htail
  · have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    have hq_ge2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
    have hqinv_le : (q : ℝ)⁻¹ ≤ 1 / 2 :=
      (inv_anti₀ (by norm_num : (0 : ℝ) < 2) hq_ge2).trans_eq (by norm_num)
    let B : ℂ → ℂ := fun ξ ↦ h (joukowsky ξ) * ξ ^ ((r : ℤ) - 1) * (1 - ξ ^ 2)
    have hB_cont : ContinuousOn B (sphere (0 : ℂ) 1) := by
      have hsp : sphere (0 : ℂ) 1 ⊆ {ξ : ℂ | R⁻¹ < ‖ξ‖ ∧ ‖ξ‖ < R} := fun ξ hξ ↦ by
        rw [mem_sphere_zero_iff_norm] at hξ
        exact ⟨hξ ▸ h1_mem.1, hξ ▸ h1_mem.2⟩
      refine (((differentiableOn_joukowsky_comp hR hhR).continuousOn.mono hsp).mul
        (ContinuousOn.zpow₀ continuousOn_id _ fun ξ hξ ↦ Or.inl
          (norm_ne_zero_iff.mp (mem_sphere_zero_iff_norm.mp hξ ▸ one_ne_zero)))).mul
        (by fun_prop)
    obtain ⟨M₀, hM₀⟩ := (isCompact_sphere (0 : ℂ) 1).exists_bound_of_continuousOn hB_cont
    set M : ℝ := max M₀ 0
    have hM0 : 0 ≤ M := le_max_right _ _
    let g : ℕ → ℂ → ℂ := fun k ξ ↦ B ξ * ((q : ℂ)⁻¹ * ξ ^ 2) ^ k
    have hg_cont : ∀ k : ℕ, ContinuousOn (g k) (sphere (0 : ℂ) 1) :=
      fun k ↦ hB_cont.mul (by fun_prop)
    have hg_term : ∀ k : ℕ, ((q : ℂ)⁻¹) ^ k * chebyshevContourCoeff ⊤ h (r + 2 * k) =
        (2 * Real.pi * Complex.I)⁻¹ * ∮ ξ in C(0, 1), g k ξ := by
      intro k
      rw [chebyshevContourCoeff_def, ← mul_assoc, mul_comm (((q : ℂ)⁻¹) ^ k), mul_assoc,
        ← circleIntegral.integral_const_mul]
      congr 1
      refine circleIntegral.integral_congr zero_le_one fun ξ hξ ↦ ?_
      have hξ0 : ξ ≠ 0 := norm_ne_zero_iff.mp (mem_sphere_zero_iff_norm.mp hξ ▸ one_ne_zero)
      simp only [Polynomial.serreParamInv_top, zero_mul, sub_zero, div_one]
      have hzpow : ξ ^ ((r : ℤ) + 2 * (k : ℤ) - 1) = ξ ^ ((r : ℤ) - 1) * (ξ ^ 2) ^ k := by
        have hexp : ((r : ℤ) + 2 * (k : ℤ) - 1) = ((r : ℤ) - 1) + ((2 * k : ℕ) : ℤ) := by
          push_cast; ring
        rw [hexp, zpow_add₀ hξ0, zpow_natCast, pow_mul]
      dsimp [g, B]
      rw [hzpow, mul_pow ((q : ℂ)⁻¹)]
      ring
    have hg_bound : ∀ k : ℕ, ∀ ξ ∈ sphere (0 : ℂ) 1, ‖g k ξ‖ ≤ M * (1 / 2 : ℝ) ^ k := by
      intro k ξ hξ
      have hξ1 : ‖ξ‖ = 1 := mem_sphere_zero_iff_norm.mp hξ
      have hqξ_le : ‖(q : ℂ)⁻¹ * ξ ^ 2‖ ≤ 1 / 2 := by
        rw [norm_mul, norm_inv, Complex.norm_natCast, norm_pow, hξ1, one_pow, mul_one]
        exact hqinv_le
      dsimp [g]
      rw [norm_mul, norm_pow]
      exact mul_le_mul ((hM₀ ξ hξ).trans (le_max_left _ _))
        (pow_le_pow_left₀ (norm_nonneg _) hqξ_le k) (pow_nonneg (norm_nonneg _) k) hM0
    have hgeom : Summable (fun k : ℕ ↦ M * (1 / 2 : ℝ) ^ k) :=
      (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left M
    have hsum_cont : ∀ N : ℕ,
        ContinuousOn (fun ξ ↦ ∑ k ∈ Finset.range N, g k ξ) (sphere (0 : ℂ) 1) := by
      intro N
      induction N with
      | zero => simpa using continuousOn_const
      | succ N ih =>
        have hadd : ContinuousOn (fun ξ ↦ (∑ k ∈ Finset.range N, g k ξ) + g N ξ)
            (sphere (0 : ℂ) 1) := ih.add (hg_cont N)
        simpa [Finset.sum_range_succ] using hadd
    have hunif := tendstoUniformlyOn_tsum_nat (s := sphere (0 : ℂ) 1) hgeom hg_bound
    have hint_lim := hunif.tendsto_circleIntegral_of_continuousOn zero_le_one
      (Eventually.of_forall hsum_cont)
    have htsum_eq : (∮ ξ in C(0, 1), ∑' k : ℕ, g k ξ) =
        ∮ ξ in C(0, 1),
          h (joukowsky ξ) * ξ ^ ((r : ℤ) - 1) *
            ((1 - ξ ^ 2) / (1 - Polynomial.serreParamInv ℂ (q : ℕ∞) * ξ ^ 2)) := by
      refine circleIntegral.integral_congr zero_le_one fun ξ hξ ↦ ?_
      have hξ1 : ‖ξ‖ = 1 := mem_sphere_zero_iff_norm.mp hξ
      have hqξ_lt : ‖(q : ℂ)⁻¹ * ξ ^ 2‖ < 1 := by
        rw [norm_mul, norm_inv, Complex.norm_natCast, norm_pow, hξ1, one_pow, mul_one]
        linarith
      have hgs : HasSum (fun k : ℕ ↦ g k ξ)
          (B ξ * (1 - (q : ℂ)⁻¹ * ξ ^ 2)⁻¹) :=
        (hasSum_geometric_of_norm_lt_one hqξ_lt).mul_left (B ξ)
      rw [hgs.tsum_eq]
      dsimp [B]
      rw [Polynomial.serreParamInv_natCast, div_eq_mul_inv]
      ring
    rw [htsum_eq] at hint_lim
    have hsumm_norm : Summable (fun k : ℕ ↦
        ‖((q : ℂ)⁻¹) ^ k * chebyshevContourCoeff ⊤ h (r + 2 * k)‖) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
        (hgeom.mul_left (‖(2 * Real.pi * Complex.I)⁻¹‖ * (2 * Real.pi * 1)))
      rw [hg_term k, norm_mul]
      have hci := circleIntegral.norm_integral_le_of_norm_le_const (c := (0 : ℂ)) (R := (1 : ℝ))
        zero_le_one (fun ξ hξ ↦ hg_bound k ξ (by simpa using hξ))
      calc
        ‖(2 * Real.pi * Complex.I)⁻¹‖ * ‖∮ ξ in C(0, 1), g k ξ‖
          ≤ ‖(2 * Real.pi * Complex.I)⁻¹‖ * (2 * Real.pi * 1 * (M * (1 / 2 : ℝ) ^ k)) :=
            mul_le_mul_of_nonneg_left hci (norm_nonneg _)
        _ = ‖(2 * Real.pi * Complex.I)⁻¹‖ * (2 * Real.pi * 1) * (M * (1 / 2 : ℝ) ^ k) := by ring
    rw [hasSum_iff_tendsto_nat_of_summable_norm hsumm_norm]
    have hlim_all : Tendsto (fun N : ℕ ↦
        (2 * Real.pi * Complex.I)⁻¹ * ∮ ξ in C(0, 1), ∑ k ∈ Finset.range N, g k ξ) atTop
        (𝓝 (chebyshevContourCoeff (q : ℕ∞) h r)) := by
      rw [chebyshevContourCoeff_def]
      exact tendsto_const_nhds.mul hint_lim
    refine hlim_all.congr fun N ↦ ?_
    have hsum_int : (∮ ξ in C(0, 1), ∑ k ∈ Finset.range N, g k ξ) =
        ∑ k ∈ Finset.range N, ∮ ξ in C(0, 1), g k ξ :=
      circleIntegral.integral_fun_sum fun k _ ↦ (hg_cont k).circleIntegrable zero_le_one
    rw [hsum_int, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ (hg_term k).symm

end Papers.arxiv_2406_17505
