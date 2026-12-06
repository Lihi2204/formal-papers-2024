module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hartmut Führ, Max Getter, "Energy
   Propagation in Scattering Convolution Networks Can Be Arbitrarily Slow", arXiv:2406.05121v2,
   https://arxiv.org/abs/2406.05121, DOI: https://doi.org/10.1016/j.acha.2025.101790. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_05121.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Papers.arxiv_2406_05121.FourierOperators
import Papers.arxiv_2406_05121.IntegralBounds
import Papers.arxiv_2406_05121.ParsevalFrame
import TauCeti.Analysis.Fourier.Continuous

/-!
# Weight Monotonicity Criteria, Kernel Decay Obstructions, Gaussian Kernel, and Frequency Radii

Differentiable monotonicity criteria for dominated weights, concrete fractional Sobolev,
logarithmic Sobolev, and polynomial weight classifications, the $k \le 2$ Fourier decay obstruction
for nonnegative $L^1(\mathbb{R}^d)$ kernels, the Gaussian kernel API, Chebyshev frequency-radius
estimates, and scale unboundedness for cone-annulus localized scattering filter banks in
`arXiv:2406.05121v2` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2406_05121.hasDerivAt_weightAux`,
  `Papers.arxiv_2406_05121.monotoneOn_weightAux_of_deriv`,
  `Papers.arxiv_2406_05121.monotoneOn_weightAux_Ici_of_deriv`: derivative criteria for
  simultaneous monotonicity of $\omega$ and $h_{k,\omega}$.
* `Papers.arxiv_2406_05121.sobolevWeight_pos_and_monotone`,
  `Papers.arxiv_2406_05121.monotoneOn_weightAux_sobolevWeight`,
  `Papers.arxiv_2406_05121.isStronglyDomWeight_sobolevWeight`,
  `Papers.arxiv_2406_05121.not_isWeaklyDomWeight_sobolevWeight_half`,
  `Papers.arxiv_2406_05121.isWeaklyDomWeight_logSobolevWeight`,
  `Papers.arxiv_2406_05121.isStronglyDomWeight_logSobolevWeight`,
  `Papers.arxiv_2406_05121.monotoneOn_weightAux_one_sqrt`,
  `Papers.arxiv_2406_05121.not_isWeaklyDomWeight_one_sqrt`,
  `Papers.arxiv_2406_05121.monotoneOn_weightAux_two_id`,
  `Papers.arxiv_2406_05121.not_isWeaklyDomWeight_two_id`,
  `Papers.arxiv_2406_05121.isWeaklyDomWeight_two_of_le`: concrete weight classifications and
  boundary cases.
* `Papers.arxiv_2406_05121.order_le_two_of_one_sub_fourier_sq_le`: $k \le 2$ obstruction for
  nonnegative $L^1(\mathbb{R}^d)$ kernels with $1 - |\widehat{\vartheta}(\xi)|^2 \le C \|\xi\|^k$.
* `Papers.arxiv_2406_05121.gaussianKernel`, `Papers.arxiv_2406_05121.integrable_gaussianKernel`,
  `Papers.arxiv_2406_05121.memLp_gaussianKernel`,
  `Papers.arxiv_2406_05121.gaussianKernel_nonneg`,
  `Papers.arxiv_2406_05121.fourier_gaussianKernel_apply`,
  `Papers.arxiv_2406_05121.norm_fourier_gaussianKernel`,
  `Papers.arxiv_2406_05121.one_sub_norm_fourier_gaussianKernel_sq_le`: Gaussian kernel API.
* `Papers.arxiv_2406_05121.freqRadius_nonneg`,
  `Papers.arxiv_2406_05121.exists_min_freqRadius`,
  `Papers.arxiv_2406_05121.freqRadius_pos_of_isBounded`,
  `Papers.arxiv_2406_05121.freqRadius_pos_of_ne_zero`,
  `Papers.arxiv_2406_05121.tendsto_scale_atTop_of_isConeAnnulusLocalized`: Chebyshev frequency
  radius bounds and scale unboundedness.

## Source correspondence

* Section 3 (`ACHA_FuGe25.tex`, lines 1326–1348, 1370–1388, 1482–1534): weight
  monotonicity criteria, kernel decay order obstruction, Gaussian estimates, and circumradius
  properties.

## Formalization notes

None in this module.
-/

public section
noncomputable section

namespace Papers.arxiv_2406_05121

open MeasureTheory Complex Set Filter
open scoped Topology Matrix FourierTransform InnerProductSpace ENNReal

/-! ### Differentiable Weight Monotonicity Criteria -/

/-- Derivative of the auxiliary ratio $h_{k,\omega}(t) = t^k \omega(t)^{-2}$ at $t > 0$ when
$\omega(t) > 0$ and $\omega$ has derivative $\omega'$ at $t$. -/
theorem hasDerivAt_weightAux (k : ℝ) {ω : ℝ → ℝ} {t ω' : ℝ}
    (ht : 0 < t) (hω : 0 < ω t) (hderiv : HasDerivAt ω ω' t) :
    HasDerivAt (weightAux k ω)
      (t ^ (k - 1) * (ω t) ^ (-3 : ℤ) * (k * ω t - 2 * t * ω')) t := by
  have hpow : HasDerivAt (fun x : ℝ ↦ x ^ k) (k * t ^ (k - 1)) t :=
    Real.hasDerivAt_rpow_const (Or.inl ht.ne')
  have hinv : HasDerivAt (fun x : ℝ ↦ ((ω x) ^ 2)⁻¹)
      (-(2 * (ω t) ^ (2 - 1) * ω') / ((ω t) ^ 2) ^ 2) t :=
    (hderiv.pow 2).inv (pow_ne_zero 2 hω.ne')
  have hmul := hpow.mul hinv
  have hfn : ((fun x : ℝ ↦ x ^ k) * (fun x : ℝ ↦ ((ω x) ^ 2)⁻¹)) = weightAux k ω := by
    ext x
    simp only [Pi.mul_apply, weightAux_apply, zpow_neg]
    norm_cast
  rw [hfn] at hmul
  refine hmul.congr_deriv ?_
  have ht_eq : t ^ k = t ^ (k - 1) * t := by
    conv_lhs => rw [show k = (k - 1) + 1 by ring, Real.rpow_add ht, Real.rpow_one]
  have hω_eq : (ω t) ^ (-3 : ℤ) = ((ω t) ^ 3)⁻¹ := by
    rw [zpow_neg]
    norm_cast
  rw [ht_eq, hω_eq]
  field_simp
  ring

private lemma deriv_nonneg_of_weight_cond {k t ωt ω' : ℝ} (ht : 0 < t) (hω : 0 < ωt)
    (h0 : 0 ≤ 2 * t * ω') (h1 : 2 * t * ω' ≤ k * ωt) :
    0 ≤ ω' ∧ 0 ≤ t ^ (k - 1) * ωt ^ (-3 : ℤ) * (k * ωt - 2 * t * ω') := by
  have hω' : 0 ≤ ω' := nonneg_of_mul_nonneg_right h0 (by positivity)
  have haux : 0 ≤ t ^ (k - 1) * ωt ^ (-3 : ℤ) * (k * ωt - 2 * t * ω') :=
    mul_nonneg (mul_nonneg (Real.rpow_pos_of_pos ht _).le (zpow_pos hω _).le) (sub_nonneg.mpr h1)
  exact ⟨hω', haux⟩

/-- Differentiable criterion for simultaneous monotonicity of $\omega$ and $h_{k,\omega}$ on
$(T, \infty)$ when $T \ge 0$, $\omega(t) > 0$, and $0 \le 2 t \omega'(t) \le k \omega(t)$ for all
$t > T$. -/
theorem monotoneOn_weightAux_of_deriv {k : ℝ} {ω ω' : ℝ → ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hpos : ∀ t > T, 0 < ω t)
    (hderiv : ∀ t > T, HasDerivAt ω (ω' t) t ∧ 0 ≤ 2 * t * ω' t ∧ 2 * t * ω' t ≤ k * ω t) :
    MonotoneOn ω (Ioi T) ∧ MonotoneOn (weightAux k ω) (Ioi T) := by
  have haux_deriv : ∀ t ∈ Ioi T,
      HasDerivAt (weightAux k ω)
        (t ^ (k - 1) * (ω t) ^ (-3 : ℤ) * (k * ω t - 2 * t * ω' t)) t := by
    intro t ht
    rcases hderiv t ht with ⟨hd, -, -⟩
    exact hasDerivAt_weightAux k (hT.trans_lt ht) (hpos t ht) hd
  refine ⟨?_, ?_⟩
  · refine monotoneOn_of_deriv_nonneg (convex_Ioi T)
      (fun t ht ↦ (hderiv t ht).1.continuousAt.continuousWithinAt)
      (fun t ht ↦ (hderiv t (interior_subset ht)).1.differentiableAt.differentiableWithinAt) ?_
    intro t ht
    rw [interior_Ioi] at ht
    rcases hderiv t ht with ⟨hd, h0, h1⟩
    rw [hd.deriv]
    exact (deriv_nonneg_of_weight_cond (hT.trans_lt ht) (hpos t ht) h0 h1).1
  · refine monotoneOn_of_deriv_nonneg (convex_Ioi T)
      (fun t ht ↦ (haux_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (haux_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    rw [interior_Ioi] at ht
    rcases hderiv t ht with ⟨-, h0, h1⟩
    rw [(haux_deriv t ht).deriv]
    exact (deriv_nonneg_of_weight_cond (hT.trans_lt ht) (hpos t ht) h0 h1).2

/-- Closed-ray differentiable monotonicity criterion on $[T, \infty)$ for $T > 0$ when $\omega$ is
continuous and positive at $T$. -/
theorem monotoneOn_weightAux_Ici_of_deriv {k : ℝ} {ω ω' : ℝ → ℝ} {T : ℝ}
    (hT : 0 < T) (hcont : ContinuousAt ω T) (hωT : 0 < ω T) (hpos : ∀ t > T, 0 < ω t)
    (hderiv : ∀ t > T, HasDerivAt ω (ω' t) t ∧ 0 ≤ 2 * t * ω' t ∧ 2 * t * ω' t ≤ k * ω t) :
    MonotoneOn ω (Ici T) ∧ MonotoneOn (weightAux k ω) (Ici T) := by
  have haux_deriv : ∀ t ∈ Ioi T,
      HasDerivAt (weightAux k ω)
        (t ^ (k - 1) * (ω t) ^ (-3 : ℤ) * (k * ω t - 2 * t * ω' t)) t := by
    intro t ht
    rcases hderiv t ht with ⟨hd, -, -⟩
    exact hasDerivAt_weightAux k (hT.trans ht) (hpos t ht) hd
  have hcont_ω : ContinuousOn ω (Ici T) := by
    intro t ht
    rcases eq_or_lt_of_le (mem_Ici.mp ht) with rfl | hlt
    · exact hcont.continuousWithinAt
    · exact (hderiv t hlt).1.continuousAt.continuousWithinAt
  have hcont_aux_T : ContinuousAt (weightAux k ω) T := by
    have hpow : ContinuousAt (fun x : ℝ ↦ x ^ k) T :=
      (Real.continuousAt_rpow_const T k (Or.inl hT.ne')).comp continuousAt_id
    have hzpow : ContinuousAt (fun x : ℝ ↦ ((ω x) ^ 2)⁻¹) T :=
      (hcont.pow 2).inv₀ (pow_ne_zero 2 hωT.ne')
    have hfn : (fun x : ℝ ↦ x ^ k * ((ω x) ^ 2)⁻¹) = weightAux k ω := by
      ext x
      simp only [weightAux_apply, zpow_neg]
      norm_cast
    rw [← hfn]
    exact hpow.mul hzpow
  have hcont_aux : ContinuousOn (weightAux k ω) (Ici T) := by
    intro t ht
    rcases eq_or_lt_of_le (mem_Ici.mp ht) with rfl | hlt
    · exact hcont_aux_T.continuousWithinAt
    · exact (haux_deriv t hlt).continuousAt.continuousWithinAt
  refine ⟨?_, ?_⟩
  · refine monotoneOn_of_deriv_nonneg (convex_Ici T) hcont_ω ?_ ?_
    · rw [interior_Ici]
      exact fun t ht ↦ (hderiv t ht).1.differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      rcases hderiv t ht with ⟨hd, h0, h1⟩
      rw [hd.deriv]
      exact (deriv_nonneg_of_weight_cond (hT.trans ht) (hpos t ht) h0 h1).1
  · refine monotoneOn_of_deriv_nonneg (convex_Ici T) hcont_aux ?_ ?_
    · rw [interior_Ici]
      exact fun t ht ↦ (haux_deriv t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      rcases hderiv t ht with ⟨-, h0, h1⟩
      rw [(haux_deriv t ht).deriv]
      exact (deriv_nonneg_of_weight_cond (hT.trans ht) (hpos t ht) h0 h1).2

/-! ### Concrete Sobolev, Logarithmic Sobolev, and Polynomial Weights -/

private lemma bddAbove_Ioo_of_monotoneOn_Ioi {f : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hmono : MonotoneOn f (Ioi 0)) : BddAbove (f '' Ioo 0 T) :=
  ⟨f T, by rintro _ ⟨t, ht, rfl⟩; exact hmono ht.1 hT ht.2.le⟩

/-- Positivity and monotonicity on $(0, \infty)$ of the fractional Sobolev weight
$\omega_s(t) = (1 + t^2)^{s/2}$ for $s \ge 0$. -/
theorem sobolevWeight_pos_and_monotone {s : ℝ} (hs : 0 ≤ s) :
    (∀ t : ℝ, 0 < sobolevWeight s t) ∧ MonotoneOn (sobolevWeight s) (Ioi 0) := by
  refine ⟨fun t ↦ ?_, fun x hx y hy hxy ↦ ?_⟩
  · rw [sobolevWeight_apply]
    exact Real.rpow_pos_of_pos (by positivity) _
  · rw [sobolevWeight_apply, sobolevWeight_apply]
    have hx' : 0 < x := mem_Ioi.mp hx
    exact Real.rpow_le_rpow (by positivity) (by nlinarith) (by positivity)

/-- Boundedness on $(0, 1)$ and monotonicity on $(0, \infty)$ of $h_{k, \omega_s}$ when
$k > 0$, $s > 0$, and $2 s \le k$. -/
theorem monotoneOn_weightAux_sobolevWeight {k s : ℝ} (_hk : 0 < k) (hs : 0 < s)
    (hsk : 2 * s ≤ k) :
    BddAbove (weightAux k (sobolevWeight s) '' Ioo 0 1) ∧
      MonotoneOn (weightAux k (sobolevWeight s)) (Ioi 0) := by
  let ω' : ℝ → ℝ := fun t ↦ s * t * (1 + t ^ 2) ^ (s / 2 - 1)
  have hcrit : MonotoneOn (sobolevWeight s) (Ioi 0) ∧
      MonotoneOn (weightAux k (sobolevWeight s)) (Ioi 0) := by
    refine monotoneOn_weightAux_of_deriv (ω' := ω') le_rfl
      (fun t _ ↦ (sobolevWeight_pos_and_monotone hs.le).1 t) fun t ht ↦ ?_
    have hbase : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) (2 * t) t := by
      simpa using (hasDerivAt_id t).pow 2 |>.const_add 1
    have hpow : HasDerivAt (sobolevWeight s) ((s / 2) * (1 + t ^ 2) ^ (s / 2 - 1) * (2 * t)) t := by
      have hfun : (fun x : ℝ ↦ (1 + x ^ 2) ^ (s / 2)) = sobolevWeight s := by
        ext x; rw [sobolevWeight_apply]
      rw [← hfun]
      exact (hbase.rpow_const (p := s / 2) (Or.inl (by positivity))).congr_deriv (by ring)
    have hderiv : HasDerivAt (sobolevWeight s) (ω' t) t := by
      refine hpow.congr_deriv ?_
      dsimp only [ω']
      ring
    have h1t : 0 < 1 + t ^ 2 := by positivity
    have h2t_eq : 2 * t * ω' t = (2 * s * (t ^ 2 / (1 + t ^ 2))) * sobolevWeight s t := by
      dsimp only [ω']
      rw [sobolevWeight_apply, show s / 2 - 1 = s / 2 + (-1 : ℝ) by ring, Real.rpow_add h1t,
        Real.rpow_neg_one]
      field_simp
    have hfrac_le : t ^ 2 / (1 + t ^ 2) ≤ 1 := (div_le_one h1t).mpr (by linarith)
    have hfrac_nn : 0 ≤ t ^ 2 / (1 + t ^ 2) := by positivity
    have hω_pos : 0 < sobolevWeight s t := (sobolevWeight_pos_and_monotone hs.le).1 t
    have hnonneg : 0 ≤ 2 * t * ω' t := by
      rw [h2t_eq]
      exact mul_nonneg (mul_nonneg (by positivity) hfrac_nn) hω_pos.le
    have hle : 2 * t * ω' t ≤ k * sobolevWeight s t := by
      rw [h2t_eq]
      have hcoeff : 2 * s * (t ^ 2 / (1 + t ^ 2)) ≤ k :=
        (mul_le_of_le_one_right (by positivity) hfrac_le).trans hsk
      exact mul_le_mul_of_nonneg_right hcoeff hω_pos.le
    exact ⟨hderiv, hnonneg, hle⟩
  exact ⟨bddAbove_Ioo_of_monotoneOn_Ioi zero_lt_one hcrit.2, hcrit.2⟩

private lemma weightAux_sobolevWeight_eq {k s t : ℝ} :
    weightAux k (sobolevWeight s) t = t ^ k * (1 + t ^ 2) ^ (-s) := by
  have h1t : 0 < 1 + t ^ 2 := by positivity
  rw [weightAux_apply, sobolevWeight_apply, zpow_neg]
  norm_cast
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul h1t.le, ← Real.rpow_neg h1t.le]
  ring_nf

/-- For $0 < 2 s < k$, the fractional Sobolev weight $\omega_s$ is strongly $t^k$-dominated. -/
theorem isStronglyDomWeight_sobolevWeight {k s : ℝ} (hk : 0 < k) (hs : 0 < s)
    (hsk : 2 * s < k) : IsStronglyDomWeight k (sobolevWeight s) := by
  have hpos_mono := sobolevWeight_pos_and_monotone hs.le
  have haux := monotoneOn_weightAux_sobolevWeight hk hs hsk.le
  rw [isStronglyDomWeight_iff, isWeaklyDomWeight_def]
  refine ⟨⟨hk, fun t _ ↦ hpos_mono.1 t, hpos_mono.2, 1, zero_lt_one, haux.1,
    haux.2.mono (Ici_subset_Ioi.mpr zero_lt_one), ?_⟩, haux.2⟩
  have hpow_pos : 0 < k - 2 * s := sub_pos.mpr hsk
  have hten : Tendsto (fun t : ℝ ↦ 2 ^ (-s) * t ^ (k - 2 * s)) atTop atTop :=
    Tendsto.const_mul_atTop (Real.rpow_pos_of_pos two_pos (-s)) (tendsto_rpow_atTop hpow_pos)
  refine tendsto_atTop_mono' atTop ?_ hten
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have h1t : 1 + t ^ 2 ≤ 2 * t ^ 2 := by nlinarith
  have hrpow : (1 + t ^ 2) ^ s ≤ 2 ^ s * t ^ (2 * s) := by
    calc (1 + t ^ 2) ^ s ≤ (2 * t ^ 2) ^ s :=
          Real.rpow_le_rpow (by positivity) h1t hs.le
      _ = 2 ^ s * (t ^ 2) ^ s := Real.mul_rpow two_pos.le (sq_nonneg t)
      _ = 2 ^ s * t ^ (2 * s) := by
          rw [← Real.rpow_natCast t 2, ← Real.rpow_mul ht0.le, Nat.cast_ofNat, mul_comm 2 s]
  have h2s : 0 < (2 : ℝ) ^ s * t ^ (2 * s) := by positivity
  have h1s : 0 < (1 + t ^ 2) ^ s := Real.rpow_pos_of_pos (by positivity) s
  rw [weightAux_sobolevWeight_eq, Real.rpow_neg (by positivity : (0 : ℝ) ≤ 1 + t ^ 2)]
  calc 2 ^ (-s) * t ^ (k - 2 * s)
      = (2 ^ s)⁻¹ * t ^ (k - 2 * s) := by rw [Real.rpow_neg two_pos.le]
    _ = t ^ k * (2 ^ s * t ^ (2 * s))⁻¹ := by
        rw [Real.rpow_sub ht0, mul_inv, div_eq_mul_inv]; ring
    _ ≤ t ^ k * ((1 + t ^ 2) ^ s)⁻¹ :=
        mul_le_mul_of_nonneg_left ((inv_le_inv₀ h2s h1s).mpr hrpow) (Real.rpow_pos_of_pos ht0 k).le

/-- At the critical order $s = k / 2$, the fractional Sobolev weight fails to be weakly
$t^k$-dominated because $h_{k, \omega_{k/2}}(t) < 1$ for all $t > 0$. -/
theorem not_isWeaklyDomWeight_sobolevWeight_half {k : ℝ} (hk : 0 < k) :
    ¬ IsWeaklyDomWeight k (sobolevWeight (k / 2)) := by
  rw [isWeaklyDomWeight_def]
  rintro ⟨-, -, -, -, -, -, -, hten⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp (tendsto_atTop.mp hten (1 : ℝ))
  let t : ℝ := max N 1
  have ht_ge : N ≤ t := le_max_left N 1
  have ht0 : 0 < t := zero_lt_one.trans_le (le_max_right N 1)
  have h1_le : 1 ≤ weightAux k (sobolevWeight (k / 2)) t := hN t ht_ge
  have hlt1 : weightAux k (sobolevWeight (k / 2)) t < 1 := by
    rw [weightAux_sobolevWeight_eq, Real.rpow_neg (by positivity)]
    have htk : t ^ k = (t ^ 2) ^ (k / 2) := by
      rw [← Real.rpow_natCast t 2, ← Real.rpow_mul ht0.le, Nat.cast_ofNat,
        mul_div_cancel₀ _ two_ne_zero]
    rw [htk, ← div_eq_mul_inv, ← Real.div_rpow (sq_nonneg t) (by positivity)]
    exact Real.rpow_lt_one (by positivity)
      ((div_lt_one (by positivity : 0 < 1 + t ^ 2)).mpr (by linarith)) (by positivity)
  linarith

private lemma logSobolev_base_gt_one {t : ℝ} (ht : 0 < t) :
    1 < Real.log (Real.exp 1 + t) := by
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ < Real.log (Real.exp 1 + t) := Real.log_lt_log (Real.exp_pos 1) (by linarith)

private lemma logSobolev_pos_and_monotone {s : ℝ} (hs : 0 ≤ s) :
    (∀ t > 0, 0 < logSobolevWeight s t) ∧ MonotoneOn (logSobolevWeight s) (Ioi 0) := by
  refine ⟨fun t ht ↦ ?_, fun x hx y hy hxy ↦ ?_⟩
  · rw [logSobolevWeight_apply]
    exact Real.rpow_pos_of_pos (zero_lt_one.trans (logSobolev_base_gt_one ht)) _
  · rw [logSobolevWeight_apply, logSobolevWeight_apply]
    have hx' : 0 < x := mem_Ioi.mp hx
    have hlogx : 0 < Real.log (Real.exp 1 + x) :=
      zero_lt_one.trans (logSobolev_base_gt_one hx')
    exact Real.rpow_le_rpow hlogx.le (Real.log_le_log (by positivity) (by linarith)) hs

private lemma hasDerivAt_logSobolevWeight {s t : ℝ} (ht : 0 < t) :
    HasDerivAt (logSobolevWeight s)
      (s * (Real.log (Real.exp 1 + t)) ^ (s - 1) / (Real.exp 1 + t)) t := by
  have harg : HasDerivAt (fun x : ℝ ↦ Real.exp 1 + x) 1 t := by
    simpa using (hasDerivAt_id t).const_add (Real.exp 1)
  have hlog : HasDerivAt (fun x : ℝ ↦ Real.log (Real.exp 1 + x)) (1 / (Real.exp 1 + t)) t := by
    simpa [one_div] using harg.log (by positivity)
  have hpow := hlog.rpow_const (p := s) (Or.inl (zero_lt_one.trans (logSobolev_base_gt_one ht)).ne')
  have hfun : (fun x : ℝ ↦ (Real.log (Real.exp 1 + x)) ^ s) = logSobolevWeight s := by
    ext x; rw [logSobolevWeight_apply]
  rw [← hfun]
  refine hpow.congr_deriv ?_
  ring

private lemma logSobolev_two_mul_deriv_eq {s t : ℝ} (ht : 0 < t) :
    2 * t * (s * (Real.log (Real.exp 1 + t)) ^ (s - 1) / (Real.exp 1 + t)) =
      (2 * s * (t / (Real.exp 1 + t)) * (Real.log (Real.exp 1 + t))⁻¹) *
        logSobolevWeight s t := by
  have hL : 0 < Real.log (Real.exp 1 + t) := zero_lt_one.trans (logSobolev_base_gt_one ht)
  rw [logSobolevWeight_apply, show s - 1 = s + (-1 : ℝ) by ring, Real.rpow_add hL,
    Real.rpow_neg_one]
  ring

private lemma tendsto_weightAux_logSobolevWeight {k s : ℝ} (hk : 0 < k) :
    Tendsto (weightAux k (logSobolevWeight s)) atTop atTop := by
  have hlo : (fun x : ℝ ↦ Real.log x ^ (2 * s)) =o[atTop] fun x : ℝ ↦ x ^ (k / 2) :=
    isLittleO_log_rpow_rpow_atTop (2 * s) (by positivity)
  have hcomp := hlo.comp_tendsto (tendsto_atTop_add_const_left atTop (Real.exp 1) tendsto_id)
  have hbound : ∀ᶠ t : ℝ in atTop,
      Real.log (Real.exp 1 + t) ^ (2 * s) ≤ (Real.exp 1 + t) ^ (k / 2) := by
    filter_upwards [hcomp.bound zero_lt_one, eventually_ge_atTop (0 : ℝ)] with t ht ht0
    simp only [Function.comp_apply, id_eq, one_mul, Real.norm_eq_abs] at ht
    have hnn : 0 ≤ (Real.exp 1 + t) ^ (k / 2) :=
      Real.rpow_nonneg (by linarith [Real.exp_pos 1]) (k / 2)
    exact (le_abs_self _).trans (ht.trans (abs_le.mpr ⟨by linarith, le_rfl⟩))
  have hten : Tendsto (fun t : ℝ ↦ 2 ^ (-(k / 2)) * t ^ (k / 2)) atTop atTop :=
    Tendsto.const_mul_atTop (Real.rpow_pos_of_pos two_pos _) (tendsto_rpow_atTop (by positivity))
  refine tendsto_atTop_mono' atTop ?_ hten
  filter_upwards [hbound, eventually_ge_atTop (Real.exp 1)] with t hlog ht
  have ht0 : 0 < t := (Real.exp_pos 1).trans_le ht
  have hL : 0 < Real.log (Real.exp 1 + t) := zero_lt_one.trans (logSobolev_base_gt_one ht0)
  have hsum_le : (Real.exp 1 + t) ^ (k / 2) ≤ 2 ^ (k / 2) * t ^ (k / 2) := by
    calc (Real.exp 1 + t) ^ (k / 2) ≤ (2 * t) ^ (k / 2) :=
          Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
      _ = 2 ^ (k / 2) * t ^ (k / 2) := Real.mul_rpow two_pos.le ht0.le
  have haux_eq : weightAux k (logSobolevWeight s) t =
      t ^ k * (Real.log (Real.exp 1 + t) ^ (2 * s))⁻¹ := by
    rw [weightAux_apply, logSobolevWeight_apply, zpow_neg]
    norm_cast
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hL.le]
    ring_nf
  rw [haux_eq, Real.rpow_neg two_pos.le]
  have hden : Real.log (Real.exp 1 + t) ^ (2 * s) ≤ 2 ^ (k / 2) * t ^ (k / 2) :=
    hlog.trans hsum_le
  have hinv : (2 ^ (k / 2) * t ^ (k / 2))⁻¹ ≤ (Real.log (Real.exp 1 + t) ^ (2 * s))⁻¹ :=
    (inv_le_inv₀ (by positivity) (Real.rpow_pos_of_pos hL _)).mpr hden
  have htk : t ^ k = t ^ (k / 2) * t ^ (k / 2) := by
    conv_lhs => rw [show k = k / 2 + k / 2 by ring, Real.rpow_add ht0]
  calc ((2 : ℝ) ^ (k / 2))⁻¹ * t ^ (k / 2)
      = t ^ k * (2 ^ (k / 2) * t ^ (k / 2))⁻¹ := by
        rw [htk]
        field_simp [(Real.rpow_pos_of_pos ht0 (k / 2)).ne']
    _ ≤ t ^ k * (Real.log (Real.exp 1 + t) ^ (2 * s))⁻¹ :=
        mul_le_mul_of_nonneg_left hinv (Real.rpow_pos_of_pos ht0 k).le

/-- Every logarithmic Sobolev weight $\omega_{s,\log}(t) = (\ln(e + t))^s$ ($s > 0$) is weakly
$t^k$-dominated for every $k > 0$. -/
theorem isWeaklyDomWeight_logSobolevWeight {k s : ℝ} (hk : 0 < k) (hs : 0 < s) :
    IsWeaklyDomWeight k (logSobolevWeight s) := by
  let T : ℝ := Real.exp (2 * s / k)
  have hT : 0 < T := Real.exp_pos _
  have hpos_mono := logSobolev_pos_and_monotone hs.le
  have hcont_T : ContinuousAt (logSobolevWeight s) T :=
    (hasDerivAt_logSobolevWeight hT).continuousAt
  let ω' : ℝ → ℝ := fun t ↦ s * (Real.log (Real.exp 1 + t)) ^ (s - 1) / (Real.exp 1 + t)
  have hmono_Ici := (monotoneOn_weightAux_Ici_of_deriv (ω' := ω') hT hcont_T (hpos_mono.1 T hT)
    (fun t ht ↦ hpos_mono.1 t (hT.trans ht)) fun t ht ↦ by
      have ht0 : 0 < t := hT.trans ht
      have hL : 0 < Real.log (Real.exp 1 + t) := zero_lt_one.trans (logSobolev_base_gt_one ht0)
      have hL_ge : 2 * s / k ≤ Real.log (Real.exp 1 + t) := by
        rw [← Real.log_exp (2 * s / k)]
        exact Real.log_le_log (Real.exp_pos _) (by dsimp only [T] at ht; linarith [Real.exp_pos 1])
      have hnonneg : 0 ≤ 2 * t * ω' t := by
        dsimp only [ω']
        rw [logSobolev_two_mul_deriv_eq ht0]
        exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by positivity))
          (inv_nonneg.mpr hL.le)) (hpos_mono.1 t ht0).le
      have hle : 2 * t * ω' t ≤ k * logSobolevWeight s t := by
        dsimp only [ω']
        rw [logSobolev_two_mul_deriv_eq ht0]
        have h1 : 2 * s ≤ k * Real.log (Real.exp 1 + t) := by
          calc 2 * s = k * (2 * s / k) := by field_simp
            _ ≤ k * Real.log (Real.exp 1 + t) := mul_le_mul_of_nonneg_left hL_ge hk.le
        have hfrac : t / (Real.exp 1 + t) ≤ 1 :=
          (div_le_one (by positivity : 0 < Real.exp 1 + t)).mpr (by linarith [Real.exp_pos 1])
        have hcoeff : 2 * s * (t / (Real.exp 1 + t)) * (Real.log (Real.exp 1 + t))⁻¹ ≤ k := by
          calc 2 * s * (t / (Real.exp 1 + t)) * (Real.log (Real.exp 1 + t))⁻¹
              ≤ 2 * s * 1 * (Real.log (Real.exp 1 + t))⁻¹ := by gcongr
            _ = 2 * s * (Real.log (Real.exp 1 + t))⁻¹ := by ring
            _ ≤ k * Real.log (Real.exp 1 + t) * (Real.log (Real.exp 1 + t))⁻¹ := by gcongr
            _ = k := by field_simp
        exact mul_le_mul_of_nonneg_right hcoeff (hpos_mono.1 t ht0).le
      exact ⟨hasDerivAt_logSobolevWeight ht0, hnonneg, hle⟩).2
  have hbdd : BddAbove (weightAux k (logSobolevWeight s) '' Ioo 0 T) := by
    refine ⟨T ^ k, ?_⟩
    rintro _ ⟨t, ⟨ht0, htT⟩, rfl⟩
    rw [weightAux_apply, logSobolevWeight_apply]
    have hL1 : 1 ≤ Real.log (Real.exp 1 + t) := (logSobolev_base_gt_one ht0).le
    have hω1 : 1 ≤ (Real.log (Real.exp 1 + t)) ^ s := Real.one_le_rpow hL1 hs.le
    have hωz : ((Real.log (Real.exp 1 + t)) ^ s) ^ (-2 : ℤ) ≤ 1 := by
      rw [zpow_neg]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ hω1)
    calc t ^ k * ((Real.log (Real.exp 1 + t)) ^ s) ^ (-2 : ℤ)
        ≤ t ^ k * 1 := mul_le_mul_of_nonneg_left hωz (Real.rpow_pos_of_pos ht0 k).le
      _ = t ^ k := mul_one _
      _ ≤ T ^ k := Real.rpow_le_rpow ht0.le htT.le hk.le
  rw [isWeaklyDomWeight_def]
  exact ⟨hk, hpos_mono.1, hpos_mono.2, T, hT, hbdd, hmono_Ici,
    tendsto_weightAux_logSobolevWeight hk⟩

/-- When $2 s \le k$, the logarithmic Sobolev weight $\omega_{s,\log}$ is strongly
$t^k$-dominated. -/
theorem isStronglyDomWeight_logSobolevWeight {k s : ℝ} (hk : 0 < k) (hs : 0 < s)
    (hsk : 2 * s ≤ k) : IsStronglyDomWeight k (logSobolevWeight s) := by
  rw [isStronglyDomWeight_iff]
  refine ⟨isWeaklyDomWeight_logSobolevWeight hk hs, ?_⟩
  have hpos_mono := logSobolev_pos_and_monotone hs.le
  let ω' : ℝ → ℝ := fun t ↦ s * (Real.log (Real.exp 1 + t)) ^ (s - 1) / (Real.exp 1 + t)
  refine (monotoneOn_weightAux_of_deriv (ω' := ω') le_rfl hpos_mono.1 fun t ht ↦ ?_).2
  have hL1 : 1 < Real.log (Real.exp 1 + t) := logSobolev_base_gt_one ht
  have hL : 0 < Real.log (Real.exp 1 + t) := zero_lt_one.trans hL1
  have hnonneg : 0 ≤ 2 * t * ω' t := by
    dsimp only [ω']
    rw [logSobolev_two_mul_deriv_eq ht]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by positivity))
      (inv_nonneg.mpr hL.le)) (hpos_mono.1 t ht).le
  have hle : 2 * t * ω' t ≤ k * logSobolevWeight s t := by
    dsimp only [ω']
    rw [logSobolev_two_mul_deriv_eq ht]
    have hfrac : t / (Real.exp 1 + t) ≤ 1 :=
      (div_le_one (by positivity : 0 < Real.exp 1 + t)).mpr (by linarith [Real.exp_pos 1])
    have hLinv : (Real.log (Real.exp 1 + t))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hL1.le
    have hcoeff : 2 * s * (t / (Real.exp 1 + t)) * (Real.log (Real.exp 1 + t))⁻¹ ≤ k := by
      calc 2 * s * (t / (Real.exp 1 + t)) * (Real.log (Real.exp 1 + t))⁻¹
          ≤ 2 * s * 1 * 1 := by gcongr
        _ = 2 * s := by ring
        _ ≤ k := hsk
    exact mul_le_mul_of_nonneg_right hcoeff (hpos_mono.1 t ht).le
  exact ⟨hasDerivAt_logSobolevWeight ht, hnonneg, hle⟩

private lemma weightAux_one_sqrt_eq {t : ℝ} (ht : 0 < t) :
    weightAux 1 Real.sqrt t = 1 := by
  rw [weightAux_apply, Real.rpow_one, zpow_neg]
  norm_cast
  rw [Real.sq_sqrt ht.le, mul_inv_cancel₀ ht.ne']

/-- Positivity and monotonicity of $\sqrt{t}$ together with monotonicity of $h_{1, \sqrt{\cdot}}$
on $(0, \infty)$. -/
theorem monotoneOn_weightAux_one_sqrt :
    (∀ t > 0, 0 < Real.sqrt t) ∧ MonotoneOn Real.sqrt (Ioi 0) ∧
      MonotoneOn (weightAux 1 Real.sqrt) (Ioi 0) := by
  refine ⟨fun _ ht ↦ Real.sqrt_pos.mpr ht, fun _ _ _ _ hxy ↦ Real.sqrt_le_sqrt hxy, ?_⟩
  intro x hx y hy _
  rw [weightAux_one_sqrt_eq hx, weightAux_one_sqrt_eq hy]

/-- The weight $t \mapsto \sqrt{t}$ fails to be weakly $t^1$-dominated because
$h_{1, \sqrt{\cdot}} \equiv 1$ on $(0, \infty)$. -/
theorem not_isWeaklyDomWeight_one_sqrt : ¬ IsWeaklyDomWeight 1 Real.sqrt := by
  rw [isWeaklyDomWeight_def]
  rintro ⟨-, -, -, -, -, -, -, hten⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp (tendsto_atTop.mp hten (2 : ℝ))
  have h1 := hN (max N 1) (le_max_left N 1)
  rw [weightAux_one_sqrt_eq (zero_lt_one.trans_le (le_max_right N 1))] at h1
  linarith

private lemma weightAux_two_id_eq {t : ℝ} (ht : 0 < t) :
    weightAux 2 id t = 1 := by
  rw [weightAux_apply, id_eq, zpow_neg]
  norm_cast
  rw [mul_inv_cancel₀ (sq_pos_of_pos ht).ne']

/-- Monotonicity of $\mathrm{id}$ and $h_{2, \mathrm{id}}$ on $(0, \infty)$. -/
theorem monotoneOn_weightAux_two_id :
    MonotoneOn (id : ℝ → ℝ) (Ioi 0) ∧ MonotoneOn (weightAux 2 id) (Ioi 0) := by
  refine ⟨fun _ _ _ _ hxy ↦ hxy, fun x hx y hy _ ↦ ?_⟩
  rw [weightAux_two_id_eq hx, weightAux_two_id_eq hy]

/-- The identity weight fails to be weakly $t^2$-dominated because $h_{2, \mathrm{id}} \equiv 1$
on $(0, \infty)$. -/
theorem not_isWeaklyDomWeight_two_id : ¬ IsWeaklyDomWeight 2 id := by
  rw [isWeaklyDomWeight_def]
  rintro ⟨-, -, -, -, -, -, -, hten⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp (tendsto_atTop.mp hten (2 : ℝ))
  have h1 := hN (max N 1) (le_max_left N 1)
  rw [weightAux_two_id_eq (zero_lt_one.trans_le (le_max_right N 1))] at h1
  linarith

/-- Any weakly $t^k$-dominated weight with $0 < k \le 2$ is also weakly $t^2$-dominated. -/
theorem isWeaklyDomWeight_two_of_le {k : ℝ} {ω : ℝ → ℝ} (_hk : 0 < k) (hk2 : k ≤ 2)
    (hdom : IsWeaklyDomWeight k ω) : IsWeaklyDomWeight 2 ω := by
  rw [isWeaklyDomWeight_def] at hdom ⊢
  rcases hdom with ⟨-, hω_pos, hω_mono, T, hT, hbdd, haux_mono, hten⟩
  have h2k : 0 ≤ 2 - k := sub_nonneg.mpr hk2
  have haux_eq : ∀ {t : ℝ}, 0 < t → weightAux 2 ω t = t ^ (2 - k) * weightAux k ω t := by
    intro t ht
    rw [weightAux_apply, weightAux_apply, ← mul_assoc, ← Real.rpow_add ht, sub_add_cancel]
  have haux_nn : ∀ {t : ℝ}, 0 < t → 0 ≤ weightAux k ω t := fun {t} ht ↦ by
    rw [weightAux_apply]
    exact mul_nonneg (Real.rpow_pos_of_pos ht k).le (zpow_pos (hω_pos t ht) _).le
  refine ⟨by positivity, hω_pos, hω_mono, T, hT, ?_, ?_, ?_⟩
  · obtain ⟨M, hM⟩ := hbdd
    refine ⟨T ^ (2 - k) * max M 0, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    have ht0 : 0 < t := ht.1
    have htk : weightAux k ω t ≤ max M 0 :=
      (hM ⟨t, ht, rfl⟩).trans (le_max_left M 0)
    rw [haux_eq ht0]
    exact mul_le_mul (Real.rpow_le_rpow ht0.le ht.2.le h2k) htk (haux_nn ht0)
      (Real.rpow_pos_of_pos hT _).le
  · intro x hx y hy hxy
    have hx0 : 0 < x := hT.trans_le hx
    have hy0 : 0 < y := hT.trans_le hy
    rw [haux_eq hx0, haux_eq hy0]
    exact mul_le_mul (Real.rpow_le_rpow hx0.le hxy h2k) (haux_mono hx hy hxy) (haux_nn hx0)
      (Real.rpow_pos_of_pos hy0 _).le
  · refine tendsto_atTop_mono' atTop ?_ hten
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have ht0 : 0 < t := zero_lt_one.trans_le ht
    rw [haux_eq ht0]
    exact le_mul_of_one_le_left (haux_nn ht0) (Real.one_le_rpow ht h2k)

/-! ### Kernel Decay Order Obstruction ($k \le 2$) -/

private lemma volume_hyperplane_eq_zero {d : ℕ} (i₀ : Fin d) (c : ℝ) :
    (volume : Measure (Eucl d)) {x : Eucl d | x i₀ = c} = 0 := by
  let φ : Eucl d →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ x i₀
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let e₀ : Eucl d := WithLp.toLp 2 (fun j : Fin d ↦ if j = i₀ then (1 : ℝ) else 0)
  have hne : LinearMap.ker φ ≠ ⊤ := by
    intro htop
    have hmem : e₀ ∈ LinearMap.ker φ := htop ▸ Submodule.mem_top
    rw [LinearMap.mem_ker] at hmem
    change (if i₀ = i₀ then (1 : ℝ) else 0) = 0 at hmem
    simp at hmem
  have hker : (volume : Measure (Eucl d)) (LinearMap.ker φ : Set (Eucl d)) = 0 :=
    Measure.addHaar_submodule volume (LinearMap.ker φ) hne
  have heq : {x : Eucl d | x i₀ = c} =
      (fun x : Eucl d ↦ (-c • e₀) + x) ⁻¹' (LinearMap.ker φ : Set (Eucl d)) := by
    ext x
    simp only [Set.mem_preimage, SetLike.mem_coe, LinearMap.mem_ker, Set.mem_ofPred_eq]
    change x i₀ = c ↔ (-c * (if i₀ = i₀ then (1 : ℝ) else 0) + x i₀) = 0
    simp only [↓reduceIte, mul_one]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [heq, measure_preimage_add]
  exact hker

private lemma tendsto_setIntegral_ball_inter {d : ℕ} {f : Eucl d → ℝ}
    (hf_int : Integrable f volume) {S : Set (Eucl d)} (hS : MeasurableSet S) :
    Tendsto (fun N : ℕ ↦ ∫ x in Metric.ball (0 : Eucl d) N ∩ S, f x) atTop
      (𝓝 (∫ x in S, f x)) := by
  have hpt : ∀ x : Eucl d, Tendsto (fun N : ℕ ↦
      (Metric.ball (0 : Eucl d) N ∩ S).indicator f x) atTop (𝓝 (S.indicator f x)) := by
    intro x
    obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    have hmem : x ∈ Metric.ball (0 : Eucl d) n := by
      rw [Metric.mem_ball, dist_zero_right]
      exact hN.trans_le (Nat.cast_le.mpr hn)
    by_cases hx : x ∈ S <;> simp [hmem, hx]
  have hfun : (fun N : ℕ ↦ ∫ x in Metric.ball (0 : Eucl d) N ∩ S, f x) =
      fun N : ℕ ↦ ∫ x : Eucl d, (Metric.ball (0 : Eucl d) N ∩ S).indicator f x :=
    funext fun N ↦ (integral_indicator (measurableSet_ball.inter hS)).symm
  rw [hfun, ← integral_indicator hS]
  exact tendsto_integral_of_dominated_convergence (fun x ↦ ‖f x‖)
    (fun n ↦ (hf_int.indicator (measurableSet_ball.inter hS)).aestronglyMeasurable)
    hf_int.norm (fun n ↦ Eventually.of_forall fun x ↦ norm_indicator_le_norm_self f x)
    (Eventually.of_forall hpt)

private lemma exists_separated_balls_pos_integral {d : ℕ} [NeZero d] {f : Eucl d → ℝ}
    (hf_int : Integrable f volume) (hf_nn : ∀ x, 0 ≤ f x) (hf_one : ∫ x, f x = 1) :
    ∃ (i₀ : Fin d) (a b R : ℝ), a < b ∧ 0 < R ∧
      0 < (∫ x in Metric.ball (0 : Eucl d) R ∩ {x : Eucl d | x i₀ ≤ a}, f x) ∧
      0 < (∫ y in Metric.ball (0 : Eucl d) R ∩ {y : Eucl d | b ≤ y i₀}, f y) := by
  let i₀ : Fin d := ⟨0, NeZero.pos d⟩
  let L : ℝ → ℝ := fun t ↦ ∫ x in {x : Eucl d | x i₀ ≤ t}, f x
  have hcoord : Measurable fun x : Eucl d ↦ x i₀ :=
    (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i₀).measurable
  have hmeas_le : ∀ t : ℝ, MeasurableSet {x : Eucl d | x i₀ ≤ t} := fun t ↦
    measurableSet_le hcoord measurable_const
  have hL_cont : Continuous L := by
    rw [continuous_iff_seqContinuous]
    intro u t hu
    have hae : ∀ᵐ x : Eucl d ∂volume,
        Tendsto (fun n : ℕ ↦ {x : Eucl d | x i₀ ≤ u n}.indicator f x) atTop
          (𝓝 ({x : Eucl d | x i₀ ≤ t}.indicator f x)) := by
      have hnull : (volume : Measure (Eucl d)) {x : Eucl d | x i₀ = t} = 0 :=
        volume_hyperplane_eq_zero i₀ t
      have hae_ne : ∀ᵐ x : Eucl d ∂volume, x i₀ ≠ t := by
        simpa [ae_iff] using hnull
      filter_upwards [hae_ne] with x hx
      rcases lt_or_gt_of_ne hx with hlt | hgt
      · have hev : ∀ᶠ n in atTop, x i₀ ≤ u n :=
          (hu.eventually (eventually_gt_nhds hlt)).mono fun _ hn ↦ hn.le
        refine tendsto_const_nhds.congr' (hev.mono fun n hn ↦ ?_)
        simp [hn, hlt.le]
      · have hev : ∀ᶠ n in atTop, u n < x i₀ := hu.eventually (eventually_lt_nhds hgt)
        refine tendsto_const_nhds.congr' (hev.mono fun n hn ↦ ?_)
        simp [not_le_of_gt hn, not_le_of_gt hgt]
    have hL_eq : L ∘ u = fun n : ℕ ↦ ∫ x : Eucl d, {x : Eucl d | x i₀ ≤ u n}.indicator f x :=
      funext fun n ↦ by
        dsimp only [Function.comp_apply, L]
        rw [integral_indicator (hmeas_le (u n))]
    have hLt : L t = ∫ x : Eucl d, {x : Eucl d | x i₀ ≤ t}.indicator f x := by
      dsimp only [L]; rw [integral_indicator (hmeas_le t)]
    rw [hL_eq, hLt]
    exact tendsto_integral_of_dominated_convergence (fun x ↦ ‖f x‖)
      (fun n ↦ (hf_int.indicator (hmeas_le (u n))).aestronglyMeasurable) hf_int.norm
      (fun n ↦ Eventually.of_forall fun x ↦ norm_indicator_le_norm_self f x) hae
  have hL_neg : Tendsto (fun n : ℕ ↦ L (-(n : ℝ))) atTop (𝓝 0) := by
    have hpt : ∀ x : Eucl d,
        Tendsto (fun n : ℕ ↦ {x : Eucl d | x i₀ ≤ -(n : ℝ)}.indicator f x) atTop (𝓝 0) := by
      intro x
      obtain ⟨N, hN⟩ := exists_nat_gt (-x i₀)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N] with n hn
      have hlt : -(n : ℝ) < x i₀ := by linarith [show (N : ℝ) ≤ n from Nat.cast_le.mpr hn]
      simp [not_le_of_gt hlt]
    simpa [L, integral_indicator (hmeas_le _)] using
      tendsto_integral_of_dominated_convergence (fun x ↦ ‖f x‖)
        (fun n ↦ (hf_int.indicator (hmeas_le (-(n : ℝ)))).aestronglyMeasurable) hf_int.norm
        (fun n ↦ Eventually.of_forall fun x ↦ norm_indicator_le_norm_self f x)
        (Eventually.of_forall hpt)
  have hL_pos : Tendsto (fun n : ℕ ↦ L (n : ℝ)) atTop (𝓝 1) := by
    have hpt : ∀ x : Eucl d,
        Tendsto (fun n : ℕ ↦ {x : Eucl d | x i₀ ≤ (n : ℝ)}.indicator f x) atTop (𝓝 (f x)) := by
      intro x
      obtain ⟨N, hN⟩ := exists_nat_ge (x i₀)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N] with n hn
      have hle : x i₀ ≤ (n : ℝ) := hN.trans (Nat.cast_le.mpr hn)
      simp [hle]
    simpa [L, hf_one, integral_indicator (hmeas_le _)] using
      tendsto_integral_of_dominated_convergence (fun x ↦ ‖f x‖)
        (fun n ↦ (hf_int.indicator (hmeas_le (n : ℝ))).aestronglyMeasurable) hf_int.norm
        (fun n ↦ Eventually.of_forall fun x ↦ norm_indicator_le_norm_self f x)
        (Eventually.of_forall hpt)
  obtain ⟨N₁, hN₁⟩ := (hL_neg.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists
  obtain ⟨N₂, hN₂⟩ := (hL_pos.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))).exists
  have hle_N : -(N₁ : ℝ) ≤ (N₂ : ℝ) := by
    linarith [show (0 : ℝ) ≤ N₁ from Nat.cast_nonneg _, show (0 : ℝ) ≤ N₂ from Nat.cast_nonneg _]
  obtain ⟨c, -, hc⟩ := intermediate_value_Icc hle_N hL_cont.continuousOn ⟨hN₁.le, hN₂.le⟩
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hL_cont.continuousAt (1 / 4) (by norm_num)
  let a : ℝ := c - δ / 2
  let b : ℝ := c + δ / 2
  have ha_val : 1 / 4 < L a := by
    have hdist := hδ (show dist a c < δ by
      rw [Real.dist_eq, abs_of_neg (by dsimp only [a]; linarith)]
      dsimp only [a]; linarith)
    rw [Real.dist_eq, hc] at hdist
    linarith [(abs_lt.mp hdist).1]
  have hb_val : L b < 3 / 4 := by
    have hdist := hδ (show dist b c < δ by
      rw [Real.dist_eq, abs_of_pos (by dsimp only [b]; linarith)]
      dsimp only [b]; linarith)
    rw [Real.dist_eq, hc] at hdist
    linarith [(abs_lt.mp hdist).2]
  have hmeas_ge : ∀ t : ℝ, MeasurableSet {y : Eucl d | t ≤ y i₀} := fun t ↦
    measurableSet_le measurable_const hcoord
  have hRb_pos : 1 / 4 < ∫ y in {y : Eucl d | b ≤ y i₀}, f y := by
    have hpart : L b + ∫ y in {y : Eucl d | b < y i₀}, f y = 1 := by
      have hcompl : {y : Eucl d | b < y i₀} = {x : Eucl d | x i₀ ≤ b}ᶜ := by
        ext y; simp [not_le]
      dsimp only [L]
      rw [hcompl, ← hf_one]
      exact integral_add_compl (hmeas_le b) hf_int
    have hle_int : ∫ y in {y : Eucl d | b < y i₀}, f y ≤ ∫ y in {y : Eucl d | b ≤ y i₀}, f y :=
      setIntegral_mono_set hf_int.integrableOn (Eventually.of_forall hf_nn)
        (Eventually.of_forall fun _ hy ↦ (mem_ofPred_eq.mp hy).le)
    linarith
  let S₁ : Set (Eucl d) := {x : Eucl d | x i₀ ≤ a}
  let S₂ : Set (Eucl d) := {y : Eucl d | b ≤ y i₀}
  have hten₁ := tendsto_setIntegral_ball_inter hf_int (hmeas_le a)
  have hten₂ := tendsto_setIntegral_ball_inter hf_int (hmeas_ge b)
  obtain ⟨R, hR1, hR2, hR_pos⟩ :=
    ((hten₁.eventually (Ioi_mem_nhds (by linarith : (0 : ℝ) < L a))).and
      ((hten₂.eventually (Ioi_mem_nhds (by linarith : (0 : ℝ) < ∫ y in S₂, f y))).and
        (eventually_ge_atTop 1))).exists
  exact ⟨i₀, a, b, (R : ℝ), by dsimp only [a, b]; linarith, Nat.cast_pos.mpr hR_pos, hR1, hR2⟩

private lemma one_sub_norm_fourier_sq_eq {d : ℕ} {ϑ : Eucl d → ℂ} {f : Eucl d → ℝ}
    (hf_eq : ∀ x, ϑ x = (f x : ℂ)) (hf_int : Integrable f volume) (hf_one : ∫ x, f x = 1)
    (ξ : Eucl d) :
    1 - ‖𝓕 ϑ ξ‖ ^ 2 =
      ∫ p : Eucl d × Eucl d,
        f p.1 * f p.2 * (1 - Real.cos (2 * Real.pi * ⟪p.1 - p.2, ξ⟫_ℝ)) := by
  let g₁ : Eucl d → ℂ := fun x ↦ Complex.exp (-2 * Real.pi * Complex.I * ⟪x, ξ⟫_ℝ) * (f x : ℂ)
  let g₂ : Eucl d → ℂ := fun y ↦ Complex.exp (2 * Real.pi * Complex.I * ⟪y, ξ⟫_ℝ) * (f y : ℂ)
  have hF : 𝓕 ϑ ξ = ∫ x : Eucl d, g₁ x := by
    rw [Real.fourier_eq]
    refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
    dsimp only [g₁]
    rw [hf_eq v, Circle.smul_def, smul_eq_mul, Real.fourierChar_apply]
    push_cast
    ring_nf
  have hF_conj : starRingEnd ℂ (𝓕 ϑ ξ) = ∫ y : Eucl d, g₂ y := by
    rw [hF, ← integral_conj]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only [g₁, g₂]
    have htwo : starRingEnd ℂ (2 : ℂ) = 2 := map_ofNat (starRingEnd ℂ) 2
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    simp only [map_mul, map_neg, Complex.conj_ofReal, htwo, Complex.conj_I, neg_mul, neg_neg,
      mul_neg]
  have hprod_c : 𝓕 ϑ ξ * starRingEnd ℂ (𝓕 ϑ ξ) =
      ∫ p : Eucl d × Eucl d, g₁ p.1 * g₂ p.2 := by
    calc 𝓕 ϑ ξ * starRingEnd ℂ (𝓕 ϑ ξ)
        = (∫ x : Eucl d, g₁ x) * (∫ y : Eucl d, g₂ y) := by rw [hF_conj, hF]
      _ = ∫ p : Eucl d × Eucl d, g₁ p.1 * g₂ p.2 := by
          rw [← integral_prod_mul (μ := (volume : Measure (Eucl d)))
            (ν := (volume : Measure (Eucl d))) g₁ g₂]
          rfl
  have hnorm_sq : ((‖𝓕 ϑ ξ‖ ^ 2 : ℝ) : ℂ) = 𝓕 ϑ ξ * starRingEnd ℂ (𝓕 ϑ ξ) := by
    rw [Complex.mul_conj', Complex.ofReal_pow]
  have hre_sq : ‖𝓕 ϑ ξ‖ ^ 2 =
      ∫ p : Eucl d × Eucl d,
        f p.1 * f p.2 * Real.cos (2 * Real.pi * ⟪p.1 - p.2, ξ⟫_ℝ) := by
    have hprod_int : Integrable (fun p : Eucl d × Eucl d ↦ g₁ p.1 * g₂ p.2) volume := by
      have hg₁ : Integrable g₁ volume :=
        hf_int.ofReal.bdd_mul
          (Complex.continuous_exp.comp (by fun_prop : Continuous fun x : Eucl d ↦
            -2 * Real.pi * Complex.I * (⟪x, ξ⟫_ℝ : ℂ))).aestronglyMeasurable
          (Eventually.of_forall fun x ↦ by
            have heq : -2 * (Real.pi : ℂ) * Complex.I * (⟪x, ξ⟫_ℝ : ℂ) =
                ((-2 * Real.pi * ⟪x, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I := by push_cast; ring
            rw [heq, Complex.norm_exp_ofReal_mul_I])
      have hg₂ : Integrable g₂ volume :=
        hf_int.ofReal.bdd_mul
          (Complex.continuous_exp.comp (by fun_prop : Continuous fun y : Eucl d ↦
            2 * Real.pi * Complex.I * (⟪y, ξ⟫_ℝ : ℂ))).aestronglyMeasurable
          (Eventually.of_forall fun y ↦ by
            have heq : 2 * (Real.pi : ℂ) * Complex.I * (⟪y, ξ⟫_ℝ : ℂ) =
                ((2 * Real.pi * ⟪y, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I := by push_cast; ring
            rw [heq, Complex.norm_exp_ofReal_mul_I])
      simpa only [Measure.volume_eq_prod] using hg₁.mul_prod hg₂
    have hre := congrArg Complex.re (hnorm_sq.trans hprod_c)
    rw [Complex.ofReal_re] at hre
    change ‖𝓕 ϑ ξ‖ ^ 2 = Complex.reCLM (∫ p : Eucl d × Eucl d, g₁ p.1 * g₂ p.2) at hre
    rw [← Complex.reCLM.integral_comp_comm hprod_int] at hre
    refine hre.trans (integral_congr_ae (Eventually.of_forall fun p ↦ ?_))
    have hmul : g₁ p.1 * g₂ p.2 =
        ((f p.1 * f p.2 : ℝ) : ℂ) *
          Complex.exp (((-(2 * Real.pi * ⟪p.1 - p.2, ξ⟫_ℝ) : ℝ) : ℂ) * Complex.I) := by
      dsimp only [g₁, g₂]
      rw [mul_mul_mul_comm, ← Complex.exp_add, inner_sub_left]
      push_cast
      ring_nf
    change (g₁ p.1 * g₂ p.2).re = _
    rw [hmul, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  have hone : (1 : ℝ) = ∫ p : Eucl d × Eucl d, f p.1 * f p.2 := by
    calc (1 : ℝ) = (∫ x : Eucl d, f x) * (∫ y : Eucl d, f y) := by rw [hf_one, mul_one]
      _ = ∫ p : Eucl d × Eucl d, f p.1 * f p.2 := by
          rw [← integral_prod_mul (μ := (volume : Measure (Eucl d)))
            (ν := (volume : Measure (Eucl d))) f f, ← Measure.volume_eq_prod]
  have hint_prod : Integrable (fun p : Eucl d × Eucl d ↦ f p.1 * f p.2) volume := by
    simpa only [Measure.volume_eq_prod] using hf_int.mul_prod hf_int
  have hint_cos : Integrable (fun p : Eucl d × Eucl d ↦
      f p.1 * f p.2 * Real.cos (2 * Real.pi * ⟪p.1 - p.2, ξ⟫_ℝ)) volume := by
    have h1 := hint_prod.bdd_mul
      ((Real.continuous_cos.comp (by fun_prop : Continuous fun p : Eucl d × Eucl d ↦
        2 * Real.pi * ⟪p.1 - p.2, ξ⟫_ℝ)).aestronglyMeasurable)
      (Eventually.of_forall fun p ↦ by
        simpa [Real.norm_eq_abs] using Real.abs_cos_le_one (2 * Real.pi * ⟪p.1 - p.2, ξ⟫_ℝ))
    exact h1.congr (Eventually.of_forall fun p ↦ by dsimp only [Function.comp_apply]; ring)
  conv_lhs => rw [hone, hre_sq, ← integral_sub hint_prod hint_cos]
  refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
  ring

/-- Nonnegative $L^1(\mathbb{R}^d)$ kernels with $|\widehat{\vartheta}(0)| = 1$ cannot satisfy
$1 - |\widehat{\vartheta}(\xi)|^2 \le C \|\xi\|_2^k$ for any order $k > 2$. -/
theorem order_le_two_of_one_sub_fourier_sq_le {d : ℕ} [NeZero d] (ϑ : Eucl d → ℂ)
    (hϑ_int : Integrable ϑ volume) (hϑ_nn : ∀ x, 0 ≤ (ϑ x).re ∧ (ϑ x).im = 0)
    (hϑ0 : ‖𝓕 ϑ 0‖ = 1) {k C : ℝ} (_hk : 0 < k) (hC : 0 < C)
    (hbound : ∀ ξ : Eucl d, 1 - ‖𝓕 ϑ ξ‖ ^ 2 ≤ C * ‖ξ‖ ^ k) :
    k ≤ 2 := by
  let f : Eucl d → ℝ := fun x ↦ (ϑ x).re
  have hf_eq : ∀ x, ϑ x = (f x : ℂ) := fun x ↦ Complex.ext rfl (hϑ_nn x).2
  have hf_nn : ∀ x, 0 ≤ f x := fun x ↦ (hϑ_nn x).1
  have hf_int : Integrable f volume := Complex.reCLM.integrable_comp hϑ_int
  have hf_one : ∫ x : Eucl d, f x = 1 := by
    have hF0 : 𝓕 ϑ 0 = ((∫ x : Eucl d, f x : ℝ) : ℂ) := by
      rw [Real.fourier_eq]
      have hcongr : (fun x : Eucl d ↦ 𝐞 (-⟪x, 0⟫_ℝ) • ϑ x) = fun x : Eucl d ↦ (f x : ℂ) := by
        ext x; simp [hf_eq x]
      rw [hcongr, integral_complex_ofReal]
    rw [hF0, Complex.norm_real, Real.norm_of_nonneg (integral_nonneg hf_nn)] at hϑ0
    exact hϑ0
  obtain ⟨i₀, a, b, R, hab, hR_pos, hI₁, hI₂⟩ :=
    exists_separated_balls_pos_integral hf_int hf_nn hf_one
  have hcoord : Measurable fun x : Eucl d ↦ x i₀ :=
    (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i₀).measurable
  let A₁ : Set (Eucl d) := Metric.ball (0 : Eucl d) R ∩ {x : Eucl d | x i₀ ≤ a}
  let A₂ : Set (Eucl d) := Metric.ball (0 : Eucl d) R ∩ {y : Eucl d | b ≤ y i₀}
  have hA₁_meas : MeasurableSet A₁ :=
    measurableSet_ball.inter (measurableSet_le hcoord measurable_const)
  have hA₂_meas : MeasurableSet A₂ :=
    measurableSet_ball.inter (measurableSet_le measurable_const hcoord)
  let e : Eucl d := EuclideanSpace.single i₀ (1 : ℝ)
  have he_norm : ‖e‖ = 1 := by simp [e, PiLp.norm_single]
  let c₀ : ℝ :=
    8 * (b - a) ^ 2 * ((∫ x in A₁, f x) * (∫ y in A₂, f y))
  have hc₀_pos : 0 < c₀ := by
    have hba : 0 < (b - a) ^ 2 := sq_pos_of_pos (sub_pos.mpr hab)
    exact mul_pos (mul_pos (by norm_num) hba) (mul_pos hI₁ hI₂)
  by_contra! hk2
  have hk_sub : 0 < k - 2 := sub_pos.mpr hk2
  let s₀ : ℝ := (4 * R)⁻¹
  have hs₀_pos : 0 < s₀ := inv_pos.mpr (by positivity)
  let s : ℝ := min s₀ (min 1 ((c₀ / (2 * C)) ^ (k - 2)⁻¹))
  have hs_pos : 0 < s :=
    lt_min hs₀_pos (lt_min one_pos (Real.rpow_pos_of_pos (div_pos hc₀_pos (by positivity)) _))
  have hs_le_s₀ : s ≤ s₀ := min_le_left _ _
  have hs_le_pow : s ≤ (c₀ / (2 * C)) ^ (k - 2)⁻¹ := (min_le_right _ _).trans (min_le_right _ _)
  let ξ : Eucl d := s • e
  have hξ_norm : ‖ξ‖ = s := by
    rw [norm_smul, Real.norm_of_nonneg hs_pos.le, he_norm, mul_one]
  have hint_prod : Integrable (fun p : Eucl d × Eucl d ↦ f p.1 * f p.2) volume := by
    simpa only [Measure.volume_eq_prod] using hf_int.mul_prod hf_int
  have hintegrand_int : Integrable (fun p : Eucl d × Eucl d ↦
      f p.1 * f p.2 * (1 - Real.cos (2 * Real.pi * ⟪p.1 - p.2, ξ⟫_ℝ))) volume := by
    have hcont_cos : Continuous fun p : Eucl d × Eucl d ↦
        (1 : ℝ) - Real.cos (2 * Real.pi * ⟪p.1 - p.2, ξ⟫_ℝ) :=
      continuous_const.sub (Real.continuous_cos.comp (by fun_prop))
    have h1 := hint_prod.bdd_mul (c := 2) hcont_cos.aestronglyMeasurable
      (Eventually.of_forall fun p ↦ by
        rw [Real.norm_eq_abs, abs_le]
        exact ⟨by linarith [Real.cos_le_one (2 * Real.pi * ⟪p.1 - p.2, ξ⟫_ℝ)],
          by linarith [Real.neg_one_le_cos (2 * Real.pi * ⟪p.1 - p.2, ξ⟫_ℝ)]⟩)
    exact h1.congr (Eventually.of_forall fun p ↦ by dsimp only; ring)
  have hintegrand_nn : ∀ p : Eucl d × Eucl d,
      0 ≤ f p.1 * f p.2 * (1 - Real.cos (2 * Real.pi * ⟪p.1 - p.2, ξ⟫_ℝ)) := fun p ↦
    mul_nonneg (mul_nonneg (hf_nn p.1) (hf_nn p.2))
      (sub_nonneg.mpr (Real.cos_le_one _))
  have hlow_set : c₀ * s ^ 2 ≤
      ∫ p in A₁ ×ˢ A₂, f p.1 * f p.2 * (1 - Real.cos (2 * Real.pi * ⟪p.1 - p.2, ξ⟫_ℝ)) := by
    have hlow_fn : ∀ p ∈ A₁ ×ˢ A₂,
        8 * (b - a) ^ 2 * s ^ 2 * (f p.1 * f p.2) ≤
          f p.1 * f p.2 * (1 - Real.cos (2 * Real.pi * ⟪p.1 - p.2, ξ⟫_ℝ)) := by
      rintro ⟨x, y⟩ ⟨hx, hy⟩
      have hxR : ‖x‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hx.1
      have hyR : ‖y‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hy.1
      have hx0 : |x i₀| < R := (PiLp.norm_apply_le (p := 2) x i₀).trans_lt hxR
      have hy0 : |y i₀| < R := (PiLp.norm_apply_le (p := 2) y i₀).trans_lt hyR
      have hdiff_abs : |x i₀ - y i₀| ≤ 2 * R := by
        calc |x i₀ - y i₀| ≤ |x i₀| + |y i₀| := abs_sub _ _
          _ ≤ R + R := add_le_add hx0.le hy0.le
          _ = 2 * R := by ring
      have hinner : ⟪x - y, ξ⟫_ℝ = s * (x i₀ - y i₀) := by
        dsimp only [ξ, e]
        rw [inner_smul_right, EuclideanSpace.inner_single_right]
        simp
      have harg_le : |2 * Real.pi * ⟪x - y, ξ⟫_ℝ| ≤ Real.pi := by
        rw [hinner, abs_mul, abs_mul, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos two_pos,
          abs_of_pos hs_pos]
        calc 2 * Real.pi * (s * |x i₀ - y i₀|)
            ≤ 2 * Real.pi * (s₀ * (2 * R)) := by gcongr
          _ = Real.pi := by dsimp only [s₀]; field_simp; norm_num
      have hcos := Real.cos_le_one_sub_mul_cos_sq harg_le
      have h1sub : 8 * s ^ 2 * (x i₀ - y i₀) ^ 2 ≤
          1 - Real.cos (2 * Real.pi * ⟪x - y, ξ⟫_ℝ) := by
        have hsin : 2 / Real.pi ^ 2 * (2 * Real.pi * ⟪x - y, ξ⟫_ℝ) ^ 2 =
            8 * s ^ 2 * (x i₀ - y i₀) ^ 2 := by
          rw [hinner]; field_simp; ring
        linarith
      have hba_sq : (b - a) ^ 2 ≤ (x i₀ - y i₀) ^ 2 := by
        have hle : b - a ≤ y i₀ - x i₀ := sub_le_sub hy.2 hx.2
        have hneg : b - a ≤ -(x i₀ - y i₀) := by linarith
        nlinarith [sub_pos.mpr hab]
      have h2 : 8 * (b - a) ^ 2 * s ^ 2 ≤ 1 - Real.cos (2 * Real.pi * ⟪x - y, ξ⟫_ℝ) := by
        have h3 : 8 * (b - a) ^ 2 * s ^ 2 ≤ 8 * s ^ 2 * (x i₀ - y i₀) ^ 2 := by
          have hs2 : 0 ≤ 8 * s ^ 2 := by positivity
          nlinarith
        exact h3.trans h1sub
      calc 8 * (b - a) ^ 2 * s ^ 2 * (f x * f y)
          = (f x * f y) * (8 * (b - a) ^ 2 * s ^ 2) := by ring
        _ ≤ (f x * f y) * (1 - Real.cos (2 * Real.pi * ⟪x - y, ξ⟫_ℝ)) :=
            mul_le_mul_of_nonneg_left h2 (mul_nonneg (hf_nn x) (hf_nn y))
    have hlhs_int : IntegrableOn (fun p : Eucl d × Eucl d ↦
        8 * (b - a) ^ 2 * s ^ 2 * (f p.1 * f p.2)) (A₁ ×ˢ A₂) volume :=
      (hint_prod.integrableOn).const_mul _
    have hrhs_int : IntegrableOn (fun p : Eucl d × Eucl d ↦
        f p.1 * f p.2 * (1 - Real.cos (2 * Real.pi * ⟪p.1 - p.2, ξ⟫_ℝ))) (A₁ ×ˢ A₂) volume :=
      hintegrand_int.integrableOn
    have hmono := setIntegral_mono_on hlhs_int hrhs_int (hA₁_meas.prod hA₂_meas) hlow_fn
    have hlhs_eq : (∫ p in A₁ ×ˢ A₂, 8 * (b - a) ^ 2 * s ^ 2 * (f p.1 * f p.2)) = c₀ * s ^ 2 := by
      rw [integral_const_mul, Measure.volume_eq_prod, setIntegral_prod_mul]
      dsimp only [c₀]
      ring
    rwa [hlhs_eq] at hmono
  have hle_full : c₀ * s ^ 2 ≤ 1 - ‖𝓕 ϑ ξ‖ ^ 2 := by
    refine hlow_set.trans ?_
    rw [one_sub_norm_fourier_sq_eq hf_eq hf_int hf_one ξ]
    exact setIntegral_le_integral hintegrand_int (Eventually.of_forall hintegrand_nn)
  have hfinal : c₀ * s ^ 2 ≤ C * s ^ k := hle_full.trans (by simpa [hξ_norm] using hbound ξ)
  have hdiv : c₀ ≤ C * s ^ (k - 2) := by
    have hsk_eq : s ^ k = s ^ (k - 2) * s ^ 2 := by
      conv_lhs => rw [show k = (k - 2) + 2 by ring, Real.rpow_add hs_pos]
      norm_num
    rw [hsk_eq, ← mul_assoc] at hfinal
    exact le_of_mul_le_mul_right hfinal (sq_pos_of_pos hs_pos)
  have hpow_le : s ^ (k - 2) ≤ c₀ / (2 * C) := by
    have h1 := Real.rpow_le_rpow hs_pos.le hs_le_pow hk_sub.le
    rw [← Real.rpow_mul (div_pos hc₀_pos (by positivity)).le, inv_mul_cancel₀ hk_sub.ne',
      Real.rpow_one] at h1
    exact h1
  have hcontra : c₀ ≤ c₀ / 2 := by
    calc c₀ ≤ C * s ^ (k - 2) := hdiv
      _ ≤ C * (c₀ / (2 * C)) := mul_le_mul_of_nonneg_left hpow_le hC.le
      _ = c₀ / 2 := by field_simp
  linarith

/-! ### Gaussian Kernel API -/

/-- Standard $d$-dimensional Gaussian kernel $\vartheta(x) = e^{-\pi \|x\|_2^2}$. -/
def gaussianKernel (d : ℕ) (x : Eucl d) : ℂ :=
  Complex.exp (-((Real.pi : ℂ) * ((‖x‖ : ℂ) ^ 2)))

theorem gaussianKernel_def (d : ℕ) (x : Eucl d) :
    gaussianKernel d x = Complex.exp (-((Real.pi : ℂ) * ((‖x‖ : ℂ) ^ 2))) := by
  rfl

@[simp, grind =]
theorem gaussianKernel_apply (d : ℕ) (x : Eucl d) :
    gaussianKernel d x = Complex.exp (-((Real.pi : ℂ) * ((‖x‖ : ℂ) ^ 2))) := by
  rfl

/-- Integrability of the standard $d$-dimensional Gaussian kernel on $\mathbb{R}^d$. -/
theorem integrable_gaussianKernel (d : ℕ) : Integrable (gaussianKernel d) volume := by
  have hb : 0 < (Real.pi : ℂ).re := by simp [Real.pi_pos]
  have hc := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := Eucl d) hb 0 0
  refine hc.congr (Eventually.of_forall fun x ↦ ?_)
  simp [gaussianKernel_apply]

/-- Square-integrability (`MemLp · 2 volume`) of the standard $d$-dimensional Gaussian kernel on
$\mathbb{R}^d$. -/
theorem memLp_gaussianKernel (d : ℕ) : MemLp (gaussianKernel d) 2 volume := by
  have hmeas := (integrable_gaussianKernel d).aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq_norm hmeas).mpr ?_
  refine (integrable_gaussianKernel d).norm.mono' (hmeas.norm.pow 2)
    (Eventually.of_forall fun x ↦ ?_)
  have harg : -((Real.pi : ℂ) * ((‖x‖ : ℂ) ^ 2)) = ((-Real.pi * ‖x‖ ^ 2 : ℝ) : ℂ) := by
    push_cast; ring
  have hval : gaussianKernel d x = ((Real.exp (-Real.pi * ‖x‖ ^ 2) : ℝ) : ℂ) := by
    rw [gaussianKernel_apply, harg, ← Complex.ofReal_exp]
  have hle : Real.exp (-Real.pi * ‖x‖ ^ 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, sq_nonneg ‖x‖])
  rw [hval, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.norm_of_nonneg (sq_nonneg _)]
  nlinarith [Real.exp_pos (-Real.pi * ‖x‖ ^ 2)]

/-- Pointwise real-valued nonnegativity of `gaussianKernel`. -/
theorem gaussianKernel_nonneg (d : ℕ) (x : Eucl d) :
    0 ≤ (gaussianKernel d x).re ∧ (gaussianKernel d x).im = 0 := by
  have harg : -((Real.pi : ℂ) * ((‖x‖ : ℂ) ^ 2)) = ((-Real.pi * ‖x‖ ^ 2 : ℝ) : ℂ) := by
    push_cast; ring
  have hval : gaussianKernel d x = ((Real.exp (-Real.pi * ‖x‖ ^ 2) : ℝ) : ℂ) := by
    rw [gaussianKernel_apply, harg, ← Complex.ofReal_exp]
  rw [hval, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨(Real.exp_pos _).le, rfl⟩

/-- Explicit Fourier transform of the standard Gaussian kernel:
$\widehat{\vartheta}(\xi) = e^{-\pi \|\xi\|_2^2}$. -/
theorem fourier_gaussianKernel_apply (d : ℕ) (ξ : Eucl d) :
    𝓕 (gaussianKernel d) ξ = Complex.exp (-((Real.pi : ℂ) * ((‖ξ‖ : ℂ) ^ 2))) := by
  have hb : 0 < (Real.pi : ℂ).re := by simp [Real.pi_pos]
  have hfun : gaussianKernel d = fun x : Eucl d ↦ Complex.exp (-(Real.pi : ℂ) * (‖x‖ : ℂ) ^ 2) := by
    ext x
    rw [gaussianKernel_apply]
    ring_nf
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [hfun, fourier_gaussian_innerProductSpace hb ξ, div_self hpi, Complex.one_cpow, one_mul]
  congr 1
  field_simp

/-- Norm of the Fourier transform of the standard Gaussian kernel:
$\|\widehat{\vartheta}(\xi)\| = e^{-\pi \|\xi\|_2^2}$. -/
theorem norm_fourier_gaussianKernel (d : ℕ) (ξ : Eucl d) :
    ‖𝓕 (gaussianKernel d) ξ‖ = Real.exp (-Real.pi * ‖ξ‖ ^ 2) := by
  rw [fourier_gaussianKernel_apply]
  have harg : -((Real.pi : ℂ) * ((‖ξ‖ : ℂ) ^ 2)) = ((-Real.pi * ‖ξ‖ ^ 2 : ℝ) : ℂ) := by
    push_cast; ring
  have hval : Complex.exp (-((Real.pi : ℂ) * ((‖ξ‖ : ℂ) ^ 2))) =
      ((Real.exp (-Real.pi * ‖ξ‖ ^ 2) : ℝ) : ℂ) := by
    rw [harg, ← Complex.ofReal_exp]
  rw [hval, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]

/-- Quadratic order bound $1 - \|\widehat{\vartheta}(\xi)\|^2 \le 2 \pi \|\xi\|_2^2$ for the
standard $d$-dimensional Gaussian kernel. -/
theorem one_sub_norm_fourier_gaussianKernel_sq_le (d : ℕ) (ξ : Eucl d) :
    1 - ‖𝓕 (gaussianKernel d) ξ‖ ^ 2 ≤ 2 * Real.pi * ‖ξ‖ ^ 2 := by
  rw [norm_fourier_gaussianKernel, ← Real.exp_nat_mul]
  have hexp := Real.add_one_le_exp (-(2 * Real.pi * ‖ξ‖ ^ 2))
  have hmul : (2 : ℕ) * (-Real.pi * ‖ξ‖ ^ 2) = -(2 * Real.pi * ‖ξ‖ ^ 2) := by
    push_cast; ring
  rw [hmul]
  linarith

/-! ### Chebyshev Frequency Radius and Scale Unboundedness -/

/-- Nonnegativity of the Chebyshev frequency circumradius `freqRadius ψ`. -/
theorem freqRadius_nonneg {d : ℕ} (ψ : FilterFun d) : 0 ≤ freqRadius ψ := by
  rw [freqRadius_def]
  let S := tsupport (𝓕 (⇑ψ.1))
  let g : Eucl d → ℝ := fun ξ' ↦ sSup ((fun ξ : Eucl d ↦ ‖ξ - ξ'‖) '' S)
  refine le_csInf ⟨g 0, ⟨0, mem_univ 0, rfl⟩⟩ ?_
  rintro _ ⟨ξ', -, rfl⟩
  dsimp only [g]
  rcases S.eq_empty_or_nonempty with hS | ⟨η, hη⟩
  · dsimp only [S] at hS
    rw [hS, Set.image_empty, Real.sSup_empty]
  · by_cases hbdd : BddAbove ((fun ξ : Eucl d ↦ ‖ξ - ξ'‖) '' S)
    · exact (norm_nonneg (η - ξ')).trans (le_csSup hbdd ⟨η, hη, rfl⟩)
    · rw [Real.sSup_of_not_bddAbove hbdd]

/-- Attainment of the Chebyshev circumradius for a bandlimited filter: if
$\mathrm{supp}(\widehat{\psi}) \subseteq \overline{B_R(0)}$, then there exists a center
$\xi_\psi \in \mathbb{R}^d$ with $\|\xi - \xi_\psi\|_2 \le d_\psi$ for all
$\xi \in \mathrm{supp}(\widehat{\psi})$. -/
theorem exists_min_freqRadius {d : ℕ} (ψ : FilterFun d) {R : ℝ}
    (hsub : tsupport (𝓕 (⇑ψ.1)) ⊆ Metric.closedBall (0 : Eucl d) R) :
    ∃ ξ_ψ : Eucl d, ∀ ξ ∈ tsupport (𝓕 (⇑ψ.1)), ‖ξ - ξ_ψ‖ ≤ freqRadius ψ := by
  let S := tsupport (𝓕 (⇑ψ.1))
  rcases S.eq_empty_or_nonempty with hS | ⟨η₀, hη₀⟩
  · refine ⟨0, fun ξ hξ ↦ ?_⟩
    rw [show tsupport (𝓕 (⇑ψ.1)) = ∅ from hS] at hξ
    exact False.elim hξ
  have hη₀_norm : ‖η₀‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hsub hη₀
  have hR_nn : 0 ≤ R := (norm_nonneg η₀).trans hη₀_norm
  let g : Eucl d → ℝ := fun ξ' ↦ sSup ((fun ξ : Eucl d ↦ ‖ξ - ξ'‖) '' S)
  have hbdd_S : ∀ ξ' : Eucl d, BddAbove ((fun ξ : Eucl d ↦ ‖ξ - ξ'‖) '' S) := fun ξ' ↦
    ⟨R + ‖ξ'‖, by
      rintro _ ⟨ξ, hξ, rfl⟩
      have hξR : ‖ξ‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hsub hξ
      exact (norm_sub_le ξ ξ').trans (add_le_add hξR le_rfl)⟩
  have hle_diff : ∀ ξ₁ ξ₂ : Eucl d, g ξ₁ ≤ g ξ₂ + ‖ξ₁ - ξ₂‖ := fun ξ₁ ξ₂ ↦ by
    refine csSup_le ⟨‖η₀ - ξ₁‖, η₀, hη₀, rfl⟩ ?_
    rintro _ ⟨ξ, hξ, rfl⟩
    have hξ₂ : ‖ξ - ξ₂‖ ≤ g ξ₂ := le_csSup (hbdd_S ξ₂) ⟨ξ, hξ, rfl⟩
    calc ‖ξ - ξ₁‖ ≤ ‖ξ - ξ₂‖ + ‖ξ₂ - ξ₁‖ := norm_sub_le_norm_sub_add_norm_sub ξ ξ₂ ξ₁
      _ = ‖ξ - ξ₂‖ + ‖ξ₁ - ξ₂‖ := by rw [norm_sub_rev ξ₂ ξ₁]
      _ ≤ g ξ₂ + ‖ξ₁ - ξ₂‖ := add_le_add hξ₂ le_rfl
  have hcont : Continuous g := by
    rw [Metric.continuous_iff]
    intro ξ₀ ε hε
    refine ⟨ε, hε, fun {ξ'} hdist ↦ ?_⟩
    rw [Real.dist_eq, abs_lt]
    rw [dist_eq_norm] at hdist
    exact ⟨by linarith [hle_diff ξ₀ ξ', norm_sub_rev ξ' ξ₀], by linarith [hle_diff ξ' ξ₀]⟩
  let K : Set (Eucl d) := Metric.closedBall (0 : Eucl d) (2 * R + 1)
  have hK_comp : IsCompact K := isCompact_closedBall 0 (2 * R + 1)
  have hK_ne : K.Nonempty := ⟨0, Metric.mem_closedBall_self (by linarith)⟩
  obtain ⟨ξ_ψ, -, hmin⟩ := hK_comp.exists_isMinOn hK_ne hcont.continuousOn
  have hg0 : g 0 ≤ R := csSup_le ⟨‖η₀ - 0‖, η₀, hη₀, rfl⟩ <| by
    rintro _ ⟨ξ, hξ, rfl⟩
    simpa [Metric.mem_closedBall, dist_zero_right] using hsub hξ
  have h0K : (0 : Eucl d) ∈ K := Metric.mem_closedBall_self (by linarith)
  have hglob : ∀ ξ' : Eucl d, g ξ_ψ ≤ g ξ' := fun ξ' ↦ by
    by_cases hmem : ξ' ∈ K
    · exact hmin hmem
    · have hnorm : 2 * R + 1 < ‖ξ'‖ := by
        simpa [K, Metric.mem_closedBall, dist_zero_right] using hmem
      have hlow : R + 1 < g ξ' := by
        have hη_le : ‖η₀ - ξ'‖ ≤ g ξ' := le_csSup (hbdd_S ξ') ⟨η₀, hη₀, rfl⟩
        have htri : ‖ξ'‖ - ‖η₀‖ ≤ ‖η₀ - ξ'‖ := by
          simpa [norm_sub_rev] using norm_sub_norm_le ξ' η₀
        linarith
      exact (hmin h0K).trans (hg0.trans (by linarith))
  have hrad : g ξ_ψ ≤ freqRadius ψ := by
    rw [freqRadius_def]
    exact le_csInf ⟨g 0, ⟨0, mem_univ 0, rfl⟩⟩ (by rintro _ ⟨ξ', -, rfl⟩; exact hglob ξ')
  refine ⟨ξ_ψ, fun ξ hξ ↦ ?_⟩
  exact (le_csSup (hbdd_S ξ_ψ) ⟨ξ, hξ, rfl⟩).trans hrad

/-- Positivity of the Chebyshev circumradius `freqRadius ψ` for any nonzero filter
$\psi \in L^1(\mathbb{R}^d) \cap L^2(\mathbb{R}^d)$ with bounded frequency support when
$d \ge 1$. -/
theorem freqRadius_pos_of_isBounded {d : ℕ} [NeZero d] (ψ : FilterFun d)
    (hψ : ψ.1 ≠ 0) (hbdd : Bornology.IsBounded (tsupport (𝓕 (⇑ψ.1)))) :
    0 < freqRadius ψ := by
  have hF_ne_zero : ∃ ξ₀ : Eucl d, 𝓕 (⇑ψ.1) ξ₀ ≠ 0 := by
    by_contra! hall
    have hL2_zero : (𝓕 ψ.1 : L2Signal d) = 0 := by
      rw [Lp.ext_iff]
      filter_upwards [fourier_L2_ae_eq_fourier_L1 ψ.1 ψ.2,
        Lp.coeFn_zero ℂ 2 (volume : Measure (Eucl d))] with ξ h1 h2
      rw [h1, hall ξ, h2, Pi.zero_apply]
    have hnorm : ‖ψ.1‖ = 0 := by
      rw [← Lp.norm_fourier_eq ψ.1, hL2_zero, norm_zero]
    exact hψ (norm_eq_zero.mp hnorm)
  obtain ⟨ξ₀, hξ₀⟩ := hF_ne_zero
  have hopen : IsOpen {ξ : Eucl d | 𝓕 (⇑ψ.1) ξ ≠ 0} :=
    (continuous_fourier_filter ψ).isOpen_preimage _ isOpen_compl_singleton
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hopen ξ₀ hξ₀
  let u : Eucl d := EuclideanSpace.single ⟨0, NeZero.pos d⟩ (1 : ℝ)
  have hu : ‖u‖ = 1 := by simp [u, PiLp.norm_single]
  let ξ₁ : Eucl d := ξ₀ + (δ / 2) • u
  let ξ₂ : Eucl d := ξ₀ - (δ / 2) • u
  have hξ₁ : ξ₁ ∈ tsupport (𝓕 (⇑ψ.1)) := by
    refine subset_tsupport _ (hball ?_)
    dsimp only [ξ₁]
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hu, mul_one,
      Real.norm_of_nonneg (by linarith)]
    linarith
  have hξ₂ : ξ₂ ∈ tsupport (𝓕 (⇑ψ.1)) := by
    refine subset_tsupport _ (hball ?_)
    dsimp only [ξ₂]
    rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, hu, mul_one,
      Real.norm_of_nonneg (by linarith)]
    linarith
  rw [freqRadius_def]
  let S := tsupport (𝓕 (⇑ψ.1))
  let g : Eucl d → ℝ := fun ξ' ↦ sSup ((fun ξ : Eucl d ↦ ‖ξ - ξ'‖) '' S)
  have hbdd_S : ∀ ξ' : Eucl d, BddAbove ((fun ξ : Eucl d ↦ ‖ξ - ξ'‖) '' S) := fun ξ' ↦ by
    obtain ⟨R, hR⟩ := hbdd.subset_closedBall 0
    refine ⟨R + ‖ξ'‖, ?_⟩
    rintro _ ⟨ξ, hξ, rfl⟩
    have hξR : ‖ξ‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hξ
    exact (norm_sub_le ξ ξ').trans (add_le_add hξR le_rfl)
  have hlow : ∀ ξ' : Eucl d, δ / 2 ≤ g ξ' := fun ξ' ↦ by
    have h1 : ‖ξ₁ - ξ'‖ ≤ g ξ' := le_csSup (hbdd_S ξ') ⟨ξ₁, hξ₁, rfl⟩
    have h2 : ‖ξ₂ - ξ'‖ ≤ g ξ' := le_csSup (hbdd_S ξ') ⟨ξ₂, hξ₂, rfl⟩
    have hdiff : ξ₁ - ξ₂ = δ • u := by dsimp only [ξ₁, ξ₂]; module
    have hsum : δ ≤ ‖ξ₁ - ξ'‖ + ‖ξ₂ - ξ'‖ := by
      calc δ = ‖δ • u‖ := by rw [norm_smul, Real.norm_of_nonneg hδ_pos.le, hu, mul_one]
        _ = ‖ξ₁ - ξ₂‖ := by rw [hdiff]
        _ ≤ ‖ξ₁ - ξ'‖ + ‖ξ' - ξ₂‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ = ‖ξ₁ - ξ'‖ + ‖ξ₂ - ξ'‖ := by rw [norm_sub_rev ξ' ξ₂]
    linarith
  have hinf : δ / 2 ≤ sInf (g '' univ) :=
    le_csInf ⟨g 0, ⟨0, mem_univ 0, rfl⟩⟩ (by rintro _ ⟨ξ', -, rfl⟩; exact hlow ξ')
  exact lt_of_lt_of_le (half_pos hδ_pos) hinf

/-- Positivity of `freqRadius ψ` for any nonzero bandlimited filter with
$\mathrm{supp}(\widehat{\psi}) \subseteq \overline{B_R(0)}$ when $d \ge 1$. -/
theorem freqRadius_pos_of_ne_zero {d : ℕ} [NeZero d] (ψ : FilterFun d) (hψ : ψ.1 ≠ 0) {R : ℝ}
    (hsub : tsupport (𝓕 (⇑ψ.1)) ⊆ Metric.closedBall (0 : Eucl d) R) :
    0 < freqRadius ψ :=
  freqRadius_pos_of_isBounded ψ hψ ((Metric.isBounded_closedBall).subset hsub)

/-- Under cone-annulus localization of a scattering filter bank in dimension $d \ge 1$, the
frequency scale sequence $(r_j)_{j \ge 1}$ diverges to $+\infty$. -/
theorem tendsto_scale_atTop_of_isConeAnnulusLocalized {d : ℕ} [NeZero d] (χ : FilterFun d)
    (Ψ : Set (FilterFun d)) [IsScatteringFilterBank χ Ψ] {κ : ℕ} {r : ℕ → ℝ} {γ ρ : ℝ}
    (hloc : IsConeAnnulusLocalized Ψ κ r γ ρ) :
    Tendsto r atTop atTop := by
  by_contra hnot
  rw [Filter.tendsto_atTop] at hnot
  simp only [eventually_atTop, not_forall, not_exists, not_le] at hnot
  obtain ⟨M, hM⟩ := hnot
  rw [isConeAnnulusLocalized_def] at hloc
  rcases hloc with ⟨-, -, -, -, hr_mono, -, -, Ψpart, -, hΨ_eq, hsupp⟩
  have hr_le_M : ∀ j ≥ 1, r j ≤ M := fun j hj ↦ by
    obtain ⟨n, hn, hrn⟩ := hM j
    exact (hr_mono.monotoneOn (mem_Ici.mpr hj) (mem_Ici.mpr (hj.trans hn)) hn).trans hrn.le
  let R : ℝ := max M 0
  have hvan : ∀ ξ : Eucl d, R < ‖ξ‖ → ∀ ψ ∈ Ψ, 𝓕 (⇑ψ.1) ξ = 0 := fun ξ hξ ψ hψ ↦ by
    rw [hΨ_eq, mem_iUnion₂] at hψ
    rcases hψ with ⟨j, hj, hψj⟩
    have hj1 : 1 ≤ j := mem_Ici.mp hj
    rcases hsupp j hj1 ψ hψj with ⟨A, hA⟩
    by_contra hne
    have hmem := (hA (subset_tsupport _ (Function.mem_support.mpr hne))).2
    rw [mem_sphericalShell_zero_iff] at hmem
    have hle : r (j + κ) ≤ R :=
      (hr_le_M (j + κ) (by omega)).trans (le_max_left M 0)
    linarith
  obtain ⟨K, hK_comp, hK_sub⟩ :=
    mem_cocompact.mp ((tendsto_fourier_filter_cocompact χ).eventually
      (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2)))
  obtain ⟨R₁, hR₁⟩ := hK_comp.isBounded.subset_closedBall (0 : Eucl d)
  let R₂ : ℝ := max R R₁
  let U : Set (Eucl d) := {ξ : Eucl d | R₂ < ‖ξ‖}
  have hU_open : IsOpen U := isOpen_lt continuous_const continuous_norm
  let e₀ : Eucl d := EuclideanSpace.single ⟨0, NeZero.pos d⟩ (1 : ℝ)
  have he : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  let u : Eucl d := (max R₂ 0 + 1) • e₀
  have hu_norm : R₂ < ‖u‖ := by
    dsimp only [u]
    rw [norm_smul, Real.norm_of_nonneg (by positivity), he, mul_one]
    linarith [le_max_left R₂ 0]
  have hU_pos : (volume : Measure (Eucl d)) U ≠ 0 :=
    hU_open.measure_ne_zero volume ⟨u, hu_norm⟩
  have hnull : (volume : Measure (Eucl d))
      {ξ : Eucl d | ¬ HasSum (fun ψ : Ψ ↦ ‖𝓕 (⇑ψ.1.1) ξ‖ ^ 2) (1 - ‖𝓕 (⇑χ.1) ξ‖ ^ 2)} = 0 :=
    mem_ae_iff.mp (littlewoodPaley_ae χ Ψ)
  have hsub : U ⊆
      {ξ : Eucl d | ¬ HasSum (fun ψ : Ψ ↦ ‖𝓕 (⇑ψ.1.1) ξ‖ ^ 2) (1 - ‖𝓕 (⇑χ.1) ξ‖ ^ 2)} := by
    intro ξ hξ hsum
    have hR_lt : R < ‖ξ‖ := (le_max_left R R₁).trans_lt hξ
    have hR₁_lt : R₁ < ‖ξ‖ := (le_max_right R R₁).trans_lt hξ
    have hξK : ξ ∉ K := fun hmem ↦ by
      have hle : ‖ξ‖ ≤ R₁ := by simpa [Metric.mem_closedBall, dist_zero_right] using hR₁ hmem
      linarith
    have hχ_lt : ‖𝓕 (⇑χ.1) ξ‖ < 1 / 2 := by
      simpa [Metric.mem_ball, dist_zero_right] using hK_sub hξK
    have hzero : (fun ψ : Ψ ↦ ‖𝓕 (⇑ψ.1.1) ξ‖ ^ 2) = fun _ ↦ 0 := by
      ext ψ
      rw [hvan ξ hR_lt ψ.1 ψ.2, norm_zero, zero_pow two_ne_zero]
    rw [hzero] at hsum
    have heq : 1 - ‖𝓕 (⇑χ.1) ξ‖ ^ 2 = 0 := (hasSum_zero.unique hsum).symm
    have hsq : ‖𝓕 (⇑χ.1) ξ‖ ^ 2 < 1 / 4 := by nlinarith [norm_nonneg (𝓕 (⇑χ.1) ξ)]
    linarith
  exact hU_pos (measure_mono_null hsub hnull)

end Papers.arxiv_2406_05121
