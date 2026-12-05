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
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Papers.arxiv_2406_05121.CuspSignal
import Papers.arxiv_2406_05121.SmoothWavelets

/-!
# Compactly Supported Order-2 Schwartz Kernel (`compactQuadKernel` & `compactQuadEta`)

Construction of the nonnegative real-valued Schwartz kernel `compactQuadKernel` in dimension
$d = 1$ with compactly supported radial Fourier transform `compactQuadEta`, monotonicity of
`compactQuadEta` on $[0, \infty)$, and quadratic zero-frequency flatness
$1 - |\widehat{\vartheta_{\mathrm{quad}}}(\xi)|^2 \le C \|\xi\|_2^2$ for `arXiv:2406.05121v2`
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2406_05121.compactQuadKernel`, `Papers.arxiv_2406_05121.compactQuadEta`:
  nonnegative Schwartz kernel and radial Fourier profile.
* `Papers.arxiv_2406_05121.integrable_compactQuadKernel`,
  `Papers.arxiv_2406_05121.memLp_compactQuadKernel`,
  `Papers.arxiv_2406_05121.compactQuadKernel_nonneg`: $L^1 \cap L^2$ regularity and pointwise
  nonnegativity.
* `Papers.arxiv_2406_05121.compactQuadEta_zero`,
  `Papers.arxiv_2406_05121.compactQuadEta_mem_Icc`,
  `Papers.arxiv_2406_05121.compactQuadEta_eq_zero_of_one_le`,
  `Papers.arxiv_2406_05121.compactQuadEta_antitoneOn`,
  `Papers.arxiv_2406_05121.fourier_compactQuadKernel`,
  `Papers.arxiv_2406_05121.norm_fourier_compactQuadKernel`,
  `Papers.arxiv_2406_05121.one_sub_norm_fourier_compactQuadKernel_sq_le`: radial Fourier
  characterization, support enclosure, monotonicity, and quadratic zero-frequency flatness.

## Source correspondence

* Section 3 (`ACHA_FuGe25.tex`, lines 1354–1424): auxiliary kernel with
  $\widetilde{C} = 1$ and $k = 2$ used in `not_theorem_3_9_moreover`.

## Formalization notes

None in this module.
-/

public section
noncomputable section

namespace Papers.arxiv_2406_05121

open MeasureTheory Complex Set Filter FourierTransform
open scoped Topology Matrix FourierTransform InnerProductSpace ENNReal Convolution SchwartzMap

/-! ### Compactly Supported Order-2 Kernel (`compactQuadKernel` & `compactQuadEta`) -/

private def uQuadNormSq : ℝ :=
  ∫ t : ℝ, symSmoothCutoff (1 / 2) t ^ 2

private lemma uQuadNormSq_pos : 0 < uQuadNormSq := by
  have hint : Integrable (fun t : ℝ ↦ symSmoothCutoff (1 / 2) t ^ 2) volume := by
    have hsq : (fun t : ℝ ↦ symSmoothCutoff (1 / 2) t ^ 2) =
        fun t ↦ symSmoothCutoff (1 / 2) t * symSmoothCutoff (1 / 2) t :=
      funext fun t ↦ sq _
    rw [hsq]
    exact ((contDiff_symSmoothCutoff (by norm_num)).continuous.mul
      (contDiff_symSmoothCutoff (by norm_num)).continuous).integrable_of_hasCompactSupport
      (hasCompactSupport_symSmoothCutoff (by norm_num)).mul_left
  have hset : (∫ t in Icc (-(1 / 4 : ℝ)) (1 / 4), symSmoothCutoff (1 / 2) t ^ 2) = 1 / 2 := by
    have heq : Set.EqOn (fun t : ℝ ↦ symSmoothCutoff (1 / 2) t ^ 2) (fun _ ↦ 1)
        (Icc (-(1 / 4 : ℝ)) (1 / 4)) := fun t ht ↦ by
      dsimp only
      have ht' : |t| ≤ (1 / 2 : ℝ) / 2 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
      rw [symSmoothCutoff_eq_one (by norm_num) ht', one_pow]
    rw [setIntegral_congr_fun measurableSet_Icc heq, setIntegral_const, Real.volume_real_Icc]
    norm_num
  have hle := hset ▸ setIntegral_le_integral hint (Eventually.of_forall fun _ ↦ sq_nonneg _)
  change 1 / 2 ≤ uQuadNormSq at hle
  linarith

private def uQuad (t : ℝ) : ℝ :=
  (Real.sqrt uQuadNormSq)⁻¹ * symSmoothCutoff (1 / 2) t

private lemma uQuad_nonneg (t : ℝ) : 0 ≤ uQuad t :=
  mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (symSmoothCutoff_nonneg _ _)

private lemma uQuad_neg (t : ℝ) : uQuad (-t) = uQuad t := by
  simp [uQuad, symSmoothCutoff_neg]

private lemma uQuad_antitoneOn : AntitoneOn uQuad (Ici 0) := fun s hs t ht hst ↦
  mul_le_mul_of_nonneg_left (symSmoothCutoff_antitoneOn (by norm_num) hs ht hst)
    (inv_nonneg.mpr (Real.sqrt_nonneg _))

private lemma uQuad_eq_zero_of_half_le {t : ℝ} (ht : 1 / 2 ≤ |t|) : uQuad t = 0 := by
  rw [uQuad, symSmoothCutoff_eq_zero (by norm_num) ht, mul_zero]

private lemma integral_uQuad_sq : (∫ t : ℝ, uQuad t ^ 2) = 1 := by
  have heq : (fun t : ℝ ↦ uQuad t ^ 2) =
      fun t : ℝ ↦ (uQuadNormSq)⁻¹ * symSmoothCutoff (1 / 2) t ^ 2 := by
    ext t
    dsimp only [uQuad]
    rw [mul_pow, inv_pow, Real.sq_sqrt uQuadNormSq_pos.le]
  rw [heq, integral_const_mul]
  exact inv_mul_cancel₀ uQuadNormSq_pos.ne'

private lemma hasCompactSupport_uQuad : HasCompactSupport uQuad :=
  HasCompactSupport.comp_left (hasCompactSupport_symSmoothCutoff (by norm_num)) (by simp)

private lemma contDiff_uQuad : ContDiff ℝ (⊤ : ℕ∞) uQuad :=
  contDiff_const.mul (contDiff_symSmoothCutoff (by norm_num))

private def uQuadRS : 𝓢(ℝ, ℝ) :=
  hasCompactSupport_uQuad.toSchwartzMap contDiff_uQuad

private lemma uQuadRS_apply (t : ℝ) : uQuadRS t = uQuad t :=
  rfl

private def uQuadEuclS : 𝓢(Eucl 1, ℂ) :=
  ((hasCompactSupport_uQuad.comp_left Complex.ofReal_zero).comp_homeomorph
    eucl1LIE.toContinuousLinearEquiv.toHomeomorph).toSchwartzMap
    ((Complex.ofRealCLM.contDiff.comp contDiff_uQuad).comp
      eucl1LIE.toContinuousLinearEquiv.contDiff)

private lemma uQuadEuclS_apply (ξ : Eucl 1) : uQuadEuclS ξ = ((uQuad (ξ 0) : ℝ) : ℂ) := by
  change ((uQuad (eucl1LIE ξ) : ℝ) : ℂ) = ((uQuad (ξ 0) : ℝ) : ℂ)
  rw [eucl1LIE_apply]

private def wQuadS : 𝓢(Eucl 1, ℂ) :=
  𝓕⁻ uQuadEuclS

private lemma wQuadS_even_real (x : Eucl 1) : (wQuadS x).im = 0 ∧ wQuadS (-x) = wQuadS x :=
  fourierInv_even_real_of_even (fun ξ ↦ by simp [uQuadEuclS_apply, uQuad_neg])
    (fun ξ ↦ Complex.ofReal_im _) x

private def kQuadS : 𝓢(Eucl 1, ℂ) :=
  SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) wQuadS wQuadS

/-- Nonnegative real-valued Schwartz kernel $\vartheta_{\mathrm{quad}} \in L^1(\mathbb{R}) \cap
L^2(\mathbb{R})$ with compactly supported Fourier transform $\widehat{\vartheta_{\mathrm{quad}}}
= u_{\mathrm{quad}} \star u_{\mathrm{quad}}$ satisfying
$1 - |\widehat{\vartheta_{\mathrm{quad}}}(\xi)|^2 \le C \|\xi\|^2$. -/
def compactQuadKernel (x : Eucl 1) : ℂ :=
  ((‖wQuadS x‖ ^ 2 : ℝ) : ℂ)

private lemma compactQuadKernel_def (x : Eucl 1) :
    compactQuadKernel x = ((‖wQuadS x‖ ^ 2 : ℝ) : ℂ) := by
  rfl

private lemma compactQuadKernel_eq_kQuadS (x : Eucl 1) : compactQuadKernel x = kQuadS x := by
  have him : (wQuadS x).im = 0 := (wQuadS_even_real x).1
  have hre : wQuadS x = (((wQuadS x).re : ℝ) : ℂ) := Complex.ext rfl him
  have hnorm : ‖wQuadS x‖ ^ 2 = (wQuadS x).re ^ 2 := by
    conv_lhs => rw [hre, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [compactQuadKernel, hnorm, kQuadS, SchwartzMap.pairing_apply_apply,
    ContinuousLinearMap.mul_apply']
  conv_rhs => rw [hre, ← Complex.ofReal_mul, ← sq]

/-- Radial Fourier modulus profile $\eta_{\mathrm{quad}}(t) = (u_{\mathrm{quad}} \star
u_{\mathrm{quad}})(t)$ of `compactQuadKernel`. -/
def compactQuadEta (t : ℝ) : ℝ :=
  ∫ y : ℝ, uQuad y * uQuad (t - y)

private lemma compactQuadEta_def (t : ℝ) : compactQuadEta t = ∫ y : ℝ, uQuad y * uQuad (t - y) := by
  rfl

/-- Integrability of `compactQuadKernel` on $\mathbb{R}$. -/
theorem integrable_compactQuadKernel : Integrable compactQuadKernel volume :=
  kQuadS.integrable.congr (Eventually.of_forall fun x ↦ (compactQuadKernel_eq_kQuadS x).symm)

/-- Square-integrability of `compactQuadKernel` on $\mathbb{R}$. -/
theorem memLp_compactQuadKernel : MemLp compactQuadKernel 2 volume :=
  (kQuadS.memLp 2 volume).ae_eq (Eventually.of_forall fun x ↦ (compactQuadKernel_eq_kQuadS x).symm)

/-- Pointwise nonnegativity and zero imaginary part of `compactQuadKernel`. -/
theorem compactQuadKernel_nonneg (x : Eucl 1) :
    0 ≤ (compactQuadKernel x).re ∧ (compactQuadKernel x).im = 0 := by
  rw [compactQuadKernel, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨sq_nonneg _, rfl⟩

/-- Normalization at zero frequency: `compactQuadEta 0 = 1`. -/
theorem compactQuadEta_zero : compactQuadEta 0 = 1 := by
  rw [compactQuadEta]
  have heq : (fun y : ℝ ↦ uQuad y * uQuad (0 - y)) = fun y ↦ uQuad y ^ 2 := by
    ext y; rw [zero_sub, uQuad_neg, sq]
  rw [heq, integral_uQuad_sq]

/-- Range enclosure `compactQuadEta t ∈ [0, 1]` for all $t \ge 0$. -/
theorem compactQuadEta_mem_Icc {t : ℝ} (_ht : 0 ≤ t) : compactQuadEta t ∈ Icc 0 1 := by
  have hint_sq : Integrable (fun y : ℝ ↦ uQuad y ^ 2) volume := by
    have hsq : (fun y : ℝ ↦ uQuad y ^ 2) = fun y ↦ uQuad y * uQuad y := funext fun y ↦ sq _
    rw [hsq]
    exact (contDiff_uQuad.continuous.mul contDiff_uQuad.continuous).integrable_of_hasCompactSupport
      hasCompactSupport_uQuad.mul_left
  have hint_shift : Integrable (fun y : ℝ ↦ uQuad (t - y) ^ 2) volume :=
    ((Measure.measurePreserving_sub_left volume t).integrable_comp_of_integrable hint_sq).congr
      (Eventually.of_forall fun y ↦ rfl)
  have hint_prod : Integrable (fun y : ℝ ↦ uQuad y * uQuad (t - y)) volume := by
    refine ((hint_sq.add hint_shift).div_const 2).mono'
      ((contDiff_uQuad.continuous.mul (contDiff_uQuad.continuous.comp
        (continuous_const.sub continuous_id))).aestronglyMeasurable)
      (Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (uQuad_nonneg _) (uQuad_nonneg _))]
    change uQuad y * uQuad (t - y) ≤ (uQuad y ^ 2 + uQuad (t - y) ^ 2) / 2
    nlinarith [sq_nonneg (uQuad y - uQuad (t - y))]
  refine ⟨integral_nonneg fun y ↦ mul_nonneg (uQuad_nonneg _) (uQuad_nonneg _), ?_⟩
  have hle : ∫ y : ℝ, uQuad y * uQuad (t - y) ≤ ∫ y : ℝ, (uQuad y ^ 2 + uQuad (t - y) ^ 2) / 2 :=
    integral_mono hint_prod ((hint_sq.add hint_shift).div_const 2) fun y ↦ by
      change uQuad y * uQuad (t - y) ≤ (uQuad y ^ 2 + uQuad (t - y) ^ 2) / 2
      nlinarith [sq_nonneg (uQuad y - uQuad (t - y))]
  have hsum : ∫ y : ℝ, (uQuad y ^ 2 + uQuad (t - y) ^ 2) / 2 = 1 := by
    rw [integral_div, integral_add hint_sq hint_shift,
      integral_sub_left_eq_self (fun y : ℝ ↦ uQuad y ^ 2) volume t, integral_uQuad_sq]
    norm_num
  exact hle.trans_eq hsum

/-- Compact frequency support: `compactQuadEta t = 0` for $t \ge 1$. -/
theorem compactQuadEta_eq_zero_of_one_le {t : ℝ} (ht : 1 ≤ t) : compactQuadEta t = 0 := by
  rw [compactQuadEta]
  have h0 : (fun y : ℝ ↦ uQuad y * uQuad (t - y)) = fun _ ↦ 0 := by
    ext y
    by_cases hy : (1 / 2 : ℝ) ≤ |y|
    · rw [uQuad_eq_zero_of_half_le hy, zero_mul]
    · push Not at hy
      have hsub : (1 / 2 : ℝ) ≤ |t - y| := by
        have htri : |t| - |y| ≤ |t - y| := abs_sub_abs_le_abs_sub t y
        rw [abs_of_pos (by linarith)] at htri
        linarith
      rw [uQuad_eq_zero_of_half_le hsub, mul_zero]
  rw [h0, integral_zero]

private lemma compactQuadEta_even (t : ℝ) : compactQuadEta (-t) = compactQuadEta t := by
  rw [compactQuadEta, compactQuadEta, ← integral_neg_eq_self]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [uQuad_neg, show -t - -y = -(t - y) by ring, uQuad_neg]

/-- Nonincreasing monotonicity of `compactQuadEta` on $[0, \infty)$. -/
theorem compactQuadEta_antitoneOn : AntitoneOn compactQuadEta (Ici 0) := by
  let u' := SchwartzMap.derivCLM ℝ ℝ uQuadRS
  have hu'_bd : ∀ z : ℝ, ‖u' z‖ ≤ (SchwartzMap.seminorm ℝ 0 0) u' :=
    fun z ↦ u'.norm_le_seminorm ℝ z
  have hu'_even : ∀ z : ℝ, u' (-z) = -u' z := fun z ↦ by
    have h1 := ((uQuadRS.hasDerivAt (-z)).comp z (hasDerivAt_neg z)).deriv
    have hfun : (⇑uQuadRS ∘ Neg.neg) = ⇑uQuadRS := funext uQuad_neg
    rw [hfun, ← SchwartzMap.derivCLM_apply (𝕜 := ℝ) uQuadRS,
      ← SchwartzMap.derivCLM_apply (𝕜 := ℝ) uQuadRS] at h1
    change u' z = u' (-z) * -1 at h1
    linarith
  have hu'_nonpos : ∀ z : ℝ, 0 < z → u' z ≤ 0 := fun z hz ↦ by
    have hd := uQuadRS.hasDerivAt z
    rw [← SchwartzMap.derivCLM_apply (𝕜 := ℝ) uQuadRS] at hd
    have hlim := hd.tendsto_slope_zero_right
    refine le_of_tendsto hlim (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun h hh ↦ ?_))
    have hh_pos : 0 < h := mem_Ioi.mp hh
    have hle : uQuad (z + h) - uQuad z ≤ 0 := sub_nonpos.mpr
      (uQuad_antitoneOn (mem_Ici.mpr hz.le) (mem_Ici.mpr (by linarith)) (by linarith))
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hh_pos.le) hle
  have hderiv : ∀ ξ : ℝ, HasDerivAt compactQuadEta (∫ y : ℝ, uQuad y * u' (ξ - y)) ξ := fun ξ ↦ by
    let bound : ℝ → ℝ := fun y ↦ ‖uQuad y‖ * (SchwartzMap.seminorm ℝ 0 0) u'
    have hbound_int : Integrable bound volume :=
      uQuadRS.integrable.norm.mul_const ((SchwartzMap.seminorm ℝ 0 0) u')
    have hcont_shift : Continuous fun y : ℝ ↦ uQuad (ξ - y) :=
      uQuadRS.continuous.comp (continuous_const.sub continuous_id)
    have hF0_int : Integrable (fun y : ℝ ↦ uQuad y * uQuad (ξ - y)) volume :=
      (uQuadRS.integrable.norm.mul_const ((SchwartzMap.seminorm ℝ 0 0) uQuadRS)).mono'
        (uQuadRS.continuous.mul hcont_shift).aestronglyMeasurable
        (Eventually.of_forall fun y ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_left (uQuadRS.norm_le_seminorm ℝ (ξ - y)) (abs_nonneg _))
    have hF'_meas : AEStronglyMeasurable (fun y : ℝ ↦ uQuad y * u' (ξ - y)) volume :=
      (uQuadRS.continuous.mul
        (u'.continuous.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun x y ↦ uQuad y * uQuad (x - y))
      (F' := fun x y ↦ uQuad y * u' (x - y)) (bound := bound) (s := univ) univ_mem
      (Eventually.of_forall fun x ↦ (uQuadRS.continuous.mul
        (uQuadRS.continuous.comp (continuous_const.sub continuous_id))).aestronglyMeasurable)
      hF0_int hF'_meas
      (Eventually.of_forall fun y x _ ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left (hu'_bd (x - y)) (abs_nonneg _))
      hbound_int
      (Eventually.of_forall fun y x _ ↦ by
        have h1 := (uQuadRS.hasDerivAt (x - y)).comp x ((hasDerivAt_id x).sub_const y)
        rw [← SchwartzMap.derivCLM_apply (𝕜 := ℝ) uQuadRS] at h1
        have h2 := (h1.congr_deriv (mul_one _)).const_smul (uQuad y)
        have hfn : (uQuad y • ⇑uQuadRS ∘ fun t : ℝ ↦ id t - y) =
            fun t : ℝ ↦ uQuad y * uQuad (t - y) := funext fun _ ↦ rfl
        rw [hfn, smul_eq_mul] at h2
        exact h2) (x₀ := ξ)).2
  refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
    (fun ξ _ ↦ (hderiv ξ).continuousAt.continuousWithinAt)
    (fun ξ _ ↦ (hderiv ξ).differentiableAt.differentiableWithinAt) fun ξ hξ ↦ ?_
  have hξ_nn : 0 ≤ ξ := interior_subset hξ
  rw [(hderiv ξ).deriv]
  have heq : (fun y : ℝ ↦ uQuad y * u' (ξ - y)) =
      fun y : ℝ ↦ u' (ξ - y) * uQuad (ξ - (ξ - y)) := by
    ext y; simp [mul_comm]
  rw [heq, integral_sub_left_eq_self (fun z : ℝ ↦ u' z * uQuad (ξ - z)) volume ξ]
  have hmeas_sub : AEStronglyMeasurable (fun z : ℝ ↦ u' z * uQuad (ξ - z)) volume :=
    (u'.continuous.mul
      (uQuadRS.continuous.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
  have hint : Integrable (fun z : ℝ ↦ u' z * uQuad (ξ - z)) volume :=
    (u'.integrable.norm.mul_const ((SchwartzMap.seminorm ℝ 0 0) uQuadRS)).mono' hmeas_sub
      (Eventually.of_forall fun z ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left (uQuadRS.norm_le_seminorm ℝ (ξ - z)) (abs_nonneg _))
  have hadd : (∫ z in Ioi (0 : ℝ), u' z * uQuad (ξ - z)) +
      (∫ z in Iio (0 : ℝ), u' z * uQuad (ξ - z)) =
      ∫ z : ℝ, u' z * uQuad (ξ - z) := by
    rw [← integral_Iic_eq_integral_Iio, ← compl_Ioi]
    exact integral_add_compl measurableSet_Ioi hint
  rw [← hadd]
  have hneg : (∫ z in Iio (0 : ℝ), u' z * uQuad (ξ - z)) =
      -∫ z in Ioi (0 : ℝ), u' z * uQuad (ξ + z) := by
    rw [← integral_indicator measurableSet_Iio, ← integral_neg_eq_self]
    have hind : (fun z : ℝ ↦ (Iio 0).indicator (fun s ↦ u' s * uQuad (ξ - s)) (-z)) =
        fun z : ℝ ↦ -((Ioi 0).indicator (fun s ↦ u' s * uQuad (ξ + s)) z) := by
      ext z
      simp only [Set.indicator_apply, mem_Iio, mem_Ioi]
      by_cases hz : 0 < z
      · simp [hz, neg_lt_zero.mpr hz, hu'_even, sub_neg_eq_add]
      · simp [hz, show ¬ -z < 0 by linarith]
    rw [hind, integral_neg, integral_indicator measurableSet_Ioi]
  have hint_add : Integrable (fun z : ℝ ↦ u' z * uQuad (ξ + z)) volume := by
    have hmeas_add : AEStronglyMeasurable (fun z : ℝ ↦ u' z * uQuad (ξ + z)) volume :=
      (u'.continuous.mul
        (uQuadRS.continuous.comp (continuous_const.add continuous_id))).aestronglyMeasurable
    exact (u'.integrable.norm.mul_const ((SchwartzMap.seminorm ℝ 0 0) uQuadRS)).mono' hmeas_add
      (Eventually.of_forall fun z ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left (uQuadRS.norm_le_seminorm ℝ (ξ + z)) (abs_nonneg _))
  rw [hneg, ← sub_eq_add_neg, ← integral_sub hint.integrableOn hint_add.integrableOn]
  refine integral_nonpos_of_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun z hz ↦ ?_)
  dsimp only [Pi.zero_apply]
  have hz_pos : 0 < z := mem_Ioi.mp hz
  have hsub : u' z * uQuad (ξ - z) - u' z * uQuad (ξ + z) =
      u' z * (uQuad (ξ - z) - uQuad (ξ + z)) := by ring
  rw [hsub]
  have habs : |ξ - z| ≤ ξ + z :=
    (abs_sub ξ z).trans_eq (by rw [abs_of_nonneg hξ_nn, abs_of_pos hz_pos])
  have hu_le : uQuad (ξ + z) ≤ uQuad (ξ - z) := by
    have := uQuad_antitoneOn (mem_Ici.mpr (abs_nonneg (ξ - z)))
      (mem_Ici.mpr (by linarith)) habs
    rcases le_or_gt 0 (ξ - z) with h | h
    · rwa [abs_of_nonneg h] at this
    · rwa [abs_of_neg h, uQuad_neg] at this
  exact mul_nonpos_of_nonpos_of_nonneg (hu'_nonpos z hz_pos) (sub_nonneg.mpr hu_le)

/-- Pointwise Fourier transform of `compactQuadKernel`:
$\widehat{\vartheta_{\mathrm{quad}}}(\xi) = \eta_{\mathrm{quad}}(\|\xi\|_2)$. -/
theorem fourier_compactQuadKernel (ξ : Eucl 1) :
    𝓕 compactQuadKernel ξ = ((compactQuadEta ‖ξ‖ : ℝ) : ℂ) := by
  let convU : 𝓢(Eucl 1, ℂ) :=
    SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) uQuadEuclS uQuadEuclS
  have hFu : 𝓕 uQuadEuclS = wQuadS := by
    ext x
    rw [SchwartzMap.fourier_coe]
    conv_lhs => rw [show x = -(-x) from (neg_neg x).symm, ← Real.fourierInv_eq_fourier_neg]
    rw [← SchwartzMap.fourierInv_coe]
    change wQuadS (-x) = wQuadS x
    exact (wQuadS_even_real x).2
  have hFconv : 𝓕 convU = kQuadS := by
    dsimp only [convU]
    rw [SchwartzMap.fourier_convolution, hFu]
    rfl
  have hFinv_conv : 𝓕⁻ convU = kQuadS := by
    ext x
    rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg,
      ← SchwartzMap.fourier_coe, hFconv]
    change kQuadS (-x) = kQuadS x
    simp [kQuadS, (wQuadS_even_real x).2]
  have hFk : 𝓕 (⇑kQuadS) ξ = convU ξ := by
    rw [← SchwartzMap.fourier_coe, ← hFinv_conv, FourierTransform.fourier_fourierInv_eq]
  have hk_eq : (compactQuadKernel : Eucl 1 → ℂ) = ⇑kQuadS := funext compactQuadKernel_eq_kQuadS
  have hconv_eq : convU ξ = ((compactQuadEta ‖ξ‖ : ℝ) : ℂ) := by
    dsimp only [convU]
    rw [SchwartzMap.convolution_apply, convolution_def]
    simp only [ContinuousLinearMap.mul_apply']
    have heq_int : (∫ y : Eucl 1, uQuadEuclS y * uQuadEuclS (ξ - y)) =
        ((∫ t : ℝ, uQuad t * uQuad (ξ 0 - t) : ℝ) : ℂ) := by
      have hcomp : (fun y : Eucl 1 ↦ uQuadEuclS y * uQuadEuclS (ξ - y)) =
          fun y ↦ ((uQuad (eucl1LIE.toHomeomorph.toMeasurableEquiv y) *
            uQuad (ξ 0 - eucl1LIE.toHomeomorph.toMeasurableEquiv y) : ℝ) : ℂ) := by
        ext y; simp [uQuadEuclS_apply, eucl1LIE_apply]
      rw [hcomp, eucl1LIE.measurePreserving.integral_comp'
        (f := eucl1LIE.toHomeomorph.toMeasurableEquiv)
        (fun t : ℝ ↦ ((uQuad t * uQuad (ξ 0 - t) : ℝ) : ℂ)), integral_complex_ofReal]
    rw [heq_int]
    change ((compactQuadEta (ξ 0) : ℝ) : ℂ) = ((compactQuadEta ‖ξ‖ : ℝ) : ℂ)
    rw [norm_eucl1_eq]
    rcases le_or_gt 0 (ξ 0) with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h, compactQuadEta_even]
  rw [hk_eq, hFk, hconv_eq]

/-- Fourier modulus of `compactQuadKernel`:
$\|\widehat{\vartheta_{\mathrm{quad}}}(\xi)\| = \eta_{\mathrm{quad}}(\|\xi\|_2)$. -/
theorem norm_fourier_compactQuadKernel (ξ : Eucl 1) :
    ‖𝓕 compactQuadKernel ξ‖ = compactQuadEta ‖ξ‖ := by
  rw [fourier_compactQuadKernel, Complex.norm_real,
    Real.norm_of_nonneg (compactQuadEta_mem_Icc (norm_nonneg ξ)).1]

/-- Quadratic zero-frequency flatness: there exists $C > 0$ such that
$1 - \|\widehat{\vartheta_{\mathrm{quad}}}(\xi)\|^2 \le C \|\xi\|_2^2$ for all
$\xi \in \mathbb{R}$. -/
theorem one_sub_norm_fourier_compactQuadKernel_sq_le :
    ∃ C > 0, ∀ ξ : Eucl 1, 1 - ‖𝓕 compactQuadKernel ξ‖ ^ 2 ≤ C * ‖ξ‖ ^ 2 := by
  have hk_eq : (compactQuadKernel : Eucl 1 → ℂ) = ⇑kQuadS := funext compactQuadKernel_eq_kQuadS
  let Lc : Eucl 1 →L[ℝ] ℂ :=
    Complex.ofRealCLM.comp eucl1LIE.toContinuousLinearEquiv.toContinuousLinearMap
  have htemp : (fun x : Eucl 1 ↦ ((eucl1LIE x * eucl1LIE x : ℝ) : ℂ)).HasTemperateGrowth := by
    have hL : (fun x : Eucl 1 ↦ Lc x * Lc x).HasTemperateGrowth :=
      Lc.hasTemperateGrowth.mul Lc.hasTemperateGrowth
    have heq_f : (fun x : Eucl 1 ↦ Lc x * Lc x) =
        fun x : Eucl 1 ↦ ((eucl1LIE x * eucl1LIE x : ℝ) : ℂ) := by
      ext x
      simp [Lc, Complex.ofReal_mul]
    rwa [← heq_f]
  let x2kS : 𝓢(Eucl 1, ℂ) :=
    SchwartzMap.smulLeftCLM ℂ (fun x : Eucl 1 ↦ ((eucl1LIE x * eucl1LIE x : ℝ) : ℂ)) kQuadS
  have hx2_int : Integrable (fun x : Eucl 1 ↦ ‖x‖ ^ 2 * (compactQuadKernel x).re) volume := by
    have hre : (fun x : Eucl 1 ↦ ‖x‖ ^ 2 * (compactQuadKernel x).re) =
        fun x : Eucl 1 ↦ Complex.reCLM (x2kS x) := by
      ext x
      have hx2 : eucl1LIE x * eucl1LIE x = ‖x‖ ^ 2 := by
        rw [eucl1LIE_apply, norm_eucl1_eq, ← sq, sq_abs]
      have hsm : x2kS x = ((eucl1LIE x * eucl1LIE x : ℝ) : ℂ) • kQuadS x :=
        SchwartzMap.smulLeftCLM_apply_apply htemp kQuadS x
      rw [hsm, hx2, smul_eq_mul, ← hk_eq]
      simp only [Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
    rw [hre]
    exact Complex.reCLM.integrable_comp x2kS.integrable
  let I₂ : ℝ := ∫ x : Eucl 1, ‖x‖ ^ 2 * (compactQuadKernel x).re
  have hI₂_nn : 0 ≤ I₂ :=
    integral_nonneg fun x ↦ mul_nonneg (sq_nonneg _) (compactQuadKernel_nonneg x).1
  let C : ℝ := max 1 (4 * Real.pi ^ 2 * I₂)
  refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun ξ ↦ ?_⟩
  have hF_re : ∀ ζ : Eucl 1, (𝓕 compactQuadKernel ζ).re = compactQuadEta ‖ζ‖ := fun ζ ↦ by
    rw [fourier_compactQuadKernel, Complex.ofReal_re]
  have h1_sub : 1 - compactQuadEta ‖ξ‖ =
      ∫ x : Eucl 1, (1 - Real.cos (2 * Real.pi * ⟪x, ξ⟫_ℝ)) * (compactQuadKernel x).re := by
    have h0 : 1 = (𝓕 compactQuadKernel 0).re := by
      rw [hF_re 0, norm_zero, compactQuadEta_zero]
    have hdiff : (1 - compactQuadEta ‖ξ‖) =
        Complex.reCLM (𝓕 compactQuadKernel 0 - 𝓕 compactQuadKernel ξ) := by
      change 1 - compactQuadEta ‖ξ‖ = (𝓕 compactQuadKernel 0).re - (𝓕 compactQuadKernel ξ).re
      rw [← h0, hF_re ξ]
    rw [hdiff, Real.fourier_eq, Real.fourier_eq]
    have hint0 : Integrable (fun x : Eucl 1 ↦ 𝐞 (-⟪x, (0 : Eucl 1)⟫_ℝ) • compactQuadKernel x)
        volume := by
      simpa using integrable_compactQuadKernel
    have hintξ : Integrable (fun x : Eucl 1 ↦ 𝐞 (-⟪x, ξ⟫_ℝ) • compactQuadKernel x) volume :=
      (Real.fourierIntegral_convergent_iff ξ).mpr integrable_compactQuadKernel
    have hint_sub : Integrable (fun x : Eucl 1 ↦
        𝐞 (-⟪x, (0 : Eucl 1)⟫_ℝ) • compactQuadKernel x -
        𝐞 (-⟪x, ξ⟫_ℝ) • compactQuadKernel x) volume :=
      hint0.sub hintξ
    rw [← integral_sub hint0 hintξ, ← Complex.reCLM.integral_comp_comm hint_sub]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    have hk_re : compactQuadKernel x = (((compactQuadKernel x).re : ℝ) : ℂ) :=
      Complex.ext rfl (compactQuadKernel_nonneg x).2
    simp only [Complex.reCLM_apply, Circle.smul_def, smul_eq_mul,
      inner_zero_right, neg_zero, Real.fourierChar_apply, Complex.ofReal_zero, mul_zero,
      Complex.sub_re]
    conv_lhs =>
      rhs; rw [hk_re, Complex.mul_re, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    rw [show (2 * Real.pi * -⟪x, ξ⟫_ℝ) = -(2 * Real.pi * ⟪x, ξ⟫_ℝ) by ring, Real.cos_neg,
      zero_mul, Complex.exp_zero, one_mul]
    ring
  have hcos_le : ∀ x : Eucl 1,
      (1 - Real.cos (2 * Real.pi * ⟪x, ξ⟫_ℝ)) * (compactQuadKernel x).re ≤
        2 * Real.pi ^ 2 * ‖ξ‖ ^ 2 * (‖x‖ ^ 2 * (compactQuadKernel x).re) := fun x ↦ by
    have htrig : 1 - Real.cos (2 * Real.pi * ⟪x, ξ⟫_ℝ) ≤ 2 * Real.pi ^ 2 * ⟪x, ξ⟫_ℝ ^ 2 := by
      have hhalf : 1 - Real.cos (2 * Real.pi * ⟪x, ξ⟫_ℝ) =
          2 * Real.sin ((2 * Real.pi * ⟪x, ξ⟫_ℝ) / 2) ^ 2 := by
        have h := Real.cos_two_mul ((2 * Real.pi * ⟪x, ξ⟫_ℝ) / 2)
        have h1 := Real.sin_sq_add_cos_sq ((2 * Real.pi * ⟪x, ξ⟫_ℝ) / 2)
        rw [show 2 * (2 * Real.pi * ⟪x, ξ⟫_ℝ / 2) = 2 * Real.pi * ⟪x, ξ⟫_ℝ by ring] at h
        linarith
      have hsin : |Real.sin ((2 * Real.pi * ⟪x, ξ⟫_ℝ) / 2)| ≤ |(2 * Real.pi * ⟪x, ξ⟫_ℝ) / 2| :=
        Real.abs_sin_le_abs
      have hsq := pow_le_pow_left₀ (abs_nonneg _) hsin 2
      rw [sq_abs, sq_abs] at hsq
      linarith
    have hcs : ⟪x, ξ⟫_ℝ ^ 2 ≤ ‖x‖ ^ 2 * ‖ξ‖ ^ 2 := by
      have h := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm x ξ) 2
      rwa [sq_abs, mul_pow] at h
    have hle1 : 1 - Real.cos (2 * Real.pi * ⟪x, ξ⟫_ℝ) ≤ 2 * Real.pi ^ 2 * ‖ξ‖ ^ 2 * ‖x‖ ^ 2 :=
      htrig.trans (by nlinarith [Real.pi_pos])
    exact (mul_le_mul_of_nonneg_right hle1 (compactQuadKernel_nonneg x).1).trans_eq (by ring)
  have h1_le : 1 - compactQuadEta ‖ξ‖ ≤ 2 * Real.pi ^ 2 * I₂ * ‖ξ‖ ^ 2 := by
    rw [h1_sub]
    have hcont_re : Continuous fun x : Eucl 1 ↦ (compactQuadKernel x).re := by
      have : (fun x : Eucl 1 ↦ (compactQuadKernel x).re) = fun x ↦ (kQuadS x).re :=
        funext fun x ↦ congrArg Complex.re (compactQuadKernel_eq_kQuadS x)
      rw [this]
      exact Complex.continuous_re.comp kQuadS.continuous
    have hmeas_lhs : AEStronglyMeasurable
        (fun x : Eucl 1 ↦ (1 - Real.cos (2 * Real.pi * ⟪x, ξ⟫_ℝ)) * (compactQuadKernel x).re)
        volume :=
      ((Continuous.sub continuous_const (Real.continuous_cos.comp (continuous_const.mul
        (continuous_id.inner continuous_const)))).mul hcont_re).aestronglyMeasurable
    have hint_lhs : Integrable
        (fun x : Eucl 1 ↦ (1 - Real.cos (2 * Real.pi * ⟪x, ξ⟫_ℝ)) * (compactQuadKernel x).re)
        volume := by
      refine (integrable_compactQuadKernel.norm.const_mul 2).mono' hmeas_lhs
        (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (compactQuadKernel_nonneg x).1]
      have hbd : |1 - Real.cos (2 * Real.pi * ⟪x, ξ⟫_ℝ)| ≤ 2 := by
        rw [abs_le]; constructor <;> linarith [Real.neg_one_le_cos (2 * Real.pi * ⟪x, ξ⟫_ℝ),
          Real.cos_le_one (2 * Real.pi * ⟪x, ξ⟫_ℝ)]
      have hkn : (compactQuadKernel x).re ≤ ‖compactQuadKernel x‖ := Complex.re_le_norm _
      exact (mul_le_mul hbd hkn (compactQuadKernel_nonneg x).1 zero_le_two).trans_eq (by ring)
    calc ∫ x : Eucl 1, (1 - Real.cos (2 * Real.pi * ⟪x, ξ⟫_ℝ)) * (compactQuadKernel x).re
        ≤ ∫ x : Eucl 1, 2 * Real.pi ^ 2 * ‖ξ‖ ^ 2 * (‖x‖ ^ 2 * (compactQuadKernel x).re) :=
          integral_mono hint_lhs (hx2_int.const_mul _) hcos_le
      _ = 2 * Real.pi ^ 2 * I₂ * ‖ξ‖ ^ 2 := by
          rw [integral_const_mul]; dsimp only [I₂]; ring
  rw [norm_fourier_compactQuadKernel]
  have hmem := compactQuadEta_mem_Icc (norm_nonneg ξ)
  have hsq_le : 1 - compactQuadEta ‖ξ‖ ^ 2 ≤ 2 * (1 - compactQuadEta ‖ξ‖) := by
    nlinarith [hmem.1, hmem.2]
  calc 1 - compactQuadEta ‖ξ‖ ^ 2
      ≤ 2 * (1 - compactQuadEta ‖ξ‖) := hsq_le
    _ ≤ 2 * (2 * Real.pi ^ 2 * I₂ * ‖ξ‖ ^ 2) := mul_le_mul_of_nonneg_left h1_le zero_le_two
    _ = (4 * Real.pi ^ 2 * I₂) * ‖ξ‖ ^ 2 := by ring
    _ ≤ C * ‖ξ‖ ^ 2 := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)

end Papers.arxiv_2406_05121
