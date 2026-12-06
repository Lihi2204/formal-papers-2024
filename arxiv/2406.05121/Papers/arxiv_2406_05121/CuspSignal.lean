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
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Papers.arxiv_2406_05121.FourierOperators
public import Papers.arxiv_2406_05121.SmoothWavelets

/-!
# 1D Bandlimited Spatial-Cusp Signal (`cuspSignal1D`) and Smooth Cutoffs

Smooth symmetric cutoffs (`symSmoothCutoff`), the 1D linear isometry equivalence `eucl1LIE`,
the even/real inverse-Fourier lemma `fourierInv_even_real_of_even`, and the reusable bandlimited
spatial-cusp signal `cuspSignal1D` whose spatial modulus exhibits an $O(|x|)$ cusp at $x = 0$ and
therefore an $\Omega(M^{-3})$ high-frequency $L^2$-tail lower bound
(`cuspSignal1D_mod_fourier_tail_lower`) for `arXiv:2406.05121v2` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2406_05121.eucl1LIE`, `Papers.arxiv_2406_05121.symSmoothCutoff`,
  `Papers.arxiv_2406_05121.fourierInv_even_real_of_even`: 1D isometry, $C_c^\infty$ symmetric
  cutoff API, and real-evenness of inverse Fourier transforms.
* `Papers.arxiv_2406_05121.cuspSignal1D`,
  `Papers.arxiv_2406_05121.tsupport_fourier_cuspSignal1D`,
  `Papers.arxiv_2406_05121.norm_cuspSignal1D_pos`,
  `Papers.arxiv_2406_05121.cuspSignal1D_mod_fourier_tail_lower`: 1D bandlimited signal whose
  spatial modulus has $\Omega(M^{-3})$ $L^2$-tail energy at high frequencies.

## Source correspondence

* Section 3 (`ACHA_FuGe25.tex`, lines 1354–1424) and Section 4.1 (lines 1573–1594):
  auxiliary bandlimited signal supporting the Theorem 3.9 `Moreover` and Corollary 4.2
  counterexamples.

## Formalization notes

None in this module.
-/

public section
noncomputable section

namespace Papers.arxiv_2406_05121

open MeasureTheory Complex Set Filter FourierTransform
open scoped Topology Matrix FourierTransform InnerProductSpace ENNReal Convolution SchwartzMap

/-! ### 1D Linear Isometry and Smooth Symmetric Cutoffs -/

private lemma eucl1CLE_apply (x : Eucl 1) : eucl1CLE x = x 0 := by
  have h : x = eucl1CLE.symm (x 0) := eucl1_ext (eucl1CLE_symm_apply (x 0)).symm
  conv_lhs => rw [h, eucl1CLE.apply_symm_apply]

/-- Linear isometry equivalence between $\mathbb{R}^1$ (`Eucl 1`) and $\mathbb{R}$. -/
def eucl1LIE : Eucl 1 ≃ₗᵢ[ℝ] ℝ :=
  { eucl1CLE.toLinearEquiv with
    norm_map' := fun x ↦ by
      change |eucl1CLE x| = ‖x‖
      rw [eucl1CLE_apply, norm_eucl1_eq] }

/-- Coordinate evaluation formula for `eucl1LIE`. -/
@[simp]
theorem eucl1LIE_apply (x : Eucl 1) : eucl1LIE x = x 0 :=
  eucl1CLE_apply x

/-- Smooth symmetric cutoff supported in $[-a, a]$ and identically equal to $1$ on
$[-a/2, a/2]$. -/
def symSmoothCutoff (a : ℝ) (t : ℝ) : ℝ :=
  Real.smoothTransition (2 - (2 / a) * |t|)

/-- Definitional unfolding of `symSmoothCutoff`. -/
theorem symSmoothCutoff_def (a t : ℝ) :
    symSmoothCutoff a t = Real.smoothTransition (2 - (2 / a) * |t|) := by
  rfl

/-- Nonnegativity of `symSmoothCutoff`. -/
theorem symSmoothCutoff_nonneg (a t : ℝ) : 0 ≤ symSmoothCutoff a t :=
  Real.smoothTransition.nonneg _

/-- Evenness of `symSmoothCutoff`. -/
theorem symSmoothCutoff_neg (a t : ℝ) :
    symSmoothCutoff a (-t) = symSmoothCutoff a t := by
  simp [symSmoothCutoff]

/-- Unit plateau `symSmoothCutoff a t = 1` for $|t| \le a / 2$. -/
theorem symSmoothCutoff_eq_one {a : ℝ} (ha : 0 < a) {t : ℝ} (ht : |t| ≤ a / 2) :
    symSmoothCutoff a t = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  have h1 : (2 / a) * |t| ≤ (2 / a) * (a / 2) := mul_le_mul_of_nonneg_left ht (by positivity)
  have h2 : (2 / a) * (a / 2) = 1 := by field_simp [ha.ne']
  linarith

/-- Vanishing `symSmoothCutoff a t = 0` for $a \le |t|$. -/
theorem symSmoothCutoff_eq_zero {a : ℝ} (ha : 0 < a) {t : ℝ} (ht : a ≤ |t|) :
    symSmoothCutoff a t = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  have h1 : (2 / a) * a ≤ (2 / a) * |t| := mul_le_mul_of_nonneg_left ht (by positivity)
  have h2 : (2 / a) * a = 2 := by field_simp [ha.ne']
  linarith

/-- Nonincreasing monotonicity of `symSmoothCutoff a` on $[0, \infty)$. -/
theorem symSmoothCutoff_antitoneOn {a : ℝ} (ha : 0 < a) :
    AntitoneOn (symSmoothCutoff a) (Ici 0) := by
  intro s hs t ht hst
  refine Real.smoothTransition.monotone ?_
  rw [abs_of_nonneg (mem_Ici.mp hs), abs_of_nonneg (mem_Ici.mp ht)]
  have hmul := mul_le_mul_of_nonneg_left hst (by positivity : 0 ≤ 2 / a)
  linarith

/-- Smoothness (`ContDiff ℝ ⊤`) of `symSmoothCutoff a` for $a > 0$. -/
theorem contDiff_symSmoothCutoff {a : ℝ} (ha : 0 < a) :
    ContDiff ℝ (⊤ : ℕ∞) (symSmoothCutoff a) := by
  rw [contDiff_iff_contDiffAt]
  intro t
  rcases lt_trichotomy t 0 with hneg | rfl | hpos
  · have hfn : ContDiff ℝ (⊤ : ℕ∞) (fun y : ℝ ↦ Real.smoothTransition (2 + (2 / a) * y)) :=
      Real.smoothTransition.contDiff.comp (contDiff_const.add (contDiff_const.mul contDiff_id))
    refine hfn.contDiffAt.congr_of_eventuallyEq
      (Eventually.mono (Iio_mem_nhds hneg) fun y hy ↦ ?_)
    dsimp only [symSmoothCutoff]
    rw [abs_of_neg hy]
    ring_nf
  · refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq
      (Eventually.mono (Metric.ball_mem_nhds (0 : ℝ) (by positivity : 0 < a / 2)) fun y hy ↦ ?_)
    rw [Real.dist_eq, sub_zero] at hy
    exact symSmoothCutoff_eq_one ha hy.le
  · have hfn : ContDiff ℝ (⊤ : ℕ∞) (fun y : ℝ ↦ Real.smoothTransition (2 - (2 / a) * y)) :=
      Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))
    refine hfn.contDiffAt.congr_of_eventuallyEq
      (Eventually.mono (Ioi_mem_nhds hpos) fun y hy ↦ ?_)
    dsimp only [symSmoothCutoff]
    rw [abs_of_pos hy]

/-- Topological support enclosure `tsupport (symSmoothCutoff a) ⊆ [-a, a]`. -/
theorem tsupport_symSmoothCutoff_subset {a : ℝ} (ha : 0 < a) :
    tsupport (symSmoothCutoff a) ⊆ Icc (-a) a := by
  refine closure_minimal (fun t ht ↦ ?_) isClosed_Icc
  rw [Function.mem_support] at ht
  by_contra hnot
  have hge : a ≤ |t| := by
    rw [mem_Icc, not_and_or, not_le, not_le] at hnot
    rcases hnot with h | h
    · exact (neg_le_abs t).trans' (by linarith)
    · exact (le_abs_self t).trans' (by linarith)
  exact ht (symSmoothCutoff_eq_zero ha hge)

/-- Compact support of `symSmoothCutoff a`. -/
theorem hasCompactSupport_symSmoothCutoff {a : ℝ} (ha : 0 < a) :
    HasCompactSupport (symSmoothCutoff a) :=
  isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (tsupport_symSmoothCutoff_subset ha)

/-- Compact support of the complex-coerced `symSmoothCutoff a`. -/
theorem hasCompactSupport_ofReal_symSmoothCutoff {a : ℝ} (ha : 0 < a) :
    HasCompactSupport (fun t : ℝ ↦ ((symSmoothCutoff a t : ℝ) : ℂ)) :=
  (hasCompactSupport_symSmoothCutoff ha).comp_left Complex.ofReal_zero

/-- Smoothness (`ContDiff ℝ ⊤`) of the complex-coerced `symSmoothCutoff a`. -/
theorem contDiff_ofReal_symSmoothCutoff {a : ℝ} (ha : 0 < a) :
    ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ ((symSmoothCutoff a t : ℝ) : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp (contDiff_symSmoothCutoff ha)

/-- The inverse Fourier transform of a real-valued, even Schwartz function is real-valued and
even. -/
theorem fourierInv_even_real_of_even {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {f : 𝓢(V, ℂ)} (heven : ∀ t : V, f (-t) = f t) (hreal : ∀ t : V, (f t).im = 0) (x : V) :
    (𝓕⁻ f x).im = 0 ∧ 𝓕⁻ f (-x) = 𝓕⁻ f x := by
  have hstar : starRingEnd ℂ (𝓕⁻ f x) = 𝓕⁻ f x := by
    rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq, ← integral_conj, ← integral_neg_eq_self]
    refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
    have hf : starRingEnd ℂ (f (-v)) = f v := by
      rw [heven v]; exact Complex.conj_eq_iff_im.mpr (hreal v)
    simp only [Circle.smul_def, smul_eq_mul, map_mul, hf, Real.fourierChar_apply,
      ← Complex.exp_conj, Complex.conj_ofReal, Complex.conj_I, inner_neg_left]
    congr 2; push_cast; ring
  have hneg : 𝓕⁻ f (-x) = 𝓕⁻ f x := by
    simp only [SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
    rw [← integral_neg_eq_self _ (volume : Measure V)]
    refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
    simp only [heven v, inner_neg_left, inner_neg_right, neg_neg]
  exact ⟨Complex.conj_eq_iff_im.mp hstar, hneg⟩

/-! ### Reusable 1D Bandlimited Spatial-Cusp Signal (`cuspSignal1D`) -/

private def uCuspS : 𝓢(ℝ, ℂ) :=
  (hasCompactSupport_ofReal_symSmoothCutoff (by norm_num : (0 : ℝ) < 1 / 8)).toSchwartzMap
    (contDiff_ofReal_symSmoothCutoff (by norm_num : (0 : ℝ) < 1 / 8))

private def psiHatCuspS : 𝓢(ℝ, ℂ) :=
  SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) uCuspS uCuspS

private def cuspProfileS : 𝓢(ℝ, ℂ) :=
  Complex.I • SchwartzMap.derivCLM ℝ ℂ psiHatCuspS

private lemma tsupport_psiHatCuspS_subset :
    tsupport (⇑psiHatCuspS) ⊆ Icc (-(1 / 4 : ℝ)) (1 / 4) := by
  refine closure_minimal (fun t ht ↦ ?_) isClosed_Icc
  rw [Function.mem_support] at ht
  by_contra hnot
  have hgt : (1 / 4 : ℝ) < |t| := by
    rw [mem_Icc, not_and_or, not_le, not_le] at hnot
    rcases hnot with h | h
    · exact lt_abs.mpr (Or.inr (by linarith))
    · exact lt_abs.mpr (Or.inl h)
  apply ht
  change SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) uCuspS uCuspS t = 0
  rw [SchwartzMap.convolution_apply]
  have h0 : (fun y : ℝ ↦ uCuspS y * uCuspS (t - y)) = fun _ ↦ 0 := by
    ext y
    by_cases hy : (1 / 8 : ℝ) ≤ |y|
    · have hzero : symSmoothCutoff (1 / 8) y = 0 := symSmoothCutoff_eq_zero (by norm_num) hy
      change ((symSmoothCutoff (1 / 8) y : ℝ) : ℂ) * _ = 0
      rw [hzero, Complex.ofReal_zero, zero_mul]
    · push Not at hy
      have hsub : (1 / 8 : ℝ) ≤ |t - y| := by
        have htri : |t| - |y| ≤ |t - y| := abs_sub_abs_le_abs_sub t y
        linarith
      have hzero : symSmoothCutoff (1 / 8) (t - y) = 0 :=
        symSmoothCutoff_eq_zero (by norm_num) hsub
      change _ * ((symSmoothCutoff (1 / 8) (t - y) : ℝ) : ℂ) = 0
      rw [hzero, Complex.ofReal_zero, mul_zero]
  change (∫ y : ℝ, uCuspS y * uCuspS (t - y)) = 0
  rw [h0, integral_zero]

private lemma tsupport_cuspProfileS_subset :
    tsupport (⇑cuspProfileS) ⊆ Icc (-(1 / 4 : ℝ)) (1 / 4) := by
  have h1 : tsupport (⇑cuspProfileS) ⊆ tsupport (⇑(SchwartzMap.derivCLM ℝ ℂ psiHatCuspS)) :=
    tsupport_smul_subset_right (fun _ : ℝ ↦ Complex.I) _
  exact h1.trans
    ((SchwartzMap.tsupport_derivCLM_subset ℝ psiHatCuspS).trans tsupport_psiHatCuspS_subset)

private lemma hasCompactSupport_cuspProfileS : HasCompactSupport (⇑cuspProfileS) :=
  isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) tsupport_cuspProfileS_subset

/-- Reusable 1D bandlimited spatial-cusp filter whose frequency support lies in
$\overline{B_{1/4}(0)}$ and whose spatial modulus $|g(x)| = 2\pi |x| v(x)^2$ exhibits a slope
discontinuity at the origin, yielding $\Omega(M^{-3})$ Fourier $L^2$-tail decay. -/
def cuspSignal1D : FilterFun 1 :=
  smoothFreqFilter1D (⇑cuspProfileS) (cuspProfileS.smooth ⊤) hasCompactSupport_cuspProfileS

/-- Definitional unfolding of `cuspSignal1D`. -/
private lemma cuspSignal1D_def :
    cuspSignal1D = smoothFreqFilter1D (⇑cuspProfileS) (cuspProfileS.smooth ⊤)
      hasCompactSupport_cuspProfileS := by
  rfl

/-- Frequency topological support enclosure $\mathrm{supp}(\widehat{g}) \subseteq
\overline{B_{1/4}(0)}$ for `cuspSignal1D`. -/
theorem tsupport_fourier_cuspSignal1D :
    tsupport (𝓕 (⇑cuspSignal1D.1)) ⊆ Metric.closedBall 0 (1 / 4) := by
  refine closure_minimal (fun ξ hξ ↦ ?_) Metric.isClosed_closedBall
  rw [Function.mem_support, cuspSignal1D, fourier_smoothFreqFilter1D] at hξ
  have hmem := tsupport_cuspProfileS_subset (subset_tsupport _ (Function.mem_support.mpr hξ))
  rw [Metric.mem_closedBall, dist_zero_right, norm_eucl1_eq]
  rw [mem_Icc] at hmem
  exact abs_le.mpr hmem

private def vCuspS : 𝓢(ℝ, ℂ) :=
  𝓕⁻ uCuspS

private def vCuspReS : 𝓢(ℝ, ℝ) :=
  vCuspS.postcompCLM Complex.reCLM

private lemma uCuspS_even (s : ℝ) : uCuspS (-s) = uCuspS s := by
  change ((symSmoothCutoff (1 / 8) (-s) : ℝ) : ℂ) = ((symSmoothCutoff (1 / 8) s : ℝ) : ℂ)
  rw [symSmoothCutoff_neg]

private lemma uCuspS_real (s : ℝ) : (uCuspS s).im = 0 := by
  change ((symSmoothCutoff (1 / 8) s : ℝ) : ℂ).im = 0
  exact Complex.ofReal_im _

private lemma vCuspS_eq_ofReal (t : ℝ) : vCuspS t = ((vCuspReS t : ℝ) : ℂ) := by
  have him : (vCuspS t).im = 0 :=
    (fourierInv_even_real_of_even uCuspS_even uCuspS_real t).1
  exact Complex.ext rfl him

private lemma vCuspReS_even (t : ℝ) : vCuspReS (-t) = vCuspReS t := by
  have h := (fourierInv_even_real_of_even uCuspS_even uCuspS_real t).2
  change ((𝓕⁻ uCuspS) (-t)).re = ((𝓕⁻ uCuspS) t).re
  rw [h]

private lemma vCuspReS_zero_pos : 0 < vCuspReS 0 := by
  change (𝓕⁻ uCuspS 0).re > 0
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
  have hcongr : (∫ t : ℝ, 𝐞 (⟪t, (0 : ℝ)⟫_ℝ) • uCuspS t) =
      ∫ t : ℝ, ((symSmoothCutoff (1 / 8) t : ℝ) : ℂ) := by
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    change 𝐞 (⟪t, (0 : ℝ)⟫_ℝ) • ((symSmoothCutoff (1 / 8) t : ℝ) : ℂ) = _
    simp
  rw [hcongr, integral_complex_ofReal, Complex.ofReal_re]
  have hint : Integrable (symSmoothCutoff (1 / 8)) volume :=
    (contDiff_symSmoothCutoff (by norm_num)).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_symSmoothCutoff (by norm_num))
  have hset : (∫ t in Icc (-(1 / 16 : ℝ)) (1 / 16), symSmoothCutoff (1 / 8) t) = 1 / 8 := by
    have heq : Set.EqOn (symSmoothCutoff (1 / 8)) (fun _ ↦ 1) (Icc (-(1 / 16 : ℝ)) (1 / 16)) :=
      fun t ht ↦ symSmoothCutoff_eq_one (by norm_num)
        (abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    rw [setIntegral_congr_fun measurableSet_Icc heq, setIntegral_const, Real.volume_real_Icc]
    norm_num
  have hle := hset ▸ setIntegral_le_integral hint (Eventually.of_forall (symSmoothCutoff_nonneg _))
  linarith

private def vCuspSqS : 𝓢(ℝ, ℝ) :=
  SchwartzMap.pairing (ContinuousLinearMap.mul ℝ ℝ) vCuspReS vCuspReS

private def cuspAmpS : 𝓢(ℝ, ℝ) :=
  (2 * Real.pi) • SchwartzMap.smulLeftCLM ℝ (id : ℝ → ℝ) vCuspSqS

private lemma cuspAmpS_apply (t : ℝ) : cuspAmpS t = 2 * Real.pi * t * vCuspReS t ^ 2 := by
  have hid : (id : ℝ → ℝ).HasTemperateGrowth := by fun_prop
  simp only [cuspAmpS, smul_apply, smul_eq_mul,
    SchwartzMap.smulLeftCLM_apply_apply hid, vCuspSqS, SchwartzMap.pairing_apply_apply,
    ContinuousLinearMap.mul_apply', id_eq]
  ring

private lemma cuspAmpS_zero : cuspAmpS 0 = 0 := by
  simp [cuspAmpS_apply]

private lemma deriv_cuspAmpS_zero : 0 < SchwartzMap.derivCLM ℝ ℝ cuspAmpS 0 := by
  have hg : HasDerivAt (fun t : ℝ ↦ t * (2 * Real.pi * vCuspReS t ^ 2))
      (1 * (2 * Real.pi * vCuspReS 0 ^ 2) + 0 * deriv (fun t : ℝ ↦ 2 * Real.pi * vCuspReS t ^ 2) 0)
      0 :=
    (hasDerivAt_id 0).mul
      ((contDiff_const.mul ((vCuspReS.smooth ⊤).pow 2)).differentiable
        (by simp) 0).hasDerivAt
  have hfun : (⇑cuspAmpS) = fun t : ℝ ↦ t * (2 * Real.pi * vCuspReS t ^ 2) := by
    ext t; rw [cuspAmpS_apply]; ring
  rw [SchwartzMap.derivCLM_apply, hfun, hg.deriv]
  norm_num
  exact mul_pos (by positivity) (sq_pos_of_pos vCuspReS_zero_pos)

private lemma coeFn_cuspSignal1D_ae :
    (cuspSignal1D.1 : Eucl 1 → ℂ) =ᵐ[volume] fun x : Eucl 1 ↦ ((cuspAmpS (x 0) : ℝ) : ℂ) := by
  let S : 𝓢(Eucl 1, ℂ) := 𝓕⁻ ((hasCompactSupport_cuspProfileS.comp_homeomorph
    eucl1CLE.toHomeomorph).toSchwartzMap ((cuspProfileS.smooth ⊤).comp eucl1CLE.contDiff))
  have hL2_eq : cuspSignal1D.1 = S.toLp 2 volume := by
    apply (Lp.fourierTransformₗᵢ (Eucl 1) ℂ).injective
    change 𝓕 cuspSignal1D.1 = 𝓕 (S.toLp 2 volume)
    rw [Lp.ext_iff]
    have hS1 : Integrable (⇑(S.toLp 2 volume)) volume :=
      (memLp_one_iff_integrable.mp (S.memLp 1 volume)).congr (S.coeFn_toLp 2 volume).symm
    filter_upwards [fourierL2_smoothFreqFilter1D_ae (⇑cuspProfileS) (cuspProfileS.smooth ⊤)
        hasCompactSupport_cuspProfileS,
      fourier_L2_ae_eq_fourier_L1 (S.toLp 2 volume) hS1] with ξ h1 h2
    rw [cuspSignal1D_def, h1, h2, fourier_congr_ae (S.coeFn_toLp 2 volume) ξ,
      ← SchwartzMap.fourier_coe]
    change (⇑cuspProfileS) (ξ 0) = (𝓕 S : 𝓢(Eucl 1, ℂ)) ξ
    dsimp only [S]
    rw [FourierTransform.fourier_fourierInv_eq]
    change cuspProfileS (ξ 0) = cuspProfileS (eucl1CLE ξ)
    rw [eucl1CLE_apply]
  rw [hL2_eq]
  refine (S.coeFn_toLp 2 volume).mono fun x hx ↦ ?_
  rw [hx]
  have hS_x : S x = 𝓕⁻ ((⇑cuspProfileS) ∘ ⇑eucl1LIE) x := by
    change (𝓕⁻ _ : 𝓢(Eucl 1, ℂ)) x = 𝓕⁻ ((⇑cuspProfileS) ∘ ⇑eucl1LIE) x
    rw [SchwartzMap.fourierInv_coe]
    congr 1
  rw [hS_x, Real.fourierInv_comp_linearIsometry eucl1LIE, eucl1LIE_apply,
    Real.fourierInv_eq_fourier_neg]
  have hF_prof : 𝓕 (⇑cuspProfileS) (-(x 0)) =
      Complex.I * 𝓕 (deriv (⇑psiHatCuspS)) (-(x 0)) := by
    rw [Real.fourier_eq, Real.fourier_eq, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    have hpt : cuspProfileS t = Complex.I * deriv (⇑psiHatCuspS) t := by
      simp [cuspProfileS, SchwartzMap.derivCLM_apply]
    dsimp only
    rw [hpt, Circle.smul_def, Circle.smul_def, smul_eq_mul, smul_eq_mul]
    ring
  rw [hF_prof,
    Real.fourier_deriv psiHatCuspS.integrable psiHatCuspS.differentiable
      (SchwartzMap.derivCLM ℝ ℂ psiHatCuspS).integrable]
  dsimp only
  rw [smul_eq_mul]
  have hpsi : 𝓕 (⇑psiHatCuspS) (-(x 0)) = vCuspS (x 0) * vCuspS (x 0) := by
    rw [← SchwartzMap.fourier_coe]
    dsimp only [psiHatCuspS]
    rw [SchwartzMap.fourier_convolution, SchwartzMap.pairing_apply_apply,
      ContinuousLinearMap.mul_apply', SchwartzMap.fourier_coe, ← Real.fourierInv_eq_fourier_neg]
    simp only [vCuspS, SchwartzMap.fourierInv_coe]
  rw [hpsi, vCuspS_eq_ofReal (x 0), cuspAmpS_apply]
  push_cast
  calc Complex.I * (2 * ↑Real.pi * Complex.I * -↑(x 0) * (↑(vCuspReS (x 0)) * ↑(vCuspReS (x 0))))
      = -(Complex.I * Complex.I) * (2 * ↑Real.pi * ↑(x 0) * ↑(vCuspReS (x 0)) ^ 2) := by ring
    _ = 2 * ↑Real.pi * ↑(x 0) * ↑(vCuspReS (x 0)) ^ 2 := by
        rw [Complex.I_mul_I, neg_neg, one_mul]

private lemma coeFn_modulus_cuspSignal1D_ae :
    (modulusL2 cuspSignal1D.1 : Eucl 1 → ℂ) =ᵐ[volume]
      fun x : Eucl 1 ↦ ((cuspAmpS |x 0| : ℝ) : ℂ) := by
  filter_upwards [coeFn_modulusL2 cuspSignal1D.1, coeFn_cuspSignal1D_ae] with x hm hc
  rw [hm, hc, Complex.norm_real, Real.norm_eq_abs, cuspAmpS_apply, cuspAmpS_apply]
  have hpi : 0 ≤ 2 * Real.pi := by positivity
  rw [abs_mul, abs_mul, abs_of_nonneg hpi, abs_sq]
  rcases le_or_gt 0 (x 0) with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg h, vCuspReS_even]

/-- Non-triviality of `cuspSignal1D`: `0 < ‖cuspSignal1D.1‖`. -/
theorem norm_cuspSignal1D_pos : 0 < ‖cuspSignal1D.1‖ := by
  have hderiv := cuspAmpS.hasDerivAt 0
  rw [← SchwartzMap.derivCLM_apply (𝕜 := ℝ) cuspAmpS] at hderiv
  have hlim := hderiv.tendsto_slope_zero_right
  rw [cuspAmpS_zero] at hlim
  obtain ⟨δ, hδ, hpos⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlim
    (SchwartzMap.derivCLM ℝ ℝ cuspAmpS 0 / 2) (half_pos deriv_cuspAmpS_zero)
  have hball_pos : ∀ t ∈ Ioo 0 δ, 0 < cuspAmpS t := fun t ht ↦ by
    have hdist := hpos (mem_Ioi.mpr ht.1) (by simpa [Real.dist_eq, abs_of_pos ht.1] using ht.2)
    rw [Real.dist_eq, smul_eq_mul, zero_add, abs_lt] at hdist
    have hslope : 0 < t⁻¹ * cuspAmpS t := by
      have : 0 < SchwartzMap.derivCLM ℝ ℝ cuspAmpS 0 / 2 := half_pos deriv_cuspAmpS_zero
      linarith [hdist.1]
    exact (mul_pos_iff_of_pos_left (inv_pos.mpr ht.1)).mp hslope
  refine norm_pos_iff.mpr fun h0 ↦ ?_
  have hae0 : (cuspSignal1D.1 : Eucl 1 → ℂ) =ᵐ[volume] 0 := by
    rw [h0]; exact Lp.coeFn_zero ℂ 2 volume
  have hnull : volume {x : Eucl 1 | cuspAmpS (x 0) ≠ 0} = 0 := by
    refine measure_mono_null (fun x hx ↦ ?_) (mem_ae_iff.mp (hae0.symm.trans coeFn_cuspSignal1D_ae))
    intro heq
    apply hx
    have h1 := congr_arg Complex.re heq
    simpa using h1.symm
  have hopen : IsOpen {x : Eucl 1 | x 0 ∈ Ioo 0 δ} :=
    isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0)
  have hpos_vol : volume {x : Eucl 1 | x 0 ∈ Ioo 0 δ} ≠ 0 :=
    hopen.measure_ne_zero volume ⟨eucl1CLE.symm (δ / 2), by simp [hδ, half_pos hδ]⟩
  exact hpos_vol (measure_mono_null (fun x hx ↦ (hball_pos (x 0) hx).ne') hnull)

private lemma fourier_modulus_cuspSignal1D_re_eq (ξ : Eucl 1) :
    (𝓕 (⇑(modulusL2 cuspSignal1D.1)) ξ).re =
      2 * ∫ t in Ioi (0 : ℝ), Real.cos (2 * Real.pi * ξ 0 * t) * cuspAmpS t := by
  have hmod_ae : (⇑(modulusL2 cuspSignal1D.1) : Eucl 1 → ℂ) =ᵐ[volume]
      (fun t : ℝ ↦ ((cuspAmpS |t| : ℝ) : ℂ)) ∘ ⇑eucl1LIE :=
    coeFn_modulus_cuspSignal1D_ae.mono fun x hx ↦ by simpa [eucl1LIE_apply] using hx
  rw [fourier_congr_ae hmod_ae ξ, Real.fourier_comp_linearIsometry eucl1LIE, eucl1LIE_apply,
    Real.fourier_real_eq_integral_exp_smul]
  have hint_c : Integrable (fun t : ℝ ↦ ((cuspAmpS |t| : ℝ) : ℂ)) volume := by
    have hcomp : Integrable (fun t : ℝ ↦ cuspAmpS |t|) volume := by
      have h1 := ((cuspAmpS.integrable (μ := volume)).comp_neg).indicator
        (measurableSet_Iic (a := (0 : ℝ)))
      have h2 := (cuspAmpS.integrable (μ := volume)).indicator (measurableSet_Ioi (a := (0 : ℝ)))
      refine (h1.add h2).congr (Eventually.of_forall fun t ↦ ?_)
      by_cases ht : 0 < t
      · simp [ht, abs_of_pos ht]
      · simp [Set.indicator_apply, ht, abs_of_nonpos (not_lt.mp ht)]
    exact Complex.ofRealCLM.integrable_comp hcomp
  have hint_prod : Integrable (fun t : ℝ ↦
      Complex.exp (↑(-2 * Real.pi * t * ξ 0) * Complex.I) • ((cuspAmpS |t| : ℝ) : ℂ)) volume :=
    hint_c.mono (((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
      ((continuous_const.mul continuous_id).mul continuous_const)).mul
      continuous_const))).aestronglyMeasurable.smul hint_c.aestronglyMeasurable)
      (Eventually.of_forall fun t ↦ by
        rw [smul_eq_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul])
  rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_prod]
  have hre : (fun t : ℝ ↦ Complex.reCLM
      (Complex.exp (↑(-2 * Real.pi * t * ξ 0) * Complex.I) • ((cuspAmpS |t| : ℝ) : ℂ))) =
      fun t : ℝ ↦ Real.cos (2 * Real.pi * ξ 0 * t) * cuspAmpS |t| := by
    ext t
    simp only [Complex.reCLM_apply, smul_eq_mul, Complex.mul_re, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    rw [show -2 * Real.pi * t * ξ 0 = -(2 * Real.pi * ξ 0 * t) by ring, Real.cos_neg]
  rw [hre]
  have hint_even :
      Integrable (fun t : ℝ ↦ Real.cos (2 * Real.pi * ξ 0 * t) * cuspAmpS |t|) volume :=
    (Complex.reCLM.integrable_comp hint_prod).congr (Eventually.of_forall fun t ↦ congrFun hre t)
  have hadd :
      (∫ t in Ioi (0 : ℝ), Real.cos (2 * Real.pi * ξ 0 * t) * cuspAmpS |t|) +
        (∫ t in Iio (0 : ℝ), Real.cos (2 * Real.pi * ξ 0 * t) * cuspAmpS |t|) =
      ∫ t : ℝ, Real.cos (2 * Real.pi * ξ 0 * t) * cuspAmpS |t| := by
    rw [← integral_Iic_eq_integral_Iio, ← compl_Ioi]
    exact integral_add_compl measurableSet_Ioi hint_even
  rw [← hadd]
  have hneg_set : (∫ t in Iio (0 : ℝ), Real.cos (2 * Real.pi * ξ 0 * t) * cuspAmpS |t|) =
      ∫ t in Ioi (0 : ℝ), Real.cos (2 * Real.pi * ξ 0 * t) * cuspAmpS t := by
    rw [← integral_indicator measurableSet_Iio, ← integral_neg_eq_self _ (volume : Measure ℝ)]
    have heq :
        (fun t : ℝ ↦
          (Iio 0).indicator (fun s ↦ Real.cos (2 * Real.pi * ξ 0 * s) * cuspAmpS |s|) (-t)) =
        (Ioi 0).indicator (fun s ↦ Real.cos (2 * Real.pi * ξ 0 * s) * cuspAmpS s) := by
      ext t
      by_cases ht : 0 < t
      · simp [ht, neg_lt_zero.mpr ht, abs_of_pos ht]
      · simp [ht, show ¬ -t < 0 by linarith]
    rw [heq, integral_indicator measurableSet_Ioi]
  have hpos_set : (∫ t in Ioi (0 : ℝ), Real.cos (2 * Real.pi * ξ 0 * t) * cuspAmpS |t|) =
      ∫ t in Ioi (0 : ℝ), Real.cos (2 * Real.pi * ξ 0 * t) * cuspAmpS t :=
    setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by rw [abs_of_pos (mem_Ioi.mp ht)]
  rw [hneg_set, hpos_set]
  ring

private lemma schwartz_mul_bounded_integrableOn (F : 𝓢(ℝ, ℝ)) (g : ℝ → ℝ) (hg : Continuous g)
    (hbd : ∀ t, |g t| ≤ 1) : IntegrableOn (fun t : ℝ ↦ F t * g t) (Ioi 0) :=
  (F.integrable.norm.mono' (F.continuous.mul hg).aestronglyMeasurable
    (Eventually.of_forall fun t ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, Pi.mul_apply, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (hbd t))).integrableOn

private lemma schwartz_mul_bounded_tendsto_zero (F : 𝓢(ℝ, ℝ)) (g : ℝ → ℝ) (hbd : ∀ t, |g t| ≤ 1) :
    Tendsto (fun t : ℝ ↦ F t * g t) atTop (𝓝 0) := by
  have hF0 : Tendsto (⇑F) atTop (𝓝 0) := F.tendsto_cocompact.mono_left atTop_le_cocompact
  rw [Metric.tendsto_atTop] at hF0 ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hF0 ε hε
  refine ⟨N, fun t ht ↦ ?_⟩
  have h1 := hN t ht
  rw [Real.dist_eq, sub_zero] at h1 ⊢
  calc |F t * g t| = |F t| * |g t| := abs_mul _ _
    _ ≤ |F t| := mul_le_of_le_one_right (abs_nonneg _) (hbd t)
    _ < ε := h1

private lemma ibp_cos_cuspAmpS {ω : ℝ} (hω : ω ≠ 0) :
    let H₁ := SchwartzMap.derivCLM ℝ ℝ cuspAmpS
    let H₂ := SchwartzMap.derivCLM ℝ ℝ H₁
    let H₃ := SchwartzMap.derivCLM ℝ ℝ H₂
    ∫ t in Ioi (0 : ℝ), Real.cos (ω * t) * cuspAmpS t =
      -(H₁ 0) / ω ^ 2 + ω ^ (-3 : ℤ) * ∫ t in Ioi (0 : ℝ), Real.sin (ω * t) * H₃ t := by
  intro H₁ H₂ H₃
  have hv_sin : ∀ t : ℝ, HasDerivAt (fun x : ℝ ↦ Real.sin (ω * x) / ω) (Real.cos (ω * t)) t :=
    fun t ↦ by
      have hd := ((hasDerivAt_id t).const_mul ω).sin.div_const ω
      simp only [mul_one, id_eq] at hd
      convert hd using 1
      field_simp [hω]
  have hv_cos : ∀ t : ℝ, HasDerivAt (fun x : ℝ ↦ -Real.cos (ω * x) / ω) (Real.sin (ω * t)) t :=
    fun t ↦ by
      have hd := (((hasDerivAt_id t).const_mul ω).cos.neg).div_const ω
      simp only [mul_one, id_eq] at hd
      convert hd using 1
      field_simp [hω]
  have hcos_cont : Continuous fun t : ℝ ↦ Real.cos (ω * t) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have hsin_cont : Continuous fun t : ℝ ↦ Real.sin (ω * t) :=
    Real.continuous_sin.comp (continuous_const.mul continuous_id)
  have hcont_c0 : Continuous fun t : ℝ ↦ cuspAmpS t * (Real.sin (ω * t) / ω) :=
    cuspAmpS.continuous.mul (hsin_cont.div_const ω)
  have hcont_c1 : Continuous fun t : ℝ ↦ H₁ t * (-Real.cos (ω * t) / ω) :=
    H₁.continuous.mul (hcos_cont.neg.div_const ω)
  have hcont_c2 : Continuous fun t : ℝ ↦ H₂ t * (Real.sin (ω * t) / ω) :=
    H₂.continuous.mul (hsin_cont.div_const ω)
  have hibp1 := MeasureTheory.integral_Ioi_mul_deriv_eq_deriv_mul (a := 0)
    (u := ⇑cuspAmpS) (u' := ⇑H₁) (v := fun t ↦ Real.sin (ω * t) / ω)
    (v' := fun t ↦ Real.cos (ω * t)) (a' := 0) (b' := 0)
    (fun t _ ↦ by rw [SchwartzMap.derivCLM_apply]; exact cuspAmpS.hasDerivAt t)
    (fun t _ ↦ hv_sin t)
    (schwartz_mul_bounded_integrableOn cuspAmpS _ hcos_cont fun t ↦ Real.abs_cos_le_one _)
    (((schwartz_mul_bounded_integrableOn H₁ _ hsin_cont fun t ↦
      Real.abs_sin_le_one _).const_mul ω⁻¹).congr (Eventually.of_forall fun t ↦ by
      dsimp only; rw [Pi.mul_apply]; ring))
    ((tendsto_nhdsWithin_of_tendsto_nhds hcont_c0.continuousAt.tendsto).trans
      (by simp [cuspAmpS_zero]))
    (schwartz_mul_bounded_tendsto_zero (ω⁻¹ • cuspAmpS) (fun t ↦ Real.sin (ω * t))
      (fun t ↦ Real.abs_sin_le_one _) |>.congr fun t ↦ by
      simp [div_eq_mul_inv, smul_eq_mul]; ring)
  have hibp2 := MeasureTheory.integral_Ioi_mul_deriv_eq_deriv_mul (a := 0)
    (u := ⇑H₁) (u' := ⇑H₂) (v := fun t ↦ -Real.cos (ω * t) / ω)
    (v' := fun t ↦ Real.sin (ω * t)) (a' := -(H₁ 0) / ω) (b' := 0)
    (fun t _ ↦ by rw [SchwartzMap.derivCLM_apply]; exact H₁.hasDerivAt t)
    (fun t _ ↦ hv_cos t)
    (schwartz_mul_bounded_integrableOn H₁ _ hsin_cont fun t ↦ Real.abs_sin_le_one _)
    (((schwartz_mul_bounded_integrableOn H₂ _ hcos_cont fun t ↦
      Real.abs_cos_le_one _).const_mul (-ω⁻¹)).congr (Eventually.of_forall fun t ↦ by
      dsimp only; rw [Pi.mul_apply]; ring))
    ((tendsto_nhdsWithin_of_tendsto_nhds hcont_c1.continuousAt.tendsto).trans
      (by simp [div_eq_mul_inv, mul_neg]))
    (schwartz_mul_bounded_tendsto_zero ((-ω⁻¹) • H₁) (fun t ↦ Real.cos (ω * t))
      (fun t ↦ Real.abs_cos_le_one _) |>.congr fun t ↦ by
      simp [div_eq_mul_inv, smul_eq_mul]; ring)
  have hibp3 := MeasureTheory.integral_Ioi_mul_deriv_eq_deriv_mul (a := 0)
    (u := ⇑H₂) (u' := ⇑H₃) (v := fun t ↦ Real.sin (ω * t) / ω)
    (v' := fun t ↦ Real.cos (ω * t)) (a' := 0) (b' := 0)
    (fun t _ ↦ by rw [SchwartzMap.derivCLM_apply]; exact H₂.hasDerivAt t)
    (fun t _ ↦ hv_sin t)
    (schwartz_mul_bounded_integrableOn H₂ _ hcos_cont fun t ↦ Real.abs_cos_le_one _)
    (((schwartz_mul_bounded_integrableOn H₃ _ hsin_cont fun t ↦
      Real.abs_sin_le_one _).const_mul ω⁻¹).congr (Eventually.of_forall fun t ↦ by
      dsimp only; rw [Pi.mul_apply]; ring))
    ((tendsto_nhdsWithin_of_tendsto_nhds hcont_c2.continuousAt.tendsto).trans
      (by simp))
    (schwartz_mul_bounded_tendsto_zero (ω⁻¹ • H₂) (fun t ↦ Real.sin (ω * t))
      (fun t ↦ Real.abs_sin_le_one _) |>.congr fun t ↦ by
      simp [div_eq_mul_inv, smul_eq_mul]; ring)
  have h1 : ∫ t in Ioi (0 : ℝ), Real.cos (ω * t) * cuspAmpS t =
      -ω⁻¹ * ∫ t in Ioi (0 : ℝ), H₁ t * Real.sin (ω * t) := by
    have hs : ∫ t in Ioi (0 : ℝ), Real.cos (ω * t) * cuspAmpS t =
        ∫ t in Ioi (0 : ℝ), cuspAmpS t * Real.cos (ω * t) :=
      setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ mul_comm _ _
    rw [hs, hibp1, sub_self, zero_sub]
    have hfac : ∫ t in Ioi (0 : ℝ), H₁ t * (Real.sin (ω * t) / ω) =
        ω⁻¹ * ∫ t in Ioi (0 : ℝ), H₁ t * Real.sin (ω * t) := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by ring
    rw [hfac]; ring
  have h2 : ∫ t in Ioi (0 : ℝ), H₁ t * Real.sin (ω * t) =
      H₁ 0 / ω + ω⁻¹ * ∫ t in Ioi (0 : ℝ), H₂ t * Real.cos (ω * t) := by
    rw [hibp2]
    have hfac : ∫ t in Ioi (0 : ℝ), H₂ t * (-Real.cos (ω * t) / ω) =
        -(ω⁻¹ * ∫ t in Ioi (0 : ℝ), H₂ t * Real.cos (ω * t)) := by
      rw [← integral_const_mul, ← integral_neg]
      exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by ring
    rw [hfac]; ring
  have h3 : ∫ t in Ioi (0 : ℝ), H₂ t * Real.cos (ω * t) =
      -ω⁻¹ * ∫ t in Ioi (0 : ℝ), Real.sin (ω * t) * H₃ t := by
    rw [hibp3, sub_self, zero_sub]
    have hfac : ∫ t in Ioi (0 : ℝ), H₃ t * (Real.sin (ω * t) / ω) =
        ω⁻¹ * ∫ t in Ioi (0 : ℝ), Real.sin (ω * t) * H₃ t := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by ring
    rw [hfac]; ring
  rw [h1, h2, h3, show ω ^ (-3 : ℤ) = (ω ^ 3)⁻¹ by rw [zpow_neg]; norm_cast]
  field_simp [hω]
  ring

/-- High-frequency $L^2$-tail lower bound for $\mathcal{F}(|\mathrm{cuspSignal1D}|)$: there exist
$c_0 > 0$ and $M_0 \ge 1$ such that for every $M \ge M_0$,
$c_0 M^{-3} \le \int_{\|\xi\| \ge M}
|\mathcal{F}(|\mathrm{cuspSignal1D}|)(\xi)|^2\,\mathrm{d}\xi$. -/
theorem cuspSignal1D_mod_fourier_tail_lower :
    ∃ c₀ > 0, ∃ M₀ : ℝ, 1 ≤ M₀ ∧ ∀ M ≥ M₀,
      c₀ * M ^ (-3 : ℝ) ≤
        ∫ ξ in {ξ : Eucl 1 | M ≤ ‖ξ‖},
          ‖(𝓕 (modulusL2 cuspSignal1D.1) : L2Signal 1) ξ‖ ^ 2 := by
  let H₁ := SchwartzMap.derivCLM ℝ ℝ cuspAmpS
  let H₂ := SchwartzMap.derivCLM ℝ ℝ H₁
  let H₃ := SchwartzMap.derivCLM ℝ ℝ H₂
  let d₀ : ℝ := H₁ 0
  have hd₀ : 0 < d₀ := deriv_cuspAmpS_zero
  let I₃ : ℝ := ∫ t : ℝ, ‖H₃ t‖
  have hI₃_nn : 0 ≤ I₃ := integral_nonneg fun _ ↦ norm_nonneg _
  let M₀ : ℝ := max 1 (I₃ / (Real.pi * d₀))
  have hM₀_ge : 1 ≤ M₀ := le_max_left _ _
  let c₁ : ℝ := d₀ / (4 * Real.pi ^ 2)
  have hc₁ : 0 < c₁ := div_pos hd₀ (by positivity)
  let c₀ : ℝ := c₁ ^ 2 / 3
  have hc₀ : 0 < c₀ := div_pos (sq_pos_of_pos hc₁) (by norm_num)
  refine ⟨c₀, hc₀, M₀, hM₀_ge, fun M hM ↦ ?_⟩
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (hM₀_ge.trans hM)
  let mod_f : FilterFun 1 := ⟨modulusL2 cuspSignal1D.1,
    (Complex.ofRealCLM.integrable_comp cuspSignal1D.2.norm).congr
      (coeFn_modulusL2 cuspSignal1D.1).symm⟩
  have hmod_ae : (𝓕 (modulusL2 cuspSignal1D.1) : L2Signal 1) =ᵐ[volume]
      𝓕 (⇑(modulusL2 cuspSignal1D.1)) :=
    fourier_L2_ae_eq_fourier_L1 mod_f.1 mod_f.2
  have hpt_lower : ∀ ξ : Eucl 1, M ≤ ‖ξ‖ → c₁ ^ 2 * ‖ξ‖ ^ (-4 : ℝ) ≤
      ‖𝓕 (⇑(modulusL2 cuspSignal1D.1)) ξ‖ ^ 2 := fun ξ hξ ↦ by
    have hξ_pos : 0 < ‖ξ‖ := hM_pos.trans_le hξ
    have hw_ne : ξ 0 ≠ 0 := fun h0 ↦ by
      rw [norm_eucl1_eq, h0, abs_zero] at hξ_pos; exact lt_irrefl 0 hξ_pos
    let ω : ℝ := 2 * Real.pi * ξ 0
    have hω_ne : ω ≠ 0 := mul_ne_zero (by positivity) hw_ne
    have hω_abs : |ω| = 2 * Real.pi * ‖ξ‖ := by
      rw [norm_eucl1_eq, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    have hre_eq := fourier_modulus_cuspSignal1D_re_eq ξ
    rw [ibp_cos_cuspAmpS hω_ne] at hre_eq
    let rem : ℝ := ∫ t in Ioi (0 : ℝ), Real.sin (ω * t) * H₃ t
    have hrem_bd : |rem| ≤ I₃ := by
      have hint_sin : IntegrableOn (fun t : ℝ ↦ Real.sin (ω * t) * H₃ t) (Ioi 0) :=
        (schwartz_mul_bounded_integrableOn H₃ (fun t ↦ Real.sin (ω * t))
          (Real.continuous_sin.comp (continuous_const.mul continuous_id))
          fun t ↦ Real.abs_sin_le_one _).congr (Eventually.of_forall fun t ↦ by
          dsimp only; ring)
      calc |rem|
          ≤ ∫ t in Ioi (0 : ℝ), ‖Real.sin (ω * t) * H₃ t‖ := Real.norm_eq_abs rem ▸
              norm_integral_le_integral_norm _
        _ ≤ ∫ t in Ioi (0 : ℝ), ‖H₃ t‖ :=
            setIntegral_mono_on hint_sin.norm H₃.integrable.norm.integrableOn measurableSet_Ioi
              fun t _ ↦ by
                rw [norm_mul, Real.norm_eq_abs, mul_comm]
                exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_sin_le_one _)
        _ ≤ ∫ t : ℝ, ‖H₃ t‖ :=
            setIntegral_le_integral H₃.integrable.norm (Eventually.of_forall fun _ ↦ norm_nonneg _)
    have hM₀_le : I₃ / (Real.pi * d₀) ≤ ‖ξ‖ := (le_max_right 1 _).trans (hM.trans hξ)
    have hrem_small : 2 * |ω ^ (-3 : ℤ) * rem| ≤ d₀ / ω ^ 2 := by
      have h1 : 2 * I₃ ≤ d₀ * |ω| := by
        rw [hω_abs]
        have hmul := (div_le_iff₀ (mul_pos Real.pi_pos hd₀)).mp hM₀_le
        nlinarith
      have hω3 : |ω| ^ 3 > 0 := pow_pos (abs_pos.mpr hω_ne) 3
      have hz : |ω ^ (-3 : ℤ)| = (|ω| ^ 3)⁻¹ := by
        rw [zpow_neg, abs_inv, abs_zpow]; norm_cast
      calc 2 * |ω ^ (-3 : ℤ) * rem|
          = 2 * |rem| / |ω| ^ 3 := by rw [abs_mul, hz]; ring
        _ ≤ 2 * I₃ / |ω| ^ 3 := by gcongr
        _ ≤ (d₀ * |ω|) / |ω| ^ 3 := by gcongr
        _ = d₀ / ω ^ 2 := by
            rw [← sq_abs ω]; field_simp [(abs_pos.mpr hω_ne).ne']
    have hlow : d₀ / ω ^ 2 ≤ |(𝓕 (⇑(modulusL2 cuspSignal1D.1)) ξ).re| := by
      rw [hre_eq, abs_mul, abs_of_pos zero_lt_two]
      have htri : |-(d₀ / ω ^ 2)| - |ω ^ (-3 : ℤ) * rem| ≤
          |-(d₀ / ω ^ 2) + ω ^ (-3 : ℤ) * rem| := by
        have h := abs_sub_abs_le_abs_sub (-(d₀ / ω ^ 2)) (-(ω ^ (-3 : ℤ) * rem))
        simpa [sub_neg_eq_add] using h
      rw [abs_neg, abs_of_nonneg (div_nonneg hd₀.le (sq_nonneg _))] at htri
      calc d₀ / ω ^ 2 = 2 * (d₀ / ω ^ 2) - d₀ / ω ^ 2 := by ring
        _ ≤ 2 * (d₀ / ω ^ 2) - 2 * |ω ^ (-3 : ℤ) * rem| := sub_le_sub_left hrem_small _
        _ = 2 * (d₀ / ω ^ 2 - |ω ^ (-3 : ℤ) * rem|) := by ring
        _ ≤ 2 * |-(d₀ / ω ^ 2) + ω ^ (-3 : ℤ) * rem| := mul_le_mul_of_nonneg_left htri zero_le_two
        _ = 2 * |-(H₁ 0) / ω ^ 2 + ω ^ (-3 : ℤ) * ∫ t in Ioi (0 : ℝ), Real.sin (ω * t) * H₃ t| := by
            dsimp only [d₀, rem]; rw [neg_div]
    have hnorm_low : c₁ * ‖ξ‖ ^ (-2 : ℝ) ≤ ‖𝓕 (⇑(modulusL2 cuspSignal1D.1)) ξ‖ := by
      have hω_sq : ω ^ 2 = 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 := by
        rw [← sq_abs ω, hω_abs]; ring
      have heq : c₁ * ‖ξ‖ ^ (-2 : ℝ) = d₀ / ω ^ 2 := by
        rw [hω_sq, show ‖ξ‖ ^ (-2 : ℝ) = (‖ξ‖ ^ 2)⁻¹ by
          rw [Real.rpow_neg hξ_pos.le, Real.rpow_two]]
        dsimp only [c₁]; ring
      exact heq ▸ hlow.trans (Complex.abs_re_le_norm _)
    have hsq := pow_le_pow_left₀ (by positivity) hnorm_low 2
    refine le_trans ?_ hsq
    rw [mul_pow, ← Real.rpow_natCast (‖ξ‖ ^ (-2 : ℝ)) 2, ← Real.rpow_mul hξ_pos.le]
    norm_num
  have hcongr : (∫ ξ in {ξ : Eucl 1 | M ≤ ‖ξ‖},
      ‖(𝓕 (modulusL2 cuspSignal1D.1) : L2Signal 1) ξ‖ ^ 2) =
      ∫ ξ in {ξ : Eucl 1 | M ≤ ‖ξ‖}, ‖𝓕 (⇑(modulusL2 cuspSignal1D.1)) ξ‖ ^ 2 :=
    setIntegral_congr_ae (measurableSet_le measurable_const continuous_norm.measurable)
      (hmod_ae.mono fun ξ hξ _ ↦ by rw [hξ])
  rw [hcongr]
  have hint_sq : Integrable (fun ξ : Eucl 1 ↦ ‖𝓕 (⇑(modulusL2 cuspSignal1D.1)) ξ‖ ^ 2) volume :=
    (integrable_norm_sq_l2Signal (𝓕 (modulusL2 cuspSignal1D.1))).congr
      (hmod_ae.mono fun ξ hξ ↦ by dsimp only; rw [hξ])
  have hint_pow : IntegrableOn (fun t : ℝ ↦ c₁ ^ 2 * t ^ (-4 : ℝ)) (Ioi M) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) hM_pos).const_mul _
  have hIoi_sub : eucl1LIE.symm '' Ioi M ⊆ {ξ : Eucl 1 | M ≤ ‖ξ‖} := by
    rintro _ ⟨t, ht, rfl⟩
    change M ≤ ‖eucl1LIE.symm t‖
    rw [eucl1LIE.symm.norm_map, Real.norm_eq_abs, abs_of_pos (hM_pos.trans (mem_Ioi.mp ht))]
    exact (mem_Ioi.mp ht).le
  have hcomp_eq : (∫ t in Ioi M, ‖𝓕 (⇑(modulusL2 cuspSignal1D.1)) (eucl1LIE.symm t)‖ ^ 2) =
      ∫ ξ in eucl1LIE.symm '' Ioi M, ‖𝓕 (⇑(modulusL2 cuspSignal1D.1)) ξ‖ ^ 2 := by
    have hmp := eucl1LIE.symm.measurePreserving
    rw [← hmp.setIntegral_preimage_emb eucl1LIE.symm.toHomeomorph.measurableEmbedding _
      (eucl1LIE.symm '' Ioi M)]
    have hpre : eucl1LIE.symm ⁻¹' (eucl1LIE.symm '' Ioi M) = Ioi M :=
      eucl1LIE.symm.injective.preimage_image _
    rw [hpre]
  calc c₀ * M ^ (-3 : ℝ)
      = c₁ ^ 2 * (-M ^ ((-4 : ℝ) + 1) / ((-4 : ℝ) + 1)) := by dsimp only [c₀]; ring_nf
    _ = ∫ t in Ioi M, c₁ ^ 2 * t ^ (-4 : ℝ) := by
        rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hM_pos]
    _ ≤ ∫ t in Ioi M, ‖𝓕 (⇑(modulusL2 cuspSignal1D.1)) (eucl1LIE.symm t)‖ ^ 2 := by
        refine setIntegral_mono_on hint_pow
          ((eucl1LIE.symm.measurePreserving.integrable_comp_of_integrable
            hint_sq).integrableOn)
          measurableSet_Ioi fun t ht ↦ ?_
        have hnorm : M ≤ ‖eucl1LIE.symm t‖ := by
          rw [eucl1LIE.symm.norm_map, Real.norm_eq_abs, abs_of_pos (hM_pos.trans ht)]
          exact ht.le
        simpa [eucl1LIE.symm.norm_map, Real.norm_eq_abs, abs_of_pos (hM_pos.trans ht)] using
          hpt_lower (eucl1LIE.symm t) hnorm
    _ = ∫ ξ in eucl1LIE.symm '' Ioi M, ‖𝓕 (⇑(modulusL2 cuspSignal1D.1)) ξ‖ ^ 2 := hcomp_eq
    _ ≤ ∫ ξ in {ξ : Eucl 1 | M ≤ ‖ξ‖}, ‖𝓕 (⇑(modulusL2 cuspSignal1D.1)) ξ‖ ^ 2 :=
        setIntegral_mono_set hint_sq.integrableOn (Eventually.of_forall fun _ ↦ sq_nonneg _)
          (Eventually.of_forall hIoi_sub)

end Papers.arxiv_2406_05121
