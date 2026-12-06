module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liejun Shen, Marco Squassina, Xiaoyu Zeng,
   "Infinitely many solutions for a class of fractional Schrodinger equations coupled with
   neutral scalar field", arXiv:2402.12006, https://arxiv.org/abs/2402.12006. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FractionalSobolev.Embedding
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Fourier.LpSpace

/-!
# Function Spaces, Exponents, and Standing Assumptions for `arXiv:2402.12006`

This module sets up the canonical spatial carrier `ℝ³ = EuclideanSpace ℝ (Fin 3)`, the fractional
Sobolev Hilbert spaces `H^s(ℝ³)` and Bessel potential spaces `L^{t,2}(ℝ³)` built on
`PaperLib.RealFracSobolev`, the critical fractional Sobolev exponent `2^*_s = 6 / (3 - 2s)`,
Hölder conjugate exponent relations for `(H₂)`–`(H₅)`, and the standing potential/nonlinearity
assumptions `(H₁)`–`(H₅)` of Shen, Squassina, and Zeng (`arXiv:2402.12006`, Section 1.2).

Under Mathlib's Fourier convention `𝓕 u(ξ) = ∫ e^{-2π i ⟪x, ξ⟫} u(x) dx`, the fractional
Laplacian `(-Δ)^s` on `Hs s` has Fourier multiplier `(2π‖ξ‖)^{2s}`. To keep the physical-space
derivative convention consistent between `(-Δ)^s` and `(I - Δ)^t`, the Bessel inner product
`besselInner` on `Lt2 t` is normalized via the unitary `L²`-dilation `besselRescale` so that
`besselInner u v = ∫ (1 + (2π‖ξ‖)²)^t Re ⟪𝓕 u(ξ), 𝓕 v(ξ)⟫_ℂ dξ` and
`‖u‖_{L^{t,2}(ℝ³)} = ‖(I - Δ)^{t/2} u‖_{L²(ℝ³)}`.

## Main declarations

* `Papers.arxiv_2402_12006.R3`: canonical 3-dimensional Euclidean space
  `EuclideanSpace ℝ (Fin 3)`.
* `Papers.arxiv_2402_12006.Hs`: real fractional Sobolev Hilbert space `H^s(ℝ³)`.
* `Papers.arxiv_2402_12006.Lt2`: real Bessel function space `L^{t,2}(ℝ³)`.
* `Papers.arxiv_2402_12006.besselRescale`, `Papers.arxiv_2402_12006.besselInner`,
  `Papers.arxiv_2402_12006.besselNorm`: physical-space `(I - Δ)^t` rescaling, inner product,
  and norm on `Lt2 t`.
* `Papers.arxiv_2402_12006.critExp`: critical fractional Sobolev exponent `2^*_s = 6 / (3 - 2s)`.
* `Papers.arxiv_2402_12006.weightExp`, `Papers.arxiv_2402_12006.nonlinExp`: Lebesgue
  integrability exponents `3 / (4s - 3)` and `q₀ = 6 / (6 - q(3 - 2s))`.
* `Papers.arxiv_2402_12006.HasPotentialBounds`, `Papers.arxiv_2402_12006.HasCouplingWeight`,
  `Papers.arxiv_2402_12006.HasSublinearNonlinearity`,
  `Papers.arxiv_2402_12006.HasSubquadraticNegNonlinearity`,
  `Papers.arxiv_2402_12006.HasSuperquadraticPosNonlinearity`: standing assumptions `(H₁)`–`(H₅)`.

## Source correspondence

* `LMX24.tex` (`\subsection{Assumptions and main results}`,
  lines 363–415, and `\subsection*{Notations}`, lines 454–471):
  * Critical exponent `2^*_s := 6 / (3 - 2s)` (line 175): `critExp`.
  * Assumption `(H₁)` (lines 366–367): `HasPotentialBounds` (paired with the spectral-gap predicate
    `HasSpectralGapPotential` in `SpectralSplitting.lean`).
  * Assumption `(H₂)` (lines 368–369): `HasCouplingWeight`.
  * Assumption `(H₃)` (lines 379–380): `HasSublinearNonlinearity`.
  * Assumption `(H₄)` (lines 393–394): `HasSubquadraticNegNonlinearity`.
  * Assumption `(H₅)` (lines 407–409): `HasSuperquadraticPosNonlinearity`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Set TemperedDistribution
open scoped BesselPotentialSpace ENNReal FourierTransform InnerProductSpace Real SchwartzMap

namespace Papers.arxiv_2402_12006

/-! ### Spatial Carrier and Function Spaces -/

/-- The 3-dimensional Euclidean space `ℝ³` represented canonically via `EuclideanSpace`. -/
@[nolint defsWithUnderscore] abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The real fractional Sobolev Hilbert space `H^s(ℝ³)` of order `s : ℝ`. -/
@[nolint defsWithUnderscore] abbrev Hs (s : ℝ) : Type := PaperLib.RealFracSobolev R3 s

/-- The real Bessel function space `L^{t,2}(ℝ³)` of order `t : ℝ`, sharing the underlying
carrier `PaperLib.RealFracSobolev R3 t` and equipped with the physical-space Bessel inner product
`besselInner` whose Fourier multiplier is `(1 + (2π‖ξ‖)²)^t`, matching `(-Δ)^s` on `Hs s`. -/
@[nolint defsWithUnderscore] abbrev Lt2 (t : ℝ) : Type := PaperLib.RealFracSobolev R3 t

/-! ### `2π`-Normalized Spatial Dilation and Physical-Space Bessel Inner Product -/

private lemma two_pi_pos : (0 : ℝ) < 2 * π := by positivity

private theorem finrank_R3 : Module.finrank ℝ R3 = 3 := finrank_euclideanSpace_fin

theorem eLpNorm_comp_smul_eq {F : Type*} [NormedAddCommGroup F] {f : R3 → F}
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp_top : p ≠ ⊤) {r : ℝ} (hr : 0 < r) :
    eLpNorm (fun x : R3 ↦ f (r • x)) p (volume : Measure R3) =
      ENNReal.ofReal (r ^ (-(3 : ℝ) / p.toReal)) * eLpNorm f p (volume : Measure R3) := by
  have hemb : MeasurableEmbedding (fun x : R3 ↦ r • x) :=
    (Homeomorph.smulOfNeZero r hr.ne').measurableEmbedding
  have hmap : Measure.map (fun x : R3 ↦ r • x) (volume : Measure R3) =
      ENNReal.ofReal (r ^ (-(3 : ℝ))) • (volume : Measure R3) := by
    rw [Measure.map_addHaar_smul (volume : Measure R3) hr.ne', finrank_R3,
      abs_of_pos (inv_pos.mpr (pow_pos hr _)), ← Real.rpow_natCast r, ← Real.rpow_neg hr.le,
      Nat.cast_ofNat]
  have h1 := hemb.eLpNorm_map_measure (μ := (volume : Measure R3)) (p := p) (g := f)
  change eLpNorm f p (Measure.map (fun x : R3 ↦ r • x) (volume : Measure R3)) =
    eLpNorm (fun x : R3 ↦ f (r • x)) p (volume : Measure R3) at h1
  rw [← h1, hmap, eLpNorm_smul_measure_of_ne_zero_of_ne_top hp0 hp_top, smul_eq_mul,
    one_div, ENNReal.toReal_inv,
    ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hr _),
    ← Real.rpow_mul hr.le, div_eq_mul_inv]

private lemma qmp_smul {r : ℝ} (hr : 0 < r) :
    QuasiMeasurePreserving (fun x : R3 ↦ r • x) (volume : Measure R3) (volume : Measure R3) := by
  refine ⟨(continuous_const_smul r).measurable.aemeasurable, ?_⟩
  rw [Measure.map_addHaar_smul (volume : Measure R3) hr.ne']
  exact Measure.AbsolutelyContinuous.smul_left Measure.AbsolutelyContinuous.rfl _

theorem memLp_comp_smul_two {F : Type*} [NormedAddCommGroup F] {r : ℝ} (hr : 0 < r)
    (f : Lp F 2 (volume : Measure R3)) :
    MemLp (fun x : R3 ↦ f (r • x)) 2 (volume : Measure R3) := by
  refine memLp_iff.mpr ?_
  rw [eLpNorm_comp_smul_eq two_ne_zero ENNReal.ofNat_ne_top hr]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Lp.eLpNorm_lt_top f)

/-- Spatial dilation `x ↦ f (r • x)` on `Lp F 2 volume` for `r > 0`. -/
@[expose, nolint defsWithUnderscore]
def dilateLp {F : Type*} [NormedAddCommGroup F] {r : ℝ} (hr : 0 < r)
    (f : Lp F 2 (volume : Measure R3)) : Lp F 2 (volume : Measure R3) :=
  (memLp_comp_smul_two hr f).toLp _

theorem coeFn_dilateLp {F : Type*} [NormedAddCommGroup F] {r : ℝ} (hr : 0 < r)
    (f : Lp F 2 (volume : Measure R3)) :
    (dilateLp hr f : R3 → F) =ᵐ[volume] fun x : R3 ↦ f (r • x) :=
  (memLp_comp_smul_two hr f).coeFn_toLp

private lemma continuous_dilateLp {F : Type*} [NormedAddCommGroup F] {r : ℝ} (hr : 0 < r) :
    Continuous (dilateLp (F := F) hr) := by
  refine LipschitzWith.continuous (K := Real.toNNReal (r ^ (-(3 : ℝ) / 2))) ?_
  intro f g
  rw [eDist_eq_eNorm_sub, eDist_eq_eNorm_sub, Lp.eNorm_def, Lp.eNorm_def]
  have hae : (dilateLp hr f - dilateLp hr g : Lp F 2 (volume : Measure R3)) =ᵐ[volume]
      fun x : R3 ↦ (f - g : Lp F 2 (volume : Measure R3)) (r • x) := by
    filter_upwards [Lp.coeFn_sub (dilateLp hr f) (dilateLp hr g), coeFn_dilateLp hr f,
      coeFn_dilateLp hr g, (qmp_smul hr).ae_eq_comp (Lp.coeFn_sub f g)] with x h1 h2 h3 h4
    rw [h1, Pi.sub_apply, h2, h3]
    exact h4.symm
  rw [eLpNorm_congr_ae hae, eLpNorm_comp_smul_eq two_ne_zero ENNReal.ofNat_ne_top hr,
    ENNReal.toReal_ofNat]
  exact le_of_eq (congrArg (· * eLpNorm (f - g : Lp F 2 (volume : Measure R3)) 2 volume) rfl)

private lemma dilateLp_add {F : Type*} [NormedAddCommGroup F] {r : ℝ} (hr : 0 < r)
    (f g : Lp F 2 (volume : Measure R3)) :
    dilateLp hr (f + g) = dilateLp hr f + dilateLp hr g := by
  refine Lp.ext ?_
  filter_upwards [coeFn_dilateLp hr (f + g), Lp.coeFn_add (dilateLp hr f) (dilateLp hr g),
    coeFn_dilateLp hr f, coeFn_dilateLp hr g,
    (qmp_smul hr).ae_eq_comp (Lp.coeFn_add f g)] with x h1 h2 h3 h4 h5
  simp only [Function.comp_apply, Pi.add_apply] at h5
  rw [h1, h5, h2, Pi.add_apply, h3, h4]

private lemma dilateLp_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {r : ℝ} (hr : 0 < r) (c : ℝ) (f : Lp F 2 (volume : Measure R3)) :
    dilateLp hr (c • f) = c • dilateLp hr f := by
  refine Lp.ext ?_
  filter_upwards [coeFn_dilateLp hr (c • f), Lp.coeFn_smul c (dilateLp hr f),
    coeFn_dilateLp hr f, (qmp_smul hr).ae_eq_comp (Lp.coeFn_smul c f)] with x h1 h2 h3 h4
  simp only [Function.comp_apply, Pi.smul_apply] at h4
  rw [h1, h4, h2, Pi.smul_apply, h3]

private lemma dilateLp_comp_inv {F : Type*} [NormedAddCommGroup F] {r : ℝ} (hr : 0 < r)
    (f : Lp F 2 (volume : Measure R3)) :
    dilateLp (inv_pos.mpr hr) (dilateLp hr f) = f := by
  refine Lp.ext ?_
  filter_upwards [coeFn_dilateLp (inv_pos.mpr hr) (dilateLp hr f),
    (qmp_smul (inv_pos.mpr hr)).ae_eq_comp (coeFn_dilateLp hr f)] with x h1 h2
  simp only [Function.comp_apply] at h2
  rw [h1, h2, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]

private lemma dilateLp_inv_comp {F : Type*} [NormedAddCommGroup F] {r : ℝ} (hr : 0 < r)
    (f : Lp F 2 (volume : Measure R3)) :
    dilateLp hr (dilateLp (inv_pos.mpr hr) f) = f := by
  refine Lp.ext ?_
  filter_upwards [coeFn_dilateLp hr (dilateLp (inv_pos.mpr hr) f),
    (qmp_smul hr).ae_eq_comp (coeFn_dilateLp (inv_pos.mpr hr) f)] with x h1 h2
  simp only [Function.comp_apply] at h2
  rw [h1, h2, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]

private lemma fourier_dilateLp {r : ℝ} (hr : 0 < r) (f : Lp ℂ 2 (volume : Measure R3)) :
    𝓕 (dilateLp hr f) =
      (((r ^ (-3 : ℝ) : ℝ) : ℂ) • dilateLp (inv_pos.mpr hr) (𝓕 f)) := by
  have hdense : DenseRange (SchwartzMap.toLpCLM ℝ ℂ 2 (volume : Measure R3)) :=
    SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top
  have hc1 : Continuous (fun g : Lp ℂ 2 (volume : Measure R3) ↦ 𝓕 (dilateLp hr g)) :=
    (Lp.fourierTransformₗᵢ R3 ℂ).continuous.comp (continuous_dilateLp hr)
  have hc2 : Continuous (fun g : Lp ℂ 2 (volume : Measure R3) ↦
      (((r ^ (-3 : ℝ) : ℝ) : ℂ) • dilateLp (inv_pos.mpr hr) (𝓕 g))) :=
    (continuous_const_smul _).comp
      ((continuous_dilateLp (inv_pos.mpr hr)).comp (Lp.fourierTransformₗᵢ R3 ℂ).continuous)
  refine congrFun (hdense.equalizer hc1 hc2 (funext fun φ ↦ ?_)) f
  change 𝓕 (dilateLp hr (φ.toLp 2)) =
    (((r ^ (-3 : ℝ) : ℝ) : ℂ) • dilateLp (inv_pos.mpr hr) (𝓕 (φ.toLp 2)))
  have hint_d : Integrable (fun x : R3 ↦ φ (r • x)) volume :=
    (φ.integrable (μ := volume)).comp_smul hr.ne'
  have hmem_d : MemLp (fun x : R3 ↦ φ (r • x)) 2 volume := by
    refine memLp_iff.mpr ?_
    rw [eLpNorm_comp_smul_eq two_ne_zero ENNReal.ofNat_ne_top hr]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (φ.memLp 2 volume).eLpNorm_lt_top
  have hd_eq : dilateLp hr (φ.toLp 2) = hmem_d.toLp _ := by
    refine Lp.ext ?_
    filter_upwards [coeFn_dilateLp hr (φ.toLp 2), hmem_d.coeFn_toLp,
      (qmp_smul hr).ae_eq_comp (φ.coeFn_toLp 2 volume)] with x h1 h2 h3
    rw [h1, h2]; exact h3
  have hf_d : (𝓕 (fun x : R3 ↦ φ (r • x))) =
      fun ξ : R3 ↦ ((r ^ (-3 : ℝ) : ℝ) : ℂ) * 𝓕 φ (r⁻¹ • ξ) := by
    ext ξ
    rw [SchwartzMap.fourier_coe, Real.fourier_eq', Real.fourier_eq']
    have hcomp := Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure R3))
      (fun y : R3 ↦ Complex.exp (↑(-2 * π * ⟪y, r⁻¹ • ξ⟫_ℝ) * Complex.I) • φ y) r (hR := hr.le)
    have heq_in : (fun x : R3 ↦ Complex.exp (↑(-2 * π * ⟪x, ξ⟫_ℝ) * Complex.I) • φ (r • x)) =
        fun x : R3 ↦ Complex.exp (↑(-2 * π * ⟪r • x, r⁻¹ • ξ⟫_ℝ) * Complex.I) • φ (r • x) := by
      ext x
      have hinner : ⟪r • x, r⁻¹ • ξ⟫_ℝ = ⟪x, ξ⟫_ℝ := by
        rw [inner_smul_left, inner_smul_right, conj_trivial, ← mul_assoc, mul_inv_cancel₀ hr.ne',
          one_mul]
      rw [hinner]
    rw [heq_in, hcomp, finrank_R3, Complex.real_smul, ← Real.rpow_natCast r, ← Real.rpow_neg hr.le]
    norm_num
  refine Lp.ext ?_
  filter_upwards [hd_eq ▸ hint_d.coeFn_fourier_toLp hmem_d,
    Lp.coeFn_smul (((r ^ (-3 : ℝ) : ℝ) : ℂ))
      (dilateLp (inv_pos.mpr hr) (𝓕 (φ.toLp 2))),
    coeFn_dilateLp (inv_pos.mpr hr) (𝓕 (φ.toLp 2)),
    (qmp_smul (inv_pos.mpr hr)).ae_eq_comp
      (SchwartzMap.toLp_fourier_eq φ ▸ (𝓕 φ).coeFn_toLp 2 volume)]
    with ξ h1 h2 h3 h4
  rw [h1, h2, Pi.smul_apply, h3, smul_eq_mul, hf_d]
  exact congrArg _ h4.symm

private lemma ofReal_compLp_dilateLp {r : ℝ} (hr : 0 < r)
    (f : Lp ℝ 2 (volume : Measure R3)) :
    Complex.ofRealCLM.compLp (dilateLp hr f) = dilateLp hr (Complex.ofRealCLM.compLp f) := by
  refine Lp.ext ?_
  filter_upwards [Complex.ofRealCLM.coeFn_compLp (dilateLp hr f),
    coeFn_dilateLp hr f, coeFn_dilateLp hr (Complex.ofRealCLM.compLp f),
    (qmp_smul hr).ae_eq_comp (Complex.ofRealCLM.coeFn_compLp f)] with x h1 h2 h3 h4
  rw [h1, Complex.ofRealCLM_apply, h2, h3]; exact h4.symm

private lemma jb_rpow_dilate_le {r t : ℝ} (hr : 0 < r) (x : ℝ) (_hx : 0 ≤ x) :
    (1 + (r * x) ^ 2) ^ (t / 2) ≤ max 1 (r ^ t) * (1 + x ^ 2) ^ (t / 2) := by
  have h1x : 0 < 1 + x ^ 2 := by positivity
  have hpow_rt : (r ^ 2) ^ (t / 2) = r ^ t := by
    rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le, Nat.cast_ofNat,
      mul_div_cancel₀ _ two_ne_zero]
  rcases le_total 0 t with ht | ht <;> rcases le_total 1 r with hr1 | hr1
  · have hle : 1 + (r * x) ^ 2 ≤ r ^ 2 * (1 + x ^ 2) := by
      have : (1 : ℝ) ≤ r ^ 2 := one_le_pow₀ hr1
      nlinarith [sq_nonneg x]
    have hp := Real.rpow_le_rpow (by positivity) hle (div_nonneg ht zero_le_two)
    rw [Real.mul_rpow (sq_nonneg r) h1x.le, hpow_rt] at hp
    exact hp.trans (mul_le_mul_of_nonneg_right (le_max_right 1 _) (by positivity))
  · have hle : 1 + (r * x) ^ 2 ≤ 1 + x ^ 2 := by
      have : r ^ 2 ≤ 1 := pow_le_one₀ hr.le hr1
      nlinarith [sq_nonneg x]
    have hp := Real.rpow_le_rpow (by positivity) hle (div_nonneg ht zero_le_two)
    calc (1 + (r * x) ^ 2) ^ (t / 2) ≤ 1 * (1 + x ^ 2) ^ (t / 2) := by simpa using hp
      _ ≤ max 1 (r ^ t) * (1 + x ^ 2) ^ (t / 2) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · have hle : 1 + x ^ 2 ≤ 1 + (r * x) ^ 2 := by
      have : (1 : ℝ) ≤ r ^ 2 := one_le_pow₀ hr1
      nlinarith [sq_nonneg x]
    have hp := Real.rpow_le_rpow_of_nonpos h1x hle (div_nonpos_of_nonpos_of_nonneg ht zero_le_two)
    calc (1 + (r * x) ^ 2) ^ (t / 2) ≤ 1 * (1 + x ^ 2) ^ (t / 2) := by simpa using hp
      _ ≤ max 1 (r ^ t) * (1 + x ^ 2) ^ (t / 2) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · have hle : r ^ 2 * (1 + x ^ 2) ≤ 1 + (r * x) ^ 2 := by
      have : r ^ 2 ≤ 1 := pow_le_one₀ hr.le hr1
      nlinarith [sq_nonneg x]
    have hp := Real.rpow_le_rpow_of_nonpos (mul_pos (sq_pos_of_pos hr) h1x) hle
      (div_nonpos_of_nonpos_of_nonneg ht zero_le_two)
    rw [Real.mul_rpow (sq_nonneg r) h1x.le, hpow_rt] at hp
    exact hp.trans (mul_le_mul_of_nonneg_right (le_max_right 1 _) (by positivity))

/-- Spatial dilation `x ↦ f (r • x)` preserves real `H^{t,2}` Sobolev membership for any `t : ℝ`
and `r > 0`. -/
theorem memSobolev_dilateLp {r : ℝ} (hr : 0 < r) {t : ℝ} {f : Lp ℝ 2 (volume : Measure R3)}
    (hf : MemSobolev t 2 (Lp.toTemperedDistribution (Complex.ofRealCLM.compLp f))) :
    MemSobolev t 2
      (Lp.toTemperedDistribution (Complex.ofRealCLM.compLp (dilateLp hr f))) := by
  rw [PaperLib.RealFracSobolev.memSobolev_iff_memLp_japaneseBracket_smul_fourier] at hf ⊢
  have hfour : (𝓕 (Complex.ofRealCLM.compLp (dilateLp hr f)) : Lp ℂ 2 (volume : Measure R3)) =
      (((r ^ (-3 : ℝ) : ℝ) : ℂ) • dilateLp (inv_pos.mpr hr)
        (𝓕 (Complex.ofRealCLM.compLp f))) := by
    rw [ofReal_compLp_dilateLp hr f, fourier_dilateLp hr]
  have hae : (fun ξ : R3 ↦ (((1 + ‖ξ‖ ^ 2) ^ (t / 2) : ℝ) : ℂ) •
      (𝓕 (Complex.ofRealCLM.compLp (dilateLp hr f)) : Lp ℂ 2 (volume : Measure R3)) ξ) =ᵐ[volume]
      fun ξ : R3 ↦ (((1 + ‖ξ‖ ^ 2) ^ (t / 2) : ℝ) : ℂ) •
        (((r ^ (-3 : ℝ) : ℝ) : ℂ) •
          (𝓕 (Complex.ofRealCLM.compLp f) : Lp ℂ 2 (volume : Measure R3)) (r⁻¹ • ξ)) := by
    filter_upwards [Lp.coeFn_smul (((r ^ (-3 : ℝ) : ℝ) : ℂ))
        (dilateLp (inv_pos.mpr hr) (𝓕 (Complex.ofRealCLM.compLp f))),
      coeFn_dilateLp (inv_pos.mpr hr) (𝓕 (Complex.ofRealCLM.compLp f))] with ξ h1 h2
    rw [hfour, h1, Pi.smul_apply, h2]
  have hcomp_mem : MemLp (fun ξ : R3 ↦ (((1 + ‖r⁻¹ • ξ‖ ^ 2) ^ (t / 2) : ℝ) : ℂ) •
      (𝓕 (Complex.ofRealCLM.compLp f) : Lp ℂ 2 (volume : Measure R3)) (r⁻¹ • ξ)) 2 volume := by
    refine memLp_iff.mpr ?_
    have hcomp_eq := eLpNorm_comp_smul_eq (f := fun ξ : R3 ↦
      (((1 + ‖ξ‖ ^ 2) ^ (t / 2) : ℝ) : ℂ) •
        (𝓕 (Complex.ofRealCLM.compLp f) : Lp ℂ 2 (volume : Measure R3)) ξ)
      two_ne_zero ENNReal.ofNat_ne_top (inv_pos.mpr hr)
    rw [hcomp_eq]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top
  have hmeas_lhs : AEStronglyMeasurable (fun ξ : R3 ↦ (((1 + ‖ξ‖ ^ 2) ^ (t / 2) : ℝ) : ℂ) •
      (𝓕 (Complex.ofRealCLM.compLp (dilateLp hr f)) : Lp ℂ 2 (volume : Measure R3)) ξ) volume := by
    have hc : Continuous (fun ξ : R3 ↦ (((1 + ‖ξ‖ ^ 2) ^ (t / 2) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp
        ((continuous_const.add (continuous_norm.pow 2)).rpow_const fun ξ ↦
          Or.inl (by positivity : (0 : ℝ) < 1 + ‖ξ‖ ^ 2).ne')
    exact hc.aestronglyMeasurable.smul (Lp.aestronglyMeasurable _)
  refine (hcomp_mem.const_smul (r ^ (-3 : ℝ) * max 1 (r ^ t))).of_le hmeas_lhs ?_
  filter_upwards [hae] with ξ hξ
  rw [hξ, norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Real.rpow_pos_of_pos hr _).le]
  have hnorm_eq : ‖ξ‖ = r * ‖r⁻¹ • ξ‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hr).le, ← mul_assoc, mul_inv_cancel₀ hr.ne',
      one_mul]
  have hjb := jb_rpow_dilate_le (t := t) hr ‖r⁻¹ • ξ‖ (norm_nonneg _)
  rw [← hnorm_eq] at hjb
  have hsmul_bd :
      ‖(r ^ (-3 : ℝ) * max 1 (r ^ t)) •
        ((((1 + ‖r⁻¹ • ξ‖ ^ 2) ^ (t / 2) : ℝ) : ℂ) •
          (𝓕 (Complex.ofRealCLM.compLp f) : Lp ℂ 2 (volume : Measure R3)) (r⁻¹ • ξ))‖ =
      r ^ (-3 : ℝ) * max 1 (r ^ t) * ((1 + ‖r⁻¹ • ξ‖ ^ 2) ^ (t / 2) *
        ‖(𝓕 (Complex.ofRealCLM.compLp f) : Lp ℂ 2 (volume : Measure R3)) (r⁻¹ • ξ)‖) := by
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hr.le _)
      (le_trans zero_le_one (le_max_left _ _))), Complex.norm_real,
      Real.norm_of_nonneg (by positivity), mul_assoc]
  rw [Pi.smul_apply, hsmul_bd]
  calc (1 + ‖ξ‖ ^ 2) ^ (t / 2) *
        (r ^ (-3 : ℝ) *
          ‖(𝓕 (Complex.ofRealCLM.compLp f) : Lp ℂ 2 (volume : Measure R3)) (r⁻¹ • ξ)‖)
      = r ^ (-3 : ℝ) * ((1 + ‖ξ‖ ^ 2) ^ (t / 2) *
          ‖(𝓕 (Complex.ofRealCLM.compLp f) : Lp ℂ 2 (volume : Measure R3)) (r⁻¹ • ξ)‖) := by ring
    _ ≤ r ^ (-3 : ℝ) * ((max 1 (r ^ t) * (1 + ‖r⁻¹ • ξ‖ ^ 2) ^ (t / 2)) *
          ‖(𝓕 (Complex.ofRealCLM.compLp f) : Lp ℂ 2 (volume : Measure R3)) (r⁻¹ • ξ)‖) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hjb (norm_nonneg _))
          (Real.rpow_nonneg hr.le _)
    _ = r ^ (-3 : ℝ) * max 1 (r ^ t) * ((1 + ‖r⁻¹ • ξ‖ ^ 2) ^ (t / 2) *
          ‖(𝓕 (Complex.ofRealCLM.compLp f) : Lp ℂ 2 (volume : Measure R3)) (r⁻¹ • ξ)‖) := by ring

/-- Unitary `L²` rescaling `f ↦ (2π)^{3/2} f(2π ·)` converting Mathlib's `(I - (2π)^{-2} Δ)^t`
multiplier `(1 + ‖ξ‖²)^t` into the physical-space Bessel multiplier `(1 + (2π‖ξ‖)²)^t`. -/
@[expose, nolint defsWithUnderscore]
def besselRescaleLp (f : Lp ℝ 2 (volume : Measure R3)) : Lp ℝ 2 (volume : Measure R3) :=
  ((2 * π) ^ (3 / 2 : ℝ) : ℝ) • dilateLp (by positivity : (0 : ℝ) < 2 * π) f

/-- Inverse unitary `L²` rescaling `f ↦ (2π)^{-3/2} f((2π)^{-1} ·)`. -/
@[expose, nolint defsWithUnderscore]
def besselUnrescaleLp (f : Lp ℝ 2 (volume : Measure R3)) : Lp ℝ 2 (volume : Measure R3) :=
  ((2 * π) ^ (-(3 / 2 : ℝ)) : ℝ) • dilateLp (inv_pos.mpr (by positivity : (0 : ℝ) < 2 * π)) f

theorem coeFn_besselRescaleLp (f : Lp ℝ 2 (volume : Measure R3)) :
    (besselRescaleLp f : R3 → ℝ) =ᵐ[volume]
      fun x : R3 ↦ (2 * π) ^ (3 / 2 : ℝ) * f ((2 * π) • x) := by
  filter_upwards [Lp.coeFn_smul ((2 * π) ^ (3 / 2 : ℝ)) (dilateLp two_pi_pos f),
    coeFn_dilateLp two_pi_pos f] with x h1 h2
  rw [besselRescaleLp, h1, Pi.smul_apply, smul_eq_mul, h2]

theorem besselRescaleLp_add (f g : Lp ℝ 2 (volume : Measure R3)) :
    besselRescaleLp (f + g) = besselRescaleLp f + besselRescaleLp g := by
  simp only [besselRescaleLp, dilateLp_add, smul_add]

theorem besselRescaleLp_smul (c : ℝ) (f : Lp ℝ 2 (volume : Measure R3)) :
    besselRescaleLp (c • f) = c • besselRescaleLp f := by
  simp only [besselRescaleLp, dilateLp_smul, smul_comm c]

theorem besselUnrescaleLp_besselRescaleLp (f : Lp ℝ 2 (volume : Measure R3)) :
    besselUnrescaleLp (besselRescaleLp f) = f := by
  rw [besselUnrescaleLp, besselRescaleLp, dilateLp_smul, smul_smul,
    ← Real.rpow_add two_pi_pos, neg_add_cancel, Real.rpow_zero, one_smul,
    dilateLp_comp_inv]

theorem besselRescaleLp_besselUnrescaleLp (f : Lp ℝ 2 (volume : Measure R3)) :
    besselRescaleLp (besselUnrescaleLp f) = f := by
  rw [besselRescaleLp, besselUnrescaleLp, dilateLp_smul, smul_smul,
    ← Real.rpow_add two_pi_pos, add_neg_cancel, Real.rpow_zero, one_smul,
    dilateLp_inv_comp]

theorem norm_besselRescaleLp (f : Lp ℝ 2 (volume : Measure R3)) :
    ‖besselRescaleLp f‖ = ‖f‖ := by
  rw [besselRescaleLp, Lp.norm_def, Lp.norm_def]
  congr 1
  have hae : ((((2 * π) ^ (3 / 2 : ℝ) : ℝ) • dilateLp two_pi_pos f :
      Lp ℝ 2 (volume : Measure R3)) : R3 → ℝ) =ᵐ[volume]
      fun x : R3 ↦ (2 * π) ^ (3 / 2 : ℝ) * f ((2 * π) • x) :=
    coeFn_besselRescaleLp f
  have hsmul : (fun x : R3 ↦ (2 * π) ^ (3 / 2 : ℝ) * f ((2 * π) • x)) =
      ((2 * π) ^ (3 / 2 : ℝ) : ℝ) • fun x : R3 ↦ f ((2 * π) • x) := rfl
  rw [eLpNorm_congr_ae hae, hsmul, eLpNorm_const_smul,
    eLpNorm_comp_smul_eq two_ne_zero ENNReal.ofNat_ne_top two_pi_pos, ENNReal.toReal_ofNat,
    ← mul_assoc]
  have h1 : ‖(2 * π) ^ (3 / 2 : ℝ)‖ₑ * ENNReal.ofReal ((2 * π) ^ (-(3 : ℝ) / 2)) = 1 := by
    rw [Real.eNorm_eq_ofReal_abs, abs_of_pos (Real.rpow_pos_of_pos two_pi_pos _),
      ← ENNReal.ofReal_mul (Real.rpow_pos_of_pos two_pi_pos _).le,
      ← Real.rpow_add two_pi_pos, show (3 / 2 : ℝ) + -(3 : ℝ) / 2 = 0 by ring, Real.rpow_zero,
      ENNReal.ofReal_one]
  rw [h1, one_mul]

theorem inner_besselRescaleLp (f g : Lp ℝ 2 (volume : Measure R3)) :
    ⟪besselRescaleLp f, besselRescaleLp g⟫_ℝ = ⟪f, g⟫_ℝ := by
  have hadd : ‖besselRescaleLp f + besselRescaleLp g‖ ^ 2 = ‖f + g‖ ^ 2 := by
    rw [← besselRescaleLp_add, norm_besselRescaleLp]
  rw [norm_add_sq_real, norm_add_sq_real, norm_besselRescaleLp, norm_besselRescaleLp] at hadd
  linarith

theorem memSobolev_besselRescaleLp {t : ℝ} {f : Lp ℝ 2 (volume : Measure R3)}
    (hf : MemSobolev t 2 (Lp.toTemperedDistribution (Complex.ofRealCLM.compLp f))) :
    MemSobolev t 2
      (Lp.toTemperedDistribution (Complex.ofRealCLM.compLp (besselRescaleLp f))) := by
  rw [besselRescaleLp]
  have heq : Complex.ofRealCLM.compLp (((2 * π) ^ (3 / 2 : ℝ) : ℝ) • dilateLp two_pi_pos f) =
      (((2 * π) ^ (3 / 2 : ℝ) : ℝ) : ℂ) • Complex.ofRealCLM.compLp (dilateLp two_pi_pos f) := by
    refine Lp.ext ?_
    filter_upwards [Complex.ofRealCLM.coeFn_compLp (((2 * π) ^ (3 / 2 : ℝ) : ℝ) •
        dilateLp two_pi_pos f),
      Lp.coeFn_smul ((2 * π) ^ (3 / 2 : ℝ)) (dilateLp two_pi_pos f),
      Lp.coeFn_smul (((2 * π) ^ (3 / 2 : ℝ) : ℝ) : ℂ)
        (Complex.ofRealCLM.compLp (dilateLp two_pi_pos f)),
      Complex.ofRealCLM.coeFn_compLp (dilateLp two_pi_pos f)] with x h1 h2 h3 h4
    simp only [h1, h2, h3, h4, Complex.ofRealCLM_apply, Pi.smul_apply, smul_eq_mul,
      Complex.ofReal_mul]
  rw [PaperLib.RealFracSobolev.memSobolev_iff_memLp_japaneseBracket_smul_fourier]
  rw [heq]
  have hd := memSobolev_dilateLp two_pi_pos hf
  rw [PaperLib.RealFracSobolev.memSobolev_iff_memLp_japaneseBracket_smul_fourier] at hd
  have hsmul_f :
      (𝓕 ((((2 * π) ^ (3 / 2 : ℝ) : ℝ) : ℂ) • Complex.ofRealCLM.compLp (dilateLp two_pi_pos f)) :
        Lp ℂ 2 (volume : Measure R3)) =
      (((2 * π) ^ (3 / 2 : ℝ) : ℝ) : ℂ) •
        (𝓕 (Complex.ofRealCLM.compLp (dilateLp two_pi_pos f)) : Lp ℂ 2 (volume : Measure R3)) := by
    change (Lp.fourierTransformₗᵢ R3 ℂ) _ = _
    exact map_smul (Lp.fourierTransformₗᵢ R3 ℂ) _ _
  have hae : (fun ξ : R3 ↦ (((1 + ‖ξ‖ ^ 2) ^ (t / 2) : ℝ) : ℂ) •
      (𝓕 ((((2 * π) ^ (3 / 2 : ℝ) : ℝ) : ℂ) • Complex.ofRealCLM.compLp (dilateLp two_pi_pos f)) :
        Lp ℂ 2 (volume : Measure R3)) ξ) =ᵐ[volume]
      fun ξ : R3 ↦ (((2 * π) ^ (3 / 2 : ℝ) : ℝ) : ℂ) • ((((1 + ‖ξ‖ ^ 2) ^ (t / 2) : ℝ) : ℂ) •
        (𝓕 (Complex.ofRealCLM.compLp (dilateLp two_pi_pos f)) :
          Lp ℂ 2 (volume : Measure R3)) ξ) := by
    filter_upwards [Lp.coeFn_smul (((2 * π) ^ (3 / 2 : ℝ) : ℝ) : ℂ)
      (𝓕 (Complex.ofRealCLM.compLp (dilateLp two_pi_pos f)))] with ξ hξ
    rw [hsmul_f, hξ, Pi.smul_apply, smul_comm]
  exact (hd.const_smul (((2 * π) ^ (3 / 2 : ℝ) : ℝ) : ℂ)).ae_eq hae.symm

theorem memSobolev_of_besselRescaleLp {t : ℝ} {f : Lp ℝ 2 (volume : Measure R3)}
    (hf : MemSobolev t 2
      (Lp.toTemperedDistribution (Complex.ofRealCLM.compLp (besselRescaleLp f)))) :
    MemSobolev t 2 (Lp.toTemperedDistribution (Complex.ofRealCLM.compLp f)) := by
  have hun : MemSobolev t 2
      (Lp.toTemperedDistribution
        (Complex.ofRealCLM.compLp (besselUnrescaleLp (besselRescaleLp f)))) := by
    rw [besselUnrescaleLp]
    have heq : Complex.ofRealCLM.compLp
        (((2 * π) ^ (-(3 / 2 : ℝ)) : ℝ) • dilateLp (inv_pos.mpr two_pi_pos) (besselRescaleLp f)) =
        (((2 * π) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) •
          Complex.ofRealCLM.compLp (dilateLp (inv_pos.mpr two_pi_pos) (besselRescaleLp f)) := by
      refine Lp.ext ?_
      filter_upwards [Complex.ofRealCLM.coeFn_compLp
          (((2 * π) ^ (-(3 / 2 : ℝ)) : ℝ) •
            dilateLp (inv_pos.mpr two_pi_pos) (besselRescaleLp f)),
        Lp.coeFn_smul ((2 * π) ^ (-(3 / 2 : ℝ)))
          (dilateLp (inv_pos.mpr two_pi_pos) (besselRescaleLp f)),
        Lp.coeFn_smul (((2 * π) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ)
          (Complex.ofRealCLM.compLp (dilateLp (inv_pos.mpr two_pi_pos) (besselRescaleLp f))),
        Complex.ofRealCLM.coeFn_compLp
          (dilateLp (inv_pos.mpr two_pi_pos) (besselRescaleLp f))] with x h1 h2 h3 h4
      simp only [h1, h2, h3, h4, Complex.ofRealCLM_apply, Pi.smul_apply, smul_eq_mul,
        Complex.ofReal_mul]
    rw [PaperLib.RealFracSobolev.memSobolev_iff_memLp_japaneseBracket_smul_fourier]
    rw [heq]
    have hd := memSobolev_dilateLp (inv_pos.mpr two_pi_pos) hf
    rw [PaperLib.RealFracSobolev.memSobolev_iff_memLp_japaneseBracket_smul_fourier] at hd
    have hsmul_f :
        (𝓕 ((((2 * π) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) •
          Complex.ofRealCLM.compLp (dilateLp (inv_pos.mpr two_pi_pos) (besselRescaleLp f))) :
          Lp ℂ 2 (volume : Measure R3)) =
        (((2 * π) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) •
          (𝓕 (Complex.ofRealCLM.compLp (dilateLp (inv_pos.mpr two_pi_pos) (besselRescaleLp f))) :
            Lp ℂ 2 (volume : Measure R3)) :=
      map_smul (Lp.fourierTransformₗᵢ R3 ℂ) _ _
    have hae : (fun ξ : R3 ↦ (((1 + ‖ξ‖ ^ 2) ^ (t / 2) : ℝ) : ℂ) •
        (𝓕 ((((2 * π) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) •
          Complex.ofRealCLM.compLp (dilateLp (inv_pos.mpr two_pi_pos) (besselRescaleLp f))) :
          Lp ℂ 2 (volume : Measure R3)) ξ) =ᵐ[volume]
        fun ξ : R3 ↦ (((2 * π) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) •
          ((((1 + ‖ξ‖ ^ 2) ^ (t / 2) : ℝ) : ℂ) •
            (𝓕 (Complex.ofRealCLM.compLp (dilateLp (inv_pos.mpr two_pi_pos) (besselRescaleLp f))) :
              Lp ℂ 2 (volume : Measure R3)) ξ) := by
      filter_upwards [Lp.coeFn_smul (((2 * π) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ)
        (𝓕 (Complex.ofRealCLM.compLp (dilateLp (inv_pos.mpr two_pi_pos) (besselRescaleLp f))) :
          Lp ℂ 2 (volume : Measure R3))] with ξ hξ
      rw [hsmul_f, hξ, Pi.smul_apply, smul_comm]
    exact (hd.const_smul (((2 * π) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ)).ae_eq hae.symm
  rwa [besselUnrescaleLp_besselRescaleLp] at hun

/-- Rescaling operator `u ↦ (2π)^{3/2} u(2π ·)` on `Lt2 t`. -/
@[expose, nolint defsWithUnderscore]
def besselRescale {t : ℝ} (u : Lt2 t) : Lt2 t :=
  ⟨besselRescaleLp u.toLp, memSobolev_besselRescaleLp u.mem_sobolev⟩

@[simp]
theorem besselRescale_toLp {t : ℝ} (u : Lt2 t) :
    (besselRescale u).toLp = besselRescaleLp u.toLp := rfl

@[simp]
theorem besselRescale_zero {t : ℝ} : besselRescale (0 : Lt2 t) = 0 := by
  apply PaperLib.RealFracSobolev.ext
  change besselRescaleLp 0 = 0
  simpa using besselRescaleLp_smul 0 0

@[simp]
theorem besselRescale_add {t : ℝ} (u v : Lt2 t) :
    besselRescale (u + v) = besselRescale u + besselRescale v :=
  PaperLib.RealFracSobolev.ext (besselRescaleLp_add u.toLp v.toLp)

@[simp]
theorem besselRescale_neg {t : ℝ} (u : Lt2 t) :
    besselRescale (-u) = -besselRescale u := by
  apply PaperLib.RealFracSobolev.ext
  change besselRescaleLp (-u.toLp) = -besselRescaleLp u.toLp
  rw [← neg_one_smul ℝ u.toLp, besselRescaleLp_smul, neg_one_smul]

@[simp]
theorem besselRescale_sub {t : ℝ} (u v : Lt2 t) :
    besselRescale (u - v) = besselRescale u - besselRescale v := by
  rw [sub_eq_add_neg, besselRescale_add, besselRescale_neg, ← sub_eq_add_neg]

@[simp]
theorem besselRescale_smul {t : ℝ} (c : ℝ) (u : Lt2 t) :
    besselRescale (c • u) = c • besselRescale u :=
  PaperLib.RealFracSobolev.ext (besselRescaleLp_smul c u.toLp)

theorem eq_zero_of_besselRescale_eq_zero {t : ℝ} {u : Lt2 t}
    (hu : besselRescale u = 0) : u = 0 := by
  have hlp : besselRescaleLp u.toLp = 0 := by
    simpa [besselRescale_toLp] using congrArg PaperLib.RealFracSobolev.toLp hu
  have hu0 : u.toLp = 0 := by
    calc u.toLp = besselUnrescaleLp (besselRescaleLp u.toLp) :=
          (besselUnrescaleLp_besselRescaleLp u.toLp).symm
      _ = besselUnrescaleLp 0 := by rw [hlp]
      _ = 0 := by
          have hd0 : dilateLp (inv_pos.mpr two_pi_pos) (0 : Lp ℝ 2 (volume : Measure R3)) = 0 := by
            simpa using
              dilateLp_smul (inv_pos.mpr two_pi_pos) (0 : ℝ) (0 : Lp ℝ 2 (volume : Measure R3))
          rw [besselUnrescaleLp, hd0, smul_zero]
  exact PaperLib.RealFracSobolev.ext hu0

/-- The physical-space Bessel potential inner product
`(f, g)_{L^{t,2}} = ((I - Δ)^{t/2} f, (I - Δ)^{t/2} g)_{L²}` on `Lt2 t`, normalized with
Fourier multiplier `(1 + (2π‖ξ‖)²)^t` matching `(-Δ)^s`'s `(2π‖ξ‖)^{2s}`. -/
@[expose, nolint defsWithUnderscore]
def besselInner {t : ℝ} (u v : Lt2 t) : ℝ :=
  (⟪(besselRescale u).toBessel, (besselRescale v).toBessel⟫_ℂ).re

/-- Definitional formula for `besselInner`. -/
theorem besselInner_def {t : ℝ} (u v : Lt2 t) :
    besselInner u v = (⟪(besselRescale u).toBessel, (besselRescale v).toBessel⟫_ℂ).re := rfl

/-- The physical-space Bessel potential norm `‖u‖_{L^{t,2}(ℝ³)} = ‖(I - Δ)^{t/2} u‖_{L²(ℝ³)}`. -/
@[expose, nolint defsWithUnderscore]
def besselNorm {t : ℝ} (u : Lt2 t) : ℝ :=
  ‖(besselRescale u).toBessel‖

/-- Definitional formula for `besselNorm`. -/
theorem besselNorm_def {t : ℝ} (u : Lt2 t) :
    besselNorm u = ‖(besselRescale u).toBessel‖ := rfl

@[simp]
theorem besselInner_self {t : ℝ} (u : Lt2 t) :
    besselInner u u = besselNorm u ^ 2 := by
  rw [besselInner_def, besselNorm_def, InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ),
    RCLike.re_to_complex]

@[simp]
theorem besselNorm_nonneg {t : ℝ} (u : Lt2 t) : 0 ≤ besselNorm u :=
  norm_nonneg _

@[simp]
theorem besselNorm_zero {t : ℝ} : besselNorm (0 : Lt2 t) = 0 := by
  rw [besselNorm_def, besselRescale_zero, PaperLib.RealFracSobolev.toBessel_zero, norm_zero]

@[simp]
theorem besselNorm_neg {t : ℝ} (u : Lt2 t) : besselNorm (-u) = besselNorm u := by
  rw [besselNorm_def, besselRescale_neg, PaperLib.RealFracSobolev.toBessel_neg, norm_neg,
    besselNorm_def]

@[simp]
theorem besselNorm_smul {t : ℝ} (c : ℝ) (u : Lt2 t) : besselNorm (c • u) = |c| * besselNorm u := by
  rw [besselNorm_def, besselRescale_smul, PaperLib.RealFracSobolev.toBessel_smul, norm_smul,
    Complex.norm_real, Real.norm_eq_abs, besselNorm_def]

theorem besselInner_comm {t : ℝ} (u v : Lt2 t) : besselInner u v = besselInner v u := by
  rw [besselInner_def, besselInner_def, ← inner_conj_symm, Complex.conj_re]

theorem besselInner_add_left {t : ℝ} (u₁ u₂ v : Lt2 t) :
    besselInner (u₁ + u₂) v = besselInner u₁ v + besselInner u₂ v := by
  rw [besselInner_def, besselRescale_add, PaperLib.RealFracSobolev.toBessel_add, inner_add_left,
    Complex.add_re, besselInner_def, besselInner_def]

theorem besselInner_add_right {t : ℝ} (u v₁ v₂ : Lt2 t) :
    besselInner u (v₁ + v₂) = besselInner u v₁ + besselInner u v₂ := by
  rw [besselInner_comm, besselInner_add_left, besselInner_comm u v₁, besselInner_comm u v₂]

theorem besselInner_smul_left {t : ℝ} (c : ℝ) (u v : Lt2 t) :
    besselInner (c • u) v = c * besselInner u v := by
  rw [besselInner_def, besselRescale_smul, PaperLib.RealFracSobolev.toBessel_smul, inner_smul_left,
    Complex.conj_ofReal, Complex.re_ofReal_mul, besselInner_def]

theorem besselInner_smul_right {t : ℝ} (c : ℝ) (u v : Lt2 t) :
    besselInner u (c • v) = c * besselInner u v := by
  rw [besselInner_comm, besselInner_smul_left, besselInner_comm]

theorem besselInner_sub_left {t : ℝ} (u₁ u₂ v : Lt2 t) :
    besselInner (u₁ - u₂) v = besselInner u₁ v - besselInner u₂ v := by
  rw [sub_eq_add_neg, besselInner_add_left, ← neg_one_smul ℝ u₂, besselInner_smul_left]
  ring

theorem besselInner_sub_right {t : ℝ} (u v₁ v₂ : Lt2 t) :
    besselInner u (v₁ - v₂) = besselInner u v₁ - besselInner u v₂ := by
  rw [besselInner_comm, besselInner_sub_left, besselInner_comm u v₁, besselInner_comm u v₂]

theorem abs_besselInner_le {t : ℝ} (u v : Lt2 t) :
    |besselInner u v| ≤ besselNorm u * besselNorm v := by
  rw [besselInner_def, besselNorm_def, besselNorm_def]
  exact (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)

theorem abs_besselNorm_sub_besselNorm_le {t : ℝ} (u v : Lt2 t) :
    |besselNorm u - besselNorm v| ≤ besselNorm (u - v) := by
  rw [besselNorm_def, besselNorm_def, besselNorm_def, besselRescale_sub,
    PaperLib.RealFracSobolev.toBessel_sub]
  exact abs_norm_sub_norm_le _ _

private lemma fourier_besselRescale_ae {t : ℝ} (u : Lt2 t) :
    (besselRescale u).fourierLp =ᵐ[volume]
      fun η : R3 ↦ (((2 * π) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) • u.fourierLp ((2 * π)⁻¹ • η) := by
  have h1 : (besselRescale u).fourierLp =
      (((2 * π) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) • dilateLp (inv_pos.mpr two_pi_pos) u.fourierLp := by
    rw [PaperLib.RealFracSobolev.fourierLp_def, besselRescale_toLp, besselRescaleLp]
    have hcomp : Complex.ofRealCLM.compLp
        (((2 * π) ^ (3 / 2 : ℝ) : ℝ) • dilateLp two_pi_pos u.toLp) =
        (((2 * π) ^ (3 / 2 : ℝ) : ℝ) : ℂ) •
          Complex.ofRealCLM.compLp (dilateLp two_pi_pos u.toLp) := by
      refine Lp.ext ?_
      filter_upwards [Complex.ofRealCLM.coeFn_compLp
          (((2 * π) ^ (3 / 2 : ℝ) : ℝ) • dilateLp two_pi_pos u.toLp),
        Lp.coeFn_smul ((2 * π) ^ (3 / 2 : ℝ)) (dilateLp two_pi_pos u.toLp),
        Lp.coeFn_smul (((2 * π) ^ (3 / 2 : ℝ) : ℝ) : ℂ)
          (Complex.ofRealCLM.compLp (dilateLp two_pi_pos u.toLp)),
        Complex.ofRealCLM.coeFn_compLp (dilateLp two_pi_pos u.toLp)] with x a1 a2 a3 a4
      simp only [a1, a2, a3, a4, Complex.ofRealCLM_apply, Pi.smul_apply, smul_eq_mul,
        Complex.ofReal_mul]
    rw [hcomp]
    change (Lp.fourierTransformₗᵢ R3 ℂ) _ = _
    rw [map_smul (Lp.fourierTransformₗᵢ R3 ℂ), ofReal_compLp_dilateLp two_pi_pos u.toLp]
    change (((2 * π) ^ (3 / 2 : ℝ) : ℝ) : ℂ) •
      𝓕 (dilateLp two_pi_pos (Complex.ofRealCLM.compLp u.toLp)) = _
    rw [fourier_dilateLp two_pi_pos, smul_smul, ← PaperLib.RealFracSobolev.fourierLp_def,
      ← Complex.ofReal_mul, ← Real.rpow_add two_pi_pos]
    norm_num
  filter_upwards [Lp.coeFn_smul (((2 * π) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ)
      (dilateLp (inv_pos.mpr two_pi_pos) u.fourierLp),
    coeFn_dilateLp (inv_pos.mpr two_pi_pos) u.fourierLp] with η a1 a2
  rw [h1, a1, Pi.smul_apply, a2]

/-- Fourier-integral representation of `besselInner`:
`besselInner u v = ∫ (1 + (2π‖ξ‖)²)^t Re ⟪u.fourierLp ξ, v.fourierLp ξ⟫_ℂ dξ`,
matching `fracDirichletForm u v = ∫ (2π‖ξ‖)^{2s} ...` in physical-space normalization. -/
theorem besselInner_eq_integral {t : ℝ} (u v : Lt2 t) :
    besselInner u v =
      ∫ ξ : R3, (1 + (2 * π * ‖ξ‖) ^ 2) ^ t * (⟪u.fourierLp ξ, v.fourierLp ξ⟫_ℂ).re := by
  rw [besselInner_def]
  change (⟪(besselRescale u).toBessel.toLp, (besselRescale v).toBessel.toLp⟫_ℂ).re = _
  rw [← Lp.inner_fourier_eq, L2.inner_def]
  change Complex.reCLM (∫ η : R3,
    ⟪(𝓕 (besselRescale u).toBessel.toLp : Lp ℂ 2 volume) η,
      (𝓕 (besselRescale v).toBessel.toLp : Lp ℂ 2 volume) η⟫_ℂ) = _
  rw [← Complex.reCLM.integral_comp_comm (L2.integrable_inner _ _)]
  have hint_eta :
      (∫ η : R3, Complex.reCLM
        ⟪(𝓕 (besselRescale u).toBessel.toLp : Lp ℂ 2 volume) η,
          (𝓕 (besselRescale v).toBessel.toLp : Lp ℂ 2 volume) η⟫_ℂ) =
      ∫ η : R3, (2 * π) ^ (-3 : ℝ) * ((1 + ‖η‖ ^ 2) ^ t *
        (⟪u.fourierLp ((2 * π)⁻¹ • η), v.fourierLp ((2 * π)⁻¹ • η)⟫_ℂ).re) := by
    refine integral_congr_ae ?_
    filter_upwards [PaperLib.RealFracSobolev.fourier_toBessel_toLp_ae (besselRescale u),
      PaperLib.RealFracSobolev.fourier_toBessel_toLp_ae (besselRescale v),
      fourier_besselRescale_ae u, fourier_besselRescale_ae v] with η h1 h2 h3 h4
    rw [h1, h2, h3, h4]
    simp only [Complex.reCLM_apply, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal, Complex.re_ofReal_mul]
    have hpow_t : (1 + ‖η‖ ^ 2) ^ (t / 2) * (1 + ‖η‖ ^ 2) ^ (t / 2) = (1 + ‖η‖ ^ 2) ^ t := by
      rw [← Real.rpow_add (by positivity), add_halves]
    have hpow_pi : (2 * π) ^ (-(3 / 2 : ℝ)) * (2 * π) ^ (-(3 / 2 : ℝ)) = (2 * π) ^ (-3 : ℝ) := by
      rw [← Real.rpow_add two_pi_pos]; norm_num
    have hrearr :
        (1 + ‖η‖ ^ 2) ^ (t / 2) * ((2 * π) ^ (-(3 / 2 : ℝ)) * ((1 + ‖η‖ ^ 2) ^ (t / 2) *
          ((2 * π) ^ (-(3 / 2 : ℝ)) *
            (⟪u.fourierLp ((2 * π)⁻¹ • η), v.fourierLp ((2 * π)⁻¹ • η)⟫_ℂ).re))) =
        ((2 * π) ^ (-(3 / 2 : ℝ)) * (2 * π) ^ (-(3 / 2 : ℝ))) *
          (((1 + ‖η‖ ^ 2) ^ (t / 2) * (1 + ‖η‖ ^ 2) ^ (t / 2)) *
            (⟪u.fourierLp ((2 * π)⁻¹ • η), v.fourierLp ((2 * π)⁻¹ • η)⟫_ℂ).re) := by ring
    rw [hrearr, hpow_t, hpow_pi]
  rw [hint_eta, integral_const_mul]
  have hsub :
      (∫ η : R3, (1 + ‖(2 * π) • ((2 * π)⁻¹ • η)‖ ^ 2) ^ t *
        (⟪u.fourierLp ((2 * π)⁻¹ • η), v.fourierLp ((2 * π)⁻¹ • η)⟫_ℂ).re) =
      (2 * π) ^ 3 * ∫ ξ : R3, (1 + (2 * π * ‖ξ‖) ^ 2) ^ t *
        (⟪u.fourierLp ξ, v.fourierLp ξ⟫_ℂ).re := by
    have hcomp := Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure R3))
      (fun ξ : R3 ↦ (1 + (2 * π * ‖ξ‖) ^ 2) ^ t * (⟪u.fourierLp ξ, v.fourierLp ξ⟫_ℂ).re)
      (2 * π)⁻¹ (hR := (inv_pos.mpr two_pi_pos).le)
    have hnorm : ∀ η : R3, ‖(2 * π) • ((2 * π)⁻¹ • η)‖ = 2 * π * ‖(2 * π)⁻¹ • η‖ := fun η ↦ by
      rw [smul_smul, mul_inv_cancel₀ two_pi_pos.ne', one_smul, norm_smul,
        Real.norm_of_nonneg (inv_pos.mpr two_pi_pos).le, ← mul_assoc,
        mul_inv_cancel₀ two_pi_pos.ne', one_mul]
    simp_rw [hnorm]
    rw [hcomp, finrank_R3, inv_pow, inv_inv, smul_eq_mul]
  have heq_in :
      (∫ η : R3, (1 + ‖η‖ ^ 2) ^ t *
        (⟪u.fourierLp ((2 * π)⁻¹ • η), v.fourierLp ((2 * π)⁻¹ • η)⟫_ℂ).re) =
      ∫ η : R3, (1 + ‖(2 * π) • ((2 * π)⁻¹ • η)‖ ^ 2) ^ t *
        (⟪u.fourierLp ((2 * π)⁻¹ • η), v.fourierLp ((2 * π)⁻¹ • η)⟫_ℂ).re := by
    refine integral_congr_ae (.of_forall fun η ↦ ?_)
    dsimp only
    rw [smul_smul, mul_inv_cancel₀ two_pi_pos.ne', one_smul]
  rw [heq_in, hsub, ← mul_assoc, show (2 * π) ^ (-3 : ℝ) * (2 * π) ^ (3 : ℕ) = 1 by
    rw [← Real.rpow_natCast (2 * π) 3, ← Real.rpow_add two_pi_pos]; norm_num, one_mul]

/-- Fourier-integral representation of `besselNorm u ^ 2`. -/
theorem besselNorm_sq_eq_integral {t : ℝ} (u : Lt2 t) :
    besselNorm u ^ 2 = ∫ ξ : R3, (1 + (2 * π * ‖ξ‖) ^ 2) ^ t * ‖u.fourierLp ξ‖ ^ 2 := by
  rw [← besselInner_self, besselInner_eq_integral]
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  dsimp only
  congr 1
  rw [← RCLike.re_to_complex, ← InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)]

private lemma integrable_jb_phys_mul_fourierLp_sq {t : ℝ} (u : Lt2 t) :
    Integrable (fun ξ : R3 ↦ (1 + (2 * π * ‖ξ‖) ^ 2) ^ t * ‖u.fourierLp ξ‖ ^ 2) volume := by
  have hint : Integrable (fun ξ : R3 ↦ ‖(𝓕 (besselRescale u).toBessel.toLp : Lp ℂ 2 volume) ξ‖ ^ 2)
      volume := by
    simpa [Complex.reCLM_apply, ← Complex.ofReal_pow, Complex.ofReal_re] using
      Complex.reCLM.integrable_comp
        (L2.integrable_inner (𝓕 (besselRescale u).toBessel.toLp : Lp ℂ 2 volume)
          (𝓕 (besselRescale u).toBessel.toLp : Lp ℂ 2 volume))
  have hcomp_int : Integrable (fun η : R3 ↦ (1 + ‖η‖ ^ 2) ^ t *
      ‖u.fourierLp ((2 * π)⁻¹ • η)‖ ^ 2) volume := by
    have hae : (fun η : R3 ↦ ‖(𝓕 (besselRescale u).toBessel.toLp : Lp ℂ 2 volume) η‖ ^ 2) =ᵐ[volume]
        fun η : R3 ↦ (2 * π) ^ (-3 : ℝ) *
          ((1 + ‖η‖ ^ 2) ^ t * ‖u.fourierLp ((2 * π)⁻¹ • η)‖ ^ 2) := by
      filter_upwards [PaperLib.RealFracSobolev.fourier_toBessel_toLp_ae (besselRescale u),
        fourier_besselRescale_ae u] with η h1 h2
      rw [h1, h2, norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (by positivity),
        Real.norm_of_nonneg (Real.rpow_pos_of_pos two_pi_pos _).le]
      have hpow_t : ((1 + ‖η‖ ^ 2) ^ (t / 2)) ^ 2 = (1 + ‖η‖ ^ 2) ^ t := by
        rw [← Real.rpow_natCast ((1 + ‖η‖ ^ 2) ^ (t / 2)) 2, ← Real.rpow_mul (by positivity)]
        ring_nf
      have hpow_pi : ((2 * π) ^ (-(3 / 2 : ℝ))) ^ 2 = (2 * π) ^ (-3 : ℝ) := by
        rw [← Real.rpow_natCast ((2 * π) ^ (-(3 / 2 : ℝ))) 2, ← Real.rpow_mul two_pi_pos.le]
        norm_num
      rw [mul_pow, mul_pow, hpow_t, hpow_pi]
      ring
    have hmul := (hint.congr hae).const_mul ((2 * π) ^ (3 : ℝ))
    refine hmul.congr (.of_forall fun η ↦ ?_)
    dsimp only
    rw [← mul_assoc, ← Real.rpow_add two_pi_pos, add_neg_cancel, Real.rpow_zero, one_mul]
  have hcomp := (integrable_comp_smul_iff (μ := (volume : Measure R3)) (f := fun ξ : R3 ↦
    (1 + (2 * π * ‖ξ‖) ^ 2) ^ t * ‖u.fourierLp ξ‖ ^ 2) (inv_pos.mpr two_pi_pos).ne').mp
  refine hcomp (hcomp_int.congr (.of_forall fun η ↦ ?_))
  dsimp only
  have hnorm : 2 * π * ‖(2 * π)⁻¹ • η‖ = ‖η‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr two_pi_pos).le, ← mul_assoc,
      mul_inv_cancel₀ two_pi_pos.ne', one_mul]
  rw [hnorm]

private lemma integrable_rpow_mul_fourierLp_sq {t : ℝ} (ht : 0 ≤ t) (u : Lt2 t) :
    Integrable (fun ξ : R3 ↦ (2 * π * ‖ξ‖) ^ (2 * t) * ‖u.fourierLp ξ‖ ^ 2) volume := by
  have hint : Integrable (fun ξ : R3 ↦ ‖u.weightedFourier ξ‖ ^ 2) volume := by
    simpa [Complex.reCLM_apply, ← Complex.ofReal_pow, Complex.ofReal_re] using
      Complex.reCLM.integrable_comp (L2.integrable_inner u.weightedFourier u.weightedFourier)
  refine hint.congr ?_
  filter_upwards [PaperLib.RealFracSobolev.weightedFourier_ae ht u] with ξ hξ
  rw [hξ, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow,
    ← Real.rpow_natCast ((2 * π * ‖ξ‖) ^ t) 2, ← Real.rpow_mul (by positivity)]
  ring_nf

private lemma integrable_fourierLp_sq {t : ℝ} (u : Lt2 t) :
    Integrable (fun ξ : R3 ↦ ‖u.fourierLp ξ‖ ^ 2) volume := by
  simpa [Complex.reCLM_apply, ← Complex.ofReal_pow, Complex.ofReal_re] using
    Complex.reCLM.integrable_comp (L2.integrable_inner u.fourierLp u.fourierLp)

private lemma jb_phys_sq_le_two_rpow_mul {t x : ℝ} (ht : 0 ≤ t) (hx : 0 ≤ x) :
    (1 + x ^ 2) ^ t ≤ 2 ^ t * (x ^ (2 * t) + 1) := by
  rcases le_total x 1 with hx1 | hx1
  · have h1 : 1 + x ^ 2 ≤ 2 := by nlinarith [sq_nonneg x]
    have hp := Real.rpow_le_rpow (by positivity) h1 ht
    calc (1 + x ^ 2) ^ t ≤ 2 ^ t := hp
      _ = 2 ^ t * (0 + 1) := by ring
      _ ≤ 2 ^ t * (x ^ (2 * t) + 1) := by gcongr; positivity
  · have h1 : 1 + x ^ 2 ≤ 2 * x ^ 2 := by nlinarith [sq_nonneg x]
    have hp := Real.rpow_le_rpow (by positivity) h1 ht
    have hxp : (x ^ 2) ^ t = x ^ (2 * t) := by
      rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx, Nat.cast_ofNat]
    rw [Real.mul_rpow two_pos.le (sq_nonneg x), hxp] at hp
    calc (1 + x ^ 2) ^ t ≤ 2 ^ t * x ^ (2 * t) := hp
      _ ≤ 2 ^ t * (x ^ (2 * t) + 1) := by gcongr; linarith

/-- Upper comparison `besselNorm u ≤ 2 ^ (t / 2) * ‖u‖` for `0 ≤ t`. -/
theorem besselNorm_le_two_rpow_mul_norm {t : ℝ} (ht : 0 ≤ t) (u : Lt2 t) :
    besselNorm u ≤ 2 ^ (t / 2) * ‖u‖ := by
  have hint_sum : Integrable
      (fun ξ : R3 ↦ ((2 * π * ‖ξ‖) ^ (2 * t) + 1) * ‖u.fourierLp ξ‖ ^ 2) volume := by
    have hadd := (integrable_rpow_mul_fourierLp_sq ht u).add (integrable_fourierLp_sq u)
    refine hadd.congr (.of_forall fun ξ ↦ ?_)
    dsimp only [Pi.add_apply]; ring
  have hnorm_sq : ‖u‖ ^ 2 =
      ∫ ξ : R3, ((2 * π * ‖ξ‖) ^ (2 * t) + 1) * ‖u.fourierLp ξ‖ ^ 2 := by
    rw [PaperLib.RealFracSobolev.norm_sq_eq, PaperLib.RealFracSobolev.fracSeminormSq_eq_integral ht,
      ← PaperLib.RealFracSobolev.norm_fourierLp,
      InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), RCLike.re_to_complex, L2.inner_def]
    change _ + Complex.reCLM (∫ ξ : R3, ⟪u.fourierLp ξ, u.fourierLp ξ⟫_ℂ) = _
    rw [← Complex.reCLM.integral_comp_comm (L2.integrable_inner _ _)]
    have hflp : (∫ ξ : R3, Complex.reCLM ⟪u.fourierLp ξ, u.fourierLp ξ⟫_ℂ) =
        ∫ ξ : R3, ‖u.fourierLp ξ‖ ^ 2 := by
      refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
      simp [Complex.reCLM_apply, ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [hflp, ← integral_add (integrable_rpow_mul_fourierLp_sq ht u) (integrable_fourierLp_sq u)]
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    ring
  have hsq : besselNorm u ^ 2 ≤ (2 ^ (t / 2) * ‖u‖) ^ 2 := by
    have h2 : (2 ^ (t / 2) * ‖u‖) ^ 2 = 2 ^ t * ‖u‖ ^ 2 := by
      rw [mul_pow, ← Real.rpow_natCast (2 ^ (t / 2)) 2, ← Real.rpow_mul two_pos.le]
      ring_nf
    rw [h2, besselNorm_sq_eq_integral, hnorm_sq, ← integral_const_mul]
    refine integral_mono (integrable_jb_phys_mul_fourierLp_sq u) (hint_sum.const_mul (2 ^ t))
      fun ξ ↦ ?_
    have hpt := jb_phys_sq_le_two_rpow_mul ht (by positivity : 0 ≤ 2 * π * ‖ξ‖)
    calc (1 + (2 * π * ‖ξ‖) ^ 2) ^ t * ‖u.fourierLp ξ‖ ^ 2
        ≤ (2 ^ t * ((2 * π * ‖ξ‖) ^ (2 * t) + 1)) * ‖u.fourierLp ξ‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hpt (sq_nonneg _)
      _ = 2 ^ t * (((2 * π * ‖ξ‖) ^ (2 * t) + 1) * ‖u.fourierLp ξ‖ ^ 2) := by ring
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq

/-- Lower comparison `‖u‖ ≤ √2 * besselNorm u` for `0 ≤ t`. -/
theorem norm_le_sqrt_two_mul_besselNorm {t : ℝ} (ht : 0 ≤ t) (u : Lt2 t) :
    ‖u‖ ≤ Real.sqrt 2 * besselNorm u := by
  have hsq : ‖u‖ ^ 2 ≤ (Real.sqrt 2 * besselNorm u) ^ 2 := by
    have hfrac : u.fracSeminormSq ≤ besselNorm u ^ 2 := by
      rw [PaperLib.RealFracSobolev.fracSeminormSq_eq_integral ht, besselNorm_sq_eq_integral]
      refine integral_mono (integrable_rpow_mul_fourierLp_sq ht u)
        (integrable_jb_phys_mul_fourierLp_sq u) fun ξ ↦ ?_
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rw [Real.rpow_mul (by positivity), Real.rpow_two]
      exact Real.rpow_le_rpow (sq_nonneg _) (le_add_of_nonneg_left zero_le_one) ht
    have hlp : ‖u.toLp‖ ^ 2 ≤ besselNorm u ^ 2 := by
      rw [← PaperLib.RealFracSobolev.norm_fourierLp,
        InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), RCLike.re_to_complex, L2.inner_def]
      change Complex.reCLM (∫ ξ : R3, ⟪u.fourierLp ξ, u.fourierLp ξ⟫_ℂ) ≤ _
      rw [← Complex.reCLM.integral_comp_comm (L2.integrable_inner _ _)]
      have hflp : (∫ ξ : R3, Complex.reCLM ⟪u.fourierLp ξ, u.fourierLp ξ⟫_ℂ) =
          ∫ ξ : R3, ‖u.fourierLp ξ‖ ^ 2 := by
        refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
        simp [Complex.reCLM_apply, ← Complex.ofReal_pow, Complex.ofReal_re]
      rw [hflp, besselNorm_sq_eq_integral]
      refine integral_mono (integrable_fourierLp_sq u) (integrable_jb_phys_mul_fourierLp_sq u)
        fun ξ ↦ ?_
      have h1 : (1 : ℝ) ≤ (1 + (2 * π * ‖ξ‖) ^ 2) ^ t :=
        Real.one_le_rpow (by linarith [sq_nonneg (2 * π * ‖ξ‖)]) ht
      nlinarith [sq_nonneg ‖u.fourierLp ξ‖]
    rw [mul_pow, Real.sq_sqrt zero_le_two, PaperLib.RealFracSobolev.norm_sq_eq]
    linarith
  exact le_of_pow_le_pow_left₀ two_ne_zero
    (mul_nonneg (Real.sqrt_nonneg _) (besselNorm_nonneg u)) hsq

/-! ### Critical Sobolev Exponent and Hölder Exponents -/

/-- The critical fractional Sobolev exponent `2^*_s = 6 / (3 - 2s)` in `ℝ³`. -/
@[expose, nolint defsWithUnderscore]
def critExp (s : ℝ) : ℝ :=
  PaperLib.RealFracSobolev.critExp R3 s

/-- Unfolding lemma for `critExp` in terms of `PaperLib.RealFracSobolev.critExp`. -/
theorem critExp_eq (s : ℝ) :
    critExp s = PaperLib.RealFracSobolev.critExp R3 s := rfl

/-- Definitional formula for `critExp`. -/
theorem critExp_def (s : ℝ) :
    critExp s = 6 / (3 - 2 * s) := by
  rw [critExp, PaperLib.RealFracSobolev.critExp_def, finrank_euclideanSpace_fin]
  norm_num

/-- For `3/4 < s < 1`, `4 < 2^*_s`. -/
theorem four_lt_critExp {s : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1) : 4 < critExp s := by
  rw [critExp_def, lt_div_iff₀ (by linarith)]
  linarith

/-- For `3/4 < s < 1`, `2^*_s < 6`. -/
theorem critExp_lt_six {s : ℝ} (hs₁ : s < 1) : critExp s < 6 := by
  rw [critExp_def, div_lt_iff₀ (by linarith)]
  linarith

/-- For `3/4 < s < 1`, `2 < 2^*_s`. -/
theorem two_lt_critExp {s : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1) : 2 < critExp s :=
  by linarith [four_lt_critExp hs₀ hs₁]

/-- The integrability exponent `3 / (4s - 3)` for the coupling weight `K` in `(H₂)`. -/
@[expose, nolint defsWithUnderscore]
def weightExp (s : ℝ) : ℝ :=
  3 / (4 * s - 3)

/-- Definitional formula for `weightExp`. -/
theorem weightExp_def (s : ℝ) : weightExp s = 3 / (4 * s - 3) := rfl

/-- For `3/4 < s < 1`, `3 < weightExp s`. -/
theorem three_lt_weightExp {s : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1) : 3 < weightExp s := by
  rw [weightExp_def, lt_div_iff₀ (by linarith)]
  linarith

/-- Hölder exponent identity `(weightExp s)⁻¹ + 4 * (critExp s)⁻¹ = 1` used in the nonlocal
coupling estimates. -/
theorem inv_weightExp_add_four_inv_critExp (s : ℝ) :
    (weightExp s)⁻¹ + 4 * (critExp s)⁻¹ = 1 := by
  rw [weightExp_def, critExp_def, inv_div, inv_div]
  have h1 : (3 : ℝ) ≠ 0 := by norm_num
  have h2 : (6 : ℝ) ≠ 0 := by norm_num
  field_simp
  ring

/-- The integrability exponent `q₀ = 6 / (6 - q(3 - 2s))` for the nonlinearity weight `g` in
`(H₃)`–`(H₅)`. -/
@[expose, nolint defsWithUnderscore]
def nonlinExp (s q : ℝ) : ℝ :=
  6 / (6 - q * (3 - 2 * s))

/-- Definitional formula for `nonlinExp`. -/
theorem nonlinExp_def (s q : ℝ) : nonlinExp s q = 6 / (6 - q * (3 - 2 * s)) := rfl

/-- For `3/4 < s < 1` and `1 < q < 2^*_s`, `1 < nonlinExp s q`. -/
theorem one_lt_nonlinExp {s q : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1)
    (hq₁ : 1 < q) (hqs : q < critExp s) : 1 < nonlinExp s q := by
  have h32s : 0 < 3 - 2 * s := by linarith
  have hq_bound : q * (3 - 2 * s) < 6 := (lt_div_iff₀ h32s).mp (critExp_def s ▸ hqs)
  rw [nonlinExp_def, lt_div_iff₀ (by linarith)]
  nlinarith

/-- Hölder exponent identity `(nonlinExp s q)⁻¹ + q * (critExp s)⁻¹ = 1` for `∫ g |u|^q`. -/
theorem inv_nonlinExp_add_mul_inv_critExp (s q : ℝ) :
    (nonlinExp s q)⁻¹ + q * (critExp s)⁻¹ = 1 := by
  rw [nonlinExp_def, critExp_def, inv_div, inv_div]
  have h6 : (6 : ℝ) ≠ 0 := by norm_num
  field_simp
  ring

/-! ### Standing Assumptions `(H₁)`–`(H₅)` -/

/-- Continuity and boundedness part `V ∈ C⁰(ℝ³) ∩ L^∞(ℝ³)` of assumption `(H₁)`. -/
@[expose, nolint defsWithUnderscore]
def HasPotentialBounds (V : R3 → ℝ) : Prop :=
  Continuous V ∧ MemLp V ⊤ volume

/-- Definitional unfolding of `HasPotentialBounds`. -/
theorem hasPotentialBounds_def (V : R3 → ℝ) :
    HasPotentialBounds V ↔ Continuous V ∧ MemLp V ⊤ volume := Iff.rfl

/-- Assumption `(H₂)`: `K ∈ L^{3/(4s-3)}(ℝ³) ∩ L^∞(ℝ³)` and `K(x) > 0` a.e. on `ℝ³`. -/
@[expose, nolint defsWithUnderscore]
def HasCouplingWeight (s : ℝ) (K : R3 → ℝ) : Prop :=
  MemLp K (ENNReal.ofReal (weightExp s)) volume ∧ MemLp K ⊤ volume ∧ ∀ᵐ x ∂volume, 0 < K x

/-- Definitional unfolding of `HasCouplingWeight`. -/
theorem hasCouplingWeight_def (s : ℝ) (K : R3 → ℝ) :
    HasCouplingWeight s K ↔
      MemLp K (ENNReal.ofReal (weightExp s)) volume ∧ MemLp K ⊤ volume ∧
        ∀ᵐ x ∂volume, 0 < K x := Iff.rfl

/-- Assumption `(H₃)`: `g ∈ L^{q₀}(ℝ³)` with `q₀ = 6 / (6 - q(3 - 2s))` and `1 < q < 4/3`. -/
@[expose, nolint defsWithUnderscore]
def HasSublinearNonlinearity (s q : ℝ) (g : R3 → ℝ) : Prop :=
  1 < q ∧ q < 4 / 3 ∧ MemLp g (ENNReal.ofReal (nonlinExp s q)) volume

/-- Definitional unfolding of `HasSublinearNonlinearity`. -/
theorem hasSublinearNonlinearity_def (s q : ℝ) (g : R3 → ℝ) :
    HasSublinearNonlinearity s q g ↔
      1 < q ∧ q < 4 / 3 ∧ MemLp g (ENNReal.ofReal (nonlinExp s q)) volume := Iff.rfl

/-- Assumption `(H₄)`: `g ∈ L^{q₀}(ℝ³)` with `g(x) < 0` a.e. on `ℝ³`, `q₀ = 6 / (6 - q(3 - 2s))`,
and `4/3 ≤ q < 2`. -/
@[expose, nolint defsWithUnderscore]
def HasSubquadraticNegNonlinearity (s q : ℝ) (g : R3 → ℝ) : Prop :=
  4 / 3 ≤ q ∧ q < 2 ∧ MemLp g (ENNReal.ofReal (nonlinExp s q)) volume ∧ ∀ᵐ x ∂volume, g x < 0

/-- Definitional unfolding of `HasSubquadraticNegNonlinearity`. -/
theorem hasSubquadraticNegNonlinearity_def (s q : ℝ) (g : R3 → ℝ) :
    HasSubquadraticNegNonlinearity s q g ↔
      4 / 3 ≤ q ∧ q < 2 ∧ MemLp g (ENNReal.ofReal (nonlinExp s q)) volume ∧
        ∀ᵐ x ∂volume, g x < 0 := Iff.rfl

/-- Assumption `(H₅)`: `g ∈ L^{q₀}(ℝ³)` with `g(x) > 0` a.e. on `ℝ³`, `q₀ = 6 / (6 - q(3 - 2s))`,
and `2 < q < 2^*_s`. -/
@[expose, nolint defsWithUnderscore]
def HasSuperquadraticPosNonlinearity (s q : ℝ) (g : R3 → ℝ) : Prop :=
  2 < q ∧ q < critExp s ∧ MemLp g (ENNReal.ofReal (nonlinExp s q)) volume ∧
    ∀ᵐ x ∂volume, 0 < g x

/-- Definitional unfolding of `HasSuperquadraticPosNonlinearity`. -/
theorem hasSuperquadraticPosNonlinearity_def (s q : ℝ) (g : R3 → ℝ) :
    HasSuperquadraticPosNonlinearity s q g ↔
      2 < q ∧ q < critExp s ∧ MemLp g (ENNReal.ofReal (nonlinExp s q)) volume ∧
        ∀ᵐ x ∂volume, 0 < g x := Iff.rfl

/-- Disjunction of the three nonlinearity hypotheses `(H₃)`, `(H₄)`, or `(H₅)`. -/
@[expose, nolint defsWithUnderscore]
def HasNonlinearityAssumption (s q : ℝ) (g : R3 → ℝ) : Prop :=
  HasSublinearNonlinearity s q g ∨ HasSubquadraticNegNonlinearity s q g ∨
    HasSuperquadraticPosNonlinearity s q g

/-- Definitional unfolding of `HasNonlinearityAssumption`. -/
theorem hasNonlinearityAssumption_def (s q : ℝ) (g : R3 → ℝ) :
    HasNonlinearityAssumption s q g ↔
      HasSublinearNonlinearity s q g ∨ HasSubquadraticNegNonlinearity s q g ∨
        HasSuperquadraticPosNonlinearity s q g := Iff.rfl

end Papers.arxiv_2402_12006
