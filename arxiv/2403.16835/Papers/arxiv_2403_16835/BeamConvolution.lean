module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Clemens Kirisits, Noemi Naujoks, and Otmar
Scherzer, "Diffraction Tomography for a Generalized Incident Field", arXiv:2403.16835 (v1),
https://arxiv.org/abs/2403.16835. Original paper copyright (c) 2024 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2403_16835/README.md.
-/

public import PaperLib.Analysis.IntegralEquation.Compact
public import Mathlib.Analysis.Fourier.AddCircle
public import Papers.arxiv_2403_16835.SingularSystem
public import TauCeti.MeasureTheory.Function.Lp.Star

import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv

/-!
# Periodic Beam-Convolution Operator, Fourier Singular System, and Truncated SVD

Formalizes Section 3.1 of Kirisits, Naujoks, and Scherzer, *Diffraction
Tomography for a Generalized Incident Field* (`arXiv:2403.16835v1`): normalized $L^2([-\pi, \pi])$
with inner product $\langle g, h \rangle = (2\pi)^{-1} \int_{-\pi}^{\pi} g(\varphi)
\overline{h(\varphi)}\,d\varphi$ and Fourier modes $e_n(\varphi) = e^{-i n \varphi}$, the compact
periodic beam-convolution operator $\mathcal{A}$ and adjoint $\mathcal{A}^*$, the Fourier expansion
of $a$, the singular system and diagonalization of $\mathcal{A}$, the Picard criterion and Fourier
pseudoinverse $\mathcal{A}^\dagger m$, noiseless recovery, and $L^2$-convergent $C^\infty$ TSVD
regularization $\mathcal{A}^\dagger_N m$ with noiseless norm contraction.

## Main declarations

* `Papers.arxiv_2403_16835.normalizedAngleMeasure`, `Papers.arxiv_2403_16835.angleInner`,
  `Papers.arxiv_2403_16835.periodicAngleEquiv`, `Papers.arxiv_2403_16835.fourierModeFun`,
  `Papers.arxiv_2403_16835.fourierModeBasis`, `Papers.arxiv_2403_16835.conjAngleLp`.
* `Papers.arxiv_2403_16835.beamConvKernel`, `Papers.arxiv_2403_16835.beamConvOp`,
  `Papers.arxiv_2403_16835.beamFourierCoeff`, `Papers.arxiv_2403_16835.hasSum_beamFourierCoeff`,
  `Papers.arxiv_2403_16835.hasSum_beamConvOp`,
  `Papers.arxiv_2403_16835.isSingularSystem_beamConvOp`,
  `Papers.arxiv_2403_16835.isSingularSystem_beamConvOp_of_forall_ne_zero`.
* `Papers.arxiv_2403_16835.PicardCondition`, `Papers.arxiv_2403_16835.beamPseudoinverse`,
  `Papers.arxiv_2403_16835.isBestApproxSolution_beamPseudoinverse`,
  `Papers.arxiv_2403_16835.isBestApproxSolution_beamPseudoinverse_of_forall_ne_zero`,
  `Papers.arxiv_2403_16835.beamPseudoinverse_beamConvOp`, `Papers.arxiv_2403_16835.beamTsvd`,
  `Papers.arxiv_2403_16835.beamTsvdFun`, `Papers.arxiv_2403_16835.norm_beamTsvd_beamConvOp_le`,
  `Papers.arxiv_2403_16835.tendsto_beamTsvd_beamPseudoinverse`,
  `Papers.arxiv_2403_16835.beamTsvd_beamConvOp`, `Papers.arxiv_2403_16835.contDiff_beamTsvdFun`.

## Source correspondence

* `arXiv:2403.16835v1`, Section 3.1:
  * `\label{eq:Ka}` (`inversion.tex:18-28`): `beamConvKernel`, `beamConvOp`,
    `isCompactOperator_beamConvOp`, `beamConvOp_ae_eq_intervalIntegral`,
    `beamConvOp_ae_eq_intervalIntegral_of_ae_periodic`, `exists_beamConvOp_adjoint_ne_self`.
  * Inner product, $\mathcal{A}^*$, and modes $e_n$ (`inversion.tex:37-51`):
    `normalizedAngleMeasure`, `angleInner`, `angleInner_eq_intervalIntegral`,
    `adjoint_beamConvOp_ae_eq_intervalIntegral`, `fourierModeFun`, `fourierModeBasis`,
    `conjAngleLp`.
  * `\label{lem:sing_sys}`, `\label{eq:diag}` (`inversion.tex:52-92`): `beamFourierCoeff`,
    `beamFourierCoeff_eq_intervalIntegral`, `hasSum_beamFourierCoeff`,
    `beamConvOp_fourierModeBasis`, `adjoint_beamConvOp_fourierModeBasis`,
    `adjoint_comp_beamConvOp_fourierModeBasis`, `norm_beamConvOp_fourierModeBasis`,
    `angleInner_beamConvOp_fourierModeBasis`, `hasSum_beamConvOp`, `isSingularSystem_beamConvOp`,
    `isSingularSystem_beamConvOp_of_forall_ne_zero`.
  * `\label{thm:invert_int}`,
    `\label{eq:tuncsvd}` (`inversion.tex:93-112`): `PicardCondition`, `beamPseudoinverse`,
    `exists_isLeastSquaresSolution_beamConvOp_iff`, `hasSum_beamPseudoinverse`,
    `isBestApproxSolution_beamPseudoinverse`, `hasSum_beamPseudoinverse_of_forall_ne_zero`,
    `isBestApproxSolution_beamPseudoinverse_of_forall_ne_zero`, `beamPseudoinverse_beamConvOp`,
    `beamTsvd`, `beamTsvd_eq_sum_Icc`, `norm_beamTsvd_beamConvOp_le`,
    `tendsto_beamTsvd_beamPseudoinverse`, `beamTsvd_beamConvOp`, `beamTsvdFun`, `coeFn_beamTsvd`,
    `contDiff_beamTsvdFun`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter MeasureTheory Topology AddCircle
open scoped ContDiff ENNReal InnerProductSpace ComplexConjugate Real lp

namespace Papers.arxiv_2403_16835

local instance instFactTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

private lemma two_pi_complex_ne_zero : (2 * Real.pi : ℂ) ≠ 0 := by
  exact_mod_cast Real.two_pi_pos.ne'

/-! ### Normalized $L^2([-\pi, \pi])$ Hilbert space and Fourier mode basis $e_n$ -/

section NormalizedAngleSpace

/-- Normalized Lebesgue measure $(2\pi)^{-1} d\varphi$ on $[-\pi, \pi]$. -/
@[expose] def normalizedAngleMeasure : Measure ℝ :=
  (ENNReal.ofReal (2 * Real.pi))⁻¹ • volume.restrict (Set.Icc (-Real.pi) Real.pi)

theorem normalizedAngleMeasure_def : normalizedAngleMeasure =
    (ENNReal.ofReal (2 * Real.pi))⁻¹ • volume.restrict (Set.Icc (-Real.pi) Real.pi) := rfl

private lemma normalizedAngleMeasure_eq_restrict_Ioc : normalizedAngleMeasure =
    (ENNReal.ofReal (2 * Real.pi))⁻¹ • volume.restrict (Set.Ioc (-Real.pi) Real.pi) := by
  rw [normalizedAngleMeasure_def, Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]

/-- `normalizedAngleMeasure` is a probability measure on `ℝ`. -/
instance instIsProbabilityMeasureNormalizedAngleMeasure :
    IsProbabilityMeasure normalizedAngleMeasure where
  measure_univ := by
    rw [normalizedAngleMeasure_def, smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
      Real.volume_Icc, show Real.pi - -Real.pi = 2 * Real.pi by ring,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne' ENNReal.ofReal_ne_top]

/-- Integration against `normalizedAngleMeasure` equals $(2\pi)^{-1}$ times the interval integral
over $[-\pi, \pi]$. -/
theorem integral_normalizedAngleMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) :
    ∫ φ, f φ ∂normalizedAngleMeasure = (2 * Real.pi)⁻¹ • ∫ φ in (-Real.pi)..Real.pi, f φ := by
  rw [normalizedAngleMeasure_eq_restrict_Ioc, integral_smul_measure,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi),
    ENNReal.toReal_inv, ENNReal.toReal_ofReal Real.two_pi_pos.le]

/-- Normalized angular inner product
$\langle g, h \rangle = \frac{1}{2\pi} \int_{-\pi}^{\pi} g(\varphi)\overline{h(\varphi)}\,d\varphi$
on `Lp ℂ 2 normalizedAngleMeasure`, linear in `g` and conjugate-linear in `h`. -/
@[expose] def angleInner (g h : Lp ℂ 2 normalizedAngleMeasure) : ℂ := ⟪h, g⟫_ℂ

theorem angleInner_def (g h : Lp ℂ 2 normalizedAngleMeasure) : angleInner g h = ⟪h, g⟫_ℂ := rfl

/-- Interval-integral formula for `angleInner`. -/
theorem angleInner_eq_intervalIntegral (g h : Lp ℂ 2 normalizedAngleMeasure) :
    angleInner g h =
      ((2 * Real.pi : ℂ)⁻¹) * ∫ φ in (-Real.pi)..Real.pi, g φ * starRingEnd ℂ (h φ) := by
  rw [angleInner_def, L2.inner_def, integral_normalizedAngleMeasure]
  simp only [RCLike.inner_apply, mul_comm (g _), Complex.real_smul, Complex.ofReal_inv,
    Complex.ofReal_mul, Complex.ofReal_ofNat]

/-- Norm-square identity $\langle g, g \rangle = \|g\|^2$ for `angleInner`. -/
@[simp, grind =] theorem angleInner_self_eq_norm_sq (g : Lp ℂ 2 normalizedAngleMeasure) :
    angleInner g g = (‖g‖ : ℂ) ^ 2 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) g

@[simp, grind =] theorem angleInner_conj_symm (g h : Lp ℂ 2 normalizedAngleMeasure) :
    starRingEnd ℂ (angleInner g h) = angleInner h g := inner_conj_symm g h
@[simp, grind =] theorem angleInner_add_left (g₁ g₂ h : Lp ℂ 2 normalizedAngleMeasure) :
    angleInner (g₁ + g₂) h = angleInner g₁ h + angleInner g₂ h := inner_add_right h g₁ g₂
@[simp, grind =] theorem angleInner_smul_left (c : ℂ) (g h : Lp ℂ 2 normalizedAngleMeasure) :
    angleInner (c • g) h = c * angleInner g h := inner_smul_right h g c
@[simp, grind =] theorem angleInner_add_right (g h₁ h₂ : Lp ℂ 2 normalizedAngleMeasure) :
    angleInner g (h₁ + h₂) = angleInner g h₁ + angleInner g h₂ := inner_add_left h₁ h₂ g
@[simp, grind =] theorem angleInner_smul_right (c : ℂ) (g h : Lp ℂ 2 normalizedAngleMeasure) :
    angleInner g (c • h) = starRingEnd ℂ c * angleInner g h := inner_smul_left h g c

private lemma measurePreserving_coe_two_pi :
    MeasurePreserving ((↑) : ℝ → AddCircle (2 * Real.pi))
      normalizedAngleMeasure (@haarAddCircle (2 * Real.pi) ⟨by positivity⟩) := by
  have hmp_vol := AddCircle.measurePreserving_mk (2 * Real.pi) (-Real.pi)
  rw [show -Real.pi + 2 * Real.pi = Real.pi by ring] at hmp_vol
  refine ⟨AddCircle.measurable_mk', ?_⟩
  rw [normalizedAngleMeasure_eq_restrict_Ioc,
    Measure.map_smul _ AddCircle.measurable_mk'.aemeasurable, hmp_vol.map_eq,
    AddCircle.volume_eq_smul_haarAddCircle, smul_smul,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne' ENNReal.ofReal_ne_top,
    one_smul]

private def addCircleToRealAngle (z : AddCircle (2 * Real.pi)) : ℝ :=
  (AddCircle.equivIoc (2 * Real.pi) (-Real.pi) z : ℝ)

private lemma measurable_addCircleToRealAngle : Measurable addCircleToRealAngle :=
  measurable_subtype_coe.comp (AddCircle.measurableEquivIoc (2 * Real.pi) (-Real.pi)).measurable

private lemma measurePreserving_addCircleToRealAngle :
    MeasurePreserving addCircleToRealAngle
      (@haarAddCircle (2 * Real.pi) ⟨by positivity⟩) normalizedAngleMeasure := by
  have h1 := AddCircle.measurePreserving_equivIoc (2 * Real.pi) (a := -Real.pi)
  have h2 : MeasurePreserving (Subtype.val : Set.Ioc (-Real.pi) (-Real.pi + 2 * Real.pi) → ℝ)
      (Measure.comap Subtype.val volume)
      (volume.restrict (Set.Ioc (-Real.pi) (-Real.pi + 2 * Real.pi))) :=
    measurePreserving_subtype_coe measurableSet_Ioc
  have hm := (h2.comp h1).map_eq
  rw [show Subtype.val ∘ AddCircle.equivIoc (2 * Real.pi) (-Real.pi) = addCircleToRealAngle from
      rfl, show -Real.pi + 2 * Real.pi = Real.pi by ring] at hm
  refine ⟨measurable_addCircleToRealAngle, ?_⟩
  rw [show (@haarAddCircle (2 * Real.pi) ⟨by positivity⟩) =
      (ENNReal.ofReal (2 * Real.pi))⁻¹ • (volume : Measure (AddCircle (2 * Real.pi))) by
    rw [AddCircle.volume_eq_smul_haarAddCircle, smul_smul,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne' ENNReal.ofReal_ne_top,
      one_smul],
    Measure.map_smul _ measurable_addCircleToRealAngle.aemeasurable, hm,
    normalizedAngleMeasure_eq_restrict_Ioc]

private lemma coe_comp_addCircleToRealAngle :
    (((↑) : ℝ → AddCircle (2 * Real.pi)) ∘ addCircleToRealAngle) = id :=
  funext fun _ ↦ AddCircle.coe_equivIoc (p := 2 * Real.pi) (a := -Real.pi)

/-- Linear isometric equivalence between `Lp ℂ 2 haarAddCircle` on `AddCircle (2 * π)` and
`Lp ℂ 2 normalizedAngleMeasure` on $[-\pi, \pi]$. -/
def periodicAngleEquiv :
    Lp ℂ 2 (@haarAddCircle (2 * Real.pi) ⟨by positivity⟩) ≃ₗᵢ[ℂ] Lp ℂ 2 normalizedAngleMeasure :=
  Lp.compMeasurePreservingₗᵢEquiv ℂ measurePreserving_coe_two_pi
    measurePreserving_addCircleToRealAngle (.of_eq coe_comp_addCircleToRealAngle)

/-- Forward action of `periodicAngleEquiv`: precomposition with `ℝ → AddCircle (2 * π)`. -/
theorem coeFn_periodicAngleEquiv
    (f : Lp ℂ 2 (@haarAddCircle (2 * Real.pi) ⟨by positivity⟩)) :
    (periodicAngleEquiv f : ℝ → ℂ) =ᵐ[normalizedAngleMeasure]
      fun φ : ℝ ↦ f (φ : AddCircle (2 * Real.pi)) :=
  Lp.coeFn_compMeasurePreservingₗᵢEquiv ℂ measurePreserving_coe_two_pi
    measurePreserving_addCircleToRealAngle (.of_eq coe_comp_addCircleToRealAngle) f

/-- For any `2π`-periodic function `f : ℝ → ℂ` with `hf : MemLp f 2 normalizedAngleMeasure`,
`periodicAngleEquiv.symm (hf.toLp f)` agrees almost everywhere on `AddCircle (2 * π)` with
`hper.lift`. -/
theorem coeFn_periodicAngleEquiv_symm_lift {f : ℝ → ℂ} (hper : Function.Periodic f (2 * Real.pi))
    (hf : MemLp f 2 normalizedAngleMeasure) :
    (periodicAngleEquiv.symm (hf.toLp f) : AddCircle (2 * Real.pi) → ℂ) =ᵐ[@haarAddCircle
      (2 * Real.pi) ⟨by positivity⟩] hper.lift := by
  have h1 : (periodicAngleEquiv.symm (hf.toLp f) : AddCircle (2 * Real.pi) → ℂ) =ᵐ[@haarAddCircle
      (2 * Real.pi) ⟨by positivity⟩] ⇑(hf.toLp f) ∘ addCircleToRealAngle :=
    Lp.coeFn_compMeasurePreservingₗᵢEquiv_symm ℂ measurePreserving_coe_two_pi
      measurePreserving_addCircleToRealAngle (.of_eq coe_comp_addCircleToRealAngle) (hf.toLp f)
  filter_upwards [h1,
    measurePreserving_addCircleToRealAngle.quasiMeasurePreserving.ae_eq_comp hf.coeFn_toLp]
    with z hz1 hz2
  have hz2' : (hf.toLp f : ℝ → ℂ) (addCircleToRealAngle z) = f (addCircleToRealAngle z) := hz2
  rw [hz1, Function.comp_apply, hz2']
  conv_rhs => rw [← AddCircle.coe_equivIoc (p := 2 * Real.pi) (a := -Real.pi) (y := z)]
  exact (hper.lift_coe _).symm

/-- Pointwise Fourier mode function $e_n(\varphi) = e^{-i n \varphi}$. -/
@[expose] def fourierModeFun (n : ℤ) (φ : ℝ) : ℂ := Complex.exp (-Complex.I * (n : ℂ) * (φ : ℂ))

theorem fourierModeFun_def (n : ℤ) (φ : ℝ) :
    fourierModeFun n φ = Complex.exp (-Complex.I * (n : ℂ) * (φ : ℂ)) := rfl

/-- Pointwise evaluation of `fourierModeFun`. -/
theorem fourierModeFun_apply (n : ℤ) (φ : ℝ) :
    fourierModeFun n φ = Complex.exp (-Complex.I * (n : ℂ) * (φ : ℂ)) := rfl

/-- Each Fourier mode $e_n(\varphi) = e^{-i n \varphi}$ is $2\pi$-periodic. -/
theorem periodic_fourierModeFun (n : ℤ) :
    Function.Periodic (fourierModeFun n) (2 * Real.pi) := fun φ ↦ by
  rw [fourierModeFun_apply, fourierModeFun_apply, Complex.ofReal_add,
    show -Complex.I * (n : ℂ) * ((φ : ℂ) + ↑(2 * Real.pi)) =
      -Complex.I * (n : ℂ) * (φ : ℂ) + (-n : ℤ) * (2 * ↑Real.pi * Complex.I) by push_cast; ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Every Fourier mode $e_n(\varphi)$ has unit modulus everywhere on $\mathbb{R}$. -/
@[simp, grind =] theorem norm_fourierModeFun (n : ℤ) (φ : ℝ) : ‖fourierModeFun n φ‖ = 1 := by
  rw [fourierModeFun_apply, show -Complex.I * (n : ℂ) * (φ : ℂ) = ↑(-(n * φ : ℝ)) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I (-(n * φ : ℝ))

@[simp, grind =] theorem fourierModeFun_zero (φ : ℝ) : fourierModeFun 0 φ = 1 := by
  simp [fourierModeFun_apply]

@[simp, grind =] theorem fourierModeFun_neg (n : ℤ) (φ : ℝ) :
    fourierModeFun (-n) φ = starRingEnd ℂ (fourierModeFun n φ) := by
  rw [fourierModeFun_apply, fourierModeFun_apply, ← Complex.exp_conj]
  congr 1; simp [Complex.conj_ofReal]

/-- Difference identity $e_n(\varphi - \theta) = e_n(\varphi)\overline{e_n(\theta)}$. -/
theorem fourierModeFun_sub (n : ℤ) (φ θ : ℝ) :
    fourierModeFun n (φ - θ) = fourierModeFun n φ * starRingEnd ℂ (fourierModeFun n θ) := by
  rw [← fourierModeFun_neg, fourierModeFun_apply, fourierModeFun_apply, fourierModeFun_apply,
    ← Complex.exp_add]
  congr 1; push_cast; ring

/-- Each Fourier mode $e_n$ is smooth ($C^\infty$) on $\mathbb{R}$. -/
theorem contDiff_fourierModeFun (n : ℤ) : ContDiff ℝ ∞ (fourierModeFun n) :=
  Complex.contDiff_exp.comp <| by
    simpa only [Complex.ofRealCLM_apply, mul_assoc] using
      (contDiff_const (c := -Complex.I * (n : ℂ))).mul Complex.ofRealCLM.contDiff

private lemma fourier_neg_coe_two_pi (n : ℤ) (φ : ℝ) :
    @fourier (2 * Real.pi) (-n) (φ : AddCircle (2 * Real.pi)) = fourierModeFun n φ := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  rw [fourier_coe_apply, fourierModeFun_apply]; congr 1; push_cast; field_simp [hpi]

private lemma memℓp_comp_neg {c : ℤ → ℂ} (hc : Memℓp c 2) : Memℓp (fun n : ℤ ↦ c (-n)) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)] at hc ⊢
  exact (Equiv.neg ℤ).summable_iff.mpr hc

private def lpNegEquiv : (lp (fun _ : ℤ ↦ ℂ) 2) ≃ₗᵢ[ℂ] (lp (fun _ : ℤ ↦ ℂ) 2) where
  toFun c := ⟨fun n ↦ c (-n), memℓp_comp_neg c.2⟩
  invFun c := ⟨fun n ↦ c (-n), memℓp_comp_neg c.2⟩
  map_add' _ _ := by ext n; rfl
  map_smul' _ _ := by ext n; rfl
  left_inv c := by ext n; change c (- -n) = c n; rw [neg_neg]
  right_inv c := by ext n; change c (- -n) = c n; rw [neg_neg]
  norm_map' c := by
    have H : 0 < (2 : ℝ≥0∞).toReal := by simp
    exact Real.rpow_left_injOn H.ne' (norm_nonneg _) (norm_nonneg _)
      ((lp.hasSum_norm H _).unique ((Equiv.neg ℤ).hasSum_iff.mpr (lp.hasSum_norm H c)))

/-- Complete orthonormal system (`HilbertBasis`) $(e_n)_{n \in \mathbb{Z}}$ of
`Lp ℂ 2 normalizedAngleMeasure` with $e_n(\varphi) = e^{-i n \varphi}$. -/
def fourierModeBasis : HilbertBasis ℤ ℂ (Lp ℂ 2 normalizedAngleMeasure) :=
  HilbertBasis.ofRepr (periodicAngleEquiv.symm.trans
    ((@fourierBasis (2 * Real.pi) ⟨by positivity⟩).repr.trans lpNegEquiv))

/-- Relation between `fourierModeBasis` and `fourierBasis` on `AddCircle (2 * π)`. -/
theorem fourierModeBasis_eq_periodicAngleEquiv (n : ℤ) :
    fourierModeBasis n =
      periodicAngleEquiv ((@fourierBasis (2 * Real.pi) ⟨by positivity⟩) (-n)) := by
  unfold fourierModeBasis
  rw [← HilbertBasis.repr_symm_single]
  simp only [LinearIsometryEquiv.symm_trans, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.symm_symm]
  congr 1
  have hsingle : lpNegEquiv.symm (lp.single 2 n (1 : ℂ)) = lp.single 2 (-n) (1 : ℂ) := by
    ext k; change (lp.single 2 n (1 : ℂ) : ℤ → ℂ) (-k) = (lp.single 2 (-n) (1 : ℂ) : ℤ → ℂ) k
    simp only [lp.coeFn_single, Pi.single_apply, neg_eq_iff_eq_neg]
  rw [hsingle, HilbertBasis.repr_symm_single]

/-- `fourierModeBasis n` represents $e_n(\varphi) = e^{-i n \varphi}$ almost everywhere. -/
theorem coeFn_fourierModeBasis (n : ℤ) :
    (fourierModeBasis n : ℝ → ℂ) =ᵐ[normalizedAngleMeasure] fourierModeFun n := by
  rw [fourierModeBasis_eq_periodicAngleEquiv, coe_fourierBasis]
  filter_upwards [coeFn_periodicAngleEquiv (@fourierLp (2 * Real.pi) ⟨by positivity⟩ 2 _ (-n)),
    measurePreserving_coe_two_pi.quasiMeasurePreserving.ae_eq_comp
      (@coeFn_fourierLp (2 * Real.pi) ⟨by positivity⟩ 2 _ (-n))] with φ hφ1 hφ2
  exact hφ1.trans (hφ2.trans (fourier_neg_coe_two_pi n φ))

@[simp, grind =] theorem repr_fourierModeBasis_apply (g : Lp ℂ 2 normalizedAngleMeasure) (n : ℤ) :
    fourierModeBasis.repr g n = angleInner g (fourierModeBasis n) :=
  fourierModeBasis.repr_apply_apply g n

/-- Complex conjugation on `Lp ℂ 2 normalizedAngleMeasure` as a conjugate-linear isometry. -/
@[expose] def conjAngleLp :
    Lp ℂ 2 normalizedAngleMeasure ≃ₗᵢ⋆[ℂ] Lp ℂ 2 normalizedAngleMeasure := starₗᵢ ℂ

theorem conjAngleLp_def (g : Lp ℂ 2 normalizedAngleMeasure) : conjAngleLp g = star g := rfl

/-- `conjAngleLp g` agrees almost everywhere with pointwise conjugation $\overline{g(\varphi)}$. -/
theorem coeFn_conjAngleLp (g : Lp ℂ 2 normalizedAngleMeasure) :
    (conjAngleLp g : ℝ → ℂ) =ᵐ[normalizedAngleMeasure] fun φ ↦ starRingEnd ℂ (g φ) :=
  (Lp.coeFn_star g).mono fun _ hφ ↦ by rw [conjAngleLp_def, hφ, Pi.star_apply, RCLike.star_def]

@[simp, grind =] theorem conjAngleLp_conjAngleLp (g : Lp ℂ 2 normalizedAngleMeasure) :
    conjAngleLp (conjAngleLp g) = g := star_star g

/-- Complex conjugation sends $e_n$ to $e_{-n}$ in `Lp ℂ 2 normalizedAngleMeasure`. -/
@[simp, grind =] theorem conjAngleLp_fourierModeBasis (n : ℤ) :
    conjAngleLp (fourierModeBasis n) = fourierModeBasis (-n) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_conjAngleLp (fourierModeBasis n), coeFn_fourierModeBasis n,
    coeFn_fourierModeBasis (-n)] with φ hconj hn hneg
  rw [hconj, hn, hneg, fourierModeFun_neg]

end NormalizedAngleSpace

/-! ### Periodic convolution operator $\mathcal{A}$, singular system, and truncated SVD -/

section BeamConvOperator

private lemma measurePreserving_angleDiff :
    MeasurePreserving (fun p : ℝ × ℝ ↦ ((p.2 - p.1 : ℝ) : AddCircle (2 * Real.pi)))
      (normalizedAngleMeasure.prod normalizedAngleMeasure)
      (@haarAddCircle (2 * Real.pi) ⟨by positivity⟩) := by
  let μH : Measure (AddCircle (2 * Real.pi)) := @haarAddCircle (2 * Real.pi) ⟨by positivity⟩
  have hcomp := (((measurePreserving_fst (μ := μH) (ν := μH)).comp
    (measurePreserving_sub_prod μH μH)).comp (Measure.measurePreserving_swap (μ := μH)
    (ν := μH))).comp (measurePreserving_coe_two_pi.prod measurePreserving_coe_two_pi)
  have hfn : ((Prod.fst ∘ fun q : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) ↦
        (q.1 - q.2, q.2)) ∘ Prod.swap) ∘
        Prod.map ((↑) : ℝ → AddCircle (2 * Real.pi)) ((↑) : ℝ → AddCircle (2 * Real.pi)) =
      fun p : ℝ × ℝ ↦ ((p.2 - p.1 : ℝ) : AddCircle (2 * Real.pi)) := by
    funext ⟨θ, φ⟩
    exact (QuotientAddGroup.mk_sub _ φ θ).symm
  rwa [hfn] at hcomp

/-- $L^2$ integral kernel $K_a(\theta, \varphi) = 2\pi\,a_{\mathrm{per}}(\varphi - \theta)$ on
`normalizedAngleMeasure.prod normalizedAngleMeasure` associated with `a`. -/
def beamConvKernel (a : Lp ℂ 2 normalizedAngleMeasure) :
    Lp ℂ 2 (normalizedAngleMeasure.prod normalizedAngleMeasure) :=
  (2 * Real.pi : ℂ) •
    Lp.compMeasurePreserving (fun p : ℝ × ℝ ↦ ((p.2 - p.1 : ℝ) : AddCircle (2 * Real.pi)))
      measurePreserving_angleDiff (periodicAngleEquiv.symm a)

private lemma coeFn_beamConvKernel (a : Lp ℂ 2 normalizedAngleMeasure) :
    (beamConvKernel a : ℝ × ℝ → ℂ) =ᵐ[normalizedAngleMeasure.prod normalizedAngleMeasure]
      fun p : ℝ × ℝ ↦ (2 * Real.pi : ℂ) *
        (periodicAngleEquiv.symm a) ((p.2 - p.1 : ℝ) : AddCircle (2 * Real.pi)) := by
  unfold beamConvKernel
  filter_upwards [Lp.coeFn_smul (2 * Real.pi : ℂ)
      (Lp.compMeasurePreserving (fun p : ℝ × ℝ ↦ ((p.2 - p.1 : ℝ) : AddCircle (2 * Real.pi)))
        measurePreserving_angleDiff (periodicAngleEquiv.symm a)),
    Lp.coeFn_compMeasurePreserving (periodicAngleEquiv.symm a) measurePreserving_angleDiff]
    with p hsmul hcomp
  rw [hsmul, Pi.smul_apply, hcomp, Function.comp_apply, smul_eq_mul]

private lemma coeFn_beamConvKernel_of_periodic {a_fn : ℝ → ℂ}
    (hper : Function.Periodic a_fn (2 * Real.pi)) (ha : MemLp a_fn 2 normalizedAngleMeasure) :
    (beamConvKernel (ha.toLp a_fn) : ℝ × ℝ → ℂ) =ᵐ[normalizedAngleMeasure.prod
      normalizedAngleMeasure] fun p : ℝ × ℝ ↦ (2 * Real.pi : ℂ) * a_fn (p.2 - p.1) := by
  filter_upwards [coeFn_beamConvKernel (ha.toLp a_fn),
    measurePreserving_angleDiff.quasiMeasurePreserving.ae_eq_comp
      (coeFn_periodicAngleEquiv_symm_lift hper ha)] with p hp1 hp2
  have hp2' : (periodicAngleEquiv.symm (ha.toLp a_fn)) ((p.2 - p.1 : ℝ) : AddCircle (2 * Real.pi)) =
      hper.lift ((p.2 - p.1 : ℝ) : AddCircle (2 * Real.pi)) := hp2
  rw [hp1, hp2', hper.lift_coe]

/-- Periodic beam-convolution integral operator $\mathcal{A} \colon L^2([-\pi, \pi]) \to
L^2([-\pi, \pi])$, $(\mathcal{A} g)(\theta) = \int_{-\pi}^{\pi} a(\varphi - \theta) g(\varphi)\,
d\varphi$. -/
@[expose] def beamConvOp (a : Lp ℂ 2 normalizedAngleMeasure) :
    Lp ℂ 2 normalizedAngleMeasure →L[ℂ] Lp ℂ 2 normalizedAngleMeasure :=
  MeasureTheory.hilbertSchmidtIntegralCLM (beamConvKernel a)

theorem beamConvOp_def (a : Lp ℂ 2 normalizedAngleMeasure) :
    beamConvOp a = MeasureTheory.hilbertSchmidtIntegralCLM (beamConvKernel a) := rfl

/-- Compactness of $\mathcal{A}$ for every $a \in L^2([-\pi, \pi])$. -/
theorem isCompactOperator_beamConvOp (a : Lp ℂ 2 normalizedAngleMeasure) :
    IsCompactOperator (beamConvOp a) :=
  MeasureTheory.isCompactOperator_hilbertSchmidtIntegralCLM (beamConvKernel a)

/-- Interval-integral representation of $\mathcal{A} g$ for a $2\pi$-periodic profile `a_fn`. -/
theorem beamConvOp_ae_eq_intervalIntegral {a_fn : ℝ → ℂ}
    (hper : Function.Periodic a_fn (2 * Real.pi)) (ha : MemLp a_fn 2 normalizedAngleMeasure)
    (g : Lp ℂ 2 normalizedAngleMeasure) :
    (beamConvOp (ha.toLp a_fn) g : ℝ → ℂ) =ᵐ[normalizedAngleMeasure]
      fun θ ↦ ∫ φ in (-Real.pi)..Real.pi, a_fn (φ - θ) * g φ := by
  rw [beamConvOp_def]
  filter_upwards [MeasureTheory.coeFn_hilbertSchmidtIntegralCLM (beamConvKernel (ha.toLp a_fn)) g,
    Measure.ae_ae_of_ae_prod (coeFn_beamConvKernel_of_periodic hper ha)] with θ hT hK
  rw [hT, show ∫ φ, beamConvKernel (ha.toLp a_fn) (θ, φ) * g φ ∂normalizedAngleMeasure =
      ∫ φ, (2 * Real.pi : ℂ) * (a_fn (φ - θ) * g φ) ∂normalizedAngleMeasure from
    integral_congr_ae (hK.mono fun φ hφ ↦ by dsimp only; rw [hφ, mul_assoc]),
    integral_const_mul, integral_normalizedAngleMeasure, Complex.real_smul, Complex.ofReal_inv,
    Complex.ofReal_mul, Complex.ofReal_ofNat, mul_inv_cancel_left₀ two_pi_complex_ne_zero]

/-- Almost-everywhere periodic variant of `beamConvOp_ae_eq_intervalIntegral`: if `a_fn` agrees
almost everywhere on $\mathbb{R}$ (with respect to Lebesgue measure) with a $2\pi$-periodic
function `a_per`, then
$(\mathcal{A} g)(\theta) = \int_{-\pi}^{\pi} a_{\mathrm{fn}}(\varphi - \theta) g(\varphi)\,d\varphi$
for `normalizedAngleMeasure`-almost every $\theta$. -/
theorem beamConvOp_ae_eq_intervalIntegral_of_ae_periodic {a_fn a_per : ℝ → ℂ}
    (hper : Function.Periodic a_per (2 * Real.pi)) (hae : a_fn =ᵐ[volume] a_per)
    (ha : MemLp a_fn 2 normalizedAngleMeasure) (g : Lp ℂ 2 normalizedAngleMeasure) :
    (beamConvOp (ha.toLp a_fn) g : ℝ → ℂ) =ᵐ[normalizedAngleMeasure]
      fun θ ↦ ∫ φ in (-Real.pi)..Real.pi, a_fn (φ - θ) * g φ := by
  have hae_norm : a_fn =ᵐ[normalizedAngleMeasure] a_per :=
    (ae_restrict_of_ae hae).filter_mono (Measure.ae_smul_measure_le _)
  have ha_per : MemLp a_per 2 normalizedAngleMeasure := ha.ae_eq hae_norm
  rw [MemLp.toLp_congr ha ha_per hae_norm]
  filter_upwards [beamConvOp_ae_eq_intervalIntegral hper ha_per g] with θ hθ
  rw [hθ]
  have hshift : ∀ᵐ φ ∂volume, a_per (φ - θ) = a_fn (φ - θ) :=
    (measurePreserving_sub_right volume θ).quasiMeasurePreserving.ae_eq_comp hae.symm
  exact intervalIntegral.integral_congr_ae (hshift.mono fun φ hφ _ ↦ by
    have hφ' : a_per (φ - θ) = a_fn (φ - θ) := hφ
    rw [hφ'])

/-- Interval-integral representation of the Hilbert-space adjoint $\mathcal{A}^* m$ for a
$2\pi$-periodic profile `a_fn`. -/
theorem adjoint_beamConvOp_ae_eq_intervalIntegral {a_fn : ℝ → ℂ}
    (hper : Function.Periodic a_fn (2 * Real.pi)) (ha : MemLp a_fn 2 normalizedAngleMeasure)
    (m : Lp ℂ 2 normalizedAngleMeasure) :
    ((beamConvOp (ha.toLp a_fn)).adjoint m : ℝ → ℂ) =ᵐ[normalizedAngleMeasure]
      fun φ ↦ ∫ θ in (-Real.pi)..Real.pi, starRingEnd ℂ (a_fn (φ - θ)) * m θ := by
  rw [beamConvOp_def, MeasureTheory.adjoint_hilbertSchmidtIntegralCLM]
  have hadjK : (MeasureTheory.adjointKernelL2 (beamConvKernel (ha.toLp a_fn)) : ℝ × ℝ → ℂ)
      =ᵐ[normalizedAngleMeasure.prod normalizedAngleMeasure]
      fun q : ℝ × ℝ ↦ (2 * Real.pi : ℂ) * starRingEnd ℂ (a_fn (q.1 - q.2)) := by
    filter_upwards [MeasureTheory.coeFn_adjointKernelL2 (beamConvKernel (ha.toLp a_fn)),
      (Measure.measurePreserving_swap (μ := normalizedAngleMeasure)
        (ν := normalizedAngleMeasure)).quasiMeasurePreserving.ae_eq_comp
        (coeFn_beamConvKernel_of_periodic hper ha)] with q hq1 hq2
    have hq2' : beamConvKernel (ha.toLp a_fn) q.swap = (2 * Real.pi : ℂ) * a_fn (q.1 - q.2) := hq2
    rw [hq1, hq2', map_mul, map_mul, map_ofNat, Complex.conj_ofReal]
  filter_upwards [MeasureTheory.coeFn_hilbertSchmidtIntegralCLM
      (MeasureTheory.adjointKernelL2 (beamConvKernel (ha.toLp a_fn))) m,
    Measure.ae_ae_of_ae_prod hadjK] with φ hT hK
  rw [hT, show ∫ θ, MeasureTheory.adjointKernelL2 (beamConvKernel (ha.toLp a_fn)) (φ, θ) * m θ
        ∂normalizedAngleMeasure =
      ∫ θ, (2 * Real.pi : ℂ) * (starRingEnd ℂ (a_fn (φ - θ)) * m θ) ∂normalizedAngleMeasure from
    integral_congr_ae (hK.mono fun θ hθ ↦ by dsimp only; rw [hθ, mul_assoc]),
    integral_const_mul, integral_normalizedAngleMeasure, Complex.real_smul, Complex.ofReal_inv,
    Complex.ofReal_mul, Complex.ofReal_ofNat, mul_inv_cancel_left₀ two_pi_complex_ne_zero]

/-- Fourier coefficients $a_n = \langle a, \overline{e_n} \rangle$ of $a \in L^2([-\pi, \pi])$. -/
@[expose] def beamFourierCoeff (a : Lp ℂ 2 normalizedAngleMeasure) (n : ℤ) : ℂ :=
  angleInner a (conjAngleLp (fourierModeBasis n))

theorem beamFourierCoeff_def (a : Lp ℂ 2 normalizedAngleMeasure) (n : ℤ) :
    beamFourierCoeff a n = angleInner a (conjAngleLp (fourierModeBasis n)) := rfl

/-- Equivalence $a_n = \langle a, e_{-n} \rangle$. -/
theorem beamFourierCoeff_eq_angleInner_neg (a : Lp ℂ 2 normalizedAngleMeasure) (n : ℤ) :
    beamFourierCoeff a n = angleInner a (fourierModeBasis (-n)) := by
  rw [beamFourierCoeff_def, conjAngleLp_fourierModeBasis]

/-- Interval-integral formula
$a_n = \frac{1}{2\pi} \int_{-\pi}^{\pi} a(\varphi) e^{-i n \varphi}\,d\varphi$. -/
theorem beamFourierCoeff_eq_intervalIntegral (a : Lp ℂ 2 normalizedAngleMeasure) (n : ℤ) :
    beamFourierCoeff a n =
      ((2 * Real.pi : ℂ)⁻¹) * ∫ φ in (-Real.pi)..Real.pi, a φ * fourierModeFun n φ := by
  rw [beamFourierCoeff_eq_angleInner_neg, angleInner_def, L2.inner_def,
    show ∫ φ, inner ℂ (fourierModeBasis (-n) φ) (a φ) ∂normalizedAngleMeasure =
      ∫ φ, a φ * fourierModeFun n φ ∂normalizedAngleMeasure from
    integral_congr_ae ((coeFn_fourierModeBasis (-n)).mono fun φ hφ ↦ by
      dsimp only
      rw [RCLike.inner_apply, hφ, fourierModeFun_neg, RingHomCompTriple.comp_apply,
        RingHom.id_apply, mul_comm]),
    integral_normalizedAngleMeasure, Complex.real_smul, Complex.ofReal_inv,
    Complex.ofReal_mul, Complex.ofReal_ofNat]

private lemma beamFourierCoeff_eq_fourierCoeff_symm (a : Lp ℂ 2 normalizedAngleMeasure) (n : ℤ) :
    beamFourierCoeff a n =
      @fourierCoeff (2 * Real.pi) ⟨by positivity⟩ ℂ _ _ (periodicAngleEquiv.symm a) n := by
  rw [beamFourierCoeff_eq_angleInner_neg, angleInner_def, fourierModeBasis_eq_periodicAngleEquiv,
    neg_neg, ← periodicAngleEquiv.symm.inner_map_map, periodicAngleEquiv.symm_apply_apply,
    ← HilbertBasis.repr_apply_apply, fourierBasis_repr]

@[simp, grind =] theorem beamFourierCoeff_fourierModeBasis (m n : ℤ) :
    beamFourierCoeff (fourierModeBasis m) n = if n = -m then 1 else 0 := by
  rw [beamFourierCoeff_eq_angleInner_neg, angleInner_def]
  by_cases h : -n = m
  · have hnm : n = -m := by omega
    rw [h, inner_self_eq_norm_sq_to_K, fourierModeBasis.orthonormal.1 m]; simp [hnm]
  · have hnm : n ≠ -m := by omega
    rw [fourierModeBasis.orthonormal.2 h]; simp [hnm]

/-- Unconditional $L^2([-\pi, \pi])$ Fourier series expansion
$a = \sum_{n \in \mathbb{Z}} a_n \overline{e_n}$ of the beam profile $a$. -/
theorem hasSum_beamFourierCoeff (a : Lp ℂ 2 normalizedAngleMeasure) :
    HasSum (fun n : ℤ ↦ beamFourierCoeff a n • conjAngleLp (fourierModeBasis n)) a := by
  refine ((Equiv.neg ℤ).hasSum_iff.mpr (fourierModeBasis.hasSum_repr a)).congr_fun fun n ↦ ?_
  simp only [Function.comp_apply, Equiv.neg_apply, repr_fourierModeBasis_apply,
    beamFourierCoeff_eq_angleInner_neg, conjAngleLp_fourierModeBasis]

private lemma integral_periodicAngleEquiv_symm_sub_mul_fourierModeFun
    (a : Lp ℂ 2 normalizedAngleMeasure) (n : ℤ) (θ : ℝ) :
    ∫ φ, (periodicAngleEquiv.symm a : AddCircle (2 * Real.pi) → ℂ)
        ((φ - θ : ℝ) : AddCircle (2 * Real.pi)) * fourierModeFun n φ ∂normalizedAngleMeasure =
      beamFourierCoeff a n * fourierModeFun n θ := by
  let μH : Measure (AddCircle (2 * Real.pi)) := @haarAddCircle (2 * Real.pi) ⟨by positivity⟩
  let a_per : Lp ℂ 2 μH := periodicAngleEquiv.symm a
  have hmp_shift : MeasurePreserving
      (fun z : AddCircle (2 * Real.pi) ↦ z - (θ : AddCircle (2 * Real.pi))) μH μH := by
    simpa only [sub_eq_add_neg] using
      measurePreserving_add_right μH (-(θ : AddCircle (2 * Real.pi)))
  have hmp : MeasurePreserving (fun φ : ℝ ↦ ((φ - θ : ℝ) : AddCircle (2 * Real.pi)))
      normalizedAngleMeasure μH := by
    have hcomp := hmp_shift.comp measurePreserving_coe_two_pi
    rwa [show (fun z : AddCircle (2 * Real.pi) ↦ z - (θ : AddCircle (2 * Real.pi))) ∘
        ((↑) : ℝ → AddCircle (2 * Real.pi)) =
        fun φ : ℝ ↦ ((φ - θ : ℝ) : AddCircle (2 * Real.pi)) from
      funext fun φ ↦ by simp only [Function.comp_apply, QuotientAddGroup.mk_sub]] at hcomp
  rw [show ∫ φ, a_per ((φ - θ : ℝ) : AddCircle (2 * Real.pi)) * fourierModeFun n φ
        ∂normalizedAngleMeasure =
      ∫ φ, (a_per ((φ - θ : ℝ) : AddCircle (2 * Real.pi)) *
        @fourier (2 * Real.pi) (-n) ((φ - θ : ℝ) : AddCircle (2 * Real.pi))) * fourierModeFun n θ
        ∂normalizedAngleMeasure from
    integral_congr_ae (.of_forall fun φ ↦ by
      dsimp only
      rw [fourier_neg_coe_two_pi n (φ - θ), fourierModeFun_sub n φ θ]
      have hconj : starRingEnd ℂ (fourierModeFun n θ) * fourierModeFun n θ = 1 := by
        rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, norm_fourierModeFun,
          one_pow, Complex.ofReal_one]
      calc a_per ((φ - θ : ℝ) : AddCircle (2 * Real.pi)) * fourierModeFun n φ
          = a_per ((φ - θ : ℝ) : AddCircle (2 * Real.pi)) * fourierModeFun n φ *
              (starRingEnd ℂ (fourierModeFun n θ) * fourierModeFun n θ) := by rw [hconj, mul_one]
        _ = _ := by ring),
    integral_mul_const]
  congr 1
  let F : AddCircle (2 * Real.pi) → ℂ := fun z ↦ @fourier (2 * Real.pi) (-n) z * a_per z
  have hmap_int : ∫ z, F z ∂μH =
      ∫ φ, F ((φ - θ : ℝ) : AddCircle (2 * Real.pi)) ∂normalizedAngleMeasure := by
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable (by
      rw [hmp.map_eq]
      exact (map_continuous (fourier (-n))).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable a_per))]
  rw [beamFourierCoeff_eq_fourierCoeff_symm, fourierCoeff]
  simpa only [F, smul_eq_mul, mul_comm (a_per _)] using hmap_int.symm

/-- Action of $\mathcal{A}$ on Fourier modes: $\mathcal{A} e_n = 2\pi a_n e_n$. -/
@[simp, grind =] theorem beamConvOp_fourierModeBasis (a : Lp ℂ 2 normalizedAngleMeasure) (n : ℤ) :
    beamConvOp a (fourierModeBasis n) =
      ((2 * Real.pi : ℂ) * beamFourierCoeff a n) • fourierModeBasis n := by
  rw [beamConvOp_def, MeasureTheory.hilbertSchmidtIntegralCLM_eq_iff]
  filter_upwards [Measure.ae_ae_of_ae_prod (coeFn_beamConvKernel a),
    Lp.coeFn_smul ((2 * Real.pi : ℂ) * beamFourierCoeff a n) (fourierModeBasis n),
    coeFn_fourierModeBasis n] with θ hK hsmul hn
  rw [hsmul, Pi.smul_apply, hn, smul_eq_mul,
    show ∫ φ, beamConvKernel a (θ, φ) * fourierModeBasis n φ ∂normalizedAngleMeasure =
      (2 * Real.pi : ℂ) * ∫ φ, (periodicAngleEquiv.symm a)
        ((φ - θ : ℝ) : AddCircle (2 * Real.pi)) * fourierModeFun n φ ∂normalizedAngleMeasure by
      rw [← integral_const_mul]
      exact integral_congr_ae ((hK.and (coeFn_fourierModeBasis n)).mono fun φ ⟨hφK, hφn⟩ ↦ by
        dsimp only; rw [hφK, hφn, mul_assoc]),
    integral_periodicAngleEquiv_symm_sub_mul_fourierModeFun]
  ring

/-- Action of $\mathcal{A}^*$ on Fourier modes: $\mathcal{A}^* e_n = 2\pi \overline{a_n} e_n$. -/
@[simp, grind =] theorem adjoint_beamConvOp_fourierModeBasis (a : Lp ℂ 2 normalizedAngleMeasure)
    (n : ℤ) :
    (beamConvOp a).adjoint (fourierModeBasis n) =
      ((2 * Real.pi : ℂ) * starRingEnd ℂ (beamFourierCoeff a n)) • fourierModeBasis n := by
  refine fourierModeBasis.repr.injective (lp.ext (funext fun m ↦ ?_))
  change fourierModeBasis.repr ((beamConvOp a).adjoint (fourierModeBasis n)) m =
    fourierModeBasis.repr
      (((2 * Real.pi : ℂ) * starRingEnd ℂ (beamFourierCoeff a n)) • fourierModeBasis n) m
  rw [HilbertBasis.repr_apply_apply, ContinuousLinearMap.adjoint_inner_right,
    beamConvOp_fourierModeBasis, inner_smul_left, map_mul, map_mul, map_ofNat, Complex.conj_ofReal,
    HilbertBasis.repr_apply_apply, inner_smul_right]
  by_cases hmn : m = n
  · subst hmn; ring
  · rw [fourierModeBasis.orthonormal.2 hmn, mul_zero, mul_zero]

/-- Normal-operator eigenvalue identity:
$\mathcal{A}^* (\mathcal{A} e_n) = (2\pi \|a_n\|)^2 e_n$. -/
theorem adjoint_comp_beamConvOp_fourierModeBasis (a : Lp ℂ 2 normalizedAngleMeasure) (n : ℤ) :
    (beamConvOp a).adjoint (beamConvOp a (fourierModeBasis n)) =
      (((2 * Real.pi * ‖beamFourierCoeff a n‖ : ℝ) : ℂ) ^ 2) • fourierModeBasis n := by
  rw [beamConvOp_fourierModeBasis, map_smul, adjoint_beamConvOp_fourierModeBasis, smul_smul]
  congr 1
  have hmul : beamFourierCoeff a n * starRingEnd ℂ (beamFourierCoeff a n) =
      (‖beamFourierCoeff a n‖ : ℂ) ^ 2 := by
    rw [mul_comm, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]; norm_cast
  calc ((2 * Real.pi : ℂ) * beamFourierCoeff a n) *
        ((2 * Real.pi : ℂ) * starRingEnd ℂ (beamFourierCoeff a n))
      = ((2 * Real.pi : ℂ) ^ 2) *
          (beamFourierCoeff a n * starRingEnd ℂ (beamFourierCoeff a n)) := by ring
    _ = (((2 * Real.pi * ‖beamFourierCoeff a n‖ : ℝ) : ℂ) ^ 2) := by rw [hmul]; push_cast; ring

/-- Norm of $\mathcal{A} e_n$: $\|\mathcal{A} e_n\| = 2\pi \|a_n\|$. -/
theorem norm_beamConvOp_fourierModeBasis (a : Lp ℂ 2 normalizedAngleMeasure) (n : ℤ) :
    ‖beamConvOp a (fourierModeBasis n)‖ = 2 * Real.pi * ‖beamFourierCoeff a n‖ := by
  rw [beamConvOp_fourierModeBasis, norm_smul, fourierModeBasis.orthonormal.1 n, mul_one, norm_mul,
    show (2 * Real.pi : ℂ) = ↑(2 * Real.pi) by push_cast; rfl,
    Complex.norm_of_nonneg Real.two_pi_pos.le]

/-- Non-self-adjointness witness: there exists $a \in L^2([-\pi, \pi])$ such that
$(\mathcal{A})^* \ne \mathcal{A}$. -/
theorem exists_beamConvOp_adjoint_ne_self :
    ∃ a : Lp ℂ 2 normalizedAngleMeasure, (beamConvOp a).adjoint ≠ beamConvOp a := by
  refine ⟨Complex.I • fourierModeBasis (-1), fun heq ↦ ?_⟩
  have hval := DFunLike.congr_fun heq (fourierModeBasis 1)
  rw [adjoint_beamConvOp_fourierModeBasis, beamConvOp_fourierModeBasis,
    show beamFourierCoeff (Complex.I • fourierModeBasis (-1)) 1 = Complex.I by
      rw [beamFourierCoeff_def, angleInner_smul_left, ← beamFourierCoeff_def,
        beamFourierCoeff_fourierModeBasis]; simp,
    Complex.conj_I] at hval
  have hI : (-Complex.I : ℂ) = Complex.I := mul_left_cancel₀ two_pi_complex_ne_zero
    (smul_left_injective ℂ (fourierModeBasis.orthonormal.ne_zero 1) hval)
  have hIm := congrArg Complex.im hI; simp at hIm; linarith

/-- Fourier coefficients of $\mathcal{A} g$:
$\langle \mathcal{A} g, e_n \rangle = 2\pi a_n \langle g, e_n \rangle$. -/
@[simp, grind =] theorem angleInner_beamConvOp_fourierModeBasis
    (a g : Lp ℂ 2 normalizedAngleMeasure) (n : ℤ) :
    angleInner (beamConvOp a g) (fourierModeBasis n) =
      (2 * Real.pi : ℂ) * beamFourierCoeff a n * angleInner g (fourierModeBasis n) := by
  rw [angleInner_def, ← ContinuousLinearMap.adjoint_inner_left,
    adjoint_beamConvOp_fourierModeBasis, inner_smul_left, map_mul, map_mul, map_ofNat,
    Complex.conj_ofReal, RingHomCompTriple.comp_apply, RingHom.id_apply, ← angleInner_def,
    mul_assoc]

/-- Spectral diagonalization of $\mathcal{A}$:
$\mathcal{A} g = \sum_{n \in \mathbb{Z}} 2\pi a_n \langle g, e_n \rangle e_n$. -/
theorem hasSum_beamConvOp (a g : Lp ℂ 2 normalizedAngleMeasure) :
    HasSum (fun n : ℤ ↦
        ((2 * Real.pi : ℂ) * beamFourierCoeff a n * angleInner g (fourierModeBasis n)) •
          fourierModeBasis n)
      (beamConvOp a g) :=
  (fourierModeBasis.hasSum_inner_smul_apply (beamConvOp a) g).congr_fun fun n ↦ by
    rw [beamConvOp_fourierModeBasis, smul_smul, angleInner_def, mul_comm]

/-- Kernel characterization for $\mathcal{A}$: $g \in \ker \mathcal{A}$ if and only if for every
$n \in \mathbb{Z}$, either $a_n = 0$ or $\langle g, e_n \rangle = 0$. -/
theorem mem_ker_beamConvOp_iff (a g : Lp ℂ 2 normalizedAngleMeasure) :
    g ∈ (beamConvOp a).ker ↔
      ∀ n : ℤ, beamFourierCoeff a n = 0 ∨ angleInner g (fourierModeBasis n) = 0 := by
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  refine ⟨fun hg n ↦ ?_, fun h ↦ ?_⟩
  · have h0 : angleInner (beamConvOp a g) (fourierModeBasis n) = 0 := by
      rw [hg, angleInner_def, inner_zero_right]
    rw [angleInner_beamConvOp_fourierModeBasis] at h0
    exact (mul_eq_zero.mp h0).imp
      (fun h1 ↦ (mul_eq_zero.mp h1).resolve_left two_pi_complex_ne_zero) id
  · refine fourierModeBasis.repr.injective (lp.ext (funext fun n ↦ ?_))
    change fourierModeBasis.repr (beamConvOp a g) n = (fourierModeBasis.repr 0 : ℤ → ℂ) n
    rw [repr_fourierModeBasis_apply, angleInner_beamConvOp_fourierModeBasis, map_zero,
      lp.coeFn_zero, Pi.zero_apply]
    rcases h n with ha0 | hg0
    · simp [ha0]
    · simp [hg0]

/-- **Singular system of $\mathcal{A}$** indexed over `{n : ℤ // beamFourierCoeff a n ≠ 0}`:
$\{(2\pi \|a_n\|;\, e_n,\, (a_n / \|a_n\|) e_n)\}$. -/
theorem isSingularSystem_beamConvOp (a : Lp ℂ 2 normalizedAngleMeasure) :
    IsSingularSystem (beamConvOp a)
      (fun n : {n : ℤ // beamFourierCoeff a n ≠ 0} ↦ 2 * Real.pi * ‖beamFourierCoeff a n.1‖)
      (fun n : {n : ℤ // beamFourierCoeff a n ≠ 0} ↦ fourierModeBasis n.1)
      (fun n : {n : ℤ // beamFourierCoeff a n ≠ 0} ↦
        (beamFourierCoeff a n.1 / (‖beamFourierCoeff a n.1‖ : ℂ)) • fourierModeBasis n.1) where
  is_compact := isCompactOperator_beamConvOp a
  sigma_pos n := mul_pos Real.two_pi_pos (norm_pos_iff.mpr n.2)
  orthonormal_right := fourierModeBasis.orthonormal.comp _ Subtype.val_injective
  adjoint_comp_self_apply n := adjoint_comp_beamConvOp_fourierModeBasis a n.1
  ker_orthogonal_le g hg := by
    refine mem_closure_of_tendsto (fourierModeBasis.hasSum_repr g) (Eventually.of_forall fun s ↦ ?_)
    rw [SetLike.mem_coe]
    refine Submodule.sum_mem _ fun n _ ↦ ?_
    by_cases han : beamFourierCoeff a n = 0
    · have hker : fourierModeBasis n ∈ (beamConvOp a).ker := by
        rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, beamConvOp_fourierModeBasis, han,
          mul_zero, zero_smul]
      have hcoord : fourierModeBasis.repr g n = 0 := by
        rw [HilbertBasis.repr_apply_apply]
        exact inner_eq_zero_symm.mp ((Submodule.mem_orthogonal' _ _).mp hg _ hker)
      rw [hcoord, zero_smul]; exact Submodule.zero_mem _
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨n, han⟩, rfl⟩)
  left_eq n := by
    have hnorm : (‖beamFourierCoeff a n.1‖ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr n.2)
    rw [norm_beamConvOp_fourierModeBasis, beamConvOp_fourierModeBasis, smul_smul]
    congr 1; push_cast; field_simp [two_pi_complex_ne_zero, hnorm]

/-- Full $\mathbb{Z}$-indexed singular system of $\mathcal{A}$ when all Fourier coefficients $a_n$
are nonzero. -/
theorem isSingularSystem_beamConvOp_of_forall_ne_zero {a : Lp ℂ 2 normalizedAngleMeasure}
    (ha : ∀ n : ℤ, beamFourierCoeff a n ≠ 0) :
    IsSingularSystem (beamConvOp a) (fun n : ℤ ↦ 2 * Real.pi * ‖beamFourierCoeff a n‖)
      fourierModeBasis
      (fun n : ℤ ↦ (beamFourierCoeff a n / (‖beamFourierCoeff a n‖ : ℂ)) • fourierModeBasis n) where
  is_compact := isCompactOperator_beamConvOp a
  sigma_pos n := mul_pos Real.two_pi_pos (norm_pos_iff.mpr (ha n))
  orthonormal_right := fourierModeBasis.orthonormal
  adjoint_comp_self_apply n := adjoint_comp_beamConvOp_fourierModeBasis a n
  ker_orthogonal_le := fourierModeBasis.dense_span.symm ▸ le_top
  left_eq n := by
    have hnorm : (‖beamFourierCoeff a n‖ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (ha n))
    rw [norm_beamConvOp_fourierModeBasis, beamConvOp_fourierModeBasis, smul_smul]
    congr 1; push_cast; field_simp [two_pi_complex_ne_zero, hnorm]

/-! ### Picard condition, Fourier pseudoinverse series, and truncated SVD -/

/-- **Picard condition** for least-squares solvability of $\mathcal{A} g = m$:
$\sum_{a_n \ne 0} (\|\langle m, e_n \rangle\| / \|a_n\|)^2 < \infty$. -/
@[expose] def PicardCondition (a m : Lp ℂ 2 normalizedAngleMeasure) : Prop :=
  Summable fun n : {n : ℤ // beamFourierCoeff a n ≠ 0} ↦
    (‖angleInner m (fourierModeBasis n.1)‖ / ‖beamFourierCoeff a n.1‖) ^ 2

theorem picardCondition_def (a m : Lp ℂ 2 normalizedAngleMeasure) :
    PicardCondition a m = Summable (fun n : {n : ℤ // beamFourierCoeff a n ≠ 0} ↦
      (‖angleInner m (fourierModeBasis n.1)‖ / ‖beamFourierCoeff a n.1‖) ^ 2) := rfl

/-- When all $a_n \ne 0$, `PicardCondition a m` is equivalent to summability over $\mathbb{Z}$. -/
theorem picardCondition_iff_of_forall_ne_zero {a m : Lp ℂ 2 normalizedAngleMeasure}
    (ha : ∀ n : ℤ, beamFourierCoeff a n ≠ 0) :
    PicardCondition a m ↔
      Summable (fun n : ℤ ↦ (‖angleInner m (fourierModeBasis n)‖ / ‖beamFourierCoeff a n‖) ^ 2) :=
  (Equiv.subtypeUnivEquiv ha).summable_iff (f := fun n : ℤ ↦
    (‖angleInner m (fourierModeBasis n)‖ / ‖beamFourierCoeff a n‖) ^ 2)

private lemma picardCondition_iff_singularSystem_summable (a m : Lp ℂ 2 normalizedAngleMeasure) :
    PicardCondition a m ↔ Summable (fun n : {n : ℤ // beamFourierCoeff a n ≠ 0} ↦
      (‖⟪(beamFourierCoeff a n.1 / (‖beamFourierCoeff a n.1‖ : ℂ)) • fourierModeBasis n.1,
          m⟫_ℂ‖ / (2 * Real.pi * ‖beamFourierCoeff a n.1‖)) ^ 2) := by
  have hpi2 : (2 * Real.pi) ^ 2 ≠ 0 := pow_ne_zero 2 Real.two_pi_pos.ne'
  have hterm : ∀ n : {n : ℤ // beamFourierCoeff a n ≠ 0},
      (‖⟪(beamFourierCoeff a n.1 / (‖beamFourierCoeff a n.1‖ : ℂ)) • fourierModeBasis n.1, m⟫_ℂ‖ /
        (2 * Real.pi * ‖beamFourierCoeff a n.1‖)) ^ 2 =
      ((2 * Real.pi) ^ 2)⁻¹ *
        ((‖angleInner m (fourierModeBasis n.1)‖ / ‖beamFourierCoeff a n.1‖) ^ 2) := fun n ↦ by
    have hnorm : ‖beamFourierCoeff a n.1‖ ≠ 0 := norm_ne_zero_iff.mpr n.2
    rw [inner_smul_left, norm_mul, RCLike.norm_conj, norm_div, Complex.norm_real, norm_norm,
      div_self hnorm, one_mul, ← angleInner_def]
    field_simp [Real.two_pi_pos.ne', hnorm]
  rw [picardCondition_def]; simp_rw [hterm]
  exact ⟨fun h ↦ h.mul_left _,
    fun h ↦ (h.mul_left ((2 * Real.pi) ^ 2)).congr fun _ ↦ mul_inv_cancel_left₀ hpi2 _⟩

/-- **Fourier pseudoinverse series** representing $\mathcal{A}^\dagger m$:
$\sum_{a_n \ne 0} \frac{1}{2\pi} \frac{\langle m, e_n \rangle}{a_n} e_n$. -/
@[expose] def beamPseudoinverse (a m : Lp ℂ 2 normalizedAngleMeasure) :
    Lp ℂ 2 normalizedAngleMeasure :=
  ∑' n : {n : ℤ // beamFourierCoeff a n ≠ 0},
    (((2 * Real.pi : ℂ)⁻¹) * (angleInner m (fourierModeBasis n.1) / beamFourierCoeff a n.1)) •
      fourierModeBasis n.1

theorem beamPseudoinverse_def (a m : Lp ℂ 2 normalizedAngleMeasure) :
    beamPseudoinverse a m = ∑' n : {n : ℤ // beamFourierCoeff a n ≠ 0},
      (((2 * Real.pi : ℂ)⁻¹) * (angleInner m (fourierModeBasis n.1) / beamFourierCoeff a n.1)) •
        fourierModeBasis n.1 := rfl

private lemma singularSystem_term_eq_beamPseudoinverse_term (a m : Lp ℂ 2 normalizedAngleMeasure)
    (n : {n : ℤ // beamFourierCoeff a n ≠ 0}) :
    (((2 * Real.pi * ‖beamFourierCoeff a n.1‖ : ℝ) : ℂ)⁻¹ *
        ⟪(beamFourierCoeff a n.1 / (‖beamFourierCoeff a n.1‖ : ℂ)) • fourierModeBasis n.1, m⟫_ℂ) •
      fourierModeBasis n.1 =
    (((2 * Real.pi : ℂ)⁻¹) * (angleInner m (fourierModeBasis n.1) / beamFourierCoeff a n.1)) •
      fourierModeBasis n.1 := by
  congr 1
  have han : beamFourierCoeff a n.1 ≠ 0 := n.2
  have hnorm : (‖beamFourierCoeff a n.1‖ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr n.2)
  have hconj_mul : starRingEnd ℂ (beamFourierCoeff a n.1) * beamFourierCoeff a n.1 =
      (‖beamFourierCoeff a n.1‖ : ℂ) ^ 2 := by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]; norm_cast
  rw [inner_smul_left, map_div₀, Complex.conj_ofReal, ← angleInner_def]; push_cast
  apply mul_right_cancel₀ han
  calc ((2 * ↑Real.pi * ↑‖beamFourierCoeff a n.1‖)⁻¹ *
          ((starRingEnd ℂ) (beamFourierCoeff a n.1) / ↑‖beamFourierCoeff a n.1‖ *
            angleInner m (fourierModeBasis n.1))) * beamFourierCoeff a n.1
      = (2 * ↑Real.pi)⁻¹ * angleInner m (fourierModeBasis n.1) *
          (((starRingEnd ℂ) (beamFourierCoeff a n.1) * beamFourierCoeff a n.1) /
            (↑‖beamFourierCoeff a n.1‖ ^ 2)) := by field_simp [two_pi_complex_ne_zero, hnorm]
    _ = (2 * ↑Real.pi)⁻¹ * angleInner m (fourierModeBasis n.1) := by
          rw [hconj_mul, div_self (pow_ne_zero 2 hnorm), mul_one]
    _ = ((2 * ↑Real.pi)⁻¹ * (angleInner m (fourierModeBasis n.1) / beamFourierCoeff a n.1)) *
          beamFourierCoeff a n.1 := by field_simp [two_pi_complex_ne_zero, han]

/-- Least-squares solvability criterion for $\mathcal{A} g = m$: a least-squares solution exists
if and only if `PicardCondition a m` holds. -/
theorem exists_isLeastSquaresSolution_beamConvOp_iff (a m : Lp ℂ 2 normalizedAngleMeasure) :
    (∃ g : Lp ℂ 2 normalizedAngleMeasure, IsLeastSquaresSolution (beamConvOp a) m g) ↔
      PicardCondition a m := by
  rw [(isSingularSystem_beamConvOp a).exists_isLeastSquaresSolution_iff m,
    picardCondition_iff_singularSystem_summable]

/-- Unconditional convergence of the Fourier pseudoinverse series under `PicardCondition a m`. -/
theorem hasSum_beamPseudoinverse {a m : Lp ℂ 2 normalizedAngleMeasure} (hP : PicardCondition a m) :
    HasSum (fun n : {n : ℤ // beamFourierCoeff a n ≠ 0} ↦
        (((2 * Real.pi : ℂ)⁻¹) * (angleInner m (fourierModeBasis n.1) / beamFourierCoeff a n.1)) •
          fourierModeBasis n.1) (beamPseudoinverse a m) := by
  have hsum := (isSingularSystem_beamConvOp a).hasSum_bestApprox
    ((picardCondition_iff_singularSystem_summable a m).mp hP)
  simp_rw [singularSystem_term_eq_beamPseudoinverse_term] at hsum
  rwa [← beamPseudoinverse_def] at hsum

/-- **Best-approximate Fourier inversion theorem**: under `PicardCondition a m`,
`beamPseudoinverse a m` is the unique best-approximate solution of $\mathcal{A} g = m$. -/
theorem isBestApproxSolution_beamPseudoinverse {a m : Lp ℂ 2 normalizedAngleMeasure}
    (hP : PicardCondition a m) :
    IsBestApproxSolution (beamConvOp a) m (beamPseudoinverse a m) ∧
      ∀ g' : Lp ℂ 2 normalizedAngleMeasure,
        IsBestApproxSolution (beamConvOp a) m g' → g' = beamPseudoinverse a m := by
  have hbest := (isSingularSystem_beamConvOp a).isBestApproxSolution_tsum
    ((picardCondition_iff_singularSystem_summable a m).mp hP)
  simp_rw [singularSystem_term_eq_beamPseudoinverse_term, ← beamPseudoinverse_def] at hbest
  exact hbest

/-- Full $\mathbb{Z}$-indexed Fourier pseudoinverse series when all $a_n \ne 0$. -/
theorem hasSum_beamPseudoinverse_of_forall_ne_zero {a m : Lp ℂ 2 normalizedAngleMeasure}
    (ha : ∀ n : ℤ, beamFourierCoeff a n ≠ 0)
    (hP : Summable fun n : ℤ ↦
      (‖angleInner m (fourierModeBasis n)‖ / ‖beamFourierCoeff a n‖) ^ 2) :
    HasSum (fun n : ℤ ↦
        (((2 * Real.pi : ℂ)⁻¹) * (angleInner m (fourierModeBasis n) / beamFourierCoeff a n)) •
          fourierModeBasis n) (beamPseudoinverse a m) :=
  (Equiv.subtypeUnivEquiv ha).hasSum_iff.mp
    (hasSum_beamPseudoinverse ((picardCondition_iff_of_forall_ne_zero ha).mpr hP))

/-- **Full $\mathbb{Z}$-indexed best-approximate Fourier inversion theorem**: when all $a_n \ne 0$
and $\sum_{n \in \mathbb{Z}} (\|\langle m, e_n \rangle\| / \|a_n\|)^2 < \infty$, the series
$\sum_{n \in \mathbb{Z}} \frac{1}{2\pi} \frac{\langle m, e_n \rangle}{a_n} e_n$ is the unique
best-approximate solution of $\mathcal{A} g = m$. -/
theorem isBestApproxSolution_beamPseudoinverse_of_forall_ne_zero
    {a m : Lp ℂ 2 normalizedAngleMeasure} (ha : ∀ n : ℤ, beamFourierCoeff a n ≠ 0)
    (hP : Summable fun n : ℤ ↦
      (‖angleInner m (fourierModeBasis n)‖ / ‖beamFourierCoeff a n‖) ^ 2) :
    IsBestApproxSolution (beamConvOp a) m
      (∑' n : ℤ, (((2 * Real.pi : ℂ)⁻¹) *
        (angleInner m (fourierModeBasis n) / beamFourierCoeff a n)) • fourierModeBasis n) ∧
      ∀ g' : Lp ℂ 2 normalizedAngleMeasure, IsBestApproxSolution (beamConvOp a) m g' →
        g' = ∑' n : ℤ, (((2 * Real.pi : ℂ)⁻¹) *
          (angleInner m (fourierModeBasis n) / beamFourierCoeff a n)) • fourierModeBasis n := by
  rw [(hasSum_beamPseudoinverse_of_forall_ne_zero ha hP).tsum_eq]
  exact isBestApproxSolution_beamPseudoinverse ((picardCondition_iff_of_forall_ne_zero ha).mpr hP)

/-- Noiseless data `m = beamConvOp a g` always satisfy `PicardCondition a (beamConvOp a g)`. -/
theorem picardCondition_beamConvOp (a g : Lp ℂ 2 normalizedAngleMeasure) :
    PicardCondition a (beamConvOp a g) :=
  (exists_isLeastSquaresSolution_beamConvOp_iff a (beamConvOp a g)).mp
    ⟨g, fun _ ↦ by rw [sub_self, norm_zero]; exact norm_nonneg _⟩

/-- **Exact noiseless recovery**: if $a_n \ne 0$ for all $n \in \mathbb{Z}$, then
$\mathcal{A}^\dagger (\mathcal{A} g) = g$ for all $g \in L^2([-\pi, \pi])$. -/
theorem beamPseudoinverse_beamConvOp {a : Lp ℂ 2 normalizedAngleMeasure}
    (ha : ∀ n : ℤ, beamFourierCoeff a n ≠ 0) (g : Lp ℂ 2 normalizedAngleMeasure) :
    beamPseudoinverse a (beamConvOp a g) = g := by
  have hg_mem : g ∈ (beamConvOp a).kerᗮ := by
    rw [Submodule.mem_orthogonal']; intro x hx
    have hx0 : x = 0 := fourierModeBasis.repr.injective (lp.ext (funext fun n ↦ by
      change fourierModeBasis.repr x n = (fourierModeBasis.repr 0 : ℤ → ℂ) n
      rw [repr_fourierModeBasis_apply, map_zero, lp.coeFn_zero, Pi.zero_apply]
      exact ((mem_ker_beamConvOp_iff a x).mp hx n).resolve_left (ha n)))
    rw [hx0, inner_zero_right]
  exact ((isBestApproxSolution_beamPseudoinverse (picardCondition_beamConvOp a g)).2 g
    ((isBestApproxSolution_iff_mem_ker_orthogonal _ _ g).mpr
      ⟨fun _ ↦ by rw [sub_self, norm_zero]; exact norm_nonneg _, hg_mem⟩)).symm

/-- **Truncated singular value decomposition (TSVD)**:
$\mathcal{A}^\dagger_N m = \frac{1}{2\pi} \sum_{n = -N,\, a_n \ne 0}^{N}
\frac{\langle m, e_n \rangle}{a_n} e_n$ in $L^2([-\pi, \pi])$. -/
def beamTsvd (a m : Lp ℂ 2 normalizedAngleMeasure) (N : ℕ) : Lp ℂ 2 normalizedAngleMeasure :=
  ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
    if beamFourierCoeff a n ≠ 0 then
      (((2 * Real.pi : ℂ)⁻¹) * (angleInner m (fourierModeBasis n) / beamFourierCoeff a n)) •
        fourierModeBasis n else 0

theorem beamTsvd_def (a m : Lp ℂ 2 normalizedAngleMeasure) (N : ℕ)
    [DecidablePred (fun n : ℤ ↦ beamFourierCoeff a n ≠ 0)] :
    beamTsvd a m N =
      ∑ n ∈ (Finset.Icc (-(N : ℤ)) (N : ℤ)).filter (fun n ↦ beamFourierCoeff a n ≠ 0),
        (((2 * Real.pi : ℂ)⁻¹) * (angleInner m (fourierModeBasis n) / beamFourierCoeff a n)) •
          fourierModeBasis n := by
  unfold beamTsvd; rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> rfl

/-- Unfiltered sum form of `beamTsvd` when $a_n \ne 0$ on $[-N, N]$. -/
theorem beamTsvd_eq_sum_Icc {a m : Lp ℂ 2 normalizedAngleMeasure} {N : ℕ}
    (ha : ∀ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), beamFourierCoeff a n ≠ 0) :
    beamTsvd a m N = ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      (((2 * Real.pi : ℂ)⁻¹) * (angleInner m (fourierModeBasis n) / beamFourierCoeff a n)) •
        fourierModeBasis n := by
  classical rw [beamTsvd_def, Finset.filter_true_of_mem ha]

/-- **Norm contraction for noiseless truncated SVD**:
$\|\mathcal{A}^\dagger_N (\mathcal{A} g)\| \le \|g\|$ for all $a, g \in L^2([-\pi, \pi])$ and
$N \in \mathbb{N}$. -/
theorem norm_beamTsvd_beamConvOp_le (a g : Lp ℂ 2 normalizedAngleMeasure) (N : ℕ) :
    ‖beamTsvd a (beamConvOp a g) N‖ ≤ ‖g‖ := by
  classical
  let s : Finset ℤ := (Finset.Icc (-(N : ℤ)) (N : ℤ)).filter (fun n ↦ beamFourierCoeff a n ≠ 0)
  have heq : beamTsvd a (beamConvOp a g) N =
      ∑ n ∈ s, ⟪fourierModeBasis n, g⟫_ℂ • fourierModeBasis n := by
    rw [beamTsvd_def]; refine Finset.sum_congr rfl fun n hn ↦ ?_
    have han : beamFourierCoeff a n ≠ 0 := (Finset.mem_filter.mp hn).2
    rw [angleInner_beamConvOp_fourierModeBasis, angleInner_def]; congr 1
    field_simp [two_pi_complex_ne_zero, han]
  rw [heq]
  have hsq_c : ((‖∑ n ∈ s, ⟪fourierModeBasis n, g⟫_ℂ • fourierModeBasis n‖ : ℂ) ^ 2) =
      ↑(∑ n ∈ s, ‖⟪fourierModeBasis n, g⟫_ℂ‖ ^ 2) :=
    (inner_self_eq_norm_sq_to_K (𝕜 := ℂ)
      (∑ n ∈ s, ⟪fourierModeBasis n, g⟫_ℂ • fourierModeBasis n)).symm.trans <| by
      rw [fourierModeBasis.orthonormal.inner_sum (fun n ↦ ⟪fourierModeBasis n, g⟫_ℂ)
        (fun n ↦ ⟪fourierModeBasis n, g⟫_ℂ) s, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
  have hsq : ‖∑ n ∈ s, ⟪fourierModeBasis n, g⟫_ℂ • fourierModeBasis n‖ ^ 2 =
      ∑ n ∈ s, ‖⟪fourierModeBasis n, g⟫_ℂ‖ ^ 2 := by exact_mod_cast hsq_c
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp
    (hsq.trans_le (fourierModeBasis.orthonormal.sum_inner_products_le (s := s) g))

/-- **Convergence of TSVD to the best-approximate solution**: under `PicardCondition a m`,
$\mathcal{A}^\dagger_N m \to \mathcal{A}^\dagger m$ in $L^2([-\pi, \pi])$ as $N \to \infty$. -/
theorem tendsto_beamTsvd_beamPseudoinverse {a m : Lp ℂ 2 normalizedAngleMeasure}
    (hP : PicardCondition a m) :
    Tendsto (fun N : ℕ ↦ beamTsvd a m N) atTop (𝓝 (beamPseudoinverse a m)) := by
  classical
  let S : ℕ → Finset {n : ℤ // beamFourierCoeff a n ≠ 0} := fun N ↦
    (Finset.Icc (-(N : ℤ)) (N : ℤ)).subtype (fun n ↦ beamFourierCoeff a n ≠ 0)
  have hS_atTop : Tendsto S atTop atTop := tendsto_atTop_atTop.mpr fun F ↦
    ⟨F.sup (fun x ↦ x.1.natAbs), fun N hN x hx ↦ by
      rw [Finset.mem_subtype, Finset.mem_Icc]
      have hx_le := le_trans (Finset.le_sup (f := fun y : {n : ℤ // _} ↦ y.1.natAbs) hx) hN
      omega⟩
  refine ((hasSum_beamPseudoinverse hP).comp hS_atTop).congr fun N ↦ ?_
  dsimp only [Function.comp_apply, S]; rw [beamTsvd_def]
  exact Finset.sum_subtype_eq_sum_filter fun n : ℤ ↦
    (((2 * Real.pi : ℂ)⁻¹) * (angleInner m (fourierModeBasis n) / beamFourierCoeff a n)) •
      fourierModeBasis n

/-- **Noiseless TSVD convergence**: if $a_n \ne 0$ for all $n \in \mathbb{Z}$, then
$\mathcal{A}^\dagger_N (\mathcal{A} g) \to g$ in $L^2([-\pi, \pi])$ as $N \to \infty$. -/
theorem beamTsvd_beamConvOp {a : Lp ℂ 2 normalizedAngleMeasure}
    (ha : ∀ n : ℤ, beamFourierCoeff a n ≠ 0) (g : Lp ℂ 2 normalizedAngleMeasure) :
    Tendsto (fun N : ℕ ↦ beamTsvd a (beamConvOp a g) N) atTop (𝓝 g) := by
  simpa only [beamPseudoinverse_beamConvOp ha g] using
    tendsto_beamTsvd_beamPseudoinverse (picardCondition_beamConvOp a g)

/-- Pointwise trigonometric polynomial representative of $\mathcal{A}^\dagger_N m$ on
$\mathbb{R}$. -/
def beamTsvdFun (a m : Lp ℂ 2 normalizedAngleMeasure) (N : ℕ) (φ : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
    if beamFourierCoeff a n ≠ 0 then
      ((2 * Real.pi : ℂ)⁻¹) * (angleInner m (fourierModeBasis n) / beamFourierCoeff a n) *
        fourierModeFun n φ else 0

theorem beamTsvdFun_def (a m : Lp ℂ 2 normalizedAngleMeasure) (N : ℕ) (φ : ℝ)
    [DecidablePred (fun n : ℤ ↦ beamFourierCoeff a n ≠ 0)] :
    beamTsvdFun a m N φ =
      ∑ n ∈ (Finset.Icc (-(N : ℤ)) (N : ℤ)).filter (fun n ↦ beamFourierCoeff a n ≠ 0),
        ((2 * Real.pi : ℂ)⁻¹) * (angleInner m (fourierModeBasis n) / beamFourierCoeff a n) *
          fourierModeFun n φ := by
  unfold beamTsvdFun; rw [Finset.sum_filter]
  exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> rfl

/-- Unfiltered sum form of `beamTsvdFun` when $a_n \ne 0$ on $[-N, N]$. -/
theorem beamTsvdFun_eq_sum_Icc {a m : Lp ℂ 2 normalizedAngleMeasure} {N : ℕ}
    (ha : ∀ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), beamFourierCoeff a n ≠ 0) (φ : ℝ) :
    beamTsvdFun a m N φ = ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      ((2 * Real.pi : ℂ)⁻¹) * (angleInner m (fourierModeBasis n) / beamFourierCoeff a n) *
        fourierModeFun n φ := by
  classical rw [beamTsvdFun_def, Finset.filter_true_of_mem ha]

private lemma coeFn_finset_sum_angleLp {ι : Type*} (s : Finset ι)
    (F : ι → Lp ℂ 2 normalizedAngleMeasure) (f : ι → ℝ → ℂ)
    (hF : ∀ i ∈ s, (F i : ℝ → ℂ) =ᵐ[normalizedAngleMeasure] f i) :
    ((∑ i ∈ s, F i : Lp ℂ 2 normalizedAngleMeasure) : ℝ → ℂ) =ᵐ[normalizedAngleMeasure]
      fun φ ↦ ∑ i ∈ s, f i φ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero ℂ 2 normalizedAngleMeasure] with φ h0
    simpa only [Finset.sum_empty, Pi.zero_apply] using h0
  | insert k t hkt ih =>
    filter_upwards [Lp.coeFn_add (F k) (∑ i ∈ t, F i), hF k (Finset.mem_insert_self k t),
      ih (fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))] with φ hadd hφk hφt
    rw [Finset.sum_insert hkt, Finset.sum_insert hkt]
    exact hadd.trans (by rw [Pi.add_apply, hφk, hφt])

/-- `beamTsvd a m N` agrees almost everywhere on $[-\pi, \pi]$ with `beamTsvdFun a m N`. -/
theorem coeFn_beamTsvd (a m : Lp ℂ 2 normalizedAngleMeasure) (N : ℕ) :
    (beamTsvd a m N : ℝ → ℂ) =ᵐ[normalizedAngleMeasure] beamTsvdFun a m N := by
  classical
  let c : ℤ → ℂ := fun n ↦
    ((2 * Real.pi : ℂ)⁻¹) * (angleInner m (fourierModeBasis n) / beamFourierCoeff a n)
  rw [beamTsvd_def]
  refine (coeFn_finset_sum_angleLp _ (fun n ↦ c n • fourierModeBasis n)
    (fun n φ ↦ c n * fourierModeFun n φ) fun n _ ↦ ?_).trans
    (.of_forall fun φ ↦ (beamTsvdFun_def a m N φ).symm)
  filter_upwards [Lp.coeFn_smul (c n) (fourierModeBasis n), coeFn_fourierModeBasis n]
    with φ hsmul hn
  rw [hsmul, Pi.smul_apply, hn, smul_eq_mul]

/-- `beamTsvdFun a m N` is $2\pi$-periodic on $\mathbb{R}$. -/
theorem periodic_beamTsvdFun (a m : Lp ℂ 2 normalizedAngleMeasure) (N : ℕ) :
    Function.Periodic (beamTsvdFun a m N) (2 * Real.pi) := by
  classical intro φ; simp only [beamTsvdFun_def, periodic_fourierModeFun _ φ]

/-- The pointwise TSVD reconstruction `beamTsvdFun a m N` is smooth ($C^\infty$) on $\mathbb{R}$. -/
theorem contDiff_beamTsvdFun (a m : Lp ℂ 2 normalizedAngleMeasure) (N : ℕ) :
    ContDiff ℝ ∞ (beamTsvdFun a m N) := by
  classical
  rw [show beamTsvdFun a m N = fun φ ↦
      ∑ n ∈ (Finset.Icc (-(N : ℤ)) (N : ℤ)).filter (fun n ↦ beamFourierCoeff a n ≠ 0),
        ((2 * Real.pi : ℂ)⁻¹) * (angleInner m (fourierModeBasis n) / beamFourierCoeff a n) *
          fourierModeFun n φ from funext fun φ ↦ beamTsvdFun_def a m N φ]
  exact ContDiff.sum fun n _ ↦ contDiff_const.mul (contDiff_fourierModeFun n)

end BeamConvOperator

end Papers.arxiv_2403_16835
