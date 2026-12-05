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

public import Papers.arxiv_2403_16835.Defs

import PaperLib.Analysis.RadonTransform.AbelBetaKernel
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Count

/-!
# Frequency Coverage Geometry, Jacobian Determinant, and Banach Indicatrix

Formalizes the geometric and measure-theoretic foundations of two-step backpropagation in
Section 2.5 and Section 3.2 of Kirisits, Naujoks, and Scherzer,
*Diffraction Tomography for a Generalized Incident Field* (`arXiv:2403.16835v1`):

* Vertical wavenumber `kappa` and planar wave vector `waveVec`, upper open semicircle
  parametrization, and Lebesgue integrability of `(kappa k₀ ·)⁻¹` on `(-k₀, k₀)`.
* Frequency-angle domain `freqAngleDomain`, frequency-coverage map `freqCoverageMap`, semicircular
  angular slices, and Euclidean radius bound `2 * k₀`.
* Measure-preserving continuous linear equivalence `prodEquivEuclideanFinTwo` between `ℝ × ℝ` and
  `EuclideanSpace ℝ (Fin 2)`, explicit Jacobian matrix `jacobianMatrixFreqCoverage`, Jacobian
  determinant `jacobianDetFreqCoverage`, Fréchet differentiability, and absolute integrability over
  `freqAngleDomain`.
* Banach indicatrix `banachIndicatrix`, counting-measure bridge, orthogonal rotation `perpVec2D`,
  two-circle intersection candidates `candidateAPlus`, `candidateBPlus`, `candidateAMinus`,
  `candidateBMinus`, level-set regions `levelSetA1` and `levelSetA2`, and the exact pointwise
  multiplicity trichotomy on `freqCoverageMap k₀ '' freqAngleDomain k₀`.
* Three-piece open injective decomposition (`freqAngleUpperLeft`, `freqAngleUpperRight`,
  `freqAngleLower`) up to Lebesgue null sets in both domain and codomain, the almost-everywhere
  multiplicity law on `freqAngleDomain`, and the Banach-indicatrix Bochner change-of-variables
  formula on `freqCoverageMap k₀ '' freqAngleDomain k₀`.

## Main declarations

* `Papers.arxiv_2403_16835.kappa`, `Papers.arxiv_2403_16835.waveVec`,
  `Papers.arxiv_2403_16835.integrableOn_inv_kappa_Ioo`,
  `Papers.arxiv_2403_16835.bijOn_waveVec_Ioo`,
  `Papers.arxiv_2403_16835.bijOn_smul_unitCircleParam_Ico`
* `Papers.arxiv_2403_16835.freqAngleDomain`, `Papers.arxiv_2403_16835.freqCoverageMap`,
  `Papers.arxiv_2403_16835.norm_freqCoverageMap_le`,
  `Papers.arxiv_2403_16835.image_freqCoverageMap_slice`
* `Papers.arxiv_2403_16835.prodEquivEuclideanFinTwo`,
  `Papers.arxiv_2403_16835.measurePreserving_prodEquivEuclideanFinTwo`,
  `Papers.arxiv_2403_16835.jacobianMatrixFreqCoverage`,
  `Papers.arxiv_2403_16835.jacobianDetFreqCoverage`,
  `Papers.arxiv_2403_16835.hasFDerivAt_freqCoverageMap`,
  `Papers.arxiv_2403_16835.det_fderivFreqCoverageEuclidean`,
  `Papers.arxiv_2403_16835.integrableOn_abs_jacobianDetFreqCoverage`
* `Papers.arxiv_2403_16835.banachIndicatrix`,
  `Papers.arxiv_2403_16835.count_preimage_freqCoverageMap_eq_banachIndicatrix`,
  `Papers.arxiv_2403_16835.perpVec2D`, `Papers.arxiv_2403_16835.candidateAPlus`,
  `Papers.arxiv_2403_16835.candidateBPlus`, `Papers.arxiv_2403_16835.candidateAMinus`,
  `Papers.arxiv_2403_16835.candidateBMinus`, `Papers.arxiv_2403_16835.levelSetA1`,
  `Papers.arxiv_2403_16835.levelSetA2`, `Papers.arxiv_2403_16835.banachIndicatrix_trichotomy`
* `Papers.arxiv_2403_16835.freqAngleUpperLeft`, `Papers.arxiv_2403_16835.freqAngleUpperRight`,
  `Papers.arxiv_2403_16835.freqAngleLower`,
  `Papers.arxiv_2403_16835.ae_banachIndicatrix_freqCoverageMap`,
  `Papers.arxiv_2403_16835.integral_image_freqCoverageMap`

## Source correspondence

* `arXiv:2403.16835v1`, Section 2.5:
  * `\eqref{def:kappa}`, `\eqref{def:h}` (`forward_model.tex:125-132`): `kappa`, `kappa_pos`,
    `sq_kappa`, `hasDerivAt_kappa`, `integrableOn_inv_kappa_Ioo`, `waveVec`, `norm_waveVec`.
* `arXiv:2403.16835v1`, Section 3.2:
  * `\eqref{eq:T}`, `\eqref{eq:frequency_coverage}` (`inversion.tex:117-138`): `freqAngleDomain`,
    `freqCoverageMap`, `norm_freqCoverageMap_le`, `image_freqCoverageMap_slice`.
  * `\eqref{eq:jacobian}` (`inversion.tex:243-257`): `prodEquivEuclideanFinTwo`,
    `jacobianMatrixFreqCoverage`, `jacobianDetFreqCoverage`, `hasFDerivAt_freqCoverageMap`,
    `det_fderivFreqCoverageEuclidean`, `integrableOn_abs_jacobianDetFreqCoverage`,
    `integral_image_freqCoverageMap`.
  * `\label{lem:Card}`, `\eqref{eq:ab}`, `\eqref{eq:A1}`, `\eqref{eq:A2}`
    (`inversion.tex:277-335`): `banachIndicatrix`, `perpVec2D`, `candidateAPlus`, `candidateBPlus`,
    `candidateAMinus`, `candidateBMinus`, `norm_eq_and_sub_eq_iff_candidate`, `levelSetA1`,
    `levelSetA2`, `candidateAPlus_one_pos_iff_mem_levelSetA1`,
    `candidateAMinus_one_pos_iff_mem_levelSetA2`, `banachIndicatrix_trichotomy`,
    `freqAngleUpperLeft`, `freqAngleUpperRight`, `freqAngleLower`,
    `ae_banachIndicatrix_freqCoverageMap`.

## Formalization Notes

None.
-/

public section
noncomputable section
namespace Papers.arxiv_2403_16835

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ENNReal Real RealInnerProductSpace

/-! ### 1. Vertical Wavenumber, Wave Vector, and Semicircle Parametrizations -/

section WaveVector

/-- Vertical wavenumber `κ(k) = √(k₀² - k²)` associated with ambient wavenumber `k₀` and
horizontal spatial frequency `k`. -/
def kappa (k₀ k : ℝ) : ℝ := Real.sqrt (k₀ ^ 2 - k ^ 2)

lemma kappa_def (k₀ k : ℝ) : kappa k₀ k = Real.sqrt (k₀ ^ 2 - k ^ 2) := by rfl

/-- Nonnegativity `0 ≤ κ(k)` for all `k₀, k ∈ ℝ`. -/
theorem kappa_nonneg (k₀ k : ℝ) : 0 ≤ kappa k₀ k := Real.sqrt_nonneg _

@[simp, grind =]
theorem kappa_neg (k₀ k : ℝ) : kappa k₀ (-k) = kappa k₀ k := by simp [kappa_def]

/-- Strict positivity `0 < κ(k)` on the propagating frequency interval `(-k₀, k₀)`. -/
theorem kappa_pos {k₀ k : ℝ} (hk : k ∈ Set.Ioo (-k₀) k₀) : 0 < kappa k₀ k := by
  have hk₀ : 0 < k₀ := by linarith [hk.1, hk.2]
  exact Real.sqrt_pos.mpr (sub_pos.mpr
    (sq_lt_sq.mpr (by rw [abs_of_pos hk₀, abs_lt]; exact ⟨hk.1, hk.2⟩)))

/-- Algebraic identity `κ(k)² = k₀² - k²` whenever `|k| ≤ |k₀|`. -/
theorem sq_kappa {k₀ k : ℝ} (hk : |k| ≤ |k₀|) : kappa k₀ k ^ 2 = k₀ ^ 2 - k ^ 2 :=
  Real.sq_sqrt (sub_nonneg.mpr (sq_le_sq.mpr hk))

/-- Algebraic identity `κ(k)² = k₀² - k²` for `0 ≤ k₀` and `|k| ≤ k₀`. -/
theorem sq_kappa_of_abs_le {k₀ k : ℝ} (hk₀ : 0 ≤ k₀) (hk : |k| ≤ k₀) :
    kappa k₀ k ^ 2 = k₀ ^ 2 - k ^ 2 :=
  sq_kappa (hk.trans_eq (abs_of_nonneg hk₀).symm)

theorem continuous_kappa (k₀ : ℝ) : Continuous (kappa k₀) := by unfold kappa; fun_prop

/-- Derivative `κ'(k) = -k / κ(k)` on `(-k₀, k₀)`. -/
theorem hasDerivAt_kappa {k₀ k : ℝ} (hk : k ∈ Set.Ioo (-k₀) k₀) :
    HasDerivAt (kappa k₀) (-(k / kappa k₀ k)) k := by
  have hpos : 0 < k₀ ^ 2 - k ^ 2 := Real.sqrt_pos.mp (kappa_pos hk)
  have hd : HasDerivAt (fun x : ℝ ↦ Real.sqrt (k₀ ^ 2 - x ^ 2))
      ((0 - 2 * k ^ (2 - 1)) / (2 * Real.sqrt (k₀ ^ 2 - k ^ 2))) k :=
    ((hasDerivAt_const k (k₀ ^ 2)).sub (hasDerivAt_pow 2 k)).sqrt hpos.ne'
  refine hd.congr_deriv ?_
  rw [kappa_def]; ring

/-- Lebesgue integrability of `(κ(k))⁻¹ = (k₀² - k²)^(-1/2)` over `(-k₀, k₀)` for `0 < k₀`. -/
theorem integrableOn_inv_kappa_Ioo {k₀ : ℝ} (hk₀ : 0 < k₀) :
    IntegrableOn (fun k ↦ (kappa k₀ k)⁻¹) (Set.Ioo (-k₀) k₀) volume := by
  refine (MeasureTheory.integrableOn_Ioo_symm_abelBetaKernel hk₀).congr_fun (fun k hk ↦ ?_)
    measurableSet_Ioo
  have hpos : 0 ≤ k₀ ^ 2 - k ^ 2 := le_of_lt (Real.sqrt_pos.mp (kappa_pos hk))
  rw [MeasureTheory.abelBetaKernel_apply, Real.rpow_neg hpos, ← Real.sqrt_eq_rpow, kappa_def]

/-- Exact integral `∫_{(-k₀, k₀)} (κ(k))⁻¹ dk = π` for `0 < k₀`. -/
theorem integral_inv_kappa_Ioo {k₀ : ℝ} (hk₀ : 0 < k₀) :
    (∫ k in Set.Ioo (-k₀) k₀, (kappa k₀ k)⁻¹) = Real.pi := by
  rw [← MeasureTheory.integral_Ioo_symm_abelBetaKernel hk₀]
  refine setIntegral_congr_fun measurableSet_Ioo fun k hk ↦ ?_
  have hpos : 0 ≤ k₀ ^ 2 - k ^ 2 := le_of_lt (Real.sqrt_pos.mp (kappa_pos hk))
  rw [MeasureTheory.abelBetaKernel_apply, Real.rpow_neg hpos, ← Real.sqrt_eq_rpow, kappa_def]

/-- Planar wave vector `h(k) = (k, κ(k)) ∈ ℝ²`. -/
def waveVec (k₀ k : ℝ) : EuclideanSpace ℝ (Fin 2) := planarPt k (kappa k₀ k)

lemma waveVec_def (k₀ k : ℝ) : waveVec k₀ k = planarPt k (kappa k₀ k) := by rfl

@[simp, grind =]
theorem waveVec_zero_apply (k₀ k : ℝ) : waveVec k₀ k 0 = k := by simp [waveVec_def]

@[simp, grind =]
theorem waveVec_one_apply (k₀ k : ℝ) : waveVec k₀ k 1 = kappa k₀ k := by simp [waveVec_def]

theorem norm_sq_waveVec {k₀ k : ℝ} (hk : |k| ≤ |k₀|) : ‖waveVec k₀ k‖ ^ 2 = k₀ ^ 2 := by
  rw [waveVec_def, norm_sq_planarPt, sq_kappa hk]; ring

/-- Euclidean norm `‖h(k)‖ = k₀` for `0 ≤ k₀` and `|k| ≤ k₀`. -/
theorem norm_waveVec {k₀ k : ℝ} (hk₀ : 0 ≤ k₀) (hk : |k| ≤ k₀) : ‖waveVec k₀ k‖ = k₀ := by
  have h := norm_sq_waveVec (k₀ := k₀) (hk.trans_eq (abs_of_nonneg hk₀).symm)
  nlinarith [norm_nonneg (waveVec k₀ k)]

theorem continuous_waveVec (k₀ : ℝ) : Continuous (waveVec k₀) :=
  continuous_planarPt.comp (continuous_id.prodMk (continuous_kappa k₀))

/-- Derivative `h'(k) = (1, -k / κ(k))` for `k ∈ (-k₀, k₀)`. -/
theorem hasDerivAt_waveVec {k₀ k : ℝ} (hk : k ∈ Set.Ioo (-k₀) k₀) :
    HasDerivAt (waveVec k₀) (planarPt 1 (-(k / kappa k₀ k))) k := by
  have heq : waveVec k₀ = fun t ↦ t • planarPt 1 0 + kappa k₀ t • planarPt 0 1 := by
    ext t i; fin_cases i <;> simp
  rw [heq]
  have hd : HasDerivAt (fun t : ℝ ↦ t • planarPt 1 0 + kappa k₀ t • planarPt 0 1)
      ((1 : ℝ) • planarPt 1 0 + (-(k / kappa k₀ k)) • planarPt 0 1) k :=
    ((hasDerivAt_id k).smul_const (planarPt 1 0)).add
      ((hasDerivAt_kappa hk).smul_const (planarPt 0 1))
  exact hd.congr_deriv (euclideanFinTwo_ext (by simp) (by simp))

theorem injOn_waveVec (k₀ : ℝ) {s : Set ℝ} : Set.InjOn (waveVec k₀) s := fun _ _ _ _ h ↦ by
  simpa using congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h

/-- The image of `(-k₀, k₀)` under `waveVec k₀` is the upper open semicircle of radius `k₀`. -/
theorem image_waveVec_Ioo {k₀ : ℝ} (hk₀ : 0 < k₀) :
    waveVec k₀ '' Set.Ioo (-k₀) k₀ = {a : EuclideanSpace ℝ (Fin 2) | ‖a‖ = k₀ ∧ 0 < a 1} := by
  ext a; constructor
  · rintro ⟨k, hk, rfl⟩
    exact ⟨norm_waveVec hk₀.le (abs_lt.mpr ⟨hk.1, hk.2⟩).le, by simpa using kappa_pos hk⟩
  · rintro ⟨hn, ha1⟩
    have hsq : a 0 ^ 2 + a 1 ^ 2 = k₀ ^ 2 := by
      have h := congr_arg (· ^ 2) hn
      rw [← eta_planarPt a, norm_sq_planarPt] at h; simpa using h
    have ha0_sq : a 0 ^ 2 < k₀ ^ 2 := by nlinarith [sq_pos_of_pos ha1]
    have hk : a 0 ∈ Set.Ioo (-k₀) k₀ := abs_lt_of_sq_lt_sq' ha0_sq hk₀.le
    refine ⟨a 0, hk, euclideanFinTwo_ext (by simp) ?_⟩
    rw [waveVec_one_apply, kappa_def, show k₀ ^ 2 - a 0 ^ 2 = a 1 ^ 2 by linarith,
      Real.sqrt_sq ha1.le]

/-- Bijection between `(-k₀, k₀)` and `{a ∈ ℝ² : ‖a‖ = k₀ ∧ 0 < a 1}`. -/
theorem bijOn_waveVec_Ioo {k₀ : ℝ} (hk₀ : 0 < k₀) :
    Set.BijOn (waveVec k₀) (Set.Ioo (-k₀) k₀)
      {a : EuclideanSpace ℝ (Fin 2) | ‖a‖ = k₀ ∧ 0 < a 1} :=
  ⟨fun _ hk ↦ image_waveVec_Ioo hk₀ ▸ Set.mem_image_of_mem _ hk, injOn_waveVec k₀,
    fun _ ha ↦ (image_waveVec_Ioo hk₀).symm ▸ ha⟩

/-- Polar angle representation `waveVec k₀ k = k₀ • s(arccos (k / k₀))` on `(-k₀, k₀)`. -/
theorem waveVec_eq_smul_unitCircleParam_arccos {k₀ k : ℝ} (hk : k ∈ Set.Ioo (-k₀) k₀) :
    waveVec k₀ k = k₀ • (unitCircleParam (Real.arccos (k / k₀))).1 := by
  have hk₀ : 0 < k₀ := by linarith [hk.1, hk.2]
  have hdiv : k / k₀ ∈ Set.Icc (-1 : ℝ) 1 :=
    ⟨(le_div_iff₀ hk₀).mpr (by linarith [hk.1]), (div_le_iff₀ hk₀).mpr (by linarith [hk.2])⟩
  refine euclideanFinTwo_ext (by simp [Real.cos_arccos hdiv.1 hdiv.2, mul_div_cancel₀ _ hk₀.ne']) ?_
  simp only [waveVec_one_apply, kappa_def, PiLp.smul_apply, smul_eq_mul,
    unitCircleParam_one_apply, Real.sin_arccos]
  rw [← Real.sqrt_sq hk₀.le, ← Real.sqrt_mul (sq_nonneg k₀)]
  congr 1
  have hsq : Real.sqrt (k₀ ^ 2) = k₀ := Real.sqrt_sq hk₀.le
  rw [hsq]; field_simp

private lemma unitCircleParam_eq_iff_circle_exp_eq {φ₁ φ₂ : ℝ} :
    unitCircleParam φ₁ = unitCircleParam φ₂ ↔ Circle.exp φ₁ = Circle.exp φ₂ := by
  constructor <;> intro h
  · have h0 := congr_arg (fun u : UnitCircle2D ↦ u.1 0) h
    have h1 := congr_arg (fun u : UnitCircle2D ↦ u.1 1) h
    simp only [unitCircleParam_zero_apply, unitCircleParam_one_apply] at h0 h1
    exact Circle.ext (Complex.ext (by simpa using h0) (by simpa using h1))
  · have hc : (Circle.exp φ₁ : ℂ) = Circle.exp φ₂ := congr_arg Subtype.val h
    have h0 := congr_arg Complex.re hc
    have h1 := congr_arg Complex.im hc
    simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] at h0 h1
    exact Subtype.ext (euclideanFinTwo_ext (by simpa using h0) (by simpa using h1))

/-- Injectivity of `unitCircleParam` on `[-π, π)`. -/
theorem injOn_unitCircleParam_Ico : Set.InjOn unitCircleParam (Set.Ico (-Real.pi) Real.pi) :=
  fun _ h₁ _ h₂ heq ↦
    Circle.exp_injOn_Ico (by linarith) h₁ h₂ (unitCircleParam_eq_iff_circle_exp_eq.mp heq)

/-- Surjectivity of `unitCircleParam` from `[-π, π)` onto `UnitCircle2D`. -/
theorem surjOn_unitCircleParam_Ico :
    Set.SurjOn unitCircleParam (Set.Ico (-Real.pi) Real.pi) Set.univ := by
  rintro s -
  let z : Circle := ⟨(s.1 0 : ℂ) + (s.1 1 : ℂ) * Complex.I, mem_sphere_zero_iff_norm.mpr (by
    have hsq : ‖(s.1 0 : ℂ) + (s.1 1 : ℂ) * Complex.I‖ ^ 2 = 1 := by
      rw [Complex.sq_norm]
      simpa [Complex.normSq_apply, sq] using coord_sq_sum_unitCircle2D s
    nlinarith [norm_nonneg ((s.1 0 : ℂ) + (s.1 1 : ℂ) * Complex.I)])⟩
  obtain ⟨θ, hθ, hexp⟩ := Circle.surjOn_exp_neg_pi_pi (Set.mem_univ z)
  have hmap : ∀ t : ℝ, Circle.exp t = z → unitCircleParam t = s := fun t ht ↦ by
    have hc : (Circle.exp t : ℂ) = z := congr_arg Subtype.val ht
    have h0 : Real.cos t = s.1 0 := by simpa [z] using congr_arg Complex.re hc
    have h1 : Real.sin t = s.1 1 := by simpa [z] using congr_arg Complex.im hc
    exact Subtype.ext (euclideanFinTwo_ext (by simp [h0]) (by simp [h1]))
  rcases lt_or_eq_of_le hθ.2 with hlt | rfl
  · exact ⟨θ, ⟨hθ.1.le, hlt⟩, hmap θ hexp⟩
  · refine ⟨-Real.pi, ⟨le_rfl, by linarith [Real.pi_pos]⟩, hmap (-Real.pi) ?_⟩
    have h := Circle.exp_sub_two_pi Real.pi
    exact (by ring_nf at h ⊢; exact h : Circle.exp (-Real.pi) = Circle.exp Real.pi).trans hexp

theorem bijOn_unitCircleParam_Ico :
    Set.BijOn unitCircleParam (Set.Ico (-Real.pi) Real.pi) Set.univ :=
  ⟨mapsTo_univ _ _, injOn_unitCircleParam_Ico, surjOn_unitCircleParam_Ico⟩

/-- Bijection between `[-π, π)` and `{b ∈ ℝ² : ‖b‖ = k₀}` for `0 < k₀`. -/
theorem bijOn_smul_unitCircleParam_Ico {k₀ : ℝ} (hk₀ : 0 < k₀) :
    Set.BijOn (fun φ : ℝ ↦ k₀ • (unitCircleParam φ).1) (Set.Ico (-Real.pi) Real.pi)
      {b : EuclideanSpace ℝ (Fin 2) | ‖b‖ = k₀} := by
  refine ⟨fun φ _ ↦ by simp [norm_smul, abs_of_pos hk₀], fun φ₁ h₁ φ₂ h₂ heq ↦
    injOn_unitCircleParam_Ico h₁ h₂ (Subtype.ext (smul_right_injective _ hk₀.ne' heq)),
    fun b hb ↦ ?_⟩
  let u : UnitCircle2D := ⟨k₀⁻¹ • b, by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hk₀, hb,
      inv_mul_cancel₀ hk₀.ne']⟩
  obtain ⟨φ, hφ, huφ⟩ := surjOn_unitCircleParam_Ico (Set.mem_univ u)
  exact ⟨φ, hφ, by dsimp; rw [huφ]; exact smul_inv_smul₀ hk₀.ne' b⟩

end WaveVector

/-! ### 2. Frequency-Angle Domain, Coverage Map, and Semicircular Slices -/

section FrequencyCoverage

/-- Frequency-angle parameter domain `𝒰 = (-k₀, k₀) × [-π, π) ⊂ ℝ × ℝ`. -/
def freqAngleDomain (k₀ : ℝ) : Set (ℝ × ℝ) :=
  Set.Ioo (-k₀) k₀ ×ˢ Set.Ico (-Real.pi) Real.pi

lemma freqAngleDomain_def (k₀ : ℝ) :
    freqAngleDomain k₀ = Set.Ioo (-k₀) k₀ ×ˢ Set.Ico (-Real.pi) Real.pi := by rfl

theorem measurableSet_freqAngleDomain (k₀ : ℝ) : MeasurableSet (freqAngleDomain k₀) :=
  measurableSet_Ioo.prod measurableSet_Ico

/-- Frequency-coverage map `T(k, φ) = h(k) - k₀ s(φ)` sending `(k, φ) ∈ ℝ × ℝ` into `ℝ²`. -/
def freqCoverageMap (k₀ : ℝ) (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  waveVec k₀ p.1 - k₀ • (unitCircleParam p.2).1

lemma freqCoverageMap_def (k₀ : ℝ) (p : ℝ × ℝ) :
    freqCoverageMap k₀ p = waveVec k₀ p.1 - k₀ • (unitCircleParam p.2).1 := by rfl

@[simp, grind =]
theorem freqCoverageMap_zero_apply (k₀ : ℝ) (p : ℝ × ℝ) :
    freqCoverageMap k₀ p 0 = p.1 - k₀ * Real.cos p.2 := by simp [freqCoverageMap_def]

@[simp, grind =]
theorem freqCoverageMap_one_apply (k₀ : ℝ) (p : ℝ × ℝ) :
    freqCoverageMap k₀ p 1 = kappa k₀ p.1 - k₀ * Real.sin p.2 := by simp [freqCoverageMap_def]

theorem continuous_freqCoverageMap (k₀ : ℝ) : Continuous (freqCoverageMap k₀) :=
  ((continuous_waveVec k₀).comp continuous_fst).sub
    ((continuous_const (y := k₀)).smul
      (continuous_subtype_val.comp (continuous_unitCircleParam.comp continuous_snd)))

/-- Frequency-band radius bound `‖T(k, φ)‖ ≤ 2 k₀` on `freqAngleDomain k₀` for `0 ≤ k₀`. -/
theorem norm_freqCoverageMap_le {k₀ : ℝ} {p : ℝ × ℝ} (hk₀ : 0 ≤ k₀) (hp : p ∈ freqAngleDomain k₀) :
    ‖freqCoverageMap k₀ p‖ ≤ 2 * k₀ := by
  have hk : |p.1| ≤ k₀ := (abs_lt.mpr ⟨hp.1.1, hp.1.2⟩).le
  calc ‖freqCoverageMap k₀ p‖
      ≤ ‖waveVec k₀ p.1‖ + ‖k₀ • (unitCircleParam p.2).1‖ := norm_sub_le _ _
    _ = k₀ + k₀ := by
        rw [norm_waveVec hk₀ hk, norm_smul, Real.norm_eq_abs, abs_of_nonneg hk₀,
          norm_coe_unitCircle2D, mul_one]
    _ = 2 * k₀ := by ring

/-- For each illumination angle `φ` and `0 < k₀`, the frequency slice
`{T(k, φ) : k ∈ (-k₀, k₀)}` is the upper open semicircle of radius `k₀` centered at `-k₀ s(φ)`. -/
theorem image_freqCoverageMap_slice {k₀ : ℝ} (hk₀ : 0 < k₀) (φ : ℝ) :
    (fun k ↦ freqCoverageMap k₀ (k, φ)) '' Set.Ioo (-k₀) k₀ =
      {y : EuclideanSpace ℝ (Fin 2) |
        ‖y + k₀ • (unitCircleParam φ).1‖ = k₀ ∧ 0 < y 1 + k₀ * Real.sin φ} := by
  ext y; constructor
  · rintro ⟨k, hk, rfl⟩
    simp [freqCoverageMap_def, sub_add_cancel,
      norm_waveVec hk₀.le (abs_lt.mpr ⟨hk.1, hk.2⟩).le, kappa_pos hk]
  · rintro ⟨hn, hy1⟩
    have hmem : y + k₀ • (unitCircleParam φ).1 ∈ waveVec k₀ '' Set.Ioo (-k₀) k₀ := by
      rw [image_waveVec_Ioo hk₀]; exact ⟨hn, by simpa using hy1⟩
    obtain ⟨k, hk, hkeq⟩ := hmem
    exact ⟨k, hk, by dsimp [freqCoverageMap]; exact sub_eq_of_eq_add hkeq⟩

end FrequencyCoverage

/-! ### 3. Planar Product Equivalence and Jacobian Determinant -/

section Jacobian

/-- Canonical continuous linear equivalence `(ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2)` identifying
ordered pairs with planar vectors. -/
def prodEquivEuclideanFinTwo : (ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun p := planarPt p.1 p.2
  map_add' p q := by simp [planarPt_add]
  map_smul' c p := by simp [planarPt_smul]
  invFun x := (x 0, x 1)
  left_inv p := by ext <;> simp
  right_inv x := eta_planarPt x
  continuous_toFun := continuous_planarPt
  continuous_invFun := (PiLp.continuous_apply 2 _ 0).prodMk (PiLp.continuous_apply 2 _ 1)

@[simp, grind =]
theorem prodEquivEuclideanFinTwo_apply (p : ℝ × ℝ) :
    prodEquivEuclideanFinTwo p = planarPt p.1 p.2 := by rfl

@[simp, grind =]
theorem prodEquivEuclideanFinTwo_symm_apply (x : EuclideanSpace ℝ (Fin 2)) :
    prodEquivEuclideanFinTwo.symm x = (x 0, x 1) := by rfl

/-- `prodEquivEuclideanFinTwo` preserves two-dimensional Lebesgue measure. -/
theorem measurePreserving_prodEquivEuclideanFinTwo :
    MeasurePreserving prodEquivEuclideanFinTwo volume volume := by
  have hmp : MeasurePreserving
      ((MeasurableEquiv.finTwoArrow.symm).trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)))
      (volume.prod volume) volume :=
    (MeasureTheory.volume_preserving_finTwoArrow ℝ).symm.trans (PiLp.volume_preserving_toLp (Fin 2))
  have heq : (prodEquivEuclideanFinTwo : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)) =
      (MeasurableEquiv.finTwoArrow.symm).trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)) :=
    funext fun p ↦ euclideanFinTwo_ext (by simp) (by simp)
  rw [heq, Measure.volume_eq_prod]
  exact hmp

theorem measurePreserving_prodEquivEuclideanFinTwo_symm :
    MeasurePreserving prodEquivEuclideanFinTwo.symm volume volume :=
  measurePreserving_prodEquivEuclideanFinTwo.symm
    prodEquivEuclideanFinTwo.toHomeomorph.toMeasurableEquiv

/-- Explicit `2 × 2` Jacobian matrix of `freqCoverageMap k₀` at `p = (k, φ)`. -/
def jacobianMatrixFreqCoverage (k₀ : ℝ) (p : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1, k₀ * Real.sin p.2], ![-(p.1 / kappa k₀ p.1), -k₀ * Real.cos p.2]]

/-- Explicit Jacobian determinant `k₀ ((k / κ(k)) sin φ - cos φ)` of `freqCoverageMap k₀`. -/
def jacobianDetFreqCoverage (k₀ : ℝ) (p : ℝ × ℝ) : ℝ :=
  k₀ * ((p.1 / kappa k₀ p.1) * Real.sin p.2 - Real.cos p.2)

lemma jacobianDetFreqCoverage_def (k₀ : ℝ) (p : ℝ × ℝ) :
    jacobianDetFreqCoverage k₀ p =
      k₀ * ((p.1 / kappa k₀ p.1) * Real.sin p.2 - Real.cos p.2) := by rfl

theorem det_jacobianMatrixFreqCoverage (k₀ : ℝ) (p : ℝ × ℝ) :
    (jacobianMatrixFreqCoverage k₀ p).det = jacobianDetFreqCoverage k₀ p := by
  rw [jacobianMatrixFreqCoverage, Matrix.det_fin_two, jacobianDetFreqCoverage_def]
  simp; ring

/-- Fréchet derivative operator of `freqCoverageMap k₀` at `p = (k, φ)`. -/
def fderivFreqCoverage (k₀ : ℝ) (p : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  prodEquivEuclideanFinTwo.toContinuousLinearMap.comp
    ((ContinuousLinearMap.fst ℝ ℝ ℝ +
        (k₀ * Real.sin p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      ((-(p.1 / kappa k₀ p.1)) • ContinuousLinearMap.fst ℝ ℝ ℝ -
        (k₀ * Real.cos p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ))

@[simp, grind =]
theorem fderivFreqCoverage_zero_apply (k₀ : ℝ) (p d : ℝ × ℝ) :
    fderivFreqCoverage k₀ p d 0 = d.1 + k₀ * Real.sin p.2 * d.2 := by
  simp [fderivFreqCoverage]

@[simp, grind =]
theorem fderivFreqCoverage_one_apply (k₀ : ℝ) (p d : ℝ × ℝ) :
    fderivFreqCoverage k₀ p d 1 = -(p.1 / kappa k₀ p.1 * d.1) - k₀ * Real.cos p.2 * d.2 := by
  simp [fderivFreqCoverage]

/-- Fréchet differentiability of `freqCoverageMap k₀` at every `p` with `p.1 ∈ (-k₀, k₀)`. -/
theorem hasFDerivAt_freqCoverageMap {k₀ : ℝ} {p : ℝ × ℝ} (hp : p.1 ∈ Set.Ioo (-k₀) k₀) :
    HasFDerivAt (freqCoverageMap k₀) (fderivFreqCoverage k₀ p) p := by
  have hfst : HasFDerivAt (Prod.fst : ℝ × ℝ → ℝ) (ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    hasFDerivAt_fst
  have hsnd : HasFDerivAt (Prod.snd : ℝ × ℝ → ℝ) (ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    hasFDerivAt_snd
  have h1 : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1 - k₀ * Real.cos q.2)
      (ContinuousLinearMap.fst ℝ ℝ ℝ +
        (k₀ * Real.sin p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    (hfst.sub (((Real.hasDerivAt_cos p.2).const_mul k₀).comp_hasFDerivAt p hsnd)).congr_fderiv
      (ContinuousLinearMap.ext fun d ↦ by simp)
  have h2 : HasFDerivAt (fun q : ℝ × ℝ ↦ kappa k₀ q.1 - k₀ * Real.sin q.2)
      ((-(p.1 / kappa k₀ p.1)) • ContinuousLinearMap.fst ℝ ℝ ℝ -
        (k₀ * Real.cos p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    (((hasDerivAt_kappa hp).comp_hasFDerivAt p hfst).sub
      (((Real.hasDerivAt_sin p.2).const_mul k₀).comp_hasFDerivAt p hsnd)).congr_fderiv
      (ContinuousLinearMap.ext fun d ↦ by simp)
  have heq : freqCoverageMap k₀ = fun q : ℝ × ℝ ↦
      prodEquivEuclideanFinTwo (q.1 - k₀ * Real.cos q.2, kappa k₀ q.1 - k₀ * Real.sin q.2) := by
    ext q i; fin_cases i <;> simp
  rw [heq]
  exact prodEquivEuclideanFinTwo.hasFDerivAt.comp p (h1.prodMk h2)

theorem differentiableAt_freqCoverageMap {k₀ : ℝ} {p : ℝ × ℝ} (hp : p.1 ∈ Set.Ioo (-k₀) k₀) :
    DifferentiableAt ℝ (freqCoverageMap k₀) p :=
  (hasFDerivAt_freqCoverageMap hp).differentiableAt

/-- Euclidean-domain presentation `freqCoverageMap k₀ ∘ prodEquivEuclideanFinTwo.symm` on `ℝ²`. -/
def freqCoverageMapEuclidean (k₀ : ℝ) : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  freqCoverageMap k₀ ∘ prodEquivEuclideanFinTwo.symm

/-- Endomorphism derivative of `freqCoverageMapEuclidean k₀` on `EuclideanSpace ℝ (Fin 2)`. -/
def fderivFreqCoverageEuclidean (k₀ : ℝ) (p : ℝ × ℝ) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (fderivFreqCoverage k₀ p).comp prodEquivEuclideanFinTwo.symm.toContinuousLinearMap

theorem hasFDerivAt_freqCoverageMapEuclidean {k₀ : ℝ} {q : EuclideanSpace ℝ (Fin 2)}
    (hq : q 0 ∈ Set.Ioo (-k₀) k₀) :
    HasFDerivAt (freqCoverageMapEuclidean k₀)
      (fderivFreqCoverageEuclidean k₀ (prodEquivEuclideanFinTwo.symm q)) q :=
  (hasFDerivAt_freqCoverageMap hq).comp q prodEquivEuclideanFinTwo.symm.hasFDerivAt

/-- Standard-basis matrix of `fderivFreqCoverageEuclidean k₀ p`. -/
theorem toMatrix_fderivFreqCoverageEuclidean (k₀ : ℝ) (p : ℝ × ℝ) :
    LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      (fderivFreqCoverageEuclidean k₀ p).toLinearMap = jacobianMatrixFreqCoverage k₀ p := by
  ext i j
  rw [LinearMap.toMatrix_apply]
  fin_cases i <;> fin_cases j <;>
    simp [fderivFreqCoverageEuclidean, jacobianMatrixFreqCoverage, EuclideanSpace.basisFun_apply]

/-- The linear-operator determinant of `fderivFreqCoverageEuclidean k₀ p` equals
`jacobianDetFreqCoverage k₀ p`. -/
theorem det_fderivFreqCoverageEuclidean (k₀ : ℝ) (p : ℝ × ℝ) :
    (fderivFreqCoverageEuclidean k₀ p).det = jacobianDetFreqCoverage k₀ p := by
  rw [ContinuousLinearMap.det,
    ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis,
    toMatrix_fderivFreqCoverageEuclidean, det_jacobianMatrixFreqCoverage]

/-- Absolute integrability of `jacobianDetFreqCoverage k₀` over `freqAngleDomain k₀` (`0 < k₀`). -/
theorem integrableOn_abs_jacobianDetFreqCoverage {k₀ : ℝ} (hk₀ : 0 < k₀) :
    IntegrableOn (fun p ↦ |jacobianDetFreqCoverage k₀ p|) (freqAngleDomain k₀) volume := by
  have hmeas : AEStronglyMeasurable (fun p ↦ |jacobianDetFreqCoverage k₀ p|)
      (volume.restrict (freqAngleDomain k₀)) := by
    refine ContinuousOn.aestronglyMeasurable (fun p hp ↦ ?_) (measurableSet_freqAngleDomain k₀)
    have hkap : ContinuousAt (fun q : ℝ × ℝ ↦ kappa k₀ q.1) p :=
      ((continuous_kappa k₀).comp continuous_fst).continuousAt
    exact (continuous_abs.continuousAt.comp <|
      (continuousAt_const (y := k₀)).mul <|
        ((continuousAt_fst.div hkap (kappa_pos hp.1).ne').mul
          (Real.continuous_sin.comp continuous_snd).continuousAt).sub
          (Real.continuous_cos.comp continuous_snd).continuousAt).continuousWithinAt
  have h1 : Integrable (fun k : ℝ ↦ k₀ ^ 2 * (kappa k₀ k)⁻¹ + k₀)
      (volume.restrict (Set.Ioo (-k₀) k₀)) :=
    ((integrableOn_inv_kappa_Ioo hk₀).const_mul (k₀ ^ 2)).add
      (integrableOn_const (hs := measure_Ioo_lt_top.ne))
  have h2 : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (volume.restrict (Set.Ico (-Real.pi) Real.pi)) :=
    integrableOn_const (hs := measure_Ico_lt_top.ne)
  have hdom : Integrable (fun p : ℝ × ℝ ↦ (k₀ ^ 2 * (kappa k₀ p.1)⁻¹ + k₀) * (1 : ℝ))
      (volume.restrict (freqAngleDomain k₀)) := by
    rw [Measure.volume_eq_prod, freqAngleDomain_def, ← Measure.prod_restrict]
    exact h1.mul_prod h2
  refine hdom.mono' hmeas (ae_restrict_of_forall_mem (measurableSet_freqAngleDomain k₀)
    fun p hp ↦ ?_)
  rw [Real.norm_eq_abs, abs_abs, jacobianDetFreqCoverage_def, abs_mul, abs_of_pos hk₀]
  have hk_lt : |p.1| ≤ k₀ := (abs_lt.mpr ⟨hp.1.1, hp.1.2⟩).le
  have hkap_pos : 0 < kappa k₀ p.1 := kappa_pos hp.1
  have htrig : |(p.1 / kappa k₀ p.1) * Real.sin p.2 - Real.cos p.2| ≤
      k₀ * (kappa k₀ p.1)⁻¹ + 1 := by
    calc |(p.1 / kappa k₀ p.1) * Real.sin p.2 - Real.cos p.2|
        ≤ |(p.1 / kappa k₀ p.1) * Real.sin p.2| + |Real.cos p.2| := abs_sub _ _
      _ ≤ |p.1 / kappa k₀ p.1| * 1 + 1 := by
          rw [abs_mul]; gcongr
          · exact Real.abs_sin_le_one p.2
          · exact Real.abs_cos_le_one p.2
      _ = |p.1| * (kappa k₀ p.1)⁻¹ + 1 := by
          rw [mul_one, abs_div, abs_of_pos hkap_pos, div_eq_mul_inv]
      _ ≤ k₀ * (kappa k₀ p.1)⁻¹ + 1 := by gcongr
  nlinarith

end Jacobian

/-! ### 4. Banach Indicatrix, Two-Circle Intersection, Level Sets, and Pointwise Trichotomy -/

section BanachIndicatrix

/-- Banach indicatrix `Card(T⁻¹(y))` counting preimages of `y` in `freqAngleDomain k₀`. -/
def banachIndicatrix (k₀ : ℝ) (y : EuclideanSpace ℝ (Fin 2)) : ℕ∞ :=
  (freqAngleDomain k₀ ∩ freqCoverageMap k₀ ⁻¹' {y}).encard

lemma banachIndicatrix_def (k₀ : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    banachIndicatrix k₀ y = (freqAngleDomain k₀ ∩ freqCoverageMap k₀ ⁻¹' {y}).encard := by rfl

theorem measurableSet_preimage_freqCoverageMap_inter (k₀ : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    MeasurableSet (freqAngleDomain k₀ ∩ freqCoverageMap k₀ ⁻¹' {y}) :=
  (measurableSet_freqAngleDomain k₀).inter
    ((continuous_freqCoverageMap k₀).measurable (measurableSet_singleton y))

/-- Counting measure of `freqAngleDomain k₀ ∩ T⁻¹({y})` equals `banachIndicatrix k₀ y`. -/
theorem count_preimage_freqCoverageMap_eq_banachIndicatrix (k₀ : ℝ)
    (y : EuclideanSpace ℝ (Fin 2)) :
    Measure.count (freqAngleDomain k₀ ∩ freqCoverageMap k₀ ⁻¹' {y}) =
      (banachIndicatrix k₀ y : ℝ≥0∞) :=
  Measure.count_apply (measurableSet_preimage_freqCoverageMap_inter k₀ y)

/-- Clockwise ninety-degree planar rotation `y⊥ = (y₁, -y₀)`. -/
def perpVec2D (y : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) := planarPt (y 1) (-y 0)
lemma perpVec2D_def (y : EuclideanSpace ℝ (Fin 2)) : perpVec2D y = planarPt (y 1) (-y 0) := by rfl
@[simp, grind =] theorem perpVec2D_zero_apply (y : EuclideanSpace ℝ (Fin 2)) :
    perpVec2D y 0 = y 1 := by simp [perpVec2D_def]
@[simp, grind =] theorem perpVec2D_one_apply (y : EuclideanSpace ℝ (Fin 2)) :
    perpVec2D y 1 = -y 0 := by simp [perpVec2D_def]
@[simp, grind =] theorem inner_perpVec2D_self (y : EuclideanSpace ℝ (Fin 2)) :
    ⟪y, perpVec2D y⟫_ℝ = 0 := by rw [← eta_planarPt y, perpVec2D_def, inner_planarPt]; simp; ring
theorem norm_sq_perpVec2D (y : EuclideanSpace ℝ (Fin 2)) :
    ‖perpVec2D y‖ ^ 2 = ‖y‖ ^ 2 := by
  conv_rhs => rw [← eta_planarPt y]
  rw [perpVec2D_def, norm_sq_planarPt, norm_sq_planarPt]; ring
@[simp, grind =] theorem norm_perpVec2D (y : EuclideanSpace ℝ (Fin 2)) : ‖perpVec2D y‖ = ‖y‖ := by
  have h := norm_sq_perpVec2D y; nlinarith [norm_nonneg (perpVec2D y), norm_nonneg y]

/-- First upper-sign circle-intersection vector `a⁺ = y / 2 + √(k₀² - ‖y‖² / 4) (y⊥ / ‖y‖)`. -/
def candidateAPlus (k₀ : ℝ) (y : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (1 / 2 : ℝ) • y + (Real.sqrt (k₀ ^ 2 - ‖y‖ ^ 2 / 4) / ‖y‖) • perpVec2D y
/-- Second upper-sign circle-intersection vector `b⁺ = -y / 2 + √(k₀² - ‖y‖² / 4) (y⊥ / ‖y‖)`. -/
def candidateBPlus (k₀ : ℝ) (y : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (-(1 / 2 : ℝ)) • y + (Real.sqrt (k₀ ^ 2 - ‖y‖ ^ 2 / 4) / ‖y‖) • perpVec2D y
/-- First lower-sign circle-intersection vector `a⁻ = y / 2 - √(k₀² - ‖y‖² / 4) (y⊥ / ‖y‖)`. -/
def candidateAMinus (k₀ : ℝ) (y : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (1 / 2 : ℝ) • y - (Real.sqrt (k₀ ^ 2 - ‖y‖ ^ 2 / 4) / ‖y‖) • perpVec2D y
/-- Second lower-sign circle-intersection vector `b⁻ = -y / 2 - √(k₀² - ‖y‖² / 4) (y⊥ / ‖y‖)`. -/
def candidateBMinus (k₀ : ℝ) (y : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (-(1 / 2 : ℝ)) • y - (Real.sqrt (k₀ ^ 2 - ‖y‖ ^ 2 / 4) / ‖y‖) • perpVec2D y

private lemma norm_ortho_comb_sq {y : EuclideanSpace ℝ (Fin 2)} (hy : y ≠ 0) (α β : ℝ) :
    ‖α • y + (β / ‖y‖) • perpVec2D y‖ ^ 2 = α ^ 2 * ‖y‖ ^ 2 + β ^ 2 := by
  have hyn : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, norm_perpVec2D,
    inner_smul_left, inner_smul_right, inner_perpVec2D_self]
  simp only [RCLike.conj_to_real, mul_zero, add_zero]
  rw [mul_pow, mul_pow, sq_abs, sq_abs, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hyn)]

/-- Complete characterization of pairs `(a, b)` on the circle of radius `k₀ ≥ 0` satisfying
`a - b = y` for `y ≠ 0` with `‖y‖ ≤ 2 k₀`. -/
theorem norm_eq_and_sub_eq_iff_candidate {k₀ : ℝ} {a b y : EuclideanSpace ℝ (Fin 2)}
    (hk₀ : 0 ≤ k₀) (hy : y ≠ 0) (hy_le : ‖y‖ ≤ 2 * k₀) :
    (‖a‖ = k₀ ∧ ‖b‖ = k₀ ∧ a - b = y) ↔
      (a = candidateAPlus k₀ y ∧ b = candidateBPlus k₀ y) ∨
        (a = candidateAMinus k₀ y ∧ b = candidateBMinus k₀ y) := by
  have hyn : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  have hrad : 0 ≤ k₀ ^ 2 - ‖y‖ ^ 2 / 4 := by
    have := pow_le_pow_left₀ (norm_nonneg y) hy_le 2; linarith
  constructor
  · rintro ⟨ha, hb, hab⟩
    let m : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • (a + b)
    have ha_m : a = (1 / 2 : ℝ) • y + m := by ext i; simp [m, ← hab]; ring
    have hb_m : b = (-(1 / 2 : ℝ)) • y + m := by ext i; simp [m, ← hab]; ring
    have horth : m 0 * y 0 + m 1 * y 1 = 0 := by
      have h1 : a 0 ^ 2 + a 1 ^ 2 = k₀ ^ 2 := by
        rw [← norm_sq_planarPt, eta_planarPt, ha]
      have h2 : b 0 ^ 2 + b 1 ^ 2 = k₀ ^ 2 := by
        rw [← norm_sq_planarPt, eta_planarPt, hb]
      have hy0 : y 0 = a 0 - b 0 := by rw [← hab, PiLp.sub_apply]
      have hy1 : y 1 = a 1 - b 1 := by rw [← hab, PiLp.sub_apply]
      have hm0 : m 0 = (a 0 + b 0) / 2 := by simp [m]; ring
      have hm1 : m 1 = (a 1 + b 1) / 2 := by simp [m]; ring
      rw [hm0, hm1, hy0, hy1]; linarith
    have hysq : y 0 ^ 2 + y 1 ^ 2 = ‖y‖ ^ 2 := by rw [← norm_sq_planarPt, eta_planarPt]
    let c : ℝ := (m 0 * y 1 - m 1 * y 0) / ‖y‖ ^ 2
    have hm_perp : m = c • perpVec2D y := by
      have hyn2 : ‖y‖ ^ 2 ≠ 0 := pow_ne_zero 2 hyn
      refine euclideanFinTwo_ext ?_ ?_
      · simp only [c, PiLp.smul_apply, smul_eq_mul, perpVec2D_zero_apply]
        rw [div_mul_eq_mul_div, eq_div_iff hyn2, ← hysq]
        linear_combination y 0 * horth
      · simp only [c, PiLp.smul_apply, smul_eq_mul, perpVec2D_one_apply]
        rw [mul_neg, div_mul_eq_mul_div, ← neg_div, eq_div_iff hyn2, ← hysq]
        linear_combination y 1 * horth
    have hcsq : (c * ‖y‖) ^ 2 = Real.sqrt (k₀ ^ 2 - ‖y‖ ^ 2 / 4) ^ 2 := by
      rw [Real.sq_sqrt hrad]
      have hna : ‖(1 / 2 : ℝ) • y + ((c * ‖y‖) / ‖y‖) • perpVec2D y‖ ^ 2 = k₀ ^ 2 := by
        rw [mul_div_cancel_right₀ _ hyn, ← hm_perp, ← ha_m, ha]
      rw [norm_ortho_comb_sq hy] at hna; linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hcsq with hcpos | hcneg
    · left
      have hc' : c = Real.sqrt (k₀ ^ 2 - ‖y‖ ^ 2 / 4) / ‖y‖ := by
        rw [← hcpos, mul_div_cancel_right₀ _ hyn]
      exact ⟨by rw [ha_m, hm_perp, hc', candidateAPlus],
        by rw [hb_m, hm_perp, hc', candidateBPlus]⟩
    · right
      have hc' : c = -(Real.sqrt (k₀ ^ 2 - ‖y‖ ^ 2 / 4) / ‖y‖) := by
        rw [← neg_div, ← hcneg, mul_div_cancel_right₀ _ hyn]
      exact ⟨by rw [ha_m, hm_perp, hc']; ext i; simp [candidateAMinus]; ring,
        by rw [hb_m, hm_perp, hc']; ext i; simp [candidateBMinus]; ring⟩
  · have hnorm : ∀ α β : ℝ, α ^ 2 = 1 / 4 → β ^ 2 = k₀ ^ 2 - ‖y‖ ^ 2 / 4 →
        ‖α • y + (β / ‖y‖) • perpVec2D y‖ = k₀ := fun α β hα hβ ↦ by
      have hsq : ‖α • y + (β / ‖y‖) • perpVec2D y‖ ^ 2 = k₀ ^ 2 := by
        rw [norm_ortho_comb_sq hy, hα, hβ]; ring
      nlinarith [norm_nonneg (α • y + (β / ‖y‖) • perpVec2D y)]
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · refine ⟨hnorm (1 / 2) _ (by norm_num) (Real.sq_sqrt hrad),
        hnorm (-(1 / 2)) _ (by norm_num) (Real.sq_sqrt hrad), ?_⟩
      ext i; simp [candidateAPlus, candidateBPlus]; ring
    · have ha' : candidateAMinus k₀ y =
          (1 / 2 : ℝ) • y + (-Real.sqrt (k₀ ^ 2 - ‖y‖ ^ 2 / 4) / ‖y‖) • perpVec2D y := by
        ext i; simp [candidateAMinus]; ring
      have hb' : candidateBMinus k₀ y =
          (-(1 / 2 : ℝ)) • y + (-Real.sqrt (k₀ ^ 2 - ‖y‖ ^ 2 / 4) / ‖y‖) • perpVec2D y := by
        ext i; simp [candidateBMinus]; ring
      refine ⟨ha' ▸ hnorm (1 / 2) _ (by norm_num) (by rw [neg_sq, Real.sq_sqrt hrad]),
        hb' ▸ hnorm (-(1 / 2)) _ (by norm_num) (by rw [neg_sq, Real.sq_sqrt hrad]), ?_⟩
      ext i; simp [candidateAMinus, candidateBMinus]; ring

/-- For `0 ≤ k₀` and `0 < ‖y‖ ≤ 2 k₀`, the two candidates coincide iff `‖y‖ = 2 k₀`. -/
theorem candidateAPlus_eq_candidateAMinus_iff {k₀ : ℝ} {y : EuclideanSpace ℝ (Fin 2)}
    (hk₀ : 0 ≤ k₀) (hy : y ≠ 0) (hy_le : ‖y‖ ≤ 2 * k₀) :
    candidateAPlus k₀ y = candidateAMinus k₀ y ↔ ‖y‖ = 2 * k₀ := by
  have hyn : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  have hperp : perpVec2D y ≠ 0 := norm_ne_zero_iff.mp (by rwa [norm_perpVec2D])
  have hrad : 0 ≤ k₀ ^ 2 - ‖y‖ ^ 2 / 4 := by
    have := pow_le_pow_left₀ (norm_nonneg y) hy_le 2; linarith
  constructor
  · intro heq
    have hsmul : (2 * (Real.sqrt (k₀ ^ 2 - ‖y‖ ^ 2 / 4) / ‖y‖)) • perpVec2D y = 0 := by
      rw [← sub_eq_zero.mpr heq]; ext i; simp [candidateAPlus, candidateAMinus]; ring
    rcases smul_eq_zero.mp hsmul with hc | hp
    · have hs0 : Real.sqrt (k₀ ^ 2 - ‖y‖ ^ 2 / 4) = 0 :=
        (div_eq_zero_iff.mp ((mul_eq_zero.mp hc).resolve_left (by norm_num))).resolve_right hyn
      have hsq0 : ‖y‖ ^ 2 = (2 * k₀) ^ 2 := by linarith [(Real.sqrt_eq_zero hrad).mp hs0]
      exact (sq_eq_sq₀ (norm_nonneg y) (by positivity)).mp hsq0
    · exact absurd hp hperp
  · intro hnorm
    have hs0 : Real.sqrt (k₀ ^ 2 - ‖y‖ ^ 2 / 4) = 0 := by rw [hnorm]; ring_nf; simp
    simp [candidateAPlus, candidateAMinus, hs0]

/-- First Banach-indicatrix level-set region
`A₁ = {y ∈ T(𝒰) : 0 < y₀ → √(k₀² - (y₀ - k₀)²) < y₁}`. -/
def levelSetA1 (k₀ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {y ∈ freqCoverageMap k₀ '' freqAngleDomain k₀ |
    0 < y 0 → Real.sqrt (k₀ ^ 2 - (y 0 - k₀) ^ 2) < y 1}

/-- Second Banach-indicatrix level-set region
`A₂ = {y ∈ T(𝒰) : y₀ < 0 → √(k₀² - (y₀ + k₀)²) < y₁}`. -/
def levelSetA2 (k₀ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {y ∈ freqCoverageMap k₀ '' freqAngleDomain k₀ |
    y 0 < 0 → Real.sqrt (k₀ ^ 2 - (y 0 + k₀) ^ 2) < y 1}

private lemma half_sub_sqrt_pos_iff {k₀ x y₁ : ℝ} (hk₀ : 0 < k₀) (hx : 0 < x)
    (hle : x ^ 2 + y₁ ^ 2 ≤ 4 * k₀ ^ 2) :
    0 < y₁ / 2 - (Real.sqrt (k₀ ^ 2 - (x ^ 2 + y₁ ^ 2) / 4) / Real.sqrt (x ^ 2 + y₁ ^ 2)) * x ↔
      Real.sqrt (k₀ ^ 2 - (x - k₀) ^ 2) < y₁ := by
  set r2 := x ^ 2 + y₁ ^ 2
  have hr2_pos : 0 < r2 := by positivity
  have hr_pos : 0 < Real.sqrt r2 := Real.sqrt_pos.mpr hr2_pos
  have hx_le : x ≤ 2 * k₀ := by nlinarith [sq_nonneg y₁, sq_nonneg (2 * k₀ - x)]
  have hrad1 : 0 ≤ k₀ ^ 2 - r2 / 4 := by linarith
  have hrad2 : 0 ≤ k₀ ^ 2 - (x - k₀) ^ 2 := by nlinarith
  by_cases hy1 : 0 < y₁
  · rw [sub_pos, div_mul_eq_mul_div, div_lt_div_iff₀ hr_pos two_pos]
    have hsq1 : Real.sqrt (k₀ ^ 2 - r2 / 4) * x * 2 < y₁ * Real.sqrt r2 ↔
        (Real.sqrt (k₀ ^ 2 - r2 / 4) * x * 2) ^ 2 < (y₁ * Real.sqrt r2) ^ 2 :=
      ⟨fun h ↦ sq_lt_sq.mpr (by
          rw [abs_of_nonneg (by positivity), abs_of_pos (by positivity)]; exact h),
        fun h ↦ by
          have := sq_lt_sq.mp h
          rwa [abs_of_nonneg (by positivity), abs_of_pos (by positivity)] at this⟩
    have hsq2 : Real.sqrt (k₀ ^ 2 - (x - k₀) ^ 2) < y₁ ↔
        Real.sqrt (k₀ ^ 2 - (x - k₀) ^ 2) ^ 2 < y₁ ^ 2 :=
      ⟨fun h ↦ sq_lt_sq.mpr (by rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos hy1]; exact h),
        fun h ↦ by
          have := sq_lt_sq.mp h
          rwa [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos hy1] at this⟩
    rw [hsq1, hsq2, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hrad1, Real.sq_sqrt hr2_pos.le,
      Real.sq_sqrt hrad2]
    have halg : y₁ ^ 2 * r2 - (k₀ ^ 2 - r2 / 4) * x ^ 2 * 2 ^ 2 =
        (r2 + 2 * k₀ * x) * (y₁ ^ 2 - (k₀ ^ 2 - (x - k₀) ^ 2)) := by simp only [r2]; ring
    constructor <;> intro h <;> nlinarith
  · push Not at hy1
    exact iff_of_false
      (by have : 0 ≤ (Real.sqrt (k₀ ^ 2 - r2 / 4) / Real.sqrt r2) * x := by positivity
          linarith)
      (by linarith [Real.sqrt_nonneg (k₀ ^ 2 - (x - k₀) ^ 2)])

private lemma exists_candidate_one_pos {k₀ : ℝ} {y : EuclideanSpace ℝ (Fin 2)} (hk₀ : 0 < k₀)
    (hy_mem : y ∈ freqCoverageMap k₀ '' freqAngleDomain k₀) (hy : y ≠ 0) :
    ‖y‖ ≤ 2 * k₀ ∧ (0 < candidateAPlus k₀ y 1 ∨ 0 < candidateAMinus k₀ y 1) := by
  obtain ⟨p, hp, rfl⟩ := hy_mem
  have hy_le := norm_freqCoverageMap_le hk₀.le hp
  have hk_pos : 0 < (waveVec k₀ p.1) 1 := by simpa using kappa_pos hp.1
  have hab : ‖waveVec k₀ p.1‖ = k₀ ∧ ‖k₀ • (unitCircleParam p.2).1‖ = k₀ ∧
      waveVec k₀ p.1 - k₀ • (unitCircleParam p.2).1 = freqCoverageMap k₀ p :=
    ⟨norm_waveVec hk₀.le (abs_lt.mpr ⟨hp.1.1, hp.1.2⟩).le,
      by simp [norm_smul, abs_of_pos hk₀], rfl⟩
  refine ⟨hy_le, ?_⟩
  rcases (norm_eq_and_sub_eq_iff_candidate hk₀.le hy hy_le).mp hab with ⟨ha, _⟩ | ⟨ha, _⟩
  · exact Or.inl (ha ▸ hk_pos)
  · exact Or.inr (ha ▸ hk_pos)

/-- For `0 < k₀` and `y ∈ T(𝒰) \ {0}`, `0 < (candidateAPlus k₀ y) 1` iff `y ∈ levelSetA1 k₀`. -/
theorem candidateAPlus_one_pos_iff_mem_levelSetA1 {k₀ : ℝ} {y : EuclideanSpace ℝ (Fin 2)}
    (hk₀ : 0 < k₀) (hy_mem : y ∈ freqCoverageMap k₀ '' freqAngleDomain k₀) (hy : y ≠ 0) :
    0 < candidateAPlus k₀ y 1 ↔ y ∈ levelSetA1 k₀ := by
  obtain ⟨hy_le, hy_exist⟩ := exists_candidate_one_pos hk₀ hy_mem hy
  have hysq : ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 := by rw [← norm_sq_planarPt, eta_planarPt]
  have ha_plus : candidateAPlus k₀ y 1 =
      y 1 / 2 - (Real.sqrt (k₀ ^ 2 - ‖y‖ ^ 2 / 4) / ‖y‖) * y 0 := by simp [candidateAPlus]; ring
  have ha_minus : candidateAMinus k₀ y 1 =
      y 1 / 2 + (Real.sqrt (k₀ ^ 2 - ‖y‖ ^ 2 / 4) / ‖y‖) * y 0 := by simp [candidateAMinus]; ring
  simp only [levelSetA1, Set.mem_sep_iff]
  by_cases hy0 : 0 < y 0
  · have hle4 : y 0 ^ 2 + y 1 ^ 2 ≤ 4 * k₀ ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg y) hy_le 2; linarith
    rw [ha_plus, show ‖y‖ = Real.sqrt (y 0 ^ 2 + y 1 ^ 2) by
      rw [← hysq, Real.sqrt_sq (norm_nonneg y)],
      Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]
    exact (half_sub_sqrt_pos_iff hk₀ hy0 hle4).trans
      ⟨fun h ↦ ⟨hy_mem, fun _ ↦ h⟩, fun h ↦ h.2 hy0⟩
  · have : 0 ≤ Real.sqrt (k₀ ^ 2 - ‖y‖ ^ 2 / 4) / ‖y‖ := by positivity
    have hge : candidateAMinus k₀ y 1 ≤ candidateAPlus k₀ y 1 := by
      rw [ha_plus, ha_minus]; nlinarith
    exact iff_of_true (by rcases hy_exist with h | h <;> linarith) ⟨hy_mem, fun h ↦ absurd h hy0⟩

/-- For `0 < k₀` and `y ∈ T(𝒰) \ {0}`, `0 < (candidateAMinus k₀ y) 1` iff `y ∈ levelSetA2 k₀`. -/
theorem candidateAMinus_one_pos_iff_mem_levelSetA2 {k₀ : ℝ} {y : EuclideanSpace ℝ (Fin 2)}
    (hk₀ : 0 < k₀) (hy_mem : y ∈ freqCoverageMap k₀ '' freqAngleDomain k₀) (hy : y ≠ 0) :
    0 < candidateAMinus k₀ y 1 ↔ y ∈ levelSetA2 k₀ := by
  obtain ⟨hy_le, hy_exist⟩ := exists_candidate_one_pos hk₀ hy_mem hy
  have hysq : ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 := by rw [← norm_sq_planarPt, eta_planarPt]
  have ha_plus : candidateAPlus k₀ y 1 =
      y 1 / 2 - (Real.sqrt (k₀ ^ 2 - ‖y‖ ^ 2 / 4) / ‖y‖) * y 0 := by simp [candidateAPlus]; ring
  have ha_minus : candidateAMinus k₀ y 1 =
      y 1 / 2 + (Real.sqrt (k₀ ^ 2 - ‖y‖ ^ 2 / 4) / ‖y‖) * y 0 := by simp [candidateAMinus]; ring
  simp only [levelSetA2, Set.mem_sep_iff]
  by_cases hy0 : y 0 < 0
  · have hle4 : (-y 0) ^ 2 + y 1 ^ 2 ≤ 4 * k₀ ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg y) hy_le 2; linarith
    have hrew : candidateAMinus k₀ y 1 = y 1 / 2 -
        (Real.sqrt (k₀ ^ 2 - ((-y 0) ^ 2 + y 1 ^ 2) / 4) /
          Real.sqrt ((-y 0) ^ 2 + y 1 ^ 2)) * (-y 0) := by
      rw [ha_minus, neg_sq, ← hysq, Real.sqrt_sq (norm_nonneg y)]; ring
    have hrad_eq : k₀ ^ 2 - (-y 0 - k₀) ^ 2 = k₀ ^ 2 - (y 0 + k₀) ^ 2 := by ring
    rw [hrew]
    exact (half_sub_sqrt_pos_iff hk₀ (neg_pos.mpr hy0) hle4).trans
      ⟨fun h ↦ ⟨hy_mem, fun _ ↦ by rwa [← hrad_eq]⟩, fun h ↦ by rw [hrad_eq]; exact h.2 hy0⟩
  · have : 0 ≤ Real.sqrt (k₀ ^ 2 - ‖y‖ ^ 2 / 4) / ‖y‖ := by positivity
    have hge : candidateAPlus k₀ y 1 ≤ candidateAMinus k₀ y 1 := by
      rw [ha_plus, ha_minus]; nlinarith
    exact iff_of_true (by rcases hy_exist with h | h <;> linarith) ⟨hy_mem, fun h ↦ absurd h hy0⟩

private lemma encard_fiber_eq_circle_pairs {k₀ : ℝ} (hk₀ : 0 < k₀)
    (y : EuclideanSpace ℝ (Fin 2)) :
    banachIndicatrix k₀ y =
      {ab : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) |
        ‖ab.1‖ = k₀ ∧ 0 < ab.1 1 ∧ ‖ab.2‖ = k₀ ∧ ab.1 - ab.2 = y}.encard := by
  let Φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
    fun p ↦ (waveVec k₀ p.1, k₀ • (unitCircleParam p.2).1)
  have hbij : Set.BijOn Φ (freqAngleDomain k₀)
      ({a : EuclideanSpace ℝ (Fin 2) | ‖a‖ = k₀ ∧ 0 < a 1} ×ˢ
        {b : EuclideanSpace ℝ (Fin 2) | ‖b‖ = k₀}) :=
    (bijOn_waveVec_Ioo hk₀).prodMap (bijOn_smul_unitCircleParam_Ico hk₀)
  have himg : Φ '' (freqAngleDomain k₀ ∩ freqCoverageMap k₀ ⁻¹' {y}) =
      {ab | ‖ab.1‖ = k₀ ∧ 0 < ab.1 1 ∧ ‖ab.2‖ = k₀ ∧ ab.1 - ab.2 = y} := by
    ext ab; constructor
    · rintro ⟨p, ⟨hp, hpy⟩, rfl⟩
      have hm := hbij.mapsTo hp; exact ⟨hm.1.1, hm.1.2, hm.2, hpy⟩
    · rintro ⟨ha1, ha2, hb, hab⟩
      obtain ⟨p, hp, hp_eq⟩ := hbij.surjOn ⟨⟨ha1, ha2⟩, hb⟩
      refine ⟨p, ⟨hp, ?_⟩, hp_eq⟩
      have h1 : waveVec k₀ p.1 = ab.1 := congr_arg Prod.fst hp_eq
      have h2 : k₀ • (unitCircleParam p.2).1 = ab.2 := congr_arg Prod.snd hp_eq
      simp only [Set.mem_preimage, Set.mem_singleton_iff, freqCoverageMap_def, h1, h2, hab]
  rw [banachIndicatrix_def, ← himg]
  exact ((hbij.injOn.mono Set.inter_subset_left).encard_image).symm

/-- At the origin `y = 0`, `banachIndicatrix k₀ 0 = ⊤` for every `k₀ > 0`. -/
theorem banachIndicatrix_zero {k₀ : ℝ} (hk₀ : 0 < k₀) : banachIndicatrix k₀ 0 = ⊤ := by
  rw [banachIndicatrix_def, Set.encard_eq_top_iff]
  let γ : ℝ → ℝ × ℝ := fun k ↦ (k, Real.arccos (k / k₀))
  have hinj : Function.Injective γ := fun _ _ h ↦ congr_arg Prod.fst h
  have hmaps : γ '' Set.Ioo (-k₀) k₀ ⊆ freqAngleDomain k₀ ∩ freqCoverageMap k₀ ⁻¹' {0} := by
    rintro _ ⟨k, hk, rfl⟩
    have harc_pos : 0 < Real.arccos (k / k₀) :=
      Real.arccos_pos.mpr ((div_lt_iff₀ hk₀).mpr (by linarith [hk.2]))
    have harc_lt : Real.arccos (k / k₀) < Real.pi :=
      Real.arccos_lt_pi.mpr ((lt_div_iff₀ hk₀).mpr (by linarith [hk.1]))
    exact ⟨⟨hk, by linarith [Real.pi_pos], harc_lt⟩,
      by simp [γ, freqCoverageMap_def, waveVec_eq_smul_unitCircleParam_arccos hk]⟩
  exact ((Set.Ioo_infinite (by linarith : -k₀ < k₀)).image hinj.injOn).mono hmaps

/-- Exact pointwise trichotomy for `banachIndicatrix k₀ y` on `T(𝒰)` (`0 < k₀`). -/
theorem banachIndicatrix_trichotomy {k₀ : ℝ} {y : EuclideanSpace ℝ (Fin 2)} (hk₀ : 0 < k₀)
    (hy_mem : y ∈ freqCoverageMap k₀ '' freqAngleDomain k₀) :
    banachIndicatrix k₀ y =
      @ite ℕ∞ (y = 0) (Classical.dec _) ⊤
        (@ite ℕ∞ (‖y‖ < 2 * k₀ ∧ y ∈ levelSetA1 k₀ ∩ levelSetA2 k₀) (Classical.dec _) 2 1) := by
  classical
  split_ifs with hy0 htwo
  · subst hy0; exact banachIndicatrix_zero hk₀
  · rw [encard_fiber_eq_circle_pairs hk₀]
    have hy_le : ‖y‖ ≤ 2 * k₀ := htwo.1.le
    have hp1 := (candidateAPlus_one_pos_iff_mem_levelSetA1 hk₀ hy_mem hy0).mpr htwo.2.1
    have hp2 := (candidateAMinus_one_pos_iff_mem_levelSetA2 hk₀ hy_mem hy0).mpr htwo.2.2
    have hne : (candidateAPlus k₀ y, candidateBPlus k₀ y) ≠
        (candidateAMinus k₀ y, candidateBMinus k₀ y) := fun h ↦
      htwo.1.ne ((candidateAPlus_eq_candidateAMinus_iff hk₀.le hy0 hy_le).mp
        (congr_arg Prod.fst h))
    have hset : {ab : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) |
        ‖ab.1‖ = k₀ ∧ 0 < ab.1 1 ∧ ‖ab.2‖ = k₀ ∧ ab.1 - ab.2 = y} =
        {(candidateAPlus k₀ y, candidateBPlus k₀ y),
          (candidateAMinus k₀ y, candidateBMinus k₀ y)} := by
      ext ⟨a, b⟩
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
      refine ⟨fun ⟨ha1, _, hb, hab⟩ ↦
        (norm_eq_and_sub_eq_iff_candidate hk₀.le hy0 hy_le).mp ⟨ha1, hb, hab⟩, ?_⟩
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · obtain ⟨ha1, hb, hab⟩ := (norm_eq_and_sub_eq_iff_candidate hk₀.le hy0 hy_le).mpr
          (Or.inl ⟨rfl, rfl⟩)
        exact ⟨ha1, hp1, hb, hab⟩
      · obtain ⟨ha1, hb, hab⟩ := (norm_eq_and_sub_eq_iff_candidate hk₀.le hy0 hy_le).mpr
          (Or.inr ⟨rfl, rfl⟩)
        exact ⟨ha1, hp2, hb, hab⟩
    rw [hset, Set.encard_pair hne]
  · obtain ⟨p, hp, hpy⟩ := hy_mem
    have hy_le : ‖y‖ ≤ 2 * k₀ := hpy ▸ norm_freqCoverageMap_le hk₀.le hp
    let S := {ab : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) |
      ‖ab.1‖ = k₀ ∧ 0 < ab.1 1 ∧ ‖ab.2‖ = k₀ ∧ ab.1 - ab.2 = y}
    rw [encard_fiber_eq_circle_pairs hk₀]
    change S.encard = 1
    have hnonempty : S.Nonempty :=
      ⟨(waveVec k₀ p.1, k₀ • (unitCircleParam p.2).1),
        norm_waveVec hk₀.le (abs_lt.mpr ⟨hp.1.1, hp.1.2⟩).le, by simpa using kappa_pos hp.1,
        by simp [norm_smul, abs_of_pos hk₀], hpy⟩
    have hsub : S ⊆ {(candidateAPlus k₀ y, candidateBPlus k₀ y),
        (candidateAMinus k₀ y, candidateBMinus k₀ y)} := by
      rintro ⟨a, b⟩ ⟨ha1, _, hb, hab⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
      exact (norm_eq_and_sub_eq_iff_candidate hk₀.le hy0 hy_le).mp ⟨ha1, hb, hab⟩
    have hone : ∀ q, S ⊆ {q} → S.encard = 1 := fun _ hsq ↦
      le_antisymm ((Set.encard_mono hsq).trans_eq (Set.encard_singleton _))
        (Set.one_le_encard_iff_nonempty.mpr hnonempty)
    by_cases hlt : ‖y‖ < 2 * k₀
    · rcases not_and_or.mp (fun hb ↦ htwo ⟨hlt, hb⟩) with hn1 | hn2
      · have hnp1 := mt (candidateAPlus_one_pos_iff_mem_levelSetA1 hk₀ ⟨p, hp, hpy⟩ hy0).mp hn1
        refine hone (candidateAMinus k₀ y, candidateBMinus k₀ y) fun ab hab ↦ ?_
        rcases hsub hab with rfl | h2
        · exact absurd hab.2.1 hnp1
        · exact h2
      · have hnp2 := mt (candidateAMinus_one_pos_iff_mem_levelSetA2 hk₀ ⟨p, hp, hpy⟩ hy0).mp hn2
        refine hone (candidateAPlus k₀ y, candidateBPlus k₀ y) fun ab hab ↦ ?_
        rcases hsub hab with h1 | h2
        · exact h1
        · rw [Set.mem_singleton_iff] at h2; subst h2; exact absurd hab.2.1 hnp2
    · have ha_eq := (candidateAPlus_eq_candidateAMinus_iff hk₀.le hy0 hy_le).mpr
        (le_antisymm hy_le (not_lt.mp hlt))
      have hb_eq : candidateBPlus k₀ y = candidateBMinus k₀ y := by
        ext i; have hia := congr_arg (· i) ha_eq
        simp only [candidateAPlus, candidateBPlus, candidateAMinus, candidateBMinus,
          PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply] at hia ⊢; linarith
      have hpair_eq : (candidateAMinus k₀ y, candidateBMinus k₀ y) =
          (candidateAPlus k₀ y, candidateBPlus k₀ y) := Prod.ext ha_eq.symm hb_eq.symm
      rw [hpair_eq, Set.pair_eq_singleton] at hsub
      exact hone _ hsub

/-- `banachIndicatrix k₀` vanishes nowhere on `freqCoverageMap k₀ '' freqAngleDomain k₀`. -/
theorem banachIndicatrix_ne_zero_of_mem_image {k₀ : ℝ} {y : EuclideanSpace ℝ (Fin 2)}
    (hy : y ∈ freqCoverageMap k₀ '' freqAngleDomain k₀) : banachIndicatrix k₀ y ≠ 0 := by
  obtain ⟨p, hp, rfl⟩ := hy
  rw [banachIndicatrix_def, ne_eq, Set.encard_eq_zero]
  exact Set.nonempty_iff_ne_empty.mp ⟨p, hp, rfl⟩

end BanachIndicatrix

/-! ### 5. Open Decomposition, Almost-Everywhere Multiplicity, and Change of Variables -/

section OpenDecomposition

/-- Left open double-coverage piece `{(k, φ) ∈ (-k₀, k₀) × (-π, 0) : k < -k₀ cos φ}`. -/
def freqAngleUpperLeft (k₀ : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p.1 ∈ Set.Ioo (-k₀) k₀ ∧ p.2 ∈ Set.Ioo (-Real.pi) 0 ∧ p.1 < -k₀ * Real.cos p.2}

/-- Right open double-coverage piece `{(k, φ) ∈ (-k₀, k₀) × (-π, 0) : -k₀ cos φ < k}`. -/
def freqAngleUpperRight (k₀ : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p.1 ∈ Set.Ioo (-k₀) k₀ ∧ p.2 ∈ Set.Ioo (-Real.pi) 0 ∧ -k₀ * Real.cos p.2 < p.1}

/-- Single-coverage open piece `{(k, φ) ∈ (-k₀, k₀) × (0, π) : k ≠ k₀ cos φ}`. -/
def freqAngleLower (k₀ : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p.1 ∈ Set.Ioo (-k₀) k₀ ∧ p.2 ∈ Set.Ioo 0 Real.pi ∧ p.1 ≠ k₀ * Real.cos p.2}

theorem isOpen_freqAngleUpperLeft (k₀ : ℝ) : IsOpen (freqAngleUpperLeft k₀) := by
  rw [show freqAngleUpperLeft k₀ = (Prod.fst ⁻¹' Set.Ioo (-k₀) k₀ ∩
      Prod.snd ⁻¹' Set.Ioo (-Real.pi) 0) ∩ {p : ℝ × ℝ | p.1 < -k₀ * Real.cos p.2} by
    ext p; simp [freqAngleUpperLeft, and_assoc]]
  exact ((isOpen_Ioo.preimage continuous_fst).inter (isOpen_Ioo.preimage continuous_snd)).inter
    (isOpen_lt continuous_fst ((continuous_const (y := -k₀)).mul
      (Real.continuous_cos.comp continuous_snd)))

theorem isOpen_freqAngleUpperRight (k₀ : ℝ) : IsOpen (freqAngleUpperRight k₀) := by
  rw [show freqAngleUpperRight k₀ = (Prod.fst ⁻¹' Set.Ioo (-k₀) k₀ ∩
      Prod.snd ⁻¹' Set.Ioo (-Real.pi) 0) ∩ {p : ℝ × ℝ | -k₀ * Real.cos p.2 < p.1} by
    ext p; simp [freqAngleUpperRight, and_assoc]]
  exact ((isOpen_Ioo.preimage continuous_fst).inter (isOpen_Ioo.preimage continuous_snd)).inter
    (isOpen_lt ((continuous_const (y := -k₀)).mul
      (Real.continuous_cos.comp continuous_snd)) continuous_fst)

theorem isOpen_freqAngleLower (k₀ : ℝ) : IsOpen (freqAngleLower k₀) := by
  rw [show freqAngleLower k₀ = (Prod.fst ⁻¹' Set.Ioo (-k₀) k₀ ∩
      Prod.snd ⁻¹' Set.Ioo 0 Real.pi) ∩ {p : ℝ × ℝ | p.1 ≠ k₀ * Real.cos p.2} by
    ext p; simp [freqAngleLower, and_assoc]]
  exact ((isOpen_Ioo.preimage continuous_fst).inter (isOpen_Ioo.preimage continuous_snd)).inter
    (isOpen_ne_fun continuous_fst ((continuous_const (y := k₀)).mul
      (Real.continuous_cos.comp continuous_snd)))

theorem measurableSet_freqAngleUpperLeft (k₀ : ℝ) : MeasurableSet (freqAngleUpperLeft k₀) :=
  (isOpen_freqAngleUpperLeft k₀).measurableSet
theorem measurableSet_freqAngleUpperRight (k₀ : ℝ) : MeasurableSet (freqAngleUpperRight k₀) :=
  (isOpen_freqAngleUpperRight k₀).measurableSet
theorem measurableSet_freqAngleLower (k₀ : ℝ) : MeasurableSet (freqAngleLower k₀) :=
  (isOpen_freqAngleLower k₀).measurableSet
theorem freqAngleUpperLeft_subset_freqAngleDomain (k₀ : ℝ) :
    freqAngleUpperLeft k₀ ⊆ freqAngleDomain k₀ := fun _ hp ↦
  ⟨hp.1, hp.2.1.1.le, hp.2.1.2.trans Real.pi_pos⟩
theorem freqAngleUpperRight_subset_freqAngleDomain (k₀ : ℝ) :
    freqAngleUpperRight k₀ ⊆ freqAngleDomain k₀ := fun _ hp ↦
  ⟨hp.1, hp.2.1.1.le, hp.2.1.2.trans Real.pi_pos⟩
theorem freqAngleLower_subset_freqAngleDomain (k₀ : ℝ) :
    freqAngleLower k₀ ⊆ freqAngleDomain k₀ := fun _ hp ↦
  ⟨hp.1, by linarith [Real.pi_pos, hp.2.1.1], hp.2.1.2⟩
theorem disjoint_freqAngleUpperLeft_freqAngleUpperRight (k₀ : ℝ) :
    Disjoint (freqAngleUpperLeft k₀) (freqAngleUpperRight k₀) :=
  Set.disjoint_left.mpr fun _ h₁ h₂ ↦ lt_asymm h₁.2.2 h₂.2.2
theorem disjoint_freqAngleUpperLeft_freqAngleLower (k₀ : ℝ) :
    Disjoint (freqAngleUpperLeft k₀) (freqAngleLower k₀) :=
  Set.disjoint_left.mpr fun _ h₁ h₂ ↦ lt_asymm h₁.2.1.2 h₂.2.1.1
theorem disjoint_freqAngleUpperRight_freqAngleLower (k₀ : ℝ) :
    Disjoint (freqAngleUpperRight k₀) (freqAngleLower k₀) :=
  Set.disjoint_left.mpr fun _ h₁ h₂ ↦ lt_asymm h₁.2.1.2 h₂.2.1.1

/-- Involution `(-k₀ cos φ, arccos (k / k₀) - π)` exchanging `freqAngleUpperLeft k₀` and
`freqAngleUpperRight k₀` along fibers of `freqCoverageMap k₀`. -/
def freqAngleUpperSwap (k₀ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (-k₀ * Real.cos p.2, Real.arccos (p.1 / k₀) - Real.pi)

private lemma freqAngleUpperSwap_mem_strip {k₀ : ℝ} {p : ℝ × ℝ}
    (hk : p.1 ∈ Set.Ioo (-k₀) k₀) (hφ : p.2 ∈ Set.Ioo (-Real.pi) 0) :
    (freqAngleUpperSwap k₀ p).1 ∈ Set.Ioo (-k₀) k₀ ∧
      (freqAngleUpperSwap k₀ p).2 ∈ Set.Ioo (-Real.pi) 0 ∧
      freqAngleUpperSwap k₀ (freqAngleUpperSwap k₀ p) = p ∧
      freqCoverageMap k₀ (freqAngleUpperSwap k₀ p) = freqCoverageMap k₀ p := by
  have hk₀ : 0 < k₀ := by linarith [hk.1, hk.2]
  have hβ : p.2 + Real.pi ∈ Set.Ioo 0 Real.pi := ⟨by linarith [hφ.1], by linarith [hφ.2]⟩
  have hcos_lt : -1 < Real.cos p.2 ∧ Real.cos p.2 < 1 := by
    have heq : -Real.cos p.2 = Real.cos (p.2 + Real.pi) := (Real.cos_add_pi p.2).symm
    have hlt1 : Real.cos (p.2 + Real.pi) < 1 := by
      rw [← Real.cos_zero]
      exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hβ.1.le, hβ.2.le⟩ hβ.1
    have hgt : -1 < Real.cos (p.2 + Real.pi) := by
      rw [← Real.cos_pi]
      exact Real.strictAntiOn_cos ⟨hβ.1.le, hβ.2.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hβ.2
    exact ⟨by linarith, by linarith⟩
  have hk' : -k₀ * Real.cos p.2 ∈ Set.Ioo (-k₀) k₀ := ⟨by nlinarith, by nlinarith⟩
  have hdiv_lt1 : p.1 / k₀ < 1 := (div_lt_iff₀ hk₀).mpr (by linarith [hk.2])
  have hdiv_gt : -1 < p.1 / k₀ := (lt_div_iff₀ hk₀).mpr (by linarith [hk.1])
  have harc : Real.arccos (p.1 / k₀) ∈ Set.Ioo 0 Real.pi :=
    ⟨Real.arccos_pos.mpr hdiv_lt1, Real.arccos_lt_pi.mpr hdiv_gt⟩
  refine ⟨hk', ⟨by dsimp [freqAngleUpperSwap]; linarith [harc.1],
      by dsimp [freqAngleUpperSwap]; linarith [harc.2]⟩, ?_, ?_⟩
  · ext
    · simp only [freqAngleUpperSwap, Real.cos_sub_pi, Real.cos_arccos hdiv_gt.le hdiv_lt1.le]
      field_simp
    · simp only [freqAngleUpperSwap]
      have hd : (-k₀ * Real.cos p.2) / k₀ = Real.cos (p.2 + Real.pi) := by
        rw [Real.cos_add_pi]; field_simp
      rw [hd, Real.arccos_cos hβ.1.le hβ.2.le]; ring
  · refine euclideanFinTwo_ext ?_ ?_
    · simp only [freqCoverageMap_zero_apply, freqAngleUpperSwap, Real.cos_sub_pi,
        Real.cos_arccos hdiv_gt.le hdiv_lt1.le]
      field_simp; ring
    · have hkap : kappa k₀ (-k₀ * Real.cos p.2) = -k₀ * Real.sin p.2 := by
        rw [kappa_def]
        have hsin_neg : Real.sin p.2 < 0 := Real.sin_neg_of_neg_of_neg_pi_lt hφ.2 hφ.1
        have hsq : k₀ ^ 2 - (-k₀ * Real.cos p.2) ^ 2 = (-k₀ * Real.sin p.2) ^ 2 := by
          have := Real.sin_sq_add_cos_sq p.2; nlinarith
        rw [hsq, Real.sqrt_sq (by nlinarith)]
      have hsin_arc : k₀ * Real.sin (Real.arccos (p.1 / k₀) - Real.pi) = -kappa k₀ p.1 := by
        rw [Real.sin_sub_pi, Real.sin_arccos, mul_neg, kappa_def]
        congr 1
        rw [← Real.sqrt_sq hk₀.le, ← Real.sqrt_mul (sq_nonneg k₀)]
        congr 1; rw [Real.sqrt_sq hk₀.le]; field_simp
      simp only [freqCoverageMap_one_apply, freqAngleUpperSwap, hkap, hsin_arc]; ring

private lemma mapsTo_freqAngleUpperSwap_left_right (k₀ : ℝ) :
    Set.MapsTo (freqAngleUpperSwap k₀) (freqAngleUpperLeft k₀) (freqAngleUpperRight k₀) := by
  intro p hp
  obtain ⟨hk', hφ', hinv, _⟩ := freqAngleUpperSwap_mem_strip hp.1 hp.2.1
  have h1 := congr_arg Prod.fst hinv
  dsimp [freqAngleUpperSwap] at h1 ⊢
  exact ⟨hk', hφ', by linarith [hp.2.2]⟩

private lemma mapsTo_freqAngleUpperSwap_right_left (k₀ : ℝ) :
    Set.MapsTo (freqAngleUpperSwap k₀) (freqAngleUpperRight k₀) (freqAngleUpperLeft k₀) := by
  intro p hp
  obtain ⟨hk', hφ', hinv, _⟩ := freqAngleUpperSwap_mem_strip hp.1 hp.2.1
  have h1 := congr_arg Prod.fst hinv
  dsimp [freqAngleUpperSwap] at h1 ⊢
  exact ⟨hk', hφ', by linarith [hp.2.2]⟩

private lemma freqCoverageMap_ne_zero_of_ne_cos {k₀ : ℝ} {p : ℝ × ℝ}
    (hk : p.1 ∈ Set.Ioo (-k₀) k₀) (hφ : p.2 ∈ Set.Ico (-Real.pi) Real.pi)
    (hne : ¬ (0 < p.2 ∧ p.1 = k₀ * Real.cos p.2)) : freqCoverageMap k₀ p ≠ 0 := by
  have hk₀ : 0 < k₀ := by linarith [hk.1, hk.2]
  intro h0
  have heq : waveVec k₀ p.1 = k₀ • (unitCircleParam p.2).1 := sub_eq_zero.mp h0
  rw [waveVec_eq_smul_unitCircleParam_arccos hk] at heq
  have hu : unitCircleParam (Real.arccos (p.1 / k₀)) = unitCircleParam p.2 :=
    Subtype.ext (smul_right_injective _ hk₀.ne' heq)
  have hdiv_lt1 : p.1 / k₀ < 1 := (div_lt_iff₀ hk₀).mpr (by linarith [hk.2])
  have hdiv_gt : -1 < p.1 / k₀ := (lt_div_iff₀ hk₀).mpr (by linarith [hk.1])
  have harc : Real.arccos (p.1 / k₀) ∈ Set.Ioo 0 Real.pi :=
    ⟨Real.arccos_pos.mpr hdiv_lt1, Real.arccos_lt_pi.mpr hdiv_gt⟩
  have hp2 : Real.arccos (p.1 / k₀) = p.2 :=
    injOn_unitCircleParam_Ico ⟨by linarith [Real.pi_pos, harc.1], harc.2⟩ hφ hu
  refine hne ⟨hp2 ▸ harc.1, ?_⟩
  rw [← hp2, Real.cos_arccos hdiv_gt.le hdiv_lt1.le, mul_div_cancel₀ _ hk₀.ne']

private lemma fiber_eq_pair_of_upper {k₀ : ℝ} {p : ℝ × ℝ}
    (hk : p.1 ∈ Set.Ioo (-k₀) k₀) (hφ : p.2 ∈ Set.Ioo (-Real.pi) 0)
    (hne : p.1 ≠ -k₀ * Real.cos p.2) :
    freqAngleDomain k₀ ∩ freqCoverageMap k₀ ⁻¹' {freqCoverageMap k₀ p} =
      {p, freqAngleUpperSwap k₀ p} := by
  have hk₀ : 0 < k₀ := by linarith [hk.1, hk.2]
  obtain ⟨hk', hφ', _, hT⟩ := freqAngleUpperSwap_mem_strip hk hφ
  set y := freqCoverageMap k₀ p
  have hy0 : y ≠ 0 := freqCoverageMap_ne_zero_of_ne_cos hk
    ⟨hφ.1.le, hφ.2.trans Real.pi_pos⟩ (fun h ↦ absurd h.1 (not_lt.mpr hφ.2.le))
  have hy_le : ‖y‖ ≤ 2 * k₀ :=
    norm_freqCoverageMap_le hk₀.le ⟨hk, hφ.1.le, hφ.2.trans Real.pi_pos⟩
  have hpair_ne : p ≠ freqAngleUpperSwap k₀ p := fun h ↦ hne (congr_arg Prod.fst h)
  let Φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
    fun q ↦ (waveVec k₀ q.1, k₀ • (unitCircleParam q.2).1)
  have hinj : Set.InjOn Φ (freqAngleDomain k₀) :=
    ((bijOn_waveVec_Ioo hk₀).prodMap (bijOn_smul_unitCircleParam_Ico hk₀)).injOn
  have hp_dom : p ∈ freqAngleDomain k₀ := ⟨hk, hφ.1.le, hφ.2.trans Real.pi_pos⟩
  have hs_dom : freqAngleUpperSwap k₀ p ∈ freqAngleDomain k₀ :=
    ⟨hk', hφ'.1.le, hφ'.2.trans Real.pi_pos⟩
  have hcand : ∀ q ∈ freqAngleDomain k₀, freqCoverageMap k₀ q = y →
      Φ q = (candidateAPlus k₀ y, candidateBPlus k₀ y) ∨
        Φ q = (candidateAMinus k₀ y, candidateBMinus k₀ y) := fun q hq hqy ↦ by
    have hab : ‖waveVec k₀ q.1‖ = k₀ ∧ ‖k₀ • (unitCircleParam q.2).1‖ = k₀ ∧
        waveVec k₀ q.1 - k₀ • (unitCircleParam q.2).1 = y :=
      ⟨norm_waveVec hk₀.le (abs_lt.mpr ⟨hq.1.1, hq.1.2⟩).le,
        by simp [norm_smul, abs_of_pos hk₀], hqy⟩
    rcases (norm_eq_and_sub_eq_iff_candidate hk₀.le hy0 hy_le).mp hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact Or.inl (Prod.ext ha hb)
    · exact Or.inr (Prod.ext ha hb)
  ext q; constructor
  · rintro ⟨hq_dom, hqy⟩
    have hΦne : Φ p ≠ Φ (freqAngleUpperSwap k₀ p) := fun h ↦ hpair_ne (hinj hp_dom hs_dom h)
    rcases hcand p hp_dom rfl with hp1 | hp2 <;>
      rcases hcand _ hs_dom hT with hs1 | hs2 <;>
      rcases hcand q hq_dom hqy with hq1 | hq2
    · exact absurd (hp1.trans hs1.symm) hΦne
    · exact absurd (hp1.trans hs1.symm) hΦne
    · exact Or.inl (hinj hq_dom hp_dom (hq1.trans hp1.symm))
    · exact Or.inr (hinj hq_dom hs_dom (hq2.trans hs2.symm))
    · exact Or.inr (hinj hq_dom hs_dom (hq1.trans hs1.symm))
    · exact Or.inl (hinj hq_dom hp_dom (hq2.trans hp2.symm))
    · exact absurd (hp2.trans hs2.symm) hΦne
    · exact absurd (hp2.trans hs2.symm) hΦne
  · rintro (rfl | rfl)
    · exact ⟨hp_dom, rfl⟩
    · exact ⟨hs_dom, hT⟩

/-- Multiplicity `banachIndicatrix k₀ (T p) = 2` on `freqAngleUpperLeft k₀`. -/
theorem banachIndicatrix_eq_two_of_mem_freqAngleUpperLeft {k₀ : ℝ} {p : ℝ × ℝ}
    (hp : p ∈ freqAngleUpperLeft k₀) : banachIndicatrix k₀ (freqCoverageMap k₀ p) = 2 := by
  rw [banachIndicatrix_def, fiber_eq_pair_of_upper hp.1 hp.2.1 hp.2.2.ne,
    Set.encard_pair (fun h ↦ hp.2.2.ne (congr_arg Prod.fst h))]

/-- Multiplicity `banachIndicatrix k₀ (T p) = 2` on `freqAngleUpperRight k₀`. -/
theorem banachIndicatrix_eq_two_of_mem_freqAngleUpperRight {k₀ : ℝ} {p : ℝ × ℝ}
    (hp : p ∈ freqAngleUpperRight k₀) : banachIndicatrix k₀ (freqCoverageMap k₀ p) = 2 := by
  rw [banachIndicatrix_def, fiber_eq_pair_of_upper hp.1 hp.2.1 hp.2.2.ne',
    Set.encard_pair (fun h ↦ hp.2.2.ne' (congr_arg Prod.fst h))]

/-- Multiplicity `banachIndicatrix k₀ (T p) = 1` on `freqAngleLower k₀`. -/
theorem banachIndicatrix_eq_one_of_mem_freqAngleLower {k₀ : ℝ} {p : ℝ × ℝ}
    (hp : p ∈ freqAngleLower k₀) : banachIndicatrix k₀ (freqCoverageMap k₀ p) = 1 := by
  have hk₀ : 0 < k₀ := by linarith [hp.1.1, hp.1.2]
  have hp_dom := freqAngleLower_subset_freqAngleDomain k₀ hp
  set y := freqCoverageMap k₀ p
  have hy0 : y ≠ 0 := freqCoverageMap_ne_zero_of_ne_cos hp.1 hp_dom.2 (fun h ↦ hp.2.2 h.2)
  have hy_le : ‖y‖ ≤ 2 * k₀ := norm_freqCoverageMap_le hk₀.le hp_dom
  set a₀ := waveVec k₀ p.1
  set b₀ := k₀ • (unitCircleParam p.2).1
  have ha₀_pos : 0 < a₀ 1 := by simpa [a₀] using kappa_pos hp.1
  have hab₀ : ‖a₀‖ = k₀ ∧ ‖b₀‖ = k₀ ∧ a₀ - b₀ = y :=
    ⟨norm_waveVec hk₀.le (abs_lt.mpr ⟨hp.1.1, hp.1.2⟩).le,
      by simp [b₀, norm_smul, abs_of_pos hk₀], rfl⟩
  have hab_neg : ‖-b₀‖ = k₀ ∧ ‖-a₀‖ = k₀ ∧ (-b₀) - (-a₀) = y :=
    ⟨by simp [hab₀.2.1], by simp [hab₀.1],
      by ext i; simp [a₀, b₀, y, freqCoverageMap_def]; ring⟩
  have hb₀_neg : (-b₀) 1 < 0 := by
    simp only [b₀, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, unitCircleParam_one_apply,
      Left.neg_neg_iff]
    exact mul_pos hk₀ (Real.sin_pos_of_pos_of_lt_pi hp.2.1.1 hp.2.1.2)
  have hne_ab : (a₀, b₀) ≠ (-b₀, -a₀) := fun h ↦ by
    have h1 : a₀ 1 = (-b₀) 1 := congr_arg (fun q ↦ q.1 1) h; linarith
  have huniq : {ab : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) |
      ‖ab.1‖ = k₀ ∧ 0 < ab.1 1 ∧ ‖ab.2‖ = k₀ ∧ ab.1 - ab.2 = y} = {(a₀, b₀)} := by
    ext ⟨a, b⟩
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq]
    refine ⟨fun ⟨ha1, ha_pos, hb1, hab⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ by
      subst h1 h2; exact ⟨hab₀.1, ha₀_pos, hab₀.2.1, hab₀.2.2⟩⟩
    rcases (norm_eq_and_sub_eq_iff_candidate hk₀.le hy0 hy_le).mp hab₀ with h0p | h0m <;>
      rcases (norm_eq_and_sub_eq_iff_candidate hk₀.le hy0 hy_le).mp hab_neg with hnp | hnm <;>
      rcases (norm_eq_and_sub_eq_iff_candidate hk₀.le hy0 hy_le).mp ⟨ha1, hb1, hab⟩ with hp' | hm'
    · exact absurd (Prod.ext (h0p.1.trans hnp.1.symm) (h0p.2.trans hnp.2.symm)) hne_ab
    · exact absurd (Prod.ext (h0p.1.trans hnp.1.symm) (h0p.2.trans hnp.2.symm)) hne_ab
    · exact ⟨hp'.1.trans h0p.1.symm, hp'.2.trans h0p.2.symm⟩
    · have ha_eq : a = -b₀ := hm'.1.trans hnm.1.symm; linarith [ha_eq ▸ ha_pos, hb₀_neg]
    · have ha_eq : a = -b₀ := hp'.1.trans hnp.1.symm; linarith [ha_eq ▸ ha_pos, hb₀_neg]
    · exact ⟨hm'.1.trans h0m.1.symm, hm'.2.trans h0m.2.symm⟩
    · exact absurd (Prod.ext (h0m.1.trans hnm.1.symm) (h0m.2.trans hnm.2.symm)) hne_ab
    · exact absurd (Prod.ext (h0m.1.trans hnm.1.symm) (h0m.2.trans hnm.2.symm)) hne_ab
  rw [encard_fiber_eq_circle_pairs hk₀, huniq, Set.encard_singleton]

theorem injOn_freqCoverageMap_freqAngleUpperLeft (k₀ : ℝ) :
    Set.InjOn (freqCoverageMap k₀) (freqAngleUpperLeft k₀) := by
  intro p hp q hq heq
  have hmem : q ∈ freqAngleDomain k₀ ∩ freqCoverageMap k₀ ⁻¹' {freqCoverageMap k₀ p} :=
    ⟨freqAngleUpperLeft_subset_freqAngleDomain k₀ hq, heq.symm⟩
  rw [fiber_eq_pair_of_upper hp.1 hp.2.1 hp.2.2.ne] at hmem
  exact hmem.resolve_right (fun h ↦ lt_asymm (h ▸ hq).2.2
    (mapsTo_freqAngleUpperSwap_left_right k₀ hp).2.2) |>.symm

theorem injOn_freqCoverageMap_freqAngleUpperRight (k₀ : ℝ) :
    Set.InjOn (freqCoverageMap k₀) (freqAngleUpperRight k₀) := by
  intro p hp q hq heq
  have hmem : q ∈ freqAngleDomain k₀ ∩ freqCoverageMap k₀ ⁻¹' {freqCoverageMap k₀ p} :=
    ⟨freqAngleUpperRight_subset_freqAngleDomain k₀ hq, heq.symm⟩
  rw [fiber_eq_pair_of_upper hp.1 hp.2.1 hp.2.2.ne'] at hmem
  exact hmem.resolve_right (fun h ↦ lt_asymm (h ▸ hq).2.2
    (mapsTo_freqAngleUpperSwap_right_left k₀ hp).2.2) |>.symm

theorem injOn_freqCoverageMap_freqAngleLower (k₀ : ℝ) :
    Set.InjOn (freqCoverageMap k₀) (freqAngleLower k₀) := by
  intro p hp q hq heq
  obtain ⟨r, hr⟩ := Set.encard_eq_one.mp (banachIndicatrix_eq_one_of_mem_freqAngleLower hp)
  have hp_mem : p ∈ ({r} : Set (ℝ × ℝ)) := hr ▸ ⟨freqAngleLower_subset_freqAngleDomain k₀ hp, rfl⟩
  have hq_mem : q ∈ ({r} : Set (ℝ × ℝ)) :=
    hr ▸ ⟨freqAngleLower_subset_freqAngleDomain k₀ hq, heq.symm⟩
  exact hp_mem.trans hq_mem.symm

/-- Both open double-coverage pieces have the exact same image under `freqCoverageMap k₀`. -/
theorem image_freqAngleUpperLeft_eq_image_freqAngleUpperRight (k₀ : ℝ) :
    freqCoverageMap k₀ '' freqAngleUpperLeft k₀ =
      freqCoverageMap k₀ '' freqAngleUpperRight k₀ := by
  ext y; constructor <;> rintro ⟨p, hp, rfl⟩
  · exact ⟨freqAngleUpperSwap k₀ p, mapsTo_freqAngleUpperSwap_left_right k₀ hp,
      (freqAngleUpperSwap_mem_strip hp.1 hp.2.1).2.2.2⟩
  · exact ⟨freqAngleUpperSwap k₀ p, mapsTo_freqAngleUpperSwap_right_left k₀ hp,
      (freqAngleUpperSwap_mem_strip hp.1 hp.2.1).2.2.2⟩

/-- Disjointness of the double-coverage and single-coverage open images in `ℝ²`. -/
theorem disjoint_image_freqAngleUpperLeft_image_freqAngleLower (k₀ : ℝ) :
    Disjoint (freqCoverageMap k₀ '' freqAngleUpperLeft k₀)
      (freqCoverageMap k₀ '' freqAngleLower k₀) := by
  refine Set.disjoint_left.mpr ?_
  rintro y ⟨p, hp, rfl⟩ ⟨q, hq, heq⟩
  have h2 := banachIndicatrix_eq_two_of_mem_freqAngleUpperLeft hp
  have h1 := heq ▸ banachIndicatrix_eq_one_of_mem_freqAngleLower hq
  exact absurd (h1.symm.trans h2) (by decide)

/-- The complement of the three open pieces inside `freqAngleDomain k₀` is a Lebesgue null set. -/
theorem volume_freqAngleDomain_diff_union_eq_zero (k₀ : ℝ) :
    volume (freqAngleDomain k₀ \
      (freqAngleUpperLeft k₀ ∪ freqAngleUpperRight k₀ ∪ freqAngleLower k₀)) = 0 := by
  set N := freqAngleDomain k₀ \
    (freqAngleUpperLeft k₀ ∪ freqAngleUpperRight k₀ ∪ freqAngleLower k₀)
  have hN_meas : MeasurableSet N := (measurableSet_freqAngleDomain k₀).diff
    (((measurableSet_freqAngleUpperLeft k₀).union (measurableSet_freqAngleUpperRight k₀)).union
      (measurableSet_freqAngleLower k₀))
  rw [Measure.volume_eq_prod, ← lintegral_indicator_one hN_meas,
    lintegral_prod _ (measurable_one.indicator hN_meas).aemeasurable]
  suffices hslice : ∀ k : ℝ, (∫⁻ φ : ℝ, N.indicator 1 (k, φ)) = 0 by simp [hslice]
  intro k
  by_cases hk : k ∈ Set.Ioo (-k₀) k₀
  · have hk₀ : 0 < k₀ := by linarith [hk.1, hk.2]
    let F : Finset ℝ := {-Real.pi, 0, -Real.arccos (-k / k₀), Real.arccos (k / k₀)}
    have hsub : {φ : ℝ | (k, φ) ∈ N} ⊆ (F : Set ℝ) := by
      intro φ ⟨⟨_, hφ⟩, hnot⟩
      simp only [F, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      rcases lt_trichotomy φ 0 with hneg | rfl | hpos
      · rcases eq_or_lt_of_le hφ.1 with heq | hgt
        · exact Or.inl heq.symm
        · rcases lt_trichotomy k (-k₀ * Real.cos φ) with hlt | hk_eq | hgt'
          · exact absurd (Or.inl (Or.inl ⟨hk, ⟨hgt, hneg⟩, hlt⟩)) hnot
          · right; right; left
            have hd : -k / k₀ = Real.cos (-φ) := by rw [Real.cos_neg, hk_eq]; field_simp
            have h1 := Real.arccos_cos (by linarith : 0 ≤ -φ) (by linarith : -φ ≤ Real.pi)
            linarith [congr_arg Real.arccos hd]
          · exact absurd (Or.inl (Or.inr ⟨hk, ⟨hgt, hneg⟩, hgt'⟩)) hnot
      · exact Or.inr (Or.inl rfl)
      · by_cases hk_eq : k = k₀ * Real.cos φ
        · right; right; right
          have hd : k / k₀ = Real.cos φ := by rw [hk_eq]; field_simp
          rw [hd, Real.arccos_cos hpos.le hφ.2.le]
        · exact absurd (Or.inr ⟨hk, ⟨hpos, hφ.2⟩, hk_eq⟩) hnot
    have heq_ind : (fun φ : ℝ ↦ N.indicator (1 : ℝ × ℝ → ℝ≥0∞) (k, φ)) =
        ((fun φ : ℝ ↦ (k, φ)) ⁻¹' N).indicator 1 := by
      ext φ; by_cases hm : (k, φ) ∈ N <;> simp [hm]
    have hslice_m : MeasurableSet ((fun φ : ℝ ↦ (k, φ)) ⁻¹' N) :=
      hN_meas.preimage (measurable_const.prodMk measurable_id)
    rw [show (∫⁻ φ : ℝ, N.indicator 1 (k, φ)) =
        ∫⁻ φ : ℝ, ((fun φ : ℝ ↦ (k, φ)) ⁻¹' N).indicator 1 φ by rw [heq_ind],
      lintegral_indicator_one hslice_m]
    exact measure_mono_null hsub (F.countable_toSet.measure_zero volume)
  · have hemp : ∀ φ : ℝ, N.indicator (1 : ℝ × ℝ → ℝ≥0∞) (k, φ) = 0 := fun φ ↦
      Set.indicator_of_notMem (fun (h : (k, φ) ∈ N) ↦ hk h.1.1) _
    simp [hemp]

/-- The image under `freqCoverageMap k₀` of the boundary/critical complement in `freqAngleDomain k₀`
has two-dimensional Lebesgue measure zero. -/
theorem volume_image_freqAngleDomain_diff_union_eq_zero (k₀ : ℝ) :
    volume (freqCoverageMap k₀ '' (freqAngleDomain k₀ \
      (freqAngleUpperLeft k₀ ∪ freqAngleUpperRight k₀ ∪ freqAngleLower k₀))) = 0 := by
  set N := freqAngleDomain k₀ \
    (freqAngleUpperLeft k₀ ∪ freqAngleUpperRight k₀ ∪ freqAngleLower k₀)
  have hN_meas : MeasurableSet N := (measurableSet_freqAngleDomain k₀).diff
    (((measurableSet_freqAngleUpperLeft k₀).union (measurableSet_freqAngleUpperRight k₀)).union
      (measurableSet_freqAngleLower k₀))
  let N' : Set (EuclideanSpace ℝ (Fin 2)) := prodEquivEuclideanFinTwo.symm ⁻¹' N
  have hN'_zero : volume N' = 0 := by
    rw [measurePreserving_prodEquivEuclideanFinTwo_symm.measure_preimage hN_meas.nullMeasurableSet]
    exact volume_freqAngleDomain_diff_union_eq_zero k₀
  have hdiff : DifferentiableOn ℝ (freqCoverageMapEuclidean k₀) N' := fun _ hq ↦
    (hasFDerivAt_freqCoverageMapEuclidean hq.1.1).differentiableAt.differentiableWithinAt
  have himg : freqCoverageMap k₀ '' N = freqCoverageMapEuclidean k₀ '' N' := by
    ext y; simp only [N', freqCoverageMapEuclidean, Function.comp_apply, Set.mem_image,
      Set.mem_preimage]
    exact ⟨fun ⟨p, hp, hpy⟩ ↦ ⟨prodEquivEuclideanFinTwo p, by simpa using hp, by simpa using hpy⟩,
      fun ⟨q, hq, hqy⟩ ↦ ⟨prodEquivEuclideanFinTwo.symm q, hq, hqy⟩⟩
  rw [himg]
  exact MeasureTheory.addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hdiff
    hN'_zero

/-- Almost everywhere on `freqAngleDomain k₀`, `banachIndicatrix k₀ (T(k, φ))` equals `2` when
`φ < 0` and `1` when `0 ≤ φ`. -/
theorem ae_banachIndicatrix_freqCoverageMap (k₀ : ℝ) :
    ∀ᵐ p ∂volume.restrict (freqAngleDomain k₀),
      banachIndicatrix k₀ (freqCoverageMap k₀ p) = if p.2 < 0 then 2 else 1 := by
  rw [ae_restrict_iff' (measurableSet_freqAngleDomain k₀), eventually_iff_exists_mem]
  refine ⟨(freqAngleDomain k₀ \
      (freqAngleUpperLeft k₀ ∪ freqAngleUpperRight k₀ ∪ freqAngleLower k₀))ᶜ,
    compl_mem_ae_iff.mpr (volume_freqAngleDomain_diff_union_eq_zero k₀), fun p hp hdom ↦ ?_⟩
  have hunion : p ∈ freqAngleUpperLeft k₀ ∪ freqAngleUpperRight k₀ ∪ freqAngleLower k₀ := by
    by_contra hnot; exact hp ⟨hdom, hnot⟩
  rcases hunion with (hL | hR) | hLow
  · simp [hL.2.1.2, banachIndicatrix_eq_two_of_mem_freqAngleUpperLeft hL]
  · simp [hR.2.1.2, banachIndicatrix_eq_two_of_mem_freqAngleUpperRight hR]
  · simp [not_lt.mpr hLow.2.1.1.le, banachIndicatrix_eq_one_of_mem_freqAngleLower hLow]

private lemma integral_image_open_piece {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k₀ : ℝ} {U : Set (ℝ × ℝ)} (hU_meas : MeasurableSet U)
    (hU_strip : ∀ p ∈ U, p.1 ∈ Set.Ioo (-k₀) k₀) (hU_inj : Set.InjOn (freqCoverageMap k₀) U) :
    MeasurableSet (freqCoverageMap k₀ '' U) ∧
      (∀ G : EuclideanSpace ℝ (Fin 2) → E,
        (IntegrableOn G (freqCoverageMap k₀ '' U) volume ↔
          IntegrableOn (fun p ↦ |jacobianDetFreqCoverage k₀ p| • G (freqCoverageMap k₀ p))
            U volume) ∧
        (∫ y in freqCoverageMap k₀ '' U, G y) =
          ∫ p in U, |jacobianDetFreqCoverage k₀ p| • G (freqCoverageMap k₀ p)) := by
  let U' : Set (EuclideanSpace ℝ (Fin 2)) := prodEquivEuclideanFinTwo.symm ⁻¹' U
  have hU'_meas : MeasurableSet U' := prodEquivEuclideanFinTwo.symm.continuous.measurable hU_meas
  have hf' : ∀ q ∈ U', HasFDerivWithinAt (freqCoverageMapEuclidean k₀)
      (fderivFreqCoverageEuclidean k₀ (prodEquivEuclideanFinTwo.symm q)) U' q := fun q hq ↦
    (hasFDerivAt_freqCoverageMapEuclidean (hU_strip _ hq)).hasFDerivWithinAt
  have hinj' : Set.InjOn (freqCoverageMapEuclidean k₀) U' := fun _ h₁ _ h₂ heq ↦
    prodEquivEuclideanFinTwo.symm.injective (hU_inj h₁ h₂ heq)
  have himg : freqCoverageMap k₀ '' U = freqCoverageMapEuclidean k₀ '' U' := by
    ext y; simp only [U', freqCoverageMapEuclidean, Function.comp_apply, Set.mem_image,
      Set.mem_preimage]
    exact ⟨fun ⟨p, hp, hpy⟩ ↦ ⟨prodEquivEuclideanFinTwo p, by simpa using hp, by simpa using hpy⟩,
      fun ⟨q, hq, hqy⟩ ↦ ⟨prodEquivEuclideanFinTwo.symm q, hq, hqy⟩⟩
  refine ⟨himg ▸ MeasureTheory.measurable_image_of_fderivWithin hU'_meas hf' hinj', fun G ↦ ?_⟩
  have hmp := measurePreserving_prodEquivEuclideanFinTwo_symm
  have hme := prodEquivEuclideanFinTwo.symm.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  let H : ℝ × ℝ → E := fun p ↦ |jacobianDetFreqCoverage k₀ p| • G (freqCoverageMap k₀ p)
  have hH_comp : (fun q : EuclideanSpace ℝ (Fin 2) ↦
      |(fderivFreqCoverageEuclidean k₀ (prodEquivEuclideanFinTwo.symm q)).det| •
        G (freqCoverageMapEuclidean k₀ q)) = H ∘ prodEquivEuclideanFinTwo.symm := by
    ext q; simp [H, freqCoverageMapEuclidean, det_fderivFreqCoverageEuclidean]
  exact ⟨by rw [himg, MeasureTheory.integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
      hU'_meas hf' hinj' G, hH_comp]; exact hmp.integrableOn_comp_preimage (f := H) (s := U) hme,
    by rw [himg, MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume hU'_meas hf'
      hinj' G, hH_comp]; exact hmp.setIntegral_preimage_emb hme H U⟩

theorem measurableSet_image_freqAngleUpperLeft (k₀ : ℝ) :
    MeasurableSet (freqCoverageMap k₀ '' freqAngleUpperLeft k₀) :=
  (integral_image_open_piece (E := ℝ) (measurableSet_freqAngleUpperLeft k₀) (fun _ hp ↦ hp.1)
    (injOn_freqCoverageMap_freqAngleUpperLeft k₀)).1

theorem measurableSet_image_freqAngleLower (k₀ : ℝ) :
    MeasurableSet (freqCoverageMap k₀ '' freqAngleLower k₀) :=
  (integral_image_open_piece (E := ℝ) (measurableSet_freqAngleLower k₀) (fun _ hp ↦ hp.1)
    (injOn_freqCoverageMap_freqAngleLower k₀)).1

private lemma ae_eq_freqAngleDomain_union (k₀ : ℝ) :
    (freqAngleDomain k₀ : Set (ℝ × ℝ)) =ᵐ[volume]
      freqAngleUpperLeft k₀ ∪ freqAngleUpperRight k₀ ∪ freqAngleLower k₀ := by
  have hsub : freqAngleUpperLeft k₀ ∪ freqAngleUpperRight k₀ ∪ freqAngleLower k₀ ⊆
      freqAngleDomain k₀ :=
    Set.union_subset (Set.union_subset (freqAngleUpperLeft_subset_freqAngleDomain k₀)
      (freqAngleUpperRight_subset_freqAngleDomain k₀)) (freqAngleLower_subset_freqAngleDomain k₀)
  rw [(Set.union_sdiff_cancel hsub).symm]
  exact union_ae_eq_left_of_ae_eq_empty
    (ae_eq_empty.mpr (volume_freqAngleDomain_diff_union_eq_zero k₀))

private lemma ae_eq_image_freqAngleDomain_union (k₀ : ℝ) :
    freqCoverageMap k₀ '' freqAngleDomain k₀ =ᵐ[volume]
      freqCoverageMap k₀ '' freqAngleUpperLeft k₀ ∪
        freqCoverageMap k₀ '' freqAngleLower k₀ := by
  set U := freqAngleUpperLeft k₀ ∪ freqAngleUpperRight k₀ ∪ freqAngleLower k₀
  have hsub : U ⊆ freqAngleDomain k₀ :=
    Set.union_subset (Set.union_subset (freqAngleUpperLeft_subset_freqAngleDomain k₀)
      (freqAngleUpperRight_subset_freqAngleDomain k₀)) (freqAngleLower_subset_freqAngleDomain k₀)
  have himg : freqCoverageMap k₀ '' freqAngleDomain k₀ =
      (freqCoverageMap k₀ '' freqAngleUpperLeft k₀ ∪ freqCoverageMap k₀ '' freqAngleLower k₀) ∪
        freqCoverageMap k₀ '' (freqAngleDomain k₀ \ U) := by
    conv_lhs => rw [← Set.union_sdiff_cancel hsub]
    rw [Set.image_union, Set.image_union, Set.image_union,
      ← image_freqAngleUpperLeft_eq_image_freqAngleUpperRight, Set.union_self]
  rw [himg]
  exact union_ae_eq_left_of_ae_eq_empty
    (ae_eq_empty.mpr (volume_image_freqAngleDomain_diff_union_eq_zero k₀))

/-- Integrability equivalence for Bochner change of variables along `freqCoverageMap k₀` on
`freqAngleDomain k₀`. -/
theorem integrableOn_image_freqCoverageMap_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {k₀ : ℝ} (G : EuclideanSpace ℝ (Fin 2) → E) :
    IntegrableOn G (freqCoverageMap k₀ '' freqAngleDomain k₀) volume ↔
      IntegrableOn (fun p ↦
        (|jacobianDetFreqCoverage k₀ p| /
          ((banachIndicatrix k₀ (freqCoverageMap k₀ p)).toNat : ℝ)) •
          G (freqCoverageMap k₀ p)) (freqAngleDomain k₀) volume := by
  let F : ℝ × ℝ → E := fun p ↦
    (|jacobianDetFreqCoverage k₀ p| /
      ((banachIndicatrix k₀ (freqCoverageMap k₀ p)).toNat : ℝ)) • G (freqCoverageMap k₀ p)
  let H : ℝ × ℝ → E := fun p ↦ |jacobianDetFreqCoverage k₀ p| • G (freqCoverageMap k₀ p)
  have hP1 := (integral_image_open_piece (measurableSet_freqAngleUpperLeft k₀) (fun _ hp ↦ hp.1)
    (injOn_freqCoverageMap_freqAngleUpperLeft k₀)).2 G
  have hP2 := (integral_image_open_piece (measurableSet_freqAngleUpperRight k₀) (fun _ hp ↦ hp.1)
    (injOn_freqCoverageMap_freqAngleUpperRight k₀)).2 G
  have hP3 := (integral_image_open_piece (measurableSet_freqAngleLower k₀) (fun _ hp ↦ hp.1)
    (injOn_freqCoverageMap_freqAngleLower k₀)).2 G
  have hhalf : ∀ (S : Set (ℝ × ℝ)), MeasurableSet S →
      (∀ p ∈ S, banachIndicatrix k₀ (freqCoverageMap k₀ p) = 2) →
      (IntegrableOn F S volume ↔ IntegrableOn H S volume) := fun S hs hcard ↦ by
    have hcongr : Set.EqOn F (fun p ↦ (2⁻¹ : ℝ) • H p) S := fun p hp ↦ by
      simp [F, H, hcard p hp, div_eq_inv_mul, smul_smul]
    rw [integrableOn_congr_fun hcongr hs]
    refine ⟨fun h ↦ ?_, fun h ↦ h.smul (2⁻¹ : ℝ)⟩
    have h2 : Integrable (fun p ↦ (2 : ℝ) • ((2⁻¹ : ℝ) • H p)) (volume.restrict S) := h.smul 2
    simpa [IntegrableOn, smul_smul] using h2
  have hF1 := hhalf _ (measurableSet_freqAngleUpperLeft k₀)
    fun _ hp ↦ banachIndicatrix_eq_two_of_mem_freqAngleUpperLeft hp
  have hF2 := hhalf _ (measurableSet_freqAngleUpperRight k₀)
    fun _ hp ↦ banachIndicatrix_eq_two_of_mem_freqAngleUpperRight hp
  have hF3 : IntegrableOn F (freqAngleLower k₀) volume ↔
      IntegrableOn H (freqAngleLower k₀) volume :=
    integrableOn_congr_fun
      (fun p hp ↦ by simp [F, H, banachIndicatrix_eq_one_of_mem_freqAngleLower hp])
      (measurableSet_freqAngleLower k₀)
  rw [IntegrableOn, Measure.restrict_congr_set (ae_eq_image_freqAngleDomain_union k₀),
    ← IntegrableOn, integrableOn_union, hP1.1, hP3.1]
  conv_rhs =>
    rw [IntegrableOn, Measure.restrict_congr_set (ae_eq_freqAngleDomain_union k₀), ← IntegrableOn,
      integrableOn_union, integrableOn_union]
  rw [hF1, hF2, hF3, ← hP1.1, ← hP2.1, ← image_freqAngleUpperLeft_eq_image_freqAngleUpperRight,
    and_self]

/-- Banach-indicatrix Bochner change-of-variables formula on
`freqCoverageMap k₀ '' freqAngleDomain k₀`. -/
theorem integral_image_freqCoverageMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k₀ : ℝ) (G : EuclideanSpace ℝ (Fin 2) → E) :
    (∫ y in freqCoverageMap k₀ '' freqAngleDomain k₀, G y) =
      ∫ p in freqAngleDomain k₀,
        (|jacobianDetFreqCoverage k₀ p| /
          ((banachIndicatrix k₀ (freqCoverageMap k₀ p)).toNat : ℝ)) •
          G (freqCoverageMap k₀ p) := by
  let F : ℝ × ℝ → E := fun p ↦
    (|jacobianDetFreqCoverage k₀ p| /
      ((banachIndicatrix k₀ (freqCoverageMap k₀ p)).toNat : ℝ)) • G (freqCoverageMap k₀ p)
  let H : ℝ × ℝ → E := fun p ↦ |jacobianDetFreqCoverage k₀ p| • G (freqCoverageMap k₀ p)
  by_cases hG : IntegrableOn G (freqCoverageMap k₀ '' freqAngleDomain k₀) volume
  · have hF := (integrableOn_image_freqCoverageMap_iff G).mp hG
    obtain ⟨hGA, hGB⟩ := integrableOn_union.mp (show IntegrableOn G _ volume by
      rwa [IntegrableOn, ← Measure.restrict_congr_set (ae_eq_image_freqAngleDomain_union k₀)])
    obtain ⟨hF12, hF3⟩ := integrableOn_union.mp (show IntegrableOn F _ volume by
      rwa [IntegrableOn, ← Measure.restrict_congr_set (ae_eq_freqAngleDomain_union k₀)])
    obtain ⟨hF1, hF2⟩ := integrableOn_union.mp hF12
    have hP1 := (integral_image_open_piece (measurableSet_freqAngleUpperLeft k₀) (fun _ hp ↦ hp.1)
      (injOn_freqCoverageMap_freqAngleUpperLeft k₀)).2 G
    have hP2 := (integral_image_open_piece (measurableSet_freqAngleUpperRight k₀) (fun _ hp ↦ hp.1)
      (injOn_freqCoverageMap_freqAngleUpperRight k₀)).2 G
    have hP3 := (integral_image_open_piece (measurableSet_freqAngleLower k₀) (fun _ hp ↦ hp.1)
      (injOn_freqCoverageMap_freqAngleLower k₀)).2 G
    rw [Measure.restrict_congr_set (ae_eq_image_freqAngleDomain_union k₀),
      Measure.restrict_congr_set (ae_eq_freqAngleDomain_union k₀),
      setIntegral_union (disjoint_image_freqAngleUpperLeft_image_freqAngleLower k₀)
        (measurableSet_image_freqAngleLower k₀) hGA hGB,
      setIntegral_union ((disjoint_freqAngleUpperLeft_freqAngleLower k₀).union_left
        (disjoint_freqAngleUpperRight_freqAngleLower k₀)) (measurableSet_freqAngleLower k₀)
        hF12 hF3,
      setIntegral_union (disjoint_freqAngleUpperLeft_freqAngleUpperRight k₀)
        (measurableSet_freqAngleUpperRight k₀) hF1 hF2]
    have hI1 : (∫ p in freqAngleUpperLeft k₀, F p) =
        (2⁻¹ : ℝ) • ∫ y in freqCoverageMap k₀ '' freqAngleUpperLeft k₀, G y := by
      have hc : Set.EqOn F (fun p ↦ (2⁻¹ : ℝ) • H p) (freqAngleUpperLeft k₀) := fun p hp ↦ by
        simp [F, H, banachIndicatrix_eq_two_of_mem_freqAngleUpperLeft hp, div_eq_inv_mul, smul_smul]
      rw [setIntegral_congr_fun (measurableSet_freqAngleUpperLeft k₀) hc, integral_smul, ← hP1.2]
    have hI2 : (∫ p in freqAngleUpperRight k₀, F p) =
        (2⁻¹ : ℝ) • ∫ y in freqCoverageMap k₀ '' freqAngleUpperLeft k₀, G y := by
      have hc : Set.EqOn F (fun p ↦ (2⁻¹ : ℝ) • H p) (freqAngleUpperRight k₀) := fun p hp ↦ by
        simp [F, H, banachIndicatrix_eq_two_of_mem_freqAngleUpperRight hp, div_eq_inv_mul,
          smul_smul]
      rw [setIntegral_congr_fun (measurableSet_freqAngleUpperRight k₀) hc, integral_smul, ← hP2.2,
        image_freqAngleUpperLeft_eq_image_freqAngleUpperRight]
    have hI3 : (∫ p in freqAngleLower k₀, F p) =
        ∫ y in freqCoverageMap k₀ '' freqAngleLower k₀, G y := by
      have hc : Set.EqOn F H (freqAngleLower k₀) := fun p hp ↦ by
        simp [F, H, banachIndicatrix_eq_one_of_mem_freqAngleLower hp]
      rw [setIntegral_congr_fun (measurableSet_freqAngleLower k₀) hc, ← hP3.2]
    rw [hI1, hI2, hI3, ← add_smul]; norm_num
  · rw [integral_undef hG, integral_undef (mt (integrableOn_image_freqCoverageMap_iff G).mpr hG)]

end OpenDecomposition

end Papers.arxiv_2403_16835
