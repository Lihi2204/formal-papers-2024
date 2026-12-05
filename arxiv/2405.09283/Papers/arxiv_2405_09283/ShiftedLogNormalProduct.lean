module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fredrik Berggren, "Bounds and
   Approximations for the Distribution of a Sum of Lognormal Random Variables", arXiv:2405.09283
   (v1), https://arxiv.org/abs/2405.09283. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_09283.ShiftedLogNormal
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import TauCeti.Probability.Cdf.Density

/-!
# Products of Shifted and Unshifted Lognormal Random Variables (`arXiv:2405.09283`)

This module formalizes the product of shifted lognormal random variables $Z_N = \prod_{i=1}^N Y_i$
from Section II.B (Eqs. (12)–(13)) and the unshifted lognormal product $W_N = \prod_{i=1}^N
e^{X_i}$ from Section II.C (Eq. (23)) of Fredrik Berggren, *Bounds and Approximations for the
Distribution of a Sum of Lognormal Random Variables* (`arXiv:2405.09283v1`).

## Main declarations

* `Papers.«arxiv-2405.09283».prodShiftedLogNormal`,
  `Papers.«arxiv-2405.09283».prodShiftedLogNormalMeasure`: product of shifted lognormal random
  variables $Z_N = \prod_{i=1}^N (\delta + e^{X_i})$ and its independent product law, with
  `pow_lt_prod_add_exp`, `pow_lt_prodShiftedLogNormal`, `cdf_prod_shiftedLogNormal_of_le`,
  `cdf_map_prodShiftedLogNormal_of_le`, `cdf_map_prodShiftedLogNormal_eq_integral`,
  `hasLaw_prodShiftedLogNormal`, `prodShiftedLogNormalMeasure_Iic_pow`,
  `ae_gt_prodShiftedLogNormalMeasure`, `cdf_prodShiftedLogNormalMeasure_of_le`,
  `cdf_prodShiftedLogNormalMeasure_eq_integral`, `prodShiftedLogNormalMeasure_one`,
  `cdf_prodShiftedLogNormalMeasure_one_eq_integral`, and `integral_prodShiftedLogNormalMeasure`.
* `Papers.«arxiv-2405.09283».prodLogNormal`,
  `Papers.«arxiv-2405.09283».prodLogNormalMeasure`: unshifted lognormal product
  $W_N = \prod_{i=1}^N e^{X_i}$ and its independent product law (`δ = 0`), with
  `prodLogNormal_eq_prodShiftedLogNormal_zero`, `prodLogNormal_eq_exp_sum`, `prodLogNormal_pos`,
  `hasLaw_sum_gaussianReal`, and `prodLogNormalMeasure_eq_logNormalMeasure`.
* `Papers.«arxiv-2405.09283».cdf_prodLogNormalMeasure_of_le`,
  `Papers.«arxiv-2405.09283».cdf_prodLogNormalMeasure_of_pos`,
  `Papers.«arxiv-2405.09283».cdf_prodLogNormalMeasure_eq`,
  `Papers.«arxiv-2405.09283».hasLaw_prodLogNormal`,
  `Papers.«arxiv-2405.09283».cdf_map_prodLogNormal_of_indep_of_pos`,
  `Papers.«arxiv-2405.09283».cdf_map_prodLogNormal_of_indep`: closed-form $Q$-function CDF of
  $W_N$ for independent Gaussians (Eq. (23)).
* `Papers.«arxiv-2405.09283».hasLaw_prodLogNormal_of_hasLaw_sum`,
  `Papers.«arxiv-2405.09283».cdf_map_prodLogNormal_of_hasLaw_sum_of_pos`,
  `Papers.«arxiv-2405.09283».cdf_map_prodLogNormal_of_hasLaw_sum`,
  `Papers.«arxiv-2405.09283».hasLaw_prodLogNormal_of_hasGaussianLaw`,
  `Papers.«arxiv-2405.09283».cdf_map_prodLogNormal_of_hasGaussianLaw_of_pos`,
  `Papers.«arxiv-2405.09283».cdf_map_prodLogNormal_of_hasGaussianLaw`,
  `Papers.«arxiv-2405.09283».hasLaw_prodLogNormal_of_multivariateGaussian`,
  `Papers.«arxiv-2405.09283».cdf_map_prodLogNormal_of_multivariateGaussian_of_pos`,
  `Papers.«arxiv-2405.09283».cdf_map_prodLogNormal_of_multivariateGaussian`: Eq. (23) for general
  (possibly correlated) Gaussian families.

## Source correspondence

`Bounds_and_approximations_on_the_sum_of_lognormal_RVs.tex`
(`arXiv:2405.09283v1`):

* Section II.B, Eqs. (12)–(13) (lines 147–154, $Z_N = \prod_{i=1}^N Y_i$ and
  $F_{Z_N}(\gamma, \delta) = \int_{\delta^N}^\gamma f_{Z_N}(x, \delta)\,dx$):
  `prodShiftedLogNormal`, `prodShiftedLogNormalMeasure`, `cdf_prod_shiftedLogNormal_of_le`,
  `cdf_map_prodShiftedLogNormal_of_le`, `cdf_map_prodShiftedLogNormal_eq_integral`,
  `cdf_prodShiftedLogNormalMeasure_of_le`, `cdf_prodShiftedLogNormalMeasure_eq_integral`.
* Section II.C, Eq. (23) (lines 198–202, $W_N = \prod_{i=1}^N e^{X_i}$ and
  $F_{W_N}(x) = 1 - Q((\ln x - \bar{\mu}) / \bar{\sigma})$): `prodLogNormal`,
  `prodLogNormalMeasure`, `prodLogNormalMeasure_eq_logNormalMeasure`,
  `cdf_prodLogNormalMeasure_of_pos`, `cdf_map_prodLogNormal_of_indep_of_pos`,
  `cdf_map_prodLogNormal_of_hasLaw_sum_of_pos`,
  `cdf_map_prodLogNormal_of_hasGaussianLaw_of_pos`,
  `cdf_map_prodLogNormal_of_multivariateGaussian_of_pos`.

-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2405_09283

/-! ### Product of shifted lognormal random variables (Eqs. 12–13, lines 147–154) -/

/-- Product `Z_N = ∏ i, (δ + Real.exp (X i))` of `n` shifted lognormal random variables. -/
def prodShiftedLogNormal {Ω : Type*} (n : ℕ) (δ : ℝ) (X : Fin n → Ω → ℝ) (ω : Ω) : ℝ :=
  ∏ i : Fin n, (δ + Real.exp (X i ω))

/-- Defining product formula for `prodShiftedLogNormal`. -/
theorem prodShiftedLogNormal_def {Ω : Type*} (n : ℕ) (δ : ℝ) (X : Fin n → Ω → ℝ) (ω : Ω) :
    prodShiftedLogNormal n δ X ω = ∏ i : Fin n, (δ + Real.exp (X i ω)) := by
  rw [prodShiftedLogNormal]

/-- Law of the product `Z_N = ∏ i, Y_i` of `n` independent shifted lognormal random variables
with parameters `(m i, v i, δ)`. -/
def prodShiftedLogNormalMeasure (n : ℕ) (m : Fin n → ℝ) (v : Fin n → ℝ≥0) (δ : ℝ) :
    Measure ℝ :=
  (Measure.pi fun i : Fin n ↦ shiftedLogNormalMeasure (m i) (v i) δ).map
    (fun y ↦ ∏ i : Fin n, y i)

/-- Defining pushforward formula for `prodShiftedLogNormalMeasure`. -/
theorem prodShiftedLogNormalMeasure_def (n : ℕ) (m : Fin n → ℝ) (v : Fin n → ℝ≥0) (δ : ℝ) :
    prodShiftedLogNormalMeasure n m v δ =
      (Measure.pi fun i : Fin n ↦ shiftedLogNormalMeasure (m i) (v i) δ).map
        (fun y ↦ ∏ i : Fin n, y i) := by
  rw [prodShiftedLogNormalMeasure]

/-- `prodShiftedLogNormalMeasure n m v δ` is a probability measure. -/
instance isProbabilityMeasure_prodShiftedLogNormalMeasure
    (n : ℕ) (m : Fin n → ℝ) (v : Fin n → ℝ≥0) (δ : ℝ) :
    IsProbabilityMeasure (prodShiftedLogNormalMeasure n m v δ) := by
  rw [prodShiftedLogNormalMeasure_def]
  infer_instance

/-- For `0 < n` and `0 ≤ δ`, every product `∏ i : Fin n, (δ + Real.exp (x i))` is strictly
greater than `δ ^ n`. -/
theorem pow_lt_prod_add_exp {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 ≤ δ) (x : Fin n → ℝ) :
    δ ^ n < ∏ i : Fin n, (δ + Real.exp (x i)) := by
  rcases eq_or_lt_of_le hδ with rfl | hδ_pos
  · rw [zero_pow hn.ne']
    simpa only [zero_add] using Finset.prod_pos fun i _ ↦ Real.exp_pos (x i)
  · have hlt : ∀ i : Fin n, δ < δ + Real.exp (x i) :=
      fun i ↦ lt_add_of_pos_right δ (Real.exp_pos (x i))
    have hpow : δ ^ n = ∏ _ : Fin n, δ := by simp
    rw [hpow]
    exact Finset.prod_lt_prod_of_nonempty₀ (fun _ _ ↦ hδ_pos) (fun i _ ↦ hlt i)
      ⟨⟨0, hn⟩, Finset.mem_univ _⟩

/-- For `0 < n` and `0 ≤ δ`, the product `prodShiftedLogNormal n δ X ω` is pointwise strictly
greater than `δ ^ n`. -/
theorem pow_lt_prodShiftedLogNormal {Ω : Type*} {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 ≤ δ)
    (X : Fin n → Ω → ℝ) (ω : Ω) :
    δ ^ n < prodShiftedLogNormal n δ X ω :=
  pow_lt_prod_add_exp hn hδ (fun i ↦ X i ω)

/-- For `0 < n`, `0 ≤ δ`, and `γ ≤ δ ^ n`, the event `{ω | prodShiftedLogNormal n δ X ω ≤ γ}`
is empty and therefore has probability `0` (without requiring independence of `X`). -/
theorem cdf_prod_shiftedLogNormal_of_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {n : ℕ} (hn : 0 < n) {δ γ : ℝ} (hδ : 0 ≤ δ) (hγ : γ ≤ δ ^ n) (X : Fin n → Ω → ℝ) :
    P.real {ω | prodShiftedLogNormal n δ X ω ≤ γ} = 0 := by
  have hempty : {ω | prodShiftedLogNormal n δ X ω ≤ γ} = ∅ := by
    ext ω
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
    exact hγ.trans_lt (pow_lt_prodShiftedLogNormal hn hδ X ω)
  rw [hempty, measureReal_empty]

/-- For `0 < n`, `0 ≤ δ`, and `γ ≤ δ ^ n`, the CDF of the law of `prodShiftedLogNormal n δ X`
vanishes at `γ` (without requiring independence of `X`). -/
theorem cdf_map_prodShiftedLogNormal_of_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n) {δ γ : ℝ} (hδ : 0 ≤ δ) (hγ : γ ≤ δ ^ n)
    {X : Fin n → Ω → ℝ} (hX : AEMeasurable (prodShiftedLogNormal n δ X) P) :
    cdf (P.map (prodShiftedLogNormal n δ X)) γ = 0 := by
  rw [Measure.cdf_map P _ hX]
  exact cdf_prod_shiftedLogNormal_of_le P hn hδ hγ X

/-- If the law of `Z_N = prodShiftedLogNormal n δ X` has nonnegative density `fZ` against Lebesgue
measure (`0 < n`, `0 ≤ δ`), then for all `δ ^ n ≤ γ`, its CDF equals `∫ x in Ioc (δ ^ n) γ, fZ x`.
-/
theorem cdf_map_prodShiftedLogNormal_eq_integral {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n) {δ γ : ℝ} (hδ : 0 ≤ δ)
    (hγ : δ ^ n ≤ γ) {X : Fin n → Ω → ℝ} (hX : Measurable (prodShiftedLogNormal n δ X))
    {fZ : ℝ → ℝ} (hfZ_meas : Measurable fZ) (hfZ_nonneg : ∀ x, 0 ≤ fZ x)
    (hlaw : P.map (prodShiftedLogNormal n δ X) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (fZ x))) :
    cdf (P.map (prodShiftedLogNormal n δ X)) γ = ∫ x in Ioc (δ ^ n) γ, fZ x := by
  have hprob : IsProbabilityMeasure (P.map (prodShiftedLogNormal n δ X)) := inferInstance
  have hsub := cdf_sub_cdf_eq_integral_of_eq_withDensity hlaw hfZ_meas.aemeasurable
    (ae_of_all _ hfZ_nonneg) (δ ^ n) γ
  rw [cdf_map_prodShiftedLogNormal_of_le P hn hδ le_rfl hX.aemeasurable, sub_zero,
    intervalIntegral.integral_of_le hγ] at hsub
  exact hsub

/-- When `X : Fin n → Ω → ℝ` are independent Gaussian random variables with `X i ∼ N(m i, v i)`,
the product `prodShiftedLogNormal n δ X` has law `prodShiftedLogNormalMeasure n m v δ`. -/
theorem hasLaw_prodShiftedLogNormal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {m : Fin n → ℝ} {v : Fin n → ℝ≥0} {δ : ℝ} {X : Fin n → Ω → ℝ}
    (hindep : iIndepFun X P) (hX : ∀ i, HasLaw (X i) (gaussianReal (m i) (v i)) P) :
    HasLaw (prodShiftedLogNormal n δ X) (prodShiftedLogNormalMeasure n m v δ) P := by
  have hpi : HasLaw (fun ω i ↦ X i ω) (Measure.pi fun i ↦ gaussianReal (m i) (v i)) P :=
    hindep.hasLaw_pi hX
  have hshift : HasLaw (fun ω i ↦ δ + Real.exp (X i ω))
      (Measure.pi fun i ↦ shiftedLogNormalMeasure (m i) (v i) δ) P := by
    have hg : Measurable (fun (x : Fin n → ℝ) i ↦ δ + Real.exp (x i)) := by fun_prop
    refine ⟨hg.comp_aemeasurable hpi.aemeasurable, ?_⟩
    have hcomp : (fun ω i ↦ δ + Real.exp (X i ω)) =
        (fun (x : Fin n → ℝ) i ↦ δ + Real.exp (x i)) ∘ (fun ω i ↦ X i ω) := rfl
    rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable hg.aemeasurable hpi.aemeasurable, hpi.map_eq,
      Measure.pi_map_pi fun _ ↦ (by fun_prop : Measurable fun t : ℝ ↦ δ + Real.exp t).aemeasurable]
    simp_rw [← shiftedLogNormalMeasure_eq_map_exp]
  have hprod : Measurable (fun y : Fin n → ℝ ↦ ∏ i : Fin n, y i) := by fun_prop
  refine ⟨hprod.comp_aemeasurable hshift.aemeasurable, ?_⟩
  have hcomp2 : prodShiftedLogNormal n δ X =
      (fun y : Fin n → ℝ ↦ ∏ i : Fin n, y i) ∘ (fun ω i ↦ δ + Real.exp (X i ω)) := rfl
  rw [hcomp2, ← AEMeasurable.map_map_of_aemeasurable hprod.aemeasurable hshift.aemeasurable,
    hshift.map_eq, prodShiftedLogNormalMeasure_def]

/-- For `0 < n` and `0 ≤ δ`, `prodShiftedLogNormalMeasure n m v δ` assigns measure zero to
`Set.Iic (δ ^ n)`. -/
@[simp]
theorem prodShiftedLogNormalMeasure_Iic_pow {n : ℕ} (hn : 0 < n)
    (m : Fin n → ℝ) (v : Fin n → ℝ≥0) {δ : ℝ} (hδ : 0 ≤ δ) :
    prodShiftedLogNormalMeasure n m v δ (Iic (δ ^ n)) = 0 := by
  have hpre : (fun y : Fin n → ℝ ↦ ∏ i : Fin n, y i) ⁻¹' Iic (δ ^ n) ⊆
      ⋃ i : Fin n, {y : Fin n → ℝ | y i ≤ δ} := by
    intro y hy
    simp only [mem_preimage, mem_Iic, mem_iUnion, mem_ofPred_eq] at hy ⊢
    by_contra hnot
    push Not at hnot
    rcases eq_or_lt_of_le hδ with rfl | hδ_pos
    · rw [zero_pow hn.ne'] at hy
      exact (Finset.prod_pos fun i _ ↦ hnot i).not_ge hy
    · have hpow : δ ^ n = ∏ _ : Fin n, δ := by simp
      have hlt : ∏ _ : Fin n, δ < ∏ i : Fin n, y i :=
        Finset.prod_lt_prod_of_nonempty₀ (fun _ _ ↦ hδ_pos) (fun i _ ↦ hnot i)
          ⟨⟨0, hn⟩, Finset.mem_univ _⟩
      linarith
  rw [prodShiftedLogNormalMeasure_def, Measure.map_apply (by fun_prop) measurableSet_Iic]
  refine measure_mono_null hpre (measure_iUnion_null fun i ↦ ?_)
  have hcoord : {y : Fin n → ℝ | y i ≤ δ} = (fun y : Fin n → ℝ ↦ y i) ⁻¹' Iic δ := rfl
  rw [hcoord, ← Measure.map_apply (measurable_pi_apply i) measurableSet_Iic,
    (measurePreserving_eval (fun j ↦ shiftedLogNormalMeasure (m j) (v j) δ) i).map_eq,
    shiftedLogNormalMeasure_Iic_delta]

/-- For `0 < n` and `0 ≤ δ`, `prodShiftedLogNormalMeasure n m v δ` is supported on `(δ ^ n, ∞)`
almost surely. -/
theorem ae_gt_prodShiftedLogNormalMeasure {n : ℕ} (hn : 0 < n)
    (m : Fin n → ℝ) (v : Fin n → ℝ≥0) {δ : ℝ} (hδ : 0 ≤ δ) :
    ∀ᵐ z ∂prodShiftedLogNormalMeasure n m v δ, δ ^ n < z := by
  rw [ae_iff]
  simpa only [not_lt, ← Iic_def] using prodShiftedLogNormalMeasure_Iic_pow hn m v hδ

/-- For `0 < n`, `0 ≤ δ`, and `γ ≤ δ ^ n`, `cdf (prodShiftedLogNormalMeasure n m v δ) γ = 0`. -/
theorem cdf_prodShiftedLogNormalMeasure_of_le {n : ℕ} (hn : 0 < n)
    (m : Fin n → ℝ) (v : Fin n → ℝ≥0) {δ γ : ℝ} (hδ : 0 ≤ δ) (hγ : γ ≤ δ ^ n) :
    cdf (prodShiftedLogNormalMeasure n m v δ) γ = 0 := by
  rw [cdf_eq_real, measureReal_def,
    measure_mono_null (Iic_subset_Iic.mpr hγ) (prodShiftedLogNormalMeasure_Iic_pow hn m v hδ),
    ENNReal.toReal_zero]

/-- When `prodShiftedLogNormalMeasure n m v δ` has nonnegative density `fZ` against Lebesgue
measure (`0 < n`, `0 ≤ δ`), its CDF at `γ ≥ δ ^ n` equals `∫ x in Ioc (δ ^ n) γ, fZ x`. -/
theorem cdf_prodShiftedLogNormalMeasure_eq_integral {n : ℕ} (hn : 0 < n)
    (m : Fin n → ℝ) (v : Fin n → ℝ≥0) {δ γ : ℝ} (hδ : 0 ≤ δ) (hγ : δ ^ n ≤ γ)
    {fZ : ℝ → ℝ} (hfZ_meas : Measurable fZ) (hfZ_nonneg : ∀ x, 0 ≤ fZ x)
    (hlaw : prodShiftedLogNormalMeasure n m v δ =
      volume.withDensity (fun x ↦ ENNReal.ofReal (fZ x))) :
    cdf (prodShiftedLogNormalMeasure n m v δ) γ = ∫ x in Ioc (δ ^ n) γ, fZ x := by
  have hsub := cdf_sub_cdf_eq_integral_of_eq_withDensity hlaw hfZ_meas.aemeasurable
    (ae_of_all _ hfZ_nonneg) (δ ^ n) γ
  rw [cdf_prodShiftedLogNormalMeasure_of_le hn m v hδ le_rfl, sub_zero,
    intervalIntegral.integral_of_le hγ] at hsub
  exact hsub

/-- For `n = 1`, `prodShiftedLogNormalMeasure 1 m v δ` reduces to
`shiftedLogNormalMeasure (m 0) (v 0) δ`. -/
@[simp]
theorem prodShiftedLogNormalMeasure_one (m : Fin 1 → ℝ) (v : Fin 1 → ℝ≥0) (δ : ℝ) :
    prodShiftedLogNormalMeasure 1 m v δ = shiftedLogNormalMeasure (m 0) (v 0) δ := by
  rw [prodShiftedLogNormalMeasure_def]
  have hprod : (fun y : Fin 1 → ℝ ↦ ∏ i : Fin 1, y i) = fun y : Fin 1 → ℝ ↦ y 0 := by
    ext y
    exact Fin.prod_univ_one y
  rw [hprod]
  exact (measurePreserving_eval (fun i : Fin 1 ↦ shiftedLogNormalMeasure (m i) (v i) δ) 0).map_eq

/-- For `n = 1`, `0 ≤ δ`, `δ ≤ γ`, and `v 0 ≠ 0`, `cdf (prodShiftedLogNormalMeasure 1 m v δ) γ`
reduces to the univariate shifted lognormal integral `∫ x in Ioc δ γ, shiftedLogNormalPDFReal ...`.
-/
theorem cdf_prodShiftedLogNormalMeasure_one_eq_integral (m : Fin 1 → ℝ) (v : Fin 1 → ℝ≥0)
    (hv : v 0 ≠ 0) {δ γ : ℝ} (hδ : 0 ≤ δ) (hγ : δ ≤ γ) :
    cdf (prodShiftedLogNormalMeasure 1 m v δ) γ =
      ∫ x in Ioc δ γ, shiftedLogNormalPDFReal (m 0) (v 0) δ x := by
  have hlaw : prodShiftedLogNormalMeasure 1 m v δ =
      volume.withDensity (fun x ↦ ENNReal.ofReal (shiftedLogNormalPDFReal (m 0) (v 0) δ x)) := by
    rw [prodShiftedLogNormalMeasure_one, shiftedLogNormalMeasure_eq_withDensity (m 0) hv δ]
    simp_rw [← shiftedLogNormalPDF_def]
  simpa using cdf_prodShiftedLogNormalMeasure_eq_integral zero_lt_one m v hδ
    (by simpa using hγ) (measurable_shiftedLogNormalPDFReal (m 0) (v 0) δ)
    (shiftedLogNormalPDFReal_nonneg (m 0) (v 0) δ) hlaw

/-- The expectation of the independent product law `prodShiftedLogNormalMeasure n m v δ` is
`∏ i : Fin n, (δ + Real.exp (m i + v i / 2))`. -/
theorem integral_prodShiftedLogNormalMeasure (n : ℕ) (m : Fin n → ℝ) (v : Fin n → ℝ≥0) (δ : ℝ) :
    ∫ z, z ∂prodShiftedLogNormalMeasure n m v δ =
      ∏ i : Fin n, (δ + Real.exp (m i + (v i : ℝ) / 2)) := by
  rw [prodShiftedLogNormalMeasure_def, integral_map (by fun_prop) (by fun_prop),
    MeasureTheory.integral_fin_nat_prod_eq_prod (fun (_ : Fin n) (t : ℝ) ↦ t)]
  simp_rw [integral_id_shiftedLogNormalMeasure]

/-! ### Unshifted lognormal product and Eq. (23) (lines 198–202) -/

/-- Unshifted lognormal product `W_N = ∏ i, Real.exp (X i)` of `n` lognormal random variables. -/
def prodLogNormal {Ω : Type*} (n : ℕ) (X : Fin n → Ω → ℝ) (ω : Ω) : ℝ :=
  ∏ i : Fin n, Real.exp (X i ω)

/-- Defining product formula for `prodLogNormal`. -/
theorem prodLogNormal_def {Ω : Type*} (n : ℕ) (X : Fin n → Ω → ℝ) (ω : Ω) :
    prodLogNormal n X ω = ∏ i : Fin n, Real.exp (X i ω) := by
  rw [prodLogNormal]

/-- Setting the shift parameter `δ = 0` in `prodShiftedLogNormal` yields `prodLogNormal`. -/
@[simp]
theorem prodLogNormal_eq_prodShiftedLogNormal_zero {Ω : Type*} (n : ℕ)
    (X : Fin n → Ω → ℝ) :
    prodLogNormal n X = prodShiftedLogNormal n 0 X := by
  ext ω
  simp [prodLogNormal_def, prodShiftedLogNormal_def]

/-- The unshifted lognormal product `prodLogNormal n X ω` equals `Real.exp (∑ i, X i ω)`. -/
theorem prodLogNormal_eq_exp_sum {Ω : Type*} (n : ℕ) (X : Fin n → Ω → ℝ) (ω : Ω) :
    prodLogNormal n X ω = Real.exp (∑ i : Fin n, X i ω) := by
  rw [prodLogNormal_def, Real.exp_sum]

/-- The unshifted lognormal product `prodLogNormal n X ω` is everywhere strictly positive. -/
theorem prodLogNormal_pos {Ω : Type*} (n : ℕ) (X : Fin n → Ω → ℝ) (ω : Ω) :
    0 < prodLogNormal n X ω := by
  rw [prodLogNormal_eq_exp_sum]
  exact Real.exp_pos _

/-- Law of the unshifted product `W_N = ∏ i, Real.exp (X i)` of `n` independent lognormal
random variables with parameters `(m i, v i)`. -/
def prodLogNormalMeasure (n : ℕ) (m : Fin n → ℝ) (v : Fin n → ℝ≥0) : Measure ℝ :=
  prodShiftedLogNormalMeasure n m v 0

/-- Defining `δ = 0` specialization for `prodLogNormalMeasure`. -/
theorem prodLogNormalMeasure_def (n : ℕ) (m : Fin n → ℝ) (v : Fin n → ℝ≥0) :
    prodLogNormalMeasure n m v = prodShiftedLogNormalMeasure n m v 0 := by
  rw [prodLogNormalMeasure]

/-- `prodLogNormalMeasure n m v` is a probability measure. -/
instance isProbabilityMeasure_prodLogNormalMeasure
    (n : ℕ) (m : Fin n → ℝ) (v : Fin n → ℝ≥0) :
    IsProbabilityMeasure (prodLogNormalMeasure n m v) := by
  rw [prodLogNormalMeasure_def]
  infer_instance

/-- The sum of finitely many independent Gaussian random variables `X i ∼ N(m i, v i)` has
Gaussian law `gaussianReal (∑ i, m i) (∑ i, v i)`. -/
theorem hasLaw_sum_gaussianReal {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} {m : ι → ℝ} {v : ι → ℝ≥0} {X : ι → Ω → ℝ}
    (hindep : iIndepFun X P) (hX : ∀ i, HasLaw (X i) (gaussianReal (m i) (v i)) P) :
    HasLaw (fun ω ↦ ∑ i, X i ω) (gaussianReal (∑ i, m i) (∑ i, v i)) P := by
  classical
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hsum (s : Finset ι) :
      HasLaw (∑ i ∈ s, X i) (gaussianReal (∑ i ∈ s, m i) (∑ i ∈ s, v i)) P := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, gaussianReal_zero_var]
      exact hasLaw_dirac_of_ae_eq (Filter.Eventually.of_forall fun _ ↦ rfl)
    | @insert i s hi ih =>
      have hind : IndepFun (X i) (∑ j ∈ s, X j) P :=
        (hindep.indepFun_finsetSum_of_notMem₀ (fun j ↦ (hX j).aemeasurable) hi).symm
      have hadd := hind.hasLaw_add (hX i) ih
      rw [gaussianReal_conv_gaussianReal] at hadd
      simpa only [Finset.sum_insert hi] using hadd
  have hfun : (fun ω ↦ ∑ i, X i ω) = ∑ i, X i := by
    ext ω
    exact (Fintype.sum_apply ω X).symm
  rw [hfun]
  exact hsum Finset.univ

/-- The product of `n` independent lognormal laws with parameters `(m i, v i)` equals the
univariate lognormal law `logNormalMeasure (∑ i, m i) (∑ i, v i)`. -/
theorem prodLogNormalMeasure_eq_logNormalMeasure (n : ℕ) (m : Fin n → ℝ) (v : Fin n → ℝ≥0) :
    prodLogNormalMeasure n m v = logNormalMeasure (∑ i : Fin n, m i) (∑ i, v i) := by
  let Q : Measure (Fin n → ℝ) := Measure.pi fun i ↦ gaussianReal (m i) (v i)
  have hind : iIndepFun (fun i (x : Fin n → ℝ) ↦ x i) Q :=
    iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id
  have hcoord : ∀ i, HasLaw (fun x : Fin n → ℝ ↦ x i) (gaussianReal (m i) (v i)) Q :=
    fun i ↦ (measurePreserving_eval (fun j ↦ gaussianReal (m j) (v j)) i).hasLaw
  have hsum : Q.map (fun x : Fin n → ℝ ↦ ∑ i, x i) =
      gaussianReal (∑ i, m i) (∑ i, v i) :=
    (hasLaw_sum_gaussianReal hind hcoord).map_eq
  have hpi : (Measure.pi fun i : Fin n ↦ shiftedLogNormalMeasure (m i) (v i) 0) =
      Q.map (fun (x : Fin n → ℝ) i ↦ Real.exp (x i)) := by
    simp_rw [shiftedLogNormalMeasure_zero, logNormalMeasure_map_exp]
    exact (Measure.pi_map_pi fun _ ↦ measurable_exp.aemeasurable).symm
  rw [prodLogNormalMeasure_def, prodShiftedLogNormalMeasure_def, hpi,
    Measure.map_map (by fun_prop) (by fun_prop)]
  have hcomp :
      (fun y : Fin n → ℝ ↦ ∏ i : Fin n, y i) ∘ (fun (x : Fin n → ℝ) i ↦ Real.exp (x i)) =
        Real.exp ∘ (fun x : Fin n → ℝ ↦ ∑ i : Fin n, x i) := by
    ext x
    simp [Real.exp_sum]
  rw [hcomp, ← Measure.map_map measurable_exp (by fun_prop), hsum, ← logNormalMeasure_map_exp]

/-- For `x ≤ 0`, the CDF of `prodLogNormalMeasure n m v` vanishes. -/
theorem cdf_prodLogNormalMeasure_of_le (n : ℕ) (m : Fin n → ℝ) (v : Fin n → ℝ≥0)
    {x : ℝ} (hx : x ≤ 0) :
    cdf (prodLogNormalMeasure n m v) x = 0 := by
  rw [prodLogNormalMeasure_eq_logNormalMeasure, ← shiftedLogNormalMeasure_zero]
  exact cdf_shiftedLogNormalMeasure_of_le _ hx

/-- For `∑ i, v i ≠ 0` and `0 < x`, the CDF of `prodLogNormalMeasure n m v` equals
`1 - gaussianQ ((Real.log x - ∑ i, m i) / √(∑ i, (v i : ℝ)))`. -/
theorem cdf_prodLogNormalMeasure_of_pos {n : ℕ} {m : Fin n → ℝ} {v : Fin n → ℝ≥0}
    (hv : ∑ i, v i ≠ 0) {x : ℝ} (hx : 0 < x) :
    cdf (prodLogNormalMeasure n m v) x =
      1 - gaussianQ ((Real.log x - ∑ i, m i) / √(∑ i, (v i : ℝ))) := by
  rw [prodLogNormalMeasure_eq_logNormalMeasure, ← shiftedLogNormalMeasure_zero,
    cdf_shiftedLogNormalMeasure_of_gt hv hx, sub_zero, NNReal.coe_sum]

/-- Combined piecewise CDF formula for `prodLogNormalMeasure n m v` when `∑ i, v i ≠ 0`. -/
theorem cdf_prodLogNormalMeasure_eq {n : ℕ} {m : Fin n → ℝ} {v : Fin n → ℝ≥0}
    (hv : ∑ i, v i ≠ 0) (x : ℝ) :
    cdf (prodLogNormalMeasure n m v) x =
      if x ≤ 0 then 0 else 1 - gaussianQ ((Real.log x - ∑ i, m i) / √(∑ i, (v i : ℝ))) := by
  split_ifs with hx
  · exact cdf_prodLogNormalMeasure_of_le n m v hx
  · exact cdf_prodLogNormalMeasure_of_pos hv (not_le.mp hx)

/-- When `X : Fin n → Ω → ℝ` are independent Gaussian random variables with `X i ∼ N(m i, v i)`,
the unshifted product `prodLogNormal n X` has law `prodLogNormalMeasure n m v`. -/
theorem hasLaw_prodLogNormal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {m : Fin n → ℝ} {v : Fin n → ℝ≥0} {X : Fin n → Ω → ℝ}
    (hindep : iIndepFun X P) (hX : ∀ i, HasLaw (X i) (gaussianReal (m i) (v i)) P) :
    HasLaw (prodLogNormal n X) (prodLogNormalMeasure n m v) P := by
  rw [prodLogNormal_eq_prodShiftedLogNormal_zero, prodLogNormalMeasure_def]
  exact hasLaw_prodShiftedLogNormal hindep hX

/-- Closed-form CDF of `prodLogNormal n X` at `0 < x` for independent Gaussian random variables
`X i ∼ N(m i, v i)` with `∑ i, v i ≠ 0`. -/
theorem cdf_map_prodLogNormal_of_indep_of_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {m : Fin n → ℝ} {v : Fin n → ℝ≥0} {X : Fin n → Ω → ℝ}
    (hindep : iIndepFun X P) (hX : ∀ i, HasLaw (X i) (gaussianReal (m i) (v i)) P)
    (hv : ∑ i, v i ≠ 0) {x : ℝ} (hx : 0 < x) :
    cdf (P.map (prodLogNormal n X)) x =
      1 - gaussianQ ((Real.log x - ∑ i, m i) / √(∑ i, (v i : ℝ))) := by
  rw [(hasLaw_prodLogNormal hindep hX).map_eq]
  exact cdf_prodLogNormalMeasure_of_pos hv hx

/-- Piecewise closed-form CDF of `prodLogNormal n X` for independent Gaussian random variables
`X i ∼ N(m i, v i)` with `∑ i, v i ≠ 0`. -/
theorem cdf_map_prodLogNormal_of_indep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {m : Fin n → ℝ} {v : Fin n → ℝ≥0} {X : Fin n → Ω → ℝ}
    (hindep : iIndepFun X P) (hX : ∀ i, HasLaw (X i) (gaussianReal (m i) (v i)) P)
    (hv : ∑ i, v i ≠ 0) (x : ℝ) :
    cdf (P.map (prodLogNormal n X)) x =
      if x ≤ 0 then 0 else 1 - gaussianQ ((Real.log x - ∑ i, m i) / √(∑ i, (v i : ℝ))) := by
  rw [(hasLaw_prodLogNormal hindep hX).map_eq]
  exact cdf_prodLogNormalMeasure_eq hv x

/-- General (possibly correlated) sum-law bridge: whenever `∑ i, X i` has Gaussian law
`gaussianReal μBar vBar`, the unshifted product `prodLogNormal n X` has law
`logNormalMeasure μBar vBar`. -/
theorem hasLaw_prodLogNormal_of_hasLaw_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {X : Fin n → Ω → ℝ} {μBar : ℝ} {vBar : ℝ≥0}
    (hsum : HasLaw (fun ω ↦ ∑ i, X i ω) (gaussianReal μBar vBar) P) :
    HasLaw (prodLogNormal n X) (logNormalMeasure μBar vBar) P := by
  have hcomp : prodLogNormal n X = Real.exp ∘ (fun ω ↦ ∑ i, X i ω) := by
    ext ω
    exact prodLogNormal_eq_exp_sum n X ω
  rw [hcomp, logNormalMeasure_map_exp]
  exact (hasLaw_map measurable_exp.aemeasurable).comp hsum

/-- Closed-form CDF of `prodLogNormal n X` at `0 < x` for possibly correlated `X` given
`HasLaw (fun ω ↦ ∑ i, X i ω) (gaussianReal μBar vBar) P` and `vBar ≠ 0`. -/
theorem cdf_map_prodLogNormal_of_hasLaw_sum_of_pos {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} {X : Fin n → Ω → ℝ} {μBar : ℝ} {vBar : ℝ≥0}
    (hsum : HasLaw (fun ω ↦ ∑ i, X i ω) (gaussianReal μBar vBar) P)
    (hv : vBar ≠ 0) {x : ℝ} (hx : 0 < x) :
    cdf (P.map (prodLogNormal n X)) x =
      1 - gaussianQ ((Real.log x - μBar) / √(vBar : ℝ)) := by
  rw [(hasLaw_prodLogNormal_of_hasLaw_sum hsum).map_eq, ← shiftedLogNormalMeasure_zero,
    cdf_shiftedLogNormalMeasure_of_gt hv hx, sub_zero]

/-- Piecewise closed-form CDF of `prodLogNormal n X` for possibly correlated `X` given
`HasLaw (fun ω ↦ ∑ i, X i ω) (gaussianReal μBar vBar) P` and `vBar ≠ 0`. -/
theorem cdf_map_prodLogNormal_of_hasLaw_sum {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} {X : Fin n → Ω → ℝ} {μBar : ℝ} {vBar : ℝ≥0}
    (hsum : HasLaw (fun ω ↦ ∑ i, X i ω) (gaussianReal μBar vBar) P)
    (hv : vBar ≠ 0) (x : ℝ) :
    cdf (P.map (prodLogNormal n X)) x =
      if x ≤ 0 then 0 else 1 - gaussianQ ((Real.log x - μBar) / √(vBar : ℝ)) := by
  rw [(hasLaw_prodLogNormal_of_hasLaw_sum hsum).map_eq, ← shiftedLogNormalMeasure_zero,
    cdf_shiftedLogNormalMeasure_eq hv]
  simp_rw [sub_zero]

/-- For any jointly Gaussian family `X : Fin n → Ω → ℝ` (with arbitrary correlation),
`prodLogNormal n X` has lognormal law with log-mean `∑ i, P[X i]` and log-variance
`Var[fun ω ↦ ∑ i, X i ω; P].toNNReal`. -/
theorem hasLaw_prodLogNormal_of_hasGaussianLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} {X : Fin n → Ω → ℝ}
    (hX : HasGaussianLaw (fun ω i ↦ X i ω) P) :
    HasLaw (prodLogNormal n X)
      (logNormalMeasure (∑ i, P[X i]) Var[fun ω ↦ ∑ i, X i ω; P].toNNReal) P := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hsumG : HasGaussianLaw (fun ω ↦ ∑ i, X i ω) P := hX.fun_sum
  have hint : ∀ i, Integrable (X i) P := fun i ↦ (hX.eval i).integrable
  have hmean : P[fun ω ↦ ∑ i, X i ω] = ∑ i, P[X i] :=
    integral_finsetSum Finset.univ fun i _ ↦ hint i
  have hlaw : HasLaw (fun ω ↦ ∑ i, X i ω)
      (gaussianReal (∑ i, P[X i]) Var[fun ω ↦ ∑ i, X i ω; P].toNNReal) P := by
    refine ⟨hsumG.aemeasurable, ?_⟩
    rw [hsumG.map_eq_gaussianReal, hmean]
  exact hasLaw_prodLogNormal_of_hasLaw_sum hlaw

/-- Closed-form CDF of `prodLogNormal n X` at `0 < x` for any jointly Gaussian family
`X : Fin n → Ω → ℝ` (arbitrary correlation) with `Var[fun ω ↦ ∑ i, X i ω; P] ≠ 0`. -/
theorem cdf_map_prodLogNormal_of_hasGaussianLaw_of_pos {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} {X : Fin n → Ω → ℝ}
    (hX : HasGaussianLaw (fun ω i ↦ X i ω) P)
    (hv : Var[fun ω ↦ ∑ i, X i ω; P] ≠ 0) {x : ℝ} (hx : 0 < x) :
    cdf (P.map (prodLogNormal n X)) x =
      1 - gaussianQ ((Real.log x - ∑ i, P[X i]) / √Var[fun ω ↦ ∑ i, X i ω; P]) := by
  have hnn : 0 ≤ Var[fun ω ↦ ∑ i, X i ω; P] := variance_nonneg _ _
  have hv_nn : Var[fun ω ↦ ∑ i, X i ω; P].toNNReal ≠ 0 := by
    intro h0
    exact hv (le_antisymm (Real.toNNReal_eq_zero.mp h0) hnn)
  rw [(hasLaw_prodLogNormal_of_hasGaussianLaw hX).map_eq, ← shiftedLogNormalMeasure_zero,
    cdf_shiftedLogNormalMeasure_of_gt hv_nn hx, sub_zero, Real.coe_toNNReal _ hnn]

/-- Piecewise closed-form CDF of `prodLogNormal n X` for any jointly Gaussian family
`X : Fin n → Ω → ℝ` with `Var[fun ω ↦ ∑ i, X i ω; P] ≠ 0`. -/
theorem cdf_map_prodLogNormal_of_hasGaussianLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} {X : Fin n → Ω → ℝ}
    (hX : HasGaussianLaw (fun ω i ↦ X i ω) P)
    (hv : Var[fun ω ↦ ∑ i, X i ω; P] ≠ 0) (x : ℝ) :
    cdf (P.map (prodLogNormal n X)) x =
      if x ≤ 0 then 0
      else 1 - gaussianQ ((Real.log x - ∑ i, P[X i]) / √Var[fun ω ↦ ∑ i, X i ω; P]) := by
  split_ifs with hx
  · rw [(hasLaw_prodLogNormal_of_hasGaussianLaw hX).map_eq, ← shiftedLogNormalMeasure_zero]
    exact cdf_shiftedLogNormalMeasure_of_le _ hx
  · exact cdf_map_prodLogNormal_of_hasGaussianLaw_of_pos hX hv (not_le.mp hx)

private lemma integral_eval_of_multivariateGaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} {X : Fin n → Ω → ℝ}
    {μ : EuclideanSpace ℝ (Fin n)} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef)
    (hX : HasLaw (fun ω ↦ WithLp.toLp 2 (fun i ↦ X i ω)) (multivariateGaussian μ S) P)
    (i : Fin n) : P[X i] = μ i := by
  have hXi : HasLaw (X i) (gaussianReal (μ i) (S i i).toNNReal) P :=
    (measurePreserving_eval_multivariateGaussian hS (i := i)).hasLaw.comp hX
  rw [hXi.integral_eq, integral_id_gaussianReal]

private lemma variance_sum_of_multivariateGaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} {X : Fin n → Ω → ℝ}
    {μ : EuclideanSpace ℝ (Fin n)} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef)
    (hX : HasLaw (fun ω ↦ WithLp.toLp 2 (fun i ↦ X i ω)) (multivariateGaussian μ S) P) :
    Var[fun ω ↦ ∑ i, X i ω; P] = ∑ i, ∑ j, S i j := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hG : HasGaussianLaw (fun ω i ↦ X i ω) P :=
    hX.hasGaussianLaw.map_equiv_fun (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ))
  rw [variance_fun_sum (fun i ↦ (hG.eval i).memLp_two)]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hcov : cov[X i, X j; P] =
      cov[fun x : EuclideanSpace ℝ (Fin n) ↦ x i,
        fun x : EuclideanSpace ℝ (Fin n) ↦ x j; multivariateGaussian μ S] := by
    simpa only [Function.comp_def] using hX.covariance_comp
      (f := fun x : EuclideanSpace ℝ (Fin n) ↦ x i)
      (g := fun x : EuclideanSpace ℝ (Fin n) ↦ x j) (by fun_prop) (by fun_prop)
  rw [hcov, covariance_eval_multivariateGaussian hS i j]

/-- If `X` has law `multivariateGaussian μ S` with `S.PosSemidef`, then `prodLogNormal n X` has law
`logNormalMeasure (∑ i, μ i) (∑ i, ∑ j, S i j).toNNReal`. -/
theorem hasLaw_prodLogNormal_of_multivariateGaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} {X : Fin n → Ω → ℝ}
    {μ : EuclideanSpace ℝ (Fin n)} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef)
    (hX : HasLaw (fun ω ↦ WithLp.toLp 2 (fun i ↦ X i ω)) (multivariateGaussian μ S) P) :
    HasLaw (prodLogNormal n X)
      (logNormalMeasure (∑ i, μ i) (∑ i, ∑ j, S i j).toNNReal) P := by
  have hG : HasGaussianLaw (fun ω i ↦ X i ω) P :=
    hX.hasGaussianLaw.map_equiv_fun (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ))
  have hmean : ∀ i, P[X i] = μ i := integral_eval_of_multivariateGaussian hS hX
  have hvar : Var[fun ω ↦ ∑ i, X i ω; P] = ∑ i, ∑ j, S i j :=
    variance_sum_of_multivariateGaussian hS hX
  simpa only [hmean, hvar] using hasLaw_prodLogNormal_of_hasGaussianLaw hG

/-- Closed-form CDF of `prodLogNormal n X` at `0 < x` for a multivariate Gaussian vector
`X ∼ multivariateGaussian μ S` (`S.PosSemidef`, `∑ i, ∑ j, S i j ≠ 0`). -/
theorem cdf_map_prodLogNormal_of_multivariateGaussian_of_pos {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} {X : Fin n → Ω → ℝ}
    {μ : EuclideanSpace ℝ (Fin n)} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef)
    (hX : HasLaw (fun ω ↦ WithLp.toLp 2 (fun i ↦ X i ω)) (multivariateGaussian μ S) P)
    (hS_ne : ∑ i, ∑ j, S i j ≠ 0) {x : ℝ} (hx : 0 < x) :
    cdf (P.map (prodLogNormal n X)) x =
      1 - gaussianQ ((Real.log x - ∑ i, μ i) / √(∑ i, ∑ j, S i j)) := by
  have hG : HasGaussianLaw (fun ω i ↦ X i ω) P :=
    hX.hasGaussianLaw.map_equiv_fun (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ))
  have hmean : ∀ i, P[X i] = μ i := integral_eval_of_multivariateGaussian hS hX
  have hvar : Var[fun ω ↦ ∑ i, X i ω; P] = ∑ i, ∑ j, S i j :=
    variance_sum_of_multivariateGaussian hS hX
  simpa only [hmean, hvar] using
    cdf_map_prodLogNormal_of_hasGaussianLaw_of_pos hG (by rwa [hvar]) hx

/-- Piecewise closed-form CDF of `prodLogNormal n X` for a multivariate Gaussian vector
`X ∼ multivariateGaussian μ S` (`S.PosSemidef`, `∑ i, ∑ j, S i j ≠ 0`). -/
theorem cdf_map_prodLogNormal_of_multivariateGaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} {X : Fin n → Ω → ℝ}
    {μ : EuclideanSpace ℝ (Fin n)} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef)
    (hX : HasLaw (fun ω ↦ WithLp.toLp 2 (fun i ↦ X i ω)) (multivariateGaussian μ S) P)
    (hS_ne : ∑ i, ∑ j, S i j ≠ 0) (x : ℝ) :
    cdf (P.map (prodLogNormal n X)) x =
      if x ≤ 0 then 0 else 1 - gaussianQ ((Real.log x - ∑ i, μ i) / √(∑ i, ∑ j, S i j)) := by
  split_ifs with hx
  · rw [(hasLaw_prodLogNormal_of_multivariateGaussian hS hX).map_eq, ← shiftedLogNormalMeasure_zero]
    exact cdf_shiftedLogNormalMeasure_of_le _ hx
  · exact cdf_map_prodLogNormal_of_multivariateGaussian_of_pos hS hX hS_ne (not_le.mp hx)

end Papers.arxiv_2405_09283
