module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boyong Long, "Some coefficient estimates on
   complex valued kernel $\alpha$-harmonic mappings", arXiv:2401.10434v1,
   https://arxiv.org/abs/2401.10434v1, DOI: https://doi.org/10.1007/s00605-026-02245-8. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.HarmonicMapping.Basic
public import Papers.arxiv_2401_10434.Kernel
public import Papers.arxiv_2401_10434.Representation

import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.Fourier.FourierCoeffOn
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Schwarz-Type Rigidity and Jacobian Bound for Kernel $\alpha$-Harmonic Mappings

This module formalizes the Parseval coefficient inequality `(2.9)`--`(2.11)`, Schwarz-type
rigidity (Theorem 1.3), and the upper bound on the Jacobian at the origin (Proposition 1.4) from
Sections 1 and 2 of Boyong Long, *"Some coefficient estimates on complex valued kernel
$\alpha$-harmonic mappings"* (`arXiv:2401.10434`).

## Main declarations

- `parseval_bound_of_hasAlphaSeries`: Parseval coefficient inequality `(2.9)` for bounded
  $\alpha$-harmonic series on `Complex.openUnitDisk`.
- `schwarz_rigidity`: Theorem 1.3 (`\label{theorem1.3}`), showing that any sense-preserving
  $\alpha$-harmonic self-map of `Complex.openUnitDisk` fixing `0` with `J_u(0) = 1` or
  `λ_u(0) = 1` is a rotation `z ↦ β * z` with `‖β‖ = 1`.
- `not_complexJacobian_zero_gt_one`: Proposition 1.4 (`\label{proposition1.4}`), ruling out
  `1 < Complex.complexJacobian u 0` for sense-preserving $\alpha$-harmonic self-maps fixing `0`.
- `schwarz_rigidity_id_witness`: joint non-vacuity witness verifying that `id : ℂ → ℂ` satisfies
  all hypotheses of Theorem 1.3 and Proposition 1.4 for every `α > -1`.

## Source correspondence

In the compiled manuscript (`arXiv:2401.10434`):

- `\eqref{2.9}`, `\eqref{2.11}`: `parseval_bound_of_hasAlphaSeries`.
- `\label{theorem1.3}`, `\eqref{2.10}`: `schwarz_rigidity`.
- `\label{proposition1.4}`: `not_complexJacobian_zero_gt_one`.
- Non-vacuity witness: `schwarz_rigidity_id_witness`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Real Set Topology
open scoped ComplexConjugate

namespace Papers.arxiv_2401_10434

/-! ### Radial Limit of `kernelP` and Parseval Inequality `(2.9)` -/

private lemma tendsto_kernelP_one {α : ℝ} (hα : -1 < α) {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (kernelP α k) (𝓝[<] 1) (𝓝 (kernelP α k 1)) := by
  let μ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  let F : ℝ → ℝ → ℝ := fun x t ↦ t ^ (k - 1) * (1 - t * x) ^ α
  let f : ℝ → ℝ := fun t ↦ t ^ (k - 1) * (1 - t) ^ α
  have hF_meas : ∀ᶠ x in 𝓝[<] (1 : ℝ), AEStronglyMeasurable (F x) μ := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx
    have hcont : ContinuousOn (F x) (Ioo 0 1) := by
      refine ContinuousOn.mul (by fun_prop) fun t ht ↦ ?_
      have hpos : 0 < 1 - t * x := by nlinarith [ht.1, ht.2, hx.1, hx.2]
      exact ((continuousAt_const.sub (continuousAt_id.mul continuousAt_const)).rpow_const
        (Or.inl hpos.ne')).continuousWithinAt
    exact hcont.aestronglyMeasurable measurableSet_Ioo
  have hlim : ∀ᵐ t ∂μ, Tendsto (fun x ↦ F x t) (𝓝[<] 1) (𝓝 (f t)) := by
    refine (ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ ?_
    have hpos : 0 < 1 - t * 1 := by linarith [ht.2]
    have hcont : ContinuousAt (fun x ↦ F x t) 1 :=
      continuousAt_const.mul
        ((continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).rpow_const
          (Or.inl hpos.ne'))
    simpa [F, f] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have htend : Tendsto (fun x ↦ ∫ t in Ioo (0 : ℝ) 1, F x t) (𝓝[<] 1)
      (𝓝 (∫ t in Ioo (0 : ℝ) 1, f t)) := by
    by_cases hα0 : 0 ≤ α
    · have hbd : ∀ᶠ x in 𝓝[<] (1 : ℝ), ∀ᵐ t ∂μ, ‖F x t‖ ≤ (1 : ℝ) := by
        filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx
        refine (ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ ?_
        have htx_nn : 0 ≤ 1 - t * x := by nlinarith [ht.1, ht.2, hx.1, hx.2]
        have htx_le : 1 - t * x ≤ 1 := by nlinarith [ht.1, hx.1]
        have hpow1 : (1 - t * x) ^ α ≤ 1 := Real.rpow_le_one htx_nn htx_le hα0
        have hpow2 : t ^ (k - 1) ≤ 1 := pow_le_one₀ ht.1.le ht.2.le
        have hnn : 0 ≤ F x t := mul_nonneg (pow_nonneg ht.1.le _) (Real.rpow_nonneg htx_nn _)
        rw [Real.norm_of_nonneg hnn]
        exact (mul_le_mul_of_nonneg_left hpow1 (pow_nonneg ht.1.le _)).trans (by simpa using hpow2)
      exact tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ)) hF_meas hbd
        (integrableOn_const (by simp)) hlim
    · have hα_neg : α ≤ 0 := le_of_not_ge hα0
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
      have hα_pos : 0 < α + 1 := by linarith
      have hint0 := TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨hk_pos, hα_pos⟩
      have hint : Integrable f μ := by
        refine hint0.congr_fun (fun t ht ↦ ?_) measurableSet_Ioo
        dsimp only
        have hpow : t ^ ((k : ℝ) - 1) = t ^ (k - 1) := by
          rw [← Real.rpow_natCast t (k - 1), Nat.cast_sub hk, Nat.cast_one]
        rw [hpow, show α + 1 - 1 = α by ring]
      have hbd : ∀ᶠ x in 𝓝[<] (1 : ℝ), ∀ᵐ t ∂μ, ‖F x t‖ ≤ f t := by
        filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx
        refine (ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ ?_
        have h1t : 0 < 1 - t := sub_pos.mpr ht.2
        have htx : 1 - t ≤ 1 - t * x := by nlinarith [ht.1, hx.2]
        have hrpow : (1 - t * x) ^ α ≤ (1 - t) ^ α := Real.rpow_le_rpow_of_nonpos h1t htx hα_neg
        have hnn : 0 ≤ F x t :=
          mul_nonneg (pow_nonneg ht.1.le _) (Real.rpow_nonneg (h1t.le.trans htx) _)
        rw [Real.norm_of_nonneg hnn]
        exact mul_le_mul_of_nonneg_left hrpow (pow_nonneg ht.1.le _)
      exact tendsto_integral_filter_of_dominated_convergence f hF_meas hbd hint hlim
  have heq : (fun x ↦ ∫ t in Ioo (0 : ℝ) 1, F x t) = kernelP α k := by
    ext x
    rw [kernelP_apply, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  have h1 : (∫ t in Ioo (0 : ℝ) 1, f t) = kernelP α k 1 := by
    rw [kernelP_apply, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    simp only [f, mul_one]
  simpa only [heq, h1] using htend

private lemma unitCircleParam_pow_eq_fourier (k : ℕ) (θ : ℝ) :
    (Complex.unitCircleParam θ) ^ k = fourier (k : ℤ) (θ : AddCircle (2 * π)) := by
  rw [Complex.unitCircleParam_def, ← Complex.exp_nat_mul, fourier_coe_apply]
  congr 1
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp [hpi]

private lemma star_unitCircleParam_pow_eq_fourier (k : ℕ) (θ : ℝ) :
    (star (Complex.unitCircleParam θ)) ^ k = fourier (-(k : ℤ)) (θ : AddCircle (2 * π)) := by
  rw [Complex.star_unitCircleParam, Complex.unitCircleParam_def, ← Complex.exp_nat_mul,
    fourier_coe_apply]
  congr 1
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp [hpi]

private lemma abs_kernelP_le_of_mem_Ico {α r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (k : ℕ) :
    |kernelP α (k + 1) (r ^ 2)| ≤ max 1 ((1 - r ^ 2) ^ α) := by
  rw [kernelP_apply, Nat.add_sub_cancel]
  have hr2_nn : 0 ≤ r ^ 2 := sq_nonneg r
  have hr2_lt : r ^ 2 < 1 := by nlinarith [hr0, hr1]
  have hbd : ∀ t ∈ Set.uIoc (0 : ℝ) 1,
      ‖t ^ k * (1 - t * r ^ 2) ^ α‖ ≤ max 1 ((1 - r ^ 2) ^ α) := by
    intro t ht
    rw [Set.uIoc_of_le zero_le_one] at ht
    have ht_nn : 0 ≤ t := ht.1.le
    have htx_nn : 0 ≤ 1 - t * r ^ 2 := by nlinarith [ht.1, ht.2, hr2_nn, hr2_lt]
    have htx_le : 1 - t * r ^ 2 ≤ 1 := by nlinarith [ht_nn, hr2_nn]
    have hrpow : (1 - t * r ^ 2) ^ α ≤ max 1 ((1 - r ^ 2) ^ α) := by
      by_cases hα0 : 0 ≤ α
      · exact (Real.rpow_le_one htx_nn htx_le hα0).trans (le_max_left _ _)
      · have h1r : 0 < 1 - r ^ 2 := sub_pos.mpr hr2_lt
        have hle : 1 - r ^ 2 ≤ 1 - t * r ^ 2 := by nlinarith [ht.2, hr2_nn]
        exact (Real.rpow_le_rpow_of_nonpos h1r hle (le_of_not_ge hα0)).trans (le_max_right _ _)
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg ht_nn _) (Real.rpow_nonneg htx_nn _))]
    calc t ^ k * (1 - t * r ^ 2) ^ α
        ≤ 1 * max 1 ((1 - r ^ 2) ^ α) :=
          mul_le_mul (pow_le_one₀ ht_nn ht.2) hrpow (Real.rpow_nonneg htx_nn _) zero_le_one
      _ = max 1 ((1 - r ^ 2) ^ α) := one_mul _
  simpa only [sub_zero, abs_one, mul_one, Real.norm_eq_abs] using
    intervalIntegral.norm_integral_le_of_norm_le_const hbd

private lemma continuous_tsum_fourier (idx : ℕ → ℤ) {d : ℕ → ℂ}
    (hd : Summable fun k : ℕ ↦ ‖d k‖) :
    Continuous fun θ : ℝ ↦ ∑' k : ℕ, d k * fourier (idx k) (θ : AddCircle (2 * π)) := by
  refine continuous_tsum (fun k ↦ continuous_const.mul
    ((fourier (idx k)).continuous.comp (AddCircle.continuous_mk' (2 * π)))) hd fun k θ ↦ ?_
  rw [norm_mul, fourier_apply, Circle.norm_coe, mul_one]

private lemma fourier_sub_zero (n : ℤ) (θ : ℝ) :
    fourier n (θ : AddCircle (2 * π - 0)) = fourier n (θ : AddCircle (2 * π)) := by
  simp only [fourier_coe_apply, sub_zero]

private lemma fourierCoeffOn_tsum_fourier (idx : ℕ → ℤ) {d : ℕ → ℂ}
    (hd : Summable fun k : ℕ ↦ ‖d k‖) (n : ℤ) :
    fourierCoeffOn Real.two_pi_pos
        (fun θ : ℝ ↦ ∑' k : ℕ, d k * fourier (idx k) (θ : AddCircle (2 * π))) n =
      ∑' k : ℕ, d k * (Pi.single (idx k) (1 : ℂ) : ℤ → ℂ) n := by
  rw [fourierCoeffOn_eq_integral]
  simp only [sub_zero, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_mul, Complex.ofReal_ofNat,
    intervalIntegral.integral_of_le Real.two_pi_pos.le]
  simp_rw [fourier_sub_zero]
  let F : ℕ → ℝ → ℂ := fun k θ ↦
    fourier (-n) (θ : AddCircle (2 * π)) * (d k * fourier (idx k) (θ : AddCircle (2 * π)))
  have hF_cont : ∀ k : ℕ, Continuous (F k) := fun k ↦
    ((fourier (-n)).continuous.comp (AddCircle.continuous_mk' (2 * π))).mul
      (continuous_const.mul ((fourier (idx k)).continuous.comp (AddCircle.continuous_mk' (2 * π))))
  have hF_int : ∀ k : ℕ, Integrable (F k) (volume.restrict (Ioc 0 (2 * π))) :=
    fun k ↦ (hF_cont k).integrableOn_Ioc
  have hF_norm : Summable fun k : ℕ ↦ ∫ θ in Ioc (0 : ℝ) (2 * π), ‖F k θ‖ := by
    have heq : (fun k : ℕ ↦ ∫ θ in Ioc (0 : ℝ) (2 * π), ‖F k θ‖) =
        fun k : ℕ ↦ (2 * π) * ‖d k‖ := by
      ext k
      have hfn : (fun θ : ℝ ↦ ‖F k θ‖) = fun _ ↦ ‖d k‖ := by
        ext θ
        simp only [F, norm_mul, fourier_apply, Circle.norm_coe, one_mul, mul_one]
      rw [hfn, setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc, sub_zero,
        ENNReal.toReal_ofReal Real.two_pi_pos.le]
    rw [heq]
    exact hd.mul_left (2 * π)
  have hsum_d : ∀ θ : ℝ, Summable fun k : ℕ ↦ d k * fourier (idx k) (θ : AddCircle (2 * π)) :=
    fun θ ↦ Summable.of_norm_bounded hd fun k ↦ by
      rw [norm_mul, fourier_apply, Circle.norm_coe, mul_one]
  have hpull (θ : ℝ) : fourier (-n) (θ : AddCircle (2 * π)) •
      ∑' k : ℕ, d k * fourier (idx k) (θ : AddCircle (2 * π)) =
      ∑' k : ℕ, F k θ := by
    simpa only [smul_eq_mul] using
      ((hsum_d θ).tsum_mul_left (fourier (-n) (θ : AddCircle (2 * π)))).symm
  have hint_eq :
      (∫ θ in Ioc (0 : ℝ) (2 * π), fourier (-n) (θ : AddCircle (2 * π)) •
        ∑' k : ℕ, d k * fourier (idx k) (θ : AddCircle (2 * π))) =
      ∑' k : ℕ, ∫ θ in Ioc (0 : ℝ) (2 * π), F k θ := by
    rw [integral_tsum_of_summable_integral_norm hF_int hF_norm]
    exact setIntegral_congr_fun measurableSet_Ioc fun θ _ ↦ hpull θ
  rw [hint_eq]
  have hterm_summable : Summable fun k : ℕ ↦ ∫ θ in Ioc (0 : ℝ) (2 * π), F k θ :=
    Summable.of_norm_bounded hF_norm fun k ↦ norm_integral_le_integral_norm _
  rw [← hterm_summable.tsum_mul_left (1 / (2 * (π : ℂ)))]
  refine tsum_congr fun k ↦ ?_
  have hFk : (fun θ : ℝ ↦ F k θ) =
      fun θ : ℝ ↦ d k * (fourier (-n) (θ : AddCircle (2 * π)) •
        fourier (idx k) (θ : AddCircle (2 * π))) := by
    ext θ
    simp only [F, smul_eq_mul]
    ring
  rw [hFk, integral_const_mul]
  have hfc := TauCeti.fourierCoeffOn_fourier Real.two_pi_pos (idx k) n
  rw [fourierCoeffOn_eq_integral] at hfc
  simp only [sub_zero, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_mul, Complex.ofReal_ofNat,
    intervalIntegral.integral_of_le Real.two_pi_pos.le] at hfc
  simp_rw [fourier_sub_zero] at hfc
  calc (1 / (2 * (π : ℂ))) * (d k * ∫ θ in Ioc (0 : ℝ) (2 * π),
        fourier (-n) (θ : AddCircle (2 * π)) • fourier (idx k) (θ : AddCircle (2 * π)))
      = d k * ((1 / (2 * (π : ℂ))) * ∫ θ in Ioc (0 : ℝ) (2 * π),
        fourier (-n) (θ : AddCircle (2 * π)) • fourier (idx k) (θ : AddCircle (2 * π))) := by ring
    _ = d k * (Pi.single (idx k) (1 : ℂ) : ℤ → ℂ) n := by rw [hfc]

private lemma fourierCoeffOn_alphaSeries {α : ℝ} {u : ℂ → ℂ} {c : ℤ → ℂ}
    (hu : HasAlphaSeries α u c) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    (∀ m : ℕ, fourierCoeffOn Real.two_pi_pos
        (fun θ : ℝ ↦ u ((r : ℂ) * Complex.unitCircleParam θ)) (m : ℤ) =
      c (m : ℤ) * (r : ℂ) ^ m) ∧
    (∀ m : ℕ, fourierCoeffOn Real.two_pi_pos
        (fun θ : ℝ ↦ u ((r : ℂ) * Complex.unitCircleParam θ)) (-(m + 1 : ℤ)) =
      c (-(m + 1 : ℤ)) * (kernelP α (m + 1) (r ^ 2) : ℂ) * (r : ℂ) ^ (m + 1)) := by
  have hc := (hasAlphaSeries_iff.mp hu).1
  let R : ℝ := (1 + r) / (2 * r)
  have hR1 : 1 < R := (lt_div_iff₀ (by positivity)).mpr (by linarith)
  have hRr : R * r < 1 := by
    have : R * r = (1 + r) / 2 := by dsimp [R]; field_simp [hr0.ne']
    linarith
  obtain ⟨C, _, hC⟩ := hc.exists_norm_le hR1
  let a : ℕ → ℂ := fun k ↦ c (k : ℤ) * (r : ℂ) ^ k
  let b : ℕ → ℂ := fun k ↦ c (-(k + 1 : ℤ)) * (kernelP α (k + 1) (r ^ 2) : ℂ) * (r : ℂ) ^ (k + 1)
  have ha_sum : Summable fun k : ℕ ↦ ‖a k‖ := by
    refine Summable.of_norm_bounded ((summable_geometric_of_lt_one (by positivity) hRr).mul_left C)
      fun k ↦ ?_
    rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hr0.le, mul_pow]
    calc ‖c (k : ℤ)‖ * r ^ k ≤ (C * R ^ (k : ℤ).natAbs) * r ^ k :=
          mul_le_mul_of_nonneg_right (hC (k : ℤ)) (pow_nonneg hr0.le _)
      _ = C * (R ^ k * r ^ k) := by simp; ring
  have hb_sum : Summable fun k : ℕ ↦ ‖b k‖ := by
    set M := max 1 ((1 - r ^ 2) ^ α)
    have hM : 0 ≤ M := le_trans zero_le_one (le_max_left _ _)
    refine Summable.of_norm_bounded
      ((summable_geometric_of_lt_one (by positivity) hRr).mul_left (C * R * r * M)) fun k ↦ ?_
    rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, norm_mul, norm_pow, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg hr0.le, Real.norm_eq_abs]
    have hkc := hC (-(k + 1 : ℤ))
    have hnat : (-(k + 1 : ℤ)).natAbs = k + 1 := by omega
    rw [hnat] at hkc
    have hP := abs_kernelP_le_of_mem_Ico (α := α) hr0.le hr1 k
    calc ‖c (-(k + 1 : ℤ))‖ * |kernelP α (k + 1) (r ^ 2)| * r ^ (k + 1)
        ≤ (C * R ^ (k + 1)) * M * r ^ (k + 1) := by gcongr
      _ = C * R * r * M * (R * r) ^ k := by rw [pow_succ, pow_succ, mul_pow]; ring
  let f₁ : ℝ → ℂ := fun θ ↦ ∑' k : ℕ, a k * fourier (k : ℤ) (θ : AddCircle (2 * π))
  let f₂ : ℝ → ℂ := fun θ ↦ ∑' k : ℕ, b k * fourier (-(k + 1 : ℤ)) (θ : AddCircle (2 * π))
  have heq : (fun θ : ℝ ↦ u ((r : ℂ) * Complex.unitCircleParam θ)) = fun θ ↦ f₁ θ + f₂ θ := by
    ext θ
    have hz : (r : ℂ) * Complex.unitCircleParam θ ∈ Complex.openUnitDisk := by
      rw [Complex.mem_openUnitDisk_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le,
        Complex.norm_unitCircleParam, mul_one]
      exact hr1
    have hnorm : ‖(r : ℂ) * Complex.unitCircleParam θ‖ ^ 2 = r ^ 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le, Complex.norm_unitCircleParam,
        mul_one]
    rw [((hasAlphaSeries_iff.mp hu).2 _ hz).2.2, hnorm]
    congr 1
    · refine tsum_congr fun k ↦ ?_
      rw [mul_pow, unitCircleParam_pow_eq_fourier]
      simp only [a]; ring
    · refine tsum_congr fun k ↦ ?_
      rw [star_mul', Complex.star_def, Complex.conj_ofReal, mul_pow,
        show (starRingEnd ℂ) (Complex.unitCircleParam θ) = star (Complex.unitCircleParam θ) from
          rfl,
        star_unitCircleParam_pow_eq_fourier,
        show -(↑(k + 1) : ℤ) = -(k + 1 : ℤ) by push_cast; ring]
      simp only [b]; ring
  have hadd (n : ℤ) :
      fourierCoeffOn Real.two_pi_pos (fun θ : ℝ ↦ u ((r : ℂ) * Complex.unitCircleParam θ)) n =
        (∑' k : ℕ, a k * (Pi.single (k : ℤ) (1 : ℂ) : ℤ → ℂ) n) +
          ∑' k : ℕ, b k * (Pi.single (-(k + 1 : ℤ)) (1 : ℂ) : ℤ → ℂ) n := by
    rw [heq, TauCeti.fourierCoeffOn_add Real.two_pi_pos
      ((continuous_tsum_fourier _ ha_sum).intervalIntegrable _ _)
      ((continuous_tsum_fourier _ hb_sum).intervalIntegrable _ _),
      fourierCoeffOn_tsum_fourier _ ha_sum, fourierCoeffOn_tsum_fourier _ hb_sum]
  refine ⟨fun m ↦ ?_, fun m ↦ ?_⟩
  · rw [hadd (m : ℤ)]
    have hs1 : (∑' k : ℕ, a k * (Pi.single (k : ℤ) (1 : ℂ) : ℤ → ℂ) (m : ℤ)) = a m := by
      rw [tsum_eq_single m]
      · simp
      · intro k hk
        rw [Pi.single_eq_of_ne (by omega), mul_zero]
    have hs2 :
        (∑' k : ℕ, b k * (Pi.single (-(k + 1 : ℤ)) (1 : ℂ) : ℤ → ℂ) (m : ℤ)) = 0 := by
      have h0 : ∀ k : ℕ, b k * (Pi.single (-(k + 1 : ℤ)) (1 : ℂ) : ℤ → ℂ) (m : ℤ) = 0 := by
        intro k; rw [Pi.single_eq_of_ne (by omega), mul_zero]
      rw [tsum_congr h0, tsum_zero]
    rw [hs1, hs2, add_zero]
  · rw [hadd (-(m + 1 : ℤ))]
    have hs1 :
        (∑' k : ℕ, a k * (Pi.single (k : ℤ) (1 : ℂ) : ℤ → ℂ) (-(m + 1 : ℤ))) = 0 := by
      have h0 : ∀ k : ℕ, a k * (Pi.single (k : ℤ) (1 : ℂ) : ℤ → ℂ) (-(m + 1 : ℤ)) = 0 := by
        intro k; rw [Pi.single_eq_of_ne (by omega), mul_zero]
      rw [tsum_congr h0, tsum_zero]
    have hs2 :
        (∑' k : ℕ, b k * (Pi.single (-(k + 1 : ℤ)) (1 : ℂ) : ℤ → ℂ) (-(m + 1 : ℤ))) = b m := by
      rw [tsum_eq_single m]
      · simp
      · intro k hk
        rw [Pi.single_eq_of_ne (by omega), mul_zero]
    rw [hs1, hs2, zero_add]

private lemma tendsto_finset_sum_real {ι α : Type*} {l : Filter α} {s : Finset ι}
    {f : ι → α → ℝ} {a : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma schwarz_parseval_bound {α : ℝ} (hα : -1 < α) {u : ℂ → ℂ} {c : ℤ → ℂ}
    (hu : HasAlphaSeries α u c) (hub : ∀ z ∈ Complex.openUnitDisk, ‖u z‖ ≤ 1) :
    Summable (fun k : ℕ ↦ ‖c (k : ℤ)‖ ^ 2) ∧
      Summable (fun k : ℕ ↦ ‖c (-(k + 1 : ℤ)) * (kernelP α (k + 1) 1 : ℂ)‖ ^ 2) ∧
      (∑' k : ℕ, ‖c (k : ℤ)‖ ^ 2) +
        ∑' k : ℕ, ‖c (-(k + 1 : ℤ))‖ ^ 2 * (kernelP α (k + 1) 1) ^ 2 ≤ 1 := by
  have hu_cont : ContinuousOn u Complex.openUnitDisk :=
    (contDiffOn_of_hasAlphaSeries hu).continuousOn
  have hfin : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) (2 * π))) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero]; exact ENNReal.ofReal_lt_top⟩
  have hpartial_r : ∀ r ∈ Ioo (0 : ℝ) 1, ∀ N : ℕ,
      (∑ k ∈ Finset.range N, ‖c (k : ℤ)‖ ^ 2 * r ^ (2 * k)) +
        (∑ k ∈ Finset.range N,
          ‖c (-(k + 1 : ℤ))‖ ^ 2 * (kernelP α (k + 1) (r ^ 2)) ^ 2 * r ^ (2 * (k + 1))) ≤ 1 := by
    intro r hr N
    let f : ℝ → ℂ := fun θ ↦ u ((r : ℂ) * Complex.unitCircleParam θ)
    have hf_mem : ∀ θ : ℝ, (r : ℂ) * Complex.unitCircleParam θ ∈ Complex.openUnitDisk := fun θ ↦ by
      rw [Complex.mem_openUnitDisk_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le,
        Complex.norm_unitCircleParam, mul_one]
      exact hr.2
    have hf_cont : Continuous f :=
      hu_cont.comp_continuous (continuous_const.mul Complex.continuous_unitCircleParam) hf_mem
    have hL2 : MemLp f 2 (volume.restrict (Ioc 0 (2 * π))) :=
      MemLp.of_bound hf_cont.aestronglyMeasurable 1
        (ae_of_all _ fun θ ↦ hub _ (hf_mem θ))
    have hsum_sq := hasSum_sq_fourierCoeffOn Real.two_pi_pos hL2
    have htsum_le : ∑' i : ℤ, ‖fourierCoeffOn Real.two_pi_pos f i‖ ^ 2 ≤ 1 := by
      rw [hsum_sq.tsum_eq, sub_zero, smul_eq_mul]
      have hint : IntervalIntegrable (fun θ : ℝ ↦ ‖f θ‖ ^ 2) volume 0 (2 * π) :=
        (hf_cont.norm.pow 2).intervalIntegrable _ _
      have hint_le : (∫ θ in (0 : ℝ)..(2 * π), ‖f θ‖ ^ 2) ≤ 2 * π := by
        calc (∫ θ in (0 : ℝ)..(2 * π), ‖f θ‖ ^ 2)
            ≤ ∫ _ in (0 : ℝ)..(2 * π), (1 : ℝ) :=
              intervalIntegral.integral_mono_on Real.two_pi_pos.le hint intervalIntegrable_const
                fun θ _ ↦ by
                  have h1 : ‖f θ‖ ≤ 1 := hub _ (hf_mem θ)
                  nlinarith [norm_nonneg (f θ)]
          _ = 2 * π := by simp
      calc (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π), ‖f θ‖ ^ 2
          ≤ (2 * π)⁻¹ * (2 * π) := mul_le_mul_of_nonneg_left hint_le (by positivity)
        _ = 1 := inv_mul_cancel₀ Real.two_pi_pos.ne'
    let s₁ : Finset ℤ := (Finset.range N).image (fun k : ℕ ↦ (k : ℤ))
    let s₂ : Finset ℤ := (Finset.range N).image (fun k : ℕ ↦ -(k + 1 : ℤ))
    have hdisj : Disjoint s₁ s₂ := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨k₁, _, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨k₂, _, hk2⟩
      omega
    have hfin_le :=
      (hsum_sq.summable.sum_le_tsum (s₁ ∪ s₂) fun _ _ ↦ sq_nonneg _).trans htsum_le
    rw [Finset.sum_union hdisj,
      Finset.sum_image (fun x _ y _ h ↦ by exact_mod_cast h),
      Finset.sum_image (fun x _ y _ h ↦ by omega)] at hfin_le
    have hfc := fourierCoeffOn_alphaSeries hu hr.1 hr.2
    refine le_trans (le_of_eq ?_) hfin_le
    congr 1
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [f]
      rw [hfc.1 k, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr.1.le, mul_pow,
        ← pow_mul, mul_comm k 2]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [f]
      rw [hfc.2 k, norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hr.1.le, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, ← pow_mul,
        mul_comm (k + 1) 2]
  have hpartial_one : ∀ N : ℕ,
      (∑ k ∈ Finset.range N, ‖c (k : ℤ)‖ ^ 2) +
        (∑ k ∈ Finset.range N, ‖c (-(k + 1 : ℤ))‖ ^ 2 * (kernelP α (k + 1) 1) ^ 2) ≤ 1 := by
    intro N
    have hsq_lim : Tendsto (fun r : ℝ ↦ r ^ 2) (𝓝[<] (1 : ℝ)) (𝓝[<] (1 : ℝ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · simpa using ((continuous_pow 2).continuousAt (x := (1 : ℝ))).tendsto.mono_left
          nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
        change r ^ 2 < 1
        nlinarith [hr.1, hr.2]
    have hsum1 : Tendsto (fun r : ℝ ↦ ∑ k ∈ Finset.range N, ‖c (k : ℤ)‖ ^ 2 * r ^ (2 * k))
        (𝓝[<] 1) (𝓝 (∑ k ∈ Finset.range N, ‖c (k : ℤ)‖ ^ 2)) := by
      refine tendsto_finset_sum_real fun k _ ↦ ?_
      simpa using tendsto_const_nhds.mul
        (((continuous_pow (2 * k)).continuousAt (x := (1 : ℝ))).tendsto.mono_left
          nhdsWithin_le_nhds)
    have hsum2 : Tendsto (fun r : ℝ ↦ ∑ k ∈ Finset.range N,
          ‖c (-(k + 1 : ℤ))‖ ^ 2 * (kernelP α (k + 1) (r ^ 2)) ^ 2 * r ^ (2 * (k + 1)))
        (𝓝[<] 1)
        (𝓝 (∑ k ∈ Finset.range N, ‖c (-(k + 1 : ℤ))‖ ^ 2 * (kernelP α (k + 1) 1) ^ 2)) := by
      refine tendsto_finset_sum_real fun k _ ↦ ?_
      have hP_lim : Tendsto (fun r : ℝ ↦ kernelP α (k + 1) (r ^ 2)) (𝓝[<] 1)
          (𝓝 (kernelP α (k + 1) 1)) :=
        (tendsto_kernelP_one hα (by omega)).comp hsq_lim
      have hP2_lim := (hP_lim.pow 2).const_mul (‖c (-(k + 1 : ℤ))‖ ^ 2)
      have hr_lim : Tendsto (fun r : ℝ ↦ r ^ (2 * (k + 1))) (𝓝[<] 1) (𝓝 (1 : ℝ)) := by
        simpa using ((continuous_pow (2 * (k + 1))).continuousAt (x := (1 : ℝ))).tendsto.mono_left
          nhdsWithin_le_nhds
      simpa using hP2_lim.mul hr_lim
    have hev : ∀ᶠ r in 𝓝[<] (1 : ℝ),
        (∑ k ∈ Finset.range N, ‖c (k : ℤ)‖ ^ 2 * r ^ (2 * k)) +
          (∑ k ∈ Finset.range N,
            ‖c (-(k + 1 : ℤ))‖ ^ 2 * (kernelP α (k + 1) (r ^ 2)) ^ 2 * r ^ (2 * (k + 1))) ≤ 1 := by
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
      exact hpartial_r r hr N
    exact le_of_tendsto (hsum1.add hsum2) hev
  have hs1 : Summable (fun k : ℕ ↦ ‖c (k : ℤ)‖ ^ 2) :=
    summable_of_sum_range_le (fun _ ↦ sq_nonneg _) fun N ↦
      le_trans (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ by positivity))
        (hpartial_one N)
  have hs2_raw : Summable (fun k : ℕ ↦ ‖c (-(k + 1 : ℤ))‖ ^ 2 * (kernelP α (k + 1) 1) ^ 2) :=
    summable_of_sum_range_le (fun _ ↦ by positivity) fun N ↦
      le_trans (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ by positivity))
        (hpartial_one N)
  have hs2_eq : (fun k : ℕ ↦ ‖c (-(k + 1 : ℤ)) * (kernelP α (k + 1) 1 : ℂ)‖ ^ 2) =
      fun k : ℕ ↦ ‖c (-(k + 1 : ℤ))‖ ^ 2 * (kernelP α (k + 1) 1) ^ 2 := by
    ext k
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  have hs2 : Summable (fun k : ℕ ↦ ‖c (-(k + 1 : ℤ)) * (kernelP α (k + 1) 1 : ℂ)‖ ^ 2) :=
    hs2_eq ▸ hs2_raw
  have htsum_lim := hs1.hasSum.tendsto_sum_nat.add hs2_raw.hasSum.tendsto_sum_nat
  exact ⟨hs1, hs2, le_of_tendsto htsum_lim (Eventually.of_forall hpartial_one)⟩

/-- Parseval coefficient inequality `(2.9)` for a bounded $\alpha$-harmonic series on
`Complex.openUnitDisk`: for `-1 < α`, if `HasAlphaSeries α u c` and `‖u z‖ ≤ 1` for all
`z ∈ Complex.openUnitDisk`, then `∑' k, ‖c k‖^2 + ∑' k, ‖c (-k-1)‖^2 * P_{α,k+1}(1)^2 ≤ 1`. -/
theorem parseval_bound_of_hasAlphaSeries {α : ℝ} (hα : -1 < α) {u : ℂ → ℂ} {c : ℤ → ℂ}
    (hu : HasAlphaSeries α u c) (hub : ∀ z ∈ Complex.openUnitDisk, ‖u z‖ ≤ 1) :
    Summable (fun k : ℕ ↦ ‖c (k : ℤ)‖ ^ 2) ∧
      Summable (fun k : ℕ ↦ ‖c (-(k + 1 : ℤ)) * (kernelP α (k + 1) 1 : ℂ)‖ ^ 2) ∧
      (∑' k : ℕ, ‖c (k : ℤ)‖ ^ 2) +
        ∑' k : ℕ, ‖c (-(k + 1 : ℤ))‖ ^ 2 * (kernelP α (k + 1) 1) ^ 2 ≤ 1 :=
  schwarz_parseval_bound hα hu hub

/-! ### Theorem 1.3 (`schwarz_rigidity`) and Proposition 1.4 (`not_complexJacobian_zero_gt_one`) -/

private lemma kernelP_one_pos {α : ℝ} (hα : -1 < α) {k : ℕ} (hk : 1 ≤ k) :
    0 < kernelP α k 1 := by
  rw [kernelP_one_eq_beta hα hk]
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  exact div_pos
    (mul_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos hk_pos))
    (Real.Gamma_pos_of_pos (by linarith))

private lemma complexJacobian_zero_ge_one_of_minDirectionalStretch_eq_one {α : ℝ} {u : ℂ → ℂ}
    (hu : IsAlphaHarmonic α u) (hsp : IsAlphaSensePreservingOnDisk u)
    (hlam : Complex.minDirectionalStretch u 0 = 1) :
    1 ≤ Complex.complexJacobian u 0 := by
  have h1 : ContDiffAt ℝ 1 u 0 :=
    (hu.contDiffOn.contDiffAt (Complex.isOpen_openUnitDisk.mem_nhds (by simp))).of_le
      (by decide)
  have hle : ‖Complex.planarWirtingerDerivBar u 0‖ ≤ ‖Complex.planarWirtingerDeriv u 0‖ :=
    norm_planarWirtingerDerivBar_le_of_sensePreservingAt h1
      ((isAlphaSensePreservingOnDisk_iff.mp hsp) 0 (by simp))
  rw [Complex.minDirectionalStretch_apply, abs_of_nonneg (sub_nonneg.mpr hle)] at hlam
  rw [Complex.complexJacobian_apply]
  have hfac : ‖Complex.planarWirtingerDeriv u 0‖ ^ 2 - ‖Complex.planarWirtingerDerivBar u 0‖ ^ 2 =
      (‖Complex.planarWirtingerDeriv u 0‖ + ‖Complex.planarWirtingerDerivBar u 0‖) *
        (‖Complex.planarWirtingerDeriv u 0‖ - ‖Complex.planarWirtingerDerivBar u 0‖) := by
    ring
  rw [hfac, hlam, mul_one]
  linarith [norm_nonneg (Complex.planarWirtingerDerivBar u 0)]

/-- **Theorem 1.3** (`\label{theorem1.3}`): Schwarz-type rigidity for kernel $\alpha$-harmonic
mappings. If `u` is sense-preserving and $\alpha$-harmonic on `Complex.openUnitDisk` with `u 0 = 0`,
`‖u z‖ < 1` on `Complex.openUnitDisk`, and either `Complex.complexJacobian u 0 = 1` or
`Complex.minDirectionalStretch u 0 = 1`, then `u z = β * z` on `Complex.openUnitDisk` for some
`β : ℂ` with `‖β‖ = 1`. -/
theorem schwarz_rigidity {α : ℝ} {u : ℂ → ℂ}
    (hu : IsAlphaHarmonic α u) (hsp : IsAlphaSensePreservingOnDisk u)
    (hu0 : u 0 = 0) (hub : ∀ z ∈ Complex.openUnitDisk, ‖u z‖ < 1)
    (hext : Complex.complexJacobian u 0 = 1 ∨ Complex.minDirectionalStretch u 0 = 1) :
    ∃ β : ℂ, ‖β‖ = 1 ∧ ∀ z ∈ Complex.openUnitDisk, u z = β * z := by
  obtain ⟨c, hc⟩ := hasAlphaSeries_of_isAlphaHarmonic hu
  have hc0 : c 0 = 0 := hc.coeff_zero.trans hu0
  have hc1 : c 1 = Complex.planarWirtingerDeriv u 0 := hc.coeff_one_eq_wirtinger
  have hcn1 : c (-1) = Complex.planarWirtingerDerivBar u 0 := hc.coeff_neg_one_eq_wirtingerBar
  have hJ : 1 ≤ Complex.complexJacobian u 0 := by
    rcases hext with hJ_eq | hlam
    · linarith
    · exact complexJacobian_zero_ge_one_of_minDirectionalStretch_eq_one hu hsp hlam
  rw [Complex.complexJacobian_apply, ← hc1, ← hcn1] at hJ
  obtain ⟨hs1, _, hbound⟩ :=
    parseval_bound_of_hasAlphaSeries hu.alpha_gt_neg_one hc fun z hz ↦ (hub z hz).le
  have hs2 : Summable (fun k : ℕ ↦ ‖c (-(k + 1 : ℤ))‖ ^ 2 * (kernelP α (k + 1) 1) ^ 2) := by
    simpa [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs] using
      (parseval_bound_of_hasAlphaSeries hu.alpha_gt_neg_one hc fun z hz ↦ (hub z hz).le).2.1
  have h1_le_sum : ‖c 1‖ ^ 2 ≤ ∑' k : ℕ, ‖c (k : ℤ)‖ ^ 2 := by
    simpa using hs1.le_tsum 1 fun k _ ↦ sq_nonneg _
  have hsum2_nn : 0 ≤ ∑' k : ℕ, ‖c (-(k + 1 : ℤ))‖ ^ 2 * (kernelP α (k + 1) 1) ^ 2 :=
    tsum_nonneg fun _ ↦ by positivity
  have hc1_sq : ‖c 1‖ ^ 2 = 1 := by
    linarith [sq_nonneg ‖c (-1)‖]
  have hc1_norm : ‖c 1‖ = 1 := by
    nlinarith [norm_nonneg (c 1)]
  have hsum1_le : ∑' k : ℕ, ‖c (k : ℤ)‖ ^ 2 ≤ 1 := by linarith
  have hc_pos_zero : ∀ k : ℕ, k ≠ 1 → c (k : ℤ) = 0 := by
    intro k hk
    by_cases hk0 : k = 0
    · simpa [hk0] using hc0
    have hpair : ‖c 1‖ ^ 2 + ‖c (k : ℤ)‖ ^ 2 ≤ ∑' j : ℕ, ‖c (j : ℤ)‖ ^ 2 := by
      have hsub := hs1.sum_le_tsum ({1, k} : Finset ℕ) fun _ _ ↦ sq_nonneg _
      rwa [Finset.sum_pair hk.symm] at hsub
    have hnorm0 : ‖c (k : ℤ)‖ ^ 2 = 0 := by
      linarith [sq_nonneg ‖c (k : ℤ)‖]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)
  have hc_neg_zero : ∀ k : ℕ, c (-(k + 1 : ℤ)) = 0 := by
    intro k
    have hterm_le :
        ‖c (-(k + 1 : ℤ))‖ ^ 2 * (kernelP α (k + 1) 1) ^ 2 ≤
          ∑' j : ℕ, ‖c (-(j + 1 : ℤ))‖ ^ 2 * (kernelP α (j + 1) 1) ^ 2 :=
      hs2.le_tsum k fun _ _ ↦ by positivity
    have hterm0 : ‖c (-(k + 1 : ℤ))‖ ^ 2 * (kernelP α (k + 1) 1) ^ 2 = 0 := by
      have : 0 ≤ ‖c (-(k + 1 : ℤ))‖ ^ 2 * (kernelP α (k + 1) 1) ^ 2 := by positivity
      linarith [hc1_sq, h1_le_sum, hbound, hterm_le]
    have hP_pos : 0 < kernelP α (k + 1) 1 := kernelP_one_pos hu.alpha_gt_neg_one (by omega)
    have hP_sq_ne : (kernelP α (k + 1) 1) ^ 2 ≠ 0 := pow_ne_zero 2 hP_pos.ne'
    have hnorm0 : ‖c (-(k + 1 : ℤ))‖ ^ 2 = 0 := (mul_eq_zero.mp hterm0).resolve_right hP_sq_ne
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)
  refine ⟨c 1, hc1_norm, fun z hz ↦ ?_⟩
  rw [((hasAlphaSeries_iff.mp hc).2 z hz).2.2]
  have hs_hol : (∑' k : ℕ, c (k : ℤ) * z ^ k) = c 1 * z := by
    rw [tsum_eq_single 1]
    · simp
    · intro k hk
      rw [hc_pos_zero k hk, zero_mul]
  have hs_anti :
      (∑' k : ℕ, c (-(k + 1 : ℤ)) * (kernelP α (k + 1) (‖z‖ ^ 2) : ℂ) * (star z) ^ (k + 1)) =
        0 := by
    simp_rw [hc_neg_zero, zero_mul, tsum_zero]
  rw [hs_hol, hs_anti, add_zero]

/-- **Proposition 1.4** (`\label{proposition1.4}`, sharpened): if `u` is $\alpha$-harmonic on
`Complex.openUnitDisk` with `‖u z‖ < 1` on `Complex.openUnitDisk`, then
`¬ (1 < Complex.complexJacobian u 0)`. -/
theorem not_complexJacobian_zero_gt_one {α : ℝ} {u : ℂ → ℂ}
    (hu : IsAlphaHarmonic α u) (hub : ∀ z ∈ Complex.openUnitDisk, ‖u z‖ < 1) :
    ¬ (1 < Complex.complexJacobian u 0) := by
  intro hJ
  obtain ⟨c, hc⟩ := hasAlphaSeries_of_isAlphaHarmonic hu
  have hc1 : c 1 = Complex.planarWirtingerDeriv u 0 := hc.coeff_one_eq_wirtinger
  have hcn1 : c (-1) = Complex.planarWirtingerDerivBar u 0 := hc.coeff_neg_one_eq_wirtingerBar
  obtain ⟨hs1, _, hbound⟩ :=
    parseval_bound_of_hasAlphaSeries hu.alpha_gt_neg_one hc fun z hz ↦ (hub z hz).le
  have h1_le_sum : ‖c 1‖ ^ 2 ≤ ∑' k : ℕ, ‖c (k : ℤ)‖ ^ 2 := by
    simpa using hs1.le_tsum 1 fun k _ ↦ sq_nonneg _
  have hsum2_nn : 0 ≤ ∑' k : ℕ, ‖c (-(k + 1 : ℤ))‖ ^ 2 * (kernelP α (k + 1) 1) ^ 2 :=
    tsum_nonneg fun _ ↦ by positivity
  rw [Complex.complexJacobian_apply, ← hc1, ← hcn1] at hJ
  linarith [sq_nonneg ‖c (-1)‖]

/-- **Proposition 1.4** (`\label{proposition1.4}`, literal existential formulation): there does
not exist a sense-preserving $\alpha$-harmonic mapping `u` on `Complex.openUnitDisk` with
`u 0 = 0`, `‖u z‖ < 1` on `Complex.openUnitDisk`, and `1 < Complex.complexJacobian u 0`. -/
theorem not_exists_sensePreserving_complexJacobian_zero_gt_one (α : ℝ) :
    ¬ ∃ u : ℂ → ℂ, IsAlphaHarmonic α u ∧ IsAlphaSensePreservingOnDisk u ∧ u 0 = 0 ∧
      (∀ z ∈ Complex.openUnitDisk, ‖u z‖ < 1) ∧ 1 < Complex.complexJacobian u 0 := by
  rintro ⟨u, hu, _, _, hub, hJ⟩
  exact not_complexJacobian_zero_gt_one hu hub hJ

/-! ### Non-Vacuity Witness -/

/-- Joint non-vacuity witness for Theorem 1.3 and Proposition 1.4: for every `α > -1`, the identity
map `(id : ℂ → ℂ)` is $\alpha$-harmonic, sense-preserving on `Complex.openUnitDisk`, fixes `0`,
maps `Complex.openUnitDisk` into itself, and satisfies both `Complex.complexJacobian id 0 = 1`
and `Complex.minDirectionalStretch id 0 = 1`. -/
theorem schwarz_rigidity_id_witness {α : ℝ} (hα : -1 < α) :
    IsAlphaHarmonic α (id : ℂ → ℂ) ∧ IsAlphaSensePreservingOnDisk (id : ℂ → ℂ) ∧
      (id : ℂ → ℂ) 0 = 0 ∧ (∀ z ∈ Complex.openUnitDisk, ‖(id : ℂ → ℂ) z‖ < 1) ∧
      Complex.complexJacobian (id : ℂ → ℂ) 0 = 1 ∧
      Complex.minDirectionalStretch (id : ℂ → ℂ) 0 = 1 := by
  have hid_eq : (id : ℂ → ℂ) = fun w : ℂ ↦ w ^ 1 := by
    ext w; simp
  refine ⟨hid_eq ▸ isAlphaHarmonic_pow hα 1, isAlphaSensePreservingOnDisk_id, rfl,
    fun z hz ↦ Complex.mem_openUnitDisk_iff.mp hz, ?_, ?_⟩
  · exact Complex.complexJacobian_id 0
  · simp [Complex.minDirectionalStretch_apply]

end Papers.arxiv_2401_10434
