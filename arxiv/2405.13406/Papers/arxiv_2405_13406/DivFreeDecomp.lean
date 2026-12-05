module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Rodríguez-Arenas, Jochen
   Wengenroth, "Smirnov-decompositions of vector fields", arXiv:2405.13406,
   https://arxiv.org/abs/2405.13406. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_13406.CurveMeasurability
public import Papers.arxiv_2405_13406.KernelConvolution
public import Papers.arxiv_2405_13406.Liouville
public import Mathlib.MeasureTheory.Measure.Support

import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Tight
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import TauCeti.MeasureTheory.Measure.Prokhorov

/-!
# Smirnov Decompositions of Vector Fields: Divergence-Free Charges

Proof of Smirnov's decomposition theorem for divergence-free charges (`\label{ThA}`, Theorem 2.1)
and the endpoint-marginal representation for the variation measure (`\label{ThA2}`, Proposition 4.2)
from `arXiv:2405.13406` (Alberto Rodríguez-Arenas and Jochen Wengenroth, *Smirnov-decompositions of
vector fields*), proved under standard Lean axioms.

## Main results

* `Papers.arxiv_2405_13406.exists_smirnov_decomp_and_endpoints_of_isDivFree`: joint theorem
  giving a finite positive Borel measure $\nu$ on $K_\ell$ decomposing a divergence-free charge
  $\mu$ (`IsCurveDecomp`, `IsVariationDecomp`), with $\nu(K_\ell) = \mathrm{var}(\mu)/\ell$,
  $\nu$-almost every curve supported in $\mathrm{supp}(\lvert\!\lvert\mu\rvert\!\rvert)$ with
  $\mathrm{var}([\gamma]) = L(\gamma) = \ell$, and endpoint marginals
  $\lvert\!\lvert\mu\rvert\!\rvert = \ell \int_{K_\ell} \delta_{\gamma(0)}\,d\nu(\gamma) =
  \ell \int_{K_\ell} \delta_{\gamma(\ell)}\,d\nu(\gamma)$ (`\label{ThA}` and `\label{ThA2}`).
* `Papers.arxiv_2405_13406.exists_smirnov_decomp_of_isDivFree`: Theorem 2.1
  stated directly as a standalone theorem.

## Source correspondence

* Section 2 (`SmirnovDecomposition-arxiv.tex`, lines 366–373): statement of Theorem 2.1.
* Section 4 (`SmirnovDecomposition-arxiv.tex`, lines 869–980): mollified flow decompositions,
  weak$^*$ subsequential limit on $\hat{K}_\ell$, variation and length saturation, and support
  concentration.
* Section 4 (`SmirnovDecomposition-arxiv.tex`, lines 1081–1122): Proposition 4.2
  identifying $\lvert\!\lvert\mu\rvert\!\rvert$ with the scaled pushforward of $\nu$ under the
  endpoint evaluation maps $\gamma \mapsto \gamma(0)$ and $\gamma \mapsto \gamma(\ell)$.

## Formalization Notes

None.
-/

public section

open scoped BoundedContinuousFunction Distributions ENNReal Filter InnerProductSpace
  MeasureTheory NNReal Topology
open Filter Function MeasureTheory Metric Set

namespace Papers.arxiv_2405_13406

/-! ### Local Helpers and Mollified Flow Decomposition -/

section SmoothApprox

private lemma isBounded_of_norm_le {α E : Type*} [SeminormedAddCommGroup E]
    {f : α → E} (C : ℝ) (hC : ∀ x, ‖f x‖ ≤ C) : Bornology.IsBounded (Set.range f) := by
  refine isBounded_iff_forall_norm_le.mpr ⟨C, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact hC x

private lemma isBounded_testFunction {n : ℕ} (φ : 𝓓(RnOpen n, EuclideanSpace ℝ (Fin n))) :
    Bornology.IsBounded (Set.range (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))) := by
  obtain ⟨C, hC⟩ := φ.continuous.bounded_above_of_compact_support φ.hasCompactSupport
  exact isBounded_of_norm_le C hC

private lemma continuous_eval_curve {n : ℕ} {ℓ : ℝ} (t : Icc (0 : ℝ) ℓ) :
    Continuous (fun γ : CurveSpace n ℓ ↦ γ.1 t) :=
  (continuous_eval_const t).comp continuous_subtype_val

private lemma measurable_eval_curve {n : ℕ} {ℓ : ℝ} (t : Icc (0 : ℝ) ℓ) :
    Measurable (fun γ : CurveSpace n ℓ ↦ γ.1 t) :=
  (continuous_eval_curve t).measurable

private lemma integrable_of_bounded_finite {α : Type*} [MeasurableSpace α]
    (m : Measure α) [IsFiniteMeasure m] {g : α → ℝ}
    (hgm : Measurable g) (C : ℝ) (hC : ∀ x, |g x| ≤ C) : Integrable g m :=
  Integrable.of_bound hgm.aestronglyMeasurable C (Eventually.of_forall hC)

private lemma smoothApprox_decomp {n : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ) {μ : Charge n} (hμ : μ ≠ 0)
    (hdiv : IsDivFree μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ ν : Measure (CurveSpace n ℓ),
      IsFiniteMeasure ν ∧
      ν univ = ENNReal.ofReal (totalVar μ / ℓ) ∧
      (∀ φ : 𝓓(RnOpen n, EuclideanSpace ℝ (Fin n)),
        ∫ γ, chargeTestPair (curveCharge hℓ γ) φ ∂ν =
          ∫ x, ⟪smoothChargeDensity μ ε x, φ x⟫_ℝ) ∧
      (∀ φ : 𝓓(RnOpen n, EuclideanSpace ℝ (Fin n)), (∀ x, ‖φ x‖ ≤ 1) →
        ∫ x, ⟪smoothChargeDensity μ ε x, φ x⟫_ℝ ≤
          ℓ * ∫ γ, ‖φ (γ.1 ⟨0, left_mem_Icc.mpr hℓ.le⟩)‖ ∂ν) := by
  let ϕ := smoothUnitField μ ε
  have hϕ_cd : ContDiff ℝ 1 ϕ := smoothUnitField_contDiff_one μ hε hμ
  have hϕ_bd : ∀ x, ‖ϕ x‖ ≤ 1 := norm_smoothUnitField_le_one μ hε hμ
  let ϱ : Measure (EuclideanSpace ℝ (Fin n)) :=
    volume.withDensity (fun x ↦ ENNReal.ofReal (smoothVarDensity μ ε x))
  have hϱ_meas : Measurable (fun x ↦ ENNReal.ofReal (smoothVarDensity μ ε x)) :=
    ENNReal.measurable_ofReal.comp (smoothVarDensity_contDiff_one μ hε).continuous.measurable
  have hϱ_univ : ϱ univ = ENNReal.ofReal (totalVar μ) := by
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_smoothVarDensity μ hε)
        (Eventually.of_forall (smoothVarDensity_nonneg μ hε)),
      integral_smoothVarDensity_eq μ hε]
  have hϱ_fin : IsFiniteMeasure ϱ := ⟨hϱ_univ ▸ ENNReal.ofReal_lt_top⟩
  have hlt_top : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
      ENNReal.ofReal (smoothVarDensity μ ε x) < ∞ :=
    Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  have hϱ_div : IsLocalDivFree ϕ ϱ := by
    rw [isLocalDivFree_iff]
    intro ψ
    rw [integral_withDensity_eq_integral_toReal_smul hϱ_meas hlt_top]
    have hsmul : (fun x ↦ (ENNReal.ofReal (smoothVarDensity μ ε x)).toReal •
          ⟪ϕ x, euclidGradient ψ x⟫_ℝ) =
        fun x ↦ ⟪ϕ x, euclidGradient ψ x⟫_ℝ * smoothVarDensity μ ε x := by
      ext x
      rw [smul_eq_mul, ENNReal.toReal_ofReal (smoothVarDensity_nonneg μ hε x), mul_comm]
    rw [hsmul]
    exact integral_inner_smoothUnitField_euclidGradient_eq_zero hdiv hε hμ ψ
  obtain ⟨u, hu, hinv⟩ := liouville_measure_invariant_of_isLinearlyBounded hϕ_cd
    (IsLinearlyBounded.of_bounded ⟨1, zero_lt_one, hϕ_bd⟩) ϱ hϱ_div
  let Γ : EuclideanSpace ℝ (Fin n) → CurveSpace n ℓ := hu.toCurve hϕ_bd ℓ
  have hΓ_cont : Continuous Γ := hu.continuous_toCurve hϕ_bd ℓ
  let ν : Measure (CurveSpace n ℓ) := ENNReal.ofReal ℓ⁻¹ • (ϱ.map Γ)
  have hν_univ : ν univ = ENNReal.ofReal (totalVar μ / ℓ) := by
    simp only [ν, smul_apply, smul_eq_mul, Measure.map_apply hΓ_cont.measurable
      MeasurableSet.univ, Set.preimage_univ, hϱ_univ]
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hℓ.le), div_eq_inv_mul]
  have hν_fin : IsFiniteMeasure ν := ⟨hν_univ ▸ ENNReal.ofReal_lt_top⟩
  refine ⟨ν, hν_fin, hν_univ, ?_, ?_⟩
  · intro φ
    have hφ_bd := isBounded_testFunction φ
    obtain ⟨Cφ, hCφ⟩ := φ.continuous.bounded_above_of_compact_support φ.hasCompactSupport
    let C₀ : ℝ := max Cφ 0
    have hC₀ : ∀ y, ‖φ y‖ ≤ C₀ := fun y ↦ (hCφ y).trans (le_max_left _ _)
    have hpair_meas : Measurable (fun γ : CurveSpace n ℓ ↦ chargeTestPair (curveCharge hℓ γ) φ) :=
      by simpa only [chargeTestPair_def] using
        measurable_curveCharge_pair hℓ φ.continuous.measurable hφ_bd
    let μt : Measure ℝ := volume.restrict (Ioc (0 : ℝ) ℓ)
    have hμt_fin : IsFiniteMeasure μt := ⟨by simp [μt]⟩
    have hae_Ioo : ∀ᵐ t ∂μt, t ∈ Ioo (0 : ℝ) ℓ := by
      dsimp only [μt]
      rw [ae_iff, show {a | ¬a ∈ Ioo (0 : ℝ) ℓ} = (Ioo (0 : ℝ) ℓ)ᶜ from rfl,
        Measure.restrict_apply measurableSet_Ioo.compl]
      have hsub : (Ioo (0 : ℝ) ℓ)ᶜ ∩ Ioc (0 : ℝ) ℓ ⊆ {ℓ} := by
        rintro t ⟨hnot, hlo, hhi⟩
        by_contra hne
        exact hnot ⟨hlo, lt_of_le_of_ne hhi hne⟩
      exact measure_mono_null hsub Real.volume_singleton
    let G : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun p ↦ ⟪φ (u p.2 p.1), ϕ (u p.2 p.1)⟫_ℝ
    have hcurve_eq : ∀ x, chargeTestPair (curveCharge hℓ (Γ x)) φ = ∫ t, G (x, t) ∂μt := fun x ↦ by
      rw [chargeTestPair_def, chargePair_curveCharge hℓ (Γ x) φ.continuous.measurable hφ_bd,
        intervalIntegral.integral_of_le hℓ.le]
      refine integral_congr_ae (hae_Ioo.mono fun t ht ↦ ?_)
      have hev : curveExt hℓ (Γ x) =ᶠ[𝓝 t] fun s ↦ u s x := by
        filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
        rw [curveExt_of_mem_Icc hℓ (Γ x) (Ioo_subset_Icc_self hs), hu.toCurve_apply]
      dsimp only [G]
      rw [hev.deriv_eq, curveExt_of_mem_Icc hℓ (Γ x) (Ioo_subset_Icc_self ht), hu.toCurve_apply,
        (hu.hasDerivAt t x).deriv]
    have hG_cont : Continuous G :=
      (φ.continuous.comp (hu.continuous_uncurry.comp (continuous_snd.prodMk continuous_fst))).inner
        (hϕ_cd.continuous.comp (hu.continuous_uncurry.comp (continuous_snd.prodMk continuous_fst)))
    have hG_int : Integrable G (ϱ.prod μt) :=
      Integrable.of_bound hG_cont.aestronglyMeasurable C₀ (Eventually.of_forall fun p ↦ by
        rw [Real.norm_eq_abs]
        exact (abs_real_inner_le_norm _ _).trans
          ((mul_le_mul (hC₀ _) (hϕ_bd _) (norm_nonneg _) (le_max_right _ _)).trans_eq
            (mul_one _)))
    calc ∫ γ, chargeTestPair (curveCharge hℓ γ) φ ∂ν
      _ = (ENNReal.ofReal ℓ⁻¹).toReal * ∫ γ, chargeTestPair (curveCharge hℓ γ) φ ∂(ϱ.map Γ) := by
          rw [integral_smul_measure, smul_eq_mul]
      _ = ℓ⁻¹ * ∫ x, chargeTestPair (curveCharge hℓ (Γ x)) φ ∂ϱ := by
          rw [ENNReal.toReal_ofReal (inv_nonneg.mpr hℓ.le),
            integral_map hΓ_cont.measurable.aemeasurable hpair_meas.aestronglyMeasurable]
      _ = ℓ⁻¹ * ∫ x, (∫ t, G (x, t) ∂μt) ∂ϱ := by
          congr 1; exact integral_congr_ae (Eventually.of_forall hcurve_eq)
      _ = ℓ⁻¹ * ∫ t, (∫ x, G (x, t) ∂ϱ) ∂μt := by
          rw [integral_integral_swap hG_int]
      _ = ℓ⁻¹ * ∫ _t in Ioc (0 : ℝ) ℓ, ∫ y, ⟪φ y, ϕ y⟫_ℝ ∂ϱ := by
          congr 1
          refine setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
          have hint_y : Continuous (fun y ↦ ⟪φ y, ϕ y⟫_ℝ) :=
            φ.continuous.inner hϕ_cd.continuous
          conv_rhs =>
            rw [← hinv t, integral_map (hu.contDiff_apply t).continuous.measurable.aemeasurable
              hint_y.aestronglyMeasurable]
      _ = ℓ⁻¹ * (ℓ * ∫ y, ⟪φ y, ϕ y⟫_ℝ ∂ϱ) := by
          rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioc, sub_zero,
            ENNReal.toReal_ofReal hℓ.le]
      _ = ∫ y, ⟪φ y, ϕ y⟫_ℝ ∂ϱ := by rw [← mul_assoc, inv_mul_cancel₀ hℓ.ne', one_mul]
      _ = ∫ y, ⟪smoothChargeDensity μ ε y, φ y⟫_ℝ := by
          rw [integral_withDensity_eq_integral_toReal_smul hϱ_meas hlt_top]
          refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
          dsimp only
          rw [smul_eq_mul, ENNReal.toReal_ofReal (smoothVarDensity_nonneg μ hε y),
            real_inner_comm, ← real_inner_smul_left,
            smoothUnitField_smul_smoothVarDensity μ hε hμ y]
  · intro φ hφ_norm
    have hint_lhs : Integrable (fun x ↦ ⟪smoothChargeDensity μ ε x, φ x⟫_ℝ) volume := by
      refine Integrable.mono' (integrable_smoothVarDensity μ hε)
        ((smoothChargeDensity_contDiff_one μ hε).continuous.inner
          φ.continuous).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs]
      calc |⟪smoothChargeDensity μ ε x, φ x⟫_ℝ|
        _ ≤ ‖smoothChargeDensity μ ε x‖ * ‖φ x‖ := abs_real_inner_le_norm _ _
        _ ≤ smoothVarDensity μ ε x * 1 :=
          mul_le_mul (norm_smoothChargeDensity_le μ hε x) (hφ_norm x) (norm_nonneg _)
            (smoothVarDensity_nonneg μ hε x)
        _ = smoothVarDensity μ ε x := mul_one _
    have hint_rhs : Integrable (fun x ↦ ‖φ x‖ * smoothVarDensity μ ε x) volume := by
      refine Integrable.mono' (integrable_smoothVarDensity μ hε)
        (φ.continuous.norm.mul
          (smoothVarDensity_contDiff_one μ hε).continuous).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _)
        (smoothVarDensity_nonneg μ hε x))]
      exact (mul_le_mul_of_nonneg_right (hφ_norm x)
        (smoothVarDensity_nonneg μ hε x)).trans_eq (one_mul _)
    have hpt_le : ∀ x, ⟪smoothChargeDensity μ ε x, φ x⟫_ℝ ≤
        ‖φ x‖ * smoothVarDensity μ ε x := fun x ↦ by
      calc ⟪smoothChargeDensity μ ε x, φ x⟫_ℝ
        _ ≤ ‖smoothChargeDensity μ ε x‖ * ‖φ x‖ := real_inner_le_norm _ _
        _ ≤ smoothVarDensity μ ε x * ‖φ x‖ :=
          mul_le_mul_of_nonneg_right (norm_smoothChargeDensity_le μ hε x) (norm_nonneg _)
        _ = ‖φ x‖ * smoothVarDensity μ ε x := mul_comm _ _
    have hrhs_eq : ∫ x, ‖φ x‖ * smoothVarDensity μ ε x =
        ℓ * ∫ γ, ‖φ (γ.1 ⟨0, left_mem_Icc.mpr hℓ.le⟩)‖ ∂ν := by
      have h1 : ∫ x, ‖φ x‖ * smoothVarDensity μ ε x = ∫ x, ‖φ x‖ ∂ϱ := by
        rw [integral_withDensity_eq_integral_toReal_smul hϱ_meas hlt_top]
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        dsimp only
        rw [smul_eq_mul, ENNReal.toReal_ofReal (smoothVarDensity_nonneg μ hε x), mul_comm]
      have h2 : ∫ γ, ‖φ (γ.1 ⟨0, left_mem_Icc.mpr hℓ.le⟩)‖ ∂ν = ℓ⁻¹ * ∫ x, ‖φ x‖ ∂ϱ := by
        have hm_ev : Continuous (fun γ : CurveSpace n ℓ ↦
            ‖φ (γ.1 ⟨0, left_mem_Icc.mpr hℓ.le⟩)‖) :=
          φ.continuous.norm.comp (continuous_eval_curve ⟨0, left_mem_Icc.mpr hℓ.le⟩)
        rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr hℓ.le),
          integral_map hΓ_cont.measurable.aemeasurable hm_ev.aestronglyMeasurable]
        congr 1
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        simp [Γ, hu.zero_apply]
      rw [h1, h2, ← mul_assoc, mul_inv_cancel₀ hℓ.ne', one_mul]
    rw [← hrhs_eq]
    exact integral_mono hint_lhs hint_rhs hpt_le

end SmoothApprox

/-! ### Weak* Limit, Saturation, Support, and Endpoint Marginals -/

section MainTheorems

private lemma pos_volume_Icc_inter_ball {ℓ : ℝ} (hℓ : 0 < ℓ) {t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc (0 : ℝ) ℓ) {δ : ℝ} (hδ : 0 < δ) :
    0 < volume (Icc (0 : ℝ) ℓ ∩ Metric.ball t₀ δ) := by
  let a : ℝ := max 0 (t₀ - δ)
  let b : ℝ := min ℓ (t₀ + δ)
  have hab : a < b := by
    simp only [a, b, lt_min_iff, max_lt_iff]
    exact ⟨⟨hℓ, by linarith [ht₀.2]⟩, ⟨by linarith [ht₀.1], by linarith⟩⟩
  have hsub : Ioo a b ⊆ Icc (0 : ℝ) ℓ ∩ Metric.ball t₀ δ := fun s hs ↦ by
    refine ⟨⟨(le_max_left _ _).trans hs.1.le, hs.2.le.trans (min_le_left _ _)⟩, ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [(le_max_right 0 (t₀ - δ)).trans_lt hs.1],
      by linarith [hs.2.trans_le (min_le_right ℓ (t₀ + δ))]⟩
  have hpos : 0 < volume (Ioo a b) := by
    rw [Real.volume_Ioo, ENNReal.ofReal_pos]
    exact sub_pos.mpr hab
  exact lt_of_lt_of_le hpos (measure_mono hsub)

private lemma ae_norm_deriv_eq_one_of_curveLength_eq {n : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ)
    {γ : CurveSpace n ℓ} (hlen : curveLength hℓ γ = ℓ) :
    ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) ℓ)), ‖deriv (curveExt hℓ γ) t‖ = 1 := by
  let μ₀ : Measure ℝ := volume.restrict (Icc (0 : ℝ) ℓ)
  have hint_norm : Integrable (fun t ↦ ‖deriv (curveExt hℓ γ) t‖) μ₀ :=
    Integrable.of_bound ((aestronglyMeasurable_deriv _ _).norm.restrict) 1
      (Eventually.of_forall fun t ↦ by
        rw [Real.norm_eq_abs, abs_norm]
        simpa using norm_deriv_le_of_lipschitz (curveExt_lipschitzWith hℓ γ))
  have hint_diff : Integrable (fun t ↦ (1 : ℝ) - ‖deriv (curveExt hℓ γ) t‖) μ₀ :=
    (integrable_const (1 : ℝ)).sub hint_norm
  have hnonneg : 0 ≤ᵐ[μ₀] fun t ↦ (1 : ℝ) - ‖deriv (curveExt hℓ γ) t‖ :=
    Eventually.of_forall fun t ↦ sub_nonneg.mpr (by
      simpa using norm_deriv_le_of_lipschitz (curveExt_lipschitzWith hℓ γ))
  have hint_zero : ∫ t, ((1 : ℝ) - ‖deriv (curveExt hℓ γ) t‖) ∂μ₀ = 0 := by
    rw [integral_sub (integrable_const _) hint_norm, integral_const, smul_eq_mul, mul_one,
      measureReal_def, show μ₀ univ = ENNReal.ofReal ℓ by
        simp [μ₀, Real.volume_Icc],
      ENNReal.toReal_ofReal hℓ.le, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hℓ.le, ← curveLength_def, hlen, sub_self]
  have hae := (integral_eq_zero_iff_of_nonneg_ae hnonneg hint_diff).mp hint_zero
  refine hae.mono fun t ht ↦ ?_
  change 1 - ‖deriv (curveExt hℓ γ) t‖ = 0 at ht
  linarith

private lemma curveCharge_variation_le_ofReal_length {n : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ)
    (γ : CurveSpace n ℓ) (A : Set (EuclideanSpace ℝ (Fin n))) :
    (curveCharge hℓ γ).variation A ≤ ENNReal.ofReal ℓ := by
  calc (curveCharge hℓ γ).variation A
    _ ≤ (curveCharge hℓ γ).variation univ := measure_mono (subset_univ _)
    _ = ENNReal.ofReal (totalVar (curveCharge hℓ γ)) := by
        rw [totalVar_def, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    _ ≤ ENNReal.ofReal (curveLength hℓ γ) :=
        ENNReal.ofReal_le_ofReal (totalVar_curveCharge_le_curveLength hℓ γ)
    _ ≤ ENNReal.ofReal ℓ := ENNReal.ofReal_le_ofReal (curveLength_le hℓ γ)

private lemma variationMeasure_of_curves {n : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ)
    (ν : Measure (CurveSpace n ℓ)) [IsFiniteMeasure ν] :
    ∃ ρ : Measure (EuclideanSpace ℝ (Fin n)), IsFiniteMeasure ρ ∧
      ∀ A : Set (EuclideanSpace ℝ (Fin n)), MeasurableSet A →
        ρ A = ∫⁻ γ, (curveCharge hℓ γ).variation A ∂ν := by
  let m : (A : Set (EuclideanSpace ℝ (Fin n))) → MeasurableSet A → ℝ≥0∞ :=
    fun A _ ↦ ∫⁻ γ, (curveCharge hℓ γ).variation A ∂ν
  have hm0 : m ∅ MeasurableSet.empty = 0 := by simp [m]
  have hm_union : ∀ (f : ℕ → Set (EuclideanSpace ℝ (Fin n)))
      (hf : ∀ i, MeasurableSet (f i)), Pairwise (Disjoint on f) →
      m (⋃ i, f i) (MeasurableSet.iUnion hf) = ∑' i, m (f i) (hf i) := by
    intro f hf hd
    simp only [m]
    have hpt : ∀ γ : CurveSpace n ℓ,
        (curveCharge hℓ γ).variation (⋃ i, f i) = ∑' i, (curveCharge hℓ γ).variation (f i) :=
      fun γ ↦ measure_iUnion hd hf
    simp_rw [hpt]
    exact lintegral_tsum fun i ↦ (measurable_curveCharge_variation hℓ (hf i)).aemeasurable
  let ρ := Measure.ofMeasurable m hm0 hm_union
  have hρ_apply : ∀ A : Set (EuclideanSpace ℝ (Fin n)), MeasurableSet A →
      ρ A = ∫⁻ γ, (curveCharge hℓ γ).variation A ∂ν := fun A hA ↦
    Measure.ofMeasurable_apply A hA
  have hρ_fin : IsFiniteMeasure ρ := by
    refine ⟨?_⟩
    rw [hρ_apply univ MeasurableSet.univ]
    calc ∫⁻ γ, (curveCharge hℓ γ).variation univ ∂ν
      _ ≤ ∫⁻ _γ, ENNReal.ofReal ℓ ∂ν :=
          lintegral_mono fun γ ↦ curveCharge_variation_le_ofReal_length hℓ γ univ
      _ = ENNReal.ofReal ℓ * ν univ := by simp
      _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top ν univ)
  exact ⟨ρ, hρ_fin, hρ_apply⟩

private lemma weakStar_limit_decomp {n : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ) {μ : Charge n} (hμ : μ ≠ 0)
    (hdiv : IsDivFree μ) :
    ∃ ν : Measure (CurveSpace n ℓ),
      IsFiniteMeasure ν ∧
      ν univ ≤ ENNReal.ofReal (totalVar μ / ℓ) ∧
      IsCurveDecomp hℓ μ ν ∧
      (∀ φ : 𝓓(RnOpen n, EuclideanSpace ℝ (Fin n)), (∀ x, ‖φ x‖ ≤ 1) →
        chargeTestPair μ φ ≤ ℓ * ∫ γ, ‖φ (γ.1 ⟨0, left_mem_Icc.mpr hℓ.le⟩)‖ ∂ν) := by
  let ε : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have hε_pos : ∀ k, 0 < ε k := fun k ↦ by dsimp only [ε]; positivity
  have hε_tend : Tendsto ε atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      tendsto_one_div_add_atTop_nhds_zero_nat (Eventually.of_forall hε_pos)
  have hseq : ∀ k : ℕ, ∃ ν : Measure (CurveSpace n ℓ),
      IsFiniteMeasure ν ∧
      ν univ = ENNReal.ofReal (totalVar μ / ℓ) ∧
      (∀ φ : 𝓓(RnOpen n, EuclideanSpace ℝ (Fin n)),
        ∫ γ, chargeTestPair (curveCharge hℓ γ) φ ∂ν =
          ∫ x, ⟪smoothChargeDensity μ (ε k) x, φ x⟫_ℝ) ∧
      (∀ φ : 𝓓(RnOpen n, EuclideanSpace ℝ (Fin n)), (∀ x, ‖φ x‖ ≤ 1) →
        ∫ x, ⟪smoothChargeDensity μ (ε k) x, φ x⟫_ℝ ≤
          ℓ * ∫ γ, ‖φ (γ.1 ⟨0, left_mem_Icc.mpr hℓ.le⟩)‖ ∂ν) :=
    fun k ↦ smoothApprox_decomp hℓ hμ hdiv (hε_pos k)
  choose νk hνk_fin hνk_univ hνk_pair hνk_eval using hseq
  let ι := compactCurveEmbedToCompact (n := n) hℓ
  let σ : ℕ → Measure (CompactCurveSpace n hℓ) := fun k ↦ (νk k).map ι
  let C : ℝ≥0 := ⟨totalVar μ / ℓ, div_nonneg (totalVar_nonneg μ) hℓ.le⟩
  have hσ_mass : ∀ k, σ k univ ≤ (C : ENNReal) := fun k ↦ by
    rw [Measure.map_apply (compactCurveEmbedToCompact_continuous hℓ).measurable MeasurableSet.univ,
      preimage_univ, hνk_univ k,
      ENNReal.ofReal_eq_coe_nnreal (div_nonneg (totalVar_nonneg μ) hℓ.le)]
    exact le_rfl
  obtain ⟨ν₀, τ, hν₀_fin, hτ_mono, hν₀_mass, hweak⟩ :=
    TauCeti.finite_measure_subseq_limit σ C hσ_mass IsTightMeasureSet.of_compactSpace
  let hι_emb := measurableEmbedding_compactCurveEmbedToCompact (n := n) hℓ
  let ν : Measure (CurveSpace n ℓ) := ν₀.comap ι
  have hν_univ : ν univ ≤ ENNReal.ofReal (totalVar μ / ℓ) := by
    rw [hι_emb.comap_apply ν₀ univ, image_univ]
    refine (measure_mono (subset_univ _)).trans (hν₀_mass.trans ?_)
    rw [ENNReal.ofReal_eq_coe_nnreal (div_nonneg (totalVar_nonneg μ) hℓ.le)]
    exact le_rfl
  have hν_fin : IsFiniteMeasure ν :=
    ⟨lt_of_le_of_lt hν_univ ENNReal.ofReal_lt_top⟩
  have hcomap_int : ∀ (f : CompactCurveSpace n hℓ → ℝ), Continuous f →
      (∀ u : CompactCurveSpace n hℓ, (∀ t, u.1 t = inftySpherePt n) → f u = 0) →
      ∫ u, f u ∂ν₀ = ∫ γ, f (ι γ) ∂ν := by
    intro f hf_cont hf_inf
    have hmap_eq : ν.map ι = ν₀.restrict (Set.range ι) := by
      ext A hA
      rw [Measure.map_apply hι_emb.measurable hA,
        Measure.restrict_apply hA, hι_emb.comap_apply ν₀ (ι ⁻¹' A),
        Set.image_preimage_eq_inter_range]
    have hint_map : ∫ γ, f (ι γ) ∂ν = ∫ u, f u ∂(ν.map ι) :=
      (integral_map hι_emb.measurable.aemeasurable hf_cont.aestronglyMeasurable).symm
    have hzero_compl : ∀ u ∉ Set.range ι, f u = 0 := fun u hu ↦ by
      rcases compactCurveSpace_eq_range_or_const hℓ u with ⟨γ, rfl⟩ | hconst
      · exact absurd ⟨γ, rfl⟩ hu
      · exact hf_inf u hconst
    rw [hint_map, hmap_eq]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero hzero_compl).symm
  have htend_compact : ∀ (f : CompactCurveSpace n hℓ → ℝ) (hf_cont : Continuous f),
      (∀ u : CompactCurveSpace n hℓ, (∀ t, u.1 t = inftySpherePt n) → f u = 0) →
      Tendsto (fun k ↦ ∫ γ, f (ι γ) ∂(νk (τ k))) atTop (𝓝 (∫ γ, f (ι γ) ∂ν)) := by
    intro f hf_cont hf_inf
    let g : BoundedContinuousFunction (CompactCurveSpace n hℓ) ℝ :=
      BoundedContinuousFunction.mkOfCompact ⟨f, hf_cont⟩
    have hlim := hweak g
    have hmap_k : ∀ k, ∫ u, g u ∂(σ (τ k)) = ∫ γ, f (ι γ) ∂(νk (τ k)) := fun k ↦ by
      dsimp only [g, σ]
      exact integral_map hι_emb.measurable.aemeasurable hf_cont.aestronglyMeasurable
    simp_rw [hmap_k] at hlim
    change Tendsto (fun k ↦ ∫ γ, f (ι γ) ∂(νk (τ k))) atTop (𝓝 (∫ u, f u ∂ν₀)) at hlim
    rwa [hcomap_int f hf_cont hf_inf] at hlim
  refine ⟨ν, hν_fin, hν_univ, (isCurveDecomp_iff hℓ μ ν).mpr ⟨hν_fin, ?_⟩, ?_⟩
  · intro φ
    have h1 : Tendsto (fun k ↦ ∫ γ, chargeTestPair (curveCharge hℓ γ) φ ∂(νk (τ k))) atTop
        (𝓝 (∫ γ, chargeTestPair (curveCharge hℓ γ) φ ∂ν)) := by
      have hsub := htend_compact (compactCurvePair hℓ φ) (continuous_compactCurvePair hℓ φ)
        (fun u hu ↦ compactCurvePair_of_forall_eq_infty hℓ φ hu)
      simpa only [ι, compactCurvePair_embed] using hsub
    have h2 : Tendsto (fun k ↦ ∫ x, ⟪smoothChargeDensity μ (ε (τ k)) x, φ x⟫_ℝ) atTop
        (𝓝 (chargeTestPair μ φ)) := by
      rw [chargeTestPair_def]
      exact (tendsto_integral_inner_smoothChargeDensity μ φ.continuous
        (isBounded_testFunction φ)).comp (hε_tend.comp hτ_mono.tendsto_atTop)
    have h1' : Tendsto (fun k ↦ ∫ x, ⟪smoothChargeDensity μ (ε (τ k)) x, φ x⟫_ℝ) atTop
        (𝓝 (∫ γ, chargeTestPair (curveCharge hℓ γ) φ ∂ν)) :=
      h1.congr fun k ↦ hνk_pair (τ k) φ
    exact (tendsto_nhds_unique h1' h2).symm
  · intro φ hφ_norm
    have h1 : Tendsto (fun k ↦ ∫ x, ⟪smoothChargeDensity μ (ε (τ k)) x, φ x⟫_ℝ) atTop
        (𝓝 (chargeTestPair μ φ)) := by
      rw [chargeTestPair_def]
      exact (tendsto_integral_inner_smoothChargeDensity μ φ.continuous
        (isBounded_testFunction φ)).comp (hε_tend.comp hτ_mono.tendsto_atTop)
    have h2 : Tendsto (fun k ↦ ℓ * ∫ γ, ‖φ (γ.1 ⟨0, left_mem_Icc.mpr hℓ.le⟩)‖ ∂(νk (τ k)))
        atTop (𝓝 (ℓ * ∫ γ, ‖φ (γ.1 ⟨0, left_mem_Icc.mpr hℓ.le⟩)‖ ∂ν)) := by
      have hsub := htend_compact (compactEval0Norm hℓ φ) (continuous_compactEval0Norm hℓ φ)
        (fun u hu ↦ compactEval0Norm_of_forall_eq_infty hℓ φ hu)
      simp only [ι, compactEval0Norm_embed] at hsub
      exact tendsto_const_nhds.mul hsub
    exact le_of_tendsto_of_tendsto' h1 h2 fun k ↦ hνk_eval (τ k) φ hφ_norm

private lemma open_variation_le_of_isCurveDecomp {n : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ)
    {μ : Charge n} {ν : Measure (CurveSpace n ℓ)} (hdec : IsCurveDecomp hℓ μ ν)
    (ρ : Measure (EuclideanSpace ℝ (Fin n))) [IsFiniteMeasure ρ]
    (hρ : ∀ A : Set (EuclideanSpace ℝ (Fin n)), MeasurableSet A →
      ρ A = ∫⁻ γ, (curveCharge hℓ γ).variation A ∂ν)
    {E : Set (EuclideanSpace ℝ (Fin n))} (hE : IsOpen E) :
    μ.variation E ≤ ρ E := by
  have : IsFiniteMeasure ν := ((isCurveDecomp_iff hℓ μ ν).mp hdec).1
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ.variation E),
    ← ENNReal.ofReal_toReal (measure_ne_top ρ E)]
  refine ENNReal.ofReal_le_ofReal ?_
  change μ.variation.real E ≤ ρ.real E
  rw [variation_real_open_eq_sSup μ hE]
  refine csSup_le ⟨0, 0, by simp, fun _ ↦ by simp, chargeTestPair_zero_right μ⟩ ?_
  rintro r ⟨φ, hφ_supp, hφ_norm, rfl⟩
  rw [((isCurveDecomp_iff hℓ μ ν).mp hdec).2 φ]
  have hvar_int : Integrable (fun γ : CurveSpace n ℓ ↦ (curveCharge hℓ γ).variation.real E) ν :=
    integrable_of_bounded_finite ν
      (measurable_curveCharge_variation_real hℓ hE.measurableSet) ℓ fun γ ↦ by
        rw [abs_of_nonneg measureReal_nonneg]
        calc (curveCharge hℓ γ).variation.real E
          _ ≤ (curveCharge hℓ γ).variation.real univ := measureReal_mono (subset_univ _)
          _ = totalVar (curveCharge hℓ γ) := (totalVar_def _).symm
          _ ≤ curveLength hℓ γ := totalVar_curveCharge_le_curveLength hℓ γ
          _ ≤ ℓ := curveLength_le hℓ γ
  have hpair_int : Integrable (fun γ : CurveSpace n ℓ ↦
      chargeTestPair (curveCharge hℓ γ) φ) ν := by
    have hbd := isBounded_testFunction φ
    obtain ⟨C, hC⟩ := φ.continuous.bounded_above_of_compact_support φ.hasCompactSupport
    exact integrable_of_bounded_finite ν
      (by simpa only [chargeTestPair_def] using
        measurable_curveCharge_pair hℓ φ.continuous.measurable hbd)
      (ℓ * max C 0) fun γ ↦ by
        rw [chargeTestPair_def]
        exact abs_chargePair_curveCharge_le hℓ γ φ.continuous.measurable hC
  have hpt : ∀ γ : CurveSpace n ℓ,
      chargeTestPair (curveCharge hℓ γ) φ ≤ (curveCharge hℓ γ).variation.real E := fun γ ↦ by
    have hnorm_le : ∀ x, ‖φ x‖ ≤ E.indicator (fun _ ↦ (1 : ℝ)) x := fun x ↦ by
      by_cases hx : x ∈ E
      · simp [hx, hφ_norm x]
      · simp [hx, image_eq_zero_of_notMem_tsupport fun hmem ↦ hx (hφ_supp hmem)]
    calc chargeTestPair (curveCharge hℓ γ) φ
      _ = chargePair (curveCharge hℓ γ) φ := chargeTestPair_def _ _
      _ ≤ |chargePair (curveCharge hℓ γ) φ| := le_abs_self _
      _ ≤ ∫ x, ‖φ x‖ ∂(curveCharge hℓ γ).variation :=
        abs_chargePair_le (curveCharge hℓ γ) φ.continuous.measurable (isBounded_testFunction φ)
      _ ≤ ∫ x, E.indicator (fun _ ↦ (1 : ℝ)) x ∂(curveCharge hℓ γ).variation :=
        integral_mono (integrable_of_bounded_finite _ φ.continuous.measurable.norm 1 fun x ↦ by
            simpa using hφ_norm x)
          ((integrableOn_const (measure_ne_top _ E)).integrable_indicator hE.measurableSet)
          hnorm_le
      _ = (curveCharge hℓ γ).variation.real E := by
          rw [integral_indicator hE.measurableSet]; simp [smul_eq_mul]
  have hρ_eq : ∫ γ, (curveCharge hℓ γ).variation.real E ∂ν = ρ.real E := by
    have hofReal : ENNReal.ofReal (∫ γ, (curveCharge hℓ γ).variation.real E ∂ν) =
        ∫⁻ γ, (curveCharge hℓ γ).variation E ∂ν := by
      rw [ofReal_integral_eq_lintegral_ofReal hvar_int
        (Eventually.of_forall fun _ ↦ measureReal_nonneg)]
      refine lintegral_congr_ae (Eventually.of_forall fun γ ↦ ?_)
      simp [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ E)]
    rw [measureReal_def, hρ E hE.measurableSet, ← hofReal,
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ measureReal_nonneg)]
  rw [← hρ_eq]
  exact integral_mono hpair_int hvar_int hpt

/-- Joint Smirnov decomposition (`\label{ThA}`, Theorem 2.1) and endpoint-marginal identity
(`\label{ThA2}`, Proposition 4.2) for a divergence-free $n$-dimensional charge $\mu$: for every
$\ell > 0$, there exists a finite positive Borel measure $\nu$ on $K_\ell$ of mass
$\nu(K_\ell) = \mathrm{var}(\mu)/\ell$ such that $\mu = \int_{K_\ell} [\gamma]\,d\nu(\gamma)$,
$\lvert\!\lvert\mu\rvert\!\rvert =
\int_{K_\ell} \lvert\!\lvert[\gamma]\rvert\!\rvert\,d\nu(\gamma)$,
$\nu$-almost every $\gamma \in K_\ell$ takes values in
$\mathrm{supp}(\lvert\!\lvert\mu\rvert\!\rvert)$
and satisfies $\mathrm{var}([\gamma]) = L(\gamma) = \ell$, and
$\lvert\!\lvert\mu\rvert\!\rvert = \ell \, (e_0)_{\#}\nu = \ell \, (e_\ell)_{\#}\nu$. -/
theorem exists_smirnov_decomp_and_endpoints_of_isDivFree {n : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ)
    {μ : Charge n} (hdiv : IsDivFree μ) :
    ∃ ν : Measure (CurveSpace n ℓ),
      IsFiniteMeasure ν ∧
      IsCurveDecomp hℓ μ ν ∧
      IsVariationDecomp hℓ μ ν ∧
      ν univ = ENNReal.ofReal (totalVar μ / ℓ) ∧
      (∀ᵐ γ ∂ν, (∀ t : Icc (0 : ℝ) ℓ, γ.1 t ∈ μ.variation.support) ∧
        totalVar (curveCharge hℓ γ) = curveLength hℓ γ ∧ curveLength hℓ γ = ℓ) ∧
      ENNReal.ofReal ℓ • ν.map (fun γ ↦ γ.1 ⟨0, left_mem_Icc.mpr hℓ.le⟩) = μ.variation ∧
      ENNReal.ofReal ℓ • ν.map (fun γ ↦ γ.1 ⟨ℓ, right_mem_Icc.mpr hℓ.le⟩) = μ.variation := by
  by_cases hμ : μ = 0
  · subst hμ
    refine ⟨0, inferInstance, (isCurveDecomp_iff hℓ 0 0).mpr ⟨inferInstance, fun φ ↦ by simp⟩,
      (isVariationDecomp_iff hℓ 0 0).mpr fun E _ ↦ by simp, by simp, by simp, by simp, by simp⟩
  · obtain ⟨ν, hν_fin, hν_univ_le, hdec, heval_bound⟩ := weakStar_limit_decomp hℓ hμ hdiv
    obtain ⟨ρ, hρ_fin, hρ_eq⟩ := variationMeasure_of_curves hℓ ν
    have hopen_le : ∀ E : Set (EuclideanSpace ℝ (Fin n)), IsOpen E → μ.variation E ≤ ρ E :=
      fun E hE ↦ open_variation_le_of_isCurveDecomp hℓ hdec ρ hρ_eq hE
    have hchain_univ : μ.variation univ = ρ univ := by
      have h1 : μ.variation univ ≤ ρ univ := hopen_le univ isOpen_univ
      have h2 : ρ univ ≤ ENNReal.ofReal ℓ * ν univ := by
        rw [hρ_eq univ MeasurableSet.univ]
        calc ∫⁻ γ, (curveCharge hℓ γ).variation univ ∂ν
          _ ≤ ∫⁻ _γ, ENNReal.ofReal ℓ ∂ν :=
              lintegral_mono fun γ ↦ curveCharge_variation_le_ofReal_length hℓ γ univ
          _ = ENNReal.ofReal ℓ * ν univ := by simp
      have h3 : ENNReal.ofReal ℓ * ν univ ≤ ENNReal.ofReal (totalVar μ) := by
        calc ENNReal.ofReal ℓ * ν univ
          _ ≤ ENNReal.ofReal ℓ * ENNReal.ofReal (totalVar μ / ℓ) := by gcongr
          _ = ENNReal.ofReal (ℓ * (totalVar μ / ℓ)) :=
              (ENNReal.ofReal_mul hℓ.le).symm
          _ = ENNReal.ofReal (totalVar μ) := by rw [mul_div_cancel₀ _ hℓ.ne']
      have h4 : ENNReal.ofReal (totalVar μ) = μ.variation univ := by
        rw [totalVar_def, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
      exact le_antisymm h1 (h2.trans (h3.trans h4.le))
    have hvar_eq : μ.variation = ρ :=
      measure_eq_of_open_le_of_univ_eq μ.variation ρ hopen_le hchain_univ
    have hvardec : IsVariationDecomp hℓ μ ν :=
      (isVariationDecomp_iff hℓ μ ν).mpr fun E hE ↦ by rw [hvar_eq, hρ_eq E hE]
    have hν_univ_eq : ν univ = ENNReal.ofReal (totalVar μ / ℓ) := by
      have hle_total : ENNReal.ofReal (totalVar μ) ≤ ENNReal.ofReal ℓ * ν univ := by
        rw [totalVar_def, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _),
          hchain_univ, hρ_eq univ MeasurableSet.univ]
        calc ∫⁻ γ, (curveCharge hℓ γ).variation univ ∂ν
          _ ≤ ∫⁻ _γ, ENNReal.ofReal ℓ ∂ν :=
              lintegral_mono fun γ ↦ curveCharge_variation_le_ofReal_length hℓ γ univ
          _ = ENNReal.ofReal ℓ * ν univ := by simp
      have hmul_eq :
          ENNReal.ofReal ℓ * ν univ = ENNReal.ofReal ℓ * ENNReal.ofReal (totalVar μ / ℓ) := by
        refine le_antisymm (by gcongr) ?_
        rwa [← ENNReal.ofReal_mul hℓ.le, mul_div_cancel₀ _ hℓ.ne']
      have hℓ_ne0 : ENNReal.ofReal ℓ ≠ 0 := by simp [hℓ]
      exact (ENNReal.mul_right_inj hℓ_ne0 ENNReal.ofReal_ne_top).mp hmul_eq
    have hsat_ae : ∀ᵐ γ ∂ν,
        totalVar (curveCharge hℓ γ) = curveLength hℓ γ ∧ curveLength hℓ γ = ℓ := by
      have hvar_int : Integrable (fun γ : CurveSpace n ℓ ↦ totalVar (curveCharge hℓ γ)) ν :=
        integrable_of_bounded_finite ν
          (by
            simpa [totalVar_def] using measurable_curveCharge_variation_real hℓ MeasurableSet.univ)
          ℓ fun γ ↦ by
            rw [abs_of_nonneg (totalVar_nonneg _)]
            exact (totalVar_curveCharge_le_curveLength hℓ γ).trans (curveLength_le hℓ γ)
      have hdiff_int : Integrable (fun γ : CurveSpace n ℓ ↦ ℓ - totalVar (curveCharge hℓ γ)) ν :=
        (integrable_const ℓ).sub hvar_int
      have hdiff_nonneg : 0 ≤ᵐ[ν] fun γ : CurveSpace n ℓ ↦ ℓ - totalVar (curveCharge hℓ γ) :=
        Eventually.of_forall fun γ ↦ sub_nonneg.mpr
          ((totalVar_curveCharge_le_curveLength hℓ γ).trans (curveLength_le hℓ γ))
      have hint_var : ∫ γ, totalVar (curveCharge hℓ γ) ∂ν = totalVar μ := by
        have hofReal : ENNReal.ofReal (∫ γ, totalVar (curveCharge hℓ γ) ∂ν) =
            ∫⁻ γ, (curveCharge hℓ γ).variation univ ∂ν := by
          rw [ofReal_integral_eq_lintegral_ofReal hvar_int
              (Eventually.of_forall fun _ ↦ totalVar_nonneg _)]
          refine lintegral_congr_ae (Eventually.of_forall fun γ ↦ ?_)
          simp [totalVar_def, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ univ)]
        rw [← hρ_eq univ MeasurableSet.univ, ← hchain_univ,
          ← ENNReal.ofReal_toReal (measure_ne_top μ.variation univ), ← measureReal_def,
          ← totalVar_def] at hofReal
        have heq := congrArg ENNReal.toReal hofReal
        rwa [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ totalVar_nonneg _),
          ENNReal.toReal_ofReal (totalVar_nonneg _)] at heq
      have hint_zero : ∫ γ, (ℓ - totalVar (curveCharge hℓ γ)) ∂ν = 0 := by
        rw [integral_sub (integrable_const ℓ) hvar_int, integral_const, smul_eq_mul,
          measureReal_def, hν_univ_eq, ENNReal.toReal_ofReal (div_nonneg (totalVar_nonneg _) hℓ.le),
          div_mul_cancel₀ _ hℓ.ne', hint_var, sub_self]
      have hae_eq := (integral_eq_zero_iff_of_nonneg_ae hdiff_nonneg hdiff_int).mp hint_zero
      refine hae_eq.mono fun γ hγ ↦ ?_
      change ℓ - totalVar (curveCharge hℓ γ) = 0 at hγ
      have h1 : totalVar (curveCharge hℓ γ) ≤ curveLength hℓ γ :=
        totalVar_curveCharge_le_curveLength hℓ γ
      have h2 : curveLength hℓ γ ≤ ℓ := curveLength_le hℓ γ
      exact ⟨by linarith, by linarith⟩
    have hsupp_ae : ∀ᵐ γ ∂ν, ∀ t : Icc (0 : ℝ) ℓ, γ.1 t ∈ μ.variation.support := by
      let Scomp : Set (EuclideanSpace ℝ (Fin n)) := (μ.variation.support)ᶜ
      have hScomp_open : IsOpen Scomp := Measure.isClosed_support.isOpen_compl
      have hScomp_zero : μ.variation Scomp = 0 := Measure.measure_compl_support
      have hint_null : ∫⁻ γ, (curveCharge hℓ γ).variation Scomp ∂ν = 0 := by
        rw [← (isVariationDecomp_iff hℓ μ ν).mp hvardec Scomp hScomp_open.measurableSet,
          hScomp_zero]
      have hae_var0 : ∀ᵐ γ ∂ν, (curveCharge hℓ γ).variation Scomp = 0 :=
        (lintegral_eq_zero_iff
          (measurable_curveCharge_variation hℓ hScomp_open.measurableSet)).mp hint_null
      filter_upwards [hsat_ae, hae_var0] with γ ⟨heom, hlen⟩ hvar0
      have hlen_pre : volume (Icc (0 : ℝ) ℓ ∩ curveExt hℓ γ ⁻¹' Scomp) = 0 := by
        have hvar_eq_len := (totalVar_curveCharge_eq_curveLength_iff hℓ γ).mp heom
          Scomp hScomp_open.measurableSet
        rw [hvar0] at hvar_eq_len
        have hae_d := ae_norm_deriv_eq_one_of_curveLength_eq hℓ hlen
        have hcongr : (∫⁻ t in Icc (0 : ℝ) ℓ ∩ curveExt hℓ γ ⁻¹' Scomp,
              ‖deriv (curveExt hℓ γ) t‖ₑ) =
            ∫⁻ _t in Icc (0 : ℝ) ℓ ∩ curveExt hℓ γ ⁻¹' Scomp, (1 : ℝ≥0∞) := by
          refine lintegral_congr_ae ?_
          have hae' : ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) ℓ ∩ curveExt hℓ γ ⁻¹' Scomp)),
              ‖deriv (curveExt hℓ γ) t‖ = 1 :=
            ae_restrict_of_ae_restrict_of_subset inter_subset_left hae_d
          exact hae'.mono fun t ht ↦ by dsimp only; rw [← ofReal_norm, ht, ENNReal.ofReal_one]
        rw [← setLIntegral_one (Icc (0 : ℝ) ℓ ∩ curveExt hℓ γ ⁻¹' Scomp), ← hcongr,
          ← hvar_eq_len]
      intro t
      by_contra ht_notin
      have ht_in : γ.1 t ∈ Scomp := ht_notin
      have hcont_t : ContinuousAt (fun s : ℝ ↦ curveExt hℓ γ s) t.1 :=
        (curveExt_lipschitzWith hℓ γ).continuous.continuousAt
      have hev_nhds : ∀ᶠ s in 𝓝 t.1, curveExt hℓ γ s ∈ Scomp :=
        hcont_t.preimage_mem_nhds (hScomp_open.mem_nhds (by simpa using ht_in))
      obtain ⟨δ, hδ, hδ_sub⟩ := Metric.eventually_nhds_iff.mp hev_nhds
      have hsub : Icc (0 : ℝ) ℓ ∩ Metric.ball t.1 δ ⊆ Icc (0 : ℝ) ℓ ∩ curveExt hℓ γ ⁻¹' Scomp :=
        fun s ⟨hs1, hs2⟩ ↦ ⟨hs1, hδ_sub (by simpa [Metric.mem_ball] using hs2)⟩
      have hpos := pos_volume_Icc_inter_ball hℓ t.2 hδ
      exact absurd (le_antisymm ((measure_mono hsub).trans hlen_pre.le) bot_le) hpos.ne'
    let eval₀ : CurveSpace n ℓ → EuclideanSpace ℝ (Fin n) :=
      fun γ ↦ γ.1 ⟨0, left_mem_Icc.mpr hℓ.le⟩
    let evalℓ : CurveSpace n ℓ → EuclideanSpace ℝ (Fin n) :=
      fun γ ↦ γ.1 ⟨ℓ, right_mem_Icc.mpr hℓ.le⟩
    have heval₀_meas : Measurable eval₀ := measurable_eval_curve ⟨0, left_mem_Icc.mpr hℓ.le⟩
    have hevalℓ_meas : Measurable evalℓ := measurable_eval_curve ⟨ℓ, right_mem_Icc.mpr hℓ.le⟩
    let m₀ : Measure (EuclideanSpace ℝ (Fin n)) := ENNReal.ofReal ℓ • ν.map eval₀
    have hm₀_fin : IsFiniteMeasure m₀ := ⟨by
      simp only [m₀, smul_apply, smul_eq_mul, Measure.map_apply heval₀_meas MeasurableSet.univ,
        preimage_univ, hν_univ_eq]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top⟩
    have hm₀_univ : m₀ univ = μ.variation univ := by
      simp only [m₀, smul_apply, smul_eq_mul, Measure.map_apply heval₀_meas MeasurableSet.univ,
        preimage_univ, hν_univ_eq, ← ENNReal.ofReal_mul hℓ.le, mul_div_cancel₀ _ hℓ.ne',
        totalVar_def, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    have hμ_le_m₀ : ∀ E : Set (EuclideanSpace ℝ (Fin n)), IsOpen E → μ.variation E ≤ m₀ E := by
      intro E hE
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ.variation E),
        ← ENNReal.ofReal_toReal (measure_ne_top m₀ E)]
      refine ENNReal.ofReal_le_ofReal ?_
      change μ.variation.real E ≤ m₀.real E
      rw [variation_real_open_eq_sSup μ hE]
      refine csSup_le ⟨0, 0, by simp, fun _ ↦ by simp, chargeTestPair_zero_right μ⟩ ?_
      rintro r ⟨φ, hφ_supp, hφ_norm, rfl⟩
      refine (heval_bound φ hφ_norm).trans ?_
      have hnorm_le : ∀ γ : CurveSpace n ℓ,
          ‖φ (eval₀ γ)‖ ≤ E.indicator (fun _ ↦ (1 : ℝ)) (eval₀ γ) := fun γ ↦ by
        by_cases hx : eval₀ γ ∈ E
        · simp [hx, hφ_norm (eval₀ γ)]
        · simp [hx, image_eq_zero_of_notMem_tsupport fun hmem ↦ hx (hφ_supp hmem)]
      have hint_norm : Integrable (fun γ : CurveSpace n ℓ ↦ ‖φ (eval₀ γ)‖) ν :=
        integrable_of_bounded_finite ν
          (φ.continuous.norm.comp (continuous_eval_curve ⟨0, left_mem_Icc.mpr hℓ.le⟩)).measurable
          1 fun γ ↦ by simpa using hφ_norm (eval₀ γ)
      have hint_ind : Integrable (fun γ : CurveSpace n ℓ ↦
          E.indicator (fun _ ↦ (1 : ℝ)) (eval₀ γ)) ν :=
        integrable_of_bounded_finite ν
          ((measurable_const.indicator hE.measurableSet).comp heval₀_meas) 1
          fun γ ↦ by by_cases hx : eval₀ γ ∈ E <;> simp [hx]
      calc ℓ * ∫ γ, ‖φ (eval₀ γ)‖ ∂ν
        _ ≤ ℓ * ∫ γ, E.indicator (fun _ ↦ (1 : ℝ)) (eval₀ γ) ∂ν :=
            mul_le_mul_of_nonneg_left (integral_mono hint_norm hint_ind hnorm_le) hℓ.le
        _ = ℓ * (ν.map eval₀).real E := by
            rw [← integral_map heval₀_meas.aemeasurable
                ((measurable_const.indicator hE.measurableSet).aestronglyMeasurable),
              integral_indicator hE.measurableSet]
            simp [smul_eq_mul]
        _ = m₀.real E := by
            simp [m₀, measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_ofReal hℓ.le]
    have hm₀_eq : m₀ = μ.variation :=
      (measure_eq_of_open_le_of_univ_eq μ.variation m₀ hμ_le_m₀ hm₀_univ.symm).symm
    have hmap_eq : ν.map evalℓ = ν.map eval₀ := by
      refine measure_eq_of_integral_testFunction_eq (ν.map evalℓ) (ν.map eval₀) fun ψ ↦ ?_
      rw [integral_map hevalℓ_meas.aemeasurable ψ.continuous.aestronglyMeasurable,
        integral_map heval₀_meas.aemeasurable ψ.continuous.aestronglyMeasurable]
      have hgrad_cont : Continuous (euclidGradient ψ) := by
        have heq : euclidGradient ψ = WithLp.toLp 2 ∘ fun x j ↦
            fderiv ℝ (ψ : EuclideanSpace ℝ (Fin n) → ℝ) x (EuclideanSpace.single j (1 : ℝ)) := by
          ext x j; simp
        rw [heq]
        exact (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin n ↦ ℝ)).comp
          (continuous_pi fun j ↦
            (ψ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const)
      have hgrad_supp : HasCompactSupport (euclidGradient ψ) := by
        refine ψ.hasCompactSupport.mono' fun x hx ↦ ?_
        by_contra hxψ
        exact hx (by
          ext j; simp only [euclidGradient_apply, PiLp.zero_apply]
          rw [(notMem_tsupport_iff_eventuallyEq.mp hxψ).fderiv_eq]; simp)
      obtain ⟨Cgrad, hCgrad⟩ := hgrad_cont.bounded_above_of_compact_support hgrad_supp
      have hzero : ∫ γ, chargePair (curveCharge hℓ γ) (euclidGradient ψ) ∂ν = 0 := by
        rw [← hdec.chargePair_eq_integral hgrad_cont.measurable (isBounded_of_norm_le Cgrad hCgrad),
          (isDivFree_iff μ).mp hdiv ψ]
      have hsub_int : ∫ γ, (ψ (evalℓ γ) - ψ (eval₀ γ)) ∂ν = 0 := by
        simpa [evalℓ, eval₀, curveCharge_grad_pair hℓ _ ψ] using hzero
      obtain ⟨Cψ, hCψ⟩ := ψ.continuous.bounded_above_of_compact_support ψ.hasCompactSupport
      have hintℓ : Integrable (fun γ : CurveSpace n ℓ ↦ ψ (evalℓ γ)) ν :=
        integrable_of_bounded_finite ν (ψ.continuous.measurable.comp hevalℓ_meas)
          Cψ fun γ ↦ hCψ _
      have hint₀ : Integrable (fun γ : CurveSpace n ℓ ↦ ψ (eval₀ γ)) ν :=
        integrable_of_bounded_finite ν (ψ.continuous.measurable.comp heval₀_meas)
          Cψ fun γ ↦ hCψ _
      rw [integral_sub hintℓ hint₀, sub_eq_zero] at hsub_int
      exact hsub_int
    refine ⟨ν, hν_fin, hdec, hvardec, hν_univ_eq, ?_, hm₀_eq, by rw [hmap_eq]; exact hm₀_eq⟩
    filter_upwards [hsupp_ae, hsat_ae] with γ hsupp hsat
    exact ⟨hsupp, hsat⟩

/-- **Theorem 2.1** (`\label{ThA}` of `arXiv:2405.13406`): For every $\ell > 0$ and every
$n$-dimensional divergence-free charge $\mu$, there exists a finite positive Borel measure $\nu$
on $K_\ell$ such that $\mu = \int_{K_\ell} [\gamma]\,d\nu(\gamma)$,
$\lvert\!\lvert\mu\rvert\!\rvert =
\int_{K_\ell} \lvert\!\lvert[\gamma]\rvert\!\rvert\,d\nu(\gamma)$, and $\nu$-almost every
$\gamma \in K_\ell$ takes values in $\mathrm{supp}(\lvert\!\lvert\mu\rvert\!\rvert)$ and satisfies
$\mathrm{var}([\gamma]) = L(\gamma) = \ell$. -/
theorem exists_smirnov_decomp_of_isDivFree {n : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ)
    {μ : Charge n} (hdiv : IsDivFree μ) :
    ∃ ν : Measure (CurveSpace n ℓ),
      IsFiniteMeasure ν ∧
      IsCurveDecomp hℓ μ ν ∧
      IsVariationDecomp hℓ μ ν ∧
      (∀ᵐ γ ∂ν, (∀ t : Icc (0 : ℝ) ℓ, γ.1 t ∈ μ.variation.support) ∧
        totalVar (curveCharge hℓ γ) = curveLength hℓ γ ∧ curveLength hℓ γ = ℓ) := by
  obtain ⟨ν, hν_fin, hdec, hvardec, _, hae, _, _⟩ :=
    exists_smirnov_decomp_and_endpoints_of_isDivFree hℓ hdiv
  exact ⟨ν, hν_fin, hdec, hvardec, hae⟩

end MainTheorems

end Papers.arxiv_2405_13406
