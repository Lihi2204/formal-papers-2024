module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cong Hoang, Kabe Moen, Carlos Pérez, "A new
   look at subrepresentation formulas", arXiv:2406.13772 (v1), https://arxiv.org/abs/2406.13772.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_13772.FractionalPoincareLorentz
public import Papers.arxiv_2406_13772.Subrepresentation

import PaperLib.MeasureTheory.Function.CalderonNormability
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Fractional Subrepresentation Formulas for Maximal Rough Singular Integrals

This module establishes the unweighted Riesz-potential and Muckenhoupt $A_1$-weighted fractional
subrepresentation formulas for maximal rough singular integral operators $T^\star_\Omega$, together
with a concrete joint non-vacuity witness on $\mathbb{R}^2$, from Cong Hoang, Kabe Moen, and
Carlos Pérez, *"A new look at subrepresentation formulas"*, `arXiv:2406.13772v1`, in Lean with
standard axioms:

1. **Shared dyadic-sum fractional bridge for $T^\star_\Omega f(x)$**: combines
   `eMaximalRoughSingular_le_tsum_ball`, O'Neil's Lorentz–Hölder pairing between
   $L^{n/\alpha, \infty}$ and $L^{(n/\alpha)', 1}$, polar weak-type scaling
   `eLorentzNorm_ball_average_eq_toSphere` (with $\alpha$-uniform polar prefactor), and the
   endpoint BBM Lorentz fractional Poincaré–Sobolev inequality
   `exists_normalizedELorentzNorm_ball_sub_setAverage_le_bbm`.
2. **Fractional Riesz-potential domination of $T^\star_\Omega f$**: combines the dyadic-sum bridge
   with `tsum_int_ball_lintegral_le_two_mul_annulus` to prove
   $T^\star_\Omega f(x) \le c_n (1 - \alpha) \|\Omega\|_{L^{n/\alpha, \infty}(\mathbb{S}^{n-1})}
   I_\alpha(\mathcal{D}^\alpha f)(x)$ in extended-nonnegative and real Bochner forms.
3. **Weighted $A_1$ fractional subrepresentation for $T^\star_\Omega f$**: combines the dyadic-sum
   bridge with `tsum_int_ball_lintegral_le_eFracPotentialOp` to prove
   $T^\star_\Omega f(x) \le c_n (1 - \alpha) \|\Omega\|_{L^{n/\alpha, \infty}(\mathbb{S}^{n-1})}
   [w]_{A_1} T_{w, \alpha}(\mathcal{D}^\alpha f)(x)$ with purely dimensional $c_n > 0$.
4. **Joint planar intended-domain non-vacuity witness**: constructs on $\mathbb{R}^2$ ($n = 2$) an
   odd degree-zero homogeneous rough kernel $\Omega(y) = y_0 / \|y\|$, a non-constant $A_1$ weight
   $w(x) = 1 + \|x\|^{-1}$, and a smooth radial bump $f \in C^\infty_c(\mathbb{R}^2)$ with
   $f(0) = 1$, jointly inhabiting every hypothesis of all six subrepresentation and
   Riesz-domination theorems.

## Main declarations

* `Papers.arxiv_2406_13772.exists_eMaximalRoughSingular_le_tsum_ball_nonlinearFracDeriv`
* `Papers.arxiv_2406_13772.tsum_int_ball_lintegral_le_rieszPotential`
* `exists_eMaximalRoughSingular_le_rieszPotential_nonlinearFracDeriv_of_lipschitz`,
  `exists_eMaximalRoughSingular_le_rieszPotential_nonlinearFracDeriv`,
  `exists_maximalRoughSingular_le_rieszBochner_nonlinearFracDeriv`
* `exists_eMaximalRoughSingular_le_eFracPotentialOp_nonlinearFracDeriv_of_lipschitz`,
  `exists_eMaximalRoughSingular_le_eFracPotentialOp_nonlinearFracDeriv`,
  `exists_maximalRoughSingular_le_fracPotentialOp_nonlinearFracDeriv`
* `Papers.arxiv_2406_13772.exists_planar_rough_fractional_subrepresentation_witness`

## Source correspondence

* `main.tex` (`arXiv:2406.13772v1`):
  - Shared dyadic-sum fractional bridge (lines 739–771 & 896–900):
    `exists_eMaximalRoughSingular_le_tsum_ball_nonlinearFracDeriv`.
  - Theorem 2.3 (`\label{fractional}`, lines 485–489; proof lines 773–794):
    `tsum_int_ball_lintegral_le_rieszPotential`,
    `exists_eMaximalRoughSingular_le_rieszPotential_nonlinearFracDeriv`,
    `exists_maximalRoughSingular_le_rieszBochner_nonlinearFracDeriv`.
  - Theorem 2.7 (`\label{roughfractional}`, lines 616–621; proof lines 895–910):
    `exists_eMaximalRoughSingular_le_eFracPotentialOp_nonlinearFracDeriv`,
    `exists_maximalRoughSingular_le_fracPotentialOp_nonlinearFracDeriv`.
  - Joint intended-domain non-vacuity on $\mathbb{R}^2$:
    `exists_planar_rough_fractional_subrepresentation_witness`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Bornology Filter Function MeasureTheory Metric Module Set TopologicalSpace
open scoped ENNReal Gradient NNReal Pointwise Topology

namespace Papers.arxiv_2406_13772

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-! ### 1. Shared Dyadic-Sum Fractional Bridge for $T^\star_\Omega f$ -/

section SharedDyadicBridge

private lemma nontrivial_euc_of_one_le {n : ℕ} (hn : 1 ≤ n) : Nontrivial (Euc n) :=
  (Module.finrank_pos_iff (R := ℝ) (M := Euc n)).mp (by rw [finrank_euclideanSpace_fin]; omega)

private lemma integrableOn_ball_of_integrable_toSphere {n : ℕ} (hn : 1 ≤ n)
    {Ω : Euc n → ℝ} (hΩ_hom : IsHomogeneousDegZero Ω)
    (hΩ_int : Integrable (Ω ∘ Subtype.val) volume.toSphere) {R : ℝ} (hR : 0 < R) :
    IntegrableOn Ω (Metric.ball 0 R) volume := by
  have := nontrivial_euc_of_one_le hn
  let rR : Ioi (0 : ℝ) := ⟨R, hR⟩
  let φ : Ioi (0 : ℝ) → ℝ := (Iio rR).indicator fun _ ↦ 1
  have hfin : Measure.volumeIoiPow (n - 1) (Iio rR) < ∞ := by
    rw [Measure.volumeIoiPow_apply_Iio]; exact ENNReal.ofReal_lt_top
  have hprod_int : Integrable (fun p : Metric.sphere (0 : Euc n) 1 × Ioi (0 : ℝ) ↦ Ω p.1.1 * φ p.2)
      (volume.toSphere.prod (Measure.volumeIoiPow (n - 1))) :=
    hΩ_int.mul_prod ((integrableOn_const (C := (1 : ℝ)) hfin.ne).integrable_indicator
      measurableSet_Iio)
  have hmp := volume.measurePreserving_homeomorphUnitSphereProd (E := Euc n)
  rw [finrank_euclideanSpace_fin] at hmp
  have hcomap_int : Integrable (fun y : ({(0 : Euc n)}ᶜ : Set (Euc n)) ↦
      (Metric.ball (0 : Euc n) R).indicator Ω y.1) (volume.comap Subtype.val) := by
    refine ((hmp.integrable_comp_emb (Homeomorph.measurableEmbedding _)).mpr hprod_int).congr
      (.of_forall fun y ↦ ?_)
    have hy0 : 0 < ‖y.1‖ := norm_pos_iff.mpr y.2
    simp only [φ, Function.comp_apply, homeomorphUnitSphereProd_apply_fst_coe,
      hΩ_hom ‖y.1‖⁻¹ (inv_pos.mpr hy0) y.1]
    by_cases hyR : ‖y.1‖ < R
    · have h1 : (homeomorphUnitSphereProd (Euc n) y).2 ∈ Iio rR := by
        rw [mem_Iio, ← Subtype.coe_lt_coe, homeomorphUnitSphereProd_apply_snd_coe]; exact hyR
      simp [h1, show y.1 ∈ Metric.ball (0 : Euc n) R by simpa using hyR]
    · have h1 : (homeomorphUnitSphereProd (Euc n) y).2 ∉ Iio rR := by
        rw [mem_Iio, ← Subtype.coe_lt_coe, homeomorphUnitSphereProd_apply_snd_coe]; exact hyR
      simp [h1, show y.1 ∉ Metric.ball (0 : Euc n) R by simpa using hyR]
  have huniv : Integrable (fun y : Euc n ↦ (Metric.ball (0 : Euc n) R).indicator Ω y) volume := by
    rw [← restrict_compl_singleton (μ := volume) (0 : Euc n), ← IntegrableOn,
      integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl]
    exact hcomap_int
  rwa [integrable_indicator_iff measurableSet_ball] at huniv

private lemma polar_rpow_le_max {s α : ℝ} (hs : 0 < s) {n : ℕ} (hn : 1 ≤ n)
    (hα₀ : 0 < α) (hα₁ : α < 1) :
    s ^ (-1 / ((n : ℝ) / α)) ≤ max 1 (s ^ (-1 / (n : ℝ))) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  rw [show -1 / ((n : ℝ) / α) = -(α / (n : ℝ)) by field_simp [hn_pos.ne'],
    show -1 / (n : ℝ) = -(1 / (n : ℝ)) by ring]
  rcases le_or_gt 1 s with hs1 | hs1
  · exact ((Real.rpow_le_rpow_of_exponent_le (z := (0 : ℝ)) hs1
      (neg_nonpos.mpr (div_nonneg hα₀.le hn_pos.le))).trans_eq (Real.rpow_zero s)).trans
      (le_max_left _ _)
  · refine (?_ : s ^ (-(α / (n : ℝ))) ≤ s ^ (-(1 / (n : ℝ)))).trans (le_max_right _ _)
    rw [Real.rpow_neg hs.le, Real.rpow_neg hs.le, ← Real.inv_rpow hs.le, ← Real.inv_rpow hs.le]
    exact Real.rpow_le_rpow_of_exponent_le ((one_le_inv₀ hs).mpr hs1.le)
      (div_le_div_of_nonneg_right hα₁.le hn_pos.le)

/-- **Shared dyadic-sum fractional bound for $T^\star_\Omega f(x)$.**
For $n \ge 2$, there exists a purely dimensional constant $c_n > 0$ such that for all
$0 < \alpha < 1$, every homogeneous degree-zero kernel
$\Omega \in L^{n/\alpha, \infty}(\mathbb{S}^{n-1})$ with zero average on $\mathbb{S}^{n-1}$, and
every compactly supported Lipschitz function $f : \mathbb{R}^n \to \mathbb{R}$,
$T^\star_\Omega f(x) \le c_n (1 - \alpha) \|\Omega\|_{L^{n/\alpha, \infty}(\mathbb{S}^{n-1})}
\sum_{k \in \mathbb{Z}} (2^k)^\alpha |B(x, 2^k)|^{-1} \int_{B(x, 2^k)} \mathcal{D}^\alpha f$. -/
theorem exists_eMaximalRoughSingular_le_tsum_ball_nonlinearFracDeriv {n : ℕ} (hn : 2 ≤ n) :
    ∃ c_n : ℝ, 0 < c_n ∧ ∀ (α : ℝ), 0 < α → α < 1 →
      ∀ (Ω : EuclideanSpace ℝ (Fin n) → ℝ), IsHomogeneousDegZero Ω →
        MeasureTheory.MemLorentz (Ω ∘ Subtype.val)
          (ENNReal.ofReal ((n : ℝ) / α)) ∞ volume.toSphere →
        ∫ θ, Ω θ.1 ∂volume.toSphere = 0 →
      ∀ (K : ℝ≥0) (f : EuclideanSpace ℝ (Fin n) → ℝ), LipschitzWith K f → HasCompactSupport f →
      ∀ (x : EuclideanSpace ℝ (Fin n)),
        eMaximalRoughSingular Ω f x ≤
          ENNReal.ofReal (c_n * (1 - α)) *
            MeasureTheory.eLorentzNorm (Ω ∘ Subtype.val)
              (ENNReal.ofReal ((n : ℝ) / α)) ∞ volume.toSphere *
            ∑' k : ℤ, ENNReal.ofReal (((2 : ℝ) ^ k) ^ α) / volume (Metric.ball x ((2 : ℝ) ^ k)) *
              ∫⁻ y in Metric.ball x ((2 : ℝ) ^ k), eNonlinearFracDeriv α f y ∂volume := by
  have hn1 : 1 ≤ n := by omega
  have hn_cast : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by positivity
  obtain ⟨c_bbm, hc_bbm_pos, hbbm⟩ := exists_normalizedELorentzNorm_ball_sub_setAverage_le_bbm hn
  set ω_n : ℝ := volume.real (Metric.ball (0 : Euc n) 1)
  have hω_pos : 0 < ω_n := ENNReal.toReal_pos
    (Metric.measure_ball_pos volume (0 : Euc n) zero_lt_one).ne' measure_ball_lt_top.ne
  set c_polar : ℝ := ω_n * max 1 (((n : ℝ) * ω_n) ^ (-1 / (n : ℝ)))
  have hc_polar_pos : 0 < c_polar := mul_pos hω_pos (lt_max_of_lt_left zero_lt_one)
  set c_total : ℝ := (2 : ℝ) ^ n * c_polar * c_bbm
  refine ⟨c_total, by positivity, fun α hα0 hα1 Ω hΩ_hom hΩ_mem hΩ_zero K f hf_lip hf_supp x ↦ ?_⟩
  have h1a_pos : 0 < 1 - α := sub_pos.mpr hα1
  have hna_pos : 0 < (n : ℝ) - α := by linarith
  have hp1_gt1 : 1 < (n : ℝ) / α := (one_lt_div hα0).mpr (by linarith)
  have hp1_pos : 0 < (n : ℝ) / α := zero_lt_one.trans hp1_gt1
  have hp2_pos : 0 < (n : ℝ) / ((n : ℝ) - α) := div_pos hn_pos hna_pos
  have hΩ_int := integrable_toSphere_of_memLorentz_top hp1_gt1 hΩ_mem
  set p₁ : ℝ≥0∞ := ENNReal.ofReal ((n : ℝ) / α)
  set p₂ : ℝ≥0∞ := ENNReal.ofReal ((n : ℝ) / ((n : ℝ) - α))
  have hp_conj : p₁.HolderConjugate p₂ := by
    rw [ENNReal.holderConjugate_iff, ← ENNReal.ofReal_inv_of_pos hp1_pos,
      ← ENNReal.ofReal_inv_of_pos hp2_pos,
      ← ENNReal.ofReal_add (inv_nonneg.mpr hp1_pos.le) (inv_nonneg.mpr hp2_pos.le)]
    have hsum : ((n : ℝ) / α)⁻¹ + ((n : ℝ) / ((n : ℝ) - α))⁻¹ = 1 := by
      field_simp [hn_pos.ne', hα0.ne', hna_pos.ne']; ring
    rw [hsum, ENNReal.ofReal_one]
  have hq_conj : (∞ : ℝ≥0∞).HolderConjugate 1 := by rw [ENNReal.holderConjugate_iff]; simp
  let c : ℤ → ℝ := fun k ↦ ⨍ z in Metric.ball x ((2 : ℝ) ^ k), f z ∂volume
  set L_Ω : ℝ≥0∞ := MeasureTheory.eLorentzNorm (Ω ∘ Subtype.val) p₁ ∞ volume.toSphere
  have hterm_le : ∀ k : ℤ,
      ENNReal.ofReal ((2 : ℝ) ^ (-k * (n : ℝ))) *
          (∫⁻ y in Metric.ball (0 : Euc n) ((2 : ℝ) ^ k), ‖Ω y‖ₑ * ‖f (x - y) - c k‖ₑ ∂volume) ≤
        (ENNReal.ofReal (c_polar * c_bbm * (1 - α)) * L_Ω) *
          (ENNReal.ofReal (((2 : ℝ) ^ k) ^ α) / volume (Metric.ball x ((2 : ℝ) ^ k)) *
            ∫⁻ y in Metric.ball x ((2 : ℝ) ^ k), eNonlinearFracDeriv α f y ∂volume) := fun k ↦ by
    set R : ℝ := (2 : ℝ) ^ k
    have hR : 0 < R := zpow_pos two_pos k
    set B₀ := Metric.ball (0 : Euc n) R
    set μB := (volume B₀)⁻¹ • volume.restrict B₀
    have hB₀_0 : volume B₀ ≠ 0 := (Metric.measure_ball_pos volume (0 : Euc n) hR).ne'
    have hB₀_vol : volume B₀ = ENNReal.ofReal (R ^ n * ω_n) := by
      rw [Measure.addHaar_ball_of_pos volume (0 : Euc n) hR, finrank_euclideanSpace_fin,
        ← ofReal_measureReal measure_ball_lt_top.ne, ← ENNReal.ofReal_mul (pow_nonneg hR.le n)]
    have hpre_vol : ENNReal.ofReal ((2 : ℝ) ^ (-k * (n : ℝ))) * volume B₀ =
        ENNReal.ofReal ω_n := by
      rw [hB₀_vol, ← ENNReal.ofReal_mul (Real.rpow_nonneg two_pos.le _)]; congr 1
      have hmul1 : (2 : ℝ) ^ (-k * (n : ℝ)) * R ^ n = 1 := by
        dsimp [R]
        rw [← zpow_natCast ((2 : ℝ) ^ k) n, ← zpow_mul, ← Real.rpow_intCast 2 (k * (n : ℤ)),
          ← Real.rpow_add two_pos,
          show -(k : ℝ) * (n : ℝ) + ((k * (n : ℤ) : ℤ) : ℝ) = 0 by push_cast; ring, Real.rpow_zero]
      rw [← mul_assoc, hmul1, one_mul]
    have havg_B₀ : ∫⁻ y in B₀, ‖Ω y‖ₑ * ‖f (x - y) - c k‖ₑ ∂volume =
        volume B₀ * ∫⁻ y, ‖Ω y‖ₑ * ‖f (x - y) - c k‖ₑ ∂μB := by
      dsimp [μB]; rw [lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
        ENNReal.mul_inv_cancel hB₀_0 measure_ball_lt_top.ne, one_mul]
    have hΩ_meas_B₀ : AEStronglyMeasurable Ω μB :=
      (integrableOn_ball_of_integrable_toSphere hn1 hΩ_hom hΩ_int hR).1.smul_measure _
    have hf_meas_B₀ : AEStronglyMeasurable (fun y : Euc n ↦ f (x - y) - c k) μB :=
      ((hf_lip.continuous.comp (continuous_const.sub continuous_id)).sub
        continuous_const).aestronglyMeasurable
    have hholder := MeasureTheory.lintegral_enorm_mul_le_eLorentzNorm_mul
      (p₁ := p₁) (p₂ := p₂) (q₁ := ∞) (q₂ := 1) (μ := μB) hΩ_meas_B₀ hf_meas_B₀
    have hΩ_scale := eLorentzNorm_ball_average_eq_toSphere hn1 hΩ_hom
      (MeasureTheory.memLorentz_iff.mp hΩ_mem).1 hp1_pos hR
    have hpolar_le := polar_rpow_le_max (mul_pos hn_pos hω_pos) hn1 hα0 hα1
    have hshift_ball := normalizedELorentzNorm_ball_sub_left_sub_const x R (c k) f p₂ 1
    have hint_k : IntegrableOn f (Metric.ball x R) volume :=
      (hf_lip.continuous.continuousOn.integrableOn_compact
        (isCompact_closedBall x R)).mono_set ball_subset_closedBall
    have hloc_le : (⨍⁻ y in Metric.ball x R, ∫⁻ z in Metric.ball x R,
          ENNReal.ofReal (|f y - f z| / ‖y - z‖ ^ ((n : ℝ) + α)) ∂volume ∂volume) ≤
        (∫⁻ y in Metric.ball x R, eNonlinearFracDeriv α f y ∂volume) /
          volume (Metric.ball x R) := by
      rw [setLAverage_eq]
      exact ENNReal.div_le_div_right (lintegral_mono fun y ↦ setLIntegral_le_lintegral _ _) _
    have hbbm_full : normalizedELorentzNorm (Metric.ball x R) (fun z ↦ f z - c k) p₂ 1 ≤
        ENNReal.ofReal (c_bbm * (1 - α)) * (ENNReal.ofReal (R ^ α) / volume (Metric.ball x R) *
          ∫⁻ y in Metric.ball x R, eNonlinearFracDeriv α f y ∂volume) := by
      refine ((hbbm α hα0 hα1 x R hR f hint_k).trans (mul_le_mul_right hloc_le _)).trans_eq ?_
      rw [ENNReal.ofReal_mul (mul_nonneg hc_bbm_pos.le h1a_pos.le),
        ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]; ring
    rw [havg_B₀, ← mul_assoc, hpre_vol]
    calc ENNReal.ofReal ω_n * ∫⁻ y, ‖Ω y‖ₑ * ‖f (x - y) - c k‖ₑ ∂μB
        ≤ ENNReal.ofReal ω_n * (MeasureTheory.eLorentzNorm Ω p₁ ∞ μB *
            MeasureTheory.eLorentzNorm (fun y ↦ f (x - y) - c k) p₂ 1 μB) :=
          mul_le_mul_right hholder _
      _ ≤ ENNReal.ofReal ω_n *
            ((ENNReal.ofReal (max 1 (((n : ℝ) * ω_n) ^ (-1 / (n : ℝ)))) * L_Ω) *
              (ENNReal.ofReal (c_bbm * (1 - α)) *
                (ENNReal.ofReal (R ^ α) / volume (Metric.ball x R) *
                  ∫⁻ y in Metric.ball x R, eNonlinearFracDeriv α f y ∂volume))) := by
          dsimp only [μB, B₀]
          rw [hΩ_scale, ← normalizedELorentzNorm_apply, hshift_ball]
          exact mul_le_mul_right (mul_le_mul
            (mul_le_mul_left (ENNReal.ofReal_le_ofReal hpolar_le) _) hbbm_full zero_le zero_le) _
      _ = (ENNReal.ofReal (c_polar * c_bbm * (1 - α)) * L_Ω) *
            (ENNReal.ofReal (R ^ α) / volume (Metric.ball x R) *
              ∫⁻ y in Metric.ball x R, eNonlinearFracDeriv α f y ∂volume) := by
          rw [show c_polar * c_bbm * (1 - α) = c_polar * (c_bbm * (1 - α)) by ring,
            ENNReal.ofReal_mul hc_polar_pos.le]
          dsimp [c_polar]; rw [ENNReal.ofReal_mul hω_pos.le]; ring
  calc eMaximalRoughSingular Ω f x
      ≤ ENNReal.ofReal (2 ^ n) * ∑' k : ℤ, ENNReal.ofReal ((2 : ℝ) ^ (-k * (n : ℝ))) *
          ∫⁻ y in Metric.ball (0 : Euc n) ((2 : ℝ) ^ k), ‖Ω y‖ₑ * ‖f (x - y) - c k‖ₑ ∂volume :=
        eMaximalRoughSingular_le_tsum_ball hn1 hΩ_hom hΩ_int hΩ_zero hf_lip hf_supp c x
    _ ≤ ENNReal.ofReal (2 ^ n) * ((ENNReal.ofReal (c_polar * c_bbm * (1 - α)) * L_Ω) *
          ∑' k : ℤ, ENNReal.ofReal (((2 : ℝ) ^ k) ^ α) / volume (Metric.ball x ((2 : ℝ) ^ k)) *
            ∫⁻ y in Metric.ball x ((2 : ℝ) ^ k), eNonlinearFracDeriv α f y ∂volume) :=
        mul_le_mul_right ((tsum_le_tsum hterm_le).trans_eq ENNReal.tsum_mul_left) _
    _ = ENNReal.ofReal (c_total * (1 - α)) * L_Ω *
          ∑' k : ℤ, ENNReal.ofReal (((2 : ℝ) ^ k) ^ α) / volume (Metric.ball x ((2 : ℝ) ^ k)) *
            ∫⁻ y in Metric.ball x ((2 : ℝ) ^ k), eNonlinearFracDeriv α f y ∂volume := by
        rw [show c_total * (1 - α) = (2 : ℝ) ^ n * (c_polar * c_bbm * (1 - α)) by
            dsimp [c_total]; ring,
          ENNReal.ofReal_mul (pow_nonneg two_pos.le n)]; ring

end SharedDyadicBridge

/-! ### 2. Fractional Riesz-Potential Domination of $T^\star_\Omega f$ -/

section FractionalRieszSubrepresentation

/-- **Global $\mathbb{Z}$-dyadic ball sum to unweighted Riesz potential bound.**
For $n \ge 2$ and $\alpha \le 1$, for every $x \in \mathbb{R}^n$ and $g : \mathbb{R}^n \to
\mathbb{R}_{\ge 0, \infty}$,
$\sum_{k \in \mathbb{Z}} (2^k)^\alpha |B(x, 2^k)|^{-1} \int_{B(x, 2^k)} g \le (2 / \omega_n)
I_\alpha(g)(x)$. -/
theorem tsum_int_ball_lintegral_le_rieszPotential {n : ℕ} (hn : 2 ≤ n) {α : ℝ}
    (hα₁ : α ≤ 1) (x : EuclideanSpace ℝ (Fin n)) (g : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) :
    (∑' k : ℤ, ENNReal.ofReal (((2 : ℝ) ^ k) ^ α) / volume (Metric.ball x ((2 : ℝ) ^ k)) *
        ∫⁻ y in Metric.ball x ((2 : ℝ) ^ k), g y ∂volume) ≤
      ENNReal.ofReal (2 / volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)) *
        TauCeti.rieszPotential volume α g x := by
  have hn_cast : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  set ω_n : ℝ := volume.real (Metric.ball (0 : Euc n) 1)
  have hω_pos : 0 < ω_n := ENNReal.toReal_pos
    (Metric.measure_ball_pos volume (0 : Euc n) zero_lt_one).ne' measure_ball_lt_top.ne
  let A : ℤ → Set (Euc n) :=
    fun k ↦ Metric.ball x ((2 : ℝ) ^ k) \ Metric.ball x ((2 : ℝ) ^ (k - 1))
  have hA_meas : ∀ k, MeasurableSet (A k) := fun _ ↦ measurableSet_ball.diff measurableSet_ball
  have hA_disj : Pairwise (Disjoint on A) := fun i j hij ↦ by
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact Set.disjoint_left.mpr fun _ ⟨h1, _⟩ ⟨_, h2⟩ ↦
        h2 (ball_subset_ball (zpow_le_zpow_right₀ one_le_two (by omega)) h1)
    · exact (hij rfl).elim
    · exact Set.disjoint_left.mpr fun _ ⟨_, h1⟩ ⟨h2, _⟩ ↦
        h1 (ball_subset_ball (zpow_le_zpow_right₀ one_le_two (by omega)) h2)
  have hshell : ∀ k : ℤ,
      ENNReal.ofReal (((2 : ℝ) ^ k) ^ α) / volume (Metric.ball x ((2 : ℝ) ^ k)) *
          ∫⁻ y in A k, g y ∂volume ≤
        ENNReal.ofReal ω_n⁻¹ * ∫⁻ y in A k, ‖x - y‖ₑ ^ (α - (n : ℝ)) * ‖g y‖ₑ ∂volume := fun k ↦ by
    set R : ℝ := (2 : ℝ) ^ k
    have hR : 0 < R := zpow_pos two_pos k
    have hvol : volume (Metric.ball x R) = ENNReal.ofReal (R ^ n * ω_n) := by
      rw [Measure.addHaar_ball_of_pos volume x hR, finrank_euclideanSpace_fin,
        ← ofReal_measureReal measure_ball_lt_top.ne, ← ENNReal.ofReal_mul (pow_nonneg hR.le n)]
    have hpre : ENNReal.ofReal (R ^ α) / volume (Metric.ball x R) =
        ENNReal.ofReal ω_n⁻¹ * ENNReal.ofReal (R ^ (α - (n : ℝ))) := by
      rw [hvol, ← ENNReal.ofReal_div_of_pos (by positivity),
        ← ENNReal.ofReal_mul (inv_nonneg.mpr hω_pos.le)]
      congr 1; rw [Real.rpow_sub hR, Real.rpow_natCast]
      have hRn : R ^ n ≠ 0 := pow_ne_zero n hR.ne'
      field_simp [hRn, hω_pos.ne']
    rw [hpre, mul_assoc, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine mul_le_mul_right (setLIntegral_mono' (hA_meas k) fun y hy ↦ ?_) _
    have hy_lo : (2 : ℝ) ^ (k - 1) ≤ ‖x - y‖ := by
      have hnot : ¬ dist y x < (2 : ℝ) ^ (k - 1) := by simpa [mem_ball] using hy.2
      rw [dist_comm, dist_eq_norm] at hnot; exact le_of_not_gt hnot
    have hy_hi : ‖x - y‖ ≤ R := by
      have hlt : dist y x < R := by simpa [mem_ball] using hy.1
      rw [dist_comm, dist_eq_norm] at hlt; exact hlt.le
    have hxy_pos : 0 < ‖x - y‖ := (zpow_pos two_pos (k - 1)).trans_le hy_lo
    rw [← ofReal_norm (x - y), ENNReal.ofReal_rpow_of_pos hxy_pos, eNorm_eq_self]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow_of_nonpos hxy_pos hy_hi (by linarith))) _
  have hunion_le : (∑' k : ℤ, ∫⁻ y in A k, ‖x - y‖ₑ ^ (α - (n : ℝ)) * ‖g y‖ₑ ∂volume) ≤
      TauCeti.rieszPotential volume α g x := by
    rw [← lintegral_iUnion hA_meas hA_disj, TauCeti.rieszPotential_def, finrank_euclideanSpace_fin]
    exact setLIntegral_le_lintegral _ _
  calc (∑' k : ℤ, ENNReal.ofReal (((2 : ℝ) ^ k) ^ α) / volume (Metric.ball x ((2 : ℝ) ^ k)) *
          ∫⁻ y in Metric.ball x ((2 : ℝ) ^ k), g y ∂volume)
      ≤ 2 * ∑' k : ℤ, ENNReal.ofReal (((2 : ℝ) ^ k) ^ α) / volume (Metric.ball x ((2 : ℝ) ^ k)) *
          ∫⁻ y in A k, g y ∂volume := tsum_int_ball_lintegral_le_two_mul_annulus hn hα₁ x g
    _ ≤ 2 * (ENNReal.ofReal ω_n⁻¹ * TauCeti.rieszPotential volume α g x) :=
        mul_le_mul_right ((tsum_le_tsum hshell).trans
          (ENNReal.tsum_mul_left.trans_le (mul_le_mul_right hunion_le _))) _
    _ = ENNReal.ofReal (2 / ω_n) * TauCeti.rieszPotential volume α g x := by
        rw [div_eq_mul_inv, ENNReal.ofReal_mul two_pos.le, ENNReal.ofReal_ofNat, mul_assoc]

/-- **Fractional Riesz-potential subrepresentation for $T^\star_\Omega f$ (`ℝ≥0∞` Lipschitz
form).** -/
theorem exists_eMaximalRoughSingular_le_rieszPotential_nonlinearFracDeriv_of_lipschitz {n : ℕ}
    (hn : 2 ≤ n) :
    ∃ c_n : ℝ, 0 < c_n ∧ ∀ (α : ℝ), 0 < α → α < 1 →
      ∀ (Ω : EuclideanSpace ℝ (Fin n) → ℝ), IsHomogeneousDegZero Ω →
        MeasureTheory.MemLorentz (Ω ∘ Subtype.val)
          (ENNReal.ofReal ((n : ℝ) / α)) ∞ volume.toSphere →
        ∫ θ, Ω θ.1 ∂volume.toSphere = 0 →
      ∀ (K : ℝ≥0) (f : EuclideanSpace ℝ (Fin n) → ℝ), LipschitzWith K f → HasCompactSupport f →
      ∀ (x : EuclideanSpace ℝ (Fin n)),
        eMaximalRoughSingular Ω f x ≤ ENNReal.ofReal (c_n * (1 - α)) *
          MeasureTheory.eLorentzNorm (Ω ∘ Subtype.val)
            (ENNReal.ofReal ((n : ℝ) / α)) ∞ volume.toSphere *
          TauCeti.rieszPotential volume α (eNonlinearFracDeriv α f) x := by
  obtain ⟨c_1, hc_1_pos, hbridge⟩ := exists_eMaximalRoughSingular_le_tsum_ball_nonlinearFracDeriv hn
  set ω_n : ℝ := volume.real (Metric.ball (0 : Euc n) 1)
  have hω_pos : 0 < ω_n := ENNReal.toReal_pos
    (Metric.measure_ball_pos volume (0 : Euc n) zero_lt_one).ne' measure_ball_lt_top.ne
  refine ⟨c_1 * (2 / ω_n), by positivity,
    fun α hα0 hα1 Ω hΩ_hom hΩ_mem hΩ_zero K f hf_lip hf_supp x ↦ ?_⟩
  refine (hbridge α hα0 hα1 Ω hΩ_hom hΩ_mem hΩ_zero K f hf_lip hf_supp x).trans ?_
  refine (mul_le_mul_right (tsum_int_ball_lintegral_le_rieszPotential hn hα1.le x
    (eNonlinearFracDeriv α f)) _).trans_eq ?_
  rw [show c_1 * (2 / ω_n) * (1 - α) = c_1 * (1 - α) * (2 / ω_n) by ring,
    ENNReal.ofReal_mul (mul_nonneg hc_1_pos.le (sub_pos.mpr hα1).le)]; ring

open scoped ContDiff in
/-- **Fractional Riesz-potential subrepresentation for $T^\star_\Omega f$ (`ℝ≥0∞` smooth form).** -/
theorem exists_eMaximalRoughSingular_le_rieszPotential_nonlinearFracDeriv {n : ℕ} (hn : 2 ≤ n) :
    ∃ c_n : ℝ, 0 < c_n ∧ ∀ (α : ℝ), 0 < α → α < 1 →
      ∀ (Ω : EuclideanSpace ℝ (Fin n) → ℝ), IsHomogeneousDegZero Ω →
        MeasureTheory.MemLorentz (Ω ∘ Subtype.val)
          (ENNReal.ofReal ((n : ℝ) / α)) ∞ volume.toSphere →
        ∫ θ, Ω θ.1 ∂volume.toSphere = 0 →
      ∀ (f : EuclideanSpace ℝ (Fin n) → ℝ), ContDiff ℝ ∞ f → HasCompactSupport f →
      ∀ (x : EuclideanSpace ℝ (Fin n)),
        eMaximalRoughSingular Ω f x ≤ ENNReal.ofReal (c_n * (1 - α)) *
          MeasureTheory.eLorentzNorm (Ω ∘ Subtype.val)
            (ENNReal.ofReal ((n : ℝ) / α)) ∞ volume.toSphere *
          TauCeti.rieszPotential volume α (eNonlinearFracDeriv α f) x := by
  obtain ⟨c_n, hc_pos, hmain⟩ :=
    exists_eMaximalRoughSingular_le_rieszPotential_nonlinearFracDeriv_of_lipschitz hn
  refine ⟨c_n, hc_pos, fun α hα0 hα1 Ω hΩ_hom hΩ_mem hΩ_zero f hf_smooth hf_supp x ↦ ?_⟩
  obtain ⟨K, hf_lip⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hf_supp hf_smooth (by simp)
  exact hmain α hα0 hα1 Ω hΩ_hom hΩ_mem hΩ_zero K f hf_lip hf_supp x

open scoped ContDiff in
/-- **Fractional Riesz-potential subrepresentation for $T^\star_\Omega f$ (Bochner integral
form).** For $n \ge 2$, there exists a purely dimensional constant $c_n > 0$ such that for all
$0 < \alpha < 1$, every homogeneous degree-zero kernel
$\Omega \in L^{n/\alpha, \infty}(\mathbb{S}^{n-1})$ with zero average on $\mathbb{S}^{n-1}$, and
every smooth function $f \in C^\infty_c(\mathbb{R}^n)$,
$T^\star_\Omega f(x) \le c_n (1 - \alpha) \|\Omega\|_{L^{n/\alpha, \infty}(\mathbb{S}^{n-1})}
I_\alpha(\mathcal{D}^\alpha f)(x)$ for all $x \in \mathbb{R}^n$. -/
theorem exists_maximalRoughSingular_le_rieszBochner_nonlinearFracDeriv {n : ℕ} (hn : 2 ≤ n) :
    ∃ c_n : ℝ, 0 < c_n ∧ ∀ (α : ℝ), 0 < α → α < 1 →
      ∀ (Ω : EuclideanSpace ℝ (Fin n) → ℝ), IsHomogeneousDegZero Ω →
        MeasureTheory.MemLorentz (Ω ∘ Subtype.val)
          (ENNReal.ofReal ((n : ℝ) / α)) ∞ volume.toSphere →
        ∫ θ, Ω θ.1 ∂volume.toSphere = 0 →
      ∀ (f : EuclideanSpace ℝ (Fin n) → ℝ), ContDiff ℝ ∞ f → HasCompactSupport f →
      ∀ (x : EuclideanSpace ℝ (Fin n)),
        maximalRoughSingular Ω f x ≤ c_n * (1 - α) *
          (MeasureTheory.eLorentzNorm (Ω ∘ Subtype.val)
            (ENNReal.ofReal ((n : ℝ) / α)) ∞ volume.toSphere).toReal *
          TauCeti.rieszBochner volume α (nonlinearFracDeriv α f) x := by
  obtain ⟨c_n, hc_pos, hmain⟩ :=
    exists_eMaximalRoughSingular_le_rieszPotential_nonlinearFracDeriv_of_lipschitz hn
  refine ⟨c_n, hc_pos, fun α hα0 hα1 Ω hΩ_hom hΩ_mem hΩ_zero f hf_smooth hf_supp x ↦ ?_⟩
  have hn1 : 1 ≤ n := by omega
  have := nontrivial_euc_of_one_le hn1
  have hn_cast : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hp1_gt1 : 1 < (n : ℝ) / α := (one_lt_div hα0).mpr (by linarith)
  have h1a_pos : 0 < 1 - α := sub_pos.mpr hα1
  obtain ⟨K, hf_lip⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hf_supp hf_smooth (by simp)
  have hΩ_int := integrable_toSphere_of_memLorentz_top hp1_gt1 hΩ_mem
  have hL_top := (MeasureTheory.memLorentz_iff.mp hΩ_mem).2
  have hint_α := integrable_rieszKernel_mul_nonlinearFracDeriv hn hα0 hα1
    (hf_smooth.of_le (by simp)) hf_supp x
  have hbridge_riesz : ENNReal.ofReal (TauCeti.rieszBochner volume α (nonlinearFracDeriv α f) x) =
      TauCeti.rieszPotential volume α (eNonlinearFracDeriv α f) x := by
    rw [TauCeti.rieszBochner_def, TauCeti.rieszPotential_def, finrank_euclideanSpace_fin,
      ofReal_integral_eq_lintegral_ofReal hint_α (.of_forall fun y ↦
        mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (nonlinearFracDeriv_nonneg α f y))]
    refine lintegral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton x)] with y hy
    have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hy))
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg hpos.le _), ← ENNReal.ofReal_rpow_of_pos hpos,
      ofReal_norm (x - y),
      ofReal_nonlinearFracDeriv_eq_eNonlinearFracDeriv hn1 hα0 hα1 hf_lip hf_supp y, eNorm_eq_self]
  have hbridge_max := ofReal_maximalRoughSingular_eq_eMaximalRoughSingular hn1 hΩ_hom hΩ_int
    hΩ_zero hf_lip hf_supp x
  have hpot_nn : 0 ≤ TauCeti.rieszBochner volume α (nonlinearFracDeriv α f) x :=
    TauCeti.rieszBochner_nonneg (.of_forall fun y ↦ nonlinearFracDeriv_nonneg α f y) x
  have hrhs_nn : 0 ≤ c_n * (1 - α) *
      (MeasureTheory.eLorentzNorm (Ω ∘ Subtype.val)
        (ENNReal.ofReal ((n : ℝ) / α)) ∞ volume.toSphere).toReal *
      TauCeti.rieszBochner volume α (nonlinearFracDeriv α f) x := by positivity
  rw [← ENNReal.ofReal_le_ofReal_iff hrhs_nn, hbridge_max, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (mul_nonneg hc_pos.le h1a_pos.le), ENNReal.ofReal_toReal hL_top.ne,
    hbridge_riesz]
  exact hmain α hα0 hα1 Ω hΩ_hom hΩ_mem hΩ_zero K f hf_lip hf_supp x

end FractionalRieszSubrepresentation

/-! ### 3. Weighted $A_1$ Fractional Subrepresentation for $T^\star_\Omega f$ -/

section WeightedFractionalRoughSubrepresentation

/-- **Weighted $A_1$ fractional subrepresentation for $T^\star_\Omega f$ (`ℝ≥0∞` Lipschitz
form).** -/
theorem exists_eMaximalRoughSingular_le_eFracPotentialOp_nonlinearFracDeriv_of_lipschitz {n : ℕ}
    (hn : 2 ≤ n) :
    ∃ c_n : ℝ, 0 < c_n ∧ ∀ (α : ℝ), 0 < α → α < 1 →
      ∀ (Ω : EuclideanSpace ℝ (Fin n) → ℝ), IsHomogeneousDegZero Ω →
        MeasureTheory.MemLorentz (Ω ∘ Subtype.val)
          (ENNReal.ofReal ((n : ℝ) / α)) ∞ volume.toSphere →
        ∫ θ, Ω θ.1 ∂volume.toSphere = 0 →
      ∀ (w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞), MeasureTheory.IsMuckenhouptOne volume w →
      ∀ (K : ℝ≥0) (f : EuclideanSpace ℝ (Fin n) → ℝ), LipschitzWith K f → HasCompactSupport f →
      ∀ (x : EuclideanSpace ℝ (Fin n)),
        eMaximalRoughSingular Ω f x ≤ ENNReal.ofReal (c_n * (1 - α)) *
          MeasureTheory.eLorentzNorm (Ω ∘ Subtype.val)
            (ENNReal.ofReal ((n : ℝ) / α)) ∞ volume.toSphere *
          MeasureTheory.muckenhouptOneConst volume w *
          eFracPotentialOp w α (eNonlinearFracDeriv α f) x := by
  have hn1 : 1 ≤ n := by omega
  have hn_cast : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  obtain ⟨c_1, hc_1_pos, hbridge⟩ := exists_eMaximalRoughSingular_le_tsum_ball_nonlinearFracDeriv hn
  refine ⟨4 * c_1, by positivity,
    fun α hα0 hα1 Ω hΩ_hom hΩ_mem hΩ_zero w hw K f hf_lip hf_supp x ↦ ?_⟩
  have hpot := tsum_int_ball_lintegral_le_eFracPotentialOp hn1 hα0 (by linarith) hw x
    (eNonlinearFracDeriv α f)
  have hinv_le : (1 - (2 : ℝ) ^ (α - (n : ℝ)))⁻¹ * (2 : ℝ) ^ α ≤ 4 := by
    have hpow1 : (2 : ℝ) ^ (α - (n : ℝ)) ≤ 1 / 2 :=
      (Real.rpow_le_rpow_of_exponent_le (z := (-1 : ℝ)) one_le_two (by linarith)).trans_eq
        (by norm_num)
    have hinv : (1 - (2 : ℝ) ^ (α - (n : ℝ)))⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) two_pos]; linarith
    have hpow2 : (2 : ℝ) ^ α ≤ 2 :=
      (Real.rpow_le_rpow_of_exponent_le (z := (1 : ℝ)) one_le_two hα1.le).trans_eq
        (Real.rpow_one 2)
    nlinarith [Real.rpow_pos_of_pos two_pos α]
  have hpot4 :=
    hpot.trans (mul_le_mul_left (mul_le_mul_left (ENNReal.ofReal_le_ofReal hinv_le) _) _)
  refine (hbridge α hα0 hα1 Ω hΩ_hom hΩ_mem hΩ_zero K f hf_lip hf_supp x).trans ?_
  refine (mul_le_mul_right hpot4 _).trans_eq ?_
  rw [show 4 * c_1 * (1 - α) = c_1 * (1 - α) * 4 by ring,
    ENNReal.ofReal_mul (mul_nonneg hc_1_pos.le (sub_pos.mpr hα1).le)]; ring

open scoped ContDiff in
/-- **Weighted $A_1$ fractional subrepresentation for $T^\star_\Omega f$ (`ℝ≥0∞` smooth form).** -/
theorem exists_eMaximalRoughSingular_le_eFracPotentialOp_nonlinearFracDeriv {n : ℕ} (hn : 2 ≤ n) :
    ∃ c_n : ℝ, 0 < c_n ∧ ∀ (α : ℝ), 0 < α → α < 1 →
      ∀ (Ω : EuclideanSpace ℝ (Fin n) → ℝ), IsHomogeneousDegZero Ω →
        MeasureTheory.MemLorentz (Ω ∘ Subtype.val)
          (ENNReal.ofReal ((n : ℝ) / α)) ∞ volume.toSphere →
        ∫ θ, Ω θ.1 ∂volume.toSphere = 0 →
      ∀ (w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞), MeasureTheory.IsMuckenhouptOne volume w →
      ∀ (f : EuclideanSpace ℝ (Fin n) → ℝ), ContDiff ℝ ∞ f → HasCompactSupport f →
      ∀ (x : EuclideanSpace ℝ (Fin n)),
        eMaximalRoughSingular Ω f x ≤ ENNReal.ofReal (c_n * (1 - α)) *
          MeasureTheory.eLorentzNorm (Ω ∘ Subtype.val)
            (ENNReal.ofReal ((n : ℝ) / α)) ∞ volume.toSphere *
          MeasureTheory.muckenhouptOneConst volume w *
          eFracPotentialOp w α (eNonlinearFracDeriv α f) x := by
  obtain ⟨c_n, hc_pos, hmain⟩ :=
    exists_eMaximalRoughSingular_le_eFracPotentialOp_nonlinearFracDeriv_of_lipschitz hn
  refine ⟨c_n, hc_pos, fun α hα0 hα1 Ω hΩ_hom hΩ_mem hΩ_zero w hw f hf_smooth hf_supp x ↦ ?_⟩
  obtain ⟨K, hf_lip⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hf_supp hf_smooth (by simp)
  exact hmain α hα0 hα1 Ω hΩ_hom hΩ_mem hΩ_zero w hw K f hf_lip hf_supp x

open scoped ContDiff in
/-- **Weighted $A_1$ fractional subrepresentation for $T^\star_\Omega f$ (Bochner integral
form).** For $n \ge 2$, there exists a purely dimensional constant $c_n > 0$ such that for all
$0 < \alpha < 1$, every homogeneous degree-zero kernel
$\Omega \in L^{n/\alpha, \infty}(\mathbb{S}^{n-1})$ with zero average on $\mathbb{S}^{n-1}$, every
$w \in A_1$, and every smooth function $f \in C^\infty_c(\mathbb{R}^n)$,
$T^\star_\Omega f(x) \le c_n (1 - \alpha) \|\Omega\|_{L^{n/\alpha, \infty}(\mathbb{S}^{n-1})}
[w]_{A_1} T_{w, \alpha}(\mathcal{D}^\alpha f)(x)$ for all $x \in \mathbb{R}^n$. -/
theorem exists_maximalRoughSingular_le_fracPotentialOp_nonlinearFracDeriv {n : ℕ} (hn : 2 ≤ n) :
    ∃ c_n : ℝ, 0 < c_n ∧ ∀ (α : ℝ), 0 < α → α < 1 →
      ∀ (Ω : EuclideanSpace ℝ (Fin n) → ℝ), IsHomogeneousDegZero Ω →
        MeasureTheory.MemLorentz (Ω ∘ Subtype.val)
          (ENNReal.ofReal ((n : ℝ) / α)) ∞ volume.toSphere →
        ∫ θ, Ω θ.1 ∂volume.toSphere = 0 →
      ∀ (w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞), MeasureTheory.IsMuckenhouptOne volume w →
      ∀ (f : EuclideanSpace ℝ (Fin n) → ℝ), ContDiff ℝ ∞ f → HasCompactSupport f →
      ∀ (x : EuclideanSpace ℝ (Fin n)),
        maximalRoughSingular Ω f x ≤ c_n * (1 - α) *
          (MeasureTheory.eLorentzNorm (Ω ∘ Subtype.val)
            (ENNReal.ofReal ((n : ℝ) / α)) ∞ volume.toSphere).toReal *
          (MeasureTheory.muckenhouptOneConst volume w).toReal *
          fracPotentialOp w α (nonlinearFracDeriv α f) x := by
  obtain ⟨c_n, hc_pos, hmain⟩ :=
    exists_eMaximalRoughSingular_le_eFracPotentialOp_nonlinearFracDeriv_of_lipschitz hn
  refine ⟨c_n, hc_pos, fun α hα0 hα1 Ω hΩ_hom hΩ_mem hΩ_zero w hw f hf_smooth hf_supp x ↦ ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hn_cast : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hp1_gt1 : 1 < (n : ℝ) / α := (one_lt_div hα0).mpr (by linarith)
  have h1a_pos : 0 < 1 - α := sub_pos.mpr hα1
  obtain ⟨K, hf_lip⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hf_supp hf_smooth (by simp)
  have hΩ_int := integrable_toSphere_of_memLorentz_top hp1_gt1 hΩ_mem
  have hL_top := (MeasureTheory.memLorentz_iff.mp hΩ_mem).2
  have hK_top := (MeasureTheory.isMuckenhouptOne_iff_muckenhouptOneConst_lt_top.mp hw).2.2
  have hint := integrable_fracPotentialOp_nonlinearFracDeriv hn1 hα0 hα1 hw hf_lip hf_supp x
  have hbridge_pot : ENNReal.ofReal (fracPotentialOp w α (nonlinearFracDeriv α f) x) =
      eFracPotentialOp w α (eNonlinearFracDeriv α f) x := by
    have h1 := ofReal_fracPotentialOp_eq_eFracPotentialOp hn1
      (.of_forall fun y ↦ nonlinearFracDeriv_nonneg α f y)
      (fun r hr ↦ withDensity_ball_lt_top_of_isMuckenhouptOne hw x hr) hint
    exact h1.trans (congrArg (fun g ↦ eFracPotentialOp w α g x) (funext fun y ↦
      ofReal_nonlinearFracDeriv_eq_eNonlinearFracDeriv hn1 hα0 hα1 hf_lip hf_supp y))
  have hbridge_max := ofReal_maximalRoughSingular_eq_eMaximalRoughSingular hn1 hΩ_hom hΩ_int
    hΩ_zero hf_lip hf_supp x
  have hpot_nn : 0 ≤ fracPotentialOp w α (nonlinearFracDeriv α f) x :=
    fracPotentialOp_nonneg (.of_forall fun y ↦ nonlinearFracDeriv_nonneg α f y) x
  have hrhs_nn : 0 ≤ c_n * (1 - α) *
      (MeasureTheory.eLorentzNorm (Ω ∘ Subtype.val)
        (ENNReal.ofReal ((n : ℝ) / α)) ∞ volume.toSphere).toReal *
      (MeasureTheory.muckenhouptOneConst volume w).toReal *
      fracPotentialOp w α (nonlinearFracDeriv α f) x := by positivity
  rw [← ENNReal.ofReal_le_ofReal_iff hrhs_nn, hbridge_max, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (mul_nonneg hc_pos.le h1a_pos.le),
    ENNReal.ofReal_toReal hL_top.ne, ENNReal.ofReal_toReal hK_top.ne, hbridge_pot]
  exact hmain α hα0 hα1 Ω hΩ_hom hΩ_mem hΩ_zero w hw K f hf_lip hf_supp x

end WeightedFractionalRoughSubrepresentation

/-! ### 4. Concrete Joint Intended-Domain Non-Vacuity Witness on $\mathbb{R}^2$ -/

section PlanarNonVacuityWitness

private def planarCoordKernel (y : Euc 2) : ℝ :=
  if y = 0 then 0 else y.ofLp 0 / ‖y‖

private lemma isHomogeneousDegZero_planarCoordKernel :
    IsHomogeneousDegZero planarCoordKernel := fun r hr y ↦ by
  dsimp [planarCoordKernel]
  by_cases hy : y = 0
  · simp [hy]
  · have hry : r • y ≠ 0 := smul_ne_zero hr.ne' hy
    simp only [hy, hry, ↓reduceIte, norm_smul, Real.norm_of_nonneg hr.le]
    exact mul_div_mul_left (y.ofLp 0) ‖y‖ hr.ne'

private lemma planarCoordKernel_neg (y : Euc 2) :
    planarCoordKernel (-y) = -planarCoordKernel y := by
  dsimp [planarCoordKernel]
  by_cases hy : y = 0
  · simp [hy]
  · simp [hy, neg_ne_zero.mpr hy, neg_div]

private lemma abs_planarCoordKernel_le_one (y : Euc 2) : |planarCoordKernel y| ≤ 1 := by
  dsimp [planarCoordKernel]
  split_ifs with hy
  · simp
  · rw [abs_div, abs_norm]
    exact (div_le_one (norm_pos_iff.mpr hy)).mpr (PiLp.norm_apply_le y 0)

private lemma planarCoordKernel_apply_sphere (θ : Metric.sphere (0 : Euc 2) 1) :
    planarCoordKernel θ.1 = θ.1.ofLp 0 := by
  have hnorm : ‖θ.1‖ = 1 := by simp
  have hne : θ.1 ≠ 0 := fun h0 ↦ by simp [h0] at hnorm
  simp [planarCoordKernel, hne, hnorm]

private lemma norm_planarCoordKernel_sphere_le_one (θ : Metric.sphere (0 : Euc 2) 1) :
    ‖planarCoordKernel θ.1‖ ≤ 1 := by
  rw [planarCoordKernel_apply_sphere]; exact (PiLp.norm_apply_le θ.1 0).trans_eq (by simp)

private def antipodalSphere : Metric.sphere (0 : Euc 2) 1 ≃ₜ Metric.sphere (0 : Euc 2) 1 where
  toFun θ := ⟨-θ.1, by simp⟩
  invFun θ := ⟨-θ.1, by simp⟩
  left_inv θ := Subtype.ext (neg_neg θ.1)
  right_inv θ := Subtype.ext (neg_neg θ.1)
  continuous_toFun := continuous_subtype_val.neg.subtype_mk fun _ ↦ by simp
  continuous_invFun := continuous_subtype_val.neg.subtype_mk fun _ ↦ by simp

private lemma measurePreserving_antipodalSphere :
    MeasurePreserving antipodalSphere volume.toSphere volume.toSphere := by
  refine ⟨antipodalSphere.continuous.measurable, ?_⟩
  ext s hs
  rw [(Homeomorph.measurableEmbedding antipodalSphere).map_apply,
    volume.toSphere_apply' (hs.preimage antipodalSphere.continuous.measurable),
    volume.toSphere_apply' hs]
  congr 1
  have himg : Subtype.val '' (antipodalSphere ⁻¹' s) = -(Subtype.val '' s) := by
    ext z; simp only [mem_image, mem_preimage, Set.mem_neg]; constructor
    · rintro ⟨θ, hθ, rfl⟩; exact ⟨antipodalSphere θ, hθ, rfl⟩
    · rintro ⟨θ, hθ, hneg⟩
      refine ⟨antipodalSphere θ, by simpa [antipodalSphere] using hθ, ?_⟩
      change -θ.1 = z; rw [hneg, neg_neg]
  have hsmul_neg : Ioo (0 : ℝ) 1 • -(Subtype.val '' s) = -(Ioo (0 : ℝ) 1 • (Subtype.val '' s)) := by
    ext z; simp only [Set.mem_smul, Set.mem_neg]; constructor
    · rintro ⟨t, ht, w, hw, rfl⟩; exact ⟨t, ht, -w, hw, smul_neg t w⟩
    · rintro ⟨t, ht, w, hw, hzw⟩
      refine ⟨t, ht, -w, by simpa using hw, ?_⟩
      have hzw' : t • w = -z := hzw
      rw [smul_neg, hzw', neg_neg]
  rw [himg, hsmul_neg, Measure.measure_neg]

private lemma integral_toSphere_planarCoordKernel_eq_zero :
    ∫ θ, planarCoordKernel θ.1 ∂volume.toSphere = 0 := by
  have hinv := measurePreserving_antipodalSphere.integral_comp
    (Homeomorph.measurableEmbedding antipodalSphere) (planarCoordKernel ∘ Subtype.val)
  have hneg : ∫ θ, (planarCoordKernel ∘ Subtype.val) (antipodalSphere θ) ∂volume.toSphere =
      -∫ θ, planarCoordKernel θ.1 ∂volume.toSphere := by
    change ∫ θ, planarCoordKernel (-θ.1) ∂volume.toSphere = _
    simp_rw [planarCoordKernel_neg]; exact integral_neg _
  dsimp only [Function.comp_apply] at hinv
  have hinv' : ∫ θ, planarCoordKernel (-θ.1) ∂volume.toSphere =
      ∫ θ, planarCoordKernel θ.1 ∂volume.toSphere := hinv
  have hneg' : ∫ θ, planarCoordKernel (-θ.1) ∂volume.toSphere =
      -∫ θ, planarCoordKernel θ.1 ∂volume.toSphere := hneg
  linarith

private lemma memLorentz_planarCoordKernel_toSphere {p : ℝ} (hp : 0 < p) :
    MeasureTheory.MemLorentz (planarCoordKernel ∘ Subtype.val)
      (ENNReal.ofReal p) ∞ volume.toSphere := by
  have hcont : Continuous
      (planarCoordKernel ∘ (Subtype.val : Metric.sphere (0 : Euc 2) 1 → Euc 2)) := by
    rw [show (planarCoordKernel ∘ (Subtype.val : Metric.sphere (0 : Euc 2) 1 → Euc 2)) =
        fun θ ↦ θ.1.ofLp 0 from funext planarCoordKernel_apply_sphere]
    exact (continuous_apply 0).comp ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val)
  rw [MeasureTheory.memLorentz_iff]; refine ⟨hcont.aestronglyMeasurable, ?_⟩
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  rw [MeasureTheory.eLorentzNorm_top_right_eq_iSup_meas_lt _ hp0 ENNReal.ofReal_ne_top]
  set B : ℝ≥0∞ := (volume : Measure (Euc 2)).toSphere univ ^ ((ENNReal.ofReal p)⁻¹).toReal
  have hB_lt : B < ∞ := ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg
    (measure_ne_top (volume : Measure (Euc 2)).toSphere univ)
  refine lt_of_le_of_lt (iSup₂_le fun t _ ↦ ?_) hB_lt
  rcases le_or_gt t 1 with ht1 | ht1
  · exact (mul_le_mul' (ENNReal.ofReal_le_one.mpr ht1)
      (ENNReal.rpow_le_rpow (measure_mono (subset_univ _)) ENNReal.toReal_nonneg)).trans_eq
      (one_mul B)
  · have hemp : {θ : Metric.sphere (0 : Euc 2) 1 |
        ENNReal.ofReal t < ‖(planarCoordKernel ∘ Subtype.val) θ‖ₑ} = ∅ := by
      ext θ; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt, Function.comp_apply,
        ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal ((norm_planarCoordKernel_sphere_le_one θ).trans ht1.le)
    rw [hemp, measure_empty, ENNReal.zero_rpow_of_pos (ENNReal.toReal_pos
      (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top) (ENNReal.inv_ne_top.mpr hp0)), mul_zero]
    exact zero_le

private lemma eLorentzNorm_planarCoordKernel_two_pos :
    0 < MeasureTheory.eLorentzNorm (planarCoordKernel ∘ Subtype.val) 2 ∞ volume.toSphere := by
  rw [MeasureTheory.eLorentzNorm_top_right_eq_iSup_meas_lt _ two_ne_zero ENNReal.ofNat_ne_top]
  let e₀ : Euc 2 := WithLp.toLp 2 ![1, 0]
  have he₀_norm : ‖e₀‖ = 1 := by rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [e₀]
  let θ₀ : Metric.sphere (0 : Euc 2) 1 := ⟨e₀, by simpa using he₀_norm⟩
  let U : Set (Metric.sphere (0 : Euc 2) 1) := {θ | (1 / 2 : ℝ) < θ.1.ofLp 0}
  have hU_open : IsOpen U := isOpen_lt continuous_const
    ((continuous_apply 0).comp ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val))
  have hθ₀_U : θ₀ ∈ U := by change (1 / 2 : ℝ) < e₀.ofLp 0; simp [e₀]; norm_num
  have hU_pos : 0 < volume.toSphere U := hU_open.measure_pos volume.toSphere ⟨θ₀, hθ₀_U⟩
  have hU_sub : U ⊆ {θ | ENNReal.ofReal (1 / 2 : ℝ) <
      ‖(planarCoordKernel ∘ Subtype.val) θ‖ₑ} := fun θ hθ ↦ by
    have hgt : (1 / 2 : ℝ) < θ.1.ofLp 0 := hθ
    simp only [mem_ofPred_eq, Function.comp_apply, planarCoordKernel_apply_sphere, ← ofReal_norm]
    exact (ENNReal.ofReal_lt_ofReal_iff (norm_pos_iff.mpr (by linarith))).mpr
      (hgt.trans_le (le_abs_self _))
  have hmeas_pos := hU_pos.trans_le (measure_mono hU_sub)
  refine lt_of_lt_of_le ?_ (le_iSup₂_of_le (1 / 2 : ℝ) (mem_Ioi.mpr (by positivity)) le_rfl)
  exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    (ENNReal.rpow_pos hmeas_pos (measure_lt_top _ _).ne).ne'

private def planarInvNormWeight (x : Euc 2) : ℝ≥0∞ := 1 + ENNReal.ofReal (‖x‖ ^ (-1 : ℝ))

private lemma lintegral_ball_zero_inv_norm_le {R : ℝ} (hR : 0 < R) :
    ∫⁻ y in Metric.ball (0 : Euc 2) R, ENNReal.ofReal (‖y‖ ^ (-1 : ℝ)) ∂volume ≤
      ENNReal.ofReal (4 * R * volume.real (Metric.ball (0 : Euc 2) 1)) := by
  classical
  set ω₂ : ℝ := volume.real (Metric.ball (0 : Euc 2) 1)
  have hω_pos : 0 < ω₂ := ENNReal.toReal_pos
    (Metric.measure_ball_pos volume (0 : Euc 2) zero_lt_one).ne' measure_ball_lt_top.ne
  let r : ℕ → ℝ := fun k ↦ (2⁻¹ : ℝ) ^ k * R
  have hr_pos : ∀ k, 0 < r k := fun k ↦ mul_pos (pow_pos (by positivity) k) hR
  let S : ℕ → Set (Euc 2) := fun k ↦ Metric.ball 0 (r k) \ Metric.ball 0 (r (k + 1))
  have hcov : Metric.ball (0 : Euc 2) R \ {0} ⊆ ⋃ k : ℕ, S k := fun y ⟨hyR, hy0⟩ ↦ by
    have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr (mem_singleton_iff.not.mp hy0)
    have htend : Tendsto (fun k : ℕ ↦ r (k + 1)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun k : ℕ ↦ (2⁻¹ : ℝ) ^ (k + 1) * R) atTop (𝓝 (0 * R)) :=
        ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).comp
          (tendsto_add_atTop_nat 1)).mul_const R
      simpa [r] using h0
    obtain ⟨K, hK⟩ := ((tendsto_order.mp htend).2 ‖y‖ hy_pos).exists_forall_of_atTop
    have hex : ∃ k : ℕ, r (k + 1) ≤ ‖y‖ := ⟨K, (hK K le_rfl).le⟩
    refine mem_iUnion.mpr ⟨Nat.find hex, ?_, ?_⟩
    · match hk : Nat.find hex with
      | 0 => simpa [r] using hyR
      | m + 1 =>
          have hnot := Nat.find_min hex (by rw [hk]; exact Nat.lt_succ_self m)
          push Not at hnot; simpa [mem_ball, dist_zero_right] using hnot
    · simpa [mem_ball, dist_zero_right, not_lt] using Nat.find_spec hex
  have hshell : ∀ k : ℕ, ∫⁻ y in S k, ENNReal.ofReal (‖y‖ ^ (-1 : ℝ)) ∂volume ≤
      ENNReal.ofReal (2 * R * ω₂) * (2⁻¹ : ℝ≥0∞) ^ k := fun k ↦ by
    have hpk : (2⁻¹ : ℝ) ^ k ≠ 0 := pow_ne_zero k (by positivity)
    have hpt : ∀ y ∈ S k, ENNReal.ofReal (‖y‖ ^ (-1 : ℝ)) ≤ ENNReal.ofReal (2 * (r k)⁻¹) :=
      fun y hy ↦ by
        have hlo : r (k + 1) ≤ ‖y‖ := by simpa [S, mem_ball, dist_zero_right, not_lt] using hy.2
        refine ENNReal.ofReal_le_ofReal ?_; rw [Real.rpow_neg_one]
        exact (inv_anti₀ (hr_pos (k + 1)) hlo).trans_eq
          (by dsimp [r]; rw [pow_succ]; field_simp [hpk, hR.ne'])
    have hvol_S : volume (S k) ≤ ENNReal.ofReal ((r k) ^ 2 * ω₂) := by
      refine (measure_mono sdiff_subset).trans_eq ?_
      rw [Measure.addHaar_ball_of_pos volume (0 : Euc 2) (hr_pos k), finrank_euclideanSpace_fin,
        ← ofReal_measureReal measure_ball_lt_top.ne,
        ← ENNReal.ofReal_mul (pow_nonneg (hr_pos k).le 2)]
    calc ∫⁻ y in S k, ENNReal.ofReal (‖y‖ ^ (-1 : ℝ)) ∂volume
        ≤ ENNReal.ofReal (2 * (r k)⁻¹) * volume (S k) :=
          (setLIntegral_mono' (measurableSet_ball.diff measurableSet_ball) hpt).trans_eq
            (setLIntegral_const _ _)
      _ ≤ ENNReal.ofReal (2 * (r k)⁻¹) * ENNReal.ofReal ((r k) ^ 2 * ω₂) :=
          mul_le_mul_right hvol_S _
      _ = ENNReal.ofReal (2 * R * ω₂) * (2⁻¹ : ℝ≥0∞) ^ k := by
          have h2inv : (2⁻¹ : ℝ≥0∞) ^ k = ENNReal.ofReal ((2⁻¹ : ℝ) ^ k) := by
            rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos two_pos,
              ENNReal.ofReal_ofNat]
          rw [h2inv, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1; dsimp [r]; field_simp [hpk, hR.ne']
  have htsum_half : (∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ k) = 2 := by
    rw [ENNReal.tsum_geometric, show (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ from
      ENNReal.sub_eq_of_eq_add (by simp) (by rw [← one_div, ENNReal.add_halves]), inv_inv]
  have hdiff_eq : ∫⁻ y in Metric.ball (0 : Euc 2) R, ENNReal.ofReal (‖y‖ ^ (-1 : ℝ)) ∂volume =
      ∫⁻ y in Metric.ball (0 : Euc 2) R \ {0}, ENNReal.ofReal (‖y‖ ^ (-1 : ℝ)) ∂volume := by
    have := nontrivial_euc_of_one_le (by norm_num : 1 ≤ 2)
    exact (setLIntegral_congr (sdiff_null_ae_eq_self (measure_singleton (0 : Euc 2)))).symm
  calc ∫⁻ y in Metric.ball (0 : Euc 2) R, ENNReal.ofReal (‖y‖ ^ (-1 : ℝ)) ∂volume
      ≤ ∫⁻ y in ⋃ k : ℕ, S k, ENNReal.ofReal (‖y‖ ^ (-1 : ℝ)) ∂volume := by
        rw [hdiff_eq]; exact lintegral_mono_set hcov
    _ ≤ ∑' k : ℕ, ENNReal.ofReal (2 * R * ω₂) * (2⁻¹ : ℝ≥0∞) ^ k :=
        (lintegral_iUnion_le _ _).trans (tsum_le_tsum hshell)
    _ = ENNReal.ofReal (4 * R * ω₂) := by
        rw [ENNReal.tsum_mul_left, htsum_half,
          show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring

private lemma isMuckenhouptOne_planarInvNormWeight :
    MeasureTheory.IsMuckenhouptOne (volume : Measure (Euc 2)) planarInvNormWeight := by
  have := nontrivial_euc_of_one_le (by norm_num : 1 ≤ 2)
  have hm : Measurable planarInvNormWeight :=
    measurable_const.add (ENNReal.measurable_ofReal.comp (measurable_norm.pow_const (-1)))
  have hpos_top : ∀ᵐ x ∂(volume : Measure (Euc 2)),
      0 < planarInvNormWeight x ∧ planarInvNormWeight x < ∞ :=
    .of_forall fun _ ↦ ⟨zero_lt_one.trans_le le_self_add,
      ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, ENNReal.ofReal_lt_top⟩⟩
  refine ⟨hm.aemeasurable, hpos_top, 36, ?_⟩
  rw [MeasureTheory.isMuckenhouptOneWith_iff]
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : Euc 2))] with x hx0
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  refine TauCeti.uncenteredMaximalFunction_le fun c s hxc ↦ ?_
  have hs : 0 < s := pos_of_mem_ball hxc
  simp only [eNorm_eq_self]
  have hB0 : volume (Metric.ball c s) ≠ 0 := (Metric.measure_ball_pos volume c hs).ne'
  have hBtop : volume (Metric.ball c s) ≠ ∞ := measure_ball_lt_top.ne
  set ω₂ : ℝ := volume.real (Metric.ball (0 : Euc 2) 1)
  have hω_pos : 0 < ω₂ := ENNReal.toReal_pos
    (Metric.measure_ball_pos volume (0 : Euc 2) zero_lt_one).ne' measure_ball_lt_top.ne
  have hvol_B : volume (Metric.ball c s) = ENNReal.ofReal (s ^ 2 * ω₂) := by
    rw [Measure.addHaar_ball_of_pos volume c hs, finrank_euclideanSpace_fin,
      ← ofReal_measureReal measure_ball_lt_top.ne, ← ENNReal.ofReal_mul (pow_nonneg hs.le 2)]
  have havg_add : ⨍⁻ y in Metric.ball c s, planarInvNormWeight y ∂volume =
      1 + ⨍⁻ y in Metric.ball c s, ENNReal.ofReal (‖y‖ ^ (-1 : ℝ)) ∂volume := by
    dsimp [planarInvNormWeight]
    rw [setLAverage_eq, lintegral_add_left' aemeasurable_const, setLIntegral_const, one_mul,
      ENNReal.add_div, ENNReal.div_self hB0 hBtop, ← setLAverage_eq]
  have hw0_le : ⨍⁻ y in Metric.ball c s, ENNReal.ofReal (‖y‖ ^ (-1 : ℝ)) ∂volume ≤
      36 * ENNReal.ofReal (‖x‖ ^ (-1 : ℝ)) := by
    rcases lt_or_ge ‖c‖ (2 * s) with hc_lt | hc_ge
    · have hsub : Metric.ball c s ⊆ Metric.ball (0 : Euc 2) (3 * s) := fun y hy ↦ by
        rw [mem_ball, dist_zero_right]
        have hyc : ‖y - c‖ < s := by simpa [mem_ball, dist_eq_norm] using hy
        have htri : ‖y‖ ≤ ‖y - c‖ + ‖c‖ := norm_sub_rev c y ▸ norm_le_norm_sub_add y c
        linarith
      have hx_3s : ‖x‖ < 3 * s := by simpa [mem_ball, dist_zero_right] using hsub hxc
      have h1 : ⨍⁻ y in Metric.ball c s, ENNReal.ofReal (‖y‖ ^ (-1 : ℝ)) ∂volume ≤
          ENNReal.ofReal (12 * s⁻¹) := by
        rw [setLAverage_eq, hvol_B]
        refine (ENNReal.div_le_div_right ((lintegral_mono_set hsub).trans
          (lintegral_ball_zero_inv_norm_le (by positivity))) _).trans_eq ?_
        rw [← ENNReal.ofReal_div_of_pos (by positivity)]; congr 1
        field_simp [hs.ne', hω_pos.ne']; ring
      refine h1.trans ?_
      rw [show (36 : ℝ≥0∞) = ENNReal.ofReal 36 by simp, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [Real.rpow_neg_one, show 12 * s⁻¹ = 36 * (3 * s)⁻¹ by field_simp [hs.ne']; ring]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ hx_pos hx_3s.le) (by positivity)
    · have hc_pos : 0 < ‖c‖ := by linarith
      have hpt : ∀ y ∈ Metric.ball c s,
          ENNReal.ofReal (‖y‖ ^ (-1 : ℝ)) ≤ ENNReal.ofReal (2 * ‖c‖⁻¹) := fun y hy ↦ by
        have hyc : ‖c - y‖ < s := by simpa [mem_ball, dist_comm, dist_eq_norm] using hy
        have htri : ‖c‖ ≤ ‖c - y‖ + ‖y‖ := by
          simpa only [sub_add_cancel] using norm_add_le (c - y) y
        refine ENNReal.ofReal_le_ofReal ?_; rw [Real.rpow_neg_one]
        exact (inv_anti₀ (by positivity) (by linarith : ‖c‖ / 2 ≤ ‖y‖)).trans_eq
          (by field_simp [hc_pos.ne'])
      have hxc' : ‖x - c‖ < s := by simpa [mem_ball, dist_eq_norm] using hxc
      have htri_x : ‖x‖ ≤ ‖x - c‖ + ‖c‖ := by
        simpa only [sub_add_cancel] using norm_add_le (x - c) c
      have hx_hi : ‖x‖ ≤ (3 / 2 : ℝ) * ‖c‖ := by linarith
      have h1 : ⨍⁻ y in Metric.ball c s, ENNReal.ofReal (‖y‖ ^ (-1 : ℝ)) ∂volume ≤
          ENNReal.ofReal (2 * ‖c‖⁻¹) := by
        rw [setLAverage_eq]
        refine (ENNReal.div_le_div_right (setLIntegral_mono' measurableSet_ball hpt) _).trans_eq ?_
        rw [setLIntegral_const, ENNReal.mul_div_cancel_right hB0 hBtop]
      refine h1.trans ?_
      rw [show (36 : ℝ≥0∞) = ENNReal.ofReal 36 by simp, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_; rw [Real.rpow_neg_one]
      have hinv : ((3 / 2 : ℝ) * ‖c‖)⁻¹ ≤ ‖x‖⁻¹ := inv_anti₀ hx_pos hx_hi
      have h2c : 2 * ‖c‖⁻¹ = 3 * ((3 / 2 : ℝ) * ‖c‖)⁻¹ := by field_simp [hc_pos.ne']
      nlinarith [inv_pos.mpr hx_pos]
  rw [havg_add]
  calc 1 + ⨍⁻ y in Metric.ball c s, ENNReal.ofReal (‖y‖ ^ (-1 : ℝ)) ∂volume
      ≤ 36 * 1 + 36 * ENNReal.ofReal (‖x‖ ^ (-1 : ℝ)) :=
        (add_le_add_right hw0_le 1).trans (add_le_add_left (by norm_num : (1 : ℝ≥0∞) ≤ 36 * 1) _)
    _ = ((36 : ℝ≥0) : ℝ≥0∞) * planarInvNormWeight x := by simp [planarInvNormWeight, mul_add]

open scoped ContDiff in
/-- **Joint planar intended-domain non-vacuity witness on $\mathbb{R}^2$ ($n = 2$).**
There exist a degree-zero homogeneous odd rough kernel $\Omega : \mathbb{R}^2 \to \mathbb{R}$
bounded by $1$, a non-constant Muckenhoupt $A_1$ weight $w : \mathbb{R}^2 \to [0, \infty]$, and a
smooth compactly supported bump function $f : \mathbb{R}^2 \to \mathbb{R}$ with $f(0) = 1 > 0$,
$\|\Omega\|_{L^{2, \infty}(\mathbb{S}^1)} > 0$, and $w$ non-constant, jointly inhabiting every
hypothesis of all six subrepresentation and Riesz-domination theorems. -/
theorem exists_planar_rough_fractional_subrepresentation_witness :
    ∃ (Ω : EuclideanSpace ℝ (Fin 2) → ℝ)
      (w : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞)
      (f : EuclideanSpace ℝ (Fin 2) → ℝ),
      IsHomogeneousDegZero Ω ∧ (∀ y, |Ω y| ≤ 1) ∧ (∀ y, Ω (-y) = -Ω y) ∧
      ∫ θ, Ω θ.1 ∂volume.toSphere = 0 ∧
      (∃ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, Ω θ.1 ≠ 0) ∧
      MeasureTheory.MemLorentz (Ω ∘ Subtype.val) (ENNReal.ofReal (2 : ℕ)) ∞ volume.toSphere ∧
      (∀ α : ℝ, 0 < α → α < 1 → MeasureTheory.MemLorentz (Ω ∘ Subtype.val)
        (ENNReal.ofReal ((2 : ℝ) / α)) ∞ volume.toSphere) ∧
      0 < MeasureTheory.eLorentzNorm (Ω ∘ Subtype.val) 2 ∞ volume.toSphere ∧
      MeasureTheory.IsMuckenhouptOne volume w ∧ (∀ x, 1 ≤ w x) ∧
      (∃ x₁ x₂ : EuclideanSpace ℝ (Fin 2), w x₁ ≠ w x₂) ∧
      ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ (∃ K : ℝ≥0, LipschitzWith K f) ∧
      f 0 = 1 ∧ 0 < f 0 := by
  let φ : ContDiffBump (0 : Euc 2) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  have hφ_smooth : ContDiff ℝ ∞ (φ : Euc 2 → ℝ) := φ.contDiff
  have hφ_supp : HasCompactSupport (φ : Euc 2 → ℝ) := φ.hasCompactSupport
  have hφ_lip : ∃ K : ℝ≥0, LipschitzWith K (φ : Euc 2 → ℝ) :=
    ContDiff.lipschitzWith_of_hasCompactSupport hφ_supp hφ_smooth (by simp)
  have hφ0 : (φ : Euc 2 → ℝ) 0 = 1 := φ.one_of_mem_closedBall (mem_closedBall_self zero_le_one)
  let e₀ : Euc 2 := WithLp.toLp 2 ![1, 0]
  have he₀ : ‖e₀‖ = 1 := by rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [e₀]
  have hΩ_ne : ∃ θ : Metric.sphere (0 : Euc 2) 1, planarCoordKernel θ.1 ≠ 0 := by
    refine ⟨⟨e₀, by simpa using he₀⟩, ?_⟩
    rw [planarCoordKernel_apply_sphere]; simp [e₀]
  have hw_nonconst : ∃ x₁ x₂ : Euc 2, planarInvNormWeight x₁ ≠ planarInvNormWeight x₂ := by
    refine ⟨0, e₀, ?_⟩
    have hw0 : planarInvNormWeight 0 = 1 := by simp [planarInvNormWeight]
    have hwe0 : planarInvNormWeight e₀ = 2 := by
      rw [planarInvNormWeight, he₀, Real.one_rpow, ENNReal.ofReal_one]; norm_num
    rw [hw0, hwe0]; norm_num
  exact ⟨planarCoordKernel, planarInvNormWeight, φ, isHomogeneousDegZero_planarCoordKernel,
    abs_planarCoordKernel_le_one, planarCoordKernel_neg,
    integral_toSphere_planarCoordKernel_eq_zero,
    hΩ_ne, by simpa using memLorentz_planarCoordKernel_toSphere two_pos,
    fun α hα0 _ ↦ memLorentz_planarCoordKernel_toSphere (div_pos two_pos hα0),
    eLorentzNorm_planarCoordKernel_two_pos, isMuckenhouptOne_planarInvNormWeight,
    fun _ ↦ le_self_add, hw_nonconst, hφ_smooth, hφ_supp, hφ_lip, hφ0, hφ0 ▸ zero_lt_one⟩

end PlanarNonVacuityWitness

end Papers.arxiv_2406_13772

end
