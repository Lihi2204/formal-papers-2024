module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viktor Bezborodov, Tyll Krueger, Cornelia
   Pokalyuk, Piotr Szymański, Aurélien Velleret, "Inter-city infections and the role of size
   heterogeneity in containment strategies", arXiv:2402.03100 (v1),
   https://arxiv.org/abs/2402.03100v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_03100.Defs
public import Papers.arxiv_2402_03100.BranchingProjection
public import Papers.arxiv_2402_03100.SpectralAnalysis

import TauCeti.MeasureTheory.Measure.PowerBias
import TauCeti.MeasureTheory.Measure.Weighted

/-!
# Backward--Forward Spectral Duality and Non-Duality Counterexamples

This module establishes the backward--forward spectral duality under proportional containment
`(P)` and contrasts it with explicit counterexamples showing non-duality under uniform containment
`(U)` on `twoPointCityMeasure` for `arXiv:2402.03100v1` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2402_03100.bwdMeasure_proportionalThreshold_eq_fwdMeasure_swap`
* `Papers.arxiv_2402_03100.bwdRate_proportionalThreshold_eq_fwdRate_swap`
* `Papers.arxiv_2402_03100.leadingEigenmeasure_bwdP_eq_fwdP`
* `Papers.arxiv_2402_03100.leadingEigenfunction_bwdP_eq_fwdP`
* `Papers.arxiv_2402_03100.leadingEigenmeasure_bwdU_ne_fwdU_twoPoint`
* `Papers.arxiv_2402_03100.leadingEigenfunction_bwdU_ne_fwdU_twoPoint`

## Source correspondence

* `arXiv:2402.03100v1`, `JTB_Supplementary_material.tex`:
  `\label{sec_r0_spec}`, `\label{sec_eig_cent}`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2402_03100

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

noncomputable section

private lemma ae_pos_of_Iic_zero' {β : Measure ℝ} (hβ : β (Set.Iic 0) = 0) : ∀ᵐ y ∂β, 0 < y := by
  rw [ae_iff]; convert hβ using 2; ext y; exact not_lt

/-- Under strategy `(P)` (`0 < p_\vee`) and positive city sizes, backward and forward mode
measures coincide up to swapping `.inside ↔ .outside`. -/
theorem bwdMeasure_proportionalThreshold_eq_fwdMeasure_swap {β : Measure ℝ}
    (hβ0 : β (Set.Iic 0) = 0) {pVee : ℝ} (hpVee : 0 < pVee) (a b : ℝ) :
    bwdMeasure β (proportionalThreshold pVee) a b .outside = fwdMeasure β a b .inside ∧
      bwdMeasure β (proportionalThreshold pVee) a b .inside = fwdMeasure β a b .outside := by
  have hp : (Real.toNNReal pVee : ℝ≥0) ≠ 0 := by
    simp [Real.toNNReal_eq_zero, not_le.mpr hpVee]
  have hpos := ae_pos_of_Iic_zero' hβ0
  refine ⟨?_, ?_⟩
  · rw [bwdMeasure_outside, bwdOutsideMeasure_def, fwdMeasure_inside, fwdInsideMeasure_def,
      Measure.powerBias_def]
    refine (Measure.weighted_congr (hpos.mono fun y hy ↦ ?_)).trans (Measure.weighted_const_smul hp)
    dsimp only [Pi.smul_apply, smul_eq_mul]
    rw [proportionalThreshold_apply, mul_assoc,
      show y * y ^ b = y ^ (1 + b) by rw [Real.rpow_add hy, Real.rpow_one],
      Real.toNNReal_mul hpVee.le]
  · rw [bwdMeasure_inside, bwdInsideMeasure_def, fwdMeasure_outside, fwdOutsideMeasure_def,
      Measure.powerBias_def]
    refine (Measure.weighted_congr (hpos.mono fun y hy ↦ ?_)).trans (Measure.weighted_const_smul hp)
    dsimp only [Pi.smul_apply, smul_eq_mul]
    rw [proportionalThreshold_apply, mul_assoc,
      show y * y ^ (a - 1) = y ^ a by
        conv_rhs => rw [show a = 1 + (a - 1) by ring, Real.rpow_add hy, Real.rpow_one],
      Real.toNNReal_mul hpVee.le]

/-- Under strategy `(P)` and positive city sizes, backward and forward mode rates coincide pointwise
on `x > 0` up to swapping `.inside ↔ .outside`. -/
theorem bwdRate_proportionalThreshold_eq_fwdRate_swap (kB pVee a b : ℝ) {β : Measure ℝ}
    (hβ0 : β (Set.Iic 0) = 0) {x : ℝ} (hx : 0 < x) :
    bwdRate kB (proportionalThreshold pVee) a b β .outside x =
        fwdRate kB (proportionalThreshold pVee) a b β .inside x ∧
      bwdRate kB (proportionalThreshold pVee) a b β .inside x =
        fwdRate kB (proportionalThreshold pVee) a b β .outside x := by
  have hpos := ae_pos_of_Iic_zero' hβ0
  refine ⟨?_, ?_⟩
  · have hint : (∫ z, proportionalThreshold pVee z * z ^ b ∂β) = pVee * cityMoment β (1 + b) := by
      rw [cityMoment_def, ← integral_const_mul]
      refine integral_congr_ae (hpos.mono fun z hz ↦ ?_)
      dsimp only
      rw [proportionalThreshold_apply, mul_assoc, Real.rpow_add hz, Real.rpow_one]
    rw [bwdRate_outside, bwdOutsideRate_apply, fwdRate_inside, fwdInsideRate_apply,
      proportionalThreshold_apply, mul_div_cancel_right₀ pVee hx.ne', hint]
    ring
  · have hint : (∫ z, proportionalThreshold pVee z * z ^ (a - 1) ∂β) = pVee * cityMoment β a := by
      rw [cityMoment_def, ← integral_const_mul]
      refine integral_congr_ae (hpos.mono fun z hz ↦ ?_)
      dsimp only
      rw [proportionalThreshold_apply, mul_assoc]
      conv_rhs => rw [show a = 1 + (a - 1) by ring, Real.rpow_add hz, Real.rpow_one]
    rw [bwdRate_inside, bwdInsideRate_apply, fwdRate_outside, fwdOutsideRate_apply,
      proportionalThreshold_apply, hint]
    have hx1b : x * x ^ b = x ^ (1 + b) := by rw [Real.rpow_add hx, Real.rpow_one]
    linear_combination kB * pVee * cityMoment β a * hx1b.symm

private lemma isProb_fwdMeasure' {β : Measure ℝ} [IsProbabilityMeasure β] (hβ0 : β (Set.Iic 0) = 0)
    {a b : ℝ} (ha : Integrable (fun y ↦ y ^ a) β) (hb : Integrable (fun y ↦ y ^ (1 + b)) β) :
    ∀ m, IsProbabilityMeasure (fwdMeasure β a b m) := fun m ↦ by
  have hpos := ae_pos_of_Iic_zero' hβ0
  have hp : ∀ {γ : ℝ}, Integrable (fun y ↦ y ^ γ) β → IsProbabilityMeasure (β.powerBias γ) :=
    fun {γ} hγ ↦ by
      have hZ := Measure.lintegral_powerBiasWeight_eq_of_integrable (hpos.mono fun _ hy ↦ hy.le) hγ
      have hZ_pos : 0 < ∫ y, y ^ γ ∂β := by
        rw [integral_pos_iff_support_of_nonneg_ae
          (hpos.mono fun y hy ↦ (Real.rpow_pos_of_pos hy γ).le) hγ]
        have hs : (Function.support (fun y : ℝ ↦ y ^ γ) : Set ℝ) =ᵐ[β] Set.univ :=
          ae_eq_univ.mpr (hpos.mono fun y hy ↦ Function.mem_support.mpr
            (Real.rpow_pos_of_pos hy γ).ne')
        rw [measure_congr hs, measure_univ]; exact zero_lt_one
      exact Measure.isProbabilityMeasure_powerBias
        (by rw [hZ]; exact ENNReal.ofReal_pos.mpr hZ_pos)
        (by rw [hZ]; exact ENNReal.ofReal_ne_top)
  cases m
  · rw [fwdMeasure_inside, fwdInsideMeasure_def]; exact hp hb
  · rw [fwdMeasure_outside, fwdOutsideMeasure_def]; exact hp ha

private lemma transmissionMatrix_bwdP_swap {β : Measure ℝ} [IsProbabilityMeasure β]
    (hβ0 : β (Set.Iic 0) = 0) {kB pVee : ℝ} (hkB : 0 < kB) (hpVee : 0 < pVee) {a b : ℝ}
    (ha : Integrable (fun y ↦ y ^ a) β) (hb : Integrable (fun y ↦ y ^ (1 + b)) β)
    (h1ab : Integrable (fun y ↦ y ^ (1 + a + b)) β)
    (h2b : Integrable (fun y ↦ y ^ (2 + 2 * b)) β) (h2a : Integrable (fun y ↦ y ^ (2 * a)) β) :
    let Kb := bwdRate kB (proportionalThreshold pVee) a b β
    let νb := bwdMeasure β (proportionalThreshold pVee) a b
    let Kf := fwdRate kB (proportionalThreshold pVee) a b β
    let νf := fwdMeasure β a b
    let Wb := transmissionMatrix Kb νb; let Wf := transmissionMatrix Kf νf
    (∀ m₁ m₂, Integrable (Kb m₂) (νb m₁)) ∧ (∀ m₁ m₂, Integrable (Kf m₂) (νf m₁)) ∧
      (∀ m₁ m₂, 0 < Wf m₁ m₂) ∧ Wf .inside .inside = Wf .outside .outside ∧
      Wb .inside .inside = Wf .outside .outside ∧ Wb .outside .outside = Wf .inside .inside ∧
      Wb .inside .outside = Wf .outside .inside ∧ Wb .outside .inside = Wf .inside .outside := by
  have hLp : ∀ {γ : ℝ}, Integrable (fun y ↦ y ^ (1 + γ)) β →
      Integrable (fun y ↦ proportionalThreshold pVee y * y ^ γ) β := fun {γ} hγ ↦
    (hγ.const_mul pVee).congr ((ae_pos_of_Iic_zero' hβ0).mono fun y hy ↦ by
      dsimp only; rw [proportionalThreshold_apply, Real.rpow_add hy, Real.rpow_one]; ring)
  have habp := hLp (γ := a + b) (by rw [← add_assoc]; exact h1ab)
  have h2bp := hLp (γ := 1 + 2 * b)
    (by rw [show (1 : ℝ) + (1 + 2 * b) = 2 + 2 * b by ring]; exact h2b)
  have h2ap := hLp (γ := 2 * a - 1)
    (by rw [show (1 : ℝ) + (2 * a - 1) = 2 * a by ring]; exact h2a)
  have hKf_int : ∀ m₁ m₂, Integrable (fwdRate kB (proportionalThreshold pVee) a b β m₂)
      (fwdMeasure β a b m₁) := integrable_fwdRate_fwdMeasure hβ0 kB ha hb habp h2bp h2ap
  have hWf_pos : ∀ m₁ m₂, 0 < transmissionMatrix (fwdRate kB (proportionalThreshold pVee) a b β)
      (fwdMeasure β a b) m₁ m₂ :=
    transmissionMatrix_fwd_pos hβ0 hkB
      (fun _ hy ↦ by rw [proportionalThreshold_apply]; exact mul_pos hpVee hy)
      ha hb habp h2bp h2ap
  have hWf_diag := (transmissionMatrix_fwd_entries hβ0 kB (proportionalThreshold pVee) a b
    ha hb habp h2bp h2ap).2.2.2.1
  have hm := bwdMeasure_proportionalThreshold_eq_fwdMeasure_swap hβ0 hpVee a b
  have hf0 : ∀ m, fwdMeasure β a b m (Set.Iic 0) = 0 := fun m ↦ by
    cases m <;> simp [fwdMeasure_inside, fwdMeasure_outside, fwdInsideMeasure_def,
      fwdOutsideMeasure_def, Measure.powerBias_def, Measure.weighted_absolutelyContinuous hβ0]
  have hae_rate : ∀ m₁ m₂ : InfectionMode,
      (bwdRate kB (proportionalThreshold pVee) a b β m₂) =ᵐ[fwdMeasure β a b m₁]
        fwdRate kB (proportionalThreshold pVee) a b β
          (match m₂ with | .inside => .outside | .outside => .inside) := fun m₁ m₂ ↦
    (ae_pos_of_Iic_zero' (hf0 m₁)).mono fun x hx ↦ by
      have hr := bwdRate_proportionalThreshold_eq_fwdRate_swap kB pVee a b hβ0 hx
      cases m₂
      · exact hr.2
      · exact hr.1
  have hKb_int : ∀ m₁ m₂, Integrable (bwdRate kB (proportionalThreshold pVee) a b β m₂)
      (bwdMeasure β (proportionalThreshold pVee) a b m₁) := fun m₁ m₂ ↦ by
    cases m₁
    · rw [hm.2]; exact (hKf_int .outside _).congr (hae_rate .outside m₂).symm
    · rw [hm.1]; exact (hKf_int .inside _).congr (hae_rate .inside m₂).symm
  have hrate : ∀ m₁ m₂ : InfectionMode,
      (∫ x, bwdRate kB (proportionalThreshold pVee) a b β m₂ x ∂fwdMeasure β a b m₁) =
      ∫ x, fwdRate kB (proportionalThreshold pVee) a b β
        (match m₂ with | .inside => .outside | .outside => .inside) x ∂fwdMeasure β a b m₁ :=
    fun m₁ m₂ ↦ integral_congr_ae (hae_rate m₁ m₂)
  refine ⟨hKb_int, hKf_int, hWf_pos, hWf_diag, ?_, ?_, ?_, ?_⟩ <;>
  · rw [transmissionMatrix_apply, transmissionMatrix_apply]
    first | rw [hm.2, hrate] | rw [hm.1, hrate]

/-- Under proportional containment `(P)` (`0 < k_B`, `0 < p_\vee`), the backward and forward leading
probability eigenmeasures are genuine probability measures and coincide identically. -/
theorem leadingEigenmeasure_bwdP_eq_fwdP {β : Measure ℝ} [IsProbabilityMeasure β]
    (hβ0 : β (Set.Iic 0) = 0) {kB pVee : ℝ} (hkB : 0 < kB) (hpVee : 0 < pVee) {a b : ℝ}
    (ha : Integrable (fun y ↦ y ^ a) β) (hb : Integrable (fun y ↦ y ^ (1 + b)) β)
    (h1ab : Integrable (fun y ↦ y ^ (1 + a + b)) β)
    (h2b : Integrable (fun y ↦ y ^ (2 + 2 * b)) β) (h2a : Integrable (fun y ↦ y ^ (2 * a)) β) :
    let Kb := bwdRate kB (proportionalThreshold pVee) a b β
    let νb := bwdMeasure β (proportionalThreshold pVee) a b
    let Kf := fwdRate kB (proportionalThreshold pVee) a b β
    let νf := fwdMeasure β a b
    IsProbabilityMeasure (leadingEigenmeasure Kb νb) ∧
      IsProbabilityMeasure (leadingEigenmeasure Kf νf) ∧
      leadingEigenmeasure Kb νb = leadingEigenmeasure Kf νf := by
  rcases transmissionMatrix_bwdP_swap hβ0 hkB hpVee ha hb h1ab h2b h2a with
    ⟨-, hKf_int, hWf_pos, hWf_diag, -, -, hIO, hOI⟩
  have : ∀ m, IsProbabilityMeasure (fwdMeasure β a b m) := isProb_fwdMeasure' hβ0 ha hb
  have hf0 : ∀ m, fwdMeasure β a b m (Set.Iic 0) = 0 := fun m ↦ by
    cases m <;> simp [fwdMeasure_inside, fwdMeasure_outside, fwdInsideMeasure_def,
      fwdOutsideMeasure_def, Measure.powerBias_def, Measure.weighted_absolutelyContinuous hβ0]
  have hpos := ae_pos_of_Iic_zero' hβ0
  have hZa_nn : 0 ≤ cityMoment β a := by
    rw [cityMoment_def]
    exact integral_nonneg_of_ae (hpos.mono fun y hy ↦ (Real.rpow_pos_of_pos hy a).le)
  have hZb_nn : 0 ≤ cityMoment β (1 + b) := by
    rw [cityMoment_def]
    exact integral_nonneg_of_ae (hpos.mono fun y hy ↦ (Real.rpow_pos_of_pos hy _).le)
  have hKf_nn : ∀ m₁ m₂,
      0 ≤ᵐ[fwdMeasure β a b m₁] fwdRate kB (proportionalThreshold pVee) a b β m₂ :=
    fun m₁ m₂ ↦ (ae_pos_of_Iic_zero' (hf0 m₁)).mono fun y hy ↦ by
      cases m₂ <;> simp only [fwdRate_inside, fwdRate_outside, fwdInsideRate_apply,
        fwdOutsideRate_apply, proportionalThreshold_apply]
      · exact mul_nonneg (mul_nonneg (mul_nonneg hkB.le
            (div_nonneg (mul_nonneg hpVee.le hy.le) hy.le))
          (Real.rpow_pos_of_pos hy _).le) hZb_nn
      · exact mul_nonneg (mul_nonneg (mul_nonneg hkB.le (mul_nonneg hpVee.le hy.le))
          (Real.rpow_pos_of_pos hy _).le) hZa_nn
  have hprob_f : IsProbabilityMeasure (leadingEigenmeasure
      (fwdRate kB (proportionalThreshold pVee) a b β) (fwdMeasure β a b)) :=
    (leadingEigenmeasure_spec hKf_nn hKf_int hWf_pos hWf_diag).1
  have hm := bwdMeasure_proportionalThreshold_eq_fwdMeasure_swap hβ0 hpVee a b
  have hqI : q0Vec (transmissionMatrix (bwdRate kB (proportionalThreshold pVee) a b β)
      (bwdMeasure β (proportionalThreshold pVee) a b)) .inside =
      q0Vec (transmissionMatrix (fwdRate kB (proportionalThreshold pVee) a b β)
        (fwdMeasure β a b)) .outside := by
    simp only [q0Vec_inside, q0Vec_outside]
    rw [hOI, hIO, add_comm (Real.sqrt _)]
  have hqO : q0Vec (transmissionMatrix (bwdRate kB (proportionalThreshold pVee) a b β)
      (bwdMeasure β (proportionalThreshold pVee) a b)) .outside =
      q0Vec (transmissionMatrix (fwdRate kB (proportionalThreshold pVee) a b β)
        (fwdMeasure β a b)) .inside := by
    simp only [q0Vec_inside, q0Vec_outside]
    rw [hOI, hIO, add_comm (Real.sqrt _)]
  have heq : leadingEigenmeasure (bwdRate kB (proportionalThreshold pVee) a b β)
        (bwdMeasure β (proportionalThreshold pVee) a b) =
      leadingEigenmeasure (fwdRate kB (proportionalThreshold pVee) a b β) (fwdMeasure β a b) := by
    rw [leadingEigenmeasure_def, leadingEigenmeasure_def, hqI, hqO, hm.2, hm.1, add_comm]
  exact ⟨heq ▸ hprob_f, hprob_f, heq⟩

/-- Under proportional containment `(P)` (`0 < k_B`, `0 < p_\vee`), the backward and forward leading
eigenfunctions are positive and coincide at every positive city size `x > 0`. -/
theorem leadingEigenfunction_bwdP_eq_fwdP {β : Measure ℝ} [IsProbabilityMeasure β]
    (hβ0 : β (Set.Iic 0) = 0) {kB pVee : ℝ} (hkB : 0 < kB) (hpVee : 0 < pVee) {a b : ℝ}
    (ha : Integrable (fun y ↦ y ^ a) β) (hb : Integrable (fun y ↦ y ^ (1 + b)) β)
    (h1ab : Integrable (fun y ↦ y ^ (1 + a + b)) β)
    (h2b : Integrable (fun y ↦ y ^ (2 + 2 * b)) β) (h2a : Integrable (fun y ↦ y ^ (2 * a)) β)
    {x : ℝ} (hx : 0 < x) :
    let Kb := bwdRate kB (proportionalThreshold pVee) a b β
    let νb := bwdMeasure β (proportionalThreshold pVee) a b
    let Kf := fwdRate kB (proportionalThreshold pVee) a b β
    let νf := fwdMeasure β a b
    0 < dominantEigenvalue (transmissionMatrix Kb νb) ∧
      0 < dominantEigenvalue (transmissionMatrix Kf νf) ∧
      0 < leadingEigenfunction Kb νb x ∧ 0 < leadingEigenfunction Kf νf x ∧
      leadingEigenfunction Kb νb x = leadingEigenfunction Kf νf x := by
  rcases transmissionMatrix_bwdP_swap hβ0 hkB hpVee ha hb h1ab h2b h2a with
    ⟨-, hKf_int, hWf_pos, hWf_diag, hII, hOO, hIO, hOI⟩
  have hmL : Measurable (proportionalThreshold pVee) := by
    rw [proportionalThreshold_def]; exact measurable_const.mul measurable_id
  have hKm : ∀ m, Measurable (fwdRate kB (proportionalThreshold pVee) a b β m) := fun m ↦ by
    cases m
    · rw [fwdRate_inside, fwdInsideRate_def]; exact ((measurable_const.mul
        (hmL.div measurable_id)).mul (measurable_id.pow_const a)).mul measurable_const
    · rw [fwdRate_outside, fwdOutsideRate_def]; exact ((measurable_const.mul hmL).mul
        (measurable_id.pow_const b)).mul measurable_const
  have hpos := ae_pos_of_Iic_zero' hβ0
  have hcm_pos : ∀ {γ : ℝ}, Integrable (fun y ↦ y ^ γ) β → 0 < cityMoment β γ := fun {γ} hγ ↦ by
    rw [cityMoment_def, integral_pos_iff_support_of_nonneg_ae
      (hpos.mono fun y hy ↦ (Real.rpow_pos_of_pos hy γ).le) hγ]
    have hs : (Function.support (fun y : ℝ ↦ y ^ γ) : Set ℝ) =ᵐ[β] Set.univ :=
      ae_eq_univ.mpr (hpos.mono fun y hy ↦ Function.mem_support.mpr (Real.rpow_pos_of_pos hy γ).ne')
    rw [measure_congr hs, measure_univ]; exact zero_lt_one
  have hKfI : 0 < fwdRate kB (proportionalThreshold pVee) a b β .inside x := by
    rw [fwdRate_inside, fwdInsideRate_apply, proportionalThreshold_apply]
    exact mul_pos (mul_pos (mul_pos hkB (div_pos (mul_pos hpVee hx) hx))
      (Real.rpow_pos_of_pos hx _)) (hcm_pos hb)
  have hKfO : 0 < fwdRate kB (proportionalThreshold pVee) a b β .outside x := by
    rw [fwdRate_outside, fwdOutsideRate_apply, proportionalThreshold_apply]
    exact mul_pos (mul_pos (mul_pos hkB (mul_pos hpVee hx))
      (Real.rpow_pos_of_pos hx _)) (hcm_pos ha)
  have hdom_f_pos : 0 < dominantEigenvalue (transmissionMatrix
      (fwdRate kB (proportionalThreshold pVee) a b β) (fwdMeasure β a b)) :=
    (dominantEigenvalue_pos_and_spectralRadius hWf_pos hWf_diag).1
  have hhf_pos : 0 < leadingEigenfunction (fwdRate kB (proportionalThreshold pVee) a b β)
      (fwdMeasure β a b) x :=
    (leadingEigenfunction_spec hKm hKf_int hWf_pos hWf_diag).2.1 x hKfI hKfO
  have hr := bwdRate_proportionalThreshold_eq_fwdRate_swap kB pVee a b hβ0 hx
  have hdom : dominantEigenvalue (transmissionMatrix (bwdRate kB (proportionalThreshold pVee) a b β)
        (bwdMeasure β (proportionalThreshold pVee) a b)) =
      dominantEigenvalue (transmissionMatrix (fwdRate kB (proportionalThreshold pVee) a b β)
        (fwdMeasure β a b)) := by
    rw [dominantEigenvalue_def, dominantEigenvalue_def, hII, hOO, hIO, hOI]
    congr 1
    · ring
    · congr 1; ring
  have hhI : h0Vec (transmissionMatrix (bwdRate kB (proportionalThreshold pVee) a b β)
      (bwdMeasure β (proportionalThreshold pVee) a b)) .inside =
      h0Vec (transmissionMatrix (fwdRate kB (proportionalThreshold pVee) a b β)
        (fwdMeasure β a b)) .outside := by
    simp only [h0Vec_inside, h0Vec_outside]
    rw [hOI, hIO, add_comm (Real.sqrt _)]
  have hhO : h0Vec (transmissionMatrix (bwdRate kB (proportionalThreshold pVee) a b β)
      (bwdMeasure β (proportionalThreshold pVee) a b)) .outside =
      h0Vec (transmissionMatrix (fwdRate kB (proportionalThreshold pVee) a b β)
        (fwdMeasure β a b)) .inside := by
    simp only [h0Vec_inside, h0Vec_outside]
    rw [hOI, hIO, add_comm (Real.sqrt _)]
  have heq : leadingEigenfunction (bwdRate kB (proportionalThreshold pVee) a b β)
        (bwdMeasure β (proportionalThreshold pVee) a b) x =
      leadingEigenfunction (fwdRate kB (proportionalThreshold pVee) a b β)
        (fwdMeasure β a b) x := by
    rw [leadingEigenfunction_apply, leadingEigenfunction_apply, hhI, hhO, hdom, hr.2, hr.1,
      add_comm]
  exact ⟨hdom.symm ▸ hdom_f_pos, hdom_f_pos, heq.symm ▸ hhf_pos, hhf_pos, heq⟩

private lemma twoPoint_integral (f : ℝ → ℝ) :
    ∫ x, f x ∂twoPointCityMeasure = 2⁻¹ * f 1 + 2⁻¹ * f 2 := by
  have hne : (2⁻¹ : ℝ≥0∞) ≠ ⊤ := ENNReal.inv_ne_top.mpr two_ne_zero
  rw [twoPointCityMeasure_def,
    integral_add_measure ((integrable_dirac (by simp)).smul_measure hne)
      ((integrable_dirac (by simp)).smul_measure hne),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  simp [ENNReal.toReal_inv]

private lemma twoPoint_Iic_zero : twoPointCityMeasure (Set.Iic 0) = 0 := by
  rw [twoPointCityMeasure_def]
  simp [Measure.dirac_apply' _ measurableSet_Iic]

private lemma twoPoint_integrable (f : ℝ → ℝ) : Integrable f twoPointCityMeasure := by
  have hne : (2⁻¹ : ℝ≥0∞) ≠ ⊤ := ENNReal.inv_ne_top.mpr two_ne_zero
  rw [twoPointCityMeasure_def]
  exact ((integrable_dirac (by simp)).smul_measure hne).add_measure
    ((integrable_dirac (by simp)).smul_measure hne)

/-- Non-duality counterexample for QSDs / leading eigenmeasures under uniform containment `(U)` on
`twoPointCityMeasure` with `kB = 1`, `lVee = 1`, `a = 2`, `b = 0`:
`(leadingEigenmeasure bwd).real {2} < 2 / 3 < (leadingEigenmeasure fwd).real {2}`. -/
theorem leadingEigenmeasure_bwdU_ne_fwdU_twoPoint :
    let Kb := bwdRate 1 (uniformThreshold 1) 2 0 twoPointCityMeasure
    let νb := bwdMeasure twoPointCityMeasure (uniformThreshold 1) 2 0
    let Kf := fwdRate 1 (uniformThreshold 1) 2 0 twoPointCityMeasure
    let νf := fwdMeasure twoPointCityMeasure 2 0
    (leadingEigenmeasure Kb νb).real {2} < 2 / 3 ∧
      2 / 3 < (leadingEigenmeasure Kf νf).real {2} ∧
      leadingEigenmeasure Kb νb ≠ leadingEigenmeasure Kf νf := by
  let Kb := bwdRate 1 (uniformThreshold 1) 2 0 twoPointCityMeasure
  let νb := bwdMeasure twoPointCityMeasure (uniformThreshold 1) 2 0
  let Kf := fwdRate 1 (uniformThreshold 1) 2 0 twoPointCityMeasure
  let νf := fwdMeasure twoPointCityMeasure 2 0
  have hint := twoPoint_integrable
  have hm0 : cityMoment twoPointCityMeasure 0 = 1 := cityMoment_zero twoPointCityMeasure
  have hm1 : cityMoment twoPointCityMeasure 1 = 3 / 2 := by
    rw [cityMoment_def, twoPoint_integral]; norm_num
  have hm2 : cityMoment twoPointCityMeasure 2 = 5 / 2 := by
    rw [cityMoment_def, twoPoint_integral]; norm_num
  have hm3 : cityMoment twoPointCityMeasure 3 = 9 / 2 := by
    rw [cityMoment_def, twoPoint_integral]; norm_num
  have hm1' : ∫ x : ℝ, x ^ (1 : ℝ) ∂twoPointCityMeasure = 3 / 2 := by
    simpa [cityMoment_def] using hm1
  have hm2' : ∫ x : ℝ, x ^ (2 : ℝ) ∂twoPointCityMeasure = 5 / 2 := by
    simpa [cityMoment_def] using hm2
  have hm3' : ∫ x : ℝ, x ^ (3 : ℝ) ∂twoPointCityMeasure = 9 / 2 := by
    simpa [cityMoment_def] using hm3
  have hνf_pos : ∀ m, IsProbabilityMeasure (νf m) := fun m ↦ by
    cases m
    · dsimp [νf]
      rw [fwdMeasure_inside, fwdInsideMeasure_def, show (1 + (0 : ℝ)) = 1 by ring]
      have hZ := Measure.lintegral_powerBiasWeight_eq_of_integrable
        ((ae_pos_of_Iic_zero' twoPoint_Iic_zero).mono fun _ hy ↦ hy.le)
        (hint (fun y ↦ y ^ (1 : ℝ)))
      refine Measure.isProbabilityMeasure_powerBias ?_ (by rw [hZ]; exact ENNReal.ofReal_ne_top)
      rw [hZ, ← cityMoment_def, hm1]; exact ENNReal.ofReal_pos.mpr (by norm_num)
    · dsimp [νf]
      rw [fwdMeasure_outside, fwdOutsideMeasure_def]
      have hZ := Measure.lintegral_powerBiasWeight_eq_of_integrable
        ((ae_pos_of_Iic_zero' twoPoint_Iic_zero).mono fun _ hy ↦ hy.le)
        (hint (fun y ↦ y ^ (2 : ℝ)))
      refine Measure.isProbabilityMeasure_powerBias ?_ (by rw [hZ]; exact ENNReal.ofReal_ne_top)
      rw [hZ, ← cityMoment_def, hm2]; exact ENNReal.ofReal_pos.mpr (by norm_num)
  have hWf_pos : ∀ m₁ m₂, 0 < transmissionMatrix Kf νf m₁ m₂ :=
    transmissionMatrix_fwd_pos twoPoint_Iic_zero zero_lt_one (fun _ _ ↦ by simp)
      (hint _) (hint _) (hint _) (hint _) (hint _)
  have hWf_diag := (transmissionMatrix_fwd_entries twoPoint_Iic_zero 1 (uniformThreshold 1) 2 0
    (hint _) (hint _) (hint _) (hint _) (hint _)).2.2.2.1
  rcases q0Vec_spec hWf_diag (hWf_pos .inside .outside) (hWf_pos .outside .inside) with
    ⟨hqf_pos, hqf_sum, -, -⟩
  have hνb_O : νb .outside = twoPointCityMeasure := by
    dsimp [νb]; rw [bwdMeasure_outside, bwdOutsideMeasure_def]
    calc twoPointCityMeasure.weighted (fun y ↦ Real.toNNReal (uniformThreshold 1 y * y ^ (0 : ℝ)))
        = twoPointCityMeasure.weighted 1 := Measure.weighted_congr (Eventually.of_forall fun y ↦ by
            simp [uniformThreshold_apply])
      _ = twoPointCityMeasure := Measure.weighted_one twoPointCityMeasure
  have hνb_I : νb .inside = twoPointCityMeasure.powerBias 1 := by
    dsimp [νb]; rw [bwdMeasure_inside, bwdInsideMeasure_def, Measure.powerBias_def]
    refine Measure.weighted_congr (Eventually.of_forall fun y ↦ by
      simp [uniformThreshold_apply, show (2 - 1 : ℝ) = 1 by norm_num])
  have hνf_I : νf .inside = twoPointCityMeasure.powerBias 1 := by
    dsimp [νf]; rw [fwdMeasure_inside, fwdInsideMeasure_def]; norm_num
  have hνf_O : νf .outside = twoPointCityMeasure.powerBias 2 := by
    dsimp [νf]; rw [fwdMeasure_outside, fwdOutsideMeasure_def]
  have hpb_two : ∀ q : ℝ, 0 < cityMoment twoPointCityMeasure q →
      (twoPointCityMeasure.powerBias q).real {2} =
        2⁻¹ * (2 ^ q) / cityMoment twoPointCityMeasure q := fun q hq ↦ by
    have hZ := Measure.lintegral_powerBiasWeight_eq_of_integrable
      ((ae_pos_of_Iic_zero' twoPoint_Iic_zero).mono fun _ hy ↦ hy.le) (hint (fun y ↦ y ^ q))
    simp_rw [ENNReal.ofNNReal_toNNReal] at hZ
    have hind : ({2} : Set ℝ).indicator (fun x : ℝ ↦ ENNReal.ofReal (x ^ q)) =
        fun x ↦ ENNReal.ofReal (({2} : Set ℝ).indicator (fun y ↦ y ^ q) x) := by
      ext x; by_cases hx : x = 2 <;> simp [hx]
    rw [measureReal_def, Measure.powerBias_apply _ _ (measurableSet_singleton 2),
      hZ, ← cityMoment_def, ← lintegral_indicator (measurableSet_singleton 2), hind,
      ← ofReal_integral_eq_lintegral_ofReal
        ((hint _).indicator (measurableSet_singleton 2))
        (Eventually.of_forall (Set.indicator_nonneg fun y hy ↦ by
          rw [Set.mem_singleton_iff.mp hy]; positivity))]
    have hset : ∫ x, ({2} : Set ℝ).indicator (fun y : ℝ ↦ y ^ q) x ∂twoPointCityMeasure =
        2⁻¹ * (2 : ℝ) ^ q := by
      rw [twoPoint_integral]; simp
    rw [hset, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal hq.le,
      ENNReal.toReal_ofReal (by positivity), inv_mul_eq_div]
  have hpb1 : (twoPointCityMeasure.powerBias 1).real {2} = 2 / 3 := by
    rw [hpb_two 1 (by rw [hm1]; norm_num), hm1]; norm_num
  have hpb2 : (twoPointCityMeasure.powerBias 2).real {2} = 4 / 5 := by
    rw [hpb_two 2 (by rw [hm2]; norm_num), hm2]; norm_num
  have htp2 : twoPointCityMeasure.real {2} = 1 / 2 := by
    rw [measureReal_def, twoPointCityMeasure_def]
    simp [ENNReal.toReal_inv]
  have hWb_entries : transmissionMatrix Kb νb .inside .inside = 5 / 2 ∧
      transmissionMatrix Kb νb .outside .outside = 5 / 2 ∧
      transmissionMatrix Kb νb .inside .outside = 3 ∧
      transmissionMatrix Kb νb .outside .inside = 9 / 4 := by
    have hKb_I : ∀ x, Kb .inside x = 3 / 2 * x := fun x ↦ by
      dsimp [Kb]
      rw [bwdRate_inside, bwdInsideRate_apply]
      have ha : ∫ z, uniformThreshold 1 z * z ^ (2 - 1 : ℝ) ∂twoPointCityMeasure = 3 / 2 := by
        simpa [uniformThreshold_apply, show (2 - 1 : ℝ) = 1 by norm_num, cityMoment_def] using hm1
      rw [ha]; simp; ring
    have hKb_O : ∀ x, Kb .outside x = x ^ (2 : ℝ) := fun x ↦ by
      dsimp [Kb]
      rw [bwdRate_outside, bwdOutsideRate_apply]
      have hb : ∫ z, uniformThreshold 1 z * z ^ (0 : ℝ) ∂twoPointCityMeasure = 1 := by
        simp [uniformThreshold_apply]
      rw [hb]; ring
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [transmissionMatrix_apply, hνb_I]
      simp_rw [hKb_I]
      rw [integral_const_mul]
      have h1 := Measure.integral_rpow_powerBias (μ := twoPointCityMeasure) (q := 1) (r := 1)
        (ae_pos_of_Iic_zero' twoPoint_Iic_zero)
      rw [show (1 : ℝ) + 1 = 2 by norm_num, hm2', hm1'] at h1
      simp_rw [Real.rpow_one] at h1
      rw [h1]; norm_num
    · rw [transmissionMatrix_apply, hνb_O]
      simp_rw [hKb_O, hm2']
    · rw [transmissionMatrix_apply, hνb_I]
      simp_rw [hKb_O]
      have h1 := Measure.integral_rpow_powerBias (μ := twoPointCityMeasure) (q := 1) (r := 2)
        (ae_pos_of_Iic_zero' twoPoint_Iic_zero)
      rw [show (1 : ℝ) + 2 = 3 by norm_num, hm3', hm1'] at h1
      rw [h1]; norm_num
    · rw [transmissionMatrix_apply, hνb_O]
      simp_rw [hKb_I]
      rw [integral_const_mul]
      have h1 : ∫ x : ℝ, x ∂twoPointCityMeasure = 3 / 2 := by
        simpa [cityMoment_def] using hm1
      rw [h1]; norm_num
  have hqb_diag : transmissionMatrix Kb νb .inside .inside =
      transmissionMatrix Kb νb .outside .outside := hWb_entries.1.trans hWb_entries.2.1.symm
  rcases q0Vec_spec hqb_diag (by rw [hWb_entries.2.2.1]; norm_num)
    (by rw [hWb_entries.2.2.2]; norm_num) with ⟨hqb_pos, hqb_sum, -, -⟩
  have : IsProbabilityMeasure (twoPointCityMeasure.powerBias 1) := by
    rw [← hνf_I]; exact hνf_pos .inside
  have heval_b : (leadingEigenmeasure Kb νb).real {2} =
      q0Vec (transmissionMatrix Kb νb) .inside * (2 / 3) +
        q0Vec (transmissionMatrix Kb νb) .outside * (1 / 2) := by
    rw [leadingEigenmeasure_def, measureReal_def, add_apply, smul_apply, smul_apply,
      smul_eq_mul, smul_eq_mul, hνb_I, hνb_O,
      ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (hqb_pos .inside).le,
      ENNReal.toReal_ofReal (hqb_pos .outside).le,
      ← measureReal_def, ← measureReal_def, hpb1, htp2]
  have heval_f : (leadingEigenmeasure Kf νf).real {2} =
      q0Vec (transmissionMatrix Kf νf) .inside * (2 / 3) +
        q0Vec (transmissionMatrix Kf νf) .outside * (4 / 5) := by
    rw [leadingEigenmeasure_def, measureReal_def, add_apply, smul_apply, smul_apply,
      smul_eq_mul, smul_eq_mul,
      ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (hqf_pos .inside).le,
      ENNReal.toReal_ofReal (hqf_pos .outside).le,
      ← measureReal_def, ← measureReal_def, hνf_I, hνf_O, hpb1, hpb2]
  have hb_lt : (leadingEigenmeasure Kb νb).real {2} < 2 / 3 := by
    rw [heval_b]; nlinarith [hqb_pos .outside]
  have hf_gt : 2 / 3 < (leadingEigenmeasure Kf νf).real {2} := by
    rw [heval_f]; nlinarith [hqf_pos .outside]
  refine ⟨hb_lt, hf_gt, fun heq ↦ ?_⟩
  rw [heq] at hb_lt
  linarith

/-- Non-duality counterexample for leading eigenfunctions under uniform containment `(U)` on
`twoPointCityMeasure` with `kB = 1`, `lVee = 1`, `a = 2`, `b = 0`: the forward leading
eigenfunction is affine (`f(3) - 2 f(2) + f(1) = 0`) whereas the backward leading eigenfunction has
strictly positive quadratic curvature (`f(3) - 2 f(2) + f(1) > 0`). -/
theorem leadingEigenfunction_bwdU_ne_fwdU_twoPoint :
    let Kb := bwdRate 1 (uniformThreshold 1) 2 0 twoPointCityMeasure
    let νb := bwdMeasure twoPointCityMeasure (uniformThreshold 1) 2 0
    let Kf := fwdRate 1 (uniformThreshold 1) 2 0 twoPointCityMeasure
    let νf := fwdMeasure twoPointCityMeasure 2 0
    (leadingEigenfunction Kf νf 3 - 2 * leadingEigenfunction Kf νf 2 +
        leadingEigenfunction Kf νf 1 = 0) ∧
      (0 < leadingEigenfunction Kb νb 3 - 2 * leadingEigenfunction Kb νb 2 +
        leadingEigenfunction Kb νb 1) ∧
      leadingEigenfunction Kb νb ≠ leadingEigenfunction Kf νf := by
  let Kb := bwdRate 1 (uniformThreshold 1) 2 0 twoPointCityMeasure
  let νb := bwdMeasure twoPointCityMeasure (uniformThreshold 1) 2 0
  let Kf := fwdRate 1 (uniformThreshold 1) 2 0 twoPointCityMeasure
  let νf := fwdMeasure twoPointCityMeasure 2 0
  have hint := twoPoint_integrable
  have hm0 : cityMoment twoPointCityMeasure 0 = 1 := cityMoment_zero twoPointCityMeasure
  have hm1 : cityMoment twoPointCityMeasure 1 = 3 / 2 := by
    rw [cityMoment_def, twoPoint_integral]; norm_num
  have hm2 : cityMoment twoPointCityMeasure 2 = 5 / 2 := by
    rw [cityMoment_def, twoPoint_integral]; norm_num
  have hm3 : cityMoment twoPointCityMeasure 3 = 9 / 2 := by
    rw [cityMoment_def, twoPoint_integral]; norm_num
  have hm1' : ∫ x : ℝ, x ^ (1 : ℝ) ∂twoPointCityMeasure = 3 / 2 := by
    simpa [cityMoment_def] using hm1
  have hm2' : ∫ x : ℝ, x ^ (2 : ℝ) ∂twoPointCityMeasure = 5 / 2 := by
    simpa [cityMoment_def] using hm2
  have hm3' : ∫ x : ℝ, x ^ (3 : ℝ) ∂twoPointCityMeasure = 9 / 2 := by
    simpa [cityMoment_def] using hm3
  have hKb_I : ∀ x, Kb .inside x = 3 / 2 * x := fun x ↦ by
    dsimp [Kb]
    rw [bwdRate_inside, bwdInsideRate_apply]
    have ha : ∫ z, uniformThreshold 1 z * z ^ (2 - 1 : ℝ) ∂twoPointCityMeasure = 3 / 2 := by
      simpa [uniformThreshold_apply, show (2 - 1 : ℝ) = 1 by norm_num, cityMoment_def] using hm1
    rw [ha]; simp; ring
  have hKb_O : ∀ x, Kb .outside x = x ^ (2 : ℝ) := fun x ↦ by
    dsimp [Kb]
    rw [bwdRate_outside, bwdOutsideRate_apply]
    have hb : ∫ z, uniformThreshold 1 z * z ^ (0 : ℝ) ∂twoPointCityMeasure = 1 := by
      simp [uniformThreshold_apply]
    rw [hb]; ring
  have hKf_I : ∀ x > 0, Kf .inside x = 3 / 2 * x := fun x hx ↦ by
    dsimp [Kf]
    rw [fwdRate_inside, fwdInsideRate_apply, uniformThreshold_apply]
    have h1 : cityMoment twoPointCityMeasure (1 + (0 : ℝ)) = 3 / 2 := by simpa using hm1
    rw [h1, Real.rpow_two]; field_simp [hx.ne']
  have hKf_O : ∀ x, Kf .outside x = 5 / 2 := fun x ↦ by
    dsimp [Kf]
    rw [fwdRate_outside, fwdOutsideRate_apply, uniformThreshold_apply, hm2]; simp
  have hνb_O : νb .outside = twoPointCityMeasure := by
    dsimp [νb]; rw [bwdMeasure_outside, bwdOutsideMeasure_def]
    calc twoPointCityMeasure.weighted (fun y ↦ Real.toNNReal (uniformThreshold 1 y * y ^ (0 : ℝ)))
        = twoPointCityMeasure.weighted 1 := Measure.weighted_congr (Eventually.of_forall fun y ↦ by
            simp [uniformThreshold_apply])
      _ = twoPointCityMeasure := Measure.weighted_one twoPointCityMeasure
  have hνb_I : νb .inside = twoPointCityMeasure.powerBias 1 := by
    dsimp [νb]; rw [bwdMeasure_inside, bwdInsideMeasure_def, Measure.powerBias_def]
    exact Measure.weighted_congr (Eventually.of_forall fun y ↦ by
      simp [uniformThreshold_apply, show (2 - 1 : ℝ) = 1 by norm_num])
  have hWb_entries : transmissionMatrix Kb νb .inside .inside = 5 / 2 ∧
      transmissionMatrix Kb νb .outside .outside = 5 / 2 ∧
      transmissionMatrix Kb νb .inside .outside = 3 ∧
      transmissionMatrix Kb νb .outside .inside = 9 / 4 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [transmissionMatrix_apply, hνb_I]
      simp_rw [hKb_I]
      rw [integral_const_mul]
      have h1 := Measure.integral_rpow_powerBias (μ := twoPointCityMeasure) (q := 1) (r := 1)
        (ae_pos_of_Iic_zero' twoPoint_Iic_zero)
      rw [show (1 : ℝ) + 1 = 2 by norm_num, hm2', hm1'] at h1
      simp_rw [Real.rpow_one] at h1
      rw [h1]; norm_num
    · rw [transmissionMatrix_apply, hνb_O]
      simp_rw [hKb_O, hm2']
    · rw [transmissionMatrix_apply, hνb_I]
      simp_rw [hKb_O]
      have h1 := Measure.integral_rpow_powerBias (μ := twoPointCityMeasure) (q := 1) (r := 2)
        (ae_pos_of_Iic_zero' twoPoint_Iic_zero)
      rw [show (1 : ℝ) + 2 = 3 by norm_num, hm3', hm1'] at h1
      rw [h1]; norm_num
    · rw [transmissionMatrix_apply, hνb_O]
      simp_rw [hKb_I]
      rw [integral_const_mul]
      have h1 : ∫ x : ℝ, x ∂twoPointCityMeasure = 3 / 2 := by
        simpa [cityMoment_def] using hm1
      rw [h1]; norm_num
  have hWb_diag : transmissionMatrix Kb νb .inside .inside =
      transmissionMatrix Kb νb .outside .outside := hWb_entries.1.trans hWb_entries.2.1.symm
  have hWb_pos : ∀ m₁ m₂, 0 < transmissionMatrix Kb νb m₁ m₂ := fun m₁ m₂ ↦ by
    cases m₁ <;> cases m₂
    · rw [hWb_entries.1]; norm_num
    · rw [hWb_entries.2.2.1]; norm_num
    · rw [hWb_entries.2.2.2]; norm_num
    · rw [hWb_entries.2.1]; norm_num
  rcases h0Vec_spec hWb_diag (hWb_pos .inside .outside) (hWb_pos .outside .inside) with
    ⟨hhb_pos, -, -⟩
  have hdom_b : 0 < dominantEigenvalue (transmissionMatrix Kb νb) :=
    (dominantEigenvalue_pos_and_spectralRadius hWb_pos hWb_diag).1
  have hf_curv : leadingEigenfunction Kf νf 3 - 2 * leadingEigenfunction Kf νf 2 +
      leadingEigenfunction Kf νf 1 = 0 := by
    simp only [leadingEigenfunction_apply, hKf_I _ (by norm_num : (0 : ℝ) < 3),
      hKf_I _ (by norm_num : (0 : ℝ) < 2), hKf_I _ (by norm_num : (0 : ℝ) < 1), hKf_O]
    ring
  have hb_curv : leadingEigenfunction Kb νb 3 - 2 * leadingEigenfunction Kb νb 2 +
      leadingEigenfunction Kb νb 1 =
      2 * (h0Vec (transmissionMatrix Kb νb) .outside /
        dominantEigenvalue (transmissionMatrix Kb νb)) := by
    simp only [leadingEigenfunction_apply, hKb_I, hKb_O]
    ring
  have hb_pos : 0 < leadingEigenfunction Kb νb 3 - 2 * leadingEigenfunction Kb νb 2 +
      leadingEigenfunction Kb νb 1 := by
    rw [hb_curv]; exact mul_pos two_pos (div_pos (hhb_pos .outside) hdom_b)
  refine ⟨hf_curv, hb_pos, fun heq ↦ ?_⟩
  rw [heq, hf_curv] at hb_pos
  exact lt_irrefl _ hb_pos

end

end Papers.arxiv_2402_03100
