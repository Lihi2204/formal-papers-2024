module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaogao Feng, Ruyue Tang, Ting Peng,
   "The extremal problem for weighted combined energy and the generalization of Nitsche inequality",
   arXiv:2401.09948 (staged source, 2024-01-18), https://arxiv.org/abs/2401.09948.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_09948.Uniqueness

/-!
# Critical-Exponent Rotational Uniqueness for Weighted Combined Energy (`λ = 1`)

This module formalizes the uniqueness-up-to-rotation characterization for Theorem 1.1(`II`)
(`λ = 1`) of Xiaogao Feng, Ruyue Tang, and Ting Peng, *The extremal problem for weighted combined
energy and the generalization of Nitsche inequality* (`arXiv:2401.09948`, staged source 2024-01-18).

All declarations live in `namespace Papers.arxiv_2401_09948`.

## Main declarations

* `eqOn_rotate_logPowerExtremal_of_weightedCombinedEnergy_one_eq`: any finite-energy annulus
  homeomorphism achieving the minimum `𝔼_1[h]` coincides with a rotation
  `z ↦ exp(β * I) * logPowerExtremal r R z` throughout `closedAnnulusZero 1 r`.
* `weightedCombinedEnergy_one_eq_logPowerExtremal_iff_exists_rotation`: full equality-and-uniqueness
  equivalence for `𝔼_1[h]` in `ℝ`.
* `weightedCombinedEnergyENNReal_one_eq_logPowerExtremal_iff_exists_rotation`: unconditional
  `ℝ≥0∞` equality-and-uniqueness equivalence for `weightedCombinedEnergyENNReal a b 1 r`.

## Source correspondence

* Theorem 1.1(II) uniqueness up to rotation (`main.tex`, Sections 1 & 3.2):
  `eqOn_rotate_logPowerExtremal_of_weightedCombinedEnergy_one_eq`,
  `weightedCombinedEnergy_one_eq_logPowerExtremal_iff_exists_rotation`,
  `weightedCombinedEnergyENNReal_one_eq_logPowerExtremal_iff_exists_rotation`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function MeasureTheory Metric Set
open scoped ComplexConjugate ENNReal Real Topology

namespace Papers.arxiv_2401_09948

open Complex PaperLib.Complex

/-! ### Uniqueness up to rotation for Theorem 1.1(II) (`λ = 1`) -/

section CriticalUniqueness

/-- Uniqueness up to rotation for Theorem 1.1(II) (`λ = 1`): any finite-energy annulus
homeomorphism achieving the minimum `𝔼_1[h]` coincides with a rotation
`z ↦ exp(β * I) * logPowerExtremal r R z` throughout `closedAnnulusZero 1 r`. -/
theorem eqOn_rotate_logPowerExtremal_of_weightedCombinedEnergy_one_eq {a b r R : ℝ} {h : ℂ → ℂ}
    (ha : 0 < a) (hb : 0 < b) (hh : IsAnnulusHomeo r R h)
    (hint : IntegrableOn (weightedCombinedEnergyDensity a b 1 h) (openAnnulusZero 1 r) volume)
    (heq : weightedCombinedEnergy a b 1 r h =
      weightedCombinedEnergy a b 1 r (logPowerExtremal r R)) :
    ∃ β : ℝ, EqOn h (fun z ↦ exp ((β : ℂ) * I) * logPowerExtremal r R z)
      (closedAnnulusZero 1 r) := by
  have hr : 1 < r := hh.one_lt_left
  have hR : 1 < R := hh.one_lt_right
  have hlogr : 0 < Real.log r := Real.log_pos hr
  have hlogR : 0 < Real.log R := Real.log_pos hR
  have hJ_int := integrableOn_complexJacobian_div_norm_sq hh
  rcases lt_trichotomy (Real.log r / Real.log R) (a / b) with hlt | heq_ratio | hgt
  · -- Case `log r / log R < a / b`
    set p : ℝ := Real.log r / Real.log R
    have hp_pos : 0 < p := div_pos hlogr hlogR
    have hbp : b * p < a := (lt_div_iff₀' hb).mp hlt
    have hp : 0 < a ^ 2 - b ^ 2 * p ^ 2 := by
      have hsq : (b * p) ^ 2 < a ^ 2 :=
        pow_lt_pow_left₀ hbp (mul_nonneg hb.le hp_pos.le) two_ne_zero
      linarith [show (b * p) ^ 2 = b ^ 2 * p ^ 2 by ring]
    have hN2 := integrableOn_norm_polarNormalDeriv_sq ha hh hint
    have hN := integrableOn_norm_polarNormalDeriv ha hh hint
    have hrad2_int : IntegrableOn (fun z : ℂ ↦ radialNormDeriv h z ^ 2 / ‖h z‖ ^ 2)
        (openAnnulusZero 1 r) volume := by
      have hh_op : ContinuousOn h (openAnnulusZero 1 r) :=
        hh.continuousOn.mono (openAnnulusZero_subset_closedAnnulusZero 1 r)
      have hmeas : AEStronglyMeasurable (fun z : ℂ ↦ radialNormDeriv h z ^ 2 / ‖h z‖ ^ 2)
          (volume.restrict (openAnnulusZero 1 r)) :=
        (((continuousOn_radialNormDeriv_openAnnulusZero hh).pow 2).div
          (hh_op.norm.pow 2) fun z hz ↦ (sq_pos_of_pos (zero_lt_one.trans
            (hh.mapsTo_openAnnulusZero hz).1)).ne').aestronglyMeasurable
          (measurableSet_openAnnulusZero 1 r)
      refine hN2.mono' hmeas ?_
      filter_upwards [ae_restrict_mem (measurableSet_openAnnulusZero 1 r)] with z hz
      rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _))]
      exact (div_le_self (sq_nonneg _) (one_le_pow₀ (hh.mapsTo_openAnnulusZero hz).1.le)).trans
        (radialNormDeriv_sq_le_norm_sq' h z)
    set low : ℂ → ℝ := fun z ↦
      ((a ^ 2 - b ^ 2 * p ^ 2) * radialNormDeriv h z ^ 2 +
        2 * p * b ^ 2 * complexJacobian h z) / ‖h z‖ ^ 2
    have hlow_int : IntegrableOn low (openAnnulusZero 1 r) volume := by
      have hrew : EqOn low
          (fun z : ℂ ↦ (a ^ 2 - b ^ 2 * p ^ 2) * (radialNormDeriv h z ^ 2 / ‖h z‖ ^ 2) +
            2 * p * b ^ 2 * (complexJacobian h z / ‖h z‖ ^ 2)) (openAnnulusZero 1 r) := fun _ _ ↦ by
        dsimp only [low]; ring
      exact IntegrableOn.congr_fun ((hrad2_int.const_mul (a ^ 2 - b ^ 2 * p ^ 2)).add
        (hJ_int.const_mul (2 * p * b ^ 2))) hrew.symm (measurableSet_openAnnulusZero 1 r)
    have hlow_int_val : ∫ z in openAnnulusZero 1 r, low z =
        (a ^ 2 - b ^ 2 * p ^ 2) *
            (∫ z in openAnnulusZero 1 r, radialNormDeriv h z ^ 2 / ‖h z‖ ^ 2) +
          2 * p * b ^ 2 * (2 * Real.pi * Real.log R) := by
      have hrew : EqOn low
          (fun z : ℂ ↦ (a ^ 2 - b ^ 2 * p ^ 2) * (radialNormDeriv h z ^ 2 / ‖h z‖ ^ 2) +
            2 * p * b ^ 2 * (complexJacobian h z / ‖h z‖ ^ 2)) (openAnnulusZero 1 r) := fun _ _ ↦ by
        dsimp only [low]; ring
      rw [setIntegral_congr_fun (measurableSet_openAnnulusZero 1 r) hrew,
        integral_add (hrad2_int.const_mul _) (hJ_int.const_mul _),
        MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
        setIntegral_complexJacobian_div_norm_sq hh]
    have hlow_ge_ext : weightedCombinedEnergy a b 1 r (logPowerExtremal r R) ≤
        ∫ z in openAnnulusZero 1 r, low z := by
      rw [weightedCombinedEnergy_logPowerExtremal a b hr hR, hlow_int_val]
      have hrad := mul_le_mul_of_nonneg_left
        (setIntegral_radialNormDeriv_sq_div_norm_sq_ge hh hN2 hN) hp.le
      have hid : 2 * Real.pi * Real.log R * (a ^ 2 * (Real.log R / Real.log r) + b ^ 2 * p) =
          (a ^ 2 - b ^ 2 * p ^ 2) * (2 * Real.pi * Real.log R ^ 2 / Real.log r) +
            2 * p * b ^ 2 * (2 * Real.pi * Real.log R) := by
        dsimp only [p]; field_simp [hlogr.ne', hlogR.ne']; ring
      linarith
    have hlow_le_h : ∫ z in openAnnulusZero 1 r, low z ≤ weightedCombinedEnergy a b 1 r h := by
      rw [weightedCombinedEnergy_def]
      exact setIntegral_mono_on hlow_int hint (measurableSet_openAnnulusZero 1 r) fun z hz ↦
        weightedCombinedEnergyDensity_one_ge_case1
          (norm_pos_iff.mp (zero_lt_one.trans hz.1)) hp_pos.le hp.le
    have hlow_eq_h : ∫ z in openAnnulusZero 1 r, low z = weightedCombinedEnergy a b 1 r h :=
      le_antisymm hlow_le_h (heq ▸ hlow_ge_ext)
    have hlow_eq_ext : ∫ z in openAnnulusZero 1 r, low z =
        weightedCombinedEnergy a b 1 r (logPowerExtremal r R) :=
      hlow_eq_h.trans heq
    have hres_zero : ∀ z ∈ openAnnulusZero 1 r,
        weightedCombinedEnergyDensity a b 1 h z - low z = 0 := by
      refine zero_of_integral_nonneg_continuousOn (hint.sub hlow_int) ?_ ?_ ?_
      · have hh_op : ContinuousOn h (openAnnulusZero 1 r) :=
          hh.continuousOn.mono (openAnnulusZero_subset_closedAnnulusZero 1 r)
        have hlow_cont : ContinuousOn low (openAnnulusZero 1 r) :=
          ((continuousOn_const.mul ((continuousOn_radialNormDeriv_openAnnulusZero hh).pow 2)).add
            (continuousOn_const.mul (continuousOn_complexJacobian_openAnnulusZero hh))).div
            (hh_op.norm.pow 2) fun z hz ↦ (sq_pos_of_pos (zero_lt_one.trans
              (hh.mapsTo_openAnnulusZero hz).1)).ne'
        exact (continuousOn_weightedCombinedEnergyDensity_openAnnulusZero a b 1 hh).sub hlow_cont
      · intro z hz
        rw [sub_nonneg]
        exact weightedCombinedEnergyDensity_one_ge_case1
          (norm_pos_iff.mp (zero_lt_one.trans hz.1)) hp_pos.le hp.le
      · rw [integral_sub hint hlow_int, ← weightedCombinedEnergy_def, hlow_eq_h, sub_self]
    have hcs_eq : ∫ z in openAnnulusZero 1 r, radialNormDeriv h z ^ 2 / ‖h z‖ ^ 2 =
        2 * Real.pi * Real.log R ^ 2 / Real.log r := by
      rw [weightedCombinedEnergy_logPowerExtremal a b hr hR, hlow_int_val] at hlow_eq_ext
      have hid : 2 * Real.pi * Real.log R * (a ^ 2 * (Real.log R / Real.log r) + b ^ 2 * p) =
          (a ^ 2 - b ^ 2 * p ^ 2) * (2 * Real.pi * Real.log R ^ 2 / Real.log r) +
            2 * p * b ^ 2 * (2 * Real.pi * Real.log R) := by
        dsimp only [p]; field_simp [hlogr.ne', hlogR.ne']; ring
      have hmul0 : (a ^ 2 - b ^ 2 * p ^ 2) *
          ((∫ z in openAnnulusZero 1 r, radialNormDeriv h z ^ 2 / ‖h z‖ ^ 2) -
            2 * Real.pi * Real.log R ^ 2 / Real.log r) = 0 := by linarith
      linarith [(mul_eq_zero.mp hmul0).resolve_left hp.ne']
    set c : ℝ := Real.log R / Real.log r
    have hcs_pt : ∀ z ∈ openAnnulusZero 1 r,
        radialNormDeriv h z = c * ‖h z‖ / ‖z‖ := by
      have hsq_zero : ∀ z ∈ openAnnulusZero 1 r,
          (radialNormDeriv h z / ‖h z‖ - c / ‖z‖) ^ 2 = 0 := by
        have h1 : IntegrableOn (fun z : ℂ ↦ radialNormDeriv h z / (‖z‖ * ‖h z‖))
            (openAnnulusZero 1 r) volume := by
          have hh_op : ContinuousOn h (openAnnulusZero 1 r) :=
            hh.continuousOn.mono (openAnnulusZero_subset_closedAnnulusZero 1 r)
          have hmeas : AEStronglyMeasurable (fun z : ℂ ↦ radialNormDeriv h z / (‖z‖ * ‖h z‖))
              (volume.restrict (openAnnulusZero 1 r)) :=
            ((continuousOn_radialNormDeriv_openAnnulusZero hh).div
              (continuous_norm.continuousOn.mul hh_op.norm) fun z hz ↦
                mul_ne_zero (zero_lt_one.trans hz.1).ne'
                  (zero_lt_one.trans (hh.mapsTo_openAnnulusZero hz).1).ne').aestronglyMeasurable
              (measurableSet_openAnnulusZero 1 r)
          refine hN.mono' hmeas ?_
          filter_upwards [ae_restrict_mem (measurableSet_openAnnulusZero 1 r)] with z hz
          rw [Real.norm_eq_abs, abs_div,
            abs_of_pos (mul_pos (zero_lt_one.trans hz.1)
              (zero_lt_one.trans (hh.mapsTo_openAnnulusZero hz).1))]
          exact (div_le_self (abs_nonneg _) (one_le_mul_of_one_le_of_one_le
            (mem_openAnnulusZero_iff.mp hz).1.le (hh.mapsTo_openAnnulusZero hz).1.le)).trans
            (abs_radialNormDeriv_le_norm_polarNormalDeriv h z)
        have h2 := integrableOn_openAnnulusZero_radial_of_continuousOn zero_le_one hr.le
          (φ := fun t : ℝ ↦ (1 : ℝ) / t ^ 2) (continuousOn_const.div (continuousOn_id.pow 2)
            fun t ht ↦ (sq_pos_of_pos (zero_lt_one.trans_le ht.1)).ne')
        have hcongr : EqOn (fun z : ℂ ↦ (radialNormDeriv h z / ‖h z‖ - c / ‖z‖) ^ 2)
            (fun z : ℂ ↦ (radialNormDeriv h z ^ 2 / ‖h z‖ ^ 2 -
              2 * c * (radialNormDeriv h z / (‖z‖ * ‖h z‖))) +
              c ^ 2 * ((1 : ℝ) / ‖z‖ ^ 2)) (openAnnulusZero 1 r) := fun _ _ ↦ by ring
        have hint_sq : IntegrableOn (fun z : ℂ ↦ (radialNormDeriv h z / ‖h z‖ - c / ‖z‖) ^ 2)
            (openAnnulusZero 1 r) volume :=
          IntegrableOn.congr_fun ((hrad2_int.sub (h1.const_mul (2 * c))).add (h2.const_mul (c ^ 2)))
            hcongr.symm (measurableSet_openAnnulusZero 1 r)
        refine zero_of_integral_nonneg_continuousOn hint_sq ?_ (fun _ _ ↦ sq_nonneg _) ?_
        · have hh_op : ContinuousOn h (openAnnulusZero 1 r) :=
            hh.continuousOn.mono (openAnnulusZero_subset_closedAnnulusZero 1 r)
          exact (((continuousOn_radialNormDeriv_openAnnulusZero hh).div hh_op.norm
            fun z hz ↦ (zero_lt_one.trans (hh.mapsTo_openAnnulusZero hz).1).ne').sub
            (continuousOn_const.div continuous_norm.continuousOn
              fun z hz ↦ (zero_lt_one.trans hz.1).ne')).pow 2
        · rw [setIntegral_congr_fun (measurableSet_openAnnulusZero 1 r) hcongr]
          have hsplit : (∫ z in openAnnulusZero 1 r,
              (radialNormDeriv h z ^ 2 / ‖h z‖ ^ 2 -
                2 * c * (radialNormDeriv h z / (‖z‖ * ‖h z‖))) +
                c ^ 2 * ((1 : ℝ) / ‖z‖ ^ 2)) =
              ((∫ z in openAnnulusZero 1 r, radialNormDeriv h z ^ 2 / ‖h z‖ ^ 2) -
                2 * c * (∫ z in openAnnulusZero 1 r, radialNormDeriv h z / (‖z‖ * ‖h z‖))) +
                c ^ 2 * (∫ z in openAnnulusZero 1 r, (1 : ℝ) / ‖z‖ ^ 2) := by
            have hadd1 := integral_add (hrad2_int.sub (h1.const_mul (2 * c))) (h2.const_mul (c ^ 2))
            have hsub1 := integral_sub hrad2_int (h1.const_mul (2 * c))
            dsimp only [Pi.add_apply, Pi.sub_apply] at hadd1 hsub1
            rw [hadd1, hsub1, MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
          rw [hsplit, hcs_eq, setIntegral_radialNormDeriv_div_norm_mul_norm hh hN,
            setIntegral_openAnnulusZero_inv_norm_sq hr.le]
          dsimp only [c]; field_simp [hlogr.ne']; ring
      intro z hz
      have h0 : radialNormDeriv h z / ‖h z‖ = c / ‖z‖ := by
        linarith only [sq_eq_zero_iff.mp (hsq_zero z hz)]
      have hhz_ne : ‖h z‖ ≠ 0 := (zero_lt_one.trans (hh.mapsTo_openAnnulusZero hz).1).ne'
      calc radialNormDeriv h z = (radialNormDeriv h z / ‖h z‖) * ‖h z‖ :=
            (div_mul_cancel₀ _ hhz_ne).symm
        _ = c * ‖h z‖ / ‖z‖ := by rw [h0]; ring
    have hpt : ∀ z ∈ openAnnulusZero 1 r,
        polarTangentialDeriv h z = I * ((1 / ‖z‖ : ℝ) : ℂ) * h z ∧
          radialNormDeriv h z = ‖polarNormalDeriv h z‖ := by
      intro z hz
      have hz_pos : 0 < ‖z‖ := zero_lt_one.trans hz.1
      have hz_ne : z ≠ 0 := norm_pos_iff.mp hz_pos
      have hhz_pos : 0 < ‖h z‖ := zero_lt_one.trans (hh.mapsTo_openAnnulusZero hz).1
      have hhz_ne : h z ≠ 0 := norm_pos_iff.mp hhz_pos
      have hsub := hres_zero z hz
      rw [weightedCombinedEnergyDensity_one_sub_case1_eq] at hsub
      have hnum0 :
          (b * p * ‖polarNormalDeriv h z‖ - b * ‖polarTangentialDeriv h z‖) ^ 2 +
            (a ^ 2 - b ^ 2 * p ^ 2) * (‖polarNormalDeriv h z‖ ^ 2 - radialNormDeriv h z ^ 2) +
            2 * p * b ^ 2 *
              (‖polarNormalDeriv h z‖ * ‖polarTangentialDeriv h z‖ - complexJacobian h z) = 0 :=
        (div_eq_zero_iff.mp hsub).resolve_right (sq_pos_of_pos hhz_pos).ne'
      have ht2_inner_nn : 0 ≤ ‖polarNormalDeriv h z‖ ^ 2 - radialNormDeriv h z ^ 2 :=
        sub_nonneg.mpr (radialNormDeriv_sq_le_norm_sq' h z)
      have hc3_pos : 0 < 2 * p * b ^ 2 := by positivity
      have ht3_inner_nn : 0 ≤ ‖polarNormalDeriv h z‖ * ‖polarTangentialDeriv h z‖ -
          complexJacobian h z := sub_nonneg.mpr (complexJacobian_le_mul h hz_ne)
      set T1 := (b * p * ‖polarNormalDeriv h z‖ - b * ‖polarTangentialDeriv h z‖) ^ 2
      set T2 := (a ^ 2 - b ^ 2 * p ^ 2) * (‖polarNormalDeriv h z‖ ^ 2 - radialNormDeriv h z ^ 2)
      set T3 := 2 * p * b ^ 2 *
          (‖polarNormalDeriv h z‖ * ‖polarTangentialDeriv h z‖ - complexJacobian h z)
      have hT1_nn : 0 ≤ T1 := sq_nonneg _
      have hT2_nn : 0 ≤ T2 := mul_nonneg hp.le ht2_inner_nn
      have hT3_nn : 0 ≤ T3 := mul_nonneg hc3_pos.le ht3_inner_nn
      obtain ⟨hT12_0, hT3_0⟩ :=
        (add_eq_zero_iff_of_nonneg (add_nonneg hT1_nn hT2_nn) hT3_nn).mp hnum0
      obtain ⟨hT1_0, hT2_0⟩ := (add_eq_zero_iff_of_nonneg hT1_nn hT2_nn).mp hT12_0
      have ht1_0 : p * ‖polarNormalDeriv h z‖ = ‖polarTangentialDeriv h z‖ := by
        have hb_eq : b * (p * ‖polarNormalDeriv h z‖) = b * ‖polarTangentialDeriv h z‖ := by
          have h0 := sub_eq_zero.mp (sq_eq_zero_iff.mp hT1_0)
          linarith only [h0]
        exact mul_left_cancel₀ hb.ne' hb_eq
      have hnorm_N_eq : ‖polarNormalDeriv h z‖ = radialNormDeriv h z := by
        have h0 := (mul_eq_zero.mp hT2_0).resolve_left hp.ne'
        have hsq_eq : ‖polarNormalDeriv h z‖ ^ 2 = radialNormDeriv h z ^ 2 := sub_eq_zero.mp h0
        have hrad_pos_val : 0 < radialNormDeriv h z := by
          rw [hcs_pt z hz]; exact div_pos (mul_pos (div_pos hlogR hlogr) hhz_pos) hz_pos
        exact (sq_eq_sq₀ (norm_nonneg _) hrad_pos_val.le).mp hsq_eq
      have hJ_eq : complexJacobian h z =
          ‖polarNormalDeriv h z‖ * ‖polarTangentialDeriv h z‖ :=
        (sub_eq_zero.mp ((mul_eq_zero.mp hT3_0).resolve_left hc3_pos.ne')).symm
      have hN_vec : polarNormalDeriv h z =
          ((c * ‖h z‖ / ‖z‖ : ℝ) : ℂ) * (h z / (‖h z‖ : ℂ)) := by
        rw [(radialNormDeriv_eq_norm_polarNormalDeriv_iff hhz_ne).mp hnorm_N_eq.symm,
          hnorm_N_eq, hcs_pt z hz]
      have htan_cr := polarTangentialDeriv_eq_of_complexJacobian_eq hz_ne one_ne_zero hJ_eq
        (ht1_0.trans (one_mul _).symm)
      rw [div_one] at htan_cr
      refine ⟨?_, hnorm_N_eq.symm⟩
      rw [htan_cr, hN_vec]
      have hpc : p * c = 1 := by dsimp only [p, c]; field_simp [hlogr.ne', hlogR.ne']
      calc I * (p : ℂ) * (((c * ‖h z‖ / ‖z‖ : ℝ) : ℂ) * (h z / (‖h z‖ : ℂ)))
          = I * (((p * c / ‖z‖ : ℝ) : ℂ)) * h z := by
              push_cast; field_simp [ofReal_ne_zero.mpr hhz_pos.ne', ofReal_ne_zero.mpr hz_pos.ne']
        _ = I * ((1 / ‖z‖ : ℝ) : ℂ) * h z := by rw [hpc]
    exact eqOn_rotate_logPowerExtremal_of_pointwise_equations hh hcs_pt
      (fun z hz ↦ (hpt z hz).1) (fun z hz ↦ (hpt z hz).2)
  · -- Case `log r / log R = a / b`
    set p : ℝ := Real.log r / Real.log R
    have hp_pos : 0 < p := div_pos hlogr hlogR
    have hp0 : a ^ 2 - b ^ 2 * p ^ 2 = 0 := by
      rw [heq_ratio]; field_simp [hb.ne']; ring
    set low : ℂ → ℝ := fun z ↦
      ((a ^ 2 - b ^ 2 * p ^ 2) * radialNormDeriv h z ^ 2 +
        2 * p * b ^ 2 * complexJacobian h z) / ‖h z‖ ^ 2
    have hlow_int : IntegrableOn low (openAnnulusZero 1 r) volume := by
      have hrew : EqOn low (fun z : ℂ ↦ 2 * p * b ^ 2 * (complexJacobian h z / ‖h z‖ ^ 2))
          (openAnnulusZero 1 r) := fun z _ ↦ by dsimp only [low]; rw [hp0]; ring
      exact IntegrableOn.congr_fun (hJ_int.const_mul (2 * p * b ^ 2)) hrew.symm
        (measurableSet_openAnnulusZero 1 r)
    have hres_zero : ∀ z ∈ openAnnulusZero 1 r,
        weightedCombinedEnergyDensity a b 1 h z - low z = 0 := by
      refine zero_of_integral_nonneg_continuousOn (hint.sub hlow_int) ?_ ?_ ?_
      · have hh_op : ContinuousOn h (openAnnulusZero 1 r) :=
          hh.continuousOn.mono (openAnnulusZero_subset_closedAnnulusZero 1 r)
        have hlow_cont : ContinuousOn low (openAnnulusZero 1 r) :=
          ((continuousOn_const.mul ((continuousOn_radialNormDeriv_openAnnulusZero hh).pow 2)).add
            (continuousOn_const.mul (continuousOn_complexJacobian_openAnnulusZero hh))).div
            (hh_op.norm.pow 2) fun z hz ↦ (sq_pos_of_pos (zero_lt_one.trans
              (hh.mapsTo_openAnnulusZero hz).1)).ne'
        exact (continuousOn_weightedCombinedEnergyDensity_openAnnulusZero a b 1 hh).sub hlow_cont
      · intro z hz
        rw [sub_nonneg]
        exact weightedCombinedEnergyDensity_one_ge_case1
          (norm_pos_iff.mp (zero_lt_one.trans hz.1)) hp_pos.le hp0.ge
      · have hrew : EqOn low (fun z : ℂ ↦ 2 * p * b ^ 2 * (complexJacobian h z / ‖h z‖ ^ 2))
            (openAnnulusZero 1 r) := fun z _ ↦ by dsimp only [low]; rw [hp0]; ring
        rw [integral_sub hint hlow_int, ← weightedCombinedEnergy_def, heq,
          weightedCombinedEnergy_logPowerExtremal a b hr hR,
          setIntegral_congr_fun (measurableSet_openAnnulusZero 1 r) hrew,
          MeasureTheory.integral_const_mul, setIntegral_complexJacobian_div_norm_sq hh]
        have hid : 2 * p * b ^ 2 * (2 * Real.pi * Real.log R) =
            2 * Real.pi * Real.log R * (a ^ 2 * (Real.log R / Real.log r) + b ^ 2 * p) := by
          rw [heq_ratio]; field_simp [ha.ne', hb.ne', hlogr.ne', hlogR.ne']
          have hbr : b * Real.log r = a * Real.log R := by
            have h1 := (div_eq_div_iff hlogR.ne' hb.ne').mp heq_ratio
            linarith only [h1]
          linarith only [hbr]
        linarith
    have hcr : ∀ z ∈ openAnnulusZero 1 r,
        polarTangentialDeriv h z = I * ((a / b : ℝ) : ℂ) * polarNormalDeriv h z := by
      intro z hz
      have hz_ne : z ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hz.1)
      have hhz_pos : 0 < ‖h z‖ := zero_lt_one.trans (hh.mapsTo_openAnnulusZero hz).1
      have hsub := hres_zero z hz
      rw [weightedCombinedEnergyDensity_one_sub_case1_eq, hp0] at hsub
      have hnum0 :
          (b * p * ‖polarNormalDeriv h z‖ - b * ‖polarTangentialDeriv h z‖) ^ 2 +
            0 * (‖polarNormalDeriv h z‖ ^ 2 - radialNormDeriv h z ^ 2) +
            2 * p * b ^ 2 *
              (‖polarNormalDeriv h z‖ * ‖polarTangentialDeriv h z‖ - complexJacobian h z) = 0 :=
        (div_eq_zero_iff.mp hsub).resolve_right (sq_pos_of_pos hhz_pos).ne'
      simp only [zero_mul, add_zero] at hnum0
      have hc3_pos : 0 < 2 * p * b ^ 2 := by positivity
      have hJ_nn : 0 ≤ ‖polarNormalDeriv h z‖ * ‖polarTangentialDeriv h z‖ -
          complexJacobian h z := sub_nonneg.mpr (complexJacobian_le_mul h hz_ne)
      set T1 := (b * p * ‖polarNormalDeriv h z‖ - b * ‖polarTangentialDeriv h z‖) ^ 2
      set T2 := 2 * p * b ^ 2 *
          (‖polarNormalDeriv h z‖ * ‖polarTangentialDeriv h z‖ - complexJacobian h z)
      have hT1_nn : 0 ≤ T1 := sq_nonneg _
      have hT2_nn : 0 ≤ T2 := mul_nonneg hc3_pos.le hJ_nn
      obtain ⟨hT1_0, hT2_0⟩ := (add_eq_zero_iff_of_nonneg hT1_nn hT2_nn).mp hnum0
      have ht1_0 : b * p * ‖polarNormalDeriv h z‖ = b * ‖polarTangentialDeriv h z‖ :=
        sub_eq_zero.mp (sq_eq_zero_iff.mp hT1_0)
      have hJ_eq : complexJacobian h z =
          ‖polarNormalDeriv h z‖ * ‖polarTangentialDeriv h z‖ :=
        (sub_eq_zero.mp ((mul_eq_zero.mp hT2_0).resolve_left hc3_pos.ne')).symm
      have hab_eq : a * ‖polarNormalDeriv h z‖ = b * ‖polarTangentialDeriv h z‖ := by
        rw [heq_ratio] at ht1_0
        have hb_mul : b * (a / b) = a := mul_div_cancel₀ a hb.ne'
        rw [hb_mul] at ht1_0
        exact ht1_0
      exact polarTangentialDeriv_eq_of_complexJacobian_eq hz_ne hb.ne' hJ_eq hab_eq
    obtain ⟨_, β, hβ⟩ := eqOn_power_rotate_of_polarTangentialDeriv_eq ha hb hh hcr
    have hq_eq : Real.log R / Real.log r = b / a := by
      have hinv := congrArg Inv.inv heq_ratio
      dsimp only [p] at hinv
      simpa [inv_div] using hinv
    refine ⟨β, fun z hz ↦ ?_⟩
    have hβz := hβ hz
    dsimp only at hβz ⊢
    rw [hβz, logPowerExtremal_def, logPowerProfile_def, hq_eq]; ring
  · -- Case `a / b < log r / log R`
    set q : ℝ := Real.log R / Real.log r
    have hq_pos : 0 < q := div_pos hlogR hlogr
    have haq : a * q < b := by
      have hinv := one_div_lt_one_div_of_lt (div_pos ha hb) hgt
      rw [one_div_div, one_div_div] at hinv
      exact (lt_div_iff₀' ha).mp hinv
    have hq : 0 < b ^ 2 - a ^ 2 * q ^ 2 := by
      have hsq : (a * q) ^ 2 < b ^ 2 :=
        pow_lt_pow_left₀ haq (mul_nonneg ha.le hq_pos.le) two_ne_zero
      linarith [show (a * q) ^ 2 = a ^ 2 * q ^ 2 by ring]
    have hT2 := integrableOn_norm_polarTangentialDeriv_sq hb hh hint
    have hT := integrableOn_norm_polarTangentialDeriv hb hh hint
    have htan2_int : IntegrableOn (fun z : ℂ ↦ ‖polarTangentialDeriv h z‖ ^ 2 / ‖h z‖ ^ 2)
        (openAnnulusZero 1 r) volume := by
      have hh_op : ContinuousOn h (openAnnulusZero 1 r) :=
        hh.continuousOn.mono (openAnnulusZero_subset_closedAnnulusZero 1 r)
      have hmeas : AEStronglyMeasurable (fun z : ℂ ↦ ‖polarTangentialDeriv h z‖ ^ 2 / ‖h z‖ ^ 2)
          (volume.restrict (openAnnulusZero 1 r)) :=
        (((continuousOn_polarTangentialDeriv_openAnnulusZero hh).norm.pow 2).div
          (hh_op.norm.pow 2) fun z hz ↦ (sq_pos_of_pos (zero_lt_one.trans
            (hh.mapsTo_openAnnulusZero hz).1)).ne').aestronglyMeasurable
          (measurableSet_openAnnulusZero 1 r)
      refine hT2.mono' hmeas ?_
      filter_upwards [ae_restrict_mem (measurableSet_openAnnulusZero 1 r)] with z hz
      rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _))]
      exact div_le_self (sq_nonneg _) (one_le_pow₀ (hh.mapsTo_openAnnulusZero hz).1.le)
    set low : ℂ → ℝ := fun z ↦
      ((b ^ 2 - a ^ 2 * q ^ 2) * ‖polarTangentialDeriv h z‖ ^ 2 +
        2 * a ^ 2 * q * complexJacobian h z) / ‖h z‖ ^ 2
    have hlow_int : IntegrableOn low (openAnnulusZero 1 r) volume := by
      have hrew : EqOn low
          (fun z : ℂ ↦ (b ^ 2 - a ^ 2 * q ^ 2) * (‖polarTangentialDeriv h z‖ ^ 2 / ‖h z‖ ^ 2) +
            2 * a ^ 2 * q * (complexJacobian h z / ‖h z‖ ^ 2)) (openAnnulusZero 1 r) := fun _ _ ↦ by
        dsimp only [low]; ring
      exact IntegrableOn.congr_fun ((htan2_int.const_mul (b ^ 2 - a ^ 2 * q ^ 2)).add
        (hJ_int.const_mul (2 * a ^ 2 * q))) hrew.symm (measurableSet_openAnnulusZero 1 r)
    have hlow_int_val : ∫ z in openAnnulusZero 1 r, low z =
        (b ^ 2 - a ^ 2 * q ^ 2) *
            (∫ z in openAnnulusZero 1 r, ‖polarTangentialDeriv h z‖ ^ 2 / ‖h z‖ ^ 2) +
          2 * a ^ 2 * q * (2 * Real.pi * Real.log R) := by
      have hrew : EqOn low
          (fun z : ℂ ↦ (b ^ 2 - a ^ 2 * q ^ 2) * (‖polarTangentialDeriv h z‖ ^ 2 / ‖h z‖ ^ 2) +
            2 * a ^ 2 * q * (complexJacobian h z / ‖h z‖ ^ 2)) (openAnnulusZero 1 r) := fun _ _ ↦ by
        dsimp only [low]; ring
      rw [setIntegral_congr_fun (measurableSet_openAnnulusZero 1 r) hrew,
        integral_add (htan2_int.const_mul _) (hJ_int.const_mul _),
        MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
        setIntegral_complexJacobian_div_norm_sq hh]
    have hlow_ge_ext : weightedCombinedEnergy a b 1 r (logPowerExtremal r R) ≤
        ∫ z in openAnnulusZero 1 r, low z := by
      rw [weightedCombinedEnergy_logPowerExtremal a b hr hR, hlow_int_val]
      have htan := mul_le_mul_of_nonneg_left
        (setIntegral_norm_polarTangentialDeriv_sq_div_norm_sq_ge hh hT2 hT) hq.le
      have hid : 2 * Real.pi * Real.log R * (a ^ 2 * q + b ^ 2 * (Real.log r / Real.log R)) =
          (b ^ 2 - a ^ 2 * q ^ 2) * (2 * Real.pi * Real.log r) +
            2 * a ^ 2 * q * (2 * Real.pi * Real.log R) := by
        dsimp only [q]; field_simp [hlogr.ne', hlogR.ne']; ring
      linarith
    have hlow_le_h : ∫ z in openAnnulusZero 1 r, low z ≤ weightedCombinedEnergy a b 1 r h := by
      rw [weightedCombinedEnergy_def]
      exact setIntegral_mono_on hlow_int hint (measurableSet_openAnnulusZero 1 r) fun z hz ↦
        weightedCombinedEnergyDensity_one_ge_case2 a b
          (norm_pos_iff.mp (zero_lt_one.trans hz.1)) hq_pos.le
    have hlow_eq_h : ∫ z in openAnnulusZero 1 r, low z = weightedCombinedEnergy a b 1 r h :=
      le_antisymm hlow_le_h (heq ▸ hlow_ge_ext)
    have hlow_eq_ext : ∫ z in openAnnulusZero 1 r, low z =
        weightedCombinedEnergy a b 1 r (logPowerExtremal r R) :=
      hlow_eq_h.trans heq
    have hres_zero : ∀ z ∈ openAnnulusZero 1 r,
        weightedCombinedEnergyDensity a b 1 h z - low z = 0 := by
      refine zero_of_integral_nonneg_continuousOn (hint.sub hlow_int) ?_ ?_ ?_
      · have hh_op : ContinuousOn h (openAnnulusZero 1 r) :=
          hh.continuousOn.mono (openAnnulusZero_subset_closedAnnulusZero 1 r)
        have hlow_cont : ContinuousOn low (openAnnulusZero 1 r) :=
          ((continuousOn_const.mul
              ((continuousOn_polarTangentialDeriv_openAnnulusZero hh).norm.pow 2)).add
            (continuousOn_const.mul (continuousOn_complexJacobian_openAnnulusZero hh))).div
            (hh_op.norm.pow 2) fun z hz ↦ (sq_pos_of_pos (zero_lt_one.trans
              (hh.mapsTo_openAnnulusZero hz).1)).ne'
        exact (continuousOn_weightedCombinedEnergyDensity_openAnnulusZero a b 1 hh).sub hlow_cont
      · intro z hz
        rw [sub_nonneg]
        exact weightedCombinedEnergyDensity_one_ge_case2 a b
          (norm_pos_iff.mp (zero_lt_one.trans hz.1)) hq_pos.le
      · rw [integral_sub hint hlow_int, ← weightedCombinedEnergy_def, hlow_eq_h, sub_self]
    have htan2_eq : ∫ z in openAnnulusZero 1 r, ‖polarTangentialDeriv h z‖ ^ 2 / ‖h z‖ ^ 2 =
        2 * Real.pi * Real.log r := by
      rw [weightedCombinedEnergy_logPowerExtremal a b hr hR, hlow_int_val] at hlow_eq_ext
      have hid : 2 * Real.pi * Real.log R * (a ^ 2 * q + b ^ 2 * (Real.log r / Real.log R)) =
          (b ^ 2 - a ^ 2 * q ^ 2) * (2 * Real.pi * Real.log r) +
            2 * a ^ 2 * q * (2 * Real.pi * Real.log R) := by
        dsimp only [q]; field_simp [hlogr.ne', hlogR.ne']; ring
      have hmul0 : (b ^ 2 - a ^ 2 * q ^ 2) *
          ((∫ z in openAnnulusZero 1 r, ‖polarTangentialDeriv h z‖ ^ 2 / ‖h z‖ ^ 2) -
            2 * Real.pi * Real.log r) = 0 := by linarith
      linarith [(mul_eq_zero.mp hmul0).resolve_left hq.ne']
    have htan1_eq : ∫ z in openAnnulusZero 1 r, ‖polarTangentialDeriv h z‖ / (‖z‖ * ‖h z‖) =
        2 * Real.pi * Real.log r := by
      have hge := two_pi_mul_log_le_setIntegral_norm_polarTangentialDeriv_div hh hT
      have hcs := sq_setIntegral_norm_polarTangentialDeriv_div_norm_mul_norm_le hh hT2 hT
      rw [htan2_eq] at hcs
      have hc_nn : 0 ≤ 2 * Real.pi * Real.log r := by positivity
      have hle : ∫ z in openAnnulusZero 1 r, ‖polarTangentialDeriv h z‖ / (‖z‖ * ‖h z‖) ≤
          2 * Real.pi * Real.log r := by
        nlinarith only [hcs, hc_nn, sq_nonneg ((∫ z in openAnnulusZero 1 r,
          ‖polarTangentialDeriv h z‖ / (‖z‖ * ‖h z‖)) - 2 * Real.pi * Real.log r)]
      exact le_antisymm hle hge
    have htan1_int : IntegrableOn (fun z : ℂ ↦ ‖polarTangentialDeriv h z‖ / (‖z‖ * ‖h z‖))
        (openAnnulusZero 1 r) volume := by
      have hh_op : ContinuousOn h (openAnnulusZero 1 r) :=
        hh.continuousOn.mono (openAnnulusZero_subset_closedAnnulusZero 1 r)
      have hmeas : AEStronglyMeasurable
          (fun z : ℂ ↦ ‖polarTangentialDeriv h z‖ / (‖z‖ * ‖h z‖))
          (volume.restrict (openAnnulusZero 1 r)) :=
        ((continuousOn_polarTangentialDeriv_openAnnulusZero hh).norm.div
          (continuous_norm.continuousOn.mul hh_op.norm) fun z hz ↦
            mul_ne_zero (zero_lt_one.trans hz.1).ne'
              (zero_lt_one.trans (hh.mapsTo_openAnnulusZero hz).1).ne').aestronglyMeasurable
          (measurableSet_openAnnulusZero 1 r)
      refine hT.mono' hmeas ?_
      filter_upwards [ae_restrict_mem (measurableSet_openAnnulusZero 1 r)] with z hz
      rw [Real.norm_of_nonneg (div_nonneg (norm_nonneg _)
        (mul_nonneg (norm_nonneg _) (norm_nonneg _)))]
      exact div_le_self (norm_nonneg _) (one_le_mul_of_one_le_of_one_le
        (mem_openAnnulusZero_iff.mp hz).1.le (hh.mapsTo_openAnnulusZero hz).1.le)
    have htan_norm_pt : ∀ z ∈ openAnnulusZero 1 r,
        ‖polarTangentialDeriv h z‖ = ‖h z‖ / ‖z‖ := by
      have hsq_zero : ∀ z ∈ openAnnulusZero 1 r,
          (‖polarTangentialDeriv h z‖ / ‖h z‖ - 1 / ‖z‖) ^ 2 = 0 := by
        have h2 := integrableOn_openAnnulusZero_radial_of_continuousOn zero_le_one hr.le
          (φ := fun t : ℝ ↦ (1 : ℝ) / t ^ 2) (continuousOn_const.div (continuousOn_id.pow 2)
            fun t ht ↦ (sq_pos_of_pos (zero_lt_one.trans_le ht.1)).ne')
        have hcongr : EqOn (fun z : ℂ ↦ (‖polarTangentialDeriv h z‖ / ‖h z‖ - 1 / ‖z‖) ^ 2)
            (fun z : ℂ ↦ (‖polarTangentialDeriv h z‖ ^ 2 / ‖h z‖ ^ 2 -
              2 * (‖polarTangentialDeriv h z‖ / (‖z‖ * ‖h z‖))) +
              ((1 : ℝ) / ‖z‖ ^ 2)) (openAnnulusZero 1 r) := fun _ _ ↦ by ring
        have hint_sq : IntegrableOn (fun z : ℂ ↦ (‖polarTangentialDeriv h z‖ / ‖h z‖ - 1 / ‖z‖) ^ 2)
            (openAnnulusZero 1 r) volume :=
          IntegrableOn.congr_fun ((htan2_int.sub (htan1_int.const_mul 2)).add h2)
            hcongr.symm (measurableSet_openAnnulusZero 1 r)
        refine zero_of_integral_nonneg_continuousOn hint_sq ?_ (fun _ _ ↦ sq_nonneg _) ?_
        · have hh_op : ContinuousOn h (openAnnulusZero 1 r) :=
            hh.continuousOn.mono (openAnnulusZero_subset_closedAnnulusZero 1 r)
          exact (((continuousOn_polarTangentialDeriv_openAnnulusZero hh).norm.div hh_op.norm
            fun z hz ↦ (zero_lt_one.trans (hh.mapsTo_openAnnulusZero hz).1).ne').sub
            (continuousOn_const.div continuous_norm.continuousOn
              fun z hz ↦ (zero_lt_one.trans hz.1).ne')).pow 2
        · rw [setIntegral_congr_fun (measurableSet_openAnnulusZero 1 r) hcongr]
          have hsplit : (∫ z in openAnnulusZero 1 r,
              (‖polarTangentialDeriv h z‖ ^ 2 / ‖h z‖ ^ 2 -
                2 * (‖polarTangentialDeriv h z‖ / (‖z‖ * ‖h z‖))) +
                ((1 : ℝ) / ‖z‖ ^ 2)) =
              ((∫ z in openAnnulusZero 1 r, ‖polarTangentialDeriv h z‖ ^ 2 / ‖h z‖ ^ 2) -
                2 * (∫ z in openAnnulusZero 1 r, ‖polarTangentialDeriv h z‖ / (‖z‖ * ‖h z‖))) +
                (∫ z in openAnnulusZero 1 r, (1 : ℝ) / ‖z‖ ^ 2) := by
            have hadd1 := integral_add (htan2_int.sub (htan1_int.const_mul 2)) h2
            have hsub1 := integral_sub htan2_int (htan1_int.const_mul 2)
            dsimp only [Pi.add_apply, Pi.sub_apply] at hadd1 hsub1
            rw [hadd1, hsub1, MeasureTheory.integral_const_mul]
          rw [hsplit, htan2_eq, htan1_eq, setIntegral_openAnnulusZero_inv_norm_sq hr.le]
          ring
      intro z hz
      have h0 : ‖polarTangentialDeriv h z‖ / ‖h z‖ = 1 / ‖z‖ := by
        linarith only [sq_eq_zero_iff.mp (hsq_zero z hz)]
      have hhz_ne : ‖h z‖ ≠ 0 := (zero_lt_one.trans (hh.mapsTo_openAnnulusZero hz).1).ne'
      calc ‖polarTangentialDeriv h z‖ = (‖polarTangentialDeriv h z‖ / ‖h z‖) * ‖h z‖ :=
            (div_mul_cancel₀ _ hhz_ne).symm
        _ = ‖h z‖ / ‖z‖ := by rw [h0]; ring
    have hang_pt : ∀ z ∈ openAnnulusZero 1 r,
        angularPhaseDeriv h z = 1 / ‖z‖ := by
      have hdiff_zero : ∀ z ∈ openAnnulusZero 1 r,
          ‖polarTangentialDeriv h z‖ / (‖z‖ * ‖h z‖) - angularPhaseDeriv h z / ‖z‖ = 0 := by
        have h1 := integrableOn_openAnnulusZero_angularPhaseDeriv_div_norm zero_lt_one zero_lt_one
          (hh.continuousOn.mono (openAnnulusZero_subset_closedAnnulusZero 1 r))
          (hh.mapsTo_openAnnulusZero.mono_right (openAnnulusZero_subset_closedAnnulusZero 1 R)) hT
        refine zero_of_integral_nonneg_continuousOn (htan1_int.sub h1) ?_ ?_ ?_
        · have hh_op : ContinuousOn h (openAnnulusZero 1 r) :=
            hh.continuousOn.mono (openAnnulusZero_subset_closedAnnulusZero 1 r)
          exact (((continuousOn_polarTangentialDeriv_openAnnulusZero hh).norm.div
            (continuous_norm.continuousOn.mul hh_op.norm) fun z hz ↦
              mul_ne_zero (zero_lt_one.trans hz.1).ne'
                (zero_lt_one.trans (hh.mapsTo_openAnnulusZero hz).1).ne').sub
            ((continuousOn_angularPhaseDeriv_openAnnulusZero hh).div continuous_norm.continuousOn
              fun z hz ↦ (zero_lt_one.trans hz.1).ne'))
        · intro z hz
          rw [sub_nonneg]
          have hz_pos : 0 < ‖z‖ := zero_lt_one.trans hz.1
          have hhz_pos : 0 < ‖h z‖ := zero_lt_one.trans (hh.mapsTo_openAnnulusZero hz).1
          have hle : ‖h z‖ * angularPhaseDeriv h z ≤ ‖polarTangentialDeriv h z‖ :=
            (mul_le_mul_of_nonneg_left (le_abs_self _) hhz_pos.le).trans
              (norm_mul_abs_angularPhaseDeriv_le h z)
          rw [show ‖polarTangentialDeriv h z‖ / (‖z‖ * ‖h z‖) =
              (‖polarTangentialDeriv h z‖ / ‖h z‖) / ‖z‖ by ring]
          exact div_le_div_of_nonneg_right ((le_div_iff₀' hhz_pos).mpr hle) hz_pos.le
        · rw [integral_sub htan1_int h1, htan1_eq,
            setIntegral_openAnnulusZero_one_angularPhaseDeriv_div_norm hr zero_lt_one hR
              hh.continuousOn hh.bijOn_closedAnnulusZero hh.mapsTo_sphere_one hh.mapsTo_sphere
              hh.contDiffOn_openAnnulusZero hh.complexJacobian_nonneg hT, sub_self]
      intro z hz
      have hz_pos : 0 < ‖z‖ := zero_lt_one.trans hz.1
      have hhz_pos : 0 < ‖h z‖ := zero_lt_one.trans (hh.mapsTo_openAnnulusZero hz).1
      have h0 := hdiff_zero z hz
      rw [htan_norm_pt z hz] at h0
      have hdiv_eq : angularPhaseDeriv h z / ‖z‖ = (1 / ‖z‖) / ‖z‖ := by
        have h1 : (‖h z‖ / ‖z‖) / (‖z‖ * ‖h z‖) = (1 / ‖z‖) / ‖z‖ := by
          field_simp [hz_pos.ne', hhz_pos.ne']
        linarith only [h0, h1]
      exact (div_left_inj₀ hz_pos.ne').mp hdiv_eq
    have hpt : ∀ z ∈ openAnnulusZero 1 r,
        polarTangentialDeriv h z = I * ((1 / ‖z‖ : ℝ) : ℂ) * h z ∧
          radialNormDeriv h z = q * ‖h z‖ / ‖z‖ ∧
          radialNormDeriv h z = ‖polarNormalDeriv h z‖ := by
      intro z hz
      have hz_pos : 0 < ‖z‖ := zero_lt_one.trans hz.1
      have hz_ne : z ≠ 0 := norm_pos_iff.mp hz_pos
      have hhz_pos : 0 < ‖h z‖ := zero_lt_one.trans (hh.mapsTo_openAnnulusZero hz).1
      have hhz_ne : h z ≠ 0 := norm_pos_iff.mp hhz_pos
      have htan_re0 : tangentialNormDeriv h z = 0 := by
        have heq_ang : ‖h z‖ * angularPhaseDeriv h z = ‖polarTangentialDeriv h z‖ := by
          rw [hang_pt z hz, htan_norm_pt z hz]; ring
        exact ((norm_mul_angularPhaseDeriv_eq_iff hhz_ne).mp heq_ang).1
      have htan_vec := polarTangentialDeriv_eq_of_zero_norm_and_phase hz_pos hhz_pos
        htan_re0 (hang_pt z hz)
      have hsub := hres_zero z hz
      rw [weightedCombinedEnergyDensity_one_sub_case2_eq] at hsub
      have hnum0 :
          (a * ‖polarNormalDeriv h z‖ - a * q * ‖polarTangentialDeriv h z‖) ^ 2 +
            2 * a ^ 2 * q *
              (‖polarNormalDeriv h z‖ * ‖polarTangentialDeriv h z‖ - complexJacobian h z) = 0 :=
        (div_eq_zero_iff.mp hsub).resolve_right (sq_pos_of_pos hhz_pos).ne'
      have hc2_pos : 0 < 2 * a ^ 2 * q := by positivity
      have hJ_nn : 0 ≤ ‖polarNormalDeriv h z‖ * ‖polarTangentialDeriv h z‖ -
          complexJacobian h z := sub_nonneg.mpr (complexJacobian_le_mul h hz_ne)
      set T1 := (a * ‖polarNormalDeriv h z‖ - a * q * ‖polarTangentialDeriv h z‖) ^ 2
      set T2 := 2 * a ^ 2 * q *
          (‖polarNormalDeriv h z‖ * ‖polarTangentialDeriv h z‖ - complexJacobian h z)
      have hT1_nn : 0 ≤ T1 := sq_nonneg _
      have hT2_nn : 0 ≤ T2 := mul_nonneg hc2_pos.le hJ_nn
      obtain ⟨hT1_0, hT2_0⟩ := (add_eq_zero_iff_of_nonneg hT1_nn hT2_nn).mp hnum0
      have ht1_0 : ‖polarNormalDeriv h z‖ = q * ‖polarTangentialDeriv h z‖ := by
        have ha_eq : a * ‖polarNormalDeriv h z‖ = a * (q * ‖polarTangentialDeriv h z‖) := by
          have h0 := sub_eq_zero.mp (sq_eq_zero_iff.mp hT1_0)
          linarith only [h0]
        exact mul_left_cancel₀ ha.ne' ha_eq
      have hJ_eq : complexJacobian h z =
          ‖polarNormalDeriv h z‖ * ‖polarTangentialDeriv h z‖ :=
        (sub_eq_zero.mp ((mul_eq_zero.mp hT2_0).resolve_left hc2_pos.ne')).symm
      have htan_cr := polarTangentialDeriv_eq_of_complexJacobian_eq hz_ne hq_pos.ne' hJ_eq
        ((one_mul _).trans ht1_0)
      have hN_vec : polarNormalDeriv h z = ((q / ‖z‖ : ℝ) : ℂ) * h z := by
        apply mul_left_cancel₀
          (mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr (one_div_ne_zero hq_pos.ne')))
        calc I * ((1 / q : ℝ) : ℂ) * polarNormalDeriv h z
            = polarTangentialDeriv h z := htan_cr.symm
          _ = I * ((1 / ‖z‖ : ℝ) : ℂ) * h z := htan_vec
          _ = I * ((1 / q : ℝ) : ℂ) * (((q / ‖z‖ : ℝ) : ℂ) * h z) := by
              push_cast; field_simp [hq_pos.ne', hz_pos.ne']
      have hrad_eq : radialNormDeriv h z = q * ‖h z‖ / ‖z‖ := by
        rw [radialNormDeriv_apply, hN_vec]
        have hmul : (conj (h z) / (‖h z‖ : ℂ)) * (((q / ‖z‖ : ℝ) : ℂ) * h z) =
            ((q * ‖h z‖ / ‖z‖ : ℝ) : ℂ) := by
          have hnw : (‖h z‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hhz_pos.ne'
          calc (conj (h z) / (‖h z‖ : ℂ)) * (((q / ‖z‖ : ℝ) : ℂ) * h z)
              = ((q / ‖z‖ : ℝ) : ℂ) * ((h z * conj (h z)) / (‖h z‖ : ℂ)) := by ring
            _ = ((q / ‖z‖ : ℝ) : ℂ) * (‖h z‖ : ℂ) := by
                rw [mul_conj, normSq_eq_norm_sq, ofReal_pow, sq, mul_div_cancel_right₀ _ hnw]
            _ = ((q * ‖h z‖ / ‖z‖ : ℝ) : ℂ) := by push_cast; ring
        rw [hmul, ofReal_re]
      have hdir_eq : radialNormDeriv h z = ‖polarNormalDeriv h z‖ := by
        rw [hrad_eq, ht1_0, htan_norm_pt z hz]; ring
      exact ⟨htan_vec, hrad_eq, hdir_eq⟩
    exact eqOn_rotate_logPowerExtremal_of_pointwise_equations hh
      (fun z hz ↦ (hpt z hz).2.1) (fun z hz ↦ (hpt z hz).1) (fun z hz ↦ (hpt z hz).2.2)

/-- Full equality-and-uniqueness characterization for Theorem 1.1(II) (`λ = 1`) in `ℝ`. -/
theorem weightedCombinedEnergy_one_eq_logPowerExtremal_iff_exists_rotation {a b r R : ℝ}
    {h : ℂ → ℂ} (ha : 0 < a) (hb : 0 < b) (hh : IsAnnulusHomeo r R h)
    (hint : IntegrableOn (weightedCombinedEnergyDensity a b 1 h) (openAnnulusZero 1 r) volume) :
    weightedCombinedEnergy a b 1 r h =
        weightedCombinedEnergy a b 1 r (logPowerExtremal r R) ↔
      ∃ β : ℝ, EqOn h (fun z ↦ exp ((β : ℂ) * I) * logPowerExtremal r R z)
        (closedAnnulusZero 1 r) := by
  refine ⟨eqOn_rotate_logPowerExtremal_of_weightedCombinedEnergy_one_eq ha hb hh hint, ?_⟩
  rintro ⟨β, hβ⟩
  rw [weightedCombinedEnergy_congr a b 1 (hβ.mono (openAnnulusZero_subset_closedAnnulusZero 1 r)),
    weightedCombinedEnergy_rotate]

/-- Unconditional `ℝ≥0∞` equality-and-uniqueness characterization for Theorem 1.1(II) (`λ = 1`)
over all `IsAnnulusHomeo r R h`. -/
theorem weightedCombinedEnergyENNReal_one_eq_logPowerExtremal_iff_exists_rotation {a b r R : ℝ}
    {h : ℂ → ℂ} (ha : 0 < a) (hb : 0 < b) (hh : IsAnnulusHomeo r R h) :
    weightedCombinedEnergyENNReal a b 1 r h =
        weightedCombinedEnergyENNReal a b 1 r (logPowerExtremal r R) ↔
      ∃ β : ℝ, EqOn h (fun z ↦ exp ((β : ℂ) * I) * logPowerExtremal r R z)
        (closedAnnulusZero 1 r) := by
  have hint_ext := integrableOn_weightedCombinedEnergyDensity_logPowerExtremal a b 1
    (R := R) hh.one_lt_left
  constructor
  · intro heq
    have hlt : weightedCombinedEnergyENNReal a b 1 r h < ⊤ := by
      rw [heq, ← ofReal_weightedCombinedEnergy_eq hint_ext]
      exact ENNReal.ofReal_lt_top
    have hint := (integrableOn_weightedCombinedEnergyDensity_iff_lt_top hh a b 1).mpr hlt
    rw [← ofReal_weightedCombinedEnergy_eq hint, ← ofReal_weightedCombinedEnergy_eq hint_ext,
      ENNReal.ofReal_eq_ofReal_iff (weightedCombinedEnergy_nonneg a b 1 r h)
        (weightedCombinedEnergy_nonneg a b 1 r _)] at heq
    exact eqOn_rotate_logPowerExtremal_of_weightedCombinedEnergy_one_eq ha hb hh hint heq
  · rintro ⟨β, hβ⟩
    rw [weightedCombinedEnergyENNReal_congr a b 1
        (hβ.mono (openAnnulusZero_subset_closedAnnulusZero 1 r)),
      weightedCombinedEnergyENNReal_rotate]

end CriticalUniqueness

end Papers.arxiv_2401_09948
