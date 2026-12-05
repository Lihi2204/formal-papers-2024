module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianyue Zheng, Mingyao Cui, Zidong Wu,
   Linglong Dai, "Near-Field Wideband Beam Training Based on Distance-Dependent Beam Split",
   arXiv:2406.07989 (v1), https://arxiv.org/abs/2406.07989. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_07989.Defs
public import Papers.arxiv_2406_07989.BeamSplit
public import Papers.arxiv_2406_07989.FresnelTaylor

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Positivity

/-!
# XL-MIMO Parameter Verifications, Joint Non-Vacuity, and Source Discrepancy Counterexamples

This module verifies concrete physical XL-MIMO parameter designs and joint main-theorem
non-vacuity for near-field wideband TD-PS beam training, and provides machine-checked
counterexamples on physical carriers documenting every mathematical discrepancy recorded in
`README.md#formalization-notes`. All declarations are verified under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2406_07989.sec5a_designAngleInt`,
  `Papers.arxiv_2406_07989.sec5a_designAnglePS`,
  `Papers.arxiv_2406_07989.sec5a_designStartInt`,
  `Papers.arxiv_2406_07989.sec5a_designAlphaInt`,
  `Papers.arxiv_2406_07989.sec5a_designAlphaPS`,
  `Papers.arxiv_2406_07989.sec5a_algPilotCount`,
  `Papers.arxiv_2406_07989.sec5a_joint_soundness`:
  exact TD-PS parameter evaluations and joint soundness/coverage instantiation on the 10 GHz
  XL-MIMO system (`N = 64`, `N_t = 129`, `M = 512`, `B = 2` GHz).
* `Papers.arxiv_2406_07989.sec5b_designAngleInt`,
  `Papers.arxiv_2406_07989.sec5b_designAnglePS`,
  `Papers.arxiv_2406_07989.sec5b_designStartInt`,
  `Papers.arxiv_2406_07989.sec5b_designAlphaInt`,
  `Papers.arxiv_2406_07989.sec5b_designAlphaPS`,
  `Papers.arxiv_2406_07989.sec5b_algPilotCount`,
  `Papers.arxiv_2406_07989.sec5b_three_pilots_valid`:
  exact TD-PS parameter evaluations and three-pilot coverage validity on the 30 GHz XL-MIMO
  system (`N = 128`, `N_t = 257`, `M = 1024`, `B = 5` GHz, `γ = 0.95`).
* `Papers.arxiv_2406_07989.paperAngleCurvature`,
  `Papers.arxiv_2406_07989.errata_prop1_sigma1_missing_fc_sq`:
  counterexample to the un-repaired angular curvature formula with missing `f_c²` denominator.
* `Papers.arxiv_2406_07989.errata_quantified_comprehension_empty`,
  `Papers.arxiv_2406_07989.errata_lemma1_unscanned_direction`:
  emptiness of universally quantified wrap-index set comprehensions and unscanned physical
  directions outside the strip trajectory.
* `Papers.arxiv_2406_07989.norm_tdBeamformer_hadamard_psBeamformer`,
  `Papers.arxiv_2406_07989.errata_psBeamformer_hadamard_scale`:
  `1 / √N_t` Hadamard scaling discrepancy when `w^{PS}` carries an extra `1 / √N_t` factor.
* `Papers.arxiv_2406_07989.errata_dirichlet_signed_sidelobe`,
  `Papers.arxiv_2406_07989.errata_lower_band_angle_wrap_gap`,
  `Papers.arxiv_2406_07989.errata_half_period_extra_maximizer`,
  `Papers.arxiv_2406_07989.paperFresnelBeta`,
  `Papers.arxiv_2406_07989.errata_appendixB_beta_factor_two`:
  physical-carrier counterexamples for signed Dirichlet sidelobes, lower-band wrap spacing,
  half-period array-gain maximizers, and the factor-of-two Fresnel argument typo.

## Source correspondence

* `rainbow.tex` (`arXiv:2406.07989v1`):
  - Section V-A (`rainbow.tex:904–918`): 10 GHz XL-MIMO configuration and two-pilot design.
  - Section V-B (`rainbow.tex:920–928`): 30 GHz XL-MIMO configuration and three-pilot design.

## Formalization Notes

* Proposition 1 (`rainbow.tex:823, 1133`): `σ₁` is printed with `/ f_c` instead of `/ f_c²`,
  making the quadratic approximation negative inside the 3 dB mainlobe and violating the
  `O(‖(Δθ, Δα)‖³)` Taylor remainder property (`errata_prop1_sigma1_missing_fc_sq`).
* Lemma 1 (`rainbow.tex:540–546, 560, 590–594`): universally quantifying `∀ p_m ∈ ℤ`,
  `∀ p_M ∈ ℤ`, and `∀ q ∈ ℤ` inside the set comprehensions yields empty parameter sets
  (`errata_quantified_comprehension_empty`), and Lemma 1 applies only to directions inside the
  scanned strip interval (`errata_lemma1_unscanned_direction`).
* Section II-C (`rainbow.tex:283` vs `289`): including `1 / √N_t` in `[w^{PS}]_n` scales the
  Hadamard product gain by an extra `1 / √N_t` (`errata_psBeamformer_hadamard_scale`).
* Section III-A & Appendix B (`rainbow.tex:334, 366–367, 396–406, 583–586, 1111, 1117`):
  missing `|·|` on `Ξ_{N_t}`, lower-band wrap step `2 f_c / f_L > 2`, half-period
  `(π / d, π / d²)` maximizers, and extra `/ 2` inside `β`.
-/

public section

noncomputable section

open Complex Real Finset Filter
open scoped Topology

namespace Papers.arxiv_2406_07989

/-! ### Arithmetic Helpers for `round` and `Nat.ceil` -/

private lemma round_eq_of_abs_sub_lt_half {x : ℝ} {k : ℤ} (h : |x - (k : ℝ)| < 1 / 2) :
    round x = k := by
  have h1 : |((round x - k : ℤ) : ℝ)| < 1 := by
    have heq : ((round x - k : ℤ) : ℝ) = (x - (k : ℝ)) - (x - (round x : ℝ)) := by
      push_cast; ring
    rw [heq]
    calc |(x - (k : ℝ)) - (x - (round x : ℝ))|
        ≤ |x - (k : ℝ)| + |x - (round x : ℝ)| := abs_sub _ _
      _ < 1 / 2 + 1 / 2 := add_lt_add_of_lt_of_le h (abs_sub_round x)
      _ = 1 := by norm_num
  rw [← Int.cast_abs, show (1 : ℝ) = ((1 : ℤ) : ℝ) by norm_num, Int.cast_lt, abs_lt] at h1
  omega

private lemma nat_ceil_eq_of_gt_of_le {x : ℝ} {k : ℕ} (hk : 1 ≤ k)
    (hgt : ((k - 1 : ℕ) : ℝ) < x) (hle : x ≤ (k : ℝ)) : Nat.ceil x = k := by
  have hle' : Nat.ceil x ≤ k := Nat.ceil_le.mpr hle
  have hnot : ¬ Nat.ceil x ≤ k - 1 := by
    intro h
    linarith [Nat.le_ceil x, (Nat.cast_le (α := ℝ)).mpr h]
  omega

/-! ### Intended-Domain XL-MIMO Parameter Verifications and Joint Soundness -/

/-- Evaluation of the integer angular-wrap index `designAngleInt` on the 10 GHz XL-MIMO
configuration (`N = 64`, `M = 512`, `γ = 1`, `f_c = 10` GHz, `B = 2` GHz). -/
theorem sec5a_designAngleInt :
    designAngleInt 64 512 1 (lowerFreq (10 ^ 10) (2 * 10 ^ 9)) (2 * 10 ^ 9) = 15 := by
  rw [designAngleInt_def, lowerFreq_def, antennaCount_def, Int.floor_eq_iff]
  norm_num

/-- Evaluation of the phase-shifter angular parameter `designAnglePS` on the 10 GHz XL-MIMO
configuration (`1542 / 1075 ≈ 1.4344`). -/
theorem sec5a_designAnglePS :
    designAnglePS 64 512 1 (lowerFreq (10 ^ 10) (2 * 10 ^ 9)) (2 * 10 ^ 9) = 1542 / 1075 := by
  rw [designAnglePS_def, sec5a_designAngleInt, lowerFreq_def, antennaCount_def]
  norm_num

/-- Evaluation of the starting angular-wrap index `designStartInt` on the 10 GHz XL-MIMO
configuration (`p_1 = 12`). -/
theorem sec5a_designStartInt :
    designStartInt (10 ^ 10) (lowerFreq (10 ^ 10) (2 * 10 ^ 9))
      (designAngleTD (10 ^ 10) (subcarrierFreq (10 ^ 10) (2 * 10 ^ 9) 512 511)
        (designAnglePS 64 512 1 (lowerFreq (10 ^ 10) (2 * 10 ^ 9)) (2 * 10 ^ 9))
        (designAngleInt 64 512 1 (lowerFreq (10 ^ 10) (2 * 10 ^ 9)) (2 * 10 ^ 9)))
      (designAnglePS 64 512 1 (lowerFreq (10 ^ 10) (2 * 10 ^ 9)) (2 * 10 ^ 9)) = 12 := by
  rw [sec5a_designAngleInt, sec5a_designAnglePS, designStartInt_def, designAngleTD_def,
    subcarrierFreq_def, lowerFreq_def]
  exact round_eq_of_abs_sub_lt_half (by norm_num)

/-- Evaluation of the integer distance-wrap index `designAlphaInt` on the 10 GHz XL-MIMO
configuration (`q = 0`). -/
theorem sec5a_designAlphaInt :
    designAlphaInt (10 ^ 10) (lowerFreq (10 ^ 10) (2 * 10 ^ 9))
      (upperFreq (10 ^ 10) (2 * 10 ^ 9)) (1 / 400) (1 / 10)
      (antennaSpacing (3 * 10 ^ 8) (10 ^ 10)) = 0 := by
  rw [designAlphaInt_def, lowerFreq_def, upperFreq_def, antennaSpacing_def, Int.floor_eq_iff]
  norm_num

/-- Evaluation of the phase-shifter distance parameter `designAlphaPS` on the 10 GHz XL-MIMO
configuration (`3861 / 8000 = 0.482625`). -/
theorem sec5a_designAlphaPS :
    designAlphaPS (10 ^ 10) (lowerFreq (10 ^ 10) (2 * 10 ^ 9))
      (upperFreq (10 ^ 10) (2 * 10 ^ 9)) (1 / 400) (1 / 10)
      (antennaSpacing (3 * 10 ^ 8) (10 ^ 10)) = 3861 / 8000 := by
  rw [designAlphaPS_def, sec5a_designAlphaInt, lowerFreq_def, upperFreq_def, antennaSpacing_def]
  norm_num

/-- Evaluation of the multi-pilot count `algPilotCount` on the 10 GHz XL-MIMO configuration
(`K = 2`). -/
theorem sec5a_algPilotCount :
    algPilotCount 64 512 1 (10 ^ 10) (2 * 10 ^ 9) (3 * 10 ^ 8) (1318 / 1000)
      (1 / 400) (1 / 10) = 2 := by
  rw [algPilotCount_def, show (512 - 1 : ℕ) = 511 by rfl, sec5a_designStartInt,
    sec5a_designAnglePS, sec5a_designAlphaInt, sec5a_designAlphaPS]
  have hceil : Nat.ceil (minPilotBound 64 (1318 / 1000) (10 ^ 10)
      (upperFreq (10 ^ 10) (2 * 10 ^ 9)) (3 * 10 ^ 8) (antennaSpacing (3 * 10 ^ 8) (10 ^ 10))
      (3861 / 8000) (1542 / 1075) 0 12) = 2 := by
    refine nat_ceil_eq_of_gt_of_le (by decide) ?_ ?_
    · rw [minPilotBound_def, upperFreq_def, antennaSpacing_def, antennaCount_def]; norm_num
    · rw [minPilotBound_def, upperFreq_def, antennaSpacing_def, antennaCount_def]; norm_num
  rw [hceil]
  decide

/-- Joint intended-domain non-vacuity and coverage verification on the 10 GHz XL-MIMO
configuration: two pilots achieve full distance-ring coverage over `[1 / 400, 1 / 10]`,
interleaved distance-gap 3 dB coverage, ending-angle alignment, and 3 dB angular coverage across
a physical strip subinterval `[θ_511, θ_425] ⊆ [-1, 1]` of width exceeding `4 / 5`. -/
theorem sec5a_joint_soundness :
    let (θtSeq, θp, αt, αp) := algDesign 64 512 1 (10 ^ 10) (2 * 10 ^ 9) (3 * 10 ^ 8)
      (1318 / 1000) (1 / 400) (1 / 10)
    let K := algPilotCount 64 512 1 (10 ^ 10) (2 * 10 ^ 9) (3 * 10 ^ 8)
      (1318 / 1000) (1 / 400) (1 / 10)
    let fL := lowerFreq (10 ^ 10) (2 * 10 ^ 9)
    let fH := upperFreq (10 ^ 10) (2 * 10 ^ 9)
    let d := antennaSpacing (3 * 10 ^ 8) (10 ^ 10)
    let pM := designAngleInt 64 512 1 fL (2 * 10 ^ 9)
    let p1 := designStartInt (10 ^ 10) fL (θtSeq 0) θp
    let q := designAlphaInt (10 ^ 10) fL fH (1 / 400) (1 / 10) d
    let θlo := tdpsFocusAngle (10 ^ 10) (subcarrierFreq (10 ^ 10) (2 * 10 ^ 9) 512 511)
      (θtSeq 0) θp 14
    let θhi := tdpsFocusAngle (10 ^ 10) (subcarrierFreq (10 ^ 10) (2 * 10 ^ 9) 512 425)
      (θtSeq 0) θp 14
    K = 2 ∧
      (∀ k < K,
        tdpsFocusAngle (10 ^ 10) (subcarrierFreq (10 ^ 10) (2 * 10 ^ 9) 512 511)
          (θtSeq k) θp pM = pilotEndingAngle K k ∧
        pilotEndingAngle K k ∈ Set.Icc (-1 : ℝ) 1) ∧
      (∀ α ∈ Set.Icc (1 / 400 : ℝ) (1 / 10),
        ∃ f ∈ Set.Icc fL fH, tdpsFocusRing (10 ^ 10) f d αt αp q = α) ∧
      stripDistanceGap αp d θp q p1 / (K : ℝ) ≤
        2 * distanceThreeDBWidth 64 (1318 / 1000) (10 ^ 10) (3 * 10 ^ 8) fH ∧
      -1 ≤ θlo ∧ θhi ≤ 1 ∧ 4 / 5 < θhi - θlo ∧
      (∀ θbar ∈ Set.Icc θlo θhi,
        ∃ m ∈ Finset.Icc 425 511,
          |tdpsFocusAngle (10 ^ 10) (subcarrierFreq (10 ^ 10) (2 * 10 ^ 9) 512 m)
              (θtSeq 0) θp 14 - θbar| ≤
            angleThreeDBWidth 64 (10 ^ 10) (subcarrierFreq (10 ^ 10) (2 * 10 ^ 9) 512 m) ∧
          1 / Real.sqrt 2 ≤ arrayGain 64 d
            (wavenumber (3 * 10 ^ 8) (subcarrierFreq (10 ^ 10) (2 * 10 ^ 9) 512 m) *
              (tdpsFocusAngle (10 ^ 10) (subcarrierFreq (10 ^ 10) (2 * 10 ^ 9) 512 m)
                (θtSeq 0) θp 14 - θbar)) 0) := by
  have hfL : (0 : ℝ) < lowerFreq (10 ^ 10) (2 * 10 ^ 9) := by rw [lowerFreq_def]; norm_num
  have hsound := algDesign_sound (N := 64) (M := 512) (γ := 1) (fc := 10 ^ 10)
    (B := 2 * 10 ^ 9) (c := 3 * 10 ^ 8) (β := 1318 / 1000) (αmin := 1 / 400) (αmax := 1 / 10)
    (by norm_num) (by norm_num) hfL (by norm_num) (by norm_num) (by norm_num)
  dsimp only at hsound ⊢
  set alg := algDesign 64 512 1 (10 ^ 10) (2 * 10 ^ 9) (3 * 10 ^ 8)
    (1318 / 1000) (1 / 400) (1 / 10)
  have hθ0 := hsound.2.1.1
  have hθp_def : alg.2.1 = designAnglePS 64 512 1 (lowerFreq (10 ^ 10) (2 * 10 ^ 9))
      (2 * 10 ^ 9) := by rw [show alg = _ from algDesign_def ..]
  have hp1 : designStartInt (10 ^ 10) (lowerFreq (10 ^ 10) (2 * 10 ^ 9))
      (alg.1 0) alg.2.1 = 12 := by
    rw [hθ0, hθp_def, show (512 - 1 : ℕ) = 511 by rfl]
    exact sec5a_designStartInt
  have hθp_eq : alg.2.1 = 1542 / 1075 := hθp_def.trans sec5a_designAnglePS
  have hθ1_ne : alg.2.1 + 2 * ((designStartInt (10 ^ 10) (lowerFreq (10 ^ 10) (2 * 10 ^ 9))
      (alg.1 0) alg.2.1 : ℤ) : ℝ) ≠ 0 := by
    rw [hp1, hθp_eq]; norm_num
  have hgap := algDesign_interleavedGap_le (N := 64) (M := 512) (γ := 1) (fc := 10 ^ 10)
    (B := 2 * 10 ^ 9) (c := 3 * 10 ^ 8) (β := 1318 / 1000) (αmin := 1 / 400) (αmax := 1 / 10)
    hfL (by norm_num) (by norm_num) (by norm_num) hθ1_ne
  dsimp only at hgap
  have hθ0_val : alg.1 0 = -11130781 / 403555 := by
    rw [hθ0, hθp_eq, sec5a_designAngleInt, show (512 - 1 : ℕ) = 511 by rfl,
      designAngleTD_def, subcarrierFreq_def]
    norm_num
  refine ⟨sec5a_algPilotCount, ?_, fun α hα ↦ (hsound.2.2.1.2.2.2.2.2 α hα).2, hgap,
    ?_, ?_, ?_, ?_⟩
  · simpa only [show (512 - 1 : ℕ) = 511 by rfl] using hsound.2.1.2.2
  · rw [hθ0_val, hθp_eq, tdpsFocusAngle_def, subcarrierFreq_def]; norm_num
  · rw [hθ0_val, hθp_eq, tdpsFocusAngle_def, subcarrierFreq_def]; norm_num
  · rw [hθ0_val, hθp_eq, tdpsFocusAngle_def, tdpsFocusAngle_def,
      subcarrierFreq_def, subcarrierFreq_def]; norm_num
  · intro θbar hmem
    refine strip_threeDB_coverage (N := 64) (M := 512) (ma := 425) (mb := 511) (p := 14)
      (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) hfL ?_ ?_ hmem
    · rw [hθp_eq]; norm_num
    · rw [hθp_eq, lowerFreq_def, antennaCount_def]; norm_num

/-- Evaluation of the integer angular-wrap index `designAngleInt` on the 30 GHz XL-MIMO
configuration (`N = 128`, `M = 1024`, `γ = 19 / 20`, `f_c = 30` GHz, `B = 5` GHz). -/
theorem sec5b_designAngleInt :
    designAngleInt 128 1024 (19 / 20) (lowerFreq (30 * 10 ^ 9) (5 * 10 ^ 9))
      (5 * 10 ^ 9) = 18 := by
  rw [designAngleInt_def, lowerFreq_def, antennaCount_def, Int.floor_eq_iff]
  norm_num

/-- Evaluation of the phase-shifter angular parameter `designAnglePS` on the 30 GHz XL-MIMO
configuration (`20588 / 32125 ≈ 0.64087`). -/
theorem sec5b_designAnglePS :
    designAnglePS 128 1024 (19 / 20) (lowerFreq (30 * 10 ^ 9) (5 * 10 ^ 9))
      (5 * 10 ^ 9) = 20588 / 32125 := by
  rw [designAnglePS_def, sec5b_designAngleInt, lowerFreq_def, antennaCount_def]
  norm_num

/-- Evaluation of the starting angular-wrap index `designStartInt` on the 30 GHz XL-MIMO
configuration (`p_1 = 15`). -/
theorem sec5b_designStartInt :
    designStartInt (30 * 10 ^ 9) (lowerFreq (30 * 10 ^ 9) (5 * 10 ^ 9))
      (designAngleTD (30 * 10 ^ 9) (subcarrierFreq (30 * 10 ^ 9) (5 * 10 ^ 9) 1024 1023)
        (designAnglePS 128 1024 (19 / 20) (lowerFreq (30 * 10 ^ 9) (5 * 10 ^ 9)) (5 * 10 ^ 9))
        (designAngleInt 128 1024 (19 / 20) (lowerFreq (30 * 10 ^ 9) (5 * 10 ^ 9)) (5 * 10 ^ 9)))
      (designAnglePS 128 1024 (19 / 20) (lowerFreq (30 * 10 ^ 9) (5 * 10 ^ 9))
        (5 * 10 ^ 9)) = 15 := by
  rw [sec5b_designAngleInt, sec5b_designAnglePS, designStartInt_def, designAngleTD_def,
    subcarrierFreq_def, lowerFreq_def]
  exact round_eq_of_abs_sub_lt_half (by norm_num)

/-- Evaluation of the integer distance-wrap index `designAlphaInt` on the 30 GHz XL-MIMO
configuration (`q = 0`). -/
theorem sec5b_designAlphaInt :
    designAlphaInt (30 * 10 ^ 9) (lowerFreq (30 * 10 ^ 9) (5 * 10 ^ 9))
      (upperFreq (30 * 10 ^ 9) (5 * 10 ^ 9)) (1 / 400) (1 / 10)
      (antennaSpacing (3 * 10 ^ 8) (30 * 10 ^ 9)) = 0 := by
  rw [designAlphaInt_def, lowerFreq_def, upperFreq_def, antennaSpacing_def, Int.floor_eq_iff]
  norm_num

/-- Evaluation of the phase-shifter distance parameter `designAlphaPS` on the 30 GHz XL-MIMO
configuration (`5577 / 9600 ≈ 0.58094`). -/
theorem sec5b_designAlphaPS :
    designAlphaPS (30 * 10 ^ 9) (lowerFreq (30 * 10 ^ 9) (5 * 10 ^ 9))
      (upperFreq (30 * 10 ^ 9) (5 * 10 ^ 9)) (1 / 400) (1 / 10)
      (antennaSpacing (3 * 10 ^ 8) (30 * 10 ^ 9)) = 5577 / 9600 := by
  rw [designAlphaPS_def, sec5b_designAlphaInt, lowerFreq_def, upperFreq_def, antennaSpacing_def]
  norm_num

/-- Evaluation of the minimum pilot count `algPilotCount` on the 30 GHz XL-MIMO configuration
(`K = 2`, since `minPilotBound ≈ 1.9524`). -/
theorem sec5b_algPilotCount :
    algPilotCount 128 1024 (19 / 20) (30 * 10 ^ 9) (5 * 10 ^ 9) (3 * 10 ^ 8) (1318 / 1000)
      (1 / 400) (1 / 10) = 2 := by
  rw [algPilotCount_def, show (1024 - 1 : ℕ) = 1023 by rfl, sec5b_designStartInt,
    sec5b_designAnglePS, sec5b_designAlphaInt, sec5b_designAlphaPS]
  have hceil : Nat.ceil (minPilotBound 128 (1318 / 1000) (30 * 10 ^ 9)
      (upperFreq (30 * 10 ^ 9) (5 * 10 ^ 9)) (3 * 10 ^ 8)
      (antennaSpacing (3 * 10 ^ 8) (30 * 10 ^ 9))
      (5577 / 9600) (20588 / 32125) 0 15) = 2 := by
    refine nat_ceil_eq_of_gt_of_le (by decide) ?_ ?_
    · rw [minPilotBound_def, upperFreq_def, antennaSpacing_def, antennaCount_def]; norm_num
    · rw [minPilotBound_def, upperFreq_def, antennaSpacing_def, antennaCount_def]; norm_num
  rw [hceil]
  decide

/-- Three-pilot validity on the 30 GHz XL-MIMO configuration: `minPilotBound ≤ 3`, so `K = 3`
interleaved pilots satisfy the 3 dB distance-domain spacing bound `Δα^{upper} / 3 ≤ 2 η_α^{f_H}`
and align ending directions at `pilotEndingAngle 3 k ∈ [-1, 1]`. -/
theorem sec5b_three_pilots_valid :
    let fL := lowerFreq (30 * 10 ^ 9) (5 * 10 ^ 9)
    let fH := upperFreq (30 * 10 ^ 9) (5 * 10 ^ 9)
    let fM := subcarrierFreq (30 * 10 ^ 9) (5 * 10 ^ 9) 1024 1023
    let d := antennaSpacing (3 * 10 ^ 8) (30 * 10 ^ 9)
    let pM := designAngleInt 128 1024 (19 / 20) fL (5 * 10 ^ 9)
    let θp := designAnglePS 128 1024 (19 / 20) fL (5 * 10 ^ 9)
    let θt0 := designAngleTD (30 * 10 ^ 9) fM θp pM
    let p1 := designStartInt (30 * 10 ^ 9) fL θt0 θp
    let q := designAlphaInt (30 * 10 ^ 9) fL fH (1 / 400) (1 / 10) d
    let αp := designAlphaPS (30 * 10 ^ 9) fL fH (1 / 400) (1 / 10) d
    minPilotBound 128 (1318 / 1000) (30 * 10 ^ 9) fH (3 * 10 ^ 8) d αp θp q p1 ≤ (3 : ℝ) ∧
      stripDistanceGap αp d θp q p1 / (3 : ℝ) ≤
        2 * distanceThreeDBWidth 128 (1318 / 1000) (30 * 10 ^ 9) (3 * 10 ^ 8) fH ∧
      (∀ k < 3,
        tdpsFocusAngle (30 * 10 ^ 9) fM (pilotAngleTD 3 k (30 * 10 ^ 9) fM θp pM) θp pM =
          pilotEndingAngle 3 k ∧
        pilotEndingAngle 3 k ∈ Set.Icc (-1 : ℝ) 1) := by
  intro fL fH fM d pM θp θt0 p1 q αp
  have hp1 : p1 = 15 := sec5b_designStartInt
  have hθp : θp = 20588 / 32125 := sec5b_designAnglePS
  have hq : q = 0 := sec5b_designAlphaInt
  have hαp : αp = 5577 / 9600 := sec5b_designAlphaPS
  have hmpb : minPilotBound 128 (1318 / 1000) (30 * 10 ^ 9) fH (3 * 10 ^ 8) d αp θp q p1 ≤
      (3 : ℝ) := by
    rw [hp1, hθp, hq, hαp, minPilotBound_def, show fH = _ from upperFreq_def ..,
      show d = _ from antennaSpacing_def .., antennaCount_def]
    norm_num
  have hθ_ne : θp + 2 * (p1 : ℝ) ≠ 0 := by rw [hp1, hθp]; norm_num
  have hfH : (0 : ℝ) < fH := by rw [show fH = _ from upperFreq_def ..]; norm_num
  refine ⟨hmpb, ?_, fun k hk ↦ ⟨by rw [tdpsFocusAngle_def, pilotAngleTD_def]; ring,
    pilotEndingAngle_mem_Icc hk⟩⟩
  have hgap3 := interleavedGap_le_two_eta (N := 128) (K := 3) (β := 1318 / 1000)
    (fc := 30 * 10 ^ 9) (fH := fH) (c := 3 * 10 ^ 8) (d := d) (αp := αp) (θp := θp)
    (q := q) (p1 := p1) (by decide) (by norm_num) (by norm_num) (by norm_num) hfH hθ_ne
    (by rw [Nat.cast_ofNat]; exact hmpb)
  rwa [Nat.cast_ofNat] at hgap3

/-! ### Counterexamples for Recorded Source Discrepancies -/

/-- Un-repaired angular curvature expression `(1 / 24) N_t² π² f² / f_c` omitting the square on
`f_c` in the denominator. -/
def paperAngleCurvature (N : ℕ) (f fc : ℝ) : ℝ :=
  (1 / 24 : ℝ) * (antennaCount N : ℝ) ^ 2 * Real.pi ^ 2 * f ^ 2 / fc

/-- Definitional equality for `paperAngleCurvature`. -/
theorem paperAngleCurvature_def (N : ℕ) (f fc : ℝ) :
    paperAngleCurvature N f fc =
      (1 / 24 : ℝ) * (antennaCount N : ℝ) ^ 2 * Real.pi ^ 2 * f ^ 2 / fc := by rfl

/-- Counterexample showing that `paperAngleCurvature` predicts a strictly negative array gain at
`Δθ = 1 / 10000` inside the 3 dB mainlobe (where the true array gain is at least `1 / √2`), and
fails to give an `O(‖(Δθ, Δα)‖³)` second-order Taylor approximation at `(0, 0)`. -/
theorem errata_prop1_sigma1_missing_fc_sq :
    let c : ℝ := 3 * 10 ^ 8
    let fc : ℝ := 10 ^ 10
    let f : ℝ := 10 ^ 10
    let d : ℝ := antennaSpacing c fc
    let k : ℝ := wavenumber c f
    let lam : ℝ := wavelength c f
    1 - paperAngleCurvature 64 f fc * (1 / 10000 : ℝ) ^ 2 < 0 ∧
      (1 / 10000 : ℝ) ≤ angleThreeDBWidth 64 fc f ∧
      1 / Real.sqrt 2 ≤ arrayGain 64 d (k * (1 / 10000)) 0 ∧
      ¬ ((fun p : ℝ × ℝ ↦
        arrayGain 64 d (k * p.1) (k * p.2) -
          (1 - paperAngleCurvature 64 f fc * p.1 ^ 2 -
            ringCurvatureAsymp 64 d lam * p.2 ^ 2)) =O[𝓝 (0, 0)]
        fun p : ℝ × ℝ ↦ ‖p‖ ^ 3) := by
  dsimp only
  have hθ_le : (1 / 10000 : ℝ) ≤ angleThreeDBWidth 64 (10 ^ 10) (10 ^ 10) := by
    rw [angleThreeDBWidth_def, antennaCount_def]; norm_num
  have hgain : 1 / Real.sqrt 2 ≤ arrayGain 64 (antennaSpacing (3 * 10 ^ 8) (10 ^ 10))
      (wavenumber (3 * 10 ^ 8) (10 ^ 10) * (1 / 10000)) 0 := by
    have h := arrayGain_farField_threeDB_of_abs_le 64 (c := 3 * 10 ^ 8) (fc := 10 ^ 10)
      (f := 10 ^ 10) (θ := 1 / 10000) (θbar := 0)
      (by norm_num) (by norm_num) (by norm_num) (by simpa using hθ_le)
    simpa using h
  refine ⟨?_, hθ_le, hgain, ?_⟩
  · rw [paperAngleCurvature_def, antennaCount_def]
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    nlinarith
  · intro hbad
    have hexact4 := proposition1_arrayGain_taylor 64 (c := 3 * 10 ^ 8) (fc := 10 ^ 10)
      (f := 10 ^ 10) (by norm_num) (by norm_num) (by norm_num)
    have h43 : (fun p : ℝ × ℝ ↦ ‖p‖ ^ 4) =O[𝓝 (0, 0)] fun p : ℝ × ℝ ↦ ‖p‖ ^ 3 :=
      (Asymptotics.isLittleO_norm_pow_norm_pow (by norm_num : 3 < 4)).isBigO
    have hexact3 := hexact4.trans h43
    set Δσ₁ : ℝ := paperAngleCurvature 64 (10 ^ 10) (10 ^ 10) -
      angleCurvatureExact 64 (10 ^ 10) (10 ^ 10)
    set Δσ₂ : ℝ := ringCurvatureAsymp 64 (antennaSpacing (3 * 10 ^ 8) (10 ^ 10))
        (wavelength (3 * 10 ^ 8) (10 ^ 10)) -
      ringCurvatureExact 64 (antennaSpacing (3 * 10 ^ 8) (10 ^ 10))
        (wavelength (3 * 10 ^ 8) (10 ^ 10))
    have hdiff : (fun p : ℝ × ℝ ↦ Δσ₁ * p.1 ^ 2 + Δσ₂ * p.2 ^ 2) =O[𝓝 (0, 0)]
        fun p : ℝ × ℝ ↦ ‖p‖ ^ 3 :=
      (hbad.sub hexact3).congr (fun p ↦ by dsimp [Δσ₁, Δσ₂]; ring) (fun _ ↦ rfl)
    have hemb : Tendsto (fun t : ℝ ↦ (t, (0 : ℝ))) (𝓝 0) (𝓝 (0, 0)) :=
      (continuous_id.prodMk continuous_const).tendsto 0
    have h1d := hdiff.comp_tendsto hemb
    rw [Asymptotics.isBigO_iff] at h1d
    obtain ⟨C, hC⟩ := h1d
    rw [Metric.eventually_nhds_iff] at hC
    obtain ⟨ε, hε, hbd⟩ := hC
    have hΔpos : 0 < Δσ₁ := by
      dsimp only [Δσ₁]
      rw [paperAngleCurvature_def, angleCurvatureExact_def, antennaCount_def]
      have hpi2 : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
      nlinarith
    set M : ℝ := max C 1
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
    set t : ℝ := min (ε / 2) (Δσ₁ / (2 * M))
    have ht_pos : 0 < t := lt_min (half_pos hε) (div_pos hΔpos (mul_pos two_pos hM_pos))
    have ht_lt : dist t 0 < ε := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
    have ht_bd := hbd ht_lt
    have hlhs : ‖((fun p : ℝ × ℝ ↦ Δσ₁ * p.1 ^ 2 + Δσ₂ * p.2 ^ 2) ∘
        fun t : ℝ ↦ (t, (0 : ℝ))) t‖ = Δσ₁ * t ^ 2 := by
      simp only [Function.comp_apply, zero_pow two_ne_zero, mul_zero, add_zero, Real.norm_eq_abs]
      exact abs_of_pos (mul_pos hΔpos (sq_pos_of_pos ht_pos))
    have hrhs : ‖((fun p : ℝ × ℝ ↦ ‖p‖ ^ 3) ∘ fun t : ℝ ↦ (t, (0 : ℝ))) t‖ = t ^ 3 := by
      simp only [Function.comp_apply, Prod.norm_def, Real.norm_eq_abs, abs_zero]
      rw [abs_of_pos ht_pos, max_eq_left ht_pos.le, abs_of_pos (pow_pos ht_pos 3)]
    rw [hlhs, hrhs] at ht_bd
    have ht_le_C : Δσ₁ * t ^ 2 ≤ (M * t) * t ^ 2 := by
      have hCM : C ≤ M := le_max_left C 1
      nlinarith [pow_pos ht_pos 3]
    have hΔ_le : Δσ₁ ≤ M * t := le_of_mul_le_mul_right ht_le_C (sq_pos_of_pos ht_pos)
    have hMt : M * t ≤ Δσ₁ / 2 := by
      calc M * t ≤ M * (Δσ₁ / (2 * M)) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) hM_pos.le
        _ = Δσ₁ / 2 := by field_simp [hM_pos.ne']
    linarith

/-- Universally quantifying the integer wrap index inside the angular or distance-domain parameter
comprehension yields the empty set. -/
theorem errata_quantified_comprehension_empty (B₀ A₀ : ℝ) {d : ℝ} (hd : d ≠ 0) :
    {θp : ℝ | ∀ p : ℤ, θp + 2 * (p : ℝ) ≤ B₀} = ∅ ∧
      {αp : ℝ | ∀ q : ℤ, A₀ ≤ αp + 2 * (q : ℝ) / d} = ∅ := by
  refine ⟨Set.eq_empty_iff_forall_notMem.mpr fun θp hθ ↦ ?_,
    Set.eq_empty_iff_forall_notMem.mpr fun αp hα ↦ ?_⟩
  · let p : ℤ := ⌊(B₀ - θp) / 2⌋ + 1
    have hp_gt : (B₀ - θp) / 2 < (p : ℝ) := by
      dsimp only [p]; push_cast; exact Int.lt_floor_add_one _
    linarith [hθ p]
  · rcases lt_or_gt_of_ne hd with hd_neg | hd_pos
    · let q : ℤ := ⌊(αp - A₀) * (-d) / 2⌋ + 1
      have hq_gt : (αp - A₀) * (-d) / 2 < (q : ℝ) := by
        dsimp only [q]; push_cast; exact Int.lt_floor_add_one _
      have h2d_neg : 2 / d < 0 := div_neg_of_pos_of_neg two_pos hd_neg
      have hmul := mul_lt_mul_of_neg_left hq_gt h2d_neg
      have hlhs : (2 / d) * ((αp - A₀) * (-d) / 2) = A₀ - αp := by
        field_simp [hd_neg.ne']; ring
      rw [hlhs] at hmul
      have hq_bd := hα q
      rw [show 2 * (q : ℝ) / d = (2 / d) * (q : ℝ) by ring] at hq_bd
      linarith
    · let q : ℤ := -(⌊(αp - A₀) * d / 2⌋ + 1)
      have hq_lt : (q : ℝ) < (A₀ - αp) * d / 2 := by
        have hgt : (αp - A₀) * d / 2 < (⌊(αp - A₀) * d / 2⌋ : ℝ) + 1 :=
          Int.lt_floor_add_one _
        have hneg : -((αp - A₀) * d / 2) = (A₀ - αp) * d / 2 := by ring
        dsimp only [q]; push_cast; linarith
      have h2d_pos : 0 < 2 / d := div_pos two_pos hd_pos
      have hmul := mul_lt_mul_of_pos_left hq_lt h2d_pos
      have hrhs : (2 / d) * ((A₀ - αp) * d / 2) = A₀ - αp := by
        field_simp [hd_pos.ne']
      rw [hrhs] at hmul
      have hq_bd := hα q
      rw [show 2 * (q : ℝ) / d = (2 / d) * (q : ℝ) by ring] at hq_bd
      linarith

/-- On the 10 GHz XL-MIMO configuration, a positive angular-split parameter `θp = 1 / 100` with
`p = 0` satisfies both the uniform and per-subcarrier adjacent-spacing bounds, yet the physical
direction `θbar = -1 ∈ [-1, 1]` lies strictly outside the 3 dB beamwidth of every subcarrier. -/
theorem errata_lemma1_unscanned_direction :
    let fc : ℝ := 10 ^ 10
    let B : ℝ := 2 * 10 ^ 9
    let θp : ℝ := 1 / 100
    let θt : ℝ := designAngleTD fc (subcarrierFreq fc B 512 511) θp 0
    0 < θp + 2 * ((0 : ℤ) : ℝ) ∧
      θp + 2 * ((0 : ℤ) : ℝ) ≤
        1.76 * lowerFreq fc B * (512 : ℝ) / ((antennaCount 64 : ℝ) * B) ∧
      (∀ m, m + 1 < 512 →
        θp + 2 * ((0 : ℤ) : ℝ) ≤
          (0.88 / (antennaCount 64 : ℝ)) *
            (subcarrierFreq fc B 512 m + subcarrierFreq fc B 512 (m + 1)) *
              ((512 : ℝ) / B)) ∧
      ((-1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 ∧
        ∀ m < 512,
          angleThreeDBWidth 64 fc (subcarrierFreq fc B 512 m) <
            |tdpsFocusAngle fc (subcarrierFreq fc B 512 m) θt θp 0 - (-1)|) := by
  set fc : ℝ := 10 ^ 10
  set B : ℝ := 2 * 10 ^ 9
  set θp : ℝ := 1 / 100
  set θt : ℝ := designAngleTD fc (subcarrierFreq fc B 512 511) θp 0
  have hfL : 0 < lowerFreq fc B := by rw [lowerFreq_def]; norm_num [fc, B]
  have hθ : 0 < θp + 2 * ((0 : ℤ) : ℝ) := by norm_num [θp]
  have hunif : θp + 2 * ((0 : ℤ) : ℝ) ≤
      1.76 * lowerFreq fc B * (512 : ℝ) / ((antennaCount 64 : ℝ) * B) := by
    rw [lowerFreq_def, antennaCount_def]; norm_num [fc, B, θp]
  refine ⟨hθ, hunif, fun m hm ↦ ?_, ⟨by norm_num, fun m hm ↦ ?_⟩⟩
  · exact (lemma1_uniform_bound (N := 64) (M := 512) (m := m) (θt := θt) (p := 0) (pM := 0)
      hfL (by norm_num [B]) hm le_rfl hθ hunif).1
  · have hm_le : m ≤ 511 := by omega
    have hfm_pos : 0 < subcarrierFreq fc B 512 m := subcarrierFreq_pos hfL (by norm_num [B]) hm
    have hfm_gt : lowerFreq fc B < subcarrierFreq fc B 512 m :=
      (subcarrierFreq_mem_Ioo (by norm_num [B]) hm).1
    have hfm_le : subcarrierFreq fc B 512 m ≤ subcarrierFreq fc B 512 511 :=
      subcarrierFreq_mono (by norm_num [B]) hm_le
    have hθ_ge_one : 1 ≤ tdpsFocusAngle fc (subcarrierFreq fc B 512 m) θt θp 0 := by
      have h1 := tdpsFocusAngle_designAngleTD_eq_one fc (subcarrierFreq fc B 512 511) θp 0
      rcases eq_or_lt_of_le hfm_le with heq | hlt
      · rw [heq]; exact h1.ge
      · have hgt := tdpsFocusAngle_strictAntiOn_of_pos (fc := fc) (θt := θt)
          (by norm_num [fc]) hθ hfm_pos (lt_trans hfm_pos hlt) hlt
        dsimp only at hgt
        linarith [h1]
    have habs_ge : (2 : ℝ) ≤ |tdpsFocusAngle fc (subcarrierFreq fc B 512 m) θt θp 0 - (-1)| := by
      rw [abs_of_nonneg (by linarith)]; linarith
    have hη_lt : angleThreeDBWidth 64 fc (subcarrierFreq fc B 512 m) < 2 := by
      rw [angleThreeDBWidth_def, antennaCount_def]
      have hden_gt : ((2 * 64 + 1 : ℕ) : ℝ) * lowerFreq fc B <
          ((2 * 64 + 1 : ℕ) : ℝ) * subcarrierFreq fc B 512 m :=
        mul_lt_mul_of_pos_left hfm_gt (by norm_num)
      have hle_L := div_lt_div_of_pos_left (by norm_num [fc] : (0 : ℝ) < 0.88 * fc)
        (mul_pos (by norm_num) hfL) hden_gt
      have hL_val : 0.88 * fc / (((2 * 64 + 1 : ℕ) : ℝ) * lowerFreq fc B) < 2 := by
        rw [lowerFreq_def]; norm_num [fc, B]
      exact lt_trans hle_L hL_val
    exact lt_of_lt_of_le hη_lt habs_ge

/-- Using the unit-norm `psBeamformer` (which includes `1 / √N_t` entrywise) in the Hadamard
product scales the resulting array gain by an extra factor `1 / √N_t`. -/
theorem norm_tdBeamformer_hadamard_psBeamformer (N : ℕ) (d k kc θ α θt αt θp αp : ℝ) :
    ‖(Matrix.transpose (Matrix.hadamard (toColVector (tdBeamformer N d k θt αt))
        (toColVector (psBeamformer N d kc θp αp))) *
          toColVector (fresnelArrayResponse N d k θ α)) 0 0‖ =
      (1 / Real.sqrt (antennaCount N : ℝ)) *
        arrayGain N d (k * θ - k * θt - kc * θp) (k * α - k * αt - kc * αp) := by
  have hentry : (Matrix.transpose (Matrix.hadamard (toColVector (tdBeamformer N d k θt αt))
        (toColVector (psBeamformer N d kc θp αp))) *
          toColVector (fresnelArrayResponse N d k θ α)) 0 0 =
      ((1 / Real.sqrt (antennaCount N : ℝ) : ℝ) : ℂ) *
        (Matrix.transpose (Matrix.hadamard (toColVector (tdBeamformer N d k θt αt))
          (toColVector (psPhaseShift N d kc θp αp))) *
            toColVector (fresnelArrayResponse N d k θ α)) 0 0 := by
    rw [Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.transpose_apply, Matrix.hadamard_apply, toColVector_apply,
      psBeamformer_apply, psPhaseShift_apply]
    ring
  rw [hentry, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity), norm_tdpsTranspose_fresnelArrayResponse]

/-- Concrete 10 GHz XL-MIMO evaluation showing that the Hadamard product with `psBeamformer`
at the aligned origin yields `1 / √129` rather than `arrayGain 64 d 0 0 = 1`. -/
theorem errata_psBeamformer_hadamard_scale :
    let d : ℝ := antennaSpacing (3 * 10 ^ 8) (10 ^ 10)
    let k : ℝ := wavenumber (3 * 10 ^ 8) (10 ^ 10)
    ‖(Matrix.transpose (Matrix.hadamard (toColVector (tdBeamformer 64 d k 0 0))
        (toColVector (psBeamformer 64 d k 0 0))) *
          toColVector (fresnelArrayResponse 64 d k 0 0)) 0 0‖ = 1 / Real.sqrt 129 ∧
      (1 / Real.sqrt 129 : ℝ) ≠ arrayGain 64 d 0 0 := by
  dsimp only
  rw [norm_tdBeamformer_hadamard_psBeamformer]
  simp only [mul_zero, sub_self, arrayGain_zero_zero, mul_one, antennaCount_def]
  refine ⟨by norm_num, ?_⟩
  intro heq
  have hsq129 : Real.sqrt 129 ^ 2 = 129 := Real.sq_sqrt (by norm_num)
  have hs1 : Real.sqrt 129 = 1 := by
    have hpos : (0 : ℝ) < Real.sqrt 129 := Real.sqrt_pos.mpr (by norm_num)
    field_simp [hpos.ne'] at heq
    linarith
  rw [hs1] at hsq129
  norm_num at hsq129

/-- For `N = 1` (`N_t = 3`) and any `d > 0`, the Dirichlet sinc `dirichletKernelSinc 1 1` is
strictly negative (`-1 / 3`), whereas the far-field array gain `arrayGain 1 d (π / d) 0` equals
`1 / 3`. -/
theorem errata_dirichlet_signed_sidelobe {d : ℝ} (hd : 0 < d) :
    dirichletKernelSinc 1 1 = -1 / 3 ∧
      dirichletKernelSinc 1 1 < 0 ∧
      arrayGain 1 d (Real.pi / d) 0 = 1 / 3 ∧
      arrayGain 1 d (Real.pi / d) 0 ≠ dirichletKernelSinc 1 (d * (Real.pi / d) / Real.pi) := by
  have hdir : dirichletKernelSinc 1 1 = -1 / 3 := by
    have hsin_den : Real.sin (Real.pi * 1 / 2) = 1 := by
      rw [mul_one]; exact Real.sin_pi_div_two
    rw [dirichletKernelSinc_eq_sin_div 1 (by rw [hsin_den]; exact one_ne_zero), hsin_den,
      antennaCount_def]
    have hsin_num : Real.sin (((2 * 1 + 1 : ℕ) : ℝ) * Real.pi * 1 / 2) = -1 := by
      rw [show ((2 * 1 + 1 : ℕ) : ℝ) * Real.pi * 1 / 2 = Real.pi / 2 + Real.pi by
        push_cast; ring, Real.sin_add_pi, Real.sin_pi_div_two]
    rw [hsin_num]
    norm_num
  have harg : d * (Real.pi / d) / Real.pi = 1 := by
    field_simp [hd.ne', Real.pi_ne_zero]
  have hgain : arrayGain 1 d (Real.pi / d) 0 = 1 / 3 := by
    rw [arrayGain_zero_right_eq_abs_dirichletKernelSinc, harg, hdir]
    norm_num
  refine ⟨hdir, by linarith, hgain, ?_⟩
  rw [hgain, harg, hdir]
  norm_num

/-- At the lower band edge `f_L = 9` GHz of the 10 GHz / 2 GHz wideband system with `θ_t' = 0` and
`θ_p' = 1`, no integer wrap index `p : ℤ` places `tdpsFocusAngle` inside `[-1, 1]`. -/
theorem errata_lower_band_angle_wrap_gap (p : ℤ) :
    tdpsFocusAngle (10 ^ 10) (lowerFreq (10 ^ 10) (2 * 10 ^ 9)) 0 1 p ∉
      Set.Icc (-1 : ℝ) 1 := by
  rw [Set.mem_Icc, tdpsFocusAngle_def, lowerFreq_def]
  rintro ⟨hlo, hhi⟩
  rcases le_or_gt 0 p with hp | hp
  · have hp' : (0 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    linarith
  · have hp1 : p ≤ -1 := by omega
    have hp' : (p : ℝ) ≤ -1 := by exact_mod_cast hp1
    linarith

/-- On `N = 64` and any `d > 0`, the half-period shift `(π / d, π / d²)` achieves global maximum
array gain `1`, yet is not of the full-period form `(2 p π / d, 2 q π / d²)`. -/
theorem errata_half_period_extra_maximizer {d : ℝ} (hd : 0 < d) :
    arrayGain 64 d (Real.pi / d) (Real.pi / d ^ 2) = 1 ∧
      ¬ ∃ p q : ℤ,
        Real.pi / d = 2 * (p : ℝ) * Real.pi / d ∧
        Real.pi / d ^ 2 = 2 * (q : ℝ) * Real.pi / d ^ 2 := by
  refine ⟨?_, ?_⟩
  · simpa using arrayGain_eq_one_of_parity 64 hd.ne' (a := 1) (b := 1) (by omega)
  · rintro ⟨p, _, hp, _⟩
    have h2p : (1 : ℝ) = 2 * (p : ℝ) := by
      field_simp [hd.ne', Real.pi_ne_zero] at hp
      exact hp
    have hint : (2 * p : ℤ) = 1 := by exact_mod_cast h2p.symm
    omega

/-- Un-repaired Fresnel upper-limit expression `√((N_t² d² / (2 λ)) Δα)` containing an extra
factor of `2` in the denominator inside the square root. -/
def paperFresnelBeta (N : ℕ) (d lam Δα : ℝ) : ℝ :=
  Real.sqrt ((antennaCount N : ℝ) ^ 2 * d ^ 2 / (2 * lam) * Δα)

/-- Definitional equality for `paperFresnelBeta`. -/
theorem paperFresnelBeta_def (N : ℕ) (d lam Δα : ℝ) :
    paperFresnelBeta N d lam Δα =
      Real.sqrt ((antennaCount N : ℝ) ^ 2 * d ^ 2 / (2 * lam) * Δα) := by rfl

/-- Inverting `paperFresnelBeta` via `β² λ / (N_t² d²)` recovers `Δα / 2` rather than `Δα` for all
positive `d`, `λ`, and `Δα`. -/
theorem errata_appendixB_beta_factor_two (N : ℕ) {d lam Δα : ℝ}
    (hd : 0 < d) (hlam : 0 < lam) (hΔα : 0 < Δα) :
    paperFresnelBeta N d lam Δα ^ 2 * lam / ((antennaCount N : ℝ) ^ 2 * d ^ 2) = Δα / 2 ∧
      Δα / 2 ≠ Δα := by
  have hNt : (antennaCount N : ℝ) ≠ 0 := (antennaCount_cast_pos N).ne'
  rw [paperFresnelBeta_def, Real.sq_sqrt (by positivity)]
  exact ⟨by field_simp [hNt, hd.ne', hlam.ne'], by linarith⟩

end Papers.arxiv_2406_07989
