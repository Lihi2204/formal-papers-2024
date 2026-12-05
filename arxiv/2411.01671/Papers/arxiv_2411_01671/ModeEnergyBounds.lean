module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaume de Haro, Llibert Aresté Saló, Supriya
   Pan, "Gravitational reheating formulas and bounds in oscillating backgrounds",
   arXiv:2411.01671 (v1), https://arxiv.org/abs/2411.01671. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_01671.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Papers.arxiv_2411_01671.AdiabaticBounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Infrared and Ultraviolet Mode Energy Density Bounds

Formalizes the infrared mode energy integral suppression, Standard Model reheating prefactor
bounds, AM–GM Bogoliubov upper bound on `|β_k|`, ultraviolet energy-density integral bound on
`⟨ρ_END⟩`, and resulting upper bound on `Θ₁` from Section IV of `arXiv:2411.01671v1`
("Gravitational reheating formulas and bounds in oscillating backgrounds" by J. de Haro,
L. Aresté Saló, and S. Pan), under standard Lean axioms.

## Main results

* `irModeEnergyContrib`, `irModeEnergyContrib_le`, `irThetaBar_le`,
  `irTempContrib_approx_efolds_lt`, `irTempContrib_exact_efolds_lt`: infrared mode energy
  contribution bound `I_END ≤ H_i ^ 4 / (6 * π ^ 2) * (a_i / a_END) ^ 3`, its `Θ̄₁` bound, and
  suppression below `2e-23 * M_pl` when `a_i ≤ exp (-22) * a_END`.
* `reheatingTempPrefactor_gRehSM_gt_half`, `reheatingTempPrefactor_gRehSM_lt`: sharp bounds
  `0.5 < (90 / (π ^ 2 * 106.75)) ^ (1 / 4) < 0.55`.
* `integral_adiabaticIntegrand_le`, `bogoliubovBeta_norm_le`, `uvEnergyDensity_le_of_betaSq_le`,
  `thetaOne_le`: AM–GM integral bound on `|β_k|`, ultraviolet energy-density integral bound on
  `⟨ρ_END⟩`, and resulting upper bound on `Θ₁`.
-/

public section

namespace Papers.arxiv_2411_01671

/-! ### Infrared Mode Energy Integral Bound `I_END` -/

/-- Energy-density contribution of infrared modes `0 ≤ k ≤ a_i * H_i` at the end of
inflation. -/
@[expose] noncomputable def irModeEnergyContrib (a_END a_i H_i mχ : ℝ) (βSq : ℝ → ℝ) : ℝ :=
  (1 / (2 * Real.pi ^ 2 * a_END ^ 4)) *
    ∫ k in (0 : ℝ)..(a_i * H_i), modeFreq k mχ (fun _ ↦ a_END) 0 * k ^ 2 * βSq k

/-- Function-level unfolding of `irModeEnergyContrib`. -/
lemma irModeEnergyContrib_def (a_END a_i H_i mχ : ℝ) (βSq : ℝ → ℝ) :
    irModeEnergyContrib a_END a_i H_i mχ βSq =
      (1 / (2 * Real.pi ^ 2 * a_END ^ 4)) *
        ∫ k in (0 : ℝ)..(a_i * H_i), modeFreq k mχ (fun _ ↦ a_END) 0 * k ^ 2 * βSq k := rfl

/-- Pointwise evaluation of `irModeEnergyContrib`. -/
@[simp, grind =]
lemma irModeEnergyContrib_apply (a_END a_i H_i mχ : ℝ) (βSq : ℝ → ℝ) :
    irModeEnergyContrib a_END a_i H_i mχ βSq =
      (1 / (2 * Real.pi ^ 2 * a_END ^ 4)) *
        ∫ k in (0 : ℝ)..(a_i * H_i), modeFreq k mχ (fun _ ↦ a_END) 0 * k ^ 2 * βSq k := rfl

/-- Sufficient condition ensuring `ω_{k,END} ≤ a_END * H_i` on `0 ≤ k ≤ a_i * H_i`:
`a_i ^ 2 * H_i ^ 2 + mχ ^ 2 * a_END ^ 2 ≤ a_END ^ 2 * H_i ^ 2`. -/
lemma modeFreq_end_le_of_sq_sum_le {k mχ a_END a_i H_i : ℝ}
    (haE : 0 ≤ a_END) (hHi : 0 ≤ H_i) (hk0 : 0 ≤ k) (hk : k ≤ a_i * H_i)
    (hsq : a_i ^ 2 * H_i ^ 2 + mχ ^ 2 * a_END ^ 2 ≤ a_END ^ 2 * H_i ^ 2) :
    modeFreq k mχ (fun _ ↦ a_END) 0 ≤ a_END * H_i := by
  rw [modeFreq_apply, ← Real.sqrt_sq (mul_nonneg haE hHi)]
  apply Real.sqrt_le_sqrt
  have hk2 : k ^ 2 ≤ (a_i * H_i) ^ 2 := sq_le_sq' (by linarith) hk
  nlinarith

/-- Dropping `|β_k| ^ 2 ≤ 1` inside the infrared mode energy integral. -/
lemma irModeEnergyContrib_le_integral_one {a_END a_i H_i mχ : ℝ} {βSq : ℝ → ℝ}
    (haE : 0 < a_END) (hai : 0 ≤ a_i) (hHi : 0 ≤ H_i)
    (hcont : ContinuousOn βSq (Set.Icc 0 (a_i * H_i)))
    (hβ_le : ∀ k ∈ Set.Icc 0 (a_i * H_i), βSq k ≤ 1) :
    irModeEnergyContrib a_END a_i H_i mχ βSq ≤
      (1 / (2 * Real.pi ^ 2 * a_END ^ 4)) *
        ∫ k in (0 : ℝ)..(a_i * H_i), modeFreq k mχ (fun _ ↦ a_END) 0 * k ^ 2 := by
  rw [irModeEnergyContrib_apply]
  have hab : (0 : ℝ) ≤ a_i * H_i := mul_nonneg hai hHi
  have hcont_ω : Continuous (fun k ↦ modeFreq k mχ (fun _ ↦ a_END) 0 * k ^ 2) := by
    have hω : Continuous (fun k ↦ modeFreq k mχ (fun _ ↦ a_END) 0) :=
      ((continuous_pow 2).add continuous_const).sqrt
    exact hω.mul (continuous_pow 2)
  have hf_int : IntervalIntegrable
      (fun k ↦ modeFreq k mχ (fun _ ↦ a_END) 0 * k ^ 2 * βSq k)
      MeasureTheory.volume 0 (a_i * H_i) := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    exact (hcont_ω.continuousOn.mul hcont).integrableOn_Icc
  have hg_int : IntervalIntegrable
      (fun k ↦ modeFreq k mχ (fun _ ↦ a_END) 0 * k ^ 2)
      MeasureTheory.volume 0 (a_i * H_i) :=
    hcont_ω.intervalIntegrable 0 (a_i * H_i)
  have hint_mono :
      ∫ k in (0 : ℝ)..(a_i * H_i), modeFreq k mχ (fun _ ↦ a_END) 0 * k ^ 2 * βSq k ≤
      ∫ k in (0 : ℝ)..(a_i * H_i), modeFreq k mχ (fun _ ↦ a_END) 0 * k ^ 2 := by
    refine intervalIntegral.integral_mono_on hab hf_int hg_int ?_
    intro k hk
    have hnn : 0 ≤ modeFreq k mχ (fun _ ↦ a_END) 0 * k ^ 2 :=
      mul_nonneg (modeFreq_nonneg _ _ _ _) (sq_nonneg _)
    calc
      modeFreq k mχ (fun _ ↦ a_END) 0 * k ^ 2 * βSq k
          ≤ modeFreq k mχ (fun _ ↦ a_END) 0 * k ^ 2 * 1 :=
        mul_le_mul_of_nonneg_left (hβ_le k hk) hnn
      _ = modeFreq k mχ (fun _ ↦ a_END) 0 * k ^ 2 := mul_one _
  have hpre_nn : 0 ≤ 1 / (2 * Real.pi ^ 2 * a_END ^ 4) := by positivity
  exact mul_le_mul_of_nonneg_left hint_mono hpre_nn

/-- Infrared mode energy bound `I_END ≤ H_i ^ 4 / (6 * π ^ 2) * (a_i / a_END) ^ 3` when
`0 ≤ βSq ≤ 1` and `ω_{k,END} ≤ a_END * H_i` on `[0, a_i * H_i]`. -/
lemma irModeEnergyContrib_le {a_END a_i H_i mχ : ℝ} {βSq : ℝ → ℝ}
    (haE : 0 < a_END) (hai : 0 ≤ a_i) (hHi : 0 ≤ H_i)
    (hcont : ContinuousOn βSq (Set.Icc 0 (a_i * H_i)))
    (hβ : ∀ k ∈ Set.Icc 0 (a_i * H_i), 0 ≤ βSq k ∧ βSq k ≤ 1)
    (hω_le : ∀ k ∈ Set.Icc 0 (a_i * H_i), modeFreq k mχ (fun _ ↦ a_END) 0 ≤ a_END * H_i) :
    irModeEnergyContrib a_END a_i H_i mχ βSq ≤
      H_i ^ 4 / (6 * Real.pi ^ 2) * (a_i / a_END) ^ 3 := by
  have hab : (0 : ℝ) ≤ a_i * H_i := mul_nonneg hai hHi
  have h1 := irModeEnergyContrib_le_integral_one (mχ := mχ) haE hai hHi hcont
    (fun k hk ↦ (hβ k hk).2)
  have hcont_ω : Continuous (fun k ↦ modeFreq k mχ (fun _ ↦ a_END) 0 * k ^ 2) :=
    (((continuous_pow 2).add continuous_const).sqrt).mul (continuous_pow 2)
  have hcont_rhs : Continuous (fun k ↦ a_END * H_i * k ^ 2) :=
    continuous_const.mul (continuous_pow 2)
  have hint_mono :
      ∫ k in (0 : ℝ)..(a_i * H_i), modeFreq k mχ (fun _ ↦ a_END) 0 * k ^ 2 ≤
      ∫ k in (0 : ℝ)..(a_i * H_i), a_END * H_i * k ^ 2 := by
    refine intervalIntegral.integral_mono_on hab
      (hcont_ω.intervalIntegrable 0 (a_i * H_i))
      (hcont_rhs.intervalIntegrable 0 (a_i * H_i)) ?_
    intro k hk
    exact mul_le_mul_of_nonneg_right (hω_le k hk) (sq_nonneg k)
  have hint_eval :
      ∫ k in (0 : ℝ)..(a_i * H_i), a_END * H_i * k ^ 2 =
        a_END * H_i * ((a_i * H_i) ^ 3 / 3) := by
    have hftc :
        ∫ k in (0 : ℝ)..(a_i * H_i), k ^ 2 = (a_i * H_i) ^ 3 / 3 - (0 : ℝ) ^ 3 / 3 := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun k : ℝ ↦ k ^ 3 / 3) ?_ ?_
      · intro k _
        have hd := (hasDerivAt_pow 3 k).div_const (3 : ℝ)
        simpa using hd
      · exact (continuous_pow 2).intervalIntegrable 0 (a_i * H_i)
    rw [intervalIntegral.integral_const_mul, hftc]
    ring
  have hpre_nn : 0 ≤ 1 / (2 * Real.pi ^ 2 * a_END ^ 4) := by positivity
  have h2 := mul_le_mul_of_nonneg_left (hint_mono.trans_eq hint_eval) hpre_nn
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hid :
      (1 / (2 * Real.pi ^ 2 * a_END ^ 4)) * (a_END * H_i * ((a_i * H_i) ^ 3 / 3)) =
        H_i ^ 4 / (6 * Real.pi ^ 2) * (a_i / a_END) ^ 3 := by
    field_simp [haE.ne', hpi]
    ring
  exact h1.trans (h2.trans_eq hid)

/-- Bound on the infrared energy-density fraction `Θ̄₁ = I_END / (3 * H_END ^ 2 * M_pl ^ 2)`. -/
lemma irThetaBar_le {I_END a_END a_i H_i H_END Mpl : ℝ}
    (hI : I_END ≤ H_i ^ 4 / (6 * Real.pi ^ 2) * (a_i / a_END) ^ 3) :
    I_END / (3 * H_END ^ 2 * Mpl ^ 2) ≤
      H_i ^ 4 / (18 * Real.pi ^ 2 * H_END ^ 2 * Mpl ^ 2) * (a_i / a_END) ^ 3 := by
  have hden_nn : 0 ≤ 3 * H_END ^ 2 * Mpl ^ 2 := by positivity
  have h1 := div_le_div_of_nonneg_right hI hden_nn
  have hid :
      (H_i ^ 4 / (6 * Real.pi ^ 2) * (a_i / a_END) ^ 3) / (3 * H_END ^ 2 * Mpl ^ 2) =
        H_i ^ 4 / (18 * Real.pi ^ 2 * H_END ^ 2 * Mpl ^ 2) * (a_i / a_END) ^ 3 := by
    ring
  rwa [hid] at h1

/-- Infrared contribution to the maximum reheating temperature under the `5e-1` prefactor:
`5e-1 * √(Θ̄₁ * H_END * M_pl) ≤ 4e-2 * (H_i ^ 2 / √(H_END * M_pl)) * (a_i / a_END) ^ (3 / 2)`.
-/
lemma irTempContrib_approx_le {Θbar₁ a_END a_i H_i H_END Mpl : ℝ}
    (haE : 0 < a_END) (hai : 0 ≤ a_i) (hHE : 0 < H_END) (hM : 0 < Mpl)
    (hΘ : Θbar₁ ≤ H_i ^ 4 / (18 * Real.pi ^ 2 * H_END ^ 2 * Mpl ^ 2) * (a_i / a_END) ^ 3) :
    (5 * (10 : ℝ) ^ (-1 : ℝ)) * Real.sqrt (Θbar₁ * H_END * Mpl) ≤
      (5 * (10 : ℝ) ^ (-1 : ℝ)) *
        Real.sqrt (H_i ^ 4 / (18 * Real.pi ^ 2 * H_END * Mpl) * (a_i / a_END) ^ 3) ∧
    (5 * (10 : ℝ) ^ (-1 : ℝ)) *
        Real.sqrt (H_i ^ 4 / (18 * Real.pi ^ 2 * H_END * Mpl) * (a_i / a_END) ^ 3) ≤
      (4 * (10 : ℝ) ^ (-2 : ℝ)) * (H_i ^ 2 / Real.sqrt (H_END * Mpl)) *
        (a_i / a_END) ^ ((3 : ℝ) / 2) := by
  have hHM_pos : 0 < H_END * Mpl := mul_pos hHE hM
  have hmul : Θbar₁ * H_END * Mpl ≤
      H_i ^ 4 / (18 * Real.pi ^ 2 * H_END * Mpl) * (a_i / a_END) ^ 3 := by
    have h1 := mul_le_mul_of_nonneg_right hΘ hHM_pos.le
    have hid :
        H_i ^ 4 / (18 * Real.pi ^ 2 * H_END ^ 2 * Mpl ^ 2) * (a_i / a_END) ^ 3 *
            (H_END * Mpl) =
          H_i ^ 4 / (18 * Real.pi ^ 2 * H_END * Mpl) * (a_i / a_END) ^ 3 := by
      field_simp [hHE.ne', hM.ne']
    nlinarith [hid]
  have hsqrt1 : Real.sqrt (Θbar₁ * H_END * Mpl) ≤
      Real.sqrt (H_i ^ 4 / (18 * Real.pi ^ 2 * H_END * Mpl) * (a_i / a_END) ^ 3) :=
    Real.sqrt_le_sqrt hmul
  have hpart1 :
      (5 * (10 : ℝ) ^ (-1 : ℝ)) * Real.sqrt (Θbar₁ * H_END * Mpl) ≤
        (5 * (10 : ℝ) ^ (-1 : ℝ)) *
          Real.sqrt (H_i ^ 4 / (18 * Real.pi ^ 2 * H_END * Mpl) * (a_i / a_END) ^ 3) :=
    mul_le_mul_of_nonneg_left hsqrt1 (by norm_num)
  refine ⟨hpart1, ?_⟩
  have hratio_nn : 0 ≤ a_i / a_END := div_nonneg hai haE.le
  have hrpow_sq : ((a_i / a_END) ^ ((3 : ℝ) / 2)) ^ 2 = (a_i / a_END) ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hratio_nn]
    norm_num
  have hconst_le : (5 * (10 : ℝ) ^ (-1 : ℝ)) / Real.sqrt (18 * Real.pi ^ 2) ≤
      4 * (10 : ℝ) ^ (-2 : ℝ) := by
    have hnum5 : (5 * (10 : ℝ) ^ (-1 : ℝ)) = 1 / 2 := by norm_num
    have hnum4 : (4 * (10 : ℝ) ^ (-2 : ℝ)) = 1 / 25 := by norm_num
    rw [hnum5, hnum4, div_le_iff₀ (Real.sqrt_pos.mpr (by positivity))]
    have hpi : 3 < Real.pi := Real.pi_gt_three
    have hsq : (25 / 2 : ℝ) ^ 2 ≤ 18 * Real.pi ^ 2 := by nlinarith
    have hsqrt_le : (25 / 2 : ℝ) ≤ Real.sqrt (18 * Real.pi ^ 2) :=
      Real.le_sqrt_of_sq_le hsq
    linarith
  have hsqrt_eq :
      Real.sqrt (H_i ^ 4 / (18 * Real.pi ^ 2 * H_END * Mpl) * (a_i / a_END) ^ 3) =
        (1 / Real.sqrt (18 * Real.pi ^ 2)) * (H_i ^ 2 / Real.sqrt (H_END * Mpl)) *
          (a_i / a_END) ^ ((3 : ℝ) / 2) := by
    rw [← hrpow_sq,
      show H_i ^ 4 / (18 * Real.pi ^ 2 * H_END * Mpl) *
          ((a_i / a_END) ^ ((3 : ℝ) / 2)) ^ 2 =
        (H_i ^ 2 * (a_i / a_END) ^ ((3 : ℝ) / 2)) ^ 2 /
          (18 * Real.pi ^ 2 * (H_END * Mpl)) by ring,
      Real.sqrt_div (sq_nonneg _),
      Real.sqrt_sq (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hratio_nn _)),
      Real.sqrt_mul (by positivity)]
    ring
  rw [hsqrt_eq]
  have hnonneg : 0 ≤ (H_i ^ 2 / Real.sqrt (H_END * Mpl)) * (a_i / a_END) ^ ((3 : ℝ) / 2) :=
    mul_nonneg (div_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)) (Real.rpow_nonneg hratio_nn _)
  calc
    (5 * (10 : ℝ) ^ (-1 : ℝ)) *
        ((1 / Real.sqrt (18 * Real.pi ^ 2)) * (H_i ^ 2 / Real.sqrt (H_END * Mpl)) *
          (a_i / a_END) ^ ((3 : ℝ) / 2))
        = ((5 * (10 : ℝ) ^ (-1 : ℝ)) / Real.sqrt (18 * Real.pi ^ 2)) *
            ((H_i ^ 2 / Real.sqrt (H_END * Mpl)) * (a_i / a_END) ^ ((3 : ℝ) / 2)) := by ring
    _ ≤ (4 * (10 : ℝ) ^ (-2 : ℝ)) *
          ((H_i ^ 2 / Real.sqrt (H_END * Mpl)) * (a_i / a_END) ^ ((3 : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_right hconst_le hnonneg
    _ = (4 * (10 : ℝ) ^ (-2 : ℝ)) * (H_i ^ 2 / Real.sqrt (H_END * Mpl)) *
          (a_i / a_END) ^ ((3 : ℝ) / 2) := by ring

/-- Numerical bound `4e-9 * exp (-33) < 2e-23` from `2.718 < exp 1`. -/
lemma four_eNeg9_mul_exp_neg33_lt :
    (4 * (10 : ℝ) ^ (-9 : ℝ)) * Real.exp (-33) < 2 * (10 : ℝ) ^ (-23 : ℝ) := by
  have hexp : (2 * (10 : ℝ) ^ (14 : ℕ)) < Real.exp 33 := by
    have h1 : (2.718 : ℝ) < Real.exp 1 := by
      have h := Real.exp_one_gt_d9
      linarith
    have h33 : Real.exp 33 = Real.exp 1 ^ 33 := by
      rw [← Real.exp_nat_mul]
      norm_num
    have hpow : (2.718 : ℝ) ^ 33 < Real.exp 1 ^ 33 := by gcongr
    have hnum : (2 * (10 : ℝ) ^ (14 : ℕ)) < (2.718 : ℝ) ^ 33 := by norm_num
    linarith
  rw [Real.exp_neg, show (4 * (10 : ℝ) ^ (-9 : ℝ)) = 4 / (10 : ℝ) ^ (9 : ℕ) by norm_num,
    show (2 * (10 : ℝ) ^ (-23 : ℝ)) = 2 / (10 : ℝ) ^ (23 : ℕ) by norm_num]
  have hexp_pos : 0 < Real.exp 33 := Real.exp_pos 33
  rw [← div_eq_mul_inv, div_div, div_lt_div_iff₀ (by positivity) (by positivity)]
  calc
    (4 : ℝ) * (10 : ℝ) ^ (23 : ℕ) = 2 * (10 : ℝ) ^ (9 : ℕ) * (2 * (10 : ℝ) ^ (14 : ℕ)) := by
      norm_num
    _ < 2 * (10 : ℝ) ^ (9 : ℕ) * Real.exp 33 :=
      mul_lt_mul_of_pos_left hexp (by positivity)
    _ = 2 * ((10 : ℝ) ^ (9 : ℕ) * Real.exp 33) := by ring

/-- When `H_i ≤ 10 * H_END`, `H_END ≤ 1e-6 * M_pl`, and `a_i / a_END ≤ exp (-22)`, the infrared
`5e-1` reheating contribution is bounded by `4e-9 * (a_i / a_END) ^ (3 / 2) * M_pl < 2e-23 * M_pl`.
-/
lemma irTempContrib_approx_efolds_lt {a_END a_i H_i H_END Mpl : ℝ}
    (haE : 0 < a_END) (hai : 0 ≤ a_i) (hHi : 0 ≤ H_i) (hHE : 0 < H_END) (hM : 0 < Mpl)
    (hHi_le : H_i ≤ 10 * H_END) (hHE_le : H_END ≤ (10 : ℝ) ^ (-6 : ℝ) * Mpl)
    (hfold : a_i / a_END ≤ Real.exp (-22)) :
    (4 * (10 : ℝ) ^ (-2 : ℝ)) * (H_i ^ 2 / Real.sqrt (H_END * Mpl)) *
        (a_i / a_END) ^ ((3 : ℝ) / 2) ≤
      (4 * (10 : ℝ) ^ (-9 : ℝ)) * (a_i / a_END) ^ ((3 : ℝ) / 2) * Mpl ∧
    (4 * (10 : ℝ) ^ (-9 : ℝ)) * (a_i / a_END) ^ ((3 : ℝ) / 2) * Mpl <
      (2 * (10 : ℝ) ^ (-23 : ℝ)) * Mpl := by
  have hHM_pos : 0 < H_END * Mpl := mul_pos hHE hM
  have hsqrt_HM_pos : 0 < Real.sqrt (H_END * Mpl) := Real.sqrt_pos.mpr hHM_pos
  have hratio_nn : 0 ≤ a_i / a_END := div_nonneg hai haE.le
  have hH_div :
      H_i ^ 2 / Real.sqrt (H_END * Mpl) ≤ 100 * (H_END ^ 2 / Real.sqrt (H_END * Mpl)) := by
    have hsq : H_i ^ 2 ≤ (10 * H_END) ^ 2 := sq_le_sq' (by linarith) hHi_le
    have h1 := div_le_div_of_nonneg_right hsq hsqrt_HM_pos.le
    calc
      H_i ^ 2 / Real.sqrt (H_END * Mpl) ≤ (10 * H_END) ^ 2 / Real.sqrt (H_END * Mpl) := h1
      _ = 100 * (H_END ^ 2 / Real.sqrt (H_END * Mpl)) := by ring
  have hH_pow : H_END ^ 2 / Real.sqrt (H_END * Mpl) ≤ (10 : ℝ) ^ (-9 : ℝ) * Mpl := by
    have hcube : H_END ^ 3 ≤ ((10 : ℝ) ^ (-6 : ℝ) * Mpl) ^ 3 :=
      pow_le_pow_left₀ hHE.le hHE_le 3
    have hsq_eq : (H_END ^ 2 / Real.sqrt (H_END * Mpl)) ^ 2 = H_END ^ 3 / Mpl := by
      rw [div_pow, Real.sq_sqrt hHM_pos.le]
      field_simp [hM.ne']
    have hrhs_sq : ((10 : ℝ) ^ (-9 : ℝ) * Mpl) ^ 2 = ((10 : ℝ) ^ (-6 : ℝ) * Mpl) ^ 3 / Mpl := by
      have hten : ((10 : ℝ) ^ (-9 : ℝ)) ^ 2 = ((10 : ℝ) ^ (-6 : ℝ)) ^ 3 := by norm_num
      rw [mul_pow, hten, mul_pow]
      field_simp [hM.ne']
    have hsq_le : (H_END ^ 2 / Real.sqrt (H_END * Mpl)) ^ 2 ≤ ((10 : ℝ) ^ (-9 : ℝ) * Mpl) ^ 2 := by
      rw [hsq_eq, hrhs_sq]
      exact div_le_div_of_nonneg_right hcube hM.le
    have hrhs_nn : 0 ≤ (10 : ℝ) ^ (-9 : ℝ) * Mpl := by positivity
    nlinarith [sq_nonneg (H_END ^ 2 / Real.sqrt (H_END * Mpl) - (10 : ℝ) ^ (-9 : ℝ) * Mpl)]
  have hcomb : (4 * (10 : ℝ) ^ (-2 : ℝ)) * (H_i ^ 2 / Real.sqrt (H_END * Mpl)) ≤
      (4 * (10 : ℝ) ^ (-9 : ℝ)) * Mpl := by
    have h1 := hH_div.trans (mul_le_mul_of_nonneg_left hH_pow (by norm_num))
    calc
      (4 * (10 : ℝ) ^ (-2 : ℝ)) * (H_i ^ 2 / Real.sqrt (H_END * Mpl))
          ≤ (4 * (10 : ℝ) ^ (-2 : ℝ)) * (100 * ((10 : ℝ) ^ (-9 : ℝ) * Mpl)) :=
        mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ = (4 * (10 : ℝ) ^ (-9 : ℝ)) * Mpl := by norm_num; ring
  have hrpow_nn : 0 ≤ (a_i / a_END) ^ ((3 : ℝ) / 2) := Real.rpow_nonneg hratio_nn _
  have hpart1 :
      (4 * (10 : ℝ) ^ (-2 : ℝ)) * (H_i ^ 2 / Real.sqrt (H_END * Mpl)) *
          (a_i / a_END) ^ ((3 : ℝ) / 2) ≤
        (4 * (10 : ℝ) ^ (-9 : ℝ)) * (a_i / a_END) ^ ((3 : ℝ) / 2) * Mpl := by
    calc
      (4 * (10 : ℝ) ^ (-2 : ℝ)) * (H_i ^ 2 / Real.sqrt (H_END * Mpl)) *
          (a_i / a_END) ^ ((3 : ℝ) / 2)
          ≤ ((4 * (10 : ℝ) ^ (-9 : ℝ)) * Mpl) * (a_i / a_END) ^ ((3 : ℝ) / 2) :=
        mul_le_mul_of_nonneg_right hcomb hrpow_nn
      _ = (4 * (10 : ℝ) ^ (-9 : ℝ)) * (a_i / a_END) ^ ((3 : ℝ) / 2) * Mpl := by ring
  refine ⟨hpart1, ?_⟩
  have hrpow_le : (a_i / a_END) ^ ((3 : ℝ) / 2) ≤ Real.exp (-33) := by
    calc
      (a_i / a_END) ^ ((3 : ℝ) / 2) ≤ (Real.exp (-22)) ^ ((3 : ℝ) / 2) :=
        Real.rpow_le_rpow hratio_nn hfold (by norm_num)
      _ = Real.exp (-33) := by
        rw [← Real.exp_mul]
        norm_num
  calc
    (4 * (10 : ℝ) ^ (-9 : ℝ)) * (a_i / a_END) ^ ((3 : ℝ) / 2) * Mpl
        ≤ (4 * (10 : ℝ) ^ (-9 : ℝ)) * Real.exp (-33) * Mpl := by
          gcongr
    _ < (2 * (10 : ℝ) ^ (-23 : ℝ)) * Mpl :=
        mul_lt_mul_of_pos_right four_eNeg9_mul_exp_neg33_lt hM

/-- Strict lower bound `1 / 2 < reheatingTempPrefactor gRehSM`, showing that `5e-1` in the
paper's numerical estimates is a rounded approximation of `(90 / (π ^ 2 * 106.75)) ^ (1 / 4)`.
-/
lemma reheatingTempPrefactor_gRehSM_gt_half : (1 / 2 : ℝ) < reheatingTempPrefactor gRehSM := by
  rw [reheatingTempPrefactor_apply, gRehSM_apply]
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have hbase_lt : (1 / 2 : ℝ) ^ 4 < 90 / (Real.pi ^ 2 * 106.75) := by
    have hden : Real.pi ^ 2 * 106.75 < 3.15 ^ 2 * 106.75 := by
      have hsq : Real.pi ^ 2 < 3.15 ^ 2 := by nlinarith [Real.pi_pos]
      linarith
    have hnum : (1 / 2 : ℝ) ^ 4 * (Real.pi ^ 2 * 106.75) < 90 := by
      nlinarith
    exact (lt_div_iff₀ (mul_pos (sq_pos_of_pos Real.pi_pos) (by norm_num))).mpr hnum
  have hpow_lt : ((1 / 2 : ℝ) ^ 4) ^ ((1 : ℝ) / 4) <
      (90 / (Real.pi ^ 2 * 106.75)) ^ ((1 : ℝ) / 4) :=
    Real.rpow_lt_rpow (by positivity) hbase_lt (by norm_num)
  have hlhs : ((1 / 2 : ℝ) ^ 4) ^ ((1 : ℝ) / 4) = 1 / 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  rwa [hlhs] at hpow_lt

/-- Upper bound `reheatingTempPrefactor gRehSM < 0.55` on the exact Standard Model prefactor. -/
lemma reheatingTempPrefactor_gRehSM_lt : reheatingTempPrefactor gRehSM < (0.55 : ℝ) := by
  rw [reheatingTempPrefactor_apply, gRehSM_apply]
  have hpi : 3.14 < Real.pi := Real.pi_gt_d2
  have hbase_lt : 90 / (Real.pi ^ 2 * 106.75) < (0.55 : ℝ) ^ 4 := by
    have hden : 3.14 ^ 2 * 106.75 < Real.pi ^ 2 * 106.75 := by
      have hsq : 3.14 ^ 2 < Real.pi ^ 2 := by nlinarith
      linarith
    rw [div_lt_iff₀ (mul_pos (sq_pos_of_pos Real.pi_pos) (by norm_num))]
    nlinarith
  have hpow_lt : (90 / (Real.pi ^ 2 * 106.75)) ^ ((1 : ℝ) / 4) <
      ((0.55 : ℝ) ^ 4) ^ ((1 : ℝ) / 4) :=
    Real.rpow_lt_rpow (div_nonneg (by norm_num) (mul_nonneg (sq_nonneg _) (by norm_num)))
      hbase_lt (by norm_num)
  have hrhs : ((0.55 : ℝ) ^ 4) ^ ((1 : ℝ) / 4) = 0.55 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  rwa [hrhs] at hpow_lt

/-- Exact-prefactor version of the `22` `e`-folds infrared bound for `gRehSM = 106.75`:
`reheatingTempPrefactor gRehSM * √(Θ̄₁ * H_END * M_pl) < 2e-23 * M_pl`. -/
lemma irTempContrib_exact_efolds_lt {Θbar₁ a_END a_i H_i H_END Mpl : ℝ}
    (haE : 0 < a_END) (hai : 0 ≤ a_i) (hHi : 0 ≤ H_i) (hHE : 0 < H_END) (hM : 0 < Mpl)
    (hΘ : Θbar₁ ≤ H_i ^ 4 / (18 * Real.pi ^ 2 * H_END ^ 2 * Mpl ^ 2) * (a_i / a_END) ^ 3)
    (hHi_le : H_i ≤ 10 * H_END) (hHE_le : H_END ≤ (10 : ℝ) ^ (-6 : ℝ) * Mpl)
    (hfold : a_i / a_END ≤ Real.exp (-22)) :
    reheatingTempPrefactor gRehSM * Real.sqrt (Θbar₁ * H_END * Mpl) <
      (2 * (10 : ℝ) ^ (-23 : ℝ)) * Mpl := by
  have hHM_pos : 0 < H_END * Mpl := mul_pos hHE hM
  have hratio_nn : 0 ≤ a_i / a_END := div_nonneg hai haE.le
  have hmul : Θbar₁ * H_END * Mpl ≤
      H_i ^ 4 / (18 * Real.pi ^ 2 * H_END * Mpl) * (a_i / a_END) ^ 3 := by
    have h1 := mul_le_mul_of_nonneg_right hΘ hHM_pos.le
    have hid :
        H_i ^ 4 / (18 * Real.pi ^ 2 * H_END ^ 2 * Mpl ^ 2) * (a_i / a_END) ^ 3 *
            (H_END * Mpl) =
          H_i ^ 4 / (18 * Real.pi ^ 2 * H_END * Mpl) * (a_i / a_END) ^ 3 := by
      field_simp [hHE.ne', hM.ne']
    nlinarith [hid]
  have hrpow_sq : ((a_i / a_END) ^ ((3 : ℝ) / 2)) ^ 2 = (a_i / a_END) ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hratio_nn]
    norm_num
  have hsqrt_le :
      Real.sqrt (Θbar₁ * H_END * Mpl) ≤
        (1 / Real.sqrt (18 * Real.pi ^ 2)) * (H_i ^ 2 / Real.sqrt (H_END * Mpl)) *
          (a_i / a_END) ^ ((3 : ℝ) / 2) := by
    refine (Real.sqrt_le_sqrt hmul).trans_eq ?_
    rw [← hrpow_sq,
      show H_i ^ 4 / (18 * Real.pi ^ 2 * H_END * Mpl) *
          ((a_i / a_END) ^ ((3 : ℝ) / 2)) ^ 2 =
        (H_i ^ 2 * (a_i / a_END) ^ ((3 : ℝ) / 2)) ^ 2 /
          (18 * Real.pi ^ 2 * (H_END * Mpl)) by ring,
      Real.sqrt_div (sq_nonneg _),
      Real.sqrt_sq (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hratio_nn _)),
      Real.sqrt_mul (by positivity)]
    ring
  have hpre : reheatingTempPrefactor gRehSM < 0.55 := reheatingTempPrefactor_gRehSM_lt
  have hconst_le :
      reheatingTempPrefactor gRehSM * (1 / Real.sqrt (18 * Real.pi ^ 2)) ≤
        (1.05 : ℝ) * (4 * (10 : ℝ) ^ (-2 : ℝ)) := by
    have hpi : 3.14 < Real.pi := Real.pi_gt_d2
    have hsq : (13.3 : ℝ) ^ 2 ≤ 18 * Real.pi ^ 2 := by nlinarith
    have hsqrt18 : (13.3 : ℝ) ≤ Real.sqrt (18 * Real.pi ^ 2) := Real.le_sqrt_of_sq_le hsq
    have hdiv : reheatingTempPrefactor gRehSM / Real.sqrt (18 * Real.pi ^ 2) ≤
        (1.05 : ℝ) * (4 * (10 : ℝ) ^ (-2 : ℝ)) := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    rwa [mul_one_div]
  have hnum := irTempContrib_approx_efolds_lt haE hai hHi hHE hM hHi_le hHE_le hfold
  have hfactor_nn :
      0 ≤ (H_i ^ 2 / Real.sqrt (H_END * Mpl)) * (a_i / a_END) ^ ((3 : ℝ) / 2) :=
    mul_nonneg (div_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)) (Real.rpow_nonneg hratio_nn _)
  have hpre_nn : 0 ≤ reheatingTempPrefactor gRehSM :=
    (reheatingTempPrefactor_pos gRehSM_pos).le
  have hstep1 :
      reheatingTempPrefactor gRehSM * Real.sqrt (Θbar₁ * H_END * Mpl) ≤
        (1.05 : ℝ) * ((4 * (10 : ℝ) ^ (-2 : ℝ)) *
          (H_i ^ 2 / Real.sqrt (H_END * Mpl)) * (a_i / a_END) ^ ((3 : ℝ) / 2)) := by
    calc
      reheatingTempPrefactor gRehSM * Real.sqrt (Θbar₁ * H_END * Mpl)
          ≤ reheatingTempPrefactor gRehSM *
              ((1 / Real.sqrt (18 * Real.pi ^ 2)) * (H_i ^ 2 / Real.sqrt (H_END * Mpl)) *
                (a_i / a_END) ^ ((3 : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_left hsqrt_le hpre_nn
      _ = (reheatingTempPrefactor gRehSM * (1 / Real.sqrt (18 * Real.pi ^ 2))) *
            ((H_i ^ 2 / Real.sqrt (H_END * Mpl)) * (a_i / a_END) ^ ((3 : ℝ) / 2)) := by ring
      _ ≤ ((1.05 : ℝ) * (4 * (10 : ℝ) ^ (-2 : ℝ))) *
            ((H_i ^ 2 / Real.sqrt (H_END * Mpl)) * (a_i / a_END) ^ ((3 : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_right hconst_le hfactor_nn
      _ = (1.05 : ℝ) * ((4 * (10 : ℝ) ^ (-2 : ℝ)) *
            (H_i ^ 2 / Real.sqrt (H_END * Mpl)) * (a_i / a_END) ^ ((3 : ℝ) / 2)) := by ring
  have hstep2 :
      (1.05 : ℝ) * ((4 * (10 : ℝ) ^ (-2 : ℝ)) *
          (H_i ^ 2 / Real.sqrt (H_END * Mpl)) * (a_i / a_END) ^ ((3 : ℝ) / 2)) ≤
        (4.2 * (10 : ℝ) ^ (-9 : ℝ)) * Real.exp (-33) * Mpl := by
    have hrpow_le : (a_i / a_END) ^ ((3 : ℝ) / 2) ≤ Real.exp (-33) := by
      calc
        (a_i / a_END) ^ ((3 : ℝ) / 2) ≤ (Real.exp (-22)) ^ ((3 : ℝ) / 2) :=
          Real.rpow_le_rpow hratio_nn hfold (by norm_num)
        _ = Real.exp (-33) := by
          rw [← Real.exp_mul]
          norm_num
    have h2 := mul_le_mul_of_nonneg_left hnum.1 (by norm_num : (0 : ℝ) ≤ 1.05)
    calc
      (1.05 : ℝ) * ((4 * (10 : ℝ) ^ (-2 : ℝ)) *
          (H_i ^ 2 / Real.sqrt (H_END * Mpl)) * (a_i / a_END) ^ ((3 : ℝ) / 2))
          ≤ (1.05 : ℝ) * ((4 * (10 : ℝ) ^ (-9 : ℝ)) * (a_i / a_END) ^ ((3 : ℝ) / 2) * Mpl) := h2
      _ = (4.2 * (10 : ℝ) ^ (-9 : ℝ)) * (a_i / a_END) ^ ((3 : ℝ) / 2) * Mpl := by ring
      _ ≤ (4.2 * (10 : ℝ) ^ (-9 : ℝ)) * Real.exp (-33) * Mpl := by gcongr
  have hstep3 : (4.2 * (10 : ℝ) ^ (-9 : ℝ)) * Real.exp (-33) < 2 * (10 : ℝ) ^ (-23 : ℝ) := by
    have hexp : (2.1 : ℝ) * (10 : ℝ) ^ (14 : ℕ) < Real.exp 33 := by
      have h1 : (2.7182 : ℝ) < Real.exp 1 := by
        have h := Real.exp_one_gt_d9
        linarith
      have h33 : Real.exp 33 = Real.exp 1 ^ 33 := by
        rw [← Real.exp_nat_mul]
        norm_num
      have hpow : (2.7182 : ℝ) ^ 33 < Real.exp 1 ^ 33 := by gcongr
      have hnum_exp : (2.1 : ℝ) * (10 : ℝ) ^ (14 : ℕ) < (2.7182 : ℝ) ^ 33 := by norm_num
      linarith
    rw [Real.exp_neg, show (4.2 * (10 : ℝ) ^ (-9 : ℝ)) = 4.2 / (10 : ℝ) ^ (9 : ℕ) by norm_num,
      show (2 * (10 : ℝ) ^ (-23 : ℝ)) = 2 / (10 : ℝ) ^ (23 : ℕ) by norm_num]
    have hexp_pos : 0 < Real.exp 33 := Real.exp_pos 33
    rw [← div_eq_mul_inv, div_div, div_lt_div_iff₀ (by positivity) (by positivity)]
    calc
      (4.2 : ℝ) * (10 : ℝ) ^ (23 : ℕ) =
          2 * (10 : ℝ) ^ (9 : ℕ) * ((2.1 : ℝ) * (10 : ℝ) ^ (14 : ℕ)) := by norm_num
      _ < 2 * (10 : ℝ) ^ (9 : ℕ) * Real.exp 33 := mul_lt_mul_of_pos_left hexp (by positivity)
      _ = 2 * ((10 : ℝ) ^ (9 : ℕ) * Real.exp 33) := by ring
  exact (hstep1.trans hstep2).trans_lt (mul_lt_mul_of_pos_right hstep3 hM)

/-! ### Generic AM–GM Bogoliubov Upper Bound on `|β_k|` -/

/-- Pointwise nonnegativity and AM–GM bound `ω'_k / (2 * ω_k) ≤ (mχ / (4 * k)) * (a * H)`
for cosmic-time evolution `HasDerivAt a (a * H) t`. -/
lemma adiabaticIntegrand_nonneg_and_le {k mχ : ℝ} {a H : ℝ → ℝ} {t : ℝ}
    (hk : 0 < k) (hm : 0 < mχ) (ha_nn : 0 ≤ a t) (hH_nn : 0 ≤ H t)
    (ha : HasDerivAt a (a t * H t) t) :
    0 ≤ deriv (modeFreq k mχ a) t / (2 * modeFreq k mχ a t) ∧
      deriv (modeFreq k mχ a) t / (2 * modeFreq k mχ a t) ≤ mχ / (4 * k) * (a t * H t) := by
  have hω_pos : 0 < modeFreq k mχ a t := modeFreq_pos (Or.inl hk.ne')
  have hderiv : deriv (modeFreq k mχ a) t =
      mχ ^ 2 * a t * (a t * H t) / modeFreq k mχ a t :=
    deriv_modeFreq_eq ha (Or.inl hk.ne')
  have hsimp : deriv (modeFreq k mχ a) t / (2 * modeFreq k mχ a t) =
      mχ ^ 2 * a t ^ 2 * H t / (2 * modeFreq k mχ a t ^ 2) := by
    rw [hderiv]
    ring
  rw [hsimp]
  refine ⟨by positivity, ?_⟩
  have hamgm : 2 * k * (mχ * a t) ≤ modeFreq k mχ a t ^ 2 := by
    have h := two_mul_abs_le_modeFreq_sq k mχ a t
    rw [abs_of_pos hk, abs_of_nonneg (mul_nonneg hm.le ha_nn)] at h
    linarith
  rw [div_le_iff₀ (by positivity)]
  have hfactor : 0 ≤ mχ * a t * H t := mul_nonneg (mul_nonneg hm.le ha_nn) hH_nn
  have hbound : mχ * a t * H t * (2 * k * (mχ * a t)) ≤
      mχ * a t * H t * modeFreq k mχ a t ^ 2 :=
    mul_le_mul_of_nonneg_left hamgm hfactor
  calc
    mχ ^ 2 * a t ^ 2 * H t =
        (mχ * a t * H t * (2 * k * (mχ * a t))) / (2 * k) := by
      field_simp [hk.ne']
    _ ≤ (mχ * a t * H t * modeFreq k mχ a t ^ 2) / (2 * k) :=
      div_le_div_of_nonneg_right hbound (by positivity)
    _ = mχ / (4 * k) * (a t * H t) * (2 * modeFreq k mχ a t ^ 2) := by
      field_simp [hk.ne']
      ring

/-- Integral AM–GM upper bound
`∫ t in t_i..t_st, ω'_k / (2 * ω_k) ≤ mχ * (a t_st - a t_i) / (4 * k) ≤ mχ * a t_st / (4 * k)`.
-/
lemma integral_adiabaticIntegrand_le {k mχ t_i t_st : ℝ} {a H : ℝ → ℝ}
    (ht : t_i ≤ t_st) (hk : 0 < k) (hm : 0 < mχ)
    (ha : ∀ t ∈ Set.Icc t_i t_st, HasDerivAt a (a t * H t) t)
    (hH_cont : ContinuousOn H (Set.Icc t_i t_st))
    (ha_nn : ∀ t ∈ Set.Icc t_i t_st, 0 ≤ a t)
    (hH_nn : ∀ t ∈ Set.Icc t_i t_st, 0 ≤ H t) :
    ∫ t in t_i..t_st, deriv (modeFreq k mχ a) t / (2 * modeFreq k mχ a t) ≤
        mχ * (a t_st - a t_i) / (4 * k) ∧
      mχ * (a t_st - a t_i) / (4 * k) ≤ mχ * a t_st / (4 * k) := by
  have ha_cont : ContinuousOn a (Set.Icc t_i t_st) :=
    fun t ht_mem ↦ (ha t ht_mem).continuousAt.continuousWithinAt
  have hω_cont : ContinuousOn (fun t ↦ modeFreq k mχ a t) (Set.Icc t_i t_st) := by
    have h1 : ContinuousOn (fun t ↦ k ^ 2 + mχ ^ 2 * a t ^ 2) (Set.Icc t_i t_st) :=
      continuousOn_const.add (continuousOn_const.mul (ha_cont.pow 2))
    exact h1.sqrt
  have hg_cont : ContinuousOn (fun t ↦ mχ ^ 2 * a t ^ 2 * H t / (2 * modeFreq k mχ a t ^ 2))
      (Set.Icc t_i t_st) := by
    refine ((continuousOn_const.mul (ha_cont.pow 2)).mul hH_cont).div
      (continuousOn_const.mul (hω_cont.pow 2)) ?_
    intro t _
    have hω_pos : 0 < modeFreq k mχ a t := modeFreq_pos (Or.inl hk.ne')
    positivity
  have hrhs_cont : ContinuousOn (fun t ↦ mχ / (4 * k) * (a t * H t)) (Set.Icc t_i t_st) :=
    continuousOn_const.mul (ha_cont.mul hH_cont)
  have hf_eq : Set.EqOn
      (fun t ↦ deriv (modeFreq k mχ a) t / (2 * modeFreq k mχ a t))
      (fun t ↦ mχ ^ 2 * a t ^ 2 * H t / (2 * modeFreq k mχ a t ^ 2))
      (Set.Icc t_i t_st) := by
    intro t ht_mem
    dsimp only
    rw [deriv_modeFreq_eq (ha t ht_mem) (Or.inl hk.ne')]
    ring
  have hf_int : IntervalIntegrable
      (fun t ↦ deriv (modeFreq k mχ a) t / (2 * modeFreq k mχ a t))
      MeasureTheory.volume t_i t_st := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht]
    exact hg_cont.integrableOn_Icc.congr_fun hf_eq.symm measurableSet_Icc
  have hrhs_int : IntervalIntegrable (fun t ↦ mχ / (4 * k) * (a t * H t))
      MeasureTheory.volume t_i t_st := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht]
    exact hrhs_cont.integrableOn_Icc
  have hint_mono :
      ∫ t in t_i..t_st, deriv (modeFreq k mχ a) t / (2 * modeFreq k mχ a t) ≤
        ∫ t in t_i..t_st, mχ / (4 * k) * (a t * H t) := by
    refine intervalIntegral.integral_mono_on ht hf_int hrhs_int ?_
    intro t ht_mem
    exact (adiabaticIntegrand_nonneg_and_le hk hm (ha_nn t ht_mem) (hH_nn t ht_mem)
      (ha t ht_mem)).2
  have hint_a : ∫ t in t_i..t_st, a t * H t = a t_st - a t_i := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt ?_ ?_
    · intro t ht_mem
      rw [Set.uIcc_of_le ht] at ht_mem
      exact ha t ht_mem
    · rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht]
      exact (ha_cont.mul hH_cont).integrableOn_Icc
  have hpart1 :
      ∫ t in t_i..t_st, deriv (modeFreq k mχ a) t / (2 * modeFreq k mχ a t) ≤
        mχ * (a t_st - a t_i) / (4 * k) := by
    rw [intervalIntegral.integral_const_mul, hint_a] at hint_mono
    linarith [show mχ / (4 * k) * (a t_st - a t_i) = mχ * (a t_st - a t_i) / (4 * k) by ring]
  refine ⟨hpart1, ?_⟩
  have hti : 0 ≤ a t_i := ha_nn t_i (Set.left_mem_Icc.mpr ht)
  have hsub : a t_st - a t_i ≤ a t_st := sub_le_self _ hti
  have hmul := mul_le_mul_of_nonneg_left hsub hm.le
  exact div_le_div_of_nonneg_right hmul (by positivity)

/-- Upper bound `‖β t_st‖ ≤ mχ * (a t_st - a t_i) / (4 * k) ≤ mχ * a t_st / (4 * k)` for any
complex Bogoliubov solution `β : ℝ → ℂ` satisfying `β t_i = 0` and
`β'(t) = (ω'_k / (2 * ω_k)) * exp (I * θ t) * α t` with `‖α t‖ ≤ 1`. -/
lemma bogoliubovBeta_norm_le {k mχ t_i t_st : ℝ} {a H θ : ℝ → ℝ}
    {α β : ℝ → ℂ}
    (ht : t_i ≤ t_st) (hk : 0 < k) (hm : 0 < mχ)
    (ha : ∀ t ∈ Set.Icc t_i t_st, HasDerivAt a (a t * H t) t)
    (ha_nn : ∀ t ∈ Set.Icc t_i t_st, 0 ≤ a t)
    (hH_nn : ∀ t ∈ Set.Icc t_i t_st, 0 ≤ H t)
    (hβ_init : β t_i = 0)
    (hβ_deriv : ∀ t ∈ Set.Icc t_i t_st, HasDerivAt β
      (((deriv (modeFreq k mχ a) t / (2 * modeFreq k mχ a t) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (θ t : ℂ)) * α t) t)
    (hα : ∀ t ∈ Set.Icc t_i t_st, ‖α t‖ ≤ 1) :
    ‖β t_st‖ ≤ mχ * (a t_st - a t_i) / (4 * k) ∧
      ‖β t_st‖ ≤ mχ * a t_st / (4 * k) := by
  let B : ℝ → ℝ := fun t ↦ mχ * (a t - a t_i) / (4 * k)
  let B' : ℝ → ℝ := fun t ↦ mχ / (4 * k) * (a t * H t)
  have hf_cont : ContinuousOn β (Set.Icc t_i t_st) :=
    fun t ht_mem ↦ (hβ_deriv t ht_mem).continuousAt.continuousWithinAt
  have hf_deriv : ∀ t ∈ Set.Ico t_i t_st, HasDerivWithinAt β
      (((deriv (modeFreq k mχ a) t / (2 * modeFreq k mχ a t) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (θ t : ℂ)) * α t) (Set.Ici t) t :=
    fun t ht_mem ↦ (hβ_deriv t (Set.Ico_subset_Icc_self ht_mem)).hasDerivWithinAt
  have hB_init : ‖β t_i‖ ≤ B t_i := by
    simp [B, hβ_init]
  have ha_cont : ContinuousOn a (Set.Icc t_i t_st) :=
    fun t ht_mem ↦ (ha t ht_mem).continuousAt.continuousWithinAt
  have hB_cont : ContinuousOn B (Set.Icc t_i t_st) :=
    (continuousOn_const.mul (ha_cont.sub continuousOn_const)).div_const (4 * k)
  have hB_deriv : ∀ t ∈ Set.Ico t_i t_st, HasDerivWithinAt B (B' t) (Set.Ici t) t := by
    intro t ht_mem
    have h1 := ((ha t (Set.Ico_subset_Icc_self ht_mem)).sub_const (a t_i)).const_mul mχ
    have h2 := h1.div_const (4 * k)
    have h3 : B' t = mχ * (a t * H t) / (4 * k) := by simp [B']; ring
    rw [h3]
    exact h2.hasDerivWithinAt
  have hbound : ∀ t ∈ Set.Ico t_i t_st,
      ‖((deriv (modeFreq k mχ a) t / (2 * modeFreq k mχ a t) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (θ t : ℂ)) * α t‖ ≤ B' t := by
    intro t ht_mem
    have ht_cc : t ∈ Set.Icc t_i t_st := Set.Ico_subset_Icc_self ht_mem
    have hnorm_exp : ‖Complex.exp (Complex.I * (θ t : ℂ))‖ = 1 :=
      Complex.norm_exp_I_mul_ofReal (θ t)
    have hpiece := adiabaticIntegrand_nonneg_and_le hk hm (ha_nn t ht_cc) (hH_nn t ht_cc)
      (ha t ht_cc)
    have hnorm_real : ‖((deriv (modeFreq k mχ a) t / (2 * modeFreq k mχ a t) : ℝ) : ℂ)‖ =
        deriv (modeFreq k mχ a) t / (2 * modeFreq k mχ a t) := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hpiece.1]
    rw [norm_mul, norm_mul, hnorm_real, hnorm_exp, mul_one]
    calc
      (deriv (modeFreq k mχ a) t / (2 * modeFreq k mχ a t)) * ‖α t‖
          ≤ (deriv (modeFreq k mχ a) t / (2 * modeFreq k mχ a t)) * 1 :=
        mul_le_mul_of_nonneg_left (hα t ht_cc) hpiece.1
      _ = deriv (modeFreq k mχ a) t / (2 * modeFreq k mχ a t) := mul_one _
      _ ≤ B' t := hpiece.2
  have hle := image_norm_le_of_norm_deriv_right_le_deriv_boundary'
    hf_cont hf_deriv hB_init hB_cont hB_deriv hbound (Set.right_mem_Icc.mpr ht)
  have hti : 0 ≤ a t_i := ha_nn t_i (Set.left_mem_Icc.mpr ht)
  have hle2 : mχ * (a t_st - a t_i) / (4 * k) ≤ mχ * a t_st / (4 * k) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (sub_le_self _ hti) hm.le)
      (by positivity)
  exact ⟨hle, hle.trans hle2⟩

/-- Specialization of `bogoliubovBeta_norm_le` to the `α ≡ 1` approximation. -/
lemma bogoliubovBeta_norm_le_of_alpha_one {k mχ t_i t_st : ℝ} {a H θ : ℝ → ℝ} {β : ℝ → ℂ}
    (ht : t_i ≤ t_st) (hk : 0 < k) (hm : 0 < mχ)
    (ha : ∀ t ∈ Set.Icc t_i t_st, HasDerivAt a (a t * H t) t)
    (ha_nn : ∀ t ∈ Set.Icc t_i t_st, 0 ≤ a t)
    (hH_nn : ∀ t ∈ Set.Icc t_i t_st, 0 ≤ H t)
    (hβ_init : β t_i = 0)
    (hβ_deriv : ∀ t ∈ Set.Icc t_i t_st, HasDerivAt β
      (((deriv (modeFreq k mχ a) t / (2 * modeFreq k mχ a t) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (θ t : ℂ))) t) :
    ‖β t_st‖ ≤ mχ * a t_st / (4 * k) := by
  have h := bogoliubovBeta_norm_le (α := fun _ ↦ (1 : ℂ)) ht hk hm ha ha_nn hH_nn hβ_init
    (fun t ht_mem ↦ by simpa using hβ_deriv t ht_mem) (fun _ _ ↦ by norm_num)
  exact h.2

/-! ### Energy Density, `Θ₁`, and Maximum Reheating Temperature Upper Bounds -/

/-- Ultraviolet energy-density integral bound over `[a_i * H_i, a_st * mχ]`:
`(mχ / (2 * π ^ 2 * a_END ^ 3)) *`
`∫ k in (a_i * H_i)..(a_st * mχ), k ^ 2 * (mχ * a_st / (4 * k)) ^ 2`
`≤ mχ ^ 4 / (32 * π ^ 2) * (a_st / a_END) ^ 3`. -/
lemma uvEnergyDensity_integral_le {a_END a_i H_i a_st mχ : ℝ}
    (haE : 0 < a_END) (hm : 0 ≤ mχ)
    (hlo : 0 ≤ a_i * H_i) (hhi : a_i * H_i ≤ a_st * mχ) :
    (mχ / (2 * Real.pi ^ 2 * a_END ^ 3)) *
        ∫ k in (a_i * H_i)..(a_st * mχ), k ^ 2 * (mχ * a_st / (4 * k)) ^ 2 ≤
      mχ ^ 4 / (32 * Real.pi ^ 2) * (a_st / a_END) ^ 3 := by
  let c : ℝ := mχ ^ 2 * a_st ^ 2 / 16
  have heq_Ioc : Set.EqOn
      (fun k ↦ k ^ 2 * (mχ * a_st / (4 * k)) ^ 2)
      (fun _ ↦ c) (Set.Ioc (a_i * H_i) (a_st * mχ)) := by
    intro k hk
    have hk_pos : 0 < k := hlo.trans_lt hk.1
    simp only [c]
    field_simp [hk_pos.ne']
    ring
  have hint_eq :
      ∫ k in (a_i * H_i)..(a_st * mχ), k ^ 2 * (mχ * a_st / (4 * k)) ^ 2 =
        ∫ _ in (a_i * H_i)..(a_st * mχ), c := by
    rw [intervalIntegral.integral_of_le hhi, intervalIntegral.integral_of_le hhi]
    exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioc heq_Ioc
  rw [hint_eq, intervalIntegral.integral_const, smul_eq_mul]
  have hsub_le : (a_st * mχ - a_i * H_i) * c ≤ (a_st * mχ) * c :=
    mul_le_mul_of_nonneg_right (sub_le_self _ hlo) (by positivity)
  have hpre_nn : 0 ≤ mχ / (2 * Real.pi ^ 2 * a_END ^ 3) := by positivity
  have h1 := mul_le_mul_of_nonneg_left hsub_le hpre_nn
  have hid : (mχ / (2 * Real.pi ^ 2 * a_END ^ 3)) * ((a_st * mχ) * c) =
      mχ ^ 4 / (32 * Real.pi ^ 2) * (a_st / a_END) ^ 3 := by
    simp only [c]
    field_simp [haE.ne', Real.pi_ne_zero]
    ring
  exact h1.trans_eq hid

/-- Energy-density integral bound for any integrable `βSq` satisfying
`βSq k ≤ (mχ * a_st / (4 * k)) ^ 2` on `(a_i * H_i, a_st * mχ]`. -/
lemma uvEnergyDensity_le_of_betaSq_le {a_END a_i H_i a_st mχ : ℝ} {βSq : ℝ → ℝ}
    (haE : 0 < a_END) (hm : 0 ≤ mχ)
    (hlo : 0 ≤ a_i * H_i) (hhi : a_i * H_i ≤ a_st * mχ)
    (hint : IntervalIntegrable (fun k ↦ k ^ 2 * βSq k) MeasureTheory.volume
      (a_i * H_i) (a_st * mχ))
    (hβ : ∀ k ∈ Set.Ioc (a_i * H_i) (a_st * mχ), βSq k ≤ (mχ * a_st / (4 * k)) ^ 2) :
    (mχ / (2 * Real.pi ^ 2 * a_END ^ 3)) *
        ∫ k in (a_i * H_i)..(a_st * mχ), k ^ 2 * βSq k ≤
      mχ ^ 4 / (32 * Real.pi ^ 2) * (a_st / a_END) ^ 3 := by
  let c : ℝ := mχ ^ 2 * a_st ^ 2 / 16
  have heq_Ioc : Set.EqOn
      (fun k ↦ k ^ 2 * (mχ * a_st / (4 * k)) ^ 2)
      (fun _ ↦ c) (Set.Ioc (a_i * H_i) (a_st * mχ)) := by
    intro k hk
    have hk_pos : 0 < k := hlo.trans_lt hk.1
    simp only [c]
    field_simp [hk_pos.ne']
    ring
  have hrhs_int : IntervalIntegrable (fun k ↦ k ^ 2 * (mχ * a_st / (4 * k)) ^ 2)
      MeasureTheory.volume (a_i * H_i) (a_st * mχ) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hhi]
    exact (continuousOn_const.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).congr_fun
      heq_Ioc.symm measurableSet_Ioc
  have hmono :
      ∫ k in (a_i * H_i)..(a_st * mχ), k ^ 2 * βSq k ≤
        ∫ k in (a_i * H_i)..(a_st * mχ), k ^ 2 * (mχ * a_st / (4 * k)) ^ 2 := by
    refine intervalIntegral.integral_mono_on_of_le_Ioo hhi hint hrhs_int ?_
    intro k hk
    exact mul_le_mul_of_nonneg_left (hβ k (Set.Ioo_subset_Ioc_self hk)) (sq_nonneg k)
  have hpre_nn : 0 ≤ mχ / (2 * Real.pi ^ 2 * a_END ^ 3) := by positivity
  exact (mul_le_mul_of_nonneg_left hmono hpre_nn).trans
    (uvEnergyDensity_integral_le haE hm hlo hhi)

/-- Algebraic identity for the `Θ₁` upper bound obtained by dividing
`mχ ^ 4 / (32 * π ^ 2) * (10 ^ 7 * H_END / mχ) ^ ((n + 1) / n)` by `3 * H_END ^ 2 * M_pl ^ 2`. -/
lemma thetaOne_bound_eq {mχ H_END Mpl n : ℝ}
    (hn : n ≠ 0) (hm : 0 < mχ) (hHE : 0 < H_END) (hM : 0 < Mpl) :
    (mχ ^ 4 / (32 * Real.pi ^ 2) * (10 ^ 7 * H_END / mχ) ^ ((n + 1) / n)) /
        (3 * H_END ^ 2 * Mpl ^ 2) =
      (1 / (96 * Real.pi ^ 2)) * (10 : ℝ) ^ (7 * (n + 1) / n) *
        mχ ^ ((3 * n - 1) / n) * H_END ^ ((1 - n) / n) / Mpl ^ 2 := by
  have h10H_nn : 0 ≤ (10 : ℝ) ^ 7 * H_END := by positivity
  have hm_nn : 0 ≤ mχ := hm.le
  rw [Real.div_rpow h10H_nn hm_nn, Real.mul_rpow (by positivity) hHE.le,
    ← Real.rpow_natCast (10 : ℝ) 7, Nat.cast_ofNat, ← Real.rpow_mul (by norm_num)]
  have hexp10 : (7 : ℝ) * ((n + 1) / n) = 7 * (n + 1) / n := by ring
  have hm4 : mχ ^ 4 / mχ ^ ((n + 1) / n) = mχ ^ ((3 * n - 1) / n) := by
    rw [← Real.rpow_natCast mχ 4, Nat.cast_ofNat, ← Real.rpow_sub hm]
    congr 1
    field_simp [hn]
    ring
  have hH2 : H_END ^ ((n + 1) / n) / H_END ^ 2 = H_END ^ ((1 - n) / n) := by
    rw [← Real.rpow_natCast H_END 2, Nat.cast_ofNat, ← Real.rpow_sub hHE]
    congr 1
    field_simp [hn]
    ring
  rw [hexp10]
  calc
    (mχ ^ 4 / (32 * Real.pi ^ 2) *
        ((10 : ℝ) ^ (7 * (n + 1) / n) * H_END ^ ((n + 1) / n) / mχ ^ ((n + 1) / n))) /
        (3 * H_END ^ 2 * Mpl ^ 2)
        = (1 / (96 * Real.pi ^ 2)) * (10 : ℝ) ^ (7 * (n + 1) / n) *
            (mχ ^ 4 / mχ ^ ((n + 1) / n)) * (H_END ^ ((n + 1) / n) / H_END ^ 2) / Mpl ^ 2 := by
          field_simp [Real.pi_ne_zero, hM.ne', hHE.ne', (Real.rpow_pos_of_pos hm _).ne']
          ring
    _ = (1 / (96 * Real.pi ^ 2)) * (10 : ℝ) ^ (7 * (n + 1) / n) *
          mχ ^ ((3 * n - 1) / n) * H_END ^ ((1 - n) / n) / Mpl ^ 2 := by
        rw [hm4, hH2]

/-- Resulting upper bound on `Θ₁ = ρ_END / (3 * H_END ^ 2 * M_pl ^ 2)` when
`ρ_END ≤ mχ ^ 4 / (32 * π ^ 2) * (10 ^ 7 * H_END / mχ) ^ ((n + 1) / n)`. -/
lemma thetaOne_le {ρ_END mχ H_END Mpl n : ℝ}
    (hn : n ≠ 0) (hm : 0 < mχ) (hHE : 0 < H_END) (hM : 0 < Mpl)
    (hρ : ρ_END ≤ mχ ^ 4 / (32 * Real.pi ^ 2) * (10 ^ 7 * H_END / mχ) ^ ((n + 1) / n)) :
    ρ_END / (3 * H_END ^ 2 * Mpl ^ 2) ≤
      (1 / (96 * Real.pi ^ 2)) * (10 : ℝ) ^ (7 * (n + 1) / n) *
        mχ ^ ((3 * n - 1) / n) * H_END ^ ((1 - n) / n) / Mpl ^ 2 := by
  have h1 := div_le_div_of_nonneg_right hρ (by positivity : 0 ≤ 3 * H_END ^ 2 * Mpl ^ 2)
  exact h1.trans_eq (thetaOne_bound_eq hn hm hHE hM)

end Papers.arxiv_2411_01671
