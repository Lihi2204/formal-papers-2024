module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. F. Lozano, I. Ledoino, B. J. Plohr, D.
   Marchesin, "Structure of undercompressive shock waves in three-phase flow in porous media",
   arXiv:2412.04439, https://arxiv.org/abs/2412.04439. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_04439.ReducedNonClassical

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.FieldSimp
import Mathlib.Topology.Order.IntermediateValue

/-!
# Sharp Completeness and Non-Existence Regimes for Invariant-Line Shocks

Completes Section 5 and the non-existence Claim (Section 6) of `arXiv:2412.04439` (*Structure
of undercompressive shock waves in three-phase flow in porous media* by L. F. Lozano, I. Ledoino,
B. J. Plohr, and D. Marchesin):

1. **Large-viscosity-ratio regime (`cor:x1x2r8`)**: `cor_x1x2r8` (for `ν_Γ > 8`) and
   `cor_x1x2r8_of_viscRatioMinus` (for `(ν_Γ^-)^2 / ν_Γ > 8`), including `sB2Star < sB1`.
2. **Small-viscosity-ratio regime (`thm:x1x2x32`)**: `sSState_lt_half`,
   `invShockSpeed_sUmbilic_half`, and `thm_x1x2x32` for `0 < ν_Γ ≤ 1`.
3. **ODE obstructions and sharp completeness (`Claim`, Section 6)**:
   * `no_viscousProfile_crossing_above_sUmbilic`: no admissible undercompressive shock connects
     distinct states `sL ∈ [s_U, 1]` and `sM ∈ (s_U, 1]` via
     `ODE.not_exists_heteroclinic_of_root_mem_Ioo`.
   * `no_crossing_below_sUmbilic`: no crossing discontinuity joins distinct states in `[0, s_U]`.
   * `claim_L1145_no_undercompressive_before_D0`: for `0 < ν_Γ ≤ 1` and `sR ∈ (s_U, 1/2]`, no
     `sL ∈ [0, 1]` with `sL ≠ sR` admits an undercompressive shock to `invState Γ sR`.
   * `admissibleUndercompressive_invState_iff`: exact `iff` characterization across all `ν_Γ > 0`
     and `sM ∈ (s_U, 1]`, `sL ∈ [0, 1] \ {sM}`.

## Main declarations

* `one_lt_sFastDoubleRight_of_eight_lt`, `sB2Star_lt_sB1`, `cor_x1x2r8`,
  `cor_x1x2r8_of_viscRatioMinus`.
* `sSState_lt_half`, `invShockSpeed_sUmbilic_half`, `thm_x1x2x32`.
* `no_viscousProfile_crossing_above_sUmbilic`, `no_crossing_below_sUmbilic`,
  `polyB_pos_of_le_half_lt_sUmbilic`, `claim_L1145_no_undercompressive_before_D0`,
  `admissibleUndercompressive_invState_iff`.

## Source correspondence

* `main.tex` Section 5 (`Corollary \ref{cor:x1x2r8}`,
  `Theorem \ref{thm:x1x2x32}`) and Section 6 (`Claim`, line 1145).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Matrix Metric Set Topology
open scoped Matrix

namespace Papers.arxiv_2412_04439

/-! ### 1. Large-Viscosity-Ratio Regime (`ν_Γ > 8`, `cor:x1x2r8`) -/

section LargeViscosityRatio

/-- When `ν > 8`, the right fast double contact coordinate `s_{Y^Γ}` lies strictly outside `[0, 1]`.
-/
theorem one_lt_sFastDoubleRight_of_eight_lt {ν : ℝ} (h8 : 8 < ν) :
    1 < sFastDoubleRight ν := by
  have hν : 0 < ν := by linarith
  have hsq : Real.sqrt (2 * ν * (ν + 1)) ^ 2 = 2 * ν * (ν + 1) := Real.sq_sqrt (by positivity)
  have hlt_sq : (ν + 4) ^ 2 < Real.sqrt (2 * ν * (ν + 1)) ^ 2 := by
    rw [hsq]; nlinarith
  have hlt : ν + 4 < Real.sqrt (2 * ν * (ν + 1)) :=
    lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg _) hlt_sq
  rw [sFastDoubleRight_apply, one_lt_div (by linarith)]
  linarith

/-- When `ν > 8`, `polyQ ν s_M < 0` on the whole interval `[0, 1]`. -/
lemma polyQ_neg_of_eight_lt {ν sM : ℝ} (h8 : 8 < ν) (h0 : 0 ≤ sM) (hsM1 : sM ≤ 1) :
    polyQ ν sM < 0 :=
  polyQ_neg_of_lt_sFastDoubleRight (by linarith) h0
    (hsM1.trans_lt (one_lt_sFastDoubleRight_of_eight_lt h8))

/-- Strict ordering `s_{\mathbb{B}_2^*} < s_{\mathbb{B}_1}` for `ν > 8`. -/
theorem sB2Star_lt_sB1 {ν : ℝ} (h8 : 8 < ν) : sB2Star ν < sB1 ν := by
  have hν : 0 < ν := by linarith
  set r := Real.sqrt (ν * (ν - 8))
  have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
  have hr_sq : r ^ 2 = ν * (ν - 8) := Real.sq_sqrt (by nlinarith)
  have hlt_sq : ((ν + 2) * r) ^ 2 < (ν * (ν - 2)) ^ 2 := by
    rw [mul_pow, hr_sq]; nlinarith
  have hlt : (ν + 2) * r < ν * (ν - 2) :=
    lt_of_pow_lt_pow_left₀ 2 (by nlinarith) hlt_sq
  rw [sB2Star_apply, sB1_apply, div_lt_div_iff₀ (by linarith) (by linarith)]
  change (3 * ν + r) * (2 + ν) < ν * (4 * (ν + 1))
  linarith

/-- **Corollary (`cor:x1x2r8`)**: when `ν_Γ > 8`, case (a) (`s_FA`) applies on the whole segment
`s_M ∈ (s_U, 1]`, with `s_{\mathbb{B}_2^*} ≤ s_FA < s_S < s_U` (strict for `s_M < 1`), and at
`s_M = 1` the endpoint satisfies `σ(B_2^*; B) = λ_f(B)`. -/
theorem cor_x1x2r8 {μw μo μg : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg) (Γ : InvariantVertex)
    (h8 : 8 < viscRatio μw μo μg Γ)
    {sM : ℝ} (hsM : sM ∈ Ioc (sUmbilic (viscRatio μw μo μg Γ)) 1) :
    let ν := viscRatio μw μo μg Γ
    let M := invState μw μo μg Γ sM
    let sS := sSState ν sM
    let sF := sFAState ν sM
    sS ∈ Ico (0 : ℝ) (sUmbilic ν) ∧ sF ∈ Ico (0 : ℝ) (sUmbilic ν) ∧
      sF < sS ∧ sB1 ν ≤ sS ∧ sB2Star ν ≤ sF ∧
      (sM < 1 → sB2Star ν < sF) ∧
      (sM = 1 → sF = sB2Star ν ∧
        invShockSpeed ν (sB2Star ν) 1 = fastSpeed μw μo μg (invOpposite μw μo μg Γ)) ∧
      (∀ s ∈ Ioo sF sS, IsAdmissibleUndercompressiveShock μw μo μg (fun _ ↦ 1)
        (invShockSpeed ν s sM) (invState μw μo μg Γ s) M) ∧
      (IsLeftCharSShock μw μo μg (invShockSpeed ν sS sM) (invState μw μo μg Γ sS) M ∧
        ∃ γ : ℝ → Fin 2 → ℝ, IsRescaledViscousProfile (coreyFlux μw μo μg) (fun _ ↦ 1)
          (invShockSpeed ν sS sM) (invState μw μo μg Γ sS) M γ) ∧
      (IsRightCharFShock μw μo μg (invShockSpeed ν sF sM) (invState μw μo μg Γ sF) M ∧
        ∃ γ : ℝ → Fin 2 → ℝ, IsRescaledViscousProfile (coreyFlux μw μo μg) (fun _ ↦ 1)
          (invShockSpeed ν sF sM) (invState μw μo μg Γ sF) M γ) := by
  set ν := viscRatio μw μo μg Γ
  have hν : 0 < ν := viscRatio_pos hμw hμo hμg Γ
  have h1 : 1 < ν := by linarith
  have hU := sUmbilic_mem_Ioo hν
  have hsM_pos : 0 < sM := hU.1.trans hsM.1
  have hU12 : 1 / 2 < sUmbilic ν := (half_lt_sInflection_iff hν).mp h1 |>.1
  have hsM_half : 1 / 2 < sM := hU12.trans hsM.1
  have hQ_neg : polyQ ν sM < 0 := polyQ_neg_of_eight_lt h8 hsM_pos.le hsM.2
  have hS_pos : 0 < sSState ν sM := sSState_pos hν hsM_pos
  have hS_U : sSState ν sM < sUmbilic ν := sSState_lt_sUmbilic hν hsM.1 hsM_half
  have hB1_le_S : sB1 ν ≤ sSState ν sM := sB1_le_sSState hν hsM.1.le hsM.2
  have hFA_pos : 0 < sFAState ν sM := sFAState_pos hν hsM_pos
  have hFA_U : sFAState ν sM < sUmbilic ν := sFAState_lt_sUmbilic hν hsM.1 hsM_half hQ_neg.le
  have hFA_S : sFAState ν sM < sSState ν sM := sFAState_lt_sSState hν hsM.1 hsM_half hQ_neg.le
  have hB2_le : sB2Star ν ≤ sFAState ν sM := by
    rw [← sFAState_one (ν := ν)]
    exact sFAState_antiOn_Ioc hν hsM_pos hsM.2
  have hB2_lt : sM < 1 → sB2Star ν < sFAState ν sM := fun hlt ↦ by
    have hlt_inv : (1 : ℝ) / 1 < 1 / sM := one_div_lt_one_div_of_lt hsM_pos hlt
    have hFA1_lt : ∀ s₁ s₂ : ℝ, 0 < s₁ → s₁ < s₂ → s₂ ≤ 1 →
        sFAState ν s₂ < sFAState ν s₁ := fun s₁ s₂ hs1 hs12 hs21 ↦ by
      have hQ1 : polyQ ν s₁ < 0 := polyQ_neg_of_eight_lt h8 hs1.le (hs12.le.trans hs21)
      have hQ2 : polyQ ν s₂ < 0 := polyQ_neg_of_eight_lt h8 (hs1.trans hs12).le hs21
      have hinv := one_div_lt_one_div_of_lt hs1 hs12
      have hFA_eq : ∀ s : ℝ, 0 < s →
          sFAState ν s =
            (ν * (2 + 1 / s) +
              Real.sqrt (ν * (ν * (1 / s) ^ 2 + 4 * ν * (1 / s) - (4 * ν + 8)))) /
              (4 * (1 + ν)) := fun s hs ↦ by
        have hrt : Real.sqrt (-ν * polyQ ν s) =
            s * Real.sqrt (ν * (ν * (1 / s) ^ 2 + 4 * ν * (1 / s) - (4 * ν + 8))) := by
          have heq : -ν * polyQ ν s =
              s ^ 2 * (ν * (ν * (1 / s) ^ 2 + 4 * ν * (1 / s) - (4 * ν + 8))) := by
            rw [polyQ_apply]; field_simp [hs.ne']; ring
          rw [heq, Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs.le]
        rw [sFAState_apply, hrt]
        field_simp [hs.ne', (by linarith : 1 + ν ≠ 0)]
      rw [hFA_eq s₁ hs1, hFA_eq s₂ (hs1.trans hs12)]
      have hinv2_pos : 0 < 1 / s₂ := one_div_pos.mpr (hs1.trans hs12)
      have hsq : (1 / s₂) ^ 2 < (1 / s₁) ^ 2 := pow_lt_pow_left₀ hinv hinv2_pos.le (by norm_num)
      have hmono : ν * (1 / s₂) ^ 2 + 4 * ν * (1 / s₂) - (4 * ν + 8) ≤
          ν * (1 / s₁) ^ 2 + 4 * ν * (1 / s₁) - (4 * ν + 8) := by nlinarith
      have hrt_le := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hmono hν.le)
      have hlin : ν * (2 + 1 / s₂) < ν * (2 + 1 / s₁) := mul_lt_mul_of_pos_left (by linarith) hν
      exact div_lt_div_of_pos_right (by linarith) (by positivity)
    rw [← sFAState_one (ν := ν)]
    exact hFA1_lt sM 1 hsM_pos hlt le_rfl
  have hS_char := leftCharSShock_sSState hμw hμo hμg Γ hsM.1 hsM_half hsM.2
  have hF_char := rightCharFShock_sFAState hμw hμo hμg Γ hsM.1 hsM_half hsM.2 hQ_neg.le
  refine ⟨⟨hS_pos.le, hS_U⟩, ⟨hFA_pos.le, hFA_U⟩, hFA_S, hB1_le_S, hB2_le, hB2_lt, ?_,
    fun s hs ↦ ?_, hS_char, hF_char.2.2.2.1 hQ_neg, hF_char.2.2.2.2⟩
  · intro heq
    subst heq
    have hF1 := rightCharFShock_sFAState hμw hμo hμg Γ hsM.1 hsM_half le_rfl hQ_neg.le
    refine ⟨sFAState_one, ?_⟩
    have heq2 : invShockSpeed ν (sFAState ν 1) 1 =
        fastSpeed μw μo μg (invState μw μo μg Γ 1) := hF1.2.1
    rw [sFAState_one, invState_one] at heq2
    exact heq2
  · have hs0 : 0 ≤ s := hFA_pos.le.trans hs.1.le
    have hsU : s < sUmbilic ν := hs.2.trans hS_U
    have hs1 : s ≤ 1 := hsU.le.trans hU.2.le
    have hFB_lt_s : sFBState ν sM < s :=
      (sFBState_lt_sFAState hν hsM.1 hsM_half hsM.2 hQ_neg).1.trans hs.1
    exact invState_admissible_of_signs hμw hμo hμg Γ hs0 hsU hsM.1 hsM.2 hs.2
      (polyA_pos_of_sFAState_lt hν hsM_pos hQ_neg.le hs.1)
      ((polyB_neg_iff hν hsM_half hs1).mpr hFB_lt_s)

/-- Variant of `cor_x1x2r8` under the mixed-contact threshold `(ν_Γ^-)^2 / ν_Γ > 8`, deduced via
`(ν_Γ^-)^2 / ν_Γ < ν_Γ` (`viscRatioMinus_sq_div_viscRatio_lt`). -/
theorem cor_x1x2r8_of_viscRatioMinus {μw μo μg : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg) (Γ : InvariantVertex)
    (h8 : 8 < (viscRatioMinus μw μo μg Γ) ^ 2 / viscRatio μw μo μg Γ)
    {sM : ℝ} (hsM : sM ∈ Ioc (sUmbilic (viscRatio μw μo μg Γ)) 1) :
    let ν := viscRatio μw μo μg Γ
    let M := invState μw μo μg Γ sM
    let sS := sSState ν sM
    let sF := sFAState ν sM
    let S := invState μw μo μg Γ sS
    let F := invState μw μo μg Γ sF
    sS ∈ Ico (0 : ℝ) (sUmbilic ν) ∧ sF ∈ Ico (0 : ℝ) (sUmbilic ν) ∧
      sF < sS ∧ sB1 ν ≤ sS ∧ sB2Star ν ≤ sF ∧
      (∀ s ∈ Ioo sF sS, IsAdmissibleUndercompressiveShock μw μo μg (fun _ ↦ 1)
        (invShockSpeed ν s sM) (invState μw μo μg Γ s) M) ∧
      (IsLeftCharSShock μw μo μg (invShockSpeed ν sS sM) S M ∧
        ∃ γ : ℝ → Fin 2 → ℝ, IsRescaledViscousProfile (coreyFlux μw μo μg) (fun _ ↦ 1)
          (invShockSpeed ν sS sM) S M γ) ∧
      (IsRightCharFShock μw μo μg (invShockSpeed ν sF sM) F M ∧
        ∃ γ : ℝ → Fin 2 → ℝ, IsRescaledViscousProfile (coreyFlux μw μo μg) (fun _ ↦ 1)
          (invShockSpeed ν sF sM) F M γ) := by
  have hν8 : 8 < viscRatio μw μo μg Γ :=
    h8.trans (viscRatioMinus_sq_div_viscRatio_lt hμw hμo hμg Γ)
  obtain ⟨h1, h2, h3, h4, h5, _, _, h6, h7, h8'⟩ := cor_x1x2r8 hμw hμo hμg Γ hν8 hsM
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8'⟩

end LargeViscosityRatio

/-! ### 2. Small-Viscosity-Ratio Regime (`0 < ν_Γ ≤ 1`, `thm:x1x2x32`) -/

section SmallViscosityRatio

/-- When `0 < ν < 1`, `s_S(ν, s_M) < 1/2` for all `s_M`. -/
theorem sSState_lt_half {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1) (sM : ℝ) :
    sSState ν sM < 1 / 2 := by
  have hden := sSState_den_pos hν0 sM
  have h1 : 0 < 1 + ν := by linarith
  have hid : (2 * (1 + ν) * sM ^ 2 + ν * (1 - 2 * sM)) - 2 * ν * sM =
      2 * (1 + ν) * (sM - sUmbilic ν) ^ 2 + ν * (1 - ν) / (1 + ν) := by
    rw [sUmbilic_apply]; field_simp [h1.ne']; ring
  have hpos : 0 < (2 * (1 + ν) * sM ^ 2 + ν * (1 - 2 * sM)) - 2 * ν * sM := by
    rw [hid]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (by positivity) (sq_nonneg _))
      (div_pos (mul_pos hν0 (sub_pos.mpr hν1)) h1)
  rw [sSState_apply, div_lt_iff₀ hden]
  linarith

/-- Explicit shock speed `σ(s_U; 1/2) = 2` connecting the umbilic point and `B_0`. -/
lemma invShockSpeed_sUmbilic_half {ν : ℝ} (hν : 0 < ν) :
    invShockSpeed ν (sUmbilic ν) (1 / 2) = 2 := by
  have h1 : 1 + ν ≠ 0 := by linarith
  have hDU : reducedDenom ν (sUmbilic ν) = ν / (1 + ν) := by
    rw [reducedDenom_apply, sUmbilic_apply]; field_simp [h1]; ring
  have hDH : reducedDenom ν (1 / 2) = (1 + ν) / 4 := by
    rw [reducedDenom_apply]; ring
  rw [invShockSpeed_apply, hDU, hDH, sUmbilic_apply]
  field_simp [hν.ne', h1]; ring

/-- **Theorem (`thm:x1x2x32`)**: for `0 < ν_Γ ≤ 1`,
1. at `s_M = 1/2` (`M = B_0`), `s_S = s_FB = s_U` and `σ(U; B_0) = 2`;
2. for `s_M ∈ (1/2, 1]`, case (b) (`s_FB`) applies with `s_B2 ≤ s_FB < s_S < s_U` and
   `s_B1 ≤ s_S`, yielding admissible undercompressive shocks for every `s ∈ (s_FB, s_S)`;
3. for `s_M ∈ (s_U, 1/2)`, `s_S(ν_Γ, s_M) ∈ (s_U, 1/2)` lies on the same side of `U` as `M`. -/
theorem thm_x1x2x32 {μw μo μg : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg) (Γ : InvariantVertex)
    (hν1 : viscRatio μw μo μg Γ ≤ 1) :
    let ν := viscRatio μw μo μg Γ
    (sSState ν (1 / 2) = sUmbilic ν ∧ sFBState ν (1 / 2) = sUmbilic ν ∧
      invShockSpeed ν (sUmbilic ν) (1 / 2) = 2) ∧
    (∀ sM ∈ Ioc (1 / 2 : ℝ) 1,
      let M := invState μw μo μg Γ sM
      let sS := sSState ν sM
      let sF := sFBState ν sM
      let S := invState μw μo μg Γ sS
      let F := invState μw μo μg Γ sF
      sS ∈ Ico (0 : ℝ) (sUmbilic ν) ∧ sF ∈ Ico (0 : ℝ) (sUmbilic ν) ∧
        sF < sS ∧ sB1 ν ≤ sS ∧ sB2 ν ≤ sF ∧
        (∀ s ∈ Ioo sF sS, IsAdmissibleUndercompressiveShock μw μo μg (fun _ ↦ 1)
          (invShockSpeed ν s sM) (invState μw μo μg Γ s) M) ∧
        (IsLeftCharSShock μw μo μg (invShockSpeed ν sS sM) S M ∧
          ∃ γ : ℝ → Fin 2 → ℝ, IsRescaledViscousProfile (coreyFlux μw μo μg) (fun _ ↦ 1)
            (invShockSpeed ν sS sM) S M γ) ∧
        (IsLeftCharUShock μw μo μg (invShockSpeed ν sF sM) F M ∧
          ∃ γ : ℝ → Fin 2 → ℝ, IsRescaledViscousProfile (coreyFlux μw μo μg) (fun _ ↦ 1)
            (invShockSpeed ν sF sM) F M γ)) ∧
    (∀ sM ∈ Ioo (sUmbilic ν) (1 / 2), sSState ν sM ∈ Ioo (sUmbilic ν) (1 / 2)) := by
  set ν := viscRatio μw μo μg Γ
  have hν : 0 < ν := viscRatio_pos hμw hμo hμg Γ
  have hU := sUmbilic_mem_Ioo hν
  have hU_le_half : sUmbilic ν ≤ 1 / 2 := (sInflection_le_half_iff hν).mp hν1 |>.1
  refine ⟨⟨sSState_half hν.ne', sFBState_half hν, invShockSpeed_sUmbilic_half hν⟩, ?_, ?_⟩
  · intro sM hsM
    have hsM_half : 1 / 2 < sM := hsM.1
    have hsMU : sUmbilic ν < sM := hU_le_half.trans_lt hsM_half
    have hQ : 0 < polyQ ν sM := polyQ_pos_of_nu_le_one hν hν1 hsM_half
    have hsM_pos : 0 < sM := by linarith
    have hS_pos : 0 < sSState ν sM := sSState_pos hν hsM_pos
    have hS_U : sSState ν sM < sUmbilic ν := sSState_lt_sUmbilic hν hsMU hsM_half
    have hB1_le : sB1 ν ≤ sSState ν sM := sB1_le_sSState hν hsMU.le hsM.2
    have hFB_pos : 0 < sFBState ν sM := sFBState_pos hν hsM_pos.le
    have hFB_U : sFBState ν sM < sUmbilic ν := sFBState_lt_sUmbilic hν hsM_half
    have hFB_S : sFBState ν sM < sSState ν sM := sFBState_lt_sSState hν hsMU hsM_half
    have hB2_le : sB2 ν ≤ sFBState ν sM := by
      rw [← sFBState_one hν]; exact sFBState_antiOn hν hsMU.le hsM.2
    have hS_char := leftCharSShock_sSState hμw hμo hμg Γ hsMU hsM_half hsM.2
    have hF_char := leftCharUShock_sFBState hμw hμo hμg Γ hsMU hsM_half hsM.2 hQ
    refine ⟨⟨hS_pos.le, hS_U⟩, ⟨hFB_pos.le, hFB_U⟩, hFB_S, hB1_le, hB2_le, fun s hs ↦ ?_,
      hS_char, hF_char⟩
    have hs0 : 0 ≤ s := hFB_pos.le.trans hs.1.le
    have hsU : s < sUmbilic ν := hs.2.trans hS_U
    have hs1 : s ≤ 1 := hsU.le.trans hU.2.le
    exact invState_admissible_of_signs hμw hμo hμg Γ hs0 hsU hsMU hsM.2 hs.2
      (polyA_pos_of_polyQ_pos hν hsM_pos hQ s) ((polyB_neg_iff hν hsM_half hs1).mpr hs.1)
  · intro sM hsM
    have hU_lt_half : sUmbilic ν < 1 / 2 := hsM.1.trans hsM.2
    have hν_lt : ν < 1 := by
      rw [sUmbilic_apply, div_lt_iff₀ (by linarith)] at hU_lt_half; linarith
    exact ⟨sUmbilic_lt_sSState hν hsM.1 hsM.2, sSState_lt_half hν hν_lt sM⟩

end SmallViscosityRatio

/-! ### 3. ODE Obstructions, Claim (L1145), and Exact `iff` Completeness -/

section SharpCompleteness

private lemma exists_root_Ioo_of_deriv_neg {g : ℝ → ℝ} {a b da db : ℝ}
    (hab : a < b) (hcont : ContinuousOn g (Icc a b))
    (hga : g a = 0) (hgb : g b = 0)
    (hda : HasDerivAt g da a) (hda_neg : da < 0)
    (hdb : HasDerivAt g db b) (hdb_neg : db < 0) :
    ∃ c ∈ Ioo a b, g c = 0 := by
  obtain ⟨δ₁, hδ₁, h₁⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp
      ((hda.tendsto_slope_zero_right).eventually (Iio_mem_nhds hda_neg)))
  obtain ⟨δ₂, hδ₂, h₂⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp
      ((hdb.tendsto_slope_zero_left).eventually (Iio_mem_nhds hdb_neg)))
  set t₁ : ℝ := min (δ₁ / 2) ((b - a) / 3)
  set t₂ : ℝ := -(min (δ₂ / 2) ((b - a) / 3))
  have ht₁_pos : 0 < t₁ := lt_min (half_pos hδ₁) (by linarith)
  have ht₂_neg : t₂ < 0 := neg_neg_of_pos (lt_min (half_pos hδ₂) (by linarith))
  have h1_ball : t₁ ∈ ball (0 : ℝ) δ₁ := by
    rw [mem_ball, dist_zero_right, Real.norm_of_nonneg ht₁_pos.le]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ₁)
  have h2_ball : t₂ ∈ ball (0 : ℝ) δ₂ := by
    rw [mem_ball, dist_zero_right, Real.norm_of_nonpos ht₂_neg.le]
    dsimp only [t₂]; rw [neg_neg]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ₂)
  have hg₁ : g (a + t₁) < 0 := by
    have hslope := h₁ (mem_ball.mp h1_ball) ht₁_pos
    rw [smul_eq_mul, hga, sub_zero] at hslope
    have hmul := mul_neg_of_pos_of_neg ht₁_pos hslope
    rwa [← mul_assoc, mul_inv_cancel₀ ht₁_pos.ne', one_mul] at hmul
  have hg₂ : 0 < g (b + t₂) := by
    have hslope := h₂ (mem_ball.mp h2_ball) ht₂_neg
    rw [smul_eq_mul, hgb, sub_zero] at hslope
    have hmul := mul_pos_of_neg_of_neg ht₂_neg hslope
    rwa [← mul_assoc, mul_inv_cancel₀ ht₂_neg.ne, one_mul] at hmul
  have h1_le_2 : a + t₁ ≤ b + t₂ := by
    have ht1_le : t₁ ≤ (b - a) / 3 := min_le_right _ _
    have ht2_ge : -((b - a) / 3) ≤ t₂ := neg_le_neg (min_le_right _ _)
    linarith
  have hsub : Icc (a + t₁) (b + t₂) ⊆ Icc a b := fun x hx ↦
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  obtain ⟨c, hc_mem, hc_eq⟩ := intermediate_value_Icc h1_le_2 (hcont.mono hsub)
    ⟨hg₁.le, hg₂.le⟩
  refine ⟨c, ⟨by linarith [hc_mem.1], by linarith [hc_mem.2]⟩, hc_eq⟩

/-- **Same-side ODE obstruction above `s_U`**: no admissible identity-viscosity undercompressive
shock can join two distinct states `sL ∈ [s_U, 1]` and `sM ∈ (s_U, 1]`. -/
theorem no_viscousProfile_crossing_above_sUmbilic {μw μo μg : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg) (Γ : InvariantVertex)
    {sL sM σ : ℝ} (hsL : sL ∈ Icc (sUmbilic (viscRatio μw μo μg Γ)) 1)
    (hsM : sM ∈ Ioc (sUmbilic (viscRatio μw μo μg Γ)) 1) (hne : sL ≠ sM) :
    ¬ IsAdmissibleUndercompressiveShock μw μo μg (fun _ ↦ 1) σ
        (invState μw μo μg Γ sL) (invState μw μo μg Γ sM) := by
  set ν := viscRatio μw μo μg Γ
  have hν : 0 < ν := viscRatio_pos hμw hμo hμg Γ
  intro hadm
  rw [isAdmissibleUndercompressiveShock_iff] at hadm
  obtain ⟨_, _, hcross, γ, hprof⟩ := hadm
  rw [isCrossingDiscontinuity_iff] at hcross
  rcases eq_or_lt_of_le hsL.1 with rfl | hsL_gt
  · have hsp := speeds_invState_of_le_sUmbilic hμw hμo hμg Γ (le_rfl : sUmbilic ν ≤ sUmbilic ν)
    have hlamA := lambdaA_sUmbilic hμw hμo hμg Γ
    have hlamB := lambdaB_sUmbilic hμw hμo hμg Γ
    linarith [hcross.2.2.1, hcross.2.2.2.1, hsp.1, hsp.2]
  · obtain ⟨_, _, hhet⟩ := eq_invState_along_viscousProfile_of_crossing hμw hμo hμg Γ
      hsM.1 hcross.2.2.2.2.2 hprof
    let g : ℝ → ℝ := fun s ↦ reducedFlux ν s - reducedFlux ν sL - σ * (s - sL)
    have hg_c1 : ContDiffOn ℝ 1 g univ :=
      ((contDiff_reducedFlux hν).sub contDiff_const |>.sub
        (contDiff_const.mul (contDiff_id.sub contDiff_const))).contDiffOn
    have hg_cont : Continuous g := continuousOn_univ.mp hg_c1.continuousOn
    have hgL : g sL = 0 := by simp [g]
    have hgM : g sM = 0 := by
      have hrh := (satisfiesRankineHugoniot_invState_iff hμw hμo hμg Γ σ sL sM).mp hcross.2.1
      rw [MeasureTheory.satisfiesRankineHugoniot_iff, smul_eq_mul] at hrh
      simp only [g]; linarith
    have hderiv : ∀ s : ℝ, HasDerivAt g (lambdaB μw μo μg Γ s - σ) s := fun s ↦ by
      have h1 := (hasDerivAt_reducedFlux hμw hμo hμg Γ s).sub_const (reducedFlux ν sL)
      have h2 := ((hasDerivAt_id s).sub_const sL).const_mul σ
      exact (h1.sub h2).congr_deriv (by ring)
    have hspL := speeds_invState_of_sUmbilic_le hμw hμo hμg Γ hsL_gt.le
    have hspM := speeds_invState_of_sUmbilic_le hμw hμo hμg Γ hsM.1.le
    have hdL : lambdaB μw μo μg Γ sL - σ < 0 := by linarith [hcross.2.2.1, hspL.1]
    have hdM : lambdaB μw μo μg Γ sM - σ < 0 := by linarith [hcross.2.2.2.2.1, hspM.1]
    obtain ⟨c, hc_mem, hgc⟩ : ∃ c ∈ Ioo (min sL sM) (max sL sM), g c = 0 := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [min_eq_left hlt.le, max_eq_right hlt.le]
        exact exists_root_Ioo_of_deriv_neg hlt hg_cont.continuousOn hgL hgM
          (hderiv sL) hdL (hderiv sM) hdM
      · rw [min_eq_right hgt.le, max_eq_left hgt.le]
        exact exists_root_Ioo_of_deriv_neg hgt hg_cont.continuousOn hgM hgL
          (hderiv sM) hdM (hderiv sL) hdL
    exact ODE.not_exists_heteroclinic_of_root_mem_Ioo hc_mem isOpen_univ (mem_univ c)
      hg_c1 hgc ⟨fun ξ ↦ effSat Γ (γ ξ), hhet⟩

/-- **Same-side crossing obstruction below `s_U`**: no crossing discontinuity along `[Γ, B]`
can join two distinct states `sL, sM ∈ [0, s_U]`. -/
theorem no_crossing_below_sUmbilic {μw μo μg : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg) (Γ : InvariantVertex)
    {sL sM σ : ℝ} (hsL : sL ∈ Icc (0 : ℝ) (sUmbilic (viscRatio μw μo μg Γ)))
    (hsM : sM ∈ Icc (0 : ℝ) (sUmbilic (viscRatio μw μo μg Γ))) (hne : sL ≠ sM) :
    ¬ IsCrossingDiscontinuity μw μo μg σ (invState μw μo μg Γ sL) (invState μw μo μg Γ sM) := by
  set ν := viscRatio μw μo μg Γ
  have hν : 0 < ν := viscRatio_pos hμw hμo hμg Γ
  have hU := sUmbilic_mem_Ioo hν
  intro hcross
  rw [isCrossingDiscontinuity_iff] at hcross
  obtain ⟨_, hRH, _, hfL, _, hfM⟩ := hcross
  have hRH1d := (satisfiesRankineHugoniot_invState_iff hμw hμo hμg Γ σ sL sM).mp hRH
  have hσ_eq : σ = invShockSpeed ν sL sM := invShockSpeed_eq_of_rh hν hne hRH1d
  have hσ_pos : 0 < σ := by
    rw [hσ_eq]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact invShockSpeed_pos hν hsL.1 hlt (hsM.2.trans hU.2.le)
    · rw [invShockSpeed_comm]
      exact invShockSpeed_pos hν hsM.1 hgt (hsL.2.trans hU.2.le)
  have hQM : invProfileQuad ν σ sL sM = 0 := invProfileQuad_eq_zero_of_rh hν hne hRH1d
  have hsum : reducedDenom ν sM * invProfileQuad ν σ sL sL +
      reducedDenom ν sL * invProfileQuad ν σ sM sM +
      σ * (1 + ν) * reducedDenom ν sL * reducedDenom ν sM * (sM - sL) ^ 2 = 0 := by
    have h1 := reducedDenom ν sM * invProfileQuad ν σ sL sL
    have h2 := reducedDenom ν sL * invProfileQuad ν σ sM sM
    have hsig : σ * reducedDenom ν sL * reducedDenom ν sM = ν * (sM + sL - 2 * sM * sL) := by
      rw [invProfileQuad_apply] at hQM; linarith
    have hL : reducedDenom ν sM * invProfileQuad ν σ sL sL =
        2 * ν * sL * (1 - sL) * reducedDenom ν sM -
          reducedDenom ν sL * (σ * reducedDenom ν sL * reducedDenom ν sM) := by
      simp only [invProfileQuad_apply]; ring
    have hM : reducedDenom ν sL * invProfileQuad ν σ sM sM =
        2 * ν * sM * (1 - sM) * reducedDenom ν sL -
          reducedDenom ν sM * (σ * reducedDenom ν sL * reducedDenom ν sM) := by
      simp only [invProfileQuad_apply]; ring
    have hS : σ * (1 + ν) * reducedDenom ν sL * reducedDenom ν sM * (sM - sL) ^ 2 =
        (1 + ν) * (sM - sL) ^ 2 * (σ * reducedDenom ν sL * reducedDenom ν sM) := by ring
    rw [hL, hM, hS, hsig]; simp only [reducedDenom_apply]; ring
  have hDL := reducedDenom_pos hν sL
  have hDM := reducedDenom_pos hν sM
  have hQL_pos : 0 < invProfileQuad ν σ sL sL := by
    rw [invProfileQuad_self hμw hμo hμg Γ σ sL]
    have hspL := (speeds_invState_of_le_sUmbilic hμw hμo hμg Γ hsL.2).2
    exact mul_pos (sq_pos_of_pos hDL) (by linarith)
  have hQM_pos : 0 < invProfileQuad ν σ sM sM := by
    rw [invProfileQuad_self hμw hμo hμg Γ σ sM]
    have hspM := (speeds_invState_of_le_sUmbilic hμw hμo hμg Γ hsM.2).2
    exact mul_pos (sq_pos_of_pos hDM) (by linarith)
  have hT1 : 0 < reducedDenom ν sM * invProfileQuad ν σ sL sL := mul_pos hDM hQL_pos
  have hT2 : 0 < reducedDenom ν sL * invProfileQuad ν σ sM sM := mul_pos hDL hQM_pos
  have hT3 : 0 < σ * (1 + ν) * reducedDenom ν sL * reducedDenom ν sM * (sM - sL) ^ 2 :=
    mul_pos (mul_pos (mul_pos (mul_pos hσ_pos (by linarith)) hDL) hDM)
      (sq_pos_of_ne_zero (sub_ne_zero.mpr hne.symm))
  linarith

/-- Sign positivity of `polyB ν s_M s_L` when `0 < ν < 1`, `s_U < s_M ≤ 1/2`, and
`0 ≤ s_L < s_U`. -/
lemma polyB_pos_of_le_half_lt_sUmbilic {ν sM sL : ℝ} (hν : 0 < ν)
    (hsMU : sUmbilic ν < sM) (hsM : sM ≤ 1 / 2) (hsL0 : 0 ≤ sL) (hsLU : sL < sUmbilic ν) :
    0 < polyB ν sM sL := by
  have h1 : 0 < ν + 1 := by linarith
  have hsM_pos : 0 < sM := (sUmbilic_mem_Ioo hν).1.trans hsMU
  have hU_eq : polyB ν sM (sUmbilic ν) = ν * (1 - 2 * sM) / (1 + ν) := by
    rw [polyB_apply, sUmbilic_apply]; field_simp [h1.ne']; ring
  have hU_nn : 0 ≤ polyB ν sM (sUmbilic ν) := by
    rw [hU_eq]; exact div_nonneg (mul_nonneg hν.le (by linarith)) (by linarith : 0 ≤ 1 + ν)
  have hdiff : polyB ν sM sL - polyB ν sM (sUmbilic ν) =
      (sUmbilic ν - sL) * ((1 - 2 * sM) * (ν + 1) * (sL + sUmbilic ν) + 2 * sM * (ν + 1)) := by
    rw [polyB_apply, polyB_apply]; ring
  have hlin1 : 0 ≤ (1 - 2 * sM) * (ν + 1) * (sL + sUmbilic ν) :=
    mul_nonneg (mul_nonneg (by linarith) h1.le) (add_nonneg hsL0 (sUmbilic_mem_Ioo hν).1.le)
  have hlin2 : 0 < 2 * sM * (ν + 1) := mul_pos (by linarith) h1
  have hpos : 0 < (sUmbilic ν - sL) *
      ((1 - 2 * sM) * (ν + 1) * (sL + sUmbilic ν) + 2 * sM * (ν + 1)) :=
    mul_pos (sub_pos.mpr hsLU) (by linarith)
  linarith

/-- **Claim (Section 6, line 1145)**: for `0 < ν_Γ ≤ 1`, if `R = invState Γ s_R` lies in
`(U, B_0]` (`s_U < s_R ≤ 1/2`), then there is NO distinct left state `L = invState Γ s_L`
(`s_L ∈ [0, 1]`, `s_L ≠ s_R`) admitting an undercompressive shock to `R`. -/
theorem claim_L1145_no_undercompressive_before_D0 {μw μo μg : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg) (Γ : InvariantVertex)
    {sR sL : ℝ} (hsR : sR ∈ Ioc (sUmbilic (viscRatio μw μo μg Γ)) sB0)
    (hsL : sL ∈ Icc (0 : ℝ) 1) (hne : sL ≠ sR) :
    ¬ ∃ σ : ℝ, IsAdmissibleUndercompressiveShock μw μo μg (fun _ ↦ 1) σ
        (invState μw μo μg Γ sL) (invState μw μo μg Γ sR) := by
  set ν := viscRatio μw μo μg Γ
  have hν : 0 < ν := viscRatio_pos hμw hμo hμg Γ
  have hU := sUmbilic_mem_Ioo hν
  rw [sB0_eq] at hsR
  have hsR1 : sR ≤ 1 := hsR.2.trans (by norm_num)
  rintro ⟨σ, hadm⟩
  by_cases hsLU : sL < sUmbilic ν
  · rw [isAdmissibleUndercompressiveShock_iff] at hadm
    have hcross := hadm.2.2.1
    rw [isCrossingDiscontinuity_iff] at hcross
    have hRH1d := (satisfiesRankineHugoniot_invState_iff hμw hμo hμg Γ σ sL sR).mp hcross.2.1
    have hσ_eq : σ = invShockSpeed ν sL sR := invShockSpeed_eq_of_rh hν hne hRH1d
    have hpolyB_pos : 0 < polyB ν sR sL :=
      polyB_pos_of_le_half_lt_sUmbilic hν hsR.1 hsR.2 hsL.1 hsLU
    have heq := invShockSpeed_sub_lambdaB_eq hμw hμo hμg Γ sL sR
    dsimp only at heq
    have hlt_LR : sL < sR := hsLU.trans hsR.1
    have hpos : 0 < (invShockSpeed ν sL sR - lambdaB μw μo μg Γ sL) *
        (reducedDenom ν sL) ^ 2 * reducedDenom ν sR := by
      rw [heq]; exact mul_pos (mul_pos hν (sub_pos.mpr hlt_LR)) hpolyB_pos
    have hDL := reducedDenom_pos hν sL
    have hDR := reducedDenom_pos hν sR
    have hlam_lt : lambdaB μw μo μg Γ sL < invShockSpeed ν sL sR := by
      have hsub : 0 < invShockSpeed ν sL sR - lambdaB μw μo μg Γ sL :=
        pos_of_mul_pos_left (pos_of_mul_pos_left hpos hDR.le) (sq_nonneg _)
      linarith
    have hspL := (speeds_invState_of_le_sUmbilic hμw hμo hμg Γ hsLU.le).2
    linarith [hcross.2.2.2.1, hspL]
  · exact no_viscousProfile_crossing_above_sUmbilic hμw hμo hμg Γ
      ⟨not_lt.mp hsLU, hsL.2⟩ ⟨hsR.1, hsR1⟩ hne hadm

/-- **Exact `iff` completeness along invariant lines**: for every `ν_Γ > 0`, `s_M ∈ (s_U, 1]`,
`s_L ∈ [0, 1]` with `s_L ≠ s_M`, and `σ ∈ ℝ`, `(invState Γ s_L, invState Γ s_M, σ)` forms an
admissible identity-viscosity undercompressive shock iff `σ = σ(s_L; s_M)`, `1/2 < s_M`,
`s_L < s_S(ν_Γ, s_M)`, and `s_F < s_L` (where `s_F = s_FA` if `polyQ ≤ 0` and `s_F = s_FB` if
`polyQ > 0`). -/
theorem admissibleUndercompressive_invState_iff {μw μo μg : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg) (Γ : InvariantVertex)
    {sL sM σ : ℝ} (hsL : sL ∈ Icc (0 : ℝ) 1)
    (hsM : sM ∈ Ioc (sUmbilic (viscRatio μw μo μg Γ)) 1) (hne : sL ≠ sM) :
    let ν := viscRatio μw μo μg Γ
    IsAdmissibleUndercompressiveShock μw μo μg (fun _ ↦ 1) σ
        (invState μw μo μg Γ sL) (invState μw μo μg Γ sM) ↔
      σ = invShockSpeed ν sL sM ∧
        1 / 2 < sM ∧
        sL < sSState ν sM ∧
        (polyQ ν sM ≤ 0 → sFAState ν sM < sL) ∧
        (0 < polyQ ν sM → sFBState ν sM < sL) := by
  set ν := viscRatio μw μo μg Γ
  have hν : 0 < ν := viscRatio_pos hμw hμo hμg Γ
  have hU := sUmbilic_mem_Ioo hν
  constructor
  · intro hadm
    have hcross := (isAdmissibleUndercompressiveShock_iff.mp hadm).2.2.1
    rw [isCrossingDiscontinuity_iff] at hcross
    have hRH1d := (satisfiesRankineHugoniot_invState_iff hμw hμo hμg Γ σ sL sM).mp hcross.2.1
    have hσ_eq : σ = invShockSpeed ν sL sM := invShockSpeed_eq_of_rh hν hne hRH1d
    have hsLU : sL < sUmbilic ν := by
      by_contra hge
      exact no_viscousProfile_crossing_above_sUmbilic hμw hμo hμg Γ
        ⟨not_lt.mp hge, hsL.2⟩ hsM hne hadm
    have hsM_half : 1 / 2 < sM := by
      by_contra hle
      exact claim_L1145_no_undercompressive_before_D0 hμw hμo hμg Γ
        ⟨hsM.1, by rw [sB0_eq]; exact not_lt.mp hle⟩ hsL hne ⟨σ, hadm⟩
    have hspL := speeds_invState_of_le_sUmbilic hμw hμo hμg Γ hsLU.le
    have hspM := speeds_invState_of_sUmbilic_le hμw hμo hμg Γ hsM.1.le
    have hDL := reducedDenom_pos hν sL
    have hDM := reducedDenom_pos hν sM
    have hs_lt_S : sL < sSState ν sM := by
      have heq := invShockSpeed_sub_lambdaA_eq hμw hμo hμg Γ sL sM
      dsimp only at heq
      have hlamA : lambdaA μw μo μg Γ sL < invShockSpeed ν sL sM := by
        rw [← hσ_eq, ← hspL.1]; exact hcross.2.2.1
      have hmul : 0 < (2 * (1 + ν) * sM ^ 2 + ν * (1 - 2 * sM)) * (sSState ν sM - sL) := by
        rw [← heq]
        exact mul_pos (mul_pos (sub_pos.mpr hlamA) hDL) hDM
      have hsub : 0 < sSState ν sM - sL := pos_of_mul_pos_right hmul (sSState_den_pos hν sM).le
      linarith
    have hpolyB_neg : polyB ν sM sL < 0 := by
      have heq := invShockSpeed_sub_lambdaB_eq hμw hμo hμg Γ sL sM
      dsimp only at heq
      have hlamB : invShockSpeed ν sL sM < lambdaB μw μo μg Γ sL := by
        rw [← hσ_eq, ← hspL.2]; exact hcross.2.2.2.1
      have hmul : ν * (sM - sL) * polyB ν sM sL < 0 := by
        rw [← heq]
        exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr hlamB) (sq_pos_of_pos hDL))
          hDM
      exact neg_of_mul_neg_right hmul (mul_pos hν (sub_pos.mpr (hsLU.trans hsM.1))).le
    have hpolyA_pos : 0 < polyA ν sM sL := by
      have heq := lambdaA_right_sub_invShockSpeed_eq hμw hμo hμg Γ sL sM
      dsimp only at heq
      have hlamAM : invShockSpeed ν sL sM < lambdaA μw μo μg Γ sM := by
        rw [← hσ_eq, ← hspM.2]; exact hcross.2.2.2.2.2
      rw [← heq]
      exact mul_pos (mul_pos (sub_pos.mpr hlamAM) hDL) hDM
    have hsFB_lt : sFBState ν sM < sL := (polyB_neg_iff hν hsM_half hsL.2).mp hpolyB_neg
    refine ⟨hσ_eq, hsM_half, hs_lt_S, fun hQ ↦ ?_, fun _ ↦ hsFB_lt⟩
    have hFB_le : sFAStateMinus ν sM ≤ sFBState ν sM :=
      (sFBState_le_sFAState hν hsM.1 hsM_half hsM.2 hQ).2
    have hM_lt : sFAStateMinus ν sM < sL := hFB_le.trans_lt hsFB_lt
    by_contra hle
    have hnp := polyA_nonpos_of_between_roots hν (by linarith) hQ hM_lt.le (not_lt.mp hle)
    linarith
  · rintro ⟨rfl, hsM_half, hs_lt_S, hFA, hFB⟩
    have hsMU : sUmbilic ν < sM := hsM.1
    have hS_U : sSState ν sM < sUmbilic ν := sSState_lt_sUmbilic hν hsMU hsM_half
    have hsLU : sL < sUmbilic ν := hs_lt_S.trans hS_U
    have hsL1 : sL ≤ 1 := hsLU.le.trans hU.2.le
    rcases le_or_gt (polyQ ν sM) 0 with hQ | hQ
    · have hFA_lt := hFA hQ
      have hFB_lt : sFBState ν sM < sL :=
        (sFBState_le_sFAState hν hsMU hsM_half hsM.2 hQ).1.trans_lt hFA_lt
      exact invState_admissible_of_signs hμw hμo hμg Γ hsL.1 hsLU hsMU hsM.2 hs_lt_S
        (polyA_pos_of_sFAState_lt hν (by linarith) hQ hFA_lt)
        ((polyB_neg_iff hν hsM_half hsL1).mpr hFB_lt)
    · have hFB_lt := hFB hQ
      exact invState_admissible_of_signs hμw hμo hμg Γ hsL.1 hsLU hsMU hsM.2 hs_lt_S
        (polyA_pos_of_polyQ_pos hν (by linarith) hQ sL)
        ((polyB_neg_iff hν hsM_half hsL1).mpr hFB_lt)

end SharpCompleteness

end Papers.arxiv_2412_04439
