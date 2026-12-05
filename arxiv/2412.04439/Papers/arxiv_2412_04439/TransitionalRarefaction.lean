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

import Mathlib.Tactic.FieldSimp

/-!
# Transitional Rarefaction Waves along Invariant Lines (`thm:transRaref`)

Formalizes Section 5.1 of `arXiv:2412.04439` (*Structure
of undercompressive shock waves in three-phase flow in porous media* by L. F. Lozano, I. Ledoino,
B. J. Plohr, and D. Marchesin):

1. **Invariant-line rarefactions (`\eqref{eq:systemEDO_rarefaction}`)**:
   `IsInvariantRarefaction` expresses a monotone rarefaction wave along `[Γ, B]` between `s₀ ≤ s₁`,
   with right eigenvector `invOpposite - invVertex` for `familySpeed` and strictly increasing
   characteristic speed on `[s₀, s₁]`.
2. **Intermediate shock state `M₃` (`\eqref{eq:TransRareM3A}`, `\eqref{eq:TransRarefaUltimo}`)**:
   singularity-free formula `sM3State`, verification of `polyB ν s_M s_{M_3} = 0`, bounds
   `s_U ≤ s_{M_3} < s_I` (with `s_{M_3} < s_M`), positivity `polyA ν s_M s_{M_3} > 0`, and
   existence of the left-characteristic `s`-shock `M₃ →^{'S_s} M` (`leftCharSShock_sM3State`).
3. **Transitional rarefaction theorem (`thm:transRaref`)**: `thm_transRaref` proves both
   branches for `0 < ν_Γ < 1`, `s_U ∈ [0, s_U]`, and `s_M ∈ (s_U, 1/2]`:
   * (a) `s_M ∈ (s_U, s_I]`: `U →^{R_f} U_umb →^{R_s} M` with speed compatibility at `U_umb`;
   * (b) `s_M ∈ (s_I, 1/2]`: `U →^{R_f} U_umb →^{R_s} M_3 →^{'S_s} M` with speed compatibility
     at both `U_umb` and `M_3`.

## Main declarations

* `IsInvariantRarefaction`, `isInvariantRarefaction_def`, `isInvariantRarefaction_iff`.
* `sM3State`, `sM3State_def`, `sM3State_apply`, `sM3State_half`, `polyB_sM3State`,
  `sUmbilic_le_sM3State`, `sM3State_lt_sM`, `sM3State_lt_sInflection`, `leftCharSShock_sM3State`.
* `isInvariantRarefaction_fast_le_sUmbilic`, `isInvariantRarefaction_slow_Icc_inflection`,
  `thm_transRaref`.

## Source correspondence

* `main.tex` Section 2.1 (`\eqref{eq:systemEDO_rarefaction}`),
  Section 5.1 (`\label{section:TransiRarefaction}`, `Theorem \ref{thm:transRaref}`,
  `\eqref{sec:transRarefaction}`–`\eqref{eq:TransRarefaUltimo}`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Matrix Metric Set Topology
open scoped Matrix

namespace Papers.arxiv_2412_04439

/-! ### 1. Invariant-Line Rarefaction Predicate -/

section InvariantRarefaction

/-- An invariant-line `i`-rarefaction wave from `invState Γ s₀` to `invState Γ s₁` (`s₀ ≤ s₁`):
every intermediate state lies in `satTriangle`, the line tangent `invOpposite - invVertex` is a
right eigenvector of `DF` for `familySpeed ... isFast`, and `familySpeed ... isFast` increases
strictly along `[s₀, s₁]` (`\eqref{eq:systemEDO_rarefaction}`, Section 2.1). -/
def IsInvariantRarefaction (μw μo μg : ℝ) (Γ : InvariantVertex) (isFast : Bool)
    (s₀ s₁ : ℝ) : Prop :=
  s₀ ≤ s₁ ∧
    (∀ s ∈ Icc s₀ s₁,
      invState μw μo μg Γ s ∈ satTriangle ∧
        IsRightEigenvec (coreyJacobian μw μo μg (invState μw μo μg Γ s))
          (familySpeed μw μo μg isFast (invState μw μo μg Γ s))
          (invOpposite μw μo μg Γ - invVertex Γ)) ∧
    StrictMonoOn (fun s ↦ familySpeed μw μo μg isFast (invState μw μo μg Γ s)) (Icc s₀ s₁)

lemma isInvariantRarefaction_def (μw μo μg : ℝ) (Γ : InvariantVertex) (isFast : Bool)
    (s₀ s₁ : ℝ) :
    IsInvariantRarefaction μw μo μg Γ isFast s₀ s₁ ↔
      s₀ ≤ s₁ ∧
        (∀ s ∈ Icc s₀ s₁,
          invState μw μo μg Γ s ∈ satTriangle ∧
            IsRightEigenvec (coreyJacobian μw μo μg (invState μw μo μg Γ s))
              (familySpeed μw μo μg isFast (invState μw μo μg Γ s))
              (invOpposite μw μo μg Γ - invVertex Γ)) ∧
        StrictMonoOn (fun s ↦ familySpeed μw μo μg isFast (invState μw μo μg Γ s))
          (Icc s₀ s₁) :=
  (Iff.rfl)

@[simp] lemma isInvariantRarefaction_iff {μw μo μg : ℝ} {Γ : InvariantVertex}
    {isFast : Bool} {s₀ s₁ : ℝ} :
    IsInvariantRarefaction μw μo μg Γ isFast s₀ s₁ ↔
      s₀ ≤ s₁ ∧
        (∀ s ∈ Icc s₀ s₁,
          invState μw μo μg Γ s ∈ satTriangle ∧
            IsRightEigenvec (coreyJacobian μw μo μg (invState μw μo μg Γ s))
              (familySpeed μw μo μg isFast (invState μw μo μg Γ s))
              (invOpposite μw μo μg Γ - invVertex Γ)) ∧
        StrictMonoOn (fun s ↦ familySpeed μw μo μg isFast (invState μw μo μg Γ s))
          (Icc s₀ s₁) :=
  (Iff.rfl)

/-- For `0 < ν_Γ < 1` (so `s_U < s_I`), any subsegment `[s₀, s₁] ⊆ [0, s_U]` is an invariant
fast rarefaction (`U →^{R_f} U_umb` in `thm:transRaref`). -/
theorem isInvariantRarefaction_fast_le_sUmbilic {μw μo μg : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg) (Γ : InvariantVertex)
    (hν1 : viscRatio μw μo μg Γ < 1) {s₀ s₁ : ℝ}
    (hs₀ : 0 ≤ s₀) (hle : s₀ ≤ s₁) (hs₁ : s₁ ≤ sUmbilic (viscRatio μw μo μg Γ)) :
    IsInvariantRarefaction μw μo μg Γ true s₀ s₁ := by
  set ν := viscRatio μw μo μg Γ
  have hν : 0 < ν := viscRatio_pos hμw hμo hμg Γ
  have hU := sUmbilic_mem_Ioo hν
  have hUI : sUmbilic ν < sInflection ν := (sInflection_lt_half_iff hν).mp hν1 |>.1
  have hmono := strictMonoOn_lambdaB_Icc_inflection hμw hμo hμg Γ
  refine ⟨hle, fun s hs ↦ ?_, fun a ha b hb hab ↦ ?_⟩
  · have hsU : s ≤ sUmbilic ν := hs.2.trans hs₁
    have hs01 : s ∈ Icc (0 : ℝ) 1 := ⟨hs₀.trans hs.1, hsU.trans hU.2.le⟩
    refine ⟨invState_mem_satTriangle hμw hμo hμg Γ hs01, ?_⟩
    rw [familySpeed_true, (speeds_invState_of_le_sUmbilic hμw hμo hμg Γ hsU).2]
    exact isRightEigenvec_lambdaB_invState hμw hμo hμg Γ s
  · have haU : a ≤ sUmbilic ν := ha.2.trans hs₁
    have hbU : b ≤ sUmbilic ν := hb.2.trans hs₁
    simp only [familySpeed_true,
      (speeds_invState_of_le_sUmbilic hμw hμo hμg Γ haU).2,
      (speeds_invState_of_le_sUmbilic hμw hμo hμg Γ hbU).2]
    exact hmono ⟨hs₀.trans ha.1, haU.trans hUI.le⟩ ⟨hs₀.trans hb.1, hbU.trans hUI.le⟩ hab

/-- For `0 < ν_Γ < 1`, any subsegment `[s₀, s₁] ⊆ [s_U, s_I]` is an invariant slow rarefaction
(`U_umb →^{R_s} M` or `U_umb →^{R_s} M₃` in `thm:transRaref`). -/
theorem isInvariantRarefaction_slow_Icc_inflection {μw μo μg : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg) (Γ : InvariantVertex)
    {s₀ s₁ : ℝ} (hs₀ : sUmbilic (viscRatio μw μo μg Γ) ≤ s₀) (hle : s₀ ≤ s₁)
    (hs₁ : s₁ ≤ sInflection (viscRatio μw μo μg Γ)) :
    IsInvariantRarefaction μw μo μg Γ false s₀ s₁ := by
  set ν := viscRatio μw μo μg Γ
  have hν : 0 < ν := viscRatio_pos hμw hμo hμg Γ
  have hU := sUmbilic_mem_Ioo hν
  have hI := sInflection_mem_Ioo hν
  have hmono := strictMonoOn_lambdaB_Icc_inflection hμw hμo hμg Γ
  refine ⟨hle, fun s hs ↦ ?_, fun a ha b hb hab ↦ ?_⟩
  · have hUs : sUmbilic ν ≤ s := hs₀.trans hs.1
    have hsI : s ≤ sInflection ν := hs.2.trans hs₁
    have hs01 : s ∈ Icc (0 : ℝ) 1 := ⟨hU.1.le.trans hUs, hsI.trans hI.2.le⟩
    refine ⟨invState_mem_satTriangle hμw hμo hμg Γ hs01, ?_⟩
    rw [familySpeed_false, (speeds_invState_of_sUmbilic_le hμw hμo hμg Γ hUs).1]
    exact isRightEigenvec_lambdaB_invState hμw hμo hμg Γ s
  · have hUa : sUmbilic ν ≤ a := hs₀.trans ha.1
    have hUb : sUmbilic ν ≤ b := hs₀.trans hb.1
    have haI : a ≤ sInflection ν := ha.2.trans hs₁
    have hbI : b ≤ sInflection ν := hb.2.trans hs₁
    simp only [familySpeed_false,
      (speeds_invState_of_sUmbilic_le hμw hμo hμg Γ hUa).1,
      (speeds_invState_of_sUmbilic_le hμw hμo hμg Γ hUb).1]
    exact hmono ⟨hU.1.le.trans hUa, haI⟩ ⟨hU.1.le.trans hUb, hbI⟩ hab

end InvariantRarefaction

/-! ### 2. Intermediate Left-Characteristic Shock State `M₃` (`\eqref{eq:TransRareM3A}`) -/

section TransitionalStateM3

/-- Singularity-free parameterization of the intermediate state `s_{M_3}` solving
`(2 s_M - 1) s_{M_3}^2 - 2 s_M s_{M_3} + s_U = 0` (`\eqref{eq:TransRarefaUltimo}`): rationalized as
`s_U / (s_M + √(s_M^2 - 2 s_M s_U + s_U))` so it agrees cleanly with `s_U` at `s_M = 1/2`. -/
def sM3State (ν sM : ℝ) : ℝ :=
  sUmbilic ν / (sM + Real.sqrt (sM ^ 2 - 2 * sM * sUmbilic ν + sUmbilic ν))

lemma sM3State_def :
    sM3State = fun ν sM ↦
      sUmbilic ν / (sM + Real.sqrt (sM ^ 2 - 2 * sM * sUmbilic ν + sUmbilic ν)) :=
  (rfl)

@[simp] lemma sM3State_apply (ν sM : ℝ) :
    sM3State ν sM =
      sUmbilic ν / (sM + Real.sqrt (sM ^ 2 - 2 * sM * sUmbilic ν + sUmbilic ν)) :=
  (rfl)

private lemma sM3_radicand_pos {ν : ℝ} (hν : 0 < ν) (sM : ℝ) :
    0 < sM ^ 2 - 2 * sM * sUmbilic ν + sUmbilic ν := by
  have hU := sUmbilic_mem_Ioo hν
  have heq : sM ^ 2 - 2 * sM * sUmbilic ν + sUmbilic ν =
      (sM - sUmbilic ν) ^ 2 + sUmbilic ν * (1 - sUmbilic ν) := by ring
  rw [heq]
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hU.1 (sub_pos.mpr hU.2))

private lemma sM3_den_pos {ν sM : ℝ} (hν : 0 < ν) (hsM : 0 ≤ sM) :
    0 < sM + Real.sqrt (sM ^ 2 - 2 * sM * sUmbilic ν + sUmbilic ν) := by
  linarith [Real.sqrt_pos.mpr (sM3_radicand_pos hν sM)]

lemma sM3State_half (ν : ℝ) : sM3State ν (1 / 2) = sUmbilic ν := by
  rw [sM3State_apply]
  have hr : (1 / 2 : ℝ) ^ 2 - 2 * (1 / 2) * sUmbilic ν + sUmbilic ν = (1 / 2 : ℝ) ^ 2 := by ring
  rw [hr, Real.sqrt_sq (by norm_num)]
  norm_num

lemma sM3State_pos {ν sM : ℝ} (hν : 0 < ν) (hsM : 0 ≤ sM) : 0 < sM3State ν sM :=
  div_pos (sUmbilic_mem_Ioo hν).1 (sM3_den_pos hν hsM)

lemma sM3State_quad_eq {ν sM : ℝ} (hν : 0 < ν) (hsM : 0 ≤ sM) :
    (2 * sM - 1) * (sM3State ν sM) ^ 2 - 2 * sM * sM3State ν sM + sUmbilic ν = 0 := by
  set sU := sUmbilic ν
  set r := Real.sqrt (sM ^ 2 - 2 * sM * sU + sU)
  have hr_sq : r ^ 2 = sM ^ 2 - 2 * sM * sU + sU :=
    Real.sq_sqrt (sM3_radicand_pos hν sM).le
  have hden : sM + r ≠ 0 := (sM3_den_pos hν hsM).ne'
  rw [sM3State_apply]
  change (2 * sM - 1) * (sU / (sM + r)) ^ 2 - 2 * sM * (sU / (sM + r)) + sU = 0
  have hmul : ((2 * sM - 1) * (sU / (sM + r)) ^ 2 - 2 * sM * (sU / (sM + r)) + sU) *
      (sM + r) ^ 2 = sU * (r ^ 2 - (sM ^ 2 - 2 * sM * sU + sU)) := by
    field_simp [hden]; ring
  rw [hr_sq, sub_self, mul_zero] at hmul
  exact (mul_eq_zero.mp hmul).resolve_right (pow_ne_zero 2 hden)

/-- `s_{M_3}` satisfies `polyB ν s_M (s_{M_3}) = 0` (`\eqref{eq:TransRareM3A}`). -/
lemma polyB_sM3State {ν sM : ℝ} (hν : 0 < ν) (hsM : 0 ≤ sM) :
    polyB ν sM (sM3State ν sM) = 0 := by
  have hq := sM3State_quad_eq hν hsM
  have h1 : ν + 1 ≠ 0 := by linarith
  have hU_eq : (ν + 1) * sUmbilic ν = ν := by
    rw [sUmbilic_apply]; field_simp [h1]; ring
  rw [polyB_apply]
  linear_combination (ν + 1) * hq - hU_eq

/-- Lower bound `s_U ≤ s_{M_3}` (`= s_U` iff `s_M = 1/2`). -/
lemma sUmbilic_le_sM3State {ν sM : ℝ} (hν : 0 < ν) (hsM0 : 0 ≤ sM) (hsM : sM ≤ 1 / 2) :
    sUmbilic ν ≤ sM3State ν sM := by
  have hU := sUmbilic_mem_Ioo hν
  have hden := sM3_den_pos hν hsM0
  have h1_sM : 0 < 1 - sM := by linarith
  have hsq : Real.sqrt (sM ^ 2 - 2 * sM * sUmbilic ν + sUmbilic ν) ^ 2 ≤ (1 - sM) ^ 2 := by
    rw [Real.sq_sqrt (sM3_radicand_pos hν sM).le]
    have hdiff : (1 - sM) ^ 2 - (sM ^ 2 - 2 * sM * sUmbilic ν + sUmbilic ν) =
        (1 - 2 * sM) * (1 - sUmbilic ν) := by ring
    nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - 2 * sM) (sub_pos.mpr hU.2).le]
  have hrt : Real.sqrt (sM ^ 2 - 2 * sM * sUmbilic ν + sUmbilic ν) ≤ 1 - sM :=
    le_of_pow_le_pow_left₀ (by norm_num) h1_sM.le hsq
  rw [sM3State_apply, le_div_iff₀ hden]
  nlinarith [hU.1]

/-- Strict ordering `s_{M_3} < s_M` for `0 < ν < 1` and `s_M ∈ (s_I, 1/2]`. -/
lemma sM3State_lt_sM {ν sM : ℝ} (hν : 0 < ν) (hν1 : ν < 1)
    (hIs : sInflection ν < sM) (hsM : sM ≤ 1 / 2) :
    sM3State ν sM < sM := by
  have hU := sUmbilic_mem_Ioo hν
  have hUI := (sInflection_lt_half_iff hν).mp hν1 |>.1
  have hsM_pos : 0 < sM := hU.1.trans (hUI.trans hIs)
  have hden := sM3_den_pos hν hsM_pos.le
  set sU := sUmbilic ν
  set r := Real.sqrt (sM ^ 2 - 2 * sM * sU + sU)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (sM3_radicand_pos hν sM)
  have hr_sq : r ^ 2 = sM ^ 2 - 2 * sM * sU + sU :=
    Real.sq_sqrt (sM3_radicand_pos hν sM).le
  have hP_neg : inflectionPoly sU sM < 0 :=
    (inflectionPoly_neg_iff hν ⟨hsM_pos.le, hsM.trans (by norm_num)⟩).mpr hIs
  have hlt : sU - sM ^ 2 < sM * r := by
    rcases le_or_gt (sU - sM ^ 2) 0 with hle | hgt
    · exact hle.trans_lt (mul_pos hsM_pos hr_pos)
    · have hsq_lt : (sU - sM ^ 2) ^ 2 < (sM * r) ^ 2 := by
        rw [inflectionPoly_apply] at hP_neg
        rw [mul_pow, hr_sq]
        nlinarith [mul_pos hU.1 (neg_pos.mpr hP_neg)]
      exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq_lt
  rw [sM3State_apply, div_lt_iff₀ hden]
  change sU < sM * (sM + r)
  linarith

/-- Strict upper bound `s_{M_3} < s_I` (`\eqref{eq:TransRarefaUltimo}`, L1028–1036). -/
lemma sM3State_lt_sInflection {ν sM : ℝ} (hν : 0 < ν) (hν1 : ν < 1)
    (hIs : sInflection ν < sM) (hsM : sM ≤ 1 / 2) :
    sM3State ν sM < sInflection ν := by
  have hU := sUmbilic_mem_Ioo hν
  have hUI := (sInflection_lt_half_iff hν).mp hν1 |>.1
  have hsM_pos : 0 < sM := hU.1.trans (hUI.trans hIs)
  have h3_pos : 0 < sM3State ν sM := sM3State_pos hν hsM_pos.le
  have h3_lt_M : sM3State ν sM < sM := sM3State_lt_sM hν hν1 hIs hsM
  have h3_lt_1 : sM3State ν sM < 1 := h3_lt_M.trans_le (hsM.trans (by norm_num))
  have hq := sM3State_quad_eq hν hsM_pos.le
  have hP_eq : inflectionPoly (sUmbilic ν) (sM3State ν sM) =
      2 * sM3State ν sM * (1 - sM3State ν sM) * (sM - sM3State ν sM) := by
    rw [inflectionPoly_apply]; linear_combination hq
  have hP_pos : 0 < inflectionPoly (sUmbilic ν) (sM3State ν sM) := by
    rw [hP_eq]
    exact mul_pos (mul_pos (by linarith) (sub_pos.mpr h3_lt_1)) (sub_pos.mpr h3_lt_M)
  exact (inflectionPoly_pos_iff hν ⟨h3_pos.le, h3_lt_1.le⟩).mp hP_pos

/-- Fast transverse compatibility `polyA ν s_M s_{M_3} > 0`, giving `σ(M_3; M) < λ_f(M)`. -/
lemma polyA_sM3State_pos {ν sM : ℝ} (hν : 0 < ν) (hν1 : ν < 1)
    (hIs : sInflection ν < sM) (hsM : sM ≤ 1 / 2) :
    0 < polyA ν sM (sM3State ν sM) := by
  have hU := sUmbilic_mem_Ioo hν
  have hUI := (sInflection_lt_half_iff hν).mp hν1 |>.1
  have hsM_pos : 0 < sM := hU.1.trans (hUI.trans hIs)
  set s3 := sM3State ν sM
  have hs3_pos : 0 < s3 := sM3State_pos hν hsM_pos.le
  have hs3_lt_M : s3 < sM := sM3State_lt_sM hν hν1 hIs hsM
  have hs3_lt_half : s3 < 1 / 2 :=
    (sM3State_lt_sInflection hν hν1 hIs hsM).trans ((sInflection_lt_half_iff hν).mp hν1).2
  have h1 : 0 < 1 + ν := by linarith
  have hq := sM3State_quad_eq hν hsM_pos.le
  have hfac : polyA ν sM s3 =
      (1 + ν) * s3 * (2 * sM ^ 2 * (1 - s3) * (1 - 2 * s3) + s3 * (sM - s3)) := by
    have hU_eq : (1 + ν) * sUmbilic ν = ν := by
      rw [sUmbilic_apply]; field_simp [h1.ne']
    rw [polyA_apply]
    linear_combination (1 + ν) * (sM - (2 * sM + 1) * s3) * hq -
      (sM - (2 * sM + 1) * s3) * hU_eq
  rw [hfac]
  have ht1 : 0 < 2 * sM ^ 2 * (1 - s3) * (1 - 2 * s3) :=
    mul_pos (mul_pos (mul_pos two_pos (sq_pos_of_pos hsM_pos)) (by linarith)) (by linarith)
  have ht2 : 0 < s3 * (sM - s3) := mul_pos hs3_pos (sub_pos.mpr hs3_lt_M)
  exact mul_pos (mul_pos h1 hs3_pos) (add_pos ht1 ht2)

/-- Existence of the left-characteristic `s`-shock `M_3 →^{'S_s} M` and viscous profile when
`0 < ν_Γ < 1` and `s_M ∈ (s_I, 1/2]`. -/
theorem leftCharSShock_sM3State {μw μo μg : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg) (Γ : InvariantVertex)
    (hν1 : viscRatio μw μo μg Γ < 1)
    {sM : ℝ} (hIs : sInflection (viscRatio μw μo μg Γ) < sM) (hsM : sM ≤ 1 / 2) :
    let ν := viscRatio μw μo μg Γ
    let s3 := sM3State ν sM
    IsLeftCharSShock μw μo μg (invShockSpeed ν s3 sM)
        (invState μw μo μg Γ s3) (invState μw μo μg Γ sM) ∧
      ∃ γ : ℝ → Fin 2 → ℝ, IsRescaledViscousProfile (coreyFlux μw μo μg) (fun _ ↦ 1)
        (invShockSpeed ν s3 sM) (invState μw μo μg Γ s3) (invState μw μo μg Γ sM) γ := by
  set ν := viscRatio μw μo μg Γ
  have hν : 0 < ν := viscRatio_pos hμw hμo hμg Γ
  have hU := sUmbilic_mem_Ioo hν
  have hUI := (sInflection_lt_half_iff hν).mp hν1 |>.1
  have hsM_pos : 0 < sM := hU.1.trans (hUI.trans hIs)
  set s3 := sM3State ν sM
  have hs3_ge_U : sUmbilic ν ≤ s3 := sUmbilic_le_sM3State hν hsM_pos.le hsM
  have hs3_pos : 0 < s3 := hU.1.trans_le hs3_ge_U
  have hs3_lt_M : s3 < sM := sM3State_lt_sM hν hν1 hIs hsM
  have hsM1 : sM ≤ 1 := hsM.trans (by norm_num)
  have hD3 := reducedDenom_pos hν s3
  have hDM := reducedDenom_pos hν sM
  have hσ_pos : 0 < invShockSpeed ν s3 sM := invShockSpeed_pos hν hs3_pos.le hs3_lt_M hsM1
  have hsig_eq : invShockSpeed ν s3 sM = lambdaB μw μo μg Γ s3 := by
    have heq := invShockSpeed_sub_lambdaB_eq hμw hμo hμg Γ s3 sM
    dsimp only at heq
    rw [polyB_sM3State hν hsM_pos.le, mul_zero] at heq
    have h0 := (mul_eq_zero.mp heq).resolve_right hDM.ne'
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right (pow_ne_zero 2 hD3.ne'))
  obtain ⟨hlamB_M, γ, _, _, hprof⟩ := isRescaledViscousProfile_id_of_rh_le_lambdaB hμw hμo hμg Γ
    hs3_pos.le hs3_lt_M hsM1 hσ_pos (satisfiesRankineHugoniot_reducedFlux_invShockSpeed hν s3 sM)
    hsig_eq.le
  have hpolyA := polyA_sM3State_pos hν hν1 hIs hsM
  have hlamA_M : invShockSpeed ν s3 sM < lambdaA μw μo μg Γ sM := by
    have heq := lambdaA_right_sub_invShockSpeed_eq hμw hμo hμg Γ s3 sM
    dsimp only at heq
    have hmul : 0 < (lambdaA μw μo μg Γ sM - invShockSpeed ν s3 sM) *
        reducedDenom ν s3 * reducedDenom ν sM := by linarith
    have hsub : 0 < lambdaA μw μo μg Γ sM - invShockSpeed ν s3 sM :=
      pos_of_mul_pos_left (pos_of_mul_pos_left hmul hDM.le) hD3.le
    linarith
  have hsp3 := speeds_invState_of_sUmbilic_le hμw hμo hμg Γ hs3_ge_U
  have hspM := speeds_invState_of_sUmbilic_le hμw hμo hμg Γ (hUI.le.trans hIs.le)
  refine ⟨?_, γ, hprof⟩
  rw [isLeftCharSShock_iff]
  exact ⟨satisfiesRankineHugoniot_invState_invShockSpeed hμw hμo hμg Γ s3 sM,
    by rw [hspM.1]; exact hlamB_M, by rw [hsp3.1, hsig_eq], by rw [hspM.2]; exact hlamA_M⟩

end TransitionalStateM3

/-! ### 3. Transitional Rarefaction Wave Theorem (`thm:transRaref`) -/

section TransitionalRarefactionTheorem

/-- **Theorem (`thm:transRaref`)**: for `0 < ν_Γ < 1`, `s_U ∈ [0, s_U]`, and `s_M ∈ (s_U, 1/2]`,
there is a transitional rarefaction wave joining `invState Γ s_U` to `invState Γ s_M` with
transition at `umbilicPoint`:
* **(a)** if `s_M ∈ (s_U, s_I]`, the sequence `U →^{R_f} U_umb →^{R_s} M` consists of two compatible
  invariant rarefactions meeting at `U_umb`;
* **(b)** if `s_M ∈ (s_I, 1/2]`, there exists `s_{M_3} ∈ [s_U, s_I)` giving the compatible sequence
  `U →^{R_f} U_umb →^{R_s} M_3 →^{'S_s} M` with a monotone viscous profile on `M_3 →^{'S_s} M`. -/
theorem thm_transRaref {μw μo μg : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg) (Γ : InvariantVertex)
    (hν1 : viscRatio μw μo μg Γ < 1)
    {sU sM : ℝ} (hsU : sU ∈ Icc (0 : ℝ) (sUmbilic (viscRatio μw μo μg Γ)))
    (hsM : sM ∈ Ioc (sUmbilic (viscRatio μw μo μg Γ)) sB0) :
    let ν := viscRatio μw μo μg Γ
    let sUm := sUmbilic ν
    let M := invState μw μo μg Γ sM
    let Umb := invState μw μo μg Γ sUm
    IsInvariantRarefaction μw μo μg Γ true sU sUm ∧
      IsSpeedCompatible (fastSpeed μw μo μg Umb) (slowSpeed μw μo μg Umb) ∧
      (sM ≤ sInflection ν → IsInvariantRarefaction μw μo μg Γ false sUm sM) ∧
      (sInflection ν < sM →
        let s3 := sM3State ν sM
        let M3 := invState μw μo μg Γ s3
        s3 ∈ Ico sUm (sInflection ν) ∧
          IsInvariantRarefaction μw μo μg Γ false sUm s3 ∧
          IsSpeedCompatible (slowSpeed μw μo μg M3) (invShockSpeed ν s3 sM) ∧
          IsLeftCharSShock μw μo μg (invShockSpeed ν s3 sM) M3 M ∧
          ∃ γ : ℝ → Fin 2 → ℝ, IsRescaledViscousProfile (coreyFlux μw μo μg) (fun _ ↦ 1)
            (invShockSpeed ν s3 sM) M3 M γ) := by
  set ν := viscRatio μw μo μg Γ
  have hν : 0 < ν := viscRatio_pos hμw hμo hμg Γ
  have hsum : (μw + μo + μg) ≠ 0 := by linarith
  have hU_eq : invState μw μo μg Γ (sUmbilic ν) = umbilicPoint μw μo μg :=
    invState_sUmbilic hμw hμo hμg Γ
  have hcompat_U : IsSpeedCompatible (fastSpeed μw μo μg (invState μw μo μg Γ (sUmbilic ν)))
      (slowSpeed μw μo μg (invState μw μo μg Γ (sUmbilic ν))) := by
    rw [isSpeedCompatible_iff, hU_eq, fastSpeed_umbilicPoint hμw.ne' hμo.ne' hμg.ne' hsum,
      slowSpeed_umbilicPoint hμw.ne' hμo.ne' hμg.ne' hsum]
  refine ⟨isInvariantRarefaction_fast_le_sUmbilic hμw hμo hμg Γ hν1 hsU.1 hsU.2 le_rfl,
    hcompat_U,
    fun hle ↦ isInvariantRarefaction_slow_Icc_inflection hμw hμo hμg Γ le_rfl hsM.1.le hle,
    fun hgt ↦ ?_⟩
  rw [sB0_eq] at hsM
  have hsM_pos : 0 < sM := (sUmbilic_mem_Ioo hν).1.trans hsM.1
  have hs3_ge := sUmbilic_le_sM3State hν hsM_pos.le hsM.2
  have hs3_lt := sM3State_lt_sInflection hν hν1 hgt hsM.2
  have hchar := leftCharSShock_sM3State hμw hμo hμg Γ hν1 hgt hsM.2
  have hcompat_M3 : IsSpeedCompatible (slowSpeed μw μo μg (invState μw μo μg Γ (sM3State ν sM)))
      (invShockSpeed ν (sM3State ν sM) sM) := by
    have hchar1 := isLeftCharSShock_iff.mp hchar.1
    rw [isSpeedCompatible_iff, hchar1.2.2.1]
  exact ⟨⟨hs3_ge, hs3_lt⟩,
    isInvariantRarefaction_slow_Icc_inflection hμw hμo hμg Γ le_rfl hs3_ge hs3_lt.le,
    hcompat_M3, hchar⟩

end TransitionalRarefactionTheorem

end Papers.arxiv_2412_04439
