module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianlong Yu, "On the log-hyperconvexity
   index of pseudoconvex Hölder domains in C^n", arXiv:2402.05047,
   https://arxiv.org/abs/2402.05047. Original paper copyright (c) 2025 Tianlong Yu, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (Section 5 of CC BY 4.0, see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author or copyright holders is implied. See
   Papers/arxiv_2402_05047/README.md. -/

public import Papers.arxiv_2402_05047.AnnularPatching

/-!
# Local Parameterized Plurisubharmonic Patching and Double-Logarithmic Profiles

This module formalizes the first (local) patching sequence construction, uniform exponent
equalization, and double-logarithmic boundary-distance comparability from Section 2
(`\label{eq:2.6}`, `\label{eq:2.11}`–`\label{eq:2.24}`) of Tianlong Yu,
*On the log-hyperconvexity index of pseudoconvex Hölder domains in $\mathbb{C}^n$*
(`arXiv:2402.05047`):

1. **Local sequence and transition dominance**: defines `localPatchTerm` and
   `localPatchSeq`, establishing uniform transition dominance `v_{m+1}(z) <
   v_m(z)` along `d_0(z) = t'_m` (`\label{eq:2.11}`–`\label{eq:2.17}`).
2. **Parameterized local patching**: proves `exists_localFamilyPatch`, yielding a family `v_t`
   (`0 ≤ t ≤ T / 2`) of continuous plurisubharmonic functions satisfying two-sided bounds
   $-C / (-\log d_t(z))^{\tau'} \le v_t(z) \le -1 / (-\log d_t(z))^{\tau'}$.
3. **Exponent equalization and double-log profiles**: proves `localLogLogProfile_bounds` and
`log_neg_log_comparable_of_shift_bounds`.

## Main declarations

* `Papers.arxiv_2402_05047.localPatchTerm`, `Papers.arxiv_2402_05047.localPatchTerm_def`,
  `Papers.arxiv_2402_05047.localPatchSeq`, `Papers.arxiv_2402_05047.localPatchSeq_def`,
  `Papers.arxiv_2402_05047.localPatchSeq_zero`, `Papers.arxiv_2402_05047.localPatchSeq_succ`:
  local affine-rescaled logarithmic patching terms and super-exponential threshold sequence.
* `Papers.arxiv_2402_05047.exists_localFamilyPatch`: parameterized local plurisubharmonic
  patching with uniform constants independent of the shift parameter $t$.
* `Papers.arxiv_2402_05047.localLogLogProfile_bounds`,
  `Papers.arxiv_2402_05047.log_neg_log_comparable_of_shift_bounds`:
  fractional-power exponent equalization, logarithmic profile $-\log(-w)$, and double-logarithmic
  distance comparability.

## Source correspondence

* `log-hyper.tex` (`arXiv:2402.05047`), Section 2:
  - lines 98–173 (`\label{eq:2.6}`, `\label{eq:2.11}`–`\label{eq:2.22}`):
    `localPatchTerm`, `localPatchSeq`, `exists_localFamilyPatch`.
  - lines 175–196 (`\label{eq:2.23}`–`\label{eq:2.26}`):
    `localLogLogProfile_bounds`, `log_neg_log_comparable_of_shift_bounds`.

## Formalization Notes

None.
-/

public section

open Complex Filter Metric Set
open scoped Topology

namespace Papers.arxiv_2402_05047

section LocalPatching

private lemma one_fourth_le_exp_neg_one : (1 / 4 : ℝ) ≤ Real.exp (-1) := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by
    linarith [Real.add_one_le_exp (-1 / 2)]
  have hmul : (1 / 2 : ℝ) * (1 / 2) ≤ Real.exp (-1 / 2) * Real.exp (-1 / 2) :=
    mul_le_mul h1 h1 (by norm_num) (Real.exp_pos _).le
  rw [← Real.exp_add] at hmul
  norm_num at hmul ⊢
  exact hmul

private lemma exp_neg_one_le_one_half : Real.exp (-1) ≤ 1 / 2 := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have hinv := inv_anti₀ two_pos h2
  rwa [Real.exp_neg, one_div]

private lemma exp_one_le_four : Real.exp 1 ≤ 4 := by
  have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 4) one_fourth_le_exp_neg_one
  rw [Real.exp_neg, inv_inv] at hinv
  norm_num at hinv
  exact hinv

private lemma isPlurisubharmonicOn_sub_div_pos {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {φ : V → ℝ} {U : Set V} (hu : IsPlurisubharmonicOn (fun z ↦ (φ z : EReal)) U)
    (c : ℝ) {D : ℝ} (hD : 0 < D) :
    IsPlurisubharmonicOn (fun z ↦ (((φ z - c) / D : ℝ) : EReal)) U :=
  ((hu.const_mul (inv_nonneg.2 hD.le)).add (isPlurisubharmonicOn_coe_const (-c / D) U)).congr
    fun z _ ↦ by
      dsimp only [Pi.add_apply]
      rw [← EReal.coe_mul, ← EReal.coe_add]
      congr 1
      ring

/-- Individual affine-rescaled logarithmic local patching term
`(-Real.log dVal - (1 + ε₀) * (-Real.log C)) / (a * (-Real.log C))`. -/
noncomputable def localPatchTerm (ε₀ a C dVal : ℝ) : ℝ :=
  (-Real.log dVal - (1 + ε₀) * (-Real.log C)) / (a * (-Real.log C))

/-- Explicit unfolding of `localPatchTerm`. -/
theorem localPatchTerm_def (ε₀ a C dVal : ℝ) :
    localPatchTerm ε₀ a C dVal =
      (-Real.log dVal - (1 + ε₀) * (-Real.log C)) / (a * (-Real.log C)) := by
  rw [localPatchTerm]

/-- Super-exponential threshold sequence `t₀ ^ ((2 * γ) ^ m)` used in local Hölder patching. -/
noncomputable def localPatchSeq (γ t₀ : ℝ) (m : ℕ) : ℝ :=
  t₀ ^ ((2 * γ) ^ m)

/-- Explicit unfolding of `localPatchSeq`. -/
theorem localPatchSeq_def (γ t₀ : ℝ) (m : ℕ) :
    localPatchSeq γ t₀ m = t₀ ^ ((2 * γ) ^ m) := by
  rw [localPatchSeq]

@[simp, grind =]
theorem localPatchSeq_zero (γ t₀ : ℝ) :
    localPatchSeq γ t₀ 0 = t₀ := by
  simp [localPatchSeq]

/-- Step relation `localPatchSeq γ t₀ (m + 1) = (localPatchSeq γ t₀ m) ^ (2 * γ)` for `0 ≤ t₀`. -/
theorem localPatchSeq_succ (γ : ℝ) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (m : ℕ) :
    localPatchSeq γ t₀ (m + 1) = (localPatchSeq γ t₀ m) ^ (2 * γ) := by
  rw [localPatchSeq_def, localPatchSeq_def, ← Real.rpow_mul ht₀, pow_succ]

private lemma localPatchSeq_pos {γ t₀ : ℝ} (ht₀ : 0 < t₀) (m : ℕ) :
    0 < localPatchSeq γ t₀ m :=
  Real.rpow_pos_of_pos ht₀ _

private lemma localPatchSeq_le_self {γ t₀ : ℝ} (hγ : 1 < γ) (ht₀_pos : 0 < t₀)
    (ht₀_lt : t₀ < 1) (m : ℕ) :
    localPatchSeq γ t₀ m ≤ t₀ := by
  have h1 : (1 : ℝ) ≤ (2 * γ) ^ m := one_le_pow₀ (by linarith)
  simpa [localPatchSeq_def] using Real.rpow_le_rpow_of_exponent_ge ht₀_pos ht₀_lt.le h1

private lemma strictAnti_localPatchSeq {γ t₀ : ℝ} (hγ : 1 < γ) (ht₀_pos : 0 < t₀)
    (ht₀_lt : t₀ < 1) :
    StrictAnti (localPatchSeq γ t₀) := by
  refine strictAnti_nat_of_succ_lt fun m ↦ ?_
  rw [localPatchSeq_def, localPatchSeq_def]
  have hlt_pow : (2 * γ) ^ m < (2 * γ) ^ (m + 1) :=
    (pow_lt_pow_iff_right₀ (by linarith : 1 < 2 * γ)).2 (Nat.lt_succ_self m)
  exact Real.rpow_lt_rpow_of_exponent_gt ht₀_pos ht₀_lt hlt_pow

private lemma tendsto_localPatchSeq_atTop {γ t₀ : ℝ} (hγ : 1 < γ) (ht₀_pos : 0 < t₀)
    (ht₀_lt : t₀ < 1) :
    Tendsto (localPatchSeq γ t₀) atTop (𝓝 0) := by
  refine squeeze_zero (fun m ↦ (localPatchSeq_pos ht₀_pos m).le) (fun m ↦ ?_)
    (tendsto_pow_atTop_nhds_zero_of_lt_one ht₀_pos.le ht₀_lt)
  have hm_le : (m : ℝ) ≤ (2 * γ) ^ m := by
    have h2 : (2 : ℝ) ^ m ≤ (2 * γ) ^ m :=
      pow_le_pow_left₀ zero_le_two (by linarith) m
    have hnat : (m : ℝ) ≤ (2 : ℝ) ^ m := by
      exact_mod_cast (Nat.lt_two_pow_self (n := m)).le
    exact hnat.trans h2
  simpa [localPatchSeq_def] using Real.rpow_le_rpow_of_exponent_ge ht₀_pos ht₀_lt.le hm_le

private lemma eight_log_two_le_neg_log_of_le_inv_256 {t₀ : ℝ} (ht₀_pos : 0 < t₀)
    (ht₀_le : t₀ ≤ 1 / 256) :
    8 * Real.log 2 ≤ -Real.log t₀ := by
  have hlog : Real.log t₀ ≤ Real.log (1 / 256) := Real.log_le_log ht₀_pos ht₀_le
  have h256 : (1 / 256 : ℝ) = ((2 : ℝ) ^ (8 : ℕ))⁻¹ := by norm_num
  rw [h256, Real.log_inv, Real.log_pow] at hlog
  push_cast at hlog
  linarith

private lemma localPatchTerm_transition_lt {γ t₀ C_m C_succ d_m d_succ : ℝ} (hγ : 1 < γ)
    (ht₀_pos : 0 < t₀) (ht₀_le : t₀ ≤ 1 / 256) (m : ℕ)
    (hCm : C_m ∈ Icc ((localPatchSeq γ t₀ (m + 1)) ^ γ) (localPatchSeq γ t₀ (m + 1)))
    (hCs : C_succ ∈ Icc ((localPatchSeq γ t₀ (m + 2)) ^ γ) (localPatchSeq γ t₀ (m + 2)))
    (hdm_pos : 0 < d_m) (hdm : d_m ≤ 2 * localPatchSeq γ t₀ (m + 1))
    (hds : localPatchSeq γ t₀ (m + 1) + C_succ ≤ d_succ) :
    localPatchTerm (1 / (8 * γ)) (((16 * γ - 8) / (16 * γ - 13)) ^ (m + 1)) C_succ d_succ <
      localPatchTerm (1 / (8 * γ)) (((16 * γ - 8) / (16 * γ - 13)) ^ m) C_m d_m := by
  let ε₀ : ℝ := 1 / (8 * γ)
  let lam : ℝ := (16 * γ - 8) / (16 * γ - 13)
  have ht₀_lt_one : t₀ < 1 := ht₀_le.trans_lt (by norm_num)
  let t_m := localPatchSeq γ t₀ (m + 1)
  let t_s := localPatchSeq γ t₀ (m + 2)
  have htm_pos : 0 < t_m := localPatchSeq_pos ht₀_pos (m + 1)
  have hts_pos : 0 < t_s := localPatchSeq_pos ht₀_pos (m + 2)
  have htm_le_t₀ : t_m ≤ t₀ := localPatchSeq_le_self hγ ht₀_pos ht₀_lt_one (m + 1)
  have hts_le_t₀ : t_s ≤ t₀ := localPatchSeq_le_self hγ ht₀_pos ht₀_lt_one (m + 2)
  have hsum_exp : t_s + t_m < Real.exp (-1) := by linarith [one_fourth_le_exp_neg_one]
  have hCs_pos : 0 < C_succ := (Real.rpow_pos_of_pos hts_pos γ).trans_le hCs.1
  have hCm_pos : 0 < C_m := (Real.rpow_pos_of_pos htm_pos γ).trans_le hCm.1
  have hCs_lt1 : C_succ < 1 := hCs.2.trans_lt (hts_le_t₀.trans_lt ht₀_lt_one)
  have hCm_lt1 : C_m < 1 := hCm.2.trans_lt (htm_le_t₀.trans_lt ht₀_lt_one)
  have hlam_pos : 0 < lam := div_pos (by linarith) (by linarith)
  have hε₀_pos : 0 < ε₀ := div_pos one_pos (by linarith)
  have hlog_Cs_neg : Real.log C_succ < 0 := Real.log_neg hCs_pos hCs_lt1
  have hlog_ts_neg : Real.log t_s < 0 := Real.log_neg hts_pos (hts_le_t₀.trans_lt ht₀_lt_one)
  have hlog_tm_neg : Real.log t_m < 0 := Real.log_neg htm_pos (htm_le_t₀.trans_lt ht₀_lt_one)
  have hv_succ_le1 : localPatchTerm ε₀ (lam ^ (m + 1)) C_succ d_succ ≤
      -1 / lam ^ (m + 1) + Real.log (t_m + C_succ) / (lam ^ (m + 1) * Real.log C_succ) := by
    have hlog_le : -Real.log d_succ ≤ -Real.log (t_m + C_succ) :=
      neg_le_neg (Real.log_le_log (by linarith) hds)
    have ha_pos : 0 < lam ^ (m + 1) := pow_pos hlam_pos (m + 1)
    have hden_pos : 0 < lam ^ (m + 1) * (-Real.log C_succ) :=
      mul_pos ha_pos (neg_pos.2 hlog_Cs_neg)
    rw [localPatchTerm_def]
    have hnum_le : -Real.log d_succ - (1 + ε₀) * (-Real.log C_succ) ≤
        -Real.log (t_m + C_succ) - (-Real.log C_succ) := by
      nlinarith [neg_pos.2 hlog_Cs_neg]
    calc
      (-Real.log d_succ - (1 + ε₀) * (-Real.log C_succ)) / (lam ^ (m + 1) * (-Real.log C_succ))
        ≤ (-Real.log (t_m + C_succ) - (-Real.log C_succ)) /
            (lam ^ (m + 1) * (-Real.log C_succ)) := div_le_div_of_nonneg_right hnum_le hden_pos.le
      _ = -1 / lam ^ (m + 1) + Real.log (t_m + C_succ) / (lam ^ (m + 1) * Real.log C_succ) := by
          field_simp [ha_pos.ne', hlog_Cs_neg.ne]
          ring
  have hmono_step : Real.log (t_m + C_succ) / Real.log C_succ ≤
      Real.log (t_m + t_s) / Real.log t_s := by
    simpa [add_comm t_m] using log_add_div_log_le_of_le htm_pos hCs_pos hCs.2 hsum_exp
  have hts_eq : t_s = t_m ^ (2 * γ) := localPatchSeq_succ γ ht₀_pos.le (m + 1)
  have hratio_succ : Real.log (t_m + t_s) / Real.log t_s ≤ 1 / (2 * γ) := by
    have hlt_log : Real.log t_m < Real.log (t_m + t_s) :=
      Real.log_lt_log htm_pos (by linarith)
    have hdiv_le : Real.log (t_m + t_s) / Real.log t_s ≤ Real.log t_m / Real.log t_s :=
      (div_le_div_right_of_neg hlog_ts_neg).2 hlt_log.le
    have hlog_ts_eq : Real.log t_s = 2 * γ * Real.log t_m := by
      rw [hts_eq, Real.log_rpow htm_pos]
    have hexact : Real.log t_m / Real.log t_s = 1 / (2 * γ) := by
      rw [hlog_ts_eq]
      field_simp [hlog_tm_neg.ne, (by linarith : (2 * γ : ℝ) ≠ 0)]
    exact hdiv_le.trans_eq hexact
  have hv_succ_bound : localPatchTerm ε₀ (lam ^ (m + 1)) C_succ d_succ ≤
      -(1 - 13 / (16 * γ)) / lam ^ m := by
    have ha_pos : 0 < lam ^ (m + 1) := pow_pos hlam_pos (m + 1)
    have hcomb : Real.log (t_m + C_succ) / (lam ^ (m + 1) * Real.log C_succ) ≤
        (1 / (2 * γ)) / lam ^ (m + 1) := by
      rw [div_mul_eq_div_div, div_right_comm]
      exact div_le_div_of_nonneg_right (hmono_step.trans hratio_succ) ha_pos.le
    have hstep : -1 / lam ^ (m + 1) + (1 / (2 * γ)) / lam ^ (m + 1) =
        -(1 - 13 / (16 * γ)) / lam ^ m := by
      rw [pow_succ']
      dsimp only [lam]
      field_simp [(pow_pos hlam_pos m).ne', (by linarith : (2 * γ : ℝ) ≠ 0),
        (by linarith : (16 * γ : ℝ) ≠ 0), (by linarith : 16 * γ - 8 ≠ 0),
        (by linarith : 16 * γ - 13 ≠ 0)]
      ring
    linarith [hv_succ_le1, hcomb, hstep]
  have hv_m_bound : -(1 - 13 / (16 * γ)) / lam ^ m <
      localPatchTerm ε₀ (lam ^ m) C_m d_m := by
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have ht₀_log : 8 * Real.log 2 ≤ -Real.log t₀ :=
      eight_log_two_le_neg_log_of_le_inv_256 ht₀_pos ht₀_le
    have hpow_gt : 2 < (2 * γ) ^ (m + 1) := by
      calc
        (2 : ℝ) < 2 * γ := by linarith
        _ = (2 * γ) ^ 1 := (pow_one _).symm
        _ ≤ (2 * γ) ^ (m + 1) := pow_le_pow_right₀ (by linarith) (Nat.succ_pos m)
    have htm_log_gt : 16 * Real.log 2 < -Real.log t_m := by
      have hlog_eq : -Real.log t_m = (2 * γ) ^ (m + 1) * (-Real.log t₀) := by
        dsimp [t_m]
        rw [localPatchSeq_def, Real.log_rpow ht₀_pos]
        ring
      rw [hlog_eq]
      nlinarith
    have h2tm_log : -Real.log (2 * t_m) = -Real.log t_m - Real.log 2 := by
      rw [Real.log_mul two_pos.ne' htm_pos.ne']
      ring
    have hdm_log_ge : -Real.log (2 * t_m) ≤ -Real.log d_m :=
      neg_le_neg (Real.log_le_log hdm_pos hdm)
    have hCm_log_pos : 0 < -Real.log C_m := neg_pos.2 (Real.log_neg hCm_pos hCm_lt1)
    have hCm_log_le : -Real.log C_m ≤ γ * (-Real.log t_m) := by
      have hle := neg_le_neg (Real.log_le_log (Real.rpow_pos_of_pos htm_pos γ) hCm.1)
      rwa [Real.log_rpow htm_pos, ← mul_neg] at hle
    have h2tm_log_gt : (15 / 16) * (-Real.log t_m) < -Real.log d_m := by
      linarith [h2tm_log, htm_log_gt, hdm_log_ge]
    have hquot_gt : 15 / (16 * γ) < (-Real.log d_m) / (-Real.log C_m) := by
      have hden_pos : 0 < γ * (-Real.log t_m) := mul_pos (by linarith) (neg_pos.2 hlog_tm_neg)
      calc
        15 / (16 * γ) = ((15 / 16) * (-Real.log t_m)) / (γ * (-Real.log t_m)) := by
          rw [mul_div_mul_right _ _ (neg_pos.2 hlog_tm_neg).ne']
          ring
        _ < (-Real.log d_m) / (γ * (-Real.log t_m)) :=
          div_lt_div_of_pos_right h2tm_log_gt hden_pos
        _ ≤ (-Real.log d_m) / (-Real.log C_m) :=
          div_le_div_of_nonneg_left (by linarith [neg_pos.2 hlog_tm_neg]) hCm_log_pos hCm_log_le
    have ha_pos : 0 < lam ^ m := pow_pos hlam_pos m
    have hterm_eq : localPatchTerm ε₀ (lam ^ m) C_m d_m =
        ((-Real.log d_m) / (-Real.log C_m) - (1 + ε₀)) / lam ^ m := by
      rw [localPatchTerm_def, mul_comm (lam ^ m) (-Real.log C_m), ← div_div, sub_div,
        mul_div_cancel_right₀ (1 + ε₀) hCm_log_pos.ne']
    rw [hterm_eq]
    refine div_lt_div_of_pos_right ?_ ha_pos
    dsimp only [ε₀]
    have hsub : 15 / (16 * γ) - (1 + 1 / (8 * γ)) = -(1 - 13 / (16 * γ)) := by
      field_simp [(by linarith : γ ≠ 0)]
      ring
    linarith [hquot_gt, hsub]
  exact hv_succ_bound.trans_lt hv_m_bound

/-- **Parameterized local plurisubharmonic sequence patching.** Let `W ⊆ V` be open, `1 < γ`, and
`0 < T`, and let `d : ℝ → V → ℝ` be a family of positive continuous functions on `W` (`0 ≤ t ≤ T`)
such that `z ↦ -Real.log (d t z)` is plurisubharmonic on `W`, `d t z ≤ Real.exp (-1)` on `W` for
`0 ≤ t ≤ T / 2`, and every shift `s ∈ (0, T / 2)` admits `C ∈ [s ^ γ, s]` with
`d t z + C ≤ d (t + s) z ≤ d t z + s` on `W`. Then there exist `τ' > 0`, `C > 1` (independent of
`t`), and `v : ℝ → V → ℝ` such that for every `t ∈ [0, T / 2]`, `v t` is continuous and
plurisubharmonic on `W` with
`-C / (-Real.log (d t z)) ^ τ' ≤ v t z ≤ -1 / (-Real.log (d t z)) ^ τ'`. -/
theorem exists_localFamilyPatch {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {W : Set V} (hW : IsOpen W) {γ T : ℝ} (hγ : 1 < γ) (hT : 0 < T)
    {d : ℝ → V → ℝ}
    (hd_cont : ∀ t ∈ Icc 0 T, ContinuousOn (d t) W)
    (hd_pos : ∀ t ∈ Icc 0 T, ∀ z ∈ W, 0 < d t z)
    (hd_psh : ∀ t ∈ Icc 0 T, IsPlurisubharmonicOn (fun z ↦ ((-Real.log (d t z) : ℝ) : EReal)) W)
    (hd_le : ∀ t ∈ Icc 0 (T / 2), ∀ z ∈ W, d t z ≤ Real.exp (-1))
    (hshift : ∀ t ∈ Icc 0 (T / 2), ∀ s ∈ Ioo 0 (T / 2),
      ∃ C ∈ Icc (s ^ γ) s, ∀ z ∈ W, d t z + C ≤ d (t + s) z ∧ d (t + s) z ≤ d t z + s) :
    ∃ τ' : ℝ, 0 < τ' ∧ ∃ C : ℝ, 1 < C ∧ ∃ v : ℝ → V → ℝ,
      ∀ t ∈ Icc 0 (T / 2), ContinuousOn (v t) W ∧
        IsPlurisubharmonicOn (fun z ↦ (v t z : EReal)) W ∧
        ∀ z ∈ W, -C / (-Real.log (d t z)) ^ τ' ≤ v t z ∧
          v t z ≤ -1 / (-Real.log (d t z)) ^ τ' := by
  classical
  let t₀ : ℝ := min (T / 4) (1 / 256)
  have ht₀_pos : 0 < t₀ := lt_min (by linarith) (by norm_num)
  have ht₀_le_256 : t₀ ≤ 1 / 256 := min_le_right _ _
  have ht₀_le_T4 : t₀ ≤ T / 4 := min_le_left _ _
  have ht₀_lt_one : t₀ < 1 := ht₀_le_256.trans_lt (by norm_num)
  let ε₀ : ℝ := 1 / (8 * γ)
  have hε₀_pos : 0 < ε₀ := div_pos one_pos (by linarith)
  let lam : ℝ := (16 * γ - 8) / (16 * γ - 13)
  have hlam_gt1 : 1 < lam := (one_lt_div (by linarith)).2 (by linarith)
  have hlam_pos : 0 < lam := zero_lt_one.trans hlam_gt1
  have h2γ_gt1 : 1 < 2 * γ := by linarith
  let τ' : ℝ := Real.log lam / Real.log (2 * γ)
  have hτ'_pos : 0 < τ' := div_pos (Real.log_pos hlam_gt1) (Real.log_pos h2γ_gt1)
  have h2γ_rpow : (2 * γ) ^ τ' = lam := by
    rw [Real.rpow_def_of_pos (zero_lt_one.trans h2γ_gt1), mul_comm,
      div_mul_cancel₀ _ (Real.log_pos h2γ_gt1).ne', Real.exp_log hlam_pos]
  have hpow_rpow : ∀ m : ℕ, ((2 * γ) ^ m) ^ τ' = lam ^ m := fun m ↦ by
    rw [← Real.rpow_natCast (2 * γ) m]
    have h2γ_nn : 0 ≤ (2 * γ : ℝ) := (zero_lt_one.trans h2γ_gt1).le
    rw [← Real.rpow_mul h2γ_nn, mul_comm (m : ℝ) τ', Real.rpow_mul h2γ_nn, h2γ_rpow,
      Real.rpow_natCast]
  let L₀ : ℝ := -Real.log t₀
  have hL₀_gt1 : 1 < L₀ := by
    have hlog : 8 * Real.log 2 ≤ L₀ := eight_log_two_le_neg_log_of_le_inv_256 ht₀_pos ht₀_le_256
    have hexp : Real.exp 1 < 256 := exp_one_le_four.trans_lt (by norm_num)
    have h1_lt : 1 < Real.log 256 := by simpa using Real.log_lt_log (Real.exp_pos 1) hexp
    have h256 : Real.log 256 = 8 * Real.log 2 := by
      have hpow : (256 : ℝ) = (2 : ℝ) ^ (8 : ℕ) := by norm_num
      rw [hpow, Real.log_pow]
      norm_num
    linarith
  have hL₀_pos : 0 < L₀ := zero_lt_one.trans hL₀_gt1
  let C₁ : ℝ := ε₀ / (lam * L₀ ^ τ')
  let C₂ : ℝ := (1 + ε₀) * lam * L₀ ^ τ'
  have hL₀_rpow_gt1 : 1 < L₀ ^ τ' := Real.one_lt_rpow hL₀_gt1 hτ'_pos
  have hL₀_rpow_pos : 0 < L₀ ^ τ' := zero_lt_one.trans hL₀_rpow_gt1
  have hC₁_pos : 0 < C₁ := div_pos hε₀_pos (mul_pos hlam_pos hL₀_rpow_pos)
  have hC₁_lt_C₂ : C₁ < C₂ := by
    have hden_gt1 : 1 < lam * L₀ ^ τ' := one_lt_mul_of_lt_of_le hlam_gt1 hL₀_rpow_gt1.le
    have hC₁_lt : C₁ < ε₀ := div_lt_self hε₀_pos hden_gt1
    have hC₂_gt : 1 + ε₀ < C₂ := by
      have hmul := lt_mul_of_one_lt_right (by linarith : 0 < 1 + ε₀) hden_gt1
      linarith [mul_assoc (1 + ε₀) lam (L₀ ^ τ')]
    linarith
  let C_out : ℝ := C₂ / C₁
  have hC_out_gt1 : 1 < C_out := (one_lt_div hC₁_pos).2 hC₁_lt_C₂
  have hs_mem : ∀ m : ℕ, localPatchSeq γ t₀ (m + 1) ∈ Ioo 0 (T / 2) := fun m ↦
    ⟨localPatchSeq_pos ht₀_pos (m + 1),
      (localPatchSeq_le_self hγ ht₀_pos ht₀_lt_one (m + 1)).trans_lt (by linarith)⟩
  let C_param : ℝ → ℕ → ℝ := fun t m ↦
    if ht : t ∈ Icc 0 (T / 2) then (hshift t ht _ (hs_mem m)).choose
    else localPatchSeq γ t₀ (m + 1)
  let f_fam : ℝ → ℕ → V → ℝ := fun t m z ↦
    localPatchTerm ε₀ (lam ^ m) (C_param t m) (d (t + localPatchSeq γ t₀ (m + 1)) z)
  let v : ℝ → V → ℝ := fun t z ↦ C₁⁻¹ * annularMaxPatch (d t) (localPatchSeq γ t₀) (f_fam t) z
  refine ⟨τ', hτ'_pos, C_out, hC_out_gt1, v, fun t ht ↦ ?_⟩
  have hC_spec : ∀ m : ℕ, C_param t m ∈ Icc ((localPatchSeq γ t₀ (m + 1)) ^ γ)
        (localPatchSeq γ t₀ (m + 1)) ∧
      ∀ z ∈ W, d t z + C_param t m ≤ d (t + localPatchSeq γ t₀ (m + 1)) z ∧
        d (t + localPatchSeq γ t₀ (m + 1)) z ≤ d t z + localPatchSeq γ t₀ (m + 1) := fun m ↦ by
    dsimp only [C_param]
    simp only [ht, ↓reduceDIte]
    exact (hshift t ht _ (hs_mem m)).choose_spec
  have hts_mem : ∀ m : ℕ, t + localPatchSeq γ t₀ (m + 1) ∈ Icc 0 T := fun m ↦
    ⟨by linarith [(hs_mem m).1, ht.1],
      by linarith [localPatchSeq_le_self hγ ht₀_pos ht₀_lt_one (m + 1), ht.2, ht₀_le_T4]⟩
  have hf_cont : ∀ m : ℕ, ContinuousOn (f_fam t m) W := fun m ↦ by
    have hd_m_cont := hd_cont _ (hts_mem m)
    have hlog_cont : ContinuousOn (fun z ↦ -Real.log (d (t + localPatchSeq γ t₀ (m + 1)) z)) W :=
      (Real.continuousOn_log.comp hd_m_cont fun z hz ↦
        mem_compl_singleton_iff.2 (hd_pos _ (hts_mem m) z hz).ne').neg
    exact (hlog_cont.sub continuousOn_const).div_const _
  have hf_psh : ∀ m : ℕ, IsPlurisubharmonicOn (fun z ↦ (f_fam t m z : EReal)) W := fun m ↦ by
    have hCm := (hC_spec m).1
    have htm_pos : 0 < localPatchSeq γ t₀ (m + 1) := localPatchSeq_pos ht₀_pos (m + 1)
    have hCm_pos : 0 < C_param t m := (Real.rpow_pos_of_pos htm_pos γ).trans_le hCm.1
    have hCm_lt1 : C_param t m < 1 :=
      hCm.2.trans_lt ((localPatchSeq_le_self hγ ht₀_pos ht₀_lt_one (m + 1)).trans_lt ht₀_lt_one)
    have hden_pos : 0 < lam ^ m * (-Real.log (C_param t m)) :=
      mul_pos (pow_pos hlam_pos m) (neg_pos.2 (Real.log_neg hCm_pos hCm_lt1))
    exact isPlurisubharmonicOn_sub_div_pos (hd_psh _ (hts_mem m)) _ hden_pos
  have hdom : ∀ m : ℕ, ∀ z ∈ W, d t z = localPatchSeq γ t₀ (m + 1) →
      f_fam t (m + 1) z < f_fam t m z := fun m z hz hdz ↦ by
    have hm_sh := (hC_spec m).2 z hz
    have hms_sh := (hC_spec (m + 1)).2 z hz
    exact localPatchTerm_transition_lt hγ ht₀_pos ht₀_le_256 m (hC_spec m).1 (hC_spec (m + 1)).1
      (hd_pos _ (hts_mem m) z hz) (by linarith [hm_sh.2, hdz]) (by linarith [hms_sh.1, hdz])
  have hs_anti := strictAnti_localPatchSeq hγ ht₀_pos ht₀_lt_one
  have hs_tendsto := tendsto_localPatchSeq_atTop hγ ht₀_pos ht₀_lt_one
  have ht_T : t ∈ Icc 0 T := ⟨ht.1, ht.2.trans (by linarith)⟩
  obtain ⟨hraw_cont, hraw_psh⟩ := isPlurisubharmonicOn_annularMaxPatch hW (hd_cont t ht_T)
    (hd_pos t ht_T) hs_anti hs_tendsto hf_cont hf_psh hdom
  have hv_cont : ContinuousOn (v t) W := continuousOn_const.mul hraw_cont
  have hv_psh : IsPlurisubharmonicOn (fun z ↦ (v t z : EReal)) W :=
    (hraw_psh.const_mul (inv_nonneg.2 hC₁_pos.le)).congr fun z _ ↦ by
      dsimp only [v]
      rw [← EReal.coe_mul]
  refine ⟨hv_cont, hv_psh, fun z hz ↦ ?_⟩
  have hdt_pos : 0 < d t z := hd_pos t ht_T z hz
  have hdt_exp : d t z ≤ Real.exp (-1) := hd_le t ht z hz
  have hlog_dt_ge1 : 1 ≤ -Real.log (d t z) := by
    have hle := Real.log_le_log hdt_pos hdt_exp
    rw [Real.log_exp] at hle
    linarith
  have hlog_dt_pos : 0 < -Real.log (d t z) := zero_lt_one.trans_le hlog_dt_ge1
  have hrpow_dt_pos : 0 < (-Real.log (d t z)) ^ τ' := Real.rpow_pos_of_pos hlog_dt_pos τ'
  have hf_bounds : ∀ j : ℕ, -(1 + ε₀) / lam ^ j ≤ f_fam t j z ∧ f_fam t j z ≤ -ε₀ / lam ^ j :=
    fun j ↦ by
      have hCj := (hC_spec j).1
      have hshj := (hC_spec j).2 z hz
      have htj_pos : 0 < localPatchSeq γ t₀ (j + 1) := localPatchSeq_pos ht₀_pos (j + 1)
      have htj_le := localPatchSeq_le_self hγ ht₀_pos ht₀_lt_one (j + 1)
      have hCj_pos : 0 < C_param t j := (Real.rpow_pos_of_pos htj_pos γ).trans_le hCj.1
      have hCj_lt1 : C_param t j < 1 := hCj.2.trans_lt (htj_le.trans_lt ht₀_lt_one)
      have hlogCj_pos : 0 < -Real.log (C_param t j) := neg_pos.2 (Real.log_neg hCj_pos hCj_lt1)
      have hdj_pos : 0 < d (t + localPatchSeq γ t₀ (j + 1)) z := hd_pos _ (hts_mem j) z hz
      have hdj_lt1 : d (t + localPatchSeq γ t₀ (j + 1)) z < 1 := by
        linarith [hshj.2, hdt_exp, exp_neg_one_le_one_half, htj_le, ht₀_le_256]
      have hlog_dj_pos : 0 < -Real.log (d (t + localPatchSeq γ t₀ (j + 1)) z) :=
        neg_pos.2 (Real.log_neg hdj_pos hdj_lt1)
      have hlog_dj_le : -Real.log (d (t + localPatchSeq γ t₀ (j + 1)) z) ≤
          -Real.log (C_param t j) :=
        neg_le_neg (Real.log_le_log hCj_pos (by linarith [hshj.1]))
      have ha_pos : 0 < lam ^ j := pow_pos hlam_pos j
      have hden_pos : 0 < lam ^ j * (-Real.log (C_param t j)) := mul_pos ha_pos hlogCj_pos
      dsimp only [f_fam]
      rw [localPatchTerm_def]
      constructor
      · calc
          -(1 + ε₀) / lam ^ j =
              (-(1 + ε₀) * (-Real.log (C_param t j))) /
                (lam ^ j * (-Real.log (C_param t j))) := by
            rw [mul_div_mul_right _ _ hlogCj_pos.ne']
          _ ≤ (-Real.log (d (t + localPatchSeq γ t₀ (j + 1)) z) -
                (1 + ε₀) * (-Real.log (C_param t j))) /
                (lam ^ j * (-Real.log (C_param t j))) :=
            div_le_div_of_nonneg_right (by linarith) hden_pos.le
      · calc
          (-Real.log (d (t + localPatchSeq γ t₀ (j + 1)) z) -
              (1 + ε₀) * (-Real.log (C_param t j))) /
              (lam ^ j * (-Real.log (C_param t j)))
            ≤ (-Real.log (C_param t j) - (1 + ε₀) * (-Real.log (C_param t j))) /
                (lam ^ j * (-Real.log (C_param t j))) :=
              div_le_div_of_nonneg_right (by linarith) hden_pos.le
          _ = -ε₀ / lam ^ j := by
              rw [show -Real.log (C_param t j) - (1 + ε₀) * (-Real.log (C_param t j)) =
                    (-ε₀) * (-Real.log (C_param t j)) by ring,
                  mul_div_mul_right (-ε₀) (lam ^ j) hlogCj_pos.ne']
  have hraw_bounds : -C₂ / (-Real.log (d t z)) ^ τ' ≤
        annularMaxPatch (d t) (localPatchSeq γ t₀) (f_fam t) z ∧
      annularMaxPatch (d t) (localPatchSeq γ t₀) (f_fam t) z ≤
        -C₁ / (-Real.log (d t z)) ^ τ' := by
    by_cases hlt0 : d t z < localPatchSeq γ t₀ 0
    · obtain ⟨m, hlo, hhi⟩ : ∃ m : ℕ, localPatchSeq γ t₀ (m + 1) ≤ d t z ∧
          d t z < localPatchSeq γ t₀ m := by
        have hev : ∀ᶠ m in atTop, localPatchSeq γ t₀ m < d t z :=
          hs_tendsto.eventually (Iio_mem_nhds hdt_pos)
        obtain ⟨M, hM⟩ := Filter.eventually_atTop.1 hev
        have hex : ∃ m : ℕ, localPatchSeq γ t₀ (m + 1) ≤ d t z :=
          ⟨M, (hM (M + 1) (Nat.le_succ M)).le⟩
        refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
        rcases eq_or_ne (Nat.find hex) 0 with h0 | hne
        · rwa [h0]
        · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hne
          have hnot : ¬ localPatchSeq γ t₀ (k + 1) ≤ d t z :=
            Nat.find_min hex (hk ▸ Nat.lt_succ_self k)
          rw [hk]
          exact lt_of_not_ge hnot
      have hlog_lo : (2 * γ) ^ m * L₀ < -Real.log (d t z) := by
        have h := neg_lt_neg (Real.log_lt_log hdt_pos hhi)
        rwa [localPatchSeq_def, Real.log_rpow ht₀_pos, ← mul_neg] at h
      have hlog_hi : -Real.log (d t z) ≤ (2 * γ) ^ (m + 1) * L₀ := by
        have h := neg_le_neg (Real.log_le_log (localPatchSeq_pos ht₀_pos (m + 1)) hlo)
        rwa [localPatchSeq_def, Real.log_rpow ht₀_pos, ← mul_neg] at h
      have hrpow_lo : lam ^ m * L₀ ^ τ' ≤ (-Real.log (d t z)) ^ τ' := by
        have hpos_lhs : 0 ≤ (2 * γ) ^ m * L₀ :=
          mul_nonneg (pow_nonneg (by linarith) m) hL₀_pos.le
        have h := Real.rpow_le_rpow hpos_lhs hlog_lo.le hτ'_pos.le
        rwa [Real.mul_rpow (pow_nonneg (by linarith) m) hL₀_pos.le, hpow_rpow m] at h
      have hrpow_hi : (-Real.log (d t z)) ^ τ' ≤ lam ^ (m + 1) * L₀ ^ τ' := by
        have h := Real.rpow_le_rpow hlog_dt_pos.le hlog_hi hτ'_pos.le
        rwa [Real.mul_rpow (pow_nonneg (by linarith) (m + 1)) hL₀_pos.le, hpow_rpow (m + 1)] at h
      have hlam_m_pos : 0 < lam ^ m := pow_pos hlam_pos m
      constructor
      · have hpatch_ge := le_annularMaxPatch_of_mem_Ico hs_anti.antitone (f_fam t) le_rfl hlo hhi
        have hstep : -C₂ / (-Real.log (d t z)) ^ τ' ≤ -(1 + ε₀) / lam ^ m := by
          dsimp only [C₂]
          rw [neg_div, neg_div, neg_le_neg_iff, div_le_div_iff₀ hlam_m_pos hrpow_dt_pos]
          calc
            (1 + ε₀) * (-Real.log (d t z)) ^ τ'
              ≤ (1 + ε₀) * (lam ^ (m + 1) * L₀ ^ τ') :=
                  mul_le_mul_of_nonneg_left hrpow_hi (by linarith)
            _ = (1 + ε₀) * lam * L₀ ^ τ' * lam ^ m := by rw [pow_succ']; ring
        exact hstep.trans ((hf_bounds m).1.trans hpatch_ge)
      · refine annularMaxPatch_le_of_mem_Ico hs_anti.antitone hlo hhi fun j hj ↦ ?_
        have hlam_j_le : lam ^ j ≤ lam ^ m := pow_le_pow_right₀ hlam_gt1.le hj
        have hj_le_m : -ε₀ / lam ^ j ≤ -ε₀ / lam ^ m := by
          rw [neg_div, neg_div, neg_le_neg_iff]
          exact div_le_div_of_nonneg_left hε₀_pos.le (pow_pos hlam_pos j) hlam_j_le
        have hm_le_rhs : -ε₀ / lam ^ m ≤ -C₁ / (-Real.log (d t z)) ^ τ' := by
          rw [neg_div, neg_div, neg_le_neg_iff, div_le_div_iff₀ hrpow_dt_pos hlam_m_pos]
          have hden_ge1 : 1 ≤ lam * L₀ ^ τ' := (one_lt_mul_of_lt_of_le hlam_gt1 hL₀_rpow_gt1.le).le
          have hC₁_le : C₁ ≤ ε₀ := by
            dsimp only [C₁]
            exact div_le_self hε₀_pos.le hden_ge1
          have hC₁_mul : C₁ * lam ^ m ≤ ε₀ * (lam ^ m * L₀ ^ τ') := by
            calc C₁ * lam ^ m ≤ ε₀ * lam ^ m :=
                  mul_le_mul_of_nonneg_right hC₁_le hlam_m_pos.le
              _ ≤ ε₀ * (lam ^ m * L₀ ^ τ') :=
                  mul_le_mul_of_nonneg_left
                    (le_mul_of_one_le_right hlam_m_pos.le hL₀_rpow_gt1.le) hε₀_pos.le
          exact hC₁_mul.trans (mul_le_mul_of_nonneg_left hrpow_lo hε₀_pos.le)
        exact (hf_bounds j).2.trans (hj_le_m.trans hm_le_rhs)
    · have hs1_le : localPatchSeq γ t₀ 1 ≤ d t z :=
        (hs_anti zero_lt_one).le.trans (le_of_not_gt hlt0)
      rw [annularMaxPatch_of_le_one (f_fam t) hs1_le]
      have ht₀_le_dt : t₀ ≤ d t z := by
        have h := le_of_not_gt hlt0
        rwa [localPatchSeq_zero] at h
      have hlog_dt_le : -Real.log (d t z) ≤ L₀ := neg_le_neg (Real.log_le_log ht₀_pos ht₀_le_dt)
      have hrpow_dt_ge1 : 1 ≤ (-Real.log (d t z)) ^ τ' := Real.one_le_rpow hlog_dt_ge1 hτ'_pos.le
      have hrpow_dt_le : (-Real.log (d t z)) ^ τ' ≤ L₀ ^ τ' :=
        Real.rpow_le_rpow hlog_dt_pos.le hlog_dt_le hτ'_pos.le
      have hf0 := hf_bounds 0
      rw [pow_zero, div_one, div_one] at hf0
      constructor
      · have hstep : -C₂ / (-Real.log (d t z)) ^ τ' ≤ -(1 + ε₀) := by
          dsimp only [C₂]
          rw [neg_div, neg_le_neg_iff, le_div_iff₀ hrpow_dt_pos]
          calc
            (1 + ε₀) * (-Real.log (d t z)) ^ τ' ≤ (1 + ε₀) * L₀ ^ τ' :=
              mul_le_mul_of_nonneg_left hrpow_dt_le (by linarith)
            _ ≤ (1 + ε₀) * lam * L₀ ^ τ' := by
              rw [mul_assoc]
              exact mul_le_mul_of_nonneg_left
                (le_mul_of_one_le_left hL₀_rpow_pos.le hlam_gt1.le) (by linarith)
        exact hstep.trans hf0.1
      · have hstep : -ε₀ ≤ -C₁ / (-Real.log (d t z)) ^ τ' := by
          dsimp only [C₁]
          rw [neg_div, neg_le_neg_iff, div_le_iff₀ hrpow_dt_pos]
          have hden_gt1 : 1 ≤ lam * L₀ ^ τ' := (one_lt_mul_of_lt_of_le hlam_gt1 hL₀_rpow_gt1.le).le
          have hC₁_le : ε₀ / (lam * L₀ ^ τ') ≤ ε₀ := div_le_self hε₀_pos.le hden_gt1
          exact hC₁_le.trans (le_mul_of_one_le_right hε₀_pos.le hrpow_dt_ge1)
        exact hf0.2.trans hstep
  dsimp only [v, C_out]
  constructor
  · have h := mul_le_mul_of_nonneg_left hraw_bounds.1 (inv_nonneg.2 hC₁_pos.le)
    have hlhs : C₁⁻¹ * (-C₂ / (-Real.log (d t z)) ^ τ') =
        -(C₂ / C₁) / (-Real.log (d t z)) ^ τ' := by
      field_simp [hC₁_pos.ne', hrpow_dt_pos.ne']
    rwa [hlhs] at h
  · have h := mul_le_mul_of_nonneg_left hraw_bounds.2 (inv_nonneg.2 hC₁_pos.le)
    have hrhs : C₁⁻¹ * (-C₁ / (-Real.log (d t z)) ^ τ') =
        -1 / (-Real.log (d t z)) ^ τ' := by
      field_simp [hC₁_pos.ne', hrpow_dt_pos.ne']
    rwa [hrhs] at h

/-- **Fractional-power equalization and logarithmic post-composition of local patched functions.**
Given `v : V → ℝ` continuous and plurisubharmonic on `W` with `0 < d z < 1` and
`-C / (-Real.log (d z)) ^ τ' ≤ v z ≤ -1 / (-Real.log (d z)) ^ τ'` (`1 < C`, `0 < τ₀ ≤ τ'`), both
`w z = -(-v z) ^ (τ₀ / τ')` and `ψ z = -Real.log (-w z)` are continuous and plurisubharmonic on
`W`, with `-(τ₀ / τ') * Real.log C + τ₀ * Real.log (-Real.log (d z)) ≤ ψ z ≤
τ₀ * Real.log (-Real.log (d z))`. -/
theorem localLogLogProfile_bounds {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {W : Set V} {d v : V → ℝ} {C τ' τ₀ : ℝ} (hC : 1 < C) (hτ₀ : 0 < τ₀) (hτ : τ₀ ≤ τ')
    (hv_cont : ContinuousOn v W) (hv_psh : IsPlurisubharmonicOn (fun z ↦ (v z : EReal)) W)
    (hd_pos : ∀ z ∈ W, 0 < d z) (hd_lt : ∀ z ∈ W, d z < 1)
    (hv_bounds : ∀ z ∈ W, -C / (-Real.log (d z)) ^ τ' ≤ v z ∧
      v z ≤ -1 / (-Real.log (d z)) ^ τ') :
    let w : V → ℝ := fun z ↦ -(-v z) ^ (τ₀ / τ')
    let ψ : V → ℝ := fun z ↦ -Real.log (-w z)
    ContinuousOn w W ∧ IsPlurisubharmonicOn (fun z ↦ (w z : EReal)) W ∧
      (∀ z ∈ W, -C ^ (τ₀ / τ') / (-Real.log (d z)) ^ τ₀ ≤ w z ∧
        w z ≤ -1 / (-Real.log (d z)) ^ τ₀) ∧
      ContinuousOn ψ W ∧ IsPlurisubharmonicOn (fun z ↦ (ψ z : EReal)) W ∧
      ∀ z ∈ W, -(τ₀ / τ') * Real.log C + τ₀ * Real.log (-Real.log (d z)) ≤ ψ z ∧
        ψ z ≤ τ₀ * Real.log (-Real.log (d z)) := by
  intro w ψ
  have hτ'_pos : 0 < τ' := hτ₀.trans_le hτ
  have hθ_pos : 0 < τ₀ / τ' := div_pos hτ₀ hτ'_pos
  have hθ_le1 : τ₀ / τ' ≤ 1 := (div_le_one hτ'_pos).2 hτ
  have hv_neg : ∀ z ∈ W, v z < 0 := fun z hz ↦ by
    have hlog_pos : 0 < -Real.log (d z) := neg_pos.2 (Real.log_neg (hd_pos z hz) (hd_lt z hz))
    have hrpow_pos : 0 < (-Real.log (d z)) ^ τ' := Real.rpow_pos_of_pos hlog_pos τ'
    have hlt_zero : -1 / (-Real.log (d z)) ^ τ' < 0 := by
      rw [neg_div]
      exact neg_lt_zero.2 (one_div_pos.2 hrpow_pos)
    exact (hv_bounds z hz).2.trans_lt hlt_zero
  obtain ⟨hw_cont, hw_psh⟩ := hv_psh.neg_rpow_neg hv_cont hv_neg hθ_pos hθ_le1
  have hw_bounds : ∀ z ∈ W, -C ^ (τ₀ / τ') / (-Real.log (d z)) ^ τ₀ ≤ w z ∧
      w z ≤ -1 / (-Real.log (d z)) ^ τ₀ := fun z hz ↦ by
    have hlog_pos : 0 < -Real.log (d z) := neg_pos.2 (Real.log_neg (hd_pos z hz) (hd_lt z hz))
    have hrpow_pos : 0 < (-Real.log (d z)) ^ τ' := Real.rpow_pos_of_pos hlog_pos τ'
    have hvb := hv_bounds z hz
    have hlo_v : 1 / (-Real.log (d z)) ^ τ' ≤ -v z := by
      have h1 := neg_le_neg hvb.2
      rwa [neg_div, neg_neg] at h1
    have hhi_v : -v z ≤ C / (-Real.log (d z)) ^ τ' := by
      have h1 := neg_le_neg hvb.1
      rwa [neg_div, neg_neg] at h1
    have hden_eq : ((-Real.log (d z)) ^ τ') ^ (τ₀ / τ') = (-Real.log (d z)) ^ τ₀ := by
      rw [← Real.rpow_mul hlog_pos.le, mul_div_cancel₀ _ hτ'_pos.ne']
    have hrpow1 : 1 / (-Real.log (d z)) ^ τ₀ ≤ (-v z) ^ (τ₀ / τ') := by
      have h := Real.rpow_le_rpow (one_div_pos.2 hrpow_pos).le hlo_v hθ_pos.le
      rwa [Real.div_rpow zero_le_one hrpow_pos.le, Real.one_rpow, hden_eq] at h
    have hrpow2 : (-v z) ^ (τ₀ / τ') ≤ C ^ (τ₀ / τ') / (-Real.log (d z)) ^ τ₀ := by
      have h := Real.rpow_le_rpow (neg_pos.2 (hv_neg z hz)).le hhi_v hθ_pos.le
      rwa [Real.div_rpow (zero_lt_one.trans hC).le hrpow_pos.le, hden_eq] at h
    dsimp only [w]
    constructor
    · rw [neg_div]
      linarith
    · rw [neg_div]
      linarith
  have hw_neg : ∀ z ∈ W, w z < 0 := fun z hz ↦ by
    have hlog_pos : 0 < -Real.log (d z) := neg_pos.2 (Real.log_neg (hd_pos z hz) (hd_lt z hz))
    have hrpow_pos : 0 < (-Real.log (d z)) ^ τ₀ := Real.rpow_pos_of_pos hlog_pos τ₀
    have hlt_zero : -1 / (-Real.log (d z)) ^ τ₀ < 0 := by
      rw [neg_div]
      exact neg_lt_zero.2 (one_div_pos.2 hrpow_pos)
    exact (hw_bounds z hz).2.trans_lt hlt_zero
  obtain ⟨hψ_cont, hψ_psh⟩ := hw_psh.neg_log_neg hw_cont hw_neg
  refine ⟨hw_cont, hw_psh, hw_bounds, hψ_cont, hψ_psh, fun z hz ↦ ?_⟩
  have hlog_pos : 0 < -Real.log (d z) := neg_pos.2 (Real.log_neg (hd_pos z hz) (hd_lt z hz))
  have hrpow_pos : 0 < (-Real.log (d z)) ^ τ₀ := Real.rpow_pos_of_pos hlog_pos τ₀
  have hlo_w : 1 / (-Real.log (d z)) ^ τ₀ ≤ -w z := by
    have h1 := neg_le_neg (hw_bounds z hz).2
    rw [neg_div, neg_neg] at h1
    exact h1
  have hhi_w : -w z ≤ C ^ (τ₀ / τ') / (-Real.log (d z)) ^ τ₀ := by
    have h1 := neg_le_neg (hw_bounds z hz).1
    rw [neg_div] at h1
    dsimp only [w]
    linarith
  have hC_pos : 0 < C := zero_lt_one.trans hC
  have hCrpow_pos : 0 < C ^ (τ₀ / τ') := Real.rpow_pos_of_pos hC_pos _
  constructor
  · have h := neg_le_neg (Real.log_le_log (neg_pos.2 (hw_neg z hz)) hhi_w)
    rw [Real.log_div hCrpow_pos.ne' hrpow_pos.ne', Real.log_rpow hC_pos,
      Real.log_rpow hlog_pos] at h
    change -(τ₀ / τ') * Real.log C + τ₀ * Real.log (-Real.log (d z)) ≤ -Real.log (-w z)
    linarith
  · have h := neg_le_neg (Real.log_le_log (one_div_pos.2 hrpow_pos) hlo_w)
    rw [one_div, Real.log_inv, Real.log_rpow hlog_pos] at h
    dsimp only [ψ, w]
    linarith

/-- **Double-logarithmic comparability between shifted local and global boundary distances.** For
`1 < γ`, `0 < κ₁ ≤ 1`, and `1 ≤ κ₂`, whenever `0 < d_glob`, `0 < t`,
`d_glob + t ≤ Real.exp (-max 2 (2 * Real.log κ₂ + 2))`, `κ₁ * d_glob ≤ d_loc ≤ κ₂ * d_glob`, and
`d_loc + t ^ γ ≤ d_t ≤ d_loc + t`, the double logarithms `Real.log (-Real.log d_t)` and
`Real.log (-Real.log (d_glob + t))` differ by bounded constants independent of `d_glob` and `t`. -/
theorem log_neg_log_comparable_of_shift_bounds {γ κ₁ κ₂ d_glob d_loc d_t t : ℝ}
    (hγ : 1 < γ) (hκ₁_pos : 0 < κ₁) (hκ₁_le : κ₁ ≤ 1) (hκ₂_ge : 1 ≤ κ₂)
    (hdg_pos : 0 < d_glob) (ht_pos : 0 < t)
    (hsum_le : d_glob + t ≤ Real.exp (-max 2 (2 * Real.log κ₂ + 2)))
    (hdloc_lo : κ₁ * d_glob ≤ d_loc) (hdloc_hi : d_loc ≤ κ₂ * d_glob)
    (hdt_lo : d_loc + t ^ γ ≤ d_t) (hdt_hi : d_t ≤ d_loc + t) :
    -Real.log 2 ≤ Real.log (-Real.log d_t) - Real.log (-Real.log (d_glob + t)) ∧
      Real.log (-Real.log d_t) - Real.log (-Real.log (d_glob + t)) ≤
        Real.log (γ * (1 + Real.log (2 / κ₁))) ∧
      Real.log (-Real.log d_t) ≤
        Real.log (-Real.log (d_glob + t ^ γ)) + Real.log (1 - Real.log κ₁) := by
  have hgt_pos : 0 < d_glob + t := by linarith
  have hlog_gt_ge : max 2 (2 * Real.log κ₂ + 2) ≤ -Real.log (d_glob + t) := by
    have h := Real.log_le_log hgt_pos hsum_le
    rw [Real.log_exp] at h
    linarith
  have hlog_gt_ge2 : 2 ≤ -Real.log (d_glob + t) := (le_max_left _ _).trans hlog_gt_ge
  have hlog_gt_κ₂ : 2 * Real.log κ₂ + 2 ≤ -Real.log (d_glob + t) :=
    (le_max_right _ _).trans hlog_gt_ge
  have hexp_lt1 : Real.exp (-max 2 (2 * Real.log κ₂ + 2)) < 1 := by
    rw [Real.exp_lt_one_iff]
    linarith [le_max_left 2 (2 * Real.log κ₂ + 2)]
  have ht_lt1 : t < 1 := by linarith
  have hdt_pos : 0 < d_t := by linarith [mul_pos hκ₁_pos hdg_pos, Real.rpow_pos_of_pos ht_pos γ]
  have hdt_le_κ₂ : d_t ≤ κ₂ * (d_glob + t) := by nlinarith
  have hκ₂_pos : 0 < κ₂ := zero_lt_one.trans_le hκ₂_ge
  have hlog_dt_ge_half : (1 / 2) * (-Real.log (d_glob + t)) ≤ -Real.log d_t := by
    have hle := neg_le_neg (Real.log_le_log hdt_pos hdt_le_κ₂)
    rw [Real.log_mul hκ₂_pos.ne' hgt_pos.ne'] at hle
    linarith
  have hlo_diff : -Real.log 2 ≤ Real.log (-Real.log d_t) - Real.log (-Real.log (d_glob + t)) := by
    have hhalf_pos : 0 < (1 / 2 : ℝ) * (-Real.log (d_glob + t)) := by linarith
    have h := Real.log_le_log hhalf_pos hlog_dt_ge_half
    rw [Real.log_mul (by norm_num) (by linarith), one_div, Real.log_inv] at h
    linarith
  let q : ℝ := (κ₁ / 2) * (d_glob + t)
  have hq_pos : 0 < q := mul_pos (half_pos hκ₁_pos) hgt_pos
  have hq_rpow_le : q ^ γ ≤ d_t := by
    have hκ₁_dg_t : κ₁ * d_glob + t ^ γ ≤ d_t := by linarith
    rcases le_total t d_glob with htd | hdt_ord
    · have hq_le : q ≤ κ₁ * d_glob := by dsimp [q]; nlinarith
      have hq_lt1 : q < 1 := by
        have : κ₁ * d_glob ≤ d_glob := mul_le_of_le_one_left hdg_pos.le hκ₁_le
        linarith
      have hrpow_le_self : q ^ γ ≤ q :=
        (Real.rpow_le_rpow_of_exponent_ge hq_pos hq_lt1.le hγ.le).trans_eq (Real.rpow_one q)
      linarith [Real.rpow_pos_of_pos ht_pos γ]
    · have hq_le_t : q ≤ t := by dsimp [q]; nlinarith
      have hrpow_le : q ^ γ ≤ t ^ γ := Real.rpow_le_rpow hq_pos.le hq_le_t (zero_le_one.trans hγ.le)
      linarith [mul_pos hκ₁_pos hdg_pos]
  have hhi_diff : Real.log (-Real.log d_t) - Real.log (-Real.log (d_glob + t)) ≤
      Real.log (γ * (1 + Real.log (2 / κ₁))) := by
    have hle := neg_le_neg (Real.log_le_log (Real.rpow_pos_of_pos hq_pos γ) hq_rpow_le)
    rw [Real.log_rpow hq_pos] at hle
    have hlog_q : -Real.log q = -Real.log (d_glob + t) + Real.log (2 / κ₁) := by
      dsimp [q]
      rw [Real.log_mul (half_pos hκ₁_pos).ne' hgt_pos.ne', ← inv_div, Real.log_inv]
      ring
    have h2κ_gt1 : 1 < 2 / κ₁ := (one_lt_div hκ₁_pos).2 (by linarith)
    have hlog_2κ_pos : 0 < Real.log (2 / κ₁) := Real.log_pos h2κ_gt1
    have hlog_dt_le : -Real.log d_t ≤
        (γ * (1 + Real.log (2 / κ₁))) * (-Real.log (d_glob + t)) := by
      have hq_bound : -Real.log q ≤ (1 + Real.log (2 / κ₁)) * (-Real.log (d_glob + t)) := by
        rw [hlog_q]
        nlinarith
      nlinarith
    have hlog_dt_pos : 0 < -Real.log d_t := by linarith
    have hc_pos : 0 < γ * (1 + Real.log (2 / κ₁)) := mul_pos (by linarith) (by linarith)
    have h := Real.log_le_log hlog_dt_pos hlog_dt_le
    rw [Real.log_mul hc_pos.ne' (by linarith)] at h
    linarith
  have hhi_tγ : Real.log (-Real.log d_t) ≤
      Real.log (-Real.log (d_glob + t ^ γ)) + Real.log (1 - Real.log κ₁) := by
    have htγ_pos : 0 < t ^ γ := Real.rpow_pos_of_pos ht_pos γ
    have htγ_le_t : t ^ γ ≤ t :=
      (Real.rpow_le_rpow_of_exponent_ge ht_pos ht_lt1.le hγ.le).trans_eq (Real.rpow_one t)
    have hgtγ_pos : 0 < d_glob + t ^ γ := by linarith
    have hlog_gtγ_ge2 : 2 ≤ -Real.log (d_glob + t ^ γ) :=
      hlog_gt_ge2.trans (neg_le_neg (Real.log_le_log hgtγ_pos (by linarith)))
    have hκ₁_mul_le : κ₁ * (d_glob + t ^ γ) ≤ d_t := by nlinarith
    have hle := neg_le_neg (Real.log_le_log (mul_pos hκ₁_pos hgtγ_pos) hκ₁_mul_le)
    rw [Real.log_mul hκ₁_pos.ne' hgtγ_pos.ne'] at hle
    have hlog_κ₁_nonpos : Real.log κ₁ ≤ 0 := Real.log_nonpos hκ₁_pos.le hκ₁_le
    have hprod_le : -Real.log d_t ≤ (1 - Real.log κ₁) * (-Real.log (d_glob + t ^ γ)) := by
      nlinarith
    have hlog_dt_pos : 0 < -Real.log d_t := by linarith
    have h := Real.log_le_log hlog_dt_pos hprod_le
    rw [Real.log_mul (by linarith) (by linarith)] at h
    linarith
  exact ⟨hlo_diff, hhi_diff, hhi_tγ⟩

end LocalPatching

end Papers.arxiv_2402_05047
