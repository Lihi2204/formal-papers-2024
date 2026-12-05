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

public import PaperLib.Analysis.SeveralComplexVariables.Hyperconvexity.Defs
public import Papers.arxiv_2402_05047.AnnularPatching

/-!
# Global Double-Logarithmic Sequence Patching and Exponent Admissibility

This module formalizes the second (global) countable-annulus patching construction, small-inradius
global promotion, and collar log-hyperconvexity admissibility criterion from Section 2
(`\label{eq:2.29}`–`\label{eq:2.41}`) of Tianlong Yu, *On the log-hyperconvexity index of
pseudoconvex Hölder domains in $\mathbb{C}^n$* (`arXiv:2402.05047`):

1. **Global sequence arithmetic**: defines `globalPatchTerm`, `globalBaseSeq`, and
`globalThresholdSeq`, proving the transition
   inequalities.
2. **Global double-logarithmic patching**: proves `exists_globalLogLogPatch`, producing a global
   continuous strictly negative plurisubharmonic exhaustion on `Ω` satisfying the two-sided
   double-logarithmic estimate on a boundary collar `{z ∈ Ω | d z < δ}` and
   compact-separation of sublevels.
3. **Global promotion and index positivity**: proves `exists_global_bounds_of_le_exp_neg_one`
   (extending `\label{eq:2.41}` globally when `d z ≤ δ_max < e⁻¹`) and
   `isLogHyperconvexExponent_of_collar_logLog_bound`.

## Main declarations

* `Papers.arxiv_2402_05047.globalPatchTerm`, `Papers.arxiv_2402_05047.globalPatchTerm_def`,
  `Papers.arxiv_2402_05047.globalBaseSeq`, `Papers.arxiv_2402_05047.globalBaseSeq_def`,
  `Papers.arxiv_2402_05047.globalBaseSeq_zero`, `Papers.arxiv_2402_05047.globalBaseSeq_succ`,
  `Papers.arxiv_2402_05047.globalThresholdSeq`,
  `Papers.arxiv_2402_05047.globalThresholdSeq_def`: global patching terms and super-exponential
  parameter/threshold sequences.
* `Papers.arxiv_2402_05047.exists_globalLogLogPatch`: global negative continuous
  plurisubharmonic exhaustion with two-sided collar double-logarithmic estimates and
  compact-separating sublevels.
* `Papers.arxiv_2402_05047.exists_global_bounds_of_le_exp_neg_one`: extension of collar
  double-logarithmic estimates to all of `Ω` under `d z ≤ δ_max < Real.exp (-1)`.
* `Papers.arxiv_2402_05047.isLogHyperconvexExponent_of_collar_logLog_bound`: derivation of
  `IsLogHyperconvexExponent Ω τ` and `0 < logHyperconvexityIndex Ω` from collar double-logarithmic
  bounds.

## Source correspondence

* `log-hyper.tex` (`arXiv:2402.05047`), Section 2:
  - lines 208–259 (`\label{eq:2.29}`–`\label{eq:2.41}`): `globalPatchTerm`, `globalBaseSeq`,
    `globalThresholdSeq`, `exists_globalLogLogPatch`, `exists_global_bounds_of_le_exp_neg_one`,
    `isLogHyperconvexExponent_of_collar_logLog_bound`.

## Formalization Notes

See `README.md#formalization-notes` (Item 1) regarding global validity of `\label{eq:2.41}`
beyond the boundary collar when $\sup_{z \in \Omega} d(z) \ge e^{-1}$.
-/

public section

open Complex Filter Metric Set
open scoped Topology

namespace Papers.arxiv_2402_05047

section GlobalPatching

private lemma one_fourth_le_exp_neg_one : (1 / 4 : ℝ) ≤ Real.exp (-1) := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by
    linarith [Real.add_one_le_exp (-1 / 2)]
  have hmul : (1 / 2 : ℝ) * (1 / 2) ≤ Real.exp (-1 / 2) * Real.exp (-1 / 2) :=
    mul_le_mul h1 h1 (by norm_num) (Real.exp_pos _).le
  rw [← Real.exp_add] at hmul
  norm_num at hmul ⊢
  exact hmul

private lemma one_sixteenth_le_exp_neg_two : (1 / 16 : ℝ) ≤ Real.exp (-2) := by
  have hmul := mul_le_mul one_fourth_le_exp_neg_one one_fourth_le_exp_neg_one
    (by norm_num) (Real.exp_pos _).le
  rw [← Real.exp_add] at hmul
  norm_num at hmul ⊢
  exact hmul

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

private lemma exists_mem_Ico_of_tendsto_zero {s : ℕ → ℝ} (hs_tendsto : Tendsto s atTop (𝓝 0))
    {x : ℝ} (hx_pos : 0 < x) (hx_lt : x < s 0) :
    ∃ m : ℕ, s (m + 1) ≤ x ∧ x < s m := by
  have hev : ∀ᶠ m in atTop, s m < x := hs_tendsto.eventually (Iio_mem_nhds hx_pos)
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.1 hev
  have hex : ∃ m : ℕ, s (m + 1) ≤ x := ⟨M, (hM (M + 1) (Nat.le_succ M)).le⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  rcases eq_or_ne (Nat.find hex) 0 with h0 | hne
  · rwa [h0]
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hne
    have hnot : ¬ s (k + 1) ≤ x := Nat.find_min hex (hk ▸ Nat.lt_succ_self k)
    rw [hk]
    exact lt_of_not_ge hnot

/-- Individual affine-rescaled global patching term
`(wVal - τ₀ * Real.log (-Real.log (tVal ^ γ)) - ε₁) /`
`(τ₀ * Real.log (-Real.log (tVal ^ γ)) * b)`. -/
noncomputable def globalPatchTerm (τ₀ ε₁ b tVal γ wVal : ℝ) : ℝ :=
  (wVal - τ₀ * Real.log (-Real.log (tVal ^ γ)) - ε₁) /
    (τ₀ * Real.log (-Real.log (tVal ^ γ)) * b)

/-- Explicit unfolding of `globalPatchTerm`. -/
theorem globalPatchTerm_def (τ₀ ε₁ b tVal γ wVal : ℝ) :
    globalPatchTerm τ₀ ε₁ b tVal γ wVal =
      (wVal - τ₀ * Real.log (-Real.log (tVal ^ γ)) - ε₁) /
        (τ₀ * Real.log (-Real.log (tVal ^ γ)) * b) := by
  rw [globalPatchTerm]

/-- Super-exponential parameter sequence `t₀ ^ (k ^ m)` for global patching. -/
def globalBaseSeq (k : ℕ) (t₀ : ℝ) (m : ℕ) : ℝ :=
  t₀ ^ (k ^ m)

/-- Explicit unfolding of `globalBaseSeq`. -/
theorem globalBaseSeq_def (k : ℕ) (t₀ : ℝ) (m : ℕ) :
    globalBaseSeq k t₀ m = t₀ ^ (k ^ m) := by
  rw [globalBaseSeq]

@[simp, grind =]
theorem globalBaseSeq_zero (k : ℕ) (t₀ : ℝ) :
    globalBaseSeq k t₀ 0 = t₀ := by
  simp [globalBaseSeq]

/-- Step relation `globalBaseSeq k t₀ (m + 1) = (globalBaseSeq k t₀ m) ^ k`. -/
theorem globalBaseSeq_succ (k : ℕ) (t₀ : ℝ) (m : ℕ) :
    globalBaseSeq k t₀ (m + 1) = (globalBaseSeq k t₀ m) ^ k := by
  rw [globalBaseSeq_def, globalBaseSeq_def, pow_succ, pow_mul]

/-- Global transition threshold sequence `t₀ ^ (k ^ m) - (t₀ ^ (k ^ (m + 1))) ^ γ`. -/
noncomputable def globalThresholdSeq (k : ℕ) (γ t₀ : ℝ) (m : ℕ) : ℝ :=
  globalBaseSeq k t₀ m - (globalBaseSeq k t₀ (m + 1)) ^ γ

/-- Explicit unfolding of `globalThresholdSeq`. -/
theorem globalThresholdSeq_def (k : ℕ) (γ t₀ : ℝ) (m : ℕ) :
    globalThresholdSeq k γ t₀ m = globalBaseSeq k t₀ m - (globalBaseSeq k t₀ (m + 1)) ^ γ := by
  rw [globalThresholdSeq]

private lemma globalBaseSeq_pos {k : ℕ} {t₀ : ℝ} (ht₀ : 0 < t₀) (m : ℕ) :
    0 < globalBaseSeq k t₀ m :=
  pow_pos ht₀ _

private lemma globalBaseSeq_le_self {k : ℕ} (hk : 2 ≤ k) {t₀ : ℝ} (ht₀_pos : 0 < t₀)
    (ht₀_lt : t₀ < 1) (m : ℕ) :
    globalBaseSeq k t₀ m ≤ t₀ := by
  have h1 : 1 ≤ k ^ m := Nat.one_le_pow m k (by omega)
  simpa [globalBaseSeq_def] using pow_le_pow_of_le_one ht₀_pos.le ht₀_lt.le h1

private lemma globalThresholdSeq_bounds {k : ℕ} (hk : 2 ≤ k) {γ t₀ : ℝ} (hγ : 1 < γ)
    (ht₀_pos : 0 < t₀) (ht₀_le : t₀ ≤ 1 / 4) (m : ℕ) :
    (1 / 2) * globalBaseSeq k t₀ m < globalThresholdSeq k γ t₀ m ∧
      globalThresholdSeq k γ t₀ m < globalBaseSeq k t₀ m := by
  let u := globalBaseSeq k t₀ m
  have hu_pos : 0 < u := globalBaseSeq_pos ht₀_pos m
  have hu_le : u ≤ 1 / 4 :=
    (globalBaseSeq_le_self hk ht₀_pos (ht₀_le.trans_lt (by norm_num)) m).trans ht₀_le
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkγ_gt2 : 2 < (k : ℝ) * γ := by nlinarith
  have hus_eq : (globalBaseSeq k t₀ (m + 1)) ^ γ = u ^ ((k : ℝ) * γ) := by
    rw [globalBaseSeq_succ, ← Real.rpow_natCast u k, ← Real.rpow_mul hu_pos.le]
  have hrpow_le : u ^ ((k : ℝ) * γ) ≤ u ^ (2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hu_pos (hu_le.trans (by norm_num)) hkγ_gt2.le
  have hsq : u ^ (2 : ℝ) = u * u := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq]
  have hsq_lt : u * u < (1 / 2) * u := by nlinarith
  rw [globalThresholdSeq_def, hus_eq]
  change (1 / 2) * u < u - u ^ ((k : ℝ) * γ) ∧ u - u ^ ((k : ℝ) * γ) < u
  have hlt1 : u ^ ((k : ℝ) * γ) < (1 / 2) * u := hrpow_le.trans_lt (hsq ▸ hsq_lt)
  have hhalf : (1 / 2 : ℝ) * u = u - (1 / 2) * u := by ring
  constructor
  · rw [hhalf]
    exact sub_lt_sub_left hlt1 u
  · exact sub_lt_self u (Real.rpow_pos_of_pos hu_pos ((k : ℝ) * γ))

private lemma strictAnti_globalThresholdSeq {k : ℕ} (hk : 2 ≤ k) {γ t₀ : ℝ} (hγ : 1 < γ)
    (ht₀_pos : 0 < t₀) (ht₀_le : t₀ ≤ 1 / 4) :
    StrictAnti (globalThresholdSeq k γ t₀) := by
  refine strictAnti_nat_of_succ_lt fun m ↦ ?_
  have hb_m := globalThresholdSeq_bounds hk hγ ht₀_pos ht₀_le m
  have hb_s := globalThresholdSeq_bounds hk hγ ht₀_pos ht₀_le (m + 1)
  let u := globalBaseSeq k t₀ m
  have hu_pos : 0 < u := globalBaseSeq_pos ht₀_pos m
  have hu_le : u ≤ 1 / 4 :=
    (globalBaseSeq_le_self hk ht₀_pos (ht₀_le.trans_lt (by norm_num)) m).trans ht₀_le
  have hus_le : globalBaseSeq k t₀ (m + 1) ≤ u ^ 2 := by
    rw [globalBaseSeq_succ]
    exact pow_le_pow_of_le_one hu_pos.le (hu_le.trans (by norm_num)) hk
  have hsq_lt : u ^ 2 < (1 / 2) * u := by nlinarith
  linarith

private lemma tendsto_globalThresholdSeq_atTop {k : ℕ} (hk : 2 ≤ k) {γ t₀ : ℝ} (hγ : 1 < γ)
    (ht₀_pos : 0 < t₀) (ht₀_le : t₀ ≤ 1 / 4) :
    Tendsto (globalThresholdSeq k γ t₀) atTop (𝓝 0) := by
  have ht₀_lt : t₀ < 1 := ht₀_le.trans_lt (by norm_num)
  refine squeeze_zero
    (fun m ↦ (mul_pos (by norm_num) (globalBaseSeq_pos ht₀_pos m)).le.trans
      (globalThresholdSeq_bounds hk hγ ht₀_pos ht₀_le m).1.le)
    (fun m ↦ ?_) (tendsto_pow_atTop_nhds_zero_of_lt_one ht₀_pos.le ht₀_lt)
  have hm_le : m ≤ k ^ m :=
    (Nat.lt_two_pow_self (n := m)).le.trans (Nat.pow_le_pow_left hk m)
  exact (globalThresholdSeq_bounds hk hγ ht₀_pos ht₀_le m).2.le.trans
    (pow_le_pow_of_le_one ht₀_pos.le ht₀_lt.le hm_le)

private lemma globalPatchTerm_transition_lt {k : ℕ} (hk : 2 ≤ k) {γ τ₀ C₄ t₀ w_n w_s : ℝ}
    (hγ : 1 < γ) (hτ₀ : 0 < τ₀) (hC₄ : 0 < C₄)
    (hk_log : (1 + C₄) / τ₀ + 2 ≤ Real.log (k : ℝ))
    (ht₀_pos : 0 < t₀) (ht₀_le : t₀ ≤ 1 / 32)
    (ht₀_log : Real.exp (max 4 (2 * (Real.log γ + (1 + C₄) / τ₀ + 1) * Real.log (k : ℝ))) ≤
      -Real.log t₀)
    (m : ℕ)
    (hwn : -C₄ + τ₀ * Real.log (-Real.log (globalThresholdSeq k γ t₀ (m + 1) +
        globalBaseSeq k t₀ (m + 1))) ≤ w_n)
    (hws : w_s ≤ τ₀ * Real.log (-Real.log (globalThresholdSeq k γ t₀ (m + 1) +
        (globalBaseSeq k t₀ (m + 2)) ^ γ))) :
    let A_low := Real.log γ + (1 + C₄) / τ₀
    let lam' := (A_low + 1) / (A_low + 1 / 2)
    globalPatchTerm τ₀ 1 (lam' ^ (m + 1)) (globalBaseSeq k t₀ (m + 2)) γ w_s <
      globalPatchTerm τ₀ 1 (lam' ^ m) (globalBaseSeq k t₀ (m + 1)) γ w_n := by
  intro A_low lam'
  have hA_low_pos : 0 < A_low := add_pos (Real.log_pos hγ) (div_pos (by linarith) hτ₀)
  have hlam'_pos : 0 < lam' := div_pos (by linarith) (by linarith)
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hk_log_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by linarith)
  let A_high : ℝ := Real.log ((k : ℝ) * γ)
  have hA_high_eq : A_high = Real.log (k : ℝ) + Real.log γ :=
    Real.log_mul hk_pos.ne' (zero_lt_one.trans hγ).ne'
  have hA_gap : A_low + 2 ≤ A_high := by dsimp [A_low]; linarith [hA_high_eq, hk_log]
  let t_n := globalBaseSeq k t₀ (m + 1)
  let t_s := globalBaseSeq k t₀ (m + 2)
  let dVal := globalThresholdSeq k γ t₀ (m + 1)
  have htn_pos : 0 < t_n := globalBaseSeq_pos ht₀_pos (m + 1)
  have htn_le : t_n ≤ t₀ :=
    globalBaseSeq_le_self hk ht₀_pos (ht₀_le.trans_lt (by norm_num)) (m + 1)
  have hlog_tn_ge : -Real.log t₀ ≤ -Real.log t_n := neg_le_neg (Real.log_le_log htn_pos htn_le)
  have hexp_ge5 : 5 ≤ Real.exp (max 4 (2 * (A_low + 1) * Real.log (k : ℝ))) := by
    have h4 : (4 : ℝ) ≤ max 4 (2 * (A_low + 1) * Real.log (k : ℝ)) := le_max_left _ _
    linarith [Real.add_one_le_exp (max 4 (2 * (A_low + 1) * Real.log (k : ℝ)))]
  have hlog_tn_pos : 0 < -Real.log t_n := by linarith
  have htnγ_log : -Real.log (t_n ^ γ) = γ * (-Real.log t_n) := by
    rw [Real.log_rpow htn_pos]
    ring
  have htnγ_log_gt : Real.exp (max 4 (2 * (A_low + 1) * Real.log (k : ℝ))) <
      -Real.log (t_n ^ γ) := by
    rw [htnγ_log]
    have hgt : -Real.log t_n < γ * (-Real.log t_n) := lt_mul_of_one_lt_left hlog_tn_pos hγ
    linarith
  let L_m : ℝ := Real.log (-Real.log (t_n ^ γ))
  have hLm_gt : max 4 (2 * (A_low + 1) * Real.log (k : ℝ)) < L_m := by
    have h := Real.log_lt_log (Real.exp_pos _) htnγ_log_gt
    rwa [Real.log_exp] at h
  have hLm_pos : 0 < L_m := by linarith [le_max_left 4 (2 * (A_low + 1) * Real.log (k : ℝ))]
  have hd_add_ts : dVal + t_s ^ γ = t_n := by
    dsimp [dVal, t_n, t_s]
    rw [globalThresholdSeq_def]
    ring
  have htsγ_log : -Real.log (t_s ^ γ) = (k : ℝ) * (-Real.log (t_n ^ γ)) := by
    dsimp [t_s, t_n]
    rw [globalBaseSeq_succ k t₀ (m + 1), ← Real.rpow_natCast _ k,
      ← Real.rpow_mul htn_pos.le, Real.log_rpow htn_pos, Real.log_rpow htn_pos]
    ring
  let L_s : ℝ := Real.log (-Real.log (t_s ^ γ))
  have hLs_eq : L_s = Real.log (k : ℝ) + L_m := by
    dsimp [L_s, L_m]
    rw [htsγ_log, Real.log_mul hk_pos.ne' (by linarith)]
  have hLs_pos : 0 < L_s := by linarith
  have hLm_eq : L_m = Real.log γ + Real.log (-Real.log t_n) := by
    dsimp [L_m]
    rw [htnγ_log, Real.log_mul (zero_lt_one.trans hγ).ne' hlog_tn_pos.ne']
  have hf_succ_lt : globalPatchTerm τ₀ 1 (lam' ^ (m + 1)) t_s γ w_s <
      -(A_low + 1 / 2) / (L_m * lam' ^ m) := by
    have hnum_lt : w_s - τ₀ * L_s - 1 < -τ₀ * A_high := by
      have hw_eq : Real.log (-Real.log (dVal + t_s ^ γ)) = L_m - Real.log γ := by
        rw [hd_add_ts]
        linarith [hLm_eq]
      change w_s ≤ τ₀ * Real.log (-Real.log (dVal + t_s ^ γ)) at hws
      rw [hw_eq] at hws
      have hsub_eq : τ₀ * (L_m - Real.log γ) - τ₀ * (Real.log (k : ℝ) + L_m) - 1 =
          -τ₀ * A_high - 1 := by
        rw [hA_high_eq]
        ring
      calc
        w_s - τ₀ * L_s - 1 ≤ τ₀ * (L_m - Real.log γ) - τ₀ * (Real.log (k : ℝ) + L_m) - 1 := by
          rw [hLs_eq]
          linarith
        _ = -τ₀ * A_high - 1 := hsub_eq
        _ < -τ₀ * A_high := by linarith
    have hb_pos : 0 < lam' ^ (m + 1) := pow_pos hlam'_pos (m + 1)
    have hden_pos : 0 < τ₀ * L_s * lam' ^ (m + 1) := mul_pos (mul_pos hτ₀ hLs_pos) hb_pos
    have hdiv_lt : globalPatchTerm τ₀ 1 (lam' ^ (m + 1)) t_s γ w_s <
        -A_high / (L_s * lam' ^ (m + 1)) := by
      rw [globalPatchTerm_def]
      calc
        (w_s - τ₀ * L_s - 1) / (τ₀ * L_s * lam' ^ (m + 1))
          < (-τ₀ * A_high) / (τ₀ * L_s * lam' ^ (m + 1)) :=
            div_lt_div_of_pos_right hnum_lt hden_pos
        _ = -A_high / (L_s * lam' ^ (m + 1)) := by
            field_simp [hτ₀.ne', hLs_pos.ne', hb_pos.ne']
    have hLm_large : (A_low + 1) * Real.log (k : ℝ) ≤ L_m := by
      have h2 := (le_max_right 4 (2 * (A_low + 1) * Real.log (k : ℝ))).trans hLm_gt.le
      have hnn : 0 ≤ (A_low + 1) * Real.log (k : ℝ) :=
        mul_nonneg (by linarith) hk_log_pos.le
      linarith
    have hfrac_ge : (A_low + 1) / L_m ≤ A_high / L_s := by
      rw [div_le_div_iff₀ hLm_pos hLs_pos, hLs_eq]
      have hmul1 : (A_low + 1) * Real.log (k : ℝ) + (A_low + 1) * L_m ≤ L_m + (A_low + 1) * L_m :=
        add_le_add hLm_large le_rfl
      have hmul2 : L_m + (A_low + 1) * L_m = (A_low + 2) * L_m := by ring
      have hmul3 : (A_low + 2) * L_m ≤ A_high * L_m :=
        mul_le_mul_of_nonneg_right hA_gap hLm_pos.le
      linarith
    have hstep_le : -A_high / (L_s * lam' ^ (m + 1)) ≤ -(A_low + 1 / 2) / (L_m * lam' ^ m) := by
      have h1 : -(A_high / L_s) / lam' ^ (m + 1) ≤ -((A_low + 1) / L_m) / lam' ^ (m + 1) :=
        div_le_div_of_nonneg_right (neg_le_neg hfrac_ge) hb_pos.le
      have hlhs : -A_high / (L_s * lam' ^ (m + 1)) = -(A_high / L_s) / lam' ^ (m + 1) := by
        rw [neg_div, neg_div, div_mul_eq_div_div]
      have hrhs : -((A_low + 1) / L_m) / lam' ^ (m + 1) =
          -(A_low + 1 / 2) / (L_m * lam' ^ m) := by
        rw [pow_succ']
        dsimp only [lam']
        field_simp [hLm_pos.ne', (pow_pos hlam'_pos m).ne',
          (by linarith : A_low + 1 ≠ 0), (by linarith : A_low + 1 / 2 ≠ 0)]
      rwa [← hlhs, hrhs] at h1
    exact hdiv_lt.trans_le hstep_le
  have hf_m_ge : -(A_low + 1 / 2) / (L_m * lam' ^ m) ≤
      globalPatchTerm τ₀ 1 (lam' ^ m) t_n γ w_n := by
    have hd_bds := globalThresholdSeq_bounds hk hγ ht₀_pos (ht₀_le.trans (by norm_num)) (m + 1)
    have hd_pos : 0 < dVal :=
      (mul_pos (by norm_num) htn_pos).trans hd_bds.1
    have hd_lt : dVal < t_n := hd_bds.2
    have hlog_sum_ge : (3 / 4) * (-Real.log t_n) ≤ -Real.log (dVal + t_n) := by
      have hle := neg_le_neg (Real.log_le_log (by linarith) (by linarith : dVal + t_n ≤ 2 * t_n))
      rw [Real.log_mul two_pos.ne' htn_pos.ne'] at hle
      have hlog2_le : Real.log 2 ≤ (1 / 4 : ℝ) * (-Real.log t_n) := by
        have h4 : (4 : ℝ) ≤ -Real.log t_n := by linarith
        have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
        have hl2 : Real.log 2 ≤ 1 := by simpa using Real.log_le_log two_pos h2
        linarith
      linarith
    have hlog43 : Real.log (4 / 3) < 1 / 2 := by
      have h43 : (4 / 3 : ℝ) < Real.exp (1 / 2) := by
        linarith [Real.add_one_le_exp (1 / 2)]
      simpa using Real.log_lt_log (by norm_num) h43
    have hloglog_ge : L_m - 1 / 2 - Real.log γ ≤ Real.log (-Real.log (dVal + t_n)) := by
      have h34_pos : 0 < (3 / 4 : ℝ) * (-Real.log t_n) := by linarith
      have h := Real.log_le_log h34_pos hlog_sum_ge
      rw [Real.log_mul (by norm_num) hlog_tn_pos.ne'] at h
      have hinv43 : Real.log (3 / 4 : ℝ) = -Real.log (4 / 3) := by
        rw [show (3 / 4 : ℝ) = (4 / 3)⁻¹ by norm_num, Real.log_inv]
      linarith [h, hinv43, hlog43, hLm_eq]
    have hnum_ge : -τ₀ * (A_low + 1 / 2) ≤ w_n - τ₀ * L_m - 1 := by
      dsimp [A_low]
      have hτ_div : τ₀ * ((1 + C₄) / τ₀) = 1 + C₄ := mul_div_cancel₀ _ hτ₀.ne'
      change -C₄ + τ₀ * Real.log (-Real.log (dVal + t_n)) ≤ w_n at hwn
      have hmul_ll := mul_le_mul_of_nonneg_left hloglog_ge hτ₀.le
      have hrew_num : -τ₀ * (Real.log γ + (1 + C₄) / τ₀ + 1 / 2) =
          -C₄ + τ₀ * (L_m - 1 / 2 - Real.log γ) - τ₀ * L_m - 1 := by
        calc
          -τ₀ * (Real.log γ + (1 + C₄) / τ₀ + 1 / 2)
            = -τ₀ * Real.log γ - τ₀ * ((1 + C₄) / τ₀) - τ₀ * (1 / 2) := by ring
          _ = -τ₀ * Real.log γ - (1 + C₄) - τ₀ * (1 / 2) := by rw [hτ_div]
          _ = -C₄ + τ₀ * (L_m - 1 / 2 - Real.log γ) - τ₀ * L_m - 1 := by ring
      linarith
    have hb_pos : 0 < lam' ^ m := pow_pos hlam'_pos m
    have hden_pos : 0 < τ₀ * L_m * lam' ^ m := mul_pos (mul_pos hτ₀ hLm_pos) hb_pos
    rw [globalPatchTerm_def]
    calc
      -(A_low + 1 / 2) / (L_m * lam' ^ m) =
          (-τ₀ * (A_low + 1 / 2)) / (τ₀ * L_m * lam' ^ m) := by
        field_simp [hτ₀.ne', hLm_pos.ne', hb_pos.ne']
      _ ≤ (w_n - τ₀ * L_m - 1) / (τ₀ * L_m * lam' ^ m) :=
        div_le_div_of_nonneg_right hnum_ge hden_pos.le
  exact hf_succ_lt.trans_le hf_m_ge

private lemma global_collar_patch_bounds {V : Type*} {Ω : Set V}
    {d : V → ℝ} (hd_pos : ∀ z ∈ Ω, 0 < d z)
    {k : ℕ} (hk : 2 ≤ k) {δ_col t_max γ τ₀ C₄ t₀ B_req τ lam' C₅ M₁ M₂ : ℝ}
    (hγ : 1 < γ) (hτ₀ : 0 < τ₀) (hτ_pos : 0 < τ)
    (ht₀_pos : 0 < t₀) (ht₀_le_32 : t₀ ≤ 1 / 32)
    (ht₀_lt_δ : t₀ < δ_col) (ht₀_lt_tmax : t₀ < t_max)
    (hB_ge4 : 4 ≤ B_req) (hB_ge_2A : 2 * Real.log ((k : ℝ) * γ) ≤ B_req)
    (hL₀_ge5 : 5 ≤ -Real.log t₀)
    (hk_rpow : (k : ℝ) ^ τ = lam') (hlam'_gt1 : 1 < lam')
    (hC₅_def : C₅ = C₄ + 1 + τ₀ * Real.log (2 * (k : ℝ) * γ)) (hC₅_pos : 0 < C₅)
    (hM₁_def : M₁ = 2 * (2 * (k : ℝ)) ^ τ * (-Real.log t₀) ^ τ * (C₅ / τ₀))
    (hM₂_def : M₂ = ((-Real.log t₀) ^ τ / 2) * (1 / τ₀))
    (hL_gt_B : ∀ m : ℕ, B_req < Real.log (-Real.log ((globalBaseSeq k t₀ (m + 1)) ^ γ)))
    {w_fam : ℝ → V → ℝ}
    (hw_bounds : ∀ t ∈ Ioo 0 t_max, ∀ z ∈ Ω, d z < δ_col →
      -C₄ + τ₀ * Real.log (-Real.log (d z + t)) ≤ w_fam t z ∧
        w_fam t z ≤ τ₀ * Real.log (-Real.log (d z + t ^ γ)))
    {z : V} (hz : z ∈ Ω) (hdz_s0 : d z < globalThresholdSeq k γ t₀ 0) :
    -M₁ / ((-Real.log (d z)) ^ τ * Real.log (-Real.log (d z))) ≤
        annularMaxPatch d (globalThresholdSeq k γ t₀)
          (fun m w ↦ globalPatchTerm τ₀ 1 (lam' ^ m) (globalBaseSeq k t₀ (m + 1)) γ
            (w_fam (globalBaseSeq k t₀ (m + 1)) w)) z ∧
      annularMaxPatch d (globalThresholdSeq k γ t₀)
        (fun m w ↦ globalPatchTerm τ₀ 1 (lam' ^ m) (globalBaseSeq k t₀ (m + 1)) γ
          (w_fam (globalBaseSeq k t₀ (m + 1)) w)) z ≤
        -M₂ / ((-Real.log (d z)) ^ τ * Real.log (-Real.log (d z))) := by
  let s := globalThresholdSeq k γ t₀
  let f : ℕ → V → ℝ := fun m w ↦
    globalPatchTerm τ₀ 1 (lam' ^ m) (globalBaseSeq k t₀ (m + 1)) γ
      (w_fam (globalBaseSeq k t₀ (m + 1)) w)
  change -M₁ / ((-Real.log (d z)) ^ τ * Real.log (-Real.log (d z))) ≤ annularMaxPatch d s f z ∧
    annularMaxPatch d s f z ≤ -M₂ / ((-Real.log (d z)) ^ τ * Real.log (-Real.log (d z)))
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hk_gt1 : (1 : ℝ) < (k : ℝ) := by linarith
  have hlam'_pos : 0 < lam' := zero_lt_one.trans hlam'_gt1
  have ht₀_lt1 : t₀ < 1 := ht₀_le_32.trans_lt (by norm_num)
  let L₀ : ℝ := -Real.log t₀
  have hL₀_pos : 0 < L₀ := by linarith
  have hpow_rpow : ∀ m : ℕ, ((k : ℝ) ^ m) ^ τ = lam' ^ m := fun m ↦ by
    rw [← Real.rpow_natCast (k : ℝ) m, ← Real.rpow_mul hk_pos.le, mul_comm,
      Real.rpow_mul hk_pos.le, hk_rpow, Real.rpow_natCast]
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    simpa using Real.log_le_log two_pos h2
  have hs_anti := strictAnti_globalThresholdSeq hk hγ ht₀_pos (ht₀_le_32.trans (by norm_num))
  have hs_tendsto :=
    tendsto_globalThresholdSeq_atTop hk hγ ht₀_pos (ht₀_le_32.trans (by norm_num))
  have hs0_bds := globalThresholdSeq_bounds hk hγ ht₀_pos (ht₀_le_32.trans (by norm_num)) 0
  rw [globalBaseSeq_zero] at hs0_bds
  have hs0_lt_δ : s 0 < δ_col := hs0_bds.2.trans ht₀_lt_δ
  have hu_mem : ∀ m : ℕ, globalBaseSeq k t₀ (m + 1) ∈ Ioo 0 t_max := fun m ↦
    ⟨globalBaseSeq_pos ht₀_pos (m + 1),
      (globalBaseSeq_le_self hk ht₀_pos ht₀_lt1 (m + 1)).trans_lt ht₀_lt_tmax⟩
  obtain ⟨m, hlo, hhi⟩ := exists_mem_Ico_of_tendsto_zero hs_tendsto (hd_pos z hz) hdz_s0
  have hdz_col : d z < δ_col := hdz_s0.trans hs0_lt_δ
  let L_fn : ℕ → ℝ := fun j ↦ Real.log (-Real.log ((globalBaseSeq k t₀ (j + 1)) ^ γ))
  have hL_mono : ∀ j ≤ m, L_fn j ≤ L_fn m := fun j hj ↦ by
    have huj_pos : 0 < globalBaseSeq k t₀ (j + 1) := globalBaseSeq_pos ht₀_pos (j + 1)
    have hum_pos : 0 < globalBaseSeq k t₀ (m + 1) := globalBaseSeq_pos ht₀_pos (m + 1)
    have hpow_le : k ^ (j + 1) ≤ k ^ (m + 1) :=
      Nat.pow_le_pow_right (by omega) (Nat.add_le_add_right hj 1)
    have hu_le : globalBaseSeq k t₀ (m + 1) ≤ globalBaseSeq k t₀ (j + 1) :=
      pow_le_pow_of_le_one ht₀_pos.le ht₀_lt1.le hpow_le
    have hrpow_le : (globalBaseSeq k t₀ (m + 1)) ^ γ ≤ (globalBaseSeq k t₀ (j + 1)) ^ γ :=
      Real.rpow_le_rpow hum_pos.le hu_le (zero_le_one.trans hγ.le)
    have hlog_le : -Real.log ((globalBaseSeq k t₀ (j + 1)) ^ γ) ≤
        -Real.log ((globalBaseSeq k t₀ (m + 1)) ^ γ) :=
      neg_le_neg (Real.log_le_log (Real.rpow_pos_of_pos hum_pos γ) hrpow_le)
    have hlog_j_pos : 0 < -Real.log ((globalBaseSeq k t₀ (j + 1)) ^ γ) := by
      rw [Real.log_rpow huj_pos, ← mul_neg]
      exact mul_pos (zero_lt_one.trans hγ)
        (hL₀_pos.trans_le (neg_le_neg (Real.log_le_log huj_pos
          (globalBaseSeq_le_self hk ht₀_pos ht₀_lt1 (j + 1)))))
    exact Real.log_le_log hlog_j_pos hlog_le
  have hwcol_hi_m : annularMaxPatch d s f z ≤ -1 / (τ₀ * L_fn m * lam' ^ m) := by
    refine annularMaxPatch_le_of_mem_Ico hs_anti.antitone hlo hhi fun j hj ↦ ?_
    have huj_pos : 0 < globalBaseSeq k t₀ (j + 1) := globalBaseSeq_pos ht₀_pos (j + 1)
    have hujγ_pos : 0 < (globalBaseSeq k t₀ (j + 1)) ^ γ := Real.rpow_pos_of_pos huj_pos γ
    have hsum_exp : d z + (globalBaseSeq k t₀ (j + 1)) ^ γ < Real.exp (-1) := by
      have huj_le := globalBaseSeq_le_self hk ht₀_pos ht₀_lt1 (j + 1)
      have hujγ_le : (globalBaseSeq k t₀ (j + 1)) ^ γ ≤ t₀ :=
        ((Real.rpow_le_rpow_of_exponent_ge huj_pos (huj_le.trans ht₀_lt1.le) hγ.le).trans_eq
          (Real.rpow_one _)).trans huj_le
      linarith [hdz_s0, hs0_bds.2, ht₀_le_32, one_fourth_le_exp_neg_one]
    have hsum_log_gt1 : 1 < -Real.log (d z + (globalBaseSeq k t₀ (j + 1)) ^ γ) := by
      have h := Real.log_lt_log (add_pos (hd_pos z hz) hujγ_pos) hsum_exp
      rw [Real.log_exp] at h
      linarith
    have hloglog_le : Real.log (-Real.log (d z + (globalBaseSeq k t₀ (j + 1)) ^ γ)) ≤ L_fn j := by
      have hlt_sum : (globalBaseSeq k t₀ (j + 1)) ^ γ ≤ d z + (globalBaseSeq k t₀ (j + 1)) ^ γ :=
        le_add_of_nonneg_left (hd_pos z hz).le
      have hle := neg_le_neg (Real.log_le_log hujγ_pos hlt_sum)
      exact Real.log_le_log (zero_lt_one.trans hsum_log_gt1) hle
    have hwb := (hw_bounds _ (hu_mem j) z hz hdz_col).2
    have hnum_le : w_fam (globalBaseSeq k t₀ (j + 1)) z - τ₀ * L_fn j - 1 ≤ -1 := by
      have hmul := mul_le_mul_of_nonneg_left hloglog_le hτ₀.le
      linarith
    have hLj_pos : 0 < L_fn j := by linarith [hL_gt_B j, hB_ge4]
    have hden_j_pos : 0 < τ₀ * L_fn j * lam' ^ j :=
      mul_pos (mul_pos hτ₀ hLj_pos) (pow_pos hlam'_pos j)
    have hfj_le : f j z ≤ -1 / (τ₀ * L_fn j * lam' ^ j) := by
      dsimp only [f]
      rw [globalPatchTerm_def]
      exact div_le_div_of_nonneg_right hnum_le hden_j_pos.le
    have hden_le : τ₀ * L_fn j * lam' ^ j ≤ τ₀ * L_fn m * lam' ^ m :=
      mul_le_mul (mul_le_mul_of_nonneg_left (hL_mono j hj) hτ₀.le)
        (pow_le_pow_right₀ hlam'_gt1.le hj) (pow_nonneg hlam'_pos.le j)
        (mul_pos hτ₀ (hLj_pos.trans_le (hL_mono j hj))).le
    have hstep : -1 / (τ₀ * L_fn j * lam' ^ j) ≤ -1 / (τ₀ * L_fn m * lam' ^ m) := by
      rw [neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left zero_le_one hden_j_pos hden_le
    exact hfj_le.trans hstep
  have hwcol_lo_m : -C₅ / (τ₀ * L_fn m * lam' ^ m) ≤ annularMaxPatch d s f z := by
    have hum_pos : 0 < globalBaseSeq k t₀ m := globalBaseSeq_pos ht₀_pos m
    have hum1_pos : 0 < globalBaseSeq k t₀ (m + 1) := globalBaseSeq_pos ht₀_pos (m + 1)
    have hum_le := globalBaseSeq_le_self hk ht₀_pos ht₀_lt1 m
    have hdz_lt_um : d z < globalBaseSeq k t₀ m :=
      hhi.trans (globalThresholdSeq_bounds hk hγ ht₀_pos (ht₀_le_32.trans (by norm_num)) m).2
    have hum1_le_um : globalBaseSeq k t₀ (m + 1) ≤ globalBaseSeq k t₀ m := by
      rw [globalBaseSeq_succ]
      simpa only [pow_one] using
        pow_le_pow_of_le_one hum_pos.le (hum_le.trans ht₀_lt1.le) (by omega : 1 ≤ k)
    have hsum_le_2um : d z + globalBaseSeq k t₀ (m + 1) ≤ 2 * globalBaseSeq k t₀ m := by linarith
    have hlog_um_ge : L₀ ≤ -Real.log (globalBaseSeq k t₀ m) :=
      neg_le_neg (Real.log_le_log hum_pos hum_le)
    have hlog_um_pos : 0 < -Real.log (globalBaseSeq k t₀ m) := hL₀_pos.trans_le hlog_um_ge
    have hlog_sum_ge : (1 / 2) * (-Real.log (globalBaseSeq k t₀ m)) ≤
        -Real.log (d z + globalBaseSeq k t₀ (m + 1)) := by
      have hle := neg_le_neg (Real.log_le_log (add_pos (hd_pos z hz) hum1_pos) hsum_le_2um)
      rw [Real.log_mul two_pos.ne' hum_pos.ne'] at hle
      have hlog2_half : Real.log 2 ≤ (1 / 2 : ℝ) * (-Real.log (globalBaseSeq k t₀ m)) := by
        have h5 : (5 : ℝ) ≤ -Real.log (globalBaseSeq k t₀ m) := hL₀_ge5.trans hlog_um_ge
        linarith [hlog2_le1]
      linarith
    have hum1γ_log : -Real.log ((globalBaseSeq k t₀ (m + 1)) ^ γ) =
        (k : ℝ) * γ * (-Real.log (globalBaseSeq k t₀ m)) := by
      rw [globalBaseSeq_succ, ← Real.rpow_natCast _ k, ← Real.rpow_mul hum_pos.le,
        Real.log_rpow hum_pos]
      ring
    have hloglog_ge : L_fn m - Real.log (2 * (k : ℝ) * γ) ≤
        Real.log (-Real.log (d z + globalBaseSeq k t₀ (m + 1))) := by
      have hhalf_pos : 0 < (1 / 2 : ℝ) * (-Real.log (globalBaseSeq k t₀ m)) :=
        mul_pos (by norm_num) hlog_um_pos
      have h := Real.log_le_log hhalf_pos hlog_sum_ge
      have h2kγ_pos : 0 < 2 * (k : ℝ) * γ := mul_pos (mul_pos two_pos hk_pos) (zero_lt_one.trans hγ)
      have hlog_um1γ_pos : 0 < -Real.log ((globalBaseSeq k t₀ (m + 1)) ^ γ) := by
        rw [hum1γ_log]
        exact mul_pos (mul_pos hk_pos (zero_lt_one.trans hγ)) hlog_um_pos
      have hquot : (1 / 2 : ℝ) * (-Real.log (globalBaseSeq k t₀ m)) =
          (-Real.log ((globalBaseSeq k t₀ (m + 1)) ^ γ)) / (2 * (k : ℝ) * γ) := by
        rw [hum1γ_log]
        field_simp [hk_pos.ne', (zero_lt_one.trans hγ).ne']
      rw [hquot, Real.log_div hlog_um1γ_pos.ne' h2kγ_pos.ne'] at h
      exact h
    have hwb := (hw_bounds _ (hu_mem m) z hz hdz_col).1
    have hnum_ge : -C₅ ≤ w_fam (globalBaseSeq k t₀ (m + 1)) z - τ₀ * L_fn m - 1 := by
      rw [hC₅_def]
      have hmul := mul_le_mul_of_nonneg_left hloglog_ge hτ₀.le
      linarith
    have hLm_pos : 0 < L_fn m := by linarith [hL_gt_B m, hB_ge4]
    have hden_pos : 0 < τ₀ * L_fn m * lam' ^ m :=
      mul_pos (mul_pos hτ₀ hLm_pos) (pow_pos hlam'_pos m)
    have hfm_ge : -C₅ / (τ₀ * L_fn m * lam' ^ m) ≤ f m z := by
      dsimp only [f]
      rw [globalPatchTerm_def]
      exact div_le_div_of_nonneg_right hnum_ge hden_pos.le
    exact hfm_ge.trans (le_annularMaxPatch_of_mem_Ico hs_anti.antitone f le_rfl hlo hhi)
  have hb_m1 := globalThresholdSeq_bounds hk hγ ht₀_pos (ht₀_le_32.trans (by norm_num)) (m + 1)
  have hb_m0 := globalThresholdSeq_bounds hk hγ ht₀_pos (ht₀_le_32.trans (by norm_num)) m
  have hd_gt : (1 / 2) * globalBaseSeq k t₀ (m + 1) < d z := hb_m1.1.trans_le hlo
  have hd_lt : d z < globalBaseSeq k t₀ m := hhi.trans hb_m0.2
  have hlog_um : -Real.log (globalBaseSeq k t₀ m) = (k : ℝ) ^ m * L₀ := by
    dsimp [L₀]
    rw [globalBaseSeq_def, Real.log_pow]
    push_cast
    ring
  have hlog_um1 : -Real.log (globalBaseSeq k t₀ (m + 1)) = (k : ℝ) ^ (m + 1) * L₀ := by
    dsimp [L₀]
    rw [globalBaseSeq_def, Real.log_pow]
    push_cast
    ring
  have h1_le_km1 : (1 : ℝ) ≤ (k : ℝ) ^ (m + 1) := one_le_pow₀ hk_gt1.le
  have hlog_d_lo : (k : ℝ) ^ m * L₀ < -Real.log (d z) := by
    have h := neg_lt_neg (Real.log_lt_log (hd_pos z hz) hd_lt)
    rwa [hlog_um] at h
  have hlog_d_hi : -Real.log (d z) < 2 * (k : ℝ) ^ (m + 1) * L₀ := by
    have hum1_pos : 0 < globalBaseSeq k t₀ (m + 1) := globalBaseSeq_pos ht₀_pos (m + 1)
    have h := neg_lt_neg (Real.log_lt_log (mul_pos (by norm_num) hum1_pos) hd_gt)
    rw [Real.log_mul (by norm_num) hum1_pos.ne', one_div, Real.log_inv, neg_add, neg_neg,
      hlog_um1] at h
    nlinarith [h, hlog2_le1, hL₀_ge5, h1_le_km1]
  have hlog_d_pos : 0 < -Real.log (d z) :=
    (mul_pos (pow_pos hk_pos m) hL₀_pos).trans hlog_d_lo
  have hrpow_d_lo : lam' ^ m * L₀ ^ τ ≤ (-Real.log (d z)) ^ τ := by
    have h := Real.rpow_le_rpow (mul_pos (pow_pos hk_pos m) hL₀_pos).le hlog_d_lo.le hτ_pos.le
    rwa [Real.mul_rpow (pow_nonneg hk_pos.le m) hL₀_pos.le, hpow_rpow m] at h
  have hrpow_d_hi : (-Real.log (d z)) ^ τ ≤ (2 * (k : ℝ)) ^ τ * lam' ^ m * L₀ ^ τ := by
    have hrew : 2 * (k : ℝ) ^ (m + 1) * L₀ = (2 * (k : ℝ)) * ((k : ℝ) ^ m * L₀) := by
      rw [pow_succ']
      ring
    have h := Real.rpow_le_rpow hlog_d_pos.le (hrew ▸ hlog_d_hi.le) hτ_pos.le
    rw [Real.mul_rpow (by linarith) (mul_nonneg (pow_nonneg hk_pos.le m) hL₀_pos.le),
      Real.mul_rpow (pow_nonneg hk_pos.le m) hL₀_pos.le, hpow_rpow m] at h
    linarith
  have hLm_gt_B := hL_gt_B m
  have hLm_pos : 0 < L_fn m := by linarith [hB_ge4]
  have hloglog_d_lo : (1 / 2) * L_fn m < Real.log (-Real.log (d z)) := by
    have hum1_pos : 0 < globalBaseSeq k t₀ (m + 1) := globalBaseSeq_pos ht₀_pos (m + 1)
    have hlog_um1γ_pos : 0 < -Real.log ((globalBaseSeq k t₀ (m + 1)) ^ γ) := by
      rw [Real.log_rpow hum1_pos, ← mul_neg, hlog_um1]
      exact mul_pos (zero_lt_one.trans hγ) (mul_pos (pow_pos hk_pos (m + 1)) hL₀_pos)
    have hquot : (k : ℝ) ^ m * L₀ =
        (-Real.log ((globalBaseSeq k t₀ (m + 1)) ^ γ)) / ((k : ℝ) * γ) := by
      rw [Real.log_rpow hum1_pos, ← mul_neg, hlog_um1, pow_succ']
      field_simp [hk_pos.ne', (zero_lt_one.trans hγ).ne']
    have h := Real.log_lt_log (mul_pos (pow_pos hk_pos m) hL₀_pos) hlog_d_lo
    rw [hquot, Real.log_div hlog_um1γ_pos.ne' (mul_pos hk_pos (zero_lt_one.trans hγ)).ne'] at h
    have h2A : 2 * Real.log ((k : ℝ) * γ) < L_fn m := hB_ge_2A.trans_lt hLm_gt_B
    change Real.log (-Real.log ((globalBaseSeq k t₀ (m + 1)) ^ γ)) -
        Real.log ((k : ℝ) * γ) < Real.log (-Real.log (d z)) at h
    linarith
  have hloglog_d_hi : Real.log (-Real.log (d z)) < 2 * L_fn m := by
    have hum1_pos : 0 < globalBaseSeq k t₀ (m + 1) := globalBaseSeq_pos ht₀_pos (m + 1)
    have hlog_um1γ_pos : 0 < -Real.log ((globalBaseSeq k t₀ (m + 1)) ^ γ) := by
      rw [Real.log_rpow hum1_pos, ← mul_neg, hlog_um1]
      exact mul_pos (zero_lt_one.trans hγ) (mul_pos (pow_pos hk_pos (m + 1)) hL₀_pos)
    have hle : 2 * (k : ℝ) ^ (m + 1) * L₀ ≤
        2 * (-Real.log ((globalBaseSeq k t₀ (m + 1)) ^ γ)) := by
      rw [Real.log_rpow hum1_pos, ← mul_neg, hlog_um1]
      have hkm1L_pos : 0 ≤ (k : ℝ) ^ (m + 1) * L₀ :=
        mul_nonneg (pow_nonneg hk_pos.le (m + 1)) hL₀_pos.le
      have hmul := mul_le_mul_of_nonneg_right hγ.le hkm1L_pos
      linarith
    have h := Real.log_lt_log hlog_d_pos (hlog_d_hi.trans_le hle)
    rw [Real.log_mul two_pos.ne' hlog_um1γ_pos.ne'] at h
    have h4 : 4 < L_fn m := hB_ge4.trans_lt hLm_gt_B
    change Real.log (-Real.log (d z)) < Real.log 2 + L_fn m at h
    linarith [hlog2_le1]
  have hloglog_d_pos : 0 < Real.log (-Real.log (d z)) := by linarith
  have hrpow_d_pos : 0 < (-Real.log (d z)) ^ τ := Real.rpow_pos_of_pos hlog_d_pos τ
  have hprod_d_pos : 0 < (-Real.log (d z)) ^ τ * Real.log (-Real.log (d z)) :=
    mul_pos hrpow_d_pos hloglog_d_pos
  have hprod_m_pos : 0 < τ₀ * L_fn m * lam' ^ m :=
    mul_pos (mul_pos hτ₀ hLm_pos) (pow_pos hlam'_pos m)
  constructor
  · refine (?_ : -M₁ / ((-Real.log (d z)) ^ τ * Real.log (-Real.log (d z))) ≤
        -C₅ / (τ₀ * L_fn m * lam' ^ m)).trans hwcol_lo_m
    rw [neg_div, neg_div, neg_le_neg_iff, div_le_div_iff₀ hprod_m_pos hprod_d_pos]
    have hprod_hi : (-Real.log (d z)) ^ τ * Real.log (-Real.log (d z)) ≤
        2 * (2 * (k : ℝ)) ^ τ * L₀ ^ τ * (L_fn m * lam' ^ m) := by
      have hmul := mul_le_mul hrpow_d_hi hloglog_d_hi.le hloglog_d_pos.le
        (mul_pos (mul_pos (Real.rpow_pos_of_pos (by linarith) τ) (pow_pos hlam'_pos m))
          (Real.rpow_pos_of_pos hL₀_pos τ)).le
      calc
        (-Real.log (d z)) ^ τ * Real.log (-Real.log (d z))
          ≤ ((2 * (k : ℝ)) ^ τ * lam' ^ m * L₀ ^ τ) * (2 * L_fn m) := hmul
        _ = 2 * (2 * (k : ℝ)) ^ τ * L₀ ^ τ * (L_fn m * lam' ^ m) := by ring
    have hrew : M₁ * (τ₀ * L_fn m * lam' ^ m) =
        C₅ * (2 * (2 * (k : ℝ)) ^ τ * L₀ ^ τ * (L_fn m * lam' ^ m)) := by
      rw [hM₁_def, div_eq_mul_inv]
      calc
        2 * (2 * (k : ℝ)) ^ τ * L₀ ^ τ * (C₅ * τ₀⁻¹) * (τ₀ * L_fn m * lam' ^ m)
          = C₅ * (2 * (2 * (k : ℝ)) ^ τ * L₀ ^ τ * (L_fn m * lam' ^ m)) * (τ₀⁻¹ * τ₀) := by ring
        _ = C₅ * (2 * (2 * (k : ℝ)) ^ τ * L₀ ^ τ * (L_fn m * lam' ^ m)) := by
            rw [inv_mul_cancel₀ hτ₀.ne', mul_one]
    rw [hrew]
    exact mul_le_mul_of_nonneg_left hprod_hi hC₅_pos.le
  · refine hwcol_hi_m.trans ?_
    rw [neg_div, neg_div, neg_le_neg_iff, div_le_div_iff₀ hprod_d_pos hprod_m_pos]
    have hprod_lo : (L₀ ^ τ / 2) * (L_fn m * lam' ^ m) ≤
        (-Real.log (d z)) ^ τ * Real.log (-Real.log (d z)) := by
      have hmul := mul_le_mul hrpow_d_lo hloglog_d_lo.le (by linarith) hrpow_d_pos.le
      calc
        (L₀ ^ τ / 2) * (L_fn m * lam' ^ m)
          = (lam' ^ m * L₀ ^ τ) * ((1 / 2) * L_fn m) := by ring
        _ ≤ (-Real.log (d z)) ^ τ * Real.log (-Real.log (d z)) := hmul
    have hrew : M₂ * (τ₀ * L_fn m * lam' ^ m) = (L₀ ^ τ / 2) * (L_fn m * lam' ^ m) := by
      rw [hM₂_def]
      calc
        (L₀ ^ τ / 2) * (1 / τ₀) * (τ₀ * L_fn m * lam' ^ m)
          = (L₀ ^ τ / 2) * (L_fn m * lam' ^ m) * (τ₀⁻¹ * τ₀) := by rw [one_div]; ring
        _ = (L₀ ^ τ / 2) * (L_fn m * lam' ^ m) := by
            rw [inv_mul_cancel₀ hτ₀.ne', mul_one]
    rw [one_mul, hrew]
    exact hprod_lo

private lemma global_collar_extension_and_sublevels {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] {Ω : Set V} (hΩ : IsOpen Ω) {d w_col : V → ℝ}
    (hd_cont : ContinuousOn d Ω) (hd_pos : ∀ z ∈ Ω, 0 < d z)
    {δ_col δ₀ τ M₁ M₂ : ℝ}
    (hwcol_cont : ContinuousOn w_col {z ∈ Ω | d z < δ₀})
    (hwcol_psh : IsPlurisubharmonicOn (fun z ↦ (w_col z : EReal)) {z ∈ Ω | d z < δ₀})
    (hδ₀_pos : 0 < δ₀) (hδ₀_lt_δ : δ₀ < δ_col)
    (hδ₀_lt_exp2 : δ₀ < Real.exp (-2)) (hτ_pos : 0 < τ) (hM₁_pos : 0 < M₁) (hM₂_pos : 0 < M₂)
    (hwcol_bounds : ∀ z ∈ Ω, d z < δ₀ →
      -M₁ / ((-Real.log (d z)) ^ τ * Real.log (-Real.log (d z))) ≤ w_col z ∧
        w_col z ≤ -M₂ / ((-Real.log (d z)) ^ τ * Real.log (-Real.log (d z)))) :
    ∃ δ ∈ Ioo (0 : ℝ) (min δ_col (Real.exp (-2))), ∃ w : V → ℝ,
      ContinuousOn w Ω ∧ IsPlurisubharmonicOn (fun z ↦ (w z : EReal)) Ω ∧
      (∀ z ∈ Ω, w z < 0) ∧
      (∀ z ∈ Ω, d z < δ →
        -M₁ / ((-Real.log (d z)) ^ τ * Real.log (-Real.log (d z))) ≤ w z ∧
          w z ≤ -M₂ / ((-Real.log (d z)) ^ τ * Real.log (-Real.log (d z)))) ∧
      ∀ c : ℝ, c < 0 → ∃ r_c : ℝ, 0 < r_c ∧ ∀ z ∈ Ω, w z ≤ c → r_c ≤ d z := by
  let δ₁ : ℝ := δ₀ / 2
  have hδ₁_pos : 0 < δ₁ := half_pos hδ₀_pos
  have hδ₁_lt_exp2 : δ₁ < Real.exp (-2) := (half_lt_self hδ₀_pos).trans hδ₀_lt_exp2
  have hlog_δ₁_ge2 : 2 ≤ -Real.log δ₁ := by
    have h := Real.log_le_log hδ₁_pos hδ₁_lt_exp2.le
    rw [Real.log_exp] at h
    linarith
  have hloglog_δ₁_pos : 0 < Real.log (-Real.log δ₁) := Real.log_pos (by linarith)
  let P₁ : ℝ := (-Real.log δ₁) ^ τ * Real.log (-Real.log δ₁)
  have hP₁_pos : 0 < P₁ := mul_pos (Real.rpow_pos_of_pos (by linarith) τ) hloglog_δ₁_pos
  let K : ℝ := M₂ / (2 * P₁)
  have hK_pos : 0 < K := div_pos hM₂_pos (mul_pos two_pos hP₁_pos)
  have hglue_dom : ∀ z ∈ Ω, δ₁ ≤ d z → d z < δ₀ → w_col z < -K := fun z hz hge hlt ↦ by
    have hlog_le : -Real.log (d z) ≤ -Real.log δ₁ := neg_le_neg (Real.log_le_log hδ₁_pos hge)
    have hdz_exp2 : d z < Real.exp (-2) := hlt.trans hδ₀_lt_exp2
    have hlog_dz_ge2 : 2 ≤ -Real.log (d z) := by
      have h := Real.log_le_log (hd_pos z hz) hdz_exp2.le
      rw [Real.log_exp] at h
      linarith
    have hloglog_dz_pos : 0 < Real.log (-Real.log (d z)) := Real.log_pos (by linarith)
    have hrpow_dz_pos : 0 < (-Real.log (d z)) ^ τ := Real.rpow_pos_of_pos (by linarith) τ
    have hprod_dz_pos : 0 < (-Real.log (d z)) ^ τ * Real.log (-Real.log (d z)) :=
      mul_pos hrpow_dz_pos hloglog_dz_pos
    have hprod_le : (-Real.log (d z)) ^ τ * Real.log (-Real.log (d z)) ≤ P₁ :=
      mul_le_mul (Real.rpow_le_rpow (by linarith) hlog_le hτ_pos.le)
        (Real.log_le_log (by linarith) hlog_le) hloglog_dz_pos.le
        (Real.rpow_pos_of_pos (by linarith) τ).le
    have hstep1 : -M₂ / ((-Real.log (d z)) ^ τ * Real.log (-Real.log (d z))) ≤ -M₂ / P₁ := by
      rw [neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left hM₂_pos.le hprod_dz_pos hprod_le
    have hstep2 : -M₂ / P₁ < -K := by
      dsimp [K]
      rw [neg_div, neg_lt_neg_iff]
      exact div_lt_div_of_pos_left hM₂_pos hP₁_pos (by linarith)
    exact ((hwcol_bounds z hz hlt).2.trans hstep1).trans_lt hstep2
  let w := collarConstantGlue d δ₀ K w_col
  obtain ⟨hw_glob_cont, hw_glob_psh⟩ := isPlurisubharmonicOn_collarConstantGlue hΩ hd_cont
    (half_lt_self hδ₀_pos) hwcol_cont hwcol_psh hglue_dom
  have hwcol_neg : ∀ z ∈ Ω, d z < δ₀ → w_col z < 0 := fun z hz hlt ↦ by
    have hdz_exp2 : d z < Real.exp (-2) := hlt.trans hδ₀_lt_exp2
    have hlog_dz_ge2 : 2 ≤ -Real.log (d z) := by
      have h := Real.log_le_log (hd_pos z hz) hdz_exp2.le
      rw [Real.log_exp] at h
      linarith
    have hprod_pos : 0 < (-Real.log (d z)) ^ τ * Real.log (-Real.log (d z)) :=
      mul_pos (Real.rpow_pos_of_pos (by linarith) τ) (Real.log_pos (by linarith))
    exact (hwcol_bounds z hz hlt).2.trans_lt
      (by rw [neg_div]; exact neg_lt_zero.2 (div_pos hM₂_pos hprod_pos))
  have hw_glob_neg : ∀ z ∈ Ω, w z < 0 := fun z hz ↦
    collarConstantGlue_neg hK_pos (hwcol_neg z hz)
  let Q_cut : ℝ := max (Real.exp 1) ((M₁ / K) ^ τ⁻¹) + 1
  let δ : ℝ := min δ₁ (Real.exp (-Q_cut))
  have hδ_pos : 0 < δ := lt_min hδ₁_pos (Real.exp_pos _)
  have hδ_lt_min : δ < min δ_col (Real.exp (-2)) :=
    (min_le_left _ _).trans_lt (lt_min ((half_lt_self hδ₀_pos).trans hδ₀_lt_δ) hδ₁_lt_exp2)
  have hlog_prod_gt : ∀ z ∈ Ω, ∀ A : ℝ, 0 < A →
      d z < Real.exp (-(max (Real.exp 1) (A ^ τ⁻¹) + 1)) →
      A < (-Real.log (d z)) ^ τ * Real.log (-Real.log (d z)) := fun z hz A hA hde ↦ by
    have hlog_gt : max (Real.exp 1) (A ^ τ⁻¹) + 1 < -Real.log (d z) := by
      have h := Real.log_lt_log (hd_pos z hz) hde
      rw [Real.log_exp] at h
      linarith
    have hlog_gt_e : Real.exp 1 < -Real.log (d z) := by
      linarith [le_max_left (Real.exp 1) (A ^ τ⁻¹)]
    have hloglog_gt1 : 1 < Real.log (-Real.log (d z)) := by
      have h := Real.log_lt_log (Real.exp_pos 1) hlog_gt_e
      rwa [Real.log_exp] at h
    have hlog_gt_q : A ^ τ⁻¹ < -Real.log (d z) := by
      linarith [le_max_right (Real.exp 1) (A ^ τ⁻¹)]
    have hrpow_gt : A < (-Real.log (d z)) ^ τ := by
      have h := Real.rpow_lt_rpow (Real.rpow_pos_of_pos hA τ⁻¹).le hlog_gt_q hτ_pos
      rwa [← Real.rpow_mul hA.le, inv_mul_cancel₀ hτ_pos.ne', Real.rpow_one] at h
    exact hrpow_gt.trans (lt_mul_of_one_lt_right
      (Real.rpow_pos_of_pos ((Real.exp_pos 1).trans hlog_gt_e) τ) hloglog_gt1)
  have hw_eq_on_δ : ∀ z ∈ Ω, d z < δ → w z = w_col z := fun z hz hdδ ↦ by
    have hd_δ₀ : d z < δ₀ := (hdδ.trans_le (min_le_left _ _)).trans (half_lt_self hδ₀_pos)
    have hprod_gt := hlog_prod_gt z hz (M₁ / K) (div_pos hM₁_pos hK_pos)
      (hdδ.trans_le (min_le_right _ _))
    have hneg_K_le : -K ≤ -M₁ / ((-Real.log (d z)) ^ τ * Real.log (-Real.log (d z))) := by
      have hprod_pos := (div_pos hM₁_pos hK_pos).trans hprod_gt
      rw [neg_div, neg_le_neg_iff, div_le_iff₀ hprod_pos]
      have := (div_lt_iff₀ hK_pos).1 hprod_gt
      linarith
    exact collarConstantGlue_eq_of_lt_of_le hd_δ₀ (hneg_K_le.trans (hwcol_bounds z hz hd_δ₀).1)
  refine ⟨δ, ⟨hδ_pos, hδ_lt_min⟩, w, hw_glob_cont, hw_glob_psh, hw_glob_neg, ?_, ?_⟩
  · intro z hz hdδ
    rw [hw_eq_on_δ z hz hdδ]
    exact hwcol_bounds z hz ((hdδ.trans_le (min_le_left _ _)).trans (half_lt_self hδ₀_pos))
  · intro c hc
    have hmc_pos : 0 < -c := neg_pos.2 hc
    let Q_c : ℝ := max (Real.exp 1) ((M₁ / (-c)) ^ τ⁻¹) + 1
    let r_c : ℝ := min δ (Real.exp (-Q_c))
    refine ⟨r_c, lt_min hδ_pos (Real.exp_pos _), fun z hz hwc ↦ ?_⟩
    by_contra! hlt
    have hdδ : d z < δ := hlt.trans_le (min_le_left _ _)
    have hprod_gt := hlog_prod_gt z hz (M₁ / (-c)) (div_pos hM₁_pos hmc_pos)
      (hlt.trans_le (min_le_right _ _))
    have hprod_pos := (div_pos hM₁_pos hmc_pos).trans hprod_gt
    have hc_lt : c < -M₁ / ((-Real.log (d z)) ^ τ * Real.log (-Real.log (d z))) := by
      rw [neg_div, lt_neg, div_lt_iff₀ hprod_pos]
      have hmul := (div_lt_iff₀ hmc_pos).1 hprod_gt
      linarith
    have hw_ge := (hwcol_bounds z hz
      ((hdδ.trans_le (min_le_left _ _)).trans (half_lt_self hδ₀_pos))).1
    rw [← hw_eq_on_δ z hz hdδ] at hw_ge
    linarith

/-- **Global double-logarithmic sequence patching.** Let `Ω ⊆ V` be open, let `d : V → ℝ` be
continuous and positive on `Ω`, and let `w_fam t` (`0 < t < t_max`) be continuous and
plurisubharmonic on the collar `{z ∈ Ω | d z < δ_col}` satisfying
`-C₄ + τ₀ * Real.log (-Real.log (d z + t)) ≤ w_fam t z ≤ τ₀ * Real.log (-Real.log (d z + t ^ γ))`.
Then there exist `τ > 0`, `δ ∈ (0, min δ_col (Real.exp (-2)))`, `M₁, M₂ > 0`, and a continuous
strictly negative plurisubharmonic function `w : V → ℝ` on `Ω` satisfying the two-sided
double-logarithmic bound on `{z ∈ Ω | d z < δ}` and separating sublevel sets `{z ∈ Ω | w z ≤ c}`
(`c < 0`) strictly from `{d = 0}`. -/
theorem exists_globalLogLogPatch {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {Ω : Set V} (hΩ : IsOpen Ω) {d : V → ℝ} (hd_cont : ContinuousOn d Ω)
    (hd_pos : ∀ z ∈ Ω, 0 < d z) {δ_col t_max γ τ₀ C₄ : ℝ}
    (hδ_col : 0 < δ_col) (ht_max : 0 < t_max) (hγ : 1 < γ) (hτ₀ : 0 < τ₀) (hC₄ : 0 < C₄)
    {w_fam : ℝ → V → ℝ}
    (hw_cont : ∀ t ∈ Ioo 0 t_max, ContinuousOn (w_fam t) {z ∈ Ω | d z < δ_col})
    (hw_psh : ∀ t ∈ Ioo 0 t_max,
      IsPlurisubharmonicOn (fun z ↦ (w_fam t z : EReal)) {z ∈ Ω | d z < δ_col})
    (hw_bounds : ∀ t ∈ Ioo 0 t_max, ∀ z ∈ Ω, d z < δ_col →
      -C₄ + τ₀ * Real.log (-Real.log (d z + t)) ≤ w_fam t z ∧
        w_fam t z ≤ τ₀ * Real.log (-Real.log (d z + t ^ γ))) :
    ∃ τ : ℝ, 0 < τ ∧ ∃ δ ∈ Ioo (0 : ℝ) (min δ_col (Real.exp (-2))),
      ∃ M₁ : ℝ, 0 < M₁ ∧ ∃ M₂ : ℝ, 0 < M₂ ∧ ∃ w : V → ℝ,
        ContinuousOn w Ω ∧ IsPlurisubharmonicOn (fun z ↦ (w z : EReal)) Ω ∧
        (∀ z ∈ Ω, w z < 0) ∧
        (∀ z ∈ Ω, d z < δ →
          -M₁ / ((-Real.log (d z)) ^ τ * Real.log (-Real.log (d z))) ≤ w z ∧
            w z ≤ -M₂ / ((-Real.log (d z)) ^ τ * Real.log (-Real.log (d z)))) ∧
        ∀ c : ℝ, c < 0 → ∃ r_c : ℝ, 0 < r_c ∧ ∀ z ∈ Ω, w z ≤ c → r_c ≤ d z := by
  let k : ℕ := max 2 (Nat.ceil (Real.exp ((1 + C₄) / τ₀ + 2)))
  have hk : 2 ≤ k := le_max_left _ _
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hk_gt1 : (1 : ℝ) < (k : ℝ) := by linarith
  have hk_log : (1 + C₄) / τ₀ + 2 ≤ Real.log (k : ℝ) := by
    have hceil : Real.exp ((1 + C₄) / τ₀ + 2) ≤ (k : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 2 _)
    have h := Real.log_le_log (Real.exp_pos _) hceil
    rwa [Real.log_exp] at h
  let A_low : ℝ := Real.log γ + (1 + C₄) / τ₀
  have hA_low_pos : 0 < A_low := add_pos (Real.log_pos hγ) (div_pos (by linarith) hτ₀)
  let A_high : ℝ := Real.log ((k : ℝ) * γ)
  let lam' : ℝ := (A_low + 1) / (A_low + 1 / 2)
  have hlam'_gt1 : 1 < lam' := (one_lt_div (by linarith)).2 (by linarith)
  have hlam'_pos : 0 < lam' := zero_lt_one.trans hlam'_gt1
  let τ : ℝ := Real.log lam' / Real.log (k : ℝ)
  have hτ_pos : 0 < τ := div_pos (Real.log_pos hlam'_gt1) (Real.log_pos hk_gt1)
  have hk_rpow : (k : ℝ) ^ τ = lam' := by
    rw [Real.rpow_def_of_pos hk_pos, mul_comm, div_mul_cancel₀ _ (Real.log_pos hk_gt1).ne',
      Real.exp_log hlam'_pos]
  let B_req : ℝ := max (max 4 (2 * (A_low + 1) * Real.log (k : ℝ))) (2 * A_high)
  let t₀ : ℝ := min (min (δ_col / 2) (t_max / 2)) (min (1 / 32) (Real.exp (-Real.exp B_req)))
  have ht₀_pos : 0 < t₀ := lt_min (lt_min (half_pos hδ_col) (half_pos ht_max))
    (lt_min (by norm_num) (Real.exp_pos _))
  have ht₀_le_32 : t₀ ≤ 1 / 32 := (min_le_right _ _).trans (min_le_left _ _)
  have ht₀_lt1 : t₀ < 1 := ht₀_le_32.trans_lt (by norm_num)
  have ht₀_lt_δ : t₀ < δ_col :=
    ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hδ_col)
  have ht₀_lt_tmax : t₀ < t_max :=
    ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (half_lt_self ht_max)
  have ht₀_exp : Real.exp B_req ≤ -Real.log t₀ := by
    have hle : t₀ ≤ Real.exp (-Real.exp B_req) := (min_le_right _ _).trans (min_le_right _ _)
    have h := Real.log_le_log ht₀_pos hle
    rw [Real.log_exp] at h
    linarith
  let L₀ : ℝ := -Real.log t₀
  have hB_ge4 : 4 ≤ B_req := (le_max_left _ _).trans (le_max_left _ _)
  have hL₀_ge5 : 5 ≤ L₀ := by linarith [Real.add_one_le_exp B_req, ht₀_exp, hB_ge4]
  have hL₀_pos : 0 < L₀ := by linarith
  let s := globalThresholdSeq k γ t₀
  have hs_anti := strictAnti_globalThresholdSeq hk hγ ht₀_pos (ht₀_le_32.trans (by norm_num))
  have hs_tendsto :=
    tendsto_globalThresholdSeq_atTop hk hγ ht₀_pos (ht₀_le_32.trans (by norm_num))
  have hs0_bds := globalThresholdSeq_bounds hk hγ ht₀_pos (ht₀_le_32.trans (by norm_num)) 0
  rw [globalBaseSeq_zero] at hs0_bds
  have hs0_pos : 0 < s 0 := (mul_pos (by norm_num) ht₀_pos).trans hs0_bds.1
  have hs0_lt_δ : s 0 < δ_col := hs0_bds.2.trans ht₀_lt_δ
  have hs0_lt_exp2 : s 0 < Real.exp (-2) :=
    hs0_bds.2.trans (ht₀_le_32.trans_lt ((by norm_num : (1 / 32 : ℝ) < 1 / 16).trans_le
      one_sixteenth_le_exp_neg_two))
  have hu_mem : ∀ m : ℕ, globalBaseSeq k t₀ (m + 1) ∈ Ioo 0 t_max := fun m ↦
    ⟨globalBaseSeq_pos ht₀_pos (m + 1),
      (globalBaseSeq_le_self hk ht₀_pos ht₀_lt1 (m + 1)).trans_lt ht₀_lt_tmax⟩
  let f : ℕ → V → ℝ := fun m z ↦
    globalPatchTerm τ₀ 1 (lam' ^ m) (globalBaseSeq k t₀ (m + 1)) γ
      (w_fam (globalBaseSeq k t₀ (m + 1)) z)
  have hcol_sub : {z ∈ Ω | d z < s 0} ⊆ {z ∈ Ω | d z < δ_col} :=
    fun _ hz ↦ ⟨hz.1, hz.2.trans hs0_lt_δ⟩
  have hL_gt_B : ∀ m : ℕ, B_req < Real.log (-Real.log ((globalBaseSeq k t₀ (m + 1)) ^ γ)) :=
    fun m ↦ by
      have hum_pos : 0 < globalBaseSeq k t₀ (m + 1) := globalBaseSeq_pos ht₀_pos (m + 1)
      have hum_le := globalBaseSeq_le_self hk ht₀_pos ht₀_lt1 (m + 1)
      have hlog_ge : L₀ ≤ -Real.log (globalBaseSeq k t₀ (m + 1)) :=
        neg_le_neg (Real.log_le_log hum_pos hum_le)
      have hrpow_gt : Real.exp B_req < -Real.log ((globalBaseSeq k t₀ (m + 1)) ^ γ) := by
        rw [Real.log_rpow hum_pos, ← mul_neg]
        have hgt : -Real.log (globalBaseSeq k t₀ (m + 1)) <
            γ * (-Real.log (globalBaseSeq k t₀ (m + 1))) :=
          lt_mul_of_one_lt_left (hL₀_pos.trans_le hlog_ge) hγ
        linarith
      have h := Real.log_lt_log (Real.exp_pos _) hrpow_gt
      rwa [Real.log_exp] at h
  have hf_cont : ∀ m, ContinuousOn (f m) {z ∈ Ω | d z < s 0} := fun m ↦
    (((hw_cont _ (hu_mem m)).mono hcol_sub).sub continuousOn_const).sub continuousOn_const
      |>.div_const _
  have hf_psh : ∀ m,
      IsPlurisubharmonicOn (fun z ↦ (f m z : EReal)) {z ∈ Ω | d z < s 0} := fun m ↦ by
    have hLm_pos : 0 < Real.log (-Real.log ((globalBaseSeq k t₀ (m + 1)) ^ γ)) :=
      by linarith [hL_gt_B m, hB_ge4]
    have hden_pos : 0 < τ₀ * Real.log (-Real.log ((globalBaseSeq k t₀ (m + 1)) ^ γ)) * lam' ^ m :=
      mul_pos (mul_pos hτ₀ hLm_pos) (pow_pos hlam'_pos m)
    have hpsh_m := isPlurisubharmonicOn_sub_div_pos
      ((hw_psh _ (hu_mem m)).mono hcol_sub)
      (τ₀ * Real.log (-Real.log ((globalBaseSeq k t₀ (m + 1)) ^ γ)) + 1) hden_pos
    exact hpsh_m.congr fun z _ ↦ by
      dsimp only [f]
      rw [globalPatchTerm_def, sub_sub]
  have hdom : ∀ m : ℕ, ∀ z ∈ Ω, d z = s (m + 1) → f (m + 1) z < f m z := fun m z hz hdz ↦ by
    have hdz_col : d z < δ_col := by
      rw [hdz]
      exact (hs_anti (Nat.succ_pos m)).trans hs0_lt_δ
    have hb_m := hw_bounds _ (hu_mem m) z hz hdz_col
    have hb_s := hw_bounds _ (hu_mem (m + 1)) z hz hdz_col
    rw [hdz] at hb_m hb_s
    exact globalPatchTerm_transition_lt hk hγ hτ₀ hC₄ hk_log ht₀_pos ht₀_le_32
      ((Real.exp_le_exp.2 (le_max_left _ _)).trans ht₀_exp) m hb_m.1 hb_s.2
  obtain ⟨hwcol_cont, hwcol_psh⟩ := isPlurisubharmonicOn_annularMaxPatch_collar hΩ hd_cont hd_pos
    hs_anti hs_tendsto hf_cont hf_psh hdom
  let w_col := annularMaxPatch d s f
  let C₅ : ℝ := C₄ + 1 + τ₀ * Real.log (2 * (k : ℝ) * γ)
  have hC₅_pos : 0 < C₅ := by
    have hgt1 : 1 < 2 * (k : ℝ) * γ := by nlinarith
    have hpos_log : 0 < Real.log (2 * (k : ℝ) * γ) := Real.log_pos hgt1
    dsimp [C₅]
    nlinarith
  let M₁ : ℝ := 2 * (2 * (k : ℝ)) ^ τ * L₀ ^ τ * (C₅ / τ₀)
  let M₂ : ℝ := (L₀ ^ τ / 2) * (1 / τ₀)
  have hM₁_pos : 0 < M₁ := mul_pos (mul_pos (mul_pos two_pos
    (Real.rpow_pos_of_pos (by linarith) τ)) (Real.rpow_pos_of_pos hL₀_pos τ)) (div_pos hC₅_pos hτ₀)
  have hM₂_pos : 0 < M₂ :=
    mul_pos (half_pos (Real.rpow_pos_of_pos hL₀_pos τ)) (one_div_pos.2 hτ₀)
  have hwcol_bounds : ∀ z ∈ Ω, d z < s 0 →
      -M₁ / ((-Real.log (d z)) ^ τ * Real.log (-Real.log (d z))) ≤ w_col z ∧
        w_col z ≤ -M₂ / ((-Real.log (d z)) ^ τ * Real.log (-Real.log (d z))) :=
    fun z hz hdz_s0 ↦
      global_collar_patch_bounds hd_pos hk hγ hτ₀ hτ_pos ht₀_pos ht₀_le_32
        ht₀_lt_δ ht₀_lt_tmax hB_ge4 (le_max_right _ _) hL₀_ge5 hk_rpow hlam'_gt1
        rfl hC₅_pos rfl rfl hL_gt_B hw_bounds hz hdz_s0
  obtain ⟨δ, hδ_mem, w, hw_glob_cont, hw_glob_psh, hw_glob_neg, hw_bds, hsub⟩ :=
    global_collar_extension_and_sublevels hΩ hd_cont hd_pos hwcol_cont hwcol_psh
      hs0_pos hs0_lt_δ hs0_lt_exp2 hτ_pos hM₁_pos hM₂_pos hwcol_bounds
  exact ⟨τ, hτ_pos, δ, hδ_mem, M₁, hM₁_pos, M₂, hM₂_pos, w, hw_glob_cont,
    hw_glob_psh, hw_glob_neg, hw_bds, hsub⟩

/-- **Global small-inradius promotion of collar double-logarithmic bounds.** On a domain `Ω ⊆ V`
where `0 < d z ≤ δ_max < Real.exp (-1)` for all `z ∈ Ω` and `w` is bounded away from `0` and
`-∞` on `{z ∈ Ω | δ ≤ d z}`, collar double-logarithmic bounds extend to global two-sided
double-logarithmic bounds across all of `Ω`. -/
theorem exists_global_bounds_of_le_exp_neg_one {V : Type*} {Ω : Set V} {d w : V → ℝ}
    {τ δ δ_max M₁ M₂ K_lo κ_hi : ℝ}
    (hτ : 0 < τ) (hδ_pos : 0 < δ) (hδ_lt : δ < Real.exp (-1)) (hδ_max : δ_max < Real.exp (-1))
    (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) (hK_lo : 0 < K_lo) (hκ_hi : 0 < κ_hi)
    (hd_pos : ∀ z ∈ Ω, 0 < d z) (hd_max : ∀ z ∈ Ω, d z ≤ δ_max)
    (hcollar : ∀ z ∈ Ω, d z < δ →
      -M₁ / ((-Real.log (d z)) ^ τ * Real.log (-Real.log (d z))) ≤ w z ∧
        w z ≤ -M₂ / ((-Real.log (d z)) ^ τ * Real.log (-Real.log (d z))))
    (hint : ∀ z ∈ Ω, δ ≤ d z → -K_lo ≤ w z ∧ w z ≤ -κ_hi) :
    ∃ M₁' : ℝ, 0 < M₁' ∧ ∃ M₂' : ℝ, 0 < M₂' ∧ ∀ z ∈ Ω,
      -M₁' / ((-Real.log (d z)) ^ τ * Real.log (-Real.log (d z))) ≤ w z ∧
        w z ≤ -M₂' / ((-Real.log (d z)) ^ τ * Real.log (-Real.log (d z))) := by
  let δ_eff : ℝ := max δ δ_max
  have hδ_eff_pos : 0 < δ_eff := hδ_pos.trans_le (le_max_left _ _)
  have hδ_eff_lt : δ_eff < Real.exp (-1) := max_lt hδ_lt hδ_max
  have hlog_δ_gt1 : 1 < -Real.log δ := by
    have h := Real.log_lt_log hδ_pos hδ_lt
    rw [Real.log_exp] at h
    linarith
  have hlog_eff_gt1 : 1 < -Real.log δ_eff := by
    have h := Real.log_lt_log hδ_eff_pos hδ_eff_lt
    rw [Real.log_exp] at h
    linarith
  let P_δ : ℝ := (-Real.log δ) ^ τ * Real.log (-Real.log δ)
  let P_eff : ℝ := (-Real.log δ_eff) ^ τ * Real.log (-Real.log δ_eff)
  have hP_δ_pos : 0 < P_δ :=
    mul_pos (Real.rpow_pos_of_pos (zero_lt_one.trans hlog_δ_gt1) τ) (Real.log_pos hlog_δ_gt1)
  have hP_eff_pos : 0 < P_eff :=
    mul_pos (Real.rpow_pos_of_pos (zero_lt_one.trans hlog_eff_gt1) τ) (Real.log_pos hlog_eff_gt1)
  let M₁' : ℝ := max M₁ (K_lo * P_δ)
  let M₂' : ℝ := min M₂ (κ_hi * P_eff)
  refine ⟨M₁', hM₁.trans_le (le_max_left _ _), M₂', lt_min hM₂ (mul_pos hκ_hi hP_eff_pos),
    fun z hz ↦ ?_⟩
  have hdz_pos : 0 < d z := hd_pos z hz
  have hdz_eff : d z ≤ δ_eff := (hd_max z hz).trans (le_max_right _ _)
  have hlog_dz_ge : -Real.log δ_eff ≤ -Real.log (d z) :=
    neg_le_neg (Real.log_le_log hdz_pos hdz_eff)
  have hlog_dz_gt1 : 1 < -Real.log (d z) := hlog_eff_gt1.trans_le hlog_dz_ge
  have hprod_dz_pos : 0 < (-Real.log (d z)) ^ τ * Real.log (-Real.log (d z)) :=
    mul_pos (Real.rpow_pos_of_pos (zero_lt_one.trans hlog_dz_gt1) τ) (Real.log_pos hlog_dz_gt1)
  by_cases hlt : d z < δ
  · obtain ⟨hlo, hhi⟩ := hcollar z hz hlt
    constructor
    · refine (?_ : -M₁' / ((-Real.log (d z)) ^ τ * Real.log (-Real.log (d z))) ≤
          -M₁ / ((-Real.log (d z)) ^ τ * Real.log (-Real.log (d z)))).trans hlo
      rw [neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_right (le_max_left _ _) hprod_dz_pos.le
    · refine hhi.trans ?_
      rw [neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_right (min_le_left _ _) hprod_dz_pos.le
  · have hge : δ ≤ d z := le_of_not_gt hlt
    obtain ⟨hlo_int, hhi_int⟩ := hint z hz hge
    have hlog_dz_le : -Real.log (d z) ≤ -Real.log δ := neg_le_neg (Real.log_le_log hδ_pos hge)
    have hprod_le_δ : (-Real.log (d z)) ^ τ * Real.log (-Real.log (d z)) ≤ P_δ :=
      mul_le_mul (Real.rpow_le_rpow (zero_lt_one.trans hlog_dz_gt1).le hlog_dz_le hτ.le)
        (Real.log_le_log (zero_lt_one.trans hlog_dz_gt1) hlog_dz_le)
        (Real.log_pos hlog_dz_gt1).le (Real.rpow_pos_of_pos (zero_lt_one.trans hlog_δ_gt1) τ).le
    have hprod_ge_eff : P_eff ≤ (-Real.log (d z)) ^ τ * Real.log (-Real.log (d z)) :=
      mul_le_mul (Real.rpow_le_rpow (zero_lt_one.trans hlog_eff_gt1).le hlog_dz_ge hτ.le)
        (Real.log_le_log (zero_lt_one.trans hlog_eff_gt1) hlog_dz_ge)
        (Real.log_pos hlog_eff_gt1).le (Real.rpow_pos_of_pos (zero_lt_one.trans hlog_dz_gt1) τ).le
    constructor
    · refine (?_ : -M₁' / ((-Real.log (d z)) ^ τ * Real.log (-Real.log (d z))) ≤ -K_lo).trans
        hlo_int
      rw [neg_div, neg_le_neg_iff, le_div_iff₀ hprod_dz_pos]
      exact (mul_le_mul_of_nonneg_left hprod_le_δ hK_lo.le).trans (le_max_right _ _)
    · refine hhi_int.trans ?_
      rw [neg_div, neg_le_neg_iff, div_le_iff₀ hprod_dz_pos]
      exact (min_le_right _ _).trans (mul_le_mul_of_nonneg_left hprod_ge_eff hκ_hi.le)

/-- **Positivity of the log-hyperconvexity index from a collar double-logarithmic lower bound.** If
`w : V → ℝ` is continuous, strictly negative, and plurisubharmonic on `Ω` with
`-M₁ / ((-Real.log (Metric.infDist z (frontier Ω))) ^ τ *`
`Real.log (-Real.log (Metric.infDist z (frontier Ω)))) ≤ w z`
on `{z ∈ Ω | Metric.infDist z (frontier Ω) < δ}` (`0 < τ`, `0 < δ`, `0 < M₁`), and
`0 < Metric.infDist z (frontier Ω)` on `Ω`, then `IsLogHyperconvexExponent Ω τ` and
`0 < logHyperconvexityIndex Ω`. -/
theorem isLogHyperconvexExponent_of_collar_logLog_bound
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {Ω : Set V} (hd_pos : ∀ z ∈ Ω, 0 < Metric.infDist z (frontier Ω))
    {w : V → ℝ} (hw_cont : ContinuousOn w Ω)
    (hw_psh : IsPlurisubharmonicOn (fun z ↦ (w z : EReal)) Ω)
    (hw_neg : ∀ z ∈ Ω, w z < 0)
    {τ δ M₁ : ℝ} (hτ : 0 < τ) (hδ : 0 < δ) (hM₁ : 0 < M₁)
    (hcollar : ∀ z ∈ Ω, Metric.infDist z (frontier Ω) < δ →
      -M₁ / ((-Real.log (Metric.infDist z (frontier Ω))) ^ τ *
        Real.log (-Real.log (Metric.infDist z (frontier Ω)))) ≤ w z) :
    IsLogHyperconvexExponent Ω τ ∧ 0 < logHyperconvexityIndex Ω := by
  have hexp_lt1 : Real.exp (-Real.exp 1) < 1 :=
    Real.exp_lt_one_iff.2 (neg_neg_of_pos (Real.exp_pos 1))
  let δ' : ℝ := min δ (Real.exp (-Real.exp 1))
  have hδ'_pos : 0 < δ' := lt_min hδ (Real.exp_pos _)
  have hδ'_lt1 : δ' < 1 := (min_le_right _ _).trans_lt hexp_lt1
  have hexp_adm : IsLogHyperconvexExponent Ω τ := by
    rw [isLogHyperconvexExponent_iff]
    refine ⟨hτ.le, w, hw_cont, hw_psh, hw_neg, δ', ⟨hδ'_pos, hδ'_lt1⟩, M₁, hM₁, fun z hz hd' ↦ ?_⟩
    have hd_δ : Metric.infDist z (frontier Ω) < δ := hd'.trans_le (min_le_left _ _)
    have hd_ee : Metric.infDist z (frontier Ω) < Real.exp (-Real.exp 1) :=
      hd'.trans_le (min_le_right _ _)
    have hlog_gt_e : Real.exp 1 < -Real.log (Metric.infDist z (frontier Ω)) := by
      have h := Real.log_lt_log (hd_pos z hz) hd_ee
      rw [Real.log_exp] at h
      linarith
    have hlog_pos : 0 < -Real.log (Metric.infDist z (frontier Ω)) :=
      (Real.exp_pos 1).trans hlog_gt_e
    have hloglog_gt1 : 1 < Real.log (-Real.log (Metric.infDist z (frontier Ω))) := by
      have h := Real.log_lt_log (Real.exp_pos 1) hlog_gt_e
      rwa [Real.log_exp] at h
    have hrpow_pos : 0 < (-Real.log (Metric.infDist z (frontier Ω))) ^ τ :=
      Real.rpow_pos_of_pos hlog_pos τ
    have hlo := hcollar z hz hd_δ
    have hneg_w : -w z ≤ M₁ / ((-Real.log (Metric.infDist z (frontier Ω))) ^ τ *
        Real.log (-Real.log (Metric.infDist z (frontier Ω)))) := by
      rw [neg_div] at hlo
      linarith
    calc
      -w z ≤ M₁ / ((-Real.log (Metric.infDist z (frontier Ω))) ^ τ *
          Real.log (-Real.log (Metric.infDist z (frontier Ω)))) := hneg_w
      _ ≤ M₁ / (-Real.log (Metric.infDist z (frontier Ω))) ^ τ :=
        div_le_div_of_nonneg_left hM₁.le hrpow_pos
          (le_mul_of_one_le_right hrpow_pos.le hloglog_gt1.le)
      _ = M₁ * (-Real.log (Metric.infDist z (frontier Ω))) ^ (-τ) := by
        rw [div_eq_mul_inv, Real.rpow_neg hlog_pos.le]
  exact ⟨hexp_adm, logHyperconvexityIndex_pos_of_isLogHyperconvexExponent hτ hexp_adm⟩

end GlobalPatching

end Papers.arxiv_2402_05047
