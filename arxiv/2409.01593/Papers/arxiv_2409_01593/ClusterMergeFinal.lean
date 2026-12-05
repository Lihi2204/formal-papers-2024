module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ge Chen, Wei Su, Wenjun Mei, Francesco
   Bullo, "Convergence of the Heterogeneous Deffuant-Weisbuch Model: A Complete Proof and Some
   Extensions", arXiv:2409.01593, https://arxiv.org/abs/2409.01593. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2409_01593/README.md.
-/

public import Papers.arxiv_2409_01593.ClusterMerge

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Heterogeneous Deffuant-Weisbuch Model: Cluster Merging Completion (Steps 5–6)

Completes the constructive proof of Lemma `merge` (`\label{merge}`, Appendix C
`\label{proof_merge}`, Steps 5–6) in `main.tex`:
1. Iterative macro-phase contraction (`step5_to_rMin_cluster`) driving the affine coordinate
   spread below $(r_{\min} - 2\varepsilon)/r_i$ so that $\mathcal{N}^1 \cup \mathcal{N}^2$ forms
   an $r_{\min}$-cluster.
2. Greedy maximal-distance pair contraction (`greedy_step_contraction` and
   `greedy_to_eps_cluster`) reducing the diameter of an $r_{\min}$-cluster below $\varepsilon$
   within `step6Steps r μ ε` steps.
3. Full constructive cluster-merging theorem (`merge_eps_clusters`) splicing Steps 1–6 within
   `mergeTimeBound r μ ε` steps while keeping agents outside $\mathcal{N}^1 \cup \mathcal{N}^2$
   stationary.

## Main declarations

* `Papers.arxiv_2409_01593.step5_to_rMin_cluster`: Step 5 macro-phase iteration reducing
  $\mathrm{diam}(\mathcal{N}^1 \cup \mathcal{N}^2, X(T))$ to at most $r_{\min}$.
* `Papers.arxiv_2409_01593.greedy_step_contraction`: geometric diameter contraction over
  $\binom{n}{2} + 1$ greedy maximal-distance interactions inside an $r_{\min}$-cluster.
* `Papers.arxiv_2409_01593.greedy_to_eps_cluster`: Step 6 greedy diameter reduction from
  $r_{\min}$ to $\varepsilon$.
* `Papers.arxiv_2409_01593.merge_eps_clusters`: Lemma `merge`, merging two
  edge-connected disjoint $\varepsilon$-clusters within `mergeTimeBound r μ ε` steps.

## Source correspondence

`main.tex` (`arXiv:2409.01593`, Section III.A `\label{merge}` and
Appendix C `\label{proof_merge}`, Steps 5–6, equations `(\ref{ml_20})`–`(\ref{ml_25})`):
* Equations `(\ref{ml_20})`–`(\ref{ml_21})`: `step5_to_rMin_cluster`.
* Equations `(\ref{ml_21_1})`–`(\ref{ml_25})`: `greedy_step_contraction`,
  `greedy_to_eps_cluster`.
* Lemma `\label{merge}`: `merge_eps_clusters`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators
open Finset

namespace Papers.arxiv_2409_01593

/-! ### 1. Step 5: Macro-phase iteration to an $r_{\min}$-cluster -/

private noncomputable def pullCount {n d : ℕ} (r μ : Fin n → ℝ) (a b : Fin n)
    (Z : OpinionState n d) : ℕ :=
  if ‖Z b - Z a‖ ≤ r b then 1
  else 1 + Int.toNat ⌈Real.log (r b / ‖Z b - Z a‖) / Real.log (1 - μ a)⌉

private lemma pullCount_ge_one {n d : ℕ} (r μ : Fin n → ℝ) (a b : Fin n)
    (Z : OpinionState n d) : 1 ≤ pullCount r μ a b Z := by
  unfold pullCount; split_ifs <;> omega

private lemma pullCount_le_pullBound {n d : ℕ} [NeZero n] {r μ : Fin n → ℝ}
    (hr : ValidConfidence r) (hμ : ValidWeights μ) {a b : Fin n}
    {Z : OpinionState n d} (hZa : ‖Z b - Z a‖ ≤ r a) :
    pullCount r μ a b Z ≤ pullBound r μ := by
  unfold pullCount
  split_ifs with hZb
  · exact one_le_pullBound r μ
  · push Not at hZb
    rw [pullBound_def]
    refine Nat.add_le_add_left (Int.toNat_le_toNat (Int.ceil_mono ?_)) 1
    have hxy_pos : 0 < r b / ‖Z b - Z a‖ := div_pos (hr b) ((hr b).trans hZb)
    have hrMax_pos : 0 < rMax r := (rMin_pos hr).trans_le ((rMin_le r a).trans (le_rMax r a))
    have hratio : rMin r / rMax r ≤ r b / ‖Z b - Z a‖ := by
      rw [div_le_div_iff₀ hrMax_pos ((hr b).trans hZb)]
      exact mul_le_mul (rMin_le r b) (hZa.trans (le_rMax r a))
        ((hr b).trans hZb).le ((rMin_pos hr).le.trans (rMin_le r b))
    have hnum : Real.log (rMin r / rMax r) ≤ Real.log (r b / ‖Z b - Z a‖) :=
      Real.log_le_log (div_pos (rMin_pos hr) hrMax_pos) hratio
    have hnum_nonpos : Real.log (r b / ‖Z b - Z a‖) ≤ 0 := by
      rw [← Real.log_one]
      exact Real.log_le_log hxy_pos ((div_le_one ((hr b).trans hZb)).mpr hZb.le)
    have h1μa_pos : 0 < 1 - μ a := sub_pos.mpr (hμ a).2
    have h1μmin_pos : 0 < 1 - muMin μ := sub_pos.mpr ((muMin_le μ a).trans_lt (hμ a).2)
    have hden_le : Real.log (1 - μ a) ≤ Real.log (1 - muMin μ) :=
      Real.log_le_log h1μa_pos (sub_le_sub_left (muMin_le μ a) 1)
    have hden_neg : Real.log (1 - muMin μ) < 0 :=
      Real.log_neg h1μmin_pos (sub_lt_self 1 (muMin_pos hμ))
    rw [← neg_div_neg_eq (Real.log (r b / ‖Z b - Z a‖)),
      ← neg_div_neg_eq (Real.log (rMin r / rMax r)),
      div_le_div_iff₀ (neg_pos.mpr (hden_le.trans_lt hden_neg)) (neg_pos.mpr hden_neg)]
    exact mul_le_mul (neg_le_neg hnum) (neg_le_neg hden_le)
      (neg_pos.mpr hden_neg).le (neg_nonneg.mpr (hnum.trans hnum_nonpos))

/-- Exact closed-form trajectory formulas after repeatedly pulling `a` toward `b` for
`pullCount r μ a b Z` steps when `‖Z b - Z a‖ ≤ r a`. -/
private lemma pull_toward_exact {n d : ℕ} {r μ : Fin n → ℝ}
    (hr : ValidConfidence r) (hμ : ValidWeights μ) {a b : Fin n} (hab : a ≠ b)
    {Z : OpinionState n d} (hZa : ‖Z b - Z a‖ ≤ r a) :
    let t := pullCount r μ a b Z
    let Y := dwControlTraj r μ (fun _ ↦ unorderedPair a b hab) Z t
    Y a = (1 - (1 - μ a) ^ t) • Z b + (1 - μ a) ^ t • Z a ∧
    Y b = (1 - μ b * (1 - μ a) ^ (t - 1)) • Z b + (μ b * (1 - μ a) ^ (t - 1)) • Z a ∧
    ∀ k, k ≠ a → k ≠ b → Y k = Z k := by
  intro t Y
  have ht1 : 1 ≤ t := pullCount_ge_one r μ a b Z
  have h1μa_pos : 0 < 1 - μ a := sub_pos.mpr (hμ a).2
  have h1μa_lt1 : 1 - μ a < 1 := sub_lt_self 1 (hμ a).1
  have hprefix : ∀ s ≤ t - 1,
      dwControlTraj r μ (fun _ ↦ unorderedPair a b hab) Z s a =
        Z b - (1 - μ a) ^ s • (Z b - Z a) ∧
      dwControlTraj r μ (fun _ ↦ unorderedPair a b hab) Z s b = Z b := by
    intro s hs
    induction s with
    | zero => simp
    | succ s ih =>
      obtain ⟨iha, ihb⟩ := ih (Nat.le_of_succ_le hs)
      have hdiff : dwControlTraj r μ (fun _ ↦ unorderedPair a b hab) Z s b -
          dwControlTraj r μ (fun _ ↦ unorderedPair a b hab) Z s a =
          (1 - μ a) ^ s • (Z b - Z a) := by rw [iha, ihb]; module
      have hnorm : ‖dwControlTraj r μ (fun _ ↦ unorderedPair a b hab) Z s b -
          dwControlTraj r μ (fun _ ↦ unorderedPair a b hab) Z s a‖ =
          (1 - μ a) ^ s * ‖Z b - Z a‖ := by
        rw [hdiff, norm_smul, Real.norm_of_nonneg (pow_nonneg h1μa_pos.le s)]
      have hle_ra : ‖dwControlTraj r μ (fun _ ↦ unorderedPair a b hab) Z s b -
          dwControlTraj r μ (fun _ ↦ unorderedPair a b hab) Z s a‖ ≤ r a := by
        rw [hnorm]
        exact (mul_le_of_le_one_left (norm_nonneg _)
          (pow_le_one₀ h1μa_pos.le h1μa_lt1.le)).trans hZa
      have hgt_rb : ¬ (‖dwControlTraj r μ (fun _ ↦ unorderedPair a b hab) Z s a -
          dwControlTraj r μ (fun _ ↦ unorderedPair a b hab) Z s b‖ ≤ r b) := by
        rw [norm_sub_rev, hnorm]
        by_cases hZb : ‖Z b - Z a‖ ≤ r b
        · have : t = 1 := by simp [t, pullCount, hZb]
          omega
        · push Not at hZb
          intro hle_rb
          have hdist_pos : 0 < ‖Z b - Z a‖ := (hr b).trans hZb
          have hlog_le : (s : ℝ) * Real.log (1 - μ a) ≤ Real.log (r b / ‖Z b - Z a‖) := by
            rw [← Real.log_pow]
            exact Real.log_le_log (pow_pos h1μa_pos s) ((le_div_iff₀ hdist_pos).mpr hle_rb)
          have hlog_neg : Real.log (1 - μ a) < 0 := Real.log_neg h1μa_pos h1μa_lt1
          have hdiv_le : Real.log (r b / ‖Z b - Z a‖) / Real.log (1 - μ a) ≤ (s : ℝ) := by
            rw [div_le_iff_of_neg hlog_neg]; linarith
          have hceil_le : ⌈Real.log (r b / ‖Z b - Z a‖) / Real.log (1 - μ a)⌉ ≤ (s : ℤ) :=
            Int.ceil_le.mpr hdiv_le
          have ht_eq : t = 1 + Int.toNat ⌈Real.log (r b / ‖Z b - Z a‖) / Real.log (1 - μ a)⌉ := by
            simp [t, pullCount, not_le.mpr hZb]
          omega
      refine ⟨?_, ?_⟩
      · rw [dwControlTraj_succ, dwStep_unorderedPair_left,
          ite_eq_left_iff.mpr (fun h ↦ absurd hle_ra h), hdiff, iha,
          show (1 - μ a) ^ (s + 1) = (1 - μ a) ^ s - μ a * (1 - μ a) ^ s by ring]
        module
      · rw [dwControlTraj_succ, dwStep_unorderedPair_right,
          ite_eq_right_iff.mpr (fun h ↦ absurd h hgt_rb), ihb]
  obtain ⟨ha_prev, hb_prev⟩ := hprefix (t - 1) le_rfl
  have hdiff_prev : dwControlTraj r μ (fun _ ↦ unorderedPair a b hab) Z (t - 1) b -
      dwControlTraj r μ (fun _ ↦ unorderedPair a b hab) Z (t - 1) a =
      (1 - μ a) ^ (t - 1) • (Z b - Z a) := by rw [ha_prev, hb_prev]; module
  have hnorm_prev : ‖dwControlTraj r μ (fun _ ↦ unorderedPair a b hab) Z (t - 1) b -
      dwControlTraj r μ (fun _ ↦ unorderedPair a b hab) Z (t - 1) a‖ =
      (1 - μ a) ^ (t - 1) * ‖Z b - Z a‖ := by
    rw [hdiff_prev, norm_smul, Real.norm_of_nonneg (pow_nonneg h1μa_pos.le _)]
  have hle_ra_prev : ‖dwControlTraj r μ (fun _ ↦ unorderedPair a b hab) Z (t - 1) b -
      dwControlTraj r μ (fun _ ↦ unorderedPair a b hab) Z (t - 1) a‖ ≤ r a := by
    rw [hnorm_prev]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (pow_le_one₀ h1μa_pos.le h1μa_lt1.le)).trans hZa
  have hle_rb_prev : ‖dwControlTraj r μ (fun _ ↦ unorderedPair a b hab) Z (t - 1) a -
      dwControlTraj r μ (fun _ ↦ unorderedPair a b hab) Z (t - 1) b‖ ≤ r b := by
    rw [norm_sub_rev, hnorm_prev]
    by_cases hZb : ‖Z b - Z a‖ ≤ r b
    · have ht_eq : t = 1 := by simp [t, pullCount, hZb]
      simp [ht_eq, hZb]
    · push Not at hZb
      have hdist_pos : 0 < ‖Z b - Z a‖ := (hr b).trans hZb
      have ht_eq : t = 1 + Int.toNat ⌈Real.log (r b / ‖Z b - Z a‖) / Real.log (1 - μ a)⌉ := by
        simp [t, pullCount, not_le.mpr hZb]
      have hlog_neg : Real.log (1 - μ a) < 0 := Real.log_neg h1μa_pos h1μa_lt1
      have hquot_nonneg : 0 ≤ Real.log (r b / ‖Z b - Z a‖) / Real.log (1 - μ a) := by
        have hnum_neg : Real.log (r b / ‖Z b - Z a‖) < 0 :=
          Real.log_neg (div_pos (hr b) hdist_pos) ((div_lt_one hdist_pos).mpr hZb)
        rw [← neg_div_neg_eq]
        exact div_nonneg (neg_nonneg.mpr hnum_neg.le) (neg_pos.mpr hlog_neg).le
      have ht1_cast : ((t - 1 : ℕ) : ℝ) =
          (⌈Real.log (r b / ‖Z b - Z a‖) / Real.log (1 - μ a)⌉ : ℝ) := by
        have hsub : t - 1 = Int.toNat ⌈Real.log (r b / ‖Z b - Z a‖) / Real.log (1 - μ a)⌉ := by
          omega
        rw [hsub]
        exact_mod_cast Int.toNat_of_nonneg (Int.ceil_nonneg hquot_nonneg)
      have hge_quot : Real.log (r b / ‖Z b - Z a‖) / Real.log (1 - μ a) ≤ ((t - 1 : ℕ) : ℝ) := by
        rw [ht1_cast]; exact Int.le_ceil _
      have hmul_le : ((t - 1 : ℕ) : ℝ) * Real.log (1 - μ a) ≤ Real.log (r b / ‖Z b - Z a‖) := by
        have := (div_le_iff_of_neg hlog_neg).mp hge_quot; linarith
      have hpow_le : (1 - μ a) ^ (t - 1) ≤ r b / ‖Z b - Z a‖ := by
        rw [← Real.rpow_natCast (1 - μ a) (t - 1), Real.rpow_def_of_pos h1μa_pos, mul_comm]
        conv_rhs => rw [← Real.exp_log (div_pos (hr b) hdist_pos)]
        exact Real.exp_le_exp.mpr hmul_le
      exact (le_div_iff₀ hdist_pos).mp hpow_le
  have ht_succ : t = (t - 1) + 1 := (Nat.sub_add_cancel ht1).symm
  refine ⟨?_, ?_, ?_⟩
  · change dwControlTraj r μ (fun _ ↦ unorderedPair a b hab) Z t a = _
    conv_lhs => rw [ht_succ, dwControlTraj_succ]
    rw [dwStep_unorderedPair_left, ite_eq_left_iff.mpr (fun h ↦ absurd hle_ra_prev h),
      hdiff_prev, ha_prev]
    conv_rhs =>
      rw [ht_succ, show (1 - μ a) ^ ((t - 1) + 1) =
        (1 - μ a) ^ (t - 1) - μ a * (1 - μ a) ^ (t - 1) by ring]
    module
  · change dwControlTraj r μ (fun _ ↦ unorderedPair a b hab) Z t b = _
    conv_lhs => rw [ht_succ, dwControlTraj_succ]
    rw [dwStep_unorderedPair_right, ite_eq_left_iff.mpr (fun h ↦ absurd hle_rb_prev h),
      ← neg_sub, hdiff_prev, hb_prev]
    module
  · intro k hka hkb
    exact traj_outside_unchanged r μ (fun _ ↦ unorderedPair a b hab) Z {a, b}
      (fun _ m hm ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        exact (memPair_unorderedPair m a b hab).mp hm)
      (by simp [hka, hkb]) t

/-- Trajectory equivalence when replacing `v₂` by a sequence agreeing with `v₂` on `s < T₂`. -/
private lemma dwControlTraj_congr_lt {n d : ℕ} (r μ : Fin n → ℝ)
    (u₁ u₂ : ℕ → AgentPair n) (Z : OpinionState n d) (T : ℕ)
    (h : ∀ s < T, u₁ s = u₂ s) :
    dwControlTraj r μ u₁ Z T = dwControlTraj r μ u₂ Z T := by
  induction T with
  | zero => rfl
  | succ T ih =>
    rw [dwControlTraj_succ, dwControlTraj_succ, h T (Nat.lt_succ_self T),
      ih (fun s hs ↦ h s (Nat.lt_succ_of_lt hs))]

private lemma lamSpread_eq_sup'_sub_inf' {n : ℕ} {A : Finset (Fin n)} (hA : A.Nonempty)
    (lam : Fin n → ℝ) :
    lamSpread A lam = A.sup' hA lam - A.inf' hA lam := by
  have ⟨x₀, hx₀⟩ := hA
  apply le_antisymm
  · rw [lamSpread_le_iff lam
      (sub_nonneg.mpr ((Finset.inf'_le lam hx₀).trans (Finset.le_sup' lam hx₀)))]
    intro a ha b hb
    rw [abs_le]
    constructor <;> linarith [Finset.inf'_le lam ha, Finset.le_sup' lam ha,
      Finset.inf'_le lam hb, Finset.le_sup' lam hb]
  · obtain ⟨a, ha, ha_min⟩ := Finset.exists_min_image A lam hA
    obtain ⟨b, hb, hb_max⟩ := Finset.exists_max_image A lam hA
    have ha_eq : lam a = A.inf' hA lam :=
      le_antisymm (Finset.le_inf' hA lam ha_min) (Finset.inf'_le lam ha)
    have hb_eq : lam b = A.sup' hA lam :=
      le_antisymm (Finset.le_sup' lam hb) (Finset.sup'_le hA lam hb_max)
    calc A.sup' hA lam - A.inf' hA lam = lam b - lam a := by rw [ha_eq, hb_eq]
      _ ≤ |lam b - lam a| := le_abs_self _
      _ ≤ lamSpread A lam := abs_sub_le_lamSpread lam hb ha

/-- Scalar difference bound for one pull round toward the extreme agent `m`. -/
private lemma scalar_pull_diff_bound {li lm lk l'k α β c : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hc_α : c ≤ α / 2) (hc_1α : c ≤ 1 - α)
    (hli0 : 0 ≤ li) (hli1 : li ≤ 1) (hlm0 : 0 ≤ lm) (hlm1 : lm ≤ 1)
    (hlk0 : 0 ≤ lk) (hlk1 : lk ≤ 1)
    (hmax_dist : |lk - li| ≤ |lm - li|)
    (hl'k : l'k = (1 - α) * lm + α * li ∨ l'k = (1 - β) * lm + β * li ∨ l'k = lk)
    (hext : (lm ≤ li ∧ lm ≤ lk ∧ li - lm ≤ 1) ∨ (li ≤ lm ∧ lk ≤ lm ∧ lm - li ≤ 1)) :
    |l'k - ((1 - α) * lm + α * li)| ≤ 1 - c := by
  have heq : (1 - α) * lm + α * li = lm + α * (li - lm) := by ring
  rw [heq, abs_le]
  rcases hext with ⟨hmi, hmk, hdiff1⟩ | ⟨him, hkm, hdiff1⟩
  · have habs_mi : |lm - li| = li - lm := by rw [abs_of_nonpos (sub_nonpos.mpr hmi)]; ring
    have hlk_ub : lk ≤ 2 * li - lm := by
      have := (le_abs_self (lk - li)).trans (hmax_dist.trans_eq habs_mi); linarith
    have h1 : α * (li - lm) ≤ α := by nlinarith
    have hl'k_lo : lm ≤ l'k := by rcases hl'k with rfl | rfl | rfl <;> nlinarith
    have hl'k_hi1 : l'k ≤ 1 := by rcases hl'k with rfl | rfl | rfl <;> nlinarith
    have hl'k_hi2 : l'k ≤ 2 * li - lm := by rcases hl'k with rfl | rfl | rfl <;> nlinarith
    constructor
    · linarith
    · rcases le_total (li - lm) (1 / 2) with hhalf | hhalf
      · have h2 : (2 - α) * (li - lm) ≤ (2 - α) * (1 / 2) := by nlinarith
        linarith
      · have h2 : α * (1 / 2) ≤ α * (li - lm) := by nlinarith
        linarith
  · have habs_mi : |lm - li| = lm - li := abs_of_nonneg (sub_nonneg.mpr him)
    have hlk_lb : 2 * li - lm ≤ lk := by
      have := (neg_le_abs (lk - li)).trans (hmax_dist.trans_eq habs_mi); linarith
    have h1 : α * (lm - li) ≤ α := by nlinarith
    have hl'k_lo0 : 0 ≤ l'k := by rcases hl'k with rfl | rfl | rfl <;> nlinarith
    have hl'k_lo2 : 2 * li - lm ≤ l'k := by rcases hl'k with rfl | rfl | rfl <;> nlinarith
    have hl'k_hi : l'k ≤ lm := by rcases hl'k with rfl | rfl | rfl <;> nlinarith
    constructor
    · rcases le_total (lm - li) (1 / 2) with hhalf | hhalf
      · have h2 : (2 - α) * (lm - li) ≤ (2 - α) * (1 / 2) := by nlinarith
        linarith
      · have h2 : α * (1 / 2) ≤ α * (lm - li) := by nlinarith
        linarith
    · linarith

/-- One round of `one_round_step` centers `lam' i` at distance at least `ρ ^ 2 * (maxL - minL)`
from both `minL` and `maxL` whenever `lamSpread A lam > 0`. -/
private lemma one_round_recenter_endpoints {n : ℕ} {A : Finset (Fin n)} {i : Fin n} (hiA : i ∈ A)
    {lam lam' : Fin n → ℝ} {ρ : ℝ} (hρ_pos : 0 < ρ) (hρ_half : ρ ≤ 1 / 2)
    (hspread_pos : 0 < lamSpread A lam)
    (hconv : ∀ k ∈ A, ∃ a ∈ A, ∃ b ∈ A, lam a ≤ lam' k ∧ lam' k ≤ lam b)
    (h_exist : ∃ m ∈ A, ∃ α : ℝ, 2 * ρ ≤ α ∧ α ≤ 1 - 2 * ρ ∧
      lamSpread A lam / 2 ≤ |lam m - lam i| ∧
      lam' i = (1 - α) * lam m + α * lam i) :
    let hA : A.Nonempty := ⟨i, hiA⟩
    let minL := A.inf' hA lam
    let maxL := A.sup' hA lam
    (∀ l ∈ A, minL ≤ lam' l ∧ lam' l ≤ maxL) ∧
      minL + ρ ^ 2 * (maxL - minL) ≤ lam' i ∧
      lam' i ≤ maxL - ρ ^ 2 * (maxL - minL) := by
  intro hA minL maxL
  have hbounds : ∀ l ∈ A, minL ≤ lam l ∧ lam l ≤ maxL := fun l hl ↦
    ⟨Finset.inf'_le lam hl, Finset.le_sup' lam hl⟩
  have hconv' : ∀ l ∈ A, minL ≤ lam' l ∧ lam' l ≤ maxL := by
    intro l hl
    obtain ⟨a, ha, b, hb, hlo, hhi⟩ := hconv l hl
    exact ⟨(hbounds a ha).1.trans hlo, hhi.trans (hbounds b hb).2⟩
  obtain ⟨m, hmA, α, hα_ge, hα_le, hhalf, hlam'i⟩ := h_exist
  set S := maxL - minL
  have hS_eq : lamSpread A lam = S := lamSpread_eq_sup'_sub_inf' hA lam
  have hS_pos : 0 < S := hS_eq ▸ hspread_pos
  have hρ2_le : ρ ^ 2 ≤ ρ / 2 := by nlinarith
  have hρ2_le_ρ : ρ ^ 2 ≤ ρ := by nlinarith
  refine ⟨hconv', ?_, ?_⟩
  · rw [hlam'i]
    by_cases hmid : minL + S / 4 ≤ lam i
    · have h1 : (1 - α) * minL ≤ (1 - α) * lam m :=
        mul_le_mul_of_nonneg_left (hbounds m hmA).1 (by linarith)
      have h2 : α * (minL + S / 4) ≤ α * lam i :=
        mul_le_mul_of_nonneg_left hmid (by linarith)
      nlinarith
    · push Not at hmid
      have hm_ge : minL + S / 2 ≤ lam m := by
        by_contra hlt; push Not at hlt
        have habs : |lam m - lam i| < S / 2 := by
          rw [abs_lt]; constructor <;> linarith [(hbounds i hiA).1, (hbounds m hmA).1]
        linarith [hS_eq ▸ hhalf]
      have h1 : (1 - α) * (minL + S / 2) ≤ (1 - α) * lam m :=
        mul_le_mul_of_nonneg_left hm_ge (by linarith)
      have h2 : α * minL ≤ α * lam i :=
        mul_le_mul_of_nonneg_left (hbounds i hiA).1 (by linarith)
      nlinarith
  · rw [hlam'i]
    by_cases hmid : lam i ≤ maxL - S / 4
    · have h1 : (1 - α) * lam m ≤ (1 - α) * maxL :=
        mul_le_mul_of_nonneg_left (hbounds m hmA).2 (by linarith)
      have h2 : α * lam i ≤ α * (maxL - S / 4) :=
        mul_le_mul_of_nonneg_left hmid (by linarith)
      nlinarith
    · push Not at hmid
      have hm_le : lam m ≤ maxL - S / 2 := by
        by_contra hgt; push Not at hgt
        have habs : |lam m - lam i| < S / 2 := by
          rw [abs_lt]; constructor <;> linarith [(hbounds i hiA).2, (hbounds m hmA).2]
        linarith [hS_eq ▸ hhalf]
      have h1 : (1 - α) * lam m ≤ (1 - α) * (maxL - S / 2) :=
        mul_le_mul_of_nonneg_left hm_le (by linarith)
      have h2 : α * lam i ≤ α * maxL :=
        mul_le_mul_of_nonneg_left (hbounds i hiA).2 (by linarith)
      nlinarith

/-- One pull round toward the farthest agent `m ∈ A` from `i`, preserving `ValidDecomp` and
the `r i`-neighborhood around `i` while updating `lam'' i = (1 - α) * lam' m + α * lam' i`. -/
private lemma one_round_pull_recenter {n d : ℕ} [NeZero n] {r μ : Fin n → ℝ}
    (hr : ValidConfidence r) (hμ : ValidWeights μ) {ε : ℝ}
    (hε_pos : 0 < ε) (hε_le : ε ≤ epsThreshold r μ)
    {A : Finset (Fin n)} {i : Fin n} (hiA : i ∈ A)
    {x₀ v₀ : EuclideanSpace ℝ (Fin d)} (hv₀ : ‖v₀‖ ≤ r i)
    {Z' : OpinionState n d} {lam' : Fin n → ℝ} {delta' : Fin n → EuclideanSpace ℝ (Fin d)}
    (hdecp : ValidDecomp A ε x₀ v₀ Z' lam' delta')
    (hclosep : ∀ k ∈ A, ‖Z' k - Z' i‖ ≤ r i)
    (hdone : (rMin r - 2 * ε) / r i < lamSpread A lam') :
    let ρ := lambdaStepRate r μ
    let hA_ne : A.Nonempty := ⟨i, hiA⟩
    let minL := A.inf' hA_ne lam'
    let maxL := A.sup' hA_ne lam'
    ∃ (t₂ : ℕ) (v₂ : ℕ → AgentPair n)
      (lam'' : Fin n → ℝ) (delta'' : Fin n → EuclideanSpace ℝ (Fin d)),
      t₂ ≤ pullBound r μ ∧
      (∀ s < t₂, ∀ k, memPair k (v₂ s) → k ∈ A) ∧
      ValidDecomp A ε x₀ v₀ (dwControlTraj r μ v₂ Z' t₂) lam'' delta'' ∧
      (∀ k ∈ A,
        ‖dwControlTraj r μ v₂ Z' t₂ k - dwControlTraj r μ v₂ Z' t₂ i‖ ≤ r i) ∧
      (∀ l ∈ A, minL ≤ lam'' l ∧ lam'' l ≤ maxL) ∧
      minL + ρ ^ 2 * (maxL - minL) ≤ lam'' i ∧
      lam'' i ≤ maxL - ρ ^ 2 * (maxL - minL) := by
  intro ρ hA_ne minL maxL
  have hρ_pos : 0 < ρ := lambdaStepRate_pos hμ
  have hρ_half : ρ ≤ 1 / 2 := lambdaStepRate_le_half hμ
  obtain ⟨m, hmA, hm_max⟩ := Finset.exists_max_image A (fun k ↦ |lam' k - lam' i|) hA_ne
  have hspread_pos : 0 < lamSpread A lam' := by
    have hq : 0 < rMin r - 2 * ε := by linarith [eps_le_quarter_rMin hr hμ hε_le]
    exact lt_trans (div_pos hq (hr i)) hdone
  have hhalf_le : lamSpread A lam' / 2 ≤ |lam' m - lam' i| := by
    have hle : lamSpread A lam' ≤ 2 * |lam' m - lam' i| := by
      rw [lamSpread_le_iff lam' (mul_nonneg (by norm_num) (abs_nonneg _))]
      intro k hk l hl
      calc |lam' k - lam' l| ≤ |lam' k - lam' i| + |lam' l - lam' i| := by
            simpa [abs_sub_comm (lam' i)] using abs_sub_le (lam' k) (lam' i) (lam' l)
        _ ≤ |lam' m - lam' i| + |lam' m - lam' i| := add_le_add (hm_max k hk) (hm_max l hl)
        _ = 2 * |lam' m - lam' i| := by ring
    linarith
  have hmi : m ≠ i := by
    intro h_eq; subst h_eq; simp only [sub_self, abs_zero] at hhalf_le; linarith
  let t₂ := pullCount r μ i m Z'
  let v₂ : ℕ → AgentPair n := fun _ ↦ unorderedPair i m hmi.symm
  let Z'' := dwControlTraj r μ v₂ Z' t₂
  obtain ⟨hZ''i, hZ''m, hZ''other⟩ := pull_toward_exact hr hμ hmi.symm (hclosep m hmA)
  let α : ℝ := (1 - μ i) ^ t₂
  let β : ℝ := μ m * (1 - μ i) ^ (t₂ - 1)
  let lam'' : Fin n → ℝ := fun k ↦
    if k = i then (1 - α) * lam' m + α * lam' i
    else if k = m then (1 - β) * lam' m + β * lam' i
    else lam' k
  let delta'' : Fin n → EuclideanSpace ℝ (Fin d) := fun k ↦
    if k = i then (1 - α) • delta' m + α • delta' i
    else if k = m then (1 - β) • delta' m + β • delta' i
    else delta' k
  have ht1 : 1 ≤ t₂ := pullCount_ge_one r μ i m Z'
  have ht_le : t₂ ≤ pullBound r μ := pullCount_le_pullBound hr hμ (hclosep m hmA)
  have h1μi_pos : 0 < 1 - μ i := sub_pos.mpr (hμ i).2
  have h1μi_lt1 : 1 - μ i < 1 := sub_lt_self 1 (hμ i).1
  have hα_pos : 0 < α := pow_pos h1μi_pos t₂
  have hα_lt1 : α < 1 := pow_lt_one₀ h1μi_pos.le h1μi_lt1 (by omega)
  have hβ_pos : 0 < β := mul_pos (hμ m).1 (pow_pos h1μi_pos _)
  have hβ_lt1 : β < 1 := by
    have : (1 - μ i) ^ (t₂ - 1) ≤ 1 := pow_le_one₀ h1μi_pos.le h1μi_lt1.le
    nlinarith [(hμ m).1, (hμ m).2]
  have hα_ge : 2 * ρ ≤ α := by
    have h1 : 0 < 1 - muMax μ := sub_pos.mpr (muMax_lt_one hμ)
    have h2 : (1 - muMax μ) ^ pullBound r μ ≤ α :=
      (pow_le_pow_left₀ h1.le (sub_le_sub_left (le_muMax μ i) 1) _).trans
        (pow_le_pow_of_le_one h1μi_pos.le h1μi_lt1.le ht_le)
    have h3 : muMin μ ≤ 1 := (muMin_le μ i).trans (hμ i).2.le
    dsimp only [ρ]
    rw [lambdaStepRate_def]
    nlinarith [pow_nonneg h1.le (pullBound r μ)]
  have hα_le : α ≤ 1 - 2 * ρ := by
    let i₀ : Fin n := ⟨0, NeZero.pos n⟩
    have h1 : α ≤ 1 - μ i :=
      (pow_le_pow_of_le_one h1μi_pos.le h1μi_lt1.le ht1).trans_eq (pow_one _)
    have h2 : muMin μ ≤ μ i := muMin_le μ i
    have h3 : (1 - muMax μ) ^ pullBound r μ ≤ 1 :=
      pow_le_one₀ (sub_nonneg.mpr (muMax_lt_one hμ).le)
        (sub_le_self 1 ((muMin_pos hμ).le.trans ((muMin_le μ i₀).trans (le_muMax μ i₀))))
    dsimp only [ρ]
    rw [lambdaStepRate_def]
    nlinarith [muMin_pos hμ]
  obtain ⟨hrep, hdel, hlam01⟩ := hdecp
  have hdec'' : ValidDecomp A ε x₀ v₀ Z'' lam'' delta'' := by
    refine ⟨?_, ?_, ?_⟩
    · intro k hk
      by_cases hki : k = i
      · rw [hki]; simp only [lam'', delta'', ↓reduceIte]; dsimp only [Z'', v₂]; rw [hZ''i]
        calc (1 - α) • Z' m + α • Z' i - x₀
            = (1 - α) • (Z' m - x₀) + α • (Z' i - x₀) := by module
          _ = (1 - α) • (lam' m • v₀ + delta' m) + α • (lam' i • v₀ + delta' i) := by
              rw [hrep m hmA, hrep i hiA]
          _ = ((1 - α) * lam' m + α * lam' i) • v₀ + ((1 - α) • delta' m + α • delta' i) := by
              module
      · by_cases hkm : k = m
        · rw [hkm]; simp only [lam'', delta'', hmi, ↓reduceIte]; dsimp only [Z'', v₂]; rw [hZ''m]
          calc (1 - β) • Z' m + β • Z' i - x₀
              = (1 - β) • (Z' m - x₀) + β • (Z' i - x₀) := by module
            _ = (1 - β) • (lam' m • v₀ + delta' m) + β • (lam' i • v₀ + delta' i) := by
                rw [hrep m hmA, hrep i hiA]
            _ = ((1 - β) * lam' m + β * lam' i) • v₀ + ((1 - β) • delta' m + β • delta' i) := by
                module
        · simp only [lam'', delta'', hki, hkm, ↓reduceIte]; dsimp only [Z'', v₂]
          rw [hZ''other k hki hkm]; exact hrep k hk
    · intro k hk
      simp only [delta'']
      split_ifs with hki hkm
      · calc ‖(1 - α) • delta' m + α • delta' i‖
            ≤ ‖(1 - α) • delta' m‖ + ‖α • delta' i‖ := norm_add_le _ _
          _ = (1 - α) * ‖delta' m‖ + α * ‖delta' i‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
                Real.norm_of_nonneg hα_pos.le]
          _ ≤ (1 - α) * ε + α * ε := add_le_add
              (mul_le_mul_of_nonneg_left (hdel m hmA) (by linarith))
              (mul_le_mul_of_nonneg_left (hdel i hiA) hα_pos.le)
          _ = ε := by ring
      · calc ‖(1 - β) • delta' m + β • delta' i‖
            ≤ ‖(1 - β) • delta' m‖ + ‖β • delta' i‖ := norm_add_le _ _
          _ = (1 - β) * ‖delta' m‖ + β * ‖delta' i‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
                Real.norm_of_nonneg hβ_pos.le]
          _ ≤ (1 - β) * ε + β * ε := add_le_add
              (mul_le_mul_of_nonneg_left (hdel m hmA) (by linarith))
              (mul_le_mul_of_nonneg_left (hdel i hiA) hβ_pos.le)
          _ = ε := by ring
      · exact hdel k hk
    · intro k hk
      simp only [lam'']
      split_ifs with hki hkm
      · exact ⟨by nlinarith [(hlam01 m hmA).1, (hlam01 i hiA).1],
          by nlinarith [(hlam01 m hmA).2, (hlam01 i hiA).2]⟩
      · exact ⟨by nlinarith [(hlam01 m hmA).1, (hlam01 i hiA).1],
          by nlinarith [(hlam01 m hmA).2, (hlam01 i hiA).2]⟩
      · exact hlam01 k hk
  have hclose'' : ∀ k ∈ A, ‖Z'' k - Z'' i‖ ≤ r i := by
    intro k hk
    obtain ⟨hrep'', hdel'', _⟩ := hdec''
    have hdiff : Z'' k - Z'' i = (lam'' k - lam'' i) • v₀ + (delta'' k - delta'' i) := by
      calc Z'' k - Z'' i = (Z'' k - x₀) - (Z'' i - x₀) := by abel
        _ = (lam'' k • v₀ + delta'' k) - (lam'' i • v₀ + delta'' i) := by
            rw [hrep'' k hk, hrep'' i hiA]
        _ = (lam'' k - lam'' i) • v₀ + (delta'' k - delta'' i) := by module
    have hlam_diff : |lam'' k - lam'' i| ≤ 1 - 2 * ε / r i := by
      have hα_eps : 2 * ε / r i ≤ α / 2 := by
        have h1 : ε ≤ (r i / 4) *
            (1 - μ i) ^ (1 + Int.toNat ⌈Real.log (rMin r / r i) / Real.log (1 - μ i)⌉) :=
          hε_le.trans (epsThreshold_le_part1 r μ i)
        have h2 :
            (1 - μ i) ^ (1 + Int.toNat ⌈Real.log (rMin r / r i) / Real.log (1 - μ i)⌉) ≤ α := by
          refine pow_le_pow_of_le_one h1μi_pos.le h1μi_lt1.le ?_
          dsimp only [α, t₂]; unfold pullCount
          split_ifs with hZb
          · omega
          · push Not at hZb
            refine Nat.add_le_add_left (Int.toNat_le_toNat (Int.ceil_mono ?_)) 1
            have hlog_neg : Real.log (1 - μ i) < 0 := Real.log_neg h1μi_pos h1μi_lt1
            have hnum : Real.log (rMin r / r i) ≤ Real.log (r m / ‖Z' m - Z' i‖) := by
              refine Real.log_le_log (div_pos (rMin_pos hr) (hr i)) ?_
              rw [div_le_div_iff₀ (hr i) ((hr m).trans hZb)]
              exact mul_le_mul (rMin_le r m) (hclosep m hmA) (norm_nonneg _) (hr m).le
            rw [← neg_div_neg_eq (Real.log (rMin r / r i)),
              ← neg_div_neg_eq (Real.log (r m / ‖Z' m - Z' i‖))]
            exact div_le_div_of_nonneg_right (neg_le_neg hnum) (neg_pos.mpr hlog_neg).le
        rw [div_le_iff₀ (hr i)]; nlinarith [hr i]
      have h1α_eps : 2 * ε / r i ≤ 1 - α := by
        have h1 : ε ≤ μ i * r i / 2 := hε_le.trans (epsThreshold_le_part2 r μ i)
        have h2 : α ≤ 1 - μ i :=
          (pow_le_pow_of_le_one h1μi_pos.le h1μi_lt1.le ht1).trans_eq (pow_one _)
        rw [div_le_iff₀ (hr i)]; nlinarith [hr i]
      have hspread_le1 : lamSpread A lam' ≤ 1 := by
        rw [lamSpread_le_iff lam' zero_le_one]
        intro a ha b hb; rw [abs_le]
        constructor <;>
          linarith [(hlam01 a ha).1, (hlam01 a ha).2, (hlam01 b hb).1, (hlam01 b hb).2]
      have hm_ext : (∀ l ∈ A, lam' m ≤ lam' l) ∨ (∀ l ∈ A, lam' l ≤ lam' m) := by
        rcases le_total (lam' m) (lam' i) with hle | hge
        · left; intro l hl
          have h1 : lam' i - lam' l ≤ |lam' m - lam' i| :=
            (le_abs_self _).trans ((abs_sub_comm _ _).trans_le (hm_max l hl))
          rw [abs_of_nonpos (sub_nonpos.mpr hle)] at h1; linarith
        · right; intro l hl
          have h1 : lam' l - lam' i ≤ |lam' m - lam' i| := (le_abs_self _).trans (hm_max l hl)
          rw [abs_of_nonneg (sub_nonneg.mpr hge)] at h1; linarith
      have hlam''i : lam'' i = (1 - α) * lam' m + α * lam' i := by simp [lam'']
      rw [hlam''i]
      refine scalar_pull_diff_bound hα_pos hα_lt1 hβ_pos hβ_lt1 hα_eps h1α_eps
        (hlam01 i hiA).1 (hlam01 i hiA).2 (hlam01 m hmA).1 (hlam01 m hmA).2
        (hlam01 k hk).1 (hlam01 k hk).2 (hm_max k hk) ?_ ?_
      · simp only [lam'']; split_ifs
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      · rcases hm_ext with hmin | hmax
        · exact Or.inl ⟨hmin i hiA, hmin k hk,
            (le_abs_self _).trans ((abs_sub_le_lamSpread lam' hiA hmA).trans hspread_le1)⟩
        · exact Or.inr ⟨hmax i hiA, hmax k hk,
            (le_abs_self _).trans ((abs_sub_le_lamSpread lam' hmA hiA).trans hspread_le1)⟩
    calc ‖Z'' k - Z'' i‖
        ≤ ‖(lam'' k - lam'' i) • v₀‖ + ‖delta'' k - delta'' i‖ := by
          rw [hdiff]; exact norm_add_le _ _
      _ ≤ |lam'' k - lam'' i| * ‖v₀‖ + (‖delta'' k‖ + ‖delta'' i‖) := by
          rw [norm_smul, Real.norm_eq_abs]; exact add_le_add le_rfl (norm_sub_le _ _)
      _ ≤ (1 - 2 * ε / r i) * r i + (ε + ε) :=
          add_le_add (mul_le_mul hlam_diff hv₀ (norm_nonneg _) ((abs_nonneg _).trans hlam_diff))
            (add_le_add (hdel'' k hk) (hdel'' i hiA))
      _ = r i := by field_simp [(hr i).ne']; ring
  have hconv'' : ∀ k ∈ A, ∃ a ∈ A, ∃ b ∈ A, lam' a ≤ lam'' k ∧ lam'' k ≤ lam' b := by
    intro k hk
    obtain ⟨L, hLA, hL⟩ := Finset.exists_min_image A lam' hA_ne
    obtain ⟨U, hUA, hU⟩ := Finset.exists_max_image A lam' hA_ne
    refine ⟨L, hLA, U, hUA, ?_, ?_⟩
    · simp only [lam'']; split_ifs <;> nlinarith [hL m hmA, hL i hiA, hL k hk]
    · simp only [lam'']; split_ifs <;> nlinarith [hU m hmA, hU i hiA, hU k hk]
  have hlam''i : lam'' i = (1 - α) * lam' m + α * lam' i := by simp [lam'']
  obtain ⟨hLU₁, hi₁_lo, hi₁_hi⟩ :=
    one_round_recenter_endpoints hiA hρ_pos hρ_half hspread_pos hconv''
      ⟨m, hmA, α, hα_ge, hα_le, hhalf_le, hlam''i⟩
  refine ⟨t₂, v₂, lam'', delta'', ht_le, ?_, hdec'', hclose'', hLU₁, hi₁_lo, hi₁_hi⟩
  intro s _ k hk
  simp only [v₂, memPair_unorderedPair] at hk
  rcases hk with rfl | rfl <;> assumption

/-- Single macro-phase of at most `n` rounds (`≤ n * pullBound r μ` steps) that either achieves
`lamSpread A lam' ≤ (rMin r - 2 * ε) / r i` or produces a new bounding interval `[L₁, U₁]` of
width `U₁ - L₁ ≤ (1 - ρ ^ 3) * (U₀ - L₀)` with `lam' i` centered by `ρ ^ 2 * (U₁ - L₁)`. -/
private lemma macro_phase_recenter {n d : ℕ} [NeZero n] {r μ : Fin n → ℝ}
    (hr : ValidConfidence r) (hμ : ValidWeights μ) {ε : ℝ}
    (hε_pos : 0 < ε) (hε_le : ε ≤ epsThreshold r μ)
    {A : Finset (Fin n)} {i : Fin n} (hiA : i ∈ A) (e₀ : AgentPair n)
    (he₀1 : e₀.1.1 ∈ A) (he₀2 : e₀.1.2 ∈ A)
    {x₀ v₀ : EuclideanSpace ℝ (Fin d)} (hv₀ : ‖v₀‖ ≤ r i)
    {Z : OpinionState n d} {lam : Fin n → ℝ} {delta : Fin n → EuclideanSpace ℝ (Fin d)}
    (hdec : ValidDecomp A ε x₀ v₀ Z lam delta)
    (hclose : ∀ k ∈ A, ‖Z k - Z i‖ ≤ r i)
    {L₀ U₀ : ℝ} (hLU : ∀ l ∈ A, L₀ ≤ lam l ∧ lam l ≤ U₀)
    (hi_lo : L₀ + lambdaStepRate r μ ^ 2 * (U₀ - L₀) ≤ lam i)
    (hi_hi : lam i ≤ U₀ - lambdaStepRate r μ ^ 2 * (U₀ - L₀)) :
    let ρ := lambdaStepRate r μ
    ∃ (T_p : ℕ) (v_p : ℕ → AgentPair n)
      (lam' : Fin n → ℝ) (delta' : Fin n → EuclideanSpace ℝ (Fin d)),
      T_p ≤ n * pullBound r μ ∧
      (∀ s < T_p, ∀ k, memPair k (v_p s) → k ∈ A) ∧
      ValidDecomp A ε x₀ v₀ (dwControlTraj r μ v_p Z T_p) lam' delta' ∧
      (∀ k ∈ A, ‖dwControlTraj r μ v_p Z T_p k - dwControlTraj r μ v_p Z T_p i‖ ≤ r i) ∧
      (lamSpread A lam' ≤ (rMin r - 2 * ε) / r i ∨
        ∃ L₁ U₁ : ℝ,
          (∀ l ∈ A, L₁ ≤ lam' l ∧ lam' l ≤ U₁) ∧
          U₁ - L₁ ≤ (1 - ρ ^ 3) * (U₀ - L₀) ∧
          L₁ + ρ ^ 2 * (U₁ - L₁) ≤ lam' i ∧
          lam' i ≤ U₁ - ρ ^ 2 * (U₁ - L₁)) := by
  intro ρ
  have hρ_pos : 0 < ρ := lambdaStepRate_pos hμ
  have hρ_half : ρ ≤ 1 / 2 := lambdaStepRate_le_half hμ
  have hD₀_nonneg : 0 ≤ U₀ - L₀ := by linarith [hLU i hiA]
  have hρ_cu_le_sq : ρ ^ 3 ≤ ρ ^ 2 := by nlinarith [sq_nonneg ρ]
  have he₀_mem : ∀ k, memPair k e₀ → k ∈ A := fun k hk ↦ by
    rcases (memPair_iff k e₀).mp hk with rfl | rfl <;> assumption
  let I := fun f : Fin n → ℝ ↦
    A.filter fun k ↦ L₀ + ρ ^ 3 * (U₀ - L₀) ≤ f k ∧ f k ≤ U₀ - ρ ^ 3 * (U₀ - L₀)
  have hi_in_I : i ∈ I lam := by
    simp only [I, Finset.mem_filter]; refine ⟨hiA, ?_, ?_⟩ <;> nlinarith
  have h_ind : ∀ m : ℕ, ∃ (T_p : ℕ) (v_p : ℕ → AgentPair n)
      (lam' : Fin n → ℝ) (delta' : Fin n → EuclideanSpace ℝ (Fin d)),
      T_p ≤ m * pullBound r μ ∧
      (∀ s < T_p, ∀ k, memPair k (v_p s) → k ∈ A) ∧
      ValidDecomp A ε x₀ v₀ (dwControlTraj r μ v_p Z T_p) lam' delta' ∧
      (∀ k ∈ A, ‖dwControlTraj r μ v_p Z T_p k - dwControlTraj r μ v_p Z T_p i‖ ≤ r i) ∧
      (∀ l ∈ A, L₀ ≤ lam' l ∧ lam' l ≤ U₀) ∧
      L₀ + ρ ^ 2 * (U₀ - L₀) ≤ lam' i ∧ lam' i ≤ U₀ - ρ ^ 2 * (U₀ - L₀) ∧
      (lamSpread A lam' ≤ (rMin r - 2 * ε) / r i ∨
        lamSpread A lam' ≤ (1 - ρ ^ 3) * (U₀ - L₀) ∨
        1 + m ≤ (I lam').card) := by
    intro m
    induction m with
    | zero =>
      refine ⟨0, fun _ ↦ e₀, lam, delta, Nat.zero_le _,
        fun s hs ↦ absurd hs (Nat.not_lt_zero s), hdec, hclose, hLU, hi_lo, hi_hi,
        Or.inr (Or.inr ?_)⟩
      simpa using Finset.card_pos.mpr ⟨i, hi_in_I⟩
    | succ m ih =>
      obtain ⟨T₁, v₁, lam₁, delta₁, hT₁, hv₁, hdec₁, hclose₁, hLU₁, hi₁_lo, hi₁_hi, hstat⟩ := ih
      rcases hstat with hdone | hshrink | hcard
      · exact ⟨T₁, v₁, lam₁, delta₁, hT₁.trans (Nat.mul_le_mul_right _ (Nat.le_succ m)),
          hv₁, hdec₁, hclose₁, hLU₁, hi₁_lo, hi₁_hi, Or.inl hdone⟩
      · exact ⟨T₁, v₁, lam₁, delta₁, hT₁.trans (Nat.mul_le_mul_right _ (Nat.le_succ m)),
          hv₁, hdec₁, hclose₁, hLU₁, hi₁_lo, hi₁_hi, Or.inr (Or.inl hshrink)⟩
      · by_cases hdone : lamSpread A lam₁ ≤ (rMin r - 2 * ε) / r i
        · exact ⟨T₁, v₁, lam₁, delta₁, hT₁.trans (Nat.mul_le_mul_right _ (Nat.le_succ m)),
            hv₁, hdec₁, hclose₁, hLU₁, hi₁_lo, hi₁_hi, Or.inl hdone⟩
        · by_cases hshrink : lamSpread A lam₁ ≤ (1 - ρ ^ 3) * (U₀ - L₀)
          · exact ⟨T₁, v₁, lam₁, delta₁, hT₁.trans (Nat.mul_le_mul_right _ (Nat.le_succ m)),
              hv₁, hdec₁, hclose₁, hLU₁, hi₁_lo, hi₁_hi, Or.inr (Or.inl hshrink)⟩
          · push Not at hdone hshrink
            obtain ⟨t₂, v₂, lam₂, delta₂, _, ht₂, hv₂, hdec₂, hclose₂, hLU₂_ex, hI_step⟩ :=
              one_round_step hr hμ hε_pos hε_le hiA hv₀ hdec₁ hclose₁ hdone
            obtain ⟨hi₂_lo, hi₂_hi, hcard_lt⟩ := hI_step hLU₁ hshrink hi₁_lo hi₁_hi
            let v₂' : ℕ → AgentPair n := fun s ↦ if s < t₂ then v₂ s else e₀
            have hv₂'_all : ∀ s, ∀ k, memPair k (v₂' s) → k ∈ A := fun s k hk ↦ by
              dsimp only [v₂'] at hk; split_ifs at hk with hst
              · exact hv₂ s hst k hk
              · exact he₀_mem k hk
            have htraj₂ : dwControlTraj r μ v₂' (dwControlTraj r μ v₁ Z T₁) t₂ =
                dwControlTraj r μ v₂ (dwControlTraj r μ v₁ Z T₁) t₂ :=
              dwControlTraj_congr_lt r μ v₂' v₂ _ t₂
                (fun s hs ↦ ite_eq_left_iff.mpr fun h ↦ absurd hs h)
            refine ⟨T₁ + t₂, spliceCtrl T₁ v₁ v₂', lam₂, delta₂, ?_, ?_, ?_, ?_, ?_,
              hi₂_lo, hi₂_hi, ?_⟩
            · calc T₁ + t₂ ≤ m * pullBound r μ + pullBound r μ := Nat.add_le_add hT₁ ht₂
                _ = (m + 1) * pullBound r μ := by ring
            · intro s hs k hk
              exact memPair_spliceCtrl T₁ (fun t ht m hm ↦ hv₁ t ht m hm) hv₂'_all s k hk
            · rw [dwControlTraj_spliceCtrl_add, htraj₂]; exact hdec₂
            · intro k hk; rw [dwControlTraj_spliceCtrl_add, htraj₂]; exact hclose₂ k hk
            · intro l hl
              obtain ⟨a, ha, b, hb, ha_le, hb_le⟩ := hLU₂_ex l hl
              exact ⟨(hLU₁ a ha).1.trans ha_le, hb_le.trans (hLU₁ b hb).2⟩
            · exact Or.inr (Or.inr (Nat.succ_le_of_lt (hcard.trans_lt hcard_lt)))
  obtain ⟨T_p, v_p, lam', delta', hTp, hvp, hdecp, hclosep, _, _, _, hstat⟩ := h_ind (n - 1)
  have hn_pos : 1 ≤ n := NeZero.pos n
  have hshrink_or_done :
      lamSpread A lam' ≤ (rMin r - 2 * ε) / r i ∨
        lamSpread A lam' ≤ (1 - ρ ^ 3) * (U₀ - L₀) := by
    rcases hstat with hdone | hshrink | hcard
    · exact Or.inl hdone
    · exact Or.inr hshrink
    · have hAn : A.card ≤ n := by simpa using Finset.card_le_univ A
      have hsub : I lam' ⊆ A := Finset.filter_subset _ _
      have hle : (I lam').card ≤ n := (Finset.card_le_card hsub).trans hAn
      have heq : I lam' = A := Finset.eq_of_subset_of_card_le hsub (by omega)
      have hAll : ∀ k ∈ A, k ∈ I lam' := fun k hk ↦ heq ▸ hk
      have h1_2ρ3 : 0 ≤ 1 - 2 * ρ ^ 3 := by nlinarith
      refine Or.inr ?_
      calc lamSpread A lam' ≤ (1 - 2 * ρ ^ 3) * (U₀ - L₀) := by
            rw [lamSpread_le_iff lam' (mul_nonneg h1_2ρ3 hD₀_nonneg)]
            intro a ha b hb
            have haI := hAll a ha; have hbI := hAll b hb
            simp only [I, Finset.mem_filter] at haI hbI
            rw [abs_le]; constructor <;> nlinarith
        _ ≤ (1 - ρ ^ 3) * (U₀ - L₀) := mul_le_mul_of_nonneg_right (by nlinarith) hD₀_nonneg
  rcases hshrink_or_done with hdone | hshrink
  · exact ⟨T_p, v_p, lam', delta',
      hTp.trans (Nat.mul_le_mul_right _ (Nat.sub_le n 1)), hvp, hdecp, hclosep, Or.inl hdone⟩
  · by_cases hdone : lamSpread A lam' ≤ (rMin r - 2 * ε) / r i
    · exact ⟨T_p, v_p, lam', delta',
        hTp.trans (Nat.mul_le_mul_right _ (Nat.sub_le n 1)), hvp, hdecp, hclosep, Or.inl hdone⟩
    · push Not at hdone
      set Z' := dwControlTraj r μ v_p Z T_p
      obtain ⟨t₂, v₂, lam'', delta'', ht₂, hv₂, hdec'', hclose'', hLU₁, hi₁_lo, hi₁_hi⟩ :=
        one_round_pull_recenter hr hμ hε_pos hε_le hiA hv₀ hdecp hclosep hdone
      have hA_ne : A.Nonempty := ⟨i, hiA⟩
      have hwidth : A.sup' hA_ne lam' - A.inf' hA_ne lam' ≤ (1 - ρ ^ 3) * (U₀ - L₀) := by
        rw [← lamSpread_eq_sup'_sub_inf' hA_ne lam']; exact hshrink
      let v₂' : ℕ → AgentPair n := fun s ↦ if s < t₂ then v₂ s else e₀
      have hv₂'_all : ∀ s, ∀ k, memPair k (v₂' s) → k ∈ A := fun s k hk ↦ by
        dsimp only [v₂'] at hk; split_ifs at hk with hst
        · exact hv₂ s hst k hk
        · exact he₀_mem k hk
      have htraj₂ : dwControlTraj r μ v₂' Z' t₂ = dwControlTraj r μ v₂ Z' t₂ :=
        dwControlTraj_congr_lt r μ v₂' v₂ Z' t₂
          (fun s hs ↦ ite_eq_left_iff.mpr fun h ↦ absurd hs h)
      refine ⟨T_p + t₂, spliceCtrl T_p v_p v₂', lam'', delta'', ?_, ?_, ?_, ?_,
        Or.inr ⟨A.inf' hA_ne lam', A.sup' hA_ne lam', hLU₁, hwidth, hi₁_lo, hi₁_hi⟩⟩
      · calc T_p + t₂ ≤ (n - 1) * pullBound r μ + pullBound r μ := Nat.add_le_add hTp ht₂
          _ = (n - 1 + 1) * pullBound r μ := by ring
          _ = n * pullBound r μ := by rw [Nat.sub_add_cancel hn_pos]
      · intro s hs k hk
        exact memPair_spliceCtrl T_p (fun t ht m hm ↦ hvp t ht m hm) hv₂'_all s k hk
      · rw [dwControlTraj_spliceCtrl_add, htraj₂]; exact hdec''
      · intro k hk; rw [dwControlTraj_spliceCtrl_add, htraj₂]; exact hclose'' k hk

/-- **Step 5** (`\label{proof_merge}`, equations `(\ref{ml_20})`–`(\ref{ml_21})`):
iterating `step5Rounds r μ` macro-phases of at most `n * pullBound r μ` steps reduces the affine
coordinate spread below `(rMin r - 2 * ε) / r i`, yielding `clusterDiam ≤ rMin r`. -/
theorem step5_to_rMin_cluster {n d : ℕ} [NeZero n] {r μ : Fin n → ℝ}
    (hr : ValidConfidence r) (hμ : ValidWeights μ) {ε : ℝ}
    (hε_pos : 0 < ε) (hε_le : ε ≤ epsThreshold r μ)
    {A : Finset (Fin n)} {i : Fin n} (hiA : i ∈ A) (e₀ : AgentPair n)
    (he₀1 : e₀.1.1 ∈ A) (he₀2 : e₀.1.2 ∈ A)
    {x₀ v₀ : EuclideanSpace ℝ (Fin d)} (hv₀ : ‖v₀‖ ≤ r i)
    {Z₁ : OpinionState n d} {lam₁ : Fin n → ℝ} {delta₁ : Fin n → EuclideanSpace ℝ (Fin d)}
    (hdec₁ : ValidDecomp A ε x₀ v₀ Z₁ lam₁ delta₁)
    (hclose₁ : ∀ k ∈ A, ‖Z₁ k - Z₁ i‖ ≤ r i)
    (hi_lo₁ : 2 * lambdaStepRate r μ ≤ lam₁ i)
    (hi_hi₁ : lam₁ i ≤ 1 - 2 * lambdaStepRate r μ) :
    ∃ (T₅ : ℕ) (v₅ : ℕ → AgentPair n),
      T₅ ≤ step5Rounds r μ * pullBound r μ ∧
      (∀ s < T₅, ∀ k, memPair k (v₅ s) → k ∈ A) ∧
      clusterDiam (dwControlTraj r μ v₅ Z₁ T₅) A ≤ rMin r := by
  set ρ := lambdaStepRate r μ
  have hρ_pos : 0 < ρ := lambdaStepRate_pos hμ
  have hρ_half : ρ ≤ 1 / 2 := lambdaStepRate_le_half hμ
  have hρ_cu_pos : 0 < ρ ^ 3 := pow_pos hρ_pos 3
  have hρ_cu_le_sq : ρ ^ 3 ≤ ρ ^ 2 := by nlinarith [sq_nonneg ρ]
  have hρ_cu_lt1 : ρ ^ 3 < 1 := by nlinarith [sq_nonneg ρ]
  have he₀_mem : ∀ k, memPair k e₀ → k ∈ A := fun k hk ↦ by
    rcases (memPair_iff k e₀).mp hk with rfl | rfl <;> assumption
  have h_ind : ∀ m : ℕ, ∃ (T : ℕ) (v : ℕ → AgentPair n)
      (lam : Fin n → ℝ) (delta : Fin n → EuclideanSpace ℝ (Fin d)),
      T ≤ m * (n * pullBound r μ) ∧
      (∀ s < T, ∀ k, memPair k (v s) → k ∈ A) ∧
      ValidDecomp A ε x₀ v₀ (dwControlTraj r μ v Z₁ T) lam delta ∧
      (∀ k ∈ A, ‖dwControlTraj r μ v Z₁ T k - dwControlTraj r μ v Z₁ T i‖ ≤ r i) ∧
      (lamSpread A lam ≤ (rMin r - 2 * ε) / r i ∨
        ∃ L U : ℝ,
          (∀ l ∈ A, L ≤ lam l ∧ lam l ≤ U) ∧
          U - L ≤ (1 - ρ ^ 3) ^ m ∧
          L + ρ ^ 2 * (U - L) ≤ lam i ∧
          lam i ≤ U - ρ ^ 2 * (U - L)) := by
    intro m
    induction m with
    | zero =>
      refine ⟨0, fun _ ↦ e₀, lam₁, delta₁, Nat.zero_le _,
        fun s hs ↦ absurd hs (Nat.not_lt_zero s), hdec₁, hclose₁,
        Or.inr ⟨0, 1, hdec₁.2.2, by simp, ?_, ?_⟩⟩
      · nlinarith [sq_nonneg ρ]
      · nlinarith [sq_nonneg ρ]
    | succ m ih =>
      obtain ⟨T, v, lam, delta, hT, hv, hdec, hclose, hstat⟩ := ih
      rcases hstat with hdone | ⟨L₀, U₀, hLU₀, hD₀, hi_lo₀, hi_hi₀⟩
      · exact ⟨T, v, lam, delta, hT.trans (Nat.mul_le_mul_right _ (Nat.le_succ m)),
          hv, hdec, hclose, Or.inl hdone⟩
      · obtain ⟨T_p, v_p, lam', delta', hTp, hvp, hdecp, hclosep, hstat'⟩ :=
          macro_phase_recenter hr hμ hε_pos hε_le hiA e₀ he₀1 he₀2
            hv₀ hdec hclose hLU₀ hi_lo₀ hi_hi₀
        let v_p' : ℕ → AgentPair n := fun s ↦ if s < T_p then v_p s else e₀
        have hv_p'_all : ∀ s, ∀ k, memPair k (v_p' s) → k ∈ A := fun s k hk ↦ by
          dsimp only [v_p'] at hk; split_ifs at hk with hst
          · exact hvp s hst k hk
          · exact he₀_mem k hk
        have htraj_p : dwControlTraj r μ v_p' (dwControlTraj r μ v Z₁ T) T_p =
            dwControlTraj r μ v_p (dwControlTraj r μ v Z₁ T) T_p :=
          dwControlTraj_congr_lt r μ v_p' v_p _ T_p
            (fun s hs ↦ ite_eq_left_iff.mpr fun h ↦ absurd hs h)
        refine ⟨T + T_p, spliceCtrl T v v_p', lam', delta', ?_, ?_, ?_, ?_, ?_⟩
        · calc T + T_p ≤ m * (n * pullBound r μ) + n * pullBound r μ := Nat.add_le_add hT hTp
            _ = (m + 1) * (n * pullBound r μ) := by ring
        · intro s hs k hk
          exact memPair_spliceCtrl T (fun t ht m hm ↦ hv t ht m hm) hv_p'_all s k hk
        · rw [dwControlTraj_spliceCtrl_add, htraj_p]; exact hdecp
        · intro k hk; rw [dwControlTraj_spliceCtrl_add, htraj_p]; exact hclosep k hk
        · rcases hstat' with hdone' | ⟨L₁, U₁, hLU₁, hwidth₁, hi₁_lo, hi₁_hi⟩
          · exact Or.inl hdone'
          · refine Or.inr ⟨L₁, U₁, hLU₁, ?_, hi₁_lo, hi₁_hi⟩
            calc U₁ - L₁ ≤ (1 - ρ ^ 3) * (U₀ - L₀) := hwidth₁
              _ ≤ (1 - ρ ^ 3) * (1 - ρ ^ 3) ^ m :=
                  mul_le_mul_of_nonneg_left hD₀ (by linarith)
              _ = (1 - ρ ^ 3) ^ (m + 1) := (pow_succ' (1 - ρ ^ 3) m).symm
  let M := Int.toNat ⌈Real.log (rMin r / (2 * rMax r)) / Real.log (1 - ρ ^ 3)⌉
  obtain ⟨T₅, v₅, lam₅, delta₅, hT₅, hv₅, hdec₅, _, hstat₅⟩ := h_ind M
  have hT₅_bound : T₅ ≤ step5Rounds r μ * pullBound r μ := by
    calc T₅ ≤ M * (n * pullBound r μ) := hT₅
      _ = (M * n) * pullBound r μ := (Nat.mul_assoc M n (pullBound r μ)).symm
      _ = step5Rounds r μ * pullBound r μ := rfl
  have hspread₅ : lamSpread A lam₅ ≤ (rMin r - 2 * ε) / r i := by
    rcases hstat₅ with hdone | ⟨L, U, hLU, hUL, _, _⟩
    · exact hdone
    · have hlam_le_UL : lamSpread A lam₅ ≤ U - L := by
        rw [lamSpread_le_iff lam₅ (by linarith [hLU i hiA])]
        intro a ha b hb; rw [abs_le]
        constructor <;> linarith [(hLU a ha).1, (hLU a ha).2, (hLU b hb).1, (hLU b hb).2]
      have hrMax_pos : 0 < rMax r := (rMin_pos hr).trans_le ((rMin_le r i).trans (le_rMax r i))
      have hratio_pos : 0 < rMin r / (2 * rMax r) := div_pos (rMin_pos hr) (by positivity)
      have hratio_lt1 : rMin r / (2 * rMax r) < 1 := by
        rw [div_lt_one (by positivity)]
        linarith [rMin_pos hr, (rMin_le r i).trans (le_rMax r i)]
      have h1ρ3_pos : 0 < 1 - ρ ^ 3 := sub_pos.mpr hρ_cu_lt1
      have h1ρ3_lt1 : 1 - ρ ^ 3 < 1 := sub_lt_self 1 hρ_cu_pos
      have hlog_den : Real.log (1 - ρ ^ 3) < 0 := Real.log_neg h1ρ3_pos h1ρ3_lt1
      have hlog_num : Real.log (rMin r / (2 * rMax r)) < 0 := Real.log_neg hratio_pos hratio_lt1
      have hquot_nonneg : 0 ≤ Real.log (rMin r / (2 * rMax r)) / Real.log (1 - ρ ^ 3) := by
        rw [← neg_div_neg_eq]
        exact div_nonneg (neg_nonneg.mpr hlog_num.le) (neg_pos.mpr hlog_den).le
      have hM_cast : (M : ℝ) = (⌈Real.log (rMin r / (2 * rMax r)) / Real.log (1 - ρ ^ 3)⌉ : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg (Int.ceil_nonneg hquot_nonneg)
      have hpow_le : (1 - ρ ^ 3) ^ M ≤ rMin r / (2 * rMax r) := by
        rw [← Real.rpow_natCast (1 - ρ ^ 3) M, Real.rpow_def_of_pos h1ρ3_pos, mul_comm]
        conv_rhs => rw [← Real.exp_log hratio_pos]
        rw [Real.exp_le_exp, hM_cast]
        have := (div_le_iff_of_neg hlog_den).mp
          (Int.le_ceil (Real.log (rMin r / (2 * rMax r)) / Real.log (1 - ρ ^ 3)))
        linarith
      have hratio_le : rMin r / (2 * rMax r) ≤ (rMin r - 2 * ε) / r i := by
        have hq : ε ≤ rMin r / 4 := eps_le_quarter_rMin hr hμ hε_le
        rw [div_le_div_iff₀ (by positivity) (hr i)]
        nlinarith [rMin_pos hr, le_rMax r i]
      exact hlam_le_UL.trans (hUL.trans (hpow_le.trans hratio_le))
  exact ⟨T₅, v₅, hT₅_bound, hv₅, diam_le_rMin_of_lamSpread hr hε_pos hv₀ hdec₅ hspread₅⟩

/-! ### 2. Step 6: Greedy maximal-distance diameter contraction -/

/-- Interacting a pair `e` with both endpoints in `A` never increases `clusterDiam X A`. -/
private lemma dwStep_diam_le_of_mem {n d : ℕ} {r μ : Fin n → ℝ} (hμ : ValidWeights μ)
    (e : AgentPair n) {X : OpinionState n d} {A : Finset (Fin n)}
    (he1 : e.1.1 ∈ A) (he2 : e.1.2 ∈ A) :
    clusterDiam (dwStep r μ e X) A ≤ clusterDiam X A := by
  have hstep : ∀ k ∈ A, ∃ k' ∈ A, ∃ lam : ℝ, 0 ≤ lam ∧ lam ≤ 1 ∧
      dwStep r μ e X k = (1 - lam) • X k + lam • X k' := by
    intro k hk
    by_cases hk1 : k = e.1.1
    · subst hk1; rw [dwStep_apply_fst]; split_ifs
      · exact ⟨e.1.2, he2, μ e.1.1, (hμ e.1.1).1.le, (hμ e.1.1).2.le, by module⟩
      · exact ⟨e.1.1, hk, 0, le_rfl, zero_le_one, by module⟩
    · by_cases hk2 : k = e.1.2
      · subst hk2; rw [dwStep_apply_snd]; split_ifs
        · exact ⟨e.1.1, he1, μ e.1.2, (hμ e.1.2).1.le, (hμ e.1.2).2.le, by module⟩
        · exact ⟨e.1.2, hk, 0, le_rfl, zero_le_one, by module⟩
      · rw [dwStep_apply_other r μ e X (by simp [memPair_iff, hk1, hk2])]
        exact ⟨k, hk, 0, le_rfl, zero_le_one, by module⟩
  rw [clusterDiam_le_iff _ (clusterDiam_nonneg X A)]
  intro a ha b hb
  obtain ⟨a', ha', la, hla0, hla1, hxa⟩ := hstep a ha
  obtain ⟨b', hb', lb, hlb0, hlb1, hxb⟩ := hstep b hb
  rw [hxa, hxb]
  set D := clusterDiam X A
  set w1 := (1 - la) * (1 - lb)
  set w2 := (1 - la) * lb
  set w3 := la * (1 - lb)
  set w4 := la * lb
  have hw1 : 0 ≤ w1 := mul_nonneg (sub_nonneg.mpr hla1) (sub_nonneg.mpr hlb1)
  have hw2 : 0 ≤ w2 := mul_nonneg (sub_nonneg.mpr hla1) hlb0
  have hw3 : 0 ≤ w3 := mul_nonneg hla0 (sub_nonneg.mpr hlb1)
  have hw4 : 0 ≤ w4 := mul_nonneg hla0 hlb0
  have hvec : ((1 - la) • X a + la • X a') - ((1 - lb) • X b + lb • X b') =
      w1 • (X a - X b) + w2 • (X a - X b') + w3 • (X a' - X b) + w4 • (X a' - X b') := by
    simp only [w1, w2, w3, w4]; module
  rw [hvec]
  calc ‖w1 • (X a - X b) + w2 • (X a - X b') + w3 • (X a' - X b) + w4 • (X a' - X b')‖
      ≤ ‖w1 • (X a - X b) + w2 • (X a - X b') + w3 • (X a' - X b)‖ +
          ‖w4 • (X a' - X b')‖ := norm_add_le _ _
    _ ≤ ‖w1 • (X a - X b) + w2 • (X a - X b')‖ + ‖w3 • (X a' - X b)‖ +
          ‖w4 • (X a' - X b')‖ := by gcongr; exact norm_add_le _ _
    _ ≤ ‖w1 • (X a - X b)‖ + ‖w2 • (X a - X b')‖ + ‖w3 • (X a' - X b)‖ +
          ‖w4 • (X a' - X b')‖ := by gcongr; exact norm_add_le _ _
    _ = w1 * ‖X a - X b‖ + w2 * ‖X a - X b'‖ + w3 * ‖X a' - X b‖ + w4 * ‖X a' - X b'‖ := by
          simp only [norm_smul, Real.norm_of_nonneg hw1, Real.norm_of_nonneg hw2,
            Real.norm_of_nonneg hw3, Real.norm_of_nonneg hw4]
    _ ≤ w1 * D + w2 * D + w3 * D + w4 * D := by
          gcongr
          · exact dist_le_clusterDiam X ha hb
          · exact dist_le_clusterDiam X ha hb'
          · exact dist_le_clusterDiam X ha' hb
          · exact dist_le_clusterDiam X ha' hb'
    _ = (w1 + w2 + w3 + w4) * D := by ring
    _ = D := by
          have : w1 + w2 + w3 + w4 = 1 := by simp only [w1, w2, w3, w4]; ring
          rw [this, one_mul]

/-- Characterization of `maxDistPair A X fallback` when `0 < clusterDiam X A`: it selects an
unordered pair `(p₁, p₂)` in `A` whose distance equals `clusterDiam X A`. -/
private lemma maxDistPair_spec_of_diam_pos {n d : ℕ} {A : Finset (Fin n)} (hA : A.Nonempty)
    (X : OpinionState n d) (fallback : AgentPair n) (hD_pos : 0 < clusterDiam X A) :
    ∃ (p₁ p₂ : Fin n) (hp : p₁ ≠ p₂),
      p₁ ∈ A ∧ p₂ ∈ A ∧
      ‖X p₁ - X p₂‖ = clusterDiam X A ∧
      maxDistPair A X fallback = unorderedPair p₁ p₂ hp := by
  have hAA : (A ×ˢ A).Nonempty := Finset.Nonempty.product hA hA
  set p := ((A ×ˢ A).exists_max_image (fun q : Fin n × Fin n ↦ ‖X q.1 - X q.2‖) hAA).choose
  have hp_spec :=
    ((A ×ˢ A).exists_max_image (fun q : Fin n × Fin n ↦ ‖X q.1 - X q.2‖) hAA).choose_spec
  rcases Finset.mem_product.mp hp_spec.1 with ⟨hp1A, hp2A⟩
  have hD_eq : ‖X p.1 - X p.2‖ = clusterDiam X A := by
    apply le_antisymm (dist_le_clusterDiam X hp1A hp2A)
    simp only [clusterDiam_def, hA, ↓reduceDIte]
    rw [Finset.sup'_le_iff]
    exact fun q hq ↦ hp_spec.2 q hq
  have hp_ne : p.1 ≠ p.2 := fun heq ↦ by
    rw [heq, sub_self, norm_zero] at hD_eq; linarith
  refine ⟨p.1, p.2, hp_ne, hp1A, hp2A, hD_eq, ?_⟩
  rw [maxDistPair_def]
  simp only [hAA, ↓reduceDIte]
  split_ifs with h
  · rfl
  · exact absurd hp_ne h

/-- Single-step contraction bounds (`\ref{ml_23}`–`\ref{ml_25}`) when `e = maxDistPair A X fallback`
is applied to an `rMin r`-cluster `A` of positive diameter `D`. -/
private lemma greedy_single_step_pairs {n d : ℕ} [NeZero n] {r μ : Fin n → ℝ}
    (hμ : ValidWeights μ) {A : Finset (Fin n)} (hA : A.Nonempty)
    {X : OpinionState n d} (hD_le : clusterDiam X A ≤ rMin r) (hD_pos : 0 < clusterDiam X A)
    (fallback : AgentPair n) :
    let e := maxDistPair A X fallback
    let X' := dwStep r μ e X
    let γ := step6ContractRate μ
    let D := clusterDiam X A
    e.1.1 ∈ A ∧ e.1.2 ∈ A ∧
    ‖X' e.1.1 - X' e.1.2‖ ≤ γ * D ∧
    ∀ a ∈ A, ∀ b ∈ A,
      ((memPair a e ∨ memPair b e) → ‖X' a - X' b‖ ≤ γ * D) ∧
      ((¬ memPair a e ∧ ¬ memPair b e) → X' a = X a ∧ X' b = X b) := by
  intro e X' γ D
  obtain ⟨p₁, p₂, hp, hp1A, hp2A, hp_dist, he_eq⟩ :=
    maxDistPair_spec_of_diam_pos hA X fallback hD_pos
  have he_mem : ∀ k, memPair k e ↔ k = p₁ ∨ k = p₂ := fun k ↦ by
    rw [show e = unorderedPair p₁ p₂ hp from he_eq, memPair_unorderedPair]
  have he1A : e.1.1 ∈ A := by
    rcases (he_mem e.1.1).mp (Or.inl rfl) with h1 | h1
    · rw [h1]; exact hp1A
    · rw [h1]; exact hp2A
  have he2A : e.1.2 ∈ A := by
    rcases (he_mem e.1.2).mp (Or.inr rfl) with h2 | h2
    · rw [h2]; exact hp1A
    · rw [h2]; exact hp2A
  have hp1_le_r : ‖X p₂ - X p₁‖ ≤ r p₁ := by
    rw [norm_sub_rev, hp_dist]; exact hD_le.trans (rMin_le r p₁)
  have hp2_le_r : ‖X p₁ - X p₂‖ ≤ r p₂ := by
    rw [hp_dist]; exact hD_le.trans (rMin_le r p₂)
  have hX'p1 : X' p₁ = (1 - μ p₁) • X p₁ + μ p₁ • X p₂ := by
    change dwStep r μ e X p₁ = _
    rw [show e = unorderedPair p₁ p₂ hp from he_eq, dwStep_unorderedPair_left,
      ite_eq_left_iff.mpr (fun h ↦ absurd hp1_le_r h)]; module
  have hX'p2 : X' p₂ = (1 - μ p₂) • X p₂ + μ p₂ • X p₁ := by
    change dwStep r μ e X p₂ = _
    rw [show e = unorderedPair p₁ p₂ hp from he_eq, dwStep_unorderedPair_right,
      ite_eq_left_iff.mpr (fun h ↦ absurd hp2_le_r h)]; module
  have hpair_p1p2 : ‖X' p₁ - X' p₂‖ ≤ γ * D := by
    have hdiff : X' p₁ - X' p₂ = (1 - μ p₁ - μ p₂) • (X p₁ - X p₂) := by
      rw [hX'p1, hX'p2]; module
    rw [hdiff, norm_smul, Real.norm_eq_abs, hp_dist]
    refine mul_le_mul_of_nonneg_right ?_ (clusterDiam_nonneg X A)
    have hrate : |1 - μ p₁ - μ p₂| ≤ max |1 - 2 * muMin μ| |1 - 2 * muMax μ| := by
      rw [abs_le]
      constructor
      · have h1 : -|1 - 2 * muMax μ| ≤ 1 - 2 * muMax μ := neg_abs_le _
        have h2 : 1 - 2 * muMax μ ≤ 1 - μ p₁ - μ p₂ := by linarith [le_muMax μ p₁, le_muMax μ p₂]
        linarith [le_max_right |1 - 2 * muMin μ| |1 - 2 * muMax μ|]
      · have h1 : 1 - μ p₁ - μ p₂ ≤ 1 - 2 * muMin μ := by linarith [muMin_le μ p₁, muMin_le μ p₂]
        have h2 : 1 - 2 * muMin μ ≤ |1 - 2 * muMin μ| := le_abs_self _
        linarith [le_max_left |1 - 2 * muMin μ| |1 - 2 * muMax μ|]
    exact hrate.trans (le_max_left _ _)
  have hsqrt_le : ∀ q : Fin n, Real.sqrt (1 - μ q + μ q ^ 2) ≤ γ := by
    intro q
    have hpoly : 1 - μ q + μ q ^ 2 ≤ 1 - muMin μ * (1 - muMax μ) := by
      have h1 : muMin μ ≤ μ q := muMin_le μ q
      have h2 : 1 - muMax μ ≤ 1 - μ q := sub_le_sub_left (le_muMax μ q) 1
      have h3 : 0 ≤ muMin μ := (muMin_pos hμ).le
      have h4 : 0 ≤ 1 - muMax μ := sub_nonneg.mpr (muMax_lt_one hμ).le
      nlinarith
    exact (Real.sqrt_le_sqrt hpoly).trans (le_max_right _ _)
  have hpair_mp1 : ∀ m ∈ A, m ≠ p₁ → m ≠ p₂ → ‖X' m - X' p₁‖ ≤ γ * D := by
    intro m hmA hmp1 hmp2
    have hX'm : X' m = X m :=
      dwStep_apply_other r μ e X (by rw [he_mem]; push Not; exact ⟨hmp1, hmp2⟩)
    rw [hX'm, hX'p1]
    calc ‖X m - ((1 - μ p₁) • X p₁ + μ p₁ • X p₂)‖
        ≤ D * Real.sqrt (1 - μ p₁ + μ p₁ ^ 2) :=
          convex_step_dist_le (clusterDiam_nonneg X A) (hμ p₁).1 (hμ p₁).2 hp_dist
            (dist_le_clusterDiam X hp1A hmA) (dist_le_clusterDiam X hp2A hmA)
      _ ≤ D * γ := mul_le_mul_of_nonneg_left (hsqrt_le p₁) (clusterDiam_nonneg X A)
      _ = γ * D := mul_comm D γ
  have hpair_mp2 : ∀ m ∈ A, m ≠ p₁ → m ≠ p₂ → ‖X' m - X' p₂‖ ≤ γ * D := by
    intro m hmA hmp1 hmp2
    have hX'm : X' m = X m :=
      dwStep_apply_other r μ e X (by rw [he_mem]; push Not; exact ⟨hmp1, hmp2⟩)
    rw [hX'm, hX'p2]
    calc ‖X m - ((1 - μ p₂) • X p₂ + μ p₂ • X p₁)‖
        ≤ D * Real.sqrt (1 - μ p₂ + μ p₂ ^ 2) :=
          convex_step_dist_le (clusterDiam_nonneg X A) (hμ p₂).1 (hμ p₂).2
            (by rw [norm_sub_rev, hp_dist])
            (dist_le_clusterDiam X hp2A hmA) (dist_le_clusterDiam X hp1A hmA)
      _ ≤ D * γ := mul_le_mul_of_nonneg_left (hsqrt_le p₂) (clusterDiam_nonneg X A)
      _ = γ * D := mul_comm D γ
  have hmain : ‖X' e.1.1 - X' e.1.2‖ ≤ γ * D := by
    rcases (he_mem e.1.1).mp (Or.inl rfl) with h1 | h1 <;>
    rcases (he_mem e.1.2).mp (Or.inr rfl) with h2 | h2
    · exact absurd (h1.trans h2.symm) e.2.ne
    · rw [h1, h2]; exact hpair_p1p2
    · rw [h1, h2, norm_sub_rev]; exact hpair_p1p2
    · exact absurd (h1.trans h2.symm) e.2.ne
  refine ⟨he1A, he2A, hmain, fun a ha b hb ↦ ⟨?_, ?_⟩⟩
  · intro hor
    have h_symm : ∀ x ∈ A, ∀ y ∈ A, memPair x e → ‖X' y - X' x‖ ≤ γ * D := by
      intro x hx y hy hxe
      rcases (he_mem x).mp hxe with hxp1 | hxp2
      · rw [hxp1]
        by_cases hyp1 : y = p₁
        · rw [hyp1, sub_self, norm_zero]
          exact mul_nonneg (step6ContractRate_nonneg μ) (clusterDiam_nonneg X A)
        · by_cases hyp2 : y = p₂
          · rw [hyp2, norm_sub_rev]; exact hpair_p1p2
          · exact hpair_mp1 y hy hyp1 hyp2
      · rw [hxp2]
        by_cases hyp1 : y = p₁
        · rw [hyp1]; exact hpair_p1p2
        · by_cases hyp2 : y = p₂
          · rw [hyp2, sub_self, norm_zero]
            exact mul_nonneg (step6ContractRate_nonneg μ) (clusterDiam_nonneg X A)
          · exact hpair_mp2 y hy hyp1 hyp2
    rcases hor with hae | hbe
    · rw [norm_sub_rev]; exact h_symm a ha b hb hae
    · exact h_symm b hb a ha hbe
  · rintro ⟨hnae, hnbe⟩
    exact ⟨dwStep_apply_other r μ e X hnae, dwStep_apply_other r μ e X hnbe⟩

private lemma greedyState_zero {n d : ℕ} (A : Finset (Fin n)) (r μ : Fin n → ℝ)
    (fallback : AgentPair n) (Z₀ : OpinionState n d) :
    greedyState A r μ fallback Z₀ 0 = Z₀ := rfl

private lemma greedyState_succ {n d : ℕ} (A : Finset (Fin n)) (r μ : Fin n → ℝ)
    (fallback : AgentPair n) (Z₀ : OpinionState n d) (s : ℕ) :
    greedyState A r μ fallback Z₀ (s + 1) =
      dwStep r μ (greedyCtrl A r μ fallback Z₀ s) (greedyState A r μ fallback Z₀ s) := rfl

private lemma greedyState_succ_maxDist {n d : ℕ} (A : Finset (Fin n)) (r μ : Fin n → ℝ)
    (fallback : AgentPair n) (Z₀ : OpinionState n d) (s : ℕ) :
    greedyState A r μ fallback Z₀ (s + 1) =
      dwStep r μ (maxDistPair A (greedyState A r μ fallback Z₀ s) fallback)
        (greedyState A r μ fallback Z₀ s) := rfl

private lemma greedyState_add {n d : ℕ} (A : Finset (Fin n)) (r μ : Fin n → ℝ)
    (fallback : AgentPair n) (Z₀ : OpinionState n d) (s t : ℕ) :
    greedyState A r μ fallback Z₀ (s + t) =
      greedyState A r μ fallback (greedyState A r μ fallback Z₀ s) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [← Nat.add_assoc, greedyState_succ, greedyState_succ]
    simp only [greedyCtrl_def]
    rw [ih]

/-- One block of `n.choose 2 + 1` greedy maximal-distance interactions inside an `rMin r`-cluster
`A` contracts `clusterDiam` by at least `step6ContractRate μ`. -/
theorem greedy_step_contraction {n d : ℕ} [NeZero n] {r μ : Fin n → ℝ}
    (hμ : ValidWeights μ) {A : Finset (Fin n)} (hA : A.Nonempty)
    (fallback : AgentPair n) (hfb1 : fallback.1.1 ∈ A) (hfb2 : fallback.1.2 ∈ A)
    {Z₀ : OpinionState n d} (hD₀ : clusterDiam Z₀ A ≤ rMin r) :
    (∀ s : ℕ, (greedyCtrl A r μ fallback Z₀ s).1.1 ∈ A ∧
      (greedyCtrl A r μ fallback Z₀ s).1.2 ∈ A) ∧
    (∀ s : ℕ, clusterDiam (greedyState A r μ fallback Z₀ s) A ≤ clusterDiam Z₀ A) ∧
    clusterDiam (greedyState A r μ fallback Z₀ (n.choose 2 + 1)) A ≤
      step6ContractRate μ * clusterDiam Z₀ A := by
  have hctrl_mem : ∀ s : ℕ, (greedyCtrl A r μ fallback Z₀ s).1.1 ∈ A ∧
      (greedyCtrl A r μ fallback Z₀ s).1.2 ∈ A := by
    intro s
    rw [greedyCtrl_def, maxDistPair_def]
    have hAA : (A ×ˢ A).Nonempty := Finset.Nonempty.product hA hA
    simp only [hAA, ↓reduceDIte]
    set p := ((A ×ˢ A).exists_max_image (fun q : Fin n × Fin n ↦
      ‖greedyState A r μ fallback Z₀ s q.1 - greedyState A r μ fallback Z₀ s q.2‖) hAA).choose
    have hp_mem :=
      ((A ×ˢ A).exists_max_image (fun q : Fin n × Fin n ↦
        ‖greedyState A r μ fallback Z₀ s q.1 -
          greedyState A r μ fallback Z₀ s q.2‖) hAA).choose_spec.1
    rcases Finset.mem_product.mp hp_mem with ⟨hp1, hp2⟩
    split_ifs with hp
    · have h1 : memPair (unorderedPair p.1 p.2 hp).1.1 (unorderedPair p.1 p.2 hp) := Or.inl rfl
      have h2 : memPair (unorderedPair p.1 p.2 hp).1.2 (unorderedPair p.1 p.2 hp) := Or.inr rfl
      rw [memPair_unorderedPair] at h1 h2
      refine ⟨?_, ?_⟩
      · rcases h1 with h1a | h1b
        · rw [h1a]; exact hp1
        · rw [h1b]; exact hp2
      · rcases h2 with h2a | h2b
        · rw [h2a]; exact hp1
        · rw [h2b]; exact hp2
    · exact ⟨hfb1, hfb2⟩
  have hmono_step : ∀ s : ℕ,
      clusterDiam (greedyState A r μ fallback Z₀ (s + 1)) A ≤
        clusterDiam (greedyState A r μ fallback Z₀ s) A := fun s ↦ by
    rw [greedyState_succ]
    exact dwStep_diam_le_of_mem hμ _ (hctrl_mem s).1 (hctrl_mem s).2
  have hmono : ∀ s t : ℕ, s ≤ t →
      clusterDiam (greedyState A r μ fallback Z₀ t) A ≤
        clusterDiam (greedyState A r μ fallback Z₀ s) A := by
    intro s t hst
    induction hst with
    | refl => exact le_rfl
    | @step m hm ih => exact (hmono_step m).trans ih
  have hmono₀ : ∀ s : ℕ,
      clusterDiam (greedyState A r μ fallback Z₀ s) A ≤ clusterDiam Z₀ A := fun s ↦
    hmono 0 s (Nat.zero_le s)
  refine ⟨hctrl_mem, hmono₀, ?_⟩
  by_cases hD₀_zero : clusterDiam Z₀ A = 0
  · have hle := hmono₀ (n.choose 2 + 1)
    rw [hD₀_zero] at hle ⊢
    simpa using hle
  · have hD₀_pos : 0 < clusterDiam Z₀ A :=
      lt_of_le_of_ne (clusterDiam_nonneg Z₀ A) (Ne.symm hD₀_zero)
    by_cases hearly : ∃ s < n.choose 2 + 1,
        clusterDiam (greedyState A r μ fallback Z₀ s) A ≤
          step6ContractRate μ * clusterDiam Z₀ A
    · obtain ⟨s, hsN, hs_le⟩ := hearly
      exact (hmono s (n.choose 2 + 1) hsN.le).trans hs_le
    · push Not at hearly
      have hpos_all : ∀ s < n.choose 2 + 1,
          0 < clusterDiam (greedyState A r μ fallback Z₀ s) A := fun s hsN ↦
        lt_of_le_of_lt
          (mul_nonneg (step6ContractRate_nonneg μ) (clusterDiam_nonneg Z₀ A)) (hearly s hsN)
      have hcard_lt : Fintype.card (AgentPair n) < Fintype.card (Fin (n.choose 2 + 1)) := by
        rw [card_agentPair, Fintype.card_fin]; omega
      obtain ⟨s₁, s₂, hs_ne, hs_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt
        (fun s : Fin (n.choose 2 + 1) ↦ greedyCtrl A r μ fallback Z₀ s.1) hcard_lt
      have hord : ∃ a b : ℕ, a < b ∧ b < n.choose 2 + 1 ∧
          greedyCtrl A r μ fallback Z₀ a = greedyCtrl A r μ fallback Z₀ b := by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hs_ne) with hlt | hgt
        · exact ⟨s₁.1, s₂.1, hlt, s₂.2, hs_eq⟩
        · exact ⟨s₂.1, s₁.1, hgt, s₁.2, hs_eq.symm⟩
      obtain ⟨a, b, hab, hbN, hctrl_ab⟩ := hord
      obtain ⟨e, he_def⟩ : ∃ e, e = greedyCtrl A r μ fallback Z₀ a := ⟨_, rfl⟩
      have he1A : e.1.1 ∈ A := he_def ▸ (hctrl_mem a).1
      have he2A : e.1.2 ∈ A := he_def ▸ (hctrl_mem a).2
      have h_after_a :
          ‖greedyState A r μ fallback Z₀ (a + 1) e.1.1 -
            greedyState A r μ fallback Z₀ (a + 1) e.1.2‖ ≤
          step6ContractRate μ * clusterDiam Z₀ A := by
        obtain ⟨_, _, hmain, _⟩ := greedy_single_step_pairs hμ hA
          ((hmono₀ a).trans hD₀) (hpos_all a (hab.trans hbN)) fallback
        have he_eq' : e = maxDistPair A (greedyState A r μ fallback Z₀ a) fallback := he_def
        rw [greedyState_succ_maxDist, he_eq']
        exact hmain.trans (mul_le_mul_of_nonneg_left (hmono₀ a) (step6ContractRate_nonneg μ))
      have h_stay : ∀ t : ℕ, a + 1 ≤ t → t ≤ b →
          ‖greedyState A r μ fallback Z₀ t e.1.1 -
            greedyState A r μ fallback Z₀ t e.1.2‖ ≤
          step6ContractRate μ * clusterDiam Z₀ A := by
        intro t hat htb
        induction t with
        | zero => omega
        | succ t ih =>
          rcases eq_or_lt_of_le hat with heq | hlt
          · injection heq with hta
            rw [← hta]
            exact h_after_a
          · have ht_ge : a + 1 ≤ t := Nat.lt_succ_iff.mp hlt
            have ht_lt_N : t < n.choose 2 + 1 :=
              lt_of_lt_of_le (Nat.lt_of_succ_le htb) hbN.le
            have ih_t := ih ht_ge (Nat.le_of_succ_le htb)
            obtain ⟨Zt, hZt⟩ : ∃ Zt, Zt = greedyState A r μ fallback Z₀ t := ⟨_, rfl⟩
            have hZt_le : clusterDiam Zt A ≤ rMin r := hZt ▸ (hmono₀ t).trans hD₀
            have hZt_pos : 0 < clusterDiam Zt A := hZt ▸ hpos_all t ht_lt_N
            obtain ⟨_, _, _, hpairs⟩ := greedy_single_step_pairs hμ hA hZt_le hZt_pos fallback
            obtain ⟨h_hit, h_miss⟩ := hpairs e.1.1 he1A e.1.2 he2A
            rw [greedyState_succ_maxDist, ← hZt]
            by_cases hmem : memPair e.1.1 (maxDistPair A Zt fallback) ∨
                memPair e.1.2 (maxDistPair A Zt fallback)
            · exact (h_hit hmem).trans
                (mul_le_mul_of_nonneg_left (hZt ▸ hmono₀ t) (step6ContractRate_nonneg μ))
            · push Not at hmem
              obtain ⟨h1, h2⟩ := h_miss hmem
              rw [h1, h2, hZt]
              exact ih_t
      have h_at_b :
          ‖greedyState A r μ fallback Z₀ b e.1.1 -
            greedyState A r μ fallback Z₀ b e.1.2‖ ≤
          step6ContractRate μ * clusterDiam Z₀ A :=
        h_stay b (Nat.succ_le_of_lt hab) le_rfl
      obtain ⟨p₁, p₂, hp, _, _, hp_dist, hctrl_b_eq⟩ := maxDistPair_spec_of_diam_pos hA
        (greedyState A r μ fallback Z₀ b) fallback (hpos_all b hbN)
      have he_eq_p : e = unorderedPair p₁ p₂ hp := he_def.trans (hctrl_ab.trans hctrl_b_eq)
      have hDb : clusterDiam (greedyState A r μ fallback Z₀ b) A =
          ‖greedyState A r μ fallback Z₀ b e.1.1 -
            greedyState A r μ fallback Z₀ b e.1.2‖ := by
        have h1 : memPair e.1.1 (unorderedPair p₁ p₂ hp) := he_eq_p ▸ Or.inl rfl
        have h2 : memPair e.1.2 (unorderedPair p₁ p₂ hp) := he_eq_p ▸ Or.inr rfl
        rw [memPair_unorderedPair] at h1 h2
        rcases h1 with he1 | he1 <;> rcases h2 with he2 | he2
        · exact absurd (he1.trans he2.symm) e.2.ne
        · rw [he1, he2, hp_dist]
        · rw [he1, he2, norm_sub_rev, hp_dist]
        · exact absurd (he1.trans he2.symm) e.2.ne
      exact (hmono b (n.choose 2 + 1) hbN.le).trans (hDb.le.trans h_at_b)

/-- **Step 6** (`\label{proof_merge}`, Step 6): iterating `greedyCtrl` for `step6Steps r μ ε` steps
reduces the diameter of an `rMin r`-cluster `A` to at most `ε`. -/
theorem greedy_to_eps_cluster {n d : ℕ} [NeZero n] {r μ : Fin n → ℝ}
    (hr : ValidConfidence r) (hμ : ValidWeights μ) {ε : ℝ}
    (hε_pos : 0 < ε) (hε_le : ε ≤ epsThreshold r μ)
    {A : Finset (Fin n)} (hA : A.Nonempty)
    (fallback : AgentPair n) (hfb1 : fallback.1.1 ∈ A) (hfb2 : fallback.1.2 ∈ A)
    {Z₀ : OpinionState n d} (hD₀ : clusterDiam Z₀ A ≤ rMin r) :
    (∀ s : ℕ, ∀ k, memPair k (greedyCtrl A r μ fallback Z₀ s) → k ∈ A) ∧
    clusterDiam (dwControlTraj r μ (greedyCtrl A r μ fallback Z₀) Z₀ (step6Steps r μ ε)) A ≤ ε := by
  set γ := step6ContractRate μ
  set N := n.choose 2 + 1
  have hγ_nonneg : 0 ≤ γ := step6ContractRate_nonneg μ
  have hγ_lt1 : γ < 1 := step6ContractRate_lt_one hμ
  have hγ_pos : 0 < γ := by
    have hi₀ : Fin n := ⟨0, NeZero.pos n⟩
    have h1 : 0 < muMin μ := muMin_pos hμ
    have h2 : muMin μ ≤ muMax μ := (muMin_le μ hi₀).trans (le_muMax μ hi₀)
    have h3 : muMax μ < 1 := muMax_lt_one hμ
    have h4 : 0 < 1 - muMax μ := sub_pos.mpr h3
    have h5 : muMin μ * (1 - muMax μ) < 1 := by nlinarith
    exact lt_of_lt_of_le (Real.sqrt_pos.mpr (sub_pos.mpr h5)) (le_max_right _ _)
  have h_blocks : ∀ k : ℕ,
      clusterDiam (greedyState A r μ fallback Z₀ (k * N)) A ≤ γ ^ k * clusterDiam Z₀ A := by
    intro k
    induction k with
    | zero => rw [Nat.zero_mul, greedyState_zero]; simp
    | succ k ih =>
      have hDk : clusterDiam (greedyState A r μ fallback Z₀ (k * N)) A ≤ rMin r :=
        ih.trans ((mul_le_of_le_one_left (clusterDiam_nonneg Z₀ A)
          (pow_le_one₀ hγ_nonneg hγ_lt1.le)).trans hD₀)
      obtain ⟨_, _, hstep⟩ := greedy_step_contraction hμ hA fallback hfb1 hfb2 hDk
      rw [show (k + 1) * N = k * N + N by ring, greedyState_add]
      calc clusterDiam (greedyState A r μ fallback (greedyState A r μ fallback Z₀ (k * N)) N) A
          ≤ γ * clusterDiam (greedyState A r μ fallback Z₀ (k * N)) A := hstep
        _ ≤ γ * (γ ^ k * clusterDiam Z₀ A) := mul_le_mul_of_nonneg_left ih hγ_nonneg
        _ = γ ^ (k + 1) * clusterDiam Z₀ A := by ring
  let K := 1 + Int.toNat ⌈Real.log (ε / rMin r) / Real.log γ⌉
  have hrMin_pos : 0 < rMin r := rMin_pos hr
  have hε_lt_rMin : ε < rMin r := by linarith [eps_le_quarter_rMin hr hμ hε_le]
  have hratio_pos : 0 < ε / rMin r := div_pos hε_pos hrMin_pos
  have hratio_lt1 : ε / rMin r < 1 := (div_lt_one hrMin_pos).mpr hε_lt_rMin
  have hlog_den : Real.log γ < 0 := Real.log_neg hγ_pos hγ_lt1
  have hlog_num : Real.log (ε / rMin r) < 0 := Real.log_neg hratio_pos hratio_lt1
  have hquot_nonneg : 0 ≤ Real.log (ε / rMin r) / Real.log γ := by
    rw [← neg_div_neg_eq]
    exact div_nonneg (neg_nonneg.mpr hlog_num.le) (neg_pos.mpr hlog_den).le
  have hK_pow : γ ^ K ≤ ε / rMin r := by
    have hle1 : γ ^ K ≤ γ ^ Int.toNat ⌈Real.log (ε / rMin r) / Real.log γ⌉ :=
      pow_le_pow_of_le_one hγ_nonneg hγ_lt1.le (Nat.le_add_left _ _)
    refine hle1.trans ?_
    rw [← Real.rpow_natCast γ, Real.rpow_def_of_pos hγ_pos, mul_comm]
    conv_rhs => rw [← Real.exp_log hratio_pos]
    rw [Real.exp_le_exp]
    have hcast : ((Int.toNat ⌈Real.log (ε / rMin r) / Real.log γ⌉ : ℕ) : ℝ) =
        (⌈Real.log (ε / rMin r) / Real.log γ⌉ : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (Int.ceil_nonneg hquot_nonneg)
    rw [hcast]
    have := (div_le_iff_of_neg hlog_den).mp (Int.le_ceil (Real.log (ε / rMin r) / Real.log γ))
    linarith
  refine ⟨?_, ?_⟩
  · intro s k hk
    obtain ⟨h1, h2⟩ := (greedy_step_contraction hμ hA fallback hfb1 hfb2 hD₀).1 s
    rcases (memPair_iff k (greedyCtrl A r μ fallback Z₀ s)).mp hk with rfl | rfl <;> assumption
  · rw [dwControlTraj_greedyCtrl]
    calc clusterDiam (greedyState A r μ fallback Z₀ (step6Steps r μ ε)) A
        = clusterDiam (greedyState A r μ fallback Z₀ (K * N)) A := rfl
      _ ≤ γ ^ K * clusterDiam Z₀ A := h_blocks K
      _ ≤ (ε / rMin r) * rMin r :=
          mul_le_mul hK_pow hD₀ (clusterDiam_nonneg Z₀ A) (div_nonneg hε_pos.le hrMin_pos.le)
      _ = ε := div_mul_cancel₀ ε hrMin_pos.ne'

/-! ### 3. Lemma `merge`: Merging two edge-connected $\varepsilon$-clusters -/

/-- Oriented version of `merge_eps_clusters` where `i ∈ A₁`, `j ∈ A₂`, and `‖X j - X i‖ ≤ r i`. -/
private lemma merge_eps_clusters_directed {n d : ℕ} [NeZero n] {r μ : Fin n → ℝ}
    (hr : ValidConfidence r) (hμ : ValidWeights μ) {ε : ℝ}
    (hε_pos : 0 < ε) (hε_le : ε ≤ epsThreshold r μ)
    {X : OpinionState n d} {A₁ A₂ : Finset (Fin n)} (hdisj : Disjoint A₁ A₂)
    {i j : Fin n} (hi : i ∈ A₁) (hj : j ∈ A₂)
    (hX_ji : ‖X j - X i‖ ≤ r i)
    (hA₁_cl : IsEpsCluster X A₁ ε) (hA₂_cl : IsEpsCluster X A₂ ε) :
    ∃ (tStar : ℕ) (u : ℕ → AgentPair n),
      tStar ≤ mergeTimeBound r μ ε ∧
      IsEpsCluster (dwControlTraj r μ u X tStar) (A₁ ∪ A₂) ε ∧
      ∀ k ∉ A₁ ∪ A₂, dwControlTraj r μ u X tStar k = X k := by
  have hij : i ≠ j := fun heq ↦ Finset.disjoint_left.mp hdisj hi (heq ▸ hj)
  set A := A₁ ∪ A₂
  have hiA : i ∈ A := Finset.mem_union_left A₂ hi
  have hjA : j ∈ A := Finset.mem_union_right A₁ hj
  have hA_ne : A.Nonempty := ⟨i, hiA⟩
  have he₀1_raw : (unorderedPair i j hij).1.1 ∈ A := by
    have h : memPair (unorderedPair i j hij).1.1 (unorderedPair i j hij) := Or.inl rfl
    rw [memPair_unorderedPair] at h
    rcases h with h1 | h1
    · rw [h1]; exact hiA
    · rw [h1]; exact hjA
  have he₀2_raw : (unorderedPair i j hij).1.2 ∈ A := by
    have h : memPair (unorderedPair i j hij).1.2 (unorderedPair i j hij) := Or.inr rfl
    rw [memPair_unorderedPair] at h
    rcases h with h2 | h2
    · rw [h2]; exact hiA
    · rw [h2]; exact hjA
  set e₀ := unorderedPair i j hij
  set t₁ := pullSteps r μ i j X
  set v₁ : ℕ → AgentPair n := fun _ ↦ e₀
  set Z₁ := dwControlTraj r μ v₁ X t₁
  have ht₁_le : t₁ ≤ pullBound r μ := pullSteps_le_pullBound hr hμ hX_ji
  have hv₁_all : ∀ s, ∀ k, memPair k (v₁ s) → k ∈ A := by
    intro s k hk; dsimp only [v₁, e₀] at hk; rw [memPair_unorderedPair] at hk
    rcases hk with rfl | rfl <;> assumption
  obtain ⟨lam₁, delta₁, hdec₁, hclose₁, hi_lo₁, hi_hi₁⟩ :=
    step1_decomp hr hμ hε_pos hε_le hdisj hi hj hX_ji hA₁_cl hA₂_cl
  obtain ⟨T₅, v₅, hT₅, hv₅_mem, hdiam₅⟩ :=
    step5_to_rMin_cluster hr hμ hε_pos hε_le hiA e₀ he₀1_raw he₀2_raw
      hX_ji hdec₁ hclose₁ hi_lo₁ hi_hi₁
  let v₅' : ℕ → AgentPair n := fun s ↦ if s < T₅ then v₅ s else e₀
  have hv₅'_all : ∀ s, ∀ k, memPair k (v₅' s) → k ∈ A := fun s k hk ↦ by
    dsimp only [v₅'] at hk; split_ifs at hk with hsT₅
    · exact hv₅_mem s hsT₅ k hk
    · exact hv₁_all 0 k hk
  have htraj₅ : dwControlTraj r μ v₅' Z₁ T₅ = dwControlTraj r μ v₅ Z₁ T₅ :=
    dwControlTraj_congr_lt r μ v₅' v₅ Z₁ T₅
      (fun s hs ↦ ite_eq_left_iff.mpr fun h ↦ absurd hs h)
  set T₁₅ := t₁ + T₅
  set v₁₅ := spliceCtrl t₁ v₁ v₅'
  set Z₅ := dwControlTraj r μ v₁₅ X T₁₅
  have hZ₅_eq : Z₅ = dwControlTraj r μ v₅' Z₁ T₅ := dwControlTraj_spliceCtrl_add r μ t₁ v₁ v₅' X T₅
  have hdiam₅' : clusterDiam Z₅ A ≤ rMin r := by rw [hZ₅_eq, htraj₅]; exact hdiam₅
  have hv₁₅_all : ∀ s, ∀ k, memPair k (v₁₅ s) → k ∈ A :=
    memPair_spliceCtrl t₁ (fun s _ k hk ↦ hv₁_all s k hk) hv₅'_all
  set T₆ := step6Steps r μ ε
  set v₆ := greedyCtrl A r μ e₀ Z₅
  obtain ⟨hv₆_mem, hdiam₆⟩ :=
    greedy_to_eps_cluster hr hμ hε_pos hε_le hA_ne e₀ he₀1_raw he₀2_raw hdiam₅'
  refine ⟨T₁₅ + T₆, spliceCtrl T₁₅ v₁₅ v₆, ?_, ⟨hA_ne, ?_⟩, ?_⟩
  · calc T₁₅ + T₆ = t₁ + T₅ + T₆ := rfl
      _ ≤ pullBound r μ + step5Rounds r μ * pullBound r μ + step6Steps r μ ε :=
          Nat.add_le_add (Nat.add_le_add ht₁_le hT₅) le_rfl
      _ = (1 + step5Rounds r μ) * pullBound r μ + step6Steps r μ ε := by ring
      _ = mergeTimeBound r μ ε := rfl
  · rw [dwControlTraj_spliceCtrl_add]; exact hdiam₆
  · intro k hk
    exact traj_outside_unchanged r μ (spliceCtrl T₁₅ v₁₅ v₆) X A
      (memPair_spliceCtrl T₁₅ (fun s _ k hk ↦ hv₁₅_all s k hk) hv₆_mem) hk (T₁₅ + T₆)

/-- **Lemma `merge`** (`\label{merge}`, Appendix C `\label{proof_merge}`):
if $N_1, N_2$ are disjoint $\varepsilon$-clusters with $\varepsilon \le \varepsilon_0(r, \mu)$ and
there exists at least one directed influence edge between $N_1$ and $N_2$ at state $X$, then there
exist $t^* \le \mathrm{mergeTimeBound}(r, \mu, \varepsilon)$ and a deterministic DW-control sequence
$u$ such that $N_1 \cup N_2$ is an $\varepsilon$-cluster at time $t^*$ and every agent outside
$N_1 \cup N_2$ keeps its initial opinion. -/
theorem merge_eps_clusters {n d : ℕ} [NeZero n] {r μ : Fin n → ℝ}
    (hr : ValidConfidence r) (hμ : ValidWeights μ) {ε : ℝ}
    (hε_pos : 0 < ε) (hε_le : ε ≤ epsThreshold r μ)
    {X : OpinionState n d} {N₁ N₂ : Finset (Fin n)}
    (hdisj : Disjoint N₁ N₂)
    (hN₁_cl : IsEpsCluster X N₁ ε) (hN₂_cl : IsEpsCluster X N₂ ε)
    (hedge : HasEdgeBetween r X N₁ N₂) :
    ∃ (tStar : ℕ) (u : ℕ → AgentPair n),
      tStar ≤ mergeTimeBound r μ ε ∧
      IsEpsCluster (dwControlTraj r μ u X tStar) (N₁ ∪ N₂) ε ∧
      ∀ k ∉ N₁ ∪ N₂, dwControlTraj r μ u X tStar k = X k := by
  obtain ⟨a, ha, b, hb, hab⟩ := hedge
  have hdist_max : ‖X b - X a‖ ≤ max (r a) (r b) := by
    rcases hab with hab1 | hab2
    · rw [mem_commEdges_iff] at hab1; rw [norm_sub_rev]; exact hab1.trans (le_max_right _ _)
    · rw [mem_commEdges_iff] at hab2; exact hab2.trans (le_max_left _ _)
  rcases le_total (r b) (r a) with hba | hab_r
  · rw [max_eq_left hba] at hdist_max
    exact merge_eps_clusters_directed hr hμ hε_pos hε_le hdisj ha hb hdist_max hN₁_cl hN₂_cl
  · rw [max_eq_right hab_r, norm_sub_rev] at hdist_max
    obtain ⟨tStar, u, ht, hcl, hout⟩ :=
      merge_eps_clusters_directed hr hμ hε_pos hε_le hdisj.symm hb ha hdist_max hN₂_cl hN₁_cl
    rw [Finset.union_comm] at hcl hout
    exact ⟨tStar, u, ht, hcl, hout⟩

end Papers.arxiv_2409_01593
