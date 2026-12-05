module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Ramsey, "A Stackelberg Game based on
   the Secretary Problem: Optimal Response is History Dependent", arXiv:2409.04153 (v1),
   https://arxiv.org/abs/2409.04153. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.List.Intervals
public import Papers.arxiv_2409_04153.SecretaryBasics
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Bayesian Belief Updates and Player 2's Equilibrium Dynamic Program

This module formalizes Section 3 of Ramsey (`arXiv:2409.04153v1`), covering Player 2's Bayesian
posterior recursion (`bayesUpdate`, `historyBelief`), monotonicity and consecutive-arrival lower
bounds, the one-step look-ahead (OSLA) stopping thresholds `oslaThreshold`, dynamic-programming
optimality of the OSLA rule after $n^\ast$ (`p2Value_le_iff_oslaThreshold_le`,
`p2Value_eq_split_cutoff`), and pre-threshold preemption before $n^\ast$ (`p2PreThreshold`,
`p2PreValue_le_div_iff`, `p2PreValue_eq_of_lt_p2PreThreshold`).

## Main declarations

* `Papers.arxiv_2409_04153.p2Rank1JointTrans_div_p2TotalTrans`,
  `Papers.arxiv_2409_04153.bayesUpdate_eq_one_sub`, `Papers.arxiv_2409_04153.lt_bayesUpdate`,
  `Papers.arxiv_2409_04153.bayesUpdate_strictMono_k`,
  `Papers.arxiv_2409_04153.hasDerivAt_bayesUpdate_p`,
  `Papers.arxiv_2409_04153.bayesUpdate_strictMono_p`,
  `Papers.arxiv_2409_04153.div_succ_le_historyBelief`,
  `Papers.arxiv_2409_04153.historyBelief_eq_div_succ_iff`
* `Papers.arxiv_2409_04153.p2OneStepReward_le_iff_oslaThreshold_le`,
  `Papers.arxiv_2409_04153.secondTail_strictAnti`,
  `Papers.arxiv_2409_04153.oslaThreshold_strictAnti`
* `Papers.arxiv_2409_04153.p2Value_eq_p2OneStepReward_of_oslaThreshold_le`,
  `Papers.arxiv_2409_04153.p2Value_le_iff_oslaThreshold_le`,
  `Papers.arxiv_2409_04153.nextAcceptCutoff`, `Papers.arxiv_2409_04153.p2Value_eq_split_cutoff`
* `Papers.arxiv_2409_04153.p2PreValue_eq_sum_arrival`, `Papers.arxiv_2409_04153.p2PreThreshold`,
  `Papers.arxiv_2409_04153.p2PreValue_eq_sum_of_p2PreThreshold_pred_le`,
  `Papers.arxiv_2409_04153.p2PreValue_le_div_iff`,
  `Papers.arxiv_2409_04153.p2PreValue_eq_of_lt_p2PreThreshold`

## Source correspondence

* `\label{totprob}`–`\label{induc1}` (`sec_inc.tex`, lines 551–590): `p2TotalTrans_pos`,
  `p2Rank1JointTrans_div_p2TotalTrans`, `bayesUpdate_eq_one_sub`, `bayesUpdate_zero`,
  `bayesUpdate_one`.
* `\label{prop1}` (`sec_inc.tex`, Proposition 1, lines 592–625): `bayesUpdate_sub_self`,
  `lt_bayesUpdate`, `historyBelief_lt_append_singleton`, `bayesUpdate_strictMono_k`,
  `historyBelief_append_strictMono_k`, `hasDerivAt_bayesUpdate_p`, `bayesUpdate_strictMono_p`,
  `bayesUpdate_succ_div_succ`, `div_succ_le_historyBelief`, `historyBelief_eq_div_succ_iff`.
* `\label{opt3p2}`, `\label{cond11}` (`sec_inc.tex`, lines 639–674):
  `p2PreValue_self`, `p2PreValue_pred_self`, `p2PreValue_eq_sum_arrival`,
  `sum_p2TotalTrans_mul_eq_p2OneStepReward`, `p2OneStepReward_eq_sum`,
  `p2OneStepReward_le_iff_oslaThreshold_le`.
* `\label{prop2}`, `\label{opt5p2}` (`sec_inc.tex`, lines 676–735):
  `secondTail_sub_succ`, `one_add_secondTail_sub_harmTail_lt_succ`, `secondTail_strictAnti`,
  `oslaThreshold_strictAnti`, `oslaThreshold_lt_bayesUpdate`, `p2Value_le_iff_oslaThreshold_le`,
  `nextAcceptCutoff`, `p2Value_eq_split_cutoff`.
* `\label{opt6p2}`, `\label{opt7p2}` (`sec_inc.tex`, lines 736–755): `p2PreValue_succ_le`,
  `p2PreThreshold`, `p2PreValue_le_div_of_le`, `p2PreValue_eq_sum_of_p2PreThreshold_pred_le`,
  `p2PreValue_le_div_iff`, `p2PreValue_eq_of_lt_p2PreThreshold`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_04153

open Finset

private lemma sub_one_pos {n : ℕ} (h : 1 < n) : (0 : ℝ) < (n : ℝ) - 1 := by
  have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h
  linarith

private lemma sub_two_pos {k : ℕ} (h : 2 < k) : (0 : ℝ) < (k : ℝ) - 2 := by
  have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast h
  linarith

/-! ### Part 1: Bayesian posterior derivation -/

private lemma bayesDenom_pos {n k : ℕ} {p : ℝ} (hn : 2 ≤ n) (hnk : n < k) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) : 0 < ((k : ℝ) - 2) * p + 2 * ((n : ℝ) - 1) * (1 - p) := by
  have hn1 := sub_one_pos (by omega : 1 < n); have hk2 := sub_two_pos (by omega : 2 < k)
  rcases eq_or_lt_of_le hp0 with rfl | hp_pos
  · linarith
  · linarith [mul_pos hk2 hp_pos,
      mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * ((n : ℝ) - 1)) (sub_nonneg.mpr hp1)]

private lemma p2TotalTrans_eq_mul {n k : ℕ} (hk : 3 ≤ k) (p : ℝ) :
    p2TotalTrans n k p = ((n : ℝ) / ((k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2))) *
      (((k : ℝ) - 2) * p + 2 * ((n : ℝ) - 1) * (1 - p)) := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk1 := (sub_one_pos (by omega : 1 < k)).ne'
  have hk2 := (sub_two_pos (by omega : 2 < k)).ne'
  rw [p2TotalTrans_apply, p1CandidateTrans_apply, p2Rank2Trans_apply]; field_simp

private lemma p2Rank1JointTrans_eq_mul {n k : ℕ} (hk : 3 ≤ k) (p : ℝ) :
    p2Rank1JointTrans n k p = ((n : ℝ) / ((k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2))) *
      (((k : ℝ) - 2) * p + ((n : ℝ) - 1) * (1 - p)) := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk1 := (sub_one_pos (by omega : 1 < k)).ne'
  have hk2 := (sub_two_pos (by omega : 2 < k)).ne'
  rw [p2Rank1JointTrans_apply, p1CandidateTrans_apply, p2Rank2Trans_apply]; field_simp

/-- Strict positivity of `p2TotalTrans n k p` for $2 \le n < k$ and $p \in [0, 1]$. -/
theorem p2TotalTrans_pos {n k : ℕ} {p : ℝ} (hn : 2 ≤ n) (hnk : n < k) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) : 0 < p2TotalTrans n k p := by
  rw [p2TotalTrans_eq_mul (by omega) p]
  exact mul_pos (div_pos (Nat.cast_pos.mpr (by omega : 0 < n))
    (mul_pos (mul_pos (Nat.cast_pos.mpr (by omega : 0 < k)) (sub_one_pos (by omega : 1 < k)))
      (sub_two_pos (by omega : 2 < k)))) (bayesDenom_pos hn hnk hp0 hp1)

/-- Product form of Bayes' rule for $2 \le n < k$ and $p \in [0, 1]$. -/
theorem p2TotalTrans_mul_bayesUpdate {n k : ℕ} {p : ℝ} (hn : 2 ≤ n) (hnk : n < k) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) : p2TotalTrans n k p * bayesUpdate n k p = p2Rank1JointTrans n k p := by
  rw [p2TotalTrans_eq_mul (by omega), p2Rank1JointTrans_eq_mul (by omega), bayesUpdate_def,
    mul_assoc, mul_div_cancel₀ _ (bayesDenom_pos hn hnk hp0 hp1).ne']

/-- Conditional probability derivation: `p2Rank1JointTrans n k p / p2TotalTrans n k p` equals
`bayesUpdate n k p` for $2 \le n < k$ and $p \in [0, 1]$. -/
theorem p2Rank1JointTrans_div_p2TotalTrans {n k : ℕ} {p : ℝ} (hn : 2 ≤ n) (hnk : n < k)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    p2Rank1JointTrans n k p / p2TotalTrans n k p = bayesUpdate n k p :=
  (div_eq_iff (p2TotalTrans_pos hn hnk hp0 hp1).ne').mpr
    ((p2TotalTrans_mul_bayesUpdate hn hnk hp0 hp1).symm.trans (mul_comm _ _))

/-- Subtracted-ratio formula for `bayesUpdate n k p` when $2 \le n < k$ and $p \in [0, 1]$. -/
theorem bayesUpdate_eq_one_sub {n k : ℕ} {p : ℝ} (hn : 2 ≤ n) (hnk : n < k) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) : bayesUpdate n k p =
      1 - (((n : ℝ) - 1) * (1 - p)) / (((k : ℝ) - 2) * p + 2 * ((n : ℝ) - 1) * (1 - p)) := by
  rw [bayesUpdate_def, one_sub_div (bayesDenom_pos hn hnk hp0 hp1).ne']; congr 1; ring

/-- At prior belief $p = 0$ and $n \ge 2$, `bayesUpdate n k 0 = 1 / 2`. -/
theorem bayesUpdate_zero {n k : ℕ} (hn : 2 ≤ n) : bayesUpdate n k 0 = 1 / 2 := by
  have hn1 := (sub_one_pos (by omega : 1 < n)).ne'; rw [bayesUpdate_def]; field_simp; ring

/-- At prior belief $p = 1$ and $k \ge 3$, `bayesUpdate n k 1 = 1`. -/
theorem bayesUpdate_one {n k : ℕ} (hk : 3 ≤ k) : bayesUpdate n k 1 = 1 := by
  have hk2 := (sub_two_pos (by omega : 2 < k)).ne'; rw [bayesUpdate_def]; simp [hk2]

/-- Strict positivity of `bayesUpdate n k p` for $2 \le n < k$ and $p \in [0, 1]$. -/
theorem bayesUpdate_pos {n k : ℕ} {p : ℝ} (hn : 2 ≤ n) (hnk : n < k) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) : 0 < bayesUpdate n k p := by
  have hn1 := sub_one_pos (by omega : 1 < n); have hk2 := sub_two_pos (by omega : 2 < k)
  rw [bayesUpdate_def]; refine div_pos ?_ (bayesDenom_pos hn hnk hp0 hp1)
  rcases eq_or_lt_of_le hp0 with rfl | hp_pos
  · linarith
  · linarith [mul_pos hk2 hp_pos, mul_nonneg hn1.le (sub_nonneg.mpr hp1)]

/-- Nonnegativity of `bayesUpdate n k p` for $2 \le n < k$ and $p \in [0, 1]$. -/
theorem bayesUpdate_nonneg {n k : ℕ} {p : ℝ} (hn : 2 ≤ n) (hnk : n < k) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) : 0 ≤ bayesUpdate n k p := (bayesUpdate_pos hn hnk hp0 hp1).le

/-- Upper bound `bayesUpdate n k p ≤ 1` for $2 \le n < k$ and $p \in [0, 1]$. -/
theorem bayesUpdate_le_one {n k : ℕ} {p : ℝ} (hn : 2 ≤ n) (hnk : n < k) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) : bayesUpdate n k p ≤ 1 := by
  rw [bayesUpdate_eq_one_sub hn hnk hp0 hp1]
  linarith [div_nonneg (mul_nonneg (sub_one_pos (by omega : 1 < n)).le (sub_nonneg.mpr hp1))
    (bayesDenom_pos hn hnk hp0 hp1).le]

/-- Strict upper bound `bayesUpdate n k p < 1` for $2 \le n < k$ and $p \in [0, 1)$. -/
theorem bayesUpdate_lt_one {n k : ℕ} {p : ℝ} (hn : 2 ≤ n) (hnk : n < k) (hp0 : 0 ≤ p)
    (hp1 : p < 1) : bayesUpdate n k p < 1 := by
  rw [bayesUpdate_eq_one_sub hn hnk hp0 hp1.le]
  linarith [div_pos (mul_pos (sub_one_pos (by omega : 1 < n)) (sub_pos.mpr hp1))
    (bayesDenom_pos hn hnk hp0 hp1.le)]

/-! ### Part 2: Monotonicity and consecutive-arrival properties of posterior beliefs -/

/-- Exact algebraic difference identity for `bayesUpdate n k p - p` ($2 \le n < k$, $p \in [0, 1]$).
-/
theorem bayesUpdate_sub_self {n k : ℕ} {p : ℝ} (hn : 2 ≤ n) (hnk : n < k) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) : bayesUpdate n k p - p =
      (((k : ℝ) - (n : ℝ) - 1) * (p - p ^ 2) + ((n : ℝ) - 1) * (1 - p) ^ 2) /
        (((k : ℝ) - 2) * p + 2 * ((n : ℝ) - 1) * (1 - p)) := by
  rw [bayesUpdate_def, div_sub' (bayesDenom_pos hn hnk hp0 hp1).ne']; congr 1; ring

/-- For $2 \le n < k$ and $0 \le p < 1$, `p < bayesUpdate n k p`. -/
theorem lt_bayesUpdate {n k : ℕ} {p : ℝ} (hn : 2 ≤ n) (hnk : n < k) (hp0 : 0 ≤ p)
    (hp1 : p < 1) : p < bayesUpdate n k p := by
  have hkn : 0 ≤ (k : ℝ) - (n : ℝ) - 1 := by
    have : (n + 1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hnk
    linarith
  have hpos : 0 < bayesUpdate n k p - p := by
    rw [bayesUpdate_sub_self hn hnk hp0 hp1.le]
    exact div_pos (add_pos_of_nonneg_of_pos (mul_nonneg hkn (by nlinarith))
      (mul_pos (sub_one_pos (by omega)) (sq_pos_of_pos (sub_pos.mpr hp1))))
      (bayesDenom_pos hn hnk hp0 hp1.le)
  linarith

/-- Non-strict belief increase `p ≤ bayesUpdate n k p` for $2 \le n < k$ and $p \in [0, 1]$. -/
theorem le_bayesUpdate {n k : ℕ} {p : ℝ} (hn : 2 ≤ n) (hnk : n < k) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) : p ≤ bayesUpdate n k p := by
  rcases eq_or_lt_of_le hp1 with rfl | hlt
  · rw [bayesUpdate_one (by omega)]
  · exact (lt_bayesUpdate hn hnk hp0 hlt).le

private lemma isChain_append_singleton_iff {R : ℕ → ℕ → Prop} {μ : List ℕ} (hμ : μ ≠ []) (k : ℕ) :
    List.IsChain R (μ ++ [k]) ↔ List.IsChain R μ ∧ R (μ.getLast hμ) k := by
  induction μ with
  | nil => contradiction
  | cons a tl ih =>
    cases tl with
    | nil => simp
    | cons b rest =>
      have hne : b :: rest ≠ [] := List.cons_ne_nil b rest
      simp only [List.cons_append, List.isChain_cons_cons, List.getLast_cons hne]
      rw [← List.cons_append, ih hne, and_assoc]

private lemma historyBelief_pos_and_lt_one {μ : List ℕ} (hμ : μ ≠ [])
    (hchain : List.IsChain (· < ·) μ) (hge : ∀ x ∈ μ, 2 ≤ x) :
    0 < historyBelief μ ∧ historyBelief μ < 1 := by
  induction μ using List.reverseRecOn with
  | nil => contradiction
  | append_singleton init k ih =>
    rcases eq_or_ne init [] with rfl | hinit
    · simp; norm_num
    · obtain ⟨hc, hlt⟩ := (isChain_append_singleton_iff hinit k).mp hchain
      have hgi : ∀ x ∈ init, 2 ≤ x := fun x hx ↦ hge x (List.mem_append_left _ hx)
      obtain ⟨hpos, hlt1⟩ := ih hinit hc hgi
      have hn2 := hgi _ (List.getLast_mem hinit)
      rw [historyBelief_append_singleton hinit k]
      exact ⟨bayesUpdate_pos hn2 hlt hpos.le hlt1.le, bayesUpdate_lt_one hn2 hlt hpos.le hlt1⟩

/-- Any nonempty strictly increasing history `μ` with entries at least `2` satisfies
`historyBelief μ < 1`. -/
theorem historyBelief_lt_one {μ : List ℕ} (hμ : μ ≠ []) (hchain : List.IsChain (· < ·) μ)
    (hge : ∀ x ∈ μ, 2 ≤ x) : historyBelief μ < 1 :=
  (historyBelief_pos_and_lt_one hμ hchain hge).2

/-- Appending a later arrival moment `k` to a nonempty strictly increasing history `μ` with
entries at least `2` strictly increases `historyBelief`. -/
theorem historyBelief_lt_append_singleton {μ : List ℕ} {k : ℕ} (hμ : μ ≠ [])
    (hchain : List.IsChain (· < ·) (μ ++ [k])) (hge : ∀ x ∈ μ, 2 ≤ x) :
    historyBelief μ < historyBelief (μ ++ [k]) := by
  obtain ⟨hc, hlt⟩ := (isChain_append_singleton_iff hμ k).mp hchain
  obtain ⟨hpos, hlt1⟩ := historyBelief_pos_and_lt_one hμ hc hge
  rw [historyBelief_append_singleton hμ k]
  exact lt_bayesUpdate (hge _ (List.getLast_mem hμ)) hlt hpos.le hlt1

/-- For fixed $n \ge 2$ and $p \in (0, 1)$, `bayesUpdate n k p` is strictly increasing in $k > n$.
-/
theorem bayesUpdate_strictMono_k {n k₁ k₂ : ℕ} {p : ℝ} (hn : 2 ≤ n) (hnk₁ : n < k₁) (hk : k₁ < k₂)
    (hp0 : 0 < p) (hp1 : p < 1) : bayesUpdate n k₁ p < bayesUpdate n k₂ p := by
  rw [bayesUpdate_eq_one_sub hn hnk₁ hp0.le hp1.le,
    bayesUpdate_eq_one_sub hn (lt_trans hnk₁ hk) hp0.le hp1.le]
  have hden_lt : ((k₁ : ℝ) - 2) * p + 2 * ((n : ℝ) - 1) * (1 - p) <
      ((k₂ : ℝ) - 2) * p + 2 * ((n : ℝ) - 1) * (1 - p) := by
    have : (k₁ : ℝ) < (k₂ : ℝ) := by exact_mod_cast hk
    nlinarith
  linarith [div_lt_div_of_pos_left (mul_pos (sub_one_pos (by omega : 1 < n)) (sub_pos.mpr hp1))
    (bayesDenom_pos hn hnk₁ hp0.le hp1.le) hden_lt]

/-- For fixed $n \ge 2$ and $p \in [0, 1]$, `bayesUpdate n k p` is non-decreasing in $k > n$. -/
theorem bayesUpdate_mono_k {n k₁ k₂ : ℕ} {p : ℝ} (hn : 2 ≤ n) (hnk₁ : n < k₁) (hk : k₁ ≤ k₂)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : bayesUpdate n k₁ p ≤ bayesUpdate n k₂ p := by
  rw [bayesUpdate_eq_one_sub hn hnk₁ hp0 hp1,
    bayesUpdate_eq_one_sub hn (lt_of_lt_of_le hnk₁ hk) hp0 hp1]
  have hden_le : ((k₁ : ℝ) - 2) * p + 2 * ((n : ℝ) - 1) * (1 - p) ≤
      ((k₂ : ℝ) - 2) * p + 2 * ((n : ℝ) - 1) * (1 - p) := by
    have : (k₁ : ℝ) ≤ (k₂ : ℝ) := by exact_mod_cast hk
    nlinarith
  linarith [div_le_div_of_nonneg_left
    (mul_nonneg (sub_one_pos (by omega : 1 < n)).le (sub_nonneg.mpr hp1))
    (bayesDenom_pos hn hnk₁ hp0 hp1) hden_le]

/-- For any nonempty strictly increasing history `μ` with entries at least `2` and $k_1 < k_2$
strictly after `μ`, `historyBelief (μ ++ [k₁]) < historyBelief (μ ++ [k₂])`. -/
theorem historyBelief_append_strictMono_k {μ : List ℕ} {k₁ k₂ : ℕ} (hμ : μ ≠ [])
    (hchain : List.IsChain (· < ·) (μ ++ [k₁])) (hk : k₁ < k₂) (hge : ∀ x ∈ μ, 2 ≤ x) :
    historyBelief (μ ++ [k₁]) < historyBelief (μ ++ [k₂]) := by
  obtain ⟨hc, hlt⟩ := (isChain_append_singleton_iff hμ k₁).mp hchain
  obtain ⟨hpos, hlt1⟩ := historyBelief_pos_and_lt_one hμ hc hge
  rw [historyBelief_append_singleton hμ k₁, historyBelief_append_singleton hμ k₂]
  exact bayesUpdate_strictMono_k (hge _ (List.getLast_mem hμ)) hlt hk hpos hlt1

/-- Derivative of `bayesUpdate n k` with respect to $p \in [0, 1]$ for $2 \le n < k$. -/
theorem hasDerivAt_bayesUpdate_p {n k : ℕ} {p : ℝ} (hn : 2 ≤ n) (hnk : n < k)
    (hp : p ∈ Set.Icc (0 : ℝ) 1) : HasDerivAt (bayesUpdate n k)
      ((((n : ℝ) - 1) * ((k : ℝ) - 2)) /
        (((k : ℝ) - 2) * p + 2 * ((n : ℝ) - 1) * (1 - p)) ^ 2) p := by
  have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x) (0 - 1) p :=
    (hasDerivAt_const p (1 : ℝ)).sub (hasDerivAt_id p)
  have hnum := ((hasDerivAt_id p).const_mul ((k : ℝ) - 2)).add (h1.const_mul ((n : ℝ) - 1))
  have hden_d := ((hasDerivAt_id p).const_mul ((k : ℝ) - 2)).add
    (h1.const_mul (2 * ((n : ℝ) - 1)))
  have hfun : bayesUpdate n k =
      ((fun y : ℝ ↦ ((k : ℝ) - 2) * id y) + fun y ↦ ((n : ℝ) - 1) * (1 - y)) /
        ((fun y : ℝ ↦ ((k : ℝ) - 2) * id y) + fun y ↦ 2 * ((n : ℝ) - 1) * (1 - y)) := by
    ext x; simp [bayesUpdate_def]
  rw [hfun]
  exact (hnum.div hden_d (bayesDenom_pos hn hnk hp.1 hp.2).ne').congr_deriv (by dsimp; ring)

/-- For fixed $2 \le n < k$, `bayesUpdate n k` is strictly increasing in $p$ on $[0, 1]$. -/
theorem bayesUpdate_strictMono_p {n k : ℕ} {p₁ p₂ : ℝ} (hn : 2 ≤ n) (hnk : n < k)
    (hp₁ : p₁ ∈ Set.Icc (0 : ℝ) 1) (hp₂ : p₂ ∈ Set.Icc (0 : ℝ) 1) (hp : p₁ < p₂) :
    bayesUpdate n k p₁ < bayesUpdate n k p₂ := by
  have hden₁ := bayesDenom_pos hn hnk hp₁.1 hp₁.2; have hden₂ := bayesDenom_pos hn hnk hp₂.1 hp₂.2
  have hdiff : bayesUpdate n k p₂ - bayesUpdate n k p₁ =
      (((n : ℝ) - 1) * ((k : ℝ) - 2) * (p₂ - p₁)) /
        ((((k : ℝ) - 2) * p₂ + 2 * ((n : ℝ) - 1) * (1 - p₂)) *
          (((k : ℝ) - 2) * p₁ + 2 * ((n : ℝ) - 1) * (1 - p₁))) := by
    rw [bayesUpdate_def, bayesUpdate_def, div_sub_div _ _ hden₂.ne' hden₁.ne']; congr 1; ring
  have hpos : 0 < bayesUpdate n k p₂ - bayesUpdate n k p₁ := by
    rw [hdiff]
    exact div_pos (mul_pos (mul_pos (sub_one_pos (by omega)) (sub_two_pos (by omega)))
      (sub_pos.mpr hp)) (mul_pos hden₂ hden₁)
  linarith

/-- For fixed $2 \le n < k$, `bayesUpdate n k` is non-decreasing in $p$ on $[0, 1]$. -/
theorem bayesUpdate_mono_p {n k : ℕ} {p₁ p₂ : ℝ} (hn : 2 ≤ n) (hnk : n < k)
    (hp₁ : p₁ ∈ Set.Icc (0 : ℝ) 1) (hp₂ : p₂ ∈ Set.Icc (0 : ℝ) 1) (hp : p₁ ≤ p₂) :
    bayesUpdate n k p₁ ≤ bayesUpdate n k p₂ := by
  rcases eq_or_lt_of_le hp with rfl | hlt
  · exact le_rfl
  · exact (bayesUpdate_strictMono_p hn hnk hp₁ hp₂ hlt).le

/-- Consecutive-moment evaluation `bayesUpdate n (n + 1) (j / (j + 1)) = (j + 1) / (j + 2)`
($n \ge 2$). -/
theorem bayesUpdate_succ_div_succ {n : ℕ} (hn : 2 ≤ n) (j : ℕ) :
    bayesUpdate n (n + 1) ((j : ℝ) / ((j : ℝ) + 1)) = ((j : ℝ) + 1) / ((j : ℝ) + 2) := by
  have hn1 := (sub_one_pos (by omega : 1 < n)).ne'; have hj1 : (j : ℝ) + 1 ≠ 0 := by positivity
  rw [bayesUpdate_def]
  have hnum : (((n + 1 : ℕ) : ℝ) - 2) * ((j : ℝ) / ((j : ℝ) + 1)) +
      ((n : ℝ) - 1) * (1 - (j : ℝ) / ((j : ℝ) + 1)) = ((n : ℝ) - 1) * 1 := by
    push_cast; field_simp; ring
  have hden : (((n + 1 : ℕ) : ℝ) - 2) * ((j : ℝ) / ((j : ℝ) + 1)) +
      2 * ((n : ℝ) - 1) * (1 - (j : ℝ) / ((j : ℝ) + 1)) =
      ((n : ℝ) - 1) * (((j : ℝ) + 2) / ((j : ℝ) + 1)) := by push_cast; field_simp; ring
  rw [hnum, hden, mul_div_mul_left _ _ hn1, one_div_div]

/-- For any nonempty strictly increasing history `μ` with entries at least `2`,
`(μ.length : ℝ) / (μ.length + 1) ≤ historyBelief μ`. -/
theorem div_succ_le_historyBelief {μ : List ℕ} (hμ : μ ≠ []) (hchain : List.IsChain (· < ·) μ)
    (hge : ∀ x ∈ μ, 2 ≤ x) : (μ.length : ℝ) / ((μ.length : ℝ) + 1) ≤ historyBelief μ := by
  induction μ using List.reverseRecOn with
  | nil => contradiction
  | append_singleton init k ih =>
    rcases eq_or_ne init [] with rfl | hinit
    · simp; norm_num
    · obtain ⟨hc, hlt⟩ := (isChain_append_singleton_iff hinit k).mp hchain
      have hgi : ∀ x ∈ init, 2 ≤ x := fun x hx ↦ hge x (List.mem_append_left _ hx)
      obtain ⟨hpos, hlt1⟩ := historyBelief_pos_and_lt_one hinit hc hgi
      set j := init.length; set n := init.getLast hinit
      have hn2 : 2 ≤ n := hgi _ (List.getLast_mem hinit)
      have hj_mem : (j : ℝ) / ((j : ℝ) + 1) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by positivity, div_le_one_of_le₀ (by linarith) (by positivity)⟩
      rw [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one,
        show (j : ℝ) + 1 + 1 = (j : ℝ) + 2 by ring, historyBelief_append_singleton hinit k,
        ← bayesUpdate_succ_div_succ hn2 j]
      exact (bayesUpdate_mono_p hn2 (by omega : n < n + 1) hj_mem ⟨hpos.le, hlt1.le⟩
        (ih hinit hc hgi)).trans
        (bayesUpdate_mono_k hn2 (by omega : n < n + 1) (by omega) hpos.le hlt1.le)

/-- For any nonempty strictly increasing history `μ` with entries at least `2`,
`historyBelief μ = m / (m + 1)` holds iff the arrival moments in `μ` are consecutive integers. -/
theorem historyBelief_eq_div_succ_iff {μ : List ℕ} (hμ : μ ≠ []) (hchain : List.IsChain (· < ·) μ)
    (hge : ∀ x ∈ μ, 2 ≤ x) : historyBelief μ = (μ.length : ℝ) / ((μ.length : ℝ) + 1) ↔
      List.IsChain (fun a b ↦ b = a + 1) μ := by
  induction μ using List.reverseRecOn with
  | nil => contradiction
  | append_singleton init k ih =>
    rcases eq_or_ne init [] with rfl | hinit
    · simp; norm_num
    · obtain ⟨hc, hlt⟩ := (isChain_append_singleton_iff hinit k).mp hchain
      have hgi : ∀ x ∈ init, 2 ≤ x := fun x hx ↦ hge x (List.mem_append_left _ hx)
      obtain ⟨hpos, hlt1⟩ := historyBelief_pos_and_lt_one hinit hc hgi
      have hle_init := div_succ_le_historyBelief hinit hc hgi
      set j := init.length; set n := init.getLast hinit
      have hn2 : 2 ≤ n := hgi _ (List.getLast_mem hinit)
      have hj_mem : (j : ℝ) / ((j : ℝ) + 1) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by positivity, div_le_one_of_le₀ (by linarith) (by positivity)⟩
      have hp_mem : historyBelief init ∈ Set.Icc (0 : ℝ) 1 := ⟨hpos.le, hlt1.le⟩
      rw [isChain_append_singleton_iff hinit k, List.length_append, List.length_singleton,
        Nat.cast_add, Nat.cast_one, show (j : ℝ) + 1 + 1 = (j : ℝ) + 2 by ring,
        historyBelief_append_singleton hinit k]
      change bayesUpdate n k (historyBelief init) = ((j : ℝ) + 1) / ((j : ℝ) + 2) ↔
        List.IsChain (fun a b ↦ b = a + 1) init ∧ k = n + 1
      refine ⟨fun heq ↦ ?_, fun ⟨hconsec, hk⟩ ↦ ?_⟩
      · have hstep1 := bayesUpdate_mono_p hn2 (by omega : n < n + 1) hj_mem hp_mem hle_init
        have hstep2 := bayesUpdate_mono_k hn2 (by omega : n < n + 1) (by omega : n + 1 ≤ k)
          hpos.le hlt1.le
        have hbase := bayesUpdate_succ_div_succ hn2 j
        have hp_eq : historyBelief init = (j : ℝ) / ((j : ℝ) + 1) := by
          by_contra hne
          linarith [bayesUpdate_strictMono_p hn2 (by omega : n < n + 1) hj_mem hp_mem
            (lt_of_le_of_ne hle_init (Ne.symm hne))]
        have hk_eq : k = n + 1 := by
          by_contra hne
          linarith [bayesUpdate_strictMono_k (k₁ := n + 1) (k₂ := k) hn2
            (by omega) (by omega) hpos hlt1]
        exact ⟨(ih hinit hc hgi).mp hp_eq, hk_eq⟩
      · rw [hk, (ih hinit hc hgi).mpr hconsec]; exact bayesUpdate_succ_div_succ hn2 j

/-! ### Part 3: One-step look-ahead reward and decreasing OSLA thresholds -/

/-- Summing Player 2's total arrival probability weighted by $\frac{k f(n, k, p)}{N}$ over
$k \in \{n + 1, \dots, N\}$ yields `p2OneStepReward N n p` for $n \ge 2$ and $p \in [0, 1]$. -/
theorem sum_p2TotalTrans_mul_eq_p2OneStepReward {N n : ℕ} {p : ℝ} (hn : 2 ≤ n) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) :
    (∑ k ∈ Icc (n + 1) N, p2TotalTrans n k p * (((k : ℝ) * bayesUpdate n k p) / (N : ℝ))) =
      p2OneStepReward N n p := by
  have hterm : ∀ k ∈ Icc (n + 1) N,
      p2TotalTrans n k p * (((k : ℝ) * bayesUpdate n k p) / (N : ℝ)) =
        p * (p1CandidateTrans n k * ((k : ℝ) / (N : ℝ))) +
          (1 - p) * (p2Rank2Trans n k * ((k : ℝ) / (2 * (N : ℝ)))) := fun k hk ↦ by
    rw [mem_Icc] at hk
    rw [show p2TotalTrans n k p * (((k : ℝ) * bayesUpdate n k p) / (N : ℝ)) =
        (p2TotalTrans n k p * bayesUpdate n k p) * ((k : ℝ) / (N : ℝ)) by ring,
      p2TotalTrans_mul_bayesUpdate hn (by omega) hp0 hp1, p2Rank1JointTrans_apply]; ring
  rw [sum_congr rfl hterm, sum_add_distrib, ← mul_sum, ← mul_sum,
    sum_p1CandidateTrans_mul_eq_p1OneStepReward, sum_p2Rank2Trans_mul_eq_p2Rank2OneStepReward,
    p2OneStepReward_def]

/-- Explicit series expansion of Player 2's one-step continuation reward $w(n, p)$. -/
theorem p2OneStepReward_eq_sum (N n : ℕ) (p : ℝ) : p2OneStepReward N n p =
      (((n : ℝ) * p) / (N : ℝ)) * (∑ k ∈ Icc (n + 1) N, 1 / ((k : ℝ) - 1)) +
        (((1 - p) * (n : ℝ) * ((n : ℝ) - 1)) / (N : ℝ)) *
          (∑ k ∈ Icc (n + 1) N, 1 / (((k : ℝ) - 1) * ((k : ℝ) - 2))) := by
  simp only [p2OneStepReward_def, p1OneStepReward_def, p2Rank2OneStepReward_def, harmTail_def,
    secondTail_def, mul_sum]
  congr 1 <;> refine sum_congr rfl fun k _ ↦ by ring

private lemma secondTail_nonneg_of_one_le {N n : ℕ} (hn : 1 ≤ n) : 0 ≤ secondTail N n := by
  rw [secondTail_def]; refine sum_nonneg fun k hk ↦ ?_
  rw [mem_Icc] at hk
  have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  by_cases hk2 : k = 2
  · subst hk2; norm_num
  · exact div_nonneg hn1 (mul_pos (sub_one_pos (by omega)) (sub_two_pos (by omega))).le

/-- Strict positivity of the second tail sum $S_{2,n}$ for $2 \le n < N$. -/
theorem secondTail_pos {N n : ℕ} (hn : 2 ≤ n) (hnN : n < N) : 0 < secondTail N n := by
  rw [secondTail_eq_one_sub hn hnN.le]
  have hlt : (n : ℝ) - 1 < (N : ℝ) - 1 := by
    have : (n : ℝ) < (N : ℝ) := by exact_mod_cast hnN
    linarith
  linarith [(div_lt_one (sub_one_pos (by omega : 1 < N))).mpr hlt]

/-- For $N \ge 1$ and $n > n^\ast$, `0 < 1 + secondTail N n - harmTail N n`. -/
theorem one_add_secondTail_sub_harmTail_pos {N n : ℕ} (hN : 1 ≤ N) (hn : p1Threshold N < n) :
    0 < 1 + secondTail N n - harmTail N n := by
  have h1 := one_le_p1Threshold hN
  linarith [secondTail_nonneg_of_one_le (N := N) (n := n) (by omega),
    harmTail_lt_one_of_p1Threshold_lt hN hn]

/-- Nonnegativity of `oslaThreshold N n` for $N \ge 1$ and $n > n^\ast$. -/
theorem oslaThreshold_nonneg {N n : ℕ} (hN : 1 ≤ N) (hn : p1Threshold N < n) :
    0 ≤ oslaThreshold N n := by
  have h1 := one_le_p1Threshold hN; rw [oslaThreshold_def]
  exact div_nonneg (secondTail_nonneg_of_one_le (by omega))
    (one_add_secondTail_sub_harmTail_pos hN hn).le

/-- Strict positivity `0 < oslaThreshold N n` for $N \ge 1$ and $n^\ast < n < N$. -/
theorem oslaThreshold_pos {N n : ℕ} (hN : 1 ≤ N) (hn : p1Threshold N < n) (hnN : n < N) :
    0 < oslaThreshold N n := by
  have h1 := one_le_p1Threshold hN; rw [oslaThreshold_def]
  exact div_pos (secondTail_pos (by omega) hnN) (one_add_secondTail_sub_harmTail_pos hN hn)

/-- Strict upper bound `oslaThreshold N n < 1` for $N \ge 1$ and $n > n^\ast$. -/
theorem oslaThreshold_lt_one {N n : ℕ} (hN : 1 ≤ N) (hn : p1Threshold N < n) :
    oslaThreshold N n < 1 := by
  rw [oslaThreshold_def, div_lt_one (one_add_secondTail_sub_harmTail_pos hN hn)]
  linarith [harmTail_lt_one_of_p1Threshold_lt hN hn]

/-- Equivalence of Player 2's OSLA acceptance condition: for $N \ge 1$ and $n > n^\ast$,
`p2OneStepReward N n p ≤ (n * p) / N ↔ oslaThreshold N n ≤ p`. -/
theorem p2OneStepReward_le_iff_oslaThreshold_le {N n : ℕ} {p : ℝ} (hN : 1 ≤ N)
    (hn : p1Threshold N < n) :
    p2OneStepReward N n p ≤ ((n : ℝ) * p) / (N : ℝ) ↔ oslaThreshold N n ≤ p := by
  have h1 := one_le_p1Threshold hN
  have hnN_pos : 0 < (n : ℝ) / (N : ℝ) :=
    div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))
  rw [p2OneStepReward_def, p1OneStepReward_def, p2Rank2OneStepReward_def, oslaThreshold_def,
    div_le_iff₀ (one_add_secondTail_sub_harmTail_pos hN hn),
    show p * (((n : ℝ) / (N : ℝ)) * harmTail N n) +
      (1 - p) * (((n : ℝ) / (N : ℝ)) * secondTail N n) =
      ((n : ℝ) / (N : ℝ)) * (p * harmTail N n + (1 - p) * secondTail N n) by ring,
    show ((n : ℝ) * p) / (N : ℝ) = ((n : ℝ) / (N : ℝ)) * p by ring]
  exact ⟨fun h ↦ by linarith [le_of_mul_le_mul_left h hnN_pos],
    fun h ↦ mul_le_mul_of_nonneg_left (by linarith) hnN_pos.le⟩

/-- One-step difference identity for $S_{2,n}$ when $2 \le n < N$. -/
theorem secondTail_sub_succ {N n : ℕ} (hn : 2 ≤ n) (hnN : n < N) :
    secondTail N n - secondTail N (n + 1) =
      1 / (n : ℝ) - ∑ k ∈ Icc (n + 2) N, 1 / (((k : ℝ) - 1) * ((k : ℝ) - 2)) := by
  rw [secondTail_def, secondTail_def]
  have hsplit : Icc (n + 1) N = insert (n + 1) (Icc (n + 2) N) := by
    ext k; simp only [mem_Icc, mem_insert]; omega
  rw [hsplit, sum_insert (by simp)]
  have hn1 := (sub_one_pos (by omega : 1 < n)).ne'
  have hhead : ((n : ℝ) - 1) / ((((n + 1 : ℕ) : ℝ) - 1) * (((n + 1 : ℕ) : ℝ) - 2)) =
      1 / (n : ℝ) := by
    push_cast
    rw [show (n : ℝ) + 1 - 1 = (n : ℝ) by ring, show (n : ℝ) + 1 - 2 = (n : ℝ) - 1 by ring,
      mul_comm (n : ℝ), show (n : ℝ) - 1 = ((n : ℝ) - 1) * 1 by ring]
    nth_rw 1 [show ((n : ℝ) - 1) * 1 * (n : ℝ) = (((n : ℝ) - 1) * 1) * (n : ℝ) by ring]
    field_simp
  have htail : (∑ k ∈ Icc (n + 2) N, ((n : ℝ) - 1) / (((k : ℝ) - 1) * ((k : ℝ) - 2))) -
      (∑ k ∈ Icc (n + 2) N, (((n + 1 : ℕ) : ℝ) - 1) / (((k : ℝ) - 1) * ((k : ℝ) - 2))) =
      -(∑ k ∈ Icc (n + 2) N, 1 / (((k : ℝ) - 1) * ((k : ℝ) - 2))) := by
    rw [← sum_sub_distrib, ← sum_neg_distrib]
    refine sum_congr rfl fun k _ ↦ by push_cast; ring
  linarith

/-- For $2 \le n$ and $n + 1 < N$,
`1 + secondTail N n - harmTail N n < 1 + secondTail N (n + 1) - harmTail N (n + 1)`. -/
theorem one_add_secondTail_sub_harmTail_lt_succ {N n : ℕ} (hn : 2 ≤ n) (hnN : n + 1 < N) :
    1 + secondTail N n - harmTail N n < 1 + secondTail N (n + 1) - harmTail N (n + 1) := by
  have hsum_pos : 0 < ∑ k ∈ Icc (n + 2) N, (1 : ℝ) / (((k : ℝ) - 1) * ((k : ℝ) - 2)) :=
    sum_pos (fun k hk ↦ by
      rw [mem_Icc] at hk
      exact div_pos one_pos (mul_pos (sub_one_pos (by omega)) (sub_two_pos (by omega))))
      ⟨n + 2, mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  linarith [harmTail_sub_succ (by omega : 1 ≤ n) (by omega : n < N),
    secondTail_sub_succ hn (by omega : n < N)]

/-- For $N \ge 1$ and $n^\ast < n < N$, `secondTail N (n + 1) < secondTail N n`. -/
theorem secondTail_strictAnti {N n : ℕ} (hN : 1 ≤ N) (hn : p1Threshold N < n) (hnN : n < N) :
    secondTail N (n + 1) < secondTail N n := by
  have h1 := one_le_p1Threshold hN; have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hbound : (∑ k ∈ Icc (n + 2) N, (1 : ℝ) / (((k : ℝ) - 1) * ((k : ℝ) - 2))) ≤
      (1 / (n : ℝ)) * harmTail N (n + 1) := by
    rw [harmTail_def, mul_sum]; refine sum_le_sum fun k hk ↦ ?_
    rw [mem_Icc] at hk
    have hk_ge : (n : ℝ) + 2 ≤ (k : ℝ) := by exact_mod_cast hk.1
    have hk1_pos := sub_one_pos (by omega : 1 < k)
    exact (one_div_le_one_div_of_le (mul_pos hk1_pos hn_pos)
      (mul_le_mul_of_nonneg_left (by linarith) hk1_pos.le)).trans_eq (by field_simp)
  have hharm_lt : harmTail N (n + 1) < 1 :=
    (harmTail_anti N (by omega : n ≤ n + 1)).trans_lt (harmTail_lt_one_of_p1Threshold_lt hN hn)
  have hmul_lt : (1 / (n : ℝ)) * harmTail N (n + 1) < 1 / (n : ℝ) := by
    simpa using mul_lt_mul_of_pos_left hharm_lt (one_div_pos.mpr hn_pos)
  linarith [secondTail_sub_succ (by omega : 2 ≤ n) hnN]

/-- Strict decrease of $q_n$: `oslaThreshold N (n + 1) < oslaThreshold N n` for $N \ge 1$ and
$n^\ast < n < N$. -/
theorem oslaThreshold_strictAnti {N n : ℕ} (hN : 1 ≤ N) (hn : p1Threshold N < n) (hnN : n < N) :
    oslaThreshold N (n + 1) < oslaThreshold N n := by
  have h1 := one_le_p1Threshold hN
  rcases eq_or_lt_of_le (show n + 1 ≤ N from hnN) with heq | hlt
  · rw [heq, oslaThreshold_self]; exact oslaThreshold_pos hN hn hnN
  · rw [oslaThreshold_def, oslaThreshold_def]
    have hden_pos := one_add_secondTail_sub_harmTail_pos hN hn
    exact (div_lt_div_of_pos_left (secondTail_pos (by omega) hlt) hden_pos
      (one_add_secondTail_sub_harmTail_lt_succ (by omega) hlt)).trans
      (div_lt_div_of_pos_right (secondTail_strictAnti hN hn hnN) hden_pos)

/-- Monotonicity of $q_n$ for $N \ge 1$ and $n^\ast < n \le m \le N$. -/
theorem oslaThreshold_anti {N n m : ℕ} (hN : 1 ≤ N) (hn : p1Threshold N < n) (hnm : n ≤ m)
    (hmN : m ≤ N) : oslaThreshold N m ≤ oslaThreshold N n := by
  induction m, hnm using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    exact (oslaThreshold_strictAnti hN (by omega) (by omega)).le.trans (ih (by omega))

/-! ### Part 4: Stopping-set closure, OSLA optimality, and split DP equation -/

/-- Closure of the OSLA acceptance region under Bayesian updates: if $N \ge 1$,
$n^\ast < n < k \le N$, $p \in [0, 1]$, and `oslaThreshold N n ≤ p`, then
`oslaThreshold N k < bayesUpdate n k p`. -/
theorem oslaThreshold_lt_bayesUpdate {N n k : ℕ} {p : ℝ} (hN : 1 ≤ N) (hn : p1Threshold N < n)
    (hnk : n < k) (hkN : k ≤ N) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hp : oslaThreshold N n ≤ p) :
    oslaThreshold N k < bayesUpdate n k p := by
  have h1 := one_le_p1Threshold hN
  linarith [oslaThreshold_anti hN (by omega : p1Threshold N < n + 1) (by omega) hkN,
    oslaThreshold_strictAnti hN hn (by omega), le_bayesUpdate (by omega) hnk hp0 hp1]

/-- Non-strict OSLA stopping-set closure under Bayesian updates. -/
theorem oslaThreshold_le_bayesUpdate {N n k : ℕ} {p : ℝ} (hN : 1 ≤ N) (hn : p1Threshold N < n)
    (hnk : n < k) (hkN : k ≤ N) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hp : oslaThreshold N n ≤ p) :
    oslaThreshold N k ≤ bayesUpdate n k p :=
  (oslaThreshold_lt_bayesUpdate hN hn hnk hkN hp0 hp1 hp).le

/-- Lower bound `p2OneStepReward N n p ≤ p2Value N n p` for $n \ge 2$ and $p \in [0, 1]$. -/
theorem p2OneStepReward_le_p2Value {N n : ℕ} {p : ℝ} (hn : 2 ≤ n) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    p2OneStepReward N n p ≤ p2Value N n p := by
  by_cases hnN : N ≤ n
  · simp [p2OneStepReward_def, p1OneStepReward_def, p2Rank2OneStepReward_def, hnN]
  · rw [p2Value_of_lt (not_le.mp hnN) p, ← sum_p2TotalTrans_mul_eq_p2OneStepReward hn hp0 hp1]
    refine sum_le_sum fun k hk ↦ ?_
    rw [mem_Icc] at hk
    exact mul_le_mul_of_nonneg_left (le_max_left _ _)
      (p2TotalTrans_pos hn (hnk := by omega) hp0 hp1).le

/-- Whenever $N \ge 1$, $n^\ast < n \le N$, $p \in [0, 1]$, and `oslaThreshold N n ≤ p`,
`p2Value N n p = p2OneStepReward N n p`. -/
theorem p2Value_eq_p2OneStepReward_of_oslaThreshold_le {N n : ℕ} {p : ℝ} (hN : 1 ≤ N)
    (hn : p1Threshold N < n) (hnN : n ≤ N) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hp : oslaThreshold N n ≤ p) : p2Value N n p = p2OneStepReward N n p := by
  have h1 := one_le_p1Threshold hN; have hn2 : 2 ≤ n := by omega
  rcases eq_or_lt_of_le hnN with rfl | hn_lt
  · simp [p2OneStepReward_def, p1OneStepReward_def, p2Rank2OneStepReward_def]
  · rw [p2Value_of_lt hn_lt p, ← sum_p2TotalTrans_mul_eq_p2OneStepReward hn2 hp0 hp1]
    refine sum_congr rfl fun k hk ↦ ?_
    rw [mem_Icc] at hk
    have hnk : n < k := by omega
    have hk_thr : p1Threshold N < k := lt_trans hn hnk
    have hqk := oslaThreshold_le_bayesUpdate hN hn hnk hk.2 hp0 hp1 hp
    have ih := p2Value_eq_p2OneStepReward_of_oslaThreshold_le hN hk_thr hk.2
      (bayesUpdate_nonneg hn2 hnk hp0 hp1) (bayesUpdate_le_one hn2 hnk hp0 hp1) hqk
    rw [max_eq_left (ih.le.trans ((p2OneStepReward_le_iff_oslaThreshold_le hN hk_thr).mpr hqk))]
termination_by N - n

/-- Exact dynamic-programming optimality of the OSLA threshold rule: for $N \ge 1$,
$n^\ast < n \le N$, and $p \in [0, 1]$, `p2Value N n p ≤ (n * p) / N ↔ oslaThreshold N n ≤ p`. -/
theorem p2Value_le_iff_oslaThreshold_le {N n : ℕ} {p : ℝ} (hN : 1 ≤ N) (hn : p1Threshold N < n)
    (hnN : n ≤ N) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    p2Value N n p ≤ ((n : ℝ) * p) / (N : ℝ) ↔ oslaThreshold N n ≤ p := by
  have h1 := one_le_p1Threshold hN
  refine ⟨fun hv ↦ (p2OneStepReward_le_iff_oslaThreshold_le hN hn).mp
    ((p2OneStepReward_le_p2Value (by omega) hp0 hp1).trans hv), fun hq ↦ ?_⟩
  rw [p2Value_eq_p2OneStepReward_of_oslaThreshold_le hN hn hnN hp0 hp1 hq]
  exact (p2OneStepReward_le_iff_oslaThreshold_le hN hn).mpr hq

private lemma find_Ico_getD_spec {a b : ℕ} (hab : a ≤ b) (pred : ℕ → Bool) :
    let c := ((List.Ico a b).find? pred).getD b
    (a ≤ c ∧ c ≤ b) ∧ (c < b → pred c = true) ∧ (∀ x, a ≤ x → x < c → pred x = false) := by
  dsimp only; cases hfind : (List.Ico a b).find? pred with
  | none =>
    exact ⟨⟨hab, le_rfl⟩, fun h ↦ absurd h (lt_irrefl b), fun x hax hxb ↦
      Bool.eq_false_iff.mpr (List.find?_eq_none.mp hfind x (List.Ico.mem.mpr ⟨hax, hxb⟩))⟩
  | some m =>
    simp only [Option.getD_some]
    obtain ⟨ham, hmb⟩ := List.Ico.mem.mp (List.mem_of_find?_eq_some hfind)
    refine ⟨⟨ham, hmb.le⟩, fun _ ↦ List.find?_some hfind, fun x hax hxm ↦ ?_⟩
    rcases List.find?_eq_some_iff_append.mp hfind with ⟨_, xs, ys, hlist, hnot⟩
    have hx_mem : x ∈ xs ++ m :: ys := hlist ▸ List.Ico.mem.mpr ⟨hax, lt_trans hxm hmb⟩
    have hpw : (xs ++ m :: ys).Pairwise (· < ·) := hlist ▸ List.Ico.pairwise_lt a b
    have hys : ∀ y ∈ ys, m < y := (List.pairwise_cons.mp (List.pairwise_append.mp hpw).2.1).1
    rcases List.mem_append.mp hx_mem with hxs | hcons
    · simpa using hnot x hxs
    · rcases List.mem_cons.mp hcons with rfl | hmem_ys
      · exact absurd hxm (lt_irrefl x)
      · exact absurd (hys x hmem_ys) (not_lt.mpr hxm.le)

/-- The smallest arrival moment $k \in \{n + 1, \dots, N\}$ at which `bayesUpdate n k p` reaches or
exceeds `oslaThreshold N k`, defaulting to $N + 1$. -/
noncomputable def nextAcceptCutoff (N n : ℕ) (p : ℝ) : ℕ :=
  ((List.Ico (n + 1) (N + 1)).find?
    (fun k ↦ @decide (oslaThreshold N k ≤ bayesUpdate n k p) (Classical.propDecidable _))).getD
      (N + 1)

theorem nextAcceptCutoff_def (N n : ℕ) (p : ℝ) : nextAcceptCutoff N n p =
      ((List.Ico (n + 1) (N + 1)).find?
        (fun k ↦ @decide (oslaThreshold N k ≤ bayesUpdate n k p) (Classical.propDecidable _))).getD
          (N + 1) := rfl

/-- For $2 \le n < N$ and $p \in [0, 1]$, `nextAcceptCutoff N n p` lies in $\{n + 1, \dots, N\}$. -/
theorem nextAcceptCutoff_mem_Icc {N n : ℕ} {p : ℝ} (hn : 2 ≤ n) (hnN : n < N) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) : nextAcceptCutoff N n p ∈ Icc (n + 1) N := by
  obtain ⟨⟨hge, _⟩, _, hnot⟩ := find_Ico_getD_spec (by omega : n + 1 ≤ N + 1)
    (fun k ↦ @decide (oslaThreshold N k ≤ bayesUpdate n k p) (Classical.propDecidable _))
  rw [← nextAcceptCutoff_def] at hge hnot; refine mem_Icc.mpr ⟨hge, ?_⟩
  by_contra! hgt
  have hfalse := hnot N (by omega) hgt
  simp only [decide_eq_false_iff_not, oslaThreshold_self, not_le] at hfalse
  linarith [bayesUpdate_nonneg hn hnN hp0 hp1]

/-- For $k \in \{n + 1, \dots, k_0 - 1\}$ strictly before `nextAcceptCutoff N n p`,
`bayesUpdate n k p < oslaThreshold N k`. -/
theorem bayesUpdate_lt_oslaThreshold_of_mem_Icc {N n k : ℕ} {p : ℝ} (hnN : n < N)
    (hk : k ∈ Icc (n + 1) (nextAcceptCutoff N n p - 1)) :
    bayesUpdate n k p < oslaThreshold N k := by
  obtain ⟨⟨hge, _⟩, _, hnot⟩ := find_Ico_getD_spec (by omega : n + 1 ≤ N + 1)
    (fun m ↦ @decide (oslaThreshold N m ≤ bayesUpdate n m p) (Classical.propDecidable _))
  rw [← nextAcceptCutoff_def] at hge hnot; rw [mem_Icc] at hk
  simpa [decide_eq_false_iff_not] using hnot k hk.1 (by omega)

/-- For $N \ge 1$, $n^\ast \le n$, $2 \le n < N$, $p \in [0, 1]$, and $k \in \{k_0, \dots, N\}$,
`oslaThreshold N k ≤ bayesUpdate n k p`. -/
theorem oslaThreshold_le_bayesUpdate_of_mem_Icc {N n k : ℕ} {p : ℝ} (hN : 1 ≤ N)
    (hn_thr : p1Threshold N ≤ n) (hn : 2 ≤ n) (hnN : n < N) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hk : k ∈ Icc (nextAcceptCutoff N n p) N) : oslaThreshold N k ≤ bayesUpdate n k p := by
  obtain ⟨⟨hge, _⟩, htrue, _⟩ := find_Ico_getD_spec (by omega : n + 1 ≤ N + 1)
    (fun m ↦ @decide (oslaThreshold N m ≤ bayesUpdate n m p) (Classical.propDecidable _))
  rw [← nextAcceptCutoff_def] at hge htrue; rw [mem_Icc] at hk
  have hk₀_le : oslaThreshold N (nextAcceptCutoff N n p) ≤
      bayesUpdate n (nextAcceptCutoff N n p) p := by
    simpa [decide_eq_true_eq] using htrue (by omega)
  exact (oslaThreshold_anti hN (by omega) hk.1 hk.2).trans
    (hk₀_le.trans (bayesUpdate_mono_k hn (by omega) hk.1 hp0 hp1))

/-- Split dynamic-programming equation for `p2Value N n p` around `nextAcceptCutoff N n p` for
$N \ge 1$, $n^\ast \le n$, $2 \le n < N$, and $p \in [0, 1]$. -/
theorem p2Value_eq_split_cutoff {N n : ℕ} {p : ℝ} (hN : 1 ≤ N) (hn_thr : p1Threshold N ≤ n)
    (hn : 2 ≤ n) (hnN : n < N) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : p2Value N n p =
      (∑ k ∈ Icc (n + 1) (nextAcceptCutoff N n p - 1),
          p2TotalTrans n k p * p2Value N k (bayesUpdate n k p)) +
        ∑ k ∈ Icc (nextAcceptCutoff N n p) N,
          (((n : ℝ) * p) / ((N : ℝ) * ((k : ℝ) - 1)) + ((1 - p) * (n : ℝ) * ((n : ℝ) - 1)) /
            ((N : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2))) := by
  set k₀ := nextAcceptCutoff N n p
  obtain ⟨hk₀_ge, hk₀_le⟩ := mem_Icc.mp (nextAcceptCutoff_mem_Icc hn hnN hp0 hp1)
  have hunion : Icc (n + 1) N = Icc (n + 1) (k₀ - 1) ∪ Icc k₀ N := by
    ext k; simp only [mem_Icc, mem_union]; omega
  have hdisj : Disjoint (Icc (n + 1) (k₀ - 1)) (Icc k₀ N) :=
    disjoint_left.mpr fun k hk1 hk2 ↦ by rw [mem_Icc] at hk1 hk2; omega
  rw [p2Value_of_lt hnN p, hunion, sum_union hdisj]; congr 1
  · refine sum_congr rfl fun k hk ↦ ?_
    have hlt_q := bayesUpdate_lt_oslaThreshold_of_mem_Icc hnN hk; rw [mem_Icc] at hk
    have hnk : n < k := by omega
    have hnot_le : ¬ (p2Value N k (bayesUpdate n k p) ≤
        ((k : ℝ) * bayesUpdate n k p) / (N : ℝ)) := by
      rw [p2Value_le_iff_oslaThreshold_le hN (by omega) (by omega)
        (bayesUpdate_nonneg hn hnk hp0 hp1) (bayesUpdate_le_one hn hnk hp0 hp1)]
      exact not_le.mpr hlt_q
    rw [max_eq_right (le_of_not_ge hnot_le)]
  · refine sum_congr rfl fun k hk ↦ ?_
    have hge_q := oslaThreshold_le_bayesUpdate_of_mem_Icc hN hn_thr hn hnN hp0 hp1 hk
    rw [mem_Icc] at hk; have hnk : n < k := by omega
    have hle_v := (p2Value_le_iff_oslaThreshold_le hN (by omega) hk.2
      (bayesUpdate_nonneg hn hnk hp0 hp1) (bayesUpdate_le_one hn hnk hp0 hp1)).mpr hge_q
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hk1 := (sub_one_pos (by omega : 1 < k)).ne'
    have hk2 := (sub_two_pos (by omega : 2 < k)).ne'
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [max_eq_left hle_v,
      show p2TotalTrans n k p * (((k : ℝ) * bayesUpdate n k p) / (N : ℝ)) =
        (p2TotalTrans n k p * bayesUpdate n k p) * ((k : ℝ) / (N : ℝ)) by ring,
      p2TotalTrans_mul_bayesUpdate hn hnk hp0 hp1, p2Rank1JointTrans_apply,
      p1CandidateTrans_apply, p2Rank2Trans_apply]; field_simp

/-! ### Part 5: Pre-threshold optimality and preemption before $n^\ast$ -/

private lemma p1CandidateTrans_nonneg_of_lt {n k : ℕ} (hk : n < k) : 0 ≤ p1CandidateTrans n k := by
  rw [p1CandidateTrans_apply]; rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | _
  · simp
  · exact div_nonneg (by positivity) (mul_nonneg (sub_one_pos (by omega)).le (by positivity))

private lemma sum_p1CandidateTrans_mul_div_eq {N a b : ℕ} (ha : 1 ≤ a) :
    (∑ k ∈ Icc (a + 1) b, p1CandidateTrans a k * ((k : ℝ) / (N : ℝ))) =
      ((a : ℝ) / (N : ℝ)) * ∑ k ∈ Icc (a + 1) b, 1 / ((k : ℝ) - 1) := by
  rw [mul_sum]; refine sum_congr rfl fun k hk ↦ ?_
  rw [mem_Icc] at hk; have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [p1CandidateTrans_apply]; field_simp

/-- Nonnegativity of `p2Value N n p` for $p \in [0, 1]$. -/
theorem p2Value_nonneg (N n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : 0 ≤ p2Value N n p := by
  by_cases hnN : N ≤ n
  · simp [hnN]
  · rw [p2Value_of_lt (not_le.mp hnN) p]; refine sum_nonneg fun k hk ↦ ?_
    rw [mem_Icc] at hk; rcases n with _ | _ | m
    · simp [p2TotalTrans_apply, p1CandidateTrans_apply, p2Rank2Trans_apply]
    · have hr2 : p2Rank2Trans 1 k = 0 := by rw [p2Rank2Trans_apply]; norm_num
      have htot : 0 ≤ p2TotalTrans 1 k p := by
        rw [p2TotalTrans_apply, hr2, mul_zero, add_zero]
        exact mul_nonneg hp0 (p1CandidateTrans_nonneg_of_lt (by omega))
      have hb : 0 ≤ bayesUpdate 1 k p := by
        rw [bayesUpdate_def]; norm_num; by_cases hz : ((k : ℝ) - 2) * p = 0 <;> simp [hz]
      exact mul_nonneg htot (le_trans (div_nonneg (mul_nonneg (by positivity) hb) (by positivity))
        (le_max_left _ _))
    · have hn2 : 2 ≤ m + 2 := by omega
      have hnk : m + 2 < k := by omega
      exact mul_nonneg (p2TotalTrans_pos hn2 hnk hp0 hp1).le (le_trans
        (div_nonneg (mul_nonneg (by positivity) (bayesUpdate_nonneg hn2 hnk hp0 hp1))
          (by positivity)) (le_max_left _ _))

@[simp]
theorem p2PreValue_self (N : ℕ) : p2PreValue N N = 0 := by
  rw [p2PreValue_of_ge (le_trans (Nat.sub_le _ _) (p1Threshold_le N))]; simp

/-- At moment $n = N - 1$ ($N \ge 1$), `p2PreValue N (N - 1) = 0`. -/
theorem p2PreValue_pred_self {N : ℕ} (hN : 1 ≤ N) : p2PreValue N (N - 1) = 0 := by
  rw [p2PreValue_of_ge (Nat.sub_le_sub_right (p1Threshold_le N) 1), Nat.sub_add_cancel hN,
    Icc_self, sum_singleton, p2Value_self, mul_zero]

/-- Nonnegativity of Player 2's pre-threshold future value `p2PreValue N n`. -/
theorem p2PreValue_nonneg (N n : ℕ) : 0 ≤ p2PreValue N n := by
  by_cases hge : p1Threshold N - 1 ≤ n
  · rw [p2PreValue_of_ge hge]; refine sum_nonneg fun k hk ↦ ?_
    rw [mem_Icc] at hk
    exact mul_nonneg (p1CandidateTrans_nonneg_of_lt (by omega))
      (p2Value_nonneg N k le_rfl zero_le_one)
  · rw [p2PreValue_of_lt (not_le.mp hge)]
    have hmax : 0 ≤ max (((n : ℝ) + 1) / (N : ℝ)) (p2PreValue N (n + 1)) :=
      le_trans (by positivity) (le_max_left _ _)
    have ih : 0 ≤ p2PreValue N (n + 1) := p2PreValue_nonneg N (n + 1)
    positivity
termination_by N - n
decreasing_by have := p1Threshold_le N; omega

/-- Before moment $n^\ast - 1$, `p2PreValue N (n + 1) ≤ p2PreValue N n`. -/
theorem p2PreValue_succ_le {N n : ℕ} (hn : n < p1Threshold N - 1) :
    p2PreValue N (n + 1) ≤ p2PreValue N n := by
  rw [p2PreValue_of_lt hn]
  have hpos : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
  have hmul := mul_le_mul_of_nonneg_left
    (le_max_right (((n : ℝ) + 1) / (N : ℝ)) (p2PreValue N (n + 1))) hpos
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hid : (1 / ((n : ℝ) + 1)) * p2PreValue N (n + 1) +
      ((n : ℝ) / ((n : ℝ) + 1)) * p2PreValue N (n + 1) = p2PreValue N (n + 1) := by
    field_simp; ring
  linarith

/-- Monotonicity of `p2PreValue N` for $n \le m \le n^\ast - 1$. -/
theorem p2PreValue_anti_before_threshold {N n m : ℕ} (hnm : n ≤ m)
    (hm : m ≤ p1Threshold N - 1) : p2PreValue N m ≤ p2PreValue N n := by
  induction m, hnm using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => exact (p2PreValue_succ_le (by omega)).trans (ih (by omega))

/-- Pre-threshold optimality equation by conditioning on the next candidate arrival before $n^\ast$
for $1 \le n < n^\ast - 1$. -/
theorem p2PreValue_eq_sum_arrival {N n : ℕ} (hn1 : 1 ≤ n) (hn : n < p1Threshold N - 1) :
    p2PreValue N n = (∑ k ∈ Icc (n + 1) (p1Threshold N - 1),
        p1CandidateTrans n k * max ((k : ℝ) / (N : ℝ)) (p2PreValue N k)) +
      ((n : ℝ) / ((p1Threshold N - 1 : ℕ) : ℝ)) * p2PreValue N (p1Threshold N - 1) := by
  have hle : n ≤ p1Threshold N - 1 := hn.le; clear hn
  induction hd : p1Threshold N - 1 - n generalizing n with
  | zero =>
    rw [show n = p1Threshold N - 1 by omega]
    simp [div_self (Nat.cast_ne_zero.mpr (by omega : p1Threshold N - 1 ≠ 0) :
      ((p1Threshold N - 1 : ℕ) : ℝ) ≠ 0)]
  | succ d ih =>
    set M := p1Threshold N - 1
    have ih' := ih (n := n + 1) (by omega) (by omega) (by omega)
    have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
    rw [p2PreValue_of_lt (by omega : n < M), ← hcast]; nth_rw 2 [ih']
    have hsplit : Icc (n + 1) M = insert (n + 1) (Icc (n + 2) M) := by
      ext k; simp only [mem_Icc, mem_insert]; omega
    rw [show n + 1 + 1 = n + 2 from rfl, hsplit, sum_insert (by simp)]
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn_succ0 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hhead : 1 / ((n + 1 : ℕ) : ℝ) = p1CandidateTrans n (n + 1) := by
      rw [p1CandidateTrans_apply, hcast, add_sub_cancel_right, ← hcast]; field_simp
    have htail : ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) * (∑ k ∈ Icc (n + 2) M,
          p1CandidateTrans (n + 1) k * max ((k : ℝ) / (N : ℝ)) (p2PreValue N k)) =
        ∑ k ∈ Icc (n + 2) M, p1CandidateTrans n k * max ((k : ℝ) / (N : ℝ)) (p2PreValue N k) := by
      rw [mul_sum]; refine sum_congr rfl fun k hk ↦ ?_
      rw [mem_Icc] at hk
      have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hk1 := (sub_one_pos (by omega : 1 < k)).ne'
      rw [p1CandidateTrans_apply, p1CandidateTrans_apply]; field_simp
    have hsurv : ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) *
        ((((n + 1 : ℕ) : ℝ) / (M : ℝ)) * p2PreValue N M) =
        ((n : ℝ) / (M : ℝ)) * p2PreValue N M := by field_simp
    rw [mul_add, hhead, htail, hsurv, add_assoc]

/-- Player 2's pre-threshold preemption cutoff $n_0$: the smallest moment
$n \in \{1, \dots, n^\ast - 1\}$ at which `p2PreValue N n ≤ n / N`, defaulting to $n^\ast$. -/
noncomputable def p2PreThreshold (N : ℕ) : ℕ :=
  ((List.Ico 1 (p1Threshold N)).find?
    (fun n ↦ @decide (p2PreValue N n ≤ (n : ℝ) / (N : ℝ)) (Classical.propDecidable _))).getD
      (p1Threshold N)

theorem p2PreThreshold_def (N : ℕ) : p2PreThreshold N =
      ((List.Ico 1 (p1Threshold N)).find?
        (fun n ↦ @decide (p2PreValue N n ≤ (n : ℝ) / (N : ℝ)) (Classical.propDecidable _))).getD
          (p1Threshold N) := rfl

/-- For $N \ge 1$, `1 ≤ p2PreThreshold N` and `p2PreThreshold N ≤ p1Threshold N`. -/
theorem p2PreThreshold_bounds {N : ℕ} (hN : 1 ≤ N) :
    1 ≤ p2PreThreshold N ∧ p2PreThreshold N ≤ p1Threshold N :=
  (find_Ico_getD_spec (one_le_p1Threshold hN) _).1

/-- Monotonicity of stopping before $n^\ast$: if $n \le m < n^\ast$ and `p2PreValue N n ≤ n / N`,
then `p2PreValue N m ≤ m / N`. -/
theorem p2PreValue_le_div_of_le {N n m : ℕ} (hnm : n ≤ m) (hm : m < p1Threshold N)
    (hn : p2PreValue N n ≤ (n : ℝ) / (N : ℝ)) : p2PreValue N m ≤ (m : ℝ) / (N : ℝ) :=
  (p2PreValue_anti_before_threshold hnm (by omega)).trans
    (hn.trans (div_le_div_of_nonneg_right (by exact_mod_cast hnm) (by positivity)))

/-- For every moment $m$ with `p2PreThreshold N ≤ m < p1Threshold N`, `p2PreValue N m ≤ m / N`. -/
theorem p2PreValue_le_div_of_p2PreThreshold_le {N m : ℕ} (hge : p2PreThreshold N ≤ m)
    (hm : m < p1Threshold N) : p2PreValue N m ≤ (m : ℝ) / (N : ℝ) := by
  obtain ⟨_, htrue, _⟩ := find_Ico_getD_spec (by omega : 1 ≤ p1Threshold N)
    (fun n ↦ @decide (p2PreValue N n ≤ (n : ℝ) / (N : ℝ)) (Classical.propDecidable _))
  rw [← p2PreThreshold_def] at htrue
  exact p2PreValue_le_div_of_le hge hm (by simpa [decide_eq_true_eq] using htrue (by omega))

/-- For every moment $1 \le n < n_0$, `(n : ℝ) / N < p2PreValue N n`. -/
theorem div_lt_p2PreValue_of_lt_p2PreThreshold {N n : ℕ} (hn1 : 1 ≤ n)
    (hn : n < p2PreThreshold N) : (n : ℝ) / (N : ℝ) < p2PreValue N n := by
  have h1 : 1 ≤ p1Threshold N := by
    by_contra! h0
    simp [p2PreThreshold_def, show p1Threshold N = 0 by omega, List.Ico.eq_nil_of_le] at hn
  obtain ⟨_, _, hnot⟩ := find_Ico_getD_spec h1
    (fun m ↦ @decide (p2PreValue N m ≤ (m : ℝ) / (N : ℝ)) (Classical.propDecidable _))
  rw [← p2PreThreshold_def] at hnot; simpa [decide_eq_false_iff_not] using hnot n hn1 hn

/-- Closed-form pre-threshold reward for $1 \le n < n^\ast - 1$ with `p2PreThreshold N - 1 ≤ n`. -/
theorem p2PreValue_eq_sum_of_p2PreThreshold_pred_le {N n : ℕ} (hn1 : 1 ≤ n)
    (hn0 : p2PreThreshold N - 1 ≤ n) (hn : n < p1Threshold N - 1) : p2PreValue N n =
      ((n : ℝ) / (N : ℝ)) * (∑ k ∈ Icc (n + 1) (p1Threshold N - 1), 1 / ((k : ℝ) - 1)) +
        ((n : ℝ) / ((p1Threshold N - 1 : ℕ) : ℝ)) * p2PreValue N (p1Threshold N - 1) := by
  rw [p2PreValue_eq_sum_arrival hn1 hn, ← sum_p1CandidateTrans_mul_div_eq hn1]; congr 1
  refine sum_congr rfl fun k hk ↦ ?_
  rw [mem_Icc] at hk
  rw [max_eq_left (p2PreValue_le_div_of_p2PreThreshold_le (by omega) (by omega))]

/-- Harmonic stopping characterization before $n^\ast$: for $1 \le n < n^\ast$,
`p2PreValue N n ≤ n / N` iff
$\frac{N v(n^\ast - 1, -1)}{n^\ast - 1} + \sum_{k=n+1}^{n^\ast - 1} \frac{1}{k - 1} \le 1$. -/
theorem p2PreValue_le_div_iff {N n : ℕ} (hn1 : 1 ≤ n) (hn : n < p1Threshold N) :
    p2PreValue N n ≤ (n : ℝ) / (N : ℝ) ↔
      ((N : ℝ) * p2PreValue N (p1Threshold N - 1)) / ((p1Threshold N - 1 : ℕ) : ℝ) +
        (∑ k ∈ Icc (n + 1) (p1Threshold N - 1), 1 / ((k : ℝ) - 1)) ≤ 1 := by
  have hM_pos : (0 : ℝ) < ((p1Threshold N - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    have := p1Threshold_le N; exact Nat.cast_pos.mpr (by omega)
  have hnN_pos : 0 < (n : ℝ) / (N : ℝ) := div_pos (Nat.cast_pos.mpr (by omega)) hN_pos
  rcases eq_or_lt_of_le (by omega : n ≤ p1Threshold N - 1) with heq | hlt
  · rw [heq, Icc_eq_empty (by omega), sum_empty, add_zero, div_le_one hM_pos,
      le_div_iff₀ hN_pos, mul_comm]
  · refine ⟨fun hv ↦ ?_, fun hrhs ↦ ?_⟩
    · have hlower : ((n : ℝ) / (N : ℝ)) *
          (((N : ℝ) * p2PreValue N (p1Threshold N - 1)) / ((p1Threshold N - 1 : ℕ) : ℝ) +
            ∑ k ∈ Icc (n + 1) (p1Threshold N - 1), 1 / ((k : ℝ) - 1)) ≤ p2PreValue N n := by
        rw [p2PreValue_eq_sum_arrival hn1 hlt, mul_add, ← sum_p1CandidateTrans_mul_div_eq hn1]
        have hsum_le := sum_le_sum fun k (hk : k ∈ Icc (n + 1) (p1Threshold N - 1)) ↦
          mul_le_mul_of_nonneg_left (le_max_left ((k : ℝ) / (N : ℝ)) (p2PreValue N k))
            (p1CandidateTrans_nonneg_of_lt (n := n) (k := k) (by rw [mem_Icc] at hk; omega))
        have hsurv : ((n : ℝ) / (N : ℝ)) *
            (((N : ℝ) * p2PreValue N (p1Threshold N - 1)) / ((p1Threshold N - 1 : ℕ) : ℝ)) =
            ((n : ℝ) / ((p1Threshold N - 1 : ℕ) : ℝ)) * p2PreValue N (p1Threshold N - 1) := by
          field_simp
        linarith
      exact le_of_mul_le_mul_left (by simpa using hlower.trans hv) hnN_pos
    · have hall : ∀ k ∈ Icc (n + 1) (p1Threshold N - 1),
          p2PreValue N k ≤ (k : ℝ) / (N : ℝ) := fun k hk ↦ by
        rw [mem_Icc] at hk
        have hsub : (∑ j ∈ Icc (k + 1) (p1Threshold N - 1), (1 : ℝ) / ((j : ℝ) - 1)) ≤
            ∑ j ∈ Icc (n + 1) (p1Threshold N - 1), (1 : ℝ) / ((j : ℝ) - 1) :=
          sum_le_sum_of_subset_of_nonneg (fun j hj ↦ by rw [mem_Icc] at hj ⊢; omega) fun j hj _ ↦ by
            rw [mem_Icc] at hj; exact div_nonneg zero_le_one (sub_one_pos (by omega)).le
        exact (p2PreValue_le_div_iff (by omega) (by omega)).mpr (by linarith)
      have heq_val : p2PreValue N n = ((n : ℝ) / (N : ℝ)) *
          (((N : ℝ) * p2PreValue N (p1Threshold N - 1)) / ((p1Threshold N - 1 : ℕ) : ℝ) +
            ∑ k ∈ Icc (n + 1) (p1Threshold N - 1), 1 / ((k : ℝ) - 1)) := by
        rw [p2PreValue_eq_sum_arrival hn1 hlt, add_comm (((N : ℝ) * _) / _), mul_add,
          ← sum_p1CandidateTrans_mul_div_eq hn1]
        congr 1
        · exact sum_congr rfl fun k hk ↦ by rw [max_eq_left (hall k hk)]
        · field_simp
      rw [heq_val]; simpa using mul_le_mul_of_nonneg_left hrhs hnN_pos.le
termination_by p1Threshold N - n
decreasing_by rw [mem_Icc] at hk; omega

private lemma p2PreValue_eq_succ_of_succ_lt_p2PreThreshold {N n : ℕ}
    (hn : n + 1 < p2PreThreshold N) :
    p2PreValue N n = p2PreValue N (n + 1) := by
  have h1 : 1 ≤ p1Threshold N := by
    by_contra! h0
    simp [p2PreThreshold_def, show p1Threshold N = 0 by omega, List.Ico.eq_nil_of_le] at hn
  have hn0_le := (find_Ico_getD_spec h1
    (fun m ↦ @decide (p2PreValue N m ≤ (m : ℝ) / (N : ℝ)) (Classical.propDecidable _))).1.2
  rw [← p2PreThreshold_def] at hn0_le
  have hlt_val := div_lt_p2PreValue_of_lt_p2PreThreshold (by omega : 1 ≤ n + 1) hn
  rw [p2PreValue_of_lt (by omega : n < p1Threshold N - 1)]
  have hcast : (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) := by push_cast; ring
  have hn_succ0 : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [hcast, max_eq_right hlt_val.le, ← hcast]; field_simp; ring

/-- Constancy of Player 2's future expected reward across all moments $0 \le n < n_0$:
`p2PreValue N n = p2PreValue N (p2PreThreshold N - 1)`. -/
theorem p2PreValue_eq_of_lt_p2PreThreshold {N n : ℕ} (hn : n < p2PreThreshold N) :
    p2PreValue N n = p2PreValue N (p2PreThreshold N - 1) := by
  have hle : n ≤ p2PreThreshold N - 1 := by omega
  induction h : p2PreThreshold N - 1 - n generalizing n with
  | zero => rw [show n = p2PreThreshold N - 1 by omega]
  | succ d ih =>
    rw [p2PreValue_eq_succ_of_succ_lt_p2PreThreshold (by omega)]
    exact ih (by omega) (by omega) (by omega)

end Papers.arxiv_2409_04153
