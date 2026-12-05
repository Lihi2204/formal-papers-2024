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
public import Papers.arxiv_2409_04153.ValueMonotonicity
public import Papers.arxiv_2409_04153.FiniteExamples
/-!
# Near-Optimal Solution Based on Candidate Counts (Ramsey, `arXiv:2409.04153v1`, §4)

Cutoffs $K(n)$, thresholds $n_m$, candidate cap $m_0$, approximate value functions $v^a(n, m)$
and $v^a(n, -1)$, cutoff $n_0^a$, Lemma 2, actual-payoff sandwich bounds, exact coincidence on
small horizons $N \in \{3, \dots, 10, 20\}$, and Example 2 ($N = 50$, `< 0.001%` relative gap).

## Main declarations
* `Papers.arxiv_2409_04153.nearOptOneStepReward`,
  `Papers.arxiv_2409_04153.nearOptCandCutoff`,
  `Papers.arxiv_2409_04153.nearOptTimeThreshold`,
  `Papers.arxiv_2409_04153.nearOptMaxCand`
* `Papers.arxiv_2409_04153.nearOptValue`, `Papers.arxiv_2409_04153.nearOptPreValue`,
  `Papers.arxiv_2409_04153.nearOptPreThreshold`
* `Papers.arxiv_2409_04153.nearOptActualValue`,
  `Papers.arxiv_2409_04153.nearOptActualPreValue`,
  `Papers.arxiv_2409_04153.nearOptValue_le_nearOptActualValue_le_p2Value`,
  `Papers.arxiv_2409_04153.nearOptValue_le_p2Value_historyBelief`,
  `Papers.arxiv_2409_04153.nearOptPreValue_le_p2PreValue`,
  `Papers.arxiv_2409_04153.nearOptPreValue_eq_p2PreValue_small_horizons`
* `Papers.arxiv_2409_04153.nearOptMaxCand_50`,
  `Papers.arxiv_2409_04153.nearOptPreThreshold_50`,
  `Papers.arxiv_2409_04153.nearOptPreValue_50_zero_bounds`,
  `Papers.arxiv_2409_04153.nearOptPreValue_50_rel_gap_lt`

## Source correspondence
* `\label{app1}`, `\label{app2}` (`sec_inc.tex`, lines 965–1022):
  `nearOptOneStepReward`, `nearOptCandCutoff`, `nearOptTimeThreshold`, `nearOptMaxCand`,
  `nearOptValue_eq_nearOptOneStepReward`, `nearOptValue_eq_app2`.
* `\label{lemma2}` (`sec_inc.tex`, lines 1034–1037): `nearOptValue_le_p2Value`,
  `nearOptValue_le_p2Value_historyBelief`, `nearOptPreValue_le_p2PreValue`.
* `\label{ex2}`, `\label{exam21}`–`\label{bounda}` (`sec_inc.tex`, lines 1042–1156):
  `nearOptCandCutoff_50_20`–`nearOptPreValue_50_zero_bounds`,
  `nearOptPreValue_50_rel_gap_lt`, `nearOptPreValue_eq_p2PreValue_small_horizons`.

## Formalization Notes
* Equation `(\ref{exam23})` (`sec_inc.tex`, line 1082) prints coefficient $7/5$ instead of $14/5$
  on the second sum in $v^a(21, 2)$; see `nearOptValue_50_21_two`, `ex2_exam23_literal_ne`.
* Equation `(\ref{exam26})` (`sec_inc.tex`, line 1108) prints denominator $100$ instead of $50$
  in $v^a(n, 0)$ for $n \ge 28$; see `nearOptValue_50_zero_ge`, `ex2_exam26_literal_ne`.
* Equation `(\ref{app2})` (`sec_inc.tex`, line 1013) prints $(j-1)(j-2)$ for $(k-1)(k-2)$.
-/
public section
namespace Papers.arxiv_2409_04153
open Finset
section
local notation "p1T" => p1Threshold
local notation "w1" => p1OneStepReward
local notation "hT" => harmTail
local notation "sT" => secondTail
local notation "bU" => bayesUpdate
local notation "p2V" => p2Value
local notation "p2T" => p2TotalTrans
local notation "p1c" => p1CandidateTrans
local notation "p2r" => p2Rank2Trans
local notation "p2Tp" => p2TotalTrans_pos
local notation "p2Tb" => p2TotalTrans_mul_bayesUpdate
local notation "p2j" => p2Rank1JointTrans_apply
local notation "p1N" => p1Threshold_le
local notation "p1_1" => one_le_p1Threshold
local notation "p2Vl" => p2Value_of_lt
local notation "p2Ta" => p2TotalTrans_apply
local notation "p1ca" => p1CandidateTrans_apply
local notation "p2ra" => p2Rank2Trans_apply
local notation "bU1" => bayesUpdate_one
local notation "bU0" => bayesUpdate_zero
private lemma s1p {n : ℕ} (h : 1 < n) : (0 : ℝ) < n - 1 := sub_pos.mpr (by exact_mod_cast h)
private lemma s2p {k : ℕ} (h : 2 < k) : (0 : ℝ) < k - 2 := sub_pos.mpr (by exact_mod_cast h)
private lemma cne {k : ℕ} (hk : 1 ≤ k) : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
private lemma mlm {a b c : ℝ} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b :=
  mul_le_mul_of_nonneg_left h hc
private lemma np (n : ℕ) : (0 : ℝ) < n + 1 := by positivity
private lemma c1 (n : ℕ) : ((n + 1 : ℕ) : ℝ) = n + 1 := by push_cast; ring
private lemma ncp {n : ℕ} (h : 0 < n) : (0 : ℝ) < n := Nat.cast_pos.mpr h
private lemma itL {P : Prop} {α : Type*} [Decidable P] {a b : α} (h : P) :
    (if P then a else b) = a := ite_eq_left_iff.mpr fun hn ↦ absurd h hn
private lemma itR {P : Prop} {α : Type*} [Decidable P] {a b : α} (h : ¬P) :
    (if P then a else b) = b := ite_eq_right_iff.mpr fun hp ↦ absurd hp h
private lemma icc_ins {n N : ℕ} (h : n < N) : Icc (n + 1) N = insert (n + 1) (Icc (n + 2) N) := by
  ext k; simp only [mem_Icc, mem_insert]; omega
private lemma sum_icc_split (f : ℕ → ℝ) {a b N : ℕ} (hab : a ≤ b + 1) (hbN : b ≤ N) :
    (∑ k ∈ Icc a N, f k) = (∑ k ∈ Icc a b, f k) + ∑ k ∈ Icc (b + 1) N, f k := by
  rw [show Icc a N = Icc a b ∪ Icc (b + 1) N by ext k; simp [mem_Icc]; omega, sum_union
    (disjoint_left.mpr fun k h1 h2 ↦ by rw [mem_Icc] at h1 h2; omega)]
private lemma icc_congr {a b : ℕ} {f g : ℕ → ℝ} (h : ∀ k, a ≤ k → k ≤ b → f k = g k) :
    ∑ k ∈ Icc a b, f k = ∑ k ∈ Icc a b, g k :=
  sum_congr rfl fun k hk ↦ h k (mem_Icc.mp hk).1 (mem_Icc.mp hk).2
private lemma icc_le {a b : ℕ} {f g : ℕ → ℝ} (h : ∀ k, a ≤ k → k ≤ b → f k ≤ g k) :
    ∑ k ∈ Icc a b, f k ≤ ∑ k ∈ Icc a b, g k :=
  sum_le_sum fun k hk ↦ h k (mem_Icc.mp hk).1 (mem_Icc.mp hk).2
private lemma sub_hsum {a b c d : ℕ} (h1 : c ≤ a) (h2 : b ≤ d) (hc : 2 ≤ c) :
    ∑ k ∈ Icc a b, (1 : ℝ) / (k - 1) ≤ ∑ k ∈ Icc c d, (1 : ℝ) / (k - 1) :=
  sum_le_sum_of_subset_of_nonneg (fun k hk ↦ by rw [mem_Icc] at hk ⊢; omega)
    fun k hk _ ↦ by rw [mem_Icc] at hk; exact div_nonneg zero_le_one (s1p (by omega)).le
private lemma p1c_nn {n k : ℕ} (hk : n < k) : 0 ≤ p1c n k := by
  rw [p1ca]; rcases Nat.eq_zero_or_pos n with rfl | _ <;>
    [simp; exact div_nonneg (by positivity) (mul_nonneg (s1p (by omega)).le (by positivity))]
private lemma fsp {a b : ℕ} (hab : a ≤ b) (P : ℕ → Prop) : let c := ((List.Ico a b).find?
    (fun n ↦ @decide (P n) (Classical.propDecidable _))).getD b
    (a ≤ c ∧ c ≤ b) ∧ (c < b → P c) ∧ (∀ x, a ≤ x → x < c → ¬ P x) := by
  dsimp only; set p := fun n ↦ @decide (P n) (Classical.propDecidable _)
  rcases hf : (List.Ico a b).find? p with _ | m
  · exact ⟨⟨hab, le_rfl⟩, fun h ↦ absurd h (lt_irrefl b), fun x h1 h2 ↦ by
      simpa [p] using List.find?_eq_none.mp hf x (List.Ico.mem.mpr ⟨h1, h2⟩)⟩
  · obtain ⟨ham, hmb⟩ := List.Ico.mem.mp (List.mem_of_find?_eq_some hf)
    obtain ⟨_, xs, ys, hl, hn⟩ := List.find?_eq_some_iff_append.mp hf
    have hpw := (List.pairwise_cons.mp (List.pairwise_append.mp (hl ▸ List.Ico.pairwise_lt a b :
      (xs ++ m :: ys).Pairwise (· < ·))).2.1).1
    refine ⟨⟨ham, hmb.le⟩, fun _ ↦ by simpa [p] using List.find?_some hf, fun x hax hxm ↦ ?_⟩
    rcases List.mem_append.mp (hl ▸ List.Ico.mem.mpr ⟨hax, lt_trans hxm hmb⟩) with h1 | h2
    · simpa [p] using hn x h1
    · exact (List.mem_cons.mp h2).elim (fun h ↦ absurd (h ▸ hxm) (lt_irrefl _))
        fun h ↦ absurd (hpw x h) (not_lt.mpr hxm.le)
private lemma p2T1 {n k : ℕ} : p2T n k 1 = p1c n k := by rw [p2Ta]; ring
private lemma p2T0 {n k : ℕ} : p2T n k 0 = p2r n k := by rw [p2Ta]; ring
/-! ### Part 1: Cutoffs $K(n)$, thresholds $n_m$, and candidate cap $m_0$ -/
/-- Estimated one-step expected reward $w^a(n, m) = w(n, m / (m + 1))$. -/
noncomputable def nearOptOneStepReward (N n m : ℕ) : ℝ :=
  p2OneStepReward N n ((m : ℝ) / ((m : ℝ) + 1))
theorem nearOptOneStepReward_def (N n m : ℕ) :
    nearOptOneStepReward N n m = p2OneStepReward N n ((m : ℝ) / ((m : ℝ) + 1)) := by
  rw [nearOptOneStepReward]
@[simp, grind =] theorem nearOptOneStepReward_apply (N n m : ℕ) :
    nearOptOneStepReward N n m = p2OneStepReward N n ((m : ℝ) / ((m : ℝ) + 1)) := by
  rw [nearOptOneStepReward]
/-- Closed-form sum formula for `nearOptOneStepReward N n m` ($w^a(n, m)$). -/
theorem nearOptOneStepReward_eq_sum (N n m : ℕ) : nearOptOneStepReward N n m =
    (((m : ℝ) * (n : ℝ)) / ((N : ℝ) * ((m : ℝ) + 1))) * (∑ k ∈ Icc (n + 1) N, 1 / ((k : ℝ) - 1)) +
      (((n : ℝ) * ((n : ℝ) - 1)) / ((N : ℝ) * ((m : ℝ) + 1))) *
        (∑ k ∈ Icc (n + 1) N, 1 / (((k : ℝ) - 1) * ((k : ℝ) - 2))) := by
  rw [nearOptOneStepReward_def, p2OneStepReward_eq_sum, one_sub_div (np m).ne',
    add_sub_cancel_left]
  congr 1 <;> [rw [← mul_div_assoc, div_div, mul_comm (n : ℝ) m, mul_comm ((m : ℝ) + 1) N];
    rw [show (1 / ((m : ℝ) + 1)) * n * (n - 1) = n * (n - 1) / (m + 1) by ring, div_div,
      mul_comm ((m : ℝ) + 1) N]]
/-- Candidate-count acceptance cutoff $K(n) = \lceil S_{2,n} / (1 - S_{1,n}) \rceil$. -/
noncomputable def nearOptCandCutoff (N n : ℕ) : ℕ :=
  Nat.ceil (secondTail N n / (1 - harmTail N n))
local notation "nCC" => nearOptCandCutoff
theorem nearOptCandCutoff_def (N n : ℕ) :
    nearOptCandCutoff N n = Nat.ceil (secondTail N n / (1 - harmTail N n)) := by
  rw [nearOptCandCutoff]
/-- For `N ≤ n`, the candidate-count cutoff `nearOptCandCutoff N n` vanishes. -/
theorem nearOptCandCutoff_eq_zero_of_le {N n : ℕ} (h : N ≤ n) : nearOptCandCutoff N n = 0 := by
  rw [nearOptCandCutoff_def, secondTail_eq_zero_of_le h, zero_div, Nat.ceil_zero]
@[simp] theorem nearOptCandCutoff_self (N : ℕ) : nearOptCandCutoff N N = 0 :=
  nearOptCandCutoff_eq_zero_of_le le_rfl
/-- Computable rational counterpart of `nearOptCandCutoff`. -/
def nearOptCandCutoffRat (N n : ℕ) : ℕ := Nat.ceil (secondTailRat N n / (1 - harmTailRat N n))
theorem nearOptCandCutoffRat_def (N n : ℕ) :
    nearOptCandCutoffRat N n = Nat.ceil (secondTailRat N n / (1 - harmTailRat N n)) := by
  rw [nearOptCandCutoffRat]
@[simp, grind =] theorem nearOptCandCutoffRat_eq (N n : ℕ) :
    nearOptCandCutoffRat N n = nearOptCandCutoff N n := by
  rw [nearOptCandCutoffRat_def, nearOptCandCutoff_def]
  set q : ℚ := secondTailRat N n / (1 - harmTailRat N n)
  rw [← (show (q : ℝ) = sT N n / (1 - hT N n) by simp [q])]
  exact le_antisymm (Nat.ceil_le.mpr (by exact_mod_cast Nat.le_ceil (q : ℝ)))
    (Nat.ceil_le.mpr (by exact_mod_cast Nat.le_ceil q))
/-- OSLA cutoff comparison `oslaThreshold N n ≤ m / (m + 1) ↔ nearOptCandCutoff N n ≤ m`. -/
theorem oslaThreshold_le_div_succ_iff {N n m : ℕ} (hN : 1 ≤ N) (hn : p1Threshold N < n) :
    oslaThreshold N n ≤ (m : ℝ) / ((m : ℝ) + 1) ↔ nearOptCandCutoff N n ≤ m := by
  rw [oslaThreshold_def, nearOptCandCutoff_def, Nat.ceil_le, div_le_div_iff₀
      (one_add_secondTail_sub_harmTail_pos hN hn) (np m),
    div_le_iff₀ (sub_pos.mpr (harmTail_lt_one_of_p1Threshold_lt hN hn))]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
/-- Near-optimal stopping rule equivalence `w^a(n, m) ≤ n m / (N (m + 1)) ↔ K(n) ≤ m`. -/
theorem nearOptOneStepReward_le_iff {N n m : ℕ} (hN : 1 ≤ N) (hn : p1Threshold N < n) :
    nearOptOneStepReward N n m ≤ ((n : ℝ) * (m : ℝ)) / ((N : ℝ) * ((m : ℝ) + 1)) ↔
      nearOptCandCutoff N n ≤ m := by
  rw [nearOptOneStepReward_def, show ((n : ℝ) * m) / (N * (m + 1)) = (n * (m / (m + 1))) / N by
      rw [← mul_div_assoc, div_div, mul_comm ((m : ℝ) + 1) N],
    p2OneStepReward_le_iff_oslaThreshold_le hN hn, oslaThreshold_le_div_succ_iff hN hn]
/-- Monotonicity: `nearOptCandCutoff N n` ($K(n)$) is non-increasing in `n > p1Threshold N`. -/
theorem nearOptCandCutoff_anti {N n₁ n₂ : ℕ} (hN : 1 ≤ N) (hn₁ : p1Threshold N < n₁)
    (h12 : n₁ ≤ n₂) : nearOptCandCutoff N n₂ ≤ nearOptCandCutoff N n₁ := by
  by_cases hn₂N : n₂ ≤ N
  · exact (oslaThreshold_le_div_succ_iff hN (lt_of_lt_of_le hn₁ h12)).mp ((oslaThreshold_anti hN
      hn₁ h12 hn₂N).trans ((oslaThreshold_le_div_succ_iff hN hn₁).mpr le_rfl))
  · rw [nearOptCandCutoff_eq_zero_of_le (by omega)]; exact Nat.zero_le _
/-- Time threshold $n_m$: smallest $n \in \{n^\ast + 1, \dots, N\}$ with $K(n) \le m$. -/
noncomputable def nearOptTimeThreshold (N m : ℕ) : ℕ :=
  ((List.Ico (p1Threshold N + 1) (N + 1)).find?
    (fun n ↦ @decide (nearOptCandCutoff N n ≤ m) (Classical.propDecidable _))).getD (N + 1)
local notation "nTT" => nearOptTimeThreshold
theorem nearOptTimeThreshold_def (N m : ℕ) : nearOptTimeThreshold N m =
    ((List.Ico (p1Threshold N + 1) (N + 1)).find? (fun n ↦ @decide (nearOptCandCutoff N n ≤ m)
      (Classical.propDecidable _))).getD (N + 1) := by
  rw [nearOptTimeThreshold]
/-- Whenever `p1Threshold N < N`, `nearOptTimeThreshold N m` lies in `Icc (p1Threshold N + 1) N`. -/
theorem nearOptTimeThreshold_mem_Icc {N : ℕ} (hp : p1Threshold N < N) (m : ℕ) :
    nearOptTimeThreshold N m ∈ Icc (p1Threshold N + 1) N := by
  obtain ⟨⟨hge, _⟩, _, hnot⟩ := fsp (by omega : p1T N + 1 ≤ N + 1) (fun n ↦ nCC N n ≤ m)
  rw [← nearOptTimeThreshold_def] at hge hnot
  exact mem_Icc.mpr ⟨hge, by by_contra! hgt; exact hnot N (by omega) hgt (by simp)⟩
/-- Threshold characterization `nearOptCandCutoff N n ≤ m ↔ nearOptTimeThreshold N m ≤ n`. -/
theorem nearOptCandCutoff_le_iff_nearOptTimeThreshold_le {N n : ℕ} (hN : 1 ≤ N)
    (hn : p1Threshold N < n) (hnN : n ≤ N) (m : ℕ) :
    nearOptCandCutoff N n ≤ m ↔ nearOptTimeThreshold N m ≤ n := by
  obtain ⟨⟨hge, _⟩, htrue, hnot⟩ := fsp (by omega : p1T N + 1 ≤ N + 1) (fun k ↦ nCC N k ≤ m)
  rw [← nearOptTimeThreshold_def] at hge htrue hnot
  exact ⟨fun hle ↦ by by_contra! hlt; exact hnot n hn hlt hle,
    fun hnm ↦ (nearOptCandCutoff_anti hN (by omega) hnm).trans (htrue (by omega))⟩
local notation "cc_le_iff" => nearOptCandCutoff_le_iff_nearOptTimeThreshold_le
local notation "tt_mem" => nearOptTimeThreshold_mem_Icc
private lemma osla_div_iff {N n m : ℕ} (hN : 1 ≤ N) (hn : p1T N < n) (hnN : n ≤ N) {r : ℝ}
    (hr : r = m / (m + 1)) : oslaThreshold N n ≤ r ↔ nTT N m ≤ n :=
  hr ▸ (oslaThreshold_le_div_succ_iff hN hn).trans (cc_le_iff hN hn hnN m)
private lemma p1Thr_eq_b {N m : ℕ} (hm : 2 ≤ m) (hmN : m ≤ N) (hle : hT N m ≤ 1)
    (hgt : 1 < hT N (m - 1)) : p1T N = m :=
  (p1Threshold_eq_iff (by omega) hmN).mpr ⟨hle, fun _ _ hnm ↦ hgt.trans_le (harmTail_anti N
    (by omega))⟩
/-- The time thresholds `nearOptTimeThreshold N m` ($n_m$) are non-increasing in `m`. -/
theorem nearOptTimeThreshold_anti {N m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    nearOptTimeThreshold N m₂ ≤ nearOptTimeThreshold N m₁ := by
  by_cases hp : p1T N < N
  · obtain ⟨_, hle⟩ := mem_Icc.mp (tt_mem hp m₁)
    exact (cc_le_iff (by omega) (by omega) hle m₂).mp
      (((cc_le_iff (by omega) (by omega) hle m₁).mpr le_rfl).trans hm)
  · simp [nearOptTimeThreshold_def, le_antisymm (p1N N) (not_lt.mp hp)]
/-- For `n ≥ nearOptTimeThreshold N 1` ($n_1$) and `m ≥ 1`, `nearOptCandCutoff N n ≤ m`. -/
theorem nearOptCandCutoff_le_of_nearOptTimeThreshold_one_le {N n m : ℕ} (hN : 1 ≤ N)
    (hp : p1Threshold N < N) (hn₁ : nearOptTimeThreshold N 1 ≤ n) (hnN : n ≤ N) (hm : 1 ≤ m) :
    nearOptCandCutoff N n ≤ m :=
  have := (mem_Icc.mp (tt_mem hp 1)).1; ((cc_le_iff hN (by omega) hnN 1).mpr hn₁).trans hm
/-- Candidate cap $m_0$: smallest $m \in \{1, \dots, N - n^\ast\}$ with $K(n^\ast + m) \le m$. -/
noncomputable def nearOptMaxCand (N : ℕ) : ℕ :=
  ((List.Ico 1 (N - p1Threshold N + 1)).find?
    (fun m ↦ @decide (nearOptCandCutoff N (p1Threshold N + m) ≤ m)
      (Classical.propDecidable _))).getD 1
local notation "nMC" => nearOptMaxCand
theorem nearOptMaxCand_def (N : ℕ) : nearOptMaxCand N =
    ((List.Ico 1 (N - p1Threshold N + 1)).find? (fun m ↦ @decide (nearOptCandCutoff N
      (p1Threshold N + m) ≤ m) (Classical.propDecidable _))).getD 1 := by
  rw [nearOptMaxCand]
/-- Specification of `nearOptMaxCand N` ($m_0$) as the minimal `m ≥ 1` with `K(n^\ast + m) ≤ m`. -/
theorem nearOptMaxCand_spec {N : ℕ} (_hN : 1 ≤ N) (hp : p1Threshold N < N) :
    (1 ≤ nearOptMaxCand N ∧ nearOptMaxCand N ≤ N - p1Threshold N) ∧
      nearOptCandCutoff N (p1Threshold N + nearOptMaxCand N) ≤ nearOptMaxCand N ∧
      ∀ m, 1 ≤ m → m < nearOptMaxCand N → m < nearOptCandCutoff N (p1Threshold N + m) := by
  set M := N - p1T N; let P := fun m ↦ nCC N (p1T N + m) ≤ m
  obtain ⟨⟨hlo, _⟩, htrue, hnot⟩ := fsp (by omega : 1 ≤ M + 1) P
  have hlt : ((List.Ico 1 (M + 1)).find?
      fun m ↦ @decide (P m) (Classical.propDecidable _)).getD (M + 1) < M + 1 := by
    by_contra! hge; exact hnot M (by omega) (by omega) (by simp [P, show p1T N + M = N by omega])
  have heq : nMC N = ((List.Ico 1 (M + 1)).find?
      fun m ↦ @decide (P m) (Classical.propDecidable _)).getD (M + 1) := by
    rw [nearOptMaxCand_def, show N - p1T N = M from rfl]
    cases hf : (List.Ico 1 (M + 1)).find? (fun m ↦ @decide (P m) (Classical.propDecidable _)) <;>
      simp [hf] at hlt ⊢
  rw [← heq] at hlo htrue hnot hlt
  exact ⟨⟨hlo, by omega⟩, htrue hlt, fun m hm1 hltm ↦ Nat.lt_of_not_ge (hnot m hm1 hltm)⟩
/-- The threshold $n_{m_0}$ does not exceed $n^\ast + m_0$, so the $m_0$-th candidate is always
accepted. -/
theorem nearOptTimeThreshold_nearOptMaxCand_le {N : ℕ} (hN : 1 ≤ N) (hp : p1Threshold N < N) :
    nearOptTimeThreshold N (nearOptMaxCand N) ≤ p1Threshold N + nearOptMaxCand N :=
  have h1 := (nearOptMaxCand_spec hN hp).1
  (cc_le_iff hN (by omega) (by omega) _).mp (nearOptMaxCand_spec hN hp).2.1
/-! ### Part 2: Approximate value functions, preemption, and Lemma 2 -/
/-- Approximate post-threshold expected future reward $v^a(n, m)$. -/
noncomputable def nearOptValue (N n m : ℕ) : ℝ :=
  if N ≤ n then 0 else ∑ k ∈ Icc (n + 1) N, p2TotalTrans n k ((m : ℝ) / ((m : ℝ) + 1)) *
    if nearOptTimeThreshold N (m + 1) ≤ k then ((k : ℝ) * bayesUpdate n k
      ((m : ℝ) / ((m : ℝ) + 1))) / (N : ℝ) else if n < k then nearOptValue N k (m + 1) else 0
termination_by N - n
local notation "nV" => nearOptValue
theorem nearOptValue_def (N n m : ℕ) : nearOptValue N n m = if N ≤ n then 0
    else ∑ k ∈ Icc (n + 1) N, p2TotalTrans n k ((m : ℝ) / ((m : ℝ) + 1)) *
      if nearOptTimeThreshold N (m + 1) ≤ k then
        ((k : ℝ) * bayesUpdate n k ((m : ℝ) / ((m : ℝ) + 1))) / (N : ℝ)
      else if n < k then nearOptValue N k (m + 1) else 0 := by rw [nearOptValue]
@[simp] theorem nearOptValue_of_le {N n : ℕ} (h : N ≤ n) (m : ℕ) : nearOptValue N n m = 0 := by
  rw [nearOptValue_def]; simp [h]
theorem nearOptValue_self (N m : ℕ) : nearOptValue N N m = 0 := nearOptValue_of_le le_rfl m
/-- Recursive expansion of `nearOptValue N n m` for `n < N`. -/
theorem nearOptValue_of_lt {N n : ℕ} (h : n < N) (m : ℕ) :
    nearOptValue N n m = ∑ k ∈ Icc (n + 1) N, p2TotalTrans n k ((m : ℝ) / ((m : ℝ) + 1)) *
      if nearOptTimeThreshold N (m + 1) ≤ k then
        ((k : ℝ) * bayesUpdate n k ((m : ℝ) / ((m : ℝ) + 1))) / (N : ℝ)
      else nearOptValue N k (m + 1) := by
  rw [nearOptValue_def]; simp only [not_le.mpr h, ↓reduceIte]
  exact icc_congr fun k hk _ ↦ by simp [show n < k by omega]
local notation "nVl" => nearOptValue_of_lt
/-- Above `nearOptTimeThreshold N (m + 1) - 1`, `nearOptValue N n m` reduces to
`nearOptOneStepReward N n m`. -/
theorem nearOptValue_eq_nearOptOneStepReward {N n m : ℕ} (hn : 2 ≤ n)
    (hthr : nearOptTimeThreshold N (m + 1) - 1 ≤ n) :
    nearOptValue N n m = nearOptOneStepReward N n m := by
  by_cases hnN : N ≤ n
  · rw [nearOptValue_of_le hnN, nearOptOneStepReward_eq_sum, Icc_eq_empty (by omega)]; simp
  · rw [nVl (not_le.mp hnN), nearOptOneStepReward_def, ← sum_p2TotalTrans_mul_eq_p2OneStepReward
      hn (by positivity) (div_le_one_of_le₀ (by linarith) (np m).le)]
    exact icc_congr fun k hk _ ↦ by rw [itL (by omega)]
/-- Terminal recursion anchor at candidate cap `m₀ - 1`: for `n ≥ n^\ast + m₀ - 1` (`n ≥ 2`),
`nearOptValue N n (m₀ - 1) = nearOptOneStepReward N n (m₀ - 1)`. -/
theorem nearOptValue_maxCand_pred_eq {N n : ℕ} (hN : 1 ≤ N) (hp : p1Threshold N < N)
    (hn : 2 ≤ n) (hge : p1Threshold N + nearOptMaxCand N - 1 ≤ n) :
    nearOptValue N n (nearOptMaxCand N - 1) = nearOptOneStepReward N n (nearOptMaxCand N - 1) :=
  nearOptValue_eq_nearOptOneStepReward hn (by
    have := nearOptTimeThreshold_nearOptMaxCand_le hN hp
    rw [Nat.sub_add_cancel (nearOptMaxCand_spec hN hp).1.1]; omega)
/-- Split recursion formula for `nearOptValue N n m` below `nearOptTimeThreshold N (m + 1)`. -/
theorem nearOptValue_eq_app2 {N n m : ℕ} (hn : 2 ≤ n) (hnN : n < N)
    (hlo : n + 1 ≤ nearOptTimeThreshold N (m + 1)) : nearOptValue N n m =
      (∑ k ∈ Icc (n + 1) (nearOptTimeThreshold N (m + 1) - 1),
          ((((m : ℝ) * (n : ℝ)) / (((m : ℝ) + 1) * (k : ℝ) * ((k : ℝ) - 1))) +
            ((2 * (n : ℝ) * ((n : ℝ) - 1)) /
              (((m : ℝ) + 1) * (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2)))) *
            nearOptValue N k (m + 1)) +
        ∑ k ∈ Icc (nearOptTimeThreshold N (m + 1)) N,
          ((((m : ℝ) * (n : ℝ)) / (((m : ℝ) + 1) * (N : ℝ) * ((k : ℝ) - 1))) +
            (((n : ℝ) * ((n : ℝ) - 1)) /
              (((m : ℝ) + 1) * (N : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2)))) := by
  set nn := nTT N (m + 1); have hN0 := cne (by omega : 1 ≤ N); have hm1 := (np m).ne'
  have hhi : nn ≤ N + 1 := by have := p1N N; exact (fsp (by omega) _).1.2
  have hp1 : (m : ℝ) / ((m : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (np m).le
  rw [nVl hnN, sum_icc_split (N := N) _ (b := nn - 1) (by omega) (by omega),
    show nn - 1 + 1 = nn by omega]; congr 1
  · refine icc_congr fun k hk1 hk2 ↦ ?_; have hk0 := cne (by omega : 1 ≤ k)
    have h1 := (s1p (by omega : 1 < k)).ne'; have h2 := (s2p (by omega : 2 < k)).ne'
    rw [itR (by omega), p2Ta, p1ca, p2ra]; field_simp; ring
  · refine icc_congr fun k hk1 _ ↦ ?_; have hk0 := cne (by omega : 1 ≤ k)
    have h1 := (s1p (by omega : 1 < k)).ne'; have h2 := (s2p (by omega : 2 < k)).ne'
    rw [itL hk1, show p2T n k ((m : ℝ) / ((m : ℝ) + 1)) * (((k : ℝ) * bU n k ((m : ℝ) /
        ((m : ℝ) + 1))) / N) = (p2T n k ((m : ℝ) / ((m : ℝ) + 1)) * bU n k ((m : ℝ) /
          ((m : ℝ) + 1))) * (k / N) by ring, p2Tb hn (by omega) (by positivity) hp1, p2j, p1ca,
      p2ra]; field_simp; ring
/-- Approximate pre-threshold expected future reward $v^a(n, -1)$. -/
noncomputable def nearOptPreValue (N n : ℕ) : ℝ :=
  if p1Threshold N - 1 ≤ n then ∑ k ∈ Icc (n + 1) N, p1CandidateTrans n k * nearOptValue N k 0
  else (1 / ((n : ℝ) + 1)) * max (((n : ℝ) + 1) / (N : ℝ)) (nearOptPreValue N (n + 1)) +
    ((n : ℝ) / ((n : ℝ) + 1)) * nearOptPreValue N (n + 1)
termination_by N - n
decreasing_by have := p1Threshold_le N; omega
local notation "nPV" => nearOptPreValue
theorem nearOptPreValue_def (N n : ℕ) : nearOptPreValue N n =
    if p1Threshold N - 1 ≤ n then ∑ k ∈ Icc (n + 1) N, p1CandidateTrans n k * nearOptValue N k 0
    else (1 / ((n : ℝ) + 1)) * max (((n : ℝ) + 1) / (N : ℝ)) (nearOptPreValue N (n + 1)) +
      ((n : ℝ) / ((n : ℝ) + 1)) * nearOptPreValue N (n + 1) := by rw [nearOptPreValue]
/-- Post-threshold-boundary expression for `nearOptPreValue N n` (`n ≥ p1Threshold N - 1`). -/
theorem nearOptPreValue_of_ge {N n : ℕ} (h : p1Threshold N - 1 ≤ n) :
    nearOptPreValue N n = ∑ k ∈ Icc (n + 1) N, p1CandidateTrans n k * nearOptValue N k 0 := by
  rw [nearOptPreValue_def]; simp [h]
/-- Pre-threshold DP step for `nearOptPreValue N n` (`n < p1Threshold N - 1`). -/
theorem nearOptPreValue_of_lt {N n : ℕ} (h : n < p1Threshold N - 1) : nearOptPreValue N n =
    (1 / ((n : ℝ) + 1)) * max (((n : ℝ) + 1) / (N : ℝ)) (nearOptPreValue N (n + 1)) +
      ((n : ℝ) / ((n : ℝ) + 1)) * nearOptPreValue N (n + 1) := by
  rw [nearOptPreValue_def]; simp [not_le.mpr h]
@[simp] theorem nearOptPreValue_self (N : ℕ) : nearOptPreValue N N = 0 := by
  rw [nearOptPreValue_of_ge (le_trans (Nat.sub_le _ _) (p1N N))]; simp
local notation "nPVg" => nearOptPreValue_of_ge
local notation "nPVl" => nearOptPreValue_of_lt
/-- Before $n^\ast - 1$, `nearOptPreValue N n` is non-increasing in `n`. -/
theorem nearOptPreValue_succ_le {N n : ℕ} (hn : n < p1Threshold N - 1) :
    nearOptPreValue N (n + 1) ≤ nearOptPreValue N n := by
  rw [nPVl hn]; have hn1 := (np n).ne'
  linarith [mlm (le_max_right (((n : ℝ) + 1) / N) (nPV N (n + 1))) (by positivity : (0 : ℝ) ≤
      1 / ((n : ℝ) + 1)), show (1 / ((n : ℝ) + 1) + (n : ℝ) / (n + 1)) * nPV N (n + 1) =
        nPV N (n + 1) by field_simp; ring]
private lemma pre_sum_arr {N n : ℕ} (hn1 : 1 ≤ n) (hn : n < p1T N - 1) : nPV N n =
    (∑ k ∈ Icc (n + 1) (p1T N - 1), p1c n k * max ((k : ℝ) / (N : ℝ)) (nPV N k)) +
      ((n : ℝ) / ((p1T N - 1 : ℕ) : ℝ)) * nPV N (p1T N - 1) := by
  set M := p1T N - 1; have hle : n ≤ M := hn.le; clear hn
  induction hd : M - n generalizing n with
  | zero => rw [show n = M by omega]; simp [div_self (cne (by omega : 1 ≤ M))]
  | succ d ih =>
    have hns := (np n).ne'; have h0 := cne hn1
    have hpc1 : p1c n (n + 1) = 1 / ((n : ℝ) + 1) := by
      rw [p1ca]; push_cast; rw [add_sub_cancel_right]; field_simp
    have hpc2 : ∀ k, n + 2 ≤ k → p1c n k = ((n : ℝ) / ((n : ℝ) + 1)) * p1c (n + 1) k :=
      fun k hk ↦ by
        have hk0 := cne (by omega : 1 ≤ k); have hk1 := (s1p (by omega : 1 < k)).ne'
        rw [p1ca, p1ca]; push_cast; field_simp
    rw [nPVl (by omega : n < M)]
    nth_rw 2 [ih (by omega) (by omega) (by omega)]
    rw [show n + 1 + 1 = n + 2 from rfl, icc_ins (by omega : n < M), sum_insert (by simp),
      mul_add, ← add_assoc]
    congr 1; swap; · rw [c1]; field_simp
    congr 1; · rw [hpc1, c1]
    · rw [mul_sum]; exact icc_congr fun k hk1 _ ↦ by rw [← mul_assoc, ← hpc2 k hk1]
/-- Near-optimal pre-threshold preemption cutoff $n_0^a$. -/
noncomputable def nearOptPreThreshold (N : ℕ) : ℕ :=
  ((List.Ico 1 (p1Threshold N)).find?
    (fun n ↦ @decide (nearOptPreValue N n ≤ (n : ℝ) / (N : ℝ))
      (Classical.propDecidable _))).getD (p1Threshold N)
local notation "nPT" => nearOptPreThreshold
theorem nearOptPreThreshold_def (N : ℕ) : nearOptPreThreshold N =
    ((List.Ico 1 (p1Threshold N)).find? (fun n ↦ @decide (nearOptPreValue N n ≤ (n : ℝ) / (N : ℝ))
      (Classical.propDecidable _))).getD (p1Threshold N) := by
  rw [nearOptPreThreshold]
private lemma one_p1_lt_nPT {N n : ℕ} (hn : n < nPT N) : 1 ≤ p1T N ∧ nPT N ≤ p1T N := by
  have h1 : 1 ≤ p1T N := by
    by_contra! h0
    simp [nearOptPreThreshold_def, show p1T N = 0 by omega, List.Ico.eq_nil_of_le] at hn
  exact ⟨h1, (fsp h1 (fun m ↦ nPV N m ≤ (m : ℝ) / N)).1.2⟩
private lemma pre_le_div {N m : ℕ} (hge : nPT N ≤ m) (hm : m < p1T N) :
    nPV N m ≤ (m : ℝ) / (N : ℝ) := by
  obtain ⟨_, htrue, _⟩ := fsp (by omega : 1 ≤ p1T N) (fun n ↦ nPV N n ≤ (n : ℝ) / N)
  rw [← nearOptPreThreshold_def] at htrue
  have hanti : nPV N m ≤ nPV N (nPT N) := by
    induction m, hge using Nat.le_induction with
    | base => exact le_rfl
    | succ k _ ih => exact (nearOptPreValue_succ_le (by omega)).trans (ih (by omega))
  exact hanti.trans ((htrue (by omega)).trans
    (div_le_div_of_nonneg_right (by exact_mod_cast hge) (Nat.cast_nonneg N)))
private lemma div_lt_pre {N n : ℕ} (hn1 : 1 ≤ n) (hn : n < nPT N) :
    (n : ℝ) / (N : ℝ) < nPV N n := by
  obtain ⟨_, _, hnot⟩ := fsp (one_p1_lt_nPT hn).1 (fun m ↦ nPV N m ≤ (m : ℝ) / N)
  rw [← nearOptPreThreshold_def] at hnot; exact lt_of_not_ge (hnot n hn1 hn)
private lemma sum_p1_div {N a b : ℕ} (ha : 1 ≤ a) :
    (∑ k ∈ Icc (a + 1) b, p1c a k * ((k : ℝ) / (N : ℝ))) =
      ((a : ℝ) / (N : ℝ)) * ∑ k ∈ Icc (a + 1) b, 1 / ((k : ℝ) - 1) := by
  rw [mul_sum]; refine icc_congr fun k hk1 _ ↦ ?_
  have hk0 := cne (by omega : 1 ≤ k); rw [p1ca]; field_simp
/-- Explicit preemption continuation formula for `nearOptPreValue N n` when
`n_0^a - 1 ≤ n < n^\ast - 1`. -/
theorem nearOptPreValue_eq_sum_of_nearOptPreThreshold_pred_le {N n : ℕ} (hn1 : 1 ≤ n)
    (hn0 : nearOptPreThreshold N - 1 ≤ n) (hn : n < p1Threshold N - 1) : nearOptPreValue N n =
      ((n : ℝ) / (N : ℝ)) * (∑ k ∈ Icc (n + 1) (p1Threshold N - 1), 1 / ((k : ℝ) - 1)) +
        ((n : ℝ) / ((p1Threshold N - 1 : ℕ) : ℝ)) * nearOptPreValue N (p1Threshold N - 1) := by
  rw [pre_sum_arr hn1 hn, ← sum_p1_div hn1]; congr 1
  exact icc_congr fun k hk1 hk2 ↦ by rw [max_eq_left (pre_le_div (by omega) (by omega))]
/-- Closed-form criterion for `nearOptPreValue N n ≤ n / N` when `1 ≤ n < p1Threshold N`. -/
theorem nearOptPreValue_le_div_iff {N n : ℕ} (hn1 : 1 ≤ n) (hn : n < p1Threshold N) :
    nearOptPreValue N n ≤ (n : ℝ) / (N : ℝ) ↔
      ((N : ℝ) * nearOptPreValue N (p1Threshold N - 1)) / ((p1Threshold N - 1 : ℕ) : ℝ) +
        (∑ k ∈ Icc (n + 1) (p1Threshold N - 1), 1 / ((k : ℝ) - 1)) ≤ 1 := by
  set M := p1T N - 1; have hM : (0 : ℝ) < M := ncp (by omega)
  have hN : (0 : ℝ) < N := ncp (by have := p1N N; omega)
  have hnN : 0 < (n : ℝ) / N := div_pos (ncp (by omega)) hN
  rcases eq_or_lt_of_le (by omega : n ≤ M) with rfl | hlt
  · rw [Icc_eq_empty (by omega), sum_empty, add_zero, div_le_one hM, le_div_iff₀ hN, mul_comm]
  · set S := ((N : ℝ) * nPV N M) / M + ∑ k ∈ Icc (n + 1) M, 1 / ((k : ℝ) - 1)
    have hS : (n : ℝ) / N * S =
        (∑ k ∈ Icc (n + 1) M, p1c n k * ((k : ℝ) / N)) + (n : ℝ) / M * nPV N M := by
      rw [mul_add, ← sum_p1_div hn1, add_comm]; congr 1; field_simp
    refine ⟨fun hv ↦ le_of_mul_le_mul_left (by simpa using ((by
      rw [hS, pre_sum_arr hn1 hlt]
      exact add_le_add_left (icc_le fun k hk1 _ ↦ mlm (le_max_left _ _) (p1c_nn hk1)) _ :
      (n : ℝ) / N * S ≤ nPV N n).trans hv)) hnN, fun hrhs ↦ ?_⟩
    have hall : ∀ k, n + 1 ≤ k → k ≤ M → nPV N k ≤ (k : ℝ) / N := fun k hk1 hk2 ↦ by
      have hsh : ∑ m ∈ Icc (k + 1) M, (1 : ℝ) / ((m : ℝ) - 1) ≤
          ∑ m ∈ Icc (n + 1) M, (1 : ℝ) / ((m : ℝ) - 1) :=
        sub_hsum (by omega : n + 1 ≤ k + 1) le_rfl (by omega : 2 ≤ n + 1)
      exact (nearOptPreValue_le_div_iff (by omega) (by omega)).mpr (by linarith)
    have hnv : nPV N n = (n : ℝ) / N * S := by
      rw [hS, pre_sum_arr hn1 hlt]; congr 1
      exact icc_congr fun k hk1 hk2 ↦ by rw [max_eq_left (hall k hk1 hk2)]
    rw [hnv]; simpa using mlm hrhs hnN.le
termination_by p1Threshold N - n
decreasing_by omega
/-- Below `nearOptPreThreshold N` ($n_0^a$), `nearOptPreValue N n` is constant. -/
theorem nearOptPreValue_eq_of_lt_nearOptPreThreshold {N n : ℕ} (hn : n < nearOptPreThreshold N) :
    nearOptPreValue N n = nearOptPreValue N (nearOptPreThreshold N - 1) := by
  induction h : nPT N - 1 - n generalizing n with
  | zero => rw [show n = nPT N - 1 by omega]
  | succ d ih =>
    have := (one_p1_lt_nPT hn).2; have h0 := (np n).ne'
    have hstep : nPV N n = nPV N (n + 1) := by
      rw [nPVl (by omega), ← c1, max_eq_right (div_lt_pre (by omega) (by omega)).le, c1]
      field_simp; ring
    exact hstep.trans (ih (by omega) (by omega))
/-- Actual expected future reward from true state $(n, p)$ under thresholds $n_{m+1}, \dots$. -/
noncomputable def nearOptActualValue (N n m : ℕ) (p : ℝ) : ℝ :=
  if N ≤ n then 0 else ∑ k ∈ Icc (n + 1) N, p2TotalTrans n k p *
    if nearOptTimeThreshold N (m + 1) ≤ k then ((k : ℝ) * bayesUpdate n k p) / (N : ℝ)
    else if n < k then nearOptActualValue N k (m + 1) (bayesUpdate n k p) else 0
termination_by N - n
local notation "nAV" => nearOptActualValue
theorem nearOptActualValue_def (N n m : ℕ) (p : ℝ) : nearOptActualValue N n m p =
    if N ≤ n then 0 else ∑ k ∈ Icc (n + 1) N, p2TotalTrans n k p *
      if nearOptTimeThreshold N (m + 1) ≤ k then ((k : ℝ) * bayesUpdate n k p) / (N : ℝ)
      else if n < k then nearOptActualValue N k (m + 1) (bayesUpdate n k p) else 0 := by
  rw [nearOptActualValue]
@[simp] theorem nearOptActualValue_of_le {N n : ℕ} (h : N ≤ n) (m : ℕ) (p : ℝ) :
    nearOptActualValue N n m p = 0 := by rw [nearOptActualValue_def]; simp [h]
theorem nearOptActualValue_self (N m : ℕ) (p : ℝ) : nearOptActualValue N N m p = 0 :=
  nearOptActualValue_of_le le_rfl m p
theorem nearOptActualValue_of_lt {N n : ℕ} (h : n < N) (m : ℕ) (p : ℝ) :
    nearOptActualValue N n m p = ∑ k ∈ Icc (n + 1) N, p2TotalTrans n k p *
      if nearOptTimeThreshold N (m + 1) ≤ k then ((k : ℝ) * bayesUpdate n k p) / (N : ℝ)
      else nearOptActualValue N k (m + 1) (bayesUpdate n k p) := by
  rw [nearOptActualValue_def]; simp only [not_le.mpr h, ↓reduceIte]
  exact icc_congr fun k hk _ ↦ by simp [show n < k by omega]
/-- Actual pre-threshold expected future reward under $(n_0^a; n_1, n_2, \dots)$. -/
noncomputable def nearOptActualPreValue (N n : ℕ) : ℝ :=
  if p1Threshold N - 1 ≤ n then
    ∑ k ∈ Icc (n + 1) N, p1CandidateTrans n k * nearOptActualValue N k 0 0
  else (1 / ((n : ℝ) + 1)) * (if nearOptPreThreshold N ≤ n + 1 then ((n : ℝ) + 1) / (N : ℝ)
    else nearOptActualPreValue N (n + 1)) +
      ((n : ℝ) / ((n : ℝ) + 1)) * nearOptActualPreValue N (n + 1)
termination_by N - n
decreasing_by all_goals have := p1Threshold_le N; omega
theorem nearOptActualPreValue_def (N n : ℕ) : nearOptActualPreValue N n =
    if p1Threshold N - 1 ≤ n then
      ∑ k ∈ Icc (n + 1) N, p1CandidateTrans n k * nearOptActualValue N k 0 0
    else (1 / ((n : ℝ) + 1)) * (if nearOptPreThreshold N ≤ n + 1 then ((n : ℝ) + 1) / (N : ℝ)
      else nearOptActualPreValue N (n + 1)) +
        ((n : ℝ) / ((n : ℝ) + 1)) * nearOptActualPreValue N (n + 1) := by
  rw [nearOptActualPreValue]
theorem nearOptActualPreValue_of_ge {N n : ℕ} (h : p1Threshold N - 1 ≤ n) :
    nearOptActualPreValue N n =
      ∑ k ∈ Icc (n + 1) N, p1CandidateTrans n k * nearOptActualValue N k 0 0 := by
  rw [nearOptActualPreValue_def]; simp [h]
theorem nearOptActualPreValue_of_lt {N n : ℕ} (h : n < p1Threshold N - 1) :
    nearOptActualPreValue N n =
      (1 / ((n : ℝ) + 1)) * (if nearOptPreThreshold N ≤ n + 1 then ((n : ℝ) + 1) / (N : ℝ)
        else nearOptActualPreValue N (n + 1)) +
        ((n : ℝ) / ((n : ℝ) + 1)) * nearOptActualPreValue N (n + 1) := by
  rw [nearOptActualPreValue_def]; simp [not_le.mpr h]
@[simp] theorem nearOptActualPreValue_self (N : ℕ) : nearOptActualPreValue N N = 0 := by
  rw [nearOptActualPreValue_of_ge (le_trans (Nat.sub_le _ _) (p1N N))]; simp
local notation "nav_le" => nearOptActualValue_of_le
local notation "nav_lt" => nearOptActualValue_of_lt
local notation "sum_p1" => sum_p1CandidateTrans_mul_eq_p1OneStepReward
local notation "p2_iff" => p2Value_le_iff_oslaThreshold_le
private lemma bu_01 {n k : ℕ} {p : ℝ} (hn : 2 ≤ n) (hk : n < k) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) : 0 ≤ bU n k p ∧ bU n k p ≤ 1 :=
  ⟨bayesUpdate_nonneg hn hk hp0 hp1, bayesUpdate_le_one hn hk hp0 hp1⟩
private lemma act_nn {N n m : ℕ} {p : ℝ} (hn : 2 ≤ n) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ nAV N n m p := by
  by_cases hnN : N ≤ n; · rw [nav_le hnN]
  rw [nav_lt (not_le.mp hnN)]; refine sum_nonneg fun k hk ↦ ?_
  have hnk := (mem_Icc.mp hk).1; obtain ⟨hb0, hb1⟩ := bu_01 hn hnk hp0 hp1
  refine mul_nonneg (p2Tp hn hnk hp0 hp1).le ?_
  split_ifs; exacts [div_nonneg (mul_nonneg (by positivity) hb0) (by positivity),
    act_nn (by omega) hb0 hb1]
termination_by N - n
private lemma act_le_p2 {N n m : ℕ} {p : ℝ} (hn : 2 ≤ n) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    nAV N n m p ≤ p2V N n p := by
  by_cases hnN : N ≤ n; · rw [nav_le hnN, p2Value_of_le hnN]
  rw [nav_lt (not_le.mp hnN), p2Vl (not_le.mp hnN)]; refine icc_le fun k hnk _ ↦ ?_
  obtain ⟨hb0, hb1⟩ := bu_01 hn hnk hp0 hp1; refine mlm ?_ (p2Tp hn hnk hp0 hp1).le
  split_ifs; exacts [le_max_left _ _, (act_le_p2 (by omega) hb0 hb1).trans (le_max_right _ _)]
termination_by N - n
private lemma act_affine {N n m : ℕ} {p : ℝ} (hn : 2 ≤ n) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    nAV N n m p = p * nAV N n m 1 + (1 - p) * nAV N n m 0 := by
  by_cases hnN : N ≤ n; · simp [nav_le hnN]
  rw [nav_lt (not_le.mp hnN), nav_lt (not_le.mp hnN), nav_lt (not_le.mp hnN),
    mul_sum, mul_sum, ← sum_add_distrib]; refine icc_congr fun k hnk _ ↦ ?_
  have hpr : p2T n k p * bU n k p = p * p1c n k + (1 - p) * (p2r n k / 2) := by
    rw [p2Tb hn hnk hp0 hp1, p2j]
  rw [bU1 (by omega : 3 ≤ k), bU0 hn, p2T1, p2T0, p2Ta]; split_ifs
  · rw [← p2Ta] at *; linear_combination (k / (N : ℝ)) * hpr
  · obtain ⟨hb0, hb1⟩ := bu_01 hn hnk hp0 hp1
    rw [act_affine (by omega) hb0 hb1, act_affine (p := 1 / 2) (by omega) (by norm_num)
      (by norm_num)] at *; simp only [p2Ta] at *
    linear_combination (nAV N k (m + 1) 1 - nAV N k (m + 1) 0) * hpr
termination_by N - n
private lemma act1_eq_p1 {N m j : ℕ} (hj : 2 ≤ j) (hge : nTT N (m + 1) - 1 ≤ j) :
    nAV N j m 1 = w1 N j := by
  by_cases hjN : N ≤ j
  · rw [nav_le hjN, p1OneStepReward_def, harmTail_eq_zero_of_le hjN, mul_zero]
  · rw [nav_lt (not_le.mp hjN), ← sum_p1]
    exact icc_congr fun ℓ hℓ1 _ ↦ by rw [p2T1, bU1 (by omega : 3 ≤ ℓ), itL (by omega), mul_one]
private lemma w1_ub {N n : ℕ} (hN : 1 ≤ N) (ht : p1T N ≤ n) : w1 N n ≤ (n : ℝ) / N :=
  have := p1_1 hN; (p1OneStepReward_le_iff_harmTail_le_one (by omega) hN).mpr
    (harmTail_le_one_of_le ht (harmTail_p1Threshold_le_one N))
private lemma act1_le_oneStep {N n m : ℕ} (hN : 1 ≤ N) (hn_thr : p1T N ≤ n) (hn : 2 ≤ n) :
    nAV N n m 1 ≤ w1 N n := by
  by_cases hnN : N ≤ n
  · rw [nav_le hnN, p1OneStepReward_def, harmTail_eq_zero_of_le hnN, mul_zero]
  rw [nav_lt (not_le.mp hnN), ← sum_p1]; refine icc_le fun k hk1 _ ↦ ?_
  rw [p2T1, bU1 (by omega : 3 ≤ k), mul_one]; refine mlm ?_ (p1c_nn hk1)
  split_ifs
  · exact le_rfl
  · exact (act1_le_oneStep (n := k) (m := m + 1) hN (by omega) (by omega)).trans
      (w1_ub hN (by omega))
termination_by N - n
private lemma act1_mono_m {N n m₁ m₂ : ℕ} (hN : 1 ≤ N) (hn_thr : p1T N ≤ n) (hn : 2 ≤ n)
    (hm : m₁ ≤ m₂) : nAV N n m₁ 1 ≤ nAV N n m₂ 1 := by
  by_cases hnN : N ≤ n; · rw [nav_le hnN, nav_le hnN]
  rw [nav_lt (not_le.mp hnN), nav_lt (not_le.mp hnN)]; refine icc_le fun k hk1 _ ↦ ?_
  have hthr := nearOptTimeThreshold_anti (N := N) (Nat.add_le_add_right hm 1)
  rw [p2T1, bU1 (by omega : 3 ≤ k), mul_one]; refine mlm ?_ (p1c_nn hk1); split_ifs with h₁ h₂ h₂
  exacts [le_rfl, absurd (hthr.trans h₁) h₂,
    (act1_le_oneStep hN (by omega) (by omega)).trans (w1_ub hN (by omega)),
    act1_mono_m (n := k) hN (by omega) (by omega) (Nat.add_le_add_right hm 1)]
termination_by N - n
private lemma act1_step {N n m : ℕ} (hn : 2 ≤ n) (hnN : n < N) : ((n : ℝ) + 1) * nAV N n m 1 =
    (if nTT N (m + 1) ≤ n + 1 then ((n : ℝ) + 1) / (N : ℝ) else nAV N (n + 1) (m + 1) 1) +
      (n : ℝ) * nAV N (n + 1) m 1 := by
  have hn1 := (np n).ne'; have hn0 := cne (by omega : 1 ≤ n)
  rw [nav_lt hnN, icc_ins hnN, sum_insert (by simp), mul_add]; congr 1
  · rw [p2T1, bU1 (by omega : 3 ≤ n + 1), p1ca]; push_cast; rw [add_sub_cancel_right]; field_simp
  · rcases eq_or_lt_of_le (show n + 1 ≤ N from hnN) with rfl | hlt
    · rw [Icc_eq_empty (by omega), sum_empty, nearOptActualValue_self]; ring
    · rw [nav_lt hlt, show n + 1 + 1 = n + 2 from rfl, mul_sum, mul_sum]
      refine icc_congr fun k hk1 _ ↦ ?_; have hk0 := cne (by omega : 1 ≤ k)
      have h1 := (s1p (by omega : 1 < k)).ne'
      rw [p2T1, p2T1, bU1 (by omega : 3 ≤ k), bU1 (by omega : 3 ≤ k), p1ca, p1ca]
      push_cast; field_simp
private lemma act1_anti_n {N ℓ : ℕ} (hN : 1 ≤ N) (hℓ_thr : p1T N < ℓ) (hℓ_hi : ℓ ≤ nTT N 2 - 1)
    (hn2 : nTT N 2 ≤ N) : nAV N (nTT N 2 - 1) 1 1 ≤ nAV N ℓ 1 1 := by
  have h1 := p1_1 hN; induction hd : nTT N 2 - 1 - ℓ generalizing ℓ with
  | zero => rw [show ℓ = nTT N 2 - 1 by omega]
  | succ d ih =>
    have hs := act1_step (N := N) (n := ℓ) (m := 1) (by omega) (by omega)
    rw [itR (by change ¬ nTT N 2 ≤ ℓ + 1; omega)] at hs
    have hmono := act1_mono_m (N := N) (n := ℓ + 1) hN (by omega) (by omega) (by decide : 1 ≤ 2)
    exact (ih (ℓ := ℓ + 1) (by omega) (by omega) (by omega)).trans
      (le_of_mul_le_mul_left (by nlinarith [np (n := ℓ)]) (np ℓ))
private lemma act0_step {N n m : ℕ} (hn : 2 ≤ n) (hnN : n < N) : ((n : ℝ) + 1) * nAV N n m 0 =
    (if nTT N (m + 1) ≤ n + 1 then ((n : ℝ) + 1) / (N : ℝ) else nAV N (n + 1) (m + 1) 1 +
      nAV N (n + 1) (m + 1) 0) + ((n : ℝ) - 1) * nAV N (n + 1) m 0 := by
  have hn0 := cne (by omega : 1 ≤ n); have hn1 := (np n).ne'
  have hs1 := (s1p (by omega : 1 < n)).ne'
  rw [nav_lt hnN, icc_ins hnN, sum_insert (by simp), mul_add]; congr 1
  · rw [p2T0, p2ra, bU0 hn]; push_cast; rw [add_sub_cancel_right, show (n : ℝ) + 1 - 2 = n - 1
      by ring]; split_ifs
    · field_simp
    · rw [act_affine (n := n + 1) (by omega) (by norm_num) (by norm_num)]; field_simp; ring
  · rcases eq_or_lt_of_le (show n + 1 ≤ N from hnN) with rfl | hlt
    · rw [Icc_eq_empty (by omega), sum_empty, nearOptActualValue_self]; ring
    · rw [nav_lt hlt, show n + 1 + 1 = n + 2 from rfl, mul_sum, mul_sum]
      refine icc_congr fun k hk1 _ ↦ ?_; have hk0 := cne (by omega : 1 ≤ k)
      have h1 := (s1p (by omega : 1 < k)).ne'; have h2 := (s2p (by omega : 2 < k)).ne'
      rw [p2T0, p2T0, bU0 hn, bU0 (by omega : 2 ≤ n + 1), ← mul_assoc, ← mul_assoc]; congr 1
      rw [p2ra, p2ra]; push_cast; field_simp; ring
private lemma p2Value_convex_no {N n : ℕ} {p₀ p₁ a : ℝ} (hn : 2 ≤ n) (hp₀0 : 0 ≤ p₀)
    (hp₀1 : p₀ ≤ 1) (hp₁0 : 0 ≤ p₁) (hp₁1 : p₁ ≤ 1) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    p2V N n ((1 - a) * p₀ + a * p₁) ≤ (1 - a) * p2V N n p₀ + a * p2V N n p₁ := by
  by_cases hnN : N ≤ n; · simp [p2Value_of_le hnN]
  set p := (1 - a) * p₀ + a * p₁; have hp0 : 0 ≤ p := by nlinarith
  have hp1 : p ≤ 1 := by nlinarith
  rw [p2Vl (not_le.mp hnN), p2Vl (not_le.mp hnN), p2Vl (not_le.mp hnN), mul_sum, mul_sum,
    ← sum_add_distrib]
  refine icc_le fun k hnk _ ↦ ?_; have htp := p2Tp hn hnk hp0 hp1
  set w := (a * p2T n k p₁) / p2T n k p
  have hw0 : 0 ≤ w := div_nonneg (mul_nonneg ha0 (p2Tp hn hnk hp₁0 hp₁1).le) htp.le
  have h1w : 1 - w = ((1 - a) * p2T n k p₀) / p2T n k p := by
    rw [one_sub_div htp.ne']; simp only [p2Ta, p]; ring
  have hw1 : 0 ≤ 1 - w := h1w ▸ div_nonneg (mul_nonneg (by linarith) (p2Tp hn hnk hp₀0 hp₀1).le)
    htp.le
  have hb : bU n k p = (1 - w) * bU n k p₀ + w * bU n k p₁ := by
    apply mul_left_cancel₀ htp.ne'; rw [mul_add, ← mul_assoc, ← mul_assoc, h1w,
      mul_div_cancel₀ _ htp.ne', mul_div_cancel₀ _ htp.ne', mul_assoc (1 - a), mul_assoc a,
      p2Tb hn hnk hp0 hp1, p2Tb hn hnk hp₀0 hp₀1, p2Tb hn hnk hp₁0 hp₁1]; simp [p2j, p]; ring
  obtain ⟨hb00, hb01⟩ := bu_01 hn hnk hp₀0 hp₀1; obtain ⟨hb10, hb11⟩ := bu_01 hn hnk hp₁0 hp₁1
  have hih := hb ▸ p2Value_convex_no (N := N) (n := k) (by omega) hb00 hb01 hb10 hb11 hw0
    (by linarith)
  have hmle : max (((k : ℝ) * bU n k p) / N) (p2V N k (bU n k p)) ≤
      (1 - w) * max (((k : ℝ) * bU n k p₀) / N) (p2V N k (bU n k p₀)) +
        w * max (((k : ℝ) * bU n k p₁) / N) (p2V N k (bU n k p₁)) :=
    max_le (le_of_eq_of_le (by rw [hb]; ring) (add_le_add (mlm (le_max_left _ _) hw1)
      (mlm (le_max_left _ _) hw0))) (hih.trans (add_le_add (mlm (le_max_right _ _) hw1)
      (mlm (le_max_right _ _) hw0)))
  refine (mlm hmle htp.le).trans_eq ?_
  rw [mul_add, ← mul_assoc, ← mul_assoc, h1w, mul_div_cancel₀ _ htp.ne',
    mul_div_cancel₀ _ htp.ne', mul_assoc, mul_assoc]
termination_by N - n
private lemma harmTail_sub_Icc {N a b : ℕ} (hab : a ≤ b) (hbN : b ≤ N) :
    hT N a - hT N b = ∑ k ∈ Icc (a + 1) b, 1 / ((k : ℝ) - 1) := by
  rw [harmTail_def, harmTail_def, sum_icc_split _ (b := b) (by omega) hbN, add_sub_cancel_right]
private lemma s2_le_s1 {N j : ℕ} (hN : 1 ≤ N) (hj : 1 ≤ j) : sT N j ≤ hT N j :=
  le_of_mul_le_mul_left (by simpa [p2Rank2OneStepReward_def, p1OneStepReward_def] using
    p2Rank2OneStepReward_le_p1OneStepReward (N := N) hj) (div_pos (ncp hj) (ncp hN))
private lemma osla_gt_imp_lt_thr {N j : ℕ} (m : ℕ) (r : ℝ) (hN : 1 ≤ N) (hj : p1T N < j)
    (hjN : j ≤ N) (hnot : ¬ nTT N m ≤ j) (hr : r = (m : ℝ) / ((m : ℝ) + 1)) :
    r < oslaThreshold N j := not_le.mp fun hle ↦ hnot ((osla_div_iff hN hj hjN hr).mp hle)
private lemma harmTail_n2_gt {N : ℕ} (hN : 1 ≤ N) (hpN : p1T N < N)
    (hn2 : p1T N < nTT N 2 - 1) : 2 / 3 < hT N (nTT N 2 - 1) := by
  have hq2 := osla_gt_imp_lt_thr 2 (2 / 3) hN hn2
    (by have := (mem_Icc.mp (tt_mem hpN 2)).2; omega) (by omega) (by norm_num)
  rw [oslaThreshold_def, lt_div_iff₀ (one_add_secondTail_sub_harmTail_pos hN hn2)] at hq2
  linarith [s2_le_s1 hN (by have := p1_1 hN; omega : 1 ≤ nTT N 2 - 1)]
private lemma tail_diff_lb {N : ℕ} (hN : 8 ≤ N) (hpN : p1T N < N)
    (h1j : p1T N < nTT N 1 - 1) : 1 / 27 ≤ hT N (nTT N 1 - 1) - sT N (nTT N 1 - 1) := by
  have h1 := p1_1 (by omega : 1 ≤ N); set j := nTT N 1 - 1; set M := N - j
  have hjN : j < N := by have := (mem_Icc.mp (tt_mem hpN 1)).2; omega
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := s1p (by omega); set d : ℝ := (N : ℝ) - 1; set x : ℝ := M / d
  have hq1 := osla_gt_imp_lt_thr 1 (1 / 2) (by omega) h1j hjN.le (by omega) (by norm_num)
  rw [oslaThreshold_def, lt_div_iff₀ (one_add_secondTail_sub_harmTail_pos (by omega) h1j)] at hq1
  have hs2 : sT N j = x := by
    rw [secondTail_eq_one_sub (by omega : 2 ≤ j) hjN.le, one_sub_div hN1.ne']
    congr 1; rw [show M = N - j from rfl, Nat.cast_sub hjN.le]; ring
  have h1x : 1 - x = ((j : ℝ) - 1) / d := by
    dsimp [x, M, d]; rw [one_sub_div hN1.ne', Nat.cast_sub hjN.le]; ring
  have h1xp : 0 < 1 - x := h1x ▸ div_pos (s1p (by omega : 1 < j)) hN1
  have hh_ub : hT N j ≤ x / (1 - x) := by
    have hle : hT N j ≤ (M : ℝ) / j := by
      rw [harmTail_def]
      refine (icc_le (g := fun _ ↦ 1 / (j : ℝ)) fun ℓ hℓ1 _ ↦ ?_).trans_eq ?_
      · have hjl : (j + 1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ1
        exact one_div_le_one_div_of_le (ncp (by omega)) (by linarith)
      · rw [sum_const, Nat.card_Icc, show N + 1 - (j + 1) = M by omega, nsmul_eq_mul]; ring
    exact hle.trans ((div_le_div_of_nonneg_left (Nat.cast_nonneg M) (s1p (by omega : 1 < j))
      (by linarith)).trans_eq (by dsimp [x]; rw [h1x]; field_simp))
  have hx_gt : 3 / 8 < x := by
    by_contra! hx; have hm := mul_lt_mul_of_pos_right (by linarith : 1 < x / (1 - x) + x) h1xp
    rw [add_mul, div_mul_cancel₀ _ h1xp.ne', one_mul] at hm; nlinarith
  have hsum_sub : ∀ a, a ≤ N → (∑ ℓ ∈ Icc (a + 1) N, ((N : ℝ) - ℓ)) =
      ((N - a : ℕ) : ℝ) * (((N - a : ℕ) : ℝ) - 1) / 2 := fun a ha ↦ by
    induction hd : N - a generalizing a with
    | zero => rw [show a = N by omega]; simp
    | succ k ih =>
      rw [icc_ins (by omega), sum_insert (by simp), show a + 1 + 1 = a + 2 from rfl,
        ih (a + 1) (by omega) (by omega), show (N : ℝ) - ((a + 1 : ℕ) : ℝ) = k by
          rw [show N = a + 1 + k by omega]; push_cast; ring]; push_cast; ring
  have hsq : (M : ℝ) / d + ((M : ℝ) * ((M : ℝ) - 1) / 2) / d ^ 2 ≤ hT N j := by
    rw [harmTail_def]; refine le_trans ?_ (icc_le (f := fun ℓ : ℕ ↦ 1 / d + ((N : ℝ) - ℓ) / d ^ 2)
      fun ℓ hℓ1 hℓ2 ↦ ?_)
    · rw [sum_add_distrib, sum_const, Nat.card_Icc, show N + 1 - (j + 1) = M by omega,
        nsmul_eq_mul, mul_one_div, ← sum_div, hsum_sub j hjN.le]
    · have hℓN : (ℓ : ℝ) ≤ N := by exact_mod_cast hℓ2
      have hden := div_le_div_of_nonneg_left (a := (N : ℝ) - ℓ) (b := d ^ 2) (by linarith)
        (mul_pos (s1p (by omega : 1 < ℓ)) hN1)
        (by rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith) hN1.le)
      have hd0 : (N : ℝ) - 1 ≠ 0 := hN1.ne'
      have hsub : 1 / ((ℓ : ℝ) - 1) - 1 / d = ((N : ℝ) - ℓ) / ((ℓ - 1) * d) := by
        dsimp [d]; field_simp [(s1p (by omega : 1 < ℓ)).ne', hd0]; ring
      linarith
  nlinarith [hs2, one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 7)
      (by linarith [show (8 : ℝ) ≤ N by exact_mod_cast hN] : (7 : ℝ) ≤ d),
    show ((M : ℝ) * ((M : ℝ) - 1) / 2) / d ^ 2 = (1 / 2) * x * (x - 1 / d) by
      dsimp [x]; field_simp]
private lemma p1_sub_act1_sum_ub {N k : ℕ} (hN : 1 ≤ N) (hpN : p1T N < N)
    (hk_thr : p1T N < k) (hkn₂ : k + 1 ≤ nTT N 2 - 2) :
    (∑ m ∈ Icc (k + 1) (nTT N 2 - 2), (w1 N m - nAV N m 1 1) / (((m : ℝ) - 1) * m)) ≤
      1 / (27 * (N : ℝ)) := by
  have h1 := p1_1 hN; set n₂ := nTT N 2; obtain ⟨hn₂_ge, hn₂_le⟩ := mem_Icc.mp (tt_mem hpN 2)
  have hN0 := ncp (by omega : 0 < N); have hh2 := harmTail_n2_gt hN hpN (by omega)
  have hterm : ∀ m, k + 1 ≤ m → m ≤ n₂ - 2 →
      (w1 N m - nAV N m 1 1) / (((m : ℝ) - 1) * m) ≤ (1 / (9 * N)) * (1 / ((m : ℝ) - 1)) := by
    intro m hm1 hm2
    have hdiff : w1 N m - nAV N m 1 1 ≤ ((m : ℝ) / (3 * N)) * (hT N m - hT N (n₂ - 1)) := by
      rw [← sum_p1, nav_lt (by omega : m < N), ← sum_sub_distrib,
        sum_icc_split (N := N) _ (b := n₂ - 1) (by omega) (by omega),
        show n₂ - 1 + 1 = n₂ by omega]
      nth_rw 2 [sum_eq_zero fun ℓ hℓ ↦ by
        rw [mem_Icc] at hℓ
        rw [p2T1, bU1 (by omega : 3 ≤ ℓ), itL (by change nTT N 2 ≤ ℓ; omega)]; ring]
      rw [add_zero, harmTail_sub_Icc (by omega) (by omega), mul_sum]
      refine icc_le fun ℓ hℓ1 hℓ2 ↦ ?_
      have hge := (act1_anti_n hN (by omega) hℓ2 hn₂_le).trans
        (act1_mono_m hN (by omega) (by omega) (by decide : 1 ≤ 2))
      rw [act1_eq_p1 (by omega) (by change n₂ - 1 ≤ n₂ - 1; omega), p1OneStepReward_def] at hge
      have hA_lo : (2 : ℝ) / 3 * ((ℓ : ℝ) / N) ≤ nAV N ℓ 2 1 := by
        nlinarith [div_nonneg (Nat.cast_nonneg (n₂ - 1)) hN0.le,
          div_le_div_of_nonneg_right (by exact_mod_cast hℓ2 : (ℓ : ℝ) ≤ (n₂ - 1 : ℕ)) hN0.le]
      rw [p2T1, bU1 (by omega : 3 ≤ ℓ), mul_one, itR (by change ¬ n₂ ≤ ℓ; omega), ← mul_sub]
      have hsub_le : (ℓ : ℝ) / N - nAV N ℓ 2 1 ≤ (ℓ : ℝ) / (3 * N) := by
        linarith [show (ℓ : ℝ) / N - (2 : ℝ) / 3 * ((ℓ : ℝ) / N) = (ℓ : ℝ) / (3 * N) by ring]
      refine (mlm hsub_le (p1c_nn (by omega))).trans_eq ?_
      have hℓ0 := cne (by omega : 1 ≤ ℓ); rw [p1ca]; field_simp
    have hlt3 := (harmTail_lt_one_of_p1Threshold_lt hN (by omega : p1T N < m)).le
    have hm0 := ncp (by omega : 0 < m); have hm1' := (s1p (by omega : 1 < m)).ne'
    have hm_ub : w1 N m - nAV N m 1 1 ≤ (m : ℝ) / (9 * N) := by
      nlinarith [mlm (show hT N m - hT N (n₂ - 1) ≤ 1 / 3 by linarith)
        (by positivity : 0 ≤ (m : ℝ) / (3 * N)),
        show ((m : ℝ) / (3 * N)) * (1 / 3) = m / (9 * N) by ring]
    exact (div_le_div_of_nonneg_right hm_ub (mul_pos (s1p (by omega)) hm0).le).trans_eq
      (by field_simp)
  have hsub_h : (∑ m ∈ Icc (k + 1) (n₂ - 2), (1 : ℝ) / ((m : ℝ) - 1)) ≤
      hT N k - hT N (n₂ - 1) := by
    rw [harmTail_sub_Icc (N := N) (by omega) (by omega)]
    exact sub_hsum (by omega) (by omega) (by omega)
  have hk_lt1 := harmTail_lt_one_of_p1Threshold_lt hN hk_thr
  refine (icc_le hterm).trans ?_; rw [← mul_sum]
  nlinarith [mlm (hsub_h.trans (by linarith : hT N k - hT N (n₂ - 1) ≤ 1 / 3))
    (by positivity : 0 ≤ 1 / (9 * (N : ℝ))),
    show (1 / (9 * (N : ℝ))) * (1 / 3) = 1 / (27 * N) by ring]
private lemma p2_zero_le_act1 {N k : ℕ} (hN : 1 ≤ N) (hk_thr : p1T N < k)
    (hk_lt : k < nTT N 1) : p2V N k 0 ≤ nAV N k 0 1 := by
  by_cases hkN : N ≤ k; · rw [p2Value_of_le hkN, nav_le hkN]
  push Not at hkN; have hpN : p1T N < N := lt_trans hk_thr hkN
  have h1 := p1_1 hN; set n₁ := nTT N 1; set n₂ := nTT N 2
  have hn₂₁ : n₂ ≤ n₁ := nearOptTimeThreshold_anti (by decide : 1 ≤ 2)
  obtain ⟨hn₁_ge, hn₁_le⟩ := mem_Icc.mp (tt_mem hpN 1)
  obtain ⟨hn₂_ge, _⟩ := mem_Icc.mp (tt_mem hpN 2); have hN0 := ncp (by omega : 0 < N)
  have hv0_base : p2V N (n₁ - 1) 0 = p2Rank2OneStepReward N (n₁ - 1) := by
    rw [p2Vl (by omega), ← sum_p2Rank2Trans_mul_eq_p2Rank2OneStepReward,
      Nat.sub_add_cancel (by omega : 1 ≤ n₁)]
    refine icc_congr fun ℓ hℓ1 hℓ2 ↦ ?_; rw [p2T0, bU0 (by omega : 2 ≤ n₁ - 1), max_eq_left
      ((p2_iff hN (by omega) hℓ2 (by norm_num) (by norm_num)).mpr
        ((osla_div_iff hN (by omega) hℓ2 (by norm_num)).mpr hℓ1))]; ring
  have hinv : ∀ j, p1T N < j → j ≤ n₁ - 1 → p2V N j 0 / (j : ℝ) - nAV N j 0 1 / (j : ℝ) ≤
      (sT N (n₁ - 1) - hT N (n₁ - 1)) / N +
        ∑ m ∈ Icc (j + 1) (n₂ - 2), (w1 N m - nAV N m 1 1) / (((m : ℝ) - 1) * m) := by
    intro j hj_lo hj_hi; induction hd : n₁ - 1 - j generalizing j with
    | zero =>
      rw [show j = n₁ - 1 by omega, hv0_base, act1_eq_p1 (by omega)
        (by change n₁ - 1 ≤ n₁ - 1; omega), p2Rank2OneStepReward_def, p1OneStepReward_def,
        Icc_eq_empty (by omega), sum_empty, add_zero]
      exact le_of_eq (by field_simp [cne (by omega : 1 ≤ n₁ - 1), hN0.ne'])
    | succ d ih =>
      have hj0 := ncp (by omega : 0 < j); have hj1 := np j
      have hih := ih (j + 1) (by omega) (by omega) (by omega)
      have hmax : max (((j : ℝ) + 1) / (2 * N)) (p2V N (j + 1) (1 / 2)) =
          p2V N (j + 1) (1 / 2) := max_eq_right (le_of_not_ge fun hge ↦
        (osla_gt_imp_lt_thr 1 (1 / 2) hN (j := j + 1) (by omega) (by omega) (by omega)
          (by norm_num)).not_ge ((p2_iff hN (by omega) (by omega) (by norm_num) (by norm_num)).mp
          (by convert hge using 1; push_cast; ring)))
      have hv1 : p2V N (j + 1) 1 = w1 N (j + 1) := by
        rw [p2Value_eq_p2OneStepReward_of_oslaThreshold_le hN (by omega) (by omega) zero_le_one
          le_rfl (oslaThreshold_lt_one hN (by omega)).le, p2OneStepReward_def]; ring
      have hconv := p2Value_convex_no (N := N) (n := j + 1) (by omega) le_rfl zero_le_one
        zero_le_one le_rfl (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num); norm_num at hconv
      have hv_step : ((j : ℝ) + 1) * p2V N j 0 ≤ w1 N (j + 1) + (j : ℝ) * p2V N (j + 1) 0 := by
        rw [p2Value_zero_step (by omega) (by omega), hmax, mul_add, ← mul_assoc, ← mul_assoc,
          mul_div_cancel₀ _ hj1.ne', mul_div_cancel₀ _ hj1.ne']; linarith
      have hAs := act1_step (N := N) (n := j) (m := 0) (by omega) (by omega)
      rw [itR (by omega : ¬ n₁ ≤ j + 1)] at hAs
      have hstep : p2V N j 0 / (j : ℝ) - nAV N j 0 1 / (j : ℝ) ≤
          p2V N (j + 1) 0 / ((j + 1 : ℕ) : ℝ) - nAV N (j + 1) 0 1 / ((j + 1 : ℕ) : ℝ) +
            (w1 N (j + 1) - nAV N (j + 1) 1 1) / ((j : ℝ) * ((j : ℝ) + 1)) := by
        refine le_of_mul_le_mul_right ?_ (mul_pos hj0 hj1); rw [c1]; field_simp; nlinarith
      by_cases hj_n₂ : j + 1 ≤ n₂ - 2
      · rw [icc_ins (by omega : j < n₂ - 2), sum_insert (by simp),
          show j + 1 + 1 = j + 2 from rfl,
          show (w1 N (j + 1) - nAV N (j + 1) 1 1) / (((j + 1 : ℕ) - 1 : ℝ) * (j + 1 : ℕ)) =
            (w1 N (j + 1) - nAV N (j + 1) 1 1) / ((j : ℝ) * ((j : ℝ) + 1)) by rw [c1]; ring]
        linarith
      · rw [Icc_eq_empty (by omega)] at hih ⊢
        rw [act1_eq_p1 (N := N) (m := 1) (j := j + 1) (by omega) (by change n₂ - 1 ≤ j + 1; omega),
          sub_self, zero_div] at hstep; linarith
  rcases eq_or_lt_of_le (show k ≤ n₁ - 1 by omega) with rfl | hk_lt'
  · rw [hv0_base, act1_eq_p1 (by omega) (by change n₁ - 1 ≤ n₁ - 1; omega)]
    exact p2Rank2OneStepReward_le_p1OneStepReward (by omega)
  · suffices hdiff : (∑ m ∈ Icc (k + 1) (n₂ - 2),
        (w1 N m - nAV N m 1 1) / (((m : ℝ) - 1) * m)) ≤ (hT N (n₁ - 1) - sT N (n₁ - 1)) / N by
      have hk0 := ncp (by omega : 0 < k)
      have hneg : (sT N (n₁ - 1) - hT N (n₁ - 1)) / N =
          -((hT N (n₁ - 1) - sT N (n₁ - 1)) / N) := by ring
      exact (div_le_div_iff_of_pos_right hk0).mp (by linarith [hinv k hk_thr (by omega), hneg])
    by_cases hkn₂ : k + 1 ≤ n₂ - 2
    · have hh2 := harmTail_n2_gt hN hpN (by omega)
      have hN8 : 8 ≤ N := by
        by_contra! hlt8; have := two_le_p1Threshold_of_three_le (by omega : 3 ≤ N)
        have hub : hT N (n₂ - 1) ≤ hT 7 4 := by
          rw [harmTail_def, harmTail_def]; exact sub_hsum (by omega) (by omega) (by omega)
        have h7 : hT 7 4 ≤ 2 / 3 := by simp [harmTail_def, sum_Icc_succ_top]; norm_num
        linarith
      exact (p1_sub_act1_sum_ub hN hpN hk_thr hkn₂).trans ((by ring : 1 / (27 * (N : ℝ)) =
        (1 / 27) / N).trans_le (div_le_div_of_nonneg_right (tail_diff_lb hN8 hpN (by omega))
          hN0.le))
    · rw [Icc_eq_empty hkn₂, sum_empty]
      exact div_nonneg (sub_nonneg.mpr (s2_le_s1 hN (by omega))) hN0.le
private lemma act_zero_le_one {N n m : ℕ} (hN : 1 ≤ N) (hn_thr : p1T N ≤ n) (hn : 2 ≤ n) :
    nAV N n m 0 ≤ nAV N n m 1 := by
  by_cases hnN : N ≤ n; · rw [nav_le hnN, nav_le hnN]
  have hn_lt := not_le.mp hnN; have hih := act_zero_le_one (n := n + 1) (m := m) hN (by omega)
    (by omega)
  refine le_of_mul_le_mul_left ?_ (np n); rw [act0_step hn hn_lt, act1_step hn hn_lt]
  have hmul := mlm hih (s1p (by omega : 1 < n)).le; split_ifs with hstop
  · linarith [act_nn (N := N) (n := n + 1) (m := m) (by omega) zero_le_one le_rfl]
  · have hk_lt := lt_of_lt_of_le (not_le.mp hstop)
      (nearOptTimeThreshold_anti (by omega : 1 ≤ m + 1))
    linarith [(act_le_p2 (m := m + 1) (by omega) le_rfl zero_le_one).trans
      ((p2_zero_le_act1 hN (by omega) hk_lt).trans (act1_mono_m hN (by omega) (by omega)
        (Nat.zero_le m)))]
termination_by N - n
/-- Sandwich inequality $v^a(n, m) \le V_{\mathrm{actual}}(n, m, p) \le v(n, p)$ for
$\frac{m}{m + 1} \le p \le 1$ ($N \ge 1$, $n^\ast \le n$, $n \ge 2$). -/
theorem nearOptValue_le_nearOptActualValue_le_p2Value {N n m : ℕ} {p : ℝ} (hN : 1 ≤ N)
    (hn_thr : p1Threshold N ≤ n) (hn : 2 ≤ n) (hp_lo : (m : ℝ) / ((m : ℝ) + 1) ≤ p)
    (hp1 : p ≤ 1) : nearOptValue N n m ≤ nearOptActualValue N n m p ∧
      nearOptActualValue N n m p ≤ p2Value N n p := by
  set r : ℝ := (m : ℝ) / ((m : ℝ) + 1); have hr0 : 0 ≤ r := by positivity
  have hr1 : r ≤ 1 := div_le_one_of_le₀ (by linarith) (np m).le
  refine ⟨?_, act_le_p2 hn (hr0.trans hp_lo) hp1⟩
  have hmono : nAV N n m r ≤ nAV N n m p := by
    rw [act_affine hn hr0 hr1, act_affine hn (hr0.trans hp_lo) hp1]
    nlinarith [act_zero_le_one (m := m) hN hn_thr hn]
  refine le_trans ?_ hmono; by_cases hnN : N ≤ n; · rw [nearOptValue_of_le hnN, nav_le hnN]
  rw [nVl (not_le.mp hnN), nav_lt (not_le.mp hnN)]; refine icc_le fun k hnk _ ↦ ?_
  refine mlm ?_ (p2Tp hn hnk hr0 hr1).le; split_ifs; · exact le_rfl
  have hb_ge : ((m + 1 : ℕ) : ℝ) / (((m + 1 : ℕ) : ℝ) + 1) ≤ bU n k r := by
    rw [Nat.cast_add, Nat.cast_one, show (m : ℝ) + 1 + 1 = m + 2 by ring,
      ← bayesUpdate_succ_div_succ hn m]; exact bayesUpdate_mono_k hn (by omega) hnk hr0 hr1
  exact (nearOptValue_le_nearOptActualValue_le_p2Value (n := k) (m := m + 1) hN (by omega)
    (by omega) hb_ge (bayesUpdate_le_one hn hnk hr0 hr1)).1
termination_by N - n
/-- Lower bound $v^a(n, m) \le v(n, p)$ for $\frac{m}{m+1} \le p \le 1$ ($n^\ast \le n$,
$n \ge 2$). -/
theorem nearOptValue_le_p2Value {N n m : ℕ} {p : ℝ} (hN : 1 ≤ N) (hn_thr : p1Threshold N ≤ n)
    (hn : 2 ≤ n) (hp_lo : (m : ℝ) / ((m : ℝ) + 1) ≤ p) (hp1 : p ≤ 1) :
    nearOptValue N n m ≤ p2Value N n p :=
  (nearOptValue_le_nearOptActualValue_le_p2Value hN hn_thr hn hp_lo hp1).1.trans
    (nearOptValue_le_nearOptActualValue_le_p2Value hN hn_thr hn hp_lo hp1).2
/-- Lemma 2: for strictly increasing arrival history `μ` with entries `≥ 2` (or `[]`),
`nV N n μ.length ≤ p2V N n (historyBelief μ)`. -/
theorem nearOptValue_le_p2Value_historyBelief {N n : ℕ} {μ : List ℕ} (hN : 1 ≤ N)
    (hn_thr : p1Threshold N ≤ n) (hn : 2 ≤ n) (hchain : List.IsChain (· < ·) μ)
    (hge : ∀ x ∈ μ, 2 ≤ x) : nearOptValue N n μ.length ≤ p2Value N n (historyBelief μ) := by
  rcases eq_or_ne μ [] with rfl | hμ
  · exact nearOptValue_le_p2Value hN hn_thr hn (by simp) zero_le_one
  · exact nearOptValue_le_p2Value hN hn_thr hn (div_succ_le_historyBelief hμ hchain hge)
      (historyBelief_lt_one hμ hchain hge).le
/-- Pre-threshold sandwich inequality `v^a(n, -1) ≤ V_actual(n, -1) ≤ v(n, -1)` (`3 ≤ N`). -/
theorem nearOptPreValue_le_p2PreValue {N : ℕ} (hN : 3 ≤ N) (n : ℕ) :
    nearOptPreValue N n ≤ nearOptActualPreValue N n ∧
      nearOptActualPreValue N n ≤ p2PreValue N n := by
  have hp_ge2 := two_le_p1Threshold_of_three_le hN; by_cases hge : p1T N - 1 ≤ n
  · rw [nPVg hge, nearOptActualPreValue_of_ge hge, p2PreValue_of_ge hge]
    refine ⟨icc_le fun k hk1 _ ↦ ?_, icc_le fun k hk1 _ ↦ ?_⟩ <;>
    · have hs := nearOptValue_le_nearOptActualValue_le_p2Value (N := N) (n := k) (m := 0) (p := 0)
        (by omega) (by omega) (by omega) (by simp) zero_le_one
      exact mlm (by tauto) (p1c_nn (by omega))
  · have hlt : n < p1T N - 1 := not_le.mp hge
    obtain ⟨ih1, ih2⟩ := nearOptPreValue_le_p2PreValue hN (n + 1)
    rw [nPVl hlt, nearOptActualPreValue_of_lt hlt, p2PreValue_of_lt hlt]
    refine ⟨add_le_add (mlm ?_ (by positivity)) (mlm ih1 (by positivity)),
      add_le_add (mlm ?_ (by positivity)) (mlm ih2 (by positivity))⟩
    · split_ifs with hstop; · rw [← c1, max_eq_left (pre_le_div hstop (by omega))]
      · rw [← c1, max_eq_right (div_lt_pre (by omega) (not_le.mp hstop)).le]; exact ih1
    · split_ifs; exacts [le_max_left _ _, ih2.trans (le_max_right _ _)]
termination_by N - n
decreasing_by have := p1Threshold_le N; omega
/-- Exact coincidence `nearOptPreValue N n = p2PreValue N n` whenever the second post-threshold
candidate is always accepted. -/
theorem nearOptPreValue_eq_p2PreValue_of_second_cand_accept {N : ℕ} (hN : 3 ≤ N)
    (hp : p1Threshold N < N) (h2 : N < p1Threshold N + 2 ∨
      oslaThreshold N (p1Threshold N + 2) ≤ 2 / 3) (n : ℕ) :
    nearOptPreValue N n = p2PreValue N n := by
  have hp_ge2 := two_le_p1Threshold_of_three_le hN
  have hv1 : ∀ j, p1T N < j → j ≤ N → nV N j 1 = p2V N j (1 / 2) := fun j hj_lo hj_hi ↦ by
    rcases eq_or_lt_of_le hj_hi with rfl | hj_lt; · rw [nearOptValue_self, p2Value_self]
    have h2_le := h2.resolve_left (by omega)
    have hn2 := (osla_div_iff (m := 2) (by omega) (by omega) (by omega) (by norm_num)).mp
      ((oslaThreshold_anti (by omega) (by omega) (by omega) (by omega : j + 1 ≤ N)).trans h2_le)
    rw [nearOptValue_eq_nearOptOneStepReward (m := 1) (by omega)
        (by change nTT N 2 - 1 ≤ j; omega), nearOptOneStepReward_def,
      show ((1 : ℕ) : ℝ) / ((1 : ℕ) + 1) = (1 : ℝ) / 2 by norm_num, p2Vl hj_lt,
      ← sum_p2TotalTrans_mul_eq_p2OneStepReward (by omega) (by norm_num) (by norm_num)]
    refine icc_congr fun ℓ hℓ1 hℓ2 ↦ ?_; congr 1
    have hb := bayesUpdate_succ_div_succ (n := j) (by omega) 1; norm_num at hb
    obtain ⟨hb0, hb1⟩ :=
      bu_01 (p := 1 / 2) (by omega : 2 ≤ j) (by omega : j < ℓ) (by norm_num) (by norm_num)
    exact (max_eq_left ((p2_iff (by omega) (by omega) hℓ2 hb0 hb1).mpr
      (((oslaThreshold_anti (by omega) (by omega) (by omega) hℓ2).trans h2_le).trans
        (hb.symm.le.trans (bayesUpdate_mono_k (by omega) (by omega) hℓ1 (by norm_num)
          (by norm_num)))))).symm
  have hv0 : ∀ k, p1T N ≤ k → k ≤ N → nV N k 0 = p2V N k 0 := fun k hk_lo hk_hi ↦ by
    rcases eq_or_lt_of_le hk_hi with rfl | hk_lt; · rw [nearOptValue_self, p2Value_self]
    rw [nVl hk_lt, p2Vl hk_lt, show ((0 : ℕ) : ℝ) / ((0 : ℕ) + 1) = 0 by norm_num]
    refine icc_congr fun j hj1 hj2 ↦ ?_; congr 1; rw [bU0 (by omega : 2 ≤ k)]
    have hiff := p2_iff (by omega : 1 ≤ N) (by omega : p1T N < j) hj2
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hthr := osla_div_iff (N := N) (n := j) (m := 1) (r := 1 / 2) (by omega) (by omega) hj2
      (by norm_num)
    split_ifs with hs; · exact (max_eq_left (hiff.mpr (hthr.mpr hs))).symm
    · rw [hv1 j (by omega) hj2]
      exact (max_eq_right (le_of_not_ge fun h ↦ hs (hthr.mp (hiff.mp h)))).symm
  by_cases hge : p1T N - 1 ≤ n
  · rw [nPVg hge, p2PreValue_of_ge hge]
    exact icc_congr fun k hk1 hk2 ↦ by rw [hv0 k (by omega) hk2]
  · rw [nPVl (not_le.mp hge), p2PreValue_of_lt (not_le.mp hge),
      nearOptPreValue_eq_p2PreValue_of_second_cand_accept hN hp h2 (n + 1)]
termination_by N - n
decreasing_by have := p1Threshold_le N; omega
private lemma small_h {K : ℕ} (m : ℕ) (h2 : K < m + 2 ∨ oslaThreshold K (m + 2) ≤ 2 / 3 := by
      right; simp [oslaThreshold_def, harmTail_def, secondTail_eq_one_sub, sum_Icc_succ_top]
      norm_num) (hle : hT K m ≤ 1 := by simp [harmTail_def, sum_Icc_succ_top]; norm_num)
    (hgt : 1 < hT K (m - 1) := by simp [harmTail_def, sum_Icc_succ_top]; norm_num)
    (h3 : 3 ≤ K := by decide) (hm : 2 ≤ m := by decide) (hmK : m < K := by decide) :
    nPV K 0 = p2PreValue K 0 :=
  have hp := p1Thr_eq_b hm hmK.le hle hgt
  nearOptPreValue_eq_p2PreValue_of_second_cand_accept h3 (hp ▸ hmK) (hp ▸ h2) 0
/-- On all horizons $N \in \{3, 4, 5, 6, 7, 8, 9, 10, 20\}$, the candidate-count strategy achieves
the exact equilibrium value `nearOptPreValue N 0 = p2PreValue N 0`. -/
theorem nearOptPreValue_eq_p2PreValue_small_horizons {N : ℕ}
    (hN : N ∈ ({3, 4, 5, 6, 7, 8, 9, 10, 20} : Finset ℕ)) :
    nearOptPreValue N 0 = p2PreValue N 0 := by
  fin_cases hN <;> [exact small_h 2 (Or.inl (by decide)); exact small_h 2; exact small_h 3;
    exact small_h 3; exact small_h 3; exact small_h 4; exact small_h 4; exact small_h 4;
    exact small_h 8]
/-! ### Part 3: Worked Example 2 ($N = 50$) -/
private lemma harm50_step {n : ℕ} {v : ℝ} (h : hT 50 (n + 1) = v) (hn1 : 1 ≤ n := by decide)
    (hn50 : n < 50 := by decide) : hT 50 n = v + 1 / (n : ℝ) := by
  linarith [harmTail_sub_succ hn1 hn50]
private lemma h50s (n : ℕ) (h1 : 1 ≤ n := by decide) (h2 : n < 50 := by decide) :
    hT 50 n = hT 50 (n + 1) + 1 / (n : ℝ) := harm50_step rfl h1 h2
private lemma harm50_28 : hT 50 28 = 8095373433165775529 / 13773531129982207584 := by
  simp [harmTail_def, sum_Icc_succ_top]; norm_num
private lemma harm50_24 : hT 50 24 = 2308521102452984417981 / 3099044504245996706400 := by
  rw [h50s 24, h50s 25, h50s 26, h50s 27, harm50_28]; norm_num
private lemma harm50_20 : hT 50 20 = 2886653600172430989701 / 3099044504245996706400 := by
  rw [h50s 20, h50s 21, h50s 22, h50s 23, harm50_24]; norm_num
private lemma cut50_eq {n k : ℕ} {h : ℝ} (hh : hT 50 n = h)
    (hb : (k : ℝ) - 1 < (1 - ((n : ℝ) - 1) / (50 - 1)) / (1 - h) ∧
      (1 - ((n : ℝ) - 1) / (50 - 1)) / (1 - h) ≤ (k : ℝ))
    (hn : 2 ≤ n := by decide) (hn50 : n ≤ 50 := by decide) (hk : 1 ≤ k := by decide) :
    nCC 50 n = k := by
  rw [nearOptCandCutoff_def, secondTail_eq_one_sub hn hn50, hh]
  refine (Nat.ceil_eq_iff (by omega)).mpr ?_; rw [Nat.cast_sub hk, Nat.cast_one]; simpa using hb
/-- Cutoff `nearOptCandCutoff 50 20 = 9`. -/
theorem nearOptCandCutoff_50_20 : nearOptCandCutoff 50 20 = 9 := cut50_eq harm50_20 (by norm_num)
/-- Cutoff `nearOptCandCutoff 50 21 = 5`. -/
theorem nearOptCandCutoff_50_21 : nearOptCandCutoff 50 21 = 5 :=
  cut50_eq (by rw [h50s 21, h50s 22, h50s 23, harm50_24]) (by norm_num)
/-- Cutoff `nearOptCandCutoff 50 22 = 4`. -/
theorem nearOptCandCutoff_50_22 : nearOptCandCutoff 50 22 = 4 :=
  cut50_eq (by rw [h50s 22, h50s 23, harm50_24]) (by norm_num)
/-- Cutoff `nearOptCandCutoff 50 23 = 3`. -/
theorem nearOptCandCutoff_50_23 : nearOptCandCutoff 50 23 = 3 :=
  cut50_eq (harm50_step harm50_24) (by norm_num)
/-- Cutoff `nearOptCandCutoff 50 24 = 3`. -/
theorem nearOptCandCutoff_50_24 : nearOptCandCutoff 50 24 = 3 := cut50_eq harm50_24 (by norm_num)
/-- Cutoff `nearOptCandCutoff 50 25 = 2`. -/
theorem nearOptCandCutoff_50_25 : nearOptCandCutoff 50 25 = 2 :=
  cut50_eq (by rw [h50s 25, h50s 26, h50s 27, harm50_28]) (by norm_num)
/-- Cutoff `nearOptCandCutoff 50 28 = 2`. -/
theorem nearOptCandCutoff_50_28 : nearOptCandCutoff 50 28 = 2 := cut50_eq harm50_28 (by norm_num)
/-- Cutoff `nearOptCandCutoff 50 29 = 1`. -/
theorem nearOptCandCutoff_50_29 : nearOptCandCutoff 50 29 = 1 :=
  cut50_eq (by linarith [h50s 28, harm50_28] :
    hT 50 29 = 7603461607094982401 / 13773531129982207584) (by norm_num)
/-- Candidate cap `nearOptMaxCand 50 = 4` ($m_0 = 4$) in Example 2. -/
theorem nearOptMaxCand_50 : nearOptMaxCand 50 = 4 := by
  have hp := p1Threshold_50
  obtain ⟨⟨h1, _⟩, hcut, hmin⟩ := nearOptMaxCand_spec (N := 50) (by decide) (by omega)
  rw [hp] at hcut hmin; have hle4 : nMC 50 ≤ 4 := by
    by_contra! hgt; have := hmin 4 (by decide) hgt; rw [nearOptCandCutoff_50_23] at this; omega
  interval_cases hm : nMC 50 <;>
    simp_all [nearOptCandCutoff_50_20, nearOptCandCutoff_50_21, nearOptCandCutoff_50_22]
private lemma thr50_eq {m k : ℕ} (hle : nCC 50 k ≤ m) (hgt : m < nCC 50 (k - 1))
    (hk1 : 20 < k := by decide) (hk50 : k ≤ 50 := by decide) : nTT 50 m = k := by
  have hp := p1Threshold_50; have hlo := (cc_le_iff (by decide) (by omega) hk50 m).mp hle
  have hhi : ¬ nTT 50 m ≤ k - 1 := fun h ↦ hgt.not_ge ((cc_le_iff (by decide) (by omega)
    (by omega) m).mpr h)
  omega
/-- First-candidate time threshold `nearOptTimeThreshold 50 1 = 29` ($n_1 = 29$). -/
theorem nearOptTimeThreshold_50_1 : nearOptTimeThreshold 50 1 = 29 :=
  thr50_eq (by rw [nearOptCandCutoff_50_29]) (by rw [nearOptCandCutoff_50_28]; decide)
/-- Second-candidate time threshold `nearOptTimeThreshold 50 2 = 25` ($n_2 = 25$). -/
theorem nearOptTimeThreshold_50_2 : nearOptTimeThreshold 50 2 = 25 :=
  thr50_eq (by rw [nearOptCandCutoff_50_25]) (by rw [nearOptCandCutoff_50_24]; decide)
/-- Third-candidate time threshold `nearOptTimeThreshold 50 3 = 23` ($n_3 = 23$). -/
theorem nearOptTimeThreshold_50_3 : nearOptTimeThreshold 50 3 = 23 :=
  thr50_eq (by rw [nearOptCandCutoff_50_23]) (by rw [nearOptCandCutoff_50_22]; decide)
/-- Fourth-candidate time threshold `nearOptTimeThreshold 50 4 = 22` ($n_4 = 22$). -/
theorem nearOptTimeThreshold_50_4 : nearOptTimeThreshold 50 4 = 22 :=
  thr50_eq (by rw [nearOptCandCutoff_50_22]) (by rw [nearOptCandCutoff_50_21]; decide)
local notation "nt2" => nearOptTimeThreshold_50_2
local notation "nt3" => nearOptTimeThreshold_50_3
private lemma si50 {n : ℕ} (hn : 2 ≤ n := by decide) (hn50 : n ≤ 50 := by decide) :
    (∑ k ∈ Icc (n + 1) 50, (1 : ℝ) / (((k : ℝ) - 1) * ((k : ℝ) - 2))) =
      (1 - ((n : ℝ) - 1) / 49) / ((n : ℝ) - 1) := by
  have h := (secondTail_def 50 n).symm.trans (secondTail_eq_one_sub hn hn50)
  rw [show (∑ k ∈ Icc (n + 1) 50, ((n : ℝ) - 1) / (((k : ℝ) - 1) * ((k : ℝ) - 2))) =
    ((n : ℝ) - 1) * ∑ k ∈ Icc (n + 1) 50, 1 / (((k : ℝ) - 1) * ((k : ℝ) - 2)) by
      rw [mul_sum]; exact sum_congr rfl fun k _ ↦ by ring] at h
  rw [eq_div_iff (s1p (by omega : 1 < n)).ne', mul_comm]; norm_num at h ⊢; linarith
private lemma va50_ge {n m k : ℕ} (hk : nTT 50 (m + 1) = k) (hkn : k - 1 ≤ n)
    (hn : 2 ≤ n) : nV 50 n m =
      (((m : ℝ) * (n : ℝ)) / (50 * ((m : ℝ) + 1))) * (∑ j ∈ Icc (n + 1) 50, 1 / ((j : ℝ) - 1)) +
      (((n : ℝ) * ((n : ℝ) - 1)) / (50 * ((m : ℝ) + 1))) *
        (∑ j ∈ Icc (n + 1) 50, 1 / (((j : ℝ) - 1) * ((j : ℝ) - 2))) := by
  rw [nearOptValue_eq_nearOptOneStepReward hn (hk ▸ hkn), nearOptOneStepReward_eq_sum]; norm_num
private lemma at50 (n m lo hi : ℕ) (a b : ℝ) (hlo : 3 ≤ lo := by decide)
    (ha : a = ((m : ℝ) * n) / (((m : ℝ) + 1) * 50) := by push_cast; ring)
    (hb : b = ((n : ℝ) * (n - 1)) / (((m : ℝ) + 1) * 50) := by push_cast; ring) :
    (∑ k ∈ Icc lo hi, ((((m : ℝ) * n) / (((m : ℝ) + 1) * ((50 : ℕ) : ℝ) * ((k : ℝ) - 1))) +
        (((n : ℝ) * (n - 1)) /
          (((m : ℝ) + 1) * ((50 : ℕ) : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2))))) =
      a * (∑ k ∈ Icc lo hi, 1 / ((k : ℝ) - 1)) +
        b * (∑ k ∈ Icc lo hi, 1 / (((k : ℝ) - 1) * ((k : ℝ) - 2))) := by
  rw [sum_add_distrib, mul_sum, mul_sum]; congr 1 <;>
  · refine icc_congr fun k hk1 _ ↦ ?_; have h1 := (s1p (by omega : 1 < k)).ne'
    have h2 := (s2p (by omega : 2 < k)).ne'
    first | (rw [ha]; push_cast; field_simp) | (rw [hb]; push_cast; field_simp)
/-- Closed-form sum formula for $v^a(n, 3)$ when $N = 50$ and $22 \le n$. -/
theorem nearOptValue_50_three {n : ℕ} (hn : 22 ≤ n) : nearOptValue 50 n 3 =
    (((3 : ℝ) * (n : ℝ)) / 200) * (∑ k ∈ Icc (n + 1) 50, 1 / ((k : ℝ) - 1)) +
      (((n : ℝ) * ((n : ℝ) - 1)) / 200) *
        (∑ k ∈ Icc (n + 1) 50, 1 / (((k : ℝ) - 1) * ((k : ℝ) - 2))) := by
  rw [va50_ge nearOptTimeThreshold_50_4 (by omega) (by omega)]; norm_num
/-- Closed-form sum formula for $v^a(n, 2)$ when $N = 50$ and $22 \le n$. -/
theorem nearOptValue_50_two_ge {n : ℕ} (hn : 22 ≤ n) : nearOptValue 50 n 2 =
    (((2 : ℝ) * (n : ℝ)) / 150) * (∑ k ∈ Icc (n + 1) 50, 1 / ((k : ℝ) - 1)) +
      (((n : ℝ) * ((n : ℝ) - 1)) / 150) *
        (∑ k ∈ Icc (n + 1) 50, 1 / (((k : ℝ) - 1) * ((k : ℝ) - 2))) := by
  rw [va50_ge nt3 (by omega) (by omega)]; norm_num
/-- Repaired formula for $v^a(21, 2)$ when $N = 50$ (true last coefficient $14 / 5$). -/
theorem nearOptValue_50_21_two : nearOptValue 50 21 2 =
    (2 / 33) * nearOptValue 50 22 3 + (21 / 75) * (∑ k ∈ Icc (23 : ℕ) 50, 1 / ((k : ℝ) - 1)) +
      (14 / 5) * (∑ k ∈ Icc (23 : ℕ) 50, 1 / (((k : ℝ) - 1) * ((k : ℝ) - 2))) := by
  have h := nearOptValue_eq_app2 (N := 50) (n := 21) (m := 2) (by decide) (by decide)
    (by rw [nt3]; decide)
  rw [nt3, show Icc 22 (23 - 1) = ({22} : Finset ℕ) from rfl, sum_singleton] at h
  rw [h, add_assoc, at50 21 2 23 50 (21 / 75) (14 / 5) (by decide) (by norm_num) (by norm_num)]
  congr 2; norm_num
/-- Disproof of the literal $7 / 5$ coefficient printed for $v^a(21, 2)$. -/
theorem ex2_exam23_literal_ne : nearOptValue 50 21 2 ≠
    (2 / 33) * nearOptValue 50 22 3 + (21 / 75) * (∑ k ∈ Icc (23 : ℕ) 50, 1 / ((k : ℝ) - 1)) +
      (7 / 5) * (∑ k ∈ Icc (23 : ℕ) 50, 1 / (((k : ℝ) - 1) * ((k : ℝ) - 2))) := by
  rw [nearOptValue_50_21_two, si50]; intro heq; norm_num at heq
/-- Closed-form sum formula for $v^a(n, 1)$ when $N = 50$ and $24 \le n$. -/
theorem nearOptValue_50_one_ge {n : ℕ} (hn : 24 ≤ n) : nearOptValue 50 n 1 =
    ((n : ℝ) / 100) * (∑ k ∈ Icc (n + 1) 50, 1 / ((k : ℝ) - 1)) +
      (((n : ℝ) * ((n : ℝ) - 1)) / 100) *
        (∑ k ∈ Icc (n + 1) 50, 1 / (((k : ℝ) - 1) * ((k : ℝ) - 2))) := by
  rw [va50_ge nt2 (by omega) (by omega)]; norm_num
/-- Recursive formula for $v^a(n, 1)$ when $N = 50$ and $20 \le n \le 23$. -/
theorem nearOptValue_50_one_lt {n : ℕ} (hlo : 20 ≤ n) (hhi : n ≤ 23) : nearOptValue 50 n 1 =
      ((n : ℝ) / 2) * (∑ k ∈ Icc (n + 1) 24, nearOptValue 50 k 2 / ((k : ℝ) * ((k : ℝ) - 1))) +
        ((n : ℝ) * ((n : ℝ) - 1)) * (∑ k ∈ Icc (n + 1) 24,
          nearOptValue 50 k 2 / ((k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2))) +
        ((n : ℝ) / 100) * (∑ k ∈ Icc (25 : ℕ) 50, 1 / ((k : ℝ) - 1)) +
        (((n : ℝ) * ((n : ℝ) - 1)) / 100) *
          (∑ k ∈ Icc (25 : ℕ) 50, 1 / (((k : ℝ) - 1) * ((k : ℝ) - 2))) := by
  have h := nearOptValue_eq_app2 (N := 50) (n := n) (m := 1) (by omega) (by omega)
    (by rw [nt2]; omega)
  rw [nt2, show 25 - 1 = 24 from rfl] at h; rw [h, add_assoc (_ + _)]; congr 1
  · rw [mul_sum, mul_sum, ← sum_add_distrib]; refine icc_congr fun k hk1 _ ↦ ?_
    have hk0 := cne (by omega : 1 ≤ k); have h1 := (s1p (by omega : 1 < k)).ne'
    have h2 := (s2p (by omega : 2 < k)).ne'; push_cast; field_simp; ring
  · exact at50 n 1 25 50 ((n : ℝ) / 100) (((n : ℝ) * (n - 1)) / 100)
/-- Repaired formula for $v^a(n, 0)$ when $N = 50$ and $28 \le n$ (true denominator $50$). -/
theorem nearOptValue_50_zero_ge {n : ℕ} (hn : 28 ≤ n) : nearOptValue 50 n 0 =
    (((n : ℝ) * ((n : ℝ) - 1)) / 50) *
      ∑ k ∈ Icc (n + 1) 50, 1 / (((k : ℝ) - 1) * ((k : ℝ) - 2)) := by
  rw [va50_ge nearOptTimeThreshold_50_1 (by omega) (by omega)]; norm_num
/-- Disproof of the literal denominator $100$ printed for $v^a(n, 0)$ ($28 \le n < 50$). -/
theorem ex2_exam26_literal_ne {n : ℕ} (hn : 28 ≤ n) (hn50 : n < 50) :
    nearOptValue 50 n 0 ≠ (((n : ℝ) * ((n : ℝ) - 1)) / 100) *
      ∑ k ∈ Icc (n + 1) 50, 1 / (((k : ℝ) - 1) * ((k : ℝ) - 2)) := by
  rw [nearOptValue_50_zero_ge hn, si50 (by omega) hn50.le]
  have h49 : (n : ℝ) ≤ 49 := by exact_mod_cast (by omega : n ≤ 49)
  have hpos : (0 : ℝ) < (((n : ℝ) * ((n : ℝ) - 1)) / 100) * ((1 - ((n : ℝ) - 1) / 49) /
      ((n : ℝ) - 1)) := mul_pos (div_pos (mul_pos (by positivity) (s1p (by omega)))
    (by norm_num)) (div_pos (by linarith) (s1p (by omega)))
  intro heq; linarith
/-- Recursive formula for $v^a(n, 0)$ when $N = 50$ and $19 \le n \le 27$. -/
theorem nearOptValue_50_zero_lt {n : ℕ} (hlo : 19 ≤ n) (hhi : n ≤ 27) : nearOptValue 50 n 0 =
      (2 * (n : ℝ) * ((n : ℝ) - 1)) * (∑ k ∈ Icc (n + 1) 28,
          nearOptValue 50 k 1 / ((k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2))) +
        (((n : ℝ) * ((n : ℝ) - 1)) / 50) *
          (∑ k ∈ Icc (29 : ℕ) 50, 1 / (((k : ℝ) - 1) * ((k : ℝ) - 2))) := by
  have h := nearOptValue_eq_app2 (N := 50) (n := n) (m := 0) (by omega) (by omega)
    (by rw [nearOptTimeThreshold_50_1]; omega)
  rw [nearOptTimeThreshold_50_1, show 29 - 1 = 28 from rfl] at h
  rw [h, at50 n 0 29 50 0 (((n : ℝ) * (n - 1)) / 50), zero_mul, zero_add]
  simp only [zero_add]; congr 1; rw [mul_sum]; refine icc_congr fun k hk1 _ ↦ ?_
  have hk0 := cne (by omega : 1 ≤ k); have h1 := (s1p (by omega : 1 < k)).ne'
  have h2 := (s2p (by omega : 2 < k)).ne'; push_cast; field_simp; ring
/-- Pre-selection approximate continuation value $v^a(n, -1)$ for $N = 50$ and $n \ge 18$. -/
theorem nearOptPreValue_50_ge_18 {n : ℕ} (hn : 18 ≤ n) : nearOptPreValue 50 n =
    ∑ k ∈ Icc (n + 1) 50, ((n : ℝ) * nearOptValue 50 k 0) / ((k : ℝ) * ((k : ℝ) - 1)) := by
  rw [nPVg (by rw [p1Threshold_50]; omega)]; exact sum_congr rfl fun k _ ↦ by rw [p1ca]; ring
private lemma vs50 (n : ℕ) {m k : ℕ} (hk : nTT 50 (m + 1) = k) (hkn : k - 1 ≤ n := by decide)
    (hn : 2 ≤ n := by decide) (hn50 : n ≤ 50 := by decide) : nV 50 n m =
      (((m : ℝ) * n) / (50 * (m + 1))) * hT 50 n +
        (n / (50 * ((m : ℝ) + 1))) * (1 - (n - 1) / 49) := by
  have hn1 := (s1p (by omega : 1 < n)).ne'
  rw [va50_ge hk hkn hn, ← harmTail_def, si50 hn hn50]; field_simp
private lemma pre18_exact :
    nPV 50 18 = 889847022427787744835102955093 / 6100365288617352275658735600000 := by
  have ht0 : ∀ k, 19 ≤ k → k ≤ 27 → (((18 : ℕ) : ℝ) * nV 50 k 0) / ((k : ℝ) * (k - 1)) =
      36 * (∑ ℓ ∈ Icc (k + 1) 28, nV 50 ℓ 1 / ((ℓ : ℝ) * ((ℓ : ℝ) - 1) * ((ℓ : ℝ) - 2))) +
        198 / 33075 := fun k hk1 hk2 ↦ by
    have hk0 := cne (by omega : 1 ≤ k); have h1 := (s1p (by omega : 1 < k)).ne'
    rw [nearOptValue_50_zero_lt hk1 hk2, si50]; push_cast; field_simp; ring
  have htri : ∀ f : ℕ → ℝ, (∑ k ∈ Icc 19 27, ∑ ℓ ∈ Icc (k + 1) 28, f ℓ) =
      ∑ ℓ ∈ Icc (20 : ℕ) 28, ((ℓ : ℝ) - 19) * f ℓ := fun f ↦ by simp [sum_Icc_succ_top]; ring
  have htail : (∑ k ∈ Icc 28 50, (((18 : ℕ) : ℝ) * nV 50 k 0) / ((k : ℝ) * (k - 1))) =
      (9 / 25) * (hT 50 28 + 1 / 27 - 23 / 49) := by
    have ht : ∀ k, 28 ≤ k → k ≤ 50 → (((18 : ℕ) : ℝ) * nV 50 k 0) / ((k : ℝ) * (k - 1)) =
        (9 / 25) * (1 / ((k : ℝ) - 1) - 1 / 49) := fun k hk1 hk2 ↦ by
      have hk0 := cne (by omega : 1 ≤ k); have h1 := (s1p (by omega : 1 < k)).ne'
      rw [nearOptValue_50_zero_ge hk1, si50 (by omega) hk2]; push_cast; field_simp; ring
    rw [icc_congr ht, ← mul_sum, sum_sub_distrib, ← harmTail_def 50 27, h50s 27, sum_const,
      Nat.card_Icc]; norm_num
  rw [nearOptPreValue_50_ge_18 le_rfl, sum_icc_split (N := 50) (b := 27) _ (by decide) (by decide),
    icc_congr ht0, sum_add_distrib, ← mul_sum, htri, sum_const, Nat.card_Icc, htail]
  norm_num only [sum_Icc_succ_top, Icc_eq_empty, sum_empty, nsmul_eq_mul]
  repeat rw [nearOptValue_50_one_lt (by decide) (by decide)]
  rw [← harmTail_def 50 24, si50 (by decide) (by decide)]
  norm_num only [sum_Icc_succ_top, Icc_eq_empty, sum_empty]
  rw [nearOptValue_50_21_two, ← harmTail_def 50 22, si50, vs50 22 nearOptTimeThreshold_50_4,
    vs50 22 nt3, vs50 23 nt3, vs50 24 nt3, vs50 24 nt2, vs50 25 nt2, vs50 26 nt2, vs50 27 nt2,
    vs50 28 nt2, h50s 22, h50s 23, h50s 25, h50s 26, h50s 27, harm50_24, harm50_28]; norm_num
/-- Six-decimal enclosure `0.145867 < nearOptPreValue 50 18 < 0.145869`. -/
theorem nearOptPreValue_50_18_bounds :
    (0.145867 : ℝ) < nearOptPreValue 50 18 ∧ nearOptPreValue 50 18 < (0.145869 : ℝ) := by
  rw [pre18_exact]; norm_num
/-- Near-optimal pre-threshold preemption cutoff `nearOptPreThreshold 50 = 11` ($n_0^a = 11$). -/
theorem nearOptPreThreshold_50 : nearOptPreThreshold 50 = 11 := by
  have hp := p1Threshold_50
  have h11 : nPV 50 11 ≤ ((11 : ℕ) : ℝ) / ((50 : ℕ) : ℝ) := by
    rw [nearOptPreValue_le_div_iff (by decide) (by omega), hp, show 19 - 1 = 18 from rfl,
      pre18_exact]; simp [sum_Icc_succ_top]; norm_num
  have h10 : ¬ nPV 50 10 ≤ ((10 : ℕ) : ℝ) / ((50 : ℕ) : ℝ) := by
    rw [nearOptPreValue_le_div_iff (by decide) (by omega), hp, show 19 - 1 = 18 from rfl,
      pre18_exact]; simp [sum_Icc_succ_top]; norm_num
  obtain ⟨⟨hge, _⟩, _, hnot⟩ := fsp (by omega : 1 ≤ p1T 50)
    (fun n ↦ nPV 50 n ≤ (n : ℝ) / ((50 : ℕ) : ℝ))
  rw [← nearOptPreThreshold_def 50] at hge hnot
  have hle11 : nPT 50 ≤ 11 := by by_contra! hgt; exact hnot 11 (by decide) hgt h11
  have hgt10 : 10 < nPT 50 := by by_contra! hle10; exact h10 (pre_le_div hle10 (by omega))
  omega
/-- Pre-threshold continuation formula at $N = 50$ for $10 \le n \le 18$. -/
theorem nearOptPreValue_50_exam26a {n : ℕ} (hlo : 10 ≤ n) (hhi : n ≤ 18) : nearOptPreValue 50 n =
    ((n : ℝ) / 50) * (∑ k ∈ Icc (n + 1) 18, 1 / ((k : ℝ) - 1)) +
      ((n : ℝ) / 18) * nearOptPreValue 50 18 := by
  rcases eq_or_lt_of_le hhi with rfl | hlt; · simp
  have h := nearOptPreValue_eq_sum_of_nearOptPreThreshold_pred_le (N := 50) (n := n)
    (by omega) (by rw [nearOptPreThreshold_50]; omega) (by rw [p1Threshold_50]; omega)
  rw [p1Threshold_50] at h; simpa using h
/-- At $N = 50$, the approximate game value equals `nearOptPreValue 50 10`. -/
theorem nearOptPreValue_50_zero_eq : nearOptPreValue 50 0 = nearOptPreValue 50 10 := by
  have h := nearOptPreValue_eq_of_lt_nearOptPreThreshold (N := 50) (n := 0)
    (by rw [nearOptPreThreshold_50]; decide)
  rw [nearOptPreThreshold_50] at h; exact h
/-- Exact rational evaluation of `nearOptPreValue 50 0` ($v^a(0, -1)$). -/
theorem nearOptPreValue_50_zero_eq_rat : nearOptPreValue 50 0 =
    131221786508622788830076128829 / 645921030559484358599160240000 := by
  rw [nearOptPreValue_50_zero_eq, nearOptPreValue_50_exam26a (by decide) (by decide), pre18_exact]
  norm_num only [sum_Icc_succ_top, Icc_eq_empty, sum_empty]
/-- Seven-decimal enclosure `0.2031545 < nearOptPreValue 50 0 < 0.2031546`. -/
theorem nearOptPreValue_50_zero_bounds :
    (0.2031545 : ℝ) < nearOptPreValue 50 0 ∧ nearOptPreValue 50 0 < (0.2031546 : ℝ) := by
  rw [nearOptPreValue_50_zero_eq_rat]; norm_num
/-- At $N = 50$, the approximate value $v^a(0, -1)$ is strictly below the optimal value
$v(0, -1)$. -/
theorem nearOptPreValue_50_lt_p2PreValue_50 : nearOptPreValue 50 0 < p2PreValue 50 0 := by
  rw [nearOptPreValue_50_zero_eq_rat, p2PreValue_50_zero_eq_rat]; norm_num
/-- At $N = 50$, Player 2's actual expected payoff under the simplified candidate-count rule
lies between `nearOptPreValue 50 0` and `p2PreValue 50 0`, with relative loss strictly below
$0.001\%$ (`1 / 100000`). -/
theorem nearOptPreValue_50_rel_gap_lt :
    nearOptPreValue 50 0 ≤ nearOptActualPreValue 50 0 ∧
      nearOptActualPreValue 50 0 ≤ p2PreValue 50 0 ∧
      (p2PreValue 50 0 - nearOptActualPreValue 50 0) / p2PreValue 50 0 < 1 / 100000 ∧
      (p2PreValue 50 0 - nearOptPreValue 50 0) / p2PreValue 50 0 < 1 / 100000 := by
  obtain ⟨hs1, hs2⟩ := nearOptPreValue_le_p2PreValue (N := 50) (by decide) 0
  have hpos : (0 : ℝ) < p2PreValue 50 0 := by rw [p2PreValue_50_zero_eq_rat]; norm_num
  have hgap : (p2PreValue 50 0 - nearOptPreValue 50 0) / p2PreValue 50 0 < 1 / 100000 := by
    rw [p2PreValue_50_zero_eq_rat, nearOptPreValue_50_zero_eq_rat]; norm_num
  have hle : (p2PreValue 50 0 - nearOptActualPreValue 50 0) / p2PreValue 50 0 ≤
      (p2PreValue 50 0 - nearOptPreValue 50 0) / p2PreValue 50 0 :=
    div_le_div_of_nonneg_right (by linarith) hpos.le
  exact ⟨hs1, hs2, hle.trans_lt hgap, hgap⟩
end
end Papers.arxiv_2409_04153
