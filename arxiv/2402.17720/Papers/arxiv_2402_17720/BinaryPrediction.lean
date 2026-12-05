module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddhartha Banerjee, Alankrita Bhatt,
   Christina Lee Yu, "The SMART approach to instance-optimal online learning", arXiv:2402.17720
   (v1), https://arxiv.org/abs/2402.17720v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_17720.SkiRentalAchievability

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Binary Prediction Instantiation of SMART and Counterexamples

This module formalizes the binary prediction instantiation of the SMART approach from Siddhartha
Banerjee, Alankrita Bhatt, and Christina Lee Yu, *The SMART approach to instance-optimal online
learning* (`arXiv:2402.17720v1`), under standard Lean axioms:

1. Linear regret of `binaryFTL` on the alternating sequence `altBinarySeq`.
2. Causal SMART binary prediction schedule `smartBinaryPredictor` switching from `binaryFTL` to
   `ProbabilityTheory.coverBinaryPredictor` via `smartBinarySwitchTime`.
3. Deterministic $2$-approximation bound and instance optimality (`γ = 4`) for
   `smartBinaryPredictor` at threshold $\theta = \sqrt{n / (2\pi)}$.
4. Sharp repaired randomized $e / (e - 1)$ expected regret bound, deterministic convex-mixture
   realization `mixedSmartBinaryPredictor`, and compiling counterexamples to the un-averaged
   and $1.58$-rounded literal display of the paper's binary-prediction corollary.

## Main declarations

- `Papers.arxiv_2402_17720.altBinarySeq`,
  `Papers.arxiv_2402_17720.binaryPredRegret_binaryFTL_altBinarySeq`: alternating binary
  sequence and exact linear FTL regret.
- `Papers.arxiv_2402_17720.smartBinarySwitchTime`,
  `Papers.arxiv_2402_17720.smartBinaryPredictor`,
  `Papers.arxiv_2402_17720.isCausalSchedule_smartBinaryPredictor`,
  `Papers.arxiv_2402_17720.smartBinaryPredictor_mem_Icc`: SMART binary predictor, causality,
  and $[0, 1]$ range.
- `Papers.arxiv_2402_17720.binaryPredRegret_smartBinaryPredictor_sqrt_le`,
  `Papers.arxiv_2402_17720.isBinaryInstanceOptimal_smartBinaryPredictor_det`: deterministic
  binary prediction guarantee and instance optimality.
- `Papers.arxiv_2402_17720.expected_binaryPredRegret_smartBinaryPredictor_rand_le`,
  `Papers.arxiv_2402_17720.mixedSmartBinaryPredictor`,
  `Papers.arxiv_2402_17720.isBinaryInstanceOptimal_mixedSmartBinaryPredictor`: sharp randomized
  $e / (e - 1)$ binary prediction bound and convex-mixture realization.
- `Papers.arxiv_2402_17720.fmgBinarySeq`,
  `Papers.arxiv_2402_17720.exists_counterexample_cor3_pointwise`,
  `Papers.arxiv_2402_17720.exists_counterexample_cor3_expected`: counterexamples to the
  un-averaged and $1.58$-rounded statements of the randomized binary-prediction corollary.

## Source correspondence

Corresponds to `arXiv:2402.17720v1`:
- `introduction_arxiv.tex`:
  - Example 1: `Papers.arxiv_2402_17720.altBinarySeq`,
    `Papers.arxiv_2402_17720.binaryPredRegret_binaryFTL_altBinarySeq`.
- `twoapprox_arxiv.tex`:
  - Section 2.1, `\label{cor:binary_pred_guarantees}`:
    `Papers.arxiv_2402_17720.smartBinarySwitchTime`,
    `Papers.arxiv_2402_17720.smartBinaryPredictor`,
    `Papers.arxiv_2402_17720.binaryPredRegret_smartBinaryPredictor_sqrt_le`,
    `Papers.arxiv_2402_17720.isBinaryInstanceOptimal_smartBinaryPredictor_det`,
    `Papers.arxiv_2402_17720.expected_binaryPredRegret_smartBinaryPredictor_rand_le`,
    `Papers.arxiv_2402_17720.mixedSmartBinaryPredictor`,
    `Papers.arxiv_2402_17720.exists_counterexample_cor3_pointwise`,
    `Papers.arxiv_2402_17720.exists_counterexample_cor3_expected`.

## Formalization Notes

Two statement discrepancies in the second display of `\label{cor:binary_pred_guarantees}`
(`twoapprox_arxiv.tex:142-147` of `arXiv:2402.17720v1`):
1. Missing expectation $\mathbb{E}_\theta$: the inequality does not hold pointwise across
   threshold realizations $U \in [0, 1]$ (disproved at $U = 1$ in
   `Papers.arxiv_2402_17720.exists_counterexample_cor3_pointwise`).
2. Rounded constant $1.58 < e / (e - 1)$: even in expectation over
   $U \sim \mathrm{Uniform}[0, 1]$, the constant $1.58$ fails for large horizons (disproved in
   `Papers.arxiv_2402_17720.exists_counterexample_cor3_expected`). Replacing $1.58$ by
   $e / (e - 1)$ restores validity (`expected_binaryPredRegret_smartBinaryPredictor_rand_le`).
-/

public section

namespace Papers.arxiv_2402_17720

open scoped BigOperators Topology
open Filter Finset MeasureTheory ProbabilityTheory

/-! ### Alternating Sequence and Linear FTL Regret -/

section AlternatingSequence

/-- Alternating binary sequence $(1, 0, 1, 0, \dots)$ of length $n$. -/
def altBinarySeq (n : ℕ) : Fin n → Bool :=
  fun t ↦ decide (Even t.1)

lemma altBinarySeq_def (n : ℕ) : altBinarySeq n = fun t : Fin n ↦ decide (Even t.1) := by rfl

@[simp]
lemma altBinarySeq_apply (n : ℕ) (t : Fin n) : altBinarySeq n t = decide (Even t.1) := by rfl

private lemma card_fin_lt_and_even {n j : ℕ} (hj : j ≤ n) :
    #{i : Fin n | i.1 < j ∧ Even i.1} = (j + 1) / 2 := by
  induction j with
  | zero => simp
  | succ j ih =>
    by_cases hev : Even j
    · have hpart : ({i : Fin n | i.1 < j + 1 ∧ Even i.1} : Finset (Fin n)) =
          insert ⟨j, hj⟩ ({i : Fin n | i.1 < j ∧ Even i.1} : Finset (Fin n)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        constructor
        · rintro ⟨hlt, hei⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | h
          · exact Or.inr ⟨h, hei⟩
          · exact Or.inl h
        · rintro (h | ⟨h, hei⟩)
          · exact ⟨h ▸ Nat.lt_succ_self _, h ▸ hev⟩
          · exact ⟨Nat.lt_succ_of_lt h, hei⟩
      rw [hpart, Finset.card_insert_of_notMem (by simp), ih (Nat.le_of_succ_le hj)]
      obtain ⟨k, hk⟩ := hev; omega
    · have hpart : ({i : Fin n | i.1 < j + 1 ∧ Even i.1} : Finset (Fin n)) =
          ({i : Fin n | i.1 < j ∧ Even i.1} : Finset (Fin n)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hlt, hei⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | h
          · exact ⟨h, hei⟩
          · exact False.elim (hev (h ▸ hei))
        · rintro ⟨h, hei⟩; exact ⟨Nat.lt_succ_of_lt h, hei⟩
      rw [hpart, ih (Nat.le_of_succ_le hj)]
      rw [Nat.not_even_iff_odd] at hev; obtain ⟨k, hk⟩ := hev; omega

private lemma card_range_even (m : ℕ) :
    #{j ∈ Finset.range (m + 1) | Even j} = m / 2 + 1 := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    split_ifs with hev
    · rw [Finset.card_insert_of_notMem (by simp), ih]; obtain ⟨k, hk⟩ := hev; omega
    · rw [ih]; rw [Nat.not_even_iff_odd] at hev; obtain ⟨k, hk⟩ := hev; omega

/-- Exact lead-change count of `altBinarySeq n` up to time $t$:
$\lfloor \min(t, n) / 2 \rfloor + 1$. -/
theorem binaryLeadChanges_altBinarySeq (n t : ℕ) :
    binaryLeadChanges (altBinarySeq n) t = min t n / 2 + 1 := by
  rw [binaryLeadChanges_def]
  have hfilt : (Finset.range (min t n + 1)).filter
      (fun j ↦ 2 * #{i : Fin n | i.1 < j ∧ altBinarySeq n i = true} = j) =
      (Finset.range (min t n + 1)).filter Even := by
    ext j; simp only [Finset.mem_filter, Finset.mem_range, altBinarySeq_apply, decide_eq_true_eq]
    refine and_congr_right fun hj ↦ ?_
    rw [card_fin_lt_and_even ((Nat.lt_succ_iff.mp hj).trans (Nat.min_le_right t n))]
    exact ⟨fun h ↦ ⟨(j + 1) / 2, by omega⟩, fun ⟨k, hk⟩ ↦ by omega⟩
  rw [hfilt, card_range_even]

/-- Exact linear regret of `binaryFTL` on the alternating sequence `altBinarySeq n`. -/
theorem binaryPredRegret_binaryFTL_altBinarySeq {n : ℕ} (hn : 1 ≤ n) :
    binaryPredRegret (binaryFTL n) (altBinarySeq n) = (((n + 1) / 2 : ℕ) : ℝ) / 2 := by
  rw [binaryPredRegret_binaryFTL_eq_half_leadChanges hn (altBinarySeq n),
    binaryLeadChanges_altBinarySeq, show min (n - 1) n / 2 + 1 = (n + 1) / 2 by omega]
  ring

/-- Linear $\ge n / 4$ lower bound on the regret of `binaryFTL` on `altBinarySeq n`. -/
theorem linear_lower_bound_binaryFTL_altBinarySeq {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) / 4 ≤ binaryPredRegret (binaryFTL n) (altBinarySeq n) := by
  rw [binaryPredRegret_binaryFTL_altBinarySeq hn]
  have hreal : (n : ℝ) ≤ 2 * (((n + 1) / 2 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : n ≤ 2 * ((n + 1) / 2))
  linarith

end AlternatingSequence

/-! ### SMART Binary Switching Time, Predictor, and Causality -/

section SmartBinaryPredictor

lemma binaryLeadChanges_mono {n : ℕ} (y : Fin n → Bool) : Monotone (binaryLeadChanges y) := by
  intro t₁ t₂ ht
  rw [binaryLeadChanges_def, binaryLeadChanges_def]
  exact Finset.card_le_card (Finset.filter_subset_filter _
    (Finset.range_mono (Nat.add_le_add_right (min_le_min_right n ht) 1)))

lemma binaryLeadChanges_succ_le {n : ℕ} (y : Fin n → Bool) (t : ℕ) :
    binaryLeadChanges y (t + 1) ≤ binaryLeadChanges y t + 1 := by
  rw [binaryLeadChanges_def, binaryLeadChanges_def]
  calc
    ((Finset.range (min (t + 1) n + 1)).filter
        (fun j ↦ 2 * #{i : Fin n | i.1 < j ∧ y i = true} = j)).card
      ≤ ((Finset.range (min t n + 1 + 1)).filter
          (fun j ↦ 2 * #{i : Fin n | i.1 < j ∧ y i = true} = j)).card :=
        Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono (by omega)))
    _ ≤ ((Finset.range (min t n + 1)).filter
          (fun j ↦ 2 * #{i : Fin n | i.1 < j ∧ y i = true} = j)).card + 1 := by
        rw [Finset.range_add_one, Finset.filter_insert]
        split_ifs
        · exact Finset.card_insert_le _ _
        · exact Nat.le_succ _

lemma binaryLeadChanges_congr {n : ℕ} {y₁ y₂ : Fin n → Bool} {t : ℕ}
    (h : ∀ i : Fin n, i.1 < t → y₁ i = y₂ i) :
    binaryLeadChanges y₁ t = binaryLeadChanges y₂ t := by
  rw [binaryLeadChanges_def, binaryLeadChanges_def]
  congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_range]
  refine and_congr_right fun hj ↦ ?_
  have hj_le : j ≤ t := (Nat.lt_succ_iff.mp hj).trans (Nat.min_le_left t n)
  have hcard : #{i : Fin n | i.1 < j ∧ y₁ i = true} =
      #{i : Fin n | i.1 < j ∧ y₂ i = true} := by
    congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact and_congr_right fun hi ↦ by rw [h i (hi.trans_le hj_le)]
  rw [hcard]

/-- Switching time $t_{\mathrm{sw}} = \min\{1 \le t \le n - 1 : \frac{1}{2} c(y^{t-1}) > \theta\}$
(or $n$ if never exceeded) for the binary prediction instantiation of SMART. -/
noncomputable def smartBinarySwitchTime (n : ℕ) (θ : ℝ) (y : Fin n → Bool) : ℕ := by
  classical
  exact if h : ∃ t ∈ Finset.Ico 1 n, θ < (1 / 2 : ℝ) * (binaryLeadChanges y (t - 1) : ℝ) then
    Finset.min' ((Finset.Ico 1 n).filter
      (fun t ↦ θ < (1 / 2 : ℝ) * (binaryLeadChanges y (t - 1) : ℝ)))
      (let ⟨t, ht1, ht2⟩ := h; ⟨t, Finset.mem_filter.mpr ⟨ht1, ht2⟩⟩)
  else n

lemma smartBinarySwitchTime_le (n : ℕ) (θ : ℝ) (y : Fin n → Bool) :
    smartBinarySwitchTime n θ y ≤ n := by
  classical
  rw [smartBinarySwitchTime]; split_ifs with h
  · exact (Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.min'_mem _ _)).1).2.le
  · exact le_rfl

lemma one_le_smartBinarySwitchTime {n : ℕ} (hn : 1 ≤ n) (θ : ℝ) (y : Fin n → Bool) :
    1 ≤ smartBinarySwitchTime n θ y := by
  classical
  rw [smartBinarySwitchTime]; split_ifs with h
  · exact (Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.min'_mem _ _)).1).1
  · exact hn

lemma smartBinarySwitchTime_lt_n_spec {n : ℕ} {θ : ℝ} {y : Fin n → Bool}
    (hlt : smartBinarySwitchTime n θ y < n) :
    1 ≤ smartBinarySwitchTime n θ y ∧
      θ < (1 / 2 : ℝ) * (binaryLeadChanges y (smartBinarySwitchTime n θ y - 1) : ℝ) ∧
      ∀ r ∈ Finset.Ico 1 (smartBinarySwitchTime n θ y),
        (1 / 2 : ℝ) * (binaryLeadChanges y (r - 1) : ℝ) ≤ θ := by
  classical
  have h : ∃ t ∈ Finset.Ico 1 n, θ < (1 / 2 : ℝ) * (binaryLeadChanges y (t - 1) : ℝ) := by
    by_contra hno
    rw [smartBinarySwitchTime, dite_eq_right_of_eq_false (eq_false hno)] at hlt; exact hlt.false
  set S := (Finset.Ico 1 n).filter
    (fun t ↦ θ < (1 / 2 : ℝ) * (binaryLeadChanges y (t - 1) : ℝ))
  have hne : S.Nonempty := let ⟨t, ht1, ht2⟩ := h; ⟨t, Finset.mem_filter.mpr ⟨ht1, ht2⟩⟩
  have hsw : smartBinarySwitchTime n θ y = S.min' hne := by
    rw [smartBinarySwitchTime, dite_eq_left_of_eq_true (eq_true h)]
  have hmem := Finset.mem_filter.mp (hsw ▸ Finset.min'_mem S hne)
  refine ⟨(Finset.mem_Ico.mp hmem.1).1, hmem.2, fun r hr ↦ ?_⟩
  rw [Finset.mem_Ico] at hr; by_contra! hgt
  have hle : smartBinarySwitchTime n θ y ≤ r := by
    rw [hsw]
    exact Finset.min'_le S r
      (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hr.1, hr.2.trans hlt⟩, hgt⟩)
  exact (hle.trans_lt hr.2).false

lemma lt_smartBinarySwitchTime_iff_of_one_le {n : ℕ} (θ : ℝ) (y : Fin n → Bool)
    {t : ℕ} (ht1 : 1 ≤ t) :
    t < smartBinarySwitchTime n θ y ↔
      t < n ∧ (1 / 2 : ℝ) * (binaryLeadChanges y (t - 1) : ℝ) ≤ θ := by
  classical
  constructor
  · intro ht
    have htn : t < n := ht.trans_le (smartBinarySwitchTime_le n θ y)
    refine ⟨htn, ?_⟩
    rw [smartBinarySwitchTime] at ht
    split_ifs at ht with h
    · by_contra! hgt
      have hle := Finset.min'_le ((Finset.Ico 1 n).filter
          (fun s ↦ θ < (1 / 2 : ℝ) * (binaryLeadChanges y (s - 1) : ℝ)))
        t (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨ht1, htn⟩, hgt⟩)
      exact (hle.trans_lt ht).false
    · push Not at h; exact h t (Finset.mem_Ico.mpr ⟨ht1, htn⟩)
  · rintro ⟨htn, hle⟩; by_contra! hsw
    have hgt := (smartBinarySwitchTime_lt_n_spec (hsw.trans_lt htn)).2.1
    have hmonoR : (binaryLeadChanges y (smartBinarySwitchTime n θ y - 1) : ℝ) ≤
        (binaryLeadChanges y (t - 1) : ℝ) := by
      exact_mod_cast binaryLeadChanges_mono y (Nat.sub_le_sub_right hsw 1)
    linarith

lemma smartBinarySwitchTime_eq_n_of_le {n : ℕ} {θ : ℝ} {y : Fin n → Bool}
    (hle : binaryPredRegret (binaryFTL n) y ≤ θ) :
    smartBinarySwitchTime n θ y = n := by
  classical
  rw [smartBinarySwitchTime]
  refine dite_eq_right_of_eq_false (eq_false ?_)
  rintro ⟨t, ht_ico, ht_gt⟩
  have htn := (Finset.mem_Ico.mp ht_ico).2
  rw [binaryPredRegret_binaryFTL_eq_half_leadChanges (by omega) y] at hle
  have hmonoR : (binaryLeadChanges y (t - 1) : ℝ) ≤ (binaryLeadChanges y (n - 1) : ℝ) := by
    exact_mod_cast binaryLeadChanges_mono y (Nat.sub_le_sub_right htn.le 1)
  linarith

lemma smartBinarySwitchTime_mono (n : ℕ) (y : Fin n → Bool) :
    Monotone (fun θ ↦ smartBinarySwitchTime n θ y) := by
  classical
  intro θ₁ θ₂ hθ
  dsimp only
  set S₁ := (Finset.Ico 1 n).filter
    (fun t ↦ θ₁ < (1 / 2 : ℝ) * (binaryLeadChanges y (t - 1) : ℝ))
  set S₂ := (Finset.Ico 1 n).filter
    (fun t ↦ θ₂ < (1 / 2 : ℝ) * (binaryLeadChanges y (t - 1) : ℝ))
  by_cases h2 : ∃ t ∈ Finset.Ico 1 n, θ₂ < (1 / 2 : ℝ) * (binaryLeadChanges y (t - 1) : ℝ)
  · obtain ⟨t, ht1, ht2⟩ := h2
    have h1 : ∃ s ∈ Finset.Ico 1 n, θ₁ < (1 / 2 : ℝ) * (binaryLeadChanges y (s - 1) : ℝ) :=
      ⟨t, ht1, lt_of_le_of_lt hθ ht2⟩
    rw [smartBinarySwitchTime, dite_eq_left_of_eq_true (eq_true h1),
      smartBinarySwitchTime, dite_eq_left_of_eq_true (eq_true ⟨t, ht1, ht2⟩)]
    refine Finset.le_min' S₂ _ _ fun s hs ↦ ?_
    have hs' := Finset.mem_filter.mp hs
    exact Finset.min'_le S₁ s (Finset.mem_filter.mpr ⟨hs'.1, lt_of_le_of_lt hθ hs'.2⟩)
  · conv_rhs => rw [smartBinarySwitchTime, dite_eq_right_of_eq_false (eq_false h2)]
    exact smartBinarySwitchTime_le n θ₁ y

private lemma smartBinarySwitchTime_congr_of_lt {n : ℕ} (θ : ℝ) {y₁ y₂ : Fin n → Bool}
    {t : ℕ} (h : ∀ i : Fin n, i.1 < t → y₁ i = y₂ i)
    (ht : t < smartBinarySwitchTime n θ y₁) :
    t < smartBinarySwitchTime n θ y₂ := by
  classical
  have htn : t < n := ht.trans_le (smartBinarySwitchTime_le n θ y₁)
  by_contra! hsw2
  have hlt2 : smartBinarySwitchTime n θ y₂ < n := hsw2.trans_lt htn
  obtain ⟨hk1, hkgt, _⟩ := smartBinarySwitchTime_lt_n_spec hlt2
  set k := smartBinarySwitchTime n θ y₂
  have hlc : binaryLeadChanges y₁ (k - 1) = binaryLeadChanges y₂ (k - 1) :=
    binaryLeadChanges_congr fun i hi ↦ h i (by omega)
  have hkgt1 : θ < (1 / 2 : ℝ) * (binaryLeadChanges y₁ (k - 1) : ℝ) := hlc ▸ hkgt
  have hk_lt_sw1 : k < smartBinarySwitchTime n θ y₁ := hsw2.trans_lt ht
  rw [smartBinarySwitchTime] at hk_lt_sw1
  split_ifs at hk_lt_sw1 with h1
  · have hle := Finset.min'_le ((Finset.Ico 1 n).filter
        (fun s ↦ θ < (1 / 2 : ℝ) * (binaryLeadChanges y₁ (s - 1) : ℝ)))
      k (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hk1, hlt2⟩, hkgt1⟩)
    exact (hle.trans_lt hk_lt_sw1).false
  · exact h1 ⟨k, Finset.mem_Ico.mpr ⟨hk1, hlt2⟩, hkgt1⟩

private lemma smartBinarySwitchTime_congr_eq_of_le {n : ℕ} (θ : ℝ) {y₁ y₂ : Fin n → Bool}
    {t : Fin n} (h : ∀ i : Fin n, i.1 < t.1 → y₁ i = y₂ i)
    (hle : smartBinarySwitchTime n θ y₁ ≤ t.1) :
    smartBinarySwitchTime n θ y₁ = smartBinarySwitchTime n θ y₂ := by
  classical
  have hlt1 : smartBinarySwitchTime n θ y₁ < n := hle.trans_lt t.2
  obtain ⟨hk1, hkgt1, hkpre1⟩ := smartBinarySwitchTime_lt_n_spec hlt1
  set k := smartBinarySwitchTime n θ y₁
  have hlc : binaryLeadChanges y₁ (k - 1) = binaryLeadChanges y₂ (k - 1) :=
    binaryLeadChanges_congr fun i hi ↦ h i (by omega)
  have hkgt2 : θ < (1 / 2 : ℝ) * (binaryLeadChanges y₂ (k - 1) : ℝ) := hlc ▸ hkgt1
  have h2 : ∃ s ∈ Finset.Ico 1 n, θ < (1 / 2 : ℝ) * (binaryLeadChanges y₂ (s - 1) : ℝ) :=
    ⟨k, Finset.mem_Ico.mpr ⟨hk1, hlt1⟩, hkgt2⟩
  rw [smartBinarySwitchTime, dite_eq_left_of_eq_true (eq_true h2)]
  set S2 := (Finset.Ico 1 n).filter
    (fun s ↦ θ < (1 / 2 : ℝ) * (binaryLeadChanges y₂ (s - 1) : ℝ))
  have hne2 : S2.Nonempty := ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hk1, hlt1⟩, hkgt2⟩⟩
  refine le_antisymm ?_
    (Finset.min'_le S2 k (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hk1, hlt1⟩, hkgt2⟩))
  by_contra! hm
  have hm' : S2.min' hne2 < k := hm
  have hmem := Finset.mem_filter.mp (Finset.min'_mem S2 hne2)
  have hlc_m : binaryLeadChanges y₁ (S2.min' hne2 - 1) =
      binaryLeadChanges y₂ (S2.min' hne2 - 1) :=
    binaryLeadChanges_congr fun i hi ↦
      h i ((hi.trans_le (Nat.sub_le _ 1)).trans (hm'.trans_le hle))
  have hle_m := hkpre1 (S2.min' hne2) (Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hmem.1).1, hm⟩)
  rw [hlc_m] at hle_m; linarith [hmem.2]

/-- SMART binary prediction policy: plays `binaryFTL n` up to `smartBinarySwitchTime n θ y`,
then switches to `ProbabilityTheory.coverBinaryPredictor` on the suffix sequence. -/
noncomputable def smartBinaryPredictor (n : ℕ) (θ : ℝ) : Fin n → (Fin n → Bool) → ℝ :=
  fun t y ↦
    let t_sw := smartBinarySwitchTime n θ y
    if h : t.1 < t_sw then binaryFTL n t y
    else coverBinaryPredictor (n - t_sw) ⟨t.1 - t_sw, Nat.sub_lt_sub_right (not_lt.mp h) t.2⟩
      (fun s ↦ y ⟨t_sw + s.1, by have := smartBinarySwitchTime_le n θ y; omega⟩)

lemma smartBinaryPredictor_def (n : ℕ) (θ : ℝ) (t : Fin n) (y : Fin n → Bool) :
    smartBinaryPredictor n θ t y =
      (let t_sw := smartBinarySwitchTime n θ y
       if h : t.1 < t_sw then binaryFTL n t y
       else coverBinaryPredictor (n - t_sw)
         ⟨t.1 - t_sw, Nat.sub_lt_sub_right (not_lt.mp h) t.2⟩
         (fun s ↦ y ⟨t_sw + s.1, by have := smartBinarySwitchTime_le n θ y; omega⟩)) := by rfl

lemma smartBinaryPredictor_apply_of_lt (n : ℕ) (θ : ℝ) {t : Fin n} {y : Fin n → Bool}
    (ht : t.1 < smartBinarySwitchTime n θ y) :
    smartBinaryPredictor n θ t y = binaryFTL n t y := by
  rw [smartBinaryPredictor_def]
  exact dite_eq_left_of_eq_true (eq_true ht)

lemma smartBinaryPredictor_apply_of_le (n : ℕ) (θ : ℝ) {t : Fin n} {y : Fin n → Bool}
    (ht : smartBinarySwitchTime n θ y ≤ t.1) :
    smartBinaryPredictor n θ t y =
      coverBinaryPredictor (n - smartBinarySwitchTime n θ y)
        ⟨t.1 - smartBinarySwitchTime n θ y, Nat.sub_lt_sub_right ht t.2⟩
        (fun s ↦ y ⟨smartBinarySwitchTime n θ y + s.1,
          by have := smartBinarySwitchTime_le n θ y; omega⟩) := by
  rw [smartBinaryPredictor_def]
  exact dite_eq_right_of_eq_false (eq_false (not_lt.mpr ht))

/-- `smartBinaryPredictor` is a causal binary prediction schedule for every horizon $n$ and
threshold $\theta$. -/
theorem isCausalSchedule_smartBinaryPredictor (n : ℕ) (θ : ℝ) :
    IsCausalSchedule (smartBinaryPredictor n θ) := by
  rw [isCausalSchedule_iff]
  intro t y₁ y₂ h
  rcases lt_or_ge t.1 (smartBinarySwitchTime n θ y₁) with hlt1 | hle1
  · have hlt2 := smartBinarySwitchTime_congr_of_lt θ h hlt1
    rw [smartBinaryPredictor_apply_of_lt n θ hlt1, smartBinaryPredictor_apply_of_lt n θ hlt2]
    exact (isCausalSchedule_iff.mp (isCausalSchedule_binaryFTL n)) t y₁ y₂ h
  · have hsw_eq := smartBinarySwitchTime_congr_eq_of_le θ h hle1
    have hle2 : smartBinarySwitchTime n θ y₂ ≤ t.1 := hsw_eq ▸ hle1
    rw [smartBinaryPredictor_apply_of_le n θ hle1, smartBinaryPredictor_apply_of_le n θ hle2]
    set k := smartBinarySwitchTime n θ y₁
    have hsub : ∀ s : Fin (n - k), s < ⟨t.1 - k, Nat.sub_lt_sub_right hle1 t.2⟩ →
        y₁ ⟨k + s.1, by have := smartBinarySwitchTime_le n θ y₁; omega⟩ =
        y₂ ⟨k + s.1, by have := smartBinarySwitchTime_le n θ y₁; omega⟩ := fun s hs ↦
      h ⟨k + s.1, by have := smartBinarySwitchTime_le n θ y₁; omega⟩
        (by change s.1 < t.1 - k at hs; change k + s.1 < t.1; omega)
    have hcov := (isCausalSchedule_iff.mp (isCausalSchedule_coverBinaryPredictor (n - k)))
      ⟨t.1 - k, Nat.sub_lt_sub_right hle1 t.2⟩ _ _ hsub
    have hfn : ∀ m₁ m₂ (hm : m₁ = m₂) (j₁ : Fin m₁) (j₂ : Fin m₂) (hj : j₁.1 = j₂.1)
        (u₁ : Fin m₁ → Bool) (u₂ : Fin m₂ → Bool)
        (hu : ∀ s : Fin m₁, u₁ s = u₂ ⟨s.1, hm ▸ s.2⟩),
        coverBinaryPredictor m₁ j₁ u₁ = coverBinaryPredictor m₂ j₂ u₂ := by
      rintro m₁ _ rfl j₁ j₂ hj u₁ u₂ hu
      rw [Fin.ext hj, funext hu]
    rw [hcov]
    exact hfn (n - k) (n - smartBinarySwitchTime n θ y₂) (by rw [hsw_eq]) _ _
      (by dsimp only; rw [hsw_eq]) _ _ fun s ↦ by simp only [hsw_eq]

/-- Every forecast produced by `smartBinaryPredictor` lies in $[0, 1]$. -/
theorem smartBinaryPredictor_mem_Icc (n : ℕ) (θ : ℝ) (t : Fin n) (y : Fin n → Bool) :
    smartBinaryPredictor n θ t y ∈ Set.Icc (0 : ℝ) 1 := by
  rcases lt_or_ge t.1 (smartBinarySwitchTime n θ y) with hlt | hle
  · rw [smartBinaryPredictor_apply_of_lt n θ hlt]
    exact binaryFTL_mem_Icc n t y
  · rw [smartBinaryPredictor_apply_of_le n θ hle]
    exact coverBinaryPredictor_mem_Icc _ _ _

end SmartBinaryPredictor

/-! ### Deterministic 2-Approximation Guarantee for Binary Prediction -/

section DeterministicBinaryPrediction

private lemma card_split_lt {n k : ℕ} (hk : k ≤ n) (p : Fin n → Prop) [DecidablePred p] :
    #{t : Fin n | p t} =
      #{i : Fin k | p ⟨i.1, i.2.trans_le hk⟩} +
        #{s : Fin (n - k) | p ⟨k + s.1, by omega⟩} := by
  rw [← Finset.card_filter_add_card_filter_not (s := Finset.univ.filter p)
    (p := fun t : Fin n ↦ t.1 < k)]
  congr 1
  · refine Finset.card_bij (fun t ht ↦ ⟨t.1, (Finset.mem_filter.mp ht).2⟩)
      (fun t ht ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢; exact ht.1)
      (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun i hi ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact ⟨⟨i.1, i.2.trans_le hk⟩, by simp [hi], rfl⟩)
  · refine Finset.card_bij
      (fun t ht ↦ ⟨t.1 - k, Nat.sub_lt_sub_right (not_lt.mp (Finset.mem_filter.mp ht).2) t.2⟩)
      (fun t ht ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
        have hidx : (⟨k + (t.1 - k), by omega⟩ : Fin n) = t :=
          Fin.ext (Nat.add_sub_of_le (not_lt.mp ht.2))
        simpa [hidx] using ht.1)
      (fun t₁ ht₁ t₂ ht₂ h ↦ Fin.ext (by
        have h1 := not_lt.mp (Finset.mem_filter.mp ht₁).2
        have h2 := not_lt.mp (Finset.mem_filter.mp ht₂).2
        have hv := Fin.mk.inj h; omega))
      (fun s hs ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
        exact ⟨⟨k + s.1, by omega⟩, by simp [hs], Fin.ext (by simp)⟩)

private lemma card_lt_sub {n k : ℕ} (hk : k ≤ n) {j : ℕ} (hj : j ≤ k)
    (y : Fin n → Bool) (b : Bool) :
    #{i : Fin n | i.1 < j ∧ y i = b} =
      #{i : Fin k | i.1 < j ∧ y ⟨i.1, i.2.trans_le hk⟩ = b} := by
  refine Finset.card_bij (fun i hi ↦ ⟨i.1, (Finset.mem_filter.mp hi).2.1.trans_le hj⟩)
    (fun i hi ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi)
    (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun i hi ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact ⟨⟨i.1, i.2.trans_le hk⟩, by simp [hi], rfl⟩)

private lemma binaryPredLoss_smartBinaryPredictor_eq_split (n : ℕ) (θ : ℝ) (y : Fin n → Bool) :
    let k := smartBinarySwitchTime n θ y
    let hk := smartBinarySwitchTime_le n θ y
    let yPre : Fin k → Bool := fun i ↦ y ⟨i.1, i.2.trans_le hk⟩
    let ySuf : Fin (n - k) → Bool := fun s ↦ y ⟨k + s.1, by omega⟩
    binaryPredLoss (smartBinaryPredictor n θ) y =
      binaryPredLoss (binaryFTL k) yPre + binaryPredLoss (coverBinaryPredictor (n - k)) ySuf := by
  intro k hk yPre ySuf
  rw [binaryPredLoss_def, binaryPredLoss_def, binaryPredLoss_def,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun t : Fin n ↦ t.1 < k)]
  congr 1
  · refine Finset.sum_bij (fun t ht ↦ ⟨t.1, (Finset.mem_filter.mp ht).2⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun i _ ↦ ⟨⟨i.1, i.2.trans_le hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, rfl⟩)
      fun t ht ↦ ?_
    have htk : t.1 < k := (Finset.mem_filter.mp ht).2
    rw [smartBinaryPredictor_apply_of_lt n θ htk, binaryFTL_def, binaryFTL_def]
    have hmaj : binaryMajorityLeader y t.1 = binaryMajorityLeader yPre t.1 := by
      rw [binaryMajorityLeader_def, binaryMajorityLeader_def,
        card_lt_sub hk htk.le y true, card_lt_sub hk htk.le y false]
    rw [hmaj]
  · refine Finset.sum_bij
      (fun t ht ↦ ⟨t.1 - k, Nat.sub_lt_sub_right (not_lt.mp (Finset.mem_filter.mp ht).2) t.2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun t₁ ht₁ t₂ ht₂ h ↦ Fin.ext (by
        have h1 := not_lt.mp (Finset.mem_filter.mp ht₁).2
        have h2 := not_lt.mp (Finset.mem_filter.mp ht₂).2
        have hv := Fin.mk.inj h; omega))
      (fun s _ ↦ ⟨⟨k + s.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩,
        Fin.ext (by simp)⟩)
      fun t ht ↦ ?_
    have htk : k ≤ t.1 := not_lt.mp (Finset.mem_filter.mp ht).2
    rw [smartBinaryPredictor_apply_of_le n θ htk]
    have hidx : (⟨k + (t.1 - k), by omega⟩ : Fin n) = t := Fin.ext (Nat.add_sub_of_le htk)
    simp only [ySuf, hidx]; rfl

private lemma binaryPredLoss_smartBinaryPredictor_eq_split_of_eq {n m : ℕ} (θ : ℝ)
    (y : Fin n → Bool) (hsw : smartBinarySwitchTime n θ y = m) (hm : m ≤ n) :
    binaryPredLoss (smartBinaryPredictor n θ) y =
      binaryPredLoss (binaryFTL m) (fun i ↦ y ⟨i.1, i.2.trans_le hm⟩) +
        binaryPredLoss (coverBinaryPredictor (n - m)) (fun s ↦ y ⟨m + s.1, by omega⟩) := by
  subst hsw; exact binaryPredLoss_smartBinaryPredictor_eq_split n θ y

private lemma binaryHindsightMinLoss_split_le (n : ℕ) {k : ℕ} (hk : k ≤ n) (y : Fin n → Bool) :
    let yPre : Fin k → Bool := fun i ↦ y ⟨i.1, i.2.trans_le hk⟩
    let ySuf : Fin (n - k) → Bool := fun s ↦ y ⟨k + s.1, by omega⟩
    binaryHindsightMinLoss yPre + binaryHindsightMinLoss ySuf ≤ binaryHindsightMinLoss y := by
  intro yPre ySuf
  rw [binaryHindsightMinLoss_eq_min_ones_zeros, binaryHindsightMinLoss_eq_min_ones_zeros,
    binaryHindsightMinLoss_eq_min_ones_zeros]
  have hones : (#{t : Fin n | y t = true} : ℝ) =
      (#{i : Fin k | yPre i = true} : ℝ) + (#{s : Fin (n - k) | ySuf s = true} : ℝ) := by
    exact_mod_cast card_split_lt hk (fun t ↦ y t = true)
  rw [hones, Nat.cast_sub hk]
  have hmin1 := min_le_left (#{i : Fin k | yPre i = true} : ℝ)
    ((k : ℝ) - (#{i : Fin k | yPre i = true} : ℝ))
  have hmin2 := min_le_right (#{i : Fin k | yPre i = true} : ℝ)
    ((k : ℝ) - (#{i : Fin k | yPre i = true} : ℝ))
  have hmin3 := min_le_left (#{s : Fin (n - k) | ySuf s = true} : ℝ)
    ((n : ℝ) - (k : ℝ) - (#{s : Fin (n - k) | ySuf s = true} : ℝ))
  have hmin4 := min_le_right (#{s : Fin (n - k) | ySuf s = true} : ℝ)
    ((n : ℝ) - (k : ℝ) - (#{s : Fin (n - k) | ySuf s = true} : ℝ))
  exact le_min (by linarith) (by linarith)

/-- Prefix/suffix regret split for `smartBinaryPredictor`. -/
theorem binaryPredRegret_smartBinaryPredictor_le_split (n : ℕ) (θ : ℝ) (y : Fin n → Bool) :
    binaryPredRegret (smartBinaryPredictor n θ) y ≤
      (if 1 ≤ smartBinarySwitchTime n θ y then
        (1 / 2 : ℝ) * (binaryLeadChanges y (smartBinarySwitchTime n θ y - 1) : ℝ)
      else 0) + coverMinimaxRegret (n - smartBinarySwitchTime n θ y) := by
  set k := smartBinarySwitchTime n θ y
  have hk : k ≤ n := smartBinarySwitchTime_le n θ y
  let yPre : Fin k → Bool := fun i ↦ y ⟨i.1, i.2.trans_le hk⟩
  let ySuf : Fin (n - k) → Bool := fun s ↦ y ⟨k + s.1, by omega⟩
  have hloss := binaryPredLoss_smartBinaryPredictor_eq_split n θ y
  have hmin := binaryHindsightMinLoss_split_le n hk y
  have hsuf_reg : binaryPredRegret (coverBinaryPredictor (n - k)) ySuf =
      coverMinimaxRegret (n - k) := binaryPredRegret_coverBinaryPredictor (n - k) ySuf
  have hpre_reg : binaryPredRegret (binaryFTL k) yPre =
      if 1 ≤ k then (1 / 2 : ℝ) * (binaryLeadChanges y (k - 1) : ℝ) else 0 := by
    split_ifs with hk1
    · rw [binaryPredRegret_binaryFTL_eq_half_leadChanges hk1 yPre]
      have hlc : binaryLeadChanges yPre (k - 1) = binaryLeadChanges y (k - 1) := by
        rw [binaryLeadChanges_def, binaryLeadChanges_def,
          Nat.min_eq_left (Nat.sub_le k 1), Nat.min_eq_left ((Nat.sub_le k 1).trans hk)]
        congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_range]
        refine and_congr_right fun hj ↦ ?_
        rw [← card_lt_sub hk (le_trans (Nat.lt_succ_iff.mp hj) (Nat.sub_le k 1)) y true]
      rw [hlc]
    · have hk0 : k = 0 := by omega
      rw [binaryPredRegret_def, binaryPredLoss_def, binaryHindsightMinLoss_eq_min_ones_zeros]
      have hcard0 : (#{i : Fin k | yPre i = true} : ℝ) = 0 := by
        have hemp : ({i : Fin k | yPre i = true} : Finset (Fin k)) = ∅ :=
          Finset.eq_empty_of_forall_notMem fun i _ ↦ Nat.not_lt_zero i.1 (hk0 ▸ i.2)
        rw [hemp, Finset.card_empty, Nat.cast_zero]
      have hsum0 : ∑ t : Fin k, |binaryFTL k t yPre - binaryBit (yPre t)| = 0 :=
        Finset.sum_eq_zero fun t _ ↦ False.elim (Nat.not_lt_zero t.1 (hk0 ▸ t.2))
      rw [hsum0, hcard0, hk0]
      norm_num
  rw [binaryPredRegret_def] at hpre_reg hsuf_reg ⊢
  linarith

/-- Threshold + 1/2 upper bound for `smartBinaryPredictor` when $\theta \ge 0$. -/
theorem binaryPredRegret_smartBinaryPredictor_le_threshold_add_half (n : ℕ) {θ : ℝ} (hθ : 0 ≤ θ)
    (y : Fin n → Bool) :
    binaryPredRegret (smartBinaryPredictor n θ) y ≤
      θ + coverMinimaxRegret (n - smartBinarySwitchTime n θ y) + 1 / 2 := by
  have hsplit := binaryPredRegret_smartBinaryPredictor_le_split n θ y
  set k := smartBinarySwitchTime n θ y
  have hk : k ≤ n := smartBinarySwitchTime_le n θ y
  have hpre : (if 1 ≤ k then (1 / 2 : ℝ) * (binaryLeadChanges y (k - 1) : ℝ) else 0) ≤
      θ + 1 / 2 := by
    split_ifs with hk1
    · rcases eq_or_lt_of_le hk1 with hk_eq | hk2
      · have h0 : binaryLeadChanges y 0 = 1 := by
          rw [binaryLeadChanges_def]
          have hset : (Finset.range (min 0 n + 1)).filter
              (fun j ↦ 2 * #{i : Fin n | i.1 < j ∧ y i = true} = j) = {0} := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
            exact ⟨fun h ↦ by have := h.1; rw [Nat.zero_min] at this; omega,
              fun h ↦ by subst h; simp⟩
          rw [hset, Finset.card_singleton]
        rw [← hk_eq, Nat.sub_self, h0]
        norm_num
        linarith
      · have hk1_ge : 1 ≤ k - 1 := by omega
        have hlt_k : k - 1 < k := by omega
        have hle_θ : (1 / 2 : ℝ) * (binaryLeadChanges y (k - 2) : ℝ) ≤ θ := by
          have h := (lt_smartBinarySwitchTime_iff_of_one_le θ y hk1_ge).mp hlt_k
          simpa [show k - 1 - 1 = k - 2 by omega] using h.2
        have hstep : binaryLeadChanges y (k - 1) ≤ binaryLeadChanges y (k - 2) + 1 := by
          have hkeq : k - 2 + 1 = k - 1 := by omega
          rw [← hkeq]
          exact binaryLeadChanges_succ_le y (k - 2)
        have hstepR : (binaryLeadChanges y (k - 1) : ℝ) ≤
            (binaryLeadChanges y (k - 2) : ℝ) + 1 := by exact_mod_cast hstep
        linarith
    · linarith
  linarith

/-- When $\mathrm{Reg}(\mathrm{FTL}, y^n) \le \theta$, `smartBinaryPredictor` never switches and
incurs the exact regret of `binaryFTL`. -/
theorem binaryPredRegret_smartBinaryPredictor_of_le_threshold (n : ℕ) {θ : ℝ}
    {y : Fin n → Bool} (hle : binaryPredRegret (binaryFTL n) y ≤ θ) :
    binaryPredRegret (smartBinaryPredictor n θ) y = binaryPredRegret (binaryFTL n) y := by
  have hsw : smartBinarySwitchTime n θ y = n := smartBinarySwitchTime_eq_n_of_le hle
  rw [binaryPredRegret_def, binaryPredRegret_def, binaryPredLoss_def, binaryPredLoss_def]
  congr 1
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have ht : t.1 < smartBinarySwitchTime n θ y := hsw.symm ▸ t.2
  rw [smartBinaryPredictor_apply_of_lt n θ ht]

/-- **Deterministic Binary Prediction Guarantee**: for all $n \in \mathbb{N}$ and
$y \in \{0, 1\}^n$, playing `smartBinaryPredictor` with $\theta = \sqrt{n / (2\pi)}$ ensures
regret at most $2 \min\{\mathrm{Reg}(\mathrm{FTL}, y^n), \mathrm{Reg}(\mathrm{Cover}, y^n)\} + 1$.
-/
theorem binaryPredRegret_smartBinaryPredictor_sqrt_le (n : ℕ) (y : Fin n → Bool) :
    binaryPredRegret (smartBinaryPredictor n (Real.sqrt ((n : ℝ) / (2 * Real.pi)))) y ≤
      2 * min (binaryPredRegret (binaryFTL n) y)
        (binaryPredRegret (coverBinaryPredictor n) y) + 1 := by
  rw [binaryPredRegret_coverBinaryPredictor]
  set θ := Real.sqrt ((n : ℝ) / (2 * Real.pi))
  set r := binaryPredRegret (binaryFTL n) y
  set f := coverMinimaxRegret n
  have hθ_nn : 0 ≤ θ := Real.sqrt_nonneg _
  have habs := abs_coverMinimaxRegret_sub_sqrt_le n
  have hf_sub_θ : f - θ ≤ 1 / 4 := (abs_sub_le_iff.mp habs).1
  have hθ_sub_f : θ - f ≤ 1 / 4 := (abs_sub_le_iff.mp habs).2
  have hf_nn : 0 ≤ f := coverMinimaxRegret_zero ▸ coverMinimaxRegret_mono (Nat.zero_le n)
  rcases le_or_gt r θ with hle | hlt
  · rw [binaryPredRegret_smartBinaryPredictor_of_le_threshold n hle]
    rcases le_or_gt r f with hrf | hfr
    · rw [min_eq_left hrf]
      have hr_nn : 0 ≤ r := by
        rcases eq_or_ne n 0 with rfl | hn
        · simp [r]
        · rw [show r = binaryPredRegret (binaryFTL n) y from rfl,
            binaryPredRegret_binaryFTL_eq_half_leadChanges (Nat.one_le_iff_ne_zero.mpr hn) y]
          positivity
      linarith
    · rw [min_eq_right hfr.le]
      linarith
  · have hthr := binaryPredRegret_smartBinaryPredictor_le_threshold_add_half n hθ_nn y
    have hcov_le : coverMinimaxRegret (n - smartBinarySwitchTime n θ y) ≤ f :=
      coverMinimaxRegret_mono (Nat.sub_le n _)
    rcases le_or_gt r f with hrf | hfr
    · rw [min_eq_left hrf]
      linarith
    · rw [min_eq_right hfr.le]
      linarith

/-- `smartBinaryPredictor` with deterministic threshold $\theta = \sqrt{n / (2\pi)}$ is
$4$-instance optimal on every horizon $n \in \mathbb{N}$. -/
theorem isBinaryInstanceOptimal_smartBinaryPredictor_det (n : ℕ) :
    IsBinaryInstanceOptimal (smartBinaryPredictor n (Real.sqrt ((n : ℝ) / (2 * Real.pi)))) 4 := by
  rw [isBinaryInstanceOptimal_iff]
  refine ⟨by norm_num, fun y ↦ ?_⟩
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    have hdet := binaryPredRegret_smartBinaryPredictor_sqrt_le n y
    rw [binaryPredRegret_coverBinaryPredictor] at hdet
    have hf_half : 1 / 2 ≤ coverMinimaxRegret n := coverMinimaxRegret_ge_half hn1
    have hr_half : 1 / 2 ≤ binaryPredRegret (binaryFTL n) y := by
      rw [binaryPredRegret_binaryFTL_eq_half_leadChanges hn1 y]
      have hlc : (1 : ℝ) ≤ (binaryLeadChanges y (n - 1) : ℝ) := by
        exact_mod_cast one_le_binaryLeadChanges y (n - 1)
      linarith
    have hmin_half : 1 / 2 ≤ min (binaryPredRegret (binaryFTL n) y) (coverMinimaxRegret n) :=
      le_min hr_half hf_half
    linarith

end DeterministicBinaryPrediction

/-! ### Randomized Binary Prediction, Convex Mixture, and Counterexamples -/

section RandomizedBinaryPrediction

private lemma intervalIntegrable_comp_nat_binary {k : ℝ → ℕ}
    (hk : MonotoneOn k (Set.Ioc 0 1) ∨ AntitoneOn k (Set.Ioc 0 1))
    (val : ℕ → ℝ) {N : ℕ} (hkN : ∀ u ∈ Set.Ioc (0 : ℝ) 1, k u ≤ N) :
    IntervalIntegrable (fun u ↦ val (k u)) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  have hk_ae : AEMeasurable k (volume.restrict (Set.Ioc 0 1)) := by
    rcases hk with hmono | hanti
    · exact aemeasurable_restrict_of_monotoneOn measurableSet_Ioc hmono
    · exact aemeasurable_restrict_of_antitoneOn measurableSet_Ioc hanti
  have hf_ae : AEStronglyMeasurable (fun u ↦ val (k u)) (volume.restrict (Set.Ioc 0 1)) :=
    ((Measurable.of_discrete (f := val)).comp_aemeasurable hk_ae).aestronglyMeasurable
  refine Integrable.of_bound hf_ae (∑ j ∈ Finset.range (N + 1), |val j|) ?_
  refine (ae_restrict_mem measurableSet_Ioc).mono fun u hu ↦ ?_
  rw [Real.norm_eq_abs]
  exact Finset.single_le_sum (fun j _ ↦ abs_nonneg (val j))
    (Finset.mem_range.mpr (Nat.lt_succ_of_le (hkN u hu)))

private lemma smartBinaryPredictor_eq_of_switch (n : ℕ) (θ : ℝ) (t : Fin n) (y : Fin n → Bool) :
    smartBinaryPredictor n θ t y =
      let k := smartBinarySwitchTime n θ y
      if h : t.1 < k then binaryFTL n t y
      else if hk : k ≤ n then
        coverBinaryPredictor (n - k) ⟨t.1 - k, by omega⟩
          (fun s ↦ y ⟨k + s.1, by omega⟩)
      else binaryFTL n t y := by
  rcases lt_or_ge t.1 (smartBinarySwitchTime n θ y) with hlt | hle
  · rw [smartBinaryPredictor_apply_of_lt n θ hlt]
    simp only [hlt, ↓reduceDIte]
  · rw [smartBinaryPredictor_apply_of_le n θ hle]
    have hnot : ¬ t.1 < smartBinarySwitchTime n θ y := not_lt.mpr hle
    have hkn := smartBinarySwitchTime_le n θ y
    simp only [hnot, ↓reduceDIte, hkn]

/-- Interval integrability over $u \in [0, 1]$ of the randomized `smartBinaryPredictor`
forecast at round $t$. -/
theorem intervalIntegrable_smartBinaryPredictor_rand (n : ℕ) (B : ℝ) (t : Fin n)
    (y : Fin n → Bool) :
    IntervalIntegrable
      (fun u ↦ smartBinaryPredictor n (skiRentalThreshold B u) t y) volume 0 1 := by
  let k : ℝ → ℕ := fun u ↦ smartBinarySwitchTime n (skiRentalThreshold B u) y
  let val : ℕ → ℝ := fun j ↦
    if h : t.1 < j then binaryFTL n t y
    else if hj : j ≤ n then
      coverBinaryPredictor (n - j) ⟨t.1 - j, by omega⟩ (fun s ↦ y ⟨j + s.1, by omega⟩)
    else binaryFTL n t y
  have hkN : ∀ u ∈ Set.Ioc (0 : ℝ) 1, k u ≤ n := fun u _ ↦
    smartBinarySwitchTime_le n (skiRentalThreshold B u) y
  have hk_mono : MonotoneOn k (Set.Ioc 0 1) ∨ AntitoneOn k (Set.Ioc 0 1) := by
    rcases le_total 0 B with hB | hB
    · left; intro u hu v hv huv
      exact smartBinarySwitchTime_mono n y (monotoneOn_skiRentalThreshold hB hu.1.le hv.1.le huv)
    · right; intro u hu v hv huv
      exact smartBinarySwitchTime_mono n y (antitoneOn_skiRentalThreshold hB hu.1.le hv.1.le huv)
  refine (intervalIntegrable_comp_nat_binary hk_mono val hkN).congr fun u _ ↦ ?_
  exact (smartBinaryPredictor_eq_of_switch n (skiRentalThreshold B u) t y).symm

/-- Interval integrability over $u \in [0, 1]$ of the randomized SMART binary prediction regret.
-/
theorem intervalIntegrable_binaryPredRegret_smartBinaryPredictor (n : ℕ) (B : ℝ)
    (y : Fin n → Bool) :
    IntervalIntegrable
      (fun u ↦ binaryPredRegret (smartBinaryPredictor n (skiRentalThreshold B u)) y)
      volume 0 1 := by
  let k : ℝ → ℕ := fun u ↦ smartBinarySwitchTime n (skiRentalThreshold B u) y
  let val : ℕ → ℝ := fun j ↦
    (∑ t : Fin n, |(if h : t.1 < j then binaryFTL n t y
      else if hj : j ≤ n then
        coverBinaryPredictor (n - j) ⟨t.1 - j, by omega⟩ (fun s ↦ y ⟨j + s.1, by omega⟩)
      else binaryFTL n t y) - binaryBit (y t)|) - binaryHindsightMinLoss y
  have hkN : ∀ u ∈ Set.Ioc (0 : ℝ) 1, k u ≤ n := fun u _ ↦
    smartBinarySwitchTime_le n (skiRentalThreshold B u) y
  have hk_mono : MonotoneOn k (Set.Ioc 0 1) ∨ AntitoneOn k (Set.Ioc 0 1) := by
    rcases le_total 0 B with hB | hB
    · left; intro u hu v hv huv
      exact smartBinarySwitchTime_mono n y (monotoneOn_skiRentalThreshold hB hu.1.le hv.1.le huv)
    · right; intro u hu v hv huv
      exact smartBinarySwitchTime_mono n y (antitoneOn_skiRentalThreshold hB hu.1.le hv.1.le huv)
  refine (intervalIntegrable_comp_nat_binary hk_mono val hkN).congr fun u _ ↦ ?_
  dsimp [val, k]
  rw [binaryPredRegret_def, binaryPredLoss_def]
  congr 1
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [smartBinaryPredictor_eq_of_switch]

private lemma exp_div_exp_sub_one_lt_two :
    Real.exp 1 / (Real.exp 1 - 1) < 2 := by
  have he2 : 2 < Real.exp 1 := Real.exp_one_gt_two
  rw [div_lt_iff₀ (by linarith)]
  linarith

private lemma exp_div_four_add_half_lt_one :
    Real.exp 1 / (Real.exp 1 - 1) * (1 / 4) + 1 / 2 < 1 := by
  linarith [exp_div_exp_sub_one_lt_two]

/-- **Sharp Repaired Randomized Binary Prediction Guarantee**: drawing
$U \sim \mathrm{Uniform}[0, 1]$ and setting $\theta = \sqrt{n / (2\pi)} \ln(1 + (e - 1) U)$, the
expected regret satisfies $\mathbb{E}[\mathrm{Reg}(\mathrm{SMART}, y^n)] \le \frac{e}{e - 1}
\min\{\mathrm{Reg}(\mathrm{FTL}, y^n), \mathrm{Reg}(\mathrm{Cover}, y^n)\} + 1$. -/
theorem expected_binaryPredRegret_smartBinaryPredictor_rand_le (n : ℕ) (y : Fin n → Bool) :
    ∫ u in (0 : ℝ)..1,
      binaryPredRegret (smartBinaryPredictor n
        (skiRentalThreshold (Real.sqrt ((n : ℝ) / (2 * Real.pi))) u)) y ≤
      (Real.exp 1 / (Real.exp 1 - 1)) *
        min (binaryPredRegret (binaryFTL n) y) (binaryPredRegret (coverBinaryPredictor n) y) +
        1 := by
  rw [binaryPredRegret_coverBinaryPredictor]
  set g := Real.sqrt ((n : ℝ) / (2 * Real.pi))
  set r := binaryPredRegret (binaryFTL n) y
  set f := coverMinimaxRegret n
  have hg_nn : 0 ≤ g := Real.sqrt_nonneg _
  have hf_nn : 0 ≤ f := coverMinimaxRegret_zero ▸ coverMinimaxRegret_mono (Nat.zero_le n)
  have hr_nn : 0 ≤ r := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp [r]
    · rw [show r = binaryPredRegret (binaryFTL n) y from rfl,
        binaryPredRegret_binaryFTL_eq_half_leadChanges (Nat.one_le_iff_ne_zero.mpr hn) y]
      positivity
  obtain ⟨hbound_int, hbound_le⟩ := integral_skiRental_bound_general hr_nn hg_nn
    (by norm_num : (0 : ℝ) ≤ 1 / 2) hf_nn
  have hf_int := intervalIntegrable_binaryPredRegret_smartBinaryPredictor n g y
  have hpt : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      binaryPredRegret (smartBinaryPredictor n (skiRentalThreshold g u)) y ≤
        if skiRentalThreshold g u < r then skiRentalThreshold g u + f + 1 / 2 else r := by
    intro u hu
    have hθ : 0 ≤ skiRentalThreshold g u := skiRentalThreshold_nonneg hg_nn hu.1
    split_ifs with hlt
    · have hthr := binaryPredRegret_smartBinaryPredictor_le_threshold_add_half n hθ y
      have hcov :
          coverMinimaxRegret (n - smartBinarySwitchTime n (skiRentalThreshold g u) y) ≤ f :=
        coverMinimaxRegret_mono (Nat.sub_le n _)
      linarith
    · rw [binaryPredRegret_smartBinaryPredictor_of_le_threshold n (not_lt.mp hlt)]
  have hmono := intervalIntegral.integral_mono_on zero_le_one hf_int hbound_int hpt
  have hcalc := hmono.trans hbound_le
  have habs := abs_coverMinimaxRegret_sub_sqrt_le n
  have hf_sub_g : f - g ≤ 1 / 4 := (abs_sub_le_iff.mp habs).1
  have hg_sub_f : g - f ≤ 1 / 4 := (abs_sub_le_iff.mp habs).2
  have hratio_nn : 0 ≤ Real.exp 1 / (Real.exp 1 - 1) := by
    have he : 0 < Real.exp 1 - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr zero_lt_one)
    positivity
  rcases le_or_gt g f with hgf | hfg
  · have hmin_le : min r g ≤ min r f := le_min (min_le_left _ _) ((min_le_right _ _).trans hgf)
    have hmul : Real.exp 1 / (Real.exp 1 - 1) * min r g ≤
        Real.exp 1 / (Real.exp 1 - 1) * min r f := mul_le_mul_of_nonneg_left hmin_le hratio_nn
    have hmax : max (f - g) 0 ≤ 1 / 4 := max_le hf_sub_g (by norm_num)
    linarith
  · have hmax : max (f - g) 0 = 0 := max_eq_right (by linarith)
    rw [hmax] at hcalc
    rcases le_or_gt r f with hrf | hfr
    · rw [min_eq_left (hrf.trans hfg.le)] at hcalc
      rw [min_eq_left hrf]
      linarith
    · rw [min_eq_right hfr.le]
      have hmg : min r g ≤ f + 1 / 4 := (min_le_right r g).trans (by linarith)
      have hmul : Real.exp 1 / (Real.exp 1 - 1) * min r g ≤
          Real.exp 1 / (Real.exp 1 - 1) * (f + 1 / 4) :=
        mul_le_mul_of_nonneg_left hmg hratio_nn
      have hfin := exp_div_four_add_half_lt_one
      linarith

/-- Deterministic convex-mixture binary predictor obtained by integrating the randomized
`smartBinaryPredictor` forecasts over $u \in [0, 1]$. -/
noncomputable def mixedSmartBinaryPredictor (n : ℕ) : Fin n → (Fin n → Bool) → ℝ :=
  fun t y ↦ ∫ u in (0 : ℝ)..1,
    smartBinaryPredictor n (skiRentalThreshold (Real.sqrt ((n : ℝ) / (2 * Real.pi))) u) t y

lemma mixedSmartBinaryPredictor_def (n : ℕ) (t : Fin n) (y : Fin n → Bool) :
    mixedSmartBinaryPredictor n t y =
      ∫ u in (0 : ℝ)..1,
        smartBinaryPredictor n (skiRentalThreshold (Real.sqrt ((n : ℝ) / (2 * Real.pi))) u) t y :=
  by rfl

/-- `mixedSmartBinaryPredictor` is a causal binary prediction schedule. -/
theorem isCausalSchedule_mixedSmartBinaryPredictor (n : ℕ) :
    IsCausalSchedule (mixedSmartBinaryPredictor n) := by
  rw [isCausalSchedule_iff]
  intro t y₁ y₂ h
  rw [mixedSmartBinaryPredictor_def, mixedSmartBinaryPredictor_def]
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  exact (isCausalSchedule_iff.mp (isCausalSchedule_smartBinaryPredictor n _)) t y₁ y₂ h

/-- Every forecast produced by `mixedSmartBinaryPredictor` lies in $[0, 1]$. -/
theorem mixedSmartBinaryPredictor_mem_Icc (n : ℕ) (t : Fin n) (y : Fin n → Bool) :
    mixedSmartBinaryPredictor n t y ∈ Set.Icc (0 : ℝ) 1 := by
  have hint := intervalIntegrable_smartBinaryPredictor_rand n
    (Real.sqrt ((n : ℝ) / (2 * Real.pi))) t y
  rw [mixedSmartBinaryPredictor_def, Set.mem_Icc]
  refine ⟨intervalIntegral.integral_nonneg zero_le_one fun u _ ↦
    (smartBinaryPredictor_mem_Icc n _ t y).1, ?_⟩
  calc ∫ u in (0 : ℝ)..1, smartBinaryPredictor n _ t y
      ≤ ∫ _ in (0 : ℝ)..1, (1 : ℝ) :=
        intervalIntegral.integral_mono_on zero_le_one hint intervalIntegrable_const fun u _ ↦
          (smartBinaryPredictor_mem_Icc n _ t y).2
    _ = 1 := by simp

/-- Under binary $\ell_1$ loss, the regret of `mixedSmartBinaryPredictor` equals the expected
regret of randomized `smartBinaryPredictor`. -/
theorem binaryPredRegret_mixedSmartBinaryPredictor_eq_expected (n : ℕ) (y : Fin n → Bool) :
    binaryPredRegret (mixedSmartBinaryPredictor n) y =
      ∫ u in (0 : ℝ)..1,
        binaryPredRegret (smartBinaryPredictor n
          (skiRentalThreshold (Real.sqrt ((n : ℝ) / (2 * Real.pi))) u)) y := by
  set g := Real.sqrt ((n : ℝ) / (2 * Real.pi))
  have hint : ∀ t : Fin n, IntervalIntegrable
      (fun u ↦ |smartBinaryPredictor n (skiRentalThreshold g u) t y - binaryBit (y t)|)
      volume 0 1 := by
    intro t
    have hpred := intervalIntegrable_smartBinaryPredictor_rand n g t y
    cases hy : y t
    · refine hpred.congr fun u _ ↦ ?_
      rw [binaryBit_false, sub_zero,
        abs_of_nonneg (smartBinaryPredictor_mem_Icc n (skiRentalThreshold g u) t y).1]
    · refine ((intervalIntegrable_const (μ := volume) (a := 0) (b := 1) (c := (1 : ℝ))).sub
        hpred).congr fun u _ ↦ ?_
      have hmem := (smartBinaryPredictor_mem_Icc n (skiRentalThreshold g u) t y).2
      rw [binaryBit_true, abs_of_nonpos (by linarith)]; ring
  have hloss_int : IntervalIntegrable
      (fun u ↦ binaryPredLoss (smartBinaryPredictor n (skiRentalThreshold g u)) y)
      volume 0 1 := by
    have hrew : (fun u ↦ binaryPredLoss (smartBinaryPredictor n (skiRentalThreshold g u)) y) =
        ∑ t : Fin n, fun u ↦
          |smartBinaryPredictor n (skiRentalThreshold g u) t y - binaryBit (y t)| := by
      ext u; simp [binaryPredLoss_def]
    rw [hrew]
    exact IntervalIntegrable.sum Finset.univ fun t _ ↦ hint t
  have hloss : binaryPredLoss (mixedSmartBinaryPredictor n) y =
      ∫ u in (0 : ℝ)..1,
        binaryPredLoss (smartBinaryPredictor n (skiRentalThreshold g u)) y := by
    rw [binaryPredLoss_def]
    have hpt : ∀ t : Fin n,
        |mixedSmartBinaryPredictor n t y - binaryBit (y t)| =
          ∫ u in (0 : ℝ)..1,
            |smartBinaryPredictor n (skiRentalThreshold g u) t y - binaryBit (y t)| := by
      intro t
      have hmem := mixedSmartBinaryPredictor_mem_Icc n t y
      have hpred := intervalIntegrable_smartBinaryPredictor_rand n g t y
      cases hy : y t
      · rw [binaryBit_false, sub_zero, abs_of_nonneg hmem.1, mixedSmartBinaryPredictor_def]
        refine intervalIntegral.integral_congr fun u _ ↦ ?_
        rw [sub_zero,
          abs_of_nonneg (smartBinaryPredictor_mem_Icc n (skiRentalThreshold g u) t y).1]
      · rw [binaryBit_true, abs_of_nonpos (by linarith [hmem.2]), neg_sub,
          mixedSmartBinaryPredictor_def]
        have hsub_int : (1 : ℝ) - ∫ u in (0 : ℝ)..1,
            smartBinaryPredictor n
              (skiRentalThreshold (Real.sqrt ((n : ℝ) / (2 * Real.pi))) u) t y =
            ∫ u in (0 : ℝ)..1,
              (1 - smartBinaryPredictor n (skiRentalThreshold g u) t y) := by
          change (1 : ℝ) - ∫ u in (0 : ℝ)..1,
              smartBinaryPredictor n (skiRentalThreshold g u) t y = _
          rw [intervalIntegral.integral_sub intervalIntegrable_const hpred]; simp
        rw [hsub_int]
        refine intervalIntegral.integral_congr fun u _ ↦ ?_
        have hmem_u := (smartBinaryPredictor_mem_Icc n (skiRentalThreshold g u) t y).2
        rw [abs_of_nonpos (by linarith), neg_sub]
    simp_rw [hpt, ← intervalIntegral.integral_finsetSum (fun t _ ↦ hint t)]
    simp_rw [← binaryPredLoss_def]
  rw [binaryPredRegret_def, hloss]
  have hconst : binaryHindsightMinLoss y = ∫ _ in (0 : ℝ)..1, binaryHindsightMinLoss y := by simp
  nth_rw 1 [hconst]
  rw [← intervalIntegral.integral_sub hloss_int intervalIntegrable_const]
  simp_rw [← binaryPredRegret_def]

/-- Repaired $e / (e - 1)$ regret bound for `mixedSmartBinaryPredictor`. -/
theorem binaryPredRegret_mixedSmartBinaryPredictor_le (n : ℕ) (y : Fin n → Bool) :
    binaryPredRegret (mixedSmartBinaryPredictor n) y ≤
      (Real.exp 1 / (Real.exp 1 - 1)) *
        min (binaryPredRegret (binaryFTL n) y) (binaryPredRegret (coverBinaryPredictor n) y) +
        1 := by
  rw [binaryPredRegret_mixedSmartBinaryPredictor_eq_expected]
  exact expected_binaryPredRegret_smartBinaryPredictor_rand_le n y

private lemma isBinaryInstanceOptimal_mono {n : ℕ} {alg : Fin n → (Fin n → Bool) → ℝ}
    {γ₁ γ₂ : ℝ} (hγ : γ₁ ≤ γ₂) (h : IsBinaryInstanceOptimal alg γ₁) :
    IsBinaryInstanceOptimal alg γ₂ := by
  rw [isBinaryInstanceOptimal_iff] at h ⊢
  refine ⟨h.1.trans hγ, fun y ↦ (h.2 y).trans (mul_le_mul_of_nonneg_right hγ ?_)⟩
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    refine le_min ?_ ((coverMinimaxRegret_ge_half hn1).trans' (by norm_num))
    rw [binaryPredRegret_binaryFTL_eq_half_leadChanges hn1 y]; positivity

/-- `mixedSmartBinaryPredictor` is instance optimal on every horizon $n \in \mathbb{N}$ with
competitive ratio $e / (e - 1) + 2$ (and in particular $4$). -/
theorem isBinaryInstanceOptimal_mixedSmartBinaryPredictor (n : ℕ) :
    IsBinaryInstanceOptimal (mixedSmartBinaryPredictor n) (Real.exp 1 / (Real.exp 1 - 1) + 2) ∧
      IsBinaryInstanceOptimal (mixedSmartBinaryPredictor n) 4 := by
  have he : 0 < Real.exp 1 - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr zero_lt_one)
  have hge1 : 1 ≤ Real.exp 1 / (Real.exp 1 - 1) + 2 := by
    have hnn : 0 ≤ Real.exp 1 / (Real.exp 1 - 1) := by positivity
    linarith
  have h1 : IsBinaryInstanceOptimal (mixedSmartBinaryPredictor n)
      (Real.exp 1 / (Real.exp 1 - 1) + 2) := by
    rw [isBinaryInstanceOptimal_iff]
    refine ⟨hge1, fun y ↦ ?_⟩
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
      have hreg := binaryPredRegret_mixedSmartBinaryPredictor_le n y
      rw [binaryPredRegret_coverBinaryPredictor] at hreg
      have hf_half : 1 / 2 ≤ coverMinimaxRegret n := coverMinimaxRegret_ge_half hn1
      have hr_half : 1 / 2 ≤ binaryPredRegret (binaryFTL n) y := by
        rw [binaryPredRegret_binaryFTL_eq_half_leadChanges hn1 y]
        have hlc : (1 : ℝ) ≤ (binaryLeadChanges y (n - 1) : ℝ) := by
          exact_mod_cast one_le_binaryLeadChanges y (n - 1)
        linarith
      have hmin_half : 1 / 2 ≤ min (binaryPredRegret (binaryFTL n) y) (coverMinimaxRegret n) :=
        le_min hr_half hf_half
      linarith
  exact ⟨h1, isBinaryInstanceOptimal_mono (by linarith [exp_div_exp_sub_one_lt_two]) h1⟩

/-- Worst-case binary sequence parameterized by $c$ alternating pairs `(true, false)` followed by
`true`s (`n - 2c` ones). -/
def fmgBinarySeq (n c : ℕ) : Fin n → Bool :=
  fun t ↦ if t.1 < 2 * c then decide (Even t.1) else true

lemma fmgBinarySeq_def (n c : ℕ) :
    fmgBinarySeq n c = fun t : Fin n ↦ if t.1 < 2 * c then decide (Even t.1) else true := by rfl

private lemma card_fmg_true {n c j : ℕ} (hjn : j ≤ n) :
    #{i : Fin n | i.1 < j ∧ fmgBinarySeq n c i = true} =
      if j ≤ 2 * c then (j + 1) / 2 else j - c := by
  rcases le_or_gt j (2 * c) with hjc | hcj
  · simp only [hjc, ↓reduceIte]
    have hfilt : ({i : Fin n | i.1 < j ∧ fmgBinarySeq n c i = true} : Finset (Fin n)) =
        ({i : Fin n | i.1 < j ∧ Even i.1} : Finset (Fin n)) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, fmgBinarySeq_def]
      refine and_congr_right fun hi ↦ ?_
      simp [hi.trans_le hjc]
    rw [hfilt, card_fin_lt_and_even hjn]
  · simp only [not_le.mpr hcj, ↓reduceIte]
    have hcn : 2 * c ≤ n := hcj.le.trans hjn
    have hpart : ({i : Fin n | i.1 < j ∧ fmgBinarySeq n c i = true} : Finset (Fin n)) =
        ({i : Fin n | i.1 < 2 * c ∧ Even i.1} : Finset (Fin n)) ∪
          ({i : Fin n | 2 * c ≤ i.1 ∧ i.1 < j} : Finset (Fin n)) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        fmgBinarySeq_def]
      by_cases hic : i.1 < 2 * c
      · simp [hic, hic.trans hcj, not_le.mpr hic]
      · simp [hic, not_lt.mp hic]
    have hdisj : Disjoint ({i : Fin n | i.1 < 2 * c ∧ Even i.1} : Finset (Fin n))
        ({i : Fin n | 2 * c ≤ i.1 ∧ i.1 < j} : Finset (Fin n)) := by
      rw [Finset.disjoint_filter]; intro i _ h1 h2; omega
    have hcard2 : #{i : Fin n | 2 * c ≤ i.1 ∧ i.1 < j} = j - 2 * c := by
      rw [← Nat.card_Ico (2 * c) j]
      refine Finset.card_bij (fun i _ ↦ i.1)
        (fun i hi ↦ Finset.mem_Ico.mpr (by simpa using hi))
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun m hm ↦ ⟨⟨m, (Finset.mem_Ico.mp hm).2.trans_le hjn⟩,
          by simpa using Finset.mem_Ico.mp hm, rfl⟩)
    rw [hpart, Finset.card_union_of_disjoint hdisj, card_fin_lt_and_even hcn, hcard2]; omega

/-- Exact lead-change count of `fmgBinarySeq n c` up to time $t$. -/
theorem binaryLeadChanges_fmgBinarySeq (n c t : ℕ) :
    binaryLeadChanges (fmgBinarySeq n c) t = min (min t n) (2 * c) / 2 + 1 := by
  rw [binaryLeadChanges_def]
  have hfilt : (Finset.range (min t n + 1)).filter
      (fun j ↦ 2 * #{i : Fin n | i.1 < j ∧ fmgBinarySeq n c i = true} = j) =
      (Finset.range (min (min t n) (2 * c) + 1)).filter Even := by
    ext j; simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hj, heq⟩
      have hjn : j ≤ n := (Nat.lt_succ_iff.mp hj).trans (Nat.min_le_right t n)
      rw [card_fmg_true hjn] at heq
      split_ifs at heq with hjc
      · exact ⟨Nat.lt_succ_of_le (le_min (Nat.lt_succ_iff.mp hj) hjc), ⟨(j + 1) / 2, by omega⟩⟩
      · exfalso; omega
    · rintro ⟨hj, hev⟩
      have hjm : j ≤ min t n := (Nat.lt_succ_iff.mp hj).trans (Nat.min_le_left _ _)
      have hjc : j ≤ 2 * c := (Nat.lt_succ_iff.mp hj).trans (Nat.min_le_right _ _)
      refine ⟨Nat.lt_succ_of_le hjm, ?_⟩
      simp only [card_fmg_true (hjm.trans (Nat.min_le_right t n)), hjc, ↓reduceIte]
      obtain ⟨k, rfl⟩ := hev; omega
  rw [hfilt, card_range_even]

private lemma smartBinarySwitchTime_fmgBinarySeq {n c : ℕ} (hcn : 2 * c ≤ n)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθc : θ < (1 / 2 : ℝ) * (c : ℝ)) :
    smartBinarySwitchTime n θ (fmgBinarySeq n c) = 2 * Nat.floor (2 * θ) + 1 := by
  classical
  set k := Nat.floor (2 * θ)
  have hc1 : 1 ≤ c := by
    by_contra! hc0; rw [show c = 0 by omega] at hθc; simp at hθc; linarith
  have hk_lt_c : k < c := by rw [Nat.floor_lt (by linarith)]; linarith
  have ht0_ico : 2 * k + 1 ∈ Finset.Ico 1 n := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  have ht0_gt : θ < (1 / 2 : ℝ) * (binaryLeadChanges (fmgBinarySeq n c) (2 * k + 1 - 1) : ℝ) := by
    rw [Nat.add_sub_cancel, binaryLeadChanges_fmgBinarySeq,
      Nat.min_eq_left (by omega : 2 * k ≤ n), Nat.min_eq_left (by omega : 2 * k ≤ 2 * c),
      show 2 * k / 2 + 1 = k + 1 by omega]
    have hlt' : 2 * θ < ((k + 1 : ℕ) : ℝ) := by push_cast; exact Nat.lt_floor_add_one (2 * θ)
    linarith
  have hex : ∃ t ∈ Finset.Ico 1 n,
      θ < (1 / 2 : ℝ) * (binaryLeadChanges (fmgBinarySeq n c) (t - 1) : ℝ) :=
    ⟨2 * k + 1, ht0_ico, ht0_gt⟩
  rw [smartBinarySwitchTime, dite_eq_left_of_eq_true (eq_true hex)]
  set S := (Finset.Ico 1 n).filter
    (fun t ↦ θ < (1 / 2 : ℝ) * (binaryLeadChanges (fmgBinarySeq n c) (t - 1) : ℝ))
  refine le_antisymm (Finset.min'_le S _ (Finset.mem_filter.mpr ⟨ht0_ico, ht0_gt⟩)) ?_
  refine Finset.le_min' S _ _ fun s hs ↦ ?_
  have hs' := Finset.mem_filter.mp hs
  have hs1 : 1 ≤ s := (Finset.mem_Ico.mp hs'.1).1
  by_contra! hslt
  have hlc_le : binaryLeadChanges (fmgBinarySeq n c) (s - 1) ≤ k := by
    rw [binaryLeadChanges_fmgBinarySeq]; omega
  have hlcR : (binaryLeadChanges (fmgBinarySeq n c) (s - 1) : ℝ) ≤ (k : ℝ) := by
    exact_mod_cast hlc_le
  have hk_le : (k : ℝ) ≤ 2 * θ := Nat.floor_le (by linarith)
  linarith [hs'.2]

private lemma binaryPredRegret_smartBinaryPredictor_fmgBinarySeq_ge {n c : ℕ}
    (hcn : 2 * c + 1 ≤ n) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθc : θ < (1 / 2 : ℝ) * (c : ℝ)) :
    θ + coverMinimaxRegret (n - 2 * c) ≤
      binaryPredRegret (smartBinaryPredictor n θ) (fmgBinarySeq n c) := by
  have hcn0 : 2 * c ≤ n := by omega
  have hsw : smartBinarySwitchTime n θ (fmgBinarySeq n c) = 2 * Nat.floor (2 * θ) + 1 :=
    smartBinarySwitchTime_fmgBinarySeq hcn0 hθ0 hθc
  set k := Nat.floor (2 * θ)
  have hc1 : 1 ≤ c := by
    by_contra! hc0; rw [show c = 0 by omega] at hθc; simp at hθc; linarith
  have hk_lt_c : k < c := by rw [Nat.floor_lt (by linarith)]; linarith
  set y := fmgBinarySeq n c
  have hsw_le : 2 * k + 1 ≤ n := by omega
  let yPre : Fin (2 * k + 1) → Bool := fun i ↦ y ⟨i.1, i.2.trans_le hsw_le⟩
  let ySuf : Fin (n - (2 * k + 1)) → Bool := fun s ↦ y ⟨2 * k + 1 + s.1, by omega⟩
  have hloss : binaryPredLoss (smartBinaryPredictor n θ) y =
      binaryPredLoss (binaryFTL (2 * k + 1)) yPre +
        binaryPredLoss (coverBinaryPredictor (n - (2 * k + 1))) ySuf :=
    binaryPredLoss_smartBinaryPredictor_eq_split_of_eq θ y hsw hsw_le
  have hmin_y : binaryHindsightMinLoss y = (c : ℝ) := by
    rw [binaryHindsightMinLoss_eq_min_ones_zeros]
    have htr := card_fmg_true (n := n) (c := c) (j := n) le_rfl
    have hfilt : #{t : Fin n | y t = true} = #{i : Fin n | i.1 < n ∧ y i = true} := by
      congr 1; ext t; simp
    have hnot : ¬ n ≤ 2 * c := by omega
    rw [hfilt, htr]
    simp only [hnot, ↓reduceIte, Nat.cast_sub (by omega : c ≤ n)]
    have h2c : 2 * (c : ℝ) ≤ (n : ℝ) := by exact_mod_cast hcn0
    rw [show (n : ℝ) - ((n : ℝ) - (c : ℝ)) = (c : ℝ) by ring, min_eq_right (by linarith)]
  have hpre_alt : yPre = altBinarySeq (2 * k + 1) := by
    ext i; simp [yPre, y, fmgBinarySeq_def, altBinarySeq_apply, (by omega : i.1 < 2 * c)]
  have hmin_pre : binaryHindsightMinLoss yPre = (k : ℝ) := by
    rw [binaryHindsightMinLoss_eq_min_ones_zeros]
    have htr : #{t : Fin (2 * k + 1) | yPre t = true} = k + 1 := by
      rw [hpre_alt]
      have hcard := card_fin_lt_and_even (n := 2 * k + 1) (j := 2 * k + 1) le_rfl
      have hfilt : #{t : Fin (2 * k + 1) | altBinarySeq (2 * k + 1) t = true} =
          #{i : Fin (2 * k + 1) | i.1 < 2 * k + 1 ∧ Even i.1} := by
        congr 1; ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, altBinarySeq_apply,
          decide_eq_true_eq]
        exact ⟨fun h ↦ ⟨t.2, h⟩, fun ⟨_, h⟩ ↦ h⟩
      rw [hfilt, hcard]; omega
    rw [htr]; push_cast; rw [min_eq_right (by linarith)]; ring
  have hmin_suf : binaryHindsightMinLoss ySuf = ((c - k : ℕ) : ℝ) := by
    rw [binaryHindsightMinLoss_eq_min_ones_zeros]
    have hsuf_trues : #{s : Fin (n - (2 * k + 1)) | ySuf s = true} = n - c - k - 1 := by
      have htot := card_fmg_true (n := n) (c := c) (j := n) le_rfl
      have hnot : ¬ n ≤ 2 * c := by omega
      simp only [hnot, ↓reduceIte] at htot
      have hsplit := card_split_lt hsw_le (fun i ↦ y i = true)
      have htot_eq : #{t : Fin n | y t = true} = #{i : Fin n | i.1 < n ∧ y i = true} := by
        congr 1; ext t; simp
      have hpre_eq : #{i : Fin (2 * k + 1) | y ⟨i.1, i.2.trans_le hsw_le⟩ = true} =
          #{i : Fin n | i.1 < 2 * k + 1 ∧ y i = true} := by
        rw [card_lt_sub hsw_le le_rfl y true]
        congr 1; ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h ↦ ⟨i.2, h⟩, fun ⟨_, h⟩ ↦ h⟩
      have hpre_cnt := card_fmg_true (n := n) (c := c) (j := 2 * k + 1) hsw_le
      have hle2 : 2 * k + 1 ≤ 2 * c := by omega
      simp only [hle2, ↓reduceIte, show (2 * k + 1 + 1) / 2 = k + 1 by omega] at hpre_cnt
      have htot_val : #{t : Fin n | y t = true} = n - c := htot_eq.trans htot
      have hpre_val : #{i : Fin (2 * k + 1) | y ⟨i.1, i.2.trans_le hsw_le⟩ = true} = k + 1 :=
        hpre_eq.trans hpre_cnt
      have hsplit' : n - c = k + 1 + #{s : Fin (n - (2 * k + 1)) | ySuf s = true} := by
        rw [← htot_val, ← hpre_val]; exact hsplit
      omega
    rw [hsuf_trues]
    have hle_ck : c - k ≤ n - c - k - 1 := by omega
    have hle1 : n - c - k - 1 ≤ n - (2 * k + 1) := by omega
    have hsub_eq : ((n - (2 * k + 1) : ℕ) : ℝ) - ((n - c - k - 1 : ℕ) : ℝ) =
        ((c - k : ℕ) : ℝ) := by
      rw [← Nat.cast_sub hle1, show n - (2 * k + 1) - (n - c - k - 1) = c - k by omega]
    rw [hsub_eq, min_eq_right (by exact_mod_cast hle_ck)]
  have hmin_eq : binaryHindsightMinLoss yPre + binaryHindsightMinLoss ySuf =
      binaryHindsightMinLoss y := by
    rw [hmin_pre, hmin_suf, hmin_y, Nat.cast_sub hk_lt_c.le]; ring
  have hreg_pre : binaryPredRegret (binaryFTL (2 * k + 1)) yPre = ((k + 1 : ℕ) : ℝ) / 2 := by
    rw [hpre_alt, binaryPredRegret_binaryFTL_altBinarySeq (by omega),
      show (2 * k + 1 + 1) / 2 = k + 1 by omega]
  have hreg_suf : binaryPredRegret (coverBinaryPredictor (n - (2 * k + 1))) ySuf =
      coverMinimaxRegret (n - (2 * k + 1)) := binaryPredRegret_coverBinaryPredictor _ _
  have hreg_eq : binaryPredRegret (smartBinaryPredictor n θ) y =
      ((k + 1 : ℕ) : ℝ) / 2 + coverMinimaxRegret (n - (2 * k + 1)) := by
    rw [binaryPredRegret_def, hloss, ← hmin_eq]
    rw [binaryPredRegret_def] at hreg_pre hreg_suf
    linarith
  have hθ_lt : θ ≤ ((k + 1 : ℕ) : ℝ) / 2 := by
    have hlt' : 2 * θ < ((k + 1 : ℕ) : ℝ) := by push_cast; exact Nat.lt_floor_add_one (2 * θ)
    linarith
  have hcov_mono : coverMinimaxRegret (n - 2 * c) ≤ coverMinimaxRegret (n - (2 * k + 1)) :=
    coverMinimaxRegret_mono (by omega)
  linarith

private lemma tendsto_sqrt_div_two_pi :
    Tendsto (fun n : ℕ ↦ Real.sqrt ((n : ℝ) / (2 * Real.pi))) atTop atTop := by
  have hlin : Tendsto (fun n : ℕ ↦ (n : ℝ) * (2 * Real.pi)⁻¹) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity)
  exact (Real.tendsto_sqrt_atTop.comp hlin).congr fun n ↦ by
    simp only [Function.comp_apply, div_eq_mul_inv]

private lemma eventually_fmg_counterexample_setup :
    let c : ℕ → ℕ := fun n ↦ 2 * Nat.ceil (Real.sqrt ((n : ℝ) / (2 * Real.pi))) + 2
    (∀ᶠ n : ℕ in atTop,
      2 * c n + 1 ≤ n ∧
      Real.sqrt ((n : ℝ) / (2 * Real.pi)) < (1 / 2 : ℝ) * (c n : ℝ) ∧
      coverMinimaxRegret n < binaryPredRegret (binaryFTL n) (fmgBinarySeq n (c n))) ∧
    Tendsto (fun n : ℕ ↦
      coverMinimaxRegret (n - 2 * c n) / Real.sqrt ((n : ℝ) / (2 * Real.pi))) atTop (𝓝 1) := by
  intro c
  set B : ℕ → ℝ := fun n ↦ Real.sqrt ((n : ℝ) / (2 * Real.pi))
  have hc_ge : ∀ n : ℕ, 2 * B n + 2 ≤ (c n : ℝ) := fun n ↦ by
    have hceil := Nat.le_ceil (B n)
    have hnat : (c n : ℝ) = 2 * (Nat.ceil (B n) : ℝ) + 2 := by dsimp [c]; push_cast; ring
    linarith
  have hc_le : ∀ n : ℕ, (c n : ℝ) ≤ 2 * B n + 4 := fun n ↦ by
    have hceil := Nat.ceil_lt_add_one (show 0 ≤ B n by positivity)
    have hnat : (c n : ℝ) = 2 * (Nat.ceil (B n) : ℝ) + 2 := by dsimp [c]; push_cast; ring
    linarith
  have hB_div_n : Tendsto (fun n : ℕ ↦ B n / (n : ℝ)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ ↦ (Real.sqrt n)⁻¹) atTop (𝓝 0) :=
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
    have hmul : Tendsto (fun n : ℕ ↦ (1 / Real.sqrt (2 * Real.pi)) * (Real.sqrt n)⁻¹)
        atTop (𝓝 ((1 / Real.sqrt (2 * Real.pi)) * 0)) := tendsto_const_nhds.mul hinv
    rw [mul_zero] at hmul
    refine hmul.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hpi_pos : (0 : ℝ) < Real.sqrt (2 * Real.pi) := by positivity
    dsimp only
    rw [show B n = Real.sqrt n / Real.sqrt (2 * Real.pi) from Real.sqrt_div hn_pos.le _]
    conv_rhs => rhs; rw [(Real.mul_self_sqrt hn_pos.le).symm]
    field_simp [hpi_pos.ne', (Real.sqrt_pos.mpr hn_pos).ne']
  have hc_div_n : Tendsto (fun n : ℕ ↦ (2 * (c n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 0) := by
    have hlim : Tendsto (fun n : ℕ ↦ 4 * (B n / (n : ℝ)) + (9 : ℝ) / n) atTop (𝓝 0) := by
      simpa using (hB_div_n.const_mul 4).add
        ((tendsto_const_nhds (x := (9 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
    refine squeeze_zero_norm' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩) hlim
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), div_le_iff₀ hn_pos]
    have h9 : (4 * (B n / (n : ℝ)) + (9 : ℝ) / n) * (n : ℝ) = 4 * B n + 9 := by
      field_simp [hn_pos.ne']
    linarith [hc_le n]
  have hev_le : ∀ᶠ n : ℕ in atTop, 2 * c n + 1 ≤ n := by
    filter_upwards [hc_div_n.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      eventually_ge_atTop 1] with n hn_lt hn1
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hR : 2 * (c n : ℝ) + 1 < (1 / 2 : ℝ) * (n : ℝ) := by
      rwa [div_lt_iff₀ hn_pos] at hn_lt
    exact_mod_cast (by push_cast; linarith : ((2 * c n + 1 : ℕ) : ℝ) ≤ (n : ℝ))
  have hev_lt : ∀ᶠ n : ℕ in atTop, B n < (1 / 2 : ℝ) * (c n : ℝ) :=
    Eventually.of_forall fun n ↦ by linarith [hc_ge n]
  have hev_ftl : ∀ᶠ n : ℕ in atTop,
      coverMinimaxRegret n < binaryPredRegret (binaryFTL n) (fmgBinarySeq n (c n)) := by
    filter_upwards [hev_le, eventually_ge_atTop 1] with n hn_le hn1
    have hcov : coverMinimaxRegret n ≤ B n + 1 / 4 := by
      linarith [(abs_sub_le_iff.mp (abs_coverMinimaxRegret_sub_sqrt_le n)).1]
    have hftl : binaryPredRegret (binaryFTL n) (fmgBinarySeq n (c n)) =
        (1 / 2 : ℝ) * ((c n + 1 : ℕ) : ℝ) := by
      rw [binaryPredRegret_binaryFTL_eq_half_leadChanges hn1, binaryLeadChanges_fmgBinarySeq,
        Nat.min_eq_left (Nat.sub_le n 1), Nat.min_eq_right (by omega),
        show 2 * c n / 2 + 1 = c n + 1 by omega]
    rw [hftl]; push_cast; linarith [hc_ge n]
  have hsub_ratio : Tendsto (fun n : ℕ ↦ ((n - 2 * c n : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
    have hcd : Tendsto (fun n : ℕ ↦ (c n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
      have hlim : Tendsto (fun n : ℕ ↦ 2 * (B n / (n : ℝ)) + (4 : ℝ) / n) atTop (𝓝 0) := by
        simpa using (hB_div_n.const_mul 2).add
          ((tendsto_const_nhds (x := (4 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
      refine squeeze_zero_norm' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩) hlim
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), div_le_iff₀ hn_pos]
      have h4 : (2 * (B n / (n : ℝ)) + (4 : ℝ) / n) * (n : ℝ) = 2 * B n + 4 := by
        field_simp [hn_pos.ne']
      linarith [hc_le n]
    refine (by simpa using tendsto_const_nhds.sub (hcd.const_mul 2) :
      Tendsto (fun n : ℕ ↦ (1 : ℝ) - 2 * ((c n : ℝ) / (n : ℝ))) atTop (𝓝 1)).congr' ?_
    filter_upwards [hev_le, eventually_ge_atTop 1] with n hn_le hn1
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    rw [Nat.cast_sub (by omega : 2 * c n ≤ n), Nat.cast_mul, Nat.cast_ofNat]
    field_simp [hn_pos.ne']
  have hsqrt_ratio : Tendsto (fun n : ℕ ↦
      Real.sqrt (((n - 2 * c n : ℕ) : ℝ) / (2 * Real.pi)) / B n) atTop (𝓝 1) := by
    have hsqrt1 := (Real.continuous_sqrt.continuousAt.tendsto.comp hsub_ratio).congr fun _ ↦ rfl
    simp only [Real.sqrt_one] at hsqrt1
    refine hsqrt1.congr' (eventually_atTop.mpr ⟨1, fun n hn1 ↦ ?_⟩)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    dsimp only [Function.comp_apply, B]
    rw [Real.sqrt_div (Nat.cast_nonneg _), Real.sqrt_div (Nat.cast_nonneg _),
      Real.sqrt_div hn_pos.le]
    field_simp [(Real.sqrt_pos.mpr h2pi).ne', (Real.sqrt_pos.mpr hn_pos).ne']
  have hm_top : Tendsto (fun n : ℕ ↦ n - 2 * c n) atTop atTop := by
    rw [tendsto_atTop_atTop]; intro N
    have hgt := hsub_ratio.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
    obtain ⟨M, hM⟩ := eventually_atTop.mp (hgt.and (eventually_ge_atTop (2 * N + 1)))
    refine ⟨M, fun n hn ↦ ?_⟩
    obtain ⟨h1, h2⟩ := hM n hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hR : (1 / 2 : ℝ) * (n : ℝ) < ((n - 2 * c n : ℕ) : ℝ) := by
      rwa [lt_div_iff₀ hn_pos] at h1
    have hN : (N : ℝ) < ((n - 2 * c n : ℕ) : ℝ) := by
      have : (2 * N + 1 : ℝ) ≤ n := by exact_mod_cast h2
      linarith
    exact_mod_cast hN.le
  have hprod := (tendsto_coverMinimaxRegret_div_sqrt.comp hm_top).mul hsqrt_ratio
  rw [one_mul] at hprod
  refine ⟨hev_le.and (hev_lt.and hev_ftl), hprod.congr' ?_⟩
  filter_upwards [hev_le, eventually_ge_atTop 1] with n hn_le hn1
  have hm_pos : 0 < n - 2 * c n := by omega
  have hsq_pos : 0 < Real.sqrt (((n - 2 * c n : ℕ) : ℝ) / (2 * Real.pi)) := by positivity
  simp only [Function.comp_apply]; dsimp only [B]
  field_simp [hsq_pos.ne', (show 0 < Real.sqrt ((n : ℝ) / (2 * Real.pi)) by positivity).ne']

private lemma tendsto_lhs_counterexample :
    Tendsto (fun n : ℕ ↦
      ((1.58 : ℝ) * coverMinimaxRegret n + 1) / Real.sqrt ((n : ℝ) / (2 * Real.pi)))
      atTop (𝓝 1.58) := by
  have h1 := ((tendsto_const_nhds (x := (1.58 : ℝ))).mul
    tendsto_coverMinimaxRegret_div_sqrt).add
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_sqrt_div_two_pi)
  rw [mul_one, add_zero] at h1
  refine h1.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hB_pos : 0 < Real.sqrt ((n : ℝ) / (2 * Real.pi)) := by positivity
  field_simp [hB_pos.ne']

/-- **Pointwise counterexample to the literal display of the binary-prediction corollary**:
without taking the expectation $\mathbb{E}_\theta$, the bound fails pointwise over $u \in [0, 1]$
(at $u = 1$, even with the full constant $e / (e - 1)$ and a fortiori with $1.58$). -/
theorem exists_counterexample_cor3_pointwise :
    ∃ (n : ℕ) (y : Fin n → Bool) (u : ℝ), u ∈ Set.Icc (0 : ℝ) 1 ∧
      (1.58 : ℝ) *
        min (binaryPredRegret (binaryFTL n) y) (binaryPredRegret (coverBinaryPredictor n) y) +
        1 <
        binaryPredRegret
          (smartBinaryPredictor n (skiRentalThreshold (Real.sqrt ((n : ℝ) / (2 * Real.pi))) u))
          y := by
  let c : ℕ → ℕ := fun n ↦ 2 * Nat.ceil (Real.sqrt ((n : ℝ) / (2 * Real.pi))) + 2
  set B : ℕ → ℝ := fun n ↦ Real.sqrt ((n : ℝ) / (2 * Real.pi))
  obtain ⟨hev, hlim_suf⟩ := eventually_fmg_counterexample_setup
  have hlim_rhs : Tendsto (fun n : ℕ ↦
      (B n + coverMinimaxRegret (n - 2 * c n)) / B n) atTop (𝓝 2) := by
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).add hlim_suf
    rw [show (1 : ℝ) + 1 = 2 by norm_num] at h1
    refine h1.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hB_pos : 0 < B n := by positivity
    dsimp only [B, c] at hB_pos ⊢
    field_simp [hB_pos.ne']
  have hpos_ev := (hlim_rhs.sub tendsto_lhs_counterexample).eventually
    (lt_mem_nhds (by norm_num : (0 : ℝ) < 2 - 1.58))
  obtain ⟨n, hn1, ⟨hle, hlt, hftl⟩, hpos⟩ :=
    (eventually_ge_atTop 1 |>.and (hev.and hpos_ev)).exists
  have hB_pos : 0 < B n := by have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1; positivity
  have hnum : (1.58 : ℝ) * coverMinimaxRegret n + 1 < B n + coverMinimaxRegret (n - 2 * c n) :=
    (div_lt_div_iff_of_pos_right hB_pos).mp (sub_pos.mp hpos)
  have hge := binaryPredRegret_smartBinaryPredictor_fmgBinarySeq_ge hle hB_pos.le hlt
  refine ⟨n, fmgBinarySeq n (c n), 1, ⟨zero_le_one, le_rfl⟩, ?_⟩
  rw [binaryPredRegret_coverBinaryPredictor, min_eq_right hftl.le, skiRentalThreshold_one]
  exact hnum.trans_le hge

/-- **Expectation counterexample to the literal display of the binary-prediction corollary**:
because $1.58 < e / (e - 1)$, even after taking the expectation over
$U \sim \mathrm{Uniform}[0, 1]$, the $1.58$-rounded inequality fails for sufficiently large $n$.
-/
theorem exists_counterexample_cor3_expected :
    ∃ (n : ℕ) (y : Fin n → Bool),
      (1.58 : ℝ) *
        min (binaryPredRegret (binaryFTL n) y) (binaryPredRegret (coverBinaryPredictor n) y) +
        1 <
        ∫ u in (0 : ℝ)..1,
          binaryPredRegret
            (smartBinaryPredictor n
              (skiRentalThreshold (Real.sqrt ((n : ℝ) / (2 * Real.pi))) u))
            y := by
  let c : ℕ → ℕ := fun n ↦ 2 * Nat.ceil (Real.sqrt ((n : ℝ) / (2 * Real.pi))) + 2
  set B : ℕ → ℝ := fun n ↦ Real.sqrt ((n : ℝ) / (2 * Real.pi))
  obtain ⟨hev, hlim_suf⟩ := eventually_fmg_counterexample_setup
  have he_lt : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have he_pos : 0 < Real.exp 1 - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr zero_lt_one)
  have hgap : (1.58 : ℝ) < Real.exp 1 / (Real.exp 1 - 1) := by rw [lt_div_iff₀ he_pos]; linarith
  have hlim_rhs : Tendsto (fun n : ℕ ↦
      (B n / (Real.exp 1 - 1) + coverMinimaxRegret (n - 2 * c n)) / B n) atTop
      (𝓝 (Real.exp 1 / (Real.exp 1 - 1))) := by
    have h1 := tendsto_const_nhds (x := 1 / (Real.exp 1 - 1)) |>.add hlim_suf
    rw [show 1 / (Real.exp 1 - 1) + 1 = Real.exp 1 / (Real.exp 1 - 1) by
      field_simp [he_pos.ne']; ring] at h1
    refine h1.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hB_pos : 0 < B n := by positivity
    dsimp only [B, c] at hB_pos ⊢
    field_simp [hB_pos.ne', he_pos.ne']
  have hpos_ev := (hlim_rhs.sub tendsto_lhs_counterexample).eventually
    (lt_mem_nhds (sub_pos.mpr hgap))
  obtain ⟨n, hn1, ⟨hle, hlt, hftl⟩, hpos⟩ :=
    (eventually_ge_atTop 1 |>.and (hev.and hpos_ev)).exists
  have hB_pos : 0 < B n := by have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1; positivity
  have hnum : (1.58 : ℝ) * coverMinimaxRegret n + 1 <
      B n / (Real.exp 1 - 1) + coverMinimaxRegret (n - 2 * c n) :=
    (div_lt_div_iff_of_pos_right hB_pos).mp (sub_pos.mp hpos)
  have hint_th : IntervalIntegrable (fun u ↦ skiRentalThreshold (B n) u) volume 0 1 := by
    have heq : (fun u ↦ skiRentalThreshold (B n) u) =
        fun u ↦ B n * Real.log (1 + (Real.exp 1 - 1) * u) :=
      funext fun u ↦ skiRentalThreshold_def (B n) u
    rw [heq]
    have hcont : ContinuousOn (fun u ↦ B n * Real.log (1 + (Real.exp 1 - 1) * u))
        (Set.Icc 0 1) :=
      continuousOn_const.mul (ContinuousOn.log
        (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
        fun u hu ↦ by have : 0 ≤ u := hu.1; nlinarith [Real.exp_one_gt_two])
    exact hcont.intervalIntegrable_of_Icc zero_le_one
  have hint_reg := intervalIntegrable_binaryPredRegret_smartBinaryPredictor n (B n)
    (fmgBinarySeq n (c n))
  have hpt : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      skiRentalThreshold (B n) u + coverMinimaxRegret (n - 2 * c n) ≤
        binaryPredRegret (smartBinaryPredictor n (skiRentalThreshold (B n) u))
          (fmgBinarySeq n (c n)) := fun u hu ↦
    binaryPredRegret_smartBinaryPredictor_fmgBinarySeq_ge hle
      (skiRentalThreshold_nonneg hB_pos.le hu.1)
      ((skiRentalThreshold_le hB_pos.le hu.1 hu.2).trans_lt hlt)
  have hmono := intervalIntegral.integral_mono_on zero_le_one
    (hint_th.add intervalIntegrable_const) hint_reg hpt
  have hval_rhs : ∫ u in (0 : ℝ)..1,
      (skiRentalThreshold (B n) u + coverMinimaxRegret (n - 2 * c n)) =
      B n / (Real.exp 1 - 1) + coverMinimaxRegret (n - 2 * c n) := by
    rw [intervalIntegral.integral_add hint_th intervalIntegrable_const,
      integral_skiRentalThreshold (B n), intervalIntegral.integral_const, sub_zero, one_smul]
  refine ⟨n, fmgBinarySeq n (c n), ?_⟩
  rw [binaryPredRegret_coverBinaryPredictor, min_eq_right hftl.le]
  linarith [hnum, hmono, hval_rhs]

end RandomizedBinaryPrediction

end Papers.arxiv_2402_17720
