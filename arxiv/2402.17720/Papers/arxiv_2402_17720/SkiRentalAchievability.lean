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

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2402_17720.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import all Papers.arxiv_2402_17720.Defs

/-!
# General SMART Policy, Ski-Rental Reduction, and Yao Minimax Optimality

This module formalizes the general SMART meta-algorithm (`smartPolicy`), its causality,
prefix/suffix regret split, deterministic $2$-approximation bound, randomized $e/(e - 1)$
threshold bound, deterministic convex-mixture realization on the probability simplex, and Yao's
minimax lower bound for continuous ski-rental from Siddhartha Banerjee, Alankrita Bhatt, and
Christina Lee Yu, *The SMART approach to instance-optimal online learning* (`arXiv:2402.17720v1`),
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2402_17720.smartSwitchTime`, `Papers.arxiv_2402_17720.suffixLosses`,
  `Papers.arxiv_2402_17720.takeLosses`, `Papers.arxiv_2402_17720.smartPolicy`,
  `Papers.arxiv_2402_17720.isCausalSchedule_smartPolicy`,
  `Papers.arxiv_2402_17720.resetSingleHorizonPolicy`: SMART switching rule, policy, causality,
  and zero-padded single-horizon adapter.
- `Papers.arxiv_2402_17720.onlineRegret_smartPolicy_le_split`,
  `Papers.arxiv_2402_17720.onlineRegret_smartPolicy_le_threshold_add_step`,
  `Papers.arxiv_2402_17720.onlineRegret_smartPolicy_le_threshold_add_one`,
  `Papers.arxiv_2402_17720.onlineRegret_smartPolicy_of_le_threshold`: prefix/suffix regret
  split and threshold inequalities.
- `Papers.arxiv_2402_17720.onlineRegret_smartPolicy_det_le`: deterministic $2$-competitive
  regret guarantee.
- `Papers.arxiv_2402_17720.skiRentalThreshold`,
  `Papers.arxiv_2402_17720.integral_skiRentalThreshold`,
  `Papers.arxiv_2402_17720.integral_skiRental_bound_general`,
  `Papers.arxiv_2402_17720.integral_skiRental_bound`,
  `Papers.arxiv_2402_17720.expected_onlineRegret_smartPolicy_rand_le`,
  `Papers.arxiv_2402_17720.mixedSmartSimplexPolicy`: randomized threshold regret guarantee and
  monotone simplex-mixture realization.
- `Papers.arxiv_2402_17720.skiRentalCost`,
  `Papers.arxiv_2402_17720.skiRental_competitive_ratio_ge_exp_div`: Yao minimax lower bound
  $\gamma \ge e / (e - 1)$ for continuous ski-rental.

## Source correspondence

Corresponds to `arXiv:2402.17720v1`:
- `introduction_arxiv.tex`:
  - Abbreviated main theorem:
    `Papers.arxiv_2402_17720.expected_onlineRegret_smartPolicy_rand_le`.
- `twoapprox_arxiv.tex`:
  - `\label{alg:bob}`: `Papers.arxiv_2402_17720.smartSwitchTime`,
    `Papers.arxiv_2402_17720.smartPolicy`,
    `Papers.arxiv_2402_17720.isCausalSchedule_smartPolicy`.
  - `\label{lemma:regret_skirental}`:
    `Papers.arxiv_2402_17720.onlineRegret_smartPolicy_le_split`,
    `Papers.arxiv_2402_17720.onlineRegret_smartPolicy_le_threshold_add_one`,
    `Papers.arxiv_2402_17720.onlineRegret_smartPolicy_le_threshold_add_step`,
    `Papers.arxiv_2402_17720.onlineRegret_smartPolicy_of_le_threshold`.
  - `\label{thm:2ApproxRegret}`: `Papers.arxiv_2402_17720.onlineRegret_smartPolicy_det_le`.
  - `\label{thm:SkiRentalRegret}`: `Papers.arxiv_2402_17720.skiRentalThreshold`,
    `Papers.arxiv_2402_17720.integral_skiRental_bound`,
    `Papers.arxiv_2402_17720.expected_onlineRegret_smartPolicy_rand_le`,
    `Papers.arxiv_2402_17720.mixedSmartSimplexPolicy`,
    `Papers.arxiv_2402_17720.monotone_smartSwitchWeight`,
    `Papers.arxiv_2402_17720.onlineRegret_mixedSmartSimplexPolicy_le`.
  - `\label{rem:SkiRentalLB}`: `Papers.arxiv_2402_17720.skiRentalCost`,
    `Papers.arxiv_2402_17720.skiRental_competitive_ratio_ge_exp_div`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_17720

open scoped BigOperators
open Convexity Finset MeasureTheory ProbabilityTheory

/-! ### Prefix/Suffix Slices, SMART Switching Time, and Policy -/

section SmartPolicyDefs

variable {A : Type*}

/-- Suffix slice $\ell_{k+1}^n$ starting after $k$ rounds. -/
def suffixLosses {n : ℕ} (ℓ : Fin n → A → ℝ) (k : ℕ) : Fin (n - k) → A → ℝ :=
  fun s ↦ ℓ ⟨k + s.1, by omega⟩

lemma suffixLosses_def {n : ℕ} (ℓ : Fin n → A → ℝ) (k : ℕ) :
    suffixLosses ℓ k = fun s ↦ ℓ ⟨k + s.1, by omega⟩ := by rfl

@[simp]
lemma suffixLosses_apply {n : ℕ} (ℓ : Fin n → A → ℝ) (k : ℕ) (s : Fin (n - k)) :
    suffixLosses ℓ k s = ℓ ⟨k + s.1, by omega⟩ := by rfl

lemma suffixLosses_mem {n : ℕ} {L : Set (A → ℝ)} {ℓ : Fin n → A → ℝ} (hℓ : ∀ i, ℓ i ∈ L)
    (k : ℕ) (s : Fin (n - k)) : suffixLosses ℓ k s ∈ L :=
  hℓ _

/-- Prefix slice $\ell^k$ of length $k \le n$. -/
def takeLosses {n : ℕ} (ℓ : Fin n → A → ℝ) (k : ℕ) (hk : k ≤ n) : Fin k → A → ℝ :=
  fun i ↦ ℓ ⟨i.1, i.2.trans_le hk⟩

lemma takeLosses_def {n : ℕ} (ℓ : Fin n → A → ℝ) (k : ℕ) (hk : k ≤ n) :
    takeLosses ℓ k hk = fun i ↦ ℓ ⟨i.1, i.2.trans_le hk⟩ := by rfl

@[simp]
lemma takeLosses_apply {n : ℕ} (ℓ : Fin n → A → ℝ) (k : ℕ) (hk : k ≤ n) (i : Fin k) :
    takeLosses ℓ k hk i = ℓ ⟨i.1, i.2.trans_le hk⟩ := by rfl

lemma takeLosses_mem {n : ℕ} {L : Set (A → ℝ)} {ℓ : Fin n → A → ℝ} (hℓ : ∀ i, ℓ i ∈ L)
    {k : ℕ} (hk : k ≤ n) (i : Fin k) : takeLosses ℓ k hk i ∈ L :=
  hℓ _

/-- Last round $t_{\mathrm{sw}} = \min \{1 \le t \le n - 1 : \Sigma^{\mathrm{FTL}}_t > \theta\}$
(or $n$ if never exceeded) up to which SMART follows `leader` before switching to `wcAlg`. -/
noncomputable def smartSwitchTime {n : ℕ} (leader : ℕ → (Fin n → A → ℝ) → A)
    (θ : ℝ) (ℓ : Fin n → A → ℝ) : ℕ := by
  classical
  exact if h : ∃ t ∈ Finset.Ico 1 n, θ < ftlTrace leader ℓ t then
    Finset.min' ((Finset.Ico 1 n).filter (fun t ↦ θ < ftlTrace leader ℓ t))
      (let ⟨t, ht1, ht2⟩ := h; ⟨t, Finset.mem_filter.mpr ⟨ht1, ht2⟩⟩)
  else n

lemma smartSwitchTime_le {n : ℕ} (leader : ℕ → (Fin n → A → ℝ) → A)
    (θ : ℝ) (ℓ : Fin n → A → ℝ) : smartSwitchTime leader θ ℓ ≤ n := by
  classical
  rw [smartSwitchTime]; split_ifs with h
  · exact (Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.min'_mem _ _)).1).2.le
  · exact le_rfl

lemma one_le_smartSwitchTime {n : ℕ} (hn : 1 ≤ n) (leader : ℕ → (Fin n → A → ℝ) → A)
    (θ : ℝ) (ℓ : Fin n → A → ℝ) : 1 ≤ smartSwitchTime leader θ ℓ := by
  classical
  rw [smartSwitchTime]; split_ifs with h
  · exact (Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.min'_mem _ _)).1).1
  · exact hn

lemma smartSwitchTime_lt_n_spec {n : ℕ} {leader : ℕ → (Fin n → A → ℝ) → A}
    {θ : ℝ} {ℓ : Fin n → A → ℝ} (hlt : smartSwitchTime leader θ ℓ < n) :
    1 ≤ smartSwitchTime leader θ ℓ ∧
      θ < ftlTrace leader ℓ (smartSwitchTime leader θ ℓ) ∧
      ∀ r ∈ Finset.Ico 1 (smartSwitchTime leader θ ℓ), ftlTrace leader ℓ r ≤ θ := by
  classical
  have h : ∃ t ∈ Finset.Ico 1 n, θ < ftlTrace leader ℓ t := by
    by_contra hno
    rw [smartSwitchTime, dite_eq_right_of_eq_false (eq_false hno)] at hlt; exact hlt.false
  set S := (Finset.Ico 1 n).filter (fun t ↦ θ < ftlTrace leader ℓ t)
  have hne : S.Nonempty := let ⟨t, ht1, ht2⟩ := h; ⟨t, Finset.mem_filter.mpr ⟨ht1, ht2⟩⟩
  have hsw : smartSwitchTime leader θ ℓ = S.min' hne := by
    rw [smartSwitchTime, dite_eq_left_of_eq_true (eq_true h)]
  have hmem := Finset.mem_filter.mp (hsw ▸ Finset.min'_mem S hne)
  refine ⟨(Finset.mem_Ico.mp hmem.1).1, hmem.2, fun r hr ↦ ?_⟩
  rw [Finset.mem_Ico] at hr; by_contra! hgt
  have hle : smartSwitchTime leader θ ℓ ≤ r := by
    rw [hsw]
    exact Finset.min'_le S r
      (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hr.1, hr.2.trans hlt⟩, hgt⟩)
  exact (hle.trans_lt hr.2).false

/-- For $\theta \ge 0$ and any admissible loss sequence, round $t$ precedes the SMART switching
time if and only if $t < n$ and $\Sigma^{\mathrm{FTL}}_t \le \theta$. -/
theorem lt_smartSwitchTime_iff {n : ℕ} {L : Set (A → ℝ)}
    {leader : ℕ → (Fin n → A → ℝ) → A} (hL : IsLeaderRule L leader)
    {θ : ℝ} (hθ : 0 ≤ θ) {ℓ : Fin n → A → ℝ} (hℓ : ∀ i, ℓ i ∈ L) (t : ℕ) :
    t < smartSwitchTime leader θ ℓ ↔ t < n ∧ ftlTrace leader ℓ t ≤ θ := by
  classical
  constructor
  · intro ht
    have htn : t < n := ht.trans_le (smartSwitchTime_le leader θ ℓ)
    refine ⟨htn, ?_⟩
    rcases eq_or_ne t 0 with rfl | ht0
    · simpa using hθ
    · have ht1 : 1 ≤ t := Nat.one_le_iff_ne_zero.mpr ht0
      rw [smartSwitchTime] at ht
      split_ifs at ht with h
      · by_contra! hgt
        have hle := Finset.min'_le ((Finset.Ico 1 n).filter (fun s ↦ θ < ftlTrace leader ℓ s))
          t (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨ht1, htn⟩, hgt⟩)
        exact (hle.trans_lt ht).false
      · push Not at h; exact h t (Finset.mem_Ico.mpr ⟨ht1, htn⟩)
  · rintro ⟨htn, hle⟩; by_contra! hsw
    have hgt := (smartSwitchTime_lt_n_spec (hsw.trans_lt htn)).2.1
    linarith [ftlTrace_mono hL hℓ hsw]

lemma smartSwitchTime_eq_n_of_le {n : ℕ} {L : Set (A → ℝ)}
    {leader : ℕ → (Fin n → A → ℝ) → A} (hL : IsLeaderRule L leader)
    {θ : ℝ} {ℓ : Fin n → A → ℝ} (hℓ : ∀ i, ℓ i ∈ L)
    (hle : onlineRegret (ftlFromLeader leader) ℓ ≤ θ) :
    smartSwitchTime leader θ ℓ = n := by
  classical
  rw [smartSwitchTime]
  refine dite_eq_right_of_eq_false (eq_false ?_)
  rintro ⟨t, _, ht⟩
  linarith [ftlTrace_le_onlineRegret hL hℓ t]

lemma smartSwitchTime_mono {n : ℕ} (leader : ℕ → (Fin n → A → ℝ) → A)
    (ℓ : Fin n → A → ℝ) : Monotone (fun θ ↦ smartSwitchTime leader θ ℓ) := by
  classical
  intro θ₁ θ₂ hθ
  dsimp only
  set S₁ := (Finset.Ico 1 n).filter (fun t ↦ θ₁ < ftlTrace leader ℓ t)
  set S₂ := (Finset.Ico 1 n).filter (fun t ↦ θ₂ < ftlTrace leader ℓ t)
  by_cases h2 : ∃ t ∈ Finset.Ico 1 n, θ₂ < ftlTrace leader ℓ t
  · obtain ⟨t, ht1, ht2⟩ := h2
    have h1 : ∃ s ∈ Finset.Ico 1 n, θ₁ < ftlTrace leader ℓ s := ⟨t, ht1, lt_of_le_of_lt hθ ht2⟩
    rw [smartSwitchTime, dite_eq_left_of_eq_true (eq_true h1),
      smartSwitchTime, dite_eq_left_of_eq_true (eq_true ⟨t, ht1, ht2⟩)]
    refine Finset.le_min' S₂ _ _ fun s hs ↦ ?_
    have hs' := Finset.mem_filter.mp hs
    exact Finset.min'_le S₁ s (Finset.mem_filter.mpr ⟨hs'.1, lt_of_le_of_lt hθ hs'.2⟩)
  · conv_rhs => rw [smartSwitchTime, dite_eq_right_of_eq_false (eq_false h2)]
    exact smartSwitchTime_le leader θ₁ ℓ

private lemma smartSwitchTime_congr_of_lt {n : ℕ} {L : Set (A → ℝ)}
    {leader : ℕ → (Fin n → A → ℝ) → A} (hL : IsLeaderRule L leader)
    (θ : ℝ) {ℓ₁ ℓ₂ : Fin n → A → ℝ} {t : ℕ}
    (h : ∀ i : Fin n, i.1 < t → ℓ₁ i = ℓ₂ i) (ht : t < smartSwitchTime leader θ ℓ₁) :
    t < smartSwitchTime leader θ ℓ₂ := by
  classical
  have htn : t < n := ht.trans_le (smartSwitchTime_le leader θ ℓ₁)
  by_contra! hsw2
  have hlt2 : smartSwitchTime leader θ ℓ₂ < n := hsw2.trans_lt htn
  obtain ⟨hk1, hkgt, _⟩ := smartSwitchTime_lt_n_spec hlt2
  set k := smartSwitchTime leader θ ℓ₂
  have hkgt1 : θ < ftlTrace leader ℓ₁ k :=
    (ftlTrace_congr hL fun i hi ↦ h i (hi.trans_le hsw2)) ▸ hkgt
  have hk_lt_sw1 : k < smartSwitchTime leader θ ℓ₁ := hsw2.trans_lt ht
  rw [smartSwitchTime] at hk_lt_sw1
  split_ifs at hk_lt_sw1 with h1
  · have hle := Finset.min'_le ((Finset.Ico 1 n).filter (fun s ↦ θ < ftlTrace leader ℓ₁ s))
      k (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hk1, hlt2⟩, hkgt1⟩)
    exact (hle.trans_lt hk_lt_sw1).false
  · exact h1 ⟨k, Finset.mem_Ico.mpr ⟨hk1, hlt2⟩, hkgt1⟩

private lemma smartSwitchTime_congr_eq_of_le {n : ℕ} {L : Set (A → ℝ)}
    {leader : ℕ → (Fin n → A → ℝ) → A} (hL : IsLeaderRule L leader)
    (θ : ℝ) {ℓ₁ ℓ₂ : Fin n → A → ℝ} {t : Fin n}
    (h : ∀ i : Fin n, i.1 < t.1 → ℓ₁ i = ℓ₂ i)
    (hle : smartSwitchTime leader θ ℓ₁ ≤ t.1) :
    smartSwitchTime leader θ ℓ₁ = smartSwitchTime leader θ ℓ₂ := by
  classical
  have hlt1 : smartSwitchTime leader θ ℓ₁ < n := hle.trans_lt t.2
  obtain ⟨hk1, hkgt1, hkpre1⟩ := smartSwitchTime_lt_n_spec hlt1
  set k := smartSwitchTime leader θ ℓ₁
  have hkgt2 : θ < ftlTrace leader ℓ₂ k :=
    (ftlTrace_congr hL fun i hi ↦ h i (hi.trans_le hle)) ▸ hkgt1
  have h2 : ∃ s ∈ Finset.Ico 1 n, θ < ftlTrace leader ℓ₂ s :=
    ⟨k, Finset.mem_Ico.mpr ⟨hk1, hlt1⟩, hkgt2⟩
  rw [smartSwitchTime, dite_eq_left_of_eq_true (eq_true h2)]
  set S2 := (Finset.Ico 1 n).filter (fun s ↦ θ < ftlTrace leader ℓ₂ s)
  have hne2 : S2.Nonempty := ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hk1, hlt1⟩, hkgt2⟩⟩
  refine le_antisymm ?_ (Finset.min'_le S2 k (Finset.mem_filter.mpr
    ⟨Finset.mem_Ico.mpr ⟨hk1, hlt1⟩, hkgt2⟩))
  by_contra! hm
  have hmem := Finset.mem_filter.mp (Finset.min'_mem S2 hne2)
  have htrm : ftlTrace leader ℓ₁ (S2.min' hne2) = ftlTrace leader ℓ₂ (S2.min' hne2) :=
    ftlTrace_congr hL fun i hi ↦ h i (hi.trans (hm.trans_le hle))
  have hle_m := hkpre1 (S2.min' hne2) (Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hmem.1).1, hm⟩)
  linarith [hmem.2]

/-- SMART meta-algorithm: follows `leader` while $t < t_{\mathrm{sw}}$, then resets losses and
runs `wcAlg` on the remaining $n - t_{\mathrm{sw}}$ rounds. -/
noncomputable def smartPolicy {n : ℕ} (leader : ℕ → (Fin n → A → ℝ) → A)
    (wcAlg : ∀ m : ℕ, Fin m → (Fin m → A → ℝ) → A) (θ : ℝ) :
    Fin n → (Fin n → A → ℝ) → A :=
  fun i ℓ ↦
    let k := smartSwitchTime leader θ ℓ
    if h : i.1 < k then leader i.1 ℓ
    else wcAlg (n - k) ⟨i.1 - k, Nat.sub_lt_sub_right (not_lt.mp h) i.2⟩ (suffixLosses ℓ k)

lemma smartPolicy_def {n : ℕ} (leader : ℕ → (Fin n → A → ℝ) → A)
    (wcAlg : ∀ m : ℕ, Fin m → (Fin m → A → ℝ) → A) (θ : ℝ) (i : Fin n) (ℓ : Fin n → A → ℝ) :
    smartPolicy leader wcAlg θ i ℓ =
      (let k := smartSwitchTime leader θ ℓ
       if h : i.1 < k then leader i.1 ℓ
       else wcAlg (n - k) ⟨i.1 - k, Nat.sub_lt_sub_right (not_lt.mp h) i.2⟩
         (suffixLosses ℓ k)) := by rfl

lemma smartPolicy_apply_of_lt {n : ℕ} (leader : ℕ → (Fin n → A → ℝ) → A)
    (wcAlg : ∀ m : ℕ, Fin m → (Fin m → A → ℝ) → A) (θ : ℝ) {i : Fin n} {ℓ : Fin n → A → ℝ}
    (hi : i.1 < smartSwitchTime leader θ ℓ) :
    smartPolicy leader wcAlg θ i ℓ = leader i.1 ℓ := by
  rw [smartPolicy_def]; exact dite_eq_left_of_eq_true (eq_true hi)

lemma smartPolicy_apply_of_le {n : ℕ} (leader : ℕ → (Fin n → A → ℝ) → A)
    (wcAlg : ∀ m : ℕ, Fin m → (Fin m → A → ℝ) → A) (θ : ℝ) {i : Fin n} {ℓ : Fin n → A → ℝ}
    (hi : smartSwitchTime leader θ ℓ ≤ i.1) :
    smartPolicy leader wcAlg θ i ℓ =
      wcAlg (n - smartSwitchTime leader θ ℓ)
        ⟨i.1 - smartSwitchTime leader θ ℓ, Nat.sub_lt_sub_right hi i.2⟩
        (suffixLosses ℓ (smartSwitchTime leader θ ℓ)) := by
  rw [smartPolicy_def]; exact dite_eq_right_of_eq_false (eq_false (not_lt.mpr hi))

/-- Whenever `leader` is a causal leader rule and every horizon component of `wcAlg` is a causal
schedule, `smartPolicy` is a causal schedule. -/
theorem isCausalSchedule_smartPolicy {n : ℕ} {L : Set (A → ℝ)}
    {leader : ℕ → (Fin n → A → ℝ) → A} (hL : IsLeaderRule L leader)
    {wcAlg : ∀ m : ℕ, Fin m → (Fin m → A → ℝ) → A}
    (hwc : ∀ m, IsCausalSchedule (wcAlg m)) (θ : ℝ) :
    IsCausalSchedule (smartPolicy leader wcAlg θ) := by
  rw [isCausalSchedule_iff]
  intro i ℓ₁ ℓ₂ h
  rcases lt_or_ge i.1 (smartSwitchTime leader θ ℓ₁) with hlt1 | hle1
  · have hlt2 := smartSwitchTime_congr_of_lt hL θ h hlt1
    rw [smartPolicy_apply_of_lt leader wcAlg θ hlt1,
      smartPolicy_apply_of_lt leader wcAlg θ hlt2]
    have hL' := hL; rw [isLeaderRule_def] at hL'
    exact hL'.1 i.1 ℓ₁ ℓ₂ fun j hj ↦ h j hj
  · have hsw_eq : smartSwitchTime leader θ ℓ₁ = smartSwitchTime leader θ ℓ₂ :=
      smartSwitchTime_congr_eq_of_le hL θ h hle1
    have hle2 : smartSwitchTime leader θ ℓ₂ ≤ i.1 := hsw_eq ▸ hle1
    rw [smartPolicy_apply_of_le leader wcAlg θ hle1,
      smartPolicy_apply_of_le leader wcAlg θ hle2]
    set k := smartSwitchTime leader θ ℓ₁
    have hsub : ∀ s : Fin (n - k), s < ⟨i.1 - k, Nat.sub_lt_sub_right hle1 i.2⟩ →
        suffixLosses ℓ₁ k s = suffixLosses ℓ₂ k s := fun s hs ↦ by
      simp only [suffixLosses_apply]
      exact h ⟨k + s.1, by omega⟩ (by change s.1 < i.1 - k at hs; change k + s.1 < i.1; omega)
    have hwc_eq := (isCausalSchedule_iff.mp (hwc (n - k)))
      ⟨i.1 - k, Nat.sub_lt_sub_right hle1 i.2⟩ (suffixLosses ℓ₁ k) (suffixLosses ℓ₂ k) hsub
    have hfn : ∀ m₁ m₂ (hm : m₁ = m₂) (j₁ : Fin m₁) (j₂ : Fin m₂) (hj : j₁.1 = j₂.1)
        (u₁ : Fin m₁ → A → ℝ) (u₂ : Fin m₂ → A → ℝ)
        (hu : ∀ s : Fin m₁, u₁ s = u₂ ⟨s.1, hm ▸ s.2⟩),
        wcAlg m₁ j₁ u₁ = wcAlg m₂ j₂ u₂ := by
      rintro m₁ _ rfl j₁ j₂ hj u₁ u₂ hu; rw [Fin.ext hj, funext hu]
    rw [hwc_eq]
    refine hfn (n - k) (n - smartSwitchTime leader θ ℓ₂) (by rw [hsw_eq]) _ _ ?_
      (suffixLosses ℓ₂ k) (suffixLosses ℓ₂ (smartSwitchTime leader θ ℓ₂))
      fun s ↦ by simp only [suffixLosses_apply, hsw_eq]
    change i.1 - k = i.1 - smartSwitchTime leader θ ℓ₂; rw [hsw_eq]

/-- Zero-padded loss sequence extending `u : Fin m → A → ℝ` (for $m \le n$) to horizon $n$. -/
def zeroPadLosses {n m : ℕ} (u : Fin m → A → ℝ) : Fin n → A → ℝ :=
  fun j ↦ if h : j.1 < m then u ⟨j.1, h⟩ else fun _ ↦ 0

lemma zeroPadLosses_def {n m : ℕ} (u : Fin m → A → ℝ) :
    zeroPadLosses u = fun j : Fin n ↦ if h : j.1 < m then u ⟨j.1, h⟩ else fun _ ↦ 0 := by rfl

lemma zeroPadLosses_apply_lt {n m : ℕ} (u : Fin m → A → ℝ) {j : Fin n} (hj : j.1 < m) :
    zeroPadLosses u j = u ⟨j.1, hj⟩ := by
  rw [zeroPadLosses_def]; exact dite_eq_left_of_eq_true (eq_true hj)

lemma zeroPadLosses_apply_ge {n m : ℕ} (u : Fin m → A → ℝ) {j : Fin n} (hj : m ≤ j.1) :
    zeroPadLosses u j = fun _ ↦ 0 := by
  rw [zeroPadLosses_def]; exact dite_eq_right_of_eq_false (eq_false (not_lt.mpr hj))

lemma zeroPadLosses_mem {n m : ℕ} {L : Set (A → ℝ)} (h0 : (fun _ : A ↦ (0 : ℝ)) ∈ L)
    {u : Fin m → A → ℝ} (hu : ∀ i, u i ∈ L) (j : Fin n) :
    zeroPadLosses (n := n) u j ∈ L := by
  rcases lt_or_ge j.1 m with hj | hj
  · rw [zeroPadLosses_apply_lt u hj]; exact hu _
  · rw [zeroPadLosses_apply_ge u hj]; exact h0

/-- Adapts a fixed-horizon policy `wc` over horizon $n$ to any shorter horizon $m \le n$ by
padding losses with zero functions. -/
def resetSingleHorizonPolicy {n : ℕ} (wc : Fin n → (Fin n → A → ℝ) → A) (a₀ : A) :
    ∀ m : ℕ, Fin m → (Fin m → A → ℝ) → A :=
  fun m i u ↦ if hm : m ≤ n then wc ⟨i.1, i.2.trans_le hm⟩ (zeroPadLosses u) else a₀

lemma resetSingleHorizonPolicy_def {n : ℕ} (wc : Fin n → (Fin n → A → ℝ) → A) (a₀ : A)
    (m : ℕ) (i : Fin m) (u : Fin m → A → ℝ) :
    resetSingleHorizonPolicy wc a₀ m i u =
      if hm : m ≤ n then wc ⟨i.1, i.2.trans_le hm⟩ (zeroPadLosses u) else a₀ := by rfl

/-- Zero-padding preserves causality of a single-horizon policy across all sub-horizons. -/
theorem isCausalSchedule_resetSingleHorizonPolicy {n : ℕ}
    {wc : Fin n → (Fin n → A → ℝ) → A} (hwc : IsCausalSchedule wc) (a₀ : A) (m : ℕ) :
    IsCausalSchedule (resetSingleHorizonPolicy wc a₀ m) := by
  rw [isCausalSchedule_iff]
  intro i u₁ u₂ hu
  rw [resetSingleHorizonPolicy_def, resetSingleHorizonPolicy_def]
  by_cases hm : m ≤ n
  · simp only [dite_eq_left_of_eq_true (eq_true hm)]
    refine (isCausalSchedule_iff.mp hwc) ⟨i.1, i.2.trans_le hm⟩
      (zeroPadLosses u₁) (zeroPadLosses u₂) fun j hj ↦ ?_
    change j.1 < i.1 at hj
    have hjm : j.1 < m := hj.trans i.2
    rw [zeroPadLosses_apply_lt u₁ hjm, zeroPadLosses_apply_lt u₂ hjm]
    exact hu ⟨j.1, hjm⟩ hj
  · simp only [dite_eq_right_of_eq_false (eq_false hm)]

private lemma sum_zeroPad_eq {n m : ℕ} (hm : m ≤ n) (F : Fin n → ℝ)
    (h0 : ∀ j : Fin n, m ≤ j.1 → F j = 0) :
    (∑ j : Fin n, F j) = ∑ i : Fin m, F ⟨i.1, i.2.trans_le hm⟩ := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n ↦ j.1 < m),
    Finset.sum_eq_zero fun j hj ↦ h0 j (not_lt.mp (Finset.mem_filter.mp hj).2), add_zero]
  exact Finset.sum_bij (fun j hj ↦ ⟨j.1, (Finset.mem_filter.mp hj).2⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun i _ ↦ ⟨⟨i.1, i.2.trans_le hm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, rfl⟩)
    (fun _ _ ↦ rfl)

/-- For $m \le n$, `resetSingleHorizonPolicy` incurs the exact same online regret on $u$ as `wc`
incurs on the zero-padded horizon-$n$ loss sequence `zeroPadLosses u`. -/
theorem onlineRegret_resetSingleHorizonPolicy_eq {n : ℕ}
    (wc : Fin n → (Fin n → A → ℝ) → A) (a₀ : A) {m : ℕ} (hm : m ≤ n) (u : Fin m → A → ℝ) :
    onlineRegret (resetSingleHorizonPolicy wc a₀ m) u = onlineRegret wc (zeroPadLosses u) := by
  rw [onlineRegret_def, onlineRegret_def, learnerLoss_def, learnerLoss_def]
  have hprefix : ∀ a : A,
      prefixLoss (zeroPadLosses (n := n) u) n a = prefixLoss u m a := fun a ↦ by
    rw [prefixLoss_self, prefixLoss_self,
      sum_zeroPad_eq hm _ (fun j hj ↦ by rw [zeroPadLosses_apply_ge u hj])]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [zeroPadLosses_apply_lt u (j := ⟨i.1, i.2.trans_le hm⟩) i.2]
  have hopt : optPrefixLoss (zeroPadLosses (n := n) u) n = optPrefixLoss u m := by
    simp only [optPrefixLoss_def, hprefix]
  have hlearn : (∑ j : Fin n, zeroPadLosses u j (wc j (zeroPadLosses u))) =
      ∑ i : Fin m, u i (resetSingleHorizonPolicy wc a₀ m i u) := by
    rw [sum_zeroPad_eq hm _ (fun j hj ↦ by rw [zeroPadLosses_apply_ge u hj])]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [resetSingleHorizonPolicy_def, dite_eq_left_of_eq_true (eq_true hm)]
    rw [zeroPadLosses_apply_lt u (j := ⟨i.1, i.2.trans_le hm⟩) i.2]
  rw [hlearn, hopt]

/-- When $0 \in L$ and `wc` satisfies a horizon-$n$ regret bound `B`, `resetSingleHorizonPolicy`
preserves the bound `B` across all sub-horizons $m \le n$. -/
theorem onlineRegret_resetSingleHorizonPolicy_le {n : ℕ} {L : Set (A → ℝ)}
    (h0 : (fun _ : A ↦ (0 : ℝ)) ∈ L) {wc : Fin n → (Fin n → A → ℝ) → A} (a₀ : A) {B : ℝ}
    (hwc : ∀ ℓ : Fin n → A → ℝ, (∀ j, ℓ j ∈ L) → onlineRegret wc ℓ ≤ B)
    {m : ℕ} (hm : m ≤ n) {u : Fin m → A → ℝ} (hu : ∀ i, u i ∈ L) :
    onlineRegret (resetSingleHorizonPolicy wc a₀ m) u ≤ B := by
  rw [onlineRegret_resetSingleHorizonPolicy_eq wc a₀ hm u]
  exact hwc (zeroPadLosses u) (zeroPadLosses_mem h0 hu)

end SmartPolicyDefs

/-! ### Prefix/Suffix Regret Split and Deterministic 2-Approximation -/

section DeterministicAchievability

variable {A : Type*}

/-- Prefix-restricted leader rule obtained by clamping the prefix horizon to $\min(t, k)$ and
padding entries beyond $k$ with a fixed function $f_0$. -/
def prefixLeader {n : ℕ} (leader : ℕ → (Fin n → A → ℝ) → A) (k : ℕ) (f₀ : A → ℝ) :
    ℕ → (Fin k → A → ℝ) → A :=
  fun t u ↦ leader (min t k) (fun i ↦ if h : i.1 < k then u ⟨i.1, h⟩ else f₀)

lemma prefixLeader_def {n : ℕ} (leader : ℕ → (Fin n → A → ℝ) → A) (k : ℕ) (f₀ : A → ℝ)
    (t : ℕ) (u : Fin k → A → ℝ) :
    prefixLeader leader k f₀ t u =
      leader (min t k) (fun i ↦ if h : i.1 < k then u ⟨i.1, h⟩ else f₀) := by rfl

lemma isLeaderRule_prefixLeader {n : ℕ} {L : Set (A → ℝ)}
    {leader : ℕ → (Fin n → A → ℝ) → A} (hL : IsLeaderRule L leader)
    {k : ℕ} (hk : k ≤ n) {f₀ : A → ℝ} (hf₀ : f₀ ∈ L) :
    IsLeaderRule L (prefixLeader leader k f₀) := by
  rw [isLeaderRule_def] at hL ⊢
  obtain ⟨hL_caus, hL_min⟩ := hL
  refine ⟨fun t u₁ u₂ hu ↦ ?_, fun t u hu a ↦ ?_⟩
  · refine hL_caus (min t k) _ _ fun i hi ↦ ?_
    have hik : i.1 < k := hi.trans_le (Nat.min_le_right t k)
    simp only [dite_eq_left_of_eq_true (eq_true hik)]
    exact hu ⟨i.1, hik⟩ (hi.trans_le (Nat.min_le_left t k))
  · let ℓ_ext : Fin n → A → ℝ := fun i ↦ if h : i.1 < k then u ⟨i.1, h⟩ else f₀
    have hℓ_ext : ∀ i, ℓ_ext i ∈ L := fun i ↦ by
      by_cases h : i.1 < k
      · simp only [ℓ_ext, dite_eq_left_of_eq_true (eq_true h)]; exact hu _
      · simp only [ℓ_ext, dite_eq_right_of_eq_false (eq_false h)]; exact hf₀
    have hpre : ∀ b : A, prefixLoss u t b = prefixLoss ℓ_ext (min t k) b := fun b ↦ by
      simp only [prefixLoss_def]
      refine Finset.sum_bij (fun i _ ↦ ⟨i.1, i.2.trans_le hk⟩)
        (fun i hi ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢;
                        exact lt_min hi i.2)
        (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
        (fun j hj ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and, lt_min_iff] at hj;
                        exact ⟨⟨j.1, hj.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj.1⟩, rfl⟩)
        (fun i _ ↦ by simp only [ℓ_ext, dite_eq_left_of_eq_true (eq_true i.2)])
    rw [prefixLeader_def, hpre, hpre]
    exact hL_min (min t k) ℓ_ext hℓ_ext a

private lemma prefixLoss_takeLosses {n k : ℕ} (hk : k ≤ n) (ℓ : Fin n → A → ℝ)
    {t : ℕ} (ht : t ≤ k) (a : A) :
    prefixLoss (takeLosses ℓ k hk) t a = prefixLoss ℓ t a := by
  simp only [prefixLoss_def]
  exact Finset.sum_bij (fun i _ ↦ ⟨i.1, i.2.trans_le hk⟩)
    (fun i hi ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi)
    (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun j hj ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj;
                    exact ⟨⟨j.1, hj.trans_le ht⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩,
                      rfl⟩)
    (fun _ _ ↦ rfl)

/-- Exact correspondence between the anytime FTL trace $\Sigma^{\mathrm{FTL}}_k$ and the online
regret of `prefixLeader` on the $k$-round prefix `takeLosses ℓ k hk`. -/
theorem ftlTrace_eq_onlineRegret_takeLosses {n : ℕ} {L : Set (A → ℝ)}
    {leader : ℕ → (Fin n → A → ℝ) → A} (hL : IsLeaderRule L leader)
    {ℓ : Fin n → A → ℝ} (hℓ : ∀ i, ℓ i ∈ L) {k : ℕ} (hk : k ≤ n) (f₀ : A → ℝ) :
    ftlTrace leader ℓ k =
      onlineRegret (ftlFromLeader (prefixLeader leader k f₀)) (takeLosses ℓ k hk) := by
  rw [isLeaderRule_def] at hL
  obtain ⟨hL_caus, hL_min⟩ := hL
  have hlead_eq : ∀ t ≤ k, prefixLeader leader k f₀ t (takeLosses ℓ k hk) = leader t ℓ := by
    intro t ht
    rw [prefixLeader_def, Nat.min_eq_left ht]
    refine hL_caus t _ ℓ fun i hi ↦ ?_
    have hik : i.1 < k := hi.trans_le ht
    simp only [dite_eq_left_of_eq_true (eq_true hik), takeLosses_apply]
  have ha_opt : ∀ a : A,
      prefixLoss (takeLosses ℓ k hk) k (leader k ℓ) ≤ prefixLoss (takeLosses ℓ k hk) k a := by
    intro a
    rw [prefixLoss_takeLosses hk ℓ le_rfl, prefixLoss_takeLosses hk ℓ le_rfl]
    exact hL_min k ℓ hℓ a
  have htel := onlineRegret_eq_sum_prefixLoss_sub (takeLosses ℓ k hk) (fun i ↦ leader i ℓ) ha_opt
    rfl
  rw [onlineRegret_def, learnerLoss_def]
  have hlearn : (∑ t : Fin k, takeLosses ℓ k hk t
      (ftlFromLeader (prefixLeader leader k f₀) t (takeLosses ℓ k hk))) =
      ∑ t : Fin k, takeLosses ℓ k hk t (leader t.1 ℓ) :=
    Finset.sum_congr rfl fun t _ ↦ by rw [ftlFromLeader_apply, hlead_eq t.1 t.2.le]
  rw [hlearn, htel, ftlTrace_def, Nat.min_eq_left hk]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi1 : i + 1 ≤ k := Nat.succ_le_of_lt (Finset.mem_range.mp hi)
  rw [prefixLoss_takeLosses hk ℓ hi1, prefixLoss_takeLosses hk ℓ hi1]

private lemma sum_split_lt {n k : ℕ} (hk : k ≤ n) (F : Fin n → ℝ) :
    (∑ i : Fin n, F i) =
      (∑ i : Fin k, F ⟨i.1, i.2.trans_le hk⟩) +
        (∑ s : Fin (n - k), F ⟨k + s.1, by omega⟩) := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ i.1 < k)]
  congr 1
  · refine Finset.sum_bij (fun i hi ↦ ⟨i.1, (Finset.mem_filter.mp hi).2⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun j _ ↦ ⟨⟨j.1, j.2.trans_le hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  · refine Finset.sum_bij
      (fun i hi ↦ ⟨i.1 - k, Nat.sub_lt_sub_right (not_lt.mp (Finset.mem_filter.mp hi).2) i.2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun i₁ hi₁ i₂ hi₂ h ↦ Fin.ext (by
        have h1 := not_lt.mp (Finset.mem_filter.mp hi₁).2
        have h2 := not_lt.mp (Finset.mem_filter.mp hi₂).2
        have hv := Fin.mk.inj h; omega))
      (fun s _ ↦ ⟨⟨k + s.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩,
        Fin.ext (by simp)⟩)
      (fun i hi ↦ by
        have hik := not_lt.mp (Finset.mem_filter.mp hi).2
        congr 1; exact Fin.ext (by dsimp only; omega))

/-- First inequality of the ski-rental reduction: SMART regret is bounded by the FTL trace up
to $t_{\mathrm{sw}}$ plus the worst-case policy's regret on the suffix
$\ell_{t_{\mathrm{sw}}+1}^n$. -/
theorem onlineRegret_smartPolicy_le_split {n : ℕ} {L : Set (A → ℝ)}
    {leader : ℕ → (Fin n → A → ℝ) → A} (hL : IsLeaderRule L leader)
    (hL_nn : ∀ f ∈ L, ∀ a, 0 ≤ f a)
    (wcAlg : ∀ m : ℕ, Fin m → (Fin m → A → ℝ) → A) (θ : ℝ)
    {ℓ : Fin n → A → ℝ} (hℓ : ∀ i, ℓ i ∈ L) :
    onlineRegret (smartPolicy leader wcAlg θ) ℓ ≤
      ftlTrace leader ℓ (smartSwitchTime leader θ ℓ) +
        onlineRegret (wcAlg (n - smartSwitchTime leader θ ℓ))
          (suffixLosses ℓ (smartSwitchTime leader θ ℓ)) := by
  set k := smartSwitchTime leader θ ℓ
  have hk : k ≤ n := smartSwitchTime_le leader θ ℓ
  have hL' := hL; rw [isLeaderRule_def] at hL'
  have hL_min := hL'.2
  have hℓ_nn : ∀ i a, 0 ≤ ℓ i a := fun i a ↦ hL_nn (ℓ i) (hℓ i) a
  have hsplit_learn : learnerLoss (smartPolicy leader wcAlg θ) ℓ =
      (∑ i : Fin k, takeLosses ℓ k hk i (leader i.1 ℓ)) +
        learnerLoss (wcAlg (n - k)) (suffixLosses ℓ k) := by
    rw [learnerLoss_def, learnerLoss_def, sum_split_lt hk]
    congr 1
    · exact Finset.sum_congr rfl fun i _ ↦ by
        rw [smartPolicy_apply_of_lt leader wcAlg θ i.2, takeLosses_apply]
    · refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [smartPolicy_apply_of_le leader wcAlg θ (Nat.le_add_right k s.1), suffixLosses_apply]
      exact congrArg (fun j ↦ ℓ ⟨k + s.1, by omega⟩ (wcAlg (n - k) j (suffixLosses ℓ k)))
        (Fin.ext (Nat.add_sub_cancel_left k s.1))
  let a_opt := leader n ℓ
  have hopt_n : optPrefixLoss ℓ n = prefixLoss ℓ n a_opt :=
    optPrefixLoss_eq_of_isMin (hL_min n ℓ hℓ)
  have hsplit_opt : prefixLoss ℓ n a_opt =
      prefixLoss (takeLosses ℓ k hk) k a_opt + prefixLoss (suffixLosses ℓ k) (n - k) a_opt := by
    rw [prefixLoss_self, prefixLoss_self, prefixLoss_self, sum_split_lt hk]; rfl
  have hpre_le : (∑ i : Fin k, takeLosses ℓ k hk i (leader i.1 ℓ)) -
      prefixLoss (takeLosses ℓ k hk) k a_opt ≤ ftlTrace leader ℓ k := by
    have ha_min : ∀ a : A,
        prefixLoss (takeLosses ℓ k hk) k (leader k ℓ) ≤ prefixLoss (takeLosses ℓ k hk) k a :=
      fun a ↦ by
        rw [prefixLoss_takeLosses hk ℓ le_rfl, prefixLoss_takeLosses hk ℓ le_rfl]
        exact hL_min k ℓ hℓ a
    have htel := onlineRegret_eq_sum_prefixLoss_sub (takeLosses ℓ k hk)
      (fun i ↦ leader i ℓ) ha_min rfl
    have hopt_k : optPrefixLoss (takeLosses ℓ k hk) k ≤ prefixLoss (takeLosses ℓ k hk) k a_opt :=
      optPrefixLoss_le (fun i a ↦ hℓ_nn _ a) k a_opt
    have hsum_pre : ∑ i ∈ Finset.range k,
        (prefixLoss (takeLosses ℓ k hk) (i + 1) (leader i ℓ) -
          prefixLoss (takeLosses ℓ k hk) (i + 1) (leader (i + 1) ℓ)) =
        ftlTrace leader ℓ k := by
      rw [ftlTrace_def, Nat.min_eq_left hk]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi1 : i + 1 ≤ k := Nat.succ_le_of_lt (Finset.mem_range.mp hi)
      rw [prefixLoss_takeLosses hk ℓ hi1, prefixLoss_takeLosses hk ℓ hi1]
    linarith
  have hsuf_le : optPrefixLoss (suffixLosses ℓ k) (n - k) ≤
      prefixLoss (suffixLosses ℓ k) (n - k) a_opt :=
    optPrefixLoss_le (fun s a ↦ hℓ_nn _ a) (n - k) a_opt
  rw [onlineRegret_def, onlineRegret_def (wcAlg (n - k)), hsplit_learn, hopt_n, hsplit_opt]
  linarith

/-- Step-bounded FTL trace bound at the SMART switching time: if every single-round FTL trace
increment is at most $\delta \ge 0$, then $\Sigma^{\mathrm{FTL}}_{t_{\mathrm{sw}}} \le \theta +
\delta$. -/
theorem ftlTrace_smartSwitchTime_le_threshold_add_step {n : ℕ} {L : Set (A → ℝ)}
    {leader : ℕ → (Fin n → A → ℝ) → A} (hL : IsLeaderRule L leader)
    {θ : ℝ} (hθ : 0 ≤ θ) {ℓ : Fin n → A → ℝ} (hℓ : ∀ i, ℓ i ∈ L)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hstep : ∀ i : ℕ, i < n →
      prefixLoss ℓ (i + 1) (leader i ℓ) - prefixLoss ℓ (i + 1) (leader (i + 1) ℓ) ≤ δ) :
    ftlTrace leader ℓ (smartSwitchTime leader θ ℓ) ≤ θ + δ := by
  set k := smartSwitchTime leader θ ℓ
  rcases eq_or_ne k 0 with hk0 | hk0
  · rw [hk0, ftlTrace_zero]; linarith
  · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
    have hlt_k : k - 1 < k := Nat.sub_lt hk1 zero_lt_one
    have hlt_n : k - 1 < n := hlt_k.trans_le (smartSwitchTime_le leader θ ℓ)
    have hpre : ftlTrace leader ℓ (k - 1) ≤ θ :=
      ((lt_smartSwitchTime_iff hL hθ hℓ (k - 1)).mp hlt_k).2
    have hsucc : ftlTrace leader ℓ k = ftlTrace leader ℓ (k - 1) +
        (prefixLoss ℓ ((k - 1) + 1) (leader (k - 1) ℓ) -
          prefixLoss ℓ ((k - 1) + 1) (leader ((k - 1) + 1) ℓ)) := by
      nth_rw 1 [← Nat.sub_add_cancel hk1]; exact ftlTrace_succ_of_lt leader ℓ hlt_n
    rw [hsucc]; linarith [hstep (k - 1) hlt_n]

/-- Generalized threshold inequality of the ski-rental reduction for FTL step size at most
$\delta \ge 0$. -/
theorem onlineRegret_smartPolicy_le_threshold_add_step {n : ℕ} {L : Set (A → ℝ)}
    {leader : ℕ → (Fin n → A → ℝ) → A} (hL : IsLeaderRule L leader)
    (hL_nn : ∀ f ∈ L, ∀ a, 0 ≤ f a) (wcAlg : ∀ m : ℕ, Fin m → (Fin m → A → ℝ) → A)
    {θ : ℝ} (hθ : 0 ≤ θ) {ℓ : Fin n → A → ℝ} (hℓ : ∀ i, ℓ i ∈ L)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hstep : ∀ i : ℕ, i < n →
      prefixLoss ℓ (i + 1) (leader i ℓ) - prefixLoss ℓ (i + 1) (leader (i + 1) ℓ) ≤ δ) :
    onlineRegret (smartPolicy leader wcAlg θ) ℓ ≤
      θ + onlineRegret (wcAlg (n - smartSwitchTime leader θ ℓ))
        (suffixLosses ℓ (smartSwitchTime leader θ ℓ)) + δ := by
  linarith [onlineRegret_smartPolicy_le_split hL hL_nn wcAlg θ hℓ,
    ftlTrace_smartSwitchTime_le_threshold_add_step hL hθ hℓ hδ hstep]

/-- Second inequality of the ski-rental reduction under $[0, 1]$-bounded losses: SMART regret is
bounded by $\theta + \mathrm{Reg}(\mathrm{ALG}_{\mathrm{WC}}, \ell_{t_{\mathrm{sw}}+1}^n) + 1$.
-/
theorem onlineRegret_smartPolicy_le_threshold_add_one {n : ℕ} {L : Set (A → ℝ)}
    {leader : ℕ → (Fin n → A → ℝ) → A} (hL : IsLeaderRule L leader)
    (hL_Icc : ∀ f ∈ L, ∀ a, f a ∈ Set.Icc 0 1)
    (wcAlg : ∀ m : ℕ, Fin m → (Fin m → A → ℝ) → A)
    {θ : ℝ} (hθ : 0 ≤ θ) {ℓ : Fin n → A → ℝ} (hℓ : ∀ i, ℓ i ∈ L) :
    onlineRegret (smartPolicy leader wcAlg θ) ℓ ≤
      θ + onlineRegret (wcAlg (n - smartSwitchTime leader θ ℓ))
        (suffixLosses ℓ (smartSwitchTime leader θ ℓ)) + 1 :=
  onlineRegret_smartPolicy_le_threshold_add_step hL (fun f hf a ↦ (hL_Icc f hf a).1) wcAlg hθ hℓ
    zero_le_one fun _ hi ↦ ftlStep_le_one hL hℓ (fun j a ↦ hL_Icc _ (hℓ j) a) hi

/-- When $\mathrm{Reg}(\mathrm{FTL}, \ell^n) \le \theta$, SMART never switches and achieves exact
regret $\mathrm{Reg}(\mathrm{FTL}, \ell^n)$. -/
theorem onlineRegret_smartPolicy_of_le_threshold {n : ℕ} {L : Set (A → ℝ)}
    {leader : ℕ → (Fin n → A → ℝ) → A} (hL : IsLeaderRule L leader)
    (wcAlg : ∀ m : ℕ, Fin m → (Fin m → A → ℝ) → A)
    {θ : ℝ} {ℓ : Fin n → A → ℝ} (hℓ : ∀ i, ℓ i ∈ L)
    (hle : onlineRegret (ftlFromLeader leader) ℓ ≤ θ) :
    onlineRegret (smartPolicy leader wcAlg θ) ℓ = onlineRegret (ftlFromLeader leader) ℓ := by
  have hsw : smartSwitchTime leader θ ℓ = n := smartSwitchTime_eq_n_of_le hL hℓ hle
  rw [onlineRegret_def, onlineRegret_def, learnerLoss_def, learnerLoss_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smartPolicy_apply_of_lt leader wcAlg θ (hsw.symm ▸ i.2), ftlFromLeader_apply]

/-- **Deterministic 2-Approximation Guarantee for SMART**: with threshold $\theta = g(n)$, where
$g$ is a monotone worst-case regret bound for `wcAlg`, SMART satisfies
$\mathrm{Reg}(\mathrm{SMART}, \ell^n) \le 2 \min\{\mathrm{Reg}(\mathrm{FTL}, \ell^n), g(n)\} + 1$.
-/
theorem onlineRegret_smartPolicy_det_le {n : ℕ} [Nonempty A] {L : Set (A → ℝ)}
    {leader : ℕ → (Fin n → A → ℝ) → A} (hL : IsLeaderRule L leader)
    (hL_Icc : ∀ f ∈ L, ∀ a, f a ∈ Set.Icc 0 1)
    {wcAlg : ∀ m : ℕ, Fin m → (Fin m → A → ℝ) → A} {g : ℕ → ℝ} (hg : Monotone g)
    (hwc : ∀ m ≤ n, ∀ u : Fin m → A → ℝ, (∀ i, u i ∈ L) → onlineRegret (wcAlg m) u ≤ g m)
    {ℓ : Fin n → A → ℝ} (hℓ : ∀ i, ℓ i ∈ L) :
    onlineRegret (smartPolicy leader wcAlg (g n)) ℓ ≤
      2 * min (onlineRegret (ftlFromLeader leader) ℓ) (g n) + 1 := by
  have hg0 : 0 ≤ g 0 := by
    have h0 := hwc 0 (Nat.zero_le n) Fin.elim0 fun i ↦ Fin.elim0 i
    simpa using h0
  have hgn : 0 ≤ g n := hg0.trans (hg (Nat.zero_le n))
  have hr_nn : 0 ≤ onlineRegret (ftlFromLeader leader) ℓ :=
    onlineRegret_ftlFromLeader_nonneg hL hℓ
  rcases le_or_gt (onlineRegret (ftlFromLeader leader) ℓ) (g n) with hle | hlt
  · rw [onlineRegret_smartPolicy_of_le_threshold hL wcAlg hℓ hle, min_eq_left hle]
    linarith
  · rw [min_eq_right hlt.le]
    have hthr := onlineRegret_smartPolicy_le_threshold_add_one hL hL_Icc wcAlg hgn hℓ
    set k := smartSwitchTime leader (g n) ℓ
    have hwc_suf : onlineRegret (wcAlg (n - k)) (suffixLosses ℓ k) ≤ g (n - k) :=
      hwc (n - k) (Nat.sub_le n k) (suffixLosses ℓ k) (suffixLosses_mem hℓ k)
    have hgn_suf : g (n - k) ≤ g n := hg (Nat.sub_le n k)
    linarith

end DeterministicAchievability

/-! ### Randomized Ski-Rental Thresholds and Convex-Mixture Realization -/

section RandomizedAchievability

/-- Randomized ski-rental threshold $\theta(u) = B \ln(1 + (e - 1) u)$ for $u \in [0, 1]$ and
scale parameter $B \ge 0$. -/
noncomputable def skiRentalThreshold (B u : ℝ) : ℝ :=
  B * Real.log (1 + (Real.exp 1 - 1) * u)

lemma skiRentalThreshold_def (B u : ℝ) :
    skiRentalThreshold B u = B * Real.log (1 + (Real.exp 1 - 1) * u) := by rfl

@[simp]
lemma skiRentalThreshold_zero (B : ℝ) : skiRentalThreshold B 0 = 0 := by
  simp [skiRentalThreshold_def]

@[simp]
lemma skiRentalThreshold_one (B : ℝ) : skiRentalThreshold B 1 = B := by
  simp [skiRentalThreshold_def]

lemma skiRentalThreshold_nonneg {B u : ℝ} (hB : 0 ≤ B) (hu : 0 ≤ u) :
    0 ≤ skiRentalThreshold B u := by
  have he : 0 ≤ Real.exp 1 - 1 := sub_nonneg.mpr (Real.one_le_exp zero_le_one)
  exact mul_nonneg hB (Real.log_nonneg (by nlinarith))

lemma skiRentalThreshold_le {B u : ℝ} (hB : 0 ≤ B) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    skiRentalThreshold B u ≤ B := by
  have he : 0 ≤ Real.exp 1 - 1 := sub_nonneg.mpr (Real.one_le_exp zero_le_one)
  exact mul_le_of_le_one_right hB
    ((Real.log_le_log (by nlinarith) (by nlinarith)).trans_eq (Real.log_exp 1))

lemma skiRentalThreshold_lt_of_lt_one {B u : ℝ} (hB : 0 < B) (hu0 : 0 ≤ u) (hu1 : u < 1) :
    skiRentalThreshold B u < B := by
  have he : 0 < Real.exp 1 - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr zero_lt_one)
  exact (mul_lt_iff_lt_one_right hB).mpr
    ((Real.log_lt_log (by nlinarith) (by nlinarith)).trans_eq (Real.log_exp 1))

lemma monotoneOn_skiRentalThreshold {B : ℝ} (hB : 0 ≤ B) :
    MonotoneOn (skiRentalThreshold B) (Set.Ici 0) := by
  intro u hu v hv huv
  have he : 0 ≤ Real.exp 1 - 1 := sub_nonneg.mpr (Real.one_le_exp zero_le_one)
  have hpos : 0 < 1 + (Real.exp 1 - 1) * u := by change 0 ≤ u at hu; nlinarith
  exact mul_le_mul_of_nonneg_left (Real.log_le_log hpos (by nlinarith)) hB

lemma antitoneOn_skiRentalThreshold {B : ℝ} (hB : B ≤ 0) :
    AntitoneOn (skiRentalThreshold B) (Set.Ici 0) := by
  intro u hu v hv huv
  simpa [skiRentalThreshold_def] using
    neg_le_neg (monotoneOn_skiRentalThreshold (neg_nonneg.mpr hB) hu hv huv)

private lemma intervalIntegrable_comp_nat_of_monotoneOn_or_antitoneOn {k : ℝ → ℕ}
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

private lemma continuousOn_log_linear {a : ℝ} (ha : 0 ≤ a) :
    ContinuousOn (fun u ↦ Real.log (1 + (Real.exp 1 - 1) * u)) (Set.Ici a) := by
  refine ContinuousOn.log ?_ fun u hu ↦ ?_
  · exact (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
  · have he : 0 ≤ Real.exp 1 - 1 := sub_nonneg.mpr (Real.one_le_exp zero_le_one)
    have hua : 0 ≤ u := ha.trans hu
    positivity

private lemma integral_log_linear {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∫ u in a..b, Real.log (1 + (Real.exp 1 - 1) * u) =
      ((1 + (Real.exp 1 - 1) * b) / (Real.exp 1 - 1) *
          Real.log (1 + (Real.exp 1 - 1) * b) - b) -
      ((1 + (Real.exp 1 - 1) * a) / (Real.exp 1 - 1) *
          Real.log (1 + (Real.exp 1 - 1) * a) - a) := by
  set c := Real.exp 1 - 1
  have hc_pos : 0 < c := sub_pos.mpr (Real.one_lt_exp_iff.mpr zero_lt_one)
  let F : ℝ → ℝ := fun u ↦ (1 + c * u) / c * Real.log (1 + c * u) - u
  have hderiv : ∀ u ∈ Set.uIcc a b, HasDerivAt F (Real.log (1 + c * u)) u := by
    intro u hu
    rw [Set.uIcc_of_le hab] at hu
    have hu0 : 0 ≤ u := ha.trans hu.1
    have hpos : 0 < 1 + c * u := by nlinarith
    have h1 : HasDerivAt (fun x ↦ (1 + c * x) / c) 1 u := by
      simpa [hc_pos.ne'] using (((hasDerivAt_id u).const_mul c).const_add 1).div_const c
    have h2 : HasDerivAt (fun x ↦ Real.log (1 + c * x)) (c / (1 + c * u)) u := by
      simpa using (((hasDerivAt_id u).const_mul c).const_add 1).log hpos.ne'
    have hd := (h1.mul h2).sub (hasDerivAt_id u)
    rwa [show 1 * Real.log (1 + c * u) + (1 + c * u) / c * (c / (1 + c * u)) - 1 =
      Real.log (1 + c * u) by field_simp [hc_pos.ne', hpos.ne']; ring] at hd
  have hint : IntervalIntegrable (fun u ↦ Real.log (1 + c * u)) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hab]
    exact (continuousOn_log_linear ha).mono fun u hu ↦ hu.1
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint

private lemma integral_log_01 :
    ∫ u in (0 : ℝ)..1, Real.log (1 + (Real.exp 1 - 1) * u) = 1 / (Real.exp 1 - 1) := by
  have he_pos : 0 < Real.exp 1 - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr zero_lt_one)
  rw [integral_log_linear le_rfl zero_le_one]
  have h1 : 1 + (Real.exp 1 - 1) * (1 : ℝ) = Real.exp 1 := by ring
  have h0 : 1 + (Real.exp 1 - 1) * (0 : ℝ) = 1 := by ring
  rw [h1, h0, Real.log_exp, Real.log_one]; field_simp [he_pos.ne']; ring

/-- Exact expectation $\mathbb{E}_{U \sim \mathrm{Uniform}[0, 1]}[\theta(U)] = B / (e - 1)$ of the
randomized ski-rental threshold. -/
theorem integral_skiRentalThreshold (B : ℝ) :
    ∫ u in (0 : ℝ)..1, skiRentalThreshold B u = B / (Real.exp 1 - 1) := by
  simp only [skiRentalThreshold_def, intervalIntegral.integral_const_mul, integral_log_01]; ring

private lemma integral_skiRentalThreshold_add_const {B M δ b : ℝ} (hb : 0 ≤ b) :
    IntervalIntegrable (fun u ↦ skiRentalThreshold B u + M + δ) volume 0 b ∧
    ∫ u in (0 : ℝ)..b, (skiRentalThreshold B u + M + δ) =
      B * (∫ u in (0 : ℝ)..b, Real.log (1 + (Real.exp 1 - 1) * u)) + b * (M + δ) := by
  have hcont : ContinuousOn (skiRentalThreshold B) (Set.Ici 0) :=
    (continuousOn_const (c := B)).mul (continuousOn_log_linear le_rfl)
  have hint_th : IntervalIntegrable (skiRentalThreshold B) volume 0 b :=
    (hcont.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc hb
  refine ⟨(hint_th.add intervalIntegrable_const).add intervalIntegrable_const, ?_⟩
  rw [intervalIntegral.integral_add (hint_th.add intervalIntegrable_const)
      intervalIntegrable_const,
    intervalIntegral.integral_add hint_th intervalIntegrable_const]
  simp only [skiRentalThreshold_def, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  ring

/-- Sharp calculus bound for the randomized ski-rental integral with arbitrary switch-time
residual $M \ge 0$ and step size $\delta \ge 0$. -/
theorem integral_skiRental_bound_general {r B δ M : ℝ}
    (hr : 0 ≤ r) (hB : 0 ≤ B) (hδ : 0 ≤ δ) (hM : 0 ≤ M) :
    IntervalIntegrable
      (fun u ↦ if skiRentalThreshold B u < r then skiRentalThreshold B u + M + δ else r)
      volume 0 1 ∧
    ∫ u in (0 : ℝ)..1,
      (if skiRentalThreshold B u < r then skiRentalThreshold B u + M + δ else r) ≤
      (Real.exp 1 / (Real.exp 1 - 1)) * min r B + max (M - B) 0 + δ := by
  have he_pos : 0 < Real.exp 1 - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr zero_lt_one)
  let f : ℝ → ℝ :=
    fun u ↦ if skiRentalThreshold B u < r then skiRentalThreshold B u + M + δ else r
  rcases eq_or_lt_of_le hB with rfl | hBpos
  · have hconst : ∀ u, (if skiRentalThreshold 0 u < r then
        skiRentalThreshold 0 u + M + δ else r) = if (0 : ℝ) < r then M + δ else r := fun u ↦ by
      simp [skiRentalThreshold_def]
    simp_rw [hconst]
    refine ⟨intervalIntegrable_const, ?_⟩
    rw [intervalIntegral.integral_const, sub_zero, one_smul]
    split_ifs with hlt
    · rw [min_eq_right hr, mul_zero, zero_add, sub_zero, max_eq_left hM]
    · have hr0 : r = 0 := le_antisymm (not_lt.mp hlt) hr
      rw [hr0, min_self, mul_zero, zero_add, sub_zero]; linarith [le_max_right M 0]
  · rcases le_or_gt B r with hBr | hrB
    · have hIoo : Set.Ioo (0 : ℝ) 1 ⊆ {u | skiRentalThreshold B u < r} := fun u hu ↦
        (skiRentalThreshold_lt_of_lt_one hBpos hu.1.le hu.2).trans_le hBr
      let g : ℝ → ℝ := fun u ↦ skiRentalThreshold B u + M + δ
      obtain ⟨hg_int, hg_eq⟩ := integral_skiRentalThreshold_add_const (B := B) (M := M) (δ := δ)
        zero_le_one
      have heq_Ioo : Set.EqOn f g (Set.uIoo 0 1) := fun u hu ↦ by
        rw [Set.uIoo_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hu
        exact ite_eq_left_iff.mpr fun h ↦ False.elim (h (hIoo hu))
      have hf_eq : ∫ u in (0 : ℝ)..1, f u = B / (Real.exp 1 - 1) + M + δ := by
        rw [intervalIntegral.integral_congr_Ioo_of_le (zero_le_one : (0 : ℝ) ≤ 1) fun u hu ↦
          heq_Ioo (Set.uIoo_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hu), hg_eq, integral_log_01]
        ring
      refine ⟨hg_int.congr_uIoo heq_Ioo.symm, ?_⟩
      rw [hf_eq, min_eq_right hBr]
      have hratio : Real.exp 1 / (Real.exp 1 - 1) * B = B / (Real.exp 1 - 1) + B := by
        field_simp [he_pos.ne']; ring
      linarith [le_max_left (M - B) 0]
    · set u₀ := (Real.exp (r / B) - 1) / (Real.exp 1 - 1)
      have hu0_nonneg : 0 ≤ u₀ :=
        div_nonneg (sub_nonneg.mpr (Real.one_le_exp (div_nonneg hr hBpos.le))) he_pos.le
      have hu0_lt : u₀ < 1 := by
        rw [div_lt_one he_pos]
        linarith [Real.exp_lt_exp.mpr ((div_lt_one hBpos).mpr hrB)]
      have harg_u0 : 1 + (Real.exp 1 - 1) * u₀ = Real.exp (r / B) := by
        dsimp [u₀]; field_simp [he_pos.ne']; ring
      have hlt_iff : ∀ u, 0 ≤ u → (skiRentalThreshold B u < r ↔ u < u₀) := by
        intro u hu
        have hpos : 0 < 1 + (Real.exp 1 - 1) * u := by nlinarith
        rw [skiRentalThreshold_def, ← lt_div_iff₀' hBpos, Real.log_lt_iff_lt_exp hpos, ← harg_u0]
        constructor <;> intro h <;> nlinarith
      let g : ℝ → ℝ := fun u ↦ skiRentalThreshold B u + M + δ
      obtain ⟨hg_int, hg_eq⟩ := integral_skiRentalThreshold_add_const (B := B) (M := M) (δ := δ)
        hu0_nonneg
      have hr_int : IntervalIntegrable (fun _ : ℝ ↦ r) volume u₀ 1 := intervalIntegrable_const
      have heq1 : Set.EqOn f g (Set.uIoo 0 u₀) := fun u hu ↦ by
        rw [Set.uIoo_of_le hu0_nonneg] at hu
        exact ite_eq_left_iff.mpr fun h ↦ False.elim (h ((hlt_iff u hu.1.le).mpr hu.2))
      have heq2 : Set.EqOn f (fun _ ↦ r) (Set.uIoo u₀ 1) := fun u hu ↦ by
        rw [Set.uIoo_of_le hu0_lt.le] at hu
        have hnot : ¬ skiRentalThreshold B u < r := by
          rw [hlt_iff u (hu0_nonneg.trans hu.1.le)]; exact not_lt.mpr hu.1.le
        exact ite_eq_right_iff.mpr fun h ↦ False.elim (hnot h)
      have hf1 : IntervalIntegrable f volume 0 u₀ := hg_int.congr_uIoo heq1.symm
      have hf2 : IntervalIntegrable f volume u₀ 1 := hr_int.congr_uIoo heq2.symm
      have hlog_u0 : ∫ u in (0 : ℝ)..u₀, Real.log (1 + (Real.exp 1 - 1) * u) =
          Real.exp (r / B) / (Real.exp 1 - 1) * (r / B) - u₀ := by
        rw [integral_log_linear le_rfl hu0_nonneg, harg_u0, Real.log_exp]
        have h0 : 1 + (Real.exp 1 - 1) * (0 : ℝ) = 1 := by ring
        rw [h0, Real.log_one]; ring
      have hf_split : ∫ u in (0 : ℝ)..1, f u =
          B * (Real.exp (r / B) / (Real.exp 1 - 1) * (r / B) - u₀) + u₀ * (M + δ) +
            (1 - u₀) * r := by
        rw [← intervalIntegral.integral_add_adjacent_intervals hf1 hf2,
          intervalIntegral.integral_congr_Ioo_of_le hu0_nonneg fun u hu ↦
            heq1 (Set.uIoo_of_le hu0_nonneg ▸ hu),
          intervalIntegral.integral_congr_Ioo_of_le hu0_lt.le fun u hu ↦
            heq2 (Set.uIoo_of_le hu0_lt.le ▸ hu),
          hg_eq, hlog_u0, intervalIntegral.integral_const, smul_eq_mul]
      have hmain : B * (Real.exp (r / B) / (Real.exp 1 - 1) * (r / B) - u₀) + u₀ * B +
          (1 - u₀) * r = (Real.exp 1 / (Real.exp 1 - 1)) * r := by
        dsimp [u₀]; field_simp [he_pos.ne', hBpos.ne']; ring
      refine ⟨hf1.trans hf2, ?_⟩
      rw [min_eq_left hrB.le]
      have hMB : u₀ * (M - B) ≤ max (M - B) 0 :=
        (mul_le_mul_of_nonneg_left (le_max_left (M - B) 0) hu0_nonneg).trans
          ((mul_le_mul_of_nonneg_right hu0_lt.le (le_max_right (M - B) 0)).trans_eq (one_mul _))
      have hu0δ : u₀ * δ ≤ δ := by nlinarith
      linarith

/-- Specialization of `integral_skiRental_bound_general` to $M = B$. -/
theorem integral_skiRental_bound {r B δ : ℝ} (hr : 0 ≤ r) (hB : 0 ≤ B) (hδ : 0 ≤ δ) :
    IntervalIntegrable
      (fun u ↦ if skiRentalThreshold B u < r then skiRentalThreshold B u + B + δ else r)
      volume 0 1 ∧
    ∫ u in (0 : ℝ)..1,
      (if skiRentalThreshold B u < r then skiRentalThreshold B u + B + δ else r) ≤
      (Real.exp 1 / (Real.exp 1 - 1)) * min r B + δ := by
  simpa using integral_skiRental_bound_general hr hB hδ hB

private lemma smartSwitchTime_monotoneOn_or_antitoneOn {n : ℕ} {A : Type*}
    (leader : ℕ → (Fin n → A → ℝ) → A) (B : ℝ) (ℓ : Fin n → A → ℝ) :
    MonotoneOn (fun u ↦ smartSwitchTime leader (skiRentalThreshold B u) ℓ) (Set.Ioc 0 1) ∨
      AntitoneOn (fun u ↦ smartSwitchTime leader (skiRentalThreshold B u) ℓ) (Set.Ioc 0 1) := by
  rcases le_total 0 B with hB | hB
  · left; intro u hu v hv huv
    exact smartSwitchTime_mono leader ℓ (monotoneOn_skiRentalThreshold hB hu.1.le hv.1.le huv)
  · right; intro u hu v hv huv
    exact smartSwitchTime_mono leader ℓ (antitoneOn_skiRentalThreshold hB hu.1.le hv.1.le huv)

/-- Interval integrability of the randomized SMART regret over $u \in [0, 1]$ for any threshold
scale $B \in \mathbb{R}$. -/
theorem intervalIntegrable_onlineRegret_smartPolicy_rand {n : ℕ} {A : Type*}
    (leader : ℕ → (Fin n → A → ℝ) → A)
    (wcAlg : ∀ m : ℕ, Fin m → (Fin m → A → ℝ) → A)
    (B : ℝ) (ℓ : Fin n → A → ℝ) :
    IntervalIntegrable
      (fun u ↦ onlineRegret (smartPolicy leader wcAlg (skiRentalThreshold B u)) ℓ)
      volume 0 1 := by
  let val : ℕ → ℝ := fun j ↦
    (∑ i : Fin n, ℓ i (if h : i.1 < j then leader i.1 ℓ
      else if hj : j ≤ n then
        wcAlg (n - j) ⟨i.1 - j, by omega⟩ (suffixLosses ℓ j)
      else leader i.1 ℓ)) - optPrefixLoss ℓ n
  have hkN : ∀ u ∈ Set.Ioc (0 : ℝ) 1,
      smartSwitchTime leader (skiRentalThreshold B u) ℓ ≤ n := fun u _ ↦
    smartSwitchTime_le leader (skiRentalThreshold B u) ℓ
  refine (intervalIntegrable_comp_nat_of_monotoneOn_or_antitoneOn
    (smartSwitchTime_monotoneOn_or_antitoneOn leader B ℓ) val hkN).congr fun u _ ↦ ?_
  dsimp [val]
  rw [onlineRegret_def, learnerLoss_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hj : smartSwitchTime leader (skiRentalThreshold B u) ℓ ≤ n :=
    smartSwitchTime_le leader (skiRentalThreshold B u) ℓ
  by_cases hi : i.1 < smartSwitchTime leader (skiRentalThreshold B u) ℓ
  · rw [smartPolicy_apply_of_lt leader wcAlg _ hi]
    rw [dite_eq_left_of_eq_true (eq_true hi)]
  · rw [smartPolicy_apply_of_le leader wcAlg _ (not_lt.mp hi)]
    rw [dite_eq_right_of_eq_false (eq_false hi), dite_eq_left_of_eq_true (eq_true hj)]

/-- **Randomized SMART Regret Bound**: drawing $U \sim \mathrm{Uniform}[0, 1]$ and setting
$\theta = g(n) \ln(1 + (e - 1) U)$, the expected regret of SMART satisfies
$\mathbb{E}[\mathrm{Reg}(\mathrm{SMART}, \ell^n)] \le \frac{e}{e - 1}
\min\{\mathrm{Reg}(\mathrm{FTL}, \ell^n), g(n)\} + 1$. -/
theorem expected_onlineRegret_smartPolicy_rand_le {n : ℕ} {A : Type*} [Nonempty A]
    {L : Set (A → ℝ)} {leader : ℕ → (Fin n → A → ℝ) → A} (hL : IsLeaderRule L leader)
    (hL_Icc : ∀ f ∈ L, ∀ a, f a ∈ Set.Icc 0 1)
    {wcAlg : ∀ m : ℕ, Fin m → (Fin m → A → ℝ) → A} {g : ℕ → ℝ} (hg : Monotone g)
    (hwc : ∀ m ≤ n, ∀ u : Fin m → A → ℝ, (∀ i, u i ∈ L) → onlineRegret (wcAlg m) u ≤ g m)
    {ℓ : Fin n → A → ℝ} (hℓ : ∀ i, ℓ i ∈ L) :
    ∫ u in (0 : ℝ)..1,
      onlineRegret (smartPolicy leader wcAlg (skiRentalThreshold (g n) u)) ℓ ≤
      (Real.exp 1 / (Real.exp 1 - 1)) *
        min (onlineRegret (ftlFromLeader leader) ℓ) (g n) + 1 := by
  have hg0 : 0 ≤ g 0 := by
    have h0 := hwc 0 (Nat.zero_le n) Fin.elim0 fun i ↦ Fin.elim0 i
    simpa using h0
  have hgn : 0 ≤ g n := hg0.trans (hg (Nat.zero_le n))
  set r := onlineRegret (ftlFromLeader leader) ℓ
  have hr_nn : 0 ≤ r := onlineRegret_ftlFromLeader_nonneg hL hℓ
  obtain ⟨hbound_int, hbound_le⟩ := integral_skiRental_bound hr_nn hgn zero_le_one
  have hf_int := intervalIntegrable_onlineRegret_smartPolicy_rand leader wcAlg (g n) ℓ
  have hpt : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      onlineRegret (smartPolicy leader wcAlg (skiRentalThreshold (g n) u)) ℓ ≤
        if skiRentalThreshold (g n) u < r then
          skiRentalThreshold (g n) u + g n + 1
        else r := by
    intro u hu
    have hθ : 0 ≤ skiRentalThreshold (g n) u := skiRentalThreshold_nonneg hgn hu.1
    split_ifs with hlt
    · have hthr := onlineRegret_smartPolicy_le_threshold_add_one hL hL_Icc wcAlg hθ hℓ
      set k := smartSwitchTime leader (skiRentalThreshold (g n) u) ℓ
      have hwc_suf : onlineRegret (wcAlg (n - k)) (suffixLosses ℓ k) ≤ g (n - k) :=
        hwc (n - k) (Nat.sub_le n k) (suffixLosses ℓ k) (suffixLosses_mem hℓ k)
      have hgn_suf : g (n - k) ≤ g n := hg (Nat.sub_le n k)
      linarith
    · have hle : r ≤ skiRentalThreshold (g n) u := not_lt.mp hlt
      rw [onlineRegret_smartPolicy_of_le_threshold hL wcAlg hℓ hle]
  exact (intervalIntegral.integral_mono_on zero_le_one hf_int hbound_int hpt).trans hbound_le

/-- Mixing weight placed on `wcAlg` by round `t` under randomized threshold
`skiRentalThreshold B u` for $u \sim \mathrm{Uniform}[0, 1]$. -/
noncomputable def smartSwitchWeight {n : ℕ} {A : Type*}
    (leader : ℕ → (Fin n → A → ℝ) → A) (B : ℝ) (ℓ : Fin n → A → ℝ) (t : Fin n) : ℝ :=
  MeasureTheory.volume.real
    {u ∈ Set.Icc (0 : ℝ) 1 | smartSwitchTime leader (skiRentalThreshold B u) ℓ ≤ t.1}

lemma smartSwitchWeight_def {n : ℕ} {A : Type*}
    (leader : ℕ → (Fin n → A → ℝ) → A) (B : ℝ) (ℓ : Fin n → A → ℝ) (t : Fin n) :
    smartSwitchWeight leader B ℓ t = MeasureTheory.volume.real
      {u ∈ Set.Icc (0 : ℝ) 1 | smartSwitchTime leader (skiRentalThreshold B u) ℓ ≤ t.1} := by
  rfl

/-- The SMART switching weight placed on `wcAlg` is monotone nondecreasing in the round `t`. -/
theorem monotone_smartSwitchWeight {n : ℕ} {A : Type*}
    (leader : ℕ → (Fin n → A → ℝ) → A) (B : ℝ) (ℓ : Fin n → A → ℝ) :
    Monotone (smartSwitchWeight leader B ℓ) := by
  intro t₁ t₂ ht
  rw [smartSwitchWeight_def, smartSwitchWeight_def]
  have hsub : {u ∈ Set.Icc (0 : ℝ) 1 | smartSwitchTime leader (skiRentalThreshold B u) ℓ ≤ t₁.1} ⊆
      {u ∈ Set.Icc (0 : ℝ) 1 | smartSwitchTime leader (skiRentalThreshold B u) ℓ ≤ t₂.1} :=
    fun _ hu ↦ ⟨hu.1, hu.2.trans ht⟩
  have hfin : volume
      {u ∈ Set.Icc (0 : ℝ) 1 | smartSwitchTime leader (skiRentalThreshold B u) ℓ ≤ t₂.1} ≠ ⊤ :=
    ((measure_mono (Set.sep_subset (Set.Icc (0 : ℝ) 1) _)).trans_lt measure_Icc_lt_top).ne
  exact measureReal_mono hsub hfin

private lemma intervalIntegrable_smartPolicy_weights {E : Type*} {n : ℕ}
    (leader : ℕ → (Fin n → Convexity.StdSimplex ℝ E → ℝ) → Convexity.StdSimplex ℝ E)
    (wcAlg : ∀ m : ℕ, Fin m → (Fin m → Convexity.StdSimplex ℝ E → ℝ) →
      Convexity.StdSimplex ℝ E)
    (B : ℝ) (t : Fin n) (ℓ : Fin n → Convexity.StdSimplex ℝ E → ℝ) (e : E) :
    IntervalIntegrable
      (fun u ↦ (smartPolicy leader wcAlg (skiRentalThreshold B u) t ℓ).weights e) volume 0 1 := by
  let val : ℕ → ℝ := fun j ↦
    (if h : t.1 < j then leader t.1 ℓ
      else if hj : j ≤ n then
        wcAlg (n - j) ⟨t.1 - j, by omega⟩ (suffixLosses ℓ j)
      else leader t.1 ℓ).weights e
  have hkN : ∀ u ∈ Set.Ioc (0 : ℝ) 1,
      smartSwitchTime leader (skiRentalThreshold B u) ℓ ≤ n := fun u _ ↦
    smartSwitchTime_le leader (skiRentalThreshold B u) ℓ
  refine (intervalIntegrable_comp_nat_of_monotoneOn_or_antitoneOn
    (smartSwitchTime_monotoneOn_or_antitoneOn leader B ℓ) val hkN).congr fun u _ ↦ ?_
  dsimp [val]
  have hj : smartSwitchTime leader (skiRentalThreshold B u) ℓ ≤ n :=
    smartSwitchTime_le leader (skiRentalThreshold B u) ℓ
  rcases lt_or_ge t.1 (smartSwitchTime leader (skiRentalThreshold B u) ℓ) with hlt | hle
  · rw [smartPolicy_apply_of_lt leader wcAlg _ hlt]
    rw [dite_eq_left_of_eq_true (eq_true hlt)]
  · rw [smartPolicy_apply_of_le leader wcAlg _ hle]
    rw [dite_eq_right_of_eq_false (eq_false (not_lt.mpr hle)),
      dite_eq_left_of_eq_true (eq_true hj)]

/-- Deterministic convex-mixture simplex policy obtained by integrating the randomized SMART
weights over $u \in [0, 1]$. -/
noncomputable def mixedSmartSimplexPolicy {E : Type*} [Fintype E] {n : ℕ}
    (leader : ℕ → (Fin n → Convexity.StdSimplex ℝ E → ℝ) → Convexity.StdSimplex ℝ E)
    (wcAlg : ∀ m : ℕ, Fin m → (Fin m → Convexity.StdSimplex ℝ E → ℝ) →
      Convexity.StdSimplex ℝ E)
    (B : ℝ) : Fin n → (Fin n → Convexity.StdSimplex ℝ E → ℝ) → Convexity.StdSimplex ℝ E :=
  fun t ℓ ↦
    { weights := Finsupp.equivFunOnFinite.symm fun e ↦
        ∫ u in (0 : ℝ)..1, (smartPolicy leader wcAlg (skiRentalThreshold B u) t ℓ).weights e
      nonneg := fun e ↦ by
        change 0 ≤ ∫ u in (0 : ℝ)..1,
          (smartPolicy leader wcAlg (skiRentalThreshold B u) t ℓ).weights e
        exact intervalIntegral.integral_nonneg zero_le_one fun u _ ↦
          (smartPolicy leader wcAlg (skiRentalThreshold B u) t ℓ).weights_nonneg e
      total := by
        rw [Finsupp.sum_fintype _ _ (by simp)]
        have hsum_int : (∑ e : E, ∫ u in (0 : ℝ)..1,
            (smartPolicy leader wcAlg (skiRentalThreshold B u) t ℓ).weights e) =
            ∫ u in (0 : ℝ)..1, ∑ e : E,
              (smartPolicy leader wcAlg (skiRentalThreshold B u) t ℓ).weights e := by
          rw [← intervalIntegral.integral_finsetSum]
          intro e _
          exact intervalIntegrable_smartPolicy_weights leader wcAlg B t ℓ e
        have hsum1 : (fun u : ℝ ↦ ∑ e : E,
            (smartPolicy leader wcAlg (skiRentalThreshold B u) t ℓ).weights e) = fun _ ↦ 1 := by
          ext u
          exact (smartPolicy leader wcAlg (skiRentalThreshold B u) t ℓ).total_of_fintype
        change (∑ e : E, ∫ u in (0 : ℝ)..1,
          (smartPolicy leader wcAlg (skiRentalThreshold B u) t ℓ).weights e) = 1
        rw [hsum_int, hsum1, intervalIntegral.integral_const, sub_zero, one_smul] }

@[simp]
lemma mixedSmartSimplexPolicy_weights_apply {E : Type*} [Fintype E] {n : ℕ}
    (leader : ℕ → (Fin n → Convexity.StdSimplex ℝ E → ℝ) → Convexity.StdSimplex ℝ E)
    (wcAlg : ∀ m : ℕ, Fin m → (Fin m → Convexity.StdSimplex ℝ E → ℝ) →
      Convexity.StdSimplex ℝ E)
    (B : ℝ) (t : Fin n) (ℓ : Fin n → Convexity.StdSimplex ℝ E → ℝ) (e : E) :
    (mixedSmartSimplexPolicy leader wcAlg B t ℓ).weights e =
      ∫ u in (0 : ℝ)..1, (smartPolicy leader wcAlg (skiRentalThreshold B u) t ℓ).weights e := by
  rfl

/-- Explicit convex decomposition of `mixedSmartSimplexPolicy`: at round $t$, weight
`1 - smartSwitchWeight leader B ℓ t` is placed on the FTL action `leader t.1 ℓ`, and the
monotone weight `smartSwitchWeight leader B ℓ t` is distributed across `wcAlg`. -/
theorem mixedSmartSimplexPolicy_weights_eq_convex_split {E : Type*} [Fintype E] {n : ℕ}
    (leader : ℕ → (Fin n → Convexity.StdSimplex ℝ E → ℝ) → Convexity.StdSimplex ℝ E)
    (wcAlg : ∀ m : ℕ, Fin m → (Fin m → Convexity.StdSimplex ℝ E → ℝ) →
      Convexity.StdSimplex ℝ E)
    (B : ℝ) (t : Fin n) (ℓ : Fin n → Convexity.StdSimplex ℝ E → ℝ) (e : E) :
    (mixedSmartSimplexPolicy leader wcAlg B t ℓ).weights e =
      (1 - smartSwitchWeight leader B ℓ t) * (leader t.1 ℓ).weights e +
        ∫ u in {u ∈ Set.Icc (0 : ℝ) 1 | smartSwitchTime leader (skiRentalThreshold B u) ℓ ≤ t.1},
          (smartPolicy leader wcAlg (skiRentalThreshold B u) t ℓ).weights e := by
  set S : Set ℝ :=
    {u ∈ Set.Icc (0 : ℝ) 1 | smartSwitchTime leader (skiRentalThreshold B u) ℓ ≤ t.1}
  have hord : S.OrdConnected := by
    refine Set.ordConnected_def.mpr fun u hu v hv w hw ↦
      ⟨⟨hu.1.1.trans hw.1, hw.2.trans hv.1.2⟩, ?_⟩
    rcases le_total 0 B with hB | hB
    · have hvw := smartSwitchTime_mono leader ℓ
        (monotoneOn_skiRentalThreshold hB (hu.1.1.trans hw.1) hv.1.1 hw.2)
      exact hvw.trans hv.2
    · have huw := smartSwitchTime_mono leader ℓ
        (antitoneOn_skiRentalThreshold hB hu.1.1 (hu.1.1.trans hw.1) hw.1)
      exact huw.trans hu.2
  have hS_meas : MeasurableSet S := hord.measurableSet
  have hS_sub : S ⊆ Set.Icc 0 1 := Set.sep_subset (Set.Icc (0 : ℝ) 1) _
  have hInt_Icc : IntegrableOn
      (fun u ↦ (smartPolicy leader wcAlg (skiRentalThreshold B u) t ℓ).weights e)
      (Set.Icc 0 1) volume := by
    have hIoc := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegrable_smartPolicy_weights leader wcAlg B t ℓ e)
    exact (integrableOn_Icc_iff_integrableOn_Ioc' (by simp)).mpr hIoc
  have hsplit : (∫ u in Set.Icc (0 : ℝ) 1,
      (smartPolicy leader wcAlg (skiRentalThreshold B u) t ℓ).weights e) =
      (∫ u in Set.Icc (0 : ℝ) 1 \ S,
        (smartPolicy leader wcAlg (skiRentalThreshold B u) t ℓ).weights e) +
      (∫ u in S, (smartPolicy leader wcAlg (skiRentalThreshold B u) t ℓ).weights e) := by
    rw [← MeasureTheory.setIntegral_union disjoint_sdiff_self_left hS_meas
      (hInt_Icc.mono_set Set.sdiff_subset) (hInt_Icc.mono_set hS_sub),
      Set.sdiff_union_of_subset hS_sub]
  have hcomp_eq : (∫ u in Set.Icc (0 : ℝ) 1 \ S,
      (smartPolicy leader wcAlg (skiRentalThreshold B u) t ℓ).weights e) =
      (1 - smartSwitchWeight leader B ℓ t) * (leader t.1 ℓ).weights e := by
    have hcongr : Set.EqOn
        (fun u ↦ (smartPolicy leader wcAlg (skiRentalThreshold B u) t ℓ).weights e)
        (fun _ ↦ (leader t.1 ℓ).weights e) (Set.Icc 0 1 \ S) := by
      intro u hu
      have hlt : t.1 < smartSwitchTime leader (skiRentalThreshold B u) ℓ := by
        by_contra! hle
        exact hu.2 ⟨hu.1, hle⟩
      dsimp only
      rw [smartPolicy_apply_of_lt leader wcAlg _ hlt]
    rw [MeasureTheory.setIntegral_congr_fun (measurableSet_Icc.diff hS_meas) hcongr,
      MeasureTheory.setIntegral_const, smul_eq_mul,
      measureReal_sdiff hS_sub hS_meas measure_Icc_lt_top.ne,
      Real.volume_real_Icc_of_le zero_le_one, sub_zero, smartSwitchWeight_def]
  rw [mixedSmartSimplexPolicy_weights_apply, intervalIntegral.integral_of_le zero_le_one,
    ← integral_Icc_eq_integral_Ioc, hsplit, hcomp_eq]

/-- `mixedSmartSimplexPolicy` is a causal schedule on `Convexity.StdSimplex ℝ E`. -/
theorem isCausalSchedule_mixedSmartSimplexPolicy {E : Type*} [Fintype E] {n : ℕ}
    {L : Set (Convexity.StdSimplex ℝ E → ℝ)}
    {leader : ℕ → (Fin n → Convexity.StdSimplex ℝ E → ℝ) → Convexity.StdSimplex ℝ E}
    (hL : IsLeaderRule L leader)
    {wcAlg : ∀ m : ℕ, Fin m → (Fin m → Convexity.StdSimplex ℝ E → ℝ) →
      Convexity.StdSimplex ℝ E}
    (hwc : ∀ m, IsCausalSchedule (wcAlg m)) (B : ℝ) :
    IsCausalSchedule (mixedSmartSimplexPolicy leader wcAlg B) := by
  rw [isCausalSchedule_iff]
  intro t ℓ₁ ℓ₂ h
  ext e
  change (mixedSmartSimplexPolicy leader wcAlg B t ℓ₁).weights e =
    (mixedSmartSimplexPolicy leader wcAlg B t ℓ₂).weights e
  rw [mixedSmartSimplexPolicy_weights_apply, mixedSmartSimplexPolicy_weights_apply]
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  have hc := (isCausalSchedule_iff.mp
    (isCausalSchedule_smartPolicy hL hwc (skiRentalThreshold B u))) t ℓ₁ ℓ₂ h
  rw [hc]

/-- Under linear expert losses, the deterministic regret of `mixedSmartSimplexPolicy` equals the
expected regret of randomized SMART over $u \in [0, 1]$. -/
theorem onlineRegret_mixedSmartSimplexPolicy_eq_expected {E : Type*} [Fintype E]
    {n : ℕ}
    (leader : ℕ → (Fin n → Convexity.StdSimplex ℝ E → ℝ) → Convexity.StdSimplex ℝ E)
    (wcAlg : ∀ m : ℕ, Fin m → (Fin m → Convexity.StdSimplex ℝ E → ℝ) →
      Convexity.StdSimplex ℝ E)
    (B : ℝ) {ℓ : Fin n → Convexity.StdSimplex ℝ E → ℝ}
    (hℓ : ∀ i, ℓ i ∈ simplexLinearLosses E) :
    onlineRegret (mixedSmartSimplexPolicy leader wcAlg B) ℓ =
      ∫ u in (0 : ℝ)..1, onlineRegret (smartPolicy leader wcAlg (skiRentalThreshold B u)) ℓ := by
  have hℓ' : ∀ i, ∃ v : E → ℝ, (∀ e, v e ∈ Set.Icc 0 1) ∧ ℓ i = simplexLinearLoss v := hℓ
  choose v hv using hℓ'
  have hℓ_eq : ∀ i, ℓ i = simplexLinearLoss (v i) := fun i ↦ (hv i).2
  have hround_int : ∀ i : Fin n, IntervalIntegrable
      (fun u ↦ ℓ i (smartPolicy leader wcAlg (skiRentalThreshold B u) i ℓ)) volume 0 1 := by
    intro i
    have hrew : (fun u ↦ ℓ i (smartPolicy leader wcAlg (skiRentalThreshold B u) i ℓ)) =
        ∑ e : E, fun u ↦ v i e *
          (smartPolicy leader wcAlg (skiRentalThreshold B u) i ℓ).weights e := by
      ext u
      rw [hℓ_eq i, simplexLinearLoss_def, Finset.sum_apply]
      refine Finset.sum_congr rfl fun e _ ↦ mul_comm _ _
    rw [hrew]
    exact IntervalIntegrable.sum Finset.univ fun e _ ↦
      (intervalIntegrable_smartPolicy_weights leader wcAlg B i ℓ e).const_mul (v i e)
  have hlearn_int : IntervalIntegrable
      (fun u ↦ learnerLoss (smartPolicy leader wcAlg (skiRentalThreshold B u)) ℓ) volume 0 1 := by
    have hrew : (fun u ↦ learnerLoss (smartPolicy leader wcAlg (skiRentalThreshold B u)) ℓ) =
        ∑ i : Fin n, fun u ↦ ℓ i (smartPolicy leader wcAlg (skiRentalThreshold B u) i ℓ) := by
      ext u; simp [learnerLoss_def]
    rw [hrew]
    exact IntervalIntegrable.sum Finset.univ fun i _ ↦ hround_int i
  have hlearn_eq : learnerLoss (mixedSmartSimplexPolicy leader wcAlg B) ℓ =
      ∫ u in (0 : ℝ)..1, learnerLoss (smartPolicy leader wcAlg (skiRentalThreshold B u)) ℓ := by
    rw [learnerLoss_def]
    have hpt : ∀ i : Fin n,
        ℓ i (mixedSmartSimplexPolicy leader wcAlg B i ℓ) =
          ∫ u in (0 : ℝ)..1, ℓ i (smartPolicy leader wcAlg (skiRentalThreshold B u) i ℓ) := by
      intro i
      rw [hℓ_eq i, simplexLinearLoss_def]
      simp_rw [mixedSmartSimplexPolicy_weights_apply, simplexLinearLoss_def]
      have hswap : (∑ e : E, (∫ u in (0 : ℝ)..1,
          (smartPolicy leader wcAlg (skiRentalThreshold B u) i ℓ).weights e) * v i e) =
          ∑ e : E, ∫ u in (0 : ℝ)..1,
            (smartPolicy leader wcAlg (skiRentalThreshold B u) i ℓ).weights e * v i e :=
        Finset.sum_congr rfl fun e _ ↦ (intervalIntegral.integral_mul_const _ _).symm
      rw [hswap, ← intervalIntegral.integral_finsetSum]
      intro e _
      exact (intervalIntegrable_smartPolicy_weights leader wcAlg B i ℓ e).mul_const (v i e)
    simp_rw [hpt, ← intervalIntegral.integral_finsetSum (fun i _ ↦ hround_int i)]
    rfl
  rw [onlineRegret_def, hlearn_eq]
  have hopt_const : optPrefixLoss ℓ n = ∫ _ in (0 : ℝ)..1, optPrefixLoss ℓ n := by
    rw [intervalIntegral.integral_const, sub_zero, one_smul]
  nth_rw 1 [hopt_const]
  rw [← intervalIntegral.integral_sub hlearn_int intervalIntegrable_const]
  rfl

/-- Instance-optimality guarantee for the deterministic convex-mixture policy
`mixedSmartSimplexPolicy` under linear expert losses. -/
theorem onlineRegret_mixedSmartSimplexPolicy_le {E : Type*} [Fintype E] [Nonempty E] {n : ℕ}
    {leader : ℕ → (Fin n → Convexity.StdSimplex ℝ E → ℝ) → Convexity.StdSimplex ℝ E}
    (hL : IsLeaderRule (simplexLinearLosses E) leader)
    {wcAlg : ∀ m : ℕ, Fin m → (Fin m → Convexity.StdSimplex ℝ E → ℝ) →
      Convexity.StdSimplex ℝ E}
    {g : ℕ → ℝ} (hg : Monotone g)
    (hwc : ∀ m ≤ n, ∀ u : Fin m → Convexity.StdSimplex ℝ E → ℝ,
      (∀ i, u i ∈ simplexLinearLosses E) → onlineRegret (wcAlg m) u ≤ g m)
    {ℓ : Fin n → Convexity.StdSimplex ℝ E → ℝ} (hℓ : ∀ i, ℓ i ∈ simplexLinearLosses E) :
    onlineRegret (mixedSmartSimplexPolicy leader wcAlg (g n)) ℓ ≤
      (Real.exp 1 / (Real.exp 1 - 1)) *
        min (onlineRegret (ftlFromLeader leader) ℓ) (g n) + 1 := by
  have : Nonempty (Convexity.StdSimplex ℝ E) := ⟨StdSimplex.single (Classical.arbitrary E)⟩
  have hL_Icc : ∀ f ∈ simplexLinearLosses E, ∀ w, f w ∈ Set.Icc 0 1 := by
    intro f hf w
    have hf' : ∃ v : E → ℝ, (∀ e, v e ∈ Set.Icc 0 1) ∧ f = simplexLinearLoss v := hf
    obtain ⟨v, hv, rfl⟩ := hf'
    exact simplexLinearLoss_mem_Icc hv w
  rw [onlineRegret_mixedSmartSimplexPolicy_eq_expected leader wcAlg (g n) hℓ]
  exact expected_onlineRegret_smartPolicy_rand_le hL hL_Icc hg hwc hℓ

end RandomizedAchievability

/-! ### Yao Minimax Lower Bound for Continuous Ski-Rental -/

section SkiRentalLowerBound

/-- Continuous ski-rental cost with switch (buy) time $x$, horizon $r$, and buy cost $B$:
incurs $x + B$ if $x < r$ and $r$ otherwise. -/
noncomputable def skiRentalCost (B x r : ℝ) : ℝ :=
  if x < r then x + B else r

lemma skiRentalCost_def (B x r : ℝ) :
    skiRentalCost B x r = if x < r then x + B else r := by rfl

private lemma integral_exp_neg_div {B a b : ℝ} :
    ∫ r in a..b, (1 / B) * Real.exp (-r / B) = Real.exp (-a / B) - Real.exp (-b / B) := by
  let F : ℝ → ℝ := fun r ↦ -Real.exp (-r / B)
  have hderiv : ∀ r ∈ Set.uIcc a b, HasDerivAt F ((1 / B) * Real.exp (-r / B)) r := by
    intro r _
    have h1 : HasDerivAt (fun t ↦ -t / B) (-1 / B) r := by
      simpa using (hasDerivAt_id r).neg.div_const B
    convert h1.exp.neg using 1
    ring
  have hint : IntervalIntegrable (fun r ↦ (1 / B) * Real.exp (-r / B)) volume a b :=
    (continuous_const.mul (Real.continuous_exp.comp
      (continuous_neg.div_const B))).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [F]
  ring

private lemma integral_mul_exp_neg_div {B a b : ℝ} (hB : 0 < B) :
    ∫ r in a..b, r * ((1 / B) * Real.exp (-r / B)) =
      (a + B) * Real.exp (-a / B) - (b + B) * Real.exp (-b / B) := by
  let F : ℝ → ℝ := fun r ↦ -(r + B) * Real.exp (-r / B)
  have hderiv : ∀ r ∈ Set.uIcc a b, HasDerivAt F (r * ((1 / B) * Real.exp (-r / B))) r := by
    intro r _
    have h1 : HasDerivAt (fun t ↦ -(t + B)) (-1) r := ((hasDerivAt_id r).add_const B).neg
    have h2 : HasDerivAt (fun t ↦ Real.exp (-t / B)) (Real.exp (-r / B) * (-1 / B)) r :=
      ((hasDerivAt_id r).neg.div_const B).exp
    convert h1.mul h2 using 1
    field_simp [hB.ne']
    ring
  have hint : IntervalIntegrable (fun r ↦ r * ((1 / B) * Real.exp (-r / B))) volume a b :=
    (continuous_id.mul (continuous_const.mul
      (Real.continuous_exp.comp (continuous_neg.div_const B)))).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [F]
  ring

private lemma skiRental_dual_pointwise {B x : ℝ} (hB : 0 < B) (hx : 0 ≤ x) :
    B ≤ (∫ r in (0 : ℝ)..B, skiRentalCost B x r * ((1 / B) * Real.exp (-r / B))) +
      Real.exp (-1) * skiRentalCost B x (2 * B) := by
  set w : ℝ → ℝ := fun r ↦ (1 / B) * Real.exp (-r / B)
  have hw_cont : Continuous w :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_neg.div_const B))
  rcases lt_or_ge x B with hxB | hBx
  · have hint1 : IntervalIntegrable (fun r ↦ skiRentalCost B x r * w r) volume 0 x := by
      refine (Continuous.intervalIntegrable (continuous_id.mul hw_cont) 0 x).congr_uIoo ?_
      intro r hr
      rw [Set.uIoo_of_le hx] at hr
      simp [skiRentalCost_def, not_lt.mpr hr.2.le]
    have hint2 : IntervalIntegrable (fun r ↦ skiRentalCost B x r * w r) volume x B := by
      refine (Continuous.intervalIntegrable
        ((continuous_const (y := x + B)).mul hw_cont) x B).congr_uIoo ?_
      intro r hr
      rw [Set.uIoo_of_le hxB.le] at hr
      simp [skiRentalCost_def, hr.1]
    have hsplit : (∫ r in (0 : ℝ)..B, skiRentalCost B x r * w r) =
        (∫ r in (0 : ℝ)..x, r * w r) + ∫ r in x..B, (x + B) * w r := by
      rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
      congr 1
      · refine intervalIntegral.integral_congr_Ioo_of_le hx fun r hr ↦ ?_
        simp [skiRentalCost_def, not_lt.mpr hr.2.le]
      · refine intervalIntegral.integral_congr_Ioo_of_le hxB.le fun r hr ↦ ?_
        simp [skiRentalCost_def, hr.1]
    have h1 : ∫ r in (0 : ℝ)..x, r * w r = B - (x + B) * Real.exp (-x / B) := by
      rw [integral_mul_exp_neg_div hB, zero_add, neg_zero, zero_div, Real.exp_zero, mul_one]
    have h2 : ∫ r in x..B, (x + B) * w r = (x + B) * (Real.exp (-x / B) - Real.exp (-1)) := by
      rw [intervalIntegral.integral_const_mul, integral_exp_neg_div,
        show -B / B = -1 by field_simp [hB.ne']]
    have h2B : skiRentalCost B x (2 * B) = x + B := by
      rw [skiRentalCost_def]
      exact ite_eq_left_iff.mpr fun h ↦ False.elim (h (by linarith))
    rw [hsplit, h1, h2, h2B]
    linarith
  · have hIoc : (∫ r in (0 : ℝ)..B, skiRentalCost B x r * w r) = ∫ r in (0 : ℝ)..B, r * w r := by
      refine intervalIntegral.integral_congr_Ioo_of_le hB.le fun r hr ↦ ?_
      simp [skiRentalCost_def, not_lt.mpr (hr.2.le.trans hBx)]
    have h0B : ∫ r in (0 : ℝ)..B, r * w r = B - 2 * B * Real.exp (-1) := by
      rw [integral_mul_exp_neg_div hB, zero_add, neg_zero, zero_div, Real.exp_zero, mul_one,
        show -B / B = -1 by field_simp [hB.ne']]
      ring
    rw [hIoc, h0B, skiRentalCost_def]
    split_ifs with hlt
    · have hexp_nn : 0 ≤ Real.exp (-1) := (Real.exp_pos (-1)).le
      nlinarith
    · linarith

/-- **Yao Minimax Optimality for Continuous Ski-Rental**: any randomized algorithm on
$[0, \infty)$ achieving competitive ratio $\gamma$ against all positive horizons $r > 0$
satisfies $\gamma \ge \frac{e}{e - 1}$. -/
theorem skiRental_competitive_ratio_ge_exp_div {B : ℝ} (hB : 0 < B)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (hν : ν (Set.Ici 0) = 1) {γ : ℝ}
    (hbound : ∀ r > 0, Integrable (fun x ↦ skiRentalCost B x r) ν ∧
      ∫ x, skiRentalCost B x r ∂ν ≤ γ * min r B) :
    Real.exp 1 / (Real.exp 1 - 1) ≤ γ := by
  have hae_nonneg : ∀ᵐ x ∂ν, 0 ≤ x := by
    refine mem_ae_iff.mpr ?_
    change ν (Set.Ici (0 : ℝ))ᶜ = 0
    rw [measure_compl measurableSet_Ici (measure_ne_top _ _), measure_univ, hν, tsub_self]
  set μB : Measure ℝ := volume.restrict (Set.Ioc 0 B)
  have hμB_fin : IsFiniteMeasure μB := ⟨by simp [μB]⟩
  set w : ℝ → ℝ := fun r ↦ (1 / B) * Real.exp (-r / B)
  have hprod_int : Integrable (fun p : ℝ × ℝ ↦ skiRentalCost B p.1 p.2 * w p.2) (ν.prod μB) := by
    have hmeas : Measurable (fun p : ℝ × ℝ ↦ skiRentalCost B p.1 p.2 * w p.2) :=
      (Measurable.ite (isOpen_lt continuous_fst continuous_snd).measurableSet
        (measurable_fst.add measurable_const) measurable_snd).mul
        (measurable_const.mul (Real.continuous_exp.measurable.comp
          (measurable_snd.neg.div_const B)))
    refine Integrable.of_bound hmeas.aestronglyMeasurable 2 ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hae_nonneg,
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)] with p hp1 hp2
    have hw_nn : 0 ≤ w p.2 := mul_nonneg (by positivity) (Real.exp_pos _).le
    have hw_le : w p.2 ≤ 1 / B := mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hp2.1.le) hB.le))
    have hc_nn : 0 ≤ skiRentalCost B p.1 p.2 := by
      rw [skiRentalCost_def]; split_ifs <;> linarith [hp2.1]
    have hc_le : skiRentalCost B p.1 p.2 ≤ 2 * B := by
      rw [skiRentalCost_def]; split_ifs <;> linarith [hp2.2]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hc_nn, abs_of_nonneg hw_nn]
    calc skiRentalCost B p.1 p.2 * w p.2 ≤ (2 * B) * (1 / B) :=
          mul_le_mul hc_le hw_le hw_nn (by positivity)
      _ = 2 := by field_simp [hB.ne']
  have hswap := MeasureTheory.integral_integral_swap
    (f := fun x r ↦ skiRentalCost B x r * w r) hprod_int
  have hL_ae : ∀ᵐ x ∂ν, B ≤ (∫ r in Set.Ioc 0 B, skiRentalCost B x r * w r) +
      Real.exp (-1) * skiRentalCost B x (2 * B) := hae_nonneg.mono fun x hx ↦ by
    have hpt := skiRental_dual_pointwise hB hx
    rwa [intervalIntegral.integral_of_le hB.le] at hpt
  have hR_int : Integrable (fun x ↦ ∫ r in Set.Ioc 0 B, skiRentalCost B x r * w r) ν :=
    hprod_int.integral_prod_left
  have h2B_int : Integrable (fun x ↦ Real.exp (-1) * skiRentalCost B x (2 * B)) ν :=
    (hbound (2 * B) (by positivity)).1.const_mul (Real.exp (-1))
  have hB_le : B ≤ (∫ x, (∫ r in Set.Ioc 0 B, skiRentalCost B x r * w r) ∂ν) +
      Real.exp (-1) * ∫ x, skiRentalCost B x (2 * B) ∂ν := by
    calc B = ∫ _ : ℝ, B ∂ν := by simp
      _ ≤ ∫ x, ((∫ r in Set.Ioc 0 B, skiRentalCost B x r * w r) +
            Real.exp (-1) * skiRentalCost B x (2 * B)) ∂ν :=
          integral_mono_ae (integrable_const B) (hR_int.add h2B_int) hL_ae
      _ = (∫ x, (∫ r in Set.Ioc 0 B, skiRentalCost B x r * w r) ∂ν) +
            Real.exp (-1) * ∫ x, skiRentalCost B x (2 * B) ∂ν := by
          rw [integral_add hR_int h2B_int, integral_const_mul]
  have hswap_eq : (∫ x, (∫ r in Set.Ioc 0 B, skiRentalCost B x r * w r) ∂ν) =
      ∫ r in Set.Ioc 0 B, (∫ x, skiRentalCost B x r ∂ν) * w r := by
    rw [hswap]; exact setIntegral_congr_fun measurableSet_Ioc fun r _ ↦ integral_mul_const _ _
  have hIoc_le : (∫ r in Set.Ioc 0 B, (∫ x, skiRentalCost B x r ∂ν) * w r) ≤
      ∫ r in Set.Ioc 0 B, (γ * r) * w r := by
    have hint1 : IntegrableOn (fun r ↦ (∫ x, skiRentalCost B x r ∂ν) * w r)
        (Set.Ioc 0 B) volume :=
      (hprod_int.integral_prod_right).congr
        (Filter.Eventually.of_forall fun r ↦ by dsimp only; exact integral_mul_const _ _)
    have hint2 : IntegrableOn (fun r ↦ (γ * r) * w r) (Set.Ioc 0 B) volume :=
      (((continuous_const.mul continuous_id).mul (continuous_const.mul
        (Real.continuous_exp.comp (continuous_neg.div_const B)))).integrableOn_Icc).mono_set
        Set.Ioc_subset_Icc_self
    refine setIntegral_mono_on hint1 hint2 measurableSet_Ioc fun r hr ↦ ?_
    have hbr := (hbound r hr.1).2; rw [min_eq_left hr.2] at hbr
    exact mul_le_mul_of_nonneg_right hbr (mul_nonneg (by positivity) (Real.exp_pos _).le)
  have hIoc_val : ∫ r in Set.Ioc 0 B, (γ * r) * w r = γ * (B - 2 * B * Real.exp (-1)) := by
    have hrw : (fun r ↦ (γ * r) * w r) = fun r ↦ γ * (r * w r) := funext fun r ↦ by ring
    rw [hrw, MeasureTheory.integral_const_mul, ← intervalIntegral.integral_of_le hB.le,
      integral_mul_exp_neg_div hB, zero_add, neg_zero, zero_div, Real.exp_zero, mul_one,
      show -B / B = -1 by field_simp [hB.ne']]
    ring
  have h2B_le : Real.exp (-1) * ∫ x, skiRentalCost B x (2 * B) ∂ν ≤ Real.exp (-1) * (γ * B) := by
    have hbr := (hbound (2 * B) (by positivity)).2; rw [min_eq_right (by linarith)] at hbr
    exact mul_le_mul_of_nonneg_left hbr (Real.exp_pos (-1)).le
  have hfinal : B ≤ γ * B * (1 - Real.exp (-1)) := by
    calc B ≤ (∫ r in Set.Ioc 0 B, (∫ x, skiRentalCost B x r ∂ν) * w r) +
          Real.exp (-1) * ∫ x, skiRentalCost B x (2 * B) ∂ν := by rwa [← hswap_eq]
      _ ≤ γ * (B - 2 * B * Real.exp (-1)) + Real.exp (-1) * (γ * B) := by
          linarith [hIoc_le, hIoc_val, h2B_le]
      _ = γ * B * (1 - Real.exp (-1)) := by ring
  have hexp_pos : 0 < Real.exp 1 - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr zero_lt_one)
  have h1m_eq : 1 - Real.exp (-1) = (Real.exp 1 - 1) / Real.exp 1 := by
    rw [Real.exp_neg]; field_simp [(Real.exp_pos 1).ne']
  rw [h1m_eq] at hfinal
  have h1m_pos : 0 < B * ((Real.exp 1 - 1) / Real.exp 1) := by positivity
  have hdiv : B / (B * ((Real.exp 1 - 1) / Real.exp 1)) ≤ γ := by
    rw [div_le_iff₀ h1m_pos]; linarith [hfinal]
  rwa [show B / (B * ((Real.exp 1 - 1) / Real.exp 1)) = Real.exp 1 / (Real.exp 1 - 1) by
    field_simp [hB.ne', hexp_pos.ne', (Real.exp_pos 1).ne']] at hdiv

end SkiRentalLowerBound

end Papers.arxiv_2402_17720
