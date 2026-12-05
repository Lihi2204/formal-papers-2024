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

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2402_17720.SkiRentalAchievability

import all Papers.arxiv_2402_17720.Defs
import all Papers.arxiv_2402_17720.SkiRentalAchievability

/-!
# Epoch Alternation, Known Small-Loss SMART, and Doubling SMART Meta-Policies

This module formalizes the deterministic worst-case-bound instance-optimality wrapper for SMART,
the known-$L^*$ randomized $e / (e - 1)$ small-loss SMART bound, the epoch-alternating regret
decomposition, and the regret-monitored and loss-monitored doubling small-loss SMART meta-policies
of Siddhartha Banerjee, Alankrita Bhatt, and Christina Lee Yu, *The SMART approach to
instance-optimal online learning* (`arXiv:2402.17720v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2402_17720.isWCInstanceOptimal_smartPolicy_det`: deterministic worst-case-bound
  instance optimality with ratio $2 + 1 / g(n)$.
- `Papers.arxiv_2402_17720.subIntervalLearnerLoss`,
  `Papers.arxiv_2402_17720.subIntervalOptLoss`,
  `Papers.arxiv_2402_17720.subLossSeq`, `Papers.arxiv_2402_17720.subIntervalRegret`,
  `Papers.arxiv_2402_17720.IsAnytimePolicy`: sub-interval losses, sub-interval regret, and
  anytime causal policies.
- `Papers.arxiv_2402_17720.alternating_ftl_wc_regret_le_refined`,
  `Papers.arxiv_2402_17720.alternating_ftl_wc_regret_le`: sharp and general epoch-alternating
  regret decompositions.
- `Papers.arxiv_2402_17720.bestExpertLoss`,
  `Papers.arxiv_2402_17720.expected_onlineRegret_smartPolicy_known_small_loss_le`: best expert
  cumulative loss $L^*$ and randomized $e / (e - 1)$ small-loss bound for known upper bound on
  $L^*$.
- `Papers.arxiv_2402_17720.smallLossEpochBound`,
  `Papers.arxiv_2402_17720.smallLossSmartRegretPolicy`,
  `Papers.arxiv_2402_17720.isCausalSchedule_smallLossSmartRegretPolicy`,
  `Papers.arxiv_2402_17720.smallLossSmartLossPolicy`,
  `Papers.arxiv_2402_17720.isCausalSchedule_smallLossSmartLossPolicy`: doubling small-loss SMART
  meta-policies and their causality.

## Source correspondence (`arXiv:2402.17720v1`)

- `twoapprox_arxiv.tex`:
  `Papers.arxiv_2402_17720.isWCInstanceOptimal_smartPolicy_det`.
- `appendix_arxiv.tex`:
  `Papers.arxiv_2402_17720.alternating_ftl_wc_regret_le_refined`,
  `Papers.arxiv_2402_17720.alternating_ftl_wc_regret_le`.
- `extensions_arxiv.tex` (known-$L^*$ remark and `\label{alg:smallLossSMART}`):
  `Papers.arxiv_2402_17720.expected_onlineRegret_smartPolicy_known_small_loss_le`,
  `Papers.arxiv_2402_17720.smallLossSmartRegretPolicy`,
  `Papers.arxiv_2402_17720.smallLossSmartLossPolicy`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_17720

open scoped BigOperators
open Convexity Finset MeasureTheory ProbabilityTheory

/-! ### Deterministic Worst-Case Instance Optimality of SMART -/

section DeterministicWCInstanceOpt

variable {A : Type*}

/-- Deterministic worst-case-bound instance optimality of `smartPolicy`: whenever `g` is a
monotone worst-case regret bound for `wcAlg` with $g(n) > 0$, `smartPolicy` at threshold $g(n)$
achieves `IsWCInstanceOptimal` with competitive ratio $2 + 1 / g(n)$. -/
theorem isWCInstanceOptimal_smartPolicy_det {n : ℕ} [Nonempty A] {L : Set (A → ℝ)}
    {leader : ℕ → (Fin n → A → ℝ) → A} (hL : IsLeaderRule L leader)
    (hL_Icc : ∀ f ∈ L, ∀ a, f a ∈ Set.Icc 0 1)
    {wcAlg : ∀ m : ℕ, Fin m → (Fin m → A → ℝ) → A} {g : ℕ → ℝ} (hg : Monotone g)
    (hgn : 0 < g n)
    (hwc : ∀ m ≤ n, ∀ u : Fin m → A → ℝ, (∀ i, u i ∈ L) → onlineRegret (wcAlg m) u ≤ g m) :
    IsWCInstanceOptimal L (ftlFromLeader leader) (smartPolicy leader wcAlg (g n)) (g n)
      (2 + 1 / g n) := by
  have hinv_pos : 0 < 1 / g n := div_pos one_pos hgn
  rw [isWCInstanceOptimal_iff]
  refine ⟨by linarith, fun ℓ hℓ ↦ ?_⟩
  set r := onlineRegret (ftlFromLeader leader) ℓ
  have hr_nn : 0 ≤ r := onlineRegret_ftlFromLeader_nonneg hL hℓ
  rcases le_or_gt r (g n) with hle | hlt
  · rw [onlineRegret_smartPolicy_of_le_threshold hL wcAlg hℓ hle, min_eq_left hle]
    nlinarith
  · have hdet := onlineRegret_smartPolicy_det_le hL hL_Icc hg hwc hℓ
    rw [min_eq_right hlt.le] at hdet ⊢
    have heq : (2 + 1 / g n) * g n = 2 * g n + 1 := by
      field_simp [hgn.ne']
    linarith

end DeterministicWCInstanceOpt

/-! ### Sub-Interval Losses, Anytime Policies, and Alternating Epoch Regret Decomposition -/

section AlternatingRegret

variable {A : Type*}

/-- Sub-interval learner loss $\sum_{t_1 \le t < t_2} \ell_t(a_t)$ on
$[t_1, t_2) \cap \{0, \dots, n - 1\}$. -/
def subIntervalLearnerLoss {n : ℕ} (alg : Fin n → (Fin n → A → ℝ) → A)
    (ℓ : Fin n → A → ℝ) (t₁ t₂ : ℕ) : ℝ :=
  ∑ t : Fin n with t₁ ≤ t.1 ∧ t.1 < t₂, ℓ t (alg t ℓ)

lemma subIntervalLearnerLoss_def {n : ℕ} (alg : Fin n → (Fin n → A → ℝ) → A)
    (ℓ : Fin n → A → ℝ) (t₁ t₂ : ℕ) :
    subIntervalLearnerLoss alg ℓ t₁ t₂ =
      ∑ t : Fin n with t₁ ≤ t.1 ∧ t.1 < t₂, ℓ t (alg t ℓ) := by rfl

private lemma filter_Ico_eq_empty {n t₁ t₂ : ℕ} (h : t₂ ≤ t₁) :
    ({t : Fin n | t₁ ≤ t.1 ∧ t.1 < t₂} : Finset (Fin n)) = ∅ := by
  ext t
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
  omega

@[simp]
lemma subIntervalLearnerLoss_of_le {n : ℕ} (alg : Fin n → (Fin n → A → ℝ) → A)
    (ℓ : Fin n → A → ℝ) {t₁ t₂ : ℕ} (h : t₂ ≤ t₁) :
    subIntervalLearnerLoss alg ℓ t₁ t₂ = 0 := by
  rw [subIntervalLearnerLoss_def, filter_Ico_eq_empty h, Finset.sum_empty]

/-- Sub-interval hindsight optimal loss $\inf_{a \in A} \sum_{t_1 \le t < t_2} \ell_t(a)$ on
$[t_1, t_2) \cap \{0, \dots, n - 1\}$. -/
noncomputable def subIntervalOptLoss {n : ℕ} (ℓ : Fin n → A → ℝ) (t₁ t₂ : ℕ) : ℝ :=
  ⨅ a : A, ∑ t : Fin n with t₁ ≤ t.1 ∧ t.1 < t₂, ℓ t a

lemma subIntervalOptLoss_def {n : ℕ} (ℓ : Fin n → A → ℝ) (t₁ t₂ : ℕ) :
    subIntervalOptLoss ℓ t₁ t₂ =
      ⨅ a : A, ∑ t : Fin n with t₁ ≤ t.1 ∧ t.1 < t₂, ℓ t a := by rfl

@[simp]
lemma subIntervalOptLoss_of_le [Nonempty A] {n : ℕ} (ℓ : Fin n → A → ℝ)
    {t₁ t₂ : ℕ} (h : t₂ ≤ t₁) : subIntervalOptLoss ℓ t₁ t₂ = 0 := by
  simp [subIntervalOptLoss_def, filter_Ico_eq_empty h]

/-- Contiguous sub-sequence $(\ell_{t_1 + i})_{0 \le i < \min(t_2, n) - t_1}$ on $[t_1, t_2)$. -/
def subLossSeq {n : ℕ} (ℓ : Fin n → A → ℝ) (t₁ t₂ : ℕ) : Fin (min t₂ n - t₁) → A → ℝ :=
  fun i ↦ ℓ ⟨t₁ + i.1, by have hi := i.2; omega⟩

lemma subLossSeq_def {n : ℕ} (ℓ : Fin n → A → ℝ) (t₁ t₂ : ℕ) :
    subLossSeq ℓ t₁ t₂ = fun i ↦ ℓ ⟨t₁ + i.1, by have hi := i.2; omega⟩ := by rfl

@[simp]
lemma subLossSeq_apply {n : ℕ} (ℓ : Fin n → A → ℝ) (t₁ t₂ : ℕ) (i : Fin (min t₂ n - t₁)) :
    subLossSeq ℓ t₁ t₂ i = ℓ ⟨t₁ + i.1, by have hi := i.2; omega⟩ := by rfl

/-- Sub-interval regret $\mathrm{Reg}(\mathrm{wcAlg}, \ell_{t_1}^{t_2 - 1})$ on
$[t_1, t_2) \cap \{0, \dots, n - 1\}$. -/
noncomputable def subIntervalRegret {n : ℕ} (wcAlg : ∀ k : ℕ, Fin k → (Fin k → A → ℝ) → A)
    (ℓ : Fin n → A → ℝ) (t₁ t₂ : ℕ) : ℝ :=
  onlineRegret (wcAlg (min t₂ n - t₁)) (subLossSeq ℓ t₁ t₂)

lemma subIntervalRegret_def {n : ℕ} (wcAlg : ∀ k : ℕ, Fin k → (Fin k → A → ℝ) → A)
    (ℓ : Fin n → A → ℝ) (t₁ t₂ : ℕ) :
    subIntervalRegret wcAlg ℓ t₁ t₂ =
      onlineRegret (wcAlg (min t₂ n - t₁)) (subLossSeq ℓ t₁ t₂) := by rfl

@[simp]
lemma subIntervalRegret_of_le [Nonempty A] (wcAlg : ∀ k : ℕ, Fin k → (Fin k → A → ℝ) → A)
    {n : ℕ} (ℓ : Fin n → A → ℝ) {t₁ t₂ : ℕ} (h : t₂ ≤ t₁) :
    subIntervalRegret wcAlg ℓ t₁ t₂ = 0 := by
  have : IsEmpty (Fin (min t₂ n - t₁)) := ⟨fun i ↦ by have := i.2; omega⟩
  rw [subIntervalRegret_def, onlineRegret_def, learnerLoss_def, optPrefixLoss_def]
  simp

/-- A horizon-indexed policy family `alg` is an *anytime causal policy* if its decision at round
`t` depends only on past losses at rounds `< t` and is independent of the horizon `k > t`. -/
def IsAnytimePolicy (alg : ∀ k : ℕ, Fin k → (Fin k → A → ℝ) → A) : Prop :=
  ∀ (k₁ k₂ t : ℕ) (h₁ : t < k₁) (h₂ : t < k₂) (ℓ₁ : Fin k₁ → A → ℝ) (ℓ₂ : Fin k₂ → A → ℝ),
    (∀ (s : ℕ) (hs₁ : s < k₁) (hs₂ : s < k₂), s < t → ℓ₁ ⟨s, hs₁⟩ = ℓ₂ ⟨s, hs₂⟩) →
    alg k₁ ⟨t, h₁⟩ ℓ₁ = alg k₂ ⟨t, h₂⟩ ℓ₂

lemma isAnytimePolicy_def (alg : ∀ k : ℕ, Fin k → (Fin k → A → ℝ) → A) :
    IsAnytimePolicy alg =
      (∀ (k₁ k₂ t : ℕ) (h₁ : t < k₁) (h₂ : t < k₂)
        (ℓ₁ : Fin k₁ → A → ℝ) (ℓ₂ : Fin k₂ → A → ℝ),
        (∀ (s : ℕ) (hs₁ : s < k₁) (hs₂ : s < k₂), s < t → ℓ₁ ⟨s, hs₁⟩ = ℓ₂ ⟨s, hs₂⟩) →
        alg k₁ ⟨t, h₁⟩ ℓ₁ = alg k₂ ⟨t, h₂⟩ ℓ₂) := by rfl

lemma isCausalSchedule_of_isAnytimePolicy
    {alg : ∀ k : ℕ, Fin k → (Fin k → A → ℝ) → A} (halg : IsAnytimePolicy alg) (k : ℕ) :
    IsCausalSchedule (alg k) := by
  rw [isCausalSchedule_iff]
  exact fun t ℓ₁ ℓ₂ h ↦ halg k k t.1 t.2 t.2 ℓ₁ ℓ₂ fun s hs₁ _ hst ↦ h ⟨s, hs₁⟩ hst

lemma subIntervalRegret_congr (wcAlg : ∀ k : ℕ, Fin k → (Fin k → A → ℝ) → A)
    {n : ℕ} {ℓ₁ ℓ₂ : Fin n → A → ℝ} {t₁ t₂ : ℕ}
    (h : ∀ i : Fin n, i.1 < t₂ → ℓ₁ i = ℓ₂ i) :
    subIntervalRegret wcAlg ℓ₁ t₁ t₂ = subIntervalRegret wcAlg ℓ₂ t₁ t₂ := by
  have hseq : subLossSeq ℓ₁ t₁ t₂ = subLossSeq ℓ₂ t₁ t₂ := by
    ext i a
    exact congrFun (h ⟨t₁ + i.1, by have := i.2; omega⟩ (by dsimp; have := i.2; omega)) a
  simp only [subIntervalRegret_def, hseq]

private lemma sum_subInterval_eq_sum_fin {n : ℕ} (f : Fin n → ℝ) {t₁ t₂ : ℕ}
    (h₁₂ : t₁ ≤ t₂) (h₂ : t₂ ≤ n) :
    (∑ i : Fin (min t₂ n - t₁), f ⟨t₁ + i.1, by have := i.2; omega⟩) =
      ∑ t : Fin n with t₁ ≤ t.1 ∧ t.1 < t₂, f t := by
  have hmin : min t₂ n = t₂ := Nat.min_eq_left h₂
  refine Finset.sum_bij (fun i _ ↦ ⟨t₁ + i.1, by have := i.2; omega⟩)
    (fun i _ ↦ by
      have hi : i.1 < min t₂ n - t₁ := i.2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega)
    (fun _ _ _ _ h ↦ Fin.ext (by have := Fin.mk.inj h; omega))
    (fun t ht ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
      exact ⟨⟨t.1 - t₁, by rw [hmin]; omega⟩, Finset.mem_univ _,
        Fin.ext (Nat.add_sub_of_le ht.1)⟩)
    (fun _ _ ↦ rfl)

private lemma optPrefixLoss_subLossSeq_eq {n : ℕ} (ℓ : Fin n → A → ℝ)
    {t₁ t₂ : ℕ} (h₁₂ : t₁ ≤ t₂) (h₂ : t₂ ≤ n) :
    optPrefixLoss (subLossSeq ℓ t₁ t₂) (min t₂ n - t₁) = subIntervalOptLoss ℓ t₁ t₂ := by
  rw [optPrefixLoss_def, subIntervalOptLoss_def]
  congr 1; ext a
  simp only [prefixLoss_self, subLossSeq_apply]
  exact sum_subInterval_eq_sum_fin (fun t ↦ ℓ t a) h₁₂ h₂

private lemma optPrefixLoss_add_subIntervalOptLoss_le [Nonempty A] {n : ℕ}
    (ℓ : Fin n → A → ℝ) (hℓ_nn : ∀ i a, 0 ≤ ℓ i a) {t₁ t₂ : ℕ} (h₁₂ : t₁ ≤ t₂) :
    optPrefixLoss ℓ t₁ + subIntervalOptLoss ℓ t₁ t₂ ≤ optPrefixLoss ℓ t₂ := by
  rw [optPrefixLoss_def, subIntervalOptLoss_def, optPrefixLoss_def]
  refine le_ciInf fun a ↦ ?_
  have h1 := ciInf_le (bddBelow_range_prefixLoss hℓ_nn t₁) a
  have h2 := ciInf_le (⟨0, by rintro _ ⟨b, rfl⟩; exact Finset.sum_nonneg fun _ _ ↦ hℓ_nn _ _⟩ :
    BddBelow (Set.range fun b : A ↦ ∑ t : Fin n with t₁ ≤ t.1 ∧ t.1 < t₂, ℓ t b)) a
  have hpart : prefixLoss ℓ t₂ a =
      prefixLoss ℓ t₁ a + ∑ t : Fin n with t₁ ≤ t.1 ∧ t.1 < t₂, ℓ t a := by
    simp only [prefixLoss_def]
    have hun : ({i : Fin n | i.1 < t₂} : Finset (Fin n)) =
        ({i : Fin n | i.1 < t₁} : Finset (Fin n)) ∪
        ({i : Fin n | t₁ ≤ i.1 ∧ i.1 < t₂} : Finset (Fin n)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      omega
    rw [hun, Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ _ _ ↦ by omega)]
  linarith

private lemma subIntervalRegret_eq_sub {n : ℕ}
    (alg : Fin n → (Fin n → A → ℝ) → A) (wcAlg : ∀ k : ℕ, Fin k → (Fin k → A → ℝ) → A)
    (ℓ : Fin n → A → ℝ) {t₁ t₂ : ℕ} (h₁₂ : t₁ ≤ t₂) (h₂ : t₂ ≤ n)
    (hwc : ∀ t : Fin n, t₁ ≤ t.1 → t.1 < t₂ → ∀ ht : t.1 - t₁ < min t₂ n - t₁,
      alg t ℓ = wcAlg (min t₂ n - t₁) ⟨t.1 - t₁, ht⟩ (subLossSeq ℓ t₁ t₂)) :
    subIntervalLearnerLoss alg ℓ t₁ t₂ - subIntervalOptLoss ℓ t₁ t₂ =
      subIntervalRegret wcAlg ℓ t₁ t₂ := by
  rw [subIntervalRegret_def, onlineRegret_def, optPrefixLoss_subLossSeq_eq ℓ h₁₂ h₂,
    subIntervalLearnerLoss_def, learnerLoss_def]
  congr 1
  rw [← sum_subInterval_eq_sum_fin (fun t ↦ ℓ t (alg t ℓ)) h₁₂ h₂]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi : i.1 < min t₂ n - t₁ := i.2
  have ht_lt : t₁ + i.1 < t₂ := by omega
  have hsub_lt : (t₁ + i.1) - t₁ < min t₂ n - t₁ := by rw [Nat.add_sub_cancel_left]; exact hi
  rw [hwc ⟨t₁ + i.1, ht_lt.trans_le h₂⟩ (Nat.le_add_right _ _) ht_lt hsub_lt, subLossSeq_apply]
  congr 2
  exact Fin.ext (Nat.add_sub_cancel_left t₁ i.1)

private lemma subIntervalLearnerLoss_ftl_sub_opt {n : ℕ} {L : Set (A → ℝ)}
    {leader : ℕ → (Fin n → A → ℝ) → A} (hL : IsLeaderRule L leader)
    (alg : Fin n → (Fin n → A → ℝ) → A) {ℓ : Fin n → A → ℝ} (hℓ : ∀ i, ℓ i ∈ L)
    {a b : ℕ} (hab : a ≤ b) (hbn : b ≤ n)
    (hftl : ∀ t : Fin n, a ≤ t.1 → t.1 < b → alg t ℓ = leader t.1 ℓ) :
    subIntervalLearnerLoss alg ℓ a b - (optPrefixLoss ℓ b - optPrefixLoss ℓ a) =
      ftlIntervalTrace leader ℓ a b := by
  have hloss : (∑ i ∈ Finset.Ico a b,
      (prefixLoss ℓ (i + 1) (leader i ℓ) - prefixLoss ℓ i (leader i ℓ))) =
      subIntervalLearnerLoss alg ℓ a b := by
    rw [subIntervalLearnerLoss_def]
    refine Finset.sum_bij (fun i hi ↦ ⟨i, (Finset.mem_Ico.mp hi).2.trans_le hbn⟩)
      (fun _ hi ↦ by simp [Finset.mem_Ico.mp hi]) (fun _ _ _ _ h ↦ Fin.mk.inj h)
      (fun t ht ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
        exact ⟨t.1, Finset.mem_Ico.mpr ht, Fin.eta t _⟩)
      (fun i hi ↦ by
        have hhi := Finset.mem_Ico.mp hi
        have hin : i < n := hhi.2.trans_le hbn
        rw [prefixLoss_succ_of_lt ℓ hin (leader i ℓ), hftl ⟨i, hin⟩ hhi.1 hhi.2]
        ring)
  have htel : ∀ c, a ≤ c → ∑ i ∈ Finset.Ico a c,
      (prefixLoss ℓ (i + 1) (leader (i + 1) ℓ) - prefixLoss ℓ i (leader i ℓ)) =
      prefixLoss ℓ c (leader c ℓ) - prefixLoss ℓ a (leader a ℓ) := fun c hac ↦ by
    induction hac with
    | refl => simp
    | @step m hm ih => rw [Finset.sum_Ico_succ_top hm, ih]; ring
  have hsplit : ∑ i ∈ Finset.Ico a b,
      (prefixLoss ℓ (i + 1) (leader i ℓ) - prefixLoss ℓ i (leader i ℓ)) =
      ftlIntervalTrace leader ℓ a b + ∑ i ∈ Finset.Ico a b,
        (prefixLoss ℓ (i + 1) (leader (i + 1) ℓ) - prefixLoss ℓ i (leader i ℓ)) := by
    rw [ftlIntervalTrace_def, Nat.min_eq_left hbn, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  linarith [htel b hab,
    optPrefixLoss_eq_of_isMin ((isLeaderRule_def L leader).mp hL |>.2 a ℓ hℓ),
    optPrefixLoss_eq_of_isMin ((isLeaderRule_def L leader).mp hL |>.2 b ℓ hℓ)]

private lemma subIntervalLearnerLoss_split {n : ℕ}
    (alg : Fin n → (Fin n → A → ℝ) → A) (ℓ : Fin n → A → ℝ)
    {a m b : ℕ} (ham : a ≤ m) (hmb : m ≤ b) :
    subIntervalLearnerLoss alg ℓ a b =
      subIntervalLearnerLoss alg ℓ a m + subIntervalLearnerLoss alg ℓ m b := by
  simp only [subIntervalLearnerLoss_def]
  have hun : ({t : Fin n | a ≤ t.1 ∧ t.1 < b} : Finset (Fin n)) =
      ({t : Fin n | a ≤ t.1 ∧ t.1 < m} : Finset (Fin n)) ∪
      ({t : Fin n | m ≤ t.1 ∧ t.1 < b} : Finset (Fin n)) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    omega
  rw [hun, Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ _ _ ↦ by omega)]

private lemma subIntervalLearnerLoss_epoch_sub_le [Nonempty A] {n : ℕ} {L : Set (A → ℝ)}
    {leader : ℕ → (Fin n → A → ℝ) → A} (hL : IsLeaderRule L leader)
    (hL_Icc : ∀ f ∈ L, ∀ a, f a ∈ Set.Icc 0 1)
    (alg : Fin n → (Fin n → A → ℝ) → A) (wcAlg : ∀ k : ℕ, Fin k → (Fin k → A → ℝ) → A)
    {ℓ : Fin n → A → ℝ} (hℓ : ∀ i, ℓ i ∈ L)
    {a s b : ℕ} (has : a ≤ s) (hsb : s < b) (hbn : b ≤ n)
    (hftl : ∀ t : Fin n, a ≤ t.1 → t.1 ≤ s → alg t ℓ = leader t.1 ℓ)
    (hwc : ∀ t : Fin n, s + 1 ≤ t.1 → t.1 < b →
      ∀ ht : t.1 - (s + 1) < min b n - (s + 1),
      alg t ℓ = wcAlg (min b n - (s + 1)) ⟨t.1 - (s + 1), ht⟩ (subLossSeq ℓ (s + 1) b)) :
    subIntervalLearnerLoss alg ℓ a b - (optPrefixLoss ℓ b - optPrefixLoss ℓ a) ≤
      ftlIntervalTrace leader ℓ a s + subIntervalRegret wcAlg ℓ (s + 1) b + 1 := by
  have hsn : s < n := hsb.trans_le hbn
  linarith [subIntervalLearnerLoss_split alg ℓ (has.trans (Nat.le_succ s)) hsb,
    subIntervalLearnerLoss_ftl_sub_opt hL alg hℓ (has.trans (Nat.le_succ s)) hsn
      fun t hta htb ↦ hftl t hta (Nat.lt_succ_iff.mp htb),
    ftlIntervalTrace_succ_of_lt leader ℓ has hsn,
    ftlStep_le_one hL hℓ (fun i x ↦ hL_Icc _ (hℓ i) x) hsn,
    subIntervalRegret_eq_sub alg wcAlg ℓ hsb hbn hwc,
    optPrefixLoss_add_subIntervalOptLoss_le ℓ (fun i x ↦ (hL_Icc _ (hℓ i) x).1) hsb]

private lemma partition_start_le {n numEpochs : ℕ} (tStart tSwitch : ℕ → ℕ)
    (hn : tStart numEpochs = n)
    (hswitch : ∀ z < numEpochs, tStart z ≤ tSwitch z ∧ tSwitch z < tStart (z + 1))
    {z : ℕ} (hz : z ≤ numEpochs) : tStart z ≤ n := by
  have hadd : ∀ d u, u + d ≤ numEpochs → tStart u ≤ tStart (u + d) := fun d ↦ by
    induction d with
    | zero => intro _ _; exact le_rfl
    | succ d ih =>
      intro u hu
      have hud : u + d < numEpochs := by omega
      exact (ih u (by omega)).trans ((hswitch (u + d) hud).1.trans (hswitch (u + d) hud).2.le)
  have hle := hadd (numEpochs - z) z (by omega)
  rwa [show z + (numEpochs - z) = numEpochs by omega, hn] at hle

private lemma onlineRegret_eq_sum_epochRegret [Nonempty A] {n : ℕ}
    (alg : Fin n → (Fin n → A → ℝ) → A) (ℓ : Fin n → A → ℝ)
    {numEpochs : ℕ} (tStart : ℕ → ℕ) (h0 : tStart 0 = 0) (hn : tStart numEpochs = n)
    (hmono : ∀ z < numEpochs, tStart z ≤ tStart (z + 1)) :
    onlineRegret alg ℓ = ∑ z ∈ Finset.range numEpochs,
      (subIntervalLearnerLoss alg ℓ (tStart z) (tStart (z + 1)) -
        (optPrefixLoss ℓ (tStart (z + 1)) - optPrefixLoss ℓ (tStart z))) := by
  have hpart : ∀ k ≤ numEpochs, ∑ z ∈ Finset.range k,
      subIntervalLearnerLoss alg ℓ (tStart z) (tStart (z + 1)) =
      subIntervalLearnerLoss alg ℓ 0 (tStart k) := fun k hk ↦ by
    induction k with
    | zero => simp [h0]
    | succ k ih =>
      rw [Finset.sum_range_succ, ih (Nat.le_of_succ_le hk),
        ← subIntervalLearnerLoss_split alg ℓ (Nat.zero_le _) (hmono k (Nat.lt_of_succ_le hk))]
  have hsum_loss : ∑ z ∈ Finset.range numEpochs,
      subIntervalLearnerLoss alg ℓ (tStart z) (tStart (z + 1)) = learnerLoss alg ℓ := by
    rw [hpart numEpochs le_rfl, hn, subIntervalLearnerLoss_def, learnerLoss_def]
    exact Finset.sum_congr (by ext t; simp) fun _ _ ↦ rfl
  have hopt_tel := Finset.sum_range_sub (fun k ↦ optPrefixLoss ℓ (tStart k)) numEpochs
  rw [h0, hn, optPrefixLoss_zero] at hopt_tel
  rw [onlineRegret_def, Finset.sum_sub_distrib, hsum_loss, hopt_tel, sub_zero]

/-- **Sharp epoch-alternating regret decomposition**: if `alg` alternates between playing `leader`
on `[tStart z, tSwitch z]` and resetting `wcAlg` on `[tSwitch z + 1, tStart (z + 1))` across
`numEpochs ≥ 1` epochs, and the final epoch `numEpochs - 1` does not switch
(`tSwitch (numEpochs - 1) + 1 = n`), then the final epoch incurs `ftlIntervalTrace` with zero
`+ 1` switching overhead. -/
theorem alternating_ftl_wc_regret_le_refined [Nonempty A] {n : ℕ} {L : Set (A → ℝ)}
    {leader : ℕ → (Fin n → A → ℝ) → A} (hL : IsLeaderRule L leader)
    (hL_Icc : ∀ f ∈ L, ∀ a, f a ∈ Set.Icc 0 1)
    (alg : Fin n → (Fin n → A → ℝ) → A) (wcAlg : ∀ k : ℕ, Fin k → (Fin k → A → ℝ) → A)
    {ℓ : Fin n → A → ℝ} (hℓ : ∀ i, ℓ i ∈ L)
    {numEpochs : ℕ} (hnum : 1 ≤ numEpochs) (tStart tSwitch : ℕ → ℕ)
    (h0 : tStart 0 = 0) (hn : tStart numEpochs = n)
    (hswitch : ∀ z < numEpochs, tStart z ≤ tSwitch z ∧ tSwitch z < tStart (z + 1))
    (hftl : ∀ z < numEpochs, ∀ t : Fin n,
      tStart z ≤ t.1 → t.1 ≤ tSwitch z → alg t ℓ = leader t.1 ℓ)
    (hwc : ∀ z < numEpochs, ∀ t : Fin n, tSwitch z + 1 ≤ t.1 → t.1 < tStart (z + 1) →
      ∀ ht : t.1 - (tSwitch z + 1) < min (tStart (z + 1)) n - (tSwitch z + 1),
      alg t ℓ = wcAlg (min (tStart (z + 1)) n - (tSwitch z + 1))
        ⟨t.1 - (tSwitch z + 1), ht⟩ (subLossSeq ℓ (tSwitch z + 1) (tStart (z + 1))))
    (hNoSwitch : tSwitch (numEpochs - 1) + 1 = n) :
    onlineRegret alg ℓ ≤
      (∑ z ∈ Finset.range (numEpochs - 1), (ftlIntervalTrace leader ℓ (tStart z) (tSwitch z) +
        subIntervalRegret wcAlg ℓ (tSwitch z + 1) (tStart (z + 1)) + 1)) +
        ftlIntervalTrace leader ℓ (tStart (numEpochs - 1)) n := by
  have hbound_le : ∀ z ≤ numEpochs, tStart z ≤ n :=
    fun _ hz ↦ partition_start_le tStart tSwitch hn hswitch hz
  rw [onlineRegret_eq_sum_epochRegret alg ℓ tStart h0 hn
    fun z hz ↦ (hswitch z hz).1.trans (hswitch z hz).2.le]
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : numEpochs ≠ 0)
  subst hk
  rw [Nat.succ_sub_one] at hNoSwitch ⊢
  rw [Finset.sum_range_succ]
  have hprev : (∑ z ∈ Finset.range k,
        (subIntervalLearnerLoss alg ℓ (tStart z) (tStart (z + 1)) -
          (optPrefixLoss ℓ (tStart (z + 1)) - optPrefixLoss ℓ (tStart z)))) ≤
      ∑ z ∈ Finset.range k, (ftlIntervalTrace leader ℓ (tStart z) (tSwitch z) +
        subIntervalRegret wcAlg ℓ (tSwitch z + 1) (tStart (z + 1)) + 1) :=
    Finset.sum_le_sum fun z hz ↦ by
      have hzk : z < k + 1 := (Finset.mem_range.mp hz).trans (Nat.lt_succ_self k)
      exact subIntervalLearnerLoss_epoch_sub_le hL hL_Icc alg wcAlg hℓ
        (hswitch z hzk).1 (hswitch z hzk).2 (hbound_le (z + 1) hzk) (hftl z hzk) (hwc z hzk)
  have hlast : subIntervalLearnerLoss alg ℓ (tStart k) (tStart (k + 1)) -
      (optPrefixLoss ℓ (tStart (k + 1)) - optPrefixLoss ℓ (tStart k)) =
      ftlIntervalTrace leader ℓ (tStart k) n := by
    rw [hn]
    exact subIntervalLearnerLoss_ftl_sub_opt hL alg hℓ (hbound_le k (Nat.le_succ k)) le_rfl
      fun t hta htb ↦ hftl k (Nat.lt_succ_self k) t hta (by omega)
  linarith

/-- **Epoch-alternating regret decomposition**: any policy `alg` alternating between `leader` on
`[tStart z, tSwitch z]` and `wcAlg` reset on `[tSwitch z + 1, tStart (z + 1))` across `numEpochs`
epochs satisfies
$\mathrm{Reg}(\mathrm{alg}, \ell^n) \le \sum_z (\Sigma^{\mathrm{FTL}}_{t_z:\tau_z-1}
+ \mathrm{Reg}(\mathrm{wcAlg}, \ell_{\tau_z+1}^{t_{z+1}-1}) + 1)$. -/
theorem alternating_ftl_wc_regret_le [Nonempty A] {n : ℕ} {L : Set (A → ℝ)}
    {leader : ℕ → (Fin n → A → ℝ) → A} (hL : IsLeaderRule L leader)
    (hL_Icc : ∀ f ∈ L, ∀ a, f a ∈ Set.Icc 0 1)
    (alg : Fin n → (Fin n → A → ℝ) → A) (wcAlg : ∀ k : ℕ, Fin k → (Fin k → A → ℝ) → A)
    {ℓ : Fin n → A → ℝ} (hℓ : ∀ i, ℓ i ∈ L) {numEpochs : ℕ} (tStart tSwitch : ℕ → ℕ)
    (h0 : tStart 0 = 0) (hn : tStart numEpochs = n)
    (hswitch : ∀ z < numEpochs, tStart z ≤ tSwitch z ∧ tSwitch z < tStart (z + 1))
    (hftl : ∀ z < numEpochs, ∀ t : Fin n,
      tStart z ≤ t.1 → t.1 ≤ tSwitch z → alg t ℓ = leader t.1 ℓ)
    (hwc : ∀ z < numEpochs, ∀ t : Fin n, tSwitch z + 1 ≤ t.1 → t.1 < tStart (z + 1) →
      ∀ ht : t.1 - (tSwitch z + 1) < min (tStart (z + 1)) n - (tSwitch z + 1),
      alg t ℓ = wcAlg (min (tStart (z + 1)) n - (tSwitch z + 1))
        ⟨t.1 - (tSwitch z + 1), ht⟩ (subLossSeq ℓ (tSwitch z + 1) (tStart (z + 1)))) :
    onlineRegret alg ℓ ≤
      ∑ z ∈ Finset.range numEpochs, (ftlIntervalTrace leader ℓ (tStart z) (tSwitch z) +
        subIntervalRegret wcAlg ℓ (tSwitch z + 1) (tStart (z + 1)) + 1) := by
  have hbound_le : ∀ z ≤ numEpochs, tStart z ≤ n :=
    fun _ hz ↦ partition_start_le tStart tSwitch hn hswitch hz
  rw [onlineRegret_eq_sum_epochRegret alg ℓ tStart h0 hn
    fun z hz ↦ (hswitch z hz).1.trans (hswitch z hz).2.le]
  refine Finset.sum_le_sum fun z hz ↦ ?_
  have hzn := Finset.mem_range.mp hz
  exact subIntervalLearnerLoss_epoch_sub_le hL hL_Icc alg wcAlg hℓ
    (hswitch z hzn).1 (hswitch z hzn).2 (hbound_le (z + 1) hzn) (hftl z hzn) (hwc z hzn)

end AlternatingRegret

/-! ### Best Expert Loss, Known Small-Loss SMART, and Doubling SMART Policies -/

section SmallLossPolicies

/-- Hindsight minimum cumulative loss $L^* = \min_{e \in E} \sum_{t=0}^{n-1} v_t(e)$ across
experts $e \in E$. -/
def bestExpertLoss {E : Type*} [Fintype E] [Nonempty E] {n : ℕ} (v : Fin n → E → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun e : E ↦ ∑ t : Fin n, v t e)

lemma bestExpertLoss_def {E : Type*} [Fintype E] [Nonempty E] {n : ℕ} (v : Fin n → E → ℝ) :
    bestExpertLoss v = Finset.univ.inf' Finset.univ_nonempty (fun e : E ↦ ∑ t : Fin n, v t e) :=
  by rfl

lemma bestExpertLoss_nonneg {E : Type*} [Fintype E] [Nonempty E] {n : ℕ}
    {v : Fin n → E → ℝ} (hv : ∀ t e, 0 ≤ v t e) : 0 ≤ bestExpertLoss v := by
  rw [bestExpertLoss_def, Finset.le_inf'_iff]
  exact fun e _ ↦ Finset.sum_nonneg fun t _ ↦ hv t e

lemma bestExpertLoss_eq_optPrefixLoss {E : Type*} [Fintype E] [Nonempty E] {n : ℕ}
    (v : Fin n → E → ℝ) :
    bestExpertLoss v = optPrefixLoss (fun t ↦ simplexLinearLoss (v t)) n := by
  rw [bestExpertLoss_def, optPrefixLoss_simplexLinearLoss_eq]
  congr 1; ext e; simp

private lemma bestExpertLoss_suffixLosses_le {E : Type*} [Fintype E] [Nonempty E] {n : ℕ}
    {v : Fin n → E → ℝ} (hv : ∀ t e, 0 ≤ v t e) {k : ℕ} (hk : k ≤ n) :
    bestExpertLoss (suffixLosses v k) ≤ bestExpertLoss v := by
  rw [bestExpertLoss_def, bestExpertLoss_def, Finset.le_inf'_iff]
  intro e _
  refine (Finset.inf'_le (fun e' : E ↦ ∑ s : Fin (n - k), suffixLosses v k s e')
    (Finset.mem_univ e)).trans ?_
  have hsum_eq : ∑ s : Fin (n - k), suffixLosses v k s e =
      ∑ t : Fin n with k ≤ t.1, v t e := by
    refine Finset.sum_bij (fun s _ ↦ ⟨k + s.1, by have := s.2; omega⟩)
      (fun s _ ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega)
      (fun _ _ _ _ h ↦ Fin.ext (by have := Fin.mk.inj h; omega))
      (fun t ht ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
        exact ⟨⟨t.1 - k, by omega⟩, Finset.mem_univ _, Fin.ext (Nat.add_sub_of_le ht)⟩)
      (fun _ _ ↦ rfl)
  rw [hsum_eq]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun t _ _ ↦ hv t e

/-- **Known-$L^*$ randomized $e / (e - 1)$ small-loss SMART bound**: when an upper bound `Lbound`
on `bestExpertLoss v` is known in advance and `wcAlg` satisfies a monotone small-loss regret bound
`g (bestExpertLoss u)` across sub-horizons $m \le n$, randomized SMART at threshold
`skiRentalThreshold (g Lbound) u` achieves expected regret at most
$\frac{e}{e - 1} \min\{\mathrm{Reg}(\mathrm{FTL}), g(\mathrm{Lbound})\} + 1$. -/
theorem expected_onlineRegret_smartPolicy_known_small_loss_le {E : Type*} [Fintype E]
    [Nonempty E] {n : ℕ}
    {leader : ℕ → (Fin n → Convexity.StdSimplex ℝ E → ℝ) → Convexity.StdSimplex ℝ E}
    (hL : IsLeaderRule (simplexLinearLosses E) leader)
    {wcAlg : ∀ m : ℕ, Fin m → (Fin m → Convexity.StdSimplex ℝ E → ℝ) → Convexity.StdSimplex ℝ E}
    {g : ℝ → ℝ} (hg : Monotone g) {Lbound : ℝ} (hLbound : 0 ≤ Lbound)
    (hwc : ∀ m ≤ n, ∀ u : Fin m → E → ℝ, (∀ i e, u i e ∈ Set.Icc 0 1) →
      onlineRegret (wcAlg m) (fun i ↦ simplexLinearLoss (u i)) ≤ g (bestExpertLoss u))
    {v : Fin n → E → ℝ} (hv : ∀ i e, v i e ∈ Set.Icc 0 1)
    (hLstar : bestExpertLoss v ≤ Lbound) :
    ∫ u in (0 : ℝ)..1,
      onlineRegret (smartPolicy leader wcAlg (skiRentalThreshold (g Lbound) u))
        (fun i ↦ simplexLinearLoss (v i)) ≤
      (Real.exp 1 / (Real.exp 1 - 1)) *
        min (onlineRegret (ftlFromLeader leader) (fun i ↦ simplexLinearLoss (v i)))
          (g Lbound) + 1 := by
  obtain ⟨e₀⟩ := ‹Nonempty E›
  have hneS : Nonempty (Convexity.StdSimplex ℝ E) := ⟨StdSimplex.single e₀⟩
  have hg0 : 0 ≤ g 0 := by
    have h0 := hwc 0 (Nat.zero_le n) (fun i ↦ Fin.elim0 i) fun i ↦ Fin.elim0 i
    have hb0 : bestExpertLoss (fun i : Fin 0 ↦ Fin.elim0 i : Fin 0 → E → ℝ) = 0 := by
      simp [bestExpertLoss_def]
    rw [onlineRegret_zero, hb0] at h0
    exact h0
  have hgL : 0 ≤ g Lbound := hg0.trans (hg hLbound)
  set ℓ : Fin n → Convexity.StdSimplex ℝ E → ℝ := fun i ↦ simplexLinearLoss (v i)
  have hℓ : ∀ i, ℓ i ∈ simplexLinearLosses E := fun i ↦ ⟨v i, hv i, rfl⟩
  have hL_Icc : ∀ f ∈ simplexLinearLosses E, ∀ w, f w ∈ Set.Icc 0 1 := by
    intro f hf w
    have hf' : ∃ u : E → ℝ, (∀ e, u e ∈ Set.Icc 0 1) ∧ f = simplexLinearLoss u := hf
    rcases hf' with ⟨u, hu, rfl⟩
    exact simplexLinearLoss_mem_Icc hu w
  set r := onlineRegret (ftlFromLeader leader) ℓ
  have hr_nn : 0 ≤ r := onlineRegret_ftlFromLeader_nonneg hL hℓ
  obtain ⟨hbound_int, hbound_le⟩ := integral_skiRental_bound hr_nn hgL zero_le_one
  have hf_int := intervalIntegrable_onlineRegret_smartPolicy_rand leader wcAlg (g Lbound) ℓ
  have hpt : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      onlineRegret (smartPolicy leader wcAlg (skiRentalThreshold (g Lbound) u)) ℓ ≤
        if skiRentalThreshold (g Lbound) u < r then
          skiRentalThreshold (g Lbound) u + g Lbound + 1
        else r := by
    intro u hu
    have hθ : 0 ≤ skiRentalThreshold (g Lbound) u := skiRentalThreshold_nonneg hgL hu.1
    split_ifs with hlt
    · have hthr := onlineRegret_smartPolicy_le_threshold_add_one hL hL_Icc wcAlg hθ hℓ
      set k := smartSwitchTime leader (skiRentalThreshold (g Lbound) u) ℓ
      have hwc_suf : onlineRegret (wcAlg (n - k)) (suffixLosses ℓ k) ≤
          g (bestExpertLoss (suffixLosses v k)) :=
        hwc (n - k) (Nat.sub_le n k) (suffixLosses v k) fun s e ↦ hv _ e
      have hbest_le : bestExpertLoss (suffixLosses v k) ≤ Lbound :=
        (bestExpertLoss_suffixLosses_le (fun i e ↦ (hv i e).1)
          (smartSwitchTime_le leader _ ℓ)).trans hLstar
      have hg_suf : g (bestExpertLoss (suffixLosses v k)) ≤ g Lbound := hg hbest_le
      linarith
    · have hle : r ≤ skiRentalThreshold (g Lbound) u := not_lt.mp hlt
      rw [onlineRegret_smartPolicy_of_le_threshold hL wcAlg hℓ hle]
  exact (intervalIntegral.integral_mono_on zero_le_one hf_int hbound_int hpt).trans hbound_le

/-- Upper bound $\lfloor \log_2(1 + L^* / \log m) \rfloor + 1$ on the final doubling epoch
index. -/
noncomputable def smallLossEpochBound (m : ℕ) (Lstar : ℝ) : ℕ :=
  Nat.floor (Real.logb 2 (1 + Lstar / Real.log m)) + 1

lemma smallLossEpochBound_def (m : ℕ) (Lstar : ℝ) :
    smallLossEpochBound m Lstar = Nat.floor (Real.logb 2 (1 + Lstar / Real.log m)) + 1 := by rfl

section PolicyConstruction

private abbrev SAct (E : Type*) := Convexity.StdSimplex ℝ E
private abbrev SPol (E : Type*) (k : ℕ) := Fin k → (Fin k → SAct E → ℝ) → SAct E
private abbrev SLdr (E : Type*) (n : ℕ) := ℕ → (Fin n → SAct E → ℝ) → SAct E
private abbrev SWc (E : Type*) := ∀ k : ℕ, SPol E k

variable {E : Type*} [Fintype E] {n : ℕ}

private noncomputable def wcSubAction (leader : SLdr E n) (wcAlg : SWc E)
    (ℓ : Fin n → SAct E → ℝ) (start t : ℕ) : SAct E :=
  if h : t < n ∧ start ≤ t then
    wcAlg (min n n - start) ⟨t - start, by rw [min_self]; omega⟩ (subLossSeq ℓ start n)
  else leader t ℓ

omit [Fintype E] in
private lemma wcSubAction_congr {leader : SLdr E n} {L : Set (SAct E → ℝ)}
    (hL : IsLeaderRule L leader) {wcAlg : SWc E} (hwc : ∀ k, IsCausalSchedule (wcAlg k))
    {ℓ₁ ℓ₂ : Fin n → SAct E → ℝ} {start t : ℕ} (h : ∀ i : Fin n, i.1 < t → ℓ₁ i = ℓ₂ i) :
    wcSubAction leader wcAlg ℓ₁ start t = wcSubAction leader wcAlg ℓ₂ start t := by
  by_cases hcond : t < n ∧ start ≤ t
  · simp only [wcSubAction, dite_eq_left_of_eq_true (eq_true hcond)]
    refine (isCausalSchedule_iff.mp (hwc (min n n - start)))
      ⟨t - start, by rw [min_self]; omega⟩ _ _ fun s hs ↦ ?_
    have hs' : s.1 < t - start := Fin.lt_def.mp hs
    exact h ⟨start + s.1, by omega⟩ (by dsimp; omega)
  · simp only [wcSubAction, dite_eq_right_of_eq_false (eq_false hcond)]
    exact ((isLeaderRule_def L leader).mp hL).1 t ℓ₁ ℓ₂ h

omit [Fintype E] in
private lemma wcSubAction_eq_sub (leader : SLdr E n) {wcAlg : SWc E}
    (hwc : IsAnytimePolicy wcAlg) (ℓ : Fin n → SAct E → ℝ) {start t b : ℕ}
    (hst : start ≤ t) (htb : t < b) (hbn : b ≤ n) (ht : t - start < min b n - start) :
    wcSubAction leader wcAlg ℓ start t =
      wcAlg (min b n - start) ⟨t - start, ht⟩ (subLossSeq ℓ start b) := by
  have hcond : t < n ∧ start ≤ t := ⟨htb.trans_le hbn, hst⟩
  simp only [wcSubAction, dite_eq_left_of_eq_true (eq_true hcond)]
  exact hwc (min n n - start) (min b n - start) (t - start)
    (by rw [min_self]; omega) ht _ _ fun _ _ _ _ ↦ rfl

private noncomputable def regretStep (leader : SLdr E n) (wcAlg : SWc E) (g : ℝ → ℝ)
    (ℓ : Fin n → SAct E → ℝ) (t : ℕ) (st : ℕ × ℕ × Option ℕ) :
    (ℕ × ℕ × Option ℕ) × SAct E :=
  let z := st.1; let tz := st.2.1; let Lz := (2 : ℝ) ^ z * Real.log (Fintype.card E)
  match st.2.2 with
  | none =>
    if t = tz ∨ ftlIntervalTrace leader ℓ tz t ≤ g Lz then ((z, tz, none), leader t ℓ)
    else ((z, tz, some (t - 1)), wcSubAction leader wcAlg ℓ t t)
  | some tau =>
    if subIntervalRegret wcAlg ℓ (tau + 1) t ≤ g Lz then
      ((z, tz, some tau), wcSubAction leader wcAlg ℓ (tau + 1) t)
    else ((z + 1, t, none), leader t ℓ)

private noncomputable def regretStateAux (leader : SLdr E n) (wcAlg : SWc E) (g : ℝ → ℝ)
    (ℓ : Fin n → SAct E → ℝ) : ℕ → ℕ × ℕ × Option ℕ :=
  Nat.rec (0, 0, none) fun t st ↦ (regretStep leader wcAlg g ℓ t st).1

private lemma regretStep_congr {leader : SLdr E n}
    (hL : IsLeaderRule (simplexLinearLosses E) leader) {wcAlg : SWc E}
    (hwc : ∀ k, IsCausalSchedule (wcAlg k)) (g : ℝ → ℝ) {ℓ₁ ℓ₂ : Fin n → SAct E → ℝ} {t : ℕ}
    (h : ∀ i : Fin n, i.1 < t → ℓ₁ i = ℓ₂ i) (st : ℕ × ℕ × Option ℕ) :
    regretStep leader wcAlg g ℓ₁ t st = regretStep leader wcAlg g ℓ₂ t st := by
  rcases st with ⟨z, tz, sw⟩
  have hL_eq := ((isLeaderRule_def (simplexLinearLosses E) leader).mp hL).1 t ℓ₁ ℓ₂ h
  cases sw <;> simp only [regretStep, ftlIntervalTrace_congr hL h,
    subIntervalRegret_congr wcAlg h, hL_eq, wcSubAction_congr hL hwc h]

private lemma regretStateAux_congr {leader : SLdr E n}
    (hL : IsLeaderRule (simplexLinearLosses E) leader) {wcAlg : SWc E}
    (hwc : ∀ k, IsCausalSchedule (wcAlg k)) (g : ℝ → ℝ) {ℓ₁ ℓ₂ : Fin n → SAct E → ℝ} {t : ℕ}
    (h : ∀ i : Fin n, i.1 < t → ℓ₁ i = ℓ₂ i) :
    regretStateAux leader wcAlg g ℓ₁ t = regretStateAux leader wcAlg g ℓ₂ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hprev : ∀ i : Fin n, i.1 < t → ℓ₁ i = ℓ₂ i := fun i hi ↦ h i (Nat.lt_succ_of_lt hi)
    simp only [regretStateAux] at ih ⊢
    rw [ih hprev, regretStep_congr hL hwc g hprev]

/-- Regret-monitored doubling small-loss SMART meta-policy on `Convexity.StdSimplex ℝ E`: in
epoch $z$ with guess $L_z^* = 2^z \log |E|$, Phase 1 plays `leader` while
$\Sigma^{\mathrm{FTL}}_{t_z : t-1} \le g(L_z^*)$, and Phase 2 plays `wcAlg` reset at $\tau_z + 1$
while $\mathrm{Reg}(\mathrm{wcAlg}, \ell_{\tau_z + 1}^{t - 1}) \le g(L_z^*)$. -/
noncomputable def smallLossSmartRegretPolicy
    (leader : ℕ → (Fin n → Convexity.StdSimplex ℝ E → ℝ) → Convexity.StdSimplex ℝ E)
    (wcAlg : ∀ k : ℕ, Fin k → (Fin k → Convexity.StdSimplex ℝ E → ℝ) → Convexity.StdSimplex ℝ E)
    (g : ℝ → ℝ) :
    Fin n → (Fin n → Convexity.StdSimplex ℝ E → ℝ) → Convexity.StdSimplex ℝ E :=
  fun t ℓ ↦ (regretStep leader wcAlg g ℓ t.1 (regretStateAux leader wcAlg g ℓ t.1)).2

private lemma smallLossSmartRegretPolicy_apply
    (leader : SLdr E n) (wcAlg : SWc E) (g : ℝ → ℝ) (t : Fin n) (ℓ : Fin n → SAct E → ℝ) :
    smallLossSmartRegretPolicy leader wcAlg g t ℓ =
      (regretStep leader wcAlg g ℓ t.1 (regretStateAux leader wcAlg g ℓ t.1)).2 := rfl

/-- `smallLossSmartRegretPolicy` is a causal schedule whenever `leader` is a causal leader rule
and every horizon `wcAlg k` is causal. -/
theorem isCausalSchedule_smallLossSmartRegretPolicy
    {leader : ℕ → (Fin n → Convexity.StdSimplex ℝ E → ℝ) → Convexity.StdSimplex ℝ E}
    (hL : IsLeaderRule (simplexLinearLosses E) leader)
    {wcAlg : ∀ k : ℕ, Fin k → (Fin k → Convexity.StdSimplex ℝ E → ℝ) → Convexity.StdSimplex ℝ E}
    (hwc : ∀ k, IsCausalSchedule (wcAlg k)) (g : ℝ → ℝ) :
    IsCausalSchedule (smallLossSmartRegretPolicy leader wcAlg g) := by
  rw [isCausalSchedule_iff]
  intro t ℓ₁ ℓ₂ h
  change (regretStep leader wcAlg g ℓ₁ t.1 (regretStateAux leader wcAlg g ℓ₁ t.1)).2 =
    (regretStep leader wcAlg g ℓ₂ t.1 (regretStateAux leader wcAlg g ℓ₂ t.1)).2
  rw [regretStateAux_congr hL hwc g h, regretStep_congr hL hwc g h]

private noncomputable def lossNextMode (leader : SLdr E n) (g : ℝ → ℝ)
    (ℓ : Fin n → SAct E → ℝ) (t : ℕ) (st : ℕ × ℕ × Option ℕ × ℝ) :
    ℕ × ℕ × Option ℕ × Bool :=
  let z := st.1; let tz := st.2.1; let epLoss := st.2.2.2
  let Lz := (2 : ℝ) ^ z * Real.log (Fintype.card E)
  let trace := ftlIntervalTrace leader ℓ tz t
  let thresh := Lz + 2 * min trace (g Lz) + 1
  match st.2.2.1 with
  | none =>
    if t = tz ∨ trace ≤ g Lz then (z, tz, none, false)
    else if epLoss ≤ thresh then (z, tz, some (t - 1), false) else (z + 1, t, none, true)
  | some tau =>
    if epLoss ≤ thresh then (z, tz, some tau, false) else (z + 1, t, none, true)

private noncomputable def lossAction (leader : SLdr E n) (wcAlg : SWc E) (g : ℝ → ℝ)
    (ℓ : Fin n → SAct E → ℝ) (t : ℕ) (st : ℕ × ℕ × Option ℕ × ℝ) : SAct E :=
  match (lossNextMode leader g ℓ t st).2.2.1 with
  | none => leader t ℓ
  | some tau => wcSubAction leader wcAlg ℓ (tau + 1) t

private noncomputable def lossStep (leader : SLdr E n) (wcAlg : SWc E) (g : ℝ → ℝ)
    (ℓ : Fin n → SAct E → ℝ) (t : ℕ) (st : ℕ × ℕ × Option ℕ × ℝ) :
    (ℕ × ℕ × Option ℕ × ℝ) × SAct E :=
  let m := lossNextMode leader g ℓ t st; let a := lossAction leader wcAlg g ℓ t st
  let rLoss := if ht : t < n then ℓ ⟨t, ht⟩ a else 0
  ((m.1, m.2.1, m.2.2.1, if m.2.2.2 then rLoss else st.2.2.2 + rLoss), a)

private noncomputable def lossStateAux (leader : SLdr E n) (wcAlg : SWc E) (g : ℝ → ℝ)
    (ℓ : Fin n → SAct E → ℝ) : ℕ → ℕ × ℕ × Option ℕ × ℝ :=
  Nat.rec (0, 0, none, 0) fun t st ↦ (lossStep leader wcAlg g ℓ t st).1

private lemma lossNextMode_congr {leader : SLdr E n}
    (hL : IsLeaderRule (simplexLinearLosses E) leader) (g : ℝ → ℝ)
    {ℓ₁ ℓ₂ : Fin n → SAct E → ℝ} {t : ℕ} (h : ∀ i : Fin n, i.1 < t → ℓ₁ i = ℓ₂ i)
    (st : ℕ × ℕ × Option ℕ × ℝ) :
    lossNextMode leader g ℓ₁ t st = lossNextMode leader g ℓ₂ t st := by
  have htr := ftlIntervalTrace_congr hL (t₁ := st.2.1) h
  rcases st with ⟨z, tz, sw, epLoss⟩
  cases sw <;> simp only [lossNextMode, htr]

private lemma lossAction_congr {leader : SLdr E n}
    (hL : IsLeaderRule (simplexLinearLosses E) leader) {wcAlg : SWc E}
    (hwc : ∀ k, IsCausalSchedule (wcAlg k)) (g : ℝ → ℝ)
    {ℓ₁ ℓ₂ : Fin n → SAct E → ℝ} {t : ℕ} (h : ∀ i : Fin n, i.1 < t → ℓ₁ i = ℓ₂ i)
    (st : ℕ × ℕ × Option ℕ × ℝ) :
    lossAction leader wcAlg g ℓ₁ t st = lossAction leader wcAlg g ℓ₂ t st := by
  simp only [lossAction, lossNextMode_congr hL g h st]
  cases (lossNextMode leader g ℓ₂ t st).2.2.1 with
  | none => exact ((isLeaderRule_def (simplexLinearLosses E) leader).mp hL).1 t ℓ₁ ℓ₂ h
  | some _ => exact wcSubAction_congr hL hwc h

private lemma lossStep_fst_congr {leader : SLdr E n}
    (hL : IsLeaderRule (simplexLinearLosses E) leader) {wcAlg : SWc E}
    (hwc : ∀ k, IsCausalSchedule (wcAlg k)) (g : ℝ → ℝ)
    {ℓ₁ ℓ₂ : Fin n → SAct E → ℝ} {t : ℕ} (h : ∀ i : Fin n, i.1 < t + 1 → ℓ₁ i = ℓ₂ i)
    (st : ℕ × ℕ × Option ℕ × ℝ) :
    (lossStep leader wcAlg g ℓ₁ t st).1 = (lossStep leader wcAlg g ℓ₂ t st).1 := by
  have hprev : ∀ i : Fin n, i.1 < t → ℓ₁ i = ℓ₂ i := fun i hi ↦ h i (Nat.lt_succ_of_lt hi)
  have hr : (if ht : t < n then ℓ₁ ⟨t, ht⟩ (lossAction leader wcAlg g ℓ₁ t st) else 0) =
      (if ht : t < n then ℓ₂ ⟨t, ht⟩ (lossAction leader wcAlg g ℓ₂ t st) else 0) := by
    rw [lossAction_congr hL hwc g hprev st]
    by_cases ht : t < n
    · simp only [dite_eq_left_of_eq_true (eq_true ht)]
      exact congrFun (h ⟨t, ht⟩ (Nat.lt_succ_self t)) _
    · simp only [dite_eq_right_of_eq_false (eq_false ht)]
  simp only [lossStep, lossNextMode_congr hL g hprev st, hr]

private lemma lossStateAux_congr {leader : SLdr E n}
    (hL : IsLeaderRule (simplexLinearLosses E) leader) {wcAlg : SWc E}
    (hwc : ∀ k, IsCausalSchedule (wcAlg k)) (g : ℝ → ℝ)
    {ℓ₁ ℓ₂ : Fin n → SAct E → ℝ} {t : ℕ} (h : ∀ i : Fin n, i.1 < t → ℓ₁ i = ℓ₂ i) :
    lossStateAux leader wcAlg g ℓ₁ t = lossStateAux leader wcAlg g ℓ₂ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hprev : ∀ i : Fin n, i.1 < t → ℓ₁ i = ℓ₂ i := fun i hi ↦ h i (Nat.lt_succ_of_lt hi)
    simp only [lossStateAux] at ih ⊢
    rw [ih hprev, lossStep_fst_congr hL hwc g h]

/-- Loss-monitored doubling small-loss SMART meta-policy on `Convexity.StdSimplex ℝ E`: in
epoch $z$ with guess $L_z^* = 2^z \log |E|$, Phase 1 plays `leader` while
$\Sigma^{\mathrm{FTL}}_{t_z : t-1} \le g(L_z^*)$, and Phase 2 plays `wcAlg` reset at $\tau_z + 1$
while epoch loss stays at most $L_z^* + 2\min\{\Sigma^{\mathrm{FTL}}_{t_z : t-1}, g(L_z^*)\}
+ 1$. -/
noncomputable def smallLossSmartLossPolicy
    (leader : ℕ → (Fin n → Convexity.StdSimplex ℝ E → ℝ) → Convexity.StdSimplex ℝ E)
    (wcAlg : ∀ k : ℕ, Fin k → (Fin k → Convexity.StdSimplex ℝ E → ℝ) → Convexity.StdSimplex ℝ E)
    (g : ℝ → ℝ) :
    Fin n → (Fin n → Convexity.StdSimplex ℝ E → ℝ) → Convexity.StdSimplex ℝ E :=
  fun t ℓ ↦ (lossStep leader wcAlg g ℓ t.1 (lossStateAux leader wcAlg g ℓ t.1)).2

private lemma smallLossSmartLossPolicy_apply
    (leader : SLdr E n) (wcAlg : SWc E) (g : ℝ → ℝ) (t : Fin n) (ℓ : Fin n → SAct E → ℝ) :
    smallLossSmartLossPolicy leader wcAlg g t ℓ =
      lossAction leader wcAlg g ℓ t.1 (lossStateAux leader wcAlg g ℓ t.1) := rfl

/-- `smallLossSmartLossPolicy` is a causal schedule whenever `leader` is a causal leader rule and
every horizon `wcAlg k` is causal. -/
theorem isCausalSchedule_smallLossSmartLossPolicy
    {leader : ℕ → (Fin n → Convexity.StdSimplex ℝ E → ℝ) → Convexity.StdSimplex ℝ E}
    (hL : IsLeaderRule (simplexLinearLosses E) leader)
    {wcAlg : ∀ k : ℕ, Fin k → (Fin k → Convexity.StdSimplex ℝ E → ℝ) → Convexity.StdSimplex ℝ E}
    (hwc : ∀ k, IsCausalSchedule (wcAlg k)) (g : ℝ → ℝ) :
    IsCausalSchedule (smallLossSmartLossPolicy leader wcAlg g) := by
  rw [isCausalSchedule_iff]
  intro t ℓ₁ ℓ₂ h
  change lossAction leader wcAlg g ℓ₁ t.1 (lossStateAux leader wcAlg g ℓ₁ t.1) =
    lossAction leader wcAlg g ℓ₂ t.1 (lossStateAux leader wcAlg g ℓ₂ t.1)
  rw [lossStateAux_congr hL hwc g h, lossAction_congr hL hwc g h]

end PolicyConstruction

end SmallLossPolicies

end Papers.arxiv_2402_17720
