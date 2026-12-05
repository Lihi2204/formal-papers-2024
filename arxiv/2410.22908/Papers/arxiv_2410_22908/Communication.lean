module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Safwan Labbi, Daniil Tiapkin, Lorenzo
   Mancini, Paul Mangold, Eric Moulines, "Federated UCBVI: Communication-Efficient Federated
   Regret Minimization with Heterogeneous Agents", arXiv:2410.22908,
   https://arxiv.org/abs/2410.22908. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_22908.MasterEvent

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Communication Complexity Analysis (Lemma 4.1)

This module proves **Lemma 4.1** (`lem:communication`, Section 4 & Appendix B of
`arXiv:2410.22908`), bounding the total number of synchronization rounds `commCount` (`ℭ(T)`) of
`Fed-UCBVI` on the favorable event `E^{count}(δ)` (and hence with probability at least `1 - δ`
via Lemma C.1).

## Main results

* `execAt_cnt_mono`: monotonicity of cumulative and epoch-start global/local visit counters.
* `didSync_eq_true_iff`, `epCnt_le_of_didSync_lt`, `epCnt_eq_of_not_didSync`: exact
  characterization of synchronization episodes and inter-episode epoch snapshots.
* `commCount_le_of_eventCount`: exact two-phase bound on `eventCount` (matching Eq. (58)):
  `ℭ(T) ≤ M S A H (2 + log₂ ν(δ, T)) + S A H max(0, log(M T / ν(δ, T)) / log(8 / 7))`.
* `commCount_asymptotic_of_eventCount`: explicit `O(S A H log T + M S A H log(1 + ε_p T) +
  M S A H log(182 M H β^{count}(δ, T)))` corollary.
* `commComplexity_bound`: **Lemma 4.1** (`lem:communication`) with probability `≥ 1 - δ`.
-/

public section

namespace Papers.arxiv_2410_22908

universe u v

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

section CommunicationAnalysis

variable {S : Type u} {A : Type v} [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
  [DecidableEq S] [DecidableEq A] {H M T : ℕ}

/-- Monotonicity of cumulative and epoch-start global/local counters along `execAt`. -/
theorem execAt_cnt_mono (E : FederatedMDP S A H M) (hH : 0 < H) (hM : 0 < M) (hT : 0 < T)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (s₀ : Fin T → S) (initPolicy : Policy S A H)
    (ω : FedTape S A H M T) {n₁ n₂ : ℕ} (h12 : n₁ ≤ n₂) (h2 : n₂ ≤ T * (M * H)) :
    (∀ h s a, (execAt E hH hM hT δ s₀ initPolicy n₁ ω).globalCnt h s a ≤
      (execAt E hH hM hT δ s₀ initPolicy n₂ ω).globalCnt h s a) ∧
    (∀ i h s a, (execAt E hH hM hT δ s₀ initPolicy n₁ ω).localCnt i h s a ≤
      (execAt E hH hM hT δ s₀ initPolicy n₂ ω).localCnt i h s a) ∧
    (∀ h s a, (execAt E hH hM hT δ s₀ initPolicy n₁ ω).epochGlobalCnt h s a ≤
      (execAt E hH hM hT δ s₀ initPolicy n₂ ω).epochGlobalCnt h s a) ∧
    (∀ i h s a, (execAt E hH hM hT δ s₀ initPolicy n₁ ω).epochLocalCnt i h s a ≤
      (execAt E hH hM hT δ s₀ initPolicy n₂ ω).epochLocalCnt i h s a) := by
  have hstep : ∀ n < T * (M * H),
      (∀ h s a, (execAt E hH hM hT δ s₀ initPolicy n ω).globalCnt h s a ≤
        (execAt E hH hM hT δ s₀ initPolicy (n + 1) ω).globalCnt h s a) ∧
      (∀ i h s a, (execAt E hH hM hT δ s₀ initPolicy n ω).localCnt i h s a ≤
        (execAt E hH hM hT δ s₀ initPolicy (n + 1) ω).localCnt i h s a) ∧
      (∀ h s a, (execAt E hH hM hT δ s₀ initPolicy n ω).epochGlobalCnt h s a ≤
        (execAt E hH hM hT δ s₀ initPolicy (n + 1) ω).epochGlobalCnt h s a) ∧
      (∀ i h s a, (execAt E hH hM hT δ s₀ initPolicy n ω).epochLocalCnt i h s a ≤
        (execAt E hH hM hT δ s₀ initPolicy (n + 1) ω).epochLocalCnt i h s a) := by
    intro n hn
    have hinv := execAt_tapeInvariant E hH hM hT hδ0 hδ1 s₀ initPolicy ω n (Nat.le_of_lt hn)
    set st := execAt E hH hM hT δ s₀ initPolicy n ω
    refine ⟨fun h s a ↦ ?_, fun i h s a ↦ ?_, fun h s a ↦ ?_, fun i h s a ↦ ?_⟩
    · rw [execAt_succ, execStep_globalCnt]; exact Nat.le_add_right _ _
    · rw [execAt_succ, execStep_localCnt]; exact Nat.le_add_right _ _
    · rw [execAt_succ]
      cases hs : (execStep E hH hM hT δ s₀ n st ω).lastDidSync
      · rw [((execStep_sync_fields E hH hM hT δ s₀ n st ω).2 hs).1]
      · rw [((execStep_sync_fields E hH hM hT δ s₀ n st ω).1 hs).2, execStep_globalCnt]
        exact (hinv.2.2.2.2.2.1 h s a).trans (Nat.le_add_right _ _)
    · rw [execAt_succ]
      cases hs : (execStep E hH hM hT δ s₀ n st ω).lastDidSync
      · rw [((execStep_sync_fields E hH hM hT δ s₀ n st ω).2 hs).2]
      · rw [((execStep_sync_fields E hH hM hT δ s₀ n st ω).1 hs).1, execStep_localCnt]
        exact (hinv.2.2.2.2.2.2.1 i h s a).trans (Nat.le_add_right _ _)
  induction n₂ with
  | zero =>
    have hn1 : n₁ = 0 := Nat.eq_zero_of_le_zero h12
    subst hn1; exact ⟨fun _ _ _ ↦ le_rfl, fun _ _ _ _ ↦ le_rfl,
      fun _ _ _ ↦ le_rfl, fun _ _ _ _ ↦ le_rfl⟩
  | succ k ih =>
    rcases Nat.le_succ_iff.mp h12 with hle | rfl
    · have hklt : k < T * (M * H) := Nat.lt_of_succ_le h2
      have hprev := ih hle (Nat.le_of_lt hklt)
      have hs := hstep k hklt
      exact ⟨fun h s a ↦ (hprev.1 h s a).trans (hs.1 h s a),
        fun i h s a ↦ (hprev.2.1 i h s a).trans (hs.2.1 i h s a),
        fun h s a ↦ (hprev.2.2.1 h s a).trans (hs.2.2.1 h s a),
        fun i h s a ↦ (hprev.2.2.2 i h s a).trans (hs.2.2.2 i h s a)⟩
    · exact ⟨fun _ _ _ ↦ le_rfl, fun _ _ _ _ ↦ le_rfl,
        fun _ _ _ ↦ le_rfl, fun _ _ _ _ ↦ le_rfl⟩

/-- Exact characterization of synchronization at the end of episode `t`, together with the
post-episode epoch snapshot update. -/
theorem didSync_eq_true_iff (E : FederatedMDP S A H M) (hH : 0 < H) (hM : 0 < M) (hT : 0 < T)
    (δ : ℝ) (s₀ : Fin T → S) (initPolicy : Policy S A H) (ω : FedTape S A H M T) (t : Fin T) :
    didSync E hH hM hT δ s₀ initPolicy ω t = true ↔
      syncTriggered (Fintype.card S) (Fintype.card A) H M T E.epsP δ
        (epGlobalCnt E hH hM hT δ s₀ initPolicy ω t)
        (epLocalCnt E hH hM hT δ s₀ initPolicy ω t)
        (epLocalCntEnd E hH hM hT δ s₀ initPolicy ω t) := by
  have hMH : 0 < M * H := Nat.mul_pos hM hH
  let k : ℕ := M * H - 1
  have hk_lt : k < M * H := Nat.sub_lt hMH one_pos
  have hm_succ : t.1 * (M * H) + k + 1 = (t.1 + 1) * (M * H) := by
    have : k + 1 = M * H := Nat.sub_add_cancel hMH
    calc
      t.1 * (M * H) + k + 1 = t.1 * (M * H) + (k + 1) := by ring
      _ = t.1 * (M * H) + M * H := by rw [this]
      _ = (t.1 + 1) * (M * H) := by ring
  let m : ℕ := t.1 * (M * H) + k
  have hconst := execAt_epoch_const_in_episode E hH hM hT δ s₀ initPolicy ω t k hk_lt
  have hdiv0 : (m + 1) % (M * H) = 0 := by rw [hm_succ]; exact Nat.mul_mod_left _ _
  have hloc_end : epLocalCntEnd E hH hM hT δ s₀ initPolicy ω t =
      (execStep E hH hM hT δ s₀ m (execAt E hH hM hT δ s₀ initPolicy m ω) ω).localCnt := by
    rw [epLocalCntEnd_eq, ← hm_succ, execAt_succ]
  rw [didSync_eq, ← hm_succ, execAt_succ, execStep_lastDidSync]
  change (decide ((m + 1) % (M * H) = 0) && _) = true ↔ _
  simp only [hdiv0, decide_true, Bool.true_and]
  have hepg : (execAt E hH hM hT δ s₀ initPolicy m ω).epochGlobalCnt =
      epGlobalCnt E hH hM hT δ s₀ initPolicy ω t := hconst.2.2.2.1
  have hepl : (execAt E hH hM hT δ s₀ initPolicy m ω).epochLocalCnt =
      epLocalCnt E hH hM hT δ s₀ initPolicy ω t := hconst.2.2.2.2.1
  rw [hepg, hepl, ← hloc_end]
  exact syncTriggeredBool_eq_true (Fintype.card S) (Fintype.card A) H M T E.epsP δ _ _ _

/-- After a synchronization at episode `t₁`, every later episode `t₂ > t₁` has epoch-start counters
at least the end-of-episode `t₁` cumulative counters. -/
theorem epCnt_le_of_didSync_lt (E : FederatedMDP S A H M) (hH : 0 < H) (hM : 0 < M) (hT : 0 < T)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (s₀ : Fin T → S) (initPolicy : Policy S A H)
    (ω : FedTape S A H M T) {t₁ t₂ : Fin T} (hsync : didSync E hH hM hT δ s₀ initPolicy ω t₁ = true)
    (hlt : t₁.1 < t₂.1) :
    (∀ i h s a, epLocalCntEnd E hH hM hT δ s₀ initPolicy ω t₁ i h s a ≤
      epLocalCnt E hH hM hT δ s₀ initPolicy ω t₂ i h s a) ∧
    (∀ h s a, epGlobalCntEnd E hH hM hT δ s₀ initPolicy ω t₁ h s a ≤
      epGlobalCnt E hH hM hT δ s₀ initPolicy ω t₂ h s a) := by
  have hMH : 0 < M * H := Nat.mul_pos hM hH
  let k : ℕ := M * H - 1
  have hm_succ : t₁.1 * (M * H) + k + 1 = (t₁.1 + 1) * (M * H) := by
    have : k + 1 = M * H := Nat.sub_add_cancel hMH
    calc
      t₁.1 * (M * H) + k + 1 = t₁.1 * (M * H) + (k + 1) := by ring
      _ = t₁.1 * (M * H) + M * H := by rw [this]
      _ = (t₁.1 + 1) * (M * H) := by ring
  let m : ℕ := t₁.1 * (M * H) + k
  have hstep_eq : (execAt E hH hM hT δ s₀ initPolicy ((t₁.1 + 1) * (M * H)) ω).epochLocalCnt =
        epLocalCntEnd E hH hM hT δ s₀ initPolicy ω t₁ ∧
      (execAt E hH hM hT δ s₀ initPolicy ((t₁.1 + 1) * (M * H)) ω).epochGlobalCnt =
        epGlobalCntEnd E hH hM hT δ s₀ initPolicy ω t₁ := by
    rw [didSync_eq] at hsync
    rw [epLocalCntEnd_eq, epGlobalCntEnd_eq]
    rw [← hm_succ, execAt_succ] at hsync ⊢
    exact (execStep_sync_fields E hH hM hT δ s₀ m
      (execAt E hH hM hT δ s₀ initPolicy m ω) ω).1 hsync
  have hmono := execAt_cnt_mono E hH hM hT hδ0 hδ1 s₀ initPolicy ω
    (n₁ := (t₁.1 + 1) * (M * H)) (n₂ := t₂.1 * (M * H))
    (Nat.mul_le_mul_right _ hlt) (Nat.mul_le_mul_right _ (Nat.le_of_lt t₂.2))
  refine ⟨fun i h s a ↦ ?_, fun h s a ↦ ?_⟩
  · have h1 := hmono.2.2.2 i h s a
    rw [hstep_eq.1] at h1
    exact h1
  · have h1 := hmono.2.2.1 h s a
    rw [hstep_eq.2] at h1
    exact h1

/-- If episode `t` does not trigger synchronization, the next episode `t + 1` inherits the exact
same frozen epoch counters `epGlobalCnt` and `epLocalCnt`. -/
theorem epCnt_eq_of_not_didSync (E : FederatedMDP S A H M) (hH : 0 < H) (hM : 0 < M) (hT : 0 < T)
    (δ : ℝ) (s₀ : Fin T → S) (initPolicy : Policy S A H) (ω : FedTape S A H M T)
    (t : Fin T) (ht1 : t.1 + 1 < T)
    (hno : didSync E hH hM hT δ s₀ initPolicy ω t = false) :
    epGlobalCnt E hH hM hT δ s₀ initPolicy ω ⟨t.1 + 1, ht1⟩ =
      epGlobalCnt E hH hM hT δ s₀ initPolicy ω t ∧
    epLocalCnt E hH hM hT δ s₀ initPolicy ω ⟨t.1 + 1, ht1⟩ =
      epLocalCnt E hH hM hT δ s₀ initPolicy ω t := by
  have hMH : 0 < M * H := Nat.mul_pos hM hH
  let k : ℕ := M * H - 1
  have hk_lt : k < M * H := Nat.sub_lt hMH one_pos
  have hm_succ : t.1 * (M * H) + k + 1 = (t.1 + 1) * (M * H) := by
    have : k + 1 = M * H := Nat.sub_add_cancel hMH
    calc
      t.1 * (M * H) + k + 1 = t.1 * (M * H) + (k + 1) := by ring
      _ = t.1 * (M * H) + M * H := by rw [this]
      _ = (t.1 + 1) * (M * H) := by ring
  let m : ℕ := t.1 * (M * H) + k
  have hconst := execAt_epoch_const_in_episode E hH hM hT δ s₀ initPolicy ω t k hk_lt
  rw [didSync_eq] at hno
  rw [epGlobalCnt_eq, epLocalCnt_eq, epGlobalCnt_eq, epLocalCnt_eq]
  dsimp only
  rw [← hm_succ, execAt_succ] at hno ⊢
  have hsf := (execStep_sync_fields E hH hM hT δ s₀ m
    (execAt E hH hM hT δ s₀ initPolicy m ω) ω).2 hno
  exact ⟨hsf.1.trans hconst.2.2.2.1, hsf.2.trans hconst.2.2.2.2.1⟩

/-- Exact two-phase communication complexity bound on `eventCount` (matching Eq. (58)):
`ℭ(T) ≤ M |S| |A| H (2 + log₂ ν(δ, T)) + |S| |A| H max(0, log(M T / ν(δ, T)) / log(8 / 7))`. -/
theorem commCount_le_of_eventCount (E : FederatedMDP S A H M) (hH : 0 < H) (hM : 0 < M)
    (hT : 0 < T) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (s₀ : Fin T → S) (initPolicy : Policy S A H)
    {ω : FedTape S A H M T} (hcnt : ω ∈ eventCount E hH hM hT δ s₀ initPolicy) :
    let ν := syncThreshold (Fintype.card S) (Fintype.card A) H M T E.epsP δ
    (commCount E hH hM hT δ s₀ initPolicy ω : ℝ) ≤
      (M : ℝ) * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (H : ℝ) *
        (2 + Real.log ν / Real.log 2) +
      (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (H : ℝ) *
        max 0 (Real.log ((M : ℝ) * (T : ℝ) / ν) / Real.log (8 / 7)) := by
  classical
  intro ν
  have hS : 0 < Fintype.card S := Fintype.card_pos
  have hA : 0 < Fintype.card A := Fintype.card_pos
  have hν_ge : (182 : ℝ) ≤ ν := by
    have hbc := one_le_betaCount hS hA hH hM hT hδ0 hδ1 T
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have h1 : 0 ≤ 14 * E.epsP * (T : ℝ) * (H : ℝ) * (M : ℝ) := by
      have := E.epsP_nonneg; positivity
    have h2 : (182 : ℝ) ≤ 182 * (M : ℝ) * betaCount (Fintype.card S) (Fintype.card A) H M T δ T :=
      by nlinarith
    dsimp only [ν]; rw [syncThreshold_eq]; linarith
  have hν_pos : 0 < ν := by linarith
  have hlogν_pos : 0 < Real.log ν := Real.log_pos (by linarith)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog87_pos : 0 < Real.log (8 / 7) := Real.log_pos (by norm_num)
  let K₁ : Fin M × Fin H × S × A → Finset (Fin T) := fun ⟨i, h, s, a⟩ ↦
    Finset.univ.filter fun t : Fin T ↦
      didSync E hH hM hT δ s₀ initPolicy ω t = true ∧
      (epGlobalCnt E hH hM hT δ s₀ initPolicy ω t h s a : ℝ) < ν ∧
      epLocalCnt E hH hM hT δ s₀ initPolicy ω t i h s a <
        epLocalCntEnd E hH hM hT δ s₀ initPolicy ω t i h s a ∧
      2 * epLocalCnt E hH hM hT δ s₀ initPolicy ω t i h s a ≤
        epLocalCntEnd E hH hM hT δ s₀ initPolicy ω t i h s a
  let K₂ : Fin H × S × A → Finset (Fin T) := fun ⟨h, s, a⟩ ↦
    Finset.univ.filter fun t : Fin T ↦
      didSync E hH hM hT δ s₀ initPolicy ω t = true ∧
      ν ≤ (epGlobalCnt E hH hM hT δ s₀ initPolicy ω t h s a : ℝ) ∧
      ∃ i : Fin M,
        2 * epGlobalCnt E hH hM hT δ s₀ initPolicy ω t h s a ≤
          epEstGlobalCnt E hH hM hT δ s₀ initPolicy ω t i h s a
  have hcover : (Finset.univ.filter fun t : Fin T ↦
        didSync E hH hM hT δ s₀ initPolicy ω t = true) ⊆
      (Finset.univ.biUnion K₁) ∪ (Finset.univ.biUnion K₂) := by
    intro t ht
    rw [Finset.mem_filter] at ht
    have htrig := (didSync_eq_true_iff E hH hM hT δ s₀ initPolicy ω t).mp ht.2
    rw [syncTriggered_iff] at htrig
    rcases htrig with ⟨i, h, s, a, hphase1 | hphase2⟩
    · refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨⟨i, h, s, a⟩, Finset.mem_univ _, ?_⟩)
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, ht.2, hphase1⟩
    · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨⟨h, s, a⟩, Finset.mem_univ _, ?_⟩)
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, ht.2, hphase2.1, i, hphase2.2⟩
  -- Phase 1 bound for each `(i, h, s, a)`.
  have hK₁_bound : ∀ idx : Fin M × Fin H × S × A,
      ((K₁ idx).card : ℝ) ≤ 2 + Real.log ν / Real.log 2 := by
    rintro ⟨i, h, s, a⟩
    set k : ℕ := (K₁ ⟨i, h, s, a⟩).card
    by_cases hk2 : k < 2
    · have hk1 : k ≤ 1 := by omega
      have hkR : (k : ℝ) ≤ 1 := by exact_mod_cast hk1
      have hdiv_nn : 0 ≤ Real.log ν / Real.log 2 := div_nonneg hlogν_pos.le hlog2_pos.le
      linarith
    · push Not at hk2
      let e : Fin k ↪o Fin T := (K₁ ⟨i, h, s, a⟩).orderEmbOfFin rfl
      have he_mem : ∀ r : Fin k, e r ∈ K₁ ⟨i, h, s, a⟩ :=
        fun r ↦ Finset.orderEmbOfFin_mem (K₁ ⟨i, h, s, a⟩) rfl r
      have hpow : ∀ r : Fin k,
          2 ^ r.1 ≤ epLocalCntEnd E hH hM hT δ s₀ initPolicy ω (e r) i h s a := by
        intro ⟨r, hr⟩
        induction r with
        | zero =>
          have hmem := he_mem ⟨0, hr⟩
          rw [Finset.mem_filter] at hmem
          have hlt := hmem.2.2.2.1
          simp only [pow_zero]; omega
        | succ r ih =>
          have hr_lt : r < k := Nat.lt_of_succ_lt hr
          have hprev := ih hr_lt
          have hmem_prev := he_mem ⟨r, hr_lt⟩
          have hmem_cur := he_mem ⟨r + 1, hr⟩
          rw [Finset.mem_filter] at hmem_prev hmem_cur
          have he_lt : (e ⟨r, hr_lt⟩).1 < (e ⟨r + 1, hr⟩).1 :=
            e.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self r))
          have hle_ep := (epCnt_le_of_didSync_lt E hH hM hT hδ0 hδ1 s₀ initPolicy ω
            hmem_prev.2.1 he_lt).1 i h s a
          have hdoub := hmem_cur.2.2.2.2
          calc
            2 ^ (r + 1) = 2 * 2 ^ r := by ring
            _ ≤ 2 * epLocalCntEnd E hH hM hT δ s₀ initPolicy ω (e ⟨r, hr_lt⟩) i h s a :=
              Nat.mul_le_mul_left 2 hprev
            _ ≤ 2 * epLocalCnt E hH hM hT δ s₀ initPolicy ω (e ⟨r + 1, hr⟩) i h s a :=
              Nat.mul_le_mul_left 2 hle_ep
            _ ≤ epLocalCntEnd E hH hM hT δ s₀ initPolicy ω (e ⟨r + 1, hr⟩) i h s a := hdoub
      let r1 : Fin k := ⟨k - 2, by omega⟩
      let r2 : Fin k := ⟨k - 1, by omega⟩
      have hr12 : r1 < r2 := Fin.mk_lt_mk.mpr (by omega)
      have he12 : (e r1).1 < (e r2).1 := e.strictMono hr12
      have hmem1 := he_mem r1
      have hmem2 := he_mem r2
      rw [Finset.mem_filter] at hmem1 hmem2
      have hinv2 := execAt_tapeInvariant E hH hM hT hδ0 hδ1 s₀ initPolicy ω
        ((e r2).1 * (M * H)) (Nat.mul_le_mul_right _ (Nat.le_of_lt (e r2).2))
      have hloc_le_glob : epLocalCnt E hH hM hT δ s₀ initPolicy ω (e r2) i h s a ≤
          epGlobalCnt E hH hM hT δ s₀ initPolicy ω (e r2) h s a := by
        change (execAt E hH hM hT δ s₀ initPolicy ((e r2).1 * (M * H)) ω).epochLocalCnt i h s a ≤
          (execAt E hH hM hT δ s₀ initPolicy ((e r2).1 * (M * H)) ω).epochGlobalCnt h s a
        rw [hinv2.2.2.2.2.2.2.2.1 h s a]
        exact Finset.single_le_sum
          (f := fun i' ↦ (execAt E hH hM hT δ s₀ initPolicy
            ((e r2).1 * (M * H)) ω).epochLocalCnt i' h s a)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      have hpow_le : 2 ^ (k - 2) ≤ epGlobalCnt E hH hM hT δ s₀ initPolicy ω (e r2) h s a :=
        (hpow r1).trans ((epCnt_le_of_didSync_lt E hH hM hT hδ0 hδ1 s₀ initPolicy ω
          hmem1.2.1 he12).1 i h s a |>.trans hloc_le_glob)
      have hpow_lt_ν : ((2 : ℝ) ^ (k - 2)) < ν := by
        have h1 : ((2 : ℝ) ^ (k - 2)) ≤
            (epGlobalCnt E hH hM hT δ s₀ initPolicy ω (e r2) h s a : ℝ) := by
          exact_mod_cast hpow_le
        exact lt_of_le_of_lt h1 hmem2.2.2.1
      have hlog_le : ((k - 2 : ℕ) : ℝ) * Real.log 2 ≤ Real.log ν := by
        have h := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ (k - 2)) hpow_lt_ν.le
        rwa [Real.log_pow] at h
      have hsub_le : ((k - 2 : ℕ) : ℝ) ≤ Real.log ν / Real.log 2 :=
        (le_div_iff₀ hlog2_pos).mpr hlog_le
      have hk_cast : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by
        rw [Nat.cast_sub hk2]; norm_num
      linarith
  -- Phase 2 bound for each `(h, s, a)`.
  have hK₂_bound : ∀ idx : Fin H × S × A,
      ((K₂ idx).card : ℝ) ≤ max 0 (Real.log ((M : ℝ) * (T : ℝ) / ν) / Real.log (8 / 7)) := by
    rintro ⟨h, s, a⟩
    set k : ℕ := (K₂ ⟨h, s, a⟩).card
    by_cases hk0 : k = 0
    · rw [hk0, Nat.cast_zero]; exact le_max_left _ _
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      let e : Fin k ↪o Fin T := (K₂ ⟨h, s, a⟩).orderEmbOfFin rfl
      have he_mem : ∀ r : Fin k, e r ∈ K₂ ⟨h, s, a⟩ :=
        fun r ↦ Finset.orderEmbOfFin_mem (K₂ ⟨h, s, a⟩) rfl r
      have hstep_grow : ∀ r : Fin k,
          (8 / 7 : ℝ) * (epGlobalCnt E hH hM hT δ s₀ initPolicy ω (e r) h s a : ℝ) ≤
            (epGlobalCntEnd E hH hM hT δ s₀ initPolicy ω (e r) h s a : ℝ) := by
        intro r
        have hmem := he_mem r
        rw [Finset.mem_filter] at hmem
        rcases hmem.2.2 with ⟨hν_le, i, hdoub⟩
        have hce := hcnt (e r) i h s a
        rw [abs_le] at hce
        have hν_eq : 2 * E.epsP * (T : ℝ) * (H : ℝ) * (M : ℝ) +
            26 * (M : ℝ) * betaCount (Fintype.card S) (Fintype.card A) H M T δ T =
            (1 / 7 : ℝ) * ν := by
          dsimp only [ν]; rw [syncThreshold_eq]; ring
        have hdoubR : 2 * (epGlobalCnt E hH hM hT δ s₀ initPolicy ω (e r) h s a : ℝ) ≤
            (epEstGlobalCnt E hH hM hT δ s₀ initPolicy ω (e r) i h s a : ℝ) := by
          exact_mod_cast hdoub
        linarith
      have hpow : ∀ r : Fin k,
          ((8 / 7 : ℝ) ^ (r.1 + 1)) * ν ≤
            (epGlobalCntEnd E hH hM hT δ s₀ initPolicy ω (e r) h s a : ℝ) := by
        intro ⟨r, hr⟩
        induction r with
        | zero =>
          have hmem := he_mem ⟨0, hr⟩
          rw [Finset.mem_filter] at hmem
          have hg := hstep_grow ⟨0, hr⟩
          have hν_le := hmem.2.2.1
          simp only [zero_add, pow_one]
          linarith
        | succ r ih =>
          have hr_lt : r < k := Nat.lt_of_succ_lt hr
          have hprev := ih hr_lt
          have hmem_prev := he_mem ⟨r, hr_lt⟩
          rw [Finset.mem_filter] at hmem_prev
          have he_lt : (e ⟨r, hr_lt⟩).1 < (e ⟨r + 1, hr⟩).1 :=
            e.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self r))
          have hle_ep : (epGlobalCntEnd E hH hM hT δ s₀ initPolicy ω (e ⟨r, hr_lt⟩) h s a : ℝ) ≤
              (epGlobalCnt E hH hM hT δ s₀ initPolicy ω (e ⟨r + 1, hr⟩) h s a : ℝ) := by
            exact_mod_cast (epCnt_le_of_didSync_lt E hH hM hT hδ0 hδ1 s₀ initPolicy ω
              hmem_prev.2.1 he_lt).2 h s a
          have hg := hstep_grow ⟨r + 1, hr⟩
          calc
            (8 / 7 : ℝ) ^ (r + 1 + 1) * ν = (8 / 7 : ℝ) * ((8 / 7 : ℝ) ^ (r + 1) * ν) := by ring
            _ ≤ (8 / 7 : ℝ) *
                (epGlobalCntEnd E hH hM hT δ s₀ initPolicy ω (e ⟨r, hr_lt⟩) h s a : ℝ) :=
              mul_le_mul_of_nonneg_left hprev (by norm_num)
            _ ≤ (8 / 7 : ℝ) *
                (epGlobalCnt E hH hM hT δ s₀ initPolicy ω (e ⟨r + 1, hr⟩) h s a : ℝ) :=
              mul_le_mul_of_nonneg_left hle_ep (by norm_num)
            _ ≤ (epGlobalCntEnd E hH hM hT δ s₀ initPolicy ω (e ⟨r + 1, hr⟩) h s a : ℝ) := hg
      let rlast : Fin k := ⟨k - 1, by omega⟩
      have hlast_le_MT : epGlobalCntEnd E hH hM hT δ s₀ initPolicy ω (e rlast) h s a ≤ M * T := by
        have hinv := execAt_tapeInvariant E hH hM hT hδ0 hδ1 s₀ initPolicy ω
          (((e rlast).1 + 1) * (M * H)) (Nat.mul_le_mul_right _ (e rlast).2)
        change (execAt E hH hM hT δ s₀ initPolicy (((e rlast).1 + 1) * (M * H)) ω).globalCnt h s a ≤
          M * T
        rw [hinv.2.1 h s a]
        calc
          ∑ i' : Fin M, (execAt E hH hM hT δ s₀ initPolicy
              (((e rlast).1 + 1) * (M * H)) ω).localCnt i' h s a
              ≤ ∑ _i' : Fin M, ((e rlast).1 + 1) := Finset.sum_le_sum fun i' _ ↦
                (hinv.1 i' h s a).trans_eq (slotsBefore_mul_eq hH hM ((e rlast).1 + 1) i' h)
          _ = M * ((e rlast).1 + 1) := by simp [smul_eq_mul]
          _ ≤ M * T := Nat.mul_le_mul_left M (e rlast).2
      have hpow_le : (8 / 7 : ℝ) ^ k ≤ (M : ℝ) * (T : ℝ) / ν := by
        have h1 := hpow rlast
        have hr_eq : rlast.1 + 1 = k := by dsimp [rlast]; omega
        rw [hr_eq] at h1
        have h2 : (epGlobalCntEnd E hH hM hT δ s₀ initPolicy ω (e rlast) h s a : ℝ) ≤
            (M : ℝ) * (T : ℝ) := by exact_mod_cast hlast_le_MT
        rw [le_div_iff₀ hν_pos]
        exact h1.trans h2
      have hlog_le : (k : ℝ) * Real.log (8 / 7) ≤ Real.log ((M : ℝ) * (T : ℝ) / ν) := by
        have h := Real.log_le_log (by positivity : (0 : ℝ) < (8 / 7 : ℝ) ^ k) hpow_le
        rwa [Real.log_pow] at h
      exact ((le_div_iff₀ hlog87_pos).mpr hlog_le).trans (le_max_right _ _)
  -- Combine via union bound over `K₁` and `K₂`.
  have hcard_le : commCount E hH hM hT δ s₀ initPolicy ω ≤
      (∑ idx : Fin M × Fin H × S × A, (K₁ idx).card) +
      (∑ idx : Fin H × S × A, (K₂ idx).card) := by
    rw [commCount_eq]
    calc
      (Finset.univ.filter fun t : Fin T ↦ didSync E hH hM hT δ s₀ initPolicy ω t = true).card
          ≤ ((Finset.univ.biUnion K₁) ∪ (Finset.univ.biUnion K₂)).card :=
        Finset.card_le_card hcover
      _ ≤ (Finset.univ.biUnion K₁).card + (Finset.univ.biUnion K₂).card :=
        Finset.card_union_le _ _
      _ ≤ (∑ idx : Fin M × Fin H × S × A, (K₁ idx).card) +
          (∑ idx : Fin H × S × A, (K₂ idx).card) :=
        Nat.add_le_add Finset.card_biUnion_le Finset.card_biUnion_le
  have hcardR : (commCount E hH hM hT δ s₀ initPolicy ω : ℝ) ≤
      (∑ idx : Fin M × Fin H × S × A, ((K₁ idx).card : ℝ)) +
      (∑ idx : Fin H × S × A, ((K₂ idx).card : ℝ)) := by
    exact_mod_cast hcard_le
  have hsum1 : ∑ idx : Fin M × Fin H × S × A, ((K₁ idx).card : ℝ) ≤
      (M : ℝ) * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (H : ℝ) *
        (2 + Real.log ν / Real.log 2) := by
    calc
      ∑ idx : Fin M × Fin H × S × A, ((K₁ idx).card : ℝ)
          ≤ ∑ _idx : Fin M × Fin H × S × A, (2 + Real.log ν / Real.log 2) :=
        Finset.sum_le_sum fun idx _ ↦ hK₁_bound idx
      _ = (Fintype.card (Fin M × Fin H × S × A) : ℝ) * (2 + Real.log ν / Real.log 2) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = (M : ℝ) * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (H : ℝ) *
          (2 + Real.log ν / Real.log 2) := by
        simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]; ring
  have hsum2 : ∑ idx : Fin H × S × A, ((K₂ idx).card : ℝ) ≤
      (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (H : ℝ) *
        max 0 (Real.log ((M : ℝ) * (T : ℝ) / ν) / Real.log (8 / 7)) := by
    calc
      ∑ idx : Fin H × S × A, ((K₂ idx).card : ℝ)
          ≤ ∑ _idx : Fin H × S × A,
              max 0 (Real.log ((M : ℝ) * (T : ℝ) / ν) / Real.log (8 / 7)) :=
        Finset.sum_le_sum fun idx _ ↦ hK₂_bound idx
      _ = (Fintype.card (Fin H × S × A) : ℝ) *
          max 0 (Real.log ((M : ℝ) * (T : ℝ) / ν) / Real.log (8 / 7)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (H : ℝ) *
          max 0 (Real.log ((M : ℝ) * (T : ℝ) / ν) / Real.log (8 / 7)) := by
        simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]; ring
  linarith

/-- Explicit asymptotic form of **Lemma 4.1 (`lem:communication`, `main.tex` L838–840)** on
`eventCount`: `O(S A H log T + M S A H log(1 + ε_p T) + M S A H log(M H β^{count}(δ, T)))`. -/
theorem commCount_asymptotic_of_eventCount (E : FederatedMDP S A H M) (hH : 0 < H) (hM : 0 < M)
    (hT : 0 < T) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (s₀ : Fin T → S) (initPolicy : Policy S A H)
    {ω : FedTape S A H M T} (hcnt : ω ∈ eventCount E hH hM hT δ s₀ initPolicy) :
    (commCount E hH hM hT δ s₀ initPolicy ω : ℝ) ≤
      (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (H : ℝ) *
        (Real.log (T : ℝ) / Real.log (8 / 7)) +
      (M : ℝ) * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (H : ℝ) *
        (2 + (Real.log (182 * (M : ℝ) * (H : ℝ) *
          betaCount (Fintype.card S) (Fintype.card A) H M T δ T) +
          Real.log (1 + E.epsP * (T : ℝ))) / Real.log 2) := by
  have hbase := commCount_le_of_eventCount E hH hM hT hδ0 hδ1 s₀ initPolicy hcnt
  dsimp only at hbase
  set ν := syncThreshold (Fintype.card S) (Fintype.card A) H M T E.epsP δ
  set B := betaCount (Fintype.card S) (Fintype.card A) H M T δ T
  have hS : 0 < Fintype.card S := Fintype.card_pos
  have hA : 0 < Fintype.card A := Fintype.card_pos
  have hB1 : 1 ≤ B := one_le_betaCount hS hA hH hM hT hδ0 hδ1 T
  have hH1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hν_ge_M : (M : ℝ) ≤ ν := by
    have h1 : 0 ≤ 14 * E.epsP * (T : ℝ) * (H : ℝ) * (M : ℝ) := by
      have := E.epsP_nonneg; positivity
    have h2 : (M : ℝ) ≤ 182 * (M : ℝ) * B := by nlinarith
    dsimp only [ν]; rw [syncThreshold_eq]; linarith
  have hν_pos : 0 < ν := lt_of_lt_of_le (by positivity) hν_ge_M
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog87_pos : 0 < Real.log (8 / 7) := Real.log_pos (by norm_num)
  have hν_le : ν ≤ (182 * (M : ℝ) * (H : ℝ) * B) * (1 + E.epsP * (T : ℝ)) := by
    have h1 : 14 * E.epsP * (T : ℝ) * (H : ℝ) * (M : ℝ) ≤
        182 * (M : ℝ) * (H : ℝ) * B * (E.epsP * (T : ℝ)) := by
      have hMH_nn : 0 ≤ (M : ℝ) * (H : ℝ) * (E.epsP * (T : ℝ)) := by
        have := E.epsP_nonneg; positivity
      have h14 : (14 : ℝ) ≤ 182 * B := by linarith
      nlinarith
    have h2 : 182 * (M : ℝ) * B ≤ 182 * (M : ℝ) * (H : ℝ) * B := by
      have : 0 ≤ 182 * (M : ℝ) * B := by positivity
      nlinarith
    dsimp only [ν]; rw [syncThreshold_eq]; linarith
  have hlogν_le : Real.log ν ≤
      Real.log (182 * (M : ℝ) * (H : ℝ) * B) + Real.log (1 + E.epsP * (T : ℝ)) := by
    have hpos1 : 0 < 182 * (M : ℝ) * (H : ℝ) * B := by positivity
    have hpos2 : 0 < 1 + E.epsP * (T : ℝ) := by have := E.epsP_nonneg; positivity
    calc
      Real.log ν ≤ Real.log ((182 * (M : ℝ) * (H : ℝ) * B) * (1 + E.epsP * (T : ℝ))) :=
        Real.log_le_log hν_pos hν_le
      _ = Real.log (182 * (M : ℝ) * (H : ℝ) * B) + Real.log (1 + E.epsP * (T : ℝ)) :=
        Real.log_mul hpos1.ne' hpos2.ne'
  have hmax_le : max 0 (Real.log ((M : ℝ) * (T : ℝ) / ν) / Real.log (8 / 7)) ≤
      Real.log (T : ℝ) / Real.log (8 / 7) := by
    refine max_le (div_nonneg (Real.log_nonneg hT1) hlog87_pos.le) ?_
    refine div_le_div_of_nonneg_right ?_ hlog87_pos.le
    refine Real.log_le_log (by positivity) ?_
    rw [div_le_iff₀ hν_pos]
    nlinarith
  have hSAH : 0 ≤ (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (H : ℝ) := by positivity
  have hMSAH : 0 ≤ (M : ℝ) * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (H : ℝ) := by positivity
  have hterm1 : (M : ℝ) * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (H : ℝ) *
        (2 + Real.log ν / Real.log 2) ≤
      (M : ℝ) * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (H : ℝ) *
        (2 + (Real.log (182 * (M : ℝ) * (H : ℝ) * B) +
          Real.log (1 + E.epsP * (T : ℝ))) / Real.log 2) :=
    mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (div_le_div_of_nonneg_right hlogν_le hlog2_pos.le)) hMSAH
  have hterm2 : (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (H : ℝ) *
        max 0 (Real.log ((M : ℝ) * (T : ℝ) / ν) / Real.log (8 / 7)) ≤
      (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (H : ℝ) *
        (Real.log (T : ℝ) / Real.log (8 / 7)) :=
    mul_le_mul_of_nonneg_left hmax_le hSAH
  linarith

/-- **Lemma 4.1 (`lem:communication`)**: With probability at least `1 - δ`, the total number of
synchronization rounds `commCount` (`ℭ(T)`) of `Fed-UCBVI` satisfies both the exact two-phase bound
and the explicit `O(S A H log T + M S A H log(1 + ε_p T) + M S A H log(M H β^{count}(δ, T)))`
communication complexity bound. -/
theorem commComplexity_bound (E : FederatedMDP S A H M) (hH : 0 < H) (hM : 0 < M) (hT : 0 < T)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (s₀ : Fin T → S) (initPolicy : Policy S A H) :
    let ν := syncThreshold (Fintype.card S) (Fintype.card A) H M T E.epsP δ
    1 - ENNReal.ofReal δ ≤
      tapeMeasure E T {ω |
        (commCount E hH hM hT δ s₀ initPolicy ω : ℝ) ≤
          (M : ℝ) * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (H : ℝ) *
            (2 + Real.log ν / Real.log 2) +
          (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (H : ℝ) *
            max 0 (Real.log ((M : ℝ) * (T : ℝ) / ν) / Real.log (8 / 7)) ∧
        (commCount E hH hM hT δ s₀ initPolicy ω : ℝ) ≤
          (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (H : ℝ) *
            (Real.log (T : ℝ) / Real.log (8 / 7)) +
          (M : ℝ) * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (H : ℝ) *
            (2 + (Real.log (182 * (M : ℝ) * (H : ℝ) *
              betaCount (Fintype.card S) (Fintype.card A) H M T δ T) +
              Real.log (1 + E.epsP * (T : ℝ))) / Real.log 2)} := by
  intro ν
  refine (masterEvent_prob E hH hM hT hδ0 hδ1 s₀ initPolicy).trans (measure_mono ?_)
  intro ω hω
  have hcnt : ω ∈ eventCount E hH hM hT δ s₀ initPolicy := hω.1.2
  exact ⟨commCount_le_of_eventCount E hH hM hT hδ0 hδ1 s₀ initPolicy hcnt,
    commCount_asymptotic_of_eventCount E hH hM hT hδ0 hδ1 s₀ initPolicy hcnt⟩

end CommunicationAnalysis

end Papers.arxiv_2410_22908
