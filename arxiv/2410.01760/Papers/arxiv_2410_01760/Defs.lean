module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Skachkov, Denis Ponomaryov, Yuri
   Dorn, Alexander Demin, "Learning-Augmented Online Caching: New Upper Bounds",
   arXiv:2410.01760, https://arxiv.org/abs/2410.01760. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.DataStructure.Paging.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Learning-Augmented Online Caching: Core Definitions

Core problem model from Section 4 (`Sect:Statement`) and Section 5 (`Sec:Alg`) of
Skachkov, Ponomaryov, Dorn, and Demin, *Learning-Augmented Online Caching: New Upper Bounds*
(`arXiv:2410.01760`).

We use zero-based time indices `t : Fin T` for a request sequence `σ : Fin T → α` and real-valued
next-request predictions `ω : Fin T → ℝ` on a cache of capacity `k ≥ 1`. Every time-difference,
order comparison, and `L¹` prediction-error quantity is shift-invariant relative to the 1-based
indexing `1, ..., T` (with sentinel `T + 1`) used in the paper; in 0-based indexing the sentinel
for a page with no subsequent request is `T`.

## Main definitions

* `Papers.arxiv_2410_01760.nextReq`: next occurrence time `ν(t) ∈ (t, T]` of page `σ t`
  (sentinel `T` when no subsequent request exists).
* `Papers.arxiv_2410_01760.loss`, `rightLoss`, `leftLoss`, `totalLoss`: per-request and total
  oracle prediction losses `η(t)`, `η⁺(t)`, `η⁻(t)`, `η`.
* `Papers.arxiv_2410_01760.CacheTrace`: feasible demand-paging execution starting from the empty
  cache, tracking the last-request index sets `ℐ(t)` (`idxSet`) and per-step evictions `evicted`.
* `Papers.arxiv_2410_01760.IsBelady`, `beladyTrace`, `opt`: Belady's optimal offline eviction
  policy and its fault count `OPT`.
* `Papers.arxiv_2410_01760.IsBlindOracle`, `blindOracleTrace`: the `BlindOracle` algorithm,
  evicting a cached page maximizing the predicted next-request time `ω`.

## Main results

* `nextReq_injOn_lt`: `nextReq σ` is injective on indices `t` with `nextReq σ t < T`.
* `CacheTrace.validSchedule_pages` and `CacheTrace.scheduleCost_pages`: every `CacheTrace`
  projects to a valid schedule of `Cslib.DataStructure.Paging.problem α k` with identical fault
  count.
* `CacheTrace.exists_le_scheduleCost`: every valid offline schedule of
  `Cslib.DataStructure.Paging.problem α k` starting from `∅` admits a lazy `CacheTrace` of no
  greater cost.
-/

public section

namespace Papers.arxiv_2410_01760

open Cslib.DataStructure.Online Cslib.DataStructure.Paging

section NextRequest

variable {α : Type*} [DecidableEq α] {T : ℕ}

/-- Next occurrence time `ν(t)` of the page requested at step `t : Fin T`, or the sentinel `T`
when `σ t` is not requested again after `t`. -/
@[expose] def nextReq (σ : Fin T → α) (t : Fin T) : ℕ :=
  if h : (Finset.univ.filter (fun s : Fin T ↦ t < s ∧ σ s = σ t)).Nonempty then
    ((Finset.univ.filter (fun s : Fin T ↦ t < s ∧ σ s = σ t)).min' h).val
  else T

/-- `nextReq σ t` is always strictly greater than `t`. -/
theorem lt_nextReq (σ : Fin T → α) (t : Fin T) : t.val < nextReq σ t := by
  unfold nextReq; split_ifs with h
  · exact (Finset.mem_filter.mp (Finset.min'_mem _ h)).2.1
  · exact t.isLt

/-- `nextReq σ t` is at most `T`. -/
theorem nextReq_le (σ : Fin T → α) (t : Fin T) : nextReq σ t ≤ T := by
  unfold nextReq; split_ifs with h
  · exact (Finset.min' _ h).isLt.le
  · exact le_rfl

/-- Characterization of `nextReq σ t < T`: there is a later request for the same page. -/
theorem nextReq_lt_iff (σ : Fin T → α) (t : Fin T) :
    nextReq σ t < T ↔ ∃ s : Fin T, t < s ∧ σ s = σ t := by
  unfold nextReq
  split_ifs with h
  · constructor
    · intro _
      obtain ⟨s, hs⟩ := h
      exact ⟨s, (Finset.mem_filter.mp hs).2⟩
    · intro _
      exact (Finset.min' _ h).isLt
  · constructor
    · intro hlt
      exact (lt_irrefl T hlt).elim
    · rintro ⟨s, hts, heq⟩
      exact (h ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hts, heq⟩⟩).elim

/-- When `nextReq σ t < T`, the page at index `⟨nextReq σ t, h⟩` equals `σ t`. -/
theorem sigma_nextReq {σ : Fin T → α} {t : Fin T} (h : nextReq σ t < T) :
    σ ⟨nextReq σ t, h⟩ = σ t := by
  have hne : (Finset.univ.filter (fun s : Fin T ↦ t < s ∧ σ s = σ t)).Nonempty := by
    obtain ⟨s, hts, heq⟩ := (nextReq_lt_iff σ t).mp h
    exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hts, heq⟩⟩
  have hval : nextReq σ t = (Finset.min' _ hne).val := by
    unfold nextReq
    simp only [hne, ↓reduceDIte]
  have heq : (⟨nextReq σ t, h⟩ : Fin T) = Finset.min' _ hne := Fin.ext hval
  rw [heq]
  exact (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2.2

/-- Every later request for `σ t` occurs at or after `nextReq σ t`. -/
theorem nextReq_le_of_eq {σ : Fin T → α} {t s : Fin T} (hts : t < s) (heq : σ s = σ t) :
    nextReq σ t ≤ s.val := by
  have hs : s ∈ Finset.univ.filter (fun u : Fin T ↦ t < u ∧ σ u = σ t) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ s, hts, heq⟩
  have hne : (Finset.univ.filter (fun u : Fin T ↦ t < u ∧ σ u = σ t)).Nonempty := ⟨s, hs⟩
  unfold nextReq
  simp only [hne, ↓reduceDIte]
  exact Finset.min'_le _ s hs

/-- No request strictly between `t` and `nextReq σ t` asks for page `σ t`. -/
theorem sigma_ne_of_lt_of_lt_nextReq {σ : Fin T → α} {t s : Fin T}
    (hts : t < s) (hs : s.val < nextReq σ t) : σ s ≠ σ t :=
  fun heq ↦ not_le_of_gt hs (nextReq_le_of_eq hts heq)

/-- If two requests `i, j` have the same finite next-request time `< T`, then `i = j`. -/
theorem eq_of_nextReq_eq_of_lt {σ : Fin T → α} {i j : Fin T}
    (h : nextReq σ i = nextReq σ j) (hi : nextReq σ i < T) : i = j := by
  have hj : nextReq σ j < T := h ▸ hi
  have hσ : σ i = σ j := by
    have h1 := sigma_nextReq hi
    have h2 := sigma_nextReq hj
    have heq : (⟨nextReq σ i, hi⟩ : Fin T) = ⟨nextReq σ j, hj⟩ := Fin.ext h
    rw [heq] at h1
    exact h1.symm.trans h2
  rcases lt_trichotomy i j with hij | rfl | hji
  · have hle := nextReq_le_of_eq hij hσ.symm
    have hlt := lt_nextReq σ j
    omega
  · rfl
  · have hle := nextReq_le_of_eq hji hσ
    have hlt := lt_nextReq σ i
    omega

/-- `nextReq σ` is injective on `{t : Fin T | nextReq σ t < T}`. -/
theorem nextReq_injOn_lt (σ : Fin T → α) :
    Set.InjOn (nextReq σ) {t : Fin T | nextReq σ t < T} :=
  fun _ hi _ _ h ↦ eq_of_nextReq_eq_of_lt h hi

end NextRequest

section PredictionLoss

variable {α : Type*} [DecidableEq α] {T : ℕ}

/-- Oracle `L¹` prediction loss `η(t) = |ν(t) - ω(t)|` on request `t`. -/
@[expose] def loss (σ : Fin T → α) (ω : Fin T → ℝ) (t : Fin T) : ℝ :=
  |(nextReq σ t : ℝ) - ω t|

/-- Right (over-prediction) loss `η⁺(t) = max(ω(t) - ν(t), 0)`. -/
@[expose] def rightLoss (σ : Fin T → α) (ω : Fin T → ℝ) (t : Fin T) : ℝ :=
  max (ω t - (nextReq σ t : ℝ)) 0

/-- Left (under-prediction) loss `η⁻(t) = max(ν(t) - ω(t), 0)`. -/
@[expose] def leftLoss (σ : Fin T → α) (ω : Fin T → ℝ) (t : Fin T) : ℝ :=
  max ((nextReq σ t : ℝ) - ω t) 0

/-- Total prediction loss `η = ∑ t, η(t)`. -/
@[expose] def totalLoss (σ : Fin T → α) (ω : Fin T → ℝ) : ℝ :=
  ∑ t : Fin T, loss σ ω t

theorem loss_nonneg (σ : Fin T → α) (ω : Fin T → ℝ) (t : Fin T) : 0 ≤ loss σ ω t := abs_nonneg _

theorem rightLoss_nonneg (σ : Fin T → α) (ω : Fin T → ℝ) (t : Fin T) : 0 ≤ rightLoss σ ω t :=
  le_max_right _ _

theorem leftLoss_nonneg (σ : Fin T → α) (ω : Fin T → ℝ) (t : Fin T) : 0 ≤ leftLoss σ ω t :=
  le_max_right _ _

theorem totalLoss_nonneg (σ : Fin T → α) (ω : Fin T → ℝ) : 0 ≤ totalLoss σ ω :=
  Finset.sum_nonneg fun t _ ↦ loss_nonneg σ ω t

theorem sub_le_rightLoss (σ : Fin T → α) (ω : Fin T → ℝ) (t : Fin T) :
    ω t - (nextReq σ t : ℝ) ≤ rightLoss σ ω t := le_max_left _ _

theorem sub_le_leftLoss (σ : Fin T → α) (ω : Fin T → ℝ) (t : Fin T) :
    (nextReq σ t : ℝ) - ω t ≤ leftLoss σ ω t := le_max_left _ _

/-- Fundamental decomposition `η(t) = η⁺(t) + η⁻(t)`. -/
theorem loss_eq_rightLoss_add_leftLoss (σ : Fin T → α) (ω : Fin T → ℝ) (t : Fin T) :
    loss σ ω t = rightLoss σ ω t + leftLoss σ ω t := by
  unfold loss rightLoss leftLoss
  rcases le_total (nextReq σ t : ℝ) (ω t) with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h),
      max_eq_right (sub_nonpos.mpr h)]
    ring
  · rw [abs_of_nonneg (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h),
      max_eq_left (sub_nonneg.mpr h)]
    ring

theorem rightLoss_le_loss (σ : Fin T → α) (ω : Fin T → ℝ) (t : Fin T) :
    rightLoss σ ω t ≤ loss σ ω t := by
  rw [loss_eq_rightLoss_add_leftLoss]; linarith [leftLoss_nonneg σ ω t]

theorem leftLoss_le_loss (σ : Fin T → α) (ω : Fin T → ℝ) (t : Fin T) :
    leftLoss σ ω t ≤ loss σ ω t := by
  rw [loss_eq_rightLoss_add_leftLoss]; linarith [rightLoss_nonneg σ ω t]

theorem sum_rightLoss_add_sum_leftLoss (σ : Fin T → α) (ω : Fin T → ℝ) :
    (∑ t : Fin T, rightLoss σ ω t) + (∑ t : Fin T, leftLoss σ ω t) = totalLoss σ ω := by
  rw [← Finset.sum_add_distrib, totalLoss]
  exact Finset.sum_congr rfl fun t _ ↦ (loss_eq_rightLoss_add_leftLoss σ ω t).symm

end PredictionLoss

section CacheExecution

/-- A feasible demand-paging execution starting from the empty cache on request sequence
`σ : Fin T → α` with cache capacity `k`, tracking the last-request index sets `ℐ(t)` (`idxSet`)
and single-page evictions (`evicted`).

`idxSet t` is the index set after processing the first `t` requests `0, ..., t - 1`, so before
processing request `t : Fin T` the active cache index set is `idxSet t.castSucc` and after
processing `t` it is `idxSet t.succ`. -/
@[ext]
structure CacheTrace {α : Type*} (k : ℕ) {T : ℕ} (σ : Fin T → α) where
  /-- Last-request index set `ℐ(t)` after processing the first `t` requests (`0 ≤ t ≤ T`). -/
  idxSet : Fin (T + 1) → Finset (Fin T)
  /-- Index `j ∈ idxSet t.castSucc` evicted while serving request `t`, or `none` on hits and
  non-full cache insertions. -/
  evicted : Fin T → Option (Fin T)
  /-- Initial cache is empty. -/
  idxSet_zero : idxSet 0 = ∅
  /-- Cache hit transition: if `j ∈ idxSet t.castSucc` has `σ j = σ t`, no page is evicted and
  `j` is refreshed to `t`. -/
  step_hit : ∀ (t : Fin T) (j : Fin T), j ∈ idxSet t.castSucc → σ j = σ t →
    evicted t = none ∧ idxSet t.succ = insert t ((idxSet t.castSucc).erase j)
  /-- Non-full cache miss transition: if `σ t` is absent and the cache has fewer than `k` pages,
  `t` is inserted without eviction. -/
  step_insert : ∀ (t : Fin T), (∀ j ∈ idxSet t.castSucc, σ j ≠ σ t) →
    (idxSet t.castSucc).card < k →
    evicted t = none ∧ idxSet t.succ = insert t (idxSet t.castSucc)
  /-- Full cache miss transition: if `σ t` is absent and the cache has at least `k` pages,
  a single resident index `j ∈ idxSet t.castSucc` is evicted and replaced by `t`. -/
  step_evict : ∀ (t : Fin T), (∀ j ∈ idxSet t.castSucc, σ j ≠ σ t) →
    k ≤ (idxSet t.castSucc).card →
    ∃ j ∈ idxSet t.castSucc,
      evicted t = some j ∧ idxSet t.succ = insert t ((idxSet t.castSucc).erase j)

namespace CacheTrace

section Basic

variable {α : Type*} {k T : ℕ} {σ : Fin T → α} (tr : CacheTrace k σ)

/-- Every index `i ∈ tr.idxSet t` occurred strictly before `t`. -/
theorem lt_of_mem_idxSet : ∀ (t : Fin (T + 1)) {i : Fin T}, i ∈ tr.idxSet t → i.val < t.val := by
  classical
  intro t
  induction t using Fin.induction with
  | zero =>
    intro i hi
    rw [tr.idxSet_zero] at hi
    exact absurd hi (Finset.notMem_empty i)
  | succ t ih =>
    intro i hi
    by_cases hhit : ∃ j ∈ tr.idxSet t.castSucc, σ j = σ t
    · obtain ⟨j, hj, hσj⟩ := hhit
      rw [(tr.step_hit t j hj hσj).2] at hi
      rcases Finset.mem_insert.mp hi with rfl | hi'
      · exact Nat.lt_succ_self i.val
      · exact Nat.lt_succ_of_lt (ih (Finset.mem_of_mem_erase hi'))
    · push Not at hhit
      by_cases hlt : (tr.idxSet t.castSucc).card < k
      · rw [(tr.step_insert t hhit hlt).2] at hi
        rcases Finset.mem_insert.mp hi with rfl | hi'
        · exact Nat.lt_succ_self i.val
        · exact Nat.lt_succ_of_lt (ih hi')
      · obtain ⟨j, _, _, hidx⟩ := tr.step_evict t hhit (Nat.le_of_not_lt hlt)
        rw [hidx] at hi
        rcases Finset.mem_insert.mp hi with rfl | hi'
        · exact Nat.lt_succ_self i.val
        · exact Nat.lt_succ_of_lt (ih (Finset.mem_of_mem_erase hi'))

/-- The current index `t` is never already in `tr.idxSet t.castSucc`. -/
theorem notMem_idxSet_self (t : Fin T) : t ∉ tr.idxSet t.castSucc :=
  fun h ↦ Nat.lt_irrefl t.val (tr.lt_of_mem_idxSet t.castSucc h)

/-- `σ` is injective on `tr.idxSet t` (at most one index per cached page). -/
theorem injOn_idxSet : ∀ (t : Fin (T + 1)), Set.InjOn σ (tr.idxSet t : Set (Fin T)) := by
  classical
  intro t
  induction t using Fin.induction with
  | zero =>
    intro a ha
    rw [tr.idxSet_zero] at ha
    exact absurd ha (Finset.notMem_empty a)
  | succ t ih =>
    by_cases hhit : ∃ j ∈ tr.idxSet t.castSucc, σ j = σ t
    · obtain ⟨j, hj, hσj⟩ := hhit
      rw [(tr.step_hit t j hj hσj).2]
      intro a ha b hb hab
      rcases Finset.mem_insert.mp ha with rfl | ha' <;>
        rcases Finset.mem_insert.mp hb with rfl | hb'
      · rfl
      · have hbj := Finset.ne_of_mem_erase hb'
        have hmem := Finset.mem_of_mem_erase hb'
        exact (hbj (ih hmem hj (hab.symm.trans hσj.symm))).elim
      · have haj := Finset.ne_of_mem_erase ha'
        have hmem := Finset.mem_of_mem_erase ha'
        exact (haj (ih hmem hj (hab.trans hσj.symm))).elim
      · exact ih (Finset.mem_of_mem_erase ha') (Finset.mem_of_mem_erase hb') hab
    · push Not at hhit
      by_cases hlt : (tr.idxSet t.castSucc).card < k
      · rw [(tr.step_insert t hhit hlt).2]
        intro a ha b hb hab
        rcases Finset.mem_insert.mp ha with rfl | ha' <;>
          rcases Finset.mem_insert.mp hb with rfl | hb'
        · rfl
        · exact (hhit b hb' hab.symm).elim
        · exact (hhit a ha' hab).elim
        · exact ih ha' hb' hab
      · obtain ⟨j, _, _, hidx⟩ := tr.step_evict t hhit (Nat.le_of_not_lt hlt)
        rw [hidx]
        intro a ha b hb hab
        rcases Finset.mem_insert.mp ha with rfl | ha' <;>
          rcases Finset.mem_insert.mp hb with rfl | hb'
        · rfl
        · exact (hhit b (Finset.mem_of_mem_erase hb') hab.symm).elim
        · exact (hhit a (Finset.mem_of_mem_erase ha') hab).elim
        · exact ih (Finset.mem_of_mem_erase ha') (Finset.mem_of_mem_erase hb') hab

/-- Cache capacity bound: `(tr.idxSet t).card ≤ k` for all `t`. -/
theorem card_idxSet_le : ∀ (t : Fin (T + 1)), (tr.idxSet t).card ≤ k := by
  classical
  intro t
  induction t using Fin.induction with
  | zero =>
    rw [tr.idxSet_zero, Finset.card_empty]
    exact Nat.zero_le k
  | succ t ih =>
    by_cases hhit : ∃ j ∈ tr.idxSet t.castSucc, σ j = σ t
    · obtain ⟨j, hj, hσj⟩ := hhit
      rw [(tr.step_hit t j hj hσj).2]
      have hnt : t ∉ (tr.idxSet t.castSucc).erase j :=
        fun h ↦ tr.notMem_idxSet_self t (Finset.mem_of_mem_erase h)
      rw [Finset.card_insert_of_notMem hnt, Finset.card_erase_add_one hj]
      exact ih
    · push Not at hhit
      by_cases hlt : (tr.idxSet t.castSucc).card < k
      · rw [(tr.step_insert t hhit hlt).2, Finset.card_insert_of_notMem (tr.notMem_idxSet_self t)]
        exact hlt
      · obtain ⟨j, hj, _, hidx⟩ := tr.step_evict t hhit (Nat.le_of_not_lt hlt)
        rw [hidx]
        have hnt : t ∉ (tr.idxSet t.castSucc).erase j :=
          fun h ↦ tr.notMem_idxSet_self t (Finset.mem_of_mem_erase h)
        rw [Finset.card_insert_of_notMem hnt, Finset.card_erase_add_one hj]
        exact ih

/-- Every index `t` is inserted into `tr.idxSet t.succ`. -/
theorem mem_idxSet_succ_self (t : Fin T) : t ∈ tr.idxSet t.succ := by
  classical
  by_cases hhit : ∃ j ∈ tr.idxSet t.castSucc, σ j = σ t
  · obtain ⟨j, hj, hσj⟩ := hhit
    rw [(tr.step_hit t j hj hσj).2]
    exact Finset.mem_insert_self t _
  · push Not at hhit
    by_cases hlt : (tr.idxSet t.castSucc).card < k
    · rw [(tr.step_insert t hhit hlt).2]
      exact Finset.mem_insert_self t _
    · obtain ⟨j, _, _, hidx⟩ := tr.step_evict t hhit (Nat.le_of_not_lt hlt)
      rw [hidx]
      exact Finset.mem_insert_self t _

/-- If `i ∈ tr.idxSet t.castSucc` and `i ∉ tr.idxSet t.succ`, then either `σ i = σ t` (hit)
or `tr.evicted t = some i` (eviction). -/
theorem mem_idxSet_sdiff_succ {t i : Fin T}
    (h₁ : i ∈ tr.idxSet t.castSucc) (h₂ : i ∉ tr.idxSet t.succ) :
    σ i = σ t ∨ tr.evicted t = some i := by
  classical
  by_cases hhit : ∃ j ∈ tr.idxSet t.castSucc, σ j = σ t
  · obtain ⟨j, hj, hσj⟩ := hhit
    rw [(tr.step_hit t j hj hσj).2] at h₂
    by_cases hij : i = j
    · exact Or.inl (hij ▸ hσj)
    · exact absurd (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hij, h₁⟩)) h₂
  · push Not at hhit
    by_cases hlt : (tr.idxSet t.castSucc).card < k
    · rw [(tr.step_insert t hhit hlt).2] at h₂
      exact absurd (Finset.mem_insert_of_mem h₁) h₂
    · obtain ⟨j, _, hev, hidx⟩ := tr.step_evict t hhit (Nat.le_of_not_lt hlt)
      rw [hidx] at h₂
      by_cases hij : i = j
      · exact Or.inr (hij ▸ hev)
      · exact absurd (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hij, h₁⟩)) h₂

/-- Once an index `i` leaves `tr.idxSet`, it never reappears at a later time. -/
theorem mem_idxSet_of_le_of_mem {i : Fin T} {t₁ t₂ : Fin (T + 1)}
    (ht₁ : i.val < t₁.val) (ht₁₂ : t₁ ≤ t₂) (h₂ : i ∈ tr.idxSet t₂) :
    i ∈ tr.idxSet t₁ := by
  classical
  induction t₂ using Fin.induction with
  | zero =>
    have : t₁ = 0 := Fin.ext (Nat.eq_zero_of_le_zero ht₁₂)
    subst this
    omega
  | succ t₂ ih =>
    rcases eq_or_lt_of_le ht₁₂ with rfl | hlt
    · exact h₂
    · have hle : t₁ ≤ t₂.castSucc := Nat.le_of_lt_succ hlt
      have hne : i ≠ t₂ := fun heq ↦ by
        subst heq
        have : t₁.val ≤ i.val := hle
        omega
      have hmem_prev : i ∈ tr.idxSet t₂.castSucc := by
        by_cases hhit : ∃ j ∈ tr.idxSet t₂.castSucc, σ j = σ t₂
        · obtain ⟨j, hj, hσj⟩ := hhit
          rw [(tr.step_hit t₂ j hj hσj).2] at h₂
          exact Finset.mem_of_mem_erase ((Finset.mem_insert.mp h₂).resolve_left hne)
        · push Not at hhit
          by_cases hcard : (tr.idxSet t₂.castSucc).card < k
          · rw [(tr.step_insert t₂ hhit hcard).2] at h₂
            exact (Finset.mem_insert.mp h₂).resolve_left hne
          · obtain ⟨j, _, _, hidx⟩ := tr.step_evict t₂ hhit (Nat.le_of_not_lt hcard)
            rw [hidx] at h₂
            exact Finset.mem_of_mem_erase ((Finset.mem_insert.mp h₂).resolve_left hne)
      exact ih hle hmem_prev

/-- An index `j` is evicted at most once across the entire execution. -/
theorem eq_of_evicted_eq_some {t₁ t₂ j : Fin T}
    (h₁ : tr.evicted t₁ = some j) (h₂ : tr.evicted t₂ = some j) : t₁ = t₂ := by
  classical
  have hspec : ∀ {t x : Fin T}, tr.evicted t = some x →
      x ∈ tr.idxSet t.castSucc ∧ tr.idxSet t.succ = insert t ((tr.idxSet t.castSucc).erase x) := by
    intro t x hx
    by_cases hhit : ∃ y ∈ tr.idxSet t.castSucc, σ y = σ t
    · obtain ⟨y, hy, hσy⟩ := hhit
      rw [(tr.step_hit t y hy hσy).1] at hx
      cases hx
    · push Not at hhit
      by_cases hlt : (tr.idxSet t.castSucc).card < k
      · rw [(tr.step_insert t hhit hlt).1] at hx
        cases hx
      · obtain ⟨y, hy, hev, hidx⟩ := tr.step_evict t hhit (Nat.le_of_not_lt hlt)
        rw [hev] at hx
        cases Option.some.inj hx
        exact ⟨hy, hidx⟩
  rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
  · exfalso
    obtain ⟨hj₁, hidx₁⟩ := hspec h₁
    obtain ⟨hj₂, _⟩ := hspec h₂
    have hlt_j : j.val < t₁.succ.val := Nat.lt_succ_of_lt (tr.lt_of_mem_idxSet t₁.castSucc hj₁)
    have hmem := tr.mem_idxSet_of_le_of_mem hlt_j hlt hj₂
    rw [hidx₁] at hmem
    rcases Finset.mem_insert.mp hmem with rfl | hmem'
    · exact tr.notMem_idxSet_self j hj₁
    · exact Finset.notMem_erase j _ hmem'
  · rfl
  · exfalso
    obtain ⟨hj₁, _⟩ := hspec h₁
    obtain ⟨hj₂, hidx₂⟩ := hspec h₂
    have hlt_j : j.val < t₂.succ.val := Nat.lt_succ_of_lt (tr.lt_of_mem_idxSet t₂.castSucc hj₂)
    have hmem := tr.mem_idxSet_of_le_of_mem hlt_j hgt hj₁
    rw [hidx₂] at hmem
    rcases Finset.mem_insert.mp hmem with rfl | hmem'
    · exact tr.notMem_idxSet_self j hj₂
    · exact Finset.notMem_erase j _ hmem'

end Basic

section WithDecidableEq

variable {α : Type*} [DecidableEq α] {k T : ℕ} {σ : Fin T → α} (tr : CacheTrace k σ)

/-- Observable page cache `𝒞(t) = {σ(i) | i ∈ ℐ(t)}` after processing the first `t` requests. -/
@[expose] def cache (t : Fin (T + 1)) : Finset α :=
  (tr.idxSet t).image σ

/-- Whether step `t` is a cache miss (`σ t ∉ 𝒞(t)`). -/
@[expose] def isMiss (t : Fin T) : Prop :=
  σ t ∉ tr.cache t.castSucc

instance (t : Fin T) : Decidable (tr.isMiss t) :=
  inferInstanceAs (Decidable (σ t ∉ (tr.idxSet t.castSucc).image σ))

/-- Whether step `t` is a cache miss when the cache is already full (causing an eviction). -/
@[expose] def isEvictStep (t : Fin T) : Prop :=
  (tr.evicted t).isSome

instance (t : Fin T) : Decidable (tr.isEvictStep t) :=
  inferInstanceAs (Decidable (tr.evicted t).isSome)

/-- Total number of cache misses `OBJ` up to (not including) step `m : Fin (T + 1)`. -/
def objUpTo (m : Fin (T + 1)) : ℕ :=
  (Finset.univ.filter (fun t : Fin T ↦ t.val < m.val ∧ tr.isMiss t)).card

/-- Total number of cache misses `OBJ` over the entire sequence `σ`. -/
@[expose] def obj : ℕ :=
  (Finset.univ.filter (fun t : Fin T ↦ tr.isMiss t)).card

/-- Total number of evictions performed by `tr`. -/
@[expose] def evictionCount : ℕ :=
  (Finset.univ.filter (fun t : Fin T ↦ tr.isEvictStep t)).card

theorem obj_eq_card_filter : tr.obj = (Finset.univ.filter (fun t : Fin T ↦ tr.isMiss t)).card := rfl

omit [DecidableEq α] in
theorem evictionCount_eq_card_filter :
    tr.evictionCount = (Finset.univ.filter (fun t : Fin T ↦ tr.isEvictStep t)).card := rfl

omit [DecidableEq α] in
theorem isEvictStep_iff (t : Fin T) : tr.isEvictStep t ↔ (tr.evicted t).isSome = true := Iff.rfl

theorem mem_cache_iff (t : Fin (T + 1)) (p : α) : p ∈ tr.cache t ↔ ∃ i ∈ tr.idxSet t, σ i = p := by
  simp only [cache, Finset.mem_image]

theorem isMiss_iff (t : Fin T) : tr.isMiss t ↔ ∀ j ∈ tr.idxSet t.castSucc, σ j ≠ σ t := by
  simp only [isMiss, mem_cache_iff, not_exists, not_and]

/-- The number of pages in `tr.cache t` equals `(tr.idxSet t).card`. -/
theorem card_cache_eq (t : Fin (T + 1)) : (tr.cache t).card = (tr.idxSet t).card :=
  Finset.card_image_of_injOn (tr.injOn_idxSet t)

theorem objUpTo_zero : tr.objUpTo 0 = 0 := by
  simp only [objUpTo, Fin.val_zero, Nat.not_lt_zero, false_and, Finset.filter_false,
    Finset.card_empty]

theorem objUpTo_last : tr.objUpTo (Fin.last T) = tr.obj := by
  simp only [objUpTo, obj, Fin.val_last]
  congr 1
  ext t
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, t.isLt]

theorem objUpTo_succ (t : Fin T) :
    tr.objUpTo t.succ = tr.objUpTo t.castSucc + if tr.isMiss t then 1 else 0 := by
  unfold objUpTo
  have hsub : Finset.univ.filter (fun s : Fin T ↦ s.val < t.succ.val ∧ tr.isMiss s) =
      (Finset.univ.filter (fun s : Fin T ↦ s.val < t.castSucc.val ∧ tr.isMiss s)) ∪
      (if tr.isMiss t then {t} else ∅) := by
    ext s
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.val_succ, Fin.val_castSucc]
    by_cases hst : s = t
    · subst hst
      by_cases hm : tr.isMiss s <;> simp [hm]
    · have hne : s.val ≠ t.val := fun h ↦ hst (Fin.ext h)
      by_cases hm : tr.isMiss t <;> simp [hm, hst] <;> omega
  rw [hsub, Finset.card_union_of_disjoint]
  · split_ifs <;> simp
  · rw [Finset.disjoint_left]
    intro s hs₁ hs₂
    have hlt := (Finset.mem_filter.mp hs₁).2.1
    split_ifs at hs₂ with hm
    · simp only [Finset.mem_singleton] at hs₂
      subst hs₂
      exact Nat.lt_irrefl _ hlt
    · exact absurd hs₂ (Finset.notMem_empty s)

/-- Every index `i ∈ tr.idxSet t` has `t ≤ nextReq σ i`. -/
theorem le_nextReq_of_mem_idxSet :
    ∀ (t : Fin (T + 1)) {i : Fin T}, i ∈ tr.idxSet t → t.val ≤ nextReq σ i := by
  intro t
  induction t using Fin.induction with
  | zero =>
    intro i hi
    rw [tr.idxSet_zero] at hi
    exact absurd hi (Finset.notMem_empty i)
  | succ t ih =>
    intro i hi
    have hstep : ∀ x ∈ tr.idxSet t.succ, x = t ∨ (x ∈ tr.idxSet t.castSucc ∧ σ x ≠ σ t) := by
      intro x hx
      by_cases hhit : ∃ j ∈ tr.idxSet t.castSucc, σ j = σ t
      · obtain ⟨j, hj, hσj⟩ := hhit
        rw [(tr.step_hit t j hj hσj).2] at hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact Or.inl rfl
        · refine Or.inr ⟨Finset.mem_of_mem_erase hx', fun heq ↦ ?_⟩
          exact Finset.ne_of_mem_erase hx'
            (tr.injOn_idxSet t.castSucc (Finset.mem_of_mem_erase hx') hj (heq.trans hσj.symm))
      · push Not at hhit
        by_cases hlt : (tr.idxSet t.castSucc).card < k
        · rw [(tr.step_insert t hhit hlt).2] at hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact Or.inl rfl
          · exact Or.inr ⟨hx', hhit x hx'⟩
        · obtain ⟨j, _, _, hidx⟩ := tr.step_evict t hhit (Nat.le_of_not_lt hlt)
          rw [hidx] at hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact Or.inl rfl
          · exact Or.inr ⟨Finset.mem_of_mem_erase hx', hhit x (Finset.mem_of_mem_erase hx')⟩
    rcases hstep i hi with rfl | ⟨hi', hne⟩
    · exact lt_nextReq σ i
    · have hle : t.val ≤ nextReq σ i := by
        simpa only [Fin.val_castSucc] using ih hi'
      have hne_val : nextReq σ i ≠ t.val := by
        intro heq
        have hltT : nextReq σ i < T := by omega
        have hσ := sigma_nextReq hltT
        have hfin : (⟨nextReq σ i, hltT⟩ : Fin T) = t := Fin.ext heq
        rw [hfin] at hσ
        exact hne hσ.symm
      rw [Fin.val_succ]
      omega

/-- Exact size of `tr.idxSet t`: it equals `min k (distinct pages requested before t)`. -/
theorem card_idxSet_eq_min_distinct :
    ∀ (t : Fin (T + 1)),
      (tr.idxSet t).card =
        min k ((Finset.univ.filter (fun s : Fin T ↦ s.val < t.val)).image σ).card := by
  intro t
  induction t using Fin.induction with
  | zero =>
    have h0 : Finset.univ.filter (fun s : Fin T ↦ s.val < (0 : Fin (T + 1)).val) = ∅ := by
      ext s
      simp
    rw [tr.idxSet_zero, h0, Finset.image_empty, Finset.card_empty, Finset.card_empty, Nat.min_zero]
  | succ t ih =>
    have hfilt : Finset.univ.filter (fun s : Fin T ↦ s.val < t.succ.val) =
        insert t (Finset.univ.filter (fun s : Fin T ↦ s.val < t.castSucc.val)) := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.val_succ, Fin.val_castSucc]
      constructor
      · intro h
        by_cases hst : s = t
        · exact Or.inl hst
        · exact Or.inr (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp h) (fun heq ↦ hst (Fin.ext heq)))
      · rintro (rfl | h)
        · exact Nat.lt_succ_self _
        · exact Nat.lt_succ_of_lt h
    have hsub_seen : tr.cache t.castSucc ⊆
        (Finset.univ.filter (fun s : Fin T ↦ s.val < t.castSucc.val)).image σ := by
      intro p hp
      obtain ⟨i, hi, rfl⟩ := (tr.mem_cache_iff t.castSucc p).mp hp
      exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr
        ⟨Finset.mem_univ i, tr.lt_of_mem_idxSet t.castSucc hi⟩, rfl⟩
    rw [hfilt, Finset.image_insert]
    by_cases hhit : ∃ j ∈ tr.idxSet t.castSucc, σ j = σ t
    · obtain ⟨j, hj, hσj⟩ := hhit
      have hseen : σ t ∈ (Finset.univ.filter (fun s : Fin T ↦ s.val < t.castSucc.val)).image σ :=
        hsub_seen ((tr.mem_cache_iff t.castSucc (σ t)).mpr ⟨j, hj, hσj⟩)
      rw [Finset.insert_eq_of_mem hseen, (tr.step_hit t j hj hσj).2]
      have hnt : t ∉ (tr.idxSet t.castSucc).erase j :=
        fun h ↦ tr.notMem_idxSet_self t (Finset.mem_of_mem_erase h)
      rw [Finset.card_insert_of_notMem hnt, Finset.card_erase_add_one hj, ih]
    · push Not at hhit
      by_cases hlt : (tr.idxSet t.castSucc).card < k
      · have hcards_eq : (tr.cache t.castSucc).card =
            ((Finset.univ.filter (fun s : Fin T ↦ s.val < t.castSucc.val)).image σ).card := by
          rw [tr.card_cache_eq, ih]
          rw [ih] at hlt
          omega
        have hcache_eq := Finset.eq_of_subset_of_card_le hsub_seen hcards_eq.ge
        have hnotseen :
            σ t ∉ (Finset.univ.filter (fun s : Fin T ↦ s.val < t.castSucc.val)).image σ := by
          rw [← hcache_eq, tr.mem_cache_iff]
          rintro ⟨j, hj, hσj⟩
          exact hhit j hj hσj
        rw [(tr.step_insert t hhit hlt).2,
          Finset.card_insert_of_notMem (tr.notMem_idxSet_self t),
          Finset.card_insert_of_notMem hnotseen]
        rw [ih] at hlt ⊢
        omega
      · obtain ⟨j, hj, _, hidx⟩ := tr.step_evict t hhit (Nat.le_of_not_lt hlt)
        rw [hidx]
        have hnt : t ∉ (tr.idxSet t.castSucc).erase j :=
          fun h ↦ tr.notMem_idxSet_self t (Finset.mem_of_mem_erase h)
        rw [Finset.card_insert_of_notMem hnt, Finset.card_erase_add_one hj]
        have hcard_k : (tr.idxSet t.castSucc).card = k :=
          le_antisymm (tr.card_idxSet_le t.castSucc) (Nat.le_of_not_lt hlt)
        rw [hcard_k] at ih ⊢
        have hle_seen : k ≤
            ((Finset.univ.filter (fun s : Fin T ↦ s.val < t.castSucc.val)).image σ).card := by
          omega
        have hle_ins : k ≤
            (insert (σ t) ((Finset.univ.filter
              (fun s : Fin T ↦ s.val < t.castSucc.val)).image σ)).card :=
          hle_seen.trans (Finset.card_le_card (Finset.subset_insert _ _))
        omega

/-- If `tr.evicted t = some j`, then step `t` is a miss, `j ∈ tr.idxSet t.castSucc`,
`(tr.idxSet t.castSucc).card = k`, and
`tr.idxSet t.succ = insert t ((tr.idxSet t.castSucc).erase j)`. -/
theorem evicted_eq_some_spec {t j : Fin T} (h : tr.evicted t = some j) :
    tr.isMiss t ∧ j ∈ tr.idxSet t.castSucc ∧ (tr.idxSet t.castSucc).card = k ∧
      tr.idxSet t.succ = insert t ((tr.idxSet t.castSucc).erase j) := by
  by_cases hhit : ∃ x ∈ tr.idxSet t.castSucc, σ x = σ t
  · obtain ⟨x, hx, hσx⟩ := hhit
    rw [(tr.step_hit t x hx hσx).1] at h
    cases h
  · push Not at hhit
    by_cases hlt : (tr.idxSet t.castSucc).card < k
    · rw [(tr.step_insert t hhit hlt).1] at h
      cases h
    · obtain ⟨j', hj', hev, hidx⟩ := tr.step_evict t hhit (Nat.le_of_not_lt hlt)
      rw [hev] at h
      cases Option.some.inj h
      exact ⟨(tr.isMiss_iff t).mpr hhit, hj',
        le_antisymm (tr.card_idxSet_le t.castSucc) (Nat.le_of_not_lt hlt), hidx⟩

/-- If `j` is evicted at step `t`, then `t < nextReq σ j`. -/
theorem lt_nextReq_of_evicted {t j : Fin T} (h : tr.evicted t = some j) :
    t.val < nextReq σ j := by
  obtain ⟨hmiss, hj, _, _⟩ := tr.evicted_eq_some_spec h
  have hle : t.val ≤ nextReq σ j := by
    simpa only [Fin.val_castSucc] using tr.le_nextReq_of_mem_idxSet t.castSucc hj
  have hne : nextReq σ j ≠ t.val := by
    intro heq
    have hltT : nextReq σ j < T := by omega
    have hσ := sigma_nextReq hltT
    have hfin : (⟨nextReq σ j, hltT⟩ : Fin T) = t := Fin.ext heq
    rw [hfin] at hσ
    exact (tr.isMiss_iff t).mp hmiss j hj hσ.symm
  omega

/-- If `j` is evicted at step `t` and `nextReq σ j < T`, then step `⟨nextReq σ j, hlt⟩` is
a cache miss that evicts some page. -/
theorem evicted_isSome_at_nextReq {t j : Fin T} (h : tr.evicted t = some j)
    (hlt : nextReq σ j < T) :
    ∃ j' : Fin T, tr.evicted ⟨nextReq σ j, hlt⟩ = some j' := by
  set t' : Fin T := ⟨nextReq σ j, hlt⟩
  obtain ⟨_, hj, hcard_t, hidx_t⟩ := tr.evicted_eq_some_spec h
  have htt' : t < t' := tr.lt_nextReq_of_evicted h
  have hσt' : σ t' = σ j := sigma_nextReq hlt
  have hmiss : tr.isMiss t' := by
    rw [tr.isMiss_iff]
    intro x hx heq
    have hxt' : x.val < nextReq σ j := by
      simpa only [Fin.val_castSucc, t'] using tr.lt_of_mem_idxSet t'.castSucc hx
    have hσxj : σ x = σ j := heq.trans hσt'
    rcases lt_trichotomy x j with hxj | rfl | hjx
    · have hle := nextReq_le_of_eq hxj hσxj.symm
      have hle' : nextReq σ j ≤ nextReq σ x := by
        simpa only [Fin.val_castSucc, t'] using tr.le_nextReq_of_mem_idxSet t'.castSucc hx
      have hjt : j.val < t.val := by
        simpa only [Fin.val_castSucc] using tr.lt_of_mem_idxSet t.castSucc hj
      have htt'_val : t.val < nextReq σ j := htt'
      omega
    · have hlt_x : x.val < t.succ.val := Nat.lt_succ_of_lt (tr.lt_of_mem_idxSet t.castSucc hj)
      have hmem_t : x ∈ tr.idxSet t.succ := tr.mem_idxSet_of_le_of_mem hlt_x htt' hx
      rw [hidx_t] at hmem_t
      rcases Finset.mem_insert.mp hmem_t with hxeq | hmem'
      · exact tr.notMem_idxSet_self t (hxeq ▸ hj)
      · exact Finset.notMem_erase x _ hmem'
    · exact sigma_ne_of_lt_of_lt_nextReq hjx hxt' hσxj
  have hcard_t' : k ≤ (tr.idxSet t'.castSucc).card := by
    rw [tr.card_idxSet_eq_min_distinct] at hcard_t ⊢
    have hsub : (Finset.univ.filter (fun s : Fin T ↦ s.val < t.castSucc.val)).image σ ⊆
        (Finset.univ.filter (fun s : Fin T ↦ s.val < t'.castSucc.val)).image σ := by
      refine Finset.image_subset_image fun s hs ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc] at hs ⊢
      exact lt_trans hs htt'
    have hle := Finset.card_le_card hsub
    omega
  obtain ⟨j', _, hev', _⟩ := tr.step_evict t' ((tr.isMiss_iff t').mp hmiss) hcard_t'
  exact ⟨j', hev'⟩

/-- `tr.evictionCount + min k (distinct pages) = tr.obj`. -/
theorem evictionCount_add_min_distinct_eq_obj :
    tr.evictionCount + min k (Finset.univ.image σ).card = tr.obj := by
  have hgen : ∀ (m : Fin (T + 1)),
      (Finset.univ.filter (fun t : Fin T ↦ t.val < m.val ∧ tr.isEvictStep t)).card +
        (tr.idxSet m).card = tr.objUpTo m := by
    intro m
    induction m using Fin.induction with
    | zero =>
      simp only [Fin.val_zero, Nat.not_lt_zero, false_and, Finset.filter_false,
        Finset.card_empty, tr.idxSet_zero, tr.objUpTo_zero]
    | succ t ih =>
      rw [tr.objUpTo_succ]
      have hev_split :
          (Finset.univ.filter (fun s : Fin T ↦ s.val < t.succ.val ∧ tr.isEvictStep s)).card =
          (Finset.univ.filter (fun s : Fin T ↦ s.val < t.castSucc.val ∧ tr.isEvictStep s)).card +
            if tr.isEvictStep t then 1 else 0 := by
        have hsub :
            Finset.univ.filter (fun s : Fin T ↦ s.val < t.succ.val ∧ tr.isEvictStep s) =
            (Finset.univ.filter (fun s : Fin T ↦ s.val < t.castSucc.val ∧ tr.isEvictStep s)) ∪
            (if tr.isEvictStep t then {t} else ∅) := by
          ext s
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
            Fin.val_succ, Fin.val_castSucc]
          by_cases hst : s = t
          · subst hst
            by_cases he : tr.isEvictStep s <;> simp [he]
          · have hne : s.val ≠ t.val := fun h ↦ hst (Fin.ext h)
            by_cases he : tr.isEvictStep t <;> simp [he, hst] <;> omega
        rw [hsub, Finset.card_union_of_disjoint]
        · split_ifs <;> simp
        · rw [Finset.disjoint_left]
          intro s hs₁ hs₂
          have hlt := (Finset.mem_filter.mp hs₁).2.1
          split_ifs at hs₂ with he
          · simp only [Finset.mem_singleton] at hs₂
            subst hs₂
            exact Nat.lt_irrefl _ hlt
          · exact absurd hs₂ (Finset.notMem_empty s)
      rw [hev_split]
      by_cases hhit : ∃ j ∈ tr.idxSet t.castSucc, σ j = σ t
      · obtain ⟨j, hj, hσj⟩ := hhit
        have hmiss : ¬tr.isMiss t := by
          rw [tr.isMiss_iff]
          push Not
          exact ⟨j, hj, hσj⟩
        have hev : ¬tr.isEvictStep t := by
          simp only [isEvictStep, (tr.step_hit t j hj hσj).1, Option.isSome_none,
            Bool.false_eq_true, not_false_eq_true]
        have hcard : (tr.idxSet t.succ).card = (tr.idxSet t.castSucc).card := by
          rw [(tr.step_hit t j hj hσj).2]
          have hnt : t ∉ (tr.idxSet t.castSucc).erase j :=
            fun h ↦ tr.notMem_idxSet_self t (Finset.mem_of_mem_erase h)
          rw [Finset.card_insert_of_notMem hnt, Finset.card_erase_add_one hj]
        simp only [hmiss, hev, ↓reduceIte, hcard]
        omega
      · push Not at hhit
        have hmiss : tr.isMiss t := (tr.isMiss_iff t).mpr hhit
        by_cases hlt : (tr.idxSet t.castSucc).card < k
        · have hev : ¬tr.isEvictStep t := by
            simp only [isEvictStep, (tr.step_insert t hhit hlt).1, Option.isSome_none,
              Bool.false_eq_true, not_false_eq_true]
          have hcard : (tr.idxSet t.succ).card = (tr.idxSet t.castSucc).card + 1 := by
            rw [(tr.step_insert t hhit hlt).2,
              Finset.card_insert_of_notMem (tr.notMem_idxSet_self t)]
          simp only [hmiss, hev, ↓reduceIte, hcard]
          omega
        · obtain ⟨j, hj, hev_eq, hidx⟩ := tr.step_evict t hhit (Nat.le_of_not_lt hlt)
          have hev : tr.isEvictStep t := by
            simp only [isEvictStep, hev_eq, Option.isSome_some]
          have hcard : (tr.idxSet t.succ).card = (tr.idxSet t.castSucc).card := by
            rw [hidx]
            have hnt : t ∉ (tr.idxSet t.castSucc).erase j :=
              fun h ↦ tr.notMem_idxSet_self t (Finset.mem_of_mem_erase h)
            rw [Finset.card_insert_of_notMem hnt, Finset.card_erase_add_one hj]
          simp only [hmiss, hev, ↓reduceIte, hcard]
          omega
  have hlast := hgen (Fin.last T)
  rw [tr.objUpTo_last, tr.card_idxSet_eq_min_distinct] at hlast
  have hfilt_ev :
      Finset.univ.filter (fun t : Fin T ↦ t.val < (Fin.last T).val ∧ tr.isEvictStep t) =
      Finset.univ.filter (fun t : Fin T ↦ tr.isEvictStep t) := by
    ext t
    simp
  have hfilt_all :
      Finset.univ.filter (fun s : Fin T ↦ s.val < (Fin.last T).val) = Finset.univ := by
    ext s
    simp
  rw [hfilt_ev, hfilt_all] at hlast
  exact hlast

end WithDecidableEq

/-- Any two feasible executions on the same request sequence have the same cache size at every
step `t`. -/
theorem card_idxSet_eq_of_trace {α : Type*} {k T : ℕ} {σ : Fin T → α}
    (tr₁ tr₂ : CacheTrace k σ) (t : Fin (T + 1)) :
    (tr₁.idxSet t).card = (tr₂.idxSet t).card := by
  classical
  rw [tr₁.card_idxSet_eq_min_distinct, tr₂.card_idxSet_eq_min_distinct]

/-- While the cache is not yet full (`(tr₁.idxSet t).card < k`), any two feasible executions have
the exact same index set `ℐ(t)`. -/
theorem idxSet_eq_of_card_lt {α : Type*} {k T : ℕ} {σ : Fin T → α}
    (tr₁ tr₂ : CacheTrace k σ) :
    ∀ (t : Fin (T + 1)), (tr₁.idxSet t).card < k → tr₁.idxSet t = tr₂.idxSet t := by
  classical
  intro t
  induction t using Fin.induction with
  | zero =>
    intro _
    rw [tr₁.idxSet_zero, tr₂.idxSet_zero]
  | succ t ih =>
    intro hlt_succ
    have hcard_le : (tr₁.idxSet t.castSucc).card ≤ (tr₁.idxSet t.succ).card := by
      rw [tr₁.card_idxSet_eq_min_distinct, tr₁.card_idxSet_eq_min_distinct]
      refine min_le_min_left k (Finset.card_le_card (Finset.image_subset_image ?_))
      intro s hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc,
        Fin.val_succ] at hs ⊢
      omega
    have hlt_prev : (tr₁.idxSet t.castSucc).card < k := lt_of_le_of_lt hcard_le hlt_succ
    have heq_prev : tr₁.idxSet t.castSucc = tr₂.idxSet t.castSucc := ih hlt_prev
    by_cases hhit : ∃ j ∈ tr₁.idxSet t.castSucc, σ j = σ t
    · obtain ⟨j, hj, hσj⟩ := hhit
      have hj₂ : j ∈ tr₂.idxSet t.castSucc := heq_prev ▸ hj
      rw [(tr₁.step_hit t j hj hσj).2, (tr₂.step_hit t j hj₂ hσj).2, heq_prev]
    · push Not at hhit
      have hhit₂ : ∀ j ∈ tr₂.idxSet t.castSucc, σ j ≠ σ t := by
        simpa only [← heq_prev] using hhit
      have hlt₂ : (tr₂.idxSet t.castSucc).card < k := heq_prev ▸ hlt_prev
      rw [(tr₁.step_insert t hhit hlt_prev).2, (tr₂.step_insert t hhit₂ hlt₂).2, heq_prev]

end CacheTrace

/-! ### Deterministic Trace Construction from an Eviction Rule -/

private noncomputable def ofRuleGo {α : Type*} {k T : ℕ} (hk : 0 < k) (σ : Fin T → α)
    (chooseEvict : (t : Fin T) → (I : Finset (Fin T)) → I.Nonempty → {j : Fin T // j ∈ I}) :
    (m : ℕ) → m ≤ T → Finset (Fin T)
  | 0, _ => ∅
  | m + 1, hm => by
    classical
    let t : Fin T := ⟨m, hm⟩
    let I := ofRuleGo hk σ chooseEvict m (Nat.le_of_succ_le hm)
    exact if h : ∃ j ∈ I, σ j = σ t then
      insert t (I.erase (Classical.choose h))
    else if hlt : I.card < k then
      insert t I
    else
      have hne : I.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le hk (Nat.le_of_not_lt hlt))
      insert t (I.erase (chooseEvict t I hne).val)

private theorem ofRuleGo_injOn {α : Type*} {k T : ℕ} (hk : 0 < k) (σ : Fin T → α)
    (chooseEvict : (t : Fin T) → (I : Finset (Fin T)) → I.Nonempty → {j : Fin T // j ∈ I}) :
    ∀ (m : ℕ) (hm : m ≤ T), Set.InjOn σ (ofRuleGo hk σ chooseEvict m hm : Set (Fin T)) := by
  classical
  intro m
  induction m with
  | zero =>
    intro _ a ha
    exact absurd ha (Finset.notMem_empty a)
  | succ m ih =>
    intro hm
    simp only [ofRuleGo]
    split_ifs with h hlt
    · have hj := (Classical.choose_spec h).1
      have hσj := (Classical.choose_spec h).2
      intro a ha b hb hab
      rcases Finset.mem_insert.mp ha with rfl | ha' <;>
        rcases Finset.mem_insert.mp hb with rfl | hb'
      · rfl
      · exact (Finset.ne_of_mem_erase hb'
          (ih _ (Finset.mem_of_mem_erase hb') hj (hab.symm.trans hσj.symm))).elim
      · exact (Finset.ne_of_mem_erase ha'
          (ih _ (Finset.mem_of_mem_erase ha') hj (hab.trans hσj.symm))).elim
      · exact ih _ (Finset.mem_of_mem_erase ha') (Finset.mem_of_mem_erase hb') hab
    · push Not at h
      intro a ha b hb hab
      rcases Finset.mem_insert.mp ha with rfl | ha' <;>
        rcases Finset.mem_insert.mp hb with rfl | hb'
      · rfl
      · exact (h b hb' hab.symm).elim
      · exact (h a ha' hab).elim
      · exact ih _ ha' hb' hab
    · push Not at h
      intro a ha b hb hab
      rcases Finset.mem_insert.mp ha with rfl | ha' <;>
        rcases Finset.mem_insert.mp hb with rfl | hb'
      · rfl
      · exact (h b (Finset.mem_of_mem_erase hb') hab.symm).elim
      · exact (h a (Finset.mem_of_mem_erase ha') hab).elim
      · exact ih _ (Finset.mem_of_mem_erase ha') (Finset.mem_of_mem_erase hb') hab

/-- Build a `CacheTrace` deterministically from a cache-index eviction rule `chooseEvict`, which
receives the current step `t`, the current nonempty index set `I`, and selects an index `j ∈ I`
to evict. -/
noncomputable def CacheTrace.ofRule {α : Type*} {k T : ℕ} (hk : 0 < k) (σ : Fin T → α)
    (chooseEvict : (t : Fin T) → (I : Finset (Fin T)) → I.Nonempty → {j : Fin T // j ∈ I}) :
    CacheTrace k σ where
  idxSet t := ofRuleGo hk σ chooseEvict t.val (Nat.le_of_lt_succ t.isLt)
  evicted t := by
    classical
    let I := ofRuleGo hk σ chooseEvict t.val (Nat.le_of_lt t.isLt)
    exact if _ : ∃ j ∈ I, σ j = σ t then none
    else if hlt : I.card < k then none
    else
      have hne : I.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le hk (Nat.le_of_not_lt hlt))
      some (chooseEvict t I hne).val
  idxSet_zero := rfl
  step_hit := by
    classical
    intro t j hj hσj
    have h : ∃ x ∈ ofRuleGo hk σ chooseEvict t.val (Nat.le_of_lt t.isLt), σ x = σ t :=
      ⟨j, hj, hσj⟩
    have hch : Classical.choose h = j :=
      ofRuleGo_injOn hk σ chooseEvict t.val (Nat.le_of_lt t.isLt)
        (Classical.choose_spec h).1 hj ((Classical.choose_spec h).2.trans hσj.symm)
    constructor
    · simp only [h, ↓reduceDIte]
    · simp only [Fin.val_succ, ofRuleGo, h, ↓reduceDIte, hch]
      rfl
  step_insert := by
    classical
    intro t hmiss hlt
    simp only [Fin.val_castSucc] at hmiss hlt
    have hnot : ¬∃ x ∈ ofRuleGo hk σ chooseEvict t.val (Nat.le_of_lt t.isLt), σ x = σ t := by
      rintro ⟨x, hx, hσx⟩
      exact hmiss x hx hσx
    constructor
    · simp only [hnot, hlt, ↓reduceDIte]
    · simp only [Fin.val_succ, ofRuleGo, hnot, hlt, ↓reduceDIte]
      rfl
  step_evict := by
    classical
    intro t hmiss hge
    simp only [Fin.val_castSucc] at hmiss hge
    have hnot : ¬∃ x ∈ ofRuleGo hk σ chooseEvict t.val (Nat.le_of_lt t.isLt), σ x = σ t := by
      rintro ⟨x, hx, hσx⟩
      exact hmiss x hx hσx
    have hnlt : ¬(ofRuleGo hk σ chooseEvict t.val (Nat.le_of_lt t.isLt)).card < k :=
      not_lt.mpr hge
    have hne : (ofRuleGo hk σ chooseEvict t.val (Nat.le_of_lt t.isLt)).Nonempty :=
      Finset.card_pos.mp (lt_of_lt_of_le hk hge)
    refine ⟨(chooseEvict t _ hne).val, (chooseEvict t _ hne).2, ?_, ?_⟩
    · simp only [hnot, hnlt, ↓reduceDIte]
    · simp only [Fin.val_succ, ofRuleGo, hnot, hnlt, ↓reduceDIte]
      rfl

/-- Whenever `CacheTrace.ofRule` evicts an index `j` at step `t`, it equals the choice made by
`chooseEvict`. -/
theorem CacheTrace.ofRule_evicted_eq {α : Type*} {k T : ℕ} (hk : 0 < k) (σ : Fin T → α)
    (chooseEvict : (t : Fin T) → (I : Finset (Fin T)) → I.Nonempty → {j : Fin T // j ∈ I})
    {t j : Fin T} (hev : (CacheTrace.ofRule hk σ chooseEvict).evicted t = some j)
    (hne : ((CacheTrace.ofRule hk σ chooseEvict).idxSet t.castSucc).Nonempty) :
    j = (chooseEvict t ((CacheTrace.ofRule hk σ chooseEvict).idxSet t.castSucc) hne).val := by
  classical
  simp only [CacheTrace.ofRule, Fin.val_castSucc] at hev ⊢
  split_ifs at hev with h₁ h₂
  cases hev
  rfl

end CacheExecution

/-! ### Bridge to `Cslib.DataStructure.Paging` -/

section PagingBridge

variable {α : Type} [DecidableEq α] {k T : ℕ} {σ : Fin T → α}

private theorem list_ofFn_shift {β : Type*} {T m : ℕ} (f : Fin T → β) (hmt : m < T) :
    (List.ofFn fun i : Fin (T - m) ↦ f ⟨m + i.val, by omega⟩) =
      f ⟨m, hmt⟩ :: List.ofFn fun i : Fin (T - (m + 1)) ↦ f ⟨m + 1 + i.val, by omega⟩ := by
  refine List.ext_getElem (by simp; omega) fun n hn₁ hn₂ ↦ ?_
  cases n with
  | zero => simp
  | succ n =>
    simp only [List.getElem_ofFn, List.getElem_cons_succ]
    congr 1
    exact Fin.ext (by dsimp only; omega)

/-- Every `CacheTrace` projects to a valid demand-paging schedule of
`Cslib.DataStructure.Paging.problem α k` starting from `∅`. -/
theorem CacheTrace.validSchedule_pages (tr : CacheTrace k σ) :
    (problem α k).ValidSchedule ∅ (List.ofFn σ)
      (List.ofFn fun t : Fin T ↦ tr.cache t.succ) := by
  have hgen : ∀ (m : ℕ) (hm : m ≤ T),
      (problem α k).ValidSchedule (tr.cache ⟨m, Nat.lt_succ_of_le hm⟩)
        (List.ofFn fun i : Fin (T - m) ↦ σ ⟨m + i.val, by omega⟩)
        (List.ofFn fun i : Fin (T - m) ↦ tr.cache (⟨m + i.val, by omega⟩ : Fin T).succ) := by
    intro m hm
    obtain ⟨d, hd⟩ : ∃ d, T - m = d := ⟨T - m, rfl⟩
    induction d generalizing m with
    | zero =>
      simp only [hd, List.ofFn_zero]
      trivial
    | succ d ih =>
      have hmt : m < T := by omega
      have hsub : T - (m + 1) = d := by omega
      have hstep : ValidStep k (tr.cache ⟨m, Nat.lt_succ_of_le hm⟩) (σ ⟨m, hmt⟩)
          (tr.cache (⟨m, hmt⟩ : Fin T).succ) := by
        let t : Fin T := ⟨m, hmt⟩
        change ValidStep k (tr.cache t.castSucc) (σ t) (tr.cache t.succ)
        have hc : (tr.cache t.castSucc).card ≤ k := by
          rw [tr.card_cache_eq]
          exact tr.card_idxSet_le t.castSucc
        by_cases hhit : ∃ j ∈ tr.idxSet t.castSucc, σ j = σ t
        · obtain ⟨j, hj, hσj⟩ := hhit
          have hmem : σ t ∈ tr.cache t.castSucc :=
            (tr.mem_cache_iff t.castSucc (σ t)).mpr ⟨j, hj, hσj⟩
          have hceq : tr.cache t.succ = tr.cache t.castSucc := by
            ext p
            simp only [CacheTrace.mem_cache_iff, (tr.step_hit t j hj hσj).2,
              Finset.mem_insert, Finset.mem_erase]
            constructor
            · rintro ⟨i, rfl | ⟨_, hi⟩, rfl⟩
              · exact ⟨j, hj, hσj⟩
              · exact ⟨i, hi, rfl⟩
            · rintro ⟨i, hi, rfl⟩
              by_cases hij : i = j
              · exact ⟨t, Or.inl rfl, hij ▸ hσj.symm⟩
              · exact ⟨i, Or.inr ⟨hij, hi⟩, rfl⟩
          rw [hceq]
          exact validStep_hit hc hmem
        · push Not at hhit
          have hnmem : σ t ∉ tr.cache t.castSucc := (tr.isMiss_iff t).mpr hhit
          by_cases hlt : (tr.idxSet t.castSucc).card < k
          · have hceq : tr.cache t.succ = insert (σ t) (tr.cache t.castSucc) := by
              simp only [CacheTrace.cache, (tr.step_insert t hhit hlt).2, Finset.image_insert]
            rw [hceq]
            exact validStep_insert (by rw [tr.card_cache_eq]; exact hlt) hnmem
          · obtain ⟨j, hj, _, hidx⟩ := tr.step_evict t hhit (Nat.le_of_not_lt hlt)
            have hceq : tr.cache t.succ = insert (σ t) ((tr.cache t.castSucc).erase (σ j)) := by
              ext p
              simp only [CacheTrace.mem_cache_iff, hidx, Finset.mem_insert, Finset.mem_erase]
              constructor
              · rintro ⟨i, rfl | ⟨hij, hi⟩, rfl⟩
                · exact Or.inl rfl
                · refine Or.inr ⟨fun heq ↦ hij (tr.injOn_idxSet t.castSucc hi hj heq),
                    ⟨i, hi, rfl⟩⟩
              · rintro (rfl | ⟨hne, ⟨i, hi, rfl⟩⟩)
                · exact ⟨t, Or.inl rfl, rfl⟩
                · exact ⟨i, Or.inr ⟨fun heq ↦ hne (congrArg σ heq), hi⟩, rfl⟩
            rw [hceq]
            exact validStep_replace hc hnmem ((tr.mem_cache_iff t.castSucc _).mpr ⟨j, hj, rfl⟩)
      have hof := list_ofFn_shift σ hmt
      have hof2 := list_ofFn_shift (fun t : Fin T ↦ tr.cache t.succ) hmt
      rw [hof, hof2]
      exact ⟨hstep, ih (m + 1) hmt hsub⟩
  have h0 := hgen 0 (Nat.zero_le T)
  have hc0 : tr.cache ⟨0, Nat.zero_lt_succ T⟩ = ∅ := by
    simp only [CacheTrace.cache, show (⟨0, Nat.zero_lt_succ T⟩ : Fin (T + 1)) = 0 from rfl,
      tr.idxSet_zero, Finset.image_empty]
  have hr : (List.ofFn fun i : Fin (T - 0) ↦ σ ⟨0 + i.val, by omega⟩) = List.ofFn σ := by
    refine List.ext_getElem (by simp) fun n _ _ ↦ ?_
    simp
  have hs : (List.ofFn fun i : Fin (T - 0) ↦ tr.cache (⟨0 + i.val, by omega⟩ : Fin T).succ) =
      List.ofFn (fun t : Fin T ↦ tr.cache t.succ) := by
    refine List.ext_getElem (by simp) fun n _ _ ↦ ?_
    simp
  rw [hc0, hr, hs] at h0
  exact h0

/-- The `Cslib.DataStructure.Paging` schedule cost of `tr`'s page trajectory equals `tr.obj`. -/
theorem CacheTrace.scheduleCost_pages (tr : CacheTrace k σ) :
    (problem α k).scheduleCost ∅ (List.ofFn σ)
      (List.ofFn fun t : Fin T ↦ tr.cache t.succ) = tr.obj := by
  have hgen : ∀ (m : ℕ) (hm : m ≤ T),
      (problem α k).scheduleCost (tr.cache ⟨m, Nat.lt_succ_of_le hm⟩)
        (List.ofFn fun i : Fin (T - m) ↦ σ ⟨m + i.val, by omega⟩)
        (List.ofFn fun i : Fin (T - m) ↦ tr.cache (⟨m + i.val, by omega⟩ : Fin T).succ) =
      (Finset.univ.filter (fun t : Fin T ↦ m ≤ t.val ∧ tr.isMiss t)).card := by
    intro m hm
    obtain ⟨d, hd⟩ : ∃ d, T - m = d := ⟨T - m, rfl⟩
    induction d generalizing m with
    | zero =>
      have hmt : T ≤ m := by omega
      have hempty : Finset.univ.filter (fun t : Fin T ↦ m ≤ t.val ∧ tr.isMiss t) = ∅ := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
          not_and]
        intro h
        omega
      simp only [hd, List.ofFn_zero, hempty, Finset.card_empty]
      rfl
    | succ d ih =>
      have hmt : m < T := by omega
      have hsub : T - (m + 1) = d := by omega
      have hof := list_ofFn_shift σ hmt
      have hof2 := list_ofFn_shift (fun t : Fin T ↦ tr.cache t.succ) hmt
      rw [hof, hof2, Problem.scheduleCost_cons]
      have hih := ih (m + 1) hmt hsub
      change (problem α k).stepCost (tr.cache ⟨m, Nat.lt_succ_of_le hm⟩) (σ ⟨m, hmt⟩)
          (tr.cache ⟨m + 1, Nat.lt_succ_of_le hmt⟩) +
        (problem α k).scheduleCost (tr.cache ⟨m + 1, Nat.lt_succ_of_le hmt⟩)
          (List.ofFn fun i : Fin (T - (m + 1)) ↦ σ ⟨m + 1 + i.val, by omega⟩)
          (List.ofFn fun i : Fin (T - (m + 1)) ↦
            tr.cache (⟨m + 1 + i.val, by omega⟩ : Fin T).succ) = _
      rw [hih]
      let t₀ : Fin T := ⟨m, hmt⟩
      have hcost : (problem α k).stepCost (tr.cache t₀.castSucc) (σ t₀) (tr.cache t₀.succ) =
          if tr.isMiss t₀ then 1 else 0 := by
        change stepCost (tr.cache t₀.castSucc) (σ t₀) (tr.cache t₀.succ) = _
        unfold stepCost CacheTrace.isMiss
        split_ifs <;> simp_all
      have hfilt : Finset.univ.filter (fun t : Fin T ↦ m ≤ t.val ∧ tr.isMiss t) =
          (if tr.isMiss t₀ then {t₀} else ∅) ∪
          Finset.univ.filter (fun t : Fin T ↦ m + 1 ≤ t.val ∧ tr.isMiss t) := by
        ext s
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hsm : s = t₀
        · subst hsm
          by_cases hm₀ : tr.isMiss t₀ <;> simp [t₀, hm₀]
        · have hne : s.val ≠ m := fun h ↦ hsm (Fin.ext h)
          by_cases hm₀ : tr.isMiss t₀ <;> simp [hm₀, hsm] <;> omega
      rw [hfilt, Finset.card_union_of_disjoint]
      · change (problem α k).stepCost (tr.cache t₀.castSucc) (σ t₀) (tr.cache t₀.succ) + _ = _
        rw [hcost]
        split_ifs <;> simp
      · rw [Finset.disjoint_left]
        intro s hs₁ hs₂
        have hge := (Finset.mem_filter.mp hs₂).2.1
        split_ifs at hs₁ with hm₀
        · simp only [Finset.mem_singleton] at hs₁
          subst hs₁
          exact absurd hge (by simp [t₀])
        · exact absurd hs₁ (Finset.notMem_empty s)
  have h0 := hgen 0 (Nat.zero_le T)
  have hc0 : tr.cache ⟨0, Nat.zero_lt_succ T⟩ = ∅ := by
    simp only [CacheTrace.cache, show (⟨0, Nat.zero_lt_succ T⟩ : Fin (T + 1)) = 0 from rfl,
      tr.idxSet_zero, Finset.image_empty]
  have hr : (List.ofFn fun i : Fin (T - 0) ↦ σ ⟨0 + i.val, by omega⟩) = List.ofFn σ := by
    refine List.ext_getElem (by simp) fun n _ _ ↦ ?_
    simp
  have hs : (List.ofFn fun i : Fin (T - 0) ↦ tr.cache (⟨0 + i.val, by omega⟩ : Fin T).succ) =
      List.ofFn (fun t : Fin T ↦ tr.cache t.succ) := by
    refine List.ext_getElem (by simp) fun n _ _ ↦ ?_
    simp
  rw [hc0, hr, hs] at h0
  simpa [CacheTrace.obj] using h0

private theorem validSchedule_step_at {s : Finset α} {reqs : List α} {ss : List (Finset α)}
    (hvs : (problem α k).ValidSchedule s reqs ss) :
    ∀ (i : ℕ) (hi : i < reqs.length) (hsi : i < ss.length),
      ValidStep k (if _h0 : i = 0 then s else ss[i - 1]'(by omega))
        (reqs[i]'hi) (ss[i]'hsi) := by
  induction reqs generalizing s ss with
  | nil =>
    intro i hi
    simp at hi
  | cons r rs ih =>
    cases ss with
    | nil => cases hvs
    | cons s' ss' =>
      intro i hi hsi
      cases i with
      | zero => exact hvs.1
      | succ i =>
        have hsub := ih hvs.2 i (by simpa using hi) (by simpa using hsi)
        cases i with
        | zero => simpa using hsub
        | succ i => simpa using hsub

private theorem scheduleCost_eq_filter_card {s : Finset α} {reqs : List α} {ss : List (Finset α)}
    (hlen : ss.length = reqs.length) :
    (problem α k).scheduleCost s reqs ss =
      (Finset.univ.filter (fun i : Fin reqs.length ↦
        reqs[i.val] ∉ (if _h0 : i.val = 0 then s else ss[i.val - 1]'(by omega)))).card := by
  classical
  induction reqs generalizing s ss with
  | nil =>
    cases ss with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons r rs ih =>
    cases ss with
    | nil => simp at hlen
    | cons s' ss' =>
      have hlen' : ss'.length = rs.length := by simpa using hlen
      rw [Problem.scheduleCost_cons, ih hlen']
      let f : Fin (r :: rs).length → Prop := fun i ↦
        (r :: rs)[i.val] ∉ (if _h0 : i.val = 0 then s
          else (s' :: ss')[i.val - 1]'(by have := i.isLt; omega))
      let g : Fin rs.length → Prop := fun i ↦
        rs[i.val] ∉ (if _h0 : i.val = 0 then s'
          else ss'[i.val - 1]'(by omega))
      have hunion : Finset.univ.filter f =
          (if r ∉ s then {(0 : Fin (rs.length + 1))} else ∅) ∪
          (Finset.univ.filter g).map ⟨Fin.succ, Fin.succ_injective _⟩ := by
        ext i
        refine Fin.cases ?_ ?_ i
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_map, Function.Embedding.coeFn_mk]
          by_cases hrs : r ∉ s <;> simp [f, hrs]
        · intro j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_map, Function.Embedding.coeFn_mk]
          have hne0 : j.succ ≠ 0 := Fin.succ_ne_zero j
          have hfg : f j.succ ↔ g j := by
            cases hj : j.val with
            | zero => simp [f, g, hj]
            | succ n => simp [f, g, hj]
          by_cases hrs : r ∉ s <;> simp [hrs, hne0, hfg]
      have hcard_split :
          (Finset.univ.filter f).card =
            (if r ∉ s then 1 else 0) + (Finset.univ.filter g).card := by
        rw [hunion, Finset.card_union_of_disjoint, Finset.card_map]
        · by_cases hrs : r ∉ s <;> simp [hrs]
        · rw [Finset.disjoint_left]
          intro i hi₁ hi₂
          split_ifs at hi₁ with hrs
          · exact absurd hi₁ (Finset.notMem_empty i)
          · rw [Finset.mem_singleton] at hi₁
            subst hi₁
            simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hi₂
            obtain ⟨j, _, hj⟩ := hi₂
            exact Fin.succ_ne_zero j hj
      have hstep_cost : (problem α k).stepCost s r s' = if r ∉ s then 1 else 0 := by
        change stepCost s r s' = _
        unfold stepCost
        split_ifs <;> simp_all
      change (problem α k).stepCost s r s' + (Finset.univ.filter g).card =
        (Finset.univ.filter f).card
      rw [hstep_cost, hcard_split]

/-- Every valid offline paging schedule of `Cslib.DataStructure.Paging.problem α k` starting from
`∅` can be lazily tightened into a `CacheTrace k σ` whose miss count is at most `scheduleCost`. -/
theorem CacheTrace.exists_le_scheduleCost (hk : 0 < k) {states : List (Finset α)}
    (hv : (problem α k).ValidSchedule ∅ (List.ofFn σ) states) :
    ∃ tr : CacheTrace k σ, tr.obj ≤ (problem α k).scheduleCost ∅ (List.ofFn σ) states := by
  classical
  have hlen : states.length = T := by
    simpa only [List.length_ofFn] using hv.length_eq
  let offState : Fin (T + 1) → Finset α := fun t ↦
    if h : t.val = 0 then ∅ else states[t.val - 1]'(by omega)
  have hoff_step : ∀ (t : Fin T),
      ValidStep k (offState t.castSucc) (σ t) (offState t.succ) := by
    intro t
    have h := validSchedule_step_at hv t.val (by simp) (by omega)
    simp only [List.getElem_ofFn] at h
    have h1 : offState t.castSucc =
        if _h0 : t.val = 0 then ∅ else states[t.val - 1]'(by omega) := by
      simp only [offState, Fin.val_castSucc]
    have h2 : offState t.succ = states[t.val]'(by omega) := by
      simp only [offState, Fin.val_succ, Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]
    rw [h1, h2]
    exact h
  let chooseEvict : (t : Fin T) → (I : Finset (Fin T)) → I.Nonempty → {j : Fin T // j ∈ I} :=
    fun t I hne ↦
      if h : ∃ j ∈ I, σ j ∉ offState t.succ then
        ⟨Classical.choose h, (Classical.choose_spec h).1⟩
      else
        ⟨hne.choose, hne.choose_spec⟩
  let tr := CacheTrace.ofRule hk σ chooseEvict
  have hsub : ∀ (t : Fin (T + 1)), offState t ⊆ tr.cache t := by
    intro t
    induction t using Fin.induction with
    | zero =>
      simp [offState]
    | succ t ih =>
      have hst := hoff_step t
      have hmiss_sub : offState t.succ ⊆ insert (σ t) (offState t.castSucc) := by
        by_cases hp : σ t ∈ offState t.castSucc
        · rw [validStep_hit_eq hst hp]
          exact Finset.subset_insert _ _
        · exact validStep_miss_subset hst hp
      by_cases hhit : ∃ j ∈ tr.idxSet t.castSucc, σ j = σ t
      · obtain ⟨j, hj, hσj⟩ := hhit
        have hceq : tr.cache t.succ = tr.cache t.castSucc := by
          ext p
          simp only [CacheTrace.mem_cache_iff, (tr.step_hit t j hj hσj).2,
            Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro ⟨i, rfl | ⟨_, hi⟩, rfl⟩
            · exact ⟨j, hj, hσj⟩
            · exact ⟨i, hi, rfl⟩
          · rintro ⟨i, hi, rfl⟩
            by_cases hij : i = j
            · exact ⟨t, Or.inl rfl, hij ▸ hσj.symm⟩
            · exact ⟨i, Or.inr ⟨hij, hi⟩, rfl⟩
        rw [hceq]
        intro p hp
        rcases Finset.mem_insert.mp (hmiss_sub hp) with rfl | hp'
        · exact (tr.mem_cache_iff t.castSucc _).mpr ⟨j, hj, hσj⟩
        · exact ih hp'
      · push Not at hhit
        by_cases hlt : (tr.idxSet t.castSucc).card < k
        · have hceq : tr.cache t.succ = insert (σ t) (tr.cache t.castSucc) := by
            simp only [CacheTrace.cache, (tr.step_insert t hhit hlt).2, Finset.image_insert]
          rw [hceq]
          exact hmiss_sub.trans (Finset.insert_subset_insert _ ih)
        · have hge : k ≤ (tr.idxSet t.castSucc).card := Nat.le_of_not_lt hlt
          have hcard_k : (tr.idxSet t.castSucc).card = k :=
            le_antisymm (tr.card_idxSet_le t.castSucc) hge
          have hne : (tr.idxSet t.castSucc).Nonempty :=
            Finset.card_pos.mp (lt_of_lt_of_le hk hge)
          have hex : ∃ j ∈ tr.idxSet t.castSucc, σ j ∉ offState t.succ := by
            by_contra hall
            push Not at hall
            have hsub_off : insert (σ t) (tr.cache t.castSucc) ⊆ offState t.succ := by
              intro p hp
              rcases Finset.mem_insert.mp hp with rfl | hp'
              · exact hst.2.2.1
              · obtain ⟨j, hj, rfl⟩ := (tr.mem_cache_iff t.castSucc p).mp hp'
                exact hall j hj
            have hnotmem : σ t ∉ tr.cache t.castSucc := (tr.isMiss_iff t).mpr hhit
            have hcard_ins : (insert (σ t) (tr.cache t.castSucc)).card = k + 1 := by
              rw [Finset.card_insert_of_notMem hnotmem, tr.card_cache_eq, hcard_k]
            have hle := Finset.card_le_card hsub_off
            have hle_k : (offState t.succ).card ≤ k := hst.2.1
            omega
          obtain ⟨j, hj, hev, hidx⟩ := tr.step_evict t hhit hge
          have hj_eq := CacheTrace.ofRule_evicted_eq hk σ chooseEvict hev hne
          have hj_not : σ j ∉ offState t.succ := by
            rw [hj_eq]
            dsimp only [chooseEvict]
            split_ifs with h
            · exact (Classical.choose_spec h).2
            · exact absurd hex h
          intro p hp
          rcases Finset.mem_insert.mp (hmiss_sub hp) with rfl | hp'
          · exact (tr.mem_cache_iff t.succ _).mpr ⟨t, tr.mem_idxSet_succ_self t, rfl⟩
          · obtain ⟨i, hi, rfl⟩ := (tr.mem_cache_iff t.castSucc p).mp (ih hp')
            have hij : i ≠ j := fun heq ↦ hj_not (heq ▸ hp)
            exact (tr.mem_cache_iff t.succ _).mpr
              ⟨i, hidx ▸ Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hij, hi⟩), rfl⟩
  refine ⟨tr, ?_⟩
  rw [scheduleCost_eq_filter_card (by simpa using hlen), CacheTrace.obj]
  refine Finset.card_le_card_of_injOn (fun t : Fin T ↦ ⟨t.val, by simp⟩) ?_ ?_
  · intro t ht
    have hmiss : tr.isMiss t := (Finset.mem_filter.mp ht).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    simp only [List.getElem_ofFn]
    intro hmem
    have hmem' : σ t ∈ offState t.castSucc := by
      simpa only [offState, Fin.val_castSucc] using hmem
    exact hmiss (hsub t.castSucc hmem')
  · intro a _ b _ h
    exact Fin.ext (by simpa using congrArg Fin.val h)

end PagingBridge

/-! ### Belady's Algorithm and `BlindOracle` -/

section BeladyAndBlindOracle

section Belady

variable {α : Type*} [DecidableEq α] {k T : ℕ} {σ : Fin T → α}

/-- `tr` follows Belady's offline optimal policy: every evicted index maximizes `nextReq σ` among
all currently cached indices. -/
@[expose] def IsBelady (tr : CacheTrace k σ) : Prop :=
  ∀ (t j : Fin T), tr.evicted t = some j →
    ∀ i ∈ tr.idxSet t.castSucc, nextReq σ i ≤ nextReq σ j

theorem IsBelady.le {tr : CacheTrace k σ} (h : IsBelady tr) {t j : Fin T}
    (hev : tr.evicted t = some j) {i : Fin T} (hi : i ∈ tr.idxSet t.castSucc) :
    nextReq σ i ≤ nextReq σ j := h t j hev i hi

/-- Canonical construction of a Belady execution for any `k > 0` and `σ : Fin T → α`. -/
noncomputable def beladyTrace (hk : 0 < k) (σ : Fin T → α) : CacheTrace k σ :=
  CacheTrace.ofRule hk σ fun _ I hne ↦
    let h := I.exists_max_image (nextReq σ) hne
    ⟨Classical.choose h, (Classical.choose_spec h).1⟩

/-- `beladyTrace` satisfies `IsBelady`. -/
theorem isBelady_beladyTrace (hk : 0 < k) (σ : Fin T → α) :
    IsBelady (beladyTrace hk σ) := by
  intro t j hev i hi
  obtain ⟨_, hj, _, _⟩ := (beladyTrace hk σ).evicted_eq_some_spec hev
  have hne : ((beladyTrace hk σ).idxSet t.castSucc).Nonempty := ⟨j, hj⟩
  have hj_eq := CacheTrace.ofRule_evicted_eq hk σ
    (fun _ I hne' ↦
      let h := I.exists_max_image (nextReq σ) hne'
      ⟨Classical.choose h, (Classical.choose_spec h).1⟩) hev hne
  rw [hj_eq]
  exact (Classical.choose_spec
    (((beladyTrace hk σ).idxSet t.castSucc).exists_max_image (nextReq σ) hne)).2 i hi

/-- Optimal offline cost `OPT(σ)` (fault count of Belady's algorithm). -/
@[expose] noncomputable def opt (hk : 0 < k) (σ : Fin T → α) : ℕ :=
  (beladyTrace hk σ).obj

theorem opt_eq (hk : 0 < k) (σ : Fin T → α) : opt hk σ = (beladyTrace hk σ).obj := rfl

end Belady

section BlindOracle

variable {α : Type*} {k T : ℕ} {σ : Fin T → α}

/-- `tr` follows the `BlindOracle` algorithm on predictions `ω`: every evicted index maximizes
`ω` among all currently cached indices. -/
@[expose] def IsBlindOracle (ω : Fin T → ℝ) (tr : CacheTrace k σ) : Prop :=
  ∀ (t j : Fin T), tr.evicted t = some j →
    ∀ i ∈ tr.idxSet t.castSucc, ω i ≤ ω j

theorem IsBlindOracle.le {ω : Fin T → ℝ} {tr : CacheTrace k σ} (h : IsBlindOracle ω tr)
    {t j : Fin T} (hev : tr.evicted t = some j) {i : Fin T} (hi : i ∈ tr.idxSet t.castSucc) :
    ω i ≤ ω j := h t j hev i hi

/-- Canonical construction of a `BlindOracle` execution for any `k > 0`, `σ`, and `ω`. -/
noncomputable def blindOracleTrace (hk : 0 < k) (σ : Fin T → α) (ω : Fin T → ℝ) :
    CacheTrace k σ :=
  CacheTrace.ofRule hk σ fun _ I hne ↦
    let h := I.exists_max_image ω hne
    ⟨Classical.choose h, (Classical.choose_spec h).1⟩

/-- `blindOracleTrace` satisfies `IsBlindOracle`. -/
theorem isBlindOracle_blindOracleTrace (hk : 0 < k) (σ : Fin T → α) (ω : Fin T → ℝ) :
    IsBlindOracle ω (blindOracleTrace hk σ ω) := by
  classical
  intro t j hev i hi
  obtain ⟨_, hj, _, _⟩ := (blindOracleTrace hk σ ω).evicted_eq_some_spec hev
  have hne : ((blindOracleTrace hk σ ω).idxSet t.castSucc).Nonempty := ⟨j, hj⟩
  have hj_eq := CacheTrace.ofRule_evicted_eq hk σ
    (fun _ I hne' ↦
      let h := I.exists_max_image ω hne'
      ⟨Classical.choose h, (Classical.choose_spec h).1⟩) hev hne
  rw [hj_eq]
  exact (Classical.choose_spec
    (((blindOracleTrace hk σ ω).idxSet t.castSucc).exists_max_image ω hne)).2 i hi

end BlindOracle

end BeladyAndBlindOracle

end Papers.arxiv_2410_01760
