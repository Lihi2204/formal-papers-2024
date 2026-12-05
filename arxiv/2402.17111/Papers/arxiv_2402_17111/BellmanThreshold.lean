module

/- Source paper attribution (adapted work):
   Adapted from: Bahman Abolhassani, Atilla Eryilmaz, Tom Hou,
   "SwiftCache: Model-Based Learning for Dynamic Content Caching in CDNs",
   arXiv:2402.17111 (v1), https://arxiv.org/abs/2402.17111.
   Copyright (c) 2024 Bahman Abolhassani, Atilla Eryilmaz, Tom Hou, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4
   formalization adapted from the preprint; no endorsement by the original
   authors is implied.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Request-Aligned Caching and Discounted Bellman Thresholds

Single-item request-alignment dominance and discounted Bellman threshold structure in the Appendix
of `arXiv:2402.17111v1` under standard Lean axioms:

1. **Off-request update delay dominance**: For any finite request arrival times `reqs` and cache
   update times `upds` anchored at `t_init`, delaying off-request updates to the next arriving
   request (`delaySingleUpdate`, `delayUpdatesToRequests`) restricts updates to `reqs`, never
   increases fetch count or elapsed cache age at unfetched requests, and never increases pathwise or
   long-horizon `limsup` time-average cost.
2. **Discounted Bellman value iteration and threshold optimality**: For any probability law `μ` on
   `[0, ∞)` (covering both `expMeasure β_n` and `Measure.dirac 1`), finite-horizon iterates
   `discountedCacheValue` are bounded, continuous, nondecreasing in horizon and cache age, and
   minimized at every horizon `m ≥ 1` by a unique `discountedCacheThreshold ∈
   [0, b_n * cf / (lam_n * ca)]`. Iterates contract geometrically to `infiniteDiscountedCacheValue`,
   solving the infinite-horizon Bellman equation with unique `infiniteDiscountedThreshold`.

## Main declarations

* `Papers.arxiv_2402_17111.elapsedCacheAge`, `Papers.arxiv_2402_17111.pullHorizonCost`,
  `Papers.arxiv_2402_17111.delaySingleUpdate`, `Papers.arxiv_2402_17111.delayUpdatesToRequests`,
  `Papers.arxiv_2402_17111.delayUpdatesToRequests_subset_reqs`,
  `Papers.arxiv_2402_17111.card_delayUpdatesToRequests_le`,
  `Papers.arxiv_2402_17111.elapsedCacheAge_delayUpdatesToRequests_le`,
  `Papers.arxiv_2402_17111.pullHorizonCost_delaySingle_le`,
  `Papers.arxiv_2402_17111.pullHorizonCost_delayUpdatesToRequests_le`,
  `Papers.arxiv_2402_17111.limsup_div_pullHorizonCost_delayUpdatesToRequests_le`.
* `Papers.arxiv_2402_17111.cacheOneStepCost`, `Papers.arxiv_2402_17111.discountedCacheValue`,
  `Papers.arxiv_2402_17111.discountedCacheActionValue`,
  `Papers.arxiv_2402_17111.discountedCacheValue_one`,
  `Papers.arxiv_2402_17111.discountedCacheValue_dirac_one`,
  `Papers.arxiv_2402_17111.monotone_discountedCacheValue_horizon`,
  `Papers.arxiv_2402_17111.monotoneOn_discountedCacheValue`,
  `Papers.arxiv_2402_17111.discountedCacheThreshold`,
  `Papers.arxiv_2402_17111.discountedCacheOptimalAction`,
  `Papers.arxiv_2402_17111.exists_unique_discountedCacheThreshold`,
  `Papers.arxiv_2402_17111.discountedCacheValue_eq_optimalAction`.
* `Papers.arxiv_2402_17111.infiniteDiscountedCacheValue`,
  `Papers.arxiv_2402_17111.infiniteDiscountedThreshold`,
  `Papers.arxiv_2402_17111.abs_discountedCacheValue_succ_sub_le`,
  `Papers.arxiv_2402_17111.infiniteDiscountedCacheValue_bellman`,
  `Papers.arxiv_2402_17111.exists_unique_infiniteDiscountedThreshold`.

## Source correspondence

* Appendix Eq. (8) and Proposition 2 (`arXiv:2402.17111v1`, Appendix):
  `elapsedCacheAge`, `pullHorizonCost`, `delaySingleUpdate`, `delayUpdatesToRequests`,
  `delayUpdatesToRequests_subset_reqs`, `card_delayUpdatesToRequests_le`,
  `elapsedCacheAge_delayUpdatesToRequests_le`, `pullHorizonCost_delaySingle_le`,
  `pullHorizonCost_delayUpdatesToRequests_le`,
  `limsup_div_pullHorizonCost_delayUpdatesToRequests_le`.
* Appendix Eq. (10), Lemma 1, Proposition 3, and Eqs. (11)–(12) (`arXiv:2402.17111v1`, Appendix):
  `cacheOneStepCost`, `discountedCacheValue`, `discountedCacheValue_one`,
  `discountedCacheValue_dirac_one`, `monotone_discountedCacheValue_horizon`,
  `monotoneOn_discountedCacheValue`, `discountedCacheThreshold`, `discountedCacheOptimalAction`,
  `exists_unique_discountedCacheThreshold`, `discountedCacheValue_eq_optimalAction`,
  `infiniteDiscountedCacheValue`, `infiniteDiscountedCacheValue_bellman`,
  `infiniteDiscountedThreshold`.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped BigOperators Topology

namespace Papers.arxiv_2402_17111

/-! ### Off-request update delay dominance -/

/-- Elapsed cache age at time `t` prior to any update at `t`, anchored at initial cache update time
`t_init` and finite set of cache update times `upds`. -/
noncomputable def elapsedCacheAge (t_init : ℝ) (upds : Finset ℝ) (t : ℝ) : ℝ :=
  t - (insert t_init (upds.filter (· < t))).max' ⟨t_init, Finset.mem_insert_self _ _⟩

/-- Definitional expansion of `elapsedCacheAge`. -/
theorem elapsedCacheAge_def (t_init : ℝ) (upds : Finset ℝ) (t : ℝ) :
    elapsedCacheAge t_init upds t =
      t - (insert t_init (upds.filter (· < t))).max' ⟨t_init, Finset.mem_insert_self _ _⟩ := rfl

@[simp, grind =]
theorem elapsedCacheAge_empty (t_init t : ℝ) : elapsedCacheAge t_init ∅ t = t - t_init := by
  simp [elapsedCacheAge]

/-- Elapsed cache age at time `t` is nonnegative whenever `t_init ≤ t`. -/
theorem elapsedCacheAge_nonneg {t_init : ℝ} (upds : Finset ℝ) {t : ℝ} (ht : t_init ≤ t) :
    0 ≤ elapsedCacheAge t_init upds t := by
  rw [elapsedCacheAge_def, sub_nonneg]
  refine Finset.max'_le _ _ _ fun u hu ↦ ?_
  rcases Finset.mem_insert.mp hu with rfl | hu'
  · exact ht
  · exact (Finset.mem_filter.mp hu').2.le

/-- Elapsed cache age at time `t` never exceeds `t - t_init`. -/
theorem elapsedCacheAge_le_sub_init (t_init : ℝ) (upds : Finset ℝ) (t : ℝ) :
    elapsedCacheAge t_init upds t ≤ t - t_init := by
  rw [elapsedCacheAge_def]; gcongr; exact Finset.le_max' _ t_init (Finset.mem_insert_self _ _)

/-- Pathwise cumulative fetching and version-aging cost of a finite cache update schedule `upds`
against finite request arrival times `reqs`, anchored at initial update time `t_init`. -/
noncomputable def pullHorizonCost (cf ca b_n lam_n t_init : ℝ) (reqs upds : Finset ℝ) : ℝ :=
  (upds.card : ℝ) * (b_n * cf) +
    ∑ r ∈ reqs.filter (· ∉ upds), lam_n * ca * elapsedCacheAge t_init upds r

/-- Definitional expansion of `pullHorizonCost`. -/
theorem pullHorizonCost_def (cf ca b_n lam_n t_init : ℝ) (reqs upds : Finset ℝ) :
    pullHorizonCost cf ca b_n lam_n t_init reqs upds =
      (upds.card : ℝ) * (b_n * cf) +
        ∑ r ∈ reqs.filter (· ∉ upds), lam_n * ca * elapsedCacheAge t_init upds r := rfl

@[simp, grind =]
theorem pullHorizonCost_empty_reqs_empty_upds (cf ca b_n lam_n t_init : ℝ) :
    pullHorizonCost cf ca b_n lam_n t_init ∅ ∅ = 0 := by simp [pullHorizonCost]

/-- Pathwise cumulative cost is nonnegative when cost parameters are nonnegative and all requests
occur at or after `t_init`. -/
theorem pullHorizonCost_nonneg {cf ca b_n lam_n t_init : ℝ} {reqs : Finset ℝ} (upds : Finset ℝ)
    (hcf : 0 ≤ cf) (hca : 0 ≤ ca) (hb : 0 ≤ b_n) (hlam : 0 ≤ lam_n)
    (hreqs : ∀ r ∈ reqs, t_init ≤ r) :
    0 ≤ pullHorizonCost cf ca b_n lam_n t_init reqs upds := by
  rw [pullHorizonCost_def]
  exact add_nonneg (by positivity) (Finset.sum_nonneg fun r hr ↦ mul_nonneg (mul_nonneg hlam hca)
    (elapsedCacheAge_nonneg upds (hreqs r (Finset.mem_filter.mp hr).1)))

/-- Single-update modification delaying an update at `t` to the first subsequent request in `reqs`,
or dropping `t` if none exists. -/
noncomputable def delaySingleUpdate (reqs upds : Finset ℝ) (t : ℝ) : Finset ℝ :=
  if h : (reqs.filter (t < ·)).Nonempty then insert ((reqs.filter (t < ·)).min' h) (upds.erase t)
  else upds.erase t

/-- Definitional expansion of `delaySingleUpdate`. -/
theorem delaySingleUpdate_def (reqs upds : Finset ℝ) (t : ℝ) :
    delaySingleUpdate reqs upds t =
      if h : (reqs.filter (t < ·)).Nonempty then
        insert ((reqs.filter (t < ·)).min' h) (upds.erase t)
      else upds.erase t := rfl

/-- Delaying a single update `t ∈ upds` never increases the total number of updates. -/
theorem card_delaySingleUpdate_le (reqs : Finset ℝ) {upds : Finset ℝ} {t : ℝ} (ht : t ∈ upds) :
    (delaySingleUpdate reqs upds t).card ≤ upds.card := by
  rw [delaySingleUpdate_def]; split_ifs with h
  · exact (Finset.card_insert_le _ _).trans_eq (Finset.card_erase_add_one ht)
  · exact Finset.card_erase_le

private lemma pullHorizonCost_le_of_age {cf ca b_n lam_n t_init : ℝ} {reqs upds₁ upds₂ : Finset ℝ}
    (hcf : 0 ≤ cf) (hca : 0 ≤ ca) (hb : 0 ≤ b_n) (hlam : 0 ≤ lam_n)
    (hreqs : ∀ r ∈ reqs, t_init ≤ r) (hcard : upds₁.card ≤ upds₂.card)
    (hsub : reqs.filter (· ∉ upds₁) ⊆ reqs.filter (· ∉ upds₂))
    (hage : ∀ r ∈ reqs, r ∉ upds₁ →
      elapsedCacheAge t_init upds₁ r ≤ elapsedCacheAge t_init upds₂ r) :
    pullHorizonCost cf ca b_n lam_n t_init reqs upds₁ ≤
      pullHorizonCost cf ca b_n lam_n t_init reqs upds₂ := by
  rw [pullHorizonCost_def, pullHorizonCost_def]
  refine add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (mul_nonneg hb hcf)) ?_
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun r hr _ ↦ mul_nonneg (mul_nonneg hlam hca)
    (elapsedCacheAge_nonneg upds₂ (hreqs r (Finset.mem_filter.mp hr).1))).trans'
    (Finset.sum_le_sum fun r hr ↦ ?_)
  obtain ⟨hr_in, hr_not⟩ := Finset.mem_filter.mp hr
  exact mul_le_mul_of_nonneg_left (hage r hr_in hr_not) (mul_nonneg hlam hca)

/-- Delaying a single off-request update `t ∈ upds \ reqs` to the next arriving request never
increases the pathwise cumulative cost. -/
theorem pullHorizonCost_delaySingle_le {cf ca b_n lam_n t_init : ℝ} {reqs upds : Finset ℝ}
    {t : ℝ} (ht_upd : t ∈ upds) (ht_req : t ∉ reqs) (hcf : 0 ≤ cf) (hca : 0 ≤ ca)
    (hb : 0 ≤ b_n) (hlam : 0 ≤ lam_n) (hreqs : ∀ r ∈ reqs, t_init ≤ r) :
    pullHorizonCost cf ca b_n lam_n t_init reqs (delaySingleUpdate reqs upds t) ≤
      pullHorizonCost cf ca b_n lam_n t_init reqs upds := by
  refine pullHorizonCost_le_of_age hcf hca hb hlam hreqs (card_delaySingleUpdate_le reqs ht_upd)
    (fun r hr ↦ ?_) (fun r hr_in hr_not ↦ ?_)
  · obtain ⟨hr_in, hr_not⟩ := Finset.mem_filter.mp hr
    refine Finset.mem_filter.mpr ⟨hr_in, fun hr_upd ↦ hr_not ?_⟩
    have hne : r ≠ t := fun hrt ↦ ht_req (hrt ▸ hr_in)
    rw [delaySingleUpdate_def]; split_ifs with h
    · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne, hr_upd⟩)
    · exact Finset.mem_erase.mpr ⟨hne, hr_upd⟩
  · rw [elapsedCacheAge_def, elapsedCacheAge_def]; gcongr
    refine Finset.max'_le _ _ _ fun u hu ↦ ?_
    rcases Finset.mem_insert.mp hu with rfl | hu'
    · exact Finset.le_max' _ _ (Finset.mem_insert_self _ _)
    · obtain ⟨hu_upd, hu_lt⟩ := Finset.mem_filter.mp hu'
      by_cases hut : u = t
      · subst hut
        have hne : (reqs.filter (u < ·)).Nonempty := ⟨r, Finset.mem_filter.mpr ⟨hr_in, hu_lt⟩⟩
        let t' := (reqs.filter (u < ·)).min' hne
        have ht'_in : t' ∈ delaySingleUpdate reqs upds u := by simp [delaySingleUpdate_def, hne, t']
        have ht'_lt_r : t' < r := lt_of_le_of_ne
          (Finset.min'_le _ r (Finset.mem_filter.mpr ⟨hr_in, hu_lt⟩))
          fun htr ↦ hr_not (htr ▸ ht'_in)
        exact (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2.le.trans (Finset.le_max' _ t'
          (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨ht'_in, ht'_lt_r⟩)))
      · have hu_in : u ∈ delaySingleUpdate reqs upds t := by
          rw [delaySingleUpdate_def]; split_ifs with h
          · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hut, hu_upd⟩)
          · exact Finset.mem_erase.mpr ⟨hut, hu_upd⟩
        exact Finset.le_max' _ u (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hu_in, hu_lt⟩))

/-- Request-aligned modification shifting each update `u ∈ upds` followed by a request in `reqs`
to the earliest `r ∈ reqs` with `u ≤ r`, dropping trailing updates. -/
noncomputable def delayUpdatesToRequests (reqs upds : Finset ℝ) : Finset ℝ :=
  (upds.filter (fun u ↦ (reqs.filter (u ≤ ·)).Nonempty)).attach.image
    (fun u ↦ (reqs.filter (u.1 ≤ ·)).min'
      (by have hu := u.2; rw [Finset.mem_filter] at hu; exact hu.2))

/-- Definitional expansion of `delayUpdatesToRequests`. -/
theorem delayUpdatesToRequests_def (reqs upds : Finset ℝ) :
    delayUpdatesToRequests reqs upds =
      (upds.filter (fun u ↦ (reqs.filter (u ≤ ·)).Nonempty)).attach.image
        (fun u ↦ (reqs.filter (u.1 ≤ ·)).min'
          (by have hu := u.2; rw [Finset.mem_filter] at hu; exact hu.2)) := rfl

@[simp, grind =]
theorem mem_delayUpdatesToRequests_iff {reqs upds : Finset ℝ} {t' : ℝ} :
    t' ∈ delayUpdatesToRequests reqs upds ↔
      ∃ u ∈ upds, ∃ h : (reqs.filter (u ≤ ·)).Nonempty, t' = (reqs.filter (u ≤ ·)).min' h := by
  rw [delayUpdatesToRequests_def, Finset.mem_image]
  constructor
  · rintro ⟨⟨u, hu⟩, _, rfl⟩
    have hu' := hu; rw [Finset.mem_filter] at hu'; exact ⟨u, hu'.1, hu'.2, rfl⟩
  · rintro ⟨u, hu_in, hne, rfl⟩
    exact ⟨⟨u, Finset.mem_filter.mpr ⟨hu_in, hne⟩⟩, Finset.mem_attach _ _, rfl⟩

@[simp, grind =]
theorem delayUpdatesToRequests_empty_right (reqs : Finset ℝ) :
    delayUpdatesToRequests reqs ∅ = ∅ := by ext t'; simp

@[simp, grind =]
theorem delayUpdatesToRequests_empty_left (upds : Finset ℝ) :
    delayUpdatesToRequests ∅ upds = ∅ := by ext t'; simp

/-- Every update of `delayUpdatesToRequests reqs upds` occurs at a request arrival in `reqs`. -/
theorem delayUpdatesToRequests_subset_reqs (reqs upds : Finset ℝ) :
    delayUpdatesToRequests reqs upds ⊆ reqs := by
  intro t' ht'
  obtain ⟨u, _, hne, rfl⟩ := mem_delayUpdatesToRequests_iff.mp ht'
  exact (Finset.mem_filter.mp (Finset.min'_mem _ hne)).1

/-- Any update that already occurs at a request time is preserved in `delayUpdatesToRequests`. -/
theorem mem_delayUpdatesToRequests_of_mem_reqs {reqs upds : Finset ℝ} {r : ℝ}
    (hr_req : r ∈ reqs) (hr_upd : r ∈ upds) : r ∈ delayUpdatesToRequests reqs upds := by
  have hne : (reqs.filter (r ≤ ·)).Nonempty := ⟨r, Finset.mem_filter.mpr ⟨hr_req, le_rfl⟩⟩
  exact mem_delayUpdatesToRequests_iff.mpr ⟨r, hr_upd, hne, le_antisymm
    (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
    (Finset.min'_le _ r (Finset.mem_filter.mpr ⟨hr_req, le_rfl⟩))⟩

/-- Aligning updates to request arrivals is idempotent whenever `upds ⊆ reqs`. -/
@[grind =]
theorem delayUpdatesToRequests_eq_self_of_subset {reqs upds : Finset ℝ} (h : upds ⊆ reqs) :
    delayUpdatesToRequests reqs upds = upds := by
  ext r; constructor
  · intro hr; obtain ⟨u, hu_in, hne, rfl⟩ := mem_delayUpdatesToRequests_iff.mp hr
    have hmin : (reqs.filter (u ≤ ·)).min' hne = u := le_antisymm
      (Finset.min'_le _ u (Finset.mem_filter.mpr ⟨h hu_in, le_rfl⟩))
      (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
    rwa [hmin]
  · exact fun hr ↦ mem_delayUpdatesToRequests_of_mem_reqs (h hr) hr

/-- Aligning updates to request arrivals never increases the number of cache updates. -/
theorem card_delayUpdatesToRequests_le (reqs upds : Finset ℝ) :
    (delayUpdatesToRequests reqs upds).card ≤ upds.card := by
  rw [delayUpdatesToRequests_def]
  exact Finset.card_image_le.trans (by simp [Finset.card_filter_le])

/-- At every request `r ∈ reqs` not updated by `delayUpdatesToRequests reqs upds` with `t_init ≤ r`,
elapsed cache age under the request-aligned schedule is in `[0, elapsedCacheAge t_init upds r]`. -/
theorem elapsedCacheAge_delayUpdatesToRequests_le {t_init : ℝ} {reqs upds : Finset ℝ} {r : ℝ}
    (hr_req : r ∈ reqs) (hr_not : r ∉ delayUpdatesToRequests reqs upds) (hr_init : t_init ≤ r) :
    0 ≤ elapsedCacheAge t_init (delayUpdatesToRequests reqs upds) r ∧
      elapsedCacheAge t_init (delayUpdatesToRequests reqs upds) r ≤
        elapsedCacheAge t_init upds r := by
  refine ⟨elapsedCacheAge_nonneg _ hr_init, ?_⟩
  rw [elapsedCacheAge_def, elapsedCacheAge_def]; gcongr
  refine Finset.max'_le _ _ _ fun u hu ↦ ?_
  rcases Finset.mem_insert.mp hu with rfl | hu'
  · exact Finset.le_max' _ _ (Finset.mem_insert_self _ _)
  · obtain ⟨hu_upd, hu_lt⟩ := Finset.mem_filter.mp hu'
    have hne : (reqs.filter (u ≤ ·)).Nonempty := ⟨r, Finset.mem_filter.mpr ⟨hr_req, hu_lt.le⟩⟩
    let r' := (reqs.filter (u ≤ ·)).min' hne
    have hr'_in : r' ∈ delayUpdatesToRequests reqs upds :=
      mem_delayUpdatesToRequests_iff.mpr ⟨u, hu_upd, hne, rfl⟩
    have hr'_lt_r : r' < r := lt_of_le_of_ne
      (Finset.min'_le _ r (Finset.mem_filter.mpr ⟨hr_req, hu_lt.le⟩))
      fun hrr ↦ hr_not (hrr ▸ hr'_in)
    exact (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2.trans (Finset.le_max' _ r'
      (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hr'_in, hr'_lt_r⟩)))

/-- Modifying any cache update schedule `upds` via `delayUpdatesToRequests` yields a schedule
updating exclusively at request arrivals whose cumulative cost never exceeds that of `upds`. -/
theorem pullHorizonCost_delayUpdatesToRequests_le {cf ca b_n lam_n t_init : ℝ}
    {reqs upds : Finset ℝ} (hcf : 0 ≤ cf) (hca : 0 ≤ ca) (hb : 0 ≤ b_n) (hlam : 0 ≤ lam_n)
    (hreqs : ∀ r ∈ reqs, t_init ≤ r) :
    pullHorizonCost cf ca b_n lam_n t_init reqs (delayUpdatesToRequests reqs upds) ≤
      pullHorizonCost cf ca b_n lam_n t_init reqs upds :=
  pullHorizonCost_le_of_age hcf hca hb hlam hreqs (card_delayUpdatesToRequests_le reqs upds)
    (fun _ hr ↦ let ⟨hr_req, hr_not⟩ := Finset.mem_filter.mp hr
      Finset.mem_filter.mpr
        ⟨hr_req, fun hu ↦ hr_not (mem_delayUpdatesToRequests_of_mem_reqs hr_req hu)⟩)
    (fun _ hr_req hr_not ↦
      (elapsedCacheAge_delayUpdatesToRequests_le hr_req hr_not (hreqs _ hr_req)).2)

/-- Long-horizon time-average `limsup` cost dominance as `T → ∞` for any schedule family
`(reqs T, upds T)` whose time-averaged cost is eventually bounded above. -/
theorem limsup_div_pullHorizonCost_delayUpdatesToRequests_le
    {cf ca b_n lam_n t_init : ℝ} {reqs upds : ℝ → Finset ℝ}
    (hcf : 0 ≤ cf) (hca : 0 ≤ ca) (hb : 0 ≤ b_n) (hlam : 0 ≤ lam_n)
    (hreqs : ∀ᶠ T in atTop, ∀ r ∈ reqs T, t_init ≤ r)
    (hbdd : IsBoundedUnder (· ≤ ·) atTop
      (fun T : ℝ ↦ pullHorizonCost cf ca b_n lam_n t_init (reqs T) (upds T) / T)) :
    limsup (fun T : ℝ ↦ pullHorizonCost cf ca b_n lam_n t_init (reqs T)
        (delayUpdatesToRequests (reqs T) (upds T)) / T) atTop ≤
      limsup (fun T : ℝ ↦ pullHorizonCost cf ca b_n lam_n t_init (reqs T) (upds T) / T) atTop := by
  have hle : (fun T : ℝ ↦ pullHorizonCost cf ca b_n lam_n t_init (reqs T)
        (delayUpdatesToRequests (reqs T) (upds T)) / T) ≤ᶠ[atTop]
      (fun T : ℝ ↦ pullHorizonCost cf ca b_n lam_n t_init (reqs T) (upds T) / T) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), hreqs] with T hT hT_reqs
    exact div_le_div_of_nonneg_right
      (pullHorizonCost_delayUpdatesToRequests_le hcf hca hb hlam hT_reqs) hT.le
  have hnonneg : ∀ᶠ T : ℝ in atTop, 0 ≤ pullHorizonCost cf ca b_n lam_n t_init (reqs T)
      (delayUpdatesToRequests (reqs T) (upds T)) / T := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), hreqs] with T hT hT_reqs
    exact div_nonneg (pullHorizonCost_nonneg _ hcf hca hb hlam hT_reqs) hT.le
  exact limsup_le_limsup hle (isCoboundedUnder_le_of_eventually_le atTop hnonneg) hbdd

/-! ### Discounted Bellman value iteration and threshold optimality -/

private lemma ae_nonneg_of_measure_Iio_zero {μ : Measure ℝ} (hμ : μ (Iio 0) = 0) :
    ∀ᵐ ξ ∂μ, 0 ≤ ξ := by rw [ae_iff]; convert hμ using 2; ext ξ; simp

private lemma min_sub_min_le_of_le {a₁ a₂ b₁ b₂ δ : ℝ} (h₁ : a₁ - b₁ ≤ δ) (h₂ : a₂ - b₂ ≤ δ) :
    min a₁ a₂ - min b₁ b₂ ≤ δ := by
  rcases min_cases b₁ b₂ with ⟨hb, _⟩ | ⟨hb, _⟩ <;> rw [hb]
  · linarith [min_le_left a₁ a₂]
  · linarith [min_le_right a₁ a₂]

private lemma integrable_shift_of_continuousOn_bounds {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} {B : ℝ} (hf_cont : ContinuousOn f (Ici 0))
    (hf_bnd : ∀ x ≥ 0, 0 ≤ f x ∧ f x ≤ B) (hμ : μ (Iio 0) = 0) {s : ℝ} (hs : 0 ≤ s) :
    Integrable (fun ξ ↦ f (s + ξ)) μ := by
  let h (ξ : ℝ) : ℝ := f (max (s + ξ) 0)
  have hh_cont : Continuous h := continuousOn_univ.mp <|
    hf_cont.comp ((continuous_const.add continuous_id').max continuous_const).continuousOn
      fun _ _ ↦ le_max_right _ _
  refine ((integrable_const B).mono' hh_cont.aestronglyMeasurable ?_).congr ?_
  · exact ae_of_all _ fun ξ ↦ by
      have hb := hf_bnd _ (le_max_right (s + ξ) 0); rw [Real.norm_of_nonneg hb.1]; exact hb.2
  · filter_upwards [ae_nonneg_of_measure_Iio_zero hμ] with ξ hξ
    simp [h, max_eq_left (add_nonneg hs hξ)]

private lemma continuousOn_integral_shift_of_continuousOn_bounds {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {f : ℝ → ℝ} {B : ℝ} (hf_cont : ContinuousOn f (Ici 0))
    (hf_bnd : ∀ x ≥ 0, 0 ≤ f x ∧ f x ≤ B) (hμ : μ (Iio 0) = 0) :
    ContinuousOn (fun s ↦ ∫ ξ, f (s + ξ) ∂μ) (Ici 0) := by
  let h (s ξ : ℝ) : ℝ := f (max (s + ξ) 0)
  have hh_ξ : ∀ s, Continuous (h s) := fun s ↦ continuousOn_univ.mp <|
    hf_cont.comp ((continuous_const.add continuous_id').max continuous_const).continuousOn
      fun _ _ ↦ le_max_right _ _
  have hh_s : ∀ ξ, Continuous (fun s ↦ h s ξ) := fun ξ ↦ continuousOn_univ.mp <|
    hf_cont.comp ((continuous_id'.add continuous_const).max continuous_const).continuousOn
      fun _ _ ↦ le_max_right _ _
  have hc : Continuous (fun s ↦ ∫ ξ, h s ξ ∂μ) := continuous_of_dominated
    (fun s ↦ (hh_ξ s).aestronglyMeasurable)
    (fun s ↦ ae_of_all _ fun ξ ↦ by
      have hb := hf_bnd _ (le_max_right (s + ξ) 0); rw [Real.norm_of_nonneg hb.1]; exact hb.2)
    (integrable_const B) (ae_of_all _ hh_s)
  refine hc.continuousOn.congr fun s hs ↦ integral_congr_ae ?_
  filter_upwards [ae_nonneg_of_measure_Iio_zero hμ] with ξ hξ
  simp [h, max_eq_left (add_nonneg hs hξ)]

private lemma bellman_threshold_props_of_regular {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {q cf ca b_n lam_n B : ℝ} {f : ℝ → ℝ}
    (hq : 0 ≤ q) (hcf : 0 ≤ cf) (hca : 0 < ca) (hb : 0 ≤ b_n) (hlam : 0 < lam_n)
    (hμ : μ (Iio 0) = 0) (hf_cont : ContinuousOn f (Ici 0)) (hf_mono : MonotoneOn f (Ici 0))
    (hf_bnd : ∀ x ≥ 0, 0 ≤ f x ∧ f x ≤ B) :
    let g := fun s : ℝ ↦ lam_n * ca * s + q * ∫ ξ, f (s + ξ) ∂μ
    let C := b_n * cf + q * ∫ ξ, f ξ ∂μ
    let τ := sInf {s ∈ Ici (0 : ℝ) | C ≤ g s}
    0 ≤ τ ∧ τ ≤ b_n * cf / (lam_n * ca) ∧ g τ = C ∧
      (∀ τ' ≥ 0, g τ' = C → τ' = τ) ∧ ∀ s ≥ 0, (s > τ → C < g s) ∧ (s ≤ τ → g s ≤ C) := by
  intro g C τ
  let τ_max : ℝ := b_n * cf / (lam_n * ca)
  have hpos : 0 < lam_n * ca := mul_pos hlam hca
  have hτ_max : 0 ≤ τ_max := div_nonneg (mul_nonneg hb hcf) hpos.le
  have hg_cont : ContinuousOn g (Ici 0) :=
    (continuous_const.mul continuous_id').continuousOn.add
      (continuousOn_const.mul
        (continuousOn_integral_shift_of_continuousOn_bounds hf_cont hf_bnd hμ))
  have hg_strict : StrictMonoOn g (Ici 0) := fun s₁ hs₁ s₂ hs₂ hs₁₂ ↦ by
    have hint : ∫ ξ, f (s₁ + ξ) ∂μ ≤ ∫ ξ, f (s₂ + ξ) ∂μ := by
      refine integral_mono_ae (integrable_shift_of_continuousOn_bounds hf_cont hf_bnd hμ hs₁)
        (integrable_shift_of_continuousOn_bounds hf_cont hf_bnd hμ hs₂) ?_
      filter_upwards [ae_nonneg_of_measure_Iio_zero hμ] with ξ hξ
      exact hf_mono (add_nonneg hs₁ hξ) (add_nonneg hs₂ hξ) (by linarith)
    dsimp only [g]; linarith [mul_lt_mul_of_pos_left hs₁₂ hpos, mul_le_mul_of_nonneg_left hint hq]
  have hg0 : g 0 ≤ C := by simp only [g, C, mul_zero, zero_add]; linarith [mul_nonneg hb hcf]
  have hg_max : C ≤ g τ_max := by
    have h0 : Integrable f μ := by
      simpa using integrable_shift_of_continuousOn_bounds hf_cont hf_bnd hμ (le_rfl : (0 : ℝ) ≤ 0)
    have hint : ∫ ξ, f ξ ∂μ ≤ ∫ ξ, f (τ_max + ξ) ∂μ := by
      refine integral_mono_ae h0
        (integrable_shift_of_continuousOn_bounds hf_cont hf_bnd hμ hτ_max) ?_
      filter_upwards [ae_nonneg_of_measure_Iio_zero hμ] with ξ hξ
      exact hf_mono hξ (add_nonneg hτ_max hξ) (by linarith)
    dsimp only [g, C]; rw [mul_div_cancel₀ _ hpos.ne']
    linarith [mul_le_mul_of_nonneg_left hint hq]
  obtain ⟨τ₀, hτ₀_mem, hτ₀_eq⟩ := intermediate_value_Icc hτ_max
    (hg_cont.mono Icc_subset_Ici_self) ⟨hg0, hg_max⟩
  have hτ_eq : τ = τ₀ := IsLeast.csInf_eq ⟨⟨hτ₀_mem.1, hτ₀_eq.ge⟩, fun s hs ↦ by
    by_contra! hlt; linarith [hg_strict hs.1 hτ₀_mem.1 hlt, hs.2]⟩
  refine ⟨by rw [hτ_eq]; exact hτ₀_mem.1, ?_, by rw [hτ_eq]; exact hτ₀_eq,
    fun τ' hτ' hτ'_eq ↦ by
      rw [hτ_eq]; exact hg_strict.injOn hτ' hτ₀_mem.1 (hτ'_eq.trans hτ₀_eq.symm),
    fun s hs ↦ ⟨fun hgt ↦ ?_, fun hle ↦ ?_⟩⟩
  · change τ ≤ τ_max; rw [hτ_eq]; exact hτ₀_mem.2
  · change s > τ at hgt; rw [hτ_eq] at hgt; linarith [hg_strict hτ₀_mem.1 hs hgt]
  · change s ≤ τ at hle; rw [hτ_eq] at hle; linarith [hg_strict.monotoneOn hs hτ₀_mem.1 hle]

/-- One-step single-item caching cost at elapsed age `s`, request indicator `r : Bool`, and fetch
decision `u : Bool` (`true` fetches at cost `b_n * cf`; `false` serves at `lam_n * ca * s` when
`r = true` and `0` otherwise). -/
def cacheOneStepCost (cf ca b_n lam_n s : ℝ) (r u : Bool) : ℝ :=
  if u then b_n * cf else if r then lam_n * ca * s else 0

/-- Definitional expansion of `cacheOneStepCost`. -/
theorem cacheOneStepCost_def (cf ca b_n lam_n s : ℝ) (r u : Bool) :
    cacheOneStepCost cf ca b_n lam_n s r u =
      if u then b_n * cf else if r then lam_n * ca * s else 0 := rfl

@[simp, grind =]
theorem cacheOneStepCost_true (cf ca b_n lam_n s : ℝ) (r : Bool) :
    cacheOneStepCost cf ca b_n lam_n s r true = b_n * cf := rfl

@[simp, grind =]
theorem cacheOneStepCost_false_true (cf ca b_n lam_n s : ℝ) :
    cacheOneStepCost cf ca b_n lam_n s true false = lam_n * ca * s := rfl

@[simp, grind =]
theorem cacheOneStepCost_false_false (cf ca b_n lam_n s : ℝ) :
    cacheOneStepCost cf ca b_n lam_n s false false = 0 := rfl

/-- Finite-horizon `m`-step discounted Bellman value function for single-item caching with discount
factor `q` and interarrival law `μ` between consecutive decision epochs. -/
noncomputable def discountedCacheValue :
    ℕ → ℝ → ℝ → ℝ → ℝ → ℝ → Measure ℝ → ℝ → Bool → ℝ
  | 0, _, _, _, _, _, _, _, _ => 0
  | m + 1, q, cf, ca, b_n, lam_n, μ, s, r =>
      min ((if r then lam_n * ca * s else 0) +
          q * ∫ ξ, discountedCacheValue m q cf ca b_n lam_n μ (s + ξ) true ∂μ)
        (b_n * cf + q * ∫ ξ, discountedCacheValue m q cf ca b_n lam_n μ ξ true ∂μ)

@[simp, grind =]
theorem discountedCacheValue_zero (q cf ca b_n lam_n : ℝ) (μ : Measure ℝ) (s : ℝ) (r : Bool) :
    discountedCacheValue 0 q cf ca b_n lam_n μ s r = 0 := rfl

/-- Bellman value-iteration recurrence for `discountedCacheValue` at horizon `m + 1`. -/
@[simp, grind =]
theorem discountedCacheValue_succ (m : ℕ) (q cf ca b_n lam_n : ℝ) (μ : Measure ℝ)
    (s : ℝ) (r : Bool) :
    discountedCacheValue (m + 1) q cf ca b_n lam_n μ s r =
      min ((if r then lam_n * ca * s else 0) +
          q * ∫ ξ, discountedCacheValue m q cf ca b_n lam_n μ (s + ξ) true ∂μ)
        (b_n * cf + q * ∫ ξ, discountedCacheValue m q cf ca b_n lam_n μ ξ true ∂μ) := rfl

/-- Projected `m + 1`-step discounted Bellman objective when taking action `u` at `(s, r)`. -/
noncomputable def discountedCacheActionValue (m : ℕ) (q cf ca b_n lam_n : ℝ) (μ : Measure ℝ)
    (s : ℝ) (r u : Bool) : ℝ :=
  cacheOneStepCost cf ca b_n lam_n s r u +
    q * ∫ ξ, discountedCacheValue m q cf ca b_n lam_n μ ((if u then 0 else s) + ξ) true ∂μ

/-- Definitional expansion of `discountedCacheActionValue`. -/
theorem discountedCacheActionValue_def (m : ℕ) (q cf ca b_n lam_n : ℝ) (μ : Measure ℝ)
    (s : ℝ) (r u : Bool) :
    discountedCacheActionValue m q cf ca b_n lam_n μ s r u =
      cacheOneStepCost cf ca b_n lam_n s r u +
        q * ∫ ξ, discountedCacheValue m q cf ca b_n lam_n μ ((if u then 0 else s) + ξ) true ∂μ :=
  rfl

@[simp, grind =]
theorem discountedCacheActionValue_false (m : ℕ) (q cf ca b_n lam_n : ℝ) (μ : Measure ℝ)
    (s : ℝ) (r : Bool) :
    discountedCacheActionValue m q cf ca b_n lam_n μ s r false =
      (if r then lam_n * ca * s else 0) +
        q * ∫ ξ, discountedCacheValue m q cf ca b_n lam_n μ (s + ξ) true ∂μ := by
  simp [discountedCacheActionValue, cacheOneStepCost]

@[simp, grind =]
theorem discountedCacheActionValue_true (m : ℕ) (q cf ca b_n lam_n : ℝ) (μ : Measure ℝ)
    (s : ℝ) (r : Bool) :
    discountedCacheActionValue m q cf ca b_n lam_n μ s r true =
      b_n * cf + q * ∫ ξ, discountedCacheValue m q cf ca b_n lam_n μ ξ true ∂μ := by
  simp [discountedCacheActionValue, cacheOneStepCost]

/-- `discountedCacheValue (m + 1)` equals the binary minimum over `u ∈ {false, true}`. -/
theorem discountedCacheValue_succ_eq_min_actionValue (m : ℕ) (q cf ca b_n lam_n : ℝ)
    (μ : Measure ℝ) (s : ℝ) (r : Bool) :
    discountedCacheValue (m + 1) q cf ca b_n lam_n μ s r =
      min (discountedCacheActionValue m q cf ca b_n lam_n μ s r false)
        (discountedCacheActionValue m q cf ca b_n lam_n μ s r true) := by simp

/-- Closed-form piecewise formula for the `1`-step value iterate `discountedCacheValue 1`. -/
theorem discountedCacheValue_one {q cf ca b_n lam_n : ℝ} (μ : Measure ℝ) (s : ℝ) (r : Bool)
    (hcf : 0 ≤ cf) (hca : 0 < ca) (hb : 0 ≤ b_n) (hlam : 0 < lam_n) :
    discountedCacheValue 1 q cf ca b_n lam_n μ s r =
      if s > b_n * cf / (lam_n * ca) then (if r then b_n * cf else 0)
      else (if r then lam_n * ca * s else 0) := by
  rw [discountedCacheValue_succ]
  simp only [discountedCacheValue_zero, integral_zero, mul_zero, add_zero]
  cases r
  · simp [min_eq_left (mul_nonneg hb hcf)]
  · simp only [↓reduceIte, gt_iff_lt]
    have hpos : 0 < lam_n * ca := mul_pos hlam hca
    split_ifs with h
    · exact min_eq_right ((div_lt_iff₀' hpos).mp h).le
    · exact min_eq_left ((le_div_iff₀' hpos).mp (not_lt.mp h))

/-- Specialization of `discountedCacheValue` to `Measure.dirac 1` at `r = true`. -/
theorem discountedCacheValue_dirac_one (m : ℕ) (q cf ca b_n lam_n s : ℝ) :
    discountedCacheValue (m + 1) q cf ca b_n lam_n (Measure.dirac 1) s true =
      min (lam_n * ca * s +
          q * discountedCacheValue m q cf ca b_n lam_n (Measure.dirac 1) (s + 1) true)
        (b_n * cf + q * discountedCacheValue m q cf ca b_n lam_n (Measure.dirac 1) 1 true) := by
  simp [integral_dirac]

/-- Optimal finite-horizon Bellman age threshold `τ_m` at horizon `m`. -/
noncomputable def discountedCacheThreshold (m : ℕ) (q cf ca b_n lam_n : ℝ) (μ : Measure ℝ) : ℝ :=
  match m with
  | 0 => 0
  | m' + 1 => sInf {s ∈ Ici (0 : ℝ) |
      discountedCacheActionValue m' q cf ca b_n lam_n μ s true true ≤
        discountedCacheActionValue m' q cf ca b_n lam_n μ s true false}

/-- Definitional expansion of `discountedCacheThreshold` at horizon `m + 1`. -/
theorem discountedCacheThreshold_succ_def (m : ℕ) (q cf ca b_n lam_n : ℝ) (μ : Measure ℝ) :
    discountedCacheThreshold (m + 1) q cf ca b_n lam_n μ =
      sInf {s ∈ Ici (0 : ℝ) |
        discountedCacheActionValue m q cf ca b_n lam_n μ s true true ≤
          discountedCacheActionValue m q cf ca b_n lam_n μ s true false} := rfl

/-- Threshold action rule `u_m^*(s, r)`: fetch (`true`) iff `r = true` and `s > τ_m`. -/
noncomputable def discountedCacheOptimalAction (m : ℕ) (q cf ca b_n lam_n : ℝ) (μ : Measure ℝ)
    (s : ℝ) (r : Bool) : Bool :=
  if s > discountedCacheThreshold m q cf ca b_n lam_n μ then r else false

/-- Definitional expansion of `discountedCacheOptimalAction`. -/
theorem discountedCacheOptimalAction_def (m : ℕ) (q cf ca b_n lam_n : ℝ) (μ : Measure ℝ)
    (s : ℝ) (r : Bool) :
    discountedCacheOptimalAction m q cf ca b_n lam_n μ s r =
      if s > discountedCacheThreshold m q cf ca b_n lam_n μ then r else false := rfl

/-- Infinite-horizon discounted Bellman value function `v(s, r) = sup_m v_m(s, r)`. -/
noncomputable def infiniteDiscountedCacheValue (q cf ca b_n lam_n : ℝ) (μ : Measure ℝ)
    (s : ℝ) (r : Bool) : ℝ :=
  ⨆ m : ℕ, discountedCacheValue m q cf ca b_n lam_n μ s r

/-- Definitional expansion of `infiniteDiscountedCacheValue`. -/
theorem infiniteDiscountedCacheValue_def (q cf ca b_n lam_n : ℝ) (μ : Measure ℝ)
    (s : ℝ) (r : Bool) :
    infiniteDiscountedCacheValue q cf ca b_n lam_n μ s r =
      ⨆ m : ℕ, discountedCacheValue m q cf ca b_n lam_n μ s r := rfl

/-- Optimal infinite-horizon discounted Bellman threshold `τ^*` on `[0, ∞)`. -/
noncomputable def infiniteDiscountedThreshold (q cf ca b_n lam_n : ℝ) (μ : Measure ℝ) : ℝ :=
  sInf {s ∈ Ici (0 : ℝ) |
    b_n * cf + q * ∫ ξ, infiniteDiscountedCacheValue q cf ca b_n lam_n μ ξ true ∂μ ≤
      lam_n * ca * s + q * ∫ ξ, infiniteDiscountedCacheValue q cf ca b_n lam_n μ (s + ξ) true ∂μ}

/-- Definitional expansion of `infiniteDiscountedThreshold`. -/
theorem infiniteDiscountedThreshold_def (q cf ca b_n lam_n : ℝ) (μ : Measure ℝ) :
    infiniteDiscountedThreshold q cf ca b_n lam_n μ =
      sInf {s ∈ Ici (0 : ℝ) |
        b_n * cf + q * ∫ ξ, infiniteDiscountedCacheValue q cf ca b_n lam_n μ ξ true ∂μ ≤
          lam_n * ca * s +
            q * ∫ ξ, infiniteDiscountedCacheValue q cf ca b_n lam_n μ (s + ξ) true ∂μ} := rfl

section DiscountedRegularity

variable {q cf ca b_n lam_n : ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]

private lemma discountedCacheValue_regularity (m : ℕ)
    (hq : 0 ≤ q) (hcf : 0 ≤ cf) (hca : 0 ≤ ca) (hb : 0 ≤ b_n) (hlam : 0 ≤ lam_n)
    (hμ : μ (Iio 0) = 0) :
    (∀ s ≥ 0, ∀ r : Bool,
      0 ≤ discountedCacheValue m q cf ca b_n lam_n μ s r ∧
        discountedCacheValue m q cf ca b_n lam_n μ s r ≤
          (∑ k ∈ Finset.range m, q ^ k) * (b_n * cf)) ∧
      ∀ r : Bool,
        ContinuousOn (fun s ↦ discountedCacheValue m q cf ca b_n lam_n μ s r) (Ici 0) := by
  induction m with
  | zero => exact ⟨fun _ _ _ ↦ by simp, fun _ ↦ continuousOn_const⟩
  | succ m ih =>
    obtain ⟨hbnd, hcont⟩ := ih
    let B : ℝ := (∑ k ∈ Finset.range m, q ^ k) * (b_n * cf)
    have hf_bnd : ∀ x ≥ 0, 0 ≤ discountedCacheValue m q cf ca b_n lam_n μ x true ∧
        discountedCacheValue m q cf ca b_n lam_n μ x true ≤ B := fun x hx ↦ hbnd x hx true
    have hint_on := continuousOn_integral_shift_of_continuousOn_bounds (hcont true) hf_bnd hμ
    refine ⟨fun s hs r ↦ ?_, fun r ↦ ?_⟩
    · rw [discountedCacheValue_succ]
      have hint_s : 0 ≤ ∫ ξ, discountedCacheValue m q cf ca b_n lam_n μ (s + ξ) true ∂μ := by
        refine integral_nonneg_of_ae ?_
        filter_upwards [ae_nonneg_of_measure_Iio_zero hμ] with ξ hξ
        exact (hf_bnd _ (add_nonneg hs hξ)).1
      have hint_0 : 0 ≤ ∫ ξ, discountedCacheValue m q cf ca b_n lam_n μ ξ true ∂μ := by
        refine integral_nonneg_of_ae ?_
        filter_upwards [ae_nonneg_of_measure_Iio_zero hμ] with ξ hξ; exact (hf_bnd ξ hξ).1
      have hi0 : Integrable (fun ξ ↦ discountedCacheValue m q cf ca b_n lam_n μ ξ true) μ := by
        simpa using integrable_shift_of_continuousOn_bounds (hcont true) hf_bnd hμ
          (le_rfl : (0 : ℝ) ≤ 0)
      have hint_0_le : ∫ ξ, discountedCacheValue m q cf ca b_n lam_n μ ξ true ∂μ ≤ B := by
        refine (integral_mono_ae hi0 (integrable_const B) ?_).trans_eq (by simp)
        filter_upwards [ae_nonneg_of_measure_Iio_zero hμ] with ξ hξ; exact (hf_bnd ξ hξ).2
      have hc0 : 0 ≤ (if r then lam_n * ca * s else 0) := by
        cases r <;> simp [mul_nonneg (mul_nonneg hlam hca) hs]
      refine ⟨le_min (add_nonneg hc0 (mul_nonneg hq hint_s))
        (add_nonneg (mul_nonneg hb hcf) (mul_nonneg hq hint_0)), (min_le_right _ _).trans ?_⟩
      have hsum : b_n * cf + q * B = (∑ k ∈ Finset.range (m + 1), q ^ k) * (b_n * cf) := by
        simp only [B, Finset.sum_range_succ', pow_zero, pow_succ', ← Finset.mul_sum]; ring
      linarith [mul_le_mul_of_nonneg_left hint_0_le hq]
    · have hbranch1 : ContinuousOn (fun s ↦ (if r then lam_n * ca * s else 0) +
          q * ∫ ξ, discountedCacheValue m q cf ca b_n lam_n μ (s + ξ) true ∂μ) (Ici 0) := by
        refine ContinuousOn.add ?_ (continuousOn_const.mul hint_on)
        cases r; · exact continuousOn_const
        · exact (continuous_const.mul continuous_id').continuousOn
      exact continuous_min.comp_continuousOn (hbranch1.prodMk continuousOn_const)

/-- Finite-horizon value iterates are nonnegative and bounded above on `[0, ∞)`. -/
theorem discountedCacheValue_bounds (m : ℕ) {s : ℝ} (r : Bool) (hq : 0 ≤ q) (hcf : 0 ≤ cf)
    (hca : 0 ≤ ca) (hb : 0 ≤ b_n) (hlam : 0 ≤ lam_n) (hμ : μ (Iio 0) = 0) (hs : 0 ≤ s) :
    0 ≤ discountedCacheValue m q cf ca b_n lam_n μ s r ∧
      discountedCacheValue m q cf ca b_n lam_n μ s r ≤ (∑ k ∈ Finset.range m, q ^ k) * (b_n * cf) :=
  (discountedCacheValue_regularity m hq hcf hca hb hlam hμ).1 s hs r

/-- Finite-horizon value iterates are continuous in the cache age `s` on `[0, ∞)`. -/
theorem continuousOn_discountedCacheValue (m : ℕ) (r : Bool) (hq : 0 ≤ q) (hcf : 0 ≤ cf)
    (hca : 0 ≤ ca) (hb : 0 ≤ b_n) (hlam : 0 ≤ lam_n) (hμ : μ (Iio 0) = 0) :
    ContinuousOn (fun s ↦ discountedCacheValue m q cf ca b_n lam_n μ s r) (Ici 0) :=
  (discountedCacheValue_regularity m hq hcf hca hb hlam hμ).2 r

/-- Shifted finite-horizon value iterates are integrable against `μ` for every `s ≥ 0`. -/
theorem integrable_discountedCacheValue_shift (m : ℕ) {s : ℝ} (r : Bool) (hq : 0 ≤ q)
    (hcf : 0 ≤ cf) (hca : 0 ≤ ca) (hb : 0 ≤ b_n) (hlam : 0 ≤ lam_n) (hμ : μ (Iio 0) = 0)
    (hs : 0 ≤ s) :
    Integrable (fun ξ ↦ discountedCacheValue m q cf ca b_n lam_n μ (s + ξ) r) μ :=
  integrable_shift_of_continuousOn_bounds
    (continuousOn_discountedCacheValue m r hq hcf hca hb hlam hμ)
    (fun _ hx ↦ discountedCacheValue_bounds m r hq hcf hca hb hlam hμ hx) hμ hs

/-- Finite-horizon value iterates are monotonically nondecreasing in the horizon `m` for `s ≥ 0`. -/
theorem monotone_discountedCacheValue_horizon {s : ℝ} (r : Bool) (hq : 0 ≤ q) (hcf : 0 ≤ cf)
    (hca : 0 ≤ ca) (hb : 0 ≤ b_n) (hlam : 0 ≤ lam_n) (hμ : μ (Iio 0) = 0) (hs : 0 ≤ s) :
    Monotone (fun m ↦ discountedCacheValue m q cf ca b_n lam_n μ s r) := by
  refine monotone_nat_of_le_succ fun m ↦ ?_
  induction m generalizing s r with
  | zero => simpa using (discountedCacheValue_bounds 1 r hq hcf hca hb hlam hμ hs).1
  | succ m ih =>
    rw [discountedCacheValue_succ (m + 1), discountedCacheValue_succ m]
    have hi : ∀ t ≥ 0, ∫ ξ, discountedCacheValue m q cf ca b_n lam_n μ (t + ξ) true ∂μ ≤
        ∫ ξ, discountedCacheValue (m + 1) q cf ca b_n lam_n μ (t + ξ) true ∂μ := fun t ht ↦ by
      refine integral_mono_ae
        (integrable_discountedCacheValue_shift m true hq hcf hca hb hlam hμ ht)
        (integrable_discountedCacheValue_shift (m + 1) true hq hcf hca hb hlam hμ ht) ?_
      filter_upwards [ae_nonneg_of_measure_Iio_zero hμ] with ξ hξ; exact ih true (add_nonneg ht hξ)
    have hint2 : ∫ ξ, discountedCacheValue m q cf ca b_n lam_n μ ξ true ∂μ ≤
        ∫ ξ, discountedCacheValue (m + 1) q cf ca b_n lam_n μ ξ true ∂μ := by
      simpa only [zero_add] using hi 0 le_rfl
    exact min_le_min (by linarith [mul_le_mul_of_nonneg_left (hi s hs) hq])
      (by linarith [mul_le_mul_of_nonneg_left hint2 hq])

/-- For every horizon `m` and request state `r`, `discountedCacheValue m` is monotonically
nondecreasing in the cache age `s` on `[0, ∞)`. -/
theorem monotoneOn_discountedCacheValue (m : ℕ) (r : Bool) (hq : 0 ≤ q) (hcf : 0 ≤ cf)
    (hca : 0 ≤ ca) (hb : 0 ≤ b_n) (hlam : 0 ≤ lam_n) (hμ : μ (Iio 0) = 0) :
    MonotoneOn (fun s ↦ discountedCacheValue m q cf ca b_n lam_n μ s r) (Ici 0) := by
  induction m generalizing r with
  | zero => intro _ _ _ _; simp
  | succ m ih =>
    intro s₁ hs₁ s₂ hs₂ hs₁₂; dsimp only; rw [discountedCacheValue_succ, discountedCacheValue_succ]
    have hc : (if r then lam_n * ca * s₁ else 0) ≤ (if r then lam_n * ca * s₂ else 0) := by
      cases r; · simp
      · simpa using mul_le_mul_of_nonneg_left hs₁₂ (mul_nonneg hlam hca)
    have hint : ∫ ξ, discountedCacheValue m q cf ca b_n lam_n μ (s₁ + ξ) true ∂μ ≤
        ∫ ξ, discountedCacheValue m q cf ca b_n lam_n μ (s₂ + ξ) true ∂μ := by
      refine integral_mono_ae
        (integrable_discountedCacheValue_shift m true hq hcf hca hb hlam hμ hs₁)
        (integrable_discountedCacheValue_shift m true hq hcf hca hb hlam hμ hs₂) ?_
      filter_upwards [ae_nonneg_of_measure_Iio_zero hμ] with ξ hξ
      exact ih true (add_nonneg hs₁ hξ) (add_nonneg hs₂ hξ) (by linarith)
    exact min_le_min (by linarith [mul_le_mul_of_nonneg_left hint hq]) le_rfl

/-- Age-increment bound: increasing the cache age from `ξ ≥ 0` to `s + ξ` increases
`discountedCacheValue m ... true` by at most `b_n * cf`. -/
theorem discountedCacheValue_sub_le (m : ℕ) (s : ℝ) {ξ : ℝ} (hq : 0 ≤ q) (hcf : 0 ≤ cf)
    (hca : 0 ≤ ca) (hb : 0 ≤ b_n) (hlam : 0 ≤ lam_n) (hμ : μ (Iio 0) = 0) (hξ : 0 ≤ ξ) :
    discountedCacheValue m q cf ca b_n lam_n μ (s + ξ) true -
      discountedCacheValue m q cf ca b_n lam_n μ ξ true ≤ b_n * cf := by
  cases m with
  | zero => simp only [discountedCacheValue_zero, sub_self]; exact mul_nonneg hb hcf
  | succ m =>
    have hupper : discountedCacheValue (m + 1) q cf ca b_n lam_n μ (s + ξ) true ≤
        b_n * cf + q * ∫ η, discountedCacheValue m q cf ca b_n lam_n μ η true ∂μ := min_le_right _ _
    have h0 : Integrable (fun η ↦ discountedCacheValue m q cf ca b_n lam_n μ η true) μ := by
      simpa using integrable_discountedCacheValue_shift m true hq hcf hca hb hlam hμ
        (le_rfl : (0 : ℝ) ≤ 0)
    have hint : ∫ η, discountedCacheValue m q cf ca b_n lam_n μ η true ∂μ ≤
        ∫ η, discountedCacheValue m q cf ca b_n lam_n μ (ξ + η) true ∂μ := by
      refine integral_mono_ae h0
        (integrable_discountedCacheValue_shift m true hq hcf hca hb hlam hμ hξ) ?_
      filter_upwards [ae_nonneg_of_measure_Iio_zero hμ] with η hη
      exact monotoneOn_discountedCacheValue m true hq hcf hca hb hlam hμ hη
        (add_nonneg hξ hη) (by linarith)
    have hlower : q * ∫ η, discountedCacheValue m q cf ca b_n lam_n μ η true ∂μ ≤
        discountedCacheValue (m + 1) q cf ca b_n lam_n μ ξ true := by
      rw [discountedCacheValue_succ]; simp only [↓reduceIte]
      refine le_min ?_ (by linarith [mul_nonneg hb hcf])
      linarith [mul_le_mul_of_nonneg_left hint hq, mul_nonneg (mul_nonneg hlam hca) hξ]
    linarith

/-- At a non-request epoch (`r = false`), serving (`u = false`) beats fetching (`u = true`) by at
least `(1 - q) * (b_n * cf)` for all `s ≥ 0`. -/
theorem discountedCacheActionValue_false_sub_le (m : ℕ) {s : ℝ} (hq : 0 ≤ q) (hcf : 0 ≤ cf)
    (hca : 0 ≤ ca) (hb : 0 ≤ b_n) (hlam : 0 ≤ lam_n) (hμ : μ (Iio 0) = 0) (hs : 0 ≤ s) :
    (1 - q) * (b_n * cf) ≤
      discountedCacheActionValue m q cf ca b_n lam_n μ s false true -
        discountedCacheActionValue m q cf ca b_n lam_n μ s false false := by
  simp only [discountedCacheActionValue_true, discountedCacheActionValue_false,
    Bool.false_eq_true, ↓reduceIte, zero_add]
  have hint_s := integrable_discountedCacheValue_shift m true hq hcf hca hb hlam hμ hs
  have hint_0 : Integrable (fun ξ ↦ discountedCacheValue m q cf ca b_n lam_n μ ξ true) μ := by
    simpa using integrable_discountedCacheValue_shift m true hq hcf hca hb hlam hμ
      (le_rfl : (0 : ℝ) ≤ 0)
  have hdiff : ∫ ξ, discountedCacheValue m q cf ca b_n lam_n μ (s + ξ) true ∂μ -
      ∫ ξ, discountedCacheValue m q cf ca b_n lam_n μ ξ true ∂μ ≤ b_n * cf := by
    rw [← integral_sub hint_s hint_0]
    refine (integral_mono_ae (hint_s.sub hint_0) (integrable_const (b_n * cf)) ?_).trans_eq
      (by simp)
    filter_upwards [ae_nonneg_of_measure_Iio_zero hμ] with ξ hξ
    exact discountedCacheValue_sub_le m s hq hcf hca hb hlam hμ hξ
  nlinarith

/-- Existence, uniqueness, and `[0, b_n * cf / (lam_n * ca)]` bounds of `discountedCacheThreshold`
for every `m ≥ 1`. -/
theorem exists_unique_discountedCacheThreshold {m : ℕ} (hm : 1 ≤ m) (hq : 0 ≤ q) (hcf : 0 ≤ cf)
    (hca : 0 < ca) (hb : 0 ≤ b_n) (hlam : 0 < lam_n) (hμ : μ (Iio 0) = 0) :
    let τ := discountedCacheThreshold m q cf ca b_n lam_n μ
    0 ≤ τ ∧ τ ≤ b_n * cf / (lam_n * ca) ∧
      discountedCacheActionValue (m - 1) q cf ca b_n lam_n μ τ true false =
        discountedCacheActionValue (m - 1) q cf ca b_n lam_n μ τ true true ∧
      ∀ τ' ≥ 0, discountedCacheActionValue (m - 1) q cf ca b_n lam_n μ τ' true false =
        discountedCacheActionValue (m - 1) q cf ca b_n lam_n μ τ' true true → τ' = τ := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
  obtain ⟨h0, hle, heq, huniq, _⟩ := bellman_threshold_props_of_regular hq hcf hca hb hlam hμ
    (continuousOn_discountedCacheValue m' true hq hcf hca.le hb hlam.le hμ)
    (monotoneOn_discountedCacheValue m' true hq hcf hca.le hb hlam.le hμ)
    (fun _ hx ↦ discountedCacheValue_bounds m' true hq hcf hca.le hb hlam.le hμ hx)
  simp only [Nat.add_sub_cancel, discountedCacheThreshold_succ_def,
    discountedCacheActionValue_true, discountedCacheActionValue_false, ↓reduceIte] at *
  exact ⟨h0, hle, heq, huniq⟩

/-- At `r = true`, fetching strictly beats serving above `discountedCacheThreshold (m + 1)`, while
serving beats or ties fetching on `[0, discountedCacheThreshold (m + 1)]`. -/
theorem discountedCacheThreshold_optimality_true (m : ℕ) {s : ℝ} (hq : 0 ≤ q) (hcf : 0 ≤ cf)
    (hca : 0 < ca) (hb : 0 ≤ b_n) (hlam : 0 < lam_n) (hμ : μ (Iio 0) = 0) (hs : 0 ≤ s) :
    (s > discountedCacheThreshold (m + 1) q cf ca b_n lam_n μ →
        discountedCacheActionValue m q cf ca b_n lam_n μ s true true <
          discountedCacheActionValue m q cf ca b_n lam_n μ s true false) ∧
      (s ≤ discountedCacheThreshold (m + 1) q cf ca b_n lam_n μ →
        discountedCacheActionValue m q cf ca b_n lam_n μ s true false ≤
          discountedCacheActionValue m q cf ca b_n lam_n μ s true true) := by
  obtain ⟨_, _, _, _, hopt⟩ := bellman_threshold_props_of_regular hq hcf hca hb hlam hμ
    (continuousOn_discountedCacheValue m true hq hcf hca.le hb hlam.le hμ)
    (monotoneOn_discountedCacheValue m true hq hcf hca.le hb hlam.le hμ)
    (fun _ hx ↦ discountedCacheValue_bounds m true hq hcf hca.le hb hlam.le hμ hx)
  simpa [discountedCacheThreshold_succ_def, discountedCacheActionValue_true,
    discountedCacheActionValue_false] using hopt s hs

/-- The threshold action `discountedCacheOptimalAction (m + 1)` achieves `discountedCacheValue`
for all `s ≥ 0` and `r : Bool`. -/
theorem discountedCacheValue_eq_optimalAction (m : ℕ) {s : ℝ} (r : Bool) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (hcf : 0 ≤ cf) (hca : 0 < ca) (hb : 0 ≤ b_n) (hlam : 0 < lam_n) (hμ : μ (Iio 0) = 0)
    (hs : 0 ≤ s) :
    discountedCacheValue (m + 1) q cf ca b_n lam_n μ s r =
      discountedCacheActionValue m q cf ca b_n lam_n μ s r
        (discountedCacheOptimalAction (m + 1) q cf ca b_n lam_n μ s r) := by
  rw [discountedCacheValue_succ_eq_min_actionValue, discountedCacheOptimalAction_def]
  cases r
  · simp only [ite_self]; refine min_eq_left ?_
    linarith [discountedCacheActionValue_false_sub_le m hq hcf hca.le hb hlam.le hμ hs,
      mul_nonneg (sub_nonneg.mpr hq1) (mul_nonneg hb hcf)]
  · obtain ⟨hgt_opt, hle_opt⟩ :=
      discountedCacheThreshold_optimality_true m hq hcf hca hb hlam hμ hs
    split_ifs with hgt
    · exact min_eq_right (hgt_opt hgt).le
    · exact min_eq_left (hle_opt (not_lt.mp hgt))

/-! ### Infinite-horizon discounted convergence and Bellman fixed point -/

/-- Contraction rate of finite-horizon value iteration: consecutive iterates differ by at most
`q ^ m * (b_n * cf)` on `[0, ∞)`. -/
theorem abs_discountedCacheValue_succ_sub_le (m : ℕ) {s : ℝ} (r : Bool) (hq : 0 ≤ q) (hcf : 0 ≤ cf)
    (hca : 0 ≤ ca) (hb : 0 ≤ b_n) (hlam : 0 ≤ lam_n) (hμ : μ (Iio 0) = 0) (hs : 0 ≤ s) :
    |discountedCacheValue (m + 1) q cf ca b_n lam_n μ s r -
        discountedCacheValue m q cf ca b_n lam_n μ s r| ≤ q ^ m * (b_n * cf) := by
  rw [abs_of_nonneg (sub_nonneg.mpr
    (monotone_discountedCacheValue_horizon r hq hcf hca hb hlam hμ hs (Nat.le_succ m)))]
  induction m generalizing s r with
  | zero =>
    change discountedCacheValue 1 q cf ca b_n lam_n μ s r -
        discountedCacheValue 0 q cf ca b_n lam_n μ s r ≤ q ^ 0 * (b_n * cf)
    rw [discountedCacheValue_zero, sub_zero, pow_zero, one_mul, discountedCacheValue_succ]
    exact (min_le_right _ _).trans_eq (by simp)
  | succ m ih =>
    change discountedCacheValue (m + 1 + 1) q cf ca b_n lam_n μ s r -
        discountedCacheValue (m + 1) q cf ca b_n lam_n μ s r ≤ q ^ (m + 1) * (b_n * cf)
    rw [discountedCacheValue_succ (m + 1), discountedCacheValue_succ m]
    have hdiff_int : ∀ t ≥ 0,
        ∫ ξ, discountedCacheValue (m + 1) q cf ca b_n lam_n μ (t + ξ) true ∂μ -
          ∫ ξ, discountedCacheValue m q cf ca b_n lam_n μ (t + ξ) true ∂μ ≤ q ^ m * (b_n * cf) := by
      intro t ht
      have hi1 := integrable_discountedCacheValue_shift (m + 1) true hq hcf hca hb hlam hμ ht
      have hi0 := integrable_discountedCacheValue_shift m true hq hcf hca hb hlam hμ ht
      rw [← integral_sub hi1 hi0]
      refine (integral_mono_ae (hi1.sub hi0) (integrable_const (q ^ m * (b_n * cf))) ?_).trans_eq
        (by simp)
      filter_upwards [ae_nonneg_of_measure_Iio_zero hμ] with ξ hξ; exact ih true (add_nonneg ht hξ)
    refine min_sub_min_le_of_le ?_ ?_
    · rw [pow_succ']; linarith [mul_le_mul_of_nonneg_left (hdiff_int s hs) hq]
    · have h0 := hdiff_int 0 le_rfl; simp only [zero_add] at h0
      rw [pow_succ']; linarith [mul_le_mul_of_nonneg_left h0 hq]

/-- Uniform `(b_n * cf) / (1 - q)` upper bound on finite-horizon value iterates for `0 ≤ q < 1`. -/
theorem discountedCacheValue_le_div (m : ℕ) {s : ℝ} (r : Bool) (hq : 0 ≤ q) (hq1 : q < 1)
    (hcf : 0 ≤ cf) (hca : 0 ≤ ca) (hb : 0 ≤ b_n) (hlam : 0 ≤ lam_n) (hμ : μ (Iio 0) = 0)
    (hs : 0 ≤ s) :
    discountedCacheValue m q cf ca b_n lam_n μ s r ≤ (b_n * cf) / (1 - q) := by
  have hbnd := (discountedCacheValue_bounds m r hq hcf hca hb hlam hμ hs).2
  have hsum : ∑ k ∈ Finset.range m, q ^ k ≤ 1 / (1 - q) := by
    rw [le_div_iff₀ (sub_pos.mpr hq1)]; linarith [geom_sum_mul_neg q m, pow_nonneg hq m]
  exact hbnd.trans ((mul_le_mul_of_nonneg_right hsum (mul_nonneg hb hcf)).trans_eq (by ring))

/-- The sequence of `m`-step discounted value iterates is bounded above by
`(b_n * cf) / (1 - q)`. -/
theorem bddAbove_range_discountedCacheValue {s : ℝ} (r : Bool) (hq : 0 ≤ q) (hq1 : q < 1)
    (hcf : 0 ≤ cf) (hca : 0 ≤ ca) (hb : 0 ≤ b_n) (hlam : 0 ≤ lam_n) (hμ : μ (Iio 0) = 0)
    (hs : 0 ≤ s) :
    BddAbove (range fun m ↦ discountedCacheValue m q cf ca b_n lam_n μ s r) :=
  ⟨(b_n * cf) / (1 - q), forall_mem_range.mpr fun m ↦
    discountedCacheValue_le_div m r hq hq1 hcf hca hb hlam hμ hs⟩

/-- Finite-horizon value iterates converge monotonically as `m → ∞` to
`infiniteDiscountedCacheValue`. -/
theorem tendsto_discountedCacheValue {s : ℝ} (r : Bool) (hq : 0 ≤ q) (hq1 : q < 1) (hcf : 0 ≤ cf)
    (hca : 0 ≤ ca) (hb : 0 ≤ b_n) (hlam : 0 ≤ lam_n) (hμ : μ (Iio 0) = 0) (hs : 0 ≤ s) :
    Tendsto (fun m ↦ discountedCacheValue m q cf ca b_n lam_n μ s r)
      atTop (𝓝 (infiniteDiscountedCacheValue q cf ca b_n lam_n μ s r)) :=
  tendsto_atTop_ciSup (monotone_discountedCacheValue_horizon r hq hcf hca hb hlam hμ hs)
    (bddAbove_range_discountedCacheValue r hq hq1 hcf hca hb hlam hμ hs)

/-- `infiniteDiscountedCacheValue` is nonnegative and bounded above by `(b_n * cf) / (1 - q)` on
`[0, ∞)`. -/
theorem infiniteDiscountedCacheValue_bounds {s : ℝ} (r : Bool) (hq : 0 ≤ q) (hq1 : q < 1)
    (hcf : 0 ≤ cf) (hca : 0 ≤ ca) (hb : 0 ≤ b_n) (hlam : 0 ≤ lam_n) (hμ : μ (Iio 0) = 0)
    (hs : 0 ≤ s) :
    0 ≤ infiniteDiscountedCacheValue q cf ca b_n lam_n μ s r ∧
      infiniteDiscountedCacheValue q cf ca b_n lam_n μ s r ≤ (b_n * cf) / (1 - q) :=
  ⟨le_ciSup_of_le (bddAbove_range_discountedCacheValue r hq hq1 hcf hca hb hlam hμ hs) 0 (by simp),
    ciSup_le fun m ↦ discountedCacheValue_le_div m r hq hq1 hcf hca hb hlam hμ hs⟩

/-- Uniform geometric error bound between `infiniteDiscountedCacheValue` and `m`-step value
iteration on `[0, ∞)`. -/
theorem infiniteDiscountedCacheValue_sub_le (m : ℕ) {s : ℝ} (r : Bool) (hq : 0 ≤ q) (hq1 : q < 1)
    (hcf : 0 ≤ cf) (hca : 0 ≤ ca) (hb : 0 ≤ b_n) (hlam : 0 ≤ lam_n) (hμ : μ (Iio 0) = 0)
    (hs : 0 ≤ s) :
    infiniteDiscountedCacheValue q cf ca b_n lam_n μ s r -
      discountedCacheValue m q cf ca b_n lam_n μ s r ≤ q ^ m * (b_n * cf) / (1 - q) := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hstep : ∀ k : ℕ, discountedCacheValue (k + m) q cf ca b_n lam_n μ s r -
      discountedCacheValue m q cf ca b_n lam_n μ s r ≤ q ^ m * (b_n * cf) / (1 - q) := by
    intro k
    have htel : discountedCacheValue (k + m) q cf ca b_n lam_n μ s r -
        discountedCacheValue m q cf ca b_n lam_n μ s r ≤
          (∑ j ∈ Finset.range k, q ^ (m + j)) * (b_n * cf) := by
      induction k with
      | zero => simp
      | succ k ih =>
        have hlast := (le_abs_self _).trans
          (abs_discountedCacheValue_succ_sub_le (k + m) r hq hcf hca hb hlam hμ hs)
        have hidx : k + 1 + m = k + m + 1 := by omega
        have hpow : q ^ (k + m) = q ^ (m + k) := by rw [Nat.add_comm]
        rw [hidx, Finset.sum_range_succ, add_mul, ← hpow]; linarith
    have hgeom : ∑ j ∈ Finset.range k, q ^ (m + j) ≤ q ^ m / (1 - q) := by
      have hfactor : ∑ j ∈ Finset.range k, q ^ (m + j) = q ^ m * ∑ j ∈ Finset.range k, q ^ j := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ pow_add q m j
      rw [hfactor, le_div_iff₀ h1q, mul_assoc]
      refine (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hq m)).trans_eq (mul_one _)
      linarith [geom_sum_mul_neg q k, pow_nonneg hq k]
    exact htel.trans ((mul_le_mul_of_nonneg_right hgeom (mul_nonneg hb hcf)).trans_eq (by ring))
  exact le_of_tendsto (((tendsto_discountedCacheValue r hq hq1 hcf hca hb hlam hμ hs).comp
    (tendsto_add_atTop_nat m)).sub_const _) (Eventually.of_forall hstep)

/-- `infiniteDiscountedCacheValue` is continuous in `s` on `[0, ∞)`. -/
theorem continuousOn_infiniteDiscountedCacheValue (r : Bool) (hq : 0 ≤ q) (hq1 : q < 1)
    (hcf : 0 ≤ cf) (hca : 0 ≤ ca) (hb : 0 ≤ b_n) (hlam : 0 ≤ lam_n) (hμ : μ (Iio 0) = 0) :
    ContinuousOn (fun s ↦ infiniteDiscountedCacheValue q cf ca b_n lam_n μ s r) (Ici 0) := by
  have hunif : TendstoUniformlyOn (fun m s ↦ discountedCacheValue m q cf ca b_n lam_n μ s r)
      (fun s ↦ infiniteDiscountedCacheValue q cf ca b_n lam_n μ s r) atTop (Ici 0) := by
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    have htend : Tendsto (fun m : ℕ ↦ q ^ m * (b_n * cf) / (1 - q)) atTop (𝓝 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hq hq1).mul_const (b_n * cf)).div_const
        (1 - q)
    filter_upwards [htend.eventually (gt_mem_nhds hε)] with m hm s hs
    have hle : discountedCacheValue m q cf ca b_n lam_n μ s r ≤
        infiniteDiscountedCacheValue q cf ca b_n lam_n μ s r :=
      le_ciSup (bddAbove_range_discountedCacheValue r hq hq1 hcf hca hb hlam hμ hs) m
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle)]
    exact (infiniteDiscountedCacheValue_sub_le m r hq hq1 hcf hca hb hlam hμ hs).trans_lt hm
  exact hunif.continuousOn (Eventually.of_forall fun m ↦
    continuousOn_discountedCacheValue m r hq hcf hca hb hlam hμ).frequently

/-- `infiniteDiscountedCacheValue` is monotonically nondecreasing in `s` on `[0, ∞)`. -/
theorem monotoneOn_infiniteDiscountedCacheValue (r : Bool) (hq : 0 ≤ q) (hq1 : q < 1)
    (hcf : 0 ≤ cf) (hca : 0 ≤ ca) (hb : 0 ≤ b_n) (hlam : 0 ≤ lam_n) (hμ : μ (Iio 0) = 0) :
    MonotoneOn (fun s ↦ infiniteDiscountedCacheValue q cf ca b_n lam_n μ s r) (Ici 0) :=
  fun _ hs₁ _ hs₂ hs₁₂ ↦ le_of_tendsto_of_tendsto
    (tendsto_discountedCacheValue r hq hq1 hcf hca hb hlam hμ hs₁)
    (tendsto_discountedCacheValue r hq hq1 hcf hca hb hlam hμ hs₂)
    (Eventually.of_forall fun m ↦
      monotoneOn_discountedCacheValue m r hq hcf hca hb hlam hμ hs₁ hs₂ hs₁₂)

/-- Shifted infinite-horizon value functions are integrable against `μ` for every `s ≥ 0`. -/
theorem integrable_infiniteDiscountedCacheValue_shift {s : ℝ} (r : Bool) (hq : 0 ≤ q) (hq1 : q < 1)
    (hcf : 0 ≤ cf) (hca : 0 ≤ ca) (hb : 0 ≤ b_n) (hlam : 0 ≤ lam_n) (hμ : μ (Iio 0) = 0)
    (hs : 0 ≤ s) :
    Integrable (fun ξ ↦ infiniteDiscountedCacheValue q cf ca b_n lam_n μ (s + ξ) r) μ :=
  integrable_shift_of_continuousOn_bounds
    (continuousOn_infiniteDiscountedCacheValue r hq hq1 hcf hca hb hlam hμ)
    (fun _ hx ↦ infiniteDiscountedCacheValue_bounds r hq hq1 hcf hca hb hlam hμ hx) hμ hs

/-- Exact infinite-horizon discounted Bellman optimality equation on `[0, ∞)`. -/
theorem infiniteDiscountedCacheValue_bellman {s : ℝ} (r : Bool) (hq : 0 ≤ q) (hq1 : q < 1)
    (hcf : 0 ≤ cf) (hca : 0 ≤ ca) (hb : 0 ≤ b_n) (hlam : 0 ≤ lam_n) (hμ : μ (Iio 0) = 0)
    (hs : 0 ≤ s) :
    infiniteDiscountedCacheValue q cf ca b_n lam_n μ s r =
      min ((if r then lam_n * ca * s else 0) +
          q * ∫ ξ, infiniteDiscountedCacheValue q cf ca b_n lam_n μ (s + ξ) true ∂μ)
        (b_n * cf + q * ∫ ξ, infiniteDiscountedCacheValue q cf ca b_n lam_n μ ξ true ∂μ) := by
  have hint_tend : ∀ t ≥ 0,
      Tendsto (fun m ↦ ∫ ξ, discountedCacheValue m q cf ca b_n lam_n μ (t + ξ) true ∂μ)
        atTop (𝓝 (∫ ξ, infiniteDiscountedCacheValue q cf ca b_n lam_n μ (t + ξ) true ∂μ)) := by
    intro t ht
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (b_n * cf) / (1 - q))
      (fun m ↦ (integrable_discountedCacheValue_shift m true hq hcf hca hb hlam hμ
        ht).aestronglyMeasurable) (integrable_const _) (fun m ↦ ?_) ?_
    · filter_upwards [ae_nonneg_of_measure_Iio_zero hμ] with ξ hξ
      rw [Real.norm_of_nonneg (discountedCacheValue_bounds m true hq hcf hca hb hlam hμ
        (add_nonneg ht hξ)).1]
      exact discountedCacheValue_le_div m true hq hq1 hcf hca hb hlam hμ (add_nonneg ht hξ)
    · filter_upwards [ae_nonneg_of_measure_Iio_zero hμ] with ξ hξ
      exact tendsto_discountedCacheValue true hq hq1 hcf hca hb hlam hμ (add_nonneg ht hξ)
  have ht0 := hint_tend 0 le_rfl; simp only [zero_add] at ht0
  have hlhs : Tendsto (fun m ↦ discountedCacheValue (m + 1) q cf ca b_n lam_n μ s r)
      atTop (𝓝 (infiniteDiscountedCacheValue q cf ca b_n lam_n μ s r)) :=
    (tendsto_discountedCacheValue r hq hq1 hcf hca hb hlam hμ hs).comp (tendsto_add_atTop_nat 1)
  have hrhs : Tendsto (fun m ↦ discountedCacheValue (m + 1) q cf ca b_n lam_n μ s r) atTop
      (𝓝 (min ((if r then lam_n * ca * s else 0) +
          q * ∫ ξ, infiniteDiscountedCacheValue q cf ca b_n lam_n μ (s + ξ) true ∂μ)
        (b_n * cf + q * ∫ ξ, infiniteDiscountedCacheValue q cf ca b_n lam_n μ ξ true ∂μ))) := by
    simp only [discountedCacheValue_succ]
    exact (tendsto_const_nhds.add (tendsto_const_nhds.mul (hint_tend s hs))).min
      (tendsto_const_nhds.add (tendsto_const_nhds.mul ht0))
  exact tendsto_nhds_unique hlhs hrhs

/-- Existence, uniqueness, bounds, and Bellman optimality of `infiniteDiscountedThreshold` in
`[0, b_n * cf / (lam_n * ca)]`. -/
theorem exists_unique_infiniteDiscountedThreshold (hq : 0 ≤ q) (hq1 : q < 1) (hcf : 0 ≤ cf)
    (hca : 0 < ca) (hb : 0 ≤ b_n) (hlam : 0 < lam_n) (hμ : μ (Iio 0) = 0) :
    let τ := infiniteDiscountedThreshold q cf ca b_n lam_n μ
    let g := fun s : ℝ ↦
      lam_n * ca * s + q * ∫ ξ, infiniteDiscountedCacheValue q cf ca b_n lam_n μ (s + ξ) true ∂μ
    let C := b_n * cf + q * ∫ ξ, infiniteDiscountedCacheValue q cf ca b_n lam_n μ ξ true ∂μ
    0 ≤ τ ∧ τ ≤ b_n * cf / (lam_n * ca) ∧ g τ = C ∧
      (∀ τ' ≥ 0, g τ' = C → τ' = τ) ∧ ∀ s ≥ 0, (s > τ → C < g s) ∧ (s ≤ τ → g s ≤ C) :=
  bellman_threshold_props_of_regular hq hcf hca hb hlam hμ
    (continuousOn_infiniteDiscountedCacheValue true hq hq1 hcf hca.le hb hlam.le hμ)
    (monotoneOn_infiniteDiscountedCacheValue true hq hq1 hcf hca.le hb hlam.le hμ)
    (fun _ hx ↦ infiniteDiscountedCacheValue_bounds true hq hq1 hcf hca.le hb hlam.le hμ hx)

end DiscountedRegularity

end Papers.arxiv_2402_17111
