module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shahram Ghandeharizadeh, Sandy Irani, Jenny
   Lam, Jason Yap, "CAMP: A Cost Adaptive Multi-Queue Eviction Policy for Key-Value Stores",
   arXiv:2411.01246, https://arxiv.org/abs/2411.01246, DOI:
   https://doi.org/10.1145/2663165.2663317. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_01246.GDS
public import Papers.arxiv_2411_01246.Rounding

import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Pairwise
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# CAMP: Multi-Queue LRU Data Structure, Bisimulation with GDS, and Proposition 3

This module formalizes the Cost Adaptive Multi-queue eviction Policy (CAMP) from
`main.tex` (Section 2, lines 291–564, and Section 3.1,
lines 793–795, `arXiv:2411.01246`).

CAMP groups cached key-value pairs into per-bucket LRU queues indexed by their Matias–Sahinalp–
Vitter rounded cost-to-size ratio `campRound p (ratio q)` and selects eviction victims by
minimizing priority `(H, lastUsed)` solely across the heads of the non-empty queues.

## Main definitions

* `Papers.arxiv_2411_01246.CampState`: active bucket set (CAMP's heap nodes), per-bucket LRU
  queues, global inflation level `L`, priority map `H`, timestamps, and logical clock.
* `Papers.arxiv_2411_01246.CampInv`: data-structure invariant including the Section 2 key
  observation that every LRU queue is automatically sorted in non-decreasing priority order.
* `Papers.arxiv_2411_01246.roundedCost`: rounded item cost
  `(campRound p (ratio q) / scale) * size q`.
* `Papers.arxiv_2411_01246.campStep`, `campRun`, `campStates`, `campCost`: multi-queue CAMP
  transition, execution, observable cache trajectory, and total miss cost.

## Main results

* `Papers.arxiv_2411_01246.camp_queue_head_min_prio`: the head of every non-empty LRU queue
  achieves the minimum priority in its queue (`main.tex:319-331`).
* `Papers.arxiv_2411_01246.camp_hit_nonHead_preserves_heads`: a cache hit on a non-head item
  leaves `activeBuckets` and every queue head (and its priority) unchanged (`main.tex:547-550`).
* `Papers.arxiv_2411_01246.camp_activeBuckets_card_le_cache` and
  `camp_activeBuckets_card_le_prop2`: CAMP's heap size is at most `cache.card` and at most
  `(⌈log₂(U + 1)⌉ - p + 1) * 2 ^ p` (`main.tex:429-438, 541-544`).
* `Papers.arxiv_2411_01246.campRun_inv_and_simulates_gds`: lockstep simulation showing that
  multi-queue CAMP preserves `CampInv` and agrees identically with standard GDS with LRU
  tie-breaking on the rounded instance `σ̄` (`CAMP(σ̄) = GDS(σ̄)`, `main.tex:474-476`).
* `Papers.arxiv_2411_01246.camp_competitive_general`, `camp_competitive_opt`, and
  `camp_competitive`: **Proposition 3** (`main.tex:451-484`) — CAMP with precision `p ≥ 1` has
  competitive ratio `(1 + 2^(-p+1)) * k`.
-/

public section

namespace Papers.arxiv_2411_01246

universe u

section CampDefs

variable {α : Type u}

/-- State of CAMP's multi-queue LRU data structure (`main.tex:312-391`). -/
@[ext]
structure CampState (α : Type u) where
  /-- Set of rounded cost-to-size ratio buckets with non-empty LRU queues (CAMP's heap nodes). -/
  activeBuckets : Finset ℕ
  /-- LRU queue for each rounded cost-to-size ratio `r`, ordered from front (LRU / smallest `H`)
  to back (MRU / largest `H`). -/
  queues : ℕ → List α
  /-- Global non-decreasing GDS offset `L`. -/
  level : ℝ
  /-- Priority `H(q)` of each key-value pair. -/
  prio : α → ℝ
  /-- Last-request timestamp of each key-value pair. -/
  lastUsed : α → ℕ
  /-- Number of requests processed so far. -/
  clock : ℕ

/-- Initial empty CAMP state. -/
@[expose]
def CampState.init (α : Type u) : CampState α where
  activeBuckets := ∅
  queues := fun _ ↦ []
  level := 0
  prio := fun _ ↦ 0
  lastUsed := fun _ ↦ 0
  clock := 0

/-- Rounded cost of item `q` induced by keeping `size q` fixed and rounding its scaled integer
cost-to-size ratio `ratio q` to binary precision `p` (`main.tex:466-482, 504-507`). -/
@[expose]
noncomputable def roundedCost (p : ℕ) (ratio : α → ℕ) (scale : ℝ) (size : α → ℝ) (q : α) : ℝ :=
  ((campRound p (ratio q) : ℝ) / scale) * size q

theorem roundedCost_nonneg {p : ℕ} {ratio : α → ℕ} {scale : ℝ} {size : α → ℝ}
    (hscale : 0 < scale) (hsize : ∀ q, 0 ≤ size q) (q : α) :
    0 ≤ roundedCost p ratio scale size q := by
  unfold roundedCost
  exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (le_of_lt hscale)) (hsize q)

theorem roundedCost_div_size {p : ℕ} {ratio : α → ℕ} {scale : ℝ} {size : α → ℝ}
    {q : α} (hsize : size q ≠ 0) :
    roundedCost p ratio scale size q / size q = (campRound p (ratio q) : ℝ) / scale := by
  unfold roundedCost
  exact mul_div_cancel_right₀ _ hsize

/-- Pointwise cost approximation between original costs `cost q = (ratio q / scale) * size q` and
rounded costs `roundedCost p ratio scale size q` (`main.tex:456-473`). -/
theorem roundedCost_approx {p : ℕ} {ratio : α → ℕ} {scale : ℝ} {size cost : α → ℝ}
    (hp : 1 ≤ p) (hscale : 0 < scale) (hsize : ∀ q, 0 ≤ size q)
    (hcost_eq : ∀ q, cost q = ((ratio q : ℝ) / scale) * size q) (q : α) :
    roundedCost p ratio scale size q ≤ cost q ∧
      cost q ≤ (1 + (2 : ℝ) ^ (-(p : ℤ) + 1)) * roundedCost p ratio scale size q := by
  obtain ⟨hlo, hhi⟩ := campRound_approx hp (ratio q)
  rw [hcost_eq q]
  unfold roundedCost
  have hfactor : 0 ≤ size q / scale := div_nonneg (hsize q) (le_of_lt hscale)
  have h1 : ((campRound p (ratio q) : ℝ) / scale) * size q =
      (campRound p (ratio q) : ℝ) * (size q / scale) := by ring
  have h2 : ((ratio q : ℝ) / scale) * size q = (ratio q : ℝ) * (size q / scale) := by ring
  rw [h1, h2]
  refine ⟨mul_le_mul_of_nonneg_right hlo hfactor, ?_⟩
  calc
    (ratio q : ℝ) * (size q / scale)
      ≤ ((1 + (2 : ℝ) ^ (-(p : ℤ) + 1)) * (campRound p (ratio q) : ℝ)) * (size q / scale) :=
        mul_le_mul_of_nonneg_right hhi hfactor
    _ = (1 + (2 : ℝ) ^ (-(p : ℤ) + 1)) * ((campRound p (ratio q) : ℝ) * (size q / scale)) := by
        ring

/-- Lexicographic priority key `(H(head), lastUsed(head))` of a bucket's head item (the key stored
for that queue in CAMP's min-heap). -/
def bucketHeadKey (s : CampState α) (r : ℕ) : ℝ ×ₗ ℕ :=
  match s.queues r with
  | a :: _ => toLex (s.prio a, s.lastUsed a)
  | [] => toLex (0, 0)

/-- Choose the active bucket whose head item minimizes `(H, lastUsed)` across all active buckets
(modeling CAMP's min-heap over queue heads). -/
noncomputable def chooseMinBucket (s : CampState α) (hact : s.activeBuckets.Nonempty) : ℕ :=
  (s.activeBuckets.exists_min_image (bucketHeadKey s) hact).choose

theorem chooseMinBucket_mem (s : CampState α) (hact : s.activeBuckets.Nonempty) :
    chooseMinBucket s hact ∈ s.activeBuckets :=
  (s.activeBuckets.exists_min_image (bucketHeadKey s) hact).choose_spec.1

theorem chooseMinBucket_le (s : CampState α) (hact : s.activeBuckets.Nonempty)
    {r : ℕ} (hr : r ∈ s.activeBuckets) :
    bucketHeadKey s (chooseMinBucket s hact) ≤ bucketHeadKey s r :=
  (s.activeBuckets.exists_min_image (bucketHeadKey s) hact).choose_spec.2 r hr

end CampDefs

section CampAlgorithm

variable {α : Type u} [DecidableEq α]

/-- Resident key-value pairs stored across all active LRU queues of a `CampState`. -/
@[expose]
def CampState.cache (s : CampState α) : Finset α :=
  s.activeBuckets.biUnion fun r ↦ (s.queues r).toFinset

/-- Projection from a multi-queue `CampState` to the corresponding flat `GdsState`. -/
@[expose]
def CampState.toGdsState (s : CampState α) : GdsState α where
  cache := s.cache
  level := s.level
  prio := s.prio
  lastUsed := s.lastUsed
  clock := s.clock

@[simp]
theorem CampState.cache_init : (CampState.init α).cache = ∅ := by
  simp only [CampState.cache, CampState.init, Finset.biUnion_empty]

@[simp]
theorem CampState.toGdsState_init : (CampState.init α).toGdsState = GdsState.init α := by
  apply GdsState.ext
  · exact CampState.cache_init
  · rfl
  · rfl
  · rfl
  · rfl

/-- Full representation invariant for CAMP's multi-queue LRU data structure (`main.tex:312-391`).
Includes the key Section 2 property (`queue_prio_sorted`) that every LRU queue is automatically
ordered in non-decreasing priority order. -/
structure CampInv (p : ℕ) (ratio : α → ℕ) (scale : ℝ) (size : α → ℝ) (C : ℝ)
    (s : CampState α) : Prop where
  /-- Active buckets are precisely those with non-empty queues. -/
  active_iff_nonempty : ∀ r, r ∈ s.activeBuckets ↔ s.queues r ≠ []
  /-- Each LRU queue contains no duplicate items. -/
  queue_nodup : ∀ r, (s.queues r).Nodup
  /-- Every item in queue `r` has rounded cost-to-size ratio `r`. -/
  queue_bucket : ∀ r, ∀ q ∈ s.queues r, campRound p (ratio q) = r
  /-- Every LRU queue is strictly ordered from least recently used (head) to most recently used
  (tail). -/
  queue_lru_sorted : ∀ r, (s.queues r).Pairwise (fun a b ↦ s.lastUsed a < s.lastUsed b)
  /-- Key Section 2 observation (`main.tex:319-331`): every LRU queue is automatically ordered in
  non-decreasing priority order (`H`). -/
  queue_prio_sorted : ∀ r, (s.queues r).Pairwise (fun a b ↦ s.prio a ≤ s.prio b)
  /-- The projected state satisfies `GdsInv` with respect to the rounded costs. -/
  gds_inv : GdsInv size (roundedCost p ratio scale size) C s.toGdsState

/-- The initial empty CAMP state satisfies `CampInv` whenever `0 ≤ C`. -/
theorem campInv_init {p : ℕ} {ratio : α → ℕ} {scale : ℝ} {size : α → ℝ} {C : ℝ} (hC : 0 ≤ C) :
    CampInv p ratio scale size C (CampState.init α) where
  active_iff_nonempty r := by
    simp only [CampState.init, Finset.notMem_empty, ne_eq, not_true_eq_false]
  queue_nodup _ := List.nodup_nil
  queue_bucket _ _ h := by cases h
  queue_lru_sorted _ := List.Pairwise.nil
  queue_prio_sorted _ := List.Pairwise.nil
  gds_inv := by
    rw [CampState.toGdsState_init]
    exact gdsInv_init hC

/-- Membership in `s.cache` under `CampInv` is equivalent to membership in the item's own rounded
cost-to-size bucket queue. -/
theorem CampInv.mem_cache_iff {p : ℕ} {ratio : α → ℕ} {scale : ℝ} {size : α → ℝ} {C : ℝ}
    {s : CampState α} (hs : CampInv p ratio scale size C s) (q : α) :
    q ∈ s.cache ↔ q ∈ s.queues (campRound p (ratio q)) := by
  simp only [CampState.cache, Finset.mem_biUnion, List.mem_toFinset]
  constructor
  · rintro ⟨r, _, hqr⟩
    rw [hs.queue_bucket r q hqr]
    exact hqr
  · intro hq
    refine ⟨campRound p (ratio q), ?_, hq⟩
    rw [hs.active_iff_nonempty]
    intro hempty
    rw [hempty] at hq
    cases hq

/-- **Key Section 2 observation** (`main.tex:330-331`): the head of every non-empty LRU queue
has the smallest priority `H` (and smallest timestamp) among all items in that queue. -/
theorem camp_queue_head_min_prio {p : ℕ} {ratio : α → ℕ} {scale : ℝ} {size : α → ℝ} {C : ℝ}
    {s : CampState α} (hs : CampInv p ratio scale size C s) {r : ℕ} {a : α} {tl : List α}
    (hq : s.queues r = a :: tl) :
    ∀ x ∈ s.queues r, s.prio a ≤ s.prio x ∧ s.lastUsed a ≤ s.lastUsed x := by
  have hp := hs.queue_prio_sorted r
  have hl := hs.queue_lru_sorted r
  rw [hq, List.pairwise_cons] at hp hl
  intro x hx
  rw [hq, List.mem_cons] at hx
  rcases hx with rfl | htl
  · exact ⟨le_refl _, le_refl _⟩
  · exact ⟨hp.1 x htl, le_of_lt (hl.1 x htl)⟩

/-- Nonempty `activeBuckets` is equivalent to nonempty `cache` under `CampInv`. -/
theorem CampInv.activeBuckets_nonempty_iff {p : ℕ} {ratio : α → ℕ} {scale : ℝ} {size : α → ℝ}
    {C : ℝ} {s : CampState α} (hs : CampInv p ratio scale size C s) :
    s.activeBuckets.Nonempty ↔ s.cache.Nonempty := by
  constructor
  · rintro ⟨r, hr⟩
    have hne : s.queues r ≠ [] := (hs.active_iff_nonempty r).1 hr
    cases hq : s.queues r with
    | nil => exact absurd hq hne
    | cons a tl =>
      refine ⟨a, ?_⟩
      rw [hs.mem_cache_iff, hs.queue_bucket r a (by rw [hq]; exact List.mem_cons_self)]
      rw [hq]
      exact List.mem_cons_self
  · rintro ⟨q, hq⟩
    rw [hs.mem_cache_iff] at hq
    refine ⟨campRound p (ratio q), (hs.active_iff_nonempty _).2 ?_⟩
    intro hempty
    rw [hempty] at hq
    cases hq

/-- Under `CampInv`, the head of `chooseMinBucket s hact` is **identically equal** to the global
LRU-tie-broken minimum-`H` item selected by `lruMinSelector` over `s.cache` (`main.tex:315-331`). -/
theorem camp_min_head_eq_lruMinSelector {p : ℕ} {ratio : α → ℕ} {scale : ℝ} {size : α → ℝ}
    {C : ℝ} {s : CampState α} (hs : CampInv p ratio scale size C s)
    (hact : s.activeBuckets.Nonempty) {a : α} {tl : List α}
    (hq : s.queues (chooseMinBucket s hact) = a :: tl) :
    (lruMinSelector α).choose s.cache (hs.activeBuckets_nonempty_iff.1 hact) s.prio s.lastUsed =
      a := by
  have ha_mem : a ∈ s.cache := by
    rw [hs.mem_cache_iff, hs.queue_bucket _ a (by rw [hq]; exact List.mem_cons_self)]
    rw [hq]
    exact List.mem_cons_self
  apply lruMinSelector_eq_of_isMin _ hs.gds_inv.lastUsed_injOn ha_mem
  intro x hx
  set rx := campRound p (ratio x)
  have hxq : x ∈ s.queues rx := (hs.mem_cache_iff x).1 hx
  have hrx_act : rx ∈ s.activeBuckets := (hs.active_iff_nonempty rx).2 fun hempty ↦ by
    rw [hempty] at hxq
    cases hxq
  cases hqx : s.queues rx with
  | nil =>
    rw [hqx] at hxq
    cases hxq
  | cons b rest =>
    have hmin_b : bucketHeadKey s (chooseMinBucket s hact) ≤ bucketHeadKey s rx :=
      chooseMinBucket_le s hact hrx_act
    simp only [bucketHeadKey, hq, hqx] at hmin_b
    have hb_le_x : toLex (s.prio b, s.lastUsed b) ≤ toLex (s.prio x, s.lastUsed x) := by
      have hpair := camp_queue_head_min_prio hs hqx x hxq
      rw [Prod.Lex.le_iff]
      rcases lt_or_eq_of_le hpair.1 with hlt | heq
      · exact Or.inl hlt
      · exact Or.inr ⟨heq, hpair.2⟩
    exact le_trans hmin_b hb_le_x

/-- Pop the head item from bucket `r`, setting `level` to the evicted item's priority and removing
`r` from `activeBuckets` if its queue becomes empty. -/
def campPopBucketHead (s : CampState α) (r : ℕ) : CampState α :=
  match s.queues r with
  | [] => s
  | a :: tl =>
    { activeBuckets := if tl = [] then s.activeBuckets.erase r else s.activeBuckets
      queues := Function.update s.queues r tl
      level := s.prio a
      prio := s.prio
      lastUsed := s.lastUsed
      clock := s.clock }

/-- Popping the head of `chooseMinBucket` preserves `CampInv`, erases `a` from `s.cache`, and
updates `s.level` to `s.prio a`. -/
private theorem campPopBucketHead_spec {p : ℕ} {ratio : α → ℕ} {scale : ℝ} {size : α → ℝ}
    {C : ℝ} (hsize_pos : ∀ q, 0 < size q) {s : CampState α}
    (hs : CampInv p ratio scale size C s) (hact : s.activeBuckets.Nonempty)
    {a : α} {tl : List α} (hq : s.queues (chooseMinBucket s hact) = a :: tl) :
    let r := chooseMinBucket s hact
    let s' := campPopBucketHead s r
    s'.cache = s.cache.erase a ∧ s'.level = s.prio a ∧ s'.prio = s.prio ∧
      s'.lastUsed = s.lastUsed ∧ s'.clock = s.clock ∧
      CampInv p ratio scale size C s' := by
  set r := chooseMinBucket s hact
  have hr_act : r ∈ s.activeBuckets := chooseMinBucket_mem s hact
  have hcache_ne : s.cache.Nonempty := hs.activeBuckets_nonempty_iff.1 hact
  have ha_eq : (lruMinSelector α).choose s.cache hcache_ne s.prio s.lastUsed = a :=
    camp_min_head_eq_lruMinSelector hs hact hq
  have ha_mem : a ∈ s.cache :=
    ha_eq ▸ (lruMinSelector α).choose_mem s.cache hcache_ne s.prio s.lastUsed
  have ha_min : ∀ x ∈ s.cache, s.prio a ≤ s.prio x := by
    intro x hx
    rw [← ha_eq]
    exact (lruMinSelector α).choose_min s.cache hcache_ne s.prio s.lastUsed x hx
  have ha_nodup : a ∉ tl := by
    have hnd := hs.queue_nodup r
    rw [hq, List.nodup_cons] at hnd
    exact hnd.1
  have ha_bucket : campRound p (ratio a) = r :=
    hs.queue_bucket r a (by rw [hq]; exact List.mem_cons_self)
  set s' := campPopBucketHead s r
  have hs'_eq : s' =
      { activeBuckets := if tl = [] then s.activeBuckets.erase r else s.activeBuckets
        queues := Function.update s.queues r tl
        level := s.prio a
        prio := s.prio
        lastUsed := s.lastUsed
        clock := s.clock } := by
    simp only [s', campPopBucketHead, hq]
  have hact' : ∀ b, b ∈ s'.activeBuckets ↔ s'.queues b ≠ [] := by
    intro b
    rw [hs'_eq]
    dsimp only
    by_cases hbr : b = r
    · rw [hbr, Function.update_self]
      by_cases htl : tl = []
      · simp only [htl, ↓reduceIte, Finset.notMem_erase, ne_eq, not_true_eq_false]
      · simp only [htl, ↓reduceIte, hr_act, ne_eq, not_false_eq_true]
    · simp only [Function.update_of_ne hbr]
      by_cases htl : tl = []
      · simp only [htl, ↓reduceIte, Finset.mem_erase, hbr, ne_eq, not_false_eq_true, true_and,
          hs.active_iff_nonempty b]
      · simp only [htl, ↓reduceIte, hs.active_iff_nonempty b]
  have hnodup' : ∀ b, (s'.queues b).Nodup := by
    intro b
    rw [hs'_eq]
    dsimp only
    by_cases hbr : b = r
    · rw [hbr, Function.update_self]
      have hnd := hs.queue_nodup r
      rw [hq, List.nodup_cons] at hnd
      exact hnd.2
    · simp only [Function.update_of_ne hbr, hs.queue_nodup b]
  have hbucket' : ∀ b, ∀ q ∈ s'.queues b, campRound p (ratio q) = b := by
    intro b q hqb
    rw [hs'_eq] at hqb
    dsimp only at hqb
    by_cases hbr : b = r
    · rw [hbr] at hqb ⊢
      simp only [Function.update_self] at hqb
      exact hs.queue_bucket r q (by rw [hq]; exact List.mem_cons_of_mem a hqb)
    · simp only [Function.update_of_ne hbr] at hqb
      exact hs.queue_bucket b q hqb
  have hlru' : ∀ b, (s'.queues b).Pairwise (fun x y ↦ s'.lastUsed x < s'.lastUsed y) := by
    intro b
    rw [hs'_eq]
    dsimp only
    by_cases hbr : b = r
    · rw [hbr, Function.update_self]
      have hl := hs.queue_lru_sorted r
      rw [hq, List.pairwise_cons] at hl
      exact hl.2
    · simp only [Function.update_of_ne hbr, hs.queue_lru_sorted b]
  have hprio' : ∀ b, (s'.queues b).Pairwise (fun x y ↦ s'.prio x ≤ s'.prio y) := by
    intro b
    rw [hs'_eq]
    dsimp only
    by_cases hbr : b = r
    · rw [hbr, Function.update_self]
      have hp := hs.queue_prio_sorted r
      rw [hq, List.pairwise_cons] at hp
      exact hp.2
    · simp only [Function.update_of_ne hbr, hs.queue_prio_sorted b]
  have hcache_eq : s'.cache = s.cache.erase a := by
    ext x
    simp only [Finset.mem_erase, CampState.cache, Finset.mem_biUnion, List.mem_toFinset]
    constructor
    · rintro ⟨b, _, hxb⟩
      have hbr_x : campRound p (ratio x) = b := hbucket' b x hxb
      rw [hs'_eq] at hxb
      dsimp only at hxb
      by_cases hbr : b = r
      · rw [hbr] at hxb
        simp only [Function.update_self] at hxb
        have hxa : x ≠ a := fun h ↦ ha_nodup (h ▸ hxb)
        exact ⟨hxa, r, hr_act, by rw [hq]; exact List.mem_cons_of_mem a hxb⟩
      · simp only [Function.update_of_ne hbr] at hxb
        have hxa : x ≠ a := fun h ↦ hbr (hbr_x.symm.trans (h ▸ ha_bucket))
        have hb_old : b ∈ s.activeBuckets := (hs.active_iff_nonempty b).2 fun hempty ↦ by
          rw [hempty] at hxb
          cases hxb
        exact ⟨hxa, b, hb_old, hxb⟩
    · rintro ⟨hxa, b, _, hxb⟩
      by_cases hbr : b = r
      · rw [hbr] at hxb
        rw [hq, List.mem_cons] at hxb
        rcases hxb with rfl | hxtl
        · exact absurd rfl hxa
        · have hxr' : x ∈ s'.queues r := by
            rw [hs'_eq]
            simp only [Function.update_self, hxtl]
          exact ⟨r, (hact' r).2 (by intro he; rw [he] at hxr'; cases hxr'), hxr'⟩
      · have hxb' : x ∈ s'.queues b := by
          rw [hs'_eq]
          simp only [Function.update_of_ne hbr, hxb]
        exact ⟨b, (hact' b).2 (by intro he; rw [he] at hxb'; cases hxb'), hxb'⟩
  have hL_ge : s.level ≤ s.prio a := (hs.gds_inv.prio_bounds a ha_mem).1
  have hcap' : usedSize size s'.cache ≤ C := by
    rw [hcache_eq]
    exact le_trans (usedSize_mono (fun q ↦ le_of_lt (hsize_pos q)) (Finset.erase_subset a s.cache))
      hs.gds_inv.cache_valid
  have hgds' : GdsInv size (roundedCost p ratio scale size) C s'.toGdsState := by
    refine ⟨?_, hcap', ?_, ?_, ?_⟩
    · change 0 ≤ s'.level
      rw [hs'_eq]
      exact le_trans hs.gds_inv.level_nonneg hL_ge
    · intro q hq'
      have hq_cache : q ∈ s'.cache := hq'
      have hq_old : q ∈ s.cache := Finset.mem_of_mem_erase (hcache_eq ▸ hq_cache)
      change s'.level ≤ s'.prio q ∧
        s'.prio q ≤ s'.level + roundedCost p ratio scale size q / size q
      rw [hs'_eq]
      dsimp only
      refine ⟨ha_min q hq_old, ?_⟩
      have hq_hi : s.prio q ≤ s.level + roundedCost p ratio scale size q / size q :=
        (hs.gds_inv.prio_bounds q hq_old).2
      linarith
    · intro q hq'
      have hq_cache : q ∈ s'.cache := hq'
      have hq_old : q ∈ s.cache := Finset.mem_of_mem_erase (hcache_eq ▸ hq_cache)
      change s'.lastUsed q < s'.clock
      rw [hs'_eq]
      exact hs.gds_inv.lastUsed_lt_clock q hq_old
    · change Set.InjOn s'.lastUsed (s'.cache : Set α)
      rw [hcache_eq, hs'_eq]
      exact hs.gds_inv.lastUsed_injOn.mono (Finset.coe_subset.2 (Finset.erase_subset a s.cache))
  refine ⟨hcache_eq, ?_, ?_, ?_, ?_, ⟨hact', hnodup', hbucket', hlru', hprio', hgds'⟩⟩
  · change s'.level = s.prio a; rw [hs'_eq]
  · change s'.prio = s.prio; rw [hs'_eq]
  · change s'.lastUsed = s.lastUsed; rw [hs'_eq]
  · change s'.clock = s.clock; rw [hs'_eq]

/-- Fuel-bounded multi-queue CAMP eviction loop: while there is not enough space for `p` and
`activeBuckets` is nonempty, pop the head of `chooseMinBucket`. Called with `fuel = s.cache.card`,
which always suffices under `CampInv` because each pop strictly reduces `s.cache.card` by 1. -/
noncomputable def campEvictLoopAux (size : α → ℝ) (C : ℝ) :
    ℕ → CampState α → α → CampState α
  | 0, s, _ => s
  | fuel + 1, s, p =>
    let _ : Decidable (usedSize size s.cache + size p ≤ C) := Classical.propDecidable _
    if usedSize size s.cache + size p ≤ C then
      s
    else if hact : s.activeBuckets.Nonempty then
      campEvictLoopAux size C fuel (campPopBucketHead s (chooseMinBucket s hact)) p
    else
      s

/-- Multi-queue CAMP eviction loop using `fuel = s.cache.card`. -/
noncomputable def campEvictLoop (size : α → ℝ) (C : ℝ) (s : CampState α) (p : α) : CampState α :=
  campEvictLoopAux size C s.cache.card s p

/-- Multi-queue CAMP eviction preserves `CampInv`, frees enough space for `p`, and produces the
exact same `(cache, level)` pair as `gdsEvictLoop` with `lruMinSelector` (`main.tex:312-331`). -/
private theorem campEvictLoopAux_spec {p_prec : ℕ} {ratio : α → ℕ} {scale : ℝ} {size : α → ℝ}
    {C : ℝ} (hsize_pos : ∀ q, 0 < size q) (hp_fit : ∀ q, size q ≤ C)
    (fuel : ℕ) {s : CampState α} (hs : CampInv p_prec ratio scale size C s)
    (hfuel : s.cache.card ≤ fuel) (p : α) :
    let s₁ := campEvictLoopAux size C fuel s p
    let gres := gdsEvictLoop size C (lruMinSelector α) s.cache s.level s.prio s.lastUsed p
    CampInv p_prec ratio scale size C s₁ ∧
      s₁.cache = gres.1 ∧ s₁.level = gres.2 ∧
      s₁.prio = s.prio ∧ s₁.lastUsed = s.lastUsed ∧ s₁.clock = s.clock ∧
      usedSize size s₁.cache + size p ≤ C ∧ s₁.cache ⊆ s.cache := by
  induction fuel generalizing s with
  | zero =>
    have hcard0 : s.cache.card = 0 := Nat.eq_zero_of_le_zero hfuel
    have hempty : s.cache = ∅ := Finset.card_eq_zero.1 hcard0
    have hroom : usedSize size s.cache + size p ≤ C := by
      rw [hempty, usedSize_empty, zero_add]
      exact hp_fit p
    dsimp only
    rw [campEvictLoopAux, gdsEvictLoop_of_le hroom]
    exact ⟨hs, rfl, rfl, rfl, rfl, rfl, hroom, Finset.Subset.refl _⟩
  | succ fuel ih =>
    by_cases hroom : usedSize size s.cache + size p ≤ C
    · dsimp only
      have hc : campEvictLoopAux size C (fuel + 1) s p = s := by
        simp only [campEvictLoopAux, hroom, ↓reduceIte]
      rw [hc, gdsEvictLoop_of_le hroom]
      exact ⟨hs, rfl, rfl, rfl, rfl, rfl, hroom, Finset.Subset.refl _⟩
    · have hgt : C < usedSize size s.cache + size p := lt_of_not_ge hroom
      have hcache_ne : s.cache.Nonempty := by
        by_contra he
        rw [Finset.not_nonempty_iff_eq_empty] at he
        rw [he, usedSize_empty, zero_add] at hgt
        linarith [hp_fit p]
      have hact : s.activeBuckets.Nonempty := hs.activeBuckets_nonempty_iff.2 hcache_ne
      set r := chooseMinBucket s hact
      have hr_ne : s.queues r ≠ [] := (hs.active_iff_nonempty r).1 (chooseMinBucket_mem s hact)
      cases hq : s.queues r with
      | nil => exact absurd hq hr_ne
      | cons a tl =>
        have ha_eq := camp_min_head_eq_lruMinSelector hs hact hq
        obtain ⟨hcache', hlevel', hprio', hlu', hclock', hs'⟩ :=
          campPopBucketHead_spec hsize_pos hs hact hq
        set s' := campPopBucketHead s r
        have ha_mem : a ∈ s.cache :=
          ha_eq ▸ (lruMinSelector α).choose_mem s.cache hcache_ne s.prio s.lastUsed
        have hfuel' : s'.cache.card ≤ fuel := by
          rw [hcache']
          have hlt := Finset.card_erase_lt_of_mem ha_mem
          omega
        have hrec := ih hs' hfuel'
        have hunfold_camp :
            campEvictLoopAux size C (fuel + 1) s p = campEvictLoopAux size C fuel s' p := by
          simp only [campEvictLoopAux, hroom, ↓reduceIte, hact, ↓reduceDIte, s', r]
        have hunfold_gds :
            gdsEvictLoop size C (lruMinSelector α) s.cache s.level s.prio s.lastUsed p =
              gdsEvictLoop size C (lruMinSelector α) s'.cache s'.level s'.prio s'.lastUsed p := by
          rw [gdsEvictLoop_of_gt hgt hcache_ne, ha_eq, hcache', hlevel', hprio', hlu']
        dsimp only at hrec ⊢
        rw [hunfold_camp, hunfold_gds]
        refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1.trans hprio',
          hrec.2.2.2.2.1.trans hlu', hrec.2.2.2.2.2.1.trans hclock',
          hrec.2.2.2.2.2.2.1, ?_⟩
        exact hrec.2.2.2.2.2.2.2.trans (hcache' ▸ Finset.erase_subset a s.cache)

/-- Single-request transition of multi-queue CAMP (`main.tex:312-391`, with standard GDS `L`
update):
* On a cache hit (`p ∈ s.cache`), move `p` to the tail of its LRU queue `queues r`, update its
  priority to `L + r / scale`, and advance its recency timestamp.
* On a cache miss (`p ∉ s.cache`), evict minimum-priority queue heads via `campEvictLoop` until
  `p` fits, then append `p` to the tail of `queues r`, mark `r` active, update its priority to
  `L' + r / scale`, and advance its recency timestamp. -/
noncomputable def campStep (p_prec : ℕ) (ratio : α → ℕ) (scale : ℝ) (size : α → ℝ) (C : ℝ)
    (s : CampState α) (p : α) : CampState α :=
  let r := campRound p_prec (ratio p)
  if p ∈ s.cache then
    { activeBuckets := s.activeBuckets
      queues := Function.update s.queues r ((s.queues r).erase p ++ [p])
      level := s.level
      prio := Function.update s.prio p (s.level + (r : ℝ) / scale)
      lastUsed := Function.update s.lastUsed p s.clock
      clock := s.clock + 1 }
  else
    let s₁ := campEvictLoop size C s p
    { activeBuckets := insert r s₁.activeBuckets
      queues := Function.update s₁.queues r (s₁.queues r ++ [p])
      level := s₁.level
      prio := Function.update s₁.prio p (s₁.level + (r : ℝ) / scale)
      lastUsed := Function.update s₁.lastUsed p s₁.clock
      clock := s₁.clock + 1 }

/-- Run multi-queue CAMP across a sequence of requests starting from state `s`. -/
noncomputable def campRun (p_prec : ℕ) (ratio : α → ℕ) (scale : ℝ) (size : α → ℝ) (C : ℝ)
    (s : CampState α) : List α → CampState α
  | [] => s
  | p :: ps => campRun p_prec ratio scale size C (campStep p_prec ratio scale size C s p) ps

/-- Observable cache trajectory emitted by multi-queue CAMP starting from state `s`. -/
noncomputable def campStates (p_prec : ℕ) (ratio : α → ℕ) (scale : ℝ) (size : α → ℝ) (C : ℝ)
    (s : CampState α) : List α → List (Finset α)
  | [] => []
  | p :: ps =>
    let s' := campStep p_prec ratio scale size C s p
    s'.cache :: campStates p_prec ratio scale size C s' ps

/-- Total miss cost incurred by CAMP (evaluated using `evalCost`, typically the true item costs)
on request sequence `reqs`. -/
noncomputable def campCost (p_prec : ℕ) (ratio : α → ℕ) (scale : ℝ) (size evalCost : α → ℝ)
    (C : ℝ) (s : CampState α) (reqs : List α) : ℝ :=
  scheduleCost evalCost s.cache reqs (campStates p_prec ratio scale size C s reqs)

@[simp]
theorem campRun_nil (p_prec : ℕ) (ratio : α → ℕ) (scale : ℝ) (size : α → ℝ) (C : ℝ)
    (s : CampState α) : campRun p_prec ratio scale size C s [] = s := by
  rw [campRun]

@[simp]
theorem campRun_cons (p_prec : ℕ) (ratio : α → ℕ) (scale : ℝ) (size : α → ℝ) (C : ℝ)
    (s : CampState α) (p : α) (ps : List α) :
    campRun p_prec ratio scale size C s (p :: ps) =
      campRun p_prec ratio scale size C (campStep p_prec ratio scale size C s p) ps := by
  rw [campRun]

@[simp]
theorem campStates_nil (p_prec : ℕ) (ratio : α → ℕ) (scale : ℝ) (size : α → ℝ) (C : ℝ)
    (s : CampState α) : campStates p_prec ratio scale size C s [] = [] := by
  rw [campStates]

@[simp]
theorem campStates_cons (p_prec : ℕ) (ratio : α → ℕ) (scale : ℝ) (size : α → ℝ) (C : ℝ)
    (s : CampState α) (p : α) (ps : List α) :
    campStates p_prec ratio scale size C s (p :: ps) =
      (campStep p_prec ratio scale size C s p).cache ::
        campStates p_prec ratio scale size C (campStep p_prec ratio scale size C s p) ps := by
  rw [campStates]

@[simp]
theorem campCost_nil (p_prec : ℕ) (ratio : α → ℕ) (scale : ℝ) (size evalCost : α → ℝ) (C : ℝ)
    (s : CampState α) : campCost p_prec ratio scale size evalCost C s [] = 0 := by
  rw [campCost, campStates_nil, scheduleCost_nil]

@[simp]
theorem campCost_cons (p_prec : ℕ) (ratio : α → ℕ) (scale : ℝ) (size evalCost : α → ℝ) (C : ℝ)
    (s : CampState α) (p : α) (ps : List α) :
    campCost p_prec ratio scale size evalCost C s (p :: ps) =
      stepCost evalCost s.cache p +
        campCost p_prec ratio scale size evalCost C
          (campStep p_prec ratio scale size C s p) ps := by
  rw [campCost, campStates_cons, scheduleCost_cons, campCost]

theorem campRun_append (p_prec : ℕ) (ratio : α → ℕ) (scale : ℝ) (size : α → ℝ) (C : ℝ)
    (s : CampState α) (reqs₁ reqs₂ : List α) :
    campRun p_prec ratio scale size C s (reqs₁ ++ reqs₂) =
      campRun p_prec ratio scale size C (campRun p_prec ratio scale size C s reqs₁) reqs₂ := by
  induction reqs₁ generalizing s with
  | nil => rfl
  | cons p ps ih =>
    rw [List.cons_append, campRun_cons, campRun_cons]
    exact ih (campStep p_prec ratio scale size C s p)

/-! ### Single-step and multi-step bisimulation between CAMP and GDS on `σ̄` -/

/-- Helper: appending a newly-updated item `p` to a list `l` (with `p ∉ l`) whose elements all
satisfy `R (f x) v` preserves `Pairwise` for the updated function `Function.update f p v`. -/
private theorem pairwise_append_singleton_update {β : Type*} (R : β → β → Prop)
    {l : List α} {p : α} {f : α → β} {v : β}
    (hp_not : p ∉ l) (hl : l.Pairwise (fun a b ↦ R (f a) (f b)))
    (hrel : ∀ x ∈ l, R (f x) v) :
    (l ++ [p]).Pairwise (fun a b ↦ R (Function.update f p v a) (Function.update f p v b)) := by
  rw [List.pairwise_append]
  refine ⟨?_, List.pairwise_singleton _ _, ?_⟩
  · exact hl.imp_of_mem fun {a b} ha hb hab ↦ by
      have hap : a ≠ p := fun h ↦ hp_not (h ▸ ha)
      have hbp : b ≠ p := fun h ↦ hp_not (h ▸ hb)
      simp only [Function.update_of_ne hap, Function.update_of_ne hbp, hab]
  · intro a ha b hb
    rw [List.mem_singleton] at hb
    rw [hb]
    have hap : a ≠ p := fun h ↦ hp_not (h ▸ ha)
    simp only [Function.update_of_ne hap, Function.update_self]
    exact hrel a ha

/-- Single-step invariant preservation and exact lockstep simulation between multi-queue CAMP and
standard GDS with LRU tie-breaking on the rounded costs `roundedCost p_prec ratio scale size`. -/
theorem campStep_inv_and_simulates_gds {p_prec : ℕ} {ratio : α → ℕ} {scale : ℝ} {size : α → ℝ}
    {C : ℝ} (hscale : 0 < scale) (hsize_pos : ∀ q, 0 < size q) (hfit : ∀ q, size q ≤ C)
    {s : CampState α} (hs : CampInv p_prec ratio scale size C s) (p : α) :
    CampInv p_prec ratio scale size C (campStep p_prec ratio scale size C s p) ∧
      (campStep p_prec ratio scale size C s p).toGdsState =
        gdsStep size (roundedCost p_prec ratio scale size) C (lruMinSelector α)
          s.toGdsState p := by
  set r := campRound p_prec (ratio p)
  have hr_div : roundedCost p_prec ratio scale size p / size p = (r : ℝ) / scale :=
    roundedCost_div_size (ne_of_gt (hsize_pos p))
  have hrc_nonneg : 0 ≤ roundedCost p_prec ratio scale size p :=
    roundedCost_nonneg hscale (fun q ↦ le_of_lt (hsize_pos q)) p
  by_cases hp : p ∈ s.cache
  · -- Cache hit case
    set s' := campStep p_prec ratio scale size C s p
    have hs'_eq : s' =
        { activeBuckets := s.activeBuckets
          queues := Function.update s.queues r ((s.queues r).erase p ++ [p])
          level := s.level
          prio := Function.update s.prio p (s.level + (r : ℝ) / scale)
          lastUsed := Function.update s.lastUsed p s.clock
          clock := s.clock + 1 } := by
      simp only [s', campStep, hp, ↓reduceIte, r]
    have hpq : p ∈ s.queues r := (hs.mem_cache_iff p).1 hp
    have hr_act : r ∈ s.activeBuckets := (hs.active_iff_nonempty r).2 fun he ↦ by
      rw [he] at hpq
      cases hpq
    have hp_not_erase : p ∉ (s.queues r).erase p := fun h ↦
      ((hs.queue_nodup r).mem_erase_iff.1 h).1 rfl
    have hcache' : s'.cache = s.cache := by
      ext x
      simp only [CampState.cache, Finset.mem_biUnion, List.mem_toFinset, hs'_eq]
      constructor
      · rintro ⟨b, hb, hxb⟩
        by_cases hbr : b = r
        · rw [hbr] at hb hxb
          simp only [Function.update_self, List.mem_append, List.mem_singleton] at hxb
          rcases hxb with hx_er | rfl
          · exact ⟨r, hb, List.mem_of_mem_erase hx_er⟩
          · exact ⟨r, hb, hpq⟩
        · simp only [Function.update_of_ne hbr] at hxb
          exact ⟨b, hb, hxb⟩
      · rintro ⟨b, hb, hxb⟩
        by_cases hbr : b = r
        · rw [hbr] at hb hxb
          refine ⟨r, hb, ?_⟩
          simp only [Function.update_self, List.mem_append, List.mem_singleton]
          by_cases hxp : x = p
          · exact Or.inr hxp
          · exact Or.inl ((List.mem_erase_of_ne hxp).2 hxb)
        · refine ⟨b, hb, ?_⟩
          simp only [Function.update_of_ne hbr, hxb]
    have hsim : s'.toGdsState =
        gdsStep size (roundedCost p_prec ratio scale size) C (lruMinSelector α) s.toGdsState p := by
      rw [gdsStep_of_mem (show p ∈ s.toGdsState.cache from hp)]
      apply GdsState.ext
      · exact hcache'
      · change s'.level = s.level; rw [hs'_eq]
      · change s'.prio =
          Function.update s.prio p (s.level + roundedCost p_prec ratio scale size p / size p)
        rw [hs'_eq, hr_div]
      · change s'.lastUsed = Function.update s.lastUsed p s.clock; rw [hs'_eq]
      · change s'.clock = s.clock + 1; rw [hs'_eq]
    have hact' : ∀ b, b ∈ s'.activeBuckets ↔ s'.queues b ≠ [] := by
      intro b
      rw [hs'_eq]
      dsimp only
      by_cases hbr : b = r
      · rw [hbr, Function.update_self]
        simp only [hr_act, ne_eq, List.append_eq_nil_iff, List.cons_ne_self, and_false,
          not_false_eq_true]
      · simp only [Function.update_of_ne hbr, hs.active_iff_nonempty b]
    have hnodup' : ∀ b, (s'.queues b).Nodup := by
      intro b
      rw [hs'_eq]
      dsimp only
      by_cases hbr : b = r
      · rw [hbr, Function.update_self]
        simp only [List.nodup_append, List.nodup_singleton, true_and]
        refine ⟨(hs.queue_nodup r).erase p, ?_⟩
        intro x hx y hy
        rw [List.mem_singleton] at hy
        rw [hy]
        exact fun h ↦ hp_not_erase (h ▸ hx)
      · simp only [Function.update_of_ne hbr, hs.queue_nodup b]
    have hbucket' : ∀ b, ∀ q ∈ s'.queues b, campRound p_prec (ratio q) = b := by
      intro b q hqb
      rw [hs'_eq] at hqb
      dsimp only at hqb
      by_cases hbr : b = r
      · rw [hbr] at hqb ⊢
        simp only [Function.update_self, List.mem_append, List.mem_singleton] at hqb
        rcases hqb with hq_er | rfl
        · exact hs.queue_bucket r q (List.mem_of_mem_erase hq_er)
        · rfl
      · simp only [Function.update_of_ne hbr] at hqb
        exact hs.queue_bucket b q hqb
    have hlru' : ∀ b, (s'.queues b).Pairwise (fun x y ↦ s'.lastUsed x < s'.lastUsed y) := by
      intro b
      rw [hs'_eq]
      dsimp only
      by_cases hbr : b = r
      · rw [hbr, Function.update_self]
        refine pairwise_append_singleton_update (· < ·) hp_not_erase
          ((hs.queue_lru_sorted r).sublist List.erase_sublist) ?_
        intro x hx
        have hxr : x ∈ s.queues r := List.mem_of_mem_erase hx
        have hx_cache : x ∈ s.cache := by
          rw [hs.mem_cache_iff, hs.queue_bucket r x hxr]
          exact hxr
        exact hs.gds_inv.lastUsed_lt_clock x hx_cache
      · simp only [Function.update_of_ne hbr]
        exact (hs.queue_lru_sorted b).imp_of_mem fun {x y} hx hy hxy ↦ by
          have hxp : x ≠ p := fun h ↦ hbr ((hs.queue_bucket b x hx).symm.trans (h ▸ rfl))
          have hyp : y ≠ p := fun h ↦ hbr ((hs.queue_bucket b y hy).symm.trans (h ▸ rfl))
          simp only [Function.update_of_ne hxp, Function.update_of_ne hyp, hxy]
    have hprio' : ∀ b, (s'.queues b).Pairwise (fun x y ↦ s'.prio x ≤ s'.prio y) := by
      intro b
      rw [hs'_eq]
      dsimp only
      by_cases hbr : b = r
      · rw [hbr, Function.update_self]
        refine pairwise_append_singleton_update (· ≤ ·) hp_not_erase
          ((hs.queue_prio_sorted r).sublist List.erase_sublist) ?_
        intro x hx
        have hxr : x ∈ s.queues r := List.mem_of_mem_erase hx
        have hrx : campRound p_prec (ratio x) = r := hs.queue_bucket r x hxr
        have hx_cache : x ∈ s.cache := by
          rw [hs.mem_cache_iff, hrx]
          exact hxr
        have hhi := (hs.gds_inv.prio_bounds x hx_cache).2
        rw [roundedCost_div_size (ne_of_gt (hsize_pos x)), hrx] at hhi
        exact hhi
      · simp only [Function.update_of_ne hbr]
        exact (hs.queue_prio_sorted b).imp_of_mem fun {x y} hx hy hxy ↦ by
          have hxp : x ≠ p := fun h ↦ hbr ((hs.queue_bucket b x hx).symm.trans (h ▸ rfl))
          have hyp : y ≠ p := fun h ↦ hbr ((hs.queue_bucket b y hy).symm.trans (h ▸ rfl))
          simp only [Function.update_of_ne hxp, Function.update_of_ne hyp, hxy]
    have hgds' : GdsInv size (roundedCost p_prec ratio scale size) C s'.toGdsState := by
      rw [hsim]
      exact (gdsStep_inv_and_valid (sel := lruMinSelector α)
        (hsize_pos p) hrc_nonneg (hfit p) hs.gds_inv).1
    exact ⟨⟨hact', hnodup', hbucket', hlru', hprio', hgds'⟩, hsim⟩
  · -- Cache miss case
    set s₁ := campEvictLoop size C s p
    have hloop := campEvictLoopAux_spec hsize_pos hfit s.cache.card hs (le_refl _) p
    have hs₁ : CampInv p_prec ratio scale size C s₁ := hloop.1
    have hcache₁ : s₁.cache =
        (gdsEvictLoop size C (lruMinSelector α) s.cache s.level s.prio s.lastUsed p).1 :=
      hloop.2.1
    have hlevel₁ : s₁.level =
        (gdsEvictLoop size C (lruMinSelector α) s.cache s.level s.prio s.lastUsed p).2 :=
      hloop.2.2.1
    have hprio₁ : s₁.prio = s.prio := hloop.2.2.2.1
    have hlu₁ : s₁.lastUsed = s.lastUsed := hloop.2.2.2.2.1
    have hclock₁ : s₁.clock = s.clock := hloop.2.2.2.2.2.1
    have hsub₁ : s₁.cache ⊆ s.cache := hloop.2.2.2.2.2.2.2
    have hp_not_s₁ : p ∉ s₁.cache := fun h ↦ hp (hsub₁ h)
    have hp_not_q : p ∉ s₁.queues r := fun h ↦ hp_not_s₁ ((hs₁.mem_cache_iff p).2 h)
    set s' := campStep p_prec ratio scale size C s p
    have hs'_eq : s' =
        { activeBuckets := insert r s₁.activeBuckets
          queues := Function.update s₁.queues r (s₁.queues r ++ [p])
          level := s₁.level
          prio := Function.update s₁.prio p (s₁.level + (r : ℝ) / scale)
          lastUsed := Function.update s₁.lastUsed p s₁.clock
          clock := s₁.clock + 1 } := by
      simp only [s', campStep, hp, ↓reduceIte, s₁, r]
    have hcache' : s'.cache = insert p s₁.cache := by
      ext x
      simp only [CampState.cache, Finset.mem_insert, Finset.mem_biUnion, List.mem_toFinset, hs'_eq]
      constructor
      · rintro ⟨b, hb, hxb⟩
        by_cases hbr : b = r
        · rw [hbr] at hxb
          simp only [Function.update_self, List.mem_append, List.mem_singleton] at hxb
          rcases hxb with hx_old | rfl
          · refine Or.inr ⟨r, (hs₁.active_iff_nonempty r).2 ?_, hx_old⟩
            intro he; rw [he] at hx_old; cases hx_old
          · exact Or.inl rfl
        · simp only [Function.update_of_ne hbr] at hxb
          have hb₁ : b ∈ s₁.activeBuckets := hb.resolve_left hbr
          exact Or.inr ⟨b, hb₁, hxb⟩
      · rintro (rfl | ⟨b, hb, hxb⟩)
        · exact ⟨r, Or.inl rfl, by
            simp only [Function.update_self, List.mem_append, List.mem_singleton, or_true]⟩
        · refine ⟨b, Or.inr hb, ?_⟩
          by_cases hbr : b = r
          · rw [hbr] at hxb ⊢
            simp only [Function.update_self, List.mem_append, hxb, true_or]
          · simp only [Function.update_of_ne hbr, hxb]
    have hsim : s'.toGdsState =
        gdsStep size (roundedCost p_prec ratio scale size) C (lruMinSelector α) s.toGdsState p := by
      rw [gdsStep_of_notMem (show p ∉ s.toGdsState.cache from hp)]
      apply GdsState.ext
      · change s'.cache = insert p _
        rw [hcache', hcache₁]
        rfl
      · change s'.level = _
        rw [hs'_eq]
        exact hlevel₁
      · change s'.prio = _
        rw [hs'_eq, hr_div]
        change Function.update s₁.prio p (s₁.level + (r : ℝ) / scale) = _
        rw [hprio₁, hlevel₁]
        rfl
      · change s'.lastUsed = _
        rw [hs'_eq]
        change Function.update s₁.lastUsed p s₁.clock = _
        rw [hlu₁, hclock₁]
        rfl
      · change s'.clock = s.clock + 1
        rw [hs'_eq]
        exact congrArg (· + 1) hclock₁
    have hact' : ∀ b, b ∈ s'.activeBuckets ↔ s'.queues b ≠ [] := by
      intro b
      rw [hs'_eq]
      dsimp only
      by_cases hbr : b = r
      · rw [hbr, Function.update_self]
        simp only [Finset.mem_insert_self, ne_eq, List.append_eq_nil_iff, List.cons_ne_self,
          and_false, not_false_eq_true]
      · simp only [Finset.mem_insert, hbr, false_or, Function.update_of_ne hbr,
          hs₁.active_iff_nonempty b]
    have hnodup' : ∀ b, (s'.queues b).Nodup := by
      intro b
      rw [hs'_eq]
      dsimp only
      by_cases hbr : b = r
      · rw [hbr, Function.update_self]
        simp only [List.nodup_append, List.nodup_singleton, true_and]
        refine ⟨hs₁.queue_nodup r, ?_⟩
        intro x hx y hy
        rw [List.mem_singleton] at hy
        rw [hy]
        exact fun h ↦ hp_not_q (h ▸ hx)
      · simp only [Function.update_of_ne hbr, hs₁.queue_nodup b]
    have hbucket' : ∀ b, ∀ q ∈ s'.queues b, campRound p_prec (ratio q) = b := by
      intro b q hqb
      rw [hs'_eq] at hqb
      dsimp only at hqb
      by_cases hbr : b = r
      · rw [hbr] at hqb ⊢
        simp only [Function.update_self, List.mem_append, List.mem_singleton] at hqb
        rcases hqb with hq_old | rfl
        · exact hs₁.queue_bucket r q hq_old
        · rfl
      · simp only [Function.update_of_ne hbr] at hqb
        exact hs₁.queue_bucket b q hqb
    have hlru' : ∀ b, (s'.queues b).Pairwise (fun x y ↦ s'.lastUsed x < s'.lastUsed y) := by
      intro b
      rw [hs'_eq]
      dsimp only
      by_cases hbr : b = r
      · rw [hbr, Function.update_self]
        refine pairwise_append_singleton_update (· < ·) hp_not_q (hs₁.queue_lru_sorted r) ?_
        intro x hx
        have hx_cache : x ∈ s₁.cache := by
          rw [hs₁.mem_cache_iff, hs₁.queue_bucket r x hx]
          exact hx
        exact hs₁.gds_inv.lastUsed_lt_clock x hx_cache
      · simp only [Function.update_of_ne hbr]
        exact (hs₁.queue_lru_sorted b).imp_of_mem fun {x y} hx hy hxy ↦ by
          have hxp : x ≠ p := fun h ↦ hbr ((hs₁.queue_bucket b x hx).symm.trans (h ▸ rfl))
          have hyp : y ≠ p := fun h ↦ hbr ((hs₁.queue_bucket b y hy).symm.trans (h ▸ rfl))
          simp only [Function.update_of_ne hxp, Function.update_of_ne hyp, hxy]
    have hprio' : ∀ b, (s'.queues b).Pairwise (fun x y ↦ s'.prio x ≤ s'.prio y) := by
      intro b
      rw [hs'_eq]
      dsimp only
      by_cases hbr : b = r
      · rw [hbr, Function.update_self]
        refine pairwise_append_singleton_update (· ≤ ·) hp_not_q (hs₁.queue_prio_sorted r) ?_
        intro x hx
        have hrx : campRound p_prec (ratio x) = r := hs₁.queue_bucket r x hx
        have hx_cache : x ∈ s₁.cache := by
          rw [hs₁.mem_cache_iff, hrx]
          exact hx
        have hhi := (hs₁.gds_inv.prio_bounds x hx_cache).2
        rw [roundedCost_div_size (ne_of_gt (hsize_pos x)), hrx] at hhi
        exact hhi
      · simp only [Function.update_of_ne hbr]
        exact (hs₁.queue_prio_sorted b).imp_of_mem fun {x y} hx hy hxy ↦ by
          have hxp : x ≠ p := fun h ↦ hbr ((hs₁.queue_bucket b x hx).symm.trans (h ▸ rfl))
          have hyp : y ≠ p := fun h ↦ hbr ((hs₁.queue_bucket b y hy).symm.trans (h ▸ rfl))
          simp only [Function.update_of_ne hxp, Function.update_of_ne hyp, hxy]
    have hgds' : GdsInv size (roundedCost p_prec ratio scale size) C s'.toGdsState := by
      rw [hsim]
      exact (gdsStep_inv_and_valid (sel := lruMinSelector α)
        (hsize_pos p) hrc_nonneg (hfit p) hs.gds_inv).1
    exact ⟨⟨hact', hnodup', hbucket', hlru', hprio', hgds'⟩, hsim⟩

/-- Multi-step invariant preservation and exact bisimulation between multi-queue CAMP and
standard GDS with LRU tie-breaking on the rounded instance `σ̄` (`main.tex:474-476`). -/
theorem campRun_inv_and_simulates_gds {p_prec : ℕ} {ratio : α → ℕ} {scale : ℝ} {size : α → ℝ}
    {C : ℝ} (hscale : 0 < scale) (hsize_pos : ∀ q, 0 < size q) (hfit : ∀ q, size q ≤ C)
    {s : CampState α} (hs : CampInv p_prec ratio scale size C s) (reqs : List α) :
    CampInv p_prec ratio scale size C (campRun p_prec ratio scale size C s reqs) ∧
      (campRun p_prec ratio scale size C s reqs).toGdsState =
        gdsRun size (roundedCost p_prec ratio scale size) C (lruMinSelector α)
          s.toGdsState reqs ∧
      campStates p_prec ratio scale size C s reqs =
        gdsStates size (roundedCost p_prec ratio scale size) C (lruMinSelector α)
          s.toGdsState reqs := by
  induction reqs generalizing s with
  | nil =>
    exact ⟨hs, by rw [campRun_nil, gdsRun_nil], by rw [campStates_nil, gdsStates_nil]⟩
  | cons p ps ih =>
    obtain ⟨hs', hsim⟩ := campStep_inv_and_simulates_gds hscale hsize_pos hfit hs p
    obtain ⟨hinv_rest, hrun_rest, hstates_rest⟩ := ih hs'
    refine ⟨hinv_rest, ?_, ?_⟩
    · simp only [campRun_cons, gdsRun_cons, hrun_rest, hsim]
    · simp only [campStates_cons, gdsStates_cons, hstates_rest, hsim]
      congr 1
      exact congrArg GdsState.cache hsim

/-! ### Heap-size bounds and non-head hit stability (`main.tex:429-438, 541-550`) -/

/-- A cache hit on a non-head item `p` leaves `activeBuckets`, every queue's head item, and every
queue head's priority unchanged — requiring zero heap updates (`main.tex:547-550`). -/
theorem camp_hit_nonHead_preserves_heads {p_prec : ℕ} {ratio : α → ℕ} {scale : ℝ} {size : α → ℝ}
    {C : ℝ} {s : CampState α} (hs : CampInv p_prec ratio scale size C s)
    {p h : α} {tl : List α} (hp : p ∈ s.cache)
    (hq : s.queues (campRound p_prec (ratio p)) = h :: tl) (hph : p ≠ h) :
    let s' := campStep p_prec ratio scale size C s p
    s'.activeBuckets = s.activeBuckets ∧
      (∀ r, (s'.queues r).head? = (s.queues r).head?) ∧
      (∀ r a, (s.queues r).head? = some a → s'.prio a = s.prio a) := by
  set r₀ := campRound p_prec (ratio p)
  set s' := campStep p_prec ratio scale size C s p
  have hs'_eq : s' =
      { activeBuckets := s.activeBuckets
        queues := Function.update s.queues r₀ ((s.queues r₀).erase p ++ [p])
        level := s.level
        prio := Function.update s.prio p (s.level + (r₀ : ℝ) / scale)
        lastUsed := Function.update s.lastUsed p s.clock
        clock := s.clock + 1 } := by
    simp only [s', campStep, hp, ↓reduceIte, r₀]
  refine ⟨by rw [hs'_eq], ?_, ?_⟩
  · intro r
    rw [hs'_eq]
    dsimp only
    by_cases hrr : r = r₀
    · rw [hrr, Function.update_self, hq]
      have hbeq : (h == p) = false := beq_false_of_ne hph.symm
      simp only [List.erase_cons, hbeq, Bool.false_eq_true, ↓reduceIte, List.cons_append,
        List.head?_cons]
    · simp only [Function.update_of_ne hrr]
  · intro r a ha
    rw [hs'_eq]
    dsimp only
    have hap : a ≠ p := by
      by_cases hrr : r = r₀
      · rw [hrr, hq, List.head?_cons, Option.some.injEq] at ha
        exact ha ▸ hph.symm
      · cases hqr : s.queues r with
        | nil => rw [hqr] at ha; cases ha
        | cons x xs =>
          rw [hqr, List.head?_cons, Option.some.injEq] at ha
          rw [ha] at hqr
          have hbr := hs.queue_bucket r a (by rw [hqr]; exact List.mem_cons_self)
          exact fun h ↦ hrr (hbr.symm.trans (h ▸ rfl))
    simp only [Function.update_of_ne hap]

/-- The number of non-empty LRU queues (CAMP's heap size) never exceeds the number of items in
the cache (`main.tex:541-544`). -/
theorem camp_activeBuckets_card_le_cache {p_prec : ℕ} {ratio : α → ℕ} {scale : ℝ} {size : α → ℝ}
    {C : ℝ} {s : CampState α} (hs : CampInv p_prec ratio scale size C s) :
    s.activeBuckets.card ≤ s.cache.card := by
  have hsub : s.activeBuckets ⊆ s.cache.image (fun q ↦ campRound p_prec (ratio q)) := by
    intro r hr
    have hne := (hs.active_iff_nonempty r).1 hr
    cases hq : s.queues r with
    | nil => exact absurd hq hne
    | cons a tl =>
      have ha_r : campRound p_prec (ratio a) = r :=
        hs.queue_bucket r a (by rw [hq]; exact List.mem_cons_self)
      have ha_cache : a ∈ s.cache := by
        rw [hs.mem_cache_iff, ha_r, hq]
        exact List.mem_cons_self
      exact Finset.mem_image.2 ⟨a, ha_cache, ha_r⟩
  exact le_trans (Finset.card_le_card hsub) Finset.card_image_le

/-- By Proposition 2 (`main.tex:429-438`), if all cached items have integer cost-to-size ratios in
`{1, …, U}` and `p_prec ≤ Nat.clog 2 (U + 1)`, then CAMP maintains at most
`(Nat.clog 2 (U + 1) - p_prec + 1) * 2 ^ p_prec` active LRU queues. -/
theorem camp_activeBuckets_card_le_prop2 {p_prec U : ℕ} {ratio : α → ℕ} {scale : ℝ}
    {size : α → ℝ} {C : ℝ} {s : CampState α} (hs : CampInv p_prec ratio scale size C s)
    (hrange : ∀ q ∈ s.cache, ratio q ∈ Finset.Icc 1 U)
    (hp : p_prec ≤ Nat.clog 2 (U + 1)) :
    s.activeBuckets.card ≤ (Nat.clog 2 (U + 1) - p_prec + 1) * 2 ^ p_prec := by
  have hsub : s.activeBuckets ⊆ (Finset.Icc 1 U).image (campRound p_prec) := by
    intro r hr
    have hne := (hs.active_iff_nonempty r).1 hr
    cases hq : s.queues r with
    | nil => exact absurd hq hne
    | cons a tl =>
      have ha_r : campRound p_prec (ratio a) = r :=
        hs.queue_bucket r a (by rw [hq]; exact List.mem_cons_self)
      have ha_cache : a ∈ s.cache := by
        rw [hs.mem_cache_iff, ha_r, hq]
        exact List.mem_cons_self
      exact Finset.mem_image.2 ⟨ratio a, hrange a ha_cache, ha_r⟩
  exact le_trans (Finset.card_le_card hsub) (distinct_rounded_values_le_nat hp)

/-! ### Proposition 3: `(1 + ε)k`-competitiveness of CAMP (`main.tex:451-484`) -/

/-- Because `campRound p_prec` is idempotent for `1 ≤ p_prec`, CAMP makes identical eviction
decisions on `σ` (ratios `ratio`) and on the rounded sequence `σ̄` (`campRound p_prec ∘ ratio`)
(`main.tex:470-471`). -/
theorem campStates_eq_campStates_rounded {p_prec : ℕ} (hp : 1 ≤ p_prec)
    (ratio : α → ℕ) (scale : ℝ) (size : α → ℝ) (C : ℝ) (s : CampState α) (reqs : List α) :
    campStates p_prec ratio scale size C s reqs =
      campStates p_prec (fun q ↦ campRound p_prec (ratio q)) scale size C s reqs := by
  have hstep_eq : ∀ st p,
      campStep p_prec ratio scale size C st p =
        campStep p_prec (fun q ↦ campRound p_prec (ratio q)) scale size C st p := by
    intro st p
    simp only [campStep, campRound_idem hp (ratio p)]
  induction reqs generalizing s with
  | nil => rw [campStates_nil, campStates_nil]
  | cons p ps ih =>
    simp only [campStates_cons, hstep_eq s p, ih]

/-- First inequality in `main.tex:482`: `CAMP(σ) / (1 + ε) ≤ CAMP(σ̄)`, where `ε = 2^(-p+1)`. -/
theorem campCost_div_le_rounded {p_prec : ℕ} {ratio : α → ℕ} {scale : ℝ} {size cost : α → ℝ}
    {C : ℝ} (hp : 1 ≤ p_prec) (hscale : 0 < scale) (hsize : ∀ q, 0 ≤ size q)
    (hcost_eq : ∀ q, cost q = ((ratio q : ℝ) / scale) * size q)
    (s : CampState α) (reqs : List α) :
    campCost p_prec ratio scale size cost C s reqs / (1 + (2 : ℝ) ^ (-(p_prec : ℤ) + 1)) ≤
      campCost p_prec (fun q ↦ campRound p_prec (ratio q)) scale size
        (roundedCost p_prec ratio scale size) C s reqs := by
  have hpos : (0 : ℝ) < 1 + (2 : ℝ) ^ (-(p_prec : ℤ) + 1) := by positivity
  rw [div_le_iff₀ hpos, mul_comm]
  unfold campCost
  rw [← campStates_eq_campStates_rounded hp ratio scale size C s reqs]
  exact scheduleCost_le_mul_of_le_mul
    (fun q ↦ (roundedCost_approx hp hscale hsize hcost_eq q).2) s.cache reqs _

/-- Multi-step cost equality between CAMP and GDS with LRU tie-breaking on rounded costs. -/
private theorem campCost_eq_gdsCost_of_inv {p_prec : ℕ} {ratio : α → ℕ} {scale : ℝ}
    {size : α → ℝ} {C : ℝ} (hscale : 0 < scale) (hsize_pos : ∀ q, 0 < size q)
    (hfit : ∀ q, size q ≤ C) {s : CampState α} (hs : CampInv p_prec ratio scale size C s)
    (reqs : List α) :
    campCost p_prec ratio scale size (roundedCost p_prec ratio scale size) C s reqs =
      gdsCost size (roundedCost p_prec ratio scale size) C (lruMinSelector α)
        s.toGdsState reqs := by
  induction reqs generalizing s with
  | nil => rw [campCost_nil, gdsCost_nil]
  | cons p ps ih =>
    rw [campCost_cons, gdsCost_cons]
    obtain ⟨hs', hsim⟩ := campStep_inv_and_simulates_gds hscale hsize_pos hfit hs p
    rw [ih hs', hsim]
    rfl

/-- Equality in `main.tex:482`: `CAMP(σ̄) = GDS(σ̄)` (with LRU tie-breaking). -/
theorem campCost_rounded_eq_gds {p_prec : ℕ} {ratio : α → ℕ} {scale : ℝ} {size : α → ℝ}
    {C : ℝ} (hp : 1 ≤ p_prec) (hscale : 0 < scale) (hsize_pos : ∀ q, 0 < size q)
    (hfit : ∀ q, size q ≤ C) (hC : 0 ≤ C) (reqs : List α) :
    campCost p_prec (fun q ↦ campRound p_prec (ratio q)) scale size
        (roundedCost p_prec ratio scale size) C (CampState.init α) reqs =
      gdsCost size (roundedCost p_prec ratio scale size) C (lruMinSelector α)
        (GdsState.init α) reqs := by
  have h1 :
      campCost p_prec (fun q ↦ campRound p_prec (ratio q)) scale size
          (roundedCost p_prec ratio scale size) C (CampState.init α) reqs =
        campCost p_prec ratio scale size
          (roundedCost p_prec ratio scale size) C (CampState.init α) reqs := by
    unfold campCost
    rw [← campStates_eq_campStates_rounded hp ratio scale size C (CampState.init α) reqs]
  rw [h1, campCost_eq_gdsCost_of_inv hscale hsize_pos hfit (campInv_init hC) reqs,
    CampState.toGdsState_init]

/-- **Proposition 3 (general scale and minimum-size form, schedule version)** (`main.tex:451-484`):
for binary precision `p_prec ≥ 1`, positive scale factor `scale`, cache capacity `C ≥ s_min > 0`,
item sizes `s_min ≤ size q ≤ C`, and costs `cost q = (ratio q / scale) * size q`, CAMP incurs at
most `(1 + 2^(-p_prec + 1)) * (C / s_min)` times the cost of every valid offline schedule. -/
theorem camp_competitive_general {p_prec : ℕ} {ratio : α → ℕ} {scale C s_min : ℝ}
    {size cost : α → ℝ}
    (hp : 1 ≤ p_prec) (hscale : 0 < scale)
    (hs_min : 0 < s_min) (hC_ge : s_min ≤ C)
    (hsize_ge : ∀ q, s_min ≤ size q) (hfit : ∀ q, size q ≤ C)
    (hcost_eq : ∀ q, cost q = ((ratio q : ℝ) / scale) * size q)
    {reqs : List α} {states : List (Finset α)}
    (hv : ValidSchedule size C ∅ reqs states) :
    campCost p_prec ratio scale size cost C (CampState.init α) reqs ≤
      (1 + (2 : ℝ) ^ (-(p_prec : ℤ) + 1)) * (C / s_min) * scheduleCost cost ∅ reqs states := by
  have hsize_pos : ∀ q, 0 < size q := fun q ↦ lt_of_lt_of_le hs_min (hsize_ge q)
  have hsize_nonneg : ∀ q, 0 ≤ size q := fun q ↦ le_of_lt (hsize_pos q)
  have hC0 : 0 ≤ C := le_trans (le_of_lt hs_min) hC_ge
  have hε_pos : (0 : ℝ) < 1 + (2 : ℝ) ^ (-(p_prec : ℤ) + 1) := by positivity
  have hκ_nonneg : 0 ≤ C / s_min := div_nonneg hC0 (le_of_lt hs_min)
  have h1 := campCost_div_le_rounded (C := C) hp hscale hsize_nonneg hcost_eq
    (CampState.init α) reqs
  have h2 := campCost_rounded_eq_gds (ratio := ratio) hp hscale hsize_pos hfit hC0 reqs
  have h3 := gds_competitive_general (sel := lruMinSelector α) hs_min hC_ge hsize_ge hfit
    (roundedCost_nonneg (p := p_prec) (ratio := ratio) hscale hsize_nonneg) hv
  have h4 : scheduleCost (roundedCost p_prec ratio scale size) ∅ reqs states ≤
      scheduleCost cost ∅ reqs states :=
    scheduleCost_mono_cost (fun q ↦ (roundedCost_approx hp hscale hsize_nonneg hcost_eq q).1)
      ∅ reqs states
  have hchain :
      campCost p_prec ratio scale size cost C (CampState.init α) reqs /
          (1 + (2 : ℝ) ^ (-(p_prec : ℤ) + 1)) ≤
        (C / s_min) * scheduleCost cost ∅ reqs states := by
    calc
      campCost p_prec ratio scale size cost C (CampState.init α) reqs /
          (1 + (2 : ℝ) ^ (-(p_prec : ℤ) + 1))
        ≤ campCost p_prec (fun q ↦ campRound p_prec (ratio q)) scale size
            (roundedCost p_prec ratio scale size) C (CampState.init α) reqs := h1
      _ = gdsCost size (roundedCost p_prec ratio scale size) C (lruMinSelector α)
            (GdsState.init α) reqs := h2
      _ ≤ (C / s_min) * scheduleCost (roundedCost p_prec ratio scale size) ∅ reqs states := h3
      _ ≤ (C / s_min) * scheduleCost cost ∅ reqs states :=
          mul_le_mul_of_nonneg_left h4 hκ_nonneg
  rw [div_le_iff₀ hε_pos] at hchain
  calc
    campCost p_prec ratio scale size cost C (CampState.init α) reqs
      ≤ (C / s_min) * scheduleCost cost ∅ reqs states *
          (1 + (2 : ℝ) ^ (-(p_prec : ℤ) + 1)) := hchain
    _ = (1 + (2 : ℝ) ^ (-(p_prec : ℤ) + 1)) * (C / s_min) *
          scheduleCost cost ∅ reqs states := by ring

/-- **Proposition 3 (general `OPT(σ)` form)** (`main.tex:451-484`):
`CAMP(σ) ≤ (1 + ε) * (C / s_min) * OPT(σ)` where `ε = 2^(-p+1)`. -/
theorem camp_competitive_opt {p_prec : ℕ} {ratio : α → ℕ} {scale C s_min : ℝ}
    {size cost : α → ℝ}
    (hp : 1 ≤ p_prec) (hscale : 0 < scale)
    (hs_min : 0 < s_min) (hC_ge : s_min ≤ C)
    (hsize_ge : ∀ q, s_min ≤ size q) (hfit : ∀ q, size q ≤ C)
    (hcost_eq : ∀ q, cost q = ((ratio q : ℝ) / scale) * size q)
    (reqs : List α) :
    campCost p_prec ratio scale size cost C (CampState.init α) reqs ≤
      (1 + (2 : ℝ) ^ (-(p_prec : ℤ) + 1)) * (C / s_min) * optCost size cost C ∅ reqs := by
  have hC0 : 0 ≤ C := le_trans (le_of_lt hs_min) hC_ge
  have hε_pos : (0 : ℝ) < 1 + (2 : ℝ) ^ (-(p_prec : ℤ) + 1) := by positivity
  have hκ_pos : 0 < C / s_min := div_pos (lt_of_lt_of_le hs_min hC_ge) hs_min
  have hfac_pos : 0 < (1 + (2 : ℝ) ^ (-(p_prec : ℤ) + 1)) * (C / s_min) :=
    mul_pos hε_pos hκ_pos
  rw [← div_le_iff₀' hfac_pos]
  apply le_optCost (exists_validSchedule (validCache_empty hC0) fun p _ ↦ hfit p)
  intro states hv
  rw [div_le_iff₀' hfac_pos]
  exact camp_competitive_general hp hscale hs_min hC_ge hsize_ge hfit hcost_eq hv

/-- **Proposition 3** (`main.tex:451-453`): for binary precision `p ≥ 1`, cache capacity `k ≥ 1`
(with normalized minimum item size `1 ≤ size q ≤ k`) and integer cost-to-size ratios
`cost q = ratio q * size q`, the competitive ratio of CAMP is `(1 + ε) * k` where `ε = 2^(-p+1)`. -/
theorem camp_competitive {p_prec : ℕ} {ratio : α → ℕ} {k : ℝ} {size cost : α → ℝ}
    (hp : 1 ≤ p_prec) (hk : 1 ≤ k)
    (hsize_ge : ∀ q, 1 ≤ size q) (hfit : ∀ q, size q ≤ k)
    (hcost_eq : ∀ q, cost q = (ratio q : ℝ) * size q) (reqs : List α) :
    campCost p_prec ratio 1 size cost k (CampState.init α) reqs ≤
      (1 + (2 : ℝ) ^ (-(p_prec : ℤ) + 1)) * k * optCost size cost k ∅ reqs := by
  have hcost_eq' : ∀ q, cost q = ((ratio q : ℝ) / 1) * size q := fun q ↦ by
    simpa only [div_one] using hcost_eq q
  have h := camp_competitive_opt hp zero_lt_one zero_lt_one hk hsize_ge hfit hcost_eq' reqs
  simpa only [div_one] using h

end CampAlgorithm

end Papers.arxiv_2411_01246
