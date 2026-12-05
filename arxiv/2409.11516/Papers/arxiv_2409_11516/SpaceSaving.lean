module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rana Shahout, Ibrahim Sabek, Michael
   Mitzenmacher, "Learning-Augmented Frequency Estimation in Sliding Windows", arXiv:2409.11516,
   https://arxiv.org/abs/2409.11516. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Multiset.Count
public import Mathlib.Data.Multiset.Dedup
public import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Multiset.Filter
import Mathlib.Tactic.Linarith

/-!
# Space-Saving Summary and Single-Frame Overflow Tracking

This module formalizes the **Space-Saving** frequency summary (Metwally, Agrawal, and El Abbadi
2005) and its single-frame overflow tracking used as the core per-frame building block of Window
Compact Space-Saving (WCSS) in Section 3 of *Learning-Augmented Frequency Estimation in Sliding
Windows* (`arXiv:2409.11516`, `main.tex:547-564`).

## Main definitions

* `Papers.arxiv_2409_11516.ssMinCount`: minimum counter value in a `k`-counter Space-Saving
  summary (`0` when fewer than `k` distinct items are monitored).
* `Papers.arxiv_2409_11516.ssStep`: one insertion step of Space-Saving.
* `Papers.arxiv_2409_11516.ssQuery`: point frequency estimate returned by Space-Saving.
* `Papers.arxiv_2409_11516.frameStep`, `Papers.arxiv_2409_11516.frameRun`: single-frame
  execution of Space-Saving on an `Option α` slice, recording overflows whenever a counter reaches
  a positive multiple of the block size `s`.

## Main results

* `Papers.arxiv_2409_11516.ssInv_step`: Space-Saving maintains at most `k` counters with
  exact total mass and two-sided error bounded by `ssMinCount ≤ card / k`.
* `Papers.arxiv_2409_11516.frameInv_of_length_le`: within a frame of length at most `k * s`,
  every item that overflows at least once is never evicted for the rest of the frame, and its
  overflow count equals `⌊c(z) / s⌋`.
* `Papers.arxiv_2409_11516.frame_suffix_bounds`: on any suffix `l₂` of a frame `l₁ ++ l₂` of
  length at most `k * s`, the scaled overflow count `Δov * s` estimates the true suffix count
  within `±(s - 1)`.
-/

public section

namespace Papers.arxiv_2409_11516

/-! ### Arithmetic helper -/

/-- Exact quotient recurrence for `(n + 1) / s` when `0 < s`. -/
theorem div_succ_eq {n s : ℕ} (hs : 0 < s) :
    (n + 1) / s = n / s + if (n + 1) % s = 0 then 1 else 0 := by
  have h1 : s * (n / s) + n % s = n := Nat.div_add_mod n s
  have h2 : s * ((n + 1) / s) + (n + 1) % s = n + 1 := Nat.div_add_mod (n + 1) s
  have hm1 : n % s < s := Nat.mod_lt n hs
  have hm2 : (n + 1) % s < s := Nat.mod_lt (n + 1) hs
  split_ifs with h0
  · rw [h0, Nat.add_zero] at h2
    have hmul : s * ((n + 1) / s) = s * (n / s + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
      by_contra hne
      have hne' : (n + 1) / s ≠ n / s + 1 := fun heq ↦ hne (by rw [heq, Nat.mul_add, Nat.mul_one])
      rcases lt_or_gt_of_ne hne' with hlt | hgt
      · have : s * ((n + 1) / s) ≤ s * (n / s) := Nat.mul_le_mul_left s (by omega)
        omega
      · have : s * (n / s + 2) ≤ s * ((n + 1) / s) := Nat.mul_le_mul_left s (by omega)
        rw [Nat.mul_add] at this
        omega
    exact Nat.eq_of_mul_eq_mul_left hs hmul
  · have hmul : s * ((n + 1) / s) = s * (n / s) := by
      by_contra hne
      have hne' : (n + 1) / s ≠ n / s := fun heq ↦ hne (by rw [heq])
      rcases lt_or_gt_of_ne hne' with hlt | hgt
      · have : s * ((n + 1) / s + 1) ≤ s * (n / s) := Nat.mul_le_mul_left s (by omega)
        rw [Nat.mul_add, Nat.mul_one] at this
        omega
      · have : s * (n / s + 1) ≤ s * ((n + 1) / s) := Nat.mul_le_mul_left s (by omega)
        rw [Nat.mul_add, Nat.mul_one] at this
        omega
    exact Nat.eq_of_mul_eq_mul_left hs hmul

/-! ### List counting helpers for `Option α` frames -/

section FrameCounts

variable {α : Type*}

/-- Multiset of all real (`some`) items appearing in an `Option α` slice. -/
def someMultiset (l : List (Option α)) : Multiset α :=
  (l.filterMap id : Multiset α)

/-- Number of real items in `l` is at most the length of `l`. -/
theorem card_someMultiset_le (l : List (Option α)) :
    Multiset.card (someMultiset l) ≤ l.length := by
  simp only [someMultiset, Multiset.coe_card]
  exact List.length_filterMap_le id l

/-- Appending a single tick to `someMultiset`. -/
theorem someMultiset_append_singleton (l : List (Option α)) (x : Option α) :
    someMultiset (l ++ [x]) =
      match x with
      | none => someMultiset l
      | some a => a ::ₘ someMultiset l := by
  cases x with
  | none =>
    simp [someMultiset, List.filterMap_append]
  | some a =>
    have hfm : List.filterMap id [some a] = [a] := rfl
    simp only [someMultiset, List.filterMap_append, hfm]
    rw [← Multiset.coe_add, Multiset.coe_singleton, add_comm, Multiset.singleton_add]

/-- Count of occurrences of `z` in a list `l` via `List.countP`. -/
def countItem [DecidableEq α] (l : List α) (z : α) : ℕ :=
  l.countP (fun a ↦ decide (a = z))

/-- Count of occurrences of `some z` in an `Option α` list via `List.countP`. -/
def countSome [DecidableEq α] (l : List (Option α)) (z : α) : ℕ :=
  l.countP (fun o ↦ decide (o = some z))

@[simp]
theorem countItem_nil [DecidableEq α] (z : α) : countItem ([] : List α) z = 0 := by
  simp [countItem]

@[simp]
theorem countItem_append [DecidableEq α] (l₁ l₂ : List α) (z : α) :
    countItem (l₁ ++ l₂) z = countItem l₁ z + countItem l₂ z := by
  exact List.countP_append

@[simp]
theorem countSome_nil [DecidableEq α] (z : α) : countSome ([] : List (Option α)) z = 0 := by
  simp [countSome]

@[simp]
theorem countSome_append [DecidableEq α] (l₁ l₂ : List (Option α)) (z : α) :
    countSome (l₁ ++ l₂) z = countSome l₁ z + countSome l₂ z := by
  exact List.countP_append

theorem countSome_eq_countP [DecidableEq α] (l : List (Option α)) (z : α) :
    countSome l z = l.countP (fun o ↦ decide (o = some z)) := by
  rfl

theorem countSome_le_length [DecidableEq α] (l : List (Option α)) (z : α) :
    countSome l z ≤ l.length :=
  List.countP_le_length

private theorem countSome_append_some [DecidableEq α] (l : List (Option α)) (a z : α) :
    countSome (l ++ [some a]) z = countSome l z + if z = a then 1 else 0 := by
  rw [countSome_append]
  simp only [countSome, List.countP_cons, List.countP_nil, Nat.zero_add, Option.some.injEq]
  by_cases hza : z = a
  · subst hza; simp
  · simp [hza, Ne.symm hza]

theorem count_someMultiset [DecidableEq α] (l : List (Option α)) (z : α) :
    (someMultiset l).count z = countSome l z := by
  induction l with
  | nil => simp [someMultiset, countSome]
  | cons o os ih =>
    cases o with
    | none =>
      simpa [someMultiset, countSome] using ih
    | some a =>
      have h1 : (someMultiset (some a :: os)).count z =
          (a ::ₘ someMultiset os).count z := rfl
      rw [h1, Multiset.count_cons, ih]
      simp only [countSome, List.countP_cons, Option.some.injEq]
      by_cases hza : z = a
      · subst hza; simp
      · simp [hza, Ne.symm hza]

end FrameCounts

/-! ### Space-Saving summary (`main.tex:556`) -/

section SpaceSaving

variable {α : Type*} [DecidableEq α]

/-- Minimum counter value in a `k`-counter Space-Saving summary `c` (`0` when fewer than `k`
distinct items are monitored). -/
def ssMinCount (k : ℕ) (c : Multiset α) : ℕ :=
  if c.toFinset.card < k then 0
  else if hne : c.toFinset.Nonempty then
    (c.toFinset.image (fun z ↦ c.count z)).min' (hne.image _)
  else 0

/-- One insertion step of the `k`-counter Space-Saving summary (`main.tex:556`): if `x` is
already monitored or fewer than `k` counters are active, increment `x`; otherwise evict an item
with minimum counter `m` and insert `x` with counter `m + 1`. -/
noncomputable def ssStep (k : ℕ) (c : Multiset α) (x : α) : Multiset α :=
  if x ∈ c ∨ c.toFinset.card < k then
    x ::ₘ c
  else if hne : c.toFinset.Nonempty then
    let m := (c.toFinset.image (fun z ↦ c.count z)).min' (hne.image _)
    let hex : ∃ y ∈ c.toFinset, c.count y = m :=
      Finset.mem_image.1 (Finset.min'_mem _ (hne.image _))
    let y := hex.choose
    Multiset.replicate (c.count y + 1) x + c.filter (· ≠ y)
  else
    c

/-- Point query in a `k`-counter Space-Saving summary: returns the stored counter if `x` is
monitored, or `ssMinCount k c` otherwise. -/
def ssQuery (k : ℕ) (c : Multiset α) (x : α) : ℕ :=
  if x ∈ c then c.count x else ssMinCount k c

theorem ssMinCount_zero {k : ℕ} (hk : 0 < k) :
    ssMinCount k (0 : Multiset α) = 0 := by
  simp [ssMinCount, hk]

theorem ssQuery_zero {k : ℕ} (hk : 0 < k) (x : α) :
    ssQuery k (0 : Multiset α) x = 0 := by
  simp [ssQuery, ssMinCount_zero hk]

theorem ssMinCount_le_count {k : ℕ} {c : Multiset α} {z : α} (hz : z ∈ c) :
    ssMinCount k c ≤ c.count z := by
  unfold ssMinCount
  split_ifs with hlt hne
  · exact Nat.zero_le _
  · exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Multiset.mem_toFinset.2 hz))
  · exact Nat.zero_le _

/-- Total counter mass bounds `k * ssMinCount k c`. -/
theorem mul_ssMinCount_le_card {k : ℕ} {c : Multiset α} (hcard : c.toFinset.card ≤ k) :
    k * ssMinCount k c ≤ Multiset.card c := by
  unfold ssMinCount
  split_ifs with hlt hne
  · simp
  · have hkeq : c.toFinset.card = k := by omega
    rw [← hkeq, ← Multiset.toFinset_sum_count_eq c]
    calc
      c.toFinset.card * (c.toFinset.image (fun z ↦ c.count z)).min' (hne.image _)
          = ∑ _z ∈ c.toFinset, (c.toFinset.image (fun z ↦ c.count z)).min' (hne.image _) := by
            rw [Finset.sum_const]; rfl
      _ ≤ ∑ z ∈ c.toFinset, c.count z := by
            refine Finset.sum_le_sum fun z hz ↦ ?_
            exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hz)
  · simp

private theorem multiset_eq_replicate_add_filter (c : Multiset α) (y : α) :
    c = Multiset.replicate (c.count y) y + c.filter (· ≠ y) := by
  ext z
  rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_filter]
  by_cases hzy : z = y
  · subst hzy; simp
  · simp [hzy, Ne.symm hzy]

private theorem ssStep_evict_count {k : ℕ} {c : Multiset α} {x : α} (hx : x ∉ c)
    (hge : ¬ c.toFinset.card < k) (hne : c.toFinset.Nonempty) :
    ∃ y ∈ c.toFinset, c.count y = ssMinCount k c ∧ y ≠ x ∧
      ssStep k c x = Multiset.replicate (c.count y + 1) x + c.filter (· ≠ y) ∧
      (∀ z, (ssStep k c x).count z =
        if z = x then ssMinCount k c + 1
        else if z = y then 0
        else c.count z) ∧
      (ssStep k c x).toFinset = insert x (c.toFinset.erase y) := by
  have hm_eq :
      (c.toFinset.image (fun z ↦ c.count z)).min' (hne.image _) = ssMinCount k c := by
    simp [ssMinCount, hge, hne]
  let m := (c.toFinset.image (fun z ↦ c.count z)).min' (hne.image _)
  let hex : ∃ y ∈ c.toFinset, c.count y = m :=
    Finset.mem_image.1 (Finset.min'_mem _ (hne.image _))
  let y := hex.choose
  have hy_mem : y ∈ c.toFinset := hex.choose_spec.1
  have hy_cnt : c.count y = ssMinCount k c := hex.choose_spec.2.trans hm_eq
  have hy_ne : y ≠ x := fun hxy ↦ hx (Multiset.mem_toFinset.1 (hxy ▸ hy_mem))
  have hstep_eq : ssStep k c x = Multiset.replicate (c.count y + 1) x + c.filter (· ≠ y) := by
    unfold ssStep
    have hnot : ¬ (x ∈ c ∨ c.toFinset.card < k) := not_or.2 ⟨hx, hge⟩
    simp only [hnot, ↓reduceIte, hne]
    rfl
  have hcnt : ∀ z, (ssStep k c x).count z =
      if z = x then ssMinCount k c + 1
      else if z = y then 0
      else c.count z := by
    intro z
    rw [hstep_eq, Multiset.count_add, Multiset.count_replicate, Multiset.count_filter]
    by_cases hzx : z = x
    · subst hzx
      have h0 : c.count z = 0 := Multiset.count_eq_zero.2 hx
      simp [hy_cnt, h0]
    · by_cases hzy : z = y
      · subst hzy
        simp [hzx, Ne.symm hzx]
      · simp [hzx, hzy, Ne.symm hzx]
  have hfin : (ssStep k c x).toFinset = insert x (c.toFinset.erase y) := by
    ext z
    simp only [Multiset.mem_toFinset, Finset.mem_insert, Finset.mem_erase]
    rw [← Multiset.count_pos, hcnt z]
    by_cases hzx : z = x
    · subst hzx; simp
    · by_cases hzy : z = y
      · subst hzy; simp [hzx]
      · simp [hzx, hzy, Multiset.count_pos]
  exact ⟨y, hy_mem, hy_cnt, hy_ne, hstep_eq, hcnt, hfin⟩

private theorem ssStep_card {k : ℕ} (hk : 0 < k) {c : Multiset α} (hcard : c.toFinset.card ≤ k)
    (x : α) :
    Multiset.card (ssStep k c x) = Multiset.card c + 1 := by
  by_cases h : x ∈ c ∨ c.toFinset.card < k
  · have hstep : ssStep k c x = x ::ₘ c := by simp [ssStep, h]
    rw [hstep, Multiset.card_cons]
  · push Not at h
    have hne : c.toFinset.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨y, _, _, _, hstep_eq, _, _⟩ := ssStep_evict_count h.1 (not_lt.2 h.2) hne
    have hsplit := congrArg Multiset.card (multiset_eq_replicate_add_filter c y)
    rw [hstep_eq, Multiset.card_add, Multiset.card_replicate]
    rw [Multiset.card_add, Multiset.card_replicate] at hsplit
    omega

private theorem ssStep_card_toFinset_le {k : ℕ} (hk : 0 < k) {c : Multiset α}
    (hcard : c.toFinset.card ≤ k) (x : α) :
    (ssStep k c x).toFinset.card ≤ k := by
  by_cases h : x ∈ c ∨ c.toFinset.card < k
  · have hstep : ssStep k c x = x ::ₘ c := by simp [ssStep, h]
    rw [hstep, Multiset.toFinset_cons]
    rcases h with hx | hlt
    · rwa [Finset.insert_eq_of_mem (Multiset.mem_toFinset.2 hx)]
    · exact (Finset.card_insert_le _ _).trans hlt
  · push Not at h
    have hne : c.toFinset.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨y, hy_mem, _, _, _, _, hfin⟩ := ssStep_evict_count h.1 (not_lt.2 h.2) hne
    rw [hfin]
    have hxnot : x ∉ c.toFinset.erase y := fun hx' ↦
      h.1 (Multiset.mem_toFinset.1 (Finset.mem_of_mem_erase hx'))
    rw [Finset.card_insert_of_notMem hxnot, Finset.card_erase_of_mem hy_mem]
    omega

private theorem ssMinCount_le_ssStep {k : ℕ} (hk : 0 < k) {c : Multiset α}
    (hcard : c.toFinset.card ≤ k) (x : α) :
    ssMinCount k c ≤ ssMinCount k (ssStep k c x) := by
  by_cases hlt : c.toFinset.card < k
  · simp [ssMinCount, hlt]
  · have hkeq : c.toFinset.card = k := by omega
    have hne : c.toFinset.Nonempty := Finset.card_pos.1 (by omega)
    by_cases hx : x ∈ c
    · have hstep : ssStep k c x = x ::ₘ c := by simp [ssStep, hx]
      have hfin : (ssStep k c x).toFinset = c.toFinset := by
        rw [hstep, Multiset.toFinset_cons, Finset.insert_eq_of_mem (Multiset.mem_toFinset.2 hx)]
      unfold ssMinCount
      simp only [hfin, hlt, ↓reduceIte, hne]
      refine Finset.le_min' _ _ _ fun v hv ↦ ?_
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hv
      have hle : (c.toFinset.image (fun z ↦ c.count z)).min' (hne.image _) ≤ c.count z :=
        Finset.min'_le _ _ (Finset.mem_image_of_mem _ hz)
      rw [hstep, Multiset.count_cons]
      split_ifs <;> omega
    · obtain ⟨y, hy_mem, _, _, _, hcnt, hfin⟩ := ssStep_evict_count hx hlt hne
      have hcard' : (ssStep k c x).toFinset.card = k := by
        rw [hfin]
        have hxnot : x ∉ c.toFinset.erase y := fun hx' ↦
          hx (Multiset.mem_toFinset.1 (Finset.mem_of_mem_erase hx'))
        rw [Finset.card_insert_of_notMem hxnot, Finset.card_erase_of_mem hy_mem]
        omega
      have hne' : (ssStep k c x).toFinset.Nonempty := Finset.card_pos.1 (by omega)
      have hnotlt' : ¬ (ssStep k c x).toFinset.card < k := by omega
      unfold ssMinCount
      simp only [hnotlt', ↓reduceIte, hne']
      refine Finset.le_min' _ _ _ fun v hv ↦ ?_
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hv
      rw [hcnt z]
      split_ifs with hzx hzy
      · unfold ssMinCount
        simp only [hlt, ↓reduceIte, hne, ↓reduceDIte]
        omega
      · rw [hfin, Finset.mem_insert, Finset.mem_erase] at hz
        rcases hz with rfl | ⟨hzy', _⟩
        · exact absurd rfl hzx
        · exact absurd hzy hzy'
      · rw [hfin, Finset.mem_insert, Finset.mem_erase] at hz
        rcases hz with rfl | ⟨_, hzc⟩
        · exact absurd rfl hzx
        · have hle : ssMinCount k c ≤ c.count z := ssMinCount_le_count (Multiset.mem_toFinset.1 hzc)
          simpa [ssMinCount, hlt, hne] using hle

private theorem ssStep_count_of_min_lt {k : ℕ} (hk : 0 < k) {c : Multiset α}
    (hcard : c.toFinset.card ≤ k) (x z : α) (hlt : ssMinCount k c < c.count z) :
    (ssStep k c x).count z = c.count z + if z = x then 1 else 0 := by
  by_cases h : x ∈ c ∨ c.toFinset.card < k
  · have hstep : ssStep k c x = x ::ₘ c := by simp [ssStep, h]
    rw [hstep, Multiset.count_cons]
  · push Not at h
    have hne : c.toFinset.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨y, _, hy_cnt, _, _, hcnt, _⟩ := ssStep_evict_count h.1 (not_lt.2 h.2) hne
    have hzx : z ≠ x := by
      intro hzx
      subst hzx
      have : c.count z = 0 := Multiset.count_eq_zero.2 h.1
      omega
    have hzy : z ≠ y := by
      intro hzy
      subst hzy
      omega
    rw [hcnt z]
    simp [hzx, hzy]

private theorem ssStep_count_of_lt_s {k s : ℕ} (hk : 0 < k) {c : Multiset α}
    (hcard : c.toFinset.card ≤ k) (hmin : ssMinCount k c < s) (x z : α) (hz : c.count z < s) :
    (z = x → (ssStep k c x).count z ≤ s ∧ 1 ≤ (ssStep k c x).count z) ∧
      (z ≠ x → (ssStep k c x).count z < s) := by
  by_cases h : x ∈ c ∨ c.toFinset.card < k
  · have hstep : ssStep k c x = x ::ₘ c := by simp [ssStep, h]
    rw [hstep]
    constructor
    · intro hzx; subst hzx; rw [Multiset.count_cons_self]; omega
    · intro hzx; rw [Multiset.count_cons_of_ne hzx]; exact hz
  · push Not at h
    have hne : c.toFinset.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨y, _, _, _, _, hcnt, _⟩ := ssStep_evict_count h.1 (not_lt.2 h.2) hne
    rw [hcnt z]
    constructor
    · intro hzx; subst hzx; simp; omega
    · intro hzx
      simp only [hzx, ↓reduceIte]
      split_ifs <;> omega

/-- Space-Saving invariant for a `k`-counter summary `c` tracking true multiset `S`. -/
structure SSInv (k : ℕ) (c S : Multiset α) : Prop where
  /-- Sum of stored counters equals the total number of inserted items. -/
  card_eq : Multiset.card c = Multiset.card S
  /-- At most `k` distinct items are monitored. -/
  card_toFinset_le : c.toFinset.card ≤ k
  /-- Every point query is an upper bound on true frequency. -/
  count_le_query : ∀ z, S.count z ≤ ssQuery k c z
  /-- Every point query exceeds true frequency by at most `ssMinCount k c`. -/
  query_le_add_min : ∀ z, ssQuery k c z ≤ S.count z + ssMinCount k c

theorem ssInv_zero {k : ℕ} (hk : 0 < k) : SSInv k (0 : Multiset α) 0 where
  card_eq := rfl
  card_toFinset_le := by simp
  count_le_query z := by simp [ssQuery, ssMinCount_zero hk]
  query_le_add_min z := by simp [ssQuery, ssMinCount_zero hk]

/-- Space-Saving preserves `SSInv` on every insertion. -/
theorem ssInv_step {k : ℕ} (hk : 0 < k) {c S : Multiset α} (h : SSInv k c S) (x : α) :
    SSInv k (ssStep k c x) (x ::ₘ S) := by
  have hmin_mono : ssMinCount k c ≤ ssMinCount k (ssStep k c x) :=
    ssMinCount_le_ssStep hk h.card_toFinset_le x
  refine ⟨?_, ssStep_card_toFinset_le hk h.card_toFinset_le x, ?_, ?_⟩
  · rw [ssStep_card hk h.card_toFinset_le x, h.card_eq, Multiset.card_cons]
  · intro z
    by_cases hcase : x ∈ c ∨ c.toFinset.card < k
    · have hstep : ssStep k c x = x ::ₘ c := by simp [ssStep, hcase]
      rw [hstep, Multiset.count_cons]
      by_cases hzx : z = x
      · subst hzx
        have hq := h.count_le_query z
        simp only [↓reduceIte, ssQuery, Multiset.mem_cons_self, Multiset.count_cons_self]
        by_cases hmem : z ∈ c
        · simp only [ssQuery, hmem, ↓reduceIte] at hq
          omega
        · rcases hcase with hx' | hlt
          · exact absurd hx' hmem
          · simp only [ssQuery, hmem, ↓reduceIte, ssMinCount, hlt] at hq
            omega
      · have hq := h.count_le_query z
        simp only [↓reduceIte, ssQuery, Multiset.mem_cons, hzx, false_or,
          Multiset.count_cons_of_ne hzx]
        by_cases hmem : z ∈ c
        · simpa [ssQuery, hmem] using hq
        · simp only [ssQuery, hmem, ↓reduceIte] at hq
          rw [← hstep]
          simp only [hmem, ↓reduceIte]
          omega
    · push Not at hcase
      have hne : c.toFinset.Nonempty := Finset.card_pos.1 (by omega)
      obtain ⟨y, hy_mem, hy_cnt, _, _, hcnt, _⟩ :=
        ssStep_evict_count hcase.1 (not_lt.2 hcase.2) hne
      rw [Multiset.count_cons]
      by_cases hzx : z = x
      · subst hzx
        have hmem' : z ∈ ssStep k c z := Multiset.count_pos.1 (by rw [hcnt z]; simp)
        have hq := h.count_le_query z
        simp only [ssQuery, hcase.1, ↓reduceIte] at hq
        simp only [↓reduceIte, ssQuery, hmem', hcnt z]
        omega
      · simp only [hzx, ↓reduceIte]
        by_cases hzy : z = y
        · subst hzy
          have hnotmem' : z ∉ ssStep k c x :=
            fun hm ↦ by have := Multiset.count_pos.2 hm; rw [hcnt z] at this; simp [hzx] at this
          have hq := h.count_le_query z
          simp only [ssQuery, Multiset.mem_toFinset.1 hy_mem, ↓reduceIte, hy_cnt] at hq
          simp only [ssQuery, hnotmem', ↓reduceIte]
          omega
        · have hmem_iff : z ∈ ssStep k c x ↔ z ∈ c := by
            rw [← Multiset.count_pos, ← Multiset.count_pos, hcnt z]
            simp [hzx, hzy]
          have hq := h.count_le_query z
          by_cases hmem : z ∈ c
          · have hmem' : z ∈ ssStep k c x := hmem_iff.2 hmem
            simp only [ssQuery, hmem, ↓reduceIte] at hq
            simp only [ssQuery, hmem', ↓reduceIte, hcnt z, hzx, hzy]
            exact hq
          · have hnotmem' : z ∉ ssStep k c x := fun hm ↦ hmem (hmem_iff.1 hm)
            simp only [ssQuery, hmem, ↓reduceIte] at hq
            simp only [ssQuery, hnotmem', ↓reduceIte]
            omega
  · intro z
    by_cases hcase : x ∈ c ∨ c.toFinset.card < k
    · have hstep : ssStep k c x = x ::ₘ c := by simp [ssStep, hcase]
      rw [hstep, Multiset.count_cons]
      by_cases hzx : z = x
      · subst hzx
        have hq := h.query_le_add_min z
        simp only [↓reduceIte, ssQuery, Multiset.mem_cons_self, Multiset.count_cons_self]
        rw [← hstep]
        by_cases hmem : z ∈ c
        · simp only [ssQuery, hmem, ↓reduceIte] at hq
          omega
        · have hc0 : c.count z = 0 := Multiset.count_eq_zero.2 hmem
          omega
      · have hq := h.query_le_add_min z
        simp only [↓reduceIte, ssQuery, Multiset.mem_cons, hzx, false_or,
          Multiset.count_cons_of_ne hzx]
        rw [← hstep]
        by_cases hmem : z ∈ c
        · simp only [ssQuery, hmem, ↓reduceIte] at hq
          simp only [hmem, ↓reduceIte]
          omega
        · simp only [hmem, ↓reduceIte]
          omega
    · push Not at hcase
      have hne : c.toFinset.Nonempty := Finset.card_pos.1 (by omega)
      obtain ⟨y, _, _, _, _, hcnt, _⟩ := ssStep_evict_count hcase.1 (not_lt.2 hcase.2) hne
      rw [Multiset.count_cons]
      by_cases hzx : z = x
      · subst hzx
        have hmem' : z ∈ ssStep k c z := Multiset.count_pos.1 (by rw [hcnt z]; simp)
        simp only [↓reduceIte, ssQuery, hmem', hcnt z]
        omega
      · simp only [hzx, ↓reduceIte]
        by_cases hzy : z = y
        · subst hzy
          have hnotmem' : z ∉ ssStep k c x :=
            fun hm ↦ by have := Multiset.count_pos.2 hm; rw [hcnt z] at this; simp [hzx] at this
          simp only [ssQuery, hnotmem', ↓reduceIte]
          omega
        · have hmem_iff : z ∈ ssStep k c x ↔ z ∈ c := by
            rw [← Multiset.count_pos, ← Multiset.count_pos, hcnt z]
            simp [hzx, hzy]
          by_cases hmem : z ∈ c
          · have hmem' : z ∈ ssStep k c x := hmem_iff.2 hmem
            have hq := h.query_le_add_min z
            simp only [ssQuery, hmem, ↓reduceIte] at hq
            simp only [ssQuery, hmem', ↓reduceIte, hcnt z, hzx, hzy]
            omega
          · have hnotmem' : z ∉ ssStep k c x := fun hm ↦ hmem (hmem_iff.1 hm)
            simp only [ssQuery, hnotmem', ↓reduceIte]
            omega

/-! ### Single-frame overflow tracking and suffix bounds -/

/-- One step of single-frame Space-Saving overflow tracking on an `Option α` arrival. -/
noncomputable def frameStep (k s : ℕ) (st : Multiset α × List α) (x : Option α) :
    Multiset α × List α :=
  match x with
  | none => st
  | some a =>
    let ss' := ssStep k st.1 a
    (ss', if ss'.count a % s = 0 then st.2 ++ [a] else st.2)

@[simp]
theorem frameStep_none (k s : ℕ) (st : Multiset α × List α) :
    frameStep k s st none = st := by
  rfl

@[simp]
theorem frameStep_some (k s : ℕ) (st : Multiset α × List α) (a : α) :
    frameStep k s st (some a) =
      let ss' := ssStep k st.1 a
      (ss', if ss'.count a % s = 0 then st.2 ++ [a] else st.2) := by
  rfl

/-- Run single-frame Space-Saving overflow tracking from initial state `st` across slice `l`. -/
noncomputable def frameRunFrom (k s : ℕ) (st : Multiset α × List α)
    (l : List (Option α)) : Multiset α × List α :=
  l.foldl (frameStep k s) st

/-- Run single-frame Space-Saving overflow tracking from `(0, [])` across slice `l`. -/
noncomputable def frameRun (k s : ℕ) (l : List (Option α)) : Multiset α × List α :=
  frameRunFrom k s (0, []) l

@[simp]
theorem frameRun_nil (k s : ℕ) : frameRun k s ([] : List (Option α)) = (0, []) := by
  rfl

theorem frameRun_singleton (k s : ℕ) (x : Option α) :
    frameRun k s [x] = frameStep k s (0, []) x := by
  rfl

theorem frameRun_append_singleton (k s : ℕ) (l : List (Option α)) (x : Option α) :
    frameRun k s (l ++ [x]) = frameStep k s (frameRun k s l) x := by
  simp [frameRun, frameRunFrom, List.foldl_append]

private theorem frameRunFrom_snd_eq_append (k s : ℕ) (ss : Multiset α) (ov : List α)
    (l : List (Option α)) :
    ∃ ext, (frameRunFrom k s (ss, ov) l).2 = ov ++ ext ∧
      (frameRunFrom k s (ss, []) l).2 = ext ∧
      (frameRunFrom k s (ss, ov) l).1 = (frameRunFrom k s (ss, []) l).1 := by
  induction l generalizing ss ov with
  | nil => exact ⟨[], by simp [frameRunFrom], rfl, rfl⟩
  | cons x xs ih =>
    cases x with
    | none =>
      simpa [frameRunFrom, frameStep] using ih ss ov
    | some a =>
      simp only [frameRunFrom, List.foldl_cons, frameStep]
      set ss' := ssStep k ss a
      split_ifs with hmod
      · obtain ⟨ext, h1, h2, h3⟩ := ih ss' (ov ++ [a])
        obtain ⟨ext', h1', h2', h3'⟩ := ih ss' [a]
        have heq : ext = ext' := h2.symm.trans h2'
        refine ⟨[a] ++ ext, ?_, ?_, ?_⟩
        · simpa [frameRunFrom, List.append_assoc] using h1
        · simpa [frameRunFrom, heq] using h1'
        · exact h3.trans h3'.symm
      · exact ih ss' ov

/-- Invariant maintained across a single frame of at most `k * s` ticks. -/
structure FrameInv (k s : ℕ) (l : List (Option α)) : Prop where
  /-- Space-Saving invariant on the `some`-items of `l`. -/
  ssInv : SSInv k (frameRun k s l).1 (someMultiset l)
  /-- Before an item overflows, both its counter and true count remain strictly below `s`. -/
  ov_zero : ∀ z, countItem (frameRun k s l).2 z = 0 →
    (frameRun k s l).1.count z < s ∧ countSome l z < s
  /-- Once an item overflows, it stays monitored with `ov z = c(z) / s` and error `≤ s - 1`. -/
  ov_pos : ∀ z, 0 < countItem (frameRun k s l).2 z →
    s ≤ (frameRun k s l).1.count z ∧
      countItem (frameRun k s l).2 z = (frameRun k s l).1.count z / s ∧
      countSome l z ≤ (frameRun k s l).1.count z ∧
      (frameRun k s l).1.count z ≤ countSome l z + (s - 1)

/-- Single-frame overflow invariant holds for any slice of length at most `k * s`. -/
theorem frameInv_of_length_le {k s : ℕ} (hk : 0 < k) (hs : 0 < s)
    (l : List (Option α)) (hlen : l.length ≤ k * s) :
    FrameInv k s l := by
  induction l using List.reverseRecOn with
  | nil =>
    refine ⟨ssInv_zero hk, fun z _ ↦ ⟨hs, hs⟩, fun z hpos ↦ ?_⟩
    simp [countItem] at hpos
  | append_singleton l x ih =>
    have hlt_len : l.length < k * s := by simp at hlen; omega
    have hprev := ih (Nat.le_of_lt hlt_len)
    have hss := hprev.ssInv
    have hcard_lt : Multiset.card (frameRun k s l).1 < k * s := by
      rw [hss.card_eq]
      exact (card_someMultiset_le l).trans_lt hlt_len
    have hmin_lt : ssMinCount k (frameRun k s l).1 < s := by
      have hmul := mul_ssMinCount_le_card hss.card_toFinset_le
      by_contra hge
      have : k * s ≤ k * ssMinCount k (frameRun k s l).1 := Nat.mul_le_mul_left k (by omega)
      omega
    cases x with
    | none =>
      refine ⟨?_, ?_, ?_⟩
      · rw [frameRun_append_singleton]
        simpa [frameStep, someMultiset_append_singleton] using hss
      · intro z hz
        rw [frameRun_append_singleton] at hz ⊢
        simpa [frameStep, countSome] using hprev.ov_zero z hz
      · intro z hz
        rw [frameRun_append_singleton] at hz ⊢
        simpa [frameStep, countSome] using hprev.ov_pos z hz
    | some a =>
      have hss' : SSInv k (ssStep k (frameRun k s l).1 a) (someMultiset (l ++ [some a])) := by
        rw [someMultiset_append_singleton]
        exact ssInv_step hk hss a
      refine ⟨?_, ?_, ?_⟩
      · rw [frameRun_append_singleton]
        exact hss'
      · intro z hz
        rw [frameRun_append_singleton] at hz ⊢
        simp only [frameStep] at hz ⊢
        set ss' := ssStep k (frameRun k s l).1 a
        have hov_eq : countItem (if ss'.count a % s = 0 then (frameRun k s l).2 ++ [a]
            else (frameRun k s l).2) z =
            countItem (frameRun k s l).2 z +
              if ss'.count a % s = 0 ∧ z = a then 1 else 0 := by
          split_ifs with h1 h2 h3
          · simp [countItem, List.countP_append, h2.2]
          · simp only [not_and] at h2
            simp [countItem, List.countP_append, Ne.symm (h2 h1)]
          · exact absurd h3.1 h1
          · simp
        rw [hov_eq] at hz
        have hov0 : countItem (frameRun k s l).2 z = 0 := by omega
        obtain ⟨hcnt_lt, hsome_lt⟩ := hprev.ov_zero z hov0
        have hstep_lt := ssStep_count_of_lt_s hk hss.card_toFinset_le hmin_lt a z hcnt_lt
        by_cases hza : z = a
        · subst hza
          obtain ⟨hle_s, hge_1⟩ := hstep_lt.1 rfl
          change ss'.count z ≤ s at hle_s
          change 1 ≤ ss'.count z at hge_1
          have hne_s : ss'.count z ≠ s := by
            intro heq
            have hmod0 : ss'.count z % s = 0 := by rw [heq, Nat.mod_self]
            simp [hmod0] at hz
          have hlt_s : ss'.count z < s := by omega
          have hq := hss'.count_le_query z
          rw [count_someMultiset] at hq
          have hmem' : z ∈ ss' := Multiset.count_pos.1 (by omega)
          simp only [ssQuery, hmem', ↓reduceIte] at hq
          exact ⟨hlt_s, by omega⟩
        · have hsome_eq : countSome (l ++ [some a]) z = countSome l z := by
            simp [countSome, List.countP_append, Ne.symm hza]
          rw [hsome_eq]
          exact ⟨hstep_lt.2 hza, hsome_lt⟩
      · intro z hz
        rw [frameRun_append_singleton] at hz ⊢
        simp only [frameStep] at hz ⊢
        set ss' := ssStep k (frameRun k s l).1 a
        have hov_eq : countItem (if ss'.count a % s = 0 then (frameRun k s l).2 ++ [a]
            else (frameRun k s l).2) z =
            countItem (frameRun k s l).2 z +
              if ss'.count a % s = 0 ∧ z = a then 1 else 0 := by
          split_ifs with h1 h2 h3
          · simp [countItem, List.countP_append, h2.2]
          · simp only [not_and] at h2
            simp [countItem, List.countP_append, Ne.symm (h2 h1)]
          · exact absurd h3.1 h1
          · simp
        rw [hov_eq] at hz ⊢
        by_cases hov0 : countItem (frameRun k s l).2 z = 0
        · have hza : z = a := by
            by_contra hne
            simp [hov0, hne] at hz
          subst hza
          have hmod0 : ss'.count z % s = 0 := by
            by_contra hne
            simp [hov0, hne] at hz
          obtain ⟨hcnt_lt, _⟩ := hprev.ov_zero z hov0
          obtain ⟨hle_s, hge_1⟩ := (ssStep_count_of_lt_s hk hss.card_toFinset_le hmin_lt z z
            hcnt_lt).1 rfl
          change ss'.count z ≤ s at hle_s
          change 1 ≤ ss'.count z at hge_1
          have heq_s : ss'.count z = s := by
            by_contra hne
            have : ss'.count z % s = ss'.count z := Nat.mod_eq_of_lt (by omega)
            omega
          have hsome_eq : countSome (l ++ [some z]) z = countSome l z + 1 := by
            simp [countSome, List.countP_append]
          have hq := hss'.count_le_query z
          rw [count_someMultiset] at hq
          have hmem' : z ∈ ss' := Multiset.count_pos.1 (by omega)
          simp only [ssQuery, hmem', ↓reduceIte] at hq
          rw [hov0, heq_s, hsome_eq]
          simp only [Nat.mod_self, and_self, ↓reduceIte, Nat.zero_add, Nat.div_self hs, le_refl,
            true_and]
          exact ⟨by omega, by omega⟩
        · have hov_pos : 0 < countItem (frameRun k s l).2 z := Nat.pos_of_ne_zero hov0
          obtain ⟨hs_le, hdiv, hle_cnt, hcnt_le⟩ := hprev.ov_pos z hov_pos
          have hmin_lt_cnt : ssMinCount k (frameRun k s l).1 < (frameRun k s l).1.count z := by
            omega
          have hstep_eq := ssStep_count_of_min_lt hk hss.card_toFinset_le a z hmin_lt_cnt
          by_cases hza : z = a
          · subst hza
            have hstep_succ : ss'.count z = (frameRun k s l).1.count z + 1 := by
              simpa [ss'] using hstep_eq
            have hsome_eq : countSome (l ++ [some z]) z = countSome l z + 1 := by
              simp [countSome, List.countP_append]
            rw [hstep_succ, hsome_eq, div_succ_eq hs]
            refine ⟨by omega, ?_, by omega, by omega⟩
            rw [hdiv]
            simp
          · have hstep_same : ss'.count z = (frameRun k s l).1.count z := by
              simpa [ss', hza] using hstep_eq
            have hsome_eq : countSome (l ++ [some a]) z = countSome l z := by
              simp [countSome, List.countP_append, Ne.symm hza]
            rw [hstep_same, hsome_eq]
            simp only [hza, and_false, ↓reduceIte, Nat.add_zero]
            exact ⟨hs_le, hdiv, hle_cnt, hcnt_le⟩

private theorem frame_suffix_ss_bound {k s : ℕ} (hk : 0 < k) (hs : 0 < s)
    (l₁ l₂ : List (Option α)) (hlen : (l₁ ++ l₂).length ≤ k * s) (z : α) :
    (countItem (frameRun k s l₁).2 z = 0 →
      (frameRun k s (l₁ ++ l₂)).1.count z ≤ countSome l₂ z + (s - 1)) ∧
    (0 < countItem (frameRun k s l₁).2 z →
      (frameRun k s (l₁ ++ l₂)).1.count z = (frameRun k s l₁).1.count z + countSome l₂ z) := by
  induction l₂ using List.reverseRecOn with
  | nil =>
    constructor
    · intro h0
      simp only [List.append_nil, countSome_nil, Nat.zero_add]
      have hinv := frameInv_of_length_le hk hs l₁ (by simpa using hlen)
      have := (hinv.ov_zero z h0).1
      omega
    · intro _
      simp only [List.append_nil, countSome_nil, Nat.add_zero]
  | append_singleton l₂ x ih =>
    have hlt_len : (l₁ ++ l₂).length < k * s := by
      simp only [List.length_append, List.length_cons, List.length_nil] at hlen ⊢
      omega
    obtain ⟨ih0, ihpos⟩ := ih (Nat.le_of_lt hlt_len)
    have hinv := frameInv_of_length_le hk hs (l₁ ++ l₂) (Nat.le_of_lt hlt_len)
    have hmin_lt : ssMinCount k (frameRun k s (l₁ ++ l₂)).1 < s := by
      have hmul := mul_ssMinCount_le_card hinv.ssInv.card_toFinset_le
      have hcard : Multiset.card (frameRun k s (l₁ ++ l₂)).1 < k * s := by
        rw [hinv.ssInv.card_eq]
        exact (card_someMultiset_le _).trans_lt hlt_len
      by_contra hge
      have : k * s ≤ k * ssMinCount k (frameRun k s (l₁ ++ l₂)).1 :=
        Nat.mul_le_mul_left k (by omega)
      omega
    rw [← List.append_assoc, frameRun_append_singleton]
    cases x with
    | none =>
      simpa [frameStep, countSome] using ⟨ih0, ihpos⟩
    | some a =>
      have hov_mono :
          countItem (frameRun k s l₁).2 z ≤ countItem (frameRun k s (l₁ ++ l₂)).2 z := by
        have hrun_app : frameRun k s (l₁ ++ l₂) = frameRunFrom k s (frameRun k s l₁) l₂ :=
          List.foldl_append
        rw [hrun_app]
        obtain ⟨ext, hext, _, _⟩ :=
          frameRunFrom_snd_eq_append k s (frameRun k s l₁).1 (frameRun k s l₁).2 l₂
        rw [hext, countItem_append]
        omega
      constructor
      · intro h0
        have hprev := ih0 h0
        simp only [frameStep]
        rw [countSome_append_some]
        by_cases hov2 : countItem (frameRun k s (l₁ ++ l₂)).2 z = 0
        · obtain ⟨hcnt_lt, _⟩ := hinv.ov_zero z hov2
          have hstep := ssStep_count_of_lt_s hk hinv.ssInv.card_toFinset_le hmin_lt a z hcnt_lt
          by_cases hza : z = a
          · subst hza
            have hle := (hstep.1 rfl).1
            simp only [↓reduceIte]
            omega
          · have hstep_le : (ssStep k (frameRun k s (l₁ ++ l₂)).1 a).count z ≤
                (frameRun k s (l₁ ++ l₂)).1.count z := by
              by_cases hcase : a ∈ (frameRun k s (l₁ ++ l₂)).1 ∨
                  (frameRun k s (l₁ ++ l₂)).1.toFinset.card < k
              · have hs_eq : ssStep k (frameRun k s (l₁ ++ l₂)).1 a =
                    a ::ₘ (frameRun k s (l₁ ++ l₂)).1 := by simp [ssStep, hcase]
                rw [hs_eq, Multiset.count_cons_of_ne hza]
              · push Not at hcase
                have hne : (frameRun k s (l₁ ++ l₂)).1.toFinset.Nonempty :=
                  Finset.card_pos.1 (by omega)
                obtain ⟨y, _, _, _, _, hcnt_eq, _⟩ :=
                  ssStep_evict_count hcase.1 (not_lt.2 hcase.2) hne
                rw [hcnt_eq z]
                simp only [hza, ↓reduceIte]
                split_ifs <;> omega
            simp only [hza, ↓reduceIte, Nat.add_zero]
            omega
        · obtain ⟨hs_le, _, _, _⟩ := hinv.ov_pos z (Nat.pos_of_ne_zero hov2)
          have hstep := ssStep_count_of_min_lt hk hinv.ssInv.card_toFinset_le a z (by omega)
          rw [hstep]
          split_ifs <;> omega
      · intro hpos
        have hprev := ihpos hpos
        obtain ⟨hs_le, _, _, _⟩ := hinv.ov_pos z (by omega)
        simp only [frameStep]
        rw [countSome_append_some]
        have hstep := ssStep_count_of_min_lt hk hinv.ssInv.card_toFinset_le a z (by omega)
        rw [hstep, hprev]
        split_ifs <;> omega

/-- Universal single-frame suffix bound: on any suffix `l₂` of a frame `l₁ ++ l₂` of length at
most `k * s`, the number of overflows `Δov` of `z` emitted during `l₂` approximates the true
frequency `Δcnt` of `some z` in `l₂` within `±(s - 1)` when scaled by `s`. -/
theorem frame_suffix_bounds {k s : ℕ} (hk : 0 < k) (hs : 0 < s)
    (l₁ l₂ : List (Option α)) (hlen : (l₁ ++ l₂).length ≤ k * s) (z : α) :
    let Δov := countItem (frameRun k s (l₁ ++ l₂)).2 z - countItem (frameRun k s l₁).2 z
    countSome l₂ z ≤ Δov * s + (s - 1) ∧ Δov * s ≤ countSome l₂ z + (s - 1) := by
  intro Δov
  have hinv₁ := frameInv_of_length_le hk hs l₁ (by simp at hlen; omega)
  have hinv₂ := frameInv_of_length_le hk hs (l₁ ++ l₂) hlen
  obtain ⟨hb0, hbpos⟩ := frame_suffix_ss_bound hk hs l₁ l₂ hlen z
  by_cases hov₂ : countItem (frameRun k s (l₁ ++ l₂)).2 z = 0
  · have hΔ : Δov = 0 := by simp [Δov, hov₂]
    have hlt := (hinv₂.ov_zero z hov₂).2
    have hcnt_le : countSome l₂ z ≤ countSome (l₁ ++ l₂) z := by
      simp only [countSome_append]; omega
    rw [hΔ]
    exact ⟨by omega, by omega⟩
  · obtain ⟨_, hdiv₂, hle₂, _⟩ := hinv₂.ov_pos z (Nat.pos_of_ne_zero hov₂)
    have hmod₂ := Nat.div_add_mod ((frameRun k s (l₁ ++ l₂)).1.count z) s
    have hmod₂_lt := Nat.mod_lt ((frameRun k s (l₁ ++ l₂)).1.count z) hs
    by_cases hov₁ : countItem (frameRun k s l₁).2 z = 0
    · have hΔ : Δov = (frameRun k s (l₁ ++ l₂)).1.count z / s := by
        simp [Δov, hov₁, hdiv₂]
      have hss_le := hb0 hov₁
      have hcnt_le : countSome l₂ z ≤ countSome (l₁ ++ l₂) z := by
        simp only [countSome_append]; omega
      rw [hΔ, Nat.mul_comm]
      exact ⟨by omega, by omega⟩
    · obtain ⟨_, hdiv₁, _, _⟩ := hinv₁.ov_pos z (Nat.pos_of_ne_zero hov₁)
      have hmod₁ := Nat.div_add_mod ((frameRun k s l₁).1.count z) s
      have hmod₁_lt := Nat.mod_lt ((frameRun k s l₁).1.count z) hs
      have hss_eq := hbpos (Nat.pos_of_ne_zero hov₁)
      have hΔ : Δov = (frameRun k s (l₁ ++ l₂)).1.count z / s -
          (frameRun k s l₁).1.count z / s := by
        simp [Δov, hdiv₁, hdiv₂]
      rw [hΔ, Nat.sub_mul, Nat.mul_comm _ s, Nat.mul_comm _ s]
      exact ⟨by omega, by omega⟩

end SpaceSaving

end Papers.arxiv_2409_11516
