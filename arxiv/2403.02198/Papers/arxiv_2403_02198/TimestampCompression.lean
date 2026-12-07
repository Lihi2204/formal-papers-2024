module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom Friedetzky, David C. Kutner, George B.
   Mertzios, Iain A. Stewart, Amitabh Trehan, "Payment Scheduling in the Interval Debt Model",
   arXiv:2403.02198, https://arxiv.org/abs/2403.02198, DOI:
   https://doi.org/10.1016/j.tcs.2024.115028. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import Papers.arxiv_2403_02198.Defs

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Foundations.Data.List.EraseDupsBy
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Canonical Timestamp Compression in the Interval Debt Model

Formalizes Section 2.4 (`tcs_idm.tex:437`) of *Payment Scheduling in the Interval Debt Model*:
any IDM instance `I` with `m` debts (and arbitrarily large binary-encoded timestamps) is
polynomial-time equivalent to its timestamp-compressed instance `compressIDM I` whose lifetime is
at most `2m`.

Every debt endpoint `start`, `deadline` is mapped to its 1-based rank among the distinct extremal
timestamps `distinctTimes I`. Schedules compress by summing payments over each half-open interval
`(e_{j-1}, e_j]` into slot `j`, and expand by placing slot `j`'s payment at `e_j` and `0`
elsewhere. This preserves schedule validity, non-withholding, the exact bankrupt bank set,
perfectness, and bailout admissibility across all three variants (`AoN`, `PP`, `FP`).
-/

public section

namespace Papers.arxiv_2403_02198

open Finset Turing.MultiTapeTM ComputableInPolyTime
open IDMInstance (paidBy)

/-! ### Distinct Extremal Timestamps and Order-Preserving Rank -/

/-- All start and deadline timestamps occurring in `I.debts`. -/
@[expose] def rawTimes (I : IDMInstance) : List ℕ :=
  I.debts.flatMap fun d => [d.start, d.deadline]

/-- Deduplicated list of extremal timestamps occurring in `I.debts`. -/
@[expose] def distinctTimes (I : IDMInstance) : List ℕ :=
  (rawTimes I).eraseDupsBy fun a b => decide (a = b)

/-- 1-based order rank of `t` among `ts`: number of entries `x ∈ ts` with `x ≤ t`. -/
@[expose] def timeRank (ts : List ℕ) (t : ℕ) : ℕ :=
  (ts.filter fun x => decide (x ≤ t)).length

/-- Right-merged compression slot of `t`: `slotR ts t = j` when `e_{j-1} < t ≤ e_j`. -/
@[expose] def slotR (ts : List ℕ) (t : ℕ) : ℕ :=
  (ts.filter fun x => decide (x < t)).length + 1

/-- Inverse of `timeRank` on `ts`: returns the unique `x ∈ ts` with `timeRank ts x = k` (for
`1 ≤ k ≤ ts.length`), or `0` otherwise. -/
@[expose] def expandTime (ts : List ℕ) (k : ℕ) : ℕ :=
  (ts.filter fun x => decide (timeRank ts x = k)).headD 0

/-- Timestamp-compressed IDM instance with lifetime `≤ 2 * I.debts.length`. -/
@[expose] def compressIDM (I : IDMInstance) : IDMInstance :=
  let ts := distinctTimes I
  { numNodes := I.numNodes
    debts := I.debts.map fun d =>
      { debtor := d.debtor
        creditor := d.creditor
        amount := d.amount
        start := timeRank ts d.start
        deadline := timeRank ts d.deadline }
    initAssets := I.initAssets }

theorem compressIDM_eq (I : IDMInstance) :
    compressIDM I =
      let ts := distinctTimes I
      { numNodes := I.numNodes
        debts := I.debts.map fun d =>
          { debtor := d.debtor, creditor := d.creditor, amount := d.amount,
            start := timeRank ts d.start, deadline := timeRank ts d.deadline }
        initAssets := I.initAssets } := rfl


private lemma compressIDM_debt_getElem (I : IDMInstance) (e' : Fin (compressIDM I).debts.length) :
    (compressIDM I).debts[e'] =
      { debtor := (I.debts[e'.1]'(by simpa [compressIDM] using e'.2)).debtor
        creditor := (I.debts[e'.1]'(by simpa [compressIDM] using e'.2)).creditor
        amount := (I.debts[e'.1]'(by simpa [compressIDM] using e'.2)).amount
        start := timeRank (distinctTimes I)
          (I.debts[e'.1]'(by simpa [compressIDM] using e'.2)).start
        deadline := timeRank (distinctTimes I)
          (I.debts[e'.1]'(by simpa [compressIDM] using e'.2)).deadline } :=
  List.getElem_map _

/-! ### Basic Order Properties of `distinctTimes`, `timeRank`, `slotR`, `expandTime` -/

lemma distinctTimes_nodup (I : IDMInstance) : (distinctTimes I).Nodup := by
  unfold distinctTimes
  exact List.nodup_eraseDupsBy_eq (rawTimes I)

lemma mem_distinctTimes_iff (I : IDMInstance) (t : ℕ) :
    t ∈ distinctTimes I ↔ ∃ d ∈ I.debts, t = d.start ∨ t = d.deadline := by
  have _ : I.debts = I.debts := rfl
  unfold distinctTimes rawTimes
  rw [List.mem_eraseDupsBy_eq, List.mem_flatMap]
  simp [List.mem_cons]

lemma distinctTimes_length_le (I : IDMInstance) :
    (distinctTimes I).length ≤ 2 * I.debts.length := by
  have hsub : (distinctTimes I).length ≤ (rawTimes I).length := by
    unfold distinctTimes
    exact List.Sublist.length_le (List.eraseDupsBy_sublist _)
  have hraw : (rawTimes I).length = 2 * I.debts.length := by
    unfold rawTimes
    induction I.debts with
    | nil => simp
    | cons d ds ih => simp [List.flatMap_cons, ih]; omega
  omega

private lemma filter_length_le_of_imp {l : List ℕ} {p q : ℕ → Bool}
    (h : ∀ x ∈ l, p x = true → q x = true) :
    (l.filter p).length ≤ (l.filter q).length := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.filter_cons]
    have iha := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    cases hp : p a with
    | false =>
      cases hq : q a
      · simp [iha]
      · simp; omega
    | true =>
      have hq : q a = true := h a List.mem_cons_self hp
      simp [hq, iha]

private lemma filter_length_lt_of_imp_exists {l : List ℕ} {p q : ℕ → Bool}
    (h : ∀ x ∈ l, p x = true → q x = true)
    {y : ℕ} (hy : y ∈ l) (hp : p y = false) (hq : q y = true) :
    (l.filter p).length < (l.filter q).length := by
  induction l with
  | nil => cases hy
  | cons a as ih =>
    simp only [List.filter_cons]
    rcases List.mem_cons.mp hy with rfl | has
    · simp only [hp, hq, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      have := filter_length_le_of_imp (l := as) (p := p) (q := q)
        (fun x hx => h x (List.mem_cons_of_mem _ hx))
      omega
    · have ihs := ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) has
      cases hpa : p a with
      | false =>
        cases hqa : q a
        · simp [ihs]
        · simp; omega
      | true =>
        have hqa : q a = true := h a List.mem_cons_self hpa
        simp [hqa, ihs]

lemma timeRank_pos {ts : List ℕ} {t : ℕ} (ht : t ∈ ts) : 1 ≤ timeRank ts t := by
  unfold timeRank
  have hmem : t ∈ ts.filter (fun x => decide (x ≤ t)) := by
    simp [List.mem_filter, ht]
  exact List.length_pos_of_mem hmem

lemma timeRank_le_length (ts : List ℕ) (t : ℕ) : timeRank ts t ≤ ts.length :=
  List.length_filter_le _ _

lemma timeRank_mono {ts : List ℕ} {a b : ℕ} (hab : a ≤ b) :
    timeRank ts a ≤ timeRank ts b := by
  unfold timeRank
  exact filter_length_le_of_imp fun x _ hx => by
    simp only [decide_eq_true_eq] at hx ⊢; omega

lemma timeRank_strictMono {ts : List ℕ} {a b : ℕ} (hb : b ∈ ts) (hab : a < b) :
    timeRank ts a < timeRank ts b := by
  unfold timeRank
  exact filter_length_lt_of_imp_exists
    (fun x _ hx => by simp only [decide_eq_true_eq] at hx ⊢; omega)
    hb (by simp; omega) (by simp)

lemma timeRank_le_iff {ts : List ℕ} {a b : ℕ} (ha : a ∈ ts) (_hb : b ∈ ts) :
    timeRank ts a ≤ timeRank ts b ↔ a ≤ b := by
  constructor
  · intro h
    by_contra hlt
    have : b < a := by omega
    have := timeRank_strictMono ha this
    omega
  · exact timeRank_mono

lemma timeRank_inj {ts : List ℕ} {a b : ℕ} (ha : a ∈ ts) (hb : b ∈ ts)
    (h : timeRank ts a = timeRank ts b) : a = b := by
  have h1 := (timeRank_le_iff ha hb).mp (le_of_eq h)
  have h2 := (timeRank_le_iff hb ha).mp (le_of_eq h.symm)
  omega

lemma exists_mem_timeRank_eq {ts : List ℕ} (hnd : ts.Nodup) {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ ts.length) :
    ∃ x ∈ ts, timeRank ts x = k := by
  let S : Finset ℕ := ts.toFinset
  have hcard : S.card = ts.length := List.toFinset_card_of_nodup hnd
  let ranks : Finset ℕ := S.image (timeRank ts)
  have hinj : Set.InjOn (timeRank ts) (S : Set ℕ) := by
    intro a ha b hb hab
    exact timeRank_inj (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab
  have hrcard : ranks.card = ts.length := by
    rw [Finset.card_image_of_injOn hinj, hcard]
  have hsub : ranks ⊆ Finset.Icc 1 ts.length := by
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨x, hx, rfl⟩
    rw [Finset.mem_Icc]
    exact ⟨timeRank_pos (List.mem_toFinset.mp hx), timeRank_le_length ts x⟩
  have heq : ranks = Finset.Icc 1 ts.length :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hrcard, Nat.card_Icc]; omega)
  have hk_mem : k ∈ ranks := by
    rw [heq, Finset.mem_Icc]; exact ⟨hk1, hk2⟩
  rcases Finset.mem_image.mp hk_mem with ⟨x, hx, hxk⟩
  exact ⟨x, List.mem_toFinset.mp hx, hxk⟩

lemma expandTime_mem {ts : List ℕ} (hnd : ts.Nodup) {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ ts.length) :
    expandTime ts k ∈ ts := by
  obtain ⟨x, hx, hxk⟩ := exists_mem_timeRank_eq hnd hk1 hk2
  have hne : (ts.filter fun y => decide (timeRank ts y = k)) ≠ [] := by
    intro hemp
    have : x ∈ ts.filter fun y => decide (timeRank ts y = k) := by
      simp [List.mem_filter, hx, hxk]
    rw [hemp] at this; cases this
  unfold expandTime
  cases hf : (ts.filter fun y => decide (timeRank ts y = k)) with
  | nil => exact absurd hf hne
  | cons a as =>
    have ha : a ∈ ts.filter fun y => decide (timeRank ts y = k) := hf ▸ List.mem_cons_self
    exact (List.mem_filter.mp ha).1

lemma timeRank_expandTime {ts : List ℕ} (hnd : ts.Nodup) {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ ts.length) :
    timeRank ts (expandTime ts k) = k := by
  obtain ⟨x, hx, hxk⟩ := exists_mem_timeRank_eq hnd hk1 hk2
  have hne : (ts.filter fun y => decide (timeRank ts y = k)) ≠ [] := by
    intro hemp
    have : x ∈ ts.filter fun y => decide (timeRank ts y = k) := by
      simp [List.mem_filter, hx, hxk]
    rw [hemp] at this; cases this
  unfold expandTime
  cases hf : (ts.filter fun y => decide (timeRank ts y = k)) with
  | nil => exact absurd hf hne
  | cons a as =>
    have ha : a ∈ ts.filter fun y => decide (timeRank ts y = k) := hf ▸ List.mem_cons_self
    exact of_decide_eq_true (List.mem_filter.mp ha).2

lemma expandTime_timeRank {ts : List ℕ} (hnd : ts.Nodup) {x : ℕ} (hx : x ∈ ts) :
    expandTime ts (timeRank ts x) = x := by
  have hk1 := timeRank_pos hx
  have hk2 := timeRank_le_length ts x
  exact timeRank_inj (expandTime_mem hnd hk1 hk2) hx (timeRank_expandTime hnd hk1 hk2)

lemma expandTime_le_iff {ts : List ℕ} (hnd : ts.Nodup) {j k : ℕ}
    (hj1 : 1 ≤ j) (hj2 : j ≤ ts.length) (hk1 : 1 ≤ k) (hk2 : k ≤ ts.length) :
    expandTime ts j ≤ expandTime ts k ↔ j ≤ k := by
  rw [← timeRank_le_iff (expandTime_mem hnd hj1 hj2) (expandTime_mem hnd hk1 hk2),
    timeRank_expandTime hnd hj1 hj2, timeRank_expandTime hnd hk1 hk2]

lemma slotR_le_iff {ts : List ℕ} (hnd : ts.Nodup) {t j : ℕ}
    (hj1 : 1 ≤ j) (hj2 : j ≤ ts.length) :
    slotR ts t ≤ j ↔ t ≤ expandTime ts j := by
  set ej := expandTime ts j
  have hej_mem : ej ∈ ts := expandTime_mem hnd hj1 hj2
  have hej_rank : timeRank ts ej = j := timeRank_expandTime hnd hj1 hj2
  unfold slotR
  constructor
  · intro h
    by_contra hgt
    have hlt : ej < t := by omega
    have hle : (ts.filter fun x => decide (x ≤ ej)).length ≤
        (ts.filter fun x => decide (x < t)).length :=
      filter_length_le_of_imp fun x _ hx => by
        simp only [decide_eq_true_eq] at hx ⊢; omega
    have : timeRank ts ej = (ts.filter fun x => decide (x ≤ ej)).length := rfl
    omega
  · intro hle
    have hlt : (ts.filter fun x => decide (x < t)).length <
        (ts.filter fun x => decide (x ≤ ej)).length :=
      filter_length_lt_of_imp_exists
        (fun x _ hx => by simp only [decide_eq_true_eq] at hx ⊢; omega)
        hej_mem (by simp; omega) (by simp)
    have : timeRank ts ej = (ts.filter fun x => decide (x ≤ ej)).length := rfl
    omega

lemma slotR_eq_timeRank_of_mem {ts : List ℕ} (hnd : ts.Nodup) {x : ℕ} (hx : x ∈ ts) :
    slotR ts x = timeRank ts x := by
  have hk1 := timeRank_pos hx
  have hk2 := timeRank_le_length ts x
  have h1 : slotR ts x ≤ timeRank ts x :=
    (slotR_le_iff hnd hk1 hk2).mpr (by rw [expandTime_timeRank hnd hx])
  have h2 : timeRank ts x ≤ slotR ts x := by
    by_cases hgt : 1 < timeRank ts x
    · by_contra hlt
      have hle' : slotR ts x ≤ timeRank ts x - 1 := by omega
      have hxle := (slotR_le_iff hnd (by omega) (by omega)).mp hle'
      have hrank := timeRank_mono (ts := ts) hxle
      rw [timeRank_expandTime hnd (by omega) (by omega)] at hrank
      omega
    · unfold slotR; omega
  omega

/-! ### Well-Formedness and Lifetime of `compressIDM` -/

lemma lifetime_mem_distinctTimes {I : IDMInstance} (hne : I.debts ≠ []) :
    I.lifetime ∈ distinctTimes I := by
  have hex : ∃ d ∈ I.debts, d.deadline = I.lifetime := by
    suffices ∀ (l : List Debt) (init : ℕ),
        (l.foldl (fun acc d => max acc d.deadline) init = init) ∨
        ∃ d ∈ l, d.deadline = l.foldl (fun acc d => max acc d.deadline) init by
      rcases this I.debts 0 with h0 | ⟨d, hd, hdeq⟩
      · cases h : I.debts with
        | nil => exact absurd h hne
        | cons d ds =>
          have hdmem : d ∈ I.debts := h ▸ List.mem_cons_self
          have hle := I.le_lifetime_of_mem hdmem
          have hl0 : I.lifetime = 0 := h0
          exact ⟨d, List.mem_cons_self, by omega⟩
      · exact ⟨d, hd, hdeq⟩
    intro l
    induction l with
    | nil => intro init; left; rfl
    | cons d ds ih =>
      intro init
      simp only [List.foldl_cons]
      rcases ih (max init d.deadline) with hmax | ⟨x, hx, hxeq⟩
      · rcases le_total init d.deadline with hle | hle
        · right; exact ⟨d, List.mem_cons_self, by rw [hmax, max_eq_right hle]⟩
        · left; rw [hmax, max_eq_left hle]
      · right; exact ⟨x, List.mem_cons_of_mem _ hx, hxeq⟩
  obtain ⟨d, hd, hdeq⟩ := hex
  exact (mem_distinctTimes_iff I I.lifetime).mpr ⟨d, hd, Or.inr hdeq.symm⟩

lemma compressIDM_lifetime_eq (I : IDMInstance) (hI : I.IsWellFormed) :
    (compressIDM I).lifetime = (distinctTimes I).length := by
  by_cases hne : I.debts = []
  · simp [compressIDM, distinctTimes, rawTimes, IDMInstance.lifetime_eq, hne]
  · apply le_antisymm
    · apply IDMInstance.lifetime_le_of_forall
      intro d' hd'
      simp only [compressIDM, List.mem_map] at hd'
      rcases hd' with ⟨d, _, rfl⟩
      exact timeRank_le_length _ _
    · have hTmem : I.lifetime ∈ distinctTimes I := lifetime_mem_distinctTimes hne
      obtain ⟨d, hd, hdeq⟩ := (mem_distinctTimes_iff I I.lifetime).mp hTmem
      have hd_dead : d.deadline = I.lifetime := by
        have hle1 : d.deadline ≤ I.lifetime := I.le_lifetime_of_mem hd
        have hle2 : d.start ≤ d.deadline := (hI.2 d hd).2.2.2.2
        rcases hdeq with h | h <;> omega
      have hrank : timeRank (distinctTimes I) I.lifetime = (distinctTimes I).length := by
        unfold timeRank
        rw [List.filter_eq_self.mpr]
        intro x hx
        rw [decide_eq_true_eq]
        obtain ⟨d', hd', hdx⟩ := (mem_distinctTimes_iff I x).mp hx
        have h1 := I.le_lifetime_of_mem hd'
        have h2 := (hI.2 d' hd').2.2.2.2
        rcases hdx with rfl | rfl <;> omega
      have hd'_mem : Debt.mk d.debtor d.creditor d.amount
          (timeRank (distinctTimes I) d.start)
          (timeRank (distinctTimes I) d.deadline) ∈ (compressIDM I).debts :=
        List.mem_map.mpr ⟨d, hd, rfl⟩
      have := (compressIDM I).le_lifetime_of_mem hd'_mem
      simpa [hd_dead, hrank] using this

lemma compressIDM_lifetime_le (I : IDMInstance) (hI : I.IsWellFormed) :
    (compressIDM I).lifetime ≤ 2 * I.debts.length := by
  rw [compressIDM_lifetime_eq I hI]
  exact distinctTimes_length_le I

lemma compressIDM_isWellFormed (I : IDMInstance) (hI : I.IsWellFormed) :
    (compressIDM I).IsWellFormed := by
  refine ⟨hI.1, ?_⟩
  intro d' hd'
  simp only [compressIDM, List.mem_map] at hd'
  rcases hd' with ⟨d, hd, rfl⟩
  have h := hI.2 d hd
  have hs : d.start ∈ distinctTimes I := (mem_distinctTimes_iff I d.start).mpr ⟨d, hd, Or.inl rfl⟩
  exact ⟨h.1, h.2.1, h.2.2.1, timeRank_pos hs, timeRank_mono h.2.2.2.2⟩

lemma expandTime_lifetime_eq {I : IDMInstance} (hI : I.IsWellFormed) (hne : I.debts ≠ []) :
    expandTime (distinctTimes I) (distinctTimes I).length = I.lifetime := by
  have hTmem := lifetime_mem_distinctTimes hne
  have hrank : timeRank (distinctTimes I) I.lifetime = (distinctTimes I).length := by
    unfold timeRank
    rw [List.filter_eq_self.mpr]
    intro x hx
    rw [decide_eq_true_eq]
    obtain ⟨d', hd', hdx⟩ := (mem_distinctTimes_iff I x).mp hx
    have h1 := I.le_lifetime_of_mem hd'
    have h2 := (hI.2 d' hd').2.2.2.2
    rcases hdx with rfl | rfl <;> omega
  rw [← hrank]
  exact expandTime_timeRank (distinctTimes_nodup I) hTmem

/-! ### Schedule Compression and Expansion -/

/-- Compress a schedule `σ` on `I` to `compressIDM I` by summing payments over each slot
`{t ∈ [1, T] | slotR (distinctTimes I) t = k}`. -/
@[expose] def compressSchedule (I : IDMInstance) (σ : Schedule) : Schedule :=
  fun e k =>
    ∑ t ∈ (Finset.Icc 1 I.lifetime).filter (fun t => slotR (distinctTimes I) t = k), σ e t

/-- Expand a schedule `σ'` on `compressIDM I` back to `I` by placing slot `k`'s payment at
`expandTime (distinctTimes I) k` (equivalently at `t ∈ distinctTimes I` with rank `k`) and `0`
elsewhere. -/
@[expose] def expandSchedule (I : IDMInstance) (σ' : Schedule) : Schedule :=
  fun e t =>
    if t ∈ distinctTimes I then σ' e (timeRank (distinctTimes I) t) else 0

lemma paidBy_compressSchedule {I : IDMInstance} (hI : I.IsWellFormed) (hne : I.debts ≠ [])
    (σ : Schedule) (e j : ℕ) (hj1 : 1 ≤ j) (hj2 : j ≤ (distinctTimes I).length) :
    paidBy (compressSchedule I σ) e j =
      paidBy σ e (expandTime (distinctTimes I) j) := by
  set ts := distinctTimes I
  have hnd : ts.Nodup := distinctTimes_nodup I
  unfold paidBy compressSchedule
  rw [← Finset.sum_biUnion]
  · congr 1
    ext t
    simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter]
    constructor
    · rintro ⟨k, ⟨hk1, hkj⟩, ⟨ht1, _⟩, hslot⟩
      have hle : slotR ts t ≤ j := hslot ▸ hkj
      exact ⟨ht1, (slotR_le_iff hnd hj1 hj2).mp hle⟩
    · rintro ⟨ht1, htej⟩
      have hle : slotR ts t ≤ j := (slotR_le_iff hnd hj1 hj2).mpr htej
      have hej_le_T : expandTime ts j ≤ I.lifetime := by
        rw [← expandTime_lifetime_eq hI hne]
        exact (expandTime_le_iff hnd hj1 hj2 (by omega) le_rfl).mpr hj2
      refine ⟨slotR ts t, ⟨by unfold slotR; omega, hle⟩, ⟨ht1, htej.trans hej_le_T⟩, rfl⟩
  · intro k₁ _ k₂ _ hne'
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    simp only [Finset.mem_filter] at ht1 ht2
    exact hne' (ht1.2.symm.trans ht2.2)

lemma cashWithBailout_compressSchedule {I : IDMInstance} (hI : I.IsWellFormed) (hne : I.debts ≠ [])
    (B : ℕ → ℚ) (σ : Schedule) (v j : ℕ) (hj1 : 1 ≤ j) (hj2 : j ≤ (distinctTimes I).length) :
    (compressIDM I).cashWithBailout B (compressSchedule I σ) v j =
      I.cashWithBailout B σ v (expandTime (distinctTimes I) j) := by
  have hsum : ∀ (J : IDMInstance) (τ : Schedule) (t : ℕ),
      J.cashWithBailout B τ v t =
        (J.initAsset v : ℚ) + B v +
        (∑ e : Fin J.debts.length, if J.debts[e].creditor = v then paidBy τ e.1 t else 0) -
        (∑ e : Fin J.debts.length, if J.debts[e].debtor = v then paidBy τ e.1 t else 0) := by
    intro J τ t
    dsimp only [IDMInstance.cashWithBailout_eq, IDMInstance.incoming_eq, IDMInstance.outgoing_eq,
      paidBy]
    have hswap : ∀ f : Fin J.debts.length → Prop, [DecidablePred f] →
        (∑ k ∈ Finset.Icc 1 t, ∑ e : Fin J.debts.length, if f e then τ e.1 k else 0) =
        ∑ e : Fin J.debts.length, if f e then ∑ k ∈ Finset.Icc 1 t, τ e.1 k else 0 := by
      intro f _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro e _
      by_cases hf : f e <;> simp [hf]
    rw [Finset.sum_sub_distrib, hswap (fun e => J.debts[e].creditor = v),
      hswap (fun e => J.debts[e].debtor = v)]
    ring
  rw [hsum (compressIDM I) (compressSchedule I σ) j, hsum I σ (expandTime (distinctTimes I) j)]
  have hlen : (compressIDM I).debts.length = I.debts.length := List.length_map _
  have hinit : (compressIDM I).initAsset v = I.initAsset v := rfl
  rw [hinit]
  have hcred :
      (∑ e : Fin (compressIDM I).debts.length,
        if (compressIDM I).debts[e].creditor = v then
          paidBy (compressSchedule I σ) e.1 j else 0) =
      ∑ e : Fin I.debts.length,
        if I.debts[e].creditor = v then
          paidBy σ e.1 (expandTime (distinctTimes I) j) else 0 := by
    refine Fintype.sum_equiv (finCongr hlen) _ _ fun e => ?_
    have hcr : (compressIDM I).debts[e].creditor = I.debts[(finCongr hlen) e].creditor := by
      rw [compressIDM_debt_getElem]; rfl
    rw [hcr, paidBy_compressSchedule hI hne σ e.1 j hj1 hj2]; rfl
  have hdeb :
      (∑ e : Fin (compressIDM I).debts.length,
        if (compressIDM I).debts[e].debtor = v then
          paidBy (compressSchedule I σ) e.1 j else 0) =
      ∑ e : Fin I.debts.length,
        if I.debts[e].debtor = v then
          paidBy σ e.1 (expandTime (distinctTimes I) j) else 0 := by
    refine Fintype.sum_equiv (finCongr hlen) _ _ fun e => ?_
    have hdb : (compressIDM I).debts[e].debtor = I.debts[(finCongr hlen) e].debtor := by
      rw [compressIDM_debt_getElem]; rfl
    rw [hdb, paidBy_compressSchedule hI hne σ e.1 j hj1 hj2]; rfl
  rw [hcred, hdeb]

lemma compressSchedule_isValid {I : IDMInstance} (hI : I.IsWellFormed)
    {variant : PaymentVariant} {B : ℕ → ℚ} {σ : Schedule}
    (hvalid : I.IsValidScheduleWithBailout variant B σ) :
    (compressIDM I).IsValidScheduleWithBailout variant B (compressSchedule I σ) := by
  by_cases hne : I.debts = []
  · have hcomp : compressIDM I = I := by ext <;> simp [compressIDM, hne]
    rw [hcomp]
    have hT0 : I.lifetime = 0 := by simp [IDMInstance.lifetime_eq, hne]
    have hno : ∀ e : Fin I.debts.length, False := fun e => by have := e.2; simp [hne] at this
    refine ⟨fun e => (hno e).elim, ?_, fun e => (hno e).elim,
      fun e => (hno e).elim, fun v _ t hw => by have := hw.1; have := hw.2.1; omega⟩
    intro v hv t ht
    have ht0 : t = 0 := by omega
    subst ht0
    simpa [IDMInstance.cashWithBailout_zero] using hvalid.2.1 v hv 0 (Nat.zero_le _)
  · set ts := distinctTimes I
    have hnd : ts.Nodup := distinctTimes_nodup I
    have hT' : (compressIDM I).lifetime = ts.length := compressIDM_lifetime_eq I hI
    have hKpos : 1 ≤ ts.length := by
      have := lifetime_mem_distinctTimes hne
      exact List.length_pos_of_mem this
    have hlen : (compressIDM I).debts.length = I.debts.length := List.length_map _
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · -- MeetsVariant
      intro e' k hk1 hk2
      rw [hT'] at hk2
      let e : Fin I.debts.length := ⟨e'.1, hlen ▸ e'.2⟩
      have hdeq : (compressIDM I).debts[e'].amount = I.debts[e].amount := by
        rw [compressIDM_debt_getElem]; rfl
      cases variant with
      | AoN =>
        rw [hdeq]
        set S := (Finset.Icc 1 I.lifetime).filter (fun t => slotR ts t = k)
        by_cases hall0 : ∀ t ∈ S, σ e'.1 t = 0
        · left; exact Finset.sum_eq_zero hall0
        · push Not at hall0
          obtain ⟨t₀, ht₀S, ht₀ne⟩ := hall0
          have ht₀Icc := (Finset.mem_filter.mp ht₀S).1
          have ht₀1 := (Finset.mem_Icc.mp ht₀Icc).1
          have ht₀2 := (Finset.mem_Icc.mp ht₀Icc).2
          have hval : σ e'.1 t₀ = (I.debts[e].amount : ℚ) := by
            rcases hvalid.1 e t₀ ht₀1 ht₀2 with h0 | ha
            · exact absurd h0 ht₀ne
            · exact ha
          have hother0 : ∀ t ∈ S, t ≠ t₀ → σ e'.1 t = 0 := by
            intro t htS htne
            have htIcc := (Finset.mem_filter.mp htS).1
            have ht1 := (Finset.mem_Icc.mp htIcc).1
            have ht2 := (Finset.mem_Icc.mp htIcc).2
            rcases hvalid.1 e t ht1 ht2 with h0 | ha
            · exact h0
            · exfalso
              have htot := hvalid.2.2.1 e
              have hsub : ({t₀, t} : Finset ℕ) ⊆ Finset.Icc 1 I.lifetime := by
                intro x hx
                simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl <;> assumption
              have hsum2 : ∑ τ ∈ ({t₀, t} : Finset ℕ), σ e.1 τ ≤ I.totalPaid σ e.1 :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub fun τ hτ _ =>
                  hvalid.1.nonneg e (Finset.mem_Icc.mp hτ).1 (Finset.mem_Icc.mp hτ).2
              rw [Finset.sum_pair htne.symm, hval, ha] at hsum2
              have hpos : (1 : ℚ) ≤ (I.debts[e].amount : ℚ) := by
                exact_mod_cast (hI.2 I.debts[e] (List.getElem_mem e.2)).2.2.1
              linarith
          right
          unfold compressSchedule
          rw [Finset.sum_eq_single t₀ hother0 (fun h => absurd ht₀S h)]
          exact hval
      | PP =>
        have hnat : ∀ t ∈ (Finset.Icc 1 I.lifetime).filter (fun t => slotR ts t = k),
            ∃ n : ℕ, σ e'.1 t = (n : ℚ) := by
          intro t ht
          have hIcc := (Finset.mem_filter.mp ht).1
          exact hvalid.1 e t (Finset.mem_Icc.mp hIcc).1 (Finset.mem_Icc.mp hIcc).2
        choose f hf using hnat
        refine ⟨∑ t ∈ ((Finset.Icc 1 I.lifetime).filter (fun t => slotR ts t = k)).attach,
          f t.1 t.2, ?_⟩
        unfold compressSchedule
        rw [Nat.cast_sum, ← Finset.sum_attach]
        exact Finset.sum_congr rfl fun t _ => hf t.1 t.2
      | FP =>
        unfold compressSchedule
        exact Finset.sum_nonneg fun t ht => by
          have hIcc := (Finset.mem_filter.mp ht).1
          exact hvalid.1.nonneg e (Finset.mem_Icc.mp hIcc).1 (Finset.mem_Icc.mp hIcc).2
    · -- Nonneg cash
      intro v hv k hk
      rw [hT'] at hk
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · simpa [IDMInstance.cashWithBailout_zero, compressIDM, IDMInstance.initAsset_eq] using
          hvalid.2.1 v hv 0 (Nat.zero_le _)
      · rw [cashWithBailout_compressSchedule hI hne B σ v k hkpos hk]
        have hek_le : expandTime ts k ≤ I.lifetime := by
          rw [← expandTime_lifetime_eq hI hne]
          exact (expandTime_le_iff hnd hkpos hk hKpos le_rfl).mpr hk
        exact hvalid.2.1 v hv _ hek_le
    · -- Total paid ≤ amount
      intro e'
      let e : Fin I.debts.length := ⟨e'.1, hlen ▸ e'.2⟩
      have hdeq : (compressIDM I).debts[e'].amount = I.debts[e].amount := by
        rw [compressIDM_debt_getElem]; rfl
      dsimp only [IDMInstance.totalPaid_eq]
      rw [hT', paidBy_compressSchedule hI hne σ e'.1 ts.length hKpos le_rfl,
        expandTime_lifetime_eq hI hne, hdeq]
      exact hvalid.2.2.1 e
    · -- Zero before start
      intro e' k hk1 hlt
      let e : Fin I.debts.length := ⟨e'.1, hlen ▸ e'.2⟩
      have hstart : (compressIDM I).debts[e'].start = timeRank ts I.debts[e].start := by
        rw [compressIDM_debt_getElem]; rfl
      rw [hstart] at hlt
      have hs_mem : I.debts[e].start ∈ ts :=
        (mem_distinctTimes_iff I _).mpr ⟨I.debts[e], List.getElem_mem e.2, Or.inl rfl⟩
      have hk_le : k ≤ ts.length := hlt.le.trans (timeRank_le_length ts _)
      have hek_lt : expandTime ts k < I.debts[e].start := by
        by_contra hge
        have hle : I.debts[e].start ≤ expandTime ts k := by omega
        have := timeRank_mono (ts := ts) hle
        rw [timeRank_expandTime hnd hk1 hk_le] at this
        omega
      unfold compressSchedule
      apply Finset.sum_eq_zero
      intro t ht
      simp only [Finset.mem_filter, Finset.mem_Icc] at ht
      have ht_le : t ≤ expandTime ts k := (slotR_le_iff hnd hk1 hk_le).mp (le_of_eq ht.2)
      exact hvalid.2.2.2.1 e t ht.1.1 (lt_of_le_of_lt ht_le hek_lt)
    · -- Non-withholding
      intro v hv k ⟨hk1, hk2, e', hdeb', ⟨hdle', _, hpaid'⟩, hcash'⟩
      rw [hT'] at hk2
      let e : Fin I.debts.length := ⟨e'.1, hlen ▸ e'.2⟩
      have he_deb : I.debts[e].debtor = v := by
        have h : (compressIDM I).debts[e'].debtor = I.debts[e].debtor := by
          rw [compressIDM_debt_getElem]; rfl
        exact h.symm.trans hdeb'
      have he_amt : (compressIDM I).debts[e'].amount = I.debts[e].amount := by
        rw [compressIDM_debt_getElem]; rfl
      have hd_mem : I.debts[e].deadline ∈ ts :=
        (mem_distinctTimes_iff I _).mpr ⟨I.debts[e], List.getElem_mem e.2, Or.inr rfl⟩
      have hdead_le : I.debts[e].deadline ≤ expandTime ts k := by
        have hdead_eq : (compressIDM I).debts[e'].deadline = timeRank ts I.debts[e].deadline := by
          rw [compressIDM_debt_getElem]; rfl
        have h1 : timeRank ts I.debts[e].deadline ≤ k := hdead_eq ▸ hdle'
        rw [← expandTime_timeRank hnd hd_mem]
        exact (expandTime_le_iff hnd (timeRank_pos hd_mem) (timeRank_le_length ts _)
          hk1 hk2).mpr h1
      have hek_le_T : expandTime ts k ≤ I.lifetime := by
        rw [← expandTime_lifetime_eq hI hne]
        exact (expandTime_le_iff hnd hk1 hk2 hKpos le_rfl).mpr hk2
      have hek_pos : 1 ≤ expandTime ts k := by
        have := (hI.2 I.debts[e] (List.getElem_mem e.2)).2.2.2.1
        have := (hI.2 I.debts[e] (List.getElem_mem e.2)).2.2.2.2
        omega
      rw [paidBy_compressSchedule hI hne σ e'.1 k hk1 hk2, he_amt] at hpaid'
      rw [cashWithBailout_compressSchedule hI hne B σ v k hk1 hk2] at hcash'
      refine hvalid.2.2.2.2 v hv (expandTime ts k) ⟨hek_pos, hek_le_T, e, he_deb,
        ⟨hdead_le, hek_le_T, hpaid'⟩, ?_⟩
      cases variant with
      | AoN => rw [he_amt] at hcash'; exact hcash'
      | PP => exact hcash'
      | FP => exact hcash'

/-! ### Exact Expansion Lemmas under `I.IsWellFormed` -/

lemma distinctTimes_pos {I : IDMInstance} (hI : I.IsWellFormed) {x : ℕ}
    (hx : x ∈ distinctTimes I) : 1 ≤ x := by
  obtain ⟨d, hd, rfl | rfl⟩ := (mem_distinctTimes_iff I x).mp hx
  · exact (hI.2 d hd).2.2.2.1
  · have h := hI.2 d hd; omega

lemma paidBy_expandSchedule_wf {I : IDMInstance} (hI : I.IsWellFormed) (σ' : Schedule) (e t : ℕ) :
    paidBy (expandSchedule I σ') e t = paidBy σ' e (timeRank (distinctTimes I) t) := by
  set ts := distinctTimes I
  have hnd : ts.Nodup := distinctTimes_nodup I
  unfold paidBy expandSchedule
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun τ _ => timeRank ts τ) ?_ ?_ ?_ ?_
  · intro τ hτ
    simp only [Finset.mem_filter, Finset.mem_Icc] at hτ ⊢
    exact ⟨timeRank_pos hτ.2, timeRank_mono hτ.1.2⟩
  · intro τ₁ hτ₁ τ₂ hτ₂ heq
    simp only [Finset.mem_filter] at hτ₁ hτ₂
    exact timeRank_inj hτ₁.2 hτ₂.2 heq
  · intro k hk
    simp only [Finset.mem_Icc] at hk
    have hk_le : k ≤ ts.length := hk.2.trans (timeRank_le_length ts t)
    refine ⟨expandTime ts k, ?_, timeRank_expandTime hnd hk.1 hk_le⟩
    simp only [Finset.mem_filter, Finset.mem_Icc]
    have hmem := expandTime_mem hnd hk.1 hk_le
    refine ⟨⟨distinctTimes_pos hI hmem, ?_⟩, hmem⟩
    by_contra hgt
    have hlt : t < expandTime ts k := by omega
    have hrank := timeRank_strictMono hmem hlt
    rw [timeRank_expandTime hnd hk.1 hk_le] at hrank
    omega
  · intro _ _; rfl

lemma cashWithBailout_expandSchedule {I : IDMInstance} (hI : I.IsWellFormed)
    (B : ℕ → ℚ) (σ' : Schedule) (v t : ℕ) :
    I.cashWithBailout B (expandSchedule I σ') v t =
      (compressIDM I).cashWithBailout B σ' v (timeRank (distinctTimes I) t) := by
  have hsum : ∀ (J : IDMInstance) (τ : Schedule) (k : ℕ),
      J.cashWithBailout B τ v k =
        (J.initAsset v : ℚ) + B v +
        (∑ e : Fin J.debts.length, if J.debts[e].creditor = v then paidBy τ e.1 k else 0) -
        (∑ e : Fin J.debts.length, if J.debts[e].debtor = v then paidBy τ e.1 k else 0) := by
    intro J τ k
    dsimp only [IDMInstance.cashWithBailout_eq, IDMInstance.incoming_eq, IDMInstance.outgoing_eq,
      paidBy]
    have hswap : ∀ f : Fin J.debts.length → Prop, [DecidablePred f] →
        (∑ j ∈ Finset.Icc 1 k, ∑ e : Fin J.debts.length, if f e then τ e.1 j else 0) =
        ∑ e : Fin J.debts.length, if f e then ∑ j ∈ Finset.Icc 1 k, τ e.1 j else 0 := by
      intro f _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro e _
      by_cases hf : f e <;> simp [hf]
    rw [Finset.sum_sub_distrib, hswap (fun e => J.debts[e].creditor = v),
      hswap (fun e => J.debts[e].debtor = v)]
    ring
  rw [hsum I (expandSchedule I σ') t,
    hsum (compressIDM I) σ' (timeRank (distinctTimes I) t)]
  have hlen : (compressIDM I).debts.length = I.debts.length := List.length_map _
  have hinit : (compressIDM I).initAsset v = I.initAsset v := rfl
  rw [hinit]
  have hcred :
      (∑ e : Fin I.debts.length,
        if I.debts[e].creditor = v then paidBy (expandSchedule I σ') e.1 t else 0) =
      ∑ e : Fin (compressIDM I).debts.length,
        if (compressIDM I).debts[e].creditor = v then
          paidBy σ' e.1 (timeRank (distinctTimes I) t) else 0 := by
    refine Fintype.sum_equiv (finCongr hlen.symm) _ _ fun e => ?_
    have hcr : (compressIDM I).debts[(finCongr hlen.symm) e].creditor = I.debts[e].creditor := by
      rw [compressIDM_debt_getElem]; rfl
    rw [hcr, paidBy_expandSchedule_wf hI σ' e.1 t]; rfl
  have hdeb :
      (∑ e : Fin I.debts.length,
        if I.debts[e].debtor = v then paidBy (expandSchedule I σ') e.1 t else 0) =
      ∑ e : Fin (compressIDM I).debts.length,
        if (compressIDM I).debts[e].debtor = v then
          paidBy σ' e.1 (timeRank (distinctTimes I) t) else 0 := by
    refine Fintype.sum_equiv (finCongr hlen.symm) _ _ fun e => ?_
    have hdb : (compressIDM I).debts[(finCongr hlen.symm) e].debtor = I.debts[e].debtor := by
      rw [compressIDM_debt_getElem]; rfl
    rw [hdb, paidBy_expandSchedule_wf hI σ' e.1 t]; rfl
  rw [hcred, hdeb]

lemma expandSchedule_isValid {I : IDMInstance} (hI : I.IsWellFormed)
    {variant : PaymentVariant} {B : ℕ → ℚ} {σ' : Schedule}
    (hvalid : (compressIDM I).IsValidScheduleWithBailout variant B σ') :
    I.IsValidScheduleWithBailout variant B (expandSchedule I σ') := by
  set ts := distinctTimes I
  have hT' : (compressIDM I).lifetime = ts.length := compressIDM_lifetime_eq I hI
  have hlen : (compressIDM I).debts.length = I.debts.length := List.length_map _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- MeetsVariant
    intro e t _ _
    let e' : Fin (compressIDM I).debts.length := ⟨e.1, hlen.symm ▸ e.2⟩
    have hdeq : (compressIDM I).debts[e'].amount = I.debts[e].amount := by
      rw [compressIDM_debt_getElem]; rfl
    unfold expandSchedule
    split_ifs with ht
    · have hr1 := timeRank_pos ht
      have hr2 : timeRank ts t ≤ (compressIDM I).lifetime := hT' ▸ timeRank_le_length ts t
      have hv := hvalid.1 e' (timeRank ts t) hr1 hr2
      cases variant with
      | AoN => rw [hdeq] at hv; exact hv
      | PP => exact hv
      | FP => exact hv
    · cases variant with
      | AoN => left; rfl
      | PP => exact ⟨0, by simp⟩
      | FP => exact le_rfl
  · -- Nonneg cash
    intro v hv t _
    rw [cashWithBailout_expandSchedule hI B σ' v t]
    exact hvalid.2.1 v hv _ (hT' ▸ timeRank_le_length ts t)
  · -- Total paid ≤ amount
    intro e
    let e' : Fin (compressIDM I).debts.length := ⟨e.1, hlen.symm ▸ e.2⟩
    dsimp only [IDMInstance.totalPaid_eq]
    rw [paidBy_expandSchedule_wf hI σ' e.1 I.lifetime]
    have hle : timeRank ts I.lifetime ≤ (compressIDM I).lifetime :=
      hT' ▸ timeRank_le_length ts I.lifetime
    have hmono := IDMInstance.paidBy_mono hvalid.1 e' hle le_rfl
    have htot := hvalid.2.2.1 e'
    have hdeq : (compressIDM I).debts[e'].amount = I.debts[e].amount := by
      rw [compressIDM_debt_getElem]; rfl
    have hle' := hmono.trans htot
    rw [hdeq] at hle'
    exact hle'
  · -- Zero before start
    intro e t _ hlt
    let e' : Fin (compressIDM I).debts.length := ⟨e.1, hlen.symm ▸ e.2⟩
    unfold expandSchedule
    split_ifs with ht
    · have hs_mem : I.debts[e].start ∈ ts :=
        (mem_distinctTimes_iff I _).mpr ⟨I.debts[e], List.getElem_mem e.2, Or.inl rfl⟩
      have hrl : timeRank ts t < timeRank ts I.debts[e].start :=
        timeRank_strictMono hs_mem hlt
      have hstart : (compressIDM I).debts[e'].start = timeRank ts I.debts[e].start := by
        rw [compressIDM_debt_getElem]; rfl
      exact hvalid.2.2.2.1 e' (timeRank ts t) (timeRank_pos ht) (hstart.symm ▸ hrl)
    · rfl
  · -- Non-withholding
    intro v hv t ⟨_, _, e, hdeb, ⟨hdle, _, hpaid⟩, hcash⟩
    let e' : Fin (compressIDM I).debts.length := ⟨e.1, hlen.symm ▸ e.2⟩
    have he'_deb : (compressIDM I).debts[e'].debtor = v := by
      have h : (compressIDM I).debts[e'].debtor = I.debts[e].debtor := by
        rw [compressIDM_debt_getElem]; rfl
      exact h.trans hdeb
    have he'_amt : (compressIDM I).debts[e'].amount = I.debts[e].amount := by
      rw [compressIDM_debt_getElem]; rfl
    have he'_dead : (compressIDM I).debts[e'].deadline = timeRank ts I.debts[e].deadline := by
      rw [compressIDM_debt_getElem]; rfl
    have hd_mem : I.debts[e].deadline ∈ ts :=
      (mem_distinctTimes_iff I _).mpr ⟨I.debts[e], List.getElem_mem e.2, Or.inr rfl⟩
    have hr_ge : timeRank ts I.debts[e].deadline ≤ timeRank ts t := timeRank_mono hdle
    have hr1 : 1 ≤ timeRank ts t := (timeRank_pos hd_mem).trans hr_ge
    have hr2 : timeRank ts t ≤ (compressIDM I).lifetime := hT' ▸ timeRank_le_length ts t
    rw [paidBy_expandSchedule_wf hI σ' e.1 t] at hpaid
    rw [cashWithBailout_expandSchedule hI B σ' v t] at hcash
    refine hvalid.2.2.2.2 v hv (timeRank ts t) ⟨hr1, hr2, e', he'_deb,
      ⟨he'_dead.symm ▸ hr_ge, hr2, by rw [he'_amt]; exact hpaid⟩, ?_⟩
    cases variant with
    | AoN => rw [he'_amt]; exact hcash
    | PP => exact hcash
    | FP => exact hcash

/-! ### Exact Bankruptcy and Decision-Problem Preservation -/

lemma isBankrupt_compressSchedule_iff {I : IDMInstance} (hI : I.IsWellFormed)
    {variant : PaymentVariant} {B : ℕ → ℚ} {σ : Schedule}
    (hvalid : I.IsValidScheduleWithBailout variant B σ) (v : ℕ) :
    (compressIDM I).IsBankrupt (compressSchedule I σ) v ↔ I.IsBankrupt σ v := by
  by_cases hne : I.debts = []
  · simp [compressIDM, IDMInstance.IsBankrupt_eq, IDMInstance.IsBankruptAt_eq, hne]
  · set ts := distinctTimes I
    have hnd : ts.Nodup := distinctTimes_nodup I
    have hT' : (compressIDM I).lifetime = ts.length := compressIDM_lifetime_eq I hI
    have hlen : (compressIDM I).debts.length = I.debts.length := List.length_map _
    constructor
    · rintro ⟨k, e', hdeb', hdle', hkT', hpaid'⟩
      let e : Fin I.debts.length := ⟨e'.1, hlen ▸ e'.2⟩
      have he_deb : (compressIDM I).debts[e'].debtor = I.debts[e].debtor := by
        rw [compressIDM_debt_getElem]; rfl
      have he_amt : (compressIDM I).debts[e'].amount = I.debts[e].amount := by
        rw [compressIDM_debt_getElem]; rfl
      have he_dead : (compressIDM I).debts[e'].deadline = timeRank ts I.debts[e].deadline := by
        rw [compressIDM_debt_getElem]; rfl
      have hd_mem : I.debts[e].deadline ∈ ts :=
        (mem_distinctTimes_iff I _).mpr ⟨I.debts[e], List.getElem_mem e.2, Or.inr rfl⟩
      have hr1 : 1 ≤ k := (timeRank_pos hd_mem).trans (he_dead ▸ hdle')
      have hr2 : k ≤ ts.length := hT' ▸ hkT'
      have hdead_le : I.debts[e].deadline ≤ expandTime ts k := by
        rw [← expandTime_timeRank hnd hd_mem]
        exact (expandTime_le_iff hnd (timeRank_pos hd_mem) (timeRank_le_length ts _) hr1 hr2).mpr
          (he_dead ▸ hdle')
      have hek_le : expandTime ts k ≤ I.lifetime := by
        rw [← expandTime_lifetime_eq hI hne]
        exact (expandTime_le_iff hnd hr1 hr2 (by omega) le_rfl).mpr hr2
      rw [paidBy_compressSchedule hI hne σ e'.1 k hr1 hr2, he_amt] at hpaid'
      exact ⟨expandTime ts k, e, he_deb.symm.trans hdeb', hdead_le, hek_le, hpaid'⟩
    · rintro ⟨t, e, hdeb, hdle, htT, hpaid⟩
      let e' : Fin (compressIDM I).debts.length := ⟨e.1, hlen.symm ▸ e.2⟩
      have he_deb : (compressIDM I).debts[e'].debtor = I.debts[e].debtor := by
        rw [compressIDM_debt_getElem]; rfl
      have he_amt : (compressIDM I).debts[e'].amount = I.debts[e].amount := by
        rw [compressIDM_debt_getElem]; rfl
      have he_dead : (compressIDM I).debts[e'].deadline = timeRank ts I.debts[e].deadline := by
        rw [compressIDM_debt_getElem]; rfl
      have hd_mem : I.debts[e].deadline ∈ ts :=
        (mem_distinctTimes_iff I _).mpr ⟨I.debts[e], List.getElem_mem e.2, Or.inr rfl⟩
      have hpaid_dead : paidBy σ e.1 I.debts[e].deadline < (I.debts[e].amount : ℚ) :=
        lt_of_le_of_lt (IDMInstance.paidBy_mono hvalid.1 e hdle htT) hpaid
      set k := timeRank ts I.debts[e].deadline
      have hk1 : 1 ≤ k := timeRank_pos hd_mem
      have hk2 : k ≤ ts.length := timeRank_le_length ts _
      refine ⟨k, e', he_deb.trans hdeb, he_dead ▸ le_rfl, hT'.symm ▸ hk2, ?_⟩
      rw [paidBy_compressSchedule hI hne σ e'.1 k hk1 hk2, expandTime_timeRank hnd hd_mem, he_amt]
      exact hpaid_dead

lemma isBankrupt_expandSchedule_iff {I : IDMInstance} (hI : I.IsWellFormed)
    {variant : PaymentVariant} {B : ℕ → ℚ} {σ' : Schedule}
    (hvalid : (compressIDM I).IsValidScheduleWithBailout variant B σ') (v : ℕ) :
    I.IsBankrupt (expandSchedule I σ') v ↔ (compressIDM I).IsBankrupt σ' v := by
  set ts := distinctTimes I
  have hT' : (compressIDM I).lifetime = ts.length := compressIDM_lifetime_eq I hI
  have hlen : (compressIDM I).debts.length = I.debts.length := List.length_map _
  constructor
  · rintro ⟨t, e, hdeb, hdle, _, hpaid⟩
    let e' : Fin (compressIDM I).debts.length := ⟨e.1, hlen.symm ▸ e.2⟩
    have he_deb : (compressIDM I).debts[e'].debtor = I.debts[e].debtor := by
      rw [compressIDM_debt_getElem]; rfl
    have he_amt : (compressIDM I).debts[e'].amount = I.debts[e].amount := by
      rw [compressIDM_debt_getElem]; rfl
    have he_dead : (compressIDM I).debts[e'].deadline = timeRank ts I.debts[e].deadline := by
      rw [compressIDM_debt_getElem]; rfl
    rw [paidBy_expandSchedule_wf hI σ' e.1 t] at hpaid
    exact ⟨timeRank ts t, e', he_deb.trans hdeb,
      he_dead.symm ▸ timeRank_mono (ts := ts) hdle,
      hT' ▸ timeRank_le_length ts t, he_amt.symm ▸ hpaid⟩
  · rintro ⟨k, e', hdeb', hdle', hkT', hpaid'⟩
    let e : Fin I.debts.length := ⟨e'.1, hlen ▸ e'.2⟩
    have he_deb : (compressIDM I).debts[e'].debtor = I.debts[e].debtor := by
      rw [compressIDM_debt_getElem]; rfl
    have he_amt : (compressIDM I).debts[e'].amount = I.debts[e].amount := by
      rw [compressIDM_debt_getElem]; rfl
    have he_dead : (compressIDM I).debts[e'].deadline = timeRank ts I.debts[e].deadline := by
      rw [compressIDM_debt_getElem]; rfl
    have hpaid_dead : paidBy σ' e'.1 (timeRank ts I.debts[e].deadline) <
        ((compressIDM I).debts[e'].amount : ℚ) :=
      lt_of_le_of_lt
        (IDMInstance.paidBy_mono hvalid.1 e' (he_dead ▸ hdle') hkT')
        hpaid'
    refine ⟨I.debts[e].deadline, e, he_deb.symm.trans hdeb', le_rfl,
      I.le_lifetime_of_mem (List.getElem_mem e.2), ?_⟩
    rw [paidBy_expandSchedule_wf hI σ' e.1 I.debts[e].deadline]
    exact he_amt ▸ hpaid_dead

lemma bankruptcyCount_compressSchedule {I : IDMInstance} (hI : I.IsWellFormed)
    {variant : PaymentVariant} {σ : Schedule} (hvalid : I.IsValidSchedule variant σ) :
    (compressIDM I).bankruptcyCount (compressSchedule I σ) = I.bankruptcyCount σ :=
  IDMInstance.bankruptcyCount_congr rfl fun v _ => isBankrupt_compressSchedule_iff hI hvalid v

lemma bankruptcyCount_expandSchedule {I : IDMInstance} (hI : I.IsWellFormed)
    {variant : PaymentVariant} {σ' : Schedule}
    (hvalid : (compressIDM I).IsValidSchedule variant σ') :
    I.bankruptcyCount (expandSchedule I σ') = (compressIDM I).bankruptcyCount σ' :=
  IDMInstance.bankruptcyCount_congr rfl fun v _ => isBankrupt_expandSchedule_iff hI hvalid v

lemma compressIDM_isValidBailout_iff (I : IDMInstance) (variant : PaymentVariant)
    (b : ℕ) (B : ℕ → ℚ) :
    (compressIDM I).IsValidBailout variant b B ↔ I.IsValidBailout variant b B := by rfl

theorem compressIDM_mem_bankruptcyMinimization_iff (variant : PaymentVariant)
    {I : IDMInstance} (hI : I.IsWellFormed) (k : ℕ) :
    (compressIDM I, k) ∈ BankruptcyMinimization variant ↔
      (I, k) ∈ BankruptcyMinimization variant := by
  constructor
  · rintro ⟨_, σ', hval', hcnt'⟩
    refine ⟨hI, expandSchedule I σ', expandSchedule_isValid hI hval', ?_⟩
    rwa [bankruptcyCount_expandSchedule hI hval']
  · rintro ⟨_, σ, hval, hcnt⟩
    refine ⟨compressIDM_isWellFormed I hI, compressSchedule I σ, compressSchedule_isValid hI hval,
      ?_⟩
    rwa [bankruptcyCount_compressSchedule hI hval]

theorem compressIDM_mem_bankruptcyMaximization_iff (variant : PaymentVariant)
    {I : IDMInstance} (hI : I.IsWellFormed) (k : ℕ) :
    (compressIDM I, k) ∈ BankruptcyMaximization variant ↔
      (I, k) ∈ BankruptcyMaximization variant := by
  constructor
  · rintro ⟨_, σ', hval', hcnt'⟩
    refine ⟨hI, expandSchedule I σ', expandSchedule_isValid hI hval', ?_⟩
    rwa [bankruptcyCount_expandSchedule hI hval']
  · rintro ⟨_, σ, hval, hcnt⟩
    refine ⟨compressIDM_isWellFormed I hI, compressSchedule I σ, compressSchedule_isValid hI hval,
      ?_⟩
    rwa [bankruptcyCount_compressSchedule hI hval]

theorem compressIDM_mem_bailoutMinimization_iff (variant : PaymentVariant)
    {I : IDMInstance} (hI : I.IsWellFormed) (b : ℕ) :
    (compressIDM I, b) ∈ BailoutMinimization variant ↔
      (I, b) ∈ BailoutMinimization variant := by
  constructor
  · rintro ⟨_, B, σ', hB, hval', hnoov⟩
    refine ⟨hI, B, expandSchedule I σ', hB, expandSchedule_isValid hI hval', fun e t hov => ?_⟩
    have hb : I.IsBankrupt (expandSchedule I σ') I.debts[e].debtor :=
      ⟨t, e, rfl, hov.1, hov.2.1, hov.2.2⟩
    obtain ⟨k, e', _, hk1, hk2, hk3⟩ :=
      (isBankrupt_expandSchedule_iff hI hval' I.debts[e].debtor).mp hb
    exact hnoov e' k ⟨hk1, hk2, hk3⟩
  · rintro ⟨_, B, σ, hB, hval, hnoov⟩
    refine ⟨compressIDM_isWellFormed I hI, B, compressSchedule I σ, hB,
      compressSchedule_isValid hI hval, fun e' k hov => ?_⟩
    have hb : (compressIDM I).IsBankrupt (compressSchedule I σ) (compressIDM I).debts[e'].debtor :=
      ⟨k, e', rfl, hov.1, hov.2.1, hov.2.2⟩
    obtain ⟨t, e, _, ht1, ht2, ht3⟩ :=
      (isBankrupt_compressSchedule_iff hI hval (compressIDM I).debts[e'].debtor).mp hb
    exact hnoov e t ⟨ht1, ht2, ht3⟩

theorem compressIDM_mem_perfectScheduling_iff (variant : PaymentVariant)
    {I : IDMInstance} (hI : I.IsWellFormed) :
    compressIDM I ∈ PerfectScheduling variant ↔ I ∈ PerfectScheduling variant := by
  rw [perfectScheduling_iff_bailoutMinimization_zero,
    perfectScheduling_iff_bailoutMinimization_zero]
  exact compressIDM_mem_bailoutMinimization_iff variant hI 0

/-! ### Polynomial-Time Computability of `compressIDM` -/

theorem computableInPolyTime_distinctTimes :
    ComputableInPolyTime distinctTimes encIDM (encList encNat) := by
  unfold distinctTimes rawTimes
  have hid : ComputableInPolyTime (fun I : IDMInstance => I) encIDM encIDM := by fun_prop
  have hraw : ComputableInPolyTime
      (fun I : IDMInstance => I.debts.flatMap fun d => [d.start, d.deadline])
      encIDM (encList encNat) := by
    refine ComputableInPolyTime.flatMapWithInput (encIDM_debts_polyTime hid) ?_
    have hst : ComputableInPolyTime (fun p : IDMInstance × Debt => p.2.start)
        (encPair encIDM encDebt) encNat := encDebt_start_polyTime (snd _ _)
    have hdl : ComputableInPolyTime (fun p : IDMInstance × Debt => p.2.deadline)
        (encPair encIDM encDebt) encNat := encDebt_deadline_polyTime (snd _ _)
    fun_prop
  refine ComputableInPolyTime.eraseDupsByWithInput hraw ?_
  fun_prop

theorem computableInPolyTime_timeRank :
    ComputableInPolyTime (fun p : List ℕ × ℕ => timeRank p.1 p.2)
      (encPair (encList encNat) encNat) encUnary := by
  unfold timeRank
  have hf : ComputableInPolyTime
      (fun p : List ℕ × ℕ => p.1.filter fun x => decide (x ≤ p.2))
      (encPair (encList encNat) encNat) (encList encNat) := by
    refine ComputableInPolyTime.filterWithInput (fst _ _) ?_
    fun_prop
  exact (ComputableInPolyTime.length_list encNat).comp hf

theorem computableInPolyTime_compressIDM :
    ComputableInPolyTime compressIDM encIDM encIDM := by
  have hid : ComputableInPolyTime (fun I : IDMInstance => I) encIDM encIDM := by fun_prop
  have hts := computableInPolyTime_distinctTimes
  have hdebts : ComputableInPolyTime
      (fun I : IDMInstance =>
        I.debts.map fun d =>
          { debtor := d.debtor
            creditor := d.creditor
            amount := d.amount
            start := timeRank (distinctTimes I) d.start
            deadline := timeRank (distinctTimes I) d.deadline })
      encIDM (encList encDebt) := by
    refine ComputableInPolyTime.mapWithInput (encIDM_debts_polyTime hid) ?_
    have hts' : ComputableInPolyTime (fun p : IDMInstance × Debt => distinctTimes p.1)
        (encPair encIDM encDebt) (encList encNat) := hts.comp (fst _ _)
    have hdeb : ComputableInPolyTime (fun p : IDMInstance × Debt => p.2.debtor)
        (encPair encIDM encDebt) encNat := encDebt_debtor_polyTime (snd _ _)
    have hcred : ComputableInPolyTime (fun p : IDMInstance × Debt => p.2.creditor)
        (encPair encIDM encDebt) encNat := encDebt_creditor_polyTime (snd _ _)
    have hamt : ComputableInPolyTime (fun p : IDMInstance × Debt => p.2.amount)
        (encPair encIDM encDebt) encNat := encDebt_amount_polyTime (snd _ _)
    have hst : ComputableInPolyTime (fun p : IDMInstance × Debt => p.2.start)
        (encPair encIDM encDebt) encNat := encDebt_start_polyTime (snd _ _)
    have hdl : ComputableInPolyTime (fun p : IDMInstance × Debt => p.2.deadline)
        (encPair encIDM encDebt) encNat := encDebt_deadline_polyTime (snd _ _)
    have hsU : ComputableInPolyTime
        (fun p : IDMInstance × Debt => timeRank (distinctTimes p.1) p.2.start)
        (encPair encIDM encDebt) encUnary :=
      computableInPolyTime_timeRank.comp (hts'.prod hst)
    have hdU : ComputableInPolyTime
        (fun p : IDMInstance × Debt => timeRank (distinctTimes p.1) p.2.deadline)
        (encPair encIDM encDebt) encUnary :=
      computableInPolyTime_timeRank.comp (hts'.prod hdl)
    exact encDebt_mk_polyTime hdeb hcred hamt
      (unary_to_binary.comp hsU) (unary_to_binary.comp hdU)
  change ComputableInPolyTime
    (fun I : IDMInstance =>
      { numNodes := I.numNodes
        debts := I.debts.map fun d =>
          { debtor := d.debtor
            creditor := d.creditor
            amount := d.amount
            start := timeRank (distinctTimes I) d.start
            deadline := timeRank (distinctTimes I) d.deadline }
        initAssets := I.initAssets })
    encIDM encIDM
  exact encIDM_mk_polyTime (encIDM_numNodes_polyTime hid) hdebts
    (encIDM_initAssets_polyTime hid)

end Papers.arxiv_2403_02198
