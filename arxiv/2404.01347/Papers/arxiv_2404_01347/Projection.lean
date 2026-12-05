module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kashob Kumar Roy, Md Hasibul Haque Moon, Md
   Mahmudur Rahman, Chowdhury Farhan Ahmed, Carson K. Leung, "Mining Sequential Patterns in
   Uncertain Databases Using Hierarchical Index Structure", arXiv:2404.01347,
   https://arxiv.org/abs/2404.01347. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Finset.Empty
public import Mathlib.Data.Finset.Max
public import Papers.arxiv_2404_01347.Database
public import Papers.arxiv_2404_01347.Defs

import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith

/-!
# PrefixSpan Database Projection and Upper-Bound Measures

PrefixSpan projected sequences `S | α`, projected database `DB | α`, and the upper-bound measures
from Section 3 (Equations 1–4) of Roy et al. (`arXiv:2404.01347`):

- `ProjectedSeq`, `projSeq`: prefix projection `S | α` via earliest-ending occurrence.
- `maxProbInProj`, `maxProbInProjOpt`, `pHat`: maximum item probability in `S | α` and `DB | α`.
- `maxPr` (Equation 1): product of projected item probability maxima along the prefix chain.
- `expSupCap` (Equation 2), `expSupportTopProj`, `expSupportTopGlobal`: expected-support upper
  bounds from `FUSP` and `uWSequence`.
- `mxWSeq`, `mxWDB`, `wgtCap` (Equation 3), `wExpSupCap` (Equation 4), and threshold-filtered
  variants `mxWDBFreq`, `wgtCapFreq`, `wExpSupCapFreq`.
-/

public section

namespace Papers.arxiv_2404_01347

universe u

/-! ### Projected Sequences and Earliest-Ending Occurrence -/

/-- A projected sequence `S | α` consisting of a partial event (items strictly after the last
item of `α` in the earliest matching event) and the full suffix events following it. -/
@[ext]
public structure ProjectedSeq (ι : Type u) where
  /-- Remaining items of the earliest matching event strictly after the last item of `α`. -/
  partialEvent : UncertainEvent ι
  /-- Full events strictly following the earliest matching event of `α`. -/
  suffixEvents : List (UncertainEvent ι)

namespace ProjectedSeq

variable {ι : Type u}

/-- Finite set of all items appearing in a projected sequence (either in the partial event or
in a suffix event). -/
public def itemsFinset [DecidableEq ι] (ps : ProjectedSeq ι) : Finset ι :=
  ps.partialEvent.items ∪ ps.suffixEvents.foldr (fun e acc ↦ e.items ∪ acc) ∅

/-- Membership in `ps.itemsFinset`. -/
public theorem mem_itemsFinset_iff [DecidableEq ι] (ps : ProjectedSeq ι) (i : ι) :
    i ∈ ps.itemsFinset ↔ i ∈ ps.partialEvent.items ∨ ∃ e ∈ ps.suffixEvents, i ∈ e.items := by
  unfold itemsFinset
  rw [Finset.mem_union]
  apply or_congr_right
  induction ps.suffixEvents with
  | nil => simp
  | cons e es ih =>
    simp only [List.foldr_cons, Finset.mem_union, List.mem_cons, exists_eq_or_imp, ih]

end ProjectedSeq

section GreedyScan

variable {ι : Type u}

/-- Smallest index `t` with `start ≤ t < events.length` and `A ⊆ events[t].items`. -/
private noncomputable def findEventFrom (events : List (UncertainEvent ι)) (A : Finset ι)
    (start : ℕ) : Option ℕ := by
  classical
  exact if h : ∃ t, start ≤ t ∧ ∃ ht : t < events.length, A ⊆ (events[t]'ht).items then
    some (Nat.find h)
  else none

/-- Greedy earliest-match scan returning `some (t_end + 1)` (the next available index after
the earliest match of `evs` starting at or after `start`), or `none` if no match exists. -/
private noncomputable def greedyNextIdx (events : List (UncertainEvent ι)) :
    ℕ → List (Finset ι) → Option ℕ
  | start, [] => some start
  | start, A :: rest =>
    (findEventFrom events A start).bind (fun t ↦ greedyNextIdx events (t + 1) rest)

private theorem findEventFrom_spec {events : List (UncertainEvent ι)} {A : Finset ι}
    {start t : ℕ} (h : findEventFrom events A start = some t) :
    start ≤ t ∧ ∃ ht : t < events.length, A ⊆ (events[t]'ht).items ∧
      ∀ t', start ≤ t' → (ht' : t' < events.length) → A ⊆ (events[t']'ht').items → t ≤ t' := by
  classical
  unfold findEventFrom at h
  split_ifs at h with hex
  have ht : Nat.find hex = t := Option.some.inj h
  subst ht
  obtain ⟨hst, hlt, hsub⟩ := Nat.find_spec hex
  exact ⟨hst, hlt, hsub, fun t' hst' hlt' hsub' ↦ Nat.find_min' hex ⟨hst', hlt', hsub'⟩⟩

private theorem findEventFrom_some_of_exists {events : List (UncertainEvent ι)} {A : Finset ι}
    {start t' : ℕ} (hst' : start ≤ t') (hlt' : t' < events.length)
    (hsub' : A ⊆ (events[t']'hlt').items) :
    ∃ t, findEventFrom events A start = some t ∧ t ≤ t' := by
  classical
  have hex : ∃ t, start ≤ t ∧ ∃ ht : t < events.length, A ⊆ (events[t]'ht).items :=
    ⟨t', hst', hlt', hsub'⟩
  refine ⟨Nat.find hex, ?_, Nat.find_min' hex ⟨hst', hlt', hsub'⟩⟩
  unfold findEventFrom
  split_ifs
  rfl

private theorem greedyNextIdx_append (events : List (UncertainEvent ι)) (start : ℕ)
    (l₁ l₂ : List (Finset ι)) :
    greedyNextIdx events start (l₁ ++ l₂) =
      (greedyNextIdx events start l₁).bind (fun n ↦ greedyNextIdx events n l₂) := by
  induction l₁ generalizing start with
  | nil => simp [greedyNextIdx]
  | cons A rest ih =>
    simp only [List.cons_append, greedyNextIdx, Option.bind_assoc]
    congr 1
    funext t
    exact ih (t + 1)

private theorem greedyNextIdx_mono_start {events : List (UncertainEvent ι)}
    {evs : List (Finset ι)} {s₁ s₂ n₂ : ℕ} (hs : s₁ ≤ s₂)
    (h₂ : greedyNextIdx events s₂ evs = some n₂) :
    ∃ n₁, greedyNextIdx events s₁ evs = some n₁ ∧ n₁ ≤ n₂ := by
  induction evs generalizing s₁ s₂ n₂ with
  | nil =>
    simp only [greedyNextIdx, Option.some.injEq] at h₂
    subst h₂
    exact ⟨s₁, rfl, hs⟩
  | cons A rest ih =>
    simp only [greedyNextIdx, Option.bind_eq_some_iff] at h₂
    obtain ⟨t₂, hfind₂, hrest₂⟩ := h₂
    obtain ⟨hst₂, hlt₂, hsub₂, _⟩ := findEventFrom_spec hfind₂
    obtain ⟨t₁, hfind₁, ht₁₂⟩ := findEventFrom_some_of_exists (le_trans hs hst₂) hlt₂ hsub₂
    obtain ⟨n₁, hrest₁, hn₁₂⟩ := ih (Nat.add_le_add_right ht₁₂ 1) hrest₂
    exact ⟨n₁, by simp [greedyNextIdx, hfind₁, hrest₁], hn₁₂⟩

private theorem greedyNextIdx_le_of_strictMono {events : List (UncertainEvent ι)}
    {evs : List (Finset ι)} (hne : evs ≠ []) {start : ℕ}
    (f : Fin evs.length → Fin events.length) (hf : StrictMono f)
    (hstart : start ≤ (f ⟨0, List.length_pos_iff.mpr hne⟩).val)
    (hsub : ∀ k, evs[k] ⊆ (events[f k]).items) :
    ∃ n, greedyNextIdx events start evs = some n ∧
      start < n ∧
      n ≤ (f ⟨evs.length - 1, Nat.sub_lt (List.length_pos_iff.mpr hne) Nat.one_pos⟩).val + 1 ∧
      n ≤ events.length := by
  induction evs generalizing start with
  | nil => exact (hne rfl).elim
  | cons A rest ih =>
    have h0 : A ⊆ (events[f ⟨0, by simp⟩]).items := by simpa using hsub ⟨0, by simp⟩
    obtain ⟨t, hfind, ht_le⟩ := findEventFrom_some_of_exists hstart (f ⟨0, by simp⟩).isLt h0
    obtain ⟨hst, hlt, _, _⟩ := findEventFrom_spec hfind
    cases rest with
    | nil =>
      refine ⟨t + 1, ?_, by omega, by simpa using Nat.add_le_add_right ht_le 1, by omega⟩
      simp [greedyNextIdx, hfind]
    | cons B rest' =>
      let f' : Fin (B :: rest').length → Fin events.length := fun k ↦ f k.succ
      have hf' : StrictMono f' := fun i j hij ↦ hf (Fin.succ_lt_succ_iff.mpr hij)
      have h01 : (f ⟨0, by simp⟩).val < (f ⟨1, by simp⟩).val :=
        hf (show (⟨0, by simp⟩ : Fin (A :: B :: rest').length) < ⟨1, by simp⟩ from
          Nat.zero_lt_one)
      have hstart' : t + 1 ≤ (f' ⟨0, by simp⟩).val := by
        change t + 1 ≤ (f ⟨1, by simp⟩).val
        omega
      have hsub' : ∀ k, (B :: rest')[k] ⊆ (events[f' k]).items := fun k ↦ by
        simpa [f'] using hsub k.succ
      obtain ⟨n, hrest, htn, hn_le, hn_len⟩ := ih (by simp) f' hf' hstart' hsub'
      refine ⟨n, ?_, by omega, ?_, hn_len⟩
      · change (findEventFrom events A start).bind (fun t' ↦
          greedyNextIdx events (t' + 1) (B :: rest')) = some n
        rw [hfind, Option.bind_some, hrest]
      · simpa [f'] using hn_le

private theorem greedyNextIdx_sound {events : List (UncertainEvent ι)}
    {evs : List (Finset ι)} (hne : evs ≠ []) {start n : ℕ}
    (h : greedyNextIdx events start evs = some n) :
    start < n ∧ n ≤ events.length ∧
      ∃ f : Fin evs.length → Fin events.length,
        StrictMono f ∧
        start ≤ (f ⟨0, List.length_pos_iff.mpr hne⟩).val ∧
        (f ⟨evs.length - 1, Nat.sub_lt (List.length_pos_iff.mpr hne) Nat.one_pos⟩).val + 1 = n ∧
        ∀ k, evs[k] ⊆ (events[f k]).items := by
  induction evs generalizing start with
  | nil => exact (hne rfl).elim
  | cons A rest ih =>
    simp only [greedyNextIdx, Option.bind_eq_some_iff] at h
    obtain ⟨t, hfind, hrest⟩ := h
    obtain ⟨hst, hlt, hsubA, _⟩ := findEventFrom_spec hfind
    cases rest with
    | nil =>
      simp only [greedyNextIdx, Option.some.injEq] at hrest
      subst hrest
      refine ⟨by omega, by omega, fun _ ↦ ⟨t, hlt⟩, ?_, hst, rfl, ?_⟩
      · intro i j hij
        have hi : i.val < 1 := i.isLt
        have hj : j.val < 1 := j.isLt
        have hlt_ij : i.val < j.val := hij
        omega
      · intro k
        have hk0 : k.val = 0 := by
          have hklt : k.val < 1 := k.isLt
          omega
        have hk : k = ⟨0, by simp⟩ := Fin.ext hk0
        subst hk; simpa using hsubA
    | cons B rest' =>
      obtain ⟨htn, hnlen, f', hf', hstart', hlast', hsub'⟩ := ih (by simp) hrest
      let f : Fin (A :: B :: rest').length → Fin events.length :=
        Fin.cases ⟨t, hlt⟩ f'
      have hf : StrictMono f := by
        intro i j
        refine Fin.cases ?_ (fun i' ↦ ?_) i
        · refine Fin.cases (fun h0 ↦ (lt_irrefl _ h0).elim) (fun j' _ ↦ ?_) j
          have h0le : (f' ⟨0, by simp⟩).val ≤ (f' j').val := by
            by_cases hj0 : j'.val = 0
            · have hj' : j' = ⟨0, by simp⟩ := Fin.ext hj0; rw [hj']
            · exact le_of_lt (hf' (show (⟨0, by simp⟩ : Fin (B :: rest').length) < j' from
                Nat.pos_of_ne_zero hj0))
          change t < (f' j').val
          omega
        · refine Fin.cases (fun h0 ↦ (Nat.not_lt_zero _ h0).elim) (fun j' hlt' ↦ ?_) j
          exact hf' (Fin.succ_lt_succ_iff.mp hlt')
      refine ⟨by omega, hnlen, f, hf, hst, ?_, ?_⟩
      · simpa [f] using hlast'
      · intro k
        refine Fin.cases ?_ (fun k' ↦ ?_) k
        · simpa [f] using hsubA
        · simpa [f] using hsub' k'

private theorem greedyNextIdx_ge_start {events : List (UncertainEvent ι)}
    {evs : List (Finset ι)} {start n : ℕ}
    (h : greedyNextIdx events start evs = some n) : start ≤ n := by
  cases evs with
  | nil => simp only [greedyNextIdx, Option.some.injEq] at h; omega
  | cons A rest => exact le_of_lt (greedyNextIdx_sound (by simp) h).1

private theorem greedyNextIdx_singleton_le_of_subset {events : List (UncertainEvent ι)}
    {A B : Finset ι} {start n₂ : ℕ} (hAB : A ⊆ B)
    (h₂ : greedyNextIdx events start [B] = some n₂) :
    ∃ n₁, greedyNextIdx events start [A] = some n₁ ∧ n₁ ≤ n₂ := by
  simp only [greedyNextIdx, Option.bind_eq_some_iff, Option.some.injEq] at h₂ ⊢
  obtain ⟨t₂, hfind₂, rfl⟩ := h₂
  obtain ⟨hst₂, hlt₂, hsub₂, _⟩ := findEventFrom_spec hfind₂
  obtain ⟨t₁, hfind₁, ht₁₂⟩ :=
    findEventFrom_some_of_exists hst₂ hlt₂ (Finset.Subset.trans hAB hsub₂)
  exact ⟨t₁ + 1, ⟨t₁, hfind₁, rfl⟩, Nat.add_le_add_right ht₁₂ 1⟩

private theorem mem_drop_of_ge {α : Type*} {l : List α} {k i : ℕ} (hki : k ≤ i)
    (hi : i < l.length) : l[i]'hi ∈ l.drop k := by
  have hklt : i - k < (l.drop k).length := by simp; omega
  have hget : (l.drop k)[i - k]'hklt = l[i]'hi := by
    simp only [List.getElem_drop]
    congr 1
    omega
  rw [← hget]
  exact List.getElem_mem hklt

end GreedyScan

/-! ### PrefixSpan Projection `projSeq` -/

section PrefixProjection

variable {ι : Type u} [LinearOrder ι]

/-- Non-dependent helper constructing a projected sequence from a matched next index `n`. -/
private def mkProjectedSeq (S : UncertainSeq ι) (α : Pattern ι) (hne : α.events ≠ [])
    (n : ℕ) : ProjectedSeq ι :=
  let lastEv := α.events.getLast hne
  let aMax := lastEv.max' (α.nonempty_events lastEv (List.getLast_mem hne))
  if h : n - 1 < S.events.length then
    ⟨(S.events[n - 1]'h).restrictAbove aMax, S.events.drop n⟩
  else
    ⟨UncertainEvent.empty, []⟩

/-- PrefixSpan projection `S | α` of uncertain sequence `S` with respect to pattern `α`:
- returns `some ⟨empty, S.events⟩` when `α` is empty;
- returns `none` when `α` does not occur in `S`;
- returns `some ⟨S[t].restrictAbove (max(lastEvent α)), S.events.drop (t + 1)⟩` where `t` is the
  earliest ending event index of `α` in `S`. -/
public noncomputable def projSeq (S : UncertainSeq ι) (α : Pattern ι) : Option (ProjectedSeq ι) :=
  if hne : α.events = [] then
    some ⟨UncertainEvent.empty, S.events⟩
  else
    (greedyNextIdx S.events 0 α.events).map (mkProjectedSeq S α hne)

/-- Projection of the empty pattern returns the whole sequence with an empty partial event. -/
@[simp]
public theorem projSeq_empty (S : UncertainSeq ι) :
    projSeq S Pattern.empty = some ⟨UncertainEvent.empty, S.events⟩ := by
  simp [projSeq]

/-- `projSeq S α` is `some` iff `α` occurs in `S`. -/
public theorem projSeq_isSome_iff (S : UncertainSeq ι) (α : Pattern ι) :
    (projSeq S α).isSome ↔ S.OccursIn α := by
  unfold projSeq
  split_ifs with hnil
  · have hα : α = Pattern.empty := (Pattern.eq_empty_iff α).mpr hnil
    subst hα
    simp
  · rw [Option.isSome_map, UncertainSeq.occursIn_iff_exists_strictMono]
    cases hn : greedyNextIdx S.events 0 α.events with
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
      rintro ⟨f, hf, hsub⟩
      obtain ⟨n, hgn, _⟩ := greedyNextIdx_le_of_strictMono hnil f hf (Nat.zero_le _) hsub
      rw [hn] at hgn; cases hgn
    | some n =>
      simp only [Option.isSome_some, true_iff]
      obtain ⟨_, _, f, hf, _, _, hsub⟩ := greedyNextIdx_sound hnil hn
      exact ⟨f, hf, hsub⟩

private theorem projSeq_spec_nonempty_priv {S : UncertainSeq ι} {α : Pattern ι}
    (hne : α.Nonempty) {ps : ProjectedSeq ι} (h : projSeq S α = some ps) :
    ∃ (t : ℕ) (ht : t < S.events.length),
      greedyNextIdx S.events 0 α.events = some (t + 1) ∧
      (∀ (lastEv : Finset ι) (_ : α.lastEvent = some lastEv) (hlast_ne : lastEv.Nonempty),
        ps.partialEvent = (S.events[t]'ht).restrictAbove (lastEv.max' hlast_ne)) ∧
      ps.suffixEvents = S.events.drop (t + 1) ∧
      (∀ (f : Fin α.events.length → Fin S.events.length),
        StrictMono f → (∀ k, α.events[k] ⊆ (S.events[f k]).items) →
        t ≤ (f ⟨α.events.length - 1,
          Nat.sub_lt (List.length_pos_iff.mpr ((Pattern.nonempty_iff α).mp hne))
            Nat.one_pos⟩).val) := by
  have hne' : α.events ≠ [] := (Pattern.nonempty_iff α).mp hne
  unfold projSeq at h
  rw [dite_eq_right_of_eq_false (eq_false hne')] at h
  rw [Option.map_eq_some_iff] at h
  obtain ⟨n, hn, hmk⟩ := h
  have hs := greedyNextIdx_sound hne' hn
  have hpos : 0 < n := hs.1
  have hlen : n ≤ S.events.length := hs.2.1
  have ht : n - 1 < S.events.length := by omega
  have hps : mkProjectedSeq S α hne' n =
      ⟨(S.events[n - 1]'ht).restrictAbove
        ((α.events.getLast hne').max' (α.nonempty_events _ (List.getLast_mem hne'))),
        S.events.drop n⟩ := by
    unfold mkProjectedSeq
    rw [dite_eq_left_of_eq_true (eq_true ht)]
  rw [hps] at hmk
  refine ⟨n - 1, ht, by rwa [Nat.sub_add_cancel hpos], ?_, ?_, ?_⟩
  · intro lastEv hlast hlast_ne
    have heq : lastEv = α.events.getLast hne' := by
      rw [Pattern.lastEvent_eq, List.getLast?_eq_getLast_of_ne_nil hne'] at hlast
      exact (Option.some.inj hlast).symm
    subst heq
    rw [← hmk]
  · rw [← hmk, Nat.sub_add_cancel hpos]
  · intro f hf hsub
    obtain ⟨n', hn', _, hn'_le, _⟩ := greedyNextIdx_le_of_strictMono hne' f hf (Nat.zero_le _) hsub
    rw [hn] at hn'
    have := Option.some.inj hn'
    omega

/-- Structural specification of `projSeq S α` for a nonempty pattern `α`: returns the earliest
matching ending event index `t`, the restricted partial event at `t`, and the suffix after `t`. -/
public theorem projSeq_spec_nonempty {S : UncertainSeq ι} {α : Pattern ι}
    (hne : α.Nonempty) {ps : ProjectedSeq ι} (h : projSeq S α = some ps) :
    ∃ (t : ℕ) (ht : t < S.events.length),
      (∀ (lastEv : Finset ι) (_ : α.lastEvent = some lastEv) (hlast_ne : lastEv.Nonempty),
        ps.partialEvent = (S.events[t]'ht).restrictAbove (lastEv.max' hlast_ne)) ∧
      ps.suffixEvents = S.events.drop (t + 1) ∧
      (∀ (f : Fin α.events.length → Fin S.events.length),
        StrictMono f → (∀ k, α.events[k] ⊆ (S.events[f k]).items) →
        t ≤ (f ⟨α.events.length - 1,
          Nat.sub_lt (List.length_pos_iff.mpr ((Pattern.nonempty_iff α).mp hne))
            Nat.one_pos⟩).val) := by
  obtain ⟨t, ht, _, hpart, hsuf, hmin⟩ := projSeq_spec_nonempty_priv hne h
  exact ⟨t, ht, hpart, hsuf, hmin⟩

/-- Characterization of event lists under `IsPrefixExt`: if `α` is nonempty and `α.IsPrefixExt β`,
then `β.events` splits as `init ++ [last'] ++ tail` where `α.events = init ++ [last]`,
`last ⊆ last'`, and every element of `last' \ last` is strictly greater than every element of
`last`. -/
public theorem events_split_of_prefixExt {α β : Pattern ι} (hne : α.Nonempty)
    (hpref : α.IsPrefixExt β) :
    ∃ (init tail : List (Finset ι)) (last last' : Finset ι),
      α.events = init ++ [last] ∧
      β.events = init ++ [last'] ++ tail ∧
      last ⊆ last' ∧
      (∀ x ∈ last', ∀ y ∈ last, x ∉ last → y < x) := by
  rcases (Pattern.isPrefixExt_iff α β).mp hpref with ⟨steps, hsteps⟩
  have hβ : β = steps.foldl Pattern.extend α := by
    have := congrArg Pattern.ofSteps hsteps
    rw [Pattern.ofSteps_toSteps, Pattern.ofSteps_append, Pattern.ofSteps_toSteps] at this
    exact this.symm
  have hcan : Pattern.IsCanonicalSteps (α.toSteps ++ steps) := by
    rw [hsteps]; exact Pattern.isCanonicalSteps_toSteps β
  rw [hβ]
  clear hβ hsteps
  induction steps using List.reverseRecOn with
  | nil =>
    cases hrev : α.events.reverse with
    | nil => exact ((Pattern.nonempty_iff α).mp hne (List.reverse_eq_nil_iff.mp hrev)).elim
    | cons last revInit =>
      have hev : α.events = revInit.reverse ++ [last] := by
        have := congrArg List.reverse hrev; simpa using this
      exact ⟨revInit.reverse, [], last, last, hev, by simpa using hev, Finset.Subset.rfl,
        fun _ _ _ _ hnot ↦ (hnot ‹_›).elim⟩
  | append_singleton p s ih =>
    have hcan_p : Pattern.IsCanonicalSteps (α.toSteps ++ p) :=
      Pattern.isCanonicalSteps_of_prefix ⟨[s], by simp [List.append_assoc]⟩ hcan
    obtain ⟨init, tail, last, last', hα, hp, hsub, hgt⟩ := ih hcan_p
    let γ := p.foldl Pattern.extend α
    have hγ_steps : γ.toSteps = α.toSteps ++ p := by
      have hof : γ = Pattern.ofSteps (α.toSteps ++ p) := by
        rw [Pattern.ofSteps_append, Pattern.ofSteps_toSteps]
      rw [hof, Pattern.toSteps_ofSteps hcan_p]
    have hfold : (p ++ [s]).foldl Pattern.extend α = γ.extend s := by
      simp [γ]
    rw [hfold]
    cases hkind : s.kind with
    | sExt =>
      have hs : s = ⟨.sExt, s.item⟩ := by cases s; cases hkind; rfl
      rw [hs, Pattern.events_extend_sExt, hp]
      refine ⟨init, tail ++ [{s.item}], last, last', hα, by simp [List.append_assoc], hsub, hgt⟩
    | iExt =>
      have hs : s = ⟨.iExt, s.item⟩ := by cases s; cases hkind; rfl
      rw [hs] at hcan ⊢
      have hcan_γs : Pattern.IsCanonicalSteps (γ.toSteps ++ [⟨.iExt, s.item⟩]) := by
        rw [hγ_steps, List.append_assoc]; exact hcan
      have hγs_steps : (γ.extend ⟨.iExt, s.item⟩).toSteps = γ.toSteps ++ [⟨.iExt, s.item⟩] := by
        have hof : γ.extend ⟨.iExt, s.item⟩ = Pattern.ofSteps (γ.toSteps ++ [⟨.iExt, s.item⟩]) := by
          rw [Pattern.ofSteps_append, Pattern.ofSteps_toSteps]
          rfl
        rw [hof, Pattern.toSteps_ofSteps hcan_γs]
      have hlast_s : (γ.extend ⟨.iExt, s.item⟩).lastStep? = some ⟨.iExt, s.item⟩ := by
        simp [Pattern.lastStep?_eq, hγs_steps]
      have hinit_eq : (γ.extend ⟨.iExt, s.item⟩).init = γ := by
        apply Pattern.toSteps_injective
        have := Pattern.toSteps_eq_init_append hlast_s
        rw [hγs_steps] at this
        exact (List.append_inj_left' this rfl).symm
      have hlt_all := (Pattern.lt_of_lastStep_iExt hlast_s).2
      rw [hinit_eq] at hlt_all
      cases htail_rev : tail.reverse with
      | nil =>
        have htail_nil : tail = [] := List.reverse_eq_nil_iff.mp htail_rev
        rw [htail_nil, List.append_nil] at hp
        have hev_ext := Pattern.events_extend_iExt γ s.item init last' hp
        refine ⟨init, [], last, insert s.item last', hα, by simpa using hev_ext,
          Finset.Subset.trans hsub (Finset.subset_insert _ _), ?_⟩
        intro x hx y hy hxnot
        rw [Finset.mem_insert] at hx
        rcases hx with rfl | hx'
        · have hle_last : γ.lastEvent = some last' := by
            rw [Pattern.lastEvent_eq, hp, List.getLast?_append_of_ne_nil _ (by simp)]
            simp
          exact hlt_all last' hle_last y (hsub hy)
        · exact hgt x hx' y hy hxnot
      | cons tlast trev =>
        have htail_eq : tail = trev.reverse ++ [tlast] := by
          have := congrArg List.reverse htail_rev; simpa using this
        have hγ_eq : γ.events = (init ++ [last'] ++ trev.reverse) ++ [tlast] := by
          rw [hp, htail_eq]; simp [List.append_assoc]
        have hev_ext := Pattern.events_extend_iExt γ s.item
          (init ++ [last'] ++ trev.reverse) tlast hγ_eq
        refine ⟨init, trev.reverse ++ [insert s.item tlast], last, last', hα,
          by simpa [List.append_assoc] using hev_ext, hsub, hgt⟩

/-- Projected-item monotonicity under prefix extension: if `α ≼_pref β` and `β` occurs in `S`,
then every item in `S | β` also appears in `S | α`. -/
public theorem projSeq_items_subset_of_prefixExt {S : UncertainSeq ι} {α β : Pattern ι}
    (hpref : α.IsPrefixExt β) {psβ : ProjectedSeq ι} (hβ : projSeq S β = some psβ) :
    ∃ psα, projSeq S α = some psα ∧ psβ.itemsFinset ⊆ psα.itemsFinset := by
  by_cases hα : α.events = []
  · have hα_eq : α = Pattern.empty := (Pattern.eq_empty_iff α).mpr hα
    subst hα_eq
    refine ⟨⟨UncertainEvent.empty, S.events⟩, projSeq_empty S, ?_⟩
    intro i hi
    rw [ProjectedSeq.mem_itemsFinset_iff] at hi ⊢
    right
    by_cases hβnil : β.events = []
    · have hβ_eq : β = Pattern.empty := (Pattern.eq_empty_iff β).mpr hβnil
      subst hβ_eq
      rw [projSeq_empty] at hβ
      have hps := Option.some.inj hβ
      rw [← hps] at hi
      rcases hi with hbot | hex
      · simp at hbot
      · exact hex
    · have hβne : β.Nonempty := (Pattern.nonempty_iff β).mpr hβnil
      obtain ⟨tβ, htβ, hpartβ, hsufβ, _⟩ := projSeq_spec_nonempty hβne hβ
      rcases hi with hpart | ⟨e, he, hie⟩
      · have hlast_some := (Pattern.lastEvent_isSome_iff β).mpr hβne
        obtain ⟨lastEv, hlast⟩ := Option.isSome_iff_exists.mp hlast_some
        have hlast_ne : lastEv.Nonempty := by
          rw [Pattern.lastEvent_eq, List.getLast?_eq_getLast_of_ne_nil hβnil] at hlast
          have heq := Option.some.inj hlast
          rw [← heq]
          exact β.nonempty_events _ (List.getLast_mem hβnil)
        rw [hpartβ lastEv hlast hlast_ne, UncertainEvent.mem_items_restrictAbove] at hpart
        exact ⟨S.events[tβ]'htβ, List.getElem_mem htβ, hpart.1⟩
      · rw [hsufβ] at he
        exact ⟨e, List.mem_of_mem_drop he, hie⟩
  · have hαne : α.Nonempty := (Pattern.nonempty_iff α).mpr hα
    have hβne' : β.events ≠ [] := by
      intro hnil
      have hβ_eq : β = Pattern.empty := (Pattern.eq_empty_iff β).mpr hnil
      rw [hβ_eq, Pattern.isPrefixExt_iff, Pattern.toSteps_empty] at hpref
      have hαnil := List.prefix_nil.mp hpref
      exact hα ((Pattern.eq_empty_iff α).mp ((Pattern.toSteps_eq_nil_iff α).mp hαnil))
    have hβne : β.Nonempty := (Pattern.nonempty_iff β).mpr hβne'
    have hoccα : S.OccursIn α :=
      UncertainSeq.occursIn_of_isSubsequence hpref.isSubsequence ((projSeq_isSome_iff S β).mp
        (by simp [hβ]))
    obtain ⟨psα, hαp⟩ := Option.isSome_iff_exists.mp ((projSeq_isSome_iff S α).mpr hoccα)
    refine ⟨psα, hαp, ?_⟩
    obtain ⟨tα, htα, hgnα, hpartα, hsufα, _⟩ := projSeq_spec_nonempty_priv hαne hαp
    obtain ⟨tβ, htβ, hgnβ, hpartβ, hsufβ, _⟩ := projSeq_spec_nonempty_priv hβne hβ
    obtain ⟨init, tail, last, last', hαev, hβev, hsub, _⟩ :=
      events_split_of_prefixExt hαne hpref
    have hle : tα ≤ tβ := by
      rw [hβev] at hgnβ
      rw [greedyNextIdx_append, Option.bind_eq_some_iff] at hgnβ
      obtain ⟨nmid, hmid, htail⟩ := hgnβ
      rw [greedyNextIdx_append, Option.bind_eq_some_iff] at hmid
      obtain ⟨ninit, hinit, hlast'⟩ := hmid
      obtain ⟨nlast, hlast, hn_le⟩ := greedyNextIdx_singleton_le_of_subset hsub hlast'
      have hα_gn : greedyNextIdx S.events 0 α.events = some nlast := by
        rw [hαev, greedyNextIdx_append, hinit]
        exact hlast
      rw [hgnα] at hα_gn
      have hnlast : tα + 1 = nlast := Option.some.inj hα_gn
      have hmid_le : nmid ≤ tβ + 1 := greedyNextIdx_ge_start htail
      omega
    intro i hi
    rw [ProjectedSeq.mem_itemsFinset_iff] at hi ⊢
    rcases hi with hpart | ⟨e, he, hie⟩
    · have hlastβ_some := (Pattern.lastEvent_isSome_iff β).mpr hβne
      obtain ⟨lastEvβ, hlastβ⟩ := Option.isSome_iff_exists.mp hlastβ_some
      have hlastβ_ne : lastEvβ.Nonempty := by
        rw [Pattern.lastEvent_eq, List.getLast?_eq_getLast_of_ne_nil hβne'] at hlastβ
        rw [← Option.some.inj hlastβ]
        exact β.nonempty_events _ (List.getLast_mem hβne')
      rw [hpartβ lastEvβ hlastβ hlastβ_ne, UncertainEvent.mem_items_restrictAbove] at hpart
      rcases lt_or_eq_of_le hle with hlt | heq_t
      · right
        rw [hsufα]
        exact ⟨S.events[tβ]'htβ, mem_drop_of_ge (by omega) htβ, hpart.1⟩
      · left
        have htail_nil : tail = [] := by
          by_contra htail_ne
          rw [hβev, greedyNextIdx_append, Option.bind_eq_some_iff] at hgnβ
          obtain ⟨nmid, hmid, htail⟩ := hgnβ
          rw [greedyNextIdx_append, Option.bind_eq_some_iff] at hmid
          obtain ⟨ninit, hinit, hlast'⟩ := hmid
          obtain ⟨nlast, hlast, hn_le⟩ := greedyNextIdx_singleton_le_of_subset hsub hlast'
          have hα_gn : greedyNextIdx S.events 0 α.events = some nlast := by
            rw [hαev, greedyNextIdx_append, hinit]; exact hlast
          rw [hgnα] at hα_gn
          have hnlast : tα + 1 = nlast := Option.some.inj hα_gn
          have hlt_tail := (greedyNextIdx_sound htail_ne htail).1
          omega
        have hlastβ_eq : lastEvβ = last' := by
          rw [Pattern.lastEvent_eq, hβev, htail_nil, List.append_nil,
            List.getLast?_append_of_ne_nil _ (by simp)] at hlastβ
          simpa using hlastβ.symm
        have hlastα_eq : α.lastEvent = some last := by
          rw [Pattern.lastEvent_eq, hαev, List.getLast?_append_of_ne_nil _ (by simp)]
          simp
        have hlast_ne : last.Nonempty := α.nonempty_events last (by rw [hαev]; simp)
        rw [hpartα last hlastα_eq hlast_ne, UncertainEvent.mem_items_restrictAbove]
        have hmax_le : last.max' hlast_ne ≤ lastEvβ.max' hlastβ_ne := by
          have hsub' : last ⊆ lastEvβ := hlastβ_eq ▸ hsub
          exact Finset.max'_le _ _ _ fun y hy ↦ Finset.le_max' lastEvβ y (hsub' hy)
        subst heq_t
        exact ⟨hpart.1, lt_of_le_of_lt hmax_le hpart.2⟩
    · right
      rw [hsufβ] at he
      rw [hsufα]
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem he
      simp only [List.length_drop] at hk
      have hie' : i ∈ (S.events[(tβ + 1) + k]'(by omega)).items := by
        simpa [List.getElem_drop] using hie
      exact ⟨S.events[(tβ + 1) + k]'(by omega), mem_drop_of_ge (by omega) (by omega), hie'⟩

/-- Every item of a prefix extension `β` of `α` occurring in `S` either already appears in `α`
or appears in the projected sequence `S | α`. -/
public theorem items_prefixExt_subset_union_projSeq {S : UncertainSeq ι} {α β : Pattern ι}
    (hpref : α.IsPrefixExt β) (hocc : S.OccursIn β) :
    ∃ psα, projSeq S α = some psα ∧ β.itemsFinset ⊆ α.itemsFinset ∪ psα.itemsFinset := by
  have hoccα : S.OccursIn α := UncertainSeq.occursIn_of_isSubsequence hpref.isSubsequence hocc
  obtain ⟨psα, hαp⟩ := Option.isSome_iff_exists.mp ((projSeq_isSome_iff S α).mpr hoccα)
  refine ⟨psα, hαp, ?_⟩
  intro x hx
  rw [Finset.mem_union]
  by_cases hxα : x ∈ α.itemsFinset
  · exact Or.inl hxα
  · right
    rw [Pattern.mem_itemsFinset_iff] at hx
    obtain ⟨B, hBmem, hxB⟩ := hx
    obtain ⟨f, hf, hsubf⟩ := (S.occursIn_iff_exists_strictMono β).mp hocc
    by_cases hαnil : α.events = []
    · have hα_eq : α = Pattern.empty := (Pattern.eq_empty_iff α).mpr hαnil
      subst hα_eq
      rw [projSeq_empty] at hαp
      have hps := Option.some.inj hαp
      rw [← hps, ProjectedSeq.mem_itemsFinset_iff]
      right
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hBmem
      exact ⟨S.events[f ⟨idx, hidx⟩], List.getElem_mem _, hsubf ⟨idx, hidx⟩ hxB⟩
    · have hαne : α.Nonempty := (Pattern.nonempty_iff α).mpr hαnil
      obtain ⟨tα, htα, hpartα, hsufα, hminα⟩ := projSeq_spec_nonempty hαne hαp
      obtain ⟨init, tail, last, last', hαev, hβev, hsub, hgt⟩ :=
        events_split_of_prefixExt hαne hpref
      have hlen_le : α.events.length ≤ β.events.length := by
        rw [hαev, hβev]; simp
      have hlen_pos : 0 < α.events.length := List.length_pos_iff.mpr hαnil
      let fα : Fin α.events.length → Fin S.events.length :=
        fun k ↦ f ⟨k.val, lt_of_lt_of_le k.isLt hlen_le⟩
      have hfα : StrictMono fα := fun i j hij ↦ hf hij
      have hsubα : ∀ k, α.events[k] ⊆ (S.events[fα k]).items := fun k ↦ by
        have hk : α.events[k] ⊆ β.events[k.val]'(lt_of_lt_of_le k.isLt hlen_le) := by
          by_cases hlt : k.val < init.length
          · have h1 : α.events[k.val]'k.isLt = init[k.val]'hlt := by
              simp [hαev, List.getElem_append_left hlt]
            have h2 : β.events[k.val]'(lt_of_lt_of_le k.isLt hlen_le) = init[k.val]'hlt := by
              simp [hβev, List.append_assoc, List.getElem_append_left hlt]
            change α.events[k.val]'k.isLt ⊆ _
            rw [h1, h2]
          · have hkeq : k.val = init.length := by
              have hlen_α : α.events.length = init.length + 1 := by
                rw [hαev, List.length_append, List.length_singleton]
              have hklt : k.val < α.events.length := k.isLt
              omega
            have h1 : α.events[k.val]'k.isLt = last := by
              simp [hαev, hkeq]
            have h2 : β.events[k.val]'(lt_of_lt_of_le k.isLt hlen_le) = last' := by
              simp [hβev, List.append_assoc, hkeq]
            change α.events[k.val]'k.isLt ⊆ _
            rw [h1, h2]; exact hsub
        exact Finset.Subset.trans hk (hsubf ⟨k.val, lt_of_lt_of_le k.isLt hlen_le⟩)
      have htα_le : tα ≤ (fα ⟨α.events.length - 1, Nat.sub_lt hlen_pos Nat.one_pos⟩).val :=
        hminα fα hfα hsubα
      have hidx_last : α.events.length - 1 = init.length := by
        rw [hαev, List.length_append, List.length_singleton]; omega
      obtain ⟨idx, hidx, hBeq⟩ := List.getElem_of_mem hBmem
      have hxS : x ∈ (S.events[f ⟨idx, hidx⟩]).items := by
        have hsub_idx : β.events[idx]'hidx ⊆ (S.events[f ⟨idx, hidx⟩]).items :=
          hsubf ⟨idx, hidx⟩
        rw [hBeq] at hsub_idx
        exact hsub_idx hxB
      have hnot_init : ¬ idx < init.length := by
        intro hlt
        have hBinit : B ∈ α.events := by
          rw [← hBeq]
          simp only [hβev, List.append_assoc, List.getElem_append_left hlt]
          rw [hαev]
          exact List.mem_append_left _ (List.getElem_mem hlt)
        exact hxα ((Pattern.mem_itemsFinset_iff α x).mpr ⟨B, hBinit, hxB⟩)
      rw [ProjectedSeq.mem_itemsFinset_iff]
      by_cases hidx_eq : idx = init.length
      · have hBlast' : B = last' := by
          rw [← hBeq]; simp [hβev, List.append_assoc, hidx_eq]
        have hxnot_last : x ∉ last := by
          intro hxl
          exact hxα ((Pattern.mem_itemsFinset_iff α x).mpr ⟨last, by rw [hαev]; simp, hxl⟩)
        have hfi_ge : tα ≤ (f ⟨idx, hidx⟩).val := by
          have : f ⟨idx, hidx⟩ = fα ⟨α.events.length - 1, Nat.sub_lt hlen_pos Nat.one_pos⟩ := by
            simp [fα, hidx_last, hidx_eq]
          rw [this]; exact htα_le
        rcases lt_or_eq_of_le hfi_ge with hlt | heq
        · right
          rw [hsufα]
          exact ⟨S.events[f ⟨idx, hidx⟩], mem_drop_of_ge (by omega) (f ⟨idx, hidx⟩).isLt, hxS⟩
        · left
          have hlastα_eq : α.lastEvent = some last := by
            rw [Pattern.lastEvent_eq, hαev, List.getLast?_append_of_ne_nil _ (by simp)]; simp
          have hlast_ne : last.Nonempty := α.nonempty_events last (by rw [hαev]; simp)
          rw [hpartα last hlastα_eq hlast_ne, UncertainEvent.mem_items_restrictAbove]
          refine ⟨?_, ?_⟩
          · simpa [heq] using hxS
          · exact hgt x (hBlast' ▸ hxB) (last.max' hlast_ne) (Finset.max'_mem last hlast_ne)
              hxnot_last
      · have hidx_gt : init.length < idx := by omega
        have hinit_lt : init.length < β.events.length := by rw [hβev]; simp
        have hfi_gt : tα < (f ⟨idx, hidx⟩).val := by
          have hlt_f : (f ⟨init.length, hinit_lt⟩).val < (f ⟨idx, hidx⟩).val :=
            hf (show (⟨init.length, hinit_lt⟩ : Fin β.events.length) < ⟨idx, hidx⟩ from hidx_gt)
          have hfeq : f ⟨init.length, hinit_lt⟩ =
              fα ⟨α.events.length - 1, Nat.sub_lt hlen_pos Nat.one_pos⟩ := by
            simp [fα, hidx_last]
          rw [hfeq] at hlt_f
          omega
        right
        rw [hsufα]
        exact ⟨S.events[f ⟨idx, hidx⟩], mem_drop_of_ge (by omega) (f ⟨idx, hidx⟩).isLt, hxS⟩

/-! ### Upper-Bound Measures (Equations 1–4) -/

/-- Maximum probability of extending a prefix (with last event `lastEv`) by `step` inside a
projected sequence `ps`. -/
public noncomputable def maxProbInProj (ps : ProjectedSeq ι) (lastEv : Option (Finset ι))
    (step : ExtStep ι) : ℝ := by
  classical
  exact match step.kind with
  | .sExt => listMaxReal (ps.suffixEvents.map (fun e ↦ e.prob step.item))
  | .iExt =>
    let suffixMax :=
      match lastEv with
      | none => 0
      | some A =>
        listMaxReal ((ps.suffixEvents.filter (fun e ↦ A ⊆ e.items)).map
          (fun e ↦ e.prob step.item))
    max (ps.partialEvent.prob step.item) suffixMax

/-- `maxProbInProj` is nonnegative. -/
public theorem maxProbInProj_nonneg (ps : ProjectedSeq ι) (lastEv : Option (Finset ι))
    (step : ExtStep ι) : 0 ≤ maxProbInProj ps lastEv step := by
  classical
  unfold maxProbInProj
  cases step.kind with
  | sExt => exact listMaxReal_nonneg _
  | iExt => exact le_trans (ps.partialEvent.prob_nonneg step.item) (le_max_left _ _)

/-- `maxProbInProj` is at most `1`. -/
public theorem maxProbInProj_le_one (ps : ProjectedSeq ι) (lastEv : Option (Finset ι))
    (step : ExtStep ι) : maxProbInProj ps lastEv step ≤ 1 := by
  classical
  unfold maxProbInProj
  cases step.kind with
  | sExt =>
    exact listMaxReal_le zero_le_one fun x hx ↦ by
      rcases List.mem_map.mp hx with ⟨e, _, rfl⟩
      exact e.prob_le_one _
  | iExt =>
    apply max_le (ps.partialEvent.prob_le_one _)
    cases lastEv with
    | none => exact zero_le_one
    | some A =>
      exact listMaxReal_le zero_le_one fun x hx ↦ by
        rcases List.mem_map.mp hx with ⟨e, _, rfl⟩
        exact e.prob_le_one _

/-- Maximum probability `maxPr_{S | pref}(step)` of extension `step` in the projected sequence
`S | pref` (`0` if `pref` does not occur in `S`). -/
public noncomputable def maxProbInProjOpt (S : UncertainSeq ι) (pref : Pattern ι)
    (step : ExtStep ι) : ℝ :=
  match projSeq S pref with
  | none => 0
  | some ps => maxProbInProj ps pref.lastEvent step

/-- `maxProbInProjOpt` is nonnegative. -/
public theorem maxProbInProjOpt_nonneg (S : UncertainSeq ι) (pref : Pattern ι)
    (step : ExtStep ι) : 0 ≤ maxProbInProjOpt S pref step := by
  unfold maxProbInProjOpt
  cases projSeq S pref with
  | none => exact le_refl 0
  | some ps => exact maxProbInProj_nonneg ps pref.lastEvent step

/-- `maxProbInProjOpt` is at most `1`. -/
public theorem maxProbInProjOpt_le_one (S : UncertainSeq ι) (pref : Pattern ι)
    (step : ExtStep ι) : maxProbInProjOpt S pref step ≤ 1 := by
  unfold maxProbInProjOpt
  cases projSeq S pref with
  | none => exact zero_le_one
  | some ps => exact maxProbInProj_le_one ps pref.lastEvent step

/-- Evaluation of `maxProbInProj` on an `s-extension`. -/
public theorem maxProbInProj_sExt (ps : ProjectedSeq ι) (lastEv : Option (Finset ι)) (i : ι) :
    maxProbInProj ps lastEv ⟨.sExt, i⟩ =
      listMaxReal (ps.suffixEvents.map (fun e ↦ e.prob i)) := by
  classical
  simp [maxProbInProj]

/-- Evaluation of `maxProbInProj` on an `i-extension` when `lastEv = some A`. -/
public theorem maxProbInProj_iExt_some (ps : ProjectedSeq ι) (A : Finset ι) (i : ι) :
    maxProbInProj ps (some A) ⟨.iExt, i⟩ =
      max (ps.partialEvent.prob i)
        (listMaxReal ((ps.suffixEvents.filter (fun e ↦ by
          classical exact decide (A ⊆ e.items))).map (fun e ↦ e.prob i))) := by
  classical
  simp [maxProbInProj]

/-- Lower bound for `maxProbInProj` on an `s-extension` from any suffix event. -/
public theorem le_maxProbInProj_sExt {ps : ProjectedSeq ι} {lastEv : Option (Finset ι)}
    {e : UncertainEvent ι} (he : e ∈ ps.suffixEvents) (i : ι) :
    e.prob i ≤ maxProbInProj ps lastEv ⟨.sExt, i⟩ := by
  rw [maxProbInProj_sExt]
  exact le_listMaxReal (List.mem_map.mpr ⟨e, he, rfl⟩)

/-- Lower bound for `maxProbInProj` on an `i-extension` from the partial event. -/
public theorem partialEvent_le_maxProbInProj_iExt (ps : ProjectedSeq ι)
    (lastEv : Option (Finset ι)) (i : ι) :
    ps.partialEvent.prob i ≤ maxProbInProj ps lastEv ⟨.iExt, i⟩ := by
  classical
  simp [maxProbInProj]

/-- Lower bound for `maxProbInProj` on an `i-extension` from a matching suffix event. -/
public theorem suffixEvent_le_maxProbInProj_iExt {ps : ProjectedSeq ι} {A : Finset ι}
    {e : UncertainEvent ι} (he : e ∈ ps.suffixEvents) (hA : A ⊆ e.items) (i : ι) :
    e.prob i ≤ maxProbInProj ps (some A) ⟨.iExt, i⟩ := by
  classical
  unfold maxProbInProj
  apply le_trans _ (le_max_right _ _)
  exact le_listMaxReal (List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨he, decide_eq_true hA⟩, rfl⟩)

/-- `maxProbInProj` is bounded above by the maximum probability of `step.item` in `ps`. -/
public theorem maxProbInProj_le_maxItemProbInProj (ps : ProjectedSeq ι)
    (lastEv : Option (Finset ι)) (step : ExtStep ι) :
    maxProbInProj ps lastEv step ≤
      max (ps.partialEvent.prob step.item)
        (listMaxReal (ps.suffixEvents.map (fun e ↦ e.prob step.item))) := by
  classical
  unfold maxProbInProj
  cases step.kind with
  | sExt => exact le_max_right _ _
  | iExt =>
    apply max_le (le_max_left _ _)
    apply le_trans _ (le_max_right _ _)
    cases lastEv with
    | none => exact listMaxReal_nonneg _
    | some A =>
      apply listMaxReal_mono_subset
      intro x hx
      rcases List.mem_map.mp hx with ⟨e, he, rfl⟩
      exact List.mem_map.mpr ⟨e, (List.mem_filter.mp he).1, rfl⟩

/-- Evaluation of `maxProbInProjOpt` when `projSeq S pref = none`. -/
public theorem maxProbInProjOpt_of_none {S : UncertainSeq ι} {pref : Pattern ι}
    (h : projSeq S pref = none) (step : ExtStep ι) :
    maxProbInProjOpt S pref step = 0 := by
  simp [maxProbInProjOpt, h]

/-- Evaluation of `maxProbInProjOpt` when `projSeq S pref = some ps`. -/
public theorem maxProbInProjOpt_of_some {S : UncertainSeq ι} {pref : Pattern ι}
    {ps : ProjectedSeq ι} (h : projSeq S pref = some ps) (step : ExtStep ι) :
    maxProbInProjOpt S pref step = maxProbInProj ps pref.lastEvent step := by
  simp [maxProbInProjOpt, h]

/-- Maximum probability `P̂_{DB | pref}(step)` of an extension step across the projected
database `DB | pref` (Section 3, Equation 1). -/
public noncomputable def pHat (DB : UncertainDB ι) (pref : Pattern ι) (step : ExtStep ι) : ℝ :=
  listMaxReal (DB.map (fun S ↦ maxProbInProjOpt S pref step))

/-- Equation expressing `pHat` as `listMaxReal` over `DB`. -/
public theorem pHat_eq (DB : UncertainDB ι) (pref : Pattern ι) (step : ExtStep ι) :
    pHat DB pref step = listMaxReal (DB.map (fun S ↦ maxProbInProjOpt S pref step)) := by rfl

/-- Upper bound criterion for `pHat`. -/
public theorem pHat_le {DB : UncertainDB ι} {pref : Pattern ι} {step : ExtStep ι} {B : ℝ}
    (hB : 0 ≤ B) (h : ∀ S ∈ DB, maxProbInProjOpt S pref step ≤ B) :
    pHat DB pref step ≤ B := by
  unfold pHat
  apply listMaxReal_le hB
  intro x hx
  rcases List.mem_map.mp hx with ⟨S, hS, rfl⟩
  exact h S hS

/-- `pHat` is nonnegative. -/
public theorem pHat_nonneg (DB : UncertainDB ι) (pref : Pattern ι) (step : ExtStep ι) :
    0 ≤ pHat DB pref step :=
  listMaxReal_nonneg _

/-- `pHat` is at most `1`. -/
public theorem pHat_le_one (DB : UncertainDB ι) (pref : Pattern ι) (step : ExtStep ι) :
    pHat DB pref step ≤ 1 :=
  listMaxReal_le zero_le_one fun x hx ↦ by
    rcases List.mem_map.mp hx with ⟨S, _, rfl⟩
    exact maxProbInProjOpt_le_one S pref step

/-- For every sequence `S ∈ DB`, `maxProbInProjOpt S pref step ≤ pHat DB pref step`. -/
public theorem maxProbInProjOpt_le_pHat {DB : UncertainDB ι} {S : UncertainSeq ι} (hS : S ∈ DB)
    (pref : Pattern ι) (step : ExtStep ι) :
    maxProbInProjOpt S pref step ≤ pHat DB pref step :=
  le_listMaxReal (List.mem_map.mpr ⟨S, hS, rfl⟩)

/-- Helper accumulating the product `∏_{k} P̂_{DB | α_{k-1}}(step_k)` along a step list. -/
private noncomputable def maxPrAux (DB : UncertainDB ι) (pref : Pattern ι) :
    List (ExtStep ι) → ℝ
  | [] => 1
  | s :: rest => pHat DB pref s * maxPrAux DB (pref.extend s) rest

private theorem maxPrAux_nonneg (DB : UncertainDB ι) (pref : Pattern ι)
    (steps : List (ExtStep ι)) : 0 ≤ maxPrAux DB pref steps := by
  induction steps generalizing pref with
  | nil => exact zero_le_one
  | cons s rest ih => exact mul_nonneg (pHat_nonneg DB pref s) (ih (pref.extend s))

private theorem maxPrAux_le_one (DB : UncertainDB ι) (pref : Pattern ι)
    (steps : List (ExtStep ι)) : maxPrAux DB pref steps ≤ 1 := by
  induction steps generalizing pref with
  | nil => exact le_refl 1
  | cons s rest ih =>
    calc
      pHat DB pref s * maxPrAux DB (pref.extend s) rest
          ≤ 1 * 1 := mul_le_mul (pHat_le_one DB pref s) (ih _) (maxPrAux_nonneg _ _ _) zero_le_one
      _ = 1 := mul_one 1

private theorem maxPrAux_append (DB : UncertainDB ι) (pref : Pattern ι)
    (l₁ l₂ : List (ExtStep ι)) :
    maxPrAux DB pref (l₁ ++ l₂) =
      maxPrAux DB pref l₁ * maxPrAux DB (l₁.foldl Pattern.extend pref) l₂ := by
  induction l₁ generalizing pref with
  | nil => simp [maxPrAux]
  | cons s rest ih =>
    simp only [List.cons_append, maxPrAux, List.foldl_cons, ih, mul_assoc]

/-- Maximum possible probability `maxPr(α)` of pattern `α` in database `DB` (Equation 1,
`main.tex:221`). -/
public noncomputable def maxPr (DB : UncertainDB ι) (α : Pattern ι) : ℝ :=
  maxPrAux DB Pattern.empty α.toSteps

/-- `maxPr` of the empty pattern is `1`. -/
@[simp]
public theorem maxPr_empty (DB : UncertainDB ι) : maxPr DB Pattern.empty = 1 := by
  simp [maxPr, maxPrAux]

/-- `maxPr` is nonnegative. -/
public theorem maxPr_nonneg (DB : UncertainDB ι) (α : Pattern ι) : 0 ≤ maxPr DB α :=
  maxPrAux_nonneg DB Pattern.empty α.toSteps

/-- `maxPr` is at most `1`. -/
public theorem maxPr_le_one (DB : UncertainDB ι) (α : Pattern ι) : maxPr DB α ≤ 1 :=
  maxPrAux_le_one DB Pattern.empty α.toSteps

/-- Inductive factorization of `maxPr` along the last extension step. -/
public theorem maxPr_eq_init_mul_pHat {DB : UncertainDB ι} {α : Pattern ι} {s : ExtStep ι}
    (hs : α.lastStep? = some s) :
    maxPr DB α = maxPr DB α.init * pHat DB α.init s := by
  unfold maxPr
  rw [Pattern.toSteps_eq_init_append hs, maxPrAux_append]
  have hfold : α.init.toSteps.foldl Pattern.extend Pattern.empty = α.init := by
    rw [← Pattern.ofSteps_eq, Pattern.ofSteps_toSteps]
  rw [hfold]
  simp [maxPrAux]

/-- Anti-monotonicity of `maxPr` under prefix extension (Section 3, line 223). -/
public theorem maxPr_antitone_prefixExt (DB : UncertainDB ι) {α β : Pattern ι}
    (hpref : α.IsPrefixExt β) : maxPr DB β ≤ maxPr DB α := by
  rcases (Pattern.isPrefixExt_iff α β).mp hpref with ⟨tail, htail⟩
  unfold maxPr
  rw [← htail, maxPrAux_append]
  have hfold : α.toSteps.foldl Pattern.extend Pattern.empty = α := by
    rw [← Pattern.ofSteps_eq, Pattern.ofSteps_toSteps]
  rw [hfold]
  calc
    maxPrAux DB Pattern.empty α.toSteps * maxPrAux DB α tail
        ≤ maxPrAux DB Pattern.empty α.toSteps * 1 :=
          mul_le_mul_of_nonneg_left (maxPrAux_le_one DB α tail) (maxPrAux_nonneg _ _ _)
    _ = maxPrAux DB Pattern.empty α.toSteps := mul_one _

/-- Proposed expected-support upper bound `expSup^{cap}(α)` (Equation 2, `main.tex:227`).
Returns `|DB|` for the empty pattern. -/
public noncomputable def expSupCap (DB : UncertainDB ι) (α : Pattern ι) : ℝ :=
  match α.lastStep? with
  | none => (DB.length : ℝ)
  | some s =>
    maxPr DB α.init * (DB.map (fun S ↦ maxProbInProjOpt S α.init s)).sum

/-- `expSupCap` formula when `α.lastStep? = some s`. -/
public theorem expSupCap_eq_of_lastStep {DB : UncertainDB ι} {α : Pattern ι} {s : ExtStep ι}
    (hs : α.lastStep? = some s) :
    expSupCap DB α = maxPr DB α.init * (DB.map (fun S ↦ maxProbInProjOpt S α.init s)).sum := by
  simp [expSupCap, hs]

/-- `expSupCap` is nonnegative. -/
public theorem expSupCap_nonneg (DB : UncertainDB ι) (α : Pattern ι) : 0 ≤ expSupCap DB α := by
  unfold expSupCap
  cases α.lastStep? with
  | none => exact Nat.cast_nonneg _
  | some s =>
    apply mul_nonneg (maxPr_nonneg DB α.init)
    exact List.sum_nonneg fun x hx ↦ by
      rcases List.mem_map.mp hx with ⟨S, _, rfl⟩
      exact maxProbInProjOpt_nonneg S α.init s

/-- Number of projected sequences in `DB | pref` where extension `step` occurs with positive
probability. -/
public noncomputable def projItemSupport (DB : UncertainDB ι) (pref : Pattern ι)
    (step : ExtStep ι) : ℕ := by
  classical
  exact (DB.filter (fun S ↦ 0 < maxProbInProjOpt S pref step)).length

/-- Projected-database `uWSequence` upper bound `expSupport^{top}` (Lemma 2, `main.tex:247`). -/
public noncomputable def expSupportTopProj (DB : UncertainDB ι) (α : Pattern ι) : ℝ :=
  match α.lastStep? with
  | none => (DB.length : ℝ)
  | some s =>
    maxPr DB α.init * pHat DB α.init s * (projItemSupport DB α.init s : ℝ)

/-- Maximum probability of item `i` across the entire database `DB`. -/
public noncomputable def maxItemProb (DB : UncertainDB ι) (i : ι) : ℝ :=
  listMaxReal (DB.map (fun S ↦ listMaxReal (S.events.map (fun e ↦ e.prob i))))

omit [LinearOrder ι] in
/-- Equation expressing `maxItemProb` via `listMaxReal`. -/
public theorem maxItemProb_eq (DB : UncertainDB ι) (i : ι) :
    maxItemProb DB i =
      listMaxReal (DB.map (fun S ↦ listMaxReal (S.events.map (fun e ↦ e.prob i)))) := by rfl

/-- Support count of item `i` across the entire database `DB`. -/
public noncomputable def itemSupport (DB : UncertainDB ι) (i : ι) : ℕ := by
  classical
  exact (DB.filter (fun S ↦ ∃ e ∈ S.events, i ∈ e.items)).length

/-- Global-database `uWSequence` upper bound `expSupport^{top}` (Lemma 2 footnote,
`main.tex:247`). -/
public noncomputable def expSupportTopGlobal (DB : UncertainDB ι) (α : Pattern ι) : ℝ :=
  match α.lastStep? with
  | none => (DB.length : ℝ)
  | some s =>
    maxPr DB α.init * maxItemProb DB s.item * (itemSupport DB s.item : ℝ)

/-- Maximum weight `mxW_s(α)` of all items appearing in sequence `α` (Section 3, line 271). -/
public noncomputable def mxWSeq (w : ι → ℝ) (α : Pattern ι) : ℝ :=
  listMaxReal ((α.itemsFinset.sort (· ≤ ·)).map w)

/-- Every item in `α` has weight at most `mxWSeq w α`. -/
public theorem weight_le_mxWSeq {w : ι → ℝ} {α : Pattern ι} {i : ι} (hi : i ∈ α.itemsFinset) :
    w i ≤ mxWSeq w α :=
  le_listMaxReal (List.mem_map.mpr ⟨i, (Finset.mem_sort _).mpr hi, rfl⟩)

/-- `mxWSeq` is nonnegative. -/
public theorem mxWSeq_nonneg (w : ι → ℝ) (α : Pattern ι) : 0 ≤ mxWSeq w α :=
  listMaxReal_nonneg _

/-- Upper bound criterion for `mxWSeq`. -/
public theorem mxWSeq_le {w : ι → ℝ} {α : Pattern ι} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i ∈ α.itemsFinset, w i ≤ B) : mxWSeq w α ≤ B :=
  listMaxReal_le hB fun x hx ↦ by
    rcases List.mem_map.mp hx with ⟨i, hi, rfl⟩
    exact h i ((Finset.mem_sort _).mp hi)

/-- Finite set of all items occurring in the projected database `DB | α`. -/
public noncomputable def projDBItems (DB : UncertainDB ι) (α : Pattern ι) : Finset ι :=
  DB.foldr (fun S acc ↦
    match projSeq S α with
    | none => acc
    | some ps => ps.itemsFinset ∪ acc) ∅

/-- Membership in `projDBItems DB α`. -/
public theorem mem_projDBItems_iff (DB : UncertainDB ι) (α : Pattern ι) (i : ι) :
    i ∈ projDBItems DB α ↔ ∃ S ∈ DB, ∃ ps, projSeq S α = some ps ∧ i ∈ ps.itemsFinset := by
  unfold projDBItems
  induction DB with
  | nil => simp
  | cons S rest ih =>
    simp only [List.foldr_cons, List.mem_cons, exists_eq_or_imp]
    cases hS : projSeq S α with
    | none => simp [ih]
    | some ps => simp [Finset.mem_union, ih]

/-- Maximum weight `mxW_{DB}(DB | α)` of all items occurring in `DB | α` (Equation 3,
`main.tex:268`). -/
public noncomputable def mxWDB (DB : UncertainDB ι) (w : ι → ℝ) (α : Pattern ι) : ℝ :=
  listMaxReal (((projDBItems DB α).sort (· ≤ ·)).map w)

/-- Every item in `DB | α` has weight at most `mxWDB DB w α`. -/
public theorem weight_le_mxWDB {DB : UncertainDB ι} {w : ι → ℝ} {α : Pattern ι} {i : ι}
    (hi : i ∈ projDBItems DB α) : w i ≤ mxWDB DB w α :=
  le_listMaxReal (List.mem_map.mpr ⟨i, (Finset.mem_sort _).mpr hi, rfl⟩)

/-- `mxWDB` is nonnegative. -/
public theorem mxWDB_nonneg (DB : UncertainDB ι) (w : ι → ℝ) (α : Pattern ι) :
    0 ≤ mxWDB DB w α :=
  listMaxReal_nonneg _

/-- Upper bound criterion for `mxWDB`. -/
public theorem mxWDB_le {DB : UncertainDB ι} {w : ι → ℝ} {α : Pattern ι} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i ∈ projDBItems DB α, w i ≤ B) : mxWDB DB w α ≤ B :=
  listMaxReal_le hB fun x hx ↦ by
    rcases List.mem_map.mp hx with ⟨i, hi, rfl⟩
    exact h i ((Finset.mem_sort _).mp hi)

/-- Weight upper bound `wgt^{cap}(α) = max(mxW_{DB}(DB | α), mxW_s(α))` (Equation 3,
`main.tex:268`). -/
public noncomputable def wgtCap (DB : UncertainDB ι) (w : ι → ℝ) (α : Pattern ι) : ℝ :=
  max (mxWDB DB w α) (mxWSeq w α)

/-- `wgtCap` is nonnegative. -/
public theorem wgtCap_nonneg (DB : UncertainDB ι) (w : ι → ℝ) (α : Pattern ι) :
    0 ≤ wgtCap DB w α :=
  le_trans (mxWDB_nonneg DB w α) (le_max_left _ _)

/-- Weighted expected-support upper bound `wExpSup^{cap}(α) = expSup^{cap}(α) * wgt^{cap}(α)`
(Equation 4, `main.tex:303`). -/
public noncomputable def wExpSupCap (DB : UncertainDB ι) (w : ι → ℝ) (α : Pattern ι) : ℝ :=
  expSupCap DB α * wgtCap DB w α

/-- `wExpSupCap` is nonnegative. -/
public theorem wExpSupCap_nonneg (DB : UncertainDB ι) (w : ι → ℝ) (α : Pattern ι) :
    0 ≤ wExpSupCap DB w α :=
  mul_nonneg (expSupCap_nonneg DB α) (wgtCap_nonneg DB w α)

/-- Maximum probability of item `i` anywhere in projected sequence `ps` (partial event or any
suffix event). -/
public def maxItemProbInProj (ps : ProjectedSeq ι) (i : ι) : ℝ :=
  max (ps.partialEvent.prob i) (listMaxReal (ps.suffixEvents.map (fun e ↦ e.prob i)))

/-- Expected support of item `i` inside the projected database `DB | α`. -/
public noncomputable def projItemExpSup (DB : UncertainDB ι) (α : Pattern ι) (i : ι) : ℝ :=
  (DB.map (fun S ↦
    match projSeq S α with
    | none => 0
    | some ps => maxItemProbInProj ps i)).sum

/-- Weighted expected support of item `i` inside the projected database `DB | α`. -/
public noncomputable def projItemWES (DB : UncertainDB ι) (w : ι → ℝ) (α : Pattern ι) (i : ι) :
    ℝ :=
  projItemExpSup DB α i * w i

/-- Threshold-filtered maximum weight of items in `DB | α` whose projected weighted expected
support meets `threshold` (capturing the "frequent items in `DB | α`" reading of Section 3,
line 271). -/
public noncomputable def mxWDBFreq (DB : UncertainDB ι) (w : ι → ℝ) (threshold : ℝ)
    (α : Pattern ι) : ℝ := by
  classical
  exact listMaxReal ((((projDBItems DB α).filter
    (fun i ↦ threshold ≤ projItemWES DB w α i)).sort (· ≤ ·)).map w)

/-- Threshold-filtered weight upper bound `wgt^{cap}` using `mxWDBFreq`. -/
public noncomputable def wgtCapFreq (DB : UncertainDB ι) (w : ι → ℝ) (threshold : ℝ)
    (α : Pattern ι) : ℝ :=
  max (mxWDBFreq DB w threshold α) (mxWSeq w α)

/-- Threshold-filtered weighted expected-support upper bound using `wgtCapFreq`. -/
public noncomputable def wExpSupCapFreq (DB : UncertainDB ι) (w : ι → ℝ) (threshold : ℝ)
    (α : Pattern ι) : ℝ :=
  expSupCap DB α * wgtCapFreq DB w threshold α

/-- Evaluation of `expSupCap` when `α.lastStep? = none`. -/
public theorem expSupCap_of_lastStep_none {DB : UncertainDB ι} {α : Pattern ι}
    (hs : α.lastStep? = none) : expSupCap DB α = (DB.length : ℝ) := by
  simp [expSupCap, hs]

/-- Evaluation of `expSupportTopProj` when `α.lastStep? = none`. -/
public theorem expSupportTopProj_of_lastStep_none {DB : UncertainDB ι} {α : Pattern ι}
    (hs : α.lastStep? = none) : expSupportTopProj DB α = (DB.length : ℝ) := by
  simp [expSupportTopProj, hs]

/-- Evaluation of `expSupportTopGlobal` when `α.lastStep? = none`. -/
public theorem expSupportTopGlobal_of_lastStep_none {DB : UncertainDB ι} {α : Pattern ι}
    (hs : α.lastStep? = none) : expSupportTopGlobal DB α = (DB.length : ℝ) := by
  simp [expSupportTopGlobal, hs]

/-- Equation expressing `projItemSupport` via `List.filter`. -/
public theorem projItemSupport_eq (DB : UncertainDB ι) (pref : Pattern ι) (step : ExtStep ι) :
    projItemSupport DB pref step =
      (DB.filter (fun S ↦ by
        classical exact decide (0 < maxProbInProjOpt S pref step))).length := by
  classical
  rfl

omit [LinearOrder ι] in
/-- `maxItemProb` is nonnegative. -/
public theorem maxItemProb_nonneg (DB : UncertainDB ι) (i : ι) : 0 ≤ maxItemProb DB i :=
  listMaxReal_nonneg _

/-- Evaluation of `expSupportTopProj` when `α.lastStep? = some s`. -/
public theorem expSupportTopProj_eq_of_lastStep {DB : UncertainDB ι} {α : Pattern ι}
    {s : ExtStep ι} (hs : α.lastStep? = some s) :
    expSupportTopProj DB α =
      maxPr DB α.init * pHat DB α.init s * (projItemSupport DB α.init s : ℝ) := by
  simp [expSupportTopProj, hs]

/-- Evaluation of `expSupportTopGlobal` when `α.lastStep? = some s`. -/
public theorem expSupportTopGlobal_eq_of_lastStep {DB : UncertainDB ι} {α : Pattern ι}
    {s : ExtStep ι} (hs : α.lastStep? = some s) :
    expSupportTopGlobal DB α =
      maxPr DB α.init * maxItemProb DB s.item * (itemSupport DB s.item : ℝ) := by
  simp [expSupportTopGlobal, hs]

/-- `pHat DB pref step ≤ maxItemProb DB step.item`. -/
public theorem pHat_le_maxItemProb (DB : UncertainDB ι) (pref : Pattern ι) (step : ExtStep ι) :
    pHat DB pref step ≤ maxItemProb DB step.item := by
  unfold pHat maxItemProb
  apply listMaxReal_le (listMaxReal_nonneg _)
  intro x hx
  rcases List.mem_map.mp hx with ⟨S, hS, rfl⟩
  apply le_trans _ (le_listMaxReal (List.mem_map.mpr ⟨S, hS, rfl⟩))
  cases hproj : projSeq S pref with
  | none =>
    rw [maxProbInProjOpt_of_none hproj]
    exact listMaxReal_nonneg _
  | some ps =>
    rw [maxProbInProjOpt_of_some hproj]
    apply le_trans (maxProbInProj_le_maxItemProbInProj ps pref.lastEvent step)
    by_cases hnil : pref.events = []
    · have hp : pref = Pattern.empty := (Pattern.eq_empty_iff pref).mpr hnil
      subst hp
      rw [projSeq_empty] at hproj
      have hps := Option.some.inj hproj
      rw [← hps]
      simp [max_eq_right (listMaxReal_nonneg _)]
    · have hne : pref.Nonempty := (Pattern.nonempty_iff pref).mpr hnil
      obtain ⟨t, ht, hpart, hsuf, _⟩ := projSeq_spec_nonempty hne hproj
      have hlast_some := (Pattern.lastEvent_isSome_iff pref).mpr hne
      obtain ⟨lastEv, hlast⟩ := Option.isSome_iff_exists.mp hlast_some
      have hlast_ne : lastEv.Nonempty := by
        rw [Pattern.lastEvent_eq, List.getLast?_eq_getLast_of_ne_nil hnil] at hlast
        rw [← Option.some.inj hlast]
        exact pref.nonempty_events _ (List.getLast_mem hnil)
      apply max_le
      · rw [hpart lastEv hlast hlast_ne, UncertainEvent.restrictAbove_prob]
        split_ifs
        · exact le_listMaxReal (List.mem_map.mpr ⟨S.events[t]'ht, List.getElem_mem ht, rfl⟩)
        · exact listMaxReal_nonneg _
      · rw [hsuf]
        apply listMaxReal_mono_subset
        intro y hy
        rcases List.mem_map.mp hy with ⟨e, he, rfl⟩
        exact List.mem_map.mpr ⟨e, List.mem_of_mem_drop he, rfl⟩

/-- `projItemSupport DB pref step ≤ itemSupport DB step.item`. -/
public theorem projItemSupport_le_itemSupport (DB : UncertainDB ι) (pref : Pattern ι)
    (step : ExtStep ι) :
    projItemSupport DB pref step ≤ itemSupport DB step.item := by
  classical
  unfold projItemSupport itemSupport
  induction DB with
  | nil => simp
  | cons S rest ih =>
    simp only [List.filter_cons]
    by_cases h1 : 0 < maxProbInProjOpt S pref step
    · have h2 : ∃ e ∈ S.events, step.item ∈ e.items := by
        cases hproj : projSeq S pref with
        | none => rw [maxProbInProjOpt_of_none hproj] at h1; linarith
        | some ps =>
          rw [maxProbInProjOpt_of_some hproj] at h1
          have hle := maxProbInProj_le_maxItemProbInProj ps pref.lastEvent step
          have hpos_m : 0 < max (ps.partialEvent.prob step.item)
              (listMaxReal (ps.suffixEvents.map (fun e ↦ e.prob step.item))) :=
            lt_of_lt_of_le h1 hle
          have hmem_ps : step.item ∈ ps.itemsFinset := by
            rw [ProjectedSeq.mem_itemsFinset_iff]
            rcases lt_max_iff.mp hpos_m with hp | hs
            · exact Or.inl ((ps.partialEvent.prob_pos_iff _).mp hp)
            · obtain ⟨y, hy, hyeq⟩ := exists_eq_listMaxReal_of_pos hs
              rcases List.mem_map.mp hy with ⟨e, he, rfl⟩
              exact Or.inr ⟨e, he, (e.prob_pos_iff _).mp (hyeq ▸ hs)⟩
          have hsub : ps.itemsFinset ⊆
              (⟨UncertainEvent.empty, S.events⟩ : ProjectedSeq ι).itemsFinset := by
            have hp0 : Pattern.empty.IsPrefixExt pref := by
              rw [Pattern.isPrefixExt_iff, Pattern.toSteps_empty]; exact List.nil_prefix
            obtain ⟨ps0, h0, hsub0⟩ := projSeq_items_subset_of_prefixExt hp0 hproj
            rw [projSeq_empty] at h0
            rw [← Option.some.inj h0] at hsub0
            exact hsub0
          have hmem0 := hsub hmem_ps
          rw [ProjectedSeq.mem_itemsFinset_iff] at hmem0
          rcases hmem0 with hbot | hex
          · simp at hbot
          · exact hex
      simpa [h1, h2] using ih
    · by_cases h2 : ∃ e ∈ S.events, step.item ∈ e.items
      · simp only [decide_eq_false h1, decide_eq_true h2, Bool.false_eq_true, ↓reduceIte,
          List.length_cons]
        exact Nat.le_succ_of_le ih
      · simpa [h1, h2] using ih

/-- `wgtCap` unfolding equation. -/
public theorem wgtCap_eq (DB : UncertainDB ι) (w : ι → ℝ) (α : Pattern ι) :
    wgtCap DB w α = max (mxWDB DB w α) (mxWSeq w α) := by rfl

/-- `wExpSupCap` unfolding equation. -/
public theorem wExpSupCap_eq (DB : UncertainDB ι) (w : ι → ℝ) (α : Pattern ι) :
    wExpSupCap DB w α = expSupCap DB α * wgtCap DB w α := by rfl

/-- `wgtCapFreq` unfolding equation. -/
public theorem wgtCapFreq_eq (DB : UncertainDB ι) (w : ι → ℝ) (threshold : ℝ) (α : Pattern ι) :
    wgtCapFreq DB w threshold α = max (mxWDBFreq DB w threshold α) (mxWSeq w α) := by rfl

/-- `wExpSupCapFreq` unfolding equation. -/
public theorem wExpSupCapFreq_eq (DB : UncertainDB ι) (w : ι → ℝ) (threshold : ℝ)
    (α : Pattern ι) :
    wExpSupCapFreq DB w threshold α = expSupCap DB α * wgtCapFreq DB w threshold α := by rfl

/-- Any item in `DB | α` meeting the threshold has weight at most `mxWDBFreq DB w threshold α`. -/
public theorem weight_le_mxWDBFreq {DB : UncertainDB ι} {w : ι → ℝ} {threshold : ℝ}
    {α : Pattern ι} {i : ι} (hi : i ∈ projDBItems DB α)
    (hfreq : threshold ≤ projItemWES DB w α i) :
    w i ≤ mxWDBFreq DB w threshold α := by
  classical
  unfold mxWDBFreq
  apply le_listMaxReal
  refine List.mem_map.mpr ⟨i, ?_, rfl⟩
  rw [Finset.mem_sort]
  exact Finset.mem_filter.mpr ⟨hi, hfreq⟩

/-- `mxWDBFreq` is nonnegative. -/
public theorem mxWDBFreq_nonneg (DB : UncertainDB ι) (w : ι → ℝ) (threshold : ℝ)
    (α : Pattern ι) : 0 ≤ mxWDBFreq DB w threshold α := by
  classical
  exact listMaxReal_nonneg _

omit [LinearOrder ι] in
/-- `maxItemProbInProj` is nonnegative. -/
public theorem maxItemProbInProj_nonneg (ps : ProjectedSeq ι) (i : ι) :
    0 ≤ maxItemProbInProj ps i :=
  le_trans (ps.partialEvent.prob_nonneg i) (le_max_left _ _)

omit [LinearOrder ι] in
/-- Lower bound for `maxItemProbInProj` from the partial event. -/
public theorem partialEvent_le_maxItemProbInProj (ps : ProjectedSeq ι) (i : ι) :
    ps.partialEvent.prob i ≤ maxItemProbInProj ps i :=
  le_max_left _ _

omit [LinearOrder ι] in
/-- Lower bound for `maxItemProbInProj` from any suffix event. -/
public theorem suffixEvent_le_maxItemProbInProj {ps : ProjectedSeq ι} {e : UncertainEvent ι}
    (he : e ∈ ps.suffixEvents) (i : ι) :
    e.prob i ≤ maxItemProbInProj ps i :=
  le_trans (le_listMaxReal (List.mem_map.mpr ⟨e, he, rfl⟩)) (le_max_right _ _)

/-- `projItemWES` equation. -/
public theorem projItemWES_eq (DB : UncertainDB ι) (w : ι → ℝ) (α : Pattern ι) (i : ι) :
    projItemWES DB w α i = projItemExpSup DB α i * w i := by rfl

/-- `projItemExpSup` equation. -/
public theorem projItemExpSup_eq (DB : UncertainDB ι) (α : Pattern ι) (i : ι) :
    projItemExpSup DB α i =
      (DB.map (fun S ↦
        match projSeq S α with
        | none => 0
        | some ps => maxItemProbInProj ps i)).sum := by rfl

end PrefixProjection

end Papers.arxiv_2404_01347
