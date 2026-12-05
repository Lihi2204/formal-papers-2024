module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Kosolobov, "Closed Repeats",
   arXiv:2410.00209, https://arxiv.org/abs/2410.00209. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_00209.StaticYFast
public import Papers.arxiv_2410_00209.EpochBucket

import Papers.arxiv_2410_00209.BucketSweepAux

/-!
# Auxiliary Builders for Linear-Space Persistent Predecessor

This internal module provides the auxiliary timestamp, payload, and small-regime builders
used by `Papers.arxiv_2410_00209.PersistentPred`:

* `yfast_pred_reverse_eq_histLatest`: bridges `StaticYFast.pred` on a reversed descending-step
  history list to `BucketSweep.histLatest`.
* `stepAtTime` and `buildTimeSteps`: maps monotone timestamps `< 2 ^ wT` to sweep step counts
  in `O(log wT)` time and `O(E)` words.
* `activePayloadAt` and `buildPayloadLogs`: records per-key payload history in `O(E) + ∑ pSpace`
  words for `O(log log E)` persistent lookup.
* `buildSmallEpochLog`: single-epoch bitmask history for the small regime `events.length ≤ 4 * w`.

## Main definitions

* `Papers.arxiv_2410_00209.PersistentPredAux.stepAtTime`
* `Papers.arxiv_2410_00209.PersistentPredAux.buildTimeSteps`
* `Papers.arxiv_2410_00209.PersistentPredAux.activePayloadAt`
* `Papers.arxiv_2410_00209.PersistentPredAux.buildPayloadLogs`
* `Papers.arxiv_2410_00209.PersistentPredAux.buildSmallEpochLog`

## Main results

* `Papers.arxiv_2410_00209.PersistentPredAux.yfast_pred_reverse_eq_histLatest`
* `Papers.arxiv_2410_00209.PersistentPredAux.timeToStep_pred_eq`
* `Papers.arxiv_2410_00209.PersistentPredAux.buildPayloadLogs_spec`
* `Papers.arxiv_2410_00209.PersistentPredAux.buildSmallEpochLog_spec`
-/

public section

namespace Papers.arxiv_2410_00209

namespace PersistentPredAux

open BucketSweep

/-! ## Bridging `StaticYFast` on Reversed History Lists to `histLatest` -/

private theorem histLatest_spec_desc {α : Type} {h : List (ℕ × α)}
    (hdesc : (h.map Prod.fst).Pairwise (· > ·)) (t : ℕ) :
    (∀ p, histLatest h t = some p ↔
      ∃ q ∈ h, q.1 ≤ t ∧ q.2 = p ∧ ∀ r ∈ h, r.1 ≤ t → r.1 ≤ q.1) ∧
    (histLatest h t = none ↔ ∀ q ∈ h, t < q.1) := by
  induction h with
  | nil => simp [histLatest]
  | cons a rest ih =>
    rw [List.map_cons, List.pairwise_cons] at hdesc
    obtain ⟨ih_some, ih_none⟩ := ih hdesc.2
    have ha_gt : ∀ r ∈ rest, r.1 < a.1 := fun r hr => hdesc.1 r.1 (List.mem_map_of_mem hr)
    by_cases hat : a.1 ≤ t
    · have hhl := histLatest_cons_of_le (h := rest) (v := a.2) hat
      refine ⟨fun p => ?_, ?_⟩
      · rw [hhl]
        constructor
        · intro hp; obtain rfl := Option.some.inj hp
          refine ⟨a, List.mem_cons_self, hat, rfl, fun r hr _ => ?_⟩
          rcases List.mem_cons.mp hr with rfl | hrest
          · exact le_rfl
          · exact le_of_lt (ha_gt r hrest)
        · rintro ⟨q, hq, _, rfl, hmax⟩
          rcases List.mem_cons.mp hq with rfl | hrest
          · rfl
          · have := hmax a List.mem_cons_self hat; have := ha_gt q hrest; omega
      · rw [hhl]
        simp only [reduceCtorEq, false_iff, not_forall, not_lt]
        exact ⟨a, List.mem_cons_self, hat⟩
    · have hgt : t < a.1 := by omega
      have hhl := histLatest_cons_of_gt (h := rest) (v := a.2) hgt
      refine ⟨fun p => ?_, ?_⟩
      · rw [hhl, ih_some p]
        constructor
        · rintro ⟨q, hq, hqt, rfl, hmax⟩
          refine ⟨q, List.mem_cons_of_mem _ hq, hqt, rfl, fun r hr hrt => ?_⟩
          rcases List.mem_cons.mp hr with rfl | hrest
          · omega
          · exact hmax r hrest hrt
        · rintro ⟨q, hq, hqt, rfl, hmax⟩
          rcases List.mem_cons.mp hq with rfl | hrest
          · omega
          · exact ⟨q, hrest, hqt, rfl, fun r hr hrt => hmax r (List.mem_cons_of_mem _ hr) hrt⟩
      · rw [hhl, ih_none]
        simp only [List.mem_cons, forall_eq_or_imp, hgt, true_and]

/-- Querying `StaticYFast.build wE h.reverse` at `step` agrees exactly with `histLatest h step`. -/
theorem yfast_pred_reverse_eq_histLatest {V : Type} {wE : ℕ} (hwE : 1 ≤ wE) {h : List (ℕ × V)}
    (hdesc : (h.map Prod.fst).Pairwise (· > ·)) (hbd : ∀ q ∈ h, q.1 < 2 ^ wE) (step : ℕ) :
    (((StaticYFast.build wE h.reverse).pred step).ret).map Prod.snd = histLatest h step := by
  have hasc : (h.reverse.map Prod.fst).Pairwise (· < ·) := by
    rw [List.map_reverse, List.pairwise_reverse]
    simpa [gt_iff_lt] using hdesc
  have hbd' : ∀ q ∈ h.reverse, q.1 < 2 ^ wE := fun q hq => hbd q (List.mem_reverse.mp hq)
  obtain ⟨hyf_some, hyf_none⟩ := StaticYFast.pred_build_spec hwE hasc hbd' step
  obtain ⟨hhl_some, hhl_none⟩ := histLatest_spec_desc hdesc step
  cases hres : ((StaticYFast.build wE h.reverse).pred step).ret with
  | none =>
    simp only [Option.map_none]
    symm; rw [hhl_none]
    intro q hq
    exact hyf_none.mp hres q (List.mem_reverse.mpr hq)
  | some p =>
    simp only [Option.map_some]
    obtain ⟨hp_mem, hp_le, hp_max⟩ := (hyf_some p).mp hres
    symm; rw [hhl_some]
    exact ⟨p, List.mem_reverse.mp hp_mem, hp_le, rfl,
      fun r hr hrt => hp_max r (List.mem_reverse.mpr hr) hrt⟩

/-! ## Timestamp-to-Step Mapping (`stepAtTime` and `buildTimeSteps`) -/

/-- Number of events in `events` with timestamp `≤ t` (when timestamps are non-decreasing). -/
@[expose] def stepAtTime {P : Type} (events : List (SweepEvent P)) (t : ℕ) : ℕ :=
  (events.takeWhile fun e => decide (e.time ≤ t)).length

theorem stepAtTime_le {P : Type} (events : List (SweepEvent P)) (t : ℕ) :
    stepAtTime events t ≤ events.length := by
  induction events with
  | nil => simp [stepAtTime]
  | cons e rest ih =>
    unfold stepAtTime at ih ⊢
    by_cases h : e.time ≤ t
    · simp [h]; omega
    · simp [h]

theorem stepAtTime_lt_iff {P : Type} {events : List (SweepEvent P)}
    (hmono : (events.map SweepEvent.time).Pairwise (· ≤ ·))
    (t : ℕ) (i : ℕ) (hi : i < events.length) :
    (events[i]'hi).time ≤ t ↔ i < stepAtTime events t := by
  induction events generalizing i with
  | nil => simp at hi
  | cons e rest ih =>
    rw [List.map_cons, List.pairwise_cons] at hmono
    by_cases het : e.time ≤ t
    · have htake : ((e :: rest).takeWhile fun x => decide (x.time ≤ t)) =
          e :: rest.takeWhile (fun x => decide (x.time ≤ t)) := by
        simp [het]
      cases i with
      | zero => simp [stepAtTime, htake, het]
      | succ i' =>
        simp only [stepAtTime, htake, List.length_cons, List.getElem_cons_succ]
        rw [ih hmono.2 i' (by simpa using hi)]
        simp [stepAtTime]
    · have htake : ((e :: rest).takeWhile fun x => decide (x.time ≤ t)) = [] := by
        simp [het]
      have hgt : t < e.time := by omega
      simp only [stepAtTime, htake, List.length_nil, Nat.not_lt_zero, iff_false, not_le]
      cases i with
      | zero => exact hgt
      | succ i' =>
        have hle := hmono.1 (rest[i']'(by simpa using hi)).time
          (List.mem_map_of_mem (List.getElem_mem _))
        simpa using lt_of_lt_of_le hgt hle

/-- Build `(time, lastStep)` pairs for each distinct timestamp in `events`. -/
@[expose] def buildTimeStepsAux {P : Type} : List (SweepEvent P) → ℕ → List (ℕ × ℕ)
  | [], _ => []
  | [e], step => [(e.time, step)]
  | e₁ :: e₂ :: rest, step =>
    if e₁.time = e₂.time then buildTimeStepsAux (e₂ :: rest) (step + 1)
    else (e₁.time, step) :: buildTimeStepsAux (e₂ :: rest) (step + 1)

/-- Build `(time, lastStep)` pairs for all distinct timestamps in `events`. -/
@[expose] def buildTimeSteps {P : Type} (events : List (SweepEvent P)) : List (ℕ × ℕ) :=
  buildTimeStepsAux events 1

theorem buildTimeStepsAux_len_le {P : Type} (l : List (SweepEvent P)) (s : ℕ) :
    (buildTimeStepsAux l s).length ≤ l.length := by
  induction l generalizing s with
  | nil => simp [buildTimeStepsAux]
  | cons e₁ rest ih =>
    cases rest with
    | nil => simp [buildTimeStepsAux]
    | cons e₂ rest' =>
      unfold buildTimeStepsAux
      split_ifs
      · exact le_trans (ih (s + 1)) (by simp)
      · simp only [List.length_cons]
        have := ih (s + 1); simp only [List.length_cons] at this ⊢; omega

theorem buildTimeSteps_len_le {P : Type} (events : List (SweepEvent P)) :
    (buildTimeSteps events).length ≤ events.length :=
  buildTimeStepsAux_len_le events 1

private theorem mem_buildTimeStepsAux_imp {P : Type} (l : List (SweepEvent P)) (s : ℕ) :
    ∀ p ∈ buildTimeStepsAux l s,
      (∃ e ∈ l, e.time = p.1) ∧ s ≤ p.2 ∧ p.2 < s + l.length := by
  induction l generalizing s with
  | nil => simp [buildTimeStepsAux]
  | cons e₁ rest ih =>
    cases rest with
    | nil =>
      intro p hp
      simp only [buildTimeStepsAux, List.mem_singleton] at hp; subst hp
      exact ⟨⟨e₁, List.mem_cons_self, rfl⟩, le_rfl, by simp⟩
    | cons e₂ rest' =>
      intro p hp
      unfold buildTimeStepsAux at hp
      split_ifs at hp with heq
      · obtain ⟨⟨e, he, hte⟩, h1, h2⟩ := ih (s + 1) p hp
        exact ⟨⟨e, List.mem_cons_of_mem _ he, hte⟩, by omega, by simp at h2 ⊢; omega⟩
      · rcases List.mem_cons.mp hp with rfl | hrest
        · exact ⟨⟨e₁, List.mem_cons_self, rfl⟩, le_rfl, by simp⟩
        · obtain ⟨⟨e, he, hte⟩, h1, h2⟩ := ih (s + 1) p hrest
          exact ⟨⟨e, List.mem_cons_of_mem _ he, hte⟩, by omega, by simp at h2 ⊢; omega⟩

theorem buildTimeStepsAux_sorted {P : Type} {l : List (SweepEvent P)}
    (hmono : (l.map SweepEvent.time).Pairwise (· ≤ ·)) (s : ℕ) :
    ((buildTimeStepsAux l s).map Prod.fst).Pairwise (· < ·) := by
  induction l generalizing s with
  | nil => simp [buildTimeStepsAux]
  | cons e₁ rest ih =>
    cases rest with
    | nil => simp [buildTimeStepsAux]
    | cons e₂ rest' =>
      rw [List.map_cons, List.pairwise_cons] at hmono
      unfold buildTimeStepsAux
      split_ifs with heq
      · exact ih hmono.2 (s + 1)
      · rw [List.map_cons, List.pairwise_cons]
        refine ⟨fun t ht => ?_, ih hmono.2 (s + 1)⟩
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ht
        obtain ⟨⟨e, he, hte⟩, _, _⟩ := mem_buildTimeStepsAux_imp (e₂ :: rest') (s + 1) p hp
        have h12 : e₁.time < e₂.time := by
          have := hmono.1 e₂.time (List.mem_map_of_mem List.mem_cons_self); omega
        rcases List.mem_cons.mp he with rfl | hmem
        · omega
        · have h2 := (List.pairwise_cons.mp (by simpa [List.map_cons] using hmono.2)).1 e.time
            (List.mem_map_of_mem hmem)
          omega

theorem buildTimeSteps_sorted {P : Type} {events : List (SweepEvent P)}
    (hmono : (events.map SweepEvent.time).Pairwise (· ≤ ·)) :
    ((buildTimeSteps events).map Prod.fst).Pairwise (· < ·) :=
  buildTimeStepsAux_sorted hmono 1

theorem buildTimeSteps_bound {P : Type} {wT : ℕ} {events : List (SweepEvent P)}
    (hbd : ∀ e ∈ events, e.time < 2 ^ wT) :
    ∀ p ∈ buildTimeSteps events, p.1 < 2 ^ wT ∧ p.2 ≤ events.length := by
  intro p hp
  obtain ⟨⟨e, he, hte⟩, _, h2⟩ := mem_buildTimeStepsAux_imp events 1 p hp
  exact ⟨hte ▸ hbd e he, by omega⟩

private theorem buildTimeStepsAux_takeWhile {P : Type} {l : List (SweepEvent P)}
    (hmono : (l.map SweepEvent.time).Pairwise (· ≤ ·)) (s t : ℕ) :
    (∀ p ∈ buildTimeStepsAux l s, p.1 ≤ t →
        (∀ q ∈ buildTimeStepsAux l s, q.1 ≤ t → q.1 ≤ p.1) →
        p.2 + 1 = s + (l.takeWhile fun e => decide (e.time ≤ t)).length) ∧
    ((∀ q ∈ buildTimeStepsAux l s, t < q.1) →
        (l.takeWhile fun e => decide (e.time ≤ t)).length = 0) := by
  induction l generalizing s with
  | nil => simp [buildTimeStepsAux]
  | cons e₁ rest ih =>
    cases rest with
    | nil =>
      refine ⟨fun p hp hpt _ => ?_, fun hall => ?_⟩
      · simp only [buildTimeStepsAux, List.mem_singleton] at hp; subst hp
        simp [hpt]
      · have hgt : t < e₁.time := hall (e₁.time, s) (by simp [buildTimeStepsAux])
        simp [show ¬ e₁.time ≤ t by omega]
    | cons e₂ rest' =>
      rw [List.map_cons, List.pairwise_cons] at hmono
      obtain ⟨ih1, ih2⟩ := ih hmono.2 (s + 1)
      have h12 : e₁.time ≤ e₂.time := hmono.1 e₂.time (List.mem_map_of_mem List.mem_cons_self)
      unfold buildTimeStepsAux
      split_ifs with heq
      · refine ⟨fun p hp hpt hmax => ?_, fun hall => ?_⟩
        · have he₁t : e₁.time ≤ t := by
            obtain ⟨⟨e, he, hte⟩, _, _⟩ := mem_buildTimeStepsAux_imp (e₂ :: rest') (s + 1) p hp
            have : e₁.time ≤ e.time := hmono.1 e.time (List.mem_map_of_mem he)
            omega
          have htw : ((e₁ :: e₂ :: rest').takeWhile fun e => decide (e.time ≤ t)) =
              e₁ :: (e₂ :: rest').takeWhile (fun e => decide (e.time ≤ t)) := by
            simp [he₁t]
          rw [htw, List.length_cons]
          have := ih1 p hp hpt hmax
          omega
        · have he₂gt : t < e₂.time := by
            have := ih2 hall
            by_contra hle
            have hle' : e₂.time ≤ t := by omega
            simp [hle'] at this
          have hgt₁ : ¬ e₁.time ≤ t := by omega
          simp [hgt₁]
      · refine ⟨fun p hp hpt hmax => ?_, fun hall => ?_⟩
        · rcases List.mem_cons.mp hp with rfl | hrest
          · have h2gt : t < e₂.time := by
              by_contra hle
              have hle' : e₂.time ≤ t := by omega
              have hgen : ∀ (r : List (SweepEvent P)) (e0 : SweepEvent P) (k : ℕ),
                  ∃ q ∈ buildTimeStepsAux (e0 :: r) k, q.1 = e0.time := by
                intro r
                induction r with
                | nil => intro e0 k; exact ⟨(e0.time, k), by simp [buildTimeStepsAux], rfl⟩
                | cons e3 r' ih' =>
                  intro e0 k
                  unfold buildTimeStepsAux
                  split_ifs with h03
                  · obtain ⟨q, hq, hqt⟩ := ih' e3 (k + 1)
                    exact ⟨q, hq, by omega⟩
                  · exact ⟨(e0.time, k), List.mem_cons_self, rfl⟩
              obtain ⟨q, hq, hqt⟩ := hgen rest' e₂ (s + 1)
              have := hmax q (List.mem_cons_of_mem _ hq) (by omega)
              omega
            simp [hpt, show ¬ e₂.time ≤ t by omega]
          · have he₁t : e₁.time ≤ t := by
              obtain ⟨⟨e, he, hte⟩, _, _⟩ := mem_buildTimeStepsAux_imp (e₂ :: rest') (s + 1) p hrest
              have := hmono.1 e.time (List.mem_map_of_mem he); omega
            have htw : ((e₁ :: e₂ :: rest').takeWhile fun e => decide (e.time ≤ t)) =
                e₁ :: (e₂ :: rest').takeWhile (fun e => decide (e.time ≤ t)) := by
              simp [he₁t]
            rw [htw, List.length_cons]
            have := ih1 p hrest hpt (fun q hq hqt => hmax q (List.mem_cons_of_mem _ hq) hqt)
            omega
        · have hgt₁ : t < e₁.time := hall (e₁.time, s) List.mem_cons_self
          simp [show ¬ e₁.time ≤ t by omega]

theorem timeToStep_pred_eq {P : Type} {wT : ℕ} (hwT : 1 ≤ wT) {events : List (SweepEvent P)}
    (hmono : (events.map SweepEvent.time).Pairwise (· ≤ ·))
    (hbd : ∀ e ∈ events, e.time < 2 ^ wT) (t : ℕ) :
    (((StaticYFast.build wT (buildTimeSteps events)).pred t).ret.map Prod.snd).getD 0 =
      stepAtTime events t := by
  have hsorted := buildTimeSteps_sorted hmono
  have hbound : ∀ p ∈ buildTimeSteps events, p.1 < 2 ^ wT := fun p hp =>
    (buildTimeSteps_bound hbd p hp).1
  obtain ⟨hyf_some, hyf_none⟩ := StaticYFast.pred_build_spec hwT hsorted hbound t
  obtain ⟨htw_some, htw_none⟩ := buildTimeStepsAux_takeWhile hmono 1 t
  cases hres : ((StaticYFast.build wT (buildTimeSteps events)).pred t).ret with
  | none =>
    have h0 := htw_none (hyf_none.mp hres)
    simp [stepAtTime, h0]
  | some p =>
    obtain ⟨hp_mem, hp_le, hp_max⟩ := (hyf_some p).mp hres
    have h1 := htw_some p hp_mem hp_le hp_max
    simp only [Option.map_some, Option.getD_some, stepAtTime]
    omega

/-! ## Per-Key Payload History (`activePayloadAt` and `buildPayloadLogs`) -/

/-- Latest payload of key `y` across a reversed event prefix (`none` if currently deleted or
never inserted). -/
@[expose] def activePayloadFold {P : Type} (y : ℕ) : List (SweepEvent P) → Option P
  | [] => none
  | .insert _ k p :: rest => if k = y then some p else activePayloadFold y rest
  | .delete _ k :: rest => if k = y then none else activePayloadFold y rest

/-- Exact payload of key `y` after the first `step` events of `events`. -/
@[expose] def activePayloadAt {P : Type} (events : List (SweepEvent P)) (step y : ℕ) : Option P :=
  activePayloadFold y (events.take step).reverse

theorem activePayloadAt_zero {P : Type} (events : List (SweepEvent P)) (y : ℕ) :
    activePayloadAt events 0 y = none := rfl

theorem activePayloadAt_succ {P : Type} {events : List (SweepEvent P)} {s : ℕ}
    (hs : s < events.length) (y : ℕ) :
    activePayloadAt events (s + 1) y =
      match events[s]'hs with
      | .insert _ k p => if k = y then some p else activePayloadAt events s y
      | .delete _ k => if k = y then none else activePayloadAt events s y := by
  unfold activePayloadAt
  rw [List.take_succ_eq_append_getElem hs, List.reverse_append, List.reverse_singleton,
    List.singleton_append]
  cases events[s]'hs <;> rfl

theorem activePayloadAt_isSome_iff {P : Type} {events : List (SweepEvent P)}
    {step : ℕ} (hstep : step ≤ events.length) (y : ℕ) :
    (activePayloadAt events step y).isSome ↔ y ∈ activeKeysAt events step := by
  induction step with
  | zero => simp [activePayloadAt_zero, activeKeysAt_zero]
  | succ s ih =>
    have hs : s < events.length := by omega
    rw [activePayloadAt_succ hs y, activeKeysAt_succ hs]
    have hpw := pairwise_activeKeysAt events s
    cases events[s]'hs with
    | insert _ k p =>
      by_cases hky : k = y
      · subst hky; simp [mem_sortedInsert_iff]
      · simp [hky, mem_sortedInsert_iff, Ne.symm hky, ih (by omega)]
    | delete _ k =>
      by_cases hky : k = y
      · subst hky; simp [mem_sortedErase_iff hpw]
      · simp [hky, mem_sortedErase_iff hpw, Ne.symm hky, ih (by omega)]

/-- Word-space charge of a single event's payload (`pSpace p` for insert, `0` for delete). -/
@[expose] def eventPayloadSpace {P : Type} (pSpace : P → ℕ) : SweepEvent P → ℕ
  | .insert _ _ p => pSpace p
  | .delete _ _ => 0

/-- Build per-key descending-step payload histories by folding `assocPush` over `events`. -/
@[expose] def buildPayloadLogsPrefix {P : Type} (events : List (SweepEvent P)) :
    ℕ → List (ℕ × List (ℕ × Option P))
  | 0 => []
  | s + 1 =>
    let acc := buildPayloadLogsPrefix events s
    match events[s]? with
    | none => acc
    | some (.insert _ k p) => assocPush k (s + 1) (some p) acc
    | some (.delete _ k) => assocPush k (s + 1) none acc

/-- Build per-key reverse-chronological payload history logs across all events in `events`. -/
@[expose] def buildPayloadLogs {P : Type} (events : List (SweepEvent P)) :
    List (ℕ × List (ℕ × Option P)) :=
  buildPayloadLogsPrefix events events.length

private theorem assocPush_optSpace_sum {P : Type} (pSpace : P → ℕ) (k s : ℕ) (v : Option P)
    (l : List (ℕ × List (ℕ × Option P))) :
    ((assocPush k s v l).map fun e => (e.2.map fun q => q.2.elim 0 pSpace).sum).sum =
      (l.map fun e => (e.2.map fun q => q.2.elim 0 pSpace).sum).sum + v.elim 0 pSpace := by
  induction l with
  | nil => simp [assocPush]
  | cons hd rest ih =>
    rcases hd with ⟨a, h⟩
    unfold assocPush
    split_ifs
    · simp only [List.map_cons, List.sum_cons]; omega
    · simp only [List.map_cons, List.sum_cons] at ih ⊢; omega

private theorem buildPayloadLogsPrefix_spec {P : Type} {w : ℕ} {events : List (SweepEvent P)}
    (hbd : ∀ e ∈ events, e.key < 2 ^ w) (pSpace : P → ℕ) :
    ∀ m ≤ events.length,
      let logs := buildPayloadLogsPrefix events m
      (logs.map Prod.fst).Nodup ∧
      assocTotalLen logs = m ∧
      logs.length ≤ m ∧
      (logs.map fun e => (e.2.map fun q => q.2.elim 0 pSpace).sum).sum =
        ((events.take m).map (eventPayloadSpace pSpace)).sum ∧
      (∀ e ∈ logs, e.1 < 2 ^ w ∧ (e.2.map Prod.fst).Pairwise (· > ·) ∧
        ∀ q ∈ e.2, q.1 ≤ m) ∧
      (∀ step ≤ m, ∀ y,
        (histLatest (assocGet y logs) step).join = activePayloadAt events step y) := by
  intro m
  induction m with
  | zero =>
    intro _
    refine ⟨by simp [buildPayloadLogsPrefix], rfl, by simp [buildPayloadLogsPrefix],
      by simp [buildPayloadLogsPrefix], by simp [buildPayloadLogsPrefix], ?_⟩
    intro step hstep y
    have h0 : step = 0 := by omega
    subst h0; rfl
  | succ m ih =>
    intro hm
    have hmlt : m < events.length := by omega
    obtain ⟨hnd, htot, hlen, hps, hval, hrep⟩ := ih (by omega)
    set logs := buildPayloadLogsPrefix events m
    set ev := events[m]'hmlt
    have hget_ev : events[m]? = some ev := List.getElem?_eq_getElem hmlt
    have htake_succ : ((events.take (m + 1)).map (eventPayloadSpace pSpace)).sum =
        ((events.take m).map (eventPayloadSpace pSpace)).sum + eventPayloadSpace pSpace ev := by
      rw [List.take_succ_eq_append_getElem hmlt, List.map_append, List.map_singleton,
        List.sum_append, List.sum_singleton]
    have hstep_push : ∀ (k : ℕ) (v : Option P),
        k < 2 ^ w →
        (∀ y, activePayloadAt events (m + 1) y =
          if k = y then v else activePayloadAt events m y) →
        eventPayloadSpace pSpace ev = v.elim 0 pSpace →
        let logs' := assocPush k (m + 1) v logs
        (logs'.map Prod.fst).Nodup ∧
        assocTotalLen logs' = m + 1 ∧
        logs'.length ≤ m + 1 ∧
        (logs'.map fun e => (e.2.map fun q => q.2.elim 0 pSpace).sum).sum =
          ((events.take (m + 1)).map (eventPayloadSpace pSpace)).sum ∧
        (∀ e ∈ logs', e.1 < 2 ^ w ∧ (e.2.map Prod.fst).Pairwise (· > ·) ∧
          ∀ q ∈ e.2, q.1 ≤ m + 1) ∧
        (∀ step ≤ m + 1, ∀ y,
          (histLatest (assocGet y logs') step).join = activePayloadAt events step y) := by
      intro k v hk hact hvsp
      have hlen_push : (assocPush k (m + 1) v logs).length ≤ logs.length + 1 := by
        clear hnd htot hlen hps hval hrep hk hact hvsp
        induction logs with
        | nil => simp [assocPush]
        | cons hd rest ihL =>
          rcases hd with ⟨a, h⟩
          unfold assocPush; split_ifs <;> simp only [List.length_cons] <;> omega
      refine ⟨nodup_assocPush hnd k (m + 1) v, by rw [assocTotalLen_assocPush, htot],
        by omega, by rw [assocPush_optSpace_sum, hps, htake_succ, hvsp], ?_, ?_⟩
      · intro e he
        have hv := assocPush_valid (bound := 2 ^ w) (m := m) (Q := fun _ => True)
          (fun p hp => ⟨(hval p hp).1, (hval p hp).2.1,
            fun q hq => ⟨Nat.le_succ_of_le ((hval p hp).2.2 q hq), trivial⟩⟩)
          (fun q hq => by
            obtain ⟨p, hp, _, hqp⟩ := mem_assocGet_imp hq; exact (hval p hp).2.2 q hqp)
          hk trivial e he
        exact ⟨hv.1, hv.2.1, fun q hq => (hv.2.2 q hq).1⟩
      · intro step hstep y
        rcases eq_or_lt_of_le hstep with rfl | hlt
        · rw [assocGet_assocPush, hact y]
          by_cases hky : k = y
          · subst hky; simp [histLatest_cons_of_le le_rfl]
          · simp only [hky, Ne.symm hky, ↓reduceIte]
            rw [histLatest_assocGet_mono (fun p hp q hq => (hval p hp).2.2 q hq)]
            exact hrep m le_rfl y
        · rw [assocPush_histLatest_le (by omega : step ≤ m)]
          exact hrep step (by omega) y
    cases hev : events[m]'hmlt with
    | insert t k p =>
      have hlog_succ : buildPayloadLogsPrefix events (m + 1) =
          assocPush k (m + 1) (some p) logs := by
        simp only [buildPayloadLogsPrefix, List.getElem?_eq_getElem hmlt, hev]; rfl
      rw [hlog_succ]
      have hk : k < 2 ^ w := by
        have := hbd (events[m]'hmlt) (List.getElem_mem hmlt); simpa [hev] using this
      exact hstep_push k (some p) hk
        (fun y => by rw [activePayloadAt_succ hmlt y, hev])
        (by simp [ev, hev, eventPayloadSpace])
    | delete t k =>
      have hlog_succ : buildPayloadLogsPrefix events (m + 1) =
          assocPush k (m + 1) none logs := by
        simp only [buildPayloadLogsPrefix, List.getElem?_eq_getElem hmlt, hev]; rfl
      rw [hlog_succ]
      have hk : k < 2 ^ w := by
        have := hbd (events[m]'hmlt) (List.getElem_mem hmlt); simpa [hev] using this
      exact hstep_push k none hk
        (fun y => by rw [activePayloadAt_succ hmlt y, hev])
        (by simp [ev, hev, eventPayloadSpace])

theorem buildPayloadLogs_spec {P : Type} {w : ℕ} {events : List (SweepEvent P)}
    (hbd : ∀ e ∈ events, e.key < 2 ^ w) (pSpace : P → ℕ) :
    let logs := buildPayloadLogs events
    (logs.map Prod.fst).Nodup ∧
    assocTotalLen logs = events.length ∧
    logs.length ≤ events.length ∧
    (logs.map fun e => (e.2.map fun q => q.2.elim 0 pSpace).sum).sum =
      (events.map (eventPayloadSpace pSpace)).sum ∧
    (∀ e ∈ logs, e.1 < 2 ^ w ∧ (e.2.map Prod.fst).Pairwise (· > ·) ∧
      ∀ q ∈ e.2, q.1 ≤ events.length) ∧
    (∀ step ≤ events.length, ∀ y,
      (histLatest (assocGet y logs) step).join = activePayloadAt events step y) := by
  simpa [buildPayloadLogs, List.take_length] using
    buildPayloadLogsPrefix_spec hbd pSpace events.length le_rfl

/-! ## Single-Epoch Bitmask Builder for Small Event Streams (`E ≤ 4 * w`) -/

/-- Build a single-epoch log for the first `m` events of a small event stream. -/
@[expose] def buildSmallEpochLogPrefix {P : Type} (events : List (SweepEvent P)) :
    ℕ → EpochLog
  | 0 => { keys := [], snaps := [(0, [])] }
  | s + 1 =>
    let el := buildSmallEpochLogPrefix events s
    match events[s]? with
    | none => el
    | some ev =>
      let act := activeKeysAt events (s + 1)
      { keys := sortedInsert ev.key el.keys, snaps := (s + 1, act) :: el.snaps }

/-- Build a single-epoch log covering the entire small event stream `events`. -/
@[expose] def buildSmallEpochLog {P : Type} (events : List (SweepEvent P)) : EpochLog :=
  buildSmallEpochLogPrefix events events.length

private theorem buildSmallEpochLogPrefix_spec {P : Type} (events : List (SweepEvent P)) :
    ∀ m ≤ events.length,
      let el := buildSmallEpochLogPrefix events m
      el.keys.Pairwise (· < ·) ∧
      el.keys.length ≤ m ∧
      el.snaps.length = m + 1 ∧
      (el.snaps.map Prod.fst).Pairwise (· > ·) ∧
      (∀ p ∈ el.snaps, p.1 ≤ m ∧ ∀ x ∈ p.2, x ∈ el.keys) ∧
      (∀ step ≤ m, histLatest el.snaps step = some (activeKeysAt events step)) := by
  intro m
  induction m with
  | zero =>
    intro _
    refine ⟨by simp [buildSmallEpochLogPrefix], by simp [buildSmallEpochLogPrefix],
      by simp [buildSmallEpochLogPrefix], by simp [buildSmallEpochLogPrefix], ?_, ?_⟩
    · intro p hp; simp only [buildSmallEpochLogPrefix, List.mem_singleton] at hp; subst hp; simp
    · intro step hstep; have h0 : step = 0 := by omega
      subst h0; simp [buildSmallEpochLogPrefix, histLatest, activeKeysAt_zero]
  | succ m ih =>
    intro hm
    have hmlt : m < events.length := by omega
    obtain ⟨hkpw, hklen, hslen, hspw, hsall, hrep⟩ := ih (by omega)
    set el := buildSmallEpochLogPrefix events m
    set ev := events[m]'hmlt
    have hget : events[m]? = some ev := List.getElem?_eq_getElem hmlt
    have hsucc : buildSmallEpochLogPrefix events (m + 1) =
        { keys := sortedInsert ev.key el.keys,
          snaps := (m + 1, activeKeysAt events (m + 1)) :: el.snaps } := by
      simp only [buildSmallEpochLogPrefix, hget]; rfl
    rw [hsucc]
    have hact_sub : ∀ x ∈ activeKeysAt events (m + 1), x ∈ sortedInsert ev.key el.keys := by
      intro x hx
      rw [mem_sortedInsert_iff]
      rw [activeKeysAt_succ hmlt] at hx
      have hprev_sub : ∀ z ∈ activeKeysAt events m, z ∈ el.keys := by
        obtain ⟨s0, hs0⟩ := histLatest_mem (hrep m le_rfl)
        exact (hsall (s0, activeKeysAt events m) hs0).2
      have hpw_m := pairwise_activeKeysAt events m
      cases hev : events[m]'hmlt with
      | insert _ k _ =>
        simp only [hev] at hx
        rcases (mem_sortedInsert_iff k x _).mp hx with rfl | hmem
        · exact Or.inl (by simp [ev, hev])
        · exact Or.inr (hprev_sub x hmem)
      | delete _ k =>
        simp only [hev] at hx
        exact Or.inr (hprev_sub x ((mem_sortedErase_iff hpw_m k x).mp hx).1)
    have hins_le := length_sortedInsert_le ev.key el.keys
    refine ⟨pairwise_sortedInsert hkpw ev.key, by dsimp only; omega,
      by simp [hslen], ?_, ?_, ?_⟩
    · rw [List.map_cons, List.pairwise_cons]
      refine ⟨fun s hs => ?_, hspw⟩
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hs
      have := (hsall q hq).1; omega
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hrest
      · exact ⟨le_rfl, hact_sub⟩
      · exact ⟨Nat.le_succ_of_le (hsall p hrest).1,
          fun x hx => (mem_sortedInsert_iff ev.key x el.keys).mpr (Or.inr ((hsall p hrest).2 x hx))⟩
    · intro step hstep
      rcases eq_or_lt_of_le hstep with rfl | hlt
      · exact histLatest_cons_of_le le_rfl
      · rw [histLatest_cons_of_gt (by omega)]; exact hrep step (by omega)

theorem buildSmallEpochLog_spec {P : Type} (events : List (SweepEvent P)) :
    let el := buildSmallEpochLog events
    el.keys.Pairwise (· < ·) ∧
    el.keys.length ≤ events.length ∧
    el.snaps.length = events.length + 1 ∧
    (el.snaps.map Prod.fst).Pairwise (· > ·) ∧
    (∀ p ∈ el.snaps, p.1 ≤ events.length ∧ ∀ x ∈ p.2, x ∈ el.keys) ∧
    (∀ step ≤ events.length, histLatest el.snaps step = some (activeKeysAt events step)) :=
  buildSmallEpochLogPrefix_spec events events.length le_rfl

end PersistentPredAux

end Papers.arxiv_2410_00209
