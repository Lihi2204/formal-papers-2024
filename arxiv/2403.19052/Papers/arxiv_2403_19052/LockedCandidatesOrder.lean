module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Annika Bonerath, Martin Nöllenburg, Soeren
   Terziadis, Markus Wallinger, Jules Wulms, "Boundary Labeling in a Circular Orbit",
   arXiv:2403.19052, https://arxiv.org/abs/2403.19052. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Papers.arxiv_2403_19052.LockedOrderArcs
public import Papers.arxiv_2403_19052.UniformPorts
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 5.1: Locked Port Candidates with Locked Cyclic Order (`O(n² |C|)`)

Formalization of Section 5.1 of *Boundary Labeling in a Circular Orbit* (`arXiv:2403.19052`,
`paper.md:218–227`): exact `O(n² |C|)` algorithm in `Cslib.Algorithms.Lean.TimeM ℕ` for
`C^locked O^locked S A^locked` (covering both uniform `S_≡` and non-uniform `S_≢` label sizes, and
both `A_≡^locked` and `A_≢^locked` anchor modes) and its extension to `C^locked O^locked S_≡
A_≡^free` via Observation 3.1 (`observation_3_1_free`).

Given the cyclically sorted list `cs` of wrapped candidate port angles in `[0, 2π)`:
1. For each feature `j : Fin n`, a linear two-pointer circular sweep (`sortedOffsetHits`) computes
   in `O(|C|)` time which candidates `c ∈ cs` satisfy `wrapAngle (c + Δ_j) ∈ cs` (total `O(n |C|)`
   across all `n` features).
2. For each candidate `c ∈ cs` whose shifted offsets all land in `cs`, checking admissibility via
   `admissible_iff_in_open_arcs` and evaluating `lockedTotalLengthAt` takes `O(n²)` time, yielding
   total complexity `O(n² |C|)` without hashing or logarithmic overhead.

## Main definitions

* `Papers.arxiv_2403_19052.IsSortedWrappedCandidates`: canonical circular-sorted representation
  of a finite candidate set `C : Finset ℝ` as a strictly increasing list `cs` in `[0, 2π)`.
* `Papers.arxiv_2403_19052.sortedOffsetHits`: `O(|C|)` two-pointer circular sweep testing
  `wrapAngle (c + Δ) ∈ cs` simultaneously for all `c ∈ cs`.
* `Papers.arxiv_2403_19052.allOffsetsInCandidates`: `O(n |C|)` table marking candidates whose
  `n` shifted ports all lie in `cs`.
* `Papers.arxiv_2403_19052.solveLockedCandidatesLockedOrder`: exact `O(n² |C|)` `TimeM ℕ` solver
  for `C^locked O^locked S A^locked`.

## Main results

* `Papers.arxiv_2403_19052.exists_sortedWrappedCandidates`: every `C : Finset ℝ` has a canonical
  sorted wrapped list `cs` of length `≤ C.card`.
* `Papers.arxiv_2403_19052.allOffsetsInCandidates_spec`: time `O(n |C|)` and exact membership
  characterization (reused in Section 5.2 to extract all complete regular `n`-gons in `O(n |C|)`).
* `Papers.arxiv_2403_19052.section_5_1_locked`: exact `O(n² |C|)` correctness and time bound
  (`≤ (6 * n² + 8 * n + 4) * cs.length + 1`) for `C^locked O^locked S A^locked`.
* `Papers.arxiv_2403_19052.section_5_1_uniformFree`: extension to `C^locked O^locked S_≡
  A_≡^free` via Observation 3.1.
-/

public section

namespace Papers.arxiv_2403_19052

open Cslib.Algorithms.Lean

/-! ### Canonical Circular-Sorted Candidate Representation & `O(|C|)` Two-Pointer Sweep -/

/-- A list `cs : List ℝ` is a canonical circular-sorted representation of candidate set `C` if it
is strictly increasing, lies in `[0, 2π)`, and matches `C.image wrapAngle` elementwise. -/
def IsSortedWrappedCandidates (C : Finset ℝ) (cs : List ℝ) : Prop :=
  cs.Pairwise (· < ·) ∧
  (∀ x ∈ cs, 0 ≤ x ∧ x < twoPi) ∧
  (∀ x, x ∈ cs ↔ ∃ c ∈ C, wrapAngle c = x)

/-- A canonical sorted wrapped candidate list is strictly increasing. -/
theorem IsSortedWrappedCandidates.pairwise {C : Finset ℝ} {cs : List ℝ}
    (h : IsSortedWrappedCandidates C cs) : cs.Pairwise (· < ·) :=
  h.1

/-- Every entry of a canonical sorted wrapped candidate list lies in `[0, 2π)`. -/
theorem IsSortedWrappedCandidates.mem_Ico {C : Finset ℝ} {cs : List ℝ}
    (h : IsSortedWrappedCandidates C cs) : ∀ x ∈ cs, 0 ≤ x ∧ x < twoPi :=
  h.2.1

/-- Membership characterization for a canonical sorted wrapped candidate list. -/
theorem IsSortedWrappedCandidates.mem_iff {C : Finset ℝ} {cs : List ℝ}
    (h : IsSortedWrappedCandidates C cs) (x : ℝ) :
    x ∈ cs ↔ ∃ c ∈ C, wrapAngle c = x :=
  h.2.2 x

/-- Every finite candidate set `C : Finset ℝ` has a canonical circular-sorted list `cs` with
`cs.length ≤ C.card`. -/
theorem exists_sortedWrappedCandidates (C : Finset ℝ) :
    ∃ cs : List ℝ, IsSortedWrappedCandidates C cs ∧ cs.length ≤ C.card := by
  classical
  let W : Finset ℝ := C.image wrapAngle
  let cs : List ℝ := W.sort (· ≤ ·)
  refine ⟨cs, ⟨?_, ?_, ?_⟩, ?_⟩
  · have hle : cs.Pairwise (· ≤ ·) := W.pairwise_sort (· ≤ ·)
    have hnd : cs.Nodup := W.sort_nodup (· ≤ ·)
    refine List.pairwise_iff_getElem.mpr fun i j hi hj hij => ?_
    have hne : (⟨i, hi⟩ : Fin cs.length) ≠ ⟨j, hj⟩ := fun h =>
      Nat.ne_of_lt hij (congrArg Fin.val h)
    exact lt_of_le_of_ne (List.pairwise_iff_getElem.mp hle i j hi hj hij)
      ((List.nodup_iff_injective_getElem.mp hnd).ne hne)
  · intro x hx
    rw [Finset.mem_sort] at hx
    rcases Finset.mem_image.mp hx with ⟨c, _, rfl⟩
    exact ⟨wrapAngle_nonneg c, wrapAngle_lt_twoPi c⟩
  · intro x
    simp only [cs, Finset.mem_sort, W, Finset.mem_image]
  · calc
      cs.length = W.card := Finset.length_sort _
      _ ≤ C.card := Finset.card_image_le

/-- Linear two-pointer membership sweep: for sorted `targets` and sorted `haystack`, returns a
boolean list of length `targets.length` recording membership of each target in `haystack`. -/
private noncomputable def sortedMemSweep : List ℝ → List ℝ → TimeM ℕ (List Bool)
  | [], _ => pure []
  | _ :: ts, [] => do
    TimeM.tick 1
    let rest ← sortedMemSweep ts []
    pure (false :: rest)
  | t :: ts, h :: hs => by
    classical
    exact do
      TimeM.tick 1
      if h < t then
        sortedMemSweep (t :: ts) hs
      else if h = t then do
        let rest ← sortedMemSweep ts (h :: hs)
        pure (true :: rest)
      else do
        let rest ← sortedMemSweep ts (h :: hs)
        pure (false :: rest)
termination_by ts hs => ts.length + hs.length

private lemma sortedMemSweep_time_le (ts hs : List ℝ) :
    (sortedMemSweep ts hs).time ≤ ts.length + hs.length := by
  classical
  induction hsum : ts.length + hs.length using Nat.strong_induction_on generalizing ts hs with
  | ind k ih =>
    cases ts with
    | nil => simp [sortedMemSweep, TimeM.time_pure]
    | cons t ts =>
      cases hs with
      | nil =>
        unfold sortedMemSweep
        simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure]
        have hrec := ih ts.length (by simp at hsum; omega) ts [] (by simp)
        simp only [List.length_cons, List.length_nil] at hsum hrec ⊢
        omega
      | cons h hs =>
        unfold sortedMemSweep
        simp only [TimeM.time_bind, TimeM.time_tick]
        split_ifs with hlt heq
        · have hrec := ih ((t :: ts).length + hs.length) (by simp at hsum ⊢; omega)
            (t :: ts) hs rfl
          simp only [List.length_cons] at hsum hrec ⊢
          omega
        · simp only [TimeM.time_bind, TimeM.time_pure]
          have hrec := ih (ts.length + (h :: hs).length) (by simp at hsum ⊢; omega)
            ts (h :: hs) rfl
          simp only [List.length_cons] at hsum hrec ⊢
          omega
        · simp only [TimeM.time_bind, TimeM.time_pure]
          have hrec := ih (ts.length + (h :: hs).length) (by simp at hsum ⊢; omega)
            ts (h :: hs) rfl
          simp only [List.length_cons] at hsum hrec ⊢
          omega

private lemma sortedMemSweep_spec (ts hs : List ℝ)
    (hts : ts.Pairwise (· ≤ ·)) (hhs : hs.Pairwise (· < ·)) :
    (sortedMemSweep ts hs).ret = ts.map fun t => decide (t ∈ hs) := by
  classical
  induction hsum : ts.length + hs.length using Nat.strong_induction_on generalizing ts hs with
  | ind k ih =>
    cases ts with
    | nil => simp [sortedMemSweep, TimeM.ret_pure]
    | cons t ts =>
      cases hs with
      | nil =>
        unfold sortedMemSweep
        simp only [TimeM.ret_bind, TimeM.ret_pure, List.map_cons, List.not_mem_nil,
          decide_false]
        have hrec := ih ts.length (by simp at hsum; omega) ts []
          (List.pairwise_cons.mp hts).2 hhs (by simp)
        rw [hrec]; simp
      | cons h hs =>
        unfold sortedMemSweep
        simp only [TimeM.ret_bind]
        have hts_tail : ts.Pairwise (· ≤ ·) := (List.pairwise_cons.mp hts).2
        have ht_le_ts : ∀ x ∈ ts, t ≤ x := (List.pairwise_cons.mp hts).1
        have hhs_tail : hs.Pairwise (· < ·) := (List.pairwise_cons.mp hhs).2
        have hh_lt_hs : ∀ x ∈ hs, h < x := (List.pairwise_cons.mp hhs).1
        split_ifs with hlt heq
        · have hrec := ih ((t :: ts).length + hs.length) (by simp at hsum ⊢; omega)
            (t :: ts) hs hts hhs_tail rfl
          rw [hrec]
          apply List.map_congr_left
          intro x hx
          have hne : x ≠ h := by
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact hlt.ne'
            · linarith [ht_le_ts x hx']
          simp [hne]
        · subst heq
          simp only [TimeM.ret_bind, TimeM.ret_pure, List.map_cons, List.mem_cons, true_or,
            decide_true]
          have hrec := ih (ts.length + (h :: hs).length) (by simp at hsum ⊢; omega)
            ts (h :: hs) hts_tail hhs rfl
          rw [hrec]; simp [List.mem_cons]
        · simp only [TimeM.ret_bind, TimeM.ret_pure, List.map_cons]
          have hrec := ih (ts.length + (h :: hs).length) (by simp at hsum ⊢; omega)
            ts (h :: hs) hts_tail hhs rfl
          have ht_lt_h : t < h := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
          have hnotmem : t ∉ h :: hs := by
            simp only [List.mem_cons, not_or]
            refine ⟨ht_lt_h.ne, fun hmem => ?_⟩
            linarith [hh_lt_hs t hmem]
          simp [hnotmem, hrec]

/-- Split `cs` into `(prefix with c + Δ < 2π, suffix with 2π ≤ c + Δ)` in `O(|cs|)` time. -/
private noncomputable def splitByWrap (Δ : ℝ) : List ℝ → TimeM ℕ (List ℝ × List ℝ)
  | [] => pure ([], [])
  | c :: rest => by
    classical
    exact do
      TimeM.tick 1
      if c + Δ < twoPi then do
        let (p, s) ← splitByWrap Δ rest
        pure (c :: p, s)
      else
        pure ([], c :: rest)

private lemma splitByWrap_time_le (Δ : ℝ) (cs : List ℝ) :
    (splitByWrap Δ cs).time ≤ cs.length := by
  classical
  induction cs with
  | nil => simp [splitByWrap, TimeM.time_pure]
  | cons c rest ih =>
    unfold splitByWrap
    simp only [TimeM.time_bind, TimeM.time_tick, List.length_cons]
    split_ifs
    · simp only [TimeM.time_bind, TimeM.time_pure]; omega
    · simp only [TimeM.time_pure]; omega

private lemma splitByWrap_spec (Δ : ℝ) (cs : List ℝ) (hcs : cs.Pairwise (· < ·)) :
    let (p, s) := (splitByWrap Δ cs).ret
    p ++ s = cs ∧
    (∀ c ∈ p, c + Δ < twoPi) ∧
    (∀ c ∈ s, twoPi ≤ c + Δ) := by
  classical
  induction cs with
  | nil => simp [splitByWrap, TimeM.ret_pure]
  | cons c rest ih =>
    unfold splitByWrap
    simp only [TimeM.ret_bind]
    have hrest_pw := (List.pairwise_cons.mp hcs).2
    have hc_lt := (List.pairwise_cons.mp hcs).1
    split_ifs with hlt
    · simp only [TimeM.ret_bind, TimeM.ret_pure]
      obtain ⟨hcat, hp, hs⟩ := ih hrest_pw
      refine ⟨by simp [hcat], ?_, hs⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hlt
      · exact hp x hx'
    · simp only [TimeM.ret_pure, List.nil_append, List.not_mem_nil, false_implies, implies_true,
        true_and]
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact not_lt.mp hlt
      · linarith [not_lt.mp hlt, hc_lt x hx']

/-- Linear `O(|cs|)` circular two-pointer sweep: for any offset `Δ ∈ [0, 2π)` and strictly
increasing wrapped candidate list `cs` in `[0, 2π)`, computes the boolean list
`cs.map (fun c => decide (wrapAngle (c + Δ) ∈ cs))` in `≤ 4 * cs.length` ticks. -/
noncomputable def sortedOffsetHits (cs : List ℝ) (Δ : ℝ) : TimeM ℕ (List Bool) := do
  let (p, s) ← splitByWrap Δ cs
  let h1 ← sortedMemSweep (p.map fun c => c + Δ) cs
  let h2 ← sortedMemSweep (s.map fun c => c + Δ - twoPi) cs
  pure (h1 ++ h2)

/-- Running time and exactness of `sortedOffsetHits`. -/
theorem sortedOffsetHits_spec (cs : List ℝ) (hcs_pw : cs.Pairwise (· < ·))
    (hcs_rng : ∀ c ∈ cs, 0 ≤ c ∧ c < twoPi) {Δ : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ < twoPi) :
    (sortedOffsetHits cs Δ).time ≤ 4 * cs.length ∧
    (sortedOffsetHits cs Δ).ret = cs.map fun c => decide (wrapAngle (c + Δ) ∈ cs) := by
  classical
  unfold sortedOffsetHits
  obtain ⟨hcat, hp, hs⟩ := splitByWrap_spec Δ cs hcs_pw
  set p := (splitByWrap Δ cs).ret.1
  set s := (splitByWrap Δ cs).ret.2
  have hlen_ps : p.length + s.length = cs.length := by
    rw [← List.length_append, hcat]
  constructor
  · simp only [TimeM.time_bind, TimeM.time_pure]
    have ht0 := splitByWrap_time_le Δ cs
    have ht1 := sortedMemSweep_time_le ((splitByWrap Δ cs).ret.1.map fun c => c + Δ) cs
    have ht2 := sortedMemSweep_time_le ((splitByWrap Δ cs).ret.2.map fun c => c + Δ - twoPi) cs
    simp only [List.length_map] at ht1 ht2
    dsimp only [p, s] at hlen_ps
    omega
  · simp only [TimeM.ret_bind, TimeM.ret_pure]
    have hpw_ps := List.pairwise_append.mp (hcat.symm ▸ hcs_pw)
    have hpw_p : (p.map fun c => c + Δ).Pairwise (· ≤ ·) :=
      List.pairwise_map.mpr (hpw_ps.1.imp fun h => by linarith)
    have hpw_s : (s.map fun c => c + Δ - twoPi).Pairwise (· ≤ ·) :=
      List.pairwise_map.mpr (hpw_ps.2.1.imp fun h => by linarith)
    rw [sortedMemSweep_spec _ cs hpw_p hcs_pw, sortedMemSweep_spec _ cs hpw_s hcs_pw]
    rw [← hcat, List.map_append, List.map_map, List.map_map]
    congr 1
    · apply List.map_congr_left
      intro c hc
      have hcm := hcs_rng c (hcat ▸ List.mem_append_left s hc)
      have hlt := hp c hc
      simp only [Function.comp_apply]
      rw [wrapAngle_eq_self (by linarith) hlt]
    · apply List.map_congr_left
      intro c hc
      have hcm := hcs_rng c (hcat ▸ List.mem_append_right p hc)
      have hge := hs c hc
      simp only [Function.comp_apply]
      have hwrap : wrapAngle (c + Δ) = c + Δ - twoPi := by
        rw [← wrapAngle_sub_twoPi (c + Δ)]
        exact wrapAngle_eq_self (by linarith) (by linarith)
      rw [hwrap]

/-- Pointwise `&&` of two boolean lists in linear time. -/
private def zipAnd : List Bool → List Bool → TimeM ℕ (List Bool)
  | [], _ => pure []
  | _, [] => pure []
  | a :: as, b :: bs => do
    TimeM.tick 1
    let rest ← zipAnd as bs
    pure ((a && b) :: rest)

private lemma zipAnd_time_le (as bs : List Bool) :
    (zipAnd as bs).time ≤ as.length := by
  induction as generalizing bs with
  | nil => simp [zipAnd, TimeM.time_pure]
  | cons a as ih =>
    cases bs with
    | nil => simp [zipAnd, TimeM.time_pure]
    | cons b bs =>
      unfold zipAnd
      simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, List.length_cons]
      have := ih bs; omega

private lemma zipAnd_ret (as bs : List Bool) :
    (zipAnd as bs).ret = List.zipWith (· && ·) as bs := by
  induction as generalizing bs with
  | nil => simp [zipAnd, TimeM.ret_pure]
  | cons a as ih =>
    cases bs with
    | nil => simp [zipAnd, TimeM.ret_pure]
    | cons b bs =>
      unfold zipAnd
      simp only [TimeM.ret_bind, TimeM.ret_pure, List.zipWith_cons_cons, ih]

private noncomputable def allOffsetsLoop (cs : List ℝ) :
    List ℝ → List Bool → TimeM ℕ (List Bool)
  | [], acc => pure acc
  | Δ :: rest, acc => do
    let hits ← sortedOffsetHits cs Δ
    let nextAcc ← zipAnd acc hits
    allOffsetsLoop cs rest nextAcc

/-- For a list of offsets `offsets` (each in `[0, 2π)`) and sorted candidate list `cs`, computes
in `O(offsets.length * |cs|)` time the boolean list recording which `c ∈ cs` satisfy
`∀ Δ ∈ offsets, wrapAngle (c + Δ) ∈ cs`. -/
noncomputable def allOffsetsInCandidates (cs : List ℝ) (offsets : List ℝ) : TimeM ℕ (List Bool) :=
  allOffsetsLoop cs offsets (List.replicate cs.length true)

/-- Exactness and `O(offsets.length * |cs|)` running-time bound of `allOffsetsInCandidates`. -/
theorem allOffsetsInCandidates_spec (cs : List ℝ) (hcs_pw : cs.Pairwise (· < ·))
    (hcs_rng : ∀ c ∈ cs, 0 ≤ c ∧ c < twoPi) (offsets : List ℝ)
    (hoff : ∀ Δ ∈ offsets, 0 ≤ Δ ∧ Δ < twoPi) :
    (allOffsetsInCandidates cs offsets).time ≤ 5 * offsets.length * cs.length ∧
    (allOffsetsInCandidates cs offsets).ret =
      cs.map fun c => decide (∀ Δ ∈ offsets, wrapAngle (c + Δ) ∈ cs) := by
  classical
  have hloop : ∀ (offs : List ℝ) (acc : List Bool),
      (∀ Δ ∈ offs, 0 ≤ Δ ∧ Δ < twoPi) → acc.length = cs.length →
      (allOffsetsLoop cs offs acc).time ≤ 5 * offs.length * cs.length ∧
      (allOffsetsLoop cs offs acc).ret =
        (cs.zip acc).map fun p => p.2 && decide (∀ Δ ∈ offs, wrapAngle (p.1 + Δ) ∈ cs) := by
    intro offs
    induction offs with
    | nil =>
      intro acc _ hlen
      refine ⟨by simp [allOffsetsLoop, TimeM.time_pure], ?_⟩
      simp only [allOffsetsLoop, TimeM.ret_pure, List.not_mem_nil, false_implies, implies_true,
        decide_true, Bool.and_true]
      apply List.ext_getElem (by simp [hlen])
      intro i hi _
      simp [List.getElem_zip]
    | cons Δ rest ih =>
      intro acc hoffs hlen
      unfold allOffsetsLoop
      have hΔ := hoffs Δ (List.mem_cons_self ..)
      have hrest := fun d hd => hoffs d (List.mem_cons_of_mem _ hd)
      have hhits := sortedOffsetHits_spec cs hcs_pw hcs_rng hΔ.1 hΔ.2
      have hnext_len : (zipAnd acc (sortedOffsetHits cs Δ).ret).ret.length = cs.length := by
        rw [zipAnd_ret, hhits.2, List.length_zipWith, List.length_map, hlen, min_self]
      have hrec := ih (zipAnd acc (sortedOffsetHits cs Δ).ret).ret hrest hnext_len
      constructor
      · simp only [TimeM.time_bind, List.length_cons]
        have hz := zipAnd_time_le acc (sortedOffsetHits cs Δ).ret
        nlinarith [hhits.1, hrec.1]
      · simp only [TimeM.ret_bind]
        rw [hrec.2, zipAnd_ret, hhits.2]
        apply List.ext_getElem (by simp [hlen])
        intro i hi _
        simp only [List.length_map, List.length_zip, List.length_zipWith, hlen, min_self] at hi
        simp only [List.getElem_map, List.getElem_zip, List.getElem_zipWith, List.mem_cons,
          forall_eq_or_imp, Bool.and_assoc]
        by_cases h1 : wrapAngle (cs[i] + Δ) ∈ cs <;>
          by_cases h2 : ∀ a ∈ rest, wrapAngle (cs[i] + a) ∈ cs <;>
          simp [h1, h2]
  unfold allOffsetsInCandidates
  have h := hloop offsets (List.replicate cs.length true) hoff (by simp)
  refine ⟨h.1, ?_⟩
  rw [h.2]
  apply List.ext_getElem (by simp)
  intro i hi _
  simp only [List.length_map] at hi
  simp [List.getElem_zip]

/-! ### Section 5.1 Exact `O(n² |C|)` Algorithm for `C^locked O^locked S A^locked` -/

/-- Exact `O(n²)` admissibility test for `IsLockedAdmissible inst ord ratios i₀ ψ₀` in `TimeM ℕ`. -/
private noncomputable def checkLockedAdmissible {n : ℕ} (inst : OrbitalInstance n)
    (ord : Equiv.Perm (Fin n)) (ratios : Fin n → ℝ) (i₀ : Fin n) (ψ₀ : ℝ) : TimeM ℕ Bool := by
  classical
  exact do
    TimeM.tick (5 * n * n + 2 * n + 1)
    pure (decide (IsLockedAdmissible inst ord ratios i₀ ψ₀))

private noncomputable def pickBestCand (best : Option (ℝ × ℝ)) (c val : ℝ) : Option (ℝ × ℝ) := by
  classical
  exact match best with
    | none => some (c, val)
    | some (cb, vb) => if val < vb then some (c, val) else some (cb, vb)

private noncomputable def scanLockedCandStep {n : ℕ} (inst : OrbitalInstance n)
    (ord : Equiv.Perm (Fin n)) (ratios : Fin n → ℝ) (i₀ : Fin n)
    (c : ℝ) (ok : Bool) (best : Option (ℝ × ℝ)) : TimeM ℕ (Option (ℝ × ℝ)) := by
  classical
  exact
    if ok then do
      let adm ← checkLockedAdmissible inst ord ratios i₀ c
      if adm then do
        TimeM.tick n
        pure (pickBestCand best c (lockedTotalLengthAt inst ord ratios i₀ c))
      else pure best
    else pure best

private noncomputable def scanLockedCandidates' {n : ℕ} (inst : OrbitalInstance n)
    (ord : Equiv.Perm (Fin n)) (ratios : Fin n → ℝ) (i₀ : Fin n) :
    List (ℝ × Bool) → Option (ℝ × ℝ) → TimeM ℕ (Option (ℝ × ℝ))
  | [], best => pure best
  | (c, ok) :: rest, best => do
    TimeM.tick 1
    let nextBest ← scanLockedCandStep inst ord ratios i₀ c ok best
    scanLockedCandidates' inst ord ratios i₀ rest nextBest

private lemma scanLockedCandStep_time_le {n : ℕ} (inst : OrbitalInstance n)
    (ord : Equiv.Perm (Fin n)) (ratios : Fin n → ℝ) (i₀ : Fin n)
    (c : ℝ) (ok : Bool) (best : Option (ℝ × ℝ)) :
    (scanLockedCandStep inst ord ratios i₀ c ok best).time ≤ 5 * n * n + 3 * n + 1 := by
  classical
  unfold scanLockedCandStep
  split_ifs
  · simp only [TimeM.time_bind]
    have h1 : (checkLockedAdmissible inst ord ratios i₀ c).time = 5 * n * n + 2 * n + 1 := by
      simp [checkLockedAdmissible, TimeM.time_tick]
    split_ifs
    · simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure]; omega
    · simp only [TimeM.time_pure]; omega
  · simp only [TimeM.time_pure]; omega

private lemma scanLockedCandidates'_time_le {n : ℕ} (inst : OrbitalInstance n)
    (ord : Equiv.Perm (Fin n)) (ratios : Fin n → ℝ) (i₀ : Fin n)
    (pairs : List (ℝ × Bool)) (best : Option (ℝ × ℝ)) :
    (scanLockedCandidates' inst ord ratios i₀ pairs best).time ≤
      pairs.length * (5 * n * n + 3 * n + 2) := by
  induction pairs generalizing best with
  | nil => simp [scanLockedCandidates', TimeM.time_pure]
  | cons p rest ih =>
    rcases p with ⟨c, ok⟩
    unfold scanLockedCandidates'
    simp only [TimeM.time_bind, TimeM.time_tick, List.length_cons]
    have h1 := scanLockedCandStep_time_le inst ord ratios i₀ c ok best
    have h2 := ih (scanLockedCandStep inst ord ratios i₀ c ok best).ret
    nlinarith

/-- **Section 5.1 Exact `O(n² |C|)` Algorithm (`paper.md:220–227`)** in
`Cslib.Algorithms.Lean.TimeM ℕ`:
for any `C^locked O^locked S A^locked` instance with distinct feature radii, innermost feature
`i₀`, and circular-sorted wrapped candidate list `cs`:
1. Computes the `n` locked offsets `Δ_j = lockedPortOffset inst ord ratios i₀ j` (`O(n)`),
2. Sweeps `allOffsetsInCandidates cs offsets` (`O(n |C|)`) to find every `c ∈ cs` whose `n` shifted
   ports all lie in `cs`,
3. Checks crossing-free admissibility (`O(n²)`) and evaluates total leader length (`O(n)`) for each
   such `c`, returning the optimal innermost port and minimum total length (or `none` if
   infeasible). -/
noncomputable def solveLockedCandidatesLockedOrder {n : ℕ} (inst : OrbitalInstance n)
    (ord : Equiv.Perm (Fin n)) (ratios : Fin n → ℝ) (i₀ : Fin n) (cs : List ℝ) :
    TimeM ℕ (Option (ℝ × ℝ)) := do
  TimeM.tick (n + 1)
  let offsets := (List.finRange n).map fun j => lockedPortOffset inst ord ratios i₀ j
  let hits ← allOffsetsInCandidates cs offsets
  scanLockedCandidates' inst ord ratios i₀ (cs.zip hits) none

private lemma scanLockedCandidates'_spec {n : ℕ} (inst : OrbitalInstance n)
    (ord : Equiv.Perm (Fin n)) (ratios : Fin n → ℝ) (i₀ : Fin n)
    (pairs : List (ℝ × Bool)) (best : Option (ℝ × ℝ))
    (hbest : ∀ cb vb, best = some (cb, vb) →
      IsLockedAdmissible inst ord ratios i₀ cb ∧
      vb = lockedTotalLengthAt inst ord ratios i₀ cb) :
    let res := (scanLockedCandidates' inst ord ratios i₀ pairs best).ret
    (∀ c v, res = some (c, v) →
      ((best = some (c, v) ∨ (c, true) ∈ pairs) ∧
        IsLockedAdmissible inst ord ratios i₀ c ∧
        v = lockedTotalLengthAt inst ord ratios i₀ c)) ∧
    (∀ c v, res = some (c, v) → ∀ cb vb, best = some (cb, vb) → v ≤ vb) ∧
    (∀ c, (c, true) ∈ pairs → IsLockedAdmissible inst ord ratios i₀ c →
      ∃ c' v', res = some (c', v') ∧ v' ≤ lockedTotalLengthAt inst ord ratios i₀ c) := by
  classical
  induction pairs generalizing best with
  | nil =>
    simp only [scanLockedCandidates', TimeM.ret_pure, List.not_mem_nil, or_false,
      false_implies, implies_true, and_true]
    refine ⟨fun c v h => ⟨h, hbest c v h⟩,
      fun c v h cb vb h2 => by rw [h] at h2; cases h2; exact le_rfl⟩
  | cons p rest ih =>
    rcases p with ⟨c₁, ok₁⟩
    unfold scanLockedCandidates'
    simp only [TimeM.ret_bind]
    set nextBest := (scanLockedCandStep inst ord ratios i₀ c₁ ok₁ best).ret
    have hstep_ret : nextBest =
        if ok₁ = true ∧ IsLockedAdmissible inst ord ratios i₀ c₁ then
          pickBestCand best c₁ (lockedTotalLengthAt inst ord ratios i₀ c₁)
        else best := by
      dsimp only [nextBest]
      unfold scanLockedCandStep
      by_cases hok : ok₁ = true
      · simp only [hok, true_and, ↓reduceIte, TimeM.ret_bind]
        have hchk : (checkLockedAdmissible inst ord ratios i₀ c₁).ret =
            decide (IsLockedAdmissible inst ord ratios i₀ c₁) := by
          simp [checkLockedAdmissible]
        rw [hchk]
        by_cases hadm : IsLockedAdmissible inst ord ratios i₀ c₁
        · simp [hadm]
        · simp [hadm, TimeM.ret_pure]
      · simp [hok, TimeM.ret_pure]
    have hnb_inv : ∀ cb vb, nextBest = some (cb, vb) →
        (best = some (cb, vb) ∨ (cb = c₁ ∧ ok₁ = true)) ∧
        IsLockedAdmissible inst ord ratios i₀ cb ∧
        vb = lockedTotalLengthAt inst ord ratios i₀ cb := by
      intro cb vb h
      rw [hstep_ret] at h
      split_ifs at h with hc
      · cases best with
        | none =>
          simp only [pickBestCand, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          exact ⟨Or.inr ⟨rfl, hc.1⟩, hc.2, rfl⟩
        | some b =>
          rcases b with ⟨c0, v0⟩
          simp only [pickBestCand] at h
          split_ifs at h with hlt
          · simp only [Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            exact ⟨Or.inr ⟨rfl, hc.1⟩, hc.2, rfl⟩
          · simp only [Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            exact ⟨Or.inl rfl, hbest c0 v0 rfl⟩
      · exact ⟨Or.inl h, hbest cb vb h⟩
    have hnb_le_best : ∀ cb vb, best = some (cb, vb) →
        ∃ c' v', nextBest = some (c', v') ∧ v' ≤ vb := by
      intro cb vb h
      rw [hstep_ret]
      split_ifs with hc
      · rw [h]; simp only [pickBestCand]
        split_ifs with hlt
        · exact ⟨c₁, lockedTotalLengthAt inst ord ratios i₀ c₁, rfl, hlt.le⟩
        · exact ⟨cb, vb, rfl, le_rfl⟩
      · exact ⟨cb, vb, h, le_rfl⟩
    have hrec := ih nextBest (fun cb vb h => (hnb_inv cb vb h).2)
    have hne_pres : ∀ (ps : List (ℝ × Bool)) (bst : Option (ℝ × ℝ)),
        bst ≠ none → (scanLockedCandidates' inst ord ratios i₀ ps bst).ret ≠ none := by
      intro ps
      induction ps with
      | nil => intro bst h; simpa [scanLockedCandidates', TimeM.ret_pure] using h
      | cons q qs ih' =>
        rcases q with ⟨cq, okq⟩
        intro bst hbst
        unfold scanLockedCandidates'; simp only [TimeM.ret_bind]
        apply ih'
        unfold scanLockedCandStep
        split_ifs
        · simp only [TimeM.ret_bind]
          split_ifs
          · simp only [TimeM.ret_bind, TimeM.ret_pure, pickBestCand]
            cases bst with
            | none => simp
            | some b => rcases b with ⟨c0, v0⟩; dsimp only; split_ifs <;> simp
          · simpa [TimeM.ret_pure] using hbst
        · simpa [TimeM.ret_pure] using hbst
    refine ⟨?_, ?_, ?_⟩
    · intro c v hres
      obtain ⟨hor, hadm, hval⟩ := hrec.1 c v hres
      refine ⟨?_, hadm, hval⟩
      rcases hor with hnb | hmem
      · rcases (hnb_inv c v hnb).1 with hb | ⟨rfl, rfl⟩
        · exact Or.inl hb
        · exact Or.inr (List.mem_cons_self ..)
      · exact Or.inr (List.mem_cons_of_mem _ hmem)
    · intro c v hres cb vb hbest_eq
      obtain ⟨c', v', hnb_eq, hv'_le⟩ := hnb_le_best cb vb hbest_eq
      exact (hrec.2.1 c v hres c' v' hnb_eq).trans hv'_le
    · intro c hmem hadm
      rcases List.mem_cons.mp hmem with heq | htail
      · simp only [Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, rfl⟩
        have hc_cond : true = true ∧ IsLockedAdmissible inst ord ratios i₀ c := ⟨rfl, hadm⟩
        have hnb_eq : nextBest =
            pickBestCand best c (lockedTotalLengthAt inst ord ratios i₀ c) := by
          rw [hstep_ret]; simp [hc_cond]
        have hnb_ex : ∃ c' v', nextBest = some (c', v') ∧
            v' ≤ lockedTotalLengthAt inst ord ratios i₀ c := by
          rw [hnb_eq]
          cases best with
          | none => exact ⟨c, lockedTotalLengthAt inst ord ratios i₀ c, rfl, le_rfl⟩
          | some b =>
            rcases b with ⟨c0, v0⟩
            simp only [pickBestCand]
            split_ifs with hlt
            · exact ⟨c, lockedTotalLengthAt inst ord ratios i₀ c, rfl, le_rfl⟩
            · exact ⟨c0, v0, rfl, not_lt.mp hlt⟩
        obtain ⟨c', v', hnb_some, hv'_le⟩ := hnb_ex
        have hres_ne : (scanLockedCandidates' inst ord ratios i₀ rest nextBest).ret ≠ none :=
          hne_pres rest nextBest (by rw [hnb_some]; simp)
        rcases Option.ne_none_iff_exists'.mp hres_ne with ⟨⟨cr, vr⟩, hres_eq⟩
        exact ⟨cr, vr, hres_eq, (hrec.2.1 cr vr hres_eq c' v' hnb_some).trans hv'_le⟩
      · exact hrec.2.2 c htail hadm

/-- **Section 5.1 Main Theorem (`C^locked O^locked S A^locked`, `paper.md:220–227`)**:
Given any `C^locked O^locked S A^locked` instance `inst` with distinct feature radii, innermost
feature `i₀`, and canonical circular-sorted wrapped candidate list `cs` of `C`:
1. `solveLockedCandidatesLockedOrder` runs in `O(n² |C|)` time
   (`≤ (5 * n² + 8 * n + 2) * cs.length + n + 1`),
2. It returns `none` if and only if no valid crossing-free labeling of `inst` exists,
3. When it returns `some (ψ₀, val)`, `lockedLabelingAt inst ord ratios h0 h1 i₀ ψ₀` is an exact
   optimal crossing-free labeling of `inst` attaining minimum total leader length `val`. -/
theorem section_5_1_locked {n : ℕ} {inst : OrbitalInstance n}
    {C : Finset ℝ} (hcand : inst.candMode = .locked C)
    {ord : Equiv.Perm (Fin n)} (hord : inst.orderMode = .locked ord)
    {ratios : Fin n → ℝ} (h0 : ∀ i, 0 ≤ ratios i) (h1 : ∀ i, ratios i ≤ 1)
    (hanc : inst.anchorMode = .nonUniformLocked ratios h0 h1 ∨
      ∃ k hk0 hk1, inst.anchorMode = .uniformLocked k hk0 hk1 ∧ ∀ i, ratios i = k)
    (hdr : DistinctRadii inst) {i₀ : Fin n} (hinn : IsInnermost inst i₀)
    {cs : List ℝ} (hcs : IsSortedWrappedCandidates C cs) :
    let res := solveLockedCandidatesLockedOrder inst ord ratios i₀ cs
    res.time ≤ (5 * n ^ 2 + 8 * n + 2) * cs.length + (n + 1) ∧
    (res.ret = none ↔ ¬ ∃ L : RawLabeling inst, IsValidLabeling inst L) ∧
    (∀ ψ₀ val, res.ret = some (ψ₀, val) →
      let Lstar := lockedLabelingAt inst ord ratios h0 h1 i₀ ψ₀
      IsOptimalLabeling inst Lstar ∧ Lstar.totalLength = val) := by
  classical
  intro res
  -- Relax `candMode` to `.free` to reuse `admissible_iff_in_open_arcs`.
  let instFree : OrbitalInstance n := { inst with candMode := .free }
  have hordF : instFree.orderMode = .locked ord := hord
  have hancF : instFree.anchorMode = .nonUniformLocked ratios h0 h1 ∨
      ∃ k hk0 hk1, instFree.anchorMode = .uniformLocked k hk0 hk1 ∧ ∀ i, ratios i = k := hanc
  have hdrF : DistinctRadii instFree :=
    (distinctRadii_iff instFree).mpr ((distinctRadii_iff inst).mp hdr)
  have hinnF : IsInnermost instFree i₀ :=
    (isInnermost_iff instFree i₀).mpr ((isInnermost_iff inst i₀).mp hinn)
  have hadm_free := admissible_iff_in_open_arcs (inst := instFree) rfl hordF h0 h1 hancF hdrF hinnF
  have hoff_eq_F : ∀ j, lockedPortOffset inst ord ratios i₀ j =
      lockedPortOffset instFree ord ratios i₀ j := fun j => by
    simp only [lockedPortOffset_eq, OrbitalInstance.prefixAngle_eq,
      OrbitalInstance.labelAngleSpan_eq]
    rfl
  have hadm_eq_F : ∀ ψ₀, IsLockedAdmissible inst ord ratios i₀ ψ₀ ↔
      IsLockedAdmissible instFree ord ratios i₀ ψ₀ := fun ψ₀ => by
    rw [isLockedAdmissible_iff, isLockedAdmissible_iff]
    have hlow : ∀ j, lockedAdmissibleLow inst ord ratios i₀ j =
        lockedAdmissibleLow instFree ord ratios i₀ j := fun j => by
      have h1 : ∀ u, lockedAdmissibleLow inst ord ratios i₀ j < u ↔
          lockedAdmissibleLow instFree ord ratios i₀ j < u := fun u => by
        rw [lockedAdmissibleLow_lt_iff, lockedAdmissibleLow_lt_iff]
        simp only [hoff_eq_F]
        rfl
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := (h1 _).mp (show lockedAdmissibleLow inst ord ratios i₀ j <
          (lockedAdmissibleLow inst ord ratios i₀ j +
            lockedAdmissibleLow instFree ord ratios i₀ j) / 2 by linarith)
        linarith
      · have := (h1 _).mpr (show lockedAdmissibleLow instFree ord ratios i₀ j <
          (lockedAdmissibleLow inst ord ratios i₀ j +
            lockedAdmissibleLow instFree ord ratios i₀ j) / 2 by linarith)
        linarith
    have hhigh : ∀ j, lockedAdmissibleHigh inst ord ratios i₀ j =
        lockedAdmissibleHigh instFree ord ratios i₀ j := fun j => by
      have h1 : ∀ u, u < lockedAdmissibleHigh inst ord ratios i₀ j ↔
          u < lockedAdmissibleHigh instFree ord ratios i₀ j := fun u => by
        rw [lt_lockedAdmissibleHigh_iff, lt_lockedAdmissibleHigh_iff]
        simp only [hoff_eq_F]
        rfl
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := (h1 _).mpr (show
          (lockedAdmissibleHigh inst ord ratios i₀ j +
            lockedAdmissibleHigh instFree ord ratios i₀ j) / 2 <
          lockedAdmissibleHigh instFree ord ratios i₀ j by linarith)
        linarith
      · have := (h1 _).mp (show
          (lockedAdmissibleHigh inst ord ratios i₀ j +
            lockedAdmissibleHigh instFree ord ratios i₀ j) / 2 <
          lockedAdmissibleHigh inst ord ratios i₀ j by linarith)
        linarith
    have hinj : Function.Injective (lockedPortOffset inst ord ratios i₀) ↔
        Function.Injective (lockedPortOffset instFree ord ratios i₀) := by
      simp only [Function.Injective, hoff_eq_F]
    simp only [hinj, hlow, hhigh]
    rfl
  have htot_eq_F : ∀ ψ₀, lockedTotalLengthAt inst ord ratios i₀ ψ₀ =
      lockedTotalLengthAt instFree ord ratios i₀ ψ₀ := fun ψ₀ => by
    rw [lockedTotalLengthAt_eq, lockedTotalLengthAt_eq]
    simp only [hoff_eq_F]
    rfl
  -- Transport `RawLabeling` between `inst` and `instFree` preserving ports, leaders, and lengths.
  let toFree : RawLabeling inst → RawLabeling instFree := fun L =>
    ⟨L.baseAngle, L.order, L.ratios, L.ratios_nonneg, L.ratios_le_one, L.dirs⟩
  have htoFree_port : ∀ L j, (toFree L).portAngle j = L.portAngle j := fun L j => by
    simp only [RawLabeling.portAngle_eq, RawLabeling.labelStartAngle_eq,
      OrbitalInstance.prefixAngle_eq, OrbitalInstance.labelAngleSpan_eq]
    rfl
  have htoFree_lead : ∀ L j, (toFree L).leader j = L.leader j := fun L j => by
    rw [RawLabeling.leader_eq, RawLabeling.leader_eq, htoFree_port L j]
  have htoFree_len : ∀ L, (toFree L).totalLength = L.totalLength := fun L => by
    rw [RawLabeling.totalLength_eq, RawLabeling.totalLength_eq]
    exact Finset.sum_congr rfl fun j _ => congrArg Leader.length (htoFree_lead L j)
  have htoFree_cf : ∀ L, (toFree L).IsCrossingFree ↔ L.IsCrossingFree := fun L => by
    rw [RawLabeling.isCrossingFree_iff, RawLabeling.isCrossingFree_iff]
    simp only [htoFree_lead]
  have htoFree_can : ∀ ψ₀, toFree (lockedLabelingAt inst ord ratios h0 h1 i₀ ψ₀) =
      lockedLabelingAt instFree ord ratios h0 h1 i₀ ψ₀ := fun ψ₀ => by
    ext j
    · dsimp only [toFree]
      rw [lockedLabelingAt_baseAngle, lockedLabelingAt_baseAngle]
      simp only [OrbitalInstance.prefixAngle_eq, OrbitalInstance.labelAngleSpan_eq]
      rfl
    · dsimp only [toFree]
      rw [lockedLabelingAt_order, lockedLabelingAt_order]
    · dsimp only [toFree]
      rw [lockedLabelingAt_ratios, lockedLabelingAt_ratios]
    · dsimp only [toFree]
      rw [lockedLabelingAt_dirs, lockedLabelingAt_dirs, hoff_eq_F]
  -- Offsets list & its properties:
  let offsets := (List.finRange n).map fun j => lockedPortOffset inst ord ratios i₀ j
  have hoff_len : offsets.length = n := by simp [offsets]
  have hoff_rng : ∀ Δ ∈ offsets, 0 ≤ Δ ∧ Δ < twoPi := by
    intro Δ hΔ
    simp only [offsets, List.mem_map, List.mem_finRange, true_and] at hΔ
    rcases hΔ with ⟨j, rfl⟩
    exact lockedPortOffset_mem_Ico inst ord ratios i₀ j
  have hall := allOffsetsInCandidates_spec cs hcs.1 hcs.2.1 offsets hoff_rng
  have hhits_len : (allOffsetsInCandidates cs offsets).ret.length = cs.length := by
    rw [hall.2, List.length_map]
  -- Time bound:
  have htime : res.time ≤ (5 * n ^ 2 + 8 * n + 2) * cs.length + (n + 1) := by
    dsimp only [res]
    unfold solveLockedCandidatesLockedOrder
    simp only [TimeM.time_bind, TimeM.time_tick]
    have hsc := scanLockedCandidates'_time_le inst ord ratios i₀
      (cs.zip (allOffsetsInCandidates cs offsets).ret) none
    simp only [List.length_zip, hhits_len, min_self] at hsc
    have h1_time := hall.1
    rw [hoff_len] at h1_time
    have hsq : n ^ 2 = n * n := sq n
    nlinarith
  -- Characterization of `(c, true) ∈ cs.zip hits`:
  have hzip_mem : ∀ c : ℝ,
      (c, true) ∈ cs.zip (allOffsetsInCandidates cs offsets).ret ↔
        c ∈ cs ∧ ∀ j : Fin n, wrapAngle (c + lockedPortOffset inst ord ratios i₀ j) ∈ cs := by
    intro c
    rw [hall.2]
    have hzip_eq : cs.zip (cs.map fun x => decide (∀ Δ ∈ offsets, wrapAngle (x + Δ) ∈ cs)) =
        cs.map fun x => (x, decide (∀ Δ ∈ offsets, wrapAngle (x + Δ) ∈ cs)) := by
      apply List.ext_getElem (by simp)
      intro i hi _
      simp [List.getElem_zip]
    rw [hzip_eq, List.mem_map]
    constructor
    · rintro ⟨x, hx, heq⟩
      simp only [Prod.mk.injEq, decide_eq_true_eq] at heq
      rcases heq with ⟨rfl, hall_x⟩
      refine ⟨hx, fun j => hall_x _ (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)⟩
    · rintro ⟨hc, hall_c⟩
      refine ⟨c, hc, ?_⟩
      simp only [Prod.mk.injEq, true_and, decide_eq_true_eq]
      intro Δ hΔ
      simp only [offsets, List.mem_map, List.mem_finRange, true_and] at hΔ
      rcases hΔ with ⟨j, rfl⟩
      exact hall_c j
  -- Validity of `lockedLabelingAt` on `inst` vs `instFree`:
  have hval_can_iff : ∀ ψ₀ : ℝ,
      IsValidLabeling inst (lockedLabelingAt inst ord ratios h0 h1 i₀ ψ₀) ↔
        IsLockedAdmissible inst ord ratios i₀ ψ₀ ∧
        ∀ j : Fin n, wrapAngle (ψ₀ + lockedPortOffset inst ord ratios i₀ j) ∈ cs := by
    intro ψ₀
    rw [isValidLabeling_iff, RawLabeling.satisfiesCOSA_iff, hcand]
    have hfree_val := hadm_free.1 ψ₀
    rw [← htoFree_can ψ₀, isValidLabeling_iff, RawLabeling.satisfiesCOSA_iff,
      htoFree_cf] at hfree_val
    constructor
    · rintro ⟨⟨hcands, hord', hanc'⟩, hcf⟩
      refine ⟨(hadm_eq_F ψ₀).mpr (hfree_val.mp ⟨⟨trivial, hord', hanc'⟩, hcf⟩), fun j => ?_⟩
      rw [hcs.2.2]
      rcases hcands j with ⟨c, hc, hwrap⟩
      rw [lockedLabelingAt_portAngle_wrap inst ord ratios h0 h1 i₀ ψ₀ j] at hwrap
      exact ⟨c, hc, hwrap.symm⟩
    · rintro ⟨hadm, hall_ports⟩
      obtain ⟨⟨_, hord', hanc'⟩, hcf⟩ := hfree_val.mpr ((hadm_eq_F ψ₀).mp hadm)
      refine ⟨⟨fun j => ?_, hord', hanc'⟩, hcf⟩
      have hmem := (hcs.2.2 _).mp (hall_ports j)
      rcases hmem with ⟨c, hc, hwrap⟩
      refine ⟨c, hc, ?_⟩
      rw [lockedLabelingAt_portAngle_wrap inst ord ratios h0 h1 i₀ ψ₀ j, hwrap]
  -- Every valid labeling `L` of `inst` yields a valid `c ∈ cs` with
  -- `lockedTotalLengthAt ≤ L.totalLength`.
  have hfrom_valid : ∀ L : RawLabeling inst, IsValidLabeling inst L →
      let c := wrapAngle (L.portAngle i₀)
      (c, true) ∈ cs.zip (allOffsetsInCandidates cs offsets).ret ∧
      IsLockedAdmissible inst ord ratios i₀ c ∧
      lockedTotalLengthAt inst ord ratios i₀ c ≤ L.totalLength := by
    intro L hval c
    have hval_split := (isValidLabeling_iff inst L).mp hval
    have hcosa := (RawLabeling.satisfiesCOSA_iff L).mp hval_split.1
    have hcands : ∀ j, ∃ x ∈ C, wrapAngle (L.portAngle j) = wrapAngle x := by
      have h := hcosa.1; rw [hcand] at h; exact h
    have hcyc : SameCyclicOrder ord L.order := by
      have h := hcosa.2.1; rw [hord] at h; exact h
    have hρ : ∀ j, L.ratios j = ratios j := by
      rcases hanc with h | ⟨k, _, _, h, hk⟩
      · have h' := hcosa.2.2; rw [h] at h'; exact h'
      · have h' := hcosa.2.2; rw [h] at h'; intro j; rw [h' j, hk j]
    have hc_mem : c ∈ cs := by
      rw [hcs.2.2]
      rcases hcands i₀ with ⟨x, hx, hw⟩
      exact ⟨x, hx, hw.symm⟩
    have hall_c : ∀ j : Fin n, wrapAngle (c + lockedPortOffset inst ord ratios i₀ j) ∈ cs := by
      intro j
      rw [hcs.2.2]
      rcases hcands j with ⟨x, hx, hw⟩
      refine ⟨x, hx, ?_⟩
      rw [← hw, portAngle_eq_innermost_add_offset L hcyc hρ i₀ j]
      dsimp only [c]
      rw [wrapAngle_add_wrapAngle_left]
    -- Use `hadm_free.2.2` on `toFree L`.
    have hvalF : IsValidLabeling instFree (toFree L) :=
      (isValidLabeling_iff instFree (toFree L)).mpr
        ⟨(RawLabeling.satisfiesCOSA_iff (toFree L)).mpr ⟨trivial, hcosa.2.1, hcosa.2.2⟩,
          (htoFree_cf L).mpr hval_split.2⟩
    obtain ⟨hadm_raw, hlen_raw⟩ := hadm_free.2.2 (toFree L) hvalF
    rw [htoFree_port L i₀] at hadm_raw hlen_raw
    rw [htoFree_len L] at hlen_raw
    -- Admissibility and `lockedTotalLengthAt` depend only on `wrapAngle ψ₀`.
    have hccw_wrap : ∀ φ, ccwDist c φ = ccwDist (L.portAngle i₀) φ := fun φ => by
      rw [ccwDist_eq_wrapAngle, ccwDist_eq_wrapAngle, ← wrapAngle_sub_wrapAngle_right]
      dsimp only [c]
      rw [wrapAngle_wrapAngle, wrapAngle_sub_wrapAngle_right]
    have harc_wrap : arcDist (inst.features i₀).angle c =
        arcDist (inst.features i₀).angle (L.portAngle i₀) := by
      rw [arcDist_eq_min, arcDist_eq_min]
      congr 1
      · rw [ccwDist_eq_wrapAngle, ccwDist_eq_wrapAngle, ← wrapAngle_sub_wrapAngle_left]
        dsimp only [c]
        rw [wrapAngle_wrapAngle, wrapAngle_sub_wrapAngle_left]
      · rw [cwDist_eq_wrapAngle, cwDist_eq_wrapAngle, ← wrapAngle_sub_wrapAngle_right]
        dsimp only [c]
        rw [wrapAngle_wrapAngle, wrapAngle_sub_wrapAngle_right]
    have hadm_c : IsLockedAdmissible inst ord ratios i₀ c := by
      have hadm_inst := (hadm_eq_F (L.portAngle i₀)).mpr hadm_raw
      rw [isLockedAdmissible_iff] at hadm_inst ⊢
      refine ⟨hadm_inst.1, fun j hj => ?_⟩
      simpa only [hccw_wrap] using hadm_inst.2 j hj
    have hlen_c : lockedTotalLengthAt inst ord ratios i₀ c =
        lockedTotalLengthAt instFree ord ratios i₀ (L.portAngle i₀) := by
      rw [← htot_eq_F (L.portAngle i₀), lockedTotalLengthAt_eq, lockedTotalLengthAt_eq,
        harc_wrap]
      congr 1
      exact Finset.sum_congr rfl fun j _ => by rw [hccw_wrap]
    refine ⟨(hzip_mem c).mpr ⟨hc_mem, hall_c⟩, hadm_c, by rw [hlen_c]; exact hlen_raw⟩
  have hsc_spec := scanLockedCandidates'_spec inst ord ratios i₀
    (cs.zip (allOffsetsInCandidates cs offsets).ret) none (fun _ _ h => by cases h)
  have hret_eq : res.ret =
      (scanLockedCandidates' inst ord ratios i₀
        (cs.zip (allOffsetsInCandidates cs offsets).ret) none).ret := by
    simp [res, solveLockedCandidatesLockedOrder, TimeM.ret_bind, offsets]
  refine ⟨htime, ?_, ?_⟩
  · -- Part 2: `res.ret = none ↔ ¬ ∃ L, IsValidLabeling inst L`.
    constructor
    · rintro hnone ⟨L, hval⟩
      obtain ⟨hmem, hadm, _⟩ := hfrom_valid L hval
      obtain ⟨c', v', hsome, _⟩ := hsc_spec.2.2 _ hmem hadm
      rw [← hret_eq, hnone] at hsome
      cases hsome
    · intro hno
      by_contra hne
      rcases Option.ne_none_iff_exists'.mp hne with ⟨⟨ψ₀, val⟩, hsome⟩
      rw [hret_eq] at hsome
      obtain ⟨hor, hadm, _⟩ := hsc_spec.1 ψ₀ val hsome
      have hmem : (ψ₀, true) ∈ cs.zip (allOffsetsInCandidates cs offsets).ret := by
        rcases hor with h | h
        · cases h
        · exact h
      have hval := (hval_can_iff ψ₀).mpr ⟨hadm, ((hzip_mem ψ₀).mp hmem).2⟩
      exact hno ⟨lockedLabelingAt inst ord ratios h0 h1 i₀ ψ₀, hval⟩
  · -- Part 3: optimality of returned `(ψ₀, val)`.
    intro ψ₀ val hsome Lstar
    rw [hret_eq] at hsome
    obtain ⟨hor, hadm, hval_eq⟩ := hsc_spec.1 ψ₀ val hsome
    have hmem : (ψ₀, true) ∈ cs.zip (allOffsetsInCandidates cs offsets).ret := by
      rcases hor with h | h
      · cases h
      · exact h
    have hval_star : IsValidLabeling inst Lstar :=
      (hval_can_iff ψ₀).mpr ⟨hadm, ((hzip_mem ψ₀).mp hmem).2⟩
    have hlen_star : Lstar.totalLength = val := by
      rw [hval_eq, htot_eq_F ψ₀, ← hadm_free.2.1 ψ₀ ((hadm_eq_F ψ₀).mp hadm),
        ← htoFree_can ψ₀, htoFree_len]
    refine ⟨(isOptimalLabeling_iff inst Lstar).mpr ⟨hval_star, fun L' hval' => ?_⟩, hlen_star⟩
    obtain ⟨hmem', hadm', hlen'_le⟩ := hfrom_valid L' hval'
    obtain ⟨c', v', hsome', hv'_le⟩ := hsc_spec.2.2 _ hmem' hadm'
    rw [hsome] at hsome'
    cases hsome'
    linarith

/-- **Section 5.1 Uniform-Free Extension (`C^locked O^locked S_≡ A_≡^free`, `paper.md:227`)**:
By Observation 3.1 (`observation_3_1_free`), fixing any uniform anchor ratio (e.g. `0`) reduces
`C^locked O^locked S_≡ A_≡^free` directly to `solveLockedCandidatesLockedOrder` in `O(n² |C|)`
time. -/
theorem section_5_1_uniformFree {n : ℕ} {inst : OrbitalInstance n}
    {C : Finset ℝ} (hcand : inst.candMode = .locked C)
    {ord : Equiv.Perm (Fin n)} (hord : inst.orderMode = .locked ord)
    (hsz : inst.sizeMode = .uniform)
    (hanc : inst.anchorMode = .uniformFree)
    (hdr : DistinctRadii inst) {i₀ : Fin n} (hinn : IsInnermost inst i₀)
    {cs : List ℝ} (hcs : IsSortedWrappedCandidates C cs) :
    let instLocked : OrbitalInstance n :=
      { inst with anchorMode := .uniformLocked 0 le_rfl zero_le_one }
    let res := solveLockedCandidatesLockedOrder instLocked ord (fun _ => 0) i₀ cs
    res.time ≤ (5 * n ^ 2 + 8 * n + 2) * cs.length + (n + 1) ∧
    (res.ret = none ↔ ¬ ∃ L : RawLabeling inst, IsValidLabeling inst L) ∧
    (∀ ψ₀ val, res.ret = some (ψ₀, val) →
      ∃ Lstar : RawLabeling inst, IsOptimalLabeling inst Lstar ∧ Lstar.totalLength = val) := by
  intro instLocked res
  have hdrL : DistinctRadii instLocked :=
    (distinctRadii_iff instLocked).mpr ((distinctRadii_iff inst).mp hdr)
  have hinnL : IsInnermost instLocked i₀ :=
    (isInnermost_iff instLocked i₀).mpr ((isInnermost_iff inst i₀).mp hinn)
  have h51 := section_5_1_locked (inst := instLocked) (C := C) hcand (ord := ord) hord
    (ratios := fun _ => 0) (fun _ => le_rfl) (fun _ => zero_le_one)
    (Or.inr ⟨0, le_rfl, zero_le_one, rfl, fun _ => rfl⟩) hdrL hinnL hcs
  have hobs := observation_3_1_free inst.disk inst.features inst.sum_labelLen
    (inst.size_compat hsz) inst.candMode inst.orderMode le_rfl zero_le_one
  have hinst_eq : (⟨inst.disk, inst.features, inst.sum_labelLen, inst.candMode, inst.orderMode,
      .uniform, fun _ => inst.size_compat hsz, .uniformFree⟩ : OrbitalInstance n) = inst := by
    cases inst with | mk d f hs cm om sm sc am =>
      dsimp only at hsz hanc; subst hsz; subst hanc; rfl
  have hlocked_eq : (⟨inst.disk, inst.features, inst.sum_labelLen, inst.candMode, inst.orderMode,
      .uniform, fun _ => inst.size_compat hsz, .uniformLocked 0 le_rfl zero_le_one⟩ :
      OrbitalInstance n) = instLocked := by
    cases inst with | mk d f hs cm om sm sc am =>
      dsimp only at hsz; subst hsz; rfl
  rw [hinst_eq, hlocked_eq] at hobs
  refine ⟨h51.1, ?_, ?_⟩
  · rw [h51.2.1]
    constructor
    · rintro hno ⟨L, hval⟩
      obtain ⟨L', hval', _⟩ := hobs.1 L hval
      exact hno ⟨L', hval'⟩
    · rintro hno ⟨L', hval'⟩
      obtain ⟨L, hval, _⟩ := hobs.2 L' hval'
      exact hno ⟨L, hval⟩
  · intro ψ₀ val hsome
    obtain ⟨hopt', hlen'⟩ := h51.2.2 ψ₀ val hsome
    have hopt'_split := (isOptimalLabeling_iff instLocked _).mp hopt'
    obtain ⟨Lstar, hval_star, hlen_eq⟩ := hobs.2 _ hopt'_split.1
    refine ⟨Lstar, (isOptimalLabeling_iff inst Lstar).mpr ⟨hval_star, fun L' hval' => ?_⟩,
      by linarith⟩
    obtain ⟨L'', hval'', hlen''⟩ := hobs.1 L' hval'
    have hle := hopt'_split.2 L'' hval''
    linarith

end Papers.arxiv_2403_19052
