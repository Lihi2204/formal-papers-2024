module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paolo Giordano, "Interaction spaces:
   towards a universal mathematical theory of complex systems", arXiv:2407.02175 (v1),
   https://arxiv.org/abs/2407.02175. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_02175.EventSets

import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Order.Monotone

/-!
# Clock Functions, Theorem 3.7, and Arrival-Time Properties

This module proves all seven parts of Theorem 3.7 (`thm:clock`) together with counterexamples and
sharp repairs for the unbounded (`t_end = +∞`) and left-endpoint (`t = t_1 ∈ T`) cases,
unconditional uniqueness `T = τ([t_st, t_end]) \ {+∞}`, clock constructors, and canonical
arrival-time monotonicity and countable-interval structure.

## Main declarations

- `Papers.arxiv_2407_02175.IsDiscrContEventSet.isClockFunction`,
  `Papers.arxiv_2407_02175.clockOfEvents_attained_of_isClosed`
- `Papers.arxiv_2407_02175.IsDiscrContEventSet.exists_isLeast_clock_start`,
  `Papers.arxiv_2407_02175.IsDiscrContEventSet.exists_isGreatest`,
  `Papers.arxiv_2407_02175.isDiscrContEventSet_nat_top`,
  `Papers.arxiv_2407_02175.clockOfEvents_end_eq_coe_of_isGreatest`,
  `Papers.arxiv_2407_02175.clockOfEvents_le_of_isGreatest_lt_tend`,
  `Papers.arxiv_2407_02175.le_clockOfEvents`,
  `Papers.arxiv_2407_02175.clockOfEvents_eq_self_iff`,
  `Papers.arxiv_2407_02175.monotone_clockOfEvents`,
  `Papers.arxiv_2407_02175.clockOfEvents_pair_at_left_ne`,
  `Papers.arxiv_2407_02175.clockOfEvents_eq_on_Ioc_of_disjoint_Ioo`,
  `Papers.arxiv_2407_02175.clockOfEvents_continuousWithinAt_left_of_disjoint_Ioo`,
  `Papers.arxiv_2407_02175.clockOfEvents_eq_on_Icc_iff_notMem`,
  `Papers.arxiv_2407_02175.clockEventSet_clockOfEvents`,
  `Papers.arxiv_2407_02175.clockOfEvents_injOn`,
  `Papers.arxiv_2407_02175.range_clockOfEvents_eq_image_of_isGreatest_coe`,
  `Papers.arxiv_2407_02175.range_clockOfEvents_eq_image_union_top`
- `Papers.arxiv_2407_02175.arrivalTime_clockOfEvents_of_pts`,
  `Papers.arxiv_2407_02175.arrivalTime_clockOfEvents_of_ivl`,
  `Papers.arxiv_2407_02175.arrivalTime_le_self`,
  `Papers.arxiv_2407_02175.arrivalTime_mem_clockCodomain`,
  `Papers.arxiv_2407_02175.arrivalTime_monotone`,
  `Papers.arxiv_2407_02175.arrivalTime_countable_range`,
  `Papers.arxiv_2407_02175.ordConnected_preimage_arrivalTime`

## Source correspondence

- `IS.tex`, Def. `\label{def:setOftimeEvents}` (lines 1162-1185)
- `IS.tex`, Thm. `\label{thm:clock}` (lines 1214-1233)
- `IS.tex`, Def. `\label{def:dataInt}` arrival-time map (lines 1262-1272)
-/

public section

namespace Papers.arxiv_2407_02175

/-! ### Codomain, attainment, and Theorem 3.7 -/

section ClockTheorem

/-- Every clock generated from `T ⊆ [t_st, t_end]` takes values in `[t_st, t_end] ∪ {+∞}`. -/
theorem clockOfEvents_mem_clockCodomain {tst : ℝ} {tend : EReal} {T : Set ℝ}
    (hT : T ⊆ timeInterval tst tend) (t : TimePoint tst tend) :
    clockOfEvents tst tend T t ∈ clockCodomain tst tend := by
  rw [clockOfEvents_apply, mem_clockCodomain_iff]
  set S : Set EReal := {y : EReal | ∃ s ∈ T, t.1 ≤ s ∧ y = (s : EReal)}
  refine ⟨le_sInf ?_, ?_⟩
  · rintro y ⟨s, _, hts, rfl⟩
    have ht_ge : tst ≤ t.1 := (mem_timeInterval_iff.mp t.2).1
    exact EReal.coe_le_coe_iff.mpr (ht_ge.trans hts)
  · by_cases hS : S.Nonempty
    · left
      rcases hS with ⟨y, s, hsT, hts, rfl⟩
      have hle : sInf S ≤ (s : EReal) := sInf_le (by exact ⟨s, hsT, hts, rfl⟩)
      exact hle.trans (mem_timeInterval_iff.mp (hT hsT)).2
    · right
      rw [Set.not_nonempty_iff_eq_empty.mp hS, sInf_empty]

/-- Any discrete/continuous set of time events generates a valid `IsClockFunction`. -/
theorem IsDiscrContEventSet.isClockFunction {tst : ℝ} {tend : EReal} {T : Set ℝ}
    (h : IsDiscrContEventSet tst tend T) :
    IsClockFunction tst tend (clockOfEvents tst tend T) := by
  rw [isClockFunction_iff]
  exact ⟨clockOfEvents_mem_clockCodomain h.subset_timeInterval, ⟨T, h, rfl⟩⟩

/-- Key attainment lemma: if `T` is closed and `{s ∈ T | t.1 ≤ s}` is nonempty, then the infimum
`clockOfEvents tst tend T t` is attained as a real minimum `m ∈ T` with `t.1 ≤ m`. -/
theorem clockOfEvents_attained_of_isClosed {tst : ℝ} {tend : EReal} {T : Set ℝ}
    (hclosed : IsClosed T) (t : TimePoint tst tend)
    (hne : ({s ∈ T | t.1 ≤ s}).Nonempty) :
    ∃ m ∈ T, t.1 ≤ m ∧ (∀ s ∈ T, t.1 ≤ s → m ≤ s) ∧
      clockOfEvents tst tend T t = (m : EReal) := by
  let A : Set ℝ := {s ∈ T | t.1 ≤ s}
  have hA_closed : IsClosed A := hclosed.inter isClosed_Ici
  have hA_bdd : BddBelow A := ⟨t.1, fun _ hs ↦ hs.2⟩
  have hleast : IsLeast A (sInf A) := hA_closed.isLeast_csInf hne hA_bdd
  refine ⟨sInf A, hleast.1.1, hleast.1.2, fun s hs hts ↦ hleast.2 ⟨hs, hts⟩, ?_⟩
  rw [clockOfEvents_apply]
  apply le_antisymm
  · exact sInf_le ⟨sInf A, hleast.1.1, hleast.1.2, rfl⟩
  · apply le_sInf
    rintro y ⟨s, hs, hts, rfl⟩
    exact EReal.coe_le_coe_iff.mpr (hleast.2 ⟨hs, hts⟩)

/-- If `{s ∈ T | t.1 ≤ s}` is empty, then `clockOfEvents tst tend T t = ⊤`. -/
theorem clockOfEvents_eq_top_of_empty {tst : ℝ} {tend : EReal} {T : Set ℝ}
    {t : TimePoint tst tend} (hemp : ∀ s ∈ T, s < t.1) :
    clockOfEvents tst tend T t = ⊤ := by
  rw [clockOfEvents_apply]
  have hS : {y : EReal | ∃ s ∈ T, t.1 ≤ s ∧ y = (s : EReal)} = ∅ := by
    ext y
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨s, hs, hts, _⟩
    exact (hemp s hs).not_ge hts
  rw [hS, sInf_empty]

theorem clockOfEvents_eq_top_iff_of_isClosed {tst : ℝ} {tend : EReal} {T : Set ℝ}
    (hclosed : IsClosed T) (t : TimePoint tst tend) :
    clockOfEvents tst tend T t = ⊤ ↔ ∀ s ∈ T, s < t.1 := by
  constructor
  · intro htop s hs
    by_contra hle
    push Not at hle
    rcases clockOfEvents_attained_of_isClosed hclosed t ⟨s, hs, hle⟩ with ⟨m, _, _, _, hm⟩
    rw [htop] at hm
    exact EReal.top_ne_coe _ hm
  · exact clockOfEvents_eq_top_of_empty

/-- Nonemptiness edge case for Theorem 3.7(i): the empty event set `∅` is a valid
`IsDiscrContEventSet`, yet has neither a minimum nor a maximum. -/
theorem not_exists_isLeast_empty : ¬ ∃ m : ℝ, IsLeast (∅ : Set ℝ) m := by
  rintro ⟨m, hm, _⟩
  exact hm

/-- Theorem 3.7(i), minimum part (unconditional when `T.Nonempty` and `t_st < t_end`, even if
`t_end = +∞`): `T` admits a minimum `m`, and `clockOfEvents tst tend T (startPoint hlt) = m`. -/
theorem IsDiscrContEventSet.exists_isLeast_clock_start {tst : ℝ} {tend : EReal} {T : Set ℝ}
    (hT : IsDiscrContEventSet tst tend T) (hne : T.Nonempty) (hlt : (tst : EReal) < tend) :
    ∃ m : ℝ, IsLeast T m ∧ clockOfEvents tst tend T (startPoint hlt) = (m : EReal) := by
  have hsub := hT.subset_timeInterval
  have hcoe : ((startPoint hlt : TimePoint tst tend) : ℝ) = tst := coe_startPoint hlt
  have hA_ne : ({s ∈ T | (startPoint hlt).1 ≤ s}).Nonempty := by
    rcases hne with ⟨s, hs⟩
    exact ⟨s, hs, hcoe.symm ▸ (mem_timeInterval_iff.mp (hsub hs)).1⟩
  rcases clockOfEvents_attained_of_isClosed hT.isClosed (startPoint hlt) hA_ne with
    ⟨m, hmT, _, hmin, hclk⟩
  exact ⟨m, ⟨hmT, fun s hs ↦ hmin s hs (hcoe.symm ▸ (mem_timeInterval_iff.mp (hsub hs)).1)⟩, hclk⟩

/-- Theorem 3.7(i), maximum part (sharp repair): when `T.Nonempty` and `BddAbove T`, `T` admits a
maximum `M`. -/
theorem IsDiscrContEventSet.exists_isGreatest {tst : ℝ} {tend : EReal} {T : Set ℝ}
    (hT : IsDiscrContEventSet tst tend T) (hne : T.Nonempty) (hbdd : BddAbove T) :
    ∃ M : ℝ, IsGreatest T M :=
  ⟨sSup T, hT.isClosed.isGreatest_csSup hne hbdd⟩

/-- Whenever `t_end < +∞`, every `T ⊆ [t_st, t_end]` is bounded above, so `IsGreatest T M` holds
automatically whenever `T.Nonempty`. -/
theorem IsDiscrContEventSet.exists_isGreatest_of_lt_top {tst : ℝ} {tend : EReal} {T : Set ℝ}
    (hT : IsDiscrContEventSet tst tend T) (hne : T.Nonempty) (htend : tend < ⊤) :
    ∃ M : ℝ, IsGreatest T M := by
  have hbdd : BddAbove T := by
    induction tend using EReal.rec with
    | bot =>
      rcases hne with ⟨s, hs⟩
      have hs_bot := (mem_timeInterval_iff.mp (hT.subset_timeInterval hs)).2
      exact (EReal.coe_ne_bot s (le_bot_iff.mp hs_bot)).elim
    | coe b =>
      refine ⟨b, fun s hs ↦ ?_⟩
      exact EReal.coe_le_coe_iff.mp (mem_timeInterval_iff.mp (hT.subset_timeInterval hs)).2
    | top =>
      exact (lt_irrefl (⊤ : EReal) htend).elim
  exact hT.exists_isGreatest hne hbdd

/-- Counterexample for Theorem 3.7(i) when `t_end = +∞`: the discrete set `ℕ ⊆ [0, +∞)` is a
valid discrete/continuous event set that has no maximum. -/
theorem isDiscrContEventSet_nat_top :
    IsDiscrContEventSet 0 ⊤ (Set.range (fun n : ℕ ↦ (n : ℝ))) := by
  have h := isDiscrContEventSet_natShift 0
  simpa using h

theorem not_exists_isGreatest_nat_range :
    ¬ ∃ M : ℝ, IsGreatest (Set.range (fun n : ℕ ↦ (n : ℝ))) M := by
  rintro ⟨M, _, hM⟩
  obtain ⟨n, hn⟩ := exists_nat_gt M
  exact hn.not_ge (hM ⟨n, rfl⟩)

/-- Theorem 3.7(ii), right endpoint case: if `M = b` is the maximum of `T` and `t_end = b`,
then `τ(b) = b`. -/
theorem clockOfEvents_end_eq_coe_of_isGreatest {tst b : ℝ} {T : Set ℝ}
    (hT : IsDiscrContEventSet tst (b : EReal) T) (hM : IsGreatest T b)
    (htst_le : tst ≤ b) :
    clockOfEvents tst (b : EReal) T ⟨b, mem_timeInterval_iff.mpr ⟨htst_le, le_rfl⟩⟩ =
      (b : EReal) := by
  rcases clockOfEvents_attained_of_isClosed hT.isClosed
    ⟨b, mem_timeInterval_iff.mpr ⟨htst_le, le_rfl⟩⟩ ⟨b, hM.1, le_rfl⟩ with
    ⟨m, hmT, hbm, _, hclk⟩
  have hmb : m ≤ b := hM.2 hmT
  rw [hclk, le_antisymm hmb hbm]

/-- Theorem 3.7(ii), beyond-maximum case: if `M` is the maximum of `T` and `M < t.1`, then
`τ(t) = +∞`. -/
theorem clockOfEvents_eq_top_of_isGreatest_lt {tst : ℝ} {tend : EReal} {T : Set ℝ} {M : ℝ}
    (hM : IsGreatest T M) {t : TimePoint tst tend} (ht : M < t.1) :
    clockOfEvents tst tend T t = ⊤ :=
  clockOfEvents_eq_top_of_empty fun _ hs ↦ (hM.2 hs).trans_lt ht

/-- Theorem 3.7(ii), second phrasing: when `M` is the maximum of `T`, every `t` with `M < t.1`
satisfies `clockOfEvents tst tend T t = ⊤`. -/
theorem clockOfEvents_le_of_isGreatest_lt_tend {tst : ℝ} {tend : EReal} {T : Set ℝ} {M : ℝ}
    (hM : IsGreatest T M) :
    ∀ t : TimePoint tst tend, M < t.1 → clockOfEvents tst tend T t = ⊤ :=
  fun _ ht ↦ clockOfEvents_eq_top_of_isGreatest_lt hM ht

/-- Theorem 3.7(iii), first inequality: `t ≤ τ(t)` for every `clockOfEvents`. -/
theorem le_clockOfEvents {tst : ℝ} {tend : EReal} (T : Set ℝ) (t : TimePoint tst tend) :
    (t.1 : EReal) ≤ clockOfEvents tst tend T t := by
  rw [clockOfEvents_apply]
  apply le_sInf
  rintro y ⟨s, _, hts, rfl⟩
  exact EReal.coe_le_coe_iff.mpr hts

/-- Theorem 3.7(iii) for any `IsClockFunction`: `t ≤ τ(t)`. -/
theorem IsClockFunction.le_apply {tst : ℝ} {tend : EReal} {τ : TimePoint tst tend → EReal}
    (hτ : IsClockFunction tst tend τ) (t : TimePoint tst tend) :
    (t.1 : EReal) ≤ τ t := by
  rw [isClockFunction_iff] at hτ
  rcases hτ.2 with ⟨T, _, rfl⟩
  exact le_clockOfEvents T t

/-- Theorem 3.7(iii), equality case: for a closed set `T` (in particular any
`IsDiscrContEventSet`), `clockOfEvents tst tend T t = t` if and only if `t ∈ T`. -/
theorem clockOfEvents_eq_self_iff_of_isClosed {tst : ℝ} {tend : EReal} {T : Set ℝ}
    (hclosed : IsClosed T) (t : TimePoint tst tend) :
    clockOfEvents tst tend T t = (t.1 : EReal) ↔ t.1 ∈ T := by
  constructor
  · intro heq
    have hne : ({s ∈ T | t.1 ≤ s}).Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      have hlt : ∀ s ∈ T, s < t.1 := by
        intro s hs
        by_contra hle
        push Not at hle
        have : s ∈ ({s ∈ T | t.1 ≤ s} : Set ℝ) := ⟨hs, hle⟩
        rw [hemp] at this
        exact this
      rw [clockOfEvents_eq_top_of_empty hlt] at heq
      exact EReal.top_ne_coe _ heq
    rcases clockOfEvents_attained_of_isClosed hclosed t hne with ⟨m, hmT, htm, _, hclk⟩
    rw [heq, EReal.coe_eq_coe_iff] at hclk
    exact hclk ▸ hmT
  · intro htT
    apply le_antisymm _ (le_clockOfEvents T t)
    rw [clockOfEvents_apply]
    exact sInf_le ⟨t.1, htT, le_rfl, rfl⟩

theorem clockOfEvents_eq_self_iff {tst : ℝ} {tend : EReal} {T : Set ℝ}
    (hT : IsDiscrContEventSet tst tend T) (t : TimePoint tst tend) :
    clockOfEvents tst tend T t = (t.1 : EReal) ↔ t.1 ∈ T :=
  clockOfEvents_eq_self_iff_of_isClosed hT.isClosed t

/-- Theorem 3.7(iv), monotonicity: `clockOfEvents tst tend T` is monotone on
`TimePoint tst tend`. -/
theorem monotone_clockOfEvents (tst : ℝ) (tend : EReal) (T : Set ℝ) :
    Monotone (clockOfEvents tst tend T) := by
  intro t₁ t₂ ht
  rw [clockOfEvents_apply, clockOfEvents_apply]
  apply sInf_le_sInf
  rintro y ⟨s, hs, hts, rfl⟩
  exact ⟨s, hs, le_trans ht hts, rfl⟩

/-- Theorem 3.7(iv) for any `IsClockFunction`: `τ` is monotone and equals `sInf {τ s | t ≤ s}`. -/
theorem IsClockFunction.monotone {tst : ℝ} {tend : EReal} {τ : TimePoint tst tend → EReal}
    (hτ : IsClockFunction tst tend τ) : Monotone τ := by
  rw [isClockFunction_iff] at hτ
  rcases hτ.2 with ⟨T, _, rfl⟩
  exact monotone_clockOfEvents tst tend T

theorem IsClockFunction.eq_sInf_Ici {tst : ℝ} {tend : EReal} {τ : TimePoint tst tend → EReal}
    (hτ : IsClockFunction tst tend τ) (t : TimePoint tst tend) :
    τ t = sInf {y : EReal | ∃ s : TimePoint tst tend, t ≤ s ∧ y = τ s} := by
  apply le_antisymm
  · apply le_sInf
    rintro y ⟨s, hts, rfl⟩
    exact hτ.monotone hts
  · exact sInf_le ⟨t, le_rfl, rfl⟩

/-- Counterexample for Theorem 3.7(v) at `t = t₁ ∈ T`: on `[0, 2]` with `T = {0, 2}`,
`(0, 2) ∩ T = ∅` and `2 ∈ T`, yet `τ(0) = 0 ≠ 2`. -/
theorem clockOfEvents_pair_at_left_ne :
    clockOfEvents 0 (2 : EReal) ({0, 2} : Set ℝ)
      ⟨0, mem_timeInterval_iff.mpr ⟨le_rfl, EReal.coe_le_coe_iff.mpr (by norm_num)⟩⟩ =
      (0 : EReal) := by
  have hclosed : IsClosed ({0, 2} : Set ℝ) := isClosed_singleton.union isClosed_singleton
  exact (clockOfEvents_eq_self_iff_of_isClosed hclosed
    ⟨0, mem_timeInterval_iff.mpr ⟨le_rfl, EReal.coe_le_coe_iff.mpr (by norm_num)⟩⟩).mpr
    (Set.mem_insert 0 _)

/-- Theorem 3.7(v), sharp repair 1 (half-open `(t₁, t₂]`): if `t₂ ∈ T` and `(t₁, t₂) ∩ T = ∅`,
then `τ(t) = t₂` for every `t ∈ (t₁, t₂]`. -/
theorem clockOfEvents_eq_on_Ioc_of_disjoint_Ioo {tst : ℝ} {tend : EReal} {T : Set ℝ}
    {t₁ t₂ : ℝ} (ht₂ : t₂ ∈ T) (hdisj : Set.Ioo t₁ t₂ ∩ T = ∅)
    {t : TimePoint tst tend} (ht : t.1 ∈ Set.Ioc t₁ t₂) :
    clockOfEvents tst tend T t = (t₂ : EReal) := by
  rw [clockOfEvents_apply]
  apply le_antisymm
  · exact sInf_le ⟨t₂, ht₂, ht.2, rfl⟩
  · apply le_sInf
    rintro y ⟨s, hsT, hts, rfl⟩
    rw [EReal.coe_le_coe_iff]
    by_contra hlt
    push Not at hlt
    have hs_mem : s ∈ Set.Ioo t₁ t₂ ∩ T := ⟨⟨ht.1.trans_le hts, hlt⟩, hsT⟩
    rw [hdisj] at hs_mem
    exact hs_mem

/-- Theorem 3.7(v), left continuity at `t₂`: under the same hypotheses, `clockOfEvents tst tend T`
is left-continuous (`ContinuousWithinAt _ {t | t.1 ≤ t₂}`) at `t₂`. -/
theorem clockOfEvents_continuousWithinAt_left_of_disjoint_Ioo {tst : ℝ} {tend : EReal}
    {T : Set ℝ} {t₁ t₂ : ℝ} (ht₂ : t₂ ∈ T) (hlt : t₁ < t₂)
    (hdisj : Set.Ioo t₁ t₂ ∩ T = ∅) (ht₂_mem : t₂ ∈ timeInterval tst tend) :
    ContinuousWithinAt (clockOfEvents tst tend T)
      {t : TimePoint tst tend | t.1 ≤ t₂} ⟨t₂, ht₂_mem⟩ := by
  have hconst : ContinuousWithinAt (fun _ : TimePoint tst tend ↦ (t₂ : EReal))
      {t : TimePoint tst tend | t.1 ≤ t₂} ⟨t₂, ht₂_mem⟩ :=
    continuousWithinAt_const
  refine hconst.congr_of_eventuallyEq ?_ ?_
  · have h_open : IsOpen {t : TimePoint tst tend | t₁ < t.1} :=
      isOpen_Ioi.preimage continuous_subtype_val
    have h_nhds : {t : TimePoint tst tend | t₁ < t.1} ∈
        nhds (⟨t₂, ht₂_mem⟩ : TimePoint tst tend) :=
      h_open.mem_nhds hlt
    rw [Filter.EventuallyEq, eventually_nhdsWithin_iff]
    refine Filter.Eventually.mono h_nhds fun s hs_gt hs_le ↦ ?_
    exact clockOfEvents_eq_on_Ioc_of_disjoint_Ioo ht₂ hdisj ⟨hs_gt, hs_le⟩
  · exact clockOfEvents_eq_on_Ioc_of_disjoint_Ioo ht₂ hdisj (t := ⟨t₂, ht₂_mem⟩) ⟨hlt, le_rfl⟩

/-- Theorem 3.7(v), sharp repair 2 (closed interval `[t₁, t₂]` iff `t₁ ∉ T`): under the hypotheses
of Theorem 3.7(v) with `t₁ ∈ [t_st, t_end]` and `t₁ < t₂`, `τ(t) = t₂` on all of `[t₁, t₂]` if
and only if `t₁ ∉ T`. -/
theorem clockOfEvents_eq_on_Icc_iff_notMem {tst : ℝ} {tend : EReal} {T : Set ℝ}
    (hclosed : IsClosed T) {t₁ t₂ : ℝ} (ht₂ : t₂ ∈ T) (hlt : t₁ < t₂)
    (hdisj : Set.Ioo t₁ t₂ ∩ T = ∅) (ht₁_mem : t₁ ∈ timeInterval tst tend) :
    (∀ t : TimePoint tst tend, t.1 ∈ Set.Icc t₁ t₂ →
      clockOfEvents tst tend T t = (t₂ : EReal)) ↔ t₁ ∉ T := by
  constructor
  · intro hall ht₁T
    have h1 := hall ⟨t₁, ht₁_mem⟩ ⟨le_rfl, hlt.le⟩
    have h2 := (clockOfEvents_eq_self_iff_of_isClosed hclosed ⟨t₁, ht₁_mem⟩).mpr ht₁T
    rw [h2, EReal.coe_eq_coe_iff] at h1
    exact hlt.ne h1
  · intro ht₁_notMem t ht
    rcases lt_or_eq_of_le ht.1 with hlt_t | heq_t
    · exact clockOfEvents_eq_on_Ioc_of_disjoint_Ioo ht₂ hdisj ⟨hlt_t, ht.2⟩
    · have hne : ({s ∈ T | t.1 ≤ s}).Nonempty := ⟨t₂, ht₂, ht.2⟩
      rcases clockOfEvents_attained_of_isClosed hclosed t hne with
        ⟨m, hmT, htm, hm_min, hclk⟩
      have hm_le_t₂ : m ≤ t₂ := hm_min t₂ ht₂ ht.2
      have ht₁_lt_m : t₁ < m := lt_of_le_of_ne (heq_t ▸ htm) fun heq ↦ ht₁_notMem (heq ▸ hmT)
      have hm_eq_t₂ : m = t₂ := by
        by_contra hm_ne
        have hm_Ioo : m ∈ Set.Ioo t₁ t₂ ∩ T := ⟨⟨ht₁_lt_m, lt_of_le_of_ne hm_le_t₂ hm_ne⟩, hmT⟩
        rw [hdisj] at hm_Ioo
        exact hm_Ioo
      rw [hclk, hm_eq_t₂]

/-- Unconditional uniqueness core (Theorem 3.7(vi)–(vii)): for every `IsDiscrContEventSet T`,
`clockEventSet (clockOfEvents tst tend T) = T`, with no boundedness or nonemptiness
hypotheses. -/
theorem clockEventSet_clockOfEvents {tst : ℝ} {tend : EReal} {T : Set ℝ}
    (hT : IsDiscrContEventSet tst tend T) :
    clockEventSet (clockOfEvents tst tend T) = T := by
  ext s
  rw [mem_clockEventSet_iff]
  constructor
  · rintro ⟨t, ht⟩
    have hne : ({u ∈ T | t.1 ≤ u}).Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      have hlt : ∀ u ∈ T, u < t.1 := by
        intro u hu
        by_contra hle
        push Not at hle
        have : u ∈ ({u ∈ T | t.1 ≤ u} : Set ℝ) := ⟨hu, hle⟩
        rw [hemp] at this
        exact this
      rw [clockOfEvents_eq_top_of_empty hlt] at ht
      exact EReal.top_ne_coe _ ht
    rcases clockOfEvents_attained_of_isClosed hT.isClosed t hne with ⟨m, hmT, _, _, hclk⟩
    rw [ht, EReal.coe_eq_coe_iff] at hclk
    exact hclk ▸ hmT
  · intro hsT
    refine ⟨⟨s, hT.subset_timeInterval hsT⟩, ?_⟩
    exact (clockOfEvents_eq_self_iff hT ⟨s, hT.subset_timeInterval hsT⟩).mpr hsT

/-- Unconditional injectivity: `clockOfEvents` uniquely determines `T` among all
`IsDiscrContEventSet tst tend T`. -/
theorem clockOfEvents_injOn {tst : ℝ} {tend : EReal} :
    Set.InjOn (clockOfEvents tst tend) {T : Set ℝ | IsDiscrContEventSet tst tend T} := by
  intro T₁ hT₁ T₂ hT₂ heq
  calc
    T₁ = clockEventSet (clockOfEvents tst tend T₁) := (clockEventSet_clockOfEvents hT₁).symm
    _ = clockEventSet (clockOfEvents tst tend T₂) := by rw [heq]
    _ = T₂ := clockEventSet_clockOfEvents hT₂

/-- Theorem 3.7(vi): if `t_end = b` is finite and `b` is the maximum of `T`,
then `Set.range (clockOfEvents tst (b : EReal) T) = Real.toEReal '' T`. -/
theorem range_clockOfEvents_eq_image_of_isGreatest_coe {tst b : ℝ} {T : Set ℝ}
    (hT : IsDiscrContEventSet tst (b : EReal) T) (hM : IsGreatest T b) :
    Set.range (clockOfEvents tst (b : EReal) T) = Real.toEReal '' T := by
  ext y
  induction y using EReal.rec with
  | bot =>
    simp only [Set.mem_range, Set.mem_image, EReal.coe_ne_bot, and_false, exists_false, iff_false]
    rintro ⟨t, ht⟩
    have hle := le_clockOfEvents T t
    rw [ht] at hle
    exact EReal.coe_ne_bot t.1 (le_bot_iff.mp hle)
  | coe s =>
    constructor
    · rintro ⟨t, ht⟩
      have hs : s ∈ clockEventSet (clockOfEvents tst (b : EReal) T) :=
        mem_clockEventSet_iff.mpr ⟨t, ht⟩
      rw [clockEventSet_clockOfEvents hT] at hs
      exact ⟨s, hs, rfl⟩
    · rintro ⟨u, huT, heq⟩
      rw [EReal.coe_eq_coe_iff] at heq
      subst heq
      exact ⟨⟨u, hT.subset_timeInterval huT⟩,
        (clockOfEvents_eq_self_iff hT ⟨u, hT.subset_timeInterval huT⟩).mpr huT⟩
  | top =>
    simp only [Set.mem_range, Set.mem_image, EReal.coe_ne_top, and_false, exists_false, iff_false]
    rintro ⟨t, ht⟩
    have ht_le : t.1 ≤ b := EReal.coe_le_coe_iff.mp (mem_timeInterval_iff.mp t.2).2
    have hne : ({s ∈ T | t.1 ≤ s}).Nonempty := ⟨b, hM.1, ht_le⟩
    rcases clockOfEvents_attained_of_isClosed hT.isClosed t hne with ⟨m, _, _, _, hclk⟩
    rw [ht] at hclk
    exact EReal.top_ne_coe _ hclk

/-- Theorem 3.7(vii) (bounded `T` with `M < t_end`): if `IsGreatest T M` and `(M : EReal) < tend`,
then `Set.range (clockOfEvents tst tend T) = (Real.toEReal '' T) ∪ {⊤}`. -/
theorem range_clockOfEvents_eq_image_union_top {tst : ℝ} {tend : EReal} {T : Set ℝ} {M : ℝ}
    (hT : IsDiscrContEventSet tst tend T) (hM : IsGreatest T M) (hlt : (M : EReal) < tend) :
    Set.range (clockOfEvents tst tend T) = (Real.toEReal '' T) ∪ {⊤} := by
  ext y
  induction y using EReal.rec with
  | bot =>
    simp only [Set.mem_range, Set.mem_union, Set.mem_image, Set.mem_singleton_iff,
      EReal.coe_ne_bot, and_false, exists_false]
    constructor
    · rintro ⟨t, ht⟩
      have hle := le_clockOfEvents T t
      rw [ht] at hle
      exact (EReal.coe_ne_bot t.1 (le_bot_iff.mp hle)).elim
    · rintro (h | h)
      · exact h.elim
      · exact (bot_ne_top h).elim
  | coe s =>
    simp only [Set.mem_range, Set.mem_union, Set.mem_image, Set.mem_singleton_iff,
      EReal.coe_ne_top, or_false, EReal.coe_eq_coe_iff, exists_eq_right]
    constructor
    · rintro ⟨t, ht⟩
      have hs : s ∈ clockEventSet (clockOfEvents tst tend T) :=
        mem_clockEventSet_iff.mpr ⟨t, ht⟩
      rwa [clockEventSet_clockOfEvents hT] at hs
    · intro hsT
      exact ⟨⟨s, hT.subset_timeInterval hsT⟩,
        (clockOfEvents_eq_self_iff hT ⟨s, hT.subset_timeInterval hsT⟩).mpr hsT⟩
  | top =>
    simp only [Set.mem_range, Set.mem_union, Set.mem_image, Set.mem_singleton_iff,
      EReal.coe_ne_top, and_false, exists_false, or_true, iff_true]
    have hM_mem := hT.subset_timeInterval hM.1
    have ht_tst : tst ≤ M := (mem_timeInterval_iff.mp hM_mem).1
    obtain ⟨t, hMt, httend⟩ : ∃ t : ℝ, M < t ∧ (t : EReal) ≤ tend := by
      induction tend using EReal.rec with
      | bot => exact (not_lt_bot hlt).elim
      | coe b =>
        have hMb : M < b := EReal.coe_lt_coe_iff.mp hlt
        exact ⟨b, hMb, le_rfl⟩
      | top =>
        exact ⟨M + 1, lt_add_one M, le_top⟩
    have ht_mem : t ∈ timeInterval tst tend :=
      mem_timeInterval_iff.mpr ⟨ht_tst.trans hMt.le, httend⟩
    exact ⟨⟨t, ht_mem⟩, clockOfEvents_eq_top_of_isGreatest_lt hM hMt⟩

/-- Counterexample for Theorem 3.7(vii) when `t_end = +∞` and `T` is unbounded: for `T = ℕ`,
`Set.range (clockOfEvents 0 ⊤ T) = Real.toEReal '' T`, so `⊤` is NOT in the range. -/
theorem range_clockOfEvents_nat_top :
    Set.range (clockOfEvents 0 ⊤ (Set.range (fun n : ℕ ↦ (n : ℝ)))) =
      Real.toEReal '' (Set.range (fun n : ℕ ↦ (n : ℝ))) := by
  ext y
  induction y using EReal.rec with
  | bot =>
    simp only [Set.mem_range, Set.mem_image, EReal.coe_ne_bot, and_false, exists_false, iff_false]
    rintro ⟨t, ht⟩
    have hle := le_clockOfEvents (Set.range (fun n : ℕ ↦ (n : ℝ))) t
    rw [ht] at hle
    exact EReal.coe_ne_bot t.1 (le_bot_iff.mp hle)
  | coe s =>
    constructor
    · rintro ⟨t, ht⟩
      have hs : s ∈ clockEventSet (clockOfEvents 0 ⊤ (Set.range (fun n : ℕ ↦ (n : ℝ)))) :=
        mem_clockEventSet_iff.mpr ⟨t, ht⟩
      rw [clockEventSet_clockOfEvents isDiscrContEventSet_nat_top] at hs
      exact ⟨s, hs, rfl⟩
    · rintro ⟨u, huT, heq⟩
      rw [EReal.coe_eq_coe_iff] at heq
      subst heq
      exact ⟨⟨u, isDiscrContEventSet_nat_top.subset_timeInterval huT⟩,
        (clockOfEvents_eq_self_iff isDiscrContEventSet_nat_top
          ⟨u, isDiscrContEventSet_nat_top.subset_timeInterval huT⟩).mpr huT⟩
  | top =>
    simp only [Set.mem_range, Set.mem_image, EReal.coe_ne_top, and_false, exists_false, iff_false]
    rintro ⟨t, ht⟩
    obtain ⟨n, hn⟩ := exists_nat_ge t.1
    have hne : ({s ∈ Set.range (fun n : ℕ ↦ (n : ℝ)) | t.1 ≤ s}).Nonempty :=
      ⟨(n : ℝ), ⟨n, rfl⟩, hn⟩
    rcases clockOfEvents_attained_of_isClosed isDiscrContEventSet_nat_top.isClosed t hne with
      ⟨m, _, _, _, hclk⟩
    rw [ht] at hclk
    exact EReal.top_ne_coe _ hclk

end ClockTheorem

/-! ### Reusable clock constructors -/

section ClockConstructors

/-- The constant `⊤` map is a clock function (generated by `∅`). -/
theorem isClockFunction_const_top (tst : ℝ) (tend : EReal) :
    IsClockFunction tst tend (fun _ : TimePoint tst tend ↦ (⊤ : EReal)) := by
  have hclk := (isDiscrContEventSet_empty tst tend).isClockFunction
  have heq : clockOfEvents tst tend ∅ = fun _ : TimePoint tst tend ↦ (⊤ : EReal) := by
    ext t
    exact clockOfEvents_eq_top_of_empty fun _ hs ↦ False.elim hs
  rwa [heq] at hclk

/-- Any finite subset `T ⊆ [t_st, t_end]` generates a clock function. -/
theorem isClockFunction_of_finite {tst : ℝ} {tend : EReal} {T : Set ℝ}
    (hfin : T.Finite) (hsub : T ⊆ timeInterval tst tend) :
    IsClockFunction tst tend (clockOfEvents tst tend T) :=
  (isDiscrContEventSet_of_finite hfin hsub).isClockFunction

/-- The singleton clock generated by `{a} ⊆ [t_st, t_end]` is a clock function. -/
theorem isClockFunction_singleton {tst : ℝ} {tend : EReal} {a : ℝ}
    (ha : a ∈ timeInterval tst tend) :
    IsClockFunction tst tend (clockOfEvents tst tend {a}) :=
  (isDiscrContEventSet_singleton ha).isClockFunction

/-- The clock generated by `[a, b] ⊆ [t_st, t_end]` (`a < b`) is a clock function. -/
theorem isClockFunction_Icc {tst : ℝ} {tend : EReal} {a b : ℝ} (hab : a < b)
    (hsub : Set.Icc a b ⊆ timeInterval tst tend) :
    IsClockFunction tst tend (clockOfEvents tst tend (Set.Icc a b)) :=
  (isDiscrContEventSet_Icc hab hsub).isClockFunction

/-- When `t_end = b` (`tst < b`), the identity map `t ↦ t` on `[t_st, b]` is a clock function. -/
theorem isClockFunction_timeInterval_coe {tst b : ℝ} (hlt : tst < b) :
    IsClockFunction tst (b : EReal) (fun t : TimePoint tst (b : EReal) ↦ (t.1 : EReal)) := by
  have hT := isDiscrContEventSet_timeInterval_coe hlt
  have heq : clockOfEvents tst (b : EReal) (timeInterval tst (b : EReal)) =
      fun t : TimePoint tst (b : EReal) ↦ (t.1 : EReal) := by
    ext t
    exact (clockOfEvents_eq_self_iff hT t).mpr t.2
  rw [← heq]
  exact hT.isClockFunction

/-- When `t_end = +∞`, the shifted lattice `{t_st + n | n ∈ ℕ}` generates a clock function. -/
theorem isClockFunction_natShift (tst : ℝ) :
    IsClockFunction tst ⊤ (clockOfEvents tst ⊤ (Set.range (fun n : ℕ ↦ tst + (n : ℝ)))) :=
  (isDiscrContEventSet_natShift tst).isClockFunction

end ClockConstructors

/-! ### Arrival-time evaluation, bounds, and monotonicity -/

section ArrivalTimeAPI

/-- At a discrete instant `pts j` (`j ∈ N`), `arrivalTime (clockOfEvents tst tend T) t = pts j`. -/
theorem arrivalTime_clockOfEvents_of_pts {tst : ℝ} {tend : EReal} {N M : Set ℕ}
    {pts ivlL ivlR : ℕ → ℝ} {T : Set ℝ}
    (h : IsEventDecomposition tst tend N M pts ivlL ivlR T) {j : ℕ} (hj : j ∈ N)
    {t : TimePoint tst tend} (ht : clockOfEvents tst tend T t = (pts j : EReal)) :
    arrivalTime (clockOfEvents tst tend T) t = (pts j : EReal) := by
  have hT : IsDiscrContEventSet tst tend T :=
    isDiscrContEventSet_iff.mpr ⟨N, M, pts, ivlL, ivlR, h⟩
  rw [arrivalTime_of_coe ht, clockEventSet_clockOfEvents hT, h.connectedComponentIn_pts hj,
    csInf_singleton]

/-- On a continuous event interval `[ivlL k, ivlR k]` (`k ∈ M`),
`arrivalTime (clockOfEvents tst tend T) t = ivlL k`. -/
theorem arrivalTime_clockOfEvents_of_ivl {tst : ℝ} {tend : EReal} {N M : Set ℕ}
    {pts ivlL ivlR : ℕ → ℝ} {T : Set ℝ}
    (h : IsEventDecomposition tst tend N M pts ivlL ivlR T) {k : ℕ} (hk : k ∈ M)
    {t : TimePoint tst tend} {u : ℝ} (ht : clockOfEvents tst tend T t = (u : EReal))
    (hu : u ∈ Set.Icc (ivlL k) (ivlR k)) :
    arrivalTime (clockOfEvents tst tend T) t = (ivlL k : EReal) := by
  have hT : IsDiscrContEventSet tst tend T :=
    isDiscrContEventSet_iff.mpr ⟨N, M, pts, ivlL, ivlR, h⟩
  rw [arrivalTime_of_coe ht, clockEventSet_clockOfEvents hT, h.connectedComponentIn_ivl hk hu,
    csInf_Icc (h.ivl_lt k hk).le]

private theorem IsEventDecomposition.arrivalTime_cases {tst : ℝ} {tend : EReal} {N M : Set ℕ}
    {pts ivlL ivlR : ℕ → ℝ} {T : Set ℝ}
    (h : IsEventDecomposition tst tend N M pts ivlL ivlR T) (t : TimePoint tst tend) :
    (clockOfEvents tst tend T t = ⊤ ∧ arrivalTime (clockOfEvents tst tend T) t = ⊤) ∨
      (∃ (u : ℝ) (j : ℕ), j ∈ N ∧ u = pts j ∧ clockOfEvents tst tend T t = (u : EReal) ∧
        arrivalTime (clockOfEvents tst tend T) t = (pts j : EReal)) ∨
      (∃ (u : ℝ) (k : ℕ), k ∈ M ∧ u ∈ Set.Icc (ivlL k) (ivlR k) ∧
        clockOfEvents tst tend T t = (u : EReal) ∧
        arrivalTime (clockOfEvents tst tend T) t = (ivlL k : EReal)) := by
  have hT : IsDiscrContEventSet tst tend T :=
    isDiscrContEventSet_iff.mpr ⟨N, M, pts, ivlL, ivlR, h⟩
  have hy : clockOfEvents tst tend T t = ⊥ ∨ clockOfEvents tst tend T t = ⊤ ∨
      ∃ u : ℝ, clockOfEvents tst tend T t = (u : EReal) := by
    induction clockOfEvents tst tend T t using EReal.rec with
    | bot => exact Or.inl rfl
    | top => exact Or.inr (Or.inl rfl)
    | coe u => exact Or.inr (Or.inr ⟨u, rfl⟩)
  rcases hy with hbot | htop | ⟨u, hval⟩
  · exfalso
    have hle := le_clockOfEvents T t
    rw [hbot] at hle
    exact EReal.coe_ne_bot t.1 (le_bot_iff.mp hle)
  · left
    exact ⟨htop, arrivalTime_of_eq_top htop⟩
  · right
    have hu_T : u ∈ T := by
      have : u ∈ clockEventSet (clockOfEvents tst tend T) := mem_clockEventSet_iff.mpr ⟨t, hval⟩
      rwa [clockEventSet_clockOfEvents hT] at this
    rw [h.eq_union] at hu_T
    rcases hu_T with hu_pts | hu_ivl
    · left
      rcases Set.mem_iUnion₂.mp hu_pts with ⟨j, hj, hj_eq⟩
      rw [Set.mem_singleton_iff] at hj_eq
      refine ⟨u, j, hj, hj_eq, hval, ?_⟩
      exact arrivalTime_clockOfEvents_of_pts h hj (hj_eq ▸ hval)
    · right
      rcases Set.mem_iUnion₂.mp hu_ivl with ⟨k, hk, hu_icc⟩
      exact ⟨u, k, hk, hu_icc, hval, arrivalTime_clockOfEvents_of_ivl h hk hval hu_icc⟩

/-- For every clock function `τo`, `arrivalTime τo t ≤ τo t`. -/
theorem arrivalTime_le_self {tst : ℝ} {tend : EReal} {τo : TimePoint tst tend → EReal}
    (hτ : IsClockFunction tst tend τo) (t : TimePoint tst tend) :
    arrivalTime τo t ≤ τo t := by
  rw [isClockFunction_iff] at hτ
  rcases hτ.2 with ⟨T, hT, rfl⟩
  rw [isDiscrContEventSet_iff] at hT
  rcases hT with ⟨N, M, pts, ivlL, ivlR, h⟩
  rcases h.arrivalTime_cases t with htop | ⟨u, j, _, hu_eq, hclk, harr⟩ |
      ⟨u, k, _, hu_icc, hclk, harr⟩
  · rw [htop.1, htop.2]
  · rw [harr, hclk, hu_eq]
  · rw [harr, hclk, EReal.coe_le_coe_iff]
    exact hu_icc.1

/-- For every clock function `τo`, `arrivalTime τo t` lies in `[t_st, t_end] ∪ {+∞}`. -/
theorem arrivalTime_mem_clockCodomain {tst : ℝ} {tend : EReal} {τo : TimePoint tst tend → EReal}
    (hτ : IsClockFunction tst tend τo) (t : TimePoint tst tend) :
    arrivalTime τo t ∈ clockCodomain tst tend := by
  rw [isClockFunction_iff] at hτ
  rcases hτ.2 with ⟨T, hT, rfl⟩
  rw [isDiscrContEventSet_iff] at hT
  rcases hT with ⟨N, M, pts, ivlL, ivlR, h⟩
  rcases h.arrivalTime_cases t with htop | ⟨_, j, hj, _, _, harr⟩ |
      ⟨_, k, hk, _, _, harr⟩
  · rw [htop.2]
    exact top_mem_clockCodomain tst tend
  · rw [harr]
    exact coe_mem_clockCodomain_of_mem_timeInterval (h.subset_timeInterval (h.pts_subset hj))
  · rw [harr]
    have hivlL_mem : ivlL k ∈ T := h.ivl_subset hk ⟨le_rfl, (h.ivl_lt k hk).le⟩
    exact coe_mem_clockCodomain_of_mem_timeInterval (h.subset_timeInterval hivlL_mem)

theorem arrivalTime_ne_bot {tst : ℝ} {tend : EReal} {τo : TimePoint tst tend → EReal}
    (hτ : IsClockFunction tst tend τo) (t : TimePoint tst tend) :
    arrivalTime τo t ≠ ⊥ := by
  have hmem := (mem_clockCodomain_iff.mp (arrivalTime_mem_clockCodomain hτ t)).1
  intro hbot
  rw [hbot] at hmem
  exact EReal.coe_ne_bot tst (le_bot_iff.mp hmem)

theorem mem_clockEventSet_of_arrivalTime_eq_coe {tst : ℝ} {tend : EReal}
    {τo : TimePoint tst tend → EReal} (hτ : IsClockFunction tst tend τo)
    {t : TimePoint tst tend} {a : ℝ} (ha : arrivalTime τo t = (a : EReal)) :
    a ∈ clockEventSet τo ∧ a ∈ timeInterval tst tend := by
  rw [isClockFunction_iff] at hτ
  rcases hτ.2 with ⟨T, hT, rfl⟩
  have hT_dc := hT
  rw [isDiscrContEventSet_iff] at hT
  rcases hT with ⟨N, M, pts, ivlL, ivlR, h⟩
  rcases h.arrivalTime_cases t with htop | ⟨_, j, hj, _, _, harr⟩ |
      ⟨_, k, hk, _, _, harr⟩
  · rw [htop.2] at ha
    exact (EReal.top_ne_coe _ ha).elim
  · rw [harr, EReal.coe_eq_coe_iff] at ha
    rw [← ha, clockEventSet_clockOfEvents hT_dc]
    exact ⟨h.pts_subset hj, h.subset_timeInterval (h.pts_subset hj)⟩
  · rw [harr, EReal.coe_eq_coe_iff] at ha
    have hivlL_mem : ivlL k ∈ T := h.ivl_subset hk ⟨le_rfl, (h.ivl_lt k hk).le⟩
    rw [← ha, clockEventSet_clockOfEvents hT_dc]
    exact ⟨hivlL_mem, h.subset_timeInterval hivlL_mem⟩

/-- Monotonicity of `arrivalTime`: for any clock function `τo`, `arrivalTime τo` is monotone
non-decreasing. -/
theorem arrivalTime_monotone {tst : ℝ} {tend : EReal} {τo : TimePoint tst tend → EReal}
    (hτ : IsClockFunction tst tend τo) : Monotone (arrivalTime τo) := by
  intro t₁ t₂ ht
  rw [isClockFunction_iff] at hτ
  rcases hτ.2 with ⟨T, hT, rfl⟩
  rw [isDiscrContEventSet_iff] at hT
  rcases hT with ⟨N, M, pts, ivlL, ivlR, h⟩
  have hmono : clockOfEvents tst tend T t₁ ≤ clockOfEvents tst tend T t₂ :=
    monotone_clockOfEvents tst tend T ht
  rcases h.arrivalTime_cases t₂ with htop₂ | ⟨u₂, j₂, hj₂, rfl, hclk₂, harr₂⟩ |
      ⟨u₂, k₂, hk₂, hu₂, hclk₂, harr₂⟩
  · rw [htop₂.2]
    exact le_top
  · rcases h.arrivalTime_cases t₁ with htop₁ | ⟨u₁, j₁, hj₁, rfl, hclk₁, harr₁⟩ |
        ⟨u₁, k₁, hk₁, hu₁, hclk₁, harr₁⟩
    · rw [htop₁.1, hclk₂] at hmono
      exact (EReal.coe_ne_top _ (top_le_iff.mp hmono)).elim
    · rw [harr₁, harr₂]
      rw [hclk₁, hclk₂] at hmono
      exact hmono
    · rw [harr₁, harr₂, EReal.coe_le_coe_iff]
      rw [hclk₁, hclk₂, EReal.coe_le_coe_iff] at hmono
      exact hu₁.1.trans hmono
  · rcases h.arrivalTime_cases t₁ with htop₁ | ⟨u₁, j₁, hj₁, rfl, hclk₁, harr₁⟩ |
        ⟨u₁, k₁, hk₁, hu₁, hclk₁, harr₁⟩
    · rw [htop₁.1, hclk₂] at hmono
      exact (EReal.coe_ne_top _ (top_le_iff.mp hmono)).elim
    · rw [harr₁, harr₂, EReal.coe_le_coe_iff]
      rw [hclk₁, hclk₂, EReal.coe_le_coe_iff] at hmono
      have hnot := h.pts_notMem_ivl j₁ hj₁ k₂ hk₂
      by_contra hgt
      push Not at hgt
      exact hnot ⟨hgt.le, hmono.trans hu₂.2⟩
    · rw [harr₁, harr₂, EReal.coe_le_coe_iff]
      rw [hclk₁, hclk₂, EReal.coe_le_coe_iff] at hmono
      by_cases hk_eq : k₁ = k₂
      · subst hk_eq; exact le_rfl
      · by_contra hgt
        push Not at hgt
        have hdisj := Set.disjoint_left.mp (h.ivl_disjoint hk₁ hk₂ hk_eq)
        exact hdisj hu₁ ⟨hgt.le.trans hu₁.1, hmono.trans hu₂.2⟩

/-- For any clock function `τo`, the range of `arrivalTime τo` is at most countable. -/
theorem arrivalTime_countable_range {tst : ℝ} {tend : EReal} {τo : TimePoint tst tend → EReal}
    (hτ : IsClockFunction tst tend τo) : (Set.range (arrivalTime τo)).Countable := by
  rw [isClockFunction_iff] at hτ
  rcases hτ.2 with ⟨T, hT, rfl⟩
  rw [isDiscrContEventSet_iff] at hT
  rcases hT with ⟨N, M, pts, ivlL, ivlR, h⟩
  let S : Set EReal := {⊤} ∪ Real.toEReal '' (pts '' N ∪ ivlL '' M)
  have hS_cnt : S.Countable :=
    (Set.countable_singleton (⊤ : EReal)).union
      (((N.to_countable.image pts).union (M.to_countable.image ivlL)).image Real.toEReal)
  refine hS_cnt.mono ?_
  rintro y ⟨t, rfl⟩
  rcases h.arrivalTime_cases t with htop | ⟨_, j, hj, _, _, harr⟩ | ⟨_, k, hk, _, _, harr⟩
  · left; exact htop.2
  · right; refine ⟨pts j, Or.inl ⟨j, hj, rfl⟩, harr.symm⟩
  · right; refine ⟨ivlL k, Or.inr ⟨k, hk, rfl⟩, harr.symm⟩

/-- Every level set `(arrivalTime τo)⁻¹' {v}` of an arrival-time map is order-connected (an
interval in `[t_st, t_end]`). -/
theorem ordConnected_preimage_arrivalTime {tst : ℝ} {tend : EReal} {τo : TimePoint tst tend → EReal}
    (hτ : IsClockFunction tst tend τo) (v : EReal) :
    (arrivalTime τo ⁻¹' {v}).OrdConnected := by
  rw [Set.ordConnected_iff]
  intro t₁ ht₁ t₂ ht₂ ht₁₂ t ht
  rw [Set.mem_preimage, Set.mem_singleton_iff] at ht₁ ht₂ ⊢
  have hmono := arrivalTime_monotone hτ
  exact le_antisymm ((hmono ht.2).trans ht₂.le) (ht₁.ge.trans (hmono ht.1))

/-- When an event set has only discrete points (`M = ∅`), `arrivalTime` coincides with the clock
function itself. -/
theorem arrivalTime_eq_clockOfEvents_of_discrete {tst : ℝ} {tend : EReal} {N : Set ℕ}
    {pts ivlL ivlR : ℕ → ℝ} {T : Set ℝ}
    (h : IsEventDecomposition tst tend N ∅ pts ivlL ivlR T) :
    arrivalTime (clockOfEvents tst tend T) = clockOfEvents tst tend T := by
  ext t
  rcases h.arrivalTime_cases t with htop | ⟨_, _, _, hu_eq, hclk, harr⟩ | ⟨_, _, hk, _⟩
  · rw [htop.1, htop.2]
  · rw [harr, hclk, hu_eq]
  · exact False.elim hk

end ArrivalTimeAPI

end Papers.arxiv_2407_02175
