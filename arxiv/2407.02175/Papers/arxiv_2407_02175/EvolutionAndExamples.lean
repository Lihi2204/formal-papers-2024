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

public import Papers.arxiv_2407_02175.ClockFunctions
public import Papers.arxiv_2407_02175.EvolutionDefs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# First-Arrival Clocks, Evolution Equations, Examples, and Stochastic Clocks

This module formalizes Subsections 2.1(e), 2.8(f), 3.5, Example 3.11, and Subsection 3.5.1 of
Paolo Giordano's *Interaction spaces: towards a universal mathematical theory of complex systems*
(`arXiv:2407.02175v1`):

1. Properties of $t^1(t)$, counterexamples refuting `IS.tex:1388-1393` (`t^1` is neither always
   a clock function nor monotone), and sharp repairs under instantaneous arrival or finite
   started-arrival sets.
2. Component evolution equations for activations, goods, and proper states (Remark 2.1(e)) and
   non-patient constancy under step invariance (Subsection 2.8(f)).
3. Full `InteractionSpace` witnesses for Example 3.11(1)–(5): deterministic stone throwing,
   random initial conditions on $(\Omega_0, \mu_0)$, stochastic pedestrian motion on `Bool` with
   Bochner expectation $v_0 \gamma_i$, continuous persistence, and feedback interactions.
4. Interaction neighborhood state $\mathrm{n}_i x$ and stochastic clock sample extraction
   (Subsection 3.5.1).

## Source correspondence

- `IS.tex`, Rem. `\label{rem:EE}` item (e) (lines 778-786) and Sec. 2.8(f) (lines 947-952)
- `IS.tex`, Def. `\label{def:EE}` (lines 1379-1431) and Ex. `\label{exa:stateChangeFcn}` (1443-1498)
- `IS.tex`, Subsec. `\label{subsec:Stochastic-generationClocks}` (lines 1501-1548)

## Formalization Notes

1. `IS.tex:1388-1393` claims $t^1(t) = \inf \{t_i^{\mathrm{a}}(t) \mid i \in I,\,
   t_i^{\mathrm{s}}(t) = t\}$ is a clock function; `not_isClockFunction_firstArrival_delayed`
   and `not_monotone_firstArrival` refute this.
2. `IS.tex:1474` writes $t - t_{\mathrm{st}, i}$ for $s - t_{\mathrm{st}}$ in $f_p(s, \omega;
   t_i^{\mathrm{s}}, \gamma_i)$.
-/

public section

namespace Papers.arxiv_2407_02175

universe u v uS uR uΩ

/-! ### First-arrival time properties, counterexamples, and sharp repairs -/

section FirstArrival

/-- Unconditional lower bound `t ≤ t^1(t)` following from condition `(SA)`. -/
theorem le_firstArrival {EI : EntityInteractionSystem.{u, v}}
    {S : StateSystem.{u, v, uS, uR} EI} (D : ∀ i : EI.Ix, InteractionRunData S i) (t : EI.Time) :
    (t.1 : EReal) ≤ firstArrival D t := by
  rw [firstArrival_def]
  apply le_sInf
  rintro y ⟨i, hstart, rfl⟩
  have hle := (D i).start_le_arrival t hstart
  rwa [hstart, ← InteractionRunData.arrivalClock_apply] at hle

/-- Whenever interaction `i` starts at `t`, `t^1(t) ≤ t_i^a(t)`. -/
theorem firstArrival_le_arrivalClock_of_start {EI : EntityInteractionSystem.{u, v}}
    {S : StateSystem.{u, v, uS, uR} EI} (D : ∀ i : EI.Ix, InteractionRunData S i)
    {t : EI.Time} {i : EI.Ix} (hstart : (D i).startClock t = (t.1 : EReal)) :
    firstArrival D t ≤ (D i).arrivalClock t := by
  rw [firstArrival_def]
  exact sInf_le ⟨i, hstart, rfl⟩

/-- When no interaction starts at `t`, `t^1(t) = +∞`. -/
theorem firstArrival_eq_top_of_forall_ne {EI : EntityInteractionSystem.{u, v}}
    {S : StateSystem.{u, v, uS, uR} EI} (D : ∀ i : EI.Ix, InteractionRunData S i)
    {t : EI.Time} (hne : ∀ i : EI.Ix, (D i).startClock t ≠ (t.1 : EReal)) :
    firstArrival D t = ⊤ := by
  rw [firstArrival_def]
  have hemp : {y : EReal |
      ∃ i : EI.Ix, (D i).startClock t = (t.1 : EReal) ∧ y = (D i).arrivalClock t} = ∅ := by
    ext y
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨i, hi, _⟩
    exact hne i hi
  rw [hemp, sInf_empty]

/-- Every value `t^1(t)` lies in `[t_st, t_end] ∪ {+∞}`. -/
theorem firstArrival_mem_clockCodomain {EI : EntityInteractionSystem.{u, v}}
    {S : StateSystem.{u, v, uS, uR} EI} (D : ∀ i : EI.Ix, InteractionRunData S i) (t : EI.Time) :
    firstArrival D t ∈ clockCodomain EI.tst EI.tend := by
  rw [mem_clockCodomain_iff]
  refine ⟨(EReal.coe_le_coe_iff.mpr (mem_timeInterval_iff.mp t.2).1).trans (le_firstArrival D t),
    ?_⟩
  by_cases htop : firstArrival D t = ⊤
  · exact Or.inr htop
  · left
    by_contra hgt
    push Not at hgt
    have hall : ∀ i : EI.Ix, (D i).startClock t = (t.1 : EReal) →
        (D i).arrivalClock t = ⊤ := by
      intro i hstart
      have hcod := arrivalTime_mem_clockCodomain (D i).isClock_ongoing t
      rw [← InteractionRunData.arrivalClock_apply] at hcod
      rcases (mem_clockCodomain_iff.mp hcod).2 with hle_end | htop_i
      · exact (hgt.not_ge ((firstArrival_le_arrivalClock_of_start D hstart).trans hle_end)).elim
      · exact htop_i
    refine htop (top_unique ?_)
    rw [firstArrival_def]
    exact le_sInf (by rintro y ⟨i, hstart, rfl⟩; rw [hall i hstart])

private theorem connectedComponentIn_of_finite {T : Set ℝ} (hfin : T.Finite) {x : ℝ}
    (hx : x ∈ T) : connectedComponentIn T x = {x} := by
  apply Set.Subset.antisymm
  · intro y hy
    by_contra hne
    have hsub : Set.uIcc x y ⊆ T :=
      (isPreconnected_connectedComponentIn.ordConnected.uIcc_subset
        (mem_connectedComponentIn hx) hy).trans (connectedComponentIn_subset T x)
    exact (hfin.subset hsub).not_infinite (Set.Icc_infinite (min_lt_max.mpr (Ne.symm hne)))
  · exact Set.singleton_subset_iff.mpr (mem_connectedComponentIn hx)

/-- On any finite event set `T ⊆ [t_st, t_end]`, `arrivalTime` coincides with `clockOfEvents`. -/
theorem arrivalTime_clockOfEvents_of_finite {tst : ℝ} {tend : EReal} {T : Set ℝ}
    (hfin : T.Finite) (hsub : T ⊆ timeInterval tst tend) (t : TimePoint tst tend) :
    arrivalTime (clockOfEvents tst tend T) t = clockOfEvents tst tend T t := by
  have hT := isDiscrContEventSet_of_finite hfin hsub
  induction h : clockOfEvents tst tend T t using EReal.rec with
  | bot =>
    have hle := le_clockOfEvents T t
    rw [h] at hle
    exact (EReal.coe_ne_bot t.1 (le_bot_iff.mp hle)).elim
  | top => exact arrivalTime_of_eq_top h
  | coe u =>
    have hu : u ∈ T := by
      have : u ∈ clockEventSet (clockOfEvents tst tend T) := mem_clockEventSet_iff.mpr ⟨t, h⟩
      rwa [clockEventSet_clockOfEvents hT] at this
    rw [arrivalTime_of_coe h, clockEventSet_clockOfEvents hT,
      connectedComponentIn_of_finite hfin hu, csInf_singleton]

/-- For `[a, b] ⊆ [t_st, t_end]` (`a < b`), `arrivalTime` equals `a` at every `t ≤ b`. -/
theorem arrivalTime_clockOfEvents_Icc_eq_left {tst : ℝ} {tend : EReal} {a b : ℝ} (hab : a < b)
    (hsub : Set.Icc a b ⊆ timeInterval tst tend) {t : TimePoint tst tend} (htb : t.1 ≤ b) :
    arrivalTime (clockOfEvents tst tend (Set.Icc a b)) t = (a : EReal) := by
  have hT := isDiscrContEventSet_Icc hab hsub
  rcases clockOfEvents_attained_of_isClosed isClosed_Icc t ⟨b, ⟨hab.le, le_rfl⟩, htb⟩ with
    ⟨u, hu, _, _, hclk⟩
  have hconn : connectedComponentIn (Set.Icc a b) u = Set.Icc a b :=
    Set.Subset.antisymm (connectedComponentIn_subset _ _)
      (isPreconnected_Icc.subset_connectedComponentIn hu Set.Subset.rfl)
  rw [arrivalTime_of_coe hclk, clockEventSet_clockOfEvents hT, hconn, csInf_Icc hab.le]

private theorem arrivalTime_singleton_of_eq {tst : ℝ} {tend : EReal} {a : ℝ}
    (ha : a ∈ timeInterval tst tend) {t : TimePoint tst tend} (ht : t.1 = a) :
    arrivalTime (clockOfEvents tst tend {a}) t = (a : EReal) := by
  rw [arrivalTime_clockOfEvents_of_finite (Set.finite_singleton a)
    (Set.singleton_subset_iff.mpr ha) t,
    (clockOfEvents_eq_self_iff (isDiscrContEventSet_singleton ha) t).mpr ht, ht]

private noncomputable def mkConstActiveRunData {EI : EntityInteractionSystem.{0, 0}}
    {S : StateSystem.{0, 0, 0, 0} EI} (Ts To : Set ℝ)
    (hTs : IsDiscrContEventSet EI.tst EI.tend Ts)
    (hTo : IsDiscrContEventSet EI.tst EI.tend To)
    (hSA : ∀ t : EI.Time, t.1 ∈ Ts →
      (t.1 : EReal) ≤ arrivalTime (clockOfEvents EI.tst EI.tend To) t)
    (hact : ∀ (i : EI.Ix) (e : EI.Entity) (t : EI.Time), S.activation i e t = 1)
    (hagent : ∀ i : EI.Ix, ∃ a, a ∈ i.1.agents) (hne : Nonempty EI.Ix) :
    ∀ i : EI.Ix, InteractionRunData S i :=
  fun i ↦
    { startClock := clockOfEvents EI.tst EI.tend Ts
      ongoingClock := clockOfEvents EI.tst EI.tend To
      neighborhood := fun _ ↦ Set.univ
      isClock_start := hTs.isClockFunction
      isClock_ongoing := hTo.isClockFunction
      start_le_arrival := fun t hstart ↦ by
        rw [hstart]
        exact hSA t ((clockOfEvents_eq_self_iff hTs t).mp hstart)
      cause_effect := fun _ _ _ _ ↦ by
        rcases hagent i with ⟨a, ha⟩
        refine ⟨⟨a, ha, ?_⟩, ?_, ?_, ?_⟩ <;> · rw [hact]; exact one_ne_zero
      active_subset_neighborhood := fun _ _ _ ↦ Set.mem_univ _
      neighborhood_subset_active := fun _ _ _ ↦ by
        rw [StateSystem.mem_activeEntities_iff]
        rcases hne with ⟨i₀⟩
        exact ⟨i₀, by rw [hact]; exact one_ne_zero⟩ }

private theorem firstArrival_of_unique_ix {EI : EntityInteractionSystem.{u, v}}
    {S : StateSystem.{u, v, uS, uR} EI} (D : ∀ i : EI.Ix, InteractionRunData S i)
    (i₀ : EI.Ix) (huniq : ∀ i : EI.Ix, i = i₀) (t : EI.Time) :
    firstArrival D t =
      if (D i₀).startClock t = (t.1 : EReal) then (D i₀).arrivalClock t else ⊤ := by
  split_ifs with hs
  · refine le_antisymm ((firstArrival_le_arrivalClock_of_start D hs).trans le_rfl) ?_
    rw [firstArrival_def]
    exact le_sInf (by rintro y ⟨i, _, rfl⟩; rw [huniq i])
  · exact firstArrival_eq_top_of_forall_ne D (fun i h ↦ hs (huniq i ▸ h))

/-- Single-interaction system on `[0, 2]` used for the `firstArrival` counterexamples. -/
noncomputable abbrev delayedCounterexampleEI : EntityInteractionSystem.{0, 0} where
  Entity := Bool
  tst := 0
  tend := (2 : EReal)
  tst_lt_tend := EReal.coe_lt_coe_iff.mpr (by norm_num)
  InteractionType := Unit
  interactions := {⟨[false], true, (), true⟩}

/-- State system for `delayedCounterexampleEI` with all entities active. -/
noncomputable abbrev delayedCounterexampleState :
    StateSystem.{0, 0, 0, 0} delayedCounterexampleEI where
  ProperState := fun _ ↦ Unit
  Resource := fun _ ↦ Unit
  state := fun _ _ ↦ ⟨fun _ ↦ 1, fun _ ↦ (), ()⟩

private noncomputable def mkTwoEntityRunData (Ts To : Set ℝ)
    (hTs : IsDiscrContEventSet 0 (2 : EReal) Ts) (hTo : IsDiscrContEventSet 0 (2 : EReal) To)
    (hSA : ∀ t : TimePoint 0 (2 : EReal), t.1 ∈ Ts →
      (t.1 : EReal) ≤ arrivalTime (clockOfEvents 0 (2 : EReal) To) t) :
    ∀ i : delayedCounterexampleEI.Ix, InteractionRunData delayedCounterexampleState i :=
  mkConstActiveRunData Ts To hTs hTo hSA
    (fun _ _ _ ↦ by rw [StateSystem.activation_def])
    (fun i ↦ by rw [Set.mem_singleton_iff.mp i.2]; exact ⟨false, by simp⟩)
    ⟨⟨⟨[false], true, (), true⟩, Set.mem_singleton _⟩⟩

private theorem mem_ti02 {x : ℝ} (h0 : 0 ≤ x) (h2 : x ≤ 2) : x ∈ timeInterval 0 (2 : EReal) :=
  mem_timeInterval_iff.mpr ⟨h0, EReal.coe_le_coe_iff.mpr h2⟩

private theorem Icc_one_two_sub_ti02 : Set.Icc (1 : ℝ) 2 ⊆ timeInterval 0 (2 : EReal) :=
  fun _ hx ↦ mem_ti02 (by linarith [hx.1]) hx.2

/-- Counterexample 1 (`IS.tex:1300-1312` data): `T^s = {0}` and `T^o = [1, 2]` on `[0, 2]`. -/
noncomputable def delayedCounterexampleData :
    ∀ i : delayedCounterexampleEI.Ix, InteractionRunData delayedCounterexampleState i :=
  mkTwoEntityRunData {0} (Set.Icc 1 2)
    (isDiscrContEventSet_singleton (mem_ti02 le_rfl (by norm_num)))
    (isDiscrContEventSet_Icc (by norm_num) Icc_one_two_sub_ti02)
    (fun t ht ↦ by
      rw [arrivalTime_clockOfEvents_Icc_eq_left (by norm_num) Icc_one_two_sub_ti02
        (by linarith [Set.mem_singleton_iff.mp ht]), Set.mem_singleton_iff.mp ht]
      exact EReal.coe_le_coe_iff.mpr (by norm_num))

theorem firstArrival_delayedCounterexample_zero :
    firstArrival delayedCounterexampleData
      ⟨0, mem_timeInterval_iff.mpr ⟨le_rfl, EReal.coe_le_coe_iff.mpr (by norm_num)⟩⟩ =
      (1 : EReal) := by
  let i₀ : delayedCounterexampleEI.Ix := ⟨⟨[false], true, (), true⟩, Set.mem_singleton _⟩
  let t₀ : delayedCounterexampleEI.Time := ⟨0, mem_ti02 le_rfl (by norm_num)⟩
  change firstArrival delayedCounterexampleData t₀ = (1 : EReal)
  rw [firstArrival_of_unique_ix _ i₀ (fun i ↦ Subtype.ext (Set.mem_singleton_iff.mp i.2))]
  have hTs := isDiscrContEventSet_singleton (mem_ti02 le_rfl (by norm_num))
  have hs : (delayedCounterexampleData i₀).startClock t₀ = (t₀.1 : EReal) :=
    (clockOfEvents_eq_self_iff hTs t₀).mpr rfl
  rw [ite_eq_left_iff.mpr (fun h ↦ (h hs).elim), InteractionRunData.arrivalClock_apply]
  exact arrivalTime_clockOfEvents_Icc_eq_left (by norm_num) Icc_one_two_sub_ti02 (by norm_num)

theorem firstArrival_delayedCounterexample_one :
    firstArrival delayedCounterexampleData
      ⟨1, mem_timeInterval_iff.mpr ⟨by norm_num, EReal.coe_le_coe_iff.mpr (by norm_num)⟩⟩ = ⊤ := by
  let i₀ : delayedCounterexampleEI.Ix := ⟨⟨[false], true, (), true⟩, Set.mem_singleton _⟩
  rw [firstArrival_of_unique_ix _ i₀ (fun i ↦ Subtype.ext (Set.mem_singleton_iff.mp i.2))]
  have hTs := isDiscrContEventSet_singleton (mem_ti02 le_rfl (by norm_num))
  have hne : (delayedCounterexampleData i₀).startClock
      ⟨1, mem_ti02 (by norm_num) (by norm_num)⟩ ≠ (1 : EReal) := by
    intro h
    exact one_ne_zero (Set.mem_singleton_iff.mp ((clockOfEvents_eq_self_iff hTs _).mp h))
  exact ite_eq_right_iff.mpr (fun h ↦ (hne h).elim)

/-- Refutation of `IS.tex:1388-1393`: `firstArrival delayedCounterexampleData` is NOT a clock
function because `t^1(0) = 1` whereas `t^1(1) = +∞ ≠ 1`. -/
theorem not_isClockFunction_firstArrival_delayed :
    ¬ IsClockFunction 0 (2 : EReal) (firstArrival delayedCounterexampleData) := by
  intro hclk
  rcases (isClockFunction_iff.mp hclk).2 with ⟨T, hT, heq⟩
  have h1 : (1 : ℝ) ∈ clockEventSet (firstArrival delayedCounterexampleData) :=
    mem_clockEventSet_iff.mpr
      ⟨⟨0, mem_ti02 le_rfl (by norm_num)⟩, firstArrival_delayedCounterexample_zero⟩
  rw [heq, clockEventSet_clockOfEvents hT] at h1
  have hval := (clockOfEvents_eq_self_iff hT ⟨1, mem_ti02 (by norm_num) (by norm_num)⟩).mpr h1
  rw [← heq, firstArrival_delayedCounterexample_one] at hval
  exact EReal.top_ne_coe 1 hval

/-- Counterexample 2: `T^s = {0, 1}` and `T^o = {1/2, 1}` on `[0, 2]`. -/
noncomputable def nonMonotoneFirstArrivalData :
    ∀ i : delayedCounterexampleEI.Ix, InteractionRunData delayedCounterexampleState i :=
  mkTwoEntityRunData {0, 1} {1 / 2, 1}
    (isDiscrContEventSet_pair (mem_ti02 le_rfl (by norm_num))
      (mem_ti02 (by norm_num) (by norm_num)))
    (isDiscrContEventSet_pair (mem_ti02 (by norm_num) (by norm_num))
      (mem_ti02 (by norm_num) (by norm_num)))
    (fun t ht ↦ by
      have hfin : ({1 / 2, 1} : Set ℝ).Finite := (Set.finite_singleton 1).insert (1 / 2)
      have hsub : ({1 / 2, 1} : Set ℝ) ⊆ timeInterval 0 (2 : EReal) := by
        rintro x (rfl | rfl) <;> exact mem_ti02 (by norm_num) (by norm_num)
      rw [arrivalTime_clockOfEvents_of_finite hfin hsub t]
      rcases ht with ht0 | ht1
      · have ht0' : t.1 = 0 := ht0
        rw [ht0', clockOfEvents_apply]
        exact le_sInf (by
          rintro y ⟨s, rfl | rfl, _, rfl⟩ <;> exact EReal.coe_le_coe_iff.mpr (by norm_num))
      · have hmem : t.1 ∈ ({1 / 2, 1} : Set ℝ) := by
          rw [Set.mem_singleton_iff.mp ht1]
          exact Set.mem_insert_of_mem _ (Set.mem_singleton 1)
        rw [(clockOfEvents_eq_self_iff (isDiscrContEventSet_of_finite hfin hsub) t).mpr hmem])

theorem firstArrival_nonMonotone_half :
    firstArrival nonMonotoneFirstArrivalData
      ⟨1 / 2, mem_timeInterval_iff.mpr ⟨by norm_num, EReal.coe_le_coe_iff.mpr (by norm_num)⟩⟩ =
      ⊤ := by
  let i₀ : delayedCounterexampleEI.Ix := ⟨⟨[false], true, (), true⟩, Set.mem_singleton _⟩
  let t' : delayedCounterexampleEI.Time := ⟨1 / 2, mem_ti02 (by norm_num) (by norm_num)⟩
  change firstArrival nonMonotoneFirstArrivalData t' = ⊤
  rw [firstArrival_of_unique_ix _ i₀ (fun i ↦ Subtype.ext (Set.mem_singleton_iff.mp i.2))]
  have hTs : IsDiscrContEventSet 0 (2 : EReal) {0, 1} :=
    isDiscrContEventSet_pair (mem_ti02 le_rfl (by norm_num))
      (mem_ti02 (x := 1) (by norm_num) (by norm_num))
  have hne : (nonMonotoneFirstArrivalData i₀).startClock t' ≠ (t'.1 : EReal) := by
    intro h
    rcases (clockOfEvents_eq_self_iff hTs t').mp h with h0 | h1
    · norm_num [t'] at h0
    · norm_num [t'] at h1
  exact ite_eq_right_iff.mpr (fun h ↦ (hne h).elim)

theorem firstArrival_nonMonotone_one :
    firstArrival nonMonotoneFirstArrivalData
      ⟨1, mem_timeInterval_iff.mpr ⟨by norm_num, EReal.coe_le_coe_iff.mpr (by norm_num)⟩⟩ =
      (1 : EReal) := by
  let i₀ : delayedCounterexampleEI.Ix := ⟨⟨[false], true, (), true⟩, Set.mem_singleton _⟩
  let t₁ : delayedCounterexampleEI.Time := ⟨1, mem_ti02 (by norm_num) (by norm_num)⟩
  change firstArrival nonMonotoneFirstArrivalData t₁ = (1 : EReal)
  rw [firstArrival_of_unique_ix _ i₀ (fun i ↦ Subtype.ext (Set.mem_singleton_iff.mp i.2))]
  have hTs : IsDiscrContEventSet 0 (2 : EReal) {0, 1} :=
    isDiscrContEventSet_pair (mem_ti02 le_rfl (by norm_num))
      (mem_ti02 (x := 1) (by norm_num) (by norm_num))
  have hs : (nonMonotoneFirstArrivalData i₀).startClock t₁ = (t₁.1 : EReal) :=
    (clockOfEvents_eq_self_iff hTs t₁).mpr (Set.mem_insert_of_mem _ (Set.mem_singleton 1))
  rw [ite_eq_left_iff.mpr (fun h ↦ (h hs).elim), InteractionRunData.arrivalClock_apply]
  have hfin : ({1 / 2, 1} : Set ℝ).Finite := (Set.finite_singleton 1).insert (1 / 2)
  have hsub : ({1 / 2, 1} : Set ℝ) ⊆ timeInterval 0 (2 : EReal) := by
    rintro x (rfl | rfl) <;> exact mem_ti02 (by norm_num) (by norm_num)
  dsimp only [nonMonotoneFirstArrivalData, mkTwoEntityRunData, mkConstActiveRunData]
  rw [arrivalTime_clockOfEvents_of_finite hfin hsub]
  exact (clockOfEvents_eq_self_iff (isDiscrContEventSet_of_finite hfin hsub) t₁).mpr
    (Set.mem_insert_of_mem _ (Set.mem_singleton 1))

/-- Strong refutation of `IS.tex:1388-1393`: `firstArrival` need not even be monotone. -/
theorem not_monotone_firstArrival :
    ¬ Monotone (firstArrival nonMonotoneFirstArrivalData) := by
  intro hmono
  have h1 := hmono (Subtype.mk_le_mk.mpr (show (1 / 2 : ℝ) ≤ 1 by norm_num) :
    (⟨1 / 2, mem_ti02 (by norm_num) (by norm_num)⟩ : TimePoint 0 (2 : EReal)) ≤
      ⟨1, mem_ti02 (by norm_num) (by norm_num)⟩)
  rw [firstArrival_nonMonotone_half, firstArrival_nonMonotone_one] at h1
  exact (EReal.coe_lt_top (1 : ℝ)).not_ge h1

theorem not_isClockFunction_firstArrival_nonMonotone :
    ¬ IsClockFunction 0 (2 : EReal) (firstArrival nonMonotoneFirstArrivalData) :=
  fun hclk ↦ not_monotone_firstArrival hclk.monotone

/-- Sharp repair 1: if every instant has an instantaneous start-arrival interaction,
`t^1(t) = t`. -/
theorem firstArrival_eq_coe_of_instantaneous {EI : EntityInteractionSystem.{u, v}}
    {S : StateSystem.{u, v, uS, uR} EI} (D : ∀ i : EI.Ix, InteractionRunData S i)
    (hinst : ∀ t : EI.Time, ∃ i : EI.Ix,
      (D i).startClock t = (t.1 : EReal) ∧ (D i).arrivalClock t = (t.1 : EReal)) :
    firstArrival D = fun t : EI.Time ↦ (t.1 : EReal) := by
  ext t
  rcases hinst t with ⟨i, hstart, harr⟩
  exact le_antisymm ((firstArrival_le_arrivalClock_of_start D hstart).trans harr.le)
    (le_firstArrival D t)

/-- When `t_end < +∞` and every instant has an instantaneous start-arrival interaction, `t^1` IS
a valid clock function. -/
theorem isClockFunction_firstArrival_of_instantaneous {EI : EntityInteractionSystem.{u, v}}
    {S : StateSystem.{u, v, uS, uR} EI} (D : ∀ i : EI.Ix, InteractionRunData S i)
    (htend : EI.tend < ⊤)
    (hinst : ∀ t : EI.Time, ∃ i : EI.Ix,
      (D i).startClock t = (t.1 : EReal) ∧ (D i).arrivalClock t = (t.1 : EReal)) :
    IsClockFunction EI.tst EI.tend (firstArrival D) := by
  rw [firstArrival_eq_coe_of_instantaneous D hinst]
  obtain ⟨b, hb⟩ : ∃ b : ℝ, EI.tend = (b : EReal) := by
    induction h : EI.tend using EReal.rec with
    | bot => exact (not_lt_bot (h ▸ EI.tst_lt_tend)).elim
    | coe b => exact ⟨b, rfl⟩
    | top => exact (lt_irrefl (⊤ : EReal) (h ▸ htend)).elim
  have hlt : EI.tst < b := EReal.coe_lt_coe_iff.mp (hb ▸ EI.tst_lt_tend)
  change IsClockFunction EI.tst EI.tend (fun t : TimePoint EI.tst EI.tend ↦ (t.1 : EReal))
  generalize EI.tend = e at hb ⊢
  subst hb
  exact isClockFunction_timeInterval_coe hlt

/-- Set of finite arrival times `t_i^a(t)` of interactions starting at `t` (`t_i^s(t) = t`). -/
def startedArrivalSet {EI : EntityInteractionSystem.{u, v}}
    {S : StateSystem.{u, v, uS, uR} EI} (D : ∀ i : EI.Ix, InteractionRunData S i) : Set ℝ :=
  {a : ℝ | ∃ (t : EI.Time) (i : EI.Ix),
    (D i).startClock t = (t.1 : EReal) ∧ (D i).arrivalClock t = (a : EReal)}

theorem startedArrivalSet_def {EI : EntityInteractionSystem.{u, v}}
    {S : StateSystem.{u, v, uS, uR} EI} (D : ∀ i : EI.Ix, InteractionRunData S i) :
    startedArrivalSet D = {a : ℝ | ∃ (t : EI.Time) (i : EI.Ix),
      (D i).startClock t = (t.1 : EReal) ∧ (D i).arrivalClock t = (a : EReal)} := by
  rfl

theorem startedArrivalSet_subset_timeInterval {EI : EntityInteractionSystem.{u, v}}
    {S : StateSystem.{u, v, uS, uR} EI} (D : ∀ i : EI.Ix, InteractionRunData S i) :
    startedArrivalSet D ⊆ timeInterval EI.tst EI.tend := by
  rintro a ⟨t, i, _, harr⟩
  rw [InteractionRunData.arrivalClock_apply] at harr
  exact (mem_clockEventSet_of_arrivalTime_eq_coe (D i).isClock_ongoing harr).2

/-- Sharp repair 2: whenever `startedArrivalSet D` is finite, `clockOfEvents` on it defines a
genuine clock function bounded above by `firstArrival D`. -/
theorem isClockFunction_clockOfEvents_startedArrivalSet {EI : EntityInteractionSystem.{u, v}}
    {S : StateSystem.{u, v, uS, uR} EI} (D : ∀ i : EI.Ix, InteractionRunData S i)
    (hfin : (startedArrivalSet D).Finite) :
    IsClockFunction EI.tst EI.tend (clockOfEvents EI.tst EI.tend (startedArrivalSet D)) :=
  isClockFunction_of_finite hfin (startedArrivalSet_subset_timeInterval D)

theorem clockOfEvents_startedArrivalSet_le_firstArrival {EI : EntityInteractionSystem.{u, v}}
    {S : StateSystem.{u, v, uS, uR} EI} (D : ∀ i : EI.Ix, InteractionRunData S i)
    (t : EI.Time) :
    clockOfEvents EI.tst EI.tend (startedArrivalSet D) t ≤ firstArrival D t := by
  rw [firstArrival_def, clockOfEvents_apply]
  apply le_sInf
  rintro y ⟨i, hstart, rfl⟩
  induction h : (D i).arrivalClock t using EReal.rec with
  | bot =>
    rw [InteractionRunData.arrivalClock_apply] at h
    exact (arrivalTime_ne_bot (D i).isClock_ongoing t h).elim
  | coe a =>
    have hle := (D i).start_le_arrival t hstart
    rw [hstart, ← InteractionRunData.arrivalClock_apply, h, EReal.coe_le_coe_iff] at hle
    exact sInf_le ⟨a, ⟨t, i, hstart, h⟩, hle, rfl⟩
  | top => exact le_top

end FirstArrival

/-! ### Component evolution equations (Rem. 2.1(e)) and non-patient constancy (Sec. 2.8(f)) -/

section ComponentEquationsAndConstancy

/-- Remark 2.1(e): activation component equation `ac_j^p(s) = f_p(ω, s, n_p x_s)_{1, j}`. -/
theorem EvolutionSystem.activation_eq_transition {EI : EntityInteractionSystem.{u, v}}
    {S : StateSystem.{u, v, uS, uR} EI} {D : ∀ i : EI.Ix, InteractionRunData S i}
    (EE : EvolutionSystem.{u, v, uS, uR, uΩ} D) {p : EI.Entity} {ω : EE.SampleSpace p}
    {t s : EI.Time}
    (h : S.state p s = EE.transition p ω s (restrictedNeighState D p t s)) (j : EI.Ix) :
    S.activation j p s = (EE.transition p ω s (restrictedNeighState D p t s)).activation j := by
  rw [S.activation_def, h]

/-- Remark 2.1(e): goods component equation `γ_j(s) = f_p(ω, s, n_p x_s)_{2, j}` for `p = pr(j)`. -/
theorem EvolutionSystem.goods_eq_transition {EI : EntityInteractionSystem.{u, v}}
    {S : StateSystem.{u, v, uS, uR} EI} {D : ∀ i : EI.Ix, InteractionRunData S i}
    (EE : EvolutionSystem.{u, v, uS, uR, uΩ} D) {p : EI.Entity} {ω : EE.SampleSpace p}
    {t s : EI.Time}
    (h : S.state p s = EE.transition p ω s (restrictedNeighState D p t s))
    (j : EI.Ix) (hp : j.1.propagator = p) :
    S.goods j s =
      (EE.transition p ω s (restrictedNeighState D p t s)).propagatorGoods ⟨j, hp⟩ := by
  subst hp
  rw [S.goods_def, h]

/-- Proper-state component equation `x_p(s)_3 = f_p(ω, s, n_p x_s)_3`. -/
theorem EvolutionSystem.properState_eq_transition {EI : EntityInteractionSystem.{u, v}}
    {S : StateSystem.{u, v, uS, uR} EI} {D : ∀ i : EI.Ix, InteractionRunData S i}
    (EE : EvolutionSystem.{u, v, uS, uR, uΩ} D) {p : EI.Entity} {ω : EE.SampleSpace p}
    {t s : EI.Time}
    (h : S.state p s = EE.transition p ω s (restrictedNeighState D p t s)) :
    S.properState p s = (EE.transition p ω s (restrictedNeighState D p t s)).proper := by
  rw [S.properState_def, h]

/-- Combined Remark 2.1(e) existence of a single outcome `ω ∈ Ω_p` governing activations, goods,
and proper states whenever `(EE)` applies. -/
theorem EvolutionSystem.exists_components_eq_transition {EI : EntityInteractionSystem.{u, v}}
    {S : StateSystem.{u, v, uS, uR} EI} {D : ∀ i : EI.Ix, InteractionRunData S i}
    (EE : EvolutionSystem.{u, v, uS, uR, uΩ} D) (p : EI.Entity) :
    ∃ ω : EE.SampleSpace p, ∀ (t s : EI.Time),
      firstArrival D t < ⊤ →
      (activePatientInteractions D EE.delta p t).Nonempty →
      firstArrival D t ≤ (s.1 : EReal) →
      (s.1 : EReal) ≤ firstArrival D t + EE.delta →
      firstArrival D t + EE.delta ≤ EI.tend →
        (∀ j : EI.Ix,
          S.activation j p s = (EE.transition p ω s (restrictedNeighState D p t s)).activation j) ∧
        (∀ (j : EI.Ix) (hp : j.1.propagator = p),
          S.goods j s =
            (EE.transition p ω s (restrictedNeighState D p t s)).propagatorGoods ⟨j, hp⟩) ∧
        S.properState p s = (EE.transition p ω s (restrictedNeighState D p t s)).proper := by
  rcases EE.evolution_eq p with ⟨ω, hω⟩
  refine ⟨ω, fun t s h1 h2 h3 h4 h5 ↦ ?_⟩
  have hst := hω t s h1 h2 h3 h4 h5
  exact ⟨EE.activation_eq_transition hst, fun j hp ↦ EE.goods_eq_transition hst j hp,
    EE.properState_eq_transition hst⟩

/-- Subsection 2.8(f): if entity `e` is never the patient of any interaction `i ∈ I`, then
`I_e(t) = ∅` at every time `t`. -/
theorem activePatientInteractions_eq_empty_of_not_patient
    {EI : EntityInteractionSystem.{u, v}} {S : StateSystem.{u, v, uS, uR} EI}
    (D : ∀ i : EI.Ix, InteractionRunData S i) (delta : EReal) (e : EI.Entity) (t : EI.Time)
    (hne : ∀ i : EI.Ix, i.1.patient ≠ e) :
    activePatientInteractions D delta e t = ∅ := by
  ext i
  simp only [mem_activePatientInteractions_iff, Set.mem_empty_iff_false, iff_false, not_and]
  exact fun _ _ hp ↦ hne i hp

/-- Subsection 2.8(f): if every interaction with patient `e` has arrival `+∞` while
`t^1(t) + Δ < +∞`, then `I_e(t) = ∅`. -/
theorem activePatientInteractions_eq_empty_of_arrival_top
    {EI : EntityInteractionSystem.{u, v}} {S : StateSystem.{u, v, uS, uR} EI}
    (D : ∀ i : EI.Ix, InteractionRunData S i) (delta : EReal) (e : EI.Entity) (t : EI.Time)
    (hfin : firstArrival D t + delta < ⊤)
    (htop : ∀ i : EI.Ix, i.1.patient = e → (D i).arrivalClock t = ⊤) :
    activePatientInteractions D delta e t = ∅ := by
  ext i
  simp only [mem_activePatientInteractions_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro _ hle hp
  rw [htop i hp] at hle
  exact hfin.not_ge hle

/-- Subsection 2.8(f) constancy under step invariance: an entity that is never a patient and
remains unchanged across interaction-free intervals stays constant at its initial full state. -/
theorem state_eq_startTime_of_step_invariant
    {EI : EntityInteractionSystem.{u, v}} {S : StateSystem.{u, v, uS, uR} EI}
    (D : ∀ i : EI.Ix, InteractionRunData S i) (delta : EReal) (e : EI.Entity)
    (hne : ∀ i : EI.Ix, i.1.patient ≠ e)
    (hstep : ∀ t₁ t₂ : EI.Time, t₁ ≤ t₂ →
      (∀ u : EI.Time, t₁ ≤ u → u ≤ t₂ → activePatientInteractions D delta e u = ∅) →
      S.state e t₂ = S.state e t₁)
    (t : EI.Time) :
    S.state e t = S.state e EI.startTime := by
  have hle : EI.startTime ≤ t := by
    change (EI.startTime : ℝ) ≤ t.1
    rw [EI.coe_startTime]
    exact (mem_timeInterval_iff.mp t.2).1
  exact hstep EI.startTime t hle fun u _ _ ↦
    activePatientInteractions_eq_empty_of_not_patient D delta e u hne

theorem properState_eq_startTime_of_step_invariant
    {EI : EntityInteractionSystem.{u, v}} {S : StateSystem.{u, v, uS, uR} EI}
    (D : ∀ i : EI.Ix, InteractionRunData S i) (delta : EReal) (e : EI.Entity)
    (hne : ∀ i : EI.Ix, i.1.patient ≠ e)
    (hstep : ∀ t₁ t₂ : EI.Time, t₁ ≤ t₂ →
      (∀ u : EI.Time, t₁ ≤ u → u ≤ t₂ → activePatientInteractions D delta e u = ∅) →
      S.state e t₂ = S.state e t₁)
    (t : EI.Time) :
    S.properState e t = S.properState e EI.startTime := by
  rw [S.properState_def, S.properState_def,
    state_eq_startTime_of_step_invariant D delta e hne hstep t]

/-- Discrete-step constancy along any sequence `seq : ℕ → EI.Time` for a non-patient entity. -/
theorem seq_state_eq_zero_of_step_invariant
    {EI : EntityInteractionSystem.{u, v}} {S : StateSystem.{u, v, uS, uR} EI}
    (D : ∀ i : EI.Ix, InteractionRunData S i) (delta : EReal) (e : EI.Entity)
    (hne : ∀ i : EI.Ix, i.1.patient ≠ e) (seq : ℕ → EI.Time)
    (hstep : ∀ n : ℕ, activePatientInteractions D delta e (seq n) = ∅ →
      S.state e (seq (n + 1)) = S.state e (seq n)) :
    ∀ n : ℕ, S.state e (seq n) = S.state e (seq 0)
  | 0 => rfl
  | n + 1 =>
    (hstep n (activePatientInteractions_eq_empty_of_not_patient D delta e (seq n) hne)).trans
      (seq_state_eq_zero_of_step_invariant D delta e hne seq hstep n)

end ComponentEquationsAndConstancy

/-! ### Example 3.11: Deterministic, random-initial, stochastic, persistent, and feedback IS -/

section Example311

private theorem start_le_arrival_tst_Icc {tst b : ℝ} (hlt : tst < b)
    (t : TimePoint tst (b : EReal)) (ht : t.1 ∈ ({tst} : Set ℝ)) :
    (t.1 : EReal) ≤
      arrivalTime (clockOfEvents tst (b : EReal) (timeInterval tst (b : EReal))) t := by
  have hsub : Set.Icc tst b ⊆ timeInterval tst (b : EReal) := by rw [timeInterval_coe_eq_Icc]
  have htb : t.1 ≤ b := EReal.coe_le_coe_iff.mp (mem_timeInterval_iff.mp t.2).2
  have heq : timeInterval tst (b : EReal) = Set.Icc tst b := timeInterval_coe_eq_Icc tst b
  have harr : arrivalTime (clockOfEvents tst (b : EReal) (timeInterval tst (b : EReal))) t =
      (tst : EReal) := by
    simp only [heq]
    exact arrivalTime_clockOfEvents_Icc_eq_left hlt hsub htb
  rw [harr, Set.mem_singleton_iff.mp ht]

private theorem false_of_activePatient_nonempty {EI : EntityInteractionSystem.{u, v}}
    {S : StateSystem.{u, v, uS, uR} EI} {D : ∀ i : EI.Ix, InteractionRunData S i}
    {delta : EReal} {p : EI.Entity} {t : EI.Time}
    (hne : (activePatientInteractions D delta p t).Nonempty)
    (hall : ∀ i : EI.Ix, i.1.patient ≠ p) : False := by
  rw [activePatientInteractions_eq_empty_of_not_patient D delta p t hall] at hne
  exact Set.not_nonempty_empty hne

/-- Ballistic trajectory $x_0 + \vec{v}_0 (s - t_{\mathrm{st}}) +
\frac{1}{2}\vec{g}(s - t_{\mathrm{st}})^2$ of a stone in $\mathbb{R}^3$ (Example 3.11(1)–(2)). -/
noncomputable def stonePosition (x₀ v₀ g : EuclideanSpace ℝ (Fin 3)) (tst s : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  x₀ + (s - tst) • v₀ + ((1 / 2 : ℝ) * (s - tst) ^ 2) • g

theorem stonePosition_def (x₀ v₀ g : EuclideanSpace ℝ (Fin 3)) (tst s : ℝ) :
    stonePosition x₀ v₀ g tst s =
      x₀ + (s - tst) • v₀ + ((1 / 2 : ℝ) * (s - tst) ^ 2) • g := by
  rfl

/-- Example 3.11(1): Entity-interaction system `i : a →^{p, t} p`
(`false` = person, `true` = stone). -/
noncomputable abbrev stoneEI (tst b : ℝ) (hlt : tst < b) : EntityInteractionSystem.{0, 0} where
  Entity := Bool
  tst := tst
  tend := (b : EReal)
  tst_lt_tend := EReal.coe_lt_coe_iff.mpr hlt
  InteractionType := Unit
  interactions := {⟨[false], true, (), true⟩}

/-- Example 3.11(1): State system with `S_e = ℝ^3`, `R_i = ℝ^3 × ℝ^3`, `γ_i(t) = (x₀, v₀)`. -/
noncomputable abbrev stoneStateSystem (x₀ v₀ g : EuclideanSpace ℝ (Fin 3))
    (tst b : ℝ) (hlt : tst < b) : StateSystem.{0, 0, 0, 0} (stoneEI tst b hlt) where
  ProperState := fun _ ↦ EuclideanSpace ℝ (Fin 3)
  Resource := fun _ ↦ EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)
  state := fun e s ↦
    ⟨fun _ ↦ 1, fun _ ↦ (x₀, v₀), if e then stonePosition x₀ v₀ g tst s.1 else 0⟩

/-- Example 3.11(1): Run data with `T^s = {tst}`, `T^o = [tst, b]`, and `t_i^a(t) = tst`. -/
noncomputable def stoneRunData (x₀ v₀ g : EuclideanSpace ℝ (Fin 3))
    (tst b : ℝ) (hlt : tst < b) :
    ∀ i : (stoneEI tst b hlt).Ix, InteractionRunData (stoneStateSystem x₀ v₀ g tst b hlt) i :=
  mkConstActiveRunData {tst} (timeInterval tst (b : EReal))
    (isDiscrContEventSet_singleton (tst_mem_timeInterval (EReal.coe_le_coe_iff.mpr hlt.le)))
    (isDiscrContEventSet_timeInterval_coe hlt)
    (start_le_arrival_tst_Icc hlt)
    (fun _ _ _ ↦ by rw [StateSystem.activation_def])
    (fun i ↦ by rw [Set.mem_singleton_iff.mp i.2]; exact ⟨false, by simp⟩)
    ⟨⟨⟨[false], true, (), true⟩, Set.mem_singleton _⟩⟩

/-- Example 3.11(1): Deterministic evolution system with `Δ = b - tst` and `Ω_p = Unit`. -/
noncomputable def stoneEvolutionSystem (x₀ v₀ g : EuclideanSpace ℝ (Fin 3))
    (tst b : ℝ) (hlt : tst < b) :
    EvolutionSystem.{0, 0, 0, 0, 0} (stoneRunData x₀ v₀ g tst b hlt) where
  delta := ((b - tst : ℝ) : EReal)
  delta_nonneg := EReal.coe_nonneg.mpr (sub_nonneg.mpr hlt.le)
  SampleSpace := fun _ ↦ Unit
  prob := fun _ ↦ MeasureTheory.Measure.dirac ()
  transition := fun e _ s _ ↦
    ⟨fun _ ↦ 1, fun _ ↦ (x₀, v₀),
      if e then stonePosition x₀ v₀ g tst s.1 else (0 : EuclideanSpace ℝ (Fin 3))⟩
  measurable_transition_proper := fun _ _ _ ↦ measurable_const
  evolution_eq := fun p ↦ ⟨(), fun t s _ hne _ _ _ ↦ by
    cases p
    · exact False.elim (false_of_activePatient_nonempty hne (fun i ↦ by
        rw [Set.mem_singleton_iff.mp i.2]; simp))
    · rfl⟩

/-- Example 3.11(1): Complete deterministic stone-throwing `InteractionSpace`. -/
noncomputable abbrev stoneInteractionSpace (x₀ v₀ g : EuclideanSpace ℝ (Fin 3))
    (tst b : ℝ) (hlt : tst < b) : InteractionSpace.{0, 0, 0, 0, 0} where
  entities := stoneEI tst b hlt
  states := stoneStateSystem x₀ v₀ g tst b hlt
  runData := stoneRunData x₀ v₀ g tst b hlt
  evolution := stoneEvolutionSystem x₀ v₀ g tst b hlt

theorem stoneInteractionSpace_evolution_nonvacuous (x₀ v₀ g : EuclideanSpace ℝ (Fin 3))
    (tst b : ℝ) (hlt : tst < b) :
    let IS := stoneInteractionSpace x₀ v₀ g tst b hlt
    let t₀ := IS.entities.startTime
    firstArrival IS.runData t₀ < ⊤ ∧
      (activePatientInteractions IS.runData IS.evolution.delta true t₀).Nonempty ∧
      firstArrival IS.runData t₀ + IS.evolution.delta ≤ IS.entities.tend ∧
      ∀ s : IS.entities.Time, IS.states.properState true s = stonePosition x₀ v₀ g tst s.1 := by
  dsimp only [stoneInteractionSpace, stoneStateSystem, stoneEvolutionSystem]
  let i₀ : (stoneEI tst b hlt).Ix := ⟨⟨[false], true, (), true⟩, Set.mem_singleton _⟩
  let t₀ := (stoneEI tst b hlt).startTime
  have ht₀ : t₀.1 = tst := (stoneEI tst b hlt).coe_startTime
  have hT_s := isDiscrContEventSet_singleton
    (tst_mem_timeInterval (EReal.coe_le_coe_iff.mpr hlt.le))
  have hstart₀ : (stoneRunData x₀ v₀ g tst b hlt i₀).startClock t₀ = (t₀.1 : EReal) := by
    dsimp only [stoneRunData, mkConstActiveRunData]
    exact (clockOfEvents_eq_self_iff hT_s t₀).mpr (by rw [ht₀]; exact Set.mem_singleton tst)
  have harr₀ : (stoneRunData x₀ v₀ g tst b hlt i₀).arrivalClock t₀ = (tst : EReal) := by
    rw [InteractionRunData.arrivalClock_apply]
    dsimp only [stoneRunData, mkConstActiveRunData]
    have heq : timeInterval tst (b : EReal) = Set.Icc tst b := timeInterval_coe_eq_Icc tst b
    have hsub : Set.Icc tst b ⊆ timeInterval tst (b : EReal) := by rw [heq]
    simp only [heq]
    exact arrivalTime_clockOfEvents_Icc_eq_left hlt hsub (by rw [ht₀]; exact hlt.le)
  have ht1 : firstArrival (stoneRunData x₀ v₀ g tst b hlt) t₀ = (tst : EReal) := by
    rw [firstArrival_of_unique_ix _ i₀ (fun i ↦ Subtype.ext (Set.mem_singleton_iff.mp i.2)),
      ite_eq_left_iff.mpr (fun h ↦ (h hstart₀).elim), harr₀]
  have hsum : (tst : EReal) + ((b - tst : ℝ) : EReal) = (b : EReal) := by
    rw [← EReal.coe_add, add_sub_cancel]
  refine ⟨ht1 ▸ EReal.coe_lt_top tst, ⟨i₀, ?_⟩, (ht1 ▸ hsum).le,
    fun _ ↦ by rw [StateSystem.properState_def]; rfl⟩
  rw [mem_activePatientInteractions_iff, ht1, harr₀, hsum]
  exact ⟨le_rfl, EReal.coe_le_coe_iff.mpr hlt.le, rfl⟩

/-- Example 3.11(2): Two-interaction system (`false` = initial random extraction `j` with
`T_j^s = T_j^o = {tst}`, `true` = stone flight `i` with `T_i^s = {tst}`, `T_i^o = [tst, b]`). -/
noncomputable abbrev stoneRandomInitEI (tst b : ℝ) (hlt : tst < b) :
    EntityInteractionSystem.{0, 0} where
  Entity := Bool
  tst := tst
  tend := (b : EReal)
  tst_lt_tend := EReal.coe_lt_coe_iff.mpr hlt
  InteractionType := Bool
  interactions := {⟨[false], false, false, true⟩, ⟨[false], true, true, true⟩}

/-- Example 3.11(2): State system parametrized by random initial sample `(x₀(ω₀), v₀(ω₀))`. -/
noncomputable abbrev stoneRandomInitStateSystem {Ω₀ : Type*}
    (x₀ v₀ : Ω₀ → EuclideanSpace ℝ (Fin 3)) (g : EuclideanSpace ℝ (Fin 3))
    (tst b : ℝ) (hlt : tst < b) (ω₀ : Ω₀) :
    StateSystem.{0, 0, 0, 0} (stoneRandomInitEI tst b hlt) where
  ProperState := fun _ ↦ EuclideanSpace ℝ (Fin 3)
  Resource := fun _ ↦ EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)
  state := fun e s ↦
    ⟨fun _ ↦ 1, fun _ ↦ (x₀ ω₀, v₀ ω₀),
      if e then stonePosition (x₀ ω₀) (v₀ ω₀) g tst s.1 else 0⟩

/-- Example 3.11(2): Run data for initial extraction `j` (`false`) and stone flight `i` (`true`). -/
noncomputable def stoneRandomInitRunData {Ω₀ : Type*}
    (x₀ v₀ : Ω₀ → EuclideanSpace ℝ (Fin 3)) (g : EuclideanSpace ℝ (Fin 3))
    (tst b : ℝ) (hlt : tst < b) (ω₀ : Ω₀) :
    ∀ i : (stoneRandomInitEI tst b hlt).Ix,
      InteractionRunData (stoneRandomInitStateSystem x₀ v₀ g tst b hlt ω₀) i :=
  fun i ↦
    let htst : tst ∈ timeInterval tst (b : EReal) :=
      tst_mem_timeInterval (EReal.coe_le_coe_iff.mpr hlt.le)
    let hT_s := isDiscrContEventSet_singleton htst
    { startClock := clockOfEvents tst (b : EReal) {tst}
      ongoingClock := if i.1.interactionType then
        clockOfEvents tst (b : EReal) (timeInterval tst (b : EReal))
      else clockOfEvents tst (b : EReal) {tst}
      neighborhood := fun _ ↦ Set.univ
      isClock_start := hT_s.isClockFunction
      isClock_ongoing := by
        split_ifs
        · exact (isDiscrContEventSet_timeInterval_coe hlt).isClockFunction
        · exact hT_s.isClockFunction
      start_le_arrival := fun t hstart ↦ by
        split_ifs
        · rw [hstart]
          exact start_le_arrival_tst_Icc hlt t ((clockOfEvents_eq_self_iff hT_s t).mp hstart)
        · rw [arrivalTime_clockOfEvents_of_finite (Set.finite_singleton tst)
            (Set.singleton_subset_iff.mpr htst) t, hstart]
      cause_effect := fun _ _ _ _ ↦ by
        simp only [stoneRandomInitStateSystem, StateSystem.activation_mk]
        rcases i.2 with h1 | h2
        · rw [h1]; exact ⟨⟨false, by simp, one_ne_zero⟩, one_ne_zero, one_ne_zero, one_ne_zero⟩
        · rw [Set.mem_singleton_iff.mp h2]
          exact ⟨⟨false, by simp, one_ne_zero⟩, one_ne_zero, one_ne_zero, one_ne_zero⟩
      active_subset_neighborhood := fun _ _ _ ↦ Set.mem_univ _
      neighborhood_subset_active := fun _ _ _ ↦ by
        rw [StateSystem.mem_activeEntities_iff]
        refine ⟨⟨⟨[false], true, true, true⟩,
          Set.mem_insert_of_mem _ (Set.mem_singleton _)⟩, ?_⟩
        simp only [stoneRandomInitStateSystem, StateSystem.activation_mk]
        exact one_ne_zero }

/-- Example 3.11(2): Evolution system with trivial evolution space `|Ω_p| = 1` once
`(x₀(ω₀), v₀(ω₀))` has been extracted. -/
noncomputable def stoneRandomInitEvolutionSystem {Ω₀ : Type*}
    (x₀ v₀ : Ω₀ → EuclideanSpace ℝ (Fin 3)) (g : EuclideanSpace ℝ (Fin 3))
    (tst b : ℝ) (hlt : tst < b) (ω₀ : Ω₀) :
    EvolutionSystem.{0, 0, 0, 0, 0} (stoneRandomInitRunData x₀ v₀ g tst b hlt ω₀) where
  delta := ((b - tst : ℝ) : EReal)
  delta_nonneg := EReal.coe_nonneg.mpr (sub_nonneg.mpr hlt.le)
  SampleSpace := fun _ ↦ Unit
  prob := fun _ ↦ MeasureTheory.Measure.dirac ()
  transition := fun e _ s _ ↦
    ⟨fun _ ↦ 1, fun _ ↦ (x₀ ω₀, v₀ ω₀),
      if e then stonePosition (x₀ ω₀) (v₀ ω₀) g tst s.1 else (0 : EuclideanSpace ℝ (Fin 3))⟩
  measurable_transition_proper := fun _ _ _ ↦ measurable_const
  evolution_eq := fun p ↦ ⟨(), fun t s _ hne _ _ _ ↦ by
    cases p
    · exact False.elim (false_of_activePatient_nonempty hne (fun i ↦ by
        rcases i.2 with h1 | h2
        · rw [h1]; simp
        · rw [Set.mem_singleton_iff.mp h2]; simp))
    · rfl⟩

/-- Example 3.11(2): Complete `InteractionSpace` parametrized by initial sample `ω₀ : Ω₀`. -/
noncomputable abbrev stoneRandomInitSpace {Ω₀ : Type*}
    (x₀ v₀ : Ω₀ → EuclideanSpace ℝ (Fin 3)) (g : EuclideanSpace ℝ (Fin 3))
    (tst b : ℝ) (hlt : tst < b) (ω₀ : Ω₀) : InteractionSpace.{0, 0, 0, 0, 0} where
  entities := stoneRandomInitEI tst b hlt
  states := stoneRandomInitStateSystem x₀ v₀ g tst b hlt ω₀
  runData := stoneRandomInitRunData x₀ v₀ g tst b hlt ω₀
  evolution := stoneRandomInitEvolutionSystem x₀ v₀ g tst b hlt ω₀

private theorem stoneRandomInit_properState_eq {Ω₀ : Type*}
    (x₀ v₀ : Ω₀ → EuclideanSpace ℝ (Fin 3)) (g : EuclideanSpace ℝ (Fin 3))
    (tst b : ℝ) (hlt : tst < b) (s : TimePoint tst (b : EReal)) :
    (fun ω₀ ↦ (stoneRandomInitSpace x₀ v₀ g tst b hlt ω₀).states.properState true s) =
      fun ω₀ ↦ x₀ ω₀ + (s.1 - tst) • v₀ ω₀ + ((1 / 2 : ℝ) * (s.1 - tst) ^ 2) • g := by
  ext ω₀
  rw [StateSystem.properState_def]
  rfl

theorem measurable_stoneRandomInit_properState {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {x₀ v₀ : Ω₀ → EuclideanSpace ℝ (Fin 3)} (hx₀ : Measurable x₀) (hv₀ : Measurable v₀)
    (g : EuclideanSpace ℝ (Fin 3)) (tst b : ℝ) (hlt : tst < b)
    (s : TimePoint tst (b : EReal)) :
    Measurable (fun ω₀ ↦
      (stoneRandomInitSpace x₀ v₀ g tst b hlt ω₀).states.properState true s) := by
  rw [stoneRandomInit_properState_eq]
  exact (hx₀.add (hv₀.const_smul (s.1 - tst))).add measurable_const

theorem integral_stoneRandomInit_properState {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (μ₀ : MeasureTheory.Measure Ω₀) [MeasureTheory.IsProbabilityMeasure μ₀]
    {x₀ v₀ : Ω₀ → EuclideanSpace ℝ (Fin 3)}
    (hx₀ : MeasureTheory.Integrable x₀ μ₀) (hv₀ : MeasureTheory.Integrable v₀ μ₀)
    (g : EuclideanSpace ℝ (Fin 3)) (tst b : ℝ) (hlt : tst < b)
    (s : TimePoint tst (b : EReal)) :
    ∫ ω₀, (stoneRandomInitSpace x₀ v₀ g tst b hlt ω₀).states.properState true s ∂μ₀ =
      (∫ ω₀, x₀ ω₀ ∂μ₀) + (s.1 - tst) • (∫ ω₀, v₀ ω₀ ∂μ₀) +
        ((1 / 2 : ℝ) * (s.1 - tst) ^ 2) • g := by
  rw [stoneRandomInit_properState_eq]
  have hsmul : MeasureTheory.Integrable (fun ω₀ ↦ (s.1 - tst) • v₀ ω₀) μ₀ :=
    hv₀.smul (s.1 - tst)
  have hadd : MeasureTheory.Integrable (fun ω₀ ↦ x₀ ω₀ + (s.1 - tst) • v₀ ω₀) μ₀ :=
    hx₀.add hsmul
  rw [MeasureTheory.integral_add hadd (MeasureTheory.integrable_const _),
    MeasureTheory.integral_add hx₀ hsmul, MeasureTheory.integral_smul,
    MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul]

/-- Fair probability measure `(1/2) δ_true + (1/2) δ_false` on `Bool` for Example 3.11(3). -/
noncomputable def fairBoolMeasure : MeasureTheory.Measure Bool :=
  (1 / 2 : ENNReal) • MeasureTheory.Measure.dirac true +
    (1 / 2 : ENNReal) • MeasureTheory.Measure.dirac false

theorem fairBoolMeasure_def :
    fairBoolMeasure =
      (1 / 2 : ENNReal) • MeasureTheory.Measure.dirac true +
        (1 / 2 : ENNReal) • MeasureTheory.Measure.dirac false := by
  rfl

theorem isProbabilityMeasure_fairBoolMeasure :
    MeasureTheory.IsProbabilityMeasure fairBoolMeasure where
  measure_univ := by
    simp only [fairBoolMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      MeasureTheory.Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
      smul_eq_mul, mul_one]
    exact ENNReal.add_halves 1

/-- Every function out of `Bool` is measurable because every subset of `Bool` is finite. -/
theorem measurable_of_bool {α : Type*} [MeasurableSpace α] (f : Bool → α) : Measurable f :=
  fun s _ ↦ (f ⁻¹' s).toFinite.measurableSet

/-- Every function `Bool → E` into a normed group is Bochner integrable under `fairBoolMeasure`. -/
theorem integrable_fairBoolMeasure {E : Type*} [NormedAddCommGroup E] (f : Bool → E) :
    MeasureTheory.Integrable f fairBoolMeasure := by
  have hc : (1 / 2 : ENNReal) ≠ ⊤ := by norm_num
  exact ((MeasureTheory.integrable_dirac eNorm_lt_top).smul_measure hc).add_measure
    ((MeasureTheory.integrable_dirac eNorm_lt_top).smul_measure hc)

/-- Stochastic pedestrian velocity `v(ω) = v₀ • γ + (±1) • δvec` in `ℝ^3` (Example 3.11(3)). -/
noncomputable def pedestrianVelocity (v₀ : ℝ) (γ δvec : EuclideanSpace ℝ (Fin 3)) (ω : Bool) :
    EuclideanSpace ℝ (Fin 3) :=
  v₀ • γ + (if ω then (1 : ℝ) else -1) • δvec

theorem pedestrianVelocity_def (v₀ : ℝ) (γ δvec : EuclideanSpace ℝ (Fin 3)) (ω : Bool) :
    pedestrianVelocity v₀ γ δvec ω = v₀ • γ + (if ω then (1 : ℝ) else -1) • δvec := by
  rfl

/-- Example 3.11(3): Bochner expectation `∫ ω, v ω ∂fairBoolMeasure = v₀ • γ`. -/
theorem integral_pedestrianVelocity (v₀ : ℝ) (γ δvec : EuclideanSpace ℝ (Fin 3)) :
    ∫ ω, pedestrianVelocity v₀ γ δvec ω ∂fairBoolMeasure = v₀ • γ := by
  have hc : (1 / 2 : ENNReal) ≠ ⊤ := by norm_num
  rw [fairBoolMeasure, MeasureTheory.integral_add_measure
    ((MeasureTheory.integrable_dirac eNorm_lt_top).smul_measure hc)
    ((MeasureTheory.integrable_dirac eNorm_lt_top).smul_measure hc),
    MeasureTheory.integral_smul_measure, MeasureTheory.integral_smul_measure,
    MeasureTheory.integral_dirac, MeasureTheory.integral_dirac]
  simp [pedestrianVelocity]
  module

theorem norm_integral_pedestrianVelocity (v₀ : ℝ) {γ δvec : EuclideanSpace ℝ (Fin 3)}
    (hγ : ‖γ‖ = 1) :
    ‖∫ ω, pedestrianVelocity v₀ γ δvec ω ∂fairBoolMeasure‖ = |v₀| := by
  rw [integral_pedestrianVelocity, norm_smul, Real.norm_eq_abs, hγ, mul_one]

/-- Example 3.11(3): Entity-interaction system `i : a →^{r, α} p` (`0` = source `a`, `1` = signal
`r`, `2` = pedestrian `p`). -/
noncomputable abbrev pedestrianEI (tst b : ℝ) (hlt : tst < b) :
    EntityInteractionSystem.{0, 0} where
  Entity := Fin 3
  tst := tst
  tend := (b : EReal)
  tst_lt_tend := EReal.coe_lt_coe_iff.mpr hlt
  InteractionType := Unit
  interactions := {⟨[0], 1, (), 2⟩}

/-- Example 3.11(3): State system with `S_e = ℝ^3 × ℝ` (storing `(x_p(s), v₀)`), `R_i = ℝ^3`
(storing unit direction `γ`), and realized stochastic path `ω₀ : Bool`. -/
noncomputable abbrev pedestrianStateSystem (x₀ γ δvec : EuclideanSpace ℝ (Fin 3))
    (v₀ tst b : ℝ) (hlt : tst < b) (ω₀ : Bool) :
    StateSystem.{0, 0, 0, 0} (pedestrianEI tst b hlt) where
  ProperState := fun _ ↦ EuclideanSpace ℝ (Fin 3) × ℝ
  Resource := fun _ ↦ EuclideanSpace ℝ (Fin 3)
  state := fun e s ↦
    ⟨fun _ ↦ 1, fun _ ↦ γ,
      if e = 2 then (x₀ + (s.1 - tst) • pedestrianVelocity v₀ γ δvec ω₀, v₀) else (0, 0)⟩

/-- Example 3.11(3): Run data with `T^s = {tst}`, `T^o = [tst, b]`, and `t_i^a(t) = tst`. -/
noncomputable def pedestrianRunData (x₀ γ δvec : EuclideanSpace ℝ (Fin 3))
    (v₀ tst b : ℝ) (hlt : tst < b) (ω₀ : Bool) :
    ∀ i : (pedestrianEI tst b hlt).Ix,
      InteractionRunData (pedestrianStateSystem x₀ γ δvec v₀ tst b hlt ω₀) i :=
  mkConstActiveRunData {tst} (timeInterval tst (b : EReal))
    (isDiscrContEventSet_singleton (tst_mem_timeInterval (EReal.coe_le_coe_iff.mpr hlt.le)))
    (isDiscrContEventSet_timeInterval_coe hlt)
    (start_le_arrival_tst_Icc hlt)
    (fun _ _ _ ↦ by rw [StateSystem.activation_def])
    (fun i ↦ by rw [Set.mem_singleton_iff.mp i.2]; exact ⟨0, by simp⟩)
    ⟨⟨⟨[0], 1, (), 2⟩, Set.mem_singleton _⟩⟩

/-- Example 3.11(3): Evolution system on `(Bool, fairBoolMeasure)` with transition
`f_p(ω, s, ...) = x₀ + v(ω) • (s - tst)`. -/
noncomputable def pedestrianEvolutionSystem (x₀ γ δvec : EuclideanSpace ℝ (Fin 3))
    (v₀ tst b : ℝ) (hlt : tst < b) (ω₀ : Bool) :
    EvolutionSystem.{0, 0, 0, 0, 0} (pedestrianRunData x₀ γ δvec v₀ tst b hlt ω₀) :=
  @EvolutionSystem.mk (pedestrianEI tst b hlt) (pedestrianStateSystem x₀ γ δvec v₀ tst b hlt ω₀)
    (pedestrianRunData x₀ γ δvec v₀ tst b hlt ω₀)
    ((b - tst : ℝ) : EReal)
    (EReal.coe_nonneg.mpr (sub_nonneg.mpr hlt.le))
    (fun _ ↦ Bool)
    (fun _ ↦ inferInstance)
    (fun _ ↦ fairBoolMeasure)
    (fun _ ↦ isProbabilityMeasure_fairBoolMeasure)
    (fun e ω s _ ↦
      ⟨fun _ ↦ 1, fun _ ↦ γ,
        if e = 2 then (x₀ + (s.1 - tst) • pedestrianVelocity v₀ γ δvec ω, v₀) else (0, 0)⟩)
    (fun _ _ _ ↦ measurable_of_bool _)
    (fun p ↦ by
      have hp : p = 0 ∨ p = 1 ∨ p = 2 := by fin_cases p <;> simp
      rcases hp with rfl | rfl | rfl
      · exact ⟨true, fun _ _ _ hne _ _ _ ↦ False.elim (false_of_activePatient_nonempty hne
          (fun i ↦ by rw [Set.mem_singleton_iff.mp i.2]; simp))⟩
      · exact ⟨true, fun _ _ _ hne _ _ _ ↦ False.elim (false_of_activePatient_nonempty hne
          (fun i ↦ by rw [Set.mem_singleton_iff.mp i.2]; simp))⟩
      · exact ⟨ω₀, fun _ _ _ _ _ _ _ ↦ rfl⟩)

/-- Example 3.11(3): Complete stochastic pedestrian `InteractionSpace`. -/
noncomputable abbrev pedestrianInteractionSpace (x₀ γ δvec : EuclideanSpace ℝ (Fin 3))
    (v₀ tst b : ℝ) (hlt : tst < b) (ω₀ : Bool) : InteractionSpace.{0, 0, 0, 0, 0} where
  entities := pedestrianEI tst b hlt
  states := pedestrianStateSystem x₀ γ δvec v₀ tst b hlt ω₀
  runData := pedestrianRunData x₀ γ δvec v₀ tst b hlt ω₀
  evolution := pedestrianEvolutionSystem x₀ γ δvec v₀ tst b hlt ω₀

theorem integral_pedestrian_position (x₀ γ δvec : EuclideanSpace ℝ (Fin 3))
    (v₀ tst s : ℝ) :
    ∫ ω, (x₀ + (s - tst) • pedestrianVelocity v₀ γ δvec ω) ∂fairBoolMeasure =
      x₀ + (s - tst) • (v₀ • γ) := by
  have hprob := isProbabilityMeasure_fairBoolMeasure
  have hsmul : MeasureTheory.Integrable
      (fun ω ↦ (s - tst) • pedestrianVelocity v₀ γ δvec ω) fairBoolMeasure :=
    (integrable_fairBoolMeasure (pedestrianVelocity v₀ γ δvec)).smul (s - tst)
  rw [MeasureTheory.integral_add (MeasureTheory.integrable_const x₀) hsmul,
    MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul,
    MeasureTheory.integral_smul, integral_pedestrianVelocity]

/-- Example 3.11(4): General continuous-persistence criterion: if `pa(i) = p`, `0 ≤ Δ`,
`t_i^s(t') = t'`, and `t_i^a(t') ≤ t'`, then `i ∈ I_p(t')`. -/
theorem mem_activePatientInteractions_of_continuous_start
    {EI : EntityInteractionSystem.{u, v}} {S : StateSystem.{u, v, uS, uR} EI}
    (D : ∀ i : EI.Ix, InteractionRunData S i) {delta : EReal} (hdelta : 0 ≤ delta)
    {p : EI.Entity} {i : EI.Ix} (hp : i.1.patient = p) {t' : EI.Time}
    (hstart : (D i).startClock t' = (t'.1 : EReal))
    (harr_le : (D i).arrivalClock t' ≤ (t'.1 : EReal)) :
    i ∈ activePatientInteractions D delta p t' := by
  have harr_ge : (t'.1 : EReal) ≤ (D i).arrivalClock t' := by
    have h := (D i).start_le_arrival t' hstart
    rwa [hstart, ← InteractionRunData.arrivalClock_apply] at h
  have harr_eq := le_antisymm harr_le harr_ge
  have ht1 := le_antisymm ((firstArrival_le_arrivalClock_of_start D hstart).trans harr_eq.le)
    (le_firstArrival D t')
  rw [mem_activePatientInteractions_iff, ht1, harr_eq]
  exact ⟨le_rfl, by simpa using add_le_add_right hdelta (t'.1 : EReal), hp⟩

/-- Example 3.11(4): Concrete run data on `[0, 2]` with `T_i^s = [0, 1]` and `T_i^o = [1, 2]`,
demonstrating `t_i^s(t') = t'` at `t' = 1 = t^1(0) + Δ` (`Δ = 1`). -/
noncomputable def continuousPersistenceRunData :
    ∀ i : delayedCounterexampleEI.Ix, InteractionRunData delayedCounterexampleState i :=
  mkTwoEntityRunData (Set.Icc 0 1) (Set.Icc 1 2)
    (isDiscrContEventSet_Icc (by norm_num) (fun _ hx ↦
      mem_ti02 hx.1 (hx.2.trans (by norm_num))))
    (isDiscrContEventSet_Icc (by norm_num) Icc_one_two_sub_ti02)
    (fun t ht ↦ by
      rw [arrivalTime_clockOfEvents_Icc_eq_left (by norm_num)
        Icc_one_two_sub_ti02 (by linarith [ht.2])]
      exact EReal.coe_le_coe_iff.mpr ht.2)

theorem continuousPersistence_mem_activePatientInteractions_at_step :
    let i₀ : delayedCounterexampleEI.Ix := ⟨⟨[false], true, (), true⟩, Set.mem_singleton _⟩
    let t' : TimePoint 0 (2 : EReal) :=
      ⟨1, mem_timeInterval_iff.mpr ⟨by norm_num, EReal.coe_le_coe_iff.mpr (by norm_num)⟩⟩
    (continuousPersistenceRunData i₀).startClock t' = (t'.1 : EReal) ∧
      i₀ ∈ activePatientInteractions continuousPersistenceRunData (1 : EReal) true t' := by
  let i₀ : delayedCounterexampleEI.Ix := ⟨⟨[false], true, (), true⟩, Set.mem_singleton _⟩
  let t' : TimePoint 0 (2 : EReal) := ⟨1, mem_ti02 (by norm_num) (by norm_num)⟩
  have hTs : IsDiscrContEventSet 0 (2 : EReal) (Set.Icc 0 1) :=
    isDiscrContEventSet_Icc (by norm_num) (fun _ hx ↦
      mem_ti02 hx.1 (hx.2.trans (by norm_num)))
  have hstart : (continuousPersistenceRunData i₀).startClock t' = (t'.1 : EReal) := by
    dsimp only [continuousPersistenceRunData, mkTwoEntityRunData, mkConstActiveRunData]
    exact (clockOfEvents_eq_self_iff hTs t').mpr ⟨by norm_num, le_rfl⟩
  have harr : (continuousPersistenceRunData i₀).arrivalClock t' = (1 : EReal) := by
    rw [InteractionRunData.arrivalClock_apply]
    dsimp only [continuousPersistenceRunData, mkTwoEntityRunData, mkConstActiveRunData]
    exact arrivalTime_clockOfEvents_Icc_eq_left (by norm_num) Icc_one_two_sub_ti02 (by norm_num)
  exact ⟨hstart, mem_activePatientInteractions_of_continuous_start continuousPersistenceRunData
    (by norm_num) rfl hstart harr.le⟩

/-- Example 3.11(5): Feedback entity-interaction system on `[0, 2]` with `0` = patient `p`,
`1` = neighbor `n₁ ∈ N_i(t')`, `2` = propagator `r`, primary interaction `i : r → p` (`false`),
and feedback interaction `j : p, n₁ →^{r, fb} n₁` (`true`). -/
noncomputable abbrev feedbackEI : EntityInteractionSystem.{0, 0} where
  Entity := Fin 3
  tst := 0
  tend := (2 : EReal)
  tst_lt_tend := EReal.coe_lt_coe_iff.mpr (by norm_num)
  InteractionType := Bool
  interactions := {⟨[2], 2, false, 0⟩, ⟨[0, 1], 2, true, 1⟩}

/-- Example 3.11(5): State system where `p = 0` evolves as `s` on `[0, 2]` and `n₁ = 1` evolves
for `s ≥ 1` proportionally to `x_p(1)` via the feedback interaction `j`. -/
noncomputable abbrev feedbackStateSystem : StateSystem.{0, 0, 0, 0} feedbackEI where
  ProperState := fun _ ↦ ℝ
  Resource := fun _ ↦ Unit
  state := fun e s ↦
    ⟨fun _ ↦ 1, fun _ ↦ (),
      if e = 0 then s.1 else if e = 1 then (if s.1 < 1 then 0 else s.1 - 1) else 0⟩

/-- Example 3.11(5): Run data with `T_i^s = T_i^o = {0}` and `T_j^s = T_j^o = {1}` (`t' = 1`). -/
noncomputable def feedbackRunData :
    ∀ k : feedbackEI.Ix, InteractionRunData feedbackStateSystem k :=
  fun k ↦
    let ts : Set ℝ := if k.1.interactionType = true then {1} else {0}
    have hfin : ts.Finite := by dsimp only [ts]; split_ifs <;> exact Set.finite_singleton _
    have hsub : ts ⊆ timeInterval 0 (2 : EReal) := by
      dsimp only [ts]
      split_ifs <;> exact Set.singleton_subset_iff.mpr (mem_ti02 (by norm_num) (by norm_num))
    { startClock := clockOfEvents 0 (2 : EReal) ts
      ongoingClock := clockOfEvents 0 (2 : EReal) ts
      neighborhood := fun _ ↦ Set.univ
      isClock_start := isClockFunction_of_finite hfin hsub
      isClock_ongoing := isClockFunction_of_finite hfin hsub
      start_le_arrival := fun t hstart ↦ by
        rw [arrivalTime_clockOfEvents_of_finite hfin hsub t, hstart]
      cause_effect := fun _ _ _ _ ↦ by
        simp only [feedbackStateSystem, StateSystem.activation_mk]
        rcases k.2 with h1 | h2
        · rw [h1]; exact ⟨⟨2, by simp, one_ne_zero⟩, one_ne_zero, one_ne_zero, one_ne_zero⟩
        · rw [Set.mem_singleton_iff.mp h2]
          exact ⟨⟨0, by simp, one_ne_zero⟩, one_ne_zero, one_ne_zero, one_ne_zero⟩
      active_subset_neighborhood := fun _ _ _ ↦ Set.mem_univ _
      neighborhood_subset_active := fun _ _ _ ↦ by
        rw [StateSystem.mem_activeEntities_iff]
        refine ⟨⟨⟨[2], 2, false, 0⟩, Set.mem_insert _ _⟩, ?_⟩
        simp only [feedbackStateSystem, StateSystem.activation_mk]
        exact one_ne_zero }

private theorem firstArrival_feedbackRunData_le_one {t : TimePoint 0 (2 : EReal)}
    (hlt1 : firstArrival feedbackRunData t < ⊤) :
    firstArrival feedbackRunData t ≤ (1 : EReal) := by
  let i₀ : feedbackEI.Ix := ⟨⟨[2], 2, false, 0⟩, Set.mem_insert _ _⟩
  let j₀ : feedbackEI.Ix :=
    ⟨⟨[0, 1], 2, true, 1⟩, Set.mem_insert_of_mem _ (Set.mem_singleton _)⟩
  have hT0 : IsDiscrContEventSet 0 (2 : EReal) {0} :=
    isDiscrContEventSet_singleton (mem_ti02 le_rfl (by norm_num))
  have hT1 : IsDiscrContEventSet 0 (2 : EReal) {1} :=
    isDiscrContEventSet_singleton (mem_ti02 (x := 1) (by norm_num) (by norm_num))
  have hcases : t.1 = 0 ∨ t.1 = 1 := by
    by_contra hnot
    push Not at hnot
    have htop := firstArrival_eq_top_of_forall_ne feedbackRunData (fun k hstart ↦ by
      rcases k.2 with hk1 | hk2
      · have hk : k = i₀ := Subtype.ext hk1
        rw [hk] at hstart
        exact hnot.1 (Set.mem_singleton_iff.mp ((clockOfEvents_eq_self_iff hT0 t).mp hstart))
      · have hk : k = j₀ := Subtype.ext (Set.mem_singleton_iff.mp hk2)
        rw [hk] at hstart
        exact hnot.2 (Set.mem_singleton_iff.mp ((clockOfEvents_eq_self_iff hT1 t).mp hstart)))
    exact lt_irrefl (⊤ : EReal) (htop ▸ hlt1)
  rcases hcases with ht0 | ht1
  · have hstart : (feedbackRunData i₀).startClock t = (t.1 : EReal) :=
      (clockOfEvents_eq_self_iff hT0 t).mpr (Set.mem_singleton_iff.mpr ht0)
    have harr : (feedbackRunData i₀).arrivalClock t = (0 : EReal) := by
      rw [InteractionRunData.arrivalClock_apply]
      exact arrivalTime_singleton_of_eq (mem_ti02 le_rfl (by norm_num)) ht0
    exact (firstArrival_le_arrivalClock_of_start _ hstart).trans
      (harr ▸ EReal.coe_le_coe_iff.mpr (by norm_num))
  · have hstart : (feedbackRunData j₀).startClock t = (t.1 : EReal) :=
      (clockOfEvents_eq_self_iff hT1 t).mpr (Set.mem_singleton_iff.mpr ht1)
    have harr : (feedbackRunData j₀).arrivalClock t = (1 : EReal) := by
      rw [InteractionRunData.arrivalClock_apply]
      exact arrivalTime_singleton_of_eq (mem_ti02 (by norm_num) (by norm_num)) ht1
    exact (firstArrival_le_arrivalClock_of_start _ hstart).trans harr.le

/-- Example 3.11(5): Feedback evolution system (`Δ = 1`) where `f_{n₁}` reads `x_p(1)` from
`restrictedNeighState`. -/
noncomputable def feedbackEvolutionSystem : EvolutionSystem.{0, 0, 0, 0, 0} feedbackRunData where
  delta := (1 : EReal)
  delta_nonneg := by norm_num
  SampleSpace := fun _ ↦ Unit
  prob := fun _ ↦ MeasureTheory.Measure.dirac ()
  transition := fun e _ s hist ↦
    let t₁ : TimePoint 0 (2 : EReal) := ⟨1, mem_ti02 (by norm_num) (by norm_num)⟩
    let xp1 : ℝ := match hist t₁ 0 with | some st => st.proper | none => 0
    ⟨fun _ ↦ 1, fun _ ↦ (),
      if e = 0 then s.1 else if e = 1 then (if s.1 < 1 then 0 else (s.1 - 1) * xp1) else 0⟩
  measurable_transition_proper := fun _ _ _ ↦ measurable_const
  evolution_eq := fun p ↦ ⟨(), fun t s hlt1 _ _ _ _ ↦ by
    let j₀ : feedbackEI.Ix :=
      ⟨⟨[0, 1], 2, true, 1⟩, Set.mem_insert_of_mem _ (Set.mem_singleton _)⟩
    let t₁ : TimePoint 0 (2 : EReal) := ⟨1, mem_ti02 (by norm_num) (by norm_num)⟩
    have hp : p = 0 ∨ p = 1 ∨ p = 2 := by fin_cases p <;> simp
    rcases hp with rfl | rfl | rfl
    · rfl
    · dsimp only
      simp only [one_ne_zero, ite_false, ite_true]
      split_ifs with hs
      · rfl
      · push Not at hs
        have harr : (feedbackRunData j₀).arrivalClock t₁ = (t₁.1 : EReal) := by
          rw [InteractionRunData.arrivalClock_apply]
          exact arrivalTime_singleton_of_eq (mem_ti02 (by norm_num) (by norm_num)) rfl
        have hdom : InPatientNeighDomain feedbackRunData 1 s t₁ 0 :=
          (inPatientNeighDomain_iff_of_le hs).mpr
            ⟨t₁, j₀, rfl, harr.symm, Set.mem_univ 0, le_rfl⟩
        rw [restrictedNeighState_apply_of_mem (firstArrival_feedbackRunData_le_one hlt1) hs hdom]
        dsimp only [t₁]
        simp only [ite_true, mul_one]
    · rfl⟩

/-- Example 3.11(5): Complete feedback `InteractionSpace`. -/
noncomputable abbrev feedbackInteractionSpace : InteractionSpace.{0, 0, 0, 0, 0} where
  entities := feedbackEI
  states := feedbackStateSystem
  runData := feedbackRunData
  evolution := feedbackEvolutionSystem

theorem feedbackInteractionSpace_triggered_at_step :
    let j₀ : feedbackEI.Ix :=
      ⟨⟨[0, 1], 2, true, 1⟩, Set.mem_insert_of_mem _ (Set.mem_singleton _)⟩
    let t₁ : TimePoint 0 (2 : EReal) :=
      ⟨1, mem_timeInterval_iff.mpr ⟨by norm_num, EReal.coe_le_coe_iff.mpr (by norm_num)⟩⟩
    (feedbackRunData j₀).startClock t₁ = (t₁.1 : EReal) ∧
      j₀ ∈ activePatientInteractions feedbackRunData (1 : EReal) 1 t₁ ∧
      ∀ s : TimePoint 0 (2 : EReal), (1 : ℝ) ≤ s.1 →
        InPatientNeighDomain feedbackRunData 1 s t₁ 0 := by
  let j₀ : feedbackEI.Ix :=
    ⟨⟨[0, 1], 2, true, 1⟩, Set.mem_insert_of_mem _ (Set.mem_singleton _)⟩
  let t₁ : TimePoint 0 (2 : EReal) := ⟨1, mem_ti02 (by norm_num) (by norm_num)⟩
  have hstart : (feedbackRunData j₀).startClock t₁ = (t₁.1 : EReal) :=
    (clockOfEvents_eq_self_iff
      (isDiscrContEventSet_singleton (mem_ti02 (by norm_num) (by norm_num))) t₁).mpr rfl
  have harr : (feedbackRunData j₀).arrivalClock t₁ = (t₁.1 : EReal) := by
    rw [InteractionRunData.arrivalClock_apply]
    exact arrivalTime_singleton_of_eq (mem_ti02 (by norm_num) (by norm_num)) rfl
  exact ⟨hstart, mem_activePatientInteractions_of_continuous_start feedbackRunData
    (by norm_num) rfl hstart harr.le, fun s hs ↦
      (inPatientNeighDomain_iff_of_le hs).mpr
        ⟨t₁, j₀, rfl, harr.symm, Set.mem_univ 0, le_rfl⟩⟩

end Example311

/-! ### Subsection 3.5.1: Interaction neighborhood history and stochastic clock generation -/

section StochasticClockGeneration

/-- Domain predicate of the interaction neighborhood state `n_i x` up to horizon `u`
(`IS.tex:1512`): there exist `t' ≤ u` with `t' = t_i^a(t')`, `ε ∈ N_i(t')`, and `τ ∈ [t', u]`. -/
def InInteractionNeighDomain {EI : EntityInteractionSystem.{u, v}}
    {S : StateSystem.{u, v, uS, uR} EI} (D : ∀ i : EI.Ix, InteractionRunData S i)
    (i : EI.Ix) (u τ : EI.Time) (ε : EI.Entity) : Prop :=
  ∃ t' : EI.Time, t'.1 ≤ u.1 ∧ (t'.1 : EReal) = (D i).arrivalClock t' ∧
    ε ∈ (D i).neighborhood t' ∧ t'.1 ≤ τ.1 ∧ τ.1 ≤ u.1

theorem inInteractionNeighDomain_def {EI : EntityInteractionSystem.{u, v}}
    {S : StateSystem.{u, v, uS, uR} EI} (D : ∀ i : EI.Ix, InteractionRunData S i)
    (i : EI.Ix) (u τ : EI.Time) (ε : EI.Entity) :
    InInteractionNeighDomain D i u τ ε =
      (∃ t' : EI.Time, t'.1 ≤ u.1 ∧ (t'.1 : EReal) = (D i).arrivalClock t' ∧
        ε ∈ (D i).neighborhood t' ∧ t'.1 ≤ τ.1 ∧ τ.1 ≤ u.1) := by
  rfl

theorem inInteractionNeighDomain_iff_of_le {EI : EntityInteractionSystem.{u, v}}
    {S : StateSystem.{u, v, uS, uR} EI} {D : ∀ i : EI.Ix, InteractionRunData S i}
    {i : EI.Ix} {u τ : EI.Time} {ε : EI.Entity} (hτu : τ.1 ≤ u.1) :
    InInteractionNeighDomain D i u τ ε ↔
      ∃ t' : EI.Time, (t'.1 : EReal) = (D i).arrivalClock t' ∧
        ε ∈ (D i).neighborhood t' ∧ t'.1 ≤ τ.1 :=
  ⟨fun ⟨t', _, harr, hmem, ht'τ, _⟩ ↦ ⟨t', harr, hmem, ht'τ⟩,
    fun ⟨t', harr, hmem, ht'τ⟩ ↦ ⟨t', ht'τ.trans hτu, harr, hmem, ht'τ, hτu⟩⟩

/-- Relation between patient neighborhood domain `n_p x` and interaction neighborhood domains
`n_i x` for `τ ≤ u`. -/
theorem inPatientNeighDomain_iff_exists_inInteractionNeighDomain
    {EI : EntityInteractionSystem.{u, v}} {S : StateSystem.{u, v, uS, uR} EI}
    (D : ∀ i : EI.Ix, InteractionRunData S i) (p : EI.Entity) {u τ : EI.Time} (hτu : τ.1 ≤ u.1)
    (ε : EI.Entity) :
    InPatientNeighDomain D p u τ ε ↔
      ∃ i : EI.Ix, i.1.patient = p ∧ InInteractionNeighDomain D i u τ ε := by
  rw [inPatientNeighDomain_iff_of_le hτu]
  simp only [inInteractionNeighDomain_iff_of_le hτu]
  exact ⟨fun ⟨t', i, hp, harr, hmem, ht'τ⟩ ↦ ⟨i, hp, t', harr, hmem, ht'τ⟩,
    fun ⟨i, hp, t', harr, hmem, ht'τ⟩ ↦ ⟨t', i, hp, harr, hmem, ht'τ⟩⟩

/-- State of the neighborhood `n_i x` of interaction `i` up to horizon `u` (`IS.tex:1512-1513`). -/
noncomputable def interactionNeighState {EI : EntityInteractionSystem.{u, v}}
    {S : StateSystem.{u, v, uS, uR} EI} (D : ∀ i : EI.Ix, InteractionRunData S i)
    (i : EI.Ix) (u : EI.Time) : PartialHistory S :=
  fun τ ε ↦ by
    classical
    exact if InInteractionNeighDomain D i u τ ε then some (S.state ε τ) else none

theorem interactionNeighState_def {EI : EntityInteractionSystem.{u, v}}
    {S : StateSystem.{u, v, uS, uR} EI} (D : ∀ i : EI.Ix, InteractionRunData S i)
    (i : EI.Ix) (u : EI.Time) :
    interactionNeighState D i u = fun τ ε ↦ by
      classical
      exact if InInteractionNeighDomain D i u τ ε then some (S.state ε τ) else none := by
  rfl

@[simp]
theorem interactionNeighState_apply_of_mem {EI : EntityInteractionSystem.{u, v}}
    {S : StateSystem.{u, v, uS, uR} EI} {D : ∀ i : EI.Ix, InteractionRunData S i}
    {i : EI.Ix} {u τ : EI.Time} {ε : EI.Entity} (h : InInteractionNeighDomain D i u τ ε) :
    interactionNeighState D i u τ ε = some (S.state ε τ) := by
  dsimp only [interactionNeighState]
  split_ifs
  rfl

@[simp]
theorem interactionNeighState_apply_of_not_mem {EI : EntityInteractionSystem.{u, v}}
    {S : StateSystem.{u, v, uS, uR} EI} {D : ∀ i : EI.Ix, InteractionRunData S i}
    {i : EI.Ix} {u τ : EI.Time} {ε : EI.Entity} (h : ¬ InInteractionNeighDomain D i u τ ε) :
    interactionNeighState D i u τ ε = none := by
  dsimp only [interactionNeighState]
  split_ifs
  rfl

/-- Subsec. 3.5.1 discrete sample extraction: any single instant `t_j ∈ [t, t_end]` generates a
valid discrete/continuous event set `{t_j}` and clock function attaining `t_j` at `t`. -/
theorem isDiscrContEventSet_singleton_of_mem_future {tst : ℝ} {tend : EReal}
    {t : TimePoint tst tend} {tj : ℝ} (htj : tj ∈ timeInterval t.1 tend) :
    IsDiscrContEventSet tst tend {tj} := by
  rcases mem_timeInterval_iff.mp htj with ⟨ht_le, h_end⟩
  exact isDiscrContEventSet_singleton
    (mem_timeInterval_iff.mpr ⟨(mem_timeInterval_iff.mp t.2).1.trans ht_le, h_end⟩)

theorem isClockFunction_singleton_of_mem_future {tst : ℝ} {tend : EReal}
    {t : TimePoint tst tend} {tj : ℝ} (htj : tj ∈ timeInterval t.1 tend) :
    IsClockFunction tst tend (clockOfEvents tst tend {tj}) :=
  (isDiscrContEventSet_singleton_of_mem_future htj).isClockFunction

theorem clockOfEvents_singleton_at_base {tst : ℝ} {tend : EReal}
    {t : TimePoint tst tend} {tj : ℝ} (htj : tj ∈ timeInterval t.1 tend) :
    clockOfEvents tst tend {tj} t = (tj : EReal) := by
  rw [clockOfEvents_apply]
  refine le_antisymm (sInf_le ⟨tj, Set.mem_singleton tj, (mem_timeInterval_iff.mp htj).1, rfl⟩)
    (le_sInf ?_)
  rintro y ⟨s, hs, _, rfl⟩
  rw [Set.mem_singleton_iff.mp hs]

/-- Subsec. 3.5.1 continuous sample extraction: any pair `(t₁, t₂)` in `[t, t_end]` with `t₁ < t₂`
generates a valid discrete/continuous event set `[t₁, t₂]` and clock function satisfying
`τ(t') = t'` for all `t' ∈ [t₁, t₂]`. -/
theorem isDiscrContEventSet_Icc_of_mem_future {tst : ℝ} {tend : EReal}
    {t : TimePoint tst tend} {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ timeInterval t.1 tend) (ht₂ : t₂ ∈ timeInterval t.1 tend) (hlt : t₁ < t₂) :
    IsDiscrContEventSet tst tend (Set.Icc t₁ t₂) :=
  isDiscrContEventSet_Icc hlt fun _ hu ↦ mem_timeInterval_iff.mpr
    ⟨(mem_timeInterval_iff.mp t.2).1.trans ((mem_timeInterval_iff.mp ht₁).1.trans hu.1),
      (EReal.coe_le_coe_iff.mpr hu.2).trans (mem_timeInterval_iff.mp ht₂).2⟩

theorem isClockFunction_Icc_of_mem_future {tst : ℝ} {tend : EReal}
    {t : TimePoint tst tend} {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ timeInterval t.1 tend) (ht₂ : t₂ ∈ timeInterval t.1 tend) (hlt : t₁ < t₂) :
    IsClockFunction tst tend (clockOfEvents tst tend (Set.Icc t₁ t₂)) :=
  (isDiscrContEventSet_Icc_of_mem_future ht₁ ht₂ hlt).isClockFunction

theorem clockOfEvents_Icc_eq_self_on {tst : ℝ} {tend : EReal}
    {t : TimePoint tst tend} {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ timeInterval t.1 tend) (ht₂ : t₂ ∈ timeInterval t.1 tend) (hlt : t₁ < t₂)
    {t' : TimePoint tst tend} (ht' : t'.1 ∈ Set.Icc t₁ t₂) :
    clockOfEvents tst tend (Set.Icc t₁ t₂) t' = (t'.1 : EReal) :=
  (clockOfEvents_eq_self_iff (isDiscrContEventSet_Icc_of_mem_future ht₁ ht₂ hlt) t').mpr ht'

/-- Event set induced by a stochastic sample `ξ(ω)` in `[t, t_end]`. -/
def extractedEventSet {tst : ℝ} {tend : EReal} {t : TimePoint tst tend}
    (sample : {tj : ℝ // tj ∈ timeInterval t.1 tend} ⊕
      {p : ℝ × ℝ // p.1 ∈ timeInterval t.1 tend ∧ p.2 ∈ timeInterval t.1 tend ∧ p.1 < p.2}) :
    Set ℝ :=
  match sample with
  | Sum.inl tj => {tj.1}
  | Sum.inr ivl => Set.Icc ivl.1.1 ivl.1.2

@[simp]
theorem extractedEventSet_inl {tst : ℝ} {tend : EReal} {t : TimePoint tst tend}
    (tj : {tj : ℝ // tj ∈ timeInterval t.1 tend}) :
    extractedEventSet (Sum.inl tj) = {tj.1} := by
  rfl

@[simp]
theorem extractedEventSet_inr {tst : ℝ} {tend : EReal} {t : TimePoint tst tend}
    (ivl : {p : ℝ × ℝ // p.1 ∈ timeInterval t.1 tend ∧
      p.2 ∈ timeInterval t.1 tend ∧ p.1 < p.2}) :
    extractedEventSet (Sum.inr ivl) = Set.Icc ivl.1.1 ivl.1.2 := by
  rfl

/-- Clock function induced by a stochastic sample `ξ(ω)` in `[t, t_end]`. -/
noncomputable def extractedClock {tst : ℝ} {tend : EReal} {t : TimePoint tst tend}
    (sample : {tj : ℝ // tj ∈ timeInterval t.1 tend} ⊕
      {p : ℝ × ℝ // p.1 ∈ timeInterval t.1 tend ∧ p.2 ∈ timeInterval t.1 tend ∧ p.1 < p.2}) :
    TimePoint tst tend → EReal :=
  clockOfEvents tst tend (extractedEventSet sample)

theorem extractedClock_def {tst : ℝ} {tend : EReal} {t : TimePoint tst tend}
    (sample : {tj : ℝ // tj ∈ timeInterval t.1 tend} ⊕
      {p : ℝ × ℝ // p.1 ∈ timeInterval t.1 tend ∧ p.2 ∈ timeInterval t.1 tend ∧ p.1 < p.2}) :
    extractedClock sample = clockOfEvents tst tend (extractedEventSet sample) := by
  rfl

/-- Subsec. 3.5.1 sample-path validity: for any sample space `Ω` and random sample
extraction `ξ`, every sample path `ω : Ω` produces valid event sets and clock functions. -/
theorem isDiscrContEventSet_extractedEventSet {Ω : Type*}
    {tst : ℝ} {tend : EReal} {t : TimePoint tst tend}
    (ξ : Ω → {tj : ℝ // tj ∈ timeInterval t.1 tend} ⊕
      {p : ℝ × ℝ // p.1 ∈ timeInterval t.1 tend ∧ p.2 ∈ timeInterval t.1 tend ∧ p.1 < p.2})
    (ω : Ω) :
    IsDiscrContEventSet tst tend (extractedEventSet (ξ ω)) := by
  match h : ξ ω with
  | Sum.inl tj => exact isDiscrContEventSet_singleton_of_mem_future tj.2
  | Sum.inr ivl => exact isDiscrContEventSet_Icc_of_mem_future ivl.2.1 ivl.2.2.1 ivl.2.2.2

theorem isClockFunction_extractedClock {Ω : Type*}
    {tst : ℝ} {tend : EReal} {t : TimePoint tst tend}
    (ξ : Ω → {tj : ℝ // tj ∈ timeInterval t.1 tend} ⊕
      {p : ℝ × ℝ // p.1 ∈ timeInterval t.1 tend ∧ p.2 ∈ timeInterval t.1 tend ∧ p.1 < p.2})
    (ω : Ω) :
    IsClockFunction tst tend (extractedClock (ξ ω)) :=
  (isDiscrContEventSet_extractedEventSet ξ ω).isClockFunction

/-- Subsec. 3.5.1 step 5: when the ongoing event set is extracted on `[t_a, t_end]` (with
`t_s ≤ t_a`), the resulting arrival time at `t_s` equals `t_a`, automatically satisfying `(SA)`. -/
theorem arrivalTime_extractedClock_ongoing_eq {tst : ℝ} {tend : EReal}
    {ts ta : TimePoint tst tend} (hsta : ts.1 ≤ ta.1)
    (sample : Unit ⊕ {t₂ : ℝ // t₂ ∈ timeInterval ta.1 tend ∧ ta.1 < t₂}) :
    arrivalTime (clockOfEvents tst tend
      (match sample with
        | Sum.inl () => {ta.1}
        | Sum.inr t₂ => Set.Icc ta.1 t₂.1)) ts = (ta.1 : EReal) := by
  have hta_mem : ta.1 ∈ timeInterval ts.1 tend :=
    mem_timeInterval_iff.mpr ⟨hsta, (mem_timeInterval_iff.mp ta.2).2⟩
  rcases sample with ⟨⟩ | ⟨t₂, ht₂, hlt⟩
  · rw [arrivalTime_clockOfEvents_of_finite (Set.finite_singleton ta.1)
      (Set.singleton_subset_iff.mpr ta.2) ts]
    exact clockOfEvents_singleton_at_base hta_mem
  · have ht₂_mem : t₂ ∈ timeInterval ts.1 tend :=
      mem_timeInterval_iff.mpr ⟨hsta.trans (mem_timeInterval_iff.mp ht₂).1,
        (mem_timeInterval_iff.mp ht₂).2⟩
    exact arrivalTime_clockOfEvents_Icc_eq_left hlt
      (isDiscrContEventSet_Icc_of_mem_future hta_mem ht₂_mem hlt).subset_timeInterval
      (hsta.trans hlt.le)

end StochasticClockGeneration

end Papers.arxiv_2407_02175
