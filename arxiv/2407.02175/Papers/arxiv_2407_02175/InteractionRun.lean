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

/-!
# Interaction Run Data, Theorem 3.9, and Simultaneous Vector Interactions

This module formalizes Subsections 3.4 and 3.4.1 of Paolo Giordano's *Interaction spaces:
towards a universal mathematical theory of complex systems* (`arXiv:2407.02175v1`, under standard
Lean axioms):

1. Concrete evaluations of `clockOfEvents` and `arrivalTime` on singletons, two-point sets,
   closed intervals `[a, b]`, and shifted natural lattices `{t_st + n | n ∈ ℕ}`.
2. The delayed-interaction example (`IS.tex`, lines 1300-1312) on `[0, 2]` and `[0, 4]` with
   full `EntityInteractionSystem`, `StateSystem`, and `InteractionRunData` witnesses.
3. Theorem 3.9 (`thm:startArrNeigh`, lines 1320-1339), including counterexamples on compact
   `[0, 2]` and `[0, +∞)` and sharp repairs for parts (i) and (iv), alongside parts (ii)-(iii).
4. Subsection 3.4.1 (`subsec:Simultaneous-interactions`, lines 1342-1373): simultaneous
   interactions `AreSimultaneous`, pair and same-patient vector interactions on `E ⊕ (E × E)`
   with product resources `R_i × R_j`, active-agent compatibility and disjoint-agent vanishing
   witness, zero-resource preservation, and finite `Fin h` tuple extensions.

## Main declarations

- `Papers.arxiv_2407_02175.natRange`,
  `Papers.arxiv_2407_02175.clockOfEvents_singleton`,
  `Papers.arxiv_2407_02175.clockOfEvents_pair`,
  `Papers.arxiv_2407_02175.clockOfEvents_Icc`,
  `Papers.arxiv_2407_02175.clockOfEvents_natShift`,
  `Papers.arxiv_2407_02175.arrivalTime_singleton`,
  `Papers.arxiv_2407_02175.arrivalTime_Icc`,
  `Papers.arxiv_2407_02175.arrivalTime_natShift`
- `Papers.arxiv_2407_02175.delayedRunData2`,
  `Papers.arxiv_2407_02175.delayedRunData4`,
  `Papers.arxiv_2407_02175.delayed_not_isClockFunction_arrivalClock`
- `Papers.arxiv_2407_02175.compactInfiniteEventSet`,
  `Papers.arxiv_2407_02175.infinite_range_arrivalTime_compact`,
  `Papers.arxiv_2407_02175.infinite_range_arrivalTime_natRange`,
  `Papers.arxiv_2407_02175.InteractionRunData.finite_range_arrivalClock_of_finite_components`,
  `Papers.arxiv_2407_02175.InteractionRunData.arrivalClock_le_ongoingClock`,
  `Papers.arxiv_2407_02175.InteractionRunData.startArrival_properties`,
  `Papers.arxiv_2407_02175.InteractionRunData.exists_start_le_of_mem_eventSet`,
  `Papers.arxiv_2407_02175.InteractionRunData.exists_start_of_nonempty_eventSet`
- `Papers.arxiv_2407_02175.AreSimultaneous`,
  `Papers.arxiv_2407_02175.vectorIx`,
  `Papers.arxiv_2407_02175.samePatientVectorIx`,
  `Papers.arxiv_2407_02175.AreAgentCompatible`,
  `Papers.arxiv_2407_02175.vectorIx_runData`,
  `Papers.arxiv_2407_02175.samePatientVectorIx_runData`,
  `Papers.arxiv_2407_02175.tupleVectorIx`,
  `Papers.arxiv_2407_02175.tupleVectorIx_runData`

## Source correspondence

- `IS.tex`, Def. `\label{def:dataInt}` and delayed example (lines 1252-1312)
- `IS.tex`, Thm. `\label{thm:startArrNeigh}` (lines 1320-1339)
- `IS.tex`, Subsec. `\label{subsec:Simultaneous-interactions}` (lines 1342-1373)
-/

public section

namespace Papers.arxiv_2407_02175

universe u v uS uR

private theorem ereal_cases (x : EReal) :
    x = ⊥ ∨ x = ⊤ ∨ ∃ u : ℝ, x = (u : EReal) := by
  induction x using EReal.rec with
  | bot => exact Or.inl rfl
  | top => exact Or.inr (Or.inl rfl)
  | coe u => exact Or.inr (Or.inr ⟨u, rfl⟩)

/-! ### Concrete clock and arrival-time evaluations -/

section ConcreteEvaluations

/-- The natural-number event set `{n : ℝ | n ∈ ℕ} ⊆ [0, +∞)`. -/
def natRange : Set ℝ :=
  Set.range (fun n : ℕ ↦ (n : ℝ))

theorem natRange_def : natRange = Set.range (fun n : ℕ ↦ (n : ℝ)) := by rfl

@[simp]
theorem mem_natRange_iff {x : ℝ} : x ∈ natRange ↔ ∃ n : ℕ, (n : ℝ) = x := by rfl

theorem isDiscrContEventSet_natRange : IsDiscrContEventSet 0 ⊤ natRange := by
  rw [natRange_def]; exact isDiscrContEventSet_nat_top

/-- Exact evaluation of `clockOfEvents` on a singleton `{a}`. -/
theorem clockOfEvents_singleton {tst : ℝ} {tend : EReal} (a : ℝ) (t : TimePoint tst tend) :
    clockOfEvents tst tend {a} t = if t.1 ≤ a then (a : EReal) else ⊤ := by
  split_ifs with hta
  · obtain ⟨m, hm, _, _, hclk⟩ :=
      clockOfEvents_attained_of_isClosed isClosed_singleton t ⟨a, Set.mem_singleton a, hta⟩
    rw [Set.mem_singleton_iff.mp hm] at hclk; exact hclk
  · push Not at hta
    exact clockOfEvents_eq_top_of_empty fun s hs ↦ (Set.mem_singleton_iff.mp hs) ▸ hta

/-- Exact evaluation of `clockOfEvents` on a two-point set `{a, b}` with `a ≤ b`. -/
theorem clockOfEvents_pair {tst : ℝ} {tend : EReal} {a b : ℝ} (hab : a ≤ b)
    (t : TimePoint tst tend) :
    clockOfEvents tst tend {a, b} t =
      if t.1 ≤ a then (a : EReal) else if t.1 ≤ b then (b : EReal) else ⊤ := by
  have hclosed : IsClosed ({a, b} : Set ℝ) := isClosed_singleton.union isClosed_singleton
  split_ifs with hta htb
  · obtain ⟨m, hm, _, hmin, hclk⟩ :=
      clockOfEvents_attained_of_isClosed hclosed t ⟨a, Set.mem_insert a {b}, hta⟩
    have ham : a ≤ m := by
      rcases Set.mem_insert_iff.mp hm with rfl | hmb
      · exact le_rfl
      · exact (Set.mem_singleton_iff.mp hmb) ▸ hab
    rw [hclk, le_antisymm (hmin a (Set.mem_insert a {b}) hta) ham]
  · push Not at hta
    obtain ⟨m, hm, htm, hmin, hclk⟩ := clockOfEvents_attained_of_isClosed hclosed t
      ⟨b, Set.mem_insert_of_mem a (Set.mem_singleton b), htb⟩
    have hbm : b ≤ m := by
      rcases Set.mem_insert_iff.mp hm with rfl | hmb
      · exact False.elim (hta.not_ge htm)
      · exact (Set.mem_singleton_iff.mp hmb).ge
    rw [hclk, le_antisymm (hmin b (Set.mem_insert_of_mem a (Set.mem_singleton b)) htb) hbm]
  · push Not at hta htb
    refine clockOfEvents_eq_top_of_empty fun s hs ↦ ?_
    rcases Set.mem_insert_iff.mp hs with rfl | hsb
    · exact hta
    · exact (Set.mem_singleton_iff.mp hsb) ▸ htb

/-- Exact evaluation of `clockOfEvents` on a closed interval `[a, b]` with `a ≤ b`. -/
theorem clockOfEvents_Icc {tst : ℝ} {tend : EReal} {a b : ℝ} (hab : a ≤ b)
    (t : TimePoint tst tend) :
    clockOfEvents tst tend (Set.Icc a b) t =
      if t.1 ≤ a then (a : EReal) else if t.1 ≤ b then (t.1 : EReal) else ⊤ := by
  split_ifs with hta htb
  · obtain ⟨m, hm, _, hmin, hclk⟩ :=
      clockOfEvents_attained_of_isClosed isClosed_Icc t ⟨a, ⟨le_rfl, hab⟩, hta⟩
    rw [hclk, le_antisymm (hmin a ⟨le_rfl, hab⟩ hta) hm.1]
  · push Not at hta
    exact (clockOfEvents_eq_self_iff_of_isClosed isClosed_Icc t).mpr ⟨hta.le, htb⟩
  · push Not at hta htb
    exact clockOfEvents_eq_top_of_empty fun _ hs ↦ hs.2.trans_lt htb

/-- Exact evaluation of `clockOfEvents` on the shifted natural lattice `{t_st + n | n ∈ ℕ}`. -/
theorem clockOfEvents_natShift (tst : ℝ) (t : TimePoint tst ⊤) :
    clockOfEvents tst ⊤ (Set.range (fun n : ℕ ↦ tst + (n : ℝ))) t =
      ((tst + (Nat.ceil (t.1 - tst) : ℝ) : ℝ) : EReal) := by
  have hclosed := (isDiscrContEventSet_natShift tst).isClosed
  have hceil : t.1 ≤ tst + (Nat.ceil (t.1 - tst) : ℝ) := by linarith [Nat.le_ceil (t.1 - tst)]
  obtain ⟨m, ⟨k, rfl⟩, _, hmin, hclk⟩ :=
    clockOfEvents_attained_of_isClosed hclosed t ⟨_, ⟨Nat.ceil (t.1 - tst), rfl⟩, hceil⟩
  dsimp only at hmin hclk
  have hle1 : tst + (k : ℝ) ≤ tst + (Nat.ceil (t.1 - tst) : ℝ) :=
    hmin _ ⟨Nat.ceil (t.1 - tst), rfl⟩ hceil
  have hle2 : (Nat.ceil (t.1 - tst) : ℝ) ≤ (k : ℝ) :=
    Nat.cast_le.mpr (Nat.ceil_le.mpr (by linarith))
  rw [hclk, le_antisymm hle1 (by linarith)]

theorem clockOfEvents_natRange (t : TimePoint 0 ⊤) :
    clockOfEvents 0 ⊤ natRange t = (((Nat.ceil t.1 : ℝ)) : EReal) := by
  rw [natRange_def]
  have h := clockOfEvents_natShift 0 t
  simpa only [zero_add, sub_zero] using h

/-- Exact evaluation of `arrivalTime` for a singleton event set `{a} ⊆ [t_st, t_end]`. -/
theorem arrivalTime_singleton {tst : ℝ} {tend : EReal} {a : ℝ}
    (ha : a ∈ timeInterval tst tend) (t : TimePoint tst tend) :
    arrivalTime (clockOfEvents tst tend {a}) t = if t.1 ≤ a then (a : EReal) else ⊤ := by
  by_cases hta : t.1 ≤ a
  · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hta))]
    have hclk : clockOfEvents tst tend {a} t = (a : EReal) := by
      rw [clockOfEvents_singleton, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hta))]
    have hcomp : connectedComponentIn ({a} : Set ℝ) a = {a} :=
      Set.Subset.antisymm (connectedComponentIn_subset _ _)
        (Set.singleton_subset_iff.mpr (mem_connectedComponentIn rfl))
    rw [arrivalTime_of_coe hclk, clockEventSet_clockOfEvents (isDiscrContEventSet_singleton ha),
      hcomp, csInf_singleton]
  · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hta h))]
    have hclk : clockOfEvents tst tend {a} t = ⊤ := by
      rw [clockOfEvents_singleton, ite_eq_right_iff.mpr (fun h ↦ False.elim (hta h))]
    exact arrivalTime_of_eq_top hclk

private theorem connectedComponentIn_Icc {a b u : ℝ} (_hab : a ≤ b) (hu : u ∈ Set.Icc a b) :
    connectedComponentIn (Set.Icc a b) u = Set.Icc a b :=
  Set.Subset.antisymm (connectedComponentIn_subset _ _)
    ((isPreconnected_Icc (a := a) (b := b)).subset_connectedComponentIn hu Set.Subset.rfl)

/-- Exact evaluation of `arrivalTime` for a continuous event interval `[a, b]` (`a < b`). -/
theorem arrivalTime_Icc {tst : ℝ} {tend : EReal} {a b : ℝ} (hab : a < b)
    (hsub : Set.Icc a b ⊆ timeInterval tst tend) (t : TimePoint tst tend) :
    arrivalTime (clockOfEvents tst tend (Set.Icc a b)) t =
      if t.1 ≤ b then (a : EReal) else ⊤ := by
  by_cases htb : t.1 ≤ b
  · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h htb))]
    have hT := isDiscrContEventSet_Icc hab hsub
    by_cases hta : t.1 ≤ a
    · have hclk : clockOfEvents tst tend (Set.Icc a b) t = (a : EReal) := by
        rw [clockOfEvents_Icc hab.le, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hta))]
      rw [arrivalTime_of_coe hclk, clockEventSet_clockOfEvents hT,
        connectedComponentIn_Icc hab.le ⟨le_rfl, hab.le⟩, csInf_Icc hab.le]
    · have hclk : clockOfEvents tst tend (Set.Icc a b) t = (t.1 : EReal) := by
        rw [clockOfEvents_Icc hab.le, ite_eq_right_iff.mpr (fun h ↦ False.elim (hta h)),
          ite_eq_left_iff.mpr (fun h ↦ False.elim (h htb))]
      rw [arrivalTime_of_coe hclk, clockEventSet_clockOfEvents hT,
        connectedComponentIn_Icc hab.le ⟨(lt_of_not_ge hta).le, htb⟩, csInf_Icc hab.le]
  · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (htb h))]
    have hclk : clockOfEvents tst tend (Set.Icc a b) t = ⊤ := by
      rw [clockOfEvents_Icc hab.le]
      by_cases hta : t.1 ≤ a
      · exact False.elim (htb (hta.trans hab.le))
      · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hta h)),
          ite_eq_right_iff.mpr (fun h ↦ False.elim (htb h))]
    exact arrivalTime_of_eq_top hclk

private theorem connectedComponentIn_natShift (tst : ℝ) (n : ℕ) :
    connectedComponentIn (Set.range (fun k : ℕ ↦ tst + (k : ℝ))) (tst + (n : ℝ)) =
      {tst + (n : ℝ)} := by
  apply Set.Subset.antisymm _
    (Set.singleton_subset_iff.mpr (mem_connectedComponentIn (Set.mem_range.mpr ⟨n, rfl⟩)))
  intro x hx; rw [Set.mem_singleton_iff]; by_contra hne
  have hsub : Set.uIcc x (tst + (n : ℝ)) ⊆ Set.range (fun k : ℕ ↦ tst + (k : ℝ)) :=
    (isPreconnected_connectedComponentIn.ordConnected.uIcc_subset hx
      (mem_connectedComponentIn (Set.mem_range.mpr ⟨n, rfl⟩))).trans
      (connectedComponentIn_subset _ _)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · set d : ℝ := min (1 / 2) ((tst + (n : ℝ) - x) / 2)
    have hd0 : 0 < d := lt_min (by norm_num) (by linarith)
    have hd1 : d ≤ 1 / 2 := min_le_left _ _
    have hdx : d < tst + (n : ℝ) - x := (min_le_right _ _).trans_lt (by linarith)
    have hy : tst + (n : ℝ) - d ∈ Set.uIcc x (tst + (n : ℝ)) := by
      rw [Set.uIcc_of_le hlt.le]; exact ⟨by linarith, by linarith⟩
    rcases hsub hy with ⟨k, hk⟩; dsimp only at hk
    have hk_lt_real : (k : ℝ) < (n : ℝ) := by linarith
    have hk_lt_real2 : (n : ℝ) < ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hk1 : k < n := Nat.cast_lt.mp hk_lt_real
    have hk2 : n < k + 1 := Nat.cast_lt.mp hk_lt_real2
    omega
  · set d : ℝ := min (1 / 2) ((x - (tst + (n : ℝ))) / 2)
    have hd0 : 0 < d := lt_min (by norm_num) (by linarith)
    have hd1 : d ≤ 1 / 2 := min_le_left _ _
    have hdx : d < x - (tst + (n : ℝ)) := (min_le_right _ _).trans_lt (by linarith)
    have hy : tst + (n : ℝ) + d ∈ Set.uIcc x (tst + (n : ℝ)) := by
      rw [Set.uIcc_of_ge hgt.le]; exact ⟨by linarith, by linarith⟩
    rcases hsub hy with ⟨k, hk⟩; dsimp only at hk
    have hk_lt_real : (n : ℝ) < (k : ℝ) := by linarith
    have hk_lt_real2 : (k : ℝ) < ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hk1 : n < k := Nat.cast_lt.mp hk_lt_real
    have hk2 : k < n + 1 := Nat.cast_lt.mp hk_lt_real2
    omega

/-- Exact evaluation of `arrivalTime` on the shifted natural lattice `{t_st + n | n ∈ ℕ}`. -/
theorem arrivalTime_natShift (tst : ℝ) (t : TimePoint tst ⊤) :
    arrivalTime (clockOfEvents tst ⊤ (Set.range (fun n : ℕ ↦ tst + (n : ℝ)))) t =
      ((tst + (Nat.ceil (t.1 - tst) : ℝ) : ℝ) : EReal) := by
  rw [arrivalTime_of_coe (clockOfEvents_natShift tst t),
    clockEventSet_clockOfEvents (isDiscrContEventSet_natShift tst),
    connectedComponentIn_natShift tst (Nat.ceil (t.1 - tst)), csInf_singleton]

theorem arrivalTime_natRange (t : TimePoint 0 ⊤) :
    arrivalTime (clockOfEvents 0 ⊤ natRange) t = (((Nat.ceil t.1 : ℝ)) : EReal) := by
  rw [natRange_def]
  have h := arrivalTime_natShift 0 t
  simpa only [zero_add, sub_zero] using h

end ConcreteEvaluations

/-! ### Delayed-interaction example (`IS.tex`, lines 1300-1312) -/

section DelayedExample

private def activeStateSystem (EI : EntityInteractionSystem.{u, v}) :
    StateSystem.{u, v, 0, 0} EI where
  ProperState := fun _ ↦ PUnit
  Resource := fun _ ↦ PUnit
  state := fun _ _ ↦
    { activation := fun _ ↦ 1
      propagatorGoods := fun _ ↦ PUnit.unit
      proper := PUnit.unit }

private theorem activeStateSystem_activation (EI : EntityInteractionSystem.{u, v})
    (i : EI.Ix) (e : EI.Entity) (t : EI.Time) :
    (activeStateSystem EI).activation i e t = 1 := by
  rw [StateSystem.activation_def]; rfl

private noncomputable def mkActiveRunData {EI : EntityInteractionSystem.{u, v}} (i : EI.Ix)
    (ha : ∃ a, a ∈ i.1.agents) {Ts To : Set ℝ}
    (hTs : IsDiscrContEventSet EI.tst EI.tend Ts)
    (hTo : IsDiscrContEventSet EI.tst EI.tend To)
    (hSA : ∀ t : EI.Time, t.1 ∈ Ts →
      (t.1 : EReal) ≤ arrivalTime (clockOfEvents EI.tst EI.tend To) t) :
    InteractionRunData (activeStateSystem EI) i where
  startClock := clockOfEvents EI.tst EI.tend Ts
  ongoingClock := clockOfEvents EI.tst EI.tend To
  neighborhood := fun _ ↦ Set.univ
  isClock_start := hTs.isClockFunction
  isClock_ongoing := hTo.isClockFunction
  start_le_arrival := fun t ht ↦ ht ▸ hSA t ((clockOfEvents_eq_self_iff hTs t).mp ht)
  cause_effect := fun _ _ _ _ ↦ by
    rcases ha with ⟨a, ha_mem⟩
    simp only [activeStateSystem_activation]
    exact ⟨⟨a, ha_mem, one_ne_zero⟩, one_ne_zero, one_ne_zero, one_ne_zero⟩
  active_subset_neighborhood := fun _ _ _ ↦ Set.mem_univ _
  neighborhood_subset_active := fun _ _ _ ↦
    StateSystem.mem_activeEntities_iff.mpr
      ⟨i, by rw [activeStateSystem_activation]; exact one_ne_zero⟩

theorem mem_timeInterval_coe {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    a ∈ timeInterval 0 ((b : ℝ) : EReal) :=
  mem_timeInterval_iff.mpr ⟨ha, EReal.coe_le_coe_iff.mpr hab⟩

/-- Three-entity interaction system on `[0, 2]` with agent `0`, propagator `1`, patient `2`. -/
noncomputable abbrev delayedEI2 : EntityInteractionSystem.{0, 0} where
  Entity := Fin 3
  tst := 0
  tend := ((2 : ℝ) : EReal)
  tst_lt_tend := EReal.coe_lt_coe_iff.mpr (by norm_num)
  InteractionType := PUnit
  interactions := {⟨[0], 1, PUnit.unit, 2⟩}

/-- Unique interaction of `delayedEI2`. -/
noncomputable def delayedIx2 : delayedEI2.Ix := ⟨⟨[0], 1, PUnit.unit, 2⟩, Set.mem_singleton _⟩

/-- Constantly active state system on `delayedEI2`. -/
noncomputable def delayedState2 : StateSystem.{0, 0, 0, 0} delayedEI2 :=
  activeStateSystem delayedEI2

/-- Three-entity interaction system on `[0, 4]` for the re-starting delayed example. -/
noncomputable abbrev delayedEI4 : EntityInteractionSystem.{0, 0} where
  Entity := Fin 3
  tst := 0
  tend := ((4 : ℝ) : EReal)
  tst_lt_tend := EReal.coe_lt_coe_iff.mpr (by norm_num)
  InteractionType := PUnit
  interactions := {⟨[0], 1, PUnit.unit, 2⟩}

/-- Unique interaction of `delayedEI4`. -/
noncomputable def delayedIx4 : delayedEI4.Ix := ⟨⟨[0], 1, PUnit.unit, 2⟩, Set.mem_singleton _⟩

/-- Constantly active state system on `delayedEI4`. -/
noncomputable def delayedState4 : StateSystem.{0, 0, 0, 0} delayedEI4 :=
  activeStateSystem delayedEI4

private theorem Icc_one_two_sub_two :
    Set.Icc (1 : ℝ) 2 ⊆ timeInterval 0 ((2 : ℝ) : EReal) :=
  fun _ hx ↦ mem_timeInterval_coe (by linarith [hx.1]) hx.2

private theorem Icc_one_two_sub_four :
    Set.Icc (1 : ℝ) 2 ⊆ timeInterval 0 ((4 : ℝ) : EReal) :=
  fun _ hx ↦ mem_timeInterval_coe (by linarith [hx.1]) (by linarith [hx.2])

/-- Valid `InteractionRunData` on `[0, 2]` with `T^s = {0}` and `T^o = [1, 2]`. -/
noncomputable def delayedRunData2 : InteractionRunData delayedState2 delayedIx2 :=
  mkActiveRunData delayedIx2 ⟨(0 : Fin 3), by simp [delayedIx2]⟩
    (isDiscrContEventSet_singleton (mem_timeInterval_coe le_rfl (by norm_num)))
    (isDiscrContEventSet_Icc (by norm_num) Icc_one_two_sub_two)
    (fun t ht ↦ by
      have h0 : (⟨0, mem_timeInterval_coe le_rfl (by norm_num)⟩ :
          TimePoint 0 ((2 : ℝ) : EReal)) = t := Subtype.ext (Set.mem_singleton_iff.mp ht).symm
      rw [← h0, arrivalTime_Icc (by norm_num) Icc_one_two_sub_two,
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h (by norm_num)))]
      exact EReal.coe_le_coe_iff.mpr (by norm_num))

/-- Valid `InteractionRunData` on `[0, 4]` with `T^s = {0, 3}` and `T^o = [1, 2]`. -/
noncomputable def delayedRunData4 : InteractionRunData delayedState4 delayedIx4 :=
  mkActiveRunData delayedIx4 ⟨(0 : Fin 3), by simp [delayedIx4]⟩
    (isDiscrContEventSet_pair (mem_timeInterval_coe le_rfl (by norm_num))
      (mem_timeInterval_coe (a := (3 : ℝ)) (by norm_num) (by norm_num)))
    (isDiscrContEventSet_Icc (by norm_num) Icc_one_two_sub_four)
    (fun t ht ↦ by
      rcases Set.mem_insert_iff.mp ht with ht0 | ht3
      · have h0 : (⟨0, mem_timeInterval_coe le_rfl (by norm_num)⟩ :
            TimePoint 0 ((4 : ℝ) : EReal)) = t := Subtype.ext ht0.symm
        rw [← h0, arrivalTime_Icc (by norm_num) Icc_one_two_sub_four,
          ite_eq_left_iff.mpr (fun h ↦ False.elim (h (by norm_num)))]
        exact EReal.coe_le_coe_iff.mpr (by norm_num)
      · have ht3' : t.1 = 3 := Set.mem_singleton_iff.mp ht3
        change (t.1 : EReal) ≤ arrivalTime (clockOfEvents 0 ((4 : ℝ) : EReal) (Set.Icc 1 2)) t
        rw [arrivalTime_Icc (by norm_num) Icc_one_two_sub_four,
          ite_eq_right_iff.mpr (fun h ↦ False.elim (by linarith))]
        exact le_top)

/-- `IS.tex:1304-1307`: `t_i^o(1) = 1 < t_i^s(1) = 3`. -/
theorem delayed_ongoingClock_lt_startClock :
    delayedRunData4.ongoingClock ⟨1, mem_timeInterval_coe (by norm_num) (by norm_num)⟩ <
      delayedRunData4.startClock ⟨1, mem_timeInterval_coe (by norm_num) (by norm_num)⟩ := by
  change clockOfEvents 0 ((4 : ℝ) : EReal) (Set.Icc 1 2) _ <
    clockOfEvents 0 ((4 : ℝ) : EReal) {0, 3} _
  rw [clockOfEvents_Icc (by norm_num), clockOfEvents_pair (by norm_num)]
  simp only [le_refl, ↓reduceIte]
  split_ifs with h1 h2
  · norm_num at h1
  · exact EReal.coe_lt_coe_iff.mpr (by norm_num)
  · norm_num at h2

/-- `IS.tex:1301-1302`: `t_i^a(t) = 1` for all `t ∈ [0, 2]`. -/
theorem delayed_arrivalClock_eq_one (t : delayedEI2.Time) :
    delayedRunData2.arrivalClock t = (1 : EReal) := by
  rw [InteractionRunData.arrivalClock_apply]
  change arrivalTime (clockOfEvents 0 ((2 : ℝ) : EReal) (Set.Icc 1 2)) t = (1 : EReal)
  have ht2 : t.1 ≤ 2 := EReal.coe_le_coe_iff.mp (mem_timeInterval_iff.mp t.2).2
  rw [arrivalTime_Icc (by norm_num) Icc_one_two_sub_two,
    ite_eq_left_iff.mpr (fun h ↦ False.elim (h ht2)), EReal.coe_one]

/-- `IS.tex:1307-1309`: `t_i^a(2) = 1 < 2`, so `t_i^a` is not a clock function. -/
theorem delayed_arrivalClock_two :
    delayedRunData2.arrivalClock ⟨2, mem_timeInterval_coe (by norm_num) le_rfl⟩ = (1 : EReal) ∧
      delayedRunData2.arrivalClock ⟨2, mem_timeInterval_coe (by norm_num) le_rfl⟩ <
        ((2 : ℝ) : EReal) := by
  have heq := delayed_arrivalClock_eq_one ⟨2, mem_timeInterval_coe (by norm_num) le_rfl⟩
  exact ⟨heq, heq ▸ EReal.coe_lt_coe_iff.mpr (by norm_num)⟩

theorem delayed_not_isClockFunction_arrivalClock :
    ¬ IsClockFunction 0 ((2 : ℝ) : EReal) delayedRunData2.arrivalClock := by
  intro hclk
  let t2 : delayedEI2.Time := ⟨2, mem_timeInterval_coe (by norm_num) le_rfl⟩
  have hle : (t2.1 : EReal) ≤ delayedRunData2.arrivalClock t2 := hclk.le_apply t2
  rw [delayed_arrivalClock_two.1] at hle
  exact (EReal.coe_lt_coe_iff.mpr (by norm_num : (1 : ℝ) < 2)).not_ge hle

/-- `IS.tex:1309-1312`: `t_i^s(0) = 0 < t_i^a(0) = 1`. -/
theorem delayed_startClock_lt_arrivalClock_zero :
    let t0 : delayedEI2.Time := ⟨0, mem_timeInterval_coe le_rfl (by norm_num)⟩
    delayedRunData2.startClock t0 = (0 : EReal) ∧
      delayedRunData2.arrivalClock t0 = (1 : EReal) ∧
      delayedRunData2.startClock t0 < delayedRunData2.arrivalClock t0 := by
  intro t0
  have hs : delayedRunData2.startClock t0 = (0 : EReal) := by
    change clockOfEvents 0 ((2 : ℝ) : EReal) {0} t0 = (0 : EReal)
    rw [clockOfEvents_singleton]; simp only [t0, le_refl, ↓reduceIte, EReal.coe_zero]
  have ha := delayed_arrivalClock_eq_one t0
  exact ⟨hs, ha, hs ▸ ha ▸ EReal.coe_lt_coe_iff.mpr (by norm_num)⟩

end DelayedExample

/-! ### Theorem 3.9 (`thm:startArrNeigh`, `IS.tex`, lines 1320-1339) -/

section Theorem39

/-- Compact `[0, 2]` event set `{1 - 1 / (n + 2) | n ∈ ℕ} ∪ [1, 2]`. -/
def compactInfiniteEventSet : Set ℝ :=
  {t : ℝ | ∃ n : ℕ, t = 1 - 1 / ((n : ℝ) + 2)} ∪ Set.Icc 1 2

theorem compactInfiniteEventSet_def :
    compactInfiniteEventSet =
      {t : ℝ | ∃ n : ℕ, t = 1 - 1 / ((n : ℝ) + 2)} ∪ Set.Icc 1 2 := by rfl

@[simp]
theorem mem_compactInfiniteEventSet_iff {t : ℝ} :
    t ∈ compactInfiniteEventSet ↔
      (∃ n : ℕ, t = 1 - 1 / ((n : ℝ) + 2)) ∨ t ∈ Set.Icc 1 2 := by rfl

private theorem compactInfiniteEventSet_decomp :
    IsEventDecomposition 0 ((2 : ℝ) : EReal) Set.univ {0}
      (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2)) (fun _ ↦ 1) (fun _ ↦ 2)
      compactInfiniteEventSet := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    rcases ht with ⟨n, rfl⟩ | ht_icc
    · have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hinv : 1 / ((n : ℝ) + 2) ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
      exact mem_timeInterval_coe (by linarith) (by linarith [one_div_pos.mpr hn])
    · exact mem_timeInterval_coe (by linarith [ht_icc.1]) ht_icc.2
  · intro _ _; norm_num
  · intro a _ b _ hab
    have hinv : 1 / ((a : ℝ) + 2) = 1 / ((b : ℝ) + 2) := by linarith
    exact Nat.cast_injective (add_right_cancel (inv_inj.mp (by simpa only [one_div] using hinv)))
  · intro x hx y hy hxy
    exact (hxy (by rw [Set.mem_singleton_iff.mp hx, Set.mem_singleton_iff.mp hy])).elim
  · intro j _ k hk hmem
    rcases Set.mem_singleton_iff.mp hk with rfl
    have hn : (0 : ℝ) < (j : ℝ) + 2 := by positivity
    linarith [hmem.1, one_div_pos.mpr hn]
  · ext t
    simp only [mem_compactInfiniteEventSet_iff, Set.mem_union, Set.mem_iUnion,
      Set.mem_singleton_iff]
    exact ⟨fun h ↦ h.elim (fun ⟨n, hn⟩ ↦ Or.inl ⟨n, trivial, hn⟩) (fun h ↦ Or.inr ⟨0, rfl, h⟩),
      fun h ↦ h.elim (fun ⟨n, _, hn⟩ ↦ Or.inl ⟨n, hn⟩) (fun ⟨_, _, h⟩ ↦ Or.inr h)⟩
  · intro t ht
    refine ⟨0, rfl, ?_⟩
    by_contra hnot
    rcases not_and_or.mp hnot with hlt | hgt
    · push Not at hlt
      obtain ⟨K, hK⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
      have hK_lt : t < 1 - 1 / ((K : ℝ) + 2) := by
        have hstep : 1 / ((K : ℝ) + 2) < 1 / ((K : ℝ) + 1) :=
          one_div_lt_one_div_of_lt (by positivity) (by linarith)
        linarith
      let F : Set ℝ := (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2)) '' Set.Iic K
      let C : Set ℝ := (F \ {t}) ∪ Set.Icc (1 - 1 / ((K : ℝ) + 2)) 2
      have hC_closed : IsClosed C :=
        ((Set.finite_Iic K).image _ |>.sdiff).isClosed.union isClosed_Icc
      have ht_not_C : t ∉ C := by
        rintro (⟨_, ht_ne⟩ | h_icc)
        · exact ht_ne rfl
        · linarith [h_icc.1]
      rcases Metric.isOpen_iff.mp hC_closed.isOpen_compl t ht_not_C with ⟨δ, hδ, hball⟩
      rcases accPt_principal_real_iff.mp ht δ hδ with ⟨s, ⟨hsT, hsIoo⟩, hst⟩
      refine hball (by rwa [Real.ball_eq_Ioo]) ?_
      rcases hsT with ⟨n, rfl⟩ | hs_icc
      · by_cases hnK : n ≤ K
        · exact Or.inl ⟨⟨n, hnK, rfl⟩, hst⟩
        · push Not at hnK; right
          have hle : 1 / ((n : ℝ) + 2) ≤ 1 / ((K : ℝ) + 2) :=
            one_div_le_one_div_of_le (by positivity) (by linarith [(Nat.cast_lt (α := ℝ)).mpr hnK])
          have hn_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
          exact ⟨by linarith, by linarith [one_div_pos.mpr hn_pos]⟩
      · right
        have hK_pos : (0 : ℝ) < (K : ℝ) + 2 := by positivity
        exact ⟨by linarith [hs_icc.1, one_div_pos.mpr hK_pos], hs_icc.2⟩
    · push Not at hgt
      rcases accPt_principal_real_iff.mp ht (t - 2) (sub_pos.mpr hgt) with
        ⟨s, ⟨hsT, hsIoo⟩, _⟩
      rcases hsT with ⟨n, rfl⟩ | hs_icc
      · have hn_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        linarith [hsIoo.1, one_div_pos.mpr hn_pos]
      · linarith [hsIoo.1, hs_icc.2]

theorem isDiscrContEventSet_compactInfiniteEventSet :
    IsDiscrContEventSet 0 ((2 : ℝ) : EReal) compactInfiniteEventSet :=
  isDiscrContEventSet_iff.mpr
    ⟨Set.univ, {0}, fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2), fun _ ↦ 1, fun _ ↦ 2,
      compactInfiniteEventSet_decomp⟩

/-- Compact `[0, 2]` counterexample to finite-piece piecewise constancy of `t_i^a` (Thm. 3.9(i)). -/
theorem infinite_range_arrivalTime_compact :
    Set.Infinite (Set.range (arrivalTime
      (clockOfEvents 0 ((2 : ℝ) : EReal) compactInfiniteEventSet))) := by
  let hd := compactInfiniteEventSet_decomp
  let hT := isDiscrContEventSet_compactInfiniteEventSet
  let seq : ℕ → TimePoint 0 ((2 : ℝ) : EReal) :=
    fun n ↦ ⟨1 - 1 / ((n : ℝ) + 2), hd.subset_timeInterval (hd.pts_subset (Set.mem_univ n))⟩
  let vals : ℕ → EReal := fun n ↦ ((1 - 1 / ((n : ℝ) + 2) : ℝ) : EReal)
  refine Set.infinite_of_injective_forall_mem (f := vals) ?_ ?_
  · intro a b hab
    dsimp only [vals] at hab
    rw [EReal.coe_eq_coe_iff] at hab
    have hinv : 1 / ((a : ℝ) + 2) = 1 / ((b : ℝ) + 2) := by linarith
    exact Nat.cast_injective (add_right_cancel (inv_inj.mp (by simpa only [one_div] using hinv)))
  · intro n
    refine ⟨seq n, arrivalTime_clockOfEvents_of_pts hd (Set.mem_univ n) ?_⟩
    exact (clockOfEvents_eq_self_iff hT (seq n)).mpr (hd.pts_subset (Set.mem_univ n))

/-- Unbounded `[0, +∞)` counterexample to finite-piece piecewise constancy of `t_i^a`. -/
theorem infinite_range_arrivalTime_natRange :
    Set.Infinite (Set.range (arrivalTime (clockOfEvents 0 ⊤ natRange))) := by
  let seq : ℕ → TimePoint 0 ⊤ :=
    fun n ↦ ⟨(n : ℝ), mem_timeInterval_iff.mpr ⟨Nat.cast_nonneg n, le_top⟩⟩
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ ↦ (((n : ℝ)) : EReal)) ?_ ?_
  · intro a b hab; exact Nat.cast_injective (EReal.coe_eq_coe_iff.mp hab)
  · intro n; refine ⟨seq n, ?_⟩; rw [arrivalTime_natRange]; simp [seq]

section RunDataTheorems

variable {EI : EntityInteractionSystem.{u, v}} {S : StateSystem.{u, v, uS, uR} EI} {i : EI.Ix}

/-- Sharp repair 1 for Theorem 3.9(i): `D.arrivalClock` is monotone non-decreasing. -/
theorem InteractionRunData.arrivalClock_monotone (D : InteractionRunData S i) :
    Monotone D.arrivalClock := by
  intro t₁ t₂ ht
  rw [InteractionRunData.arrivalClock_apply, InteractionRunData.arrivalClock_apply]
  exact arrivalTime_monotone D.isClock_ongoing ht

/-- Sharp repair 2 for Theorem 3.9(i): `D.arrivalClock` has at most countable range. -/
theorem InteractionRunData.arrivalClock_countable_range (D : InteractionRunData S i) :
    (Set.range D.arrivalClock).Countable := by
  have heq : D.arrivalClock = arrivalTime D.ongoingClock := funext fun t ↦ D.arrivalClock_apply t
  rw [heq]; exact arrivalTime_countable_range D.isClock_ongoing

/-- Sharp repair 3 for Theorem 3.9(i): every fiber `D.arrivalClock ⁻¹' {v}` is order-connected. -/
theorem InteractionRunData.ordConnected_preimage_arrivalClock (D : InteractionRunData S i)
    (v : EReal) :
    (D.arrivalClock ⁻¹' {v}).OrdConnected := by
  have heq : D.arrivalClock = arrivalTime D.ongoingClock := funext fun t ↦ D.arrivalClock_apply t
  rw [heq]; exact ordConnected_preimage_arrivalTime D.isClock_ongoing v

/-- Sharp repair 4 for Theorem 3.9(i): when `T^o` has finitely many components (`N.Finite ∧
M.Finite`), `D.arrivalClock` has finite range. -/
theorem InteractionRunData.finite_range_arrivalClock_of_finite_components
    (D : InteractionRunData S i) {N M : Set ℕ} {pts ivlL ivlR : ℕ → ℝ} {T : Set ℝ}
    (h : IsEventDecomposition EI.tst EI.tend N M pts ivlL ivlR T)
    (hclk : D.ongoingClock = clockOfEvents EI.tst EI.tend T)
    (hN : N.Finite) (hM : M.Finite) :
    (Set.range D.arrivalClock).Finite := by
  have hT : IsDiscrContEventSet EI.tst EI.tend T :=
    isDiscrContEventSet_iff.mpr ⟨N, M, pts, ivlL, ivlR, h⟩
  let B : Set EReal := {⊤} ∪ Real.toEReal '' (pts '' N ∪ ivlL '' M)
  have hB : B.Finite :=
    (Set.finite_singleton ⊤).union (((hN.image pts).union (hM.image ivlL)).image Real.toEReal)
  refine hB.subset ?_
  rintro y ⟨t, rfl⟩
  rw [InteractionRunData.arrivalClock_apply, hclk]
  rcases ereal_cases (clockOfEvents EI.tst EI.tend T t) with hbot | htop | ⟨u, hu⟩
  · exfalso; have hle := le_clockOfEvents T t; rw [hbot] at hle
    exact EReal.coe_ne_bot t.1 (le_bot_iff.mp hle)
  · exact Or.inl (arrivalTime_of_eq_top htop)
  · right
    have huT : u ∈ T := by
      have hm : u ∈ clockEventSet (clockOfEvents EI.tst EI.tend T) :=
        mem_clockEventSet_iff.mpr ⟨t, hu⟩
      rwa [clockEventSet_clockOfEvents hT] at hm
    rw [h.eq_union] at huT
    rcases huT with hu_pts | hu_ivl
    · rcases Set.mem_iUnion₂.mp hu_pts with ⟨j, hj, rfl⟩
      exact ⟨pts j, Or.inl ⟨j, hj, rfl⟩, (arrivalTime_clockOfEvents_of_pts h hj hu).symm⟩
    · rcases Set.mem_iUnion₂.mp hu_ivl with ⟨k, hk, hu_icc⟩
      exact ⟨ivlL k, Or.inr ⟨k, hk, rfl⟩, (arrivalTime_clockOfEvents_of_ivl h hk hu hu_icc).symm⟩

/-- Theorem 3.9(ii): `t_i^a(t) ≤ t_i^o(t)`. -/
theorem InteractionRunData.arrivalClock_le_ongoingClock (D : InteractionRunData S i) (t : EI.Time) :
    D.arrivalClock t ≤ D.ongoingClock t := by
  rw [InteractionRunData.arrivalClock_apply]; exact arrivalTime_le_self D.isClock_ongoing t

/-- Theorem 3.9(iii)(a): at `(t_s, t_a)`, some agent of `i` lies in `𝒩_i(t_s)`. -/
theorem InteractionRunData.agent_mem_neighborhood_of_startArrival (D : InteractionRunData S i)
    {t tSubS tSubA : EI.Time} (h : IsStartArrivalEvent D.startClock D.ongoingClock t tSubS tSubA) :
    ∃ a ∈ i.1.agents, a ∈ D.neighborhood tSubS := by
  rcases (D.cause_effect t tSubS tSubA h).1 with ⟨a, ha, hact⟩
  exact ⟨a, ha, D.active_subset_neighborhood tSubS
    (StateSystem.mem_activeEntitiesOf_iff.mpr ⟨Interaction.agent_mem_entities ha, hact⟩)⟩

/-- Theorem 3.9(iii)(b): `pr(i) ∈ 𝒩_i(t_s)` and `pr(i), pa(i) ∈ 𝒩_i(t_a)`. -/
theorem InteractionRunData.propagator_patient_mem_neighborhood_of_startArrival
    (D : InteractionRunData S i) {t tSubS tSubA : EI.Time}
    (h : IsStartArrivalEvent D.startClock D.ongoingClock t tSubS tSubA) :
    i.1.propagator ∈ D.neighborhood tSubS ∧
      i.1.propagator ∈ D.neighborhood tSubA ∧
      i.1.patient ∈ D.neighborhood tSubA := by
  obtain ⟨_, hprS, hprA, hpaA⟩ := D.cause_effect t tSubS tSubA h
  exact ⟨D.active_subset_neighborhood tSubS
      (StateSystem.mem_activeEntitiesOf_iff.mpr ⟨Interaction.propagator_mem_entities i.1, hprS⟩),
    D.active_subset_neighborhood tSubA
      (StateSystem.mem_activeEntitiesOf_iff.mpr ⟨Interaction.propagator_mem_entities i.1, hprA⟩),
    D.active_subset_neighborhood tSubA
      (StateSystem.mem_activeEntitiesOf_iff.mpr ⟨Interaction.patient_mem_entities i.1, hpaA⟩)⟩

/-- Theorem 3.9(iii)(c): if `i` has zero resources `Z_i`, then `γ_i(t_a) ∉ Z_i`. -/
theorem InteractionRunData.goods_notMem_zeroResources_of_startArrival
    (D : InteractionRunData S i) {t tSubS tSubA : EI.Time}
    (h : IsStartArrivalEvent D.startClock D.ongoingClock t tSubS tSubA)
    {Z : Set (S.Resource i)} (hZ : S.HasZeroResources i Z) :
    S.goods i tSubA ∉ Z :=
  fun hmem ↦ (D.cause_effect t tSubS tSubA h).2.2.2
    ((StateSystem.hasZeroResources_iff.mp hZ).2 tSubA hmem)

/-- Theorem 3.9(iii) combined. -/
theorem InteractionRunData.startArrival_properties (D : InteractionRunData S i)
    {t tSubS tSubA : EI.Time} (h : IsStartArrivalEvent D.startClock D.ongoingClock t tSubS tSubA) :
    (∃ a ∈ i.1.agents, a ∈ D.neighborhood tSubS) ∧
      (i.1.propagator ∈ D.neighborhood tSubS ∧
        i.1.propagator ∈ D.neighborhood tSubA ∧
        i.1.patient ∈ D.neighborhood tSubA) ∧
      (∀ Z : Set (S.Resource i), S.HasZeroResources i Z → S.goods i tSubA ∉ Z) :=
  ⟨D.agent_mem_neighborhood_of_startArrival h,
    D.propagator_patient_mem_neighborhood_of_startArrival h,
    fun _ hZ ↦ D.goods_notMem_zeroResources_of_startArrival h hZ⟩

/-- Sharp repair 1 for Theorem 3.9(iv): if `s ∈ T^s` with `s ≤ t`, then `∃ t' ≤ t` with
`t_i^s(t') = t' ≤ t_i^a(t')`. -/
theorem InteractionRunData.exists_start_le_of_mem_eventSet (D : InteractionRunData S i)
    {Ts : Set ℝ} (hTs : IsDiscrContEventSet EI.tst EI.tend Ts)
    (hclk : D.startClock = clockOfEvents EI.tst EI.tend Ts)
    {t : EI.Time} {s : ℝ} (hs : s ∈ Ts) (hst : s ≤ t.1) :
    ∃ t' : EI.Time, t'.1 ≤ t.1 ∧ D.startClock t' = (t'.1 : EReal) ∧
      (t'.1 : EReal) ≤ D.arrivalClock t' := by
  let t' : EI.Time := ⟨s, hTs.subset_timeInterval hs⟩
  have hstart : D.startClock t' = (t'.1 : EReal) := by
    rw [hclk]; exact (clockOfEvents_eq_self_iff hTs t').mpr hs
  have harr : (t'.1 : EReal) ≤ D.arrivalClock t' := by
    rw [InteractionRunData.arrivalClock_apply, ← hstart]; exact D.start_le_arrival t' hstart
  exact ⟨t', hst, hstart, harr⟩

theorem InteractionRunData.exists_start_le_of_tst_mem_eventSet (D : InteractionRunData S i)
    {Ts : Set ℝ} (hTs : IsDiscrContEventSet EI.tst EI.tend Ts)
    (hclk : D.startClock = clockOfEvents EI.tst EI.tend Ts)
    (htst : EI.tst ∈ Ts) (t : EI.Time) :
    ∃ t' : EI.Time, t'.1 ≤ t.1 ∧ D.startClock t' = (t'.1 : EReal) ∧
      (t'.1 : EReal) ≤ D.arrivalClock t' :=
  D.exists_start_le_of_mem_eventSet hTs hclk htst (mem_timeInterval_iff.mp t.2).1

/-- Sharp repair 2 for Theorem 3.9(iv): if `T^s` is nonempty, then `∃ t'` with
`t_i^s(t') = t' ≤ t_i^a(t')`. -/
theorem InteractionRunData.exists_start_of_nonempty_eventSet (D : InteractionRunData S i)
    {Ts : Set ℝ} (hTs : IsDiscrContEventSet EI.tst EI.tend Ts)
    (hclk : D.startClock = clockOfEvents EI.tst EI.tend Ts) (hne : Ts.Nonempty) :
    ∃ t' : EI.Time, D.startClock t' = (t'.1 : EReal) ∧ (t'.1 : EReal) ≤ D.arrivalClock t' := by
  rcases hne with ⟨s, hs⟩
  rcases D.exists_start_le_of_mem_eventSet hTs hclk (t := ⟨s, hTs.subset_timeInterval hs⟩)
    hs le_rfl with ⟨t', _, hstart, harr⟩
  exact ⟨t', hstart, harr⟩

end RunDataTheorems

/-- Delayed-start counterexample to Theorem 3.9(iv): `T^s = T^o = {1}` on `[0, 2]`. -/
noncomputable def delayedStartRunData : InteractionRunData delayedState2 delayedIx2 :=
  mkActiveRunData delayedIx2 ⟨(0 : Fin 3), by simp [delayedIx2]⟩
    (isDiscrContEventSet_singleton
      (mem_timeInterval_coe (a := (1 : ℝ)) (by norm_num) (by norm_num)))
    (isDiscrContEventSet_singleton
      (mem_timeInterval_coe (a := (1 : ℝ)) (by norm_num) (by norm_num)))
    (fun t ht ↦ by
      have h1 : (⟨1, mem_timeInterval_coe (a := (1 : ℝ)) (by norm_num) (by norm_num)⟩ :
          TimePoint 0 ((2 : ℝ) : EReal)) = t := Subtype.ext (Set.mem_singleton_iff.mp ht).symm
      rw [← h1, arrivalTime_singleton
        (mem_timeInterval_coe (a := (1 : ℝ)) (by norm_num) (by norm_num)),
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h le_rfl))])

theorem not_exists_start_le_zero_delayedStart :
    ¬ ∃ t' : delayedEI2.Time, t'.1 ≤ (0 : ℝ) ∧
      delayedStartRunData.startClock t' = (t'.1 : EReal) := by
  rintro ⟨t', ht0, hclk⟩
  have heq : t'.1 = 0 := le_antisymm ht0 (mem_timeInterval_iff.mp t'.2).1
  have h1 : delayedStartRunData.startClock t' = (1 : EReal) := by
    change clockOfEvents 0 ((2 : ℝ) : EReal) {1} t' = (1 : EReal)
    rw [clockOfEvents_singleton, ite_eq_left_iff.mpr (fun h ↦ False.elim (h (by linarith))),
      EReal.coe_one]
  rw [h1, heq] at hclk
  exact EReal.coe_ne_coe_iff.mpr (by norm_num) hclk

/-- Empty-start counterexample to Theorem 3.9(iv): `T^s = T^o = ∅` on `[0, 2]`. -/
noncomputable def emptyStartRunData : InteractionRunData delayedState2 delayedIx2 :=
  mkActiveRunData delayedIx2 ⟨(0 : Fin 3), by simp [delayedIx2]⟩
    (isDiscrContEventSet_empty 0 ((2 : ℝ) : EReal))
    (isDiscrContEventSet_empty 0 ((2 : ℝ) : EReal))
    (fun _ h ↦ False.elim h)

theorem not_exists_start_emptyStart :
    ¬ ∃ t' : delayedEI2.Time, emptyStartRunData.startClock t' = (t'.1 : EReal) := by
  rintro ⟨t', hclk⟩
  have htop : emptyStartRunData.startClock t' = ⊤ := by
    change clockOfEvents 0 ((2 : ℝ) : EReal) ∅ t' = ⊤
    exact clockOfEvents_eq_top_of_empty fun _ h ↦ False.elim h
  rw [htop] at hclk; exact EReal.top_ne_coe _ hclk

end Theorem39

/-! ### Subsection 3.4.1: Simultaneous vector interactions (`IS.tex`, lines 1342-1373) -/

section SimultaneousInteractions

/-- General pair vector interaction `(i, j)` on `E ⊕ (E × E)`. -/
abbrev vectorIx {E : Type u} {𝒯 : Type v} (i j : Interaction E 𝒯) :
    Interaction (E ⊕ (E × E)) (𝒯 ⊕ (𝒯 × 𝒯)) where
  agents := (i.agents ++ j.agents).map Sum.inl
  propagator := Sum.inr (i.propagator, j.propagator)
  interactionType := Sum.inr (i.interactionType, j.interactionType)
  patient := Sum.inr (i.patient, j.patient)

/-- Same-patient vector interaction `(i, j)` with patient `Sum.inl p`. -/
abbrev samePatientVectorIx {E : Type u} {𝒯 : Type v} (i j : Interaction E 𝒯) (p : E) :
    Interaction (E ⊕ (E × E)) (𝒯 ⊕ (𝒯 × 𝒯)) where
  agents := (i.agents ++ j.agents).map Sum.inl
  propagator := Sum.inr (i.propagator, j.propagator)
  interactionType := Sum.inr (i.interactionType, j.interactionType)
  patient := Sum.inl p

/-- General `h`-tuple vector interaction `(i_1, ..., i_h)` on `E ⊕ (Fin h → E)`. -/
abbrev tupleVectorIx {E : Type u} {𝒯 : Type v} {h : ℕ} (f : Fin h → Interaction E 𝒯) :
    Interaction (E ⊕ (Fin h → E)) (𝒯 ⊕ (Fin h → 𝒯)) where
  agents := ((List.finRange h).flatMap (fun k ↦ (f k).agents)).map Sum.inl
  propagator := Sum.inr (fun k ↦ (f k).propagator)
  interactionType := Sum.inr (fun k ↦ (f k).interactionType)
  patient := Sum.inr (fun k ↦ (f k).patient)

/-- Same-patient `h`-tuple vector interaction `(i_1, ..., i_h)` with patient `Sum.inl p`. -/
abbrev samePatientTupleVectorIx {E : Type u} {𝒯 : Type v} {h : ℕ}
    (f : Fin h → Interaction E 𝒯) (p : E) :
    Interaction (E ⊕ (Fin h → E)) (𝒯 ⊕ (Fin h → 𝒯)) where
  agents := ((List.finRange h).flatMap (fun k ↦ (f k).agents)).map Sum.inl
  propagator := Sum.inr (fun k ↦ (f k).propagator)
  interactionType := Sum.inr (fun k ↦ (f k).interactionType)
  patient := Sum.inl p

/-- Embedding of an original interaction `m` into `E ⊕ Extra`. -/
def liftExtInteraction {E : Type u} {𝒯 : Type v} (Extra : Type u) (ExtraType : Type v)
    (m : Interaction E 𝒯) : Interaction (E ⊕ Extra) (𝒯 ⊕ ExtraType) where
  agents := m.agents.map Sum.inl
  propagator := Sum.inl m.propagator
  interactionType := Sum.inl m.interactionType
  patient := Sum.inl m.patient

private theorem liftExtInteraction_injective {E : Type u} {𝒯 : Type v}
    (Extra : Type u) (ExtraType : Type v) :
    Function.Injective (liftExtInteraction (E := E) (𝒯 := 𝒯) Extra ExtraType) := by
  intro k₁ k₂ heq
  have ha := List.map_injective_iff.mpr Sum.inl_injective (congrArg Interaction.agents heq)
  have hp := Sum.inl_injective (congrArg Interaction.propagator heq)
  have ht := Sum.inl_injective (congrArg Interaction.interactionType heq)
  have hq := Sum.inl_injective (congrArg Interaction.patient heq)
  cases k₁; cases k₂; simp only at ha hp ht hq; subst ha hp ht hq; rfl

/-- Extended entity-interaction system on `E ⊕ Extra`. -/
abbrev extVectorEI (EI : EntityInteractionSystem.{u, v})
    (Extra : Type u) (ExtraType : Type v) [Finite ExtraType]
    (vec : Interaction (EI.Entity ⊕ Extra) (EI.InteractionType ⊕ ExtraType)) :
    EntityInteractionSystem.{u, v} where
  Entity := EI.Entity ⊕ Extra
  tst := EI.tst
  tend := EI.tend
  tst_lt_tend := EI.tst_lt_tend
  InteractionType := EI.InteractionType ⊕ ExtraType
  interactions := (liftExtInteraction Extra ExtraType '' EI.interactions) ∪ {vec}

/-- The composite vector interaction as an interaction index in `extVectorEI`. -/
@[expose] def extVectorIxOf (EI : EntityInteractionSystem.{u, v})
    {Extra : Type u} {ExtraType : Type v} [Finite ExtraType]
    (vec : Interaction (EI.Entity ⊕ Extra) (EI.InteractionType ⊕ ExtraType)) :
    (extVectorEI EI Extra ExtraType vec).Ix :=
  ⟨vec, Or.inr (Set.mem_singleton vec)⟩

private def liftExtIxOf (EI : EntityInteractionSystem.{u, v})
    {Extra : Type u} {ExtraType : Type v} [Finite ExtraType]
    (vec : Interaction (EI.Entity ⊕ Extra) (EI.InteractionType ⊕ ExtraType))
    (m : EI.Ix) : (extVectorEI EI Extra ExtraType vec).Ix :=
  ⟨liftExtInteraction Extra ExtraType m.1, Set.mem_union_left _ ⟨m.1, m.2, rfl⟩⟩

/-- Resource space family on `extVectorEI`, assigning `ResExtra` to extra-propagator
interactions. -/
@[expose] def extVectorResource {EI : EntityInteractionSystem.{u, v}}
    {Extra : Type u} {ExtraType : Type v} [Finite ExtraType]
    (vec : Interaction (EI.Entity ⊕ Extra) (EI.InteractionType ⊕ ExtraType))
    (ResExtra : Type uR) (k : (extVectorEI EI Extra ExtraType vec).Ix) : Type uR :=
  match k.1.propagator with
  | Sum.inl _ => PUnit.{uR + 1}
  | Sum.inr _ => ResExtra

/-- Propagator-goods assignment on `extVectorEI`, returning `goodsExtra t` for extra propagators. -/
def extVectorPropagatorGoods {EI : EntityInteractionSystem.{u, v}}
    {Extra : Type u} {ExtraType : Type v} [Finite ExtraType]
    (vec : Interaction (EI.Entity ⊕ Extra) (EI.InteractionType ⊕ ExtraType))
    {ResExtra : Type uR} (goodsExtra : EI.Time → ResExtra) (t : EI.Time)
    (x : EI.Entity ⊕ Extra) (k : (extVectorEI EI Extra ExtraType vec).PropagatorFor x) :
    extVectorResource vec ResExtra k.1 := by
  have hk := k.2
  dsimp only [extVectorResource]
  rcases x with e | ex
  · rw [hk]; exact PUnit.unit
  · rw [hk]; exact goodsExtra t

/-- Activation map on `extVectorEI` combining `actInl`/`actInr` on `vec` with `S.activation` on
lifted interactions. -/
noncomputable def extVectorActivation {EI : EntityInteractionSystem.{u, v}}
    (S : StateSystem.{u, v, uS, uR} EI)
    {Extra : Type u} {ExtraType : Type v} [Finite ExtraType]
    (vec : Interaction (EI.Entity ⊕ Extra) (EI.InteractionType ⊕ ExtraType))
    (actInl : EI.Entity → EI.Time → unitInterval)
    (actInr : Extra → EI.Time → unitInterval)
    (t : EI.Time) (x : EI.Entity ⊕ Extra)
    (k : (extVectorEI EI Extra ExtraType vec).Ix) : unitInterval := by
  classical
  exact if hk : k.1 = vec then
    match x with
    | Sum.inl e => actInl e t
    | Sum.inr ex => actInr ex t
  else
    match x with
    | Sum.inl e =>
      have hm : ∃ m : EI.Ix, liftExtInteraction Extra ExtraType m.1 = k.1 := by
        rcases k.2 with ⟨m, hm, hmk⟩ | hvec
        · exact ⟨⟨m, hm⟩, hmk⟩
        · exact False.elim (hk (Set.mem_singleton_iff.mp hvec))
      S.activation (Classical.choose hm) e t
    | Sum.inr _ => 0

/-- Extended state system on `extVectorEI EI Extra ExtraType vec`. -/
@[expose] noncomputable def extVectorStateSystem {EI : EntityInteractionSystem.{u, v}}
    (S : StateSystem.{u, v, uS, uR} EI)
    {Extra : Type u} {ExtraType : Type v} [Finite ExtraType]
    (vec : Interaction (EI.Entity ⊕ Extra) (EI.InteractionType ⊕ ExtraType))
    (ProperExtra : Extra → Type uS) [∀ ex, MeasurableSpace (ProperExtra ex)]
    (properExtra : ∀ ex, EI.Time → ProperExtra ex)
    (ResExtra : Type uR) (goodsExtra : EI.Time → ResExtra)
    (actInl : EI.Entity → EI.Time → unitInterval)
    (actInr : Extra → EI.Time → unitInterval) :
    StateSystem.{u, v, uS, uR} (extVectorEI EI Extra ExtraType vec) where
  ProperState := fun x ↦ match x with
    | Sum.inl e => S.ProperState e
    | Sum.inr ex => ProperExtra ex
  measurableProperState := fun x ↦ match x with
    | Sum.inl e => S.measurableProperState e
    | Sum.inr ex => ‹∀ ex, MeasurableSpace (ProperExtra ex)› ex
  Resource := extVectorResource vec ResExtra
  state := fun x t ↦
    { activation := extVectorActivation S vec actInl actInr t x
      propagatorGoods := extVectorPropagatorGoods vec goodsExtra t x
      proper := match x with
        | Sum.inl e => S.properState e t
        | Sum.inr ex => properExtra ex t }

section ExtActivation

variable {EI : EntityInteractionSystem.{u, v}} (S : StateSystem.{u, v, uS, uR} EI)
  {Extra : Type u} {ExtraType : Type v} [Finite ExtraType]
  (vec : Interaction (EI.Entity ⊕ Extra) (EI.InteractionType ⊕ ExtraType))
  (ProperExtra : Extra → Type uS) [∀ ex, MeasurableSpace (ProperExtra ex)]
  (properExtra : ∀ ex, EI.Time → ProperExtra ex)
  (ResExtra : Type uR) (goodsExtra : EI.Time → ResExtra)
  (actInl : EI.Entity → EI.Time → unitInterval) (actInr : Extra → EI.Time → unitInterval)

private theorem extVectorStateSystem_activation_vec_inl (e : EI.Entity) (t : EI.Time) :
    (extVectorStateSystem S vec ProperExtra properExtra ResExtra goodsExtra
      actInl actInr).activation (extVectorIxOf EI vec) (Sum.inl e) t = actInl e t := by
  rw [StateSystem.activation_def]
  dsimp only [extVectorStateSystem, extVectorIxOf]
  rw [extVectorActivation]; split_ifs with h
  · rfl
  · exact False.elim (h rfl)

private theorem extVectorStateSystem_activation_vec_inr (ex : Extra) (t : EI.Time) :
    (extVectorStateSystem S vec ProperExtra properExtra ResExtra goodsExtra
      actInl actInr).activation (extVectorIxOf EI vec) (Sum.inr ex) t = actInr ex t := by
  rw [StateSystem.activation_def]
  dsimp only [extVectorStateSystem, extVectorIxOf]
  rw [extVectorActivation]; split_ifs with h
  · rfl
  · exact False.elim (h rfl)

private theorem extVectorStateSystem_activation_lift (hpr : ∃ prEx, vec.propagator = Sum.inr prEx)
    (m : EI.Ix) (e : EI.Entity) (t : EI.Time) :
    (extVectorStateSystem S vec ProperExtra properExtra ResExtra goodsExtra
      actInl actInr).activation (liftExtIxOf EI vec m) (Sum.inl e) t = S.activation m e t := by
  rw [StateSystem.activation_def]
  dsimp only [extVectorStateSystem, liftExtIxOf]
  rw [extVectorActivation]; split_ifs with h
  · rcases hpr with ⟨prEx, hpr⟩
    have hp := congrArg Interaction.propagator h; rw [hpr] at hp; cases hp
  · have hm : ∃ m' : EI.Ix, liftExtInteraction Extra ExtraType m'.1 =
        liftExtInteraction Extra ExtraType m.1 := ⟨m, rfl⟩
    exact congrArg (fun k ↦ S.activation k e t)
      (Subtype.ext (liftExtInteraction_injective Extra ExtraType (Classical.choose_spec hm)))

end ExtActivation

private noncomputable def extVectorRunData {EI : EntityInteractionSystem.{u, v}}
    {S : StateSystem.{u, v, uS, uR} EI} {i₀ : EI.Ix} (D₀ : InteractionRunData S i₀)
    {Extra : Type u} {ExtraType : Type v} [Finite ExtraType]
    (vec : Interaction (EI.Entity ⊕ Extra) (EI.InteractionType ⊕ ExtraType))
    (ProperExtra : Extra → Type uS) [∀ ex, MeasurableSpace (ProperExtra ex)]
    (properExtra : ∀ ex, EI.Time → ProperExtra ex)
    (ResExtra : Type uR) (goodsExtra : EI.Time → ResExtra)
    (actInl : EI.Entity → EI.Time → unitInterval)
    (actInr : Extra → EI.Time → unitInterval)
    (agList : List EI.Entity) (hag : vec.agents = agList.map Sum.inl)
    (prEx : Extra) (hpr : vec.propagator = Sum.inr prEx)
    (NInl : EI.Time → Set EI.Entity) (hNInl : ∀ t, NInl t ⊆ S.activeEntities t)
    (NInr : Extra → EI.Time → Prop) (hNInr : ∀ ex t, NInr ex t → actInr ex t ≠ 0)
    (hCE_ag : ∀ t tSubS tSubA : EI.Time,
      IsStartArrivalEvent D₀.startClock D₀.ongoingClock t tSubS tSubA →
        ∃ a ∈ agList, actInl a tSubS ≠ 0)
    (hCE_pr : ∀ t tSubS tSubA : EI.Time,
      IsStartArrivalEvent D₀.startClock D₀.ongoingClock t tSubS tSubA →
        actInr prEx tSubS ≠ 0 ∧ actInr prEx tSubA ≠ 0)
    (hCE_pa : ∀ t tSubS tSubA : EI.Time,
      IsStartArrivalEvent D₀.startClock D₀.ongoingClock t tSubS tSubA →
        Sum.elim (fun p ↦ actInl p tSubA ≠ 0) (fun pa ↦ actInr pa tSubA ≠ 0) vec.patient)
    (hNE_inl : ∀ t e, Sum.inl e ∈ vec.entities → actInl e t ≠ 0 → e ∈ NInl t)
    (hNE_inr : ∀ t ex, Sum.inr ex ∈ vec.entities → actInr ex t ≠ 0 → NInr ex t) :
    InteractionRunData
      (extVectorStateSystem S vec ProperExtra properExtra ResExtra goodsExtra actInl actInr)
      (extVectorIxOf EI vec) where
  startClock := D₀.startClock
  ongoingClock := D₀.ongoingClock
  neighborhood := fun t ↦ (Sum.inl '' NInl t) ∪ {x | ∃ ex, x = Sum.inr ex ∧ NInr ex t}
  isClock_start := D₀.isClock_start
  isClock_ongoing := D₀.isClock_ongoing
  start_le_arrival := D₀.start_le_arrival
  cause_effect := fun t tSubS tSubA hSA ↦ by
    rcases hCE_ag t tSubS tSubA hSA with ⟨a, ha_mem, ha_act⟩
    obtain ⟨hprS, hprA⟩ := hCE_pr t tSubS tSubA hSA
    have hpa := hCE_pa t tSubS tSubA hSA
    refine ⟨⟨Sum.inl a, hag ▸ List.mem_map_of_mem ha_mem, ?_⟩, ?_, ?_, ?_⟩
    · rw [extVectorStateSystem_activation_vec_inl]; exact ha_act
    · change (extVectorStateSystem S vec ProperExtra properExtra ResExtra goodsExtra
        actInl actInr).activation (extVectorIxOf EI vec) vec.propagator tSubS ≠ 0
      rw [hpr, extVectorStateSystem_activation_vec_inr]; exact hprS
    · change (extVectorStateSystem S vec ProperExtra properExtra ResExtra goodsExtra
        actInl actInr).activation (extVectorIxOf EI vec) vec.propagator tSubA ≠ 0
      rw [hpr, extVectorStateSystem_activation_vec_inr]; exact hprA
    · change (extVectorStateSystem S vec ProperExtra properExtra ResExtra goodsExtra
        actInl actInr).activation (extVectorIxOf EI vec) vec.patient tSubA ≠ 0
      rcases hpat : vec.patient with p | pa
      · rw [hpat] at hpa; rw [extVectorStateSystem_activation_vec_inl]; exact hpa
      · rw [hpat] at hpa; rw [extVectorStateSystem_activation_vec_inr]; exact hpa
  active_subset_neighborhood := fun t x hx ↦ by
    rcases StateSystem.mem_activeEntitiesOf_iff.mp hx with ⟨hx_ent, hx_act⟩
    rcases x with e | ex
    · left; rw [extVectorStateSystem_activation_vec_inl] at hx_act
      exact ⟨e, hNE_inl t e hx_ent hx_act, rfl⟩
    · right; rw [extVectorStateSystem_activation_vec_inr] at hx_act
      exact ⟨ex, rfl, hNE_inr t ex hx_ent hx_act⟩
  neighborhood_subset_active := fun t x hx ↦ by
    rcases hx with ⟨e, he, rfl⟩ | ⟨ex, rfl, hex⟩
    · rcases StateSystem.mem_activeEntities_iff.mp (hNInl t he) with ⟨m, hm⟩
      refine StateSystem.mem_activeEntities_iff.mpr ⟨liftExtIxOf EI vec m, ?_⟩
      rw [extVectorStateSystem_activation_lift S vec ProperExtra properExtra ResExtra goodsExtra
        actInl actInr ⟨prEx, hpr⟩ m e t]
      exact hm
    · refine StateSystem.mem_activeEntities_iff.mpr ⟨extVectorIxOf EI vec, ?_⟩
      rw [extVectorStateSystem_activation_vec_inr]; exact hNInr ex t hex

section PairVector

variable {EI : EntityInteractionSystem.{u, v}} {S : StateSystem.{u, v, uS, uR} EI}

/-- Two interactions `i` and `j` are simultaneous when `t_i^s = t_j^s` and `t_i^o = t_j^o`. -/
def AreSimultaneous {i j : EI.Ix}
    (D₁ : InteractionRunData S i) (D₂ : InteractionRunData S j) : Prop :=
  D₁.startClock = D₂.startClock ∧ D₁.ongoingClock = D₂.ongoingClock

theorem areSimultaneous_def {i j : EI.Ix}
    (D₁ : InteractionRunData S i) (D₂ : InteractionRunData S j) :
    AreSimultaneous D₁ D₂ =
      (D₁.startClock = D₂.startClock ∧ D₁.ongoingClock = D₂.ongoingClock) := by rfl

@[simp]
theorem areSimultaneous_iff {i j : EI.Ix}
    {D₁ : InteractionRunData S i} {D₂ : InteractionRunData S j} :
    AreSimultaneous D₁ D₂ ↔
      D₁.startClock = D₂.startClock ∧ D₁.ongoingClock = D₂.ongoingClock := by rfl

theorem AreSimultaneous.arrivalClock_eq {i j : EI.Ix}
    {D₁ : InteractionRunData S i} {D₂ : InteractionRunData S j}
    (h : AreSimultaneous D₁ D₂) : D₁.arrivalClock = D₂.arrivalClock := by
  ext t; rw [InteractionRunData.arrivalClock_apply, InteractionRunData.arrivalClock_apply, h.2]

/-- Active-agent compatibility for pair vector interactions: at every simultaneous start-arrival
event `(t_s, t_a)`, some agent in `ag(i) ++ ag(j)` is simultaneously active for `i` and `j`. -/
def AreAgentCompatible {i j : EI.Ix}
    (D₁ : InteractionRunData S i) (D₂ : InteractionRunData S j) : Prop :=
  ∀ t tSubS tSubA : EI.Time,
    IsStartArrivalEvent D₁.startClock D₁.ongoingClock t tSubS tSubA →
    IsStartArrivalEvent D₂.startClock D₂.ongoingClock t tSubS tSubA →
      ∃ a ∈ i.1.agents ++ j.1.agents,
        S.activation i a tSubS ≠ 0 ∧ S.activation j a tSubS ≠ 0

theorem areAgentCompatible_def {i j : EI.Ix}
    (D₁ : InteractionRunData S i) (D₂ : InteractionRunData S j) :
    AreAgentCompatible D₁ D₂ =
      (∀ t tSubS tSubA : EI.Time,
        IsStartArrivalEvent D₁.startClock D₁.ongoingClock t tSubS tSubA →
        IsStartArrivalEvent D₂.startClock D₂.ongoingClock t tSubS tSubA →
          ∃ a ∈ i.1.agents ++ j.1.agents,
            S.activation i a tSubS ≠ 0 ∧ S.activation j a tSubS ≠ 0) := by rfl

@[simp]
theorem areAgentCompatible_iff {i j : EI.Ix}
    {D₁ : InteractionRunData S i} {D₂ : InteractionRunData S j} :
    AreAgentCompatible D₁ D₂ ↔
      ∀ t tSubS tSubA : EI.Time,
        IsStartArrivalEvent D₁.startClock D₁.ongoingClock t tSubS tSubA →
        IsStartArrivalEvent D₂.startClock D₂.ongoingClock t tSubS tSubA →
          ∃ a ∈ i.1.agents ++ j.1.agents,
            S.activation i a tSubS ≠ 0 ∧ S.activation j a tSubS ≠ 0 := by rfl

/-- Extended state system for a pair vector interaction `vec` on `E ⊕ (E × E)` with product
resource `R_i × R_j` and product activations. -/
@[expose] noncomputable def pairVectorStateSystem (S : StateSystem.{u, v, uS, uR} EI) (i j : EI.Ix)
    (vec : Interaction (EI.Entity ⊕ (EI.Entity × EI.Entity))
      (EI.InteractionType ⊕ (EI.InteractionType × EI.InteractionType))) :
    StateSystem.{u, v, uS, uR}
      (extVectorEI EI (EI.Entity × EI.Entity) (EI.InteractionType × EI.InteractionType) vec) :=
  extVectorStateSystem S vec (fun p ↦ S.ProperState p.1 × S.ProperState p.2)
    (fun p t ↦ (S.properState p.1 t, S.properState p.2 t))
    (S.Resource i × S.Resource j) (fun t ↦ (S.goods i t, S.goods j t))
    (fun e t ↦ S.activation i e t * S.activation j e t)
    (fun p t ↦ S.activation i p.1 t * S.activation j p.2 t)

private noncomputable def pairVectorRunDataAux {i j : EI.Ix}
    (D₁ : InteractionRunData S i) (D₂ : InteractionRunData S j)
    (hsim : AreSimultaneous D₁ D₂) (hcompat : AreAgentCompatible D₁ D₂)
    (vec : Interaction (EI.Entity ⊕ (EI.Entity × EI.Entity))
      (EI.InteractionType ⊕ (EI.InteractionType × EI.InteractionType)))
    (hag : vec.agents = (i.1.agents ++ j.1.agents).map Sum.inl)
    (hpr : vec.propagator = Sum.inr (i.1.propagator, j.1.propagator))
    (hCE_pa : ∀ t tSubS tSubA : EI.Time,
      IsStartArrivalEvent D₁.startClock D₁.ongoingClock t tSubS tSubA →
        Sum.elim (fun p ↦ S.activation i p tSubA * S.activation j p tSubA ≠ 0)
          (fun pa ↦ S.activation i pa.1 tSubA * S.activation j pa.2 tSubA ≠ 0) vec.patient)
    (hNE_pa : ∀ t,
      Sum.elim (fun p ↦ S.activation i p t * S.activation j p t ≠ 0 →
          p ∈ D₁.neighborhood t ∪ D₂.neighborhood t)
        (fun pa ↦ S.activation i pa.1 t * S.activation j pa.2 t ≠ 0 →
          pa.1 ∈ D₁.neighborhood t ∧ pa.2 ∈ D₂.neighborhood t ∧
            S.activation i pa.1 t ≠ 0 ∧ S.activation j pa.2 t ≠ 0) vec.patient) :
    InteractionRunData (pairVectorStateSystem S i j vec) (extVectorIxOf EI vec) :=
  extVectorRunData D₁ vec (fun p ↦ S.ProperState p.1 × S.ProperState p.2)
    (fun p t ↦ (S.properState p.1 t, S.properState p.2 t))
    (S.Resource i × S.Resource j) (fun t ↦ (S.goods i t, S.goods j t))
    (fun e t ↦ S.activation i e t * S.activation j e t)
    (fun p t ↦ S.activation i p.1 t * S.activation j p.2 t)
    (i.1.agents ++ j.1.agents) hag (i.1.propagator, j.1.propagator) hpr
    (fun t ↦ D₁.neighborhood t ∪ D₂.neighborhood t)
    (fun t _ h ↦ h.elim (fun h1 ↦ D₁.neighborhood_subset_active t h1)
      (fun h2 ↦ D₂.neighborhood_subset_active t h2))
    (fun p t ↦ p.1 ∈ D₁.neighborhood t ∧ p.2 ∈ D₂.neighborhood t ∧
      S.activation i p.1 t ≠ 0 ∧ S.activation j p.2 t ≠ 0)
    (fun _ _ h ↦ mul_ne_zero h.2.2.1 h.2.2.2)
    (fun t tSubS tSubA hSA ↦ by
      have hSA₂ : IsStartArrivalEvent D₂.startClock D₂.ongoingClock t tSubS tSubA := by
        rwa [isStartArrivalEvent_iff, ← hsim.1, ← hsim.2, ← isStartArrivalEvent_iff]
      rcases hcompat t tSubS tSubA hSA hSA₂ with ⟨a, ha, h1, h2⟩
      exact ⟨a, ha, mul_ne_zero h1 h2⟩)
    (fun t tSubS tSubA hSA ↦ by
      have hSA₂ : IsStartArrivalEvent D₂.startClock D₂.ongoingClock t tSubS tSubA := by
        rwa [isStartArrivalEvent_iff, ← hsim.1, ← hsim.2, ← isStartArrivalEvent_iff]
      exact ⟨mul_ne_zero (D₁.cause_effect t tSubS tSubA hSA).2.1
          (D₂.cause_effect t tSubS tSubA hSA₂).2.1,
        mul_ne_zero (D₁.cause_effect t tSubS tSubA hSA).2.2.1
          (D₂.cause_effect t tSubS tSubA hSA₂).2.2.1⟩)
    hCE_pa
    (fun t e hent hact ↦ by
      rcases Interaction.mem_entities_iff.mp hent with h_ag | h_pr | h_pa
      · rw [hag] at h_ag; obtain ⟨a, ha, heq⟩ := List.mem_map.mp h_ag
        cases Sum.inl_injective heq
        rcases List.mem_append.mp ha with ha₁ | ha₂
        · exact Or.inl (D₁.active_subset_neighborhood t (StateSystem.mem_activeEntitiesOf_iff.mpr
            ⟨Interaction.agent_mem_entities ha₁, left_ne_zero_of_mul hact⟩))
        · exact Or.inr (D₂.active_subset_neighborhood t (StateSystem.mem_activeEntitiesOf_iff.mpr
            ⟨Interaction.agent_mem_entities ha₂, right_ne_zero_of_mul hact⟩))
      · rw [hpr] at h_pr; cases h_pr
      · have hp := hNE_pa t; rw [h_pa.symm] at hp; exact hp hact)
    (fun t p hent hact ↦ by
      have h1 := left_ne_zero_of_mul hact
      have h2 := right_ne_zero_of_mul hact
      rcases Interaction.mem_entities_iff.mp hent with h_ag | h_pr | h_pa
      · rw [hag] at h_ag; obtain ⟨_, _, hc⟩ := List.mem_map.mp h_ag; cases hc
      · rw [hpr] at h_pr; cases h_pr
        exact ⟨D₁.active_subset_neighborhood t (StateSystem.mem_activeEntitiesOf_iff.mpr
            ⟨Interaction.propagator_mem_entities i.1, h1⟩),
          D₂.active_subset_neighborhood t (StateSystem.mem_activeEntitiesOf_iff.mpr
            ⟨Interaction.propagator_mem_entities j.1, h2⟩), h1, h2⟩
      · have hp := hNE_pa t; rw [h_pa.symm] at hp; exact hp hact)

/-- Full `InteractionRunData` witness for the general pair vector interaction `vectorIx i.1 j.1`. -/
noncomputable def vectorIx_runData {i j : EI.Ix}
    (D₁ : InteractionRunData S i) (D₂ : InteractionRunData S j)
    (hsim : AreSimultaneous D₁ D₂) (hcompat : AreAgentCompatible D₁ D₂) :
    InteractionRunData (pairVectorStateSystem S i j (vectorIx i.1 j.1))
      (extVectorIxOf EI (vectorIx i.1 j.1)) :=
  pairVectorRunDataAux D₁ D₂ hsim hcompat (vectorIx i.1 j.1) rfl rfl
    (fun t tSubS tSubA hSA ↦ by
      have hSA₂ : IsStartArrivalEvent D₂.startClock D₂.ongoingClock t tSubS tSubA := by
        rwa [isStartArrivalEvent_iff, ← hsim.1, ← hsim.2, ← isStartArrivalEvent_iff]
      exact mul_ne_zero (D₁.cause_effect t tSubS tSubA hSA).2.2.2
        (D₂.cause_effect t tSubS tSubA hSA₂).2.2.2)
    (fun t hact ↦ ⟨D₁.active_subset_neighborhood t (StateSystem.mem_activeEntitiesOf_iff.mpr
        ⟨Interaction.patient_mem_entities i.1, left_ne_zero_of_mul hact⟩),
      D₂.active_subset_neighborhood t (StateSystem.mem_activeEntitiesOf_iff.mpr
        ⟨Interaction.patient_mem_entities j.1, right_ne_zero_of_mul hact⟩),
      left_ne_zero_of_mul hact, right_ne_zero_of_mul hact⟩)

/-- Full `InteractionRunData` witness for `samePatientVectorIx i.1 j.1 i.1.patient`. -/
noncomputable def samePatientVectorIx_runData {i j : EI.Ix} (hpq : i.1.patient = j.1.patient)
    (D₁ : InteractionRunData S i) (D₂ : InteractionRunData S j)
    (hsim : AreSimultaneous D₁ D₂) (hcompat : AreAgentCompatible D₁ D₂) :
    InteractionRunData (pairVectorStateSystem S i j (samePatientVectorIx i.1 j.1 i.1.patient))
      (extVectorIxOf EI (samePatientVectorIx i.1 j.1 i.1.patient)) :=
  pairVectorRunDataAux D₁ D₂ hsim hcompat (samePatientVectorIx i.1 j.1 i.1.patient) rfl rfl
    (fun t tSubS tSubA hSA ↦ by
      have hSA₂ : IsStartArrivalEvent D₂.startClock D₂.ongoingClock t tSubS tSubA := by
        rwa [isStartArrivalEvent_iff, ← hsim.1, ← hsim.2, ← isStartArrivalEvent_iff]
      exact mul_ne_zero (D₁.cause_effect t tSubS tSubA hSA).2.2.2
        (hpq ▸ (D₂.cause_effect t tSubS tSubA hSA₂).2.2.2))
    (fun t hact ↦ Or.inl (D₁.active_subset_neighborhood t (StateSystem.mem_activeEntitiesOf_iff.mpr
      ⟨Interaction.patient_mem_entities i.1, left_ne_zero_of_mul hact⟩)))

/-- Product zero resources `Z_i × Z_j ⊆ R_i × R_j` for the pair vector interaction `(i, j)`. -/
theorem vectorIx_hasZeroResources {i j : EI.Ix}
    {Zi : Set (S.Resource i)} {Zj : Set (S.Resource j)}
    (hZi : S.HasZeroResources i Zi) (hZj : S.HasZeroResources j Zj) :
    (pairVectorStateSystem S i j (vectorIx i.1 j.1)).HasZeroResources
      (extVectorIxOf EI (vectorIx i.1 j.1)) (Zi ×ˢ Zj) := by
  refine StateSystem.hasZeroResources_iff.mpr ⟨(StateSystem.hasZeroResources_iff.mp hZi).1.prod
    (StateSystem.hasZeroResources_iff.mp hZj).1, fun t hg ↦ ?_⟩
  change (extVectorStateSystem S (vectorIx i.1 j.1) _ _ _ _ _ _).activation
    (extVectorIxOf EI (vectorIx i.1 j.1)) (Sum.inr (i.1.patient, j.1.patient)) t = 0
  rw [extVectorStateSystem_activation_vec_inr]
  have hgoods :
      (pairVectorStateSystem S i j (vectorIx i.1 j.1)).goods
        (extVectorIxOf EI (vectorIx i.1 j.1)) t = (S.goods i t, S.goods j t) := by
    rw [StateSystem.goods_def]; rfl
  have hg1 : S.goods i t ∈ Zi := by
    have h1 := hg.1
    rw [hgoods] at h1
    exact h1
  rw [(StateSystem.hasZeroResources_iff.mp hZi).2 t hg1, zero_mul]

end PairVector

/-! #### Disjoint-agent vanishing counterexample -/

private def disjointAct (agents : List (Fin 4)) (e : Fin 4) : unitInterval :=
  match agents with
  | [a] =>
    bif a.val == 0 then (bif e.val == 1 then 0 else 1)
    else (bif e.val == 0 then 0 else 1)
  | _ => 0

/-- Four-entity system on `[0, 1]` with two interactions having disjoint agents `0` and `1`. -/
noncomputable abbrev disjointAgentEI : EntityInteractionSystem.{0, 0} where
  Entity := Fin 4
  tst := 0
  tend := ((1 : ℝ) : EReal)
  tst_lt_tend := EReal.coe_lt_coe_iff.mpr (by norm_num)
  InteractionType := PUnit
  interactions := {⟨[(0 : Fin 4)], (2 : Fin 4), PUnit.unit, (3 : Fin 4)⟩,
    ⟨[(1 : Fin 4)], (2 : Fin 4), PUnit.unit, (3 : Fin 4)⟩}

/-- First interaction of `disjointAgentEI`, with agent `0`. -/
noncomputable def disjointAgentIx1 : disjointAgentEI.Ix :=
  ⟨⟨[(0 : Fin 4)], (2 : Fin 4), PUnit.unit, (3 : Fin 4)⟩, Set.mem_insert _ _⟩

/-- Second interaction of `disjointAgentEI`, with agent `1`. -/
noncomputable def disjointAgentIx2 : disjointAgentEI.Ix :=
  ⟨⟨[(1 : Fin 4)], (2 : Fin 4), PUnit.unit, (3 : Fin 4)⟩,
    Set.mem_insert_of_mem _ (Set.mem_singleton _)⟩

/-- State system on `disjointAgentEI` activating disjoint agent sets for the two interactions. -/
noncomputable def disjointAgentState : StateSystem.{0, 0, 0, 0} disjointAgentEI where
  ProperState := fun _ ↦ PUnit
  Resource := fun _ ↦ PUnit
  state := fun e _ ↦
    { activation := fun k ↦ disjointAct k.1.agents e
      propagatorGoods := fun _ ↦ PUnit.unit
      proper := PUnit.unit }

private theorem disjointAgentState_activation (k : disjointAgentEI.Ix) (e : Fin 4)
    (t : disjointAgentEI.Time) :
    disjointAgentState.activation k e t = disjointAct k.1.agents e := by
  rw [StateSystem.activation_def]; rfl

private noncomputable def mkDisjointAgentRunData (k : disjointAgentEI.Ix)
    (ha : ∃ a ∈ k.1.agents, disjointAct k.1.agents a ≠ 0)
    (hpr : disjointAct k.1.agents k.1.propagator ≠ 0)
    (hpa : disjointAct k.1.agents k.1.patient ≠ 0) :
    InteractionRunData disjointAgentState k where
  startClock := clockOfEvents 0 ((1 : ℝ) : EReal) {(0 : ℝ)}
  ongoingClock := clockOfEvents 0 ((1 : ℝ) : EReal) {(0 : ℝ)}
  neighborhood := fun t ↦ disjointAgentState.activeEntitiesOf k t
  isClock_start := isClockFunction_singleton (mem_timeInterval_coe le_rfl (by norm_num))
  isClock_ongoing := isClockFunction_singleton (mem_timeInterval_coe le_rfl (by norm_num))
  start_le_arrival := fun t ht ↦ by
    have h0_mem : (0 : ℝ) ∈ timeInterval 0 ((1 : ℝ) : EReal) :=
      mem_timeInterval_coe le_rfl (by norm_num)
    have h0 : t.1 ≤ 0 :=
      (Set.mem_singleton_iff.mp ((clockOfEvents_eq_self_iff
        (isDiscrContEventSet_singleton h0_mem) t).mp ht)).le
    rw [ht, arrivalTime_singleton h0_mem, ite_eq_left_iff.mpr (fun h ↦ False.elim (h h0))]
    exact EReal.coe_le_coe_iff.mpr h0
  cause_effect := fun _ _ _ _ ↦ by
    rcases ha with ⟨a, ha_mem, ha_act⟩
    simp only [disjointAgentState_activation]
    exact ⟨⟨a, ha_mem, ha_act⟩, hpr, hpr, hpa⟩
  active_subset_neighborhood := fun _ _ h ↦ h
  neighborhood_subset_active := fun t ↦
    disjointAgentState.activeEntitiesOf_subset_activeEntities k t

/-- Run data for `disjointAgentIx1` starting and occurring at `t = 0`. -/
noncomputable def disjointAgentRunData1 :
    InteractionRunData disjointAgentState disjointAgentIx1 :=
  mkDisjointAgentRunData disjointAgentIx1 ⟨(0 : Fin 4), by simp [disjointAgentIx1], one_ne_zero⟩
    one_ne_zero one_ne_zero

/-- Run data for `disjointAgentIx2` starting and occurring simultaneously at `t = 0`. -/
noncomputable def disjointAgentRunData2 :
    InteractionRunData disjointAgentState disjointAgentIx2 :=
  mkDisjointAgentRunData disjointAgentIx2 ⟨(1 : Fin 4), by simp [disjointAgentIx2], one_ne_zero⟩
    one_ne_zero one_ne_zero

theorem disjointAgent_simultaneous :
    AreSimultaneous disjointAgentRunData1 disjointAgentRunData2 := ⟨rfl, rfl⟩

theorem disjointAgent_prod_eq_zero (t : disjointAgentEI.Time) :
    ∀ a ∈ disjointAgentIx1.1.agents ++ disjointAgentIx2.1.agents,
      disjointAgentState.activation disjointAgentIx1 a t *
        disjointAgentState.activation disjointAgentIx2 a t = 0 := by
  intro a ha
  simp only [disjointAgentIx1, disjointAgentIx2, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false] at ha
  rw [disjointAgentState_activation, disjointAgentState_activation]
  rcases ha with rfl | rfl
  · change (1 : unitInterval) * 0 = 0; exact mul_zero _
  · change (0 : unitInterval) * 1 = 0; exact zero_mul _

theorem disjointAgent_not_compatible :
    ¬ AreAgentCompatible disjointAgentRunData1 disjointAgentRunData2 := by
  intro hcompat
  have h0_mem : (0 : ℝ) ∈ timeInterval 0 ((1 : ℝ) : EReal) :=
    mem_timeInterval_coe le_rfl (by norm_num)
  let t0 : disjointAgentEI.Time := ⟨0, h0_mem⟩
  have hSA : IsStartArrivalEvent disjointAgentRunData1.startClock
      disjointAgentRunData1.ongoingClock t0 t0 t0 := by
    rw [isStartArrivalEvent_iff]
    refine ⟨?_, rfl, le_rfl, ?_⟩
    · change clockOfEvents 0 ((1 : ℝ) : EReal) {(0 : ℝ)} t0 = (0 : EReal)
      rw [clockOfEvents_singleton]; simp [t0]
    · change arrivalTime (clockOfEvents 0 ((1 : ℝ) : EReal) {(0 : ℝ)}) t0 = (0 : EReal)
      rw [arrivalTime_singleton h0_mem]; simp [t0]
  rcases hcompat t0 t0 t0 hSA hSA with ⟨a, ha, h1, h2⟩
  exact mul_ne_zero h1 h2 (disjointAgent_prod_eq_zero t0 a ha)

/-! #### Finite-tuple (`Fin h`) simultaneous vector interactions -/

section TupleVector

variable {EI : EntityInteractionSystem.{u, v}} {S : StateSystem.{u, v, uS, uR} EI}

/-- Pairwise simultaneity of a finite family `(D_k)_{k < h}` of interaction run data. -/
def AreTupleSimultaneous {h : ℕ} {f : Fin h → EI.Ix}
    (D : ∀ k : Fin h, InteractionRunData S (f k)) : Prop :=
  ∀ k₁ k₂ : Fin h, AreSimultaneous (D k₁) (D k₂)

theorem areTupleSimultaneous_def {h : ℕ} {f : Fin h → EI.Ix}
    (D : ∀ k : Fin h, InteractionRunData S (f k)) :
    AreTupleSimultaneous D = (∀ k₁ k₂ : Fin h, AreSimultaneous (D k₁) (D k₂)) := by rfl

@[simp]
theorem areTupleSimultaneous_iff {h : ℕ} {f : Fin h → EI.Ix}
    {D : ∀ k : Fin h, InteractionRunData S (f k)} :
    AreTupleSimultaneous D ↔ ∀ k₁ k₂ : Fin h, AreSimultaneous (D k₁) (D k₂) := by rfl

/-- Active-agent compatibility for a finite family `(D_k)_{k < h}`: at every common start-arrival
event `(t_s, t_a)`, some agent in the concatenated agent list is active for all `k`. -/
def AreTupleAgentCompatible {h : ℕ} {f : Fin h → EI.Ix}
    (D : ∀ k : Fin h, InteractionRunData S (f k)) : Prop :=
  ∀ t tSubS tSubA : EI.Time,
    (∀ k : Fin h, IsStartArrivalEvent (D k).startClock (D k).ongoingClock t tSubS tSubA) →
      ∃ a ∈ (List.finRange h).flatMap (fun k ↦ (f k).1.agents),
        ∀ k : Fin h, S.activation (f k) a tSubS ≠ 0

theorem areTupleAgentCompatible_def {h : ℕ} {f : Fin h → EI.Ix}
    (D : ∀ k : Fin h, InteractionRunData S (f k)) :
    AreTupleAgentCompatible D =
      (∀ t tSubS tSubA : EI.Time,
        (∀ k : Fin h, IsStartArrivalEvent (D k).startClock (D k).ongoingClock t tSubS tSubA) →
          ∃ a ∈ (List.finRange h).flatMap (fun k ↦ (f k).1.agents),
            ∀ k : Fin h, S.activation (f k) a tSubS ≠ 0) := by rfl

@[simp]
theorem areTupleAgentCompatible_iff {h : ℕ} {f : Fin h → EI.Ix}
    {D : ∀ k : Fin h, InteractionRunData S (f k)} :
    AreTupleAgentCompatible D ↔
      ∀ t tSubS tSubA : EI.Time,
        (∀ k : Fin h, IsStartArrivalEvent (D k).startClock (D k).ongoingClock t tSubS tSubA) →
          ∃ a ∈ (List.finRange h).flatMap (fun k ↦ (f k).1.agents),
            ∀ k : Fin h, S.activation (f k) a tSubS ≠ 0 := by rfl

/-- Extended state system for an `h`-tuple vector interaction `vec` on `E ⊕ (Fin h → E)` with
product resources `∀ idx : Fin h, R_{f idx}` and product activations. -/
@[expose] noncomputable def tupleVectorStateSystem (S : StateSystem.{u, v, uS, uR} EI)
    {h : ℕ} (f : Fin h → EI.Ix)
    (vec : Interaction (EI.Entity ⊕ (Fin h → EI.Entity))
      (EI.InteractionType ⊕ (Fin h → EI.InteractionType))) :
    StateSystem.{u, v, uS, uR}
      (extVectorEI EI (Fin h → EI.Entity) (Fin h → EI.InteractionType) vec) :=
  extVectorStateSystem S vec (fun tup ↦ ∀ idx : Fin h, S.ProperState (tup idx))
    (fun tup t idx ↦ S.properState (tup idx) t)
    (∀ idx : Fin h, S.Resource (f idx)) (fun t idx ↦ S.goods (f idx) t)
    (fun e t ↦ ∏ idx : Fin h, S.activation (f idx) e t)
    (fun tup t ↦ ∏ idx : Fin h, S.activation (f idx) (tup idx) t)

private noncomputable def tupleVectorRunDataAux {h : ℕ} [NeZero h] {f : Fin h → EI.Ix}
    (D : ∀ k : Fin h, InteractionRunData S (f k))
    (hsim : AreTupleSimultaneous D) (hcompat : AreTupleAgentCompatible D)
    (vec : Interaction (EI.Entity ⊕ (Fin h → EI.Entity))
      (EI.InteractionType ⊕ (Fin h → EI.InteractionType)))
    (hag : vec.agents = ((List.finRange h).flatMap (fun k ↦ (f k).1.agents)).map Sum.inl)
    (hpr : vec.propagator = Sum.inr (fun k ↦ (f k).1.propagator))
    (hCE_pa : ∀ t tSubS tSubA : EI.Time,
      IsStartArrivalEvent (D 0).startClock (D 0).ongoingClock t tSubS tSubA →
        Sum.elim (fun p ↦ ∏ idx : Fin h, S.activation (f idx) p tSubA ≠ 0)
          (fun pa ↦ ∏ idx : Fin h, S.activation (f idx) (pa idx) tSubA ≠ 0) vec.patient)
    (hNE_pa : ∀ t,
      Sum.elim (fun p ↦ (∏ idx : Fin h, S.activation (f idx) p t) ≠ 0 →
          p ∈ ⋃ k : Fin h, (D k).neighborhood t)
        (fun pa ↦ (∏ idx : Fin h, S.activation (f idx) (pa idx) t) ≠ 0 →
          ∀ k : Fin h, pa k ∈ (D k).neighborhood t ∧ S.activation (f k) (pa k) t ≠ 0)
        vec.patient) :
    InteractionRunData (tupleVectorStateSystem S f vec) (extVectorIxOf EI vec) :=
  extVectorRunData (D 0) vec (fun tup ↦ ∀ idx : Fin h, S.ProperState (tup idx))
    (fun tup t idx ↦ S.properState (tup idx) t)
    (∀ idx : Fin h, S.Resource (f idx)) (fun t idx ↦ S.goods (f idx) t)
    (fun e t ↦ ∏ idx : Fin h, S.activation (f idx) e t)
    (fun tup t ↦ ∏ idx : Fin h, S.activation (f idx) (tup idx) t)
    ((List.finRange h).flatMap (fun k ↦ (f k).1.agents)) hag (fun k ↦ (f k).1.propagator) hpr
    (fun t ↦ ⋃ k : Fin h, (D k).neighborhood t)
    (fun t _ h ↦ by
      rcases Set.mem_iUnion.mp h with ⟨k, hk⟩
      exact (D k).neighborhood_subset_active t hk)
    (fun tup t ↦ ∀ k : Fin h, tup k ∈ (D k).neighborhood t ∧ S.activation (f k) (tup k) t ≠ 0)
    (fun _ _ h ↦ Finset.prod_ne_zero_iff.mpr fun k _ ↦ (h k).2)
    (fun t tSubS tSubA hSA ↦ by
      have hSAall : ∀ k : Fin h,
          IsStartArrivalEvent (D k).startClock (D k).ongoingClock t tSubS tSubA := fun k ↦ by
        rwa [isStartArrivalEvent_iff, ← (hsim 0 k).1, ← (hsim 0 k).2, ← isStartArrivalEvent_iff]
      rcases hcompat t tSubS tSubA hSAall with ⟨a, ha, hact⟩
      exact ⟨a, ha, Finset.prod_ne_zero_iff.mpr fun k _ ↦ hact k⟩)
    (fun t tSubS tSubA hSA ↦ by
      have hSAall : ∀ k : Fin h,
          IsStartArrivalEvent (D k).startClock (D k).ongoingClock t tSubS tSubA := fun k ↦ by
        rwa [isStartArrivalEvent_iff, ← (hsim 0 k).1, ← (hsim 0 k).2, ← isStartArrivalEvent_iff]
      exact ⟨Finset.prod_ne_zero_iff.mpr fun k _ ↦
          ((D k).cause_effect t tSubS tSubA (hSAall k)).2.1,
        Finset.prod_ne_zero_iff.mpr fun k _ ↦ ((D k).cause_effect t tSubS tSubA (hSAall k)).2.2.1⟩)
    hCE_pa
    (fun t e hent hact ↦ by
      have hact_k := Finset.prod_ne_zero_iff.mp hact
      rcases Interaction.mem_entities_iff.mp hent with h_ag | h_pr | h_pa
      · rw [hag] at h_ag; obtain ⟨a, ha, heq⟩ := List.mem_map.mp h_ag
        cases Sum.inl_injective heq
        obtain ⟨k, _, hak⟩ := List.mem_flatMap.mp ha
        exact Set.mem_iUnion.mpr ⟨k, (D k).active_subset_neighborhood t
          (StateSystem.mem_activeEntitiesOf_iff.mpr
            ⟨Interaction.agent_mem_entities hak, hact_k k (Finset.mem_univ k)⟩)⟩
      · rw [hpr] at h_pr; cases h_pr
      · have hp := hNE_pa t; rw [h_pa.symm] at hp; exact hp hact)
    (fun t tup hent hact ↦ by
      have hact_k := Finset.prod_ne_zero_iff.mp hact
      rcases Interaction.mem_entities_iff.mp hent with h_ag | h_pr | h_pa
      · rw [hag] at h_ag; obtain ⟨_, _, hc⟩ := List.mem_map.mp h_ag; cases hc
      · rw [hpr] at h_pr; cases h_pr
        intro k
        exact ⟨(D k).active_subset_neighborhood t (StateSystem.mem_activeEntitiesOf_iff.mpr
            ⟨Interaction.propagator_mem_entities (f k).1, hact_k k (Finset.mem_univ k)⟩),
          hact_k k (Finset.mem_univ k)⟩
      · have hp := hNE_pa t; rw [h_pa.symm] at hp; exact hp hact)

/-- Full `InteractionRunData` witness for the general `h`-tuple vector interaction
`tupleVectorIx (fun k ↦ (f k).1)`. -/
noncomputable def tupleVectorIx_runData {h : ℕ} [NeZero h] {f : Fin h → EI.Ix}
    (D : ∀ k : Fin h, InteractionRunData S (f k))
    (hsim : AreTupleSimultaneous D) (hcompat : AreTupleAgentCompatible D) :
    InteractionRunData (tupleVectorStateSystem S f (tupleVectorIx (fun k ↦ (f k).1)))
      (extVectorIxOf EI (tupleVectorIx (fun k ↦ (f k).1))) :=
  tupleVectorRunDataAux D hsim hcompat (tupleVectorIx (fun k ↦ (f k).1)) rfl rfl
    (fun t tSubS tSubA hSA ↦ Finset.prod_ne_zero_iff.mpr fun k _ ↦ by
      have hSAk : IsStartArrivalEvent (D k).startClock (D k).ongoingClock t tSubS tSubA := by
        rwa [isStartArrivalEvent_iff, ← (hsim 0 k).1, ← (hsim 0 k).2, ← isStartArrivalEvent_iff]
      exact ((D k).cause_effect t tSubS tSubA hSAk).2.2.2)
    (fun t hact k ↦ by
      have hk := Finset.prod_ne_zero_iff.mp hact k (Finset.mem_univ k)
      exact ⟨(D k).active_subset_neighborhood t (StateSystem.mem_activeEntitiesOf_iff.mpr
        ⟨Interaction.patient_mem_entities (f k).1, hk⟩), hk⟩)

/-- Full `InteractionRunData` witness for `samePatientTupleVectorIx (fun k ↦ (f k).1) p`. -/
noncomputable def samePatientTupleVectorIx_runData {h : ℕ} [NeZero h] {f : Fin h → EI.Ix}
    {p : EI.Entity} (hp : ∀ k : Fin h, (f k).1.patient = p)
    (D : ∀ k : Fin h, InteractionRunData S (f k))
    (hsim : AreTupleSimultaneous D) (hcompat : AreTupleAgentCompatible D) :
    InteractionRunData (tupleVectorStateSystem S f (samePatientTupleVectorIx (fun k ↦ (f k).1) p))
      (extVectorIxOf EI (samePatientTupleVectorIx (fun k ↦ (f k).1) p)) :=
  tupleVectorRunDataAux D hsim hcompat (samePatientTupleVectorIx (fun k ↦ (f k).1) p) rfl rfl
    (fun t tSubS tSubA hSA ↦ Finset.prod_ne_zero_iff.mpr fun k _ ↦ by
      have hSAk : IsStartArrivalEvent (D k).startClock (D k).ongoingClock t tSubS tSubA := by
        rwa [isStartArrivalEvent_iff, ← (hsim 0 k).1, ← (hsim 0 k).2, ← isStartArrivalEvent_iff]
      rw [← hp k]
      exact ((D k).cause_effect t tSubS tSubA hSAk).2.2.2)
    (fun t hact ↦ by
      have h0 := Finset.prod_ne_zero_iff.mp hact 0 (Finset.mem_univ 0)
      exact Set.mem_iUnion.mpr ⟨0, (D 0).active_subset_neighborhood t
        (StateSystem.mem_activeEntitiesOf_iff.mpr
          ⟨hp 0 ▸ Interaction.patient_mem_entities (f 0).1, hp 0 ▸ h0⟩)⟩)

end TupleVector

end SimultaneousInteractions

end Papers.arxiv_2407_02175
