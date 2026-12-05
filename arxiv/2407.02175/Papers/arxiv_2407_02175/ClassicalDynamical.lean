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
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Classical Continuous and Discrete Dynamical Systems as Interaction Spaces

This module formalizes Subsections 4.1-4.2 and Remark 2.1(f) (`eq:DDS`) of Paolo Giordano's
*Interaction spaces: towards a universal mathematical theory of complex systems*
(`arXiv:2407.02175v1`) under standard Lean axioms:

1. **Unbounded-horizon obstruction**: by `not_isDiscrContEventSet_Ici`, `[t_st, +∞)` fails
   Definition 3.5(i), so the ongoing identity clock requires a finite horizon `[t_st, b]`.
2. **Continuous ODEs** (Subsection 4.1): canonical `odeEI`, `odeState`, `odeRunData`,
   `odeTransition`, `odeEvolution`, `odeInteractionSpace`; closed-form `firstArrival`,
   `activePatientInteractions`, and `restrictedNeighState`; FTC equivalence on `[t_st, b]`;
   and `derivWithin` recovery of `(F, x₀)` on `[t_st, b] ×ˢ U`.
3. **Discrete dynamical systems** (Remark 2.1(f) `eq:DDS` and Subsection 4.2): piecewise
   `ddsTransition` on `[0, N + 1]`, overlap consistency at `s = k + 1`, stepwise equivalence,
   `ddsEvolution`, `ddsInteractionSpace`, and injective recovery of `(V_F, x₀)`.

## Source correspondence

- `IS.tex`, Rem. 2.1(f) (`\label{enu:EE-dynSys}`, lines 790-806)
- `IS.tex`, Subsec. 4.1 (lines 1678-1734) and Subsec. 4.2 (lines 1735-1745)
-/

public section

namespace Papers.arxiv_2407_02175

/-! ### Unbounded-horizon obstruction for the ongoing clock -/

/-- `[t_st, +∞)` is not a discrete/continuous event set, so the continuous-ODE ongoing event set
requires a finite horizon `b`. -/
theorem ode_ongoing_not_isDiscrContEventSet_top (tst : ℝ) :
    ¬ IsDiscrContEventSet tst ⊤ (timeInterval tst ⊤) := by
  rw [timeInterval_top_eq_Ici]; exact not_isDiscrContEventSet_Ici tst ⊤ tst

/-- On `[t_st, +∞)`, `t ↦ t` is not an `IsClockFunction`. -/
theorem ode_ongoing_not_isClockFunction_top (tst : ℝ) :
    ¬ IsClockFunction tst ⊤ (fun t : TimePoint tst ⊤ ↦ (t.1 : EReal)) := by
  intro hτ; rw [isClockFunction_iff] at hτ; rcases hτ.2 with ⟨T, hT, hEq⟩
  have hIci : clockEventSet (fun t : TimePoint tst ⊤ ↦ (t.1 : EReal)) = Set.Ici tst := by
    ext s; rw [mem_clockEventSet_iff]
    exact ⟨fun ⟨t, ht⟩ ↦ EReal.coe_eq_coe_iff.mp ht ▸ (mem_timeInterval_iff.mp t.2).1,
      fun hs ↦ ⟨⟨s, mem_timeInterval_iff.mpr ⟨hs, le_top⟩⟩, rfl⟩⟩
  rw [hEq, clockEventSet_clockOfEvents hT] at hIci
  exact not_isDiscrContEventSet_Ici tst ⊤ tst (hIci ▸ hT)

/-! ### Canonical single-entity interaction system and run data -/

/-- Unique elementary interaction `p --(p, ds)--> p` of a one-entity dynamical system. -/
def dsInteraction : Interaction Unit Unit where
  agents := [()]; propagator := (); interactionType := (); patient := ()

/-- Canonical one-entity `EntityInteractionSystem` on `[t_st, b]` (`t_st < b`). -/
abbrev odeEI {tst b : ℝ} (hlt : tst < b) : EntityInteractionSystem.{0, 0} where
  Entity := Unit; tst := tst; tend := (b : EReal)
  tst_lt_tend := EReal.coe_lt_coe_iff.mpr hlt
  InteractionType := Unit; interactions := {dsInteraction}

private def odeIx {tst b : ℝ} (hlt : tst < b) : (odeEI hlt).Ix := ⟨dsInteraction, rfl⟩

private theorem odeIx_eq {tst b : ℝ} (hlt : tst < b) (i : (odeEI hlt).Ix) : i = odeIx hlt :=
  Subtype.ext i.2

/-- Full state of the single entity with activation `1`, trivial goods `()`, and proper `v`. -/
abbrev odeFullState {tst b : ℝ} (hlt : tst < b) (n : ℕ) (v : EuclideanSpace ℝ (Fin n)) :
    EntityFullState (odeEI hlt) (fun _ ↦ EuclideanSpace ℝ (Fin n)) (fun _ ↦ Unit) () where
  activation := fun _ ↦ 1; propagatorGoods := fun _ ↦ (); proper := v

/-- Canonical `StateSystem` on `odeEI hlt` driven by trajectory `x`. -/
abbrev odeState {tst b : ℝ} {n : ℕ} (hlt : tst < b)
    (x : TimePoint tst (b : EReal) → EuclideanSpace ℝ (Fin n)) :
    StateSystem.{0, 0, 0, 0} (odeEI hlt) where
  ProperState := fun _ ↦ EuclideanSpace ℝ (Fin n)
  Resource := fun _ ↦ Unit
  state := fun _ t ↦ odeFullState hlt n (x t)

@[simp] theorem odeState_state {tst b : ℝ} {n : ℕ} {hlt : tst < b}
    {x : TimePoint tst (b : EReal) → EuclideanSpace ℝ (Fin n)} (t : TimePoint tst (b : EReal)) :
    (odeState hlt x).state () t = odeFullState hlt n (x t) := by rfl

theorem odeState_properState {tst b : ℝ} {n : ℕ} {hlt : tst < b}
    {x : TimePoint tst (b : EReal) → EuclideanSpace ℝ (Fin n)} (t : TimePoint tst (b : EReal)) :
    (odeState hlt x).properState () t = x t := by
  rw [StateSystem.properState_def, odeState_state]

private theorem clockOfEvents_singleton_tst {tst b : ℝ} (hlt : tst < b)
    (t : TimePoint tst (b : EReal)) :
    clockOfEvents tst (b : EReal) {tst} t = if t.1 = tst then (tst : EReal) else ⊤ := by
  have hdc := isDiscrContEventSet_singleton
    (tst_mem_timeInterval (EReal.coe_le_coe_iff.mpr hlt.le))
  split_ifs with ht
  · rw [(clockOfEvents_eq_self_iff hdc t).mpr (Set.mem_singleton_iff.mpr ht), ht]
  · refine clockOfEvents_eq_top_of_empty fun s hs ↦ ?_
    rw [Set.mem_singleton_iff.mp hs]
    exact lt_of_le_of_ne (mem_timeInterval_iff.mp t.2).1 (fun heq ↦ ht heq.symm)

private theorem arrivalTime_timeInterval_coe {tst b : ℝ} (hlt : tst < b)
    (t : TimePoint tst (b : EReal)) :
    arrivalTime (fun u : TimePoint tst (b : EReal) ↦ (u.1 : EReal)) t = (tst : EReal) := by
  rw [arrivalTime_of_coe (u := t.1) rfl]
  have hset : clockEventSet (fun u : TimePoint tst (b : EReal) ↦ (u.1 : EReal)) =
      Set.Icc tst b := by
    ext s; rw [mem_clockEventSet_iff]
    exact ⟨fun ⟨u, hu⟩ ↦ EReal.coe_eq_coe_iff.mp hu ▸ (timeInterval_coe_eq_Icc tst b ▸ u.2),
      fun hs ↦ ⟨⟨s, timeInterval_coe_eq_Icc tst b ▸ hs⟩, rfl⟩⟩
  have hcomp : connectedComponentIn (Set.Icc tst b) t.1 = Set.Icc tst b :=
    Set.Subset.antisymm (connectedComponentIn_subset _ _)
      (isPreconnected_Icc.subset_connectedComponentIn (timeInterval_coe_eq_Icc tst b ▸ t.2)
        Set.Subset.rfl)
  rw [hset, hcomp, csInf_Icc hlt.le]

/-- Canonical `InteractionRunData` for `odeState hlt x` with `T^s = {t_st}`, `T^o = [t_st, b]`,
and `N(t) = {()}`. -/
noncomputable def odeRunData {tst b : ℝ} {n : ℕ} (hlt : tst < b)
    (x : TimePoint tst (b : EReal) → EuclideanSpace ℝ (Fin n))
    (_i : (odeEI hlt).Ix) : InteractionRunData (odeState hlt x) _i where
  startClock := clockOfEvents tst (b : EReal) {tst}
  ongoingClock := fun t ↦ (t.1 : EReal); neighborhood := fun _ ↦ Set.univ
  isClock_start :=
    isClockFunction_singleton (tst_mem_timeInterval (EReal.coe_le_coe_iff.mpr hlt.le))
  isClock_ongoing := isClockFunction_timeInterval_coe hlt
  start_le_arrival t ht := by
    rw [clockOfEvents_singleton_tst hlt t] at ht; split_ifs at ht with hts
    · rw [clockOfEvents_singleton_tst hlt t, ite_eq_left_iff.mpr (fun h ↦ (h hts).elim),
        arrivalTime_timeInterval_coe hlt t]
    · exact (EReal.top_ne_coe _ ht).elim
  cause_effect _ _ _ _ := by
    have h1 : (1 : unitInterval) ≠ 0 := fun h ↦ one_ne_zero (congrArg Subtype.val h)
    rw [odeIx_eq hlt _i]; simp only [StateSystem.activation_def]
    exact ⟨⟨(), List.mem_singleton.mpr rfl, h1⟩, h1, h1, h1⟩
  active_subset_neighborhood _ := Set.subset_univ _
  neighborhood_subset_active t _ _ := by
    rw [StateSystem.mem_activeEntities_iff]
    exact ⟨odeIx hlt, by
      rw [StateSystem.activation_def, odeState_state]
      exact fun h ↦ one_ne_zero (congrArg Subtype.val h)⟩

@[simp] theorem odeRunData_startClock_apply {tst b : ℝ} {n : ℕ} (hlt : tst < b)
    (x : TimePoint tst (b : EReal) → EuclideanSpace ℝ (Fin n)) (i : (odeEI hlt).Ix)
    (t : TimePoint tst (b : EReal)) :
    (odeRunData hlt x i).startClock t = if t.1 = tst then (tst : EReal) else ⊤ :=
  clockOfEvents_singleton_tst hlt t

theorem odeRunData_arrivalClock_apply {tst b : ℝ} {n : ℕ} (hlt : tst < b)
    (x : TimePoint tst (b : EReal) → EuclideanSpace ℝ (Fin n)) (i : (odeEI hlt).Ix)
    (t : TimePoint tst (b : EReal)) :
    (odeRunData hlt x i).arrivalClock t = (tst : EReal) := by
  rw [InteractionRunData.arrivalClock_apply]; exact arrivalTime_timeInterval_coe hlt t

@[simp] theorem odeRunData_neighborhood_apply {tst b : ℝ} {n : ℕ} (hlt : tst < b)
    (x : TimePoint tst (b : EReal) → EuclideanSpace ℝ (Fin n)) (i : (odeEI hlt).Ix)
    (t : TimePoint tst (b : EReal)) : (odeRunData hlt x i).neighborhood t = Set.univ := by rfl

/-- Closed-form formula for the first arrival time `t^1(t)` of `odeRunData`. -/
@[simp] theorem firstArrival_odeRunData {tst b : ℝ} {n : ℕ} (hlt : tst < b)
    (x : TimePoint tst (b : EReal) → EuclideanSpace ℝ (Fin n)) (t : TimePoint tst (b : EReal)) :
    firstArrival (odeRunData hlt x) t = if t.1 = tst then (tst : EReal) else ⊤ := by
  rw [firstArrival_def]; split_ifs with ht
  · have hS : {y : EReal | ∃ i : (odeEI hlt).Ix, (odeRunData hlt x i).startClock t = (t.1 : EReal)
        ∧ y = (odeRunData hlt x i).arrivalClock t} = {(tst : EReal)} := by
      ext y; simp only [Set.mem_singleton_iff, odeRunData_startClock_apply, ht, ↓reduceIte,
        odeRunData_arrivalClock_apply]
      exact ⟨fun ⟨_, _, hy⟩ ↦ hy, fun hy ↦ ⟨odeIx hlt, trivial, hy⟩⟩
    rw [hS, sInf_singleton]
  · have hS : {y : EReal | ∃ i : (odeEI hlt).Ix, (odeRunData hlt x i).startClock t = (t.1 : EReal)
        ∧ y = (odeRunData hlt x i).arrivalClock t} = ∅ := by
      ext y; simp only [Set.mem_empty_iff_false, iff_false, odeRunData_startClock_apply, ht,
        ↓reduceIte]; rintro ⟨_, htop, _⟩; exact EReal.top_ne_coe _ htop
    rw [hS, sInf_empty]

/-- For any `Δ ≥ 0`, `I_p(t)` is `Set.univ` at `t = t_st` and `∅` for `t > t_st`. -/
theorem activePatientInteractions_odeRunData {tst b : ℝ} {n : ℕ} (hlt : tst < b)
    (x : TimePoint tst (b : EReal) → EuclideanSpace ℝ (Fin n)) {Δ : EReal} (hΔ : 0 ≤ Δ)
    (t : TimePoint tst (b : EReal)) :
    activePatientInteractions (odeRunData hlt x) Δ () t =
      if t.1 = tst then Set.univ else ∅ := by
  ext i; rw [mem_activePatientInteractions_iff, firstArrival_odeRunData,
    odeRunData_arrivalClock_apply]
  have hp : i.1.patient = () := congrArg Interaction.patient (congrArg Subtype.val (odeIx_eq hlt i))
  split_ifs with ht
  · have hle : (tst : EReal) ≤ (tst : EReal) + Δ := by
      simpa using add_le_add_right hΔ (tst : EReal)
    simp [hp, hle]
  · simp only [Set.mem_empty_iff_false, iff_false, not_and]; intro htop _ _
    exact EReal.coe_ne_top _ (top_le_iff.mp htop)

theorem activePatientInteractions_odeRunData_nonempty_iff {tst b : ℝ} {n : ℕ} (hlt : tst < b)
    (x : TimePoint tst (b : EReal) → EuclideanSpace ℝ (Fin n)) {Δ : EReal} (hΔ : 0 ≤ Δ)
    (t : TimePoint tst (b : EReal)) :
    (activePatientInteractions (odeRunData hlt x) Δ () t).Nonempty ↔ t.1 = tst := by
  rw [activePatientInteractions_odeRunData hlt x hΔ t]; split_ifs with ht
  · exact ⟨fun _ ↦ ht, fun _ ↦ ⟨odeIx hlt, Set.mem_univ _⟩⟩
  · simp [ht]

private theorem inPatientNeighDomain_odeRunData_of_le {tst b : ℝ} {n : ℕ} (hlt : tst < b)
    (x : TimePoint tst (b : EReal) → EuclideanSpace ℝ (Fin n))
    {s τ : TimePoint tst (b : EReal)} (hτs : τ.1 ≤ s.1) :
    InPatientNeighDomain (odeRunData hlt x) () s τ () := by
  rw [inPatientNeighDomain_iff_of_le hτs]
  refine ⟨(odeEI hlt).startTime, odeIx hlt, rfl, ?_, Set.mem_univ _, ?_⟩
  · rw [odeRunData_arrivalClock_apply, EntityInteractionSystem.coe_startTime]
  · rw [EntityInteractionSystem.coe_startTime]; exact (mem_timeInterval_iff.mp τ.2).1

/-- Closed-form formula for the restricted neighborhood state `n_p x_s(τ, ())`. -/
@[simp] theorem restrictedNeighState_odeRunData_apply {tst b : ℝ} {n : ℕ} (hlt : tst < b)
    (x : TimePoint tst (b : EReal) → EuclideanSpace ℝ (Fin n)) (t s τ : TimePoint tst (b : EReal)) :
    restrictedNeighState (odeRunData hlt x) () t s τ () =
      if t.1 = tst ∧ τ.1 ≤ s.1 then some (odeFullState hlt n (x τ)) else none := by
  split_ifs with h
  · have hfa : firstArrival (odeRunData hlt x) t ≤ (τ.1 : EReal) := by
      rw [firstArrival_odeRunData, ite_eq_left_iff.mpr (fun hn ↦ (hn h.1).elim),
        EReal.coe_le_coe_iff]; exact (mem_timeInterval_iff.mp τ.2).1
    rw [restrictedNeighState_apply_of_mem hfa h.2 (inPatientNeighDomain_odeRunData_of_le hlt x h.2),
      odeState_state]
  · apply restrictedNeighState_apply_of_not_mem; rintro ⟨hfa, hτs, _⟩
    rw [firstArrival_odeRunData] at hfa; split_ifs at hfa with ht
    · exact h ⟨ht, hτs⟩
    · exact EReal.coe_ne_top _ (top_le_iff.mp hfa)

/-! ### Continuous dynamical systems (ODEs) -/

/-- Clamp `s : ℝ` into `TimePoint tst (b : EReal)` via `max tst (min b s)`. -/
def clampToTime {tst b : ℝ} (hlt : tst < b) (s : ℝ) : TimePoint tst (b : EReal) :=
  ⟨max tst (min b s), mem_timeInterval_iff.mpr
    ⟨le_max_left _ _, EReal.coe_le_coe_iff.mpr (max_le hlt.le (min_le_left _ _))⟩⟩

@[simp] theorem clampToTime_coe_of_mem {tst b : ℝ} (hlt : tst < b) {s : ℝ}
    (hs : s ∈ Set.Icc tst b) : (clampToTime hlt s).1 = s := by
  change max tst (min b s) = s; rw [min_eq_right hs.2, max_eq_right hs.1]

/-- Extract the proper state from a `PartialHistory` at time `τ`, defaulting to `fallback`. -/
def properFromHistory {tst b : ℝ} {hlt : tst < b} {n : ℕ}
    {x : TimePoint tst (b : EReal) → EuclideanSpace ℝ (Fin n)}
    (h : PartialHistory (odeState hlt x)) (fallback : EuclideanSpace ℝ (Fin n))
    (τ : TimePoint tst (b : EReal)) : EuclideanSpace ℝ (Fin n) :=
  match h τ () with | some st => st.proper | none => fallback

@[simp] theorem properFromHistory_some {tst b : ℝ} {hlt : tst < b} {n : ℕ}
    {x : TimePoint tst (b : EReal) → EuclideanSpace ℝ (Fin n)}
    {h : PartialHistory (odeState hlt x)} {fallback : EuclideanSpace ℝ (Fin n)}
    {τ : TimePoint tst (b : EReal)}
    {st : EntityFullState (odeEI hlt) (odeState hlt x).ProperState (odeState hlt x).Resource ()}
    (hst : h τ () = some st) : properFromHistory h fallback τ = st.proper := by
  simp [properFromHistory, hst]

theorem properFromHistory_restrictedNeighState {tst b : ℝ} {n : ℕ} (hlt : tst < b)
    (x : TimePoint tst (b : EReal) → EuclideanSpace ℝ (Fin n))
    (fallback : EuclideanSpace ℝ (Fin n)) {t s τ : TimePoint tst (b : EReal)}
    (ht : t.1 = tst) (hτs : τ.1 ≤ s.1) :
    properFromHistory (restrictedNeighState (odeRunData hlt x) () t s) fallback τ = x τ :=
  properFromHistory_some (st := odeFullState hlt n (x τ)) (by
    rw [restrictedNeighState_odeRunData_apply, ite_eq_left_iff.mpr (fun hn ↦ (hn ⟨ht, hτs⟩).elim)])

/-- Constant partial history assigning proper state `y` at every instant. -/
def constProperHistory {tst b : ℝ} {hlt : tst < b} {n : ℕ}
    {x : TimePoint tst (b : EReal) → EuclideanSpace ℝ (Fin n)}
    (y : EuclideanSpace ℝ (Fin n)) : PartialHistory (odeState hlt x) :=
  fun _ _ ↦ some (odeFullState hlt n y)

@[simp] theorem properFromHistory_constProperHistory {tst b : ℝ} {hlt : tst < b} {n : ℕ}
    {x : TimePoint tst (b : EReal) → EuclideanSpace ℝ (Fin n)}
    (y fallback : EuclideanSpace ℝ (Fin n)) (τ : TimePoint tst (b : EReal)) :
    properFromHistory (constProperHistory (hlt := hlt) (x := x) y) fallback τ = y :=
  properFromHistory_some (st := odeFullState hlt n y) rfl

/-- Continuous ODE transition `f_p(s, h) := h(t_st) + ∫ τ in t_st..s, F(τ, h(τ))`. -/
noncomputable def odeTransition {tst b : ℝ} {n : ℕ} (hlt : tst < b)
    (F : ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (x : TimePoint tst (b : EReal) → EuclideanSpace ℝ (Fin n))
    (_p _ω : Unit) (s : TimePoint tst (b : EReal)) (h : PartialHistory (odeState hlt x)) :
    EntityFullState (odeEI hlt) (fun _ ↦ EuclideanSpace ℝ (Fin n)) (fun _ ↦ Unit) () :=
  odeFullState hlt n <| properFromHistory h x₀ (odeEI hlt).startTime +
    ∫ τ in tst..s.1, F (τ, properFromHistory h x₀ (clampToTime hlt τ))

theorem odeTransition_proper_apply {tst b : ℝ} {n : ℕ} (hlt : tst < b)
    (F : ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (x : TimePoint tst (b : EReal) → EuclideanSpace ℝ (Fin n))
    (s : TimePoint tst (b : EReal)) (h : PartialHistory (odeState hlt x)) :
    (odeTransition hlt F x₀ x () () s h).proper =
      properFromHistory h x₀ (odeEI hlt).startTime +
        ∫ τ in tst..s.1, F (τ, properFromHistory h x₀ (clampToTime hlt τ)) := by rfl

theorem odeTransition_measurable_proper {tst b : ℝ} {n : ℕ} (hlt : tst < b)
    (F : ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (x : TimePoint tst (b : EReal) → EuclideanSpace ℝ (Fin n))
    (p : Unit) (s : TimePoint tst (b : EReal)) (h : PartialHistory (odeState hlt x)) :
    Measurable (fun ω ↦ (odeTransition hlt F x₀ x p ω s h).proper) := by exact measurable_const

@[simp] theorem odeTransition_proper_constProperHistory {tst b : ℝ} {n : ℕ} (hlt : tst < b)
    (F : ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (x : TimePoint tst (b : EReal) → EuclideanSpace ℝ (Fin n))
    (s : TimePoint tst (b : EReal)) (y : EuclideanSpace ℝ (Fin n)) :
    (odeTransition hlt F x₀ x () () s (constProperHistory y)).proper =
      y + ∫ τ in tst..s.1, F (τ, y) := by
  rw [odeTransition_proper_apply,
    properFromHistory_constProperHistory (hlt := hlt) (x := x) y x₀]
  simp only [properFromHistory_constProperHistory (hlt := hlt) (x := x) y x₀]

theorem odeTransition_proper_restrictedNeighState {tst b : ℝ} {n : ℕ} (hlt : tst < b)
    (F : ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (x_ext : ℝ → EuclideanSpace ℝ (Fin n))
    {t s : TimePoint tst (b : EReal)} (ht : t.1 = tst) :
    (odeTransition hlt F x₀ (fun u ↦ x_ext u.1) () () s
      (restrictedNeighState (odeRunData hlt fun u ↦ x_ext u.1) () t s)).proper =
      x_ext tst + ∫ τ in tst..s.1, F (τ, x_ext τ) := by
  have hs : s.1 ∈ Set.Icc tst b := timeInterval_coe_eq_Icc tst b ▸ s.2
  rw [odeTransition_proper_apply, properFromHistory_restrictedNeighState hlt _ x₀ ht
    (by rw [EntityInteractionSystem.coe_startTime]; exact hs.1),
    EntityInteractionSystem.coe_startTime]
  congr 1; refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
  rw [Set.uIcc_of_le hs.1] at hτ
  have hτ_icc : τ ∈ Set.Icc tst b := ⟨hτ.1, hτ.2.trans hs.2⟩
  rw [properFromHistory_restrictedNeighState hlt _ x₀ ht
    (by rw [clampToTime_coe_of_mem hlt hτ_icc]; exact hτ.2), clampToTime_coe_of_mem hlt hτ_icc]

/-- Fundamental Theorem of Calculus equivalence on `[t_st, b]` for continuous ODEs. -/
theorem ode_hasDerivWithinAt_iff_evolutionEq {tst b : ℝ} {n : ℕ} (hlt : tst < b)
    {U : Set (EuclideanSpace ℝ (Fin n))}
    {F : ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF : ContinuousOn F (Set.Icc tst b ×ˢ U)) (x₀ : EuclideanSpace ℝ (Fin n))
    (x_ext : ℝ → EuclideanSpace ℝ (Fin n)) (hx_mem : ∀ s ∈ Set.Icc tst b, x_ext s ∈ U)
    (hx_cont : ContinuousOn x_ext (Set.Icc tst b)) :
    (x_ext tst = x₀ ∧
        ∀ s ∈ Set.Icc tst b, HasDerivWithinAt x_ext (F (s, x_ext s)) (Set.Icc tst b) s) ↔
      (x_ext tst = x₀ ∧
        ∀ p : (odeEI hlt).Entity, ∃ ω : Unit, ∀ (t s : (odeEI hlt).Time),
          firstArrival (odeRunData hlt fun u ↦ x_ext u.1) t < ⊤ →
          (activePatientInteractions (odeRunData hlt fun u ↦ x_ext u.1)
            ((b - tst : ℝ) : EReal) p t).Nonempty →
          firstArrival (odeRunData hlt fun u ↦ x_ext u.1) t ≤ (s.1 : EReal) →
          (s.1 : EReal) ≤ firstArrival (odeRunData hlt fun u ↦ x_ext u.1) t +
            ((b - tst : ℝ) : EReal) →
          firstArrival (odeRunData hlt fun u ↦ x_ext u.1) t + ((b - tst : ℝ) : EReal) ≤
            (odeEI hlt).tend →
            (odeState hlt fun u ↦ x_ext u.1).state p s =
              odeTransition hlt F x₀ (fun u ↦ x_ext u.1) p ω s
                (restrictedNeighState (odeRunData hlt fun u ↦ x_ext u.1) p t s)) := by
  let x : TimePoint tst (b : EReal) → EuclideanSpace ℝ (Fin n) := fun u ↦ x_ext u.1
  have hg_cont : ContinuousOn (fun τ ↦ F (τ, x_ext τ)) (Set.Icc tst b) :=
    hF.comp (continuousOn_id.prodMk hx_cont) fun τ hτ ↦ ⟨hτ, hx_mem τ hτ⟩
  constructor
  · rintro ⟨hinit, hderiv⟩; refine ⟨hinit, fun p ↦ ⟨(), fun t s hfa _ _ _ _ ↦ ?_⟩⟩
    have ht : t.1 = tst := by
      rw [firstArrival_odeRunData] at hfa; by_contra hne
      rw [ite_eq_right_iff.mpr (fun heq ↦ (hne heq).elim)] at hfa
      exact (lt_irrefl (⊤ : EReal) hfa).elim
    apply EntityFullState.ext; · ext; rfl
    · funext; rfl
    · have hs : s.1 ∈ Set.Icc tst b := timeInterval_coe_eq_Icc tst b ▸ s.2
      have hint : IntervalIntegrable (fun τ ↦ F (τ, x_ext τ)) MeasureTheory.volume tst s.1 :=
        (hg_cont.mono (Set.uIcc_subset_Icc (Set.left_mem_Icc.mpr hlt.le) hs)).intervalIntegrable
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1
        (hx_cont.mono (Set.Icc_subset_Icc_right hs.2))
        (fun τ hτ ↦ (hderiv τ ⟨hτ.1.le, hτ.2.le.trans hs.2⟩).hasDerivAt (mem_nhds_iff.mpr
          ⟨Set.Ioo tst s.1, fun z hz ↦ ⟨hz.1.le, hz.2.le.trans hs.2⟩, isOpen_Ioo, hτ⟩)) hint
      rw [odeState_state, odeTransition_proper_restrictedNeighState hlt F x₀ x_ext ht,
        hftc, add_sub_cancel]
  · rintro ⟨hinit, hev⟩; rcases hev () with ⟨ω, hω⟩
    have hint_eq : ∀ s ∈ Set.Icc tst b, x_ext s = x_ext tst + ∫ τ in tst..s, F (τ, x_ext τ) := by
      intro s hs
      have hfa : firstArrival (odeRunData hlt x) (odeEI hlt).startTime = (tst : EReal) := by
        simp [EntityInteractionSystem.coe_startTime]
      have hact : (activePatientInteractions (odeRunData hlt x)
          ((b - tst : ℝ) : EReal) () (odeEI hlt).startTime).Nonempty :=
        (activePatientInteractions_odeRunData_nonempty_iff hlt x
          (EReal.coe_nonneg.mpr (sub_nonneg.mpr hlt.le)) _).mpr
          (EntityInteractionSystem.coe_startTime _)
      have hsum : (tst : EReal) + ((b - tst : ℝ) : EReal) = (b : EReal) := by
        rw [← EReal.coe_add, add_sub_cancel]
      have heq := hω (odeEI hlt).startTime ⟨s, timeInterval_coe_eq_Icc tst b ▸ hs⟩
        (by rw [hfa]; exact EReal.coe_lt_top _) hact
        (by rw [hfa, EReal.coe_le_coe_iff]; exact hs.1)
        (by rw [hfa, hsum, EReal.coe_le_coe_iff]; exact hs.2) (by rw [hfa, hsum])
      have hprop := congrArg EntityFullState.proper heq; rw [odeState_state] at hprop
      exact hprop.trans (odeTransition_proper_restrictedNeighState hlt F x₀ x_ext
        (s := ⟨s, timeInterval_coe_eq_Icc tst b ▸ hs⟩) (t := (odeEI hlt).startTime)
        (EntityInteractionSystem.coe_startTime _))
    refine ⟨hinit, fun s hs ↦ ?_⟩
    have hfact : Fact (s ∈ Set.Icc tst b) := ⟨hs⟩
    have hint : IntervalIntegrable (fun τ ↦ F (τ, x_ext τ)) MeasureTheory.volume tst s :=
      (hg_cont.mono (Set.uIcc_subset_Icc (Set.left_mem_Icc.mpr hlt.le) hs)).intervalIntegrable
    have hmeas : StronglyMeasurableAtFilter (fun τ ↦ F (τ, x_ext τ))
        (nhdsWithin s (Set.Icc tst b)) MeasureTheory.volume :=
      hg_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc s
    exact ((intervalIntegral.integral_hasDerivWithinAt_right (s := Set.Icc tst b)
      hint hmeas (hg_cont s hs)).const_add (x_ext tst)).congr
      (fun u hu ↦ hint_eq u hu) (hint_eq s hs)

/-- Canonical `EvolutionSystem` on `[t_st, b]` for any ODE solution `x_ext` starting at `x₀`. -/
@[expose] noncomputable def odeEvolution {tst b : ℝ} {n : ℕ} (hlt : tst < b)
    {U : Set (EuclideanSpace ℝ (Fin n))}
    {F : ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF : ContinuousOn F (Set.Icc tst b ×ˢ U)) (x₀ : EuclideanSpace ℝ (Fin n))
    (x_ext : ℝ → EuclideanSpace ℝ (Fin n)) (hx_init : x_ext tst = x₀)
    (hx_mem : ∀ s ∈ Set.Icc tst b, x_ext s ∈ U) (hx_cont : ContinuousOn x_ext (Set.Icc tst b))
    (hx_ode : ∀ s ∈ Set.Icc tst b, HasDerivWithinAt x_ext (F (s, x_ext s)) (Set.Icc tst b) s) :
    EvolutionSystem.{0, 0, 0, 0, 0} (odeRunData hlt fun u ↦ x_ext u.1) where
  delta := ((b - tst : ℝ) : EReal); delta_nonneg := EReal.coe_nonneg.mpr (sub_nonneg.mpr hlt.le)
  SampleSpace := fun _ ↦ Unit; prob := fun _ ↦ MeasureTheory.Measure.dirac ()
  transition := odeTransition hlt F x₀ (fun u ↦ x_ext u.1)
  measurable_transition_proper := fun p _ s ↦ odeTransition_measurable_proper hlt F x₀ _ p s _
  evolution_eq :=
    ((ode_hasDerivWithinAt_iff_evolutionEq hlt hF x₀ x_ext hx_mem hx_cont).mp
      ⟨hx_init, hx_ode⟩).2

/-- Complete `InteractionSpace` representing a continuous ODE system on `[t_st, b]`. -/
@[expose] noncomputable def odeInteractionSpace {tst b : ℝ} {n : ℕ} (hlt : tst < b)
    {U : Set (EuclideanSpace ℝ (Fin n))}
    {F : ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF : ContinuousOn F (Set.Icc tst b ×ˢ U)) (x₀ : EuclideanSpace ℝ (Fin n))
    (x_ext : ℝ → EuclideanSpace ℝ (Fin n)) (hx_init : x_ext tst = x₀)
    (hx_mem : ∀ s ∈ Set.Icc tst b, x_ext s ∈ U) (hx_cont : ContinuousOn x_ext (Set.Icc tst b))
    (hx_ode : ∀ s ∈ Set.Icc tst b, HasDerivWithinAt x_ext (F (s, x_ext s)) (Set.Icc tst b) s) :
    InteractionSpace.{0, 0, 0, 0, 0} where
  entities := odeEI hlt; states := odeState hlt (fun u ↦ x_ext u.1)
  runData := odeRunData hlt (fun u ↦ x_ext u.1)
  evolution := odeEvolution hlt hF x₀ x_ext hx_init hx_mem hx_cont hx_ode

theorem odeTransition_hasDerivWithinAt {tst b : ℝ} {n : ℕ} (hlt : tst < b)
    {U : Set (EuclideanSpace ℝ (Fin n))}
    {F : ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF : ContinuousOn F (Set.Icc tst b ×ˢ U)) (x₀ : EuclideanSpace ℝ (Fin n))
    (x : TimePoint tst (b : EReal) → EuclideanSpace ℝ (Fin n))
    {t : ℝ} (ht : t ∈ Set.Icc tst b) {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ U) :
    HasDerivWithinAt (fun s ↦ (odeTransition hlt F x₀ x () () (clampToTime hlt s)
      (constProperHistory y)).proper) (F (t, y)) (Set.Icc tst b) t := by
  have hg_cont : ContinuousOn (fun τ ↦ F (τ, y)) (Set.Icc tst b) :=
    hF.comp (continuousOn_id.prodMk continuousOn_const) fun τ hτ ↦ ⟨hτ, hy⟩
  have hfact : Fact (t ∈ Set.Icc tst b) := ⟨ht⟩
  have hint : IntervalIntegrable (fun τ ↦ F (τ, y)) MeasureTheory.volume tst t :=
    (hg_cont.mono (Set.uIcc_subset_Icc (Set.left_mem_Icc.mpr hlt.le) ht)).intervalIntegrable
  have hmeas : StronglyMeasurableAtFilter (fun τ ↦ F (τ, y))
      (nhdsWithin t (Set.Icc tst b)) MeasureTheory.volume :=
    hg_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t
  exact ((intervalIntegral.integral_hasDerivWithinAt_right (s := Set.Icc tst b)
    hint hmeas (hg_cont t ht)).const_add y).congr
    (fun s hs ↦ by rw [odeTransition_proper_constProperHistory, clampToTime_coe_of_mem hlt hs])
    (by rw [odeTransition_proper_constProperHistory, clampToTime_coe_of_mem hlt ht])

/-- Differentiating `(odeEvolution ...).transition` on constant histories recovers `F(t, y)` on
`[t_st, b] ×ˢ U` (including boundary points `t_st` and `b`). -/
theorem odeEvolution_derivWithin_eq {tst b : ℝ} {n : ℕ} (hlt : tst < b)
    {U : Set (EuclideanSpace ℝ (Fin n))}
    {F : ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF : ContinuousOn F (Set.Icc tst b ×ˢ U)) (x₀ : EuclideanSpace ℝ (Fin n))
    (x_ext : ℝ → EuclideanSpace ℝ (Fin n)) (hx_init : x_ext tst = x₀)
    (hx_mem : ∀ s ∈ Set.Icc tst b, x_ext s ∈ U) (hx_cont : ContinuousOn x_ext (Set.Icc tst b))
    (hx_ode : ∀ s ∈ Set.Icc tst b, HasDerivWithinAt x_ext (F (s, x_ext s)) (Set.Icc tst b) s)
    {t : ℝ} (ht : t ∈ Set.Icc tst b) {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ U) :
    derivWithin (fun s ↦ ((odeEvolution hlt hF x₀ x_ext hx_init hx_mem hx_cont hx_ode).transition
      () () (clampToTime hlt s) (constProperHistory y)).proper) (Set.Icc tst b) t = F (t, y) :=
  (odeTransition_hasDerivWithinAt hlt hF x₀ (fun u ↦ x_ext u.1) ht hy).derivWithin
    (uniqueDiffOn_Icc hlt t ht)

/-- Injective embedding of continuous ODE data `(F, x₀)` on `[t_st, b] ×ˢ U` into the
interaction-space representation. -/
theorem odeInteractionSpace_injective {tst b : ℝ} {n : ℕ} (hlt : tst < b)
    {U : Set (EuclideanSpace ℝ (Fin n))}
    {F₁ F₂ : ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF₁ : ContinuousOn F₁ (Set.Icc tst b ×ˢ U)) (hF₂ : ContinuousOn F₂ (Set.Icc tst b ×ˢ U))
    {x₀₁ x₀₂ : EuclideanSpace ℝ (Fin n)} {x_ext₁ x_ext₂ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hx_init₁ : x_ext₁ tst = x₀₁) (hx_init₂ : x_ext₂ tst = x₀₂)
    (hx_mem₁ : ∀ s ∈ Set.Icc tst b, x_ext₁ s ∈ U) (hx_mem₂ : ∀ s ∈ Set.Icc tst b, x_ext₂ s ∈ U)
    (hx_cont₁ : ContinuousOn x_ext₁ (Set.Icc tst b))
    (hx_cont₂ : ContinuousOn x_ext₂ (Set.Icc tst b))
    (hx_ode₁ : ∀ s ∈ Set.Icc tst b, HasDerivWithinAt x_ext₁ (F₁ (s, x_ext₁ s)) (Set.Icc tst b) s)
    (hx_ode₂ : ∀ s ∈ Set.Icc tst b, HasDerivWithinAt x_ext₂ (F₂ (s, x_ext₂ s)) (Set.Icc tst b) s)
    (h_init : (odeInteractionSpace hlt hF₁ x₀₁ x_ext₁ hx_init₁ hx_mem₁ hx_cont₁
        hx_ode₁).states.properState () (odeEI hlt).startTime =
      (odeInteractionSpace hlt hF₂ x₀₂ x_ext₂ hx_init₂ hx_mem₂ hx_cont₂
        hx_ode₂).states.properState () (odeEI hlt).startTime)
    (h_trans : ∀ (s : (odeEI hlt).Time) (y : EuclideanSpace ℝ (Fin n)), y ∈ U →
      ((odeInteractionSpace hlt hF₁ x₀₁ x_ext₁ hx_init₁ hx_mem₁ hx_cont₁
          hx_ode₁).evolution.transition () () s (constProperHistory y)).proper =
        ((odeInteractionSpace hlt hF₂ x₀₂ x_ext₂ hx_init₂ hx_mem₂ hx_cont₂
          hx_ode₂).evolution.transition () () s (constProperHistory y)).proper) :
    x₀₁ = x₀₂ ∧ Set.EqOn F₁ F₂ (Set.Icc tst b ×ˢ U) := by
  refine ⟨?_, fun ⟨t, y⟩ ⟨ht, hy⟩ ↦ ?_⟩
  · dsimp only [odeInteractionSpace] at h_init
    rw [odeState_properState, odeState_properState, EntityInteractionSystem.coe_startTime,
      hx_init₁, hx_init₂] at h_init; exact h_init
  · have hfun : (fun s ↦ ((odeEvolution hlt hF₁ x₀₁ x_ext₁ hx_init₁ hx_mem₁ hx_cont₁
        hx_ode₁).transition () () (clampToTime hlt s) (constProperHistory y)).proper) =
        (fun s ↦ ((odeEvolution hlt hF₂ x₀₂ x_ext₂ hx_init₂ hx_mem₂ hx_cont₂
        hx_ode₂).transition () () (clampToTime hlt s) (constProperHistory y)).proper) :=
      funext fun s ↦ h_trans (clampToTime hlt s) y hy
    rw [← odeEvolution_derivWithin_eq hlt hF₁ x₀₁ x_ext₁ hx_init₁ hx_mem₁ hx_cont₁ hx_ode₁ ht hy,
      ← odeEvolution_derivWithin_eq hlt hF₂ x₀₂ x_ext₂ hx_init₂ hx_mem₂ hx_cont₂ hx_ode₂ ht hy,
      hfun]

/-- Non-vacuity witness: a constant vector field `F(t, y) = v` with linear trajectory
`x_ext(s) = x₀ + (s - t_st) • v` yields an `InteractionSpace`. -/
noncomputable def odeConstExample {tst b : ℝ} (hlt : tst < b) {n : ℕ}
    (x₀ v : EuclideanSpace ℝ (Fin n)) : InteractionSpace.{0, 0, 0, 0, 0} :=
  odeInteractionSpace hlt (continuousOn_const : ContinuousOn (fun _ ↦ v)
      (Set.Icc tst b ×ˢ Set.univ)) x₀ (fun s ↦ x₀ + (s - tst) • v) (by simp)
    (fun _ _ ↦ Set.mem_univ _) (continuous_const.add ((continuous_id.sub continuous_const).smul
      continuous_const)).continuousOn
    (fun s _ ↦ by
      simpa using ((((hasDerivAt_id s).sub_const tst).smul_const v).const_add x₀).hasDerivWithinAt)

/-! ### Discrete dynamical systems -/

/-- Canonical `EntityInteractionSystem` on `[0, N + 1]` for discrete dynamical systems. -/
abbrev ddsEI (N : ℕ) : EntityInteractionSystem.{0, 0} := odeEI (Nat.cast_add_one_pos N)

/-- Natural time instant `k ∈ [0, N + 1]` embedded into `(ddsEI N).Time`. -/
def ddsTime (N k : ℕ) (hk : k ≤ N + 1) : (ddsEI N).Time :=
  ⟨(k : ℝ), mem_timeInterval_iff.mpr ⟨Nat.cast_nonneg k,
    EReal.coe_le_coe_iff.mpr (by exact_mod_cast hk)⟩⟩

@[simp] theorem coe_ddsTime (N k : ℕ) (hk : k ≤ N + 1) :
    ((ddsTime N k hk : (ddsEI N).Time) : ℝ) = (k : ℝ) := by rfl

private theorem ddsTime_floor_le {N : ℕ} (s : (ddsEI N).Time) : Nat.floor s.1 ≤ N + 1 := by
  have hs_le : s.1 ≤ ((N + 1 : ℕ) : ℝ) := by
    simpa using EReal.coe_le_coe_iff.mp (mem_timeInterval_iff.mp s.2).2
  exact Nat.floor_le_of_le hs_le

/-- Piecewise transition function `f_p(s, h)` implementing `eq:DDS` on `[0, N + 1]`. -/
noncomputable def ddsTransition {n : ℕ} (N : ℕ)
    (F : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (x : (ddsEI N).Time → EuclideanSpace ℝ (Fin n))
    (_p _ω : Unit) (s : (ddsEI N).Time) (h : PartialHistory (odeState (Nat.cast_add_one_pos N) x)) :
    EntityFullState (ddsEI N) (fun _ ↦ EuclideanSpace ℝ (Fin n)) (fun _ ↦ Unit) () :=
  odeFullState (Nat.cast_add_one_pos N) n <|
    if Nat.floor s.1 = 0 then x₀
    else F (Nat.floor s.1 - 1) (properFromHistory h x₀ (ddsTime N (Nat.floor s.1 - 1)
      (Nat.le_trans (Nat.sub_le _ _) (ddsTime_floor_le s))))

theorem ddsTransition_measurable_proper {n : ℕ} (N : ℕ)
    (F : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (x : (ddsEI N).Time → EuclideanSpace ℝ (Fin n))
    (p : Unit) (s : (ddsEI N).Time) (h : PartialHistory (odeState (Nat.cast_add_one_pos N) x)) :
    Measurable (fun ω ↦ (ddsTransition N F x₀ x p ω s h).proper) := by exact measurable_const

theorem ddsTransition_on_Ico_zero {n : ℕ} (N : ℕ)
    (F : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (x : (ddsEI N).Time → EuclideanSpace ℝ (Fin n))
    (h : PartialHistory (odeState (Nat.cast_add_one_pos N) x)) {s : (ddsEI N).Time} (hs : s.1 < 1) :
    (ddsTransition N F x₀ x () () s h).proper = x₀ := by
  simp [ddsTransition, Nat.floor_eq_zero.mpr hs]

private theorem ddsTransition_eq_of_floor {n : ℕ} (N : ℕ)
    (F : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (x : (ddsEI N).Time → EuclideanSpace ℝ (Fin n))
    (h : PartialHistory (odeState (Nat.cast_add_one_pos N) x)) {s : (ddsEI N).Time}
    {m : ℕ} (hm_pos : 0 < m) (hm_le : m ≤ N + 1) (hfl : Nat.floor s.1 = m) :
    (ddsTransition N F x₀ x () () s h).proper =
      F (m - 1) (properFromHistory h x₀
        (ddsTime N (m - 1) (Nat.le_trans (Nat.sub_le _ _) hm_le))) := by
  have hm : Nat.floor s.1 ≠ 0 := by omega
  change (if Nat.floor s.1 = 0 then x₀ else _) = _
  rw [ite_eq_right_iff.mpr (fun heq ↦ (hm heq).elim)]
  congr 1; · omega
  · congr 1; apply Subtype.ext; simp [hfl]

theorem ddsTransition_at_succ {n : ℕ} (N : ℕ)
    (F : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (x : (ddsEI N).Time → EuclideanSpace ℝ (Fin n))
    (h : PartialHistory (odeState (Nat.cast_add_one_pos N) x)) {k : ℕ} (hk : k ≤ N)
    {s : (ddsEI N).Time} (hs : s.1 = (k : ℝ) + 1) :
    (ddsTransition N F x₀ x () () s h).proper =
      F k (properFromHistory h x₀ (ddsTime N k (Nat.le_succ_of_le hk))) :=
  ddsTransition_eq_of_floor N F x₀ x h (Nat.succ_pos k) (Nat.succ_le_succ hk)
    (by rw [hs]; simpa using Nat.floor_natCast (R := ℝ) (k + 1))

theorem ddsTransition_on_Ico_pos {n : ℕ} (N : ℕ)
    (F : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (x : (ddsEI N).Time → EuclideanSpace ℝ (Fin n))
    (h : PartialHistory (odeState (Nat.cast_add_one_pos N) x)) {k : ℕ} (hk_pos : 0 < k)
    (hk_le : k ≤ N + 1) {s : (ddsEI N).Time} (hsL : (k : ℝ) ≤ s.1) (hsR : s.1 < (k : ℝ) + 1) :
    (ddsTransition N F x₀ x () () s h).proper =
      F (k - 1) (properFromHistory h x₀
        (ddsTime N (k - 1) (Nat.le_trans (Nat.sub_le _ _) hk_le))) :=
  ddsTransition_eq_of_floor N F x₀ x h hk_pos hk_le
    ((Nat.floor_eq_iff (mem_timeInterval_iff.mp s.2).1).mpr ⟨hsL, hsR⟩)

/-- Overlap consistency at integer times `s = k + 1`: the `[k + 1, k + 2)` branch of `eq:DDS`
matches the point branch `s = k + 1`. -/
theorem ddsTransition_overlap_consistency {n : ℕ} (N : ℕ)
    (F : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (x : (ddsEI N).Time → EuclideanSpace ℝ (Fin n))
    (h : PartialHistory (odeState (Nat.cast_add_one_pos N) x)) {k : ℕ} (hk : k ≤ N)
    {s : (ddsEI N).Time} (hsL : ((k + 1 : ℕ) : ℝ) ≤ s.1) (hsR : s.1 < ((k + 1 : ℕ) : ℝ) + 1) :
    (ddsTransition N F x₀ x () () s h).proper =
      (ddsTransition N F x₀ x () () (ddsTime N (k + 1) (Nat.succ_le_succ hk)) h).proper := by
  rw [ddsTransition_on_Ico_pos N F x₀ x h (Nat.succ_pos k) (Nat.succ_le_succ hk) hsL hsR,
    ddsTransition_at_succ N F x₀ x h hk (by simp)]
  simp

/-- Step-function interpolation `s ↦ seq ⌊s⌋₊` of a discrete sequence `seq : ℕ → ℝⁿ`. -/
noncomputable def ddsInterp {n : ℕ} (N : ℕ) (seq : ℕ → EuclideanSpace ℝ (Fin n))
    (s : (ddsEI N).Time) : EuclideanSpace ℝ (Fin n) :=
  seq (Nat.floor s.1)

@[simp] theorem ddsInterp_apply {n : ℕ} (N : ℕ) (seq : ℕ → EuclideanSpace ℝ (Fin n))
    (s : (ddsEI N).Time) : ddsInterp N seq s = seq (Nat.floor s.1) := by rfl

/-- Stepwise equivalence for discrete dynamical systems on `[0, N + 1]`. -/
theorem dds_stepwise_iff_evolutionEq {n : ℕ} (N : ℕ)
    (F : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (seq : ℕ → EuclideanSpace ℝ (Fin n)) :
    (seq 0 = x₀ ∧ ∀ k ≤ N, seq (k + 1) = F k (seq k)) ↔
      ∀ p : (ddsEI N).Entity, ∃ ω : Unit, ∀ (t s : (ddsEI N).Time),
        firstArrival (odeRunData (Nat.cast_add_one_pos N) (ddsInterp N seq)) t < ⊤ →
        (activePatientInteractions (odeRunData (Nat.cast_add_one_pos N) (ddsInterp N seq))
          (((N : ℝ) + 1 : ℝ) : EReal) p t).Nonempty →
        firstArrival (odeRunData (Nat.cast_add_one_pos N) (ddsInterp N seq)) t ≤ (s.1 : EReal) →
        (s.1 : EReal) ≤ firstArrival (odeRunData (Nat.cast_add_one_pos N) (ddsInterp N seq)) t +
          (((N : ℝ) + 1 : ℝ) : EReal) →
        firstArrival (odeRunData (Nat.cast_add_one_pos N) (ddsInterp N seq)) t +
          (((N : ℝ) + 1 : ℝ) : EReal) ≤ (ddsEI N).tend →
          (odeState (Nat.cast_add_one_pos N) (ddsInterp N seq)).state p s =
            ddsTransition N F x₀ (ddsInterp N seq) p ω s
              (restrictedNeighState (odeRunData (Nat.cast_add_one_pos N) (ddsInterp N seq))
                p t s) := by
  let x := ddsInterp N seq; let D := odeRunData (Nat.cast_add_one_pos N) x
  constructor
  · rintro ⟨h0, hstep⟩ p; refine ⟨(), fun t s hfa _ _ _ _ ↦ ?_⟩
    have ht : t.1 = 0 := by
      rw [firstArrival_odeRunData] at hfa; by_contra hne
      rw [ite_eq_right_iff.mpr (fun heq ↦ (hne heq).elim)] at hfa
      exact (lt_irrefl (⊤ : EReal) hfa).elim
    apply EntityFullState.ext; · ext; rfl
    · funext; rfl
    · rw [odeState_state]
      by_cases hm : Nat.floor s.1 = 0
      · rw [ddsTransition_on_Ico_zero N F x₀ x _ (Nat.floor_eq_zero.mp hm), ddsInterp_apply, hm, h0]
      · set m := Nat.floor s.1 - 1
        have hm_succ : Nat.floor s.1 = m + 1 := by omega
        have hm_le_N : m ≤ N := by have hfl := ddsTime_floor_le s; omega
        have hm_le_s : (ddsTime N m (Nat.le_succ_of_le hm_le_N)).1 ≤ s.1 := by
          rw [coe_ddsTime]
          have h1 : (m : ℝ) ≤ (Nat.floor s.1 : ℝ) := by exact_mod_cast Nat.sub_le _ 1
          exact h1.trans (Nat.floor_le (mem_timeInterval_iff.mp s.2).1)
        have hproper : properFromHistory (restrictedNeighState D () t s) x₀
            (ddsTime N m (Nat.le_succ_of_le hm_le_N)) = seq m := by
          rw [properFromHistory_restrictedNeighState (Nat.cast_add_one_pos N) x x₀ ht hm_le_s]
          simp [x, Nat.floor_natCast]
        have htrans : (ddsTransition N F x₀ x () () s (restrictedNeighState D () t s)).proper =
            F m (properFromHistory (restrictedNeighState D () t s) x₀
              (ddsTime N m (Nat.le_succ_of_le hm_le_N))) := by
          change (if Nat.floor s.1 = 0 then x₀ else _) = _
          rw [ite_eq_right_iff.mpr (fun heq ↦ (hm heq).elim)]
        rw [htrans, hproper, ddsInterp_apply, hm_succ, hstep m hm_le_N]
  · intro hev; rcases hev () with ⟨ω, hω⟩
    have hfa0 : firstArrival D (ddsEI N).startTime = (0 : EReal) := by
      simp [D, EntityInteractionSystem.coe_startTime]
    have hact0 : (activePatientInteractions D (((N : ℝ) + 1 : ℝ) : EReal) ()
        (ddsEI N).startTime).Nonempty :=
      (activePatientInteractions_odeRunData_nonempty_iff (Nat.cast_add_one_pos N) x
        (EReal.coe_nonneg.mpr (Nat.cast_add_one_pos N).le) _).mpr
        (EntityInteractionSystem.coe_startTime _)
    have hsum : (0 : EReal) + (((N : ℝ) + 1 : ℝ) : EReal) = (((N : ℝ) + 1 : ℝ) : EReal) :=
      zero_add _
    refine ⟨?_, fun k hk ↦ ?_⟩
    · have hst_le : ((ddsEI N).startTime.1 : EReal) ≤ (((N : ℝ) + 1 : ℝ) : EReal) := by
        rw [EntityInteractionSystem.coe_startTime, EReal.coe_le_coe_iff]
        exact (Nat.cast_add_one_pos N).le
      have heq0 := hω (ddsEI N).startTime (ddsEI N).startTime
        (by rw [hfa0]; exact EReal.coe_lt_top _) hact0
        (by simp [EntityInteractionSystem.coe_startTime])
        (by rw [hfa0, hsum]; exact hst_le) (by rw [hfa0, hsum])
      have hprop0 := congrArg EntityFullState.proper heq0
      rw [odeState_state, ddsTransition_on_Ico_zero N F x₀ x _
        (by simp [EntityInteractionSystem.coe_startTime, zero_lt_one])] at hprop0
      simpa [x, EntityInteractionSystem.coe_startTime] using hprop0
    · let s := ddsTime N (k + 1) (Nat.succ_le_succ hk)
      have heqk := hω (ddsEI N).startTime s (by rw [hfa0]; exact EReal.coe_lt_top _) hact0
        (by rw [hfa0]; exact EReal.coe_le_coe_iff.mpr (mem_timeInterval_iff.mp s.2).1)
        (by rw [hfa0, hsum]; exact (mem_timeInterval_iff.mp s.2).2) (by rw [hfa0, hsum])
      have hpropk := congrArg EntityFullState.proper heqk
      rw [odeState_state, ddsTransition_at_succ N F x₀ x _ hk (by simp [s])] at hpropk
      have hproper : properFromHistory (restrictedNeighState D () (ddsEI N).startTime s) x₀
          (ddsTime N k (Nat.le_succ_of_le hk)) = seq k := by
        rw [properFromHistory_restrictedNeighState (Nat.cast_add_one_pos N) x x₀
          (EntityInteractionSystem.coe_startTime _) (by simp [s])]
        simp [x, Nat.floor_natCast]
      rw [hproper] at hpropk
      have hfl : Nat.floor s.1 = k + 1 := by dsimp only [s]; rw [coe_ddsTime, Nat.floor_natCast]
      simpa [x, hfl] using hpropk

/-- Canonical recursive orbit `x(0) = x₀`, `x(k + 1) = F(k, x(k))` of a discrete system. -/
def ddsOrbit {n : ℕ} (F : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) : ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => x₀ | k + 1 => F k (ddsOrbit F x₀ k)

@[simp] theorem ddsOrbit_zero {n : ℕ}
    (F : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) : ddsOrbit F x₀ 0 = x₀ := by rfl

@[simp] theorem ddsOrbit_succ {n : ℕ}
    (F : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    ddsOrbit F x₀ (k + 1) = F k (ddsOrbit F x₀ k) := by rfl

/-- Canonical `EvolutionSystem` on `[0, N + 1]` with `Δ = N + 1` for discrete `(F, x₀)`. -/
@[expose] noncomputable def ddsEvolution {n : ℕ} (N : ℕ)
    (F : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    EvolutionSystem.{0, 0, 0, 0, 0}
      (odeRunData (Nat.cast_add_one_pos N) (ddsInterp N (ddsOrbit F x₀))) where
  delta := (((N : ℝ) + 1 : ℝ) : EReal)
  delta_nonneg := EReal.coe_nonneg.mpr (Nat.cast_add_one_pos N).le
  SampleSpace := fun _ ↦ Unit; prob := fun _ ↦ MeasureTheory.Measure.dirac ()
  transition := ddsTransition N F x₀ (ddsInterp N (ddsOrbit F x₀))
  measurable_transition_proper := fun p _ s ↦ ddsTransition_measurable_proper N F x₀ _ p s _
  evolution_eq := (dds_stepwise_iff_evolutionEq N F x₀ (ddsOrbit F x₀)).mp
    ⟨ddsOrbit_zero F x₀, fun k _ ↦ ddsOrbit_succ F x₀ k⟩

/-- Complete `InteractionSpace` representing a discrete dynamical system `(F, x₀)` on
`[0, N + 1]`. -/
@[expose] noncomputable def ddsInteractionSpace {n : ℕ} (N : ℕ)
    (F : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) : InteractionSpace.{0, 0, 0, 0, 0} where
  entities := ddsEI N; states := odeState (Nat.cast_add_one_pos N) (ddsInterp N (ddsOrbit F x₀))
  runData := odeRunData (Nat.cast_add_one_pos N) (ddsInterp N (ddsOrbit F x₀))
  evolution := ddsEvolution N F x₀

/-- The set `V_F = {F(k, y) | k ≤ N, y ∈ ℝⁿ}` of transition values of a discrete system. -/
def ddsValueSet {n : ℕ} (N : ℕ) (F : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin n)) := {v | ∃ k ≤ N, ∃ y, v = F k y}

@[simp] theorem mem_ddsValueSet_iff {n : ℕ} {N : ℕ}
    {F : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {v : EuclideanSpace ℝ (Fin n)} : v ∈ ddsValueSet N F ↔ ∃ k ≤ N, ∃ y, v = F k y := Iff.rfl

@[simp] theorem ddsInteractionSpace_transition_at_zero {n : ℕ} (N : ℕ)
    (F : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x₀ y : EuclideanSpace ℝ (Fin n)) :
    ((ddsInteractionSpace N F x₀).evolution.transition () ()
      (ddsTime N 0 (Nat.zero_le _)) (constProperHistory y)).proper = x₀ :=
  ddsTransition_on_Ico_zero N F x₀ _ _ (by simp)

@[simp] theorem ddsInteractionSpace_transition_at_succ {n : ℕ} (N : ℕ)
    (F : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x₀ y : EuclideanSpace ℝ (Fin n)) {k : ℕ} (hk : k ≤ N) :
    ((ddsInteractionSpace N F x₀).evolution.transition () ()
      (ddsTime N (k + 1) (Nat.succ_le_succ hk)) (constProperHistory y)).proper = F k y := by
  dsimp only [ddsInteractionSpace, ddsEvolution]
  rw [ddsTransition_at_succ N F x₀ _ _ hk (by simp)]; simp

/-- Injective embedding of discrete dynamical system data `(V_F, x₀)` (and `(F(k, y))_{k ≤ N}`)
into the interaction-space representation. -/
theorem ddsInteractionSpace_injective {n : ℕ} (N : ℕ)
    (F₁ F₂ : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x₀₁ x₀₂ : EuclideanSpace ℝ (Fin n))
    (h_trans : ∀ (s : (ddsEI N).Time) (y : EuclideanSpace ℝ (Fin n)),
      ((ddsInteractionSpace N F₁ x₀₁).evolution.transition () () s
          (constProperHistory y)).proper =
        ((ddsInteractionSpace N F₂ x₀₂).evolution.transition () () s
          (constProperHistory y)).proper) :
    x₀₁ = x₀₂ ∧ (∀ k ≤ N, ∀ y, F₁ k y = F₂ k y) ∧ ddsValueSet N F₁ = ddsValueSet N F₂ := by
  have hx₀ : x₀₁ = x₀₂ := by
    have h0 := h_trans (ddsTime N 0 (Nat.zero_le _)) 0
    rw [ddsInteractionSpace_transition_at_zero, ddsInteractionSpace_transition_at_zero] at h0
    dsimp only [ddsInteractionSpace] at h0; exact h0
  have hF : ∀ k ≤ N, ∀ y, F₁ k y = F₂ k y := by
    intro k hk y
    have hk' := h_trans (ddsTime N (k + 1) (Nat.succ_le_succ hk)) y
    rw [ddsInteractionSpace_transition_at_succ _ _ _ _ hk,
      ddsInteractionSpace_transition_at_succ _ _ _ _ hk] at hk'
    dsimp only [ddsInteractionSpace] at hk'; exact hk'
  refine ⟨hx₀, hF, ?_⟩; ext v; simp only [mem_ddsValueSet_iff]
  constructor <;> rintro ⟨k, hk, y, rfl⟩ <;> exact ⟨k, hk, y, by simp [hF k hk y]⟩

end Papers.arxiv_2407_02175
