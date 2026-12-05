module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markó Horváth, Tamás Kis, Péter Györgyi, "A
   cost function approximation method for dynamic vehicle routing with docking and LIFO
   constraints", arXiv:2405.01915, https://arxiv.org/abs/2405.01915, DOI:
   https://doi.org/10.1016/j.multra.2025.100194. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_01915.ProblemInstance
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.List.Sort

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multi-Port FCFS Factory Docking Queues

Formalization of the multi-port first-come-first-served (FCFS) factory docking queue,
the zero-waiting criterion when ports match or exceed fleet size, and the four-vehicle two-port
queueing example from Markó Horváth, Tamás Kis, and Péter Györgyi, *A cost function approximation
method for dynamic vehicle routing with docking and LIFO constraints* (`arXiv:2405.01915v1`,
`dpdp_arxiv.tex`).

## Main declarations

- **Multi-port FCFS docking queue**: `Papers.arxiv_2405_01915.ReservationEntry`,
  `Papers.arxiv_2405_01915.IsSortedReservation`,
  `Papers.arxiv_2405_01915.IsActiveReservationAt`,
  `Papers.arxiv_2405_01915.dockingWaitingTime`,
  `Papers.arxiv_2405_01915.dockingDepartureTime`,
  `Papers.arxiv_2405_01915.dockingWaitingTime_antitone_ports`,
  `Papers.arxiv_2405_01915.dockingDepartureTime_antitone_ports`,
  `Papers.arxiv_2405_01915.insertReservation`,
  `Papers.arxiv_2405_01915.pruneFinishedReservations`,
  `Papers.arxiv_2405_01915.arriveAtFactory`.
- **Zero-waiting theorem & worked example**:
  `Papers.arxiv_2405_01915.dockingWaitingTime_eq_zero_of_card_le_ports`,
  `Papers.arxiv_2405_01915.RoutingInstance.dockingWaitingTime_eq_zero_of_card_le_portCount`,
  `Papers.arxiv_2405_01915.figExPorts_arrival_sequence`.

## Source correspondence

Corresponds to `dpdp_arxiv.tex`:
- Appendix A (`\label{sec:apx:serving}`, lines 1788–1880): sorted reservation lists
  (`ReservationEntry`, `IsSortedReservation`, `IsActiveReservationAt`), FCFS docking waiting
  and departure times (`dockingWaitingTime`, `dockingDepartureTime`), ordered insertion
  (`insertReservation`), pruning (`pruneFinishedReservations`), arrival transition
  (`arriveAtFactory`), and the 4-vehicle, 2-port example (`\label{fig:ex:ports}`,
  `figExPorts_arrival_sequence`).
- Section 5.3.1 (line 1456): zero-waiting criterion when `Fintype.card V ≤ c`
  (`dockingWaitingTime_eq_zero_of_card_le_ports`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_01915

section DockingQueue

/-- An entry in a factory's docking reservation list recording a vehicle and its earliest
departure time. -/
@[ext]
structure ReservationEntry (V : Type*) where
  /-- Vehicle occupying or queued for a port. -/
  vehicle : V
  /-- Earliest departure time `td` of the vehicle at this factory. -/
  departureTime : ℝ

variable {V : Type*}

/-- Predicate asserting that a reservation list is sorted in non-decreasing departure-time
order. -/
def IsSortedReservation (L : List (ReservationEntry V)) : Prop :=
  L.Pairwise fun a b ↦ a.departureTime ≤ b.departureTime

/-- Definitional unfolding of `IsSortedReservation`. -/
theorem isSortedReservation_def (L : List (ReservationEntry V)) :
    IsSortedReservation L = L.Pairwise fun a b ↦ a.departureTime ≤ b.departureTime := rfl

@[simp, grind =]
theorem isSortedReservation_iff (L : List (ReservationEntry V)) :
    IsSortedReservation L ↔ L.Pairwise fun a b ↦ a.departureTime ≤ b.departureTime := Iff.rfl

/-- Element-wise monotonicity along indices of a sorted reservation list. -/
theorem IsSortedReservation.getElem_le_getElem {L : List (ReservationEntry V)}
    (h : IsSortedReservation L) {i j : ℕ} (hi : i < L.length) (hj : j < L.length)
    (hij : i ≤ j) : L[i].departureTime ≤ L[j].departureTime := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact (List.pairwise_iff_getElem.mp h) i j hi hj hlt

/-- Removing the head of a sorted reservation list preserves sortedness. -/
theorem IsSortedReservation.of_cons {e : ReservationEntry V} {L : List (ReservationEntry V)}
    (h : IsSortedReservation (e :: L)) : IsSortedReservation L :=
  (List.pairwise_cons.mp h).2

/-- Predicate asserting that all entries in `L` have departure time at least `t`. -/
def IsActiveReservationAt (t : ℝ) (L : List (ReservationEntry V)) : Prop :=
  ∀ e ∈ L, t ≤ e.departureTime

/-- Definitional unfolding of `IsActiveReservationAt`. -/
theorem isActiveReservationAt_def (t : ℝ) (L : List (ReservationEntry V)) :
    IsActiveReservationAt t L = ∀ e ∈ L, t ≤ e.departureTime := rfl

@[simp, grind =]
theorem isActiveReservationAt_iff (t : ℝ) (L : List (ReservationEntry V)) :
    IsActiveReservationAt t L ↔ ∀ e ∈ L, t ≤ e.departureTime := Iff.rfl

/-- Cons characterization of `IsActiveReservationAt`. -/
theorem isActiveReservationAt_cons (t : ℝ) (e : ReservationEntry V)
    (L : List (ReservationEntry V)) :
    IsActiveReservationAt t (e :: L) ↔ t ≤ e.departureTime ∧ IsActiveReservationAt t L :=
  List.forall_mem_cons

/-- Active reservations remain active at any earlier time. -/
theorem IsActiveReservationAt.mono {t₁ t₂ : ℝ} {L : List (ReservationEntry V)}
    (ht : t₁ ≤ t₂) (h : IsActiveReservationAt t₂ L) : IsActiveReservationAt t₁ L :=
  fun e he ↦ le_trans ht (h e he)

/-- FCFS docking waiting time for an arrival at time `t` at a factory with `c` ports and
current sorted reservation list `L`: `0` if `L.length < c` (or `c = 0`), and
`L[L.length - c].departureTime - t` (matching 1-indexed `td_{k - c + 1} - t`) when
`0 < c ≤ L.length`. -/
noncomputable def dockingWaitingTime (c : ℕ) (L : List (ReservationEntry V)) (t : ℝ) : ℝ :=
  if h : 0 < c ∧ c ≤ L.length then
    (L[L.length - c]'(by omega)).departureTime - t
  else 0

/-- Definitional unfolding of `dockingWaitingTime`. -/
theorem dockingWaitingTime_def (c : ℕ) (L : List (ReservationEntry V)) (t : ℝ) :
    dockingWaitingTime c L t =
      if h : 0 < c ∧ c ≤ L.length then
        (L[L.length - c]'(by omega)).departureTime - t
      else 0 := rfl

@[simp, grind =]
theorem dockingWaitingTime_zero (L : List (ReservationEntry V)) (t : ℝ) :
    dockingWaitingTime 0 L t = 0 := by
  simp [dockingWaitingTime_def]

@[simp, grind =]
theorem dockingWaitingTime_nil (c : ℕ) (t : ℝ) :
    dockingWaitingTime c ([] : List (ReservationEntry V)) t = 0 := by
  simp only [dockingWaitingTime_def, List.length_nil]
  split_ifs with h
  · omega
  · rfl

/-- When fewer than `c` vehicles are in the reservation list, waiting time is zero. -/
theorem dockingWaitingTime_of_lt {c : ℕ} {L : List (ReservationEntry V)} (t : ℝ)
    (h : L.length < c) : dockingWaitingTime c L t = 0 := by
  rw [dockingWaitingTime_def, dite_eq_right]
  intro hbad
  omega

/-- When `0 < c ≤ L.length`, the waiting time equals `L[L.length - c].departureTime - t`. -/
theorem dockingWaitingTime_of_le {c : ℕ} {L : List (ReservationEntry V)} (t : ℝ)
    (hc : 0 < c) (h : c ≤ L.length) :
    dockingWaitingTime c L t = (L[L.length - c]'(by omega)).departureTime - t :=
  dite_eq_left ⟨hc, h⟩

/-- FCFS earliest departure time for an arrival at time `t` with service time `st` at a
factory with `c` ports and reservation list `L`: `t + st` when `L.length < c` (or `c = 0`),
and `L[L.length - c].departureTime + st` when `0 < c ≤ L.length`. -/
noncomputable def dockingDepartureTime (c : ℕ) (L : List (ReservationEntry V))
    (t st : ℝ) : ℝ :=
  if h : 0 < c ∧ c ≤ L.length then
    (L[L.length - c]'(by omega)).departureTime + st
  else t + st

/-- Definitional unfolding of `dockingDepartureTime`. -/
theorem dockingDepartureTime_def (c : ℕ) (L : List (ReservationEntry V)) (t st : ℝ) :
    dockingDepartureTime c L t st =
      if h : 0 < c ∧ c ≤ L.length then
        (L[L.length - c]'(by omega)).departureTime + st
      else t + st := rfl

@[simp, grind =]
theorem dockingDepartureTime_zero (L : List (ReservationEntry V)) (t st : ℝ) :
    dockingDepartureTime 0 L t st = t + st := by
  simp [dockingDepartureTime_def]

@[simp, grind =]
theorem dockingDepartureTime_nil (c : ℕ) (t st : ℝ) :
    dockingDepartureTime c ([] : List (ReservationEntry V)) t st = t + st := by
  simp only [dockingDepartureTime_def, List.length_nil]
  split_ifs with h
  · omega
  · rfl

/-- When fewer than `c` vehicles are in `L`, earliest departure time is `t + st`. -/
theorem dockingDepartureTime_of_lt {c : ℕ} {L : List (ReservationEntry V)} (t st : ℝ)
    (h : L.length < c) : dockingDepartureTime c L t st = t + st := by
  rw [dockingDepartureTime_def, dite_eq_right]
  intro hbad
  omega

/-- When `0 < c ≤ L.length`, earliest departure time is `L[L.length - c].departureTime + st`. -/
theorem dockingDepartureTime_of_le {c : ℕ} {L : List (ReservationEntry V)} (t st : ℝ)
    (hc : 0 < c) (h : c ≤ L.length) :
    dockingDepartureTime c L t st = (L[L.length - c]'(by omega)).departureTime + st :=
  dite_eq_left ⟨hc, h⟩

/-- Earliest departure time equals arrival time plus waiting time plus service time. -/
theorem dockingDepartureTime_eq_add_waitingTime (c : ℕ) (L : List (ReservationEntry V))
    (t st : ℝ) :
    dockingDepartureTime c L t st = t + dockingWaitingTime c L t + st := by
  rw [dockingDepartureTime_def, dockingWaitingTime_def]
  split_ifs <;> ring

/-- Waiting time is nonnegative whenever all reservations in `L` are active at time `t`. -/
theorem dockingWaitingTime_nonneg {c : ℕ} {L : List (ReservationEntry V)} {t : ℝ}
    (hact : IsActiveReservationAt t L) : 0 ≤ dockingWaitingTime c L t := by
  rw [dockingWaitingTime_def]
  split_ifs with h
  · have hmem : L[L.length - c]'(by omega) ∈ L := List.getElem_mem (by omega)
    linarith [hact _ hmem]
  · exact le_rfl

/-- Earliest departure time is at least `t + st` when all reservations in `L` are active at `t`. -/
theorem add_serviceTime_le_dockingDepartureTime {c : ℕ} {L : List (ReservationEntry V)}
    {t : ℝ} (st : ℝ) (hact : IsActiveReservationAt t L) :
    t + st ≤ dockingDepartureTime c L t st := by
  rw [dockingDepartureTime_eq_add_waitingTime]
  linarith [dockingWaitingTime_nonneg (c := c) hact]

/-- Adding docking ports never increases the FCFS waiting time on a sorted active reservation
list. -/
theorem dockingWaitingTime_antitone_ports {c₁ c₂ : ℕ} {L : List (ReservationEntry V)}
    {t : ℝ} (hc₁ : 0 < c₁) (hc : c₁ ≤ c₂) (hsort : IsSortedReservation L)
    (hact : IsActiveReservationAt t L) :
    dockingWaitingTime c₂ L t ≤ dockingWaitingTime c₁ L t := by
  by_cases h₂ : c₂ ≤ L.length
  · have h₁ : c₁ ≤ L.length := le_trans hc h₂
    have hc₂ : 0 < c₂ := lt_of_lt_of_le hc₁ hc
    rw [dockingWaitingTime_of_le t hc₂ h₂, dockingWaitingTime_of_le t hc₁ h₁]
    have hle := hsort.getElem_le_getElem (i := L.length - c₂) (j := L.length - c₁)
      (by omega) (by omega) (by omega)
    linarith
  · rw [dockingWaitingTime_of_lt t (Nat.lt_of_not_le h₂)]
    exact dockingWaitingTime_nonneg hact

/-- Adding docking ports never increases the earliest departure time on a sorted active
reservation list. -/
theorem dockingDepartureTime_antitone_ports {c₁ c₂ : ℕ} {L : List (ReservationEntry V)}
    {t : ℝ} (st : ℝ) (hc₁ : 0 < c₁) (hc : c₁ ≤ c₂) (hsort : IsSortedReservation L)
    (hact : IsActiveReservationAt t L) :
    dockingDepartureTime c₂ L t st ≤ dockingDepartureTime c₁ L t st := by
  rw [dockingDepartureTime_eq_add_waitingTime, dockingDepartureTime_eq_add_waitingTime]
  linarith [dockingWaitingTime_antitone_ports hc₁ hc hsort hact]

/-- Ordered insertion into a reservation list: inserts `e` at the first position where
`e.departureTime < head.departureTime`, preserving FCFS insertion order on equal departure
times. -/
noncomputable def insertReservation (e : ReservationEntry V) :
    List (ReservationEntry V) → List (ReservationEntry V)
  | [] => [e]
  | b :: L =>
      @ite (List (ReservationEntry V)) (e.departureTime < b.departureTime)
        (Classical.propDecidable _) (e :: b :: L) (b :: insertReservation e L)

/-- Definitional unfolding of `insertReservation`. -/
theorem insertReservation_def (e : ReservationEntry V) (L : List (ReservationEntry V)) :
    insertReservation e L =
      match L with
      | [] => [e]
      | b :: tail =>
          @ite (List (ReservationEntry V)) (e.departureTime < b.departureTime)
            (Classical.propDecidable _) (e :: b :: tail) (b :: insertReservation e tail) := by
  cases L <;> rfl

@[simp, grind =]
theorem insertReservation_nil (e : ReservationEntry V) :
    insertReservation e [] = [e] := rfl

/-- Evaluating `insertReservation` on `b :: L` when `e` departs strictly earlier than `b`. -/
theorem insertReservation_cons_of_lt {e b : ReservationEntry V}
    (L : List (ReservationEntry V)) (h : e.departureTime < b.departureTime) :
    insertReservation e (b :: L) = e :: b :: L := by
  change @ite _ (e.departureTime < b.departureTime) (Classical.propDecidable _) _ _ = _
  exact ite_eq_left h

/-- Evaluating `insertReservation` on `b :: L` when `b` departs no later than `e`. -/
theorem insertReservation_cons_of_le {e b : ReservationEntry V}
    (L : List (ReservationEntry V)) (h : b.departureTime ≤ e.departureTime) :
    insertReservation e (b :: L) = b :: insertReservation e L := by
  change @ite _ (e.departureTime < b.departureTime) (Classical.propDecidable _) _ _ = _
  exact ite_eq_right (not_lt.mpr h)

@[simp, grind =]
theorem length_insertReservation (e : ReservationEntry V) (L : List (ReservationEntry V)) :
    (insertReservation e L).length = L.length + 1 := by
  induction L with
  | nil => simp
  | cons b tail ih =>
      by_cases h : e.departureTime < b.departureTime
      · simp [insertReservation_cons_of_lt tail h]
      · simp [insertReservation_cons_of_le tail (not_lt.mp h), ih]

@[simp, grind =]
theorem mem_insertReservation_iff {x e : ReservationEntry V}
    {L : List (ReservationEntry V)} :
    x ∈ insertReservation e L ↔ x = e ∨ x ∈ L := by
  induction L with
  | nil => simp
  | cons b tail ih =>
      by_cases h : e.departureTime < b.departureTime
      · simp [insertReservation_cons_of_lt tail h]
      · simp [insertReservation_cons_of_le tail (not_lt.mp h), ih, or_left_comm]

/-- `insertReservation e L` is a permutation of `e :: L`. -/
theorem perm_insertReservation (e : ReservationEntry V) (L : List (ReservationEntry V)) :
    (insertReservation e L).Perm (e :: L) := by
  induction L with
  | nil => simp
  | cons b tail ih =>
      by_cases h : e.departureTime < b.departureTime
      · simp [insertReservation_cons_of_lt tail h]
      · rw [insertReservation_cons_of_le tail (not_lt.mp h)]
        exact (ih.cons b).trans (List.Perm.swap e b tail)

/-- Ordered insertion preserves sortedness of a reservation list. -/
theorem IsSortedReservation.insertReservation {e : ReservationEntry V}
    {L : List (ReservationEntry V)} (h : IsSortedReservation L) :
    IsSortedReservation (insertReservation e L) := by
  induction L with
  | nil => simp
  | cons b tail ih =>
      rw [isSortedReservation_iff] at h
      obtain ⟨hb, htail⟩ := List.pairwise_cons.mp h
      by_cases hlt : e.departureTime < b.departureTime
      · rw [insertReservation_cons_of_lt tail hlt, isSortedReservation_iff, List.pairwise_cons]
        refine ⟨fun x hx ↦ ?_, List.pairwise_cons.mpr ⟨hb, htail⟩⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hlt.le
        · exact le_trans hlt.le (hb x hx)
      · have hle : b.departureTime ≤ e.departureTime := not_lt.mp hlt
        rw [insertReservation_cons_of_le tail hle, isSortedReservation_iff, List.pairwise_cons]
        refine ⟨fun x hx ↦ ?_, ih htail⟩
        rcases mem_insertReservation_iff.mp hx with rfl | hx
        · exact hle
        · exact hb x hx

/-- Ordered insertion preserves active reservations at `t` iff `t ≤ e.departureTime`. -/
theorem isActiveReservationAt_insertReservation_iff {t : ℝ} {e : ReservationEntry V}
    {L : List (ReservationEntry V)} :
    IsActiveReservationAt t (insertReservation e L) ↔
      t ≤ e.departureTime ∧ IsActiveReservationAt t L := by
  simp only [isActiveReservationAt_iff, mem_insertReservation_iff]
  constructor
  · intro h
    exact ⟨h e (Or.inl rfl), fun x hx ↦ h x (Or.inr hx)⟩
  · rintro ⟨he, hL⟩ x (rfl | hx)
    · exact he
    · exact hL x hx

/-- Pruning completed vehicles from a reservation list at time `t`, removing all entries
with `departureTime ≤ t` and keeping those with `t < departureTime`. -/
noncomputable def pruneFinishedReservations (t : ℝ) :
    List (ReservationEntry V) → List (ReservationEntry V)
  | [] => []
  | e :: L =>
      @ite (List (ReservationEntry V)) (t < e.departureTime)
        (Classical.propDecidable _)
        (e :: pruneFinishedReservations t L) (pruneFinishedReservations t L)

/-- Definitional unfolding of `pruneFinishedReservations`. -/
theorem pruneFinishedReservations_def (t : ℝ) (L : List (ReservationEntry V)) :
    pruneFinishedReservations t L =
      match L with
      | [] => []
      | e :: tail =>
          @ite (List (ReservationEntry V)) (t < e.departureTime)
            (Classical.propDecidable _)
            (e :: pruneFinishedReservations t tail) (pruneFinishedReservations t tail) := by
  cases L <;> rfl

@[simp, grind =]
theorem pruneFinishedReservations_nil (t : ℝ) :
    pruneFinishedReservations t ([] : List (ReservationEntry V)) = [] := rfl

/-- Keeping an entry whose departure time is strictly after `t`. -/
theorem pruneFinishedReservations_cons_of_lt {t : ℝ} {e : ReservationEntry V}
    (L : List (ReservationEntry V)) (h : t < e.departureTime) :
    pruneFinishedReservations t (e :: L) = e :: pruneFinishedReservations t L := by
  change @ite _ (t < e.departureTime) (Classical.propDecidable _) _ _ = _
  exact ite_eq_left h

/-- Dropping an entry whose departure time is at most `t`. -/
theorem pruneFinishedReservations_cons_of_le {t : ℝ} {e : ReservationEntry V}
    (L : List (ReservationEntry V)) (h : e.departureTime ≤ t) :
    pruneFinishedReservations t (e :: L) = pruneFinishedReservations t L := by
  change @ite _ (t < e.departureTime) (Classical.propDecidable _) _ _ = _
  exact ite_eq_right (not_lt.mpr h)

@[simp, grind =]
theorem mem_pruneFinishedReservations_iff {t : ℝ} {e : ReservationEntry V}
    {L : List (ReservationEntry V)} :
    e ∈ pruneFinishedReservations t L ↔ e ∈ L ∧ t < e.departureTime := by
  induction L with
  | nil => simp
  | cons a tail ih =>
      by_cases h : t < a.departureTime
      · rw [pruneFinishedReservations_cons_of_lt tail h, List.mem_cons, List.mem_cons, ih]
        constructor
        · rintro (rfl | ⟨ha, hta⟩)
          · exact ⟨Or.inl rfl, h⟩
          · exact ⟨Or.inr ha, hta⟩
        · rintro ⟨rfl | ha, hte⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨ha, hte⟩
      · rw [pruneFinishedReservations_cons_of_le tail (not_lt.mp h), ih, List.mem_cons]
        constructor
        · rintro ⟨ha, hte⟩
          exact ⟨Or.inr ha, hte⟩
        · rintro ⟨rfl | ha, hte⟩
          · exact False.elim (h hte)
          · exact ⟨ha, hte⟩

/-- The pruned list is a sublist of the original reservation list. -/
theorem pruneFinishedReservations_sublist (t : ℝ) (L : List (ReservationEntry V)) :
    List.Sublist (pruneFinishedReservations t L) L := by
  induction L with
  | nil => simp
  | cons a tail ih =>
      by_cases h : t < a.departureTime
      · rw [pruneFinishedReservations_cons_of_lt tail h]
        exact List.Sublist.cons_cons a ih
      · rw [pruneFinishedReservations_cons_of_le tail (not_lt.mp h)]
        exact List.Sublist.cons a ih

/-- Pruning finished vehicles preserves sortedness of the reservation list. -/
theorem IsSortedReservation.pruneFinishedReservations (t : ℝ)
    {L : List (ReservationEntry V)} (h : IsSortedReservation L) :
    IsSortedReservation (pruneFinishedReservations t L) :=
  h.sublist (pruneFinishedReservations_sublist t L)

/-- Every entry remaining after pruning at time `t` is active at time `t`. -/
theorem isActiveReservationAt_pruneFinishedReservations (t : ℝ)
    (L : List (ReservationEntry V)) :
    IsActiveReservationAt t (pruneFinishedReservations t L) :=
  fun _ he ↦ ((mem_pruneFinishedReservations_iff.mp he).2).le

/-- Pruning leaves `L` unchanged when every entry has departure time strictly after `t`. -/
theorem pruneFinishedReservations_eq_self_of_forall_lt {t : ℝ}
    {L : List (ReservationEntry V)} (h : ∀ e ∈ L, t < e.departureTime) :
    pruneFinishedReservations t L = L := by
  induction L with
  | nil => rfl
  | cons a tail ih =>
      rw [pruneFinishedReservations_cons_of_lt tail (h a List.mem_cons_self),
        ih fun x hx ↦ h x (List.mem_cons_of_mem a hx)]

/-- Single-arrival transition at a `c`-port factory: given current sorted reservation list `L`,
arriving vehicle `v`, arrival time `t`, and service time `st`, returns
`(waitingTime, departureTime, updatedReservationList)`. -/
noncomputable def arriveAtFactory (c : ℕ) (L : List (ReservationEntry V))
    (v : V) (t st : ℝ) : ℝ × ℝ × List (ReservationEntry V) :=
  let wt := dockingWaitingTime c L t
  let td := dockingDepartureTime c L t st
  (wt, td, insertReservation ⟨v, td⟩ L)

/-- Definitional unfolding of `arriveAtFactory`. -/
theorem arriveAtFactory_def (c : ℕ) (L : List (ReservationEntry V)) (v : V) (t st : ℝ) :
    arriveAtFactory c L v t st =
      (dockingWaitingTime c L t, dockingDepartureTime c L t st,
        insertReservation ⟨v, dockingDepartureTime c L t st⟩ L) := rfl

@[simp, grind =]
theorem arriveAtFactory_fst (c : ℕ) (L : List (ReservationEntry V)) (v : V) (t st : ℝ) :
    (arriveAtFactory c L v t st).1 = dockingWaitingTime c L t := rfl

@[simp, grind =]
theorem arriveAtFactory_snd_fst (c : ℕ) (L : List (ReservationEntry V)) (v : V) (t st : ℝ) :
    (arriveAtFactory c L v t st).2.1 = dockingDepartureTime c L t st := rfl

@[simp, grind =]
theorem arriveAtFactory_snd_snd (c : ℕ) (L : List (ReservationEntry V)) (v : V) (t st : ℝ) :
    (arriveAtFactory c L v t st).2.2 =
      insertReservation ⟨v, dockingDepartureTime c L t st⟩ L := rfl

/-- Arriving at a factory preserves sortedness of the reservation list. -/
theorem IsSortedReservation.arriveAtFactory (c : ℕ) {L : List (ReservationEntry V)}
    (v : V) (t st : ℝ) (h : IsSortedReservation L) :
    IsSortedReservation (arriveAtFactory c L v t st).2.2 := by
  rw [arriveAtFactory_snd_snd]
  exact h.insertReservation

/-- Pruning finished reservations at `t` followed by an arrival with nonnegative service time
yields nonnegative waiting time, departure time at least `t + st`, and a sorted active
reservation list at `t`. -/
theorem prune_then_arriveAtFactory_spec {c : ℕ} {L : List (ReservationEntry V)} (v : V)
    {t st : ℝ} (hst : 0 ≤ st) (hsort : IsSortedReservation L) :
    let L' := pruneFinishedReservations t L
    let res := arriveAtFactory c L' v t st
    0 ≤ res.1 ∧ t + st ≤ res.2.1 ∧
      IsSortedReservation res.2.2 ∧ IsActiveReservationAt t res.2.2 := by
  intro L' res
  have hact : IsActiveReservationAt t L' := isActiveReservationAt_pruneFinishedReservations t L
  have hsort' : IsSortedReservation L' := hsort.pruneFinishedReservations t
  have htd : t + st ≤ res.2.1 := add_serviceTime_le_dockingDepartureTime st hact
  refine ⟨dockingWaitingTime_nonneg hact, htd, hsort'.arriveAtFactory c v t st, ?_⟩
  rw [show res.2.2 = insertReservation ⟨v, res.2.1⟩ L' from rfl,
    isActiveReservationAt_insertReservation_iff]
  exact ⟨by dsimp only; linarith, hact⟩

end DockingQueue

section ZeroWaitingAndExample

/-- If the total number of vehicles is at most the factory port count `c`, any reservation list
without duplicates that excludes the arriving vehicle `v` has length strictly less than `c`,
giving zero waiting time and departure time `t + st`. -/
theorem dockingWaitingTime_eq_zero_of_card_le_ports {V : Type*} [Fintype V]
    {c : ℕ} {L : List (ReservationEntry V)} {v : V} (t st : ℝ)
    (hcard : Fintype.card V ≤ c)
    (hnodup : (L.map ReservationEntry.vehicle).Nodup)
    (hmem : v ∉ L.map ReservationEntry.vehicle) :
    L.length < c ∧ dockingWaitingTime c L t = 0 ∧ dockingDepartureTime c L t st = t + st := by
  have hnodup' : (v :: L.map ReservationEntry.vehicle).Nodup :=
    List.nodup_cons.mpr ⟨hmem, hnodup⟩
  have hlen_le : (v :: L.map ReservationEntry.vehicle).length ≤ Fintype.card V :=
    hnodup'.length_le_card
  have hlt : L.length < c := by
    simp only [List.length_cons, List.length_map] at hlen_le
    omega
  exact ⟨hlt, dockingWaitingTime_of_lt t hlt, dockingDepartureTime_of_lt t st hlt⟩

/-- Specialization of `dockingWaitingTime_eq_zero_of_card_le_ports` to a factory in a
`RoutingInstance`. -/
theorem RoutingInstance.dockingWaitingTime_eq_zero_of_card_le_portCount
    {F O V : Type*} [Fintype V] (inst : RoutingInstance F O V) (f : F)
    {L : List (ReservationEntry V)} {v : V} (t st : ℝ)
    (hcard : Fintype.card V ≤ inst.portCount f)
    (hnodup : (L.map ReservationEntry.vehicle).Nodup)
    (hmem : v ∉ L.map ReservationEntry.vehicle) :
    L.length < inst.portCount f ∧
      dockingWaitingTime (inst.portCount f) L t = 0 ∧
      dockingDepartureTime (inst.portCount f) L t st = t + st :=
  dockingWaitingTime_eq_zero_of_card_le_ports t st hcard hnodup hmem

/-- Step-by-step verification of the four-vehicle (`Fin 4`), two-port (`c = 2`) FCFS arrival
example: starting from `[]` under `t₁ ≤ t₂ ≤ t₃ ≤ t₄ ≤ t₅ < t₆ < t₇ < t₈` and service times
`t₆ - t₁`, `t₅ - t₂`, `t₇ - t₅`, `t₈ - t₆`, the waiting times are `0, 0, t₅ - t₃, t₆ - t₄`,
and the departure times are `t₆, t₅, t₇, t₈`; the reservation list evolves through
`[⟨0, t₆⟩]`, `[⟨1, t₅⟩, ⟨0, t₆⟩]`, `[⟨1, t₅⟩, ⟨0, t₆⟩, ⟨2, t₇⟩]`,
`[⟨1, t₅⟩, ⟨0, t₆⟩, ⟨2, t₇⟩, ⟨3, t₈⟩]`, and all service times, waiting times, sortedness, and
active invariants hold. -/
theorem figExPorts_arrival_sequence {t₁ t₂ t₃ t₄ t₅ t₆ t₇ t₈ : ℝ}
    (h12 : t₁ ≤ t₂) (h23 : t₂ ≤ t₃) (h34 : t₃ ≤ t₄) (h45 : t₄ ≤ t₅)
    (h56 : t₅ < t₆) (h67 : t₆ < t₇) (h78 : t₇ < t₈) :
    let s₁ := arriveAtFactory 2 ([] : List (ReservationEntry (Fin 4))) 0 t₁ (t₆ - t₁)
    let s₂ := arriveAtFactory 2 s₁.2.2 1 t₂ (t₅ - t₂)
    let s₃ := arriveAtFactory 2 s₂.2.2 2 t₃ (t₇ - t₅)
    let s₄ := arriveAtFactory 2 s₃.2.2 3 t₄ (t₈ - t₆)
    s₁ = (0, t₆, [⟨0, t₆⟩]) ∧
      s₂ = (0, t₅, [⟨1, t₅⟩, ⟨0, t₆⟩]) ∧
      s₃ = (t₅ - t₃, t₇, [⟨1, t₅⟩, ⟨0, t₆⟩, ⟨2, t₇⟩]) ∧
      s₄ = (t₆ - t₄, t₈, [⟨1, t₅⟩, ⟨0, t₆⟩, ⟨2, t₇⟩, ⟨3, t₈⟩]) ∧
      0 ≤ t₆ - t₁ ∧ 0 ≤ t₅ - t₂ ∧ 0 ≤ t₇ - t₅ ∧ 0 ≤ t₈ - t₆ ∧
      0 ≤ s₃.1 ∧ 0 ≤ s₄.1 ∧
      IsSortedReservation s₄.2.2 ∧ IsActiveReservationAt t₄ s₄.2.2 := by
  have hs₁ :
      arriveAtFactory 2 ([] : List (ReservationEntry (Fin 4))) 0 t₁ (t₆ - t₁) =
        (0, t₆, [⟨0, t₆⟩]) := by
    rw [arriveAtFactory_def, dockingWaitingTime_nil, dockingDepartureTime_nil]
    have htd : t₁ + (t₆ - t₁) = t₆ := by ring
    rw [htd, insertReservation_nil]
  have hs₂ :
      arriveAtFactory 2 ([⟨0, t₆⟩] : List (ReservationEntry (Fin 4))) 1 t₂ (t₅ - t₂) =
        (0, t₅, [⟨1, t₅⟩, ⟨0, t₆⟩]) := by
    rw [arriveAtFactory_def,
      dockingWaitingTime_of_lt t₂ (by simp : ([⟨0, t₆⟩] : List _).length < 2),
      dockingDepartureTime_of_lt t₂ (t₅ - t₂) (by simp : ([⟨0, t₆⟩] : List _).length < 2)]
    have htd : t₂ + (t₅ - t₂) = t₅ := by ring
    rw [htd, insertReservation_cons_of_lt [] h56]
  have hs₃ :
      arriveAtFactory 2 ([⟨1, t₅⟩, ⟨0, t₆⟩] : List (ReservationEntry (Fin 4)))
          2 t₃ (t₇ - t₅) =
        (t₅ - t₃, t₇, [⟨1, t₅⟩, ⟨0, t₆⟩, ⟨2, t₇⟩]) := by
    rw [arriveAtFactory_def,
      dockingWaitingTime_of_le t₃ (by decide : 0 < 2)
        (by simp : 2 ≤ ([⟨1, t₅⟩, ⟨0, t₆⟩] : List _).length),
      dockingDepartureTime_of_le t₃ (t₇ - t₅) (by decide : 0 < 2)
        (by simp : 2 ≤ ([⟨1, t₅⟩, ⟨0, t₆⟩] : List _).length)]
    simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.sub_self,
      List.getElem_cons_zero]
    have htd : t₅ + (t₇ - t₅) = t₇ := by ring
    rw [htd, insertReservation_cons_of_le [⟨0, t₆⟩] (le_trans h56.le h67.le),
      insertReservation_cons_of_le [] h67.le, insertReservation_nil]
  have hs₄ :
      arriveAtFactory 2 ([⟨1, t₅⟩, ⟨0, t₆⟩, ⟨2, t₇⟩] : List (ReservationEntry (Fin 4)))
          3 t₄ (t₈ - t₆) =
        (t₆ - t₄, t₈, [⟨1, t₅⟩, ⟨0, t₆⟩, ⟨2, t₇⟩, ⟨3, t₈⟩]) := by
    rw [arriveAtFactory_def,
      dockingWaitingTime_of_le t₄ (by decide : 0 < 2)
        (by simp : 2 ≤ ([⟨1, t₅⟩, ⟨0, t₆⟩, ⟨2, t₇⟩] : List _).length),
      dockingDepartureTime_of_le t₄ (t₈ - t₆) (by decide : 0 < 2)
        (by simp : 2 ≤ ([⟨1, t₅⟩, ⟨0, t₆⟩, ⟨2, t₇⟩] : List _).length)]
    simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub,
      List.getElem_cons_succ, List.getElem_cons_zero]
    have htd : t₆ + (t₈ - t₆) = t₈ := by ring
    rw [htd,
      insertReservation_cons_of_le [⟨0, t₆⟩, ⟨2, t₇⟩]
        (le_trans h56.le (le_trans h67.le h78.le)),
      insertReservation_cons_of_le [⟨2, t₇⟩] (le_trans h67.le h78.le),
      insertReservation_cons_of_le [] h78.le, insertReservation_nil]
  dsimp only
  rw [hs₁]
  refine ⟨rfl, hs₂, ?_⟩
  rw [hs₂]
  refine ⟨hs₃, ?_⟩
  rw [hs₃]
  refine ⟨hs₄, ?_⟩
  rw [hs₄]
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, ?_, ?_⟩
  · simp [isSortedReservation_iff, h56.le, h67.le, h78.le,
      le_trans h56.le h67.le, le_trans h56.le (le_trans h67.le h78.le),
      le_trans h67.le h78.le]
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl <;> linarith

end ZeroWaitingAndExample

end Papers.arxiv_2405_01915
