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

public import Papers.arxiv_2405_01915.SignedTrace
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.List.Nodup

import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# LIFO Position Predicate, Stack Equivalence, and Balanced Sequences

This module formalizes the combinatorial theory of Last-In-First-Out (LIFO) vehicle loading
constraints for dynamic pickup-and-delivery routing (`arXiv:2405.01915v1`, `dpdp_arxiv.tex`):

1. **Position-based LIFO and deterministic stack equivalence**: `posPlus`, `posMinus`,
   `IsLifoPosition`, `stepLifoStack`, `runLifoStack`, and `isLifoPosition_iff_runLifoStack`.
2. **Balanced sequences and stack-bottom invariance**: `IsBalancedSignedSeq`,
   `runLifoStack_of_empty_eq_empty`, `isBalancedSignedSeq_wrap`, `isBalancedSignedSeq_bridge`,
   `IsBalancedSignedSeq.append`, and `extract_wellFormed_of_balanced_mid`.

## Main declarations

* `Papers.arxiv_2405_01915.posPlus`, `Papers.arxiv_2405_01915.posMinus`,
  `Papers.arxiv_2405_01915.IsLifoPosition`, `Papers.arxiv_2405_01915.stepLifoStack`,
  `Papers.arxiv_2405_01915.runLifoStack`,
  `Papers.arxiv_2405_01915.isLifoPosition_iff_runLifoStack`.
* `Papers.arxiv_2405_01915.IsBalancedSignedSeq`,
  `Papers.arxiv_2405_01915.runLifoStack_of_empty_eq_empty`,
  `Papers.arxiv_2405_01915.isBalancedSignedSeq_wrap`,
  `Papers.arxiv_2405_01915.isBalancedSignedSeq_bridge`,
  `Papers.arxiv_2405_01915.extract_wellFormed_of_balanced_mid`.

## Source correspondence

* Section 3.1.3 (carried-order list sorted in loading order): `runLifoStack_nil_fullSignedTrace`.
* Section 4.2.2 (blocks, bridges, and VNS neighborhood operators): `IsBalancedSignedSeq`,
  `isBalancedSignedSeq_wrap`, `isBalancedSignedSeq_bridge`.
* Appendix B and Appendix D:
  `posPlus`, `posMinus`, `IsLifoPosition`, `isLifoPosition_iff_runLifoStack`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_01915

section ListHelpers

private lemma nodup_insert_iff {α : Type*} {l₁ mid l₂ : List α} :
    ((l₁ ++ mid) ++ l₂).Nodup ↔ (l₁ ++ l₂).Nodup ∧ mid.Nodup ∧ List.Disjoint mid (l₁ ++ l₂) := by
  constructor
  · intro h
    have h1 := List.nodup_append.mp h; have h2 := List.nodup_append.mp h1.1
    refine ⟨List.nodup_append.mpr ⟨h2.1, h1.2.1, fun a ha b hb heq ↦
      h1.2.2 a (List.mem_append_left _ ha) b hb heq⟩, h2.2.1, fun a ha hm ↦
      (List.mem_append.mp hm).elim (fun h ↦ h2.2.2 a h a ha rfl)
        (fun h ↦ h1.2.2 a (List.mem_append_right _ ha) a h rfl)⟩
  · rintro ⟨h12, hmid, hdisj⟩
    have h := List.nodup_append.mp h12
    refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨h.1, hmid, fun a ha b hb heq ↦
      hdisj (heq ▸ hb) (List.mem_append_left _ ha)⟩, h.2.1, fun a ha b hb heq ↦
      (List.mem_append.mp ha).elim (fun h₁ ↦ h.2.2 a h₁ b hb heq)
        (fun hₘ ↦ hdisj hₘ (heq ▸ List.mem_append_right _ hb))⟩

variable {α : Type*} [DecidableEq α]

private lemma idxOf_eq_of_getElem {l : List α} {a : α} {i : ℕ} (hi : i < l.length) (hget : l[i] = a)
    (hbefore : ∀ j (hj : j < i), l[j]'(lt_trans hj hi) ≠ a) : l.idxOf a = i := by
  induction l generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => simp only [List.getElem_cons_zero] at hget; simp [hget]
    | succ j =>
      have hne : x ≠ a := hbefore 0 (Nat.zero_lt_succ j)
      simp only [List.idxOf_cons_ne _ hne]
      exact congrArg Nat.succ (ih (Nat.lt_of_succ_lt_succ hi) hget
        fun k hk ↦ hbefore (k + 1) (Nat.succ_lt_succ hk))

private lemma mem_suffix_of_idxOf_lt {pref suf : List α} {a y : α}
    (hnodup : (pref ++ a :: suf).Nodup) (hy : y ∈ pref ++ a :: suf)
    (hlt : pref.length < (pref ++ a :: suf).idxOf y) : y ∈ suf := by
  have hdisj := (List.nodup_append.mp hnodup).2.2
  have ha_not : a ∉ pref := fun h ↦ hdisj a h a List.mem_cons_self rfl
  have hy_not : y ∉ pref := fun hyp ↦
    Nat.lt_asymm (List.idxOf_lt_length_of_mem hyp) (List.idxOf_append_of_mem hyp ▸ hlt)
  have hy_ne : y ≠ a := by
    rintro rfl; rw [List.idxOf_append_of_notMem ha_not, List.idxOf_cons_self] at hlt
    exact Nat.lt_irrefl _ hlt
  exact ((List.mem_append.mp hy).resolve_left hy_not |> List.mem_cons.mp).resolve_left hy_ne

private lemma idxOf_eq_length_of_split {pref suf : List α} {a : α}
    (hnodup : (pref ++ a :: suf).Nodup) : (pref ++ a :: suf).idxOf a = pref.length := by
  have ha_not : a ∉ pref := fun h ↦ (List.nodup_append.mp hnodup).2.2 a h a List.mem_cons_self rfl
  rw [List.idxOf_append_of_notMem ha_not, List.idxOf_cons_self, Nat.add_zero]

private lemma idxOf_insert_lt_iff {l₁ mid l₂ : List α} {x y : α}
    (hnodup : (l₁ ++ l₂).Nodup) (hx_mid : x ∉ mid) (hy_mid : y ∉ mid)
    (hx : x ∈ l₁ ++ l₂) (hy : y ∈ l₁ ++ l₂) :
    ((l₁ ++ mid) ++ l₂).idxOf x < ((l₁ ++ mid) ++ l₂).idxOf y ↔
      (l₁ ++ l₂).idxOf x < (l₁ ++ l₂).idxOf y := by
  have hdisj := (List.nodup_append.mp hnodup).2.2
  have hidx_not₁ : ∀ {z}, z ∈ l₂ → z ∉ l₁ := fun {z} hz h ↦ hdisj z h z hz rfl
  have hidx₁ : ∀ {z}, z ∈ l₁ → ((l₁ ++ mid) ++ l₂).idxOf z = l₁.idxOf z := fun hz ↦
    (List.idxOf_append_of_mem (List.mem_append_left _ hz)).trans (List.idxOf_append_of_mem hz)
  have hidx₂ : ∀ {z}, z ∉ mid → z ∈ l₂ →
      ((l₁ ++ mid) ++ l₂).idxOf z = l₁.length + mid.length + l₂.idxOf z := fun {z} hzm hz₂ ↦ by
    have hnot : z ∉ l₁ ++ mid := fun h ↦ (List.mem_append.mp h).elim (hidx_not₁ hz₂) hzm
    rw [List.idxOf_append_of_notMem hnot, List.length_append]
  rcases List.mem_append.mp hx with hx₁ | hx₂ <;> rcases List.mem_append.mp hy with hy₁ | hy₂
  · rw [hidx₁ hx₁, hidx₁ hy₁, List.idxOf_append_of_mem hx₁, List.idxOf_append_of_mem hy₁]
  · rw [hidx₁ hx₁, hidx₂ hy_mid hy₂, List.idxOf_append_of_mem hx₁,
      List.idxOf_append_of_notMem (hidx_not₁ hy₂)]
    have := List.idxOf_lt_length_of_mem hx₁; constructor <;> intro _ <;> omega
  · rw [hidx₂ hx_mid hx₂, hidx₁ hy₁, List.idxOf_append_of_notMem (hidx_not₁ hx₂),
      List.idxOf_append_of_mem hy₁]
    have := List.idxOf_lt_length_of_mem hy₁; constructor <;> intro _ <;> omega
  · rw [hidx₂ hx_mid hx₂, hidx₂ hy_mid hy₂, List.idxOf_append_of_notMem (hidx_not₁ hx₂),
      List.idxOf_append_of_notMem (hidx_not₁ hy₂)]; omega

end ListHelpers

section PositionAndStack

variable {O : Type*} [DecidableEq O]

/-- Position of the first occurrence of order `o` in an unsigned order list `L`. -/
def posPlus (L : List O) (o : O) : ℕ := L.idxOf o

theorem posPlus_def (L : List O) (o : O) : posPlus L o = L.idxOf o := rfl

/-- Position of the last occurrence of order `o` in an unsigned order list `L`. -/
def posMinus (L : List O) (o : O) : ℕ := L.length - 1 - L.reverse.idxOf o

theorem posMinus_def (L : List O) (o : O) :
    posMinus L o = L.length - 1 - L.reverse.idxOf o := rfl

private lemma idxOf_eq_pickup_or_delivery_of_orderOf {carried : List O}
    {events : List (SignedOrder O)} (h : IsWellFormedSignedTrace carried events) {o : O} {m : ℕ}
    (hm : m < (fullSignedTrace carried events).length)
    (heq : ((fullSignedTrace carried events)[m]'hm).orderOf = o) :
    m = (fullSignedTrace carried events).idxOf (.pickup o) ∨
      m = (fullSignedTrace carried events).idxOf (.delivery o) := by
  have hm_idx := h.nodup.idxOf_getElem m hm
  cases hget : (fullSignedTrace carried events)[m]'hm with
  | pickup x =>
    have hx : x = o := by simpa [hget] using heq
    subst hx; exact Or.inl (by rw [← hget]; exact hm_idx.symm)
  | delivery x =>
    have hx : x = o := by simpa [hget] using heq
    subst hx; exact Or.inr (by rw [← hget]; exact hm_idx.symm)

/-- In a well-formed trace, `posPlus` on `fullUnsignedTrace` equals the pickup index in
`fullSignedTrace`. -/
theorem IsWellFormedSignedTrace.posPlus_eq_idxOf_pickup {carried : List O}
    {events : List (SignedOrder O)} (h : IsWellFormedSignedTrace carried events) {o : O}
    (ho : SignedOrder.pickup o ∈ fullSignedTrace carried events) :
    posPlus (fullUnsignedTrace carried events) o =
      (fullSignedTrace carried events).idxOf (SignedOrder.pickup o) := by
  have hlen : (fullUnsignedTrace carried events).length =
      (fullSignedTrace carried events).length := by rw [fullUnsignedTrace_def, List.length_map]
  have hp_lt : (fullSignedTrace carried events).idxOf (.pickup o) <
      (fullUnsignedTrace carried events).length := hlen ▸ List.idxOf_lt_length_of_mem ho
  have hlt := h.pickup_lt_delivery ho
  have hget : (fullUnsignedTrace carried events)[
      (fullSignedTrace carried events).idxOf (.pickup o)]'hp_lt = o := by
    simp only [fullUnsignedTrace_def, List.getElem_map]
    rw [List.getElem_idxOf (hlen ▸ hp_lt), SignedOrder.orderOf_pickup]
  refine idxOf_eq_of_getElem hp_lt hget fun m hm heq ↦ ?_
  have hm_lt : m < (fullSignedTrace carried events).length := hlen ▸ lt_trans hm hp_lt
  simp only [fullUnsignedTrace_def, List.getElem_map] at heq
  rcases idxOf_eq_pickup_or_delivery_of_orderOf h hm_lt heq with h1 | h2 <;> omega

/-- In a well-formed trace, `posMinus` on `fullUnsignedTrace` equals the delivery index in
`fullSignedTrace`. -/
theorem IsWellFormedSignedTrace.posMinus_eq_idxOf_delivery {carried : List O}
    {events : List (SignedOrder O)} (h : IsWellFormedSignedTrace carried events) {o : O}
    (ho : SignedOrder.pickup o ∈ fullSignedTrace carried events) :
    posMinus (fullUnsignedTrace carried events) o =
      (fullSignedTrace carried events).idxOf (SignedOrder.delivery o) := by
  have hlen : (fullUnsignedTrace carried events).length =
      (fullSignedTrace carried events).length := by rw [fullUnsignedTrace_def, List.length_map]
  have hd_mem : SignedOrder.delivery o ∈ fullSignedTrace carried events :=
    (delivery_mem_fullSignedTrace_iff carried events o).mpr
      ((h.pickup_mem_iff_delivery_mem o).mp ho)
  have hd_lt : (fullSignedTrace carried events).idxOf (.delivery o) <
      (fullSignedTrace carried events).length := List.idxOf_lt_length_of_mem hd_mem
  have hlt := h.pickup_lt_delivery ho
  have hr_idx_lt : (fullSignedTrace carried events).length - 1 -
      (fullSignedTrace carried events).idxOf (.delivery o) <
      (fullUnsignedTrace carried events).reverse.length := by rw [List.length_reverse, hlen]; omega
  have hget : (fullUnsignedTrace carried events).reverse[
      (fullSignedTrace carried events).length - 1 -
        (fullSignedTrace carried events).idxOf (.delivery o)]'hr_idx_lt = o := by
    rw [List.getElem_reverse]
    have h1 : ∀ {i} (hi : i < (fullUnsignedTrace carried events).length),
        i = (fullSignedTrace carried events).idxOf (.delivery o) →
        (fullUnsignedTrace carried events)[i]'hi = o := fun {i} hi ↦ by
      rintro rfl; simp only [fullUnsignedTrace_def, List.getElem_map, List.getElem_idxOf hd_lt,
        SignedOrder.orderOf_delivery]
    exact h1 _ (by omega)
  have hbefore : ∀ r (hr : r < (fullSignedTrace carried events).length - 1 -
      (fullSignedTrace carried events).idxOf (.delivery o)),
      (fullUnsignedTrace carried events).reverse[r]'(lt_trans hr hr_idx_lt) ≠ o := by
    intro r hr heq; rw [List.getElem_reverse] at heq
    have hm_lt : (fullUnsignedTrace carried events).length - 1 - r <
        (fullSignedTrace carried events).length := by omega
    simp only [fullUnsignedTrace_def, List.getElem_map] at heq
    rcases idxOf_eq_pickup_or_delivery_of_orderOf h hm_lt heq with h1 | h2 <;> omega
  rw [posMinus_def, idxOf_eq_of_getElem hr_idx_lt hget hbefore, hlen]; omega

/-- In a well-formed trace, every active order satisfies `posPlus < posMinus`. -/
theorem IsWellFormedSignedTrace.posPlus_lt_posMinus {carried : List O}
    {events : List (SignedOrder O)} (h : IsWellFormedSignedTrace carried events) {o : O}
    (ho : SignedOrder.pickup o ∈ fullSignedTrace carried events) :
    posPlus (fullUnsignedTrace carried events) o <
      posMinus (fullUnsignedTrace carried events) o := by
  rw [h.posPlus_eq_idxOf_pickup ho, h.posMinus_eq_idxOf_delivery ho]; exact h.pickup_lt_delivery ho

/-- Position-based LIFO predicate on an unsigned order sequence `L` and active order set
`activeOrders`. -/
def IsLifoPosition (L : List O) (activeOrders : Finset O) : Prop :=
  ∀ oi ∈ activeOrders, ∀ oj ∈ activeOrders,
    posPlus L oi < posPlus L oj → posMinus L oi ≤ posPlus L oj ∨ posMinus L oj ≤ posMinus L oi

theorem isLifoPosition_def (L : List O) (activeOrders : Finset O) :
    IsLifoPosition L activeOrders = (∀ oi ∈ activeOrders, ∀ oj ∈ activeOrders,
      posPlus L oi < posPlus L oj →
        posMinus L oi ≤ posPlus L oj ∨ posMinus L oj ≤ posMinus L oi) := rfl

@[simp, grind =] theorem isLifoPosition_iff (L : List O) (activeOrders : Finset O) :
    IsLifoPosition L activeOrders ↔ ∀ oi ∈ activeOrders, ∀ oj ∈ activeOrders,
      posPlus L oi < posPlus L oj →
        posMinus L oi ≤ posPlus L oj ∨ posMinus L oj ≤ posMinus L oi := Iff.rfl

/-- Index-level characterization of `IsLifoPosition` on a well-formed signed trace. -/
theorem isLifoPosition_iff_idxOf {carried : List O} {events : List (SignedOrder O)}
    (h : IsWellFormedSignedTrace carried events) :
    IsLifoPosition (fullUnsignedTrace carried events) (fullUnsignedTrace carried events).toFinset ↔
      ∀ oi oj : O,
        SignedOrder.pickup oi ∈ fullSignedTrace carried events →
        SignedOrder.pickup oj ∈ fullSignedTrace carried events →
        (fullSignedTrace carried events).idxOf (.pickup oi) <
          (fullSignedTrace carried events).idxOf (.pickup oj) →
        (fullSignedTrace carried events).idxOf (.delivery oi) <
          (fullSignedTrace carried events).idxOf (.pickup oj) ∨
        (fullSignedTrace carried events).idxOf (.delivery oj) <
          (fullSignedTrace carried events).idxOf (.delivery oi) := by
  let T := fullSignedTrace carried events
  constructor
  · intro hlifo oi oj hi hj hpi_lt_pj
    have hres := hlifo oi (List.mem_toFinset.mpr ((h.mem_fullUnsignedTrace_iff oi).mpr hi))
      oj (List.mem_toFinset.mpr ((h.mem_fullUnsignedTrace_iff oj).mpr hj))
      (by rwa [h.posPlus_eq_idxOf_pickup hi, h.posPlus_eq_idxOf_pickup hj])
    rw [h.posMinus_eq_idxOf_delivery hi, h.posPlus_eq_idxOf_pickup hj,
      h.posMinus_eq_idxOf_delivery hj] at hres
    have hne_ij : oi ≠ oj := by rintro rfl; exact Nat.lt_irrefl _ hpi_lt_pj
    have hdi_mem := (delivery_mem_fullSignedTrace_iff carried events oi).mpr
      ((h.pickup_mem_iff_delivery_mem oi).mp hi)
    have hdj_mem := (delivery_mem_fullSignedTrace_iff carried events oj).mpr
      ((h.pickup_mem_iff_delivery_mem oj).mp hj)
    have hne₁ : T.idxOf (.delivery oi) ≠ T.idxOf (.pickup oj) := by
      rw [ne_eq, List.idxOf_inj hdi_mem]; exact (SignedOrder.pickup_ne_delivery _ _).symm
    have hne₂ : T.idxOf (.delivery oj) ≠ T.idxOf (.delivery oi) := by
      rw [ne_eq, List.idxOf_inj hdj_mem, SignedOrder.delivery.injEq]; exact hne_ij.symm
    exact hres.imp (fun hle ↦ Nat.lt_of_le_of_ne hle hne₁) (fun hle ↦ Nat.lt_of_le_of_ne hle hne₂)
  · intro hidx oi hi_u oj hj_u hlt_pos
    have hi := (h.mem_fullUnsignedTrace_iff oi).mp (List.mem_toFinset.mp hi_u)
    have hj := (h.mem_fullUnsignedTrace_iff oj).mp (List.mem_toFinset.mp hj_u)
    rw [h.posPlus_eq_idxOf_pickup hi, h.posPlus_eq_idxOf_pickup hj] at hlt_pos
    rw [h.posMinus_eq_idxOf_delivery hi, h.posPlus_eq_idxOf_pickup hj,
      h.posMinus_eq_idxOf_delivery hj]
    exact (hidx oi oj hi hj hlt_pos).imp Nat.le_of_lt Nat.le_of_lt

/-- Single-step transition of the deterministic LIFO stack machine. -/
def stepLifoStack (st : Option (List O)) (ev : SignedOrder O) : Option (List O) :=
  match st, ev with
  | none, _ => none
  | some s, .pickup o => some (o :: s)
  | some [], .delivery _ => none
  | some (x :: rest), .delivery o => if x = o then some rest else none

theorem stepLifoStack_def (st : Option (List O)) (ev : SignedOrder O) :
    stepLifoStack st ev = match st, ev with
      | none, _ => none | some s, .pickup o => some (o :: s)
      | some [], .delivery _ => none
      | some (x :: rest), .delivery o => if x = o then some rest else none := rfl

@[simp, grind =] theorem stepLifoStack_none (ev : SignedOrder O) :
    stepLifoStack none ev = none := rfl
@[simp, grind =] theorem stepLifoStack_some_pickup (s : List O) (o : O) :
    stepLifoStack (some s) (.pickup o) = some (o :: s) := rfl
@[simp, grind =] theorem stepLifoStack_some_nil_delivery (o : O) :
    stepLifoStack (some []) (.delivery o) = none := rfl
@[simp, grind =] theorem stepLifoStack_some_cons_delivery_eq (o : O) (rest : List O) :
    stepLifoStack (some (o :: rest)) (.delivery o) = some rest := by simp [stepLifoStack]

/-- Delivering an order different from the stack top fails (`none`). -/
theorem stepLifoStack_some_cons_delivery_ne {x o : O} (hne : x ≠ o) (rest : List O) :
    stepLifoStack (some (x :: rest)) (.delivery o) = none := by simp [stepLifoStack, hne]

/-- Runs the deterministic LIFO stack machine over a list of signed events from `initStack`. -/
def runLifoStack (initStack : List O) (events : List (SignedOrder O)) : Option (List O) :=
  events.foldl stepLifoStack (some initStack)

theorem runLifoStack_def (initStack : List O) (events : List (SignedOrder O)) :
    runLifoStack initStack events = events.foldl stepLifoStack (some initStack) := rfl

private lemma foldl_stepLifoStack_none (events : List (SignedOrder O)) :
    events.foldl stepLifoStack none = none := by
  induction events with | nil => rfl | cons _ _ ih => simp [List.foldl_cons, ih]

@[simp, grind =] theorem runLifoStack_nil (initStack : List O) :
    runLifoStack initStack [] = some initStack := rfl
@[simp, grind =] theorem runLifoStack_cons_pickup (initStack : List O) (o : O)
    (events : List (SignedOrder O)) :
    runLifoStack initStack (.pickup o :: events) = runLifoStack (o :: initStack) events := rfl
@[simp, grind =] theorem runLifoStack_cons_delivery_nil (o : O) (events : List (SignedOrder O)) :
    runLifoStack [] (.delivery o :: events) = none := by
  rw [runLifoStack_def, List.foldl_cons, stepLifoStack_some_nil_delivery, foldl_stepLifoStack_none]
@[simp, grind =] theorem runLifoStack_cons_delivery_eq (o : O) (rest : List O)
    (events : List (SignedOrder O)) :
    runLifoStack (o :: rest) (.delivery o :: events) = runLifoStack rest events := by
  rw [runLifoStack_def, List.foldl_cons, stepLifoStack_some_cons_delivery_eq, runLifoStack_def]

/-- Processing a delivery that does not match the top of the stack yields `none`. -/
theorem runLifoStack_cons_delivery_ne {x o : O} (hne : x ≠ o) (rest : List O)
    (events : List (SignedOrder O)) :
    runLifoStack (x :: rest) (.delivery o :: events) = none := by
  rw [runLifoStack_def, List.foldl_cons, stepLifoStack_some_cons_delivery_ne hne,
    foldl_stepLifoStack_none]

/-- Stack execution over a concatenation `e₁ ++ e₂` factors through `Option.bind`. -/
theorem runLifoStack_append (initStack : List O) (e₁ e₂ : List (SignedOrder O)) :
    runLifoStack initStack (e₁ ++ e₂) = (runLifoStack initStack e₁).bind (runLifoStack · e₂) := by
  rw [runLifoStack_def, List.foldl_append, runLifoStack_def]
  cases e₁.foldl stepLifoStack (some initStack) with
  | none => exact foldl_stepLifoStack_none e₂
  | some s => rfl

/-- Loading a list of carried orders pushes them onto the stack in reverse order. -/
theorem runLifoStack_map_pickup (initStack xs : List O) :
    runLifoStack initStack (xs.map SignedOrder.pickup) = some (xs.reverse ++ initStack) := by
  induction xs generalizing initStack with
  | nil => simp
  | cons x xs ih => simp [List.map_cons, List.reverse_cons, ih]

/-- Running the LIFO stack machine from `[]` on `fullSignedTrace carried events` is equivalent
to running from `carried.reverse` on `events`. -/
theorem runLifoStack_nil_fullSignedTrace (carried : List O) (events : List (SignedOrder O)) :
    runLifoStack [] (fullSignedTrace carried events) = runLifoStack carried.reverse events := by
  rw [fullSignedTrace_def, runLifoStack_append, runLifoStack_map_pickup, List.append_nil]; rfl

/-- Every order remaining on the LIFO stack was either in `init` or picked up in `seg`. -/
theorem mem_of_runLifoStack_eq_some {init final : List O} {seg : List (SignedOrder O)}
    (h : runLifoStack init seg = some final) {x : O} (hx : x ∈ final) :
    x ∈ init ∨ SignedOrder.pickup x ∈ seg := by
  induction seg generalizing init with
  | nil => simp only [runLifoStack_nil, Option.some.injEq] at h; exact Or.inl (h ▸ hx)
  | cons ev rest ih =>
    cases ev with
    | pickup o =>
      rw [runLifoStack_cons_pickup] at h
      rcases ih h with h' | h'
      · exact (List.mem_cons.mp h').elim (fun r ↦ Or.inr (r ▸ List.mem_cons_self)) Or.inl
      · exact Or.inr (List.mem_cons_of_mem _ h')
    | delivery o =>
      cases init with
      | nil => simp at h
      | cons y ys =>
        by_cases hyo : y = o
        · subst hyo; rw [runLifoStack_cons_delivery_eq] at h
          exact (ih h).imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)
        · rw [runLifoStack_cons_delivery_ne hyo] at h; cases h

/-- Stack-barrier lemma: if `delivery x ∉ seg`, stack items at and below `x` remain untouched. -/
theorem runLifoStack_barrier {above below final : List O} {x : O}
    {seg : List (SignedOrder O)} (hnot : SignedOrder.delivery x ∉ seg)
    (h : runLifoStack (above ++ [x] ++ below) seg = some final) :
    ∃ above', runLifoStack above seg = some above' ∧ final = above' ++ [x] ++ below := by
  induction seg generalizing above with
  | nil => simp only [runLifoStack_nil, Option.some.injEq] at h; exact ⟨above, rfl, h.symm⟩
  | cons ev rest ih =>
    have hnot_rest : SignedOrder.delivery x ∉ rest := fun hr ↦ hnot (List.mem_cons_of_mem _ hr)
    cases ev with
    | pickup o =>
      rw [runLifoStack_cons_pickup] at h
      obtain ⟨above', hrun, hfin⟩ := ih hnot_rest (show runLifoStack ((o :: above) ++ [x] ++ below)
        rest = some final from h)
      exact ⟨above', by rwa [runLifoStack_cons_pickup], hfin⟩
    | delivery o =>
      have hne : x ≠ o := fun hxo ↦ hnot (hxo ▸ List.mem_cons_self)
      cases above with
      | nil =>
        simp only [List.nil_append, List.cons_append] at h
        rw [runLifoStack_cons_delivery_ne hne] at h; cases h
      | cons y ys =>
        simp only [List.cons_append] at h
        by_cases hyo : y = o
        · subst hyo; rw [runLifoStack_cons_delivery_eq] at h
          obtain ⟨above', hrun, hfin⟩ := ih hnot_rest h
          exact ⟨above', by rwa [runLifoStack_cons_delivery_eq], hfin⟩
        · rw [runLifoStack_cons_delivery_ne hyo] at h; cases h

private lemma isLifoPosition_of_runLifoStack_nil {T : List (SignedOrder O)}
    (hWF : IsWellFormedSignedTrace [] T) (hRun : runLifoStack [] T = some []) :
    IsLifoPosition (fullUnsignedTrace [] T) (fullUnsignedTrace [] T).toFinset := by
  rw [isLifoPosition_iff_idxOf hWF]
  intro oi oj hi hj hpi_lt_pj
  by_contra! hnot
  have hne_ij : oi ≠ oj := by rintro rfl; exact Nat.lt_irrefl _ hpi_lt_pj
  have hi' : SignedOrder.pickup oi ∈ T := by simpa using hi
  have hj' : SignedOrder.pickup oj ∈ T := by simpa using hj
  have hdi_mem : SignedOrder.delivery oi ∈ T := by
    simpa using (hWF.pickup_mem_iff_delivery_mem oi).mp hi
  have hdj_mem : SignedOrder.delivery oj ∈ T := by
    simpa using (hWF.pickup_mem_iff_delivery_mem oj).mp hj
  have hne₁ : T.idxOf (.delivery oi) ≠ T.idxOf (.pickup oj) := by
    rw [ne_eq, List.idxOf_inj hdi_mem]; exact (SignedOrder.pickup_ne_delivery _ _).symm
  have hne₂ : T.idxOf (.delivery oj) ≠ T.idxOf (.delivery oi) := by
    rw [ne_eq, List.idxOf_inj hdj_mem, SignedOrder.delivery.injEq]; exact hne_ij.symm
  have hpj_lt_di : T.idxOf (.pickup oj) < T.idxOf (.delivery oi) :=
    Nat.lt_of_le_of_ne (by simpa using hnot.1) hne₁.symm
  have hdi_lt_dj : T.idxOf (.delivery oi) < T.idxOf (.delivery oj) :=
    Nat.lt_of_le_of_ne (by simpa using hnot.2) hne₂.symm
  obtain ⟨seg₀, rest₀, hT₀⟩ := List.append_of_mem hi'
  have hpi_eq := hT₀ ▸ idxOf_eq_length_of_split (hT₀ ▸ hWF.nodup)
  obtain ⟨seg₁, rest₁, hrest₀⟩ := List.append_of_mem (mem_suffix_of_idxOf_lt (hT₀ ▸ hWF.nodup)
    (hT₀ ▸ hj') (by simpa [← hT₀, hpi_eq] using hpi_lt_pj))
  have hT₁ : T = (seg₀ ++ [SignedOrder.pickup oi] ++ seg₁) ++ SignedOrder.pickup oj :: rest₁ := by
    rw [hT₀, hrest₀]; simp [List.append_assoc]
  have hpj_eq := hT₁ ▸ idxOf_eq_length_of_split (hT₁ ▸ hWF.nodup)
  obtain ⟨seg₂, seg₃, hrest₁⟩ := List.append_of_mem
    (mem_suffix_of_idxOf_lt (hT₁ ▸ hWF.nodup) (hT₁ ▸ hdi_mem) (by rw [← hT₁]; omega))
  have hT₂ : T = (seg₀ ++ [SignedOrder.pickup oi] ++ seg₁ ++ [SignedOrder.pickup oj] ++ seg₂) ++
      SignedOrder.delivery oi :: seg₃ := by rw [hT₁, hrest₁]; simp [List.append_assoc]
  have hnodup₂ : ((seg₀ ++ [SignedOrder.pickup oi] ++ seg₁ ++ [SignedOrder.pickup oj] ++ seg₂) ++
      SignedOrder.delivery oi :: seg₃).Nodup := hT₂ ▸ hWF.nodup
  have hdi_eq := hT₂ ▸ idxOf_eq_length_of_split hnodup₂
  have hdj_seg₃ := mem_suffix_of_idxOf_lt hnodup₂ (hT₂ ▸ hdj_mem) (by rw [← hT₂]; omega)
  have hdisj₂ := (List.nodup_append.mp hnodup₂).2.2
  have hdi_not_seg₁ : SignedOrder.delivery oi ∉ seg₁ := fun hm ↦
    hdisj₂ (.delivery oi) (by simp [hm]) (.delivery oi) List.mem_cons_self rfl
  have hdj_not_seg₂ : SignedOrder.delivery oj ∉ seg₂ := fun hm ↦
    hdisj₂ (.delivery oj) (by simp [hm]) (.delivery oj) (List.mem_cons_of_mem _ hdj_seg₃) rfl
  have hpi_not_seg₂ : SignedOrder.pickup oi ∉ seg₂ := fun hm ↦
    (List.nodup_append.mp (show ((seg₀ ++ [SignedOrder.pickup oi]) ++
        (seg₁ ++ [SignedOrder.pickup oj] ++ seg₂)).Nodup by
      simpa [List.append_assoc] using (List.nodup_append.mp hnodup₂).1)).2.2
      (.pickup oi) (by simp) (.pickup oi) (by simp [hm]) rfl
  have hT_split : T = seg₀ ++ (SignedOrder.pickup oi :: (seg₁ ++
      (SignedOrder.pickup oj :: (seg₂ ++ (SignedOrder.delivery oi :: seg₃))))) := by
    rw [hT₂]; simp [List.append_assoc]
  rw [hT_split, runLifoStack_append] at hRun
  cases hs₀ : runLifoStack [] seg₀ with
  | none => rw [hs₀, Option.bind_none] at hRun; cases hRun
  | some s₀ =>
    rw [hs₀, Option.bind_some, runLifoStack_cons_pickup, runLifoStack_append] at hRun
    cases h1 : runLifoStack (oi :: s₀) seg₁ with
    | none => rw [h1, Option.bind_none] at hRun; cases hRun
    | some s₁ =>
      obtain ⟨_, _, hs₁⟩ := runLifoStack_barrier (above := []) (below := s₀) hdi_not_seg₁ h1
      rw [h1, Option.bind_some, runLifoStack_cons_pickup, runLifoStack_append] at hRun
      cases h2 : runLifoStack (oj :: s₁) seg₂ with
      | none => rw [h2, Option.bind_none] at hRun; cases hRun
      | some s₂ =>
        obtain ⟨above₂, habove₂, hs₂⟩ :=
          runLifoStack_barrier (above := []) (below := s₁) hdj_not_seg₂ h2
        rw [h2, Option.bind_some, hs₂] at hRun
        cases above₂ with
        | nil =>
          simp only [List.nil_append, List.cons_append] at hRun
          rw [runLifoStack_cons_delivery_ne (Ne.symm hne_ij)] at hRun; cases hRun
        | cons y ys =>
          simp only [List.cons_append] at hRun
          by_cases hyoi : y = oi
          · subst hyoi
            rcases mem_of_runLifoStack_eq_some habove₂ List.mem_cons_self with hnil | hmem
            · cases hnil
            · exact absurd hmem hpi_not_seg₂
          · rw [runLifoStack_cons_delivery_ne hyoi] at hRun; cases hRun

/-- **Stack-bottom invariance**: if `seg` leaves `final` from `initStack`, extending the bottom of
`initStack` by `s` yields `final ++ s`. -/
theorem runLifoStack_append_bottom (initStack final s : List O) (seg : List (SignedOrder O))
    (h : runLifoStack initStack seg = some final) :
    runLifoStack (initStack ++ s) seg = some (final ++ s) := by
  induction seg generalizing initStack with
  | nil => simp only [runLifoStack_nil, Option.some.injEq] at h; subst h; rfl
  | cons ev rest ih =>
    cases ev with
    | pickup o => rw [runLifoStack_cons_pickup] at h ⊢; exact ih (o :: initStack) h
    | delivery o =>
      cases initStack with
      | nil => simp at h
      | cons x xs =>
        by_cases hxo : x = o
        · subst hxo; rw [runLifoStack_cons_delivery_eq] at h
          rw [List.cons_append, runLifoStack_cons_delivery_eq]; exact ih xs h
        · rw [runLifoStack_cons_delivery_ne hxo] at h; cases h

/-- **Stack-bottom invariance**: if `seg` runs from an empty stack to an empty stack, then running
`seg` on any initial stack `s` returns `some s`. -/
theorem runLifoStack_of_empty_eq_empty {seg : List (SignedOrder O)}
    (h : runLifoStack [] seg = some []) (s : List O) : runLifoStack s seg = some s := by
  simpa using runLifoStack_append_bottom [] [] s seg h

end PositionAndStack

section BalancedAndSplice

variable {O : Type*} [DecidableEq O]

/-- A signed sequence `seg` is balanced when it is well-formed (with no carried orders) and
executes on the LIFO stack machine from `[]` to `some []`. -/
def IsBalancedSignedSeq (seg : List (SignedOrder O)) : Prop :=
  IsWellFormedSignedTrace [] seg ∧ runLifoStack [] seg = some []

theorem isBalancedSignedSeq_def (seg : List (SignedOrder O)) : IsBalancedSignedSeq seg =
    (IsWellFormedSignedTrace [] seg ∧ runLifoStack [] seg = some []) := rfl

@[simp, grind =] theorem isBalancedSignedSeq_iff (seg : List (SignedOrder O)) :
    IsBalancedSignedSeq seg ↔ IsWellFormedSignedTrace [] seg ∧ runLifoStack [] seg = some [] :=
  Iff.rfl

/-- Any duplicate-free signed sequence executing from `[]` to `some []` is well-formed and hence
balanced. -/
theorem isBalancedSignedSeq_of_nodup_of_runLifoStack {seg : List (SignedOrder O)}
    (hnodup : seg.Nodup) (hRun : runLifoStack [] seg = some []) : IsBalancedSignedSeq seg := by
  have hpickup : ∀ o, SignedOrder.pickup o ∈ seg →
      SignedOrder.delivery o ∈ seg ∧ seg.idxOf (.pickup o) < seg.idxOf (.delivery o) := by
    intro o ho; obtain ⟨m₁, m₂, hsplit⟩ := List.append_of_mem ho
    have hnodup' : (m₁ ++ .pickup o :: m₂).Nodup := hsplit ▸ hnodup
    have hrun' := hRun; rw [hsplit, runLifoStack_append] at hrun'
    cases hm₁ : runLifoStack [] m₁ with
    | none => rw [hm₁, Option.bind_none] at hrun'; cases hrun'
    | some s₁ =>
      rw [hm₁, Option.bind_some, runLifoStack_cons_pickup] at hrun'
      have hd_m₂ : SignedOrder.delivery o ∈ m₂ := by
        by_contra hnot
        obtain ⟨above', _, hfin⟩ := runLifoStack_barrier (above := []) (below := s₁) hnot hrun'
        have hnil : above' ++ [o] ++ s₁ = [] := hfin.symm; simp at hnil
      have hd_not_m₁ : SignedOrder.delivery o ∉ m₁ := fun hm ↦
        (List.nodup_append.mp hnodup').2.2 (.delivery o) hm (.delivery o)
          (List.mem_cons_of_mem _ hd_m₂) rfl
      refine ⟨hsplit ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hd_m₂), ?_⟩
      have hp_idx : seg.idxOf (.pickup o) = m₁.length := hsplit ▸ idxOf_eq_length_of_split hnodup'
      have hd_idx : seg.idxOf (.delivery o) = m₁.length + 1 + m₂.idxOf (.delivery o) := by
        rw [hsplit, List.idxOf_append_of_notMem hd_not_m₁,
          List.idxOf_cons_ne _ (SignedOrder.pickup_ne_delivery _ _)]; omega
      omega
  have hdelivery : ∀ o, SignedOrder.delivery o ∈ seg → SignedOrder.pickup o ∈ seg := by
    intro o ho; obtain ⟨m₁, m₂, hsplit⟩ := List.append_of_mem ho
    have hrun' := hRun; rw [hsplit, runLifoStack_append] at hrun'
    cases hm₁ : runLifoStack [] m₁ with
    | none => rw [hm₁, Option.bind_none] at hrun'; cases hrun'
    | some s₁ =>
      rw [hm₁, Option.bind_some] at hrun'
      cases s₁ with
      | nil => simp at hrun'
      | cons x xs =>
        by_cases hxo : x = o
        · subst hxo
          rcases mem_of_runLifoStack_eq_some hm₁ List.mem_cons_self with hnil | hp
          · cases hnil
          · exact hsplit ▸ List.mem_append_left _ hp
        · rw [runLifoStack_cons_delivery_ne hxo] at hrun'; cases hrun'
  refine ⟨?_, hRun⟩; rw [isWellFormedSignedTrace_iff]
  refine ⟨hnodup, fun ev hev ↦ ?_, fun o ho ↦ (hpickup o (by simpa using ho)).2⟩
  simp only [fullSignedTrace_nil] at hev ⊢
  cases ev with
  | pickup o => exact ⟨hev, (hpickup o hev).1⟩
  | delivery o => exact ⟨hdelivery o hev, hev⟩

/-- The empty sequence is balanced. -/
theorem isBalancedSignedSeq_nil : IsBalancedSignedSeq ([] : List (SignedOrder O)) := by
  simp [isBalancedSignedSeq_iff]

/-- A single matched pickup-delivery pair `[.pickup o, .delivery o]` is balanced. -/
theorem isBalancedSignedSeq_single_pair (o : O) : IsBalancedSignedSeq [.pickup o, .delivery o] :=
  isBalancedSignedSeq_of_nodup_of_runLifoStack (by simp) (by simp)

/-- Wrapping a balanced sequence `mid` in a fresh outer pair `.pickup o :: mid ++ [.delivery o]`
yields a balanced sequence. -/
theorem isBalancedSignedSeq_wrap {mid : List (SignedOrder O)} {o : O}
    (hmid : IsBalancedSignedSeq mid) (ho : o ∉ mid.map SignedOrder.orderOf) :
    IsBalancedSignedSeq (.pickup o :: mid ++ [.delivery o]) := by
  have hp_not : SignedOrder.pickup o ∉ mid := fun h ↦ ho (List.mem_map_of_mem h)
  have hd_not : SignedOrder.delivery o ∉ mid := fun h ↦ ho (List.mem_map_of_mem h)
  have hnodup : (SignedOrder.pickup o :: mid ++ [SignedOrder.delivery o]).Nodup := by
    rw [List.cons_append, List.nodup_cons]
    exact ⟨fun h ↦ (List.mem_append.mp h).elim hp_not (by simp), List.nodup_append.mpr
      ⟨hmid.1.events_nodup, List.nodup_singleton _, fun _ h₁ _ h₂ heq ↦
        hd_not (by cases List.mem_singleton.mp h₂; exact heq ▸ h₁)⟩⟩
  have hrun :
      runLifoStack [] (SignedOrder.pickup o :: mid ++ [SignedOrder.delivery o]) = some [] := by
    rw [List.cons_append, runLifoStack_cons_pickup, runLifoStack_append,
      runLifoStack_of_empty_eq_empty hmid.2, Option.bind_some, runLifoStack_cons_delivery_eq,
      runLifoStack_nil]
  exact isBalancedSignedSeq_of_nodup_of_runLifoStack hnodup hrun

/-- Iterated nested wrap (bridge): wrapping a balanced sequence `mid` by a duplicate-free list `ls`
of fresh orders yields a balanced sequence `ls.map .pickup ++ mid ++ ls.reverse.map .delivery`. -/
theorem isBalancedSignedSeq_bridge {ls : List O} {mid : List (SignedOrder O)}
    (hls : ls.Nodup) (hmid : IsBalancedSignedSeq mid)
    (hdisj : List.Disjoint ls (mid.map SignedOrder.orderOf)) :
    IsBalancedSignedSeq
      (ls.map SignedOrder.pickup ++ mid ++ ls.reverse.map SignedOrder.delivery) := by
  induction ls with
  | nil => simpa using hmid
  | cons o os ih =>
    have ho_not_os : o ∉ os := (List.nodup_cons.mp hls).1
    have hinner := ih (List.nodup_cons.mp hls).2 fun x hx ↦ hdisj (List.mem_cons_of_mem _ hx)
    have ho_not_inner : o ∉ (os.map SignedOrder.pickup ++ mid ++
        os.reverse.map SignedOrder.delivery).map SignedOrder.orderOf := by
      simp only [List.map_append, List.map_map, List.mem_append]; rintro ((h | h) | h)
      · rcases List.mem_map.mp h with ⟨x, hx, hxo⟩; exact ho_not_os (hxo ▸ hx)
      · exact hdisj List.mem_cons_self h
      · rcases List.mem_map.mp h with ⟨x, hx, hxo⟩; exact ho_not_os (hxo ▸ List.mem_reverse.mp hx)
    simpa [List.map_cons, List.reverse_cons, List.map_append, List.append_assoc] using
      isBalancedSignedSeq_wrap hinner ho_not_inner

/-- Concatenating two order-disjoint balanced sequences produces a balanced sequence. -/
theorem IsBalancedSignedSeq.append {s₁ s₂ : List (SignedOrder O)}
    (h₁ : IsBalancedSignedSeq s₁) (h₂ : IsBalancedSignedSeq s₂)
    (hdisj : List.Disjoint (s₁.map SignedOrder.orderOf) (s₂.map SignedOrder.orderOf)) :
    IsBalancedSignedSeq (s₁ ++ s₂) :=
  isBalancedSignedSeq_of_nodup_of_runLifoStack
    (List.nodup_append.mpr ⟨h₁.1.events_nodup, h₂.1.events_nodup,
      fun _ hev₁ _ hev₂ heq ↦ hdisj (List.mem_map_of_mem hev₁) (heq ▸ List.mem_map_of_mem hev₂)⟩)
    (by rw [runLifoStack_append, h₁.2, Option.bind_some, h₂.2])

/-- Removing a balanced middle subsegment preserves `IsWellFormedSignedTrace`. -/
theorem extract_wellFormed_of_balanced_mid (carried : List O)
    (e₁ seg e₂ : List (SignedOrder O))
    (hWF : IsWellFormedSignedTrace carried (e₁ ++ seg ++ e₂))
    (hseg : IsBalancedSignedSeq seg) : IsWellFormedSignedTrace carried (e₁ ++ e₂) := by
  let l₁ := carried.map SignedOrder.pickup ++ e₁
  have hT_eq : fullSignedTrace carried (e₁ ++ seg ++ e₂) = (l₁ ++ seg) ++ e₂ := by
    simp [fullSignedTrace_def, l₁, List.append_assoc]
  have hT'_eq : fullSignedTrace carried (e₁ ++ e₂) = l₁ ++ e₂ := by
    simp [fullSignedTrace_def, l₁, List.append_assoc]
  obtain ⟨hnodup_rem, _, hdisj_seg⟩ := nodup_insert_iff.mp (hT_eq ▸ hWF.nodup)
  have hdisj_ord : ∀ ev ∈ l₁ ++ e₂,
      SignedOrder.pickup ev.orderOf ∉ seg ∧ SignedOrder.delivery ev.orderOf ∉ seg := by
    intro ev hev; refine ⟨fun hp ↦ ?_, fun hd ↦ ?_⟩
    · have hd : SignedOrder.delivery ev.orderOf ∈ seg := by
        simpa using (hseg.1.pickup_mem_iff_delivery_mem ev.orderOf).mp (by simpa using hp)
      cases ev <;> [exact hdisj_seg hp hev; exact hdisj_seg hd hev]
    · have hp : SignedOrder.pickup ev.orderOf ∈ seg := by
        simpa using (hseg.1.pickup_mem_iff_delivery_mem ev.orderOf).mpr (by simpa using hd)
      cases ev <;> [exact hdisj_seg hp hev; exact hdisj_seg hd hev]
  have drop_mem : ∀ {z}, z ∉ seg → z ∈ (l₁ ++ seg) ++ e₂ → z ∈ l₁ ++ e₂ := fun hz hmem ↦
    (List.mem_append.mp hmem).elim
      (fun h12 ↦ (List.mem_append.mp h12).elim (List.mem_append_left _) (fun hm ↦ absurd hm hz))
      (List.mem_append_right _)
  rw [isWellFormedSignedTrace_iff, hT'_eq]
  refine ⟨hnodup_rem, fun ev hev ↦ ?_, fun o ho ↦ ?_⟩
  · have hpair := hWF.2.1 ev (hT_eq ▸ (List.mem_append.mp hev).elim
      (fun h ↦ List.mem_append_left _ (List.mem_append_left _ h)) (List.mem_append_right _))
    have hnot := hdisj_ord ev hev
    exact ⟨drop_mem hnot.1 (hT_eq ▸ hpair.1), (List.mem_append.mp hpair.2).elim
      (fun h12 ↦ (List.mem_append.mp h12).elim (List.mem_append_left _)
        (fun hm ↦ absurd hm hnot.2)) (List.mem_append_right _)⟩
  · have hp_full : SignedOrder.pickup o ∈ (l₁ ++ seg) ++ e₂ :=
      (List.mem_append.mp ho).elim (fun h ↦ List.mem_append_left _ (List.mem_append_left _ h))
        (List.mem_append_right _)
    have hnot := hdisj_ord (.pickup o) ho
    have hd_rem := drop_mem hnot.2 (hT_eq ▸ (delivery_mem_fullSignedTrace_iff carried
      (e₁ ++ seg ++ e₂) o).mpr ((hWF.pickup_mem_iff_delivery_mem o).mp (hT_eq ▸ hp_full)))
    exact (idxOf_insert_lt_iff hnodup_rem hnot.1 hnot.2 ho hd_rem).mp
      (hT_eq ▸ hWF.pickup_lt_delivery (hT_eq ▸ hp_full))

private lemma runLifoStack_eq_some_nil_of_isLifoPosition {T : List (SignedOrder O)}
    (hWF : IsWellFormedSignedTrace [] T)
    (hlifo : IsLifoPosition (fullUnsignedTrace [] T) (fullUnsignedTrace [] T).toFinset) :
    runLifoStack [] T = some [] := by
  suffices hgen : ∀ n (T : List (SignedOrder O)), T.length = n → IsWellFormedSignedTrace [] T →
      IsLifoPosition (fullUnsignedTrace [] T) (fullUnsignedTrace [] T).toFinset →
      runLifoStack [] T = some [] from hgen T.length T rfl hWF hlifo
  intro n; induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro T hlen hWFT hlifoT
    by_cases hT_empty : T = []
    · subst hT_empty; rfl
    · have hAne : (fullUnsignedTrace [] T).toFinset.Nonempty :=
        ⟨(T.head hT_empty).orderOf, List.mem_toFinset.mpr ((hWFT.mem_fullUnsignedTrace_iff _).mpr
          (by simpa using (hWFT.2.1 (T.head hT_empty) (by simp [List.head_mem])).1))⟩
      obtain ⟨o, ho_mem, hmin⟩ := Finset.exists_min_image (fullUnsignedTrace [] T).toFinset
        (fun x ↦ T.idxOf (.delivery x) - T.idxOf (.pickup x)) hAne
      have ho_p : SignedOrder.pickup o ∈ T := by
        simpa using (hWFT.mem_fullUnsignedTrace_iff o).mp (List.mem_toFinset.mp ho_mem)
      have ho_d : SignedOrder.delivery o ∈ T := by
        simpa using (hWFT.pickup_mem_iff_delivery_mem o).mp (by simpa using ho_p)
      have ho_lt : T.idxOf (.pickup o) < T.idxOf (.delivery o) := by
        simpa using hWFT.pickup_lt_delivery (by simpa using ho_p)
      have hd_lt_len : T.idxOf (.delivery o) < T.length := List.idxOf_lt_length_of_mem ho_d
      have hidx_iff := (isLifoPosition_iff_idxOf hWFT).mp hlifoT
      have hmin_all : ∀ x, SignedOrder.pickup x ∈ T → T.idxOf (.delivery o) - T.idxOf (.pickup o) ≤
          T.idxOf (.delivery x) - T.idxOf (.pickup x) := fun x hx ↦
        hmin x (List.mem_toFinset.mpr ((hWFT.mem_fullUnsignedTrace_iff x).mpr (by simpa using hx)))
      have hadj : T.idxOf (.delivery o) = T.idxOf (.pickup o) + 1 := by
        by_contra hne
        have hlt_mid : T.idxOf (.pickup o) + 1 < T.idxOf (.delivery o) := by omega
        have hmid_lt : T.idxOf (.pickup o) + 1 < T.length := lt_trans hlt_mid hd_lt_len
        let ev := T[T.idxOf (.pickup o) + 1]'hmid_lt; let o' := ev.orderOf
        have hp'_mem : SignedOrder.pickup o' ∈ T := by
          simpa using (hWFT.2.1 ev (List.getElem_mem hmid_lt)).1
        have hpo'_lt_do' : T.idxOf (.pickup o') < T.idxOf (.delivery o') := by
          simpa using hWFT.pickup_lt_delivery (by simpa using hp'_mem)
        have hev_idx : T.idxOf ev = T.idxOf (.pickup o) + 1 := hWFT.nodup.idxOf_getElem _ hmid_lt
        cases hev : ev with
        | pickup x =>
          have hp'_eq : T.idxOf (.pickup o') = T.idxOf (.pickup o) + 1 := by
            simpa [o', hev] using hev_idx
          have hcases := hidx_iff o o' (by simpa using ho_p) (by simpa using hp'_mem)
            (by simp [hp'_eq])
          simp only [fullSignedTrace_nil] at hcases
          rcases hcases with h1 | h2
          · omega
          · have := hmin_all o' hp'_mem; omega
        | delivery x =>
          have hd'_eq : T.idxOf (.delivery o') = T.idxOf (.pickup o) + 1 := by
            simpa [o', hev] using hev_idx
          have hp'_ne_p : T.idxOf (.pickup o') ≠ T.idxOf (.pickup o) := fun heq ↦ by
            have hxo : o' = o := SignedOrder.pickup.inj ((List.idxOf_inj hp'_mem).mp heq)
            rw [hxo] at hd'_eq; omega
          have hcases := hidx_iff o' o (by simpa using hp'_mem) (by simpa using ho_p)
            (by simpa using show T.idxOf (.pickup o') < T.idxOf (.pickup o) by omega)
          simp only [fullSignedTrace_nil] at hcases; omega
      let p := T.idxOf (.pickup o); let e₁ := T.take p; let e₂ := T.drop (p + 2)
      have hp_lt_len : p < T.length := List.idxOf_lt_length_of_mem ho_p
      have hp1_lt_len : p + 1 < T.length := by rw [← hadj]; exact hd_lt_len
      have hTp1 : T[p + 1]'hp1_lt_len = .delivery o := by
        have htmp := List.getElem_idxOf hd_lt_len; simpa [p, hadj] using htmp
      have hsplit : T = e₁ ++ [SignedOrder.pickup o, SignedOrder.delivery o] ++ e₂ := by
        have h1 : T.drop p = .pickup o :: .delivery o :: e₂ := by
          rw [List.drop_eq_getElem_cons hp_lt_len, List.getElem_idxOf hp_lt_len,
            List.drop_eq_getElem_cons hp1_lt_len, hTp1]
        rw [← List.take_append_drop p T, h1]; simp [e₁, e₂, List.append_assoc]
      let T' := e₁ ++ e₂
      have hT'_len : T'.length < n := by
        have hlen' : T.length =
            (e₁ ++ [SignedOrder.pickup o, SignedOrder.delivery o] ++ e₂).length :=
          congrArg List.length hsplit
        simp only [List.length_append, List.length_cons, List.length_nil] at hlen'
        simp only [T', List.length_append]; omega
      have hWF_T' := extract_wellFormed_of_balanced_mid [] e₁ [.pickup o, .delivery o] e₂
        (hsplit ▸ hWFT) (isBalancedSignedSeq_single_pair o)
      have hdisj_mid := (nodup_insert_iff.mp (hsplit ▸ hWFT.nodup)).2.2
      have hnot_mid : ∀ ev ∈ T', ev.orderOf ≠ o := fun ev hev heq ↦ by
        cases ev <;> simp only [SignedOrder.orderOf_pickup, SignedOrder.orderOf_delivery] at heq <;>
          exact hdisj_mid (by simp [heq]) hev
      have hlifo_T' :
          IsLifoPosition (fullUnsignedTrace [] T') (fullUnsignedTrace [] T').toFinset := by
        rw [isLifoPosition_iff_idxOf hWF_T']; intro oi oj hi hj hpi_lt_pj
        simp only [fullSignedTrace_nil] at hi hj hpi_lt_pj ⊢
        have hoi_ne : oi ≠ o := hnot_mid (.pickup oi) hi
        have hoj_ne : oj ≠ o := hnot_mid (.pickup oj) hj
        have hnodup_T' : (e₁ ++ e₂).Nodup := by simpa using hWF_T'.nodup
        have hdi_T' := (hWF_T'.pickup_mem_iff_delivery_mem oi).mp (by simpa using hi)
        have hdj_T' := (hWF_T'.pickup_mem_iff_delivery_mem oj).mp (by simpa using hj)
        have lift : ∀ {z}, z ∈ T' → z ∈ T := fun hz ↦ hsplit ▸ (List.mem_append.mp hz).elim
          (fun h ↦ List.mem_append_left _ (List.mem_append_left _ h)) (List.mem_append_right _)
        have hlt_T : T.idxOf (.pickup oi) < T.idxOf (.pickup oj) := hsplit ▸
          (idxOf_insert_lt_iff (mid := [.pickup o, .delivery o]) hnodup_T'
            (by simp [hoi_ne]) (by simp [hoj_ne]) hi hj).mpr hpi_lt_pj
        have hres := hidx_iff oi oj (by simpa using lift hi) (by simpa using lift hj) (by simpa)
        simp only [fullSignedTrace_nil] at hres; rw [hsplit] at hres
        exact hres.imp
          (fun h1 ↦ (idxOf_insert_lt_iff (mid := [.pickup o, .delivery o]) hnodup_T'
            (by simp [hoi_ne]) (by simp [hoj_ne]) (by simpa using hdi_T') hj).mp h1)
          (fun h2 ↦ (idxOf_insert_lt_iff (mid := [.pickup o, .delivery o]) hnodup_T'
            (by simp [hoj_ne]) (by simp [hoi_ne]) (by simpa using hdj_T')
              (by simpa using hdi_T')).mp h2)
      have hrun_T' := ih T'.length hT'_len T' rfl hWF_T' hlifo_T'
      rw [hsplit, List.append_assoc, runLifoStack_append]; rw [runLifoStack_append] at hrun_T'
      cases he₁ : runLifoStack [] e₁ with
      | none => rw [he₁, Option.bind_none] at hrun_T'; cases hrun_T'
      | some s₁ =>
        rw [he₁, Option.bind_some] at hrun_T'
        rw [Option.bind_some, runLifoStack_append, runLifoStack_cons_pickup,
          runLifoStack_cons_delivery_eq, runLifoStack_nil, Option.bind_some, hrun_T']

/-- **Main Theorem 1**: On a well-formed signed trace `(carried, events)`, the position-based LIFO
condition on `fullUnsignedTrace carried events` holds if and only if the deterministic LIFO stack
machine started from `carried.reverse` accepts `events` with an empty final stack. -/
theorem isLifoPosition_iff_runLifoStack (carried : List O) (events : List (SignedOrder O))
    (hWF : IsWellFormedSignedTrace carried events) :
    IsLifoPosition (fullUnsignedTrace carried events)
      (fullUnsignedTrace carried events).toFinset ↔
      runLifoStack carried.reverse events = some [] := by
  have hWF_full := (isWellFormedSignedTrace_nil_fullSignedTrace_iff carried events).mpr hWF
  have hU : fullUnsignedTrace [] (fullSignedTrace carried events) =
      fullUnsignedTrace carried events := by
    rw [fullUnsignedTrace_eq_append, List.nil_append, fullUnsignedTrace_def]
  rw [← runLifoStack_nil_fullSignedTrace]
  exact ⟨fun hlifo ↦ runLifoStack_eq_some_nil_of_isLifoPosition hWF_full (hU ▸ hlifo),
    fun hrun ↦ hU ▸ isLifoPosition_of_runLifoStack_nil hWF_full hrun⟩

end BalancedAndSplice

end Papers.arxiv_2405_01915
