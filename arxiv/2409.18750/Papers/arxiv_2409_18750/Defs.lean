module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Bilò, Luciano Gualà, Stefano Leucci,
   Guido Proietti, Alessandro Straziota, "Temporal queries for dynamic temporal forests",
   arXiv:2409.18750, https://arxiv.org/abs/2409.18750. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.WithBot
import Mathlib.Tactic.Linarith

/-!
# Extended Integers, Finite-Set Successors, and Rooted Forests

This module provides the foundational discrete structures used throughout our formalization of
*Temporal queries for dynamic temporal forests* (Bilò, Gualà, Leucci, Proietti, Straziota,
`arXiv:2409.18750`), strictly under standard Lean axioms.

## Main definitions

* `ExtInt`, `ofInt`, `negExtInt`: extended integers `ℤ ∪ {-∞, +∞}` via `WithTop (WithBot ℤ)` with
  order-reversing negation.
* `finsetSucc`, `finsetPred`, `finsetStrictSucc`, `finsetStrictPred`, `extSucc`: finite-set
  successor and predecessor operations matching Section 2.
* `RootedForest`: finite rooted forest represented by an active vertex set `verts : Finset V` and
  an acyclic parent function `parent : V → Option V`, bridged to `SimpleGraph.IsAcyclic` via
  `RootedForest.toSimpleGraph`.
* `RootedForest.depth`, `RootedForest.rootOf`, `RootedForest.upPath`, `RootedForest.IsAncestor`,
  `RootedForest.IsProperAncestor`, `RootedForest.lca`, `RootedForest.walkUp`,
  `RootedForest.pathBetween`: structural rooted-forest operations and dynamic updates
  (`addSingleton`, `delSingleton`, `link`, `cut`).

## Main results

* `RootedForest.toSimpleGraph_isAcyclic`: the underlying undirected graph of every `RootedForest`
  is acyclic.
* `RootedForest.pathBetween_isPath`, `RootedForest.pathBetween_eq_of_isPath`,
  `RootedForest.pathBetween_append_of_mem_support`: uniqueness and splitting of simple paths in
  `RootedForest.toSimpleGraph`.
* `RootedForest.lca_eq_some_iff`, `RootedForest.existsUnique_child_ancestor`: exact
  characterizations of lowest common ancestors and child ancestors.
-/

public section

namespace Papers.arxiv_2409_18750

/-! ### Extended Integers `ℤ ∪ {-∞, +∞}` -/

/-- Extended integers `ℤ ∪ {-∞, +∞}`, represented canonically as `WithTop (WithBot ℤ)`. -/
abbrev ExtInt : Type := WithTop (WithBot ℤ)

/-- Embed an integer `z : ℤ` into `ExtInt`. -/
@[expose] def ofInt (z : ℤ) : ExtInt := ((z : WithBot ℤ) : WithTop (WithBot ℤ))

/-- Order-reversing negation on `ExtInt` sending `+∞ ↦ -∞`, `-∞ ↦ +∞`, and `z ↦ -z`. -/
@[expose] def negExtInt : ExtInt → ExtInt
  | ⊤ => ⊥
  | (x : WithBot ℤ) =>
    match x with
    | ⊥ => ⊤
    | (z : ℤ) => ofInt (-z)

/-- Eliminator splitting `ExtInt` into `⊥` (`-∞`), `⊤` (`+∞`), and finite integers `ofInt z`. -/
theorem extInt_cases {P : ExtInt → Prop} (hbot : P ⊥) (htop : P ⊤) (hfin : ∀ z : ℤ, P (ofInt z)) :
    ∀ x : ExtInt, P x
  | ⊤ => htop
  | (x : WithBot ℤ) =>
    match x with
    | ⊥ => hbot
    | (z : ℤ) => hfin z

@[simp] theorem negExtInt_top : negExtInt ⊤ = ⊥ := rfl

@[simp] theorem negExtInt_bot : negExtInt ⊥ = ⊤ := rfl

@[simp] theorem negExtInt_ofInt (z : ℤ) : negExtInt (ofInt z) = ofInt (-z) := rfl

@[simp] theorem negExtInt_negExtInt (x : ExtInt) : negExtInt (negExtInt x) = x := by
  induction x using extInt_cases with
  | hbot => rfl
  | htop => rfl
  | hfin z => simp only [negExtInt_ofInt, neg_neg]

@[simp] theorem ofInt_inj {a b : ℤ} : ofInt a = ofInt b ↔ a = b := by
  simp [ofInt]

@[simp] theorem ofInt_le_ofInt {a b : ℤ} : ofInt a ≤ ofInt b ↔ a ≤ b := by
  simp [ofInt]

@[simp] theorem ofInt_lt_ofInt {a b : ℤ} : ofInt a < ofInt b ↔ a < b := by
  simp [ofInt]

@[simp] theorem bot_ne_ofInt (z : ℤ) : (⊥ : ExtInt) ≠ ofInt z := by
  intro h
  have : (⊥ : WithBot ℤ) = (z : WithBot ℤ) := WithTop.coe_injective h
  exact WithBot.bot_ne_coe this

@[simp] theorem ofInt_ne_bot (z : ℤ) : ofInt z ≠ (⊥ : ExtInt) := (bot_ne_ofInt z).symm

@[simp] theorem ofInt_ne_top (z : ℤ) : ofInt z ≠ (⊤ : ExtInt) := WithTop.coe_ne_top

@[simp] theorem top_ne_ofInt (z : ℤ) : (⊤ : ExtInt) ≠ ofInt z := (ofInt_ne_top z).symm

@[simp] theorem bot_lt_ofInt (z : ℤ) : (⊥ : ExtInt) < ofInt z :=
  lt_of_le_of_ne bot_le (bot_ne_ofInt z)

@[simp] theorem ofInt_lt_top (z : ℤ) : ofInt z < (⊤ : ExtInt) :=
  lt_of_le_of_ne le_top (ofInt_ne_top z)

theorem negExtInt_le_negExtInt {x y : ExtInt} : negExtInt x ≤ negExtInt y ↔ y ≤ x := by
  induction x using extInt_cases with
  | hbot =>
    induction y using extInt_cases <;> simp
  | htop =>
    induction y using extInt_cases <;> simp
  | hfin a =>
    induction y using extInt_cases <;> simp

theorem negExtInt_antitone : Antitone negExtInt := fun _ _ h => negExtInt_le_negExtInt.mpr h

theorem negExtInt_eq_iff {x y : ExtInt} : negExtInt x = y ↔ x = negExtInt y := by
  constructor <;> intro h <;> subst h <;> simp

theorem exists_ofInt_between_iff {x y : ExtInt} :
    (∃ m : ℤ, x ≤ ofInt m ∧ ofInt m ≤ y) ↔ x ≤ y ∧ x ≠ ⊤ ∧ y ≠ ⊥ := by
  constructor
  · rintro ⟨m, hxm, hmy⟩
    refine ⟨hxm.trans hmy, ?_, ?_⟩
    · intro hx; subst hx; exact not_le_of_gt (ofInt_lt_top m) hxm
    · intro hy; subst hy; exact not_le_of_gt (bot_lt_ofInt m) hmy
  · rintro ⟨hxy, hx, hy⟩
    induction x using extInt_cases with
    | hbot =>
      induction y using extInt_cases with
      | hbot => exact (hy rfl).elim
      | htop => exact ⟨0, bot_le, le_top⟩
      | hfin b => exact ⟨b, bot_le, le_rfl⟩
    | htop => exact (hx rfl).elim
    | hfin a =>
      induction y using extInt_cases with
      | hbot => exact (hy rfl).elim
      | htop => exact ⟨a, le_rfl, le_top⟩
      | hfin b => exact ⟨a, le_rfl, hxy⟩

/-! ### Finite-Set Successor and Predecessor -/

section FinsetSuccPred

variable {α : Type*} [LinearOrder α]

/-- The successor `succ(x, X)` of `x` in a finite set `X`: the minimum element `y ∈ X` with
`x ≤ y`, or `none` if no such element exists. -/
def finsetSucc (X : Finset α) (x : α) : Option α :=
  WithTop.recTopCoe none some (X.filter (fun y => x ≤ y)).min

/-- The predecessor `pred(x, X)` of `x` in a finite set `X`: the maximum element `y ∈ X` with
`y ≤ x`, or `none` if no such element exists. -/
def finsetPred (X : Finset α) (x : α) : Option α :=
  WithBot.recBotCoe none some (X.filter (fun y => y ≤ x)).max

/-- The strict successor `succ(x, X \ {x})`: the minimum element `y ∈ X` with `x < y`. -/
def finsetStrictSucc (X : Finset α) (x : α) : Option α :=
  WithTop.recTopCoe none some (X.filter (fun y => x < y)).min

/-- The strict predecessor `pred(x, X \ {x})`: the maximum element `y ∈ X` with `y < x`. -/
def finsetStrictPred (X : Finset α) (x : α) : Option α :=
  WithBot.recBotCoe none some (X.filter (fun y => y < x)).max

theorem finsetSucc_eq_none_iff {X : Finset α} {x : α} :
    finsetSucc X x = none ↔ ∀ y ∈ X, y < x := by
  unfold finsetSucc
  cases h : (X.filter (fun y => x ≤ y)).min with
  | top =>
    simp only [WithTop.recTopCoe_top, true_iff]
    rw [Finset.min_eq_top, Finset.filter_eq_empty_iff] at h
    intro y hy
    exact lt_of_not_ge (h hy)
  | coe a =>
    simp only [WithTop.recTopCoe_coe, reduceCtorEq, false_iff, not_forall, not_lt]
    have ha := Finset.mem_of_min h
    rw [Finset.mem_filter] at ha
    exact ⟨a, ha.1, ha.2⟩

theorem finsetSucc_eq_some_iff {X : Finset α} {x a : α} :
    finsetSucc X x = some a ↔ a ∈ X ∧ x ≤ a ∧ ∀ y ∈ X, x ≤ y → a ≤ y := by
  unfold finsetSucc
  cases h : (X.filter (fun y => x ≤ y)).min with
  | top =>
    simp only [WithTop.recTopCoe_top, reduceCtorEq, false_iff]
    rw [Finset.min_eq_top, Finset.filter_eq_empty_iff] at h
    rintro ⟨ha, hxa, _⟩
    exact h ha hxa
  | coe b =>
    simp only [WithTop.recTopCoe_coe, Option.some.injEq]
    have hb := Finset.mem_of_min h
    rw [Finset.mem_filter] at hb
    constructor
    · rintro rfl
      refine ⟨hb.1, hb.2, fun y hy hxy => ?_⟩
      exact Finset.min_le_of_eq (Finset.mem_filter.mpr ⟨hy, hxy⟩) h
    · rintro ⟨ha, hxa, hmin⟩
      exact le_antisymm (Finset.min_le_of_eq (Finset.mem_filter.mpr ⟨ha, hxa⟩) h)
        (hmin b hb.1 hb.2)

theorem finsetPred_eq_none_iff {X : Finset α} {x : α} :
    finsetPred X x = none ↔ ∀ y ∈ X, x < y := by
  unfold finsetPred
  cases h : (X.filter (fun y => y ≤ x)).max with
  | bot =>
    simp only [WithBot.recBotCoe_bot, true_iff]
    rw [Finset.max_eq_bot, Finset.filter_eq_empty_iff] at h
    intro y hy
    exact lt_of_not_ge (h hy)
  | coe a =>
    simp only [WithBot.recBotCoe_coe, reduceCtorEq, false_iff, not_forall, not_lt]
    have ha := Finset.mem_of_max h
    rw [Finset.mem_filter] at ha
    exact ⟨a, ha.1, ha.2⟩

theorem finsetPred_eq_some_iff {X : Finset α} {x a : α} :
    finsetPred X x = some a ↔ a ∈ X ∧ a ≤ x ∧ ∀ y ∈ X, y ≤ x → y ≤ a := by
  unfold finsetPred
  cases h : (X.filter (fun y => y ≤ x)).max with
  | bot =>
    simp only [WithBot.recBotCoe_bot, reduceCtorEq, false_iff]
    rw [Finset.max_eq_bot, Finset.filter_eq_empty_iff] at h
    rintro ⟨ha, hax, _⟩
    exact h ha hax
  | coe b =>
    simp only [WithBot.recBotCoe_coe, Option.some.injEq]
    have hb := Finset.mem_of_max h
    rw [Finset.mem_filter] at hb
    constructor
    · rintro rfl
      refine ⟨hb.1, hb.2, fun y hy hyx => ?_⟩
      exact Finset.le_max_of_eq (Finset.mem_filter.mpr ⟨hy, hyx⟩) h
    · rintro ⟨ha, hax, hmax⟩
      exact le_antisymm (hmax b hb.1 hb.2)
        (Finset.le_max_of_eq (Finset.mem_filter.mpr ⟨ha, hax⟩) h)

theorem finsetStrictSucc_eq_none_iff {X : Finset α} {x : α} :
    finsetStrictSucc X x = none ↔ ∀ y ∈ X, y ≤ x := by
  unfold finsetStrictSucc
  cases h : (X.filter (fun y => x < y)).min with
  | top =>
    simp only [WithTop.recTopCoe_top, true_iff]
    rw [Finset.min_eq_top, Finset.filter_eq_empty_iff] at h
    intro y hy
    exact le_of_not_gt (h hy)
  | coe a =>
    simp only [WithTop.recTopCoe_coe, reduceCtorEq, false_iff, not_forall, not_le]
    have ha := Finset.mem_of_min h
    rw [Finset.mem_filter] at ha
    exact ⟨a, ha.1, ha.2⟩

theorem finsetStrictSucc_eq_some_iff {X : Finset α} {x a : α} :
    finsetStrictSucc X x = some a ↔ a ∈ X ∧ x < a ∧ ∀ y ∈ X, x < y → a ≤ y := by
  unfold finsetStrictSucc
  cases h : (X.filter (fun y => x < y)).min with
  | top =>
    simp only [WithTop.recTopCoe_top, reduceCtorEq, false_iff]
    rw [Finset.min_eq_top, Finset.filter_eq_empty_iff] at h
    rintro ⟨ha, hxa, _⟩
    exact h ha hxa
  | coe b =>
    simp only [WithTop.recTopCoe_coe, Option.some.injEq]
    have hb := Finset.mem_of_min h
    rw [Finset.mem_filter] at hb
    constructor
    · rintro rfl
      refine ⟨hb.1, hb.2, fun y hy hxy => ?_⟩
      exact Finset.min_le_of_eq (Finset.mem_filter.mpr ⟨hy, hxy⟩) h
    · rintro ⟨ha, hxa, hmin⟩
      exact le_antisymm (Finset.min_le_of_eq (Finset.mem_filter.mpr ⟨ha, hxa⟩) h)
        (hmin b hb.1 hb.2)

theorem finsetStrictPred_eq_none_iff {X : Finset α} {x : α} :
    finsetStrictPred X x = none ↔ ∀ y ∈ X, x ≤ y := by
  unfold finsetStrictPred
  cases h : (X.filter (fun y => y < x)).max with
  | bot =>
    simp only [WithBot.recBotCoe_bot, true_iff]
    rw [Finset.max_eq_bot, Finset.filter_eq_empty_iff] at h
    intro y hy
    exact le_of_not_gt (h hy)
  | coe a =>
    simp only [WithBot.recBotCoe_coe, reduceCtorEq, false_iff, not_forall, not_le]
    have ha := Finset.mem_of_max h
    rw [Finset.mem_filter] at ha
    exact ⟨a, ha.1, ha.2⟩

theorem finsetStrictPred_eq_some_iff {X : Finset α} {x a : α} :
    finsetStrictPred X x = some a ↔ a ∈ X ∧ a < x ∧ ∀ y ∈ X, y < x → y ≤ a := by
  unfold finsetStrictPred
  cases h : (X.filter (fun y => y < x)).max with
  | bot =>
    simp only [WithBot.recBotCoe_bot, reduceCtorEq, false_iff]
    rw [Finset.max_eq_bot, Finset.filter_eq_empty_iff] at h
    rintro ⟨ha, hax, _⟩
    exact h ha hax
  | coe b =>
    simp only [WithBot.recBotCoe_coe, Option.some.injEq]
    have hb := Finset.mem_of_max h
    rw [Finset.mem_filter] at hb
    constructor
    · rintro rfl
      refine ⟨hb.1, hb.2, fun y hy hyx => ?_⟩
      exact Finset.le_max_of_eq (Finset.mem_filter.mpr ⟨hy, hyx⟩) h
    · rintro ⟨ha, hax, hmax⟩
      exact le_antisymm (hmax b hb.1 hb.2)
        (Finset.le_max_of_eq (Finset.mem_filter.mpr ⟨ha, hax⟩) h)

/-- Extended-integer successor `succ(t, S) ∈ ℤ ∪ {+∞}` for `t : ExtInt` and `S : Finset ℤ`. -/
def extSucc (S : Finset ℤ) (t : ExtInt) : ExtInt :=
  match t with
  | ⊤ => ⊤
  | (x : WithBot ℤ) =>
    match x with
    | ⊥ =>
      match S.min with
      | ⊤ => ⊤
      | (a : ℤ) => ofInt a
    | (z : ℤ) =>
      match finsetSucc S z with
      | none => ⊤
      | some a => ofInt a

@[simp] theorem extSucc_top (S : Finset ℤ) : extSucc S ⊤ = ⊤ := by unfold extSucc; rfl

theorem extSucc_bot (S : Finset ℤ) :
    extSucc S ⊥ = match S.min with | ⊤ => ⊤ | (a : ℤ) => ofInt a := by
  unfold extSucc; rfl

theorem extSucc_ofInt (S : Finset ℤ) (z : ℤ) :
    extSucc S (ofInt z) = match finsetSucc S z with | none => ⊤ | some a => ofInt a := by
  unfold extSucc; rfl

theorem extSucc_ne_bot (S : Finset ℤ) (t : ExtInt) : extSucc S t ≠ ⊥ := by
  induction t using extInt_cases with
  | hbot =>
    rw [extSucc_bot]
    cases S.min <;> simp
  | htop => simp
  | hfin z =>
    rw [extSucc_ofInt]
    cases finsetSucc S z <;> simp

theorem extSucc_eq_top_iff {S : Finset ℤ} {t : ExtInt} :
    extSucc S t = ⊤ ↔ ∀ z ∈ S, ofInt z < t := by
  induction t using extInt_cases with
  | hbot =>
    rw [extSucc_bot]
    cases h : S.min with
    | top =>
      rw [Finset.min_eq_top] at h
      subst h; simp
    | coe a =>
      simp only [ofInt_ne_top, false_iff, not_forall, not_lt]
      exact ⟨a, Finset.mem_of_min h, bot_le⟩
  | htop => simp
  | hfin z =>
    rw [extSucc_ofInt]
    cases h : finsetSucc S z with
    | none =>
      rw [finsetSucc_eq_none_iff] at h
      simp only [true_iff]
      intro y hy
      exact ofInt_lt_ofInt.mpr (h y hy)
    | some a =>
      rw [finsetSucc_eq_some_iff] at h
      simp only [ofInt_ne_top, false_iff, not_forall, not_lt]
      exact ⟨a, h.1, ofInt_le_ofInt.mpr h.2.1⟩

theorem extSucc_eq_ofInt_iff {S : Finset ℤ} {t : ExtInt} {a : ℤ} :
    extSucc S t = ofInt a ↔ a ∈ S ∧ t ≤ ofInt a ∧ ∀ z ∈ S, t ≤ ofInt z → a ≤ z := by
  induction t using extInt_cases with
  | hbot =>
    rw [extSucc_bot]
    cases h : S.min with
    | top =>
      rw [Finset.min_eq_top] at h
      subst h; simp
    | coe b =>
      simp only [ofInt_inj, bot_le, true_and]
      have hb := Finset.mem_of_min h
      constructor
      · rintro rfl
        exact ⟨hb, fun z hz _ => Finset.min_le_of_eq hz h⟩
      · rintro ⟨ha, hmin⟩
        exact le_antisymm (Finset.min_le_of_eq ha h) (hmin b hb trivial)
  | htop => simp
  | hfin z =>
    rw [extSucc_ofInt]
    cases h : finsetSucc S z with
    | none =>
      rw [finsetSucc_eq_none_iff] at h
      simp only [top_ne_ofInt, false_iff]
      rintro ⟨ha, hza, _⟩
      exact not_lt_of_ge (ofInt_le_ofInt.mp hza) (h a ha)
    | some b =>
      rw [finsetSucc_eq_some_iff] at h
      simp only [ofInt_inj, ofInt_le_ofInt]
      constructor
      · rintro rfl; exact h
      · rintro ⟨ha, hza, hmin⟩
        exact le_antisymm (h.2.2 a ha hza) (hmin b h.1 h.2.1)

theorem extSucc_mono (S : Finset ℤ) : Monotone (extSucc S) := by
  intro t₁ t₂ hle
  cases h₂ : extSucc S t₂ using extInt_cases with
  | hbot => exact (extSucc_ne_bot S t₂ h₂).elim
  | htop => exact le_top
  | hfin a =>
    rw [extSucc_eq_ofInt_iff] at h₂
    cases h₁ : extSucc S t₁ using extInt_cases with
    | hbot => exact bot_le
    | htop =>
      rw [extSucc_eq_top_iff] at h₁
      exact (not_lt_of_ge (hle.trans h₂.2.1) (h₁ a h₂.1)).elim
    | hfin b =>
      rw [extSucc_eq_ofInt_iff] at h₁
      exact ofInt_le_ofInt.mpr (h₁.2.2 a h₂.1 (hle.trans h₂.2.1))

theorem extSucc_of_mem {S : Finset ℤ} {z : ℤ} (hz : z ∈ S) : extSucc S (ofInt z) = ofInt z :=
  extSucc_eq_ofInt_iff.mpr ⟨hz, le_rfl, fun _ _ h => ofInt_le_ofInt.mp h⟩

end FinsetSuccPred

/-! ### Finite Rooted Forests and SimpleGraph Bridge -/

/-- A finite rooted forest on vertex type `V`, consisting of an active finite vertex set `verts`
and an acyclic parent function `parent : V → Option V`. -/
@[ext]
structure RootedForest (V : Type*) [DecidableEq V] where
  /-- Active vertex set `V(F)`. -/
  verts : Finset V
  /-- Parent pointer: `none` for roots and inactive vertices, `some p` for non-roots. -/
  parent : V → Option V
  /-- Inactive vertices have no parent. -/
  parent_of_notMem : ∀ v, v ∉ verts → parent v = none
  /-- Every parent of an active vertex belongs to `verts`. -/
  parent_mem : ∀ {v p}, parent v = some p → p ∈ verts
  /-- Acyclicity: the child-to-parent relation is well-founded. -/
  acyclic : WellFounded (fun p v => parent v = some p)

namespace RootedForest

variable {V : Type*} [DecidableEq V]

/-- Depth `d(v)` of vertex `v`: hop distance from `v` to the root of its tree (`0` for roots). -/
noncomputable def depth (F : RootedForest V) (v : V) : ℕ :=
  F.acyclic.fix (fun x ih =>
    match h : F.parent x with
    | none => 0
    | some p => ih p h + 1) v

theorem depth_eq_zero_of_parent_none (F : RootedForest V) {v : V} (h : F.parent v = none) :
    F.depth v = 0 := by
  unfold depth
  rw [WellFounded.fix_eq]
  split
  · rfl
  · rename_i p hp; rw [h] at hp; cases hp

theorem depth_eq_succ_of_parent_some (F : RootedForest V) {v p : V} (h : F.parent v = some p) :
    F.depth v = F.depth p + 1 := by
  unfold depth
  rw [WellFounded.fix_eq]
  split
  · rename_i hn; rw [h] at hn; cases hn
  · rename_i p' hp'
    have heq : p' = p := Option.some.inj (hp'.symm.trans h)
    subst heq; rfl

theorem depth_lt_of_parent_some (F : RootedForest V) {v p : V} (h : F.parent v = some p) :
    F.depth p < F.depth v := by
  rw [F.depth_eq_succ_of_parent_some h]
  omega

theorem parent_ne_self (F : RootedForest V) {v p : V} (h : F.parent v = some p) : v ≠ p := by
  intro heq
  subst heq
  exact (Nat.lt_irrefl _) (F.depth_lt_of_parent_some h)

theorem mem_of_parent_some (F : RootedForest V) {v p : V} (h : F.parent v = some p) :
    v ∈ F.verts := by
  by_contra hv
  rw [F.parent_of_notMem v hv] at h
  cases h

/-- The root of the tree containing `v` in `F`. -/
noncomputable def rootOf (F : RootedForest V) (v : V) : V :=
  F.acyclic.fix (fun x ih =>
    match h : F.parent x with
    | none => x
    | some p => ih p h) v

theorem rootOf_of_parent_none (F : RootedForest V) {v : V} (h : F.parent v = none) :
    F.rootOf v = v := by
  unfold rootOf
  rw [WellFounded.fix_eq]
  split
  · rfl
  · rename_i p hp; rw [h] at hp; cases hp

theorem rootOf_of_parent_some (F : RootedForest V) {v p : V} (h : F.parent v = some p) :
    F.rootOf v = F.rootOf p := by
  unfold rootOf
  rw [WellFounded.fix_eq]
  split
  · rename_i hn; rw [h] at hn; cases hn
  · rename_i p' hp'
    have heq : p' = p := Option.some.inj (hp'.symm.trans h)
    subst heq; rfl

theorem parent_rootOf (F : RootedForest V) (v : V) : F.parent (F.rootOf v) = none := by
  induction v using F.acyclic.induction with
  | h x ih =>
    cases h : F.parent x with
    | none => rw [F.rootOf_of_parent_none h]; exact h
    | some p => rw [F.rootOf_of_parent_some h]; exact ih p h

theorem rootOf_mem (F : RootedForest V) {v : V} (hv : v ∈ F.verts) : F.rootOf v ∈ F.verts := by
  induction v using F.acyclic.induction with
  | h x ih =>
    cases h : F.parent x with
    | none => rw [F.rootOf_of_parent_none h]; exact hv
    | some p => rw [F.rootOf_of_parent_some h]; exact ih p h (F.parent_mem h)

/-- The upward vertex list `[v, p(v), ..., rootOf F v]` from `v` to its root. -/
noncomputable def upPath (F : RootedForest V) (v : V) : List V :=
  F.acyclic.fix (fun x ih =>
    match h : F.parent x with
    | none => [x]
    | some p => x :: ih p h) v

theorem upPath_of_parent_none (F : RootedForest V) {v : V} (h : F.parent v = none) :
    F.upPath v = [v] := by
  unfold upPath
  rw [WellFounded.fix_eq]
  split
  · rfl
  · rename_i p hp; rw [h] at hp; cases hp

theorem upPath_of_parent_some (F : RootedForest V) {v p : V} (h : F.parent v = some p) :
    F.upPath v = v :: F.upPath p := by
  unfold upPath
  rw [WellFounded.fix_eq]
  split
  · rename_i hn; rw [h] at hn; cases hn
  · rename_i p' hp'
    have heq : p' = p := Option.some.inj (hp'.symm.trans h)
    subst heq; rfl

theorem upPath_length (F : RootedForest V) (v : V) : (F.upPath v).length = F.depth v + 1 := by
  induction v using F.acyclic.induction with
  | h x ih =>
    cases h : F.parent x with
    | none => simp [F.upPath_of_parent_none h, F.depth_eq_zero_of_parent_none h]
    | some p => simp [F.upPath_of_parent_some h, F.depth_eq_succ_of_parent_some h, ih p h]

theorem self_mem_upPath (F : RootedForest V) (v : V) : v ∈ F.upPath v := by
  cases h : F.parent v with
  | none => simp [F.upPath_of_parent_none h]
  | some p => simp [F.upPath_of_parent_some h]

theorem rootOf_mem_upPath (F : RootedForest V) (v : V) : F.rootOf v ∈ F.upPath v := by
  induction v using F.acyclic.induction with
  | h x ih =>
    cases h : F.parent x with
    | none => simp [F.upPath_of_parent_none h, F.rootOf_of_parent_none h]
    | some p =>
      rw [F.upPath_of_parent_some h, F.rootOf_of_parent_some h]
      exact List.mem_cons_of_mem x (ih p h)

/-- Ancestor relation: `v` is an ancestor of `u` if `v` appears on `upPath F u`. -/
def IsAncestor (F : RootedForest V) (v u : V) : Prop := v ∈ F.upPath u

/-- Proper ancestor relation: `v` is an ancestor of `u` and `v ≠ u`. -/
def IsProperAncestor (F : RootedForest V) (v u : V) : Prop := F.IsAncestor v u ∧ v ≠ u

theorem isAncestor_iff (F : RootedForest V) {v u : V} : F.IsAncestor v u ↔ v ∈ F.upPath u :=
  Iff.rfl

theorem isProperAncestor_iff (F : RootedForest V) {v u : V} :
    F.IsProperAncestor v u ↔ F.IsAncestor v u ∧ v ≠ u := Iff.rfl

theorem isAncestor_refl (F : RootedForest V) (u : V) : F.IsAncestor u u :=
  F.self_mem_upPath u

theorem isAncestor_rootOf (F : RootedForest V) (u : V) : F.IsAncestor (F.rootOf u) u :=
  F.rootOf_mem_upPath u

theorem isAncestor_of_parent_some (F : RootedForest V) {u p : V} (h : F.parent u = some p) :
    F.IsAncestor p u := by
  rw [isAncestor_iff, F.upPath_of_parent_some h]
  exact List.mem_cons_of_mem u (F.self_mem_upPath p)

theorem isProperAncestor_of_parent_some (F : RootedForest V) {u p : V} (h : F.parent u = some p) :
    F.IsProperAncestor p u :=
  ⟨F.isAncestor_of_parent_some h, (F.parent_ne_self h).symm⟩

theorem depth_le_of_isAncestor (F : RootedForest V) {v u : V} (h : F.IsAncestor v u) :
    F.depth v ≤ F.depth u := by
  induction u using F.acyclic.induction with
  | h x ih =>
    cases hp : F.parent x with
    | none =>
      rw [isAncestor_iff, F.upPath_of_parent_none hp, List.mem_singleton] at h
      subst h; exact le_rfl
    | some p =>
      rw [isAncestor_iff, F.upPath_of_parent_some hp, List.mem_cons] at h
      rcases h with rfl | hmem
      · exact le_rfl
      · exact (ih p hp hmem).trans (Nat.le_of_lt (F.depth_lt_of_parent_some hp))

theorem depth_lt_of_isProperAncestor (F : RootedForest V) {v u : V}
    (h : F.IsProperAncestor v u) : F.depth v < F.depth u := by
  rcases h with ⟨hanc, hne⟩
  cases hp : F.parent u with
  | none =>
    rw [isAncestor_iff, F.upPath_of_parent_none hp, List.mem_singleton] at hanc
    exact (hne hanc).elim
  | some p =>
    rw [isAncestor_iff, F.upPath_of_parent_some hp, List.mem_cons] at hanc
    rcases hanc with rfl | hmem
    · exact (hne rfl).elim
    · exact Nat.lt_of_le_of_lt (F.depth_le_of_isAncestor hmem) (F.depth_lt_of_parent_some hp)

theorem isAncestor_parent_of_isProperAncestor (F : RootedForest V) {v u p : V}
    (h : F.IsProperAncestor v u) (hp : F.parent u = some p) : F.IsAncestor v p := by
  rcases h with ⟨hanc, hne⟩
  rw [isAncestor_iff, F.upPath_of_parent_some hp, List.mem_cons] at hanc
  exact hanc.resolve_left hne

theorem parent_some_of_isProperAncestor (F : RootedForest V) {v u : V}
    (h : F.IsProperAncestor v u) : ∃ p, F.parent u = some p ∧ F.IsAncestor v p := by
  cases hp : F.parent u with
  | none =>
    have hanc := h.1
    rw [isAncestor_iff, F.upPath_of_parent_none hp, List.mem_singleton] at hanc
    exact (h.2 hanc).elim
  | some p => exact ⟨p, rfl, F.isAncestor_parent_of_isProperAncestor h hp⟩

theorem isAncestor_trans (F : RootedForest V) {w v u : V}
    (hwv : F.IsAncestor w v) (hvu : F.IsAncestor v u) : F.IsAncestor w u := by
  induction u using F.acyclic.induction with
  | h x ih =>
    cases hp : F.parent x with
    | none =>
      rw [isAncestor_iff, F.upPath_of_parent_none hp, List.mem_singleton] at hvu
      subst hvu; exact hwv
    | some p =>
      rw [isAncestor_iff, F.upPath_of_parent_some hp, List.mem_cons] at hvu
      rcases hvu with rfl | hmem
      · exact hwv
      · rw [isAncestor_iff, F.upPath_of_parent_some hp]
        exact List.mem_cons_of_mem x (ih p hp hmem)

theorem isAncestor_antisymm (F : RootedForest V) {u v : V}
    (huv : F.IsAncestor u v) (hvu : F.IsAncestor v u) : u = v := by
  by_contra hne
  have h1 := F.depth_lt_of_isProperAncestor ⟨huv, hne⟩
  have h2 := F.depth_le_of_isAncestor hvu
  omega

theorem rootOf_eq_of_isAncestor (F : RootedForest V) {v u : V} (h : F.IsAncestor v u) :
    F.rootOf v = F.rootOf u := by
  induction u using F.acyclic.induction with
  | h x ih =>
    cases hp : F.parent x with
    | none =>
      rw [isAncestor_iff, F.upPath_of_parent_none hp, List.mem_singleton] at h
      subst h; rfl
    | some p =>
      rw [isAncestor_iff, F.upPath_of_parent_some hp, List.mem_cons] at h
      rcases h with rfl | hmem
      · rfl
      · rw [F.rootOf_of_parent_some hp]; exact ih p hp hmem

theorem isAncestor_total (F : RootedForest V) {a b u : V}
    (ha : F.IsAncestor a u) (hb : F.IsAncestor b u) :
    F.IsAncestor a b ∨ F.IsAncestor b a := by
  induction u using F.acyclic.induction with
  | h x ih =>
    cases hp : F.parent x with
    | none =>
      rw [isAncestor_iff, F.upPath_of_parent_none hp, List.mem_singleton] at ha hb
      subst ha; subst hb; exact Or.inl (F.isAncestor_refl _)
    | some p =>
      rw [isAncestor_iff, F.upPath_of_parent_some hp, List.mem_cons] at ha hb
      rcases ha with rfl | ha'
      · rcases hb with rfl | hb'
        · exact Or.inl (F.isAncestor_refl _)
        · exact Or.inr (F.isAncestor_trans hb' (F.isAncestor_of_parent_some hp))
      · rcases hb with rfl | hb'
        · exact Or.inl (F.isAncestor_trans ha' (F.isAncestor_of_parent_some hp))
        · exact ih p hp ha' hb'

theorem isAncestor_eq_of_same_depth (F : RootedForest V) {a b u : V}
    (ha : F.IsAncestor a u) (hb : F.IsAncestor b u) (hd : F.depth a = F.depth b) : a = b := by
  rcases F.isAncestor_total ha hb with hab | hba
  · by_contra hne
    have := F.depth_lt_of_isProperAncestor ⟨hab, hne⟩
    omega
  · by_contra hne
    have := F.depth_lt_of_isProperAncestor ⟨hba, Ne.symm hne⟩
    omega

theorem upPath_nodup (F : RootedForest V) (u : V) : (F.upPath u).Nodup := by
  induction u using F.acyclic.induction with
  | h x ih =>
    cases hp : F.parent x with
    | none => simp [F.upPath_of_parent_none hp]
    | some p =>
      rw [F.upPath_of_parent_some hp, List.nodup_cons]
      refine ⟨fun hmem => ?_, ih p hp⟩
      have hlt := F.depth_lt_of_parent_some hp
      have hle := F.depth_le_of_isAncestor hmem
      omega

/-- The unique ancestor of `u` whose parent is `v`, when `v` is a proper ancestor of `u`. -/
theorem existsUnique_child_ancestor (F : RootedForest V) {v u : V}
    (h : F.IsProperAncestor v u) :
    ∃! w, F.IsAncestor w u ∧ F.parent w = some v := by
  induction u using F.acyclic.induction with
  | h x ih =>
    obtain ⟨p, hp, hvp⟩ := F.parent_some_of_isProperAncestor h
    by_cases hvp_eq : v = p
    · subst hvp_eq
      refine ⟨x, ⟨F.isAncestor_refl x, hp⟩, fun w ⟨hwx, hwp⟩ => ?_⟩
      by_contra hne
      have hwp' := F.isAncestor_parent_of_isProperAncestor ⟨hwx, hne⟩ hp
      have h1 := F.depth_le_of_isAncestor hwp'
      have h2 := F.depth_lt_of_parent_some hwp
      omega
    · obtain ⟨w, ⟨hwp, hpw⟩, huniq⟩ := ih p hp ⟨hvp, hvp_eq⟩
      refine ⟨w, ⟨F.isAncestor_trans hwp (F.isAncestor_of_parent_some hp), hpw⟩,
        fun w' ⟨hw'x, hw'p⟩ => ?_⟩
      have hne : w' ≠ x := by
        intro heq; subst heq; rw [hp] at hw'p
        exact hvp_eq (Option.some.inj hw'p).symm
      exact huniq w' ⟨F.isAncestor_parent_of_isProperAncestor ⟨hw'x, hne⟩ hp, hw'p⟩

/-- Lowest common ancestor `lca(u, v)` in `F`, or `none` if `u` and `v` lie in different trees. -/
noncomputable def lca (F : RootedForest V) (u v : V) : Option V :=
  (F.upPath u).find? (fun x => decide (x ∈ F.upPath v))

theorem lca_eq_none_iff (F : RootedForest V) {u v : V} :
    F.lca u v = none ↔ F.rootOf u ≠ F.rootOf v := by
  unfold lca
  rw [List.find?_eq_none]
  constructor
  · intro h hroot
    have hr := h (F.rootOf u) (F.rootOf_mem_upPath u)
    rw [hroot] at hr
    simp [F.rootOf_mem_upPath v] at hr
  · intro hne x hxu
    simp only [decide_eq_true_eq]
    intro hxv
    have h1 := F.rootOf_eq_of_isAncestor hxu
    have h2 := F.rootOf_eq_of_isAncestor hxv
    exact hne (h1.symm.trans h2)

private theorem mem_prefix_of_depth_gt (F : RootedForest V) {x a b : V}
    (ha : F.IsAncestor a x) (hb : F.IsAncestor b x) (hd : F.depth b < F.depth a) :
    ∀ l₁ l₂, F.upPath x = l₁ ++ b :: l₂ → a ∈ l₁ := by
  induction x using F.acyclic.induction with
  | h y ih =>
    intro l₁ l₂ heqL
    cases hp : F.parent y with
    | none =>
      rw [isAncestor_iff, F.upPath_of_parent_none hp, List.mem_singleton] at ha hb
      subst ha; subst hb; omega
    | some p =>
      rw [F.upPath_of_parent_some hp] at heqL
      cases l₁ with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at heqL
        obtain ⟨rfl, _⟩ := heqL
        have := F.depth_le_of_isAncestor ha
        omega
      | cons y' l₁' =>
        simp only [List.cons_append, List.cons.injEq] at heqL
        obtain ⟨rfl, htail⟩ := heqL
        rw [isAncestor_iff, F.upPath_of_parent_some hp, List.mem_cons] at ha
        rcases ha with rfl | hap
        · exact List.mem_cons_self
        · have hbp : F.IsAncestor b p := by
            rw [isAncestor_iff, htail]; simp
          exact List.mem_cons_of_mem y (ih p hp hap hbp l₁' l₂ htail)

theorem lca_eq_some_iff (F : RootedForest V) {u v w : V} :
    F.lca u v = some w ↔
      F.IsAncestor w u ∧ F.IsAncestor w v ∧
        ∀ z, F.IsAncestor z u → F.IsAncestor z v → F.IsAncestor z w := by
  have hmp : ∀ {w₀}, F.lca u v = some w₀ →
      F.IsAncestor w₀ u ∧ F.IsAncestor w₀ v ∧
        ∀ z, F.IsAncestor z u → F.IsAncestor z v → F.IsAncestor z w₀ := by
    intro w₀ h
    unfold lca at h
    have hmem := List.mem_of_find?_eq_some h
    have hpred := List.find?_some h
    simp only [decide_eq_true_eq] at hpred
    refine ⟨hmem, hpred, fun z hzu hzv => ?_⟩
    rcases F.isAncestor_total hzu hmem with hzw | hwz
    · exact hzw
    · by_cases heq : z = w₀
      · subst heq; exact F.isAncestor_refl _
      · exfalso
        have hlt : F.depth w₀ < F.depth z := F.depth_lt_of_isProperAncestor ⟨hwz, Ne.symm heq⟩
        obtain ⟨l₁, l₂, hsplit⟩ := List.append_of_mem hmem
        have hz_l₁ := F.mem_prefix_of_depth_gt hzu hmem hlt l₁ l₂ hsplit
        rw [hsplit, List.find?_append] at h
        cases hf : l₁.find? (fun x => decide (x ∈ F.upPath v)) with
        | none =>
          rw [List.find?_eq_none] at hf
          exact hf z hz_l₁ (decide_eq_true (F.isAncestor_iff.mp hzv))
        | some z' =>
          rw [hf] at h
          simp only [Option.some_or, Option.some.injEq] at h
          subst h
          have hnodup := F.upPath_nodup u
          rw [hsplit, List.nodup_append] at hnodup
          exact hnodup.2.2 z' (List.mem_of_find?_eq_some hf) z' List.mem_cons_self rfl
  refine ⟨hmp, ?_⟩
  rintro ⟨hwu, hwv, hmax⟩
  cases hl : F.lca u v with
  | none =>
    unfold lca at hl
    rw [List.find?_eq_none] at hl
    exact (hl w hwu (decide_eq_true (F.isAncestor_iff.mp hwv))).elim
  | some w' =>
    have hspec := hmp hl
    have h1 : F.IsAncestor w' w := hmax w' hspec.1 hspec.2.1
    have h2 : F.IsAncestor w w' := hspec.2.2 w hwu hwv
    rw [F.isAncestor_antisymm h1 h2]

theorem lca_symm (F : RootedForest V) (u v : V) : F.lca u v = F.lca v u := by
  cases h : F.lca u v with
  | none =>
    rw [F.lca_eq_none_iff] at h
    exact (F.lca_eq_none_iff.mpr h.symm).symm
  | some w =>
    rw [F.lca_eq_some_iff] at h
    exact (F.lca_eq_some_iff.mpr ⟨h.2.1, h.1, fun z hzv hzu => h.2.2 z hzu hzv⟩).symm

theorem lca_of_isAncestor (F : RootedForest V) {v u : V} (h : F.IsAncestor v u) :
    F.lca u v = some v :=
  F.lca_eq_some_iff.mpr ⟨h, F.isAncestor_refl v, fun _ _ hzv => hzv⟩

/-- Underlying undirected simple graph of a `RootedForest`. -/
def toSimpleGraph (F : RootedForest V) : SimpleGraph V where
  Adj u v := F.parent u = some v ∨ F.parent v = some u
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u h => by rcases h with h | h <;> exact F.parent_ne_self h rfl⟩

theorem toSimpleGraph_adj_iff (F : RootedForest V) {u v : V} :
    F.toSimpleGraph.Adj u v ↔ F.parent u = some v ∨ F.parent v = some u := Iff.rfl

/-- Every `RootedForest` induces an acyclic `SimpleGraph` (a mathematical forest). -/
theorem toSimpleGraph_isAcyclic (F : RootedForest V) : F.toSimpleGraph.IsAcyclic := by
  intro v p hp
  have hex : ∃ m ∈ p.support, ∀ x ∈ p.support, F.depth x ≤ F.depth m := by
    have hfin : (p.support.toFinset).Nonempty :=
      ⟨v, List.mem_toFinset.mpr (SimpleGraph.Walk.start_mem_support p)⟩
    obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image p.support.toFinset F.depth hfin
    exact ⟨m, List.mem_toFinset.mp hm, fun x hx => hmax x (List.mem_toFinset.mpr hx)⟩
  obtain ⟨m, hm, hmax⟩ := hex
  let q := p.rotate m hm
  have hq : q.IsCycle := hp.rotate hm
  have hq_len : 3 ≤ q.length := hq.three_le_length
  have hq_max : ∀ x ∈ q.support, F.depth x ≤ F.depth m := fun x hx =>
    hmax x ((SimpleGraph.Walk.mem_support_rotate_iff p m hm).mp hx)
  cases hq_eq : q with
  | nil => simp [hq_eq] at hq_len
  | cons hadj₁ r =>
    rename_i a
    have hr_ne : ¬ r.Nil := by
      intro hnil
      cases r with
      | nil => simp [hq_eq] at hq_len
      | cons _ _ => cases hnil
    let b := r.penultimate
    have hadj₂ : F.toSimpleGraph.Adj b m := r.adj_penultimate hr_ne
    have ha_mem : a ∈ q.support := by rw [hq_eq]; simp
    have hb_mem_r : b ∈ r.support := by
      change r.getVert (r.length - 1) ∈ r.support
      exact SimpleGraph.Walk.getVert_mem_support r (r.length - 1)
    have hb_mem : b ∈ q.support := by
      rw [hq_eq]
      exact List.mem_cons_of_mem m hb_mem_r
    have hpa : F.parent m = some a := by
      rcases F.toSimpleGraph_adj_iff.mp hadj₁ with h | h
      · exact h
      · have hlt := F.depth_lt_of_parent_some h
        have hle := hq_max a ha_mem
        omega
    have hpb : F.parent m = some b := by
      rcases F.toSimpleGraph_adj_iff.mp hadj₂ with h | h
      · have hlt := F.depth_lt_of_parent_some h
        have hle := hq_max b hb_mem
        omega
      · exact h
    have hab : a = b := Option.some.inj (hpa.symm.trans hpb)
    have hne_ab : a ≠ b := by
      intro heq
      cases r with
      | nil => simp [hq_eq] at hq_len
      | cons hadj_mid r' =>
        cases r' with
        | nil => simp [hq_eq] at hq_len
        | cons hadj_last r'' =>
          have hpen_eq : (SimpleGraph.Walk.cons hadj_mid
              (SimpleGraph.Walk.cons hadj_last r'')).penultimate =
              (SimpleGraph.Walk.cons hadj_last r'').penultimate := rfl
          have hb_in : b ∈ (SimpleGraph.Walk.cons hadj_last r'').support := by
            change (SimpleGraph.Walk.cons hadj_mid
              (SimpleGraph.Walk.cons hadj_last r'')).penultimate ∈ _
            rw [hpen_eq]
            exact SimpleGraph.Walk.getVert_mem_support _ _
          rw [hq_eq] at hq
          have hnd' := hq.support_nodup
          have hsup : (SimpleGraph.Walk.cons hadj₁ (SimpleGraph.Walk.cons hadj_mid
              (SimpleGraph.Walk.cons hadj_last r''))).support.tail =
              a :: (SimpleGraph.Walk.cons hadj_last r'').support := rfl
          rw [hsup, List.nodup_cons] at hnd'
          rw [← heq] at hb_in
          exact hnd'.1 hb_in
    exact hne_ab hab

/-- Upward walk in `F.toSimpleGraph` from `u` to an ancestor `w`. -/
noncomputable def walkUp (F : RootedForest V) {w u : V} (h : F.IsAncestor w u) :
    F.toSimpleGraph.Walk u w :=
  F.acyclic.fix (C := fun x => F.IsAncestor w x → F.toSimpleGraph.Walk x w)
    (fun x ih hx =>
      if heq : x = w then
        heq ▸ (SimpleGraph.Walk.nil : F.toSimpleGraph.Walk w w)
      else
        match hp : F.parent x with
        | none =>
          False.elim (by
            rw [isAncestor_iff, F.upPath_of_parent_none hp, List.mem_singleton] at hx
            exact heq hx.symm)
        | some p =>
          SimpleGraph.Walk.cons (F.toSimpleGraph_adj_iff.mpr (Or.inl hp))
            (ih p hp (F.isAncestor_parent_of_isProperAncestor
              (F.isProperAncestor_iff.mpr ⟨hx, Ne.symm heq⟩) hp)))
    u h

theorem walkUp_self (F : RootedForest V) (u : V) :
    F.walkUp (F.isAncestor_refl u) = SimpleGraph.Walk.nil := by
  unfold walkUp
  rw [WellFounded.fix_eq]
  simp

theorem walkUp_of_ne (F : RootedForest V) {w u p : V} (h : F.IsAncestor w u) (hne : u ≠ w)
    (hp : F.parent u = some p) :
    F.walkUp h =
      SimpleGraph.Walk.cons (F.toSimpleGraph_adj_iff.mpr (Or.inl hp))
        (F.walkUp (F.isAncestor_parent_of_isProperAncestor
          (F.isProperAncestor_iff.mpr ⟨h, Ne.symm hne⟩) hp)) := by
  unfold walkUp
  rw [WellFounded.fix_eq]
  simp only [hne, ↓reduceDIte]
  split
  · rename_i hn; rw [hp] at hn; cases hn
  · rename_i p' hp'
    have heq : p' = p := Option.some.inj (hp'.symm.trans hp)
    subst heq; rfl

theorem walkUp_length (F : RootedForest V) {w u : V} (h : F.IsAncestor w u) :
    (F.walkUp h).length = F.depth u - F.depth w := by
  induction u using F.acyclic.induction with
  | h x ih =>
    by_cases hxw : x = w
    · subst hxw; simp [F.walkUp_self]
    · obtain ⟨p, hp, hwp⟩ := F.parent_some_of_isProperAncestor ⟨h, Ne.symm hxw⟩
      rw [F.walkUp_of_ne h hxw hp, SimpleGraph.Walk.length_cons, ih p hp hwp,
        F.depth_eq_succ_of_parent_some hp]
      have hle := F.depth_le_of_isAncestor hwp
      omega

theorem mem_support_walkUp_iff (F : RootedForest V) {w u x : V} (h : F.IsAncestor w u) :
    x ∈ (F.walkUp h).support ↔ F.IsAncestor x u ∧ F.IsAncestor w x := by
  induction u using F.acyclic.induction with
  | h y ih =>
    by_cases hyw : y = w
    · subst hyw
      rw [F.walkUp_self]
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton]
      constructor
      · rintro rfl; exact ⟨F.isAncestor_refl _, F.isAncestor_refl _⟩
      · rintro ⟨h1, h2⟩; exact F.isAncestor_antisymm h1 h2
    · obtain ⟨p, hp, hwp⟩ := F.parent_some_of_isProperAncestor ⟨h, Ne.symm hyw⟩
      rw [F.walkUp_of_ne h hyw hp, SimpleGraph.Walk.support_cons, List.mem_cons, ih p hp hwp]
      constructor
      · rintro (rfl | ⟨hxp, hwx⟩)
        · exact ⟨F.isAncestor_refl _, h⟩
        · exact ⟨F.isAncestor_trans hxp (F.isAncestor_of_parent_some hp), hwx⟩
      · rintro ⟨hxy, hwx⟩
        by_cases hxe : x = y
        · exact Or.inl hxe
        · exact Or.inr ⟨F.isAncestor_parent_of_isProperAncestor ⟨hxy, hxe⟩ hp, hwx⟩

theorem walkUp_isPath (F : RootedForest V) {w u : V} (h : F.IsAncestor w u) :
    (F.walkUp h).IsPath := by
  induction u using F.acyclic.induction with
  | h y ih =>
    by_cases hyw : y = w
    · subst hyw; rw [F.walkUp_self]; exact SimpleGraph.Walk.IsPath.nil
    · obtain ⟨p, hp, hwp⟩ := F.parent_some_of_isProperAncestor ⟨h, Ne.symm hyw⟩
      rw [F.walkUp_of_ne h hyw hp]
      refine SimpleGraph.Walk.IsPath.cons (ih p hp hwp) ?_
      rw [F.mem_support_walkUp_iff]
      rintro ⟨hyp, _⟩
      have hlt := F.depth_lt_of_parent_some hp
      have hle := F.depth_le_of_isAncestor hyp
      omega

/-- The unique simple path between `u` and `v` in `F.toSimpleGraph` when they share a root. -/
noncomputable def pathBetween (F : RootedForest V) {u v : V} (h : F.rootOf u = F.rootOf v) :
    F.toSimpleGraph.Walk u v :=
  match hl : F.lca u v with
  | none => False.elim ((F.lca_eq_none_iff.mp hl) h)
  | some _ =>
    let hw := F.lca_eq_some_iff.mp hl
    (F.walkUp hw.1).append (F.walkUp hw.2.1).reverse

theorem pathBetween_eq_append_lca (F : RootedForest V) {u v w : V}
    (hl : F.lca u v = some w) (hr : F.rootOf u = F.rootOf v) :
    F.pathBetween hr =
      (F.walkUp (F.lca_eq_some_iff.mp hl).1).append
        (F.walkUp (F.lca_eq_some_iff.mp hl).2.1).reverse := by
  unfold pathBetween
  split
  · exact False.elim ((F.lca_eq_none_iff.mp ‹_›) hr)
  · rename_i w' hl'
    have hww : w' = w := Option.some.inj (hl'.symm.trans hl)
    subst hww; rfl

theorem pathBetween_isPath (F : RootedForest V) {u v : V} (h : F.rootOf u = F.rootOf v) :
    (F.pathBetween h).IsPath := by
  cases hl : F.lca u v with
  | none => exact False.elim ((F.lca_eq_none_iff.mp hl) h)
  | some w =>
    rw [F.pathBetween_eq_append_lca hl h]
    have hw := F.lca_eq_some_iff.mp hl
    have hp₁ := F.walkUp_isPath hw.1
    have hp₂ := (F.walkUp_isPath hw.2.1).reverse
    rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append, List.nodup_append]
    refine ⟨hp₁.support_nodup, hp₂.support_nodup.tail, fun x hx₁ y hy₂ hxy => ?_⟩
    subst hxy
    have hx₁' := (F.mem_support_walkUp_iff hw.1).mp hx₁
    have hy_sup : x ∈ (F.walkUp hw.2.1).reverse.support := List.mem_of_mem_tail hy₂
    rw [SimpleGraph.Walk.support_reverse, List.mem_reverse, F.mem_support_walkUp_iff] at hy_sup
    have hxw : F.IsAncestor x w := hw.2.2 x hx₁'.1 hy_sup.1
    have hxeq : x = w := F.isAncestor_antisymm hxw hx₁'.2
    subst hxeq
    have hhead : (F.walkUp hw.2.1).reverse.support =
        x :: (F.walkUp hw.2.1).reverse.support.tail := by
      cases hsup : (F.walkUp hw.2.1).reverse.support with
      | nil => exact (SimpleGraph.Walk.support_ne_nil _ hsup).elim
      | cons a tl =>
        have ha : a = x := by
          have hhd := SimpleGraph.Walk.head_support (F.walkUp hw.2.1).reverse
          rw [← hhd]
          simp only [hsup, List.head_cons]
        subst ha; rfl
    have hnd := hp₂.support_nodup
    rw [hhead, List.nodup_cons] at hnd
    exact hnd.1 hy₂

theorem pathBetween_eq_of_isPath (F : RootedForest V) {u v : V} (h : F.rootOf u = F.rootOf v)
    {p : F.toSimpleGraph.Walk u v} (hp : p.IsPath) : p = F.pathBetween h := by
  have hsub := F.toSimpleGraph_isAcyclic.subsingleton_path u v
  exact congrArg Subtype.val
    (hsub.elim ⟨p, hp⟩ ⟨F.pathBetween h, F.pathBetween_isPath h⟩)

theorem reachable_iff_rootOf_eq (F : RootedForest V) {u v : V} :
    F.toSimpleGraph.Reachable u v ↔ F.rootOf u = F.rootOf v := by
  constructor
  · rintro ⟨p⟩
    induction p with
    | nil => rfl
    | cons hadj _ ih =>
      rcases F.toSimpleGraph_adj_iff.mp hadj with h | h
      · rw [F.rootOf_of_parent_some h]; exact ih
      · rw [← F.rootOf_of_parent_some h]; exact ih
  · intro h
    exact ⟨F.pathBetween h⟩

theorem pathBetween_reverse (F : RootedForest V) {u v : V} (h : F.rootOf u = F.rootOf v) :
    (F.pathBetween h).reverse = F.pathBetween h.symm :=
  F.pathBetween_eq_of_isPath h.symm (F.pathBetween_isPath h).reverse

theorem pathBetween_eq_walkUp (F : RootedForest V) {v u : V} (h : F.IsAncestor v u) :
    F.pathBetween (F.rootOf_eq_of_isAncestor h).symm = F.walkUp h :=
  (F.pathBetween_eq_of_isPath _ (F.walkUp_isPath h)).symm

theorem pathBetween_self (F : RootedForest V) (u : V) :
    F.pathBetween (rfl : F.rootOf u = F.rootOf u) = SimpleGraph.Walk.nil :=
  (F.pathBetween_eq_of_isPath rfl SimpleGraph.Walk.IsPath.nil).symm

theorem lca_mem_pathBetween_support (F : RootedForest V) {u v w : V} (hl : F.lca u v = some w)
    (hr : F.rootOf u = F.rootOf v) : w ∈ (F.pathBetween hr).support := by
  rw [F.pathBetween_eq_append_lca hl hr, SimpleGraph.Walk.support_append]
  exact List.mem_append_left _ (SimpleGraph.Walk.end_mem_support _)

theorem pathBetween_append_of_mem_support (F : RootedForest V) {u v w : V}
    (hr : F.rootOf u = F.rootOf v) (hw : w ∈ (F.pathBetween hr).support) :
    (F.pathBetween (F.reachable_iff_rootOf_eq.mp ⟨(F.pathBetween hr).takeUntil w hw⟩)).append
      (F.pathBetween (F.reachable_iff_rootOf_eq.mp ⟨(F.pathBetween hr).dropUntil w hw⟩)) =
      F.pathBetween hr := by
  have hp := F.pathBetween_isPath hr
  have h1 := F.pathBetween_eq_of_isPath
    (F.reachable_iff_rootOf_eq.mp ⟨(F.pathBetween hr).takeUntil w hw⟩)
    (hp.takeUntil hw)
  have h2 := F.pathBetween_eq_of_isPath
    (F.reachable_iff_rootOf_eq.mp ⟨(F.pathBetween hr).dropUntil w hw⟩)
    (hp.dropUntil hw)
  rw [← h1, ← h2]
  exact SimpleGraph.Walk.take_spec (F.pathBetween hr) hw

/-! #### Dynamic Updates on Rooted Forests -/

/-- Insert a new singleton vertex `u` into `F`. -/
def addSingleton (F : RootedForest V) (u : V) : RootedForest V where
  verts := insert u F.verts
  parent := F.parent
  parent_of_notMem v hv := F.parent_of_notMem v (fun h => hv (Finset.mem_insert_of_mem h))
  parent_mem h := Finset.mem_insert_of_mem (F.parent_mem h)
  acyclic := F.acyclic

/-- Delete an isolated singleton vertex `u` from `F`. -/
def delSingleton (F : RootedForest V) (u : V) (hleaf : ∀ x, F.parent x ≠ some u) :
    RootedForest V where
  verts := F.verts.erase u
  parent v := if v = u then none else F.parent v
  parent_of_notMem v hv := by
    by_cases hvu : v = u
    · simp [hvu]
    · simp only [hvu, ↓reduceIte]
      exact F.parent_of_notMem v (fun h => hv (Finset.mem_erase.mpr ⟨hvu, h⟩))
  parent_mem {v p} h := by
    by_cases hvu : v = u
    · simp [hvu] at h
    · simp only [hvu, ↓reduceIte] at h
      refine Finset.mem_erase.mpr ⟨?_, F.parent_mem h⟩
      intro hpu; subst hpu; exact hleaf v h
  acyclic := F.acyclic.mono fun p v h => by
    by_cases hvu : v = u
    · simp [hvu] at h
    · simpa [hvu] using h

/-- Cut the edge `(u, p(u))` in `F`, making `u` the root of its own tree. -/
def cut (F : RootedForest V) (u : V) : RootedForest V where
  verts := F.verts
  parent v := if v = u then none else F.parent v
  parent_of_notMem v hv := by
    by_cases hvu : v = u <;> simp [hvu, F.parent_of_notMem v hv]
  parent_mem {v p} h := by
    by_cases hvu : v = u
    · simp [hvu] at h
    · simp only [hvu, ↓reduceIte] at h
      exact F.parent_mem h
  acyclic := F.acyclic.mono fun p v h => by
    by_cases hvu : v = u
    · simp [hvu] at h
    · simpa [hvu] using h

/-- Link a root `u` of some tree in `F` to a vertex `v` in a different tree (`rootOf u ≠ rootOf v`),
making `v` the parent of `u`. -/
def link (F : RootedForest V) (u v : V) (hu : u ∈ F.verts) (hv : v ∈ F.verts)
    (hroot : F.parent u = none) (hdiff : F.rootOf u ≠ F.rootOf v) : RootedForest V where
  verts := F.verts
  parent x := if x = u then some v else F.parent x
  parent_of_notMem x hx := by
    by_cases hxu : x = u
    · subst hxu; exact (hx hu).elim
    · simp [hxu, F.parent_of_notMem x hx]
  parent_mem {x p} h := by
    by_cases hxu : x = u
    · simp only [hxu, ↓reduceIte, Option.some.injEq] at h
      subst h; exact hv
    · simp only [hxu, ↓reduceIte] at h
      exact F.parent_mem h
  acyclic := by
    classical
    let rank : V → ℕ := fun x =>
      if F.rootOf x = u then F.depth x + (F.depth v + 1) else F.depth x
    refine InvImage.wf rank Nat.lt_wfRel.wf |>.mono ?_
    intro p x hpx
    change rank p < rank x
    by_cases hxu : x = u
    · subst hxu
      simp only [↓reduceIte, Option.some.injEq] at hpx
      subst hpx
      have hru : F.rootOf x = x := F.rootOf_of_parent_none hroot
      have hrv : F.rootOf v ≠ x := by rw [← hru]; exact hdiff.symm
      dsimp only [rank]
      simp only [hru, ↓reduceIte, hrv, F.depth_eq_zero_of_parent_none hroot]
      omega
    · simp only [hxu, ↓reduceIte] at hpx
      have hr : F.rootOf x = F.rootOf p := F.rootOf_of_parent_some hpx
      have hd : F.depth p < F.depth x := F.depth_lt_of_parent_some hpx
      dsimp only [rank]
      rw [hr]
      by_cases hru : F.rootOf p = u
      · simp only [hru, ↓reduceIte]; omega
      · simp only [hru, ↓reduceIte]; exact hd

@[simp]
theorem verts_addSingleton (F : RootedForest V) (u : V) :
    (F.addSingleton u).verts = insert u F.verts := by
  unfold addSingleton; rfl

@[simp]
theorem parent_addSingleton (F : RootedForest V) (u x : V) :
    (F.addSingleton u).parent x = F.parent x := by
  unfold addSingleton; rfl

@[simp]
theorem verts_delSingleton (F : RootedForest V) (u : V) (hleaf : ∀ x, F.parent x ≠ some u) :
    (F.delSingleton u hleaf).verts = F.verts.erase u := by
  unfold delSingleton; rfl

@[simp]
theorem parent_delSingleton (F : RootedForest V) (u : V) (hleaf : ∀ x, F.parent x ≠ some u)
    (x : V) :
    (F.delSingleton u hleaf).parent x = if x = u then none else F.parent x := by
  unfold delSingleton; rfl

@[simp]
theorem verts_cut (F : RootedForest V) (u : V) :
    (F.cut u).verts = F.verts := by
  unfold cut; rfl

@[simp]
theorem parent_cut (F : RootedForest V) (u x : V) :
    (F.cut u).parent x = if x = u then none else F.parent x := by
  unfold cut; rfl

@[simp]
theorem verts_link (F : RootedForest V) (u v : V) (hu : u ∈ F.verts) (hv : v ∈ F.verts)
    (hroot : F.parent u = none) (hdiff : F.rootOf u ≠ F.rootOf v) :
    (F.link u v hu hv hroot hdiff).verts = F.verts := by
  unfold link; rfl

@[simp]
theorem parent_link (F : RootedForest V) (u v : V) (hu : u ∈ F.verts) (hv : v ∈ F.verts)
    (hroot : F.parent u = none) (hdiff : F.rootOf u ≠ F.rootOf v) (x : V) :
    (F.link u v hu hv hroot hdiff).parent x = if x = u then some v else F.parent x := by
  unfold link; rfl

end RootedForest

end Papers.arxiv_2409_18750
