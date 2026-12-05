module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Chajda, Helmut Länger, Antonio Ledda,
   Jan Paseka, Gandolfo Vergottini, "Tense logics based on posets", arXiv:2406.20034,
   https://arxiv.org/abs/2406.20034. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Basic
public import Papers.arxiv_2406_20034.MacNeilleAndFrames

import Mathlib.Tactic.FinCases

/-!
# Nine-Element Bounded Poset Example and Section 5 Counterexample

This module formalizes under standard Lean axioms:

- The 9-element bounded poset `NinePoset` depicted in Figure 1 of Example `\label{ex1}`,
  showing that it is finite, MLUB-complete, and not a lattice (`ninePoset_not_lattice`).
- The 3-element chain time frame `threeChainFrame` on `Fin 3` ($1 \le 2 \le 3$), the three
  propositions `propP`, `propQ`, `propR`, and every cell of the Example `\label{ex1}` evaluation
  table for $G$, $H$, $P$, $P * P$, and $F$, witnessing $(P * P)(\{r\}) \ne P(\{r\})$.
- Joint intended-domain non-vacuity (`ninePoset_threeChain_isDynamicPoset`) showing that the
  induced tense operators on `NinePoset` and `threeChainFrame` form a dynamic poset.
- A concrete counterexample (`counterexample_othercons`) on `NinePoset` and `Unit` to the
  literal statement of Theorem `\label{othercons}`.
-/

@[expose] public section

open Set

namespace Papers.arxiv_2406_20034

/-! ### Nine-Element Bounded Poset (Figure 1) -/

/-- The nine-element carrier $\{0, a, b, c, d, e, f, g, 1\}$ of Example `\label{ex1}`. -/
inductive NinePoset
  | zero
  | a
  | b
  | c
  | d
  | e
  | f
  | g
  | one
  deriving DecidableEq, Repr

instance : Fintype NinePoset where
  elems := {.zero, .a, .b, .c, .d, .e, .f, .g, .one}
  complete x := by cases x <;> decide

/-- Explicit bijection `NinePoset ≃ Fin 9`. -/
def ninePosetEquivFin9 : NinePoset ≃ Fin 9 where
  toFun
    | .zero => 0
    | .a => 1
    | .b => 2
    | .c => 3
    | .d => 4
    | .e => 5
    | .f => 6
    | .g => 7
    | .one => 8
  invFun
    | 0 => .zero
    | 1 => .a
    | 2 => .b
    | 3 => .c
    | 4 => .d
    | 5 => .e
    | 6 => .f
    | 7 => .g
    | 8 => .one
  left_inv x := by cases x <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance : Finite NinePoset :=
  Finite.intro ninePosetEquivFin9

/-- Boolean order relation of the Hasse diagram in Figure 1. -/
def ninePosetLE : NinePoset → NinePoset → Bool
  | .zero, _ => true
  | _, .one => true
  | .a, .a | .a, .e | .a, .f => true
  | .b, .b | .b, .d | .b, .e | .b, .f | .b, .g => true
  | .c, .c | .c, .f | .c, .g => true
  | .d, .d | .d, .f => true
  | .e, .e => true
  | .f, .f => true
  | .g, .g => true
  | _, _ => false

instance : LE NinePoset where
  le x y := ninePosetLE x y = true

instance : DecidableLE NinePoset :=
  fun x y ↦ inferInstanceAs (Decidable (ninePosetLE x y = true))

instance : PartialOrder NinePoset where
  le_refl := by decide
  le_trans := by decide
  le_antisymm := by decide

instance : BoundedOrder NinePoset where
  bot := .zero
  bot_le := by decide
  top := .one
  le_top := by decide

/-- `NinePoset` is MLUB-complete because it is finite. -/
theorem ninePoset_isMLUBComplete : IsMLUBComplete NinePoset :=
  IsMLUBComplete.of_finite

/-- `NinePoset` is not a lattice: `{a, b}` has no least upper bound, since `e` and `f` are both
upper bounds of `{a, b}` with `¬ (e ≤ f)` and `¬ (f ≤ e)`. -/
theorem ninePoset_not_lattice :
    ¬ ∃ u : NinePoset, IsLUB ({NinePoset.a, NinePoset.b} : Set NinePoset) u := by
  rintro ⟨u, hu⟩
  have he : NinePoset.e ∈ upperBounds ({NinePoset.a, NinePoset.b} : Set NinePoset) := by
    rintro x (rfl | rfl) <;> decide
  have hf : NinePoset.f ∈ upperBounds ({NinePoset.a, NinePoset.b} : Set NinePoset) := by
    rintro x (rfl | rfl) <;> decide
  have ha : NinePoset.a ≤ u := hu.1 (Or.inl rfl)
  have hb : NinePoset.b ≤ u := hu.1 (Or.inr rfl)
  have hue : u ≤ .e := hu.2 he
  have huf : u ≤ .f := hu.2 hf
  clear hu
  revert u ha hb hue huf
  decide

/-! ### Three-Element Chain Time Frame and Propositions -/

/-- The three-element chain time frame $\mathbf{T} = (\{0, 1, 2\}, \le)$ representing
$1 \le 2 \le 3$ in Example `\label{ex1}`. -/
def threeChainFrame : TimeFrame (Fin 3) where
  rel s t := s ≤ t

/-- `threeChainFrame` is reflexive. -/
theorem threeChainFrame_isReflexive : threeChainFrame.IsReflexive :=
  fun _ ↦ le_rfl

/-- `threeChainFrame` is serial. -/
theorem threeChainFrame_isSerial : threeChainFrame.IsSerial :=
  threeChainFrame_isReflexive.isSerial

/-- Proposition $p = (e, g, e)$ of Example `\label{ex1}`. -/
def propP : Fin 3 → NinePoset
  | 0 => .e
  | 1 => .g
  | 2 => .e

/-- Proposition $q = (f, f, g)$ of Example `\label{ex1}`. -/
def propQ : Fin 3 → NinePoset
  | 0 => .f
  | 1 => .f
  | 2 => .g

/-- Proposition $r = (a, b, b)$ of Example `\label{ex1}`. -/
def propR : Fin 3 → NinePoset
  | 0 => .a
  | 1 => .b
  | 2 => .b

/-! ### Evaluation Table of Example `\label{ex1}` -/

section ExampleTable

private lemma mem_tenseP_singleton_iff (p : Fin 3 → NinePoset) (s : Fin 3) (y : NinePoset) :
    y ∈ (tenseP ninePoset_isMLUBComplete threeChainFrame (NonemptySet.singleton p) s :
      Set NinePoset) ↔
      (∀ t : Fin 3, t ≤ s → p t ≤ y) ∧
        ∀ z : NinePoset, (∀ t : Fin 3, t ≤ s → p t ≤ z) → z ≤ y → y ≤ z := by
  simp only [coe_tenseP, mem_ofPred_eq, Minimal, mem_upperBounds, mem_pastValues_iff,
    NonemptySet.mem_singleton_iff, exists_eq_left, threeChainFrame]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨fun t hts ↦ h1 (p t) ⟨t, hts, rfl⟩,
      fun z hz hzy ↦ h2 (by rintro _ ⟨t, hts, rfl⟩; exact hz t hts) hzy⟩,
    fun ⟨h1, h2⟩ ↦ ⟨by rintro _ ⟨t, hts, rfl⟩; exact h1 t hts,
      fun z hz hzy ↦ h2 z (fun t hts ↦ hz (p t) ⟨t, hts, rfl⟩) hzy⟩⟩

private lemma mem_tenseF_singleton_iff (p : Fin 3 → NinePoset) (s : Fin 3) (y : NinePoset) :
    y ∈ (tenseF ninePoset_isMLUBComplete threeChainFrame (NonemptySet.singleton p) s :
      Set NinePoset) ↔
      (∀ t : Fin 3, s ≤ t → p t ≤ y) ∧
        ∀ z : NinePoset, (∀ t : Fin 3, s ≤ t → p t ≤ z) → z ≤ y → y ≤ z := by
  simp only [coe_tenseF, mem_ofPred_eq, Minimal, mem_upperBounds, mem_futureValues_iff,
    NonemptySet.mem_singleton_iff, exists_eq_left, threeChainFrame]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨fun t hst ↦ h1 (p t) ⟨t, hst, rfl⟩,
      fun z hz hzy ↦ h2 (by rintro _ ⟨t, hst, rfl⟩; exact hz t hst) hzy⟩,
    fun ⟨h1, h2⟩ ↦ ⟨by rintro _ ⟨t, hst, rfl⟩; exact h1 t hst,
      fun z hz hzy ↦ h2 z (fun t hst ↦ hz (p t) ⟨t, hst, rfl⟩) hzy⟩⟩

private lemma mem_tenseH_singleton_iff (p : Fin 3 → NinePoset) (s : Fin 3) (y : NinePoset) :
    y ∈ (tenseH ninePoset_isMLUBComplete threeChainFrame (NonemptySet.singleton p) s :
      Set NinePoset) ↔
      (∀ t : Fin 3, t ≤ s → y ≤ p t) ∧
        ∀ z : NinePoset, (∀ t : Fin 3, t ≤ s → z ≤ p t) → y ≤ z → z ≤ y := by
  simp only [coe_tenseH, mem_ofPred_eq, Maximal, mem_lowerBounds, mem_pastValues_iff,
    NonemptySet.mem_singleton_iff, exists_eq_left, threeChainFrame]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨fun t hts ↦ h1 (p t) ⟨t, hts, rfl⟩,
      fun z hz hyz ↦ h2 (by rintro _ ⟨t, hts, rfl⟩; exact hz t hts) hyz⟩,
    fun ⟨h1, h2⟩ ↦ ⟨by rintro _ ⟨t, hts, rfl⟩; exact h1 t hts,
      fun z hz hyz ↦ h2 z (fun t hts ↦ hz (p t) ⟨t, hts, rfl⟩) hyz⟩⟩

private lemma mem_tenseG_singleton_iff (p : Fin 3 → NinePoset) (s : Fin 3) (y : NinePoset) :
    y ∈ (tenseG ninePoset_isMLUBComplete threeChainFrame (NonemptySet.singleton p) s :
      Set NinePoset) ↔
      (∀ t : Fin 3, s ≤ t → y ≤ p t) ∧
        ∀ z : NinePoset, (∀ t : Fin 3, s ≤ t → z ≤ p t) → y ≤ z → z ≤ y := by
  simp only [coe_tenseG, mem_ofPred_eq, Maximal, mem_lowerBounds, mem_futureValues_iff,
    NonemptySet.mem_singleton_iff, exists_eq_left, threeChainFrame]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨fun t hst ↦ h1 (p t) ⟨t, hst, rfl⟩,
      fun z hz hyz ↦ h2 (by rintro _ ⟨t, hst, rfl⟩; exact hz t hst) hyz⟩,
    fun ⟨h1, h2⟩ ↦ ⟨by rintro _ ⟨t, hst, rfl⟩; exact h1 t hst,
      fun z hz hyz ↦ h2 z (fun t hst ↦ hz (p t) ⟨t, hst, rfl⟩) hyz⟩⟩

/-- Table entry $G(\{p\})(0) = \{b\}$ in Example `\label{ex1}`. -/
theorem tenseG_propP_zero :
    (tenseG ninePoset_isMLUBComplete threeChainFrame (NonemptySet.singleton propP) 0 :
      Set NinePoset) = {.b} := by
  ext y
  simp only [mem_tenseG_singleton_iff, Set.mem_singleton_iff]
  revert y
  decide

/-- Table entry $G(\{p\})(1) = \{b\}$ in Example `\label{ex1}`. -/
theorem tenseG_propP_one :
    (tenseG ninePoset_isMLUBComplete threeChainFrame (NonemptySet.singleton propP) 1 :
      Set NinePoset) = {.b} := by
  ext y
  simp only [mem_tenseG_singleton_iff, Set.mem_singleton_iff]
  revert y
  decide

/-- Table entry $G(\{p\})(2) = \{e\}$ in Example `\label{ex1}`. -/
theorem tenseG_propP_two :
    (tenseG ninePoset_isMLUBComplete threeChainFrame (NonemptySet.singleton propP) 2 :
      Set NinePoset) = {.e} := by
  ext y
  simp only [mem_tenseG_singleton_iff, Set.mem_singleton_iff]
  revert y
  decide

/-- Table entry $G(\{q\})(0) = \{b, c\}$ in Example `\label{ex1}`. -/
theorem tenseG_propQ_zero :
    (tenseG ninePoset_isMLUBComplete threeChainFrame (NonemptySet.singleton propQ) 0 :
      Set NinePoset) = {.b, .c} := by
  ext y
  simp only [mem_tenseG_singleton_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  revert y
  decide

/-- Table entry $G(\{q\})(1) = \{b, c\}$ in Example `\label{ex1}`. -/
theorem tenseG_propQ_one :
    (tenseG ninePoset_isMLUBComplete threeChainFrame (NonemptySet.singleton propQ) 1 :
      Set NinePoset) = {.b, .c} := by
  ext y
  simp only [mem_tenseG_singleton_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  revert y
  decide

/-- Table entry $G(\{q\})(2) = \{g\}$ in Example `\label{ex1}`. -/
theorem tenseG_propQ_two :
    (tenseG ninePoset_isMLUBComplete threeChainFrame (NonemptySet.singleton propQ) 2 :
      Set NinePoset) = {.g} := by
  ext y
  simp only [mem_tenseG_singleton_iff, Set.mem_singleton_iff]
  revert y
  decide

/-- Table entry $H(\{p\})(0) = \{e\}$ in Example `\label{ex1}`. -/
theorem tenseH_propP_zero :
    (tenseH ninePoset_isMLUBComplete threeChainFrame (NonemptySet.singleton propP) 0 :
      Set NinePoset) = {.e} := by
  ext y
  simp only [mem_tenseH_singleton_iff, Set.mem_singleton_iff]
  revert y
  decide

/-- Table entry $H(\{p\})(1) = \{b\}$ in Example `\label{ex1}`. -/
theorem tenseH_propP_one :
    (tenseH ninePoset_isMLUBComplete threeChainFrame (NonemptySet.singleton propP) 1 :
      Set NinePoset) = {.b} := by
  ext y
  simp only [mem_tenseH_singleton_iff, Set.mem_singleton_iff]
  revert y
  decide

/-- Table entry $H(\{p\})(2) = \{b\}$ in Example `\label{ex1}`. -/
theorem tenseH_propP_two :
    (tenseH ninePoset_isMLUBComplete threeChainFrame (NonemptySet.singleton propP) 2 :
      Set NinePoset) = {.b} := by
  ext y
  simp only [mem_tenseH_singleton_iff, Set.mem_singleton_iff]
  revert y
  decide

/-- Table entry $H(\{q\})(0) = \{f\}$ in Example `\label{ex1}`. -/
theorem tenseH_propQ_zero :
    (tenseH ninePoset_isMLUBComplete threeChainFrame (NonemptySet.singleton propQ) 0 :
      Set NinePoset) = {.f} := by
  ext y
  simp only [mem_tenseH_singleton_iff, Set.mem_singleton_iff]
  revert y
  decide

/-- Table entry $H(\{q\})(1) = \{f\}$ in Example `\label{ex1}`. -/
theorem tenseH_propQ_one :
    (tenseH ninePoset_isMLUBComplete threeChainFrame (NonemptySet.singleton propQ) 1 :
      Set NinePoset) = {.f} := by
  ext y
  simp only [mem_tenseH_singleton_iff, Set.mem_singleton_iff]
  revert y
  decide

/-- Table entry $H(\{q\})(2) = \{b, c\}$ in Example `\label{ex1}`. -/
theorem tenseH_propQ_two :
    (tenseH ninePoset_isMLUBComplete threeChainFrame (NonemptySet.singleton propQ) 2 :
      Set NinePoset) = {.b, .c} := by
  ext y
  simp only [mem_tenseH_singleton_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  revert y
  decide

/-- Table entry $P(\{p\})(0) = \{e\}$ in Example `\label{ex1}`. -/
theorem tenseP_propP_zero :
    (tenseP ninePoset_isMLUBComplete threeChainFrame (NonemptySet.singleton propP) 0 :
      Set NinePoset) = {.e} := by
  ext y
  simp only [mem_tenseP_singleton_iff, Set.mem_singleton_iff]
  revert y
  decide

/-- Table entry $P(\{p\})(1) = \{1\}$ in Example `\label{ex1}`. -/
theorem tenseP_propP_one :
    (tenseP ninePoset_isMLUBComplete threeChainFrame (NonemptySet.singleton propP) 1 :
      Set NinePoset) = {.one} := by
  ext y
  simp only [mem_tenseP_singleton_iff, Set.mem_singleton_iff]
  revert y
  decide

/-- Table entry $P(\{p\})(2) = \{1\}$ in Example `\label{ex1}`. -/
theorem tenseP_propP_two :
    (tenseP ninePoset_isMLUBComplete threeChainFrame (NonemptySet.singleton propP) 2 :
      Set NinePoset) = {.one} := by
  ext y
  simp only [mem_tenseP_singleton_iff, Set.mem_singleton_iff]
  revert y
  decide

/-- Table entry $P(\{q\})(0) = \{f\}$ in Example `\label{ex1}`. -/
theorem tenseP_propQ_zero :
    (tenseP ninePoset_isMLUBComplete threeChainFrame (NonemptySet.singleton propQ) 0 :
      Set NinePoset) = {.f} := by
  ext y
  simp only [mem_tenseP_singleton_iff, Set.mem_singleton_iff]
  revert y
  decide

/-- Table entry $P(\{q\})(1) = \{f\}$ in Example `\label{ex1}`. -/
theorem tenseP_propQ_one :
    (tenseP ninePoset_isMLUBComplete threeChainFrame (NonemptySet.singleton propQ) 1 :
      Set NinePoset) = {.f} := by
  ext y
  simp only [mem_tenseP_singleton_iff, Set.mem_singleton_iff]
  revert y
  decide

/-- Table entry $P(\{q\})(2) = \{1\}$ in Example `\label{ex1}`. -/
theorem tenseP_propQ_two :
    (tenseP ninePoset_isMLUBComplete threeChainFrame (NonemptySet.singleton propQ) 2 :
      Set NinePoset) = {.one} := by
  ext y
  simp only [mem_tenseP_singleton_iff, Set.mem_singleton_iff]
  revert y
  decide

/-- Table entry $P(\{r\})(0) = \{a\}$ in Example `\label{ex1}`. -/
theorem tenseP_propR_zero :
    (tenseP ninePoset_isMLUBComplete threeChainFrame (NonemptySet.singleton propR) 0 :
      Set NinePoset) = {.a} := by
  ext y
  simp only [mem_tenseP_singleton_iff, Set.mem_singleton_iff]
  revert y
  decide

/-- Table entry $P(\{r\})(1) = \{e, f\}$ in Example `\label{ex1}`. -/
theorem tenseP_propR_one :
    (tenseP ninePoset_isMLUBComplete threeChainFrame (NonemptySet.singleton propR) 1 :
      Set NinePoset) = {.e, .f} := by
  ext y
  simp only [mem_tenseP_singleton_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  revert y
  decide

/-- Table entry $P(\{r\})(2) = \{e, f\}$ in Example `\label{ex1}`. -/
theorem tenseP_propR_two :
    (tenseP ninePoset_isMLUBComplete threeChainFrame (NonemptySet.singleton propR) 2 :
      Set NinePoset) = {.e, .f} := by
  ext y
  simp only [mem_tenseP_singleton_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  revert y
  decide

private lemma mem_iUnion_tenseP_propR_iff (s : Fin 3) (x : NinePoset) :
    x ∈ (⋃ t ∈ {t : Fin 3 | threeChainFrame.rel t s},
      (tenseP ninePoset_isMLUBComplete threeChainFrame (NonemptySet.singleton propR) t :
        Set NinePoset)) ↔
      (s = 0 ∧ x = .a) ∨ (s ≠ 0 ∧ (x = .a ∨ x = .e ∨ x = .f)) := by
  simp only [Set.mem_iUnion, mem_ofPred_eq, exists_prop, Fin.exists_fin_succ,
    IsEmpty.exists_iff, or_false]
  change (0 ≤ s ∧ x ∈ (tenseP ninePoset_isMLUBComplete threeChainFrame
      (NonemptySet.singleton propR) 0 : Set NinePoset)) ∨
    (1 ≤ s ∧ x ∈ (tenseP ninePoset_isMLUBComplete threeChainFrame
      (NonemptySet.singleton propR) 1 : Set NinePoset)) ∨
    (2 ≤ s ∧ x ∈ (tenseP ninePoset_isMLUBComplete threeChainFrame
      (NonemptySet.singleton propR) 2 : Set NinePoset)) ↔ _
  rw [tenseP_propR_zero, tenseP_propR_one, tenseP_propR_two]
  simp only [Set.mem_singleton_iff, Set.mem_insert_iff]
  fin_cases s <;> fin_cases x <;> decide

/-- Table entry $(P * P)(\{r\})(0) = \{a\}$ in Example `\label{ex1}`. -/
theorem tenseP_comp_tenseP_propR_zero :
    (tenseComp (tenseP ninePoset_isMLUBComplete threeChainFrame)
      (tenseP ninePoset_isMLUBComplete threeChainFrame)
      (NonemptySet.singleton propR) 0 : Set NinePoset) = {.a} := by
  have hu : (⋃ t ∈ {t : Fin 3 | threeChainFrame.rel t 0},
      (tenseP ninePoset_isMLUBComplete threeChainFrame (NonemptySet.singleton propR) t :
        Set NinePoset)) = {.a} := by
    ext x
    simp only [mem_iUnion_tenseP_propR_iff, Fin.isValue, true_and, ne_eq, not_true_eq_false,
      false_and, or_false, Set.mem_singleton_iff]
  ext y
  rw [tenseComp_apply, tenseP_transform_apply, hu, NonemptySet.coe_minimalsUpperBounds]
  simp only [mem_ofPred_eq, Minimal, mem_upperBounds, Set.mem_singleton_iff]
  revert y
  decide

/-- Table entry $(P * P)(\{r\})(1) = \{1\}$ in Example `\label{ex1}`. -/
theorem tenseP_comp_tenseP_propR_one :
    (tenseComp (tenseP ninePoset_isMLUBComplete threeChainFrame)
      (tenseP ninePoset_isMLUBComplete threeChainFrame)
      (NonemptySet.singleton propR) 1 : Set NinePoset) = {.one} := by
  have hu : (⋃ t ∈ {t : Fin 3 | threeChainFrame.rel t 1},
      (tenseP ninePoset_isMLUBComplete threeChainFrame (NonemptySet.singleton propR) t :
        Set NinePoset)) = {.a, .e, .f} := by
    ext x
    simp only [mem_iUnion_tenseP_propR_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    revert x
    decide
  ext y
  rw [tenseComp_apply, tenseP_transform_apply, hu, NonemptySet.coe_minimalsUpperBounds]
  simp only [mem_ofPred_eq, Minimal, mem_upperBounds, Set.mem_insert_iff, Set.mem_singleton_iff]
  revert y
  decide

/-- Table entry $(P * P)(\{r\})(2) = \{1\}$ in Example `\label{ex1}`. -/
theorem tenseP_comp_tenseP_propR_two :
    (tenseComp (tenseP ninePoset_isMLUBComplete threeChainFrame)
      (tenseP ninePoset_isMLUBComplete threeChainFrame)
      (NonemptySet.singleton propR) 2 : Set NinePoset) = {.one} := by
  have hu : (⋃ t ∈ {t : Fin 3 | threeChainFrame.rel t 2},
      (tenseP ninePoset_isMLUBComplete threeChainFrame (NonemptySet.singleton propR) t :
        Set NinePoset)) = {.a, .e, .f} := by
    ext x
    simp only [mem_iUnion_tenseP_propR_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    revert x
    decide
  ext y
  rw [tenseComp_apply, tenseP_transform_apply, hu, NonemptySet.coe_minimalsUpperBounds]
  simp only [mem_ofPred_eq, Minimal, mem_upperBounds, Set.mem_insert_iff, Set.mem_singleton_iff]
  revert y
  decide

/-- `P * P ≠ P` in general, as witnessed at `propR` and time `1` in Example `\label{ex1}`. -/
theorem tenseP_comp_tenseP_ne_tenseP :
    tenseComp (tenseP ninePoset_isMLUBComplete threeChainFrame)
      (tenseP ninePoset_isMLUBComplete threeChainFrame) ≠
      tenseP ninePoset_isMLUBComplete threeChainFrame := by
  intro h
  have h1 := congrFun (congrFun h (NonemptySet.singleton propR)) 1
  have hset := congrArg (fun S : NonemptySet NinePoset ↦ (S : Set NinePoset)) h1
  rw [tenseP_comp_tenseP_propR_one, tenseP_propR_one] at hset
  have hmem : NinePoset.one ∈ ({NinePoset.e, NinePoset.f} : Set NinePoset) := hset ▸ rfl
  revert hmem
  decide

/-- Table entry $F(\{p\})(0) = \{1\}$ in Example `\label{ex1}`. -/
theorem tenseF_propP_zero :
    (tenseF ninePoset_isMLUBComplete threeChainFrame (NonemptySet.singleton propP) 0 :
      Set NinePoset) = {.one} := by
  ext y
  simp only [mem_tenseF_singleton_iff, Set.mem_singleton_iff]
  revert y
  decide

/-- Table entry $F(\{p\})(1) = \{1\}$ in Example `\label{ex1}`. -/
theorem tenseF_propP_one :
    (tenseF ninePoset_isMLUBComplete threeChainFrame (NonemptySet.singleton propP) 1 :
      Set NinePoset) = {.one} := by
  ext y
  simp only [mem_tenseF_singleton_iff, Set.mem_singleton_iff]
  revert y
  decide

/-- Table entry $F(\{p\})(2) = \{e\}$ in Example `\label{ex1}`. -/
theorem tenseF_propP_two :
    (tenseF ninePoset_isMLUBComplete threeChainFrame (NonemptySet.singleton propP) 2 :
      Set NinePoset) = {.e} := by
  ext y
  simp only [mem_tenseF_singleton_iff, Set.mem_singleton_iff]
  revert y
  decide

/-- Table entry $F(\{q\})(0) = \{1\}$ in Example `\label{ex1}`. -/
theorem tenseF_propQ_zero :
    (tenseF ninePoset_isMLUBComplete threeChainFrame (NonemptySet.singleton propQ) 0 :
      Set NinePoset) = {.one} := by
  ext y
  simp only [mem_tenseF_singleton_iff, Set.mem_singleton_iff]
  revert y
  decide

/-- Table entry $F(\{q\})(1) = \{1\}$ in Example `\label{ex1}`. -/
theorem tenseF_propQ_one :
    (tenseF ninePoset_isMLUBComplete threeChainFrame (NonemptySet.singleton propQ) 1 :
      Set NinePoset) = {.one} := by
  ext y
  simp only [mem_tenseF_singleton_iff, Set.mem_singleton_iff]
  revert y
  decide

/-- Table entry $F(\{q\})(2) = \{g\}$ in Example `\label{ex1}`. -/
theorem tenseF_propQ_two :
    (tenseF ninePoset_isMLUBComplete threeChainFrame (NonemptySet.singleton propQ) 2 :
      Set NinePoset) = {.g} := by
  ext y
  simp only [mem_tenseF_singleton_iff, Set.mem_singleton_iff]
  revert y
  decide

end ExampleTable

/-! ### Joint Non-Vacuity: Dynamic Poset Witness -/

/-- Joint intended-domain witness: the induced tense operators `(P, F, H, G)` on the non-lattice
MLUB-complete bounded poset `NinePoset` and the three-element chain time frame `threeChainFrame`
form a dynamic poset. -/
theorem ninePoset_threeChain_isDynamicPoset :
    IsDynamicPoset (tenseP ninePoset_isMLUBComplete threeChainFrame)
      (tenseF ninePoset_isMLUBComplete threeChainFrame)
      (tenseH ninePoset_isMLUBComplete threeChainFrame)
      (tenseG ninePoset_isMLUBComplete threeChainFrame) :=
  induced_isDynamicPoset ninePoset_isMLUBComplete threeChainFrame

/-! ### Counterexample to Literal Theorem `\label{othercons}` -/

section CounterexampleOthercons

/-- The test proposition set $B_0 = \{() \mapsto 0\}$ on `Unit → NinePoset`. -/
def cePropSet : NonemptySet (Unit → NinePoset) :=
  NonemptySet.singleton (fun _ ↦ NinePoset.zero)

/-- The two-element subset $\{e, g\} \in \mathcal{P}_+(\text{NinePoset})$. -/
def ceEG : NonemptySet NinePoset :=
  ⟨{NinePoset.e, NinePoset.g}, ⟨NinePoset.e, Or.inl rfl⟩⟩

@[simp]
lemma coe_ceEG : (ceEG : Set NinePoset) = {NinePoset.e, NinePoset.g} := rfl

/-- Past/future tense operator $P_{\mathrm{op}} = F_{\mathrm{op}}$ sending $B_0$ to $\{e, g\}$
and every other $B \in \mathcal{P}_+(\text{NinePoset}^{\mathrm{Unit}})$ to $\{1\}$. -/
noncomputable def ceOpP (B : NonemptySet (Unit → NinePoset)) (_ : Unit) :
    NonemptySet NinePoset := by
  classical
  exact if (B : Set (Unit → NinePoset)) = (cePropSet : Set (Unit → NinePoset)) then
    ceEG
  else
    NonemptySet.singleton .one

/-- Universal tense operators $H_{\mathrm{op}} = G_{\mathrm{op}}$ identically equal to $\{0\}$. -/
def ceOpH (_ : NonemptySet (Unit → NinePoset)) (_ : Unit) : NonemptySet NinePoset :=
  NonemptySet.singleton NinePoset.zero

lemma ceOpP_cePropSet : ceOpP cePropSet () = ceEG := by
  classical
  simp [ceOpP]

lemma ceOpP_of_ne {B : NonemptySet (Unit → NinePoset)} (hB : B ≠ cePropSet) :
    ceOpP B () = NonemptySet.singleton .one := by
  classical
  have hne : (B : Set (Unit → NinePoset)) ≠ (cePropSet : Set (Unit → NinePoset)) :=
    fun h ↦ hB (SetLike.coe_injective h)
  simp [ceOpP, hne]

/-- The induced relation $R^*$ on `Unit` satisfies $() \mathrel{R^*} ()$. -/
theorem ce_inducedRel : (inducedRel ceOpP ceOpP ceOpH ceOpH).rel () () := by
  intro B
  have hH : ∀ x ∈ ceOpH B (), ∀ p ∈ B, x ≤ p () := by
    intro x hx _ _
    rw [ceOpH, NonemptySet.mem_singleton_iff] at hx
    subst hx
    exact bot_le
  have hP : ∀ p ∈ B, ∀ y ∈ ceOpP B (), p () ≤ y := by
    intro p hp y hy
    by_cases hB : B = cePropSet
    · subst hB
      rw [cePropSet, NonemptySet.mem_singleton_iff] at hp
      subst hp
      exact bot_le
    · rw [ceOpP_of_ne hB, NonemptySet.mem_singleton_iff] at hy
      subst hy
      exact le_top
  exact ⟨hH, hP, hH, hP⟩

/-- In `NinePoset`, the minimal upper bounds of the lower bounds of $\{e, g\}$ equal $\{b\}$. -/
theorem minimals_upperBounds_lowerBounds_eg :
    {x : NinePoset | Minimal (· ∈ upperBounds (lowerBounds ({NinePoset.e, NinePoset.g} :
      Set NinePoset))) x} = {NinePoset.b} := by
  ext x
  simp only [mem_ofPred_eq, Minimal, mem_upperBounds, mem_lowerBounds, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  revert x
  decide

/-- $\{b\} \ne \{e, g\}$ in `NinePoset`. -/
theorem singleton_b_ne_eg : ({NinePoset.b} : Set NinePoset) ≠ {NinePoset.e, NinePoset.g} := by
  intro h
  have hmem : NinePoset.e ∈ ({NinePoset.b} : Set NinePoset) := h ▸ Or.inl rfl
  revert hmem
  decide

/-- On the extended time frame $(\bar{T}, \bar{R})$, $\bar{P}(\bar{B}_0)(()) = \{b\}$. -/
theorem extTenseP_cePropSet_apply :
    (tenseP ninePoset_isMLUBComplete (extFrame ceOpP ceOpP ceOpH ceOpH)
      (extBar ninePoset_isMLUBComplete ceOpP ceOpP cePropSet) (extNow ()) :
      Set NinePoset) = {NinePoset.b} := by
  rw [extTenseP_eval, ceOpP_cePropSet, coe_ceEG]
  exact minimals_upperBounds_lowerBounds_eg

/-- Counterexample to the literal statement of Theorem `\label{othercons}`:
on `NinePoset` with `T = Unit`, `B₀ = {() ↦ 0}`, and `P_op B₀ () = {e, g}`, we have
`R^* () ()`, `{x | Minimal (· ∈ upperBounds (lowerBounds {e, g})) x} = {b} ≠ {e, g}`, and
$\bar{P}(\bar{B}_0)(()) = \{b\} \ne \{e, g\} = P_{\mathrm{op}}(B_0)(())$. -/
theorem counterexample_othercons :
    (inducedRel ceOpP ceOpP ceOpH ceOpH).rel () () ∧
    {x : NinePoset | Minimal (· ∈ upperBounds (lowerBounds ({NinePoset.e, NinePoset.g} :
      Set NinePoset))) x} = {NinePoset.b} ∧
    ({NinePoset.b} : Set NinePoset) ≠ {NinePoset.e, NinePoset.g} ∧
    tenseP ninePoset_isMLUBComplete (extFrame ceOpP ceOpP ceOpH ceOpH)
      (extBar ninePoset_isMLUBComplete ceOpP ceOpP cePropSet) (extNow ()) ≠
      ceOpP cePropSet () := by
  refine ⟨ce_inducedRel, minimals_upperBounds_lowerBounds_eg, singleton_b_ne_eg, fun h ↦ ?_⟩
  have hset := congrArg (fun S : NonemptySet NinePoset ↦ (S : Set NinePoset)) h
  rw [extTenseP_cePropSet_apply, ceOpP_cePropSet] at hset
  exact singleton_b_ne_eg hset

end CounterexampleOthercons

end Papers.arxiv_2406_20034
