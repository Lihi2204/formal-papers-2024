module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Rozplokhas, "LEGO-like Small-Model
   Constructions for Åqvist's Logics", arXiv:2404.18205, https://arxiv.org/abs/2404.18205.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Insert
public import Mathlib.Logic.Relation
public import Mathlib.Order.SetNotation
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.WellFoundedSet
import Mathlib.Tactic.Linarith

/-!
# Preliminaries for Åqvist's Dyadic Deontic Logics

This module formalizes Section 2 (Preliminaries) and the finite-model limit-condition lemmas
(`lem:acyclic_limited`, `lem:transitive-smooth`) of Dmitry Rozplokhas, *LEGO-like Small-Model
Constructions for Åqvist's Logics* (`arXiv:2404.18205`, `main.tex:375-556,1147-1153,1269-1275`).

## Main definitions

* `Papers.arxiv_2404_18205.Formula`: syntax of Åqvist's logics with propositional variables,
  negation, conjunction, universal modality `□`, and dyadic conditional obligation `○(γ | α)`.
* `Papers.arxiv_2404_18205.PreferenceModel`: preference models `⟨W, ⪰, V⟩` with nonempty worlds.
* `Papers.arxiv_2404_18205.PreferenceModel.maximalSet`, `truthSet`, `Sat`, `Validates`:
  maximality-based preference semantics.
* `Papers.arxiv_2404_18205.PreferenceModel.IsLimited`, `IsSmooth`, `IsTransitive`, `IsTotal`,
  `IsAcyclic`, `IsStrictAcyclic`: limit conditions and relational frame properties.
* `Papers.arxiv_2404_18205.Logic`: the four Åqvist logics `E`, `F`, `FCM`, and `G`, together
  with `SatisfiesLogic`, `SatisfiesFiniteFrame`, `IsValidIn`, and `IsCountermodel`.

## Main results

* `Papers.arxiv_2404_18205.PreferenceModel.isLimited_of_finite_strictAcyclic`
  (`lem:acyclic_limited`): finite models with acyclic strict preference are limited.
* `Papers.arxiv_2404_18205.PreferenceModel.isSmooth_of_finite_transitive`
  (`lem:transitive-smooth`): finite models with transitive preference are smooth.
* `Papers.arxiv_2404_18205.PreferenceModel.truthSet_toIrrefl`, `truthSet_toRefl`,
  `truthSet_pullback`: satisfaction-preserving frame transformations.
-/

public section

namespace Papers.arxiv_2404_18205

universe u v w

/-! ### Formula Syntax -/

/-- Formulas of Åqvist's dyadic deontic logics over propositional variables `Var`:
`F ::= x ∈ Var | ¬F | F ∧ F | □F | ○(F | F)` (`main.tex:379`). -/
inductive Formula (Var : Type u) : Type u where
  /-- Propositional variable `x ∈ Var`. -/
  | var (x : Var)
  /-- Classical negation `¬ψ`. -/
  | neg (ψ : Formula Var)
  /-- Classical conjunction `ψ₁ ∧ ψ₂`. -/
  | and (ψ₁ ψ₂ : Formula Var)
  /-- Universal S5 necessity modality `□β`. -/
  | box (β : Formula Var)
  /-- Dyadic conditional obligation `○(γ | α)` ("`γ` is obligatory given `α`"). -/
  | ob (γ α : Formula Var)
  deriving DecidableEq

namespace Formula

variable {Var : Type u}

/-- Derived classical disjunction `ψ₁ ∨ ψ₂ := ¬(¬ψ₁ ∧ ¬ψ₂)`. -/
@[expose] def or (ψ₁ ψ₂ : Formula Var) : Formula Var :=
  .neg (.and (.neg ψ₁) (.neg ψ₂))

/-- Derived classical implication `ψ₁ → ψ₂ := ¬(ψ₁ ∧ ¬ψ₂)`. -/
@[expose] def imp (ψ₁ ψ₂ : Formula Var) : Formula Var :=
  .neg (.and ψ₁ (.neg ψ₂))

theorem imp_eq (ψ₁ ψ₂ : Formula Var) :
    Formula.imp ψ₁ ψ₂ = .neg (.and ψ₁ (.neg ψ₂)) := rfl

/-- Derived possibility modality `◇ψ := ¬□¬ψ`. -/
@[expose] def diamond (ψ : Formula Var) : Formula Var :=
  .neg (.box (.neg ψ))

/-- Nonempty disjunction of a formula with a list of additional formulas. -/
@[expose] def bigOr1 (a : Formula Var) : List (Formula Var) → Formula Var
  | [] => a
  | b :: l => .or a (bigOr1 b l)

/-- Size `|φ|` of a formula (number of syntax-tree nodes/symbols, `main.tex:381`). -/
@[expose] def size : Formula Var → ℕ
  | .var _ => 1
  | .neg ψ => 1 + ψ.size
  | .and ψ₁ ψ₂ => 1 + ψ₁.size + ψ₂.size
  | .box β => 1 + β.size
  | .ob γ α => 1 + γ.size + α.size

@[simp]
theorem size_var (x : Var) : (Formula.var x).size = 1 := rfl

@[simp]
theorem size_neg (ψ : Formula Var) : (Formula.neg ψ).size = 1 + ψ.size := rfl

@[simp]
theorem size_and (ψ₁ ψ₂ : Formula Var) :
    (Formula.and ψ₁ ψ₂).size = 1 + ψ₁.size + ψ₂.size := rfl

@[simp]
theorem size_box (β : Formula Var) : (Formula.box β).size = 1 + β.size := rfl

@[simp]
theorem size_ob (γ α : Formula Var) :
    (Formula.ob γ α).size = 1 + γ.size + α.size := rfl

/-- Every formula has strictly positive size. -/
theorem size_pos (φ : Formula Var) : 0 < φ.size := by
  cases φ <;> simp [size]

/-- Whether a formula is a modal formula (`□β` or `○(γ | α)`). -/
@[expose] def isModal : Formula Var → Bool
  | .box _ => true
  | .ob _ _ => true
  | _ => false

/-- The finite set `SubF(φ)` of all subformulas of `φ`, including `φ` (`main.tex:381`). -/
@[expose] def subformulas [DecidableEq Var] : Formula Var → Finset (Formula Var)
  | .var x => {.var x}
  | .neg ψ => insert (.neg ψ) ψ.subformulas
  | .and ψ₁ ψ₂ => insert (.and ψ₁ ψ₂) (ψ₁.subformulas ∪ ψ₂.subformulas)
  | .box β => insert (.box β) β.subformulas
  | .ob γ α => insert (.ob γ α) (γ.subformulas ∪ α.subformulas)

@[simp]
theorem subformulas_var [DecidableEq Var] (x : Var) :
    (Formula.var x).subformulas = {.var x} := rfl

@[simp]
theorem subformulas_neg [DecidableEq Var] (ψ : Formula Var) :
    (Formula.neg ψ).subformulas = insert (.neg ψ) ψ.subformulas := rfl

@[simp]
theorem subformulas_and [DecidableEq Var] (ψ₁ ψ₂ : Formula Var) :
    (Formula.and ψ₁ ψ₂).subformulas =
      insert (.and ψ₁ ψ₂) (ψ₁.subformulas ∪ ψ₂.subformulas) := rfl

@[simp]
theorem subformulas_box [DecidableEq Var] (β : Formula Var) :
    (Formula.box β).subformulas = insert (.box β) β.subformulas := rfl

@[simp]
theorem subformulas_ob [DecidableEq Var] (γ α : Formula Var) :
    (Formula.ob γ α).subformulas =
      insert (.ob γ α) (γ.subformulas ∪ α.subformulas) := rfl

/-- The finite set `Cond(φ) = { α | ○(γ | α) ∈ SubF(φ) }` of obligation conditions
(`main.tex:381`). -/
@[expose] def conds [DecidableEq Var] : Formula Var → Finset (Formula Var)
  | .var _ => ∅
  | .neg ψ => ψ.conds
  | .and ψ₁ ψ₂ => ψ₁.conds ∪ ψ₂.conds
  | .box β => β.conds
  | .ob γ α => insert α (γ.conds ∪ α.conds)

@[simp]
theorem conds_var [DecidableEq Var] (x : Var) :
    (Formula.var x).conds = ∅ := rfl

@[simp]
theorem conds_neg [DecidableEq Var] (ψ : Formula Var) :
    (Formula.neg ψ).conds = ψ.conds := rfl

@[simp]
theorem conds_and [DecidableEq Var] (ψ₁ ψ₂ : Formula Var) :
    (Formula.and ψ₁ ψ₂).conds = ψ₁.conds ∪ ψ₂.conds := rfl

@[simp]
theorem conds_box [DecidableEq Var] (β : Formula Var) :
    (Formula.box β).conds = β.conds := rfl

@[simp]
theorem conds_ob [DecidableEq Var] (γ α : Formula Var) :
    (Formula.ob γ α).conds = insert α (γ.conds ∪ α.conds) := rfl

/-- The finite set of propositional variables occurring in `φ`. -/
@[expose] def vars [DecidableEq Var] : Formula Var → Finset Var
  | .var x => {x}
  | .neg ψ => ψ.vars
  | .and ψ₁ ψ₂ => ψ₁.vars ∪ ψ₂.vars
  | .box β => β.vars
  | .ob γ α => γ.vars ∪ α.vars

section SubformulaAPI

variable [DecidableEq Var]

/-- Every formula is a subformula of itself. -/
theorem self_mem_subformulas (φ : Formula Var) : φ ∈ φ.subformulas := by
  cases φ <;> simp [subformulas]

/-- Subformulas of a negation contain the operand's subformulas. -/
theorem subformulas_neg_subset (ψ : Formula Var) :
    ψ.subformulas ⊆ (Formula.neg ψ).subformulas :=
  Finset.subset_insert _ _

/-- Subformulas of a conjunction contain the left conjunct's subformulas. -/
theorem subformulas_and_left_subset (ψ₁ ψ₂ : Formula Var) :
    ψ₁.subformulas ⊆ (Formula.and ψ₁ ψ₂).subformulas :=
  Finset.subset_union_left.trans (Finset.subset_insert _ _)

/-- Subformulas of a conjunction contain the right conjunct's subformulas. -/
theorem subformulas_and_right_subset (ψ₁ ψ₂ : Formula Var) :
    ψ₂.subformulas ⊆ (Formula.and ψ₁ ψ₂).subformulas :=
  Finset.subset_union_right.trans (Finset.subset_insert _ _)

/-- Subformulas of a box formula contain the operand's subformulas. -/
theorem subformulas_box_subset (β : Formula Var) :
    β.subformulas ⊆ (Formula.box β).subformulas :=
  Finset.subset_insert _ _

/-- Subformulas of an obligation contain the consequent's subformulas. -/
theorem subformulas_ob_left_subset (γ α : Formula Var) :
    γ.subformulas ⊆ (Formula.ob γ α).subformulas :=
  Finset.subset_union_left.trans (Finset.subset_insert _ _)

/-- Subformulas of an obligation contain the condition's subformulas. -/
theorem subformulas_ob_right_subset (γ α : Formula Var) :
    α.subformulas ⊆ (Formula.ob γ α).subformulas :=
  Finset.subset_union_right.trans (Finset.subset_insert _ _)

/-- Subformula membership is transitive: if `ψ ∈ SubF(φ)` then `SubF(ψ) ⊆ SubF(φ)`. -/
theorem subformulas_subset_of_mem {φ ψ : Formula Var} (h : ψ ∈ φ.subformulas) :
    ψ.subformulas ⊆ φ.subformulas := by
  induction φ with
  | var x =>
    simp only [subformulas, Finset.mem_singleton] at h
    subst h; exact Finset.Subset.rfl
  | neg χ ih =>
    simp only [subformulas, Finset.mem_insert] at h
    rcases h with rfl | h
    · exact Finset.Subset.rfl
    · exact (ih h).trans (subformulas_neg_subset χ)
  | and χ₁ χ₂ ih₁ ih₂ =>
    simp only [subformulas, Finset.mem_insert, Finset.mem_union] at h
    rcases h with rfl | h | h
    · exact Finset.Subset.rfl
    · exact (ih₁ h).trans (subformulas_and_left_subset χ₁ χ₂)
    · exact (ih₂ h).trans (subformulas_and_right_subset χ₁ χ₂)
  | box β ih =>
    simp only [subformulas, Finset.mem_insert] at h
    rcases h with rfl | h
    · exact Finset.Subset.rfl
    · exact (ih h).trans (subformulas_box_subset β)
  | ob γ α ihγ ihα =>
    simp only [subformulas, Finset.mem_insert, Finset.mem_union] at h
    rcases h with rfl | h | h
    · exact Finset.Subset.rfl
    · exact (ihγ h).trans (subformulas_ob_left_subset γ α)
    · exact (ihα h).trans (subformulas_ob_right_subset γ α)

/-- Characterization of `Cond(φ)` as `{ α | ∃ γ, ○(γ | α) ∈ SubF(φ) }` (`main.tex:381`). -/
theorem mem_conds_iff {φ α : Formula Var} :
    α ∈ φ.conds ↔ ∃ γ, Formula.ob γ α ∈ φ.subformulas := by
  induction φ with
  | var x =>
    simp [conds, subformulas]
  | neg ψ ih =>
    simp only [conds, subformulas, Finset.mem_insert, reduceCtorEq, false_or]
    exact ih
  | and ψ₁ ψ₂ ih₁ ih₂ =>
    simp only [conds, subformulas, Finset.mem_union, Finset.mem_insert, reduceCtorEq, false_or,
      exists_or]
    rw [ih₁, ih₂]
  | box β ih =>
    simp only [conds, subformulas, Finset.mem_insert, reduceCtorEq, false_or]
    exact ih
  | ob γ₀ α₀ ihγ ihα =>
    simp only [conds, subformulas, Finset.mem_insert, Finset.mem_union, Formula.ob.injEq]
    constructor
    · rintro (rfl | h | h)
      · exact ⟨γ₀, Or.inl ⟨rfl, rfl⟩⟩
      · obtain ⟨γ, hγ⟩ := ihγ.mp h
        exact ⟨γ, Or.inr (Or.inl hγ)⟩
      · obtain ⟨γ, hγ⟩ := ihα.mp h
        exact ⟨γ, Or.inr (Or.inr hγ)⟩
    · rintro ⟨γ, ⟨rfl, rfl⟩ | h | h⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (ihγ.mpr ⟨γ, h⟩))
      · exact Or.inr (Or.inr (ihα.mpr ⟨γ, h⟩))

/-- Every formula contains at least one propositional variable as a subformula. -/
theorem exists_var_mem_subformulas (φ : Formula Var) :
    ∃ x : Var, Formula.var x ∈ φ.subformulas := by
  induction φ with
  | var x => exact ⟨x, by simp [subformulas]⟩
  | neg ψ ih =>
    obtain ⟨x, hx⟩ := ih
    exact ⟨x, subformulas_neg_subset ψ hx⟩
  | and ψ₁ ψ₂ ih₁ _ =>
    obtain ⟨x, hx⟩ := ih₁
    exact ⟨x, subformulas_and_left_subset ψ₁ ψ₂ hx⟩
  | box β ih =>
    obtain ⟨x, hx⟩ := ih
    exact ⟨x, subformulas_box_subset β hx⟩
  | ob γ α ihγ _ =>
    obtain ⟨x, hx⟩ := ihγ
    exact ⟨x, subformulas_ob_left_subset γ α hx⟩

/-- The number of subformulas is bounded by the formula size: `|SubF(φ)| ≤ |φ|`. -/
theorem card_subformulas_le_size (φ : Formula Var) : φ.subformulas.card ≤ φ.size := by
  induction φ with
  | var x => simp [subformulas, size]
  | neg ψ ih =>
    calc (Formula.neg ψ).subformulas.card
        ≤ ψ.subformulas.card + 1 := Finset.card_insert_le _ _
      _ ≤ 1 + ψ.size := by omega
  | and ψ₁ ψ₂ ih₁ ih₂ =>
    calc (Formula.and ψ₁ ψ₂).subformulas.card
        ≤ (ψ₁.subformulas ∪ ψ₂.subformulas).card + 1 := Finset.card_insert_le _ _
      _ ≤ ψ₁.subformulas.card + ψ₂.subformulas.card + 1 := by
          gcongr; exact Finset.card_union_le _ _
      _ ≤ 1 + ψ₁.size + ψ₂.size := by omega
  | box β ih =>
    calc (Formula.box β).subformulas.card
        ≤ β.subformulas.card + 1 := Finset.card_insert_le _ _
      _ ≤ 1 + β.size := by omega
  | ob γ α ihγ ihα =>
    calc (Formula.ob γ α).subformulas.card
        ≤ (γ.subformulas ∪ α.subformulas).card + 1 := Finset.card_insert_le _ _
      _ ≤ γ.subformulas.card + α.subformulas.card + 1 := by
          gcongr; exact Finset.card_union_le _ _
      _ ≤ 1 + γ.size + α.size := by omega

/-- The number of modal subformulas is strictly smaller than `|φ|`, since every formula
contains at least one atomic variable subformula. -/
theorem card_modal_subformulas_lt_size (φ : Formula Var) :
    (φ.subformulas.filter (fun ψ => ψ.isModal = true)).card < φ.size := by
  obtain ⟨x, hx⟩ := exists_var_mem_subformulas φ
  have hss : φ.subformulas.filter (fun ψ => ψ.isModal = true) ⊂ φ.subformulas := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.filter_subset _ _, fun heq => ?_⟩
    have hx' : Formula.var x ∈ φ.subformulas.filter (fun ψ => ψ.isModal = true) := heq.symm ▸ hx
    rw [Finset.mem_filter] at hx'
    exact Bool.false_ne_true hx'.2
  exact (Finset.card_lt_card hss).trans_le (card_subformulas_le_size φ)

/-- The number of obligation conditions is strictly bounded by `|φ|`. -/
theorem card_conds_lt_size (φ : Formula Var) : φ.conds.card < φ.size := by
  induction φ with
  | var x => simp [conds, size]
  | neg ψ ih =>
    simp only [conds, size]
    omega
  | and ψ₁ ψ₂ ih₁ ih₂ =>
    simp only [conds, size]
    have h := Finset.card_union_le ψ₁.conds ψ₂.conds
    omega
  | box β ih =>
    simp only [conds, size]
    omega
  | ob γ α ihγ ihα =>
    simp only [conds, size]
    have h1 := Finset.card_insert_le α (γ.conds ∪ α.conds)
    have h2 := Finset.card_union_le γ.conds α.conds
    omega

/-- The number of obligation conditions is bounded by `|φ|`. -/
theorem card_conds_le_size (φ : Formula Var) : φ.conds.card ≤ φ.size :=
  (card_conds_lt_size φ).le

end SubformulaAPI

end Formula

/-! ### Preference Models and Semantics -/

/-- A preference model `⟨W, ⪰, V⟩` consists of a nonempty type of worlds `W`, a binary
preference relation `pref` (`⪰`), and a valuation `val : Var → Set W` (`main.tex:385-387`). -/
@[ext]
structure PreferenceModel (Var : Type u) (W : Type v) where
  /-- The preference ("at least as good as") relation `⪰` on worlds. -/
  pref : W → W → Prop
  /-- Valuation assigning to each propositional variable its truth set. -/
  val : Var → Set W
  /-- The set of worlds is nonempty. -/
  nonempty : Nonempty W

namespace PreferenceModel

variable {Var : Type u} {W : Type v}

/-- The strict preference relation `w₁ ≻ w₂ ↔ w₁ ⪰ w₂ ∧ ¬(w₂ ⪰ w₁)` (`main.tex:389`). -/
def strictPref (M : PreferenceModel Var W) (w₁ w₂ : W) : Prop :=
  M.pref w₁ w₂ ∧ ¬M.pref w₂ w₁

/-- The set `Bet_≻(v) = { w ∈ W | w ≻ v }` of worlds strictly preferable to `v`
(`main.tex:389`). -/
def betterThan (M : PreferenceModel Var W) (v : W) : Set W :=
  { w | M.strictPref w v }

/-- The set `max(U) = { v ∈ U | ¬∃ u ∈ U, u ≻ v }` of `≻`-maximal worlds in `U`
(`main.tex:391-393`). -/
def maximalSet (M : PreferenceModel Var W) (U : Set W) : Set W :=
  { v ∈ U | ∀ u ∈ U, ¬M.strictPref u v }

/-- Characterization of strict preference `w₁ ≻ w₂`. -/
theorem strictPref_iff (M : PreferenceModel Var W) {w₁ w₂ : W} :
    M.strictPref w₁ w₂ ↔ M.pref w₁ w₂ ∧ ¬M.pref w₂ w₁ := Iff.rfl

/-- Characterization of `Bet_≻(v)`. -/
theorem mem_betterThan_iff (M : PreferenceModel Var W) {w v : W} :
    w ∈ M.betterThan v ↔ M.strictPref w v := Iff.rfl

/-- Characterization of `max(U)`. -/
theorem mem_maximalSet_iff (M : PreferenceModel Var W) {U : Set W} {v : W} :
    v ∈ M.maximalSet U ↔ v ∈ U ∧ ∀ u ∈ U, ¬M.strictPref u v := Iff.rfl

/-- Strict preference is irreflexive. -/
theorem strictPref_irrefl (M : PreferenceModel Var W) (w : W) : ¬M.strictPref w w :=
  fun h => h.2 h.1

/-- Strict preference is asymmetric. -/
theorem strictPref_asymm (M : PreferenceModel Var W) {w₁ w₂ : W}
    (h : M.strictPref w₁ w₂) : ¬M.strictPref w₂ w₁ :=
  fun h' => h.2 h'.1

/-- The truth set `||φ||^M ⊆ W` of a formula `φ` in `M` (`main.tex:397-418`). -/
def truthSet (M : PreferenceModel Var W) : Formula Var → Set W
  | .var x => M.val x
  | .neg ψ => (M.truthSet ψ)ᶜ
  | .and ψ₁ ψ₂ => M.truthSet ψ₁ ∩ M.truthSet ψ₂
  | .box β => { _w | M.truthSet β = Set.univ }
  | .ob γ α => { _w | M.maximalSet (M.truthSet α) ⊆ M.truthSet γ }

/-- Local satisfaction `M, w ⊨ φ` (`w ∈ ||φ||^M`, `main.tex:417`). -/
def Sat (M : PreferenceModel Var W) (w : W) (φ : Formula Var) : Prop :=
  w ∈ M.truthSet φ

/-- Global validity `M ⊨ φ` (`||φ||^M = W`, `main.tex:417`). -/
def Validates (M : PreferenceModel Var W) (φ : Formula Var) : Prop :=
  ∀ w : W, M.Sat w φ

/-- The set `SatF_M(U) = { ψ | ∃ u ∈ U, M, u ⊨ ψ }` of formulas satisfiable in `U`
(`main.tex:417`). -/
def satFormulas (M : PreferenceModel Var W) (U : Set W) : Set (Formula Var) :=
  { ψ | ∃ u ∈ U, M.Sat u ψ }

/-- Membership in `||φ||^M` coincides with local satisfaction `M, w ⊨ φ`. -/
theorem mem_truthSet_iff (M : PreferenceModel Var W) {w : W} {φ : Formula Var} :
    w ∈ M.truthSet φ ↔ M.Sat w φ := Iff.rfl

/-- Characterization of global validity `M ⊨ φ`. -/
theorem validates_iff (M : PreferenceModel Var W) {φ : Formula Var} :
    M.Validates φ ↔ ∀ w : W, M.Sat w φ := Iff.rfl

/-- Characterization of non-validity `M ⊭ φ`. -/
theorem not_validates_iff (M : PreferenceModel Var W) {φ : Formula Var} :
    ¬M.Validates φ ↔ ∃ w : W, ¬M.Sat w φ := by
  simp only [Validates, not_forall]

/-- Characterization of `SatF_M(U)`. -/
theorem mem_satFormulas_iff (M : PreferenceModel Var W) {U : Set W} {ψ : Formula Var} :
    ψ ∈ M.satFormulas U ↔ ∃ u ∈ U, M.Sat u ψ := Iff.rfl

@[simp]
theorem sat_var (M : PreferenceModel Var W) (w : W) (x : Var) :
    M.Sat w (.var x) ↔ w ∈ M.val x := by
  simp [Sat, truthSet]

@[simp]
theorem sat_neg (M : PreferenceModel Var W) (w : W) (ψ : Formula Var) :
    M.Sat w (.neg ψ) ↔ ¬M.Sat w ψ := by
  simp [Sat, truthSet]

@[simp]
theorem sat_and (M : PreferenceModel Var W) (w : W) (ψ₁ ψ₂ : Formula Var) :
    M.Sat w (.and ψ₁ ψ₂) ↔ M.Sat w ψ₁ ∧ M.Sat w ψ₂ := by
  simp [Sat, truthSet]

@[simp]
theorem sat_or (M : PreferenceModel Var W) (w : W) (ψ₁ ψ₂ : Formula Var) :
    M.Sat w (.or ψ₁ ψ₂) ↔ M.Sat w ψ₁ ∨ M.Sat w ψ₂ := by
  simp only [Formula.or, sat_neg, sat_and]
  tauto

@[simp]
theorem sat_imp (M : PreferenceModel Var W) (w : W) (ψ₁ ψ₂ : Formula Var) :
    M.Sat w (.imp ψ₁ ψ₂) ↔ (M.Sat w ψ₁ → M.Sat w ψ₂) := by
  simp only [Formula.imp, sat_neg, sat_and]
  tauto

theorem sat_box_iff (M : PreferenceModel Var W) (w : W) (β : Formula Var) :
    M.Sat w (.box β) ↔ M.Validates β := by
  simp only [Sat, truthSet, Set.mem_ofPred_eq, Set.eq_univ_iff_forall, Validates]

theorem sat_diamond_iff (M : PreferenceModel Var W) (w : W) (ψ : Formula Var) :
    M.Sat w (.diamond ψ) ↔ ∃ u : W, M.Sat u ψ := by
  simp only [Formula.diamond, sat_neg, sat_box_iff, Validates, not_forall, not_not]

theorem sat_ob_iff (M : PreferenceModel Var W) (w : W) (γ α : Formula Var) :
    M.Sat w (.ob γ α) ↔ M.maximalSet (M.truthSet α) ⊆ M.truthSet γ := by
  simp [Sat, truthSet]

theorem validates_iff_truthSet_eq_univ (M : PreferenceModel Var W) (φ : Formula Var) :
    M.Validates φ ↔ M.truthSet φ = Set.univ := by
  simp only [Validates, Sat, Set.eq_univ_iff_forall]

theorem validates_box_iff (M : PreferenceModel Var W) (β : Formula Var) :
    M.Validates (.box β) ↔ M.Validates β := by
  obtain ⟨w₀⟩ := M.nonempty
  exact ⟨fun h => (sat_box_iff M w₀ β).mp (h w₀), fun h w => (sat_box_iff M w β).mpr h⟩

theorem validates_ob_iff (M : PreferenceModel Var W) (γ α : Formula Var) :
    M.Validates (.ob γ α) ↔ M.maximalSet (M.truthSet α) ⊆ M.truthSet γ := by
  obtain ⟨w₀⟩ := M.nonempty
  exact ⟨fun h => h w₀, fun h _ => h⟩

theorem not_validates_box_iff (M : PreferenceModel Var W) (β : Formula Var) :
    ¬M.Validates (.box β) ↔ ∃ w : W, ¬M.Sat w β := by
  rw [validates_box_iff, Validates, not_forall]

theorem not_validates_ob_iff (M : PreferenceModel Var W) (γ α : Formula Var) :
    ¬M.Validates (.ob γ α) ↔ ∃ w : W, w ∈ M.maximalSet (M.truthSet α) ∧ ¬M.Sat w γ := by
  rw [validates_ob_iff, Set.not_subset]
  rfl

theorem sat_bigOr1_iff (M : PreferenceModel Var W) (w : W) (a : Formula Var)
    (l : List (Formula Var)) :
    M.Sat w (Formula.bigOr1 a l) ↔ M.Sat w a ∨ ∃ b ∈ l, M.Sat w b := by
  induction l generalizing a with
  | nil => simp [Formula.bigOr1]
  | cons b l ih =>
    simp only [Formula.bigOr1, sat_or, ih, List.mem_cons, exists_eq_or_imp]

/-- Every finite nonempty set of formulas has a single formula whose truth set is the union
of their truth sets. -/
theorem exists_formula_truthSet_biUnion (M : PreferenceModel Var W)
    {A : Finset (Formula Var)} (hA : A.Nonempty) :
    ∃ ψ : Formula Var, M.truthSet ψ = ⋃ α ∈ A, M.truthSet α := by
  classical
  cases hl : A.toList with
  | nil =>
    obtain ⟨a, ha⟩ := hA
    have : a ∈ A.toList := Finset.mem_toList.mpr ha
    rw [hl] at this
    cases this
  | cons a l =>
    refine ⟨Formula.bigOr1 a l, ?_⟩
    ext w
    change M.Sat w (Formula.bigOr1 a l) ↔ w ∈ ⋃ α ∈ A, M.truthSet α
    rw [sat_bigOr1_iff, Set.mem_iUnion₂]
    constructor
    · rintro (ha | ⟨b, hb, hwb⟩)
      · exact ⟨a, Finset.mem_toList.mp (hl ▸ List.mem_cons_self), ha⟩
      · exact ⟨b, Finset.mem_toList.mp (hl ▸ List.mem_cons_of_mem a hb), hwb⟩
    · rintro ⟨α, hα, hwα⟩
      have hmem : α ∈ a :: l := hl ▸ Finset.mem_toList.mpr hα
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · exact Or.inl hwα
      · exact Or.inr ⟨α, hmem', hwα⟩

/-- Truth of `φ` depends only on the valuation of variables occurring in `φ`. -/
theorem sat_congr_val [DecidableEq Var] {M₁ M₂ : PreferenceModel Var W}
    (hpref : M₁.pref = M₂.pref) {φ : Formula Var}
    (hval : ∀ x ∈ φ.vars, M₁.val x = M₂.val x) :
    ∀ w : W, M₁.Sat w φ ↔ M₂.Sat w φ := by
  induction φ with
  | var x =>
    intro w
    simp [Formula.vars] at hval
    simp [sat_var, hval]
  | neg ψ ih =>
    intro w
    simp only [sat_neg, ih hval w]
  | and ψ₁ ψ₂ ih₁ ih₂ =>
    intro w
    simp only [Formula.vars, Finset.mem_union] at hval
    simp only [sat_and, ih₁ (fun x hx => hval x (Or.inl hx)) w,
      ih₂ (fun x hx => hval x (Or.inr hx)) w]
  | box β ih =>
    intro w
    simp only [sat_box_iff, Validates, ih hval]
  | ob γ α ihγ ihα =>
    intro w
    simp only [Formula.vars, Finset.mem_union] at hval
    have hγ : M₁.truthSet γ = M₂.truthSet γ :=
      Set.ext (ihγ fun x hx => hval x (Or.inl hx))
    have hα : M₁.truthSet α = M₂.truthSet α :=
      Set.ext (ihα fun x hx => hval x (Or.inr hx))
    have hmax : M₁.maximalSet = M₂.maximalSet := by
      funext U
      simp only [maximalSet, strictPref, hpref]
    simp only [sat_ob_iff, hγ, hα, hmax]

/-! ### Relational Properties and Limit Conditions -/

/-- Transitivity of the preference relation `⪰` (`main.tex:422`). -/
def IsTransitive (M : PreferenceModel Var W) : Prop :=
  ∀ w₁ w₂ w₃ : W, M.pref w₁ w₂ → M.pref w₂ w₃ → M.pref w₁ w₃

/-- Totality of the preference relation `⪰` (`main.tex:422`). -/
def IsTotal (M : PreferenceModel Var W) : Prop :=
  ∀ w₁ w₂ : W, M.pref w₁ w₂ ∨ M.pref w₂ w₁

/-- Antisymmetry of the preference relation `⪰` (`main.tex:1656`). -/
def IsAntisymmetric (M : PreferenceModel Var W) : Prop :=
  ∀ w₁ w₂ : W, M.pref w₁ w₂ → M.pref w₂ w₁ → w₁ = w₂

/-- Acyclicity of the preference relation `⪰` (`main.tex:1548-1565`). -/
def IsAcyclic (M : PreferenceModel Var W) : Prop :=
  ∀ w : W, ¬Relation.TransGen M.pref w w

/-- Acyclicity of the strict preference relation `≻` (`main.tex:1149`). -/
def IsStrictAcyclic (M : PreferenceModel Var W) : Prop :=
  ∀ w : W, ¬Relation.TransGen M.strictPref w w

/-- Limitedness of `M`: every nonempty truth set `||α||^M` has a `≻`-maximal world
(`main.tex:436-440`). -/
def IsLimited (M : PreferenceModel Var W) : Prop :=
  ∀ α : Formula Var, (M.truthSet α).Nonempty → (M.maximalSet (M.truthSet α)).Nonempty

/-- Smoothness of `M`: every world in `||α||^M` is equal to or `≻`-dominated by a
`≻`-maximal world in `||α||^M` (`main.tex:436-440`). -/
def IsSmooth (M : PreferenceModel Var W) : Prop :=
  ∀ α : Formula Var, ∀ w ∈ M.truthSet α,
    ∃ u ∈ M.maximalSet (M.truthSet α), u = w ∨ M.strictPref u w

/-- Frame-level limitedness: every nonempty subset of `W` has a `≻`-maximal element. -/
def IsFrameLimited (M : PreferenceModel Var W) : Prop :=
  ∀ U : Set W, U.Nonempty → (M.maximalSet U).Nonempty

/-- Frame-level smoothness: every element of any subset `U ⊆ W` is equal to or
`≻`-dominated by a `≻`-maximal element of `U`. -/
def IsFrameSmooth (M : PreferenceModel Var W) : Prop :=
  ∀ U : Set W, ∀ w ∈ U, ∃ u ∈ M.maximalSet U, u = w ∨ M.strictPref u w

/-- Transitivity of `⪰` implies transitivity of `≻`. -/
theorem strictPref_trans_of_isTransitive {M : PreferenceModel Var W} (ht : M.IsTransitive)
    {w₁ w₂ w₃ : W} (h₁₂ : M.strictPref w₁ w₂) (h₂₃ : M.strictPref w₂ w₃) :
    M.strictPref w₁ w₃ :=
  ⟨ht w₁ w₂ w₃ h₁₂.1 h₂₃.1, fun h₃₁ => h₁₂.2 (ht w₂ w₃ w₁ h₂₃.1 h₃₁)⟩

/-- Mixed transitivity: `w₁ ≻ w₂` and `w₂ ⪰ w₃` imply `w₁ ≻ w₃` when `⪰` is transitive. -/
theorem strictPref_of_strictPref_of_pref {M : PreferenceModel Var W} (ht : M.IsTransitive)
    {w₁ w₂ w₃ : W} (h₁₂ : M.strictPref w₁ w₂) (h₂₃ : M.pref w₂ w₃) :
    M.strictPref w₁ w₃ :=
  ⟨ht w₁ w₂ w₃ h₁₂.1 h₂₃, fun h₃₁ => h₁₂.2 (ht w₂ w₃ w₁ h₂₃ h₃₁)⟩

/-- Mixed transitivity: `w₁ ⪰ w₂` and `w₂ ≻ w₃` imply `w₁ ≻ w₃` when `⪰` is transitive. -/
theorem strictPref_of_pref_of_strictPref {M : PreferenceModel Var W} (ht : M.IsTransitive)
    {w₁ w₂ w₃ : W} (h₁₂ : M.pref w₁ w₂) (h₂₃ : M.strictPref w₂ w₃) :
    M.strictPref w₁ w₃ :=
  ⟨ht w₁ w₂ w₃ h₁₂ h₂₃.1, fun h₃₁ => h₂₃.2 (ht w₃ w₁ w₂ h₃₁ h₁₂)⟩

/-- Acyclicity of `⪰` implies acyclicity of `≻`. -/
theorem isStrictAcyclic_of_isAcyclic {M : PreferenceModel Var W} (ha : M.IsAcyclic) :
    M.IsStrictAcyclic := fun w hw =>
  ha w (Relation.TransGen.mono (fun _ _ h => h.1) _ _ hw)

/-- Smoothness implies limitedness. -/
theorem isLimited_of_isSmooth {M : PreferenceModel Var W} (hs : M.IsSmooth) :
    M.IsLimited := by
  intro α ⟨w, hw⟩
  obtain ⟨u, hu, _⟩ := hs α w hw
  exact ⟨u, hu⟩

/-- Frame-level limitedness implies model limitedness. -/
theorem isLimited_of_isFrameLimited {M : PreferenceModel Var W} (hf : M.IsFrameLimited) :
    M.IsLimited := fun α hα => hf (M.truthSet α) hα

/-- Frame-level smoothness implies model smoothness. -/
theorem isSmooth_of_isFrameSmooth {M : PreferenceModel Var W} (hf : M.IsFrameSmooth) :
    M.IsSmooth := fun α w hw => hf (M.truthSet α) w hw

/-- Lemma (`lem:acyclic_limited`, `main.tex:1147-1153`), frame-level version: if `W` is finite
and `≻` is acyclic, then every nonempty subset of `W` has a `≻`-maximal world. -/
theorem isFrameLimited_of_finite_strictAcyclic [Finite W] {M : PreferenceModel Var W}
    (hacyc : M.IsStrictAcyclic) : M.IsFrameLimited := by
  have htrans : IsTrans W (Relation.TransGen M.strictPref) :=
    ⟨fun _ _ _ => Relation.TransGen.trans⟩
  have hirrefl : Std.Irrefl (Relation.TransGen M.strictPref) := ⟨hacyc⟩
  have hwf_tc : WellFounded (Relation.TransGen M.strictPref) :=
    Finite.wellFounded_of_trans_of_irrefl (Relation.TransGen M.strictPref)
  have hwf : WellFounded M.strictPref :=
    Subrelation.wf (fun h => Relation.TransGen.single h) hwf_tc
  intro U hU
  exact ⟨hwf.min U hU, hwf.min_mem U hU, fun u hu => hwf.not_lt_min U hu⟩

/-- **Lemma (`lem:acyclic_limited`, `main.tex:1147-1153`):**
A preference model `⟨W, ⪰, V⟩` is limited if `W` is finite and `≻` is acyclic. -/
theorem isLimited_of_finite_strictAcyclic [Finite W] {M : PreferenceModel Var W}
    (hacyc : M.IsStrictAcyclic) : M.IsLimited :=
  isLimited_of_isFrameLimited (isFrameLimited_of_finite_strictAcyclic hacyc)

/-- Lemma (`lem:transitive-smooth`, `main.tex:1269-1275`), frame-level version: if `W` is
finite and `⪰` is transitive, then `M` is frame-smooth. -/
theorem isFrameSmooth_of_finite_transitive [Finite W] {M : PreferenceModel Var W}
    (htrans : M.IsTransitive) : M.IsFrameSmooth := by
  have hst : IsTrans W M.strictPref := ⟨fun _ _ _ => strictPref_trans_of_isTransitive htrans⟩
  have hsir : Std.Irrefl M.strictPref := ⟨M.strictPref_irrefl⟩
  have hwf : WellFounded M.strictPref := Finite.wellFounded_of_trans_of_irrefl M.strictPref
  intro U w hw
  let S : Set W := { u ∈ U | u = w ∨ M.strictPref u w }
  have hS : S.Nonempty := ⟨w, hw, Or.inl rfl⟩
  let m := hwf.min S hS
  have hm : m ∈ S := hwf.min_mem S hS
  refine ⟨m, ⟨hm.1, fun u hu hum => ?_⟩, hm.2⟩
  have huS : u ∈ S := by
    refine ⟨hu, Or.inr ?_⟩
    rcases hm.2 with hmw | hmw
    · exact hmw ▸ hum
    · exact strictPref_trans_of_isTransitive htrans hum hmw
  exact hwf.not_lt_min S huS hum

/-- **Lemma (`lem:transitive-smooth`, `main.tex:1269-1275`):**
A preference model `⟨W, ⪰, V⟩` is smooth if `W` is finite and `⪰` is transitive. -/
theorem isSmooth_of_finite_transitive [Finite W] {M : PreferenceModel Var W}
    (htrans : M.IsTransitive) : M.IsSmooth :=
  isSmooth_of_isFrameSmooth (isFrameSmooth_of_finite_transitive htrans)

/-! ### Satisfaction-Preserving Model Transformations -/

/-- Remove all reflexive loops from `M.pref`: `w₁ ⪰' w₂ ↔ w₁ ≠ w₂ ∧ w₁ ⪰ w₂`
(`main.tex:1572,1656`). -/
def toIrrefl (M : PreferenceModel Var W) : PreferenceModel Var W where
  pref w₁ w₂ := w₁ ≠ w₂ ∧ M.pref w₁ w₂
  val := M.val
  nonempty := M.nonempty

/-- Add all reflexive loops to `M.pref`: `w₁ ⪰' w₂ ↔ w₁ = w₂ ∨ w₁ ⪰ w₂`
(`main.tex:1656`). -/
def toRefl (M : PreferenceModel Var W) : PreferenceModel Var W where
  pref w₁ w₂ := w₁ = w₂ ∨ M.pref w₁ w₂
  val := M.val
  nonempty := M.nonempty

/-- Removing reflexive loops preserves `≻`. -/
theorem strictPref_toIrrefl (M : PreferenceModel Var W) (w₁ w₂ : W) :
    M.toIrrefl.strictPref w₁ w₂ ↔ M.strictPref w₁ w₂ := by
  simp only [strictPref, toIrrefl]
  constructor
  · rintro ⟨⟨hne, h12⟩, h21⟩
    exact ⟨h12, fun h => h21 ⟨hne.symm, h⟩⟩
  · rintro ⟨h12, h21⟩
    have hne : w₁ ≠ w₂ := fun heq => h21 (heq ▸ h12)
    exact ⟨⟨hne, h12⟩, fun h => h21 h.2⟩

/-- Adding reflexive loops preserves `≻`. -/
theorem strictPref_toRefl (M : PreferenceModel Var W) (w₁ w₂ : W) :
    M.toRefl.strictPref w₁ w₂ ↔ M.strictPref w₁ w₂ := by
  simp only [strictPref, toRefl]
  constructor
  · rintro ⟨h12 | h12, h21⟩
    · exact absurd (Or.inl h12.symm) h21
    · exact ⟨h12, fun h => h21 (Or.inr h)⟩
  · rintro ⟨h12, h21⟩
    have hne : w₂ ≠ w₁ := fun heq => h21 (heq ▸ h12)
    refine ⟨Or.inr h12, ?_⟩
    rintro (h | h)
    · exact hne h
    · exact h21 h

/-- Two models on the same worlds with the same valuation and strict preference have the same
truth sets for every formula. -/
theorem truthSet_eq_of_strictPref_eq {M₁ M₂ : PreferenceModel Var W}
    (hval : M₁.val = M₂.val)
    (hstrict : ∀ w₁ w₂, M₁.strictPref w₁ w₂ ↔ M₂.strictPref w₁ w₂)
    (φ : Formula Var) : M₁.truthSet φ = M₂.truthSet φ := by
  induction φ with
  | var x => simp [truthSet, hval]
  | neg ψ ih => simp [truthSet, ih]
  | and ψ₁ ψ₂ ih₁ ih₂ => simp [truthSet, ih₁, ih₂]
  | box β ih => simp [truthSet, ih]
  | ob γ α ihγ ihα =>
    have hmax : ∀ U, M₁.maximalSet U = M₂.maximalSet U := fun U => by
      ext v
      simp only [maximalSet, Set.mem_ofPred_eq, hstrict]
    simp only [truthSet, ihγ, ihα, hmax]

/-- Removing reflexive loops preserves all truth sets. -/
theorem truthSet_toIrrefl (M : PreferenceModel Var W) (φ : Formula Var) :
    M.toIrrefl.truthSet φ = M.truthSet φ :=
  truthSet_eq_of_strictPref_eq (M₁ := M.toIrrefl) (M₂ := M) rfl (strictPref_toIrrefl M) φ

/-- Adding reflexive loops preserves all truth sets. -/
theorem truthSet_toRefl (M : PreferenceModel Var W) (φ : Formula Var) :
    M.toRefl.truthSet φ = M.truthSet φ :=
  truthSet_eq_of_strictPref_eq (M₁ := M.toRefl) (M₂ := M) rfl (strictPref_toRefl M) φ

/-- If `M` is antisymmetric and `≻` is acyclic, then `M.toIrrefl` has acyclic `⪰`. -/
theorem isAcyclic_toIrrefl_of_antisymm_strictAcyclic {M : PreferenceModel Var W}
    (hanti : M.IsAntisymmetric) (hsa : M.IsStrictAcyclic) : M.toIrrefl.IsAcyclic := by
  have hsub : ∀ a b, M.toIrrefl.pref a b → M.strictPref a b := by
    intro a b ⟨hne, hab⟩
    exact ⟨hab, fun hba => hne (hanti a b hab hba)⟩
  intro w hw
  exact hsa w (Relation.TransGen.mono hsub _ _ hw)

/-- Pull back a preference model along a function `f : W' → W` (used for universe lifting,
isomorphisms, and finite-model padding via surjections). -/
def pullback {W' : Type w} [Nonempty W'] (M : PreferenceModel Var W) (f : W' → W) :
    PreferenceModel Var W' where
  pref w₁ w₂ := M.pref (f w₁) (f w₂)
  val x := f ⁻¹' M.val x
  nonempty := ‹Nonempty W'›

/-- Pullback preference relation equals the original preference on images. -/
theorem pullback_pref_iff {W' : Type w} [Nonempty W'] (M : PreferenceModel Var W)
    (f : W' → W) (w₁ w₂ : W') :
    (M.pullback f).pref w₁ w₂ ↔ M.pref (f w₁) (f w₂) := Iff.rfl

/-- Pullback preserves and reflects strict preference. -/
theorem strictPref_pullback {W' : Type w} [Nonempty W'] (M : PreferenceModel Var W)
    (f : W' → W) (w₁ w₂ : W') :
    (M.pullback f).strictPref w₁ w₂ ↔ M.strictPref (f w₁) (f w₂) := Iff.rfl

/-- Pullback along a surjection `f : W' → W` preserves and reflects satisfaction of every
formula. -/
theorem sat_pullback_iff {W' : Type w} [Nonempty W'] (M : PreferenceModel Var W)
    {f : W' → W} (hf : Function.Surjective f) (φ : Formula Var) :
    ∀ w' : W', (M.pullback f).Sat w' φ ↔ M.Sat (f w') φ := by
  induction φ with
  | var x => intro w'; rfl
  | neg ψ ih => intro w'; simp only [sat_neg, ih]
  | and ψ₁ ψ₂ ih₁ ih₂ => intro w'; simp only [sat_and, ih₁, ih₂]
  | box β ih =>
    intro w'
    simp only [sat_box_iff, Validates]
    constructor
    · intro h u
      obtain ⟨u', rfl⟩ := hf u
      exact (ih u').mp (h u')
    · intro h u'
      exact (ih u').mpr (h (f u'))
  | ob γ α ihγ ihα =>
    intro w'
    simp only [sat_ob_iff, Set.subset_def]
    constructor
    · intro h u hu
      obtain ⟨u', rfl⟩ := hf u
      have hu' : u' ∈ (M.pullback f).maximalSet ((M.pullback f).truthSet α) := by
        refine ⟨(ihα u').mpr hu.1, fun v' hv' hv'u' => ?_⟩
        exact hu.2 (f v') ((ihα v').mp hv') hv'u'
      exact (ihγ u').mp (h u' hu')
    · intro h u' hu'
      have hu : f u' ∈ M.maximalSet (M.truthSet α) := by
        refine ⟨(ihα u').mp hu'.1, fun v hv hvu => ?_⟩
        obtain ⟨v', rfl⟩ := hf v
        exact hu'.2 v' ((ihα v').mpr hv) hvu
      exact (ihγ u').mpr (h (f u') hu)

/-- Pullback along a surjection preserves validity. -/
theorem validates_pullback_iff {W' : Type w} [Nonempty W'] (M : PreferenceModel Var W)
    {f : W' → W} (hf : Function.Surjective f) (φ : Formula Var) :
    (M.pullback f).Validates φ ↔ M.Validates φ := by
  constructor
  · intro h w
    obtain ⟨w', rfl⟩ := hf w
    exact (sat_pullback_iff M hf φ w').mp (h w')
  · intro h w'
    exact (sat_pullback_iff M hf φ w').mpr (h (f w'))

/-- Pullback preserves transitivity. -/
theorem isTransitive_pullback {W' : Type w} [Nonempty W'] {M : PreferenceModel Var W}
    (f : W' → W) (ht : M.IsTransitive) : (M.pullback f).IsTransitive :=
  fun _ _ _ h₁ h₂ => ht _ _ _ h₁ h₂

/-- Pullback preserves totality. -/
theorem isTotal_pullback {W' : Type w} [Nonempty W'] {M : PreferenceModel Var W}
    (f : W' → W) (ht : M.IsTotal) : (M.pullback f).IsTotal :=
  fun _ _ => ht _ _

/-- Pullback preserves acyclicity of `⪰`. -/
theorem isAcyclic_pullback {W' : Type w} [Nonempty W'] {M : PreferenceModel Var W}
    (f : W' → W) (ha : M.IsAcyclic) : (M.pullback f).IsAcyclic := by
  intro w' hw'
  have hlift : ∀ a b, Relation.TransGen (M.pullback f).pref a b →
      Relation.TransGen M.pref (f a) (f b) := by
    intro a b h
    induction h with
    | single hab => exact Relation.TransGen.single hab
    | tail _ hbc ih => exact Relation.TransGen.tail ih hbc
  exact ha (f w') (hlift w' w' hw')

/-- Pullback along a surjection preserves limitedness. -/
theorem isLimited_pullback {W' : Type w} [Nonempty W'] {M : PreferenceModel Var W}
    {f : W' → W} (hf : Function.Surjective f) (hl : M.IsLimited) :
    (M.pullback f).IsLimited := by
  intro α ⟨w', hw'⟩
  obtain ⟨u, hu⟩ := hl α ⟨f w', (sat_pullback_iff M hf α w').mp hw'⟩
  obtain ⟨u', rfl⟩ := hf u
  refine ⟨u', (sat_pullback_iff M hf α u').mpr hu.1, fun v' hv' hv'u' => ?_⟩
  exact hu.2 (f v') ((sat_pullback_iff M hf α v').mp hv') hv'u'

/-- Pullback along a surjection preserves smoothness. -/
theorem isSmooth_pullback {W' : Type w} [Nonempty W'] {M : PreferenceModel Var W}
    {f : W' → W} (hf : Function.Surjective f) (hs : M.IsSmooth) :
    (M.pullback f).IsSmooth := by
  intro α w' hw'
  obtain ⟨u, hu, hrel⟩ := hs α (f w') ((sat_pullback_iff M hf α w').mp hw')
  rcases hrel with heq | hlt
  · refine ⟨w', ⟨hw', fun v' hv' hv'w' => ?_⟩, Or.inl rfl⟩
    exact hu.2 (f v') ((sat_pullback_iff M hf α v').mp hv') (heq ▸ hv'w')
  · obtain ⟨u', rfl⟩ := hf u
    refine ⟨u', ⟨(sat_pullback_iff M hf α u').mpr hu.1, fun v' hv' hv'u' => ?_⟩, Or.inr hlt⟩
    exact hu.2 (f v') ((sat_pullback_iff M hf α v').mp hv') hv'u'

end PreferenceModel

/-! ### Åqvist's Four Logics (`tab:initial_taxonomy` and `tab:finite_model_taxonomy`) -/

/-- The four Åqvist dyadic deontic logics: **E**, **F**, **F+(CM)**, and **G**
(`main.tex:442-461`). -/
inductive Logic : Type where
  /-- System **E**: arbitrary preference models. -/
  | E
  /-- System **F**: limited preference models. -/
  | F
  /-- System **F+(CM)**: smooth transitive preference models. -/
  | FCM
  /-- System **G**: smooth, transitive, and total preference models. -/
  | G
  deriving DecidableEq, Inhabited

/-- Initial preference-model conditions characterizing each Åqvist logic (`tab:initial_taxonomy`,
`main.tex:442-461`). -/
def PreferenceModel.SatisfiesLogic {Var : Type u} {W : Type v}
    (M : PreferenceModel Var W) : Logic → Prop
  | .E => True
  | .F => M.IsLimited
  | .FCM => M.IsSmooth ∧ M.IsTransitive
  | .G => M.IsSmooth ∧ M.IsTransitive ∧ M.IsTotal

/-- Finite-model frame conditions characterizing each Åqvist logic (`tab:finite_model_taxonomy`,
`main.tex:1545-1565`). -/
def PreferenceModel.SatisfiesFiniteFrame {Var : Type u} {W : Type v}
    (M : PreferenceModel Var W) : Logic → Prop
  | .E => True
  | .F => M.IsAcyclic
  | .FCM => M.IsTransitive
  | .G => M.IsTransitive ∧ M.IsTotal

theorem PreferenceModel.satisfiesLogic_E {Var : Type u} {W : Type v}
    (M : PreferenceModel Var W) : M.SatisfiesLogic .E ↔ True := Iff.rfl

theorem PreferenceModel.satisfiesLogic_F {Var : Type u} {W : Type v}
    (M : PreferenceModel Var W) : M.SatisfiesLogic .F ↔ M.IsLimited := Iff.rfl

theorem PreferenceModel.satisfiesLogic_FCM {Var : Type u} {W : Type v}
    (M : PreferenceModel Var W) : M.SatisfiesLogic .FCM ↔ M.IsSmooth ∧ M.IsTransitive := Iff.rfl

theorem PreferenceModel.satisfiesLogic_G {Var : Type u} {W : Type v}
    (M : PreferenceModel Var W) :
    M.SatisfiesLogic .G ↔ M.IsSmooth ∧ M.IsTransitive ∧ M.IsTotal := Iff.rfl

theorem PreferenceModel.satisfiesFiniteFrame_E {Var : Type u} {W : Type v}
    (M : PreferenceModel Var W) : M.SatisfiesFiniteFrame .E ↔ True := Iff.rfl

theorem PreferenceModel.satisfiesFiniteFrame_F {Var : Type u} {W : Type v}
    (M : PreferenceModel Var W) : M.SatisfiesFiniteFrame .F ↔ M.IsAcyclic := Iff.rfl

theorem PreferenceModel.satisfiesFiniteFrame_FCM {Var : Type u} {W : Type v}
    (M : PreferenceModel Var W) : M.SatisfiesFiniteFrame .FCM ↔ M.IsTransitive := Iff.rfl

theorem PreferenceModel.satisfiesFiniteFrame_G {Var : Type u} {W : Type v}
    (M : PreferenceModel Var W) :
    M.SatisfiesFiniteFrame .G ↔ M.IsTransitive ∧ M.IsTotal := Iff.rfl

theorem PreferenceModel.isTransitive_iff {Var : Type u} {W : Type v}
    (M : PreferenceModel Var W) :
    M.IsTransitive ↔ ∀ w₁ w₂ w₃ : W, M.pref w₁ w₂ → M.pref w₂ w₃ → M.pref w₁ w₃ := Iff.rfl

theorem PreferenceModel.isTotal_iff {Var : Type u} {W : Type v}
    (M : PreferenceModel Var W) :
    M.IsTotal ↔ ∀ w₁ w₂ : W, M.pref w₁ w₂ ∨ M.pref w₂ w₁ := Iff.rfl

theorem PreferenceModel.isAntisymmetric_iff {Var : Type u} {W : Type v}
    (M : PreferenceModel Var W) :
    M.IsAntisymmetric ↔ ∀ w₁ w₂ : W, M.pref w₁ w₂ → M.pref w₂ w₁ → w₁ = w₂ := Iff.rfl

theorem PreferenceModel.isAcyclic_iff {Var : Type u} {W : Type v}
    (M : PreferenceModel Var W) :
    M.IsAcyclic ↔ ∀ w : W, ¬Relation.TransGen M.pref w w := Iff.rfl

theorem PreferenceModel.isStrictAcyclic_iff {Var : Type u} {W : Type v}
    (M : PreferenceModel Var W) :
    M.IsStrictAcyclic ↔ ∀ w : W, ¬Relation.TransGen M.strictPref w w := Iff.rfl

theorem PreferenceModel.isLimited_iff {Var : Type u} {W : Type v}
    (M : PreferenceModel Var W) :
    M.IsLimited ↔ ∀ α : Formula Var, (M.truthSet α).Nonempty →
      (M.maximalSet (M.truthSet α)).Nonempty := Iff.rfl

theorem PreferenceModel.isSmooth_iff {Var : Type u} {W : Type v}
    (M : PreferenceModel Var W) :
    M.IsSmooth ↔ ∀ α : Formula Var, ∀ w ∈ M.truthSet α,
      ∃ u ∈ M.maximalSet (M.truthSet α), u = w ∨ M.strictPref u w := Iff.rfl

theorem PreferenceModel.toIrrefl_pref_iff {Var : Type u} {W : Type v}
    (M : PreferenceModel Var W) {w₁ w₂ : W} :
    M.toIrrefl.pref w₁ w₂ ↔ w₁ ≠ w₂ ∧ M.pref w₁ w₂ := Iff.rfl

theorem PreferenceModel.toRefl_pref_iff {Var : Type u} {W : Type v}
    (M : PreferenceModel Var W) {w₁ w₂ : W} :
    M.toRefl.pref w₁ w₂ ↔ w₁ = w₂ ∨ M.pref w₁ w₂ := Iff.rfl

theorem PreferenceModel.validates_toIrrefl_iff {Var : Type u} {W : Type v}
    (M : PreferenceModel Var W) (φ : Formula Var) :
    M.toIrrefl.Validates φ ↔ M.Validates φ := by
  simp only [validates_iff_truthSet_eq_univ, truthSet_toIrrefl]

theorem PreferenceModel.validates_toRefl_iff {Var : Type u} {W : Type v}
    (M : PreferenceModel Var W) (φ : Formula Var) :
    M.toRefl.Validates φ ↔ M.Validates φ := by
  simp only [validates_iff_truthSet_eq_univ, truthSet_toRefl]

/-- Every finite model satisfying the finite-frame condition of `L` (Fig. 3) satisfies the
initial model condition of `L` (Fig. 1). -/
theorem PreferenceModel.satisfiesLogic_of_finite_frame {Var : Type u} {W : Type v} [Finite W]
    {M : PreferenceModel Var W} {L : Logic} (h : M.SatisfiesFiniteFrame L) :
    M.SatisfiesLogic L := by
  cases L with
  | E => trivial
  | F => exact isLimited_of_finite_strictAcyclic (isStrictAcyclic_of_isAcyclic h)
  | FCM => exact ⟨isSmooth_of_finite_transitive h, h⟩
  | G => exact ⟨isSmooth_of_finite_transitive h.1, h.1, h.2⟩

/-- Pullback along a surjection preserves `SatisfiesLogic L`. -/
theorem PreferenceModel.satisfiesLogic_pullback {Var : Type u} {W : Type v} {W' : Type w}
    [Nonempty W'] {M : PreferenceModel Var W} {f : W' → W} (hf : Function.Surjective f)
    {L : Logic} (h : M.SatisfiesLogic L) : (M.pullback f).SatisfiesLogic L := by
  cases L with
  | E => trivial
  | F => exact isLimited_pullback hf h
  | FCM => exact ⟨isSmooth_pullback hf h.1, isTransitive_pullback f h.2⟩
  | G => exact ⟨isSmooth_pullback hf h.1, isTransitive_pullback f h.2.1, isTotal_pullback f h.2.2⟩

/-- Pullback preserves `SatisfiesFiniteFrame L`. -/
theorem PreferenceModel.satisfiesFiniteFrame_pullback {Var : Type u} {W : Type v} {W' : Type w}
    [Nonempty W'] {M : PreferenceModel Var W} (f : W' → W)
    {L : Logic} (h : M.SatisfiesFiniteFrame L) : (M.pullback f).SatisfiesFiniteFrame L := by
  cases L with
  | E => trivial
  | F => exact isAcyclic_pullback f h
  | FCM => exact isTransitive_pullback f h
  | G => exact ⟨isTransitive_pullback f h.1, isTotal_pullback f h.2⟩

/-- A formula `φ` is valid in (i.e. a theorem of) Åqvist's logic `L` (over models in universe `v`)
iff every `L`-model validates `φ` (`main.tex:465-467`). Universe independence across `v` is proved
in `Applications.lean`. -/
def IsValidIn {Var : Type u} (L : Logic) (φ : Formula Var) : Prop :=
  ∀ (W : Type v) (M : PreferenceModel Var W), M.SatisfiesLogic L → M.Validates φ

/-- `M` is an `L`-countermodel for `φ` iff `M` satisfies the model conditions of `L` and does
not validate `φ` (`main.tex:555`). -/
def IsCountermodel {Var : Type u} {W : Type v} (L : Logic) (φ : Formula Var)
    (M : PreferenceModel Var W) : Prop :=
  M.SatisfiesLogic L ∧ ¬M.Validates φ

theorem isValidIn_iff {Var : Type u} (L : Logic) (φ : Formula Var) :
    IsValidIn.{u, v} L φ ↔
      ∀ (W : Type v) (M : PreferenceModel Var W), M.SatisfiesLogic L → M.Validates φ := Iff.rfl

theorem isCountermodel_iff {Var : Type u} {W : Type v} (L : Logic) (φ : Formula Var)
    (M : PreferenceModel Var W) :
    IsCountermodel L φ M ↔ M.SatisfiesLogic L ∧ ¬M.Validates φ := Iff.rfl

end Papers.arxiv_2404_18205
