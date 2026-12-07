module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timo Eckhardt, David J. Pym,
   "Base-extension Semantics for Modal Logic", arXiv:2401.13597 (v2),
   https://arxiv.org/abs/2401.13597. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Logic.NonClassical.KripkeSemantics
public import PaperLib.Logic.ProofTheory.SequentCalculus.Defs

import Mathlib.Tactic.Push

/-!
# Modal and Kripke Formula Languages, Relational Models, and Translation Bridges

Formalization of the propositional-to-modal syntactic embedding, variable occurrence support and
valuation coincidence lemmas, the six-connective Kripke formula language (`var`, `bot`, `neg`,
`imp`, `box`, `dia`), relational Kripke frames and models, classical modal duality, and
satisfaction-preserving translations between `KripkeFormula` and `UnimodalFormula` from Section 3
and Section 4 of `arXiv:2401.13597v2`.

## Main declarations

- `Papers.arxiv_2401_13597.propToModal`, `Papers.arxiv_2401_13597.propToModal_injective`:
  faithful syntactic embedding of classical propositional formulas `PropForm At` into
  `UnimodalFormula At`.
- `Papers.arxiv_2401_13597.formulaVars`, `Papers.arxiv_2401_13597.OccursIn`,
  `Papers.arxiv_2401_13597.finite_setOf_occursIn`,
  `Papers.arxiv_2401_13597.infinite_setOf_not_occursIn`,
  `Papers.arxiv_2401_13597.satisfies_congr_occursIn`: atomic occurrence support, finiteness,
  fresh-atom availability over infinite atom types, and valuation coincidence invariance.
- `Papers.arxiv_2401_13597.KripkeFormula`, `Papers.arxiv_2401_13597.KripkeFrame`,
  `Papers.arxiv_2401_13597.KripkeModel`, `Papers.arxiv_2401_13597.KripkeFormula.Satisfies`,
  `Papers.arxiv_2401_13597.KripkeFormula.toUnimodal`,
  `Papers.arxiv_2401_13597.toKripkeFormula`: six-connective Kripke grammar, relational frames and
  models, and bidirectional satisfaction-preserving translations with `UnimodalFormula`.

## Source correspondence

Corresponds to `modalPTS.tex` (`arXiv:2401.13597v2`):

- Section 3 (`\label{sec:Kripke}`, lines 279–371) and Section 4 (Definition 10, line 428):
  - `\label{def:KripkeLanguage}` (Definition 5, lines 284–290) and Definition 10 (line 428):
    `KripkeFormula`, `UnimodalFormula` (re-used from
    `PaperLib.Logic.NonClassical.KripkeSemantics`), `propToModal`, `toKripkeFormula`,
    `KripkeFormula.toUnimodal`, `formulaVars`, `OccursIn`.
  - Definition 6 (lines 296–298): `KripkeFrame`, `KripkeModel`.
  - `\label{KripkeValidity}` (Definition 8, lines 332–368) and duality (lines 370–371):
    `KripkeFormula.Satisfies`, `KripkeFormula.satisfies_dia_iff_neg_box_neg`,
    `KripkeFormula.satisfies_box_iff_neg_dia_neg`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_13597

universe u w

/-! ### Propositional-to-modal embedding and variable occurrence support -/

/-- Embeds a classical propositional formula `PropForm At` into `UnimodalFormula At`. -/
def propToModal {At : Type u} : PropForm At → UnimodalFormula At
  | .var p => .var p
  | .bot => .bot
  | .imp φ ψ => .imp (propToModal φ) (propToModal ψ)

/-- Definitional case-split equation for `propToModal`. -/
lemma propToModal_def {At : Type u} (φ : PropForm At) :
    propToModal φ = match φ with
      | .var p => .var p
      | .bot => .bot
      | .imp ψ χ => .imp (propToModal ψ) (propToModal χ) := by
  cases φ <;> rfl

/-- `propToModal` maps atomic variables to modal atomic variables. -/
@[simp, grind =]
lemma propToModal_var {At : Type u} (p : At) :
    propToModal (.var p : PropForm At) = .var p := rfl

/-- `propToModal` maps falsum to modal falsum. -/
@[simp, grind =]
lemma propToModal_bot {At : Type u} :
    propToModal (.bot : PropForm At) = .bot := rfl

/-- `propToModal` commutes with material implication. -/
@[simp, grind =]
lemma propToModal_imp {At : Type u} (φ ψ : PropForm At) :
    propToModal (φ.imp ψ) = (propToModal φ).imp (propToModal ψ) := rfl

/-- `propToModal` commutes with defined negation `φ ↦ φ → ⊥`. -/
@[simp, grind =]
lemma propToModal_neg {At : Type u} (φ : PropForm At) :
    propToModal φ.neg = (propToModal φ).neg := rfl

/-- The syntactic embedding `propToModal` is injective. -/
theorem propToModal_injective {At : Type u} : Function.Injective (propToModal (At := At)) := by
  intro φ ψ h
  induction φ generalizing ψ with
  | var p =>
    cases ψ with
    | var q =>
      simp only [propToModal_var, UnimodalFormula.var.injEq] at h
      exact congrArg PropForm.var h
    | bot => simp only [propToModal_var, propToModal_bot, reduceCtorEq] at h
    | imp _ _ => simp only [propToModal_var, propToModal_imp, reduceCtorEq] at h
  | bot =>
    cases ψ with
    | var _ => simp only [propToModal_bot, propToModal_var, reduceCtorEq] at h
    | bot => rfl
    | imp _ _ => simp only [propToModal_bot, propToModal_imp, reduceCtorEq] at h
  | imp φ₁ φ₂ ih₁ ih₂ =>
    cases ψ with
    | var _ => simp only [propToModal_imp, propToModal_var, reduceCtorEq] at h
    | bot => simp only [propToModal_imp, propToModal_bot, reduceCtorEq] at h
    | imp ψ₁ ψ₂ =>
      simp only [propToModal_imp, UnimodalFormula.imp.injEq] at h
      exact congrArg₂ PropForm.imp (ih₁ h.1) (ih₂ h.2)

/-- Equality of embedded propositional formulas is equivalent to equality in `PropForm At`. -/
@[simp, grind =]
lemma propToModal_inj {At : Type u} {φ ψ : PropForm At} :
    propToModal φ = propToModal ψ ↔ φ = ψ :=
  propToModal_injective.eq_iff

/-- Finite set of propositional atoms occurring in a modal formula when `At` has decidable
equality. -/
def formulaVars {At : Type u} [DecidableEq At] : UnimodalFormula At → Finset At
  | .var p => {p}
  | .bot => ∅
  | .imp φ ψ => formulaVars φ ∪ formulaVars ψ
  | .box φ => formulaVars φ

/-- Definitional case-split equation for `formulaVars`. -/
lemma formulaVars_def {At : Type u} [DecidableEq At] (φ : UnimodalFormula At) :
    formulaVars φ = match φ with
      | .var p => {p}
      | .bot => ∅
      | .imp ψ χ => formulaVars ψ ∪ formulaVars χ
      | .box ψ => formulaVars ψ := by
  cases φ <;> rfl

/-- Variable finset of an atomic modal formula. -/
@[simp, grind =]
lemma formulaVars_var {At : Type u} [DecidableEq At] (p : At) :
    formulaVars (.var p : UnimodalFormula At) = {p} := rfl

/-- Variable finset of modal falsum `bot` is empty. -/
@[simp, grind =]
lemma formulaVars_bot {At : Type u} [DecidableEq At] :
    formulaVars (.bot : UnimodalFormula At) = ∅ := rfl

/-- Variable finset of a modal implication is the union of constituent variable finsets. -/
@[simp, grind =]
lemma formulaVars_imp {At : Type u} [DecidableEq At] (φ ψ : UnimodalFormula At) :
    formulaVars (φ.imp ψ) = formulaVars φ ∪ formulaVars ψ := rfl

/-- Variable finset of a necessitated formula `box φ` equals `formulaVars φ`. -/
@[simp, grind =]
lemma formulaVars_box {At : Type u} [DecidableEq At] (φ : UnimodalFormula At) :
    formulaVars φ.box = formulaVars φ := rfl

/-- Variable finset of derived negation `φ.neg` equals `formulaVars φ`. -/
@[simp, grind =]
lemma formulaVars_neg {At : Type u} [DecidableEq At] (φ : UnimodalFormula At) :
    formulaVars φ.neg = formulaVars φ := by
  simp [UnimodalFormula.neg_def]

/-- Variable finset of derived possibility `φ.diamond` equals `formulaVars φ`. -/
@[simp, grind =]
lemma formulaVars_diamond {At : Type u} [DecidableEq At] (φ : UnimodalFormula At) :
    formulaVars φ.diamond = formulaVars φ := by
  simp [UnimodalFormula.diamond_def]

/-- Decidability-free predicate asserting that atom `a` occurs syntactically in `φ`. -/
def OccursIn {At : Type u} (a : At) : UnimodalFormula At → Prop
  | .var p => a = p
  | .bot => False
  | .imp φ ψ => OccursIn a φ ∨ OccursIn a ψ
  | .box φ => OccursIn a φ

/-- Definitional case-split equation for `OccursIn`. -/
lemma occursIn_def {At : Type u} (a : At) (φ : UnimodalFormula At) :
    OccursIn a φ = match φ with
      | .var p => a = p
      | .bot => False
      | .imp ψ χ => OccursIn a ψ ∨ OccursIn a χ
      | .box ψ => OccursIn a ψ := by
  cases φ <;> rfl

/-- Atom occurrence in a propositional variable `var p`. -/
@[simp, grind =]
lemma occursIn_var {At : Type u} (a p : At) :
    OccursIn a (.var p : UnimodalFormula At) ↔ a = p := Iff.rfl

/-- No atom occurs in falsum `bot`. -/
@[simp]
lemma occursIn_bot {At : Type u} (a : At) :
    ¬ OccursIn a (.bot : UnimodalFormula At) := id

/-- Atom occurrence in an implication `φ.imp ψ`. -/
@[simp, grind =]
lemma occursIn_imp {At : Type u} (a : At) (φ ψ : UnimodalFormula At) :
    OccursIn a (φ.imp ψ) ↔ OccursIn a φ ∨ OccursIn a ψ := Iff.rfl

/-- Atom occurrence in `φ.box` coincides with occurrence in `φ`. -/
@[simp, grind =]
lemma occursIn_box {At : Type u} (a : At) (φ : UnimodalFormula At) :
    OccursIn a φ.box ↔ OccursIn a φ := Iff.rfl

/-- Atom occurrence in `φ.neg` coincides with occurrence in `φ`. -/
@[simp, grind =]
lemma occursIn_neg {At : Type u} (a : At) (φ : UnimodalFormula At) :
    OccursIn a φ.neg ↔ OccursIn a φ := by
  simp [UnimodalFormula.neg_def]

/-- Atom occurrence in `φ.diamond` coincides with occurrence in `φ`. -/
@[simp, grind =]
lemma occursIn_diamond {At : Type u} (a : At) (φ : UnimodalFormula At) :
    OccursIn a φ.diamond ↔ OccursIn a φ := by
  simp [UnimodalFormula.diamond_def]

/-- Membership in `formulaVars φ` coincides with `OccursIn a φ`. -/
@[simp, grind =]
lemma mem_formulaVars_iff {At : Type u} [DecidableEq At] {a : At} {φ : UnimodalFormula At} :
    a ∈ formulaVars φ ↔ OccursIn a φ := by
  induction φ <;> simp [*]

/-- Occurrence in `propToModal φ` coincides with membership in `PropForm.varSet`. -/
@[simp, grind =]
lemma occursIn_propToModal {At : Type u} {a : At} {φ : PropForm At} :
    OccursIn a (propToModal φ) ↔ a ∈ φ.varSet := by
  induction φ <;> simp [*]

/-- Every modal formula contains only finitely many propositional atoms. -/
theorem finite_setOf_occursIn {At : Type u} (φ : UnimodalFormula At) :
    {a : At | OccursIn a φ}.Finite := by
  induction φ with
  | var p => exact Set.finite_singleton p
  | bot => exact Set.finite_empty
  | imp _ _ ih₁ ih₂ => exact ih₁.union ih₂
  | box _ ih => exact ih

/-- Over an infinite atom type `At`, infinitely many atoms do not occur in `φ`. -/
theorem infinite_setOf_not_occursIn {At : Type u} [Infinite At] (φ : UnimodalFormula At) :
    {a : At | ¬ OccursIn a φ}.Infinite := by
  have h : {a : At | ¬ OccursIn a φ} = Set.univ \ {a : At | OccursIn a φ} := by ext; simp
  rw [h]
  exact Set.Infinite.sdiff Set.infinite_univ (finite_setOf_occursIn φ)

/-- Coincidence lemma for modal satisfaction: Kripke satisfaction of `φ` depends only on the
valuations assigned to atoms occurring in `φ`. -/
theorem satisfies_congr_occursIn {At : Type u} {W : Type w} {R : W → W → Prop}
    {V₁ V₂ : At → Set W} {φ : UnimodalFormula At}
    (hV : ∀ p : At, OccursIn p φ → V₁ p = V₂ p) (w : W) :
    UnimodalFormula.satisfies R V₁ w φ ↔ UnimodalFormula.satisfies R V₂ w φ := by
  induction φ generalizing w with
  | var p => simp [hV p rfl]
  | bot => simp
  | imp ψ χ ihψ ihχ =>
    simp only [UnimodalFormula.satisfies_imp]
    rw [ihψ (fun p hp ↦ hV p (Or.inl hp)) w, ihχ (fun p hp ↦ hV p (Or.inr hp)) w]
  | box ψ ih =>
    simp only [UnimodalFormula.satisfies_box]
    exact forall₂_congr fun u _ ↦ ih hV u

/-- Pointwise-equivalence form of `satisfies_congr_occursIn`. -/
theorem satisfies_congr_occursIn_iff {At : Type u} {W : Type w} {R : W → W → Prop}
    {V₁ V₂ : At → Set W} {φ : UnimodalFormula At}
    (hV : ∀ p : At, OccursIn p φ → ∀ u : W, u ∈ V₁ p ↔ u ∈ V₂ p) (w : W) :
    UnimodalFormula.satisfies R V₁ w φ ↔ UnimodalFormula.satisfies R V₂ w φ :=
  satisfies_congr_occursIn (fun p hp ↦ Set.ext (hV p hp)) w

/-- For embedded propositional formulas `propToModal φ`, Kripke satisfaction at `w` depends only
on single-world agreement at `w` for atoms occurring in `φ`. -/
theorem satisfies_propToModal_congr {At : Type u} {W : Type w} {R : W → W → Prop}
    {V₁ V₂ : At → Set W} {φ : PropForm At} {w : W}
    (hV : ∀ p ∈ φ.varSet, w ∈ V₁ p ↔ w ∈ V₂ p) :
    UnimodalFormula.satisfies R V₁ w (propToModal φ) ↔
      UnimodalFormula.satisfies R V₂ w (propToModal φ) := by
  induction φ with
  | var p => exact hV p (Set.mem_singleton p)
  | bot => simp
  | imp ψ χ ihψ ihχ =>
    simp only [propToModal_imp, UnimodalFormula.satisfies_imp]
    rw [ihψ (fun p hp ↦ hV p (Set.mem_union_left _ hp)),
      ihχ (fun p hp ↦ hV p (Set.mem_union_right _ hp))]

/-! ### Six-connective Kripke language, relational models, and translation bridges -/

/-- Six-connective modal language with primitive negation `neg` and possibility `dia`. -/
inductive KripkeFormula (At : Type u) : Type u
  | var (p : At)
  | bot
  | neg (φ : KripkeFormula At)
  | imp (φ ψ : KripkeFormula At)
  | box (φ : KripkeFormula At)
  | dia (φ : KripkeFormula At)
  deriving DecidableEq

/-- `KripkeFormula At` is inhabited by falsum `KripkeFormula.bot`. -/
instance instInhabitedKripkeFormula {At : Type u} : Inhabited (KripkeFormula At) := ⟨.bot⟩

/-- Relational Kripke frame `⟨W, R⟩` consisting of a world carrier `W` and binary relation
`rel`. -/
@[ext]
structure KripkeFrame (W : Type w) : Type w where
  /-- Accessibility relation `R` between possible worlds. -/
  rel : W → W → Prop

/-- `KripkeFrame W` is inhabited by the empty accessibility relation. -/
instance instInhabitedKripkeFrame {W : Type w} : Inhabited (KripkeFrame W) :=
  ⟨⟨fun _ _ ↦ False⟩⟩

/-- Relational Kripke model `⟨F, V⟩` pairing a `KripkeFrame W` with an atomic valuation `val`. -/
@[ext]
structure KripkeModel (At : Type u) (W : Type w) extends KripkeFrame W where
  /-- Valuation `V : At → Set W` giving the worlds at which each atomic proposition holds. -/
  val : At → Set W

/-- `KripkeModel At W` is inhabited by the empty relation and empty atomic valuation. -/
instance instInhabitedKripkeModel {At : Type u} {W : Type w} : Inhabited (KripkeModel At W) :=
  ⟨⟨⟨fun _ _ ↦ False⟩, fun _ ↦ ∅⟩⟩

namespace KripkeFormula

/-- World-relative truth `M, w ⊨ φ` of `φ : KripkeFormula At` in a Kripke model `M`. -/
def Satisfies {At : Type u} {W : Type w} (M : KripkeModel At W) :
    W → KripkeFormula At → Prop
  | w, .var p => w ∈ M.val p
  | _, .bot => False
  | w, .neg φ => ¬ Satisfies M w φ
  | w, .imp φ ψ => Satisfies M w φ → Satisfies M w ψ
  | w, .box φ => ∀ v : W, M.rel w v → Satisfies M v φ
  | w, .dia φ => ∃ v : W, M.rel w v ∧ Satisfies M v φ

/-- Definitional case-split equation for `KripkeFormula.Satisfies`. -/
lemma satisfies_def {At : Type u} {W : Type w} (M : KripkeModel At W) (w : W)
    (φ : KripkeFormula At) :
    Satisfies M w φ = match φ with
      | .var p => w ∈ M.val p
      | .bot => False
      | .neg ψ => ¬ Satisfies M w ψ
      | .imp ψ χ => Satisfies M w ψ → Satisfies M w χ
      | .box ψ => ∀ v : W, M.rel w v → Satisfies M v ψ
      | .dia ψ => ∃ v : W, M.rel w v ∧ Satisfies M v ψ := by
  cases φ <;> rfl

/-- Satisfaction of an atomic proposition `var p`. -/
@[simp, grind =]
lemma satisfies_var {At : Type u} {W : Type w} (M : KripkeModel At W) (w : W) (p : At) :
    Satisfies M w (.var p) ↔ w ∈ M.val p := Iff.rfl

/-- Falsum `bot` is never satisfied at any world. -/
@[simp]
lemma satisfies_bot {At : Type u} {W : Type w} (M : KripkeModel At W) (w : W) :
    ¬ Satisfies M w .bot := id

/-- Satisfaction of primitive negation `neg φ`. -/
@[simp, grind =]
lemma satisfies_neg {At : Type u} {W : Type w} (M : KripkeModel At W) (w : W)
    (φ : KripkeFormula At) :
    Satisfies M w (.neg φ) ↔ ¬ Satisfies M w φ := Iff.rfl

/-- Satisfaction of material implication `imp φ ψ`. -/
@[simp, grind =]
lemma satisfies_imp {At : Type u} {W : Type w} (M : KripkeModel At W) (w : W)
    (φ ψ : KripkeFormula At) :
    Satisfies M w (.imp φ ψ) ↔ (Satisfies M w φ → Satisfies M w ψ) := Iff.rfl

/-- Satisfaction of necessity `box φ`. -/
@[simp, grind =]
lemma satisfies_box {At : Type u} {W : Type w} (M : KripkeModel At W) (w : W)
    (φ : KripkeFormula At) :
    Satisfies M w (.box φ) ↔ ∀ v : W, M.rel w v → Satisfies M v φ := Iff.rfl

/-- Satisfaction of possibility `dia φ`. -/
@[simp, grind =]
lemma satisfies_dia {At : Type u} {W : Type w} (M : KripkeModel At W) (w : W)
    (φ : KripkeFormula At) :
    Satisfies M w (.dia φ) ↔ ∃ v : W, M.rel w v ∧ Satisfies M v φ := Iff.rfl

/-- Classical modal duality `M, w ⊨ ◇φ ↔ M, w ⊨ ¬□¬φ` in `KripkeFormula`. -/
theorem satisfies_dia_iff_neg_box_neg {At : Type u} {W : Type w} (M : KripkeModel At W) (w : W)
    (φ : KripkeFormula At) :
    Satisfies M w (.dia φ) ↔ Satisfies M w (.neg (.box (.neg φ))) := by
  classical
  simp only [satisfies_dia, satisfies_neg, satisfies_box]
  push Not
  rfl

/-- Classical modal duality `M, w ⊨ □φ ↔ M, w ⊨ ¬◇¬φ` in `KripkeFormula`. -/
theorem satisfies_box_iff_neg_dia_neg {At : Type u} {W : Type w} (M : KripkeModel At W) (w : W)
    (φ : KripkeFormula At) :
    Satisfies M w (.box φ) ↔ Satisfies M w (.neg (.dia (.neg φ))) := by
  classical
  simp only [satisfies_box, satisfies_neg, satisfies_dia]
  push Not
  rfl

/-- Translates `KripkeFormula At` into `UnimodalFormula At` by expanding `neg` as `· → ⊥` and
`dia` as `¬□¬`. -/
def toUnimodal {At : Type u} : KripkeFormula At → UnimodalFormula At
  | .var p => .var p
  | .bot => .bot
  | .neg φ => φ.toUnimodal.imp .bot
  | .imp φ ψ => φ.toUnimodal.imp ψ.toUnimodal
  | .box φ => φ.toUnimodal.box
  | .dia φ => ((φ.toUnimodal.imp .bot).box).imp .bot

/-- Definitional case-split equation for `KripkeFormula.toUnimodal`. -/
lemma toUnimodal_def {At : Type u} (φ : KripkeFormula At) :
    φ.toUnimodal = match φ with
      | .var p => .var p
      | .bot => .bot
      | .neg ψ => ψ.toUnimodal.imp .bot
      | .imp ψ χ => ψ.toUnimodal.imp χ.toUnimodal
      | .box ψ => ψ.toUnimodal.box
      | .dia ψ => ((ψ.toUnimodal.imp .bot).box).imp .bot := by
  cases φ <;> rfl

/-- `toUnimodal` on atomic variables. -/
@[simp, grind =]
lemma toUnimodal_var {At : Type u} (p : At) :
    (KripkeFormula.var p).toUnimodal = .var p := rfl

/-- `toUnimodal` on falsum `bot`. -/
@[simp, grind =]
lemma toUnimodal_bot {At : Type u} :
    (KripkeFormula.bot : KripkeFormula At).toUnimodal = .bot := rfl

/-- `toUnimodal` maps `neg φ` to `φ.toUnimodal.neg`. -/
@[simp, grind =]
lemma toUnimodal_neg {At : Type u} (φ : KripkeFormula At) :
    (KripkeFormula.neg φ).toUnimodal = φ.toUnimodal.neg := rfl

/-- `toUnimodal` commutes with `imp`. -/
@[simp, grind =]
lemma toUnimodal_imp {At : Type u} (φ ψ : KripkeFormula At) :
    (KripkeFormula.imp φ ψ).toUnimodal = φ.toUnimodal.imp ψ.toUnimodal := rfl

/-- `toUnimodal` commutes with `box`. -/
@[simp, grind =]
lemma toUnimodal_box {At : Type u} (φ : KripkeFormula At) :
    (KripkeFormula.box φ).toUnimodal = φ.toUnimodal.box := rfl

/-- `toUnimodal` maps `dia φ` to `φ.toUnimodal.diamond`. -/
@[simp, grind =]
lemma toUnimodal_dia {At : Type u} (φ : KripkeFormula At) :
    (KripkeFormula.dia φ).toUnimodal = φ.toUnimodal.diamond := rfl

/-- Kripke satisfaction of `ψ : KripkeFormula At` coincides with `UnimodalFormula.satisfies` of
`ψ.toUnimodal`. -/
theorem satisfies_iff_toUnimodal {At : Type u} {W : Type w} (M : KripkeModel At W) (w : W)
    (ψ : KripkeFormula At) :
    Satisfies M w ψ ↔ UnimodalFormula.satisfies M.rel M.val w ψ.toUnimodal := by
  induction ψ generalizing w with
  | var _ => rfl
  | bot => rfl
  | neg _ ih => simp [ih w]
  | imp _ _ ih₁ ih₂ => simp [ih₁ w, ih₂ w]
  | box _ ih =>
    simp only [satisfies_box, toUnimodal_box, UnimodalFormula.satisfies_box]
    exact forall₂_congr fun v _ ↦ ih v
  | dia _ ih =>
    simp only [satisfies_dia, toUnimodal_dia, UnimodalFormula.satisfies_diamond]
    exact exists_congr fun v ↦ and_congr_right fun _ ↦ ih v

end KripkeFormula

/-- Embeds `UnimodalFormula At` into the six-connective Kripke language `KripkeFormula At`. -/
def toKripkeFormula {At : Type u} : UnimodalFormula At → KripkeFormula At
  | .var p => .var p
  | .bot => .bot
  | .imp φ ψ => .imp (toKripkeFormula φ) (toKripkeFormula ψ)
  | .box φ => .box (toKripkeFormula φ)

/-- Definitional case-split equation for `toKripkeFormula`. -/
lemma toKripkeFormula_def {At : Type u} (φ : UnimodalFormula At) :
    toKripkeFormula φ = match φ with
      | .var p => .var p
      | .bot => .bot
      | .imp ψ χ => .imp (toKripkeFormula ψ) (toKripkeFormula χ)
      | .box ψ => .box (toKripkeFormula ψ) := by
  cases φ <;> rfl

/-- `toKripkeFormula` on atomic variables. -/
@[simp, grind =]
lemma toKripkeFormula_var {At : Type u} (p : At) :
    toKripkeFormula (.var p : UnimodalFormula At) = .var p := rfl

/-- `toKripkeFormula` on falsum `bot`. -/
@[simp, grind =]
lemma toKripkeFormula_bot {At : Type u} :
    toKripkeFormula (.bot : UnimodalFormula At) = .bot := rfl

/-- `toKripkeFormula` commutes with `imp`. -/
@[simp, grind =]
lemma toKripkeFormula_imp {At : Type u} (φ ψ : UnimodalFormula At) :
    toKripkeFormula (φ.imp ψ) = .imp (toKripkeFormula φ) (toKripkeFormula ψ) := rfl

/-- `toKripkeFormula` commutes with `box`. -/
@[simp, grind =]
lemma toKripkeFormula_box {At : Type u} (φ : UnimodalFormula At) :
    toKripkeFormula φ.box = .box (toKripkeFormula φ) := rfl

/-- `KripkeFormula.toUnimodal` is a left inverse to `toKripkeFormula`. -/
@[simp, grind =]
theorem toUnimodal_toKripkeFormula {At : Type u} (φ : UnimodalFormula At) :
    (toKripkeFormula φ).toUnimodal = φ := by
  induction φ <;> simp [*]

/-- Satisfaction of `toKripkeFormula φ` in `M` coincides with `UnimodalFormula.satisfies`. -/
@[simp, grind =]
theorem satisfies_toKripkeFormula_iff {At : Type u} {W : Type w} (M : KripkeModel At W) (w : W)
    (φ : UnimodalFormula At) :
    KripkeFormula.Satisfies M w (toKripkeFormula φ) ↔
      UnimodalFormula.satisfies M.rel M.val w φ := by
  rw [KripkeFormula.satisfies_iff_toUnimodal, toUnimodal_toKripkeFormula]

/-- `UnimodalFormula.satisfies` on `ψ.toUnimodal` simplifies to `KripkeFormula.Satisfies`. -/
@[simp, grind =]
theorem satisfies_toUnimodal_iff {At : Type u} {W : Type w} (R : W → W → Prop)
    (V : At → Set W) (w : W) (ψ : KripkeFormula At) :
    UnimodalFormula.satisfies R V w ψ.toUnimodal ↔
      KripkeFormula.Satisfies ⟨⟨R⟩, V⟩ w ψ :=
  (KripkeFormula.satisfies_iff_toUnimodal ⟨⟨R⟩, V⟩ w ψ).symm

end Papers.arxiv_2401_13597
