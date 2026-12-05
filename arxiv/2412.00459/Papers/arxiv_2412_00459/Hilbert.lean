module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fatemeh Shirmohammadzadeh Maleki, "Natural
   Deduction systems for some weak Subintuitionistic Logics", arXiv:2412.00459,
   https://arxiv.org/abs/2412.00459. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Logic.Intuitionistic.Lindenbaum
public import Mathlib.Order.Fin.Basic

/-!
# Hilbert Calculi, Weak Deduction Theorem, and Algebraic Semantics for Subintuitionistic `WF`

Formalizes the Preliminaries of Fatemeh Shirmohammadzadeh Maleki, *Natural Deduction systems for
some weak Subintuitionistic Logics* (`arXiv:2412.00459v1`), under standard Lean axioms over an
arbitrary universe-polymorphic propositional variable carrier `P : Type u`.

We define the extension principles `I`, `C`, `D`, `hatC`, `hatD`, `N`, `N2`, the nine named logics
`WF`, `WF_N`, `WF_{N_2}`, `WF\widehat{C}`, `WF\widehat{D}`, `WFC`, `WFD`, `WFI`, and `F`, the
assumption-tracking Hilbert derivation trees `HilbertDeriv` enforcing the local deduction
restrictions on non-conjunction rules, `HilbertProves` and `HilbertClosed`, the single-assumption
and finite-assumption Weak Deduction Theorems, local disjunction elimination, bounded distributive
lattice algebraic models (`WFModel`), general local soundness, and finite separating models on
`Bool`, `Bool × Bool`, and `Fin 3`.

## Main declarations

- `ExtPrinciple`, `extWF`, `extWFN`, `extWFN2`, `extWFHatC`, `extWFHatD`, `extWFC`, `extWFD`,
  `extWFI`, `extF`, `axiomISchema`, `axiomCSchema`, `axiomDSchema`, `axiomHatCSchema`,
  `axiomHatDSchema`.
- `HilbertDeriv`, `HilbertProves`, `HilbertClosed`, `hilbertClosed_iff_nonempty`.
- `hilbertProves_singleton_iff`, `conjNonempty`, `hilbertProves_setOf_mem_cons_iff`,
  `hilbertProves_pair_iff`, `hilbertProves_insert_iff`, `HilbertProves.orElim`.
- `WFModel`, `WFModel.eval`, `WFModel.ValidatesExt`, `WFModel.le_eval_of_hilbertProves`,
  `boolWFModel`, `orderWFModel`, `dualOrderWFModel`, `fin3NonTransWFModel`, `fin3SepN2WFModel`.

## Source correspondence

- `Final-natural_deduction.tex`, Section 2:
  - Figure 1, Definition 2.1, and
    Definition 2.2: `HilbertDeriv`, `HilbertProves`, `HilbertClosed`.
  - Lines 152–166 (extension schemas/rules and logics `WF\Gamma`, `F`): `ExtPrinciple`,
    `extWF`..`extF`, `axiomISchema`..`axiomHatDSchema`, `HilbertDeriv.axI`..`HilbertDeriv.ruleN2`.
  - Theorem 2.3 (`\label{z3}`, Weak Deduction Theorem): `hilbertProves_singleton_iff`,
    `conjNonempty`, `hilbertProves_setOf_mem_cons_iff`, `hilbertProves_pair_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2412_00459

universe u v

/-! ### Extension Principles, Named Extension Sets, and Axiom Schemas -/

/-- Optional extension axioms and inference rules over the basic subintuitionistic logic `WF`. -/
inductive ExtPrinciple : Type where
  /-- Transitivity of implication schema `(A → B) ∧ (B → C) → (A → C)`. -/
  | I
  /-- Conjunction-right aggregation schema `(A → B) ∧ (A → C) → (A → B ∧ C)`. -/
  | C
  /-- Disjunction-left aggregation schema `(A → C) ∧ (B → C) → (A ∨ B → C)`. -/
  | D
  /-- Conjunction-right distribution schema `(A → B ∧ C) → (A → B) ∧ (A → C)`. -/
  | hatC
  /-- Disjunction-left distribution schema `(A ∨ B → C) → (A → C) ∧ (B → C)`. -/
  | hatD
  /-- Symmetric four-premise neighborhood equivalence rule `N`. -/
  | N
  /-- Directed two-premise neighborhood implication rule `N_2`. -/
  | N2
  deriving DecidableEq

/-- `ExtPrinciple` is inhabited by `ExtPrinciple.I`. -/
instance instInhabitedExtPrinciple : Inhabited ExtPrinciple := ⟨.I⟩
/-- Empty extension set specifying the base subintuitionistic logic `WF`. -/
def extWF : Set ExtPrinciple := ∅
/-- Singleton extension set `{N}` specifying `WF_N`. -/
def extWFN : Set ExtPrinciple := {.N}
/-- Singleton extension set `{N2}` specifying `WF_{N_2}`. -/
def extWFN2 : Set ExtPrinciple := {.N2}
/-- Singleton extension set `{hatC}` specifying `WF\widehat{C}`. -/
def extWFHatC : Set ExtPrinciple := {.hatC}
/-- Singleton extension set `{hatD}` specifying `WF\widehat{D}`. -/
def extWFHatD : Set ExtPrinciple := {.hatD}
/-- Singleton extension set `{C}` specifying `WFC`. -/
def extWFC : Set ExtPrinciple := {.C}
/-- Singleton extension set `{D}` specifying `WFD`. -/
def extWFD : Set ExtPrinciple := {.D}
/-- Singleton extension set `{I}` specifying `WFI`. -/
def extWFI : Set ExtPrinciple := {.I}
/-- Extension set `{I, C, D}` specifying Corsi's subintuitionistic logic `F`. -/
def extF : Set ExtPrinciple := {.I, .C, .D}

/-- Definitional unfolding of `extWF`. -/
@[grind =] lemma extWF_def : extWF = (∅ : Set ExtPrinciple) := rfl
/-- Definitional unfolding of `extWFN`. -/
@[grind =] lemma extWFN_def : extWFN = ({.N} : Set ExtPrinciple) := rfl
/-- Definitional unfolding of `extWFN2`. -/
@[grind =] lemma extWFN2_def : extWFN2 = ({.N2} : Set ExtPrinciple) := rfl
/-- Definitional unfolding of `extWFHatC`. -/
@[grind =] lemma extWFHatC_def : extWFHatC = ({.hatC} : Set ExtPrinciple) := rfl
/-- Definitional unfolding of `extWFHatD`. -/
@[grind =] lemma extWFHatD_def : extWFHatD = ({.hatD} : Set ExtPrinciple) := rfl
/-- Definitional unfolding of `extWFC`. -/
@[grind =] lemma extWFC_def : extWFC = ({.C} : Set ExtPrinciple) := rfl
/-- Definitional unfolding of `extWFD`. -/
@[grind =] lemma extWFD_def : extWFD = ({.D} : Set ExtPrinciple) := rfl
/-- Definitional unfolding of `extWFI`. -/
@[grind =] lemma extWFI_def : extWFI = ({.I} : Set ExtPrinciple) := rfl
/-- Definitional unfolding of `extF`. -/
@[grind =] lemma extF_def : extF = ({.I, .C, .D} : Set ExtPrinciple) := rfl

/-- No extension principle belongs to `extWF`. -/
@[simp, grind =] lemma mem_extWF (e : ExtPrinciple) : e ∈ extWF ↔ False := Iff.rfl
/-- Membership characterization for `extWFN`. -/
@[simp, grind =] lemma mem_extWFN (e : ExtPrinciple) : e ∈ extWFN ↔ e = .N := Iff.rfl
/-- Membership characterization for `extWFN2`. -/
@[simp, grind =] lemma mem_extWFN2 (e : ExtPrinciple) : e ∈ extWFN2 ↔ e = .N2 := Iff.rfl
/-- Membership characterization for `extWFHatC`. -/
@[simp, grind =] lemma mem_extWFHatC (e : ExtPrinciple) : e ∈ extWFHatC ↔ e = .hatC := Iff.rfl
/-- Membership characterization for `extWFHatD`. -/
@[simp, grind =] lemma mem_extWFHatD (e : ExtPrinciple) : e ∈ extWFHatD ↔ e = .hatD := Iff.rfl
/-- Membership characterization for `extWFC`. -/
@[simp, grind =] lemma mem_extWFC (e : ExtPrinciple) : e ∈ extWFC ↔ e = .C := Iff.rfl
/-- Membership characterization for `extWFD`. -/
@[simp, grind =] lemma mem_extWFD (e : ExtPrinciple) : e ∈ extWFD ↔ e = .D := Iff.rfl
/-- Membership characterization for `extWFI`. -/
@[simp, grind =] lemma mem_extWFI (e : ExtPrinciple) : e ∈ extWFI ↔ e = .I := Iff.rfl
/-- Membership characterization for `extF`. -/
@[simp, grind =] lemma mem_extF (e : ExtPrinciple) :
    e ∈ extF ↔ e = .I ∨ e = .C ∨ e = .D := by simp [extF]
/-- `extWF` is contained in every extension set. -/
lemma extWF_subset (ext : Set ExtPrinciple) : extWF ⊆ ext := Set.empty_subset ext

section Schemas
variable {P : Type u}

/-- Axiom schema `I`: `((A → B) ∧ (B → C)) → (A → C)`. -/
def axiomISchema (A B C : IntFormula P) : IntFormula P := ((A.imp B).and (B.imp C)).imp (A.imp C)
/-- Definitional unfolding of `axiomISchema`. -/
@[grind =] lemma axiomISchema_def (A B C : IntFormula P) :
    axiomISchema A B C = ((A.imp B).and (B.imp C)).imp (A.imp C) := rfl
/-- Axiom schema `C`: `((A → B) ∧ (A → C)) → (A → (B ∧ C))`. -/
def axiomCSchema (A B C : IntFormula P) : IntFormula P :=
  ((A.imp B).and (A.imp C)).imp (A.imp (B.and C))
/-- Definitional unfolding of `axiomCSchema`. -/
@[grind =] lemma axiomCSchema_def (A B C : IntFormula P) :
    axiomCSchema A B C = ((A.imp B).and (A.imp C)).imp (A.imp (B.and C)) := rfl
/-- Axiom schema `D`: `((A → C) ∧ (B → C)) → ((A ∨ B) → C)`. -/
def axiomDSchema (A B C : IntFormula P) : IntFormula P :=
  ((A.imp C).and (B.imp C)).imp ((A.or B).imp C)
/-- Definitional unfolding of `axiomDSchema`. -/
@[grind =] lemma axiomDSchema_def (A B C : IntFormula P) :
    axiomDSchema A B C = ((A.imp C).and (B.imp C)).imp ((A.or B).imp C) := rfl
/-- Axiom schema `\widehat{C}`: `(A → (B ∧ C)) → ((A → B) ∧ (A → C))`. -/
def axiomHatCSchema (A B C : IntFormula P) : IntFormula P :=
  (A.imp (B.and C)).imp ((A.imp B).and (A.imp C))
/-- Definitional unfolding of `axiomHatCSchema`. -/
@[grind =] lemma axiomHatCSchema_def (A B C : IntFormula P) :
    axiomHatCSchema A B C = (A.imp (B.and C)).imp ((A.imp B).and (A.imp C)) := rfl
/-- Axiom schema `\widehat{D}`: `((A ∨ B) → C) → ((A → C) ∧ (B → C))`. -/
def axiomHatDSchema (A B C : IntFormula P) : IntFormula P :=
  ((A.or B).imp C).imp ((A.imp C).and (B.imp C))
/-- Definitional unfolding of `axiomHatDSchema`. -/
@[grind =] lemma axiomHatDSchema_def (A B C : IntFormula P) :
    axiomHatDSchema A B C = ((A.or B).imp C).imp ((A.imp C).and (B.imp C)) := rfl

end Schemas

/-! ### Hilbert Derivations with Open-Assumption Tracking and Local Provability -/

/-- Hilbert-style derivation tree `HilbertDeriv ext Δ A` in the subintuitionistic logic `WF`
extended by `ext`, indexed by the exact set `Δ` of open assumptions occurring in the tree.
All non-conjunction rules require empty open-assumption sets on restricted premises, and modus
ponens requires an assumption-free derivation of the implicational premise `A → B`. -/
inductive HilbertDeriv {P : Type u} (ext : Set ExtPrinciple) :
    Set (IntFormula P) → IntFormula P → Type u where
  /-- Open assumption leaf `{A} ⊢ A`. -/
  | hyp (A : IntFormula P) : HilbertDeriv ext {A} A
  /-- Disjunction left introduction axiom `A → (A ∨ B)`. -/
  | axOrLeft (A B : IntFormula P) : HilbertDeriv ext ∅ (A.imp (A.or B))
  /-- Disjunction right introduction axiom `B → (A ∨ B)`. -/
  | axOrRight (A B : IntFormula P) : HilbertDeriv ext ∅ (B.imp (A.or B))
  /-- Conjunction left projection axiom `(A ∧ B) → A`. -/
  | axAndLeft (A B : IntFormula P) : HilbertDeriv ext ∅ ((A.and B).imp A)
  /-- Conjunction right projection axiom `(A ∧ B) → B`. -/
  | axAndRight (A B : IntFormula P) : HilbertDeriv ext ∅ ((A.and B).imp B)
  /-- Conjunction-over-disjunction distributivity `(A ∧ (B ∨ C)) → ((A ∧ B) ∨ (A ∧ C))`. -/
  | axDistrib (A B C : IntFormula P) :
      HilbertDeriv ext ∅ ((A.and (B.or C)).imp ((A.and B).or (A.and C)))
  /-- Reflexivity of implication axiom `A → A`. -/
  | axId (A : IntFormula P) : HilbertDeriv ext ∅ (A.imp A)
  /-- Ex falso quodlibet axiom `⊥ → A`. -/
  | axBot (A : IntFormula P) : HilbertDeriv ext ∅ (IntFormula.bot.imp A)
  /-- Extension axiom schema `I` when `.I ∈ ext`. -/
  | axI (h : .I ∈ ext) (A B C : IntFormula P) : HilbertDeriv ext ∅ (axiomISchema A B C)
  /-- Extension axiom schema `C` when `.C ∈ ext`. -/
  | axC (h : .C ∈ ext) (A B C : IntFormula P) : HilbertDeriv ext ∅ (axiomCSchema A B C)
  /-- Extension axiom schema `D` when `.D ∈ ext`. -/
  | axD (h : .D ∈ ext) (A B C : IntFormula P) : HilbertDeriv ext ∅ (axiomDSchema A B C)
  /-- Extension axiom schema `\widehat{C}` when `.hatC ∈ ext`. -/
  | axHatC (h : .hatC ∈ ext) (A B C : IntFormula P) : HilbertDeriv ext ∅ (axiomHatCSchema A B C)
  /-- Extension axiom schema `\widehat{D}` when `.hatD ∈ ext`. -/
  | axHatD (h : .hatD ∈ ext) (A B C : IntFormula P) : HilbertDeriv ext ∅ (axiomHatDSchema A B C)
  /-- Restricted modus ponens: `Δ ⊢ A` and `∅ ⊢ A → B` yield `Δ ⊢ B`. -/
  | mp {Δ : Set (IntFormula P)} {A B : IntFormula P} :
      HilbertDeriv ext Δ A → HilbertDeriv ext ∅ (A.imp B) → HilbertDeriv ext Δ B
  /-- A fortiori rule: `∅ ⊢ A` yields `∅ ⊢ B → A`. -/
  | af (B : IntFormula P) {A : IntFormula P} : HilbertDeriv ext ∅ A → HilbertDeriv ext ∅ (B.imp A)
  /-- Assumption-free transitivity rule for implication. -/
  | impTrans {A B C : IntFormula P} :
      HilbertDeriv ext ∅ (A.imp B) → HilbertDeriv ext ∅ (B.imp C) → HilbertDeriv ext ∅ (A.imp C)
  /-- Assumption-free right conjunction introduction under a common antecedent. -/
  | impAnd {A B C : IntFormula P} :
      HilbertDeriv ext ∅ (A.imp B) → HilbertDeriv ext ∅ (A.imp C) →
      HilbertDeriv ext ∅ (A.imp (B.and C))
  /-- Assumption-free left disjunction case analysis with a common consequent. -/
  | orImp {A B C : IntFormula P} :
      HilbertDeriv ext ∅ (A.imp C) → HilbertDeriv ext ∅ (B.imp C) →
      HilbertDeriv ext ∅ ((A.or B).imp C)
  /-- Unrestricted conjunction rule combining open assumption sets `Δ₁` and `Δ₂`. -/
  | andIntro {Δ₁ Δ₂ : Set (IntFormula P)} {A B : IntFormula P} :
      HilbertDeriv ext Δ₁ A → HilbertDeriv ext Δ₂ B → HilbertDeriv ext (Δ₁ ∪ Δ₂) (A.and B)
  /-- Assumption-free bi-implication congruence rule for implication. -/
  | impCongr {A B C D : IntFormula P} :
      HilbertDeriv ext ∅ (A.biimp B) → HilbertDeriv ext ∅ (C.biimp D) →
      HilbertDeriv ext ∅ ((A.imp C).biimp (B.imp D))
  /-- Assumption-free extension rule `N` when `.N ∈ ext`. -/
  | ruleN (h : .N ∈ ext) {A B C D : IntFormula P} :
      HilbertDeriv ext ∅ (A.imp (B.or C)) → HilbertDeriv ext ∅ (C.imp (A.or D)) →
      HilbertDeriv ext ∅ ((A.and D).imp B) → HilbertDeriv ext ∅ ((C.and B).imp D) →
      HilbertDeriv ext ∅ ((A.imp B).biimp (C.imp D))
  /-- Assumption-free extension rule `N_2` when `.N2 ∈ ext`. -/
  | ruleN2 (h : .N2 ∈ ext) {A B C D : IntFormula P} :
      HilbertDeriv ext ∅ (C.imp (A.or D)) → HilbertDeriv ext ∅ ((C.and B).imp D) →
      HilbertDeriv ext ∅ ((A.imp B).imp (C.imp D))

section Derivability
variable {P : Type u} {ext ext₁ ext₂ : Set ExtPrinciple}

/-- Monotonicity of Hilbert derivation trees along inclusions `ext₁ ⊆ ext₂` of extension sets. -/
def HilbertDeriv.mono_ext (hext : ext₁ ⊆ ext₂) {Δ : Set (IntFormula P)} {A : IntFormula P} :
    HilbertDeriv ext₁ Δ A → HilbertDeriv ext₂ Δ A
  | .hyp A => .hyp A | .axOrLeft A B => .axOrLeft A B | .axOrRight A B => .axOrRight A B
  | .axAndLeft A B => .axAndLeft A B | .axAndRight A B => .axAndRight A B
  | .axDistrib A B C => .axDistrib A B C | .axId A => .axId A | .axBot A => .axBot A
  | .axI h A B C => .axI (hext h) A B C | .axC h A B C => .axC (hext h) A B C
  | .axD h A B C => .axD (hext h) A B C | .axHatC h A B C => .axHatC (hext h) A B C
  | .axHatD h A B C => .axHatD (hext h) A B C
  | .mp d₁ d₂ => .mp (d₁.mono_ext hext) (d₂.mono_ext hext)
  | .af B d => .af B (d.mono_ext hext)
  | .impTrans d₁ d₂ => .impTrans (d₁.mono_ext hext) (d₂.mono_ext hext)
  | .impAnd d₁ d₂ => .impAnd (d₁.mono_ext hext) (d₂.mono_ext hext)
  | .orImp d₁ d₂ => .orImp (d₁.mono_ext hext) (d₂.mono_ext hext)
  | .andIntro d₁ d₂ => .andIntro (d₁.mono_ext hext) (d₂.mono_ext hext)
  | .impCongr d₁ d₂ => .impCongr (d₁.mono_ext hext) (d₂.mono_ext hext)
  | .ruleN h d₁ d₂ d₃ d₄ =>
      .ruleN (hext h) (d₁.mono_ext hext) (d₂.mono_ext hext) (d₃.mono_ext hext) (d₄.mono_ext hext)
  | .ruleN2 h d₁ d₂ => .ruleN2 (hext h) (d₁.mono_ext hext) (d₂.mono_ext hext)

/-- Local Hilbert derivability `Γ ⊢_{H WF ext} A`: there exists a Hilbert derivation tree of `A`
whose open assumption set `Δ` is contained in `Γ`. -/
def HilbertProves (ext : Set ExtPrinciple) (Γ : Set (IntFormula P)) (A : IntFormula P) : Prop :=
  ∃ Δ ⊆ Γ, Nonempty (HilbertDeriv ext Δ A)
/-- Definitional unfolding of `HilbertProves`. -/
@[grind =] lemma hilbertProves_def (ext : Set ExtPrinciple) (Γ : Set (IntFormula P))
    (A : IntFormula P) : HilbertProves ext Γ A = ∃ Δ ⊆ Γ, Nonempty (HilbertDeriv ext Δ A) := rfl
/-- Hilbert theoremhood `⊢_{H WF ext} A`, defined as derivability from `∅`. -/
def HilbertClosed (ext : Set ExtPrinciple) (A : IntFormula P) : Prop := HilbertProves ext ∅ A
/-- Definitional unfolding of `HilbertClosed`. -/
@[grind =] lemma hilbertClosed_def (ext : Set ExtPrinciple) (A : IntFormula P) :
    HilbertClosed ext A = HilbertProves ext ∅ A := rfl
/-- `HilbertProves ext ∅ A` is definitionally `HilbertClosed ext A`. -/
@[simp, grind =] lemma hilbertProves_empty_iff (ext : Set ExtPrinciple) (A : IntFormula P) :
    HilbertProves ext ∅ A ↔ HilbertClosed ext A := Iff.rfl

/-- `A` is a Hilbert theorem of `ext` iff `HilbertDeriv ext ∅ A` is nonempty. -/
@[grind =] theorem hilbertClosed_iff_nonempty {A : IntFormula P} :
    HilbertClosed ext A ↔ Nonempty (HilbertDeriv ext ∅ A) :=
  ⟨fun ⟨_, hΔ, ⟨d⟩⟩ ↦ Set.eq_empty_of_subset hΔ rfl ▸ ⟨d⟩, fun ⟨d⟩ ↦ ⟨∅, Set.Subset.rfl, ⟨d⟩⟩⟩

/-- Reusable structural induction principle collapsing all assumption-free constructors into
`HilbertClosed`. -/
private theorem HilbertDeriv.ind_local {Motive : Set (IntFormula P) → IntFormula P → Prop}
    (hThm : ∀ {A}, HilbertClosed ext A → Motive ∅ A) (hHyp : ∀ A, Motive {A} A)
    (hMp : ∀ {Δ A B}, Motive Δ A → HilbertClosed ext (A.imp B) → Motive Δ B)
    (hAnd : ∀ {Δ₁ Δ₂ A B}, Motive Δ₁ A → Motive Δ₂ B → Motive (Δ₁ ∪ Δ₂) (A.and B)) :
    ∀ {Δ : Set (IntFormula P)} {A : IntFormula P}, HilbertDeriv ext Δ A → Motive Δ A
  | _, _, .hyp C => hHyp C
  | _, _, .mp d₁ d₂ => hMp (d₁.ind_local hThm hHyp hMp hAnd) ⟨∅, Set.Subset.rfl, ⟨d₂⟩⟩
  | _, _, .andIntro d₁ d₂ =>
      hAnd (d₁.ind_local hThm hHyp hMp hAnd) (d₂.ind_local hThm hHyp hMp hAnd)
  | _, _, d@(.axOrLeft ..) | _, _, d@(.axOrRight ..) | _, _, d@(.axAndLeft ..)
  | _, _, d@(.axAndRight ..) | _, _, d@(.axDistrib ..) | _, _, d@(.axId ..)
  | _, _, d@(.axBot ..) | _, _, d@(.axI ..) | _, _, d@(.axC ..) | _, _, d@(.axD ..)
  | _, _, d@(.axHatC ..) | _, _, d@(.axHatD ..) | _, _, d@(.af ..) | _, _, d@(.impTrans ..)
  | _, _, d@(.impAnd ..) | _, _, d@(.orImp ..) | _, _, d@(.impCongr ..)
  | _, _, d@(.ruleN ..) | _, _, d@(.ruleN2 ..) => hThm ⟨∅, Set.Subset.rfl, ⟨d⟩⟩

section RulesAndCombinators
variable {Γ Γ₁ Γ₂ Γ' : Set (IntFormula P)} {A B C D E : IntFormula P}

/-- Every Hilbert theorem is derivable under an arbitrary assumption set `Γ`. -/
theorem HilbertProves.of_hilbertClosed (h : HilbertClosed ext A) : HilbertProves ext Γ A :=
  let ⟨d⟩ := hilbertClosed_iff_nonempty.mp h; ⟨∅, Set.empty_subset Γ, ⟨d⟩⟩
/-- Any assumption `A ∈ Γ` is derivable from `Γ`. -/
theorem HilbertProves.hyp (hA : A ∈ Γ) : HilbertProves ext Γ A :=
  ⟨{A}, Set.singleton_subset_iff.mpr hA, ⟨.hyp A⟩⟩
/-- Monotonicity of `HilbertProves` in the assumption set `Γ`. -/
theorem HilbertProves.mono (hΓ : Γ₁ ⊆ Γ₂) (h : HilbertProves ext Γ₁ A) : HilbertProves ext Γ₂ A :=
  let ⟨Δ, hΔ, hd⟩ := h; ⟨Δ, hΔ.trans hΓ, hd⟩
/-- Monotonicity of `HilbertProves` in the extension set `ext`. -/
theorem HilbertProves.mono_ext (hext : ext₁ ⊆ ext₂) (h : HilbertProves ext₁ Γ A) :
    HilbertProves ext₂ Γ A := let ⟨Δ, hΔ, ⟨d⟩⟩ := h; ⟨Δ, hΔ, ⟨d.mono_ext hext⟩⟩
/-- Monotonicity of `HilbertClosed` in the extension set `ext`. -/
theorem HilbertClosed.mono_ext (hext : ext₁ ⊆ ext₂) (h : HilbertClosed ext₁ A) :
    HilbertClosed ext₂ A := HilbertProves.mono_ext hext h

/-! ### Axiom & Rule Closures and Derived Combinators for `HilbertClosed` and `HilbertProves` -/

/-- Disjunction left introduction theorem `⊢ A → A ∨ B`. -/
theorem HilbertClosed.axOrLeft (A B : IntFormula P) : HilbertClosed ext (A.imp (A.or B)) :=
  hilbertClosed_iff_nonempty.mpr ⟨.axOrLeft A B⟩
/-- Disjunction right introduction theorem `⊢ B → A ∨ B`. -/
theorem HilbertClosed.axOrRight (A B : IntFormula P) : HilbertClosed ext (B.imp (A.or B)) :=
  hilbertClosed_iff_nonempty.mpr ⟨.axOrRight A B⟩
/-- Conjunction left projection theorem `⊢ (A ∧ B) → A`. -/
theorem HilbertClosed.axAndLeft (A B : IntFormula P) : HilbertClosed ext ((A.and B).imp A) :=
  hilbertClosed_iff_nonempty.mpr ⟨.axAndLeft A B⟩
/-- Conjunction right projection theorem `⊢ (A ∧ B) → B`. -/
theorem HilbertClosed.axAndRight (A B : IntFormula P) : HilbertClosed ext ((A.and B).imp B) :=
  hilbertClosed_iff_nonempty.mpr ⟨.axAndRight A B⟩
/-- Distributivity theorem `⊢ (A ∧ (B ∨ C)) → ((A ∧ B) ∨ (A ∧ C))`. -/
theorem HilbertClosed.axDistrib (A B C : IntFormula P) :
    HilbertClosed ext ((A.and (B.or C)).imp ((A.and B).or (A.and C))) :=
  hilbertClosed_iff_nonempty.mpr ⟨.axDistrib A B C⟩
/-- Identity theorem `⊢ A → A`. -/
theorem HilbertClosed.axId (A : IntFormula P) : HilbertClosed ext (A.imp A) :=
  hilbertClosed_iff_nonempty.mpr ⟨.axId A⟩
/-- Ex falso theorem `⊢ ⊥ → A`. -/
theorem HilbertClosed.axBot (A : IntFormula P) : HilbertClosed ext (IntFormula.bot.imp A) :=
  hilbertClosed_iff_nonempty.mpr ⟨.axBot A⟩
/-- Syntactic verum `⊤ := ⊥ → ⊥` is a theorem of every extension. -/
theorem HilbertClosed.top : HilbertClosed (P := P) ext IntFormula.top := .axId .bot
/-- Axiom schema `I` is a theorem whenever `.I ∈ ext`. -/
theorem HilbertClosed.axI (h : .I ∈ ext) (A B C : IntFormula P) :
    HilbertClosed ext (axiomISchema A B C) := hilbertClosed_iff_nonempty.mpr ⟨.axI h A B C⟩
/-- Axiom schema `C` is a theorem whenever `.C ∈ ext`. -/
theorem HilbertClosed.axC (h : .C ∈ ext) (A B C : IntFormula P) :
    HilbertClosed ext (axiomCSchema A B C) := hilbertClosed_iff_nonempty.mpr ⟨.axC h A B C⟩
/-- Axiom schema `D` is a theorem whenever `.D ∈ ext`. -/
theorem HilbertClosed.axD (h : .D ∈ ext) (A B C : IntFormula P) :
    HilbertClosed ext (axiomDSchema A B C) := hilbertClosed_iff_nonempty.mpr ⟨.axD h A B C⟩
/-- Axiom schema `\widehat{C}` is a theorem whenever `.hatC ∈ ext`. -/
theorem HilbertClosed.axHatC (h : .hatC ∈ ext) (A B C : IntFormula P) :
    HilbertClosed ext (axiomHatCSchema A B C) := hilbertClosed_iff_nonempty.mpr ⟨.axHatC h A B C⟩
/-- Axiom schema `\widehat{D}` is a theorem whenever `.hatD ∈ ext`. -/
theorem HilbertClosed.axHatD (h : .hatD ∈ ext) (A B C : IntFormula P) :
    HilbertClosed ext (axiomHatDSchema A B C) := hilbertClosed_iff_nonempty.mpr ⟨.axHatD h A B C⟩
/-- Modus ponens on theorems. -/
theorem HilbertClosed.mp (hA : HilbertClosed ext A) (hAB : HilbertClosed ext (A.imp B)) :
    HilbertClosed ext B :=
  let ⟨d₁⟩ := hilbertClosed_iff_nonempty.mp hA; let ⟨d₂⟩ := hilbertClosed_iff_nonempty.mp hAB
  hilbertClosed_iff_nonempty.mpr ⟨.mp d₁ d₂⟩
/-- A fortiori rule on theorems: `⊢ A` implies `⊢ B → A`. -/
theorem HilbertClosed.af (B : IntFormula P) (hA : HilbertClosed ext A) :
    HilbertClosed ext (B.imp A) :=
  let ⟨d⟩ := hilbertClosed_iff_nonempty.mp hA; hilbertClosed_iff_nonempty.mpr ⟨.af B d⟩
/-- Implication transitivity rule on theorems. -/
theorem HilbertClosed.impTrans (h₁ : HilbertClosed ext (A.imp B))
    (h₂ : HilbertClosed ext (B.imp C)) : HilbertClosed ext (A.imp C) :=
  let ⟨d₁⟩ := hilbertClosed_iff_nonempty.mp h₁; let ⟨d₂⟩ := hilbertClosed_iff_nonempty.mp h₂
  hilbertClosed_iff_nonempty.mpr ⟨.impTrans d₁ d₂⟩
/-- Right conjunction introduction under a common antecedent on theorems. -/
theorem HilbertClosed.impAnd (h₁ : HilbertClosed ext (A.imp B))
    (h₂ : HilbertClosed ext (A.imp C)) : HilbertClosed ext (A.imp (B.and C)) :=
  let ⟨d₁⟩ := hilbertClosed_iff_nonempty.mp h₁; let ⟨d₂⟩ := hilbertClosed_iff_nonempty.mp h₂
  hilbertClosed_iff_nonempty.mpr ⟨.impAnd d₁ d₂⟩
/-- Left disjunction elimination rule on theorems. -/
theorem HilbertClosed.orImp (h₁ : HilbertClosed ext (A.imp C))
    (h₂ : HilbertClosed ext (B.imp C)) : HilbertClosed ext ((A.or B).imp C) :=
  let ⟨d₁⟩ := hilbertClosed_iff_nonempty.mp h₁; let ⟨d₂⟩ := hilbertClosed_iff_nonempty.mp h₂
  hilbertClosed_iff_nonempty.mpr ⟨.orImp d₁ d₂⟩
/-- Conjunction introduction on theorems. -/
theorem HilbertClosed.andIntro (hA : HilbertClosed ext A) (hB : HilbertClosed ext B) :
    HilbertClosed ext (A.and B) :=
  let ⟨d₁⟩ := hilbertClosed_iff_nonempty.mp hA; let ⟨d₂⟩ := hilbertClosed_iff_nonempty.mp hB
  ⟨∅ ∪ ∅, by simp, ⟨.andIntro d₁ d₂⟩⟩
/-- Left conjunction elimination on theorems. -/
theorem HilbertClosed.andElimLeft (h : HilbertClosed ext (A.and B)) : HilbertClosed ext A :=
  h.mp (.axAndLeft A B)
/-- Right conjunction elimination on theorems. -/
theorem HilbertClosed.andElimRight (h : HilbertClosed ext (A.and B)) : HilbertClosed ext B :=
  h.mp (.axAndRight A B)
/-- Bi-implication congruence for implication on theorems. -/
theorem HilbertClosed.impCongr (h₁ : HilbertClosed ext (A.biimp B))
    (h₂ : HilbertClosed ext (C.biimp D)) : HilbertClosed ext ((A.imp C).biimp (B.imp D)) :=
  let ⟨d₁⟩ := hilbertClosed_iff_nonempty.mp h₁; let ⟨d₂⟩ := hilbertClosed_iff_nonempty.mp h₂
  hilbertClosed_iff_nonempty.mpr ⟨.impCongr d₁ d₂⟩
/-- Extension rule `N` on theorems when `.N ∈ ext`. -/
theorem HilbertClosed.ruleN (h : .N ∈ ext) (h₁ : HilbertClosed ext (A.imp (B.or C)))
    (h₂ : HilbertClosed ext (C.imp (A.or D))) (h₃ : HilbertClosed ext ((A.and D).imp B))
    (h₄ : HilbertClosed ext ((C.and B).imp D)) : HilbertClosed ext ((A.imp B).biimp (C.imp D)) :=
  let ⟨d₁⟩ := hilbertClosed_iff_nonempty.mp h₁; let ⟨d₂⟩ := hilbertClosed_iff_nonempty.mp h₂
  let ⟨d₃⟩ := hilbertClosed_iff_nonempty.mp h₃; let ⟨d₄⟩ := hilbertClosed_iff_nonempty.mp h₄
  hilbertClosed_iff_nonempty.mpr ⟨.ruleN h d₁ d₂ d₃ d₄⟩
/-- Extension rule `N_2` on theorems when `.N2 ∈ ext`. -/
theorem HilbertClosed.ruleN2 (h : .N2 ∈ ext) (h₁ : HilbertClosed ext (C.imp (A.or D)))
    (h₂ : HilbertClosed ext ((C.and B).imp D)) : HilbertClosed ext ((A.imp B).imp (C.imp D)) :=
  let ⟨d₁⟩ := hilbertClosed_iff_nonempty.mp h₁; let ⟨d₂⟩ := hilbertClosed_iff_nonempty.mp h₂
  hilbertClosed_iff_nonempty.mpr ⟨.ruleN2 h d₁ d₂⟩

/-- A bi-implication `A ↔ B` is a theorem iff both `A → B` and `B → A` are theorems. -/
@[simp, grind =] theorem hilbertClosed_biimp_iff :
    HilbertClosed ext (A.biimp B) ↔ HilbertClosed ext (A.imp B) ∧ HilbertClosed ext (B.imp A) :=
  ⟨fun h ↦ ⟨h.andElimLeft, h.andElimRight⟩, fun ⟨h₁, h₂⟩ ↦ h₁.andIntro h₂⟩
/-- Reflexivity of provable bi-implication `⊢ A ↔ A`. -/
theorem HilbertClosed.biimp_refl (A : IntFormula P) : HilbertClosed ext (A.biimp A) :=
  hilbertClosed_biimp_iff.mpr ⟨.axId A, .axId A⟩
/-- Symmetry of provable bi-implication. -/
theorem HilbertClosed.biimp_symm (h : HilbertClosed ext (A.biimp B)) :
    HilbertClosed ext (B.biimp A) :=
  let ⟨h₁, h₂⟩ := hilbertClosed_biimp_iff.mp h; hilbertClosed_biimp_iff.mpr ⟨h₂, h₁⟩
/-- Transitivity of provable bi-implication. -/
theorem HilbertClosed.biimp_trans (h₁ : HilbertClosed ext (A.biimp B))
    (h₂ : HilbertClosed ext (B.biimp C)) : HilbertClosed ext (A.biimp C) :=
  let ⟨hAB, hBA⟩ := hilbertClosed_biimp_iff.mp h₁
  let ⟨hBC, hCB⟩ := hilbertClosed_biimp_iff.mp h₂
  hilbertClosed_biimp_iff.mpr ⟨hAB.impTrans hBC, hCB.impTrans hBA⟩
/-- Consequent replacement in an implication under provable bi-implication `⊢ B ↔ D`. -/
theorem HilbertClosed.impCongrRight (A : IntFormula P) (hBD : HilbertClosed ext (B.biimp D)) :
    HilbertClosed ext ((A.imp B).imp (A.imp D)) :=
  (hilbertClosed_biimp_iff.mp (HilbertClosed.impCongr (.biimp_refl A) hBD)).1
/-- Antecedent replacement in an implication under provable bi-implication `⊢ B ↔ D`. -/
theorem HilbertClosed.impCongrLeft (A : IntFormula P) (hBD : HilbertClosed ext (B.biimp D)) :
    HilbertClosed ext ((B.imp A).imp (D.imp A)) :=
  (hilbertClosed_biimp_iff.mp (HilbertClosed.impCongr hBD (.biimp_refl A))).1
/-- Commutativity of conjunction as a theorematic implication `⊢ (A ∧ B) → (B ∧ A)`. -/
theorem HilbertClosed.and_comm_imp (A B : IntFormula P) :
    HilbertClosed ext ((A.and B).imp (B.and A)) :=
  (HilbertClosed.axAndRight A B).impAnd (.axAndLeft A B)
/-- Commutativity of conjunction as a theorematic bi-implication `⊢ (A ∧ B) ↔ (B ∧ A)`. -/
theorem HilbertClosed.and_comm_biimp (A B : IntFormula P) :
    HilbertClosed ext ((A.and B).biimp (B.and A)) :=
  hilbertClosed_biimp_iff.mpr ⟨.and_comm_imp A B, .and_comm_imp B A⟩
/-- Commutativity of disjunction as a theorematic implication `⊢ (A ∨ B) → (B ∨ A)`. -/
theorem HilbertClosed.or_comm_imp (A B : IntFormula P) :
    HilbertClosed ext ((A.or B).imp (B.or A)) :=
  (HilbertClosed.axOrRight B A).orImp (.axOrLeft B A)
/-- Commutativity of disjunction as a theorematic bi-implication `⊢ (A ∨ B) ↔ (B ∨ A)`. -/
theorem HilbertClosed.or_comm_biimp (A B : IntFormula P) :
    HilbertClosed ext ((A.or B).biimp (B.or A)) :=
  hilbertClosed_biimp_iff.mpr ⟨.or_comm_imp A B, .or_comm_imp B A⟩
/-- Absorption into conjunction: `⊢ E → B` yields `⊢ E ↔ (E ∧ B)`. -/
theorem HilbertClosed.biimp_and_self_of_imp (h : HilbertClosed ext (E.imp B)) :
    HilbertClosed ext (E.biimp (E.and B)) :=
  hilbertClosed_biimp_iff.mpr ⟨(HilbertClosed.axId E).impAnd h, .axAndLeft E B⟩
/-- Absorption into disjunction: `⊢ A → B` yields `⊢ (A ∨ B) ↔ B`. -/
theorem HilbertClosed.biimp_or_self_of_imp (h : HilbertClosed ext (A.imp B)) :
    HilbertClosed ext ((A.or B).biimp B) :=
  hilbertClosed_biimp_iff.mpr ⟨h.orImp (.axId B), .axOrRight A B⟩
/-- Right monotonicity `(C → E) → (C → B)` derived from `⊢ E → B` when `.hatC ∈ ext`. -/
theorem HilbertClosed.imp_mono_right_of_hatC (hHatC : .hatC ∈ ext) (C : IntFormula P)
    (hEB : HilbertClosed ext (E.imp B)) : HilbertClosed ext ((C.imp E).imp (C.imp B)) :=
  ((HilbertClosed.impCongrRight C hEB.biimp_and_self_of_imp).impTrans
    (.axHatC hHatC C E B)).impTrans (.axAndRight (C.imp E) (C.imp B))
/-- Left antitonicity `(B → C) → (A → C)` derived from `⊢ A → B` when `.hatD ∈ ext`. -/
theorem HilbertClosed.imp_anti_left_of_hatD (hHatD : .hatD ∈ ext) (C : IntFormula P)
    (hAB : HilbertClosed ext (A.imp B)) : HilbertClosed ext ((B.imp C).imp (A.imp C)) :=
  ((HilbertClosed.impCongrLeft C hAB.biimp_or_self_of_imp.biimp_symm).impTrans
    (.axHatD hHatD A B C)).impTrans (.axAndLeft (A.imp C) (B.imp C))
/-- Natural-deduction-oriented wrapper for rule `N` when `.N ∈ ext`. -/
theorem HilbertClosed.imp_of_ruleN_premises (hN : .N ∈ ext)
    (h₁ : HilbertClosed ext (E.imp (C.or B))) (h₂ : HilbertClosed ext (D.imp B))
    (h₃ : HilbertClosed ext (C.imp (E.or D))) (h₄ : HilbertClosed ext (B.imp D)) :
    HilbertClosed ext ((E.imp B).imp (C.imp D)) :=
  (hilbertClosed_biimp_iff.mp (HilbertClosed.ruleN hN (h₁.impTrans (.or_comm_imp C B)) h₃
    ((HilbertClosed.axAndRight E D).impTrans h₂)
    ((HilbertClosed.axAndRight C B).impTrans h₄))).1
/-- Natural-deduction-oriented wrapper for rule `N_2` when `.N2 ∈ ext`. -/
theorem HilbertClosed.imp_of_ruleN2_premises (hN2 : .N2 ∈ ext)
    (h₁ : HilbertClosed ext (C.imp (A.or D))) (h₂ : HilbertClosed ext (B.imp D)) :
    HilbertClosed ext ((A.imp B).imp (C.imp D)) :=
  HilbertClosed.ruleN2 hN2 h₁ ((HilbertClosed.axAndRight C B).impTrans h₂)
/-- Rule `N` is derivable whenever `.N2 ∈ ext`. -/
theorem HilbertClosed.ruleN_of_mem_N2 (hN2 : .N2 ∈ ext)
    (h₁ : HilbertClosed ext (A.imp (B.or C))) (h₂ : HilbertClosed ext (C.imp (A.or D)))
    (h₃ : HilbertClosed ext ((A.and D).imp B)) (h₄ : HilbertClosed ext ((C.and B).imp D)) :
    HilbertClosed ext ((A.imp B).biimp (C.imp D)) :=
  hilbertClosed_biimp_iff.mpr
    ⟨.ruleN2 hN2 h₂ h₄, .ruleN2 hN2 (h₁.impTrans (.or_comm_imp B C)) h₃⟩

/-- Restricted modus ponens on `HilbertProves` when `A → B` is a Hilbert theorem. -/
theorem HilbertProves.mp (hA : HilbertProves ext Γ A) (hAB : HilbertClosed ext (A.imp B)) :
    HilbertProves ext Γ B :=
  let ⟨Δ, hΔ, ⟨d₁⟩⟩ := hA; let ⟨d₂⟩ := hilbertClosed_iff_nonempty.mp hAB; ⟨Δ, hΔ, ⟨.mp d₁ d₂⟩⟩
/-- Unrestricted conjunction introduction on `HilbertProves`. -/
theorem HilbertProves.andIntro (hA : HilbertProves ext Γ A) (hB : HilbertProves ext Γ B) :
    HilbertProves ext Γ (A.and B) :=
  let ⟨Δ₁, hΔ₁, ⟨d₁⟩⟩ := hA; let ⟨Δ₂, hΔ₂, ⟨d₂⟩⟩ := hB
  ⟨Δ₁ ∪ Δ₂, Set.union_subset hΔ₁ hΔ₂, ⟨.andIntro d₁ d₂⟩⟩
/-- Left conjunction elimination on `HilbertProves`. -/
theorem HilbertProves.andElimLeft (h : HilbertProves ext Γ (A.and B)) : HilbertProves ext Γ A :=
  h.mp (.axAndLeft A B)
/-- Right conjunction elimination on `HilbertProves`. -/
theorem HilbertProves.andElimRight (h : HilbertProves ext Γ (A.and B)) : HilbertProves ext Γ B :=
  h.mp (.axAndRight A B)
/-- Left disjunction introduction on `HilbertProves`. -/
theorem HilbertProves.orIntroLeft (B : IntFormula P) (h : HilbertProves ext Γ A) :
    HilbertProves ext Γ (A.or B) := h.mp (.axOrLeft A B)
/-- Right disjunction introduction on `HilbertProves`. -/
theorem HilbertProves.orIntroRight (A : IntFormula P) (h : HilbertProves ext Γ B) :
    HilbertProves ext Γ (A.or B) := h.mp (.axOrRight A B)
/-- Ex falso elimination on `HilbertProves`. -/
theorem HilbertProves.botElim (A : IntFormula P) (h : HilbertProves ext Γ .bot) :
    HilbertProves ext Γ A := h.mp (.axBot A)

/-- Cut / transitivity of local Hilbert consequence: if `Γ ⊢ A` and every assumption in `Γ` is
derivable from `Γ'`, then `Γ' ⊢ A`. -/
theorem HilbertProves.of_forall_proves (h : HilbertProves ext Γ A)
    (hΓ : ∀ C ∈ Γ, HilbertProves ext Γ' C) : HilbertProves ext Γ' A := by
  rcases h with ⟨Δ, hΔ, ⟨d⟩⟩
  refine d.ind_local
    (Motive := fun Δ A ↦ (∀ C ∈ Δ, HilbertProves ext Γ' C) → HilbertProves ext Γ' A)
    (fun hT _ ↦ .of_hilbertClosed hT) (fun C hSub ↦ hSub C (Set.mem_singleton C))
    (fun ih₁ hAB hSub ↦ (ih₁ hSub).mp hAB)
    (fun ih₁ ih₂ hSub ↦ (ih₁ fun C hC ↦ hSub C (Set.mem_union_left _ hC)).andIntro
      (ih₂ fun C hC ↦ hSub C (Set.mem_union_right _ hC))) (fun C hC ↦ hΓ C (hΔ hC))

end RulesAndCombinators

end Derivability

/-! ### Weak Deduction Theorem and Local Disjunction Elimination -/

section WeakDeduction
variable {P : Type u} {ext : Set ExtPrinciple}

/-- General antecedent-lifting principle: if `Γ ⊢ B` and `⊢ M → C` for every `C ∈ Γ`, then
`⊢ M → B`. -/
theorem HilbertProves.imp_of_forall_imp {Γ : Set (IntFormula P)} {M B : IntFormula P}
    (h : HilbertProves ext Γ B) (hM : ∀ C ∈ Γ, HilbertClosed ext (M.imp C)) :
    HilbertClosed ext (M.imp B) := by
  rcases h with ⟨Δ, hΔ, ⟨d⟩⟩
  refine d.ind_local
    (Motive := fun Δ B ↦ (∀ C ∈ Δ, HilbertClosed ext (M.imp C)) → HilbertClosed ext (M.imp B))
    (fun hT _ ↦ .af M hT) (fun C hSub ↦ hSub C (Set.mem_singleton C))
    (fun ih₁ hAB hSub ↦ (ih₁ hSub).impTrans hAB)
    (fun ih₁ ih₂ hSub ↦ (ih₁ fun C hC ↦ hSub C (Set.mem_union_left _ hC)).impAnd
      (ih₂ fun C hC ↦ hSub C (Set.mem_union_right _ hC))) (fun C hC ↦ hM C (hΔ hC))

/-- Single-assumption Weak Deduction Theorem: `{A} ⊢ B` iff `⊢ A → B`. -/
@[simp, grind =] theorem hilbertProves_singleton_iff (ext : Set ExtPrinciple)
    (A B : IntFormula P) : HilbertProves ext {A} B ↔ HilbertClosed ext (A.imp B) :=
  ⟨fun h ↦ h.imp_of_forall_imp fun C hC ↦ Set.mem_singleton_iff.mp hC ▸ .axId C,
   fun h ↦ (HilbertProves.hyp (Set.mem_singleton A)).mp h⟩

/-- Right-associated conjunction fold `A ∧ A₁ ∧ ⋯ ∧ Aₙ` of a head formula `A` and tail list `As`. -/
def conjNonempty (A : IntFormula P) : List (IntFormula P) → IntFormula P
  | [] => A | B :: Bs => A.and (conjNonempty B Bs)
/-- Definitional unfolding of `conjNonempty`. -/
lemma conjNonempty_def (A : IntFormula P) (As : List (IntFormula P)) :
    conjNonempty A As = match As with | [] => A | B :: Bs => A.and (conjNonempty B Bs) := by
  cases As <;> rfl
/-- `conjNonempty A []` simplifies to `A`. -/
@[simp, grind =] lemma conjNonempty_nil (A : IntFormula P) : conjNonempty A [] = A := rfl
/-- `conjNonempty A (B :: Bs)` simplifies to `A.and (conjNonempty B Bs)`. -/
@[simp, grind =] lemma conjNonempty_cons (A B : IntFormula P) (Bs : List (IntFormula P)) :
    conjNonempty A (B :: Bs) = A.and (conjNonempty B Bs) := rfl

/-- Every member of `A :: As` is implied as a Hilbert theorem by `conjNonempty A As`. -/
theorem hilbertClosed_conjNonempty_imp_of_mem {A C : IntFormula P} {As : List (IntFormula P)}
    (hC : C ∈ A :: As) : HilbertClosed ext ((conjNonempty A As).imp C) := by
  induction As generalizing A with
  | nil => simp only [List.mem_singleton] at hC; subst hC; exact .axId C
  | cons B Bs ih =>
    rcases List.mem_cons.mp hC with rfl | hmem
    · exact .axAndLeft C (conjNonempty B Bs)
    · exact (HilbertClosed.axAndRight A (conjNonempty B Bs)).impTrans (ih hmem)

/-- `conjNonempty A As` is locally derivable from `{X | X ∈ A :: As}`. -/
theorem hilbertProves_conjNonempty (A : IntFormula P) (As : List (IntFormula P)) :
    HilbertProves ext {X | X ∈ A :: As} (conjNonempty A As) := by
  induction As generalizing A with
  | nil => exact .hyp (by simp)
  | cons B Bs ih =>
    refine (HilbertProves.hyp (by simp)).andIntro ((ih B).mono fun X hX ↦ ?_)
    simp only [Set.mem_ofPred_eq, List.mem_cons] at hX ⊢; exact .inr hX

/-- Finite-assumption Weak Deduction Theorem: `{X | X ∈ A :: As} ⊢ B` iff
`⊢ (conjNonempty A As) → B`. -/
theorem hilbertProves_setOf_mem_cons_iff (ext : Set ExtPrinciple) (A : IntFormula P)
    (As : List (IntFormula P)) (B : IntFormula P) :
    HilbertProves ext {X | X ∈ A :: As} B ↔ HilbertClosed ext ((conjNonempty A As).imp B) :=
  ⟨fun h ↦ h.imp_of_forall_imp fun _ hC ↦ hilbertClosed_conjNonempty_imp_of_mem hC,
   fun h ↦ (hilbertProves_conjNonempty A As).mp h⟩

/-- Two-assumption Weak Deduction Theorem: `{A, B} ⊢ C` iff `⊢ (A ∧ B) → C`. -/
theorem hilbertProves_pair_iff (ext : Set ExtPrinciple) (A B C : IntFormula P) :
    HilbertProves ext {A, B} C ↔ HilbertClosed ext ((A.and B).imp C) := by
  have hSet : ({A, B} : Set (IntFormula P)) = {X | X ∈ [A, B]} := by ext X; simp
  rw [hSet, hilbertProves_setOf_mem_cons_iff, conjNonempty_cons, conjNonempty_nil]

/-- Local assumption-extraction theorem for `insert A Γ`: `insert A Γ ⊢ C` iff there exists `G`
with `Γ ⊢ G` and `⊢ (G ∧ A) → C`. -/
theorem hilbertProves_insert_iff (ext : Set ExtPrinciple) (Γ : Set (IntFormula P))
    (A C : IntFormula P) :
    HilbertProves ext (insert A Γ) C ↔
      ∃ G : IntFormula P, HilbertProves ext Γ G ∧ HilbertClosed ext ((G.and A).imp C) := by
  constructor
  · rintro ⟨Δ, hΔ, ⟨d⟩⟩
    classical
    refine d.ind_local (Motive := fun Δ C ↦ Δ ⊆ insert A Γ →
        ∃ G : IntFormula P, HilbertProves ext Γ G ∧ HilbertClosed ext ((G.and A).imp C))
      (fun hT _ ↦ ⟨.top, .of_hilbertClosed .top, .af _ hT⟩) (fun X hSub ↦ ?_)
      (fun ih₁ hBC hSub ↦ let ⟨G, hG, hGA⟩ := ih₁ hSub; ⟨G, hG, hGA.impTrans hBC⟩)
      (fun ih₁ ih₂ hSub ↦ ?_) hΔ
    · rcases Set.mem_insert_iff.mp (hSub (Set.mem_singleton X)) with rfl | hX
      · exact ⟨.top, .of_hilbertClosed .top, .axAndRight .top X⟩
      · exact ⟨X, .hyp hX, .axAndLeft X A⟩
    · rcases ih₁ (Set.subset_union_left.trans hSub) with ⟨G₁, hG₁, h₁⟩
      rcases ih₂ (Set.subset_union_right.trans hSub) with ⟨G₂, hG₂, h₂⟩
      have hL : HilbertClosed ext (((G₁.and G₂).and A).imp (G₁.and A)) :=
        ((HilbertClosed.axAndLeft (G₁.and G₂) A).impTrans (.axAndLeft G₁ G₂)).impAnd
          (.axAndRight (G₁.and G₂) A)
      have hR : HilbertClosed ext (((G₁.and G₂).and A).imp (G₂.and A)) :=
        ((HilbertClosed.axAndLeft (G₁.and G₂) A).impTrans (.axAndRight G₁ G₂)).impAnd
          (.axAndRight (G₁.and G₂) A)
      exact ⟨G₁.and G₂, hG₁.andIntro hG₂, (hL.impTrans h₁).impAnd (hR.impTrans h₂)⟩
  · rintro ⟨G, hG, hGA⟩
    exact ((hG.mono (Set.subset_insert A Γ)).andIntro (.hyp (Set.mem_insert A Γ))).mp hGA

/-- Local disjunction elimination in `HilbertProves` via conjunction-disjunction distributivity. -/
theorem HilbertProves.orElim {Γ : Set (IntFormula P)} {A B C : IntFormula P}
    (hOr : HilbertProves ext Γ (A.or B)) (hA : HilbertProves ext (insert A Γ) C)
    (hB : HilbertProves ext (insert B Γ) C) : HilbertProves ext Γ C := by
  rcases (hilbertProves_insert_iff ext Γ A C).mp hA with ⟨G₁, hG₁, h₁⟩
  rcases (hilbertProves_insert_iff ext Γ B C).mp hB with ⟨G₂, hG₂, h₂⟩
  let G := G₁.and G₂
  have hGA : HilbertClosed ext ((G.and A).imp C) :=
    (((HilbertClosed.axAndLeft G A).impTrans (.axAndLeft G₁ G₂)).impAnd
      (.axAndRight G A)).impTrans h₁
  have hGB : HilbertClosed ext ((G.and B).imp C) :=
    (((HilbertClosed.axAndLeft G B).impTrans (.axAndRight G₁ G₂)).impAnd
      (.axAndRight G B)).impTrans h₂
  exact ((hG₁.andIntro hG₂).andIntro hOr).mp
    ((HilbertClosed.axDistrib G A B).impTrans (hGA.orImp hGB))

end WeakDeduction

/-! ### Bounded Distributive Lattice Algebraic Semantics (`WFModel`) and Separating Models -/

/-- Algebraic model for `WF` over a bounded distributive lattice `L`: an implication operation
`impOp : L → L → L` satisfying `impOp a b = ⊤ ↔ a ≤ b`. -/
@[ext]
structure WFModel (L : Type v) [DistribLattice L] [BoundedOrder L] where
  /-- Algebraic interpretation of subintuitionistic implication `→`. -/
  impOp : L → L → L
  /-- An implication evaluates to `⊤` if and only if the antecedent is below the consequent. -/
  impOp_eq_top_iff : ∀ a b : L, impOp a b = ⊤ ↔ a ≤ b

namespace WFModel
section Evaluation
variable {P : Type u} {L : Type v} [DistribLattice L] [BoundedOrder L]

/-- Recursive formula evaluation in `M : WFModel L` under atomic valuation `v : P → L`. -/
def eval (M : WFModel L) (v : P → L) : IntFormula P → L
  | .var p => v p | .bot => ⊥ | .and A B => M.eval v A ⊓ M.eval v B
  | .or A B => M.eval v A ⊔ M.eval v B | .imp A B => M.impOp (M.eval v A) (M.eval v B)

variable (M : WFModel L) (v : P → L)
/-- Definitional unfolding of `WFModel.eval`. -/
lemma eval_def (A : IntFormula P) :
    M.eval v A = match A with
      | .var p => v p | .bot => ⊥ | .and B C => M.eval v B ⊓ M.eval v C
      | .or B C => M.eval v B ⊔ M.eval v C | .imp B C => M.impOp (M.eval v B) (M.eval v C) := by
  cases A <;> rfl
/-- Evaluation of an atomic variable `var p`. -/
@[simp, grind =] lemma eval_var (p : P) : M.eval v (.var p) = v p := rfl
/-- Evaluation of falsum `bot`. -/
@[simp, grind =] lemma eval_bot : M.eval v .bot = ⊥ := rfl
/-- Evaluation of conjunction `A.and B`. -/
@[simp, grind =] lemma eval_and (A B : IntFormula P) :
    M.eval v (A.and B) = M.eval v A ⊓ M.eval v B := rfl
/-- Evaluation of disjunction `A.or B`. -/
@[simp, grind =] lemma eval_or (A B : IntFormula P) :
    M.eval v (A.or B) = M.eval v A ⊔ M.eval v B := rfl
/-- Evaluation of implication `A.imp B`. -/
@[simp, grind =] lemma eval_imp (A B : IntFormula P) :
    M.eval v (A.imp B) = M.impOp (M.eval v A) (M.eval v B) := rfl
/-- Evaluation of syntactic verum `IntFormula.top` is `⊤`. -/
@[simp, grind =] lemma eval_top : M.eval v .top = ⊤ := (M.impOp_eq_top_iff ⊥ ⊥).mpr le_rfl
/-- Evaluation of bi-implication `A.biimp B`. -/
@[simp, grind =] lemma eval_biimp (A B : IntFormula P) :
    M.eval v (A.biimp B) = M.impOp (M.eval v A) (M.eval v B) ⊓ M.impOp (M.eval v B) (M.eval v A) :=
  rfl
/-- `M.eval v (A.imp B) = ⊤` iff `M.eval v A ≤ M.eval v B`. -/
lemma eval_imp_eq_top_iff (A B : IntFormula P) :
    M.eval v (A.imp B) = ⊤ ↔ M.eval v A ≤ M.eval v B := M.impOp_eq_top_iff (M.eval v A) (M.eval v B)
/-- `M.eval v (A.biimp B) = ⊤` iff `M.eval v A = M.eval v B`. -/
lemma eval_biimp_eq_top_iff (A B : IntFormula P) :
    M.eval v (A.biimp B) = ⊤ ↔ M.eval v A = M.eval v B := by
  rw [eval_biimp, inf_eq_top_iff, M.impOp_eq_top_iff, M.impOp_eq_top_iff, le_antisymm_iff]

end Evaluation
section Soundness
variable {P : Type u} {L : Type v} [DistribLattice L] [BoundedOrder L]

/-- Algebraic validity of an extension principle `e : ExtPrinciple` in `M : WFModel L`. -/
def ValidatesExt (M : WFModel L) : ExtPrinciple → Prop
  | .I => ∀ a b c : L, M.impOp a b ⊓ M.impOp b c ≤ M.impOp a c
  | .C => ∀ a b c : L, M.impOp a b ⊓ M.impOp a c ≤ M.impOp a (b ⊓ c)
  | .D => ∀ a b c : L, M.impOp a c ⊓ M.impOp b c ≤ M.impOp (a ⊔ b) c
  | .hatC => ∀ a b c : L, M.impOp a (b ⊓ c) ≤ M.impOp a b ⊓ M.impOp a c
  | .hatD => ∀ a b c : L, M.impOp (a ⊔ b) c ≤ M.impOp a c ⊓ M.impOp b c
  | .N => ∀ a b c d : L,
      a ≤ b ⊔ c → c ≤ a ⊔ d → a ⊓ d ≤ b → c ⊓ b ≤ d → M.impOp a b = M.impOp c d
  | .N2 => ∀ a b c d : L, c ≤ a ⊔ d → c ⊓ b ≤ d → M.impOp a b ≤ M.impOp c d
/-- Definitional unfolding of `WFModel.ValidatesExt`. -/
lemma validatesExt_def (M : WFModel L) (e : ExtPrinciple) :
    M.ValidatesExt e = match e with
      | .I => ∀ a b c : L, M.impOp a b ⊓ M.impOp b c ≤ M.impOp a c
      | .C => ∀ a b c : L, M.impOp a b ⊓ M.impOp a c ≤ M.impOp a (b ⊓ c)
      | .D => ∀ a b c : L, M.impOp a c ⊓ M.impOp b c ≤ M.impOp (a ⊔ b) c
      | .hatC => ∀ a b c : L, M.impOp a (b ⊓ c) ≤ M.impOp a b ⊓ M.impOp a c
      | .hatD => ∀ a b c : L, M.impOp (a ⊔ b) c ≤ M.impOp a c ⊓ M.impOp b c
      | .N => ∀ a b c d : L,
          a ≤ b ⊔ c → c ≤ a ⊔ d → a ⊓ d ≤ b → c ⊓ b ≤ d → M.impOp a b = M.impOp c d
      | .N2 => ∀ a b c d : L, c ≤ a ⊔ d → c ⊓ b ≤ d → M.impOp a b ≤ M.impOp c d := by
  cases e <;> rfl
/-- Characterization of `M.ValidatesExt .I`. -/
@[simp, grind =] lemma validatesExt_I (M : WFModel L) :
    M.ValidatesExt .I ↔ ∀ a b c : L, M.impOp a b ⊓ M.impOp b c ≤ M.impOp a c := Iff.rfl
/-- Characterization of `M.ValidatesExt .C`. -/
@[simp, grind =] lemma validatesExt_C (M : WFModel L) :
    M.ValidatesExt .C ↔ ∀ a b c : L, M.impOp a b ⊓ M.impOp a c ≤ M.impOp a (b ⊓ c) := Iff.rfl
/-- Characterization of `M.ValidatesExt .D`. -/
@[simp, grind =] lemma validatesExt_D (M : WFModel L) :
    M.ValidatesExt .D ↔ ∀ a b c : L, M.impOp a c ⊓ M.impOp b c ≤ M.impOp (a ⊔ b) c := Iff.rfl
/-- Characterization of `M.ValidatesExt .hatC`. -/
@[simp, grind =] lemma validatesExt_hatC (M : WFModel L) :
    M.ValidatesExt .hatC ↔ ∀ a b c : L, M.impOp a (b ⊓ c) ≤ M.impOp a b ⊓ M.impOp a c := Iff.rfl
/-- Characterization of `M.ValidatesExt .hatD`. -/
@[simp, grind =] lemma validatesExt_hatD (M : WFModel L) :
    M.ValidatesExt .hatD ↔ ∀ a b c : L, M.impOp (a ⊔ b) c ≤ M.impOp a c ⊓ M.impOp b c := Iff.rfl
/-- Characterization of `M.ValidatesExt .N`. -/
@[simp, grind =] lemma validatesExt_N (M : WFModel L) :
    M.ValidatesExt .N ↔ ∀ a b c d : L,
      a ≤ b ⊔ c → c ≤ a ⊔ d → a ⊓ d ≤ b → c ⊓ b ≤ d → M.impOp a b = M.impOp c d := Iff.rfl
/-- Characterization of `M.ValidatesExt .N2`. -/
@[simp, grind =] lemma validatesExt_N2 (M : WFModel L) :
    M.ValidatesExt .N2 ↔ ∀ a b c d : L, c ≤ a ⊔ d → c ⊓ b ≤ d → M.impOp a b ≤ M.impOp c d := Iff.rfl

/-- Local algebraic soundness on derivation trees: if `M` validates every `e ∈ ext` and `g` bounds
every open assumption in `Δ`, then `g ≤ M.eval v A`. -/
theorem le_eval_of_hilbertDeriv (M : WFModel L) {ext : Set ExtPrinciple}
    (hExt : ∀ e ∈ ext, M.ValidatesExt e) (v : P → L) {Δ : Set (IntFormula P)} {A : IntFormula P}
    (d : HilbertDeriv ext Δ A) : ∀ {g : L}, (∀ C ∈ Δ, g ≤ M.eval v C) → g ≤ M.eval v A := by
  have hTop : ∀ {X : IntFormula P},
      (∀ {g : L}, (∀ C ∈ (∅ : Set (IntFormula P)), g ≤ M.eval v C) → g ≤ M.eval v X) →
      M.eval v X = ⊤ := fun ih ↦ top_le_iff.mp (ih fun C hC ↦ (Set.notMem_empty C hC).elim)
  have ofTop : ∀ {X : IntFormula P}, M.eval v X = ⊤ →
      ∀ {g : L}, (∀ C ∈ (∅ : Set (IntFormula P)), g ≤ M.eval v C) → g ≤ M.eval v X :=
    fun hX _ _ ↦ le_top.trans_eq hX.symm
  have impTop : ∀ {X Y : IntFormula P}, M.eval v X ≤ M.eval v Y →
      ∀ {g : L}, (∀ C ∈ (∅ : Set (IntFormula P)), g ≤ M.eval v C) → g ≤ M.eval v (X.imp Y) :=
    fun hXY ↦ ofTop ((M.eval_imp_eq_top_iff v _ _).mpr hXY)
  have unImp : ∀ {X Y : IntFormula P},
      (∀ {g : L}, (∀ C ∈ (∅ : Set (IntFormula P)), g ≤ M.eval v C) → g ≤ M.eval v (X.imp Y)) →
      M.eval v X ≤ M.eval v Y := fun ih ↦ (M.eval_imp_eq_top_iff v _ _).mp (hTop ih)
  induction d with
  | hyp C => exact fun h ↦ h C (Set.mem_singleton C)
  | axOrLeft _ _ => apply impTop; exact le_sup_left
  | axOrRight _ _ => apply impTop; exact le_sup_right
  | axAndLeft _ _ => apply impTop; exact inf_le_left
  | axAndRight _ _ => apply impTop; exact inf_le_right
  | axDistrib A B C =>
    apply impTop; exact le_of_eq (inf_sup_left (M.eval v A) (M.eval v B) (M.eval v C))
  | axId _ => apply impTop; exact le_rfl
  | axBot _ => apply impTop; exact bot_le
  | axI hI A B C => apply impTop; exact hExt .I hI (M.eval v A) (M.eval v B) (M.eval v C)
  | axC hC A B C => apply impTop; exact hExt .C hC (M.eval v A) (M.eval v B) (M.eval v C)
  | axD hD A B C => apply impTop; exact hExt .D hD (M.eval v A) (M.eval v B) (M.eval v C)
  | axHatC h A B C => apply impTop; exact hExt .hatC h (M.eval v A) (M.eval v B) (M.eval v C)
  | axHatD h A B C => apply impTop; exact hExt .hatD h (M.eval v A) (M.eval v B) (M.eval v C)
  | mp _ _ ih₁ ih₂ => exact fun hg ↦ (ih₁ hg).trans (unImp ih₂)
  | af _ _ ih => apply impTop; exact hTop ih ▸ le_top
  | impTrans _ _ ih₁ ih₂ => apply impTop; exact (unImp ih₁).trans (unImp ih₂)
  | impAnd _ _ ih₁ ih₂ => apply impTop; exact le_inf (unImp ih₁) (unImp ih₂)
  | orImp _ _ ih₁ ih₂ => apply impTop; exact sup_le (unImp ih₁) (unImp ih₂)
  | andIntro _ _ ih₁ ih₂ =>
    exact fun hg ↦ le_inf (ih₁ fun C hC ↦ hg C (Set.mem_union_left _ hC))
      (ih₂ fun C hC ↦ hg C (Set.mem_union_right _ hC))
  | @impCongr A B C D _ _ ih₁ ih₂ =>
    intro g; have hAB := (M.eval_biimp_eq_top_iff v A B).mp (hTop ih₁)
    have hCD := (M.eval_biimp_eq_top_iff v C D).mp (hTop ih₂)
    exact ofTop ((M.eval_biimp_eq_top_iff v (A.imp C) (B.imp D)).mpr (by simp [hAB, hCD]))
  | @ruleN hN A B C D _ _ _ _ ih₁ ih₂ ih₃ ih₄ =>
    exact ofTop ((M.eval_biimp_eq_top_iff v (A.imp B) (C.imp D)).mpr
      (hExt .N hN (M.eval v A) (M.eval v B) (M.eval v C) (M.eval v D)
        (unImp ih₁) (unImp ih₂) (unImp ih₃) (unImp ih₄)))
  | @ruleN2 hN2 A B C D _ _ ih₁ ih₂ =>
    apply impTop
    exact hExt .N2 hN2 (M.eval v A) (M.eval v B) (M.eval v C) (M.eval v D) (unImp ih₁) (unImp ih₂)

/-- General local soundness of `HilbertProves ext Γ A` in any `WFModel` validating all `e ∈ ext`. -/
theorem le_eval_of_hilbertProves (M : WFModel L) {ext : Set ExtPrinciple}
    (hExt : ∀ e ∈ ext, M.ValidatesExt e) (v : P → L) {Γ : Set (IntFormula P)} {A : IntFormula P}
    (h : HilbertProves ext Γ A) {g : L} (hg : ∀ C ∈ Γ, g ≤ M.eval v C) : g ≤ M.eval v A :=
  let ⟨_, hΔ, ⟨d⟩⟩ := h; M.le_eval_of_hilbertDeriv hExt v d fun C hC ↦ hg C (hΔ hC)
/-- Unconditional local soundness of base `WF` (`ext = ∅`) in every `WFModel`. -/
theorem le_eval_of_hilbertProves_wf (M : WFModel L) (v : P → L) {Γ : Set (IntFormula P)}
    {A : IntFormula P} (h : HilbertProves extWF Γ A) {g : L} (hg : ∀ C ∈ Γ, g ≤ M.eval v C) :
    g ≤ M.eval v A := M.le_eval_of_hilbertProves (fun _ he ↦ False.elim he) v h hg
/-- Soundness of `HilbertClosed ext A`: `M.eval v A = ⊤` whenever `M` validates all `e ∈ ext`. -/
theorem eval_eq_top_of_hilbertClosed (M : WFModel L) {ext : Set ExtPrinciple}
    (hExt : ∀ e ∈ ext, M.ValidatesExt e) (v : P → L) {A : IntFormula P}
    (h : HilbertClosed ext A) : M.eval v A = ⊤ :=
  top_le_iff.mp (M.le_eval_of_hilbertProves hExt v h fun C hC ↦ (Set.notMem_empty C hC).elim)
/-- Unconditional theorem soundness for base `WF` in every `WFModel`. -/
theorem eval_eq_top_of_hilbertClosed_wf (M : WFModel L) (v : P → L) {A : IntFormula P}
    (h : HilbertClosed extWF A) : M.eval v A = ⊤ :=
  M.eval_eq_top_of_hilbertClosed (fun _ he ↦ False.elim he) v h

end Soundness

/-- Every `WFModel` over a bounded linear order automatically validates `ExtPrinciple.N`. -/
theorem validatesExt_N_of_linearOrder {L : Type v} [LinearOrder L] [BoundedOrder L]
    (M : WFModel L) : M.ValidatesExt .N := by
  intro a b c d h₁ h₂ h₃ h₄
  rcases le_or_gt a b with hab | hba
  · have hcd : c ≤ d := by
      rcases le_or_gt c b with hcb | hbc
      · exact inf_eq_left.mpr hcb ▸ h₄
      · exact (le_sup_iff.mp h₂).resolve_left (not_le_of_gt (hab.trans_lt hbc))
    rw [(M.impOp_eq_top_iff a b).mpr hab, (M.impOp_eq_top_iff c d).mpr hcd]
  · rcases le_or_gt c d with hcd | hdc
    · have hab' : a ≤ b := by
        rcases le_or_gt a d with had | hda
        · exact inf_eq_left.mpr had ▸ h₃
        · exact (le_sup_iff.mp h₁).resolve_right (not_le_of_gt (hcd.trans_lt hda))
      exact (not_le_of_gt hba hab').elim
    · obtain rfl : a = c := le_antisymm
        ((le_sup_iff.mp h₁).resolve_left (not_le_of_gt hba))
        ((le_sup_iff.mp h₂).resolve_right (not_le_of_gt hdc))
      obtain rfl : b = d := le_antisymm
        ((inf_eq_right.mpr hba.le) ▸ h₄) ((inf_eq_right.mpr hdc.le) ▸ h₃)
      rfl

end WFModel

/-! ### Concrete Models, Consistency, and Strict Logic Separations -/

/-- Classical two-element Boolean `WFModel`. -/
def boolWFModel : WFModel Bool where
  impOp a b := !a || b
  impOp_eq_top_iff := by decide
/-- `boolWFModel` validates every extension principle `e : ExtPrinciple`. -/
theorem boolWFModel_validatesExt (e : ExtPrinciple) : boolWFModel.ValidatesExt e := by
  cases e <;> (simp only [WFModel.ValidatesExt, boolWFModel]; decide)
/-- Consistency of every extension `ext : Set ExtPrinciple`: falsum `⊥` is never a theorem. -/
theorem not_hilbertClosed_bot {P : Type u} (ext : Set ExtPrinciple) :
    ¬ HilbertClosed (P := P) ext .bot := fun h ↦ by
  simpa using boolWFModel.eval_eq_top_of_hilbertClosed
    (fun e _ ↦ boolWFModel_validatesExt e) (fun _ ↦ false) h
/-- No atomic variable `var p` is a theorem under any extension set `ext`. -/
theorem not_hilbertClosed_var {P : Type u} (ext : Set ExtPrinciple) (p : P) :
    ¬ HilbertClosed ext (.var p) := fun h ↦ by
  simpa using boolWFModel.eval_eq_top_of_hilbertClosed
    (fun e _ ↦ boolWFModel_validatesExt e) (fun _ ↦ false) h
/-- No negated variable `var p → ⊥` is a theorem under any extension set `ext`. -/
theorem not_hilbertClosed_var_imp_bot {P : Type u} (ext : Set ExtPrinciple) (p : P) :
    ¬ HilbertClosed ext ((IntFormula.var p).imp .bot) := fun h ↦ by
  simpa [boolWFModel] using boolWFModel.eval_eq_top_of_hilbertClosed
    (fun e _ ↦ boolWFModel_validatesExt e) (fun _ ↦ true) h

/-- Four-element lattice `Bool × Bool` equipped with `impOp x y := if x ≤ y then ⊤ else y`. -/
def orderWFModel : WFModel (Bool × Bool) where
  impOp x y := if x ≤ y then (true, true) else y
  impOp_eq_top_iff := by simp only [Prod.forall]; decide
/-- `orderWFModel` validates `.I`, `.D`, `.hatC`, and `.hatD`. -/
theorem orderWFModel_validatesExt {e : ExtPrinciple}
    (he : e ∈ ({.I, .D, .hatC, .hatD} : Set ExtPrinciple)) : orderWFModel.ValidatesExt e := by
  rcases he with rfl | rfl | rfl | rfl <;>
    (simp only [WFModel.ValidatesExt, Prod.forall, orderWFModel]; decide)
/-- Separation of `WFD` (and `WFI`, `WF\widehat{C}`, `WF\widehat{D}`, `WF`) from `WFC`: for `p ≠ q`,
`axiomCSchema (var p) (var p) (var q)` is not provable in `{.I, .D, .hatC, .hatD}`. -/
theorem not_hilbertClosed_axiomC_of_ne {P : Type u} {p q : P} (hpq : p ≠ q) :
    ¬ HilbertClosed {.I, .D, .hatC, .hatD} (axiomCSchema (.var p) (.var p) (.var q)) := by
  classical
  intro h; let v : P → Bool × Bool := fun x ↦ if x = p then (true, false) else (false, true)
  have hvp : v p = (true, false) := by simp [v]
  have hvq : v q = (false, true) := by simp [v, hpq.symm]
  have hTop := orderWFModel.eval_eq_top_of_hilbertClosed (fun _ ↦ orderWFModel_validatesExt) v h
  simp only [axiomCSchema, WFModel.eval_imp, WFModel.eval_and, WFModel.eval_var, hvp, hvq] at hTop
  revert hTop; simp only [orderWFModel]; decide
/-- `WFD` does not prove `axiomCSchema (var p) (var p) (var q)` for `p ≠ q`. -/
theorem not_hilbertClosed_extWFD_axiomC {P : Type u} {p q : P} (hpq : p ≠ q) :
    ¬ HilbertClosed extWFD (axiomCSchema (.var p) (.var p) (.var q)) :=
  fun h ↦ not_hilbertClosed_axiomC_of_ne hpq (h.mono_ext fun e he ↦ by simp_all)
/-- `(A → B) ↔ (A → (A ∧ B))` is a theorem of `WF_N`. -/
theorem hilbertClosed_extWFN_imp_and_self {P : Type u} (A B : IntFormula P) :
    HilbertClosed extWFN ((A.imp B).biimp (A.imp (A.and B))) :=
  HilbertClosed.ruleN rfl (.axOrRight B A) (.axOrLeft A (A.and B))
    ((HilbertClosed.axAndRight A (A.and B)).impTrans (.axAndRight A B)) (.axId (A.and B))
/-- `(A → B) → (A → (A ∧ B))` is a theorem of `WF_N` and `WF_{N_2}`, yet unprovable in
`{.I, .D, .hatC, .hatD}` for `p ≠ q`. -/
theorem not_hilbertClosed_imp_and_self_of_ne {P : Type u} {p q : P} (hpq : p ≠ q) :
    ¬ HilbertClosed {.I, .D, .hatC, .hatD} (((IntFormula.var p).imp (.var q)).imp
        ((IntFormula.var p).imp ((IntFormula.var p).and (.var q)))) := by
  classical
  intro h; let v : P → Bool × Bool := fun x ↦ if x = p then (true, false) else (false, true)
  have hvp : v p = (true, false) := by simp [v]
  have hvq : v q = (false, true) := by simp [v, hpq.symm]
  have hTop := orderWFModel.eval_eq_top_of_hilbertClosed (fun _ ↦ orderWFModel_validatesExt) v h
  simp only [WFModel.eval_imp, WFModel.eval_and, WFModel.eval_var, hvp, hvq] at hTop
  revert hTop; simp only [orderWFModel]; decide

/-- Order-dual `Bool × Bool` model validating `.C` while refuting `axiomDSchema`. -/
def dualOrderWFModel : WFModel (Bool × Bool) where
  impOp x y := if x ≤ y then (true, true) else (!x.1, !x.2)
  impOp_eq_top_iff := by simp only [Prod.forall]; decide
/-- `dualOrderWFModel` validates `.I`, `.C`, `.hatC`, and `.hatD`. -/
theorem dualOrderWFModel_validatesExt {e : ExtPrinciple}
    (he : e ∈ ({.I, .C, .hatC, .hatD} : Set ExtPrinciple)) : dualOrderWFModel.ValidatesExt e := by
  rcases he with rfl | rfl | rfl | rfl <;>
    (simp only [WFModel.ValidatesExt, Prod.forall, dualOrderWFModel]; decide)
/-- Separation of `WFC` from `WFD`: for `p ≠ q`, `axiomDSchema (var p) (var q) (var q)` is not
provable in `extWFC`. -/
theorem not_hilbertClosed_extWFC_axiomD {P : Type u} {p q : P} (hpq : p ≠ q) :
    ¬ HilbertClosed extWFC (axiomDSchema (.var p) (.var q) (.var q)) := by
  classical
  intro h; let v : P → Bool × Bool := fun x ↦ if x = p then (true, false) else (false, true)
  have hvp : v p = (true, false) := by simp [v]
  have hvq : v q = (false, true) := by simp [v, hpq.symm]
  have h' : HilbertClosed {.I, .C, .hatC, .hatD} (axiomDSchema (.var p) (.var q) (.var q)) :=
    h.mono_ext fun e he ↦ by simp_all
  have hTop := dualOrderWFModel.eval_eq_top_of_hilbertClosed
    (fun _ ↦ dualOrderWFModel_validatesExt) v h'
  simp only [axiomDSchema, WFModel.eval_imp, WFModel.eval_and, WFModel.eval_or, WFModel.eval_var,
    hvp, hvq] at hTop
  revert hTop; simp only [dualOrderWFModel]; decide

/-- Three-element chain `Fin 3` with `2 ⇒ 1 = 1`, `1 ⇒ 0 = 1`, and `2 ⇒ 0 = 0`, validating `.N`,
`.C`, `.D`, `.hatC`, and `.hatD` while refuting `axiomISchema`. -/
def fin3NonTransWFModel : WFModel (Fin 3) where
  impOp x y := if x ≤ y then 2 else if x == 2 && y == 0 then 0 else 1
  impOp_eq_top_iff := by decide
/-- `fin3NonTransWFModel` validates `.N`, `.C`, `.D`, `.hatC`, and `.hatD`. -/
theorem fin3NonTransWFModel_validatesExt {e : ExtPrinciple}
    (he : e ∈ ({.N, .C, .D, .hatC, .hatD} : Set ExtPrinciple)) :
    fin3NonTransWFModel.ValidatesExt e := by
  rcases he with rfl | rfl | rfl | rfl | rfl
  · exact fin3NonTransWFModel.validatesExt_N_of_linearOrder
  all_goals simp only [WFModel.ValidatesExt, fin3NonTransWFModel]; decide
/-- Separation of `WF` from `WFI`: for pairwise distinct `p, q, r`,
`axiomISchema (var p) (var q) (var r)` is not provable in `extWF`. -/
theorem not_hilbertClosed_extWF_axiomI {P : Type u} {p q r : P}
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    ¬ HilbertClosed extWF (axiomISchema (.var p) (.var q) (.var r)) := by
  classical
  intro h; let v : P → Fin 3 := fun x ↦ if x = p then 2 else if x = q then 1 else 0
  have hvp : v p = 2 := by simp [v]
  have hvq : v q = 1 := by simp [v, hpq.symm]
  have hvr : v r = 0 := by simp [v, hpr.symm, hqr.symm]
  have hTop := fin3NonTransWFModel.eval_eq_top_of_hilbertClosed_wf v h
  simp only [axiomISchema, WFModel.eval_imp, WFModel.eval_and, WFModel.eval_var,
    hvp, hvq, hvr] at hTop
  revert hTop; simp only [fin3NonTransWFModel]; decide

/-- Three-element chain `Fin 3` with `2 ⇒ 0 = 1`, `1 ⇒ 0 = 0`, and `2 ⇒ 1 = 0`, validating `.N`
while refuting rule `N_2`. -/
def fin3SepN2WFModel : WFModel (Fin 3) where
  impOp x y := if x ≤ y then 2 else if x == 2 && y == 0 then 1 else 0
  impOp_eq_top_iff := by decide
/-- `fin3SepN2WFModel` validates `ExtPrinciple.N`. -/
theorem fin3SepN2WFModel_validatesExt_N : fin3SepN2WFModel.ValidatesExt .N :=
  fin3SepN2WFModel.validatesExt_N_of_linearOrder
/-- `(A → B) → ((A ∧ C) → B)` is a theorem of `WF_{N_2}`. -/
theorem hilbertClosed_extWFN2_imp_and_left {P : Type u} (A B C : IntFormula P) :
    HilbertClosed extWFN2 ((A.imp B).imp ((A.and C).imp B)) :=
  HilbertClosed.ruleN2 rfl
    ((HilbertClosed.axAndLeft A C).impTrans (.axOrLeft A B)) (.axAndRight (A.and C) B)
/-- Strict separation of `WF_N` from `WF_{N_2}`: for pairwise distinct `p, q, r`,
`(var p → var q) → ((var p ∧ var r) → var q)` is provable in `WF_{N_2}` but not in `WF_N`. -/
theorem not_hilbertClosed_extWFN_imp_and_left {P : Type u} {p q r : P}
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    ¬ HilbertClosed extWFN (((IntFormula.var p).imp (.var q)).imp
        (((IntFormula.var p).and (.var r)).imp (.var q))) := by
  classical
  intro h; let v : P → Fin 3 := fun x ↦ if x = p then 2 else if x = r then 1 else 0
  have hvp : v p = 2 := by simp [v]
  have hvq : v q = 0 := by simp [v, hpq.symm, hqr]
  have hvr : v r = 1 := by simp [v, hpr.symm]
  have hTop := fin3SepN2WFModel.eval_eq_top_of_hilbertClosed
    (fun e he ↦ (mem_extWFN e).mp he ▸ fin3SepN2WFModel_validatesExt_N) v h
  simp only [WFModel.eval_imp, WFModel.eval_and, WFModel.eval_var, hvp, hvq, hvr] at hTop
  revert hTop; simp only [fin3SepN2WFModel]; decide

end Papers.arxiv_2412_00459
