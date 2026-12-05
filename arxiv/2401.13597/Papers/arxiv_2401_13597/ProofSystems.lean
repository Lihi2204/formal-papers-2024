module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timo Eckhardt, David J. Pym,
   "Base-extension Semantics for Modal Logic", arXiv:2401.13597 (v1),
   https://arxiv.org/abs/2401.13597. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_13597.KripkeSyntax
public import Mathlib.Data.Fintype.Defs

/-!
# Modal Frame Conditions, Kripke Validity, and Hilbert / Natural Deduction Calculi

Formalization of relational frame-correspondence conditions (`K`, `T`, `4`, `5`), named normal
modal logics (`K`, `KT`, `K4`, `S4`, `K5`, `S5`), Kripke validity and model transport along
bijections, classical and modal Hilbert proof systems, minimal and classical natural deduction
calculi, and the equivalence between classical Hilbert and classical natural deduction provability
from Section 3 and Section 5 of `arXiv:2401.13597v1`.

## Main declarations

- `Papers.arxiv_2401_13597.TableAxiom`, `Papers.arxiv_2401_13597.IsEuclideanRel`,
  `Papers.arxiv_2401_13597.SatisfiesFrameCond`, `Papers.arxiv_2401_13597.IsGammaFrame`,
  `Papers.arxiv_2401_13597.systemK`, `Papers.arxiv_2401_13597.systemKT`,
  `Papers.arxiv_2401_13597.systemK4`, `Papers.arxiv_2401_13597.systemS4`,
  `Papers.arxiv_2401_13597.systemK5`, `Papers.arxiv_2401_13597.systemS5`: modal axiom
  labels, relational frame conditions, and named modal logic systems.
- `Papers.arxiv_2401_13597.ValidInKripkeModel`, `Papers.arxiv_2401_13597.KripkeValidUniv`,
  `Papers.arxiv_2401_13597.KripkeValid`, `Papers.arxiv_2401_13597.KripkeValidZero`,
  `Papers.arxiv_2401_13597.KripkeModel.equivMap`: model truth, universe-polymorphic Kripke
  validity, and transport along world bijections.
- `Papers.arxiv_2401_13597.IsTableAxiomInstance`, `Papers.arxiv_2401_13597.ModalTheorem`,
  `Papers.arxiv_2401_13597.ClassicalHilbert`, `Papers.arxiv_2401_13597.PropClassicalHilbert`,
  `Papers.arxiv_2401_13597.MinimalND`, `Papers.arxiv_2401_13597.ClassicalND`,
  `Papers.arxiv_2401_13597.PropMinimalND`, `Papers.arxiv_2401_13597.PropClassicalND`,
  `Papers.arxiv_2401_13597.classicalHilbert_iff_classicalND`,
  `Papers.arxiv_2401_13597.propClassicalHilbert_iff_propClassicalND`: Hilbert and natural
  deduction proof systems and their equivalence.

## Source correspondence

Corresponds to `modalPTS.tex` (`arXiv:2401.13597v1`):

- Section 3 (`\label{sec:Kripke}`, lines 304–395):
  - Table 1 (`\label{BRA}`, lines 304–324) and Definition 7 (lines 326–328): `TableAxiom`,
    `IsEuclideanRel`, `SatisfiesFrameCond`, `IsGammaFrame`, `systemK`, `systemKT`, `systemK4`,
    `systemS4`, `systemK5`, `systemS5`.
  - `\label{KripkeValidity}` (Definition 8, lines 332–368): `ValidInKripkeModel`,
    `KripkeValidUniv`, `KripkeValid`, `KripkeValidZero`, `ValidKripkeFormulaInModel`,
    `KripkeFormulaValidUniv`, `KripkeFormulaValid`.
  - `\label{HilbertSystem}` (Definition 9, lines 383–395): `IsTableAxiomInstance`, `ModalTheorem`,
    `ClassicalHilbert`, `PropClassicalHilbert`.
- Section 5 (`\label{def:classical-nd}` and `\label{NDHilbert}`, lines 773–814):
  - `\label{def:classical-nd}` (lines 773–804): `MinimalND`, `ClassicalND`, `PropMinimalND`,
    `PropClassicalND`.
  - `\label{NDHilbert}` (Lemma 9, lines 808–814): `ClassicalHilbert.imp_of_insert`,
    `ClassicalHilbert.efq`, `ClassicalHilbert.dne`, `classicalHilbert_iff_classicalND`,
    `propClassicalHilbert_iff_propClassicalND`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_13597

universe u w

/-! ### Frame conditions, named modal logics, and Kripke validity -/

/-- Modal axiom labels (`K`, `T`, `4`, `5`) indexing relational frame restrictions. -/
inductive TableAxiom : Type
  | axK
  | axT
  | axFour
  | axFive
  deriving DecidableEq

/-- `TableAxiom` is inhabited by `TableAxiom.axK`. -/
instance instInhabitedTableAxiom : Inhabited TableAxiom := ⟨.axK⟩

/-- Finite enumeration of the four `TableAxiom` labels. -/
instance instFintypeTableAxiom : Fintype TableAxiom where
  elems := {.axK, .axT, .axFour, .axFive}
  complete x := by cases x <;> simp

/-- Right-Euclidean binary relation condition `∀ x y z, R x y → R x z → R y z`. -/
def IsEuclideanRel {W : Type w} (R : W → W → Prop) : Prop :=
  ∀ x y z : W, R x y → R x z → R y z

/-- Definitional unfolding of `IsEuclideanRel`. -/
lemma isEuclideanRel_def {W : Type w} (R : W → W → Prop) :
    IsEuclideanRel R = ∀ x y z : W, R x y → R x z → R y z := rfl

/-- Characterization of `IsEuclideanRel R`. -/
@[simp, grind =]
lemma isEuclideanRel_iff {W : Type w} {R : W → W → Prop} :
    IsEuclideanRel R ↔ ∀ x y z : W, R x y → R x z → R y z := Iff.rfl

/-- Relational frame condition associated to each `TableAxiom`. -/
def SatisfiesFrameCond {W : Type w} (ax : TableAxiom) (R : W → W → Prop) : Prop :=
  match ax with
  | .axK => True
  | .axT => ∀ x : W, R x x
  | .axFour => ∀ x y z : W, R x y → R y z → R x z
  | .axFive => IsEuclideanRel R

/-- Definitional case-split equation for `SatisfiesFrameCond`. -/
lemma satisfiesFrameCond_def {W : Type w} (ax : TableAxiom) (R : W → W → Prop) :
    SatisfiesFrameCond ax R = match ax with
      | .axK => True
      | .axT => ∀ x : W, R x x
      | .axFour => ∀ x y z : W, R x y → R y z → R x z
      | .axFive => IsEuclideanRel R := rfl

/-- Axiom `K` imposes no restriction on the accessibility relation. -/
@[simp]
lemma satisfiesFrameCond_axK {W : Type w} (R : W → W → Prop) :
    SatisfiesFrameCond .axK R := trivial

/-- Axiom `T` corresponds to reflexivity of `R`. -/
@[simp, grind =]
lemma satisfiesFrameCond_axT {W : Type w} (R : W → W → Prop) :
    SatisfiesFrameCond .axT R ↔ ∀ x : W, R x x := Iff.rfl

/-- Axiom `4` corresponds to transitivity of `R`. -/
@[simp, grind =]
lemma satisfiesFrameCond_axFour {W : Type w} (R : W → W → Prop) :
    SatisfiesFrameCond .axFour R ↔ ∀ x y z : W, R x y → R y z → R x z := Iff.rfl

/-- Axiom `5` corresponds to `IsEuclideanRel R`. -/
@[simp, grind =]
lemma satisfiesFrameCond_axFive {W : Type w} (R : W → W → Prop) :
    SatisfiesFrameCond .axFive R ↔ IsEuclideanRel R := Iff.rfl

/-- A relation `R` defines a `γ`-frame if `R` satisfies `SatisfiesFrameCond ax R` for all
`ax ∈ γ`. -/
def IsGammaFrame {W : Type w} (γ : Set TableAxiom) (R : W → W → Prop) : Prop :=
  ∀ ax ∈ γ, SatisfiesFrameCond ax R

/-- Definitional unfolding of `IsGammaFrame`. -/
lemma isGammaFrame_def {W : Type w} (γ : Set TableAxiom) (R : W → W → Prop) :
    IsGammaFrame γ R = ∀ ax ∈ γ, SatisfiesFrameCond ax R := rfl

/-- Characterization of `IsGammaFrame γ R`. -/
@[grind =]
lemma isGammaFrame_iff {W : Type w} {γ : Set TableAxiom} {R : W → W → Prop} :
    IsGammaFrame γ R ↔ ∀ ax ∈ γ, SatisfiesFrameCond ax R := Iff.rfl

/-- Every relation satisfies the empty set of frame conditions. -/
@[simp]
lemma isGammaFrame_empty {W : Type w} (R : W → W → Prop) : IsGammaFrame ∅ R :=
  fun _ h ↦ False.elim h

/-- Frame-condition satisfaction on `insert ax γ`. -/
@[simp, grind =]
lemma isGammaFrame_insert {W : Type w} (ax : TableAxiom) (γ : Set TableAxiom)
    (R : W → W → Prop) :
    IsGammaFrame (insert ax γ) R ↔ SatisfiesFrameCond ax R ∧ IsGammaFrame γ R :=
  Set.forall_mem_insert

/-- Frame-condition satisfaction on a singleton `{ax}`. -/
@[simp, grind =]
lemma isGammaFrame_singleton {W : Type w} (ax : TableAxiom) (R : W → W → Prop) :
    IsGammaFrame {ax} R ↔ SatisfiesFrameCond ax R :=
  forall_eq

/-- Frame-condition satisfaction is antitone in the axiom set `γ`. -/
theorem IsGammaFrame.anti {W : Type w} {γ₁ γ₂ : Set TableAxiom} (hsub : γ₁ ⊆ γ₂)
    {R : W → W → Prop} (h : IsGammaFrame γ₂ R) : IsGammaFrame γ₁ R :=
  fun ax hax ↦ h ax (hsub hax)

/-- Minimal normal modal logic `K`. -/
def systemK : Set TableAxiom := {.axK}

/-- Reflexive normal modal logic `KT`. -/
def systemKT : Set TableAxiom := {.axK, .axT}

/-- Transitive normal modal logic `K4`. -/
def systemK4 : Set TableAxiom := {.axK, .axFour}

/-- Reflexive and transitive normal modal logic `S4` (`KT4`). -/
def systemS4 : Set TableAxiom := {.axK, .axT, .axFour}

/-- Euclidean normal modal logic `K5`. -/
def systemK5 : Set TableAxiom := {.axK, .axFive}

/-- Reflexive, transitive, and Euclidean normal modal logic `S5`. -/
def systemS5 : Set TableAxiom := {.axK, .axT, .axFour, .axFive}

/-- Every relation is a `systemK`-frame. -/
@[simp]
lemma isGammaFrame_systemK {W : Type w} (R : W → W → Prop) : IsGammaFrame systemK R := by
  simp [systemK]

/-- A relation is a `systemKT`-frame iff it is reflexive. -/
@[simp, grind =]
lemma isGammaFrame_systemKT {W : Type w} {R : W → W → Prop} :
    IsGammaFrame systemKT R ↔ ∀ x : W, R x x := by
  simp [systemKT]

/-- A relation is a `systemK4`-frame iff it is transitive. -/
@[simp, grind =]
lemma isGammaFrame_systemK4 {W : Type w} {R : W → W → Prop} :
    IsGammaFrame systemK4 R ↔ ∀ x y z : W, R x y → R y z → R x z := by
  simp [systemK4]

/-- A relation is a `systemS4`-frame iff it is reflexive and transitive. -/
@[simp, grind =]
lemma isGammaFrame_systemS4 {W : Type w} {R : W → W → Prop} :
    IsGammaFrame systemS4 R ↔ (∀ x : W, R x x) ∧ (∀ x y z : W, R x y → R y z → R x z) := by
  simp [systemS4]

/-- A relation is a `systemK5`-frame iff it is Euclidean. -/
@[simp, grind =]
lemma isGammaFrame_systemK5 {W : Type w} {R : W → W → Prop} :
    IsGammaFrame systemK5 R ↔ IsEuclideanRel R := by
  simp [systemK5]

/-- A relation is a `systemS5`-frame iff it is reflexive, transitive, and Euclidean. -/
@[simp, grind =]
lemma isGammaFrame_systemS5 {W : Type w} {R : W → W → Prop} :
    IsGammaFrame systemS5 R ↔
      (∀ x : W, R x x) ∧ (∀ x y z : W, R x y → R y z → R x z) ∧ IsEuclideanRel R := by
  simp [systemS5]

/-- Axiom `.axFive` belongs to `systemK5`. -/
@[simp]
lemma axFive_mem_systemK5 : TableAxiom.axFive ∈ systemK5 :=
  Or.inr rfl

/-- Axiom `.axFive` belongs to `systemS5`. -/
@[simp]
lemma axFive_mem_systemS5 : TableAxiom.axFive ∈ systemS5 :=
  Or.inr (Or.inr (Or.inr rfl))

/-- Model truth: `φ` holds in `M` if `φ` is satisfied at every world of `M`. -/
def ValidInKripkeModel {At : Type u} {W : Type w} (M : KripkeModel At W)
    (φ : UnimodalFormula At) : Prop :=
  ∀ w : W, UnimodalFormula.satisfies M.rel M.val w φ

/-- Definitional unfolding of `ValidInKripkeModel`. -/
lemma validInKripkeModel_def {At : Type u} {W : Type w} (M : KripkeModel At W)
    (φ : UnimodalFormula At) :
    ValidInKripkeModel M φ = ∀ w : W, UnimodalFormula.satisfies M.rel M.val w φ := rfl

/-- Characterization of `ValidInKripkeModel M φ`. -/
@[simp, grind =]
lemma validInKripkeModel_iff {At : Type u} {W : Type w} {M : KripkeModel At W}
    {φ : UnimodalFormula At} :
    ValidInKripkeModel M φ ↔ ∀ w : W, UnimodalFormula.satisfies M.rel M.val w φ := Iff.rfl

/-- Universe-polymorphic Kripke validity of `φ` in modal logic `γ` across world types in
`Type v`. -/
def KripkeValidUniv.{v, u₁} {At : Type u₁} (γ : Set TableAxiom)
    (φ : UnimodalFormula At) : Prop :=
  ∀ (W : Type v) (M : KripkeModel At W), IsGammaFrame γ M.rel → ValidInKripkeModel M φ

/-- Definitional unfolding of `KripkeValidUniv`. -/
lemma kripkeValidUniv_def.{v, u₁} {At : Type u₁} (γ : Set TableAxiom)
    (φ : UnimodalFormula At) :
    KripkeValidUniv.{v, u₁} γ φ =
      ∀ (W : Type v) (M : KripkeModel At W), IsGammaFrame γ M.rel → ValidInKripkeModel M φ := rfl

/-- Kripke validity of `φ` in modal logic `γ` at the atom universe `Type u`. -/
abbrev KripkeValid {At : Type u} (γ : Set TableAxiom) (φ : UnimodalFormula At) : Prop :=
  KripkeValidUniv.{u, u} γ φ

/-- Small-world (`Type 0`) Kripke validity of `φ` in modal logic `γ`. -/
abbrev KripkeValidZero {At : Type u} (γ : Set TableAxiom) (φ : UnimodalFormula At) : Prop :=
  KripkeValidUniv.{0, u} γ φ

/-- Model truth for six-connective formulas `ψ : KripkeFormula At`. -/
def ValidKripkeFormulaInModel {At : Type u} {W : Type w} (M : KripkeModel At W)
    (ψ : KripkeFormula At) : Prop :=
  ∀ w : W, KripkeFormula.Satisfies M w ψ

/-- Universe-polymorphic Kripke validity for six-connective formulas `ψ : KripkeFormula At`. -/
def KripkeFormulaValidUniv.{v, u₁} {At : Type u₁} (γ : Set TableAxiom)
    (ψ : KripkeFormula At) : Prop :=
  ∀ (W : Type v) (M : KripkeModel At W), IsGammaFrame γ M.rel → ValidKripkeFormulaInModel M ψ

/-- Kripke validity for `ψ : KripkeFormula At` at the atom universe `Type u`. -/
abbrev KripkeFormulaValid {At : Type u} (γ : Set TableAxiom) (ψ : KripkeFormula At) : Prop :=
  KripkeFormulaValidUniv.{u, u} γ ψ

/-- Kripke validity of `ψ : KripkeFormula At` coincides with Kripke validity of `ψ.toUnimodal`. -/
@[simp, grind =]
theorem kripkeFormulaValidUniv_iff_toUnimodal.{v, u₁} {At : Type u₁} (γ : Set TableAxiom)
    (ψ : KripkeFormula At) :
    KripkeFormulaValidUniv.{v, u₁} γ ψ ↔ KripkeValidUniv.{v, u₁} γ ψ.toUnimodal := by
  refine forall_congr' fun W ↦ forall_congr' fun M ↦ imp_congr_right fun _ ↦
    forall_congr' fun w ↦ KripkeFormula.satisfies_iff_toUnimodal M w ψ

/-! ### Equivalence transport of Kripke models -/

/-- Pulls back a Kripke model `M` on `W₁` along a bijection `e : W₁ ≃ W₂`. -/
def KripkeModel.equivMap {At : Type u} {W₁ : Type*} {W₂ : Type*} (e : W₁ ≃ W₂)
    (M : KripkeModel At W₁) : KripkeModel At W₂ where
  rel x y := M.rel (e.symm x) (e.symm y)
  val p := {x | e.symm x ∈ M.val p}

/-- Transporting a Kripke model along `e : W₁ ≃ W₂` preserves every `TableAxiom` frame
condition. -/
theorem SatisfiesFrameCond.equivMap {W₁ W₂ : Type*} (e : W₁ ≃ W₂) {ax : TableAxiom}
    {R : W₁ → W₁ → Prop} (h : SatisfiesFrameCond ax R) :
    SatisfiesFrameCond ax (fun x y ↦ R (e.symm x) (e.symm y)) := by
  cases ax with
  | axK => trivial
  | axT => exact fun x ↦ h (e.symm x)
  | axFour => exact fun _ _ _ hxy hyz ↦ h _ _ _ hxy hyz
  | axFive => exact fun x y z hxy hxz ↦ h (e.symm x) (e.symm y) (e.symm z) hxy hxz

/-- Transporting a Kripke model along `e : W₁ ≃ W₂` preserves `IsGammaFrame γ`. -/
theorem IsGammaFrame.equivMap {W₁ W₂ : Type*} (e : W₁ ≃ W₂) {γ : Set TableAxiom}
    {R : W₁ → W₁ → Prop} (h : IsGammaFrame γ R) :
    IsGammaFrame γ (fun x y ↦ R (e.symm x) (e.symm y)) :=
  fun ax hax ↦ (h ax hax).equivMap e

/-- Transporting a Kripke model along `e : W₁ ≃ W₂` preserves world satisfaction. -/
@[simp]
theorem satisfies_equivMap_iff {At : Type u} {W₁ W₂ : Type*} (e : W₁ ≃ W₂)
    (M : KripkeModel At W₁) (w : W₁) (φ : UnimodalFormula At) :
    UnimodalFormula.satisfies (M.equivMap e).rel (M.equivMap e).val (e w) φ ↔
      UnimodalFormula.satisfies M.rel M.val w φ := by
  induction φ generalizing w with
  | var p => simp [KripkeModel.equivMap]
  | bot => simp
  | imp ψ χ ihψ ihχ => simp [ihψ w, ihχ w]
  | box ψ ih =>
    simp only [UnimodalFormula.satisfies_box]
    refine ⟨fun h u hwu ↦ (ih u).mp (h (e u) ?_), fun h y hwy ↦ ?_⟩
    · simpa [KripkeModel.equivMap] using hwu
    · have hrel : M.rel w (e.symm y) := by simpa [KripkeModel.equivMap] using hwy
      have hpsi : UnimodalFormula.satisfies (M.equivMap e).rel (M.equivMap e).val
          (e (e.symm y)) ψ := (ih (e.symm y)).mpr (h (e.symm y) hrel)
      simpa using hpsi

/-- Any `KripkeValidUniv.{v, u₁}` formula is `KripkeValidZero` (`Type 0` worlds) via `ULift`. -/
theorem KripkeValidUniv.toZero.{v, u₁} {At : Type u₁} {γ : Set TableAxiom}
    {φ : UnimodalFormula At} (h : KripkeValidUniv.{v, u₁} γ φ) :
    KripkeValidZero γ φ := by
  intro W₀ M₀ hγ w₀
  let e : W₀ ≃ ULift.{v} W₀ := Equiv.ulift.symm
  exact (satisfies_equivMap_iff e M₀ w₀ φ).mp
    (h (ULift.{v} W₀) (M₀.equivMap e) (hγ.equivMap e) (e w₀))

/-! ### Modal and classical Hilbert systems, natural deduction, and proof-system equivalence -/

/-- Formula instances of each modal axiom schema in `TableAxiom`. -/
def IsTableAxiomInstance {At : Type u} : TableAxiom → UnimodalFormula At → Prop
  | .axK, χ => ∃ φ ψ : UnimodalFormula At, χ = ((φ.imp ψ).box).imp ((φ.box).imp (ψ.box))
  | .axT, χ => ∃ φ : UnimodalFormula At, χ = (φ.box).imp φ
  | .axFour, χ => ∃ φ : UnimodalFormula At, χ = (φ.box).imp ((φ.box).box)
  | .axFive, χ => ∃ φ : UnimodalFormula At, χ = (φ.diamond).imp ((φ.diamond).box)

/-- Definitional case-split equation for `IsTableAxiomInstance`. -/
lemma isTableAxiomInstance_def {At : Type u} (ax : TableAxiom) (χ : UnimodalFormula At) :
    IsTableAxiomInstance ax χ = match ax with
      | .axK => ∃ φ ψ : UnimodalFormula At, χ = ((φ.imp ψ).box).imp ((φ.box).imp (ψ.box))
      | .axT => ∃ φ : UnimodalFormula At, χ = (φ.box).imp φ
      | .axFour => ∃ φ : UnimodalFormula At, χ = (φ.box).imp ((φ.box).box)
      | .axFive => ∃ φ : UnimodalFormula At, χ = (φ.diamond).imp ((φ.diamond).box) := by
  cases ax <;> rfl

/-- Characterization of `axK` instances. -/
@[simp, grind =]
lemma isTableAxiomInstance_axK {At : Type u} {χ : UnimodalFormula At} :
    IsTableAxiomInstance .axK χ ↔
      ∃ φ ψ : UnimodalFormula At, χ = ((φ.imp ψ).box).imp ((φ.box).imp (ψ.box)) := Iff.rfl

/-- Characterization of `axT` instances. -/
@[simp, grind =]
lemma isTableAxiomInstance_axT {At : Type u} {χ : UnimodalFormula At} :
    IsTableAxiomInstance .axT χ ↔ ∃ φ : UnimodalFormula At, χ = (φ.box).imp φ := Iff.rfl

/-- Characterization of `axFour` instances. -/
@[simp, grind =]
lemma isTableAxiomInstance_axFour {At : Type u} {χ : UnimodalFormula At} :
    IsTableAxiomInstance .axFour χ ↔
      ∃ φ : UnimodalFormula At, χ = (φ.box).imp ((φ.box).box) := Iff.rfl

/-- Characterization of `axFive` instances. -/
@[simp, grind =]
lemma isTableAxiomInstance_axFive {At : Type u} {χ : UnimodalFormula At} :
    IsTableAxiomInstance .axFive χ ↔
      ∃ φ : UnimodalFormula At, χ = (φ.diamond).imp ((φ.diamond).box) := Iff.rfl

/-- Theoremhood in the Hilbert proof system for normal modal logic `γ`. -/
inductive ModalTheorem {At : Type u} (γ : Set TableAxiom) : UnimodalFormula At → Prop
  | ax1 (φ ψ : UnimodalFormula At) : ModalTheorem γ (φ.imp (ψ.imp φ))
  | ax2 (φ ψ χ : UnimodalFormula At) :
      ModalTheorem γ ((φ.imp (ψ.imp χ)).imp ((φ.imp ψ).imp (φ.imp χ)))
  | ax3 (φ ψ : UnimodalFormula At) :
      ModalTheorem γ ((φ.neg.imp ψ.neg).imp (ψ.imp φ))
  | axK (φ ψ : UnimodalFormula At) :
      ModalTheorem γ (((φ.imp ψ).box).imp ((φ.box).imp (ψ.box)))
  | modalAx {ax : TableAxiom} {χ : UnimodalFormula At} :
      ax ∈ γ → IsTableAxiomInstance ax χ → ModalTheorem γ χ
  | mp {φ ψ : UnimodalFormula At} :
      ModalTheorem γ (φ.imp ψ) → ModalTheorem γ φ → ModalTheorem γ ψ
  | nec {φ : UnimodalFormula At} :
      ModalTheorem γ φ → ModalTheorem γ φ.box

/-- Monotonicity of `ModalTheorem γ` in the axiom set `γ`. -/
theorem ModalTheorem.mono {At : Type u} {γ₁ γ₂ : Set TableAxiom} (hsub : γ₁ ⊆ γ₂)
    {φ : UnimodalFormula At} (h : ModalTheorem γ₁ φ) : ModalTheorem γ₂ φ := by
  induction h with
  | ax1 φ ψ => exact .ax1 φ ψ
  | ax2 φ ψ χ => exact .ax2 φ ψ χ
  | ax3 φ ψ => exact .ax3 φ ψ
  | axK φ ψ => exact .axK φ ψ
  | modalAx hmem hinst => exact .modalAx (hsub hmem) hinst
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
  | nec _ ih => exact .nec ih

/-- Reflexivity schema `□φ → φ` is a theorem whenever `.axT ∈ γ`. -/
theorem ModalTheorem.axT_of_mem {At : Type u} {γ : Set TableAxiom} (h : .axT ∈ γ)
    (φ : UnimodalFormula At) : ModalTheorem γ (φ.box.imp φ) :=
  .modalAx h ⟨φ, rfl⟩

/-- Transitivity schema `□φ → □□φ` is a theorem whenever `.axFour ∈ γ`. -/
theorem ModalTheorem.axFour_of_mem {At : Type u} {γ : Set TableAxiom} (h : .axFour ∈ γ)
    (φ : UnimodalFormula At) : ModalTheorem γ (φ.box.imp φ.box.box) :=
  .modalAx h ⟨φ, rfl⟩

/-- Euclidean schema `◇φ → □◇φ` is a theorem whenever `.axFive ∈ γ`. -/
theorem ModalTheorem.axFive_of_mem {At : Type u} {γ : Set TableAxiom} (h : .axFive ∈ γ)
    (φ : UnimodalFormula At) : ModalTheorem γ (φ.diamond.imp φ.diamond.box) :=
  .modalAx h ⟨φ, rfl⟩

/-- Classical propositional Hilbert derivability from hypotheses `Γ` over `UnimodalFormula At`. -/
inductive ClassicalHilbert {At : Type u} (Γ : Set (UnimodalFormula At)) :
    UnimodalFormula At → Prop
  | hyp {φ : UnimodalFormula At} : φ ∈ Γ → ClassicalHilbert Γ φ
  | ax1 (φ ψ : UnimodalFormula At) : ClassicalHilbert Γ (φ.imp (ψ.imp φ))
  | ax2 (φ ψ χ : UnimodalFormula At) :
      ClassicalHilbert Γ ((φ.imp (ψ.imp χ)).imp ((φ.imp ψ).imp (φ.imp χ)))
  | ax3 (φ ψ : UnimodalFormula At) :
      ClassicalHilbert Γ ((φ.neg.imp ψ.neg).imp (ψ.imp φ))
  | mp {φ ψ : UnimodalFormula At} :
      ClassicalHilbert Γ (φ.imp ψ) → ClassicalHilbert Γ φ → ClassicalHilbert Γ ψ

/-- Classical propositional Hilbert derivability from hypotheses `Γ` over `PropForm At`. -/
inductive PropClassicalHilbert {At : Type u} (Γ : Set (PropForm At)) : PropForm At → Prop
  | hyp {φ : PropForm At} : φ ∈ Γ → PropClassicalHilbert Γ φ
  | ax1 (φ ψ : PropForm At) : PropClassicalHilbert Γ (φ.imp (ψ.imp φ))
  | ax2 (φ ψ χ : PropForm At) :
      PropClassicalHilbert Γ ((φ.imp (ψ.imp χ)).imp ((φ.imp ψ).imp (φ.imp χ)))
  | ax3 (φ ψ : PropForm At) :
      PropClassicalHilbert Γ ((φ.neg.imp ψ.neg).imp (ψ.imp φ))
  | mp {φ ψ : PropForm At} :
      PropClassicalHilbert Γ (φ.imp ψ) → PropClassicalHilbert Γ φ → PropClassicalHilbert Γ ψ

/-- Natural deduction derivability for minimal logic `(→I, →E)` over `UnimodalFormula At`. -/
inductive MinimalND {At : Type u} : Set (UnimodalFormula At) → UnimodalFormula At → Prop
  | hyp {Γ : Set (UnimodalFormula At)} {φ : UnimodalFormula At} :
      φ ∈ Γ → MinimalND Γ φ
  | impIntro {Γ : Set (UnimodalFormula At)} {φ ψ : UnimodalFormula At} :
      MinimalND (insert φ Γ) ψ → MinimalND Γ (φ.imp ψ)
  | impElim {Γ : Set (UnimodalFormula At)} {φ ψ : UnimodalFormula At} :
      MinimalND Γ (φ.imp ψ) → MinimalND Γ φ → MinimalND Γ ψ

/-- Natural deduction derivability for classical logic `(→I, →E, ⊥_c)` over
`UnimodalFormula At`. -/
inductive ClassicalND {At : Type u} : Set (UnimodalFormula At) → UnimodalFormula At → Prop
  | hyp {Γ : Set (UnimodalFormula At)} {φ : UnimodalFormula At} :
      φ ∈ Γ → ClassicalND Γ φ
  | impIntro {Γ : Set (UnimodalFormula At)} {φ ψ : UnimodalFormula At} :
      ClassicalND (insert φ Γ) ψ → ClassicalND Γ (φ.imp ψ)
  | impElim {Γ : Set (UnimodalFormula At)} {φ ψ : UnimodalFormula At} :
      ClassicalND Γ (φ.imp ψ) → ClassicalND Γ φ → ClassicalND Γ ψ
  | botClassical {Γ : Set (UnimodalFormula At)} {φ : UnimodalFormula At} :
      ClassicalND (insert (φ.imp .bot) Γ) .bot → ClassicalND Γ φ

/-- Natural deduction derivability for minimal logic `(→I, →E)` over `PropForm At`. -/
inductive PropMinimalND {At : Type u} : Set (PropForm At) → PropForm At → Prop
  | hyp {Γ : Set (PropForm At)} {φ : PropForm At} :
      φ ∈ Γ → PropMinimalND Γ φ
  | impIntro {Γ : Set (PropForm At)} {φ ψ : PropForm At} :
      PropMinimalND (insert φ Γ) ψ → PropMinimalND Γ (φ.imp ψ)
  | impElim {Γ : Set (PropForm At)} {φ ψ : PropForm At} :
      PropMinimalND Γ (φ.imp ψ) → PropMinimalND Γ φ → PropMinimalND Γ ψ

/-- Natural deduction derivability for classical logic `(→I, →E, ⊥_c)` over `PropForm At`. -/
inductive PropClassicalND {At : Type u} : Set (PropForm At) → PropForm At → Prop
  | hyp {Γ : Set (PropForm At)} {φ : PropForm At} :
      φ ∈ Γ → PropClassicalND Γ φ
  | impIntro {Γ : Set (PropForm At)} {φ ψ : PropForm At} :
      PropClassicalND (insert φ Γ) ψ → PropClassicalND Γ (φ.imp ψ)
  | impElim {Γ : Set (PropForm At)} {φ ψ : PropForm At} :
      PropClassicalND Γ (φ.imp ψ) → PropClassicalND Γ φ → PropClassicalND Γ ψ
  | botClassical {Γ : Set (PropForm At)} {φ : PropForm At} :
      PropClassicalND (insert (φ.imp .bot) Γ) .bot → PropClassicalND Γ φ

/-- Every minimal natural deduction proof over `UnimodalFormula At` is a classical natural
deduction proof. -/
theorem MinimalND.toClassicalND {At : Type u} {Γ : Set (UnimodalFormula At)}
    {φ : UnimodalFormula At} (h : MinimalND Γ φ) : ClassicalND Γ φ := by
  induction h with
  | hyp h => exact .hyp h
  | impIntro _ ih => exact .impIntro ih
  | impElim _ _ ih₁ ih₂ => exact .impElim ih₁ ih₂

/-- Every minimal natural deduction proof over `PropForm At` is a classical natural deduction
proof. -/
theorem PropMinimalND.toPropClassicalND {At : Type u} {Γ : Set (PropForm At)} {φ : PropForm At}
    (h : PropMinimalND Γ φ) : PropClassicalND Γ φ := by
  induction h with
  | hyp h => exact .hyp h
  | impIntro _ ih => exact .impIntro ih
  | impElim _ _ ih₁ ih₂ => exact .impElim ih₁ ih₂

namespace ClassicalHilbert

/-- Monotonicity of `ClassicalHilbert` under hypothesis inclusion `Γ₁ ⊆ Γ₂`. -/
theorem mono {At : Type u} {Γ₁ Γ₂ : Set (UnimodalFormula At)} (hsub : Γ₁ ⊆ Γ₂)
    {φ : UnimodalFormula At} (h : ClassicalHilbert Γ₁ φ) : ClassicalHilbert Γ₂ φ := by
  induction h with
  | hyp h => exact .hyp (hsub h)
  | ax1 φ ψ => exact .ax1 φ ψ
  | ax2 φ ψ χ => exact .ax2 φ ψ χ
  | ax3 φ ψ => exact .ax3 φ ψ
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂

/-- Identity theorem `φ → φ` in `ClassicalHilbert`. -/
theorem id {At : Type u} (Γ : Set (UnimodalFormula At)) (φ : UnimodalFormula At) :
    ClassicalHilbert Γ (φ.imp φ) :=
  .mp (.mp (.ax2 φ (φ.imp φ) φ) (.ax1 φ (φ.imp φ))) (.ax1 φ φ)

/-- Deduction theorem for `ClassicalHilbert`: `insert φ Γ ⊢ ψ` implies `Γ ⊢ φ → ψ`. -/
theorem imp_of_insert {At : Type u} {Γ : Set (UnimodalFormula At)} {φ ψ : UnimodalFormula At}
    (h : ClassicalHilbert (insert φ Γ) ψ) : ClassicalHilbert Γ (φ.imp ψ) := by
  induction h with
  | @hyp χ hmem =>
    rcases Set.mem_insert_iff.mp hmem with rfl | hΓ
    · exact id Γ χ
    · exact .mp (.ax1 χ φ) (.hyp hΓ)
  | ax1 α β => exact .mp (.ax1 _ φ) (.ax1 α β)
  | ax2 α β δ => exact .mp (.ax1 _ φ) (.ax2 α β δ)
  | ax3 α β => exact .mp (.ax1 _ φ) (.ax3 α β)
  | mp _ _ ih₁ ih₂ => exact .mp (.mp (.ax2 φ _ _) ih₁) ih₂

/-- Ex falso quodlibet `⊥ → φ` in `ClassicalHilbert`. -/
theorem efq {At : Type u} (Γ : Set (UnimodalFormula At)) (φ : UnimodalFormula At) :
    ClassicalHilbert Γ (UnimodalFormula.bot.imp φ) :=
  .mp (.ax3 φ .bot) (.mp (.ax1 (.bot : UnimodalFormula At).neg φ.neg) (id Γ .bot))

/-- Double-negation introduction `φ → ¬¬φ` in `ClassicalHilbert`. -/
theorem dni {At : Type u} (Γ : Set (UnimodalFormula At)) (φ : UnimodalFormula At) :
    ClassicalHilbert Γ (φ.imp φ.neg.neg) := by
  have hbot : ClassicalHilbert (insert φ.neg (insert φ Γ)) .bot :=
    .mp (.hyp (Set.mem_insert _ _)) (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
  exact hbot.imp_of_insert.imp_of_insert

/-- Double-negation elimination `((φ → ⊥) → ⊥) → φ` in `ClassicalHilbert`. -/
theorem dne {At : Type u} (Γ : Set (UnimodalFormula At)) (φ : UnimodalFormula At) :
    ClassicalHilbert Γ (((φ.imp .bot).imp .bot).imp φ) :=
  .mp (.ax3 φ φ.neg.neg) (dni Γ φ.neg)

/-- Every theorem of `ClassicalHilbert ∅` is a `ModalTheorem γ` for every `γ`. -/
theorem toModalTheorem {At : Type u} {γ : Set TableAxiom} {χ : UnimodalFormula At}
    (h : ClassicalHilbert ∅ χ) : ModalTheorem γ χ := by
  induction h with
  | hyp h => exact False.elim h
  | ax1 φ ψ => exact .ax1 φ ψ
  | ax2 φ ψ δ => exact .ax2 φ ψ δ
  | ax3 φ ψ => exact .ax3 φ ψ
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂

end ClassicalHilbert

/-- Every theorem of `ClassicalHilbert ∅` embeds into `ModalTheorem γ`. -/
theorem modalTheorem_of_classicalHilbert_empty {At : Type u} {γ : Set TableAxiom}
    {χ : UnimodalFormula At} (h : ClassicalHilbert ∅ χ) : ModalTheorem γ χ :=
  h.toModalTheorem

/-- Equivalence of classical Hilbert provability and classical natural deduction provability over
`UnimodalFormula At`. -/
theorem classicalHilbert_iff_classicalND {At : Type u} {Γ : Set (UnimodalFormula At)}
    {φ : UnimodalFormula At} :
    ClassicalHilbert Γ φ ↔ ClassicalND Γ φ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · induction h with
    | hyp h => exact .hyp h
    | ax1 α β =>
      exact .impIntro (.impIntro (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))
    | ax2 α β δ =>
      refine .impIntro (.impIntro (.impIntro ?_))
      let Δ := insert α (insert (α.imp β) (insert (α.imp (β.imp δ)) Γ))
      have hα : ClassicalND Δ α := .hyp (Set.mem_insert _ _)
      have hαβ : ClassicalND Δ (α.imp β) :=
        .hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
      have hαβδ : ClassicalND Δ (α.imp (β.imp δ)) :=
        .hyp (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
      exact .impElim (.impElim hαβδ hα) (.impElim hαβ hα)
    | ax3 α β =>
      refine .impIntro (.impIntro (.botClassical ?_))
      let Δ := insert α.neg (insert β (insert (α.neg.imp β.neg) Γ))
      have hnegα : ClassicalND Δ α.neg := .hyp (Set.mem_insert _ _)
      have hβ : ClassicalND Δ β :=
        .hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
      have himp : ClassicalND Δ (α.neg.imp β.neg) :=
        .hyp (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
      exact .impElim (.impElim himp hnegα) hβ
    | mp _ _ ih₁ ih₂ => exact .impElim ih₁ ih₂
  · induction h with
    | hyp h => exact .hyp h
    | impIntro _ ih => exact ih.imp_of_insert
    | impElim _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
    | @botClassical Δ ψ _ ih => exact .mp (ClassicalHilbert.dne Δ ψ) ih.imp_of_insert

private def eraseBox {At : Type u} : UnimodalFormula At → PropForm At
  | .var p => .var p
  | .bot => .bot
  | .imp φ ψ => (eraseBox φ).imp (eraseBox ψ)
  | .box _ => .bot

private lemma eraseBox_propToModal {At : Type u} (φ : PropForm At) :
    eraseBox (propToModal φ) = φ := by
  induction φ <;> simp [eraseBox, *]

private lemma propClassicalHilbert_eraseBox {At : Type u} {Δ : Set (UnimodalFormula At)}
    {χ : UnimodalFormula At} (h : ClassicalHilbert Δ χ) :
    PropClassicalHilbert (eraseBox '' Δ) (eraseBox χ) := by
  induction h with
  | hyp h => exact .hyp (Set.mem_image_of_mem eraseBox h)
  | ax1 α β => exact .ax1 (eraseBox α) (eraseBox β)
  | ax2 α β δ => exact .ax2 (eraseBox α) (eraseBox β) (eraseBox δ)
  | ax3 α β => exact .ax3 (eraseBox α) (eraseBox β)
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂

private lemma propClassicalND_eraseBox {At : Type u} {Δ : Set (UnimodalFormula At)}
    {χ : UnimodalFormula At} (h : ClassicalND Δ χ) :
    PropClassicalND (eraseBox '' Δ) (eraseBox χ) := by
  induction h with
  | hyp h => exact .hyp (Set.mem_image_of_mem eraseBox h)
  | impIntro _ ih =>
    rw [Set.image_insert_eq] at ih
    exact .impIntro ih
  | impElim _ _ ih₁ ih₂ => exact .impElim ih₁ ih₂
  | botClassical _ ih =>
    rw [Set.image_insert_eq] at ih
    exact .botClassical ih

namespace PropClassicalHilbert

/-- Monotonicity of `PropClassicalHilbert` under hypothesis inclusion `Γ₁ ⊆ Γ₂`. -/
theorem mono {At : Type u} {Γ₁ Γ₂ : Set (PropForm At)} (hsub : Γ₁ ⊆ Γ₂) {φ : PropForm At}
    (h : PropClassicalHilbert Γ₁ φ) : PropClassicalHilbert Γ₂ φ := by
  induction h with
  | hyp h => exact .hyp (hsub h)
  | ax1 α β => exact .ax1 α β
  | ax2 α β δ => exact .ax2 α β δ
  | ax3 α β => exact .ax3 α β
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂

/-- Embeds a `PropClassicalHilbert` proof into `ClassicalHilbert` via `propToModal`. -/
theorem toClassicalHilbert {At : Type u} {Γ : Set (PropForm At)} {φ : PropForm At}
    (h : PropClassicalHilbert Γ φ) :
    ClassicalHilbert (propToModal '' Γ) (propToModal φ) := by
  induction h with
  | hyp h => exact .hyp (Set.mem_image_of_mem propToModal h)
  | ax1 α β => exact .ax1 (propToModal α) (propToModal β)
  | ax2 α β δ => exact .ax2 (propToModal α) (propToModal β) (propToModal δ)
  | ax3 α β => exact .ax3 (propToModal α) (propToModal β)
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂

/-- Deduction theorem for `PropClassicalHilbert`. -/
theorem imp_of_insert {At : Type u} {Γ : Set (PropForm At)} {φ ψ : PropForm At}
    (h : PropClassicalHilbert (insert φ Γ) ψ) : PropClassicalHilbert Γ (φ.imp ψ) := by
  have hm : ClassicalHilbert (insert (propToModal φ) (propToModal '' Γ)) (propToModal ψ) := by
    simpa [Set.image_insert_eq] using h.toClassicalHilbert
  have himp := propClassicalHilbert_eraseBox hm.imp_of_insert
  rw [← Set.image_comp, Function.comp_def] at himp
  simpa [eraseBox_propToModal, eraseBox] using himp

end PropClassicalHilbert

/-- `ClassicalHilbert` is conservative over `PropClassicalHilbert` along `propToModal`. -/
@[simp]
theorem classicalHilbert_propToModal_iff {At : Type u} {Γ : Set (PropForm At)} {φ : PropForm At} :
    ClassicalHilbert (propToModal '' Γ) (propToModal φ) ↔ PropClassicalHilbert Γ φ := by
  refine ⟨fun h ↦ ?_, PropClassicalHilbert.toClassicalHilbert⟩
  have he := propClassicalHilbert_eraseBox h
  rw [← Set.image_comp, Function.comp_def] at he
  simpa [eraseBox_propToModal] using he

/-- Embeds a `PropClassicalND` derivation into `ClassicalND` along `propToModal`. -/
theorem PropClassicalND.toClassicalND {At : Type u} {Γ : Set (PropForm At)} {φ : PropForm At}
    (h : PropClassicalND Γ φ) :
    ClassicalND (propToModal '' Γ) (propToModal φ) := by
  induction h with
  | hyp h => exact .hyp (Set.mem_image_of_mem propToModal h)
  | impIntro _ ih =>
    refine .impIntro ?_
    simpa [Set.image_insert_eq] using ih
  | impElim _ _ ih₁ ih₂ => exact .impElim ih₁ ih₂
  | botClassical _ ih =>
    refine .botClassical ?_
    simpa [Set.image_insert_eq] using ih

/-- `ClassicalND` is conservative over `PropClassicalND` along `propToModal`. -/
@[simp]
theorem classicalND_propToModal_iff {At : Type u} {Γ : Set (PropForm At)} {φ : PropForm At} :
    ClassicalND (propToModal '' Γ) (propToModal φ) ↔ PropClassicalND Γ φ := by
  refine ⟨fun h ↦ ?_, PropClassicalND.toClassicalND⟩
  have he := propClassicalND_eraseBox h
  rw [← Set.image_comp, Function.comp_def] at he
  simpa [eraseBox_propToModal] using he

/-- Equivalence of classical Hilbert provability and classical natural deduction provability over
`PropForm At`. -/
theorem propClassicalHilbert_iff_propClassicalND {At : Type u} {Γ : Set (PropForm At)}
    {φ : PropForm At} :
    PropClassicalHilbert Γ φ ↔ PropClassicalND Γ φ := by
  rw [← classicalHilbert_propToModal_iff, classicalHilbert_iff_classicalND,
    classicalND_propToModal_iff]

end Papers.arxiv_2401_13597
