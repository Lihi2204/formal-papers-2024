module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael J. Lambert, "A Topos-Theoretic
   Semantics of Intuitionistic Modal Logic with an Application to the Logic of Branching
   Spacetime", arXiv:2410.13078 (v1), https://arxiv.org/abs/2410.13078. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.CategoryTheory.Logic.KripkeJoyal

/-!
# Categorical Semantics of (IS4), Distributive (IS4), and MAO-Couples

This module formalizes Sections 2.1–2.3 of Michael J. Lambert's *A Topos-Theoretic Semantics of
Intuitionistic Modal Logic with an Application to the Logic of Branching Spacetime*
(`arXiv:2410.13078v1`):

- **Intuitionistic modal logic `(IS4)` and Alexandrov topology (`§2.1`)**: propositional modal
  formulas (`ModalFormula`), Hilbert calculus `Is4Derivable` for `(IS4)` following Bierman–de Paiva
  (2000), and classical set-theoretic Alexandrov interior and closure (`setAlexandrovInt`,
  `setAlexandrovCl`).
- **Topos logic and categorical models (`§2.2–2.3`)**: sharp inverse/direct image membership
  bridges from `PaperLib.CategoryTheory.Logic.ToposExactness`, internal Heyting algebras
  (`InternalHeytingAlgebra`) with construction on every `PowerObject` without colimit assumptions,
  internal order models of `(IS4)` (`Is4OrderAlgebra`), distributive `(IS4)` order algebras
  (`IsDistributiveOrderIs4`), MAO-couples (`MaoCouple`), the proof that every `MaoCouple` induces a
  distributive `Is4OrderAlgebra`, and soundness of `(IS4)`, `(C)`, and `(B)`.

## Main declarations

- `Papers.arxiv_2410_13078.ModalFormula`, `Papers.arxiv_2410_13078.Is4Derivable`
- `Papers.arxiv_2410_13078.setAlexandrovInt`, `Papers.arxiv_2410_13078.setAlexandrovCl`
- `Papers.arxiv_2410_13078.invImage_memPred`, `Papers.arxiv_2410_13078.existsImage_memPred_le`,
  `Papers.arxiv_2410_13078.existsImage_memPred_of_mono`
- `Papers.arxiv_2410_13078.InternalHeytingAlgebra`,
  `Papers.arxiv_2410_13078.powerObjectInternalHeytingAlgebra`
- `Papers.arxiv_2410_13078.Is4OrderAlgebra`,
  `Papers.arxiv_2410_13078.IsDistributiveOrderIs4`, `Papers.arxiv_2410_13078.MaoCouple`
- `Papers.arxiv_2410_13078.MaoCouple.toIs4OrderAlgebra`,
  `Papers.arxiv_2410_13078.MaoCouple.toIsDistributiveOrderIs4`,
  `Papers.arxiv_2410_13078.Is4OrderAlgebra.sound`

## Source correspondence

- Compiled source `main.tex` (`arXiv:2410.13078v1`):
  - `§2.1` (`\label{subsection:SetTheoreticSemanticsofModalLogicOverview}`, L293–392):
    `ModalFormula`, `Is4Derivable`, `setAlexandrovInt`, `setAlexandrovCl`.
  - `\label{lemma:calculateinverseanddirectimage}` (Lemma 2.4, L510–517): `invImage_memPred`,
    `existsImage_memPred_le`, `existsImage_memPred_of_mono`.
  - `\label{def:categorical-model-IS4}` (Definition 2.11, L672–695): `Is4OrderAlgebra`,
    `IsDistributiveOrderIs4`.
  - `\label{def:MAO-couple}` (Definition 2.13, L713–722): `MaoCouple`.
  - `\label{lemma:MAO-are-models-IS4}` (Lemma 2.15 & Remark 2.16, L732–755):
    `MaoCouple.toIs4OrderAlgebra`, `MaoCouple.toIsDistributiveOrderIs4`, `MaoCouple.validates_B`.

## Formalization Notes

- Item (2) of Lemma 2.4 (`\label{lemma:calculateinverseanddirectimage}`, `main.tex` L514) asserts
  equality `(a ∈_A s) = (f(a) ∈_B ∃_f(s))` for arbitrary morphisms `f`; only inequality `≤` holds
  in general, with equality when `f` is monic (`existsImage_memPred_of_mono`).
-/

public section

universe v u

namespace Papers.arxiv_2410_13078

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits CategoryTheory.Subobject

/-! ### 1. The System (IS4) and Set-Theoretic Alexandrov Topology -/

section ModalSyntaxAndSetTopology

/-- Syntax of propositional intuitionistic modal formulas with necessity (`box`) and possibility
(`diamond`). -/
inductive ModalFormula : Type where
  | atom (n : ℕ) : ModalFormula
  | bot : ModalFormula
  | top : ModalFormula
  | conj (φ ψ : ModalFormula) : ModalFormula
  | disj (φ ψ : ModalFormula) : ModalFormula
  | imp (φ ψ : ModalFormula) : ModalFormula
  | box (φ : ModalFormula) : ModalFormula
  | diamond (φ : ModalFormula) : ModalFormula
  deriving DecidableEq

/-- Intuitionistic negation `¬φ` defined as `φ ⊃ ⊥`. -/
@[expose]
def ModalFormula.neg (φ : ModalFormula) : ModalFormula :=
  ModalFormula.imp φ ModalFormula.bot

/-- Definitional unfolding of `ModalFormula.neg`. -/
theorem ModalFormula.neg_def (φ : ModalFormula) :
    φ.neg = ModalFormula.imp φ ModalFormula.bot := rfl

/-- Hilbert-style derivability predicate for the intuitionistic modal system `(IS4)` of
Bierman–de Paiva (2000), combining intuitionistic propositional axioms, modus ponens,
necessitation, and the four modal axioms for `□` and `◇`. -/
inductive Is4Derivable : ModalFormula → Prop where
  | k (φ ψ : ModalFormula) :
      Is4Derivable (φ.imp (ψ.imp φ))
  | s (φ ψ χ : ModalFormula) :
      Is4Derivable ((φ.imp (ψ.imp χ)).imp ((φ.imp ψ).imp (φ.imp χ)))
  | topIntro : Is4Derivable ModalFormula.top
  | botElim (φ : ModalFormula) :
      Is4Derivable (ModalFormula.bot.imp φ)
  | conjIntro (φ ψ : ModalFormula) :
      Is4Derivable (φ.imp (ψ.imp (φ.conj ψ)))
  | conjElimLeft (φ ψ : ModalFormula) :
      Is4Derivable ((φ.conj ψ).imp φ)
  | conjElimRight (φ ψ : ModalFormula) :
      Is4Derivable ((φ.conj ψ).imp ψ)
  | disjIntroLeft (φ ψ : ModalFormula) :
      Is4Derivable (φ.imp (φ.disj ψ))
  | disjIntroRight (φ ψ : ModalFormula) :
      Is4Derivable (ψ.imp (φ.disj ψ))
  | disjElim (φ ψ χ : ModalFormula) :
      Is4Derivable ((φ.imp χ).imp ((ψ.imp χ).imp ((φ.disj ψ).imp χ)))
  | mp {φ ψ : ModalFormula} :
      Is4Derivable (φ.imp ψ) → Is4Derivable φ → Is4Derivable ψ
  | nec {φ : ModalFormula} :
      Is4Derivable φ → Is4Derivable φ.box
  | kBox (φ ψ : ModalFormula) :
      Is4Derivable ((φ.imp ψ).box.imp (φ.box.imp ψ.box))
  | tBox (φ : ModalFormula) :
      Is4Derivable (φ.box.imp φ)
  | tDiamond (φ : ModalFormula) :
      Is4Derivable (φ.imp φ.diamond)
  | fourBox (φ : ModalFormula) :
      Is4Derivable (φ.box.imp φ.box.box)
  | kDiamond (φ ψ : ModalFormula) :
      Is4Derivable ((φ.imp ψ.diamond).box.imp (φ.diamond.imp ψ.diamond))

/-- The monad multiplication axiom `◇◇φ ⊃ ◇φ` derived in `(IS4)` from `nec` and `kDiamond`. -/
theorem is4_diamond_four (φ : ModalFormula) :
    Is4Derivable (φ.diamond.diamond.imp φ.diamond) := by
  have hid : Is4Derivable (φ.diamond.imp φ.diamond) :=
    Is4Derivable.mp
      (Is4Derivable.mp (Is4Derivable.s φ.diamond (φ.diamond.imp φ.diamond) φ.diamond)
        (Is4Derivable.k φ.diamond (φ.diamond.imp φ.diamond)))
      (Is4Derivable.k φ.diamond φ.diamond)
  exact Is4Derivable.mp (Is4Derivable.kDiamond φ.diamond φ) (Is4Derivable.nec hid)

/-- Set-theoretic Alexandrov interior of `S : Set X` with respect to a relation `r : X → X → Prop`:
`{x | ∀ y, r x y → y ∈ S}`. -/
def setAlexandrovInt {X : Type u} (r : X → X → Prop) (S : Set X) : Set X :=
  {x | ∀ y, r x y → y ∈ S}

/-- Elementwise characterization of set-theoretic Alexandrov interior. -/
@[simp, grind =]
theorem mem_setAlexandrovInt_iff {X : Type u} (r : X → X → Prop) (S : Set X) (x : X) :
    x ∈ setAlexandrovInt r S ↔ ∀ y, r x y → y ∈ S := Iff.rfl

/-- Set-theoretic Alexandrov closure of `S : Set X` with respect to a relation `r : X → X → Prop`:
`{x | ∃ y, r x y ∧ y ∈ S}`. -/
def setAlexandrovCl {X : Type u} (r : X → X → Prop) (S : Set X) : Set X :=
  {x | ∃ y, r x y ∧ y ∈ S}

/-- Elementwise characterization of set-theoretic Alexandrov closure. -/
@[simp, grind =]
theorem mem_setAlexandrovCl_iff {X : Type u} (r : X → X → Prop) (S : Set X) (x : X) :
    x ∈ setAlexandrovCl r S ↔ ∃ y, r x y ∧ y ∈ S := Iff.rfl

/-- When `r` is transitive, `setAlexandrovInt r S` is upward-closed (`r`-open in the Alexandrov
topology). -/
theorem setAlexandrovInt_upward_closed {X : Type u} {r : X → X → Prop}
    (htrans : ∀ ⦃x y z⦄, r x y → r y z → r x z) (S : Set X) {x y : X}
    (hx : x ∈ setAlexandrovInt r S) (hxy : r x y) :
    y ∈ setAlexandrovInt r S := fun z hyz ↦
  hx z (htrans hxy hyz)

end ModalSyntaxAndSetTopology

/-! ### 2. Inverse/Direct Image Membership and Internal Heyting Algebras -/

section InverseAndDirectImage

variable {C : Type u} [Category.{v} C] [HasFiniteLimits C]

/-- For any morphism `f : A ⟶ B`, membership in the power-object inverse image satisfies
`(a ∈_A P(f)(s)) = (f(a) ∈_B s)`. -/
theorem invImage_memPred (𝒞 : Subobject.Classifier C) {A B W : C}
    (P_A : PowerObject A) (P_B : PowerObject B) (f : A ⟶ B)
    (a : W ⟶ A) (s : W ⟶ P_B.obj) :
    Limits.prod.lift a (s ≫ P_A.invImage P_B f) ≫ P_A.memPred 𝒞 =
      Limits.prod.lift (a ≫ f) s ≫ P_B.memPred 𝒞 :=
  P_A.memPred_invImage 𝒞 P_B f a s

/-- For any morphism `f : A ⟶ B`, membership of `a` in `s` implies membership of `f(a)` in the
existential direct image `∃_f(s)` as subobjects of `W`. -/
theorem existsImage_memPred_le (𝒞 : Subobject.Classifier C) [HasImages C] {A B W : C}
    (P_A : PowerObject A) (P_B : PowerObject B) (f : A ⟶ B)
    (a : W ⟶ A) (s : W ⟶ P_A.obj) :
    𝒞.predEquiv W (Limits.prod.lift a s ≫ P_A.memPred 𝒞) ≤
      𝒞.predEquiv W (Limits.prod.lift (a ≫ f) (s ≫ P_A.existsImage P_B f) ≫ P_B.memPred 𝒞) :=
  P_A.predEquiv_memPred_le_existsImage 𝒞 P_B f a s

/-- When `f : A ⟶ B` is a monomorphism, membership in `s` equals membership of `f(a)` in the
existential direct image `∃_f(s)`: `(a ∈_A s) = (f(a) ∈_B ∃_f(s))`. -/
theorem existsImage_memPred_of_mono (𝒞 : Subobject.Classifier C) [HasImages C] {A B W : C}
    (P_A : PowerObject A) (P_B : PowerObject B) (f : A ⟶ B) [Mono f]
    (a : W ⟶ A) (s : W ⟶ P_A.obj) :
    Limits.prod.lift a s ≫ P_A.memPred 𝒞 =
      Limits.prod.lift (a ≫ f) (s ≫ P_A.existsImage P_B f) ≫ P_B.memPred 𝒞 :=
  P_A.predEquiv_memPred_existsImage_of_mono 𝒞 P_B f a s

end InverseAndDirectImage

section InternalHeyting

/-- An internal Heyting algebra `(A, rel)` in a category `C` with finite limits: an internal poset
carrying internal top, bottom, binary meet, binary join, and Heyting implication morphisms
satisfying the generalized-element universal properties. -/
structure InternalHeytingAlgebra (C : Type u) [Category.{v} C] [HasFiniteLimits C] (A : C) where
  /-- Internal partial-order relation on `A`. -/
  rel : Subobject (Limits.prod A A)
  /-- Reflexivity of `rel`. -/
  refl : rel.IsReflexiveRel
  /-- Transitivity of `rel` on generalized elements. -/
  trans : ∀ ⦃W : C⦄ {a b c : W ⟶ A},
    rel.Factors (Limits.prod.lift a b) → rel.Factors (Limits.prod.lift b c) →
    rel.Factors (Limits.prod.lift a c)
  /-- Antisymmetry of `rel` on generalized elements. -/
  antisymm : ∀ ⦃W : C⦄ {a b : W ⟶ A},
    rel.Factors (Limits.prod.lift a b) → rel.Factors (Limits.prod.lift b a) → a = b
  /-- Top element morphism `⊤ : 1 ⟶ A`. -/
  topMor : ⊤_ C ⟶ A
  /-- Bottom element morphism `⊥ : 1 ⟶ A`. -/
  botMor : ⊤_ C ⟶ A
  /-- Binary meet morphism `∧ : A ⨯ A ⟶ A`. -/
  meetMor : Limits.prod A A ⟶ A
  /-- Binary join morphism `∨ : A ⨯ A ⟶ A`. -/
  joinMor : Limits.prod A A ⟶ A
  /-- Heyting implication morphism `⇒ : A ⨯ A ⟶ A`. -/
  himpMor : Limits.prod A A ⟶ A
  /-- Universal property of `topMor`. -/
  le_top : ∀ ⦃W : C⦄ (a : W ⟶ A),
    rel.Factors (Limits.prod.lift a (terminal.from W ≫ topMor))
  /-- Universal property of `botMor`. -/
  bot_le : ∀ ⦃W : C⦄ (a : W ⟶ A),
    rel.Factors (Limits.prod.lift (terminal.from W ≫ botMor) a)
  /-- Universal property of `meetMor`. -/
  le_meet_iff : ∀ ⦃W : C⦄ (c a b : W ⟶ A),
    rel.Factors (Limits.prod.lift c (Limits.prod.lift a b ≫ meetMor)) ↔
      rel.Factors (Limits.prod.lift c a) ∧ rel.Factors (Limits.prod.lift c b)
  /-- Universal property of `joinMor`. -/
  join_le_iff : ∀ ⦃W : C⦄ (a b c : W ⟶ A),
    rel.Factors (Limits.prod.lift (Limits.prod.lift a b ≫ joinMor) c) ↔
      rel.Factors (Limits.prod.lift a c) ∧ rel.Factors (Limits.prod.lift b c)
  /-- Heyting residuation universal property of `himpMor`. -/
  le_himp_iff : ∀ ⦃W : C⦄ (c a b : W ⟶ A),
    rel.Factors (Limits.prod.lift c (Limits.prod.lift a b ≫ himpMor)) ↔
      rel.Factors (Limits.prod.lift (Limits.prod.lift c a ≫ meetMor) b)

namespace InternalHeytingAlgebra

variable {C : Type u} [Category.{v} C] [HasFiniteLimits C]

/-- Internal reflexivity on generalized elements `a : W ⟶ A`. -/
theorem le_refl_factors {A : C} (H : InternalHeytingAlgebra C A) {W : C} (a : W ⟶ A) :
    H.rel.Factors (Limits.prod.lift a a) :=
  (Subobject.isReflexiveRel_iff_factors H.rel).mp H.refl a

/-- Internal transitivity on generalized elements `a, b, c : W ⟶ A`. -/
theorem le_trans_factors {A : C} (H : InternalHeytingAlgebra C A) {W : C} {a b c : W ⟶ A}
    (hab : H.rel.Factors (Limits.prod.lift a b)) (hbc : H.rel.Factors (Limits.prod.lift b c)) :
    H.rel.Factors (Limits.prod.lift a c) :=
  H.trans hab hbc

/-- Internal preorder property when `HasImages C` is available. -/
theorem isPreorderRel [HasImages C] {A : C} (H : InternalHeytingAlgebra C A) :
    H.rel.IsPreorderRel :=
  ⟨H.refl, (Subobject.isTransitiveRel_iff_factors H.rel).mpr fun _ _ _ _ hab hbc ↦ H.trans hab hbc⟩

/-- Internal base-change stability of `H.rel`: if `a ≤ b` then `p ≫ a ≤ p ≫ b`. -/
theorem le_comp {A : C} (H : InternalHeytingAlgebra C A) {V W : C} (p : V ⟶ W) {a b : W ⟶ A}
    (hab : H.rel.Factors (Limits.prod.lift a b)) :
    H.rel.Factors (Limits.prod.lift (p ≫ a) (p ≫ b)) := by
  have heq : Limits.prod.lift (p ≫ a) (p ≫ b) = p ≫ Limits.prod.lift a b := by
    apply Limits.prod.hom_ext <;> simp
  rw [heq]
  exact Subobject.factors_of_factors_right p hab

/-- Binary meet is monotone in both arguments. -/
theorem meet_mono {A : C} (H : InternalHeytingAlgebra C A) {W : C} {a₁ a₂ b₁ b₂ : W ⟶ A}
    (ha : H.rel.Factors (Limits.prod.lift a₁ a₂))
    (hb : H.rel.Factors (Limits.prod.lift b₁ b₂)) :
    H.rel.Factors (Limits.prod.lift (Limits.prod.lift a₁ b₁ ≫ H.meetMor)
      (Limits.prod.lift a₂ b₂ ≫ H.meetMor)) := by
  rw [H.le_meet_iff]
  have hm := (H.le_meet_iff (Limits.prod.lift a₁ b₁ ≫ H.meetMor) a₁ b₁).mp
    (H.le_refl_factors _)
  exact ⟨H.le_trans_factors hm.1 ha, H.le_trans_factors hm.2 hb⟩

/-- Left meet projection `a ∧ b ≤ a`. -/
theorem meet_le_left {A : C} (H : InternalHeytingAlgebra C A) {W : C} (a b : W ⟶ A) :
    H.rel.Factors (Limits.prod.lift (Limits.prod.lift a b ≫ H.meetMor) a) :=
  ((H.le_meet_iff (Limits.prod.lift a b ≫ H.meetMor) a b).mp (H.le_refl_factors _)).1

/-- Right meet projection `a ∧ b ≤ b`. -/
theorem meet_le_right {A : C} (H : InternalHeytingAlgebra C A) {W : C} (a b : W ⟶ A) :
    H.rel.Factors (Limits.prod.lift (Limits.prod.lift a b ≫ H.meetMor) b) :=
  ((H.le_meet_iff (Limits.prod.lift a b ≫ H.meetMor) a b).mp (H.le_refl_factors _)).2

/-- Internal commutativity of binary meet `a ∧ b = b ∧ a`. -/
theorem meet_comm {A : C} (H : InternalHeytingAlgebra C A) {W : C} (a b : W ⟶ A) :
    Limits.prod.lift a b ≫ H.meetMor = Limits.prod.lift b a ≫ H.meetMor := by
  apply H.antisymm
  · rw [H.le_meet_iff]
    exact ⟨H.meet_le_right a b, H.meet_le_left a b⟩
  · rw [H.le_meet_iff]
    exact ⟨H.meet_le_right b a, H.meet_le_left b a⟩

/-- Left join inclusion `a ≤ a ∨ b`. -/
theorem le_join_left {A : C} (H : InternalHeytingAlgebra C A) {W : C} (a b : W ⟶ A) :
    H.rel.Factors (Limits.prod.lift a (Limits.prod.lift a b ≫ H.joinMor)) :=
  ((H.join_le_iff a b (Limits.prod.lift a b ≫ H.joinMor)).mp (H.le_refl_factors _)).1

/-- Right join inclusion `b ≤ a ∨ b`. -/
theorem le_join_right {A : C} (H : InternalHeytingAlgebra C A) {W : C} (a b : W ⟶ A) :
    H.rel.Factors (Limits.prod.lift b (Limits.prod.lift a b ≫ H.joinMor)) :=
  ((H.join_le_iff a b (Limits.prod.lift a b ≫ H.joinMor)).mp (H.le_refl_factors _)).2

/-- Internal modus ponens: `(a ⇒ b) ∧ a ≤ b`. -/
theorem himp_meet_le {A : C} (H : InternalHeytingAlgebra C A) {W : C} (a b : W ⟶ A) :
    H.rel.Factors
      (Limits.prod.lift (Limits.prod.lift (Limits.prod.lift a b ≫ H.himpMor) a ≫ H.meetMor) b) :=
  (H.le_himp_iff (Limits.prod.lift a b ≫ H.himpMor) a b).mp (H.le_refl_factors _)

/-- Internal exponentiation/adjunction unit: `⊤ ≤ a ⇒ b ↔ a ≤ b`. -/
theorem top_le_himp_iff {A : C} (H : InternalHeytingAlgebra C A) {W : C} (a b : W ⟶ A) :
    H.rel.Factors (Limits.prod.lift (terminal.from W ≫ H.topMor) (Limits.prod.lift a b ≫ H.himpMor))
      ↔ H.rel.Factors (Limits.prod.lift a b) := by
  rw [H.le_himp_iff]
  constructor
  · intro h
    refine H.le_trans_factors ?_ h
    rw [H.le_meet_iff]
    exact ⟨H.le_top a, H.le_refl_factors a⟩
  · intro hab
    exact H.le_trans_factors (H.meet_le_right _ a) hab

end InternalHeytingAlgebra

section PowerObjectHeyting

variable {C : Type u} [Category.{v} C] [HasFiniteLimits C]
variable [HasPowerObjects C] (𝒞 : Subobject.Classifier C)

private noncomputable def powerObjectBotMor {X : C} (P : PowerObject X) : ⊤_ C ⟶ P.obj :=
  P.predTranspose 𝒞
    ((Limits.prod.fst : Limits.prod X (⊤_ C) ⟶ X) ≫ 𝒞.forallProp (P.memPred 𝒞))

private noncomputable def powerObjectJoinPred {X : C} (P : PowerObject X) :
    Limits.prod (Limits.prod X (Limits.prod P.obj P.obj)) P.obj ⟶ 𝒞.Ω :=
  let g₁ : Limits.prod (Limits.prod X (Limits.prod P.obj P.obj)) P.obj ⟶ P.obj :=
    Limits.prod.fst ≫ Limits.prod.snd ≫ Limits.prod.fst
  let g₂ : Limits.prod (Limits.prod X (Limits.prod P.obj P.obj)) P.obj ⟶ P.obj :=
    Limits.prod.fst ≫ Limits.prod.snd ≫ Limits.prod.snd
  let x : Limits.prod (Limits.prod X (Limits.prod P.obj P.obj)) P.obj ⟶ X :=
    Limits.prod.fst ≫ Limits.prod.fst
  let u : Limits.prod (Limits.prod X (Limits.prod P.obj P.obj)) P.obj ⟶ P.obj :=
    Limits.prod.snd
  let hyp : Limits.prod (Limits.prod X (Limits.prod P.obj P.obj)) P.obj ⟶ 𝒞.Ω :=
    Limits.prod.lift (Limits.prod.lift g₁ u ≫ P.lePred 𝒞)
      (Limits.prod.lift g₂ u ≫ P.lePred 𝒞) ≫ 𝒞.conjHom
  let concl : Limits.prod (Limits.prod X (Limits.prod P.obj P.obj)) P.obj ⟶ 𝒞.Ω :=
    Limits.prod.lift x u ≫ P.memPred 𝒞
  Limits.prod.lift hyp concl ≫ 𝒞.impHom

private noncomputable def powerObjectJoinMor {X : C} (P : PowerObject X) :
    Limits.prod P.obj P.obj ⟶ P.obj :=
  P.predTranspose 𝒞
    ((Limits.prod.associator X P.obj P.obj).inv ≫
      Limits.prod.map (𝟙 (Limits.prod X P.obj)) (𝟙 P.obj) ≫
      (Limits.prod.associator X P.obj P.obj).hom ≫
      𝒞.forallProp (powerObjectJoinPred 𝒞 P))

private lemma forces_powerObjectJoinMor_iff {X W : C} (P : PowerObject X)
    (a : W ⟶ X) (g₁ g₂ : W ⟶ P.obj) :
    𝒞.Forces (Limits.prod.lift a (Limits.prod.lift g₁ g₂ ≫ powerObjectJoinMor 𝒞 P))
      (P.memPred 𝒞) ↔
      ∀ ⦃V : C⦄ (p : V ⟶ W) (u : V ⟶ P.obj),
        P.relEquiv V (p ≫ g₁) ≤ P.relEquiv V u →
        P.relEquiv V (p ≫ g₂) ≤ P.relEquiv V u →
        𝒞.Forces (Limits.prod.lift (p ≫ a) u) (P.memPred 𝒞) := by
  have h1 : Limits.prod.lift a (Limits.prod.lift g₁ g₂ ≫ powerObjectJoinMor 𝒞 P) =
      Limits.prod.lift a (Limits.prod.lift g₁ g₂) ≫
        Limits.prod.map (𝟙 X) (powerObjectJoinMor 𝒞 P) := by
    apply Limits.prod.hom_ext <;> simp
  have h2 : Limits.prod.map (𝟙 X) (powerObjectJoinMor 𝒞 P) ≫ P.memPred 𝒞 =
      𝒞.forallProp (powerObjectJoinPred 𝒞 P) := by
    dsimp [powerObjectJoinMor]
    rw [P.prod_map_id_predTranspose_comp_memPred]
    have hid : ((Limits.prod.associator X P.obj P.obj).inv ≫
        Limits.prod.map (𝟙 (Limits.prod X P.obj)) (𝟙 P.obj)) ≫
        (Limits.prod.associator X P.obj P.obj).hom =
        𝟙 (Limits.prod X (Limits.prod P.obj P.obj)) := by
      apply Limits.prod.hom_ext
      · simp
      · apply Limits.prod.hom_ext <;> simp
    rw [← assoc, ← assoc, hid, id_comp]
  rw [Subobject.Classifier.forces_def, h1, assoc, h2, ← Subobject.Classifier.forces_def,
    Subobject.Classifier.forces_forallProp_iff]
  constructor
  · intro h V p u hu1 hu2
    have hp := h p u
    dsimp only [powerObjectJoinPred] at hp
    rw [Subobject.Classifier.forces_impHom_iff] at hp
    have hp' := hp (𝟙 V)
    rw [id_comp] at hp'
    have hhyp : 𝒞.Forces (Limits.prod.lift (p ≫ Limits.prod.lift a (Limits.prod.lift g₁ g₂)) u)
        (Limits.prod.lift
          (Limits.prod.lift (Limits.prod.fst ≫ Limits.prod.snd ≫ Limits.prod.fst)
            Limits.prod.snd ≫ P.lePred 𝒞)
          (Limits.prod.lift (Limits.prod.fst ≫ Limits.prod.snd ≫ Limits.prod.snd)
            Limits.prod.snd ≫ P.lePred 𝒞) ≫ 𝒞.conjHom) := by
      rw [Subobject.Classifier.forces_conjHom_iff]
      have ha1 : Limits.prod.lift (p ≫ Limits.prod.lift a (Limits.prod.lift g₁ g₂)) u ≫
          Limits.prod.lift (Limits.prod.fst ≫ Limits.prod.snd ≫ Limits.prod.fst)
            Limits.prod.snd = Limits.prod.lift (p ≫ g₁) u := by
        apply Limits.prod.hom_ext <;> simp
      have ha2 : Limits.prod.lift (p ≫ Limits.prod.lift a (Limits.prod.lift g₁ g₂)) u ≫
          Limits.prod.lift (Limits.prod.fst ≫ Limits.prod.snd ≫ Limits.prod.snd)
            Limits.prod.snd = Limits.prod.lift (p ≫ g₂) u := by
        apply Limits.prod.hom_ext <;> simp
      constructor
      · rw [Subobject.Classifier.forces_def, ← assoc, ha1]
        exact (P.prod_lift_lePred_eq_trueConst_iff 𝒞 (p ≫ g₁) u).mpr hu1
      · rw [Subobject.Classifier.forces_def, ← assoc, ha2]
        exact (P.prod_lift_lePred_eq_trueConst_iff 𝒞 (p ≫ g₂) u).mpr hu2
    have hconcl := hp' hhyp
    have ha3 : Limits.prod.lift (p ≫ Limits.prod.lift a (Limits.prod.lift g₁ g₂)) u ≫
        Limits.prod.lift (Limits.prod.fst ≫ Limits.prod.fst) Limits.prod.snd =
        Limits.prod.lift (p ≫ a) u := by
      apply Limits.prod.hom_ext <;> simp
    rw [Subobject.Classifier.forces_def, ← assoc, ha3] at hconcl
    exact hconcl
  · intro h V p u
    dsimp only [powerObjectJoinPred]
    rw [Subobject.Classifier.forces_impHom_iff]
    intro U q hq
    rw [Subobject.Classifier.forces_conjHom_iff] at hq
    have ha1 : (q ≫ Limits.prod.lift (p ≫ Limits.prod.lift a (Limits.prod.lift g₁ g₂)) u) ≫
        Limits.prod.lift (Limits.prod.fst ≫ Limits.prod.snd ≫ Limits.prod.fst)
          Limits.prod.snd = Limits.prod.lift ((q ≫ p) ≫ g₁) (q ≫ u) := by
      apply Limits.prod.hom_ext <;> simp
    have ha2 : (q ≫ Limits.prod.lift (p ≫ Limits.prod.lift a (Limits.prod.lift g₁ g₂)) u) ≫
        Limits.prod.lift (Limits.prod.fst ≫ Limits.prod.snd ≫ Limits.prod.snd)
          Limits.prod.snd = Limits.prod.lift ((q ≫ p) ≫ g₂) (q ≫ u) := by
      apply Limits.prod.hom_ext <;> simp
    have ha3 : (q ≫ Limits.prod.lift (p ≫ Limits.prod.lift a (Limits.prod.lift g₁ g₂)) u) ≫
        Limits.prod.lift (Limits.prod.fst ≫ Limits.prod.fst) Limits.prod.snd =
        Limits.prod.lift ((q ≫ p) ≫ a) (q ≫ u) := by
      apply Limits.prod.hom_ext <;> simp
    have hq1 : P.relEquiv U ((q ≫ p) ≫ g₁) ≤ P.relEquiv U (q ≫ u) := by
      rw [← P.prod_lift_lePred_eq_trueConst_iff 𝒞, ← ha1, assoc]
      exact hq.1
    have hq2 : P.relEquiv U ((q ≫ p) ≫ g₂) ≤ P.relEquiv U (q ≫ u) := by
      rw [← P.prod_lift_lePred_eq_trueConst_iff 𝒞, ← ha2, assoc]
      exact hq.2
    rw [Subobject.Classifier.forces_def, ← assoc, ha3]
    exact h (q ≫ p) (q ≫ u) hq1 hq2

private lemma powerObjectJoinMor_branch_le {X W : C} (P : PowerObject X)
    (a₁ a₂ b c : W ⟶ P.obj)
    (hle : P.relEquiv W (Limits.prod.lift a₁ a₂ ≫ powerObjectJoinMor 𝒞 P) ≤ P.relEquiv W c)
    (hbranch : ∀ ⦃U : C⦄ (q : U ⟶ W) (u : U ⟶ P.obj),
      P.relEquiv U (q ≫ a₁) ≤ P.relEquiv U u → P.relEquiv U (q ≫ a₂) ≤ P.relEquiv U u →
      P.relEquiv U (q ≫ b) ≤ P.relEquiv U u) :
    P.relEquiv W b ≤ P.relEquiv W c := by
  rw [Subobject.Classifier.powerObject_le_iff_forces_memPred 𝒞 P]
  intro V p x hx
  have hjoin : 𝒞.Forces (Limits.prod.lift x (p ≫ Limits.prod.lift a₁ a₂ ≫
      powerObjectJoinMor 𝒞 P)) (P.memPred 𝒞) := by
    have hcomp : p ≫ Limits.prod.lift a₁ a₂ ≫ powerObjectJoinMor 𝒞 P =
        Limits.prod.lift (p ≫ a₁) (p ≫ a₂) ≫ powerObjectJoinMor 𝒞 P := by
      rw [← assoc]; congr 1; apply Limits.prod.hom_ext <;> simp
    rw [hcomp, forces_powerObjectJoinMor_iff]
    intro U q u hu1 hu2
    have hx' := (Subobject.Classifier.forces_def _ _ _).mp hx
    have hqu : 𝒞.Forces (Limits.prod.lift (q ≫ x) ((q ≫ p) ≫ b)) (P.memPred 𝒞) := by
      have heq : Limits.prod.lift (q ≫ x) ((q ≫ p) ≫ b) = q ≫ Limits.prod.lift x (p ≫ b) := by
        apply Limits.prod.hom_ext <;> simp
      rw [Subobject.Classifier.forces_def, heq, assoc, hx', 𝒞.comp_trueConst]
    have hqu' : (P.relEquiv U (q ≫ p ≫ b)).Factors (Limits.prod.lift (q ≫ x) (𝟙 U)) := by
      have heq : Limits.prod.lift (q ≫ x) (𝟙 U) ≫ Limits.prod.map (𝟙 X) (q ≫ p ≫ b) =
          Limits.prod.lift (q ≫ x) (q ≫ p ≫ b) := by
        apply Limits.prod.hom_ext <;> simp
      rw [P.relEquiv_apply, Limits.pullback_factors_iff, heq,
        ← P.prod_lift_memPred_eq_trueConst_iff 𝒞, ← Subobject.Classifier.forces_def]
      simpa [assoc] using hqu
    have hbu := hbranch (q ≫ p) u (by simpa [assoc] using hu1) (by simpa [assoc] using hu2)
    have hle_u := Subobject.factors_of_le _ (by simpa [assoc] using hbu) hqu'
    have heq_u : Limits.prod.lift (q ≫ x) u =
        Limits.prod.lift (q ≫ x) (𝟙 U) ≫ Limits.prod.map (𝟙 X) u := by
      apply Limits.prod.hom_ext <;> simp
    rw [Subobject.Classifier.forces_def, P.prod_lift_memPred_eq_trueConst_iff, heq_u,
      ← Limits.pullback_factors_iff, ← P.relEquiv_apply]
    exact hle_u
  exact (Subobject.Classifier.powerObject_le_iff_forces_memPred 𝒞 P _ _).mp hle p x hjoin

/-- Every power object `P : PowerObject X` in a category with finite limits and power objects
carries a canonical `InternalHeytingAlgebra C P.obj`, constructed without colimit assumptions via
impredicative quantification for `⊥` and `∨`. -/
noncomputable def powerObjectInternalHeytingAlgebra {X : C} (P : PowerObject X) :
    InternalHeytingAlgebra C P.obj where
  rel := P.leRelSubobject 𝒞
  refl := P.isReflexiveRel_leRelSubobject 𝒞
  trans {W a b c} hab hbc := by
    rw [P.leRelSubobject_factors_iff] at hab hbc ⊢
    exact hab.trans hbc
  antisymm {W a b} h₁₂ h₂₁ := P.leRelSubobject_antisymm 𝒞 h₁₂ h₂₁
  topMor := P.topHom 𝒞 (⊤_ C)
  botMor := powerObjectBotMor 𝒞 P
  meetMor := P.conjHom 𝒞
  joinMor := powerObjectJoinMor 𝒞 P
  himpMor := P.impHom 𝒞
  le_top {W} a := by
    rw [P.leRelSubobject_factors_iff, P.relEquiv_comp, P.relEquiv_topHom, Subobject.pullback_top]
    exact le_top
  bot_le {W} a := by
    rw [P.leRelSubobject_factors_iff, Subobject.Classifier.powerObject_le_iff_forces_memPred 𝒞 P]
    intro V p x hx
    have hterm : p ≫ terminal.from W = terminal.from V := Subsingleton.elim _ _
    have hcomp : Limits.prod.lift x (p ≫ terminal.from W ≫ powerObjectBotMor 𝒞 P) =
        Limits.prod.lift x (terminal.from V) ≫
          Limits.prod.map (𝟙 X) (powerObjectBotMor 𝒞 P) := by
      apply Limits.prod.hom_ext
      · simp
      · rw [Limits.prod.lift_snd, assoc, Limits.prod.map_snd, Limits.prod.lift_snd_assoc,
          ← assoc, hterm]
    rw [Subobject.Classifier.forces_def, hcomp, assoc, powerObjectBotMor,
      P.prod_map_id_predTranspose_comp_memPred, ← assoc, Limits.prod.lift_fst,
      ← Subobject.Classifier.forces_def, Subobject.Classifier.forces_forallProp_iff] at hx
    have hx' := hx (𝟙 V) (p ≫ a)
    rwa [id_comp] at hx'
  le_meet_iff {W} c a b := by
    rw [P.leRelSubobject_factors_iff, P.leRelSubobject_factors_iff, P.leRelSubobject_factors_iff,
      P.relEquiv_prod_lift_conjHom, le_inf_iff]
  join_le_iff {W} a b c := by
    rw [P.leRelSubobject_factors_iff, P.leRelSubobject_factors_iff, P.leRelSubobject_factors_iff]
    constructor
    · intro hle
      exact ⟨powerObjectJoinMor_branch_le 𝒞 P a b a c hle (fun _ _ _ hu1 _ ↦ hu1),
        powerObjectJoinMor_branch_le 𝒞 P a b b c hle (fun _ _ _ _ hu2 ↦ hu2)⟩
    · rintro ⟨hac, hbc⟩
      rw [Subobject.Classifier.powerObject_le_iff_forces_memPred 𝒞 P]
      intro V p x hx
      have hcomp : p ≫ Limits.prod.lift a b ≫ powerObjectJoinMor 𝒞 P =
          Limits.prod.lift (p ≫ a) (p ≫ b) ≫ powerObjectJoinMor 𝒞 P := by
        rw [← assoc]; congr 1; apply Limits.prod.hom_ext <;> simp
      rw [hcomp, forces_powerObjectJoinMor_iff] at hx
      have hac' : P.relEquiv V (p ≫ a) ≤ P.relEquiv V (p ≫ c) := by
        rw [P.relEquiv_comp, P.relEquiv_comp]
        exact (Subobject.pullback _).monotone hac
      have hbc' : P.relEquiv V (p ≫ b) ≤ P.relEquiv V (p ≫ c) := by
        rw [P.relEquiv_comp, P.relEquiv_comp]
        exact (Subobject.pullback _).monotone hbc
      have hx' := hx (𝟙 V) (p ≫ c) (by simpa using hac') (by simpa using hbc')
      rwa [id_comp] at hx'
  le_himp_iff {W} c a b := by
    rw [P.leRelSubobject_factors_iff, P.leRelSubobject_factors_iff,
      P.relEquiv_prod_lift_impHom, P.relEquiv_prod_lift_conjHom, 𝒞.le_subobjectHimp_iff]

/-- Underlying internal relation of `powerObjectInternalHeytingAlgebra 𝒞 P` is
`P.leRelSubobject 𝒞`. -/
@[simp]
theorem powerObjectInternalHeytingAlgebra_rel {X : C} (P : PowerObject X) :
    (powerObjectInternalHeytingAlgebra 𝒞 P).rel = P.leRelSubobject 𝒞 := by
  rfl

/-- Top morphism of `powerObjectInternalHeytingAlgebra 𝒞 P` is `P.topHom 𝒞 (⊤_ C)`. -/
@[simp]
theorem powerObjectInternalHeytingAlgebra_topMor {X : C} (P : PowerObject X) :
    (powerObjectInternalHeytingAlgebra 𝒞 P).topMor = P.topHom 𝒞 (⊤_ C) := by
  rfl

/-- Meet morphism of `powerObjectInternalHeytingAlgebra 𝒞 P` is `P.conjHom 𝒞`. -/
@[simp]
theorem powerObjectInternalHeytingAlgebra_meetMor {X : C} (P : PowerObject X) :
    (powerObjectInternalHeytingAlgebra 𝒞 P).meetMor = P.conjHom 𝒞 := by
  rfl

/-- Heyting implication morphism of `powerObjectInternalHeytingAlgebra 𝒞 P` is `P.impHom 𝒞`. -/
@[simp]
theorem powerObjectInternalHeytingAlgebra_himpMor {X : C} (P : PowerObject X) :
    (powerObjectInternalHeytingAlgebra 𝒞 P).himpMor = P.impHom 𝒞 := by
  rfl

end PowerObjectHeyting

end InternalHeyting

/-! ### 3. Categorical Order Algebras for (IS4), Distributivity, and MAO-Couples -/

section ModalAlgebras

/-- A categorical order model of `(IS4)`: an internal Heyting algebra `(A, algebra)` equipped
with a cartesian monoidal internal comonad `d : A ⟶ A` (modeling `□`) and a `d`-strong internal
monad `t : A ⟶ A` (modeling `◇`). -/
structure Is4OrderAlgebra (C : Type u) [Category.{v} C] [HasFiniteLimits C] (A : C) where
  /-- Underlying internal Heyting algebra structure on `A`. -/
  algebra : InternalHeytingAlgebra C A
  /-- Necessity endomorphism `□` on `A`. -/
  d : A ⟶ A
  /-- Possibility endomorphism `◇` on `A`. -/
  t : A ⟶ A
  /-- Internal comonad axioms for `d`. -/
  d_comonad : Subobject.IsInternalComonad algebra.rel d
  /-- Preservation of top `⊤` by `d`. -/
  d_top : algebra.topMor ≫ d = algebra.topMor
  /-- Preservation of binary meets `∧` by `d`. -/
  d_meet : algebra.meetMor ≫ d = Limits.prod.map d d ≫ algebra.meetMor
  /-- Internal monad axioms for `t`. -/
  t_monad : Subobject.IsInternalMonad algebra.rel t
  /-- Internal `d`-strength inequality `d ∧ t ≤ t(d ∧ 1)`. -/
  t_strength : algebra.rel.Factors
    (Limits.prod.lift (Limits.prod.map d t ≫ algebra.meetMor)
      (Limits.prod.map d (𝟙 A) ≫ algebra.meetMor ≫ t))

/-- A distributive categorical order model of `(IS4)`: an `Is4OrderAlgebra` additionally
satisfying the distributive law `t ∘ d ≤ d ∘ t` (i.e., `d ≫ t ≤ t ≫ d`), validating
`(C) : ◇□φ ⊃ □◇φ`. -/
structure IsDistributiveOrderIs4 (C : Type u) [Category.{v} C] [HasFiniteLimits C] (A : C)
    extends Is4OrderAlgebra C A where
  /-- Distributive inequality `d ≫ t ≤ t ≫ d` (`◇□ ≤ □◇`). -/
  distributive : toIs4OrderAlgebra.algebra.rel.Factors (Limits.prod.lift (d ≫ t) (t ≫ d))

/-- An MAO-couple (Reyes 1991 / Reyes–Zolfaghari 1991): an internal Heyting algebra `(A, algebra)`
with an idempotent comonad `d : A ⟶ A` and an idempotent monad `t : A ⟶ A` satisfying the
adjointness `t ⊣ d` and `t(1 ∧ d) = t ∧ d`. -/
structure MaoCouple (C : Type u) [Category.{v} C] [HasFiniteLimits C] (A : C) where
  /-- Underlying internal Heyting algebra structure on `A`. -/
  algebra : InternalHeytingAlgebra C A
  /-- Idempotent necessity comonad `□` on `A`. -/
  d : A ⟶ A
  /-- Idempotent possibility monad `◇` on `A`. -/
  t : A ⟶ A
  /-- Internal comonad axioms for `d`. -/
  d_comonad : Subobject.IsInternalComonad algebra.rel d
  /-- Idempotence `d ≫ d = d`. -/
  d_idem : d ≫ d = d
  /-- Internal monad axioms for `t`. -/
  t_monad : Subobject.IsInternalMonad algebra.rel t
  /-- Idempotence `t ≫ t = t`. -/
  t_idem : t ≫ t = t
  /-- Adjoint modality `t ⊣ d`. -/
  adj : Subobject.IsInternalAdjunction algebra.rel algebra.rel t d
  /-- Interaction law `t(1 ∧ d) = t ∧ d`. -/
  t_meet_d : Limits.prod.map (𝟙 A) d ≫ algebra.meetMor ≫ t =
    Limits.prod.map t d ≫ algebra.meetMor

variable {C : Type u} [Category.{v} C] [HasFiniteLimits C]

namespace Is4OrderAlgebra

/-- Order-preservation of `M.d` on generalized elements `a ≤ b`. -/
theorem d_mono {A : C} (M : Is4OrderAlgebra C A) {W : C} {a b : W ⟶ A}
    (h : M.algebra.rel.Factors (Limits.prod.lift a b)) :
    M.algebra.rel.Factors (Limits.prod.lift (a ≫ M.d) (b ≫ M.d)) :=
  ((Subobject.isInternalMonotone_iff_factors M.algebra.rel M.algebra.rel M.d).mp
    M.d_comonad.1) a b h

/-- Counit inequality `a ≫ d ≤ a` on generalized elements. -/
theorem d_le_self {A : C} (M : Is4OrderAlgebra C A) {W : C} (a : W ⟶ A) :
    M.algebra.rel.Factors (Limits.prod.lift (a ≫ M.d) a) := by
  have heq : Limits.prod.lift (a ≫ M.d) a = a ≫ Limits.prod.lift M.d (𝟙 A) := by
    apply Limits.prod.hom_ext <;> simp
  rw [heq]
  exact Subobject.factors_of_factors_right a M.d_comonad.2.1

/-- Comultiplication inequality `a ≫ d ≤ a ≫ d ≫ d` on generalized elements. -/
theorem d_le_d_d {A : C} (M : Is4OrderAlgebra C A) {W : C} (a : W ⟶ A) :
    M.algebra.rel.Factors (Limits.prod.lift (a ≫ M.d) (a ≫ M.d ≫ M.d)) := by
  have heq : Limits.prod.lift (a ≫ M.d) (a ≫ M.d ≫ M.d) =
      a ≫ Limits.prod.lift M.d (M.d ≫ M.d) := by
    apply Limits.prod.hom_ext <;> simp
  rw [heq]
  exact Subobject.factors_of_factors_right a M.d_comonad.2.2

/-- Order-preservation of `M.t` on generalized elements `a ≤ b`. -/
theorem t_mono {A : C} (M : Is4OrderAlgebra C A) {W : C} {a b : W ⟶ A}
    (h : M.algebra.rel.Factors (Limits.prod.lift a b)) :
    M.algebra.rel.Factors (Limits.prod.lift (a ≫ M.t) (b ≫ M.t)) :=
  ((Subobject.isInternalMonotone_iff_factors M.algebra.rel M.algebra.rel M.t).mp
    M.t_monad.1) a b h

/-- Unit inequality `a ≤ a ≫ t` on generalized elements. -/
theorem self_le_t {A : C} (M : Is4OrderAlgebra C A) {W : C} (a : W ⟶ A) :
    M.algebra.rel.Factors (Limits.prod.lift a (a ≫ M.t)) := by
  have heq : Limits.prod.lift a (a ≫ M.t) = a ≫ Limits.prod.lift (𝟙 A) M.t := by
    apply Limits.prod.hom_ext <;> simp
  rw [heq]
  exact Subobject.factors_of_factors_right a M.t_monad.2.1

/-- Multiplication inequality `a ≫ t ≫ t ≤ a ≫ t` on generalized elements. -/
theorem t_t_le_t {A : C} (M : Is4OrderAlgebra C A) {W : C} (a : W ⟶ A) :
    M.algebra.rel.Factors (Limits.prod.lift (a ≫ M.t ≫ M.t) (a ≫ M.t)) := by
  have heq : Limits.prod.lift (a ≫ M.t ≫ M.t) (a ≫ M.t) =
      a ≫ Limits.prod.lift (M.t ≫ M.t) M.t := by
    apply Limits.prod.hom_ext <;> simp
  rw [heq]
  exact Subobject.factors_of_factors_right a M.t_monad.2.2

/-- Distribution of `M.d` over binary meet on generalized elements. -/
theorem comp_meet_d {A : C} (M : Is4OrderAlgebra C A) {W : C} (a b : W ⟶ A) :
    Limits.prod.lift a b ≫ M.algebra.meetMor ≫ M.d =
      Limits.prod.lift (a ≫ M.d) (b ≫ M.d) ≫ M.algebra.meetMor := by
  rw [M.d_meet, ← assoc, Limits.prod.lift_map]

/-- Generalized-element strength law: `d(a) ∧ t(b) ≤ t(d(a) ∧ b)`. -/
theorem d_meet_t_le {A : C} (M : Is4OrderAlgebra C A) {W : C} (a b : W ⟶ A) :
    M.algebra.rel.Factors
      (Limits.prod.lift (Limits.prod.lift (a ≫ M.d) (b ≫ M.t) ≫ M.algebra.meetMor)
        (Limits.prod.lift (a ≫ M.d) b ≫ M.algebra.meetMor ≫ M.t)) := by
  have heq : Limits.prod.lift (Limits.prod.lift (a ≫ M.d) (b ≫ M.t) ≫ M.algebra.meetMor)
      (Limits.prod.lift (a ≫ M.d) b ≫ M.algebra.meetMor ≫ M.t) =
      Limits.prod.lift a b ≫
        Limits.prod.lift (Limits.prod.map M.d M.t ≫ M.algebra.meetMor)
          (Limits.prod.map M.d (𝟙 A) ≫ M.algebra.meetMor ≫ M.t) := by
    apply Limits.prod.hom_ext
    · simp only [Limits.prod.lift_fst, Limits.prod.comp_lift, Limits.prod.lift_map_assoc,
        comp_id]
    · simp only [Limits.prod.lift_snd, Limits.prod.comp_lift, ← assoc, Limits.prod.lift_map,
        comp_id]
  rw [heq]
  exact Subobject.factors_of_factors_right (Limits.prod.lift a b) M.t_strength

/-- Interpretation of a `ModalFormula` in an `Is4OrderAlgebra C A` under a generalized-element
valuation `v : ℕ → (W ⟶ A)`. -/
@[expose]
noncomputable def evalFormula {A : C} (M : Is4OrderAlgebra C A) {W : C} (v : ℕ → (W ⟶ A)) :
    ModalFormula → (W ⟶ A)
  | .atom n => v n
  | .bot => terminal.from W ≫ M.algebra.botMor
  | .top => terminal.from W ≫ M.algebra.topMor
  | .conj φ ψ => Limits.prod.lift (M.evalFormula v φ) (M.evalFormula v ψ) ≫ M.algebra.meetMor
  | .disj φ ψ => Limits.prod.lift (M.evalFormula v φ) (M.evalFormula v ψ) ≫ M.algebra.joinMor
  | .imp φ ψ => Limits.prod.lift (M.evalFormula v φ) (M.evalFormula v ψ) ≫ M.algebra.himpMor
  | .box φ => M.evalFormula v φ ≫ M.d
  | .diamond φ => M.evalFormula v φ ≫ M.t

@[simp]
theorem evalFormula_atom {A : C} (M : Is4OrderAlgebra C A) {W : C} (v : ℕ → (W ⟶ A)) (n : ℕ) :
    M.evalFormula v (.atom n) = v n := rfl

@[simp]
theorem evalFormula_bot {A : C} (M : Is4OrderAlgebra C A) {W : C} (v : ℕ → (W ⟶ A)) :
    M.evalFormula v .bot = terminal.from W ≫ M.algebra.botMor := rfl

@[simp]
theorem evalFormula_top {A : C} (M : Is4OrderAlgebra C A) {W : C} (v : ℕ → (W ⟶ A)) :
    M.evalFormula v .top = terminal.from W ≫ M.algebra.topMor := rfl

@[simp]
theorem evalFormula_conj {A : C} (M : Is4OrderAlgebra C A) {W : C} (v : ℕ → (W ⟶ A))
    (φ ψ : ModalFormula) :
    M.evalFormula v (.conj φ ψ) =
      Limits.prod.lift (M.evalFormula v φ) (M.evalFormula v ψ) ≫ M.algebra.meetMor := rfl

@[simp]
theorem evalFormula_disj {A : C} (M : Is4OrderAlgebra C A) {W : C} (v : ℕ → (W ⟶ A))
    (φ ψ : ModalFormula) :
    M.evalFormula v (.disj φ ψ) =
      Limits.prod.lift (M.evalFormula v φ) (M.evalFormula v ψ) ≫ M.algebra.joinMor := rfl

@[simp]
theorem evalFormula_imp {A : C} (M : Is4OrderAlgebra C A) {W : C} (v : ℕ → (W ⟶ A))
    (φ ψ : ModalFormula) :
    M.evalFormula v (.imp φ ψ) =
      Limits.prod.lift (M.evalFormula v φ) (M.evalFormula v ψ) ≫ M.algebra.himpMor := rfl

@[simp]
theorem evalFormula_box {A : C} (M : Is4OrderAlgebra C A) {W : C} (v : ℕ → (W ⟶ A))
    (φ : ModalFormula) :
    M.evalFormula v (.box φ) = M.evalFormula v φ ≫ M.d := rfl

@[simp]
theorem evalFormula_diamond {A : C} (M : Is4OrderAlgebra C A) {W : C} (v : ℕ → (W ⟶ A))
    (φ : ModalFormula) :
    M.evalFormula v (.diamond φ) = M.evalFormula v φ ≫ M.t := rfl

private lemma mp_factors {A : C} (M : Is4OrderAlgebra C A) {W : C} {c a b : W ⟶ A}
    (hab : M.algebra.rel.Factors (Limits.prod.lift c (Limits.prod.lift a b ≫ M.algebra.himpMor)))
    (ha : M.algebra.rel.Factors (Limits.prod.lift c a)) :
    M.algebra.rel.Factors (Limits.prod.lift c b) := by
  refine M.algebra.le_trans_factors ?_ ((M.algebra.le_himp_iff c a b).mp hab)
  rw [M.algebra.le_meet_iff]
  exact ⟨M.algebra.le_refl_factors c, ha⟩

/-- **Soundness of `(IS4)`**: every `(IS4)`-derivable formula evaluates to `⊤` in every
`Is4OrderAlgebra C A` under every generalized-element valuation. -/
theorem sound {A : C} (M : Is4OrderAlgebra C A) {W : C} (v : ℕ → (W ⟶ A)) {φ : ModalFormula}
    (h : Is4Derivable φ) :
    M.evalFormula v φ = terminal.from W ≫ M.algebra.topMor := by
  have htop_iff : ∀ a : W ⟶ A,
      a = terminal.from W ≫ M.algebra.topMor ↔
        M.algebra.rel.Factors (Limits.prod.lift (terminal.from W ≫ M.algebra.topMor) a) :=
    fun a ↦ ⟨fun ha ↦ ha ▸ M.algebra.le_refl_factors _,
      fun hle ↦ M.algebra.antisymm (M.algebra.le_top a) hle⟩
  induction h with
  | k φ ψ =>
    rw [htop_iff]; simp only [evalFormula_imp]
    rw [M.algebra.le_himp_iff, M.algebra.le_himp_iff]
    exact M.algebra.le_trans_factors (M.algebra.meet_le_left _ _) (M.algebra.meet_le_right _ _)
  | s φ ψ χ =>
    rw [htop_iff]; simp only [evalFormula_imp]
    rw [M.algebra.le_himp_iff, M.algebra.le_himp_iff, M.algebra.le_himp_iff]
    let p₁ := M.evalFormula v φ
    let p₂ := M.evalFormula v ψ
    let p₃ := M.evalFormula v χ
    let g := Limits.prod.lift p₁ (Limits.prod.lift p₂ p₃ ≫ M.algebra.himpMor) ≫ M.algebra.himpMor
    let h₁ := Limits.prod.lift p₁ p₂ ≫ M.algebra.himpMor
    let ctx := Limits.prod.lift (Limits.prod.lift (Limits.prod.lift (terminal.from W ≫
      M.algebra.topMor) g ≫ M.algebra.meetMor) h₁ ≫ M.algebra.meetMor) p₁ ≫ M.algebra.meetMor
    have hctx_g : M.algebra.rel.Factors (Limits.prod.lift ctx g) :=
      M.algebra.le_trans_factors (M.algebra.meet_le_left _ _)
        (M.algebra.le_trans_factors (M.algebra.meet_le_left _ _) (M.algebra.meet_le_right _ _))
    have hctx_h1 : M.algebra.rel.Factors (Limits.prod.lift ctx h₁) :=
      M.algebra.le_trans_factors (M.algebra.meet_le_left _ _) (M.algebra.meet_le_right _ _)
    have hctx_p1 : M.algebra.rel.Factors (Limits.prod.lift ctx p₁) :=
      M.algebra.meet_le_right _ _
    exact mp_factors M (mp_factors M hctx_g hctx_p1) (mp_factors M hctx_h1 hctx_p1)
  | topIntro => rfl
  | botElim φ =>
    rw [htop_iff]; simp only [evalFormula_imp, evalFormula_bot]
    rw [M.algebra.le_himp_iff]
    exact M.algebra.le_trans_factors (M.algebra.meet_le_right _ _) (M.algebra.bot_le _)
  | conjIntro φ ψ =>
    rw [htop_iff]; simp only [evalFormula_imp, evalFormula_conj]
    rw [M.algebra.le_himp_iff, M.algebra.le_himp_iff, M.algebra.le_meet_iff]
    exact ⟨M.algebra.le_trans_factors (M.algebra.meet_le_left _ _) (M.algebra.meet_le_right _ _),
      M.algebra.meet_le_right _ _⟩
  | conjElimLeft φ ψ =>
    rw [htop_iff]; simp only [evalFormula_imp, evalFormula_conj]
    rw [M.algebra.le_himp_iff]
    exact M.algebra.le_trans_factors (M.algebra.meet_le_right _ _) (M.algebra.meet_le_left _ _)
  | conjElimRight φ ψ =>
    rw [htop_iff]; simp only [evalFormula_imp, evalFormula_conj]
    rw [M.algebra.le_himp_iff]
    exact M.algebra.le_trans_factors (M.algebra.meet_le_right _ _) (M.algebra.meet_le_right _ _)
  | disjIntroLeft φ ψ =>
    rw [htop_iff]; simp only [evalFormula_imp, evalFormula_disj]
    rw [M.algebra.le_himp_iff]
    exact M.algebra.le_trans_factors (M.algebra.meet_le_right _ _) (M.algebra.le_join_left _ _)
  | disjIntroRight φ ψ =>
    rw [htop_iff]; simp only [evalFormula_imp, evalFormula_disj]
    rw [M.algebra.le_himp_iff]
    exact M.algebra.le_trans_factors (M.algebra.meet_le_right _ _) (M.algebra.le_join_right _ _)
  | disjElim φ ψ χ =>
    rw [htop_iff]; simp only [evalFormula_imp, evalFormula_disj]
    rw [M.algebra.le_himp_iff, M.algebra.le_himp_iff, M.algebra.le_himp_iff]
    let a := M.evalFormula v φ
    let b := M.evalFormula v ψ
    let c := M.evalFormula v χ
    let g₁ := Limits.prod.lift a c ≫ M.algebra.himpMor
    let g₂ := Limits.prod.lift b c ≫ M.algebra.himpMor
    let pref := Limits.prod.lift (Limits.prod.lift (terminal.from W ≫ M.algebra.topMor) g₁ ≫
      M.algebra.meetMor) g₂ ≫ M.algebra.meetMor
    have hdisj : M.algebra.rel.Factors (Limits.prod.lift (Limits.prod.lift a b ≫ M.algebra.joinMor)
        (Limits.prod.lift pref c ≫ M.algebra.himpMor)) := by
      rw [M.algebra.join_le_iff]
      constructor
      · rw [M.algebra.le_himp_iff, M.algebra.meet_comm]
        exact M.algebra.le_trans_factors
          (M.algebra.meet_mono (M.algebra.le_trans_factors (M.algebra.meet_le_left _ _)
            (M.algebra.meet_le_right _ _)) (M.algebra.le_refl_factors a))
          (M.algebra.himp_meet_le a c)
      · rw [M.algebra.le_himp_iff, M.algebra.meet_comm]
        exact M.algebra.le_trans_factors
          (M.algebra.meet_mono (M.algebra.meet_le_right _ _) (M.algebra.le_refl_factors b))
          (M.algebra.himp_meet_le b c)
    rw [M.algebra.le_himp_iff, M.algebra.meet_comm] at hdisj
    exact hdisj
  | mp _ _ ih1 ih2 =>
    have h1 := (htop_iff _).mp ih1
    simp only [evalFormula_imp] at h1
    rw [M.algebra.top_le_himp_iff] at h1
    rw [ih2] at h1
    exact (htop_iff _).mpr h1
  | nec _ ih =>
    simp only [evalFormula_box]
    rw [ih, assoc, M.d_top]
  | kBox φ ψ =>
    rw [htop_iff]; simp only [evalFormula_imp, evalFormula_box]
    rw [M.algebra.le_himp_iff, M.algebra.le_himp_iff]
    let a := M.evalFormula v φ
    let b := M.evalFormula v ψ
    have hmeet : M.algebra.rel.Factors (Limits.prod.lift
        (Limits.prod.lift (Limits.prod.lift (terminal.from W ≫ M.algebra.topMor)
          ((Limits.prod.lift a b ≫ M.algebra.himpMor) ≫ M.d) ≫ M.algebra.meetMor)
          (a ≫ M.d) ≫ M.algebra.meetMor)
        ((Limits.prod.lift (Limits.prod.lift a b ≫ M.algebra.himpMor) a ≫
          M.algebra.meetMor) ≫ M.d)) := by
      have hrhs : (Limits.prod.lift (Limits.prod.lift a b ≫ M.algebra.himpMor) a ≫
          M.algebra.meetMor) ≫ M.d =
          Limits.prod.lift ((Limits.prod.lift a b ≫ M.algebra.himpMor) ≫ M.d) (a ≫ M.d) ≫
            M.algebra.meetMor := by
        rw [assoc, M.comp_meet_d]
      rw [hrhs]
      exact M.algebra.meet_mono
        (M.algebra.meet_le_right (terminal.from W ≫ M.algebra.topMor)
          ((Limits.prod.lift a b ≫ M.algebra.himpMor) ≫ M.d))
        (M.algebra.le_refl_factors (a ≫ M.d))
    exact M.algebra.le_trans_factors hmeet (M.d_mono (M.algebra.himp_meet_le a b))
  | tBox φ =>
    rw [htop_iff]; simp only [evalFormula_imp, evalFormula_box]
    rw [M.algebra.le_himp_iff]
    exact M.algebra.le_trans_factors (M.algebra.meet_le_right _ _) (M.d_le_self _)
  | tDiamond φ =>
    rw [htop_iff]; simp only [evalFormula_imp, evalFormula_diamond]
    rw [M.algebra.le_himp_iff]
    exact M.algebra.le_trans_factors (M.algebra.meet_le_right _ _) (M.self_le_t _)
  | fourBox φ =>
    rw [htop_iff]; simp only [evalFormula_imp, evalFormula_box]
    rw [M.algebra.le_himp_iff]
    exact M.algebra.le_trans_factors (M.algebra.meet_le_right _ _)
      (by simpa [assoc] using M.d_le_d_d (M.evalFormula v φ))
  | kDiamond φ ψ =>
    rw [htop_iff]; simp only [evalFormula_imp, evalFormula_box, evalFormula_diamond]
    rw [M.algebra.le_himp_iff, M.algebra.le_himp_iff]
    let a := M.evalFormula v φ
    let b := M.evalFormula v ψ
    have h1 : M.algebra.rel.Factors (Limits.prod.lift
        (Limits.prod.lift (Limits.prod.lift (terminal.from W ≫ M.algebra.topMor)
          ((Limits.prod.lift a (b ≫ M.t) ≫ M.algebra.himpMor) ≫ M.d) ≫ M.algebra.meetMor)
          (a ≫ M.t) ≫ M.algebra.meetMor)
        (Limits.prod.lift ((Limits.prod.lift a (b ≫ M.t) ≫ M.algebra.himpMor) ≫ M.d)
          (a ≫ M.t) ≫ M.algebra.meetMor)) :=
      M.algebra.meet_mono (M.algebra.meet_le_right _ _) (M.algebra.le_refl_factors _)
    have h2 := M.d_meet_t_le (Limits.prod.lift a (b ≫ M.t) ≫ M.algebra.himpMor) a
    have h3 : M.algebra.rel.Factors (Limits.prod.lift
        (Limits.prod.lift ((Limits.prod.lift a (b ≫ M.t) ≫ M.algebra.himpMor) ≫ M.d) a ≫
          M.algebra.meetMor ≫ M.t)
        ((b ≫ M.t) ≫ M.t)) := by
      simpa [assoc] using M.t_mono (M.algebra.le_trans_factors
        (M.algebra.meet_mono (M.d_le_self _) (M.algebra.le_refl_factors a))
        (M.algebra.himp_meet_le a (b ≫ M.t)))
    have h4 : M.algebra.rel.Factors (Limits.prod.lift ((b ≫ M.t) ≫ M.t) (b ≫ M.t)) := by
      simpa [assoc] using M.t_t_le_t b
    exact M.algebra.le_trans_factors h1 (M.algebra.le_trans_factors h2
      (M.algebra.le_trans_factors h3 h4))

end Is4OrderAlgebra

/-- Every `IsDistributiveOrderIs4` validates the distributive modal axiom `(C) : ◇□φ ⊃ □◇φ`. -/
theorem IsDistributiveOrderIs4.validates_C {A : C} (M : IsDistributiveOrderIs4 C A) {W : C}
    (v : ℕ → (W ⟶ A)) (φ : ModalFormula) :
    M.evalFormula v ((φ.box.diamond).imp (φ.diamond.box)) =
      terminal.from W ≫ M.algebra.topMor := by
  have h1 : M.algebra.rel.Factors
      (Limits.prod.lift (M.evalFormula v φ ≫ M.d ≫ M.t) (M.evalFormula v φ ≫ M.t ≫ M.d)) := by
    have heq : Limits.prod.lift (M.evalFormula v φ ≫ M.d ≫ M.t)
        (M.evalFormula v φ ≫ M.t ≫ M.d) =
        M.evalFormula v φ ≫ Limits.prod.lift (M.d ≫ M.t) (M.t ≫ M.d) := by
      apply Limits.prod.hom_ext <;> simp
    rw [heq]
    exact Subobject.factors_of_factors_right _ M.distributive
  refine M.algebra.antisymm (M.algebra.le_top _) ?_
  simp only [Is4OrderAlgebra.evalFormula_imp, Is4OrderAlgebra.evalFormula_box,
    Is4OrderAlgebra.evalFormula_diamond]
  rw [M.algebra.le_himp_iff]
  have h2 := M.algebra.le_trans_factors
    (M.algebra.meet_le_right (terminal.from W ≫ M.algebra.topMor)
      ((M.evalFormula v φ ≫ M.d) ≫ M.t))
    (by simpa [assoc] using h1)
  simpa [assoc] using h2

namespace MaoCouple

/-- Every `MaoCouple` is a categorical order model of `(IS4)`: the adjoint modality `t ⊣ d`
forces `d` to be cartesian monoidal (`d(⊤) = ⊤` and `d(a ∧ b) = d(a) ∧ d(b)`), and
`t(1 ∧ d) = t ∧ d` supplies `d`-strength. -/
@[expose]
noncomputable def toIs4OrderAlgebra {A : C} (M : MaoCouple C A) : Is4OrderAlgebra C A where
  algebra := M.algebra
  d := M.d
  t := M.t
  d_comonad := M.d_comonad
  d_top := by
    apply M.algebra.antisymm
    · simpa [Subsingleton.elim (terminal.from (⊤_ C)) (𝟙 (⊤_ C))] using
        M.algebra.le_top (M.algebra.topMor ≫ M.d)
    · have hadj : M.algebra.rel.Factors
          (Limits.prod.lift (M.algebra.topMor ≫ M.t) M.algebra.topMor) := by
        simpa [Subsingleton.elim (terminal.from (⊤_ C)) (𝟙 (⊤_ C))] using
          M.algebra.le_top (M.algebra.topMor ≫ M.t)
      have hdm : M.algebra.rel.Factors
          (Limits.prod.lift ((M.algebra.topMor ≫ M.t) ≫ M.d) (M.algebra.topMor ≫ M.d)) :=
        ((Subobject.isInternalMonotone_iff_factors M.algebra.rel M.algebra.rel M.d).mp
          M.d_comonad.1) (M.algebra.topMor ≫ M.t) M.algebra.topMor hadj
      rw [assoc] at hdm
      exact M.algebra.le_trans_factors (M.adj.unit_factors M.algebra.topMor) hdm
  d_meet := by
    have hcomp : Limits.prod.map M.d M.d ≫ M.algebra.meetMor =
        Limits.prod.lift (Limits.prod.fst ≫ M.d) (Limits.prod.snd ≫ M.d) ≫
          M.algebra.meetMor := by
      congr 1; apply Limits.prod.hom_ext <;> simp
    have hmeet_id : M.algebra.meetMor =
        Limits.prod.lift Limits.prod.fst Limits.prod.snd ≫ M.algebra.meetMor := by
      simp
    apply M.algebra.antisymm
    · have hlhs : M.algebra.rel.Factors
          (Limits.prod.lift (M.algebra.meetMor ≫ M.d)
            (Limits.prod.lift (Limits.prod.fst ≫ M.d) (Limits.prod.snd ≫ M.d) ≫
              M.algebra.meetMor)) := by
        rw [M.algebra.le_meet_iff]
        have hd_mono :=
          (Subobject.isInternalMonotone_iff_factors M.algebra.rel M.algebra.rel M.d).mp
            M.d_comonad.1
        have hm_l : M.algebra.rel.Factors (Limits.prod.lift M.algebra.meetMor Limits.prod.fst) := by
          simpa [← hmeet_id] using M.algebra.meet_le_left Limits.prod.fst Limits.prod.snd
        have hm_r : M.algebra.rel.Factors (Limits.prod.lift M.algebra.meetMor Limits.prod.snd) := by
          simpa [← hmeet_id] using M.algebra.meet_le_right Limits.prod.fst Limits.prod.snd
        exact ⟨hd_mono _ _ hm_l, hd_mono _ _ hm_r⟩
      simpa [← hcomp] using hlhs
    · have hgc' : M.algebra.rel.Factors (Limits.prod.lift
          ((Limits.prod.map M.d M.d ≫ M.algebra.meetMor) ≫ M.t)
          (Limits.prod.lift Limits.prod.fst Limits.prod.snd ≫ M.algebra.meetMor)) := by
        rw [M.algebra.le_meet_iff]
        have hd_t : ∀ (p : Limits.prod A A ⟶ A),
            M.algebra.rel.Factors (Limits.prod.lift ((p ≫ M.d) ≫ M.t) p) := fun p ↦ by
          simpa [assoc] using M.adj.counit_factors p
        have ht_mono :=
          (Subobject.isInternalMonotone_iff_factors M.algebra.rel M.algebra.rel M.t).mp
            M.t_monad.1
        have h1 : M.algebra.rel.Factors (Limits.prod.lift
            ((Limits.prod.map M.d M.d ≫ M.algebra.meetMor) ≫ M.t)
            ((Limits.prod.fst ≫ M.d) ≫ M.t)) := by
          refine ht_mono _ _ ?_
          rw [hcomp]
          exact M.algebra.meet_le_left _ _
        have h2 : M.algebra.rel.Factors (Limits.prod.lift
            ((Limits.prod.map M.d M.d ≫ M.algebra.meetMor) ≫ M.t)
            ((Limits.prod.snd ≫ M.d) ≫ M.t)) := by
          refine ht_mono _ _ ?_
          rw [hcomp]
          exact M.algebra.meet_le_right _ _
        exact ⟨M.algebra.le_trans_factors h1 (hd_t _), M.algebra.le_trans_factors h2 (hd_t _)⟩
      have hgc : M.algebra.rel.Factors (Limits.prod.lift
          ((Limits.prod.map M.d M.d ≫ M.algebra.meetMor) ≫ M.t) M.algebra.meetMor) := by
        simpa [← hmeet_id] using hgc'
      have hd_mono := (Subobject.isInternalMonotone_iff_factors M.algebra.rel M.algebra.rel M.d).mp
        M.d_comonad.1
      have hu := M.adj.unit_factors (Limits.prod.map M.d M.d ≫ M.algebra.meetMor)
      rw [← assoc (Limits.prod.map M.d M.d ≫ M.algebra.meetMor) M.t M.d] at hu
      exact M.algebra.le_trans_factors hu (hd_mono _ _ hgc)
  t_monad := M.t_monad
  t_strength := by
    have hcomm : Limits.prod.map M.d M.t ≫ M.algebra.meetMor =
        (Limits.prod.braiding A A).hom ≫ Limits.prod.map M.t M.d ≫ M.algebra.meetMor := by
      have h1 : Limits.prod.map M.d M.t ≫ M.algebra.meetMor =
          Limits.prod.lift (Limits.prod.fst ≫ M.d) (Limits.prod.snd ≫ M.t) ≫
            M.algebra.meetMor := by
        congr 1; apply Limits.prod.hom_ext <;> simp
      have h2 : (Limits.prod.braiding A A).hom ≫ Limits.prod.map M.t M.d ≫ M.algebra.meetMor =
          Limits.prod.lift (Limits.prod.snd ≫ M.t) (Limits.prod.fst ≫ M.d) ≫
            M.algebra.meetMor := by
        rw [← assoc]; congr 1; apply Limits.prod.hom_ext <;> simp
      rw [h1, h2, M.algebra.meet_comm]
    have hcomm2 : Limits.prod.map M.d (𝟙 A) ≫ M.algebra.meetMor ≫ M.t =
        (Limits.prod.braiding A A).hom ≫ Limits.prod.map (𝟙 A) M.d ≫ M.algebra.meetMor ≫ M.t := by
      have h1 : Limits.prod.map M.d (𝟙 A) ≫ M.algebra.meetMor =
          Limits.prod.lift (Limits.prod.fst ≫ M.d) Limits.prod.snd ≫ M.algebra.meetMor := by
        congr 1; apply Limits.prod.hom_ext <;> simp
      have h2 : (Limits.prod.braiding A A).hom ≫ Limits.prod.map (𝟙 A) M.d ≫ M.algebra.meetMor =
          Limits.prod.lift Limits.prod.snd (Limits.prod.fst ≫ M.d) ≫ M.algebra.meetMor := by
        rw [← assoc]; congr 1; apply Limits.prod.hom_ext <;> simp
      calc Limits.prod.map M.d (𝟙 A) ≫ M.algebra.meetMor ≫ M.t
          = (Limits.prod.map M.d (𝟙 A) ≫ M.algebra.meetMor) ≫ M.t := by rw [assoc]
        _ = (Limits.prod.lift (Limits.prod.fst ≫ M.d) Limits.prod.snd ≫
              M.algebra.meetMor) ≫ M.t := by
              rw [h1]
        _ = (Limits.prod.lift Limits.prod.snd (Limits.prod.fst ≫ M.d) ≫
              M.algebra.meetMor) ≫ M.t := by
              rw [M.algebra.meet_comm]
        _ = ((Limits.prod.braiding A A).hom ≫
              Limits.prod.map (𝟙 A) M.d ≫ M.algebra.meetMor) ≫ M.t := by
              rw [← h2]
        _ = (Limits.prod.braiding A A).hom ≫
              Limits.prod.map (𝟙 A) M.d ≫ M.algebra.meetMor ≫ M.t := by
              rw [assoc, assoc]
    rw [hcomm, hcomm2, ← M.t_meet_d]
    exact M.algebra.le_refl_factors _

/-- Unfolding `toIs4OrderAlgebra` field `algebra`. -/
@[simp]
theorem toIs4OrderAlgebra_algebra {A : C} (M : MaoCouple C A) :
    M.toIs4OrderAlgebra.algebra = M.algebra := rfl

/-- Unfolding `toIs4OrderAlgebra` field `d`. -/
@[simp]
theorem toIs4OrderAlgebra_d {A : C} (M : MaoCouple C A) :
    M.toIs4OrderAlgebra.d = M.d := rfl

/-- Unfolding `toIs4OrderAlgebra` field `t`. -/
@[simp]
theorem toIs4OrderAlgebra_t {A : C} (M : MaoCouple C A) :
    M.toIs4OrderAlgebra.t = M.t := rfl

/-- Every `MaoCouple` automatically satisfies the distributive law `d ≫ t ≤ t ≫ d` via the
counit and unit of `t ⊣ d`. -/
noncomputable def toIsDistributiveOrderIs4 {A : C} (M : MaoCouple C A) :
    IsDistributiveOrderIs4 C A where
  __ := M.toIs4OrderAlgebra
  distributive := by
    simp only [toIs4OrderAlgebra_algebra, toIs4OrderAlgebra_d, toIs4OrderAlgebra_t]
    exact M.algebra.le_trans_factors (by simpa using M.adj.counit_factors (𝟙 A))
      (by simpa using M.adj.unit_factors (𝟙 A))

/-- Every `MaoCouple` validates both halves of the `(IS5)` axiom `(B)`:
`φ ⊃ □◇φ` and `◇□φ ⊃ φ`. -/
theorem validates_B {A : C} (M : MaoCouple C A) {W : C} (v : ℕ → (W ⟶ A)) (φ : ModalFormula) :
    M.toIs4OrderAlgebra.evalFormula v (φ.imp φ.diamond.box) =
        terminal.from W ≫ M.algebra.topMor ∧
      M.toIs4OrderAlgebra.evalFormula v (φ.box.diamond.imp φ) =
        terminal.from W ≫ M.algebra.topMor := by
  have h1 : M.algebra.rel.Factors (Limits.prod.lift (M.toIs4OrderAlgebra.evalFormula v φ)
      ((M.toIs4OrderAlgebra.evalFormula v φ ≫ M.t) ≫ M.d)) := by
    simpa [assoc] using M.adj.unit_factors (M.toIs4OrderAlgebra.evalFormula v φ)
  have h2 : M.algebra.rel.Factors (Limits.prod.lift
      ((M.toIs4OrderAlgebra.evalFormula v φ ≫ M.d) ≫ M.t)
      (M.toIs4OrderAlgebra.evalFormula v φ)) := by
    simpa [assoc] using M.adj.counit_factors (M.toIs4OrderAlgebra.evalFormula v φ)
  constructor
  · refine M.algebra.antisymm (M.algebra.le_top _) ?_
    simp only [Is4OrderAlgebra.evalFormula_imp, Is4OrderAlgebra.evalFormula_box,
      Is4OrderAlgebra.evalFormula_diamond, toIs4OrderAlgebra_algebra,
      toIs4OrderAlgebra_d, toIs4OrderAlgebra_t]
    rw [M.algebra.le_himp_iff]
    exact M.algebra.le_trans_factors (M.algebra.meet_le_right _ _) h1
  · refine M.algebra.antisymm (M.algebra.le_top _) ?_
    simp only [Is4OrderAlgebra.evalFormula_imp, Is4OrderAlgebra.evalFormula_box,
      Is4OrderAlgebra.evalFormula_diamond, toIs4OrderAlgebra_algebra,
      toIs4OrderAlgebra_d, toIs4OrderAlgebra_t]
    rw [M.algebra.le_himp_iff]
    exact M.algebra.le_trans_factors (M.algebra.meet_le_right _ _) h2

end MaoCouple

end ModalAlgebras

end Papers.arxiv_2410_13078
