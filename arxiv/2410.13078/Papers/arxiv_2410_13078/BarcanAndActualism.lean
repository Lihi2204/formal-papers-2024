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

public import Papers.arxiv_2410_13078.ObviouslyUndivided
public import PaperLib.CategoryTheory.Logic.PresheafForcing

/-!
# First-Order Modal Formulas, Barcan Formulas, Existence Predicates, and Actualism

This module formalizes Section 4.3 of Michael J. Lambert's *A Topos-Theoretic Semantics of
Intuitionistic Modal Logic with an Application to the Logic of Branching Spacetime*
(`arXiv:2410.13078v1`):

- **Triviality of necessity on `Ω ≅ P(1)` and necessity Barcan formulas**: `alexandrovInt` on
  a terminal power object `P(⊤_ C)` with any reflexive relation is the identity, yielding
  `∀ x □φ(x) ⊃ □∀ x φ(x)` and `∃ x □φ(x) ⊃ □∃ x φ(x)`, together with the `Type 0` countermodel
  on `(ℕ, ≤)` for the *de dicto* to *de re* converse `□∃ x φ(x) ⊃ ∃ x □φ(x)` with `φ = Even`.
- **Triviality of possibility on `Ω ≅ P(1)` and possibility Barcan formulas**: `alexandrovCl` on
  `P(⊤_ C)` is the identity, yielding `◇∀ x φ(x) ⊃ ∀ x ◇φ(x)`, `◇∃ x φ(x) ⊃ ∃ x ◇φ(x)`, and its
  converse `∃ x ◇φ(x) ⊃ ◇∃ x φ(x)`.
- **Countermodel to the converse universal Barcan formula**: on `historiesPresheaf SimpleWorld`
  with `obviouslyUndividedRel SimpleWorld` and the subobject `H₁` ("`h₁` occurs"), explicit
  presheaf evaluations `(∀_H φ)_{eNeg1} = ⊥`, `(∀_H ◇φ)_{eNeg1} = ⊤`, `(∀_H φ)_{e2} = ⊥`, and
  `(∀_H ◇φ)_{e2} = { f : d ⟶ e2 | d = eNeg1 }` refute `∀ x ◇φ(x) ⊃ ◇∀ x φ(x)`.
- **Existence predicates and the actualist thesis**: Scott's total-term existence predicate
  `actualistExistsPred` (`P_X.singleton ≫ P_X.existsMor 𝒞`) collapses to `trueConst` in every
  elementary topos (and presheaf topos), whereas `∃ x □(a =_X x)` characterizes strong
  indistinguishability and fails at `eNeg1` in `SimpleWorld`. For the partial existence
  predicate `E` classifying `H₁`, both `(∀_H ◇E) ⇒ (∀_H E)` and `∀_H (◇E ⇒ E)` fail at `eNeg1`,
  refuting the actualist thesis.

## Main declarations

- `Papers.arxiv_2410_13078.alexandrovInt_terminal_eq_id`,
  `Papers.arxiv_2410_13078.barcan_forall_box`,
  `Papers.arxiv_2410_13078.barcan_exists_box`,
  `Papers.arxiv_2410_13078.example_dere_dedicto_converse_false`
- `Papers.arxiv_2410_13078.alexandrovCl_terminal_eq_id`,
  `Papers.arxiv_2410_13078.barcan_diamond_forall`,
  `Papers.arxiv_2410_13078.barcan_diamond_exists`,
  `Papers.arxiv_2410_13078.barcan_exists_diamond_converse`
- `Papers.arxiv_2410_13078.simpleH1Sub`,
  `Papers.arxiv_2410_13078.simpleWorld_forall_simpleH1_eNeg1`,
  `Papers.arxiv_2410_13078.simpleWorld_forall_diamond_simpleH1_eNeg1`,
  `Papers.arxiv_2410_13078.simpleWorld_forall_simpleH1_e2`,
  `Papers.arxiv_2410_13078.simpleWorld_forall_diamond_simpleH1_e2`,
  `Papers.arxiv_2410_13078.example_invalidate_barcan_converse`
- `Papers.arxiv_2410_13078.actualistExistsPred`,
  `Papers.arxiv_2410_13078.actualistExistsPred_presheaf_eq_trueConst`,
  `Papers.arxiv_2410_13078.simpleWorld_exists_box_eq_fails_eNeg1`,
  `Papers.arxiv_2410_13078.example_actualist_thesis_conseq_fails`,
  `Papers.arxiv_2410_13078.example_actualist_thesis_universal_fails`

## Source correspondence

- Compiled source `main.tex` (`arXiv:2410.13078v1`):
  - `\label{proposition:NecessityOnOmegaIsTrivial}` (Proposition 4.8, `main.tex` L2276–2317):
    `alexandrovInt_terminal_eq_id`.
  - `\label{corollary:barcanformula}` (Corollary 4.9, `main.tex` L2319–2338): `barcan_forall_box`,
    `barcan_exists_box`.
  - `\label{example:derededictoconversefalse}` (Example 4.11, `main.tex` L2359–2389):
    `setAlexandrovInt_even_eq_empty`, `example_dere_dedicto_converse_false`.
  - `\label{proposition:possibilitytrivialonOmega}` (Proposition 4.12, `main.tex` L2397–2472):
    `alexandrovCl_terminal_eq_id`.
  - `\label{corollary:barcanredux}` (Corollary 4.13 & Remark 4.14, `main.tex` L2474–2503):
    `barcan_diamond_forall`, `barcan_diamond_exists`, `barcan_exists_diamond_converse`.
  - `\label{example:invalidateBarcanconverse}` (Example 4.15, `main.tex` L2505–2585): `simpleH1Sub`,
    `simpleWorld_forall_simpleH1_eNeg1`, `simpleWorld_forall_diamond_simpleH1_eNeg1`,
    `simpleWorld_forall_simpleH1_e2`, `simpleWorld_forall_diamond_simpleH1_e2`,
    `example_invalidate_barcan_converse`.
  - Scott existence predicate (`main.tex` L2587–2644): `actualistExistsPred`,
    `actualistExistsPred_presheaf_eq_trueConst`, `presheaf_forces_actualistExistsPred_iff`,
    `presheaf_forces_exists_box_eq_iff`, `simpleWorld_exists_box_eq_fails_eNeg1`.
  - Actualist thesis (Example 4.16, `main.tex` L2646–2662): `forall_imp_le_imp_forall`,
    `example_actualist_thesis_conseq_fails`, `example_actualist_thesis_universal_fails`.

## Formalization Notes

- In Example 4.15 (`\label{example:invalidateBarcanconverse}`, `main.tex` L2526), the displayed
  diagram for `H₁` places `{h₁, h₂}` at `e0` and `eNeg1`, whereas the accompanying computation
  (`main.tex` L2537, L2566–2573) treats `H₁` as "`h₁` occurs" with `φ_{eNeg1}(h₂) = ∅`. This
  module formalizes the intended subobject `simpleH1Sub` (`h.1 = simpleH1`).
- In `main.tex` L2651–2657, `∀ x (◇E(x) ⊃ E(x))` entails `(∀ x ◇E(x)) ⊃ (∀ x E(x))` rather than
  equaling it, and Scott's total-term `E(t) := ∃ y (t = y)` equals `⊤` on presheaves; the
  refutation of the actualist thesis uses the partial existence predicate classifying
  `simpleH1Sub`.
-/

public section

universe v u

namespace Papers.arxiv_2410_13078

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits CategoryTheory.Subobject

/-! ### 1. Necessity on `P(1) ≅ Ω` and Necessity Barcan Formulas -/

section TerminalNecessityAndBarcan

section FiniteLimitTerminal

variable {C : Type u} [Category.{v} C] [HasFiniteLimits C]

/-- Every reflexive internal relation on a terminal object `⊤_ C` equals `⊤`. -/
theorem reflexiveRel_terminal_eq_top {r1 : Subobject (Limits.prod (⊤_ C) (⊤_ C))}
    (hr1 : r1.IsReflexiveRel) : r1 = ⊤ := by
  refine eq_top_iff.mpr (Subobject.le_of_factors ?_)
  let t : Subobject (Limits.prod (⊤_ C) (⊤_ C)) := ⊤
  let a : (t : C) ⟶ ⊤_ C := t.arrow ≫ Limits.prod.fst
  have har : t.arrow = Limits.prod.lift a a := by
    apply Limits.prod.hom_ext
    · simp [a]
    · exact Subsingleton.elim _ _
  rw [har]
  exact (Subobject.isReflexiveRel_iff_factors r1).mp hr1 a

/-- On any power object `P_term` of the terminal object `⊤_ C` equipped with a reflexive relation
`r1`, the Alexandrov interior operator `alexandrovInt` is the identity morphism `𝟙 P_term.obj`. -/
theorem alexandrovInt_terminal_eq_id (𝒞 : Subobject.Classifier C)
    (P_term : PowerObject (⊤_ C)) (P_Pterm : PowerObject P_term.obj)
    {r1 : Subobject (Limits.prod (⊤_ C) (⊤_ C))} (hr1 : r1.IsReflexiveRel) :
    alexandrovInt 𝒞 P_term P_Pterm r1 = 𝟙 P_term.obj := by
  apply P_term.leRelSubobject_antisymm 𝒞
  · exact alexandrovInt_le_id 𝒞 P_term P_Pterm hr1
  · rw [PowerObject.leRelSubobject_factors_iff,
      Classifier.powerObject_le_iff_forces_memPred 𝒞 P_term]
    intro V p a ha
    rw [forces_memPred_alexandrovInt_iff]
    intro U q b _
    rw [Subsingleton.elim b (q ≫ a)]
    have heq : Limits.prod.lift (q ≫ a) (q ≫ p) =
        q ≫ Limits.prod.lift a (p ≫ 𝟙 P_term.obj) := by
      apply Limits.prod.hom_ext <;> simp
    rw [heq]
    exact Classifier.Forces.comp 𝒞 ha q

/-- Specialization of `alexandrovInt_terminal_eq_id` to the maximal relation `⊤` on `⊤_ C`. -/
theorem alexandrovInt_terminal_top_eq_id (𝒞 : Subobject.Classifier C)
    (P_term : PowerObject (⊤_ C)) (P_Pterm : PowerObject P_term.obj) :
    alexandrovInt 𝒞 P_term P_Pterm (⊤ : Subobject (Limits.prod (⊤_ C) (⊤_ C))) =
      𝟙 P_term.obj :=
  alexandrovInt_terminal_eq_id 𝒞 P_term P_Pterm (Subobject.isReflexiveRel_diag _ |>.trans le_top)

/-- Conjugation of `alexandrovInt` on `P_term` along `P_term.toOmegaIso 𝒞` yields `𝟙 𝒞.Ω`. -/
theorem toOmegaIso_inv_comp_alexandrovInt_comp_hom (𝒞 : Subobject.Classifier C)
    (P_term : PowerObject (⊤_ C)) (P_Pterm : PowerObject P_term.obj)
    {r1 : Subobject (Limits.prod (⊤_ C) (⊤_ C))} (hr1 : r1.IsReflexiveRel) :
    (P_term.toOmegaIso 𝒞).inv ≫ alexandrovInt 𝒞 P_term P_Pterm r1 ≫
      (P_term.toOmegaIso 𝒞).hom = 𝟙 𝒞.Ω := by
  rw [alexandrovInt_terminal_eq_id 𝒞 P_term P_Pterm hr1, id_comp, Iso.inv_hom_id]

end FiniteLimitTerminal

section BarcanNecessity

variable {C : Type u} [Category.{v} C] [HasFiniteLimits C] [HasPowerObjects C]

omit [HasPowerObjects C] in
private lemma relEquiv_comp_alexandrovInt_le (𝒞 : Subobject.Classifier C) {X : C}
    (P_X : PowerObject X) (P_PX : PowerObject P_X.obj) {r : Subobject (Limits.prod X X)}
    (hr : r.IsReflexiveRel) (φ : X ⟶ 𝒞.Ω) :
    let φHat := P_X.predTranspose 𝒞 ((Limits.prod.fst : Limits.prod X (⊤_ C) ⟶ X) ≫ φ)
    P_X.relEquiv (⊤_ C) (φHat ≫ alexandrovInt 𝒞 P_X P_PX r) ≤ P_X.relEquiv (⊤_ C) φHat := by
  intro φHat
  rw [← P_X.leRelSubobject_factors_iff 𝒞]
  have heq : Limits.prod.lift (φHat ≫ alexandrovInt 𝒞 P_X P_PX r) φHat =
      φHat ≫ Limits.prod.lift (alexandrovInt 𝒞 P_X P_PX r) (𝟙 P_X.obj) := by
    apply Limits.prod.hom_ext <;> simp
  rw [heq]
  exact Subobject.factors_of_factors_right φHat (alexandrovInt_le_id 𝒞 P_X P_PX hr)

/-- Universal necessity Barcan inequality, direct order form: `∀ x □φ(x) ≤ ∀ x φ(x)` for any
reflexive internal relation `r`. -/
theorem barcan_forall_box_le (𝒞 : Subobject.Classifier C) {X : C} (P_X : PowerObject X)
    (P_PX : PowerObject P_X.obj) {r : Subobject (Limits.prod X X)} (hr : r.IsReflexiveRel)
    (φ : X ⟶ 𝒞.Ω) :
    let φHat := P_X.predTranspose 𝒞 ((Limits.prod.fst : Limits.prod X (⊤_ C) ⟶ X) ≫ φ)
    𝒞.predEquiv (⊤_ C) (φHat ≫ alexandrovInt 𝒞 P_X P_PX r ≫ P_X.forallMor 𝒞) ≤
      𝒞.predEquiv (⊤_ C) (φHat ≫ P_X.forallMor 𝒞) := by
  have _ : Regular C := regularOfHasPowerObjects
  intro φHat
  rw [← assoc φHat]
  exact P_X.predEquiv_forallMor_mono 𝒞 (relEquiv_comp_alexandrovInt_le 𝒞 P_X P_PX hr φ)

/-- Universal necessity Barcan formula: `∀ x □φ(x) ≤ □∀ x φ(x)` for reflexive internal relations
`r` and `r1`. -/
theorem barcan_forall_box (𝒞 : Subobject.Classifier C) {X : C} (P_X : PowerObject X)
    (P_PX : PowerObject P_X.obj) (P_term : PowerObject (⊤_ C))
    (P_Pterm : PowerObject P_term.obj) {r : Subobject (Limits.prod X X)} (hr : r.IsReflexiveRel)
    {r1 : Subobject (Limits.prod (⊤_ C) (⊤_ C))} (hr1 : r1.IsReflexiveRel) (φ : X ⟶ 𝒞.Ω) :
    let φHat := P_X.predTranspose 𝒞 ((Limits.prod.fst : Limits.prod X (⊤_ C) ⟶ X) ≫ φ)
    𝒞.predEquiv (⊤_ C) (φHat ≫ alexandrovInt 𝒞 P_X P_PX r ≫ P_X.forallMor 𝒞) ≤
      𝒞.predEquiv (⊤_ C) ((φHat ≫ P_X.forallMor 𝒞) ≫ (P_term.toOmegaIso 𝒞).inv ≫
        alexandrovInt 𝒞 P_term P_Pterm r1 ≫ (P_term.toOmegaIso 𝒞).hom) := by
  intro φHat
  rw [toOmegaIso_inv_comp_alexandrovInt_comp_hom 𝒞 P_term P_Pterm hr1, comp_id]
  exact barcan_forall_box_le 𝒞 P_X P_PX hr φ

/-- Universal necessity Barcan formula in internal implication form:
`∀ x □φ(x) ⊃ □∀ x φ(x)` equals `trueConst (⊤_ C)`. -/
theorem barcan_forall_box_imp (𝒞 : Subobject.Classifier C) {X : C} (P_X : PowerObject X)
    (P_PX : PowerObject P_X.obj) (P_term : PowerObject (⊤_ C))
    (P_Pterm : PowerObject P_term.obj) {r : Subobject (Limits.prod X X)} (hr : r.IsReflexiveRel)
    {r1 : Subobject (Limits.prod (⊤_ C) (⊤_ C))} (hr1 : r1.IsReflexiveRel) (φ : X ⟶ 𝒞.Ω) :
    let φHat := P_X.predTranspose 𝒞 ((Limits.prod.fst : Limits.prod X (⊤_ C) ⟶ X) ≫ φ)
    Limits.prod.lift (φHat ≫ alexandrovInt 𝒞 P_X P_PX r ≫ P_X.forallMor 𝒞)
      ((φHat ≫ P_X.forallMor 𝒞) ≫ (P_term.toOmegaIso 𝒞).inv ≫
        alexandrovInt 𝒞 P_term P_Pterm r1 ≫ (P_term.toOmegaIso 𝒞).hom) ≫
      𝒞.impHom = 𝒞.trueConst (⊤_ C) :=
  (𝒞.predEquiv_le_iff_impHom _ _).mp
    (barcan_forall_box 𝒞 P_X P_PX P_term P_Pterm hr hr1 φ)

/-- Existential necessity Barcan inequality, direct order form: `∃ x □φ(x) ≤ ∃ x φ(x)` for any
reflexive internal relation `r`. -/
theorem barcan_exists_box_le [HasImages C] (𝒞 : Subobject.Classifier C) {X : C}
    (P_X : PowerObject X) (P_PX : PowerObject P_X.obj) {r : Subobject (Limits.prod X X)}
    (hr : r.IsReflexiveRel) (φ : X ⟶ 𝒞.Ω) :
    let φHat := P_X.predTranspose 𝒞 ((Limits.prod.fst : Limits.prod X (⊤_ C) ⟶ X) ≫ φ)
    𝒞.predEquiv (⊤_ C) (φHat ≫ alexandrovInt 𝒞 P_X P_PX r ≫ P_X.existsMor 𝒞) ≤
      𝒞.predEquiv (⊤_ C) (φHat ≫ P_X.existsMor 𝒞) := by
  have _ : Regular C := regularOfHasPowerObjects
  intro φHat
  rw [← assoc φHat]
  exact P_X.predEquiv_existsMor_mono 𝒞 (relEquiv_comp_alexandrovInt_le 𝒞 P_X P_PX hr φ)

/-- Existential necessity Barcan formula: `∃ x □φ(x) ≤ □∃ x φ(x)` for reflexive internal
relations `r` and `r1`. -/
theorem barcan_exists_box [HasImages C] (𝒞 : Subobject.Classifier C) {X : C}
    (P_X : PowerObject X) (P_PX : PowerObject P_X.obj) (P_term : PowerObject (⊤_ C))
    (P_Pterm : PowerObject P_term.obj) {r : Subobject (Limits.prod X X)} (hr : r.IsReflexiveRel)
    {r1 : Subobject (Limits.prod (⊤_ C) (⊤_ C))} (hr1 : r1.IsReflexiveRel) (φ : X ⟶ 𝒞.Ω) :
    let φHat := P_X.predTranspose 𝒞 ((Limits.prod.fst : Limits.prod X (⊤_ C) ⟶ X) ≫ φ)
    𝒞.predEquiv (⊤_ C) (φHat ≫ alexandrovInt 𝒞 P_X P_PX r ≫ P_X.existsMor 𝒞) ≤
      𝒞.predEquiv (⊤_ C) ((φHat ≫ P_X.existsMor 𝒞) ≫ (P_term.toOmegaIso 𝒞).inv ≫
        alexandrovInt 𝒞 P_term P_Pterm r1 ≫ (P_term.toOmegaIso 𝒞).hom) := by
  intro φHat
  rw [toOmegaIso_inv_comp_alexandrovInt_comp_hom 𝒞 P_term P_Pterm hr1, comp_id]
  exact barcan_exists_box_le 𝒞 P_X P_PX hr φ

/-- Existential necessity Barcan formula in internal implication form:
`∃ x □φ(x) ⊃ □∃ x φ(x)` equals `trueConst (⊤_ C)`. -/
theorem barcan_exists_box_imp [HasImages C] (𝒞 : Subobject.Classifier C) {X : C}
    (P_X : PowerObject X) (P_PX : PowerObject P_X.obj) (P_term : PowerObject (⊤_ C))
    (P_Pterm : PowerObject P_term.obj) {r : Subobject (Limits.prod X X)} (hr : r.IsReflexiveRel)
    {r1 : Subobject (Limits.prod (⊤_ C) (⊤_ C))} (hr1 : r1.IsReflexiveRel) (φ : X ⟶ 𝒞.Ω) :
    let φHat := P_X.predTranspose 𝒞 ((Limits.prod.fst : Limits.prod X (⊤_ C) ⟶ X) ≫ φ)
    Limits.prod.lift (φHat ≫ alexandrovInt 𝒞 P_X P_PX r ≫ P_X.existsMor 𝒞)
      ((φHat ≫ P_X.existsMor 𝒞) ≫ (P_term.toOmegaIso 𝒞).inv ≫
        alexandrovInt 𝒞 P_term P_Pterm r1 ≫ (P_term.toOmegaIso 𝒞).hom) ≫
      𝒞.impHom = 𝒞.trueConst (⊤_ C) :=
  (𝒞.predEquiv_le_iff_impHom _ _).mp
    (barcan_exists_box 𝒞 P_X P_PX P_term P_Pterm hr hr1 φ)

end BarcanNecessity

section ExampleDeReDeDicto

/-- The Alexandrov interior of `{ n : ℕ | Even n }` under the usual order `(· ≤ ·)` is empty. -/
theorem setAlexandrovInt_even_eq_empty :
    setAlexandrovInt (· ≤ · : ℕ → ℕ → Prop) { n : ℕ | Even n } = ∅ := by
  ext n
  simp only [mem_setAlexandrovInt_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
    not_forall]
  exact ⟨2 * n + 1, by omega, Nat.not_even_two_mul_add_one n⟩

private noncomputable def natLeHom :
    { p : (Limits.prod ℕ ℕ : Type 0) //
      (Limits.prod.fst : Limits.prod ℕ ℕ ⟶ ℕ) p ≤
        (Limits.prod.snd : Limits.prod ℕ ℕ ⟶ ℕ) p } ⟶ (Limits.prod ℕ ℕ : Type 0) :=
  TypeCat.ofHom Subtype.val

private instance instMonoNatLeHom : Mono natLeHom :=
  (mono_iff_injective natLeHom).mpr Subtype.val_injective

/-- The usual order relation `≤` on `ℕ` as an internal relation in `Type 0`. -/
noncomputable def natLeRel : Subobject (Limits.prod ℕ ℕ) :=
  Subobject.mk natLeHom

private lemma natLeRel_factors_iff {V : Type 0} (f g : V ⟶ ℕ) :
    natLeRel.Factors (Limits.prod.lift f g) ↔ ∀ v : V, f v ≤ g v := by
  rw [natLeRel, Subobject.mk_factors_iff]
  constructor
  · rintro ⟨k, hk⟩ v
    have h1 : f v = (Limits.prod.fst : Limits.prod ℕ ℕ ⟶ ℕ) ((k ≫ natLeHom) v) := by
      simpa using (ConcreteCategory.congr_hom (hk =≫ Limits.prod.fst) v).symm
    have h2 : g v = (Limits.prod.snd : Limits.prod ℕ ℕ ⟶ ℕ) ((k ≫ natLeHom) v) := by
      simpa using (ConcreteCategory.congr_hom (hk =≫ Limits.prod.snd) v).symm
    rw [h1, h2]
    exact (k v).2
  · intro h
    refine ⟨↾fun v ↦ ⟨Limits.prod.lift f g v, ?_⟩, rfl⟩
    have hf : (Limits.prod.fst : Limits.prod ℕ ℕ ⟶ ℕ) (Limits.prod.lift f g v) = f v :=
      ConcreteCategory.congr_hom (Limits.prod.lift_fst f g) v
    have hg : (Limits.prod.snd : Limits.prod ℕ ℕ ⟶ ℕ) (Limits.prod.lift f g v) = g v :=
      ConcreteCategory.congr_hom (Limits.prod.lift_snd f g) v
    rw [hf, hg]
    exact h v

/-- `natLeRel` is an internal preorder on `ℕ` in `Type 0`. -/
theorem natLeRel_isPreorderRel : natLeRel.IsPreorderRel := by
  refine ⟨?_, ?_⟩
  · rw [Subobject.isReflexiveRel_iff_factors]
    intro V a; exact (natLeRel_factors_iff a a).mpr fun _ ↦ le_rfl
  · rw [Subobject.isTransitiveRel_iff_factors]
    intro V a b c hab hbc
    rw [natLeRel_factors_iff] at hab hbc ⊢
    exact fun v ↦ (hab v).trans (hbc v)

/-- The internal predicate `Even : ℕ ⟶ Types.classifier.{0}.Ω` in `Type 0`. -/
noncomputable def natEvenPred : ℕ ⟶ Types.classifier.{0}.Ω :=
  ↾fun n : ℕ ↦ ULift.up (Even n)

/-- In `Type 0` on `(ℕ, ≤)`, `∃ x Even(x)` is true (`⊤`) whereas `∃ x □Even(x)` fails (`≠ ⊤`),
refuting the *de dicto* to *de re* converse `□∃ x φ(x) ⊃ ∃ x □φ(x)`. -/
theorem example_dere_dedicto_converse_false :
    let 𝒞 := Types.classifier.{0}
    let P_N := 𝒞.powerObject ℕ
    let P_PN := 𝒞.powerObject P_N.obj
    let φHat : PUnit.{1} ⟶ P_N.obj :=
      P_N.predTranspose 𝒞 ((Limits.prod.fst : Limits.prod ℕ PUnit.{1} ⟶ ℕ) ≫ natEvenPred)
    ¬ (𝒞.predEquiv PUnit.{1} (φHat ≫ P_N.existsMor 𝒞) ≤
        𝒞.predEquiv PUnit.{1}
          (φHat ≫ alexandrovInt 𝒞 P_N P_PN natLeRel ≫ P_N.existsMor 𝒞)) := by
  intro 𝒞 P_N P_PN φHat hle
  have _ : Regular (Type 0) := regularOfHasPowerObjects
  have h1 : 𝒞.Forces φHat (P_N.existsMor 𝒞) := by
    rw [Classifier.forces_existsMor_iff]
    refine ⟨PUnit.{1}, 𝟙 PUnit.{1}, inferInstance, ↾fun _ ↦ (0 : ℕ), ?_⟩
    have hmap : Limits.prod.lift (↾fun _ : PUnit.{1} ↦ (0 : ℕ)) (𝟙 PUnit.{1} ≫ φHat) =
        Limits.prod.lift (↾fun _ : PUnit.{1} ↦ (0 : ℕ)) (𝟙 PUnit.{1}) ≫
          Limits.prod.map (𝟙 ℕ) φHat := by
      apply Limits.prod.hom_ext <;> simp
    rw [Classifier.forces_def, hmap, assoc, P_N.prod_map_id_predTranspose_comp_memPred,
      ← assoc, Limits.prod.lift_fst]
    ext ⟨⟩
    exact ULift.ext (propext (iff_true_intro Even.zero))
  have htop1 : 𝒞.predEquiv PUnit.{1} (φHat ≫ P_N.existsMor 𝒞) = ⊤ := by
    rw [← 𝒞.predEquiv_trueConst PUnit.{1}]
    exact congrArg (𝒞.predEquiv PUnit.{1}) ((Classifier.forces_def _ _ _).mp h1)
  rw [htop1, top_le_iff, ← 𝒞.predEquiv_trueConst PUnit.{1},
    (𝒞.predEquiv PUnit.{1}).apply_eq_iff_eq] at hle
  have h2 : 𝒞.Forces (φHat ≫ alexandrovInt 𝒞 P_N P_PN natLeRel) (P_N.existsMor 𝒞) := hle
  rw [Classifier.forces_existsMor_iff] at h2
  obtain ⟨V, p, hp, x, hx⟩ := h2
  rw [CategoryTheory.epi_iff_surjective] at hp
  obtain ⟨v, _⟩ := hp PUnit.unit
  let n : ℕ := x v
  let m : ℕ := 2 * n + 1
  have hx' : 𝒞.Forces (Limits.prod.lift x ((p ≫ φHat) ≫ alexandrovInt 𝒞 P_N P_PN natLeRel))
      (P_N.memPred 𝒞) := by
    simpa only [assoc] using hx
  rw [forces_memPred_alexandrovInt_iff] at hx'
  have hfac : natLeRel.Factors
      (Limits.prod.lift ((↾fun _ : PUnit.{1} ↦ v) ≫ x) (↾fun _ : PUnit.{1} ↦ m)) := by
    rw [natLeRel_factors_iff]
    intro _; exact Nat.le_succ_of_le (Nat.le_mul_of_pos_left n (by decide))
  have hm := hx' (↾fun _ : PUnit.{1} ↦ v) (↾fun _ : PUnit.{1} ↦ m) hfac
  have hmap : Limits.prod.lift (↾fun _ : PUnit.{1} ↦ m) ((↾fun _ : PUnit.{1} ↦ v) ≫ p ≫ φHat) =
      Limits.prod.lift (↾fun _ : PUnit.{1} ↦ m) ((↾fun _ : PUnit.{1} ↦ v) ≫ p) ≫
        Limits.prod.map (𝟙 ℕ) φHat := by
    apply Limits.prod.hom_ext <;> simp
  rw [Classifier.forces_def, hmap, assoc, P_N.prod_map_id_predTranspose_comp_memPred,
    ← assoc, Limits.prod.lift_fst] at hm
  have heven : Even m := by
    have hcon : Even m = True := congrArg ULift.down (ConcreteCategory.congr_hom hm PUnit.unit)
    exact hcon.symm ▸ trivial
  exact Nat.not_even_two_mul_add_one n heven

end ExampleDeReDeDicto

end TerminalNecessityAndBarcan

/-! ### 2. Possibility on `P(1) ≅ Ω` and Possibility Barcan Formulas -/

section TerminalPossibilityAndBarcan

variable {C : Type u} [Category.{v} C] [HasFiniteLimits C] [HasPowerObjects C]

/-- On any power object `P_term` of the terminal object `⊤_ C` equipped with a reflexive relation
`r1`, the Alexandrov closure operator `alexandrovCl` is the identity morphism `𝟙 P_term.obj`. -/
theorem alexandrovCl_terminal_eq_id (𝒞 : Subobject.Classifier C)
    (P_term : PowerObject (⊤_ C)) (P_Pterm : PowerObject P_term.obj) (P_Ω : PowerObject 𝒞.Ω)
    {r1 : Subobject (Limits.prod (⊤_ C) (⊤_ C))} (hr1 : r1.IsReflexiveRel) :
    alexandrovCl 𝒞 P_term P_Pterm P_Ω r1 = 𝟙 P_term.obj := by
  apply P_term.leRelSubobject_antisymm 𝒞
  · rw [PowerObject.leRelSubobject_factors_iff,
      Classifier.powerObject_le_iff_forces_memPred 𝒞 P_term]
    intro V p a ha
    rw [forces_memPred_alexandrovCl_iff] at ha
    obtain ⟨U, q, hq, b, _, hb⟩ := ha
    rw [Subsingleton.elim b (q ≫ a)] at hb
    have heq : Limits.prod.lift (q ≫ a) (q ≫ p) =
        q ≫ Limits.prod.lift a (p ≫ 𝟙 P_term.obj) := by
      apply Limits.prod.hom_ext <;> simp
    rw [heq] at hb
    exact Classifier.forces_of_epi 𝒞 hb
  · exact id_le_alexandrovCl 𝒞 P_term P_Pterm P_Ω hr1

/-- Specialization of `alexandrovCl_terminal_eq_id` to the maximal relation `⊤` on `⊤_ C`. -/
theorem alexandrovCl_terminal_top_eq_id (𝒞 : Subobject.Classifier C)
    (P_term : PowerObject (⊤_ C)) (P_Pterm : PowerObject P_term.obj) (P_Ω : PowerObject 𝒞.Ω) :
    alexandrovCl 𝒞 P_term P_Pterm P_Ω (⊤ : Subobject (Limits.prod (⊤_ C) (⊤_ C))) =
      𝟙 P_term.obj :=
  alexandrovCl_terminal_eq_id 𝒞 P_term P_Pterm P_Ω
    (Subobject.isReflexiveRel_diag _ |>.trans le_top)

/-- Conjugation of `alexandrovCl` on `P_term` along `P_term.toOmegaIso 𝒞` yields `𝟙 𝒞.Ω`. -/
theorem toOmegaIso_inv_comp_alexandrovCl_comp_hom (𝒞 : Subobject.Classifier C)
    (P_term : PowerObject (⊤_ C)) (P_Pterm : PowerObject P_term.obj) (P_Ω : PowerObject 𝒞.Ω)
    {r1 : Subobject (Limits.prod (⊤_ C) (⊤_ C))} (hr1 : r1.IsReflexiveRel) :
    (P_term.toOmegaIso 𝒞).inv ≫ alexandrovCl 𝒞 P_term P_Pterm P_Ω r1 ≫
      (P_term.toOmegaIso 𝒞).hom = 𝟙 𝒞.Ω := by
  rw [alexandrovCl_terminal_eq_id 𝒞 P_term P_Pterm P_Ω hr1, id_comp, Iso.inv_hom_id]

private lemma relEquiv_le_comp_alexandrovCl (𝒞 : Subobject.Classifier C) {X : C}
    (P_X : PowerObject X) (P_PX : PowerObject P_X.obj) (P_Ω : PowerObject 𝒞.Ω)
    {r : Subobject (Limits.prod X X)} (hr : r.IsReflexiveRel) (φ : X ⟶ 𝒞.Ω) :
    let φHat := P_X.predTranspose 𝒞 ((Limits.prod.fst : Limits.prod X (⊤_ C) ⟶ X) ≫ φ)
    P_X.relEquiv (⊤_ C) φHat ≤ P_X.relEquiv (⊤_ C) (φHat ≫ alexandrovCl 𝒞 P_X P_PX P_Ω r) := by
  intro φHat
  rw [← P_X.leRelSubobject_factors_iff 𝒞]
  have heq : Limits.prod.lift φHat (φHat ≫ alexandrovCl 𝒞 P_X P_PX P_Ω r) =
      φHat ≫ Limits.prod.lift (𝟙 P_X.obj) (alexandrovCl 𝒞 P_X P_PX P_Ω r) := by
    apply Limits.prod.hom_ext <;> simp
  rw [heq]
  exact Subobject.factors_of_factors_right φHat (id_le_alexandrovCl 𝒞 P_X P_PX P_Ω hr)

/-- Universal possibility Barcan inequality, direct order form: `∀ x φ(x) ≤ ∀ x ◇φ(x)` for any
reflexive internal relation `r`. -/
theorem barcan_diamond_forall_le (𝒞 : Subobject.Classifier C) {X : C} (P_X : PowerObject X)
    (P_PX : PowerObject P_X.obj) (P_Ω : PowerObject 𝒞.Ω) {r : Subobject (Limits.prod X X)}
    (hr : r.IsReflexiveRel) (φ : X ⟶ 𝒞.Ω) :
    let φHat := P_X.predTranspose 𝒞 ((Limits.prod.fst : Limits.prod X (⊤_ C) ⟶ X) ≫ φ)
    𝒞.predEquiv (⊤_ C) (φHat ≫ P_X.forallMor 𝒞) ≤
      𝒞.predEquiv (⊤_ C) (φHat ≫ alexandrovCl 𝒞 P_X P_PX P_Ω r ≫ P_X.forallMor 𝒞) := by
  have _ : Regular C := regularOfHasPowerObjects
  intro φHat
  rw [← assoc φHat]
  exact P_X.predEquiv_forallMor_mono 𝒞 (relEquiv_le_comp_alexandrovCl 𝒞 P_X P_PX P_Ω hr φ)

/-- Universal possibility Barcan formula: `◇∀ x φ(x) ≤ ∀ x ◇φ(x)` for reflexive internal
relations `r` and `r1`. -/
theorem barcan_diamond_forall (𝒞 : Subobject.Classifier C) {X : C} (P_X : PowerObject X)
    (P_PX : PowerObject P_X.obj) (P_Ω : PowerObject 𝒞.Ω) (P_term : PowerObject (⊤_ C))
    (P_Pterm : PowerObject P_term.obj) {r : Subobject (Limits.prod X X)} (hr : r.IsReflexiveRel)
    {r1 : Subobject (Limits.prod (⊤_ C) (⊤_ C))} (hr1 : r1.IsReflexiveRel) (φ : X ⟶ 𝒞.Ω) :
    let φHat := P_X.predTranspose 𝒞 ((Limits.prod.fst : Limits.prod X (⊤_ C) ⟶ X) ≫ φ)
    𝒞.predEquiv (⊤_ C) ((φHat ≫ P_X.forallMor 𝒞) ≫ (P_term.toOmegaIso 𝒞).inv ≫
        alexandrovCl 𝒞 P_term P_Pterm P_Ω r1 ≫ (P_term.toOmegaIso 𝒞).hom) ≤
      𝒞.predEquiv (⊤_ C) (φHat ≫ alexandrovCl 𝒞 P_X P_PX P_Ω r ≫ P_X.forallMor 𝒞) := by
  intro φHat
  rw [toOmegaIso_inv_comp_alexandrovCl_comp_hom 𝒞 P_term P_Pterm P_Ω hr1, comp_id]
  exact barcan_diamond_forall_le 𝒞 P_X P_PX P_Ω hr φ

/-- Universal possibility Barcan formula in internal implication form:
`◇∀ x φ(x) ⊃ ∀ x ◇φ(x)` equals `trueConst (⊤_ C)`. -/
theorem barcan_diamond_forall_imp (𝒞 : Subobject.Classifier C) {X : C} (P_X : PowerObject X)
    (P_PX : PowerObject P_X.obj) (P_Ω : PowerObject 𝒞.Ω) (P_term : PowerObject (⊤_ C))
    (P_Pterm : PowerObject P_term.obj) {r : Subobject (Limits.prod X X)} (hr : r.IsReflexiveRel)
    {r1 : Subobject (Limits.prod (⊤_ C) (⊤_ C))} (hr1 : r1.IsReflexiveRel) (φ : X ⟶ 𝒞.Ω) :
    let φHat := P_X.predTranspose 𝒞 ((Limits.prod.fst : Limits.prod X (⊤_ C) ⟶ X) ≫ φ)
    Limits.prod.lift ((φHat ≫ P_X.forallMor 𝒞) ≫ (P_term.toOmegaIso 𝒞).inv ≫
        alexandrovCl 𝒞 P_term P_Pterm P_Ω r1 ≫ (P_term.toOmegaIso 𝒞).hom)
      (φHat ≫ alexandrovCl 𝒞 P_X P_PX P_Ω r ≫ P_X.forallMor 𝒞) ≫ 𝒞.impHom =
      𝒞.trueConst (⊤_ C) :=
  (𝒞.predEquiv_le_iff_impHom _ _).mp
    (barcan_diamond_forall 𝒞 P_X P_PX P_Ω P_term P_Pterm hr hr1 φ)

/-- Existential possibility Barcan inequality, direct order form: `∃ x φ(x) ≤ ∃ x ◇φ(x)` for any
reflexive internal relation `r`. -/
theorem barcan_diamond_exists_le [HasImages C] (𝒞 : Subobject.Classifier C) {X : C}
    (P_X : PowerObject X) (P_PX : PowerObject P_X.obj) (P_Ω : PowerObject 𝒞.Ω)
    {r : Subobject (Limits.prod X X)} (hr : r.IsReflexiveRel) (φ : X ⟶ 𝒞.Ω) :
    let φHat := P_X.predTranspose 𝒞 ((Limits.prod.fst : Limits.prod X (⊤_ C) ⟶ X) ≫ φ)
    𝒞.predEquiv (⊤_ C) (φHat ≫ P_X.existsMor 𝒞) ≤
      𝒞.predEquiv (⊤_ C) (φHat ≫ alexandrovCl 𝒞 P_X P_PX P_Ω r ≫ P_X.existsMor 𝒞) := by
  have _ : Regular C := regularOfHasPowerObjects
  intro φHat
  rw [← assoc φHat]
  exact P_X.predEquiv_existsMor_mono 𝒞 (relEquiv_le_comp_alexandrovCl 𝒞 P_X P_PX P_Ω hr φ)

/-- Existential possibility Barcan formula: `◇∃ x φ(x) ≤ ∃ x ◇φ(x)` for reflexive internal
relations `r` and `r1`. -/
theorem barcan_diamond_exists [HasImages C] (𝒞 : Subobject.Classifier C) {X : C}
    (P_X : PowerObject X) (P_PX : PowerObject P_X.obj) (P_Ω : PowerObject 𝒞.Ω)
    (P_term : PowerObject (⊤_ C)) (P_Pterm : PowerObject P_term.obj)
    {r : Subobject (Limits.prod X X)} (hr : r.IsReflexiveRel)
    {r1 : Subobject (Limits.prod (⊤_ C) (⊤_ C))} (hr1 : r1.IsReflexiveRel) (φ : X ⟶ 𝒞.Ω) :
    let φHat := P_X.predTranspose 𝒞 ((Limits.prod.fst : Limits.prod X (⊤_ C) ⟶ X) ≫ φ)
    𝒞.predEquiv (⊤_ C) ((φHat ≫ P_X.existsMor 𝒞) ≫ (P_term.toOmegaIso 𝒞).inv ≫
        alexandrovCl 𝒞 P_term P_Pterm P_Ω r1 ≫ (P_term.toOmegaIso 𝒞).hom) ≤
      𝒞.predEquiv (⊤_ C) (φHat ≫ alexandrovCl 𝒞 P_X P_PX P_Ω r ≫ P_X.existsMor 𝒞) := by
  intro φHat
  rw [toOmegaIso_inv_comp_alexandrovCl_comp_hom 𝒞 P_term P_Pterm P_Ω hr1, comp_id]
  exact barcan_diamond_exists_le 𝒞 P_X P_PX P_Ω hr φ

/-- Existential possibility Barcan formula in internal implication form:
`◇∃ x φ(x) ⊃ ∃ x ◇φ(x)` equals `trueConst (⊤_ C)`. -/
theorem barcan_diamond_exists_imp [HasImages C] (𝒞 : Subobject.Classifier C) {X : C}
    (P_X : PowerObject X) (P_PX : PowerObject P_X.obj) (P_Ω : PowerObject 𝒞.Ω)
    (P_term : PowerObject (⊤_ C)) (P_Pterm : PowerObject P_term.obj)
    {r : Subobject (Limits.prod X X)} (hr : r.IsReflexiveRel)
    {r1 : Subobject (Limits.prod (⊤_ C) (⊤_ C))} (hr1 : r1.IsReflexiveRel) (φ : X ⟶ 𝒞.Ω) :
    let φHat := P_X.predTranspose 𝒞 ((Limits.prod.fst : Limits.prod X (⊤_ C) ⟶ X) ≫ φ)
    Limits.prod.lift ((φHat ≫ P_X.existsMor 𝒞) ≫ (P_term.toOmegaIso 𝒞).inv ≫
        alexandrovCl 𝒞 P_term P_Pterm P_Ω r1 ≫ (P_term.toOmegaIso 𝒞).hom)
      (φHat ≫ alexandrovCl 𝒞 P_X P_PX P_Ω r ≫ P_X.existsMor 𝒞) ≫ 𝒞.impHom =
      𝒞.trueConst (⊤_ C) :=
  (𝒞.predEquiv_le_iff_impHom _ _).mp
    (barcan_diamond_exists 𝒞 P_X P_PX P_Ω P_term P_Pterm hr hr1 φ)

/-- The converse existential possibility inequality `∃ x ◇φ(x) ≤ ∃ x φ(x)` holds unconditionally
for any internal relation `r`. -/
theorem barcan_exists_diamond_converse_le [HasImages C] (𝒞 : Subobject.Classifier C) {X : C}
    (P_X : PowerObject X) (P_PX : PowerObject P_X.obj) (P_Ω : PowerObject 𝒞.Ω)
    (r : Subobject (Limits.prod X X)) (φ : X ⟶ 𝒞.Ω) :
    let φHat := P_X.predTranspose 𝒞 ((Limits.prod.fst : Limits.prod X (⊤_ C) ⟶ X) ≫ φ)
    𝒞.predEquiv (⊤_ C) (φHat ≫ alexandrovCl 𝒞 P_X P_PX P_Ω r ≫ P_X.existsMor 𝒞) ≤
      𝒞.predEquiv (⊤_ C) (φHat ≫ P_X.existsMor 𝒞) := by
  have _ : Regular C := regularOfHasPowerObjects
  intro φHat
  refine Subobject.le_of_factors ?_
  let S := 𝒞.predEquiv (⊤_ C) (φHat ≫ alexandrovCl 𝒞 P_X P_PX P_Ω r ≫ P_X.existsMor 𝒞)
  have hS : 𝒞.Forces S.arrow (φHat ≫ alexandrovCl 𝒞 P_X P_PX P_Ω r ≫ P_X.existsMor 𝒞) :=
    (Classifier.forces_iff_factors 𝒞 _ _).mpr (Subobject.factors_self S)
  rw [Classifier.forces_def, ← assoc S.arrow φHat, ← assoc (S.arrow ≫ φHat),
    ← Classifier.forces_def, Classifier.forces_existsMor_iff] at hS
  obtain ⟨V, p, hp, a, ha⟩ := hS
  rw [← assoc p (S.arrow ≫ φHat), forces_memPred_alexandrovCl_iff] at ha
  obtain ⟨U, q, hq, b, _, hb⟩ := ha
  have hex : 𝒞.Forces (S.arrow ≫ φHat) (P_X.existsMor 𝒞) := by
    rw [Classifier.forces_existsMor_iff]
    exact ⟨U, q ≫ p, epi_comp q p, b, by simpa only [assoc] using hb⟩
  rw [Classifier.forces_def, assoc, ← Classifier.forces_def, Classifier.forces_iff_factors] at hex
  exact hex

/-- Converse existential possibility Barcan formula: `∃ x ◇φ(x) ≤ ◇∃ x φ(x)`. -/
theorem barcan_exists_diamond_converse [HasImages C] (𝒞 : Subobject.Classifier C) {X : C}
    (P_X : PowerObject X) (P_PX : PowerObject P_X.obj) (P_Ω : PowerObject 𝒞.Ω)
    (P_term : PowerObject (⊤_ C)) (P_Pterm : PowerObject P_term.obj)
    (r : Subobject (Limits.prod X X))
    {r1 : Subobject (Limits.prod (⊤_ C) (⊤_ C))} (hr1 : r1.IsReflexiveRel) (φ : X ⟶ 𝒞.Ω) :
    let φHat := P_X.predTranspose 𝒞 ((Limits.prod.fst : Limits.prod X (⊤_ C) ⟶ X) ≫ φ)
    𝒞.predEquiv (⊤_ C) (φHat ≫ alexandrovCl 𝒞 P_X P_PX P_Ω r ≫ P_X.existsMor 𝒞) ≤
      𝒞.predEquiv (⊤_ C) ((φHat ≫ P_X.existsMor 𝒞) ≫ (P_term.toOmegaIso 𝒞).inv ≫
        alexandrovCl 𝒞 P_term P_Pterm P_Ω r1 ≫ (P_term.toOmegaIso 𝒞).hom) := by
  intro φHat
  rw [toOmegaIso_inv_comp_alexandrovCl_comp_hom 𝒞 P_term P_Pterm P_Ω hr1, comp_id]
  exact barcan_exists_diamond_converse_le 𝒞 P_X P_PX P_Ω r φ

/-- Converse existential possibility Barcan formula in internal implication form:
`∃ x ◇φ(x) ⊃ ◇∃ x φ(x)` equals `trueConst (⊤_ C)`. -/
theorem barcan_exists_diamond_converse_imp [HasImages C] (𝒞 : Subobject.Classifier C) {X : C}
    (P_X : PowerObject X) (P_PX : PowerObject P_X.obj) (P_Ω : PowerObject 𝒞.Ω)
    (P_term : PowerObject (⊤_ C)) (P_Pterm : PowerObject P_term.obj)
    (r : Subobject (Limits.prod X X))
    {r1 : Subobject (Limits.prod (⊤_ C) (⊤_ C))} (hr1 : r1.IsReflexiveRel) (φ : X ⟶ 𝒞.Ω) :
    let φHat := P_X.predTranspose 𝒞 ((Limits.prod.fst : Limits.prod X (⊤_ C) ⟶ X) ≫ φ)
    Limits.prod.lift (φHat ≫ alexandrovCl 𝒞 P_X P_PX P_Ω r ≫ P_X.existsMor 𝒞)
      ((φHat ≫ P_X.existsMor 𝒞) ≫ (P_term.toOmegaIso 𝒞).inv ≫
        alexandrovCl 𝒞 P_term P_Pterm P_Ω r1 ≫ (P_term.toOmegaIso 𝒞).hom) ≫ 𝒞.impHom =
      𝒞.trueConst (⊤_ C) :=
  (𝒞.predEquiv_le_iff_impHom _ _).mp
    (barcan_exists_diamond_converse 𝒞 P_X P_PX P_Ω P_term P_Pterm r hr1 φ)

/-- For any reflexive internal relation `r`, `∃ x ◇φ(x) = ∃ x φ(x)`. -/
theorem existsMor_alexandrovCl_eq [HasImages C] (𝒞 : Subobject.Classifier C) {X : C}
    (P_X : PowerObject X) (P_PX : PowerObject P_X.obj) (P_Ω : PowerObject 𝒞.Ω)
    {r : Subobject (Limits.prod X X)} (hr : r.IsReflexiveRel) (φ : X ⟶ 𝒞.Ω) :
    let φHat := P_X.predTranspose 𝒞 ((Limits.prod.fst : Limits.prod X (⊤_ C) ⟶ X) ≫ φ)
    φHat ≫ alexandrovCl 𝒞 P_X P_PX P_Ω r ≫ P_X.existsMor 𝒞 = φHat ≫ P_X.existsMor 𝒞 :=
  (𝒞.predEquiv (⊤_ C)).injective <|
    le_antisymm (barcan_exists_diamond_converse_le 𝒞 P_X P_PX P_Ω r φ)
      (barcan_diamond_exists_le 𝒞 P_X P_PX P_Ω hr φ)

end TerminalPossibilityAndBarcan

/-! ### 3. Presheaf Evaluations and Countermodel to the Converse Barcan Formula -/

section PresheafDiamondAndSimpleCountermodel

section PresheafSemanticsHelpers

variable {D : Type u} [Category.{v} D]

/-- The closed possibility predicate `(1_X ∈_X ◇φ) : X ⟶ 𝒞.Ω` associated to a predicate
`φ : X ⟶ 𝒞.Ω`. -/
noncomputable def barcanDiamondPred {C : Type u} [Category.{v} C] [HasFiniteLimits C]
    [HasPowerObjects C] (𝒞 : Subobject.Classifier C) {X : C} (P_X : PowerObject X)
    (P_PX : PowerObject P_X.obj) (P_Ω : PowerObject 𝒞.Ω)
    (r : Subobject (Limits.prod X X)) (φ : X ⟶ 𝒞.Ω) : X ⟶ 𝒞.Ω :=
  Limits.prod.lift (𝟙 X) (terminal.from X ≫
    P_X.predTranspose 𝒞 ((Limits.prod.fst : Limits.prod X (⊤_ C) ⟶ X) ≫ φ) ≫
    alexandrovCl 𝒞 P_X P_PX P_Ω r) ≫ P_X.memPred 𝒞

/-- Transposing `barcanDiamondPred` recovers `φHat ≫ alexandrovCl`. -/
theorem predTranspose_barcanDiamondPred {C : Type u} [Category.{v} C] [HasFiniteLimits C]
    [HasPowerObjects C] (𝒞 : Subobject.Classifier C) {X : C} (P_X : PowerObject X)
    (P_PX : PowerObject P_X.obj) (P_Ω : PowerObject 𝒞.Ω)
    (r : Subobject (Limits.prod X X)) (φ : X ⟶ 𝒞.Ω) :
    P_X.predTranspose 𝒞 ((Limits.prod.fst : Limits.prod X (⊤_ C) ⟶ X) ≫
        barcanDiamondPred 𝒞 P_X P_PX P_Ω r φ) =
      P_X.predTranspose 𝒞 ((Limits.prod.fst : Limits.prod X (⊤_ C) ⟶ X) ≫ φ) ≫
        alexandrovCl 𝒞 P_X P_PX P_Ω r := by
  refine (P_X.predTranspose_comp_memPred_unique 𝒞 ?_).symm
  rw [barcanDiamondPred, ← assoc, ← assoc]
  congr 1
  apply Limits.prod.hom_ext
  · simp
  · simp only [Limits.prod.map_snd, assoc, Limits.prod.lift_snd]
    rw [Subsingleton.elim (Limits.prod.snd : Limits.prod X (⊤_ C) ⟶ ⊤_ C)
      (Limits.prod.fst ≫ terminal.from X), assoc]

private lemma presheaf_prod_lift_app {T X Y : Dᵒᵖ ⥤ Type (max u v)} (f : T ⟶ X) (g : T ⟶ Y)
    (c : Dᵒᵖ) (t : T.obj c) :
    (Limits.prod.lift f g).app c t = FunctorToTypes.prodMk (f.app c t) (g.app c t) := by
  refine FunctorToTypes.prod_ext' X Y c _ _ ?_ ?_
  · simpa only [NatTrans.comp_app, comp_apply, FunctorToTypes.prodMk_fst] using
      ConcreteCategory.congr_hom (NatTrans.congr_app (Limits.prod.lift_fst f g) c) t
  · simpa only [NatTrans.comp_app, comp_apply, FunctorToTypes.prodMk_snd] using
      ConcreteCategory.congr_hom (NatTrans.congr_app (Limits.prod.lift_snd f g) c) t

private lemma presheaf_prod_lift_uliftYoneda_symm {X Y : Dᵒᵖ ⥤ Type (max u v)} {c : D}
    (a : X.obj (Opposite.op c)) (b : Y.obj (Opposite.op c)) :
    Limits.prod.lift (uliftYonedaEquiv.{u}.symm a) (uliftYonedaEquiv.{u}.symm b) =
      uliftYonedaEquiv.{u}.symm (FunctorToTypes.prodMk a b) := by
  apply uliftYonedaEquiv.{u}.injective
  rw [Equiv.apply_symm_apply]
  refine FunctorToTypes.prod_ext' X Y (Opposite.op c) _ _ ?_ ?_
  · rw [← uliftYonedaEquiv_comp, Limits.prod.lift_fst, Equiv.apply_symm_apply,
      FunctorToTypes.prodMk_fst]
  · rw [← uliftYonedaEquiv_comp, Limits.prod.lift_snd, Equiv.apply_symm_apply,
      FunctorToTypes.prodMk_snd]

private lemma presheaf_rel_factors_uliftYoneda_iff {X : Dᵒᵖ ⥤ Type (max u v)}
    (r : Subobject (Limits.prod X X)) {c : D} (a b : X.obj (Opposite.op c)) :
    r.Factors (Limits.prod.lift (uliftYonedaEquiv.{u}.symm a) (uliftYonedaEquiv.{u}.symm b)) ↔
      r.presheafComponentRel (Opposite.op c) a b := by
  rw [← Classifier.forces_relPred_iff (Presheaf.classifier D) r,
    presheaf_prod_lift_uliftYoneda_symm, Classifier.presheaf_forces_uliftYoneda_iff]
  let lhs : Sieve c := (r.relPred (Presheaf.classifier D)).app (Opposite.op c)
    (FunctorToTypes.prodMk a b)
  change lhs = ⊤ ↔ _
  rw [← Sieve.id_mem_iff_eq_top]
  change Sieve.arrows ((r.relPred (Presheaf.classifier D)).app (Opposite.op c)
    (FunctorToTypes.prodMk a b) : Sieve c) (𝟙 c) ↔ _
  rw [Classifier.presheaf_relPred_mem_iff_presheafComponentRel]
  simp only [op_id, X.map_id, id_apply]

/-- Presheaf membership characterization of closed universal quantification over `⊤_ _`. -/
theorem presheaf_predTranspose_terminal_comp_forallMor_mem_iff {c d : D}
    {Y : Dᵒᵖ ⥤ Type (max u v)} (P_Y : PowerObject Y) (f : d ⟶ c)
    (φ : Y ⟶ (Presheaf.classifier D).Ω)
    (t : (⊤_ (Dᵒᵖ ⥤ Type (max u v))).obj (Opposite.op c)) :
    Sieve.arrows ((P_Y.predTranspose (Presheaf.classifier D)
        ((Limits.prod.fst : Limits.prod Y (⊤_ (Dᵒᵖ ⥤ Type (max u v))) ⟶ Y) ≫ φ) ≫
        P_Y.forallMor (Presheaf.classifier D)).app (Opposite.op c) t : Sieve c) f ↔
      ∀ ⦃e : D⦄ (_ : e ⟶ d) (b : Y.obj (Opposite.op e)),
        (φ.app (Opposite.op e) b : Sieve e) = (⊤ : Sieve e) := by
  let eIso := terminalIsTerminal.uniqueUpToIso (Presheaf.classifier D).isTerminalΩ₀
  have hcomp : P_Y.predTranspose (Presheaf.classifier D)
        ((Limits.prod.fst : Limits.prod Y (⊤_ (Dᵒᵖ ⥤ Type (max u v))) ⟶ Y) ≫ φ) =
      eIso.hom ≫ P_Y.predTranspose (Presheaf.classifier D)
        ((Limits.prod.fst : Limits.prod Y (Presheaf.classifier D).Ω₀ ⟶ Y) ≫ φ) := by
    rw [P_Y.comp_predTranspose]; congr 1; rw [← assoc]; congr 1; simp
  rw [hcomp, assoc, NatTrans.comp_app, comp_apply]
  exact Classifier.presheaf_predTranspose_comp_forallMor_terminal_mem_iff P_Y f φ
    (eIso.hom.app (Opposite.op c) t)

/-- Component evaluation of `barcanDiamondPred` at `⊤` in a presheaf topos. -/
theorem presheaf_barcanDiamondPred_eq_top_iff {X : Dᵒᵖ ⥤ Type (max u v)}
    (P_X : PowerObject X) (P_PX : PowerObject P_X.obj)
    (P_Ω : PowerObject (Presheaf.classifier D).Ω)
    (r : Subobject (Limits.prod X X)) (φ : X ⟶ (Presheaf.classifier D).Ω)
    {c : D} (a : X.obj (Opposite.op c)) :
    ((barcanDiamondPred (Presheaf.classifier D) P_X P_PX P_Ω r φ).app
        (Opposite.op c) a : Sieve c) = (⊤ : Sieve c) ↔
      ∃ b : X.obj (Opposite.op c),
        r.presheafComponentRel (Opposite.op c) a b ∧
        (φ.app (Opposite.op c) b : Sieve c) = (⊤ : Sieve c) := by
  let 𝒞 := Presheaf.classifier D
  let φHat := P_X.predTranspose 𝒞 ((Limits.prod.fst : Limits.prod X (⊤_ _) ⟶ X) ≫ φ)
  rw [← Classifier.presheaf_forces_uliftYoneda_iff]
  have hpair : uliftYonedaEquiv.{u}.symm a ≫
      barcanDiamondPred 𝒞 P_X P_PX P_Ω r φ =
      Limits.prod.lift (uliftYonedaEquiv.{u}.symm a)
        ((terminal.from (uliftYoneda.{u}.obj c) ≫ φHat) ≫ alexandrovCl 𝒞 P_X P_PX P_Ω r) ≫
        P_X.memPred 𝒞 := by
    dsimp only [barcanDiamondPred, φHat]
    rw [← assoc]; congr 1
    apply Limits.prod.hom_ext
    · simp
    · simp only [assoc, Limits.prod.lift_snd]
      rw [← assoc (uliftYonedaEquiv.{u}.symm a) (terminal.from X),
        Subsingleton.elim (uliftYonedaEquiv.{u}.symm a ≫ terminal.from X)
          (terminal.from (uliftYoneda.{u}.obj c))]
  rw [Classifier.forces_def, hpair, ← Classifier.forces_def, forces_memPred_alexandrovCl_iff]
  have hmem_eq : ∀ {V : Dᵒᵖ ⥤ Type (max u v)} (p : V ⟶ uliftYoneda.{u}.obj c) (y : V ⟶ X),
      Limits.prod.lift y (p ≫ terminal.from (uliftYoneda.{u}.obj c) ≫ φHat) ≫ P_X.memPred 𝒞 =
        y ≫ φ := by
    intro V p y
    have h1 : Limits.prod.lift y (p ≫ terminal.from (uliftYoneda.{u}.obj c) ≫ φHat) =
        Limits.prod.lift y (terminal.from V) ≫ Limits.prod.map (𝟙 X) φHat := by
      apply Limits.prod.hom_ext
      · simp
      · rw [Limits.prod.lift_snd, assoc, Limits.prod.map_snd, Limits.prod.lift_snd_assoc,
          ← assoc p (terminal.from _), Subsingleton.elim (p ≫ terminal.from _) (terminal.from V)]
    rw [h1, assoc, P_X.prod_map_id_predTranspose_comp_memPred, ← assoc, Limits.prod.lift_fst]
  constructor
  · rintro ⟨V, p, hp, y, hrel, hy⟩
    obtain ⟨s, hs⟩ := Classifier.presheaf_epi_from_uliftYoneda_split p
    let b : X.obj (Opposite.op c) := uliftYonedaEquiv.{u} (s ≫ y)
    have hsymm : uliftYonedaEquiv.{u}.symm b = s ≫ y := uliftYonedaEquiv.{u}.symm_apply_apply _
    refine ⟨b, ?_, ?_⟩
    · rw [← presheaf_rel_factors_uliftYoneda_iff r a b, hsymm]
      have hfac : Limits.prod.lift (uliftYonedaEquiv.{u}.symm a) (s ≫ y) =
          s ≫ Limits.prod.lift (p ≫ uliftYonedaEquiv.{u}.symm a) y := by
        apply Limits.prod.hom_ext
        · rw [Limits.prod.lift_fst, assoc, Limits.prod.lift_fst, ← assoc s p, hs, id_comp]
        · simp
      rw [hfac]
      exact Subobject.factors_of_factors_right s hrel
    · rw [← Classifier.presheaf_forces_uliftYoneda_iff, hsymm]
      rw [Classifier.forces_def, hmem_eq, ← Classifier.forces_def] at hy
      exact Classifier.Forces.comp 𝒞 hy s
  · rintro ⟨b, hrel, hb⟩
    refine ⟨uliftYoneda.{u}.obj c, 𝟙 _, inferInstance, uliftYonedaEquiv.{u}.symm b, ?_, ?_⟩
    · rw [id_comp]; exact (presheaf_rel_factors_uliftYoneda_iff r a b).mpr hrel
    · rw [Classifier.forces_def, hmem_eq, ← Classifier.forces_def,
        Classifier.presheaf_forces_uliftYoneda_iff]
      exact hb

end PresheafSemanticsHelpers

section SimpleWorldCountermodel

/-- Subfunctor `H₁` of `historiesPresheaf SimpleWorld` selecting histories equal to `simpleH1`
("`h₁` occurs"). -/
def simpleH1Subfunctor : Subfunctor (historiesPresheaf.{0} SimpleWorld) where
  obj e := { h : (historiesPresheaf.{0} SimpleWorld).obj e | h.1 = SimpleWorld.simpleH1 }
  map {_ _} f h hh := by
    change ((historiesPresheaf.{0} SimpleWorld).map f h).1 = SimpleWorld.simpleH1
    simpa only [Set.mem_ofPred_eq, historiesPresheaf_map_val] using hh

/-- Subfunctor `H₂` of `historiesPresheaf SimpleWorld` selecting histories equal to `simpleH2`
("`h₂` occurs"). -/
def simpleH2Subfunctor : Subfunctor (historiesPresheaf.{0} SimpleWorld) where
  obj e := { h : (historiesPresheaf.{0} SimpleWorld).obj e | h.1 = SimpleWorld.simpleH2 }
  map {_ _} f h hh := by
    change ((historiesPresheaf.{0} SimpleWorld).map f h).1 = SimpleWorld.simpleH2
    simpa only [Set.mem_ofPred_eq, historiesPresheaf_map_val] using hh

/-- Subobject `H₁ ↣ historiesPresheaf SimpleWorld` ("`h₁` occurs"). -/
noncomputable def simpleH1Sub : Subobject (historiesPresheaf.{0} SimpleWorld) :=
  Subobject.mk simpleH1Subfunctor.ι

/-- Subobject `H₂ ↣ historiesPresheaf SimpleWorld` ("`h₂` occurs"). -/
noncomputable def simpleH2Sub : Subobject (historiesPresheaf.{0} SimpleWorld) :=
  Subobject.mk simpleH2Subfunctor.ι

/-- Predicate `φ : H ⟶ Ω` classifying `simpleH1Sub` in `SimpleWorldᵒᵖ ⥤ Type 0`. -/
noncomputable def simpleH1Pred :
    historiesPresheaf.{0} SimpleWorld ⟶ (Presheaf.classifier SimpleWorld).Ω :=
  (Presheaf.classifier SimpleWorld).χ simpleH1Sub.arrow

/-- Predicate transpose `φHat : ⊤_ _ ⟶ P(H)` of `simpleH1Pred`. -/
noncomputable abbrev simpleH1PredHat :
    ⊤_ (SimpleWorldᵒᵖ ⥤ Type 0) ⟶
      ((Presheaf.classifier SimpleWorld).powerObject (historiesPresheaf.{0} SimpleWorld)).obj :=
  ((Presheaf.classifier SimpleWorld).powerObject
      (historiesPresheaf.{0} SimpleWorld)).predTranspose
    (Presheaf.classifier SimpleWorld)
    ((Limits.prod.fst : Limits.prod (historiesPresheaf.{0} SimpleWorld) (⊤_ _) ⟶
      historiesPresheaf.{0} SimpleWorld) ≫ simpleH1Pred)

/-- Possibility predicate `◇φ : H ⟶ Ω` associated to `simpleH1Pred` under
`obviouslyUndividedRel SimpleWorld`. -/
noncomputable abbrev simpleH1DiamondPred :
    historiesPresheaf.{0} SimpleWorld ⟶ (Presheaf.classifier SimpleWorld).Ω :=
  barcanDiamondPred (Presheaf.classifier SimpleWorld)
    ((Presheaf.classifier SimpleWorld).powerObject (historiesPresheaf.{0} SimpleWorld))
    ((Presheaf.classifier SimpleWorld).powerObject
      ((Presheaf.classifier SimpleWorld).powerObject (historiesPresheaf.{0} SimpleWorld)).obj)
    ((Presheaf.classifier SimpleWorld).powerObject (Presheaf.classifier SimpleWorld).Ω)
    (obviouslyUndividedRel.{0} SimpleWorld) simpleH1Pred

/-- Closed universal truth value `∀_H φ : ⊤_ _ ⟶ Ω` for `simpleH1Pred`. -/
noncomputable abbrev simpleH1Forall :
    ⊤_ (SimpleWorldᵒᵖ ⥤ Type 0) ⟶ (Presheaf.classifier SimpleWorld).Ω :=
  simpleH1PredHat ≫
    ((Presheaf.classifier SimpleWorld).powerObject (historiesPresheaf.{0} SimpleWorld)).forallMor
      (Presheaf.classifier SimpleWorld)

/-- Closed universal possibility truth value `∀_H ◇φ : ⊤_ _ ⟶ Ω` for `simpleH1Pred`. -/
noncomputable abbrev simpleH1ForallDiamond :
    ⊤_ (SimpleWorldᵒᵖ ⥤ Type 0) ⟶ (Presheaf.classifier SimpleWorld).Ω :=
  simpleH1PredHat ≫
    alexandrovCl (Presheaf.classifier SimpleWorld)
      ((Presheaf.classifier SimpleWorld).powerObject (historiesPresheaf.{0} SimpleWorld))
      ((Presheaf.classifier SimpleWorld).powerObject
        ((Presheaf.classifier SimpleWorld).powerObject (historiesPresheaf.{0} SimpleWorld)).obj)
      ((Presheaf.classifier SimpleWorld).powerObject (Presheaf.classifier SimpleWorld).Ω)
      (obviouslyUndividedRel.{0} SimpleWorld) ≫
    ((Presheaf.classifier SimpleWorld).powerObject (historiesPresheaf.{0} SimpleWorld)).forallMor
      (Presheaf.classifier SimpleWorld)

private lemma simpleH1ForallDiamond_eq :
    simpleH1ForallDiamond =
      ((Presheaf.classifier SimpleWorld).powerObject
          (historiesPresheaf.{0} SimpleWorld)).predTranspose (Presheaf.classifier SimpleWorld)
        ((Limits.prod.fst : Limits.prod (historiesPresheaf.{0} SimpleWorld) (⊤_ _) ⟶
          historiesPresheaf.{0} SimpleWorld) ≫ simpleH1DiamondPred) ≫
      ((Presheaf.classifier SimpleWorld).powerObject
          (historiesPresheaf.{0} SimpleWorld)).forallMor
        (Presheaf.classifier SimpleWorld) := by
  dsimp only [simpleH1ForallDiamond, simpleH1PredHat, simpleH1DiamondPred]
  rw [← assoc, ← predTranspose_barcanDiamondPred]

private lemma simpleH1Sub_mem_range_iff (e : SimpleWorld)
    (h : (historiesPresheaf.{0} SimpleWorld).obj (Opposite.op e)) :
    h ∈ Set.range (simpleH1Sub.arrow.app (Opposite.op e)) ↔ h.1 = SimpleWorld.simpleH1 := by
  have hrange : Subfunctor.range (Subobject.mk simpleH1Subfunctor.ι).arrow = simpleH1Subfunctor :=
    Subfunctor.range_subobjectMk_ι simpleH1Subfunctor
  change h ∈ (Subfunctor.range simpleH1Sub.arrow).obj (Opposite.op e) ↔ _
  rw [simpleH1Sub, hrange]
  rfl

private lemma simpleWorld_eq_eNeg1_of_hom {d : SimpleWorld} (f : d ⟶ SimpleWorld.eNeg1) :
    d = SimpleWorld.eNeg1 := by
  have hle := leOfHom f
  cases d <;> first | rfl | exact absurd hle (by decide)

private noncomputable def simpleWorldTerminalAtENeg1 :
    (⊤_ (SimpleWorldᵒᵖ ⥤ Type 0)).obj (Opposite.op SimpleWorld.eNeg1) :=
  (terminalIsTerminal.uniqueUpToIso (Presheaf.classifier SimpleWorld).isTerminalΩ₀).inv.app
    (Opposite.op SimpleWorld.eNeg1) PUnit.unit

/-- Evaluation of `simpleH1Pred` at truth `⊤`:
`(simpleH1Pred_e h : Sieve e) = ⊤ ↔ h.1 = simpleH1`. -/
@[simp]
theorem simpleH1Pred_app_eq_top_iff (e : SimpleWorld)
    (h : (historiesPresheaf.{0} SimpleWorld).obj (Opposite.op e)) :
    (simpleH1Pred.app (Opposite.op e) h : Sieve e) = (⊤ : Sieve e) ↔
      h.1 = SimpleWorld.simpleH1 := by
  let lhs : Sieve e := simpleH1Pred.app (Opposite.op e) h
  change lhs = ⊤ ↔ _
  rw [← Sieve.id_mem_iff_eq_top]
  change Sieve.arrows (simpleH1Pred.app (Opposite.op e) h : Sieve e) (𝟙 e) ↔ _
  rw [simpleH1Pred, Classifier.presheaf_χ_mem_iff]
  simp only [op_id, (historiesPresheaf.{0} SimpleWorld).map_id, id_apply]
  exact simpleH1Sub_mem_range_iff e h

/-- Evaluation of `◇simpleH1Pred` at truth `⊤`: true everywhere at `eNeg1`, and otherwise iff
`h.1 = simpleH1`. -/
theorem diamond_simpleH1Pred_app_eq_top_iff (e : SimpleWorld)
    (h : (historiesPresheaf.{0} SimpleWorld).obj (Opposite.op e)) :
    (simpleH1DiamondPred.app (Opposite.op e) h : Sieve e) = (⊤ : Sieve e) ↔
      e = SimpleWorld.eNeg1 ∨ h.1 = SimpleWorld.simpleH1 := by
  rw [presheaf_barcanDiamondPred_eq_top_iff]
  simp only [presheafComponentRel_obviouslyUndividedRel, Opposite.unop_op,
    simpleH1Pred_app_eq_top_iff]
  constructor
  · rintro ⟨b, hrel, hb⟩
    rcases (SimpleWorld.simpleWorld_obviouslyUndivided_iff e h b).mp hrel with hne | rfl
    · cases e with
      | eNeg1 => exact Or.inl rfl
      | e0 => exact absurd rfl hne
      | e1 =>
        right
        rcases SimpleWorld.history_eq_simpleH1_or_simpleH2 h.1 with heq | heq
        · exact heq
        · exfalso; have hm := h.2; rw [heq] at hm; simp at hm
      | e2 => exfalso; have hm := b.2; rw [hb] at hm; simp at hm
    · exact Or.inr hb
  · rintro (rfl | hh)
    · refine ⟨⟨SimpleWorld.simpleH1, by simp⟩, ?_, rfl⟩
      exact (SimpleWorld.simpleWorld_obviouslyUndivided_iff SimpleWorld.eNeg1 h
        ⟨SimpleWorld.simpleH1, by simp⟩).mpr (Or.inl (by decide))
    · exact ⟨h, obviouslyUndivided_refl e h, hh⟩

/-- At `eNeg1` in `SimpleWorld`, `(∀_H φ)_{eNeg1} = ⊥`. -/
theorem simpleWorld_forall_simpleH1_eNeg1
    (t : (⊤_ (SimpleWorldᵒᵖ ⥤ Type 0)).obj (Opposite.op SimpleWorld.eNeg1)) :
    (simpleH1Forall.app (Opposite.op SimpleWorld.eNeg1) t : Sieve SimpleWorld.eNeg1) =
      (⊥ : Sieve SimpleWorld.eNeg1) := by
  let lhs : Sieve SimpleWorld.eNeg1 := simpleH1Forall.app (Opposite.op SimpleWorld.eNeg1) t
  change lhs = ⊥
  refine Sieve.ext fun {d} f ↦ ⟨fun hf ↦ ?_, False.elim⟩
  change Sieve.arrows (simpleH1Forall.app (Opposite.op SimpleWorld.eNeg1) t :
    Sieve SimpleWorld.eNeg1) f at hf
  rw [presheaf_predTranspose_terminal_comp_forallMor_mem_iff] at hf
  obtain rfl := simpleWorld_eq_eNeg1_of_hom f
  have hbad := (simpleH1Pred_app_eq_top_iff SimpleWorld.eNeg1 ⟨SimpleWorld.simpleH2, by simp⟩).mp
    (hf (𝟙 SimpleWorld.eNeg1) ⟨SimpleWorld.simpleH2, by simp⟩)
  exact SimpleWorld.simpleH1_ne_simpleH2 hbad.symm

/-- At `eNeg1` in `SimpleWorld`, `(∀_H ◇φ)_{eNeg1} = ⊤`. -/
theorem simpleWorld_forall_diamond_simpleH1_eNeg1
    (t : (⊤_ (SimpleWorldᵒᵖ ⥤ Type 0)).obj (Opposite.op SimpleWorld.eNeg1)) :
    (simpleH1ForallDiamond.app (Opposite.op SimpleWorld.eNeg1) t : Sieve SimpleWorld.eNeg1) =
      (⊤ : Sieve SimpleWorld.eNeg1) := by
  let lhs : Sieve SimpleWorld.eNeg1 :=
    simpleH1ForallDiamond.app (Opposite.op SimpleWorld.eNeg1) t
  change lhs = ⊤
  rw [← Sieve.id_mem_iff_eq_top]
  change Sieve.arrows (simpleH1ForallDiamond.app (Opposite.op SimpleWorld.eNeg1) t :
    Sieve SimpleWorld.eNeg1) (𝟙 SimpleWorld.eNeg1)
  rw [simpleH1ForallDiamond_eq, presheaf_predTranspose_terminal_comp_forallMor_mem_iff]
  intro e g b
  obtain rfl := simpleWorld_eq_eNeg1_of_hom g
  exact (diamond_simpleH1Pred_app_eq_top_iff SimpleWorld.eNeg1 b).mpr (Or.inl rfl)

/-- At `e2` in `SimpleWorld`, `(∀_H φ)_{e2} = ⊥`. -/
theorem simpleWorld_forall_simpleH1_e2
    (t : (⊤_ (SimpleWorldᵒᵖ ⥤ Type 0)).obj (Opposite.op SimpleWorld.e2)) :
    (simpleH1Forall.app (Opposite.op SimpleWorld.e2) t : Sieve SimpleWorld.e2) =
      (⊥ : Sieve SimpleWorld.e2) := by
  let lhs : Sieve SimpleWorld.e2 := simpleH1Forall.app (Opposite.op SimpleWorld.e2) t
  change lhs = ⊥
  refine Sieve.ext fun {d} f ↦ ⟨fun hf ↦ ?_, False.elim⟩
  change Sieve.arrows (simpleH1Forall.app (Opposite.op SimpleWorld.e2) t :
    Sieve SimpleWorld.e2) f at hf
  rw [presheaf_predTranspose_terminal_comp_forallMor_mem_iff] at hf
  have hmem2 : d ∈ SimpleWorld.simpleH2 := by
    have hle := leOfHom f
    cases d with
    | eNeg1 | e0 | e2 => simp
    | e1 => exact absurd hle (by decide)
  have hbad := (simpleH1Pred_app_eq_top_iff d ⟨SimpleWorld.simpleH2, hmem2⟩).mp
    (hf (𝟙 d) ⟨SimpleWorld.simpleH2, hmem2⟩)
  exact SimpleWorld.simpleH1_ne_simpleH2 hbad.symm

/-- At `e2` in `SimpleWorld`, `(∀_H ◇φ)_{e2}` consists precisely of arrows `d ⟶ e2` with
`d = eNeg1`. -/
theorem simpleWorld_forall_diamond_simpleH1_e2
    (t : (⊤_ (SimpleWorldᵒᵖ ⥤ Type 0)).obj (Opposite.op SimpleWorld.e2))
    {d : SimpleWorld} (f : d ⟶ SimpleWorld.e2) :
    Sieve.arrows (simpleH1ForallDiamond.app (Opposite.op SimpleWorld.e2) t :
      Sieve SimpleWorld.e2) f ↔ d = SimpleWorld.eNeg1 := by
  rw [simpleH1ForallDiamond_eq, presheaf_predTranspose_terminal_comp_forallMor_mem_iff]
  constructor
  · intro h
    cases d with
    | eNeg1 => rfl
    | e0 =>
      rcases (diamond_simpleH1Pred_app_eq_top_iff SimpleWorld.e0
        ⟨SimpleWorld.simpleH2, by simp⟩).mp
          (h (𝟙 SimpleWorld.e0) ⟨SimpleWorld.simpleH2, by simp⟩) with heq | heq
      · cases heq
      · exact absurd heq.symm SimpleWorld.simpleH1_ne_simpleH2
    | e1 => exact absurd (leOfHom f) (by decide)
    | e2 =>
      rcases (diamond_simpleH1Pred_app_eq_top_iff SimpleWorld.e2
        ⟨SimpleWorld.simpleH2, by simp⟩).mp
          (h (𝟙 SimpleWorld.e2) ⟨SimpleWorld.simpleH2, by simp⟩) with heq | heq
      · cases heq
      · exact absurd heq.symm SimpleWorld.simpleH1_ne_simpleH2
  · rintro rfl e g b
    obtain rfl := simpleWorld_eq_eNeg1_of_hom g
    exact (diamond_simpleH1Pred_app_eq_top_iff SimpleWorld.eNeg1 b).mpr (Or.inl rfl)

/-- The unique arrow `eNeg1 ⟶ e2` lies in `(∀_H ◇φ)_{e2}`. -/
theorem simpleWorld_hom_eNeg1_e2_mem_forall_diamond_simpleH1
    (t : (⊤_ (SimpleWorldᵒᵖ ⥤ Type 0)).obj (Opposite.op SimpleWorld.e2)) :
    Sieve.arrows (simpleH1ForallDiamond.app (Opposite.op SimpleWorld.e2) t :
      Sieve SimpleWorld.e2) (homOfLE (by decide : SimpleWorld.eNeg1 ≤ SimpleWorld.e2)) :=
  (simpleWorld_forall_diamond_simpleH1_e2 t _).mpr rfl

/-- Refutation of the converse universal Barcan formula: `∀ x ◇φ(x) ⊃ ∀ x φ(x)` fails in
`SimpleWorldᵒᵖ ⥤ Type 0` for `φ = simpleH1Pred`. -/
theorem example_invalidate_barcan_converse :
    let 𝒞 := Presheaf.classifier SimpleWorld
    ¬ (𝒞.predEquiv (⊤_ _) simpleH1ForallDiamond ≤ 𝒞.predEquiv (⊤_ _) simpleH1Forall) ∧
      Limits.prod.lift simpleH1ForallDiamond simpleH1Forall ≫ 𝒞.impHom ≠ 𝒞.trueConst (⊤_ _) := by
  intro 𝒞
  have hnot_le :
      ¬ (𝒞.predEquiv (⊤_ _) simpleH1ForallDiamond ≤ 𝒞.predEquiv (⊤_ _) simpleH1Forall) := by
    intro hle
    rw [𝒞.predEquiv_le_iff_impHom] at hle
    let t := simpleWorldTerminalAtENeg1
    have happ := ConcreteCategory.congr_hom
      (NatTrans.congr_app hle (Opposite.op SimpleWorld.eNeg1)) t
    rw [NatTrans.comp_app, comp_apply, Classifier.presheaf_trueConst_app,
      presheaf_prod_lift_app] at happ
    have hle_sieve := (Classifier.presheaf_impHom_eq_top_iff _ _).mp happ
    rw [simpleWorld_forall_diamond_simpleH1_eNeg1 t,
      simpleWorld_forall_simpleH1_eNeg1 t] at hle_sieve
    exact (hle_sieve (𝟙 SimpleWorld.eNeg1) trivial).elim
  exact ⟨hnot_le, fun himp ↦ hnot_le ((𝒞.predEquiv_le_iff_impHom _ _).mpr himp)⟩

/-- Refutation of `∀ x ◇φ(x) ⊃ ◇∀ x φ(x)` in `SimpleWorldᵒᵖ ⥤ Type 0`, combining
`alexandrovCl_terminal_eq_id` with `example_invalidate_barcan_converse`. -/
theorem example_invalidate_barcan_converse_diamond
    (P_term : PowerObject (⊤_ (SimpleWorldᵒᵖ ⥤ Type 0))) (P_Pterm : PowerObject P_term.obj)
    {r1 : Subobject (Limits.prod (⊤_ (SimpleWorldᵒᵖ ⥤ Type 0)) (⊤_ (SimpleWorldᵒᵖ ⥤ Type 0)))}
    (hr1 : r1.IsReflexiveRel) :
    let 𝒞 := Presheaf.classifier SimpleWorld
    let P_Ω := 𝒞.powerObject 𝒞.Ω
    ¬ (𝒞.predEquiv (⊤_ _) simpleH1ForallDiamond ≤
        𝒞.predEquiv (⊤_ _) (simpleH1Forall ≫ (P_term.toOmegaIso 𝒞).inv ≫
          alexandrovCl 𝒞 P_term P_Pterm P_Ω r1 ≫ (P_term.toOmegaIso 𝒞).hom)) ∧
      Limits.prod.lift simpleH1ForallDiamond
        (simpleH1Forall ≫ (P_term.toOmegaIso 𝒞).inv ≫
          alexandrovCl 𝒞 P_term P_Pterm P_Ω r1 ≫ (P_term.toOmegaIso 𝒞).hom) ≫
        𝒞.impHom ≠ 𝒞.trueConst (⊤_ _) := by
  intro 𝒞 P_Ω
  rw [toOmegaIso_inv_comp_alexandrovCl_comp_hom 𝒞 P_term P_Pterm P_Ω hr1, comp_id]
  exact example_invalidate_barcan_converse

end SimpleWorldCountermodel

end PresheafDiamondAndSimpleCountermodel

/-! ### 4. Scott Existence Predicate and Failure of the Actualist Thesis -/

section ExistenceAndActualism

section ScottExistence

section FiniteLimitScott

variable {C : Type u} [Category.{v} C] [HasFiniteLimits C]

/-- Scott's total-term existence predicate `E(t) := ∃ y (t = y)`, defined categorically as
`P_X.singleton ≫ P_X.existsMor 𝒞 : X ⟶ 𝒞.Ω`. -/
@[expose]
noncomputable def actualistExistsPred [HasImages C] (𝒞 : Subobject.Classifier C) {X : C}
    (P_X : PowerObject X) : X ⟶ 𝒞.Ω :=
  P_X.singleton ≫ P_X.existsMor 𝒞

/-- Definitional unfolding of `actualistExistsPred`. -/
theorem actualistExistsPred_def [HasImages C] (𝒞 : Subobject.Classifier C) {X : C}
    (P_X : PowerObject X) :
    actualistExistsPred 𝒞 P_X = P_X.singleton ≫ P_X.existsMor 𝒞 := rfl

/-- In any category with finite limits, power objects, and images, `actualistExistsPred 𝒞 P_X`
equals `𝒞.trueConst X`. -/
theorem actualistExistsPred_eq_trueConst [HasPowerObjects C] [HasImages C]
    (𝒞 : Subobject.Classifier C) {X : C} (P_X : PowerObject X) :
    actualistExistsPred 𝒞 P_X = 𝒞.trueConst X := by
  have _ : Regular C := regularOfHasPowerObjects
  rw [actualistExistsPred_def, ← Classifier.forces_def 𝒞 P_X.singleton (P_X.existsMor 𝒞),
    Classifier.forces_existsMor_iff]
  refine ⟨X, 𝟙 X, inferInstance, 𝟙 X, ?_⟩
  rw [Classifier.forces_def, P_X.prod_lift_comp_memPred_eq_trueConst_iff,
    P_X.relEquiv_singleton]
  exact Subobject.mk_factors_self (Limits.diag X)

end FiniteLimitScott

section RegularScott

variable {C : Type u} [Category.{v} C] [Regular C]

/-- `actualistExistsPred 𝒞 P_X` coincides with `𝒞.existsProp (𝒞.eqPred X)`. -/
theorem actualistExistsPred_eq_existsProp_eqPred (𝒞 : Subobject.Classifier C) {X : C}
    (P_X : PowerObject X) :
    actualistExistsPred 𝒞 P_X = 𝒞.existsProp (𝒞.eqPred X) := by
  apply (𝒞.predEquiv X).injective
  rw [actualistExistsPred_def, P_X.predEquiv_comp_existsMor, P_X.relEquiv_singleton,
    Classifier.predEquiv_existsProp, Classifier.eqPred_def, 𝒞.predEquiv_χ,
    Subobject.exists_eq_imageSubobject, Subobject.exists_eq_imageSubobject]
  have heq : (Subobject.mk (Limits.diag X)).arrow ≫ Limits.prod.snd =
      (Subobject.mk (Limits.diag X)).arrow ≫ Limits.prod.fst := by
    rw [← Subobject.underlyingIso_hom_comp_eq_mk (Limits.diag X), assoc, assoc]
    simp
  rw [heq]

end RegularScott

end ScottExistence

section PresheafExistence

variable {D : Type u} [Category.{v} D]

/-- In any presheaf topos `Dᵒᵖ ⥤ Type (max u v)`, `actualistExistsPred` equals `trueConst X`. -/
theorem actualistExistsPred_presheaf_eq_trueConst {X : Dᵒᵖ ⥤ Type (max u v)}
    (P_X : PowerObject X) :
    actualistExistsPred (Presheaf.classifier D) P_X = (Presheaf.classifier D).trueConst X :=
  actualistExistsPred_eq_trueConst (Presheaf.classifier D) P_X

/-- Presheaf forcing semantics of `∃ x (a =_X x)`: always satisfied since `a = a` in `X(c)`. -/
theorem presheaf_forces_actualistExistsPred_iff {c : D} {X : Dᵒᵖ ⥤ Type (max u v)}
    (a : X.obj (Opposite.op c)) :
    (Presheaf.classifier D).Forces (uliftYonedaEquiv.{u}.symm a)
        ((Presheaf.classifier D).existsProp ((Presheaf.classifier D).eqPred X)) ↔
      ∃ b : X.obj (Opposite.op c), a = b := by
  rw [Classifier.presheaf_forces_existsProp_uliftYoneda_iff]
  refine exists_congr fun b ↦ ?_
  let eqS : Sieve c := ((Presheaf.classifier D).eqPred X).app (Opposite.op c)
    (FunctorToTypes.prodMk a b)
  change eqS = ⊤ ↔ a = b
  rw [← Sieve.id_mem_iff_eq_top]
  change Sieve.arrows (((Presheaf.classifier D).eqPred X).app (Opposite.op c)
    (FunctorToTypes.prodMk a b) : Sieve c) (𝟙 c) ↔ a = b
  rw [Classifier.presheaf_eqPred_mem_iff]
  simp only [op_id, X.map_id, id_apply]

/-- Presheaf forcing semantics of `∃ x □(a =_X x)`. -/
theorem presheaf_forces_exists_box_eq_iff {c : D} {X : Dᵒᵖ ⥤ Type (max u v)}
    (P_X : PowerObject X) (P_PX : PowerObject P_X.obj) (r : Subobject (Limits.prod X X))
    (a : X.obj (Opposite.op c)) :
    (Presheaf.classifier D).Forces (uliftYonedaEquiv.{u}.symm a)
        (P_X.singleton ≫ alexandrovInt (Presheaf.classifier D) P_X P_PX r ≫
          P_X.existsMor (Presheaf.classifier D)) ↔
      ∃ b : X.obj (Opposite.op c),
        ∀ ⦃d : D⦄ (f : d ⟶ c) (b' : X.obj (Opposite.op d)),
          r.presheafComponentRel (Opposite.op d) (X.map f.op b) b' → X.map f.op a = b' := by
  let 𝒞 := Presheaf.classifier D
  rw [Classifier.forces_def, ← assoc (uliftYonedaEquiv.{u}.symm a),
    ← assoc (uliftYonedaEquiv.{u}.symm a ≫ P_X.singleton), ← Classifier.forces_def,
    Classifier.forces_existsMor_iff]
  have hbox_iff : ∀ {d : D} (x b : X.obj (Opposite.op d)),
      𝒞.Forces (Limits.prod.lift (uliftYonedaEquiv.{u}.symm b)
        ((uliftYonedaEquiv.{u}.symm x ≫ P_X.singleton) ≫ alexandrovInt 𝒞 P_X P_PX r))
        (P_X.memPred 𝒞) ↔
      ∀ ⦃e : D⦄ (g : e ⟶ d) (b' : X.obj (Opposite.op e)),
        r.presheafComponentRel (Opposite.op e) (X.map g.op b) b' → X.map g.op x = b' := by
    intro d x b
    rw [forces_memPred_alexandrovInt_iff]
    constructor
    · intro h e g b' hrel
      have hfac : r.Factors (Limits.prod.lift (uliftYoneda.map g ≫ uliftYonedaEquiv.{u}.symm b)
          (uliftYonedaEquiv.{u}.symm b')) := by
        rw [uliftYonedaEquiv_symm_naturality_left, presheaf_rel_factors_uliftYoneda_iff]
        exact hrel
      have hmem := h (uliftYoneda.map g) (uliftYonedaEquiv.{u}.symm b') hfac
      rw [← assoc (uliftYoneda.map g) (uliftYonedaEquiv.{u}.symm x), Classifier.forces_def,
        P_X.prod_lift_comp_memPred_eq_trueConst_iff, P_X.relEquiv_singleton,
        Subobject.mk_factors_iff] at hmem
      obtain ⟨k, hk⟩ := hmem
      let k' : uliftYoneda.{u}.obj e ⟶ X := k
      have hk' : k' ≫ Limits.diag X = Limits.prod.lift (uliftYonedaEquiv.{u}.symm b')
          (uliftYoneda.map g ≫ uliftYonedaEquiv.{u}.symm x) := hk
      have h1 : k' = uliftYonedaEquiv.{u}.symm b' := by
        simpa [assoc] using hk' =≫ Limits.prod.fst
      have h2 : k' = uliftYoneda.map g ≫ uliftYonedaEquiv.{u}.symm x := by
        simpa [assoc] using hk' =≫ Limits.prod.snd
      rw [uliftYonedaEquiv_symm_naturality_left] at h2
      exact uliftYonedaEquiv.{u}.symm.injective (h2.symm.trans h1)
    · intro h V p y' hrel
      rw [← assoc p (uliftYonedaEquiv.{u}.symm x), Classifier.forces_def,
        P_X.prod_lift_comp_memPred_eq_trueConst_iff, P_X.relEquiv_singleton,
        Subobject.mk_factors_iff]
      refine ⟨y', ?_⟩
      change y' ≫ Limits.diag X = Limits.prod.lift y' (p ≫ uliftYonedaEquiv.{u}.symm x)
      apply Limits.prod.hom_ext
      · simp
      · have hsnd_diag : y' ≫ Limits.diag X ≫ Limits.prod.snd = y' := by simp
        rw [assoc, hsnd_diag, Limits.prod.lift_snd]
        ext ⟨e⟩ w
        have hrel_e : r.presheafComponentRel (Opposite.op e)
            (X.map (p.app (Opposite.op e) w).down.op b) (y'.app (Opposite.op e) w) := by
          let u : uliftYoneda.{u}.obj e ⟶ V := uliftYonedaEquiv.{u}.symm w
          have hfac := Subobject.factors_of_factors_right u hrel
          have hfst : u ≫ p ≫ uliftYonedaEquiv.{u}.symm b =
              uliftYonedaEquiv.{u}.symm (X.map (p.app (Opposite.op e) w).down.op b) := by
            apply uliftYonedaEquiv.{u}.injective
            rw [Equiv.apply_symm_apply, ← assoc, uliftYonedaEquiv_comp, uliftYonedaEquiv_comp,
              Equiv.apply_symm_apply]
            rfl
          have hsnd : u ≫ y' = uliftYonedaEquiv.{u}.symm (y'.app (Opposite.op e) w) := by
            apply uliftYonedaEquiv.{u}.injective
            rw [Equiv.apply_symm_apply, uliftYonedaEquiv_comp, Equiv.apply_symm_apply]
          have hprod : u ≫ Limits.prod.lift (p ≫ uliftYonedaEquiv.{u}.symm b) y' =
              Limits.prod.lift
                (uliftYonedaEquiv.{u}.symm (X.map (p.app (Opposite.op e) w).down.op b))
                (uliftYonedaEquiv.{u}.symm (y'.app (Opposite.op e) w)) := by
            apply Limits.prod.hom_ext
            · rw [assoc, Limits.prod.lift_fst, Limits.prod.lift_fst, hfst]
            · rw [assoc, Limits.prod.lift_snd, Limits.prod.lift_snd, hsnd]
          rw [hprod, presheaf_rel_factors_uliftYoneda_iff] at hfac
          exact hfac
        exact (h (p.app (Opposite.op e) w).down (y'.app (Opposite.op e) w) hrel_e).symm
  constructor
  · rintro ⟨V, p, hp, y, hy⟩
    obtain ⟨s, hs⟩ := Classifier.presheaf_epi_from_uliftYoneda_split p
    let b : X.obj (Opposite.op c) := uliftYonedaEquiv.{u} (s ≫ y)
    have hsymm : uliftYonedaEquiv.{u}.symm b = s ≫ y := uliftYonedaEquiv.{u}.symm_apply_apply _
    refine ⟨b, ?_⟩
    have hy' := Classifier.Forces.comp 𝒞 hy s
    have hcomp : s ≫ Limits.prod.lift y
        (p ≫ (uliftYonedaEquiv.{u}.symm a ≫ P_X.singleton) ≫ alexandrovInt 𝒞 P_X P_PX r) =
        Limits.prod.lift (uliftYonedaEquiv.{u}.symm b)
          ((uliftYonedaEquiv.{u}.symm a ≫ P_X.singleton) ≫ alexandrovInt 𝒞 P_X P_PX r) := by
      apply Limits.prod.hom_ext
      · simp [hsymm]
      · rw [assoc, Limits.prod.lift_snd, Limits.prod.lift_snd, ← assoc s p, hs, id_comp]
    rw [hcomp] at hy'
    exact (hbox_iff a b).mp hy'
  · rintro ⟨b, hb⟩
    refine ⟨uliftYoneda.{u}.obj c, 𝟙 _, inferInstance, uliftYonedaEquiv.{u}.symm b, ?_⟩
    rw [id_comp]
    exact (hbox_iff a b).mpr hb

/-- In `SimpleWorld`, `∃ x □(h₁ =_H x)` fails at `eNeg1` because `h₁ ≈_{eNeg1} h₂` with
`h₁ ≠ h₂`. -/
theorem simpleWorld_exists_box_eq_fails_eNeg1 :
    let 𝒞 := Presheaf.classifier SimpleWorld
    let H := historiesPresheaf.{0} SimpleWorld
    let P_H := 𝒞.powerObject H
    let P_PH := 𝒞.powerObject P_H.obj
    let h1 : H.obj (Opposite.op SimpleWorld.eNeg1) := ⟨SimpleWorld.simpleH1, by simp⟩
    ¬ 𝒞.Forces (uliftYonedaEquiv.{0}.symm h1)
        (P_H.singleton ≫ alexandrovInt 𝒞 P_H P_PH (obviouslyUndividedRel.{0} SimpleWorld) ≫
          P_H.existsMor 𝒞) := by
  intro 𝒞 H P_H P_PH h1 hfor
  rw [presheaf_forces_exists_box_eq_iff] at hfor
  obtain ⟨b, hb⟩ := hfor
  have hrel : (obviouslyUndividedRel.{0} SimpleWorld).presheafComponentRel
      (Opposite.op SimpleWorld.eNeg1) (H.map (𝟙 SimpleWorld.eNeg1).op b)
      ⟨SimpleWorld.simpleH2, by simp⟩ := by
    rw [op_id, H.map_id, id_apply]
    exact (presheafComponentRel_obviouslyUndividedRel SimpleWorld (Opposite.op SimpleWorld.eNeg1)
      b ⟨SimpleWorld.simpleH2, by simp⟩).mpr
      ((SimpleWorld.simpleWorld_obviouslyUndivided_iff SimpleWorld.eNeg1 b
        ⟨SimpleWorld.simpleH2, by simp⟩).mpr (Or.inl (by decide)))
  have heq := hb (𝟙 SimpleWorld.eNeg1) ⟨SimpleWorld.simpleH2, by simp⟩ hrel
  rw [op_id, H.map_id, id_apply] at heq
  exact SimpleWorld.simpleH1_ne_simpleH2 (congrArg Subtype.val heq)

end PresheafExistence

section ActualistThesis

/-- Universal quantification distributes weakly over internal implication:
`∀ x (ψ(x) ⇒ φ(x)) ≤ (∀ x ψ(x)) ⇒ (∀ x φ(x))`. -/
theorem forall_imp_le_imp_forall {C : Type u} [Category.{v} C] [HasFiniteLimits C]
    [HasPowerObjects C] (𝒞 : Subobject.Classifier C) {X : C} (P_X : PowerObject X)
    (ψ φ : X ⟶ 𝒞.Ω) :
    let ψHat := P_X.predTranspose 𝒞 ((Limits.prod.fst : Limits.prod X (⊤_ C) ⟶ X) ≫ ψ)
    let φHat := P_X.predTranspose 𝒞 ((Limits.prod.fst : Limits.prod X (⊤_ C) ⟶ X) ≫ φ)
    let impHat := P_X.predTranspose 𝒞
      ((Limits.prod.fst : Limits.prod X (⊤_ C) ⟶ X) ≫ Limits.prod.lift ψ φ ≫ 𝒞.impHom)
    𝒞.predEquiv (⊤_ C) (impHat ≫ P_X.forallMor 𝒞) ≤
      𝒞.predEquiv (⊤_ C)
        (Limits.prod.lift (ψHat ≫ P_X.forallMor 𝒞) (φHat ≫ P_X.forallMor 𝒞) ≫ 𝒞.impHom) := by
  have _ : Regular C := regularOfHasPowerObjects
  intro ψHat φHat impHat
  rw [𝒞.predEquiv_impHom, 𝒞.le_subobjectHimp_iff, P_X.predEquiv_comp_forallMor,
    P_X.predEquiv_comp_forallMor, P_X.predEquiv_comp_forallMor, Subobject.le_forall_iff,
    Subobject.inf_pullback]
  refine (inf_le_inf (Subobject.pullback_forall_le _ _)
    (Subobject.pullback_forall_le _ _)).trans ?_
  have hrel : ∀ g : Limits.prod X (⊤_ C) ⟶ 𝒞.Ω,
      P_X.relEquiv (⊤_ C) (P_X.predTranspose 𝒞 g) = 𝒞.predEquiv (Limits.prod X (⊤_ C)) g := by
    intro g; rw [P_X.predTranspose_def, P_X.relEquiv_transpose, Subobject.mk_arrow]
  dsimp only [impHat, ψHat, φHat]
  rw [hrel, hrel, hrel, 𝒞.predEquiv_comp, 𝒞.predEquiv_impHom, 𝒞.pullback_subobjectHimp,
    ← 𝒞.predEquiv_comp, ← 𝒞.predEquiv_comp]
  exact (𝒞.le_subobjectHimp_iff _ _ _).mp le_rfl

/-- Refutation of the consequent form of the actualist thesis in `SimpleWorld`: for the partial
existence predicate `E := simpleH1Pred`, `((∀_H ◇E) ⇒ (∀_H E))_{eNeg1} = ⊥`, hence
`(∀_H ◇E) ⇒ (∀_H E) ≠ 𝒞.trueConst (⊤_ _)`. -/
theorem example_actualist_thesis_conseq_fails
    (t : (⊤_ (SimpleWorldᵒᵖ ⥤ Type 0)).obj (Opposite.op SimpleWorld.eNeg1)) :
    let 𝒞 := Presheaf.classifier SimpleWorld
    ((Limits.prod.lift simpleH1ForallDiamond simpleH1Forall ≫ 𝒞.impHom).app
        (Opposite.op SimpleWorld.eNeg1) t : Sieve SimpleWorld.eNeg1) =
        (⊥ : Sieve SimpleWorld.eNeg1) ∧
      Limits.prod.lift simpleH1ForallDiamond simpleH1Forall ≫ 𝒞.impHom ≠ 𝒞.trueConst (⊤_ _) := by
  intro 𝒞
  have hpair := presheaf_prod_lift_app simpleH1ForallDiamond simpleH1Forall
    (Opposite.op SimpleWorld.eNeg1) t
  have hbot : ((Limits.prod.lift simpleH1ForallDiamond simpleH1Forall ≫ 𝒞.impHom).app
      (Opposite.op SimpleWorld.eNeg1) t : Sieve SimpleWorld.eNeg1) =
      (⊥ : Sieve SimpleWorld.eNeg1) := by
    let S₁ : Sieve SimpleWorld.eNeg1 :=
      simpleH1ForallDiamond.app (Opposite.op SimpleWorld.eNeg1) t
    let S₂ : Sieve SimpleWorld.eNeg1 := simpleH1Forall.app (Opposite.op SimpleWorld.eNeg1) t
    let lhs : Sieve SimpleWorld.eNeg1 :=
      (Limits.prod.lift simpleH1ForallDiamond simpleH1Forall ≫ 𝒞.impHom).app
        (Opposite.op SimpleWorld.eNeg1) t
    change lhs = ⊥
    refine Sieve.ext fun {d} f ↦ ⟨fun hf ↦ ?_, False.elim⟩
    have hf' : Sieve.arrows (𝒞.impHom.app (Opposite.op SimpleWorld.eNeg1)
        (FunctorToTypes.prodMk (F := 𝒞.Ω) (G := 𝒞.Ω)
          (S₁ : 𝒞.Ω.obj (Opposite.op SimpleWorld.eNeg1))
          (S₂ : 𝒞.Ω.obj (Opposite.op SimpleWorld.eNeg1))) : Sieve SimpleWorld.eNeg1) f := by
      rw [← hpair]; exact hf
    have hmem := (Classifier.presheaf_impHom_mem_iff S₁ S₂ f).mp hf' (𝟙 d) ?_
    · rw [show S₂ = ⊥ from simpleWorld_forall_simpleH1_eNeg1 t] at hmem; exact hmem
    · rw [show S₁ = ⊤ from simpleWorld_forall_diamond_simpleH1_eNeg1 t]; trivial
  refine ⟨hbot, fun htrue ↦ ?_⟩
  have happ := ConcreteCategory.congr_hom
    (NatTrans.congr_app htrue (Opposite.op SimpleWorld.eNeg1)) t
  rw [hbot, Classifier.presheaf_trueConst_app] at happ
  have hmem : (⊤ : Sieve SimpleWorld.eNeg1).arrows (𝟙 SimpleWorld.eNeg1) := trivial
  rw [← happ] at hmem
  exact hmem

/-- Refutation of the universal actualist thesis in `SimpleWorld`: for the partial existence
predicate `E := simpleH1Pred`, `∀_H (◇E ⇒ E) ≠ 𝒞.trueConst (⊤_ _)`. -/
theorem example_actualist_thesis_universal_fails :
    let 𝒞 := Presheaf.classifier SimpleWorld
    let H := historiesPresheaf.{0} SimpleWorld
    let P_H := 𝒞.powerObject H
    let actualistImpHat := P_H.predTranspose 𝒞
      ((Limits.prod.fst : Limits.prod H (⊤_ _) ⟶ H) ≫
        Limits.prod.lift simpleH1DiamondPred simpleH1Pred ≫ 𝒞.impHom)
    actualistImpHat ≫ P_H.forallMor 𝒞 ≠ 𝒞.trueConst (⊤_ _) := by
  intro 𝒞 H P_H actualistImpHat htrue
  have hle := forall_imp_le_imp_forall 𝒞 P_H simpleH1DiamondPred simpleH1Pred
  dsimp only [simpleH1DiamondPred] at hle
  rw [predTranspose_barcanDiamondPred] at hle
  change 𝒞.predEquiv (⊤_ _) (actualistImpHat ≫ P_H.forallMor 𝒞) ≤
    𝒞.predEquiv (⊤_ _) (Limits.prod.lift
      ((simpleH1PredHat ≫ alexandrovCl 𝒞 P_H (𝒞.powerObject P_H.obj) (𝒞.powerObject 𝒞.Ω)
          (obviouslyUndividedRel.{0} SimpleWorld)) ≫ P_H.forallMor 𝒞)
      simpleH1Forall ≫ 𝒞.impHom) at hle
  rw [htrue, 𝒞.predEquiv_trueConst, top_le_iff, ← 𝒞.predEquiv_trueConst (⊤_ _),
    (𝒞.predEquiv (⊤_ _)).apply_eq_iff_eq] at hle
  apply (example_actualist_thesis_conseq_fails simpleWorldTerminalAtENeg1).2
  simpa only [assoc] using hle

end ActualistThesis

end ExistenceAndActualism

end Papers.arxiv_2410_13078
