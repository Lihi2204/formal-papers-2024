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

public import Papers.arxiv_2410_13078.CategoricalModels
public import PaperLib.CategoryTheory.Logic.KripkeJoyal

/-!
# Internalized Alexandrov Topology: Interior, Closure, and (IS4)/(IS5) Models

This module formalizes Sections 3.1–3.3 of Michael J. Lambert's *A Topos-Theoretic Semantics of
Intuitionistic Modal Logic with an Application to the Logic of Branching Spacetime*
(`arXiv:2410.13078v1`):

- **Internal Alexandrov interior and closure (`§3.1`)**: for any internal relation `r` on `X`,
  `alexandrovInt := P(↑) ∘ ↓` and `alexandrovCl := ⋁ ∘ ∃_↓`, together with their classical `Type u`
  evaluations matching `setAlexandrovInt` and `setAlexandrovCl`.
- **Operator semantics (`§3.2`)**: elementwise subset containment (`elementwise_le_iff` and
  `elementwise_le_iff_forces_forallProp`), Kripke–Joyal forcing semantics of `alexandrovInt`,
  direct image `∃_f`, Mikkelsen's internal join `⋁`, and `alexandrovCl`, both in unfolded
  generalized-element form and in internal `forallProp`/`existsProp` form.
- **Validating `(IS4)` and `(IS5)` (`§3.3`)**: monotonicity, reflexivity counit/unit,
  transitivity comultiplication/multiplication, cartesian monoidal structure of `alexandrovInt`,
  internal `alexandrovInt`-strength of `alexandrovCl`, the resulting `Is4OrderAlgebra` for any
  internal preorder (`alexandrovIs4OrderAlgebra`), symmetry collapsing `↑ = ↓`, and the internal
  adjunction `alexandrovCl ⊣ alexandrovInt`, idempotence, and `MaoCouple`
  (`alexandrovMaoCouple`) and distributive `(IS4)` model for any internal equivalence relation.

## Main declarations

- `Papers.arxiv_2410_13078.alexandrovInt`, `Papers.arxiv_2410_13078.alexandrovCl`
- `Papers.arxiv_2410_13078.elementwise_le_iff`,
  `Papers.arxiv_2410_13078.forces_memPred_alexandrovInt_iff`,
  `Papers.arxiv_2410_13078.forces_memPred_alexandrovInt_iff_forallProp`,
  `Papers.arxiv_2410_13078.forces_existsImage_iff_existsProp`,
  `Papers.arxiv_2410_13078.forces_memPred_bigvee_iff_existsProp`,
  `Papers.arxiv_2410_13078.forces_memPred_alexandrovCl_iff`,
  `Papers.arxiv_2410_13078.forces_memPred_alexandrovCl_iff_existsProp`
- `Papers.arxiv_2410_13078.alexandrovInt_isInternalComonad`,
  `Papers.arxiv_2410_13078.alexandrovCl_isInternalMonad`,
  `Papers.arxiv_2410_13078.alexandrovIs4OrderAlgebra`
- `Papers.arxiv_2410_13078.alexandrovCl_adj_alexandrovInt`,
  `Papers.arxiv_2410_13078.alexandrovMaoCouple`,
  `Papers.arxiv_2410_13078.alexandrovIsDistributiveOrderIs4`

## Source correspondence

- Compiled source `main.tex` (`arXiv:2410.13078v1`):
  - Definition 3.1 (L879–890): `alexandrovInt`.
  - Definition 3.4 (L1016–1024): `alexandrovCl`.
  - Corollary 3.7 (L1097–1102): `elementwise_le_iff_forces_forallProp`, `elementwise_le_iff`.
  - Proposition 3.8 (L1121–1127):
    `forces_memPred_alexandrovInt_iff`, `forces_memPred_alexandrovInt_iff_forallProp`.
  - Proposition 3.9 (L1166–1172): `forces_existsImage_iff_existsProp`.
  - Proposition 3.10 (L1219–1226): `forces_memPred_bigvee_iff_existsProp`.
  - Corollary 3.11 (L1297–1304):
    `forces_memPred_alexandrovCl_iff`, `forces_memPred_alexandrovCl_iff_existsProp`.
  - Lemma 3.13 (L1387–1390): `alexandrovInt_isInternalMonotone`, `alexandrovCl_isInternalMonotone`.
  - Lemma 3.14 (L1406–1409): `alexandrovInt_le_id`.
  - Proposition 3.15 (L1438–1442):
    `alexandrovInt_le_comp`, `alexandrovInt_isInternalComonad`, `alexandrovInt_top`,
    `alexandrovInt_meet`.
  - Lemma 3.16 (L1472–1474): `id_le_alexandrovCl`.
  - Lemma 3.17 (L1489–1492): `alexandrovCl_comp_le`, `alexandrovCl_isInternalMonad`.
  - Theorem 3.18 (L1509–1513): `alexandrovCl_strength`,
    `alexandrovIs4OrderAlgebra`, `alexandrovIs4OrderAlgebra_sound`.
  - Lemma 3.19 (L1558–1561): `upsegment_eq_downsegment_of_symmetric`.
  - Theorem 3.21 (L1597–1603):
    `alexandrovCl_adj_alexandrovInt`, `alexandrovInt_idem`, `alexandrovCl_idem`,
    `alexandrovCl_meet_alexandrovInt`, `alexandrovMaoCouple`, `alexandrovIsDistributiveOrderIs4`.

## Formalization Notes

None (Proposition 3.9, has a minor domain typo
`W → A × PA` in `main.tex` L1171 for `W → B × PA`, matching the proof at L1174).
-/

public section

universe v u

namespace Papers.arxiv_2410_13078

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits CategoryTheory.Subobject

/-! ### 1. Internal Alexandrov Interior and Closure Operators -/

section Operators

variable {C : Type u} [Category.{v} C] [HasFiniteLimits C]

/-- The internal Alexandrov interior operator `int := P(↑) ∘ ↓ : P_X.obj ⟶ P_X.obj` associated
to an internal binary relation `r : Subobject (Limits.prod X X)`. -/
@[expose]
noncomputable def alexandrovInt (𝒞 : Subobject.Classifier C) {X : C} (P_X : PowerObject X)
    (P_PX : PowerObject P_X.obj) (r : Subobject (Limits.prod X X)) : P_X.obj ⟶ P_X.obj :=
  P_PX.downsegment (P_X.leRelSubobject 𝒞) ≫ P_X.invImage P_PX (P_X.upsegment r)

/-- Definitional unfolding of `alexandrovInt`. -/
theorem alexandrovInt_def (𝒞 : Subobject.Classifier C) {X : C} (P_X : PowerObject X)
    (P_PX : PowerObject P_X.obj) (r : Subobject (Limits.prod X X)) :
    alexandrovInt 𝒞 P_X P_PX r =
      P_PX.downsegment (P_X.leRelSubobject 𝒞) ≫ P_X.invImage P_PX (P_X.upsegment r) := by
  rfl

/-- The internal Alexandrov closure operator `cl := ⋁ ∘ ∃_↓ : P_X.obj ⟶ P_X.obj` associated
to an internal binary relation `r : Subobject (Limits.prod X X)`. -/
@[expose]
noncomputable def alexandrovCl (𝒞 : Subobject.Classifier C) [HasPowerObjects C] {X : C}
    (P_X : PowerObject X) (P_PX : PowerObject P_X.obj) (P_Ω : PowerObject 𝒞.Ω)
    (r : Subobject (Limits.prod X X)) : P_X.obj ⟶ P_X.obj :=
  have _ : HasImages C := hasImagesOfHasPowerObjects
  P_X.existsImage P_PX (P_X.downsegment r) ≫ PowerObject.bigvee 𝒞 P_X P_PX P_Ω

/-- Definitional unfolding of `alexandrovCl`. -/
theorem alexandrovCl_def (𝒞 : Subobject.Classifier C) [HasPowerObjects C] {X : C}
    (P_X : PowerObject X) (P_PX : PowerObject P_X.obj) (P_Ω : PowerObject 𝒞.Ω)
    (r : Subobject (Limits.prod X X)) :
    alexandrovCl 𝒞 P_X P_PX P_Ω r =
      let _ : HasImages C := hasImagesOfHasPowerObjects
      P_X.existsImage P_PX (P_X.downsegment r) ≫ PowerObject.bigvee 𝒞 P_X P_PX P_Ω := by
  rfl

end Operators

/-! ### 2. Kripke–Joyal Forcing Semantics of Interior, Direct Image, Join, and Closure -/

section OperatorSemantics

section FiniteLimitSemantics

variable {C : Type u} [Category.{v} C] [HasFiniteLimits C]

/-- Two-variable predicate on `(P_X.obj × P_X.obj) × X` expressing elementwise containment
`(x ∈_X f) ⇒ (x ∈_X g)`. -/
@[expose]
noncomputable def subsetMemImpPred (𝒞 : Subobject.Classifier C) {X : C} (P_X : PowerObject X) :
    Limits.prod (Limits.prod P_X.obj P_X.obj) X ⟶ 𝒞.Ω :=
  Limits.prod.lift
    (Limits.prod.lift Limits.prod.snd (Limits.prod.fst ≫ Limits.prod.fst) ≫ P_X.memPred 𝒞)
    (Limits.prod.lift Limits.prod.snd (Limits.prod.fst ≫ Limits.prod.snd) ≫ P_X.memPred 𝒞) ≫
    𝒞.impHom

/-- Definitional unfolding of `subsetMemImpPred`. -/
theorem subsetMemImpPred_def (𝒞 : Subobject.Classifier C) {X : C} (P_X : PowerObject X) :
    subsetMemImpPred 𝒞 P_X = Limits.prod.lift
      (Limits.prod.lift Limits.prod.snd (Limits.prod.fst ≫ Limits.prod.fst) ≫ P_X.memPred 𝒞)
      (Limits.prod.lift Limits.prod.snd (Limits.prod.fst ≫ Limits.prod.snd) ≫ P_X.memPred 𝒞) ≫
      𝒞.impHom := by
  rfl

/-- Internal universal-quantifier characterization of subset containment:
`W ⊩ (f ≤ g)` iff `W ⊩ ∀ x, (x ∈_X f) ⇒ (x ∈_X g)`. -/
theorem elementwise_le_iff_forces_forallProp [HasPowerObjects C] (𝒞 : Subobject.Classifier C)
    {X W : C} (P_X : PowerObject X) (f g : W ⟶ P_X.obj) :
    𝒞.Forces (Limits.prod.lift f g) (P_X.lePred 𝒞) ↔
      𝒞.Forces (Limits.prod.lift f g) (𝒞.forallProp (subsetMemImpPred 𝒞 P_X)) := by
  rw [subsetMemImpPred_def, ← Classifier.lePred_eq_forallProp 𝒞 P_X]

/-- Elementwise Kripke–Joyal forcing characterization of subset containment:
`W ⊩ (f ≤ g)` iff for every stage `p : V ⟶ W` and `x : V ⟶ X`, `V ⊩ x ∈_X p ≫ f` implies
`V ⊩ x ∈_X p ≫ g`. -/
theorem elementwise_le_iff (𝒞 : Subobject.Classifier C) {X W : C} (P_X : PowerObject X)
    (f g : W ⟶ P_X.obj) :
    𝒞.Forces (Limits.prod.lift f g) (P_X.lePred 𝒞) ↔
      ∀ ⦃V : C⦄ (p : V ⟶ W) (x : V ⟶ X),
        𝒞.Forces (Limits.prod.lift x (p ≫ f)) (P_X.memPred 𝒞) →
        𝒞.Forces (Limits.prod.lift x (p ≫ g)) (P_X.memPred 𝒞) := by
  rw [Classifier.forces_lePred_iff, Classifier.powerObject_le_iff_forces_memPred 𝒞 P_X]

/-- Membership in the internal Alexandrov interior reduces to upsegment inclusion:
`(a ∈_X int(s)) = (↑a ≤_{PX} s)` as morphisms `W ⟶ Ω`. -/
theorem memPred_alexandrovInt_eq_lePred_upsegment (𝒞 : Subobject.Classifier C) {X W : C}
    (P_X : PowerObject X) (P_PX : PowerObject P_X.obj) (r : Subobject (Limits.prod X X))
    (a : W ⟶ X) (s : W ⟶ P_X.obj) :
    Limits.prod.lift a (s ≫ alexandrovInt 𝒞 P_X P_PX r) ≫ P_X.memPred 𝒞 =
      Limits.prod.lift (a ≫ P_X.upsegment r) s ≫ P_X.lePred 𝒞 := by
  rw [alexandrovInt_def, ← assoc s, P_X.memPred_invImage 𝒞 P_PX (P_X.upsegment r) a,
    P_PX.memPred_downsegment, P_X.relPred_leRelSubobject_eq_lePred]

/-- Generalized-element Kripke–Joyal forcing characterization of `alexandrovInt`:
`W ⊩ a ∈_X int(s)` iff for all `p : V ⟶ W` and `b : V ⟶ X`, `r.Factors ⟨p ≫ a, b⟩` implies
`V ⊩ b ∈_X p ≫ s`. -/
theorem forces_memPred_alexandrovInt_iff (𝒞 : Subobject.Classifier C) {X W : C}
    (P_X : PowerObject X) (P_PX : PowerObject P_X.obj) (r : Subobject (Limits.prod X X))
    (a : W ⟶ X) (s : W ⟶ P_X.obj) :
    𝒞.Forces (Limits.prod.lift a (s ≫ alexandrovInt 𝒞 P_X P_PX r)) (P_X.memPred 𝒞) ↔
      ∀ ⦃V : C⦄ (p : V ⟶ W) (b : V ⟶ X),
        r.Factors (Limits.prod.lift (p ≫ a) b) →
        𝒞.Forces (Limits.prod.lift b (p ≫ s)) (P_X.memPred 𝒞) := by
  rw [Classifier.forces_def, memPred_alexandrovInt_eq_lePred_upsegment, ← Classifier.forces_def,
    elementwise_le_iff]
  constructor
  · intro h V p b hrel
    have hmem : 𝒞.Forces (Limits.prod.lift b (p ≫ a ≫ P_X.upsegment r)) (P_X.memPred 𝒞) := by
      rw [← assoc p a (P_X.upsegment r), Classifier.forces_memPred_upsegment_iff]
      exact hrel
    exact h p b hmem
  · intro h V p b hmem
    rw [← assoc p a (P_X.upsegment r), Classifier.forces_memPred_upsegment_iff] at hmem
    exact h p b hmem

/-- Two-variable predicate on `(X × P_X.obj) × X` expressing `(a ≤_r y) ⇒ (y ∈_X s)`. -/
@[expose]
noncomputable def interiorForallPred (𝒞 : Subobject.Classifier C) {X : C}
    (P_X : PowerObject X) (r : Subobject (Limits.prod X X)) :
    Limits.prod (Limits.prod X P_X.obj) X ⟶ 𝒞.Ω :=
  Limits.prod.lift
    (Limits.prod.lift (Limits.prod.fst ≫ Limits.prod.fst) Limits.prod.snd ≫ r.relPred 𝒞)
    (Limits.prod.lift Limits.prod.snd (Limits.prod.fst ≫ Limits.prod.snd) ≫ P_X.memPred 𝒞) ≫
    𝒞.impHom

/-- Definitional unfolding of `interiorForallPred`. -/
theorem interiorForallPred_def (𝒞 : Subobject.Classifier C) {X : C}
    (P_X : PowerObject X) (r : Subobject (Limits.prod X X)) :
    interiorForallPred 𝒞 P_X r = Limits.prod.lift
      (Limits.prod.lift (Limits.prod.fst ≫ Limits.prod.fst) Limits.prod.snd ≫ r.relPred 𝒞)
      (Limits.prod.lift Limits.prod.snd (Limits.prod.fst ≫ Limits.prod.snd) ≫ P_X.memPred 𝒞) ≫
      𝒞.impHom := by
  rfl

/-- Internal `forallProp` forcing characterization of `alexandrovInt`:
`W ⊩ a ∈_X int(s)` iff `W ⊩ ∀ y, (a ≤_r y) ⇒ (y ∈_X s)`. -/
theorem forces_memPred_alexandrovInt_iff_forallProp [HasPowerObjects C]
    (𝒞 : Subobject.Classifier C) {X W : C} (P_X : PowerObject X)
    (P_PX : PowerObject P_X.obj) (r : Subobject (Limits.prod X X))
    (a : W ⟶ X) (s : W ⟶ P_X.obj) :
    𝒞.Forces (Limits.prod.lift a (s ≫ alexandrovInt 𝒞 P_X P_PX r)) (P_X.memPred 𝒞) ↔
      𝒞.Forces (Limits.prod.lift a s) (𝒞.forallProp (interiorForallPred 𝒞 P_X r)) := by
  rw [forces_memPred_alexandrovInt_iff, Classifier.forces_forallProp_iff]
  constructor
  · intro h V p b
    rw [interiorForallPred_def, Classifier.forces_impHom_iff]
    intro U q hq
    rw [Classifier.forces_def] at hq
    have ha1 : (q ≫ Limits.prod.lift (p ≫ Limits.prod.lift a s) b) ≫
        Limits.prod.lift (Limits.prod.fst ≫ Limits.prod.fst) Limits.prod.snd =
        Limits.prod.lift ((q ≫ p) ≫ a) (q ≫ b) := by
      apply Limits.prod.hom_ext <;> simp
    have ha2 : (q ≫ Limits.prod.lift (p ≫ Limits.prod.lift a s) b) ≫
        Limits.prod.lift Limits.prod.snd (Limits.prod.fst ≫ Limits.prod.snd) =
        Limits.prod.lift (q ≫ b) ((q ≫ p) ≫ s) := by
      apply Limits.prod.hom_ext <;> simp
    rw [← assoc _ _ (r.relPred 𝒞), ha1] at hq
    have hfac : r.Factors (Limits.prod.lift ((q ≫ p) ≫ a) (q ≫ b)) :=
      (Classifier.forces_relPred_iff 𝒞 r _ _).mp hq
    rw [Classifier.forces_def, ← assoc _ _ (P_X.memPred 𝒞), ha2]
    exact h (q ≫ p) (q ≫ b) hfac
  · intro h V p b hrel
    have hp := h p b
    rw [interiorForallPred_def, Classifier.forces_impHom_iff] at hp
    have hp1 := hp (𝟙 V)
    rw [id_comp] at hp1
    have ha1 : Limits.prod.lift (p ≫ Limits.prod.lift a s) b ≫
        Limits.prod.lift (Limits.prod.fst ≫ Limits.prod.fst) Limits.prod.snd =
        Limits.prod.lift (p ≫ a) b := by
      apply Limits.prod.hom_ext <;> simp
    have ha2 : Limits.prod.lift (p ≫ Limits.prod.lift a s) b ≫
        Limits.prod.lift Limits.prod.snd (Limits.prod.fst ≫ Limits.prod.snd) =
        Limits.prod.lift b (p ≫ s) := by
      apply Limits.prod.hom_ext <;> simp
    have hq : 𝒞.Forces (Limits.prod.lift (p ≫ Limits.prod.lift a s) b)
        (Limits.prod.lift (Limits.prod.fst ≫ Limits.prod.fst) Limits.prod.snd ≫ r.relPred 𝒞) := by
      rw [Classifier.forces_def, ← assoc, ha1]
      exact (Classifier.forces_relPred_iff 𝒞 r _ _).mpr hrel
    have hconcl := hp1 hq
    rw [Classifier.forces_def, ← assoc, ha2] at hconcl
    exact hconcl

/-- Two-variable predicate on `(B × P_A.obj) × A` expressing `(a =_B f(y)) ∧ (y ∈_A s)`. -/
@[expose]
noncomputable def directImageExistsPred (𝒞 : Subobject.Classifier C) {A B : C}
    (P_A : PowerObject A) (f : A ⟶ B) :
    Limits.prod (Limits.prod B P_A.obj) A ⟶ 𝒞.Ω :=
  Limits.prod.lift
    (Limits.prod.lift (Limits.prod.fst ≫ Limits.prod.fst) (Limits.prod.snd ≫ f) ≫ 𝒞.eqPred B)
    (Limits.prod.lift Limits.prod.snd (Limits.prod.fst ≫ Limits.prod.snd) ≫ P_A.memPred 𝒞) ≫
    𝒞.conjHom

/-- Definitional unfolding of `directImageExistsPred`. -/
theorem directImageExistsPred_def (𝒞 : Subobject.Classifier C) {A B : C}
    (P_A : PowerObject A) (f : A ⟶ B) :
    directImageExistsPred 𝒞 P_A f = Limits.prod.lift
      (Limits.prod.lift (Limits.prod.fst ≫ Limits.prod.fst) (Limits.prod.snd ≫ f) ≫ 𝒞.eqPred B)
      (Limits.prod.lift Limits.prod.snd (Limits.prod.fst ≫ Limits.prod.snd) ≫ P_A.memPred 𝒞) ≫
      𝒞.conjHom := by
  rfl

/-- Two-variable predicate on `(X × P_PX.obj) × P_X.obj` expressing `(x ∈_X y) ∧ (y ∈_{PX} s)`. -/
@[expose]
noncomputable def bigveeExistsPred (𝒞 : Subobject.Classifier C) {X : C}
    (P_X : PowerObject X) (P_PX : PowerObject P_X.obj) :
    Limits.prod (Limits.prod X P_PX.obj) P_X.obj ⟶ 𝒞.Ω :=
  Limits.prod.lift
    (Limits.prod.lift (Limits.prod.fst ≫ Limits.prod.fst) Limits.prod.snd ≫ P_X.memPred 𝒞)
    (Limits.prod.lift Limits.prod.snd (Limits.prod.fst ≫ Limits.prod.snd) ≫ P_PX.memPred 𝒞) ≫
    𝒞.conjHom

/-- Definitional unfolding of `bigveeExistsPred`. -/
theorem bigveeExistsPred_def (𝒞 : Subobject.Classifier C) {X : C}
    (P_X : PowerObject X) (P_PX : PowerObject P_X.obj) :
    bigveeExistsPred 𝒞 P_X P_PX = Limits.prod.lift
      (Limits.prod.lift (Limits.prod.fst ≫ Limits.prod.fst) Limits.prod.snd ≫ P_X.memPred 𝒞)
      (Limits.prod.lift Limits.prod.snd (Limits.prod.fst ≫ Limits.prod.snd) ≫ P_PX.memPred 𝒞) ≫
      𝒞.conjHom := by
  rfl

/-- Two-variable predicate on `(X × P_X.obj) × X` expressing `(a ≤_r y) ∧ (y ∈_X s)`. -/
@[expose]
noncomputable def closureExistsPred (𝒞 : Subobject.Classifier C) {X : C}
    (P_X : PowerObject X) (r : Subobject (Limits.prod X X)) :
    Limits.prod (Limits.prod X P_X.obj) X ⟶ 𝒞.Ω :=
  Limits.prod.lift
    (Limits.prod.lift (Limits.prod.fst ≫ Limits.prod.fst) Limits.prod.snd ≫ r.relPred 𝒞)
    (Limits.prod.lift Limits.prod.snd (Limits.prod.fst ≫ Limits.prod.snd) ≫ P_X.memPred 𝒞) ≫
    𝒞.conjHom

/-- Definitional unfolding of `closureExistsPred`. -/
theorem closureExistsPred_def (𝒞 : Subobject.Classifier C) {X : C}
    (P_X : PowerObject X) (r : Subobject (Limits.prod X X)) :
    closureExistsPred 𝒞 P_X r = Limits.prod.lift
      (Limits.prod.lift (Limits.prod.fst ≫ Limits.prod.fst) Limits.prod.snd ≫ r.relPred 𝒞)
      (Limits.prod.lift Limits.prod.snd (Limits.prod.fst ≫ Limits.prod.snd) ≫ P_X.memPred 𝒞) ≫
      𝒞.conjHom := by
  rfl

/-- If an internal relation `r` is symmetric, then its upsegment and downsegment morphisms
coincide (`↑ = ↓`). -/
theorem upsegment_eq_downsegment_of_symmetric {X : C} (P_X : PowerObject X)
    {r : Subobject (Limits.prod X X)} (hr : r.IsSymmetricRel) :
    P_X.upsegment r = P_X.downsegment r :=
  PowerObject.IsSymmetricRel.upsegment_eq_downsegment P_X hr

end FiniteLimitSemantics

section RegularSemantics

variable {C : Type u} [Category.{v} C] [Regular C]

/-- Internal `existsProp` forcing characterization of existential direct image: for any
`f : A ⟶ B`, `a : W ⟶ B`, and `s : W ⟶ P_A.obj`, `W ⊩ a ∈_B ∃_f(s)` iff
`W ⊩ ∃ y, (a =_B f(y)) ∧ (y ∈_A s)`. -/
theorem forces_existsImage_iff_existsProp (𝒞 : Subobject.Classifier C)
    {A B W : C} (P_A : PowerObject A) (P_B : PowerObject B) (f : A ⟶ B)
    (a : W ⟶ B) (s : W ⟶ P_A.obj) :
    𝒞.Forces (Limits.prod.lift a (s ≫ P_A.existsImage P_B f)) (P_B.memPred 𝒞) ↔
      𝒞.Forces (Limits.prod.lift a s) (𝒞.existsProp (directImageExistsPred 𝒞 P_A f)) := by
  rw [Classifier.forces_existsImage_iff, Classifier.forces_existsProp_iff]
  refine exists_congr fun V ↦ exists_congr fun p ↦ exists_congr fun _ ↦ exists_congr fun y ↦ ?_
  rw [directImageExistsPred_def, Classifier.forces_conjHom_iff]
  have ha1 : Limits.prod.lift (p ≫ Limits.prod.lift a s) y ≫
      Limits.prod.lift (Limits.prod.fst ≫ Limits.prod.fst) (Limits.prod.snd ≫ f) =
      Limits.prod.lift (p ≫ a) (y ≫ f) := by
    apply Limits.prod.hom_ext <;> simp
  have ha2 : Limits.prod.lift (p ≫ Limits.prod.lift a s) y ≫
      Limits.prod.lift Limits.prod.snd (Limits.prod.fst ≫ Limits.prod.snd) =
      Limits.prod.lift y (p ≫ s) := by
    apply Limits.prod.hom_ext <;> simp
  have heq_eq : 𝒞.Forces (Limits.prod.lift (p ≫ Limits.prod.lift a s) y)
      (Limits.prod.lift (Limits.prod.fst ≫ Limits.prod.fst) (Limits.prod.snd ≫ f) ≫ 𝒞.eqPred B) ↔
      p ≫ a = y ≫ f := by
    rw [Classifier.forces_def, ← assoc _ _ (𝒞.eqPred B), ha1, ← Classifier.forces_def,
      Classifier.forces_eqPred_iff]
  have heq_mem : 𝒞.Forces (Limits.prod.lift (p ≫ Limits.prod.lift a s) y)
      (Limits.prod.lift Limits.prod.snd (Limits.prod.fst ≫ Limits.prod.snd) ≫ P_A.memPred 𝒞) ↔
      𝒞.Forces (Limits.prod.lift y (p ≫ s)) (P_A.memPred 𝒞) := by
    rw [Classifier.forces_def, ← assoc _ _ (P_A.memPred 𝒞), ha2, ← Classifier.forces_def]
  rw [heq_eq, heq_mem]

/-- Internal `existsProp` forcing characterization of Mikkelsen's join operator:
`W ⊩ x ∈_X ⋁ s` iff `W ⊩ ∃ y, (x ∈_X y) ∧ (y ∈_{PX} s)`. -/
theorem forces_memPred_bigvee_iff_existsProp (𝒞 : Subobject.Classifier C)
    {X W : C} (P_X : PowerObject X) (P_PX : PowerObject P_X.obj) (P_Ω : PowerObject 𝒞.Ω)
    (x : W ⟶ X) (s : W ⟶ P_PX.obj) :
    𝒞.Forces (Limits.prod.lift x (s ≫ PowerObject.bigvee 𝒞 P_X P_PX P_Ω)) (P_X.memPred 𝒞) ↔
      𝒞.Forces (Limits.prod.lift x s) (𝒞.existsProp (bigveeExistsPred 𝒞 P_X P_PX)) := by
  rw [Classifier.forces_memPred_bigvee_iff, Classifier.forces_existsProp_iff]
  refine exists_congr fun V ↦ exists_congr fun p ↦ exists_congr fun _ ↦ exists_congr fun y ↦ ?_
  rw [bigveeExistsPred_def, Classifier.forces_conjHom_iff]
  have ha1 : Limits.prod.lift (p ≫ Limits.prod.lift x s) y ≫
      Limits.prod.lift (Limits.prod.fst ≫ Limits.prod.fst) Limits.prod.snd =
      Limits.prod.lift (p ≫ x) y := by
    apply Limits.prod.hom_ext <;> simp
  have ha2 : Limits.prod.lift (p ≫ Limits.prod.lift x s) y ≫
      Limits.prod.lift Limits.prod.snd (Limits.prod.fst ≫ Limits.prod.snd) =
      Limits.prod.lift y (p ≫ s) := by
    apply Limits.prod.hom_ext <;> simp
  have heq1 : 𝒞.Forces (Limits.prod.lift (p ≫ Limits.prod.lift x s) y)
      (Limits.prod.lift (Limits.prod.fst ≫ Limits.prod.fst) Limits.prod.snd ≫ P_X.memPred 𝒞) ↔
      𝒞.Forces (Limits.prod.lift (p ≫ x) y) (P_X.memPred 𝒞) := by
    rw [Classifier.forces_def, ← assoc _ _ (P_X.memPred 𝒞), ha1, ← Classifier.forces_def]
  have heq2 : 𝒞.Forces (Limits.prod.lift (p ≫ Limits.prod.lift x s) y)
      (Limits.prod.lift Limits.prod.snd (Limits.prod.fst ≫ Limits.prod.snd) ≫ P_PX.memPred 𝒞) ↔
      𝒞.Forces (Limits.prod.lift y (p ≫ s)) (P_PX.memPred 𝒞) := by
    rw [Classifier.forces_def, ← assoc _ _ (P_PX.memPred 𝒞), ha2, ← Classifier.forces_def]
  rw [heq1, heq2]

end RegularSemantics

section ClosureSemantics

variable {C : Type u} [Category.{v} C] [HasFiniteLimits C] [HasPowerObjects C]

/-- Generalized-element Kripke–Joyal forcing characterization of `alexandrovCl`:
`W ⊩ a ∈_X cl(s)` iff there exist an epimorphism `p : V ⟶ W` and `b : V ⟶ X` such that
`r.Factors ⟨p ≫ a, b⟩` and `V ⊩ b ∈_X p ≫ s`. -/
theorem forces_memPred_alexandrovCl_iff (𝒞 : Subobject.Classifier C)
    {X W : C} (P_X : PowerObject X) (P_PX : PowerObject P_X.obj) (P_Ω : PowerObject 𝒞.Ω)
    (r : Subobject (Limits.prod X X)) (a : W ⟶ X) (s : W ⟶ P_X.obj) :
    𝒞.Forces (Limits.prod.lift a (s ≫ alexandrovCl 𝒞 P_X P_PX P_Ω r)) (P_X.memPred 𝒞) ↔
      ∃ (V : C) (p : V ⟶ W) (_ : Epi p) (b : V ⟶ X),
        r.Factors (Limits.prod.lift (p ≫ a) b) ∧
        𝒞.Forces (Limits.prod.lift b (p ≫ s)) (P_X.memPred 𝒞) := by
  have _ : Regular C := regularOfHasPowerObjects
  rw [alexandrovCl_def]
  dsimp only
  rw [← assoc s, Classifier.forces_memPred_bigvee_iff]
  constructor
  · rintro ⟨V₁, p₁, hp₁, y, hya, hys⟩
    rw [← assoc p₁, Classifier.forces_existsImage_iff] at hys
    obtain ⟨V₂, p₂, hp₂, b, hp2y, hbs⟩ := hys
    refine ⟨V₂, p₂ ≫ p₁, epi_comp p₂ p₁, b, ?_, by simpa [assoc] using hbs⟩
    have hy' : 𝒞.Forces (Limits.prod.lift ((p₂ ≫ p₁) ≫ a) (b ≫ P_X.downsegment r))
        (P_X.memPred 𝒞) := by
      have hcomp : Limits.prod.lift ((p₂ ≫ p₁) ≫ a) (p₂ ≫ y) =
          p₂ ≫ Limits.prod.lift (p₁ ≫ a) y := by
        apply Limits.prod.hom_ext <;> simp
      rw [← hp2y, Classifier.forces_def, hcomp, assoc, (Classifier.forces_def _ _ _).mp hya,
        𝒞.comp_trueConst]
    exact (Classifier.forces_memPred_downsegment_iff 𝒞 P_X r ((p₂ ≫ p₁) ≫ a) b).mp hy'
  · rintro ⟨V, p, hp, b, hrel, hbs⟩
    refine ⟨V, p, hp, b ≫ P_X.downsegment r, ?_, ?_⟩
    · exact (Classifier.forces_memPred_downsegment_iff 𝒞 P_X r (p ≫ a) b).mpr hrel
    · rw [← assoc p, Classifier.forces_existsImage_iff]
      exact ⟨V, 𝟙 V, inferInstance, b, by simp, by simpa using hbs⟩

end ClosureSemantics

section ClosureRegularSemantics

variable {C : Type u} [Category.{v} C] [Regular C] [HasPowerObjects C]

/-- Internal `existsProp` forcing characterization of `alexandrovCl`:
`W ⊩ a ∈_X cl(s)` iff `W ⊩ ∃ y, (a ≤_r y) ∧ (y ∈_X s)`. -/
theorem forces_memPred_alexandrovCl_iff_existsProp (𝒞 : Subobject.Classifier C) {X W : C}
    (P_X : PowerObject X) (P_PX : PowerObject P_X.obj) (P_Ω : PowerObject 𝒞.Ω)
    (r : Subobject (Limits.prod X X)) (a : W ⟶ X) (s : W ⟶ P_X.obj) :
    𝒞.Forces (Limits.prod.lift a (s ≫ alexandrovCl 𝒞 P_X P_PX P_Ω r)) (P_X.memPred 𝒞) ↔
      𝒞.Forces (Limits.prod.lift a s) (𝒞.existsProp (closureExistsPred 𝒞 P_X r)) := by
  rw [forces_memPred_alexandrovCl_iff, Classifier.forces_existsProp_iff]
  refine exists_congr fun V ↦ exists_congr fun p ↦ exists_congr fun _ ↦ exists_congr fun b ↦ ?_
  rw [closureExistsPred_def, Classifier.forces_conjHom_iff]
  have ha1 : Limits.prod.lift (p ≫ Limits.prod.lift a s) b ≫
      Limits.prod.lift (Limits.prod.fst ≫ Limits.prod.fst) Limits.prod.snd =
      Limits.prod.lift (p ≫ a) b := by
    apply Limits.prod.hom_ext <;> simp
  have ha2 : Limits.prod.lift (p ≫ Limits.prod.lift a s) b ≫
      Limits.prod.lift Limits.prod.snd (Limits.prod.fst ≫ Limits.prod.snd) =
      Limits.prod.lift b (p ≫ s) := by
    apply Limits.prod.hom_ext <;> simp
  have heq1 : 𝒞.Forces (Limits.prod.lift (p ≫ Limits.prod.lift a s) b)
      (Limits.prod.lift (Limits.prod.fst ≫ Limits.prod.fst) Limits.prod.snd ≫ r.relPred 𝒞) ↔
      r.Factors (Limits.prod.lift (p ≫ a) b) := by
    rw [Classifier.forces_def, ← assoc _ _ (r.relPred 𝒞), ha1, ← Classifier.forces_def,
      Classifier.forces_relPred_iff]
  have heq2 : 𝒞.Forces (Limits.prod.lift (p ≫ Limits.prod.lift a s) b)
      (Limits.prod.lift Limits.prod.snd (Limits.prod.fst ≫ Limits.prod.snd) ≫ P_X.memPred 𝒞) ↔
      𝒞.Forces (Limits.prod.lift b (p ≫ s)) (P_X.memPred 𝒞) := by
    rw [Classifier.forces_def, ← assoc _ _ (P_X.memPred 𝒞), ha2, ← Classifier.forces_def]
  rw [heq1, heq2]

end ClosureRegularSemantics

end OperatorSemantics

/-! ### 3. Validating the (IS4) and (IS5) / MAO-Couple Axioms -/

section ValidatingIS4AndIS5

section MonotonicityAndReflexivity

variable {C : Type u} [Category.{v} C] [HasFiniteLimits C] [HasPowerObjects C]

/-- The internal Alexandrov interior operator `alexandrovInt` is internally monotone on
`P_X.obj`. -/
theorem alexandrovInt_isInternalMonotone (𝒞 : Subobject.Classifier C) {X : C}
    (P_X : PowerObject X) (P_PX : PowerObject P_X.obj) (r : Subobject (Limits.prod X X)) :
    Subobject.IsInternalMonotone (P_X.leRelSubobject 𝒞) (P_X.leRelSubobject 𝒞)
      (alexandrovInt 𝒞 P_X P_PX r) := by
  have _ : HasImages C := hasImagesOfHasPowerObjects
  rw [alexandrovInt_def]
  exact (P_X.downsegment_leRelSubobject_isInternalMonotone 𝒞 P_PX).comp
    (P_X.invImage_isInternalMonotone 𝒞 P_PX (P_X.upsegment r))

/-- The internal Alexandrov closure operator `alexandrovCl` is internally monotone on
`P_X.obj`. -/
theorem alexandrovCl_isInternalMonotone (𝒞 : Subobject.Classifier C) {X : C}
    (P_X : PowerObject X) (P_PX : PowerObject P_X.obj) (P_Ω : PowerObject 𝒞.Ω)
    (r : Subobject (Limits.prod X X)) :
    Subobject.IsInternalMonotone (P_X.leRelSubobject 𝒞) (P_X.leRelSubobject 𝒞)
      (alexandrovCl 𝒞 P_X P_PX P_Ω r) := by
  have _ : Regular C := regularOfHasPowerObjects
  rw [alexandrovCl_def]
  dsimp only
  exact (P_X.existsImage_isInternalMonotone 𝒞 P_PX (P_X.downsegment r)).comp
    (P_X.bigvee_isInternalMonotone 𝒞 P_PX P_Ω)

omit [HasPowerObjects C] in
/-- If `r` is internally reflexive, then `alexandrovInt` satisfies the counit inequality
`int ≤ 1`. -/
theorem alexandrovInt_le_id (𝒞 : Subobject.Classifier C) {X : C} (P_X : PowerObject X)
    (P_PX : PowerObject P_X.obj) {r : Subobject (Limits.prod X X)} (hr : r.IsReflexiveRel) :
    (P_X.leRelSubobject 𝒞).Factors
      (Limits.prod.lift (alexandrovInt 𝒞 P_X P_PX r) (𝟙 P_X.obj)) := by
  rw [PowerObject.leRelSubobject_factors_iff, Classifier.powerObject_le_iff_forces_memPred 𝒞 P_X]
  intro V p a ha
  rw [forces_memPred_alexandrovInt_iff] at ha
  have hrefl : r.Factors (Limits.prod.lift (𝟙 V ≫ a) a) := by
    rw [id_comp]
    exact (Subobject.isReflexiveRel_iff_factors r).mp hr a
  simpa using ha (𝟙 V) a hrefl

/-- Preservation of top `⊤` by `alexandrovInt` (`⊤ ≫ int = ⊤`). -/
theorem alexandrovInt_top (𝒞 : Subobject.Classifier C) {X : C} (P_X : PowerObject X)
    (P_PX : PowerObject P_X.obj) (r : Subobject (Limits.prod X X)) :
    (powerObjectInternalHeytingAlgebra 𝒞 P_X).topMor ≫ alexandrovInt 𝒞 P_X P_PX r =
      (powerObjectInternalHeytingAlgebra 𝒞 P_X).topMor := by
  let H := powerObjectInternalHeytingAlgebra 𝒞 P_X
  change H.topMor ≫ alexandrovInt 𝒞 P_X P_PX r = H.topMor
  have hle_top : H.rel.Factors (Limits.prod.lift (H.topMor ≫ alexandrovInt 𝒞 P_X P_PX r)
      H.topMor) := by
    simpa [Subsingleton.elim (terminal.from (⊤_ C)) (𝟙 (⊤_ C))] using
      H.le_top (H.topMor ≫ alexandrovInt 𝒞 P_X P_PX r)
  apply H.antisymm hle_top
  simp only [H, powerObjectInternalHeytingAlgebra_rel]
  rw [PowerObject.leRelSubobject_factors_iff, Classifier.powerObject_le_iff_forces_memPred 𝒞 P_X]
  intro V p a _
  rw [← assoc p, forces_memPred_alexandrovInt_iff]
  intro U q b _
  have htop : q ≫ p ≫ H.topMor = P_X.topHom 𝒞 U := by
    apply (P_X.relEquiv U).injective
    simp only [H, powerObjectInternalHeytingAlgebra_topMor, ← assoc, P_X.relEquiv_comp,
      P_X.relEquiv_topHom, Subobject.pullback_top]
  rw [htop]
  have hmem : (P_X.relEquiv U (P_X.topHom 𝒞 U)).Factors (Limits.prod.lift b (𝟙 U)) := by
    rw [P_X.relEquiv_topHom]
    exact Subobject.top_factors _
  have heq : Limits.prod.lift b (P_X.topHom 𝒞 U) =
      Limits.prod.lift b (𝟙 U) ≫ Limits.prod.map (𝟙 X) (P_X.topHom 𝒞 U) := by
    apply Limits.prod.hom_ext <;> simp
  rw [Classifier.forces_def, P_X.prod_lift_memPred_eq_trueConst_iff, heq,
    ← Limits.pullback_factors_iff, ← P_X.relEquiv_apply]
  exact hmem

/-- Preservation of binary meets `∧` by `alexandrovInt` (cartesian monoidal comonad). -/
theorem alexandrovInt_meet (𝒞 : Subobject.Classifier C) {X : C} (P_X : PowerObject X)
    (P_PX : PowerObject P_X.obj) (r : Subobject (Limits.prod X X)) :
    (powerObjectInternalHeytingAlgebra 𝒞 P_X).meetMor ≫ alexandrovInt 𝒞 P_X P_PX r =
      Limits.prod.map (alexandrovInt 𝒞 P_X P_PX r) (alexandrovInt 𝒞 P_X P_PX r) ≫
        (powerObjectInternalHeytingAlgebra 𝒞 P_X).meetMor := by
  let H := powerObjectInternalHeytingAlgebra 𝒞 P_X
  let d := alexandrovInt 𝒞 P_X P_PX r
  change H.meetMor ≫ d = Limits.prod.map d d ≫ H.meetMor
  have hm := alexandrovInt_isInternalMonotone 𝒞 P_X P_PX r
  have hmono : ∀ {W : C} {a b : W ⟶ P_X.obj},
      H.rel.Factors (Limits.prod.lift a b) → H.rel.Factors (Limits.prod.lift (a ≫ d) (b ≫ d)) := by
    intro W a b hab
    simp only [H, powerObjectInternalHeytingAlgebra_rel] at hab ⊢
    exact (Subobject.isInternalMonotone_iff_factors (P_X.leRelSubobject 𝒞)
      (P_X.leRelSubobject 𝒞) d).mp hm a b hab
  apply H.antisymm
  · rw [show Limits.prod.map d d ≫ H.meetMor =
        Limits.prod.lift (Limits.prod.fst ≫ d) (Limits.prod.snd ≫ d) ≫ H.meetMor by
      congr 1; apply Limits.prod.hom_ext <;> simp]
    rw [H.le_meet_iff]
    have hL : H.rel.Factors (Limits.prod.lift H.meetMor Limits.prod.fst) := by
      simpa using H.meet_le_left Limits.prod.fst Limits.prod.snd
    have hR : H.rel.Factors (Limits.prod.lift H.meetMor Limits.prod.snd) := by
      simpa using H.meet_le_right Limits.prod.fst Limits.prod.snd
    exact ⟨hmono hL, hmono hR⟩
  · simp only [H, powerObjectInternalHeytingAlgebra_rel]
    rw [PowerObject.leRelSubobject_factors_iff, Classifier.powerObject_le_iff_forces_memPred 𝒞 P_X]
    intro V p x hx
    rw [← assoc p, forces_memPred_alexandrovInt_iff]
    intro U q b hqb
    have hcomp : (q ≫ p) ≫ Limits.prod.map d d ≫ H.meetMor =
        Limits.prod.lift ((q ≫ p) ≫ Limits.prod.fst ≫ d) ((q ≫ p) ≫ Limits.prod.snd ≫ d) ≫
          P_X.conjHom 𝒞 := by
      have hm1 : (q ≫ p) ≫ Limits.prod.map d d =
          Limits.prod.lift ((q ≫ p) ≫ Limits.prod.fst ≫ d) ((q ≫ p) ≫ Limits.prod.snd ≫ d) := by
        apply Limits.prod.hom_ext <;> simp
      rw [← assoc (q ≫ p), hm1]
      simp only [H, powerObjectInternalHeytingAlgebra_meetMor]
    have hx' : 𝒞.Forces (Limits.prod.lift (q ≫ x) ((q ≫ p) ≫ Limits.prod.map d d ≫ H.meetMor))
        (P_X.memPred 𝒞) := by
      have heq : Limits.prod.lift (q ≫ x) ((q ≫ p) ≫ Limits.prod.map d d ≫ H.meetMor) =
          q ≫ Limits.prod.lift x (p ≫ Limits.prod.map d d ≫ H.meetMor) := by
        apply Limits.prod.hom_ext <;> simp
      rw [Classifier.forces_def, heq, assoc, (Classifier.forces_def _ _ _).mp hx, 𝒞.comp_trueConst]
    have hx_sub : (P_X.relEquiv U ((q ≫ p) ≫ Limits.prod.map d d ≫ H.meetMor)).Factors
        (Limits.prod.lift (q ≫ x) (𝟙 U)) := by
      have heq : Limits.prod.lift (q ≫ x) (𝟙 U) ≫
          Limits.prod.map (𝟙 X) ((q ≫ p) ≫ Limits.prod.map d d ≫ H.meetMor) =
          Limits.prod.lift (q ≫ x) ((q ≫ p) ≫ Limits.prod.map d d ≫ H.meetMor) := by
        apply Limits.prod.hom_ext <;> simp
      rw [P_X.relEquiv_apply, Limits.pullback_factors_iff, heq,
        ← P_X.prod_lift_memPred_eq_trueConst_iff 𝒞, ← Classifier.forces_def]
      exact hx'
    rw [hcomp, P_X.relEquiv_prod_lift_conjHom, Subobject.inf_factors] at hx_sub
    have hf1 : 𝒞.Forces (Limits.prod.lift (q ≫ x) (((q ≫ p) ≫ Limits.prod.fst) ≫ d))
        (P_X.memPred 𝒞) := by
      have heq : Limits.prod.lift (q ≫ x) (𝟙 U) ≫
          Limits.prod.map (𝟙 X) ((q ≫ p) ≫ Limits.prod.fst ≫ d) =
          Limits.prod.lift (q ≫ x) (((q ≫ p) ≫ Limits.prod.fst) ≫ d) := by
        apply Limits.prod.hom_ext <;> simp
      rw [Classifier.forces_def, P_X.prod_lift_memPred_eq_trueConst_iff, ← heq,
        ← Limits.pullback_factors_iff, ← P_X.relEquiv_apply]
      simpa [assoc] using hx_sub.1
    have hf2 : 𝒞.Forces (Limits.prod.lift (q ≫ x) (((q ≫ p) ≫ Limits.prod.snd) ≫ d))
        (P_X.memPred 𝒞) := by
      have heq : Limits.prod.lift (q ≫ x) (𝟙 U) ≫
          Limits.prod.map (𝟙 X) ((q ≫ p) ≫ Limits.prod.snd ≫ d) =
          Limits.prod.lift (q ≫ x) (((q ≫ p) ≫ Limits.prod.snd) ≫ d) := by
        apply Limits.prod.hom_ext <;> simp
      rw [Classifier.forces_def, P_X.prod_lift_memPred_eq_trueConst_iff, ← heq,
        ← Limits.pullback_factors_iff, ← P_X.relEquiv_apply]
      simpa [assoc] using hx_sub.2
    rw [forces_memPred_alexandrovInt_iff] at hf1 hf2
    have hb1 := hf1 (𝟙 U) b (by simpa using hqb)
    have hb2 := hf2 (𝟙 U) b (by simpa using hqb)
    have hb1_fac : (P_X.relEquiv U (𝟙 U ≫ (q ≫ p) ≫ Limits.prod.fst)).Factors
        (Limits.prod.lift b (𝟙 U)) := by
      have heq : Limits.prod.lift b (𝟙 U) ≫
          Limits.prod.map (𝟙 X) (𝟙 U ≫ (q ≫ p) ≫ Limits.prod.fst) =
          Limits.prod.lift b (𝟙 U ≫ (q ≫ p) ≫ Limits.prod.fst) := by
        apply Limits.prod.hom_ext <;> simp
      rw [P_X.relEquiv_apply, Limits.pullback_factors_iff, heq,
        ← P_X.prod_lift_memPred_eq_trueConst_iff 𝒞, ← Classifier.forces_def]
      exact hb1
    have hb2_fac : (P_X.relEquiv U (𝟙 U ≫ (q ≫ p) ≫ Limits.prod.snd)).Factors
        (Limits.prod.lift b (𝟙 U)) := by
      have heq : Limits.prod.lift b (𝟙 U) ≫
          Limits.prod.map (𝟙 X) (𝟙 U ≫ (q ≫ p) ≫ Limits.prod.snd) =
          Limits.prod.lift b (𝟙 U ≫ (q ≫ p) ≫ Limits.prod.snd) := by
        apply Limits.prod.hom_ext <;> simp
      rw [P_X.relEquiv_apply, Limits.pullback_factors_iff, heq,
        ← P_X.prod_lift_memPred_eq_trueConst_iff 𝒞, ← Classifier.forces_def]
      exact hb2
    have hconj_eq : (q ≫ p) ≫ H.meetMor =
        Limits.prod.lift (𝟙 U ≫ (q ≫ p) ≫ Limits.prod.fst)
          (𝟙 U ≫ (q ≫ p) ≫ Limits.prod.snd) ≫ P_X.conjHom 𝒞 := by
      simp only [H, powerObjectInternalHeytingAlgebra_meetMor, id_comp, ← assoc]
      congr 1
      apply Limits.prod.hom_ext <;> simp
    have hfin : (P_X.relEquiv U ((q ≫ p) ≫ H.meetMor)).Factors (Limits.prod.lift b (𝟙 U)) := by
      rw [hconj_eq, P_X.relEquiv_prod_lift_conjHom, Subobject.inf_factors]
      exact ⟨hb1_fac, hb2_fac⟩
    have heq : Limits.prod.lift b (𝟙 U) ≫ Limits.prod.map (𝟙 X) ((q ≫ p) ≫ H.meetMor) =
        Limits.prod.lift b ((q ≫ p) ≫ H.meetMor) := by
      apply Limits.prod.hom_ext <;> simp
    rw [P_X.relEquiv_apply, Limits.pullback_factors_iff, heq,
      ← P_X.prod_lift_memPred_eq_trueConst_iff 𝒞, ← Classifier.forces_def] at hfin
    rw [← assoc q p]
    exact hfin

/-- If `r` is internally reflexive, then `alexandrovCl` satisfies the unit inequality `1 ≤ cl`. -/
theorem id_le_alexandrovCl (𝒞 : Subobject.Classifier C) {X : C} (P_X : PowerObject X)
    (P_PX : PowerObject P_X.obj) (P_Ω : PowerObject 𝒞.Ω) {r : Subobject (Limits.prod X X)}
    (hr : r.IsReflexiveRel) :
    (P_X.leRelSubobject 𝒞).Factors
      (Limits.prod.lift (𝟙 P_X.obj) (alexandrovCl 𝒞 P_X P_PX P_Ω r)) := by
  rw [PowerObject.leRelSubobject_factors_iff, Classifier.powerObject_le_iff_forces_memPred 𝒞 P_X]
  intro V p a ha
  rw [forces_memPred_alexandrovCl_iff]
  have hrefl : r.Factors (Limits.prod.lift (𝟙 V ≫ a) a) := by
    rw [id_comp]
    exact (Subobject.isReflexiveRel_iff_factors r).mp hr a
  exact ⟨V, 𝟙 V, inferInstance, a, hrefl, by simpa using ha⟩

/-- If `r` is internally symmetric, then `alexandrovCl` is internally left adjoint to
`alexandrovInt` (`cl ⊣ int`). -/
theorem alexandrovCl_adj_alexandrovInt (𝒞 : Subobject.Classifier C) {X : C}
    (P_X : PowerObject X) (P_PX : PowerObject P_X.obj) (P_Ω : PowerObject 𝒞.Ω)
    {r : Subobject (Limits.prod X X)} (hr : r.IsSymmetricRel) :
    Subobject.IsInternalAdjunction (P_X.leRelSubobject 𝒞) (P_X.leRelSubobject 𝒞)
      (alexandrovCl 𝒞 P_X P_PX P_Ω r) (alexandrovInt 𝒞 P_X P_PX r) := by
  have _ : Regular C := regularOfHasPowerObjects
  have h1 : Subobject.IsInternalAdjunction (P_X.leRelSubobject 𝒞) (P_PX.leRelSubobject 𝒞)
      (P_X.existsImage P_PX (P_X.downsegment r))
      (P_X.invImage P_PX (P_X.downsegment r)) :=
    P_X.isInternalAdjunction_existsImage_invImage 𝒞 P_PX (P_X.downsegment r)
  have h2 : Subobject.IsInternalAdjunction (P_PX.leRelSubobject 𝒞) (P_X.leRelSubobject 𝒞)
      (PowerObject.bigvee 𝒞 P_X P_PX P_Ω) (P_PX.downsegment (P_X.leRelSubobject 𝒞)) :=
    P_X.isInternalAdjunction_bigvee_downsegment 𝒞 P_PX P_Ω
  have hint : alexandrovInt 𝒞 P_X P_PX r =
      P_PX.downsegment (P_X.leRelSubobject 𝒞) ≫ P_X.invImage P_PX (P_X.downsegment r) := by
    rw [alexandrovInt_def, upsegment_eq_downsegment_of_symmetric P_X hr]
  rw [alexandrovCl_def]
  dsimp only
  rw [hint]
  have hp1 := P_X.isPreorderRel_leRelSubobject 𝒞
  have hp2 := P_PX.isPreorderRel_leRelSubobject 𝒞
  rw [Subobject.isInternalAdjunction_iff_factors hp1 hp1]
  intro W a b
  rw [← assoc a (P_X.existsImage P_PX (P_X.downsegment r)),
    ← assoc b (P_PX.downsegment (P_X.leRelSubobject 𝒞))]
  rw [(Subobject.isInternalAdjunction_iff_factors hp2 hp1 _ _).mp h2]
  exact (Subobject.isInternalAdjunction_iff_factors hp1 hp2 _ _).mp h1 a
    (b ≫ P_PX.downsegment (P_X.leRelSubobject 𝒞))

end MonotonicityAndReflexivity

section PreorderAndEquivModels

variable {C : Type u} [Category.{v} C] [HasFiniteLimits C] [HasPowerObjects C] [HasImages C]

omit [HasPowerObjects C] in
/-- If `r` is internally transitive, then `alexandrovInt` satisfies the comultiplication inequality
`int ≤ int ∘ int`. -/
theorem alexandrovInt_le_comp (𝒞 : Subobject.Classifier C) {X : C} (P_X : PowerObject X)
    (P_PX : PowerObject P_X.obj) {r : Subobject (Limits.prod X X)} (ht : r.IsTransitiveRel) :
    (P_X.leRelSubobject 𝒞).Factors
      (Limits.prod.lift (alexandrovInt 𝒞 P_X P_PX r)
        (alexandrovInt 𝒞 P_X P_PX r ≫ alexandrovInt 𝒞 P_X P_PX r)) := by
  rw [PowerObject.leRelSubobject_factors_iff, Classifier.powerObject_le_iff_forces_memPred 𝒞 P_X]
  intro V p a ha
  rw [forces_memPred_alexandrovInt_iff] at ha
  rw [← assoc p, forces_memPred_alexandrovInt_iff]
  intro U q b hqb
  rw [← assoc q, forces_memPred_alexandrovInt_iff]
  intro T t c htc
  have h1 : r.Factors (Limits.prod.lift ((t ≫ q) ≫ a) (t ≫ b)) := by
    have heq : Limits.prod.lift ((t ≫ q) ≫ a) (t ≫ b) =
        t ≫ Limits.prod.lift (q ≫ a) b := by
      apply Limits.prod.hom_ext <;> simp
    rw [heq]
    exact Subobject.factors_of_factors_right t hqb
  have h2 := ht.factors_trans h1 htc
  have hres := ha (t ≫ q) c h2
  simpa [assoc] using hres

/-- If `r` is an internal preorder, then `alexandrovInt` is an internal comonad on `P_X.obj`. -/
theorem alexandrovInt_isInternalComonad (𝒞 : Subobject.Classifier C) {X : C}
    (P_X : PowerObject X) (P_PX : PowerObject P_X.obj) {r : Subobject (Limits.prod X X)}
    (hr : r.IsPreorderRel) :
    Subobject.IsInternalComonad (P_X.leRelSubobject 𝒞) (alexandrovInt 𝒞 P_X P_PX r) :=
  ⟨alexandrovInt_isInternalMonotone 𝒞 P_X P_PX r,
    alexandrovInt_le_id 𝒞 P_X P_PX hr.1,
    alexandrovInt_le_comp 𝒞 P_X P_PX hr.2⟩

/-- If `r` is internally transitive, then `alexandrovCl` satisfies the multiplication inequality
`cl ∘ cl ≤ cl`. -/
theorem alexandrovCl_comp_le (𝒞 : Subobject.Classifier C) {X : C} (P_X : PowerObject X)
    (P_PX : PowerObject P_X.obj) (P_Ω : PowerObject 𝒞.Ω) {r : Subobject (Limits.prod X X)}
    (ht : r.IsTransitiveRel) :
    (P_X.leRelSubobject 𝒞).Factors
      (Limits.prod.lift (alexandrovCl 𝒞 P_X P_PX P_Ω r ≫ alexandrovCl 𝒞 P_X P_PX P_Ω r)
        (alexandrovCl 𝒞 P_X P_PX P_Ω r)) := by
  rw [PowerObject.leRelSubobject_factors_iff, Classifier.powerObject_le_iff_forces_memPred 𝒞 P_X]
  intro V p a ha
  rw [← assoc p, forces_memPred_alexandrovCl_iff] at ha
  obtain ⟨V₁, q₁, hq1, b, hqb, hb⟩ := ha
  rw [← assoc q₁, forces_memPred_alexandrovCl_iff] at hb
  obtain ⟨V₂, q₂, hq2, c, hbc, hc⟩ := hb
  rw [forces_memPred_alexandrovCl_iff]
  have h1 : r.Factors (Limits.prod.lift ((q₂ ≫ q₁) ≫ a) (q₂ ≫ b)) := by
    have heq : Limits.prod.lift ((q₂ ≫ q₁) ≫ a) (q₂ ≫ b) =
        q₂ ≫ Limits.prod.lift (q₁ ≫ a) b := by
      apply Limits.prod.hom_ext <;> simp
    rw [heq]
    exact Subobject.factors_of_factors_right q₂ hqb
  refine ⟨V₂, q₂ ≫ q₁, epi_comp q₂ q₁, c, ht.factors_trans h1 hbc, ?_⟩
  simpa [assoc] using hc

/-- If `r` is an internal preorder, then `alexandrovCl` is an internal monad on `P_X.obj`. -/
theorem alexandrovCl_isInternalMonad (𝒞 : Subobject.Classifier C) {X : C} (P_X : PowerObject X)
    (P_PX : PowerObject P_X.obj) (P_Ω : PowerObject 𝒞.Ω) {r : Subobject (Limits.prod X X)}
    (hr : r.IsPreorderRel) :
    Subobject.IsInternalMonad (P_X.leRelSubobject 𝒞) (alexandrovCl 𝒞 P_X P_PX P_Ω r) :=
  ⟨alexandrovCl_isInternalMonotone 𝒞 P_X P_PX P_Ω r,
    id_le_alexandrovCl 𝒞 P_X P_PX P_Ω hr.1,
    alexandrovCl_comp_le 𝒞 P_X P_PX P_Ω hr.2⟩

/-- If `r` is internally transitive, then `alexandrovCl` satisfies the internal `alexandrovInt`-
strength inequality `int ∧ cl ≤ cl(int ∧ 1)` on `powerObjectInternalHeytingAlgebra 𝒞 P_X`. -/
theorem alexandrovCl_strength (𝒞 : Subobject.Classifier C) {X : C} (P_X : PowerObject X)
    (P_PX : PowerObject P_X.obj) (P_Ω : PowerObject 𝒞.Ω) {r : Subobject (Limits.prod X X)}
    (ht : r.IsTransitiveRel) :
    (powerObjectInternalHeytingAlgebra 𝒞 P_X).rel.Factors
      (Limits.prod.lift
        (Limits.prod.map (alexandrovInt 𝒞 P_X P_PX r) (alexandrovCl 𝒞 P_X P_PX P_Ω r) ≫
          (powerObjectInternalHeytingAlgebra 𝒞 P_X).meetMor)
        (Limits.prod.map (alexandrovInt 𝒞 P_X P_PX r) (𝟙 P_X.obj) ≫
          (powerObjectInternalHeytingAlgebra 𝒞 P_X).meetMor ≫
          alexandrovCl 𝒞 P_X P_PX P_Ω r)) := by
  let H := powerObjectInternalHeytingAlgebra 𝒞 P_X
  let d := alexandrovInt 𝒞 P_X P_PX r
  let t := alexandrovCl 𝒞 P_X P_PX P_Ω r
  change H.rel.Factors
    (Limits.prod.lift (Limits.prod.map d t ≫ H.meetMor)
      (Limits.prod.map d (𝟙 P_X.obj) ≫ H.meetMor ≫ t))
  simp only [H, powerObjectInternalHeytingAlgebra_rel]
  rw [PowerObject.leRelSubobject_factors_iff, Classifier.powerObject_le_iff_forces_memPred 𝒞 P_X]
  intro V p a ha
  have hcomp : p ≫ Limits.prod.map d t ≫ H.meetMor =
      Limits.prod.lift ((p ≫ Limits.prod.fst) ≫ d) ((p ≫ Limits.prod.snd) ≫ t) ≫
        P_X.conjHom 𝒞 := by
    simp only [H, powerObjectInternalHeytingAlgebra_meetMor, ← assoc]
    congr 1
    apply Limits.prod.hom_ext <;> simp
  have ha_sub : (P_X.relEquiv V (p ≫ Limits.prod.map d t ≫ H.meetMor)).Factors
      (Limits.prod.lift a (𝟙 V)) := by
    have heq : Limits.prod.lift a (𝟙 V) ≫
        Limits.prod.map (𝟙 X) (p ≫ Limits.prod.map d t ≫ H.meetMor) =
        Limits.prod.lift a (p ≫ Limits.prod.map d t ≫ H.meetMor) := by
      apply Limits.prod.hom_ext <;> simp
    rw [P_X.relEquiv_apply, Limits.pullback_factors_iff, heq,
      ← P_X.prod_lift_memPred_eq_trueConst_iff 𝒞, ← Classifier.forces_def]
    exact ha
  rw [hcomp, P_X.relEquiv_prod_lift_conjHom, Subobject.inf_factors] at ha_sub
  have ha_d : 𝒞.Forces (Limits.prod.lift a ((p ≫ Limits.prod.fst) ≫ d)) (P_X.memPred 𝒞) := by
    have heq : Limits.prod.lift a (𝟙 V) ≫ Limits.prod.map (𝟙 X) ((p ≫ Limits.prod.fst) ≫ d) =
        Limits.prod.lift a ((p ≫ Limits.prod.fst) ≫ d) := by
      apply Limits.prod.hom_ext <;> simp
    rw [Classifier.forces_def, P_X.prod_lift_memPred_eq_trueConst_iff, ← heq,
      ← Limits.pullback_factors_iff, ← P_X.relEquiv_apply]
    exact ha_sub.1
  have ha_t : 𝒞.Forces (Limits.prod.lift a ((p ≫ Limits.prod.snd) ≫ t)) (P_X.memPred 𝒞) := by
    have heq : Limits.prod.lift a (𝟙 V) ≫ Limits.prod.map (𝟙 X) ((p ≫ Limits.prod.snd) ≫ t) =
        Limits.prod.lift a ((p ≫ Limits.prod.snd) ≫ t) := by
      apply Limits.prod.hom_ext <;> simp
    rw [Classifier.forces_def, P_X.prod_lift_memPred_eq_trueConst_iff, ← heq,
      ← Limits.pullback_factors_iff, ← P_X.relEquiv_apply]
    exact ha_sub.2
  change 𝒞.Forces (Limits.prod.lift a ((p ≫ Limits.prod.snd) ≫ alexandrovCl 𝒞 P_X P_PX P_Ω r))
    (P_X.memPred 𝒞) at ha_t
  rw [forces_memPred_alexandrovCl_iff] at ha_t
  obtain ⟨U, q, hq, b, hqb, hb⟩ := ha_t
  have ha_dd :
      𝒞.Forces (Limits.prod.lift a ((p ≫ Limits.prod.fst) ≫ d ≫ d)) (P_X.memPred 𝒞) := by
    have hcomp_le := alexandrovInt_le_comp 𝒞 P_X P_PX ht
    rw [PowerObject.leRelSubobject_factors_iff,
      Classifier.powerObject_le_iff_forces_memPred 𝒞 P_X] at hcomp_le
    exact hcomp_le (p ≫ Limits.prod.fst) a ha_d
  have ha_dq : 𝒞.Forces (Limits.prod.lift (q ≫ a)
      (((q ≫ p ≫ Limits.prod.fst) ≫ d) ≫ alexandrovInt 𝒞 P_X P_PX r)) (P_X.memPred 𝒞) := by
    have heq : Limits.prod.lift (q ≫ a) (((q ≫ p ≫ Limits.prod.fst) ≫ d) ≫ d) =
        q ≫ Limits.prod.lift a ((p ≫ Limits.prod.fst) ≫ d ≫ d) := by
      apply Limits.prod.hom_ext <;> simp
    rw [Classifier.forces_def]
    change Limits.prod.lift (q ≫ a) (((q ≫ p ≫ Limits.prod.fst) ≫ d) ≫ d) ≫ P_X.memPred 𝒞 =
      𝒞.trueConst U
    rw [heq, assoc, (Classifier.forces_def _ _ _).mp ha_dd, 𝒞.comp_trueConst]
  rw [forces_memPred_alexandrovInt_iff] at ha_dq
  have hb_d : 𝒞.Forces (Limits.prod.lift b (𝟙 U ≫ (q ≫ p ≫ Limits.prod.fst) ≫ d))
      (P_X.memPred 𝒞) :=
    ha_dq (𝟙 U) b (by simpa using hqb)
  rw [id_comp] at hb_d
  have hb_d_fac : (P_X.relEquiv U ((q ≫ p ≫ Limits.prod.fst) ≫ d)).Factors
      (Limits.prod.lift b (𝟙 U)) := by
    have heq : Limits.prod.lift b (𝟙 U) ≫ Limits.prod.map (𝟙 X) ((q ≫ p ≫ Limits.prod.fst) ≫ d) =
        Limits.prod.lift b ((q ≫ p ≫ Limits.prod.fst) ≫ d) := by
      apply Limits.prod.hom_ext <;> simp
    rw [P_X.relEquiv_apply, Limits.pullback_factors_iff, heq,
      ← P_X.prod_lift_memPred_eq_trueConst_iff 𝒞, ← Classifier.forces_def]
    exact hb_d
  have hb_u_fac :
      (P_X.relEquiv U (q ≫ p ≫ Limits.prod.snd)).Factors (Limits.prod.lift b (𝟙 U)) := by
    have heq : Limits.prod.lift b (𝟙 U) ≫ Limits.prod.map (𝟙 X) (q ≫ p ≫ Limits.prod.snd) =
        Limits.prod.lift b (q ≫ p ≫ Limits.prod.snd) := by
      apply Limits.prod.hom_ext <;> simp
    rw [P_X.relEquiv_apply, Limits.pullback_factors_iff, heq,
      ← P_X.prod_lift_memPred_eq_trueConst_iff 𝒞, ← Classifier.forces_def]
    simpa [assoc] using hb
  have hrhs_eq : q ≫ p ≫ Limits.prod.map d (𝟙 P_X.obj) ≫ H.meetMor =
      Limits.prod.lift ((q ≫ p ≫ Limits.prod.fst) ≫ d) (q ≫ p ≫ Limits.prod.snd) ≫
        P_X.conjHom 𝒞 := by
    simp only [H, powerObjectInternalHeytingAlgebra_meetMor, ← assoc p, ← assoc q]
    congr 1
    apply Limits.prod.hom_ext <;> simp
  have hconj_fac : (P_X.relEquiv U (q ≫ p ≫ Limits.prod.map d (𝟙 P_X.obj) ≫ H.meetMor)).Factors
      (Limits.prod.lift b (𝟙 U)) := by
    rw [hrhs_eq, P_X.relEquiv_prod_lift_conjHom, Subobject.inf_factors]
    exact ⟨hb_d_fac, hb_u_fac⟩
  have hconj : 𝒞.Forces
      (Limits.prod.lift b (q ≫ p ≫ Limits.prod.map d (𝟙 P_X.obj) ≫ H.meetMor))
      (P_X.memPred 𝒞) := by
    have heq : Limits.prod.lift b (𝟙 U) ≫
        Limits.prod.map (𝟙 X) (q ≫ p ≫ Limits.prod.map d (𝟙 P_X.obj) ≫ H.meetMor) =
        Limits.prod.lift b (q ≫ p ≫ Limits.prod.map d (𝟙 P_X.obj) ≫ H.meetMor) := by
      apply Limits.prod.hom_ext <;> simp
    rw [Classifier.forces_def, P_X.prod_lift_memPred_eq_trueConst_iff, ← heq,
      ← Limits.pullback_factors_iff, ← P_X.relEquiv_apply]
    exact hconj_fac
  have heq_t : Limits.prod.lift a (p ≫ Limits.prod.map d (𝟙 P_X.obj) ≫ H.meetMor ≫ t) =
      Limits.prod.lift a ((p ≫ Limits.prod.map d (𝟙 P_X.obj) ≫ H.meetMor) ≫
        alexandrovCl 𝒞 P_X P_PX P_Ω r) := by
    simp [t, assoc]
  rw [heq_t, forces_memPred_alexandrovCl_iff]
  exact ⟨U, q, hq, b, hqb, by simpa [assoc] using hconj⟩

/-- If `(X, r)` is an internal preorder in `C`, then `P_X.obj` equipped with `alexandrovInt` and
`alexandrovCl` forms a categorical order model `Is4OrderAlgebra C P_X.obj` of `(IS4)`. -/
@[expose]
noncomputable def alexandrovIs4OrderAlgebra (𝒞 : Subobject.Classifier C) {X : C}
    (P_X : PowerObject X) (P_PX : PowerObject P_X.obj) (P_Ω : PowerObject 𝒞.Ω)
    {r : Subobject (Limits.prod X X)} (hr : r.IsPreorderRel) :
    Is4OrderAlgebra C P_X.obj where
  algebra := powerObjectInternalHeytingAlgebra 𝒞 P_X
  d := alexandrovInt 𝒞 P_X P_PX r
  t := alexandrovCl 𝒞 P_X P_PX P_Ω r
  d_comonad := by
    simpa [powerObjectInternalHeytingAlgebra_rel] using
      alexandrovInt_isInternalComonad 𝒞 P_X P_PX hr
  d_top := alexandrovInt_top 𝒞 P_X P_PX r
  d_meet := alexandrovInt_meet 𝒞 P_X P_PX r
  t_monad := by
    simpa [powerObjectInternalHeytingAlgebra_rel] using
      alexandrovCl_isInternalMonad 𝒞 P_X P_PX P_Ω hr
  t_strength := alexandrovCl_strength 𝒞 P_X P_PX P_Ω hr.2

/-- Soundness of `(IS4)` in `alexandrovIs4OrderAlgebra` for any internal preorder `r`. -/
theorem alexandrovIs4OrderAlgebra_sound (𝒞 : Subobject.Classifier C) {X : C}
    (P_X : PowerObject X) (P_PX : PowerObject P_X.obj) (P_Ω : PowerObject 𝒞.Ω)
    {r : Subobject (Limits.prod X X)} (hr : r.IsPreorderRel) {W : C}
    (v : ℕ → (W ⟶ P_X.obj)) {φ : ModalFormula} (hφ : Is4Derivable φ) :
    (alexandrovIs4OrderAlgebra 𝒞 P_X P_PX P_Ω hr).evalFormula v φ =
      terminal.from W ≫ (powerObjectInternalHeytingAlgebra 𝒞 P_X).topMor :=
  Is4OrderAlgebra.sound (alexandrovIs4OrderAlgebra 𝒞 P_X P_PX P_Ω hr) v hφ

/-- General internal-preorder view `Is4OrderPreorder C P_X.obj` of `alexandrovIs4OrderAlgebra`. -/
@[expose]
noncomputable def alexandrovIs4OrderPreorder (𝒞 : Subobject.Classifier C) {X : C}
    (P_X : PowerObject X) (P_PX : PowerObject P_X.obj) (P_Ω : PowerObject 𝒞.Ω)
    {r : Subobject (Limits.prod X X)} (hr : r.IsPreorderRel) :
    Is4OrderPreorder C P_X.obj :=
  (alexandrovIs4OrderAlgebra 𝒞 P_X P_PX P_Ω hr).toIs4OrderPreorder

/-- Preorder validity of `(IS4)` in `alexandrovIs4OrderPreorder` for any internal preorder `r`. -/
theorem alexandrovIs4OrderPreorder_sound (𝒞 : Subobject.Classifier C) {X : C}
    (P_X : PowerObject X) (P_PX : PowerObject P_X.obj) (P_Ω : PowerObject 𝒞.Ω)
    {r : Subobject (Limits.prod X X)} (hr : r.IsPreorderRel) {W : C}
    (v : ℕ → (W ⟶ P_X.obj)) {φ : ModalFormula} (hφ : Is4Derivable φ) :
    (alexandrovIs4OrderPreorder 𝒞 P_X P_PX P_Ω hr).preorder.rel.Factors
      (Limits.prod.lift
        (terminal.from W ≫ (alexandrovIs4OrderPreorder 𝒞 P_X P_PX P_Ω hr).preorder.topMor)
        ((alexandrovIs4OrderPreorder 𝒞 P_X P_PX P_Ω hr).evalFormula v φ)) :=
  Is4OrderPreorder.sound (alexandrovIs4OrderPreorder 𝒞 P_X P_PX P_Ω hr) v hφ

/-- Idempotence of `alexandrovInt` (`int ∘ int = int`) when `r` is an internal preorder. -/
theorem alexandrovInt_idem (𝒞 : Subobject.Classifier C) {X : C} (P_X : PowerObject X)
    (P_PX : PowerObject P_X.obj) {r : Subobject (Limits.prod X X)} (hr : r.IsPreorderRel) :
    alexandrovInt 𝒞 P_X P_PX r ≫ alexandrovInt 𝒞 P_X P_PX r =
      alexandrovInt 𝒞 P_X P_PX r := by
  let d := alexandrovInt 𝒞 P_X P_PX r
  apply P_X.leRelSubobject_antisymm 𝒞
  · have hm := (Subobject.isInternalMonotone_iff_factors (P_X.leRelSubobject 𝒞)
        (P_X.leRelSubobject 𝒞) d).mp (alexandrovInt_isInternalMonotone 𝒞 P_X P_PX r)
    simpa only [id_comp, d] using hm d (𝟙 P_X.obj) (alexandrovInt_le_id 𝒞 P_X P_PX hr.1)
  · exact alexandrovInt_le_comp 𝒞 P_X P_PX hr.2

/-- Idempotence of `alexandrovCl` (`cl ∘ cl = cl`) when `r` is an internal preorder. -/
theorem alexandrovCl_idem (𝒞 : Subobject.Classifier C) {X : C} (P_X : PowerObject X)
    (P_PX : PowerObject P_X.obj) (P_Ω : PowerObject 𝒞.Ω) {r : Subobject (Limits.prod X X)}
    (hr : r.IsPreorderRel) :
    alexandrovCl 𝒞 P_X P_PX P_Ω r ≫ alexandrovCl 𝒞 P_X P_PX P_Ω r =
      alexandrovCl 𝒞 P_X P_PX P_Ω r := by
  let t := alexandrovCl 𝒞 P_X P_PX P_Ω r
  apply P_X.leRelSubobject_antisymm 𝒞
  · exact alexandrovCl_comp_le 𝒞 P_X P_PX P_Ω hr.2
  · have hm := (Subobject.isInternalMonotone_iff_factors (P_X.leRelSubobject 𝒞)
        (P_X.leRelSubobject 𝒞) t).mp (alexandrovCl_isInternalMonotone 𝒞 P_X P_PX P_Ω r)
    simpa only [id_comp] using hm (𝟙 P_X.obj) t (id_le_alexandrovCl 𝒞 P_X P_PX P_Ω hr.1)

/-- Interaction identity `cl(1 ∧ int) = cl ∧ int` when `r` is an internal equivalence relation. -/
theorem alexandrovCl_meet_alexandrovInt (𝒞 : Subobject.Classifier C) {X : C}
    (P_X : PowerObject X) (P_PX : PowerObject P_X.obj) (P_Ω : PowerObject 𝒞.Ω)
    {r : Subobject (Limits.prod X X)} (hr : r.IsEquivRel) :
    Limits.prod.map (𝟙 P_X.obj) (alexandrovInt 𝒞 P_X P_PX r) ≫
        (powerObjectInternalHeytingAlgebra 𝒞 P_X).meetMor ≫ alexandrovCl 𝒞 P_X P_PX P_Ω r =
      Limits.prod.map (alexandrovCl 𝒞 P_X P_PX P_Ω r) (alexandrovInt 𝒞 P_X P_PX r) ≫
        (powerObjectInternalHeytingAlgebra 𝒞 P_X).meetMor := by
  let H := powerObjectInternalHeytingAlgebra 𝒞 P_X
  let d := alexandrovInt 𝒞 P_X P_PX r
  let t := alexandrovCl 𝒞 P_X P_PX P_Ω r
  change Limits.prod.map (𝟙 P_X.obj) d ≫ H.meetMor ≫ t = Limits.prod.map t d ≫ H.meetMor
  have hadj := alexandrovCl_adj_alexandrovInt 𝒞 P_X P_PX P_Ω hr.2.1
  have ht_mono : ∀ {W : C} {a b : W ⟶ P_X.obj},
      H.rel.Factors (Limits.prod.lift a b) → H.rel.Factors (Limits.prod.lift (a ≫ t) (b ≫ t)) := by
    intro W a b hab
    simp only [H, powerObjectInternalHeytingAlgebra_rel] at hab ⊢
    exact (Subobject.isInternalMonotone_iff_factors (P_X.leRelSubobject 𝒞)
      (P_X.leRelSubobject 𝒞) t).mp (alexandrovCl_isInternalMonotone 𝒞 P_X P_PX P_Ω r) a b hab
  have h1 : Limits.prod.map (𝟙 P_X.obj) d ≫ H.meetMor =
      Limits.prod.lift Limits.prod.fst (Limits.prod.snd ≫ d) ≫ H.meetMor := by
    congr 1; apply Limits.prod.hom_ext <;> simp
  have h2 : Limits.prod.map t d ≫ H.meetMor =
      Limits.prod.lift (Limits.prod.fst ≫ t) (Limits.prod.snd ≫ d) ≫ H.meetMor := by
    congr 1; apply Limits.prod.hom_ext <;> simp
  apply H.antisymm
  · rw [← assoc, h1, h2, H.le_meet_iff]
    let π₁ : Limits.prod P_X.obj P_X.obj ⟶ P_X.obj := Limits.prod.fst
    let π₂ : Limits.prod P_X.obj P_X.obj ⟶ P_X.obj := Limits.prod.snd
    refine ⟨ht_mono (by simpa using H.meet_le_left π₁ (π₂ ≫ d)), ?_⟩
    have hle_d : H.rel.Factors (Limits.prod.lift
        ((Limits.prod.lift π₁ (π₂ ≫ d) ≫ H.meetMor) ≫ t) ((π₂ ≫ d) ≫ t)) :=
      ht_mono (H.meet_le_right π₁ (π₂ ≫ d))
    have hdt : H.rel.Factors (Limits.prod.lift ((π₂ ≫ d) ≫ t) (π₂ ≫ d)) := by
      have hp := P_X.isPreorderRel_leRelSubobject 𝒞
      simp only [H, powerObjectInternalHeytingAlgebra_rel]
      rw [(Subobject.isInternalAdjunction_iff_factors hp hp t d).mp hadj]
      have hidem : (π₂ ≫ d) ≫ d = π₂ ≫ d := by
        rw [assoc, alexandrovInt_idem 𝒞 P_X P_PX hr.toIsPreorderRel]
      rw [hidem]
      exact (Subobject.isReflexiveRel_iff_factors (P_X.leRelSubobject 𝒞)).mp hp.1 _
    exact H.le_trans_factors hle_d hdt
  · have hbraid : Limits.prod.map t d ≫ H.meetMor =
        (Limits.prod.braiding P_X.obj P_X.obj).hom ≫ Limits.prod.map d t ≫ H.meetMor := by
      have hL : Limits.prod.map t d ≫ H.meetMor =
          Limits.prod.lift (Limits.prod.fst ≫ t) (Limits.prod.snd ≫ d) ≫ H.meetMor := by
        congr 1
      have hR : (Limits.prod.braiding P_X.obj P_X.obj).hom ≫ Limits.prod.map d t ≫ H.meetMor =
          Limits.prod.lift (Limits.prod.snd ≫ d) (Limits.prod.fst ≫ t) ≫ H.meetMor := by
        rw [← assoc]; congr 1; apply Limits.prod.hom_ext <;> simp
      rw [hL, hR, H.meet_comm]
    have hbraid2 : Limits.prod.map (𝟙 P_X.obj) d ≫ H.meetMor ≫ t =
        (Limits.prod.braiding P_X.obj P_X.obj).hom ≫
          Limits.prod.map d (𝟙 P_X.obj) ≫ H.meetMor ≫ t := by
      have hL : Limits.prod.map (𝟙 P_X.obj) d ≫ H.meetMor =
          Limits.prod.lift Limits.prod.fst (Limits.prod.snd ≫ d) ≫ H.meetMor := by
        congr 1
      have hR : (Limits.prod.braiding P_X.obj P_X.obj).hom ≫
          Limits.prod.map d (𝟙 P_X.obj) ≫ H.meetMor =
          Limits.prod.lift (Limits.prod.snd ≫ d) Limits.prod.fst ≫ H.meetMor := by
        rw [← assoc]; congr 1; apply Limits.prod.hom_ext <;> simp
      calc Limits.prod.map (𝟙 P_X.obj) d ≫ H.meetMor ≫ t
          = (Limits.prod.map (𝟙 P_X.obj) d ≫ H.meetMor) ≫ t := (assoc _ _ _).symm
        _ = (Limits.prod.lift Limits.prod.fst (Limits.prod.snd ≫ d) ≫ H.meetMor) ≫ t := by
              rw [hL]
        _ = (Limits.prod.lift (Limits.prod.snd ≫ d) Limits.prod.fst ≫ H.meetMor) ≫ t := by
              rw [H.meet_comm]
        _ = ((Limits.prod.braiding P_X.obj P_X.obj).hom ≫
              Limits.prod.map d (𝟙 P_X.obj) ≫ H.meetMor) ≫ t := by
              rw [← hR]
        _ = (Limits.prod.braiding P_X.obj P_X.obj).hom ≫
              Limits.prod.map d (𝟙 P_X.obj) ≫ H.meetMor ≫ t := by
              rw [assoc, assoc]
    rw [hbraid, hbraid2]
    exact H.le_comp (Limits.prod.braiding P_X.obj P_X.obj).hom
      (alexandrovCl_strength 𝒞 P_X P_PX P_Ω hr.2.2)

/-- If `(X, r)` is an internal equivalence relation in `C`, then `P_X.obj` equipped with
`alexandrovInt` and `alexandrovCl` forms an `MaoCouple C P_X.obj` (hence validates `(IS4)` and
`(B)`). -/
@[expose]
noncomputable def alexandrovMaoCouple (𝒞 : Subobject.Classifier C) {X : C} (P_X : PowerObject X)
    (P_PX : PowerObject P_X.obj) (P_Ω : PowerObject 𝒞.Ω) {r : Subobject (Limits.prod X X)}
    (hr : r.IsEquivRel) : MaoCouple C P_X.obj where
  algebra := powerObjectInternalHeytingAlgebra 𝒞 P_X
  d := alexandrovInt 𝒞 P_X P_PX r
  t := alexandrovCl 𝒞 P_X P_PX P_Ω r
  d_comonad := by
    simpa [powerObjectInternalHeytingAlgebra_rel] using
      alexandrovInt_isInternalComonad 𝒞 P_X P_PX hr.toIsPreorderRel
  d_idem := alexandrovInt_idem 𝒞 P_X P_PX hr.toIsPreorderRel
  t_monad := by
    simpa [powerObjectInternalHeytingAlgebra_rel] using
      alexandrovCl_isInternalMonad 𝒞 P_X P_PX P_Ω hr.toIsPreorderRel
  t_idem := alexandrovCl_idem 𝒞 P_X P_PX P_Ω hr.toIsPreorderRel
  adj := by
    simpa [powerObjectInternalHeytingAlgebra_rel] using
      alexandrovCl_adj_alexandrovInt 𝒞 P_X P_PX P_Ω hr.2.1
  t_meet_d := alexandrovCl_meet_alexandrovInt 𝒞 P_X P_PX P_Ω hr

/-- Unfolding `alexandrovMaoCouple` field `algebra`. -/
@[simp]
theorem alexandrovMaoCouple_algebra (𝒞 : Subobject.Classifier C) {X : C} (P_X : PowerObject X)
    (P_PX : PowerObject P_X.obj) (P_Ω : PowerObject 𝒞.Ω) {r : Subobject (Limits.prod X X)}
    (hr : r.IsEquivRel) :
    (alexandrovMaoCouple 𝒞 P_X P_PX P_Ω hr).algebra = powerObjectInternalHeytingAlgebra 𝒞 P_X := by
  rfl

/-- Unfolding `alexandrovMaoCouple` field `d`. -/
@[simp]
theorem alexandrovMaoCouple_d (𝒞 : Subobject.Classifier C) {X : C} (P_X : PowerObject X)
    (P_PX : PowerObject P_X.obj) (P_Ω : PowerObject 𝒞.Ω) {r : Subobject (Limits.prod X X)}
    (hr : r.IsEquivRel) :
    (alexandrovMaoCouple 𝒞 P_X P_PX P_Ω hr).d = alexandrovInt 𝒞 P_X P_PX r := by
  rfl

/-- Unfolding `alexandrovMaoCouple` field `t`. -/
@[simp]
theorem alexandrovMaoCouple_t (𝒞 : Subobject.Classifier C) {X : C} (P_X : PowerObject X)
    (P_PX : PowerObject P_X.obj) (P_Ω : PowerObject 𝒞.Ω) {r : Subobject (Limits.prod X X)}
    (hr : r.IsEquivRel) :
    (alexandrovMaoCouple 𝒞 P_X P_PX P_Ω hr).t = alexandrovCl 𝒞 P_X P_PX P_Ω r := by
  rfl

/-- Every internal equivalence relation `(X, r)` also induces a distributive `(IS4)` order model
validating `(C) : ◇□φ ⊃ □◇φ`. -/
@[expose]
noncomputable def alexandrovIsDistributiveOrderIs4 (𝒞 : Subobject.Classifier C) {X : C}
    (P_X : PowerObject X) (P_PX : PowerObject P_X.obj) (P_Ω : PowerObject 𝒞.Ω)
    {r : Subobject (Limits.prod X X)} (hr : r.IsEquivRel) :
    IsDistributiveOrderIs4 C P_X.obj :=
  (alexandrovMaoCouple 𝒞 P_X P_PX P_Ω hr).toIsDistributiveOrderIs4

end PreorderAndEquivModels

end ValidatingIS4AndIS5

/-! ### 4. Classical Set-Theoretic Agreement (`Type u`) -/

section ClassicalTypesAgreement

/-- In `Type u`, forcing membership in `alexandrovInt` coincides with the classical set-theoretic
Alexandrov interior `setAlexandrovInt`. -/
theorem types_forces_alexandrovInt_iff {X : Type u} (r : Subobject (Limits.prod X X))
    (S : PUnit.{u + 1} ⟶ (Types.classifier.{u}.powerObject X).obj) (x : X) :
    let 𝒞 := Types.classifier.{u}
    let P_X := 𝒞.powerObject X
    let P_PX := 𝒞.powerObject P_X.obj
    𝒞.Forces (Limits.prod.lift (↾fun _ : PUnit.{u + 1} ↦ x)
      (S ≫ alexandrovInt 𝒞 P_X P_PX r)) (P_X.memPred 𝒞) ↔
      x ∈ setAlexandrovInt
        (fun a b : X ↦ r.Factors (Limits.prod.lift (↾fun _ : PUnit.{u + 1} ↦ a)
          (↾fun _ : PUnit.{u + 1} ↦ b)))
        { y : X | 𝒞.Forces (Limits.prod.lift (↾fun _ : PUnit.{u + 1} ↦ y) S) (P_X.memPred 𝒞) } := by
  dsimp only
  rw [forces_memPred_alexandrovInt_iff, mem_setAlexandrovInt_iff]
  constructor
  · intro h y hxy
    exact h (𝟙 PUnit.{u + 1}) (↾fun _ ↦ y) (by simpa using hxy)
  · intro h V p b hrel
    have hV : ∀ v : V, r.Factors (Limits.prod.lift (↾fun _ : PUnit.{u + 1} ↦ x)
        (↾fun _ : PUnit.{u + 1} ↦ b v)) := by
      intro v
      have heq : Limits.prod.lift (↾fun _ : PUnit.{u + 1} ↦ x) (↾fun _ : PUnit.{u + 1} ↦ b v) =
          (↾fun _ : PUnit.{u + 1} ↦ v) ≫
            Limits.prod.lift (p ≫ ↾fun _ : PUnit.{u + 1} ↦ x) b := by
        apply Limits.prod.hom_ext <;>
          · simp only [assoc, Limits.prod.lift_fst, Limits.prod.lift_snd]
            exact ConcreteCategory.ext (TypeCat.Fun.ext (funext fun _ ↦ rfl))
      rw [heq]
      exact Subobject.factors_of_factors_right _ hrel
    rw [Classifier.forces_def]
    refine ConcreteCategory.ext (TypeCat.Fun.ext (funext fun v ↦ ?_))
    have hmem := h (b v) (hV v)
    rw [Set.mem_ofPred_eq, Classifier.forces_def] at hmem
    have heq_mem : Limits.prod.lift (↾fun _ : PUnit.{u + 1} ↦ b v) S =
        (↾fun _ : PUnit.{u + 1} ↦ v) ≫ Limits.prod.lift b (p ≫ S) := by
      apply Limits.prod.hom_ext <;>
        · simp only [assoc, Limits.prod.lift_fst, Limits.prod.lift_snd]
          exact ConcreteCategory.ext (TypeCat.Fun.ext (funext fun _ ↦ rfl))
    rw [heq_mem, assoc] at hmem
    have h1 := ConcreteCategory.congr_hom hmem PUnit.unit
    have h2 : (ConcreteCategory.hom (Types.classifier.{u}.trueConst PUnit.{u + 1})) PUnit.unit =
        (ConcreteCategory.hom (Types.classifier.{u}.trueConst V)) v := by
      rw [← Types.classifier.{u}.comp_trueConst (↾fun _ : PUnit.{u + 1} ↦ v)]
      rfl
    exact h1.trans h2

/-- In `Type u`, forcing membership in `alexandrovCl` coincides with the classical set-theoretic
Alexandrov closure `setAlexandrovCl`. -/
theorem types_forces_alexandrovCl_iff {X : Type u} (r : Subobject (Limits.prod X X))
    (S : PUnit.{u + 1} ⟶ (Types.classifier.{u}.powerObject X).obj) (x : X) :
    let 𝒞 := Types.classifier.{u}
    let P_X := 𝒞.powerObject X
    let P_PX := 𝒞.powerObject P_X.obj
    let P_Ω := 𝒞.powerObject 𝒞.Ω
    𝒞.Forces (Limits.prod.lift (↾fun _ : PUnit.{u + 1} ↦ x)
      (S ≫ alexandrovCl 𝒞 P_X P_PX P_Ω r)) (P_X.memPred 𝒞) ↔
      x ∈ setAlexandrovCl
        (fun a b : X ↦ r.Factors (Limits.prod.lift (↾fun _ : PUnit.{u + 1} ↦ a)
          (↾fun _ : PUnit.{u + 1} ↦ b)))
        { y : X | 𝒞.Forces (Limits.prod.lift (↾fun _ : PUnit.{u + 1} ↦ y) S) (P_X.memPred 𝒞) } := by
  dsimp only
  rw [forces_memPred_alexandrovCl_iff, mem_setAlexandrovCl_iff]
  constructor
  · rintro ⟨V, p, hp, b, hrel, hb⟩
    have hne : Nonempty V := by
      rw [CategoryTheory.epi_iff_surjective] at hp
      obtain ⟨v, _⟩ := hp PUnit.unit
      exact ⟨v⟩
    obtain ⟨v⟩ := hne
    refine ⟨b v, ?_, ?_⟩
    · have heq : Limits.prod.lift (↾fun _ : PUnit.{u + 1} ↦ x) (↾fun _ : PUnit.{u + 1} ↦ b v) =
          (↾fun _ : PUnit.{u + 1} ↦ v) ≫
            Limits.prod.lift (p ≫ ↾fun _ : PUnit.{u + 1} ↦ x) b := by
        apply Limits.prod.hom_ext <;>
          · simp only [assoc, Limits.prod.lift_fst, Limits.prod.lift_snd]
            exact ConcreteCategory.ext (TypeCat.Fun.ext (funext fun _ ↦ rfl))
      rw [heq]
      exact Subobject.factors_of_factors_right _ hrel
    · rw [Set.mem_ofPred_eq, Classifier.forces_def]
      rw [Classifier.forces_def] at hb
      have heq_mem : Limits.prod.lift (↾fun _ : PUnit.{u + 1} ↦ b v) S =
          (↾fun _ : PUnit.{u + 1} ↦ v) ≫ Limits.prod.lift b (p ≫ S) := by
        apply Limits.prod.hom_ext <;>
          · simp only [assoc, Limits.prod.lift_fst, Limits.prod.lift_snd]
            exact ConcreteCategory.ext (TypeCat.Fun.ext (funext fun _ ↦ rfl))
      rw [heq_mem, assoc, hb, Types.classifier.{u}.comp_trueConst]
  · rintro ⟨y, hxy, hy⟩
    rw [Set.mem_ofPred_eq] at hy
    refine ⟨PUnit.{u + 1}, 𝟙 PUnit.{u + 1}, inferInstance, ↾fun _ ↦ y,
      by simpa using hxy, ?_⟩
    simpa only [id_comp] using hy

end ClassicalTypesAgreement

end Papers.arxiv_2410_13078
