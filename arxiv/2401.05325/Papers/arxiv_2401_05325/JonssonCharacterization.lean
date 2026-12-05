module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Hoefnagel, Diana Rodelo,
   "Categorical aspects of congruence distributivity", Theory and Applications of Categories
   (DOI: https://doi.org/10.70930/tac/ugrides5), arXiv:2401.05325 (v1),
   https://arxiv.org/abs/2401.05325v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.CategoryTheory.RegularCategory.InternalRelation.Permutability

import Mathlib.CategoryTheory.Adhesive.Basic

/-!
# Jónsson Categories and Reflexive-Relation Characterization

This module formalizes Subsection 3.1 and Subsection 3.3 of Michael Hoefnagel and Diana Rodelo,
*Categorical aspects of congruence distributivity* (`arXiv:2401.05325v1`), under standard Lean
axioms:

1. Jónsson regular categories of order `n : ℕ` (`IsJonssonCategory`), defined by the equivalence
   relation inclusion `R ⊓ (S ∘ T) ≤ (R ⊓ S, R ⊓ T)_{n+1}`, together with order monotonicity
   `n ≤ k → IsJonssonCategory C n → IsJonssonCategory C k` (`IsJonssonCategory.mono`) and
   normalization of existential order witnesses to `1 ≤ n` (`exists_one_le_isJonssonCategory_iff`).
2. The categorical auxiliary quaternary relation `jonssonQuaternaryRel` (`W ↣ (A ⨯ (A ⨯ A)) ⨯ A`)
   and its regular direct-image ternary relation `jonssonTernaryRel` (`D ↣ A ⨯ (A ⨯ A)`), their
   generalized-element characterizations (`jonssonQuaternaryRel_factors_iff`,
   `jonssonTernaryRel_factors_iff`), and the kernel-pair alternating chain relation on `D`
   (`IsJonssonCategory.relates_altRelComp_jonssonTernaryRel`).
3. Equivalence for every `1 ≤ n` between `IsJonssonCategory C n` and the inequality
   `R ⊓ (S ∘ T) ≤ ((R ⊓ Sᵒᵖ) ∘ (R ⊓ S), (R ⊓ T) ∘ (R ⊓ Tᵒᵖ))_{n+1}` for an internal equivalence
   relation `R` and arbitrary reflexive binary relations `S, T` on `A`
   (`IsJonssonCategory.inf_relComp_le_of_isReflRel`, `isJonssonCategory_iff_reflRel`), proved
   uniformly for all `1 ≤ n` via common regular-epimorphism refinement on `D`.
4. Order-`0` collapse characterization (`isJonssonCategory_zero_iff_top_eq_bot`,
   `isJonssonCategory_zero_iff_forall_eqRel_subsingleton`), unconditional refutation on `Type u`
   for all orders (`not_isJonssonCategory_type`), and non-degenerate inhabitation at orders `1 ≤ n`
   on `(Type u)ᵒᵖ` (`exists_regular_isJonssonCategory_one_not_zero_type_op`).

## Main declarations
- `Papers.arxiv_2401_05325.IsJonssonCategory`,
  `Papers.arxiv_2401_05325.isJonssonCategory_def`,
  `Papers.arxiv_2401_05325.isJonssonCategory_iff`,
  `Papers.arxiv_2401_05325.IsJonssonCategory.inf_relComp_le`: Jónsson regular categories of
  order `n`.
- `Papers.arxiv_2401_05325.IsJonssonCategory.mono`,
  `Papers.arxiv_2401_05325.exists_one_le_isJonssonCategory_iff`: upward monotonicity in the
  Jónsson order `n` and restriction to `1 ≤ n`.
- `Papers.arxiv_2401_05325.tripleMk`, `Papers.arxiv_2401_05325.jonssonQuaternaryRel`,
  `Papers.arxiv_2401_05325.jonssonQuaternaryRel_factors_iff`,
  `Papers.arxiv_2401_05325.jonssonTernaryRel`,
  `Papers.arxiv_2401_05325.jonssonTernaryRel_factors_iff`,
  `Papers.arxiv_2401_05325.IsJonssonCategory.relates_altRelComp_jonssonTernaryRel`: quaternary
  relation `W`, ternary direct-image relation `D`, generalized-element characterizations, and
  kernel-pair chain.
- `Papers.arxiv_2401_05325.IsJonssonCategory.inf_relComp_le_of_isReflRel`,
  `Papers.arxiv_2401_05325.isJonssonCategory_iff_reflRel`: characterization of Jónsson
  categories of order `1 ≤ n` via reflexive binary relations.
- `Papers.arxiv_2401_05325.isJonssonCategory_zero_iff_top_eq_bot`,
  `Papers.arxiv_2401_05325.isJonssonCategory_zero_iff_forall_eqRel_subsingleton`,
  `Papers.arxiv_2401_05325.not_isJonssonCategory_type`,
  `Papers.arxiv_2401_05325.exists_regular_isJonssonCategory_one_not_zero_type_op`: order-`0`
  collapse and non-degenerate separating witnesses.

## Source correspondence
References labels in `main.tex` (`arXiv:2401.05325v1`):
- `\label{definition: Jonsson Category}`, `\label{Jonsson main pp}` ↔
  `IsJonssonCategory`, `isJonssonCategory_def`, `isJonssonCategory_iff`,
  `IsJonssonCategory.inf_relComp_le`
- `\label{corollary: J_n implies J_k}` ↔ `IsJonssonCategory.mono`,
  `exists_one_le_isJonssonCategory_iff`
- `\label{section: proof of main thm}`, `\label{aux}` ↔ `tripleMk`, `jonssonQuaternaryRel`,
  `jonssonQuaternaryRel_factors_iff`, `jonssonTernaryRel`, `jonssonTernaryRel_factors_iff`,
  `jonssonTernaryFst`, `jonssonTernarySnd`, `jonssonTernaryTrd`,
  `IsJonssonCategory.relates_altRelComp_jonssonTernaryRel`
- `\label{theorem: main theorem}`, `\label{Jonsson pp for vars}` ↔
  `IsJonssonCategory.inf_relComp_le_of_isReflRel`, `isJonssonCategory_iff_reflRel`

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2401_05325

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open scoped CategoryTheory.InternalRelation PaperLib.CategoryTheory

universe v u

/-! ### Jónsson categories of order `n` and order monotonicity -/

/-- A regular category `C` is a Jónsson category of order `n` (`n : ℕ`) if for every object `A : C`
and all internal equivalence relations `R, S, T : EqRel A`,
`R.rel ⊓ relComp S.rel T.rel ≤ altRelComp (R ⊓ S).rel (R ⊓ T).rel (n + 1)`. -/
def IsJonssonCategory (C : Type u) [Category.{v} C] [Regular C] (n : ℕ) : Prop :=
  ∀ (A : C) (R S T : EqRel A),
    R.rel ⊓ relComp S.rel T.rel ≤ altRelComp (R ⊓ S).rel (R ⊓ T).rel (n + 1)

/-- Definitional unfolding of `IsJonssonCategory`. -/
lemma isJonssonCategory_def (C : Type u) [Category.{v} C] [Regular C] (n : ℕ) :
    IsJonssonCategory C n =
      ∀ (A : C) (R S T : EqRel A),
        R.rel ⊓ relComp S.rel T.rel ≤ altRelComp (R ⊓ S).rel (R ⊓ T).rel (n + 1) := rfl

/-- Characterization of `IsJonssonCategory C n` via `(n + 1)`-fold alternating relational
composition of `R ⊓ S` and `R ⊓ T`. -/
@[grind =]
lemma isJonssonCategory_iff (C : Type u) [Category.{v} C] [Regular C] (n : ℕ) :
    IsJonssonCategory C n ↔
      ∀ (A : C) (R S T : EqRel A),
        R.rel ⊓ relComp S.rel T.rel ≤ altRelComp (R ⊓ S).rel (R ⊓ T).rel (n + 1) := Iff.rfl

section JonssonBasicAPI
variable {C : Type u} [Category.{v} C] [Regular C]

/-- Applying the defining inclusion of `IsJonssonCategory C n` to equivalence relations
`R, S, T : EqRel A`. -/
lemma IsJonssonCategory.inf_relComp_le {n : ℕ} (hC : IsJonssonCategory C n) {A : C}
    (R S T : EqRel A) :
    R.rel ⊓ relComp S.rel T.rel ≤ altRelComp (R ⊓ S).rel (R ⊓ T).rel (n + 1) :=
  hC A R S T

/-- Upward monotonicity in the Jónsson order: if `n ≤ k` and `C` is a Jónsson category of order
`n`, then `C` is a Jónsson category of order `k`. -/
theorem IsJonssonCategory.mono {n k : ℕ} (hnk : n ≤ k) (hC : IsJonssonCategory C n) :
    IsJonssonCategory C k :=
  fun A R S T ↦ (hC A R S T).trans
    (altRelComp_mono_nat (Nat.succ_le_succ hnk) (R ⊓ S).isRefl (R ⊓ T).isRefl)

/-- A regular category is a Jónsson category of some natural-number order `n` if and only if it is
a Jónsson category of some positive order `1 ≤ n`. -/
theorem exists_one_le_isJonssonCategory_iff :
    (∃ n : ℕ, IsJonssonCategory C n) ↔ ∃ n : ℕ, 1 ≤ n ∧ IsJonssonCategory C n :=
  ⟨fun ⟨n, hn⟩ ↦ ⟨max n 1, le_max_right n 1, hn.mono (le_max_left n 1)⟩,
    fun ⟨n, _, hn⟩ ↦ ⟨n, hn⟩⟩

end JonssonBasicAPI

/-! ### Auxiliary quaternary and ternary relations for the reflexive-relation characterization -/

section AuxiliaryRelations
variable {C : Type u} [Category.{v} C] [Regular C]

/-- Canonical morphism `B ⟶ A ⨯ (A ⨯ A)` pairing three generalized elements `x, y, z : B ⟶ A` as
`Limits.prod.lift x (Limits.prod.lift y z)`. -/
noncomputable def tripleMk {A B : C} (x y z : B ⟶ A) : B ⟶ A ⨯ (A ⨯ A) :=
  Limits.prod.lift x (Limits.prod.lift y z)

/-- Definitional unfolding of `tripleMk`. -/
lemma tripleMk_def {A B : C} (x y z : B ⟶ A) :
    tripleMk x y z = Limits.prod.lift x (Limits.prod.lift y z) := rfl

@[reassoc (attr := simp), grind =]
lemma tripleMk_fst {A B : C} (x y z : B ⟶ A) :
    tripleMk x y z ≫ Limits.prod.fst = x :=
  Limits.prod.lift_fst _ _

@[reassoc (attr := simp), grind =]
lemma tripleMk_snd {A B : C} (x y z : B ⟶ A) :
    tripleMk x y z ≫ Limits.prod.snd = Limits.prod.lift y z :=
  Limits.prod.lift_snd _ _

@[simp, grind =]
lemma comp_tripleMk {A B E : C} (f : E ⟶ B) (x y z : B ⟶ A) :
    f ≫ tripleMk x y z = tripleMk (f ≫ x) (f ≫ y) (f ≫ z) := by
  simp [tripleMk_def]

/-- Auxiliary quaternary relation `W ↣ (A ⨯ (A ⨯ A)) ⨯ A` associated to an internal equivalence
relation `R : EqRel A` and binary relations `S, T : Subobject (A ⨯ A)`, cut out as the meet of the
pullbacks imposing `(x, z) ∈ R`, `(y, w) ∈ R`, `(x, w) ∈ S`, and `(w, z) ∈ T` on generalized
elements `(tripleMk x y z, w)`. -/
noncomputable def jonssonQuaternaryRel {A : C} (R : EqRel A) (S T : Subobject (A ⨯ A)) :
    Subobject ((A ⨯ (A ⨯ A)) ⨯ A) :=
  let p₁₂₃ : (A ⨯ (A ⨯ A)) ⨯ A ⟶ A ⨯ (A ⨯ A) := Limits.prod.fst
  let p₄ : (A ⨯ (A ⨯ A)) ⨯ A ⟶ A := Limits.prod.snd
  let π₁ : A ⨯ (A ⨯ A) ⟶ A := Limits.prod.fst
  let π₂ : A ⨯ (A ⨯ A) ⟶ A := Limits.prod.snd ≫ Limits.prod.fst
  let π₃ : A ⨯ (A ⨯ A) ⟶ A := Limits.prod.snd ≫ Limits.prod.snd
  (Subobject.pullback (Limits.prod.lift (p₁₂₃ ≫ π₁) (p₁₂₃ ≫ π₃))).obj R.rel ⊓
    (Subobject.pullback (Limits.prod.lift (p₁₂₃ ≫ π₂) p₄)).obj R.rel ⊓
    (Subobject.pullback (Limits.prod.lift (p₁₂₃ ≫ π₁) p₄)).obj S ⊓
    (Subobject.pullback (Limits.prod.lift p₄ (p₁₂₃ ≫ π₃))).obj T

/-- Definitional unfolding of `jonssonQuaternaryRel`. -/
lemma jonssonQuaternaryRel_def {A : C} (R : EqRel A) (S T : Subobject (A ⨯ A)) :
    jonssonQuaternaryRel R S T =
      (Subobject.pullback (Limits.prod.lift
          ((Limits.prod.fst : (A ⨯ (A ⨯ A)) ⨯ A ⟶ A ⨯ (A ⨯ A)) ≫ Limits.prod.fst)
          ((Limits.prod.fst : (A ⨯ (A ⨯ A)) ⨯ A ⟶ A ⨯ (A ⨯ A)) ≫
            Limits.prod.snd ≫ Limits.prod.snd))).obj R.rel ⊓
        (Subobject.pullback (Limits.prod.lift
          ((Limits.prod.fst : (A ⨯ (A ⨯ A)) ⨯ A ⟶ A ⨯ (A ⨯ A)) ≫
            Limits.prod.snd ≫ Limits.prod.fst)
          Limits.prod.snd)).obj R.rel ⊓
        (Subobject.pullback (Limits.prod.lift
          ((Limits.prod.fst : (A ⨯ (A ⨯ A)) ⨯ A ⟶ A ⨯ (A ⨯ A)) ≫ Limits.prod.fst)
          Limits.prod.snd)).obj S ⊓
        (Subobject.pullback (Limits.prod.lift
          Limits.prod.snd
          ((Limits.prod.fst : (A ⨯ (A ⨯ A)) ⨯ A ⟶ A ⨯ (A ⨯ A)) ≫
            Limits.prod.snd ≫ Limits.prod.snd))).obj T := rfl

/-- Generalized-element characterization of `jonssonQuaternaryRel R S T`: a 4-tuple
`Limits.prod.lift (tripleMk x y z) w : B ⟶ (A ⨯ (A ⨯ A)) ⨯ A` factors through
`jonssonQuaternaryRel R S T` if and only if `Relates R.rel x z`, `Relates R.rel y w`,
`Relates S x w`, and `Relates T w z`. -/
@[simp, grind =]
theorem jonssonQuaternaryRel_factors_iff {A B : C} (R : EqRel A) (S T : Subobject (A ⨯ A))
    (x y z w : B ⟶ A) :
    (jonssonQuaternaryRel R S T).Factors (Limits.prod.lift (tripleMk x y z) w) ↔
      Relates R.rel x z ∧ Relates R.rel y w ∧ Relates S x w ∧ Relates T w z := by
  rw [jonssonQuaternaryRel_def, Subobject.inf_factors, Subobject.inf_factors, Subobject.inf_factors,
    Limits.pullback_factors_iff, Limits.pullback_factors_iff, Limits.pullback_factors_iff,
    Limits.pullback_factors_iff]
  have h₁ : Limits.prod.lift (tripleMk x y z) w ≫
      Limits.prod.lift (Limits.prod.fst ≫ Limits.prod.fst)
        (Limits.prod.fst ≫ Limits.prod.snd ≫ Limits.prod.snd) =
      Limits.prod.lift x z := by ext <;> simp
  have h₂ : Limits.prod.lift (tripleMk x y z) w ≫
      Limits.prod.lift (Limits.prod.fst ≫ Limits.prod.snd ≫ Limits.prod.fst) Limits.prod.snd =
      Limits.prod.lift y w := by ext <;> simp
  have h₃ : Limits.prod.lift (tripleMk x y z) w ≫
      Limits.prod.lift (Limits.prod.fst ≫ Limits.prod.fst) Limits.prod.snd =
      Limits.prod.lift x w := by ext <;> simp
  have h₄ : Limits.prod.lift (tripleMk x y z) w ≫
      Limits.prod.lift Limits.prod.snd
        (Limits.prod.fst ≫ Limits.prod.snd ≫ Limits.prod.snd) =
      Limits.prod.lift w z := by ext <;> simp
  rw [h₁, h₂, h₃, h₄, ← relates_iff, ← relates_iff, ← relates_iff, ← relates_iff,
    and_assoc, and_assoc]

/-- Auxiliary ternary relation `D ↣ A ⨯ (A ⨯ A)` defined as the regular direct image of
`jonssonQuaternaryRel R S T` along `Limits.prod.fst : (A ⨯ (A ⨯ A)) ⨯ A ⟶ A ⨯ (A ⨯ A)`. -/
noncomputable def jonssonTernaryRel {A : C} (R : EqRel A) (S T : Subobject (A ⨯ A)) :
    Subobject (A ⨯ (A ⨯ A)) :=
  (Subobject.«exists» (Limits.prod.fst : (A ⨯ (A ⨯ A)) ⨯ A ⟶ A ⨯ (A ⨯ A))).obj
    (jonssonQuaternaryRel R S T)

/-- Definitional unfolding of `jonssonTernaryRel`. -/
lemma jonssonTernaryRel_def {A : C} (R : EqRel A) (S T : Subobject (A ⨯ A)) :
    jonssonTernaryRel R S T =
      (Subobject.«exists» (Limits.prod.fst : (A ⨯ (A ⨯ A)) ⨯ A ⟶ A ⨯ (A ⨯ A))).obj
        (jonssonQuaternaryRel R S T) := rfl

/-- Generalized-element characterization of `jonssonTernaryRel R S T`: for `x, y, z : B ⟶ A`,
`tripleMk x y z` factors through `jonssonTernaryRel R S T` if and only if `Relates R.rel x z` and
there exist a regular epimorphism `u : E ⟶ B` and a morphism `v : E ⟶ A` satisfying
`Relates R.rel (u ≫ y) v`, `Relates S (u ≫ x) v`, and `Relates T v (u ≫ z)`. -/
theorem jonssonTernaryRel_factors_iff {A B : C} (R : EqRel A) (S T : Subobject (A ⨯ A))
    (x y z : B ⟶ A) :
    (jonssonTernaryRel R S T).Factors (tripleMk x y z) ↔
      Relates R.rel x z ∧
        ∃ (E : C) (u : E ⟶ B) (_ : IsRegularEpi u) (v : E ⟶ A),
          Relates R.rel (u ≫ y) v ∧ Relates S (u ≫ x) v ∧ Relates T v (u ≫ z) := by
  rw [jonssonTernaryRel_def, Regular.exists_factors_iff]
  refine ⟨fun ⟨E, u, hu, g, hgW, hgfst⟩ ↦ ?_, fun ⟨hRxz, E, u, hu, v, hRyv, hSxv, hTvz⟩ ↦ ?_⟩
  · have : IsRegularEpi u := hu
    let v : E ⟶ A := g ≫ Limits.prod.snd
    have hg : g = Limits.prod.lift (tripleMk (u ≫ x) (u ≫ y) (u ≫ z)) v := by
      refine Limits.prod.hom_ext ?_ (by simp [v])
      rw [Limits.prod.lift_fst, hgfst, comp_tripleMk]
    rw [hg, jonssonQuaternaryRel_factors_iff] at hgW
    obtain ⟨hRxz, hRyv, hSxv, hTvz⟩ := hgW
    exact ⟨(relates_comp_iff_of_isRegularEpi R.rel u x z).mp hRxz, E, u, hu, v, hRyv, hSxv, hTvz⟩
  · refine ⟨E, u, hu, Limits.prod.lift (tripleMk (u ≫ x) (u ≫ y) (u ≫ z)) v, ?_, ?_⟩
    · rw [jonssonQuaternaryRel_factors_iff]; exact ⟨hRxz.precomp u, hRyv, hSxv, hTvz⟩
    · rw [Limits.prod.lift_fst, comp_tripleMk]

/-- First coordinate projection `(jonssonTernaryRel R S T : C) ⟶ A`. -/
noncomputable def jonssonTernaryFst {A : C} (R : EqRel A) (S T : Subobject (A ⨯ A)) :
    (jonssonTernaryRel R S T : C) ⟶ A :=
  (jonssonTernaryRel R S T).arrow ≫ Limits.prod.fst

/-- Definitional unfolding of `jonssonTernaryFst`. -/
lemma jonssonTernaryFst_def {A : C} (R : EqRel A) (S T : Subobject (A ⨯ A)) :
    jonssonTernaryFst R S T = (jonssonTernaryRel R S T).arrow ≫ Limits.prod.fst := rfl

/-- Second coordinate projection `(jonssonTernaryRel R S T : C) ⟶ A`. -/
noncomputable def jonssonTernarySnd {A : C} (R : EqRel A) (S T : Subobject (A ⨯ A)) :
    (jonssonTernaryRel R S T : C) ⟶ A :=
  (jonssonTernaryRel R S T).arrow ≫ Limits.prod.snd ≫ Limits.prod.fst

/-- Definitional unfolding of `jonssonTernarySnd`. -/
lemma jonssonTernarySnd_def {A : C} (R : EqRel A) (S T : Subobject (A ⨯ A)) :
    jonssonTernarySnd R S T =
      (jonssonTernaryRel R S T).arrow ≫ Limits.prod.snd ≫ Limits.prod.fst := rfl

/-- Third coordinate projection `(jonssonTernaryRel R S T : C) ⟶ A`. -/
noncomputable def jonssonTernaryTrd {A : C} (R : EqRel A) (S T : Subobject (A ⨯ A)) :
    (jonssonTernaryRel R S T : C) ⟶ A :=
  (jonssonTernaryRel R S T).arrow ≫ Limits.prod.snd ≫ Limits.prod.snd

/-- Definitional unfolding of `jonssonTernaryTrd`. -/
lemma jonssonTernaryTrd_def {A : C} (R : EqRel A) (S T : Subobject (A ⨯ A)) :
    jonssonTernaryTrd R S T =
      (jonssonTernaryRel R S T).arrow ≫ Limits.prod.snd ≫ Limits.prod.snd := rfl

@[reassoc (attr := simp), grind =]
lemma factorThru_jonssonTernaryFst {A B : C} (R : EqRel A) (S T : Subobject (A ⨯ A))
    (x y z : B ⟶ A) (h : (jonssonTernaryRel R S T).Factors (tripleMk x y z)) :
    (jonssonTernaryRel R S T).factorThru (tripleMk x y z) h ≫ jonssonTernaryFst R S T = x := by
  rw [jonssonTernaryFst_def, ← assoc, Subobject.factorThru_arrow, tripleMk_fst]

@[reassoc (attr := simp), grind =]
lemma factorThru_jonssonTernarySnd {A B : C} (R : EqRel A) (S T : Subobject (A ⨯ A))
    (x y z : B ⟶ A) (h : (jonssonTernaryRel R S T).Factors (tripleMk x y z)) :
    (jonssonTernaryRel R S T).factorThru (tripleMk x y z) h ≫ jonssonTernarySnd R S T = y := by
  rw [jonssonTernarySnd_def, ← assoc, Subobject.factorThru_arrow, tripleMk_snd_assoc,
    Limits.prod.lift_fst]

@[reassoc (attr := simp), grind =]
lemma factorThru_jonssonTernaryTrd {A B : C} (R : EqRel A) (S T : Subobject (A ⨯ A))
    (x y z : B ⟶ A) (h : (jonssonTernaryRel R S T).Factors (tripleMk x y z)) :
    (jonssonTernaryRel R S T).factorThru (tripleMk x y z) h ≫ jonssonTernaryTrd R S T = z := by
  rw [jonssonTernaryTrd_def, ← assoc, Subobject.factorThru_arrow, tripleMk_snd_assoc,
    Limits.prod.lift_snd]

/-- Same-stage witness constructor for `jonssonTernaryRel R S T`: if `v : B ⟶ A` witnesses
`Relates R.rel x z`, `Relates R.rel y v`, `Relates S x v`, and `Relates T v z` over `B`, then
`tripleMk x y z` factors through `jonssonTernaryRel R S T`. -/
lemma jonssonTernaryRel_factors_of_relates {A B : C} {R : EqRel A} {S T : Subobject (A ⨯ A)}
    {x y z v : B ⟶ A} (hRxz : Relates R.rel x z) (hRyv : Relates R.rel y v)
    (hSxv : Relates S x v) (hTvz : Relates T v z) :
    (jonssonTernaryRel R S T).Factors (tripleMk x y z) :=
  (jonssonTernaryRel_factors_iff R S T x y z).mpr
    ⟨hRxz, B, 𝟙 B, inferInstance, v,
      by simpa only [id_comp] using hRyv,
      by simpa only [id_comp] using hSxv,
      by simpa only [id_comp] using hTvz⟩

/-- When `S` and `T` are reflexive on `A`, every diagonal triple `tripleMk a a a` factors through
`jonssonTernaryRel R S T`. -/
lemma jonssonTernaryRel_factors_diag {A B : C} (R : EqRel A) {S T : Subobject (A ⨯ A)}
    (hS : IsReflRel S) (hT : IsReflRel T) (a : B ⟶ A) :
    (jonssonTernaryRel R S T).Factors (tripleMk a a a) :=
  jonssonTernaryRel_factors_of_relates (R.isRefl a) (R.isRefl a) (hS a) (hT a)

/-- When `S` and `T` are reflexive on `A` and `Relates R.rel a c`, the triple `tripleMk c a c`
factors through `jonssonTernaryRel R S T`. -/
lemma jonssonTernaryRel_factors_right_diag {A B : C} {R : EqRel A} {S T : Subobject (A ⨯ A)}
    (hS : IsReflRel S) (hT : IsReflRel T) {a c : B ⟶ A} (hRac : Relates R.rel a c) :
    (jonssonTernaryRel R S T).Factors (tripleMk c a c) :=
  jonssonTernaryRel_factors_of_relates (R.isRefl c) hRac (hS c) (hT c)

private lemma jonssonTernaryRel_factors_comp_projections {A B : C} (R : EqRel A)
    (S T : Subobject (A ⨯ A)) (w : B ⟶ (jonssonTernaryRel R S T : C)) :
    (jonssonTernaryRel R S T).Factors
      (tripleMk (w ≫ jonssonTernaryFst R S T)
        (w ≫ jonssonTernarySnd R S T)
        (w ≫ jonssonTernaryTrd R S T)) := by
  have heq : tripleMk (w ≫ jonssonTernaryFst R S T) (w ≫ jonssonTernarySnd R S T)
      (w ≫ jonssonTernaryTrd R S T) = w ≫ (jonssonTernaryRel R S T).arrow := by
    ext <;> simp [tripleMk_def, jonssonTernaryFst_def, jonssonTernarySnd_def,
      jonssonTernaryTrd_def]
  rw [heq]; exact Subobject.factors_comp_arrow w

/-- Kernel-pair alternating chain relation on `(jonssonTernaryRel R S T : C)` in a Jónsson category
of order `n`: if `S, T` are reflexive binary relations on `A` and `a, b, c : E ⟶ A` satisfy
`Relates R.rel a c`, `Relates S a b`, and `Relates T b c`, then the induced morphisms factoring
`tripleMk a a a` and `tripleMk c a c` through `jonssonTernaryRel R S T` are related by
`altRelComp (kerPair d₂ ⊓ kerPair d₁).rel (kerPair d₂ ⊓ kerPair d₃).rel (n + 1)`. -/
theorem IsJonssonCategory.relates_altRelComp_jonssonTernaryRel {n : ℕ}
    (hC : IsJonssonCategory C n) {A E : C} {R : EqRel A} {S T : Subobject (A ⨯ A)}
    (hS : IsReflRel S) (hT : IsReflRel T) {a b c : E ⟶ A}
    (hRac : Relates R.rel a c) (hSab : Relates S a b) (hTbc : Relates T b c) :
    Relates
      (altRelComp
        (EqRel.kerPair (jonssonTernarySnd R S T) ⊓ EqRel.kerPair (jonssonTernaryFst R S T)).rel
        (EqRel.kerPair (jonssonTernarySnd R S T) ⊓ EqRel.kerPair (jonssonTernaryTrd R S T)).rel
        (n + 1))
      ((jonssonTernaryRel R S T).factorThru (tripleMk a a a)
        (jonssonTernaryRel_factors_diag R hS hT a))
      ((jonssonTernaryRel R S T).factorThru (tripleMk c a c)
        (jonssonTernaryRel_factors_right_diag hS hT hRac)) := by
  let D := jonssonTernaryRel R S T
  let d₁ := jonssonTernaryFst R S T
  let d₂ := jonssonTernarySnd R S T
  let d₃ := jonssonTernaryTrd R S T
  let D₁ := EqRel.kerPair d₁; let D₂ := EqRel.kerPair d₂; let D₃ := EqRel.kerPair d₃
  let p₀ := D.factorThru (tripleMk a a a) (jonssonTernaryRel_factors_diag R hS hT a)
  let q₀ := D.factorThru (tripleMk a b c)
    (jonssonTernaryRel_factors_of_relates hRac (R.isRefl b) hSab hTbc)
  let p₁ := D.factorThru (tripleMk c a c) (jonssonTernaryRel_factors_right_diag hS hT hRac)
  have hD₂ : Relates D₂.rel p₀ p₁ := by simp [D, D₂, p₀, p₁, d₂]
  have hD₁ : Relates D₁.rel p₀ q₀ := by simp [D, D₁, p₀, q₀, d₁]
  have hD₃ : Relates D₃.rel q₀ p₁ := by simp [D, D₃, q₀, p₁, d₃]
  exact ((inf_relates D₂.rel (relComp D₁.rel D₃.rel) p₀ p₁).mpr
    ⟨hD₂, hD₁.relComp hD₃⟩).of_le (hC (D : C) D₂ D₁ D₃)

end AuxiliaryRelations

/-! ### Reflexive-relation characterization of Jónsson categories -/

section MainCharacterization
variable {C : Type u} [Category.{v} C] [Regular C]

private lemma relates_altRelComp_reflRel_of_witnessChain {n : ℕ} (hn : 1 ≤ n)
    {A E₃ : C} (R : EqRel A) {S T : Subobject (A ⨯ A)} (hS : IsReflRel S) (hT : IsReflRel T)
    {a₃ c₃ : E₃ ⟶ A} {x z : Fin (n + 2) → (E₃ ⟶ A)} {d : Fin n → (E₃ ⟶ A)}
    (hx0 : x 0 = a₃) (hxn : x (Fin.last (n + 1)) = c₃) (hzn : z (Fin.last (n + 1)) = c₃)
    (hx_even : ∀ {k : Fin (n + 1)}, Even k.val → x k.castSucc = x k.succ)
    (hz_odd : ∀ {k : Fin (n + 1)}, Odd k.val → z k.castSucc = z k.succ)
    (hR_a_c : Relates R.rel a₃ c₃)
    (hR_x_z : ∀ m : Fin n, Relates R.rel (x ⟨m.val + 1, by omega⟩) (z ⟨m.val + 1, by omega⟩))
    (hR_a_d : ∀ m : Fin n, Relates R.rel a₃ (d m))
    (hS_x_d : ∀ m : Fin n, Relates S (x ⟨m.val + 1, by omega⟩) (d m))
    (hT_d_z : ∀ m : Fin n, Relates T (d m) (z ⟨m.val + 1, by omega⟩)) :
    Relates
      (altRelComp (relComp (R.rel ⊓ opRel S) (R.rel ⊓ S))
        (relComp (R.rel ⊓ T) (R.rel ⊓ opRel T)) (n + 1))
      a₃ c₃ := by
  let idx (m : Fin n) : Fin (n + 2) := ⟨m.val + 1, by omega⟩
  have hx1 : x ⟨1, by omega⟩ = a₃ := (hx_even (k := ⟨0, by omega⟩) Even.zero).symm.trans hx0
  have hR_axz : ∀ (r : ℕ) (hr : r < n),
      Relates R.rel a₃ (x ⟨r + 1, by omega⟩) ∧ Relates R.rel a₃ (z ⟨r + 1, by omega⟩) := by
    intro r; induction r with
    | zero =>
        intro hr
        have hax : Relates R.rel a₃ (x ⟨1, by omega⟩) := hx1 ▸ R.isRefl a₃
        exact ⟨hax, R.isTrans.trans hax (hR_x_z ⟨0, hr⟩)⟩
    | succ r ih =>
        intro hr1
        obtain ⟨ihx, ihz⟩ := ih (by omega)
        let k : Fin (n + 1) := ⟨r + 1, by omega⟩
        rcases Nat.even_or_odd (r + 1) with hpar | hpar
        · have hax' : Relates R.rel a₃ (x ⟨r + 2, by omega⟩) := hx_even (k := k) hpar ▸ ihx
          exact ⟨hax', R.isTrans.trans hax' (hR_x_z ⟨r + 1, hr1⟩)⟩
        · have haz' : Relates R.rel a₃ (z ⟨r + 2, by omega⟩) := hz_odd (k := k) hpar ▸ ihz
          exact ⟨R.isTrans.trans haz' (R.isSymm.symm (hR_x_z ⟨r + 1, hr1⟩)), haz'⟩
  have hR_pair {u₁ u₂ : E₃ ⟶ A} (hu₁ : Relates R.rel a₃ u₁) (hu₂ : Relates R.rel a₃ u₂) :
      Relates R.rel u₁ u₂ :=
    R.isTrans.trans (R.isSymm.symm hu₁) hu₂
  let U : Subobject (A ⨯ A) := relComp (R.rel ⊓ opRel S) (R.rel ⊓ S)
  let V : Subobject (A ⨯ A) := relComp (R.rel ⊓ T) (R.rel ⊓ opRel T)
  let v : Fin (n + 2) → (E₃ ⟶ A) := fun j ↦
    if h0 : j.val = 0 then a₃ else if hn1 : j.val = n + 1 then c₃ else d ⟨j.val - 1, by omega⟩
  have hvStep (k : Fin (n + 1)) :
      if Even k.val then Relates U (v k.castSucc) (v k.succ)
      else Relates V (v k.castSucc) (v k.succ) := by
    by_cases hk0 : k.val = 0
    · have hk_even : Even k.val := hk0 ▸ Even.zero
      have hc0 : k.castSucc.val = 0 := by simpa using hk0
      have hvc : v k.castSucc = a₃ := by simp only [v, hc0, ↓reduceDIte]
      have hvs : v k.succ = d ⟨0, hn⟩ := by
        have hs0 : k.succ.val ≠ 0 := by simp [hk0]
        have hsn : k.succ.val ≠ n + 1 := by simp only [Fin.val_succ, hk0]; omega
        simp only [v, hs0, hsn, ↓reduceDIte]; congr 1; ext; simp [hk0]
      simp only [hk_even, ↓reduceIte, hvc, hvs]
      exact Relates.relComp
        ((inf_relates R.rel (opRel S) a₃ a₃).mpr
          ⟨R.isRefl a₃, (relates_opRel_iff S a₃ a₃).mpr (hS a₃)⟩)
        ((inf_relates R.rel S a₃ (d ⟨0, hn⟩)).mpr ⟨hR_a_d ⟨0, hn⟩, hx1 ▸ hS_x_d ⟨0, hn⟩⟩)
    · by_cases hklt : k.val < n
      · let m₀ : Fin n := ⟨k.val - 1, by omega⟩
        let m₁ : Fin n := ⟨k.val, hklt⟩
        have hvc : v k.castSucc = d m₀ := by
          have hc0 : k.castSucc.val ≠ 0 := by simpa using hk0
          have hcn : k.castSucc.val ≠ n + 1 := by simp only [Fin.val_castSucc]; omega
          simp only [v, hc0, hcn, ↓reduceDIte]; rfl
        have hvs : v k.succ = d m₁ := by
          have hs0 : k.succ.val ≠ 0 := by simp
          have hsn : k.succ.val ≠ n + 1 := by simp only [Fin.val_succ]; omega
          simp only [v, hs0, hsn, ↓reduceDIte]; rfl
        have hidx₀ : idx m₀ = k.castSucc := Fin.ext (by dsimp [idx, m₀]; omega)
        have hidx₁ : idx m₁ = k.succ := rfl
        split_ifs with hpar
        · rw [hvc, hvs]
          have hxeq : x (idx m₀) = x (idx m₁) := by rw [hidx₀, hidx₁]; exact hx_even hpar
          exact Relates.relComp
            ((inf_relates R.rel (opRel S) (d m₀) (x (idx m₀))).mpr
              ⟨hR_pair (hR_a_d m₀) (hR_axz m₀.val m₀.isLt).1,
                (relates_opRel_iff S _ _).mpr (hS_x_d m₀)⟩)
            ((inf_relates R.rel S (x (idx m₀)) (d m₁)).mpr
              ⟨hxeq ▸ hR_pair (hR_axz m₁.val m₁.isLt).1 (hR_a_d m₁), hxeq ▸ hS_x_d m₁⟩)
        · rw [hvc, hvs]
          have hzeq : z (idx m₀) = z (idx m₁) := by
            rw [hidx₀, hidx₁]; exact hz_odd (Nat.not_even_iff_odd.mp hpar)
          exact Relates.relComp
            ((inf_relates R.rel T (d m₀) (z (idx m₀))).mpr
              ⟨hR_pair (hR_a_d m₀) (hR_axz m₀.val m₀.isLt).2, hT_d_z m₀⟩)
            ((inf_relates R.rel (opRel T) (z (idx m₀)) (d m₁)).mpr
              ⟨hzeq ▸ hR_pair (hR_axz m₁.val m₁.isLt).2 (hR_a_d m₁),
                hzeq ▸ (relates_opRel_iff T _ _).mpr (hT_d_z m₁)⟩)
      · have hkn : k.val = n := by omega
        let mLast : Fin n := ⟨n - 1, by omega⟩
        have hvc : v k.castSucc = d mLast := by
          have hc0 : k.castSucc.val ≠ 0 := by simpa using hk0
          have hcn : k.castSucc.val ≠ n + 1 := by simp [hkn]
          simp only [v, hc0, hcn, ↓reduceDIte]; congr 1; ext; simp [mLast, hkn]
        have hvs : v k.succ = c₃ := by
          have hsn : k.succ.val = n + 1 := by simp [hkn]
          simp only [v, hsn, Nat.add_one_ne_zero, ↓reduceDIte]
        have hidxLast : idx mLast = k.castSucc := Fin.ext (by dsimp [idx, mLast]; omega)
        have hsuccLast : k.succ = Fin.last (n + 1) := Fin.ext (by simp [hkn])
        split_ifs with hpar
        · rw [hvc, hvs]
          have hxc : x (idx mLast) = c₃ := by rw [hidxLast, hx_even hpar, hsuccLast, hxn]
          exact Relates.relComp
            ((inf_relates R.rel (opRel S) (d mLast) c₃).mpr
              ⟨hR_pair (hR_a_d mLast) hR_a_c,
                (relates_opRel_iff S _ _).mpr (hxc ▸ hS_x_d mLast)⟩)
            ((inf_relates R.rel S c₃ c₃).mpr ⟨R.isRefl c₃, hS c₃⟩)
        · rw [hvc, hvs]
          have hzc : z (idx mLast) = c₃ := by
            rw [hidxLast, hz_odd (Nat.not_even_iff_odd.mp hpar), hsuccLast, hzn]
          exact Relates.relComp
            ((inf_relates R.rel T (d mLast) c₃).mpr
              ⟨hR_pair (hR_a_d mLast) hR_a_c, hzc ▸ hT_d_z mLast⟩)
            ((inf_relates R.rel (opRel T) c₃ c₃).mpr
              ⟨R.isRefl c₃, (relates_opRel_iff T c₃ c₃).mpr (hT c₃)⟩)
  have hChainUV := Relates.of_altRelComp_chain v hvStep
  have hv0 : v 0 = a₃ := by simp [v]
  have hvn : v (Fin.last (n + 1)) = c₃ := by simp [v]
  rwa [hv0, hvn] at hChainUV

/-- In a Jónsson category `C` of order `n` with `1 ≤ n`, for every internal equivalence relation
`R : EqRel A` and all reflexive binary relations `S, T : Subobject (A ⨯ A)`,
`R.rel ⊓ relComp S T ≤ altRelComp (relComp (R.rel ⊓ opRel S) (R.rel ⊓ S))
(relComp (R.rel ⊓ T) (R.rel ⊓ opRel T)) (n + 1)`. -/
theorem IsJonssonCategory.inf_relComp_le_of_isReflRel {n : ℕ} (hn : 1 ≤ n)
    (hC : IsJonssonCategory C n) {A : C} (R : EqRel A) {S T : Subobject (A ⨯ A)}
    (hS : IsReflRel S) (hT : IsReflRel T) :
    R.rel ⊓ relComp S T ≤
      altRelComp (relComp (R.rel ⊓ opRel S) (R.rel ⊓ S))
        (relComp (R.rel ⊓ T) (R.rel ⊓ opRel T)) (n + 1) := by
  rw [rel_le_iff_relates]; intro X a c hac
  obtain ⟨hRac₀, hST⟩ := (inf_relates R.rel (relComp S T) a c).mp hac
  obtain ⟨E₁, e₁, he₁, b, hSab, hTbc⟩ := (relates_relComp_iff S T a c).mp hST
  have : IsRegularEpi e₁ := he₁
  have hRac₁ : Relates R.rel (e₁ ≫ a) (e₁ ≫ c) := hRac₀.precomp e₁
  let D := jonssonTernaryRel R S T
  let d₁ := jonssonTernaryFst R S T
  let d₂ := jonssonTernarySnd R S T
  let d₃ := jonssonTernaryTrd R S T
  let D₁ := EqRel.kerPair d₁; let D₂ := EqRel.kerPair d₂; let D₃ := EqRel.kerPair d₃
  let p₀ := D.factorThru (tripleMk (e₁ ≫ a) (e₁ ≫ a) (e₁ ≫ a))
    (jonssonTernaryRel_factors_diag R hS hT (e₁ ≫ a))
  let p₁ := D.factorThru (tripleMk (e₁ ≫ c) (e₁ ≫ a) (e₁ ≫ c))
    (jonssonTernaryRel_factors_right_diag hS hT hRac₁)
  have hChainD := hC.relates_altRelComp_jonssonTernaryRel hS hT hRac₁ hSab hTbc
  obtain ⟨E₂, e₂, he₂, w, hw0, hwn, hwStep⟩ :=
    (relates_altRelComp_iff_chain (D₂ ⊓ D₁).rel (D₂ ⊓ D₃).rel (n + 1) p₀ p₁).mp hChainD
  have : IsRegularEpi e₂ := he₂
  have hw_step_d₂ (k : Fin (n + 1)) : w k.castSucc ≫ d₂ = w k.succ ≫ d₂ := by
    have hk := hwStep k; split_ifs at hk with hpar
    · exact ((inf_relates D₂.rel D₁.rel _ _).mp hk).1 |> (relates_kerPairRel_iff d₂ _ _).mp
    · exact ((inf_relates D₂.rel D₃.rel _ _).mp hk).1 |> (relates_kerPairRel_iff d₂ _ _).mp
  have hw_d₂ : ∀ j : Fin (n + 2), w j ≫ d₂ = e₂ ≫ e₁ ≫ a :=
    Fin.induction (by simp [D, hw0, p₀, d₂]) (fun k ih ↦ (hw_step_d₂ k).symm.trans ih)
  let idx (m : Fin n) : Fin (n + 2) := ⟨m.val + 1, by omega⟩
  have hTern (m : Fin n) :=
    (jonssonTernaryRel_factors_iff R S T _ _ _).mp
      (jonssonTernaryRel_factors_comp_projections R S T (w (idx m)))
  have hex_v (m : Fin n) :
      ∃ (E : C) (u : E ⟶ E₂) (_ : IsRegularEpi u) (v : E ⟶ A),
        Relates R.rel (u ≫ e₂ ≫ e₁ ≫ a) v ∧
          Relates S (u ≫ w (idx m) ≫ d₁) v ∧
          Relates T v (u ≫ w (idx m) ≫ d₃) := by
    simpa only [d₁, d₂, d₃, hw_d₂ (idx m)] using (hTern m).2
  choose Cm um hum vm hvm using hex_v
  obtain ⟨E₃, e₃, he₃, q, hq⟩ := Regular.exists_common_regularEpi_fin n Cm um hum
  have : IsRegularEpi e₃ := he₃
  have hChainUV := relates_altRelComp_reflRel_of_witnessChain hn R hS hT
    (a₃ := (e₃ ≫ e₂ ≫ e₁) ≫ a) (c₃ := (e₃ ≫ e₂ ≫ e₁) ≫ c)
    (x := fun j ↦ e₃ ≫ w j ≫ d₁) (z := fun j ↦ e₃ ≫ w j ≫ d₃) (d := fun m ↦ q m ≫ vm m)
    (by simp [D, hw0, p₀, d₁, assoc]) (by simp [D, hwn, p₁, d₁, assoc])
    (by simp [D, hwn, p₁, d₃, assoc])
    (fun {k} hk ↦ by
      have hstep := hwStep k
      simp only [hk, ↓reduceIte, EqRel.inf_rel, inf_relates, D₁, EqRel.kerPair_rel,
        relates_kerPairRel_iff] at hstep
      simp only [hstep.2])
    (fun {k} hk ↦ by
      have hstep := hwStep k
      simp only [Nat.not_even_iff_odd.mpr hk, ↓reduceIte, EqRel.inf_rel, inf_relates, D₃,
        EqRel.kerPair_rel, relates_kerPairRel_iff] at hstep
      simp only [hstep.2])
    (by simpa only [assoc] using hRac₁.precomp (e₃ ≫ e₂))
    (fun m ↦ ((hTern m).1).precomp e₃)
    (fun m ↦ by
      have h := (hvm m).1.precomp (q m)
      simpa only [← assoc (q m) (um m), hq m, assoc] using h)
    (fun m ↦ by
      have h := (hvm m).2.1.precomp (q m)
      rwa [← assoc (q m) (um m), hq m] at h)
    (fun m ↦ by
      have h := (hvm m).2.2.precomp (q m)
      rwa [← assoc (q m) (um m), hq m] at h)
  have : IsRegularEpi (e₂ ≫ e₁) := Regular.isRegularEpi_comp e₂ e₁
  have : IsRegularEpi (e₃ ≫ e₂ ≫ e₁) := Regular.isRegularEpi_comp e₃ (e₂ ≫ e₁)
  exact (relates_comp_iff_of_isRegularEpi _ (e₃ ≫ e₂ ≫ e₁) a c).mp hChainUV

/-- Equivalence between `IsJonssonCategory C n` and the reflexive-relation inequality for `1 ≤ n`:
a regular category `C` is a Jónsson category of order `n` (`1 ≤ n`) if and only if for every
object `A : C`, every internal equivalence relation `R : EqRel A`, and all reflexive binary
relations `S, T : Subobject (A ⨯ A)`,
`R.rel ⊓ relComp S T ≤ altRelComp (relComp (R.rel ⊓ opRel S) (R.rel ⊓ S))
(relComp (R.rel ⊓ T) (R.rel ⊓ opRel T)) (n + 1)`. -/
theorem isJonssonCategory_iff_reflRel {n : ℕ} (hn : 1 ≤ n) :
    IsJonssonCategory C n ↔
      ∀ (A : C) (R : EqRel A) (S T : Subobject (A ⨯ A)), IsReflRel S → IsReflRel T →
        R.rel ⊓ relComp S T ≤
          altRelComp (relComp (R.rel ⊓ opRel S) (R.rel ⊓ S))
            (relComp (R.rel ⊓ T) (R.rel ⊓ opRel T)) (n + 1) := by
  refine ⟨fun hC A R S T hS hT ↦ hC.inf_relComp_le_of_isReflRel hn R hS hT,
    fun H A R S T ↦ ?_⟩
  have h := H A R S.rel T.rel S.isRefl T.isRefl
  rw [S.opRel_eq, T.opRel_eq, ← EqRel.inf_rel R S, (R ⊓ S).relComp_self,
    ← EqRel.inf_rel R T, (R ⊓ T).relComp_self] at h
  exact h

end MainCharacterization

/-! ### Order-`0` characterization and separating categorical witnesses -/

section OrderZeroAndBenchmarks

/-- A regular category `C` is a Jónsson category of order `0` if and only if `(⊤ : EqRel A) = ⊥`
for every object `A : C`. -/
theorem isJonssonCategory_zero_iff_top_eq_bot {C : Type u} [Category.{v} C] [Regular C] :
    IsJonssonCategory C 0 ↔ ∀ A : C, (⊤ : EqRel A) = ⊥ := by
  refine ⟨fun hC A ↦ eq_bot_iff.mpr ?_, fun hTop A R S T ↦ ?_⟩
  · rw [EqRel.le_def, EqRel.top_rel, EqRel.bot_rel]
    have h := hC A ⊤ ⊥ ⊤
    simpa only [Nat.zero_add, EqRel.top_rel, EqRel.bot_rel, diagRel_relComp, top_inf_eq,
      altRelComp_one, EqRel.inf_rel] using h
  · rw [altRelComp_one]
    have hdiag : (⊤ : Subobject (A ⨯ A)) ≤ (R ⊓ S).rel := by
      rw [← EqRel.top_rel, hTop A, EqRel.rel_le_rel_iff]; exact bot_le
    exact le_top.trans hdiag

/-- A regular category `C` is a Jónsson category of order `0` if and only if the equivalence
relation semilattice `EqRel A` is a subsingleton for every object `A : C`. -/
theorem isJonssonCategory_zero_iff_forall_eqRel_subsingleton {C : Type u} [Category.{v} C]
    [Regular C] :
    IsJonssonCategory C 0 ↔ ∀ A : C, Subsingleton (EqRel A) := by
  rw [isJonssonCategory_zero_iff_top_eq_bot]
  exact ⟨fun h A ↦ subsingleton_of_bot_eq_top (h A).symm,
    fun h A ↦ @Subsingleton.elim _ (h A) ⊤ ⊥⟩

/-- Any regular category admitting an object `A` with `Nontrivial (EqRel A)` is not a Jónsson
category of order `0`. -/
lemma not_isJonssonCategory_zero_of_nontrivial_eqRel {C : Type u} [Category.{v} C] [Regular C]
    {A : C} (hA : Nontrivial (EqRel A)) : ¬ IsJonssonCategory C 0 := by
  intro h0
  have := isJonssonCategory_zero_iff_forall_eqRel_subsingleton.mp h0 A
  exact false_of_nontrivial_of_subsingleton (EqRel A)

/-- Negative witness on `ULift.{u} (Fin 3)`: `Type u` is not a Jónsson category of any order
`n : ℕ`. -/
theorem not_isJonssonCategory_type (n : ℕ) : ¬ IsJonssonCategory (Type u) n := by
  intro hJ
  let pt (i : Fin 3) : PUnit.{u + 1} ⟶ ULift.{u} (Fin 3) := TypeCat.ofHom fun _ ↦ ULift.up i
  let f (k : ℕ) : ULift.{u} (Fin 3) ⟶ ULift.{u} Bool :=
    TypeCat.ofHom fun i ↦ ULift.up (decide (i.down.val = k))
  let R : EqRel (ULift.{u} (Fin 3)) := EqRel.kerPair (f 1)
  let S : EqRel (ULift.{u} (Fin 3)) := EqRel.kerPair (f 2)
  let T : EqRel (ULift.{u} (Fin 3)) := EqRel.kerPair (f 0)
  have hMeet {k : ℕ} (hk : k ≠ 1) (hk3 : k < 3) :
      (R ⊓ EqRel.kerPair (f k)).rel = diagRel (ULift.{u} (Fin 3)) := by
    refine le_antisymm ?_ ((isReflRel_iff_diagRel_le _).mp (R ⊓ EqRel.kerPair (f k)).isRefl)
    rw [rel_le_iff_relates]; intro W x y hxy
    rw [EqRel.inf_rel, inf_relates, EqRel.kerPair_rel, EqRel.kerPair_rel,
      relates_kerPairRel_iff, relates_kerPairRel_iff] at hxy
    rw [relates_diagRel_iff]
    ext w; change (x w).down.val = (y w).down.val
    have h₁ : decide ((x w).down.val = 1) = decide ((y w).down.val = 1) :=
      congrArg ULift.down (ConcreteCategory.congr_hom hxy.1 w)
    have h₂ : decide ((x w).down.val = k) = decide ((y w).down.val = k) :=
      congrArg ULift.down (ConcreteCategory.congr_hom hxy.2 w)
    simp only [decide_eq_decide] at h₁ h₂
    have := (x w).down.isLt; have := (y w).down.isLt; omega
  have hR02 : Relates R.rel (pt 0) (pt 2) :=
    (relates_kerPairRel_iff (f 1) _ _).mpr (ConcreteCategory.hom_ext _ _ fun _ ↦ rfl)
  have hS01 : Relates S.rel (pt 0) (pt 1) :=
    (relates_kerPairRel_iff (f 2) _ _).mpr (ConcreteCategory.hom_ext _ _ fun _ ↦ rfl)
  have hT12 : Relates T.rel (pt 1) (pt 2) :=
    (relates_kerPairRel_iff (f 0) _ _).mpr (ConcreteCategory.hom_ext _ _ fun _ ↦ rfl)
  have hMem : Relates (altRelComp (R ⊓ S).rel (R ⊓ T).rel (n + 1)) (pt 0) (pt 2) :=
    ((inf_relates R.rel (relComp S.rel T.rel) (pt 0) (pt 2)).mpr
      ⟨hR02, hS01.relComp hT12⟩).of_le (hJ (ULift.{u} (Fin 3)) R S T)
  rw [hMeet (by omega) (by omega), hMeet (by omega) (by omega),
    altRelComp_self_of_isEquivRel (isEquivRel_diagRel _) (Nat.succ_pos n),
    relates_diagRel_iff] at hMem
  have h02 : ULift.up (0 : Fin 3) = ULift.up 2 := ConcreteCategory.congr_hom hMem PUnit.unit
  exact absurd (congrArg (fun z : ULift.{u} (Fin 3) ↦ z.down.val) h02) (by decide)

private def opTypeSupport {X : Type u} (R : EqRel (Opposite.op X)) : Set X :=
  {x : X | (R.rel.arrow ≫ Limits.prod.fst).unop x = (R.rel.arrow ≫ Limits.prod.snd).unop x}

private lemma relates_op_type_iff_support {X : Type u} (R : EqRel (Opposite.op X))
    {W : (Type u)ᵒᵖ} (α β : W ⟶ Opposite.op X) :
    Relates R.rel α β ↔ ∀ x ∈ opTypeSupport R, α.unop x = β.unop x := by
  rw [relates_iff_exists]
  refine ⟨fun ⟨u, h₁, h₂⟩ x hx ↦ ?_, fun hsub ↦ ?_⟩
  · have hx₁ : u.unop ((R.rel.arrow ≫ Limits.prod.fst).unop x) = α.unop x :=
      ConcreteCategory.congr_hom (congrArg Quiver.Hom.unop h₁) x
    have hx₂ : u.unop ((R.rel.arrow ≫ Limits.prod.snd).unop x) = β.unop x :=
      ConcreteCategory.congr_hom (congrArg Quiver.Hom.unop h₂) x
    exact hx₁.symm.trans ((congrArg u.unop hx).trans hx₂)
  · obtain ⟨u₀, hu₁, hu₂⟩ :=
      (relates_iff_exists R.rel (𝟙 (Opposite.op X)) (𝟙 (Opposite.op X))).mp
        (R.isRefl (𝟙 (Opposite.op X)))
    let a₁ := (R.rel.arrow ≫ Limits.prod.fst).unop
    let a₂ := (R.rel.arrow ≫ Limits.prod.snd).unop
    let φ := u₀.unop
    have hφ₁ : ∀ x : X, φ (a₁ x) = x :=
      fun x ↦ ConcreteCategory.congr_hom (congrArg Quiver.Hom.unop hu₁) x
    have hφ₂ : ∀ x : X, φ (a₂ x) = x :=
      fun x ↦ ConcreteCategory.congr_hom (congrArg Quiver.Hom.unop hu₂) x
    classical
    let v : (R.rel : (Type u)ᵒᵖ).unop ⟶ W.unop := TypeCat.ofHom fun q ↦
      if ∃ x : X, a₁ x = q then α.unop (φ q) else β.unop (φ q)
    refine ⟨v.op, Quiver.Hom.unop_inj ?_, Quiver.Hom.unop_inj ?_⟩
    · ext x
      have hx : ∃ x' : X, a₁ x' = a₁ x := ⟨x, rfl⟩
      change (if ∃ x' : X, a₁ x' = a₁ x then α.unop (φ (a₁ x)) else β.unop (φ (a₁ x))) = α.unop x
      simp only [hx, ↓reduceIte, hφ₁]
    · ext x
      change (if ∃ x' : X, a₁ x' = a₂ x then α.unop (φ (a₂ x)) else β.unop (φ (a₂ x))) = β.unop x
      by_cases hx : ∃ x' : X, a₁ x' = a₂ x
      · obtain ⟨x', hx'⟩ := hx
        have hxx : x' = x := by rw [← hφ₁ x', hx', hφ₂ x]
        have hx₀ : ∃ x'' : X, a₁ x'' = a₂ x := ⟨x', hx'⟩
        simp only [hx₀, ↓reduceIte, hφ₂]
        exact hsub x (hxx ▸ hx')
      · simp only [hx, ↓reduceIte, hφ₂]

private lemma regular_type_op_inst : Regular (Type u)ᵒᵖ where
  hasCoequalizer_of_isKernelPair _ := inferInstance
  regularEpiIsStableUnderBaseChange := ⟨fun {_ _ _ _ _ g _ g'} hpb hreg ↦ by
    rw [MorphismProperty.regularEpi_iff, ← isRegularMono_unop_iff_isRegularEpi] at hreg ⊢
    have : IsRegularMono g.unop := hreg
    have : Mono g'.unop := Adhesive.mono_of_isPushout_of_mono_right hpb.unop
    exact IsRegularMonoCategory.regularMonoOfMono g'.unop⟩

/-- Non-degenerate inhabitation and order-`0` separation on `(Type u)ᵒᵖ`: `(Type u)ᵒᵖ` is a
regular category with nontrivial equivalence-relation lattices that is a Jónsson category of every
order `1 ≤ n` (in particular of order `1`), yet is not a Jónsson category of order `0`. -/
theorem exists_regular_isJonssonCategory_one_not_zero_type_op :
    ∃ (hReg : Regular (Type u)ᵒᵖ),
      (∀ {n : ℕ}, 1 ≤ n → @IsJonssonCategory (Type u)ᵒᵖ _ hReg n) ∧
        ¬ @IsJonssonCategory (Type u)ᵒᵖ _ hReg 0 ∧
        Nontrivial (EqRel (Opposite.op (ULift.{u} Bool))) := by
  have hNontriv : Nontrivial (EqRel (Opposite.op (ULift.{u} Bool))) := by
    refine ⟨⊥, ⊤, fun h ↦ ?_⟩
    let f : ULift.{u} Bool ⟶ ULift.{u} Bool := TypeCat.ofHom fun x ↦ x
    let g : ULift.{u} Bool ⟶ ULift.{u} Bool := TypeCat.ofHom fun _ ↦ ULift.up true
    have hfg : Relates (⊤ : EqRel (Opposite.op (ULift.{u} Bool))).rel f.op g.op := top_relates _ _
    rw [← h, EqRel.bot_rel, relates_diagRel_iff] at hfg
    have hfg' : f = g := congrArg Quiver.Hom.unop hfg
    have hfalse : (ULift.up false : ULift.{u} Bool) = ULift.up true :=
      ConcreteCategory.congr_hom hfg' (ULift.up false : ULift.{u} Bool)
    exact Bool.false_ne_true (ULift.up.inj hfalse)
  have hJ1 : @IsJonssonCategory (Type u)ᵒᵖ _ regular_type_op_inst 1 := by
    let _ : Regular (Type u)ᵒᵖ := regular_type_op_inst
    intro A R S T
    rw [altRelComp_two, rel_le_iff_relates]; intro W α γ hαγ
    obtain ⟨hRαγ, hST⟩ := (inf_relates R.rel (relComp S.rel T.rel) α γ).mp hαγ
    obtain ⟨E, e, he, δ, hSδ, hTδ⟩ := (relates_relComp_iff S.rel T.rel α γ).mp hST
    have : RegularEpi e := he.getStruct
    have hInj : Function.Injective e.unop := (mono_iff_injective e.unop).mp inferInstance
    have hR_eq := (relates_op_type_iff_support R α γ).mp hRαγ
    have hST_eq : ∀ x ∈ opTypeSupport S, x ∈ opTypeSupport T → α.unop x = γ.unop x := by
      intro x hxS hxT
      have h₁ := (relates_op_type_iff_support S (e ≫ α) δ).mp hSδ x hxS
      have h₂ := (relates_op_type_iff_support T δ (e ≫ γ)).mp hTδ x hxT
      exact hInj (h₁.trans h₂)
    classical
    let β_unop : A.unop ⟶ W.unop := TypeCat.ofHom fun x ↦
      if x ∈ opTypeSupport S then α.unop x else γ.unop x
    have hRS : Relates (R ⊓ S).rel α β_unop.op := by
      rw [EqRel.inf_rel, inf_relates, relates_op_type_iff_support, relates_op_type_iff_support]
      refine ⟨fun x hxR ↦ ?_, fun x hxS ↦ ?_⟩
      · change α.unop x = if x ∈ opTypeSupport S then α.unop x else γ.unop x
        split_ifs
        · rfl
        · exact hR_eq x hxR
      · change α.unop x = if x ∈ opTypeSupport S then α.unop x else γ.unop x
        simp only [hxS, ↓reduceIte]
    have hRT : Relates (R ⊓ T).rel β_unop.op γ := by
      rw [EqRel.inf_rel, inf_relates, relates_op_type_iff_support, relates_op_type_iff_support]
      refine ⟨fun x hxR ↦ ?_, fun x hxT ↦ ?_⟩
      · change (if x ∈ opTypeSupport S then α.unop x else γ.unop x) = γ.unop x
        split_ifs
        · exact hR_eq x hxR
        · rfl
      · change (if x ∈ opTypeSupport S then α.unop x else γ.unop x) = γ.unop x
        split_ifs with hxS
        · exact hST_eq x hxS hxT
        · rfl
    exact hRS.relComp hRT
  refine ⟨regular_type_op_inst, fun {n} hn ↦ ?_, ?_, hNontriv⟩
  · let _ : Regular (Type u)ᵒᵖ := regular_type_op_inst
    exact hJ1.mono hn
  · let _ : Regular (Type u)ᵒᵖ := regular_type_op_inst
    exact not_isJonssonCategory_zero_of_nontrivial_eqRel hNontriv

end OrderZeroAndBenchmarks

end Papers.arxiv_2401_05325
