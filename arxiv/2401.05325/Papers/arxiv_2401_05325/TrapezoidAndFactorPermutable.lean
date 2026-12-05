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

public import PaperLib.CategoryTheory.RegularCategory.InternalRelation.Composition

import Mathlib.CategoryTheory.Adhesive.Basic

/-!
# Equivalence Distributivity, the Categorical Trapezoid Lemma, and Factor Permutability

This module formalizes the first part of Michael Hoefnagel and Diana Rodelo, *Categorical aspects
of congruence distributivity* (`arXiv:2401.05325v1`, Section 1 and Section 3), under standard Lean
axioms:

1. Binary joins of internal equivalence relations (`HasEqRelJoins`) and equivalence-distributive
   finitely complete categories (`IsEquivDistributive`), together with induced `Lattice` and
   `DistribLattice` structures on `EqRel A` and choice-free `IsLUB` characterizations.
2. Categories satisfying the categorical trapezoid lemma (`IsTrapezoidCategory`) in categories with
   binary products and pullbacks, the relational characterization
   `R ⊓ S ≤ T → R ⊓ (S ∘ T ∘ S) ≤ T` in regular categories (`isTrapezoidCategory_iff_rel`), and
   the implication from regular equivalence distributivity to the trapezoid property
   (`IsEquivDistributive.isTrapezoidCategory`).
3. Relational permutation under the trapezoid property via Freyd's modular law
   (`IsTrapezoidCategory.relComp_le_comm_of_le`, `IsTrapezoidCategory.relComp_comm_of_le`).
4. Product projections (`IsProductProjection`), factor-permutable regular categories
   (`IsFactorPermutable`), and the implication from the trapezoid property to factor permutability
   (`IsTrapezoidCategory.isFactorPermutable`).
5. Non-degenerate witnesses confirming joint satisfiability on `(Type u)ᵒᵖ` and strictness of the
   converse implications on `ModuleCat ℤ`.

## Main declarations
- `Papers.arxiv_2401_05325.HasEqRelJoins`, `Papers.arxiv_2401_05325.HasEqRelJoins.sup`,
  `Papers.arxiv_2401_05325.HasEqRelJoins.eqRelLattice`: binary joins in `EqRel A` and the
  resulting lattice structure extending `EqRel.instSemilatticeInf`.
- `Papers.arxiv_2401_05325.IsEquivDistributive`,
  `Papers.arxiv_2401_05325.IsEquivDistributive.eqRelDistribLattice`,
  `Papers.arxiv_2401_05325.isEquivDistributive_iff_isLUB`: equivalence-distributive categories,
  induced distributive lattices `DistribLattice (EqRel A)`, and choice-free `IsLUB`
  characterization.
- `Papers.arxiv_2401_05325.IsTrapezoidCategory`,
  `Papers.arxiv_2401_05325.isTrapezoidCategory_iff_rel`,
  `Papers.arxiv_2401_05325.IsTrapezoidCategory.inf_relComp_le`: categories satisfying the
  categorical trapezoid lemma and its regular-category relational formulation.
- `Papers.arxiv_2401_05325.IsEquivDistributive.isTrapezoidCategory`: every regular
  equivalence-distributive category satisfies the trapezoid lemma.
- `Papers.arxiv_2401_05325.IsTrapezoidCategory.relComp_le_comm_of_le`,
  `Papers.arxiv_2401_05325.IsTrapezoidCategory.relComp_comm_of_le`: relational inclusion and
  permutation consequences of the trapezoid lemma via Freyd's modular law.
- `Papers.arxiv_2401_05325.IsProductProjection`, `Papers.arxiv_2401_05325.IsFactorPermutable`,
  `Papers.arxiv_2401_05325.IsTrapezoidCategory.isFactorPermutable`: product projections, factor
  permutability, and the implication from the trapezoid lemma to factor permutability.
- `Papers.arxiv_2401_05325.isEquivDistributive_and_nontrivial_eqRel_type_op`,
  `Papers.arxiv_2401_05325.isFactorPermutable_and_not_isTrapezoidCategory_moduleCat_int`:
  non-degenerate witness on `(Type u)ᵒᵖ` and strictness witness refuting the converse implications
  on `ModuleCat ℤ`.

## Source correspondence
References labels in `main.tex` (`arXiv:2401.05325v1`):
- `\label{distributivity}` ↔ `HasEqRelJoins`, `HasEqRelJoins.sup`, `HasEqRelJoins.eqRelLattice`,
  `IsEquivDistributive`, `IsEquivDistributive.eqRelDistribLattice`, `isEquivDistributive_iff_isLUB`
- `\label{trapezoid lemma}`, `\label{definition: trapezoid lemma}` ↔ `IsTrapezoidCategory`,
  `isTrapezoidCategory_def`, `isTrapezoidCategory_iff`, `IsTrapezoidCategory.apply`
- `\label{TpL}` ↔ `isTrapezoidCategory_iff_rel`, `IsTrapezoidCategory.inf_relComp_le`
- `\label{equiv distributive => trapezoid lemma}` ↔ `IsEquivDistributive.isTrapezoidCategory`
- `\label{Freyd}` ↔ `CategoryTheory.relComp_inf_le`
- `\label{proposition: trapezoid relations}` ↔ `IsTrapezoidCategory.relComp_le_comm_of_le`,
  `IsTrapezoidCategory.relComp_comm_of_le`
- `\label{proposition: trapezoid implies factor permutable}` ↔ `IsProductProjection`,
  `IsFactorPermutable`, `IsTrapezoidCategory.isFactorPermutable`

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2401_05325

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits

universe v u

/-! ### Binary joins of equivalence relations and equivalence distributivity -/

/-- A finitely complete category `C` admits binary joins of internal equivalence relations if for
every object `A : C` and every pair `S, T : EqRel A`, the pair `{S, T}` admits a least upper bound
in `EqRel A`. -/
def HasEqRelJoins (C : Type u) [Category.{v} C] [HasFiniteLimits C] : Prop :=
  ∀ (A : C) (S T : EqRel A), ∃ U : EqRel A, IsLUB {S, T} U

/-- Definitional unfolding of `HasEqRelJoins`. -/
lemma hasEqRelJoins_def (C : Type u) [Category.{v} C] [HasFiniteLimits C] :
    HasEqRelJoins C = ∀ (A : C) (S T : EqRel A), ∃ U : EqRel A, IsLUB {S, T} U := rfl

/-- Characterization of `HasEqRelJoins C` via pairwise least upper bounds in `EqRel A`. -/
@[grind =]
lemma hasEqRelJoins_iff (C : Type u) [Category.{v} C] [HasFiniteLimits C] :
    HasEqRelJoins C ↔ ∀ (A : C) (S T : EqRel A), ∃ U : EqRel A, IsLUB {S, T} U := Iff.rfl

section EqRelJoinsAPI
variable {C : Type u} [Category.{v} C] [HasFiniteLimits C]

/-- Chosen binary join (supremum) of `S, T : EqRel A` under `h : HasEqRelJoins C`. -/
noncomputable def HasEqRelJoins.sup (h : HasEqRelJoins C) {A : C} (S T : EqRel A) : EqRel A :=
  (h A S T).choose

/-- Definitional unfolding of `HasEqRelJoins.sup`. -/
lemma HasEqRelJoins.sup_def (h : HasEqRelJoins C) {A : C} (S T : EqRel A) :
    h.sup S T = (h A S T).choose := rfl

/-- `h.sup S T` is the least upper bound of `{S, T}` in `EqRel A`. -/
lemma HasEqRelJoins.isLUB_sup (h : HasEqRelJoins C) {A : C} (S T : EqRel A) :
    IsLUB {S, T} (h.sup S T) :=
  (h A S T).choose_spec

/-- `S` is bounded above by the equivalence-relation join `h.sup S T`. -/
lemma HasEqRelJoins.le_sup_left (h : HasEqRelJoins C) {A : C} (S T : EqRel A) :
    S ≤ h.sup S T :=
  (h.isLUB_sup S T).1 (Set.mem_insert S {T})

/-- `T` is bounded above by the equivalence-relation join `h.sup S T`. -/
lemma HasEqRelJoins.le_sup_right (h : HasEqRelJoins C) {A : C} (S T : EqRel A) :
    T ≤ h.sup S T :=
  (h.isLUB_sup S T).1 (Set.mem_insert_of_mem S rfl)

/-- Universal least-upper-bound property of `h.sup S T`. -/
lemma HasEqRelJoins.sup_le (h : HasEqRelJoins C) {A : C} {S T U : EqRel A}
    (hS : S ≤ U) (hT : T ≤ U) : h.sup S T ≤ U :=
  (h.isLUB_sup S T).2 fun _ hX ↦ by
    rcases hX with rfl | hX
    · exact hS
    · exact (Set.mem_singleton_iff.mp hX) ▸ hT

/-- Universal property of `h.sup S T` as an equivalence. -/
@[simp, grind =]
lemma HasEqRelJoins.sup_le_iff (h : HasEqRelJoins C) {A : C} {S T U : EqRel A} :
    h.sup S T ≤ U ↔ S ≤ U ∧ T ≤ U :=
  ⟨fun hU ↦ ⟨(h.le_sup_left S T).trans hU, (h.le_sup_right S T).trans hU⟩,
    fun ⟨hS, hT⟩ ↦ h.sup_le hS hT⟩

/-- Uniqueness of binary joins: if `U` is a least upper bound of `{S, T}`, then `h.sup S T = U`. -/
lemma HasEqRelJoins.sup_eq_of_isLUB (h : HasEqRelJoins C) {A : C} {S T U : EqRel A}
    (hU : IsLUB {S, T} U) : h.sup S T = U :=
  (h.isLUB_sup S T).unique hU

/-- Proof irrelevance of `HasEqRelJoins.sup` across witnesses of `HasEqRelJoins C`. -/
lemma HasEqRelJoins.sup_eq (h₁ h₂ : HasEqRelJoins C) {A : C} (S T : EqRel A) :
    h₁.sup S T = h₂.sup S T :=
  h₁.sup_eq_of_isLUB (h₂.isLUB_sup S T)

/-- Commutativity of binary joins in `EqRel A`. -/
lemma HasEqRelJoins.sup_comm (h : HasEqRelJoins C) {A : C} (S T : EqRel A) :
    h.sup S T = h.sup T S :=
  h.sup_eq_of_isLUB (Set.pair_comm S T ▸ h.isLUB_sup T S)

/-- Idempotence of binary joins in `EqRel A`. -/
@[simp]
lemma HasEqRelJoins.sup_idem (h : HasEqRelJoins C) {A : C} (S : EqRel A) :
    h.sup S S = S :=
  le_antisymm (h.sup_le le_rfl le_rfl) (h.le_sup_left S S)

/-- One-sided meet-over-join inequality `h.sup (R ⊓ S) (R ⊓ T) ≤ R ⊓ h.sup S T` valid in every
finitely complete category admitting binary joins of equivalence relations. -/
lemma HasEqRelJoins.sup_inf_le (h : HasEqRelJoins C) {A : C} (R S T : EqRel A) :
    h.sup (R ⊓ S) (R ⊓ T) ≤ R ⊓ h.sup S T :=
  h.sup_le (inf_le_inf_left R (h.le_sup_left S T)) (inf_le_inf_left R (h.le_sup_right S T))

/-- Lattice structure on `EqRel A` induced by `h : HasEqRelJoins C`, extending
`EqRel.instSemilatticeInf` so `≤`, `<`, and `⊓` coincide definitionally with `EqRel`'s order and
meet. -/
@[instance_reducible]
noncomputable def HasEqRelJoins.eqRelLattice (h : HasEqRelJoins C) (A : C) :
    Lattice (EqRel A) where
  __ := EqRel.instSemilatticeInf
  sup := h.sup
  le_sup_left := h.le_sup_left
  le_sup_right := h.le_sup_right
  sup_le _ _ _ := h.sup_le

end EqRelJoinsAPI

/-- A finitely complete category `C` is equivalence distributive if `EqRel A` admits binary joins
for every object `A : C` and binary meets distribute over binary joins:
`R ⊓ (S ⊔ T) = (R ⊓ S) ⊔ (R ⊓ T)`. -/
def IsEquivDistributive (C : Type u) [Category.{v} C] [HasFiniteLimits C] : Prop :=
  ∃ h : HasEqRelJoins C, ∀ (A : C) (R S T : EqRel A), R ⊓ h.sup S T = h.sup (R ⊓ S) (R ⊓ T)

/-- Definitional unfolding of `IsEquivDistributive`. -/
lemma isEquivDistributive_def (C : Type u) [Category.{v} C] [HasFiniteLimits C] :
    IsEquivDistributive C =
      ∃ h : HasEqRelJoins C,
        ∀ (A : C) (R S T : EqRel A), R ⊓ h.sup S T = h.sup (R ⊓ S) (R ⊓ T) := rfl

/-- Characterization of `IsEquivDistributive C` via `HasEqRelJoins` and meet-over-join
distributivity. -/
@[grind =]
lemma isEquivDistributive_iff (C : Type u) [Category.{v} C] [HasFiniteLimits C] :
    IsEquivDistributive C ↔
      ∃ h : HasEqRelJoins C,
        ∀ (A : C) (R S T : EqRel A), R ⊓ h.sup S T = h.sup (R ⊓ S) (R ⊓ T) := Iff.rfl

section EquivDistributiveAPI
variable {C : Type u} [Category.{v} C] [HasFiniteLimits C]

/-- Every equivalence-distributive category admits binary joins of equivalence relations. -/
lemma IsEquivDistributive.hasEqRelJoins (hC : IsEquivDistributive C) : HasEqRelJoins C :=
  hC.choose

/-- Distributivity identity `R ⊓ hC.hasEqRelJoins.sup S T = hC.hasEqRelJoins.sup (R ⊓ S) (R ⊓ T)`
in an equivalence-distributive category. -/
lemma IsEquivDistributive.inf_sup_eq (hC : IsEquivDistributive C) {A : C} (R S T : EqRel A) :
    R ⊓ hC.hasEqRelJoins.sup S T = hC.hasEqRelJoins.sup (R ⊓ S) (R ⊓ T) :=
  hC.choose_spec A R S T

/-- When `h : HasEqRelJoins C` holds, `C` is equivalence distributive if and only if
`R ⊓ h.sup S T ≤ h.sup (R ⊓ S) (R ⊓ T)` holds for all `A : C` and `R, S, T : EqRel A`. -/
theorem HasEqRelJoins.isEquivDistributive_iff_inf_sup_le (h : HasEqRelJoins C) :
    IsEquivDistributive C ↔
      ∀ (A : C) (R S T : EqRel A), R ⊓ h.sup S T ≤ h.sup (R ⊓ S) (R ⊓ T) := by
  refine ⟨fun hC A R S T ↦ ?_, fun hle ↦ ⟨h, fun A R S T ↦
    le_antisymm (hle A R S T) (h.sup_inf_le R S T)⟩⟩
  rw [← h.sup_eq hC.hasEqRelJoins S T, ← h.sup_eq hC.hasEqRelJoins (R ⊓ S) (R ⊓ T),
    hC.inf_sup_eq R S T]

/-- Distributive lattice structure on `EqRel A` in an equivalence-distributive category `C`,
extending `hC.hasEqRelJoins.eqRelLattice A`. -/
@[instance_reducible]
noncomputable def IsEquivDistributive.eqRelDistribLattice (hC : IsEquivDistributive C) (A : C) :
    DistribLattice (EqRel A) :=
  @DistribLattice.ofInfSupLe (EqRel A) (hC.hasEqRelJoins.eqRelLattice A) fun R S T ↦
    (hC.inf_sup_eq R S T).le

end EquivDistributiveAPI

/-- Choice-free order characterization of equivalence distributivity: `C` is equivalence
distributive if and only if `C` admits binary joins of equivalence relations and `R ⊓ ·` preserves
least upper bounds of pairs in `EqRel A`. -/
theorem isEquivDistributive_iff_isLUB (C : Type u) [Category.{v} C] [HasFiniteLimits C] :
    IsEquivDistributive C ↔
      HasEqRelJoins C ∧
        ∀ (A : C) (R S T U : EqRel A), IsLUB {S, T} U → IsLUB {R ⊓ S, R ⊓ T} (R ⊓ U) := by
  refine ⟨fun hC ↦ ⟨hC.hasEqRelJoins, fun A R S T U hU ↦ ?_⟩, fun ⟨h, hd⟩ ↦ ⟨h, fun A R S T ↦ ?_⟩⟩
  · rw [← hC.hasEqRelJoins.sup_eq_of_isLUB hU, hC.inf_sup_eq R S T]
    exact hC.hasEqRelJoins.isLUB_sup (R ⊓ S) (R ⊓ T)
  · exact (h.sup_eq_of_isLUB (hd A R S T (h.sup S T) (h.isLUB_sup S T))).symm

section EqRelJoinsRegular
variable {C : Type u} [Category.{v} C] [Regular C]

/-- In a regular category, if `S ≤ U` and `T ≤ U` in `EqRel A`, then `relComp S.rel T.rel ≤ U.rel`.
-/
lemma eqRel_relComp_le_of_le {A : C} {S T U : EqRel A} (hS : S ≤ U) (hT : T ≤ U) :
    relComp S.rel T.rel ≤ U.rel :=
  (relComp_mono hS hT).trans_eq U.relComp_self

/-- In a regular category, if `S ≤ U` and `T ≤ U` in `EqRel A`, then the threefold composite
`relComp (relComp S.rel T.rel) S.rel` is bounded above by `U.rel`. -/
lemma eqRel_relComp_relComp_le_of_le {A : C} {S T U : EqRel A} (hS : S ≤ U) (hT : T ≤ U) :
    relComp (relComp S.rel T.rel) S.rel ≤ U.rel :=
  (relComp_mono (eqRel_relComp_le_of_le hS hT) hS).trans_eq U.relComp_self

/-- For symmetric equivalence relations `S, T : EqRel A` in a regular category, the one-sided
inclusion `relComp S.rel T.rel ≤ relComp T.rel S.rel` implies full permutation
`relComp T.rel S.rel = relComp S.rel T.rel`. -/
lemma eqRel_relComp_comm_of_le {A : C} {S T : EqRel A}
    (h : relComp S.rel T.rel ≤ relComp T.rel S.rel) :
    relComp T.rel S.rel = relComp S.rel T.rel :=
  le_antisymm (by simpa only [opRel_relComp, S.opRel_eq, T.opRel_eq] using opRel_mono h) h

/-- In a regular category with binary joins of equivalence relations, `relComp S.rel T.rel` is
bounded above by `(h.sup S T).rel`. -/
lemma HasEqRelJoins.relComp_le_sup (h : HasEqRelJoins C) {A : C} (S T : EqRel A) :
    relComp S.rel T.rel ≤ (h.sup S T).rel :=
  eqRel_relComp_le_of_le (h.le_sup_left S T) (h.le_sup_right S T)

/-- In a regular category with binary joins of equivalence relations, the threefold relational
composite `relComp (relComp S.rel T.rel) S.rel` is bounded above by `(h.sup S T).rel`. -/
lemma HasEqRelJoins.relComp_relComp_le_sup (h : HasEqRelJoins C) {A : C} (S T : EqRel A) :
    relComp (relComp S.rel T.rel) S.rel ≤ (h.sup S T).rel :=
  eqRel_relComp_relComp_le_of_le (h.le_sup_left S T) (h.le_sup_right S T)

/-- When two equivalence relations `S, T : EqRel A` permute in a regular category with
`h : HasEqRelJoins C`, their join `h.sup S T` equals `EqRel.ofRelCompComm S T hcomm`. -/
lemma HasEqRelJoins.sup_eq_ofRelCompComm (h : HasEqRelJoins C) {A : C} (S T : EqRel A)
    (hcomm : relComp S.rel T.rel = relComp T.rel S.rel) :
    h.sup S T = EqRel.ofRelCompComm S T hcomm := by
  refine le_antisymm
    (h.sup_le (EqRel.le_ofRelCompComm_left S T hcomm) (EqRel.le_ofRelCompComm_right S T hcomm)) ?_
  exact (EqRel.ofRelCompComm_le_iff S T hcomm (h.sup S T)).mpr
    ⟨h.le_sup_left S T, h.le_sup_right S T⟩

/-- When `S, T : EqRel A` permute in a regular category with `h : HasEqRelJoins C`, the underlying
relation of `h.sup S T` is `relComp S.rel T.rel`. -/
lemma HasEqRelJoins.sup_rel_of_comm (h : HasEqRelJoins C) {A : C} (S T : EqRel A)
    (hcomm : relComp S.rel T.rel = relComp T.rel S.rel) :
    (h.sup S T).rel = relComp S.rel T.rel := by
  rw [h.sup_eq_ofRelCompComm S T hcomm, EqRel.ofRelCompComm_rel]

end EqRelJoinsRegular

/-! ### The categorical trapezoid lemma and regular relational characterization -/

/-- A category `C` with binary products and pullbacks satisfies the categorical trapezoid lemma if
for every object `A : C`, every triple of internal equivalence relations `R, S, T : EqRel A` with
`R ⊓ S ≤ T`, and all generalized elements `x, u, v, y : W ⟶ A` satisfying `Relates S.rel x u`,
`Relates T.rel u v`, `Relates S.rel y v`, and `Relates R.rel x y`, one has `Relates T.rel x y`. -/
def IsTrapezoidCategory (C : Type u) [Category.{v} C] [HasBinaryProducts C] [HasPullbacks C] :
    Prop :=
  ∀ ⦃A : C⦄ (R S T : EqRel A), R ⊓ S ≤ T →
    ∀ ⦃W : C⦄ {x u v y : W ⟶ A},
      Relates S.rel x u → Relates T.rel u v → Relates S.rel y v → Relates R.rel x y →
        Relates T.rel x y

/-- Definitional unfolding of `IsTrapezoidCategory`. -/
lemma isTrapezoidCategory_def (C : Type u) [Category.{v} C] [HasBinaryProducts C]
    [HasPullbacks C] :
    IsTrapezoidCategory C =
      ∀ ⦃A : C⦄ (R S T : EqRel A), R ⊓ S ≤ T →
        ∀ ⦃W : C⦄ {x u v y : W ⟶ A},
          Relates S.rel x u → Relates T.rel u v → Relates S.rel y v → Relates R.rel x y →
            Relates T.rel x y := rfl

/-- Generalized-element characterization of `IsTrapezoidCategory C`. -/
@[grind =]
lemma isTrapezoidCategory_iff (C : Type u) [Category.{v} C] [HasBinaryProducts C]
    [HasPullbacks C] :
    IsTrapezoidCategory C ↔
      ∀ ⦃A : C⦄ (R S T : EqRel A), R ⊓ S ≤ T →
        ∀ ⦃W : C⦄ {x u v y : W ⟶ A},
          Relates S.rel x u → Relates T.rel u v → Relates S.rel y v → Relates R.rel x y →
            Relates T.rel x y := Iff.rfl

/-- Elimination rule applying `hC : IsTrapezoidCategory C` to generalized elements
`x, u, v, y : W ⟶ A` forming a trapezoid with legs in `S`, top in `T`, and base in `R`. -/
lemma IsTrapezoidCategory.apply {C : Type u} [Category.{v} C] [HasBinaryProducts C]
    [HasPullbacks C] (hC : IsTrapezoidCategory C) {A : C} {R S T : EqRel A}
    (hRS : R ⊓ S ≤ T) {W : C} {x u v y : W ⟶ A}
    (hxu : Relates S.rel x u) (huv : Relates T.rel u v)
    (hyv : Relates S.rel y v) (hxy : Relates R.rel x y) :
    Relates T.rel x y :=
  hC R S T hRS hxu huv hyv hxy

section TrapezoidRegular
variable {C : Type u} [Category.{v} C] [Regular C]

/-- Relational characterization of the trapezoid lemma in a regular category `C`:
`IsTrapezoidCategory C` holds if and only if for every object `A : C` and all
`R, S, T : EqRel A`, `R ⊓ S ≤ T` implies `R.rel ⊓ relComp (relComp S.rel T.rel) S.rel ≤ T.rel`. -/
theorem isTrapezoidCategory_iff_rel :
    IsTrapezoidCategory C ↔
      ∀ (A : C) (R S T : EqRel A), R ⊓ S ≤ T →
        R.rel ⊓ relComp (relComp S.rel T.rel) S.rel ≤ T.rel := by
  refine ⟨fun hC A R S T hRS ↦ ?_, fun H A R S T hRS W x u v y hxu huv hyv hxy ↦ ?_⟩
  · rw [rel_le_iff_relates]
    intro W x y h
    obtain ⟨hR, hSTS⟩ := (inf_relates R.rel _ x y).mp h
    obtain ⟨E₁, e₁, he₁, v, hST, hvS⟩ :=
      (relates_relComp_iff (relComp S.rel T.rel) S.rel x y).mp hSTS
    obtain ⟨E₂, e₂, he₂, u, huS, huvT⟩ :=
      (relates_relComp_iff S.rel T.rel (e₁ ≫ x) v).mp hST
    have : IsRegularEpi e₁ := he₁
    have : IsRegularEpi e₂ := he₂
    have : IsRegularEpi (e₂ ≫ e₁) := Regular.isRegularEpi_comp e₂ e₁
    have hxu' : Relates S.rel ((e₂ ≫ e₁) ≫ x) u := by simpa only [assoc] using huS
    have hyv' : Relates S.rel ((e₂ ≫ e₁) ≫ y) (e₂ ≫ v) := by
      simpa only [assoc] using (S.isSymm.symm hvS).precomp e₂
    have hxy' : Relates R.rel ((e₂ ≫ e₁) ≫ x) ((e₂ ≫ e₁) ≫ y) := hR.precomp (e₂ ≫ e₁)
    exact (relates_comp_iff_of_isRegularEpi T.rel (e₂ ≫ e₁) x y).mp
      (hC.apply hRS hxu' huvT hyv' hxy')
  · have hSTS : Relates (relComp (relComp S.rel T.rel) S.rel) x y :=
      (hxu.relComp huv).relComp (S.isSymm.symm hyv)
    exact ((inf_relates R.rel _ x y).mpr ⟨hxy, hSTS⟩).of_le (H A R S T hRS)

/-- In a regular category satisfying the trapezoid lemma, `R ⊓ S ≤ T` implies
`R.rel ⊓ relComp (relComp S.rel T.rel) S.rel ≤ T.rel`. -/
theorem IsTrapezoidCategory.inf_relComp_le (hC : IsTrapezoidCategory C) {A : C}
    {R S T : EqRel A} (hRS : R ⊓ S ≤ T) :
    R.rel ⊓ relComp (relComp S.rel T.rel) S.rel ≤ T.rel :=
  isTrapezoidCategory_iff_rel.mp hC A R S T hRS

/-- Every regular equivalence-distributive category satisfies the trapezoid lemma. -/
theorem IsEquivDistributive.isTrapezoidCategory (hC : IsEquivDistributive C) :
    IsTrapezoidCategory C := by
  refine isTrapezoidCategory_iff_rel.mpr fun A R S T hRS ↦ ?_
  calc R.rel ⊓ relComp (relComp S.rel T.rel) S.rel
    _ ≤ R.rel ⊓ (hC.hasEqRelJoins.sup S T).rel :=
          inf_le_inf_left R.rel (hC.hasEqRelJoins.relComp_relComp_le_sup S T)
    _ = (R ⊓ hC.hasEqRelJoins.sup S T).rel := rfl
    _ = (hC.hasEqRelJoins.sup (R ⊓ S) (R ⊓ T)).rel := by rw [hC.inf_sup_eq R S T]
    _ ≤ T.rel := hC.hasEqRelJoins.sup_le hRS inf_le_right

/-- In a regular category satisfying the trapezoid lemma, if `R, S, T : EqRel A` satisfy
`relComp S.rel T.rel ≤ relComp R.rel S.rel` and `R ⊓ S ≤ T`, then
`relComp S.rel T.rel ≤ relComp T.rel S.rel`. -/
theorem IsTrapezoidCategory.relComp_le_comm_of_le (hC : IsTrapezoidCategory C) {A : C}
    {R S T : EqRel A} (hST : relComp S.rel T.rel ≤ relComp R.rel S.rel) (hRS : R ⊓ S ≤ T) :
    relComp S.rel T.rel ≤ relComp T.rel S.rel := by
  calc relComp S.rel T.rel
    _ ≤ relComp R.rel S.rel ⊓ relComp S.rel T.rel := le_inf hST le_rfl
    _ ≤ relComp (R.rel ⊓ relComp (relComp S.rel T.rel) (opRel S.rel)) S.rel :=
          CategoryTheory.relComp_inf_le R.rel S.rel (relComp S.rel T.rel)
    _ = relComp (R.rel ⊓ relComp (relComp S.rel T.rel) S.rel) S.rel := by rw [S.opRel_eq]
    _ ≤ relComp T.rel S.rel := relComp_mono_left (hC.inf_relComp_le hRS) S.rel

/-- In a regular category satisfying the trapezoid lemma, if `R, S, T : EqRel A` satisfy
`relComp S.rel T.rel ≤ relComp R.rel S.rel` and `R ⊓ S ≤ T`, then `T` permutes with `S`:
`relComp T.rel S.rel = relComp S.rel T.rel`. -/
theorem IsTrapezoidCategory.relComp_comm_of_le (hC : IsTrapezoidCategory C) {A : C}
    {R S T : EqRel A} (hST : relComp S.rel T.rel ≤ relComp R.rel S.rel) (hRS : R ⊓ S ≤ T) :
    relComp T.rel S.rel = relComp S.rel T.rel :=
  eqRel_relComp_comm_of_le (hC.relComp_le_comm_of_le hST hRS)

end TrapezoidRegular

/-! ### Product projections and factor-permutable regular categories -/

section ProductProjection
variable {C : Type u} [Category.{v} C]

/-- A morphism `p : A ⟶ X` in `C` is a binary product projection if there exist a complementary
factor object `Y : C` and projection `p' : A ⟶ Y` such that `BinaryFan.mk p p'` is a limit cone. -/
def IsProductProjection {A X : C} (p : A ⟶ X) : Prop :=
  ∃ (Y : C) (p' : A ⟶ Y), Nonempty (IsLimit (BinaryFan.mk p p'))

/-- Definitional unfolding of `CategoryTheory.IsProductProjection`. -/
lemma isProductProjection_def {A X : C} (p : A ⟶ X) :
    IsProductProjection p = ∃ (Y : C) (p' : A ⟶ Y), Nonempty (IsLimit (BinaryFan.mk p p')) := rfl

/-- Existential characterization of `IsProductProjection p`. -/
@[grind =]
lemma isProductProjection_iff {A X : C} (p : A ⟶ X) :
    IsProductProjection p ↔ ∃ (Y : C) (p' : A ⟶ Y), Nonempty (IsLimit (BinaryFan.mk p p')) :=
  Iff.rfl

/-- The first projection `p : A ⟶ X` of a limit binary fan `BinaryFan.mk p p'` is a product
projection. -/
lemma IsProductProjection.of_isLimit_left {A X Y : C} {p : A ⟶ X} {p' : A ⟶ Y}
    (hc : IsLimit (BinaryFan.mk p p')) : IsProductProjection p :=
  ⟨Y, p', ⟨hc⟩⟩

/-- The second projection `p : A ⟶ X` of a limit binary fan `BinaryFan.mk p' p` is a product
projection. -/
lemma IsProductProjection.of_isLimit_right {A X Y : C} {p' : A ⟶ Y} {p : A ⟶ X}
    (hc : IsLimit (BinaryFan.mk p' p)) : IsProductProjection p :=
  ⟨Y, p', ⟨BinaryFan.isLimitFlip hc⟩⟩

/-- The canonical first projection `prod.fst : X ⨯ Y ⟶ X` is a product projection. -/
@[simp]
lemma isProductProjection_fst (X Y : C) [HasBinaryProduct X Y] :
    IsProductProjection (Limits.prod.fst : X ⨯ Y ⟶ X) :=
  IsProductProjection.of_isLimit_left (Limits.prodIsProd X Y)

/-- The canonical second projection `prod.snd : X ⨯ Y ⟶ Y` is a product projection. -/
@[simp]
lemma isProductProjection_snd (X Y : C) [HasBinaryProduct X Y] :
    IsProductProjection (Limits.prod.snd : X ⨯ Y ⟶ Y) :=
  IsProductProjection.of_isLimit_right (Limits.prodIsProd X Y)

/-- When `C` has a terminal object, `𝟙 A : A ⟶ A` is a product projection (paired with
`terminal.from A`). -/
@[simp]
lemma isProductProjection_id (A : C) [HasTerminal C] : IsProductProjection (𝟙 A) :=
  ⟨⊤_ C, terminal.from A,
    (BinaryFan.isLimit_iff_isIso_fst terminalIsTerminal (BinaryFan.mk (𝟙 A) (terminal.from A))).mpr
      (by dsimp; infer_instance)⟩

/-- When `C` has a terminal object, `terminal.from A : A ⟶ ⊤_ C` is a product projection (paired
with `𝟙 A`). -/
lemma isProductProjection_terminal_from (A : C) [HasTerminal C] :
    IsProductProjection (terminal.from A) := by
  obtain ⟨hc⟩ := (BinaryFan.isLimit_iff_isIso_fst terminalIsTerminal
    (BinaryFan.mk (𝟙 A) (terminal.from A))).mpr (by dsimp; infer_instance)
  exact IsProductProjection.of_isLimit_right hc

end ProductProjection

/-- A regular category `C` is factor permutable if every internal equivalence relation `E : EqRel A`
permutes under relational composition with the kernel-pair equivalence relation `kerPairRel p` of
every product projection `p : A ⟶ X`: `relComp E.rel (kerPairRel p) = relComp (kerPairRel p) E.rel`.
-/
def IsFactorPermutable (C : Type u) [Category.{v} C] [Regular C] : Prop :=
  ∀ ⦃A X : C⦄ (E : EqRel A) (p : A ⟶ X),
    IsProductProjection p → relComp E.rel (kerPairRel p) = relComp (kerPairRel p) E.rel

/-- Definitional unfolding of `CategoryTheory.IsFactorPermutable`. -/
lemma isFactorPermutable_def (C : Type u) [Category.{v} C] [Regular C] :
    IsFactorPermutable C =
      ∀ ⦃A X : C⦄ (E : EqRel A) (p : A ⟶ X),
        IsProductProjection p → relComp E.rel (kerPairRel p) = relComp (kerPairRel p) E.rel := rfl

/-- Characterization of `IsFactorPermutable C`. -/
@[grind =]
lemma isFactorPermutable_iff (C : Type u) [Category.{v} C] [Regular C] :
    IsFactorPermutable C ↔
      ∀ ⦃A X : C⦄ (E : EqRel A) (p : A ⟶ X),
        IsProductProjection p → relComp E.rel (kerPairRel p) = relComp (kerPairRel p) E.rel :=
  Iff.rfl

section FactorPermutableAPI
variable {C : Type u} [Category.{v} C] [Regular C]

/-- In a factor-permutable regular category, every equivalence relation `E : EqRel (X ⨯ Y)`
permutes with `kerPairRel prod.fst`. -/
lemma IsFactorPermutable.relComp_fst (hC : IsFactorPermutable C) {X Y : C} (E : EqRel (X ⨯ Y)) :
    relComp E.rel (kerPairRel (Limits.prod.fst : X ⨯ Y ⟶ X)) =
      relComp (kerPairRel (Limits.prod.fst : X ⨯ Y ⟶ X)) E.rel :=
  hC E Limits.prod.fst (isProductProjection_fst X Y)

/-- In a factor-permutable regular category, every equivalence relation `E : EqRel (X ⨯ Y)`
permutes with `kerPairRel prod.snd`. -/
lemma IsFactorPermutable.relComp_snd (hC : IsFactorPermutable C) {X Y : C} (E : EqRel (X ⨯ Y)) :
    relComp E.rel (kerPairRel (Limits.prod.snd : X ⨯ Y ⟶ Y)) =
      relComp (kerPairRel (Limits.prod.snd : X ⨯ Y ⟶ Y)) E.rel :=
  hC E Limits.prod.snd (isProductProjection_snd X Y)

/-- In a factor-permutable regular category, `relComp (kerPairRel p) E.rel` is an internal
equivalence relation whenever `p : A ⟶ X` is a product projection and `E : EqRel A`. -/
lemma IsFactorPermutable.isEquivRel_relComp_kerPairRel_left (hC : IsFactorPermutable C)
    {A X : C} (E : EqRel A) {p : A ⟶ X} (hp : IsProductProjection p) :
    IsEquivRel (relComp (kerPairRel p) E.rel) :=
  (isEquivRel_relComp_iff_comm (EqRel.kerPair p) E).mpr (hC E p hp).symm

/-- In a factor-permutable regular category, `relComp E.rel (kerPairRel p)` is an internal
equivalence relation whenever `p : A ⟶ X` is a product projection and `E : EqRel A`. -/
lemma IsFactorPermutable.isEquivRel_relComp_kerPairRel_right (hC : IsFactorPermutable C)
    {A X : C} (E : EqRel A) {p : A ⟶ X} (hp : IsProductProjection p) :
    IsEquivRel (relComp E.rel (kerPairRel p)) :=
  (isEquivRel_relComp_iff_comm E (EqRel.kerPair p)).mpr (hC E p hp)

/-- Every regular category satisfying the trapezoid lemma is factor permutable. -/
theorem IsTrapezoidCategory.isFactorPermutable (hC : IsTrapezoidCategory C) :
    IsFactorPermutable C := by
  intro A X E p ⟨Y, p', ⟨hc⟩⟩
  have hc' : IsLimit (BinaryFan.mk p' p) := BinaryFan.isLimitFlip hc
  have hRS : EqRel.kerPair p' ⊓ EqRel.kerPair p ≤ E := by
    rw [EqRel.kerPair_inf_of_isLimit_binaryFan hc']
    exact bot_le
  have hST : relComp (EqRel.kerPair p).rel E.rel ≤
      relComp (EqRel.kerPair p').rel (EqRel.kerPair p).rel := by
    rw [EqRel.kerPair_rel, EqRel.kerPair_rel, kerPairRel_relComp_of_isLimit_binaryFan hc']
    exact le_top
  simpa only [EqRel.kerPair_rel] using hC.relComp_comm_of_le hST hRS

end FactorPermutableAPI

/-! ### Non-degenerate witnesses and strictness of converse implications -/

section Benchmarks

private def eqRelSupport {X : Type u} (R : EqRel (Opposite.op X)) : Set X :=
  {x : X | (R.rel.arrow ≫ Limits.prod.fst).unop x = (R.rel.arrow ≫ Limits.prod.snd).unop x}

private lemma relates_op_type_iff {X : Type u} (R : EqRel (Opposite.op X))
    {W : (Type u)ᵒᵖ} (α β : W ⟶ Opposite.op X) :
    Relates R.rel α β ↔ ∀ x ∈ eqRelSupport R, α.unop x = β.unop x := by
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

private noncomputable def eqRelOfSet {X : Type u} (U : Set X) : EqRel (Opposite.op X) :=
  EqRel.kerPair (TypeCat.ofHom (Subtype.val : U → X)).op

private lemma relates_eqRelOfSet_iff {X : Type u} (U : Set X)
    {W : (Type u)ᵒᵖ} (α β : W ⟶ Opposite.op X) :
    Relates (eqRelOfSet U).rel α β ↔ ∀ x ∈ U, α.unop x = β.unop x := by
  rw [eqRelOfSet, EqRel.kerPair_rel, relates_kerPairRel_iff]
  exact ⟨fun h x hx ↦ ConcreteCategory.congr_hom (congrArg Quiver.Hom.unop h) ⟨x, hx⟩,
    fun h ↦ Quiver.Hom.unop_inj (by ext ⟨x, hx⟩; exact h x hx)⟩

private lemma eqRelOfSet_le_iff {X : Type u} {U V : Set X} :
    eqRelOfSet U ≤ eqRelOfSet V ↔ V ⊆ U := by
  rw [EqRel.le_def, rel_le_iff_relates]
  refine ⟨fun h y hy ↦ ?_, fun h W α β hU ↦
    (relates_eqRelOfSet_iff V α β).mpr fun x hx ↦ (relates_eqRelOfSet_iff U α β).mp hU x (h hx)⟩
  by_contra hny
  classical
  let f : X ⟶ ULift.{u} Bool := TypeCat.ofHom fun _ ↦ ULift.up true
  let g : X ⟶ ULift.{u} Bool := TypeCat.ofHom fun z ↦ ULift.up (decide (z ∈ U))
  have hfg : Relates (eqRelOfSet V).rel f.op g.op :=
    h f.op g.op ((relates_eqRelOfSet_iff U f.op g.op).mpr fun z hz ↦ by simp [f, g, hz])
  simpa [f, g, hny] using congrArg ULift.down ((relates_eqRelOfSet_iff V f.op g.op).mp hfg y hy)

private noncomputable def eqRelOrderIsoSetOp (X : Type u) :
    EqRel (Opposite.op X) ≃o (Set X)ᵒᵈ where
  toFun R := OrderDual.toDual (eqRelSupport R)
  invFun U := eqRelOfSet (OrderDual.ofDual U)
  left_inv R := by
    ext : 1; rw [rel_eq_iff_relates]; intro W α β
    rw [relates_eqRelOfSet_iff, relates_op_type_iff]; rfl
  right_inv U := by
    have hEq : eqRelOfSet (eqRelSupport (eqRelOfSet (OrderDual.ofDual U))) =
        eqRelOfSet (OrderDual.ofDual U) := by
      ext : 1; rw [rel_eq_iff_relates]; intro W α β
      rw [relates_eqRelOfSet_iff, ← relates_op_type_iff]
    exact OrderDual.toDual.injective (Set.Subset.antisymm
      (eqRelOfSet_le_iff.mp hEq.ge) (eqRelOfSet_le_iff.mp hEq.le))
  map_rel_iff' {R S} := by
    change eqRelSupport S ⊆ eqRelSupport R ↔ R ≤ S
    have hR : R = eqRelOfSet (eqRelSupport R) := by
      ext : 1; rw [rel_eq_iff_relates]; intro W α β
      rw [relates_op_type_iff, relates_eqRelOfSet_iff]
    have hS : S = eqRelOfSet (eqRelSupport S) := by
      ext : 1; rw [rel_eq_iff_relates]; intro W α β
      rw [relates_op_type_iff, relates_eqRelOfSet_iff]
    conv_rhs => rw [hR, hS]
    exact eqRelOfSet_le_iff.symm

private lemma regular_type_op : Regular (Type u)ᵒᵖ where
  hasCoequalizer_of_isKernelPair _ := inferInstance
  regularEpiIsStableUnderBaseChange := ⟨fun {_ _ _ _ _ g _ g'} hpb hreg ↦ by
    rw [MorphismProperty.regularEpi_iff, ← isRegularMono_unop_iff_isRegularEpi] at hreg ⊢
    have : IsRegularMono g.unop := hreg
    have : Mono g'.unop := Adhesive.mono_of_isPushout_of_mono_right hpb.unop
    exact IsRegularMonoCategory.regularMonoOfMono g'.unop⟩

private lemma isLUB_eqRelOrderIsoSetOp {X : Type u} (S T : EqRel (Opposite.op X)) :
    IsLUB {S, T}
      ((eqRelOrderIsoSetOp X).symm (eqRelOrderIsoSetOp X S ⊔ eqRelOrderIsoSetOp X T)) := by
  let e := eqRelOrderIsoSetOp X
  refine ⟨fun Y hY ↦ ?_, fun W hW ↦ e.symm_apply_le.mpr (sup_le
    (e.map_rel_iff.mpr (hW (Set.mem_insert S {T})))
    (e.map_rel_iff.mpr (hW (Set.mem_insert_of_mem S rfl))))⟩
  rcases hY with rfl | hY
  · exact e.le_symm_apply.mpr le_sup_left
  · exact (Set.mem_singleton_iff.mp hY) ▸ e.le_symm_apply.mpr le_sup_right

/-- The opposite category `(Type u)ᵒᵖ` of types is a regular equivalence-distributive category
(hence satisfies the trapezoid lemma and factor permutability) with nontrivial equivalence-relation
lattices (`Nontrivial (EqRel (Opposite.op (ULift Bool)))`). -/
theorem isEquivDistributive_and_nontrivial_eqRel_type_op :
    IsEquivDistributive (Type u)ᵒᵖ ∧
      IsTrapezoidCategory (Type u)ᵒᵖ ∧
      Nontrivial (EqRel (Opposite.op (ULift.{u} Bool))) ∧
      ∃ (hReg : Regular (Type u)ᵒᵖ), @IsFactorPermutable (Type u)ᵒᵖ _ hReg := by
  have hJoins : HasEqRelJoins (Type u)ᵒᵖ := fun A S T ↦ ⟨_, isLUB_eqRelOrderIsoSetOp S T⟩
  have hEd : IsEquivDistributive (Type u)ᵒᵖ := ⟨hJoins, fun A R S T ↦ by
    let e := eqRelOrderIsoSetOp A.unop
    have hsup : ∀ X Y : EqRel A, e (hJoins.sup X Y) = e X ⊔ e Y := fun X Y ↦ by
      rw [hJoins.sup_eq_of_isLUB (isLUB_eqRelOrderIsoSetOp X Y), e.apply_symm_apply]
    apply e.injective
    rw [e.map_inf, hsup S T, hsup (R ⊓ S) (R ⊓ T), e.map_inf, e.map_inf, inf_sup_left]⟩
  have hTrap : IsTrapezoidCategory (Type u)ᵒᵖ :=
    @IsEquivDistributive.isTrapezoidCategory (Type u)ᵒᵖ _ regular_type_op hEd
  have hNontriv : Nontrivial (EqRel (Opposite.op (ULift.{u} Bool))) :=
    ⟨eqRelOfSet ∅, eqRelOfSet Set.univ, fun h ↦
      (eqRelOfSet_le_iff.mp h.le) (Set.mem_univ (ULift.up true))⟩
  exact ⟨hEd, hTrap, hNontriv, regular_type_op,
    @IsTrapezoidCategory.isFactorPermutable (Type u)ᵒᵖ _ regular_type_op hTrap⟩

private lemma relates_add_preadditive {C : Type u} [Category.{v} C] [Preadditive C]
    {A W : C} [HasBinaryProduct A A] [HasPullbacks C] (R : EqRel A)
    {x₁ y₁ x₂ y₂ : W ⟶ A} (h₁ : Relates R.rel x₁ y₁) (h₂ : Relates R.rel x₂ y₂) :
    Relates R.rel (x₁ + x₂) (y₁ + y₂) := by
  obtain ⟨u₁, h₁₁, h₁₂⟩ := (relates_iff_exists R.rel x₁ y₁).mp h₁
  obtain ⟨u₂, h₂₁, h₂₂⟩ := (relates_iff_exists R.rel x₂ y₂).mp h₂
  exact (relates_iff_exists R.rel _ _).mpr
    ⟨u₁ + u₂, by rw [Preadditive.add_comp, h₁₁, h₂₁], by rw [Preadditive.add_comp, h₁₂, h₂₂]⟩

private lemma relates_sub_preadditive {C : Type u} [Category.{v} C] [Preadditive C]
    {A W : C} [HasBinaryProduct A A] [HasPullbacks C] (R : EqRel A)
    {x₁ y₁ x₂ y₂ : W ⟶ A} (h₁ : Relates R.rel x₁ y₁) (h₂ : Relates R.rel x₂ y₂) :
    Relates R.rel (x₁ - x₂) (y₁ - y₂) := by
  obtain ⟨u₁, h₁₁, h₁₂⟩ := (relates_iff_exists R.rel x₁ y₁).mp h₁
  obtain ⟨u₂, h₂₁, h₂₂⟩ := (relates_iff_exists R.rel x₂ y₂).mp h₂
  exact (relates_iff_exists R.rel _ _).mpr
    ⟨u₁ - u₂, by rw [Preadditive.sub_comp, h₁₁, h₂₁], by rw [Preadditive.sub_comp, h₁₂, h₂₂]⟩

private lemma eqRel_relComp_comm_preadditive {C : Type u} [Category.{v} C] [Regular C]
    [Preadditive C] {A : C} (R S : EqRel A) :
    relComp R.rel S.rel = relComp S.rel R.rel := by
  refine eqRel_relComp_comm_of_le ?_
  rw [rel_le_iff_relates]
  intro W x z h
  obtain ⟨E, e, he, y, hS, hR⟩ := (relates_relComp_iff S.rel R.rel x z).mp h
  let m : E ⟶ A := e ≫ x - y + e ≫ z
  have hRm : Relates R.rel (e ≫ x) m := by
    have h₁ := relates_sub_preadditive R (R.isRefl (e ≫ x)) (R.isRefl y)
    simpa only [m, sub_add_cancel] using relates_add_preadditive R h₁ hR
  have hSm : Relates S.rel m (e ≫ z) := by
    have h₁ := relates_sub_preadditive S hS (S.isRefl y)
    simpa only [m, sub_self, zero_add] using relates_add_preadditive S h₁ (S.isRefl (e ≫ z))
  exact (relates_relComp_iff R.rel S.rel x z).mpr ⟨E, e, he, m, hRm, hSm⟩

/-- Strictness witness on `ModuleCat.{u} ℤ`: `ModuleCat.{u} ℤ` is a regular category admitting
binary joins of equivalence relations (`HasEqRelJoins`) and factor permutability
(`IsFactorPermutable`), yet it fails the trapezoid lemma (`¬ IsTrapezoidCategory`) and is not
equivalence distributive (`¬ IsEquivDistributive`), confirming that the converse of factor
permutability fails. -/
theorem isFactorPermutable_and_not_isTrapezoidCategory_moduleCat_int :
    HasEqRelJoins (ModuleCat.{u} ℤ) ∧
      IsFactorPermutable (ModuleCat.{u} ℤ) ∧
      ¬ IsTrapezoidCategory (ModuleCat.{u} ℤ) ∧
      ¬ IsEquivDistributive (ModuleCat.{u} ℤ) := by
  have hJoins : HasEqRelJoins (ModuleCat.{u} ℤ) := fun A S T ↦
    ⟨EqRel.ofRelCompComm S T (eqRel_relComp_comm_preadditive S T),
      ⟨fun X hX ↦ by
          rcases Set.mem_insert_iff.mp hX with hXS | hXT
          · rw [hXS]; exact EqRel.le_ofRelCompComm_left S T _
          · rw [Set.mem_singleton_iff.mp hXT]; exact EqRel.le_ofRelCompComm_right S T _,
        fun U hU ↦ (EqRel.ofRelCompComm_le_iff S T _ U).mpr
          ⟨hU (Set.mem_insert S {T}), hU (Set.mem_insert_of_mem S rfl)⟩⟩⟩
  have hFP : IsFactorPermutable (ModuleCat.{u} ℤ) := fun _ _ E p _ ↦
    eqRel_relComp_comm_preadditive E (EqRel.kerPair p)
  have hNotTrap : ¬ IsTrapezoidCategory (ModuleCat.{u} ℤ) := by
    intro hTrap
    let Z := ModuleCat.of ℤ (ULift.{u} ℤ)
    let p₁ : Z ⨯ Z ⟶ Z := Limits.prod.fst
    let p₂ : Z ⨯ Z ⟶ Z := Limits.prod.snd
    have hRS : EqRel.kerPair p₁ ⊓ EqRel.kerPair p₂ ≤ EqRel.kerPair (p₁ - p₂) := by
      rw [EqRel.kerPair_fst_inf_kerPair_snd Z Z]; exact bot_le
    let y : Z ⟶ Z ⨯ Z := Limits.prod.lift 0 (𝟙 Z)
    have hTxy : Relates (EqRel.kerPair (p₁ - p₂)).rel (0 : Z ⟶ Z ⨯ Z) y :=
      hTrap.apply hRS ((relates_kerPairRel_iff p₂ 0 0).mpr rfl)
        ((relates_kerPairRel_iff (p₁ - p₂) 0 (Limits.diag Z)).mpr
          (by simp [p₁, p₂, Preadditive.comp_sub]))
        ((relates_kerPairRel_iff p₂ y (Limits.diag Z)).mpr (by simp [y, p₂]))
        ((relates_kerPairRel_iff p₁ 0 y).mpr (by simp [y, p₁]))
    have heq := (relates_kerPairRel_iff (p₁ - p₂) (0 : Z ⟶ Z ⨯ Z) y).mp hTxy
    have h0id : 𝟙 Z = (0 : Z ⟶ Z) := by simpa [y, p₁, p₂, Preadditive.comp_sub] using heq
    have hval : ULift.up (1 : ℤ) = (0 : ULift.{u} ℤ) :=
      congrArg (fun f : Z ⟶ Z ↦ f (ULift.up (1 : ℤ))) h0id
    exact absurd (congrArg ULift.down hval) (by decide)
  exact ⟨hJoins, hFP, hNotTrap, fun hEd ↦ hNotTrap hEd.isTrapezoidCategory⟩

end Benchmarks

end Papers.arxiv_2401_05325
