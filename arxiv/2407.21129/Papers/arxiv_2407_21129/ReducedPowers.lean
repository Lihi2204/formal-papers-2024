module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Paré, "Taut functors and the
   difference operator", arXiv:2407.21129, https://arxiv.org/abs/2407.21129, DOI:
   https://doi.org/10.70930/tac/6c9naj3e. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Filtered.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import Mathlib.Order.Filter.Germ.Basic
public import Papers.arxiv_2407_21129.PolynomialAndDividedPower
public import Papers.arxiv_2407_21129.TautColimits

import Mathlib.CategoryTheory.Limits.FilteredColimitCommutesFiniteLimit
import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Products
import Mathlib.CategoryTheory.Limits.Types.Coproducts
import Mathlib.CategoryTheory.Limits.Types.Filtered
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.CategoryTheory.Limits.Yoneda

/-!
# Reduced Power Functors and Their Taut Transformations

Formalization of Section 2.4 (`Section2.tex`, lines 600–1055)
of Robert Paré, *Taut functors and the difference operator* (`arXiv:2407.21129`).

## Main declarations

* **Power functors and group actions**:
  - `powerAutHom`, `powerAutHom_hom_app`, `powerAutHom_inv_app`.
* **Colimit and germ formulations of reduced powers**:
  - `FilterSetCat`, `reducedPowerDiagram`, `reducedPowerColimit`, `reducedPowerColimit_def`,
    `preservesFiniteLimits_reducedPowerColimit`, `instPreservesFiniteLimitsReducedPowerColimit`,
    `isTaut_reducedPowerColimit`, `reducedPowerColimitBotIso`, `reducedPowerGerm`,
    `reducedPowerGerm_obj`, `reducedPowerGerm_map_apply`, `reducedPowerColimitIsoGerm`,
    `preservesFiniteLimits_reducedPowerGerm`, `instPreservesFiniteLimitsReducedPowerGerm`,
    `isTaut_reducedPowerGerm`, `instIsTautReducedPowerGerm`, `reducedPowerGerm_bot_isEmpty`,
    `subsingleton_reducedPowerGerm_bot`, `not_isTaut_reducedPowerGerm_bot`.
* **Principal vs. non-principal reduced powers**:
  - `reducedPowerPrincipalIso`, `reducedPowerColimitPrincipalIso`,
    `not_iso_sigma_groupQuotient_of_not_principal`,
    `not_iso_colimit_sigma_groupQuotient_of_not_principal`.
* **Natural transformations between reduced powers and tautness**:
  - `RedPowTendsto`, `redPowTendstoSetoid`, `reducedPowerHom`, `reducedPowerHom_app_coe`,
    `reducedPowerHomEquiv`, `reducedPowerColimitHomEquiv`, `mem_range_reducedPowerGerm_map_iff`,
    `mem_range_reducedPowerGerm_map_val_iff`, `isTautNatTrans_reducedPowerHom_iff`,
    `isTautNatTrans_reducedPowerColimitHom_iff`.

## Source correspondence

* `Section2.tex` (`\label{SSec-RedPow}`, lines 600–1055):
  - `\label{Def-Filt}` & `\label{Def-}` (lines 620–684): `FilterSetCat`, `reducedPowerDiagram`,
    `reducedPowerColimit`, `preservesFiniteLimits_reducedPowerColimit`,
    `isTaut_reducedPowerColimit`.
  - Quotient-of-powers vs. colimit comparison and improper filter counterexample (lines 686–785):
    `reducedPowerGerm`, `reducedPowerColimitBotIso`, `reducedPowerColimitIsoGerm`,
    `preservesFiniteLimits_reducedPowerGerm`, `isTaut_reducedPowerGerm`,
    `reducedPowerGerm_bot_isEmpty`, `subsingleton_reducedPowerGerm_bot`,
    `not_isTaut_reducedPowerGerm_bot`.
  - Principal filters and non-representability as generalized symmetric power series
    (lines 787–858): `reducedPowerPrincipalIso`, `reducedPowerColimitPrincipalIso`,
    `not_iso_sigma_groupQuotient_of_not_principal`,
    `not_iso_colimit_sigma_groupQuotient_of_not_principal`.
  - `\label{Prop-RedTransf}` (lines 887–905): `RedPowTendsto`, `redPowTendstoSetoid`,
    `reducedPowerHom`, `reducedPowerHomEquiv`, `reducedPowerColimitHomEquiv`.
  - `\label{Lem-RedPowMonos}` (lines 919–948): `mem_range_reducedPowerGerm_map_iff`,
    `mem_range_reducedPowerGerm_map_val_iff`.
  - `\label{Prop-RedPowTautTransf}` (lines 951–1042): `isTautNatTrans_reducedPowerHom_iff`,
    `isTautNatTrans_reducedPowerColimitHom_iff`.

## Formalization Notes

* **Typographical note on `\label{Prop-RedPowTautTransf}` (`arXiv:2407.21129`, `Section2.tex`,
  lines 955–957)**: The prose describes $\phi \colon B \to A$ as mapping elements of
  $\mathcal{G}$ to elements of $\mathcal{F}$ by inverse image, whereas $\phi^{-1}$ pulls back
  elements of $\mathcal{F}$ to elements of $\mathcal{G}$ (as stated in `\label{Prop-RedTransf}`
  at lines 897–899) and the direct image condition in lines 966–968 maps elements of
  $\mathcal{G}$ to elements of $\mathcal{F}$. `isTautNatTrans_reducedPowerHom_iff` takes
  `Filter.Tendsto φ 𝒢 ℱ`.
-/

@[expose] public section

namespace Papers.arxiv_2407_21129

open CategoryTheory CategoryTheory.Category CategoryTheory.Functor CategoryTheory.Limits

section PowerFunctors

universe v u

/-- Natural action of a group `G` on `powerFunctor E` induced by a left `G`-action on `E`. -/
def powerAutHom (G E : Type u) [Group G] [MulAction G E] :
    G →* Aut (powerFunctor.{u, u} E) where
  toFun g := Aut.of
    { hom := { app := fun _ ↦ ↾(fun φ e ↦ φ (g⁻¹ • e)), naturality := fun _ _ _ ↦ rfl }
      inv := { app := fun _ ↦ ↾(fun φ e ↦ φ (g • e)), naturality := fun _ _ _ ↦ rfl }
      hom_inv_id := by
        ext X φ; refine funext fun e ↦ ?_
        change φ (g⁻¹ • (g • e)) = φ e; rw [inv_smul_smul]
      inv_hom_id := by
        ext X φ; refine funext fun e ↦ ?_
        change φ (g • (g⁻¹ • e)) = φ e; rw [smul_inv_smul] }
  map_one' := by
    ext X φ; refine funext fun e ↦ ?_
    change φ ((1 : G)⁻¹ • e) = φ e; rw [inv_one, one_smul]
  map_mul' g h := by
    ext X φ; refine funext fun e ↦ ?_
    change φ ((g * h)⁻¹ • e) = φ (h⁻¹ • (g⁻¹ • e)); rw [mul_inv_rev, mul_smul]

lemma powerAutHom_hom_app (G E : Type u) [Group G] [MulAction G E] (g : G) (X : Type u)
    (φ : E → X) (e : E) :
    ((powerAutHom G E g).asIso.hom.app X φ) e = φ (g⁻¹ • e) := by
  dsimp [powerAutHom]; rfl

lemma powerAutHom_inv_app (G E : Type u) [Group G] [MulAction G E] (g : G) (X : Type u)
    (φ : E → X) (e : E) :
    ((powerAutHom G E g).asIso.inv.app X φ) e = φ (g • e) := by
  dsimp [powerAutHom]; rfl

@[instance_reducible]
private def powerMulAction (G E X : Type u) [Group G] [MulAction G E] :
    MulAction G ((powerFunctor E).obj X) where
  smul g φ e := φ (g⁻¹ • e)
  one_smul φ := funext fun e ↦ by change φ (1⁻¹ • e) = φ e; rw [inv_one, one_smul]
  mul_smul g h φ := funext fun e ↦ by
    change φ ((g * h)⁻¹ • e) = φ (h⁻¹ • g⁻¹ • e); rw [mul_inv_rev, mul_smul]

end PowerFunctors

section ReducedPowerColimitAndGerm

universe u

/-- Poset of sets belonging to a filter `ℱ : Filter A`, ordered by reverse inclusion (`⊇`). -/
@[ext] structure FilterSetCat {A : Type u} (ℱ : Filter A) : Type u where
  /-- The underlying subset of `A`. -/
  carrier : Set A
  /-- Witness that `carrier` belongs to `ℱ`. -/
  mem_filter : carrier ∈ ℱ

instance instPartialOrderFilterSetCat {A : Type u} (ℱ : Filter A) :
    PartialOrder (FilterSetCat ℱ) where
  le B₁ B₂ := B₂.carrier ⊆ B₁.carrier
  le_refl _ _ hx := hx
  le_trans _ _ _ h₁₂ h₂₃ _ hx := h₁₂ (h₂₃ hx)
  le_antisymm _ _ h₁₂ h₂₁ := FilterSetCat.ext (Set.Subset.antisymm h₂₁ h₁₂)

@[simp] lemma filterSetCat_le_iff {A : Type u} {ℱ : Filter A} (B₁ B₂ : FilterSetCat ℱ) :
    B₁ ≤ B₂ ↔ B₂.carrier ⊆ B₁.carrier := Iff.rfl

instance instSemilatticeSupFilterSetCat {A : Type u} (ℱ : Filter A) :
    SemilatticeSup (FilterSetCat ℱ) where
  sup B₁ B₂ := ⟨B₁.carrier ∩ B₂.carrier, Filter.inter_mem B₁.mem_filter B₂.mem_filter⟩
  le_sup_left _ _ := Set.inter_subset_left
  le_sup_right _ _ := Set.inter_subset_right
  sup_le _ _ _ h₁ h₂ := Set.subset_inter h₁ h₂

instance instOrderBotFilterSetCat {A : Type u} (ℱ : Filter A) :
    OrderBot (FilterSetCat ℱ) where
  bot := ⟨Set.univ, Filter.univ_mem⟩
  bot_le _ := Set.subset_univ _

instance instIsFilteredFilterSetCat {A : Type u} (ℱ : Filter A) :
    IsFiltered (FilterSetCat ℱ) := inferInstance

/-- The diagram `B ↦ powerFunctor B.carrier` over `FilterSetCat ℱ`. -/
def reducedPowerDiagram {A : Type u} (ℱ : Filter A) : FilterSetCat ℱ ⥤ (Type u ⥤ Type u) where
  obj B := powerFunctor B.carrier
  map h := { app := fun _ ↦ ↾(fun φ x ↦ φ ⟨x.1, (leOfHom h) x.2⟩), naturality := fun _ _ _ ↦ rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

lemma reducedPowerDiagram_obj {A : Type u} (ℱ : Filter A) (B : FilterSetCat ℱ) :
    (reducedPowerDiagram ℱ).obj B = powerFunctor B.carrier := rfl

@[simp] lemma reducedPowerDiagram_map_app_apply {A : Type u} (ℱ : Filter A)
    {B₁ B₂ : FilterSetCat ℱ} (h : B₁ ⟶ B₂) (X : Type u) (φ : B₁.carrier → X)
    (x : B₂.carrier) :
    ((reducedPowerDiagram ℱ).map h).app X φ x = φ ⟨x.1, (leOfHom h) x.2⟩ := rfl

/-- The reduced power functor `X ↦ colim_{B ∈ ℱ} X^B` defined as a filtered colimit. -/
noncomputable def reducedPowerColimit {A : Type u} (ℱ : Filter A) : Type u ⥤ Type u :=
  colimit (reducedPowerDiagram ℱ)

theorem reducedPowerColimit_def {A : Type u} (ℱ : Filter A) :
    reducedPowerColimit ℱ = colimit (reducedPowerDiagram ℱ) := rfl

/-- For every filter `ℱ` (proper or improper), `reducedPowerColimit ℱ` preserves finite limits
(is left exact). -/
theorem preservesFiniteLimits_reducedPowerColimit {A : Type u} (ℱ : Filter A) :
    PreservesFiniteLimits (reducedPowerColimit ℱ) := by
  have : PreservesFiniteLimits (reducedPowerDiagram ℱ).flip :=
    preservesFiniteLimits_of_evaluation _ fun B ↦
      preservesFiniteLimits_of_natIso
        (NatIso.ofComponents (fun _ ↦ TypeCat.homEquiv.toIso) (fun _ ↦ rfl) :
          coyoneda.obj (Opposite.op (B.carrier : Type u)) ≅
            (reducedPowerDiagram ℱ).flip ⋙ (evaluation (FilterSetCat ℱ) (Type u)).obj B)
  exact preservesFiniteLimits_of_natIso (colimitIsoFlipCompColim (reducedPowerDiagram ℱ)).symm

/-- Typeclass instance witnessing that `reducedPowerColimit ℱ` preserves finite limits. -/
instance instPreservesFiniteLimitsReducedPowerColimit {A : Type u} (ℱ : Filter A) :
    PreservesFiniteLimits (reducedPowerColimit ℱ) :=
  preservesFiniteLimits_reducedPowerColimit ℱ

/-- For every filter `ℱ` (proper or improper), `reducedPowerColimit ℱ` is taut. -/
theorem isTaut_reducedPowerColimit {A : Type u} (ℱ : Filter A) :
    IsTaut (reducedPowerColimit ℱ) :=
  isTaut_colimit_of_isFilteredOrEmpty (reducedPowerDiagram ℱ) fun _ ↦ isTaut_powerFunctor _

instance instIsTautReducedPowerColimit {A : Type u} (ℱ : Filter A) :
    IsTaut (reducedPowerColimit ℱ) := isTaut_reducedPowerColimit ℱ

/-- For the improper filter `⊥`, `reducedPowerColimit ⊥` is naturally isomorphic to the constant
functor with value `PUnit`. -/
@[no_expose] noncomputable def reducedPowerColimitBotIso (A : Type u) :
    reducedPowerColimit (⊥ : Filter A) ≅ (Functor.const (Type u)).obj PUnit.{u + 1} := by
  let c : Cocone (reducedPowerDiagram (⊥ : Filter A)) :=
    { pt := (Functor.const (Type u)).obj PUnit.{u + 1}
      ι := { app := fun _ ↦ { app := fun _ ↦ ↾fun _ ↦ PUnit.unit }
             naturality := fun _ _ _ ↦ rfl } }
  have hc (X : Type u) : IsColimit (((evaluation (Type u) (Type u)).obj X).mapCocone c) := by
    refine Types.FilteredColimit.isColimitOf' _ _ (fun _ ↦ ?_) (fun B φ₁ φ₂ _ ↦ ?_)
    · exact ⟨⟨∅, Filter.mem_bot⟩, fun a ↦ False.elim a.2, rfl⟩
    · refine ⟨⟨∅, Filter.mem_bot⟩, homOfLE (Set.empty_subset _), ?_⟩
      dsimp; funext ⟨_, ha⟩; exact False.elim ha
  refine NatIso.ofComponents (fun X ↦ ?_) (fun {X Y} f ↦ by ext _; rfl)
  exact (isColimitOfPreserves ((evaluation (Type u) (Type u)).obj X)
    (colimit.isColimit (reducedPowerDiagram (⊥ : Filter A)))).coconePointUniqueUpToIso (hc X)

/-- The germ-based reduced power functor `X ↦ Filter.Germ ℱ X`. -/
def reducedPowerGerm {A : Type u} (ℱ : Filter A) : Type u ⥤ Type u where
  obj X := Filter.Germ ℱ X
  map f := ↾(Filter.Germ.map f)
  map_id _ := by ext x; exact x.inductionOn fun _ ↦ rfl
  map_comp _ _ := by ext x; exact x.inductionOn fun _ ↦ rfl

lemma reducedPowerGerm_obj {A : Type u} (ℱ : Filter A) (X : Type u) :
    (reducedPowerGerm ℱ).obj X = Filter.Germ ℱ X := rfl

@[simp] lemma reducedPowerGerm_map_apply {A : Type u} (ℱ : Filter A) {X Y : Type u} (f : X ⟶ Y)
    (g : Filter.Germ ℱ X) : (reducedPowerGerm ℱ).map f g = Filter.Germ.map f g := rfl

private noncomputable def extendFromFilterSet {A X : Type u} {ℱ : Filter A} [ℱ.NeBot]
    (B : FilterSetCat ℱ) (φ : B.carrier → X) : A → X := by
  classical
  exact fun a ↦ if ha : a ∈ B.carrier then φ ⟨a, ha⟩ else
    φ ⟨(Filter.nonempty_of_mem B.mem_filter).some, (Filter.nonempty_of_mem B.mem_filter).some_mem⟩

private noncomputable def reducedPowerGermCocone {A : Type u} (ℱ : Filter A) [ℱ.NeBot] :
    Cocone (reducedPowerDiagram ℱ) where
  pt := reducedPowerGerm ℱ
  ι :=
    { app := fun B ↦
        { app := fun _ ↦ ↾(fun φ ↦ (extendFromFilterSet B φ : Filter.Germ ℱ _))
          naturality := fun {X Y} f ↦ by
            ext φ; refine Filter.Germ.coe_eq.2 (Filter.mem_of_superset B.mem_filter fun a ha ↦ ?_)
            change extendFromFilterSet B (fun x ↦ f (φ x)) a = f (extendFromFilterSet B φ a)
            simp [extendFromFilterSet, ha] }
      naturality := fun {B₁ B₂} h ↦ by
        ext X φ; refine Filter.Germ.coe_eq.2 (Filter.mem_of_superset B₂.mem_filter fun a ha ↦ ?_)
        change extendFromFilterSet B₂ (fun x ↦ φ ⟨x.1, (leOfHom h) x.2⟩) a =
          extendFromFilterSet B₁ φ a
        have ha₁ : a ∈ B₁.carrier := (leOfHom h) ha
        simp [extendFromFilterSet, ha, ha₁] }

private noncomputable def reducedPowerGermIsColimitPointwise {A : Type u} (ℱ : Filter A)
    [ℱ.NeBot] (X : Type u) :
    IsColimit (((evaluation (Type u) (Type u)).obj X).mapCocone (reducedPowerGermCocone ℱ)) := by
  refine Types.FilteredColimit.isColimitOf' _ _ (fun g ↦ ?_) (fun B φ₁ φ₂ hEq ↦ ?_)
  · induction g using Filter.Germ.inductionOn with
    | _ f =>
      refine ⟨⟨Set.univ, Filter.univ_mem⟩, fun a ↦ f a.1, (Filter.Germ.coe_eq.2 ?_).symm⟩
      exact Filter.Eventually.of_forall fun a ↦ by
        change extendFromFilterSet ⟨Set.univ, Filter.univ_mem⟩ (fun x ↦ f x.1) a = f a
        simp [extendFromFilterSet]
  · have hAE : { a : A | extendFromFilterSet B φ₁ a = extendFromFilterSet B φ₂ a } ∈ ℱ :=
      Filter.Germ.coe_eq.1 hEq
    refine ⟨⟨B.carrier ∩ { a : A | extendFromFilterSet B φ₁ a = extendFromFilterSet B φ₂ a },
      Filter.inter_mem B.mem_filter hAE⟩, homOfLE Set.inter_subset_left, ?_⟩
    dsimp; funext ⟨a, haB, haEq⟩; change φ₁ ⟨a, haB⟩ = φ₂ ⟨a, haB⟩
    simpa [extendFromFilterSet, haB] using haEq

/-- For every proper filter `ℱ` (`[ℱ.NeBot]`), the colimit and germ reduced power functors are
naturally isomorphic. -/
@[no_expose] noncomputable def reducedPowerColimitIsoGerm {A : Type u} (ℱ : Filter A) [ℱ.NeBot] :
    reducedPowerColimit ℱ ≅ reducedPowerGerm ℱ := by
  refine NatIso.ofComponents (fun X ↦ ?_) (fun {X Y} f ↦ ?_)
  · exact (isColimitOfPreserves ((evaluation (Type u) (Type u)).obj X)
      (colimit.isColimit (reducedPowerDiagram ℱ))).coconePointUniqueUpToIso
        (reducedPowerGermIsColimitPointwise ℱ X)
  · let hcX := isColimitOfPreserves ((evaluation (Type u) (Type u)).obj X)
      (colimit.isColimit (reducedPowerDiagram ℱ))
    let hcY := isColimitOfPreserves ((evaluation (Type u) (Type u)).obj Y)
      (colimit.isColimit (reducedPowerDiagram ℱ))
    refine hcX.hom_ext fun B ↦ ?_
    have h₁ : (colimit.ι (reducedPowerDiagram ℱ) B).app X ≫
        (hcX.coconePointUniqueUpToIso (reducedPowerGermIsColimitPointwise ℱ X)).hom =
      ((reducedPowerGermCocone ℱ).ι.app B).app X :=
      hcX.comp_coconePointUniqueUpToIso_hom (reducedPowerGermIsColimitPointwise ℱ X) B
    have h₃ : (colimit.ι (reducedPowerDiagram ℱ) B).app Y ≫
        (hcY.coconePointUniqueUpToIso (reducedPowerGermIsColimitPointwise ℱ Y)).hom =
      ((reducedPowerGermCocone ℱ).ι.app B).app Y :=
      hcY.comp_coconePointUniqueUpToIso_hom (reducedPowerGermIsColimitPointwise ℱ Y) B
    have hDiagNat : (colimit.ι (reducedPowerDiagram ℱ) B).app X ≫
          (colimit (reducedPowerDiagram ℱ)).map f =
        ((reducedPowerDiagram ℱ).obj B).map f ≫ (colimit.ι (reducedPowerDiagram ℱ) B).app Y :=
      ((colimit.ι (reducedPowerDiagram ℱ) B).naturality f).symm
    have hGermNat : ((reducedPowerDiagram ℱ).obj B).map f ≫
          ((reducedPowerGermCocone ℱ).ι.app B).app Y =
        ((reducedPowerGermCocone ℱ).ι.app B).app X ≫ (reducedPowerGerm ℱ).map f :=
      ((reducedPowerGermCocone ℱ).ι.app B).naturality f
    have hStep1 : ((colimit.ι (reducedPowerDiagram ℱ) B).app X ≫
          (colimit (reducedPowerDiagram ℱ)).map f) ≫
          (hcY.coconePointUniqueUpToIso (reducedPowerGermIsColimitPointwise ℱ Y)).hom =
        ((reducedPowerGermCocone ℱ).ι.app B).app X ≫ (reducedPowerGerm ℱ).map f := by
      rw [hDiagNat, Category.assoc, h₃, hGermNat]
    have hStep2 : ((colimit.ι (reducedPowerDiagram ℱ) B).app X ≫
          (hcX.coconePointUniqueUpToIso (reducedPowerGermIsColimitPointwise ℱ X)).hom) ≫
          (reducedPowerGerm ℱ).map f =
        ((reducedPowerGermCocone ℱ).ι.app B).app X ≫ (reducedPowerGerm ℱ).map f :=
      congrArg (· ≫ (reducedPowerGerm ℱ).map f) h₁
    change (colimit.ι (reducedPowerDiagram ℱ) B).app X ≫ (colimit (reducedPowerDiagram ℱ)).map f ≫
        (hcY.coconePointUniqueUpToIso (reducedPowerGermIsColimitPointwise ℱ Y)).hom =
      (colimit.ι (reducedPowerDiagram ℱ) B).app X ≫
        (hcX.coconePointUniqueUpToIso (reducedPowerGermIsColimitPointwise ℱ X)).hom ≫
        (reducedPowerGerm ℱ).map f
    exact (Category.assoc _ _ _).symm.trans
      (hStep1.trans (hStep2.symm.trans (Category.assoc _ _ _)))

/-- For every proper filter `ℱ` (`[ℱ.NeBot]`), `reducedPowerGerm ℱ` preserves finite limits
(is left exact). -/
theorem preservesFiniteLimits_reducedPowerGerm {A : Type u} (ℱ : Filter A) [ℱ.NeBot] :
    PreservesFiniteLimits (reducedPowerGerm ℱ) :=
  preservesFiniteLimits_of_natIso (reducedPowerColimitIsoGerm ℱ)

/-- Typeclass instance witnessing that `reducedPowerGerm ℱ` preserves finite limits. -/
instance instPreservesFiniteLimitsReducedPowerGerm {A : Type u} (ℱ : Filter A) [ℱ.NeBot] :
    PreservesFiniteLimits (reducedPowerGerm ℱ) :=
  preservesFiniteLimits_reducedPowerGerm ℱ

theorem isTaut_reducedPowerGerm {A : Type u} (ℱ : Filter A) [ℱ.NeBot] :
    IsTaut (reducedPowerGerm ℱ) := IsTaut.of_iso (reducedPowerColimitIsoGerm ℱ).symm

instance instIsTautReducedPowerGerm {A : Type u} (ℱ : Filter A) [ℱ.NeBot] :
    IsTaut (reducedPowerGerm ℱ) := isTaut_reducedPowerGerm ℱ

theorem reducedPowerGerm_bot_isEmpty (A : Type u) [Nonempty A] :
    IsEmpty ((reducedPowerGerm (⊥ : Filter A)).obj (ULift.{u} Empty)) :=
  ⟨fun g ↦ g.inductionOn fun f ↦ (f (Classical.arbitrary A)).down.elim⟩

theorem subsingleton_reducedPowerGerm_bot (A X : Type u) :
    Subsingleton ((reducedPowerGerm (⊥ : Filter A)).obj X) :=
  ⟨fun a b ↦ a.inductionOn fun f ↦ b.inductionOn fun g ↦
    Filter.Germ.coe_eq.2 (Filter.mem_bot : { x : A | f x = g x } ∈ (⊥ : Filter A))⟩

/-- For any nonempty `A`, the germ-based reduced power functor at `⊥` is not taut. -/
theorem not_isTaut_reducedPowerGerm_bot (A : Type u) [Nonempty A] :
    ¬ IsTaut (reducedPowerGerm (⊥ : Filter A)) := by
  intro ht
  let f : PUnit.{u + 1} ⟶ ULift.{u} Bool := ↾fun _ ↦ ULift.up true
  let g : PUnit.{u + 1} ⟶ ULift.{u} Bool := ↾fun _ ↦ ULift.up false
  let fst : ULift.{u} Empty ⟶ PUnit.{u + 1} := ↾fun x ↦ x.down.elim
  let snd : ULift.{u} Empty ⟶ PUnit.{u + 1} := ↾fun x ↦ x.down.elim
  have : Mono g := (ofHom_mono_iff_injective _).2 fun _ _ _ ↦ Subsingleton.elim _ _
  have hpb : IsPullback fst snd f g := (Types.isPullback_iff _ _ _ _).2
    ⟨by ext x; exact x.down.elim, fun x ↦ x.down.elim,
      fun _ _ h ↦ False.elim (Bool.false_ne_true (congrArg ULift.down h).symm)⟩
  have hFpb := IsTaut.map_isPullback (F := reducedPowerGerm (⊥ : Filter A)) hpb
  have := subsingleton_reducedPowerGerm_bot A (ULift.{u} Bool)
  let c : Filter.Germ (⊥ : Filter A) PUnit.{u + 1} := (fun _ : A ↦ PUnit.unit)
  obtain ⟨z, _, _⟩ := Types.exists_of_isPullback hFpb c c (Subsingleton.elim _ _)
  exact (reducedPowerGerm_bot_isEmpty A).false z

end ReducedPowerColimitAndGerm

section PrincipalVsNonPrincipal

universe u

/-- For nonempty `s : Set A`, `reducedPowerGerm (Filter.principal s)` is naturally isomorphic to
`powerFunctor s`. -/
@[no_expose] noncomputable def reducedPowerPrincipalIso {A : Type u} {s : Set A}
    (hs : s.Nonempty) : reducedPowerGerm (Filter.principal s) ≅ powerFunctor s := by
  classical
  let eqv (X : Type u) : Filter.Germ (Filter.principal s) X ≃ (↥s → X) :=
    { toFun := fun g ↦ Quotient.liftOn' g (fun f x ↦ f x.1) fun _ _ h ↦
        funext fun ⟨_, ha⟩ ↦ (Filter.eventuallyEq_principal.1 h) ha
      invFun := fun φ ↦
        ((fun a ↦ if ha : a ∈ s then φ ⟨a, ha⟩ else φ ⟨hs.some, hs.some_mem⟩ : A → X) :
          Filter.Germ (Filter.principal s) X)
      left_inv := fun g ↦ g.inductionOn fun f ↦ Filter.Germ.coe_eq.2
        (Filter.eventuallyEq_principal.2 fun x hx ↦ by
          change (if ha : x ∈ s then f x else _) = f x; rw [dite_eq_left hx])
      right_inv := fun φ ↦ funext fun ⟨x, hx⟩ ↦ by
        change (if ha : x ∈ s then φ ⟨x, ha⟩ else _) = φ ⟨x, hx⟩; rw [dite_eq_left hx] }
  exact NatIso.ofComponents (fun X ↦ Equiv.toIso (eqv X))
    (fun _ ↦ by ext g; exact g.inductionOn fun _ ↦ rfl)

/-- For any `s : Set A`, `reducedPowerColimit (Filter.principal s)` is naturally isomorphic to
`powerFunctor s`. -/
@[no_expose] noncomputable def reducedPowerColimitPrincipalIso {A : Type u} (s : Set A) :
    reducedPowerColimit (Filter.principal s) ≅ powerFunctor s := by
  by_cases hs : s.Nonempty
  · have : (Filter.principal s).NeBot := Filter.principal_neBot_iff.2 hs
    exact reducedPowerColimitIsoGerm (Filter.principal s) ≪≫ reducedPowerPrincipalIso hs
  · rw [Set.not_nonempty_iff_eq_empty] at hs; subst hs; rw [Filter.principal_empty]
    let eqv (X : Type u) : PUnit.{u + 1} ≃ (↥(∅ : Set A) → X) :=
      { toFun := fun _ x ↦ False.elim x.2, invFun := fun _ ↦ PUnit.unit,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ funext fun x ↦ False.elim x.2 }
    refine reducedPowerColimitBotIso A ≪≫ NatIso.ofComponents (fun X ↦ Equiv.toIso (eqv X))
      (fun _ ↦ by ext _; funext x; exact False.elim x.2)

private lemma sInter_mem_of_natIso_powerFunctor {A B : Type u} {ℱ : Filter A}
    (e : reducedPowerGerm ℱ ≅ powerFunctor B) : ⋂₀ ℱ.sets ∈ ℱ := by
  classical
  let J : Type u := FilterSetCat ℱ
  let Y : J → Type u := fun _ ↦ ULift.{u} Bool
  let π (j : J) : (∀ k : J, Y k) ⟶ Y j := ↾(fun f ↦ f j)
  let h₁ : A → ∀ j : J, Y j := fun _ _ ↦ ULift.up true
  let h₂ : A → ∀ j : J, Y j := fun a j ↦ if a ∈ j.carrier then ULift.up true else ULift.up false
  have hcomp (j : J) :
      (reducedPowerGerm ℱ).map (π j) ((h₁ : A → ∀ j : J, Y j) : Filter.Germ ℱ _) =
        (reducedPowerGerm ℱ).map (π j) ((h₂ : A → ∀ j : J, Y j) : Filter.Germ ℱ _) := by
    refine Filter.Germ.coe_eq.2 (Filter.mem_of_superset j.mem_filter fun a ha ↦ ?_)
    change ULift.up true = if a ∈ j.carrier then ULift.up true else ULift.up false; simp [ha]
  have heq : ((h₁ : A → ∀ j : J, Y j) : Filter.Germ ℱ (∀ j : J, Y j)) =
      ((h₂ : A → ∀ j : J, Y j) : Filter.Germ ℱ (∀ j : J, Y j)) := by
    apply (e.app (∀ j : J, Y j)).toEquiv.injective; funext b j
    have hj := congrArg (e.hom.app (Y j)) (hcomp j)
    have hnat₁ := (ConcreteCategory.congr_hom (e.hom.naturality (π j))
      ((h₁ : A → ∀ k : J, Y k) : Filter.Germ ℱ (∀ k : J, Y k))).symm
    have hnat₂ := (ConcreteCategory.congr_hom (e.hom.naturality (π j))
      ((h₂ : A → ∀ k : J, Y k) : Filter.Germ ℱ (∀ k : J, Y k))).symm
    exact congrFun (hnat₁.trans (hj.trans hnat₂.symm)) b
  refine Filter.mem_of_superset (Filter.Germ.coe_eq.1 heq) fun a ha S hS ↦ ?_
  have hja := congrFun ha ⟨S, hS⟩
  change ULift.up true = (if a ∈ S then ULift.up true else ULift.up false) at hja
  by_contra hnot; simp [hnot] at hja

private lemma unique_index_of_natIso_sigma_groupQuotient {A : Type u} {ℱ : Filter A}
    {I : Type u} {G : I → Type u} [∀ i, Group (G i)] {B : I → Type u} [∀ i, MulAction (G i) (B i)]
    (e : reducedPowerGerm ℱ ≅
      ∐ fun i : I ↦ groupQuotientFunctor (powerFunctor (B i)) (powerAutHom (G i) (B i))) :
    Nonempty (Unique I) := by
  let F : I → Type u ⥤ Type u := fun i ↦
    groupQuotientFunctor (powerFunctor (B i)) (powerAutHom (G i) (B i))
  let : Unique ((reducedPowerGerm ℱ).obj PUnit.{u + 1}) :=
    ⟨⟨((fun _ : A ↦ PUnit.unit) : Filter.Germ ℱ PUnit.{u + 1})⟩, fun z ↦
      z.inductionOn fun _ ↦ Filter.Germ.coe_eq.2 (Filter.Eventually.of_forall fun _ ↦ rfl)⟩
  have hq (i : I) : Unique ((F i).obj PUnit.{u + 1}) := by
    let eqv := @groupQuotientEquiv (G i) _ (Type u) _ (powerFunctor (B i))
      (powerAutHom (G i) (B i)) PUnit.{u + 1} (powerMulAction (G i) (B i) _)
      (fun g x ↦ funext fun e ↦ powerAutHom_hom_app (G i) (B i) g PUnit.{u + 1} x e)
    refine ⟨⟨eqv (@Quotient.mk _ (@MulAction.orbitRel _ _ _
      (powerMulAction (G i) (B i) _)) fun _ ↦ PUnit.unit)⟩, fun y ↦ ?_⟩
    obtain ⟨q, rfl⟩ := eqv.surjective y; refine congrArg eqv ?_
    induction q using Quotient.inductionOn with
    | _ φ => have : φ = fun _ ↦ PUnit.unit := rfl; rw [this]
  let sigIso : (∐ F).obj PUnit.{u + 1} ≅ Σ i : I, (F i).obj PUnit.{u + 1} :=
    sigmaObjIso F PUnit.{u + 1} ≪≫ Types.coproductIso fun i ↦ (F i).obj PUnit.{u + 1}
  let eP : (reducedPowerGerm ℱ).obj PUnit.{u + 1} ≃ Σ i : I, (F i).obj PUnit.{u + 1} :=
    (e.app PUnit.{u + 1}).toEquiv.trans sigIso.toEquiv
  let p₀ : Σ i : I, (F i).obj PUnit.{u + 1} := eP default
  refine ⟨⟨⟨p₀.1⟩, fun i ↦ congrArg Sigma.fst (eP.symm.injective (Subsingleton.elim
    (eP.symm ⟨i, (hq i).default⟩) (eP.symm p₀)))⟩⟩

private lemma trivial_smul_of_natIso_groupQuotient {A G B : Type u} [Group G] [MulAction G B]
    {ℱ : Filter A}
    (e : reducedPowerGerm ℱ ≅ groupQuotientFunctor (powerFunctor B) (powerAutHom G B))
    (g : G) (b : B) : g • b = b := by
  let F : Type u ⥤ Type u := groupQuotientFunctor (powerFunctor B) (powerAutHom G B)
  let p := groupQuotientProj (powerFunctor B) (powerAutHom G B)
  let prodGerm : (reducedPowerGerm ℱ).obj (B × B) →
      (reducedPowerGerm ℱ).obj B × (reducedPowerGerm ℱ).obj B :=
    fun z ↦ ((reducedPowerGerm ℱ).map (↾Prod.fst) z, (reducedPowerGerm ℱ).map (↾Prod.snd) z)
  have hprodGermInj : Function.Injective prodGerm := fun z₁ z₂ hz ↦ by
    induction z₁ using Filter.Germ.inductionOn with
    | _ f₁ =>
      induction z₂ using Filter.Germ.inductionOn with
      | _ f₂ =>
        have hfst : ((Prod.fst ∘ f₁ : A → B) : Filter.Germ ℱ B) = (Prod.fst ∘ f₂ : A → B) :=
          congrArg Prod.fst hz
        have hsnd : ((Prod.snd ∘ f₁ : A → B) : Filter.Germ ℱ B) = (Prod.snd ∘ f₂ : A → B) :=
          congrArg Prod.snd hz
        rw [Filter.Germ.coe_eq] at hfst hsnd
        refine Filter.Germ.coe_eq.2 ?_
        filter_upwards [hfst, hsnd] with a ha₁ ha₂
        exact Prod.ext ha₁ ha₂
  let prodF : F.obj (B × B) → F.obj B × F.obj B :=
    fun z ↦ (F.map (↾Prod.fst) z, F.map (↾Prod.snd) z)
  have hprodFInj : Function.Injective prodF := fun z₁ z₂ hz ↦ by
    apply (e.app (B × B)).toEquiv.symm.injective; apply hprodGermInj
    have hnat₁ (z) := (NatTrans.naturality_apply e.inv (↾(Prod.fst : B × B → B)) z).symm
    have hnat₂ (z) := (NatTrans.naturality_apply e.inv (↾(Prod.snd : B × B → B)) z).symm
    exact Prod.ext ((hnat₁ z₁).trans ((congrArg (e.inv.app B) (congrArg Prod.fst hz)).trans
      (hnat₁ z₂).symm))
      ((hnat₂ z₁).trans ((congrArg (e.inv.app B) (congrArg Prod.snd hz)).trans (hnat₂ z₂).symm))
  let φ₁ : (powerFunctor B).obj (B × B) := fun x ↦ (x, x)
  let φ₂ : (powerFunctor B).obj (B × B) := fun x ↦ (g⁻¹ • x, x)
  have hfst : F.map (↾Prod.fst) (p.app (B × B) φ₁) = F.map (↾Prod.fst) (p.app (B × B) φ₂) := by
    have h₁ := (NatTrans.naturality_apply p (↾(Prod.fst : B × B → B)) φ₁).symm
    have h₂ := (NatTrans.naturality_apply p (↾(Prod.fst : B × B → B)) φ₂).symm
    have haut := groupQuotientProj_aut_apply (powerFunctor B) (powerAutHom G B) g B (id : B → B)
    have hfun : (powerAutHom G B g).asIso.hom.app B (id : B → B) = fun x ↦ g⁻¹ • x :=
      funext fun x ↦ powerAutHom_hom_app G B g B id x
    rw [hfun] at haut
    exact h₁.trans (haut.symm.trans h₂.symm)
  have hsnd : F.map (↾Prod.snd) (p.app (B × B) φ₁) = F.map (↾Prod.snd) (p.app (B × B) φ₂) :=
    (NatTrans.naturality_apply p (↾(Prod.snd : B × B → B)) φ₁).symm.trans
      (NatTrans.naturality_apply p (↾(Prod.snd : B × B → B)) φ₂)
  have hpEq : p.app (B × B) φ₁ = p.app (B × B) φ₂ := hprodFInj (Prod.ext hfst hsnd)
  have heqv := @groupQuotientEquiv_symm_proj G _ (Type u) _ (powerFunctor B) (powerAutHom G B)
    (B × B) (powerMulAction G B (B × B))
    (fun h ψ ↦ funext fun x ↦ powerAutHom_hom_app G B h (B × B) ψ x)
  obtain ⟨σ, hσ⟩ := Quotient.exact ((heqv φ₁).symm.trans ((congrArg _ hpEq).trans (heqv φ₂)))
  have hσ₁ : σ⁻¹ • b = b := congrArg Prod.snd (congrFun hσ b)
  have hσ₂ : g⁻¹ • (σ⁻¹ • b) = b := congrArg Prod.fst (congrFun hσ b)
  rw [hσ₁] at hσ₂
  calc
    g • b = g • (g⁻¹ • b) := by rw [hσ₂]
    _ = b := smul_inv_smul g b

/-- If `ℱ : Filter A` is non-principal, then `reducedPowerGerm ℱ` is not naturally isomorphic to
any generalized symmetric power series `∐ i : I, X^{B_i} / G_i`. -/
theorem not_iso_sigma_groupQuotient_of_not_principal {A : Type u} (ℱ : Filter A)
    (hnp : ¬ ∃ s : Set A, ℱ = Filter.principal s)
    (I : Type u) (G : I → Type u) [∀ i, Group (G i)]
    (B : I → Type u) [∀ i, MulAction (G i) (B i)] :
    IsEmpty (reducedPowerGerm ℱ ≅
      ∐ fun i : I ↦ groupQuotientFunctor (powerFunctor (B i)) (powerAutHom (G i) (B i))) := by
  refine ⟨fun e ↦ ?_⟩
  obtain ⟨huniq⟩ := unique_index_of_natIso_sigma_groupQuotient e
  let i₀ : I := huniq.default
  let F : I → Type u ⥤ Type u := fun i ↦
    groupQuotientFunctor (powerFunctor (B i)) (powerAutHom (G i) (B i))
  have hisoι : IsIso (Sigma.ι F i₀) := by
    refine ⟨⟨Sigma.desc fun i ↦ eqToHom (congrArg F (huniq.uniq i)), by simp, ?_⟩⟩
    refine Sigma.hom_ext _ _ fun i ↦ ?_; rw [huniq.uniq i]; dsimp [i₀]; simp
  let e₀ : reducedPowerGerm ℱ ≅ F i₀ := e ≪≫ (asIso (Sigma.ι F i₀)).symm
  have htriv : ∀ (g : G i₀) (b : B i₀), g • b = b := trivial_smul_of_natIso_groupQuotient e₀
  let proj := groupQuotientProj (powerFunctor (B i₀)) (powerAutHom (G i₀) (B i₀))
  have hisoProj : IsIso proj := by
    rw [NatTrans.isIso_iff_isIso_app]; intro X
    let hcompat : ∀ (k : G i₀) (ψ : (powerFunctor (B i₀)).obj X),
        ((powerAutHom (G i₀) (B i₀) k).asIso.hom.app X) ψ =
          @SMul.smul (G i₀) _ (powerMulAction (G i₀) (B i₀) X).toSMul k ψ :=
      fun k ψ ↦ funext fun x ↦ powerAutHom_hom_app (G i₀) (B i₀) k X ψ x
    let eqv := @groupQuotientEquiv (G i₀) _ (Type u) _ (powerFunctor (B i₀))
      (powerAutHom (G i₀) (B i₀)) X (powerMulAction (G i₀) (B i₀) X) hcompat
    refine (isIso_iff_bijective _).2 ⟨fun φ₁ φ₂ h ↦ ?_, fun y ↦ ?_⟩
    · have heqv := @groupQuotientEquiv_symm_proj (G i₀) _ (Type u) _ (powerFunctor (B i₀))
        (powerAutHom (G i₀) (B i₀)) X (powerMulAction (G i₀) (B i₀) X) hcompat
      obtain ⟨k, hk⟩ := Quotient.exact ((heqv φ₁).symm.trans ((congrArg _ h).trans (heqv φ₂)))
      funext b
      have hkb : φ₂ (k⁻¹ • b) = φ₁ b := congrFun hk b
      rw [htriv k⁻¹ b] at hkb; exact hkb.symm
    · obtain ⟨q, rfl⟩ := eqv.surjective y
      exact q.inductionOn fun φ ↦ ⟨φ, rfl⟩
  let e₁ : reducedPowerGerm ℱ ≅ powerFunctor (B i₀) := e₀ ≪≫ (asIso proj).symm
  have hsInter : ⋂₀ ℱ.sets ∈ ℱ := sInter_mem_of_natIso_powerFunctor e₁
  exact hnp ⟨⋂₀ ℱ.sets, le_antisymm (Filter.le_principal_iff.2 hsInter) fun S hS ↦
    Filter.mem_principal.2 (Set.sInter_subset_of_mem hS)⟩

/-- Colimit form of `not_iso_sigma_groupQuotient_of_not_principal`. -/
theorem not_iso_colimit_sigma_groupQuotient_of_not_principal {A : Type u} (ℱ : Filter A)
    (hnp : ¬ ∃ s : Set A, ℱ = Filter.principal s)
    (I : Type u) (G : I → Type u) [∀ i, Group (G i)]
    (B : I → Type u) [∀ i, MulAction (G i) (B i)] :
    IsEmpty (reducedPowerColimit ℱ ≅
      ∐ fun i : I ↦ groupQuotientFunctor (powerFunctor (B i)) (powerAutHom (G i) (B i))) := by
  have : ℱ.NeBot := ⟨fun hbot ↦ hnp ⟨∅, hbot.trans Filter.principal_empty.symm⟩⟩
  exact ⟨fun e ↦ (not_iso_sigma_groupQuotient_of_not_principal ℱ hnp I G B).false
    ((reducedPowerColimitIsoGerm ℱ).symm ≪≫ e)⟩

end PrincipalVsNonPrincipal

section NaturalTransformationsAndTautness

universe u

/-- Functions `φ : B → A` satisfying `Filter.Tendsto φ 𝒢 ℱ`. -/
abbrev RedPowTendsto {A B : Type u} (ℱ : Filter A) (𝒢 : Filter B) : Type u :=
  { φ : B → A // Filter.Tendsto φ 𝒢 ℱ }

/-- Equivalence relation identifying `φ, ψ : RedPowTendsto ℱ 𝒢` when `φ =ᶠ[𝒢] ψ`. -/
@[instance_reducible]
def redPowTendstoSetoid {A B : Type u} (ℱ : Filter A) (𝒢 : Filter B) :
    Setoid (RedPowTendsto ℱ 𝒢) where
  r φ ψ := φ.1 =ᶠ[𝒢] ψ.1
  iseqv := ⟨fun _ ↦ Filter.EventuallyEq.rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Natural transformation `reducedPowerGerm ℱ ⟶ reducedPowerGerm 𝒢` induced by
`φ : B → A` with `Filter.Tendsto φ 𝒢 ℱ`. -/
def reducedPowerHom {A B : Type u} {ℱ : Filter A} {𝒢 : Filter B}
    (φ : B → A) (hφ : Filter.Tendsto φ 𝒢 ℱ) :
    reducedPowerGerm ℱ ⟶ reducedPowerGerm 𝒢 where
  app _ := ↾(fun g ↦ g.compTendsto φ hφ)
  naturality _ _ m := by ext g; exact g.inductionOn fun _ ↦ rfl

@[simp] lemma reducedPowerHom_app_coe {A B X : Type u} {ℱ : Filter A} {𝒢 : Filter B}
    (φ : B → A) (hφ : Filter.Tendsto φ 𝒢 ℱ) (f : A → X) :
    (reducedPowerHom φ hφ).app X (f : Filter.Germ ℱ X) =
      ((f ∘ φ : B → X) : Filter.Germ 𝒢 X) := rfl

lemma reducedPowerHom_congr {A B : Type u} {ℱ : Filter A} {𝒢 : Filter B}
    {φ ψ : B → A} (hφ : Filter.Tendsto φ 𝒢 ℱ) (hψ : Filter.Tendsto ψ 𝒢 ℱ) (hEq : φ =ᶠ[𝒢] ψ) :
    reducedPowerHom φ hφ = reducedPowerHom ψ hψ := by
  ext X g; exact g.inductionOn fun f ↦ Filter.Germ.coe_eq.2 (hEq.fun_comp f)

/-- For `[ℱ.NeBot]`, natural transformations `reducedPowerGerm ℱ ⟶ reducedPowerGerm 𝒢` are in
bijection with `Quotient (redPowTendstoSetoid ℱ 𝒢)`. -/
@[no_expose] noncomputable def reducedPowerHomEquiv {A B : Type u} (ℱ : Filter A) (𝒢 : Filter B)
    [ℱ.NeBot] :
    (reducedPowerGerm ℱ ⟶ reducedPowerGerm 𝒢) ≃ Quotient (redPowTendstoSetoid ℱ 𝒢) := by
  classical
  let toFunAux (t : reducedPowerGerm ℱ ⟶ reducedPowerGerm 𝒢) : RedPowTendsto ℱ 𝒢 :=
    let idGerm : Filter.Germ ℱ A := (id : A → A)
    let φ : B → A := (t.app A idGerm).out
    have hφ_rep : (φ : Filter.Germ 𝒢 A) = t.app A idGerm := Quotient.out_eq (t.app A idGerm)
    ⟨φ, fun A₀ hA₀ ↦ by
      obtain ⟨a₀, ha₀⟩ := Filter.nonempty_of_mem hA₀
      let f₀ : A → ↥A₀ := fun a ↦ if ha : a ∈ A₀ then ⟨a, ha⟩ else ⟨a₀, ha₀⟩
      have hLift : (reducedPowerGerm ℱ).map (↾(Subtype.val : A₀ → A))
          ((f₀ : A → ↥A₀) : Filter.Germ ℱ ↥A₀) = idGerm :=
        Filter.Germ.coe_eq.2 (Filter.mem_of_superset hA₀ fun a ha ↦ by
          dsimp [f₀]; simp [ha])
      have hNat := NatTrans.naturality_apply t (↾(Subtype.val : A₀ → A))
        ((f₀ : A → ↥A₀) : Filter.Germ ℱ ↥A₀)
      have hEq : (φ : Filter.Germ 𝒢 A) =
          (reducedPowerGerm 𝒢).map (↾(Subtype.val : A₀ → A))
            (t.app ↥A₀ ((f₀ : A → ↥A₀) : Filter.Germ ℱ ↥A₀)) :=
        hφ_rep.trans ((congrArg (t.app A) hLift.symm).trans hNat)
      let ψ : B → ↥A₀ := (t.app ↥A₀ ((f₀ : A → ↥A₀) : Filter.Germ ℱ ↥A₀)).out
      have hψ_rep : (ψ : Filter.Germ 𝒢 ↥A₀) =
          t.app ↥A₀ ((f₀ : A → ↥A₀) : Filter.Germ ℱ ↥A₀) := Quotient.out_eq _
      rw [← hψ_rep, reducedPowerGerm_map_apply, Filter.Germ.map_coe, Filter.Germ.coe_eq] at hEq
      exact hEq.mono fun b hb ↦ by rw [hb]; exact (ψ b).2⟩
  refine
    { toFun := fun t ↦ Quotient.mk (redPowTendstoSetoid ℱ 𝒢) (toFunAux t)
      invFun := Quotient.lift (fun φ ↦ reducedPowerHom φ.1 φ.2)
        fun _ _ h ↦ reducedPowerHom_congr _ _ h
      left_inv := fun t ↦ by
        ext X g; refine g.inductionOn fun f ↦ ?_
        have hNat := NatTrans.naturality_apply t (↾f) ((id : A → A) : Filter.Germ ℱ A)
        have hid : (reducedPowerGerm ℱ).map (↾f) ((id : A → A) : Filter.Germ ℱ A) =
            (f : Filter.Germ ℱ X) := rfl
        have hφ_rep : ((toFunAux t).1 : Filter.Germ 𝒢 A) =
            t.app A ((id : A → A) : Filter.Germ ℱ A) := Quotient.out_eq _
        calc
          (reducedPowerHom (toFunAux t).1 (toFunAux t).2).app X (f : Filter.Germ ℱ X)
              = (reducedPowerGerm 𝒢).map (↾f) ((toFunAux t).1 : Filter.Germ 𝒢 A) := rfl
          _ = (reducedPowerGerm 𝒢).map (↾f) (t.app A ((id : A → A) : Filter.Germ ℱ A)) := by
            rw [hφ_rep]
          _ = t.app X (f : Filter.Germ ℱ X) := by rw [← hNat, hid]
      right_inv := Quotient.ind fun ⟨φ, hφ⟩ ↦ Quotient.sound <| Filter.Germ.coe_eq.1 <|
        Quotient.out_eq ((reducedPowerHom φ hφ).app A ((id : A → A) : Filter.Germ ℱ A)) }

/-- Colimit form of `reducedPowerHomEquiv`. -/
@[no_expose] noncomputable def reducedPowerColimitHomEquiv {A B : Type u} (ℱ : Filter A)
    (𝒢 : Filter B) [ℱ.NeBot] [𝒢.NeBot] :
    (reducedPowerColimit ℱ ⟶ reducedPowerColimit 𝒢) ≃ Quotient (redPowTendstoSetoid ℱ 𝒢) :=
  let eIso : (reducedPowerColimit ℱ ⟶ reducedPowerColimit 𝒢) ≃
      (reducedPowerGerm ℱ ⟶ reducedPowerGerm 𝒢) :=
    { toFun := fun t ↦ (reducedPowerColimitIsoGerm ℱ).inv ≫ t ≫ (reducedPowerColimitIsoGerm 𝒢).hom
      invFun := fun t ↦
        (reducedPowerColimitIsoGerm ℱ).hom ≫ t ≫ (reducedPowerColimitIsoGerm 𝒢).inv
      left_inv := fun t ↦ by simp
      right_inv := fun t ↦ by simp }
  eIso.trans (reducedPowerHomEquiv ℱ 𝒢)

/-- For `[ℱ.NeBot]` and any `z : Y → X`, a germ `[f]` lies in the image of
`(reducedPowerGerm ℱ).map (↾z)` iff `f` restricts to a map `A₀ → Y` on some `A₀ ∈ ℱ`. -/
theorem mem_range_reducedPowerGerm_map_iff {A X Y : Type u} (ℱ : Filter A) [ℱ.NeBot]
    (z : Y → X) (f : A → X) :
    (f : Filter.Germ ℱ X) ∈ Set.range ((reducedPowerGerm ℱ).map (↾z)) ↔
      ∃ A₀ ∈ ℱ, ∃ g : ↥A₀ → Y, ∀ a : ↥A₀, z (g a) = f a.1 := by
  classical
  constructor
  · rintro ⟨h, hh⟩
    induction h using Filter.Germ.inductionOn with
    | _ h₀ => exact ⟨{ a : A | z (h₀ a) = f a }, Filter.Germ.coe_eq.1 hh, fun a ↦ h₀ a.1,
        fun a ↦ a.2⟩
  · rintro ⟨A₀, hA₀, g, hg⟩
    obtain ⟨a₀, ha₀⟩ := Filter.nonempty_of_mem hA₀
    let gBar : A → Y := fun a ↦ if ha : a ∈ A₀ then g ⟨a, ha⟩ else g ⟨a₀, ha₀⟩
    refine ⟨(gBar : Filter.Germ ℱ Y), Filter.Germ.coe_eq.2 ?_⟩
    exact Filter.mem_of_superset hA₀ fun a ha ↦ by simp [gBar, ha, hg ⟨a, ha⟩]

/-- Subset specialization of `mem_range_reducedPowerGerm_map_iff`. -/
theorem mem_range_reducedPowerGerm_map_val_iff {A X : Type u} (ℱ : Filter A) [ℱ.NeBot]
    (s : Set X) (f : A → X) :
    (f : Filter.Germ ℱ X) ∈ Set.range ((reducedPowerGerm ℱ).map (↾(Subtype.val : s → X))) ↔
      f ⁻¹' s ∈ ℱ := by
  rw [mem_range_reducedPowerGerm_map_iff]
  refine ⟨fun ⟨A₀, hA₀, g, hg⟩ ↦ Filter.mem_of_superset hA₀ fun a ha ↦ ?_,
    fun hf ↦ ⟨f ⁻¹' s, hf, fun a ↦ ⟨f a.1, a.2⟩, fun _ ↦ rfl⟩⟩
  change f a ∈ s; rw [← hg ⟨a, ha⟩]; exact (g ⟨a, ha⟩).2

/-- For `[𝒢.NeBot]` and `φ : B → A` with `Filter.Tendsto φ 𝒢 ℱ`, `reducedPowerHom φ hφ` is taut
if and only if `φ` maps elements of `𝒢` to elements of `ℱ` by direct image. -/
theorem isTautNatTrans_reducedPowerHom_iff {A B : Type u} {ℱ : Filter A} {𝒢 : Filter B}
    [𝒢.NeBot] (φ : B → A) (hφ : Filter.Tendsto φ 𝒢 ℱ) :
    IsTautNatTrans (reducedPowerHom φ hφ) ↔ ∀ B₀ ∈ 𝒢, φ '' B₀ ∈ ℱ := by
  have : ℱ.NeBot := hφ.neBot
  rw [isTautNatTrans_types_iff_of_preservesMonomorphisms]
  constructor
  · intro h B₀ hB₀
    have hRHS : ((id : A → A) : Filter.Germ ℱ A) ∈ (reducedPowerHom φ hφ).app A ⁻¹'
        Set.range ((reducedPowerGerm 𝒢).map (↾(Subtype.val : φ '' B₀ → A))) := by
      change ((id ∘ φ : B → A) : Filter.Germ 𝒢 A) ∈
        Set.range ((reducedPowerGerm 𝒢).map (↾(Subtype.val : φ '' B₀ → A)))
      rw [mem_range_reducedPowerGerm_map_val_iff]
      exact Filter.mem_of_superset hB₀ (Set.subset_preimage_image φ B₀)
    rw [← h (φ '' B₀), mem_range_reducedPowerGerm_map_val_iff] at hRHS
    exact hRHS
  · intro himg Y s; ext g; refine g.inductionOn fun f ↦ ?_
    change ((f : Filter.Germ ℱ Y) ∈
        Set.range ((reducedPowerGerm ℱ).map (↾(Subtype.val : s → Y)))) ↔
      ((f ∘ φ : B → Y) : Filter.Germ 𝒢 Y) ∈
        Set.range ((reducedPowerGerm 𝒢).map (↾(Subtype.val : s → Y)))
    rw [mem_range_reducedPowerGerm_map_val_iff, mem_range_reducedPowerGerm_map_val_iff]
    exact ⟨fun hf ↦ hφ hf, fun hfφ ↦
      Filter.mem_of_superset (himg ((f ∘ φ) ⁻¹' s) hfφ) (Set.image_preimage_subset φ (f ⁻¹' s))⟩

/-- Colimit form of `isTautNatTrans_reducedPowerHom_iff`. -/
theorem isTautNatTrans_reducedPowerColimitHom_iff {A B : Type u} {ℱ : Filter A} {𝒢 : Filter B}
    [𝒢.NeBot] (φ : B → A) (hφ : Filter.Tendsto φ 𝒢 ℱ) :
    IsTautNatTrans ((@reducedPowerColimitIsoGerm A ℱ hφ.neBot).hom ≫
        reducedPowerHom φ hφ ≫ (reducedPowerColimitIsoGerm 𝒢).inv) ↔
      ∀ B₀ ∈ 𝒢, φ '' B₀ ∈ ℱ := by
  have : ℱ.NeBot := hφ.neBot
  let eF := reducedPowerColimitIsoGerm ℱ; let eG := reducedPowerColimitIsoGerm 𝒢
  have hiff : IsTautNatTrans (eF.hom ≫ reducedPowerHom φ hφ ≫ eG.inv) ↔
      IsTautNatTrans (reducedPowerHom φ hφ) :=
    ⟨fun ht ↦ IsTautNatTrans.of_iso eF eG (by simp) ht,
      fun hred ↦ IsTautNatTrans.of_iso eF.symm eG.symm (by simp) hred⟩
  exact hiff.trans (isTautNatTrans_reducedPowerHom_iff φ hφ)

end NaturalTransformationsAndTautness

end Papers.arxiv_2407_21129
