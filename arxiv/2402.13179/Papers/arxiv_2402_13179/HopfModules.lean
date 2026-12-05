module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathan Corbyn, Lukas Heidemann, Nick Hu,
   Chiara Sarti, Calin Tataru, Jamie Vicary, "homotopy.io: a proof assistant for
   finitely-presented globular $n$-categories", arXiv:2402.13179 (v1),
   https://arxiv.org/abs/2402.13179. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.CategoryTheory.Monoidal.Convolution
public import Mathlib.CategoryTheory.Monoidal.Hopf_
public import TauCeti.CategoryTheory.Monoidal.Mod.Free.Basic

/-!
# Hopf Algebras, Left Hopf Modules, and the Coinvariant Idempotent

This module formalizes the first part of Appendix A (`\label{sec:casestudy}`) of
`arXiv:2402.13179v1` (*homotopy.io: a proof assistant for finitely-presented globular
$n$-categories*), establishing the braided monoidal theory of Hopf algebras, left $H$-Hopf modules,
free Hopf modules, and the coinvariant projection $\nu$:

1. **Antipode Interaction Lemmas**:
   - `\label{lemma:hopf_unitantipode}` (`hopf_unit_antipode` and its dual `hopf_antipode_counit`):
     for any Hopf algebra `H` in a braided monoidal category `C`, `η[H] ≫ 𝒮[H] = η[H]` and
     `𝒮[H] ≫ ε[H] = ε[H]`.
   - `\label{lemma:hopf_mulantipode}` (`hopf_comul_antipode` and its dual `hopf_mul_antipode`):
     `Δ[H] ≫ (β_ H H).hom ≫ (𝒮[H] ⊗ₘ 𝒮[H]) = 𝒮[H] ≫ Δ[H]` and
     `μ[H] ≫ 𝒮[H] = (𝒮[H] ⊗ₘ 𝒮[H]) ≫ (β_ H H).hom ≫ μ[H]`.
2. **Left $H$-Hopf Modules and Free Hopf Modules**:
   - `LeftHopfModObj H M`, `IsLeftHopfModHom H f`, and the bundled category `LeftHopfMod H` of
     left `H`-Hopf modules in a braided monoidal category `C` (`\label{fig:hopfmodulelaws}`).
   - `freeLeftHopfModObj H B` and `LeftHopfMod.free H B`: the free left `H`-Hopf module `H ⊗ B`
     on any object `B : C`, together with `freeLeftHopfModObj_smul_eq_freeMod` bridging to
     `TauCeti.freeMod`.
3. **The Coinvariant Idempotent and Action/Coaction Trivialization**:
   - `coinvariantMap H M` (`\label{fig:coninvmap}`): the endomorphism
     `ν := ϕ[H, M] ≫ (𝒮[H] ▷ M) ≫ γ[H, M] : M ⟶ M`.
   - `\label{lemma:hopf_idempotency}` (`coinvariantMap_coact`, `coinvariantMap_idem`, and the dual
     action absorption `smul_coinvariantMap`):
     `ν ≫ ϕ[H, M] = ν ≫ (λ_ M).inv ≫ (η[H] ▷ M)` (`\label{fig:hopfidemplemma}`), `ν ≫ ν = ν`,
     and `γ[H, M] ≫ ν = (ε[H] ▷ M) ≫ (λ_ M).hom ≫ ν`.

## Main declarations

- `Papers.«arxiv-2402.13179».hopf_unit_antipode`,
  `Papers.«arxiv-2402.13179».hopf_antipode_counit`,
  `Papers.«arxiv-2402.13179».hopf_comul_antipode`,
  `Papers.«arxiv-2402.13179».hopf_mul_antipode`
- `Papers.«arxiv-2402.13179».LeftHopfModObj`,
  `Papers.«arxiv-2402.13179».IsLeftHopfModHom`,
  `Papers.«arxiv-2402.13179».LeftHopfMod`,
  `Papers.«arxiv-2402.13179».freeLeftHopfModObj`,
  `Papers.«arxiv-2402.13179».LeftHopfMod.free`
- `Papers.«arxiv-2402.13179».coinvariantMap`,
  `Papers.«arxiv-2402.13179».coinvariantMap_coact`,
  `Papers.«arxiv-2402.13179».coinvariantMap_idem`,
  `Papers.«arxiv-2402.13179».smul_coinvariantMap`

## Source correspondence

- `\label{lemma:hopf_unitantipode}` (`main.tex:735`,
  `\label{fig:hopf_unitantipode}`, and dual at `main.tex:767`):
  `Papers.«arxiv-2402.13179».hopf_unit_antipode`,
  `Papers.«arxiv-2402.13179».hopf_antipode_counit`.
- `\label{lemma:hopf_mulantipode}` (`main.tex:747`,
  `\label{fig:hopfantipodelemma}`, and dual at `main.tex:767`):
  `Papers.«arxiv-2402.13179».hopf_comul_antipode`,
  `Papers.«arxiv-2402.13179».hopf_mul_antipode`.
- `\label{fig:hopfmodulelaws}` (`main.tex:769-782`):
  `Papers.«arxiv-2402.13179».LeftHopfModObj`,
  `Papers.«arxiv-2402.13179».IsLeftHopfModHom`,
  `Papers.«arxiv-2402.13179».LeftHopfMod`,
  `Papers.«arxiv-2402.13179».freeLeftHopfModObj`,
  `Papers.«arxiv-2402.13179».freeLeftHopfModObj_smul_eq_freeMod`,
  `Papers.«arxiv-2402.13179».LeftHopfMod.free`.
- `\label{lemma:hopf_idempotency}` (`main.tex:794`,
  `\label{fig:coninvmap}`, `\label{fig:hopfidemplemma}`):
  `Papers.«arxiv-2402.13179».coinvariantMap`,
  `Papers.«arxiv-2402.13179».coinvariantMap_coact`,
  `Papers.«arxiv-2402.13179».coinvariantMap_idem`,
  `Papers.«arxiv-2402.13179».smul_coinvariantMap`.
-/

@[expose] public section

universe v u

namespace Papers.arxiv_2402_13179

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj HopfObj ModObj MonoidalLeftAction

/-! ### 1. Hopf Algebra Antipode Lemmas -/

section HopfAlgebraLemmas

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [BraidedCategory.{v} C]

/-- For a Hopf algebra `H` in a braided monoidal category `C`, the antipode fixes the unit
(`η[H] ≫ 𝒮[H] = η[H]`), proved by introducing a left unit, applying unit-comultiplication
compatibility, cancelling the antipode loop, and eliminating the unit-counit pair. -/
theorem hopf_unit_antipode (H : C) [HopfObj H] :
    η[H] ≫ 𝒮[H] = η[H] := by
  calc
    η[H] ≫ 𝒮[H]
      = (λ_ (𝟙_ C)).inv ≫ (η[H] ▷ 𝟙_ C) ≫ (H ◁ (η[H] ≫ 𝒮[H])) ≫ μ[H] := by
          rw [← whisker_exchange_assoc, ← leftUnitor_inv_naturality_assoc,
            MonObj.one_mul, Iso.inv_hom_id, Category.comp_id]
    _ = (λ_ (𝟙_ C)).inv ≫ (η[H] ⊗ₘ η[H]) ≫ (H ◁ 𝒮[H]) ≫ μ[H] := by
          rw [tensorHom_def, whiskerLeft_comp_assoc, Category.assoc]
    _ = η[H] ≫ Δ[H] ≫ (H ◁ 𝒮[H]) ≫ μ[H] := by
          rw [Bimon.one_comul_assoc H]
    _ = (η[H] ≫ ε[H]) ≫ η[H] := by
          rw [HopfObj.antipode_right H, Category.assoc]
    _ = η[H] := by
          rw [BimonObj.one_counit H, Category.id_comp]

/-- Dual to `hopf_unit_antipode`: for a Hopf algebra `H` in a braided monoidal category `C`, the
counit absorbs the antipode (`𝒮[H] ≫ ε[H] = ε[H]`). -/
theorem hopf_antipode_counit (H : C) [HopfObj H] :
    𝒮[H] ≫ ε[H] = ε[H] := by
  calc
    𝒮[H] ≫ ε[H]
      = Δ[H] ≫ (H ◁ 𝒮[H]) ≫ (ε[H] ⊗ₘ ε[H]) ≫ (λ_ (𝟙_ C)).hom := by
          rw [tensorHom_def, Category.assoc, whisker_exchange_assoc,
            ComonObj.counit_comul_assoc H, ← whiskerLeft_comp_assoc,
            leftUnitor_naturality, Iso.inv_hom_id_assoc]
    _ = Δ[H] ≫ (H ◁ 𝒮[H]) ≫ μ[H] ≫ ε[H] := by
          rw [← Bimon.mul_counit H]
    _ = ε[H] ≫ (η[H] ≫ ε[H]) := by
          rw [HopfObj.antipode_right_assoc H]
    _ = ε[H] := by
          rw [BimonObj.one_counit H, Category.comp_id]

/-- For a Hopf algebra `H` in a braided monoidal category `C`, the antipode is a braided comonoid
antihomomorphism: `Δ[H] ≫ (β_ H H).hom ≫ (𝒮[H] ⊗ₘ 𝒮[H]) = 𝒮[H] ≫ Δ[H]`. -/
theorem hopf_comul_antipode (H : C) [HopfObj H] :
    Δ[H] ≫ (β_ H H).hom ≫ (𝒮[H] ⊗ₘ 𝒮[H]) = 𝒮[H] ≫ Δ[H] := by
  symm
  apply Conv.ofHom.injective
  apply left_inv_eq_right_inv (M := Conv H (H ⊗ H)) (a := Conv.ofHom Δ[H])
  · apply Conv.asHom.injective
    rw [Conv.asHom_mul, Conv.asHom_one]
    simp only [Conv.asHom_ofHom, comp_whiskerRight, tensor_whiskerLeft,
      MonObj.tensorObj.mul_def, MonObj.tensorObj.one_def, tensorμ,
      Category.assoc, Iso.inv_hom_id_assoc]
    exact HopfObj.antipode_comul₁ H
  · apply Conv.asHom.injective
    rw [Conv.asHom_mul, Conv.asHom_one]
    simp only [Conv.asHom_ofHom, whiskerLeft_comp, tensor_whiskerLeft,
      MonObj.tensorObj.mul_def, MonObj.tensorObj.one_def, tensorμ,
      Category.assoc, Iso.inv_hom_id_assoc]
    exact HopfObj.antipode_comul₂ H

/-- Dual to `hopf_comul_antipode`: for a Hopf algebra `H` in a braided monoidal category `C`, the
antipode is a braided monoid antihomomorphism:
`μ[H] ≫ 𝒮[H] = (𝒮[H] ⊗ₘ 𝒮[H]) ≫ (β_ H H).hom ≫ μ[H]`. -/
theorem hopf_mul_antipode (H : C) [HopfObj H] :
    μ[H] ≫ 𝒮[H] = (𝒮[H] ⊗ₘ 𝒮[H]) ≫ (β_ H H).hom ≫ μ[H] :=
  HopfObj.mul_antipode H

/-- Auxiliary braided Hopf identity on `H` isolating the antipode loop after reassociating
comultiplication and applying `hopf_comul_antipode`:
`Δ[H] ≫ ((𝒮[H] ≫ Δ[H]) ▷ H) ≫ (α_ H H H).hom ≫ (H ◁ (β_ H H).hom) ≫ (α_ H H H).inv ≫
  (μ[H] ▷ H) = 𝒮[H] ≫ (λ_ H).inv ≫ (η[H] ▷ H)`. -/
theorem hopf_antipode_comul_braiding_mul (H : C) [HopfObj H] :
    Δ[H] ≫ ((𝒮[H] ≫ Δ[H]) ▷ H) ≫ (α_ H H H).hom ≫ (H ◁ (β_ H H).hom) ≫
      (α_ H H H).inv ≫ (μ[H] ▷ H) =
    𝒮[H] ≫ (λ_ H).inv ≫ (η[H] ▷ H) := by
  rw [← hopf_comul_antipode H]
  simp only [comp_whiskerRight, Category.assoc]
  have h1 :
      ((𝒮[H] ⊗ₘ 𝒮[H]) ▷ H) ≫ (α_ H H H).hom ≫ (H ◁ (β_ H H).hom) ≫
        (α_ H H H).inv ≫ (μ[H] ▷ H) =
      (α_ H H H).hom ≫ (H ◁ (β_ H H).hom) ≫ (α_ H H H).inv ≫
        (((𝒮[H] ▷ H) ≫ μ[H]) ▷ H) ≫ (H ◁ 𝒮[H]) := by
    rw [tensorHom_def, comp_whiskerRight, Category.assoc,
      associator_naturality_middle_assoc]
    slice_lhs 3 4 =>
      rw [← whiskerLeft_comp, BraidedCategory.braiding_naturality_left, whiskerLeft_comp]
    slice_lhs 4 5 =>
      rw [associator_inv_naturality_right]
    slice_lhs 5 6 =>
      rw [whisker_exchange]
    rw [associator_naturality_left_assoc]
    slice_lhs 2 3 =>
      rw [← whisker_exchange]
    slice_lhs 3 4 =>
      rw [associator_inv_naturality_left]
    simp only [comp_whiskerRight, Category.assoc]
  rw [h1]
  have h2 :
      ((β_ H H).hom ▷ H) ≫ (α_ H H H).hom ≫ (H ◁ (β_ H H).hom) ≫ (α_ H H H).inv =
      (α_ H H H).hom ≫ (β_ H (H ⊗ H)).hom := by
    rw [← BraidedCategory.hexagon_forward_assoc, Iso.hom_inv_id, Category.comp_id]
  slice_lhs 3 6 => rw [h2]
  slice_lhs 1 3 => rw [← ComonObj.comul_assoc H]
  slice_lhs 2 3 => rw [BraidedCategory.braiding_naturality_right]
  slice_lhs 3 4 =>
    rw [← comp_whiskerRight, HopfObj.antipode_left H, comp_whiskerRight]
  slice_lhs 2 3 => rw [← BraidedCategory.braiding_naturality_right]
  slice_lhs 1 2 => rw [ComonObj.comul_counit H]
  simp only [braiding_tensorUnit_right, Category.assoc, Iso.inv_hom_id_assoc]
  rw [← whisker_exchange, ← leftUnitor_inv_naturality_assoc]

end HopfAlgebraLemmas

/-! ### 2. Left $H$-Hopf Modules and Free Hopf Modules -/

section LeftHopfMod

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [BraidedCategory.{v} C]

/-- A left `H`-Hopf module structure on an object `M : C` over a bialgebra `H : C` in a braided
monoidal category `C` consists of a left `H`-module action `smul : H ⊗ M ⟶ M` (`ModObj H M`) and a
left `H`-comodule coaction `coact : M ⟶ H ⊗ M` satisfying coassociativity, counitality, and the
braided action-coaction compatibility law. -/
class LeftHopfModObj (H M : C) [BimonObj H] extends ModObj H M where
  /-- The left `H`-coaction morphism `ϕ : M ⟶ H ⊗ M`. -/
  coact : M ⟶ H ⊗ M
  /-- Coassociativity of the left coaction:
  `coact ≫ (H ◁ coact) = coact ≫ (Δ[H] ▷ M) ≫ (α_ H H M).hom`. -/
  coact_coassoc (H M) :
    coact ≫ (H ◁ coact) = coact ≫ (Δ[H] ▷ M) ≫ (α_ H H M).hom := by cat_disch
  /-- Counitality of the left coaction: `coact ≫ (ε[H] ▷ M) = (λ_ M).inv`. -/
  coact_counit (H M) :
    coact ≫ (ε[H] ▷ M) = (λ_ M).inv := by cat_disch
  /-- Braided compatibility between action and coaction:
  `smul ≫ coact = (Δ[H] ⊗ₘ coact) ≫ tensorμ H H H M ≫ (μ[H] ⊗ₘ smul)`. -/
  act_coact_comm (H M) :
    smul ≫ coact =
      (Δ[H] ⊗ₘ coact) ≫ tensorμ H H H M ≫ (μ[H] ⊗ₘ smul) := by cat_disch

namespace LeftHopfModObj

attribute [reassoc (attr := simp)] coact_coassoc coact_counit
attribute [reassoc] act_coact_comm

/-- Scoped notation `ϕ[H,Y]` for the left coaction `LeftHopfModObj.coact (H := H) (M := Y)`. -/
scoped notation "ϕ[" H "," Y "]" => LeftHopfModObj.coact (H := H) (M := Y)

/-- Flipped coassociativity for a left `H`-Hopf module `M`:
`ϕ[H,M] ≫ (Δ[H] ▷ M) = ϕ[H,M] ≫ (H ◁ ϕ[H,M]) ≫ (α_ H H M).inv`. -/
@[reassoc]
theorem coact_coassoc_flip (H M : C) [BimonObj H] [LeftHopfModObj H M] :
    ϕ[H,M] ≫ (Δ[H] ▷ M) = ϕ[H,M] ≫ (H ◁ ϕ[H,M]) ≫ (α_ H H M).inv := by
  simp

/-- Counitality in unitor-eliminated form:
`ϕ[H,M] ≫ (ε[H] ▷ M) ≫ (λ_ M).hom = 𝟙 M`. -/
@[reassoc]
theorem coact_counit_leftUnitor_hom (H M : C) [BimonObj H] [LeftHopfModObj H M] :
    ϕ[H,M] ≫ (ε[H] ▷ M) ≫ (λ_ M).hom = 𝟙 M := by
  rw [coact_counit_assoc, Iso.inv_hom_id]

/-- Extensionality for `LeftHopfModObj H M`. -/
@[ext]
theorem ext {H M : C} [BimonObj H] (h₁ h₂ : LeftHopfModObj H M)
    (hact : h₁.toModObj = h₂.toModObj) (hcoact : h₁.coact = h₂.coact) :
    h₁ = h₂ := by
  cases h₁
  cases h₂
  cases hact
  cases hcoact
  rfl

end LeftHopfModObj

open scoped LeftHopfModObj

/-- A morphism `f : M ⟶ N` between left `H`-Hopf modules is a morphism of left `H`-Hopf modules
if it intertwines both the left `H`-actions (`IsModHom H f`) and the left `H`-coactions. -/
class IsLeftHopfModHom (H : C) [BimonObj H] {M N : C}
    [LeftHopfModObj H M] [LeftHopfModObj H N] (f : M ⟶ N) : Prop extends IsModHom H f where
  /-- Compatibility with the left coactions: `f ≫ ϕ[H,N] = ϕ[H,M] ≫ (H ◁ f)`. -/
  coact_hom : f ≫ ϕ[H,N] = ϕ[H,M] ≫ (H ◁ f) := by cat_disch

attribute [reassoc (attr := simp)] IsLeftHopfModHom.coact_hom

/-- Characterization of `IsLeftHopfModHom H f` in terms of action and coaction compatibility. -/
theorem isLeftHopfModHom_iff (H : C) [BimonObj H] {M N : C}
    [LeftHopfModObj H M] [LeftHopfModObj H N] (f : M ⟶ N) :
    IsLeftHopfModHom H f ↔
      γ[H,M] ≫ f = (H ◁ f) ≫ γ[H,N] ∧ f ≫ ϕ[H,N] = ϕ[H,M] ≫ (H ◁ f) :=
  ⟨fun h ↦ ⟨h.smul_hom, h.coact_hom⟩, fun ⟨h₁, h₂⟩ ↦ { smul_hom := h₁, coact_hom := h₂ }⟩

/-- The identity morphism on a left `H`-Hopf module is a Hopf module morphism. -/
instance instIsLeftHopfModHomId (H M : C) [BimonObj H] [LeftHopfModObj H M] :
    IsLeftHopfModHom H (𝟙 M) where
  coact_hom := by simp

/-- The composition of two left `H`-Hopf module morphisms is a left `H`-Hopf module morphism. -/
instance instIsLeftHopfModHomComp (H : C) [BimonObj H] {M N K : C}
    [LeftHopfModObj H M] [LeftHopfModObj H N] [LeftHopfModObj H K]
    (f : M ⟶ N) (g : N ⟶ K) [IsLeftHopfModHom H f] [IsLeftHopfModHom H g] :
    IsLeftHopfModHom H (f ≫ g) where
  coact_hom := by rw [Category.assoc, IsLeftHopfModHom.coact_hom,
    IsLeftHopfModHom.coact_hom_assoc, whiskerLeft_comp]

/-- The inverse of an isomorphism in `C` whose forward map is a left `H`-Hopf module morphism is
again a left `H`-Hopf module morphism. -/
instance instIsLeftHopfModHomInv (H : C) [BimonObj H] {M N : C}
    [LeftHopfModObj H M] [LeftHopfModObj H N] (e : M ≅ N) [IsLeftHopfModHom H e.hom] :
    IsLeftHopfModHom H e.inv where
  coact_hom := by
    rw [← cancel_epi e.hom, Iso.hom_inv_id_assoc, IsLeftHopfModHom.coact_hom_assoc,
      ← whiskerLeft_comp, e.hom_inv_id, whiskerLeft_id, Category.comp_id]

/-- Bundled object of the category `LeftHopfMod H` of left `H`-Hopf modules in `C`. -/
structure LeftHopfMod (H : C) [BimonObj H] where
  /-- The underlying object in `C`. -/
  X : C
  /-- The left `H`-Hopf module structure on `X`. -/
  [hopfMod : LeftHopfModObj H X]

/-- The `LeftHopfModObj` instance on the underlying object `M.X` of a bundled `LeftHopfMod H`. -/
instance LeftHopfMod.instLeftHopfModObj {H : C} [BimonObj H] (M : LeftHopfMod H) :
    LeftHopfModObj H M.X :=
  M.hopfMod

namespace LeftHopfMod

variable {H : C} [BimonObj H]

/-- A morphism in `LeftHopfMod H` between bundled left `H`-Hopf modules. -/
@[ext]
structure Hom (M N : LeftHopfMod H) where
  /-- The underlying morphism `M.X ⟶ N.X` in `C`. -/
  hom : M.X ⟶ N.X
  /-- Proof that `hom` is a morphism of left `H`-Hopf modules. -/
  [isLeftHopfModHom : IsLeftHopfModHom H hom]

/-- The `IsLeftHopfModHom` instance on the underlying morphism `f.hom` of a `LeftHopfMod.Hom`. -/
instance Hom.instIsLeftHopfModHom {M N : LeftHopfMod H} (f : Hom M N) :
    IsLeftHopfModHom H f.hom :=
  f.isLeftHopfModHom

/-- Identity morphism on a bundled left `H`-Hopf module. -/
@[simps]
def id (M : LeftHopfMod H) : Hom M M where
  hom := 𝟙 M.X

/-- Composition of morphisms of bundled left `H`-Hopf modules. -/
@[simps]
def comp {M N K : LeftHopfMod H} (f : Hom M N) (g : Hom N K) : Hom M K where
  hom := f.hom ≫ g.hom

/-- Category instance on `LeftHopfMod H`. -/
instance instCategory : Category (LeftHopfMod H) where
  Hom := Hom
  id := id
  comp := comp

/-- Morphism extensionality in `LeftHopfMod H`. -/
@[ext]
theorem hom_ext {M N : LeftHopfMod H} {f g : M ⟶ N} (h : f.hom = g.hom) : f = g :=
  Hom.ext h

/-- Underlying morphism of `𝟙 M` in `LeftHopfMod H`. -/
@[simp]
theorem id_hom' (M : LeftHopfMod H) : (𝟙 M : M ⟶ M).hom = 𝟙 M.X := rfl

/-- Underlying morphism of `f ≫ g` in `LeftHopfMod H`. -/
@[simp, reassoc]
theorem comp_hom' {M N K : LeftHopfMod H} (f : M ⟶ N) (g : N ⟶ K) :
    (f ≫ g).hom = f.hom ≫ g.hom := rfl

/-- Construct a morphism in `LeftHopfMod H` from a morphism in `C` and explicit action/coaction
compatibility proofs. -/
@[simps]
def Hom.mk' {M N : LeftHopfMod H} (f : M.X ⟶ N.X)
    (hact : γ[H,M.X] ≫ f = (H ◁ f) ≫ γ[H,N.X])
    (hcoact : f ≫ ϕ[H,N.X] = ϕ[H,M.X] ≫ (H ◁ f)) : M ⟶ N :=
  let _ : IsLeftHopfModHom H f := { smul_hom := hact, coact_hom := hcoact }
  ⟨f⟩

/-- Construct an isomorphism in `LeftHopfMod H` from an isomorphism in `C` whose forward morphism
is a left `H`-Hopf module morphism. -/
@[simps]
def mkIso {M N : LeftHopfMod H} (e : M.X ≅ N.X) [IsLeftHopfModHom H e.hom] : M ≅ N where
  hom := ⟨e.hom⟩
  inv := ⟨e.inv⟩
  hom_inv_id := by ext; exact e.hom_inv_id
  inv_hom_id := by ext; exact e.inv_hom_id

end LeftHopfMod

private theorem tensorμ_tensor_right (X₁ X₂ Y₁ Y₂ B : C) :
    ((X₁ ⊗ X₂) ◁ (α_ Y₁ Y₂ B).hom) ≫ tensorμ X₁ X₂ Y₁ (Y₂ ⊗ B) ≫
      ((X₁ ⊗ Y₁) ◁ (α_ X₂ Y₂ B).inv) =
    (α_ (X₁ ⊗ X₂) (Y₁ ⊗ Y₂) B).inv ≫ (tensorμ X₁ X₂ Y₁ Y₂ ▷ B) ≫
      (α_ (X₁ ⊗ Y₁) (X₂ ⊗ Y₂) B).hom := by
  dsimp only [tensorμ]
  simp only [comp_whiskerRight, Category.assoc]
  rw [← cancel_epi (α_ (X₁ ⊗ X₂) (Y₁ ⊗ Y₂) B).hom, Iso.hom_inv_id_assoc]
  have hL1 :
      (α_ (X₁ ⊗ X₂) (Y₁ ⊗ Y₂) B).hom ≫ ((X₁ ⊗ X₂) ◁ (α_ Y₁ Y₂ B).hom) ≫
        (α_ X₁ X₂ (Y₁ ⊗ (Y₂ ⊗ B))).hom ≫ (X₁ ◁ (α_ X₂ Y₁ (Y₂ ⊗ B)).inv) =
      ((α_ X₁ X₂ (Y₁ ⊗ Y₂)).hom ▷ B) ≫ ((X₁ ◁ (α_ X₂ Y₁ Y₂).inv) ▷ B) ≫
        (α_ X₁ ((X₂ ⊗ Y₁) ⊗ Y₂) B).hom ≫ (X₁ ◁ (α_ (X₂ ⊗ Y₁) Y₂ B).hom) := by
    monoidal
  have hmid1 :
      (α_ X₁ ((X₂ ⊗ Y₁) ⊗ Y₂) B).hom ≫ (X₁ ◁ (α_ (X₂ ⊗ Y₁) Y₂ B).hom) ≫
        (X₁ ◁ ((β_ X₂ Y₁).hom ▷ (Y₂ ⊗ B))) =
      ((X₁ ◁ ((β_ X₂ Y₁).hom ▷ Y₂)) ▷ B) ≫ (α_ X₁ ((Y₁ ⊗ X₂) ⊗ Y₂) B).hom ≫
        (X₁ ◁ (α_ (Y₁ ⊗ X₂) Y₂ B).hom) := by
    slice_lhs 2 3 =>
      rw [← whiskerLeft_comp, ← associator_naturality_left, whiskerLeft_comp]
    rw [associator_naturality_middle_assoc]
  have hb :
      (α_ X₁ ((Y₁ ⊗ X₂) ⊗ Y₂) B).hom ≫ (X₁ ◁ (α_ (Y₁ ⊗ X₂) Y₂ B).hom) ≫
        (X₁ ◁ (α_ Y₁ X₂ (Y₂ ⊗ B)).hom) ≫ (α_ X₁ Y₁ (X₂ ⊗ (Y₂ ⊗ B))).inv ≫
        ((X₁ ⊗ Y₁) ◁ (α_ X₂ Y₂ B).inv) =
      ((X₁ ◁ (α_ Y₁ X₂ Y₂).hom) ▷ B) ≫ ((α_ X₁ Y₁ (X₂ ⊗ Y₂)).inv ▷ B) ≫
        (α_ (X₁ ⊗ Y₁) (X₂ ⊗ Y₂) B).hom := by
    monoidal
  rw [reassoc_of% hL1]
  slice_lhs 3 5 => rw [hmid1]
  simp only [Category.assoc]
  slice_lhs 4 8 => rw [hb]

@[reassoc]
private theorem whiskerRight_braiding_eq_tensorμ (X₁ X₂ Y₁ M : C) :
    (((α_ X₁ X₂ Y₁).hom ≫ (X₁ ◁ (β_ X₂ Y₁).hom) ≫ (α_ X₁ Y₁ X₂).inv) ▷ M) ≫
      (α_ (X₁ ⊗ Y₁) X₂ M).hom =
    (α_ (X₁ ⊗ X₂) Y₁ M).hom ≫ tensorμ X₁ X₂ Y₁ M := by
  dsimp only [tensorμ]
  simp only [comp_whiskerRight, Category.assoc]
  have hmid :
      ((X₁ ◁ (β_ X₂ Y₁).hom) ▷ M) =
      (α_ X₁ (X₂ ⊗ Y₁) M).hom ≫ (X₁ ◁ ((β_ X₂ Y₁).hom ▷ M)) ≫
        (α_ X₁ (Y₁ ⊗ X₂) M).inv := by
    rw [← associator_naturality_middle_assoc, Iso.hom_inv_id, Category.comp_id]
  slice_lhs 2 2 => rw [hmid]
  simp only [Category.assoc]
  have h1 :
      ((α_ X₁ X₂ Y₁).hom ▷ M) ≫ (α_ X₁ (X₂ ⊗ Y₁) M).hom =
      (α_ (X₁ ⊗ X₂) Y₁ M).hom ≫ (α_ X₁ X₂ (Y₁ ⊗ M)).hom ≫
        (X₁ ◁ (α_ X₂ Y₁ M).inv) := by
    monoidal
  have h2 :
      (α_ X₁ (Y₁ ⊗ X₂) M).inv ≫ ((α_ X₁ Y₁ X₂).inv ▷ M) ≫ (α_ (X₁ ⊗ Y₁) X₂ M).hom =
      (X₁ ◁ (α_ Y₁ X₂ M).hom) ≫ (α_ X₁ Y₁ (X₂ ⊗ M)).inv := by
    monoidal
  rw [reassoc_of% h1, h2]

private theorem tensorμ_eq_whiskerRight (X₁ X₂ Y₁ M : C) :
    tensorμ X₁ X₂ Y₁ M =
      (α_ (X₁ ⊗ X₂) Y₁ M).inv ≫
        (((α_ X₁ X₂ Y₁).hom ≫ (X₁ ◁ (β_ X₂ Y₁).hom) ≫ (α_ X₁ Y₁ X₂).inv) ▷ M) ≫
        (α_ (X₁ ⊗ Y₁) X₂ M).hom := by
  rw [whiskerRight_braiding_eq_tensorμ, Iso.inv_hom_id_assoc]

/-- Braided action-coaction compatibility for the free left `H`-Hopf module `H ⊗ B`. -/
theorem freeLeftHopfModObj_act_coact_comm (H B : C) [BimonObj H] :
    ((α_ H H B).inv ≫ (μ[H] ▷ B)) ≫ ((Δ[H] ▷ B) ≫ (α_ H H B).hom) =
      (Δ[H] ⊗ₘ ((Δ[H] ▷ B) ≫ (α_ H H B).hom)) ≫ tensorμ H H H (H ⊗ B) ≫
        (μ[H] ⊗ₘ ((α_ H H B).inv ≫ (μ[H] ▷ B))) := by
  rw [Category.assoc, ← comp_whiskerRight_assoc, BimonObj.mul_comul H]
  simp only [tensorHom_def, whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  rw [← whisker_exchange_assoc]
  have hmid :
      ((H ⊗ H) ◁ (α_ H H B).hom) ≫ tensorμ H H H (H ⊗ B) ≫ ((H ⊗ H) ◁ (α_ H H B).inv) =
      (α_ (H ⊗ H) (H ⊗ H) B).inv ≫ (tensorμ H H H H ▷ B) ≫ (α_ (H ⊗ H) (H ⊗ H) B).hom :=
    tensorμ_tensor_right H H H H B
  have hmid' :
      ((H ⊗ H) ◁ (α_ H H B).hom) ≫ tensorμ H H H (H ⊗ B) =
      (α_ (H ⊗ H) (H ⊗ H) B).inv ≫ (tensorμ H H H H ▷ B) ≫ (α_ (H ⊗ H) (H ⊗ H) B).hom ≫
        ((H ⊗ H) ◁ (α_ H H B).hom) := by
    rw [← cancel_mono ((H ⊗ H) ◁ (α_ H H B).inv)]
    simp only [Category.assoc, ← whiskerLeft_comp, Iso.hom_inv_id, whiskerLeft_id,
      Category.comp_id]
    exact hmid
  slice_rhs 3 4 => rw [hmid']
  simp only [Category.assoc]
  have hleft' :
      (H ◁ (Δ[H] ▷ B)) ≫ (Δ[H] ▷ ((H ⊗ H) ⊗ B)) ≫ (α_ (H ⊗ H) (H ⊗ H) B).inv =
      (α_ H H B).inv ≫ ((Δ[H] ▷ H) ▷ B) ≫ (((H ⊗ H) ◁ Δ[H]) ▷ B) := by
    rw [whisker_exchange_assoc]
    slice_lhs 2 3 => rw [associator_inv_naturality_middle]
    rw [← associator_inv_naturality_left_assoc]
  slice_rhs 1 3 => rw [hleft']
  have hright :
      (α_ (H ⊗ H) (H ⊗ H) B).hom ≫ ((H ⊗ H) ◁ (α_ H H B).hom) ≫
        (μ[H] ▷ (H ⊗ (H ⊗ B))) ≫ (H ◁ (α_ H H B).inv) ≫ (H ◁ (μ[H] ▷ B)) =
      ((μ[H] ▷ (H ⊗ H)) ▷ B) ≫ ((H ◁ μ[H]) ▷ B) ≫ (α_ H H B).hom := by
    slice_lhs 2 3 => rw [whisker_exchange]
    slice_lhs 3 4 => rw [← whiskerLeft_comp, Iso.hom_inv_id, whiskerLeft_id]
    rw [Category.id_comp, ← associator_naturality_left_assoc, associator_naturality_middle]
  slice_rhs 5 9 => rw [hright]

/-- For any bialgebra `H : C` and any object `B : C`, the tensor product `H ⊗ B` carries the
canonical free left `H`-Hopf module structure with action `(α_ H H B).inv ≫ (μ[H] ▷ B)` and
coaction `(Δ[H] ▷ B) ≫ (α_ H H B).hom`. -/
@[instance_reducible]
def freeLeftHopfModObj (H B : C) [BimonObj H] : LeftHopfModObj H (H ⊗ B) where
  smul := (α_ H H B).inv ≫ (μ[H] ▷ B)
  one_smul := by
    simp only [selfLeftAction_actionHomLeft, selfLeftAction_actionUnitIso]
    rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight, MonObj.one_mul]
    simp
  mul_smul := by
    simp only [selfLeftAction_actionHomLeft, selfLeftAction_actionHomRight,
      selfLeftAction_actionAssocIso, Category.assoc, whiskerLeft_comp]
    rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight, MonObj.mul_assoc]
    simp only [comp_whiskerRight,
      associator_inv_naturality_middle_assoc, pentagon_hom_inv_inv_inv_hom_assoc]
  coact := (Δ[H] ▷ B) ≫ (α_ H H B).hom
  coact_coassoc := by
    simp only [whiskerLeft_comp, Category.assoc]
    rw [← associator_naturality_middle_assoc, ← comp_whiskerRight_assoc,
      ComonObj.comul_assoc H]
    simp only [comp_whiskerRight, Category.assoc]
    rw [pentagon, ← associator_naturality_left_assoc]
  coact_counit := by
    rw [Category.assoc, ← associator_naturality_left, ← comp_whiskerRight_assoc,
      ComonObj.counit_comul H, leftUnitor_inv_whiskerRight, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
  act_coact_comm := freeLeftHopfModObj_act_coact_comm H B

/-- Left action of `freeLeftHopfModObj H B` is `(α_ H H B).inv ≫ (μ[H] ▷ B)`. -/
@[simp]
theorem freeLeftHopfModObj_smul (H B : C) [BimonObj H] :
    (freeLeftHopfModObj H B).smul = (α_ H H B).inv ≫ (μ[H] ▷ B) := rfl

/-- Compatibility bridge showing that the left action of `freeLeftHopfModObj H B` agrees with
`TauCeti.freeMod`. -/
theorem freeLeftHopfModObj_smul_eq_freeMod (H B : C) [BimonObj H] :
    (freeLeftHopfModObj H B).smul = ((TauCeti.freeMod H).obj B).mod.smul :=
  (TauCeti.freeMod_smul H B).symm

/-- Left coaction of `freeLeftHopfModObj H B` is `(Δ[H] ▷ B) ≫ (α_ H H B).hom`. -/
@[simp]
theorem freeLeftHopfModObj_coact (H B : C) [BimonObj H] :
    (freeLeftHopfModObj H B).coact = (Δ[H] ▷ B) ≫ (α_ H H B).hom := rfl

/-- Any bialgebra `H` is a left `H`-Hopf module over itself via `μ[H]` and `Δ[H]`. -/
@[instance_reducible]
def selfLeftHopfModObj (H : C) [BimonObj H] : LeftHopfModObj H H where
  __ := ModObj.regular H
  coact := Δ[H]
  coact_coassoc := ComonObj.comul_assoc H
  coact_counit := ComonObj.counit_comul H
  act_coact_comm := BimonObj.mul_comul H

namespace LeftHopfMod

/-- The bundled free left `H`-Hopf module `H ⊗ B` on an object `B : C`. -/
@[simps]
def free (H B : C) [BimonObj H] : LeftHopfMod H :=
  let _ : LeftHopfModObj H (H ⊗ B) := freeLeftHopfModObj H B
  ⟨H ⊗ B⟩

/-- Inhabited instance on `LeftHopfMod H` witnessed by the regular Hopf module `H`. -/
instance instInhabited (H : C) [BimonObj H] : Inhabited (LeftHopfMod H) :=
  let _ : LeftHopfModObj H H := selfLeftHopfModObj H
  ⟨⟨H⟩⟩

end LeftHopfMod

end LeftHopfMod

/-! ### 3. The Coinvariant Idempotent and Action/Coaction Trivialization -/

section CoinvariantIdempotent

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [BraidedCategory.{v} C]

open scoped LeftHopfModObj

/-- The coinvariant projection endomorphism `ν := ϕ[H,M] ≫ (𝒮[H] ▷ M) ≫ γ[H,M] : M ⟶ M` on a
left `H`-Hopf module `M` over a Hopf algebra `H`. -/
def coinvariantMap (H M : C) [HopfObj H] [LeftHopfModObj H M] : M ⟶ M :=
  ϕ[H,M] ≫ (𝒮[H] ▷ M) ≫ γ[H,M]

/-- Definitional unfolding of `coinvariantMap H M`. -/
theorem coinvariantMap_def (H M : C) [HopfObj H] [LeftHopfModObj H M] :
    coinvariantMap H M = ϕ[H,M] ≫ (𝒮[H] ▷ M) ≫ γ[H,M] := rfl

/-- Coaction trivialization on the image of `coinvariantMap H M`:
`coinvariantMap H M ≫ ϕ[H,M] = coinvariantMap H M ≫ (λ_ M).inv ≫ (η[H] ▷ M)`. -/
@[reassoc]
theorem coinvariantMap_coact (H M : C) [HopfObj H] [LeftHopfModObj H M] :
    coinvariantMap H M ≫ ϕ[H,M] =
      coinvariantMap H M ≫ (λ_ M).inv ≫ (η[H] ▷ M) := by
  rw [coinvariantMap_def, Category.assoc, Category.assoc, LeftHopfModObj.act_coact_comm H M]
  have h1 :
      (𝒮[H] ▷ M) ≫ (Δ[H] ⊗ₘ ϕ[H,M]) =
        (H ◁ ϕ[H,M]) ≫ ((𝒮[H] ≫ Δ[H]) ▷ (H ⊗ M)) := by
    rw [tensorHom_def', ← whisker_exchange_assoc, comp_whiskerRight]
  slice_lhs 2 3 => rw [h1]
  slice_lhs 1 2 => rw [LeftHopfModObj.coact_coassoc H M]
  have h2 :
      (Δ[H] ▷ M) ≫ (α_ H H M).hom ≫ ((𝒮[H] ≫ Δ[H]) ▷ (H ⊗ M)) ≫
        tensorμ H H H M ≫ (μ[H] ⊗ₘ γ[H,M]) =
      ((Δ[H] ≫ ((𝒮[H] ≫ Δ[H]) ▷ H) ≫ (α_ H H H).hom ≫ (H ◁ (β_ H H).hom) ≫
          (α_ H H H).inv ≫ (μ[H] ▷ H)) ▷ M) ≫
        (α_ H H M).hom ≫ (H ◁ γ[H,M]) := by
    rw [tensorHom_def, ← associator_naturality_left_assoc (f := 𝒮[H] ≫ Δ[H]),
      ← whiskerRight_braiding_eq_tensorμ_assoc H H H M]
    simp only [comp_whiskerRight, Category.assoc]
    rw [associator_naturality_left_assoc]
  slice_lhs 2 6 => rw [h2]
  rw [hopf_antipode_comul_braiding_mul H]
  simp only [comp_whiskerRight, Category.assoc]
  rw [associator_naturality_left_assoc, ← leftUnitor_tensor_inv_assoc,
    ← whisker_exchange, ← leftUnitor_inv_naturality_assoc]

/-- For any left `H`-Hopf module `M` over a Hopf algebra `H` in a braided monoidal category `C`,
the coinvariant endomorphism `coinvariantMap H M : M ⟶ M` is idempotent. -/
@[reassoc (attr := simp)]
theorem coinvariantMap_idem (H M : C) [HopfObj H] [LeftHopfModObj H M] :
    coinvariantMap H M ≫ coinvariantMap H M = coinvariantMap H M := by
  nth_rw 2 [coinvariantMap_def]
  rw [coinvariantMap_coact_assoc H M, ← comp_whiskerRight_assoc,
    hopf_unit_antipode H, ModObj.one_smul_self, Iso.inv_hom_id, Category.comp_id]

private theorem hopf_smul_antipode_core (H : C) [HopfObj H] :
    ((Δ[H] ▷ H) ≫ (α_ H H H).hom ≫ (H ◁ (β_ H H).hom) ≫ (α_ H H H).inv ≫
      ((𝒮[H] ⊗ₘ 𝒮[H]) ▷ H) ≫ ((β_ H H).hom ▷ H) ≫ (α_ H H H).hom ≫ (H ◁ μ[H])) =
    (ε[H] ▷ H) ≫ (λ_ H).hom ≫ 𝒮[H] ≫ (ρ_ H).inv ≫ (H ◁ η[H]) := by
  have h1 :
      (α_ H H H).hom ≫ (H ◁ (β_ H H).hom) ≫ (α_ H H H).inv ≫
        ((𝒮[H] ⊗ₘ 𝒮[H]) ▷ H) ≫ ((β_ H H).hom ▷ H) ≫ (α_ H H H).hom =
      ((𝒮[H] ▷ H) ▷ H) ≫ ((H ⊗ H) ◁ 𝒮[H]) ≫ (β_ (H ⊗ H) H).hom := by
    rw [tensorHom_def, comp_whiskerRight, Category.assoc]
    slice_lhs 3 4 => rw [← associator_inv_naturality_left]
    slice_lhs 2 3 => rw [whisker_exchange]
    slice_lhs 1 2 => rw [← associator_naturality_left]
    slice_lhs 4 5 => rw [← associator_inv_naturality_middle]
    slice_lhs 3 4 =>
      rw [← whiskerLeft_comp, ← BraidedCategory.braiding_naturality_right, whiskerLeft_comp]
    slice_lhs 2 3 => rw [← associator_naturality_right]
    slice_lhs 4 7 =>
      rw [← BraidedCategory.hexagon_reverse_assoc]
    simp only [Iso.hom_inv_id_assoc, Iso.inv_hom_id, Category.comp_id]
  slice_lhs 2 7 => rw [h1]
  slice_lhs 4 5 => rw [← BraidedCategory.braiding_naturality_left]
  slice_lhs 3 4 => rw [whisker_exchange]
  slice_lhs 1 3 =>
    rw [← comp_whiskerRight, ← comp_whiskerRight, HopfObj.antipode_left H, comp_whiskerRight]
  slice_lhs 2 3 => rw [← whisker_exchange]
  slice_lhs 3 4 => rw [BraidedCategory.braiding_naturality_left]
  simp only [braiding_tensorUnit_left, Category.assoc]
  rw [leftUnitor_naturality_assoc]

/-- Dual action-absorption identity for `coinvariantMap H M`: precomposing `coinvariantMap H M`
with the left `H`-action `γ[H,M]` factors through the counit `(ε[H] ▷ M) ≫ (λ_ M).hom`. -/
@[reassoc]
theorem smul_coinvariantMap (H M : C) [HopfObj H] [LeftHopfModObj H M] :
    γ[H,M] ≫ coinvariantMap H M =
      (ε[H] ▷ M) ≫ (λ_ M).hom ≫ coinvariantMap H M := by
  rw [coinvariantMap_def, LeftHopfModObj.act_coact_comm_assoc H M]
  have hmul :
      (μ[H] ⊗ₘ γ[H,M]) ≫ (𝒮[H] ▷ M) ≫ γ[H,M] =
        (((𝒮[H] ⊗ₘ 𝒮[H]) ≫ (β_ H H).hom) ▷ (H ⊗ M)) ≫
          (α_ H H (H ⊗ M)).hom ≫ (H ◁ (α_ H H M).inv) ≫ (H ◁ (μ[H] ▷ M)) ≫
          (H ◁ γ[H,M]) ≫ γ[H,M] := by
    rw [tensorHom_def, Category.assoc]
    slice_lhs 2 3 => rw [whisker_exchange]
    slice_lhs 1 2 => rw [← comp_whiskerRight, HopfObj.mul_antipode H]
    simp only [comp_whiskerRight, Category.assoc]
    slice_lhs 3 4 => rw [← whisker_exchange]
    slice_lhs 4 5 => rw [ModObj.mul_smul_self]
    slice_lhs 3 4 => rw [associator_naturality_right]
    slice_lhs 4 5 =>
      rw [← whiskerLeft_comp, ModObj.mul_smul_self_flip]
    simp only [whiskerLeft_comp, Category.assoc]
    rfl
  slice_lhs 3 5 => rw [hmul]
  rw [tensorHom_def' Δ[H] ϕ[H,M], tensorμ_eq_whiskerRight]
  simp only [comp_whiskerRight, Category.assoc]
  rw [associator_inv_naturality_left_assoc (f := Δ[H])]
  have hassoc2 :
      (α_ (H ⊗ H) H M).hom ≫ ((𝒮[H] ⊗ₘ 𝒮[H]) ▷ (H ⊗ M)) ≫
        ((β_ H H).hom ▷ (H ⊗ M)) ≫ (α_ H H (H ⊗ M)).hom ≫
        (H ◁ (α_ H H M).inv) ≫ (H ◁ (μ[H] ▷ M)) =
      (((𝒮[H] ⊗ₘ 𝒮[H]) ▷ H) ▷ M) ≫ (((β_ H H).hom ▷ H) ▷ M) ≫
        ((α_ H H H).hom ▷ M) ≫ ((H ◁ μ[H]) ▷ M) ≫ (α_ H H M).hom := by
    slice_lhs 1 2 => rw [← associator_naturality_left]
    slice_lhs 2 3 => rw [← associator_naturality_left]
    have hm :
        (α_ (H ⊗ H) H M).hom ≫ (α_ H H (H ⊗ M)).hom ≫ (H ◁ (α_ H H M).inv) =
        ((α_ H H H).hom ▷ M) ≫ (α_ H (H ⊗ H) M).hom := by
      monoidal
    slice_lhs 3 5 => rw [hm]
    slice_lhs 4 5 => rw [← associator_naturality_middle]
  slice_lhs 7 12 => rw [hassoc2]
  have hcore := congrArg (· ▷ M) (hopf_smul_antipode_core H)
  simp only [comp_whiskerRight, Category.assoc] at hcore ⊢
  slice_lhs 3 10 => rw [hcore]
  simp only [Category.assoc]
  slice_lhs 7 8 => rw [associator_naturality_middle]
  slice_lhs 8 9 => rw [← whiskerLeft_comp, ModObj.one_smul_self]
  have htri :
      ((ρ_ H).inv ▷ M) ≫ (α_ H (𝟙_ C) M).hom ≫ (H ◁ (λ_ M).hom) =
      𝟙 (H ⊗ M) := by
    monoidal
  slice_lhs 6 8 => rw [htri]
  rw [Category.id_comp]
  have hleft :
      (H ◁ ϕ[H,M]) ≫ (α_ H H M).inv ≫ ((ε[H] ▷ H) ▷ M) ≫ ((λ_ H).hom ▷ M) =
      (ε[H] ▷ M) ≫ (λ_ M).hom ≫ ϕ[H,M] := by
    slice_lhs 2 3 => rw [← associator_inv_naturality_left]
    slice_lhs 1 2 => rw [whisker_exchange]
    have hl : (α_ (𝟙_ C) H M).inv ≫ ((λ_ H).hom ▷ M) = (λ_ (H ⊗ M)).hom := by monoidal
    slice_lhs 3 4 => rw [hl]
    rw [leftUnitor_naturality]
  slice_lhs 1 4 => rw [hleft]
  simp only [Category.assoc]

end CoinvariantIdempotent

end Papers.arxiv_2402_13179
