module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Biswadeep Karmakar, Deepanshi Saraf,
   Mahender Singh, "Generalized (co)homology of symmetric quandles over homogeneous Beck
   modules", arXiv:2401.14143 (arXiv:2401.14143v1), https://arxiv.org/abs/2401.14143, DOI:
   https://doi.org/10.1016/j.jpaa.2025.107956. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Torsor.Defs
public import Papers.arxiv_2401_14143.ModuleExamples

import Mathlib.Tactic.Abel

/-!
# Abelian Extensions and Factor Sets of Symmetric Racks and Symmetric Quandles

First half of Section 5 of
Karmakar--Saraf--Singh (`arXiv:2401.14143v1`) in left-acting convention `y ◃ x` for `x * y` and
`y ◃⁻¹ x` for `x *⁻¹ y` (retaining subscript order `(x, y)` on `M.phi x y`, `M.psi x y`, and factor
sets `σ x y : M.fiber (y ◃ x)`): abelian extensions, equivalences, sections, factor sets, and model
extensions.

## Main declarations

* `SymRackExtension`, `SymQuandleExtension`, `SymRackExtensionEquiv`, `SymQuandleExtensionEquiv`,
  `SymRackExtension.IsEquivalent`, `SymQuandleExtension.IsEquivalent`.
* `ExtensionSection`, `SymRackExtension.HasEquivariantSection`,
  `SymRackExtension.hasEquivariantSection_of_symm_ne`, `ExtensionSection.factorSet`.
* `FactorSet`, `IsFactorSet`, `IsQuandleFactorSet`, `ModelExtCarrier`, `modelExtension`,
  `modelQuandleExtension`, `ModelExtCarrier.isFactorSet_iff_modelAxioms`,
  `ExtensionSection.isFactorSet_factorSet`, `ExtensionSection.modelExtensionEquiv`,
  `SymQuandleExtension.isQuandleFactorSet_factorSet`.

## Source correspondence

* `2024Jan25gencohomsymmetricracks.tex` (`arXiv:2401.14143v1`):
  - Section 5 (`lines 569–618`):
    `SymRackExtension`, `SymQuandleExtension`, `SymRackExtensionEquiv`, `ExtensionSection`,
    `SymRackExtension.hasEquivariantSection_of_symm_ne`, `ExtensionSection.factorSet`.
  - Section 5 (`lines 620–689`): `IsFactorSet`, `IsQuandleFactorSet`,
    `ModelExtCarrier`, `modelExtension`, `modelQuandleExtension`,
    `ModelExtCarrier.isFactorSet_iff_modelAxioms`, `ExtensionSection.isFactorSet_factorSet`,
    `ExtensionSection.modelExtensionEquiv`, `SymQuandleExtension.isQuandleFactorSet_factorSet`.

## Formalization Notes

None in this module (see `ExtensionCohomology.lean` for unsectioned-extension counterexamples).
-/

public section

namespace Papers.arxiv_2401_14143

open Quandle
open scoped Quandles

universe u v w w₁ w₂ w₃

/-! ### Abelian Extensions, Equivalences, and Sections -/

/-- Abelian extension of a symmetric rack `X` by `M`: total space `Carrier`, surjective morphism
`proj : SymRackHom Carrier X`, and fiberwise `AddTorsor (M.fiber x)` satisfying (E3)(b)--(d). -/
structure SymRackExtension {X : Type u} [SymmetricRack X]
    (M : SymRackModule.{u, v} X) : Type (max u v (w + 1)) where
  /-- Underlying total space `E` of the extension. -/
  Carrier : Type w
  /-- Symmetric rack structure on `Carrier` (E1). -/
  [instSymmetricRack : SymmetricRack Carrier]
  /-- Projection homomorphism `f : (E, ρ_E) → (X, ρ_X)` (E2). -/
  proj : SymRackHom Carrier X
  /-- Surjectivity of `proj` (E2). -/
  proj_surjective : Function.Surjective proj
  /-- Free and transitive `M.fiber x`-torsor structure on each fiber `f⁻¹(x)` (E3)(a). -/
  [instAddTorsor : ∀ x : X, AddTorsor (M.fiber x) {e : Carrier // proj e = x}]
  /-- Compatibility law (E3)(b): `t ◃ (a +ᵥ s) = ϕ_{x,y}(a) +ᵥ (t ◃ s)`. -/
  act_vadd_right : ∀ (x y : X) (a : M.fiber x) (s : {e : Carrier // proj e = x})
    (t : {e : Carrier // proj e = y}), t.val ◃ (a +ᵥ s).val =
      (M.phi x y a +ᵥ (⟨t.val ◃ s.val, by rw [proj.map_act, t.2, s.2]⟩ :
        {e : Carrier // proj e = y ◃ x})).val
  /-- Compatibility law (E3)(c): `(b +ᵥ t) ◃ s = ψ_{x,y}(b) +ᵥ (t ◃ s)`. -/
  vadd_act_left : ∀ (x y : X) (b : M.fiber y) (s : {e : Carrier // proj e = x})
    (t : {e : Carrier // proj e = y}), (b +ᵥ t).val ◃ s.val =
      (M.psi x y b +ᵥ (⟨t.val ◃ s.val, by rw [proj.map_act, t.2, s.2]⟩ :
        {e : Carrier // proj e = y ◃ x})).val
  /-- Compatibility law (E3)(d): `ρ_E(a +ᵥ s) = η_x(a) +ᵥ ρ_E(s)`. -/
  symm_vadd : ∀ (x : X) (a : M.fiber x) (s : {e : Carrier // proj e = x}),
    SymmetricRack.symm (a +ᵥ s).val =
      (M.eta x a +ᵥ (⟨SymmetricRack.symm s.val, by rw [proj.map_symm, s.2]⟩ :
        {e : Carrier // proj e = SymmetricRack.symm x})).val

namespace SymRackExtension
variable {X : Type u} [SymmetricRack X] {M : SymRackModule.{u, v} X}
  (E : SymRackExtension.{u, v, w} M)
/-- Typeclass instance registering the symmetric rack structure on `E.Carrier`. -/
instance instCarrierSymmetricRack : SymmetricRack E.Carrier := E.instSymmetricRack
/-- The fiber `E_x = {e : E.Carrier // E.proj e = x}` over `x : X`. -/
abbrev Fiber (x : X) : Type w := {e : E.Carrier // E.proj e = x}
/-- Typeclass instance registering the `AddTorsor (M.fiber x)` structure on `E.Fiber x`. -/
instance instFiberAddTorsor (x : X) : AddTorsor (M.fiber x) (E.Fiber x) := E.instAddTorsor x
/-- Fiberwise rack product sending `s ∈ E_x` and `t ∈ E_y` to `t ◃ s ∈ E_{y ◃ x}`. -/
def fiberAct {x y : X} (s : E.Fiber x) (t : E.Fiber y) : E.Fiber (y ◃ x) :=
  ⟨t.val ◃ s.val, by rw [E.proj.map_act, t.2, s.2]⟩
@[simp, grind =] theorem val_fiberAct {x y : X} (s : E.Fiber x) (t : E.Fiber y) :
    (E.fiberAct s t).val = t.val ◃ s.val := by rfl
/-- Fiberwise involution sending `s ∈ E_x` to `ρ_E(s) ∈ E_{ρ_X(x)}`. -/
def fiberSymm {x : X} (s : E.Fiber x) : E.Fiber (SymmetricRack.symm x) :=
  ⟨SymmetricRack.symm s.val, by rw [E.proj.map_symm, s.2]⟩
@[simp, grind =] theorem val_fiberSymm {x : X} (s : E.Fiber x) :
    (E.fiberSymm s).val = SymmetricRack.symm s.val := by rfl
@[simp] theorem fiberAct_vadd_left {x y : X} (a : M.fiber x) (s : E.Fiber x) (t : E.Fiber y) :
    E.fiberAct (a +ᵥ s) t = M.phi x y a +ᵥ E.fiberAct s t :=
  Subtype.ext (E.act_vadd_right x y a s t)
@[simp] theorem fiberAct_vadd_right {x y : X} (s : E.Fiber x) (b : M.fiber y) (t : E.Fiber y) :
    E.fiberAct s (b +ᵥ t) = M.psi x y b +ᵥ E.fiberAct s t :=
  Subtype.ext (E.vadd_act_left x y b s t)
/-- Combined compatibility of `E.fiberAct` with torsor translations in both arguments. -/
theorem fiberAct_vadd_vadd {x y : X} (a : M.fiber x) (b : M.fiber y) (s : E.Fiber x)
    (t : E.Fiber y) :
    E.fiberAct (a +ᵥ s) (b +ᵥ t) = (M.phi x y a + M.psi x y b) +ᵥ E.fiberAct s t := by
  rw [E.fiberAct_vadd_left, E.fiberAct_vadd_right, vadd_vadd]
@[simp] theorem fiberSymm_vadd {x : X} (a : M.fiber x) (s : E.Fiber x) :
    E.fiberSymm (a +ᵥ s) = M.eta x a +ᵥ E.fiberSymm s := Subtype.ext (E.symm_vadd x a s)
end SymRackExtension

/-- Abelian extension of a symmetric quandle `X` by `M`: a symmetric rack extension of `X` by
`M.toSymRackModule` whose total space satisfies `e ◃ e = e`. -/
structure SymQuandleExtension {X : Type u} [SymmetricQuandle X]
    (M : SymQuandleModule.{u, v} X) : Type (max u v (w + 1))
    extends SymRackExtension.{u, v, w} M.toSymRackModule where
  /-- Quandle idempotency law `e ◃ e = e` on `Carrier`. -/
  fix_act : ∀ e : Carrier, e ◃ e = e

/-- Underlying `SymRackExtension` of a `SymQuandleExtension`. -/
add_decl_doc SymQuandleExtension.toSymRackExtension
/-- Typeclass instance registering the symmetric quandle structure on `E.Carrier`. -/
instance SymQuandleExtension.instCarrierSymmetricQuandle {X : Type u} [SymmetricQuandle X]
    {M : SymQuandleModule.{u, v} X} (E : SymQuandleExtension.{u, v, w} M) :
    SymmetricQuandle E.Carrier := { E.instSymmetricRack with fix := E.fix_act _ }

/-- Right inverse `s : X → E.Carrier` to `E.proj` commuting with `SymmetricRack.symm`. -/
structure ExtensionSection {X : Type u} [SymmetricRack X] {M : SymRackModule.{u, v} X}
    (E : SymRackExtension.{u, v, w} M) : Type (max u w) where
  /-- Underlying section map `s : X → E.Carrier`. -/
  toFun : X → E.Carrier
  /-- Right-inverse identity `E.proj (s x) = x`. -/
  proj_apply' : ∀ x : X, E.proj (toFun x) = x
  /-- Involution equivariance `s (ρ_X x) = ρ_E (s x)`. -/
  map_symm' : ∀ x : X, toFun (SymmetricRack.symm x) = SymmetricRack.symm (toFun x)

/-- Dependent family of fiber elements `(x, y) ↦ σ x y ∈ M.fiber (y ◃ x)`. -/
abbrev FactorSet {X : Type u} [SymmetricRack X] (M : SymRackModule.{u, v} X) : Type (max u v) :=
  ∀ x y : X, M.fiber (y ◃ x)

namespace ExtensionSection
variable {X : Type u} [SymmetricRack X] {M : SymRackModule.{u, v} X}
  {E : SymRackExtension.{u, v, w} M} (s : ExtensionSection E)
/-- `FunLike` instance coercing `ExtensionSection E` to functions `X → E.Carrier`. -/
instance instFunLike : FunLike (ExtensionSection E) X E.Carrier where
  coe s := s.toFun
  coe_injective s₁ s₂ h := by cases s₁; cases s₂; congr
@[simp] theorem toFun_eq_coe : s.toFun = s := rfl
@[ext] theorem ext {s₁ s₂ : ExtensionSection E} (h : ∀ x : X, s₁ x = s₂ x) : s₁ = s₂ :=
  DFunLike.ext s₁ s₂ h
@[simp, grind =] theorem proj_apply (x : X) : E.proj (s x) = x := s.proj_apply' x
@[simp, grind =] theorem map_symm (x : X) : s (SymmetricRack.symm x) = SymmetricRack.symm (s x) :=
  s.map_symm' x
/-- View `s x` as a point in the fiber `E.Fiber x`. -/
def fiberPt (x : X) : E.Fiber x := ⟨s x, s.proj_apply x⟩
@[simp, grind =] theorem val_fiberPt (x : X) : (s.fiberPt x).val = s x := by rfl
@[simp] theorem fiberSymm_fiberPt (x : X) :
    E.fiberSymm (s.fiberPt x) = s.fiberPt (SymmetricRack.symm x) := Subtype.ext (s.map_symm x).symm
/-- Factor set `σ : FactorSet M` of `s`, uniquely solving `s y ◃ s x = (σ x y +ᵥ s(y ◃ x)).val`. -/
def factorSet : FactorSet M := fun x y ↦ E.fiberAct (s.fiberPt x) (s.fiberPt y) -ᵥ s.fiberPt (y ◃ x)
theorem factorSet_def (x y : X) :
    s.factorSet x y = E.fiberAct (s.fiberPt x) (s.fiberPt y) -ᵥ s.fiberPt (y ◃ x) := by rfl
@[simp] theorem fiberAct_fiberPt (x y : X) :
    E.fiberAct (s.fiberPt x) (s.fiberPt y) = s.factorSet x y +ᵥ s.fiberPt (y ◃ x) :=
  (vsub_vadd (E.fiberAct (s.fiberPt x) (s.fiberPt y)) (s.fiberPt (y ◃ x))).symm
/-- Defining factor set relation `s y ◃ s x = (s.factorSet x y +ᵥ s.fiberPt (y ◃ x)).val`. -/
theorem act_apply (x y : X) : s y ◃ s x = (s.factorSet x y +ᵥ s.fiberPt (y ◃ x)).val :=
  congrArg Subtype.val (s.fiberAct_fiberPt x y)
/-- Uniqueness characterization of `s.factorSet x y` in `M.fiber (y ◃ x)`. -/
theorem eq_factorSet_iff {x y : X} {c : M.fiber (y ◃ x)} :
    c = s.factorSet x y ↔ s y ◃ s x = (c +ᵥ s.fiberPt (y ◃ x)).val :=
  ⟨fun h ↦ h ▸ s.act_apply x y, fun h ↦ vadd_right_cancel (s.fiberPt (y ◃ x))
    ((Subtype.ext h).symm.trans (s.fiberAct_fiberPt x y))⟩
/-- Explicit rack operation formula on `E.Carrier` relative to `s`. -/
theorem vadd_act_vadd (x y : X) (a : M.fiber x) (b : M.fiber y) :
    (b +ᵥ s.fiberPt y).val ◃ (a +ᵥ s.fiberPt x).val =
      ((M.phi x y a + M.psi x y b + s.factorSet x y) +ᵥ s.fiberPt (y ◃ x)).val := by
  change (E.fiberAct (a +ᵥ s.fiberPt x) (b +ᵥ s.fiberPt y)).val = _
  rw [E.fiberAct_vadd_vadd, s.fiberAct_fiberPt, vadd_vadd, add_assoc]
end ExtensionSection

/-- Equivalence between extensions `E₁` and `E₂`: a symmetric rack isomorphism respecting
projections (EE1) and fiberwise torsor actions (EE2). -/
structure SymRackExtensionEquiv {X : Type u} [SymmetricRack X] {M : SymRackModule.{u, v} X}
    (E₁ : SymRackExtension.{u, v, w₁} M) (E₂ : SymRackExtension.{u, v, w₂} M) :
    Type (max u v w₁ w₂) where
  /-- Underlying symmetric rack isomorphism `Φ : E₁.Carrier ≃ E₂.Carrier`. -/
  equiv : SymRackEquiv E₁.Carrier E₂.Carrier
  /-- Projection compatibility (EE1): `f₂(Φ(e)) = f₁(e)`. -/
  proj_apply : ∀ e : E₁.Carrier, E₂.proj (equiv e) = E₁.proj e
  /-- Action compatibility (EE2): `Φ(a +ᵥ s) = a +ᵥ Φ(s)` on each fiber `E₁.Fiber x`. -/
  map_vadd : ∀ (x : X) (a : M.fiber x) (s : E₁.Fiber x),
    equiv (a +ᵥ s).val = (a +ᵥ (⟨equiv s.val, (proj_apply s.val).trans s.2⟩ : E₂.Fiber x)).val

namespace SymRackExtensionEquiv
variable {X : Type u} [SymmetricRack X] {M : SymRackModule.{u, v} X}
  {E₁ : SymRackExtension.{u, v, w₁} M} {E₂ : SymRackExtension.{u, v, w₂} M}
  {E₃ : SymRackExtension.{u, v, w₃} M} (Φ : SymRackExtensionEquiv E₁ E₂)
@[ext] theorem ext {Φ₁ Φ₂ : SymRackExtensionEquiv E₁ E₂}
    (h : ∀ e : E₁.Carrier, Φ₁.equiv e = Φ₂.equiv e) : Φ₁ = Φ₂ := by
  obtain ⟨e₁, _, _⟩ := Φ₁; obtain ⟨e₂, _, _⟩ := Φ₂; congr; exact SymRackEquiv.ext h
/-- Fiber map `E₁.Fiber x → E₂.Fiber x` induced by an equivalence of extensions. -/
def mapFiber {x : X} (s : E₁.Fiber x) : E₂.Fiber x := ⟨Φ.equiv s.val, (Φ.proj_apply _).trans s.2⟩
@[simp, grind =] theorem val_mapFiber {x : X} (s : E₁.Fiber x) :
    (Φ.mapFiber s).val = Φ.equiv s.val := by rfl
@[simp] theorem mapFiber_vadd {x : X} (a : M.fiber x) (s : E₁.Fiber x) :
    Φ.mapFiber (a +ᵥ s) = a +ᵥ Φ.mapFiber s := Subtype.ext (Φ.map_vadd x a s)
@[simp] theorem mapFiber_vsub {x : X} (s₁ s₂ : E₁.Fiber x) :
    Φ.mapFiber s₁ -ᵥ Φ.mapFiber s₂ = s₁ -ᵥ s₂ := by
  apply vadd_right_cancel (Φ.mapFiber s₂); rw [vsub_vadd, ← Φ.mapFiber_vadd, vsub_vadd]
/-- Identity equivalence of a symmetric rack extension. -/
@[refl] def refl (E : SymRackExtension.{u, v, w₁} M) : SymRackExtensionEquiv E E :=
  ⟨SymRackEquiv.refl E.Carrier, fun _ ↦ rfl, fun _ _ _ ↦ rfl⟩
@[simp, grind =] theorem refl_equiv (E : SymRackExtension.{u, v, w₁} M) :
    (refl E).equiv = SymRackEquiv.refl E.Carrier := by rfl
/-- Inverse of an equivalence of symmetric rack extensions. -/
@[symm] def symm : SymRackExtensionEquiv E₂ E₁ where
  equiv := Φ.equiv.symm
  proj_apply e := by simpa [Φ.equiv.apply_symm_apply] using (Φ.proj_apply (Φ.equiv.symm e)).symm
  map_vadd x a s := Φ.equiv.injective <| by
    let s' : E₁.Fiber x := ⟨Φ.equiv.symm s.val, by
      have h := Φ.proj_apply (Φ.equiv.symm s.val)
      rw [Φ.equiv.apply_symm_apply] at h; exact h.symm.trans s.2⟩
    have hs' : (⟨Φ.equiv s'.val, (Φ.proj_apply s'.val).trans s'.2⟩ : E₂.Fiber x) = s :=
      Subtype.ext (Φ.equiv.apply_symm_apply s.val)
    rw [Φ.equiv.apply_symm_apply]
    exact ((Φ.map_vadd x a s').trans (congrArg Subtype.val (congrArg (a +ᵥ ·) hs'))).symm
@[simp, grind =] theorem symm_equiv : Φ.symm.equiv = Φ.equiv.symm := by rfl
/-- Composition of equivalences of symmetric rack extensions in diagram order. -/
@[trans] def trans (Φ₁ : SymRackExtensionEquiv E₁ E₂) (Φ₂ : SymRackExtensionEquiv E₂ E₃) :
    SymRackExtensionEquiv E₁ E₃ where
  equiv := Φ₁.equiv.trans Φ₂.equiv
  proj_apply e := (Φ₂.proj_apply (Φ₁.equiv e)).trans (Φ₁.proj_apply e)
  map_vadd x a s := (congrArg Φ₂.equiv (Φ₁.map_vadd x a s)).trans (Φ₂.map_vadd x a (Φ₁.mapFiber s))
@[simp, grind =] theorem trans_equiv (Φ₁ : SymRackExtensionEquiv E₁ E₂)
    (Φ₂ : SymRackExtensionEquiv E₂ E₃) : (Φ₁.trans Φ₂).equiv = Φ₁.equiv.trans Φ₂.equiv := by rfl
/-- Push an `ExtensionSection E₁` forward along `Φ : SymRackExtensionEquiv E₁ E₂`. -/
def mapSection (s : ExtensionSection E₁) : ExtensionSection E₂ :=
  ⟨fun x ↦ Φ.equiv (s x), fun x ↦ (Φ.proj_apply (s x)).trans (s.proj_apply x),
    fun x ↦ by rw [s.map_symm, Φ.equiv.map_symm]⟩
@[simp, grind =] theorem mapSection_apply (s : ExtensionSection E₁) (x : X) :
    Φ.mapSection s x = Φ.equiv (s x) := by rfl
@[simp] theorem mapSection_fiberPt (s : ExtensionSection E₁) (x : X) :
    (Φ.mapSection s).fiberPt x = Φ.mapFiber (s.fiberPt x) := by rfl
/-- Pushing a section along an extension equivalence preserves its factor set identically. -/
@[simp] theorem factorSet_mapSection (s : ExtensionSection E₁) :
    (Φ.mapSection s).factorSet = s.factorSet := by
  funext x y
  have hact : E₂.fiberAct ((Φ.mapSection s).fiberPt x) ((Φ.mapSection s).fiberPt y) =
      Φ.mapFiber (E₁.fiberAct (s.fiberPt x) (s.fiberPt y)) :=
    Subtype.ext (Φ.equiv.map_act (s y) (s x)).symm
  rw [ExtensionSection.factorSet_def, ExtensionSection.factorSet_def, hact, mapSection_fiberPt,
    Φ.mapFiber_vsub]
end SymRackExtensionEquiv

namespace SymRackExtension
variable {X : Type u} [SymmetricRack X] {M : SymRackModule.{u, v} X}
  {E₁ : SymRackExtension.{u, v, w₁} M} {E₂ : SymRackExtension.{u, v, w₂} M}
  {E₃ : SymRackExtension.{u, v, w₃} M}
/-- Equivalence relation `Nonempty (SymRackExtensionEquiv E₁ E₂)` on extensions. -/
def IsEquivalent (E₁ : SymRackExtension.{u, v, w₁} M) (E₂ : SymRackExtension.{u, v, w₂} M) : Prop :=
  Nonempty (SymRackExtensionEquiv E₁ E₂)
theorem isEquivalent_def (E₁ : SymRackExtension.{u, v, w₁} M) (E₂ : SymRackExtension.{u, v, w₂} M) :
    E₁.IsEquivalent E₂ = Nonempty (SymRackExtensionEquiv E₁ E₂) := by rfl
@[simp, grind =] theorem isEquivalent_iff :
    E₁.IsEquivalent E₂ ↔ Nonempty (SymRackExtensionEquiv E₁ E₂) := by exact Iff.rfl
/-- Reflexivity of `SymRackExtension.IsEquivalent`. -/
@[refl] theorem IsEquivalent.refl (E : SymRackExtension.{u, v, w} M) : E.IsEquivalent E := ⟨.refl E⟩
/-- Symmetry of `SymRackExtension.IsEquivalent`. -/
@[symm] theorem IsEquivalent.symm (h : E₁.IsEquivalent E₂) : E₂.IsEquivalent E₁ := h.map .symm
/-- Transitivity of `SymRackExtension.IsEquivalent`. -/
@[trans] theorem IsEquivalent.trans (h₁ : E₁.IsEquivalent E₂) (h₂ : E₂.IsEquivalent E₃) :
    E₁.IsEquivalent E₃ := ⟨h₁.some.trans h₂.some⟩
/-- `Setoid` structure on `SymRackExtension.{u, v, w} M` given by `IsEquivalent`. -/
@[expose] def instSetoid (M : SymRackModule.{u, v} X) : Setoid (SymRackExtension.{u, v, w} M) :=
  ⟨IsEquivalent, IsEquivalent.refl, IsEquivalent.symm, IsEquivalent.trans⟩
/-- Predicate stating that `E` admits at least one involution-equivariant section. -/
def HasEquivariantSection (E : SymRackExtension.{u, v, w} M) : Prop := Nonempty (ExtensionSection E)
theorem hasEquivariantSection_def (E : SymRackExtension.{u, v, w} M) :
    E.HasEquivariantSection = Nonempty (ExtensionSection E) := by rfl
@[simp, grind =] theorem hasEquivariantSection_iff (E : SymRackExtension.{u, v, w} M) :
    E.HasEquivariantSection ↔ Nonempty (ExtensionSection E) := by exact Iff.rfl
/-- `HasEquivariantSection` is invariant under equivalence of extensions. -/
theorem HasEquivariantSection.congr (h : E₁.IsEquivalent E₂) :
    E₁.HasEquivariantSection ↔ E₂.HasEquivariantSection :=
  ⟨fun ⟨s⟩ ↦ ⟨h.some.mapSection s⟩, fun ⟨t⟩ ↦ ⟨h.some.symm.mapSection t⟩⟩
private def symmOrbitSetoid : Setoid X where
  r x y := x = y ∨ SymmetricRack.symm x = y
  iseqv := ⟨fun _ ↦ Or.inl rfl,
    fun {_ _} h ↦ h.elim (Or.inl ∘ Eq.symm) (fun h ↦ Or.inr (by rw [← h, SymmetricRack.symm_symm])),
    fun {_ _ _} h₁ h₂ ↦ by
      rcases h₁ with rfl | h₁ <;> rcases h₂ with rfl | h₂
      · exact Or.inl rfl
      · exact Or.inr h₂
      · exact Or.inr h₁
      · exact Or.inl (by rw [← h₂, ← h₁, SymmetricRack.symm_symm])⟩
/-- Explicit section of `E` whenever `symm` on `X` has no fixed points. -/
noncomputable def sectionOfSymmNe (hfree : ∀ x : X, SymmetricRack.symm x ≠ x)
    (E : SymRackExtension.{u, v, w} M) : ExtensionSection E := by
  classical
  let S := symmOrbitSetoid (X := X); let q : X → Quotient S := Quotient.mk S
  let liftRep : Quotient S → E.Carrier := fun c ↦ (E.proj_surjective c.out).choose
  have hlift : ∀ c, E.proj (liftRep c) = c.out := fun c ↦ (E.proj_surjective c.out).choose_spec
  have hq_symm : ∀ x, q (SymmetricRack.symm x) = q x :=
    fun x ↦ Quotient.sound (Or.inr (SymmetricRack.symm_symm x))
  have hout : ∀ x, (q x).out = x ∨ SymmetricRack.symm (q x).out = x :=
    fun x ↦ Quotient.exact (Quotient.out_eq (q x))
  refine ⟨fun x ↦ if x = (q x).out then liftRep (q x) else SymmetricRack.symm (liftRep (q x)),
    fun x ↦ ?_, fun x ↦ ?_⟩
  · by_cases hx : x = (q x).out
    · rw [ite_eq_left hx, hlift, ← hx]
    · rw [ite_eq_right hx, E.proj.map_symm, hlift]; exact (hout x).resolve_left (Ne.symm hx)
  · rw [hq_symm x]; by_cases hx : x = (q x).out
    · rw [ite_eq_right (hx ▸ hfree x), ite_eq_left hx]
    · have heq : SymmetricRack.symm x = (q x).out := by
        nth_rw 1 [← (hout x).resolve_left (Ne.symm hx)]; exact SymmetricRack.symm_symm _
      rw [ite_eq_left heq, ite_eq_right hx, SymmetricRack.symm_symm]
/-- Every symmetric rack extension over a fixed-point-free base admits a section. -/
theorem hasEquivariantSection_of_symm_ne (hfree : ∀ x : X, SymmetricRack.symm x ≠ x)
    (E : SymRackExtension.{u, v, w} M) : E.HasEquivariantSection := ⟨sectionOfSymmNe hfree E⟩
end SymRackExtension

/-- Bundled equivalence between symmetric quandle extensions. -/
abbrev SymQuandleExtensionEquiv {X : Type u} [SymmetricQuandle X] {M : SymQuandleModule.{u, v} X}
    (E₁ : SymQuandleExtension.{u, v, w₁} M) (E₂ : SymQuandleExtension.{u, v, w₂} M) :
    Type (max u v w₁ w₂) :=
  SymRackExtensionEquiv E₁.toSymRackExtension E₂.toSymRackExtension

namespace SymQuandleExtension
variable {X : Type u} [SymmetricQuandle X] {M : SymQuandleModule.{u, v} X}
  {E₁ : SymQuandleExtension.{u, v, w₁} M} {E₂ : SymQuandleExtension.{u, v, w₂} M}
  {E₃ : SymQuandleExtension.{u, v, w₃} M}
/-- Equivalence relation on symmetric quandle extensions via underlying rack extensions. -/
@[expose] def IsEquivalent (E₁ : SymQuandleExtension.{u, v, w₁} M)
    (E₂ : SymQuandleExtension.{u, v, w₂} M) : Prop :=
  E₁.toSymRackExtension.IsEquivalent E₂.toSymRackExtension
theorem isEquivalent_def (E₁ : SymQuandleExtension.{u, v, w₁} M)
    (E₂ : SymQuandleExtension.{u, v, w₂} M) :
    E₁.IsEquivalent E₂ = E₁.toSymRackExtension.IsEquivalent E₂.toSymRackExtension := by rfl
@[simp, grind =] theorem isEquivalent_iff :
    E₁.IsEquivalent E₂ ↔ Nonempty (SymQuandleExtensionEquiv E₁ E₂) := by exact Iff.rfl
/-- Reflexivity of `SymQuandleExtension.IsEquivalent`. -/
@[refl] theorem IsEquivalent.refl (E : SymQuandleExtension.{u, v, w} M) : E.IsEquivalent E :=
  ⟨.refl E.toSymRackExtension⟩
/-- Symmetry of `SymQuandleExtension.IsEquivalent`. -/
@[symm] theorem IsEquivalent.symm (h : E₁.IsEquivalent E₂) : E₂.IsEquivalent E₁ :=
  SymRackExtension.IsEquivalent.symm h
/-- Transitivity of `SymQuandleExtension.IsEquivalent`. -/
@[trans] theorem IsEquivalent.trans (h₁ : E₁.IsEquivalent E₂) (h₂ : E₂.IsEquivalent E₃) :
    E₁.IsEquivalent E₃ := SymRackExtension.IsEquivalent.trans h₁ h₂
/-- `Setoid` structure on `SymQuandleExtension.{u, v, w} M` given by `IsEquivalent`. -/
@[expose] def instSetoid (M : SymQuandleModule.{u, v} X) :
    Setoid (SymQuandleExtension.{u, v, w} M) :=
  ⟨IsEquivalent, IsEquivalent.refl, IsEquivalent.symm, IsEquivalent.trans⟩
/-- Predicate stating that a symmetric quandle extension admits a section. -/
@[expose] def HasEquivariantSection (E : SymQuandleExtension.{u, v, w} M) : Prop :=
  E.toSymRackExtension.HasEquivariantSection
theorem hasEquivariantSection_def (E : SymQuandleExtension.{u, v, w} M) :
    E.HasEquivariantSection = E.toSymRackExtension.HasEquivariantSection := by rfl
@[simp, grind =] theorem hasEquivariantSection_iff (E : SymQuandleExtension.{u, v, w} M) :
    E.HasEquivariantSection ↔ Nonempty (ExtensionSection E.toSymRackExtension) := by exact Iff.rfl
/-- Every symmetric quandle extension over a fixed-point-free base admits a section. -/
theorem hasEquivariantSection_of_symm_ne (hfree : ∀ x : X, SymmetricRack.symm x ≠ x)
    (E : SymQuandleExtension.{u, v, w} M) : E.HasEquivariantSection :=
  SymRackExtension.hasEquivariantSection_of_symm_ne hfree E.toSymRackExtension
end SymQuandleExtension

/-! ### Factor Set Equations and Model Extensions -/

/-- Factor set predicate encoding the symmetric rack 2-cocycle identities (F1), (F2), and (F3). -/
def IsFactorSet {X : Type u} [SymmetricRack X] (M : SymRackModule.{u, v} X)
    (σ : FactorSet M) : Prop :=
  (∀ x y z : X, σ (y ◃ x) z + M.phi (y ◃ x) z (σ x y) =
    M.transport (Shelf.self_distrib (α := X)).symm
      (M.phi (z ◃ x) (z ◃ y) (σ x z) + σ (z ◃ x) (z ◃ y) + M.psi (z ◃ x) (z ◃ y) (σ y z))) ∧
  (∀ x y : X, σ (SymmetricRack.symm x) y =
    M.transport (SymmetricRack.symm_act x y) (M.eta (y ◃ x) (σ x y))) ∧
  (∀ x y : X, M.phi (SymmetricRack.symm y ◃ x) y (σ x (SymmetricRack.symm y)) =
    -σ (SymmetricRack.symm y ◃ x) y)

theorem isFactorSet_def {X : Type u} [SymmetricRack X] (M : SymRackModule.{u, v} X)
    (σ : FactorSet M) : IsFactorSet M σ =
      ((∀ x y z : X, σ (y ◃ x) z + M.phi (y ◃ x) z (σ x y) =
        M.transport (Shelf.self_distrib (α := X)).symm
          (M.phi (z ◃ x) (z ◃ y) (σ x z) + σ (z ◃ x) (z ◃ y) + M.psi (z ◃ x) (z ◃ y) (σ y z))) ∧
      (∀ x y : X, σ (SymmetricRack.symm x) y =
        M.transport (SymmetricRack.symm_act x y) (M.eta (y ◃ x) (σ x y))) ∧
      (∀ x y : X, M.phi (SymmetricRack.symm y ◃ x) y (σ x (SymmetricRack.symm y)) =
        -σ (SymmetricRack.symm y ◃ x) y)) := by rfl

theorem isFactorSet_iff {X : Type u} [SymmetricRack X] {M : SymRackModule.{u, v} X}
    {σ : FactorSet M} : IsFactorSet M σ ↔
      (∀ x y z : X, σ (y ◃ x) z + M.phi (y ◃ x) z (σ x y) =
        M.transport (Shelf.self_distrib (α := X)).symm
          (M.phi (z ◃ x) (z ◃ y) (σ x z) + σ (z ◃ x) (z ◃ y) + M.psi (z ◃ x) (z ◃ y) (σ y z))) ∧
      (∀ x y : X, σ (SymmetricRack.symm x) y =
        M.transport (SymmetricRack.symm_act x y) (M.eta (y ◃ x) (σ x y))) ∧
      (∀ x y : X, M.phi (SymmetricRack.symm y ◃ x) y (σ x (SymmetricRack.symm y)) =
        -σ (SymmetricRack.symm y ◃ x) y) := by exact Iff.rfl

namespace IsFactorSet
variable {X : Type u} [SymmetricRack X] {M : SymRackModule.{u, v} X} {σ : FactorSet M}
/-- Factor set identity (F1). -/
theorem f1 (h : IsFactorSet M σ) (x y z : X) : σ (y ◃ x) z + M.phi (y ◃ x) z (σ x y) =
    M.transport (Shelf.self_distrib (α := X)).symm
      (M.phi (z ◃ x) (z ◃ y) (σ x z) + σ (z ◃ x) (z ◃ y) + M.psi (z ◃ x) (z ◃ y) (σ y z)) :=
  h.1 x y z
/-- Factor set identity (F2). -/
theorem f2 (h : IsFactorSet M σ) (x y : X) :
    σ (SymmetricRack.symm x) y = M.transport (SymmetricRack.symm_act x y) (M.eta (y ◃ x) (σ x y)) :=
  h.2.1 x y
/-- Factor set identity (F3). -/
theorem f3 (h : IsFactorSet M σ) (x y : X) :
    M.phi (SymmetricRack.symm y ◃ x) y (σ x (SymmetricRack.symm y)) =
      -σ (SymmetricRack.symm y ◃ x) y := h.2.2 x y
/-- The zero family `0 : FactorSet M` satisfies `IsFactorSet M`. -/
theorem zero : IsFactorSet M 0 := ⟨fun _ _ _ ↦ by simp, fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩
end IsFactorSet

/-- Symmetric quandle factor set predicate: `IsFactorSet` together with `∀ x, σ x x = 0` (F4). -/
def IsQuandleFactorSet {X : Type u} [SymmetricQuandle X] (M : SymQuandleModule.{u, v} X)
    (σ : FactorSet M.toSymRackModule) : Prop :=
  IsFactorSet M.toSymRackModule σ ∧ ∀ x : X, σ x x = 0
theorem isQuandleFactorSet_def {X : Type u} [SymmetricQuandle X] (M : SymQuandleModule.{u, v} X)
    (σ : FactorSet M.toSymRackModule) :
    IsQuandleFactorSet M σ = (IsFactorSet M.toSymRackModule σ ∧ ∀ x : X, σ x x = 0) := by rfl
theorem isQuandleFactorSet_iff {X : Type u} [SymmetricQuandle X]
    {M : SymQuandleModule.{u, v} X} {σ : FactorSet M.toSymRackModule} :
    IsQuandleFactorSet M σ ↔ IsFactorSet M.toSymRackModule σ ∧ ∀ x : X, σ x x = 0 := by
  exact Iff.rfl

namespace IsQuandleFactorSet
variable {X : Type u} [SymmetricQuandle X] {M : SymQuandleModule.{u, v} X}
  {σ : FactorSet M.toSymRackModule}
/-- Underlying `IsFactorSet` proof of a symmetric quandle factor set. -/
theorem isFactorSet (h : IsQuandleFactorSet M σ) : IsFactorSet M.toSymRackModule σ := h.1
/-- Diagonal vanishing condition (F4) `σ x x = 0`. -/
theorem diag_zero (h : IsQuandleFactorSet M σ) (x : X) : σ x x = 0 := h.2 x
/-- The zero family satisfies `IsQuandleFactorSet M`. -/
theorem zero : IsQuandleFactorSet M 0 := ⟨IsFactorSet.zero, fun _ ↦ rfl⟩
end IsQuandleFactorSet

/-- Carrier `E(M, σ) = {(a, x) | x ∈ X, a ∈ M.fiber x}` of the model extension for `(M, σ)`. -/
structure ModelExtCarrier {X : Type u} [SymmetricRack X]
    (M : SymRackModule.{u, v} X) (σ : FactorSet M) : Type (max u v) where
  /-- Base coordinate `x : X`. -/
  base : X
  /-- Fiber coordinate `a : M.fiber base`. -/
  val : M.fiber base

namespace ModelExtCarrier
section RackOps
variable {X : Type u} [SymmetricRack X] {M : SymRackModule.{u, v} X} {σ : FactorSet M}
/-- Equality in `ModelExtCarrier M σ` via base equality and fiber transport. -/
theorem ext_iff {p q : ModelExtCarrier M σ} :
    p = q ↔ ∃ h : p.base = q.base, M.transport h p.val = q.val := by
  rcases p with ⟨x, a⟩; rcases q with ⟨y, b⟩
  refine ⟨fun h ↦ by cases h; exact ⟨rfl, rfl⟩, ?_⟩
  rintro ⟨h, hab⟩; change x = y at h; subst h; exact congrArg (ModelExtCarrier.mk x) hab
private theorem mk_eq_iff {x y : X} {a : M.fiber x} {b : M.fiber y} :
    (⟨x, a⟩ : ModelExtCarrier M σ) = ⟨y, b⟩ ↔ ∃ h : x = y, M.transport h a = b := ext_iff
/-- Equality of `ModelExtCarrier` elements over the same basepoint `x`. -/
theorem mk_eq_mk_iff {x : X} {a b : M.fiber x} :
    (⟨x, a⟩ : ModelExtCarrier M σ) = ⟨x, b⟩ ↔ a = b :=
  ⟨fun h ↦ by cases h; rfl, congrArg (ModelExtCarrier.mk x)⟩
/-- Model forward left action `⟨y, b⟩ ◃ ⟨x, a⟩ = ⟨y ◃ x, ϕ_{x,y}(a) + ψ_{x,y}(b) + σ_{x,y}⟩`. -/
@[expose] def modelAct (q p : ModelExtCarrier M σ) : ModelExtCarrier M σ :=
  ⟨q.base ◃ p.base, M.phi p.base q.base p.val + M.psi p.base q.base q.val + σ p.base q.base⟩
/-- Model inverse left action solving `modelAct q (modelInvAct q p) = p`. -/
@[expose] def modelInvAct (q p : ModelExtCarrier M σ) : ModelExtCarrier M σ :=
  ⟨q.base ◃⁻¹ p.base, (M.phiEquiv (q.base ◃⁻¹ p.base) q.base).symm
    (M.transport (Rack.right_inv q.base p.base).symm p.val -
      σ (q.base ◃⁻¹ p.base) q.base - M.psi (q.base ◃⁻¹ p.base) q.base q.val)⟩
/-- Model involution `⟨x, a⟩ ↦ ⟨ρ_X(x), η_x(a)⟩`. -/
@[expose] def modelSymm (p : ModelExtCarrier M σ) : ModelExtCarrier M σ :=
  ⟨SymmetricRack.symm p.base, M.eta p.base p.val⟩
@[simp] theorem modelAct_base (q p : ModelExtCarrier M σ) :
    (modelAct q p).base = q.base ◃ p.base := rfl
@[simp] theorem modelAct_val (q p : ModelExtCarrier M σ) : (modelAct q p).val =
    M.phi p.base q.base p.val + M.psi p.base q.base q.val + σ p.base q.base := rfl
@[simp] theorem modelSymm_base (p : ModelExtCarrier M σ) :
    (modelSymm p).base = SymmetricRack.symm p.base := rfl
@[simp] theorem modelSymm_val (p : ModelExtCarrier M σ) :
    (modelSymm p).val = M.eta p.base p.val := rfl
private theorem factorSet_transport_left (σ : FactorSet M) {x₁ x₂ : X} (h : x₁ = x₂) (y : X) :
    M.transport (congrArg (y ◃ ·) h) (σ x₁ y) = σ x₂ y := by subst h; rfl

/-- `modelInvAct` is a left inverse to `modelAct` for any `σ : FactorSet M`. -/
theorem modelInvAct_modelAct (q p : ModelExtCarrier M σ) : modelInvAct q (modelAct q p) = p := by
  rcases p with ⟨x, a⟩; rcases q with ⟨y, b⟩; dsimp only [modelInvAct, modelAct]
  refine mk_eq_iff.mpr ⟨Rack.left_inv y x, (M.phiEquiv x y).injective ?_⟩
  have hL := Rack.left_inv y x
  rw [SymRackModule.phiEquiv_apply, M.phi_transport_left hL, SymRackModule.phiEquiv_apply,
    ← SymRackModule.phiEquiv_apply, (M.phiEquiv (y ◃⁻¹ (y ◃ x)) y).apply_symm_apply]
  simp only [map_sub, M.transport_trans, factorSet_transport_left σ hL y,
    ← M.psi_eq_transport_left hL b]
  have htr : M.transport ((Rack.right_inv y (y ◃ x)).symm.trans (congrArg (y ◃ ·) hL))
      (M.phi x y a + M.psi x y b + σ x y) = M.phi x y a + M.psi x y b + σ x y := rfl
  rw [htr]; abel
/-- `modelInvAct` is a right inverse to `modelAct` for any `σ : FactorSet M`. -/
theorem modelAct_modelInvAct (q p : ModelExtCarrier M σ) : modelAct q (modelInvAct q p) = p := by
  rcases p with ⟨x, a⟩; rcases q with ⟨y, b⟩; dsimp only [modelAct, modelInvAct]
  refine mk_eq_iff.mpr ⟨Rack.right_inv y x, ?_⟩
  rw [← SymRackModule.phiEquiv_apply, (M.phiEquiv (y ◃⁻¹ x) y).apply_symm_apply]
  have hcancel : M.transport (Rack.right_inv y x).symm a - σ (y ◃⁻¹ x) y -
      M.psi (y ◃⁻¹ x) y b + M.psi (y ◃⁻¹ x) y b + σ (y ◃⁻¹ x) y =
      M.transport (Rack.right_inv y x).symm a := by abel
  rw [hcancel, M.transport_apply_symm]
/-- `modelSymm` is involutive for any `σ : FactorSet M` (S1). -/
theorem modelSymm_modelSymm (p : ModelExtCarrier M σ) : modelSymm (modelSymm p) = p := by
  rcases p with ⟨x, a⟩; dsimp only [modelSymm]; refine mk_eq_iff.mpr ⟨SymmetricRack.symm_symm x, ?_⟩
  rw [M.map_eta_eta x a, M.transport_eq_rec, M.transport_apply_symm]
/-- `modelAct`, `modelInvAct`, and `modelSymm` satisfy self-distributivity and (S2)--(S3) iff
`IsFactorSet M σ` holds. -/
theorem isFactorSet_iff_modelAxioms : IsFactorSet M σ ↔
    (∀ p q r : ModelExtCarrier M σ,
      modelAct r (modelAct q p) = modelAct (modelAct r q) (modelAct r p)) ∧
    (∀ p q : ModelExtCarrier M σ, modelSymm (modelAct q p) = modelAct q (modelSymm p)) ∧
    (∀ p q : ModelExtCarrier M σ, modelAct (modelSymm q) p = modelInvAct q p) := by
  refine ⟨fun hσ ↦ ⟨?_, ?_, ?_⟩, fun ⟨hdist, hs2, hs3⟩ ↦ ⟨?_, ?_, ?_⟩⟩
  · rintro ⟨x, a⟩ ⟨y, b⟩ ⟨z, c⟩; dsimp only [modelAct]
    refine mk_eq_iff.mpr ⟨Shelf.self_distrib, ?_⟩; rw [M.transport_apply_eq_iff]
    have hsum : M.phi (y ◃ x) (z) (M.phi x y a + M.psi x y b + σ x y) + M.psi (y ◃ x) z c +
        σ (y ◃ x) z = M.phi (y ◃ x) z (M.phi x y a) + M.phi (y ◃ x) z (M.psi x y b) +
          M.psi (y ◃ x) z c + (σ (y ◃ x) z + M.phi (y ◃ x) z (σ x y)) := by
      simp only [map_add]; abel
    rw [hsum, M.map_phi_phi x y z a, M.map_phi_psi x y z b, M.map_psi_act x y z c, hσ.f1 x y z]
    simp only [M.transport_eq_rec, map_add]; abel
  · rintro ⟨x, a⟩ ⟨y, b⟩; dsimp only [modelSymm, modelAct]
    refine mk_eq_iff.mpr ⟨SymmetricRack.symm_act x y, ?_⟩; simp only [map_add]
    have hm5 : M.transport (SymmetricRack.symm_act x y) (M.eta (y ◃ x) (M.psi x y b)) =
        M.psi (SymmetricRack.symm x) y b := by simpa using (M.map_psi_symm x y b).symm
    rw [M.map_eta_phi x y a, M.transport_eq_rec, M.transport_apply_symm, hm5, ← hσ.f2 x y]
  · rintro ⟨x, a⟩ ⟨y, b⟩; have hact := SymmetricRack.symm_act_eq_invAct x y
    dsimp only [modelAct, modelSymm, modelInvAct]
    refine mk_eq_iff.mpr ⟨hact, (M.phiEquiv (y ◃⁻¹ x) y).injective ?_⟩
    rw [SymRackModule.phiEquiv_apply, (M.phiEquiv (y ◃⁻¹ x) y).apply_symm_apply,
      M.phi_transport_left hact]; simp only [map_add]
    rw [M.map_phi_inv x y a, M.transport_eq_rec, M.map_phi_psi_eta x y b, hσ.f3 x y]
    simp only [map_neg, M.transport_trans]
    have htr : M.transport ((SymRack.act_symm_act x y).symm.trans (congrArg (y ◃ ·) hact)) a =
        M.transport (Rack.right_inv y x).symm a := rfl
    rw [htr, ← M.psi_eq_transport_left hact b, factorSet_transport_left σ hact y]; abel
  · intro x y z; have heq := hdist ⟨x, 0⟩ ⟨y, 0⟩ ⟨z, 0⟩; dsimp only [modelAct] at heq
    obtain ⟨h, hval⟩ := mk_eq_iff.mp heq
    have hh : h = Shelf.self_distrib := Subsingleton.elim _ _; subst hh
    rw [M.transport_apply_eq_iff] at hval; simp only [map_zero, zero_add, add_zero] at hval
    exact (add_comm _ _).trans
      (hval.trans (congrArg (M.transport (Shelf.self_distrib (α := X)).symm) (by abel)))
  · intro x y; have heq := hs2 ⟨x, 0⟩ ⟨y, 0⟩; dsimp only [modelSymm, modelAct] at heq
    obtain ⟨h, hval⟩ := mk_eq_iff.mp heq
    have hh : h = SymmetricRack.symm_act x y := Subsingleton.elim _ _; subst hh
    simpa only [map_zero, zero_add, add_zero] using hval.symm
  · intro x y
    have hcan : modelAct (⟨y, 0⟩ : ModelExtCarrier M σ)
        (modelAct (modelSymm ⟨y, 0⟩) ⟨x, 0⟩) = ⟨x, 0⟩ := by rw [hs3, modelAct_modelInvAct]
    dsimp only [modelAct, modelSymm] at hcan; obtain ⟨_, hval⟩ := mk_eq_iff.mp hcan
    rw [M.transport_apply_eq_iff] at hval; simp only [map_zero, zero_add, add_zero] at hval
    exact eq_neg_of_add_eq_zero_left hval

/-- Build a `SymmetricRack` structure on `ModelExtCarrier M σ` from `hσ : IsFactorSet M σ`. -/
@[expose, instance_reducible]
def symmetricRackOfFactorSet (M : SymRackModule.{u, v} X) (σ : FactorSet M)
    (hσ : IsFactorSet M σ) : SymmetricRack (ModelExtCarrier M σ) :=
  have ⟨hdist, hs2, hs3⟩ := isFactorSet_iff_modelAxioms.mp hσ
  { act := modelAct, self_distrib := fun {x y z} ↦ hdist z y x, invAct := modelInvAct,
    left_inv := modelInvAct_modelAct, right_inv := modelAct_modelInvAct, symm := modelSymm,
    symm_symm' := modelSymm_modelSymm, symm_act' := hs2, symm_act_eq_invAct' := hs3 }
end RackOps

/-- Idempotency `modelAct p p = p` holds for all `p` iff `∀ x : X, σ x x = 0` (F4). -/
theorem fix_modelAct_iff {X : Type u} [SymmetricQuandle X] {M : SymQuandleModule.{u, v} X}
    {σ : FactorSet M.toSymRackModule} :
    (∀ p : ModelExtCarrier M.toSymRackModule σ, modelAct p p = p) ↔ ∀ x : X, σ x x = 0 := by
  refine ⟨fun h x ↦ ?_, fun h ⟨x, a⟩ ↦ ?_⟩
  · have hx0 := h ⟨x, 0⟩; dsimp only [modelAct] at hx0; obtain ⟨_, hval⟩ := mk_eq_iff.mp hx0
    rw [M.toSymRackModule.transport_apply_eq_iff] at hval
    simpa only [map_zero, add_zero, zero_add] using hval
  · dsimp only [modelAct]; refine mk_eq_iff.mpr ⟨Quandle.fix, ?_⟩
    rw [M.toSymRackModule.transport_apply_eq_iff, h x, add_zero]; exact M.isQuandleModule x a

/-- Canonical `AddTorsor (M.fiber x)` structure on `{e : ModelExtCarrier M σ // e.base = x}`. -/
@[expose, instance_reducible]
def fiberAddTorsor {X : Type u} [SymmetricRack X] (M : SymRackModule.{u, v} X)
    (σ : FactorSet M) (x : X) : AddTorsor (M.fiber x) {e : ModelExtCarrier M σ // e.base = x} where
  vadd a s := ⟨⟨x, a + M.transport s.2 s.1.val⟩, rfl⟩
  zero_vadd := fun ⟨⟨_, b⟩, hs⟩ ↦ by
    change _ = x at hs; subst hs; exact Subtype.ext (mk_eq_mk_iff.mpr (zero_add b))
  add_vadd a₁ a₂ := fun ⟨⟨_, b⟩, hs⟩ ↦ by
    change _ = x at hs; subst hs; exact Subtype.ext (mk_eq_mk_iff.mpr (add_assoc a₁ a₂ b))
  vsub s₁ s₂ := M.transport s₁.2 s₁.1.val - M.transport s₂.2 s₂.1.val
  nonempty := ⟨⟨⟨x, 0⟩, rfl⟩⟩
  vsub_vadd' := fun ⟨⟨x₁, b₁⟩, h₁⟩ ⟨⟨_, b₂⟩, h₂⟩ ↦ by
    change x₁ = x at h₁; subst h₁; change _ = x₁ at h₂; subst h₂
    exact Subtype.ext (mk_eq_mk_iff.mpr (sub_add_cancel b₁ b₂))
  vadd_vsub' a := fun ⟨⟨_, b⟩, hs⟩ ↦ by
    change _ = x at hs; subst hs; exact add_sub_cancel_right a b
end ModelExtCarrier

section ModelExtension
variable {X : Type u} [SymmetricRack X]
/-- The model symmetric rack extension `E(M, σ)` associated to `hσ : IsFactorSet M σ`. -/
@[expose] def modelExtension (M : SymRackModule.{u, v} X) (σ : FactorSet M)
    (hσ : IsFactorSet M σ) : SymRackExtension.{u, v, max u v} M :=
  let instSR : SymmetricRack (ModelExtCarrier M σ) :=
    ModelExtCarrier.symmetricRackOfFactorSet M σ hσ
  let projHom : @SymRackHom (ModelExtCarrier M σ) X instSR _ :=
    { toFun := ModelExtCarrier.base, map_act' := rfl, map_symm' := fun _ ↦ rfl }
  { Carrier := ModelExtCarrier M σ, instSymmetricRack := instSR, proj := projHom,
    proj_surjective := fun x ↦ ⟨⟨x, 0⟩, rfl⟩,
    instAddTorsor := ModelExtCarrier.fiberAddTorsor M σ,
    act_vadd_right := fun x y a ⟨⟨x', a'⟩, hs⟩ ⟨⟨y', b'⟩, ht⟩ ↦ by
      change x' = x at hs; subst hs; change y' = y at ht; subst ht
      exact ModelExtCarrier.mk_eq_mk_iff.mpr (by
        change M.phi x' y' (a + a') + M.psi x' y' b' + σ x' y' =
          M.phi x' y' a + (M.phi x' y' a' + M.psi x' y' b' + σ x' y'); rw [map_add]; abel),
    vadd_act_left := fun x y b ⟨⟨x', a'⟩, hs⟩ ⟨⟨y', b'⟩, ht⟩ ↦ by
      change x' = x at hs; subst hs; change y' = y at ht; subst ht
      exact ModelExtCarrier.mk_eq_mk_iff.mpr (by
        change M.phi x' y' a' + M.psi x' y' (b + b') + σ x' y' =
          M.psi x' y' b + (M.phi x' y' a' + M.psi x' y' b' + σ x' y'); rw [map_add]; abel),
    symm_vadd := fun x a ⟨⟨x', a'⟩, hs⟩ ↦ by
      change x' = x at hs; subst hs
      exact ModelExtCarrier.mk_eq_mk_iff.mpr (map_add (M.eta x') a a') }
/-- The canonical zero section `x ↦ ⟨x, 0⟩` of `modelExtension M σ hσ`. -/
def modelSection (M : SymRackModule.{u, v} X) (σ : FactorSet M) (hσ : IsFactorSet M σ) :
    ExtensionSection (modelExtension M σ hσ) :=
  ⟨fun x ↦ ⟨x, 0⟩, fun _ ↦ rfl, fun x ↦ ModelExtCarrier.mk_eq_mk_iff.mpr (map_zero (M.eta x)).symm⟩

section Lemmas
variable {M : SymRackModule.{u, v} X} {σ : FactorSet M} {hσ : IsFactorSet M σ}
@[simp] theorem modelExtension_proj_apply (p : (modelExtension M σ hσ).Carrier) :
    (modelExtension M σ hσ).proj p = p.base := by rfl
@[simp] theorem modelExtension_act (q p : (modelExtension M σ hσ).Carrier) :
    q ◃ p = ModelExtCarrier.modelAct q p := by rfl
@[simp] theorem modelExtension_symm (p : (modelExtension M σ hσ).Carrier) :
    SymmetricRack.symm p = ModelExtCarrier.modelSymm p := by rfl
@[simp] theorem modelExtension_vadd_val {x : X} (a : M.fiber x)
    (s : (modelExtension M σ hσ).Fiber x) :
    (a +ᵥ s).val = ⟨x, a + M.transport s.2 s.1.val⟩ := by rfl
@[simp] theorem modelExtension_vsub {x : X} (s₁ s₂ : (modelExtension M σ hσ).Fiber x) :
    s₁ -ᵥ s₂ = M.transport s₁.2 s₁.1.val - M.transport s₂.2 s₂.1.val := by rfl
@[simp, grind =] theorem modelSection_apply (x : X) :
    modelSection M σ hσ x = (⟨x, 0⟩ : ModelExtCarrier M σ) := by rfl
/-- The canonical zero section of `modelExtension M σ hσ` has factor set `σ`. -/
@[simp] theorem modelSection_factorSet : (modelSection M σ hσ).factorSet = σ := by
  funext x y
  change M.transport rfl (M.phi x y 0 + M.psi x y 0 + σ x y) - M.transport rfl 0 = σ x y; simp
/-- Every model extension admits an involution-equivariant section. -/
theorem modelExtension_hasEquivariantSection (M : SymRackModule.{u, v} X) (σ : FactorSet M)
    (hσ : IsFactorSet M σ) : (modelExtension M σ hσ).HasEquivariantSection := ⟨modelSection M σ hσ⟩
end Lemmas
end ModelExtension

namespace ExtensionSection
variable {X : Type u} [SymmetricRack X] {M : SymRackModule.{u, v} X}
  {E : SymRackExtension.{u, v, w} M} (s : ExtensionSection E)
private theorem fiber_vsub_proj_eq {x : X} (p : E.Fiber x) :
    M.transport p.2 ((⟨p.val, rfl⟩ : E.Fiber (E.proj p.val)) -ᵥ s.fiberPt (E.proj p.val)) =
      p -ᵥ s.fiberPt x := by rcases p with ⟨e, rfl⟩; rfl
/-- Bijection `ModelExtCarrier M s.factorSet ≃ E.Carrier` sending `⟨x, a⟩` to `(a +ᵥ s(x)).val`. -/
def modelCarrierEquiv : ModelExtCarrier M s.factorSet ≃ E.Carrier where
  toFun p := (p.val +ᵥ s.fiberPt p.base).val
  invFun e := ⟨E.proj e, (⟨e, rfl⟩ : E.Fiber (E.proj e)) -ᵥ s.fiberPt (E.proj e)⟩
  left_inv := fun ⟨x, a⟩ ↦ ModelExtCarrier.ext_iff.mpr
    ⟨(a +ᵥ s.fiberPt x).2, (s.fiber_vsub_proj_eq (a +ᵥ s.fiberPt x)).trans (vadd_vsub a _)⟩
  right_inv e :=
    congrArg Subtype.val (vsub_vadd (⟨e, rfl⟩ : E.Fiber (E.proj e)) (s.fiberPt (E.proj e)))
@[simp] theorem modelCarrierEquiv_apply (x : X) (a : M.fiber x) :
    s.modelCarrierEquiv ⟨x, a⟩ = (a +ᵥ s.fiberPt x).val := by rfl
private theorem modelCarrierEquiv_map_act (q p : ModelExtCarrier M s.factorSet) :
    s.modelCarrierEquiv (ModelExtCarrier.modelAct q p) =
      s.modelCarrierEquiv q ◃ s.modelCarrierEquiv p :=
  (s.vadd_act_vadd p.base q.base p.val q.val).symm
private theorem modelCarrierEquiv_map_symm (p : ModelExtCarrier M s.factorSet) :
    s.modelCarrierEquiv (ModelExtCarrier.modelSymm p) =
      SymmetricRack.symm (s.modelCarrierEquiv p) := by
  rcases p with ⟨x, a⟩
  change (M.eta x a +ᵥ s.fiberPt (SymmetricRack.symm x)).val =
    SymmetricRack.symm (a +ᵥ s.fiberPt x).val
  rw [E.symm_vadd x a (s.fiberPt x)]
  exact congrArg Subtype.val (congrArg (M.eta x a +ᵥ ·) (s.fiberSymm_fiberPt x)).symm
/-- For every section `s : ExtensionSection E`, `s.factorSet` satisfies (F1)--(F3). -/
theorem isFactorSet_factorSet : IsFactorSet M s.factorSet := by
  refine ModelExtCarrier.isFactorSet_iff_modelAxioms.mpr ⟨?_, ?_, ?_⟩
  · intro p q r; apply s.modelCarrierEquiv.injective
    rw [s.modelCarrierEquiv_map_act, s.modelCarrierEquiv_map_act, Shelf.self_distrib,
      ← s.modelCarrierEquiv_map_act, ← s.modelCarrierEquiv_map_act, ← s.modelCarrierEquiv_map_act]
  · intro p q; apply s.modelCarrierEquiv.injective
    rw [s.modelCarrierEquiv_map_symm, s.modelCarrierEquiv_map_act, SymmetricRack.symm_act,
      ← s.modelCarrierEquiv_map_symm, ← s.modelCarrierEquiv_map_act]
  · intro p q; apply s.modelCarrierEquiv.injective
    have hinv : s.modelCarrierEquiv q ◃ s.modelCarrierEquiv (ModelExtCarrier.modelInvAct q p) =
        s.modelCarrierEquiv p := by
      rw [← s.modelCarrierEquiv_map_act, ModelExtCarrier.modelAct_modelInvAct]
    rw [s.modelCarrierEquiv_map_act, s.modelCarrierEquiv_map_symm,
      SymmetricRack.symm_act_eq_invAct, ← hinv, Rack.left_inv]
/-- Equivalence between `modelExtension M s.factorSet ...` and `E` via `⟨x, a⟩ ↦ a +ᵥ s(x)`. -/
def modelExtensionEquiv :
    SymRackExtensionEquiv (modelExtension M s.factorSet s.isFactorSet_factorSet) E where
  equiv :=
    { toEquiv := s.modelCarrierEquiv
      map_act' := fun {q p} ↦ s.modelCarrierEquiv_map_act q p
      map_symm' := s.modelCarrierEquiv_map_symm }
  proj_apply p := (p.val +ᵥ s.fiberPt p.base).2
  map_vadd x a := fun ⟨⟨x', b⟩, hp⟩ ↦ by
    change x' = x at hp; subst hp
    change ((a + b) +ᵥ s.fiberPt x').val = (a +ᵥ (b +ᵥ s.fiberPt x')).val; rw [vadd_vadd]
@[simp] theorem modelExtensionEquiv_apply (x : X) (a : M.fiber x) :
    s.modelExtensionEquiv.equiv ⟨x, a⟩ = (a +ᵥ s.fiberPt x).val := by rfl
/-- Every extension `E` with a section `s` is equivalent to `modelExtension M s.factorSet ...`. -/
theorem modelExtension_isEquivalent :
    (modelExtension M s.factorSet s.isFactorSet_factorSet).IsEquivalent E := ⟨s.modelExtensionEquiv⟩
end ExtensionSection

section ModelQuandleExtension
variable {X : Type u} [SymmetricQuandle X]
/-- The model symmetric quandle extension `E(M, σ)` associated to `hσ : IsQuandleFactorSet M σ`. -/
@[expose] def modelQuandleExtension (M : SymQuandleModule.{u, v} X)
    (σ : FactorSet M.toSymRackModule) (hσ : IsQuandleFactorSet M σ) :
    SymQuandleExtension.{u, v, max u v} M :=
  ⟨modelExtension M.toSymRackModule σ hσ.isFactorSet,
    ModelExtCarrier.fix_modelAct_iff.mpr hσ.diag_zero⟩
/-- Canonical zero section of `modelQuandleExtension M σ hσ`. -/
def modelQuandleSection (M : SymQuandleModule.{u, v} X) (σ : FactorSet M.toSymRackModule)
    (hσ : IsQuandleFactorSet M σ) :
    ExtensionSection (modelQuandleExtension M σ hσ).toSymRackExtension :=
  modelSection M.toSymRackModule σ hσ.isFactorSet
@[simp] theorem modelQuandleExtension_toSymRackExtension {M : SymQuandleModule.{u, v} X}
    {σ : FactorSet M.toSymRackModule} {hσ : IsQuandleFactorSet M σ} :
    (modelQuandleExtension M σ hσ).toSymRackExtension =
      modelExtension M.toSymRackModule σ hσ.isFactorSet := rfl
@[simp] theorem modelQuandleSection_factorSet {M : SymQuandleModule.{u, v} X}
    {σ : FactorSet M.toSymRackModule} {hσ : IsQuandleFactorSet M σ} :
    (modelQuandleSection M σ hσ).factorSet = σ := modelSection_factorSet
/-- Every model symmetric quandle extension admits an involution-equivariant section. -/
theorem modelQuandleExtension_hasEquivariantSection (M : SymQuandleModule.{u, v} X)
    (σ : FactorSet M.toSymRackModule) (hσ : IsQuandleFactorSet M σ) :
    (modelQuandleExtension M σ hσ).HasEquivariantSection := ⟨modelQuandleSection M σ hσ⟩
end ModelQuandleExtension

namespace SymQuandleExtension
variable {X : Type u} [SymmetricQuandle X] {M : SymQuandleModule.{u, v} X}
  (E : SymQuandleExtension.{u, v, w} M) (s : ExtensionSection E.toSymRackExtension)
/-- For any symmetric quandle extension `E` and section `s`, `s.factorSet` satisfies (F1)--(F4). -/
theorem isQuandleFactorSet_factorSet : IsQuandleFactorSet M s.factorSet := by
  refine isQuandleFactorSet_iff.mpr ⟨s.isFactorSet_factorSet, fun x ↦ ?_⟩
  refine ModelExtCarrier.fix_modelAct_iff.mp (fun p ↦ s.modelCarrierEquiv.injective ?_) x
  rw [s.modelCarrierEquiv_map_act]; exact E.fix_act (s.modelCarrierEquiv p)
/-- Explicit equivalence between `modelQuandleExtension M s.factorSet ...` and `E`. -/
def modelQuandleExtensionEquiv : SymQuandleExtensionEquiv
    (modelQuandleExtension M s.factorSet (E.isQuandleFactorSet_factorSet s)) E :=
  s.modelExtensionEquiv
/-- Any symmetric quandle extension `E` with a section `s` is equivalent to its model extension. -/
theorem modelQuandleExtension_isEquivalent :
    (modelQuandleExtension M s.factorSet (E.isQuandleFactorSet_factorSet s)).IsEquivalent E :=
  ⟨E.modelQuandleExtensionEquiv s⟩
end SymQuandleExtension

end Papers.arxiv_2401_14143

end
