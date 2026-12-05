module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. Gimenez, G. Pelaitay, W. Zuluaga, "A
   Stone-type duality for semilattices with adjunctions", arXiv:2412.02063v1,
   https://arxiv.org/abs/2412.02063v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Category.Basic
public import Mathlib.CategoryTheory.Iso
public import Mathlib.Data.ENat.Basic
public import Mathlib.Data.Fintype.Order
public import Mathlib.Order.CompleteLattice.Defs
public import Mathlib.Order.GaloisConnection.Defs
public import Mathlib.Order.Hom.BoundedLattice

import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Data.ENat.Monoid
import Mathlib.Data.Set.Image
import Mathlib.Order.CompleteLattice.Basic
import Mathlib.Order.GaloisConnection.Basic

/-!
# Semilattices with an Adjunction (SLatas), Examples, Category, and Congruences

Formalizes SLatas, Section 3 examples, `SLataHom`, `SLataEquiv`, `SLataCat`, congruences
`SLataCon`, quotients, and the First Isomorphism Theorem from `arXiv:2412.02063v1`
(`main.tex`), under standard Lean axioms.

## Source correspondence

- `main.tex` lines 182–236 (`\label{condicion adjuncion ecuacional}`, Examples 3.1–3.6),
  lines 271–281 (Definition 3.3, `SLata`), lines 620–642 (congruences and quotients).

## Formalization notes

- Remark 3.1: omits monotonicity (`Bool.not`).
- Example 3.3: reverses `x ≤ f a` / `f a ≤ x` and omits `sInf`/`sSup` preservation (`Bool` `id`).
- Example 3.5: swaps `(· ∪ {b}) ⊣ (· \ {b})` (`∅, ∅`); `(· \ {b}) ⊣ (· ∪ {b})` holds.
- Example 3.6: swaps `(· + 1) ⊣ (· - 1)` on `ℕ∞` (`0, 0`); `(· - 1) ⊣ (· + 1)` holds.
-/

public section

namespace Papers.arxiv_2412_02063

open CategoryTheory

universe u v w

/-! ### Semilattices with an adjunction (`SLata`) and Remark 3.1 -/

/-- A semilattice with an adjunction (SLata): a meet-semilattice with top `A` equipped with an
adjoint pair `i ⊣ d`. -/
structure SLata (A : Type u) [SemilatticeInf A] [OrderTop A] where
  /-- Left adjoint unary operation. -/
  i : A → A
  /-- Right adjoint unary operation. -/
  d : A → A
  /-- Adjunction witness `i a ≤ b ↔ a ≤ d b`. -/
  gc : GaloisConnection i d

namespace SLata
variable {A : Type u} [SemilatticeInf A] [OrderTop A]

/-- Pointwise extensionality for `SLata A`. -/
@[ext] theorem ext {L₁ L₂ : SLata A} (hi : ∀ a : A, L₁.i a = L₂.i a)
    (hd : ∀ a : A, L₁.d a = L₂.d a) : L₁ = L₂ := by
  cases L₁; cases L₂; simp only [mk.injEq]; exact ⟨funext hi, funext hd⟩

variable (L : SLata A)
theorem le_iff_le {a b : A} : L.i a ≤ b ↔ a ≤ L.d b := L.gc a b
theorem monotone_i : Monotone L.i := L.gc.monotone_l
theorem monotone_d : Monotone L.d := L.gc.monotone_u
@[simp] theorem map_top_d : L.d ⊤ = ⊤ := L.gc.u_top
@[simp] theorem map_inf_d (a b : A) : L.d (a ⊓ b) = L.d a ⊓ L.d b := L.gc.u_inf
theorem i_d_le (a : A) : L.i (L.d a) ≤ a := L.gc.l_u_le a
theorem le_d_i (a : A) : a ≤ L.d (L.i a) := L.gc.le_u_l a
@[simp] theorem i_d_i (a : A) : L.i (L.d (L.i a)) = L.i a := L.gc.l_u_l_eq_l a
@[simp] theorem d_i_d (a : A) : L.d (L.i (L.d a)) = L.d a := L.gc.u_l_u_eq_u a
theorem map_inf_i_le (a b : A) : L.i (a ⊓ b) ≤ L.i a ⊓ L.i b :=
  le_inf (L.monotone_i inf_le_left) (L.monotone_i inf_le_right)
end SLata

/-- Monotonicity of a self-map on a meet-semilattice equals `f (a ⊓ b) ≤ f a ⊓ f b`. -/
theorem monotone_iff_map_inf_le {A : Type*} [SemilatticeInf A] (f : A → A) :
    Monotone f ↔ ∀ a b : A, f (a ⊓ b) ≤ f a ⊓ f b := by
  refine ⟨fun hf a b ↦ le_inf (hf inf_le_left) (hf inf_le_right), fun hf a b hab ↦ ?_⟩
  rw [← inf_eq_left.mpr hab]; exact (hf a b).trans inf_le_right

/-- Characterization of a Galois connection on a preorder via monotonicity and unit/counit. -/
theorem galoisConnection_iff_monotone_and_unit_counit {A : Type*} [Preorder A] {i d : A → A} :
    GaloisConnection i d ↔ Monotone i ∧ Monotone d ∧ ∀ a : A, i (d a) ≤ a ∧ a ≤ d (i a) :=
  ⟨fun gc ↦ ⟨gc.monotone_l, gc.monotone_u, fun a ↦ ⟨gc.l_u_le a, gc.le_u_l a⟩⟩,
   fun ⟨hi, hd, h⟩ ↦ GaloisConnection.monotone_intro hd hi (fun a ↦ (h a).2) (fun a ↦ (h a).1)⟩

/-- Equational characterization of a Galois connection on a meet-semilattice via
meet-inequalities and the unit/counit laws. -/
theorem galoisConnection_iff_inf_le_and_unit_counit {A : Type*} [SemilatticeInf A] {i d : A → A} :
    GaloisConnection i d ↔
      (∀ a b : A, i (a ⊓ b) ≤ i a ⊓ i b) ∧ (∀ a b : A, d (a ⊓ b) ≤ d a ⊓ d b) ∧
        ∀ a : A, i (d a) ≤ a ∧ a ≤ d (i a) := by
  rw [galoisConnection_iff_monotone_and_unit_counit, monotone_iff_map_inf_le,
    monotone_iff_map_inf_le]

/-- Counterexample showing monotonicity cannot be dropped from the unit/counit characterization:
on `Bool`, `Bool.not` satisfies `i (d a) ≤ a ≤ d (i a)` yet fails `GaloisConnection`. -/
theorem remark_3_1_counterexample_bool :
    (∀ a : Bool, Bool.not (Bool.not a) ≤ a ∧ a ≤ Bool.not (Bool.not a)) ∧
      ¬ GaloisConnection Bool.not Bool.not :=
  ⟨fun _ ↦ by simp, fun h ↦ absurd ((h false false).mpr (by decide)) (by decide)⟩

/-! ### Section 3 examples and literal-formula counterexamples -/

/-- The identity SLata on any meet-semilattice with top (`i = id`, `d = id`). -/
def idSLata (A : Type u) [SemilatticeInf A] [OrderTop A] : SLata A := ⟨id, id, GaloisConnection.id⟩
@[simp] theorem idSLata_i (A : Type u) [SemilatticeInf A] [OrderTop A] (a : A) :
    (idSLata A).i a = a := by rfl
@[simp] theorem idSLata_d (A : Type u) [SemilatticeInf A] [OrderTop A] (a : A) :
    (idSLata A).d a = a := by rfl

/-- The constant `⊥`/`⊤` SLata on any bounded meet-semilattice (`i _ = ⊥`, `d _ = ⊤`). -/
def botTopSLata (A : Type u) [SemilatticeInf A] [BoundedOrder A] : SLata A :=
  ⟨fun _ ↦ ⊥, fun _ ↦ ⊤, fun _ _ ↦ by simp⟩
@[simp] theorem botTopSLata_i (A : Type u) [SemilatticeInf A] [BoundedOrder A] (a : A) :
    (botTopSLata A).i a = ⊥ := by rfl
@[simp] theorem botTopSLata_d (A : Type u) [SemilatticeInf A] [BoundedOrder A] (a : A) :
    (botTopSLata A).d a = ⊤ := by rfl

private theorem monotone_of_map_sInf {L : Type*} [CompleteLattice L] {f : L → L}
    (hf : ∀ s : Set L, f (sInf s) = ⨅ x ∈ s, f x) : Monotone f := fun a b hab ↦ by
  have hInf : sInf ({a, b} : Set L) = a :=
    le_antisymm (sInf_le (by simp)) (le_sInf (by rintro x (rfl | rfl); exacts [le_rfl, hab]))
  rw [← hInf, hf {a, b}]; exact iInf₂_le b (by simp)

private theorem monotone_of_map_sSup {L : Type*} [CompleteLattice L] {f : L → L}
    (hf : ∀ s : Set L, f (sSup s) = ⨆ x ∈ s, f x) : Monotone f := fun a b hab ↦ by
  have hSup : sSup ({a, b} : Set L) = b :=
    le_antisymm (sSup_le (by rintro x (rfl | rfl); exacts [hab, le_rfl])) (le_sSup (by simp))
  rw [← hSup, hf {a, b}]; exact le_iSup_of_le a (le_iSup (fun _ ↦ f a) (by simp))

section CompleteLatticeExamples
variable {L : Type u} [CompleteLattice L]

/-- Left-adjoint SLata on a complete lattice `L` for `f : L → L` preserving arbitrary infima,
with `i a = sInf {x | a ≤ f x}` and `d = f`. -/
def completeLatticeLeftAdjointSLata (f : L → L)
    (hf : ∀ s : Set L, f (sInf s) = ⨅ x ∈ s, f x) : SLata L where
  i := fun a ↦ sInf {x : L | a ≤ f x}; d := f
  gc a b := ⟨fun h ↦ (by rw [hf]; exact le_iInf₂ fun _ hx ↦ hx :
      a ≤ f (sInf {x : L | a ≤ f x})).trans (monotone_of_map_sInf hf h), fun h ↦ sInf_le h⟩

@[simp] theorem completeLatticeLeftAdjointSLata_i (f : L → L)
    (hf : ∀ s : Set L, f (sInf s) = ⨅ x ∈ s, f x) (a : L) :
    (completeLatticeLeftAdjointSLata f hf).i a = sInf {x : L | a ≤ f x} := by rfl
@[simp] theorem completeLatticeLeftAdjointSLata_d (f : L → L)
    (hf : ∀ s : Set L, f (sInf s) = ⨅ x ∈ s, f x) (a : L) :
    (completeLatticeLeftAdjointSLata f hf).d a = f a := by rfl

/-- Right-adjoint SLata on a complete lattice `L` for `f : L → L` preserving arbitrary suprema,
with `i = f` and `d a = sSup {x | f x ≤ a}`. -/
def completeLatticeRightAdjointSLata (f : L → L)
    (hf : ∀ s : Set L, f (sSup s) = ⨆ x ∈ s, f x) : SLata L where
  i := f; d := fun a ↦ sSup {x : L | f x ≤ a}
  gc a b := ⟨fun h ↦ le_sSup h, fun h ↦ (monotone_of_map_sSup hf h).trans
    (by rw [hf]; exact iSup₂_le fun _ hx ↦ hx)⟩

@[simp] theorem completeLatticeRightAdjointSLata_i (f : L → L)
    (hf : ∀ s : Set L, f (sSup s) = ⨆ x ∈ s, f x) (a : L) :
    (completeLatticeRightAdjointSLata f hf).i a = f a := by rfl
@[simp] theorem completeLatticeRightAdjointSLata_d (f : L → L)
    (hf : ∀ s : Set L, f (sSup s) = ⨆ x ∈ s, f x) (a : L) :
    (completeLatticeRightAdjointSLata f hf).d a = sSup {x : L | f x ≤ a} := by rfl
end CompleteLatticeExamples

/-- Counterexample showing literal formulas with reversed inequalities degenerate on `Bool`
with monotone `f = id` to constant `false`/`true` and fail to form Galois connections. -/
theorem example_3_3_literal_counterexample :
    Monotone (id : Bool → Bool) ∧ (∀ a : Bool, sInf {x : Bool | x ≤ id a} = false) ∧
      ¬ GaloisConnection (fun a : Bool ↦ sInf {x : Bool | x ≤ id a}) id ∧
      (∀ a : Bool, sSup {x : Bool | id a ≤ x} = true) ∧
      ¬ GaloisConnection id (fun a : Bool ↦ sSup {x : Bool | id a ≤ x}) := by
  have hi (a : Bool) : sInf {x : Bool | x ≤ id a} = false :=
    le_antisymm (sInf_le (show (false : Bool) ∈ {x : Bool | x ≤ id a} from Bool.false_le _)) bot_le
  have hd (a : Bool) : sSup {x : Bool | id a ≤ x} = true :=
    le_antisymm le_top (le_sSup (show (true : Bool) ∈ {x : Bool | id a ≤ x} from Bool.le_true _))
  refine ⟨monotone_id, hi, fun hgc ↦ absurd ((hgc true false).mp (by simp)) (by decide),
    hd, fun hgc ↦ absurd ((hgc true false).mpr (by simp)) (by decide)⟩

/-- Powerset SLata induced by `f : S → S` (`i X = f '' X`, `d Y = f ⁻¹' Y`). -/
def powersetImageSLata {S : Type u} (f : S → S) : SLata (Set S) :=
  ⟨fun X ↦ f '' X, fun Y ↦ f ⁻¹' Y, fun _ _ ↦ Set.image_subset_iff⟩
@[simp] theorem powersetImageSLata_i {S : Type u} (f : S → S) (X : Set S) :
    (powersetImageSLata f).i X = f '' X := by rfl
@[simp] theorem powersetImageSLata_d {S : Type u} (f : S → S) (Y : Set S) :
    (powersetImageSLata f).d Y = f ⁻¹' Y := by rfl

/-- Powerset SLata on `Set X` associated with `b : X` (`i S = S \ {b}`, `d T = T ∪ {b}`). -/
def powersetDiffUnionSLata (X : Type u) (b : X) : SLata (Set X) where
  i := fun S ↦ S \ {b}; d := fun T ↦ T ∪ {b}
  gc S T := ⟨fun h x hx ↦ by by_cases hxb : x = b; exacts [Or.inr hxb, Or.inl (h ⟨hx, hxb⟩)],
    fun h x hx ↦ by rcases h hx.1 with hxT | hxb; exacts [hxT, absurd hxb hx.2]⟩
@[simp] theorem powersetDiffUnionSLata_i (X : Type u) (b : X) (S : Set X) :
    (powersetDiffUnionSLata X b).i S = S \ {b} := by rfl
@[simp] theorem powersetDiffUnionSLata_d (X : Type u) (b : X) (T : Set X) :
    (powersetDiffUnionSLata X b).d T = T ∪ {b} := by rfl

/-- Concrete two-element powerset SLata on `Set Bool` at `b = true`. -/
def boolPowersetDiffUnionSLata : SLata (Set Bool) := powersetDiffUnionSLata Bool true
@[simp] theorem boolPowersetDiffUnionSLata_i (S : Set Bool) :
    boolPowersetDiffUnionSLata.i S = S \ {true} := by rfl
@[simp] theorem boolPowersetDiffUnionSLata_d (T : Set Bool) :
    boolPowersetDiffUnionSLata.d T = T ∪ {true} := by rfl

/-- Counterexample showing `(· ∪ {true}) ⊣ (· \ {true})` fails on `Set Bool` at `∅, ∅`. -/
theorem example_3_5_literal_counterexample :
    ¬ GaloisConnection (fun S : Set Bool ↦ S ∪ {true}) (fun T : Set Bool ↦ T \ {true}) :=
  fun hgc ↦ ((hgc ∅ ∅).mpr (by simp)) (Or.inr rfl)

/-- Extended-natural SLata on `ℕ∞` with `i x = x - 1` and `d y = y + 1`. -/
def enatPredSuccSLata : SLata ℕ∞ := ⟨fun x ↦ x - 1, fun y ↦ y + 1, fun _ _ ↦ tsub_le_iff_right⟩
@[simp] theorem enatPredSuccSLata_i (x : ℕ∞) : enatPredSuccSLata.i x = x - 1 := by rfl
@[simp] theorem enatPredSuccSLata_d (y : ℕ∞) : enatPredSuccSLata.d y = y + 1 := by rfl

/-- Counterexample showing `(· + 1) ⊣ (· - 1)` fails on `ℕ∞` at `x = 0, y = 0`. -/
theorem example_3_6_literal_counterexample :
    ¬ GaloisConnection (fun x : ℕ∞ ↦ x + 1) (fun y : ℕ∞ ↦ y - 1) :=
  fun hgc ↦ absurd ((hgc 0 0).mpr bot_le) (by simp)

/-! ### Morphisms (`SLataHom`), isomorphisms (`SLataEquiv`), and category `SLataCat` -/

/-- A morphism of SLatas is an `InfTopHom` commuting with both `i` and `d`. -/
structure SLataHom {A₁ : Type u} {A₂ : Type v} [SemilatticeInf A₁] [OrderTop A₁]
    [SemilatticeInf A₂] [OrderTop A₂] (L₁ : SLata A₁) (L₂ : SLata A₂)
    extends InfTopHom A₁ A₂ where
  /-- Preservation of the left adjoint `i`. -/
  map_i' : ∀ a : A₁, toFun (L₁.i a) = L₂.i (toFun a)
  /-- Preservation of the right adjoint `d`. -/
  map_d' : ∀ a : A₁, toFun (L₁.d a) = L₂.d (toFun a)

namespace SLataHom
variable {A₁ : Type u} {A₂ : Type v} {A₃ : Type w}
  [SemilatticeInf A₁] [OrderTop A₁] [SemilatticeInf A₂] [OrderTop A₂]
  [SemilatticeInf A₃] [OrderTop A₃] {L₁ : SLata A₁} {L₂ : SLata A₂} {L₃ : SLata A₃}

/-- `FunLike` coercion from `SLataHom L₁ L₂` to functions `A₁ → A₂`. -/
instance instFunLike : FunLike (SLataHom L₁ L₂) A₁ A₂ where
  coe f := f.toFun
  coe_injective f g h := by
    obtain ⟨⟨⟨_, _⟩, _⟩, _, _⟩ := f; obtain ⟨⟨⟨_, _⟩, _⟩, _, _⟩ := g; congr

@[simp] theorem coe_toInfTopHom (f : SLataHom L₁ L₂) : ⇑f.toInfTopHom = f := rfl
@[simp] theorem coe_mk (f : InfTopHom A₁ A₂) (hi : ∀ a, f (L₁.i a) = L₂.i (f a))
    (hd : ∀ a, f (L₁.d a) = L₂.d (f a)) : ⇑(mk f hi hd) = f := rfl
/-- Pointwise extensionality for `SLataHom`. -/
@[ext] theorem ext {f g : SLataHom L₁ L₂} (h : ∀ a : A₁, f a = g a) : f = g := DFunLike.ext f g h
@[simp] theorem map_top (f : SLataHom L₁ L₂) : f ⊤ = ⊤ := f.map_top'
@[simp] theorem map_inf (f : SLataHom L₁ L₂) (a b : A₁) : f (a ⊓ b) = f a ⊓ f b := f.map_inf' a b
@[simp] theorem map_i (f : SLataHom L₁ L₂) (a : A₁) : f (L₁.i a) = L₂.i (f a) := f.map_i' a
@[simp] theorem map_d (f : SLataHom L₁ L₂) (a : A₁) : f (L₁.d a) = L₂.d (f a) := f.map_d' a

/-- Every SLata morphism is monotone. -/
theorem mono (f : SLataHom L₁ L₂) : Monotone f := fun _ _ hab ↦ by
  rw [← inf_eq_left, ← f.map_inf, inf_eq_left.mpr hab]

/-- Identity SLata morphism on `L₁`. -/
protected def id (L₁ : SLata A₁) : SLataHom L₁ L₁ := ⟨InfTopHom.id A₁, fun _ ↦ rfl, fun _ ↦ rfl⟩
/-- Default inhabitant of `SLataHom L₁ L₁` given by `SLataHom.id L₁`. -/
instance : Inhabited (SLataHom L₁ L₁) := ⟨SLataHom.id L₁⟩
@[simp] theorem id_apply (a : A₁) : SLataHom.id L₁ a = a := by rfl

/-- Composition of SLata morphisms. -/
def comp (g : SLataHom L₂ L₃) (f : SLataHom L₁ L₂) : SLataHom L₁ L₃ where
  toInfTopHom := g.toInfTopHom.comp f.toInfTopHom
  map_i' a := by change g (f (L₁.i a)) = L₃.i (g (f a)); rw [f.map_i, g.map_i]
  map_d' a := by change g (f (L₁.d a)) = L₃.d (g (f a)); rw [f.map_d, g.map_d]

@[simp] theorem comp_apply (g : SLataHom L₂ L₃) (f : SLataHom L₁ L₂) (a : A₁) :
    (g.comp f) a = g (f a) := by rfl
@[simp] theorem comp_id (f : SLataHom L₁ L₂) : f.comp (SLataHom.id L₁) = f := by ext a; simp
@[simp] theorem id_comp (f : SLataHom L₁ L₂) : (SLataHom.id L₂).comp f = f := by ext a; simp
@[simp] theorem comp_assoc {A₄ : Type*} [SemilatticeInf A₄] [OrderTop A₄] {L₄ : SLata A₄}
    (h : SLataHom L₃ L₄) (g : SLataHom L₂ L₃) (f : SLataHom L₁ L₂) :
    (h.comp g).comp f = h.comp (g.comp f) := by ext a; simp
@[simp] theorem cancel_right {g₁ g₂ : SLataHom L₂ L₃} {f : SLataHom L₁ L₂}
    (hf : Function.Surjective f) : g₁.comp f = g₂.comp f ↔ g₁ = g₂ :=
  ⟨fun h ↦ ext <| hf.forall.2 <| DFunLike.ext_iff.1 h, fun h ↦ congrArg (·.comp f) h⟩
@[simp] theorem cancel_left {g : SLataHom L₂ L₃} {f₁ f₂ : SLataHom L₁ L₂}
    (hg : Function.Injective g) : g.comp f₁ = g.comp f₂ ↔ f₁ = f₂ :=
  ⟨fun h ↦ ext fun a ↦ hg <| by rw [← comp_apply, h, comp_apply], congrArg (g.comp ·)⟩
end SLataHom

/-- An isomorphism of SLatas is an order isomorphism commuting with both `i` and `d`. -/
structure SLataEquiv {A₁ : Type u} {A₂ : Type v} [SemilatticeInf A₁] [OrderTop A₁]
    [SemilatticeInf A₂] [OrderTop A₂] (L₁ : SLata A₁) (L₂ : SLata A₂)
    extends A₁ ≃o A₂ where
  /-- Preservation of the left adjoint `i`. -/
  map_i' : ∀ a : A₁, toFun (L₁.i a) = L₂.i (toFun a)
  /-- Preservation of the right adjoint `d`. -/
  map_d' : ∀ a : A₁, toFun (L₁.d a) = L₂.d (toFun a)

namespace SLataEquiv
variable {A₁ : Type u} {A₂ : Type v} {A₃ : Type w}
  [SemilatticeInf A₁] [OrderTop A₁] [SemilatticeInf A₂] [OrderTop A₂]
  [SemilatticeInf A₃] [OrderTop A₃] {L₁ : SLata A₁} {L₂ : SLata A₂} {L₃ : SLata A₃}

/-- `EquivLike` coercion from `SLataEquiv L₁ L₂` to equivalences between `A₁` and `A₂`. -/
instance instEquivLike : EquivLike (SLataEquiv L₁ L₂) A₁ A₂ where
  coe e := e.toFun; inv e := e.invFun; left_inv e := e.left_inv; right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ h₂ := by
    obtain ⟨⟨⟨_, _, _, _⟩, _⟩, _, _⟩ := e₁; obtain ⟨⟨⟨_, _, _, _⟩, _⟩, _, _⟩ := e₂; congr

/-- Underlying order isomorphism of an `SLataEquiv`. -/
def toOrderIso (e : SLataEquiv L₁ L₂) : A₁ ≃o A₂ := e.toRelIso
@[simp] theorem coe_toOrderIso (e : SLataEquiv L₁ L₂) : ⇑e.toOrderIso = e := by rfl
/-- Pointwise extensionality for `SLataEquiv`. -/
@[ext] theorem ext {e₁ e₂ : SLataEquiv L₁ L₂} (h : ∀ a : A₁, e₁ a = e₂ a) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h
@[simp] theorem map_le_map_iff (e : SLataEquiv L₁ L₂) {a b : A₁} : e a ≤ e b ↔ a ≤ b :=
  e.map_rel_iff'
@[simp] theorem map_top (e : SLataEquiv L₁ L₂) : e ⊤ = ⊤ := TopHomClass.map_top e.toRelIso
@[simp] theorem map_inf (e : SLataEquiv L₁ L₂) (a b : A₁) : e (a ⊓ b) = e a ⊓ e b :=
  InfHomClass.map_inf e.toRelIso a b
@[simp] theorem map_i (e : SLataEquiv L₁ L₂) (a : A₁) : e (L₁.i a) = L₂.i (e a) := e.map_i' a
@[simp] theorem map_d (e : SLataEquiv L₁ L₂) (a : A₁) : e (L₁.d a) = L₂.d (e a) := e.map_d' a

/-- Identity SLata isomorphism on `L₁`. -/
@[refl] def refl (L₁ : SLata A₁) : SLataEquiv L₁ L₁ :=
  ⟨OrderIso.refl A₁, fun _ ↦ rfl, fun _ ↦ rfl⟩
@[simp] theorem refl_apply (a : A₁) : refl L₁ a = a := by rfl

/-- Inverse of an SLata isomorphism. -/
@[symm] def symm (e : SLataEquiv L₁ L₂) : SLataEquiv L₂ L₁ where
  toRelIso := e.toRelIso.symm
  map_i' b := e.toRelIso.injective <| (e.toRelIso.apply_symm_apply _).trans <|
    (congrArg L₂.i (e.toRelIso.apply_symm_apply b).symm).trans (e.map_i _).symm
  map_d' b := e.toRelIso.injective <| (e.toRelIso.apply_symm_apply _).trans <|
    (congrArg L₂.d (e.toRelIso.apply_symm_apply b).symm).trans (e.map_d _).symm
@[simp] theorem symm_apply_apply (e : SLataEquiv L₁ L₂) (a : A₁) : e.symm (e a) = a := e.left_inv a
@[simp] theorem apply_symm_apply (e : SLataEquiv L₁ L₂) (b : A₂) : e (e.symm b) = b := e.right_inv b

/-- Composition of two SLata isomorphisms. -/
def trans (e₁ : SLataEquiv L₁ L₂) (e₂ : SLataEquiv L₂ L₃) : SLataEquiv L₁ L₃ where
  toRelIso := e₁.toRelIso.trans e₂.toRelIso
  map_i' a := by change e₂ (e₁ (L₁.i a)) = L₃.i (e₂ (e₁ a)); rw [e₁.map_i, e₂.map_i]
  map_d' a := by change e₂ (e₁ (L₁.d a)) = L₃.d (e₂ (e₁ a)); rw [e₁.map_d, e₂.map_d]
@[simp] theorem trans_apply (e₁ : SLataEquiv L₁ L₂) (e₂ : SLataEquiv L₂ L₃) (a : A₁) :
    (e₁.trans e₂) a = e₂ (e₁ a) := by rfl

/-- Underlying `SLataHom` of an `SLataEquiv`. -/
def toSLataHom (e : SLataEquiv L₁ L₂) : SLataHom L₁ L₂ :=
  ⟨⟨⟨e, e.map_inf⟩, e.map_top⟩, e.map_i, e.map_d⟩
@[simp] theorem toSLataHom_apply (e : SLataEquiv L₁ L₂) (a : A₁) : e.toSLataHom a = e a := by rfl

/-- Promote a bijective SLata morphism to an `SLataEquiv`. -/
noncomputable def ofBijective (h : SLataHom L₁ L₂) (hh : Function.Bijective h) :
    SLataEquiv L₁ L₂ where
  toEquiv := Equiv.ofBijective h hh
  map_rel_iff' {a b} := ⟨fun hab ↦ by
    change h a ≤ h b at hab; rw [← inf_eq_left]; apply hh.injective
    rw [h.map_inf, inf_eq_left.mpr hab], fun hab ↦ h.mono hab⟩
  map_i' := h.map_i; map_d' := h.map_d
@[simp] theorem ofBijective_apply (h : SLataHom L₁ L₂) (hh : Function.Bijective h) (a : A₁) :
    ofBijective h hh a = h a := by rfl
@[simp] theorem toSLataHom_ofBijective (h : SLataHom L₁ L₂) (hh : Function.Bijective h) :
    (ofBijective h hh).toSLataHom = h := SLataHom.ext fun _ ↦ by simp
end SLataEquiv

/-- The bundled category of SLatas and SLata morphisms. -/
structure SLataCat : Type (u + 1) where
  /-- Construct an object of `SLataCat` from a carrier type and its `SLata` structure. -/
  of ::
  /-- Underlying semilattice carrier type. -/
  carrier : Type u
  /-- Meet-semilattice instance on `carrier`. -/
  [semilatticeInf : SemilatticeInf carrier]
  /-- Top element instance on `carrier`. -/
  [orderTop : OrderTop carrier]
  /-- SLata adjunction structure on the carrier. -/
  str : SLata carrier

namespace SLataCat
/-- Coerce an object of `SLataCat` to its underlying carrier type. -/
instance instCoeSort : CoeSort SLataCat.{u} (Type u) := ⟨SLataCat.carrier⟩
attribute [coe] SLataCat.carrier
instance instSemilatticeInf (X : SLataCat.{u}) : SemilatticeInf X := X.semilatticeInf
instance instOrderTop (X : SLataCat.{u}) : OrderTop X := X.orderTop
@[simp] theorem coe_of (A : Type u) [SemilatticeInf A] [OrderTop A] (L : SLata A) :
    (of A L : Type u) = A := rfl
@[simp] theorem str_of (A : Type u) [SemilatticeInf A] [OrderTop A] (L : SLata A) :
    (of A L).str = L := rfl
/-- Default inhabitant of `SLataCat` given by `PUnit`. -/
instance : Inhabited SLataCat.{u} := ⟨of PUnit (idSLata PUnit)⟩

/-- Category structure on `SLataCat.{u}` with `SLataHom` as morphisms. -/
instance instCategory : Category.{u} SLataCat.{u} where
  Hom X Y := SLataHom X.str Y.str
  id X := SLataHom.id X.str; comp f g := g.comp f
  id_comp _ := SLataHom.comp_id _; comp_id _ := SLataHom.id_comp _
  assoc _ _ _ := (SLataHom.comp_assoc _ _ _).symm

/-- Interpret an `SLataHom` as a morphism in `SLataCat`. -/
def ofHom {X Y : SLataCat.{u}} (f : SLataHom X.str Y.str) : X ⟶ Y := f
/-- View a morphism in `SLataCat` as an `SLataHom`. -/
def toHom {X Y : SLataCat.{u}} (f : X ⟶ Y) : SLataHom X.str Y.str := f
@[simp] theorem toHom_ofHom {X Y : SLataCat.{u}} (f : SLataHom X.str Y.str) :
    toHom (ofHom f) = f := by rfl
@[simp] theorem ofHom_toHom {X Y : SLataCat.{u}} (f : X ⟶ Y) : ofHom (toHom f) = f := by rfl
@[simp] theorem toHom_id (X : SLataCat.{u}) : toHom (𝟙 X) = SLataHom.id X.str := by rfl
@[simp] theorem toHom_comp {X Y Z : SLataCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    toHom (f ≫ g) = (toHom g).comp (toHom f) := by rfl
@[simp] theorem ofHom_id (X : SLataCat.{u}) : ofHom (SLataHom.id X.str) = 𝟙 X := by rfl
@[simp] theorem ofHom_comp {X Y Z : SLataCat.{u}}
    (f : SLataHom X.str Y.str) (g : SLataHom Y.str Z.str) :
    ofHom (g.comp f) = ofHom f ≫ ofHom g := by rfl

/-- Construct a categorical isomorphism in `SLataCat` from an `SLataEquiv`. -/
def Iso.mk {X Y : SLataCat.{u}} (e : SLataEquiv X.str Y.str) : X ≅ Y where
  hom := ofHom e.toSLataHom; inv := ofHom e.symm.toSLataHom
  hom_inv_id := by rw [← ofHom_comp]; apply congrArg ofHom; ext x; exact e.symm_apply_apply x
  inv_hom_id := by rw [← ofHom_comp]; apply congrArg ofHom; ext y; exact e.apply_symm_apply y
@[simp] theorem Iso.mk_hom {X Y : SLataCat.{u}} (e : SLataEquiv X.str Y.str) :
    (Iso.mk e).hom = ofHom e.toSLataHom := by rfl
@[simp] theorem Iso.mk_inv {X Y : SLataCat.{u}} (e : SLataEquiv X.str Y.str) :
    (Iso.mk e).inv = ofHom e.symm.toSLataHom := by rfl

/-- Extract an `SLataEquiv` from a categorical isomorphism in `SLataCat`. -/
def Iso.toSLataEquiv {X Y : SLataCat.{u}} (e : X ≅ Y) : SLataEquiv X.str Y.str where
  toFun := toHom e.hom; invFun := toHom e.inv
  left_inv x := DFunLike.congr_fun (congrArg toHom e.hom_inv_id) x
  right_inv y := DFunLike.congr_fun (congrArg toHom e.inv_hom_id) y
  map_rel_iff' {a b} := ⟨fun h ↦ by
    have hinv (x) : toHom e.inv (toHom e.hom x) = x :=
      DFunLike.congr_fun (congrArg toHom e.hom_inv_id) x
    have h' : toHom e.inv (toHom e.hom a) ≤ toHom e.inv (toHom e.hom b) := (toHom e.inv).mono h
    rwa [hinv a, hinv b] at h', fun h ↦ (toHom e.hom).mono h⟩
  map_i' := (toHom e.hom).map_i; map_d' := (toHom e.hom).map_d
@[simp] theorem Iso.toSLataEquiv_apply {X Y : SLataCat.{u}} (e : X ≅ Y) (x : X) :
    Iso.toSLataEquiv e x = (toHom e.hom) x := by rfl
@[simp] theorem Iso.toSLataEquiv_symm_apply {X Y : SLataCat.{u}} (e : X ≅ Y) (y : Y) :
    (Iso.toSLataEquiv e).symm y = (toHom e.inv) y := by rfl
end SLataCat

/-! ### SLata congruences, quotients, and First Isomorphism Theorem -/

/-- A congruence on an SLata `L` is an equivalence relation compatible with `⊓`, `i`, and `d`. -/
structure SLataCon {A : Type u} [SemilatticeInf A] [OrderTop A] (L : SLata A)
    extends Setoid A where
  /-- Compatibility with binary meets. -/
  inf' : ∀ {a₁ b₁ a₂ b₂ : A}, r a₁ b₁ → r a₂ b₂ → r (a₁ ⊓ a₂) (b₁ ⊓ b₂)
  /-- Compatibility with the left adjoint `i`. -/
  i' : ∀ {a b : A}, r a b → r (L.i a) (L.i b)
  /-- Compatibility with the right adjoint `d`. -/
  d' : ∀ {a b : A}, r a b → r (L.d a) (L.d b)

namespace SLataCon
variable {A : Type u} [SemilatticeInf A] [OrderTop A] {L : SLata A}

/-- Coercion from `SLataCon L` to its underlying binary relation. -/
instance instFunLike : FunLike (SLataCon L) A (A → Prop) where
  coe θ := θ.r
  coe_injective θ₁ θ₂ h := by
    obtain ⟨⟨_, _⟩, _, _, _⟩ := θ₁; obtain ⟨⟨_, _⟩, _, _, _⟩ := θ₂
    have : _ = _ := h; congr

@[simp] theorem rel_eq_coe (θ : SLataCon L) : θ.r = θ := rfl
/-- Extensionality for SLata congruences. -/
@[ext] theorem ext {θ₁ θ₂ : SLataCon L} (h : ∀ a b : A, θ₁ a b ↔ θ₂ a b) : θ₁ = θ₂ :=
  DFunLike.coe_injective <| by ext a b; exact h a b
protected theorem refl (θ : SLataCon L) (a : A) : θ a a := θ.toSetoid.iseqv.refl a
protected theorem symm (θ : SLataCon L) {a b : A} : θ a b → θ b a := θ.toSetoid.iseqv.symm
protected theorem trans (θ : SLataCon L) {a b c : A} : θ a b → θ b c → θ a c :=
  θ.toSetoid.iseqv.trans
protected theorem inf (θ : SLataCon L) {a₁ b₁ a₂ b₂ : A} :
    θ a₁ b₁ → θ a₂ b₂ → θ (a₁ ⊓ a₂) (b₁ ⊓ b₂) := θ.inf'
protected theorem map_i (θ : SLataCon L) {a b : A} : θ a b → θ (L.i a) (L.i b) := θ.i'
protected theorem map_d (θ : SLataCon L) {a b : A} : θ a b → θ (L.d a) (L.d b) := θ.d'

/-- Inclusion ordering on `SLataCon L`. -/
instance : PartialOrder (SLataCon L) where
  le θ₁ θ₂ := ∀ ⦃a b : A⦄, θ₁ a b → θ₂ a b
  le_refl _ _ _ h := h; le_trans _ _ _ h₁₂ h₂₃ _ _ h := h₂₃ (h₁₂ h)
  le_antisymm _ _ h₁₂ h₂₁ := ext fun _ _ ↦ ⟨fun h ↦ h₁₂ h, fun h ↦ h₂₁ h⟩
theorem le_def {θ₁ θ₂ : SLataCon L} : θ₁ ≤ θ₂ ↔ ∀ ⦃a b : A⦄, θ₁ a b → θ₂ a b := Iff.rfl

/-- Bounded order structure on `SLataCon L` with discrete `⊥` and universal `⊤`. -/
instance : BoundedOrder (SLataCon L) where
  bot := ⟨⟨(· = ·), fun _ ↦ rfl, Eq.symm, Eq.trans⟩,
    fun h₁ h₂ ↦ h₁ ▸ h₂ ▸ rfl, fun h ↦ h ▸ rfl, fun h ↦ h ▸ rfl⟩
  bot_le θ _ _ h := h ▸ θ.refl _
  top := ⟨⟨fun _ _ ↦ True, fun _ ↦ trivial, fun _ ↦ trivial, fun _ _ ↦ trivial⟩,
    fun _ _ ↦ trivial, fun _ ↦ trivial, fun _ ↦ trivial⟩
  le_top _ _ _ _ := trivial
/-- Default inhabitant of `SLataCon L` given by `⊥`. -/
instance : Inhabited (SLataCon L) := ⟨⊥⟩
@[simp] theorem bot_apply (a b : A) : (⊥ : SLataCon L) a b ↔ a = b := Iff.rfl
@[simp] theorem top_apply (a b : A) : (⊤ : SLataCon L) a b ↔ True := Iff.rfl

/-- The quotient carrier of an SLata by a congruence `θ`. -/
@[expose] def Quotient (θ : SLataCon L) : Type u := _root_.Quotient θ.toSetoid

/-- Meet-semilattice structure on `θ.Quotient`. -/
instance instSemilatticeInfQuotient (θ : SLataCon L) : SemilatticeInf θ.Quotient where
  le := _root_.Quotient.lift₂ (s₁ := θ.toSetoid) (s₂ := θ.toSetoid)
    (fun a b ↦ θ (a ⊓ b) a) fun _ _ _ _ ha hb ↦ propext
      ⟨fun h ↦ θ.trans (θ.symm (θ.inf ha hb)) (θ.trans h ha),
       fun h ↦ θ.trans (θ.inf ha hb) (θ.trans h (θ.symm ha))⟩
  le_refl q := _root_.Quotient.inductionOn q fun a ↦ by
    change θ (a ⊓ a) a; rw [inf_idem]; exact θ.refl a
  le_trans q₁ q₂ q₃ := _root_.Quotient.inductionOn₃ q₁ q₂ q₃ fun a b c hab hbc ↦ by
    change θ (a ⊓ b) a at hab; change θ (b ⊓ c) b at hbc; change θ (a ⊓ c) a
    have h₁ : θ (a ⊓ c) ((a ⊓ b) ⊓ c) := θ.symm (θ.inf hab (θ.refl c))
    rw [inf_assoc] at h₁; exact θ.trans h₁ (θ.trans (θ.inf (θ.refl a) hbc) hab)
  le_antisymm q₁ q₂ := _root_.Quotient.inductionOn₂ q₁ q₂ fun a b hab hba ↦ by
    change θ (a ⊓ b) a at hab; change θ (b ⊓ a) b at hba
    apply _root_.Quotient.sound; rw [inf_comm] at hba; exact θ.trans (θ.symm hab) hba
  inf := _root_.Quotient.map₂ (sa := θ.toSetoid) (sb := θ.toSetoid) (sc := θ.toSetoid)
    (· ⊓ ·) fun _ _ ha _ _ hb ↦ θ.inf ha hb
  inf_le_left q₁ q₂ := _root_.Quotient.inductionOn₂ q₁ q₂ fun a b ↦ by
    change θ ((a ⊓ b) ⊓ a) (a ⊓ b); rw [inf_right_comm, inf_idem]; exact θ.refl _
  inf_le_right q₁ q₂ := _root_.Quotient.inductionOn₂ q₁ q₂ fun a b ↦ by
    change θ ((a ⊓ b) ⊓ b) (a ⊓ b); rw [inf_assoc, inf_idem]; exact θ.refl _
  le_inf q₁ q₂ q₃ := _root_.Quotient.inductionOn₃ q₁ q₂ q₃ fun c a b hca hcb ↦ by
    change θ (c ⊓ a) c at hca; change θ (c ⊓ b) c at hcb
    change θ (c ⊓ (a ⊓ b)) c; rw [← inf_assoc]; exact θ.trans (θ.inf hca (θ.refl b)) hcb

/-- Top element of `θ.Quotient`. -/
instance instOrderTopQuotient (θ : SLataCon L) : OrderTop θ.Quotient where
  top := _root_.Quotient.mk θ.toSetoid ⊤
  le_top q := _root_.Quotient.inductionOn q fun a ↦ by
    change θ (a ⊓ ⊤) a; rw [inf_top_eq]; exact θ.refl a

/-- Default inhabitant of `θ.Quotient` given by `⊤`. -/
instance instInhabitedQuotient (θ : SLataCon L) : Inhabited θ.Quotient := ⟨⊤⟩

private lemma quotient_map_monotone (θ : SLataCon L) {f : A → A} (hf : Monotone f)
    (hθ : ∀ ⦃a b⦄, θ a b → θ (f a) (f b)) :
    Monotone (α := θ.Quotient) (β := θ.Quotient)
      (_root_.Quotient.map (sa := θ.toSetoid) (sb := θ.toSetoid) f hθ) :=
  fun q₁ q₂ ↦ _root_.Quotient.inductionOn₂ q₁ q₂ fun a b hab ↦ by
    change θ (a ⊓ b) a at hab; change θ (f a ⊓ f b) (f a)
    have h1 : θ (f a ⊓ f b) (f (a ⊓ b) ⊓ f b) := θ.inf (θ.symm (hθ hab)) (θ.refl _)
    rw [inf_eq_left.mpr (hf inf_le_right)] at h1; exact θ.trans h1 (hθ hab)

/-- The quotient `SLata` structure on `θ.Quotient`. -/
def quotientSLata (θ : SLataCon L) : SLata θ.Quotient where
  i := _root_.Quotient.map (sa := θ.toSetoid) (sb := θ.toSetoid) L.i fun _ _ h ↦ θ.map_i h
  d := _root_.Quotient.map (sa := θ.toSetoid) (sb := θ.toSetoid) L.d fun _ _ h ↦ θ.map_d h
  gc := GaloisConnection.monotone_intro
    (quotient_map_monotone θ L.monotone_d fun _ _ h ↦ θ.map_d h)
    (quotient_map_monotone θ L.monotone_i fun _ _ h ↦ θ.map_i h)
    (fun q ↦ _root_.Quotient.inductionOn q fun a ↦ by
      change θ (a ⊓ L.d (L.i a)) a; rw [inf_eq_left.mpr (L.le_d_i a)]; exact θ.refl a)
    (fun q ↦ _root_.Quotient.inductionOn q fun a ↦ by
      change θ (L.i (L.d a) ⊓ a) (L.i (L.d a)); rw [inf_eq_left.mpr (L.i_d_le a)]; exact θ.refl _)

/-- Canonical surjective SLata morphism onto the quotient `θ.Quotient`. -/
def mkHom (θ : SLataCon L) : SLataHom L θ.quotientSLata where
  toFun := _root_.Quotient.mk θ.toSetoid
  map_inf' _ _ := rfl; map_top' := rfl; map_i' _ := by rfl
  map_d' _ := by rfl

/-- Induction principle for `θ.Quotient` along `θ.mkHom`. -/
theorem quotient_ind (θ : SLataCon L) {p : θ.Quotient → Prop}
    (h : ∀ a : A, p (θ.mkHom a)) (q : θ.Quotient) : p q := _root_.Quotient.ind h q
theorem mkHom_surjective (θ : SLataCon L) : Function.Surjective θ.mkHom :=
  fun q ↦ _root_.Quotient.inductionOn q fun a ↦ ⟨a, rfl⟩
@[simp] theorem mkHom_eq_iff (θ : SLataCon L) {a b : A} : θ.mkHom a = θ.mkHom b ↔ θ a b := by
  change _root_.Quotient.mk θ.toSetoid a = _root_.Quotient.mk θ.toSetoid b ↔ θ a b
  exact _root_.Quotient.eq
@[simp] theorem mkHom_le_iff (θ : SLataCon L) {a b : A} :
    θ.mkHom a ≤ θ.mkHom b ↔ θ (a ⊓ b) a := by rfl
theorem quotientSLata_i_mkHom (θ : SLataCon L) (a : A) :
    θ.quotientSLata.i (θ.mkHom a) = θ.mkHom (L.i a) := by rfl
theorem quotientSLata_d_mkHom (θ : SLataCon L) (a : A) :
    θ.quotientSLata.d (θ.mkHom a) = θ.mkHom (L.d a) := by rfl
end SLataCon

namespace SLataHom
variable {A₁ : Type u} {A₂ : Type v} [SemilatticeInf A₁] [OrderTop A₁]
  [SemilatticeInf A₂] [OrderTop A₂] {L₁ : SLata A₁} {L₂ : SLata A₂}

/-- Kernel congruence of an SLata morphism `h : SLataHom L₁ L₂`. -/
def ker (h : SLataHom L₁ L₂) : SLataCon L₁ where
  r a b := h a = h b; iseqv := ⟨fun _ ↦ rfl, Eq.symm, Eq.trans⟩
  inf' h₁ h₂ := by rw [h.map_inf, h.map_inf, h₁, h₂]
  i' h₁ := by rw [h.map_i, h.map_i, h₁]
  d' h₁ := by rw [h.map_d, h.map_d, h₁]
@[simp] theorem ker_apply (h : SLataHom L₁ L₂) (a b : A₁) : h.ker a b ↔ h a = h b := Iff.rfl
/-- An SLata morphism is injective iff its kernel congruence is `⊥`. -/
theorem injective_iff_ker_eq_bot (h : SLataHom L₁ L₂) : Function.Injective h ↔ h.ker = ⊥ :=
  ⟨fun hinj ↦ SLataCon.ext fun _ _ ↦ hinj.eq_iff,
    fun hbot _ _ hab ↦ by have : h.ker _ _ := hab; rwa [hbot, SLataCon.bot_apply] at this⟩
end SLataHom

namespace SLataCon
variable {A₁ : Type u} {A₂ : Type v} [SemilatticeInf A₁] [OrderTop A₁]
  [SemilatticeInf A₂] [OrderTop A₂] {L₁ : SLata A₁} {L₂ : SLata A₂}

@[simp] theorem ker_mkHom (θ : SLataCon L₁) : θ.mkHom.ker = θ :=
  SLataCon.ext fun _ _ ↦ θ.mkHom_eq_iff

/-- Universal property of `θ.Quotient`: any morphism `h` with `θ ≤ h.ker` factors uniquely
through `θ.mkHom`. -/
def lift (θ : SLataCon L₁) (h : SLataHom L₁ L₂) (hle : θ ≤ h.ker) :
    SLataHom θ.quotientSLata L₂ where
  toFun := _root_.Quotient.lift h fun _ _ hab ↦ hle hab
  map_inf' q₁ q₂ := _root_.Quotient.inductionOn₂ q₁ q₂ fun a b ↦ h.map_inf a b
  map_top' := h.map_top
  map_i' q := _root_.Quotient.inductionOn q fun a ↦ h.map_i a
  map_d' q := _root_.Quotient.inductionOn q fun a ↦ h.map_d a

@[simp] theorem lift_mkHom (θ : SLataCon L₁) (h : SLataHom L₁ L₂) (hle : θ ≤ h.ker) (a : A₁) :
    θ.lift h hle (θ.mkHom a) = h a := by rfl
@[simp] theorem lift_comp_mkHom (θ : SLataCon L₁) (h : SLataHom L₁ L₂) (hle : θ ≤ h.ker) :
    (θ.lift h hle).comp θ.mkHom = h := SLataHom.ext fun _ ↦ by simp

/-- Uniqueness of the descended SLata morphism from `θ.Quotient`. -/
theorem lift_unique {θ : SLataCon L₁} {h : SLataHom L₁ L₂} {hle : θ ≤ h.ker}
    {g : SLataHom θ.quotientSLata L₂} (hg : g.comp θ.mkHom = h) : g = θ.lift h hle :=
  SLataHom.ext <| θ.quotient_ind fun a ↦ by rw [lift_mkHom, ← hg]; rfl

/-- The descended morphism `θ.lift h hle` is injective iff `h.ker = θ`. -/
theorem injective_lift_iff (θ : SLataCon L₁) (h : SLataHom L₁ L₂) (hle : θ ≤ h.ker) :
    Function.Injective (θ.lift h hle) ↔ h.ker = θ := by
  refine ⟨fun hinj ↦ le_antisymm (fun a b (hab : h a = h b) ↦ θ.mkHom_eq_iff.mp (hinj (by
    simpa [lift_mkHom] using hab))) hle, fun hker q₁ q₂ hq ↦ ?_⟩
  exact _root_.Quotient.inductionOn₂ q₁ q₂ (fun a b hq ↦ θ.mkHom_eq_iff.mpr (hker ▸ hq)) hq

/-- The quotient `θ.Quotient` is a subsingleton iff `θ = ⊤`. -/
theorem subsingleton_quotient_iff_eq_top {θ : SLataCon L₁} : Subsingleton θ.Quotient ↔ θ = ⊤ := by
  refine ⟨fun _ ↦ SLataCon.ext fun a b ↦ ?_, fun htop ↦ ⟨fun q₁ q₂ ↦ ?_⟩⟩
  · simp [θ.mkHom_eq_iff.mp (Subsingleton.elim (θ.mkHom a) (θ.mkHom b))]
  · subst htop
    exact _root_.Quotient.inductionOn₂ q₁ q₂ fun a b ↦ (⊤ : SLataCon L₁).mkHom_eq_iff.mpr trivial

/-- When `A₁` is nontrivial, the quotient modulo `⊥` is nontrivial. -/
theorem nontrivial_quotient_bot [Nontrivial A₁] : Nontrivial (⊥ : SLataCon L₁).Quotient := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne A₁
  exact ⟨⟨(⊥ : SLataCon L₁).mkHom a, (⊥ : SLataCon L₁).mkHom b,
    fun h ↦ hab ((⊥ : SLataCon L₁).mkHom_eq_iff.mp h)⟩⟩
end SLataCon

/-- First Isomorphism Theorem for surjective SLata morphisms. -/
noncomputable def SLataHom.quotientKerEquivOfSurjective {A₁ : Type u} {A₂ : Type v}
    [SemilatticeInf A₁] [OrderTop A₁] [SemilatticeInf A₂] [OrderTop A₂]
    {L₁ : SLata A₁} {L₂ : SLata A₂} (h : SLataHom L₁ L₂) (hh : Function.Surjective h) :
    SLataEquiv h.ker.quotientSLata L₂ :=
  SLataEquiv.ofBijective (h.ker.lift h le_rfl)
    ⟨(h.ker.injective_lift_iff h le_rfl).mpr rfl,
      fun b ↦ let ⟨a, ha⟩ := hh b; ⟨h.ker.mkHom a, by rw [SLataCon.lift_mkHom]; exact ha⟩⟩

@[simp] theorem SLataHom.quotientKerEquivOfSurjective_mkHom {A₁ : Type u} {A₂ : Type v}
    [SemilatticeInf A₁] [OrderTop A₁] [SemilatticeInf A₂] [OrderTop A₂]
    {L₁ : SLata A₁} {L₂ : SLata A₂} (h : SLataHom L₁ L₂) (hh : Function.Surjective h) (a : A₁) :
    h.quotientKerEquivOfSurjective hh (h.ker.mkHom a) = h a :=
  SLataCon.lift_mkHom h.ker h le_rfl a

end Papers.arxiv_2412_02063
