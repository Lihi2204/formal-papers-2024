module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergio Celani, Rafał Gruszczyński, Paula
   Menchón, "Conditional algebras", arXiv:2404.13480, https://arxiv.org/abs/2404.13480.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Minimal
public import Papers.arxiv_2404_13480.BooleanCongruences
public import Papers.arxiv_2404_13480.TopologicalDuality

import Mathlib.Order.Zorn

/-!
# Congruences of Conditional Algebras and Relationally Closed Sets

This module formalizes conditional congruences, quotient conditional algebras, minimal
closed-middle sets, and relationally closed ($T$-closed) subsets of conditional spaces from
*Conditional algebras* (Sergio Celani, Rafał Gruszczyński, and Paula Menchón, `arXiv:2404.13480`,
2025-02-27):

1. **Conditional congruences and quotient conditional algebras**: defines compatibility of a
   Boolean congruence with `▷` (`BooleanCon.IsConditionalCon`), the bundled complete lattice
   `ConditionalCon A`, the quotient conditional algebra `ConditionalCon.Quotient`, and the
   surjective quotient homomorphism `ConditionalCon.mk`.
2. **Closed-middle families and minimal elements**: defines `ConditionalSpace.closedMidSet`
   ($\mathbf{C}(x, y)$), proves closure under intersections of nonempty inclusion chains via
   compactness and clopen approximation (`ConditionalSpace.sInter_mem_closedMidSet_of_isChain`),
   and establishes existence of minimal elements via the Kuratowski–Zorn lemma
   (`ConditionalSpace.exists_minimal_closedMidSet_subset`,
   `ConditionalSpace.exists_minimal_closedMidSet_of_nonempty`).
3. **Relationally closed sets and isomorphisms**: defines `ConditionalSpace.IsTClosed`, the
   complete lattice `ConditionalSpace.TClosed X`, and transport along conditional space
   isomorphisms (`ConditionalSpaceEquiv.tClosedOrderIso`).

The two-way Stone characterization of conditional congruences and the dual lattice isomorphisms
appear in `Papers.arxiv_2404_13480.CongruenceDuality`.

## Main declarations

- `Papers.arxiv_2404_13480.BooleanCon.IsConditionalCon`, `ConditionalCon`,
  `ConditionalCon.instCompleteLattice`, `ConditionalCon.Quotient`,
  `ConditionalCon.instBooleanAlgebraQuotient`, `ConditionalCon.instConditionalAlgebraQuotient`,
  `ConditionalCon.mk`, `ConditionalCon.mk_surjective`
- `ConditionalSpace.closedMidSet`, `ConditionalSpace.sInter_mem_closedMidSet_of_isChain`,
  `ConditionalSpace.exists_minimal_closedMidSet_subset`,
  `ConditionalSpace.exists_minimal_closedMidSet_of_nonempty`
- `ConditionalSpace.IsTClosed`, `ConditionalSpace.TClosed`,
  `ConditionalSpace.TClosed.instCompleteLattice`, `ConditionalSpaceEquiv.tClosedOrderIso`

## Source correspondence

From `main.tex` (`arXiv:2404.13480`, 2025-02-27), Section 8
(lines 1306–1336):

- Conditional congruences and quotient conditional algebras (lines 1314–1319):
  `BooleanCon.IsConditionalCon`, `ConditionalCon`, `ConditionalCon.Quotient`,
  `ConditionalCon.mk`.
- Closed-middle family $\mathbf{C}(x, y)$, chain-intersection closure, and Kuratowski–Zorn
  minimal elements (lines 1323–1330): `ConditionalSpace.closedMidSet`,
  `ConditionalSpace.sInter_mem_closedMidSet_of_isChain`,
  `ConditionalSpace.exists_minimal_closedMidSet_subset`,
  `ConditionalSpace.exists_minimal_closedMidSet_of_nonempty`.
- Definition 8.1 (lines 1333–1336): `ConditionalSpace.IsTClosed`, `ConditionalSpace.TClosed`,
  `ConditionalSpace.TClosed.instCompleteLattice`, `ConditionalSpaceEquiv.tClosedOrderIso`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2404_13480

open scoped ConditionalAlgebra symmDiff

/-! ### Conditional congruences and quotient conditional algebras -/

namespace BooleanCon

section IsConditionalCon

variable {A : Type*} [ConditionalAlgebra A]

/-- A Boolean congruence `θ : BooleanCon A` on a conditional algebra `A` is a conditional
congruence if it is compatible with the conditional operator `▷`. -/
def IsConditionalCon (θ : BooleanCon A) : Prop :=
  ∀ ⦃a₁ a₂ b₁ b₂ : A⦄, θ a₁ a₂ → θ b₁ b₂ → θ (a₁ ▷ b₁) (a₂ ▷ b₂)

lemma isConditionalCon_def (θ : BooleanCon A) :
    θ.IsConditionalCon = ∀ ⦃a₁ a₂ b₁ b₂ : A⦄, θ a₁ a₂ → θ b₁ b₂ → θ (a₁ ▷ b₁) (a₂ ▷ b₂) := rfl

@[simp, grind =]
lemma isConditionalCon_iff {θ : BooleanCon A} :
    θ.IsConditionalCon ↔ ∀ ⦃a₁ a₂ b₁ b₂ : A⦄, θ a₁ a₂ → θ b₁ b₂ → θ (a₁ ▷ b₁) (a₂ ▷ b₂) :=
  Iff.rfl

/-- The equality Boolean congruence `⊥` is compatible with `▷`. -/
theorem isConditionalCon_bot : (⊥ : BooleanCon A).IsConditionalCon :=
  fun _ _ _ _ ha hb ↦ congrArg₂ (· ▷ ·) ha hb

/-- The universal Boolean congruence `⊤` is compatible with `▷`. -/
theorem isConditionalCon_top : (⊤ : BooleanCon A).IsConditionalCon :=
  fun _ _ _ _ _ _ ↦ trivial

/-- The intersection of two conditional congruences is a conditional congruence. -/
theorem IsConditionalCon.inf {θ₁ θ₂ : BooleanCon A}
    (h₁ : θ₁.IsConditionalCon) (h₂ : θ₂.IsConditionalCon) : (θ₁ ⊓ θ₂).IsConditionalCon :=
  fun _ _ _ _ ha hb ↦ ⟨h₁ ha.1 hb.1, h₂ ha.2 hb.2⟩

/-- Arbitrary infima of conditional congruences in `BooleanCon A` are conditional congruences. -/
theorem isConditionalCon_sInf {S : Set (BooleanCon A)}
    (hS : ∀ θ ∈ S, θ.IsConditionalCon) : (sInf S).IsConditionalCon :=
  fun _ _ _ _ ha hb θ hθ ↦ hS θ hθ (ha θ hθ) (hb θ hθ)

end IsConditionalCon

end BooleanCon

/-- A congruence on a conditional algebra `A` is a Boolean congruence `toBooleanCon` whose
underlying equivalence relation is compatible with `▷`. -/
@[ext]
structure ConditionalCon (A : Type*) [ConditionalAlgebra A] extends BooleanCon A where
  /-- Construct a conditional congruence from a Boolean congruence and `▷`-compatibility. -/
  ofBooleanCon ::
  /-- Compatibility with the binary conditional operator `▷`. -/
  condi_rel : ∀ {a₁ a₂ b₁ b₂ : A}, toSetoid a₁ a₂ → toSetoid b₁ b₂ →
    toSetoid (a₁ ▷ b₁) (a₂ ▷ b₂)

namespace ConditionalCon

section LatticeAndBasic

variable {A : Type*} [ConditionalAlgebra A]

/-- Forgetting `condi_rel` from `ConditionalCon A` to `BooleanCon A` is injective. -/
theorem toBooleanCon_injective :
    Function.Injective (toBooleanCon : ConditionalCon A → BooleanCon A)
  | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl

/-- Forgetting congruence laws from `ConditionalCon A` to `Setoid A` is injective. -/
theorem toSetoid_injective :
    Function.Injective (fun θ : ConditionalCon A ↦ θ.toSetoid) :=
  BooleanCon.toSetoid_injective.comp toBooleanCon_injective

/-- `FunLike` coercion of a `ConditionalCon A` to its binary relation on `A`. -/
instance instFunLike : FunLike (ConditionalCon A) A (A → Prop) where
  coe θ := θ.toBooleanCon
  coe_injective := DFunLike.coe_injective.comp toBooleanCon_injective

@[simp] lemma coe_toBooleanCon (θ : ConditionalCon A) :
    (θ.toBooleanCon : A → A → Prop) = θ := rfl

@[simp] lemma rel_eq_coe (θ : ConditionalCon A) : (θ.toSetoid : A → A → Prop) = θ := rfl

/-- Every `ConditionalCon A` satisfies `BooleanCon.IsConditionalCon` on `toBooleanCon`. -/
theorem isConditionalCon (θ : ConditionalCon A) : θ.toBooleanCon.IsConditionalCon :=
  fun _ _ _ _ ha hb ↦ θ.condi_rel ha hb

/-- Bundle a `BooleanCon A` satisfying `BooleanCon.IsConditionalCon` as a `ConditionalCon A`. -/
def ofIsConditionalCon (θ : BooleanCon A) (hθ : θ.IsConditionalCon) : ConditionalCon A :=
  ⟨θ, fun ha hb ↦ hθ ha hb⟩

@[simp, grind =] lemma toBooleanCon_ofIsConditionalCon (θ : BooleanCon A)
    (hθ : θ.IsConditionalCon) : (ofIsConditionalCon θ hθ).toBooleanCon = θ := rfl

@[simp, grind =] lemma coe_ofIsConditionalCon (θ : BooleanCon A) (hθ : θ.IsConditionalCon) :
    (ofIsConditionalCon θ hθ : A → A → Prop) = θ := rfl

/-- Reflexivity of `ConditionalCon`. -/
@[refl] theorem refl (θ : ConditionalCon A) (a : A) : θ a a := θ.toBooleanCon.refl a

/-- Symmetry of `ConditionalCon`. -/
@[symm] theorem symm (θ : ConditionalCon A) {a b : A} : θ a b → θ b a := θ.toBooleanCon.symm

/-- Transitivity of `ConditionalCon`. -/
@[trans] theorem trans (θ : ConditionalCon A) {a b c : A} : θ a b → θ b c → θ a c :=
  θ.toBooleanCon.trans

/-- Compatibility of `ConditionalCon` with `⊔`. -/
theorem sup (θ : ConditionalCon A) {a₁ a₂ b₁ b₂ : A} (ha : θ a₁ a₂) (hb : θ b₁ b₂) :
    θ (a₁ ⊔ b₁) (a₂ ⊔ b₂) := θ.toBooleanCon.sup ha hb

/-- Compatibility of `ConditionalCon` with `⊓`. -/
theorem inf (θ : ConditionalCon A) {a₁ a₂ b₁ b₂ : A} (ha : θ a₁ a₂) (hb : θ b₁ b₂) :
    θ (a₁ ⊓ b₁) (a₂ ⊓ b₂) := θ.toBooleanCon.inf ha hb

/-- Compatibility of `ConditionalCon` with `ᶜ`. -/
theorem compl (θ : ConditionalCon A) {a b : A} (h : θ a b) : θ aᶜ bᶜ := θ.toBooleanCon.compl h

/-- Compatibility of `ConditionalCon` with symmetric difference `∆`. -/
theorem symmDiff (θ : ConditionalCon A) {a₁ a₂ b₁ b₂ : A} (ha : θ a₁ a₂) (hb : θ b₁ b₂) :
    θ (a₁ ∆ b₁) (a₂ ∆ b₂) := θ.toBooleanCon.symmDiff ha hb

/-- Compatibility of `ConditionalCon` with `▷`. -/
theorem condi (θ : ConditionalCon A) {a₁ a₂ b₁ b₂ : A} (ha : θ a₁ a₂) (hb : θ b₁ b₂) :
    θ (a₁ ▷ b₁) (a₂ ▷ b₂) := θ.condi_rel ha hb

/-- Compatibility of `ConditionalCon` with relative difference `\`. -/
theorem sdiff (θ : ConditionalCon A) {a₁ a₂ b₁ b₂ : A} (ha : θ a₁ a₂) (hb : θ b₁ b₂) :
    θ (a₁ \ b₁) (a₂ \ b₂) := by
  rw [sdiff_eq, sdiff_eq]; exact θ.inf ha (θ.compl hb)

/-- Compatibility of `ConditionalCon` with material implication `⇨`. -/
theorem himp (θ : ConditionalCon A) {a₁ a₂ b₁ b₂ : A} (ha : θ a₁ a₂) (hb : θ b₁ b₂) :
    θ (a₁ ⇨ b₁) (a₂ ⇨ b₂) := by
  rw [himp_eq, himp_eq]; exact θ.sup hb (θ.compl ha)

/-- Partial order on `ConditionalCon A` by relational inclusion. -/
instance instPartialOrder : PartialOrder (ConditionalCon A) :=
  PartialOrder.lift toBooleanCon toBooleanCon_injective

@[simp, grind =] lemma le_def {θ₁ θ₂ : ConditionalCon A} :
    θ₁ ≤ θ₂ ↔ ∀ ⦃a b : A⦄, θ₁ a b → θ₂ a b := Iff.rfl

/-- Inclusion of `ConditionalCon A` agrees with inclusion in `BooleanCon A`. -/
theorem toBooleanCon_le_iff {θ₁ θ₂ : ConditionalCon A} :
    θ₁.toBooleanCon ≤ θ₂.toBooleanCon ↔ θ₁ ≤ θ₂ := Iff.rfl

/-- Equality congruence `⊥ : ConditionalCon A`. -/
instance instBot : Bot (ConditionalCon A) where
  bot := ofIsConditionalCon ⊥ BooleanCon.isConditionalCon_bot

/-- Universal congruence `⊤ : ConditionalCon A`. -/
instance instTop : Top (ConditionalCon A) where
  top := ofIsConditionalCon ⊤ BooleanCon.isConditionalCon_top

/-- Default `Inhabited` instance on `ConditionalCon A` via `⊥`. -/
instance instInhabited : Inhabited (ConditionalCon A) := ⟨⊥⟩

/-- Binary meet (intersection) of conditional congruences. -/
instance instMin : Min (ConditionalCon A) where
  min θ₁ θ₂ := ofIsConditionalCon (θ₁.toBooleanCon ⊓ θ₂.toBooleanCon)
    (θ₁.isConditionalCon.inf θ₂.isConditionalCon)

/-- Arbitrary infimum (intersection) of conditional congruences. -/
instance instInfSet : InfSet (ConditionalCon A) where
  sInf S := ofIsConditionalCon (sInf (toBooleanCon '' S))
    (BooleanCon.isConditionalCon_sInf (by rintro _ ⟨θ, _, rfl⟩; exact θ.isConditionalCon))

/-- Complete lattice structure on `ConditionalCon A`, with `⊥`, `⊤`, `⊓`, and `sInf` agreeing
with `BooleanCon A`. -/
instance instCompleteLattice : CompleteLattice (ConditionalCon A) where
  top := ⊤
  le_top _ _ _ _ := trivial
  bot := ⊥
  bot_le θ a _ (hab : a = _) := hab ▸ θ.refl a
  inf := (· ⊓ ·)
  inf_le_left _ _ _ _ h := h.1
  inf_le_right _ _ _ _ h := h.2
  le_inf _ _ _ h₁ h₂ _ _ h := ⟨h₁ h, h₂ h⟩
  __ := completeLatticeOfInf (ConditionalCon A) fun _ ↦
    ⟨fun θ hθ _ _ h ↦ h θ.toBooleanCon (Set.mem_image_of_mem _ hθ),
      fun _ hφ _ _ h _ ⟨_, hθ, heq⟩ ↦ heq ▸ hφ hθ h⟩

@[simp, grind =] lemma toBooleanCon_bot : (⊥ : ConditionalCon A).toBooleanCon = ⊥ := rfl
@[simp, grind =] lemma toBooleanCon_top : (⊤ : ConditionalCon A).toBooleanCon = ⊤ := rfl
@[simp, grind =] lemma toBooleanCon_inf (θ₁ θ₂ : ConditionalCon A) :
    (θ₁ ⊓ θ₂).toBooleanCon = θ₁.toBooleanCon ⊓ θ₂.toBooleanCon := rfl
@[simp, grind =] lemma toBooleanCon_sInf (S : Set (ConditionalCon A)) :
    (sInf S).toBooleanCon = sInf (toBooleanCon '' S) := rfl

@[simp, grind =] theorem bot_apply (a b : A) : (⊥ : ConditionalCon A) a b ↔ a = b := Iff.rfl
@[simp, grind =] theorem top_apply (a b : A) : (⊤ : ConditionalCon A) a b ↔ True := Iff.rfl
@[simp, grind =] theorem inf_apply (θ₁ θ₂ : ConditionalCon A) (a b : A) :
    (θ₁ ⊓ θ₂) a b ↔ θ₁ a b ∧ θ₂ a b := Iff.rfl
@[simp, grind =] theorem sInf_apply (S : Set (ConditionalCon A)) (a b : A) :
    sInf S a b ↔ ∀ θ ∈ S, θ a b := by
  change (sInf (toBooleanCon '' S)) a b ↔ ∀ θ ∈ S, θ a b
  simp

end LatticeAndBasic

section QuotientAlgebra

variable {A : Type*} [ConditionalAlgebra A]

/-- The quotient carrier `A / θ` of a conditional algebra `A` by `θ : ConditionalCon A`. -/
def Quotient (θ : ConditionalCon A) : Type _ := _root_.Quotient θ.toSetoid

lemma quotient_def (θ : ConditionalCon A) : θ.Quotient = _root_.Quotient θ.toSetoid := rfl

/-- Canonical `BooleanAlgebra` structure on the quotient `θ.Quotient`. -/
instance instBooleanAlgebraQuotient (θ : ConditionalCon A) : BooleanAlgebra θ.Quotient where
  sup := _root_.Quotient.map₂ (· ⊔ ·) fun _ _ ha _ _ hb ↦ θ.sup ha hb
  inf := _root_.Quotient.map₂ (· ⊓ ·) fun _ _ ha _ _ hb ↦ θ.inf ha hb
  compl := _root_.Quotient.map (·ᶜ) fun _ _ ha ↦ θ.compl ha
  sdiff := _root_.Quotient.map₂ (· \ ·) fun _ _ ha _ _ hb ↦ θ.sdiff ha hb
  himp := _root_.Quotient.map₂ (· ⇨ ·) fun _ _ ha _ _ hb ↦ θ.himp ha hb
  top := _root_.Quotient.mk θ.toSetoid ⊤
  bot := _root_.Quotient.mk θ.toSetoid ⊥
  le := _root_.Quotient.lift₂ (fun x y ↦ θ (x \ y) ⊥) fun _ _ _ _ hx hy ↦
    propext ⟨fun h ↦ θ.trans (θ.symm (θ.sdiff hx hy)) h, fun h ↦ θ.trans (θ.sdiff hx hy) h⟩
  le_refl := _root_.Quotient.ind fun x ↦ by
    change θ (x \ x) ⊥; rw [sdiff_self]
  le_trans q₁ q₂ q₃ := by
    induction q₁ using _root_.Quotient.ind; induction q₂ using _root_.Quotient.ind
    induction q₃ using _root_.Quotient.ind
    intro hxy hyz
    exact θ.toBooleanCon.ideal.lower (sdiff_triangle _ _ _)
      (θ.toBooleanCon.ideal.sup_mem hxy hyz)
  le_antisymm q₁ q₂ := by
    induction q₁ using _root_.Quotient.ind; induction q₂ using _root_.Quotient.ind
    intro hxy hyx
    exact _root_.Quotient.sound
      ((θ.toBooleanCon.symmDiff_rel_bot_iff _ _).mp (θ.toBooleanCon.ideal.sup_mem hxy hyx))
  le_sup_left q₁ q₂ := by
    induction q₁ using _root_.Quotient.ind; induction q₂ using _root_.Quotient.ind
    change (_ \ (_ ⊔ _)) ∈ θ.toBooleanCon.ideal
    rw [sdiff_eq_bot_iff.mpr le_sup_left]; exact θ.toBooleanCon.ideal.bot_mem
  le_sup_right q₁ q₂ := by
    induction q₁ using _root_.Quotient.ind; induction q₂ using _root_.Quotient.ind
    change (_ \ (_ ⊔ _)) ∈ θ.toBooleanCon.ideal
    rw [sdiff_eq_bot_iff.mpr le_sup_right]; exact θ.toBooleanCon.ideal.bot_mem
  sup_le q₁ q₂ q₃ := by
    induction q₁ using _root_.Quotient.ind; induction q₂ using _root_.Quotient.ind
    induction q₃ using _root_.Quotient.ind
    intro hxz hyz
    change ((_ ⊔ _) \ _) ∈ θ.toBooleanCon.ideal
    rw [sup_sdiff]; exact θ.toBooleanCon.ideal.sup_mem hxz hyz
  inf_le_left q₁ q₂ := by
    induction q₁ using _root_.Quotient.ind; induction q₂ using _root_.Quotient.ind
    change ((_ ⊓ _) \ _) ∈ θ.toBooleanCon.ideal
    rw [sdiff_eq_bot_iff.mpr inf_le_left]; exact θ.toBooleanCon.ideal.bot_mem
  inf_le_right q₁ q₂ := by
    induction q₁ using _root_.Quotient.ind; induction q₂ using _root_.Quotient.ind
    change ((_ ⊓ _) \ _) ∈ θ.toBooleanCon.ideal
    rw [sdiff_eq_bot_iff.mpr inf_le_right]; exact θ.toBooleanCon.ideal.bot_mem
  le_inf q₁ q₂ q₃ := by
    induction q₁ using _root_.Quotient.ind; induction q₂ using _root_.Quotient.ind
    induction q₃ using _root_.Quotient.ind
    intro hxy hxz
    change (_ \ (_ ⊓ _)) ∈ θ.toBooleanCon.ideal
    rw [sdiff_inf]; exact θ.toBooleanCon.ideal.sup_mem hxy hxz
  le_sup_inf q₁ q₂ q₃ := by
    induction q₁ using _root_.Quotient.ind; induction q₂ using _root_.Quotient.ind
    induction q₃ using _root_.Quotient.ind
    change (((_ ⊔ _) ⊓ (_ ⊔ _)) \ (_ ⊔ _ ⊓ _)) ∈ θ.toBooleanCon.ideal
    rw [sdiff_eq_bot_iff.mpr le_sup_inf]; exact θ.toBooleanCon.ideal.bot_mem
  inf_compl_le_bot := _root_.Quotient.ind fun x ↦ by
    change ((x ⊓ xᶜ) \ ⊥) ∈ θ.toBooleanCon.ideal; simp
  top_le_sup_compl := _root_.Quotient.ind fun x ↦ by
    change (⊤ \ (x ⊔ xᶜ)) ∈ θ.toBooleanCon.ideal; simp
  le_top := _root_.Quotient.ind fun x ↦ by
    change (x \ ⊤) ∈ θ.toBooleanCon.ideal; simp
  bot_le := _root_.Quotient.ind fun x ↦ by
    change (⊥ \ x) ∈ θ.toBooleanCon.ideal; simp
  sdiff_eq q₁ q₂ := by
    induction q₁ using _root_.Quotient.ind; induction q₂ using _root_.Quotient.ind
    exact congrArg (_root_.Quotient.mk θ.toSetoid) (BooleanAlgebra.sdiff_eq _ _)
  himp_eq q₁ q₂ := by
    induction q₁ using _root_.Quotient.ind; induction q₂ using _root_.Quotient.ind
    exact congrArg (_root_.Quotient.mk θ.toSetoid) (BooleanAlgebra.himp_eq _ _)

/-- Quotient conditional algebra structure on `θ.Quotient`. -/
instance instConditionalAlgebraQuotient (θ : ConditionalCon A) :
    ConditionalAlgebra θ.Quotient where
  condi := _root_.Quotient.map₂ (· ▷ ·) fun _ _ ha _ _ hb ↦ θ.condi ha hb
  condi_top := _root_.Quotient.ind fun a ↦
    congrArg (_root_.Quotient.mk θ.toSetoid) (ConditionalAlgebra.condi_top a)
  condi_inf q₁ q₂ q₃ := by
    induction q₁ using _root_.Quotient.ind; induction q₂ using _root_.Quotient.ind
    induction q₃ using _root_.Quotient.ind
    exact congrArg (_root_.Quotient.mk θ.toSetoid) (ConditionalAlgebra.condi_inf _ _ _)
  sup_condi_le q₁ q₂ q₃ := by
    induction q₁ using _root_.Quotient.ind; induction q₂ using _root_.Quotient.ind
    induction q₃ using _root_.Quotient.ind
    change (((_ ⊔ _) ▷ _) \ ((_ ▷ _) ⊓ (_ ▷ _))) ∈ θ.toBooleanCon.ideal
    rw [sdiff_eq_bot_iff.mpr (ConditionalAlgebra.sup_condi_le _ _ _)]
    exact θ.toBooleanCon.ideal.bot_mem

/-- Canonical surjective conditional homomorphism `A → θ.Quotient` sending `a ↦ a / θ`. -/
def mk (θ : ConditionalCon A) : ConditionalHom A θ.Quotient where
  toFun := _root_.Quotient.mk θ.toSetoid
  map_sup' _ _ := rfl
  map_inf' _ _ := rfl
  map_top' := rfl
  map_bot' := rfl
  map_condi' _ _ := rfl

lemma mk_def (θ : ConditionalCon A) :
    (mk θ : A → θ.Quotient) = _root_.Quotient.mk θ.toSetoid :=
  ConditionalHom.coe_mk _ _

/-- Induction principle for `θ.Quotient` along `ConditionalCon.mk θ`. -/
theorem Quotient.ind {θ : ConditionalCon A} {motive : θ.Quotient → Prop}
    (h : ∀ a : A, motive (mk θ a)) (q : θ.Quotient) : motive q := by
  rw [mk_def] at h
  exact _root_.Quotient.ind h q

/-- The quotient homomorphism `ConditionalCon.mk θ` is surjective. -/
theorem mk_surjective (θ : ConditionalCon A) : Function.Surjective (mk θ) := by
  rw [mk_def]
  exact _root_.Quotient.mk_surjective

@[simp, grind =]
theorem mk_eq_mk_iff {θ : ConditionalCon A} {a b : A} : mk θ a = mk θ b ↔ θ a b := by
  rw [mk_def]
  exact _root_.Quotient.eq

@[simp, grind =]
theorem mk_le_mk_iff {θ : ConditionalCon A} {a b : A} : mk θ a ≤ mk θ b ↔ θ (a \ b) ⊥ := by
  rw [mk_def]
  rfl

@[simp, grind =]
theorem mk_eq_bot_iff {θ : ConditionalCon A} {a : A} : mk θ a = ⊥ ↔ θ a ⊥ := by
  rw [← map_bot (mk θ), mk_eq_mk_iff]

@[simp, grind =]
theorem mk_eq_top_iff {θ : ConditionalCon A} {a : A} : mk θ a = ⊤ ↔ θ a ⊤ := by
  rw [← map_top (mk θ), mk_eq_mk_iff]

/-- The quotient conditional algebra `θ.Quotient` is nontrivial iff `θ ≠ ⊤`. -/
theorem nontrivial_quotient_iff_ne_top (θ : ConditionalCon A) :
    Nontrivial θ.Quotient ↔ θ ≠ ⊤ := by
  refine ⟨?_, fun hne ↦ ⟨⊥, ⊤, fun hbt ↦ hne ?_⟩⟩
  · rintro ⟨q₁, q₂, hne⟩ htop
    obtain ⟨a, rfl⟩ := mk_surjective θ q₁
    obtain ⟨b, rfl⟩ := mk_surjective θ q₂
    exact hne (mk_eq_mk_iff.mpr (by rw [htop]; trivial))
  · rw [eq_top_iff]
    intro a b _
    have h01 : θ ⊥ ⊤ := by
      rwa [← map_bot (mk θ), ← map_top (mk θ), mk_eq_mk_iff] at hbt
    have ha : θ a ⊥ := by simpa using θ.inf (θ.refl a) (θ.symm h01)
    have hb : θ b ⊥ := by simpa using θ.inf (θ.refl b) (θ.symm h01)
    exact θ.trans ha (θ.symm hb)

end QuotientAlgebra

end ConditionalCon

/-! ### Closed-middle families, chain intersections, and minimal elements -/

namespace ConditionalSpace

section ClosedMidSet

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [TotallyDisconnectedSpace X] [ConditionalSpace X]

/-- The family $\mathbf{C}(x, y) = \{Z \in \mathrm{Closed}(X) \mid T(x, Z, y)\}$ of closed middle
sets witnessing `ConditionalSpace.rel x Z y`. -/
def closedMidSet (x y : X) : Set (Set X) :=
  {Z | IsClosed Z ∧ ConditionalSpace.rel x Z y}

lemma closedMidSet_def (x y : X) :
    closedMidSet x y = {Z : Set X | IsClosed Z ∧ ConditionalSpace.rel x Z y} := rfl

@[simp, grind =]
lemma mem_closedMidSet_iff {x y : X} {Z : Set X} :
    Z ∈ closedMidSet x y ↔ ConditionalSpace.rel x Z y :=
  ⟨And.right, fun h ↦ ⟨mid_isClosed h, h⟩⟩

/-- Every member of `closedMidSet x y` is closed in `X`. -/
theorem isClosed_of_mem_closedMidSet {x y : X} {Z : Set X} (h : Z ∈ closedMidSet x y) :
    IsClosed Z := h.1

/-- Closure of `closedMidSet x y` under intersections of nonempty inclusion chains, proved via
compactness and clopen approximation. -/
theorem sInter_mem_closedMidSet_of_isChain {x y : X} {c : Set (Set X)}
    (hc : IsChain (· ⊆ ·) c) (hne : c.Nonempty) (hsub : c ⊆ closedMidSet x y) :
    ⋂₀ c ∈ closedMidSet x y := by
  have hcl : IsClosed (⋂₀ c) := isClosed_sInter fun Z hZ ↦ (hsub hZ).1
  refine ⟨hcl, (t3_clopen_approx x y hcl).mpr fun U hU ↦ ?_⟩
  have : Nonempty c := hne.to_subtype
  have hdisj : Disjoint (U : Set X)ᶜ (⋂ i : c, i.1) := by
    rw [← Set.sInter_eq_iInter]
    exact Set.disjoint_compl_left_iff_subset.mpr hU
  have hdir : Directed (· ⊇ ·) (fun i : c ↦ i.1) := fun i j ↦
    (hc.total i.2 j.2).elim (fun hij ↦ ⟨i, Set.Subset.rfl, hij⟩)
      (fun hji ↦ ⟨j, hji, Set.Subset.rfl⟩)
  obtain ⟨i, hi⟩ := U.isClopen.compl.isClosed.isCompact.elim_directed_family_closed
    (fun i : c ↦ i.1) (fun i ↦ (hsub i.2).1) hdisj hdir
  exact rel_isUpwardClosedIn_closed (hsub i.2).2
    (Set.disjoint_compl_left_iff_subset.mp hi) U.isClosed

/-- Every `Z₀ ∈ closedMidSet x y` contains a minimal element of `closedMidSet x y`. -/
theorem exists_minimal_closedMidSet_subset {x y : X} {Z₀ : Set X}
    (hZ₀ : Z₀ ∈ closedMidSet x y) :
    ∃ Z, Z ⊆ Z₀ ∧ Minimal (· ∈ closedMidSet x y) Z :=
  zorn_superset_nonempty (closedMidSet x y)
    (fun c hsub hc hne ↦
      ⟨⋂₀ c, sInter_mem_closedMidSet_of_isChain hc hne hsub,
        fun _ hs ↦ Set.sInter_subset_of_mem hs⟩)
    Z₀ hZ₀

/-- Whenever `closedMidSet x y` is nonempty, it possesses a minimal element under `⊆`. -/
theorem exists_minimal_closedMidSet_of_nonempty {x y : X}
    (hne : (closedMidSet x y).Nonempty) :
    ∃ Z, Minimal (· ∈ closedMidSet x y) Z := by
  obtain ⟨Z₀, hZ₀⟩ := hne
  obtain ⟨Z, _, hZ⟩ := exists_minimal_closedMidSet_subset hZ₀
  exact ⟨Z, hZ⟩

end ClosedMidSet

/-! ### Relationally closed sets and their complete lattice -/

section TClosedSets

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [TotallyDisconnectedSpace X] [ConditionalSpace X]

/-- A subset `Y` of a conditional space `X` is a $T$-closed set if `Y` is closed and for all
`x, y : X` and `Z : Set X`, `x ∈ Y` and `Minimal (· ∈ closedMidSet x y) Z` imply `Z ⊆ Y` and
`y ∈ Y`. -/
def IsTClosed (Y : Set X) : Prop :=
  IsClosed Y ∧ ∀ ⦃x y : X⦄ ⦃Z : Set X⦄,
    x ∈ Y → Minimal (· ∈ closedMidSet x y) Z → Z ⊆ Y ∧ y ∈ Y

lemma isTClosed_def (Y : Set X) :
    IsTClosed Y = (IsClosed Y ∧ ∀ ⦃x y : X⦄ ⦃Z : Set X⦄,
      x ∈ Y → Minimal (· ∈ closedMidSet x y) Z → Z ⊆ Y ∧ y ∈ Y) := rfl

@[simp, grind =]
lemma isTClosed_iff {Y : Set X} :
    IsTClosed Y ↔ IsClosed Y ∧ ∀ ⦃x y : X⦄ ⦃Z : Set X⦄,
      x ∈ Y → Minimal (· ∈ closedMidSet x y) Z → Z ⊆ Y ∧ y ∈ Y := Iff.rfl

/-- Every `IsTClosed` subset is topologically closed. -/
theorem IsTClosed.isClosed {Y : Set X} (hY : IsTClosed Y) : IsClosed Y := hY.1

/-- The empty set is `IsTClosed` in every conditional space. -/
theorem isTClosed_empty : IsTClosed (∅ : Set X) :=
  ⟨isClosed_empty, fun _ _ _ hx ↦ False.elim hx⟩

/-- The whole space `Set.univ` is `IsTClosed` in every conditional space. -/
theorem isTClosed_univ : IsTClosed (Set.univ : Set X) :=
  ⟨isClosed_univ, fun _ _ _ _ _ ↦ ⟨Set.subset_univ _, trivial⟩⟩

/-- Binary intersections of `IsTClosed` sets are `IsTClosed`. -/
theorem isTClosed_inter {Y₁ Y₂ : Set X} (h₁ : IsTClosed Y₁) (h₂ : IsTClosed Y₂) :
    IsTClosed (Y₁ ∩ Y₂) :=
  ⟨h₁.1.inter h₂.1, fun _ _ _ hx hZ ↦
    ⟨Set.subset_inter (h₁.2 hx.1 hZ).1 (h₂.2 hx.2 hZ).1,
      (h₁.2 hx.1 hZ).2, (h₂.2 hx.2 hZ).2⟩⟩

/-- Arbitrary intersections `⋂₀ S` of `IsTClosed` sets are `IsTClosed`. -/
theorem isTClosed_sInter {S : Set (Set X)} (hS : ∀ Y ∈ S, IsTClosed Y) :
    IsTClosed (⋂₀ S) :=
  ⟨isClosed_sInter fun Y hY ↦ (hS Y hY).1, fun _ _ _ hx hZ ↦
    ⟨Set.subset_sInter fun Y hY ↦ ((hS Y hY).2 (hx Y hY) hZ).1,
      fun Y hY ↦ ((hS Y hY).2 (hx Y hY) hZ).2⟩⟩

/-- Indexed intersections `⋂ i, f i` of `IsTClosed` sets are `IsTClosed`. -/
theorem isTClosed_iInter {ι : Sort*} {f : ι → Set X} (hf : ∀ i, IsTClosed (f i)) :
    IsTClosed (⋂ i, f i) := by
  rw [← Set.sInter_range]
  exact isTClosed_sInter (by rintro _ ⟨i, rfl⟩; exact hf i)

end TClosedSets

/-- A bundled $T$-closed subset of a conditional space `X`, extending
`TopologicalSpace.Closeds X` with `ConditionalSpace.IsTClosed`. -/
@[ext]
structure TClosed (X : Type*) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TotallyDisconnectedSpace X] [ConditionalSpace X]
    extends TopologicalSpace.Closeds X where
  /-- The relational closure property `IsTClosed` on `carrier`. -/
  isTClosed' : IsTClosed carrier

namespace TClosed

section CompleteLattice

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [TotallyDisconnectedSpace X] [ConditionalSpace X]

/-- Forgetting `isTClosed'` from `TClosed X` to `TopologicalSpace.Closeds X` is injective. -/
theorem toCloseds_injective :
    Function.Injective (toCloseds : TClosed X → TopologicalSpace.Closeds X)
  | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl

/-- `SetLike` coercion of `TClosed X` to `Set X`. -/
instance instSetLike : SetLike (TClosed X) X where
  coe Y := Y.carrier
  coe_injective _ _ h := toCloseds_injective (TopologicalSpace.Closeds.ext h)

@[simp] lemma coe_toCloseds (Y : TClosed X) : (Y.toCloseds : Set X) = Y := rfl
@[simp] lemma mem_toCloseds {Y : TClosed X} {x : X} : x ∈ Y.toCloseds ↔ x ∈ Y := Iff.rfl

/-- Every `Y : TClosed X` is closed in `X`. -/
theorem isClosed (Y : TClosed X) : IsClosed (Y : Set X) := Y.toCloseds.isClosed

/-- Every `Y : TClosed X` satisfies `ConditionalSpace.IsTClosed`. -/
theorem isTClosed (Y : TClosed X) : IsTClosed (Y : Set X) := Y.isTClosed'

/-- Partial order on `TClosed X` by set inclusion. -/
instance instPartialOrder : PartialOrder (TClosed X) := .ofSetLike (TClosed X)

/-- Inclusion of `TClosed X` agrees with inclusion in `TopologicalSpace.Closeds X`. -/
theorem toCloseds_le_iff {Y₁ Y₂ : TClosed X} :
    Y₁.toCloseds ≤ Y₂.toCloseds ↔ Y₁ ≤ Y₂ := Iff.rfl

/-- Empty $T$-closed set `⊥ : TClosed X`. -/
instance instBot : Bot (TClosed X) where
  bot := ⟨⊥, isTClosed_empty⟩

/-- Universal $T$-closed set `⊤ : TClosed X`. -/
instance instTop : Top (TClosed X) where
  top := ⟨⊤, isTClosed_univ⟩

/-- Default `Inhabited` instance on `TClosed X` via `⊥`. -/
instance instInhabited : Inhabited (TClosed X) := ⟨⊥⟩

/-- Binary meet (intersection) on `TClosed X`. -/
instance instMin : Min (TClosed X) where
  min Y₁ Y₂ := ⟨Y₁.toCloseds ⊓ Y₂.toCloseds, isTClosed_inter Y₁.isTClosed Y₂.isTClosed⟩

/-- Arbitrary infimum (intersection) on `TClosed X`. -/
instance instInfSet : InfSet (TClosed X) where
  sInf S :=
    { carrier := ⋂ Y ∈ S, (Y : Set X)
      isClosed' := isClosed_biInter fun Y _ ↦ Y.isClosed
      isTClosed' := isTClosed_iInter fun Y ↦ isTClosed_iInter fun _ ↦ Y.isTClosed }

@[simp, norm_cast] lemma coe_bot : ((⊥ : TClosed X) : Set X) = ∅ := rfl
@[simp, norm_cast] lemma coe_top : ((⊤ : TClosed X) : Set X) = Set.univ := rfl
@[simp, norm_cast] lemma coe_inf (Y₁ Y₂ : TClosed X) :
    ((Y₁ ⊓ Y₂ : TClosed X) : Set X) = (Y₁ : Set X) ∩ Y₂ := rfl
@[simp, norm_cast] lemma coe_sInf (S : Set (TClosed X)) :
    ((sInf S : TClosed X) : Set X) = ⋂ Y ∈ S, (Y : Set X) := rfl

@[simp, grind =] lemma toCloseds_bot : (⊥ : TClosed X).toCloseds = ⊥ := rfl
@[simp, grind =] lemma toCloseds_top : (⊤ : TClosed X).toCloseds = ⊤ := rfl
@[simp, grind =] lemma toCloseds_inf (Y₁ Y₂ : TClosed X) :
    (Y₁ ⊓ Y₂).toCloseds = Y₁.toCloseds ⊓ Y₂.toCloseds := rfl

@[simp] lemma mem_top (x : X) : x ∈ (⊤ : TClosed X) := trivial
@[simp] lemma notMem_bot (x : X) : x ∉ (⊥ : TClosed X) := id
@[simp, grind =] lemma mem_inf {Y₁ Y₂ : TClosed X} {x : X} :
    x ∈ Y₁ ⊓ Y₂ ↔ x ∈ Y₁ ∧ x ∈ Y₂ := Iff.rfl
@[simp, grind =] lemma mem_sInf {S : Set (TClosed X)} {x : X} :
    x ∈ sInf S ↔ ∀ Y ∈ S, x ∈ Y := Set.mem_iInter₂

/-- Complete lattice structure on `TClosed X`, where `⊥ = ∅`, `⊤ = Set.univ`, `⊓` is set
intersection, `sInf` is set-theoretic intersection, and `⊔` is the smallest $T$-closed superset
containing both arguments. -/
instance instCompleteLattice : CompleteLattice (TClosed X) where
  bot := ⊥
  bot_le _ _ hx := False.elim hx
  top := ⊤
  le_top _ _ _ := trivial
  inf := (· ⊓ ·)
  inf_le_left _ _ _ := And.left
  inf_le_right _ _ _ := And.right
  le_inf _ _ _ h₁ h₂ _ hx := ⟨h₁ hx, h₂ hx⟩
  __ := completeLatticeOfInf (TClosed X)
    fun _ ↦ IsGLB.of_image SetLike.coe_subset_coe isGLB_biInf

end CompleteLattice

end TClosed

end ConditionalSpace

namespace ConditionalSpaceEquiv

section TransportTClosed

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X] [ConditionalSpace X]
  [CompactSpace Y] [T2Space Y] [TotallyDisconnectedSpace Y] [ConditionalSpace Y]

/-- A conditional space isomorphism preserves and reflects membership in `closedMidSet`. -/
theorem image_mem_closedMidSet_iff (e : ConditionalSpaceEquiv X Y) (x₁ x₂ : X) (Z : Set X) :
    e '' Z ∈ ConditionalSpace.closedMidSet (e x₁) (e x₂) ↔
      Z ∈ ConditionalSpace.closedMidSet x₁ x₂ := by
  rw [ConditionalSpace.mem_closedMidSet_iff, ConditionalSpace.mem_closedMidSet_iff, e.map_rel_iff]

/-- A conditional space isomorphism preserves and reflects minimality in `closedMidSet`. -/
theorem minimal_image_closedMidSet_iff (e : ConditionalSpaceEquiv X Y) (x₁ x₂ : X) (Z : Set X) :
    Minimal (· ∈ ConditionalSpace.closedMidSet (e x₁) (e x₂)) (e '' Z) ↔
      Minimal (· ∈ ConditionalSpace.closedMidSet x₁ x₂) Z := by
  refine ⟨fun ⟨hmem, hmin⟩ ↦ ⟨(e.image_mem_closedMidSet_iff x₁ x₂ Z).mp hmem, fun W hW hWZ ↦ ?_⟩,
    fun ⟨hmem, hmin⟩ ↦ ⟨(e.image_mem_closedMidSet_iff x₁ x₂ Z).mpr hmem, fun W hW hWZ ↦ ?_⟩⟩
  · have hle := hmin ((e.image_mem_closedMidSet_iff x₁ x₂ W).mpr hW) (Set.image_mono hWZ)
    rwa [Set.image_subset_image_iff (EquivLike.injective e)] at hle
  · have himg : e '' (e.symm '' W) = W := Function.LeftInverse.image_image e.apply_symm_apply W
    have hpre : e.symm '' W ∈ ConditionalSpace.closedMidSet x₁ x₂ :=
      (e.image_mem_closedMidSet_iff x₁ x₂ (e.symm '' W)).mp (himg.symm ▸ hW)
    have hsub : e.symm '' W ⊆ Z := by
      have h := Set.image_mono (f := e.symm) hWZ
      rwa [Function.LeftInverse.image_image e.symm_apply_apply Z] at h
    have hle := Set.image_mono (f := e) (hmin hpre hsub)
    rwa [himg] at hle

/-- A conditional space isomorphism preserves `ConditionalSpace.IsTClosed`. -/
theorem isTClosed_image (e : ConditionalSpaceEquiv X Y) {S : Set X}
    (hS : ConditionalSpace.IsTClosed S) : ConditionalSpace.IsTClosed (e '' S) := by
  refine ⟨e.toHomeomorph.isClosed_image.mpr hS.1, fun y₁ y₂ W hy₁ hW ↦ ?_⟩
  obtain ⟨x₁, hx₁S, rfl⟩ := hy₁
  have hWx : e '' (e.symm '' W) = W := Function.LeftInverse.image_image e.apply_symm_apply W
  have hxy : e (e.symm y₂) = y₂ := e.apply_symm_apply y₂
  have hmin : Minimal (· ∈ ConditionalSpace.closedMidSet x₁ (e.symm y₂)) (e.symm '' W) :=
    (e.minimal_image_closedMidSet_iff x₁ (e.symm y₂) (e.symm '' W)).mp
      (by rwa [hWx, hxy])
  obtain ⟨hsub, hx₂S⟩ := hS.2 hx₁S hmin
  refine ⟨?_, ⟨e.symm y₂, hx₂S, hxy⟩⟩
  calc W = e '' (e.symm '' W) := hWx.symm
    _ ⊆ e '' S := Set.image_mono hsub

/-- A conditional space isomorphism preserves and reflects `ConditionalSpace.IsTClosed`. -/
theorem isTClosed_image_iff (e : ConditionalSpaceEquiv X Y) (S : Set X) :
    ConditionalSpace.IsTClosed (e '' S) ↔ ConditionalSpace.IsTClosed S := by
  refine ⟨fun h ↦ ?_, e.isTClosed_image⟩
  have h' := e.symm.isTClosed_image h
  rwa [Function.LeftInverse.image_image e.symm_apply_apply S] at h'

/-- Pushforward of a `ConditionalSpace.TClosed X` along `e : ConditionalSpaceEquiv X Y`. -/
def mapTClosed (e : ConditionalSpaceEquiv X Y) (S : ConditionalSpace.TClosed X) :
    ConditionalSpace.TClosed Y where
  carrier := e '' (S : Set X)
  isClosed' := e.toHomeomorph.isClosed_image.mpr S.isClosed
  isTClosed' := e.isTClosed_image S.isTClosed

@[simp, norm_cast] lemma coe_mapTClosed (e : ConditionalSpaceEquiv X Y)
    (S : ConditionalSpace.TClosed X) :
    ((e.mapTClosed S : ConditionalSpace.TClosed Y) : Set Y) = e '' (S : Set X) := rfl

@[simp, grind =] lemma mem_mapTClosed_iff (e : ConditionalSpaceEquiv X Y)
    (S : ConditionalSpace.TClosed X) (y : Y) :
    y ∈ e.mapTClosed S ↔ e.symm y ∈ S := by
  change y ∈ e '' (S : Set X) ↔ e.symm y ∈ S
  exact ⟨by rintro ⟨x, hx, rfl⟩; simpa using hx, fun hy ↦ ⟨e.symm y, hy, e.apply_symm_apply y⟩⟩

/-- Order isomorphism `TClosed X ≃o TClosed Y` induced by a conditional space isomorphism
`e : ConditionalSpaceEquiv X Y`. -/
def tClosedOrderIso (e : ConditionalSpaceEquiv X Y) :
    ConditionalSpace.TClosed X ≃o ConditionalSpace.TClosed Y where
  toFun := e.mapTClosed
  invFun := e.symm.mapTClosed
  left_inv _ := SetLike.coe_injective (Function.LeftInverse.image_image e.symm_apply_apply _)
  right_inv _ := SetLike.coe_injective (Function.LeftInverse.image_image e.apply_symm_apply _)
  map_rel_iff' := Set.image_subset_image_iff (EquivLike.injective e)

@[simp, grind =] lemma tClosedOrderIso_apply (e : ConditionalSpaceEquiv X Y)
    (S : ConditionalSpace.TClosed X) : e.tClosedOrderIso S = e.mapTClosed S := rfl

@[simp, grind =] lemma tClosedOrderIso_symm_apply (e : ConditionalSpaceEquiv X Y)
    (T : ConditionalSpace.TClosed Y) : e.tClosedOrderIso.symm T = e.symm.mapTClosed T := rfl

end TransportTClosed

end ConditionalSpaceEquiv

end Papers.arxiv_2404_13480
