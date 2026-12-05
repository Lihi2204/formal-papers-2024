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

public import PaperLib.Order.BooleanAlgebra.Quotient
public import Papers.arxiv_2404_13480.StoneExtensions

/-!
# Boolean Congruences and Stone Closed-Set Duality

This module formalizes the Boolean-congruence duality used in Section 8 of *Conditional algebras*
(Sergio Celani, Rafał Gruszczyński, and Paula Menchón, `arXiv:2404.13480`, 2025-02-27):

1. **Boolean congruences and ideal duality**: the complete lattice `BooleanCon A`, automatic
   complement compatibility from lattice congruence axioms (`BooleanCon.compl_rel_of_sup_inf`), and
   `BooleanCon.orderIsoIdeal` connecting `BooleanCon A` with `Order.Ideal A`.
2. **Closed-set congruence duality**: `booleanConOfClosed` ($\theta(Y)$), the dual order
   isomorphism `closedsOrderIsoBooleanCon`, and the equalizer characterization
   `exists_mem_pfilterOfSet_inf_eq_of_booleanConOfClosed` (Lemma 8.2).
3. **Concrete witness**: `booleanCon_singleton_witness_boolProd` on `Bool × Bool`, realizing a
   strict intermediate singleton congruence `⊥ < θ({boolProdFst}) < ⊤`.

## Main declarations

- `Papers.arxiv_2404_13480.BooleanCon`, `BooleanCon.compl_rel_of_sup_inf`,
  `BooleanCon.instCompleteLattice`, `BooleanCon.ideal`, `idealToBooleanCon`,
  `BooleanCon.orderIsoIdeal`
- `booleanConOfClosed`, `closedsOrderIsoBooleanCon`,
  `exists_mem_pfilterOfSet_inf_eq_of_booleanConOfClosed`,
  `booleanConOfClosed_iff_exists_mem_pfilterOfSet_inf_eq`
- `booleanCon_singleton_witness_boolProd`

## Source correspondence

From `main.tex` (`arXiv:2404.13480`, 2025-02-27), Section 8
(lines 1314–1319, 1339–1356):

- Stone congruence duality (lines 1314–1319): `BooleanCon`, `BooleanCon.orderIsoIdeal`,
  `booleanConOfClosed`, `closedsOrderIsoBooleanCon`.
- Lemma 8.2 (lines 1339–1356): `exists_mem_pfilterOfSet_inf_eq_of_booleanConOfClosed`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2404_13480

open scoped symmDiff

/-! ### Boolean congruences and the order-ideal isomorphism -/

section BooleanCongruences

/-- A **Boolean congruence** on a Boolean algebra `A` is an equivalence relation `toSetoid` on `A`
compatible with `⊔`, `⊓`, and `ᶜ`. -/
@[ext]
structure BooleanCon (A : Type*) [BooleanAlgebra A] where
  /-- The underlying equivalence relation on `A`. -/
  toSetoid : Setoid A
  /-- Compatibility with binary join `⊔`. -/
  sup_rel : ∀ {a₁ a₂ b₁ b₂ : A}, toSetoid a₁ a₂ → toSetoid b₁ b₂ →
    toSetoid (a₁ ⊔ b₁) (a₂ ⊔ b₂)
  /-- Compatibility with binary meet `⊓`. -/
  inf_rel : ∀ {a₁ a₂ b₁ b₂ : A}, toSetoid a₁ a₂ → toSetoid b₁ b₂ →
    toSetoid (a₁ ⊓ b₁) (a₂ ⊓ b₂)
  /-- Compatibility with Boolean complement `ᶜ`. -/
  compl_rel : ∀ {a b : A}, toSetoid a b → toSetoid aᶜ bᶜ

namespace BooleanCon

section BasicAndCompleteLattice

variable {A : Type*} [BooleanAlgebra A]

/-- `FunLike` coercion of a `BooleanCon A` to its binary relation. -/
instance instFunLike : FunLike (BooleanCon A) A (A → Prop) where
  coe θ := θ.toSetoid
  coe_injective θ₁ θ₂ h := by
    cases θ₁; cases θ₂; congr
    exact Setoid.ext fun a b ↦ iff_of_eq (congrFun (congrFun h a) b)

@[simp] lemma rel_eq_coe (θ : BooleanCon A) : (θ.toSetoid : A → A → Prop) = θ := rfl

/-- Injectivity of `BooleanCon.toSetoid`. -/
theorem toSetoid_injective : Function.Injective (toSetoid (A := A)) :=
  fun _ _ h ↦ BooleanCon.ext h

/-- Reflexivity of `BooleanCon`. -/
@[refl] theorem refl (θ : BooleanCon A) (a : A) : θ a a := θ.toSetoid.refl' a
/-- Symmetry of `BooleanCon`. -/
@[symm] theorem symm (θ : BooleanCon A) {a b : A} : θ a b → θ b a := θ.toSetoid.symm'
/-- Transitivity of `BooleanCon`. -/
@[trans] theorem trans (θ : BooleanCon A) {a b c : A} : θ a b → θ b c → θ a c :=
  θ.toSetoid.trans'

/-- Compatibility of `BooleanCon` with `⊔`. -/
theorem sup (θ : BooleanCon A) {a₁ a₂ b₁ b₂ : A} (ha : θ a₁ a₂) (hb : θ b₁ b₂) :
    θ (a₁ ⊔ b₁) (a₂ ⊔ b₂) := θ.sup_rel ha hb
/-- Compatibility of `BooleanCon` with `⊓`. -/
theorem inf (θ : BooleanCon A) {a₁ a₂ b₁ b₂ : A} (ha : θ a₁ a₂) (hb : θ b₁ b₂) :
    θ (a₁ ⊓ b₁) (a₂ ⊓ b₂) := θ.inf_rel ha hb
/-- Compatibility of `BooleanCon` with `ᶜ`. -/
theorem compl (θ : BooleanCon A) {a b : A} (h : θ a b) : θ aᶜ bᶜ := θ.compl_rel h

/-- Compatibility of `BooleanCon` with symmetric difference `∆`. -/
theorem symmDiff (θ : BooleanCon A) {a₁ a₂ b₁ b₂ : A} (ha : θ a₁ a₂) (hb : θ b₁ b₂) :
    θ (a₁ ∆ b₁) (a₂ ∆ b₂) := by
  rw [symmDiff_def, symmDiff_def, sdiff_eq, sdiff_eq, sdiff_eq, sdiff_eq]
  exact θ.sup (θ.inf ha (θ.compl hb)) (θ.inf hb (θ.compl ha))

/-- Every lattice congruence on a Boolean algebra automatically respects `ᶜ`. -/
theorem compl_rel_of_sup_inf (s : Setoid A)
    (hsup : ∀ {a₁ a₂ b₁ b₂ : A}, s a₁ a₂ → s b₁ b₂ → s (a₁ ⊔ b₁) (a₂ ⊔ b₂))
    (hinf : ∀ {a₁ a₂ b₁ b₂ : A}, s a₁ a₂ → s b₁ b₂ → s (a₁ ⊓ b₁) (a₂ ⊓ b₂))
    {a b : A} (hab : s a b) : s aᶜ bᶜ := by
  have half : ∀ {x y : A}, s x y → s xᶜ (xᶜ ⊓ yᶜ) := fun {x y} hxy ↦ by
    have h1 : s (xᶜ ⊓ x) (xᶜ ⊓ y) := hinf (s.refl' xᶜ) hxy
    rw [compl_inf_eq_bot] at h1
    have h2 : s ((xᶜ ⊓ y) ⊔ (xᶜ ⊓ yᶜ)) (⊥ ⊔ (xᶜ ⊓ yᶜ)) :=
      hsup (s.symm' h1) (s.refl' (xᶜ ⊓ yᶜ))
    rwa [← inf_sup_left, sup_compl_eq_top, inf_top_eq, bot_sup_eq] at h2
  exact s.trans' (half hab) (by rw [inf_comm]; exact s.symm' (half (s.symm' hab)))

/-- Construct a `BooleanCon A` from a lattice congruence `Setoid A`. -/
def ofLattice (s : Setoid A)
    (hsup : ∀ {a₁ a₂ b₁ b₂ : A}, s a₁ a₂ → s b₁ b₂ → s (a₁ ⊔ b₁) (a₂ ⊔ b₂))
    (hinf : ∀ {a₁ a₂ b₁ b₂ : A}, s a₁ a₂ → s b₁ b₂ → s (a₁ ⊓ b₁) (a₂ ⊓ b₂)) : BooleanCon A where
  toSetoid := s
  sup_rel := hsup
  inf_rel := hinf
  compl_rel := compl_rel_of_sup_inf s hsup hinf

/-- Partial order on `BooleanCon A` by relational inclusion. -/
instance instPartialOrder : PartialOrder (BooleanCon A) where
  le θ₁ θ₂ := ∀ ⦃a b : A⦄, θ₁ a b → θ₂ a b
  le_refl _ _ _ h := h
  le_trans _ _ _ h₁₂ h₂₃ _ _ h := h₂₃ (h₁₂ h)
  le_antisymm _ _ h₁₂ h₂₁ := toSetoid_injective (Setoid.ext fun _ _ ↦ ⟨@h₁₂ _ _, @h₂₁ _ _⟩)

@[simp, grind =] lemma le_def {θ₁ θ₂ : BooleanCon A} :
    θ₁ ≤ θ₂ ↔ ∀ ⦃a b : A⦄, θ₁ a b → θ₂ a b := Iff.rfl

/-- Equality congruence `⊥ : BooleanCon A`. -/
instance instBot : Bot (BooleanCon A) where
  bot :=
    { toSetoid := ⊥
      sup_rel := fun h₁ h₂ ↦ congrArg₂ (· ⊔ ·) h₁ h₂
      inf_rel := fun h₁ h₂ ↦ congrArg₂ (· ⊓ ·) h₁ h₂
      compl_rel := fun h ↦ congrArg (·ᶜ) h }

/-- Universal congruence `⊤ : BooleanCon A`. -/
instance instTop : Top (BooleanCon A) where
  top :=
    { toSetoid := ⊤
      sup_rel := fun _ _ ↦ trivial
      inf_rel := fun _ _ ↦ trivial
      compl_rel := fun _ ↦ trivial }

/-- Binary meet (intersection) of Boolean congruences. -/
instance instMin : Min (BooleanCon A) where
  min θ₁ θ₂ :=
    { toSetoid := θ₁.toSetoid ⊓ θ₂.toSetoid
      sup_rel := fun h₁ h₂ ↦ ⟨θ₁.sup h₁.1 h₂.1, θ₂.sup h₁.2 h₂.2⟩
      inf_rel := fun h₁ h₂ ↦ ⟨θ₁.inf h₁.1 h₂.1, θ₂.inf h₁.2 h₂.2⟩
      compl_rel := fun h ↦ ⟨θ₁.compl h.1, θ₂.compl h.2⟩ }

/-- Arbitrary infimum (intersection) of Boolean congruences. -/
instance instInfSet : InfSet (BooleanCon A) where
  sInf S :=
    { toSetoid :=
        { r := fun a b ↦ ∀ θ ∈ S, θ a b
          iseqv := ⟨fun a θ _ ↦ θ.refl a, fun h θ hθ ↦ θ.symm (h θ hθ),
            fun h₁ h₂ θ hθ ↦ θ.trans (h₁ θ hθ) (h₂ θ hθ)⟩ }
      sup_rel := fun h₁ h₂ θ hθ ↦ θ.sup (h₁ θ hθ) (h₂ θ hθ)
      inf_rel := fun h₁ h₂ θ hθ ↦ θ.inf (h₁ θ hθ) (h₂ θ hθ)
      compl_rel := fun h θ hθ ↦ θ.compl (h θ hθ) }

/-- Complete lattice structure on `BooleanCon A`. -/
instance instCompleteLattice : CompleteLattice (BooleanCon A) where
  top := ⊤
  le_top _ _ _ _ := trivial
  bot := ⊥
  bot_le θ a _ (hab : a = _) := hab ▸ θ.refl a
  inf := (· ⊓ ·)
  inf_le_left _ _ _ _ h := h.1
  inf_le_right _ _ _ _ h := h.2
  le_inf _ _ _ h₁ h₂ _ _ h := ⟨h₁ h, h₂ h⟩
  __ := completeLatticeOfInf (BooleanCon A) fun _ ↦
    ⟨fun _ hθ _ _ h ↦ h _ hθ, fun _ hθ _ _ h _ hφ ↦ hθ hφ h⟩

@[simp, grind =] theorem bot_apply (a b : A) : (⊥ : BooleanCon A) a b ↔ a = b := Iff.rfl
@[simp, grind =] theorem top_apply (a b : A) : (⊤ : BooleanCon A) a b ↔ True := Iff.rfl
@[simp, grind =] theorem inf_apply (θ₁ θ₂ : BooleanCon A) (a b : A) :
    (θ₁ ⊓ θ₂) a b ↔ θ₁ a b ∧ θ₂ a b := Iff.rfl
@[simp, grind =] theorem sInf_apply (S : Set (BooleanCon A)) (a b : A) :
    sInf S a b ↔ ∀ θ ∈ S, θ a b := Iff.rfl

/-- `θ (a ∆ b) ⊥ ↔ θ a b`. -/
theorem symmDiff_rel_bot_iff (θ : BooleanCon A) (a b : A) : θ (a ∆ b) ⊥ ↔ θ a b := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hsym := θ.symmDiff (θ.refl a) h
    rw [symmDiff_symmDiff_cancel_left, symmDiff_bot] at hsym
    exact θ.symm hsym
  · simpa using θ.symmDiff h (θ.refl b)

/-- The kernel order ideal `{a : A | θ a ⊥}` of a Boolean congruence `θ : BooleanCon A`. -/
def ideal (θ : BooleanCon A) : Order.Ideal A where
  carrier := {a : A | θ a ⊥}
  lower' := fun {x y} hxy (hx : θ x ⊥) ↦ by
    change θ y ⊥
    rw [← inf_eq_left.mpr hxy]
    have hinf := θ.inf (θ.refl y) hx
    rwa [inf_bot_eq] at hinf
  nonempty' := ⟨⊥, θ.refl ⊥⟩
  directed' x (hx : θ x ⊥) y (hy : θ y ⊥) := ⟨x ⊔ y, by
    change θ (x ⊔ y) ⊥
    have hsup := θ.sup hx hy
    rwa [bot_sup_eq] at hsup, le_sup_left, le_sup_right⟩

lemma ideal_def (θ : BooleanCon A) : (θ.ideal : Set A) = {a : A | θ a ⊥} := rfl
@[simp, grind =] lemma mem_ideal {θ : BooleanCon A} {a : A} : a ∈ θ.ideal ↔ θ a ⊥ := Iff.rfl

end BasicAndCompleteLattice

end BooleanCon

section IdealBooleanCon

variable {A : Type*} [BooleanAlgebra A]

/-- The symmetric-difference Boolean congruence `BooleanCon A` of `I : Order.Ideal A`. -/
def idealToBooleanCon (I : Order.Ideal A) : BooleanCon A where
  toSetoid := I.symmDiffSetoid
  sup_rel h₁ h₂ := Order.Ideal.symmDiffSetoid_sup h₁ h₂
  inf_rel h₁ h₂ := Order.Ideal.symmDiffSetoid_inf h₁ h₂
  compl_rel h := Order.Ideal.symmDiffSetoid_compl h

/-- Definitional unfolding of `idealToBooleanCon`. -/
lemma idealToBooleanCon_def (I : Order.Ideal A) :
    (idealToBooleanCon I).toSetoid = I.symmDiffSetoid := rfl

@[simp, grind =] lemma idealToBooleanCon_apply {I : Order.Ideal A} {a b : A} :
    idealToBooleanCon I a b ↔ a ∆ b ∈ I := Iff.rfl

namespace BooleanCon

variable (A) in
/-- Order isomorphism `BooleanCon A ≃o Order.Ideal A`. -/
def orderIsoIdeal : BooleanCon A ≃o Order.Ideal A where
  toFun := ideal
  invFun := idealToBooleanCon
  left_inv θ := BooleanCon.ext <| Setoid.ext fun a b ↦ by
    change idealToBooleanCon θ.ideal a b ↔ θ a b
    rw [idealToBooleanCon_apply, mem_ideal, θ.symmDiff_rel_bot_iff]
  right_inv I := SetLike.ext fun a ↦ by
    change idealToBooleanCon I a ⊥ ↔ a ∈ I
    rw [idealToBooleanCon_apply, symmDiff_bot]
  map_rel_iff' {θ₁ θ₂} := by
    refine ⟨fun h a b hab ↦ ?_, fun h a ha ↦ h ha⟩
    rw [← θ₂.symmDiff_rel_bot_iff]
    exact h ((θ₁.symmDiff_rel_bot_iff a b).mpr hab)

lemma orderIsoIdeal_def : (orderIsoIdeal A : BooleanCon A → Order.Ideal A) = ideal := rfl
@[simp, grind =] lemma orderIsoIdeal_apply (θ : BooleanCon A) : orderIsoIdeal A θ = θ.ideal := rfl
@[simp, grind =] lemma orderIsoIdeal_symm_apply (I : Order.Ideal A) :
    (orderIsoIdeal A).symm I = idealToBooleanCon I := rfl

end BooleanCon

end IdealBooleanCon

/-! ### Closed-set congruence duality and Lemma 8.2 -/

section ClosedSetCongruence

variable {A : Type*} [BooleanAlgebra A]

/-- The Boolean congruence $\theta(Y) = \{\langle a, b \rangle \mid Y \cap \widehat{a} =
Y \cap \widehat{b}\}$ induced by `Y : TopologicalSpace.Closeds (StoneSpectrum A)`. -/
def booleanConOfClosed (Y : TopologicalSpace.Closeds (StoneSpectrum A)) : BooleanCon A where
  toSetoid := Setoid.ker fun a : A ↦ (Y : Set (StoneSpectrum A)) ∩ StoneSpectrum.basicSet a
  sup_rel {a₁ a₂ b₁ b₂} ha hb := by
    rw [Setoid.ker_def] at ha hb ⊢
    rw [StoneSpectrum.basicSet_sup, StoneSpectrum.basicSet_sup]
    ext u
    have h₁ := Set.ext_iff.mp ha u
    have h₂ := Set.ext_iff.mp hb u
    simp only [Set.mem_inter_iff, Set.mem_union] at h₁ h₂ ⊢
    tauto
  inf_rel {a₁ a₂ b₁ b₂} ha hb := by
    rw [Setoid.ker_def] at ha hb ⊢
    rw [StoneSpectrum.basicSet_inf, StoneSpectrum.basicSet_inf]
    ext u
    have h₁ := Set.ext_iff.mp ha u
    have h₂ := Set.ext_iff.mp hb u
    simp only [Set.mem_inter_iff] at h₁ h₂ ⊢
    tauto
  compl_rel {a b} hab := by
    rw [Setoid.ker_def] at hab ⊢
    rw [StoneSpectrum.basicSet_compl, StoneSpectrum.basicSet_compl]
    ext u
    have h := Set.ext_iff.mp hab u
    simp only [Set.mem_inter_iff, Set.mem_compl_iff] at h ⊢
    tauto

/-- Definitional unfolding of `booleanConOfClosed`. -/
lemma booleanConOfClosed_def (Y : TopologicalSpace.Closeds (StoneSpectrum A)) :
    (booleanConOfClosed Y : A → A → Prop) =
      fun a b ↦ (Y : Set (StoneSpectrum A)) ∩ StoneSpectrum.basicSet a =
        (Y : Set (StoneSpectrum A)) ∩ StoneSpectrum.basicSet b := rfl

@[simp, grind =] lemma booleanConOfClosed_apply
    (Y : TopologicalSpace.Closeds (StoneSpectrum A)) (a b : A) :
    booleanConOfClosed Y a b ↔
      (Y : Set (StoneSpectrum A)) ∩ StoneSpectrum.basicSet a =
        (Y : Set (StoneSpectrum A)) ∩ StoneSpectrum.basicSet b := Iff.rfl

@[grind =] theorem mem_ideal_booleanConOfClosed
    (Y : TopologicalSpace.Closeds (StoneSpectrum A)) (a : A) :
    a ∈ (booleanConOfClosed Y).ideal ↔ aᶜ ∈ pfilterOfSet (Y : Set (StoneSpectrum A)) := by
  rw [BooleanCon.mem_ideal, booleanConOfClosed_apply, StoneSpectrum.basicSet_bot, Set.inter_empty,
    mem_pfilterOfSet, StoneSpectrum.basicSet_compl, Set.subset_compl_iff_disjoint_right,
    Set.disjoint_iff_inter_eq_empty]

@[simp, grind =] theorem complPFilter_ideal_booleanConOfClosed
    (Y : TopologicalSpace.Closeds (StoneSpectrum A)) :
    complPFilter (booleanConOfClosed Y).ideal = pfilterOfSet (Y : Set (StoneSpectrum A)) := by
  refine SetLike.ext fun b ↦ ?_
  rw [mem_complPFilter, mem_ideal_booleanConOfClosed, compl_compl]

variable (A) in
/-- Dual order isomorphism `TopologicalSpace.Closeds (StoneSpectrum A) ≃o (BooleanCon A)ᵒᵈ`. -/
def closedsOrderIsoBooleanCon :
    TopologicalSpace.Closeds (StoneSpectrum A) ≃o (BooleanCon A)ᵒᵈ where
  toFun Y := OrderDual.toDual (booleanConOfClosed Y)
  invFun θ :=
    ⟨closedOfPFilter (complPFilter (OrderDual.ofDual θ).ideal), isClosed_closedOfPFilter _⟩
  left_inv Y := by
    apply TopologicalSpace.Closeds.ext
    change closedOfPFilter (complPFilter (booleanConOfClosed Y).ideal) = Y
    rw [complPFilter_ideal_booleanConOfClosed]
    exact closedOfPFilter_pfilterOfSet_of_isClosed Y.isClosed
  right_inv θ := by
    refine congrArg OrderDual.toDual ((BooleanCon.orderIsoIdeal A).injective ?_)
    apply complPFilter_injective
    change complPFilter (booleanConOfClosed
      ⟨closedOfPFilter (complPFilter (OrderDual.ofDual θ).ideal),
        isClosed_closedOfPFilter _⟩).ideal = complPFilter (OrderDual.ofDual θ).ideal
    rw [complPFilter_ideal_booleanConOfClosed, TopologicalSpace.Closeds.coe_mk,
      pfilterOfSet_closedOfPFilter]
  map_rel_iff' {Y₁ Y₂} := by
    change booleanConOfClosed Y₂ ≤ booleanConOfClosed Y₁ ↔ (Y₁ : Set (StoneSpectrum A)) ⊆ Y₂
    rw [← (BooleanCon.orderIsoIdeal A).le_iff_le]
    change (booleanConOfClosed Y₂).ideal ≤ (booleanConOfClosed Y₁).ideal ↔ _
    rw [← complPFilter_le_complPFilter_iff,
      complPFilter_ideal_booleanConOfClosed, complPFilter_ideal_booleanConOfClosed]
    change closedsOrderIsoPFilter A Y₁ ≤ closedsOrderIsoPFilter A Y₂ ↔ Y₁ ≤ Y₂
    exact (closedsOrderIsoPFilter A).map_rel_iff

lemma closedsOrderIsoBooleanCon_def :
    (closedsOrderIsoBooleanCon A :
        TopologicalSpace.Closeds (StoneSpectrum A) → (BooleanCon A)ᵒᵈ) =
      fun Y ↦ OrderDual.toDual (booleanConOfClosed Y) := rfl

@[simp, grind =] lemma closedsOrderIsoBooleanCon_apply
    (Y : TopologicalSpace.Closeds (StoneSpectrum A)) :
    closedsOrderIsoBooleanCon A Y = OrderDual.toDual (booleanConOfClosed Y) := rfl

@[simp, grind =] lemma coe_closedsOrderIsoBooleanCon_symm_apply (θ : (BooleanCon A)ᵒᵈ) :
    ((closedsOrderIsoBooleanCon A).symm θ : Set (StoneSpectrum A)) =
      closedOfPFilter (complPFilter (OrderDual.ofDual θ).ideal) := rfl

/-- Equalizer characterization on closed sets: if `booleanConOfClosed Y a b`, then
there exists `x ∈ pfilterOfSet Y` such that `a ⊓ x = b ⊓ x`. -/
theorem exists_mem_pfilterOfSet_inf_eq_of_booleanConOfClosed
    {Y : TopologicalSpace.Closeds (StoneSpectrum A)} {a b : A}
    (h : booleanConOfClosed Y a b) :
    ∃ x ∈ pfilterOfSet (Y : Set (StoneSpectrum A)), a ⊓ x = b ⊓ x := by
  let F := pfilterOfSet (Y : Set (StoneSpectrum A))
  have hsup : F ⊔ Order.PFilter.principal a = F ⊔ Order.PFilter.principal b := by
    apply closedOfPFilter_injective
    rw [closedOfPFilter_sup, closedOfPFilter_sup, closedOfPFilter_principal,
      closedOfPFilter_principal, closedOfPFilter_pfilterOfSet_of_isClosed Y.isClosed]
    exact (booleanConOfClosed_apply Y a b).mp h
  have hb : b ∈ F ⊔ Order.PFilter.principal a := by
    rw [hsup]
    exact (le_sup_right : Order.PFilter.principal b ≤ F ⊔ Order.PFilter.principal b)
      (Order.PFilter.mem_principal.mpr le_rfl)
  have ha : a ∈ F ⊔ Order.PFilter.principal b := by
    rw [← hsup]
    exact (le_sup_right : Order.PFilter.principal a ≤ F ⊔ Order.PFilter.principal a)
      (Order.PFilter.mem_principal.mpr le_rfl)
  obtain ⟨y₁, hy₁, hy₁ab⟩ := pfilter_mem_sup_principal_bool.mp hb
  obtain ⟨y₂, hy₂, hy₂ba⟩ := pfilter_mem_sup_principal_bool.mp ha
  refine ⟨y₁ ⊓ y₂, F.inf_mem hy₁ hy₂, le_antisymm ?_ ?_⟩
  · refine le_inf ?_ inf_le_right
    calc a ⊓ (y₁ ⊓ y₂) ≤ a ⊓ y₁ := inf_le_inf_left a inf_le_left
      _ = y₁ ⊓ a := inf_comm a y₁
      _ ≤ b := hy₁ab
  · refine le_inf ?_ inf_le_right
    calc b ⊓ (y₁ ⊓ y₂) ≤ b ⊓ y₂ := inf_le_inf_left b inf_le_right
      _ = y₂ ⊓ b := inf_comm b y₂
      _ ≤ a := hy₂ba

/-- Two-way equalizer characterization of `booleanConOfClosed Y`. -/
theorem booleanConOfClosed_iff_exists_mem_pfilterOfSet_inf_eq
    {Y : TopologicalSpace.Closeds (StoneSpectrum A)} {a b : A} :
    booleanConOfClosed Y a b ↔
      ∃ x ∈ pfilterOfSet (Y : Set (StoneSpectrum A)), a ⊓ x = b ⊓ x := by
  refine ⟨exists_mem_pfilterOfSet_inf_eq_of_booleanConOfClosed, fun ⟨x, hx, hax⟩ ↦ ?_⟩
  rw [booleanConOfClosed_apply]
  have hYx : (Y : Set (StoneSpectrum A)) ⊆ StoneSpectrum.basicSet x := hx
  calc
    (Y : Set (StoneSpectrum A)) ∩ StoneSpectrum.basicSet a =
        ((Y : Set (StoneSpectrum A)) ∩ StoneSpectrum.basicSet x) ∩ StoneSpectrum.basicSet a := by
          rw [Set.inter_eq_left.mpr hYx]
    _ = (Y : Set (StoneSpectrum A)) ∩ StoneSpectrum.basicSet (a ⊓ x) := by
          rw [StoneSpectrum.basicSet_inf, Set.inter_assoc,
            Set.inter_comm (StoneSpectrum.basicSet x) (StoneSpectrum.basicSet a)]
    _ = (Y : Set (StoneSpectrum A)) ∩ StoneSpectrum.basicSet (b ⊓ x) := by rw [hax]
    _ = ((Y : Set (StoneSpectrum A)) ∩ StoneSpectrum.basicSet x) ∩ StoneSpectrum.basicSet b := by
          rw [StoneSpectrum.basicSet_inf, Set.inter_assoc,
            Set.inter_comm (StoneSpectrum.basicSet x) (StoneSpectrum.basicSet b)]
    _ = (Y : Set (StoneSpectrum A)) ∩ StoneSpectrum.basicSet b := by rw [Set.inter_eq_left.mpr hYx]

end ClosedSetCongruence

end BooleanCongruences

/-! ### Concrete nontrivial witness on `Bool × Bool` -/

section Witnesses

/-- Concrete witness of Boolean congruence duality and the equalizer property on `Bool × Bool`. -/
theorem booleanCon_singleton_witness_boolProd :
    let Y : TopologicalSpace.Closeds (StoneSpectrum (Bool × Bool)) := {boolProdFst}
    (⊥ : BooleanCon (Bool × Bool)) < booleanConOfClosed Y ∧
      booleanConOfClosed Y < ⊤ ∧
      booleanConOfClosed Y (true, true) (true, false) ∧
      ∃ x ∈ pfilterOfSet (Y : Set (StoneSpectrum (Bool × Bool))),
        ((true, true) : Bool × Bool) ⊓ x = (true, false) ⊓ x ∧
          ((true, true) : Bool × Bool) ≠ (true, false) := by
  let Y : TopologicalSpace.Closeds (StoneSpectrum (Bool × Bool)) := {boolProdFst}
  have hrel : booleanConOfClosed Y (true, true) (true, false) := by
    rw [booleanConOfClosed_apply]
    change ({boolProdFst} : Set _) ∩ StoneSpectrum.basicSet (true, true) =
      ({boolProdFst} : Set _) ∩ StoneSpectrum.basicSet (true, false)
    ext u
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff, StoneSpectrum.mem_basicSet]
    refine ⟨fun ⟨hu, _⟩ ↦ ⟨hu, hu ▸ Order.PFilter.mem_principal.mpr le_rfl⟩,
      fun ⟨hu, _⟩ ↦ ⟨hu, hu ▸ Order.PFilter.mem_principal.mpr (by decide)⟩⟩
  refine ⟨?_, ?_, hrel, ?_⟩
  · refine lt_of_le_of_ne (bot_le : (⊥ : BooleanCon (Bool × Bool)) ≤ booleanConOfClosed Y)
      fun h ↦ ?_
    have heq : ((true, true) : Bool × Bool) = (true, false) := by
      rw [← BooleanCon.bot_apply, h]; exact hrel
    exact Bool.false_ne_true (congrArg Prod.snd heq).symm
  · refine lt_of_le_of_ne (le_top : booleanConOfClosed Y ≤ ⊤) fun h ↦ ?_
    have htf : booleanConOfClosed Y (true, false) (false, false) := by rw [h]; trivial
    have hmem : boolProdFst ∈
        (Y : Set (StoneSpectrum (Bool × Bool))) ∩ StoneSpectrum.basicSet (false, false) := by
      rw [← (booleanConOfClosed_apply Y (true, false) (false, false)).mp htf]
      exact ⟨rfl, Order.PFilter.mem_principal.mpr le_rfl⟩
    exact boolProdFst.bot_notMem hmem.2
  · obtain ⟨x, hx, hax⟩ := exists_mem_pfilterOfSet_inf_eq_of_booleanConOfClosed hrel
    exact ⟨x, hx, hax, by decide⟩

end Witnesses

end Papers.arxiv_2404_13480
