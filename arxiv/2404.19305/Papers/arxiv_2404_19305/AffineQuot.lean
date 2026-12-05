module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heinz-Jürgen Schmidt, "Species of structure
   and physical dimensions", arXiv:2404.19305 (v1), https://arxiv.org/abs/2404.19305v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Torsor.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.Quotient.Defs
import Mathlib.Algebra.Module.Submodule.LinearMap
import Mathlib.Algebra.Torsor.Basic

/-!
# Affine Quotient Spaces and Universal Factorization

This module formalizes quotients `A / ~` of real affine spaces by linear subspaces `U ≤ V`,
their induced `AddTorsor (V ⧸ U)` structure, the canonical affine projection `affineQuotMk`, and
the universal factorization property `factorAffineQuot` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2404_19305.affineQuotSetoid` and
  `Papers.arxiv_2404_19305.affineQuotSetoid_rel`: equivalence relation `a ~ b ↔ b -ᵥ a ∈ U`.
* `Papers.arxiv_2404_19305.AffineQuot` and
  `Papers.arxiv_2404_19305.instAddTorsorAffineQuot`: quotient affine space `A / ~` over
  `V ⧸ U`.
* `Papers.arxiv_2404_19305.affineQuotMk` and
  `Papers.arxiv_2404_19305.affineQuot_inductionOn`: canonical affine projection and induction
  principle.
* `Papers.arxiv_2404_19305.factorAffineQuot`, `Papers.arxiv_2404_19305.factorAffineQuot_comp`,
  and `Papers.arxiv_2404_19305.factorAffineQuot_unique`: existence and uniqueness of affine
  factorization through `AffineQuot U A`.

## Source correspondence

* `SSPDRevision.tex` (`arXiv:2404.19305v1`), Section 3.2 `sec:BPT` (lines 707–716): quotient
  affine space `A / ~`, canonical projection `π`, and unique factorization `ψ = χ ∘ π`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_19305

universe u v w

/-- Equivalence relation `a ~ b ↔ b -ᵥ a ∈ U` on an affine space `A` induced by `U ≤ V`. -/
def affineQuotSetoid {V : Type u} {A : Type v} [AddCommGroup V] [Module ℝ V] [AddTorsor V A]
    (U : Submodule ℝ V) : Setoid A where
  r a b := b -ᵥ a ∈ U
  iseqv :=
    { refl := fun a ↦ by simp
      symm := fun {a b} h ↦ by rw [← neg_vsub_eq_vsub_rev]; exact U.neg_mem h
      trans := fun {a b c} hab hbc ↦ by
        rw [← vsub_add_vsub_cancel c b a]; exact U.add_mem hbc hab }

@[simp]
theorem affineQuotSetoid_rel {V : Type u} {A : Type v} [AddCommGroup V] [Module ℝ V]
    [AddTorsor V A] (U : Submodule ℝ V) {a b : A} :
    @HasEquiv.Equiv A (@instHasEquivOfSetoid A (affineQuotSetoid U)) a b ↔ b -ᵥ a ∈ U := by
  unfold affineQuotSetoid; rfl

/-- Quotient affine space `A / ~` with respect to a linear subspace `U ≤ V`. -/
structure AffineQuot {V : Type u} [AddCommGroup V] [Module ℝ V] (U : Submodule ℝ V)
    (A : Type v) [AddTorsor V A] : Type v where
  /-- Underlying equivalence class in `Quotient (affineQuotSetoid U)`. -/
  toQuot : Quotient (affineQuotSetoid (A := A) U)

section AffineQuotAPI

variable {V : Type u} {A : Type v} [AddCommGroup V] [Module ℝ V] [AddTorsor V A]

/-- Nonemptiness of `AffineQuot U A` whenever `A` is nonempty. -/
instance instNonemptyAffineQuot (U : Submodule ℝ V) [Nonempty A] : Nonempty (AffineQuot U A) :=
  ⟨⟨Quotient.mk (affineQuotSetoid U) (Classical.arbitrary A)⟩⟩

/-- Affine space (`AddTorsor`) structure on `AffineQuot U A` over `V ⧸ U`. -/
instance instAddTorsorAffineQuot (U : Submodule ℝ V) : AddTorsor (V ⧸ U) (AffineQuot U A) where
  vadd qv qa :=
    ⟨Quotient.liftOn₂ qv qa.toQuot (fun v a ↦ Quotient.mk (affineQuotSetoid U) (v +ᵥ a))
      (fun v₁ a₁ v₂ a₂ hv ha ↦ Quotient.sound <| by
        rw [affineQuotSetoid_rel] at ha ⊢
        have hv' : v₂ - v₁ ∈ U := by
          have heq : (Submodule.Quotient.mk v₁ : V ⧸ U) = Submodule.Quotient.mk v₂ :=
            Quotient.sound hv
          rw [← neg_sub, U.neg_mem_iff]; exact (Submodule.Quotient.eq U).mp heq
        have heq : (v₂ +ᵥ a₂) -ᵥ (v₁ +ᵥ a₁) = (v₂ - v₁) + (a₂ -ᵥ a₁) := by
          rw [vadd_vsub_assoc, vsub_vadd_eq_vsub_sub]; abel
        rw [heq]; exact U.add_mem hv' ha)⟩
  vsub qa₁ qa₂ :=
    Quotient.liftOn₂ qa₁.toQuot qa₂.toQuot (fun a₁ a₂ ↦ Submodule.Quotient.mk (a₁ -ᵥ a₂))
      (fun a₁ a₂ b₁ b₂ ha hb ↦ (Submodule.Quotient.eq U).mpr <| by
        rw [affineQuotSetoid_rel] at ha hb
        have heq : (a₁ -ᵥ a₂) - (b₁ -ᵥ b₂) = -(b₁ -ᵥ a₁) + (b₂ -ᵥ a₂) := by
          rw [← vsub_add_vsub_cancel a₁ b₁ a₂, ← vsub_add_vsub_cancel b₁ b₂ a₂,
            ← neg_vsub_eq_vsub_rev b₁ a₁]; abel
        rw [heq]; exact U.add_mem (U.neg_mem ha) hb)
  zero_vadd qa := by
    rcases qa with ⟨q⟩
    exact Quotient.inductionOn q fun a ↦
      congrArg AffineQuot.mk (congrArg (Quotient.mk (affineQuotSetoid U)) (zero_vadd V a))
  add_vadd qv₁ qv₂ qa := by
    rcases qa with ⟨q⟩
    refine Quotient.inductionOn qv₁ fun v₁ ↦ Quotient.inductionOn qv₂ fun v₂ ↦
      Quotient.inductionOn q fun a ↦
        congrArg AffineQuot.mk (congrArg (Quotient.mk (affineQuotSetoid U)) (add_vadd v₁ v₂ a))
  vsub_vadd' qa₁ qa₂ := by
    rcases qa₁ with ⟨q₁⟩; rcases qa₂ with ⟨q₂⟩
    exact Quotient.inductionOn q₁ fun a₁ ↦ Quotient.inductionOn q₂ fun a₂ ↦
      congrArg AffineQuot.mk (congrArg (Quotient.mk (affineQuotSetoid U)) (vsub_vadd a₁ a₂))
  vadd_vsub' qv qa := by
    rcases qa with ⟨q⟩
    exact Quotient.inductionOn qv fun v ↦ Quotient.inductionOn q fun a ↦
      congrArg Submodule.Quotient.mk (vadd_vsub v a)

end AffineQuotAPI

/-- Canonical affine projection `π : A →ᵃ[ℝ] AffineQuot U A`. -/
def affineQuotMk {V : Type u} [AddCommGroup V] [Module ℝ V] (U : Submodule ℝ V)
    (A : Type v) [AddTorsor V A] : A →ᵃ[ℝ] AffineQuot U A where
  toFun a := ⟨Quotient.mk (affineQuotSetoid U) a⟩
  linear := U.mkQ
  map_vadd' _ _ := rfl

section AffineQuotAPI

variable {V : Type u} {A : Type v} [AddCommGroup V] [Module ℝ V] [AddTorsor V A]

@[simp]
theorem affineQuotMk_linear (U : Submodule ℝ V) :
    (affineQuotMk U A).linear = U.mkQ := by
  unfold affineQuotMk; rfl

@[simp]
theorem affineQuotMk_eq_iff (U : Submodule ℝ V) {a₁ a₂ : A} :
    affineQuotMk U A a₁ = affineQuotMk U A a₂ ↔ a₂ -ᵥ a₁ ∈ U := by
  unfold affineQuotMk
  change (⟨Quotient.mk (affineQuotSetoid U) a₁⟩ : AffineQuot U A) = ⟨⟦a₂⟧⟩ ↔ _
  rw [AffineQuot.mk.injEq, Quotient.eq]; rfl

@[simp]
theorem affineQuotMk_vsub (U : Submodule ℝ V) {a₁ a₂ : A} :
    affineQuotMk U A a₁ -ᵥ affineQuotMk U A a₂ = Submodule.Quotient.mk (a₁ -ᵥ a₂) := by
  unfold affineQuotMk instAddTorsorAffineQuot; rfl

theorem affineQuotMk_vadd (U : Submodule ℝ V) {v : V} {a : A} :
    (Submodule.Quotient.mk v : V ⧸ U) +ᵥ affineQuotMk U A a = affineQuotMk U A (v +ᵥ a) := by
  unfold affineQuotMk instAddTorsorAffineQuot; rfl

/-- Induction principle for `AffineQuot U A` along `affineQuotMk U A`. -/
theorem affineQuot_inductionOn {U : Submodule ℝ V} {motive : AffineQuot U A → Prop}
    (q : AffineQuot U A) (h : ∀ a : A, motive (affineQuotMk U A a)) : motive q := by
  rcases q with ⟨x⟩; exact Quotient.inductionOn x fun a ↦ h a

/-- Universal property of `AffineQuot U A`: an affine map `ψ : A →ᵃ[ℝ] B` constant on
`~`-equivalence classes factors uniquely through `affineQuotMk U A`. -/
def factorAffineQuot {W : Type*} {B : Type w} [AddCommGroup W] [Module ℝ W] [AddTorsor W B]
    [Nonempty A] {U : Submodule ℝ V} (ψ : A →ᵃ[ℝ] B)
    (hψ : ∀ a₁ a₂ : A, a₂ -ᵥ a₁ ∈ U → ψ a₁ = ψ a₂) : AffineQuot U A →ᵃ[ℝ] B where
  toFun q := Quotient.liftOn q.toQuot ψ (fun a b hab ↦ hψ a b hab)
  linear := U.liftQ ψ.linear fun u hu ↦ by
    let a : A := Classical.arbitrary A
    have hconst := hψ a (u +ᵥ a) (by simpa using hu)
    rw [ψ.map_vadd] at hconst
    exact vadd_right_cancel (ψ a) (hconst.symm.trans (zero_vadd W (ψ a)).symm)
  map_vadd' q v := by
    induction q using affineQuot_inductionOn with | h a =>
    induction v using Quotient.inductionOn with | _ w => exact ψ.map_vadd a w

@[simp]
theorem factorAffineQuot_apply {W : Type*} {B : Type w} [AddCommGroup W] [Module ℝ W]
    [AddTorsor W B] [Nonempty A] {U : Submodule ℝ V} (ψ : A →ᵃ[ℝ] B)
    (hψ : ∀ a₁ a₂ : A, a₂ -ᵥ a₁ ∈ U → ψ a₁ = ψ a₂) (a : A) :
    factorAffineQuot ψ hψ (affineQuotMk U A a) = ψ a := by
  unfold factorAffineQuot affineQuotMk; rfl

@[simp]
theorem factorAffineQuot_comp {W : Type*} {B : Type w} [AddCommGroup W] [Module ℝ W]
    [AddTorsor W B] [Nonempty A] {U : Submodule ℝ V} (ψ : A →ᵃ[ℝ] B)
    (hψ : ∀ a₁ a₂ : A, a₂ -ᵥ a₁ ∈ U → ψ a₁ = ψ a₂) :
    (factorAffineQuot ψ hψ).comp (affineQuotMk U A) = ψ :=
  AffineMap.ext fun _ ↦ factorAffineQuot_apply ψ hψ _

/-- Uniqueness of the affine factorization `ψ = χ ∘ π`. -/
theorem factorAffineQuot_unique {W : Type*} {B : Type w} [AddCommGroup W] [Module ℝ W]
    [AddTorsor W B] [Nonempty A] {U : Submodule ℝ V} (ψ : A →ᵃ[ℝ] B)
    (hψ : ∀ a₁ a₂ : A, a₂ -ᵥ a₁ ∈ U → ψ a₁ = ψ a₂) {χ : AffineQuot U A →ᵃ[ℝ] B}
    (hχ : χ.comp (affineQuotMk U A) = ψ) : χ = factorAffineQuot ψ hψ := by
  refine AffineMap.ext fun q ↦ ?_
  induction q using affineQuot_inductionOn with | h a =>
  simpa using AffineMap.congr_fun hχ a

end AffineQuotAPI

end Papers.arxiv_2404_19305
