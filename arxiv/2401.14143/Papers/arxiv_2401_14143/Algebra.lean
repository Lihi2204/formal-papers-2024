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

public import PaperLib.Algebra.Quandle.Symmetric.Basic
public import PaperLib.Algebra.Quandle.Symmetric.Constructions
public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Algebra.RingQuot

import Mathlib.GroupTheory.Perm.Fin

/-!
# Symmetric Rack Algebra and Symmetric Quandle Algebra

This module formalizes the symmetric rack algebra `ℤ(X, ρ_X)`, the symmetric quandle algebra,
their universal properties, the canonical augmentation `ε : ℤ(X, ρ_X) →ₐ[ℤ] ℤ`, trivial module
wrappers, and `ZMod 4` representations witnessing generator non-degeneracy, following Section 6 of
Karmakar--Saraf--Singh (`arXiv:2401.14143v1`). We use Mathlib's left-acting convention `y ◃ x`
for `x * y` and `y ◃⁻¹ x` for `x *⁻¹ y`, keeping subscript order `(x, y)` on `ϕ_{x,y}`, `ψ_{x,y}`.

## Main declarations

* `SymRackAlgGen`, `SymRackAlgRel`, `SymRackAlgebra`: generators, defining relations (A1)--(A9),
  and the symmetric rack algebra `ℤ(X, ρ_X)` as a `RingQuot` of `FreeAlgebra ℤ (SymRackAlgGen X)`.
* `SymRackAlgebra.phi`, `SymRackAlgebra.phiInv`, `SymRackAlgebra.psi`, `SymRackAlgebra.eta`,
  `SymRackAlgebra.liftAlgHom`, `SymRackAlgebra.liftRingHom`, `SymRackAlgebra.liftOfPhiPsiEta`,
  `SymRackAlgebra.algHom_ext`, `SymRackAlgebra.ringHom_ext`: generator API and universal properties.
* `SymQuandleAlgRel`, `SymQuandleAlgebra`, `SymRackAlgebra.toSymQuandleAlgebra`,
  `SymQuandleAlgebra.liftAlgHom`, `SymQuandleAlgebra.liftRingHom`,
  `SymQuandleAlgebra.liftOfPhiPsiEta`: symmetric quandle algebra with relation (A10), canonical
  quotient map, and universal properties.
* `AugTrivialMod`, `SymRackAlgebra.aug`, `SymQuandleAlgebra.aug`, `SymRackAlgebra.TrivialMod`,
  `SymQuandleAlgebra.TrivialMod`: canonical augmentations and trivial left/right module wrappers.
* `SymRackAlgebra.zmodFourRep`, `SymQuandleAlgebra.zmodFourRep`,
  `SymQuandleAlgebra.psi_ne_zero`, `SymQuandleAlgebra.phi_ne_one`,
  `SymQuandleAlgebra.exists_nonInvolutory_psi_ne_zero_and_phi_ne_one`: `ZMod 4` representations
  establishing generator non-degeneracy across all symmetric racks and symmetric quandles.

## Source correspondence

* `2024Jan25gencohomsymmetricracks.tex` (`arXiv:2401.14143v1`):
  - Section 6, Definition `\label{axiom}` (`lines 768--782`): `SymRackAlgGen`, `SymRackAlgRel`,
    `SymRackAlgebra`, `SymRackAlgebra.phi`, `SymRackAlgebra.phiInv`, `SymRackAlgebra.psi`,
    `SymRackAlgebra.eta`, and relation lemmas.
  - Section 6, Definition `\label{Qaxiom}` (`lines 784--790`): `SymQuandleAlgRel`,
    `SymQuandleAlgebra`, `SymRackAlgebra.toSymQuandleAlgebra`.
  - Section 6, Remark (`lines 1065--1068`): `SymRackAlgebra.aug`, `SymQuandleAlgebra.aug`,
    `SymRackAlgebra.TrivialMod`, `SymQuandleAlgebra.TrivialMod`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_14143

open Quandle
open scoped Quandles

universe u v

/-! ### Generators and Symmetric Rack Algebra -/

/-- Generators of the symmetric rack algebra and symmetric quandle algebra over `X`:
`phi x y` (`ϕ_{x,y}`), `phiInv x y` (`ϕ_{x,y}^{-1}`), `psi x y` (`ψ_{x,y}`), `eta x` (`η_x`). -/
inductive SymRackAlgGen (X : Type u) : Type u
  | phi (x y : X) | phiInv (x y : X) | psi (x y : X) | eta (x : X)

/-- Defining relations (A1)--(A9) of the symmetric rack algebra `ℤ(X, ρ_X)` in
`FreeAlgebra ℤ (SymRackAlgGen X)`, written in the left-acting convention `y ◃ x` for `x * y`. -/
inductive SymRackAlgRel (X : Type u) [SymmetricRack X] :
    FreeAlgebra ℤ (SymRackAlgGen X) → FreeAlgebra ℤ (SymRackAlgGen X) → Prop
  | a1_left (x y : X) :
      SymRackAlgRel X (FreeAlgebra.ι ℤ (.phi x y) * FreeAlgebra.ι ℤ (.phiInv x y)) 1
  | a1_right (x y : X) :
      SymRackAlgRel X (FreeAlgebra.ι ℤ (.phiInv x y) * FreeAlgebra.ι ℤ (.phi x y)) 1
  | a2 (x y z : X) : SymRackAlgRel X
      (FreeAlgebra.ι ℤ (.phi (y ◃ x) z) * FreeAlgebra.ι ℤ (.phi x y))
      (FreeAlgebra.ι ℤ (.phi (z ◃ x) (z ◃ y)) * FreeAlgebra.ι ℤ (.phi x z))
  | a3 (x y z : X) : SymRackAlgRel X
      (FreeAlgebra.ι ℤ (.phi (y ◃ x) z) * FreeAlgebra.ι ℤ (.psi x y))
      (FreeAlgebra.ι ℤ (.psi (z ◃ x) (z ◃ y)) * FreeAlgebra.ι ℤ (.phi y z))
  | a4 (x : X) : SymRackAlgRel X
      (FreeAlgebra.ι ℤ (.eta (SymmetricRack.symm x)) * FreeAlgebra.ι ℤ (.eta x)) 1
  | a5 (x y : X) : SymRackAlgRel X
      (FreeAlgebra.ι ℤ (.phi (SymmetricRack.symm x) y) * FreeAlgebra.ι ℤ (.eta x))
      (FreeAlgebra.ι ℤ (.eta (y ◃ x)) * FreeAlgebra.ι ℤ (.phi x y))
  | a6 (x y : X) : SymRackAlgRel X
      (FreeAlgebra.ι ℤ (.psi (SymmetricRack.symm x) y))
      (FreeAlgebra.ι ℤ (.eta (y ◃ x)) * FreeAlgebra.ι ℤ (.psi x y))
  | a7 (x y : X) : SymRackAlgRel X
      (FreeAlgebra.ι ℤ (.phi (SymmetricRack.symm y ◃ x) y) *
        FreeAlgebra.ι ℤ (.phi x (SymmetricRack.symm y))) 1
  | a8 (x y z : X) : SymRackAlgRel X (FreeAlgebra.ι ℤ (.psi (y ◃ x) z))
      (FreeAlgebra.ι ℤ (.phi (z ◃ x) (z ◃ y)) * FreeAlgebra.ι ℤ (.psi x z) +
        FreeAlgebra.ι ℤ (.psi (z ◃ x) (z ◃ y)) * FreeAlgebra.ι ℤ (.psi y z))
  | a9 (x y : X) : SymRackAlgRel X
      (FreeAlgebra.ι ℤ (.phi (SymmetricRack.symm y ◃ x) y) *
        FreeAlgebra.ι ℤ (.psi x (SymmetricRack.symm y)) * FreeAlgebra.ι ℤ (.eta y))
      (-FreeAlgebra.ι ℤ (.psi (SymmetricRack.symm y ◃ x) y))

/-- The **symmetric rack algebra** `ℤ(X, ρ_X)` of a symmetric rack `X`: the associative unital
`ℤ`-algebra generated by `SymRackAlgGen X` subject to relations (A1)--(A9). -/
def SymRackAlgebra (X : Type u) [SymmetricRack X] : Type u := RingQuot (SymRackAlgRel X)

namespace SymRackAlgebra

section Basic
variable {X : Type u} [SymmetricRack X]

/-- Ring structure on `SymRackAlgebra X` inherited from `RingQuot`. -/
instance instRing : Ring (SymRackAlgebra X) := inferInstanceAs (Ring (RingQuot _))
/-- `ℤ`-algebra structure on `SymRackAlgebra X` inherited from `RingQuot`. -/
instance instAlgebra : Algebra ℤ (SymRackAlgebra X) := inferInstanceAs (Algebra ℤ (RingQuot _))
/-- Canonical `ℤ`-algebra quotient map `FreeAlgebra ℤ (SymRackAlgGen X) →ₐ[ℤ] SymRackAlgebra X`. -/
def mkAlgHom : FreeAlgebra ℤ (SymRackAlgGen X) →ₐ[ℤ] SymRackAlgebra X :=
  RingQuot.mkAlgHom ℤ (SymRackAlgRel X)
theorem mkAlgHom_surjective : Function.Surjective (mkAlgHom (X := X)) :=
  RingQuot.mkAlgHom_surjective ℤ (SymRackAlgRel X)
private theorem mkAlgHom_rel {a b : FreeAlgebra ℤ (SymRackAlgGen X)}
    (h : SymRackAlgRel X a b) : mkAlgHom a = mkAlgHom b := RingQuot.mkAlgHom_rel ℤ h

/-- Canonical generator `ϕ_{x,y}` in `SymRackAlgebra X`. -/
def phi (x y : X) : SymRackAlgebra X := mkAlgHom (FreeAlgebra.ι ℤ (.phi x y))
/-- Canonical inverse generator `ϕ_{x,y}^{-1}` in `SymRackAlgebra X`. -/
def phiInv (x y : X) : SymRackAlgebra X := mkAlgHom (FreeAlgebra.ι ℤ (.phiInv x y))
/-- Canonical generator `ψ_{x,y}` in `SymRackAlgebra X`. -/
def psi (x y : X) : SymRackAlgebra X := mkAlgHom (FreeAlgebra.ι ℤ (.psi x y))
/-- Canonical involution generator `η_x` in `SymRackAlgebra X`. -/
def eta (x : X) : SymRackAlgebra X := mkAlgHom (FreeAlgebra.ι ℤ (.eta x))

@[simp] theorem phi_mul_phiInv (x y : X) : phi x y * phiInv x y = 1 := by
  simpa only [phi, phiInv, ← map_mul, map_one] using mkAlgHom_rel (.a1_left x y)
@[simp] theorem phiInv_mul_phi (x y : X) : phiInv x y * phi x y = 1 := by
  simpa only [phi, phiInv, ← map_mul, map_one] using mkAlgHom_rel (.a1_right x y)
theorem phi_act_mul_phi (x y z : X) :
    phi (y ◃ x) z * phi x y = phi (z ◃ x) (z ◃ y) * phi x z := by
  simpa only [phi, ← map_mul] using mkAlgHom_rel (.a2 x y z)
theorem phi_act_mul_psi (x y z : X) :
    phi (y ◃ x) z * psi x y = psi (z ◃ x) (z ◃ y) * phi y z := by
  simpa only [phi, psi, ← map_mul] using mkAlgHom_rel (.a3 x y z)
@[simp] theorem eta_symm_mul_eta (x : X) : eta (SymmetricRack.symm x) * eta x = 1 := by
  simpa only [eta, ← map_mul, map_one] using mkAlgHom_rel (.a4 x)
@[simp] theorem eta_mul_eta_symm (x : X) : eta x * eta (SymmetricRack.symm x) = 1 := by
  simpa only [SymmetricRack.symm_symm] using eta_symm_mul_eta (SymmetricRack.symm x)
theorem phi_symm_mul_eta (x y : X) :
    phi (SymmetricRack.symm x) y * eta x = eta (y ◃ x) * phi x y := by
  simpa only [phi, eta, ← map_mul] using mkAlgHom_rel (.a5 x y)
theorem psi_symm (x y : X) : psi (SymmetricRack.symm x) y = eta (y ◃ x) * psi x y := by
  simpa only [psi, eta, ← map_mul] using mkAlgHom_rel (.a6 x y)
theorem phi_symm_act_mul_phi_symm (x y : X) :
    phi (SymmetricRack.symm y ◃ x) y * phi x (SymmetricRack.symm y) = 1 := by
  simpa only [phi, ← map_mul, map_one] using mkAlgHom_rel (.a7 x y)
theorem psi_act (x y z : X) :
    psi (y ◃ x) z = phi (z ◃ x) (z ◃ y) * psi x z + psi (z ◃ x) (z ◃ y) * psi y z := by
  simpa only [phi, psi, ← map_mul, ← map_add] using mkAlgHom_rel (.a8 x y z)
theorem phi_symm_act_mul_psi_symm_mul_eta (x y : X) :
    phi (SymmetricRack.symm y ◃ x) y * psi x (SymmetricRack.symm y) * eta y =
      -psi (SymmetricRack.symm y ◃ x) y := by
  simpa only [phi, psi, eta, ← map_mul, ← map_neg] using mkAlgHom_rel (.a9 x y)
@[simp] theorem phi_mul_phi_symm (x y : X) :
    phi (y ◃ x) (SymmetricRack.symm y) * phi x y = 1 := by
  simpa only [SymmetricRack.symm_symm] using phi_symm_act_mul_phi_symm x (SymmetricRack.symm y)

/-- Explicit formula for the inverse generator: `ϕ_{x,y}^{-1} = ϕ_{y ◃ x, ρ(y)}`. -/
theorem phiInv_eq_phi_symm (x y : X) : phiInv x y = phi (y ◃ x) (SymmetricRack.symm y) := by
  calc phiInv x y = phi (y ◃ x) (SymmetricRack.symm y) * phi x y * phiInv x y := by
        rw [phi_mul_phi_symm, one_mul]
    _ = phi (y ◃ x) (SymmetricRack.symm y) := by rw [mul_assoc, phi_mul_phiInv, mul_one]

@[simp] theorem phi_mul_phi_act_symm (x y : X) :
    phi x y * phi (y ◃ x) (SymmetricRack.symm y) = 1 := by rw [← phiInv_eq_phi_symm, phi_mul_phiInv]
theorem phi_isUnit (x y : X) : IsUnit (phi x y) :=
  ⟨⟨phi x y, phiInv x y, phi_mul_phiInv x y, phiInv_mul_phi x y⟩, rfl⟩
theorem eta_isUnit (x : X) : IsUnit (eta x) :=
  ⟨⟨eta x, eta (SymmetricRack.symm x), eta_mul_eta_symm x, eta_symm_mul_eta x⟩, rfl⟩
end Basic

section UniversalProperty
variable {X : Type u} [SymmetricRack X]

/-- Two `ℤ`-algebra homomorphisms out of `SymRackAlgebra X` coincide iff they agree on all
generators `phi`, `phiInv`, `psi`, and `eta`. -/
@[ext] theorem algHom_ext {R : Type v} [Semiring R] [Algebra ℤ R] {f g : SymRackAlgebra X →ₐ[ℤ] R}
    (hphi : ∀ x y, f (phi x y) = g (phi x y)) (hphiInv : ∀ x y, f (phiInv x y) = g (phiInv x y))
    (hpsi : ∀ x y, f (psi x y) = g (psi x y)) (heta : ∀ x, f (eta x) = g (eta x)) : f = g := by
  apply RingQuot.ringQuot_ext' (S := ℤ) (s := SymRackAlgRel X); apply FreeAlgebra.hom_ext
  funext gen; cases gen with
  | phi x y => exact hphi x y | phiInv x y => exact hphiInv x y
  | psi x y => exact hpsi x y | eta x => exact heta x

/-- Two ring homomorphisms out of `SymRackAlgebra X` coincide iff they agree on all generators
`phi`, `phiInv`, `psi`, and `eta`. -/
@[ext] theorem ringHom_ext {R : Type v} [Ring R] {f g : SymRackAlgebra X →+* R}
    (hphi : ∀ x y, f (phi x y) = g (phi x y)) (hphiInv : ∀ x y, f (phiInv x y) = g (phiInv x y))
    (hpsi : ∀ x y, f (psi x y) = g (psi x y)) (heta : ∀ x, f (eta x) = g (eta x)) : f = g := by
  have h : f.toIntAlgHom = g.toIntAlgHom := algHom_ext hphi hphiInv hpsi heta
  exact RingHom.ext fun r ↦ AlgHom.congr_fun h r

/-- Evaluates a generator assignment `(p, pInv, q, e)` on `SymRackAlgGen X`. -/
def genEval {R : Type v} (p pInv q : X → X → R) (e : X → R) : SymRackAlgGen X → R
  | .phi x y => p x y | .phiInv x y => pInv x y | .psi x y => q x y | .eta x => e x

/-- Relation-compatibility lemma for `FreeAlgebra.lift` out of `FreeAlgebra ℤ (SymRackAlgGen X)`. -/
theorem freeLift_respects_rack {R : Type v} [Ring R] [Algebra ℤ R] (p pInv q : X → X → R)
    (e : X → R) (h1l : ∀ x y, p x y * pInv x y = 1) (h1r : ∀ x y, pInv x y * p x y = 1)
    (h2 : ∀ x y z, p (y ◃ x) z * p x y = p (z ◃ x) (z ◃ y) * p x z)
    (h3 : ∀ x y z, p (y ◃ x) z * q x y = q (z ◃ x) (z ◃ y) * p y z)
    (h4 : ∀ x, e (SymmetricRack.symm x) * e x = 1)
    (h5 : ∀ x y, p (SymmetricRack.symm x) y * e x = e (y ◃ x) * p x y)
    (h6 : ∀ x y, q (SymmetricRack.symm x) y = e (y ◃ x) * q x y)
    (h7 : ∀ x y, p (SymmetricRack.symm y ◃ x) y * p x (SymmetricRack.symm y) = 1)
    (h8 : ∀ x y z, q (y ◃ x) z = p (z ◃ x) (z ◃ y) * q x z + q (z ◃ x) (z ◃ y) * q y z)
    (h9 : ∀ x y, p (SymmetricRack.symm y ◃ x) y * q x (SymmetricRack.symm y) * e y =
      -q (SymmetricRack.symm y ◃ x) y)
    {a b : FreeAlgebra ℤ (SymRackAlgGen X)} (hab : SymRackAlgRel X a b) :
    FreeAlgebra.lift ℤ (genEval p pInv q e) a = FreeAlgebra.lift ℤ (genEval p pInv q e) b := by
  cases hab with
  | a1_left x y => simp only [map_mul, map_one, FreeAlgebra.lift_ι_apply, genEval]; exact h1l x y
  | a1_right x y => simp only [map_mul, map_one, FreeAlgebra.lift_ι_apply, genEval]; exact h1r x y
  | a2 x y z => simp only [map_mul, FreeAlgebra.lift_ι_apply, genEval]; exact h2 x y z
  | a3 x y z => simp only [map_mul, FreeAlgebra.lift_ι_apply, genEval]; exact h3 x y z
  | a4 x => simp only [map_mul, map_one, FreeAlgebra.lift_ι_apply, genEval]; exact h4 x
  | a5 x y => simp only [map_mul, FreeAlgebra.lift_ι_apply, genEval]; exact h5 x y
  | a6 x y => simp only [map_mul, FreeAlgebra.lift_ι_apply, genEval]; exact h6 x y
  | a7 x y => simp only [map_mul, map_one, FreeAlgebra.lift_ι_apply, genEval]; exact h7 x y
  | a8 x y z => simp only [map_mul, map_add, FreeAlgebra.lift_ι_apply, genEval]; exact h8 x y z
  | a9 x y => simp only [map_mul, map_neg, FreeAlgebra.lift_ι_apply, genEval]; exact h9 x y

section LiftAlgAndRing
variable {R : Type v} [Ring R] (p pInv q : X → X → R) (e : X → R)
  (h1l : ∀ x y, p x y * pInv x y = 1) (h1r : ∀ x y, pInv x y * p x y = 1)
  (h2 : ∀ x y z, p (y ◃ x) z * p x y = p (z ◃ x) (z ◃ y) * p x z)
  (h3 : ∀ x y z, p (y ◃ x) z * q x y = q (z ◃ x) (z ◃ y) * p y z)
  (h4 : ∀ x, e (SymmetricRack.symm x) * e x = 1)
  (h5 : ∀ x y, p (SymmetricRack.symm x) y * e x = e (y ◃ x) * p x y)
  (h6 : ∀ x y, q (SymmetricRack.symm x) y = e (y ◃ x) * q x y)
  (h7 : ∀ x y, p (SymmetricRack.symm y ◃ x) y * p x (SymmetricRack.symm y) = 1)
  (h8 : ∀ x y z, q (y ◃ x) z = p (z ◃ x) (z ◃ y) * q x z + q (z ◃ x) (z ◃ y) * q y z)
  (h9 : ∀ x y, p (SymmetricRack.symm y ◃ x) y * q x (SymmetricRack.symm y) * e y =
    -q (SymmetricRack.symm y ◃ x) y)
include h1l h1r h2 h3 h4 h5 h6 h7 h8 h9

/-- Universal property of `SymRackAlgebra X` as a `ℤ`-algebra. -/
def liftAlgHom [Algebra ℤ R] : SymRackAlgebra X →ₐ[ℤ] R :=
  RingQuot.liftAlgHom ℤ (s := SymRackAlgRel X) ⟨FreeAlgebra.lift ℤ (genEval p pInv q e),
    fun _ _ hab ↦ freeLift_respects_rack p pInv q e h1l h1r h2 h3 h4 h5 h6 h7 h8 h9 hab⟩
@[simp] theorem liftAlgHom_phi [Algebra ℤ R] (x y : X) :
    liftAlgHom p pInv q e h1l h1r h2 h3 h4 h5 h6 h7 h8 h9 (phi x y) = p x y :=
  (RingQuot.liftAlgHom_mkAlgHom_apply ℤ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)
@[simp] theorem liftAlgHom_phiInv [Algebra ℤ R] (x y : X) :
    liftAlgHom p pInv q e h1l h1r h2 h3 h4 h5 h6 h7 h8 h9 (phiInv x y) = pInv x y :=
  (RingQuot.liftAlgHom_mkAlgHom_apply ℤ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)
@[simp] theorem liftAlgHom_psi [Algebra ℤ R] (x y : X) :
    liftAlgHom p pInv q e h1l h1r h2 h3 h4 h5 h6 h7 h8 h9 (psi x y) = q x y :=
  (RingQuot.liftAlgHom_mkAlgHom_apply ℤ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)
@[simp] theorem liftAlgHom_eta [Algebra ℤ R] (x : X) :
    liftAlgHom p pInv q e h1l h1r h2 h3 h4 h5 h6 h7 h8 h9 (eta x) = e x :=
  (RingQuot.liftAlgHom_mkAlgHom_apply ℤ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

/-- Universal property of `SymRackAlgebra X` as a ring (into any ring `R`). -/
def liftRingHom : SymRackAlgebra X →+* R :=
  (liftAlgHom p pInv q e h1l h1r h2 h3 h4 h5 h6 h7 h8 h9).toRingHom
@[simp] theorem liftRingHom_phi (x y : X) :
    liftRingHom p pInv q e h1l h1r h2 h3 h4 h5 h6 h7 h8 h9 (phi x y) = p x y :=
  liftAlgHom_phi _ _ _ _ _ _ _ _ _ _ _ _ _ _ x y
@[simp] theorem liftRingHom_phiInv (x y : X) :
    liftRingHom p pInv q e h1l h1r h2 h3 h4 h5 h6 h7 h8 h9 (phiInv x y) = pInv x y :=
  liftAlgHom_phiInv _ _ _ _ _ _ _ _ _ _ _ _ _ _ x y
@[simp] theorem liftRingHom_psi (x y : X) :
    liftRingHom p pInv q e h1l h1r h2 h3 h4 h5 h6 h7 h8 h9 (psi x y) = q x y :=
  liftAlgHom_psi _ _ _ _ _ _ _ _ _ _ _ _ _ _ x y
@[simp] theorem liftRingHom_eta (x : X) :
    liftRingHom p pInv q e h1l h1r h2 h3 h4 h5 h6 h7 h8 h9 (eta x) = e x :=
  liftAlgHom_eta _ _ _ _ _ _ _ _ _ _ _ _ _ _ x
end LiftAlgAndRing

section LiftPhiPsiEta
variable {R : Type v} [Ring R] [Algebra ℤ R] (p q : X → X → R) (e : X → R)
  (h2 : ∀ x y z, p (y ◃ x) z * p x y = p (z ◃ x) (z ◃ y) * p x z)
  (h3 : ∀ x y z, p (y ◃ x) z * q x y = q (z ◃ x) (z ◃ y) * p y z)
  (h4 : ∀ x, e (SymmetricRack.symm x) * e x = 1)
  (h5 : ∀ x y, p (SymmetricRack.symm x) y * e x = e (y ◃ x) * p x y)
  (h6 : ∀ x y, q (SymmetricRack.symm x) y = e (y ◃ x) * q x y)
  (h7 : ∀ x y, p (SymmetricRack.symm y ◃ x) y * p x (SymmetricRack.symm y) = 1)
  (h8 : ∀ x y z, q (y ◃ x) z = p (z ◃ x) (z ◃ y) * q x z + q (z ◃ x) (z ◃ y) * q y z)
  (h9 : ∀ x y, p (SymmetricRack.symm y ◃ x) y * q x (SymmetricRack.symm y) * e y =
    -q (SymmetricRack.symm y ◃ x) y)
include h2 h3 h4 h5 h6 h7 h8 h9

/-- Ergonomic `ℤ`-algebra universal property deriving `pInv x y := p (y ◃ x) (symm y)` from (A7). -/
def liftOfPhiPsiEta : SymRackAlgebra X →ₐ[ℤ] R :=
  liftAlgHom p (fun x y ↦ p (y ◃ x) (SymmetricRack.symm y)) q e
    (fun x y ↦ by
      simpa only [SymmetricRack.symm_act_eq_invAct, Rack.invAct_act_eq] using h7 (y ◃ x) y)
    (fun x y ↦ by simpa only [SymmetricRack.symm_symm] using h7 x (SymmetricRack.symm y))
    h2 h3 h4 h5 h6 h7 h8 h9
@[simp] theorem liftOfPhiPsiEta_phi (x y : X) :
    liftOfPhiPsiEta p q e h2 h3 h4 h5 h6 h7 h8 h9 (phi x y) = p x y :=
  liftAlgHom_phi _ _ _ _ _ _ _ _ _ _ _ _ _ _ x y
@[simp] theorem liftOfPhiPsiEta_phiInv (x y : X) :
    liftOfPhiPsiEta p q e h2 h3 h4 h5 h6 h7 h8 h9 (phiInv x y) = p (y ◃ x) (SymmetricRack.symm y) :=
  liftAlgHom_phiInv _ _ _ _ _ _ _ _ _ _ _ _ _ _ x y
@[simp] theorem liftOfPhiPsiEta_psi (x y : X) :
    liftOfPhiPsiEta p q e h2 h3 h4 h5 h6 h7 h8 h9 (psi x y) = q x y :=
  liftAlgHom_psi _ _ _ _ _ _ _ _ _ _ _ _ _ _ x y
@[simp] theorem liftOfPhiPsiEta_eta (x : X) :
    liftOfPhiPsiEta p q e h2 h3 h4 h5 h6 h7 h8 h9 (eta x) = e x :=
  liftAlgHom_eta _ _ _ _ _ _ _ _ _ _ _ _ _ _ x
end LiftPhiPsiEta
end UniversalProperty
end SymRackAlgebra

/-! ### Symmetric Quandle Algebra -/

/-- Defining relations (A1)--(A10) of the symmetric quandle algebra of a symmetric quandle `X`,
extending `SymRackAlgRel X` by relation (A10): `ϕ_{x,x} + ψ_{x,x} = 1`. -/
inductive SymQuandleAlgRel (X : Type u) [SymmetricQuandle X] :
    FreeAlgebra ℤ (SymRackAlgGen X) → FreeAlgebra ℤ (SymRackAlgGen X) → Prop
  | ofRack {a b : FreeAlgebra ℤ (SymRackAlgGen X)} : SymRackAlgRel X a b → SymQuandleAlgRel X a b
  | a10 (x : X) : SymQuandleAlgRel X (FreeAlgebra.ι ℤ (.phi x x) + FreeAlgebra.ι ℤ (.psi x x)) 1

/-- The **symmetric quandle algebra** of a symmetric quandle `X`: the quotient of
`FreeAlgebra ℤ (SymRackAlgGen X)` by relations (A1)--(A10). -/
def SymQuandleAlgebra (X : Type u) [SymmetricQuandle X] : Type u := RingQuot (SymQuandleAlgRel X)

namespace SymQuandleAlgebra
section Basic
variable {X : Type u} [SymmetricQuandle X]

/-- Ring structure on `SymQuandleAlgebra X` inherited from `RingQuot`. -/
instance instRing : Ring (SymQuandleAlgebra X) := inferInstanceAs (Ring (RingQuot _))
/-- `ℤ`-algebra structure on `SymQuandleAlgebra X` inherited from `RingQuot`. -/
instance instAlgebra : Algebra ℤ (SymQuandleAlgebra X) := inferInstanceAs (Algebra ℤ (RingQuot _))
/-- Canonical `ℤ`-algebra quotient map `FreeAlgebra ℤ (SymRackAlgGen X) →ₐ[ℤ] SymQuandleAlgebra X`.
-/
def mkAlgHom : FreeAlgebra ℤ (SymRackAlgGen X) →ₐ[ℤ] SymQuandleAlgebra X :=
  RingQuot.mkAlgHom ℤ (SymQuandleAlgRel X)
theorem mkAlgHom_surjective : Function.Surjective (mkAlgHom (X := X)) :=
  RingQuot.mkAlgHom_surjective ℤ (SymQuandleAlgRel X)
private theorem mkAlgHom_rel {a b : FreeAlgebra ℤ (SymRackAlgGen X)}
    (h : SymQuandleAlgRel X a b) : mkAlgHom a = mkAlgHom b := RingQuot.mkAlgHom_rel ℤ h

/-- Canonical generator `ϕ_{x,y}` in `SymQuandleAlgebra X`. -/
def phi (x y : X) : SymQuandleAlgebra X := mkAlgHom (FreeAlgebra.ι ℤ (.phi x y))
/-- Canonical inverse generator `ϕ_{x,y}^{-1}` in `SymQuandleAlgebra X`. -/
def phiInv (x y : X) : SymQuandleAlgebra X := mkAlgHom (FreeAlgebra.ι ℤ (.phiInv x y))
/-- Canonical generator `ψ_{x,y}` in `SymQuandleAlgebra X`. -/
def psi (x y : X) : SymQuandleAlgebra X := mkAlgHom (FreeAlgebra.ι ℤ (.psi x y))
/-- Canonical involution generator `η_x` in `SymQuandleAlgebra X`. -/
def eta (x : X) : SymQuandleAlgebra X := mkAlgHom (FreeAlgebra.ι ℤ (.eta x))

@[simp] theorem phi_mul_phiInv (x y : X) : phi x y * phiInv x y = 1 := by
  simpa only [phi, phiInv, ← map_mul, map_one] using mkAlgHom_rel (.ofRack (.a1_left x y))
@[simp] theorem phiInv_mul_phi (x y : X) : phiInv x y * phi x y = 1 := by
  simpa only [phi, phiInv, ← map_mul, map_one] using mkAlgHom_rel (.ofRack (.a1_right x y))
theorem phi_act_mul_phi (x y z : X) :
    phi (y ◃ x) z * phi x y = phi (z ◃ x) (z ◃ y) * phi x z := by
  simpa only [phi, ← map_mul] using mkAlgHom_rel (.ofRack (.a2 x y z))
theorem phi_act_mul_psi (x y z : X) :
    phi (y ◃ x) z * psi x y = psi (z ◃ x) (z ◃ y) * phi y z := by
  simpa only [phi, psi, ← map_mul] using mkAlgHom_rel (.ofRack (.a3 x y z))
@[simp] theorem eta_symm_mul_eta (x : X) : eta (SymmetricRack.symm x) * eta x = 1 := by
  simpa only [eta, ← map_mul, map_one] using mkAlgHom_rel (.ofRack (.a4 x))
@[simp] theorem eta_mul_eta_symm (x : X) : eta x * eta (SymmetricRack.symm x) = 1 := by
  simpa only [SymmetricRack.symm_symm] using eta_symm_mul_eta (SymmetricRack.symm x)
theorem phi_symm_mul_eta (x y : X) :
    phi (SymmetricRack.symm x) y * eta x = eta (y ◃ x) * phi x y := by
  simpa only [phi, eta, ← map_mul] using mkAlgHom_rel (.ofRack (.a5 x y))
theorem psi_symm (x y : X) : psi (SymmetricRack.symm x) y = eta (y ◃ x) * psi x y := by
  simpa only [psi, eta, ← map_mul] using mkAlgHom_rel (.ofRack (.a6 x y))
theorem phi_symm_act_mul_phi_symm (x y : X) :
    phi (SymmetricRack.symm y ◃ x) y * phi x (SymmetricRack.symm y) = 1 := by
  simpa only [phi, ← map_mul, map_one] using mkAlgHom_rel (.ofRack (.a7 x y))
theorem psi_act (x y z : X) :
    psi (y ◃ x) z = phi (z ◃ x) (z ◃ y) * psi x z + psi (z ◃ x) (z ◃ y) * psi y z := by
  simpa only [phi, psi, ← map_mul, ← map_add] using mkAlgHom_rel (.ofRack (.a8 x y z))
theorem phi_symm_act_mul_psi_symm_mul_eta (x y : X) :
    phi (SymmetricRack.symm y ◃ x) y * psi x (SymmetricRack.symm y) * eta y =
      -psi (SymmetricRack.symm y ◃ x) y := by
  simpa only [phi, psi, eta, ← map_mul, ← map_neg] using mkAlgHom_rel (.ofRack (.a9 x y))
/-- Defining relation (A10): `ϕ_{x,x} + ψ_{x,x} = 1`. -/
@[simp] theorem phi_add_psi_diag (x : X) : phi x x + psi x x = 1 := by
  simpa only [phi, psi, ← map_add, map_one] using mkAlgHom_rel (.a10 x)
@[simp] theorem phi_mul_phi_symm (x y : X) :
    phi (y ◃ x) (SymmetricRack.symm y) * phi x y = 1 := by
  simpa only [SymmetricRack.symm_symm] using phi_symm_act_mul_phi_symm x (SymmetricRack.symm y)
theorem phiInv_eq_phi_symm (x y : X) : phiInv x y = phi (y ◃ x) (SymmetricRack.symm y) := by
  calc phiInv x y = phi (y ◃ x) (SymmetricRack.symm y) * phi x y * phiInv x y := by
        rw [phi_mul_phi_symm, one_mul]
    _ = phi (y ◃ x) (SymmetricRack.symm y) := by rw [mul_assoc, phi_mul_phiInv, mul_one]
@[simp] theorem phi_mul_phi_act_symm (x y : X) :
    phi x y * phi (y ◃ x) (SymmetricRack.symm y) = 1 := by rw [← phiInv_eq_phi_symm, phi_mul_phiInv]
theorem phi_isUnit (x y : X) : IsUnit (phi x y) :=
  ⟨⟨phi x y, phiInv x y, phi_mul_phiInv x y, phiInv_mul_phi x y⟩, rfl⟩
theorem eta_isUnit (x : X) : IsUnit (eta x) :=
  ⟨⟨eta x, eta (SymmetricRack.symm x), eta_mul_eta_symm x, eta_symm_mul_eta x⟩, rfl⟩
end Basic

section UniversalProperty
variable {X : Type u} [SymmetricQuandle X]

/-- Two `ℤ`-algebra homomorphisms out of `SymQuandleAlgebra X` coincide iff they agree on all
generators `phi`, `phiInv`, `psi`, and `eta`. -/
@[ext] theorem algHom_ext {R : Type v} [Semiring R] [Algebra ℤ R]
    {f g : SymQuandleAlgebra X →ₐ[ℤ] R}
    (hphi : ∀ x y, f (phi x y) = g (phi x y)) (hphiInv : ∀ x y, f (phiInv x y) = g (phiInv x y))
    (hpsi : ∀ x y, f (psi x y) = g (psi x y)) (heta : ∀ x, f (eta x) = g (eta x)) : f = g := by
  apply RingQuot.ringQuot_ext' (S := ℤ) (s := SymQuandleAlgRel X); apply FreeAlgebra.hom_ext
  funext gen; cases gen with
  | phi x y => exact hphi x y | phiInv x y => exact hphiInv x y
  | psi x y => exact hpsi x y | eta x => exact heta x

/-- Two ring homomorphisms out of `SymQuandleAlgebra X` coincide iff they agree on all generators
`phi`, `phiInv`, `psi`, and `eta`. -/
@[ext] theorem ringHom_ext {R : Type v} [Ring R] {f g : SymQuandleAlgebra X →+* R}
    (hphi : ∀ x y, f (phi x y) = g (phi x y)) (hphiInv : ∀ x y, f (phiInv x y) = g (phiInv x y))
    (hpsi : ∀ x y, f (psi x y) = g (psi x y)) (heta : ∀ x, f (eta x) = g (eta x)) : f = g := by
  have h : f.toIntAlgHom = g.toIntAlgHom := algHom_ext hphi hphiInv hpsi heta
  exact RingHom.ext fun r ↦ AlgHom.congr_fun h r

section LiftAlgAndRing
variable {R : Type v} [Ring R] (p pInv q : X → X → R) (e : X → R)
  (h1l : ∀ x y, p x y * pInv x y = 1) (h1r : ∀ x y, pInv x y * p x y = 1)
  (h2 : ∀ x y z, p (y ◃ x) z * p x y = p (z ◃ x) (z ◃ y) * p x z)
  (h3 : ∀ x y z, p (y ◃ x) z * q x y = q (z ◃ x) (z ◃ y) * p y z)
  (h4 : ∀ x, e (SymmetricRack.symm x) * e x = 1)
  (h5 : ∀ x y, p (SymmetricRack.symm x) y * e x = e (y ◃ x) * p x y)
  (h6 : ∀ x y, q (SymmetricRack.symm x) y = e (y ◃ x) * q x y)
  (h7 : ∀ x y, p (SymmetricRack.symm y ◃ x) y * p x (SymmetricRack.symm y) = 1)
  (h8 : ∀ x y z, q (y ◃ x) z = p (z ◃ x) (z ◃ y) * q x z + q (z ◃ x) (z ◃ y) * q y z)
  (h9 : ∀ x y, p (SymmetricRack.symm y ◃ x) y * q x (SymmetricRack.symm y) * e y =
    -q (SymmetricRack.symm y ◃ x) y) (h10 : ∀ x, p x x + q x x = 1)
include h1l h1r h2 h3 h4 h5 h6 h7 h8 h9 h10

/-- Universal property of `SymQuandleAlgebra X` as a `ℤ`-algebra. -/
def liftAlgHom [Algebra ℤ R] : SymQuandleAlgebra X →ₐ[ℤ] R :=
  RingQuot.liftAlgHom ℤ (s := SymQuandleAlgRel X)
    ⟨FreeAlgebra.lift ℤ (SymRackAlgebra.genEval p pInv q e), by
      intro a b hab; cases hab with
      | ofRack h =>
        exact SymRackAlgebra.freeLift_respects_rack p pInv q e
          h1l h1r h2 h3 h4 h5 h6 h7 h8 h9 h
      | a10 x =>
        simp only [map_add, map_one, FreeAlgebra.lift_ι_apply, SymRackAlgebra.genEval]; exact h10 x⟩
@[simp] theorem liftAlgHom_phi [Algebra ℤ R] (x y : X) :
    liftAlgHom p pInv q e h1l h1r h2 h3 h4 h5 h6 h7 h8 h9 h10 (phi x y) = p x y :=
  (RingQuot.liftAlgHom_mkAlgHom_apply ℤ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)
@[simp] theorem liftAlgHom_phiInv [Algebra ℤ R] (x y : X) :
    liftAlgHom p pInv q e h1l h1r h2 h3 h4 h5 h6 h7 h8 h9 h10 (phiInv x y) = pInv x y :=
  (RingQuot.liftAlgHom_mkAlgHom_apply ℤ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)
@[simp] theorem liftAlgHom_psi [Algebra ℤ R] (x y : X) :
    liftAlgHom p pInv q e h1l h1r h2 h3 h4 h5 h6 h7 h8 h9 h10 (psi x y) = q x y :=
  (RingQuot.liftAlgHom_mkAlgHom_apply ℤ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)
@[simp] theorem liftAlgHom_eta [Algebra ℤ R] (x : X) :
    liftAlgHom p pInv q e h1l h1r h2 h3 h4 h5 h6 h7 h8 h9 h10 (eta x) = e x :=
  (RingQuot.liftAlgHom_mkAlgHom_apply ℤ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

/-- Universal property of `SymQuandleAlgebra X` as a ring (into any ring `R`). -/
def liftRingHom : SymQuandleAlgebra X →+* R :=
  (liftAlgHom p pInv q e h1l h1r h2 h3 h4 h5 h6 h7 h8 h9 h10).toRingHom
@[simp] theorem liftRingHom_phi (x y : X) :
    liftRingHom p pInv q e h1l h1r h2 h3 h4 h5 h6 h7 h8 h9 h10 (phi x y) = p x y :=
  liftAlgHom_phi _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ x y
@[simp] theorem liftRingHom_phiInv (x y : X) :
    liftRingHom p pInv q e h1l h1r h2 h3 h4 h5 h6 h7 h8 h9 h10 (phiInv x y) = pInv x y :=
  liftAlgHom_phiInv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ x y
@[simp] theorem liftRingHom_psi (x y : X) :
    liftRingHom p pInv q e h1l h1r h2 h3 h4 h5 h6 h7 h8 h9 h10 (psi x y) = q x y :=
  liftAlgHom_psi _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ x y
@[simp] theorem liftRingHom_eta (x : X) :
    liftRingHom p pInv q e h1l h1r h2 h3 h4 h5 h6 h7 h8 h9 h10 (eta x) = e x :=
  liftAlgHom_eta _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ x
end LiftAlgAndRing

section LiftPhiPsiEta
variable {R : Type v} [Ring R] [Algebra ℤ R] (p q : X → X → R) (e : X → R)
  (h2 : ∀ x y z, p (y ◃ x) z * p x y = p (z ◃ x) (z ◃ y) * p x z)
  (h3 : ∀ x y z, p (y ◃ x) z * q x y = q (z ◃ x) (z ◃ y) * p y z)
  (h4 : ∀ x, e (SymmetricRack.symm x) * e x = 1)
  (h5 : ∀ x y, p (SymmetricRack.symm x) y * e x = e (y ◃ x) * p x y)
  (h6 : ∀ x y, q (SymmetricRack.symm x) y = e (y ◃ x) * q x y)
  (h7 : ∀ x y, p (SymmetricRack.symm y ◃ x) y * p x (SymmetricRack.symm y) = 1)
  (h8 : ∀ x y z, q (y ◃ x) z = p (z ◃ x) (z ◃ y) * q x z + q (z ◃ x) (z ◃ y) * q y z)
  (h9 : ∀ x y, p (SymmetricRack.symm y ◃ x) y * q x (SymmetricRack.symm y) * e y =
    -q (SymmetricRack.symm y ◃ x) y) (h10 : ∀ x, p x x + q x x = 1)
include h2 h3 h4 h5 h6 h7 h8 h9 h10

/-- Ergonomic `ℤ`-algebra universal property for `SymQuandleAlgebra X` deriving `pInv` from (A7). -/
def liftOfPhiPsiEta : SymQuandleAlgebra X →ₐ[ℤ] R :=
  liftAlgHom p (fun x y ↦ p (y ◃ x) (SymmetricRack.symm y)) q e
    (fun x y ↦ by
      simpa only [SymmetricRack.symm_act_eq_invAct, Rack.invAct_act_eq] using h7 (y ◃ x) y)
    (fun x y ↦ by simpa only [SymmetricRack.symm_symm] using h7 x (SymmetricRack.symm y))
    h2 h3 h4 h5 h6 h7 h8 h9 h10
@[simp] theorem liftOfPhiPsiEta_phi (x y : X) :
    liftOfPhiPsiEta p q e h2 h3 h4 h5 h6 h7 h8 h9 h10 (phi x y) = p x y :=
  liftAlgHom_phi _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ x y
@[simp] theorem liftOfPhiPsiEta_phiInv (x y : X) :
    liftOfPhiPsiEta p q e h2 h3 h4 h5 h6 h7 h8 h9 h10 (phiInv x y) =
      p (y ◃ x) (SymmetricRack.symm y) := liftAlgHom_phiInv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ x y
@[simp] theorem liftOfPhiPsiEta_psi (x y : X) :
    liftOfPhiPsiEta p q e h2 h3 h4 h5 h6 h7 h8 h9 h10 (psi x y) = q x y :=
  liftAlgHom_psi _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ x y
@[simp] theorem liftOfPhiPsiEta_eta (x : X) :
    liftOfPhiPsiEta p q e h2 h3 h4 h5 h6 h7 h8 h9 h10 (eta x) = e x :=
  liftAlgHom_eta _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ x
end LiftPhiPsiEta
end UniversalProperty
end SymQuandleAlgebra

namespace SymRackAlgebra
variable {X : Type u} [SymmetricQuandle X]

/-- Canonical quotient `ℤ`-algebra homomorphism from `SymRackAlgebra X` onto `SymQuandleAlgebra X`.
-/
def toSymQuandleAlgebra : SymRackAlgebra X →ₐ[ℤ] SymQuandleAlgebra X :=
  liftAlgHom SymQuandleAlgebra.phi SymQuandleAlgebra.phiInv SymQuandleAlgebra.psi
    SymQuandleAlgebra.eta SymQuandleAlgebra.phi_mul_phiInv SymQuandleAlgebra.phiInv_mul_phi
    SymQuandleAlgebra.phi_act_mul_phi SymQuandleAlgebra.phi_act_mul_psi
    SymQuandleAlgebra.eta_symm_mul_eta SymQuandleAlgebra.phi_symm_mul_eta
    SymQuandleAlgebra.psi_symm SymQuandleAlgebra.phi_symm_act_mul_phi_symm
    SymQuandleAlgebra.psi_act SymQuandleAlgebra.phi_symm_act_mul_psi_symm_mul_eta
@[simp] theorem toSymQuandleAlgebra_phi (x y : X) :
    toSymQuandleAlgebra (phi x y) = SymQuandleAlgebra.phi x y :=
  liftAlgHom_phi _ _ _ _ _ _ _ _ _ _ _ _ _ _ x y
@[simp] theorem toSymQuandleAlgebra_phiInv (x y : X) :
    toSymQuandleAlgebra (phiInv x y) = SymQuandleAlgebra.phiInv x y :=
  liftAlgHom_phiInv _ _ _ _ _ _ _ _ _ _ _ _ _ _ x y
@[simp] theorem toSymQuandleAlgebra_psi (x y : X) :
    toSymQuandleAlgebra (psi x y) = SymQuandleAlgebra.psi x y :=
  liftAlgHom_psi _ _ _ _ _ _ _ _ _ _ _ _ _ _ x y
@[simp] theorem toSymQuandleAlgebra_eta (x : X) :
    toSymQuandleAlgebra (eta x) = SymQuandleAlgebra.eta x :=
  liftAlgHom_eta _ _ _ _ _ _ _ _ _ _ _ _ _ _ x

theorem toSymQuandleAlgebra_comp_mkAlgHom :
    (toSymQuandleAlgebra (X := X)).comp mkAlgHom = SymQuandleAlgebra.mkAlgHom := by
  apply FreeAlgebra.hom_ext; funext gen; cases gen with
  | phi x y => exact toSymQuandleAlgebra_phi x y
  | phiInv x y => exact toSymQuandleAlgebra_phiInv x y
  | psi x y => exact toSymQuandleAlgebra_psi x y | eta x => exact toSymQuandleAlgebra_eta x

theorem toSymQuandleAlgebra_surjective : Function.Surjective (toSymQuandleAlgebra (X := X)) :=
  fun y ↦ let ⟨z, hz⟩ := SymQuandleAlgebra.mkAlgHom_surjective y
    ⟨mkAlgHom z, (AlgHom.congr_fun toSymQuandleAlgebra_comp_mkAlgHom z).trans hz⟩
end SymRackAlgebra

/-! ### Augmentation and Trivial Modules -/

/-- Thin type wrapper equipping an abelian group `A` with the left and right `R`-module structures
induced by a ring augmentation `ε : R →+* ℤ`, avoiding global `Module` diamonds on `A`. -/
@[ext] structure AugTrivialMod {R : Type u} [Ring R] (ε : R →+* ℤ) (A : Type v) where
  /-- Wraps an element of `A` into `AugTrivialMod ε A`. -/
  ofVal ::
  /-- Extracts the underlying element of `A`. -/
  val : A

namespace AugTrivialMod
variable {R : Type u} [Ring R] {ε : R →+* ℤ} {A : Type v}
@[simp] theorem val_ofVal (a : A) : (ofVal a : AugTrivialMod ε A).val = a := rfl
@[simp] theorem ofVal_val (a : AugTrivialMod ε A) : ofVal a.val = a := rfl

section AddCommGroup
variable [AddCommGroup A]

/-- Abelian group structure on `AugTrivialMod ε A` inherited from `A`. -/
instance instAddCommGroup : AddCommGroup (AugTrivialMod ε A) :=
  Equiv.addCommGroup (⟨val, ofVal, fun _ ↦ rfl, fun _ ↦ rfl⟩ : AugTrivialMod ε A ≃ A)
@[simp] theorem val_zero : (0 : AugTrivialMod ε A).val = 0 := rfl
@[simp] theorem val_add (a b : AugTrivialMod ε A) : (a + b).val = a.val + b.val := rfl
@[simp] theorem val_neg (a : AugTrivialMod ε A) : (-a).val = -a.val := rfl
@[simp] theorem val_sub (a b : AugTrivialMod ε A) : (a - b).val = a.val - b.val := rfl
@[simp] theorem val_zsmul (n : ℤ) (a : AugTrivialMod ε A) : (n • a).val = n • a.val := rfl

variable (ε A) in
/-- Canonical additive equivalence `AugTrivialMod ε A ≃+ A`. -/
def addEquiv : AugTrivialMod ε A ≃+ A := ⟨⟨val, ofVal, fun _ ↦ rfl, fun _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
@[simp] theorem addEquiv_apply (a : AugTrivialMod ε A) : addEquiv ε A a = a.val := rfl
@[simp] theorem addEquiv_symm_apply (a : A) : (addEquiv ε A).symm a = ofVal a := rfl

/-- Left `R`-module structure on `AugTrivialMod ε A` induced by `ε`. -/
instance instModule : Module R (AugTrivialMod ε A) := Module.compHom (AugTrivialMod ε A) ε
@[simp] theorem smul_val (r : R) (a : AugTrivialMod ε A) : (r • a).val = ε r • a.val := rfl

/-- Right `R`-module structure (as a left `Rᵐᵒᵖ`-module) on `AugTrivialMod ε A` induced by `ε`. -/
instance instModuleOp : Module Rᵐᵒᵖ (AugTrivialMod ε A) :=
  Module.compHom (AugTrivialMod ε A)
    { toFun := fun r ↦ ε r.unop, map_one' := map_one ε, map_zero' := map_zero ε,
      map_mul' := fun r s ↦ (map_mul ε s.unop r.unop).trans (mul_comm _ _),
      map_add' := fun r s ↦ map_add ε r.unop s.unop }
@[simp] theorem op_smul_val (r : R) (a : AugTrivialMod ε A) :
    (MulOpposite.op r • a).val = ε r • a.val := rfl
end AddCommGroup
end AugTrivialMod

namespace SymRackAlgebra
section Augmentation
variable {X : Type u} [SymmetricRack X]

/-- Canonical augmentation `ε : SymRackAlgebra X →ₐ[ℤ] ℤ`, sending `ϕ_{x,y} ↦ 1`,
`ϕ_{x,y}^{-1} ↦ 1`, `ψ_{x,y} ↦ 0`, and `η_x ↦ -1`. -/
def aug : SymRackAlgebra X →ₐ[ℤ] ℤ :=
  liftAlgHom (fun _ _ ↦ (1 : ℤ)) (fun _ _ ↦ (1 : ℤ)) (fun _ _ ↦ (0 : ℤ)) (fun _ ↦ (-1 : ℤ))
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ ↦ rfl)
@[simp] theorem aug_phi (x y : X) : aug (phi x y) = 1 := by simp [aug]
@[simp] theorem aug_phiInv (x y : X) : aug (phiInv x y) = 1 := by simp [aug]
@[simp] theorem aug_psi (x y : X) : aug (psi x y) = 0 := by simp [aug]
@[simp] theorem aug_eta (x : X) : aug (eta x) = -1 := by simp [aug]
theorem aug_surjective : Function.Surjective (aug (X := X)) :=
  fun n ↦ ⟨algebraMap ℤ (SymRackAlgebra X) n, AlgHom.commutes aug n⟩
/-- `SymRackAlgebra X` is nontrivial for every symmetric rack `X`. -/
instance instNontrivial : Nontrivial (SymRackAlgebra X) :=
  ⟨⟨0, 1, fun h ↦ by have h' := congrArg (aug (X := X)) h; simp at h'⟩⟩
end Augmentation

/-- Trivial left and right `SymRackAlgebra X`-module wrapper on `A` induced by `aug`. -/
abbrev TrivialMod (X : Type u) [SymmetricRack X] (A : Type v) : Type v :=
  AugTrivialMod (aug (X := X)).toRingHom A

namespace TrivialMod
variable {X : Type u} [SymmetricRack X] {A : Type v}
/-- Wraps an element of `A` into `SymRackAlgebra.TrivialMod X A`. -/
abbrev ofVal (a : A) : TrivialMod X A := AugTrivialMod.ofVal a

section AddCommGroup
variable [AddCommGroup A]
variable (X A) in
/-- Canonical additive equivalence `SymRackAlgebra.TrivialMod X A ≃+ A`. -/
abbrev addEquiv : TrivialMod X A ≃+ A := AugTrivialMod.addEquiv (aug (X := X)).toRingHom A
@[simp] theorem phi_smul (x y : X) (a : TrivialMod X A) : phi x y • a = a := by ext; simp
@[simp] theorem phiInv_smul (x y : X) (a : TrivialMod X A) : phiInv x y • a = a := by ext; simp
@[simp] theorem psi_smul (x y : X) (a : TrivialMod X A) : psi x y • a = 0 := by ext; simp
@[simp] theorem eta_smul (x : X) (a : TrivialMod X A) : eta x • a = -a := by ext; simp
@[simp] theorem op_phi_smul (x y : X) (a : TrivialMod X A) : MulOpposite.op (phi x y) • a = a := by
  ext; simp
@[simp] theorem op_phiInv_smul (x y : X) (a : TrivialMod X A) :
    MulOpposite.op (phiInv x y) • a = a := by ext; simp
@[simp] theorem op_psi_smul (x y : X) (a : TrivialMod X A) : MulOpposite.op (psi x y) • a = 0 := by
  ext; simp
@[simp] theorem op_eta_smul (x : X) (a : TrivialMod X A) : MulOpposite.op (eta x) • a = -a := by
  ext; simp
end AddCommGroup
end TrivialMod

section ZModFour
variable {X : Type u} [SymmetricRack X]
/-- Non-trivial `ℤ`-algebra representation `SymRackAlgebra X →ₐ[ℤ] ZMod 4` sending `ϕ_{x,y} ↦ -1`,
`ϕ_{x,y}^{-1} ↦ -1`, `ψ_{x,y} ↦ 2`, and `η_x ↦ -1`. -/
def zmodFourRep : SymRackAlgebra X →ₐ[ℤ] ZMod 4 :=
  liftAlgHom (fun _ _ ↦ (-1 : ZMod 4)) (fun _ _ ↦ (-1 : ZMod 4))
    (fun _ _ ↦ (2 : ZMod 4)) (fun _ ↦ (-1 : ZMod 4))
    (fun _ _ ↦ by decide) (fun _ _ ↦ by decide) (fun _ _ _ ↦ by decide) (fun _ _ _ ↦ by decide)
    (fun _ ↦ by decide) (fun _ _ ↦ by decide) (fun _ _ ↦ by decide) (fun _ _ ↦ by decide)
    (fun _ _ _ ↦ by decide) (fun _ _ ↦ by decide)
@[simp] theorem zmodFourRep_phi (x y : X) : zmodFourRep (phi x y) = -1 := by simp [zmodFourRep]
@[simp] theorem zmodFourRep_psi (x y : X) : zmodFourRep (psi x y) = 2 := by simp [zmodFourRep]
@[simp] theorem zmodFourRep_eta (x : X) : zmodFourRep (eta x) = -1 := by simp [zmodFourRep]
theorem psi_ne_zero (x y : X) : psi x y ≠ 0 := fun h ↦ by
  have h' : (2 : ZMod 4) = 0 := by simpa using congrArg (zmodFourRep (X := X)) h
  revert h'; decide
theorem phi_ne_one (x y : X) : phi x y ≠ 1 := fun h ↦ by
  have h' : (-1 : ZMod 4) = 1 := by simpa using congrArg (zmodFourRep (X := X)) h
  revert h'; decide
end ZModFour
end SymRackAlgebra

namespace SymQuandleAlgebra
section Augmentation
variable {X : Type u} [SymmetricQuandle X]

/-- Canonical augmentation `ε : SymQuandleAlgebra X →ₐ[ℤ] ℤ`, sending `ϕ_{x,y} ↦ 1`,
`ϕ_{x,y}^{-1} ↦ 1`, `ψ_{x,y} ↦ 0`, and `η_x ↦ -1`. -/
def aug : SymQuandleAlgebra X →ₐ[ℤ] ℤ :=
  liftAlgHom (fun _ _ ↦ (1 : ℤ)) (fun _ _ ↦ (1 : ℤ)) (fun _ _ ↦ (0 : ℤ)) (fun _ ↦ (-1 : ℤ))
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl)
@[simp] theorem aug_phi (x y : X) : aug (phi x y) = 1 := by simp [aug]
@[simp] theorem aug_phiInv (x y : X) : aug (phiInv x y) = 1 := by simp [aug]
@[simp] theorem aug_psi (x y : X) : aug (psi x y) = 0 := by simp [aug]
@[simp] theorem aug_eta (x : X) : aug (eta x) = -1 := by simp [aug]
theorem aug_comp_toSymQuandleAlgebra :
    (aug (X := X)).comp SymRackAlgebra.toSymQuandleAlgebra = SymRackAlgebra.aug := by
  ext x y <;> simp
theorem aug_surjective : Function.Surjective (aug (X := X)) :=
  fun n ↦ ⟨algebraMap ℤ (SymQuandleAlgebra X) n, AlgHom.commutes aug n⟩
/-- `SymQuandleAlgebra X` is nontrivial for every symmetric quandle `X`. -/
instance instNontrivial : Nontrivial (SymQuandleAlgebra X) :=
  ⟨⟨0, 1, fun h ↦ by have h' := congrArg (aug (X := X)) h; simp at h'⟩⟩
end Augmentation

/-- Trivial left and right `SymQuandleAlgebra X`-module wrapper on `A` induced by `aug`. -/
abbrev TrivialMod (X : Type u) [SymmetricQuandle X] (A : Type v) : Type v :=
  AugTrivialMod (aug (X := X)).toRingHom A

namespace TrivialMod
variable {X : Type u} [SymmetricQuandle X] {A : Type v}
/-- Wraps an element of `A` into `SymQuandleAlgebra.TrivialMod X A`. -/
abbrev ofVal (a : A) : TrivialMod X A := AugTrivialMod.ofVal a

section AddCommGroup
variable [AddCommGroup A]
variable (X A) in
/-- Canonical additive equivalence `SymQuandleAlgebra.TrivialMod X A ≃+ A`. -/
abbrev addEquiv : TrivialMod X A ≃+ A := AugTrivialMod.addEquiv (aug (X := X)).toRingHom A
@[simp] theorem phi_smul (x y : X) (a : TrivialMod X A) : phi x y • a = a := by ext; simp
@[simp] theorem phiInv_smul (x y : X) (a : TrivialMod X A) : phiInv x y • a = a := by ext; simp
@[simp] theorem psi_smul (x y : X) (a : TrivialMod X A) : psi x y • a = 0 := by ext; simp
@[simp] theorem eta_smul (x : X) (a : TrivialMod X A) : eta x • a = -a := by ext; simp
@[simp] theorem op_phi_smul (x y : X) (a : TrivialMod X A) : MulOpposite.op (phi x y) • a = a := by
  ext; simp
@[simp] theorem op_phiInv_smul (x y : X) (a : TrivialMod X A) :
    MulOpposite.op (phiInv x y) • a = a := by ext; simp
@[simp] theorem op_psi_smul (x y : X) (a : TrivialMod X A) : MulOpposite.op (psi x y) • a = 0 := by
  ext; simp
@[simp] theorem op_eta_smul (x : X) (a : TrivialMod X A) : MulOpposite.op (eta x) • a = -a := by
  ext; simp
end AddCommGroup
end TrivialMod

section ZModFour
variable {X : Type u} [SymmetricQuandle X]
/-- Non-trivial `ℤ`-algebra representation `SymQuandleAlgebra X →ₐ[ℤ] ZMod 4` sending
`ϕ_{x,y} ↦ -1`, `ϕ_{x,y}^{-1} ↦ -1`, `ψ_{x,y} ↦ 2`, and `η_x ↦ -1`. -/
def zmodFourRep : SymQuandleAlgebra X →ₐ[ℤ] ZMod 4 :=
  liftAlgHom (fun _ _ ↦ (-1 : ZMod 4)) (fun _ _ ↦ (-1 : ZMod 4))
    (fun _ _ ↦ (2 : ZMod 4)) (fun _ ↦ (-1 : ZMod 4))
    (fun _ _ ↦ by decide) (fun _ _ ↦ by decide) (fun _ _ _ ↦ by decide) (fun _ _ _ ↦ by decide)
    (fun _ ↦ by decide) (fun _ _ ↦ by decide) (fun _ _ ↦ by decide) (fun _ _ ↦ by decide)
    (fun _ _ _ ↦ by decide) (fun _ _ ↦ by decide) (fun _ ↦ by decide)
@[simp] theorem zmodFourRep_phi (x y : X) : zmodFourRep (phi x y) = -1 := by simp [zmodFourRep]
@[simp] theorem zmodFourRep_psi (x y : X) : zmodFourRep (psi x y) = 2 := by simp [zmodFourRep]
@[simp] theorem zmodFourRep_eta (x : X) : zmodFourRep (eta x) = -1 := by simp [zmodFourRep]
theorem psi_ne_zero (x y : X) : psi x y ≠ 0 := fun h ↦ by
  have h' : (2 : ZMod 4) = 0 := by simpa using congrArg (zmodFourRep (X := X)) h
  revert h'; decide
theorem phi_ne_one (x y : X) : phi x y ≠ 1 := fun h ↦ by
  have h' : (-1 : ZMod 4) = 1 := by simpa using congrArg (zmodFourRep (X := X)) h
  revert h'; decide

/-- Non-degeneracy witness on the non-involutory conjugation symmetric quandle
`Quandle.Conj (Equiv.Perm (Fin 3))`: `SymQuandleAlgebra` has `psi x y ≠ 0` and `phi x y ≠ 1`. -/
theorem exists_nonInvolutory_psi_ne_zero_and_phi_ne_one :
    ∃ x y : Quandle.Conj (Equiv.Perm (Fin 3)), psi x y ≠ 0 ∧ phi x y ≠ 1 :=
  ⟨Equiv.swap 0 1, Equiv.swap 1 2, psi_ne_zero _ _, phi_ne_one _ _⟩
end ZModFour
end SymQuandleAlgebra

end Papers.arxiv_2401_14143
