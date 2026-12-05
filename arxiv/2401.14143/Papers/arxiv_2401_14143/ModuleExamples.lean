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

public import PaperLib.Algebra.Quandle.Symmetric.AssociatedGroup
public import PaperLib.Algebra.Quandle.Symmetric.Constructions
public import Papers.arxiv_2401_14143.Modules

import Mathlib.Data.Fintype.Card
import Mathlib.GroupTheory.Perm.Fin

/-!
# Examples of Symmetric Rack and Symmetric Quandle Modules

This module formalizes the four module families over symmetric racks and symmetric quandles from
Section 3 of Karmakar--Saraf--Singh (`arXiv:2401.14143v1`), their
symmetric quandle specializations, compiling counterexamples for the symmetric quandle condition
(M9) when `ϕ ≠ id` in parts (2) and (4) and for non-coincidence of `[x]` and `[ρ_X(x)]` in part (4),
and intended-domain non-vacuity benchmarks on `Quandle.Conj (Equiv.Perm (Fin 3))`.

## Main declarations

* `SymRackModule.ofConstantFiber`, `SymRackModule.trivial`, `SymQuandleModule.trivial`:
  constant-fiber modules and trivial homogeneous modules.
* `SymRackModule.prodAuto`, `SymQuandleModule.prodAuto`,
  `SymRackModule.not_isQuandleModule_prodAuto_counterexample`: product-of-automorphisms modules,
  their symmetric quandle specialization under `α = id`, and counterexample when `α = -id`.
* `SymRackModule.ofFourSMulZero`, `SymQuandleModule.ofFourSMulZero`: modules on abelian groups of
  exponent dividing `4` with `ϕ = -id`, `ψ = 2 • id`, `η = -id`.
* `SymRackModule.OrbitQuot`, `SymRackModule.orbitQuotSymm`, `SymRackModule.ofOrbits`,
  `SymQuandleModule.ofOrbits`, `SymRackModule.orbit_symm_ne_orbit_trivialSwapBool`,
  `SymRackModule.not_isQuandleModule_ofOrbits_counterexample`: associated-group orbit modules,
  their symmetric quandle specialization under `f = id`, and counterexamples.
* `SymRackModule.exists_nontrivial_conj_perm_fin3_quandleModule`,
  `SymRackModule.exists_nontrivial_inhomogeneous_conj_perm_fin3`: non-vacuity benchmarks on
  `Quandle.Conj (Equiv.Perm (Fin 3))`.

## Source correspondence

* `2024Jan25gencohomsymmetricracks.tex` (`arXiv:2401.14143v1`):
  - Section 3, Example `\label{example-module}` (1) (`lines 297–300`): `SymRackModule.trivial`,
    `SymRackModule.isHomogeneous_trivial`, `SymQuandleModule.trivial`.
  - Section 3, Example `\label{example-module}` (2) (`lines 301–302`): `SymRackModule.prodAuto`,
    `SymRackModule.isHomogeneous_prodAuto`, `SymQuandleModule.prodAuto`,
    `SymRackModule.not_isQuandleModule_prodAuto_counterexample`.
  - Section 3, Example `\label{example-module}` (3) (`line 303`): `SymRackModule.ofFourSMulZero`,
    `SymRackModule.isHomogeneous_ofFourSMulZero`, `SymQuandleModule.ofFourSMulZero`.
  - Section 3, Example `\label{example-module}` (4) (`lines 304–320`): `SymRackModule.OrbitQuot`,
    `SymRackModule.orbitQuotSymm`, `SymRackModule.ofOrbits`, `SymQuandleModule.ofOrbits`,
    `SymRackModule.orbit_symm_ne_orbit_trivialSwapBool`,
    `SymRackModule.not_isQuandleModule_ofOrbits_counterexample`.

## Formalization Notes

* Section 3, Example `\label{example-module}` (2) and (4) (`lines 298–302` and `304–319` of
  `arXiv:2401.14143v1`): stated simultaneously for symmetric racks and symmetric quandles, but for a
  nonempty symmetric quandle with `ψ = 0`, condition (M9) requires `ϕ_{x,x} = id` (`α_i = id` in
  (2), `f_{[x]} = id` in (4)); counterexamples `not_isQuandleModule_prodAuto_counterexample` and
  `not_isQuandleModule_ofOrbits_counterexample`. Moreover, in (4) (`line 305`), `[ρ_X(x)]` need not
  equal `[x]` (`orbit_symm_ne_orbit_trivialSwapBool`), so `ofOrbits` records an explicit involutive
  identification `e_{[x]} : A_{[x]} ≃+ A_{[ρ_X(x)]}` intertwining `f` and `g`.
-/

@[expose] public section

namespace Papers.arxiv_2401_14143

open Quandle
open scoped Quandles

universe u v w

/-! ### Constant-Fiber Module Families -/

namespace SymRackModule

section ConstantFiber

/-- Constant-fiber `Eq.rec` simplification helper. -/
theorem const_eq_rec {X : Type u} {A : Type v} {a b : X} (h : a = b) (u : A) :
    (h ▸ u : (fun _ : X ↦ A) b) = u := by subst h; rfl

/-- Construct a constant-fiber `SymRackModule X` with `fiber x = A` for all `x : X` and
basepoint-independent endomorphisms `ϕ, ψ, η : A →+ A`. -/
def ofConstantFiber (X : Type u) [SymmetricRack X] (A : Type v) [AddCommGroup A]
    (ϕ ψ η : A →+ A)
    (h1 : ∀ a, ϕ (ψ a) = ψ (ϕ a)) (h2 : ∀ a, η (η a) = a) (h3 : ∀ a, η (ϕ a) = ϕ (η a))
    (h4 : ∀ a, ψ a = η (ψ a)) (h5 : ∀ a, ϕ (ϕ a) = a) (h6 : ∀ a, ψ a = ϕ (ψ a) + ψ (ψ a))
    (h7 : ∀ a, ϕ (ψ (η a)) = -ψ a) : SymRackModule.{u, v} X where
  fiber _ := A
  instAddCommGroup _ := inferInstance
  phi _ _ := ϕ
  psi _ _ := ψ
  eta _ := η
  map_phi_phi _ _ _ _ := (const_eq_rec _ _).symm
  map_phi_psi _ _ _ b := (h1 b).trans (const_eq_rec _ _).symm
  map_eta_eta _ a := (h2 a).trans (const_eq_rec _ _).symm
  map_eta_phi _ _ a := (h3 a).trans (const_eq_rec _ _).symm
  map_psi_symm _ _ b := (h4 b).trans (const_eq_rec _ _).symm
  map_phi_inv _ _ a := (h5 a).trans (const_eq_rec _ _).symm
  map_psi_act _ _ _ c := (h6 c).trans (const_eq_rec _ _).symm
  map_phi_psi_eta _ _ b := h7 b

/-- Every constant-fiber module constructed by `ofConstantFiber` is homogeneous. -/
theorem isHomogeneous_ofConstantFiber (X : Type u) [SymmetricRack X] (A : Type v) [AddCommGroup A]
    (ϕ ψ η : A →+ A) (h1 h2 h3 h4 h5 h6 h7) :
    (ofConstantFiber X A ϕ ψ η h1 h2 h3 h4 h5 h6 h7).IsHomogeneous :=
  fun _ _ ↦ ⟨AddEquiv.refl A⟩

/-- Trivial homogeneous symmetric rack module with `fiber x = A`, `ϕ = id`, `ψ = 0`, `η = -id`. -/
def trivial (X : Type u) [SymmetricRack X] (A : Type v) [AddCommGroup A] :
    SymRackModule.{u, v} X :=
  ofConstantFiber X A (AddMonoidHom.id A) 0 (-AddMonoidHom.id A)
    (fun _ ↦ rfl) (fun a ↦ neg_neg a) (fun _ ↦ rfl) (fun _ ↦ (neg_zero : -(0 : A) = 0).symm)
    (fun _ ↦ rfl) (fun _ ↦ by simp) (fun _ ↦ by simp)

theorem trivial_fiber (X : Type u) [SymmetricRack X] (A : Type v) [AddCommGroup A] (x : X) :
    (trivial X A).fiber x = A := rfl
@[simp] theorem trivial_phi (X : Type u) [SymmetricRack X] (A : Type v) [AddCommGroup A]
    (x y : X) (a : A) : (trivial X A).phi x y a = a := rfl
@[simp] theorem trivial_psi (X : Type u) [SymmetricRack X] (A : Type v) [AddCommGroup A]
    (x y : X) (a : A) : (trivial X A).psi x y a = 0 := rfl
@[simp] theorem trivial_eta (X : Type u) [SymmetricRack X] (A : Type v) [AddCommGroup A]
    (x : X) (a : A) : (trivial X A).eta x a = -a := rfl

/-- The trivial module `SymRackModule.trivial X A` is homogeneous. -/
theorem isHomogeneous_trivial (X : Type u) [SymmetricRack X] (A : Type v) [AddCommGroup A] :
    (trivial X A).IsHomogeneous := isHomogeneous_ofConstantFiber X A _ _ _ _ _ _ _ _ _ _

/-- Product-of-automorphisms symmetric rack module with fiber `∀ i, G i`,
`ϕ = AddMonoidHom.piMap α`, `ψ = 0`, and `η = AddMonoidHom.piMap β` for commuting involutive
automorphisms `α i, β i : G i ≃+ G i`. -/
def prodAuto (X : Type u) [SymmetricRack X] {I : Type w} (G : I → Type v)
    [∀ i, AddCommGroup (G i)] (α β : ∀ i, G i ≃+ G i)
    (hα : ∀ i x, α i (α i x) = x) (hβ : ∀ i x, β i (β i x) = x)
    (hcomm : ∀ i x, α i (β i x) = β i (α i x)) : SymRackModule.{u, max w v} X :=
  ofConstantFiber X (∀ i, G i)
    (AddMonoidHom.piMap fun i ↦ (α i).toAddMonoidHom) 0
    (AddMonoidHom.piMap fun i ↦ (β i).toAddMonoidHom)
    (fun _ ↦ funext fun i ↦ map_zero (α i)) (fun a ↦ funext fun i ↦ hβ i (a i))
    (fun a ↦ funext fun i ↦ (hcomm i (a i)).symm) (fun _ ↦ funext fun i ↦ (map_zero (β i)).symm)
    (fun a ↦ funext fun i ↦ hα i (a i)) (fun _ ↦ funext fun i ↦ by simp)
    (fun _ ↦ funext fun i ↦ by simp)

/-- `SymRackModule.prodAuto` is homogeneous. -/
theorem isHomogeneous_prodAuto (X : Type u) [SymmetricRack X] {I : Type w} (G : I → Type v)
    [∀ i, AddCommGroup (G i)] (α β : ∀ i, G i ≃+ G i)
    (hα : ∀ i x, α i (α i x) = x) (hβ : ∀ i x, β i (β i x) = x)
    (hcomm : ∀ i x, α i (β i x) = β i (α i x)) :
    (prodAuto X G α β hα hβ hcomm).IsHomogeneous :=
  isHomogeneous_ofConstantFiber X _ _ _ _ _ _ _ _ _ _ _

/-- Counterexample showing that `SymRackModule.prodAuto` on `SymQuandle.TrivialSwapBool` with
`G _ = ℤ`, `α = -id`, and `β = id` satisfies all hypotheses of the product-of-involutions
construction yet fails the symmetric quandle module condition (M9). -/
theorem not_isQuandleModule_prodAuto_counterexample :
    ¬ (prodAuto SymQuandle.TrivialSwapBool (fun _ : Unit ↦ ℤ)
        (fun _ ↦ AddEquiv.neg ℤ) (fun _ ↦ AddEquiv.refl ℤ)
        (fun _ x ↦ neg_neg x) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)).IsQuandleModule := by
  intro hQ
  have h := congrFun (hQ (.ofVal false) (fun _ : Unit ↦ (1 : ℤ))) ()
  change (-1 : ℤ) + 0 = 1 at h; omega

/-- Symmetric rack module on any abelian group `A` of exponent dividing `4` (`∀ a : A, 4 • a = 0`),
with `ϕ(a) = -a`, `ψ(a) = 2 • a`, and `η(a) = -a`. -/
def ofFourSMulZero (X : Type u) [SymmetricRack X] (A : Type v) [AddCommGroup A]
    (h4 : ∀ a : A, 4 • a = 0) : SymRackModule.{u, v} X :=
  ofConstantFiber X A (-AddMonoidHom.id A) (2 • AddMonoidHom.id A) (-AddMonoidHom.id A)
    (fun a ↦ by simp) (fun a ↦ neg_neg a) (fun _ ↦ rfl)
    (fun a ↦ by
      change (2 : ℕ) • a = -((2 : ℕ) • a); rw [eq_neg_iff_add_eq_zero, ← add_nsmul]; exact h4 a)
    (fun a ↦ neg_neg a)
    (fun a ↦ by
      change (2 : ℕ) • a = -((2 : ℕ) • a) + (2 : ℕ) • ((2 : ℕ) • a)
      have h22 : (2 : ℕ) • ((2 : ℕ) • a) = 0 := by rw [← mul_nsmul]; exact h4 a
      rw [h22, add_zero, eq_neg_iff_add_eq_zero, ← add_nsmul]; exact h4 a)
    (fun a ↦ by
      change -((2 : ℕ) • (-a)) = -((2 : ℕ) • a)
      rw [smul_neg, neg_neg, eq_neg_iff_add_eq_zero, ← add_nsmul]; exact h4 a)

/-- `SymRackModule.ofFourSMulZero` is homogeneous. -/
theorem isHomogeneous_ofFourSMulZero (X : Type u) [SymmetricRack X] (A : Type v) [AddCommGroup A]
    (h4 : ∀ a : A, 4 • a = 0) : (ofFourSMulZero X A h4).IsHomogeneous :=
  isHomogeneous_ofConstantFiber X A _ _ _ _ _ _ _ _ _ _

end ConstantFiber

/-! ### Associated-Group Orbit Module Family -/

section OrbitExample

/-- The `(SymRack.AssociatedGroup X)ᵐᵒᵖ`-orbit quotient of `X`. -/
abbrev OrbitQuot (X : Type u) [SymmetricRack X] : Type u :=
  MulAction.orbitRel.Quotient (Quandle.SymRack.AssociatedGroup X)ᵐᵒᵖ X

/-- Orbit class `[y ◃ x]` equals `[x]` in `OrbitQuot X`. -/
theorem orbitQuot_act {X : Type u} [SymmetricRack X] (x y : X) :
    (Quotient.mk'' (y ◃ x) : OrbitQuot X) = Quotient.mk'' x :=
  Quotient.sound' (Quandle.SymRack.AssociatedGroup.act_mem_orbit y (MulAction.mem_orbit_self x))

/-- The good involution `SymmetricRack.symm` descends to an involution on `OrbitQuot X`. -/
def orbitQuotSymm (X : Type u) [SymmetricRack X] : OrbitQuot X → OrbitQuot X :=
  Quotient.map' SymmetricRack.symm fun _ _ h ↦
    Quandle.SymRack.AssociatedGroup.symm_mem_orbit_symm_iff.mpr h

@[simp] theorem orbitQuotSymm_mk {X : Type u} [SymmetricRack X] (x : X) :
    orbitQuotSymm X (Quotient.mk'' x) = Quotient.mk'' (SymmetricRack.symm x) := rfl

/-- `orbitQuotSymm X` is an involution on `OrbitQuot X`. -/
theorem orbitQuotSymm_involutive (X : Type u) [SymmetricRack X] (q : OrbitQuot X) :
    orbitQuotSymm X (orbitQuotSymm X q) = q :=
  Quotient.inductionOn' q fun x ↦ by
    change Quotient.mk'' (SymmetricRack.symm (SymmetricRack.symm x)) = Quotient.mk'' x
    rw [SymmetricRack.symm_symm]

/-- Counterexample showing that on `SymQuandle.TrivialSwapBool`, the orbit `[ρ_X(false)]` is
distinct from `[false]` in `OrbitQuot SymQuandle.TrivialSwapBool`. -/
theorem orbit_symm_ne_orbit_trivialSwapBool :
    (Quotient.mk'' (SymmetricRack.symm (.ofVal false : SymQuandle.TrivialSwapBool)) :
        OrbitQuot SymQuandle.TrivialSwapBool) ≠
      Quotient.mk'' (.ofVal false : SymQuandle.TrivialSwapBool) := fun h ↦
  Quandle.SymRack.AssociatedGroup.not_mem_orbit_symm_trivialSwapBool (Quotient.exact' h)

/-- Transport an element across equal orbit classes `q₁ = q₂`. -/
def orbitTransport {X : Type u} [SymmetricRack X] {A : OrbitQuot X → Type v}
    [∀ q, AddCommGroup (A q)] {q₁ q₂ : OrbitQuot X} (h : q₁ = q₂) : A q₁ ≃+ A q₂ :=
  h ▸ AddEquiv.refl (A q₁)

/-- `orbitTransport` evaluates as `Eq.rec`. -/
theorem orbitTransport_eq_rec {X : Type u} [SymmetricRack X] {A : OrbitQuot X → Type v}
    [∀ q, AddCommGroup (A q)] {q₁ q₂ : OrbitQuot X} (h : q₁ = q₂) (u : A q₁) :
    orbitTransport h u = (h ▸ u : A q₂) := by subst h; rfl

private theorem orbit_hom_rec {Q : Type u} {A : Q → Type v} [∀ q, AddCommGroup (A q)]
    (f : ∀ q, A q →+ A q) {q₁ q₂ : Q} (h : q₁ = q₂) (u : A q₁) :
    f q₂ (h ▸ u : A q₂) = (h ▸ f q₁ u : A q₂) := by subst h; rfl

private theorem orbit_mk_rec {X : Type u} [SymmetricRack X] {A : OrbitQuot X → Type v}
    {x₁ x₂ : X} (hx : x₁ = x₂) (u : A (Quotient.mk'' x₁)) :
    (hx ▸ u : A (Quotient.mk'' x₂)) =
      ((congrArg (fun t : X ↦ (Quotient.mk'' t : OrbitQuot X)) hx) ▸ u) := by
  subst hx; rfl

private theorem orbit_rec_trans {Q : Type u} {A : Q → Type v} {q₁ q₂ q₃ : Q}
    (h₁ : q₁ = q₂) (h₂ : q₂ = q₃) (u : A q₁) :
    (h₂ ▸ (h₁ ▸ u : A q₂) : A q₃) = ((h₁.trans h₂) ▸ u : A q₃) := by
  subst h₁; subst h₂; rfl

private theorem orbit_mk_rec_zero {X : Type u} [SymmetricRack X] {A : OrbitQuot X → Type v}
    [∀ q, AddCommGroup (A q)] {x₁ x₂ : X} (hx : x₁ = x₂) :
    (hx ▸ (0 : A (Quotient.mk'' x₁)) : A (Quotient.mk'' x₂)) = 0 := by subst hx; rfl

/-- Orbit-indexed symmetric rack module over `X`, equipped with `symm`-compatible orbit
identifications `e q : A q ≃+ A (orbitQuotSymm X q)` intertwining commuting involutions
`f q, g q : A q →+ A q`. -/
def ofOrbits (X : Type u) [SymmetricRack X]
    (A : OrbitQuot X → Type v) [∀ q, AddCommGroup (A q)]
    (f g : ∀ q, A q →+ A q)
    (hf : ∀ q a, f q (f q a) = a) (hg : ∀ q a, g q (g q a) = a)
    (hfg : ∀ q a, f q (g q a) = g q (f q a))
    (e : ∀ q, A q ≃+ A (orbitQuotSymm X q))
    (he_inv : ∀ q a, e (orbitQuotSymm X q) (e q a) =
      ((orbitQuotSymm_involutive X q).symm ▸ a : A (orbitQuotSymm X (orbitQuotSymm X q))))
    (he_f : ∀ q a, f (orbitQuotSymm X q) (e q a) = e q (f q a))
    (he_g : ∀ q a, g (orbitQuotSymm X q) (e q a) = e q (g q a)) :
    SymRackModule.{u, v} X where
  fiber x := A (Quotient.mk'' x)
  instAddCommGroup _ := inferInstance
  phi x y := (orbitTransport (A := A) (orbitQuot_act x y).symm).toAddMonoidHom.comp
    (f (Quotient.mk'' x))
  psi _ _ := 0
  eta x := (e (Quotient.mk'' x)).toAddMonoidHom.comp (g (Quotient.mk'' x))
  map_phi_phi x y z a := by
    change orbitTransport _ (f _ (orbitTransport _ (f _ a))) =
      ((Shelf.self_distrib (α := X)).symm ▸ orbitTransport _ (f _ (orbitTransport _ (f _ a))) :
        A (Quotient.mk'' (z ◃ y ◃ x)))
    simp only [orbitTransport_eq_rec, orbit_hom_rec f, orbit_mk_rec, orbit_rec_trans]
  map_phi_psi x y z _ := by
    change orbitTransport _ (f _ 0) =
      ((Shelf.self_distrib (α := X)).symm ▸ (0 : A (Quotient.mk'' ((z ◃ y) ◃ z ◃ x))) :
        A (Quotient.mk'' (z ◃ y ◃ x)))
    rw [map_zero, map_zero, orbit_mk_rec_zero]
  map_eta_eta x a := by
    change e (orbitQuotSymm X (Quotient.mk'' x))
        (g (orbitQuotSymm X (Quotient.mk'' x)) (e (Quotient.mk'' x) (g (Quotient.mk'' x) a))) = _
    rw [he_g, he_inv, hg, orbit_mk_rec]; rfl
  map_eta_phi x y a := by
    have h1e : ∀ {q₁ q₂ : OrbitQuot X} (h : q₁ = q₂) (u : A q₁),
        e q₂ (h ▸ u) = (congrArg (orbitQuotSymm X) h ▸ e q₁ u : A (orbitQuotSymm X q₂)) := by
      rintro q _ rfl _; rfl
    change e (Quotient.mk'' (y ◃ x)) (g (Quotient.mk'' (y ◃ x))
        (orbitTransport (A := A) (orbitQuot_act x y).symm (f (Quotient.mk'' x) a))) =
      ((SymmetricRack.symm_act x y).symm ▸
        orbitTransport (A := A) (orbitQuot_act (SymmetricRack.symm x) y).symm
          (f (Quotient.mk'' (SymmetricRack.symm x))
            (e (Quotient.mk'' x) (g (Quotient.mk'' x) a))) :
        A (Quotient.mk'' (SymmetricRack.symm (y ◃ x))))
    simp only [orbitTransport_eq_rec, orbit_hom_rec g, h1e, orbit_mk_rec, orbit_rec_trans]
    have hlhs : e (Quotient.mk'' x) (g (Quotient.mk'' x) (f (Quotient.mk'' x) a)) =
        f (orbitQuotSymm X (Quotient.mk'' x)) (e (Quotient.mk'' x) (g (Quotient.mk'' x) a)) := by
      rw [he_f, hfg]
    exact congrArg (fun u : A (orbitQuotSymm X (Quotient.mk'' x)) ↦
      (congrArg (orbitQuotSymm X) (orbitQuot_act x y).symm ▸ u :
        A (orbitQuotSymm X (Quotient.mk'' (y ◃ x))))) hlhs
  map_psi_symm x y _ := by
    have hz : ((e (Quotient.mk'' (y ◃ x))).toAddMonoidHom.comp (g (Quotient.mk'' (y ◃ x)))) 0 =
        (0 : A (Quotient.mk'' (SymmetricRack.symm (y ◃ x)))) := map_zero _
    change (0 : A _) = (SymmetricRack.symm_act x y ▸
      (((e (Quotient.mk'' (y ◃ x))).toAddMonoidHom.comp (g (Quotient.mk'' (y ◃ x)))) 0 :
        A (Quotient.mk'' (SymmetricRack.symm (y ◃ x)))) :
      A (Quotient.mk'' (y ◃ SymmetricRack.symm x)))
    rw [hz, orbit_mk_rec_zero]
  map_phi_inv x y a := by
    change orbitTransport _ (f _ (orbitTransport _ (f _ a))) = _
    simp only [orbitTransport_eq_rec, orbit_hom_rec f, orbit_mk_rec, orbit_rec_trans, hf]
  map_psi_act x y z _ := by
    change (0 : A _) =
      ((Shelf.self_distrib (α := X)).symm ▸
        (orbitTransport (A := A) (orbitQuot_act (z ◃ x) (z ◃ y)).symm
          (f (Quotient.mk'' (z ◃ x)) 0) + 0) : A (Quotient.mk'' (z ◃ y ◃ x)))
    rw [map_zero, map_zero, add_zero, orbit_mk_rec_zero]
  map_phi_psi_eta _ _ _ := by
    change orbitTransport _ (f _ 0) = -(0 : A _); rw [map_zero, map_zero, neg_zero]

/-- Counterexample showing that `SymRackModule.ofOrbits` on `SymQuandle.TrivialSwapBool` with
`A q = ℤ`, `f q = -id`, `g q = id`, and `e q = refl` satisfies all hypotheses of `ofOrbits` yet
fails the symmetric quandle module condition (M9). -/
theorem not_isQuandleModule_ofOrbits_counterexample :
    ¬ (ofOrbits SymQuandle.TrivialSwapBool (fun _ ↦ ℤ)
        (fun _ ↦ -AddMonoidHom.id ℤ) (fun _ ↦ AddMonoidHom.id ℤ)
        (fun _ a ↦ neg_neg a) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
        (fun _ ↦ AddEquiv.refl ℤ) (fun _ _ ↦ (const_eq_rec _ _).symm)
        (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)).IsQuandleModule := by
  intro hQ
  have h := hQ (.ofVal false) (1 : ℤ)
  change (-1 : ℤ) + 0 = 1 at h; omega

end OrbitExample

end SymRackModule

/-! ### Symmetric Quandle Module Specializations -/

namespace SymQuandleModule

/-- Trivial homogeneous `SymQuandleModule X` associated to an abelian group `A`. -/
def trivial (X : Type u) [SymmetricQuandle X] (A : Type v) [AddCommGroup A] :
    SymQuandleModule.{u, v} X where
  toSymRackModule := SymRackModule.trivial X A
  map_quandle _ a := (add_zero a).trans (SymRackModule.const_eq_rec _ _).symm

/-- Product-of-automorphisms `SymQuandleModule X` when `α i = refl` (repaired condition (M9)) and
`β i` is a family of involutive automorphisms. -/
def prodAuto (X : Type u) [SymmetricQuandle X] {I : Type w} (G : I → Type v)
    [∀ i, AddCommGroup (G i)] (β : ∀ i, G i ≃+ G i) (hβ : ∀ i x, β i (β i x) = x) :
    SymQuandleModule.{u, max w v} X where
  toSymRackModule := SymRackModule.prodAuto X G (fun i ↦ AddEquiv.refl (G i)) β
    (fun _ _ ↦ rfl) hβ (fun _ _ ↦ rfl)
  map_quandle _ a := (add_zero a).trans (SymRackModule.const_eq_rec _ _).symm

/-- `SymQuandleModule X` on any abelian group `A` satisfying `∀ a : A, 4 • a = 0`, with
`ϕ = -id`, `ψ = 2 • id`, and `η = -id`. -/
def ofFourSMulZero (X : Type u) [SymmetricQuandle X] (A : Type v) [AddCommGroup A]
    (h4 : ∀ a : A, 4 • a = 0) : SymQuandleModule.{u, v} X where
  toSymRackModule := SymRackModule.ofFourSMulZero X A h4
  map_quandle _ a := by
    refine Eq.trans ?_ (SymRackModule.const_eq_rec _ _).symm
    change -a + (2 : ℕ) • a = a; rw [two_nsmul, neg_add_cancel_left]

/-- Orbit-indexed `SymQuandleModule X` when `f q = id` (repaired condition (M9)) and `g q` is a
family of involutive endomorphisms intertwined by `e`. -/
def ofOrbits (X : Type u) [SymmetricQuandle X]
    (A : SymRackModule.OrbitQuot X → Type v) [∀ q, AddCommGroup (A q)]
    (g : ∀ q, A q →+ A q) (hg : ∀ q a, g q (g q a) = a)
    (e : ∀ q, A q ≃+ A (SymRackModule.orbitQuotSymm X q))
    (he_inv : ∀ q a, e (SymRackModule.orbitQuotSymm X q) (e q a) =
      ((SymRackModule.orbitQuotSymm_involutive X q).symm ▸ a :
        A (SymRackModule.orbitQuotSymm X (SymRackModule.orbitQuotSymm X q))))
    (he_g : ∀ q a, g (SymRackModule.orbitQuotSymm X q) (e q a) = e q (g q a)) :
    SymQuandleModule.{u, v} X where
  toSymRackModule := SymRackModule.ofOrbits X A (fun q ↦ AddMonoidHom.id (A q)) g
    (fun _ _ ↦ rfl) hg (fun _ _ ↦ rfl) e he_inv (fun _ _ ↦ rfl) he_g
  map_quandle x a := by
    let a' : A (Quotient.mk'' x) := a
    have hrec : ∀ {x₁ x₂ : X} (hx : x₁ = x₂) (u : A (Quotient.mk'' x₁)),
        ((congrArg (fun t : X ↦ (Quotient.mk'' t : SymRackModule.OrbitQuot X)) hx) ▸ u) =
          (hx ▸ u : A (Quotient.mk'' x₂)) := by rintro _ _ rfl _; rfl
    change SymRackModule.orbitTransport (SymRackModule.orbitQuot_act x x).symm a' + 0 =
      ((Quandle.fix (α := X)).symm ▸ a' : A (Quotient.mk'' (x ◃ x)))
    rw [add_zero, SymRackModule.orbitTransport_eq_rec]
    exact hrec (Quandle.fix (α := X)).symm a'

end SymQuandleModule

/-! ### Intended-Domain Non-Vacuity Benchmarks -/

namespace SymRackModule

/-- Non-vacuity benchmark on `Quandle.Conj (Equiv.Perm (Fin 3))` with `ZMod 4`:
`SymQuandleModule.ofFourSMulZero` is homogeneous with nontrivial fibers, nonzero `ψ`, and
non-identity `η` at `1`. -/
theorem exists_nontrivial_conj_perm_fin3_quandleModule :
    ∃ (M : SymQuandleModule.{0, 0} (Quandle.Conj (Equiv.Perm (Fin 3)))),
      M.toSymRackModule.IsHomogeneous ∧
      (∀ x, Nontrivial (M.fiber x)) ∧
      (∃ x y a, M.psi x y a ≠ 0) ∧
      (∃ a : M.fiber (1 : Quandle.Conj (Equiv.Perm (Fin 3))),
        M.eta 1 a ≠ M.toSymRackModule.transport (by simp) a) := by
  have h4 : ∀ a : ZMod 4, 4 • a = 0 := by decide
  have h01 : (0 : ZMod 4) ≠ 1 := by decide
  refine ⟨SymQuandleModule.ofFourSMulZero _ (ZMod 4) h4,
    isHomogeneous_ofFourSMulZero _ (ZMod 4) h4,
    fun _ ↦ ⟨⟨(0 : ZMod 4), (1 : ZMod 4), h01⟩⟩,
    ⟨1, 1, (1 : ZMod 4), ?_⟩,
    ⟨(1 : ZMod 4), ?_⟩⟩
  · change (2 : ℕ) • (1 : ZMod 4) ≠ 0; decide
  · change -(1 : ZMod 4) ≠ (1 : ZMod 4); decide

/-- Non-vacuity benchmark on `Quandle.Conj (Equiv.Perm (Fin 3))`: assigning `ZMod 2` to the orbit
of `1` and `ZMod 4` to all non-identity orbits via `SymQuandleModule.ofOrbits` yields an
inhomogeneous `SymQuandleModule` whose fibers over `1` and `Equiv.swap 0 1` are non-isomorphic. -/
theorem exists_nontrivial_inhomogeneous_conj_perm_fin3 :
    ∃ (M : SymQuandleModule.{0, 0} (Quandle.Conj (Equiv.Perm (Fin 3)))),
      ¬ M.toSymRackModule.IsHomogeneous ∧
      ∃ x y, IsEmpty (M.fiber x ≃+ M.fiber y) := by
  let Q := Quandle.Conj (Equiv.Perm (Fin 3))
  have hconj_one : ∀ {x y : Q},
      y ∈ MulAction.orbit (Quandle.SymRack.AssociatedGroup Q)ᵐᵒᵖ x →
      ((x : Equiv.Perm (Fin 3)) = 1 ↔ (y : Equiv.Perm (Fin 3)) = 1) := by
    intro x y h
    obtain ⟨c, hc⟩ := Quandle.SymRack.AssociatedGroup.isConj_of_mem_orbit h
    have hc' := congrArg
      (fun w ↦ (Quandle.SymRack.AssociatedGroup.conjToGroupOp (Equiv.Perm (Fin 3)) w).unop) hc
    simp only [map_mul, Quandle.SymRack.AssociatedGroup.conjToGroupOp_of,
      MulOpposite.unop_mul, MulOpposite.unop_op] at hc'
    set g := (Quandle.SymRack.AssociatedGroup.conjToGroupOp (Equiv.Perm (Fin 3)) c).unop
    constructor <;> intro hx
    · rw [hx, one_mul] at hc'; exact mul_left_cancel (hc'.symm.trans (mul_one g).symm)
    · rw [hx, mul_one] at hc'; exact mul_right_cancel (hc'.trans (one_mul g).symm)
  let isOne : OrbitQuot Q → Bool := fun q ↦
    Quotient.liftOn' q (fun x : Q ↦ decide ((x : Equiv.Perm (Fin 3)) = 1)) fun x y h ↦ by
      simp only [decide_eq_decide]; exact (hconj_one h).symm
  let B : Bool → Type := fun b ↦ if b then ZMod 2 else ZMod 4
  have : ∀ b, AddCommGroup (B b) := fun b ↦ by cases b <;> dsimp [B] <;> infer_instance
  let A : OrbitQuot Q → Type := fun q ↦ B (isOne q)
  have hisOne_symm : ∀ q : OrbitQuot Q, isOne (orbitQuotSymm Q q) = isOne q := fun q ↦
    Quotient.inductionOn' q fun x ↦ by
      change decide ((x : Equiv.Perm (Fin 3))⁻¹ = 1) = decide ((x : Equiv.Perm (Fin 3)) = 1); simp
  let castB : ∀ {b₁ b₂ : Bool}, b₁ = b₂ → B b₁ ≃+ B b₂ := fun h ↦ h ▸ AddEquiv.refl (B _)
  have hcastB_apply : ∀ {b₁ b₂ : Bool} (h : b₁ = b₂) (u : B b₁), castB h u = (h ▸ u : B b₂) := by
    rintro b _ rfl _; rfl
  let e : ∀ q : OrbitQuot Q, A q ≃+ A (orbitQuotSymm Q q) := fun q ↦ castB (hisOne_symm q).symm
  have he_inv : ∀ q a, e (orbitQuotSymm Q q) (e q a) =
      ((orbitQuotSymm_involutive Q q).symm ▸ a : A (orbitQuotSymm Q (orbitQuotSymm Q q))) := by
    intro q a
    have hrec : ∀ {q₁ q₂ : OrbitQuot Q} (hq : q₁ = q₂) (u : A q₁),
        (hq ▸ u : A q₂) = ((congrArg isOne hq) ▸ u : B (isOne q₂)) := by rintro q _ rfl _; rfl
    have hcomp : ∀ {b₁ b₂ b₃ : Bool} (h₁ : b₁ = b₂) (h₂ : b₂ = b₃) (u : B b₁),
        (h₂ ▸ (h₁ ▸ u) : B b₃) = ((h₁.trans h₂) ▸ u : B b₃) := by rintro b _ _ rfl rfl _; rfl
    dsimp only [e]; rw [hcastB_apply, hcastB_apply, hcomp, hrec]
  let M : SymQuandleModule.{0, 0} Q :=
    SymQuandleModule.ofOrbits Q A (fun q ↦ AddMonoidHom.id (A q)) (fun _ _ ↦ rfl) e he_inv
      (fun _ _ ↦ rfl)
  have hneq : IsEmpty (M.fiber (1 : Q) ≃+ M.fiber (Equiv.swap (0 : Fin 3) 1 : Q)) := by
    refine ⟨fun eqv ↦ ?_⟩
    have h1 : M.fiber (1 : Q) = ZMod 2 := by
      have : isOne (Quotient.mk'' (1 : Q)) = true := by
        change decide ((1 : Equiv.Perm (Fin 3)) = 1) = true; decide
      exact congrArg B this
    have h2 : M.fiber (Equiv.swap (0 : Fin 3) 1 : Q) = ZMod 4 := by
      have : isOne (Quotient.mk'' (Equiv.swap (0 : Fin 3) 1 : Q)) = false := by
        change decide (Equiv.swap (0 : Fin 3) 1 = 1) = false; decide
      exact congrArg B this
    have eqv' : ZMod 2 ≃ ZMod 4 := (Equiv.cast h1).symm.trans (eqv.toEquiv.trans (Equiv.cast h2))
    exact absurd (Fintype.card_congr eqv') (by decide)
  exact ⟨M, fun hhom ↦ hneq.false (hhom (1 : Q) (Equiv.swap (0 : Fin 3) 1 : Q)).some,
    (1 : Q), (Equiv.swap (0 : Fin 3) 1 : Q), hneq⟩

end SymRackModule

end Papers.arxiv_2401_14143
