module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Spencer Daugherty, "A Hopf algebra
   generalization of the symmetric functions in partially commutative variables",
   arXiv:2412.11013, https://arxiv.org/abs/2412.11013. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.RingTheory.HopfAlgebra.Basic
public import Mathlib.RingTheory.HopfAlgebra.Convolution
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import TauCeti.Algebra.HopfAlgebra.Basic

/-!
# Hopf Algebra Duality

This module formalizes the general Hopf algebra duality framework used throughout Spencer
Daugherty's paper *A Hopf algebra generalization of the symmetric functions in partially
commutative variables* (`arXiv:2412.11013`).

## Main declarations

* `Papers.arxiv_2412_11013.tensorPairing`: the induced bilinear pairing on tensor squares
  `(B ⊗[R] B) →ₗ[R] (A ⊗[R] A) →ₗ[R] R`.
* `Papers.arxiv_2412_11013.IsBialgPairing`: bialgebra pairing axioms relating multiplication
  and unit to comultiplication and counit.
* `Papers.arxiv_2412_11013.IsHopfPairing`: Hopf algebra pairing axioms adding antipode
  adjointness.
* `Papers.arxiv_2412_11013.IsBialgPairing.toIsHopfPairing`: automatic upgrade from a bialgebra
  pairing between Hopf algebras to a Hopf algebra pairing via uniqueness of convolution inverses
  in `WithConv ((B ⊗[R] A) →ₗ[R] R)`.
* `Papers.arxiv_2412_11013.IsAdjoint`: adjointness of linear maps across two bilinear
  pairings.
* `Papers.arxiv_2412_11013.AreDualBases`: dual-basis orthogonality predicate and uniqueness
  lemmas.
* `Papers.arxiv_2412_11013.hopf_dual`: change-of-basis characterization of dual bases for
  row- and column-finite transition matrices (applying directly to infinite-dimensional graded
  bases).
* `Papers.arxiv_2412_11013.hopf_dual_coproduct`: duality between multiplication structure
  constants of one basis and comultiplication structure constants of its dual basis.

## Source correspondence

* Source: `arXiv:2412.11013`, Section "Hopf algebras":
  * `\label{hopf_morph}`: `bialgHom_map_antipode` (delegating to `BialgHomClass.map_antipode` and
    `BialgHomClass.coe_comp_antipode` from `TauCeti.Algebra.HopfAlgebra.Basic`).
  * `\label{hopf_dual_mult}`: `IsBialgPairing`, `IsHopfPairing`, and
    `IsBialgPairing.toIsHopfPairing`.
  * `\label{adjoint}`: `IsAdjoint`.
  * `\label{hopf_dual}`: `AreDualBases`, `AreDualBases.unique_left`, and `hopf_dual`.
  * `\label{hopf_dual_coproduct}`: `hopf_dual_coproduct` and `hopf_dual_coproduct_symm`
    (with algebra-homomorphism comultiplication given by `Bialgebra.comulAlgHom`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_11013

open TensorProduct Coalgebra WithConv
open scoped Coalgebra

section TensorPairing

variable {R A B : Type*} [CommSemiring R] [AddCommMonoid A] [AddCommMonoid B]
  [Module R A] [Module R B]

/-- Induced `R`-bilinear pairing `(B ⊗[R] B) →ₗ[R] (A ⊗[R] A) →ₗ[R] R` sending
`(b₁ ⊗ₜ[R] b₂, a₁ ⊗ₜ[R] a₂)` to `pairing b₁ a₁ * pairing b₂ a₂`. -/
noncomputable def tensorPairing (pairing : B →ₗ[R] A →ₗ[R] R) :
    (B ⊗[R] B) →ₗ[R] (A ⊗[R] A) →ₗ[R] R :=
  TensorProduct.lift <| LinearMap.mk₂ R
    (fun b₁ b₂ ↦ (TensorProduct.lid R R).toLinearMap ∘ₗ
      TensorProduct.map (pairing b₁) (pairing b₂))
    (fun b₁ b₂ b₃ ↦ by
      apply TensorProduct.ext'
      intro a₁ a₂
      simp [add_mul])
    (fun r b₁ b₂ ↦ by
      apply TensorProduct.ext'
      intro a₁ a₂
      simp [mul_assoc])
    (fun b₁ b₂ b₃ ↦ by
      apply TensorProduct.ext'
      intro a₁ a₂
      simp [mul_add])
    (fun r b₁ b₂ ↦ by
      apply TensorProduct.ext'
      intro a₁ a₂
      simp [mul_left_comm])

/-- Evaluation of `tensorPairing` on pure tensors. -/
@[simp, grind =]
theorem tensorPairing_tmul (pairing : B →ₗ[R] A →ₗ[R] R)
    (b₁ b₂ : B) (a₁ a₂ : A) :
    tensorPairing pairing (b₁ ⊗ₜ[R] b₂) (a₁ ⊗ₜ[R] a₂) =
      pairing b₁ a₁ * pairing b₂ a₂ := by
  simp [tensorPairing]

/-- Evaluation of `tensorPairing` on a pure tensor in the first argument as a linear map
on `A ⊗[R] A`. -/
theorem tensorPairing_tmul_left (pairing : B →ₗ[R] A →ₗ[R] R) (b₁ b₂ : B) :
    tensorPairing pairing (b₁ ⊗ₜ[R] b₂) =
      (TensorProduct.lid R R).toLinearMap ∘ₗ TensorProduct.map (pairing b₁) (pairing b₂) := by
  simp [tensorPairing]

/-- Flipping the arguments of `pairing` swaps the arguments of `tensorPairing`. -/
theorem tensorPairing_flip (pairing : B →ₗ[R] A →ₗ[R] R)
    (x : A ⊗[R] A) (y : B ⊗[R] B) :
    tensorPairing pairing.flip x y = tensorPairing pairing y x := by
  induction x using TensorProduct.inductionOn with
  | add x₁ x₂ hx₁ hx₂ => simp [map_add, hx₁, hx₂]
  | tmul a₁ a₂ =>
    induction y using TensorProduct.inductionOn with
    | add y₁ y₂ hy₁ hy₂ => simp [map_add, hy₁, hy₂]
    | tmul b₁ b₂ => simp

/-- Pulling back a pairing along linear maps commutes with `tensorPairing`. -/
private lemma tensorPairing_compl₁₂ {A' B' : Type*} [AddCommMonoid A'] [AddCommMonoid B']
    [Module R A'] [Module R B'] (pairing : B →ₗ[R] A →ₗ[R] R)
    (f : B' →ₗ[R] B) (g : A' →ₗ[R] A) (x : B' ⊗[R] B') (y : A' ⊗[R] A') :
    tensorPairing (pairing.compl₁₂ f g) x y =
      tensorPairing pairing (TensorProduct.map f f x) (TensorProduct.map g g y) := by
  induction x using TensorProduct.inductionOn with
  | add x₁ x₂ hx₁ hx₂ => simp [map_add, hx₁, hx₂]
  | tmul b₁ b₂ =>
    induction y using TensorProduct.inductionOn with
    | add y₁ y₂ hy₁ hy₂ => simp [map_add, hy₁, hy₂]
    | tmul a₁ a₂ => simp

private lemma tensorPairing_tmul_comul_right {ι : Type*} [Coalgebra R A]
    (pairing : B →ₗ[R] A →ₗ[R] R) (b₁ b₂ : B) {a : A} (repr : Coalgebra.Repr R a ι) :
    tensorPairing pairing (b₁ ⊗ₜ[R] b₂) (Coalgebra.comul (R := R) a) =
      ∑ j ∈ repr.index, pairing b₁ (repr.left j) * pairing b₂ (repr.right j) := by
  rw [← repr.eq, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [tensorPairing_tmul]

private lemma tensorPairing_comul_tmul_left {ι : Type*} [Coalgebra R B]
    (pairing : B →ₗ[R] A →ₗ[R] R) {b : B} (repr : Coalgebra.Repr R b ι) (a₁ a₂ : A) :
    tensorPairing pairing (Coalgebra.comul (R := R) b) (a₁ ⊗ₜ[R] a₂) =
      ∑ i ∈ repr.index, pairing (repr.left i) a₁ * pairing (repr.right i) a₂ := by
  rw [← repr.eq, LinearMap.map_sum₂]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [tensorPairing_tmul]

end TensorPairing

section BialgHopfPairing

variable {R A B : Type*} [CommSemiring R] [Semiring A] [Semiring B]

/-- A bilinear pairing `pairing : B →ₗ[R] A →ₗ[R] R` between two `R`-bialgebras is a bialgebra
pairing if multiplication and unit on each factor are dual to comultiplication and counit on the
other factor. -/
structure IsBialgPairing [Bialgebra R A] [Bialgebra R B]
    (pairing : B →ₗ[R] A →ₗ[R] R) : Prop where
  /-- Multiplication in `B` is dual to comultiplication in `A`. -/
  pairing_mul_left : ∀ (b₁ b₂ : B) (a : A),
    pairing (b₁ * b₂) a = tensorPairing pairing (b₁ ⊗ₜ[R] b₂) (Coalgebra.comul (R := R) a)
  /-- The unit `1 : B` pairs with `a` as `Coalgebra.counit a`. -/
  pairing_one_left : ∀ a : A, pairing 1 a = Coalgebra.counit (R := R) a
  /-- Multiplication in `A` is dual to comultiplication in `B`. -/
  pairing_mul_right : ∀ (b : B) (a₁ a₂ : A),
    pairing b (a₁ * a₂) = tensorPairing pairing (Coalgebra.comul (R := R) b) (a₁ ⊗ₜ[R] a₂)
  /-- The unit `1 : A` pairs with `b` as `Coalgebra.counit b`. -/
  pairing_one_right : ∀ b : B, pairing b 1 = Coalgebra.counit (R := R) b

/-- Characterization of `IsBialgPairing` by its four defining identities. -/
@[grind =]
theorem isBialgPairing_iff [Bialgebra R A] [Bialgebra R B]
    (pairing : B →ₗ[R] A →ₗ[R] R) :
    IsBialgPairing pairing ↔
      (∀ (b₁ b₂ : B) (a : A),
        pairing (b₁ * b₂) a = tensorPairing pairing (b₁ ⊗ₜ[R] b₂) (Coalgebra.comul (R := R) a)) ∧
      (∀ a : A, pairing 1 a = Coalgebra.counit (R := R) a) ∧
      (∀ (b : B) (a₁ a₂ : A),
        pairing b (a₁ * a₂) = tensorPairing pairing (Coalgebra.comul (R := R) b) (a₁ ⊗ₜ[R] a₂)) ∧
      (∀ b : B, pairing b 1 = Coalgebra.counit (R := R) b) :=
  ⟨fun h ↦ ⟨h.pairing_mul_left, h.pairing_one_left, h.pairing_mul_right, h.pairing_one_right⟩,
   fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- Flipping the arguments of a bialgebra pairing yields a bialgebra pairing in the opposite
direction. -/
theorem IsBialgPairing.flip [Bialgebra R A] [Bialgebra R B]
    {pairing : B →ₗ[R] A →ₗ[R] R} (h : IsBialgPairing pairing) :
    IsBialgPairing pairing.flip where
  pairing_mul_left a₁ a₂ b := by
    rw [LinearMap.flip_apply, h.pairing_mul_right, tensorPairing_flip]
  pairing_one_left b := by
    rw [LinearMap.flip_apply, h.pairing_one_right]
  pairing_mul_right a b₁ b₂ := by
    rw [LinearMap.flip_apply, h.pairing_mul_left, tensorPairing_flip]
  pairing_one_right a := by
    rw [LinearMap.flip_apply, h.pairing_one_left]

/-- A bilinear pairing between bialgebras is a bialgebra pairing whenever the four defining
identities hold on bases `a` of `A` and `b` of `B`. -/
theorem IsBialgPairing.of_basis {I J : Type*} [Bialgebra R A] [Bialgebra R B]
    {pairing : B →ₗ[R] A →ₗ[R] R}
    (a : Module.Basis I R A) (b : Module.Basis J R B)
    (hmul_left : ∀ j₁ j₂ i,
      pairing (b j₁ * b j₂) (a i) =
        tensorPairing pairing (b j₁ ⊗ₜ[R] b j₂) (Coalgebra.comul (R := R) (a i)))
    (hone_left : ∀ i, pairing 1 (a i) = Coalgebra.counit (R := R) (a i))
    (hmul_right : ∀ j i₁ i₂,
      pairing (b j) (a i₁ * a i₂) =
        tensorPairing pairing (Coalgebra.comul (R := R) (b j)) (a i₁ ⊗ₜ[R] a i₂))
    (hone_right : ∀ j, pairing (b j) 1 = Coalgebra.counit (R := R) (b j)) :
    IsBialgPairing pairing where
  pairing_mul_left b₁ b₂ x := by
    have hlin : pairing.comp (LinearMap.mul' R B) =
        (tensorPairing pairing).compl₂ Coalgebra.comul := by
      refine (b.tensorProduct b).ext fun p ↦ a.ext fun i ↦ ?_
      simp [Module.Basis.tensorProduct_apply', hmul_left p.1 p.2 i]
    exact LinearMap.congr_fun₂ hlin (b₁ ⊗ₜ[R] b₂) x
  pairing_one_left x := by
    have hlin : pairing 1 = Coalgebra.counit (R := R) := a.ext hone_left
    exact LinearMap.congr_fun hlin x
  pairing_mul_right y a₁ a₂ := by
    have hlin : pairing.flip.comp (LinearMap.mul' R A) =
        (tensorPairing pairing.flip).compl₂ Coalgebra.comul := by
      refine (a.tensorProduct a).ext fun p ↦ b.ext fun j ↦ ?_
      simp [Module.Basis.tensorProduct_apply', tensorPairing_flip, hmul_right j p.1 p.2]
    simpa [tensorPairing_flip] using LinearMap.congr_fun₂ hlin (a₁ ⊗ₜ[R] a₂) y
  pairing_one_right y := by
    have hlin : pairing.flip 1 = Coalgebra.counit (R := R) := b.ext hone_right
    exact LinearMap.congr_fun hlin y

/-- A bilinear pairing `pairing : B →ₗ[R] A →ₗ[R] R` between two `R`-Hopf algebras is a Hopf
pairing if it is a bialgebra pairing intertwining the antipodes. -/
structure IsHopfPairing [HopfAlgebra R A] [HopfAlgebra R B]
    (pairing : B →ₗ[R] A →ₗ[R] R) : Prop extends IsBialgPairing pairing where
  /-- The antipode on `B` is adjoint to the antipode on `A` under `pairing`. -/
  pairing_antipode : ∀ (b : B) (a : A),
    pairing (HopfAlgebra.antipode R b) a = pairing b (HopfAlgebra.antipode R a)

/-- Characterization of `IsHopfPairing` by `IsBialgPairing` together with antipode
adjointness. -/
@[grind =]
theorem isHopfPairing_iff [HopfAlgebra R A] [HopfAlgebra R B]
    (pairing : B →ₗ[R] A →ₗ[R] R) :
    IsHopfPairing pairing ↔
      IsBialgPairing pairing ∧
      (∀ (b : B) (a : A),
        pairing (HopfAlgebra.antipode R b) a = pairing b (HopfAlgebra.antipode R a)) :=
  ⟨fun h ↦ ⟨h.toIsBialgPairing, h.pairing_antipode⟩,
   fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- Flipping the arguments of a Hopf pairing yields a Hopf pairing in the opposite direction. -/
theorem IsHopfPairing.flip [HopfAlgebra R A] [HopfAlgebra R B]
    {pairing : B →ₗ[R] A →ₗ[R] R} (h : IsHopfPairing pairing) :
    IsHopfPairing pairing.flip where
  __ := h.toIsBialgPairing.flip
  pairing_antipode a b := by
    simpa using (h.pairing_antipode b a).symm

/-- Every bialgebra pairing between two `R`-Hopf algebras is automatically a Hopf pairing. -/
theorem IsBialgPairing.toIsHopfPairing [HopfAlgebra R A] [HopfAlgebra R B]
    {pairing : B →ₗ[R] A →ₗ[R] R} (h : IsBialgPairing pairing) :
    IsHopfPairing pairing := by
  refine ⟨h, fun b a ↦ ?_⟩
  let p : WithConv ((B ⊗[R] A) →ₗ[R] R) :=
    WithConv.toConv (TensorProduct.lift pairing)
  let pL : WithConv ((B ⊗[R] A) →ₗ[R] R) :=
    WithConv.toConv (TensorProduct.lift (pairing.comp (HopfAlgebra.antipode R)))
  let pR : WithConv ((B ⊗[R] A) →ₗ[R] R) :=
    WithConv.toConv (TensorProduct.lift (pairing.compl₂ (HopfAlgebra.antipode R)))
  have hpL : pL * p = 1 := by
    apply WithConv.ext
    apply TensorProduct.ext'
    intro b' a'
    rw [((ℛ R b').tmul (ℛ R a')).convMul_apply]
    simp only [Coalgebra.Repr.tmul_index, Coalgebra.Repr.tmul_left,
      Coalgebra.Repr.tmul_right, Finset.sum_product]
    have hsum :
        (∑ i ∈ (ℛ R b').index, ∑ j ∈ (ℛ R a').index,
          pL ((ℛ R b').left i ⊗ₜ[R] (ℛ R a').left j) *
            p ((ℛ R b').right i ⊗ₜ[R] (ℛ R a').right j)) =
          ∑ i ∈ (ℛ R b').index,
            pairing (HopfAlgebra.antipode R ((ℛ R b').left i) * (ℛ R b').right i) a' := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [h.pairing_mul_left, tensorPairing_tmul_comul_right pairing _ _ (ℛ R a')]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rfl
    rw [hsum, ← LinearMap.map_sum₂, HopfAlgebra.sum_antipode_mul_eq_algebraMap_counit (ℛ R b')]
    rw [Algebra.algebraMap_eq_smul_one, LinearMap.map_smul₂, h.pairing_one_left]
    simp [smul_eq_mul, mul_comm]
  have hpR : p * pR = 1 := by
    apply WithConv.ext
    apply TensorProduct.ext'
    intro b' a'
    rw [((ℛ R b').tmul (ℛ R a')).convMul_apply]
    simp only [Coalgebra.Repr.tmul_index, Coalgebra.Repr.tmul_left,
      Coalgebra.Repr.tmul_right, Finset.sum_product_right]
    have hsum :
        (∑ j ∈ (ℛ R a').index, ∑ i ∈ (ℛ R b').index,
          p ((ℛ R b').left i ⊗ₜ[R] (ℛ R a').left j) *
            pR ((ℛ R b').right i ⊗ₜ[R] (ℛ R a').right j)) =
          ∑ j ∈ (ℛ R a').index,
            pairing b' ((ℛ R a').left j * HopfAlgebra.antipode R ((ℛ R a').right j)) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [h.pairing_mul_right, tensorPairing_comul_tmul_left pairing (ℛ R b')]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rfl
    rw [hsum, ← map_sum, HopfAlgebra.sum_mul_antipode_eq_algebraMap_counit (ℛ R a')]
    rw [Algebra.algebraMap_eq_smul_one, map_smul, h.pairing_one_right]
    simp [smul_eq_mul]
  have heq : pL = pR := left_inv_eq_right_inv hpL hpR
  have hval := DFunLike.congr_fun (congrArg WithConv.ofConv heq) (b ⊗ₜ[R] a)
  simpa [pL, pR] using hval

/-- Any bialgebra pairing between two `R`-Hopf algebras intertwines their antipodes. -/
theorem IsBialgPairing.pairing_antipode [HopfAlgebra R A] [HopfAlgebra R B]
    {pairing : B →ₗ[R] A →ₗ[R] R} (h : IsBialgPairing pairing) (b : B) (a : A) :
    pairing (HopfAlgebra.antipode R b) a = pairing b (HopfAlgebra.antipode R a) :=
  h.toIsHopfPairing.pairing_antipode b a

/-- Pulling back a bialgebra pairing along bialgebra homomorphisms yields a bialgebra pairing. -/
theorem IsBialgPairing.comp_bialgHom {A' B' : Type*} [Semiring A'] [Semiring B']
    [Bialgebra R A] [Bialgebra R B] [Bialgebra R A'] [Bialgebra R B']
    {pairing : B →ₗ[R] A →ₗ[R] R} (h : IsBialgPairing pairing)
    (f : B' →ₐc[R] B) (g : A' →ₐc[R] A) :
    IsBialgPairing (pairing.compl₁₂ (f : B' →ₗ[R] B) (g : A' →ₗ[R] A)) where
  pairing_mul_left b₁ b₂ a := by
    rw [LinearMap.compl₁₂_apply, BialgHom.coe_toLinearMap, BialgHom.coe_toLinearMap,
      map_mul, h.pairing_mul_left, tensorPairing_compl₁₂,
      CoalgHomClass.map_comp_comul_apply g a, TensorProduct.map_tmul]
    rfl
  pairing_one_left a := by
    rw [LinearMap.compl₁₂_apply, BialgHom.coe_toLinearMap, BialgHom.coe_toLinearMap,
      map_one f, h.pairing_one_left, CoalgHomClass.counit_comp_apply]
  pairing_mul_right b a₁ a₂ := by
    rw [LinearMap.compl₁₂_apply, BialgHom.coe_toLinearMap, BialgHom.coe_toLinearMap,
      map_mul, h.pairing_mul_right, tensorPairing_compl₁₂,
      CoalgHomClass.map_comp_comul_apply f b, TensorProduct.map_tmul]
    rfl
  pairing_one_right b := by
    rw [LinearMap.compl₁₂_apply, BialgHom.coe_toLinearMap, BialgHom.coe_toLinearMap,
      map_one g, h.pairing_one_right, CoalgHomClass.counit_comp_apply]

/-- Pulling back a Hopf pairing along bialgebra homomorphisms yields a Hopf pairing. -/
theorem IsHopfPairing.comp_bialgHom {A' B' : Type*} [Semiring A'] [Semiring B']
    [HopfAlgebra R A] [HopfAlgebra R B] [HopfAlgebra R A'] [HopfAlgebra R B']
    {pairing : B →ₗ[R] A →ₗ[R] R} (h : IsHopfPairing pairing)
    (f : B' →ₐc[R] B) (g : A' →ₐc[R] A) :
    IsHopfPairing (pairing.compl₁₂ (f : B' →ₗ[R] B) (g : A' →ₗ[R] A)) where
  __ := h.toIsBialgPairing.comp_bialgHom f g
  pairing_antipode b a := by
    rw [LinearMap.compl₁₂_apply, LinearMap.compl₁₂_apply, BialgHom.coe_toLinearMap,
      BialgHom.coe_toLinearMap, BialgHomClass.map_antipode f b,
      BialgHomClass.map_antipode g a]
    exact h.pairing_antipode (f b) (g a)

end BialgHopfPairing

section Adjoint

variable {R A₁ B₁ A₂ B₂ : Type*} [CommSemiring R]
  [AddCommMonoid A₁] [AddCommMonoid B₁] [AddCommMonoid A₂] [AddCommMonoid B₂]
  [Module R A₁] [Module R B₁] [Module R A₂] [Module R B₂]

/-- A linear map `f : B₁ →ₗ[R] B₂` is adjoint to `g : A₂ →ₗ[R] A₁` with respect to pairings
`p₁ : B₁ →ₗ[R] A₁ →ₗ[R] R` and `p₂ : B₂ →ₗ[R] A₂ →ₗ[R] R` if
`p₂ (f b) a = p₁ b (g a)` for all `b : B₁` and `a : A₂`. -/
@[expose] def IsAdjoint (p₁ : B₁ →ₗ[R] A₁ →ₗ[R] R) (p₂ : B₂ →ₗ[R] A₂ →ₗ[R] R)
    (f : B₁ →ₗ[R] B₂) (g : A₂ →ₗ[R] A₁) : Prop :=
  ∀ (b : B₁) (a : A₂), p₂ (f b) a = p₁ b (g a)

/-- Characterization of `IsAdjoint` by pointwise equality. -/
@[grind =]
theorem isAdjoint_iff (p₁ : B₁ →ₗ[R] A₁ →ₗ[R] R) (p₂ : B₂ →ₗ[R] A₂ →ₗ[R] R)
    (f : B₁ →ₗ[R] B₂) (g : A₂ →ₗ[R] A₁) :
    IsAdjoint p₁ p₂ f g ↔ ∀ (b : B₁) (a : A₂), p₂ (f b) a = p₁ b (g a) :=
  Iff.rfl

/-- Adjointness of linear maps may be checked on bases of `B₁` and `A₂`. -/
theorem isAdjoint_iff_basis {I J : Type*}
    (p₁ : B₁ →ₗ[R] A₁ →ₗ[R] R) (p₂ : B₂ →ₗ[R] A₂ →ₗ[R] R)
    (f : B₁ →ₗ[R] B₂) (g : A₂ →ₗ[R] A₁)
    (b : Module.Basis I R B₁) (a : Module.Basis J R A₂) :
    IsAdjoint p₁ p₂ f g ↔ ∀ i j, p₂ (f (b i)) (a j) = p₁ (b i) (g (a j)) := by
  refine ⟨fun h i j ↦ h (b i) (a j), fun h x y ↦ ?_⟩
  have hlin : p₂.comp f = p₁.compl₂ g :=
    b.ext fun i ↦ a.ext fun j ↦ h i j
  exact LinearMap.congr_fun₂ hlin x y

/-- The identity map is self-adjoint with respect to any pairing. -/
theorem IsAdjoint.id (p : B₁ →ₗ[R] A₁ →ₗ[R] R) :
    IsAdjoint p p LinearMap.id LinearMap.id :=
  fun _ _ ↦ rfl

/-- Composition of adjoint linear maps is adjoint in reverse order. -/
theorem IsAdjoint.comp {A₃ B₃ : Type*} [AddCommMonoid A₃] [AddCommMonoid B₃]
    [Module R A₃] [Module R B₃]
    {p₁ : B₁ →ₗ[R] A₁ →ₗ[R] R} {p₂ : B₂ →ₗ[R] A₂ →ₗ[R] R} {p₃ : B₃ →ₗ[R] A₃ →ₗ[R] R}
    {f₁ : B₁ →ₗ[R] B₂} {f₂ : B₂ →ₗ[R] B₃} {g₁ : A₂ →ₗ[R] A₁} {g₂ : A₃ →ₗ[R] A₂}
    (hf₁ : IsAdjoint p₁ p₂ f₁ g₁) (hf₂ : IsAdjoint p₂ p₃ f₂ g₂) :
    IsAdjoint p₁ p₃ (f₂ ∘ₗ f₁) (g₁ ∘ₗ g₂) := fun b a ↦ by
  simp only [LinearMap.comp_apply]
  exact (hf₂ (f₁ b) a).trans (hf₁ b (g₂ a))

end Adjoint

section DualBases

variable {R A B I : Type*} [CommSemiring R] [AddCommMonoid A] [AddCommMonoid B]
  [Module R A] [Module R B]

/-- Two `I`-indexed families `b : I → B` and `a : I → A` are dual with respect to a bilinear
pairing `pairing : B →ₗ[R] A →ₗ[R] R` if `pairing (b i) (a j)` equals `1` when `i = j` and `0`
otherwise. -/
@[expose] def AreDualBases (pairing : B →ₗ[R] A →ₗ[R] R) (b : I → B) (a : I → A)
    [DecidableEq I] : Prop :=
  ∀ i j, pairing (b i) (a j) = if i = j then 1 else 0

/-- Characterization of `AreDualBases` by the Kronecker delta condition. -/
@[grind =]
theorem areDualBases_iff (pairing : B →ₗ[R] A →ₗ[R] R) (b : I → B) (a : I → A)
    [DecidableEq I] :
    AreDualBases pairing b a ↔ ∀ i j, pairing (b i) (a j) = if i = j then 1 else 0 :=
  Iff.rfl

theorem AreDualBases.apply {pairing : B →ₗ[R] A →ₗ[R] R} {b : I → B} {a : I → A}
    [DecidableEq I] (h : AreDualBases pairing b a) (i j : I) :
    pairing (b i) (a j) = if i = j then 1 else 0 :=
  h i j

@[simp]
theorem AreDualBases.apply_self {pairing : B →ₗ[R] A →ₗ[R] R} {b : I → B} {a : I → A}
    [DecidableEq I] (h : AreDualBases pairing b a) (i : I) :
    pairing (b i) (a i) = 1 := by
  simp [h i i]

theorem AreDualBases.apply_ne {pairing : B →ₗ[R] A →ₗ[R] R} {b : I → B} {a : I → A}
    [DecidableEq I] (h : AreDualBases pairing b a) {i j : I} (hij : i ≠ j) :
    pairing (b i) (a j) = 0 := by
  simp [h i j, hij]

/-- Flipping a dual pair of families yields a dual pair for the flipped pairing. -/
theorem AreDualBases.flip {pairing : B →ₗ[R] A →ₗ[R] R} {b : I → B} {a : I → A}
    [DecidableEq I] (h : AreDualBases pairing b a) :
    AreDualBases pairing.flip a b := fun i j ↦ by
  rw [LinearMap.flip_apply, h j i]
  by_cases hij : i = j <;> simp [hij, Ne.symm]

/-- A family having a dual family under an `R`-bilinear pairing is `R`-linearly independent. -/
theorem AreDualBases.linearIndependent_left {pairing : B →ₗ[R] A →ₗ[R] R} {b : I → B} {a : I → A}
    [DecidableEq I] (h : AreDualBases pairing b a) :
    LinearIndependent R b := by
  rw [linearIndependent_iffₛ]
  intro l₁ l₂ hl
  ext i
  have hp : pairing (Finsupp.linearCombination R b l₁) (a i) =
      pairing (Finsupp.linearCombination R b l₂) (a i) := by
    rw [hl]
  have heval : ∀ l : I →₀ R,
      pairing (Finsupp.linearCombination R b l) (a i) = l i := fun l ↦ by
    rw [Finsupp.linearCombination_apply, Finsupp.sum, LinearMap.map_sum₂]
    trans ∑ j ∈ l.support, if j = i then l j else 0
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [LinearMap.map_smul₂, smul_eq_mul, h j i]
      split_ifs <;> simp
    · simp
  rw [heval l₁, heval l₂] at hp
  exact hp

/-- Right-hand counterpart of `AreDualBases.linearIndependent_left`. -/
theorem AreDualBases.linearIndependent_right {pairing : B →ₗ[R] A →ₗ[R] R} {b : I → B} {a : I → A}
    [DecidableEq I] (h : AreDualBases pairing b a) :
    LinearIndependent R a :=
  h.flip.linearIndependent_left

/-- Coordinate extraction in a basis `b` of `B` using a dual family `a` in `A`. -/
theorem AreDualBases.repr_right {pairing : B →ₗ[R] A →ₗ[R] R}
    {b : Module.Basis I R B} {a : I → A} [DecidableEq I]
    (h : AreDualBases pairing b a) (y : B) (j : I) :
    b.repr y j = pairing y (a j) := by
  have hy : y = ∑ i ∈ (b.repr y).support, b.repr y i • b i :=
    (b.linearCombination_repr y).symm
  have hsum : pairing (∑ i ∈ (b.repr y).support, b.repr y i • b i) (a j) =
      ∑ i ∈ (b.repr y).support, if i = j then b.repr y i else 0 := by
    rw [LinearMap.map_sum₂]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← LinearMap.flip_apply, map_smul, LinearMap.flip_apply, smul_eq_mul, h i j]
    split_ifs <;> simp
  conv_rhs => rw [hy]
  rw [hsum, Finset.sum_ite_eq']
  split_ifs with hj
  · rfl
  · exact Finsupp.notMem_support_iff.mp hj

/-- Coordinate extraction in a basis `a` of `A` using a dual family `b` in `B`. -/
theorem AreDualBases.repr_left {pairing : B →ₗ[R] A →ₗ[R] R}
    {b : I → B} {a : Module.Basis I R A} [DecidableEq I]
    (h : AreDualBases pairing b a) (x : A) (i : I) :
    a.repr x i = pairing (b i) x :=
  h.flip.repr_right x i

/-- A basis `b` of `B` dual to `a : I → A` is the unique family in `B` dual to `a`. -/
theorem AreDualBases.unique_left {pairing : B →ₗ[R] A →ₗ[R] R}
    {b : Module.Basis I R B} {b' : I → B} {a : I → A} [DecidableEq I]
    (h : AreDualBases pairing b a) (h' : AreDualBases pairing b' a) :
    b' = b := by
  ext i
  apply b.ext_elem
  intro j
  rw [h.repr_right (b' i) j, h' i j, b.repr_self_apply]

/-- A basis `a` of `A` dual to `b : I → B` is the unique family in `A` dual to `b`. -/
theorem AreDualBases.unique_right {pairing : B →ₗ[R] A →ₗ[R] R}
    {b : I → B} {a : Module.Basis I R A} {a' : I → A} [DecidableEq I]
    (h : AreDualBases pairing b a) (h' : AreDualBases pairing b a') :
    a' = a :=
  h.flip.unique_left h'.flip

/-- Tensor products of dual families are dual under `tensorPairing`. -/
theorem AreDualBases.tensorProduct {pairing : B →ₗ[R] A →ₗ[R] R}
    {b : I → B} {a : I → A} [DecidableEq I]
    (h : AreDualBases pairing b a) :
    AreDualBases (tensorPairing pairing)
      (fun p : I × I ↦ b p.1 ⊗ₜ[R] b p.2)
      (fun p : I × I ↦ a p.1 ⊗ₜ[R] a p.2) := by
  intro p q
  rw [tensorPairing_tmul, h p.1 q.1, h p.2 q.2]
  by_cases h1 : p.1 = q.1 <;> by_cases h2 : p.2 = q.2 <;>
    simp [Prod.ext_iff, h1, h2]

/-- Tensor-product bases built from dual bases are dual under `tensorPairing`. -/
theorem AreDualBases.tensorProduct_basis {pairing : B →ₗ[R] A →ₗ[R] R}
    {b : Module.Basis I R B} {a : Module.Basis I R A} [DecidableEq I]
    (h : AreDualBases pairing b a) :
    AreDualBases (tensorPairing pairing) (b.tensorProduct b) (a.tensorProduct a) := by
  intro p q
  rw [Module.Basis.tensorProduct_apply', Module.Basis.tensorProduct_apply']
  exact h.tensorProduct p q

/-- Canonical bilinear pairing between two modules equipped with `I`-indexed bases, defined so
that the given bases are dual. -/
noncomputable def basisPairing (b : Module.Basis I R B) (a : Module.Basis I R A) :
    B →ₗ[R] A →ₗ[R] R :=
  b.constr R a.coord

@[simp]
theorem basisPairing_basis_left (b : Module.Basis I R B) (a : Module.Basis I R A) (i : I) :
    basisPairing b a (b i) = a.coord i := by
  simp [basisPairing]

theorem areDualBases_basisPairing (b : Module.Basis I R B) (a : Module.Basis I R A)
    [DecidableEq I] :
    AreDualBases (basisPairing b a) b a := by
  intro i j
  rw [basisPairing_basis_left, Module.Basis.coord_apply, a.repr_self_apply]
  rcases eq_or_ne i j with rfl | hij
  · simp
  · simp [hij, hij.symm]

end DualBases

section HopfDual

private lemma basis_sum_eq_of_repr {R M I : Type*} [CommSemiring R] [AddCommMonoid M]
    [Module R M]
    (b : Module.Basis I R M) {x : M} {s : Finset I} {f : I → R}
    (hcoeff : ∀ i, b.repr x i = f i)
    (hs : ∀ i, i ∉ s → f i = 0) :
    x = ∑ i ∈ s, f i • b i := by
  have hsupp : (b.repr x).support ⊆ s := by
    intro i hi
    by_contra his
    rw [Finsupp.mem_support_iff, hcoeff i] at hi
    exact hi (hs i his)
  calc x
      = Finsupp.linearCombination R b (b.repr x) := (b.linearCombination_repr x).symm
    _ = ∑ i ∈ (b.repr x).support, b.repr x i • b i := rfl
    _ = ∑ i ∈ s, b.repr x i • b i :=
        Finset.sum_subset hsupp fun i _ hi ↦ by
          simp only [Finsupp.notMem_support_iff.mp hi, zero_smul]
    _ = ∑ i ∈ s, f i • b i :=
        Finset.sum_congr rfl fun i _ ↦ by rw [hcoeff i]

/-- Change-of-basis characterization of dual bases: if `(d, c)` are dual bases of `B` and `A`
and `a` expands in `c` via a row- and column-finite matrix `k`, then `b` is dual to `a` if and
only if `d` expands in `b` via the transpose matrix. -/
theorem hopf_dual {R A B I : Type*} [CommSemiring R] [AddCommMonoid A] [AddCommMonoid B]
    [Module R A] [Module R B] [DecidableEq I]
    (pairing : B →ₗ[R] A →ₗ[R] R)
    (c : Module.Basis I R A) (d : Module.Basis I R B)
    (a : Module.Basis I R A) (b : Module.Basis I R B)
    (hdc : AreDualBases pairing d c)
    (s t : I → Finset I) (k : I → I → R)
    (hs : ∀ i j, j ∉ s i → k i j = 0)
    (ht : ∀ i j, i ∉ t j → k i j = 0)
    (ha : ∀ i, a i = ∑ j ∈ s i, k i j • c j) :
    AreDualBases pairing b a ↔ ∀ j, d j = ∑ i ∈ t j, k i j • b i := by
  have hpair_da : ∀ m l, pairing (d m) (a l) = k l m := by
    intro m l
    rw [ha l, map_sum]
    trans ∑ n ∈ s l, if m = n then k l n else 0
    · refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [map_smul, smul_eq_mul, hdc m n]
      split_ifs <;> simp
    · rw [Finset.sum_ite_eq]
      split_ifs with hm
      · rfl
      · exact (hs l m hm).symm
  constructor
  · intro hba j
    exact basis_sum_eq_of_repr b (fun i ↦ by rw [hba.repr_right (d j) i, hpair_da j i])
      fun i hi ↦ ht i j hi
  · intro hd i l
    have hbd : ∀ m r, b.repr (d m) r = k r m := by
      intro m r
      rw [← Module.Basis.coord_apply, hd m, map_sum]
      trans ∑ q ∈ t m, if q = r then k q m else 0
      · refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [map_smul, smul_eq_mul, Module.Basis.coord_apply, Module.Basis.repr_self_apply]
        split_ifs <;> simp
      · rw [Finset.sum_ite_eq']
        split_ifs with hr
        · rfl
        · exact (ht r m hr).symm
    have horth : (∑ m ∈ (d.repr (b i)).support, d.repr (b i) m * k l m) =
        if i = l then 1 else 0 := by
      have hbi : b.coord l (b i) = if i = l then 1 else 0 := by
        rw [Module.Basis.coord_apply, b.repr_self_apply]
      rw [← hbi]
      have hrep : b i = ∑ m ∈ (d.repr (b i)).support, d.repr (b i) m • d m :=
        (d.linearCombination_repr (b i)).symm
      conv_rhs => rw [hrep]
      rw [map_sum (b.coord l)]
      symm
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [map_smul, smul_eq_mul, Module.Basis.coord_apply, hbd m l]
    rw [← horth]
    have hrep : b i = ∑ m ∈ (d.repr (b i)).support, d.repr (b i) m • d m :=
      (d.linearCombination_repr (b i)).symm
    conv_lhs => rw [hrep]
    rw [LinearMap.map_sum₂]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [LinearMap.map_smul₂, smul_eq_mul, hpair_da m l]

/-- Coefficient formula for the comultiplication of a dual basis element in a bialgebra
pairing. -/
theorem IsBialgPairing.tensorProduct_repr_comul {R A B I : Type*} [CommSemiring R]
    [Semiring A] [Semiring B] [Bialgebra R A] [Bialgebra R B] [DecidableEq I]
    {pairing : B →ₗ[R] A →ₗ[R] R} (hp : IsBialgPairing pairing)
    {a : I → A} {b : Module.Basis I R B} (hba : AreDualBases pairing b a)
    (i j k : I) :
    (b.tensorProduct b).repr (Coalgebra.comul (R := R) (b i)) (j, k) =
      pairing (b i) (a j * a k) := by
  have htp : AreDualBases (tensorPairing pairing) (b.tensorProduct b)
      (fun p : I × I ↦ a p.1 ⊗ₜ[R] a p.2) := by
    intro p q
    rw [Module.Basis.tensorProduct_apply']
    exact hba.tensorProduct p q
  rw [htp.repr_right _ (j, k)]
  simp only [hp.pairing_mul_right]

/-- Forward implication of `hopf_dual_coproduct` requiring only finite support for the
multiplication expansion in `A`; the coalgebraic finiteness on `B` follows automatically from
`(b.tensorProduct b).repr`. -/
theorem hopf_dual_coproduct_of_mul {R A B I : Type*} [CommSemiring R] [Semiring A] [Semiring B]
    [Bialgebra R A] [Bialgebra R B] [DecidableEq I]
    {pairing : B →ₗ[R] A →ₗ[R] R} (hp : IsBialgPairing pairing)
    (a : Module.Basis I R A) (b : Module.Basis I R B)
    (hba : AreDualBases pairing b a)
    (i : I) {t : Finset (I × I)}
    (ht : ∀ p : I × I, p ∉ t → pairing (b i) (a p.1 * a p.2) = 0) :
    Coalgebra.comul (R := R) (b i) =
      ∑ p ∈ t, pairing (b i) (a p.1 * a p.2) • (b p.1 ⊗ₜ[R] b p.2) := by
  have hrep : Coalgebra.comul (R := R) (b i) =
      ∑ p ∈ t, pairing (b i) (a p.1 * a p.2) • ((b.tensorProduct b) p) :=
    basis_sum_eq_of_repr (b.tensorProduct b)
      (fun p ↦ hp.tensorProduct_repr_comul hba i p.1 p.2) ht
  refine hrep.trans (Finset.sum_congr rfl fun p _ ↦ ?_)
  rw [Module.Basis.tensorProduct_apply']

/-- Backward implication of `hopf_dual_coproduct` requiring only finite support for the
comultiplication expansion in `B`. -/
theorem hopf_dual_coproduct_of_comul {R A B I : Type*} [CommSemiring R] [Semiring A] [Semiring B]
    [Bialgebra R A] [Bialgebra R B] [DecidableEq I]
    {pairing : B →ₗ[R] A →ₗ[R] R} (hp : IsBialgPairing pairing)
    (a : Module.Basis I R A) (b : Module.Basis I R B)
    (hba : AreDualBases pairing b a)
    (t : I → Finset (I × I)) (c : I → I → I → R)
    (ht : ∀ i j k, (j, k) ∉ t i → c i j k = 0)
    (hcomul : ∀ i, Coalgebra.comul (R := R) (b i) =
      ∑ p ∈ t i, c i p.1 p.2 • (b p.1 ⊗ₜ[R] b p.2))
    {s : I → I → Finset I}
    (hs : ∀ i j k, i ∉ s j k → c i j k = 0)
    (j k : I) :
    a j * a k = ∑ i ∈ s j k, c i j k • a i := by
  refine basis_sum_eq_of_repr a (fun i ↦ ?_) (fun i hi ↦ hs i j k hi)
  rw [hba.repr_left (a j * a k) i, hp.pairing_mul_right, hcomul i, LinearMap.map_sum₂]
  trans ∑ p ∈ t i, if p = (j, k) then c i p.1 p.2 else 0
  · refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [LinearMap.map_smul₂, smul_eq_mul, hba.tensorProduct p (j, k)]
    split_ifs <;> simp
  · rw [Finset.sum_ite_eq']
    split_ifs with hjk
    · rfl
    · exact (ht i j k hjk).symm

/-- Duality between the multiplication structure constants of a basis `a` of `A` and the
comultiplication structure constants of its dual basis `b` of `B`. -/
theorem hopf_dual_coproduct {R A B I : Type*} [CommSemiring R] [Semiring A] [Semiring B]
    [Bialgebra R A] [Bialgebra R B] [DecidableEq I]
    {pairing : B →ₗ[R] A →ₗ[R] R} (hp : IsBialgPairing pairing)
    (a : Module.Basis I R A) (b : Module.Basis I R B)
    (hba : AreDualBases pairing b a)
    (s : I → I → Finset I) (t : I → Finset (I × I)) (c : I → I → I → R)
    (hs : ∀ i j k, i ∉ s j k → c i j k = 0)
    (ht : ∀ i j k, (j, k) ∉ t i → c i j k = 0) :
    (∀ j k, a j * a k = ∑ i ∈ s j k, c i j k • a i) ↔
      (∀ i, Coalgebra.comul (R := R) (b i) =
        ∑ p ∈ t i, c i p.1 p.2 • (b p.1 ⊗ₜ[R] b p.2)) := by
  constructor
  · intro hmul i
    have hcoeff : ∀ p : I × I, pairing (b i) (a p.1 * a p.2) = c i p.1 p.2 := by
      rintro ⟨j, k⟩
      rw [hmul j k, map_sum]
      trans ∑ l ∈ s j k, if i = l then c l j k else 0
      · refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [map_smul, smul_eq_mul, hba i l]
        split_ifs <;> simp
      · rw [Finset.sum_ite_eq]
        split_ifs with hi
        · rfl
        · exact (hs i j k hi).symm
    have hres := hopf_dual_coproduct_of_mul hp a b hba i (t := t i) fun p hpt ↦ by
      rw [hcoeff p]
      exact ht i p.1 p.2 hpt
    refine hres.trans (Finset.sum_congr rfl fun p _ ↦ ?_)
    rw [hcoeff p]
  · intro hcomul j k
    exact hopf_dual_coproduct_of_comul hp a b hba t c ht hcomul hs j k

/-- Symmetric form of `hopf_dual_coproduct` exchanging multiplication in `B` and comultiplication
in `A`. -/
theorem hopf_dual_coproduct_symm {R A B I : Type*} [CommSemiring R] [Semiring A] [Semiring B]
    [Bialgebra R A] [Bialgebra R B] [DecidableEq I]
    {pairing : B →ₗ[R] A →ₗ[R] R} (hp : IsBialgPairing pairing)
    (a : Module.Basis I R A) (b : Module.Basis I R B)
    (hba : AreDualBases pairing b a)
    (s : I → I → Finset I) (t : I → Finset (I × I)) (c : I → I → I → R)
    (hs : ∀ i j k, i ∉ s j k → c i j k = 0)
    (ht : ∀ i j k, (j, k) ∉ t i → c i j k = 0) :
    (∀ j k, b j * b k = ∑ i ∈ s j k, c i j k • b i) ↔
      (∀ i, Coalgebra.comul (R := R) (a i) =
        ∑ p ∈ t i, c i p.1 p.2 • (a p.1 ⊗ₜ[R] a p.2)) :=
  hopf_dual_coproduct hp.flip b a hba.flip s t c hs ht

/-- Any bialgebra homomorphism `φ : A →ₐc[R] B` between `R`-Hopf algebras commutes with the
antipodes (`main.tex` Corollary L279). -/
theorem bialgHom_map_antipode {R A B : Type*} [CommSemiring R]
    [Semiring A] [Semiring B] [HopfAlgebra R A] [HopfAlgebra R B]
    (φ : A →ₐc[R] B) (a : A) :
    φ (HopfAlgebra.antipode R a) = HopfAlgebra.antipode R (φ a) :=
  BialgHomClass.map_antipode φ a

end HopfDual

end Papers.arxiv_2412_11013
