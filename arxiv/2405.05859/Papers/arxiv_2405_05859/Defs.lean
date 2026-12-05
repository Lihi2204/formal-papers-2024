module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Amir Fernández Ouaridi, Rosa María Navarro, and David A. Towers, "Abelian Subalgebras and Ideals of
Maximal Dimension in Poisson algebras", arXiv:2405.05859, https://arxiv.org/abs/2405.05859
(Journal of Algebra, 2024, https://doi.org/10.1016/j.jalgebra.2024.07.032). Original paper
copyright (c) 2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Papers.arxiv_2405_05859.Basic

import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.Order.Lattice.Nat

/-!
# Poisson Quotients, Equivalences, and Abelian Dimension Invariants

Quotient algebras, structure-preserving equivalences, and maximal abelian dimension invariants for
finite-dimensional Lie and Poisson algebras:
- Quotients of a Poisson algebra by a Poisson ideal (`PoissonAlgebra.Quotient`).
- Poisson equivalences (`PoissonEquiv`) and induced Lie algebra equivalences (`toLieEquiv`).
- Maximal abelian subalgebra and ideal dimension invariants `LieAlgebra.alpha`, `LieAlgebra.beta`,
  and `PoissonAlgebra.alpha`, `PoissonAlgebra.beta`, `PoissonAlgebra.alphaA`,
  `PoissonAlgebra.betaA`, `PoissonAlgebra.alphaL`, `PoissonAlgebra.betaL`, together with basic
  inequalities, Lie-part identifications, and invariance under `PoissonEquiv`.

## Main declarations

- `PoissonAlgebra.Quotient`, `PoissonAlgebra.quotientBracket`,
  `PoissonAlgebra.Quotient.isPoissonBracket_quotientBracket`
- `PoissonEquiv`, `PoissonEquiv.refl`, `PoissonEquiv.symm`, `PoissonEquiv.trans`,
  `PoissonEquiv.toLieEquiv`
- `LieAlgebra.alpha`, `LieAlgebra.beta`, `LieAlgebra.alpha_congr`, `LieAlgebra.beta_congr`
- `PoissonAlgebra.alpha`, `PoissonAlgebra.beta`, `PoissonAlgebra.alphaA`, `PoissonAlgebra.betaA`,
  `PoissonAlgebra.alphaL`, `PoissonAlgebra.betaL`
- `PoissonAlgebra.alpha_congr`, `PoissonAlgebra.beta_congr`, `PoissonAlgebra.alphaA_congr`,
  `PoissonAlgebra.betaA_congr`, `PoissonAlgebra.alphaL_congr`, `PoissonAlgebra.betaL_congr`

## Source correspondence

- Poisson algebra quotients (Section 3): `PoissonAlgebra.Quotient`,
  `PoissonAlgebra.Quotient.isPoissonBracket_quotientBracket`.
- Section 4 abelian dimension invariants and elementary inequalities: `PoissonAlgebra.alpha`,
  `PoissonAlgebra.beta`, `PoissonAlgebra.alphaA`, `PoissonAlgebra.betaA`,
  `PoissonAlgebra.alphaL`, `PoissonAlgebra.betaL`, `PoissonAlgebra.beta_le_alpha`,
  `PoissonAlgebra.alpha_le_alphaA`, `PoissonAlgebra.alpha_le_alphaL`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_05859

namespace PoissonAlgebra

/-- Quotient of a Poisson algebra `P` by a submodule `I`, wrapped as a distinct structure so that
its induced ring and bracket instances avoid diamonds on `P ⧸ I`. -/
@[ext]
structure Quotient {R P : Type*} [CommRing R] [NonUnitalCommRing P] [Module R P]
    (I : Submodule R P) where
  /-- The underlying element of `P ⧸ I`. -/
  toQuot : P ⧸ I

namespace Quotient

section Ring

variable {R P : Type*} [CommRing R] [NonUnitalCommRing P] [Module R P] {I : Submodule R P}
instance : Zero (Quotient I) := ⟨⟨0⟩⟩
instance : Add (Quotient I) := ⟨fun x y ↦ ⟨x.toQuot + y.toQuot⟩⟩
instance : Neg (Quotient I) := ⟨fun x ↦ ⟨-x.toQuot⟩⟩
instance : Sub (Quotient I) := ⟨fun x y ↦ ⟨x.toQuot - y.toQuot⟩⟩
instance : SMul ℕ (Quotient I) := ⟨fun n x ↦ ⟨n • x.toQuot⟩⟩
instance : SMul ℤ (Quotient I) := ⟨fun n x ↦ ⟨n • x.toQuot⟩⟩
instance : SMul R (Quotient I) := ⟨fun r x ↦ ⟨r • x.toQuot⟩⟩
@[simp] lemma zero_toQuot : (0 : Quotient I).toQuot = 0 := rfl
@[simp] lemma add_toQuot (x y : Quotient I) : (x + y).toQuot = x.toQuot + y.toQuot := rfl
@[simp] lemma neg_toQuot (x : Quotient I) : (-x).toQuot = -x.toQuot := rfl
@[simp] lemma sub_toQuot (x y : Quotient I) : (x - y).toQuot = x.toQuot - y.toQuot := rfl
@[simp] lemma smul_toQuot (r : R) (x : Quotient I) : (r • x).toQuot = r • x.toQuot := rfl
/-- Additive group structure on `PoissonAlgebra.Quotient I`. -/
instance : AddCommGroup (Quotient I) :=
  Function.Injective.addCommGroup Quotient.toQuot (fun _ _ ↦ Quotient.ext) rfl (fun _ _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
/-- `R`-module structure on `PoissonAlgebra.Quotient I`. -/
instance : Module R (Quotient I) :=
  Function.Injective.module R
    { toFun := Quotient.toQuot, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ ↦ Quotient.ext) (fun _ _ ↦ rfl)

/-- The canonical `R`-linear equivalence between `PoissonAlgebra.Quotient I` and `P ⧸ I`. -/
def toQuotEquiv : Quotient I ≃ₗ[R] (P ⧸ I) where
  toFun := Quotient.toQuot; map_add' _ _ := rfl; map_smul' _ _ := rfl
  invFun := Quotient.mk; left_inv _ := rfl; right_inv _ := rfl

/-- The canonical quotient linear map `P →ₗ[R] PoissonAlgebra.Quotient I`. -/
def mkQ (I : Submodule R P) : P →ₗ[R] Quotient I := toQuotEquiv.symm.toLinearMap.comp I.mkQ
@[simp] lemma mkQ_toQuot (x : P) : (mkQ I x).toQuot = Submodule.Quotient.mk x := rfl
lemma mkQ_surjective (I : Submodule R P) : Function.Surjective (mkQ I) :=
  toQuotEquiv.symm.surjective.comp I.mkQ_surjective
lemma mkQ_eq_zero_iff (x : P) : mkQ I x = 0 ↔ x ∈ I := by
  rw [Quotient.ext_iff, mkQ_toQuot, zero_toQuot, Submodule.Quotient.mk_eq_zero]
lemma induction_on {motive : Quotient I → Prop} (q : Quotient I)
    (h : ∀ x : P, motive (mkQ I x)) : motive q := by
  obtain ⟨x, rfl⟩ := mkQ_surjective I q; exact h x
private lemma lift₂ {R₀ : Quotient I → Quotient I → Prop}
    (h : ∀ x y : P, R₀ (mkQ I x) (mkQ I y)) (q₁ q₂ : Quotient I) : R₀ q₁ q₂ :=
  induction_on (motive := fun a ↦ R₀ a q₂) q₁ fun x ↦
    induction_on (motive := fun b ↦ R₀ (mkQ I x) b) q₂ fun y ↦ h x y
private lemma lift₃ {R₀ : Quotient I → Quotient I → Quotient I → Prop}
    (h : ∀ x y z : P, R₀ (mkQ I x) (mkQ I y) (mkQ I z)) (q₁ q₂ q₃ : Quotient I) : R₀ q₁ q₂ q₃ :=
  induction_on (motive := fun a ↦ R₀ a q₂ q₃) q₁ fun x ↦
    lift₂ (R₀ := fun b c ↦ R₀ (mkQ I x) b c) (h x) q₂ q₃

/-- Descend a bilinear map `f` to `Quotient I` when `I` absorbs `f` on both sides. -/
def liftBilinear (f : P →ₗ[R] P →ₗ[R] P)
    (hleft : ∀ x ∈ I, ∀ y : P, f x y ∈ I) (hright : ∀ x : P, ∀ y ∈ I, f x y ∈ I) :
    Quotient I →ₗ[R] Quotient I →ₗ[R] Quotient I :=
  have hinner : ∀ x : P, I ≤ LinearMap.ker ((mkQ I).comp (f x)) := fun x y hy ↦ by
    rw [LinearMap.mem_ker, LinearMap.comp_apply, mkQ_eq_zero_iff]; exact hright x y hy
  let g₀ : P → Quotient I →ₗ[R] Quotient I := fun x ↦
    (I.liftQ ((mkQ I).comp (f x)) (hinner x)).comp toQuotEquiv.toLinearMap
  let g : P →ₗ[R] Quotient I →ₗ[R] Quotient I :=
    { toFun := g₀
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun q ↦
        induction_on (motive := fun q ↦ g₀ (x₁ + x₂) q = (g₀ x₁ + g₀ x₂) q) q fun y ↦ by
          change mkQ I (f (x₁ + x₂) y) = mkQ I (f x₁ y) + mkQ I (f x₂ y)
          rw [map_add, LinearMap.add_apply, map_add]
      map_smul' := fun r x ↦ LinearMap.ext fun q ↦
        induction_on (motive := fun q ↦ g₀ (r • x) q = (RingHom.id R r • g₀ x) q) q fun y ↦ by
          change mkQ I (f (r • x) y) = r • mkQ I (f x y)
          rw [map_smul, LinearMap.smul_apply, map_smul] }
  have houter : I ≤ LinearMap.ker g := fun x hx ↦ LinearMap.mem_ker.mpr <|
    LinearMap.ext fun q ↦ induction_on (motive := fun q ↦ g x q = 0) q fun y ↦
      (mkQ_eq_zero_iff (I := I) (f x y)).mpr (hleft x hx y)
  (I.liftQ g houter).comp toQuotEquiv.toLinearMap
@[simp] lemma liftBilinear_mkQ (f : P →ₗ[R] P →ₗ[R] P)
    (hleft : ∀ x ∈ I, ∀ y : P, f x y ∈ I) (hright : ∀ x : P, ∀ y ∈ I, f x y ∈ I) (x y : P) :
    liftBilinear f hleft hright (mkQ I x) (mkQ I y) = mkQ I (f x y) := rfl

/-- The induced bracket on `PoissonAlgebra.Quotient I` for a Lie ideal `I`. -/
def quotientBracket {B : P →ₗ[R] P →ₗ[R] P} (hI : IsLieIdeal B I) :
    Quotient I →ₗ[R] Quotient I →ₗ[R] Quotient I :=
  liftBilinear B (fun x hx y ↦ (hI x hx y).1) (fun x y hy ↦ (hI y hy x).2)
@[simp] lemma mkQ_bracket {B : P →ₗ[R] P →ₗ[R] P} (hI : IsLieIdeal B I) (x y : P) :
    quotientBracket hI (mkQ I x) (mkQ I y) = mkQ I (B x y) := rfl

variable [IsScalarTower R P P]

/-- Associative multiplication on `Quotient I` induced by an associative ideal `I`. -/
def mulOfIsAssocIdeal (hI : IsAssocIdeal I) : Quotient I →ₗ[R] Quotient I →ₗ[R] Quotient I :=
  liftBilinear (mulBil R P) (fun x hx y ↦ hI x hx y)
    (fun x y hy ↦ by rw [mulBil_apply, mul_comm]; exact hI y hy x)

/-- The `NonUnitalCommRing` structure on `Quotient I` for an associative ideal `I`. -/
@[instance_reducible]
def nonUnitalCommRing (hI : IsAssocIdeal I) : NonUnitalCommRing (Quotient I) :=
  { (inferInstance : AddCommGroup (Quotient I)) with
    mul := fun q₁ q₂ ↦ mulOfIsAssocIdeal hI q₁ q₂
    left_distrib := fun q₁ q₂ q₃ ↦ map_add (mulOfIsAssocIdeal hI q₁) q₂ q₃
    right_distrib := fun q₁ q₂ q₃ ↦ by
      change mulOfIsAssocIdeal hI (q₁ + q₂) q₃ =
        mulOfIsAssocIdeal hI q₁ q₃ + mulOfIsAssocIdeal hI q₂ q₃
      rw [map_add, LinearMap.add_apply]
    zero_mul := fun q ↦ by change mulOfIsAssocIdeal hI 0 q = 0; rw [map_zero, LinearMap.zero_apply]
    mul_zero := fun q ↦ map_zero (mulOfIsAssocIdeal hI q)
    mul_assoc := by
      exact lift₃ (R₀ := fun a b c ↦ mulOfIsAssocIdeal hI (mulOfIsAssocIdeal hI a b) c =
          mulOfIsAssocIdeal hI a (mulOfIsAssocIdeal hI b c))
        fun x y z ↦ congrArg (mkQ I) (mul_assoc x y z)
    mul_comm := by
      exact lift₂ (R₀ := fun a b ↦ mulOfIsAssocIdeal hI a b = mulOfIsAssocIdeal hI b a)
        fun x y ↦ congrArg (mkQ I) (mul_comm x y) }

/-- Scalar tower compatibility on `Quotient I` for an associative ideal `I`. -/
lemma isScalarTower (hI : IsAssocIdeal I) :
    let _ := nonUnitalCommRing hI; IsScalarTower R (Quotient I) (Quotient I) := by
  let _ := nonUnitalCommRing hI
  exact ⟨fun r q₁ q₂ ↦ by
    change mulOfIsAssocIdeal hI (r • q₁) q₂ = r • mulOfIsAssocIdeal hI q₁ q₂
    rw [map_smul, LinearMap.smul_apply]⟩
lemma mkQ_mul (hI : IsAssocIdeal I) (x y : P) :
    let _ := nonUnitalCommRing hI; mkQ I x * mkQ I y = mkQ I (x * y) := rfl

/-- The induced bracket on `PoissonAlgebra.Quotient I` is a Poisson bracket. -/
theorem isPoissonBracket_quotientBracket {B : P →ₗ[R] P →ₗ[R] P} (hB : IsPoissonBracket B)
    (hI : IsIdeal B I) :
    let _ := nonUnitalCommRing hI.isAssocIdeal
    IsPoissonBracket (quotientBracket hI.isLieIdeal) := by
  let _ := nonUnitalCommRing hI.isAssocIdeal
  let QB := quotientBracket hI.isLieIdeal
  refine ⟨fun q ↦ induction_on (motive := fun q ↦ QB q q = 0) q
      fun x ↦ by rw [mkQ_bracket, hB.apply_self, map_zero],
    lift₃ (R₀ := fun a b c ↦ QB a (QB b c) + QB b (QB c a) + QB c (QB a b) = 0)
      fun x y z ↦ by simp only [QB, mkQ_bracket, ← map_add, hB.jacobi, map_zero],
    lift₃ (R₀ := fun a b c ↦ QB (a * b) c = QB a c * b + a * QB b c) fun x y z ↦ by
      change mkQ I (B (x * y) z) = mkQ I (B x z * y) + mkQ I (x * B y z)
      rw [← map_add, hB.leibniz_left]⟩

end Ring

/-- Rank-nullity for `PoissonAlgebra.Quotient I` over a field `F`. -/
theorem finrank_quotient_add_finrank {F P : Type*} [Field F] [NonUnitalCommRing P] [Module F P]
    [FiniteDimensional F P] (I : Submodule F P) :
    Module.finrank F (Quotient I) + Module.finrank F I = Module.finrank F P := by
  rw [toQuotEquiv.finrank_eq]; exact Submodule.finrank_quotient_add_finrank I

end Quotient

/-- Convenience re-export of `Quotient.quotientBracket` at the `PoissonAlgebra` namespace. -/
abbrev quotientBracket {R P : Type*} [CommRing R] [NonUnitalCommRing P] [Module R P]
    [IsScalarTower R P P] {B : P →ₗ[R] P →ₗ[R] P} {I : Submodule R P} (hI : IsIdeal B I) :
    Quotient I →ₗ[R] Quotient I →ₗ[R] Quotient I :=
  Quotient.quotientBracket hI.isLieIdeal

end PoissonAlgebra

/-- An `R`-linear equivalence between two non-unital Poisson algebras `(P, *, B₁)` and
`(Q, *, B₂)` preserving both the associative multiplication and the Poisson bracket. -/
structure PoissonEquiv (R : Type*) {P Q : Type*} [CommRing R]
    [NonUnitalCommRing P] [Module R P] [IsScalarTower R P P]
    [NonUnitalCommRing Q] [Module R Q] [IsScalarTower R Q Q]
    (B₁ : P →ₗ[R] P →ₗ[R] P) (B₂ : Q →ₗ[R] Q →ₗ[R] Q) extends P ≃ₗ[R] Q where
  /-- Compatibility with associative multiplication. -/
  map_mul' : ∀ x y : P, toFun (x * y) = toFun x * toFun y
  /-- Compatibility with the Poisson bracket. -/
  map_bracket' : ∀ x y : P, toFun (B₁ x y) = B₂ (toFun x) (toFun y)

namespace PoissonEquiv
/-- The identity Poisson algebra equivalence. -/
def refl (R : Type*) [CommRing R] {P : Type*} [NonUnitalCommRing P] [Module R P]
    [IsScalarTower R P P] (B : P →ₗ[R] P →ₗ[R] P) : PoissonEquiv R B B where
  toLinearEquiv := LinearEquiv.refl R P; map_mul' _ _ := rfl; map_bracket' _ _ := rfl
section Operations
variable {R P Q S : Type*} [CommRing R]
variable [NonUnitalCommRing P] [Module R P] [IsScalarTower R P P]
variable [NonUnitalCommRing Q] [Module R Q] [IsScalarTower R Q Q]
variable [NonUnitalCommRing S] [Module R S] [IsScalarTower R S S]
variable {B₁ : P →ₗ[R] P →ₗ[R] P} {B₂ : Q →ₗ[R] Q →ₗ[R] Q} {B₃ : S →ₗ[R] S →ₗ[R] S}
/-- `EquivLike` instance for `PoissonEquiv`. -/
instance : EquivLike (PoissonEquiv R B₁ B₂) P Q where
  coe e := e.toLinearEquiv; inv e := e.toLinearEquiv.symm
  left_inv e := e.left_inv; right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ _ := by cases e₁; cases e₂; congr 1; exact LinearEquiv.ext (congrFun h₁)
/-- `LinearEquivClass` instance for `PoissonEquiv`. -/
instance : LinearEquivClass (PoissonEquiv R B₁ B₂) R P Q where
  map_add e := e.toLinearEquiv.map_add; map_smulₛₗ e := e.toLinearEquiv.map_smulₛₗ
@[ext] lemma ext {e₁ e₂ : PoissonEquiv R B₁ B₂} (h : ∀ x, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h
@[simp] lemma coe_toLinearEquiv (e : PoissonEquiv R B₁ B₂) : ⇑e.toLinearEquiv = e := rfl
@[simp] lemma map_mul (e : PoissonEquiv R B₁ B₂) (x y : P) : e (x * y) = e x * e y :=
  e.map_mul' x y
@[simp] lemma map_bracket (e : PoissonEquiv R B₁ B₂) (x y : P) : e (B₁ x y) = B₂ (e x) (e y) :=
  e.map_bracket' x y
@[simp] lemma refl_apply (x : P) : refl R B₁ x = x := rfl

/-- The inverse of a Poisson algebra equivalence. -/
@[symm]
def symm (e : PoissonEquiv R B₁ B₂) : PoissonEquiv R B₂ B₁ where
  toLinearEquiv := LinearEquiv.symm e.1
  map_mul' x y := e.1.injective <| by
    change e (e.1.symm (x * y)) = e (e.1.symm x * e.1.symm y)
    rw [e.map_mul]; exact (e.1.apply_symm_apply (x * y)).trans
      (congrArg₂ (· * ·) (e.1.apply_symm_apply x).symm (e.1.apply_symm_apply y).symm)
  map_bracket' x y := e.1.injective <| by
    change e (e.1.symm (B₂ x y)) = e (B₁ (e.1.symm x) (e.1.symm y))
    rw [e.map_bracket]; exact (e.1.apply_symm_apply (B₂ x y)).trans
      (congrArg₂ (fun u v ↦ B₂ u v) (e.1.apply_symm_apply x).symm (e.1.apply_symm_apply y).symm)
@[simp] lemma symm_symm (e : PoissonEquiv R B₁ B₂) :
    PoissonEquiv.symm (PoissonEquiv.symm e) = e := by ext; rfl
@[simp] lemma apply_symm_apply (e : PoissonEquiv R B₁ B₂) (y : Q) :
    e (PoissonEquiv.symm e y) = y := e.1.apply_symm_apply y
@[simp] lemma symm_apply_apply (e : PoissonEquiv R B₁ B₂) (x : P) :
    PoissonEquiv.symm e (e x) = x := e.1.symm_apply_apply x

/-- Composition of Poisson algebra equivalences. -/
@[trans]
def trans (e₁ : PoissonEquiv R B₁ B₂) (e₂ : PoissonEquiv R B₂ B₃) : PoissonEquiv R B₁ B₃ where
  toLinearEquiv := e₁.1.trans e₂.1
  map_mul' x y := by change e₂ (e₁ (x * y)) = e₂ (e₁ x) * e₂ (e₁ y); rw [e₁.map_mul, e₂.map_mul]
  map_bracket' x y := by
    change e₂ (e₁ (B₁ x y)) = B₃ (e₂ (e₁ x)) (e₂ (e₁ y)); rw [e₁.map_bracket, e₂.map_bracket]
@[simp] lemma trans_apply (e₁ : PoissonEquiv R B₁ B₂) (e₂ : PoissonEquiv R B₂ B₃) (x : P) :
    PoissonEquiv.trans e₁ e₂ x = e₂ (e₁ x) := rfl

/-- A Poisson algebra equivalence induces a Lie algebra equivalence on the `LiePart`s. -/
def toLieEquiv (e : PoissonEquiv R B₁ B₂) (hB₁ : PoissonAlgebra.IsPoissonBracket B₁)
    (hB₂ : PoissonAlgebra.IsPoissonBracket B₂) : hB₁.LieAlg ≃ₗ⁅R⁆ hB₂.LieAlg where
  toFun x := ⟨e x.val⟩
  invFun y := ⟨PoissonEquiv.symm e y.val⟩
  left_inv x := PoissonAlgebra.LiePart.ext (e.symm_apply_apply x.val)
  right_inv y := PoissonAlgebra.LiePart.ext (e.apply_symm_apply y.val)
  map_add' x y := PoissonAlgebra.LiePart.ext (e.1.map_add x.val y.val)
  map_smul' r x := PoissonAlgebra.LiePart.ext (e.1.map_smul r x.val)
  map_lie' {x y} := PoissonAlgebra.LiePart.ext (e.map_bracket x.val y.val)
@[simp] lemma toLieEquiv_apply (e : PoissonEquiv R B₁ B₂)
    (hB₁ : PoissonAlgebra.IsPoissonBracket B₁) (hB₂ : PoissonAlgebra.IsPoissonBracket B₂)
    (x : hB₁.LieAlg) : (e.toLieEquiv hB₁ hB₂ x).val = e x.val := rfl

end Operations

end PoissonEquiv

namespace LieAlgebra

section Invariants

variable (F : Type*) [Field F]

/-- The maximal dimension of an abelian Lie subalgebra of `L`. -/
noncomputable def alpha (L : Type*) [LieRing L] [LieAlgebra F L] : ℕ :=
  sSup {n : ℕ | ∃ A : LieSubalgebra F L, _root_.IsLieAbelian A ∧ Module.finrank F A = n}
/-- The maximal dimension of an abelian Lie ideal of `L`. -/
noncomputable def beta (L : Type*) [LieRing L] [LieAlgebra F L] : ℕ :=
  sSup {n : ℕ | ∃ I : LieIdeal F L, _root_.IsLieAbelian I ∧ Module.finrank F I = n}
lemma alpha_def (L : Type*) [LieRing L] [LieAlgebra F L] :
    alpha F L =
      sSup {n : ℕ | ∃ A : LieSubalgebra F L, _root_.IsLieAbelian A ∧ Module.finrank F A = n} := rfl
lemma beta_def (L : Type*) [LieRing L] [LieAlgebra F L] :
    beta F L =
      sSup {n : ℕ | ∃ I : LieIdeal F L, _root_.IsLieAbelian I ∧ Module.finrank F I = n} := rfl
private lemma alpha_set_nonempty {L : Type*} [LieRing L] [LieAlgebra F L] :
    {n : ℕ | ∃ A : LieSubalgebra F L, _root_.IsLieAbelian A ∧ Module.finrank F A = n}.Nonempty :=
  ⟨0, ⊥, ⟨fun x _ ↦ Subtype.ext <| by
    have hx : (x : L) = 0 := (Submodule.mem_bot F).mp x.2
    rw [LieSubalgebra.coe_bracket, hx, zero_lie]; rfl⟩, finrank_bot F L⟩
private lemma beta_set_nonempty {L : Type*} [LieRing L] [LieAlgebra F L] :
    {n : ℕ | ∃ I : LieIdeal F L, _root_.IsLieAbelian I ∧ Module.finrank F I = n}.Nonempty :=
  ⟨0, ⊥, inferInstance, finrank_bot F L⟩

section FiniteDim

variable {L : Type*} [LieRing L] [LieAlgebra F L] [FiniteDimensional F L]
private lemma alpha_set_bddAbove :
    BddAbove {n : ℕ | ∃ A : LieSubalgebra F L, _root_.IsLieAbelian A ∧ Module.finrank F A = n} :=
  ⟨Module.finrank F L, fun _ ⟨A, _, h⟩ ↦ h ▸ Submodule.finrank_le A.toSubmodule⟩
private lemma beta_set_bddAbove :
    BddAbove {n : ℕ | ∃ I : LieIdeal F L, _root_.IsLieAbelian I ∧ Module.finrank F I = n} :=
  ⟨Module.finrank F L, fun _ ⟨I, _, h⟩ ↦ h ▸ Submodule.finrank_le I.toSubmodule⟩
lemma alpha_le_finrank : alpha F L ≤ Module.finrank F L :=
  csSup_le (alpha_set_nonempty F) fun _ ⟨A, _, h⟩ ↦ h ▸ Submodule.finrank_le A.toSubmodule
lemma beta_le_finrank : beta F L ≤ Module.finrank F L :=
  csSup_le (beta_set_nonempty F) fun _ ⟨I, _, h⟩ ↦ h ▸ Submodule.finrank_le I.toSubmodule
lemma finrank_le_alpha (A : LieSubalgebra F L) (hA : _root_.IsLieAbelian A) :
    Module.finrank F A ≤ alpha F L := le_csSup (alpha_set_bddAbove F) ⟨A, hA, rfl⟩
lemma finrank_le_beta (I : LieIdeal F L) (hI : _root_.IsLieAbelian I) :
    Module.finrank F I ≤ beta F L := le_csSup (beta_set_bddAbove F) ⟨I, hI, rfl⟩
lemma exists_lieSubalgebra_finrank_eq_alpha :
    ∃ A : LieSubalgebra F L, _root_.IsLieAbelian A ∧ Module.finrank F A = alpha F L :=
  Nat.sSup_mem (alpha_set_nonempty F) (alpha_set_bddAbove F)
lemma exists_lieIdeal_finrank_eq_beta :
    ∃ I : LieIdeal F L, _root_.IsLieAbelian I ∧ Module.finrank F I = beta F L :=
  Nat.sSup_mem (beta_set_nonempty F) (beta_set_bddAbove F)
lemma beta_le_alpha : beta F L ≤ alpha F L := by
  obtain ⟨I, hI, hfin⟩ := exists_lieIdeal_finrank_eq_beta F (L := L)
  exact hfin ▸ finrank_le_alpha F (I : LieSubalgebra F L) hI

end FiniteDim
private lemma alpha_le_of_equiv {L₁ L₂ : Type*} [LieRing L₁] [LieAlgebra F L₁]
    [FiniteDimensional F L₁] [LieRing L₂] [LieAlgebra F L₂] [FiniteDimensional F L₂]
    (e : L₁ ≃ₗ⁅F⁆ L₂) : alpha F L₁ ≤ alpha F L₂ := by
  obtain ⟨A, hA, hfin⟩ := exists_lieSubalgebra_finrank_eq_alpha F (L := L₁)
  let f : A →ₗ⁅F⁆ L₂ := e.toLieHom.comp A.incl
  let ef := LieEquiv.ofInjective f (e.injective.comp Subtype.val_injective)
  rw [← hfin, ef.toLinearEquiv.finrank_eq]
  exact finrank_le_alpha F f.range ((lie_abelian_iff_equiv_lie_abelian ef).mp hA)

/-- `LieAlgebra.alpha` is invariant under Lie algebra equivalences. -/
theorem alpha_congr {L₁ L₂ : Type*} [LieRing L₁] [LieAlgebra F L₁] [FiniteDimensional F L₁]
    [LieRing L₂] [LieAlgebra F L₂] [FiniteDimensional F L₂] (e : L₁ ≃ₗ⁅F⁆ L₂) :
    alpha F L₁ = alpha F L₂ :=
  le_antisymm (alpha_le_of_equiv F e) (alpha_le_of_equiv F e.symm)
private lemma beta_le_of_equiv {L₁ L₂ : Type*} [LieRing L₁] [LieAlgebra F L₁]
    [FiniteDimensional F L₁] [LieRing L₂] [LieAlgebra F L₂] [FiniteDimensional F L₂]
    (e : L₁ ≃ₗ⁅F⁆ L₂) : beta F L₁ ≤ beta F L₂ := by
  obtain ⟨I, hI, hfin⟩ := exists_lieIdeal_finrank_eq_beta F (L := L₁)
  let I' : LieIdeal F L₂ :=
    { toSubmodule := I.toSubmodule.map e.toLinearEquiv.toLinearMap
      lie_mem := fun {x y} hy ↦ by
        rcases Submodule.mem_map.mp hy with ⟨z, hz, rfl⟩
        exact Submodule.mem_map.mpr ⟨⁅e.symm x, z⁆, I.lie_mem hz, by
          change e ⁅e.symm x, z⁆ = ⁅x, e z⁆; rw [e.map_lie, e.apply_symm_apply]⟩ }
  let eI : I ≃ₗ⁅F⁆ I' :=
    { toFun := fun x ↦ ⟨e x.1, Submodule.mem_map_of_mem x.2⟩
      invFun := fun y ↦ ⟨e.symm y.1, by
        rcases Submodule.mem_map.mp y.2 with ⟨z, hz, hfz⟩
        rwa [show e.symm y.1 = z from (congrArg e.symm hfz.symm).trans (e.symm_apply_apply z)]⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1)
      map_add' := fun x y ↦ Subtype.ext (map_add e x.1 y.1)
      map_smul' := fun r x ↦ Subtype.ext (map_smul e r x.1)
      map_lie' := fun {x y} ↦ Subtype.ext (e.map_lie x.1 y.1) }
  rw [← hfin, eI.toLinearEquiv.finrank_eq]
  exact finrank_le_beta F I' ((lie_abelian_iff_equiv_lie_abelian eI).mp hI)

/-- `LieAlgebra.beta` is invariant under Lie algebra equivalences. -/
theorem beta_congr {L₁ L₂ : Type*} [LieRing L₁] [LieAlgebra F L₁] [FiniteDimensional F L₁]
    [LieRing L₂] [LieAlgebra F L₂] [FiniteDimensional F L₂] (e : L₁ ≃ₗ⁅F⁆ L₂) :
    beta F L₁ = beta F L₂ :=
  le_antisymm (beta_le_of_equiv F e) (beta_le_of_equiv F e.symm)
end Invariants
end LieAlgebra
namespace PoissonAlgebra
section Invariants
variable (F : Type*) [Field F]

/-- Maximal dimension of an abelian Poisson subalgebra of `(P, *, B)`. -/
noncomputable def alpha {P : Type*} [NonUnitalCommRing P] [Module F P] [IsScalarTower F P P]
    (B : P →ₗ[F] P →ₗ[F] P) : ℕ :=
  sSup {n : ℕ | ∃ A : Submodule F P, IsAbelian B A ∧ Module.finrank F A = n}
/-- Maximal dimension of an abelian Poisson ideal of `(P, *, B)`. -/
noncomputable def beta {P : Type*} [NonUnitalCommRing P] [Module F P] [IsScalarTower F P P]
    (B : P →ₗ[F] P →ₗ[F] P) : ℕ :=
  sSup {n : ℕ | ∃ I : Submodule F P, (IsIdeal B I ∧ IsAbelian B I) ∧ Module.finrank F I = n}
/-- Maximal dimension of an associative abelian subalgebra of `(P, *)`. -/
noncomputable def alphaA (P : Type*) [NonUnitalCommRing P] [Module F P] :
    ℕ := sSup {n : ℕ | ∃ A : Submodule F P, IsAssocAbelian A ∧ Module.finrank F A = n}
/-- Maximal dimension of an associative abelian ideal of `(P, *)`. -/
noncomputable def betaA (P : Type*) [NonUnitalCommRing P] [Module F P] :
    ℕ :=
  sSup {n : ℕ | ∃ I : Submodule F P, (IsAssocIdeal I ∧ IsAssocAbelian I) ∧ Module.finrank F I = n}
/-- Maximal dimension of a Lie-abelian subalgebra of `(P, B)`. -/
noncomputable def alphaL {P : Type*} [NonUnitalCommRing P] [Module F P]
    (B : P →ₗ[F] P →ₗ[F] P) : ℕ :=
  sSup {n : ℕ | ∃ A : Submodule F P, IsLieAbelian B A ∧ Module.finrank F A = n}
/-- Maximal dimension of a Lie-abelian ideal of `(P, B)`. -/
noncomputable def betaL {P : Type*} [NonUnitalCommRing P] [Module F P]
    (B : P →ₗ[F] P →ₗ[F] P) : ℕ :=
  sSup {n : ℕ | ∃ I : Submodule F P, (IsLieIdeal B I ∧ IsLieAbelian B I) ∧ Module.finrank F I = n}
private lemma bddAbove_finrank_set {P : Type*} [NonUnitalCommRing P] [Module F P]
    [FiniteDimensional F P] (pred : Submodule F P → Prop) :
    BddAbove {n : ℕ | ∃ S : Submodule F P, pred S ∧ Module.finrank F S = n} :=
  ⟨Module.finrank F P, fun _ ⟨S, _, h⟩ ↦ h ▸ Submodule.finrank_le S⟩
private lemma nonempty_finrank_set {P : Type*} [NonUnitalCommRing P] [Module F P]
    {pred : Submodule F P → Prop} (hbot : pred ⊥) :
    {n : ℕ | ∃ S : Submodule F P, pred S ∧ Module.finrank F S = n}.Nonempty :=
  ⟨0, ⊥, hbot, finrank_bot F P⟩
private lemma sSup_finrank_le {P : Type*} [NonUnitalCommRing P] [Module F P]
    [FiniteDimensional F P] {pred : Submodule F P → Prop} (hbot : pred ⊥) :
    sSup {n : ℕ | ∃ S : Submodule F P, pred S ∧ Module.finrank F S = n} ≤ Module.finrank F P :=
  csSup_le (nonempty_finrank_set F hbot) fun _ ⟨S, _, h⟩ ↦ h ▸ Submodule.finrank_le S
private lemma exists_finrank_eq_sSup {P : Type*} [NonUnitalCommRing P] [Module F P]
    [FiniteDimensional F P] {pred : Submodule F P → Prop} (hbot : pred ⊥) :
    ∃ S : Submodule F P, pred S ∧ Module.finrank F S =
      sSup {n : ℕ | ∃ T : Submodule F P, pred T ∧ Module.finrank F T = n} :=
  Nat.sSup_mem (nonempty_finrank_set F hbot) (bddAbove_finrank_set F pred)
private lemma finrank_map_liePart {P : Type*} [NonUnitalCommRing P] [Module F P]
    {B : P →ₗ[F] P →ₗ[F] P} {hself : ∀ x, B x x = 0}
    {hjac : ∀ x y z, B x (B y z) + B y (B z x) + B z (B x y) = 0}
    (M : Submodule F (LiePart B hself hjac)) :
    Module.finrank F M = Module.finrank F (M.map LiePart.toLinearEquiv.toLinearMap) :=
  (LinearEquiv.submoduleMap LiePart.toLinearEquiv M).finrank_eq

section WithoutTower
variable {P : Type*} [NonUnitalCommRing P] [Module F P]
lemma alphaA_def :
    alphaA F P = sSup {n : ℕ | ∃ A : Submodule F P, IsAssocAbelian A ∧ Module.finrank F A = n} :=
  rfl
lemma betaA_def :
    betaA F P = sSup {n : ℕ | ∃ I : Submodule F P, (IsAssocIdeal I ∧ IsAssocAbelian I) ∧
      Module.finrank F I = n} := rfl
lemma alphaL_def (B : P →ₗ[F] P →ₗ[F] P) :
    alphaL F B = sSup {n : ℕ | ∃ A : Submodule F P, IsLieAbelian B A ∧ Module.finrank F A = n} :=
  rfl
lemma betaL_def (B : P →ₗ[F] P →ₗ[F] P) :
    betaL F B = sSup {n : ℕ | ∃ I : Submodule F P, (IsLieIdeal B I ∧ IsLieAbelian B I) ∧
      Module.finrank F I = n} := rfl

variable [FiniteDimensional F P]
lemma alphaA_le_finrank : alphaA F P ≤ Module.finrank F P :=
  sSup_finrank_le F (isAssocAbelian_bot (R := F) (P := P))
lemma betaA_le_finrank : betaA F P ≤ Module.finrank F P :=
  sSup_finrank_le F (pred := fun I : Submodule F P ↦ IsAssocIdeal I ∧ IsAssocAbelian I)
    ⟨isAssocIdeal_bot, isAssocAbelian_bot⟩
lemma alphaL_le_finrank (B : P →ₗ[F] P →ₗ[F] P) : alphaL F B ≤ Module.finrank F P :=
  sSup_finrank_le F (isLieAbelian_bot B)
lemma betaL_le_finrank (B : P →ₗ[F] P →ₗ[F] P) : betaL F B ≤ Module.finrank F P :=
  sSup_finrank_le F (pred := fun I ↦ IsLieIdeal B I ∧ IsLieAbelian B I)
    ⟨isLieIdeal_bot B, isLieAbelian_bot B⟩
lemma finrank_le_alphaA {A : Submodule F P} (hA : IsAssocAbelian A) :
    Module.finrank F A ≤ alphaA F P := le_csSup (bddAbove_finrank_set F IsAssocAbelian) ⟨A, hA, rfl⟩
lemma finrank_le_betaA {I : Submodule F P} (hI : IsAssocIdeal I) (hAb : IsAssocAbelian I) :
    Module.finrank F I ≤ betaA F P :=
  le_csSup (bddAbove_finrank_set F (fun J ↦ IsAssocIdeal J ∧ IsAssocAbelian J)) ⟨I, ⟨hI, hAb⟩, rfl⟩
lemma finrank_le_alphaL {B : P →ₗ[F] P →ₗ[F] P} {A : Submodule F P} (hA : IsLieAbelian B A) :
    Module.finrank F A ≤ alphaL F B :=
  le_csSup (bddAbove_finrank_set F (IsLieAbelian B)) ⟨A, hA, rfl⟩
lemma finrank_le_betaL {B : P →ₗ[F] P →ₗ[F] P} {I : Submodule F P}
    (hI : IsLieIdeal B I) (hAb : IsLieAbelian B I) : Module.finrank F I ≤ betaL F B :=
  le_csSup (bddAbove_finrank_set F (fun J ↦ IsLieIdeal B J ∧ IsLieAbelian B J)) ⟨I, ⟨hI, hAb⟩, rfl⟩
lemma exists_isAssocAbelian_finrank_eq_alphaA :
    ∃ A : Submodule F P, IsAssocAbelian A ∧ Module.finrank F A = alphaA F P :=
  exists_finrank_eq_sSup F (isAssocAbelian_bot (R := F) (P := P))
lemma exists_isAssocIdeal_finrank_eq_betaA :
    ∃ I : Submodule F P, IsAssocIdeal I ∧ IsAssocAbelian I ∧ Module.finrank F I = betaA F P := by
  obtain ⟨I, ⟨hI, hAb⟩, h⟩ := exists_finrank_eq_sSup F
    (pred := fun J : Submodule F P ↦ IsAssocIdeal J ∧ IsAssocAbelian J)
    ⟨isAssocIdeal_bot, isAssocAbelian_bot⟩
  exact ⟨I, hI, hAb, h⟩
lemma exists_isLieAbelian_finrank_eq_alphaL (B : P →ₗ[F] P →ₗ[F] P) :
    ∃ A : Submodule F P, IsLieAbelian B A ∧ Module.finrank F A = alphaL F B :=
  exists_finrank_eq_sSup F (isLieAbelian_bot B)
lemma exists_isLieIdeal_finrank_eq_betaL (B : P →ₗ[F] P →ₗ[F] P) :
    ∃ I : Submodule F P, IsLieIdeal B I ∧ IsLieAbelian B I ∧ Module.finrank F I = betaL F B := by
  obtain ⟨I, ⟨hI, hAb⟩, h⟩ := exists_finrank_eq_sSup F
    (pred := fun J ↦ IsLieIdeal B J ∧ IsLieAbelian B J) ⟨isLieIdeal_bot B, isLieAbelian_bot B⟩
  exact ⟨I, hI, hAb, h⟩

/-- Every associative abelian ideal is an associative abelian subalgebra (`betaA ≤ alphaA`). -/
theorem betaA_le_alphaA : betaA F P ≤ alphaA F P := by
  obtain ⟨_, _, hAb, h⟩ := exists_isAssocIdeal_finrank_eq_betaA F (P := P)
  exact h ▸ finrank_le_alphaA F hAb
/-- Every Lie-abelian ideal is a Lie-abelian subalgebra (`betaL ≤ alphaL`). -/
theorem betaL_le_alphaL (B : P →ₗ[F] P →ₗ[F] P) : betaL F B ≤ alphaL F B := by
  obtain ⟨_, _, hAb, h⟩ := exists_isLieIdeal_finrank_eq_betaL F B; exact h ▸ finrank_le_alphaL F hAb
/-- Identification of `PoissonAlgebra.alphaL` with `LieAlgebra.alpha` on `hB.LieAlg`. -/
theorem alphaL_eq_lieAlgebra_alpha {B : P →ₗ[F] P →ₗ[F] P} (hB : IsPoissonBracket B) :
    alphaL F B = LieAlgebra.alpha F hB.LieAlg := by
  apply le_antisymm
  · obtain ⟨A, hAb, hfin⟩ := exists_isLieAbelian_finrank_eq_alphaL F B
    let S : {S : Submodule F P // IsLieSubalgebra B S} := ⟨A, isLieSubalgebra_of_isLieAbelian hAb⟩
    let L := (lieSubalgebraEquiv hB).symm S
    have hLS : (lieSubalgebraEquiv hB L).1 = A :=
      congrArg Subtype.val ((lieSubalgebraEquiv hB).apply_symm_apply S)
    have hL : _root_.IsLieAbelian L := (isLieAbelian_lieSubalgebra_iff hB L).mpr (hLS.symm ▸ hAb)
    have hdim : Module.finrank F L = Module.finrank F A :=
      (finrank_map_liePart F L.toSubmodule).trans
        (congrArg (fun M : Submodule F P ↦ Module.finrank F M) hLS)
    rw [← hfin, ← hdim]; exact LieAlgebra.finrank_le_alpha F L hL
  · obtain ⟨L, hL, hfin⟩ := LieAlgebra.exists_lieSubalgebra_finrank_eq_alpha F (L := hB.LieAlg)
    have hdim : Module.finrank F L = Module.finrank F (lieSubalgebraEquiv hB L).1 :=
      finrank_map_liePart F L.toSubmodule
    rw [← hfin, hdim]; exact finrank_le_alphaL F ((isLieAbelian_lieSubalgebra_iff hB L).mp hL)
/-- Identification of `PoissonAlgebra.betaL` with `LieAlgebra.beta` on `hB.LieAlg`. -/
theorem betaL_eq_lieAlgebra_beta {B : P →ₗ[F] P →ₗ[F] P} (hB : IsPoissonBracket B) :
    betaL F B = LieAlgebra.beta F hB.LieAlg := by
  apply le_antisymm
  · obtain ⟨I, hI, hAb, hfin⟩ := exists_isLieIdeal_finrank_eq_betaL F B
    let S : {J : Submodule F P // IsLieIdeal B J} := ⟨I, hI⟩
    let J := (lieIdealEquiv hB).symm S
    have hJS : (lieIdealEquiv hB J).1 = I :=
      congrArg Subtype.val ((lieIdealEquiv hB).apply_symm_apply S)
    have hJ : _root_.IsLieAbelian J := (isLieAbelian_lieIdeal_iff hB J).mpr (hJS.symm ▸ hAb)
    have hdim : Module.finrank F J = Module.finrank F I :=
      (finrank_map_liePart F J.toSubmodule).trans
        (congrArg (fun M : Submodule F P ↦ Module.finrank F M) hJS)
    rw [← hfin, ← hdim]; exact LieAlgebra.finrank_le_beta F J hJ
  · obtain ⟨J, hJ, hfin⟩ := LieAlgebra.exists_lieIdeal_finrank_eq_beta F (L := hB.LieAlg)
    have hdim : Module.finrank F J = Module.finrank F (lieIdealEquiv hB J).1 :=
      finrank_map_liePart F J.toSubmodule
    rw [← hfin, hdim]
    exact finrank_le_betaL F (lieIdealEquiv hB J).2 ((isLieAbelian_lieIdeal_iff hB J).mp hJ)
end WithoutTower
variable {P : Type*} [NonUnitalCommRing P] [Module F P] [IsScalarTower F P P]
lemma alpha_def (B : P →ₗ[F] P →ₗ[F] P) :
    alpha F B = sSup {n : ℕ | ∃ A : Submodule F P, IsAbelian B A ∧ Module.finrank F A = n} := rfl
lemma beta_def (B : P →ₗ[F] P →ₗ[F] P) :
    beta F B = sSup {n : ℕ | ∃ I : Submodule F P, (IsIdeal B I ∧ IsAbelian B I) ∧
      Module.finrank F I = n} := rfl
variable [FiniteDimensional F P]
lemma alpha_le_finrank (B : P →ₗ[F] P →ₗ[F] P) : alpha F B ≤ Module.finrank F P :=
  sSup_finrank_le F (isAbelian_bot B)
lemma beta_le_finrank (B : P →ₗ[F] P →ₗ[F] P) : beta F B ≤ Module.finrank F P :=
  sSup_finrank_le F (pred := fun I ↦ IsIdeal B I ∧ IsAbelian B I) ⟨isIdeal_bot B, isAbelian_bot B⟩
lemma finrank_le_alpha {B : P →ₗ[F] P →ₗ[F] P} {A : Submodule F P} (hA : IsAbelian B A) :
    Module.finrank F A ≤ alpha F B := le_csSup (bddAbove_finrank_set F (IsAbelian B)) ⟨A, hA, rfl⟩
lemma finrank_le_beta {B : P →ₗ[F] P →ₗ[F] P} {I : Submodule F P}
    (hI : IsIdeal B I) (hAb : IsAbelian B I) : Module.finrank F I ≤ beta F B :=
  le_csSup (bddAbove_finrank_set F (fun J ↦ IsIdeal B J ∧ IsAbelian B J)) ⟨I, ⟨hI, hAb⟩, rfl⟩
lemma exists_isAbelian_finrank_eq_alpha (B : P →ₗ[F] P →ₗ[F] P) :
    ∃ A : Submodule F P, IsAbelian B A ∧ Module.finrank F A = alpha F B :=
  exists_finrank_eq_sSup F (isAbelian_bot B)
lemma exists_isIdeal_finrank_eq_beta (B : P →ₗ[F] P →ₗ[F] P) :
    ∃ I : Submodule F P, IsIdeal B I ∧ IsAbelian B I ∧ Module.finrank F I = beta F B := by
  obtain ⟨I, ⟨hI, hAb⟩, h⟩ := exists_finrank_eq_sSup F
    (pred := fun J ↦ IsIdeal B J ∧ IsAbelian B J) ⟨isIdeal_bot B, isAbelian_bot B⟩
  exact ⟨I, hI, hAb, h⟩
/-- Every abelian Poisson ideal is an abelian Poisson subalgebra (`beta ≤ alpha`). -/
theorem beta_le_alpha (B : P →ₗ[F] P →ₗ[F] P) : beta F B ≤ alpha F B := by
  obtain ⟨_, _, hAb, h⟩ := exists_isIdeal_finrank_eq_beta F B; exact h ▸ finrank_le_alpha F hAb
/-- Every abelian Poisson subalgebra is associatively abelian (`alpha ≤ alphaA`). -/
theorem alpha_le_alphaA (B : P →ₗ[F] P →ₗ[F] P) : alpha F B ≤ alphaA F P := by
  obtain ⟨_, hAb, h⟩ := exists_isAbelian_finrank_eq_alpha F B
  exact h ▸ finrank_le_alphaA F hAb.isAssocAbelian
/-- Every abelian Poisson subalgebra is Lie-abelian (`alpha ≤ alphaL`). -/
theorem alpha_le_alphaL (B : P →ₗ[F] P →ₗ[F] P) : alpha F B ≤ alphaL F B := by
  obtain ⟨_, hAb, h⟩ := exists_isAbelian_finrank_eq_alpha F B
  exact h ▸ finrank_le_alphaL F hAb.isLieAbelian
/-- Every abelian Poisson ideal is an associative abelian ideal (`beta ≤ betaA`). -/
theorem beta_le_betaA (B : P →ₗ[F] P →ₗ[F] P) : beta F B ≤ betaA F P := by
  obtain ⟨_, hI, hAb, h⟩ := exists_isIdeal_finrank_eq_beta F B
  exact h ▸ finrank_le_betaA F hI.isAssocIdeal hAb.isAssocAbelian
/-- Every abelian Poisson ideal is a Lie-abelian ideal (`beta ≤ betaL`). -/
theorem beta_le_betaL (B : P →ₗ[F] P →ₗ[F] P) : beta F B ≤ betaL F B := by
  obtain ⟨_, hI, hAb, h⟩ := exists_isIdeal_finrank_eq_beta F B
  exact h ▸ finrank_le_betaL F hI.isLieIdeal hAb.isLieAbelian
end Invariants

section Invariance

variable (F : Type*) [Field F]
variable {P Q : Type*} [NonUnitalCommRing P] [Module F P] [IsScalarTower F P P]
variable [NonUnitalCommRing Q] [Module F Q] [IsScalarTower F Q Q]
private lemma map_isAssocAbelian {B₁ : P →ₗ[F] P →ₗ[F] P} {B₂ : Q →ₗ[F] Q →ₗ[F] Q}
    (e : PoissonEquiv F B₁ B₂) {A : Submodule F P} (hA : IsAssocAbelian A) :
    IsAssocAbelian (A.map e.1.toLinearMap) := by
  intro _ hx _ hy
  rcases Submodule.mem_map.mp hx with ⟨x', hx', rfl⟩
  rcases Submodule.mem_map.mp hy with ⟨y', hy', rfl⟩
  change e x' * e y' = 0; rw [← e.map_mul, hA x' hx' y' hy', map_zero]
private lemma map_isLieAbelian {B₁ : P →ₗ[F] P →ₗ[F] P} {B₂ : Q →ₗ[F] Q →ₗ[F] Q}
    (e : PoissonEquiv F B₁ B₂) {A : Submodule F P} (hA : IsLieAbelian B₁ A) :
    IsLieAbelian B₂ (A.map e.1.toLinearMap) := by
  intro _ hx _ hy
  rcases Submodule.mem_map.mp hx with ⟨x', hx', rfl⟩
  rcases Submodule.mem_map.mp hy with ⟨y', hy', rfl⟩
  change B₂ (e x') (e y') = 0; rw [← e.map_bracket, hA x' hx' y' hy', map_zero]
private lemma map_isAbelian {B₁ : P →ₗ[F] P →ₗ[F] P} {B₂ : Q →ₗ[F] Q →ₗ[F] Q}
    (e : PoissonEquiv F B₁ B₂) {A : Submodule F P} (hA : IsAbelian B₁ A) :
    IsAbelian B₂ (A.map e.1.toLinearMap) :=
  fun x hx y hy ↦ ⟨map_isAssocAbelian F e hA.isAssocAbelian x hx y hy,
    map_isLieAbelian F e hA.isLieAbelian x hx y hy⟩
private lemma map_isAssocIdeal {B₁ : P →ₗ[F] P →ₗ[F] P} {B₂ : Q →ₗ[F] Q →ₗ[F] Q}
    (e : PoissonEquiv F B₁ B₂) {I : Submodule F P} (hI : IsAssocIdeal I) :
    IsAssocIdeal (I.map e.1.toLinearMap) := by
  intro _ hx y; rcases Submodule.mem_map.mp hx with ⟨x', hx', rfl⟩
  refine Submodule.mem_map.mpr ⟨x' * PoissonEquiv.symm e y, hI x' hx' _, ?_⟩
  change e (x' * PoissonEquiv.symm e y) = e x' * y; rw [e.map_mul, e.apply_symm_apply]
private lemma map_isLieIdeal {B₁ : P →ₗ[F] P →ₗ[F] P} {B₂ : Q →ₗ[F] Q →ₗ[F] Q}
    (e : PoissonEquiv F B₁ B₂) {I : Submodule F P} (hI : IsLieIdeal B₁ I) :
    IsLieIdeal B₂ (I.map e.1.toLinearMap) := by
  intro _ hx y; rcases Submodule.mem_map.mp hx with ⟨x', hx', rfl⟩
  obtain ⟨h1, h2⟩ := hI x' hx' (PoissonEquiv.symm e y)
  refine ⟨Submodule.mem_map.mpr ⟨B₁ x' (PoissonEquiv.symm e y), h1, ?_⟩,
    Submodule.mem_map.mpr ⟨B₁ (PoissonEquiv.symm e y) x', h2, ?_⟩⟩
  · change e (B₁ x' (PoissonEquiv.symm e y)) = B₂ (e x') y; rw [e.map_bracket, e.apply_symm_apply]
  · change e (B₁ (PoissonEquiv.symm e y) x') = B₂ y (e x'); rw [e.map_bracket, e.apply_symm_apply]
private lemma map_isIdeal {B₁ : P →ₗ[F] P →ₗ[F] P} {B₂ : Q →ₗ[F] Q →ₗ[F] Q}
    (e : PoissonEquiv F B₁ B₂) {I : Submodule F P} (hI : IsIdeal B₁ I) :
    IsIdeal B₂ (I.map e.1.toLinearMap) := by
  rw [isIdeal_iff]; intro x hx y
  have hm := map_isAssocIdeal F e hI.isAssocIdeal x hx y
  obtain ⟨hb1, hb2⟩ := map_isLieIdeal F e hI.isLieIdeal x hx y
  exact ⟨hm, by rwa [mul_comm], hb1, hb2⟩

variable [FiniteDimensional F P] [FiniteDimensional F Q]
private lemma sSup_congr_of_map {B₁ : P →ₗ[F] P →ₗ[F] P} {B₂ : Q →ₗ[F] Q →ₗ[F] Q}
    (e : PoissonEquiv F B₁ B₂) {pP : Submodule F P → Prop} {pQ : Submodule F Q → Prop}
    (hpP : pP ⊥) (hpQ : pQ ⊥)
    (hfwd : ∀ S, pP S → pQ (S.map e.1.toLinearMap))
    (hbwd : ∀ T, pQ T → pP (T.map (PoissonEquiv.symm e).1.toLinearMap)) :
    sSup {n : ℕ | ∃ S : Submodule F P, pP S ∧ Module.finrank F S = n} =
      sSup {n : ℕ | ∃ T : Submodule F Q, pQ T ∧ Module.finrank F T = n} := by
  refine le_antisymm ?_ ?_
  · obtain ⟨S, hS, hfin⟩ := exists_finrank_eq_sSup F hpP
    rw [← hfin, (LinearEquiv.submoduleMap e.1 S).finrank_eq]
    exact le_csSup (bddAbove_finrank_set F pQ) ⟨_, hfwd S hS, rfl⟩
  · obtain ⟨T, hT, hfin⟩ := exists_finrank_eq_sSup F hpQ
    rw [← hfin, (LinearEquiv.submoduleMap (PoissonEquiv.symm e).1 T).finrank_eq]
    exact le_csSup (bddAbove_finrank_set F pP) ⟨_, hbwd T hT, rfl⟩

/-- `PoissonAlgebra.alpha` is invariant under Poisson algebra equivalences. -/
theorem alpha_congr {B₁ : P →ₗ[F] P →ₗ[F] P} {B₂ : Q →ₗ[F] Q →ₗ[F] Q}
    (e : PoissonEquiv F B₁ B₂) : alpha F B₁ = alpha F B₂ :=
  sSup_congr_of_map F e (isAbelian_bot B₁) (isAbelian_bot B₂)
    (fun _ ↦ map_isAbelian F e) (fun _ ↦ map_isAbelian F (PoissonEquiv.symm e))

/-- `PoissonAlgebra.beta` is invariant under Poisson algebra equivalences. -/
theorem beta_congr {B₁ : P →ₗ[F] P →ₗ[F] P} {B₂ : Q →ₗ[F] Q →ₗ[F] Q}
    (e : PoissonEquiv F B₁ B₂) : beta F B₁ = beta F B₂ :=
  sSup_congr_of_map F e ⟨isIdeal_bot B₁, isAbelian_bot B₁⟩ ⟨isIdeal_bot B₂, isAbelian_bot B₂⟩
    (fun _ h ↦ ⟨map_isIdeal F e h.1, map_isAbelian F e h.2⟩)
    (fun _ h ↦ ⟨map_isIdeal F (PoissonEquiv.symm e) h.1,
      map_isAbelian F (PoissonEquiv.symm e) h.2⟩)

/-- `PoissonAlgebra.alphaA` is invariant under Poisson algebra equivalences. -/
theorem alphaA_congr {B₁ : P →ₗ[F] P →ₗ[F] P} {B₂ : Q →ₗ[F] Q →ₗ[F] Q}
    (e : PoissonEquiv F B₁ B₂) : alphaA F P = alphaA F Q :=
  sSup_congr_of_map F e isAssocAbelian_bot isAssocAbelian_bot
    (fun _ ↦ map_isAssocAbelian F e) (fun _ ↦ map_isAssocAbelian F (PoissonEquiv.symm e))

/-- `PoissonAlgebra.betaA` is invariant under Poisson algebra equivalences. -/
theorem betaA_congr {B₁ : P →ₗ[F] P →ₗ[F] P} {B₂ : Q →ₗ[F] Q →ₗ[F] Q}
    (e : PoissonEquiv F B₁ B₂) : betaA F P = betaA F Q :=
  sSup_congr_of_map F e ⟨isAssocIdeal_bot, isAssocAbelian_bot⟩
    ⟨isAssocIdeal_bot, isAssocAbelian_bot⟩
    (fun _ h ↦ ⟨map_isAssocIdeal F e h.1, map_isAssocAbelian F e h.2⟩)
    (fun _ h ↦ ⟨map_isAssocIdeal F (PoissonEquiv.symm e) h.1,
      map_isAssocAbelian F (PoissonEquiv.symm e) h.2⟩)

/-- `PoissonAlgebra.alphaL` is invariant under Poisson algebra equivalences. -/
theorem alphaL_congr {B₁ : P →ₗ[F] P →ₗ[F] P} {B₂ : Q →ₗ[F] Q →ₗ[F] Q}
    (e : PoissonEquiv F B₁ B₂) : alphaL F B₁ = alphaL F B₂ :=
  sSup_congr_of_map F e (isLieAbelian_bot B₁) (isLieAbelian_bot B₂)
    (fun _ ↦ map_isLieAbelian F e) (fun _ ↦ map_isLieAbelian F (PoissonEquiv.symm e))

/-- `PoissonAlgebra.betaL` is invariant under Poisson algebra equivalences. -/
theorem betaL_congr {B₁ : P →ₗ[F] P →ₗ[F] P} {B₂ : Q →ₗ[F] Q →ₗ[F] Q}
    (e : PoissonEquiv F B₁ B₂) : betaL F B₁ = betaL F B₂ :=
  sSup_congr_of_map F e ⟨isLieIdeal_bot B₁, isLieAbelian_bot B₁⟩
    ⟨isLieIdeal_bot B₂, isLieAbelian_bot B₂⟩
    (fun _ h ↦ ⟨map_isLieIdeal F e h.1, map_isLieAbelian F e h.2⟩)
    (fun _ h ↦ ⟨map_isLieIdeal F (PoissonEquiv.symm e) h.1,
      map_isLieAbelian F (PoissonEquiv.symm e) h.2⟩)

end Invariance

end PoissonAlgebra

end Papers.arxiv_2405_05859
