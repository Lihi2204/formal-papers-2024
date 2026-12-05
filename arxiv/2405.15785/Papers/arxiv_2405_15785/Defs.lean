module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. El bourkadi, M. W. Mansouri,
   "Cosymplectic Jacobi-Jordan Algebras", arXiv:2405.15785, https://arxiv.org/abs/2405.15785.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2405_15785/README.md.
-/

public import PaperLib.Algebra.NonAssociative.JacobiJordan.Basic
public import PaperLib.Algebra.NonAssociative.JacobiJordan.Cohomology
public import PaperLib.Algebra.NonAssociative.JacobiJordan.Symplectic
public import PaperLib.LinearAlgebra.Alternating.DividedPower
public import TauCeti.LinearAlgebra.BilinearMap.Multilinear

/-!
# Definitions and Preliminaries for Cosymplectic Jacobi–Jordan Algebras

Foundational definitions of *Cosymplectic Jacobi-Jordan Algebras* (S. El bourkadi, M. W. Mansouri,
`arXiv:2405.15785`): `Symmetrized`, admissible JJ-algebras, `mulLeft_eq_mulRight`, central/double
extensions, and cosymplectic structures. All proofs use standard Lean axioms.
-/

public section

namespace Papers.arxiv_2405_15785

open Module

/-! ### 1. Anti-associator, admissible Jacobi–Jordan, and skew-symmetric algebras -/

/-- The anti-associator `(x, y, z)^⊙ = x * (y * z) + (x * y) * z`. -/
def antiAssociator {A : Type*} [Add A] [Mul A] (x y z : A) : A := x * (y * z) + (x * y) * z
theorem antiAssociator_def {A : Type*} [Add A] [Mul A] (x y z : A) :
    antiAssociator x y z = x * (y * z) + (x * y) * z := by rfl
/-- An algebra `(A, *)` is *anti-associative* if `(x * y) * z = -(x * (y * z))`. -/
def IsAntiAssociative (A : Type*) [AddCommGroup A] [Mul A] : Prop :=
  ∀ x y z : A, (x * y) * z = -(x * (y * z))
theorem isAntiAssociative_def (A : Type*) [AddCommGroup A] [Mul A] :
    IsAntiAssociative A ↔ ∀ x y z : A, (x * y) * z = -(x * (y * z)) := Iff.rfl
@[simp, grind =]
theorem isAntiAssociative_iff_antiAssociator (A : Type*) [AddCommGroup A] [Mul A] :
    IsAntiAssociative A ↔ ∀ x y z : A, antiAssociator x y z = 0 :=
  forall₃_congr fun _ _ _ ↦ by rw [antiAssociator_def, add_eq_zero_iff_eq_neg']

/-- Type synonym equipping `A` with the symmetrized multiplication `x * y + y * x`. -/
@[expose] def Symmetrized (A : Type*) : Type _ := A

namespace Symmetrized
variable {A : Type*}
local notation "S" => Symmetrized A
/-- Canonical equivalence from `A` to `Symmetrized A`. -/
def ofSym : A ≃ S := Equiv.refl A
/-- Canonical map from `Symmetrized A` to `A`. -/
def toSym (x : S) : A := (ofSym (A := A)).symm x
@[simp, grind =] theorem toSym_ofSym (x : A) : (ofSym x).toSym = x := by rfl
@[simp, grind =] theorem ofSym_toSym (x : S) : ofSym x.toSym = x := by rfl
@[ext] theorem ext {x y : S} (h : x.toSym = y.toSym) : x = y := (ofSym (A := A)).symm.injective h
instance instAddCommGroup [AddCommGroup A] : AddCommGroup S := inferInstanceAs (AddCommGroup A)
instance instModule {R : Type*} [Semiring R] [AddCommGroup A] [Module R A] :
    Module R S := inferInstanceAs (Module R A)
instance instMul [Add A] [Mul A] : Mul S where
  mul x y := ofSym (x.toSym * y.toSym + y.toSym * x.toSym)
@[simp, grind =] theorem toSym_zero [AddCommGroup A] : (0 : S).toSym = 0 := by rfl
@[simp, grind =] theorem toSym_neg [AddCommGroup A] (x : S) : (-x).toSym = -x.toSym := by rfl
@[simp, grind =] theorem toSym_add [AddCommGroup A] (x y : S) :
    (x + y).toSym = x.toSym + y.toSym := by rfl
@[simp, grind =] theorem toSym_sub [AddCommGroup A] (x y : S) :
    (x - y).toSym = x.toSym - y.toSym := by rfl
@[simp, grind =] theorem toSym_smul {R : Type*} [Semiring R] [AddCommGroup A] [Module R A]
    (r : R) (x : S) : (r • x).toSym = r • x.toSym := by rfl
@[simp, grind =] theorem toSym_mul [Add A] [Mul A] (x y : S) :
    (x * y).toSym = x.toSym * y.toSym + y.toSym * x.toSym := by rfl
instance instNonUnitalNonAssocCommRing [NonUnitalNonAssocRing A] : NonUnitalNonAssocCommRing S where
  left_distrib _ _ _ := ext <| by simp only [toSym_mul, toSym_add, mul_add, add_mul]; abel
  right_distrib _ _ _ := ext <| by simp only [toSym_mul, toSym_add, add_mul, mul_add]; abel
  zero_mul _ := ext <| by simp
  mul_zero _ := ext <| by simp
  mul_comm _ _ := ext <| by simp [add_comm]
instance instIsScalarTower {R : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
    [IsScalarTower R A A] [SMulCommClass R A A] : IsScalarTower R S S :=
  ⟨fun _ _ _ ↦ ext <| by simp [smul_mul_assoc, mul_smul_comm, smul_add]⟩
instance instSMulCommClass {R : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
    [IsScalarTower R A A] [SMulCommClass R A A] : SMulCommClass R S S :=
  ⟨fun _ _ _ ↦ ext <| by simp [mul_smul_comm, smul_mul_assoc, smul_add]⟩
end Symmetrized

section AdmissibleJJ
variable {A : Type*}
/-- `(A, ⊙)` is an *admissible Jacobi–Jordan algebra* if `Symmetrized A` is Jacobi–Jordan. -/
def IsAdmissibleJJ (A : Type*) [NonUnitalNonAssocRing A] : Prop := IsJacobiJordan (Symmetrized A)
theorem isAdmissibleJJ_def (A : Type*) [NonUnitalNonAssocRing A] :
    IsAdmissibleJJ A ↔ IsJacobiJordan (Symmetrized A) := Iff.rfl
theorem isAdmissibleJJ_iff (A : Type*) [NonUnitalNonAssocRing A] : IsAdmissibleJJ A ↔ ∀ x y z : A,
    ((x * y + y * x) * z + z * (x * y + y * x)) + ((y * z + z * y) * x + x * (y * z + z * y)) +
      ((z * x + x * z) * y + y * (z * x + x * z)) = 0 := by
  rw [isAdmissibleJJ_def, isJacobiJordan_iff]
  refine ⟨fun h x y z ↦ ?_, fun h x y z ↦ Symmetrized.ext ?_⟩
  · simpa using congrArg Symmetrized.toSym
      (h (Symmetrized.ofSym x) (Symmetrized.ofSym y) (Symmetrized.ofSym z))
  · simpa using h x.toSym y.toSym z.toSym
/-- Lemma (L119–125): `A` is admissible JJ iff cyclic sum of `antiAssociator` is alternating. -/
theorem isAdmissibleJJ_iff_cyclic_antiAssociator (A : Type*) [NonUnitalNonAssocRing A] :
    IsAdmissibleJJ A ↔ ∀ x y z : A,
      antiAssociator x y z + antiAssociator y z x + antiAssociator z x y =
        -(antiAssociator x z y + antiAssociator y x z + antiAssociator z y x) := by
  rw [isAdmissibleJJ_iff]; refine forall₃_congr fun x y z ↦ ?_
  rw [← add_eq_zero_iff_eq_neg]; simp only [antiAssociator_def, add_mul, mul_add]
  exact ⟨fun h ↦ by rw [← h]; abel, fun h ↦ by rw [← h]; abel⟩
theorem IsAntiAssociative.isAdmissibleJJ [NonUnitalNonAssocRing A]
    (h : IsAntiAssociative A) : IsAdmissibleJJ A := by
  rw [isAdmissibleJJ_iff_cyclic_antiAssociator]; intro x y z
  simp [(isAntiAssociative_iff_antiAssociator A).mp h]
/-- An algebra `(A, ⊙)` is *right-skew-symmetric* if `(x, y, z)^⊙ + (x, z, y)^⊙ = 0`. -/
def IsRightSkewSymmetric (A : Type*) [AddCommGroup A] [Mul A] : Prop :=
  ∀ x y z : A, antiAssociator x y z + antiAssociator x z y = 0
theorem isRightSkewSymmetric_def (A : Type*) [AddCommGroup A] [Mul A] : IsRightSkewSymmetric A ↔
    ∀ x y z : A, antiAssociator x y z + antiAssociator x z y = 0 := Iff.rfl
@[simp, grind =] theorem isRightSkewSymmetric_iff (A : Type*) [AddCommGroup A] [Mul A] :
    IsRightSkewSymmetric A ↔
      ∀ x y z : A, (x * (y * z) + (x * y) * z) + (x * (z * y) + (x * z) * y) = 0 := Iff.rfl
/-- An algebra `(A, ⊙)` is *left-skew-symmetric* if `(x, y, z)^⊙ + (y, x, z)^⊙ = 0`. -/
def IsLeftSkewSymmetric (A : Type*) [AddCommGroup A] [Mul A] : Prop :=
  ∀ x y z : A, antiAssociator x y z + antiAssociator y x z = 0
theorem isLeftSkewSymmetric_def (A : Type*) [AddCommGroup A] [Mul A] : IsLeftSkewSymmetric A ↔
    ∀ x y z : A, antiAssociator x y z + antiAssociator y x z = 0 := Iff.rfl
@[simp, grind =] theorem isLeftSkewSymmetric_iff (A : Type*) [AddCommGroup A] [Mul A] :
    IsLeftSkewSymmetric A ↔
      ∀ x y z : A, (x * (y * z) + (x * y) * z) + (y * (x * z) + (y * x) * z) = 0 := Iff.rfl
/-- Corollary: any right-skew-symmetric algebra is admissible JJ. -/
theorem IsRightSkewSymmetric.isAdmissibleJJ [NonUnitalNonAssocRing A]
    (h : IsRightSkewSymmetric A) : IsAdmissibleJJ A := by
  rw [isAdmissibleJJ_iff_cyclic_antiAssociator]; intro x y z
  rw [eq_neg_of_add_eq_zero_left (h x y z), eq_neg_of_add_eq_zero_left (h y z x),
    eq_neg_of_add_eq_zero_left (h z x y)]; abel
/-- Corollary: any left-skew-symmetric algebra is admissible JJ. -/
theorem IsLeftSkewSymmetric.isAdmissibleJJ [NonUnitalNonAssocRing A]
    (h : IsLeftSkewSymmetric A) : IsAdmissibleJJ A := by
  rw [isAdmissibleJJ_iff_cyclic_antiAssociator]; intro x y z
  rw [eq_neg_of_add_eq_zero_left (h x y z), eq_neg_of_add_eq_zero_left (h y z x),
    eq_neg_of_add_eq_zero_left (h z x y)]; abel
end AdmissibleJJ

/-! ### 2. Derivations and antiderivations -/

section Derivations
variable {R A : Type*} [CommRing R]
/-- An `R`-linear map `D : A →ₗ[R] A` is a *derivation* if `D (x * y) = D x * y + x * D y`. -/
def IsDerivation [NonUnitalNonAssocRing A] [Module R A] (D : A →ₗ[R] A) : Prop :=
  ∀ x y : A, D (x * y) = D x * y + x * D y
theorem isDerivation_def [NonUnitalNonAssocRing A] [Module R A] (D : A →ₗ[R] A) :
    IsDerivation D ↔ ∀ x y : A, D (x * y) = D x * y + x * D y := Iff.rfl
@[simp, grind =] theorem isDerivation_iff [NonUnitalNonAssocRing A] [Module R A] (D : A →ₗ[R] A) :
    IsDerivation D ↔ ∀ x y : A, D (x * y) = D x * y + x * D y := Iff.rfl
theorem mulLeft_eq_mulRight [NonUnitalNonAssocCommRing A] [Module R A]
    [SMulCommClass R A A] [IsScalarTower R A A] (x : A) :
    LinearMap.mulLeft R x = LinearMap.mulRight R x := LinearMap.ext fun y ↦ mul_comm x y
/-- Remark (L151–152): left multiplication `L_x` on a JJ-algebra is an antiderivation. -/
theorem mulLeft_isAntiderivation [NonUnitalNonAssocCommRing A] [Module R A]
    [SMulCommClass R A A] [IsScalarTower R A A] [IsJacobiJordan A] (x : A) :
    JacobiJordan.IsAntiderivation (JacobiJordan.adjointRep R A) (LinearMap.mulLeft R x) := by
  intro y z; simp only [LinearMap.mulLeft_apply, JacobiJordan.adjointRep_apply]
  have hjac := IsJacobiJordan.jacobi x y z
  rw [mul_comm (y * z) x, mul_comm (z * x) y, mul_comm z x, mul_comm (x * y) z] at hjac
  rw [← sub_zero (x * (y * z)), ← hjac]; abel
end Derivations

/-! ### 3. Central extensions and double extensions of Jacobi–Jordan algebras -/

section CentralCocycle
variable {R J : Type*} [CommRing R] [NonUnitalNonAssocCommRing J] [Module R J]
/-- `θ` is a *central cocycle* if symmetric and `θ (x * y) z + θ (y * z) x + θ (z * x) y = 0`. -/
def IsCentralCocycle (θ : LinearMap.BilinForm R J) : Prop :=
  θ.IsSymm ∧ ∀ x y z : J, θ (x * y) z + θ (y * z) x + θ (z * x) y = 0
theorem isCentralCocycle_def (θ : LinearMap.BilinForm R J) : IsCentralCocycle θ ↔
    θ.IsSymm ∧ ∀ x y z : J, θ (x * y) z + θ (y * z) x + θ (z * x) y = 0 := Iff.rfl
@[simp, grind =] theorem isCentralCocycle_iff (θ : LinearMap.BilinForm R J) : IsCentralCocycle θ ↔
    θ.IsSymm ∧ ∀ x y z : J, θ (x * y) z + θ (y * z) x + θ (z * x) y = 0 := Iff.rfl
end CentralCocycle

/-- Central extension `J_{(θ, e)} = J × R` with `(x, c₁) * (y, c₂) = (x * y, θ x y)`. -/
@[expose] def CentralExt (R J : Type*) [CommRing R] [NonUnitalNonAssocCommRing J] [Module R J]
    (_θ : LinearMap.BilinForm R J) (_hθ : _θ.IsSymm) : Type _ := J × R

namespace CentralExt
/-- Canonical equivalence `J × R ≃ CentralExt R J θ hθ`. -/
def ofProd (R J : Type*) [CommRing R] [NonUnitalNonAssocCommRing J] [Module R J]
    (θ : LinearMap.BilinForm R J) (hθ : θ.IsSymm) : J × R ≃ CentralExt R J θ hθ :=
  Equiv.refl (J × R)
variable {R J : Type*} [CommRing R] [NonUnitalNonAssocCommRing J] [Module R J]
  {θ : LinearMap.BilinForm R J} {hθ : θ.IsSymm}
local notation "CE" => CentralExt R J θ hθ
/-- Unwrap `CentralExt R J θ hθ` to `J × R`. -/
def toProd (u : CE) : J × R := (ofProd R J θ hθ).symm u
@[simp, grind =] theorem toProd_ofProd (p : J × R) : (ofProd R J θ hθ p).toProd = p := by rfl
@[simp, grind =] theorem ofProd_toProd (u : CE) : ofProd R J θ hθ u.toProd = u := by rfl
@[ext] theorem ext {u v : CE} (h : u.toProd = v.toProd) : u = v :=
  (ofProd R J θ hθ).symm.injective h
instance instAddCommGroup : AddCommGroup CE := inferInstanceAs (AddCommGroup (J × R))
instance instModule : Module R CE := inferInstanceAs (Module R (J × R))
instance instMul : Mul CE where
  mul u v := ofProd R J θ hθ (u.toProd.1 * v.toProd.1, θ u.toProd.1 v.toProd.1)
@[simp, grind =] theorem toProd_zero : (0 : CE).toProd = 0 := by rfl
@[simp, grind =] theorem toProd_neg (u : CE) : (-u).toProd = -u.toProd := by rfl
@[simp, grind =] theorem toProd_add (u v : CE) : (u + v).toProd = u.toProd + v.toProd := by rfl
@[simp, grind =] theorem toProd_sub (u v : CE) : (u - v).toProd = u.toProd - v.toProd := by rfl
@[simp, grind =] theorem toProd_smul (r : R) (u : CE) : (r • u).toProd = r • u.toProd := by rfl
@[simp, grind =] theorem toProd_mul (u v : CE) :
    (u * v).toProd = (u.toProd.1 * v.toProd.1, θ u.toProd.1 v.toProd.1) := by rfl
/-- Inclusion `J →ₗ[R] CentralExt R J θ hθ` sending `x ↦ (x, 0)`. -/
def inl : J →ₗ[R] CE where
  toFun x := ofProd R J θ hθ (x, 0); map_add' _ _ := ext (by simp); map_smul' _ _ := ext (by simp)
@[simp, grind =] theorem toProd_inl (x : J) : (inl x : CE).toProd = (x, 0) := by rfl
/-- Central generator `e = (0, 1)` of `CentralExt R J θ hθ`. -/
def eVec : CE := ofProd R J θ hθ (0, 1)
@[simp, grind =] theorem toProd_eVec : (eVec : CE).toProd = (0, 1) := by rfl
theorem decompose (u : CE) : u = inl u.toProd.1 + u.toProd.2 • eVec := by ext <;> simp
instance instNonUnitalNonAssocCommRing : NonUnitalNonAssocCommRing CE where
  left_distrib _ _ _ := ext <| by
    simp only [toProd_mul, toProd_add, Prod.fst_add, mul_add, map_add]; rfl
  right_distrib _ _ _ := ext <| by
    simp only [toProd_mul, toProd_add, Prod.fst_add, add_mul, map_add, LinearMap.add_apply]; rfl
  zero_mul _ := ext <| by simp
  mul_zero _ := ext <| by simp
  mul_comm _ _ := ext <| Prod.ext (by simp [mul_comm]) (by simp [hθ.eq])
instance instIsScalarTower [IsScalarTower R J J] : IsScalarTower R CE CE :=
  ⟨fun _ _ _ ↦ ext <| by simp [smul_mul_assoc]⟩
instance instSMulCommClass [SMulCommClass R J J] : SMulCommClass R CE CE :=
  ⟨fun _ _ _ ↦ ext <| by simp [mul_smul_comm]⟩
@[simp, grind =] theorem inl_mul_inl (x y : J) :
    (inl x : CE) * inl y = inl (x * y) + θ x y • eVec := by ext <;> simp
@[simp, grind =] theorem eVec_mul (u : CE) : (eVec : CE) * u = 0 := by ext <;> simp
@[simp, grind =] theorem mul_eVec (u : CE) : u * (eVec : CE) = 0 := by ext <;> simp
/-- Cocycle condition: `CentralExt R J θ hθ` is Jacobi–Jordan iff
`J` is Jacobi–Jordan and `θ` is a central cocycle. -/
theorem isJacobiJordan_iff :
    IsJacobiJordan CE ↔ IsJacobiJordan J ∧ IsCentralCocycle θ := by
  rw [_root_.isJacobiJordan_iff, _root_.isJacobiJordan_iff, isCentralCocycle_iff]
  refine ⟨fun h ↦ ⟨fun x y z ↦ ?_, hθ, fun x y z ↦ ?_⟩, fun ⟨hJ, _, hθc⟩ u v w ↦
      ext <| Prod.ext (by simpa using hJ _ _ _) (by simpa using hθc _ _ _)⟩
  · simpa using congrArg (·.toProd.1) (h (inl x) (inl y) (inl z))
  · simpa using congrArg (·.toProd.2) (h (inl x) (inl y) (inl z))
end CentralExt

/-- Double extension `J̃ = ⟨d⟩ ⊕ J ⊕ ⟨e⟩ = K × J × K` by `(θ, φ, lam, a)`. -/
@[expose] def DoubleExt (K J : Type*) [Field K] [NonUnitalNonAssocCommRing J] [Module K J]
    (_θ : LinearMap.BilinForm K J) (_φ : J →ₗ[K] J) (_lam : Module.Dual K J) (_a : J)
    (_hθ : _θ.IsSymm) : Type _ := K × J × K

namespace DoubleExt
/-- Canonical equivalence `K × J × K ≃ DoubleExt K J θ φ lam a hθ`. -/
def ofProd (K J : Type*) [Field K] [NonUnitalNonAssocCommRing J] [Module K J]
    (θ : LinearMap.BilinForm K J) (φ : J →ₗ[K] J) (lam : Module.Dual K J) (a : J)
    (hθ : θ.IsSymm) : K × J × K ≃ DoubleExt K J θ φ lam a hθ := Equiv.refl (K × J × K)
variable {K J : Type*} [Field K] [NonUnitalNonAssocCommRing J] [Module K J]
  {θ : LinearMap.BilinForm K J} {φ : J →ₗ[K] J} {lam : Module.Dual K J} {a : J} {hθ : θ.IsSymm}
local notation "DE" => DoubleExt K J θ φ lam a hθ
/-- Unwrap `DoubleExt K J θ φ lam a hθ` to `K × J × K`. -/
def toProd (u : DE) : K × J × K := (ofProd K J θ φ lam a hθ).symm u
@[simp, grind =] theorem toProd_ofProd (p : K × J × K) :
    (ofProd K J θ φ lam a hθ p).toProd = p := by rfl
@[simp, grind =] theorem ofProd_toProd (u : DE) :
    ofProd K J θ φ lam a hθ u.toProd = u := by rfl
@[ext] theorem ext {u v : DE} (h : u.toProd = v.toProd) : u = v :=
  (ofProd K J θ φ lam a hθ).symm.injective h
instance instAddCommGroup : AddCommGroup DE := inferInstanceAs (AddCommGroup (K × J × K))
instance instModule : Module K DE := inferInstanceAs (Module K (K × J × K))
instance instMul : Mul DE where
  mul u v := let p := u.toProd; let q := v.toProd
    ofProd K J θ φ lam a hθ (0, p.2.1 * q.2.1 + p.1 • φ q.2.1 + q.1 • φ p.2.1 + (p.1 * q.1) • a,
      θ p.2.1 q.2.1 + p.1 * lam q.2.1 + q.1 * lam p.2.1)
@[simp, grind =] theorem toProd_zero : (0 : DE).toProd = 0 := by rfl
@[simp, grind =] theorem toProd_neg (u : DE) : (-u).toProd = -u.toProd := by rfl
@[simp, grind =] theorem toProd_add (u v : DE) : (u + v).toProd = u.toProd + v.toProd := by rfl
@[simp, grind =] theorem toProd_sub (u v : DE) : (u - v).toProd = u.toProd - v.toProd := by rfl
@[simp, grind =] theorem toProd_smul (r : K) (u : DE) : (r • u).toProd = r • u.toProd := by rfl
@[simp, grind =] theorem toProd_mul (u v : DE) :
    (u * v).toProd = (0, u.toProd.2.1 * v.toProd.2.1 + u.toProd.1 • φ v.toProd.2.1 +
        v.toProd.1 • φ u.toProd.2.1 + (u.toProd.1 * v.toProd.1) • a,
      θ u.toProd.2.1 v.toProd.2.1 + u.toProd.1 * lam v.toProd.2.1 +
        v.toProd.1 * lam u.toProd.2.1) := by rfl
/-- Inclusion `J →ₗ[K] DoubleExt K J θ φ lam a hθ` sending `x ↦ (0, x, 0)`. -/
def inl : J →ₗ[K] DE :=
  ⟨⟨fun x ↦ ofProd K J θ φ lam a hθ (0, x, 0), fun _ _ ↦ ext (by simp)⟩,
    fun _ _ ↦ ext (by simp)⟩
@[simp, grind =] theorem toProd_inl (x : J) : (inl x : DE).toProd = (0, x, 0) := by rfl
/-- Distinguished generator `d = (1, 0, 0)` of `DoubleExt K J θ φ lam a hθ`. -/
def dVec : DE := ofProd K J θ φ lam a hθ (1, 0, 0)
@[simp, grind =] theorem toProd_dVec : (dVec : DE).toProd = (1, 0, 0) := by rfl
/-- Central generator `e = (0, 0, 1)` of `DoubleExt K J θ φ lam a hθ`. -/
def eVec : DE := ofProd K J θ φ lam a hθ (0, 0, 1)
@[simp, grind =] theorem toProd_eVec : (eVec : DE).toProd = (0, 0, 1) := by rfl
theorem decompose (u : DE) :
    u = u.toProd.1 • dVec + inl u.toProd.2.1 + u.toProd.2.2 • eVec := by ext <;> simp
instance instNonUnitalNonAssocCommRing : NonUnitalNonAssocCommRing DE where
  left_distrib _ _ _ := ext <| Prod.ext (by simp) <| Prod.ext
    (by simp [mul_add, smul_add, add_smul]; abel) (by simp; ring)
  right_distrib _ _ _ := ext <| Prod.ext (by simp) <| Prod.ext
    (by simp [add_mul, smul_add, add_smul]; abel) (by simp; ring)
  zero_mul _ := ext <| by simp
  mul_zero _ := ext <| by simp
  mul_comm u v := by
    ext <;> simp only [toProd_mul]
    · rw [mul_comm u.toProd.2.1 v.toProd.2.1, mul_comm u.toProd.1 v.toProd.1]; abel
    · rw [hθ.eq u.toProd.2.1 v.toProd.2.1]; ring
instance instIsScalarTower [IsScalarTower K J J] : IsScalarTower K DE DE where
  smul_assoc r u v := by
    ext <;> simp only [toProd_smul, toProd_mul, Prod.smul_fst, Prod.smul_snd, map_smul,
      LinearMap.smul_apply, smul_mul_assoc, smul_add, smul_smul, smul_eq_mul, mul_zero] <;>
      first | rw [mul_assoc r u.toProd.1 v.toProd.1, mul_comm v.toProd.1 r] | ring
instance instSMulCommClass [SMulCommClass K J J] : SMulCommClass K DE DE where
  smul_comm r u v := by
    ext <;> simp only [toProd_smul, toProd_mul, Prod.smul_fst, Prod.smul_snd, map_smul,
      mul_smul_comm, smul_add, smul_smul, smul_eq_mul, mul_zero] <;>
      first | rw [mul_comm u.toProd.1 r, mul_left_comm r u.toProd.1 v.toProd.1] | ring
@[simp, grind =] theorem dVec_mul_dVec : (dVec : DE) * dVec = inl a := by ext <;> simp
@[simp, grind =] theorem dVec_mul_inl (x : J) :
    (dVec : DE) * inl x = inl (φ x) + lam x • eVec := by ext <;> simp
@[simp, grind =] theorem inl_mul_inl (x y : J) :
    (inl x : DE) * inl y = inl (x * y) + θ x y • eVec := by ext <;> simp
@[simp, grind =] theorem eVec_mul (u : DE) : (eVec : DE) * u = 0 := by ext <;> simp
@[simp, grind =] theorem mul_eVec (u : DE) : u * (eVec : DE) = 0 := by ext <;> simp
/-- Linear endomorphism `D : CentralExt K J θ hθ →ₗ[K] CentralExt K J θ hθ`,
`(x, c) ↦ (φ x, lam x)`. -/
def centralEnd (θ : LinearMap.BilinForm K J) {hθ : θ.IsSymm} (φ : J →ₗ[K] J)
    (lam : Module.Dual K J) : CentralExt K J θ hθ →ₗ[K] CentralExt K J θ hθ where
  toFun u := CentralExt.ofProd K J θ hθ (φ u.toProd.1, lam u.toProd.1)
  map_add' _ _ := CentralExt.ext <| by simp [map_add]
  map_smul' _ _ := CentralExt.ext <| by simp [map_smul]
local notation "CE" => CentralExt K J θ hθ
@[simp, grind =] theorem toProd_centralEnd (u : CE) :
    (centralEnd θ (hθ := hθ) φ lam u).toProd = (φ u.toProd.1, lam u.toProd.1) := by rfl
/-- Canonical embedding `CentralExt K J θ hθ →ₗ[K] DoubleExt K J θ φ lam a hθ`. -/
def ofCentral : CE →ₗ[K] DE :=
  ⟨⟨fun u ↦ ofProd K J θ φ lam a hθ (0, u.toProd.1, u.toProd.2), fun _ _ ↦ by ext <;> simp⟩,
    fun _ _ ↦ by ext <;> simp⟩
@[simp, grind =] theorem toProd_ofCentral (u : CE) :
    (ofCentral u : DE).toProd = (0, u.toProd.1, u.toProd.2) := by rfl
private theorem ofCentral_mul (u v : CE) :
    (ofCentral u : DE) * ofCentral v = ofCentral (u * v) := by ext <;> simp
private theorem dVec_mul_ofCentral (u : CE) :
    (dVec : DE) * ofCentral u = ofCentral (centralEnd θ φ lam u) := by ext <;> simp
private theorem ofCentral_injective : Function.Injective (ofCentral : CE →ₗ[K] DE) := by
  intro u v h; have hp := congrArg toProd h
  exact CentralExt.ext (Prod.ext (congrArg (·.2.1) hp) (congrArg (·.2.2) hp))
private theorem decompose_central (u : DE) :
    u = u.toProd.1 • dVec +
      ofCentral (CentralExt.ofProd K J θ hθ (u.toProd.2.1, u.toProd.2.2)) := by
  ext <;> simp
private def jacobiSum {B : Type*} [NonUnitalNonAssocCommRing B] (p q r : B) : B :=
  (p * q) * r + (q * r) * p + (r * p) * q
private theorem jacobiSum_symm12 {B : Type*} [NonUnitalNonAssocCommRing B] (p q r : B) :
    jacobiSum p q r = jacobiSum q p r := by
  dsimp only [jacobiSum]; rw [mul_comm p q, mul_comm q r, mul_comm r p]; abel
private theorem jacobiSum_cyc {B : Type*} [NonUnitalNonAssocCommRing B] (p q r : B) :
    jacobiSum p q r = jacobiSum q r p := by dsimp only [jacobiSum]; abel
private theorem jacobiSum_lin {B : Type*} [NonUnitalNonAssocCommRing B] [Module K B]
    [IsScalarTower K B B] [SMulCommClass K B B] (c : K) (p₁ p₂ q r : B) :
    jacobiSum (c • p₁ + p₂) q r = c • jacobiSum p₁ q r + jacobiSum p₂ q r := by
  dsimp only [jacobiSum]; simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add]
  abel
private theorem jacobiSum_all [IsScalarTower K J J] [SMulCommClass K J J]
    (hddd : jacobiSum (dVec : DE) dVec dVec = 0)
    (hddc : ∀ u : CE, jacobiSum (dVec : DE) dVec (ofCentral u) = 0)
    (hdcc : ∀ u v : CE, jacobiSum (dVec : DE) (ofCentral u) (ofCentral v) = 0)
    (hccc : ∀ u v w : CE, jacobiSum (ofCentral u : DE) (ofCentral v) (ofCentral w) = 0)
    (p q r : DE) : jacobiSum p q r = 0 := by
  have b1 : ∀ {q r : DE}, jacobiSum dVec q r = 0 →
      (∀ u : CE, jacobiSum (ofCentral u) q r = 0) → ∀ p : DE, jacobiSum p q r = 0 :=
    fun hd hc p ↦ by rw [decompose_central p, jacobiSum_lin, hd, hc, smul_zero, add_zero]
  have b3 : ∀ {p q : DE}, jacobiSum p q dVec = 0 →
      (∀ w : CE, jacobiSum p q (ofCentral w) = 0) → ∀ r : DE, jacobiSum p q r = 0 :=
    fun hd hc r ↦ by
      rw [jacobiSum_cyc, jacobiSum_cyc]
      exact b1 (by rw [← jacobiSum_cyc, ← jacobiSum_cyc]; exact hd)
        (fun w ↦ by rw [← jacobiSum_cyc, ← jacobiSum_cyc]; exact hc w) r
  have hdcr := fun v ↦ b3 (by rw [← jacobiSum_cyc]; exact hddc v) (hdcc v)
  have hccr := fun u v ↦ b3 (by rw [← jacobiSum_cyc]; exact hdcc u v) (hccc u v)
  refine b1 ?_ (fun u ↦ ?_) p
  · rw [jacobiSum_symm12]; exact b1 (b3 hddd hddc r)
      (fun v ↦ by rw [jacobiSum_symm12]; exact hdcr v r) q
  · rw [jacobiSum_symm12]; exact b1 (hdcr u r)
      (fun v ↦ by rw [jacobiSum_symm12]; exact hccr u v r) q

/-- Proposition 2.1: `DoubleExt` is Jacobi–Jordan iff
`CentralExt K J θ hθ` is Jacobi–Jordan and `D = centralEnd θ φ lam` is an antiderivation with
`D (inl a) = 0` and `D^2 = -1/2 • L_{inl a}`. -/
theorem isJacobiJordan_iff_antideriv [IsScalarTower K J J] [SMulCommClass K J J]
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    IsJacobiJordan DE ↔ IsJacobiJordan CE ∧
      JacobiJordan.IsAntiderivation (JacobiJordan.adjointRep K CE)
        (centralEnd θ (hθ := hθ) φ lam) ∧
      centralEnd θ (hθ := hθ) φ lam (CentralExt.inl a) = 0 ∧ ∀ u : CE,
        centralEnd θ (hθ := hθ) φ lam (centralEnd θ (hθ := hθ) φ lam u) =
          -((2 : K)⁻¹ • (CentralExt.inl a * u)) := by
  rw [_root_.isJacobiJordan_iff, _root_.isJacobiJordan_iff]
  let D := centralEnd θ (hθ := hθ) φ lam; let a₀ : CE := CentralExt.inl a
  have hinj := @ofCentral_injective K J _ _ _ θ φ lam a hθ
  have hd_a₀ : (dVec : DE) * dVec = ofCentral a₀ := by ext <;> simp [a₀]
  have hcd (u : CE) : ofCentral u * (dVec : DE) = ofCentral (centralEnd θ φ lam u) := by
    rw [mul_comm, dVec_mul_ofCentral]
  have hj_ccc (u v w : CE) : jacobiSum (ofCentral u : DE) (ofCentral v) (ofCentral w) =
      ofCentral ((u * v) * w + (v * w) * u + (w * u) * v) := by
    simp only [jacobiSum, ofCentral_mul, map_add]
  have hj_dcc (u v : CE) : jacobiSum (dVec : DE) (ofCentral u) (ofCentral v) =
      ofCentral (D (u * v) + u * D v + v * D u) := by
    simp only [jacobiSum, D, dVec_mul_ofCentral, hcd, ofCentral_mul, ← map_add]
    congr 1; rw [mul_comm (centralEnd θ φ lam u) v, mul_comm (centralEnd θ φ lam v) u]; abel
  have hj_ddc (u : CE) : jacobiSum (dVec : DE) dVec (ofCentral u) =
      ofCentral (a₀ * u + (2 : K) • D (D u)) := by
    simp only [jacobiSum, D, hd_a₀, dVec_mul_ofCentral, hcd, ofCentral_mul, ← map_add,
      add_assoc, two_smul]
  have hj_ddd : jacobiSum (dVec : DE) dVec dVec = ofCentral ((3 : K) • D a₀) := by
    simp only [jacobiSum, D, hd_a₀, hcd]
    rw [show (3 : K) = 1 + 1 + 1 by norm_num, add_smul, add_smul, one_smul, map_add, map_add]
  constructor
  · intro hJJ
    refine ⟨fun u v w ↦ hinj ?_, fun u v ↦ ?_, ?_, fun u ↦ ?_⟩
    · rw [map_zero, ← hj_ccc]; exact hJJ (ofCentral u) (ofCentral v) (ofCentral w)
    · have h0 : D (u * v) + u * D v + v * D u = 0 :=
        hinj <| by rw [map_zero, ← hj_dcc]; exact hJJ dVec (ofCentral u) (ofCentral v)
      simp only [JacobiJordan.adjointRep_apply]; rw [← sub_zero (D (u * v)), ← h0]; abel
    · have h3D : (3 : K) • D a₀ = 0 := hinj <| by rw [map_zero, ← hj_ddd]; exact hJJ dVec dVec dVec
      simpa [smul_smul, inv_mul_cancel₀ h3] using congrArg ((3 : K)⁻¹ • ·) h3D
    · have h2D : a₀ * u + (2 : K) • D (D u) = 0 :=
        hinj <| by rw [map_zero, ← hj_ddc]; exact hJJ dVec dVec (ofCentral u)
      simpa [smul_smul, inv_mul_cancel₀ h2, smul_neg] using
        congrArg ((2 : K)⁻¹ • ·) (eq_neg_of_add_eq_zero_right h2D)
  · rintro ⟨hC, hAder, hDa, hD2⟩
    refine jacobiSum_all (by rw [hj_ddd, hDa, smul_zero, map_zero])
      (fun u ↦ by rw [hj_ddc, hD2 u, smul_neg, smul_smul, mul_inv_cancel₀ h2, one_smul,
        add_neg_cancel, map_zero])
      (fun u v ↦ by
        have h0 : D (u * v) + u * D v + v * D u = 0 := by
          have := hAder u v; simp only [JacobiJordan.adjointRep_apply] at this; rw [this]; abel
        rw [hj_dcc, h0, map_zero])
      (fun u v w ↦ by rw [hj_ccc, hC, map_zero])

/-- Componentwise Jacobi–Jordan characterization of `DoubleExt` (Prop 2.1 `\label{pr 2.1}`, and
Remark `\label{c0}`). -/
theorem isJacobiJordan_iff [IsScalarTower K J J] [SMulCommClass K J J]
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    IsJacobiJordan DE ↔ IsJacobiJordan J ∧ IsCentralCocycle θ ∧
      JacobiJordan.IsAntiderivation (JacobiJordan.adjointRep K J) φ ∧
      φ a = 0 ∧ (∀ x : J, (2 : K) • φ (φ x) = -(a * x)) ∧
      lam a = 0 ∧ (∀ x y : J, lam (x * y) = -θ (φ x) y - θ (φ y) x) ∧
      (∀ x : J, θ a x = -(2 : K) * lam (φ x)) := by
  rw [isJacobiJordan_iff_antideriv h2 h3, CentralExt.isJacobiJordan_iff, and_assoc]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨hAder, hDa, hD2⟩
    refine ⟨fun x y ↦ ?_, ?_, fun x ↦ ?_, ?_, fun x y ↦ ?_, fun x ↦ ?_⟩
    · simpa [JacobiJordan.adjointRep_apply] using
        congrArg (·.toProd.1) (hAder (CentralExt.inl x) (CentralExt.inl y))
    · simpa using congrArg (·.toProd.1) hDa
    · have h' : φ (φ x) = -((2 : K)⁻¹ • (a * x)) := by
        simpa using congrArg (·.toProd.1) (hD2 (CentralExt.inl x))
      rw [h', smul_neg, smul_smul, mul_inv_cancel₀ h2, one_smul]
    · simpa using congrArg (·.toProd.2) hDa
    · have h' : lam (x * y) = -θ x (φ y) - θ y (φ x) := by
        simpa using congrArg (·.toProd.2) (hAder (CentralExt.inl x) (CentralExt.inl y))
      rw [h', hθ.eq x (φ y), hθ.eq y (φ x)]; abel
    · have hmul := congrArg ((2 : K) * ·)
        (by simpa using congrArg (·.toProd.2) (hD2 (CentralExt.inl x)) :
          lam (φ x) = -((2 : K)⁻¹ * θ a x))
      field_simp [h2] at hmul; rw [← neg_neg (θ a x), ← hmul]; ring
  · rintro ⟨hφ, hφa, hφ2, hlama, hlam_mul, hθa⟩
    refine ⟨fun u v ↦ CentralExt.ext <| Prod.ext ?_ ?_, CentralExt.ext (Prod.ext hφa hlama),
      fun u ↦ CentralExt.ext <| Prod.ext ?_ ?_⟩
    · simpa [JacobiJordan.adjointRep_apply] using hφ u.toProd.1 v.toProd.1
    · have h := hlam_mul u.toProd.1 v.toProd.1
      rw [hθ.eq (φ u.toProd.1) v.toProd.1, hθ.eq (φ v.toProd.1) u.toProd.1] at h
      simpa [sub_eq_add_neg, add_comm] using h
    · simpa [smul_smul, inv_mul_cancel₀ h2, smul_neg] using
        congrArg ((2 : K)⁻¹ • ·) (hφ2 u.toProd.1)
    · have h' : lam (φ u.toProd.1) = -((2 : K)⁻¹ * θ a u.toProd.1) := by
        rw [hθa u.toProd.1]; field_simp [h2]
      simpa using h'
end DoubleExt

/-! ### 4. Almost cosymplectic and cosymplectic Jacobi–Jordan algebras -/

section AlmostCosymplectic
variable {K J : Type*} [Field K] [AddCommGroup J] [Module K J]
/-- Convert a linear form `α : Module.Dual K J` into a `1`-alternating form. -/
def toOneForm (α : Module.Dual K J) : J [⋀^Fin 1]→ₗ[K] K :=
  AlternatingMap.ofSubsingleton K J K (0 : Fin 1) α
theorem toOneForm_def (α : Module.Dual K J) :
    toOneForm α = AlternatingMap.ofSubsingleton K J K (0 : Fin 1) α := by rfl
@[simp, grind =] theorem toOneForm_apply (α : Module.Dual K J) (v : Fin 1 → J) :
    toOneForm α v = α (v 0) := by rfl
/-- An *almost cosymplectic structure* `(α, ω)` on `J` consists of a nonzero `1`-form `α` and an
alternating bilinear form `ω` nondegenerate on `ker α`. -/
structure IsAlmostCosymplectic (α : Module.Dual K J) (ω : LinearMap.BilinForm K J) : Prop where
  /-- Alternating condition on `ω`. -/
  isAlt : ω.IsAlt
  /-- Nonvanishing of `α`. -/
  alpha_ne_zero : α ≠ 0
  /-- Nondegeneracy of the restriction of `ω` to `ker α`. -/
  restrict_nondegenerate : (ω.restrict (LinearMap.ker α)).Nondegenerate
theorem isAlmostCosymplectic_def (α : Module.Dual K J) (ω : LinearMap.BilinForm K J) :
    IsAlmostCosymplectic α ω ↔ ω.IsAlt ∧ α ≠ 0 ∧ (ω.restrict (LinearMap.ker α)).Nondegenerate :=
  ⟨fun h ↦ ⟨h.isAlt, h.alpha_ne_zero, h.restrict_nondegenerate⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩
@[simp, grind =] theorem isAlmostCosymplectic_iff (α : Module.Dual K J)
    (ω : LinearMap.BilinForm K J) : IsAlmostCosymplectic α ω ↔
      ω.IsAlt ∧ α ≠ 0 ∧ (ω.restrict (LinearMap.ker α)).Nondegenerate := isAlmostCosymplectic_def α ω
/-- Literal exterior-power formulation `α ∧ ω^n ≠ 0` in dimension `2n + 1`. -/
def IsAlmostCosymplecticLiteral (α : Module.Dual K J) (ω : LinearMap.BilinForm K J) : Prop :=
  ∃ (hω : ω.IsAlt) (n : ℕ), Module.finrank K J = 2 * n + 1 ∧
    AlternatingMap.wedge (toOneForm α) (AlternatingMap.wedgePow hω.toAlternatingMap n) ≠ 0
theorem isAlmostCosymplecticLiteral_def (α : Module.Dual K J) (ω : LinearMap.BilinForm K J) :
    IsAlmostCosymplecticLiteral α ω ↔ ∃ (hω : ω.IsAlt) (n : ℕ),
      Module.finrank K J = 2 * n + 1 ∧
        AlternatingMap.wedge (toOneForm α)
          (AlternatingMap.wedgePow hω.toAlternatingMap n) ≠ 0 :=
  Iff.rfl
@[simp, grind =] theorem isAlmostCosymplecticLiteral_iff (α : Module.Dual K J)
    (ω : LinearMap.BilinForm K J) : IsAlmostCosymplecticLiteral α ω ↔
      ∃ (hω : ω.IsAlt) (n : ℕ), Module.finrank K J = 2 * n + 1 ∧
        AlternatingMap.wedge (toOneForm α)
          (AlternatingMap.wedgePow hω.toAlternatingMap n) ≠ 0 :=
  isAlmostCosymplecticLiteral_def α ω
/-- Divided-power formulation `α ∧ γ_n(ω) ≠ 0` in dimension `2n + 1`. -/
def IsAlmostCosymplecticDivided (α : Module.Dual K J) (ω : LinearMap.BilinForm K J) : Prop :=
  ∃ (hω : ω.IsAlt) (n : ℕ), Module.finrank K J = 2 * n + 1 ∧
    AlternatingMap.wedge (toOneForm α) (AlternatingMap.dividedPow hω.toAlternatingMap n) ≠ 0
theorem isAlmostCosymplecticDivided_def (α : Module.Dual K J) (ω : LinearMap.BilinForm K J) :
    IsAlmostCosymplecticDivided α ω ↔ ∃ (hω : ω.IsAlt) (n : ℕ),
      Module.finrank K J = 2 * n + 1 ∧
        AlternatingMap.wedge (toOneForm α)
          (AlternatingMap.dividedPow hω.toAlternatingMap n) ≠ 0 :=
  Iff.rfl
@[simp, grind =] theorem isAlmostCosymplecticDivided_iff (α : Module.Dual K J)
    (ω : LinearMap.BilinForm K J) : IsAlmostCosymplecticDivided α ω ↔
      ∃ (hω : ω.IsAlt) (n : ℕ), Module.finrank K J = 2 * n + 1 ∧
        AlternatingMap.wedge (toOneForm α)
          (AlternatingMap.dividedPow hω.toAlternatingMap n) ≠ 0 :=
  isAlmostCosymplecticDivided_def α ω
end AlmostCosymplectic

section FlatPsi
variable {K J : Type*} [CommRing K] [AddCommGroup J] [Module K J]
/-- Canonical flat map `Ψ(x) = ω(x, ·) + α(x) α`. -/
def cosymplecticFlatPsi (α : Module.Dual K J) (ω : LinearMap.BilinForm K J) :
    J →ₗ[K] Module.Dual K J where
  toFun x := ω x + α x • α
  map_add' _ _ := by ext; simp [add_mul]; abel
  map_smul' _ _ := by ext; simp [smul_smul]
theorem cosymplecticFlatPsi_def (α : Module.Dual K J) (ω : LinearMap.BilinForm K J) :
    ∀ x : J, cosymplecticFlatPsi α ω x = ω x + α x • α := fun _ ↦ by rfl
@[simp, grind =] theorem cosymplecticFlatPsi_apply (α : Module.Dual K J)
    (ω : LinearMap.BilinForm K J) (x : J) : cosymplecticFlatPsi α ω x = ω x + α x • α := by rfl
end FlatPsi

namespace IsAlmostCosymplectic
variable {K J : Type*} [Field K] [AddCommGroup J] [Module K J]
  {α : Module.Dual K J} {ω : LinearMap.BilinForm K J}
theorem injective_cosymplecticFlatPsi (h : IsAlmostCosymplectic α ω) :
    Function.Injective (cosymplecticFlatPsi α ω) := by
  rw [injective_iff_map_eq_zero]; intro x hx
  have hxx : ω x x + α x * α x = 0 := by simpa using LinearMap.congr_fun hx x
  rw [h.isAlt.self_eq_zero x, zero_add, mul_self_eq_zero] at hxx
  exact congrArg Subtype.val <| h.restrict_nondegenerate.1 ⟨x, hxx⟩ fun y ↦ by
    simpa [hxx] using LinearMap.congr_fun hx y.1
theorem bijective_cosymplecticFlatPsi [FiniteDimensional K J] (h : IsAlmostCosymplectic α ω) :
    Function.Bijective (cosymplecticFlatPsi α ω) :=
  ⟨h.injective_cosymplecticFlatPsi,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank Subspace.dual_finrank_eq.symm).mp
      h.injective_cosymplecticFlatPsi⟩
theorem exists_reebVector [FiniteDimensional K J] (h : IsAlmostCosymplectic α ω) :
    ∃! ξ : J, α ξ = 1 ∧ ∀ y : J, ω ξ y = 0 := by
  obtain ⟨ξ, hξ⟩ := h.bijective_cosymplecticFlatPsi.2 α
  have heval : ∀ y, ω ξ y + α ξ * α y = α y := fun y ↦ by simpa using LinearMap.congr_fun hξ y
  have hidem : α ξ * (α ξ - 1) = 0 := by
    have := heval ξ; rw [h.isAlt.self_eq_zero ξ, zero_add] at this; linear_combination this
  have hαξ : α ξ = 1 := (mul_eq_zero.mp hidem).elim (fun h0 ↦ absurd (by
    have hξ0 : ξ = 0 := congrArg Subtype.val <| h.restrict_nondegenerate.1 ⟨ξ, h0⟩ fun y ↦ by
      simpa [h0, LinearMap.mem_ker.mp y.2] using heval y.1
    ext y; simpa [hξ0, h0] using (heval y).symm) h.alpha_ne_zero) sub_eq_zero.mp
  exact ⟨ξ, ⟨hαξ, fun y ↦ by have hy := heval y; rw [hαξ, one_mul] at hy; exact add_eq_right.mp hy⟩,
    fun ξ' ⟨hα', hω'⟩ ↦ h.injective_cosymplecticFlatPsi <| by rw [hξ]; ext y; simp [hα', hω' y]⟩
end IsAlmostCosymplectic

section ReebVector
variable {K J : Type*} [Field K] [AddCommGroup J] [Module K J] [FiniteDimensional K J]
  {α : Module.Dual K J} {ω : LinearMap.BilinForm K J}
/-- The unique Reeb vector `ξ = Ψ⁻¹(α)` of a finite-dimensional almost cosymplectic structure. -/
noncomputable def reebVector (h : IsAlmostCosymplectic α ω) : J :=
  (LinearEquiv.ofBijective (cosymplecticFlatPsi α ω) h.bijective_cosymplecticFlatPsi).symm α
theorem cosymplecticFlatPsi_reebVector (h : IsAlmostCosymplectic α ω) :
    cosymplecticFlatPsi α ω (reebVector h) = α :=
  (LinearEquiv.ofBijective _ h.bijective_cosymplecticFlatPsi).apply_symm_apply α
@[simp, grind =] theorem reebVector_alpha (h : IsAlmostCosymplectic α ω) :
    α (reebVector h) = 1 := by
  obtain ⟨ξ, ⟨hα, hω⟩, _⟩ := h.exists_reebVector
  have hΨ : cosymplecticFlatPsi α ω ξ = α := by ext y; simp [hα, hω y]
  rw [← h.injective_cosymplecticFlatPsi (hΨ.trans (cosymplecticFlatPsi_reebVector h).symm), hα]
@[simp, grind =] theorem reebVector_omega (h : IsAlmostCosymplectic α ω) (y : J) :
    ω (reebVector h) y = 0 := by
  simpa using LinearMap.congr_fun (cosymplecticFlatPsi_reebVector h) y
@[simp, grind =] theorem reebVector_omega_right (h : IsAlmostCosymplectic α ω) (y : J) :
    ω y (reebVector h) = 0 := by rw [← h.isAlt.neg_eq (reebVector h) y, reebVector_omega, neg_zero]
theorem eq_reebVector_of_alpha_of_omega (h : IsAlmostCosymplectic α ω) {x : J}
    (hα : α x = 1) (hω : ∀ y : J, ω x y = 0) : x = reebVector h :=
  h.injective_cosymplecticFlatPsi <| by rw [cosymplecticFlatPsi_reebVector]; ext y; simp [hα, hω y]
end ReebVector

section CosymplecticStructure
variable {K J : Type*} [Field K] [NonUnitalNonAssocCommRing J] [Module K J]
/-- A *cosymplectic structure* `(α, ω)` on a Jacobi–Jordan algebra `J`. -/
structure IsCosymplectic (α : Module.Dual K J) (ω : LinearMap.BilinForm K J) : Prop extends
  IsAlmostCosymplectic α ω where
  /-- Vanishing of `α` on products: `α (x * y) = 0`. -/
  alpha_mul (x y : J) : α (x * y) = 0
  /-- Cyclic cocycle identity: `ω (x * y) z + ω (y * z) x + ω (z * x) y = 0`. -/
  omega_cyclic (x y z : J) : ω (x * y) z + ω (y * z) x + ω (z * x) y = 0
theorem isCosymplectic_def (α : Module.Dual K J) (ω : LinearMap.BilinForm K J) :
    IsCosymplectic α ω ↔ IsAlmostCosymplectic α ω ∧ (∀ x y : J, α (x * y) = 0) ∧
      (∀ x y z : J, ω (x * y) z + ω (y * z) x + ω (z * x) y = 0) :=
  ⟨fun h ↦ ⟨h.toIsAlmostCosymplectic, h.alpha_mul, h.omega_cyclic⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩
theorem isCosymplectic_iff (α : Module.Dual K J) (ω : LinearMap.BilinForm K J) :
    IsCosymplectic α ω ↔ IsAlmostCosymplectic α ω ∧ (∀ x y : J, α (x * y) = 0) ∧
      (∀ x y z : J, ω (x * y) z + ω (y * z) x + ω (z * x) y = 0) := isCosymplectic_def α ω
end CosymplecticStructure

/-- An isomorphism of cosymplectic Jacobi–Jordan algebras `(J₁, α₁, ω₁) ≃ (J₂, α₂, ω₂)`. -/
structure CosymplecticEquiv {K J₁ J₂ : Type*} [CommRing K]
    [NonUnitalNonAssocCommRing J₁] [Module K J₁] [NonUnitalNonAssocCommRing J₂] [Module K J₂]
    (α₁ : Module.Dual K J₁) (ω₁ : LinearMap.BilinForm K J₁)
    (α₂ : Module.Dual K J₂) (ω₂ : LinearMap.BilinForm K J₂) extends
  JacobiJordanEquiv K J₁ J₂ where
  /-- Compatibility with the 1-forms `α₂ (Φ x) = α₁ x`. -/
  map_alpha' (x : J₁) : α₂ (toFun x) = α₁ x
  /-- Compatibility with the 2-forms `ω₂ (Φ x) (Φ y) = ω₁ x y`. -/
  map_omega' (x y : J₁) : ω₂ (toFun x) (toFun y) = ω₁ x y

namespace CosymplecticEquiv
section Basic
variable {K J J₁ J₂ J₃ : Type*} [CommRing K] [NonUnitalNonAssocCommRing J] [Module K J]
  [NonUnitalNonAssocCommRing J₁] [Module K J₁] [NonUnitalNonAssocCommRing J₂] [Module K J₂]
  [NonUnitalNonAssocCommRing J₃] [Module K J₃] {α : Module.Dual K J}
  {ω : LinearMap.BilinForm K J} {α₁ : Module.Dual K J₁} {ω₁ : LinearMap.BilinForm K J₁}
  {α₂ : Module.Dual K J₂} {ω₂ : LinearMap.BilinForm K J₂} {α₃ : Module.Dual K J₃}
  {ω₃ : LinearMap.BilinForm K J₃}
instance instEquivLike : EquivLike (CosymplecticEquiv α₁ ω₁ α₂ ω₂) J₁ J₂ where
  coe e := e.toFun; inv e := e.invFun; left_inv e := e.left_inv'; right_inv e := e.right_inv'
  coe_injective' f g h₁ _ := by cases f; cases g; congr; exact DFunLike.coe_injective h₁
instance instLinearEquivClass : LinearEquivClass (CosymplecticEquiv α₁ ω₁ α₂ ω₂) K J₁ J₂ where
  map_add e := e.map_add'; map_smulₛₗ e := e.map_smul'
instance instMulHomClass : MulHomClass (CosymplecticEquiv α₁ ω₁ α₂ ω₂) J₁ J₂ where
  map_mul e := e.map_mul'
@[ext] theorem ext {e₁ e₂ : CosymplecticEquiv α₁ ω₁ α₂ ω₂} (h : ∀ x : J₁, e₁ x = e₂ x) :
    e₁ = e₂ := DFunLike.ext e₁ e₂ h
@[simp, grind =] theorem map_alpha (e : CosymplecticEquiv α₁ ω₁ α₂ ω₂) (x : J₁) :
    α₂ (e x) = α₁ x := e.map_alpha' x
@[simp, grind =] theorem map_omega (e : CosymplecticEquiv α₁ ω₁ α₂ ω₂) (x y : J₁) :
    ω₂ (e x) (e y) = ω₁ x y := e.map_omega' x y
/-- Identity cosymplectic isomorphism `(J, α, ω) ≃ (J, α, ω)`. -/
def refl (α : Module.Dual K J) (ω : LinearMap.BilinForm K J) : CosymplecticEquiv α ω α ω :=
  ⟨⟨LinearEquiv.refl K J, fun _ _ ↦ rfl⟩, fun _ ↦ rfl, fun _ _ ↦ rfl⟩
@[simp, grind =] theorem refl_apply (x : J) : refl α ω x = x := by rfl
/-- Inverse of a cosymplectic isomorphism. -/
def symm (e : CosymplecticEquiv α₁ ω₁ α₂ ω₂) : CosymplecticEquiv α₂ ω₂ α₁ ω₁ where
  toJacobiJordanEquiv := e.toJacobiJordanEquiv.symm
  map_alpha' x := (e.map_alpha' (e.toJacobiJordanEquiv.symm x)).symm.trans
    (congrArg α₂ (e.toJacobiJordanEquiv.apply_symm_apply x))
  map_omega' x y := (e.map_omega' _ _).symm.trans (congrArg₂ (fun u v ↦ ω₂ u v)
    (e.toJacobiJordanEquiv.apply_symm_apply x) (e.toJacobiJordanEquiv.apply_symm_apply y))
@[simp, grind =] theorem symm_apply_apply (e : CosymplecticEquiv α₁ ω₁ α₂ ω₂) (x : J₁) :
    e.symm (e x) = x := e.left_inv' x
@[simp, grind =] theorem apply_symm_apply (e : CosymplecticEquiv α₁ ω₁ α₂ ω₂) (y : J₂) :
    e (e.symm y) = y := e.right_inv' y
/-- Composition of cosymplectic isomorphisms. -/
def trans (e₁ : CosymplecticEquiv α₁ ω₁ α₂ ω₂) (e₂ : CosymplecticEquiv α₂ ω₂ α₃ ω₃) :
    CosymplecticEquiv α₁ ω₁ α₃ ω₃ where
  toLinearEquiv := e₁.toLinearEquiv.trans e₂.toLinearEquiv
  map_mul' x y := by change e₂ (e₁ (x * y)) = e₂ (e₁ x) * e₂ (e₁ y); rw [map_mul, map_mul]
  map_alpha' x := by change α₃ (e₂ (e₁ x)) = α₁ x; rw [e₂.map_alpha, e₁.map_alpha]
  map_omega' x y := by change ω₃ (e₂ (e₁ x)) (e₂ (e₁ y)) = ω₁ x y; rw [e₂.map_omega, e₁.map_omega]
@[simp, grind =] theorem trans_apply (e₁ : CosymplecticEquiv α₁ ω₁ α₂ ω₂)
    (e₂ : CosymplecticEquiv α₂ ω₂ α₃ ω₃) (x : J₁) : e₁.trans e₂ x = e₂ (e₁ x) := by rfl
end Basic

section Invariance
variable {K J₁ J₂ : Type*} [Field K]
  [NonUnitalNonAssocCommRing J₁] [Module K J₁] [NonUnitalNonAssocCommRing J₂] [Module K J₂]
  {α₁ : Module.Dual K J₁} {ω₁ : LinearMap.BilinForm K J₁}
  {α₂ : Module.Dual K J₂} {ω₂ : LinearMap.BilinForm K J₂}
private theorem isAlmostCosymplectic_of_equiv (e : CosymplecticEquiv α₁ ω₁ α₂ ω₂)
    (h : IsAlmostCosymplectic α₁ ω₁) : IsAlmostCosymplectic α₂ ω₂ := by
  have halt : ω₂.IsAlt := fun y ↦ by rw [← e.apply_symm_apply y, e.map_omega]; exact h.isAlt _
  have hnd : ∀ y : LinearMap.ker α₂, (∀ w : LinearMap.ker α₁, ω₁ (e.symm y.1) w.1 = 0) →
      y = 0 := fun y hy ↦ Subtype.ext <| by
    have hy0 : e.symm y.1 = 0 := congrArg Subtype.val <| h.restrict_nondegenerate.1
      ⟨e.symm y.1, by simp [LinearMap.mem_ker, e.symm.map_alpha, LinearMap.mem_ker.mp y.2]⟩ hy
    change y.1 = 0; rw [← e.apply_symm_apply y.1, hy0, map_zero]
  have hw (w : LinearMap.ker α₁) : e w.1 ∈ LinearMap.ker α₂ := by
    simp [LinearMap.mem_ker, e.map_alpha, LinearMap.mem_ker.mp w.2]
  have hrel (y : J₂) (w : J₁) : ω₁ (e.symm y) w = ω₂ y (e w) := by
    rw [← e.map_omega, e.apply_symm_apply]
  refine ⟨halt, fun h0 ↦ h.alpha_ne_zero <| by
      ext x; simpa [e.map_alpha] using LinearMap.congr_fun h0 (e x),
    ⟨fun y hy ↦ hnd y fun w ↦ (hrel y.1 w.1).trans (hy ⟨e w.1, hw w⟩),
    fun y hy ↦ hnd y fun w ↦ (hrel y.1 w.1).trans <| by
      rw [← halt.neg_eq, neg_eq_zero]; exact hy ⟨e w.1, hw w⟩⟩⟩
private theorem isCosymplectic_of_equiv (e : CosymplecticEquiv α₁ ω₁ α₂ ω₂)
    (h : IsCosymplectic α₁ ω₁) : IsCosymplectic α₂ ω₂ :=
  ⟨isAlmostCosymplectic_of_equiv e h.toIsAlmostCosymplectic,
    fun x y ↦ by
      simpa [← e.map_alpha, map_mul e, e.apply_symm_apply] using h.alpha_mul (e.symm x) (e.symm y),
    fun x y z ↦ by simpa [← e.map_omega, map_mul e, e.apply_symm_apply] using
      h.omega_cyclic (e.symm x) (e.symm y) (e.symm z)⟩
theorem isAlmostCosymplectic_iff (e : CosymplecticEquiv α₁ ω₁ α₂ ω₂) :
    IsAlmostCosymplectic α₁ ω₁ ↔ IsAlmostCosymplectic α₂ ω₂ :=
  ⟨isAlmostCosymplectic_of_equiv e, isAlmostCosymplectic_of_equiv e.symm⟩
theorem isCosymplectic_iff (e : CosymplecticEquiv α₁ ω₁ α₂ ω₂) :
    IsCosymplectic α₁ ω₁ ↔ IsCosymplectic α₂ ω₂ :=
  ⟨isCosymplectic_of_equiv e, isCosymplectic_of_equiv e.symm⟩
end Invariance
end CosymplecticEquiv

end Papers.arxiv_2405_15785
