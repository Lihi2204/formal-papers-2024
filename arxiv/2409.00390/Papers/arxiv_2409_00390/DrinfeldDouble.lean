module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisabete Barreiro, Saïd Benayadi, Carla
   Rizzo, "Bialgebra theory for nearly associative algebras and LR-algebras: Equivalence,
   characterization, and LR-Yang-Baxter equation", arXiv:2409.00390v2,
   https://arxiv.org/abs/2409.00390v2, DOI: https://doi.org/10.1016/j.laa.2025.02.017. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_00390.Coalgebras
public import Papers.arxiv_2409_00390.CoalgebraDuality

/-!
# The Drinfeld–Zhelyabin Double of a Nearly Associative Algebra and Coalgebra

Formalization of the Drinfeld–Zhelyabin double `DrinfeldDouble R A Δ`, dual actions
`dualLeftAct` and `dualRightAct`, the invariant quadratic pairing `doublePairing Δ`, subalgebra
embeddings `DrinfeldDouble.inl` and `DrinfeldDouble.inr`, and quadratic consequences from
Section 6 of E. Barreiro, S. Benayadi, and C. Rizzo (`arXiv:2409.00390v2`, `main.tex` lines
`1396–1441`), under standard Lean axioms.

## Main declarations

- `dualLeftAct`, `dualRightAct`, `dual_dualLeftAct_eq`, `dual_dualRightAct_eq`.
- `DrinfeldDouble`, `DrinfeldDouble.toDouble`, `DrinfeldDouble.ofDouble`,
  `DrinfeldDouble.inl`, `DrinfeldDouble.inr`, `DrinfeldDouble.eq_inl_add_inr`,
  subalgebra transfer theorems `isNearlyAssociative_of_double`, etc.
- `doublePairing`, `isSymm_doublePairing`, `nondegenerate_doublePairing`,
  `isInvariant_doublePairing`, `isQuadratic_doublePairing`.
- `drinfeldDouble_r_l_na_tfae`, `drinfeldDouble_isQuadratic_and_subalgebras`,
  `drinfeldDouble_of_dualMul_isQuadratic`, `isNALAlgebra_pair_of_bialgebra`.

## Source correspondence

`main.tex`, Section 6 (`1396–1441`). Errata: none in lines
`1396–1441`.
-/

public section

namespace Papers.arxiv_2409_00390

open NearlyAssociative
open scoped NearlyAssociative TensorProduct

universe u v

/-! ### 1. Dual left and right actions on `A` -/

section DualActions

variable {R : Type u} {A : Type v} [CommSemiring R] [AddCommMonoid A] [Module R A]

/-- Dual left action `L_f^*(y) = (id ⊗ f)(Δ y)` of `Module.Dual R A` on `A` induced by a
comultiplication `Δ : A →ₗ[R] A ⊗[R] A` (`main.tex:1412–1413`). -/
def dualLeftAct (Δ : A →ₗ[R] A ⊗[R] A) : Module.Dual R A →ₗ[R] A →ₗ[R] A where
  toFun f := (TensorProduct.rid R A).toLinearMap ∘ₗ f.lTensor A ∘ₗ Δ
  map_add' _ _ := by ext y; simp [LinearMap.lTensor_add]
  map_smul' _ _ := by ext y; simp [LinearMap.lTensor_smul]

/-- Definitional formula for `dualLeftAct`. -/
theorem dualLeftAct_def (Δ : A →ₗ[R] A ⊗[R] A) (f : Module.Dual R A) :
    dualLeftAct Δ f = (TensorProduct.rid R A).toLinearMap ∘ₗ f.lTensor A ∘ₗ Δ := by rfl

/-- Evaluation of `dualLeftAct`. -/
@[simp, grind =] theorem dualLeftAct_apply (Δ : A →ₗ[R] A ⊗[R] A) (f : Module.Dual R A) (y : A) :
    dualLeftAct Δ f y = TensorProduct.rid R A (f.lTensor A (Δ y)) := by rfl

/-- Duality identity `h (L_f^*(y)) = (h ⋆ f)(y)` for `dualLeftAct` (`main.tex:1413`). -/
theorem dual_dualLeftAct_eq (Δ : A →ₗ[R] A ⊗[R] A) (f : Module.Dual R A) (y : A) :
    ∀ h : Module.Dual R A, h (dualLeftAct Δ f y) = dualMul Δ h f y := fun h ↦ by
  have heq : h ∘ₗ (TensorProduct.rid R A).toLinearMap ∘ₗ f.lTensor A =
      TensorProduct.dualDistrib R A A (h ⊗ₜ[R] f) :=
    TensorProduct.ext' fun _ _ ↦ by simp [mul_comm]
  rw [dualLeftAct_apply, dualMul_apply]
  exact LinearMap.congr_fun heq (Δ y)

/-- Dual right action `R_g^*(x) = (g ⊗ id)(Δ x)` of `Module.Dual R A` on `A` induced by a
comultiplication `Δ : A →ₗ[R] A ⊗[R] A` (`main.tex:1412–1413`). -/
def dualRightAct (Δ : A →ₗ[R] A ⊗[R] A) : Module.Dual R A →ₗ[R] A →ₗ[R] A where
  toFun g := (TensorProduct.lid R A).toLinearMap ∘ₗ g.rTensor A ∘ₗ Δ
  map_add' _ _ := by ext x; simp [LinearMap.rTensor_add]
  map_smul' _ _ := by ext x; simp [LinearMap.rTensor_smul]

/-- Definitional formula for `dualRightAct`. -/
theorem dualRightAct_def (Δ : A →ₗ[R] A ⊗[R] A) (g : Module.Dual R A) :
    dualRightAct Δ g = (TensorProduct.lid R A).toLinearMap ∘ₗ g.rTensor A ∘ₗ Δ := by rfl

/-- Evaluation of `dualRightAct`. -/
@[simp, grind =] theorem dualRightAct_apply (Δ : A →ₗ[R] A ⊗[R] A) (g : Module.Dual R A) (x : A) :
    dualRightAct Δ g x = TensorProduct.lid R A (g.rTensor A (Δ x)) := by rfl

/-- Duality identity `h (R_g^*(x)) = (g ⋆ h)(x)` for `dualRightAct` (`main.tex:1413`). -/
theorem dual_dualRightAct_eq (Δ : A →ₗ[R] A ⊗[R] A) (g : Module.Dual R A) (x : A) :
    ∀ h : Module.Dual R A, h (dualRightAct Δ g x) = dualMul Δ g h x := fun h ↦ by
  have heq : h ∘ₗ (TensorProduct.lid R A).toLinearMap ∘ₗ g.rTensor A =
      TensorProduct.dualDistrib R A A (g ⊗ₜ[R] h) :=
    TensorProduct.ext' fun _ _ ↦ by simp
  rw [dualRightAct_apply, dualMul_apply]
  exact LinearMap.congr_fun heq (Δ x)

end DualActions

/-! ### 2. Drinfeld–Zhelyabin double `DrinfeldDouble R A Δ` -/

/-- The *Drinfeld–Zhelyabin double* `DrinfeldDouble R A Δ` of a nonassociative `R`-algebra `A`
and comultiplication `Δ : A →ₗ[R] A ⊗[R] A`, with underlying `R`-module `A × Module.Dual R A`
(`main.tex:1405–1410`). -/
@[expose] def DrinfeldDouble (R : Type u) (A : Type v) [CommSemiring R] [AddCommMonoid A]
    [Module R A] (_ : A →ₗ[R] A ⊗[R] A) : Type (max u v) :=
  A × Module.Dual R A

namespace DrinfeldDouble

section ModuleOps

variable {R : Type u} {A : Type v} [CommSemiring R] [AddCommMonoid A] [Module R A]

/-- Canonical bijection from `A × Module.Dual R A` to `DrinfeldDouble R A Δ`. -/
@[expose] def toDouble (Δ : A →ₗ[R] A ⊗[R] A) :
    A × Module.Dual R A ≃ DrinfeldDouble R A Δ :=
  Equiv.refl _

/-- Canonical bijection from `DrinfeldDouble R A Δ` to `A × Module.Dual R A`. -/
@[expose] def ofDouble {Δ : A →ₗ[R] A ⊗[R] A} :
    DrinfeldDouble R A Δ ≃ A × Module.Dual R A :=
  Equiv.refl _

@[simp, grind =] theorem ofDouble_toDouble {Δ : A →ₗ[R] A ⊗[R] A} (p : A × Module.Dual R A) :
    ofDouble (toDouble Δ p) = p := by rfl

@[simp, grind =] theorem toDouble_ofDouble {Δ : A →ₗ[R] A ⊗[R] A} (p : DrinfeldDouble R A Δ) :
    toDouble Δ (ofDouble p) = p := by rfl

@[ext] theorem ext {Δ : A →ₗ[R] A ⊗[R] A} {p q : DrinfeldDouble R A Δ}
    (h : ofDouble p = ofDouble q) : p = q := h

/-- `Nontrivial` transfers to `DrinfeldDouble R A Δ`. -/
instance instNontrivial [Nontrivial (A × Module.Dual R A)] {Δ : A →ₗ[R] A ⊗[R] A} :
    Nontrivial (DrinfeldDouble R A Δ) := ‹Nontrivial (A × Module.Dual R A)›

/-- `Subsingleton` transfers to `DrinfeldDouble R A Δ`. -/
instance instSubsingleton [Subsingleton A] [Subsingleton (Module.Dual R A)]
    {Δ : A →ₗ[R] A ⊗[R] A} : Subsingleton (DrinfeldDouble R A Δ) :=
  inferInstanceAs (Subsingleton (A × Module.Dual R A))

/-- Default inhabited witness on `DrinfeldDouble R A Δ`. -/
instance instInhabited {Δ : A →ₗ[R] A ⊗[R] A} : Inhabited (DrinfeldDouble R A Δ) :=
  ⟨toDouble Δ (0, 0)⟩

/-- Additive commutative monoid structure on `DrinfeldDouble R A Δ`. -/
instance instAddCommMonoid {Δ : A →ₗ[R] A ⊗[R] A} : AddCommMonoid (DrinfeldDouble R A Δ) :=
  inferInstanceAs (AddCommMonoid (A × Module.Dual R A))

/-- Scalar action on `DrinfeldDouble R A Δ` inherited from `A × Module.Dual R A`. -/
instance instSMul {S : Type*} [SMul S A] [SMul S (Module.Dual R A)] {Δ : A →ₗ[R] A ⊗[R] A} :
    SMul S (DrinfeldDouble R A Δ) := inferInstanceAs (SMul S (A × Module.Dual R A))

/-- `Module` structure on `DrinfeldDouble R A Δ` inherited from `A × Module.Dual R A`. -/
instance instModule {S : Type*} [Semiring S] [Module S A] [Module S (Module.Dual R A)]
    {Δ : A →ₗ[R] A ⊗[R] A} : Module S (DrinfeldDouble R A Δ) :=
  inferInstanceAs (Module S (A × Module.Dual R A))

@[simp, grind =] theorem toDouble_zero {Δ : A →ₗ[R] A ⊗[R] A} :
    toDouble Δ (0 : A × Module.Dual R A) = 0 := by rfl

@[simp, grind =] theorem ofDouble_zero {Δ : A →ₗ[R] A ⊗[R] A} :
    ofDouble (0 : DrinfeldDouble R A Δ) = 0 := by rfl

@[simp, grind =] theorem toDouble_add {Δ : A →ₗ[R] A ⊗[R] A} (p q : A × Module.Dual R A) :
    toDouble Δ (p + q) = toDouble Δ p + toDouble Δ q := by rfl

@[simp, grind =] theorem ofDouble_add {Δ : A →ₗ[R] A ⊗[R] A} (p q : DrinfeldDouble R A Δ) :
    ofDouble (p + q) = ofDouble p + ofDouble q := by rfl

@[simp, grind =] theorem toDouble_smul {S : Type*} [SMul S A] [SMul S (Module.Dual R A)]
    {Δ : A →ₗ[R] A ⊗[R] A} (s : S) (p : A × Module.Dual R A) :
    toDouble Δ (s • p) = s • toDouble Δ p := by rfl

@[simp, grind =] theorem ofDouble_smul {S : Type*} [SMul S A] [SMul S (Module.Dual R A)]
    {Δ : A →ₗ[R] A ⊗[R] A} (s : S) (p : DrinfeldDouble R A Δ) :
    ofDouble (s • p) = s • ofDouble p := by rfl

/-- `R`-linear equivalence `(A × Module.Dual R A) ≃ₗ[R] DrinfeldDouble R A Δ`. -/
def linearEquiv (Δ : A →ₗ[R] A ⊗[R] A) :
    (A × Module.Dual R A) ≃ₗ[R] DrinfeldDouble R A Δ :=
  { toDouble Δ with map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

@[simp, grind =] theorem linearEquiv_apply (Δ : A →ₗ[R] A ⊗[R] A) (p : A × Module.Dual R A) :
    linearEquiv Δ p = toDouble Δ p := by rfl

@[simp, grind =] theorem linearEquiv_symm_apply (Δ : A →ₗ[R] A ⊗[R] A)
    (p : DrinfeldDouble R A Δ) : (linearEquiv Δ).symm p = ofDouble p := by rfl

end ModuleOps

section GroupOps

variable {R : Type u} {A : Type v} [CommRing R] [AddCommGroup A] [Module R A]

/-- Additive commutative group structure on `DrinfeldDouble R A Δ`. -/
instance instAddCommGroup {Δ : A →ₗ[R] A ⊗[R] A} : AddCommGroup (DrinfeldDouble R A Δ) :=
  inferInstanceAs (AddCommGroup (A × Module.Dual R A))

@[simp, grind =] theorem toDouble_neg {Δ : A →ₗ[R] A ⊗[R] A} (p : A × Module.Dual R A) :
    toDouble Δ (-p) = -toDouble Δ p := by rfl

@[simp, grind =] theorem ofDouble_neg {Δ : A →ₗ[R] A ⊗[R] A} (p : DrinfeldDouble R A Δ) :
    ofDouble (-p) = -ofDouble p := by rfl

@[simp, grind =] theorem toDouble_sub {Δ : A →ₗ[R] A ⊗[R] A} (p q : A × Module.Dual R A) :
    toDouble Δ (p - q) = toDouble Δ p - toDouble Δ q := by rfl

@[simp, grind =] theorem ofDouble_sub {Δ : A →ₗ[R] A ⊗[R] A} (p q : DrinfeldDouble R A Δ) :
    ofDouble (p - q) = ofDouble p - ofDouble q := by rfl

end GroupOps

section MulOps

variable {R : Type u} {A : Type v} [CommSemiring R] [NonUnitalNonAssocSemiring A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

/-- Multiplication on the Drinfeld–Zhelyabin double `DrinfeldDouble R A Δ`:
`(x, f) * (y, g) = (x * y + L_f^*(y) + R_g^*(x), f ⋆ g + L_x^*(g) + R_y^*(f))`
(`main.tex:1407–1410`). -/
instance instMul {Δ : A →ₗ[R] A ⊗[R] A} : Mul (DrinfeldDouble R A Δ) :=
  ⟨fun p q ↦ toDouble Δ
    ((ofDouble p).1 * (ofDouble q).1 +
        dualLeftAct Δ (ofDouble p).2 (ofDouble q).1 +
        dualRightAct Δ (ofDouble q).2 (ofDouble p).1,
      dualMul Δ (ofDouble p).2 (ofDouble q).2 +
        dualLeftMap (LinearMap.mul R A).flip (ofDouble p).1 (ofDouble q).2 +
        dualRightMap (LinearMap.mul R A) (ofDouble q).1 (ofDouble p).2)⟩

/-- Definitional formula for multiplication in `DrinfeldDouble R A Δ`. -/
theorem mul_def {Δ : A →ₗ[R] A ⊗[R] A} (p q : DrinfeldDouble R A Δ) :
    p * q = toDouble Δ
      ((ofDouble p).1 * (ofDouble q).1 +
          dualLeftAct Δ (ofDouble p).2 (ofDouble q).1 +
          dualRightAct Δ (ofDouble q).2 (ofDouble p).1,
        dualMul Δ (ofDouble p).2 (ofDouble q).2 +
          dualLeftMap (LinearMap.mul R A).flip (ofDouble p).1 (ofDouble q).2 +
          dualRightMap (LinearMap.mul R A) (ofDouble q).1 (ofDouble p).2) := by rfl

@[simp, grind =] theorem ofDouble_mul {Δ : A →ₗ[R] A ⊗[R] A} (p q : DrinfeldDouble R A Δ) :
    ofDouble (p * q) =
      ((ofDouble p).1 * (ofDouble q).1 +
          dualLeftAct Δ (ofDouble p).2 (ofDouble q).1 +
          dualRightAct Δ (ofDouble q).2 (ofDouble p).1,
        dualMul Δ (ofDouble p).2 (ofDouble q).2 +
          dualLeftMap (LinearMap.mul R A).flip (ofDouble p).1 (ofDouble q).2 +
          dualRightMap (LinearMap.mul R A) (ofDouble q).1 (ofDouble p).2) := by rfl

@[simp, grind =] theorem toDouble_mul_toDouble {Δ : A →ₗ[R] A ⊗[R] A}
    (p q : A × Module.Dual R A) :
    toDouble Δ p * toDouble Δ q = toDouble Δ
      (p.1 * q.1 + dualLeftAct Δ p.2 q.1 + dualRightAct Δ q.2 p.1,
        dualMul Δ p.2 q.2 + dualLeftMap (LinearMap.mul R A).flip p.1 q.2 +
          dualRightMap (LinearMap.mul R A) q.1 p.2) := by rfl

/-- `NonUnitalNonAssocSemiring` structure on `DrinfeldDouble R A Δ`. -/
instance instNonUnitalNonAssocSemiring {Δ : A →ₗ[R] A ⊗[R] A} :
    NonUnitalNonAssocSemiring (DrinfeldDouble R A Δ) where
  __ := instAddCommMonoid
  __ := instMul
  zero_mul p := ext <| Prod.ext (by simp) (by simp)
  mul_zero p := ext <| Prod.ext (by simp) (by simp)
  left_distrib p q t := ext <| Prod.ext
    (by simp only [ofDouble_mul, ofDouble_add, Prod.fst_add, Prod.snd_add, mul_add, map_add,
      LinearMap.add_apply]; abel)
    (by simp only [ofDouble_mul, ofDouble_add, Prod.fst_add, Prod.snd_add, map_add,
      LinearMap.add_apply]; abel)
  right_distrib p q t := ext <| Prod.ext
    (by simp only [ofDouble_mul, ofDouble_add, Prod.fst_add, Prod.snd_add, add_mul, map_add,
      LinearMap.add_apply]; abel)
    (by simp only [ofDouble_mul, ofDouble_add, Prod.fst_add, Prod.snd_add, map_add,
      LinearMap.add_apply]; abel)

/-- Left scalar tower compatibility on `DrinfeldDouble R A Δ`. -/
instance instIsScalarTower {Δ : A →ₗ[R] A ⊗[R] A} :
    IsScalarTower R (DrinfeldDouble R A Δ) (DrinfeldDouble R A Δ) where
  smul_assoc r p q := by
    change (r • p) * q = r • (p * q)
    apply ext; refine Prod.ext ?_ ?_ <;> simp [smul_mul_assoc, smul_add]

/-- Right scalar commutativity on `DrinfeldDouble R A Δ`. -/
instance instSMulCommClass {Δ : A →ₗ[R] A ⊗[R] A} :
    SMulCommClass R (DrinfeldDouble R A Δ) (DrinfeldDouble R A Δ) where
  smul_comm r p q := by
    change r • (p * q) = p * (r • q)
    apply ext; refine Prod.ext ?_ ?_ <;> simp [mul_smul_comm, smul_add]

/-- Canonical `NonUnitalAlgHom` embedding `A →ₙₐ[R] DrinfeldDouble R A Δ`, `x ↦ (x, 0)`. -/
def inl (Δ : A →ₗ[R] A ⊗[R] A) : A →ₙₐ[R] DrinfeldDouble R A Δ where
  toFun x := toDouble Δ (x, 0)
  map_zero' := rfl
  map_add' _ _ := ext <| Prod.ext rfl (by simp)
  map_smul' _ _ := ext <| Prod.ext rfl (by simp)
  map_mul' _ _ := ext <| Prod.ext (by simp) (by simp)

/-- Canonical `NonUnitalAlgHom` embedding `DualAlg Δ →ₙₐ[R] DrinfeldDouble R A Δ`,
`f ↦ (0, f)`. -/
def inr (Δ : A →ₗ[R] A ⊗[R] A) : DualAlg Δ →ₙₐ[R] DrinfeldDouble R A Δ where
  toFun f := toDouble Δ (0, DualAlg.ofDualAlg f)
  map_zero' := rfl
  map_add' _ _ := ext <| Prod.ext (by simp) rfl
  map_smul' _ _ := ext <| Prod.ext (by simp) rfl
  map_mul' _ _ := ext <| Prod.ext (by simp) (by simp)

@[simp, grind =] theorem inl_apply (Δ : A →ₗ[R] A ⊗[R] A) (x : A) :
    inl Δ x = toDouble Δ (x, 0) := by rfl

@[simp, grind =] theorem inr_apply (Δ : A →ₗ[R] A ⊗[R] A) (f : DualAlg Δ) :
    inr Δ f = toDouble Δ (0, DualAlg.ofDualAlg f) := by rfl

/-- The left embedding `DrinfeldDouble.inl Δ` is injective. -/
theorem injective_inl (Δ : A →ₗ[R] A ⊗[R] A) : Function.Injective (inl Δ) :=
  fun _ _ h ↦ congrArg (Prod.fst ∘ ofDouble) h

/-- The right embedding `DrinfeldDouble.inr Δ` is injective. -/
theorem injective_inr (Δ : A →ₗ[R] A ⊗[R] A) : Function.Injective (inr Δ) :=
  fun _ _ h ↦ DualAlg.ext (congrArg (Prod.snd ∘ ofDouble) h)

/-- Decomposition of an element of `DrinfeldDouble R A Δ` into `inl` and `inr` parts. -/
theorem eq_inl_add_inr (Δ : A →ₗ[R] A ⊗[R] A) (p : DrinfeldDouble R A Δ) :
    p = inl Δ (ofDouble p).1 + inr Δ (DualAlg.toDualAlg Δ (ofDouble p).2) := by
  apply ext; simp

end MulOps

section RingOps

variable {R : Type u} {A : Type v} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

/-- `NonUnitalNonAssocRing` structure on `DrinfeldDouble R A Δ`. -/
instance instNonUnitalNonAssocRing {Δ : A →ₗ[R] A ⊗[R] A} :
    NonUnitalNonAssocRing (DrinfeldDouble R A Δ) where
  __ := instAddCommGroup
  __ := instNonUnitalNonAssocSemiring

end RingOps

section SubalgebraTransfer

private lemma isNearlyAssociative_of_mul_injective {B C : Type*} [Mul B] [Mul C]
    (f : B →ₙ* C) (hf : Function.Injective f) (h : IsNearlyAssociative C) :
    IsNearlyAssociative B where
  nearly_assoc x y z := hf (by simp only [map_mul]; exact h.nearly_assoc (f x) (f y) (f z))

private lemma isLAlgebra_of_mul_injective {B C : Type*} [Mul B] [Mul C]
    (f : B →ₙ* C) (hf : Function.Injective f) (h : IsLAlgebra C) : IsLAlgebra B where
  left_comm_mul x y z := hf (by simp only [map_mul]; exact h.left_comm_mul (f x) (f y) (f z))

private lemma isRAlgebra_of_mul_injective {B C : Type*} [Mul B] [Mul C]
    (f : B →ₙ* C) (hf : Function.Injective f) (h : IsRAlgebra C) : IsRAlgebra B where
  right_comm_mul x y z := hf (by simp only [map_mul]; exact h.right_comm_mul (f x) (f y) (f z))

variable {R : Type u} {A : Type v} [CommSemiring R] [NonUnitalNonAssocSemiring A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

/-- Near associativity on `DrinfeldDouble R A Δ` transfers to `A`. -/
theorem isNearlyAssociative_of_double {Δ : A →ₗ[R] A ⊗[R] A}
    (h : IsNearlyAssociative (DrinfeldDouble R A Δ)) : IsNearlyAssociative A :=
  isNearlyAssociative_of_mul_injective (inl Δ).toMulHom (injective_inl Δ) h

/-- Near associativity on `DrinfeldDouble R A Δ` transfers to `DualAlg Δ`. -/
theorem isNearlyAssociative_dualAlg_of_double {Δ : A →ₗ[R] A ⊗[R] A}
    (h : IsNearlyAssociative (DrinfeldDouble R A Δ)) : IsNearlyAssociative (DualAlg Δ) :=
  isNearlyAssociative_of_mul_injective (inr Δ).toMulHom (injective_inr Δ) h

/-- The `L`-algebra law on `DrinfeldDouble R A Δ` transfers to `A`. -/
theorem isLAlgebra_of_double {Δ : A →ₗ[R] A ⊗[R] A}
    (h : IsLAlgebra (DrinfeldDouble R A Δ)) : IsLAlgebra A :=
  isLAlgebra_of_mul_injective (inl Δ).toMulHom (injective_inl Δ) h

/-- The `L`-algebra law on `DrinfeldDouble R A Δ` transfers to `DualAlg Δ`. -/
theorem isLAlgebra_dualAlg_of_double {Δ : A →ₗ[R] A ⊗[R] A}
    (h : IsLAlgebra (DrinfeldDouble R A Δ)) : IsLAlgebra (DualAlg Δ) :=
  isLAlgebra_of_mul_injective (inr Δ).toMulHom (injective_inr Δ) h

/-- The `R`-algebra law on `DrinfeldDouble R A Δ` transfers to `A`. -/
theorem isRAlgebra_of_double {Δ : A →ₗ[R] A ⊗[R] A}
    (h : IsRAlgebra (DrinfeldDouble R A Δ)) : IsRAlgebra A :=
  isRAlgebra_of_mul_injective (inl Δ).toMulHom (injective_inl Δ) h

/-- The `R`-algebra law on `DrinfeldDouble R A Δ` transfers to `DualAlg Δ`. -/
theorem isRAlgebra_dualAlg_of_double {Δ : A →ₗ[R] A ⊗[R] A}
    (h : IsRAlgebra (DrinfeldDouble R A Δ)) : IsRAlgebra (DualAlg Δ) :=
  isRAlgebra_of_mul_injective (inr Δ).toMulHom (injective_inr Δ) h

/-- The `LR`-algebra law on `DrinfeldDouble R A Δ` transfers to `A`. -/
theorem isLRAlgebra_of_double {Δ : A →ₗ[R] A ⊗[R] A}
    (h : IsLRAlgebra (DrinfeldDouble R A Δ)) : IsLRAlgebra A :=
  { toIsLAlgebra := isLAlgebra_of_double h.toIsLAlgebra
    toIsRAlgebra := isRAlgebra_of_double h.toIsRAlgebra }

/-- The `LR`-algebra law on `DrinfeldDouble R A Δ` transfers to `DualAlg Δ`. -/
theorem isLRAlgebra_dualAlg_of_double {Δ : A →ₗ[R] A ⊗[R] A}
    (h : IsLRAlgebra (DrinfeldDouble R A Δ)) : IsLRAlgebra (DualAlg Δ) :=
  { toIsLAlgebra := isLAlgebra_dualAlg_of_double h.toIsLAlgebra
    toIsRAlgebra := isRAlgebra_dualAlg_of_double h.toIsRAlgebra }

/-- The `NAL`-algebra law on `DrinfeldDouble R A Δ` transfers to `A`. -/
theorem isNALAlgebra_of_double {Δ : A →ₗ[R] A ⊗[R] A}
    (h : IsNALAlgebra (DrinfeldDouble R A Δ)) : IsNALAlgebra A :=
  { toIsNearlyAssociative := isNearlyAssociative_of_double h.toIsNearlyAssociative
    toIsLAlgebra := isLAlgebra_of_double h.toIsLAlgebra }

/-- The `NAL`-algebra law on `DrinfeldDouble R A Δ` transfers to `DualAlg Δ`. -/
theorem isNALAlgebra_dualAlg_of_double {Δ : A →ₗ[R] A ⊗[R] A}
    (h : IsNALAlgebra (DrinfeldDouble R A Δ)) : IsNALAlgebra (DualAlg Δ) :=
  { toIsNearlyAssociative := isNearlyAssociative_dualAlg_of_double h.toIsNearlyAssociative
    toIsLAlgebra := isLAlgebra_dualAlg_of_double h.toIsLAlgebra }

end SubalgebraTransfer

end DrinfeldDouble

/-! ### 3. Quadraticity of the Drinfeld–Zhelyabin double -/

section QuadraticDouble

section Pairing

variable {R : Type u} {A : Type v} [CommSemiring R] [AddCommMonoid A] [Module R A]

/-- Canonical symmetric bilinear pairing `B((x, f), (y, g)) = f y + g x` on
`DrinfeldDouble R A Δ` (`eq: Bilinear form on the double`, `main.tex:1419–1421`). -/
def doublePairing (Δ : A →ₗ[R] A ⊗[R] A) : LinearMap.BilinForm R (DrinfeldDouble R A Δ) :=
  LinearMap.mk₂ R
    (fun p q : DrinfeldDouble R A Δ ↦
      (DrinfeldDouble.ofDouble p).2 (DrinfeldDouble.ofDouble q).1 +
        (DrinfeldDouble.ofDouble q).2 (DrinfeldDouble.ofDouble p).1)
    (fun _ _ _ ↦ by simp only [DrinfeldDouble.ofDouble_add, Prod.fst_add, Prod.snd_add,
      LinearMap.add_apply, map_add]; exact add_add_add_comm _ _ _ _)
    (fun _ _ _ ↦ by simp only [DrinfeldDouble.ofDouble_smul, Prod.smul_fst, Prod.smul_snd,
      LinearMap.smul_apply, map_smul, smul_eq_mul, mul_add])
    (fun _ _ _ ↦ by simp only [DrinfeldDouble.ofDouble_add, Prod.fst_add, Prod.snd_add,
      LinearMap.add_apply, map_add]; exact add_add_add_comm _ _ _ _)
    (fun _ _ _ ↦ by simp only [DrinfeldDouble.ofDouble_smul, Prod.smul_fst, Prod.smul_snd,
      LinearMap.smul_apply, map_smul, smul_eq_mul, mul_add])

/-- Definitional formula for `doublePairing`. -/
theorem doublePairing_def (Δ : A →ₗ[R] A ⊗[R] A) (p q : DrinfeldDouble R A Δ) :
    doublePairing Δ p q =
      (DrinfeldDouble.ofDouble p).2 (DrinfeldDouble.ofDouble q).1 +
        (DrinfeldDouble.ofDouble q).2 (DrinfeldDouble.ofDouble p).1 := by rfl

/-- Evaluation of `doublePairing`. -/
@[simp, grind =] theorem doublePairing_apply (Δ : A →ₗ[R] A ⊗[R] A)
    (p q : DrinfeldDouble R A Δ) :
    doublePairing Δ p q =
      (DrinfeldDouble.ofDouble p).2 (DrinfeldDouble.ofDouble q).1 +
        (DrinfeldDouble.ofDouble q).2 (DrinfeldDouble.ofDouble p).1 := by rfl

/-- `doublePairing Δ` is symmetric. -/
theorem isSymm_doublePairing (Δ : A →ₗ[R] A ⊗[R] A) : (doublePairing Δ).IsSymm :=
  ⟨fun _ _ ↦ add_comm _ _⟩

/-- `doublePairing Δ` is nondegenerate whenever `A` is projective. -/
theorem nondegenerate_doublePairing [Module.Projective R A] (Δ : A →ₗ[R] A ⊗[R] A) :
    (doublePairing Δ).Nondegenerate := by
  have hsep : (doublePairing Δ).SeparatingLeft := fun p hp ↦ DrinfeldDouble.ext <|
    Prod.ext ((Module.forall_dual_apply_eq_zero_iff R _).mp fun g ↦ by
        simpa using hp (DrinfeldDouble.toDouble Δ (0, g)))
      (LinearMap.ext fun y ↦ by simpa using hp (DrinfeldDouble.toDouble Δ (y, 0)))
  exact ⟨hsep, fun q hq ↦ hsep q fun p ↦ (isSymm_doublePairing Δ).eq p q ▸ hq p⟩

end Pairing

section Invariance

variable {R : Type u} {A : Type v} [CommSemiring R] [NonUnitalNonAssocSemiring A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

/-- `doublePairing Δ` is invariant with respect to multiplication on `DrinfeldDouble R A Δ`
(`main.tex:1423–1427`). -/
theorem isInvariant_doublePairing (Δ : A →ₗ[R] A ⊗[R] A) : (doublePairing Δ).IsInvariant := by
  rw [LinearMap.BilinForm.isInvariant_iff]
  intro p q t
  simp only [doublePairing_apply, DrinfeldDouble.ofDouble_mul, map_add, LinearMap.add_apply,
    dualLeftMap_apply, dualRightMap_apply, LinearMap.mul_apply', LinearMap.flip_apply,
    dual_dualLeftAct_eq, dual_dualRightAct_eq]
  abel

/-- `(DrinfeldDouble R A Δ, doublePairing Δ)` is a quadratic algebra whenever `A` is projective
(`main.tex:1427`). -/
theorem isQuadratic_doublePairing [Module.Projective R A] (Δ : A →ₗ[R] A ⊗[R] A) :
    IsQuadratic (doublePairing Δ) :=
  isQuadratic_of_isSymm_separatingLeft_isInvariant (isSymm_doublePairing Δ)
    (nondegenerate_doublePairing Δ).1 (isInvariant_doublePairing Δ)

end Invariance

section QuadraticConsequences

variable {R : Type u} {A : Type v} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A] [Module.Projective R A]

/-- On `DrinfeldDouble R A Δ` (with `A` projective), `IsRAlgebra`, `IsLAlgebra`, and
`IsNearlyAssociative` are pairwise equivalent (`main.tex:1440, 1450`). -/
theorem drinfeldDouble_r_l_na_tfae (Δ : A →ₗ[R] A ⊗[R] A) :
    List.TFAE
      [IsRAlgebra (DrinfeldDouble R A Δ), IsLAlgebra (DrinfeldDouble R A Δ),
       IsNearlyAssociative (DrinfeldDouble R A Δ)] := by
  have h := NearlyAssociative.quadratic_r_l_lr_na_tfae (isQuadratic_doublePairing Δ)
  tfae_have 1 ↔ 2 := h.out 1 2
  tfae_have 2 ↔ 3 := h.out 2 4
  tfae_finish

/-- If `DrinfeldDouble R A Δ` is an `R`-algebra, then it is an `NAL`-algebra. -/
theorem isNALAlgebra_drinfeldDouble_of_isRAlgebra {Δ : A →ₗ[R] A ⊗[R] A}
    (h : IsRAlgebra (DrinfeldDouble R A Δ)) : IsNALAlgebra (DrinfeldDouble R A Δ) :=
  { toIsNearlyAssociative := ((drinfeldDouble_r_l_na_tfae Δ).out 1 3).mp h
    toIsLAlgebra := ((drinfeldDouble_r_l_na_tfae Δ).out 1 2).mp h }

/-- If `DrinfeldDouble R A Δ` is an `L`-algebra, then it is an `NAL`-algebra. -/
theorem isNALAlgebra_drinfeldDouble_of_isLAlgebra {Δ : A →ₗ[R] A ⊗[R] A}
    (h : IsLAlgebra (DrinfeldDouble R A Δ)) : IsNALAlgebra (DrinfeldDouble R A Δ) :=
  { toIsNearlyAssociative := ((drinfeldDouble_r_l_na_tfae Δ).out 2 3).mp h, toIsLAlgebra := h }

/-- If `DrinfeldDouble R A Δ` is nearly associative, then it is an `NAL`-algebra. -/
theorem isNALAlgebra_drinfeldDouble_of_isNearlyAssociative {Δ : A →ₗ[R] A ⊗[R] A}
    (h : IsNearlyAssociative (DrinfeldDouble R A Δ)) : IsNALAlgebra (DrinfeldDouble R A Δ) :=
  { toIsNearlyAssociative := h, toIsLAlgebra := ((drinfeldDouble_r_l_na_tfae Δ).out 3 2).mp h }

/-- If `DrinfeldDouble R A Δ` is an `LR`-algebra, then it is an `NAL`-algebra. -/
theorem isNALAlgebra_drinfeldDouble_of_isLRAlgebra {Δ : A →ₗ[R] A ⊗[R] A}
    (h : IsLRAlgebra (DrinfeldDouble R A Δ)) : IsNALAlgebra (DrinfeldDouble R A Δ) :=
  isNALAlgebra_drinfeldDouble_of_isLAlgebra h.toIsLAlgebra

/-- If `DrinfeldDouble R A Δ` is an `R`-algebra, then `A` is an `NAL`-algebra. -/
theorem isNALAlgebra_of_isRAlgebra_drinfeldDouble {Δ : A →ₗ[R] A ⊗[R] A}
    (h : IsRAlgebra (DrinfeldDouble R A Δ)) : IsNALAlgebra A :=
  DrinfeldDouble.isNALAlgebra_of_double (isNALAlgebra_drinfeldDouble_of_isRAlgebra h)

/-- If `DrinfeldDouble R A Δ` is an `L`-algebra, then `A` is an `NAL`-algebra. -/
theorem isNALAlgebra_of_isLAlgebra_drinfeldDouble {Δ : A →ₗ[R] A ⊗[R] A}
    (h : IsLAlgebra (DrinfeldDouble R A Δ)) : IsNALAlgebra A :=
  DrinfeldDouble.isNALAlgebra_of_double (isNALAlgebra_drinfeldDouble_of_isLAlgebra h)

/-- If `DrinfeldDouble R A Δ` is nearly associative, then `A` is an `NAL`-algebra. -/
theorem isNALAlgebra_of_isNearlyAssociative_drinfeldDouble {Δ : A →ₗ[R] A ⊗[R] A}
    (h : IsNearlyAssociative (DrinfeldDouble R A Δ)) : IsNALAlgebra A :=
  DrinfeldDouble.isNALAlgebra_of_double (isNALAlgebra_drinfeldDouble_of_isNearlyAssociative h)

/-- If `DrinfeldDouble R A Δ` is an `R`-algebra, then `DualAlg Δ` is an `NAL`-algebra. -/
theorem isNALAlgebra_dualAlg_of_isRAlgebra_drinfeldDouble {Δ : A →ₗ[R] A ⊗[R] A}
    (h : IsRAlgebra (DrinfeldDouble R A Δ)) : IsNALAlgebra (DualAlg Δ) :=
  DrinfeldDouble.isNALAlgebra_dualAlg_of_double (isNALAlgebra_drinfeldDouble_of_isRAlgebra h)

/-- If `DrinfeldDouble R A Δ` is an `L`-algebra, then `DualAlg Δ` is an `NAL`-algebra. -/
theorem isNALAlgebra_dualAlg_of_isLAlgebra_drinfeldDouble {Δ : A →ₗ[R] A ⊗[R] A}
    (h : IsLAlgebra (DrinfeldDouble R A Δ)) : IsNALAlgebra (DualAlg Δ) :=
  DrinfeldDouble.isNALAlgebra_dualAlg_of_double (isNALAlgebra_drinfeldDouble_of_isLAlgebra h)

/-- If `DrinfeldDouble R A Δ` is nearly associative, then `DualAlg Δ` is an `NAL`-algebra. -/
theorem isNALAlgebra_dualAlg_of_isNearlyAssociative_drinfeldDouble {Δ : A →ₗ[R] A ⊗[R] A}
    (h : IsNearlyAssociative (DrinfeldDouble R A Δ)) : IsNALAlgebra (DualAlg Δ) :=
  DrinfeldDouble.isNALAlgebra_dualAlg_of_double
    (isNALAlgebra_drinfeldDouble_of_isNearlyAssociative h)

/-- Summary of Section 6 (`main.tex:1414–1427`): `(DrinfeldDouble R A Δ, doublePairing Δ)` is
a quadratic algebra embedding `A` and `DualAlg Δ` as subalgebras and satisfying the coadjoint
identities. -/
theorem drinfeldDouble_isQuadratic_and_subalgebras (Δ : A →ₗ[R] A ⊗[R] A) :
    (doublePairing Δ).IsSymm ∧
      (doublePairing Δ).IsInvariant ∧
      (doublePairing Δ).Nondegenerate ∧
      IsQuadratic (doublePairing Δ) ∧
      Function.Injective (DrinfeldDouble.inl Δ) ∧
      Function.Injective (DrinfeldDouble.inr Δ) ∧
      (∀ (f : Module.Dual R A) (y : A) (h : Module.Dual R A),
        h (dualLeftAct Δ f y) = dualMul Δ h f y) ∧
      (∀ (g : Module.Dual R A) (x : A) (h : Module.Dual R A),
        h (dualRightAct Δ g x) = dualMul Δ g h x) :=
  ⟨isSymm_doublePairing Δ, isInvariant_doublePairing Δ, nondegenerate_doublePairing Δ,
    isQuadratic_doublePairing Δ, DrinfeldDouble.injective_inl Δ,
    DrinfeldDouble.injective_inr Δ, dual_dualLeftAct_eq Δ, dual_dualRightAct_eq Δ⟩

/-- Whenever `DrinfeldDouble R A Δ` is nearly associative (or `L`, `R`, or `LR`), both `A` and
`DualAlg Δ` are `NAL`-algebras (`main.tex:1440–1441`). -/
theorem isNALAlgebra_pair_of_bialgebra (Δ : A →ₗ[R] A ⊗[R] A)
    (h : IsNearlyAssociative (DrinfeldDouble R A Δ) ∨ IsLAlgebra (DrinfeldDouble R A Δ) ∨
      IsRAlgebra (DrinfeldDouble R A Δ) ∨ IsLRAlgebra (DrinfeldDouble R A Δ)) :
    IsNALAlgebra A ∧ IsNALAlgebra (DualAlg Δ) := by
  rcases h with hna | hl | hr | hlr
  · exact ⟨isNALAlgebra_of_isNearlyAssociative_drinfeldDouble hna,
      isNALAlgebra_dualAlg_of_isNearlyAssociative_drinfeldDouble hna⟩
  · exact ⟨isNALAlgebra_of_isLAlgebra_drinfeldDouble hl,
      isNALAlgebra_dualAlg_of_isLAlgebra_drinfeldDouble hl⟩
  · exact ⟨isNALAlgebra_of_isRAlgebra_drinfeldDouble hr,
      isNALAlgebra_dualAlg_of_isRAlgebra_drinfeldDouble hr⟩
  · exact ⟨isNALAlgebra_of_isLAlgebra_drinfeldDouble hlr.toIsLAlgebra,
      isNALAlgebra_dualAlg_of_isLAlgebra_drinfeldDouble hlr.toIsLAlgebra⟩

end QuadraticConsequences

section FreeQuadratic

variable {R : Type u} {A : Type v} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

/-- Given any `R`-bilinear multiplication `star` on `Module.Dual R A` over a finitely generated
free algebra `A`, its transposed comultiplication `Δ := dualComul star` recovers `star` via
`dualMul Δ = star` and makes `(DrinfeldDouble R A Δ, doublePairing Δ)` quadratic
(`main.tex:1405–1427`). -/
theorem drinfeldDouble_of_dualMul_isQuadratic [Module.Free R A] [Module.Finite R A]
    (star : Module.Dual R A →ₗ[R] Module.Dual R A →ₗ[R] Module.Dual R A) :
    let Δ := dualComul star
    dualMul Δ = star ∧
      IsQuadratic (doublePairing Δ) ∧
      (∀ (f : Module.Dual R A) (y : A) (h : Module.Dual R A),
        h (dualLeftAct Δ f y) = star h f y) ∧
      (∀ (g : Module.Dual R A) (x : A) (h : Module.Dual R A),
        h (dualRightAct Δ g x) = star g h x) := by
  intro Δ
  have hmul : dualMul Δ = star := dualMul_dualComul star
  refine ⟨hmul, isQuadratic_doublePairing Δ, fun f y h ↦ ?_, fun g x h ↦ ?_⟩
  · rw [dual_dualLeftAct_eq, hmul]
  · rw [dual_dualRightAct_eq, hmul]

end FreeQuadratic

end QuadraticDouble

end Papers.arxiv_2409_00390

end
