module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hani Abdelwahab, José María Sánchez,
   "Classification of $4$-dimensional complex Poisson algebras", arXiv:2410.07957v1,
   https://arxiv.org/abs/2410.07957v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.EvolutionAlgebra.Basic
public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.Algebra.Lie.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Algebraic Classification Method for Poisson Algebras

This module formalizes Section 2 of Abdelwahab and Sánchez,
*Classification of $4$-dimensional complex Poisson algebras* (`arXiv:2410.07957`),
under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2410.07957».nonUnitalAlgEquivOfLinearEquiv`: constructor for canonical
  `PaperLib` non-unital `R`-algebra equivalences (`A ≃ₙₐ[R] B`) from a `LinearEquiv`.
* `Papers.«arxiv-2410.07957».MulTable` and `Papers.«arxiv-2410.07957».TableAlg`: structure-constant
  carrier on `Fin n → R` for finite-dimensional commutative associative algebras, with basis
  `TableAlg.basis`, `Module.finrank R (TableAlg T) = n`, and matrix equivalences.
* `Papers.«arxiv-2410.07957».PoissonRing` and `Papers.«arxiv-2410.07957».PoissonAlgebra`:
  non-unital Poisson rings and Poisson algebras over a commutative ring `R`, with `poissonDim`.
* `Papers.«arxiv-2410.07957».PoissonAlgHom` (`P₁ →ₚₐ[R] P₂`),
  `Papers.«arxiv-2410.07957».PoissonAlgEquiv` (`P₁ ≃ₚₐ[R] P₂`), `ZeroMulPoisson`, and
  `zeroMulPoissonEquiv_iff_lieEquiv`.
* `Papers.«arxiv-2410.07957».IsPoissonCocycle`, `Papers.«arxiv-2410.07957».poissonTwoCocycles`,
  `Papers.«arxiv-2410.07957».WithPoissonBracket`, `Papers.«arxiv-2410.07957».lieCocycle`, and
  `Papers.«arxiv-2410.07957».exists_cocycle_poissonAlgEquiv_of_nonUnitalAlgEquiv`.
* `Papers.«arxiv-2410.07957».actCocycle`,
  `Papers.«arxiv-2410.07957».nonempty_withPoissonBracket_equiv_iff`,
  `Papers.«arxiv-2410.07957».deltaForm`, `Papers.«arxiv-2410.07957».extFormsSpan`,
  `Papers.«arxiv-2410.07957».coordForm`, `Papers.«arxiv-2410.07957».mkCocycle`, and
  `Papers.«arxiv-2410.07957».mkCocycle4`.
* `Papers.«arxiv-2410.07957».nonUnitalAlgEquivOfPoissonAlgEquiv` and
  `Papers.«arxiv-2410.07957».exists_invertible_twoByTwo_row_mul_eq_one_zero`.

## Source correspondence

* Section 2 (`\label{sec1}`, lines 140–281 of `Poisson_algebras.tex`):
  - Definition 2.1 (`\label{Leibnizidentity}`) ↔ `PoissonRing`, `PoissonAlgebra`, `poissonDim`
  - Definition 2.2 (`\label{def_homomorphism}`) ↔ `PoissonAlgHom`, `PoissonAlgEquiv`
  - Definition 2.3 (`\label{ss}`) ↔ `IsPoissonCocycle`, `poissonTwoCocycles`,
    `zero_mem_poissonTwoCocycles`, `poissonTwoCocycles_nonempty`
  - Equation `\eqref{producttheta}` & Lemma 2.1 ↔ `WithPoissonBracket`,
    `WithPoissonBracket.instPoissonRing`, `WithPoissonBracket.instPoissonAlgebra`
  - Converse paragraph (lines 208–213) ↔ `lieCocycle`, `lieCocycle_mem_poissonTwoCocycles`,
    `withPoissonBracketLieCocycleEquiv`, `exists_cocycle_poissonAlgEquiv_of_nonUnitalAlgEquiv`
  - Equation `\eqref{action}` & Lemma 2.2 ↔ `actCocycle`, `actCocycle_mem_poissonTwoCocycles`,
    `nonempty_withPoissonBracket_equiv_iff`
  - Exterior forms $\Delta_{i,j}$ & coordinate transformation (lines 254–265) ↔ `deltaForm`,
    `extFormsSpan`, `altForm_eq_sum_deltaForm`, `coordForm`, `coordForm_actCocycle`
  - Remark 2.2 (lines 267–270) ↔ `nonUnitalAlgEquivOfPoissonAlgEquiv`,
    `not_nonempty_withPoissonBracket_equiv_of_not_nonempty_nonUnitalAlgEquiv`
  - Remark 2.3 (`\label{[1 0]}`, lines 272–280) ↔ `exists_gl2_row_mul_eq_one_zero`,
    `exists_invertible_twoByTwo_row_mul_eq_one_zero`

## Formalization notes

None in Section 2.
-/

@[expose] public section

namespace Papers.arxiv_2410_07957

/-! ### 1. Non-unital algebra equivalence constructor -/

section NonUnitalAlgEquivHelper

variable {R A B : Type*} [Semiring R]
  [NonUnitalNonAssocSemiring A] [Module R A]
  [NonUnitalNonAssocSemiring B] [Module R B]

/-- Construct a canonical `NonUnitalAlgEquiv` (`A ≃ₙₐ[R] B`) from a `LinearEquiv` preserving
multiplication. -/
def nonUnitalAlgEquivOfLinearEquiv (e : A ≃ₗ[R] B) (hmul : ∀ x y : A, e (x * y) = e x * e y) :
    A ≃ₙₐ[R] B :=
  { e.toAddEquiv with map_mul' := hmul, map_smul' := e.map_smul' }

@[simp, grind =] theorem nonUnitalAlgEquivOfLinearEquiv_apply (e : A ≃ₗ[R] B)
    (hmul : ∀ x y : A, e (x * y) = e x * e y) (x : A) :
    nonUnitalAlgEquivOfLinearEquiv e hmul x = e x := rfl

@[simp, grind =] theorem toLinearEquiv_nonUnitalAlgEquivOfLinearEquiv (e : A ≃ₗ[R] B)
    (hmul : ∀ x y : A, e (x * y) = e x * e y) :
    NonAssocAlgebra.toLinearEquiv (nonUnitalAlgEquivOfLinearEquiv e hmul) = e := by
  ext x; rfl

end NonUnitalAlgEquivHelper

/-! ### 2. Structure-constant carrier `MulTable` and `TableAlg` on `Fin n → R` -/

/-- Structure constants for an `n`-dimensional commutative associative algebra over `R`. -/
structure MulTable (R : Type*) [CommRing R] (n : ℕ) where
  /-- `c i j k` is the `e_k`-coordinate of `e_i * e_j`. -/
  c : Fin n → Fin n → Fin n → R
  /-- Commutativity on basis vectors: `c i j k = c j i k`. -/
  comm : ∀ i j k, c i j k = c j i k
  /-- Associativity on basis vectors: `∑ k, c i j k * c k l m = ∑ k, c j l k * c i k m`. -/
  assoc : ∀ i j l m, ∑ k, c i j k * c k l m = ∑ k, c j l k * c i k m

/-- Trivial multiplication table (`e_i * e_j = 0`) on `Fin n → R`. -/
def MulTable.zero (R : Type*) [CommRing R] (n : ℕ) : MulTable R n where
  c _ _ _ := 0
  comm _ _ _ := rfl
  assoc _ _ _ _ := by simp

@[simp, grind =] theorem MulTable.zero_c (R : Type*) [CommRing R] (n : ℕ) (i j k : Fin n) :
    (MulTable.zero R n).c i j k = 0 := rfl

/-- The `n`-dimensional commutative associative `R`-algebra on `Fin n → R` determined by `T`. -/
@[ext] structure TableAlg {R : Type*} [CommRing R] {n : ℕ} (T : MulTable R n) where
  /-- Coordinate vector in `Fin n → R`. -/
  vec : Fin n → R

namespace TableAlg

variable {R : Type*} [CommRing R] {n : ℕ} {T : MulTable R n}

/-- Pointwise coordinate extensionality for `TableAlg T`. -/
theorem vec_ext {x y : TableAlg T} (h : ∀ i, x.vec i = y.vec i) : x = y := TableAlg.ext (funext h)

instance instZero : Zero (TableAlg T) where zero := ⟨0⟩
instance instAdd : Add (TableAlg T) where add x y := ⟨x.vec + y.vec⟩
instance instNeg : Neg (TableAlg T) where neg x := ⟨-x.vec⟩
instance instSub : Sub (TableAlg T) where sub x y := ⟨x.vec - y.vec⟩
instance instSMulNat : SMul ℕ (TableAlg T) where smul m x := ⟨m • x.vec⟩
instance instSMulInt : SMul ℤ (TableAlg T) where smul m x := ⟨m • x.vec⟩
instance instSMul : SMul R (TableAlg T) where smul r x := ⟨r • x.vec⟩
instance instMul : Mul (TableAlg T) where
  mul x y := ⟨fun k ↦ ∑ i, ∑ j, x.vec i * y.vec j * T.c i j k⟩

@[simp, grind =] theorem zero_vec : (0 : TableAlg T).vec = 0 := rfl
@[simp, grind =] theorem add_vec (x y : TableAlg T) : (x + y).vec = x.vec + y.vec := rfl
@[simp, grind =] theorem neg_vec (x : TableAlg T) : (-x).vec = -x.vec := rfl
@[simp, grind =] theorem sub_vec (x y : TableAlg T) : (x - y).vec = x.vec - y.vec := rfl
@[simp, grind =] theorem smul_vec (r : R) (x : TableAlg T) : (r • x).vec = r • x.vec := rfl
@[simp, grind =] theorem mul_vec (x y : TableAlg T) (k : Fin n) :
    (x * y).vec k = ∑ i, ∑ j, x.vec i * y.vec j * T.c i j k := rfl

instance instAddCommGroup : AddCommGroup (TableAlg T) :=
  Function.Injective.addCommGroup vec (fun _ _ ↦ TableAlg.ext) rfl (fun _ _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instModule : Module R (TableAlg T) :=
  Function.Injective.module R ⟨⟨vec, rfl⟩, fun _ _ ↦ rfl⟩ (fun _ _ ↦ TableAlg.ext) (fun _ _ ↦ rfl)

instance instNonUnitalCommRing : NonUnitalCommRing (TableAlg T) where
  left_distrib x y z := vec_ext fun k ↦ by
    simp only [mul_vec, add_vec, Pi.add_apply]; simp_rw [mul_add, add_mul, Finset.sum_add_distrib]
  right_distrib x y z := vec_ext fun k ↦ by
    simp only [mul_vec, add_vec, Pi.add_apply]; simp_rw [add_mul, Finset.sum_add_distrib]
  zero_mul x := vec_ext fun k ↦ by simp [mul_vec]
  mul_zero x := vec_ext fun k ↦ by simp [mul_vec]
  mul_assoc x y z := vec_ext fun m ↦ by
    simp only [mul_vec]
    have lhs_eq : (∑ k, (∑ i, ∑ j, x.vec i * y.vec j * T.c i j k) *
        ∑ l, z.vec l * T.c k l m) =
        ∑ i, ∑ j, ∑ l, x.vec i * y.vec j * z.vec l * (∑ k, T.c i j k * T.c k l m) := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l _ ↦ ?_
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    have lhs_step : (∑ k, ∑ l, (∑ i, ∑ j, x.vec i * y.vec j * T.c i j k) *
        z.vec l * T.c k l m) =
        ∑ k, (∑ i, ∑ j, x.vec i * y.vec j * T.c i j k) * ∑ l, z.vec l * T.c k l m :=
      Finset.sum_congr rfl fun k _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by ring
    have rhs_step : (∑ i, ∑ k, x.vec i *
        (∑ j, ∑ l, y.vec j * z.vec l * T.c j l k) * T.c i k m) =
        ∑ i, ∑ j, ∑ l, x.vec i * y.vec j * z.vec l * (∑ k, T.c j l k * T.c i k m) :=
      Finset.sum_congr rfl fun i _ ↦ by
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l _ ↦ ?_
        exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [lhs_step, lhs_eq, rhs_step]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun l _ ↦ by rw [T.assoc]
  mul_comm x y := vec_ext fun k ↦ by
    simp only [mul_vec]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by rw [T.comm i j k]; ring

instance instSMulCommClass : SMulCommClass R (TableAlg T) (TableAlg T) where
  smul_comm r x y := vec_ext fun k ↦ by
    simp only [smul_vec, mul_vec, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

instance instIsScalarTower : IsScalarTower R (TableAlg T) (TableAlg T) where
  smul_assoc r x y := vec_ext fun k ↦ by
    simp only [smul_vec, mul_vec, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Linear equivalence between `TableAlg T` and `Fin n → R`. -/
def toPi (T : MulTable R n) : TableAlg T ≃ₗ[R] (Fin n → R) where
  toFun := vec
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =] theorem toPi_apply (x : TableAlg T) : toPi T x = x.vec := rfl
@[simp, grind =] theorem toPi_symm_apply (v : Fin n → R) : (toPi T).symm v = ⟨v⟩ := rfl
@[simp] theorem sum_vec {α : Type*} (s : Finset α) (f : α → TableAlg T) (i : Fin n) :
    (∑ a ∈ s, f a).vec i = ∑ a ∈ s, (f a).vec i :=
  map_sum (LinearMap.proj i ∘ₗ (toPi T).toLinearMap) f s

/-- Standard basis `e₀, …, e_{n-1}` of `TableAlg T`. -/
noncomputable def basis (T : MulTable R n) : Module.Basis (Fin n) R (TableAlg T) :=
  (Pi.basisFun R (Fin n)).map (toPi T).symm

@[simp, grind =] theorem basis_vec (T : MulTable R n) (i j : Fin n) :
    (basis T i).vec j = (Pi.single i (1 : R) : Fin n → R) j := by simp [basis]
@[simp, grind =] theorem basis_repr (T : MulTable R n) (x : TableAlg T) (i : Fin n) :
    (basis T).repr x i = x.vec i := rfl
@[simp, grind =] theorem basis_coord (T : MulTable R n) (i : Fin n) (x : TableAlg T) :
    (basis T).coord i x = x.vec i := rfl

theorem basis_mul_vec (T : MulTable R n) (i j k : Fin n) :
    (basis T i * basis T j).vec k = T.c i j k := by
  simp [mul_vec, basis_vec, Pi.single_apply]

/-- Product of standard basis elements expanded in `basis T`. -/
theorem basis_mul (T : MulTable R n) (i j : Fin n) :
    basis T i * basis T j = ∑ k, T.c i j k • basis T k := by
  apply vec_ext; intro m; rw [basis_mul_vec, sum_vec]; simp [basis_vec, Pi.single_apply]

instance instModuleFinite : Module.Finite R (TableAlg T) := Module.Finite.of_basis (basis T)
instance instModuleFree : Module.Free R (TableAlg T) := Module.Free.of_basis (basis T)

@[simp, grind =] theorem finrank_eq [StrongRankCondition R] (T : MulTable R n) :
    Module.finrank R (TableAlg T) = n := by
  rw [Module.finrank_eq_card_basis (basis T), Fintype.card_fin]

@[simp] theorem zero_table_mul (x y : TableAlg (MulTable.zero R n)) : x * y = 0 :=
  vec_ext fun k ↦ by simp [mul_vec]

/-- Linear equivalence `TableAlg T₁ ≃ₗ[R] TableAlg T₂` induced by `M : (Matrix (Fin n) (Fin n) R)ˣ`
acting by left matrix-vector multiplication `x ↦ M.val.mulVec x.vec`. -/
def linearEquivOfMatrix (T₁ T₂ : MulTable R n) (M : (Matrix (Fin n) (Fin n) R)ˣ) :
    TableAlg T₁ ≃ₗ[R] TableAlg T₂ where
  toFun x := ⟨M.val.mulVec x.vec⟩
  invFun y := ⟨M.inv.mulVec y.vec⟩
  left_inv x := TableAlg.ext <| by
    dsimp only; rw [Matrix.mulVec_mulVec, M.inv_val, Matrix.one_mulVec]
  right_inv y := TableAlg.ext <| by
    dsimp only; rw [Matrix.mulVec_mulVec, M.val_inv, Matrix.one_mulVec]
  map_add' x y := TableAlg.ext (Matrix.mulVec_add M.val x.vec y.vec)
  map_smul' r x := TableAlg.ext (Matrix.mulVec_smul M.val r x.vec)

@[simp, grind =] theorem linearEquivOfMatrix_vec (T₁ T₂ : MulTable R n)
    (M : (Matrix (Fin n) (Fin n) R)ˣ) (x : TableAlg T₁) :
    (linearEquivOfMatrix T₁ T₂ M x).vec = M.val.mulVec x.vec := rfl
@[simp, grind =] theorem linearEquivOfMatrix_symm_vec (T₁ T₂ : MulTable R n)
    (M : (Matrix (Fin n) (Fin n) R)ˣ) (y : TableAlg T₂) :
    ((linearEquivOfMatrix T₁ T₂ M).symm y).vec = M.inv.mulVec y.vec := rfl

/-- Construct `TableAlg T₁ ≃ₙₐ[R] TableAlg T₂` from an invertible matrix preserving basis
products. -/
def equivOfMatrix (T₁ T₂ : MulTable R n) (M : (Matrix (Fin n) (Fin n) R)ˣ)
    (hbasis : ∀ i j : Fin n,
      linearEquivOfMatrix T₁ T₂ M (basis T₁ i * basis T₁ j) =
        linearEquivOfMatrix T₁ T₂ M (basis T₁ i) * linearEquivOfMatrix T₁ T₂ M (basis T₁ j)) :
    TableAlg T₁ ≃ₙₐ[R] TableAlg T₂ :=
  nonUnitalAlgEquivOfLinearEquiv (linearEquivOfMatrix T₁ T₂ M) fun x y ↦ by
    have hx : x = ∑ i, x.vec i • basis T₁ i := by
      simpa [basis_repr] using ((basis T₁).sum_repr x).symm
    have hy : y = ∑ j, y.vec j • basis T₁ j := by
      simpa [basis_repr] using ((basis T₁).sum_repr y).symm
    conv_lhs => rw [hx, hy]
    conv_rhs => rw [hx, hy]
    simp_rw [map_sum, map_smul, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
      map_sum, map_smul, hbasis]

@[simp, grind =] theorem equivOfMatrix_vec (T₁ T₂ : MulTable R n)
    (M : (Matrix (Fin n) (Fin n) R)ˣ) (hbasis) (x : TableAlg T₁) :
    (equivOfMatrix T₁ T₂ M hbasis x).vec = M.val.mulVec x.vec := rfl
@[simp, grind =] theorem equivOfMatrix_symm_vec (T₁ T₂ : MulTable R n)
    (M : (Matrix (Fin n) (Fin n) R)ˣ) (hbasis) (y : TableAlg T₂) :
    ((equivOfMatrix T₁ T₂ M hbasis).symm y).vec = M.inv.mulVec y.vec := rfl

/-- Matrix of `φ : TableAlg T₁ ≃ₙₐ[R] TableAlg T₂` with respect to `basis T₁` and `basis T₂`. -/
noncomputable def toMatrixUnit {T₁ T₂ : MulTable R n} (φ : TableAlg T₁ ≃ₙₐ[R] TableAlg T₂) :
    (Matrix (Fin n) (Fin n) R)ˣ where
  val := LinearMap.toMatrix (basis T₁) (basis T₂) (NonAssocAlgebra.toLinearEquiv φ).toLinearMap
  inv := LinearMap.toMatrix (basis T₂) (basis T₁)
    (NonAssocAlgebra.toLinearEquiv φ.symm).toLinearMap
  val_inv := by
    rw [← LinearMap.toMatrix_comp]
    have hcomp : (NonAssocAlgebra.toLinearEquiv φ).toLinearMap ∘ₗ
        (NonAssocAlgebra.toLinearEquiv φ.symm).toLinearMap = LinearMap.id :=
      LinearMap.ext φ.apply_symm_apply
    rw [hcomp, LinearMap.toMatrix_id]
  inv_val := by
    rw [← LinearMap.toMatrix_comp]
    have hcomp : (NonAssocAlgebra.toLinearEquiv φ.symm).toLinearMap ∘ₗ
        (NonAssocAlgebra.toLinearEquiv φ).toLinearMap = LinearMap.id :=
      LinearMap.ext φ.symm_apply_apply
    rw [hcomp, LinearMap.toMatrix_id]

@[simp, grind =] theorem toMatrixUnit_val_apply {T₁ T₂ : MulTable R n}
    (φ : TableAlg T₁ ≃ₙₐ[R] TableAlg T₂) (i j : Fin n) :
    (toMatrixUnit φ).val i j = (φ (basis T₁ j)).vec i := by
  simp [toMatrixUnit, LinearMap.toMatrix_apply, basis_repr]

@[simp, grind =] theorem toMatrixUnit_inv_apply {T₁ T₂ : MulTable R n}
    (φ : TableAlg T₁ ≃ₙₐ[R] TableAlg T₂) (i j : Fin n) :
    ((toMatrixUnit φ)⁻¹ : (Matrix (Fin n) (Fin n) R)ˣ).val i j = (φ.symm (basis T₂ j)).vec i := by
  have h : ((toMatrixUnit φ)⁻¹ : (Matrix (Fin n) (Fin n) R)ˣ).val =
      LinearMap.toMatrix (basis T₂) (basis T₁)
        (NonAssocAlgebra.toLinearEquiv φ.symm).toLinearMap := rfl
  rw [h, LinearMap.toMatrix_apply]; rfl

theorem toMatrixUnit_mulVec {T₁ T₂ : MulTable R n} (φ : TableAlg T₁ ≃ₙₐ[R] TableAlg T₂)
    (x : TableAlg T₁) : (toMatrixUnit φ).val.mulVec x.vec = (φ x).vec := by
  have h := LinearMap.toMatrix_mulVec_repr (basis T₁) (basis T₂)
    (NonAssocAlgebra.toLinearEquiv φ).toLinearMap x
  ext i; exact congrFun h i

theorem toMatrixUnit_inv_mulVec {T₁ T₂ : MulTable R n} (φ : TableAlg T₁ ≃ₙₐ[R] TableAlg T₂)
    (y : TableAlg T₂) : ((toMatrixUnit φ)⁻¹ : (Matrix (Fin n) (Fin n) R)ˣ).val.mulVec y.vec =
      (φ.symm y).vec := by
  have h := LinearMap.toMatrix_mulVec_repr (basis T₂) (basis T₁)
    (NonAssocAlgebra.toLinearEquiv φ.symm).toLinearMap y
  ext i; exact congrFun h i

end TableAlg

/-! ### 3. Poisson rings, Poisson algebras, homomorphisms, and equivalences -/

/-- A non-unital Poisson ring is a commutative associative non-unital ring equipped with a Lie
bracket satisfying `⁅x * y, z⁆ = ⁅x, z⁆ * y + x * ⁅y, z⁆`. -/
class PoissonRing (P : Type*) extends NonUnitalCommRing P, LieRing P where
  /-- Leibniz derivation identity in the first argument. -/
  leibniz_mul : ∀ x y z : P, ⁅x * y, z⁆ = ⁅x, z⁆ * y + x * ⁅y, z⁆

/-- A non-unital Poisson algebra over a commutative ring `R`. -/
class PoissonAlgebra (R P : Type*) [CommRing R] [PoissonRing P]
    extends LieAlgebra R P, SMulCommClass R P P, IsScalarTower R P P

section PoissonIdentities

variable {P : Type*} [PoissonRing P]

/-- Right-bracket Leibniz rule `⁅x * y, z⁆ = ⁅x, z⁆ * y + x * ⁅y, z⁆`. -/
theorem lie_mul_left (x y z : P) : ⁅x * y, z⁆ = ⁅x, z⁆ * y + x * ⁅y, z⁆ :=
  PoissonRing.leibniz_mul x y z

/-- Left-bracket Leibniz rule `⁅z, x * y⁆ = ⁅z, x⁆ * y + x * ⁅z, y⁆`. -/
theorem lie_mul_right (z x y : P) : ⁅z, x * y⁆ = ⁅z, x⁆ * y + x * ⁅z, y⁆ := by
  rw [(lie_skew z (x * y)).symm, lie_mul_left, neg_add, ← neg_mul, ← mul_neg, lie_skew z x,
    lie_skew z y]

end PoissonIdentities

/-- Vector-space dimension of a Poisson algebra over a field `F`. -/
noncomputable def poissonDim (F P : Type*) [Field F] [PoissonRing P] [PoissonAlgebra F P] : ℕ :=
  Module.finrank F P

@[simp, grind =] theorem poissonDim_def (F P : Type*) [Field F]
    [PoissonRing P] [PoissonAlgebra F P] : poissonDim F P = Module.finrank F P := rfl

/-- A homomorphism of Poisson `R`-algebras: an `R`-linear map preserving both products. -/
structure PoissonAlgHom (R P₁ P₂ : Type*) [CommRing R]
    [PoissonRing P₁] [PoissonAlgebra R P₁] [PoissonRing P₂] [PoissonAlgebra R P₂]
    extends P₁ →ₙₐ[R] P₂, P₁ →ₗ⁅R⁆ P₂

/-- Underlying non-unital `R`-algebra homomorphism of a `PoissonAlgHom`. -/
add_decl_doc PoissonAlgHom.toNonUnitalAlgHom
/-- Underlying `R`-Lie algebra homomorphism of a `PoissonAlgHom`. -/
add_decl_doc PoissonAlgHom.toLieHom

/-- Scoped notation `P₁ →ₚₐ[R] P₂` for Poisson `R`-algebra homomorphisms. -/
scoped notation:25 P₁ " →ₚₐ[" R "] " P₂ => PoissonAlgHom R P₁ P₂

namespace PoissonAlgHom

/-- Identity homomorphism of a Poisson `R`-algebra. -/
def id (R P : Type*) [CommRing R] [PoissonRing P] [PoissonAlgebra R P] : P →ₚₐ[R] P :=
  { NonUnitalAlgHom.id R P with map_lie' := rfl }

section HomOps

variable {R P₁ P₂ P₃ : Type*} [CommRing R]
  [PoissonRing P₁] [PoissonAlgebra R P₁] [PoissonRing P₂] [PoissonAlgebra R P₂]
  [PoissonRing P₃] [PoissonAlgebra R P₃]

instance instFunLike : FunLike (P₁ →ₚₐ[R] P₂) P₁ P₂ where
  coe f := f.toFun
  coe_injective f g h := by
    cases f with | mk f_alg _ =>
    cases g with | mk g_alg _ =>
    have halg : f_alg = g_alg := DFunLike.ext _ _ (congrFun h)
    subst halg; rfl

instance instNonUnitalAlgHomClass : NonUnitalAlgHomClass (P₁ →ₚₐ[R] P₂) R P₁ P₂ where
  map_smulₛₗ f := f.map_smul'
  map_add f := f.map_add'
  map_zero f := f.map_zero'
  map_mul f := f.map_mul'

@[ext] theorem ext {f g : P₁ →ₚₐ[R] P₂} (h : ∀ x, f x = g x) : f = g := DFunLike.ext f g h
@[simp, grind =] theorem coe_toNonUnitalAlgHom (f : P₁ →ₚₐ[R] P₂) : ⇑f.toNonUnitalAlgHom = f := rfl
@[simp, grind =] theorem coe_toLieHom (f : P₁ →ₚₐ[R] P₂) : ⇑f.toLieHom = f := rfl
@[simp, grind =] theorem toNonUnitalAlgHom_apply (f : P₁ →ₚₐ[R] P₂) (x : P₁) :
    f.toNonUnitalAlgHom x = f x := rfl
@[simp, grind =] theorem toLieHom_apply (f : P₁ →ₚₐ[R] P₂) (x : P₁) : f.toLieHom x = f x := rfl
@[simp, grind =] protected theorem map_add (f : P₁ →ₚₐ[R] P₂) (x y : P₁) : f (x + y) = f x + f y :=
  map_add f.toNonUnitalAlgHom x y
@[simp, grind =] protected theorem map_zero (f : P₁ →ₚₐ[R] P₂) : f 0 = 0 :=
  map_zero f.toNonUnitalAlgHom
@[simp, grind =] protected theorem map_neg (f : P₁ →ₚₐ[R] P₂) (x : P₁) : f (-x) = -f x :=
  map_neg f.toLieHom x
@[simp, grind =] protected theorem map_sub (f : P₁ →ₚₐ[R] P₂) (x y : P₁) : f (x - y) = f x - f y :=
  map_sub f.toLieHom x y
@[grind =] protected theorem map_smul (f : P₁ →ₚₐ[R] P₂) (r : R) (x : P₁) :
    f (r • x) = r • f x := f.toLieHom.map_smul r x
@[simp, grind =] protected theorem map_mul (f : P₁ →ₚₐ[R] P₂) (x y : P₁) : f (x * y) = f x * f y :=
  map_mul f.toNonUnitalAlgHom x y
@[simp, grind =] protected theorem map_lie (f : P₁ →ₚₐ[R] P₂) (x y : P₁) : f ⁅x, y⁆ = ⁅f x, f y⁆ :=
  f.toLieHom.map_lie x y

@[simp, grind =] theorem id_apply (x : P₁) : id R P₁ x = x := rfl

/-- Composition of Poisson `R`-algebra homomorphisms. -/
def comp (g : P₂ →ₚₐ[R] P₃) (f : P₁ →ₚₐ[R] P₂) : P₁ →ₚₐ[R] P₃ :=
  { g.toNonUnitalAlgHom.comp f.toNonUnitalAlgHom with
    map_lie' := by intro x y; exact (g.map_lie (f x) (f y)).symm ▸ congrArg g (f.map_lie x y) }

@[simp, grind =] theorem comp_apply (g : P₂ →ₚₐ[R] P₃) (f : P₁ →ₚₐ[R] P₂) (x : P₁) :
    g.comp f x = g (f x) := rfl

end HomOps

end PoissonAlgHom

/-- Bundled isomorphism of Poisson `R`-algebras, extending `P₁ ≃ₙₐ[R] P₂` and `P₁ ≃ₗ⁅R⁆ P₂`. -/
structure PoissonAlgEquiv (R P₁ P₂ : Type*) [CommRing R]
    [PoissonRing P₁] [PoissonAlgebra R P₁] [PoissonRing P₂] [PoissonAlgebra R P₂]
    extends P₁ ≃ₙₐ[R] P₂, P₁ ≃ₗ⁅R⁆ P₂

/-- Underlying non-unital `R`-algebra equivalence of a `PoissonAlgEquiv`. -/
add_decl_doc PoissonAlgEquiv.toNonUnitalAlgEquiv
/-- Underlying `R`-Lie algebra equivalence of a `PoissonAlgEquiv`. -/
add_decl_doc PoissonAlgEquiv.toLieEquiv

/-- Scoped notation `P₁ ≃ₚₐ[R] P₂` for Poisson `R`-algebra equivalences. -/
scoped notation:50 P₁ " ≃ₚₐ[" R "] " P₂ => PoissonAlgEquiv R P₁ P₂

namespace PoissonAlgEquiv

/-- Identity equivalence of a Poisson `R`-algebra. -/
def refl (R P : Type*) [CommRing R] [PoissonRing P] [PoissonAlgebra R P] : P ≃ₚₐ[R] P :=
  { NonUnitalAlgEquiv.refl R P with map_lie' := rfl }

section EquivOps

variable {R P₁ P₂ P₃ : Type*} [CommRing R]
  [PoissonRing P₁] [PoissonAlgebra R P₁] [PoissonRing P₂] [PoissonAlgebra R P₂]
  [PoissonRing P₃] [PoissonAlgebra R P₃]

instance instEquivLike : EquivLike (P₁ ≃ₚₐ[R] P₂) P₁ P₂ where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ _ := by
    cases e₁ with | mk a₁ _ =>
    cases e₂ with | mk a₂ _ =>
    have ha : a₁ = a₂ := NonUnitalAlgEquiv.ext (congrFun h₁)
    subst ha; rfl

instance instFunLike : FunLike (P₁ ≃ₚₐ[R] P₂) P₁ P₂ where
  coe := DFunLike.coe
  coe_injective := DFunLike.coe_injective

/-- Coerce a Poisson `R`-algebra equivalence to a `PoissonAlgHom`. -/
def toPoissonAlgHom (e : P₁ ≃ₚₐ[R] P₂) : P₁ →ₚₐ[R] P₂ :=
  { e.toNonUnitalAlgEquiv.toNonUnitalAlgHom with map_lie' := e.map_lie' }

@[ext] theorem ext {e₁ e₂ : P₁ ≃ₚₐ[R] P₂} (h : ∀ x, e₁ x = e₂ x) : e₁ = e₂ := DFunLike.ext e₁ e₂ h
@[simp, grind =] theorem coe_toNonUnitalAlgEquiv (e : P₁ ≃ₚₐ[R] P₂) :
    ⇑e.toNonUnitalAlgEquiv = e := rfl
@[simp, grind =] theorem coe_toLieEquiv (e : P₁ ≃ₚₐ[R] P₂) : ⇑e.toLieEquiv = e := rfl
@[simp, grind =] theorem coe_toPoissonAlgHom (e : P₁ ≃ₚₐ[R] P₂) : ⇑e.toPoissonAlgHom = e := rfl
@[simp, grind =] theorem toNonUnitalAlgEquiv_apply (e : P₁ ≃ₚₐ[R] P₂) (x : P₁) :
    e.toNonUnitalAlgEquiv x = e x := rfl
@[simp, grind =] theorem toLieEquiv_apply (e : P₁ ≃ₚₐ[R] P₂) (x : P₁) :
    e.toLieEquiv x = e x := rfl
@[simp, grind =] theorem toPoissonAlgHom_apply (e : P₁ ≃ₚₐ[R] P₂) (x : P₁) :
    e.toPoissonAlgHom x = e x := rfl
@[simp, grind =] protected theorem map_add (e : P₁ ≃ₚₐ[R] P₂) (x y : P₁) : e (x + y) = e x + e y :=
  _root_.map_add e.toNonUnitalAlgEquiv x y
@[simp, grind =] protected theorem map_zero (e : P₁ ≃ₚₐ[R] P₂) : e 0 = 0 :=
  _root_.map_zero e.toNonUnitalAlgEquiv
@[simp, grind =] protected theorem map_neg (e : P₁ ≃ₚₐ[R] P₂) (x : P₁) : e (-x) = -e x :=
  _root_.map_neg e.toNonUnitalAlgEquiv x
@[simp, grind =] protected theorem map_sub (e : P₁ ≃ₚₐ[R] P₂) (x y : P₁) : e (x - y) = e x - e y :=
  _root_.map_sub e.toNonUnitalAlgEquiv x y
@[simp, grind =] protected theorem map_smul (e : P₁ ≃ₚₐ[R] P₂) (r : R) (x : P₁) :
    e (r • x) = r • e x := _root_.map_smul e.toNonUnitalAlgEquiv r x
@[simp, grind =] protected theorem map_mul (e : P₁ ≃ₚₐ[R] P₂) (x y : P₁) : e (x * y) = e x * e y :=
  _root_.map_mul e.toNonUnitalAlgEquiv x y
@[simp, grind =] protected theorem map_lie (e : P₁ ≃ₚₐ[R] P₂) (x y : P₁) : e ⁅x, y⁆ = ⁅e x, e y⁆ :=
  e.toLieEquiv.map_lie x y

/-- Construct a `PoissonAlgEquiv` from a `NonUnitalAlgEquiv` preserving the Lie bracket. -/
def ofNonUnitalAlgEquiv (e : P₁ ≃ₙₐ[R] P₂) (hlie : ∀ x y : P₁, e ⁅x, y⁆ = ⁅e x, e y⁆) :
    P₁ ≃ₚₐ[R] P₂ :=
  { e with map_lie' := @hlie }

@[simp, grind =] theorem ofNonUnitalAlgEquiv_apply (e : P₁ ≃ₙₐ[R] P₂)
    (hlie : ∀ x y : P₁, e ⁅x, y⁆ = ⁅e x, e y⁆) (x : P₁) :
    ofNonUnitalAlgEquiv e hlie x = e x := rfl

/-- Construct a `PoissonAlgEquiv` from a `LinearEquiv` preserving multiplication and bracket. -/
def ofLinearEquiv (e : P₁ ≃ₗ[R] P₂) (hmul : ∀ x y : P₁, e (x * y) = e x * e y)
    (hlie : ∀ x y : P₁, e ⁅x, y⁆ = ⁅e x, e y⁆) : P₁ ≃ₚₐ[R] P₂ :=
  ofNonUnitalAlgEquiv (nonUnitalAlgEquivOfLinearEquiv e hmul) hlie

@[simp, grind =] theorem ofLinearEquiv_apply (e : P₁ ≃ₗ[R] P₂)
    (hmul : ∀ x y : P₁, e (x * y) = e x * e y) (hlie : ∀ x y : P₁, e ⁅x, y⁆ = ⁅e x, e y⁆)
    (x : P₁) : ofLinearEquiv e hmul hlie x = e x := rfl

@[simp, grind =] theorem refl_apply (x : P₁) : refl R P₁ x = x := rfl

/-- Inverse of a Poisson `R`-algebra equivalence. -/
@[symm] def symm (e : P₁ ≃ₚₐ[R] P₂) : P₂ ≃ₚₐ[R] P₁ :=
  { e.toNonUnitalAlgEquiv.symm with map_lie' := e.toLieEquiv.symm.map_lie' }

@[simp, grind =] theorem symm_symm (e : P₁ ≃ₚₐ[R] P₂) : e.symm.symm = e := rfl
@[simp, grind =] theorem apply_symm_apply (e : P₁ ≃ₚₐ[R] P₂) (y : P₂) : e (e.symm y) = y :=
  e.toEquiv.apply_symm_apply y
@[simp, grind =] theorem symm_apply_apply (e : P₁ ≃ₚₐ[R] P₂) (x : P₁) : e.symm (e x) = x :=
  e.toEquiv.symm_apply_apply x
@[simp, grind =] theorem symm_toNonUnitalAlgEquiv (e : P₁ ≃ₚₐ[R] P₂) :
    e.symm.toNonUnitalAlgEquiv = e.toNonUnitalAlgEquiv.symm := rfl
@[simp, grind =] theorem symm_toLieEquiv (e : P₁ ≃ₚₐ[R] P₂) :
    e.symm.toLieEquiv = e.toLieEquiv.symm := rfl

/-- Composition of Poisson `R`-algebra equivalences. -/
@[trans] def trans (e₁ : P₁ ≃ₚₐ[R] P₂) (e₂ : P₂ ≃ₚₐ[R] P₃) : P₁ ≃ₚₐ[R] P₃ :=
  { e₁.toNonUnitalAlgEquiv.trans e₂.toNonUnitalAlgEquiv with
    map_lie' := (e₁.toLieEquiv.trans e₂.toLieEquiv).map_lie' }

@[simp, grind =] theorem trans_apply (e₁ : P₁ ≃ₚₐ[R] P₂) (e₂ : P₂ ≃ₚₐ[R] P₃) (x : P₁) :
    e₁.trans e₂ x = e₂ (e₁ x) := rfl

end EquivOps

end PoissonAlgEquiv

/-! ### 4. Trivial-multiplication Poisson algebras (`ZeroMulPoisson`) and Remark 2.2 -/

/-- Forgetting the Lie bracket, any Poisson algebra isomorphism induces an isomorphism of the
underlying commutative associative algebras. -/
def nonUnitalAlgEquivOfPoissonAlgEquiv {R P₁ P₂ : Type*} [CommRing R]
    [PoissonRing P₁] [PoissonAlgebra R P₁] [PoissonRing P₂] [PoissonAlgebra R P₂]
    (e : P₁ ≃ₚₐ[R] P₂) : P₁ ≃ₙₐ[R] P₂ :=
  e.toNonUnitalAlgEquiv

@[simp, grind =] theorem nonUnitalAlgEquivOfPoissonAlgEquiv_apply {R P₁ P₂ : Type*} [CommRing R]
    [PoissonRing P₁] [PoissonAlgebra R P₁] [PoissonRing P₂] [PoissonAlgebra R P₂]
    (e : P₁ ≃ₚₐ[R] P₂) (x : P₁) : nonUnitalAlgEquivOfPoissonAlgEquiv e x = e x := rfl

/-- Between two Poisson algebras with identically zero associative multiplication, Poisson algebra
equivalences coincide with Lie algebra equivalences. -/
def zeroMulPoissonEquivEquivLieEquiv {R P₁ P₂ : Type*} [CommRing R]
    [PoissonRing P₁] [PoissonAlgebra R P₁] [PoissonRing P₂] [PoissonAlgebra R P₂]
    (h₁ : ∀ x y : P₁, x * y = 0) (h₂ : ∀ x y : P₂, x * y = 0) :
    (P₁ ≃ₚₐ[R] P₂) ≃ (P₁ ≃ₗ⁅R⁆ P₂) where
  toFun e := e.toLieEquiv
  invFun f := PoissonAlgEquiv.ofLinearEquiv f.toLinearEquiv
    (fun x y ↦ by rw [h₁, h₂, map_zero]) f.map_lie
  left_inv _ := PoissonAlgEquiv.ext fun _ ↦ rfl
  right_inv _ := LieEquiv.ext fun _ ↦ rfl

/-- Two Poisson algebras with identically zero associative product are isomorphic as Poisson
algebras if and only if they are isomorphic as Lie algebras. -/
theorem zeroMulPoissonEquiv_iff_lieEquiv {R P₁ P₂ : Type*} [CommRing R]
    [PoissonRing P₁] [PoissonAlgebra R P₁] [PoissonRing P₂] [PoissonAlgebra R P₂]
    (h₁ : ∀ x y : P₁, x * y = 0) (h₂ : ∀ x y : P₂, x * y = 0) :
    Nonempty (P₁ ≃ₚₐ[R] P₂) ↔ Nonempty (P₁ ≃ₗ⁅R⁆ P₂) :=
  (zeroMulPoissonEquivEquivLieEquiv h₁ h₂).nonempty_congr

/-- Carrier equipping any Lie algebra `L` with zero associative multiplication `x * y = 0`. -/
@[ext] structure ZeroMulPoisson (L : Type*) where
  /-- Underlying element of the Lie algebra `L`. -/
  ofLie : L

namespace ZeroMulPoisson

section LieRing

variable {L : Type*} [LieRing L]

instance instZero : Zero (ZeroMulPoisson L) where zero := ⟨0⟩
instance instAdd : Add (ZeroMulPoisson L) where add x y := ⟨x.ofLie + y.ofLie⟩
instance instNeg : Neg (ZeroMulPoisson L) where neg x := ⟨-x.ofLie⟩
instance instSub : Sub (ZeroMulPoisson L) where sub x y := ⟨x.ofLie - y.ofLie⟩
instance instSMulNat : SMul ℕ (ZeroMulPoisson L) where smul n x := ⟨n • x.ofLie⟩
instance instSMulInt : SMul ℤ (ZeroMulPoisson L) where smul z x := ⟨z • x.ofLie⟩
instance instMul : Mul (ZeroMulPoisson L) where mul _ _ := ⟨0⟩
instance instBracket : Bracket (ZeroMulPoisson L) (ZeroMulPoisson L) where
  bracket x y := ⟨⁅x.ofLie, y.ofLie⁆⟩

@[simp, grind =] theorem zero_ofLie : (0 : ZeroMulPoisson L).ofLie = 0 := rfl
@[simp, grind =] theorem add_ofLie (x y : ZeroMulPoisson L) :
    (x + y).ofLie = x.ofLie + y.ofLie := rfl
@[simp, grind =] theorem neg_ofLie (x : ZeroMulPoisson L) : (-x).ofLie = -x.ofLie := rfl
@[simp, grind =] theorem sub_ofLie (x y : ZeroMulPoisson L) :
    (x - y).ofLie = x.ofLie - y.ofLie := rfl
@[simp, grind =] theorem mul_eq_zero (x y : ZeroMulPoisson L) : x * y = 0 := rfl
@[simp, grind =] theorem mul_ofLie (x y : ZeroMulPoisson L) : (x * y).ofLie = 0 := rfl
@[simp, grind =] theorem lie_ofLie (x y : ZeroMulPoisson L) :
    ⁅x, y⁆.ofLie = ⁅x.ofLie, y.ofLie⁆ := rfl

instance instPoissonRing : PoissonRing (ZeroMulPoisson L) :=
  { Function.Injective.addCommGroup ofLie (fun _ _ ↦ ZeroMulPoisson.ext) rfl (fun _ _ ↦ rfl)
      (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) with
    left_distrib := fun _ _ _ ↦ ZeroMulPoisson.ext <| (add_zero 0).symm
    right_distrib := fun _ _ _ ↦ ZeroMulPoisson.ext <| (add_zero 0).symm
    zero_mul := fun _ ↦ rfl
    mul_zero := fun _ ↦ rfl
    mul_assoc := fun _ _ _ ↦ rfl
    mul_comm := fun _ _ ↦ rfl
    add_lie := fun x y z ↦ ZeroMulPoisson.ext <| add_lie x.ofLie y.ofLie z.ofLie
    lie_add := fun x y z ↦ ZeroMulPoisson.ext <| lie_add x.ofLie y.ofLie z.ofLie
    lie_self := fun x ↦ ZeroMulPoisson.ext <| lie_self x.ofLie
    leibniz_lie := fun x y z ↦ ZeroMulPoisson.ext <| leibniz_lie x.ofLie y.ofLie z.ofLie
    leibniz_mul := fun _ _ _ ↦ ZeroMulPoisson.ext <| by simp }

end LieRing

section LieAlgebraOne

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

instance instSMul : SMul R (ZeroMulPoisson L) where smul r x := ⟨r • x.ofLie⟩
@[simp, grind =] theorem smul_ofLie (r : R) (x : ZeroMulPoisson L) :
    (r • x).ofLie = r • x.ofLie := rfl

instance instPoissonAlgebra : PoissonAlgebra R (ZeroMulPoisson L) :=
  { Function.Injective.module R ⟨⟨ofLie, rfl⟩, fun _ _ ↦ rfl⟩ (fun _ _ ↦ ZeroMulPoisson.ext)
      (fun _ _ ↦ rfl) with
    lie_smul := fun r x y ↦ ZeroMulPoisson.ext <| lie_smul r x.ofLie y.ofLie
    smul_comm := fun _ _ _ ↦ ZeroMulPoisson.ext <| by simp [mul_eq_zero]
    smul_assoc := fun _ _ _ ↦ ZeroMulPoisson.ext <| by simp [mul_eq_zero] }

end LieAlgebraOne

/-- Canonical Lie algebra equivalence between `ZeroMulPoisson L` and `L`. -/
def toLieEquiv (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L] :
    ZeroMulPoisson L ≃ₗ⁅R⁆ L where
  toFun := ofLie
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' r x := by change (r • x).ofLie = r • x.ofLie; rfl
  map_lie' := rfl

@[simp, grind =] theorem finrank_eq (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L] :
    Module.finrank R (ZeroMulPoisson L) = Module.finrank R L :=
  LinearEquiv.finrank_eq (toLieEquiv R L).toLinearEquiv

/-- Two `ZeroMulPoisson` algebras are isomorphic as Poisson algebras iff the Lie algebras are. -/
theorem poissonAlgEquiv_iff_lieEquiv {R L₁ L₂ : Type*} [CommRing R]
    [LieRing L₁] [LieAlgebra R L₁] [LieRing L₂] [LieAlgebra R L₂] :
    Nonempty (ZeroMulPoisson L₁ ≃ₚₐ[R] ZeroMulPoisson L₂) ↔ Nonempty (L₁ ≃ₗ⁅R⁆ L₂) := by
  rw [zeroMulPoissonEquiv_iff_lieEquiv (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)]
  exact ⟨fun ⟨e⟩ ↦ ⟨(toLieEquiv R L₁).symm.trans (e.trans (toLieEquiv R L₂))⟩,
    fun ⟨e⟩ ↦ ⟨(toLieEquiv R L₁).trans (e.trans (toLieEquiv R L₂).symm)⟩⟩

end ZeroMulPoisson

/-! ### 5. Poisson 2-cocycles $Z^2(\mathcal{P}, \mathcal{P})$ and `WithPoissonBracket` -/

/-- A bilinear map `θ : P →ₗ[R] P →ₗ[R] P` on a commutative associative `R`-algebra `P` is a
Poisson $2$-cocycle if it is alternating (`θ x x = 0`), skew-symmetric (`θ x y = -θ y x`), and
satisfies the Jacobi and Leibniz identities. -/
structure IsPoissonCocycle (R : Type*) {P : Type*} [CommRing R] [NonUnitalCommRing P]
    [Module R P] [SMulCommClass R P P] [IsScalarTower R P P]
    (θ : P →ₗ[R] P →ₗ[R] P) : Prop where
  /-- Alternating condition `θ x x = 0`. -/
  map_self : ∀ x : P, θ x x = 0
  /-- Skew-symmetry `θ x y = -θ y x`. -/
  skew : ∀ x y : P, θ x y = -θ y x
  /-- Jacobi identity `θ (θ x y) z + θ (θ y z) x + θ (θ z x) y = 0`. -/
  jacobi : ∀ x y z : P, θ (θ x y) z + θ (θ y z) x + θ (θ z x) y = 0
  /-- Leibniz compatibility `θ (x * y) z - θ x z * y - x * θ y z = 0`. -/
  leibniz : ∀ x y z : P, θ (x * y) z - θ x z * y - x * θ y z = 0

/-- The set $Z^2(\mathcal{P}, \mathcal{P})$ of all Poisson $2$-cocycles on `P`. -/
def poissonTwoCocycles (R P : Type*) [CommRing R] [NonUnitalCommRing P]
    [Module R P] [SMulCommClass R P P] [IsScalarTower R P P] :
    Set (P →ₗ[R] P →ₗ[R] P) :=
  {θ | IsPoissonCocycle R θ}

section CocycleBasic

variable {R P : Type*} [CommRing R] [NonUnitalCommRing P]
  [Module R P] [SMulCommClass R P P] [IsScalarTower R P P]

theorem IsPoissonCocycle.leibniz_eq {θ : P →ₗ[R] P →ₗ[R] P} (hθ : IsPoissonCocycle R θ)
    (x y z : P) : θ (x * y) z = θ x z * y + x * θ y z := by
  have h := hθ.leibniz x y z; rw [sub_sub, sub_eq_zero] at h; exact h

theorem IsPoissonCocycle.leibniz_lie_eq {θ : P →ₗ[R] P →ₗ[R] P} (hθ : IsPoissonCocycle R θ)
    (x y z : P) : θ x (θ y z) = θ (θ x y) z + θ y (θ x z) := by
  have h2 : θ y (θ x z) = θ (θ z x) y := by
    rw [hθ.skew x z, map_neg, hθ.skew y (θ z x), neg_neg]
  rw [hθ.skew x (θ y z), h2]
  exact (eq_neg_of_add_eq_zero_right (by
    calc θ (θ y z) x + (θ (θ x y) z + θ (θ z x) y)
      _ = θ (θ x y) z + θ (θ y z) x + θ (θ z x) y := by abel
      _ = 0 := hθ.jacobi x y z)).symm

@[simp, grind =] theorem mem_poissonTwoCocycles_iff (θ : P →ₗ[R] P →ₗ[R] P) :
    θ ∈ poissonTwoCocycles R P ↔ IsPoissonCocycle R θ := Iff.rfl

@[simp] theorem isPoissonCocycle_zero : IsPoissonCocycle R (0 : P →ₗ[R] P →ₗ[R] P) :=
  ⟨fun _ ↦ rfl, fun _ _ ↦ by simp, fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp⟩

/-- The zero bilinear map belongs to $Z^2(\mathcal{P}, \mathcal{P})$. -/
theorem zero_mem_poissonTwoCocycles : (0 : P →ₗ[R] P →ₗ[R] P) ∈ poissonTwoCocycles R P :=
  isPoissonCocycle_zero

/-- $Z^2(\mathcal{P}, \mathcal{P})$ is nonempty since $0 \in Z^2(\mathcal{P}, \mathcal{P})$. -/
theorem poissonTwoCocycles_nonempty : (poissonTwoCocycles R P).Nonempty :=
  ⟨0, zero_mem_poissonTwoCocycles⟩

end CocycleBasic

/-- Over any field `F` with `(2 : F) ≠ 0`, skew-symmetry `B x y = -B y x` is equivalent to the
alternating identity `B x x = 0`. -/
theorem skew_iff_forall_self_eq_zero {F V W : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W] (B : V →ₗ[F] V →ₗ[F] W) :
    (∀ x y : V, B x y = -B y x) ↔ ∀ x : V, B x x = 0 := by
  constructor
  · intro hskew x
    have hsmul : (2 : F) • B x x = 0 := by
      rw [two_smul, eq_neg_iff_add_eq_zero.mp (hskew x x)]
    exact (smul_eq_zero.mp hsmul).resolve_left h2
  · intro hself x y
    have hxy := hself (x + y)
    simp only [map_add, LinearMap.add_apply, hself, zero_add, add_zero] at hxy
    exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact hxy)

/-- Constructor for `IsPoissonCocycle` over a field of characteristic ≠ 2 from skew-symmetry,
Jacobi, and Leibniz alone. -/
theorem IsPoissonCocycle.ofSkew {F P : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    [NonUnitalCommRing P] [Module F P] [SMulCommClass F P P] [IsScalarTower F P P]
    {θ : P →ₗ[F] P →ₗ[F] P} (hskew : ∀ x y : P, θ x y = -θ y x)
    (hjacobi : ∀ x y z : P, θ (θ x y) z + θ (θ y z) x + θ (θ z x) y = 0)
    (hleibniz : ∀ x y z : P, θ (x * y) z - θ x z * y - x * θ y z = 0) :
    IsPoissonCocycle F θ :=
  ⟨(skew_iff_forall_self_eq_zero h2 θ).mp hskew, hskew, hjacobi, hleibniz⟩

/-- Carrier $(\mathcal{P}, \cdot, [-,-]_\theta)$ equipping `P` with Lie bracket `⁅x, y⁆ = θ x y`. -/
@[ext] structure WithPoissonBracket {R P : Type*} [CommRing R] [NonUnitalCommRing P]
    [Module R P] [SMulCommClass R P P] [IsScalarTower R P P] (θ : poissonTwoCocycles R P) where
  /-- Underlying element of `P`. -/
  val : P

namespace WithPoissonBracket

variable {R P : Type*} [CommRing R] [NonUnitalCommRing P]
  [Module R P] [SMulCommClass R P P] [IsScalarTower R P P] {θ : poissonTwoCocycles R P}

instance instZero : Zero (WithPoissonBracket θ) where zero := ⟨0⟩
instance instAdd : Add (WithPoissonBracket θ) where add x y := ⟨x.val + y.val⟩
instance instNeg : Neg (WithPoissonBracket θ) where neg x := ⟨-x.val⟩
instance instSub : Sub (WithPoissonBracket θ) where sub x y := ⟨x.val - y.val⟩
instance instSMulNat : SMul ℕ (WithPoissonBracket θ) where smul n x := ⟨n • x.val⟩
instance instSMulInt : SMul ℤ (WithPoissonBracket θ) where smul z x := ⟨z • x.val⟩
instance instSMul : SMul R (WithPoissonBracket θ) where smul r x := ⟨r • x.val⟩
instance instMul : Mul (WithPoissonBracket θ) where mul x y := ⟨x.val * y.val⟩
instance instBracket : Bracket (WithPoissonBracket θ) (WithPoissonBracket θ) where
  bracket x y := ⟨θ.1 x.val y.val⟩

@[simp, grind =] theorem zero_val : (0 : WithPoissonBracket θ).val = 0 := rfl
@[simp, grind =] theorem add_val (x y : WithPoissonBracket θ) : (x + y).val = x.val + y.val := rfl
@[simp, grind =] theorem neg_val (x : WithPoissonBracket θ) : (-x).val = -x.val := rfl
@[simp, grind =] theorem sub_val (x y : WithPoissonBracket θ) : (x - y).val = x.val - y.val := rfl
@[simp, grind =] theorem smul_val (r : R) (x : WithPoissonBracket θ) :
    (r • x).val = r • x.val := rfl
@[simp, grind =] theorem mul_val (x y : WithPoissonBracket θ) : (x * y).val = x.val * y.val := rfl
@[simp, grind =] theorem lie_val (x y : WithPoissonBracket θ) : ⁅x, y⁆.val = θ.1 x.val y.val := rfl

/-- For $\theta \in Z^2(\mathcal{P}, \mathcal{P})$, $(\mathcal{P}, \cdot, [-,-]_\theta)$ is a
Poisson ring. -/
instance instPoissonRing (θ : poissonTwoCocycles R P) : PoissonRing (WithPoissonBracket θ) :=
  { Function.Injective.nonUnitalCommRing val (fun _ _ ↦ WithPoissonBracket.ext) rfl
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      (fun _ _ ↦ rfl) with
    add_lie := fun _ _ _ ↦ WithPoissonBracket.ext <| by simp
    lie_add := fun _ _ _ ↦ WithPoissonBracket.ext <| by simp
    lie_self := fun x ↦ WithPoissonBracket.ext <| θ.2.map_self x.val
    leibniz_lie := fun x y z ↦ WithPoissonBracket.ext <| θ.2.leibniz_lie_eq x.val y.val z.val
    leibniz_mul := fun x y z ↦ WithPoissonBracket.ext <| θ.2.leibniz_eq x.val y.val z.val }

/-- For $\theta \in Z^2(\mathcal{P}, \mathcal{P})$, $(\mathcal{P}, \cdot, [-,-]_\theta)$ is a
Poisson `R`-algebra. -/
instance instPoissonAlgebra (θ : poissonTwoCocycles R P) :
    PoissonAlgebra R (WithPoissonBracket θ) :=
  { Function.Injective.module R ⟨⟨val, rfl⟩, fun _ _ ↦ rfl⟩ (fun _ _ ↦ WithPoissonBracket.ext)
      (fun _ _ ↦ rfl) with
    lie_smul := fun _ _ _ ↦ WithPoissonBracket.ext <| by simp
    smul_comm := fun r x y ↦ WithPoissonBracket.ext <| smul_comm r x.val y.val
    smul_assoc := fun r x y ↦ WithPoissonBracket.ext <| smul_assoc r x.val y.val }

/-- Canonical non-unital `R`-algebra equivalence `WithPoissonBracket θ ≃ₙₐ[R] P`. -/
def toNonUnitalAlgEquiv (θ : poissonTwoCocycles R P) : WithPoissonBracket θ ≃ₙₐ[R] P :=
  { Equiv.mk val mk (fun _ ↦ rfl) (fun _ ↦ rfl) with
    map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ by simp }

@[simp, grind =] theorem toNonUnitalAlgEquiv_apply (θ : poissonTwoCocycles R P)
    (x : WithPoissonBracket θ) : toNonUnitalAlgEquiv θ x = x.val := rfl
@[simp, grind =] theorem toNonUnitalAlgEquiv_symm_apply (θ : poissonTwoCocycles R P) (p : P) :
    (toNonUnitalAlgEquiv θ).symm p = ⟨p⟩ := rfl
@[simp, grind =] theorem finrank_eq (θ : poissonTwoCocycles R P) :
    Module.finrank R (WithPoissonBracket θ) = Module.finrank R P :=
  LinearEquiv.finrank_eq (NonAssocAlgebra.toLinearEquiv (toNonUnitalAlgEquiv θ))

end WithPoissonBracket

/-! ### 6. Converse cocycle of a Poisson algebra and transport along algebra equivalences -/

/-- The Lie bracket of any Poisson `R`-algebra `P` viewed as an `R`-bilinear map. -/
def lieCocycle (R P : Type*) [CommRing R] [PoissonRing P] [PoissonAlgebra R P] :
    P →ₗ[R] P →ₗ[R] P :=
  LinearMap.mk₂ R (fun x y ↦ ⁅x, y⁆) add_lie smul_lie lie_add (fun r x y ↦ lie_smul r x y)

@[simp, grind =] theorem lieCocycle_apply {R P : Type*} [CommRing R]
    [PoissonRing P] [PoissonAlgebra R P] (x y : P) :
    lieCocycle R P x y = ⁅x, y⁆ := rfl

/-- The Lie bracket of any Poisson `R`-algebra `P` belongs to $Z^2(\mathcal{P}, \mathcal{P})$. -/
theorem isPoissonCocycle_lieCocycle (R P : Type*) [CommRing R]
    [PoissonRing P] [PoissonAlgebra R P] : IsPoissonCocycle R (lieCocycle R P) where
  map_self := lie_self
  skew x y := (lie_skew x y).symm
  jacobi x y z := by
    simp only [lieCocycle_apply]
    rw [(lie_skew ⁅x, y⁆ z).symm, (lie_skew ⁅y, z⁆ x).symm, (lie_skew ⁅z, x⁆ y).symm]
    calc -⁅z, ⁅x, y⁆⁆ + -⁅x, ⁅y, z⁆⁆ + -⁅y, ⁅z, x⁆⁆
      _ = -(⁅x, ⁅y, z⁆⁆ + ⁅y, ⁅z, x⁆⁆ + ⁅z, ⁅x, y⁆⁆) := by abel
      _ = 0 := by rw [lie_jacobi, neg_zero]
  leibniz x y z := by simp only [lieCocycle_apply, lie_mul_left]; abel

theorem lieCocycle_mem_poissonTwoCocycles (R P : Type*) [CommRing R]
    [PoissonRing P] [PoissonAlgebra R P] : lieCocycle R P ∈ poissonTwoCocycles R P :=
  isPoissonCocycle_lieCocycle R P

/-- Any Poisson algebra `P` is canonically isomorphic to
`WithPoissonBracket ⟨lieCocycle R P, lieCocycle_mem_poissonTwoCocycles R P⟩`. -/
def withPoissonBracketLieCocycleEquiv (R P : Type*) [CommRing R]
    [PoissonRing P] [PoissonAlgebra R P] :
    WithPoissonBracket ⟨lieCocycle R P, lieCocycle_mem_poissonTwoCocycles R P⟩ ≃ₚₐ[R] P :=
  PoissonAlgEquiv.ofNonUnitalAlgEquiv (WithPoissonBracket.toNonUnitalAlgEquiv _) (fun _ _ ↦ rfl)

section ConverseTransport

variable {R P A : Type*} [CommRing R]

/-- Transport a bilinear map across `e : P ≃ₙₐ[R] A` via `e (θ (e.symm a) (e.symm b))`. -/
def transportBilin [NonUnitalCommRing P] [Module R P] [NonUnitalCommRing A] [Module R A]
    (e : P ≃ₙₐ[R] A) (θ : P →ₗ[R] P →ₗ[R] P) : A →ₗ[R] A →ₗ[R] A :=
  (θ.compl₁₂ (NonAssocAlgebra.toLinearEquiv e.symm).toLinearMap
    (NonAssocAlgebra.toLinearEquiv e.symm).toLinearMap).compr₂
    (NonAssocAlgebra.toLinearEquiv e).toLinearMap

@[simp, grind =] theorem transportBilin_apply [NonUnitalCommRing P] [Module R P]
    [NonUnitalCommRing A] [Module R A] (e : P ≃ₙₐ[R] A) (θ : P →ₗ[R] P →ₗ[R] P) (a b : A) :
    transportBilin e θ a b = e (θ (e.symm a) (e.symm b)) := rfl

theorem transportBilin_mem_poissonTwoCocycles
    [NonUnitalCommRing P] [Module R P] [SMulCommClass R P P] [IsScalarTower R P P]
    [NonUnitalCommRing A] [Module R A] [SMulCommClass R A A] [IsScalarTower R A A]
    (e : P ≃ₙₐ[R] A) {θ : P →ₗ[R] P →ₗ[R] P} (hθ : θ ∈ poissonTwoCocycles R P) :
    transportBilin e θ ∈ poissonTwoCocycles R A where
  map_self a := by simp [hθ.map_self]
  skew a b := by rw [transportBilin_apply, hθ.skew, map_neg, ← transportBilin_apply]
  jacobi a b c := by
    simp only [transportBilin_apply, e.symm_apply_apply, ← map_add e, hθ.jacobi, map_zero]
  leibniz a b c := by
    simp only [transportBilin_apply, map_mul, hθ.leibniz_eq, map_add, e.apply_symm_apply]; abel

/-- Every Poisson algebra `P` with `e : P ≃ₙₐ[R] A` is isomorphic as a Poisson algebra to
`WithPoissonBracket θ` for some `θ : poissonTwoCocycles R A`. -/
theorem exists_cocycle_poissonAlgEquiv_of_nonUnitalAlgEquiv
    [PoissonRing P] [PoissonAlgebra R P]
    [NonUnitalCommRing A] [Module R A] [SMulCommClass R A A] [IsScalarTower R A A]
    (e : P ≃ₙₐ[R] A) :
    ∃ θ : poissonTwoCocycles R A, Nonempty (P ≃ₚₐ[R] WithPoissonBracket θ) := by
  refine ⟨⟨transportBilin e (lieCocycle R P),
    transportBilin_mem_poissonTwoCocycles e (lieCocycle_mem_poissonTwoCocycles R P)⟩, ?_⟩
  refine ⟨PoissonAlgEquiv.ofNonUnitalAlgEquiv
    (e.trans (WithPoissonBracket.toNonUnitalAlgEquiv _).symm) fun x y ↦ ?_⟩
  apply WithPoissonBracket.ext; simp [transportBilin_apply, NonUnitalAlgEquiv.trans_apply]

end ConverseTransport

/-! ### 7. Automorphism group action on $Z^2(\mathcal{P}, \mathcal{P})$ and orbit equivalence -/

section ActionBilin

variable {R P : Type*} [CommRing R] [NonUnitalCommRing P] [Module R P]

/-- Right action $(\theta * \phi)(x, y) := \phi^{-1}(\theta(\phi(x), \phi(y)))$ of an automorphism
$\phi \in \mathrm{Aut}(\mathcal{P})$ on an `R`-bilinear map. -/
def actCocycle (θ : P →ₗ[R] P →ₗ[R] P) (φ : P ≃ₙₐ[R] P) : P →ₗ[R] P →ₗ[R] P :=
  (θ.compl₁₂ (NonAssocAlgebra.toLinearEquiv φ).toLinearMap
    (NonAssocAlgebra.toLinearEquiv φ).toLinearMap).compr₂
    (NonAssocAlgebra.toLinearEquiv φ.symm).toLinearMap

@[simp, grind =] theorem actCocycle_apply (θ : P →ₗ[R] P →ₗ[R] P) (φ : P ≃ₙₐ[R] P) (x y : P) :
    actCocycle θ φ x y = φ.symm (θ (φ x) (φ y)) := rfl
theorem actCocycle_eq_transportBilin_symm (θ : P →ₗ[R] P →ₗ[R] P) (φ : P ≃ₙₐ[R] P) :
    actCocycle θ φ = transportBilin φ.symm θ := rfl
@[simp, grind =] theorem actCocycle_refl (θ : P →ₗ[R] P →ₗ[R] P) :
    actCocycle θ (NonUnitalAlgEquiv.refl R P) = θ := by ext x y; rfl
@[simp, grind =] theorem actCocycle_one (θ : P →ₗ[R] P →ₗ[R] P) :
    actCocycle θ (1 : P ≃ₙₐ[R] P) = θ := actCocycle_refl θ
@[simp] theorem zero_actCocycle (φ : P ≃ₙₐ[R] P) :
    actCocycle (0 : P →ₗ[R] P →ₗ[R] P) φ = 0 := by ext x y; simp

/-- Right-action law for `NonUnitalAlgEquiv.trans`: `((θ * φ) * ψ) = θ * (ψ.trans φ)`. -/
theorem actCocycle_trans (θ : P →ₗ[R] P →ₗ[R] P) (φ ψ : P ≃ₙₐ[R] P) :
    actCocycle (actCocycle θ φ) ψ = actCocycle θ (ψ.trans φ) := by
  ext x y; simp [actCocycle_apply, NonUnitalAlgEquiv.trans_apply]

/-- Right-action law for `(φ * ψ) x = φ (ψ x)`:
`actCocycle (actCocycle θ φ) ψ = actCocycle θ (φ * ψ)`. -/
theorem actCocycle_mul (θ : P →ₗ[R] P →ₗ[R] P) (φ ψ : P ≃ₙₐ[R] P) :
    actCocycle (actCocycle θ φ) ψ = actCocycle θ (φ * ψ) := actCocycle_trans θ φ ψ

theorem actCocycle_symm_cancel (θ : P →ₗ[R] P →ₗ[R] P) (φ : P ≃ₙₐ[R] P) :
    actCocycle (actCocycle θ φ) φ.symm = θ := by
  ext x y; simp [actCocycle_apply]

end ActionBilin

section ActionCocycles

variable {R P : Type*} [CommRing R] [NonUnitalCommRing P]
  [Module R P] [SMulCommClass R P P] [IsScalarTower R P P]

/-- The action $(\theta, \phi) \mapsto \theta * \phi$ preserves $Z^2(\mathcal{P}, \mathcal{P})$. -/
theorem actCocycle_mem_poissonTwoCocycles {θ : P →ₗ[R] P →ₗ[R] P}
    (hθ : θ ∈ poissonTwoCocycles R P) (φ : P ≃ₙₐ[R] P) :
    actCocycle θ φ ∈ poissonTwoCocycles R P :=
  transportBilin_mem_poissonTwoCocycles φ.symm hθ

/-- Explicit Poisson isomorphism `WithPoissonBracket ϑ ≃ₚₐ[R] WithPoissonBracket θ` induced by
`φ : P ≃ₙₐ[R] P` satisfying `actCocycle θ φ = ϑ.1`. -/
def withPoissonBracketEquivOfActCocycle {θ ϑ : poissonTwoCocycles R P}
    (φ : P ≃ₙₐ[R] P) (hφ : actCocycle θ.1 φ = ϑ.1) :
    WithPoissonBracket ϑ ≃ₚₐ[R] WithPoissonBracket θ :=
  PoissonAlgEquiv.ofNonUnitalAlgEquiv
    ((WithPoissonBracket.toNonUnitalAlgEquiv ϑ).trans
      (φ.trans (WithPoissonBracket.toNonUnitalAlgEquiv θ).symm))
    fun x y ↦ by
      apply WithPoissonBracket.ext
      simp only [NonUnitalAlgEquiv.trans_apply, WithPoissonBracket.toNonUnitalAlgEquiv_apply,
        WithPoissonBracket.toNonUnitalAlgEquiv_symm_apply, WithPoissonBracket.lie_val]
      rw [← hφ, actCocycle_apply, φ.apply_symm_apply]

/-- For $\theta, \vartheta \in Z^2(\mathcal{P}, \mathcal{P})$, $(\mathcal{P}, \cdot, [-,-]_\theta)$
and $(\mathcal{P}, \cdot, [-,-]_\vartheta)$ are isomorphic iff $\theta * \phi = \vartheta$ for some
$\phi \in \mathrm{Aut}(\mathcal{P})$. -/
theorem nonempty_withPoissonBracket_equiv_iff (θ ϑ : poissonTwoCocycles R P) :
    Nonempty (WithPoissonBracket θ ≃ₚₐ[R] WithPoissonBracket ϑ) ↔
      ∃ φ : P ≃ₙₐ[R] P, actCocycle θ.1 φ = ϑ.1 := by
  constructor
  · rintro ⟨ψ⟩
    let φ : P ≃ₙₐ[R] P :=
      (WithPoissonBracket.toNonUnitalAlgEquiv ϑ).symm.trans
        (ψ.symm.toNonUnitalAlgEquiv.trans (WithPoissonBracket.toNonUnitalAlgEquiv θ))
    refine ⟨φ, ?_⟩
    ext x y
    have hsymm : ∀ z : P, φ.symm z = (ψ ⟨z⟩).val := fun _ ↦ rfl
    rw [actCocycle_apply, hsymm]
    change (ψ ⟨θ.1 (ψ.symm ⟨x⟩).val (ψ.symm ⟨y⟩).val⟩).val = ϑ.1 x y
    have h1 : (⟨θ.1 (ψ.symm ⟨x⟩).val (ψ.symm ⟨y⟩).val⟩ : WithPoissonBracket θ) =
        ⁅ψ.symm ⟨x⟩, ψ.symm ⟨y⟩⁆ := rfl
    rw [h1, ← ψ.symm.map_lie, ψ.apply_symm_apply]; rfl
  · exact fun ⟨φ, hφ⟩ ↦ ⟨(withPoissonBracketEquivOfActCocycle φ hφ).symm⟩

/-- If $\mathcal{P}_1$ and $\mathcal{P}_2$ are non-isomorphic commutative associative algebras, no
Poisson structure on $\mathcal{P}_1$ is isomorphic to any Poisson structure on $\mathcal{P}_2$. -/
theorem not_nonempty_withPoissonBracket_equiv_of_not_nonempty_nonUnitalAlgEquiv {P₁ P₂ : Type*}
    [NonUnitalCommRing P₁] [Module R P₁] [SMulCommClass R P₁ P₁] [IsScalarTower R P₁ P₁]
    [NonUnitalCommRing P₂] [Module R P₂] [SMulCommClass R P₂ P₂] [IsScalarTower R P₂ P₂]
    (hne : ¬ Nonempty (P₁ ≃ₙₐ[R] P₂))
    (θ₁ : poissonTwoCocycles R P₁) (θ₂ : poissonTwoCocycles R P₂) :
    ¬ Nonempty (WithPoissonBracket θ₁ ≃ₚₐ[R] WithPoissonBracket θ₂) := fun ⟨e⟩ ↦
  hne ⟨(WithPoissonBracket.toNonUnitalAlgEquiv θ₁).symm.trans
    (e.toNonUnitalAlgEquiv.trans (WithPoissonBracket.toNonUnitalAlgEquiv θ₂))⟩

end ActionCocycles

/-! ### 8. Elementary skew-forms $\Delta_{i,j}$, $\Lambda^2(\mathcal{P}, R)$, and coordinates -/

section ExteriorForms

variable {R P : Type*} [CommRing R] [AddCommGroup P] [Module R P]

/-- Elementary skew-symmetric bilinear form $\Delta_{i,j} : \mathcal{P} \times \mathcal{P} \to R$
with respect to `b : Module.Basis ι R P`. -/
noncomputable def deltaForm {ι : Type*} (b : Module.Basis ι R P) (i j : ι) :
    P →ₗ[R] P →ₗ[R] R :=
  LinearMap.mk₂ R (fun x y ↦ b.coord i x * b.coord j y - b.coord j x * b.coord i y)
    (fun _ _ _ ↦ by simp only [map_add]; ring)
    (fun _ _ _ ↦ by simp only [map_smul, smul_eq_mul]; ring)
    (fun _ _ _ ↦ by simp only [map_add]; ring)
    (fun _ _ _ ↦ by simp only [map_smul, smul_eq_mul]; ring)

@[simp, grind =] theorem deltaForm_apply {ι : Type*} (b : Module.Basis ι R P) (i j : ι) (x y : P) :
    deltaForm b i j x y = b.coord i x * b.coord j y - b.coord j x * b.coord i y := rfl

/-- Evaluation of $\Delta_{i,j}$ on basis vectors $(e_l, e_m)$. -/
theorem deltaForm_basis_apply {ι : Type*} [DecidableEq ι] (b : Module.Basis ι R P)
    {i j : ι} (hij : i ≠ j) (l m : ι) :
    deltaForm b i j (b l) (b m) =
      if (i, j) = (l, m) then 1 else if (i, j) = (m, l) then -1 else 0 := by
  simp only [deltaForm_apply, Module.Basis.coord_apply, Module.Basis.repr_self,
    Finsupp.single_apply, Prod.mk.injEq]
  rcases eq_or_ne l i with rfl | hli
  · rcases eq_or_ne m j with rfl | hmj
    · simp [hij, hij.symm]
    · rcases eq_or_ne m l with rfl | hml
      · simp [hij, hij.symm]
      · simp [hmj, hml, hmj.symm, hml.symm]
  · rcases eq_or_ne m i with rfl | hmi
    · rcases eq_or_ne l j with rfl | hlj
      · simp [hli, hli.symm]
      · simp [hli, hlj, hli.symm, hlj.symm]
    · simp [hli, hmi, hli.symm, hmi.symm]

@[grind =] theorem deltaForm_basis_same_left {ι : Type*} (b : Module.Basis ι R P)
    {i j : ι} (hij : i ≠ j) : deltaForm b i j (b i) (b j) = 1 := by
  classical rw [deltaForm_basis_apply b hij]; simp

@[grind =] theorem deltaForm_basis_same_right {ι : Type*} (b : Module.Basis ι R P)
    {i j : ι} (hij : i ≠ j) : deltaForm b i j (b j) (b i) = -1 := by
  classical
  rw [deltaForm_basis_apply b hij]
  split_ifs with h1 h2
  · exact absurd (Prod.mk.inj h1).1 hij
  · rfl
  · exact absurd rfl h2

@[simp, grind =] theorem deltaForm_self_index {ι : Type*} (b : Module.Basis ι R P) (i : ι) :
    deltaForm b i i = 0 := by ext x y; simp [deltaForm_apply]
@[grind =] theorem deltaForm_self_apply {ι : Type*} (b : Module.Basis ι R P) (i j : ι)
    (x : P) : deltaForm b i j x x = 0 := by simp only [deltaForm_apply]; ring
theorem deltaForm_skew {ι : Type*} (b : Module.Basis ι R P) (i j : ι) (x y : P) :
    deltaForm b i j x y = -deltaForm b i j y x := by simp only [deltaForm_apply]; ring
theorem deltaForm_swap {ι : Type*} (b : Module.Basis ι R P) (i j : ι) :
    deltaForm b j i = -deltaForm b i j := by
  ext x y; simp only [deltaForm_apply, LinearMap.neg_apply]; ring

/-- The submodule $\Lambda^2(\mathcal{P}, R) := \mathrm{span}_R\{\Delta_{i,j} : i < j\}$ of
bilinear forms on $\mathcal{P}$ with respect to `b : Module.Basis (Fin n) R P`. -/
noncomputable def extFormsSpan {n : ℕ} (b : Module.Basis (Fin n) R P) :
    Submodule R (P →ₗ[R] P →ₗ[R] R) :=
  Submodule.span R {B | ∃ i j : Fin n, i < j ∧ B = deltaForm b i j}

theorem deltaForm_mem_extFormsSpan {n : ℕ} (b : Module.Basis (Fin n) R P) {i j : Fin n}
    (hij : i < j) : deltaForm b i j ∈ extFormsSpan b :=
  Submodule.subset_span ⟨i, j, hij, rfl⟩

private theorem sum_bilinear_apply {α β : Type*} (s : Finset α) (t : α → Finset β)
    (c : α → β → R) (f : α → β → (P →ₗ[R] P →ₗ[R] R)) (x y : P) :
    (∑ i ∈ s, ∑ j ∈ t i, c i j • f i j) x y = ∑ i ∈ s, ∑ j ∈ t i, c i j * f i j x y := by
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]

private theorem sum_deltaForm_lt_apply {n : ℕ} (b : Module.Basis (Fin n) R P)
    (c : Fin n → Fin n → R) {p q : Fin n} (hpq : p < q) :
    (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j),
      c i j • deltaForm b i j) (b p) (b q) = c p q := by
  rw [sum_bilinear_apply, Finset.sum_eq_single p]
  · rw [Finset.sum_eq_single q]
    · rw [deltaForm_basis_same_left b hpq.ne, mul_one]
    · intro j hj hjq
      rw [deltaForm_basis_apply b (Finset.mem_filter.mp hj).2.ne]
      split_ifs with h1 h2
      · exact absurd (Prod.mk.inj h1).2 hjq
      · exact absurd (Prod.mk.inj h2).1 hpq.ne
      · exact mul_zero _
    · intro hq; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ q, hpq⟩) hq
  · intro i _ hip
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hij : i < j := (Finset.mem_filter.mp hj).2
    rw [deltaForm_basis_apply b hij.ne]
    split_ifs with h1 h2
    · exact absurd (Prod.mk.inj h1).1 hip
    · rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩; exact absurd hpq (lt_asymm hij)
    · exact mul_zero _
  · intro hp; exact absurd (Finset.mem_univ p) hp

/-- Uniqueness of coefficients in the $\Delta_{i,j}$ ($i < j$) expansion of a form in
$\Lambda^2(\mathcal{P}, R)$. -/
theorem sum_deltaForm_coeff_eq {n : ℕ} (b : Module.Basis (Fin n) R P)
    (c : Fin n → Fin n → R) {p q : Fin n} (hpq : p < q) :
    (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j),
      c i j • deltaForm b i j) (b p) (b q) = c p q :=
  sum_deltaForm_lt_apply b c hpq

/-- Every alternating bilinear form $B : \mathcal{P} \times \mathcal{P} \to R$ expands as
$\sum_{i < j} B(e_i, e_j)\,\Delta_{i,j}$. -/
theorem altForm_eq_sum_deltaForm {n : ℕ} (b : Module.Basis (Fin n) R P)
    (B : P →ₗ[R] P →ₗ[R] R) (halt : ∀ x : P, B x x = 0) :
    B = ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j),
      B (b i) (b j) • deltaForm b i j := by
  have hskew : ∀ x y : P, B y x = -B x y := fun x y ↦ by
    have hxy := halt (x + y)
    simp only [map_add, LinearMap.add_apply, halt, zero_add, add_zero] at hxy
    exact eq_neg_of_add_eq_zero_left hxy
  refine b.ext fun l ↦ b.ext fun m ↦ ?_
  rcases lt_trichotomy l m with hlm | rfl | hml
  · exact (sum_deltaForm_lt_apply b (fun i j ↦ B (b i) (b j)) hlm).symm
  · rw [halt, sum_bilinear_apply]; symm
    exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
      rw [deltaForm_self_apply, mul_zero]
  · have hswap :
        (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j),
          B (b i) (b j) • deltaForm b i j) (b l) (b m) =
        -((∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j),
          B (b i) (b j) • deltaForm b i j) (b m) (b l)) := by
      simp only [sum_bilinear_apply, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [deltaForm_skew b i j (b l) (b m), mul_neg]
    rw [hswap, sum_deltaForm_lt_apply b (fun i j ↦ B (b i) (b j)) hml, ← hskew]

/-- Every alternating bilinear form belongs to $\Lambda^2(\mathcal{P}, R)$, and conversely. -/
theorem mem_extFormsSpan_iff_forall_self_eq_zero {n : ℕ} (b : Module.Basis (Fin n) R P)
    (B : P →ₗ[R] P →ₗ[R] R) :
    B ∈ extFormsSpan b ↔ ∀ x : P, B x x = 0 := by
  constructor
  · intro hB x
    induction hB using Submodule.span_induction with
    | mem g hg => rcases hg with ⟨i, j, _, rfl⟩; exact deltaForm_self_apply b i j x
    | zero => rfl
    | add _ _ _ _ ih₁ ih₂ => simp [ih₁, ih₂]
    | smul _ _ _ ih => simp [ih]
  · intro halt
    rw [altForm_eq_sum_deltaForm b B halt]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j hj ↦
      Submodule.smul_mem _ _ (deltaForm_mem_extFormsSpan b (Finset.mem_filter.mp hj).2)

/-- `i`-th coordinate bilinear form $B_i(x, y) := e_i^*(\theta(x, y))$ with respect to `b`. -/
noncomputable def coordForm {ι : Type*} (b : Module.Basis ι R P)
    (θ : P →ₗ[R] P →ₗ[R] P) (i : ι) : P →ₗ[R] P →ₗ[R] R :=
  θ.compr₂ (b.coord i)

@[simp, grind =] theorem coordForm_apply {ι : Type*} (b : Module.Basis ι R P)
    (θ : P →ₗ[R] P →ₗ[R] P) (i : ι) (x y : P) :
    coordForm b θ i x y = b.coord i (θ x y) := rfl

/-- Assemble an `R`-bilinear map $\theta = (B_0, \dots, B_{n-1})$ from coordinate bilinear forms. -/
noncomputable def mkCocycle {ι : Type*} [Fintype ι] (b : Module.Basis ι R P)
    (B : ι → (P →ₗ[R] P →ₗ[R] R)) : P →ₗ[R] P →ₗ[R] P :=
  LinearMap.mk₂ R (fun x y ↦ ∑ i, B i x y • b i)
    (fun _ _ _ ↦ by simp only [LinearMap.map_add₂, add_smul, Finset.sum_add_distrib])
    (fun _ _ _ ↦ by simp only [LinearMap.map_smul₂, smul_eq_mul, mul_smul, Finset.smul_sum])
    (fun _ _ _ ↦ by simp only [map_add, add_smul, Finset.sum_add_distrib])
    (fun _ _ _ ↦ by simp only [map_smul, smul_eq_mul, mul_smul, Finset.smul_sum])

@[simp, grind =] theorem mkCocycle_apply {ι : Type*} [Fintype ι] (b : Module.Basis ι R P)
    (B : ι → (P →ₗ[R] P →ₗ[R] R)) (x y : P) : mkCocycle b B x y = ∑ i, B i x y • b i := rfl

@[simp, grind =] theorem coordForm_mkCocycle {ι : Type*} [Fintype ι] (b : Module.Basis ι R P)
    (B : ι → (P →ₗ[R] P →ₗ[R] R)) (i : ι) : coordForm b (mkCocycle b B) i = B i := by
  classical
  ext x y
  rw [coordForm_apply, mkCocycle_apply, map_sum]
  simp only [map_smul, Module.Basis.coord_apply, Module.Basis.repr_self, smul_eq_mul,
    Finsupp.single_apply, mul_boole, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Every bilinear map $\theta$ decomposes as $\theta(x, y) = \sum_i B_i(x, y) e_i$. -/
theorem eq_mkCocycle_coordForm {ι : Type*} [Fintype ι] (b : Module.Basis ι R P)
    (θ : P →ₗ[R] P →ₗ[R] P) : θ = mkCocycle b (coordForm b θ) :=
  LinearMap.ext₂ fun x y ↦ (b.sum_repr (θ x y)).symm

theorem sum_coordForm_smul {ι : Type*} [Fintype ι] (b : Module.Basis ι R P)
    (θ : P →ₗ[R] P →ₗ[R] P) (x y : P) : ∑ i, coordForm b θ i x y • b i = θ x y :=
  b.sum_repr (θ x y)

/-- Concrete $4$-component constructor $\theta = (B_1, B_2, B_3, B_4)$ on a $4$-dimensional
algebra with basis `b : Module.Basis (Fin 4) R P`. -/
noncomputable def mkCocycle4 (b : Module.Basis (Fin 4) R P)
    (B₁ B₂ B₃ B₄ : P →ₗ[R] P →ₗ[R] R) : P →ₗ[R] P →ₗ[R] P :=
  mkCocycle b ![B₁, B₂, B₃, B₄]

theorem mkCocycle4_apply (b : Module.Basis (Fin 4) R P)
    (B₁ B₂ B₃ B₄ : P →ₗ[R] P →ₗ[R] R) (x y : P) :
    mkCocycle4 b B₁ B₂ B₃ B₄ x y =
      B₁ x y • b 0 + B₂ x y • b 1 + B₃ x y • b 2 + B₄ x y • b 3 := by
  simp [mkCocycle4, mkCocycle_apply, Fin.sum_univ_four]

@[simp, grind =] theorem coordForm_mkCocycle4_zero (b : Module.Basis (Fin 4) R P)
    (B₁ B₂ B₃ B₄ : P →ₗ[R] P →ₗ[R] R) : coordForm b (mkCocycle4 b B₁ B₂ B₃ B₄) 0 = B₁ := by
  simp [mkCocycle4]
@[simp, grind =] theorem coordForm_mkCocycle4_one (b : Module.Basis (Fin 4) R P)
    (B₁ B₂ B₃ B₄ : P →ₗ[R] P →ₗ[R] R) : coordForm b (mkCocycle4 b B₁ B₂ B₃ B₄) 1 = B₂ := by
  simp [mkCocycle4]
@[simp, grind =] theorem coordForm_mkCocycle4_two (b : Module.Basis (Fin 4) R P)
    (B₁ B₂ B₃ B₄ : P →ₗ[R] P →ₗ[R] R) : coordForm b (mkCocycle4 b B₁ B₂ B₃ B₄) 2 = B₃ := by
  simp [mkCocycle4]
@[simp, grind =] theorem coordForm_mkCocycle4_three (b : Module.Basis (Fin 4) R P)
    (B₁ B₂ B₃ B₄ : P →ₗ[R] P →ₗ[R] R) : coordForm b (mkCocycle4 b B₁ B₂ B₃ B₄) 3 = B₄ := by
  simp [mkCocycle4]

end ExteriorForms

section CoordTransform

variable {R P : Type*} [CommRing R] [NonUnitalCommRing P] [Module R P]

/-- Coordinate transformation formula for $\theta * \phi$: if $\phi^{-1}$ has matrix $(b_{ij})$ in
basis `b`, then $B_i'(x, y) = \sum_j b_{ij}\, B_j(\phi(x), \phi(y))$. -/
theorem coordForm_actCocycle {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι R P) (θ : P →ₗ[R] P →ₗ[R] P) (φ : P ≃ₙₐ[R] P) (i : ι) (x y : P) :
    coordForm b (actCocycle θ φ) i x y =
      ∑ j, LinearMap.toMatrix b b (NonAssocAlgebra.toLinearEquiv φ.symm).toLinearMap i j *
        coordForm b θ j (φ x) (φ y) := by
  have hmat := congrFun
    (LinearMap.toMatrix_mulVec_repr b b (NonAssocAlgebra.toLinearEquiv φ.symm).toLinearMap
      (θ (φ x) (φ y))) i
  rw [Matrix.mulVec, dotProduct] at hmat; exact hmat.symm

/-- Bilinear-form version of the coordinate transformation formula:
$B_i' = \sum_j b_{ij}\, (\phi^t B_j \phi)$. -/
theorem coordForm_actCocycle_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι R P) (θ : P →ₗ[R] P →ₗ[R] P) (φ : P ≃ₙₐ[R] P) (i : ι) :
    coordForm b (actCocycle θ φ) i =
      ∑ j, LinearMap.toMatrix b b (NonAssocAlgebra.toLinearEquiv φ.symm).toLinearMap i j •
        (coordForm b θ j).compl₁₂ (NonAssocAlgebra.toLinearEquiv φ).toLinearMap
          (NonAssocAlgebra.toLinearEquiv φ).toLinearMap := by
  ext x y; rw [coordForm_actCocycle]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.compl₁₂_apply, smul_eq_mul]
  rfl

end CoordTransform

/-! ### 9. Remark 2.3: Normalizing nonzero $1 \times 2$ row vectors over a field -/

section RemarkOneZero

/-- Over any field `F`, for any nonzero $1 \times 2$ matrix
$X = \begin{pmatrix} \alpha & \beta \end{pmatrix} \in \mathcal{M}_{1 \times 2}(F)$, there exists
$A \in \mathrm{GL}_2(F)$ such that $X A = \begin{pmatrix} 1 & 0 \end{pmatrix}$. -/
theorem exists_gl2_row_mul_eq_one_zero {F : Type*} [Field F]
    (X : Matrix (Fin 1) (Fin 2) F) (hX : X ≠ 0) :
    ∃ A : Matrix.GeneralLinearGroup (Fin 2) F, X * A.1 = Matrix.of ![![1, 0]] := by
  set α : F := X 0 0
  set β : F := X 0 1
  by_cases hα : α ≠ 0
  · refine ⟨⟨!![α⁻¹, -β; 0, α], !![α, β; 0, α⁻¹], ?_, ?_⟩, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hα]
      ring
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hα]
      ring
    · ext i j; fin_cases i; fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, α, β, hα]
      ring
  · push Not at hα
    have hβ : β ≠ 0 := fun hβ0 ↦ hX <| by
      ext i j; fin_cases i; fin_cases j
      · exact hα
      · exact hβ0
    refine ⟨⟨!![0, 1; β⁻¹, 0], !![0, β; 1, 0], ?_, ?_⟩, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hβ]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hβ]
    · ext i j; fin_cases i; fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, α, β, hα, hβ]

/-- Over any field `F`, for any nonzero $1 \times 2$ matrix $X \in \mathcal{M}_{1 \times 2}(F)$,
there exists $A \in \mathcal{M}_{2 \times 2}(F)$ with `IsUnit A.det` such that
$X A = \begin{pmatrix} 1 & 0 \end{pmatrix}$. -/
theorem exists_invertible_twoByTwo_row_mul_eq_one_zero {F : Type*} [Field F]
    (X : Matrix (Fin 1) (Fin 2) F) (hX : X ≠ 0) :
    ∃ A : Matrix (Fin 2) (Fin 2) F, IsUnit A.det ∧ X * A = Matrix.of ![![1, 0]] := by
  obtain ⟨A, hA⟩ := exists_gl2_row_mul_eq_one_zero X hX
  exact ⟨A.1, (Matrix.isUnit_iff_isUnit_det A.1).mp A.isUnit, hA⟩

end RemarkOneZero

end Papers.arxiv_2410_07957
