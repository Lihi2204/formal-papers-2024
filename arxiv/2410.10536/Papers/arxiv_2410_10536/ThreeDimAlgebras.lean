module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhikhareva Ekaterina Sergeevna,
   "Three-dimensional Lie algebras admitting regular semisimple algebraic Nijenhuis operators",
   arXiv:2410.10536, https://arxiv.org/abs/2410.10536v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Lie.Abelian
public import Mathlib.Algebra.Lie.Classical
public import Mathlib.Algebra.Lie.Nilpotent
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TauCeti.Algebra.Lie.Heisenberg.Basic
public import TauCeti.Algebra.Lie.Orthogonal.CrossProduct

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Three-Dimensional Real and Complex Bianchi Lie Algebras

Defines the explicit three-dimensional real Lie algebras $\mathfrak{a}_{3,1}, \dots,
\mathfrak{a}_{3,8}$ and complex Lie algebras $\mathfrak{b}_{3,1}, \dots, \mathfrak{b}_{3,6}$ from
Section 2 of:

* Zhikhareva Ekaterina Sergeevna,
  *Three-dimensional Lie algebras admitting regular semisimple algebraic Nijenhuis operators*,
  `arXiv:2410.10536` (2024).

All algebras are built uniformly via `Bianchi3 K S hS`, the Lie algebra structure on `Fin 3 → K`
determined by a `3 × 3` structure matrix `S : Matrix (Fin 3) (Fin 3) K` via
`⁅u, v⁆ = S *ᵥ (u ⨯₃ v)`, which satisfies the Jacobi identity if and only if
`S *ᵥ skewVec S = 0`.

We establish:
1. Canonical `LieEquiv` isomorphisms linking the paper's list to standard `Mathlib`/`TauCeti`
   Lie algebras:
   - $\mathfrak{a}_{3,2} \simeq \mathfrak{heis}_3(\mathbb{R})$ (`TauCeti.heisenberg ℝ`),
   - $\mathfrak{a}_{3,3} \simeq \mathfrak{so}(3, \mathbb{R})$
     (`LieAlgebra.Orthogonal.so (Fin 3) ℝ`),
   - $\mathfrak{a}_{3,4} \simeq \mathfrak{sl}(2, \mathbb{R})$
     (`LieAlgebra.SpecialLinear.sl (Fin 2) ℝ`),
   - $\mathfrak{b}_{3,2} \simeq \mathfrak{heis}_3(\mathbb{C})$,
   - $\mathfrak{b}_{3,3} \simeq \mathfrak{so}(3, \mathbb{C}) \simeq \mathfrak{sl}(2, \mathbb{C})$.
2. Parameter-sign symmetries $\mathfrak{a}_{3,7}(a) \simeq \mathfrak{a}_{3,7}(-a)$,
   $\mathfrak{a}_{3,8}(b) \simeq \mathfrak{a}_{3,8}(-b)$, and
   $\mathfrak{b}_{3,6}(a) \simeq \mathfrak{b}_{3,6}(-a)$.
3. Abelianness of $\mathfrak{a}_{3,1}, \mathfrak{b}_{3,1}$ and non-abelianness of
   $\mathfrak{a}_{3,2}, \dots, \mathfrak{a}_{3,8}$ and
   $\mathfrak{b}_{3,2}, \dots, \mathfrak{b}_{3,6}$.
4. Coordinate isomorphism `lieEquivBianchi3OfBasis` from any 3-dimensional Lie algebra equipped
   with a basis `b : Module.Basis (Fin 3) K L` to `Bianchi3 K S hS`.

## Main declarations

* `Papers.arxiv_2410_10536.skewVec`, `Papers.arxiv_2410_10536.IsJacobiMatrix`,
  `Papers.arxiv_2410_10536.jacobi_mulVec_cross`, `Papers.arxiv_2410_10536.Bianchi3`.
* `Papers.arxiv_2410_10536.A31`, ..., `Papers.arxiv_2410_10536.A38`: real Bianchi algebras.
* `Papers.arxiv_2410_10536.B31`, ..., `Papers.arxiv_2410_10536.B36`: complex Bianchi algebras.
* `Papers.arxiv_2410_10536.a33EquivSo3`, `Papers.arxiv_2410_10536.a34EquivSl2`,
  `Papers.arxiv_2410_10536.a32EquivHeisenberg`, `Papers.arxiv_2410_10536.b33EquivSo3`,
  `Papers.arxiv_2410_10536.b33EquivSl2`, `Papers.arxiv_2410_10536.b32EquivHeisenberg`.
* `Papers.arxiv_2410_10536.a37NegEquiv`, `Papers.arxiv_2410_10536.a38NegEquiv`,
  `Papers.arxiv_2410_10536.b36NegEquiv`.
* `Papers.arxiv_2410_10536.lieEquivBianchi3OfBasis`.

## Source correspondence

* Section 2 (`\label{sec2}`, `main.tex:150-172`, `main.tex:211-227`): real and complex Bianchi
  lists `A31`–`A38` and `B31`–`B36`, and the classical identifications `a33EquivSo3`,
  `a34EquivSl2`, `b33EquivSo3`, `b33EquivSl2`.

## Formalization Notes

* Section 2 (`main.tex:153-154`): the prose remarks that distinct real values of $a$ for
  $\mathfrak{a}_{3,7}(a)$ and $b$ for $\mathfrak{a}_{3,8}(b)$ always yield non-isomorphic Lie
  algebras; in fact `a37NegEquiv` and `a38NegEquiv` prove
  $\mathfrak{a}_{3,7}(a) \simeq \mathfrak{a}_{3,7}(-a)$ and
  $\mathfrak{a}_{3,8}(b) \simeq \mathfrak{a}_{3,8}(-b)$.
-/

public section

namespace Papers.arxiv_2410_10536

open Matrix
open scoped Matrix

/-! ### 1. General Structure-Matrix Model for 3-Dimensional Lie Algebras -/

section StructureMatrix

variable {K : Type*} [CommRing K]

/-- The skew-symmetry vector associated to a `3 × 3` structure matrix `S`:
`![S 2 1 - S 1 2, S 0 2 - S 2 0, S 1 0 - S 0 1]`. -/
def skewVec (S : Matrix (Fin 3) (Fin 3) K) : Fin 3 → K :=
  ![S 2 1 - S 1 2, S 0 2 - S 2 0, S 1 0 - S 0 1]

/-- Evaluation of `skewVec` at index `0`. -/
@[simp] theorem skewVec_zero (S : Matrix (Fin 3) (Fin 3) K) : skewVec S 0 = S 2 1 - S 1 2 := by
  rfl

/-- Evaluation of `skewVec` at index `1`. -/
@[simp] theorem skewVec_one (S : Matrix (Fin 3) (Fin 3) K) : skewVec S 1 = S 0 2 - S 2 0 := by
  rfl

/-- Evaluation of `skewVec` at index `2`. -/
@[simp] theorem skewVec_two (S : Matrix (Fin 3) (Fin 3) K) : skewVec S 2 = S 1 0 - S 0 1 := by
  rfl

/-- The Jacobi identity condition for the bracket `⁅u, v⁆ = S *ᵥ (u ⨯₃ v)` on `Fin 3 → K`:
`S *ᵥ skewVec S = 0`. -/
def IsJacobiMatrix (S : Matrix (Fin 3) (Fin 3) K) : Prop :=
  S *ᵥ skewVec S = 0

/-- Definitional unfolding of `IsJacobiMatrix`. -/
theorem isJacobiMatrix_def (S : Matrix (Fin 3) (Fin 3) K) :
    IsJacobiMatrix S = (S *ᵥ skewVec S = 0) := by
  rfl

/-- Key algebraic identity: for any `3 × 3` matrix `S` and `u, v, w : Fin 3 → K`, the Jacobi
expression for `bracket u v := S *ᵥ (u ⨯₃ v)` equals
`det (Matrix.of ![u, v, w]) • (S *ᵥ skewVec S)`. -/
theorem jacobi_mulVec_cross (S : Matrix (Fin 3) (Fin 3) K) (u v w : Fin 3 → K) :
    S *ᵥ (u ⨯₃ (S *ᵥ (v ⨯₃ w))) + S *ᵥ (v ⨯₃ (S *ᵥ (w ⨯₃ u))) + S *ᵥ (w ⨯₃ (S *ᵥ (u ⨯₃ v))) =
      Matrix.det (Matrix.of ![u, v, w]) • (S *ᵥ skewVec S) := by
  ext i
  rw [Pi.add_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.det_fin_three]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, cross_apply, skewVec, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  ring

end StructureMatrix

/-- Carrier type for the 3-dimensional Lie algebra over `K` with structure matrix `S`
(where the columns of `S` are `⁅e₂, e₃⁆`, `⁅e₃, e₁⁆`, `⁅e₁, e₂⁆`, i.e.,
`⁅u, v⁆ = S *ᵥ (u ⨯₃ v)`). -/
@[ext]
structure Bianchi3 (K : Type*) [CommRing K] (S : Matrix (Fin 3) (Fin 3) K)
    (hS : IsJacobiMatrix S) where
  /-- Coordinate vector in `Fin 3 → K`. -/
  val : Fin 3 → K

namespace Bianchi3

variable {K : Type*} [CommRing K] {S : Matrix (Fin 3) (Fin 3) K} {hS : IsJacobiMatrix S}

instance instAddCommGroup : AddCommGroup (Bianchi3 K S hS) where
  add x y := ⟨x.val + y.val⟩
  zero := ⟨0⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul n x := ⟨n • x.val⟩
  add_assoc x y z := by ext i; exact add_assoc _ _ _
  zero_add x := by ext i; exact zero_add _
  add_zero x := by ext i; exact add_zero _
  nsmul_zero x := by ext i; exact zero_nsmul _
  nsmul_succ n x := by ext i; exact succ_nsmul _ _
  zsmul_zero' x := by ext i; exact zero_zsmul _
  zsmul_succ' n x := by
    ext i
    change ((n.succ : ℤ) • x.val) i = ((n : ℤ) • x.val + x.val) i
    rw [Nat.cast_succ, add_zsmul, one_zsmul]
  zsmul_neg' n x := by
    ext i
    change (Int.negSucc n • x.val) i = -(((n.succ : ℤ) • x.val) i)
    rw [negSucc_zsmul, Pi.neg_apply, natCast_zsmul]
  neg_add_cancel x := by ext i; exact neg_add_cancel _
  add_comm x y := by ext i; exact add_comm _ _
  sub_eq_add_neg x y := by ext i; exact sub_eq_add_neg _ _

instance instModule : Module K (Bianchi3 K S hS) where
  smul c x := ⟨c • x.val⟩
  one_smul x := by ext i; exact one_smul K (x.val i)
  mul_smul c d x := by ext i; exact mul_smul c d (x.val i)
  smul_zero c := by ext i; exact smul_zero c
  smul_add c x y := by ext i; exact smul_add c (x.val i) (y.val i)
  add_smul c d x := by ext i; exact add_smul c d (x.val i)
  zero_smul x := by ext i; exact zero_smul K (x.val i)

/-- Coordinate access for addition. -/
@[simp] theorem val_add (x y : Bianchi3 K S hS) : (x + y).val = x.val + y.val := by rfl
/-- Coordinate access for zero. -/
@[simp] theorem val_zero : (0 : Bianchi3 K S hS).val = 0 := by rfl
/-- Coordinate access for negation. -/
@[simp] theorem val_neg (x : Bianchi3 K S hS) : (-x).val = -x.val := by rfl
/-- Coordinate access for subtraction. -/
@[simp] theorem val_sub (x y : Bianchi3 K S hS) : (x - y).val = x.val - y.val := by rfl
/-- Coordinate access for scalar multiplication. -/
@[simp] theorem val_smul (c : K) (x : Bianchi3 K S hS) : (c • x).val = c • x.val := by rfl

instance instLieRing : LieRing (Bianchi3 K S hS) where
  bracket x y := ⟨S *ᵥ (x.val ⨯₃ y.val)⟩
  add_lie x y z := by
    ext i
    change (S *ᵥ ((x.val + y.val) ⨯₃ z.val)) i = _
    rw [LinearMap.map_add₂, Matrix.mulVec_add]
    rfl
  lie_add x y z := by
    ext i
    change (S *ᵥ (x.val ⨯₃ (y.val + z.val))) i = _
    rw [map_add, Matrix.mulVec_add]
    rfl
  lie_self x := by
    ext i
    change (S *ᵥ (x.val ⨯₃ x.val)) i = 0
    simp
  leibniz_lie x y z := by
    ext i
    have hjac := jacobi_mulVec_cross S x.val y.val z.val
    rw [isJacobiMatrix_def] at hS
    rw [hS, smul_zero] at hjac
    have hsub1 : S *ᵥ (y.val ⨯₃ (S *ᵥ (z.val ⨯₃ x.val))) =
        -(S *ᵥ (y.val ⨯₃ (S *ᵥ (x.val ⨯₃ z.val)))) := by
      rw [← cross_anticomm x.val z.val, Matrix.mulVec_neg, map_neg, Matrix.mulVec_neg]
    have hsub2 : S *ᵥ (z.val ⨯₃ (S *ᵥ (x.val ⨯₃ y.val))) =
        -(S *ᵥ ((S *ᵥ (x.val ⨯₃ y.val)) ⨯₃ z.val)) := by
      rw [← cross_anticomm (S *ᵥ (x.val ⨯₃ y.val)) z.val, Matrix.mulVec_neg]
    rw [hsub1, hsub2] at hjac
    have h1 :
        S *ᵥ (x.val ⨯₃ (S *ᵥ (y.val ⨯₃ z.val))) =
          S *ᵥ ((S *ᵥ (x.val ⨯₃ y.val)) ⨯₃ z.val) +
            S *ᵥ (y.val ⨯₃ (S *ᵥ (x.val ⨯₃ z.val))) := by
      have h0 : S *ᵥ (x.val ⨯₃ (S *ᵥ (y.val ⨯₃ z.val))) -
          (S *ᵥ ((S *ᵥ (x.val ⨯₃ y.val)) ⨯₃ z.val) +
            S *ᵥ (y.val ⨯₃ (S *ᵥ (x.val ⨯₃ z.val)))) = 0 := by
        convert hjac using 1
        abel
      exact sub_eq_zero.mp h0
    exact congrFun h1 i

/-- Coordinate formula for the Lie bracket on `Bianchi3 K S hS`. -/
@[simp]
theorem val_bracket (x y : Bianchi3 K S hS) : ⁅x, y⁆.val = S *ᵥ (x.val ⨯₃ y.val) := by
  rfl

instance instLieAlgebra : LieAlgebra K (Bianchi3 K S hS) where
  lie_smul c x y := by
    ext i
    simp [val_bracket, val_smul, Matrix.mulVec_smul]

/-- The canonical linear equivalence `Bianchi3 K S hS ≃ₗ[K] (Fin 3 → K)`. -/
def equivFun : Bianchi3 K S hS ≃ₗ[K] (Fin 3 → K) where
  toFun := Bianchi3.val
  invFun := Bianchi3.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Evaluation of `equivFun`. -/
@[simp] theorem equivFun_apply (x : Bianchi3 K S hS) : equivFun x = x.val := by rfl
/-- Evaluation of `equivFun.symm`. -/
@[simp] theorem equivFun_symm_apply (v : Fin 3 → K) :
    (equivFun (S := S) (hS := hS)).symm v = ⟨v⟩ := by rfl

/-- The standard basis `(η₁, η₂, η₃)` of `Bianchi3 K S hS` (indexed by `Fin 3`, with `0, 1, 2`
corresponding to `η₁, η₂, η₃`). -/
noncomputable def stdBasis : Module.Basis (Fin 3) K (Bianchi3 K S hS) :=
  (Pi.basisFun K (Fin 3)).map equivFun.symm

/-- Coordinate vector of `stdBasis i`. -/
@[simp]
theorem val_stdBasis (i : Fin 3) :
    (stdBasis (S := S) (hS := hS) i).val = Pi.single i (1 : K) := by
  simp [stdBasis, Pi.basisFun_apply]

/-- Coordinate representation in `stdBasis`. -/
@[simp]
theorem stdBasis_repr (x : Bianchi3 K S hS) (i : Fin 3) :
    (stdBasis (S := S) (hS := hS)).repr x i = x.val i := by
  simp [stdBasis]

/-- `Bianchi3 K S hS` has rank `3` over any field `K`. -/
theorem finrank_eq_three {F : Type*} [Field F] {S : Matrix (Fin 3) (Fin 3) F}
    {hS : IsJacobiMatrix S} : Module.finrank F (Bianchi3 F S hS) = 3 := by
  rw [Module.finrank_eq_card_basis (stdBasis (S := S) (hS := hS)), Fintype.card_fin]

/-- Basis bracket `[η₁, η₂]` equals column `2` of `S`. -/
theorem bracket_stdBasis_01 :
    ⁅(stdBasis (S := S) (hS := hS) 0 : Bianchi3 K S hS),
      (stdBasis (S := S) (hS := hS) 1 : Bianchi3 K S hS)⁆ = ⟨fun i ↦ S i 2⟩ := by
  ext i
  simp [val_bracket, cross_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Basis bracket `[η₂, η₃]` equals column `0` of `S`. -/
theorem bracket_stdBasis_12 :
    ⁅(stdBasis (S := S) (hS := hS) 1 : Bianchi3 K S hS),
      (stdBasis (S := S) (hS := hS) 2 : Bianchi3 K S hS)⁆ = ⟨fun i ↦ S i 0⟩ := by
  ext i
  simp [val_bracket, cross_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Basis bracket `[η₃, η₁]` equals column `1` of `S`. -/
theorem bracket_stdBasis_20 :
    ⁅(stdBasis (S := S) (hS := hS) 2 : Bianchi3 K S hS),
      (stdBasis (S := S) (hS := hS) 0 : Bianchi3 K S hS)⁆ = ⟨fun i ↦ S i 1⟩ := by
  ext i
  simp [val_bracket, cross_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Building a Lie equivalence between two `Bianchi3` algebras from an invertible matrix `P`
satisfying `P *ᵥ (S₁ *ᵥ (u ⨯₃ v)) = S₂ *ᵥ ((P *ᵥ u) ⨯₃ (P *ᵥ v))`. -/
def lieEquivOfMatrix {S₁ S₂ : Matrix (Fin 3) (Fin 3) K}
    {hS₁ : IsJacobiMatrix S₁} {hS₂ : IsJacobiMatrix S₂}
    (P Q : Matrix (Fin 3) (Fin 3) K) (hPQ : P * Q = 1) (hQP : Q * P = 1)
    (hbr : ∀ u v : Fin 3 → K, P *ᵥ (S₁ *ᵥ (u ⨯₃ v)) = S₂ *ᵥ ((P *ᵥ u) ⨯₃ (P *ᵥ v))) :
    Bianchi3 K S₁ hS₁ ≃ₗ⁅K⁆ Bianchi3 K S₂ hS₂ where
  toFun x := ⟨P *ᵥ x.val⟩
  invFun y := ⟨Q *ᵥ y.val⟩
  left_inv x := by ext i; simp [Matrix.mulVec_mulVec, hQP]
  right_inv y := by ext i; simp [Matrix.mulVec_mulVec, hPQ]
  map_add' x y := by ext i; simp [Matrix.mulVec_add]
  map_smul' c x := by ext i; simp [val_smul, Matrix.mulVec_smul]
  map_lie' {x y} := by ext i; exact congrFun (hbr x.val y.val) i

/-- Coordinate evaluation of `lieEquivOfMatrix`. -/
@[simp]
theorem val_lieEquivOfMatrix {S₁ S₂ : Matrix (Fin 3) (Fin 3) K}
    {hS₁ : IsJacobiMatrix S₁} {hS₂ : IsJacobiMatrix S₂}
    (P Q : Matrix (Fin 3) (Fin 3) K) (hPQ : P * Q = 1) (hQP : Q * P = 1)
    (hbr : ∀ u v : Fin 3 → K, P *ᵥ (S₁ *ᵥ (u ⨯₃ v)) = S₂ *ᵥ ((P *ᵥ u) ⨯₃ (P *ᵥ v)))
    (x : Bianchi3 K S₁ hS₁) :
    (lieEquivOfMatrix (hS₁ := hS₁) (hS₂ := hS₂) P Q hPQ hQP hbr x).val = P *ᵥ x.val := by
  rfl

end Bianchi3

/-! ### 2. The Paper's Lists of Real and Complex 3-Dimensional Lie Algebras -/

section BianchiLists

/-- Structure matrix for the abelian 3-dimensional Lie algebra (`I`: $\mathfrak{a}_{3,1}$ /
$\mathfrak{b}_{3,1}$). -/
def matAbelian (K : Type*) [CommRing K] : Matrix (Fin 3) (Fin 3) K := 0

/-- Structure matrix for the Heisenberg 3-dimensional Lie algebra (`II`: $\mathfrak{a}_{3,2}$ /
$\mathfrak{b}_{3,2}$), with `⁅η₂, η₃⁆ = η₁`. -/
def matHeis (K : Type*) [CommRing K] : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0

/-- Structure matrix for `IX` ($\mathfrak{a}_{3,3} \simeq \mathfrak{so}(3,\mathbb{R})$ /
$\mathfrak{b}_{3,3} \simeq \mathfrak{so}(3,\mathbb{C})$):
`⁅η₁, η₂⁆ = η₃`, `⁅η₂, η₃⁆ = η₁`, `⁅η₃, η₁⁆ = η₂`. -/
def matSO3 (K : Type*) [CommRing K] : Matrix (Fin 3) (Fin 3) K := 1

/-- Structure matrix for `VIII` ($\mathfrak{a}_{3,4} \simeq \mathfrak{sl}(2,\mathbb{R})$):
`⁅η₁, η₂⁆ = -η₃`, `⁅η₂, η₃⁆ = η₁`, `⁅η₃, η₁⁆ = η₂`. -/
def matSL2 (K : Type*) [CommRing K] : Matrix (Fin 3) (Fin 3) K :=
  Matrix.diagonal ![1, 1, -1]

/-- Structure matrix for `V` ($\mathfrak{a}_{3,5}$ / $\mathfrak{b}_{3,4}$):
`⁅η₁, η₂⁆ = η₂`, `⁅η₃, η₁⁆ = -η₃`. -/
def matTypeV (K : Type*) [CommRing K] : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of fun i j ↦
    if i = 1 ∧ j = 2 then 1 else if i = 2 ∧ j = 1 then -1 else 0

/-- Structure matrix for `IV` ($\mathfrak{a}_{3,6}$ / $\mathfrak{b}_{3,5}$):
`⁅η₁, η₂⁆ = η₂ + η₃`, `⁅η₃, η₁⁆ = -η₃`. -/
def matTypeIV (K : Type*) [CommRing K] : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of fun i j ↦
    if i = 1 ∧ j = 2 then 1
    else if i = 2 ∧ j = 2 then 1
    else if i = 2 ∧ j = 1 then -1
    else 0

/-- Structure matrix for `VII` ($\mathfrak{a}_{3,7}(a)$ over `ℝ`, $\mathfrak{b}_{3,6}(a)$ over
`ℂ`): `⁅η₁, η₂⁆ = a η₂ + η₃`, `⁅η₃, η₁⁆ = η₂ - a η₃`. -/
def matTypeVII {K : Type*} [CommRing K] (a : K) : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of fun i j ↦
    if i = 1 ∧ j = 1 then 1
    else if i = 1 ∧ j = 2 then a
    else if i = 2 ∧ j = 1 then -a
    else if i = 2 ∧ j = 2 then 1
    else 0

/-- Structure matrix for `VI` ($\mathfrak{a}_{3,8}(b)$ over `ℝ`):
`⁅η₁, η₂⁆ = b η₂ - η₃`, `⁅η₃, η₁⁆ = η₂ - b η₃`. -/
def matTypeVI {K : Type*} [CommRing K] (b : K) : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of fun i j ↦
    if i = 1 ∧ j = 1 then 1
    else if i = 1 ∧ j = 2 then b
    else if i = 2 ∧ j = 1 then -b
    else if i = 2 ∧ j = 2 then -1
    else 0

/-- Definitional unfolding of `matAbelian`. -/
theorem matAbelian_def (K : Type*) [CommRing K] : matAbelian K = 0 := by rfl
/-- Entry evaluation of `matHeis`. -/
@[simp] theorem matHeis_apply (K : Type*) [CommRing K] (i j : Fin 3) :
    matHeis K i j = if i = 0 ∧ j = 0 then 1 else 0 := by rfl
/-- Definitional unfolding of `matSO3`. -/
theorem matSO3_def (K : Type*) [CommRing K] : matSO3 K = 1 := by rfl
/-- Entry evaluation of `matSL2`. -/
@[simp] theorem matSL2_apply (K : Type*) [CommRing K] (i j : Fin 3) :
    matSL2 K i j = Matrix.diagonal ![1, 1, -1] i j := by rfl
/-- Entry evaluation of `matTypeV`. -/
@[simp] theorem matTypeV_apply (K : Type*) [CommRing K] (i j : Fin 3) :
    matTypeV K i j = if i = 1 ∧ j = 2 then 1 else if i = 2 ∧ j = 1 then -1 else 0 := by rfl
/-- Entry evaluation of `matTypeIV`. -/
@[simp] theorem matTypeIV_apply (K : Type*) [CommRing K] (i j : Fin 3) :
    matTypeIV K i j =
      if i = 1 ∧ j = 2 then 1 else if i = 2 ∧ j = 2 then 1
      else if i = 2 ∧ j = 1 then -1 else 0 := by rfl
/-- Entry evaluation of `matTypeVII`. -/
@[simp] theorem matTypeVII_apply {K : Type*} [CommRing K] (a : K) (i j : Fin 3) :
    matTypeVII a i j =
      if i = 1 ∧ j = 1 then 1 else if i = 1 ∧ j = 2 then a
      else if i = 2 ∧ j = 1 then -a else if i = 2 ∧ j = 2 then 1 else 0 := by rfl
/-- Entry evaluation of `matTypeVI`. -/
@[simp] theorem matTypeVI_apply {K : Type*} [CommRing K] (b : K) (i j : Fin 3) :
    matTypeVI b i j =
      if i = 1 ∧ j = 1 then 1 else if i = 1 ∧ j = 2 then b
      else if i = 2 ∧ j = 1 then -b else if i = 2 ∧ j = 2 then -1 else 0 := by rfl

/-- `matAbelian K` satisfies the Jacobi condition. -/
theorem isJacobiMatrix_matAbelian (K : Type*) [CommRing K] :
    IsJacobiMatrix (matAbelian K) := by
  ext i; fin_cases i <;> simp [matAbelian_def, skewVec, Matrix.mulVec, dotProduct]

/-- `matHeis K` satisfies the Jacobi condition. -/
theorem isJacobiMatrix_matHeis (K : Type*) [CommRing K] :
    IsJacobiMatrix (matHeis K) := by
  ext i; fin_cases i <;> simp [skewVec, Matrix.mulVec, dotProduct]

/-- `matSO3 K` satisfies the Jacobi condition. -/
theorem isJacobiMatrix_matSO3 (K : Type*) [CommRing K] :
    IsJacobiMatrix (matSO3 K) := by
  ext i; fin_cases i <;> simp [matSO3_def, skewVec, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- `matSL2 K` satisfies the Jacobi condition. -/
theorem isJacobiMatrix_matSL2 (K : Type*) [CommRing K] :
    IsJacobiMatrix (matSL2 K) := by
  ext i; fin_cases i <;> simp [skewVec, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- `matTypeV K` satisfies the Jacobi condition. -/
theorem isJacobiMatrix_matTypeV (K : Type*) [CommRing K] :
    IsJacobiMatrix (matTypeV K) := by
  ext i; fin_cases i <;> simp [skewVec, Matrix.mulVec, dotProduct]

/-- `matTypeIV K` satisfies the Jacobi condition. -/
theorem isJacobiMatrix_matTypeIV (K : Type*) [CommRing K] :
    IsJacobiMatrix (matTypeIV K) := by
  ext i; fin_cases i <;> simp [skewVec, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- `matTypeVII a` satisfies the Jacobi condition. -/
theorem isJacobiMatrix_matTypeVII {K : Type*} [CommRing K] (a : K) :
    IsJacobiMatrix (matTypeVII a) := by
  ext i; fin_cases i <;> simp [skewVec, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- `matTypeVI b` satisfies the Jacobi condition. -/
theorem isJacobiMatrix_matTypeVI {K : Type*} [CommRing K] (b : K) :
    IsJacobiMatrix (matTypeVI b) := by
  ext i; fin_cases i <;> simp [skewVec, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Real Bianchi I ($\mathfrak{a}_{3,1}$): 3-dimensional real abelian Lie algebra. -/
abbrev A31 : Type := Bianchi3 ℝ (matAbelian ℝ) (isJacobiMatrix_matAbelian ℝ)
/-- Real Bianchi II ($\mathfrak{a}_{3,2}$): 3-dimensional real Heisenberg Lie algebra. -/
abbrev A32 : Type := Bianchi3 ℝ (matHeis ℝ) (isJacobiMatrix_matHeis ℝ)
/-- Real Bianchi IX ($\mathfrak{a}_{3,3}$): isomorphic to $\mathfrak{so}(3, \mathbb{R})$. -/
abbrev A33 : Type := Bianchi3 ℝ (matSO3 ℝ) (isJacobiMatrix_matSO3 ℝ)
/-- Real Bianchi VIII ($\mathfrak{a}_{3,4}$): isomorphic to $\mathfrak{sl}(2, \mathbb{R})$. -/
abbrev A34 : Type := Bianchi3 ℝ (matSL2 ℝ) (isJacobiMatrix_matSL2 ℝ)
/-- Real Bianchi V ($\mathfrak{a}_{3,5}$): `[η₁, η₂] = η₂`, `[η₃, η₁] = -η₃`. -/
abbrev A35 : Type := Bianchi3 ℝ (matTypeV ℝ) (isJacobiMatrix_matTypeV ℝ)
/-- Real Bianchi IV ($\mathfrak{a}_{3,6}$): `[η₁, η₂] = η₂ + η₃`, `[η₃, η₁] = -η₃`. -/
abbrev A36 : Type := Bianchi3 ℝ (matTypeIV ℝ) (isJacobiMatrix_matTypeIV ℝ)
/-- Real Bianchi VII ($\mathfrak{a}_{3,7}(a)$):
`[η₁, η₂] = a η₂ + η₃`, `[η₃, η₁] = η₂ - a η₃`. -/
abbrev A37 (a : ℝ) : Type := Bianchi3 ℝ (matTypeVII a) (isJacobiMatrix_matTypeVII a)
/-- Real Bianchi VI ($\mathfrak{a}_{3,8}(b)$):
`[η₁, η₂] = b η₂ - η₃`, `[η₃, η₁] = η₂ - b η₃`. -/
abbrev A38 (b : ℝ) : Type := Bianchi3 ℝ (matTypeVI b) (isJacobiMatrix_matTypeVI b)

/-- Complex Bianchi I ($\mathfrak{b}_{3,1}$): 3-dimensional complex abelian Lie algebra. -/
abbrev B31 : Type := Bianchi3 ℂ (matAbelian ℂ) (isJacobiMatrix_matAbelian ℂ)
/-- Complex Bianchi II ($\mathfrak{b}_{3,2}$): 3-dimensional complex Heisenberg Lie algebra. -/
abbrev B32 : Type := Bianchi3 ℂ (matHeis ℂ) (isJacobiMatrix_matHeis ℂ)
/-- Complex Bianchi IX/VIII ($\mathfrak{b}_{3,3}$):
isomorphic to $\mathfrak{so}(3, \mathbb{C}) \simeq \mathfrak{sl}(2, \mathbb{C})$. -/
abbrev B33 : Type := Bianchi3 ℂ (matSO3 ℂ) (isJacobiMatrix_matSO3 ℂ)
/-- Complex Bianchi V ($\mathfrak{b}_{3,4}$): `[η₁, η₂] = η₂`, `[η₃, η₁] = -η₃`. -/
abbrev B34 : Type := Bianchi3 ℂ (matTypeV ℂ) (isJacobiMatrix_matTypeV ℂ)
/-- Complex Bianchi IV ($\mathfrak{b}_{3,5}$): `[η₁, η₂] = η₂ + η₃`, `[η₃, η₁] = -η₃`. -/
abbrev B35 : Type := Bianchi3 ℂ (matTypeIV ℂ) (isJacobiMatrix_matTypeIV ℂ)
/-- Complex Bianchi VII/VI ($\mathfrak{b}_{3,6}(a)$):
`[η₁, η₂] = a η₂ + η₃`, `[η₃, η₁] = η₂ - a η₃`. -/
abbrev B36 (a : ℂ) : Type := Bianchi3 ℂ (matTypeVII a) (isJacobiMatrix_matTypeVII a)

/-! ### 3. Abelianness / Non-Abelianness and Parameter Symmetries -/

instance instIsLieAbelianA31 : IsLieAbelian A31 where
  trivial x y := by ext i; simp [matAbelian_def]

instance instIsLieAbelianB31 : IsLieAbelian B31 where
  trivial x y := by ext i; simp [matAbelian_def]

private theorem not_isLieAbelian_of_entry_ne_zero {K : Type*} [CommRing K]
    {S : Matrix (Fin 3) (Fin 3) K} {hS : IsJacobiMatrix S}
    (i j : Fin 3) (hij : S i j ≠ 0) : ¬ IsLieAbelian (Bianchi3 K S hS) := by
  intro h
  fin_cases j
  · have hbr := h.trivial (Bianchi3.stdBasis (S := S) (hS := hS) 1)
      (Bianchi3.stdBasis (S := S) (hS := hS) 2)
    rw [Bianchi3.bracket_stdBasis_12] at hbr
    exact hij (congrFun (congrArg Bianchi3.val hbr) i)
  · have hbr := h.trivial (Bianchi3.stdBasis (S := S) (hS := hS) 2)
      (Bianchi3.stdBasis (S := S) (hS := hS) 0)
    rw [Bianchi3.bracket_stdBasis_20] at hbr
    exact hij (congrFun (congrArg Bianchi3.val hbr) i)
  · have hbr := h.trivial (Bianchi3.stdBasis (S := S) (hS := hS) 0)
      (Bianchi3.stdBasis (S := S) (hS := hS) 1)
    rw [Bianchi3.bracket_stdBasis_01] at hbr
    exact hij (congrFun (congrArg Bianchi3.val hbr) i)

/-- $\mathfrak{a}_{3,2}$ is non-abelian. -/
theorem not_isLieAbelian_a32 : ¬ IsLieAbelian A32 :=
  not_isLieAbelian_of_entry_ne_zero 0 0 (by simp)
/-- $\mathfrak{a}_{3,3}$ is non-abelian. -/
theorem not_isLieAbelian_a33 : ¬ IsLieAbelian A33 :=
  not_isLieAbelian_of_entry_ne_zero 0 0 (by simp [matSO3_def])
/-- $\mathfrak{a}_{3,4}$ is non-abelian. -/
theorem not_isLieAbelian_a34 : ¬ IsLieAbelian A34 :=
  not_isLieAbelian_of_entry_ne_zero 0 0 (by simp)
/-- $\mathfrak{a}_{3,5}$ is non-abelian. -/
theorem not_isLieAbelian_a35 : ¬ IsLieAbelian A35 :=
  not_isLieAbelian_of_entry_ne_zero 1 2 (by simp)
/-- $\mathfrak{a}_{3,6}$ is non-abelian. -/
theorem not_isLieAbelian_a36 : ¬ IsLieAbelian A36 :=
  not_isLieAbelian_of_entry_ne_zero 1 2 (by simp)
/-- $\mathfrak{a}_{3,7}(a)$ is non-abelian for every $a \in \mathbb{R}$. -/
theorem not_isLieAbelian_a37 (a : ℝ) : ¬ IsLieAbelian (A37 a) :=
  not_isLieAbelian_of_entry_ne_zero 1 1 (by simp)
/-- $\mathfrak{a}_{3,8}(b)$ is non-abelian for every $b \in \mathbb{R}$. -/
theorem not_isLieAbelian_a38 (b : ℝ) : ¬ IsLieAbelian (A38 b) :=
  not_isLieAbelian_of_entry_ne_zero 1 1 (by simp)

/-- $\mathfrak{b}_{3,2}$ is non-abelian. -/
theorem not_isLieAbelian_b32 : ¬ IsLieAbelian B32 :=
  not_isLieAbelian_of_entry_ne_zero 0 0 (by simp)
/-- $\mathfrak{b}_{3,3}$ is non-abelian. -/
theorem not_isLieAbelian_b33 : ¬ IsLieAbelian B33 :=
  not_isLieAbelian_of_entry_ne_zero 0 0 (by simp [matSO3_def])
/-- $\mathfrak{b}_{3,4}$ is non-abelian. -/
theorem not_isLieAbelian_b34 : ¬ IsLieAbelian B34 :=
  not_isLieAbelian_of_entry_ne_zero 1 2 (by simp)
/-- $\mathfrak{b}_{3,5}$ is non-abelian. -/
theorem not_isLieAbelian_b35 : ¬ IsLieAbelian B35 :=
  not_isLieAbelian_of_entry_ne_zero 1 2 (by simp)
/-- $\mathfrak{b}_{3,6}(a)$ is non-abelian for every $a \in \mathbb{C}$. -/
theorem not_isLieAbelian_b36 (a : ℂ) : ¬ IsLieAbelian (B36 a) :=
  not_isLieAbelian_of_entry_ne_zero 1 1 (by simp)

/-- Parameter-sign isomorphism $\mathfrak{a}_{3,7}(a) \simeq \mathfrak{a}_{3,7}(-a)$ given by
`(\eta_1, \eta_2, \eta_3) \mapsto (-\eta_1, \eta_2, -\eta_3)`. -/
def a37NegEquiv (a : ℝ) : A37 a ≃ₗ⁅ℝ⁆ A37 (-a) :=
  Bianchi3.lieEquivOfMatrix (Matrix.diagonal ![-1, 1, -1]) (Matrix.diagonal ![-1, 1, -1])
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three])
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three])
    (fun u v ↦ by
      ext i
      fin_cases i <;>
        simp [cross_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring)

/-- Parameter-sign isomorphism $\mathfrak{a}_{3,8}(b) \simeq \mathfrak{a}_{3,8}(-b)$ given by
`(\eta_1, \eta_2, \eta_3) \mapsto (-\eta_1, \eta_2, -\eta_3)`. -/
def a38NegEquiv (b : ℝ) : A38 b ≃ₗ⁅ℝ⁆ A38 (-b) :=
  Bianchi3.lieEquivOfMatrix (Matrix.diagonal ![-1, 1, -1]) (Matrix.diagonal ![-1, 1, -1])
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three])
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three])
    (fun u v ↦ by
      ext i
      fin_cases i <;>
        simp [cross_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring)

/-- Parameter-sign isomorphism $\mathfrak{b}_{3,6}(a) \simeq \mathfrak{b}_{3,6}(-a)$ given by
`(\eta_1, \eta_2, \eta_3) \mapsto (-\eta_1, \eta_2, -\eta_3)`. -/
def b36NegEquiv (a : ℂ) : B36 a ≃ₗ⁅ℂ⁆ B36 (-a) :=
  Bianchi3.lieEquivOfMatrix (Matrix.diagonal ![-1, 1, -1]) (Matrix.diagonal ![-1, 1, -1])
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three])
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three])
    (fun u v ↦ by
      ext i
      fin_cases i <;>
        simp [cross_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring)

/-! ### 4. Canonical Lie Isomorphisms to `so(3)`, `sl(2)`, and `heisenberg` -/

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Canonical Lie isomorphism `Bianchi3 K (matSO3 K) ≃ₗ⁅K⁆ LieAlgebra.Orthogonal.so (Fin 3) K`
over any field `K` with `2 ≠ 0`, via the hat map `TauCeti.soThreeEquiv K`. -/
noncomputable def so3Equiv (K : Type*) [Field K] [NeZero (2 : K)] :
    Bianchi3 K (matSO3 K) (isJacobiMatrix_matSO3 K) ≃ₗ⁅K⁆ LieAlgebra.Orthogonal.so (Fin 3) K where
  __ := Bianchi3.equivFun.trans (TauCeti.soThreeEquiv K)
  map_lie' {x y} := by
    change TauCeti.soThreeEquiv K (matSO3 K *ᵥ (x.val ⨯₃ y.val)) =
      ⁅TauCeti.soThreeEquiv K x.val, TauCeti.soThreeEquiv K y.val⁆
    have hmul : ∀ v : Fin 3 → K, matSO3 K *ᵥ v = v := fun v ↦ by
      rw [matSO3_def, Matrix.one_mulVec]
    rw [hmul, TauCeti.lie_soThreeEquiv]

/-- $\mathfrak{a}_{3,3} \simeq \mathfrak{so}(3, \mathbb{R})$ (`main.tex:170-171`). -/
noncomputable def a33EquivSo3 : A33 ≃ₗ⁅ℝ⁆ LieAlgebra.Orthogonal.so (Fin 3) ℝ :=
  so3Equiv ℝ

/-- $\mathfrak{b}_{3,3} \simeq \mathfrak{so}(3, \mathbb{C})$ (`main.tex:237-238`). -/
noncomputable def b33EquivSo3 : B33 ≃ₗ⁅ℂ⁆ LieAlgebra.Orthogonal.so (Fin 3) ℂ :=
  so3Equiv ℂ

/-- Canonical Lie isomorphism `Bianchi3 K (matSL2 K) ≃ₗ⁅K⁆ LieAlgebra.SpecialLinear.sl (Fin 2) K`
over any field `K` with `2 ≠ 0`, sending
`(a, b, c) ↦ (1/2) * !![a, b - c; b + c, -a]`. -/
noncomputable def sl2Equiv (K : Type*) [Field K] [NeZero (2 : K)] :
    Bianchi3 K (matSL2 K) (isJacobiMatrix_matSL2 K) ≃ₗ⁅K⁆
      LieAlgebra.SpecialLinear.sl (Fin 2) K where
  toFun x :=
    ⟨Matrix.of fun i j : Fin 2 ↦
        if i = 0 ∧ j = 0 then (2 : K)⁻¹ * x.val 0
        else if i = 0 ∧ j = 1 then (2 : K)⁻¹ * (x.val 1 - x.val 2)
        else if i = 1 ∧ j = 0 then (2 : K)⁻¹ * (x.val 1 + x.val 2)
        else -((2 : K)⁻¹ * x.val 0), by
      change Matrix.trace (Matrix.of (m := Fin 2) (n := Fin 2) _) = 0
      simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two]⟩
  invFun M :=
    ⟨![2 * M.1 0 0, M.1 0 1 + M.1 1 0, M.1 1 0 - M.1 0 1]⟩
  left_inv x := by
    have h2 : (2 : K) ≠ 0 := NeZero.ne 2
    ext i
    fin_cases i <;> simp <;> field_simp [h2] <;> ring
  right_inv M := by
    have h2 : (2 : K) ≠ 0 := NeZero.ne 2
    have htr : M.1 0 0 + M.1 1 1 = 0 := by
      have hm := M.2
      change Matrix.trace M.1 = 0 at hm
      simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_two] using hm
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp
    · field_simp [h2]
    · field_simp [h2]; ring
    · field_simp [h2]; ring
    · field_simp [h2]; linear_combination -htr
  map_add' x y := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  map_smul' c x := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Bianchi3.val_smul] <;> ring
  map_lie' {x y} := by
    have h2 : (2 : K) ≠ 0 := NeZero.ne 2
    apply Subtype.ext
    ext i j
    let fx : Matrix (Fin 2) (Fin 2) K := Matrix.of fun a b : Fin 2 ↦
      if a = 0 ∧ b = 0 then (2 : K)⁻¹ * x.val 0
      else if a = 0 ∧ b = 1 then (2 : K)⁻¹ * (x.val 1 - x.val 2)
      else if a = 1 ∧ b = 0 then (2 : K)⁻¹ * (x.val 1 + x.val 2)
      else -((2 : K)⁻¹ * x.val 0)
    let fy : Matrix (Fin 2) (Fin 2) K := Matrix.of fun a b : Fin 2 ↦
      if a = 0 ∧ b = 0 then (2 : K)⁻¹ * y.val 0
      else if a = 0 ∧ b = 1 then (2 : K)⁻¹ * (y.val 1 - y.val 2)
      else if a = 1 ∧ b = 0 then (2 : K)⁻¹ * (y.val 1 + y.val 2)
      else -((2 : K)⁻¹ * y.val 0)
    change _ = (fx * fy - fy * fx) i j
    fin_cases i <;> fin_cases j <;>
      simp [fx, fy, cross_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply,
        Fin.sum_univ_two, Fin.sum_univ_three] <;>
      field_simp [h2] <;> ring

/-- $\mathfrak{a}_{3,4} \simeq \mathfrak{sl}(2, \mathbb{R})$ (`main.tex:170-171`). -/
noncomputable def a34EquivSl2 : A34 ≃ₗ⁅ℝ⁆ LieAlgebra.SpecialLinear.sl (Fin 2) ℝ :=
  sl2Equiv ℝ

/-- Complex isomorphism `B33 ≃ₗ⁅ℂ⁆ Bianchi3 ℂ (matSL2 ℂ)` sending
`(η₁, η₂, η₃) ↦ (i η₁, i η₂, η₃)`. -/
def b33EquivComplexSL2Model :
    B33 ≃ₗ⁅ℂ⁆ Bianchi3 ℂ (matSL2 ℂ) (isJacobiMatrix_matSL2 ℂ) :=
  Bianchi3.lieEquivOfMatrix
    (Matrix.diagonal ![Complex.I, Complex.I, 1])
    (Matrix.diagonal ![-Complex.I, -Complex.I, 1])
    (by ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three])
    (by ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three])
    (fun u v ↦ by
      ext i
      fin_cases i <;>
        simp [matSO3_def, cross_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      · ring
      · ring
      · have hI : Complex.I ^ 2 = -1 := Complex.I_sq
        linear_combination (u 0 * v 1 - u 1 * v 0) * hI)

/-- $\mathfrak{b}_{3,3} \simeq \mathfrak{sl}(2, \mathbb{C})$ (`main.tex:212`,
`main.tex:406-407`). -/
noncomputable def b33EquivSl2 : B33 ≃ₗ⁅ℂ⁆ LieAlgebra.SpecialLinear.sl (Fin 2) ℂ :=
  b33EquivComplexSL2Model.trans (sl2Equiv ℂ)

/-- Canonical Lie isomorphism from the Heisenberg model `Bianchi3 K (matHeis K)` to
`TauCeti.heisenberg K`. -/
noncomputable def heisEquiv (K : Type*) [CommRing K] :
    Bianchi3 K (matHeis K) (isJacobiMatrix_matHeis K) ≃ₗ⁅K⁆ TauCeti.heisenberg K where
  toFun x := (TauCeti.heisenbergEquivFun K).symm ![x.val 1, x.val 2, x.val 0]
  invFun M :=
    ⟨![TauCeti.heisenbergEquivFun K M 2, TauCeti.heisenbergEquivFun K M 0,
      TauCeti.heisenbergEquivFun K M 1]⟩
  left_inv x := by
    ext i
    simp only [LinearEquiv.apply_symm_apply]
    fin_cases i <;> rfl
  right_inv M := by
    apply (TauCeti.heisenbergEquivFun K).injective
    simp only [LinearEquiv.apply_symm_apply]
    ext i
    fin_cases i <;> rfl
  map_add' x y := by
    rw [← map_add]
    congr 1
    ext i
    fin_cases i <;> simp
  map_smul' c x := by
    simp only [RingHom.id_apply, ← map_smul]
    congr 1
    ext i
    fin_cases i <;> simp
  map_lie' {x y} := by
    simp only [TauCeti.heisenbergEquivFun_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    have h0 : ⁅x, y⁆.val 0 = x.val 1 * y.val 2 - x.val 2 * y.val 1 := by
      simp [Bianchi3.val_bracket, cross_apply, Matrix.mulVec, dotProduct]
    have h1 : ⁅x, y⁆.val 1 = 0 := by
      simp [Bianchi3.val_bracket, cross_apply, Matrix.mulVec, dotProduct]
    have h2 : ⁅x, y⁆.val 2 = 0 := by
      simp [Bianchi3.val_bracket, cross_apply, Matrix.mulVec, dotProduct]
    rw [h0, h1, h2]
    have hyx : ⁅TauCeti.heisenbergY K, TauCeti.heisenbergX K⁆ = -TauCeti.heisenbergZ K := by
      rw [← lie_skew, TauCeti.lie_heisenbergX_heisenbergY]
    simp only [zero_smul, zero_add, add_lie, lie_add, smul_lie, lie_smul, lie_self, smul_zero,
      add_zero, TauCeti.heisenbergZ_lie, TauCeti.lie_heisenbergZ,
      TauCeti.lie_heisenbergX_heisenbergY, hyx, smul_neg, smul_smul]
    rw [sub_smul, sub_eq_add_neg, mul_comm (x.val 1) (y.val 2), mul_comm (x.val 2) (y.val 1),
      add_comm]

/-- $\mathfrak{a}_{3,2} \simeq \mathfrak{heis}_3(\mathbb{R})$. -/
noncomputable def a32EquivHeisenberg : A32 ≃ₗ⁅ℝ⁆ TauCeti.heisenberg ℝ := heisEquiv ℝ

/-- $\mathfrak{b}_{3,2} \simeq \mathfrak{heis}_3(\mathbb{C})$. -/
noncomputable def b32EquivHeisenberg : B32 ≃ₗ⁅ℂ⁆ TauCeti.heisenberg ℂ := heisEquiv ℂ

/-- A 2-step nilpotent `Bianchi3` algebra (satisfying `⁅a, ⁅b, c⁆⁆ = 0` for all `a, b, c`) is
nilpotent in Mathlib's `LieRing.IsNilpotent` sense. -/
private theorem isNilpotent_of_double_bracket_eq_zero {K : Type*} [CommRing K]
    {S : Matrix (Fin 3) (Fin 3) K} {hS : IsJacobiMatrix S}
    (h0 : ∀ a b c : Bianchi3 K S hS, ⁅a, ⁅b, c⁆⁆ = 0) :
    LieRing.IsNilpotent (Bianchi3 K S hS) := by
  refine ⟨⟨2, ?_⟩⟩
  rw [LieModule.lowerCentralSeries_succ, LieModule.lowerCentralSeries_succ,
    LieModule.lowerCentralSeries_zero, eq_bot_iff, LieSubmodule.lie_le_iff]
  intro a _ y hy
  have h1 : ⁅(⊤ : LieIdeal ℤ (Bianchi3 K S hS)),
      (⊤ : LieSubmodule ℤ (Bianchi3 K S hS) (Bianchi3 K S hS))⁆ ≤
      LieModule.maxTrivSubmodule ℤ (Bianchi3 K S hS) (Bianchi3 K S hS) := by
    rw [LieSubmodule.lie_le_iff]
    intro b _ c _
    rw [LieModule.mem_maxTrivSubmodule]
    intro d
    exact h0 d b c
  have hzero : ⁅a, y⁆ = 0 := (LieModule.mem_maxTrivSubmodule _ _ _ _).mp (h1 hy) a
  rw [hzero]
  exact zero_mem _

/-- $\mathfrak{a}_{3,2}$ is nilpotent (via `a32EquivHeisenberg`). -/
instance instIsNilpotentA32 : LieRing.IsNilpotent A32 :=
  isNilpotent_of_double_bracket_eq_zero fun a b c ↦ by
    ext i; fin_cases i <;>
      simp [Bianchi3.val_bracket, cross_apply, Matrix.mulVec, dotProduct]

/-- $\mathfrak{b}_{3,2}$ is nilpotent (via `b32EquivHeisenberg`). -/
instance instIsNilpotentB32 : LieRing.IsNilpotent B32 :=
  isNilpotent_of_double_bracket_eq_zero fun a b c ↦ by
    ext i; fin_cases i <;>
      simp [Bianchi3.val_bracket, cross_apply, Matrix.mulVec, dotProduct]

/-! ### 5. Coordinate Isomorphism from Any 3-Dimensional Lie Algebra -/

/-- Every 3-dimensional Lie algebra `L` over a field `K` equipped with a basis
`b : Module.Basis (Fin 3) K L` is Lie-isomorphic to `Bianchi3 K S hS` for its structure matrix
`S`. -/
noncomputable def lieEquivBianchi3OfBasis {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    (b : Module.Basis (Fin 3) K L) :
    Σ' (S : Matrix (Fin 3) (Fin 3) K) (hS : IsJacobiMatrix S), L ≃ₗ⁅K⁆ Bianchi3 K S hS := by
  let S : Matrix (Fin 3) (Fin 3) K :=
    Matrix.of fun i j : Fin 3 ↦
      match j with
      | 0 => b.repr ⁅b 1, b 2⁆ i
      | 1 => b.repr ⁅b 2, b 0⁆ i
      | 2 => b.repr ⁅b 0, b 1⁆ i
  have hbr : ∀ x y : L,
      (fun i ↦ b.repr ⁅x, y⁆ i) = S *ᵥ ((fun i ↦ b.repr x i) ⨯₃ (fun i ↦ b.repr y i)) := by
    intro x y
    have hx : x = b.repr x 0 • b 0 + b.repr x 1 • b 1 + b.repr x 2 • b 2 := by
      have h := (b.sum_repr x).symm
      rwa [Fin.sum_univ_three] at h
    have hy : y = b.repr y 0 • b 0 + b.repr y 1 • b 1 + b.repr y 2 • b 2 := by
      have h := (b.sum_repr y).symm
      rwa [Fin.sum_univ_three] at h
    have hlie :
        ⁅x, y⁆ =
          (b.repr x 1 * b.repr y 2 - b.repr x 2 * b.repr y 1) • ⁅b 1, b 2⁆ +
          (b.repr x 2 * b.repr y 0 - b.repr x 0 * b.repr y 2) • ⁅b 2, b 0⁆ +
          (b.repr x 0 * b.repr y 1 - b.repr x 1 * b.repr y 0) • ⁅b 0, b 1⁆ := by
      conv_lhs => rw [hx, hy]
      have h10 : ⁅b 1, b 0⁆ = -⁅b 0, b 1⁆ := by rw [← lie_skew]
      have h21 : ⁅b 2, b 1⁆ = -⁅b 1, b 2⁆ := by rw [← lie_skew]
      have h02 : ⁅b 0, b 2⁆ = -⁅b 2, b 0⁆ := by rw [← lie_skew]
      simp only [add_lie, lie_add, smul_lie, lie_smul, lie_self, smul_zero, add_zero, zero_add,
        h10, h21, h02, smul_neg, smul_add, smul_smul, sub_smul]
      rw [mul_comm (b.repr y 0) (b.repr x 1), mul_comm (b.repr y 0) (b.repr x 2),
        mul_comm (b.repr y 1) (b.repr x 0), mul_comm (b.repr y 1) (b.repr x 2),
        mul_comm (b.repr y 2) (b.repr x 0), mul_comm (b.repr y 2) (b.repr x 1)]
      abel
    ext i
    rw [hlie]
    simp only [map_add, map_smul, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, S, cross_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  have hS : IsJacobiMatrix S := by
    have hjac := jacobi_mulVec_cross S (fun i ↦ b.repr (b 0) i) (fun i ↦ b.repr (b 1) i)
      (fun i ↦ b.repr (b 2) i)
    have hdet :
        Matrix.det (Matrix.of ![(fun i ↦ b.repr (b 0) i), (fun i ↦ b.repr (b 1) i),
          (fun i ↦ b.repr (b 2) i)]) = 1 := by
      rw [Matrix.det_fin_three]
      simp [Module.Basis.repr_self, Finsupp.single_apply]
    rw [hdet, one_smul] at hjac
    rw [isJacobiMatrix_def, ← hjac]
    have h012 : ⁅b 0, ⁅b 1, b 2⁆⁆ + ⁅b 1, ⁅b 2, b 0⁆⁆ + ⁅b 2, ⁅b 0, b 1⁆⁆ = 0 :=
      lie_jacobi (b 0) (b 1) (b 2)
    have hrepr :
        (fun i ↦ b.repr (⁅b 0, ⁅b 1, b 2⁆⁆ + ⁅b 1, ⁅b 2, b 0⁆⁆ + ⁅b 2, ⁅b 0, b 1⁆⁆) i) = 0 := by
      rw [h012]
      ext i
      simp
    ext i
    have hi := congrFun hrepr i
    simp only [map_add, Finsupp.coe_add, Pi.add_apply, Pi.zero_apply] at hi
    rw [Pi.add_apply, Pi.add_apply, Pi.zero_apply]
    simpa only [← hbr] using hi
  refine ⟨S, hS,
    { toFun := fun x ↦ ⟨fun i ↦ b.repr x i⟩
      invFun := fun v ↦ b.equivFun.symm v.val
      left_inv := fun x ↦ b.equivFun.symm_apply_apply x
      right_inv := fun v ↦ by ext i; exact congrFun (b.equivFun.apply_symm_apply v.val) i
      map_add' := fun x y ↦ by ext i; simp
      map_smul' := fun c x ↦ by ext i; simp [Bianchi3.val_smul]
      map_lie' := fun {x y} ↦ by
        ext i
        exact congrFun (hbr x y) i }⟩

end BianchiLists

end Papers.arxiv_2410_10536
