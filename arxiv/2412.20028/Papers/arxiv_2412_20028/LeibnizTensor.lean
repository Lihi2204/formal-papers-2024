module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bo Hou, Zhanpeng Cui, "Quasi-triangular,
   triangular, factorizable anti-Leibniz bialgebras and anti-Leibniz Yang-Baxter equation",
   arXiv:2412.20028, https://arxiv.org/abs/2412.20028. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2412_20028/README.md.
-/

public import PaperLib.Algebra.NonAssociative.MockPoisson.AntiAssociative
public import PaperLib.Algebra.NonAssociative.Leibniz.Basic
public import Papers.arxiv_2412_20028.Bialgebra
public import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Anti-Leibniz Bialgebras via Leibniz Bialgebras

This module formalizes the general theory of Subsection 3.4 of Bo Hou and Zhanpeng Cui,
*Quasi-triangular, triangular, factorizable anti-Leibniz bialgebras and anti-Leibniz Yang-Baxter
equation* (`arXiv:2412.20028`), under standard Lean axioms: anti-commutative anti-associative
algebras and their tensor products with left Leibniz algebras, anti-cocommutative
anti-coassociative coalgebras and Leibniz coalgebras together with their linear duals and tensor
product coalgebras, quadratic anti-commutative anti-associative algebras and their dual
coalgebras, and the tensor product construction of anti-Leibniz bialgebras from Leibniz
bialgebras and quadratic anti-commutative anti-associative algebras.

## Main declarations

- `IsAntiCommAntiAssoc`, `AntiCommAntiAssocRing`, `AntiCommAntiAssocAlgebra`,
  `isAntiCommAntiAssoc_iff_linearMap`, `BilAlg.isAntiCommAntiAssoc_iff_linearMap`,
  `BilAlg.antiCommAntiAssocRing`, `BilAlg.antiCommAntiAssocAlgebra`, `leibnizTensorBil`,
  `LeibnizTensorAlg`, `isAntiLeibniz_leibnizTensorAlg`.
- `IsLeftLeibnizMul`, `BilLeibnizAlg`, `IsAntiCocommAntiCoassocCoalgebra`,
  `AntiCocommAntiCoassocCoalgebra`, `isAntiCocommAntiCoassocCoalgebra_iff_dual`,
  `IsLeibnizCoalgebra`, `LeibnizCoalgebra`, `LeibnizCoalgDual`, `isLeibnizCoalgebra_iff_dual`,
  `tensorComul`, `leibnizTensorComul`, `isAntiLeibnizCoalgebra_tensorComul`,
  `isAntiLeibnizCoalgebra_leibnizTensorComul`.
- `IsSymmetricForm`, `IsAssocInvariantForm`, `QuadraticAntiCommAntiAssocAlgebra`, `quadForm2`,
  `quadDualComul`, `quadForm2_quadDualComul_tmul`, `eq_quadDualComul_of_quadForm2`,
  `isAntiCocommAntiCoassocCoalgebra_quadDualComul`.
- `leibnizLeftMul`, `leibnizRightMul`, `IsLeibnizBialgebra`, `LeibnizBialgebra`,
  `isAntiLeibnizBialgebra_leibnizTensor`.

## Source correspondence

- `\label{lem:Leib-ant}` (`antLeib.tex`, lines 2145–2180): `IsAntiCommAntiAssoc`,
  `AntiCommAntiAssocRing`, `AntiCommAntiAssocAlgebra`, `leibnizTensorBil`, `LeibnizTensorAlg`,
  `isAntiLeibniz_leibnizTensorAlg`.
- `\label{lem:Leibco-ant}` (`antLeib.tex`, lines 2203–2255):
  `IsAntiCocommAntiCoassocCoalgebra`, `isAntiCocommAntiCoassocCoalgebra_iff_dual`,
  `IsLeibnizCoalgebra`, `isLeibnizCoalgebra_iff_dual`, `tensorComul`, `leibnizTensorComul`,
  `isAntiLeibnizCoalgebra_tensorComul`, `isAntiLeibnizCoalgebra_leibnizTensorComul`.
- `\label{lem:quad-dual}` (`antLeib.tex`, lines 2257–2296): `IsSymmetricForm`,
  `IsAssocInvariantForm`, `QuadraticAntiCommAntiAssocAlgebra`, `quadDualComul`,
  `isAntiCocommAntiCoassocCoalgebra_quadDualComul`.
- `\label{thm:Lei-antLei}` (`antLeib.tex`, lines 2308–2382): `leibnizLeftMul`,
  `leibnizRightMul`, `IsLeibnizBialgebra`, `isAntiLeibnizBialgebra_leibnizTensor`.

## Formalization Notes

- In the statement of `\label{lem:Leibco-ant}` (`arXiv:2412.20028`, `antLeib.tex`, line 2230),
  "$(A, \tilde{\Delta})$ is an anti-Leibniz algebra" is a typographical slip for "anti-Leibniz
  coalgebra", as stated in the concluding line of its proof (`antLeib.tex`, line 2254);
  `isAntiLeibnizCoalgebra_tensorComul` and `isAntiLeibnizCoalgebra_leibnizTensorComul` formalize
  the anti-Leibniz coalgebra conclusion.
- Low-dimensional counterexamples and repairs for `\label{ex:quad-coa}` and `\label{ex:ten-bial}`
  are formalized in `Papers/arxiv_2412_20028/LeibnizExamples.lean`.
-/

public section

open PaperLib
open scoped TensorProduct

namespace Papers.arxiv_2412_20028

/-! ### Anti-commutative anti-associative algebras and tensor products with Leibniz algebras -/

/-- Predicate that a non-unital non-associative ring is anti-commutative ($b_1 b_2 = -b_2 b_1$)
and anti-associative ($b_1 (b_2 b_3) = -(b_1 b_2) b_3$). -/
class IsAntiCommAntiAssoc (B : Type*) [NonUnitalNonAssocRing B] : Prop where
  /-- Anti-commutativity $b_1 b_2 = -b_2 b_1$. -/
  mul_anticomm (b₁ b₂ : B) : b₁ * b₂ = -(b₂ * b₁)
  /-- Anti-associativity $b_1 (b_2 b_3) = -(b_1 b_2) b_3$. -/
  mul_antiassoc (b₁ b₂ b₃ : B) : b₁ * (b₂ * b₃) = -((b₁ * b₂) * b₃)

/-- Definitional unfolding of `IsAntiCommAntiAssoc`. -/
theorem isAntiCommAntiAssoc_def (B : Type*) [NonUnitalNonAssocRing B] :
    IsAntiCommAntiAssoc B ↔
      (∀ b₁ b₂ : B, b₁ * b₂ = -(b₂ * b₁)) ∧
        ∀ b₁ b₂ b₃ : B, b₁ * (b₂ * b₃) = -((b₁ * b₂) * b₃) :=
  ⟨fun h ↦ ⟨h.1, h.2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- Equational characterization of `IsAntiCommAntiAssoc`. -/
@[simp, grind =] theorem isAntiCommAntiAssoc_iff (B : Type*) [NonUnitalNonAssocRing B] :
    IsAntiCommAntiAssoc B ↔
      (∀ b₁ b₂ : B, b₁ * b₂ = -(b₂ * b₁)) ∧
        ∀ b₁ b₂ b₃ : B, b₁ * (b₂ * b₃) = -((b₁ * b₂) * b₃) :=
  isAntiCommAntiAssoc_def B

/-- An anti-commutative anti-associative ring is a non-unital non-associative ring satisfying
`IsAntiCommAntiAssoc`. -/
class AntiCommAntiAssocRing (B : Type*) extends NonUnitalNonAssocRing B, IsAntiCommAntiAssoc B

/-- An anti-commutative anti-associative algebra over $R$ is an anti-commutative anti-associative
ring with $R$-bilinear multiplication. -/
class AntiCommAntiAssocAlgebra (R B : Type*) [CommRing R] [AntiCommAntiAssocRing B] extends
    Module R B, IsScalarTower R B B, SMulCommClass R B B

/-- Anti-commutativity $b_1 b_2 = -b_2 b_1$ in any ring satisfying `IsAntiCommAntiAssoc`. -/
theorem mul_anticomm {B : Type*} [NonUnitalNonAssocRing B] [IsAntiCommAntiAssoc B] (b₁ b₂ : B) :
    b₁ * b₂ = -(b₂ * b₁) :=
  IsAntiCommAntiAssoc.mul_anticomm b₁ b₂

/-- Anti-associativity $b_1 (b_2 b_3) = -(b_1 b_2) b_3$ in any ring satisfying
`IsAntiCommAntiAssoc`. -/
theorem mul_antiassoc {B : Type*} [NonUnitalNonAssocRing B] [IsAntiCommAntiAssoc B]
    (b₁ b₂ b₃ : B) : b₁ * (b₂ * b₃) = -((b₁ * b₂) * b₃) :=
  IsAntiCommAntiAssoc.mul_antiassoc b₁ b₂ b₃

/-- Reversed anti-associativity $(b_1 b_2) b_3 = -b_1 (b_2 b_3)$. -/
theorem mul_mul_eq_neg_mul {B : Type*} [NonUnitalNonAssocRing B] [IsAntiCommAntiAssoc B]
    (b₁ b₂ b₃ : B) : (b₁ * b₂) * b₃ = -(b₁ * (b₂ * b₃)) := by
  rw [mul_antiassoc b₁ b₂ b₃, neg_neg]

/-- Swapping the two outer left factors negates a right-associated triple product:
$b_2 (b_1 b_3) = -b_1 (b_2 b_3)$. -/
theorem mul_left_swap_antiCommAntiAssoc {B : Type*} [NonUnitalNonAssocRing B]
    [IsAntiCommAntiAssoc B] (b₁ b₂ b₃ : B) : b₂ * (b₁ * b₃) = -(b₁ * (b₂ * b₃)) := by
  rw [mul_antiassoc b₂ b₁ b₃, mul_anticomm b₂ b₁, neg_mul, neg_neg, mul_mul_eq_neg_mul]

/-- In an anti-commutative anti-associative algebra, left multiplication equals negated right
multiplication. -/
theorem leftMul_eq_neg_rightMul (R B : Type*) [CommRing R] [AntiCommAntiAssocRing B]
    [AntiCommAntiAssocAlgebra R B] (b : B) : leftMul R B b = -rightMul R B b :=
  LinearMap.ext fun x ↦ by simp [mul_anticomm b x]

/-- Characterization of `IsAntiCommAntiAssoc` on an $R$-algebra in terms of
`LinearMap.IsAntiCommAntiAssoc (mulBil R B)`. -/
theorem isAntiCommAntiAssoc_iff_linearMap (R B : Type*) [CommRing R] [NonUnitalNonAssocRing B]
    [Module R B] [IsScalarTower R B B] [SMulCommClass R B B] :
    IsAntiCommAntiAssoc B ↔ LinearMap.IsAntiCommAntiAssoc (mulBil R B) := by
  rw [isAntiCommAntiAssoc_iff, LinearMap.isAntiCommAntiAssoc_iff]
  refine and_congr_right fun _ ↦ ⟨fun h x y z ↦ ?_, fun h x y z ↦ ?_⟩
  · simp only [mulBil_apply]
    rw [h x y z, neg_neg]
  · have hx := h x y z
    simp only [mulBil_apply] at hx
    rw [hx, neg_neg]

/-- `IsAntiCommAntiAssoc` characterization on `BilAlg m` via `LinearMap.IsAntiCommAntiAssoc`. -/
theorem BilAlg.isAntiCommAntiAssoc_iff_linearMap {R V : Type*} [CommRing R] [AddCommGroup V]
    [Module R V] {m : V →ₗ[R] V →ₗ[R] V} :
    IsAntiCommAntiAssoc (BilAlg m) ↔ LinearMap.IsAntiCommAntiAssoc m := by
  rw [isAntiCommAntiAssoc_iff, LinearMap.isAntiCommAntiAssoc_iff]
  constructor
  · rintro ⟨hac, haa⟩
    refine ⟨fun x y ↦ hac x y, fun x y z ↦ ?_⟩
    change m (m x y) z = -m x (m y z)
    have h' : m x (m y z) = -m (m x y) z := haa x y z
    rw [h', neg_neg]
  · rintro ⟨hac, haa⟩
    refine ⟨fun x y ↦ hac x y, fun x y z ↦ ?_⟩
    change m x (m y z) = -m (m x y) z
    rw [haa x y z, neg_neg]

/-- `AntiCommAntiAssocRing` structure on `BilAlg m` from `LinearMap.IsAntiCommAntiAssoc m`. -/
@[expose, instance_reducible]
def BilAlg.antiCommAntiAssocRing {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    {m : V →ₗ[R] V →ₗ[R] V} (h : LinearMap.IsAntiCommAntiAssoc m) :
    AntiCommAntiAssocRing (BilAlg m) where
  toNonUnitalNonAssocRing := BilAlg.instNonUnitalNonAssocRing
  mul_anticomm := h.antiComm
  mul_antiassoc x y z := by
    change m x (m y z) = -m (m x y) z
    rw [h.antiAssoc x y z, neg_neg]

/-- `AntiCommAntiAssocAlgebra` structure on `BilAlg m` from `LinearMap.IsAntiCommAntiAssoc m`. -/
@[expose, instance_reducible]
def BilAlg.antiCommAntiAssocAlgebra {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    {m : V →ₗ[R] V →ₗ[R] V} (h : LinearMap.IsAntiCommAntiAssoc m) :
    @AntiCommAntiAssocAlgebra R (BilAlg m) _ (BilAlg.antiCommAntiAssocRing h) :=
  let _ : AntiCommAntiAssocRing (BilAlg m) := BilAlg.antiCommAntiAssocRing h
  { toModule := BilAlg.instModule
    toIsScalarTower := BilAlg.instIsScalarTower
    toSMulCommClass := BilAlg.instSMulCommClass }

/-- Induced $R$-bilinear multiplication $(x_1 \otimes b_1) \circ (x_2 \otimes b_2) =
[x_1, x_2] \otimes (b_1 b_2)$ on $L \otimes_R B$. -/
def leibnizTensorBil (R L B : Type*) [CommRing R] [LeftLeibnizRing L] [LeftLeibnizAlgebra R L]
    [NonUnitalNonAssocRing B] [Module R B] [IsScalarTower R B B] [SMulCommClass R B B] :
    (L ⊗[R] B) →ₗ[R] (L ⊗[R] B) →ₗ[R] (L ⊗[R] B) :=
  TensorProduct.curry <|
    TensorProduct.map (TensorProduct.lift (LeftLeibnizAlgebra.bracketBil R L))
        (TensorProduct.lift (mulBil R B)) ∘ₗ
      (TensorProduct.tensorTensorTensorComm R L B L B).toLinearMap

/-- Evaluation of `leibnizTensorBil` on pure tensors. -/
@[simp, grind =] theorem leibnizTensorBil_tmul {R L B : Type*} [CommRing R] [LeftLeibnizRing L]
    [LeftLeibnizAlgebra R L] [NonUnitalNonAssocRing B] [Module R B] [IsScalarTower R B B]
    [SMulCommClass R B B] (x₁ x₂ : L) (b₁ b₂ : B) :
    leibnizTensorBil R L B (x₁ ⊗ₜ[R] b₁) (x₂ ⊗ₜ[R] b₂) = ⁅x₁, x₂⁆ ⊗ₜ[R] (b₁ * b₂) := by
  simp [leibnizTensorBil]

/-- The tensor product algebra $L \otimes_R B$ equipped with
$(x_1 \otimes b_1) \circ (x_2 \otimes b_2) = [x_1, x_2] \otimes (b_1 b_2)$. -/
abbrev LeibnizTensorAlg (R L B : Type*) [CommRing R] [LeftLeibnizRing L] [LeftLeibnizAlgebra R L]
    [NonUnitalNonAssocRing B] [Module R B] [IsScalarTower R B B] [SMulCommClass R B B] : Type _ :=
  BilAlg (leibnizTensorBil R L B)

namespace LeibnizTensorAlg

/-- Pure tensor $x \otimes b$ viewed as an element of `LeibnizTensorAlg R L B`. -/
def tmul (R : Type*) {L B : Type*} [CommRing R] [LeftLeibnizRing L] [LeftLeibnizAlgebra R L]
    [NonUnitalNonAssocRing B] [Module R B] [IsScalarTower R B B] [SMulCommClass R B B]
    (x : L) (b : B) : LeibnizTensorAlg R L B :=
  BilAlg.ofVal (leibnizTensorBil R L B) (x ⊗ₜ[R] b)

section Basic
variable {R L B : Type*} [CommRing R] [LeftLeibnizRing L] [LeftLeibnizAlgebra R L]
  [NonUnitalNonAssocRing B] [Module R B] [IsScalarTower R B B] [SMulCommClass R B B]

/-- Unwrapping `LeibnizTensorAlg.tmul` to `L ⊗[R] B`. -/
@[simp, grind =] theorem toVal_tmul (x : L) (b : B) :
    BilAlg.toVal (leibnizTensorBil R L B) (tmul R x b) = x ⊗ₜ[R] b := by rfl

/-- Multiplication of pure tensors in `LeibnizTensorAlg R L B`. -/
@[simp, grind =] theorem tmul_mul_tmul (x₁ x₂ : L) (b₁ b₂ : B) :
    tmul R x₁ b₁ * tmul R x₂ b₂ = tmul R ⁅x₁, x₂⁆ (b₁ * b₂) :=
  (BilAlg.toVal (leibnizTensorBil R L B)).injective (by simp [tmul])

/-- Additivity of `LeibnizTensorAlg.tmul` in the first argument. -/
@[simp] theorem add_tmul (x₁ x₂ : L) (b : B) :
    tmul R (x₁ + x₂) b = tmul R x₁ b + tmul R x₂ b := by
  simp [tmul, TensorProduct.add_tmul]

/-- Additivity of `LeibnizTensorAlg.tmul` in the second argument. -/
@[simp] theorem tmul_add (x : L) (b₁ b₂ : B) :
    tmul R x (b₁ + b₂) = tmul R x b₁ + tmul R x b₂ := by
  simp [tmul, TensorProduct.tmul_add]

/-- Scalar compatibility of `LeibnizTensorAlg.tmul` in the first argument. -/
@[simp] theorem smul_tmul (r : R) (x : L) (b : B) :
    tmul R (r • x) b = r • tmul R x b := by
  rw [tmul, ← TensorProduct.smul_tmul', map_smul]; rfl

/-- Scalar compatibility of `LeibnizTensorAlg.tmul` in the second argument. -/
@[simp] theorem tmul_smul (r : R) (x : L) (b : B) :
    tmul R x (r • b) = r • tmul R x b := by
  simp [tmul]

/-- Zero in the first slot of `LeibnizTensorAlg.tmul`. -/
@[simp] theorem zero_tmul (b : B) : tmul R (0 : L) b = 0 := by simp [tmul]

/-- Zero in the second slot of `LeibnizTensorAlg.tmul`. -/
@[simp] theorem tmul_zero (x : L) : tmul R x (0 : B) = 0 := by simp [tmul]

/-- Negation in the first slot of `LeibnizTensorAlg.tmul`. -/
@[simp] theorem neg_tmul (x : L) (b : B) : tmul R (-x) b = -tmul R x b := by
  simpa using smul_tmul (-1 : R) x b

/-- Negation in the second slot of `LeibnizTensorAlg.tmul`. -/
@[simp] theorem tmul_neg (x : L) (b : B) : tmul R x (-b) = -tmul R x b := by
  simpa using tmul_smul (-1 : R) x b

/-- Tensor induction principle for elements of `LeibnizTensorAlg R L B`. -/
theorem induction_on {motive : LeibnizTensorAlg R L B → Prop} (z : LeibnizTensorAlg R L B)
    (tmul : ∀ x b, motive (tmul R x b))
    (add : ∀ u v, motive u → motive v → motive (u + v)) : motive z := by
  have hm : ∀ w : L ⊗[R] B, motive (BilAlg.ofVal (leibnizTensorBil R L B) w) := fun w ↦
    TensorProduct.inductionOn w tmul fun u v hu hv ↦ by rw [map_add]; exact add _ _ hu hv
  rw [← BilAlg.ofVal_toVal z]
  exact hm (BilAlg.toVal (leibnizTensorBil R L B) z)

end Basic
end LeibnizTensorAlg

/-- If $L$ is a left Leibniz algebra and $B$ is an anti-commutative anti-associative algebra over
$R$, then `leibnizTensorBil R L B` satisfies the left anti-Leibniz identity. -/
instance instIsAntiLeibnizMulLeibnizTensor (R L B : Type*) [CommRing R] [LeftLeibnizRing L]
    [LeftLeibnizAlgebra R L] [AntiCommAntiAssocRing B] [AntiCommAntiAssocAlgebra R B] :
    IsAntiLeibnizMul (leibnizTensorBil R L B) where
  anti_leibniz u v w := by
    let m := leibnizTensorBil R L B
    refine TensorProduct.inductionOn u (fun x₁ b₁ ↦ ?_) fun u₁ u₂ hu₁ hu₂ ↦ by
      simp only [map_add, LinearMap.add_apply]
      calc (m u₁ (m v w) + m u₂ (m v w)) + (m (m u₁ v) w + m (m u₂ v) w) +
            (m v (m u₁ w) + m v (m u₂ w))
          = (m u₁ (m v w) + m (m u₁ v) w + m v (m u₁ w)) +
              (m u₂ (m v w) + m (m u₂ v) w + m v (m u₂ w)) := by abel
        _ = 0 := by rw [hu₁, hu₂, add_zero]
    refine TensorProduct.inductionOn v (fun x₂ b₂ ↦ ?_) fun v₁ v₂ hv₁ hv₂ ↦ by
      simp only [map_add, LinearMap.add_apply]
      calc (m (x₁ ⊗ₜ[R] b₁) (m v₁ w) + m (x₁ ⊗ₜ[R] b₁) (m v₂ w)) +
            (m (m (x₁ ⊗ₜ[R] b₁) v₁) w + m (m (x₁ ⊗ₜ[R] b₁) v₂) w) +
            (m v₁ (m (x₁ ⊗ₜ[R] b₁) w) + m v₂ (m (x₁ ⊗ₜ[R] b₁) w))
          = (m (x₁ ⊗ₜ[R] b₁) (m v₁ w) + m (m (x₁ ⊗ₜ[R] b₁) v₁) w +
              m v₁ (m (x₁ ⊗ₜ[R] b₁) w)) +
            (m (x₁ ⊗ₜ[R] b₁) (m v₂ w) + m (m (x₁ ⊗ₜ[R] b₁) v₂) w +
              m v₂ (m (x₁ ⊗ₜ[R] b₁) w)) := by abel
        _ = 0 := by rw [hv₁, hv₂, add_zero]
    refine TensorProduct.inductionOn w (fun x₃ b₃ ↦ ?_) fun w₁ w₂ hw₁ hw₂ ↦ by
      simp only [map_add]
      calc (m (x₁ ⊗ₜ[R] b₁) (m (x₂ ⊗ₜ[R] b₂) w₁) + m (x₁ ⊗ₜ[R] b₁) (m (x₂ ⊗ₜ[R] b₂) w₂)) +
            (m (m (x₁ ⊗ₜ[R] b₁) (x₂ ⊗ₜ[R] b₂)) w₁ + m (m (x₁ ⊗ₜ[R] b₁) (x₂ ⊗ₜ[R] b₂)) w₂) +
            (m (x₂ ⊗ₜ[R] b₂) (m (x₁ ⊗ₜ[R] b₁) w₁) + m (x₂ ⊗ₜ[R] b₂) (m (x₁ ⊗ₜ[R] b₁) w₂))
          = (m (x₁ ⊗ₜ[R] b₁) (m (x₂ ⊗ₜ[R] b₂) w₁) + m (m (x₁ ⊗ₜ[R] b₁) (x₂ ⊗ₜ[R] b₂)) w₁ +
              m (x₂ ⊗ₜ[R] b₂) (m (x₁ ⊗ₜ[R] b₁) w₁)) +
            (m (x₁ ⊗ₜ[R] b₁) (m (x₂ ⊗ₜ[R] b₂) w₂) + m (m (x₁ ⊗ₜ[R] b₁) (x₂ ⊗ₜ[R] b₂)) w₂ +
              m (x₂ ⊗ₜ[R] b₂) (m (x₁ ⊗ₜ[R] b₁) w₂)) := by abel
        _ = 0 := by rw [hw₁, hw₂, add_zero]
    simp only [leibnizTensorBil_tmul, mul_mul_eq_neg_mul b₁ b₂ b₃,
      mul_left_swap_antiCommAntiAssoc b₁ b₂ b₃, TensorProduct.tmul_neg,
      ← sub_eq_add_neg, ← TensorProduct.sub_tmul]
    have hleib : ⁅x₁, ⁅x₂, x₃⁆⁆ - ⁅⁅x₁, x₂⁆, x₃⁆ - ⁅x₂, ⁅x₁, x₃⁆⁆ = 0 := by
      rw [leibniz_lie x₁ x₂ x₃]; abel
    rw [hleib, TensorProduct.zero_tmul]

/-- For any left Leibniz algebra $L$ and anti-commutative anti-associative algebra $B$ over $R$,
$(L \otimes_R B, \circ)$ is an anti-Leibniz algebra. -/
theorem isAntiLeibniz_leibnizTensorAlg (R L B : Type*) [CommRing R] [LeftLeibnizRing L]
    [LeftLeibnizAlgebra R L] [AntiCommAntiAssocRing B] [AntiCommAntiAssocAlgebra R B] :
    IsAntiLeibniz (LeibnizTensorAlg R L B) :=
  inferInstance

/-! ### Coalgebras, linear duals, and tensor product anti-Leibniz coalgebras -/

private theorem eq_zero_of_forall_evalRight' {k U V : Type*} [Field k] [AddCommGroup U]
    [Module k U] [AddCommGroup V] [Module k V] {t : U ⊗[k] V}
    (h : ∀ η : Module.Dual k V, evalRight η t = 0) : t = 0 := by
  classical
  let b := Module.Basis.ofVectorSpace k V
  refine (TensorProduct.equivFinsuppOfBasisRight b).injective ?_
  ext i
  have heq : ∀ w : U ⊗[k] V,
      TensorProduct.equivFinsuppOfBasisRight b w i = evalRight (b.coord i) w :=
    fun w ↦ TensorProduct.inductionOn w (fun _ _ ↦ by simp) fun _ _ hx hy ↦ by
      simp only [map_add, Finsupp.add_apply, hx, hy]
  rw [heq t, h (b.coord i)]; rfl

private theorem eq_zero_of_dualPair2_zero {k U V : Type*} [Field k] [AddCommGroup U] [Module k U]
    [AddCommGroup V] [Module k V] {t : U ⊗[k] V}
    (h : ∀ (ξ : Module.Dual k U) (η : Module.Dual k V), dualPair2 ξ η t = 0) : t = 0 :=
  eq_zero_of_forall_evalRight' fun η ↦
    (Module.forall_dual_apply_eq_zero_iff k _).mp fun ξ ↦ by
      have hpair : ξ (evalRight η t) = dualPair2 ξ η t :=
        TensorProduct.inductionOn t (fun m n ↦ by simp [mul_comm]) fun x y hx hy ↦ by
          simp only [map_add, hx, hy]
      rw [hpair]; exact h ξ η

private theorem eq_zero_of_dualPair3_zero {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    {t : (V ⊗[k] V) ⊗[k] V} (h : ∀ ξ₁ ξ₂ ξ₃ : Module.Dual k V, dualPair3 ξ₁ ξ₂ ξ₃ t = 0) :
    t = 0 :=
  eq_zero_of_forall_evalRight' fun ξ₃ ↦ eq_zero_of_dualPair2_zero fun ξ₁ ξ₂ ↦ h ξ₁ ξ₂ ξ₃

/-- Predicate that a bilinear map $m : V \to_R V \to_R V$ satisfies the left Leibniz identity
$m x (m y z) = m (m x y) z + m y (m x z)$. -/
class IsLeftLeibnizMul {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (m : V →ₗ[R] V →ₗ[R] V) : Prop where
  /-- Left Leibniz derivation identity for $m$. -/
  leibniz_mul (x y z : V) : m x (m y z) = m (m x y) z + m y (m x z)

/-- Equational characterization of `IsLeftLeibnizMul`. -/
@[simp, grind =] theorem isLeftLeibnizMul_iff {R V : Type*} [CommRing R] [AddCommGroup V]
    [Module R V] (m : V →ₗ[R] V →ₗ[R] V) :
    IsLeftLeibnizMul m ↔ ∀ x y z : V, m x (m y z) = m (m x y) z + m y (m x z) :=
  ⟨fun h ↦ h.leibniz_mul, fun h ↦ ⟨h⟩⟩

/-- An $R$-module $V$ equipped with the bracket `⁅x, y⁆ := m x y` induced by an $R$-bilinear map
$m : V \to_R V \to_R V$. -/
@[expose] def BilLeibnizAlg {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (_m : V →ₗ[R] V →ₗ[R] V) : Type _ := V

namespace BilLeibnizAlg
variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] {m : V →ₗ[R] V →ₗ[R] V}

/-- Additive group structure on `BilLeibnizAlg m`. -/
instance instAddCommGroup : AddCommGroup (BilLeibnizAlg m) := inferInstanceAs (AddCommGroup V)
/-- Module structure over $R$ on `BilLeibnizAlg m`. -/
instance instModule : Module R (BilLeibnizAlg m) := inferInstanceAs (Module R V)
/-- Bracket operation `⁅x, y⁆ = m x y` on `BilLeibnizAlg m`. -/
instance instBracket : Bracket (BilLeibnizAlg m) (BilLeibnizAlg m) where
  bracket x y := m x y
/-- Module finiteness of `BilLeibnizAlg m`. -/
instance instModuleFinite [Module.Finite R V] : Module.Finite R (BilLeibnizAlg m) :=
  inferInstanceAs (Module.Finite R V)
/-- Module freeness of `BilLeibnizAlg m`. -/
instance instModuleFree [Module.Free R V] : Module.Free R (BilLeibnizAlg m) :=
  inferInstanceAs (Module.Free R V)
/-- Canonical $R$-linear equivalence `BilLeibnizAlg m ≃ₗ[R] V`. -/
def toVal (m : V →ₗ[R] V →ₗ[R] V) : BilLeibnizAlg m ≃ₗ[R] V := LinearEquiv.refl R V
/-- Canonical $R$-linear constructor `V ≃ₗ[R] BilLeibnizAlg m`. -/
def ofVal (m : V →ₗ[R] V →ₗ[R] V) : V ≃ₗ[R] BilLeibnizAlg m := LinearEquiv.refl R V

/-- Bracket compatibility of `BilLeibnizAlg.toVal`. -/
@[simp, grind =] theorem toVal_bracket (x y : BilLeibnizAlg m) :
    toVal m ⁅x, y⁆ = m (toVal m x) (toVal m y) := by rfl
/-- Left inverse law `toVal (ofVal v) = v` for `BilLeibnizAlg`. -/
@[simp, grind =] theorem toVal_ofVal (v : V) : toVal m (ofVal m v) = v := by rfl
/-- Right inverse law `ofVal (toVal x) = x` for `BilLeibnizAlg`. -/
@[simp, grind =] theorem ofVal_toVal (x : BilLeibnizAlg m) : ofVal m (toVal m x) = x := by rfl

/-- Canonical `LeftLeibnizRing` instance on `BilLeibnizAlg m` when `IsLeftLeibnizMul m` holds. -/
instance instLeftLeibnizRing [h : IsLeftLeibnizMul m] : LeftLeibnizRing (BilLeibnizAlg m) where
  add_lie x y z := LinearMap.congr_fun (m.map_add x y) z
  lie_add x y z := (m x).map_add y z
  leibniz_lie := h.leibniz_mul

/-- Canonical `LeftLeibnizAlgebra` instance on `BilLeibnizAlg m` when `IsLeftLeibnizMul m`
holds. -/
instance instLeftLeibnizAlgebra [IsLeftLeibnizMul m] :
    LeftLeibnizAlgebra R (BilLeibnizAlg m) where
  smul_lie r x y := LinearMap.congr_fun (m.map_smul r x) y
  lie_smul r x y := (m x).map_smul r y

end BilLeibnizAlg

/-- Predicate that $(B, \Delta)$ is an anti-cocommutative anti-coassociative coalgebra:
$\tau \circ \Delta = -\Delta$ and $(\mathrm{id} \otimes \Delta)\Delta = -(\Delta \otimes
\mathrm{id})\Delta$. -/
def IsAntiCocommAntiCoassocCoalgebra {R B : Type*} [CommRing R] [AddCommGroup B] [Module R B]
    (Δ : B →ₗ[R] B ⊗[R] B) : Prop :=
  (∀ b : B, TensorProduct.comm R B B (Δ b) = -Δ b) ∧
    ∀ b : B, (TensorProduct.assoc R B B B).symm (Δ.lTensor B (Δ b)) = -Δ.rTensor B (Δ b)

/-- Definitional unfolding of `IsAntiCocommAntiCoassocCoalgebra`. -/
theorem isAntiCocommAntiCoassocCoalgebra_def {R B : Type*} [CommRing R] [AddCommGroup B]
    [Module R B] (Δ : B →ₗ[R] B ⊗[R] B) :
    IsAntiCocommAntiCoassocCoalgebra Δ ↔
      (∀ b : B, TensorProduct.comm R B B (Δ b) = -Δ b) ∧
        ∀ b : B, (TensorProduct.assoc R B B B).symm (Δ.lTensor B (Δ b)) = -Δ.rTensor B (Δ b) :=
  Iff.rfl

/-- Equational characterization of `IsAntiCocommAntiCoassocCoalgebra`. -/
@[simp, grind =] theorem isAntiCocommAntiCoassocCoalgebra_iff {R B : Type*} [CommRing R]
    [AddCommGroup B] [Module R B] (Δ : B →ₗ[R] B ⊗[R] B) :
    IsAntiCocommAntiCoassocCoalgebra Δ ↔
      (∀ b : B, TensorProduct.comm R B B (Δ b) = -Δ b) ∧
        ∀ b : B, (TensorProduct.assoc R B B B).symm (Δ.lTensor B (Δ b)) = -Δ.rTensor B (Δ b) :=
  Iff.rfl

/-- Bundled anti-cocommutative anti-coassociative coalgebra structure on an $R$-module $B$. -/
class AntiCocommAntiCoassocCoalgebra (R B : Type*) [CommRing R] [AddCommGroup B] [Module R B] where
  /-- Comultiplication $\Delta : B \to_R B \otimes_R B$. -/
  comul : B →ₗ[R] B ⊗[R] B
  /-- Anti-cocommutativity and anti-coassociativity of `comul`. -/
  coalg_antiCommAntiAssoc : IsAntiCocommAntiCoassocCoalgebra comul

private theorem dualPair2_comm {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (ξ₁ ξ₂ : Module.Dual R M) (t : M ⊗[R] M) :
    dualPair2 ξ₁ ξ₂ (TensorProduct.comm R M M t) = dualPair2 ξ₂ ξ₁ t :=
  TensorProduct.inductionOn t (fun u v ↦ by simp [mul_comm]) fun _ _ hx hy ↦ by
    simp only [map_add, hx, hy]

private theorem dualPair3_rTensor {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (Δ : M →ₗ[R] M ⊗[R] M) (ξ₁ ξ₂ ξ₃ : Module.Dual R M) (t : M ⊗[R] M) :
    dualPair3 ξ₁ ξ₂ ξ₃ (Δ.rTensor M t) = dualPair2 (comulDualMul Δ ξ₁ ξ₂) ξ₃ t := by
  refine TensorProduct.inductionOn t (fun u v ↦ ?_) fun _ _ hx hy ↦ by
    simp only [map_add, hx, hy]
  have h1 : ∀ tw : M ⊗[R] M, dualPair3 ξ₁ ξ₂ ξ₃ (tw ⊗ₜ[R] v) = dualPair2 ξ₁ ξ₂ tw * ξ₃ v :=
    fun tw ↦ TensorProduct.inductionOn tw (fun _ _ ↦ by simp [mul_assoc]) fun _ _ hx hy ↦ by
      simp only [TensorProduct.add_tmul, map_add, add_mul, hx, hy]
  simp [h1]

private theorem dualPair3_assoc_symm_lTensor {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (Δ : M →ₗ[R] M ⊗[R] M) (ξ₁ ξ₂ ξ₃ : Module.Dual R M) (t : M ⊗[R] M) :
    dualPair3 ξ₁ ξ₂ ξ₃ ((TensorProduct.assoc R M M M).symm (Δ.lTensor M t)) =
      dualPair2 ξ₁ (comulDualMul Δ ξ₂ ξ₃) t := by
  refine TensorProduct.inductionOn t (fun u v ↦ ?_) fun _ _ hx hy ↦ by
    simp only [map_add, hx, hy]
  have h2 : ∀ tw : M ⊗[R] M,
      dualPair3 ξ₁ ξ₂ ξ₃ ((TensorProduct.assoc R M M M).symm (u ⊗ₜ[R] tw)) =
        ξ₁ u * dualPair2 ξ₂ ξ₃ tw :=
    fun tw ↦ TensorProduct.inductionOn tw (fun _ _ ↦ by simp [mul_assoc]) fun _ _ hx hy ↦ by
      simp only [TensorProduct.tmul_add, map_add, mul_add, hx, hy]
  simp [h2]

private theorem dualPair3_comm_rTensor_assoc_symm_lTensor {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] (Δ : M →ₗ[R] M ⊗[R] M) (ξ₁ ξ₂ ξ₃ : Module.Dual R M)
    (t : M ⊗[R] M) :
    dualPair3 ξ₁ ξ₂ ξ₃
        ((TensorProduct.comm R M M).rTensor M
          ((TensorProduct.assoc R M M M).symm (Δ.lTensor M t))) =
      dualPair2 ξ₂ (comulDualMul Δ ξ₁ ξ₃) t := by
  have hswap : ∀ w : (M ⊗[R] M) ⊗[R] M,
      dualPair3 ξ₁ ξ₂ ξ₃ ((TensorProduct.comm R M M).rTensor M w) = dualPair3 ξ₂ ξ₁ ξ₃ w :=
    fun w ↦ TensorProduct.inductionOn w
      (fun t1 m ↦ TensorProduct.inductionOn t1 (fun a b ↦ by simp; ring) fun _ _ hx hy ↦ by
        simp only [TensorProduct.add_tmul, map_add, hx, hy])
      fun _ _ hx hy ↦ by simp only [map_add, hx, hy]
  rw [hswap, dualPair3_assoc_symm_lTensor]

/-- Over any commutative ring, an anti-cocommutative anti-coassociative coalgebra induces an
anti-commutative anti-associative dual algebra structure on $B^*$. -/
theorem IsAntiCocommAntiCoassocCoalgebra.isAntiCommAntiAssoc_comulDualMul {R B : Type*}
    [CommRing R] [AddCommGroup B] [Module R B] {Δ : B →ₗ[R] B ⊗[R] B}
    (hΔ : IsAntiCocommAntiCoassocCoalgebra Δ) :
    LinearMap.IsAntiCommAntiAssoc (comulDualMul Δ) := by
  rw [LinearMap.isAntiCommAntiAssoc_iff]
  refine ⟨fun ξ₁ ξ₂ ↦ LinearMap.ext fun b ↦ ?_, fun ξ₁ ξ₂ ξ₃ ↦ LinearMap.ext fun b ↦ ?_⟩
  · have hb := congrArg (dualPair2 ξ₂ ξ₁) (hΔ.1 b)
    rw [dualPair2_comm, map_neg] at hb
    simpa [comulDualMul_apply] using hb
  · have hb := congrArg (dualPair3 ξ₁ ξ₂ ξ₃) (hΔ.2 b)
    rw [dualPair3_assoc_symm_lTensor, map_neg, dualPair3_rTensor] at hb
    have hb' : dualPair2 (comulDualMul Δ ξ₁ ξ₂) ξ₃ (Δ b) =
        -dualPair2 ξ₁ (comulDualMul Δ ξ₂ ξ₃) (Δ b) := by
      rw [hb, neg_neg]
    simpa [comulDualMul_apply] using hb'

/-- Over a field $k$, $(B, \Delta)$ is an anti-cocommutative anti-coassociative coalgebra if and
only if $(B^*, \Delta^*)$ is an anti-commutative anti-associative algebra. -/
theorem isAntiCocommAntiCoassocCoalgebra_iff_dual {k B : Type*} [Field k] [AddCommGroup B]
    [Module k B] (Δ : B →ₗ[k] B ⊗[k] B) :
    IsAntiCocommAntiCoassocCoalgebra Δ ↔ IsAntiCommAntiAssoc (CoalgDual Δ) := by
  rw [BilAlg.isAntiCommAntiAssoc_iff_linearMap]
  refine ⟨IsAntiCocommAntiCoassocCoalgebra.isAntiCommAntiAssoc_comulDualMul,
    fun h ↦ ⟨fun b ↦ ?_, fun b ↦ ?_⟩⟩
  · refine sub_eq_zero.mp (eq_zero_of_dualPair2_zero fun ξ₁ ξ₂ ↦ ?_)
    rw [map_sub, dualPair2_comm, map_neg]
    have hb := LinearMap.congr_fun (h.antiComm ξ₂ ξ₁) b
    simp only [LinearMap.neg_apply, comulDualMul_apply] at hb
    linear_combination hb
  · refine sub_eq_zero.mp (eq_zero_of_dualPair3_zero fun ξ₁ ξ₂ ξ₃ ↦ ?_)
    rw [map_sub, dualPair3_assoc_symm_lTensor, map_neg, dualPair3_rTensor]
    have hb := LinearMap.congr_fun (h.antiAssoc ξ₁ ξ₂ ξ₃) b
    simp only [LinearMap.neg_apply, comulDualMul_apply] at hb
    linear_combination hb

/-- Predicate that $(L, \delta)$ is a Leibniz coalgebra:
$(\delta \otimes \mathrm{id})\delta(x) + (\tau \otimes \mathrm{id})(\mathrm{id} \otimes
\delta)\delta(x) - (\mathrm{id} \otimes \delta)\delta(x) = 0$. -/
def IsLeibnizCoalgebra {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    (δ : L →ₗ[R] L ⊗[R] L) : Prop :=
  ∀ x : L, δ.rTensor L (δ x) +
    (TensorProduct.comm R L L).rTensor L
      ((TensorProduct.assoc R L L L).symm (δ.lTensor L (δ x))) -
    (TensorProduct.assoc R L L L).symm (δ.lTensor L (δ x)) = 0

/-- Definitional unfolding of `IsLeibnizCoalgebra`. -/
theorem isLeibnizCoalgebra_def {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    (δ : L →ₗ[R] L ⊗[R] L) :
    IsLeibnizCoalgebra δ ↔
      ∀ x : L, δ.rTensor L (δ x) +
        (TensorProduct.comm R L L).rTensor L
          ((TensorProduct.assoc R L L L).symm (δ.lTensor L (δ x))) -
        (TensorProduct.assoc R L L L).symm (δ.lTensor L (δ x)) = 0 :=
  Iff.rfl

/-- Equational characterization of `IsLeibnizCoalgebra`. -/
@[simp, grind =] theorem isLeibnizCoalgebra_iff {R L : Type*} [CommRing R] [AddCommGroup L]
    [Module R L] (δ : L →ₗ[R] L ⊗[R] L) :
    IsLeibnizCoalgebra δ ↔
      ∀ x : L, δ.rTensor L (δ x) +
        (TensorProduct.comm R L L).rTensor L
          ((TensorProduct.assoc R L L L).symm (δ.lTensor L (δ x))) -
        (TensorProduct.assoc R L L L).symm (δ.lTensor L (δ x)) = 0 :=
  Iff.rfl

/-- Bundled Leibniz coalgebra structure on an $R$-module $L$. -/
class LeibnizCoalgebra (R L : Type*) [CommRing R] [AddCommGroup L] [Module R L] where
  /-- Comultiplication $\delta : L \to_R L \otimes_R L$. -/
  comul : L →ₗ[R] L ⊗[R] L
  /-- Leibniz coidentity on `comul`. -/
  coalg_leibniz : IsLeibnizCoalgebra comul

/-- Dual bracket algebra $(L^*, \delta^*)$ associated to $\delta : L \to_R L \otimes_R L$. -/
abbrev LeibnizCoalgDual {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    (δ : L →ₗ[R] L ⊗[R] L) : Type _ :=
  BilLeibnizAlg (comulDualMul δ)

/-- Over any commutative ring, a Leibniz coalgebra $(L, \delta)$ induces a left Leibniz bracket on
$L^*$. -/
theorem IsLeibnizCoalgebra.isLeftLeibnizMul {R L : Type*} [CommRing R] [AddCommGroup L]
    [Module R L] {δ : L →ₗ[R] L ⊗[R] L} (hδ : IsLeibnizCoalgebra δ) :
    IsLeftLeibnizMul (comulDualMul δ) where
  leibniz_mul ξ₁ ξ₂ ξ₃ := LinearMap.ext fun x ↦ by
    have hx := congrArg (dualPair3 ξ₁ ξ₂ ξ₃) (hδ x)
    rw [map_sub, map_add, map_zero, dualPair3_rTensor,
      dualPair3_comm_rTensor_assoc_symm_lTensor, dualPair3_assoc_symm_lTensor] at hx
    simp only [LinearMap.add_apply, comulDualMul_apply]
    linear_combination -hx

/-- Over a field $k$, $(L, \delta)$ is a Leibniz coalgebra if and only if $(L^*, \delta^*)$
satisfies the left Leibniz identity. -/
theorem isLeibnizCoalgebra_iff_dual {k L : Type*} [Field k] [AddCommGroup L] [Module k L]
    (δ : L →ₗ[k] L ⊗[k] L) : IsLeibnizCoalgebra δ ↔ IsLeftLeibnizMul (comulDualMul δ) := by
  refine ⟨IsLeibnizCoalgebra.isLeftLeibnizMul,
    fun h x ↦ eq_zero_of_dualPair3_zero fun ξ₁ ξ₂ ξ₃ ↦ ?_⟩
  rw [map_sub, map_add, dualPair3_rTensor, dualPair3_comm_rTensor_assoc_symm_lTensor,
    dualPair3_assoc_symm_lTensor]
  have hx := LinearMap.congr_fun (h.leibniz_mul ξ₁ ξ₂ ξ₃) x
  simp only [LinearMap.add_apply, comulDualMul_apply] at hx
  linear_combination -hx

/-- Tensor product comultiplication $\tilde{\Delta}(x \otimes b) = \delta(x) \bullet \Delta(b)$ on
$L \otimes_R B$. -/
def tensorComul {R L B : Type*} [CommRing R] [AddCommGroup L] [Module R L] [AddCommGroup B]
    [Module R B] (δ : L →ₗ[R] L ⊗[R] L) (Δ : B →ₗ[R] B ⊗[R] B) :
    (L ⊗[R] B) →ₗ[R] (L ⊗[R] B) ⊗[R] (L ⊗[R] B) :=
  (TensorProduct.tensorTensorTensorComm R L L B B).toLinearMap ∘ₗ TensorProduct.map δ Δ

/-- Evaluation of `tensorComul` on pure tensors. -/
@[simp, grind =] theorem tensorComul_tmul {R L B : Type*} [CommRing R] [AddCommGroup L]
    [Module R L] [AddCommGroup B] [Module R B] (δ : L →ₗ[R] L ⊗[R] L) (Δ : B →ₗ[R] B ⊗[R] B)
    (x : L) (b : B) :
    tensorComul δ Δ (x ⊗ₜ[R] b) =
      TensorProduct.tensorTensorTensorComm R L L B B (δ x ⊗ₜ[R] Δ b) := by rfl

private def bullet2 {R L B : Type*} [CommRing R] [AddCommGroup L] [Module R L] [AddCommGroup B]
    [Module R B] :
    (L ⊗[R] L) →ₗ[R] (B ⊗[R] B) →ₗ[R] (L ⊗[R] B) ⊗[R] (L ⊗[R] B) :=
  TensorProduct.curry (TensorProduct.tensorTensorTensorComm R L L B B).toLinearMap

@[simp] private theorem bullet2_tmul {R L B : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    [AddCommGroup B] [Module R B] (x₁ x₂ : L) (b₁ b₂ : B) :
    bullet2 (R := R) (x₁ ⊗ₜ[R] x₂) (b₁ ⊗ₜ[R] b₂) = (x₁ ⊗ₜ[R] b₁) ⊗ₜ[R] (x₂ ⊗ₜ[R] b₂) := rfl

private def bullet3 {R L B : Type*} [CommRing R] [AddCommGroup L] [Module R L] [AddCommGroup B]
    [Module R B] :
    ((L ⊗[R] L) ⊗[R] L) →ₗ[R] ((B ⊗[R] B) ⊗[R] B) →ₗ[R]
      ((L ⊗[R] B) ⊗[R] (L ⊗[R] B)) ⊗[R] (L ⊗[R] B) :=
  TensorProduct.curry <|
    ((TensorProduct.tensorTensorTensorComm R L L B B).rTensor (L ⊗[R] B)).toLinearMap ∘ₗ
      (TensorProduct.tensorTensorTensorComm R (L ⊗[R] L) L (B ⊗[R] B) B).toLinearMap

@[simp] private theorem bullet3_tmul {R L B : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    [AddCommGroup B] [Module R B] (x₁ x₂ x₃ : L) (b₁ b₂ b₃ : B) :
    bullet3 (R := R) ((x₁ ⊗ₜ[R] x₂) ⊗ₜ[R] x₃) ((b₁ ⊗ₜ[R] b₂) ⊗ₜ[R] b₃) =
      ((x₁ ⊗ₜ[R] b₁) ⊗ₜ[R] (x₂ ⊗ₜ[R] b₂)) ⊗ₜ[R] (x₃ ⊗ₜ[R] b₃) := rfl

private theorem rTensor_bullet2 {R L B : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    [AddCommGroup B] [Module R B] (δ : L →ₗ[R] L ⊗[R] L) (Δ : B →ₗ[R] B ⊗[R] B)
    (u : L ⊗[R] L) (v : B ⊗[R] B) :
    (tensorComul δ Δ).rTensor (L ⊗[R] B) (bullet2 u v) =
      bullet3 (δ.rTensor L u) (Δ.rTensor B v) := by
  refine TensorProduct.inductionOn u (fun x₁ x₂ ↦ ?_) fun _ _ hx hy ↦ by
    simp only [map_add, LinearMap.add_apply, hx, hy]
  refine TensorProduct.inductionOn v (fun b₁ b₂ ↦ ?_) fun _ _ hx hy ↦ by
    simp only [map_add, hx, hy]
  simp only [bullet2_tmul, LinearMap.rTensor_tmul, tensorComul_tmul]
  refine TensorProduct.inductionOn (δ x₁) (fun y₁ y₂ ↦ ?_) fun _ _ hx hy ↦ by
    simp only [TensorProduct.add_tmul, map_add, LinearMap.add_apply, hx, hy]
  refine TensorProduct.inductionOn (Δ b₁) (fun c₁ c₂ ↦ ?_) fun _ _ hx hy ↦ by
    simp only [TensorProduct.tmul_add, TensorProduct.add_tmul, map_add, hx, hy]
  rfl

private theorem assoc_symm_lTensor_bullet2 {R L B : Type*} [CommRing R] [AddCommGroup L]
    [Module R L] [AddCommGroup B] [Module R B] (δ : L →ₗ[R] L ⊗[R] L) (Δ : B →ₗ[R] B ⊗[R] B)
    (u : L ⊗[R] L) (v : B ⊗[R] B) :
    (TensorProduct.assoc R (L ⊗[R] B) (L ⊗[R] B) (L ⊗[R] B)).symm
        ((tensorComul δ Δ).lTensor (L ⊗[R] B) (bullet2 u v)) =
      bullet3 ((TensorProduct.assoc R L L L).symm (δ.lTensor L u))
        ((TensorProduct.assoc R B B B).symm (Δ.lTensor B v)) := by
  refine TensorProduct.inductionOn u (fun x₁ x₂ ↦ ?_) fun _ _ hx hy ↦ by
    simp only [map_add, LinearMap.add_apply, hx, hy]
  refine TensorProduct.inductionOn v (fun b₁ b₂ ↦ ?_) fun _ _ hx hy ↦ by
    simp only [map_add, hx, hy]
  simp only [bullet2_tmul, LinearMap.lTensor_tmul, tensorComul_tmul]
  refine TensorProduct.inductionOn (δ x₂) (fun y₁ y₂ ↦ ?_) fun _ _ hx hy ↦ by
    simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add, LinearMap.add_apply, hx,
      hy]
  refine TensorProduct.inductionOn (Δ b₂) (fun c₁ c₂ ↦ ?_) fun _ _ hx hy ↦ by
    simp only [TensorProduct.tmul_add, map_add, hx, hy]
  rfl

private theorem comm_rTensor_bullet3 {R L B : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    [AddCommGroup B] [Module R B] (u : (L ⊗[R] L) ⊗[R] L) (v : (B ⊗[R] B) ⊗[R] B) :
    (TensorProduct.comm R (L ⊗[R] B) (L ⊗[R] B)).rTensor (L ⊗[R] B) (bullet3 u v) =
      bullet3 ((TensorProduct.comm R L L).rTensor L u)
        ((TensorProduct.comm R B B).rTensor B v) := by
  refine TensorProduct.inductionOn u
    (fun u₁ x₃ ↦ TensorProduct.inductionOn u₁ (fun x₁ x₂ ↦ ?_) fun _ _ hx hy ↦ by
      simp only [TensorProduct.add_tmul, map_add, LinearMap.add_apply, hx, hy])
    fun _ _ hx hy ↦ by simp only [map_add, LinearMap.add_apply, hx, hy]
  refine TensorProduct.inductionOn v
    (fun v₁ b₃ ↦ TensorProduct.inductionOn v₁ (fun b₁ b₂ ↦ rfl) fun _ _ hx hy ↦ by
      simp only [TensorProduct.add_tmul, map_add, hx, hy])
    fun _ _ hx hy ↦ by simp only [map_add, hx, hy]

/-- If $(L, \delta)$ is a Leibniz coalgebra and $(B, \Delta)$ is an anti-cocommutative
anti-coassociative coalgebra over $R$, then $(L \otimes_R B, \tilde{\Delta})$ is an anti-Leibniz
coalgebra. -/
theorem isAntiLeibnizCoalgebra_tensorComul {R L B : Type*} [CommRing R] [AddCommGroup L]
    [Module R L] [AddCommGroup B] [Module R B] {δ : L →ₗ[R] L ⊗[R] L} {Δ : B →ₗ[R] B ⊗[R] B}
    (hL : IsLeibnizCoalgebra δ) (hB : IsAntiCocommAntiCoassocCoalgebra Δ) :
    IsAntiLeibnizCoalgebra (tensorComul δ Δ) := by
  let Δt := tensorComul δ Δ
  let α := (TensorProduct.assoc R (L ⊗[R] B) (L ⊗[R] B) (L ⊗[R] B)).symm
  let τ := (TensorProduct.comm R (L ⊗[R] B) (L ⊗[R] B)).rTensor (L ⊗[R] B)
  intro t
  refine TensorProduct.inductionOn t (fun x b ↦ ?_) fun t₁ t₂ ht₁ ht₂ ↦ by
    change Δt.rTensor _ (Δt (t₁ + t₂)) + α (Δt.lTensor _ (Δt (t₁ + t₂))) +
      τ (α (Δt.lTensor _ (Δt (t₁ + t₂)))) = 0
    simp only [map_add]
    calc (Δt.rTensor _ (Δt t₁) + Δt.rTensor _ (Δt t₂)) +
          (α (Δt.lTensor _ (Δt t₁)) + α (Δt.lTensor _ (Δt t₂))) +
          (τ (α (Δt.lTensor _ (Δt t₁))) + τ (α (Δt.lTensor _ (Δt t₂))))
        = (Δt.rTensor _ (Δt t₁) + α (Δt.lTensor _ (Δt t₁)) + τ (α (Δt.lTensor _ (Δt t₁)))) +
          (Δt.rTensor _ (Δt t₂) + α (Δt.lTensor _ (Δt t₂)) + τ (α (Δt.lTensor _ (Δt t₂)))) := by
          abel
      _ = 0 := by rw [ht₁, ht₂, add_zero]
  have htx : tensorComul δ Δ (x ⊗ₜ[R] b) = bullet2 (δ x) (Δ b) := rfl
  rw [htx, rTensor_bullet2, assoc_symm_lTensor_bullet2, comm_rTensor_bullet3]
  have hB2 : (TensorProduct.assoc R B B B).symm (Δ.lTensor B (Δ b)) = -Δ.rTensor B (Δ b) := hB.2 b
  have hB3 : (TensorProduct.comm R B B).rTensor B (-Δ.rTensor B (Δ b)) = Δ.rTensor B (Δ b) := by
    rw [map_neg]
    have hcomm : ∀ w : B ⊗[R] B,
        (TensorProduct.comm R B B).rTensor B (Δ.rTensor B w) = -Δ.rTensor B w :=
      fun w ↦ TensorProduct.inductionOn w
        (fun b₁ b₂ ↦ by simp [hB.1 b₁, TensorProduct.neg_tmul])
        fun _ _ hx hy ↦ by simp only [map_add, hx, hy, neg_add_rev]; abel
    rw [hcomm, neg_neg]
  rw [hB2, hB3, map_neg]
  calc
    bullet3 (δ.rTensor L (δ x)) (Δ.rTensor B (Δ b)) +
        -bullet3 ((TensorProduct.assoc R L L L).symm (δ.lTensor L (δ x))) (Δ.rTensor B (Δ b)) +
        bullet3 ((TensorProduct.comm R L L).rTensor L
          ((TensorProduct.assoc R L L L).symm (δ.lTensor L (δ x)))) (Δ.rTensor B (Δ b))
      = bullet3 (δ.rTensor L (δ x) +
          (TensorProduct.comm R L L).rTensor L
            ((TensorProduct.assoc R L L L).symm (δ.lTensor L (δ x))) -
          (TensorProduct.assoc R L L L).symm (δ.lTensor L (δ x))) (Δ.rTensor B (Δ b)) := by
        simp only [map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply]; abel
    _ = 0 := by rw [hL x, map_zero, LinearMap.zero_apply]

private theorem IsAntiLeibnizCoalgebra.congr_equiv {R M A : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [AddCommGroup A] [Module R A] {Δ : M →ₗ[R] M ⊗[R] M}
    (hΔ : IsAntiLeibnizCoalgebra Δ) (e : M ≃ₗ[R] A) :
    IsAntiLeibnizCoalgebra
      (TensorProduct.map e.toLinearMap e.toLinearMap ∘ₗ Δ ∘ₗ e.symm.toLinearMap) := by
  let Δ' := TensorProduct.map e.toLinearMap e.toLinearMap ∘ₗ Δ ∘ₗ e.symm.toLinearMap
  let e₂ := TensorProduct.map e.toLinearMap e.toLinearMap
  let e₃ := TensorProduct.map e₂ e.toLinearMap
  intro a
  have hr : ∀ t : M ⊗[R] M, Δ'.rTensor A (e₂ t) = e₃ (Δ.rTensor M t) :=
    fun t ↦ TensorProduct.inductionOn t (fun u v ↦ by simp [Δ', e₂, e₃]) fun _ _ hx hy ↦ by
      simp only [map_add, hx, hy]
  have hl : ∀ t : M ⊗[R] M,
      (TensorProduct.assoc R A A A).symm (Δ'.lTensor A (e₂ t)) =
        e₃ ((TensorProduct.assoc R M M M).symm (Δ.lTensor M t)) :=
    fun t ↦ TensorProduct.inductionOn t
      (fun u v ↦ by
        simp only [e₂, TensorProduct.map_tmul, LinearMap.lTensor_tmul, Δ', LinearMap.comp_apply,
          LinearEquiv.coe_coe, e.symm_apply_apply]
        exact TensorProduct.inductionOn (Δ v) (fun _ _ ↦ rfl) fun _ _ hx hy ↦ by
          simp only [TensorProduct.tmul_add, map_add, hx, hy])
      fun _ _ hx hy ↦ by simp only [map_add, hx, hy]
  have hc : ∀ w : (M ⊗[R] M) ⊗[R] M,
      (TensorProduct.comm R A A).rTensor A (e₃ w) =
        e₃ ((TensorProduct.comm R M M).rTensor M w) :=
    fun w ↦ TensorProduct.inductionOn w
      (fun w₁ m ↦ TensorProduct.inductionOn w₁ (fun _ _ ↦ rfl) fun _ _ hx hy ↦ by
        simp only [TensorProduct.add_tmul, map_add, hx, hy])
      fun _ _ hx hy ↦ by simp only [map_add, hx, hy]
  change Δ'.rTensor A (e₂ (Δ (e.symm a))) +
    (TensorProduct.assoc R A A A).symm (Δ'.lTensor A (e₂ (Δ (e.symm a)))) +
    (TensorProduct.comm R A A).rTensor A
      ((TensorProduct.assoc R A A A).symm (Δ'.lTensor A (e₂ (Δ (e.symm a))))) = 0
  rw [hr, hl, hc, ← map_add, ← map_add, hΔ (e.symm a), map_zero]

/-- Bilinear bullet map $(x_1 \otimes x_2) \bullet (b_1 \otimes b_2) =
(x_1 \otimes b_1) \otimes (x_2 \otimes b_2)$ valued in
`LeibnizTensorAlg R L B ⊗[R] LeibnizTensorAlg R L B`. -/
def leibnizTensorBullet (R L B : Type*) [CommRing R] [LeftLeibnizRing L] [LeftLeibnizAlgebra R L]
    [NonUnitalNonAssocRing B] [Module R B] [IsScalarTower R B B] [SMulCommClass R B B] :
    (L ⊗[R] L) →ₗ[R] (B ⊗[R] B) →ₗ[R]
      LeibnizTensorAlg R L B ⊗[R] LeibnizTensorAlg R L B :=
  TensorProduct.curry <|
    TensorProduct.map (BilAlg.ofVal (leibnizTensorBil R L B)).toLinearMap
        (BilAlg.ofVal (leibnizTensorBil R L B)).toLinearMap ∘ₗ
      (TensorProduct.tensorTensorTensorComm R L L B B).toLinearMap

/-- Evaluation of `leibnizTensorBullet` on pure tensors. -/
@[simp, grind =] theorem leibnizTensorBullet_tmul {R L B : Type*} [CommRing R] [LeftLeibnizRing L]
    [LeftLeibnizAlgebra R L] [NonUnitalNonAssocRing B] [Module R B] [IsScalarTower R B B]
    [SMulCommClass R B B] (x₁ x₂ : L) (b₁ b₂ : B) :
    leibnizTensorBullet R L B (x₁ ⊗ₜ[R] x₂) (b₁ ⊗ₜ[R] b₂) =
      LeibnizTensorAlg.tmul R x₁ b₁ ⊗ₜ[R] LeibnizTensorAlg.tmul R x₂ b₂ := by rfl

/-- Tensor product comultiplication $\tilde{\Delta}$ transported to `LeibnizTensorAlg R L B`. -/
def leibnizTensorComul {R L B : Type*} [CommRing R] [LeftLeibnizRing L] [LeftLeibnizAlgebra R L]
    [NonUnitalNonAssocRing B] [Module R B] [IsScalarTower R B B] [SMulCommClass R B B]
    (δ : L →ₗ[R] L ⊗[R] L) (Δ : B →ₗ[R] B ⊗[R] B) :
    LeibnizTensorAlg R L B →ₗ[R] LeibnizTensorAlg R L B ⊗[R] LeibnizTensorAlg R L B :=
  TensorProduct.map (BilAlg.ofVal (leibnizTensorBil R L B)).toLinearMap
      (BilAlg.ofVal (leibnizTensorBil R L B)).toLinearMap ∘ₗ
    tensorComul δ Δ ∘ₗ (BilAlg.toVal (leibnizTensorBil R L B)).toLinearMap

/-- Evaluation of `leibnizTensorComul` on pure tensors `LeibnizTensorAlg.tmul R x b`. -/
@[simp, grind =] theorem leibnizTensorComul_tmul {R L B : Type*} [CommRing R] [LeftLeibnizRing L]
    [LeftLeibnizAlgebra R L] [NonUnitalNonAssocRing B] [Module R B] [IsScalarTower R B B]
    [SMulCommClass R B B] (δ : L →ₗ[R] L ⊗[R] L) (Δ : B →ₗ[R] B ⊗[R] B) (x : L) (b : B) :
    leibnizTensorComul δ Δ (LeibnizTensorAlg.tmul R x b) =
      leibnizTensorBullet R L B (δ x) (Δ b) := by
  simp [leibnizTensorComul, leibnizTensorBullet, tensorComul, LeibnizTensorAlg.tmul]

/-- If $(L, \delta)$ is a Leibniz coalgebra and $(B, \Delta)$ is an anti-cocommutative
anti-coassociative coalgebra, then `leibnizTensorComul δ Δ` makes `LeibnizTensorAlg R L B` an
anti-Leibniz coalgebra. -/
theorem isAntiLeibnizCoalgebra_leibnizTensorComul {R L B : Type*} [CommRing R]
    [LeftLeibnizRing L] [LeftLeibnizAlgebra R L] [NonUnitalNonAssocRing B] [Module R B]
    [IsScalarTower R B B] [SMulCommClass R B B] {δ : L →ₗ[R] L ⊗[R] L} {Δ : B →ₗ[R] B ⊗[R] B}
    (hL : IsLeibnizCoalgebra δ) (hB : IsAntiCocommAntiCoassocCoalgebra Δ) :
    IsAntiLeibnizCoalgebra (leibnizTensorComul δ Δ) :=
  (isAntiLeibnizCoalgebra_tensorComul hL hB).congr_equiv (BilAlg.ofVal (leibnizTensorBil R L B))

/-! ### Quadratic anti-commutative anti-associative algebras and their dual coalgebras -/

/-- A finite-dimensional quadratic anti-commutative anti-associative algebra $(B, \varpi)$ over a
field $k$: an anti-commutative anti-associative algebra equipped with a symmetric,
associative-invariant, nondegenerate bilinear form. -/
structure QuadraticAntiCommAntiAssocAlgebra (k B : Type*) [Field k] [AntiCommAntiAssocRing B]
    [AntiCommAntiAssocAlgebra k B] [FiniteDimensional k B] where
  /-- The underlying bilinear form $\varpi : B \to_k B \to_k k$. -/
  form : B →ₗ[k] B →ₗ[k] k
  /-- Symmetry $\varpi(b_1, b_2) = \varpi(b_2, b_1)$. -/
  symm : IsSymmetricForm form
  /-- Invariance $\varpi(b_1 b_2, b_3) = \varpi(b_1, b_2 b_3)$. -/
  assoc_inv : IsAssocInvariantForm form
  /-- Nondegeneracy of $\varpi$. -/
  nondeg : IsNondegenerateForm form

/-- Induced bilinear pairing $\varpi_2(u_1 \otimes u_2, v_1 \otimes v_2) = \varpi(u_1, v_1)
\varpi(u_2, v_2)$ on $B \otimes_R B$. -/
def quadForm2 {R B : Type*} [CommRing R] [AddCommGroup B] [Module R B]
    (ϖ : B →ₗ[R] B →ₗ[R] R) : (B ⊗[R] B) →ₗ[R] (B ⊗[R] B) →ₗ[R] R :=
  TensorProduct.curry <|
    LinearMap.mul' R R ∘ₗ TensorProduct.map (TensorProduct.lift ϖ) (TensorProduct.lift ϖ) ∘ₗ
      (TensorProduct.tensorTensorTensorComm R B B B B).toLinearMap

/-- Evaluation of `quadForm2` on pure tensors. -/
@[simp, grind =] theorem quadForm2_tmul {R B : Type*} [CommRing R] [AddCommGroup B] [Module R B]
    (ϖ : B →ₗ[R] B →ₗ[R] R) (u₁ u₂ v₁ v₂ : B) :
    quadForm2 ϖ (u₁ ⊗ₜ[R] u₂) (v₁ ⊗ₜ[R] v₂) = ϖ u₁ v₁ * ϖ u₂ v₂ := by
  simp [quadForm2]

/-- Linear equivalence $B \simeq_k B^*$ induced by a nondegenerate bilinear form on a
finite-dimensional space. -/
noncomputable def QuadraticAntiCommAntiAssocAlgebra.formEquiv {k B : Type*} [Field k]
    [AntiCommAntiAssocRing B] [AntiCommAntiAssocAlgebra k B] [FiniteDimensional k B]
    (Q : QuadraticAntiCommAntiAssocAlgebra k B) : B ≃ₗ[k] Module.Dual k B :=
  LinearEquiv.ofBijective Q.form <| by
    have hinj : Function.Injective Q.form :=
      LinearMap.ker_eq_bot.mp (eq_bot_iff.mpr fun x hx ↦ Q.nondeg x (LinearMap.congr_fun hx))
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      Subspace.dual_finrank_eq.symm).mp hinj⟩

@[simp] private theorem form_formEquiv_symm {k B : Type*} [Field k] [AntiCommAntiAssocRing B]
    [AntiCommAntiAssocAlgebra k B] [FiniteDimensional k B]
    (Q : QuadraticAntiCommAntiAssocAlgebra k B) (ξ : Module.Dual k B) :
    Q.form (Q.formEquiv.symm ξ) = ξ :=
  Q.formEquiv.apply_symm_apply ξ

private theorem quadForm2_eq_dualPair2 {k B : Type*} [Field k] [AntiCommAntiAssocRing B]
    [AntiCommAntiAssocAlgebra k B] [FiniteDimensional k B]
    (Q : QuadraticAntiCommAntiAssocAlgebra k B) (t : B ⊗[k] B) (b₂ b₃ : B) :
    quadForm2 Q.form t (b₂ ⊗ₜ[k] b₃) = dualPair2 (Q.form b₂) (Q.form b₃) t :=
  TensorProduct.inductionOn t (fun u₁ u₂ ↦ by simp [Q.symm u₁ b₂, Q.symm u₂ b₃]) fun _ _ hx hy ↦ by
    simp only [map_add, LinearMap.add_apply, hx, hy]

/-- Two elements of $B \otimes_k B$ are equal if they have equal `quadForm2 Q.form` pairings
against all pure tensors $b_2 \otimes b_3$. -/
theorem eq_of_forall_quadForm2_tmul {k B : Type*} [Field k] [AntiCommAntiAssocRing B]
    [AntiCommAntiAssocAlgebra k B] [FiniteDimensional k B]
    (Q : QuadraticAntiCommAntiAssocAlgebra k B) {t₁ t₂ : B ⊗[k] B}
    (h : ∀ b₂ b₃ : B, quadForm2 Q.form t₁ (b₂ ⊗ₜ[k] b₃) = quadForm2 Q.form t₂ (b₂ ⊗ₜ[k] b₃)) :
    t₁ = t₂ := by
  refine sub_eq_zero.mp (eq_zero_of_dualPair2_zero fun ξ η ↦ ?_)
  obtain ⟨b₂, rfl⟩ := Q.formEquiv.surjective ξ
  obtain ⟨b₃, rfl⟩ := Q.formEquiv.surjective η
  change dualPair2 (Q.form b₂) (Q.form b₃) (t₁ - t₂) = 0
  rw [map_sub, ← quadForm2_eq_dualPair2, ← quadForm2_eq_dualPair2, h b₂ b₃, sub_self]

/-- Dual comultiplication $\Delta_\varpi : B \to_k B \otimes_k B$ characterized by
$\varpi_2(\Delta_\varpi(b_1), b_2 \otimes b_3) = \varpi(b_1, b_2 b_3)$. -/
noncomputable def quadDualComul {k B : Type*} [Field k] [AntiCommAntiAssocRing B]
    [AntiCommAntiAssocAlgebra k B] [FiniteDimensional k B]
    (Q : QuadraticAntiCommAntiAssocAlgebra k B) : B →ₗ[k] B ⊗[k] B :=
  TensorProduct.map Q.formEquiv.symm.toLinearMap Q.formEquiv.symm.toLinearMap ∘ₗ
    (TensorProduct.dualDistribEquiv k B B).symm.toLinearMap ∘ₗ
    Module.Dual.transpose (TensorProduct.lift (mulBil k B)) ∘ₗ Q.form

/-- Defining pairing property $\varpi_2(\Delta_\varpi(b_1), b_2 \otimes b_3) =
\varpi(b_1, b_2 b_3)$ of `quadDualComul`. -/
@[simp, grind =] theorem quadForm2_quadDualComul_tmul {k B : Type*} [Field k]
    [AntiCommAntiAssocRing B] [AntiCommAntiAssocAlgebra k B] [FiniteDimensional k B]
    (Q : QuadraticAntiCommAntiAssocAlgebra k B) (b₁ b₂ b₃ : B) :
    quadForm2 Q.form (quadDualComul Q b₁) (b₂ ⊗ₜ[k] b₃) = Q.form b₁ (b₂ * b₃) := by
  let φ : Module.Dual k (B ⊗[k] B) :=
    Module.Dual.transpose (TensorProduct.lift (mulBil k B)) (Q.form b₁)
  have hgen : ∀ t : Module.Dual k B ⊗[k] Module.Dual k B,
      quadForm2 Q.form
        (TensorProduct.map Q.formEquiv.symm.toLinearMap Q.formEquiv.symm.toLinearMap t)
        (b₂ ⊗ₜ[k] b₃) = TensorProduct.dualDistribEquiv k B B t (b₂ ⊗ₜ[k] b₃) :=
    fun t ↦ TensorProduct.inductionOn t (fun f g ↦ by simp [mul_comm]) fun _ _ hx hy ↦ by
      simp only [map_add, LinearMap.add_apply, hx, hy]
  change quadForm2 Q.form
    (TensorProduct.map Q.formEquiv.symm.toLinearMap Q.formEquiv.symm.toLinearMap
      ((TensorProduct.dualDistribEquiv k B B).symm φ)) (b₂ ⊗ₜ[k] b₃) = _
  rw [hgen, LinearEquiv.apply_symm_apply]; rfl

/-- Uniqueness of the dual comultiplication $\Delta_\varpi$ determined by its `quadForm2`
pairing. -/
theorem eq_quadDualComul_of_quadForm2 {k B : Type*} [Field k] [AntiCommAntiAssocRing B]
    [AntiCommAntiAssocAlgebra k B] [FiniteDimensional k B]
    (Q : QuadraticAntiCommAntiAssocAlgebra k B) {Δ : B →ₗ[k] B ⊗[k] B}
    (h : ∀ b₁ b₂ b₃ : B, quadForm2 Q.form (Δ b₁) (b₂ ⊗ₜ[k] b₃) = Q.form b₁ (b₂ * b₃)) :
    Δ = quadDualComul Q :=
  LinearMap.ext fun b₁ ↦ eq_of_forall_quadForm2_tmul Q fun b₂ b₃ ↦ by
    rw [h b₁ b₂ b₃, quadForm2_quadDualComul_tmul]

/-- For any quadratic anti-commutative anti-associative algebra $(B, \varpi)$, $(B, \Delta_\varpi)$
is an anti-cocommutative anti-coassociative coalgebra. -/
theorem isAntiCocommAntiCoassocCoalgebra_quadDualComul {k B : Type*} [Field k]
    [AntiCommAntiAssocRing B] [AntiCommAntiAssocAlgebra k B] [FiniteDimensional k B]
    (Q : QuadraticAntiCommAntiAssocAlgebra k B) :
    IsAntiCocommAntiCoassocCoalgebra (quadDualComul Q) := by
  refine ⟨fun b ↦ eq_of_forall_quadForm2_tmul Q fun b₁ b₂ ↦ ?_, fun b ↦ ?_⟩
  · have hcomm : ∀ t : B ⊗[k] B,
        quadForm2 Q.form (TensorProduct.comm k B B t) (b₁ ⊗ₜ[k] b₂) =
          quadForm2 Q.form t (b₂ ⊗ₜ[k] b₁) :=
      fun t ↦ TensorProduct.inductionOn t (fun u v ↦ by simp [mul_comm]) fun _ _ hx hy ↦ by
        simp only [map_add, LinearMap.add_apply, hx, hy]
    rw [hcomm, quadForm2_quadDualComul_tmul, mul_anticomm b₂ b₁, map_neg, map_neg,
      LinearMap.neg_apply, quadForm2_quadDualComul_tmul]
  · refine sub_eq_zero.mp (eq_zero_of_dualPair3_zero fun ξ₁ ξ₂ ξ₃ ↦ ?_)
    obtain ⟨b₁, rfl⟩ := Q.formEquiv.surjective ξ₁
    obtain ⟨b₂, rfl⟩ := Q.formEquiv.surjective ξ₂
    obtain ⟨b₃, rfl⟩ := Q.formEquiv.surjective ξ₃
    change dualPair3 (Q.form b₁) (Q.form b₂) (Q.form b₃) _ = 0
    rw [map_sub, map_neg, dualPair3_assoc_symm_lTensor, dualPair3_rTensor]
    have hmul : ∀ c₁ c₂ : B,
        comulDualMul (quadDualComul Q) (Q.form c₁) (Q.form c₂) = Q.form (c₁ * c₂) :=
      fun c₁ c₂ ↦ LinearMap.ext fun x ↦ by
        rw [comulDualMul_apply, ← quadForm2_eq_dualPair2, quadForm2_quadDualComul_tmul,
          Q.symm x (c₁ * c₂)]
    rw [hmul b₂ b₃, hmul b₁ b₂, ← quadForm2_eq_dualPair2, ← quadForm2_eq_dualPair2,
      quadForm2_quadDualComul_tmul, quadForm2_quadDualComul_tmul, mul_antiassoc b₁ b₂ b₃, map_neg]
    ring

/-! ### Leibniz bialgebras and the tensor product theorem -/

/-- Left adjoint multiplication operator $\mathbf{l}_L : L \to_R \mathrm{End}_R(L)$,
$\mathbf{l}_L(x)(y) = [x, y]$. -/
def leibnizLeftMul (R L : Type*) [CommRing R] [LeftLeibnizRing L] [LeftLeibnizAlgebra R L] :
    L →ₗ[R] Module.End R L :=
  LeftLeibnizAlgebra.bracketBil R L

/-- Right multiplication operator $\mathbf{r}_L : L \to_R \mathrm{End}_R(L)$,
$\mathbf{r}_L(x)(y) = [y, x]$. -/
def leibnizRightMul (R L : Type*) [CommRing R] [LeftLeibnizRing L] [LeftLeibnizAlgebra R L] :
    L →ₗ[R] Module.End R L :=
  (LeftLeibnizAlgebra.bracketBil R L).flip

/-- Evaluation of `leibnizLeftMul`. -/
@[simp, grind =] theorem leibnizLeftMul_apply {R L : Type*} [CommRing R] [LeftLeibnizRing L]
    [LeftLeibnizAlgebra R L] (x y : L) : leibnizLeftMul R L x y = ⁅x, y⁆ := by rfl

/-- Evaluation of `leibnizRightMul`. -/
@[simp, grind =] theorem leibnizRightMul_apply {R L : Type*} [CommRing R] [LeftLeibnizRing L]
    [LeftLeibnizAlgebra R L] (x y : L) : leibnizRightMul R L x y = ⁅y, x⁆ := by rfl

/-- Predicate that $(L, [-,-], \delta)$ is a left Leibniz bialgebra over $R$. -/
def IsLeibnizBialgebra {R L : Type*} [CommRing R] [LeftLeibnizRing L] [LeftLeibnizAlgebra R L]
    (δ : L →ₗ[R] L ⊗[R] L) : Prop :=
  IsLeibnizCoalgebra δ ∧
    (∀ x y : L,
      TensorProduct.comm R L L ((leibnizRightMul R L y).rTensor L (δ x)) =
        (leibnizRightMul R L x).rTensor L (δ y)) ∧
    ∀ x y : L,
      δ ⁅x, y⁆ =
        ((leibnizRightMul R L y).lTensor L -
            (leibnizLeftMul R L y + leibnizRightMul R L y).rTensor L)
          (δ x + TensorProduct.comm R L L (δ x)) +
          ((leibnizLeftMul R L x).lTensor L + (leibnizLeftMul R L x).rTensor L) (δ y)

/-- Definitional unfolding of `IsLeibnizBialgebra`. -/
theorem isLeibnizBialgebra_def {R L : Type*} [CommRing R] [LeftLeibnizRing L]
    [LeftLeibnizAlgebra R L] (δ : L →ₗ[R] L ⊗[R] L) :
    IsLeibnizBialgebra δ ↔
      IsLeibnizCoalgebra δ ∧
        (∀ x y : L,
          TensorProduct.comm R L L ((leibnizRightMul R L y).rTensor L (δ x)) =
            (leibnizRightMul R L x).rTensor L (δ y)) ∧
        ∀ x y : L,
          δ ⁅x, y⁆ =
            ((leibnizRightMul R L y).lTensor L -
                (leibnizLeftMul R L y + leibnizRightMul R L y).rTensor L)
              (δ x + TensorProduct.comm R L L (δ x)) +
              ((leibnizLeftMul R L x).lTensor L + (leibnizLeftMul R L x).rTensor L) (δ y) :=
  Iff.rfl

/-- Equational characterization of `IsLeibnizBialgebra`. -/
@[simp, grind =] theorem isLeibnizBialgebra_iff {R L : Type*} [CommRing R] [LeftLeibnizRing L]
    [LeftLeibnizAlgebra R L] (δ : L →ₗ[R] L ⊗[R] L) :
    IsLeibnizBialgebra δ ↔
      IsLeibnizCoalgebra δ ∧
        (∀ x y : L,
          TensorProduct.comm R L L ((leibnizRightMul R L y).rTensor L (δ x)) =
            (leibnizRightMul R L x).rTensor L (δ y)) ∧
        ∀ x y : L,
          δ ⁅x, y⁆ =
            ((leibnizRightMul R L y).lTensor L -
                (leibnizLeftMul R L y + leibnizRightMul R L y).rTensor L)
              (δ x + TensorProduct.comm R L L (δ x)) +
              ((leibnizLeftMul R L x).lTensor L + (leibnizLeftMul R L x).rTensor L) (δ y) :=
  Iff.rfl

/-- Bundled left Leibniz bialgebra class extending `LeibnizCoalgebra`. -/
class LeibnizBialgebra (R L : Type*) [CommRing R] [LeftLeibnizRing L] [LeftLeibnizAlgebra R L]
    extends LeibnizCoalgebra R L where
  /-- Symmetry compatibility of right multiplications with `comul`. -/
  leibniz_compat_symm (x y : L) :
    TensorProduct.comm R L L ((leibnizRightMul R L y).rTensor L (comul x)) =
      (leibnizRightMul R L x).rTensor L (comul y)
  /-- Cocycle compatibility of brackets with `comul`. -/
  leibniz_compat_cocycle (x y : L) :
    comul ⁅x, y⁆ =
      ((leibnizRightMul R L y).lTensor L -
          (leibnizLeftMul R L y + leibnizRightMul R L y).rTensor L)
        (comul x + TensorProduct.comm R L L (comul x)) +
        ((leibnizLeftMul R L x).lTensor L + (leibnizLeftMul R L x).rTensor L) (comul y)

private theorem rTensor_add {R M N P : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P] (f g : N →ₗ[R] P)
    (t : N ⊗[R] M) : (f + g).rTensor M t = f.rTensor M t + g.rTensor M t :=
  TensorProduct.inductionOn t (fun _ _ ↦ by simp) fun _ _ hx hy ↦ by
    simp only [map_add, hx, hy]; abel

private theorem lTensor_add {R M N P : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P] (f g : N →ₗ[R] P)
    (t : M ⊗[R] N) : (f + g).lTensor M t = f.lTensor M t + g.lTensor M t :=
  TensorProduct.inductionOn t (fun _ _ ↦ by simp) fun _ _ hx hy ↦ by
    simp only [map_add, hx, hy]; abel

private theorem rTensor_neg {R M N P : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P] (f : N →ₗ[R] P)
    (t : N ⊗[R] M) : (-f).rTensor M t = -f.rTensor M t :=
  TensorProduct.inductionOn t (fun _ _ ↦ by simp) fun _ _ hx hy ↦ by
    simp only [map_add, hx, hy]; abel

private theorem lTensor_neg {R M N P : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P] (f : N →ₗ[R] P)
    (t : M ⊗[R] N) : (-f).lTensor M t = -f.lTensor M t :=
  TensorProduct.inductionOn t (fun _ _ ↦ by simp) fun _ _ hx hy ↦ by
    simp only [map_add, hx, hy]; abel

/-- Action of `(rightMul k B b').rTensor B` on `quadDualComul Q b` equals
`-quadDualComul Q (b * b')`. -/
theorem rTensor_rightMul_quadDualComul {k B : Type*} [Field k] [AntiCommAntiAssocRing B]
    [AntiCommAntiAssocAlgebra k B] [FiniteDimensional k B]
    (Q : QuadraticAntiCommAntiAssocAlgebra k B) (b b' : B) :
    (rightMul k B b').rTensor B (quadDualComul Q b) = -quadDualComul Q (b * b') := by
  refine eq_of_forall_quadForm2_tmul Q fun c d ↦ ?_
  have h1 : ∀ t : B ⊗[k] B,
      quadForm2 Q.form ((rightMul k B b').rTensor B t) (c ⊗ₜ[k] d) =
        quadForm2 Q.form t ((b' * c) ⊗ₜ[k] d) :=
    fun t ↦ TensorProduct.inductionOn t
      (fun u v ↦ by simp [Q.assoc_inv u b' c])
      fun _ _ hx hy ↦ by simp only [map_add, LinearMap.add_apply, hx, hy]
  rw [h1, quadForm2_quadDualComul_tmul, map_neg, LinearMap.neg_apply,
    quadForm2_quadDualComul_tmul, Q.assoc_inv b b' (c * d), mul_antiassoc b' c d, map_neg, neg_neg]

private theorem rTensor_leftMul_quadDualComul {k B : Type*} [Field k] [AntiCommAntiAssocRing B]
    [AntiCommAntiAssocAlgebra k B] [FiniteDimensional k B]
    (Q : QuadraticAntiCommAntiAssocAlgebra k B) (b b' : B) :
    (leftMul k B b').rTensor B (quadDualComul Q b) = quadDualComul Q (b * b') := by
  rw [leftMul_eq_neg_rightMul, rTensor_neg, rTensor_rightMul_quadDualComul, neg_neg]

private theorem lTensor_rightMul_quadDualComul {k B : Type*} [Field k] [AntiCommAntiAssocRing B]
    [AntiCommAntiAssocAlgebra k B] [FiniteDimensional k B]
    (Q : QuadraticAntiCommAntiAssocAlgebra k B) (b b' : B) :
    (rightMul k B b').lTensor B (quadDualComul Q b) = -quadDualComul Q (b * b') := by
  have hco := isAntiCocommAntiCoassocCoalgebra_quadDualComul Q
  have hswap : TensorProduct.comm k B B ((rightMul k B b').rTensor B (quadDualComul Q b)) =
      (rightMul k B b').lTensor B (TensorProduct.comm k B B (quadDualComul Q b)) :=
    TensorProduct.inductionOn (quadDualComul Q b) (fun _ _ ↦ rfl) fun _ _ hx hy ↦ by
      simp only [map_add, hx, hy]
  have h2 := congrArg (TensorProduct.comm k B B) (rTensor_rightMul_quadDualComul Q b b')
  rw [hswap, hco.1 b, map_neg, map_neg, hco.1 (b * b'), neg_neg] at h2
  exact neg_eq_iff_eq_neg.mp h2

private theorem lTensor_leftMul_quadDualComul {k B : Type*} [Field k] [AntiCommAntiAssocRing B]
    [AntiCommAntiAssocAlgebra k B] [FiniteDimensional k B]
    (Q : QuadraticAntiCommAntiAssocAlgebra k B) (b b' : B) :
    (leftMul k B b').lTensor B (quadDualComul Q b) = quadDualComul Q (b * b') := by
  rw [leftMul_eq_neg_rightMul, lTensor_neg, lTensor_rightMul_quadDualComul, neg_neg]

section TensorBialgebraHelpers
variable {R L B : Type*} [CommRing R] [LeftLeibnizRing L] [LeftLeibnizAlgebra R L]
  [AntiCommAntiAssocRing B] [AntiCommAntiAssocAlgebra R B]

private theorem comm_leibnizTensorBullet (u : L ⊗[R] L) (v : B ⊗[R] B) :
    TensorProduct.comm R (LeibnizTensorAlg R L B) (LeibnizTensorAlg R L B)
        (leibnizTensorBullet R L B u v) =
      leibnizTensorBullet R L B (TensorProduct.comm R L L u) (TensorProduct.comm R B B v) := by
  refine TensorProduct.inductionOn u (fun x₁ x₂ ↦ ?_) fun _ _ hx hy ↦ by
    simp only [map_add, LinearMap.add_apply, hx, hy]
  refine TensorProduct.inductionOn v (fun b₁ b₂ ↦ by simp) fun _ _ hx hy ↦ by
    simp only [map_add, hx, hy]

private theorem rTensor_rightMul_leibnizTensorBullet (x : L) (b : B) (u : L ⊗[R] L)
    (v : B ⊗[R] B) :
    (rightMul R (LeibnizTensorAlg R L B) (LeibnizTensorAlg.tmul R x b)).rTensor
        (LeibnizTensorAlg R L B) (leibnizTensorBullet R L B u v) =
      leibnizTensorBullet R L B ((leibnizRightMul R L x).rTensor L u)
        ((rightMul R B b).rTensor B v) := by
  refine TensorProduct.inductionOn u (fun x₁ x₂ ↦ ?_) fun _ _ hx hy ↦ by
    simp only [map_add, LinearMap.add_apply, hx, hy]
  refine TensorProduct.inductionOn v (fun b₁ b₂ ↦ by simp) fun _ _ hx hy ↦ by
    simp only [map_add, hx, hy]

private theorem lTensor_rightMul_leibnizTensorBullet (x : L) (b : B) (u : L ⊗[R] L)
    (v : B ⊗[R] B) :
    (rightMul R (LeibnizTensorAlg R L B) (LeibnizTensorAlg.tmul R x b)).lTensor
        (LeibnizTensorAlg R L B) (leibnizTensorBullet R L B u v) =
      leibnizTensorBullet R L B ((leibnizRightMul R L x).lTensor L u)
        ((rightMul R B b).lTensor B v) := by
  refine TensorProduct.inductionOn u (fun x₁ x₂ ↦ ?_) fun _ _ hx hy ↦ by
    simp only [map_add, LinearMap.add_apply, hx, hy]
  refine TensorProduct.inductionOn v (fun b₁ b₂ ↦ by simp) fun _ _ hx hy ↦ by
    simp only [map_add, hx, hy]

private theorem rTensor_leftMul_leibnizTensorBullet (x : L) (b : B) (u : L ⊗[R] L)
    (v : B ⊗[R] B) :
    (leftMul R (LeibnizTensorAlg R L B) (LeibnizTensorAlg.tmul R x b)).rTensor
        (LeibnizTensorAlg R L B) (leibnizTensorBullet R L B u v) =
      leibnizTensorBullet R L B ((leibnizLeftMul R L x).rTensor L u)
        ((leftMul R B b).rTensor B v) := by
  refine TensorProduct.inductionOn u (fun x₁ x₂ ↦ ?_) fun _ _ hx hy ↦ by
    simp only [map_add, LinearMap.add_apply, hx, hy]
  refine TensorProduct.inductionOn v (fun b₁ b₂ ↦ by simp) fun _ _ hx hy ↦ by
    simp only [map_add, hx, hy]

private theorem lTensor_leftMul_leibnizTensorBullet (x : L) (b : B) (u : L ⊗[R] L)
    (v : B ⊗[R] B) :
    (leftMul R (LeibnizTensorAlg R L B) (LeibnizTensorAlg.tmul R x b)).lTensor
        (LeibnizTensorAlg R L B) (leibnizTensorBullet R L B u v) =
      leibnizTensorBullet R L B ((leibnizLeftMul R L x).lTensor L u)
        ((leftMul R B b).lTensor B v) := by
  refine TensorProduct.inductionOn u (fun x₁ x₂ ↦ ?_) fun _ _ hx hy ↦ by
    simp only [map_add, LinearMap.add_apply, hx, hy]
  refine TensorProduct.inductionOn v (fun b₁ b₂ ↦ by simp) fun _ _ hx hy ↦ by
    simp only [map_add, hx, hy]

end TensorBialgebraHelpers

/-- Equational characterization of `bialgExpr₁`. -/
@[simp, grind =] theorem bialgExpr₁_apply {R A : Type*} [CommRing R] [AntiLeibnizRing A]
    [AntiLeibnizAlgebra R A] (Δ : A →ₗ[R] A ⊗[R] A) (a₁ a₂ : A) :
    bialgExpr₁ Δ a₁ a₂ =
      Δ (a₁ * a₂) + ((rightMul R A a₂).lTensor A - (rightMul R A a₂).rTensor A +
          (leftMul R A a₂).rTensor A) (Δ a₁ - TensorProduct.comm R A A (Δ a₁)) +
        ((leftMul R A a₁).lTensor A + (leftMul R A a₁).rTensor A) (Δ a₂) := by rfl

/-- Equational characterization of `bialgExpr₂`. -/
@[simp, grind =] theorem bialgExpr₂_apply {R A : Type*} [CommRing R] [AntiLeibnizRing A]
    [AntiLeibnizAlgebra R A] (Δ : A →ₗ[R] A ⊗[R] A) (a₁ a₂ : A) :
    bialgExpr₂ Δ a₁ a₂ =
      (rightMul R A a₁).rTensor A (Δ a₂) -
        TensorProduct.comm R A A ((rightMul R A a₂).rTensor A (Δ a₁)) := by rfl

private theorem bialgExpr₁_add_left {R A : Type*} [CommRing R] [AntiLeibnizRing A]
    [AntiLeibnizAlgebra R A] (Δ : A →ₗ[R] A ⊗[R] A) (a₁ a₁' a₂ : A) :
    bialgExpr₁ Δ (a₁ + a₁') a₂ = bialgExpr₁ Δ a₁ a₂ + bialgExpr₁ Δ a₁' a₂ := by
  simp only [bialgExpr₁_apply, add_mul, map_add, map_sub, LinearMap.add_apply,
    LinearMap.sub_apply, lTensor_add, rTensor_add]
  abel

private theorem bialgExpr₁_add_right {R A : Type*} [CommRing R] [AntiLeibnizRing A]
    [AntiLeibnizAlgebra R A] (Δ : A →ₗ[R] A ⊗[R] A) (a₁ a₂ a₂' : A) :
    bialgExpr₁ Δ a₁ (a₂ + a₂') = bialgExpr₁ Δ a₁ a₂ + bialgExpr₁ Δ a₁ a₂' := by
  simp only [bialgExpr₁_apply, mul_add, map_add, LinearMap.add_apply, LinearMap.sub_apply,
    lTensor_add, rTensor_add]
  abel

private theorem bialgExpr₂_add_left {R A : Type*} [CommRing R] [AntiLeibnizRing A]
    [AntiLeibnizAlgebra R A] (Δ : A →ₗ[R] A ⊗[R] A) (a₁ a₁' a₂ : A) :
    bialgExpr₂ Δ (a₁ + a₁') a₂ = bialgExpr₂ Δ a₁ a₂ + bialgExpr₂ Δ a₁' a₂ := by
  simp only [bialgExpr₂_apply, map_add, rTensor_add]
  abel

private theorem bialgExpr₂_add_right {R A : Type*} [CommRing R] [AntiLeibnizRing A]
    [AntiLeibnizAlgebra R A] (Δ : A →ₗ[R] A ⊗[R] A) (a₁ a₂ a₂' : A) :
    bialgExpr₂ Δ a₁ (a₂ + a₂') = bialgExpr₂ Δ a₁ a₂ + bialgExpr₂ Δ a₁ a₂' := by
  simp only [bialgExpr₂_apply, map_add, rTensor_add]
  abel

/-- If $(L, [-,-], \delta)$ is a Leibniz bialgebra and $(B, \varpi)$ is a finite-dimensional
quadratic anti-commutative anti-associative algebra over a field $k$, then
$(L \otimes_k B, \circ, \tilde{\Delta})$ is an anti-Leibniz bialgebra. -/
theorem isAntiLeibnizBialgebra_leibnizTensor {k L B : Type*} [Field k] [LeftLeibnizRing L]
    [LeftLeibnizAlgebra k L] [AntiCommAntiAssocRing B] [AntiCommAntiAssocAlgebra k B]
    [FiniteDimensional k B] {δ : L →ₗ[k] L ⊗[k] L} (hL : IsLeibnizBialgebra δ)
    (Q : QuadraticAntiCommAntiAssocAlgebra k B) :
    IsAntiLeibnizBialgebra (leibnizTensorComul δ (quadDualComul Q)) := by
  have hB := isAntiCocommAntiCoassocCoalgebra_quadDualComul Q
  refine ⟨isAntiLeibnizCoalgebra_leibnizTensorComul hL.1 hB, fun a₁ a₂ ↦ ?_, fun a₁ a₂ ↦ ?_⟩
  · induction a₁ using LeibnizTensorAlg.induction_on with
    | add u₁ u₂ hu₁ hu₂ => rw [bialgExpr₁_add_left, hu₁, hu₂, add_zero]
    | tmul x b =>
      induction a₂ using LeibnizTensorAlg.induction_on with
      | add v₁ v₂ hv₁ hv₂ => rw [bialgExpr₁_add_right, hv₁, hv₂, add_zero]
      | tmul x' b' =>
        rw [bialgExpr₁_apply, LeibnizTensorAlg.tmul_mul_tmul, leibnizTensorComul_tmul,
          leibnizTensorComul_tmul, leibnizTensorComul_tmul, comm_leibnizTensorBullet, hB.1 b,
          map_neg]
        have hdiff : leibnizTensorBullet k L B (δ x) (quadDualComul Q b) -
            -leibnizTensorBullet k L B (TensorProduct.comm k L L (δ x)) (quadDualComul Q b) =
            leibnizTensorBullet k L B (δ x + TensorProduct.comm k L L (δ x))
              (quadDualComul Q b) := by
          simp only [map_add, LinearMap.add_apply]; abel
        rw [hdiff]
        simp only [LinearMap.add_apply, LinearMap.sub_apply, lTensor_rightMul_leibnizTensorBullet,
          rTensor_rightMul_leibnizTensorBullet, rTensor_leftMul_leibnizTensorBullet,
          lTensor_leftMul_leibnizTensorBullet, lTensor_rightMul_quadDualComul,
          rTensor_rightMul_quadDualComul, rTensor_leftMul_quadDualComul,
          lTensor_leftMul_quadDualComul, mul_anticomm b' b, map_neg]
        rw [hL.2.2 x x']
        simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, rTensor_add]
        abel
  · induction a₁ using LeibnizTensorAlg.induction_on with
    | add u₁ u₂ hu₁ hu₂ => rw [bialgExpr₂_add_left, hu₁, hu₂, add_zero]
    | tmul x b =>
      induction a₂ using LeibnizTensorAlg.induction_on with
      | add v₁ v₂ hv₁ hv₂ => rw [bialgExpr₂_add_right, hv₁, hv₂, add_zero]
      | tmul x' b' =>
        rw [bialgExpr₂_apply, leibnizTensorComul_tmul, leibnizTensorComul_tmul,
          rTensor_rightMul_leibnizTensorBullet, rTensor_rightMul_leibnizTensorBullet,
          comm_leibnizTensorBullet, rTensor_rightMul_quadDualComul Q b b',
          rTensor_rightMul_quadDualComul Q b' b, mul_anticomm b' b]
        simp only [map_neg, hB.1 (b * b'), hL.2.1 x x']
        abel

end Papers.arxiv_2412_20028
