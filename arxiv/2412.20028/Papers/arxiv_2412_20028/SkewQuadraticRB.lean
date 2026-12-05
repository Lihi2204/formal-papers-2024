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

public import Papers.arxiv_2412_20028.Factorizable
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Skew-Quadratic Rota-Baxter Anti-Leibniz Algebras and the Factorizable Correspondence

This module formalizes the second half of Subsection 3.3 of Bo Hou and Zhanpeng Cui,
*Quasi-triangular, triangular, factorizable anti-Leibniz bialgebras and anti-Leibniz Yang-Baxter
equation* (`arXiv:2412.20028`), under standard Lean axioms: Rota-Baxter operators of weight
$\lambda$ on anti-Leibniz algebras and their derived anti-Leibniz algebras $(A, \cdot_R)$,
skew-quadratic Rota-Baxter anti-Leibniz algebras of weight $\lambda$ and their involution
$(\mathfrak{B}, R) \leftrightarrow (-\mathfrak{B}, -(\lambda \mathrm{id} + R))$, the mutually
inverse correspondence between factorizable coboundary anti-Leibniz bialgebras and skew-quadratic
Rota-Baxter anti-Leibniz algebras of nonzero weight together with its commutative diagram under
$r \leftrightarrow \tau(r)$, the dual Rota-Baxter operator $-\lambda \mathrm{id} - P$ induced by a
factorizable tensor, and the anti-Leibniz bialgebra isomorphism $\frac{1}{\lambda} \mathcal{I} :
(A^*, \cdot_r, \Delta_{A^*}) \simeq (A, \cdot_P, \Delta_{\mathcal{I}})$.

## Main declarations

- `IsRotaBaxterWeight`, `isRotaBaxterWeight_zero_iff`, `isRotaBaxterWeight_neg_add_iff`,
  `rotaBaxterDerivedBil`, `RotaBaxterDerived`, `IsRotaBaxterWeight.isAntiLeibnizMul`,
  `rotaBaxterHom`, `rotaBaxterShiftHom`.
- `IsSkewQuadraticRotaBaxter`, `SkewQuadraticRotaBaxterAlgebra`,
  `isSkewQuadraticRotaBaxter_neg_dual_iff`, `isSkewQuadraticRotaBaxter_sameForm_dual_iff`,
  `SkewQuadraticRotaBaxterAlgebra.dualEquiv`.
- `factorizableForm`, `factorizableRotaBaxter`, `rFactorMap_coboundaryDualMul_symm`,
  `isSkewQuadraticRotaBaxter_factorizable`, `skewQuadraticRBOfFactorizable`.
- `rSharpEquiv`, `skewQuadraticTensor`, `skewQuadraticDualToDerivedEquiv`,
  `isALYBESolution_skewQuadraticTensor`, `isFactorizable_skewQuadraticTensor`,
  `factorizableEquivSkewQuadraticRB`, `factorizableCommEquiv`,
  `factorizableEquivSkewQuadraticRB_comm`, `factorizableEquivSkewQuadraticRB_symm_dual`.
- `isRotaBaxterWeight_neg_id_sub_factorizableRotaBaxter`,
  `isSkewQuadraticRotaBaxter_neg_id_sub_factorizableRotaBaxter`,
  `isSkewQuadraticRotaBaxter_neg_form_neg_id_sub_factorizableRotaBaxter`.
- `coboundaryMulDualComul`, `isAntiLeibnizBialgebra_coboundaryMulDualComul`,
  `factorizableDerivedComul`, `comulDualMul_factorizableDerivedComul`,
  `isAntiLeibnizBialgebra_factorizableDerivedComul`, `factorizableBialgebraEquiv`.

## Source correspondence

- Rota-Baxter operators of weight $\lambda$ and derived anti-Leibniz algebra $A_R$ (`antLeib.tex`,
  lines 1834–1850): `IsRotaBaxterWeight`, `isRotaBaxterWeight_zero_iff`, `rotaBaxterDerivedBil`,
  `RotaBaxterDerived`, `IsRotaBaxterWeight.isAntiLeibnizMul`, `rotaBaxterHom`,
  `rotaBaxterShiftHom`.
- `\label{defi:quaRB}` and `\label{pro:skew-dual}` (`antLeib.tex`, lines 1852–1874):
  `IsSkewQuadraticRotaBaxter`, `SkewQuadraticRotaBaxterAlgebra`,
  `isSkewQuadraticRotaBaxter_neg_dual_iff`, `SkewQuadraticRotaBaxterAlgebra.dualEquiv`.
- `\label{thm:corre}` and commutative diagram (`antLeib.tex`, lines 1879–2048):
  `factorizableForm`, `factorizableRotaBaxter`, `rFactorMap_coboundaryDualMul_symm`,
  `isSkewQuadraticRotaBaxter_factorizable`, `skewQuadraticTensor`,
  `isALYBESolution_skewQuadraticTensor`, `isFactorizable_skewQuadraticTensor`,
  `factorizableEquivSkewQuadraticRB`, `factorizableEquivSkewQuadraticRB_comm`,
  `factorizableEquivSkewQuadraticRB_symm_dual`.
- `\label{cor:corre1}` (`antLeib.tex`, lines 2052–2065):
  `isRotaBaxterWeight_neg_id_sub_factorizableRotaBaxter`,
  `isSkewQuadraticRotaBaxter_neg_id_sub_factorizableRotaBaxter`,
  `isSkewQuadraticRotaBaxter_neg_form_neg_id_sub_factorizableRotaBaxter`.
- `\label{cor:iso}` (`antLeib.tex`, lines 2067–2112):
  `coboundaryMulDualComul`, `factorizableDerivedComul`, `comulDualMul_factorizableDerivedComul`,
  `isAntiLeibnizBialgebra_factorizableDerivedComul`, `factorizableBialgebraEquiv`.
-/

public section

open scoped TensorProduct

namespace Papers.arxiv_2412_20028

/-! ### Rota-Baxter operators of weight $\mu$ and derived anti-Leibniz algebras -/

section RotaBaxterWeightDefs
variable {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]

/-- Predicate that a linear map $P : A \to_R A$ is a Rota-Baxter operator of weight $\mu \in R$:
$P(a_1) P(a_2) = P(P(a_1) a_2 + a_1 P(a_2) + \mu (a_1 a_2))$ for all $a_1, a_2 \in A$. -/
def IsRotaBaxterWeight (μ : R) (P : A →ₗ[R] A) : Prop :=
  ∀ a₁ a₂ : A, P a₁ * P a₂ = P (P a₁ * a₂ + a₁ * P a₂ + μ • (a₁ * a₂))

/-- Unapplied propositional definition of `IsRotaBaxterWeight`. -/
theorem isRotaBaxterWeight_def (μ : R) (P : A →ₗ[R] A) :
    IsRotaBaxterWeight μ P ↔
      ∀ a₁ a₂ : A, P a₁ * P a₂ = P (P a₁ * a₂ + a₁ * P a₂ + μ • (a₁ * a₂)) := Iff.rfl

/-- Equational characterization of `IsRotaBaxterWeight`. -/
@[simp, grind =] theorem isRotaBaxterWeight_iff (μ : R) (P : A →ₗ[R] A) :
    IsRotaBaxterWeight μ P ↔
      ∀ a₁ a₂ : A, P a₁ * P a₂ = P (P a₁ * a₂ + a₁ * P a₂ + μ • (a₁ * a₂)) := Iff.rfl

end RotaBaxterWeightDefs

section RotaBaxterWeightTower
variable {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

/-- Weight-$0$ Rota-Baxter operators coincide with `IsRotaBaxter`. -/
theorem isRotaBaxterWeight_zero_iff (P : A →ₗ[R] A) :
    IsRotaBaxterWeight (0 : R) P ↔ IsRotaBaxter P := by
  simp [isRotaBaxterWeight_iff, isRotaBaxter_iff]

private theorem isRotaBaxterWeight_neg_add_of {μ : R} {P : A →ₗ[R] A}
    (hP : IsRotaBaxterWeight μ P) : IsRotaBaxterWeight μ (-(μ • LinearMap.id + P)) := by
  intro a₁ a₂
  let Q : A →ₗ[R] A := -(μ • LinearMap.id + P)
  have hQ : ∀ a : A, Q a = -(μ • a + P a) := fun _ ↦ rfl
  have hinner : Q a₁ * a₂ + a₁ * Q a₂ + μ • (a₁ * a₂) =
      -(P a₁ * a₂ + a₁ * P a₂ + μ • (a₁ * a₂)) := by
    simp only [hQ, neg_mul, mul_neg, add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
    abel
  change Q a₁ * Q a₂ = Q (Q a₁ * a₂ + a₁ * Q a₂ + μ • (a₁ * a₂))
  rw [hinner, map_neg, hQ (P a₁ * a₂ + a₁ * P a₂ + μ • (a₁ * a₂)), neg_neg, ← hP a₁ a₂, hQ a₁,
    hQ a₂]
  simp only [neg_mul_neg, add_mul, mul_add, smul_add, smul_mul_assoc, mul_smul_comm, smul_smul]
  abel

/-- $P$ is a Rota-Baxter operator of weight $\mu$ if and only if $-(\mu \mathrm{id} + P)$ is a
Rota-Baxter operator of weight $\mu$. -/
theorem isRotaBaxterWeight_neg_add_iff (μ : R) (P : A →ₗ[R] A) :
    IsRotaBaxterWeight μ (-(μ • LinearMap.id + P)) ↔ IsRotaBaxterWeight μ P := by
  refine ⟨fun h ↦ ?_, isRotaBaxterWeight_neg_add_of⟩
  have hinv : -(μ • LinearMap.id + -(μ • LinearMap.id + P)) = P := by
    ext a
    simp only [LinearMap.neg_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply]
    abel
  rw [← hinv]
  exact isRotaBaxterWeight_neg_add_of h

/-- Derived bilinear multiplication $a_1 \cdot_P a_2 = P(a_1) a_2 + a_1 P(a_2) + \mu (a_1 a_2)$
associated to a linear operator $P : A \to_R A$ and weight $\mu \in R$. -/
def rotaBaxterDerivedBil (μ : R) (P : A →ₗ[R] A) : A →ₗ[R] A →ₗ[R] A :=
  LinearMap.mk₂ R
    (fun a₁ a₂ ↦ P a₁ * a₂ + a₁ * P a₂ + μ • (a₁ * a₂))
    (fun a₁ a₂ b ↦ by simp only [map_add, add_mul, smul_add]; abel)
    (fun c a₁ a₂ ↦ by
      simp only [map_smul, smul_mul_assoc, smul_add, smul_comm μ c])
    (fun a b₁ b₂ ↦ by simp only [map_add, mul_add, smul_add]; abel)
    (fun c a₁ a₂ ↦ by
      simp only [map_smul, mul_smul_comm, smul_add, smul_comm μ c])

/-- Evaluation of `rotaBaxterDerivedBil`. -/
@[simp, grind =] theorem rotaBaxterDerivedBil_apply (μ : R) (P : A →ₗ[R] A) (a₁ a₂ : A) :
    rotaBaxterDerivedBil μ P a₁ a₂ = P a₁ * a₂ + a₁ * P a₂ + μ • (a₁ * a₂) := by
  simp [rotaBaxterDerivedBil]

/-- Derived algebra $A_P = (A, \cdot_P)$ equipped with multiplication `rotaBaxterDerivedBil μ P`. -/
abbrev RotaBaxterDerived (μ : R) (P : A →ₗ[R] A) : Type _ :=
  BilAlg (rotaBaxterDerivedBil μ P)

end RotaBaxterWeightTower

section RotaBaxterDerivedAntiLeibniz
variable {R A : Type*} [CommRing R] [AntiLeibnizRing A] [AntiLeibnizAlgebra R A]

private theorem sum7_eq_zero {G : Type*} [AddCommGroup G]
    (a1 a2 a3 a4 a5 a6 a7 b1 b2 b3 b4 b5 b6 b7 c1 c2 c3 c4 c5 c6 c7 : G)
    (h1 : a1 + b1 + c1 = 0) (h2 : a2 + b2 + c4 = 0) (h3 : a4 + b3 + c2 = 0)
    (h4 : a3 + b5 + c5 = 0) (h5 : a5 + b6 + c3 = 0) (h6 : a6 + b4 + c6 = 0)
    (h7 : a7 + b7 + c7 = 0) :
    ((a1 + a2 + a3) + a4 + (a5 + a6 + a7)) +
      (b1 + (b2 + b3 + b4) + (b5 + b6 + b7)) +
      ((c1 + c2 + c3) + c4 + (c5 + c6 + c7)) = 0 := by
  have h :
      ((a1 + a2 + a3) + a4 + (a5 + a6 + a7)) +
        (b1 + (b2 + b3 + b4) + (b5 + b6 + b7)) +
        ((c1 + c2 + c3) + c4 + (c5 + c6 + c7)) =
      (a1 + b1 + c1) + (a2 + b2 + c4) + (a4 + b3 + c2) +
        (a3 + b5 + c5) + (a5 + b6 + c3) + (a6 + b4 + c6) + (a7 + b7 + c7) := by
    abel
  rw [h, h1, h2, h3, h4, h5, h6, h7]
  simp only [add_zero]

/-- If $P$ is a Rota-Baxter operator of weight $\mu$ on an anti-Leibniz algebra $(A, \cdot)$, then
the derived multiplication $\cdot_P$ satisfies the anti-Leibniz identity. -/
theorem IsRotaBaxterWeight.isAntiLeibnizMul {μ : R} {P : A →ₗ[R] A}
    (hP : IsRotaBaxterWeight μ P) : IsAntiLeibnizMul (rotaBaxterDerivedBil μ P) where
  anti_leibniz x y z := by
    have hxy : P (rotaBaxterDerivedBil μ P x y) = P x * P y := by
      rw [rotaBaxterDerivedBil_apply, ← hP x y]
    have hyz : P (rotaBaxterDerivedBil μ P y z) = P y * P z := by
      rw [rotaBaxterDerivedBil_apply, ← hP y z]
    have hxz : P (rotaBaxterDerivedBil μ P x z) = P x * P z := by
      rw [rotaBaxterDerivedBil_apply, ← hP x z]
    rw [rotaBaxterDerivedBil_apply μ P x (rotaBaxterDerivedBil μ P y z),
      rotaBaxterDerivedBil_apply μ P (rotaBaxterDerivedBil μ P x y) z,
      rotaBaxterDerivedBil_apply μ P y (rotaBaxterDerivedBil μ P x z), hxy, hyz, hxz,
      rotaBaxterDerivedBil_apply μ P x y, rotaBaxterDerivedBil_apply μ P y z,
      rotaBaxterDerivedBil_apply μ P x z]
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_add]
    have h1 := anti_leibniz (P x) (P y) z
    have h2 := anti_leibniz (P x) y (P z)
    have h3 := anti_leibniz x (P y) (P z)
    have h4 := congrArg (μ • ·) (anti_leibniz (P x) y z)
    have h5 := congrArg (μ • ·) (anti_leibniz x (P y) z)
    have h6 := congrArg (μ • ·) (anti_leibniz x y (P z))
    have h7 := congrArg (fun w ↦ μ • (μ • w)) (anti_leibniz x y z)
    simp only [smul_add, smul_zero] at h4 h5 h6 h7
    exact sum7_eq_zero _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7

/-- Anti-Leibniz ring constructor on `RotaBaxterDerived μ P`. -/
@[expose, instance_reducible]
def rotaBaxterDerivedAntiLeibnizRing {μ : R} {P : A →ₗ[R] A} (hP : IsRotaBaxterWeight μ P) :
    AntiLeibnizRing (RotaBaxterDerived μ P) :=
  let _ := hP.isAntiLeibnizMul
  inferInstance

/-- Anti-Leibniz algebra constructor on `RotaBaxterDerived μ P`. -/
@[expose, instance_reducible]
def rotaBaxterDerivedAntiLeibnizAlgebra {μ : R} {P : A →ₗ[R] A} (hP : IsRotaBaxterWeight μ P) :
    let _ : AntiLeibnizRing (RotaBaxterDerived μ P) := rotaBaxterDerivedAntiLeibnizRing hP
    AntiLeibnizAlgebra R (RotaBaxterDerived μ P) :=
  let _ := hP.isAntiLeibnizMul
  inferInstance

/-- A Rota-Baxter operator $P$ of weight $\mu$ lifts to an anti-Leibniz algebra homomorphism
$P : (A, \cdot_P) \to (A, \cdot)$. -/
def rotaBaxterHom {μ : R} {P : A →ₗ[R] A} (hP : IsRotaBaxterWeight μ P) :
    AntiLeibnizHom R (RotaBaxterDerived μ P) A where
  toFun a := P (BilAlg.toVal (rotaBaxterDerivedBil μ P) a)
  map_add' x y := by simp only [map_add]
  map_smul' c x := by simp only [map_smul, MonoidHom.id_apply]
  map_zero' := by simp only [map_zero]
  map_mul' x y := by
    change P (rotaBaxterDerivedBil μ P
      (BilAlg.toVal (rotaBaxterDerivedBil μ P) x)
      (BilAlg.toVal (rotaBaxterDerivedBil μ P) y)) =
      P (BilAlg.toVal (rotaBaxterDerivedBil μ P) x) *
        P (BilAlg.toVal (rotaBaxterDerivedBil μ P) y)
    rw [rotaBaxterDerivedBil_apply, ← hP]

/-- Evaluation of `rotaBaxterHom`. -/
@[simp, grind =] theorem rotaBaxterHom_apply {μ : R} {P : A →ₗ[R] A} (hP : IsRotaBaxterWeight μ P)
    (a : RotaBaxterDerived μ P) :
    rotaBaxterHom hP a = P (BilAlg.toVal (rotaBaxterDerivedBil μ P) a) := by
  change P (BilAlg.toVal (rotaBaxterDerivedBil μ P) a) = _; rfl

/-- The shifted operator $P + \mu \mathrm{id}$ also lifts to an anti-Leibniz algebra homomorphism
$P + \mu \mathrm{id} : (A, \cdot_P) \to (A, \cdot)$. -/
def rotaBaxterShiftHom {μ : R} {P : A →ₗ[R] A} (hP : IsRotaBaxterWeight μ P) :
    AntiLeibnizHom R (RotaBaxterDerived μ P) A where
  toFun a := P (BilAlg.toVal (rotaBaxterDerivedBil μ P) a) +
    μ • BilAlg.toVal (rotaBaxterDerivedBil μ P) a
  map_add' x y := by simp only [map_add, smul_add]; abel
  map_smul' c x := by
    simp only [map_smul, MonoidHom.id_apply, smul_add, smul_comm μ c]
  map_zero' := by simp only [map_zero, smul_zero, add_zero]
  map_mul' x y := by
    let ux := BilAlg.toVal (rotaBaxterDerivedBil μ P) x
    let uy := BilAlg.toVal (rotaBaxterDerivedBil μ P) y
    change P (rotaBaxterDerivedBil μ P ux uy) + μ • rotaBaxterDerivedBil μ P ux uy =
      (P ux + μ • ux) * (P uy + μ • uy)
    rw [rotaBaxterDerivedBil_apply, ← hP ux uy]
    simp only [add_mul, mul_add, smul_add, smul_mul_assoc, mul_smul_comm]
    abel

/-- Evaluation of `rotaBaxterShiftHom`. -/
@[simp, grind =] theorem rotaBaxterShiftHom_apply {μ : R} {P : A →ₗ[R] A}
    (hP : IsRotaBaxterWeight μ P) (a : RotaBaxterDerived μ P) :
    rotaBaxterShiftHom hP a =
      P (BilAlg.toVal (rotaBaxterDerivedBil μ P) a) +
        μ • BilAlg.toVal (rotaBaxterDerivedBil μ P) a := by
  change P (BilAlg.toVal (rotaBaxterDerivedBil μ P) a) +
    μ • BilAlg.toVal (rotaBaxterDerivedBil μ P) a = _
  rfl

end RotaBaxterDerivedAntiLeibniz

/-! ### Skew-quadratic Rota-Baxter anti-Leibniz algebras -/

section SkewQuadraticDefs
variable {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]

/-- Predicate that $(A, \cdot, \mathfrak{B}, P)$ is a skew-quadratic Rota-Baxter anti-Leibniz
algebra of weight $\mu$: $\mathfrak{B}$ is nondegenerate, skew-symmetric, and invariant, $P$ is a
Rota-Baxter operator of weight $\mu$, and
$\mathfrak{B}(P(a_1), a_2) + \mathfrak{B}(a_1, P(a_2)) + \mu \mathfrak{B}(a_1, a_2) = 0$. -/
def IsSkewQuadraticRotaBaxter (μ : R) (B : A →ₗ[R] A →ₗ[R] R) (P : A →ₗ[R] A) : Prop :=
  IsNondegenerateForm B ∧ IsSkewSymmetricForm B ∧ IsInvariantForm B ∧
    IsRotaBaxterWeight μ P ∧
    ∀ a₁ a₂ : A, B (P a₁) a₂ + B a₁ (P a₂) + μ * B a₁ a₂ = 0

/-- Unapplied propositional definition of `IsSkewQuadraticRotaBaxter`. -/
theorem isSkewQuadraticRotaBaxter_def (μ : R) (B : A →ₗ[R] A →ₗ[R] R) (P : A →ₗ[R] A) :
    IsSkewQuadraticRotaBaxter μ B P ↔
      IsNondegenerateForm B ∧ IsSkewSymmetricForm B ∧ IsInvariantForm B ∧
        IsRotaBaxterWeight μ P ∧
        ∀ a₁ a₂ : A, B (P a₁) a₂ + B a₁ (P a₂) + μ * B a₁ a₂ = 0 := Iff.rfl

/-- Equational characterization of `IsSkewQuadraticRotaBaxter`. -/
@[simp, grind =] theorem isSkewQuadraticRotaBaxter_iff (μ : R) (B : A →ₗ[R] A →ₗ[R] R)
    (P : A →ₗ[R] A) :
    IsSkewQuadraticRotaBaxter μ B P ↔
      IsNondegenerateForm B ∧ IsSkewSymmetricForm B ∧ IsInvariantForm B ∧
        IsRotaBaxterWeight μ P ∧
        ∀ a₁ a₂ : A, B (P a₁) a₂ + B a₁ (P a₂) + μ * B a₁ a₂ = 0 := Iff.rfl

private theorem isNondegenerateForm_neg_iff (B : A →ₗ[R] A →ₗ[R] R) :
    IsNondegenerateForm (-B) ↔ IsNondegenerateForm B := by
  simp only [isNondegenerateForm_iff, LinearMap.neg_apply, neg_eq_zero]

private theorem isSkewSymmetricForm_neg_iff (B : A →ₗ[R] A →ₗ[R] R) :
    IsSkewSymmetricForm (-B) ↔ IsSkewSymmetricForm B := by
  simp only [isSkewSymmetricForm_iff, LinearMap.neg_apply, neg_inj]

private theorem isInvariantForm_neg_iff (B : A →ₗ[R] A →ₗ[R] R) :
    IsInvariantForm (-B) ↔ IsInvariantForm B := by
  simp only [isInvariantForm_iff, LinearMap.neg_apply, neg_inj]

/-- $(A, \cdot, \mathfrak{B}, P)$ is a skew-quadratic Rota-Baxter anti-Leibniz algebra of weight
$\mu$ if and only if $(A, \cdot, -\mathfrak{B}, -(\mu \mathrm{id} + P))$ is a skew-quadratic
Rota-Baxter anti-Leibniz algebra of weight $\mu$. -/
theorem isSkewQuadraticRotaBaxter_neg_dual_iff [IsScalarTower R A A] [SMulCommClass R A A]
    (μ : R) (B : A →ₗ[R] A →ₗ[R] R) (P : A →ₗ[R] A) :
    IsSkewQuadraticRotaBaxter μ B P ↔
      IsSkewQuadraticRotaBaxter μ (-B) (-(μ • LinearMap.id + P)) := by
  rw [isSkewQuadraticRotaBaxter_iff, isSkewQuadraticRotaBaxter_iff, isNondegenerateForm_neg_iff,
    isSkewSymmetricForm_neg_iff, isInvariantForm_neg_iff, isRotaBaxterWeight_neg_add_iff]
  refine and_congr_right' (and_congr_right' (and_congr_right' (and_congr_right'
    (forall_congr' fun a₁ ↦ forall_congr' fun a₂ ↦ ?_))))
  simp only [LinearMap.neg_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
    map_neg, map_add, map_smul, smul_eq_mul]
  exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩

/-- Preserving the form $+\mathfrak{B}$, $(A, \cdot, \mathfrak{B}, P)$ is skew-quadratic of weight
$\mu$ if and only if $(A, \cdot, \mathfrak{B}, -(\mu \mathrm{id} + P))$ is skew-quadratic of
weight $\mu$. -/
theorem isSkewQuadraticRotaBaxter_sameForm_dual_iff [IsScalarTower R A A] [SMulCommClass R A A]
    (μ : R) (B : A →ₗ[R] A →ₗ[R] R) (P : A →ₗ[R] A) :
    IsSkewQuadraticRotaBaxter μ B P ↔
      IsSkewQuadraticRotaBaxter μ B (-(μ • LinearMap.id + P)) := by
  rw [isSkewQuadraticRotaBaxter_iff, isSkewQuadraticRotaBaxter_iff, isRotaBaxterWeight_neg_add_iff]
  refine and_congr_right' (and_congr_right' (and_congr_right' (and_congr_right'
    (forall_congr' fun a₁ ↦ forall_congr' fun a₂ ↦ ?_))))
  simp only [LinearMap.neg_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
    map_neg, map_add, map_smul, smul_eq_mul]
  exact ⟨fun h ↦ by linear_combination -h, fun h ↦ by linear_combination -h⟩

end SkewQuadraticDefs

/-- Bundled skew-quadratic Rota-Baxter anti-Leibniz algebra structure $(\mathfrak{B}, P)$ of
weight $\mu$ on an anti-Leibniz $R$-algebra $A$. -/
structure SkewQuadraticRotaBaxterAlgebra (R A : Type*) [CommRing R] [AntiLeibnizRing A]
    [AntiLeibnizAlgebra R A] (μ : R) where
  /-- Nondegenerate skew-symmetric invariant bilinear form $\mathfrak{B}$. -/
  form : A →ₗ[R] A →ₗ[R] R
  /-- Rota-Baxter operator $P : A \to_R A$ of weight $\mu$. -/
  rotaBaxter : A →ₗ[R] A
  /-- Skew-quadratic Rota-Baxter axioms of weight $\mu$. -/
  isSkewQuadratic : IsSkewQuadraticRotaBaxter μ form rotaBaxter

namespace SkewQuadraticRotaBaxterAlgebra
variable {R A : Type*} [CommRing R] [AntiLeibnizRing A] [AntiLeibnizAlgebra R A] {μ : R}

/-- Extensionality for `SkewQuadraticRotaBaxterAlgebra`. -/
@[ext] theorem ext {S₁ S₂ : SkewQuadraticRotaBaxterAlgebra R A μ}
    (hf : S₁.form = S₂.form) (hr : S₁.rotaBaxter = S₂.rotaBaxter) : S₁ = S₂ := by
  cases S₁; cases S₂; congr

/-- Involution $(\mathfrak{B}, P) \mapsto (-\mathfrak{B}, -(\mu \mathrm{id} + P))$ on
`SkewQuadraticRotaBaxterAlgebra R A μ`. -/
def dualEquiv :
    SkewQuadraticRotaBaxterAlgebra R A μ ≃ SkewQuadraticRotaBaxterAlgebra R A μ where
  toFun S :=
    { form := -S.form
      rotaBaxter := -(μ • LinearMap.id + S.rotaBaxter)
      isSkewQuadratic := (isSkewQuadraticRotaBaxter_neg_dual_iff μ S.form S.rotaBaxter).mp
        S.isSkewQuadratic }
  invFun S :=
    { form := -S.form
      rotaBaxter := -(μ • LinearMap.id + S.rotaBaxter)
      isSkewQuadratic := (isSkewQuadraticRotaBaxter_neg_dual_iff μ S.form S.rotaBaxter).mp
        S.isSkewQuadratic }
  left_inv S := ext (neg_neg S.form) <| by
    ext a
    simp only [LinearMap.neg_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply]
    abel
  right_inv S := ext (neg_neg S.form) <| by
    ext a
    simp only [LinearMap.neg_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply]
    abel

/-- Form component of `SkewQuadraticRotaBaxterAlgebra.dualEquiv`. -/
@[simp, grind =] theorem dualEquiv_form (S : SkewQuadraticRotaBaxterAlgebra R A μ) :
    (dualEquiv S).form = -S.form := by
  change -S.form = -S.form; rfl

/-- Rota-Baxter operator component of `SkewQuadraticRotaBaxterAlgebra.dualEquiv`. -/
@[simp, grind =] theorem dualEquiv_rotaBaxter (S : SkewQuadraticRotaBaxterAlgebra R A μ) :
    (dualEquiv S).rotaBaxter = -(μ • LinearMap.id + S.rotaBaxter) := by
  change -(μ • LinearMap.id + S.rotaBaxter) = _; rfl

end SkewQuadraticRotaBaxterAlgebra

/-! ### Correspondence between factorizable bialgebras and skew-quadratic Rota-Baxter algebras -/

section ForwardCorrespondence
variable {k A : Type*} [Field k] [AntiLeibnizRing A] [AntiLeibnizAlgebra k A]

/-- Bilinear form $\mathfrak{B}_{\mathcal{I}}(a_1, a_2) = \langle \mathcal{I}^{-1}(a_1), a_2
\rangle$ induced by a factorizable tensor $r \in A \otimes_k A$. -/
noncomputable def factorizableForm {r : A ⊗[k] A} (hr : IsFactorizable r) :
    A →ₗ[k] A →ₗ[k] k :=
  (rFactorEquiv hr).symm.toLinearMap

/-- Evaluation of `factorizableForm`. -/
@[simp, grind =] theorem factorizableForm_apply {r : A ⊗[k] A} (hr : IsFactorizable r)
    (a₁ a₂ : A) : factorizableForm hr a₁ a₂ = (rFactorEquiv hr).symm a₁ a₂ := by
  simp [factorizableForm]

/-- Rota-Baxter operator $P = \mu \tau(r)^\sharp \circ \mathcal{I}^{-1} : A \to_k A$ of weight
$\mu$ induced by a factorizable tensor $r \in A \otimes_k A$. -/
noncomputable def factorizableRotaBaxter (μ : k) {r : A ⊗[k] A} (hr : IsFactorizable r) :
    A →ₗ[k] A :=
  μ • (rSharp (TensorProduct.comm k A A r)).comp (rFactorEquiv hr).symm.toLinearMap

/-- Evaluation of `factorizableRotaBaxter`. -/
@[simp, grind =] theorem factorizableRotaBaxter_apply (μ : k) {r : A ⊗[k] A}
    (hr : IsFactorizable r) (a : A) :
    factorizableRotaBaxter μ hr a =
      μ • rSharp (TensorProduct.comm k A A r) ((rFactorEquiv hr).symm a) := by
  simp [factorizableRotaBaxter]

/-- Factorization identity $\mathcal{I}(\mathcal{I}^{-1}(a_1) \cdot_r \mathcal{I}^{-1}(a_2)) =
\tau(r)^\sharp(\mathcal{I}^{-1}(a_1)) a_2 + a_1 \tau(r)^\sharp(\mathcal{I}^{-1}(a_2)) + a_1 a_2$
for any factorizable tensor $r$. -/
theorem rFactorMap_coboundaryDualMul_symm {r : A ⊗[k] A} (hr : IsFactorizable r) (a₁ a₂ : A) :
    rFactorMap r
        (coboundaryDualMul r ((rFactorEquiv hr).symm a₁) ((rFactorEquiv hr).symm a₂)) =
      rSharp (TensorProduct.comm k A A r) ((rFactorEquiv hr).symm a₁) * a₂ +
        a₁ * rSharp (TensorProduct.comm k A A r) ((rFactorEquiv hr).symm a₂) + a₁ * a₂ := by
  let ξ₁ := (rFactorEquiv hr).symm a₁
  let ξ₂ := (rFactorEquiv hr).symm a₂
  have hqt := hr.isQuasiTriangular
  have hm₁ := ((isALYBESolution_iff_coboundaryDual_rSharp_hom hqt.2).mp hqt.1).2 ξ₁ ξ₂
  have hm₂ := ((isALYBESolution_iff_coboundaryDual_rSharp_comm_hom hqt.2).mp hqt.1).2 ξ₁ ξ₂
  have hr₁ : rSharp r ξ₁ = a₁ + rSharp (TensorProduct.comm k A A r) ξ₁ := by
    have hI : rFactorMap r ξ₁ = a₁ := by
      rw [← rFactorEquiv_apply hr]
      exact (rFactorEquiv hr).apply_symm_apply a₁
    rw [← hI, rFactorMap_apply]
    abel
  have hr₂ : rSharp r ξ₂ = a₂ + rSharp (TensorProduct.comm k A A r) ξ₂ := by
    have hI : rFactorMap r ξ₂ = a₂ := by
      rw [← rFactorEquiv_apply hr]
      exact (rFactorEquiv hr).apply_symm_apply a₂
    rw [← hI, rFactorMap_apply]
    abel
  change rFactorMap r (coboundaryDualMul r ξ₁ ξ₂) =
    rSharp (TensorProduct.comm k A A r) ξ₁ * a₂ +
      a₁ * rSharp (TensorProduct.comm k A A r) ξ₂ + a₁ * a₂
  rw [rFactorMap_apply, hm₁, hm₂, hr₁, hr₂]
  simp only [add_mul, mul_add]
  abel

/-- Forward direction of the factorizable/skew-quadratic Rota-Baxter correspondence: for any
factorizable tensor $r \in A \otimes_k A$ and any $\mu \in k$,
$(\mathfrak{B}_{\mathcal{I}}, \mu \tau(r)^\sharp \mathcal{I}^{-1})$ makes $A$ a skew-quadratic
Rota-Baxter anti-Leibniz algebra of weight $\mu$. -/
theorem isSkewQuadraticRotaBaxter_factorizable (μ : k) {r : A ⊗[k] A} (hr : IsFactorizable r) :
    IsSkewQuadraticRotaBaxter μ (factorizableForm hr) (factorizableRotaBaxter μ hr) := by
  rw [isSkewQuadraticRotaBaxter_iff]
  have hnd : IsNondegenerateForm (factorizableForm hr) := by
    rw [isNondegenerateForm_iff]
    intro a₁ ha₁
    refine (map_eq_zero_iff (rFactorEquiv hr).symm (rFactorEquiv hr).symm.injective).mp ?_
    ext a₂
    simpa only [factorizableForm_apply, LinearMap.zero_apply] using ha₁ a₂
  have hskew : IsSkewSymmetricForm (factorizableForm hr) := by
    rw [isSkewSymmetricForm_iff]
    intro a₁ a₂
    simp only [factorizableForm_apply]
    exact rFactorEquiv_symm_skew hr a₁ a₂
  have hinv : IsInvariantForm (factorizableForm hr) := by
    rw [isInvariantForm_iff]
    intro a₁ a₂ a₃
    have hinva := (isInvariantTensor_sub_comm_iff_rFactorMap_coregRight r).mp
      hr.isQuasiTriangular.2 a₂
    have happ := LinearMap.congr_fun hinva ((rFactorEquiv hr).symm a₁)
    simp only [LinearMap.comp_apply, rightMul_apply, ← rFactorEquiv_apply hr,
      LinearEquiv.apply_symm_apply] at happ
    have hsymm : (rFactorEquiv hr).symm (a₁ * a₂) =
        coregRight k A a₂ ((rFactorEquiv hr).symm a₁) :=
      (rFactorEquiv hr).injective (by
        rw [(rFactorEquiv hr).apply_symm_apply, happ])
    simp only [factorizableForm_apply, hsymm, coregRight_apply]
  have hrb : IsRotaBaxterWeight μ (factorizableRotaBaxter μ hr) := by
    rw [isRotaBaxterWeight_iff]
    intro a₁ a₂
    let ξ₁ := (rFactorEquiv hr).symm a₁
    let ξ₂ := (rFactorEquiv hr).symm a₂
    have hsum : factorizableRotaBaxter μ hr a₁ * a₂ + a₁ * factorizableRotaBaxter μ hr a₂ +
        μ • (a₁ * a₂) =
        μ • rFactorMap r (coboundaryDualMul r ξ₁ ξ₂) := by
      rw [rFactorMap_coboundaryDualMul_symm hr a₁ a₂, factorizableRotaBaxter_apply,
        factorizableRotaBaxter_apply]
      simp only [smul_add, smul_mul_assoc, mul_smul_comm]
    have hsymm : (rFactorEquiv hr).symm (μ • rFactorMap r (coboundaryDualMul r ξ₁ ξ₂)) =
        μ • coboundaryDualMul r ξ₁ ξ₂ := by
      rw [map_smul, ← rFactorEquiv_apply hr, LinearEquiv.symm_apply_apply]
    have hm₂ := ((isALYBESolution_iff_coboundaryDual_rSharp_comm_hom
      hr.isQuasiTriangular.2).mp hr.isQuasiTriangular.1).2 ξ₁ ξ₂
    rw [hsum, factorizableRotaBaxter_apply μ hr (μ • rFactorMap r (coboundaryDualMul r ξ₁ ξ₂)),
      hsymm, map_smul, hm₂, factorizableRotaBaxter_apply, factorizableRotaBaxter_apply]
    simp only [ξ₁, ξ₂, smul_mul_assoc, mul_smul_comm, smul_smul]
  refine ⟨hnd, hskew, hinv, hrb, fun a₁ a₂ ↦ ?_⟩
  let ξ₁ := (rFactorEquiv hr).symm a₁
  let ξ₂ := (rFactorEquiv hr).symm a₂
  have hskew_pa : factorizableForm hr (factorizableRotaBaxter μ hr a₁) a₂ =
      -factorizableForm hr a₂ (factorizableRotaBaxter μ hr a₁) :=
    (isSkewSymmetricForm_iff _).mp hskew _ _
  rw [hskew_pa, factorizableForm_apply, factorizableForm_apply, factorizableForm_apply,
    factorizableRotaBaxter_apply, factorizableRotaBaxter_apply, map_smul, map_smul,
    smul_eq_mul, smul_eq_mul]
  change -(μ * ξ₂ (rSharp (TensorProduct.comm k A A r) ξ₁)) +
      μ * ξ₁ (rSharp (TensorProduct.comm k A A r) ξ₂) + μ * ξ₁ a₂ = 0
  rw [dual_rSharp_comm_eq r ξ₁ ξ₂]
  have hdiff : μ * ξ₂ (rSharp r ξ₁) - μ * ξ₂ (rSharp (TensorProduct.comm k A A r) ξ₁) =
      μ * ξ₂ a₁ := by
    have hI : rFactorMap r ξ₁ = a₁ := by
      rw [← rFactorEquiv_apply hr]
      exact (rFactorEquiv hr).apply_symm_apply a₁
    rw [← hI, rFactorMap_apply, map_sub]
    ring
  have hskew₁₂ : ξ₂ a₁ = -ξ₁ a₂ := rFactorEquiv_symm_skew hr a₂ a₁
  linear_combination hdiff + μ * hskew₁₂

/-- Bundled `SkewQuadraticRotaBaxterAlgebra` induced by a factorizable tensor $r$. -/
noncomputable def skewQuadraticRBOfFactorizable (μ : k) {r : A ⊗[k] A} (hr : IsFactorizable r) :
    SkewQuadraticRotaBaxterAlgebra k A μ where
  form := factorizableForm hr
  rotaBaxter := factorizableRotaBaxter μ hr
  isSkewQuadratic := isSkewQuadraticRotaBaxter_factorizable μ hr

/-- Under $r \mapsto \tau(r)$, the induced bilinear form negates:
$\mathfrak{B}_{\mathcal{I}_{\tau(r)}} = -\mathfrak{B}_{\mathcal{I}_r}$. -/
theorem factorizableForm_comm {r : A ⊗[k] A} (hr : IsFactorizable r) :
    factorizableForm ((isFactorizable_comm_iff r).mpr hr) = -factorizableForm hr := by
  let hr' := (isFactorizable_comm_iff r).mpr hr
  have hsymm : ∀ a : A, (rFactorEquiv hr').symm a = -(rFactorEquiv hr).symm a := fun a ↦
    (rFactorEquiv hr').injective <| by
      rw [(rFactorEquiv hr').apply_symm_apply, map_neg, rFactorEquiv_apply, rFactorMap_comm,
        LinearMap.neg_apply, neg_neg, ← rFactorEquiv_apply hr,
        (rFactorEquiv hr).apply_symm_apply]
  ext a₁ a₂
  simp only [factorizableForm_apply, hsymm, LinearMap.neg_apply]

/-- Under $r \mapsto \tau(r)$, the induced Rota-Baxter operator transforms as
$P_{\tau(r)} = -(\mu \mathrm{id} + P_r)$. -/
theorem factorizableRotaBaxter_comm (μ : k) {r : A ⊗[k] A} (hr : IsFactorizable r) :
    factorizableRotaBaxter μ ((isFactorizable_comm_iff r).mpr hr) =
      -(μ • LinearMap.id + factorizableRotaBaxter μ hr) := by
  let hr' := (isFactorizable_comm_iff r).mpr hr
  have hsymm : ∀ a : A, (rFactorEquiv hr').symm a = -(rFactorEquiv hr).symm a := fun a ↦
    (rFactorEquiv hr').injective <| by
      rw [(rFactorEquiv hr').apply_symm_apply, map_neg, rFactorEquiv_apply, rFactorMap_comm,
        LinearMap.neg_apply, neg_neg, ← rFactorEquiv_apply hr,
        (rFactorEquiv hr).apply_symm_apply]
  ext a
  rw [factorizableRotaBaxter_apply, hsymm, TensorProduct.comm_comm, map_neg, smul_neg,
    LinearMap.neg_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
    factorizableRotaBaxter_apply]
  have hI : rSharp r ((rFactorEquiv hr).symm a) =
      a + rSharp (TensorProduct.comm k A A r) ((rFactorEquiv hr).symm a) := by
    have ha : rFactorMap r ((rFactorEquiv hr).symm a) = a := by
      rw [← rFactorEquiv_apply hr]
      exact (rFactorEquiv hr).apply_symm_apply a
    rw [← sub_eq_iff_eq_add, ← rFactorMap_apply, ha]
  rw [hI, smul_add]

end ForwardCorrespondence

/-! ### Converse construction, mutual-inverse equivalence, and commutative diagram -/

section ConverseAndEquiv
variable {k A : Type*} [Field k] [AntiLeibnizRing A] [AntiLeibnizAlgebra k A]
  [FiniteDimensional k A]

private theorem eq_zero_of_dualPair2_zero_rb {U V : Type*} [AddCommGroup U] [Module k U]
    [AddCommGroup V] [Module k V] {t : U ⊗[k] V}
    (h : ∀ (ξ : Module.Dual k U) (η : Module.Dual k V), dualPair2 ξ η t = 0) : t = 0 := by
  have heval : ∀ η : Module.Dual k V, evalRight η t = 0 := fun η ↦
    (Module.forall_dual_apply_eq_zero_iff k _).mp fun ξ ↦ by
      have hd : ξ (evalRight η t) = dualPair2 ξ η t :=
        TensorProduct.inductionOn t (fun _ _ ↦ by simp [mul_comm]) fun _ _ hx hy ↦ by
          simp only [map_add, hx, hy]
      rw [hd]; exact h ξ η
  classical
  let b := Module.Basis.ofVectorSpace k V
  refine (TensorProduct.equivFinsuppOfBasisRight b).injective ?_
  ext i
  have hci : ((TensorProduct.rid k U).toLinearMap ∘ₗ (b.coord i).lTensor U) t = 0 :=
    heval (b.coord i)
  simpa [TensorProduct.equivFinsuppOfBasisRight_apply] using hci

private noncomputable def tensorOfSharp (L : Module.Dual k A →ₗ[k] A) : A ⊗[k] A :=
  TensorProduct.map LinearMap.id L
    (TensorProduct.comm k (Module.Dual k A) A ((dualTensorHomEquiv k A A).symm LinearMap.id))

private theorem rSharp_tensorOfSharp (L : Module.Dual k A →ₗ[k] A) :
    rSharp (tensorOfSharp L) = L := by
  let b := Module.finBasis k A
  have hid : (dualTensorHomEquiv k A A).symm LinearMap.id = ∑ i, b.coord i ⊗ₜ[k] b i := by
    apply (dualTensorHomEquiv k A A).injective
    rw [LinearEquiv.apply_symm_apply]
    ext x
    simp only [map_sum, LinearMap.sum_apply, dualTensorHomEquiv_tmul, LinearMap.id_apply]
    exact (b.sum_repr x).symm
  have hsum : ∀ (s : Finset (Fin (Module.finrank k A))) (f : Fin (Module.finrank k A) → A ⊗[k] A)
      (ξ : Module.Dual k A),
      rSharp (∑ i ∈ s, f i) ξ = ∑ i ∈ s, rSharp (f i) ξ := fun s f ξ ↦ by
    classical
    refine Finset.induction_on s (by simp [rSharp_apply]) fun i t hi ih ↦ ?_
    rw [Finset.sum_insert hi, rSharp_add, LinearMap.add_apply, ih, Finset.sum_insert hi]
  ext ξ
  simp only [tensorOfSharp, hid, map_sum, TensorProduct.comm_tmul, TensorProduct.map_tmul,
    LinearMap.id_apply]
  rw [hsum]
  simp only [rSharp_tmul, ← map_smul, ← map_sum]
  refine congrArg L (b.ext fun j ↦ ?_)
  simp

/-- On a finite-dimensional vector space over $k$, `rSharp` is a $k$-linear isomorphism
$(A \otimes_k A) \simeq_k (A^* \to_k A)$. -/
noncomputable def rSharpEquiv : (A ⊗[k] A) ≃ₗ[k] (Module.Dual k A →ₗ[k] A) where
  toFun := rSharp
  map_add' := rSharp_add
  map_smul' c r := by simp only [rSharp_smul, RingHom.id_apply]
  invFun := tensorOfSharp
  left_inv r := by
    have hinj : Function.Injective (rSharp (R := k) (V := A)) := fun r₁ r₂ h ↦
      sub_eq_zero.mp (eq_zero_of_dualPair2_zero_rb fun ξ₁ ξ₂ ↦ by
        rw [← dual_rSharp_eq, rSharp_sub, h, sub_self, LinearMap.zero_apply, map_zero])
    exact hinj (rSharp_tensorOfSharp (rSharp r))
  right_inv := rSharp_tensorOfSharp

/-- Evaluation of `rSharpEquiv` equals `rSharp`. -/
@[simp, grind =] theorem rSharpEquiv_apply (r : A ⊗[k] A) :
    rSharpEquiv r = rSharp r := by
  change rSharp r = rSharp r; rfl

/-- Evaluation of `rSharp` on `rSharpEquiv.symm L` recovers `L`. -/
@[simp] theorem rSharp_rSharpEquiv_symm (L : Module.Dual k A →ₗ[k] A) :
    rSharp (rSharpEquiv.symm L) = L :=
  rSharpEquiv.apply_symm_apply L

/-- $2$-tensor $r \in A \otimes_k A$ constructed from a skew-quadratic Rota-Baxter algebra
$(A, \cdot, \mathfrak{B}, P)$ of nonzero weight $\mu$ via
$r^\sharp = \mu^{-1} (P + \mu \mathrm{id}) \circ \mathcal{I}_{\mathfrak{B}}$. -/
noncomputable def skewQuadraticTensor (μ : k) (B : A →ₗ[k] A →ₗ[k] k)
    (hnd : IsNondegenerateForm B) (P : A →ₗ[k] A) : A ⊗[k] A :=
  rSharpEquiv.symm (μ⁻¹ • (P + μ • LinearMap.id).comp (formEquiv B hnd).symm.toLinearMap)

/-- `rSharp` of `skewQuadraticTensor` equals $\mu^{-1}(P + \mu \mathrm{id}) \circ
\mathcal{I}_{\mathfrak{B}}$. -/
@[simp, grind =] theorem rSharp_skewQuadraticTensor (μ : k) (B : A →ₗ[k] A →ₗ[k] k)
    (hnd : IsNondegenerateForm B) (P : A →ₗ[k] A) :
    rSharp (skewQuadraticTensor μ B hnd P) =
      μ⁻¹ • (P + μ • LinearMap.id).comp (formEquiv B hnd).symm.toLinearMap := by
  unfold skewQuadraticTensor
  exact rSharp_rSharpEquiv_symm _

/-- For a skew-quadratic Rota-Baxter algebra of weight $\mu$, $\tau(r)^\sharp =
\mu^{-1} P \circ \mathcal{I}_{\mathfrak{B}}$. -/
theorem rSharp_comm_skewQuadraticTensor {μ : k} {B : A →ₗ[k] A →ₗ[k] k} {P : A →ₗ[k] A}
    (hRB : IsSkewQuadraticRotaBaxter μ B P) :
    rSharp (TensorProduct.comm k A A
      (skewQuadraticTensor μ B (isSkewQuadraticRotaBaxter_iff μ B P |>.mp hRB).1 P)) =
      μ⁻¹ • P.comp
        (formEquiv B (isSkewQuadraticRotaBaxter_iff μ B P |>.mp hRB).1).symm.toLinearMap := by
  rcases (isSkewQuadraticRotaBaxter_iff μ B P).mp hRB with ⟨hnd, hskew, -, -, hquad⟩
  let r := skewQuadraticTensor μ B hnd P
  let IB := (formEquiv B hnd).symm
  ext ξ₁
  refine sub_eq_zero.mp ((Module.forall_dual_apply_eq_zero_iff k _).mp fun ξ₂ ↦ ?_)
  obtain ⟨a₁, rfl⟩ := (formEquiv B hnd).surjective ξ₁
  obtain ⟨a₂, rfl⟩ := (formEquiv B hnd).surjective ξ₂
  rw [map_sub, dual_rSharp_comm_eq, rSharp_skewQuadraticTensor]
  simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.symm_apply_apply, LinearMap.add_apply, LinearMap.id_apply, formEquiv_apply,
    map_smul, map_add, smul_eq_mul]
  have hsk : B (P a₁) a₂ = -B a₂ (P a₁) := (isSkewSymmetricForm_iff B).mp hskew (P a₁) a₂
  have hq := hquad a₁ a₂
  rw [hsk] at hq
  linear_combination μ⁻¹ * hq

/-- For $\mu \neq 0$, `rFactorMap` of `skewQuadraticTensor` recovers
$\mathcal{I}_{\mathfrak{B}} = \varphi_{\mathfrak{B}}^{-1}$. -/
theorem rFactorMap_skewQuadraticTensor {μ : k} (hμ : μ ≠ 0) {B : A →ₗ[k] A →ₗ[k] k}
    {P : A →ₗ[k] A} (hRB : IsSkewQuadraticRotaBaxter μ B P) :
    rFactorMap (skewQuadraticTensor μ B (isSkewQuadraticRotaBaxter_iff μ B P |>.mp hRB).1 P) =
      (formEquiv B (isSkewQuadraticRotaBaxter_iff μ B P |>.mp hRB).1).symm.toLinearMap := by
  let hnd := (isSkewQuadraticRotaBaxter_iff μ B P |>.mp hRB).1
  ext ξ
  rw [rFactorMap_apply, rSharp_skewQuadraticTensor, rSharp_comm_skewQuadraticTensor hRB]
  simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.add_apply,
    LinearMap.id_apply, LinearEquiv.coe_toLinearMap, smul_add, smul_smul, inv_mul_cancel₀ hμ,
    one_smul]
  abel

private theorem isInvariant_skewQuadraticTensor_sub_comm {μ : k} (hμ : μ ≠ 0)
    {B : A →ₗ[k] A →ₗ[k] k} {P : A →ₗ[k] A} (hRB : IsSkewQuadraticRotaBaxter μ B P) :
    let r := skewQuadraticTensor μ B (isSkewQuadraticRotaBaxter_iff μ B P |>.mp hRB).1 P
    IsInvariantTensor (r - TensorProduct.comm k A A r) := by
  intro r
  rcases (isSkewQuadraticRotaBaxter_iff μ B P).mp hRB with ⟨hnd, -, hinv, -, -⟩
  rw [isInvariantTensor_sub_comm_iff_rFactorMap_coregRight, rFactorMap_skewQuadraticTensor hμ hRB]
  intro a
  ext ξ
  obtain ⟨a₁, rfl⟩ := (formEquiv B hnd).surjective ξ
  apply (formEquiv B hnd).injective
  ext a₃
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply,
    LinearEquiv.symm_apply_apply, rightMul_apply, coregRight_apply, formEquiv_apply]
  exact ((isInvariantForm_iff B).mp hinv a₁ a a₃).symm

/-- Linear isomorphism $\mu^{-1} \mathcal{I}_{\mathfrak{B}} : (A^*, \cdot_r) \simeq (A, \cdot_P)$
intertwining `coboundaryDualMul` and `rotaBaxterDerivedBil` in the converse construction. -/
noncomputable def skewQuadraticDualToDerivedEquiv {μ : k} (hμ : μ ≠ 0)
    {B : A →ₗ[k] A →ₗ[k] k} {P : A →ₗ[k] A} (hRB : IsSkewQuadraticRotaBaxter μ B P) :
    AntiLeibnizEquiv k
      (CoboundaryDual
        (skewQuadraticTensor μ B (isSkewQuadraticRotaBaxter_iff μ B P |>.mp hRB).1 P))
      (RotaBaxterDerived μ P) where
  toLinearEquiv :=
    let hnd := (isSkewQuadraticRotaBaxter_iff μ B P |>.mp hRB).1
    let r := skewQuadraticTensor μ B hnd P
    let uμ : kˣ := Units.mk0 μ hμ
    (BilAlg.toVal (coboundaryDualMul r)).trans
      (((formEquiv B hnd).symm.trans (DistribMulAction.toLinearEquiv k A uμ⁻¹)).trans
        (BilAlg.ofVal (rotaBaxterDerivedBil μ P)))
  map_mul' ξ₁ ξ₂ := by
    rcases (isSkewQuadraticRotaBaxter_iff μ B P).mp hRB with ⟨hnd, hskew, hinv, -, -⟩
    let r := skewQuadraticTensor μ B hnd P
    let IB := (formEquiv B hnd).symm
    let u₁ := BilAlg.toVal (coboundaryDualMul r) ξ₁
    let u₂ := BilAlg.toVal (coboundaryDualMul r) ξ₂
    apply (BilAlg.toVal (rotaBaxterDerivedBil μ P)).injective
    change μ⁻¹ • IB (coboundaryDualMul r u₁ u₂) =
      rotaBaxterDerivedBil μ P (μ⁻¹ • IB u₁) (μ⁻¹ • IB u₂)
    have hL : ∀ (x : A) (η : Module.Dual k A), IB (coregLeft k A x η) = x * IB η := fun x η ↦ by
      obtain ⟨y, rfl⟩ := (formEquiv B hnd).surjective η
      apply (formEquiv B hnd).injective
      ext z
      simp only [IB, LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply, coregLeft_apply,
        formEquiv_apply]
      exact (IsInvariantForm.mul_swap_left hskew hinv x y z).symm
    have hR : ∀ (x : A) (η : Module.Dual k A), IB (coregRight k A x η) = IB η * x := fun x η ↦ by
      obtain ⟨y, rfl⟩ := (formEquiv B hnd).surjective η
      apply (formEquiv B hnd).injective
      ext z
      simp only [IB, LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply, coregRight_apply,
        formEquiv_apply]
      exact ((isInvariantForm_iff B).mp hinv y x z).symm
    have hIB_mul : IB (coboundaryDualMul r u₁ u₂) =
        rSharp r u₁ * rSharp r u₂ -
          rSharp (TensorProduct.comm k A A r) u₁ *
            rSharp (TensorProduct.comm k A A r) u₂ := by
      rw [coboundaryDualMul_apply, map_add, hL, hR]
      have hIB1 : IB u₁ = rSharp r u₁ - rSharp (TensorProduct.comm k A A r) u₁ := by
        have hf := LinearMap.congr_fun (rFactorMap_skewQuadraticTensor hμ hRB) u₁
        simpa only [rFactorMap_apply, LinearEquiv.coe_toLinearMap] using hf.symm
      have hIB2 : IB u₂ = rSharp r u₂ - rSharp (TensorProduct.comm k A A r) u₂ := by
        have hf := LinearMap.congr_fun (rFactorMap_skewQuadraticTensor hμ hRB) u₂
        simpa only [rFactorMap_apply, LinearEquiv.coe_toLinearMap] using hf.symm
      rw [hIB1, hIB2]
      simp only [mul_sub, sub_mul]
      abel
    have hder : rotaBaxterDerivedBil μ P (IB u₁) (IB u₂) =
        μ • (rSharp r u₁ * rSharp r u₂ -
          rSharp (TensorProduct.comm k A A r) u₁ *
            rSharp (TensorProduct.comm k A A r) u₂) := by
      have hP1 : P (IB u₁) = μ • rSharp (TensorProduct.comm k A A r) u₁ := by
        have hc := LinearMap.congr_fun (rSharp_comm_skewQuadraticTensor hRB) u₁
        simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hc
        change P (IB u₁) = μ • rSharp (TensorProduct.comm k A A r) u₁
        rw [hc, smul_smul, mul_inv_cancel₀ hμ, one_smul]
      have hP2 : P (IB u₂) = μ • rSharp (TensorProduct.comm k A A r) u₂ := by
        have hc := LinearMap.congr_fun (rSharp_comm_skewQuadraticTensor hRB) u₂
        simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hc
        change P (IB u₂) = μ • rSharp (TensorProduct.comm k A A r) u₂
        rw [hc, smul_smul, mul_inv_cancel₀ hμ, one_smul]
      have hIB1 : IB u₁ = rSharp r u₁ - rSharp (TensorProduct.comm k A A r) u₁ := by
        have hf := LinearMap.congr_fun (rFactorMap_skewQuadraticTensor hμ hRB) u₁
        simpa only [rFactorMap_apply, LinearEquiv.coe_toLinearMap] using hf.symm
      have hIB2 : IB u₂ = rSharp r u₂ - rSharp (TensorProduct.comm k A A r) u₂ := by
        have hf := LinearMap.congr_fun (rFactorMap_skewQuadraticTensor hμ hRB) u₂
        simpa only [rFactorMap_apply, LinearEquiv.coe_toLinearMap] using hf.symm
      rw [rotaBaxterDerivedBil_apply, hP1, hP2, hIB1, hIB2]
      simp only [smul_mul_assoc, mul_smul_comm, mul_sub, sub_mul, smul_sub]
      abel
    have hder_smul : rotaBaxterDerivedBil μ P (μ⁻¹ • IB u₁) (μ⁻¹ • IB u₂) =
        (μ⁻¹ * μ⁻¹) • rotaBaxterDerivedBil μ P (IB u₁) (IB u₂) := by
      rw [LinearMap.map_smul₂, map_smul, smul_smul]
    rw [hder_smul, hder, hIB_mul, smul_smul, mul_assoc, inv_mul_cancel₀ hμ, mul_one]

/-- Converse direction (part 1): for $\mu \neq 0$, `skewQuadraticTensor` is a solution of the
anti-Leibniz Yang-Baxter equation in $(A, \cdot)$. -/
theorem isALYBESolution_skewQuadraticTensor {μ : k} (hμ : μ ≠ 0)
    {B : A →ₗ[k] A →ₗ[k] k} {P : A →ₗ[k] A} (hRB : IsSkewQuadraticRotaBaxter μ B P) :
    IsALYBESolution
      (skewQuadraticTensor μ B (isSkewQuadraticRotaBaxter_iff μ B P |>.mp hRB).1 P) := by
  let hnd := (isSkewQuadraticRotaBaxter_iff μ B P |>.mp hRB).1
  let hP := (isSkewQuadraticRotaBaxter_iff μ B P |>.mp hRB).2.2.2.1
  let r := skewQuadraticTensor μ B hnd P
  have hinv := isInvariant_skewQuadraticTensor_sub_comm hμ hRB
  let e := skewQuadraticDualToDerivedEquiv hμ hRB
  have hmul : IsAntiLeibnizMul (coboundaryDualMul r) := by
    refine BilAlg.isAntiLeibniz_iff_mul.mp ⟨fun x y z ↦ e.toLinearEquiv.injective ?_⟩
    let _ := hP.isAntiLeibnizMul
    have hm : ∀ u v, e.toLinearEquiv (u * v) = e.toLinearEquiv u * e.toLinearEquiv v := e.map_mul
    rw [map_add, map_add, hm, hm, hm, hm, hm, hm, map_zero]
    exact anti_leibniz (e.toLinearEquiv x) (e.toLinearEquiv y) (e.toLinearEquiv z)
  refine (isALYBESolution_iff_coboundaryDual_rSharp_hom hinv).mpr ⟨hmul, fun ξ₁ ξ₂ ↦ ?_⟩
  let x₁ : CoboundaryDual r := BilAlg.ofVal (coboundaryDualMul r) ξ₁
  let x₂ : CoboundaryDual r := BilAlg.ofVal (coboundaryDualMul r) ξ₂
  have hcomp : ∀ x : CoboundaryDual r,
      rSharp r (BilAlg.toVal (coboundaryDualMul r) x) = rotaBaxterShiftHom hP (e x) := fun x ↦ by
    rw [rSharp_skewQuadraticTensor, rotaBaxterShiftHom_apply]
    simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearMap.add_apply, LinearMap.id_apply]
    change μ⁻¹ • (P ((formEquiv B hnd).symm (BilAlg.toVal (coboundaryDualMul r) x)) +
        μ • (formEquiv B hnd).symm (BilAlg.toVal (coboundaryDualMul r) x)) =
      P (μ⁻¹ • (formEquiv B hnd).symm (BilAlg.toVal (coboundaryDualMul r) x)) +
        μ • (μ⁻¹ • (formEquiv B hnd).symm (BilAlg.toVal (coboundaryDualMul r) x))
    rw [smul_add, map_smul, smul_comm]
  have hx12 : BilAlg.toVal (coboundaryDualMul r) (x₁ * x₂) = coboundaryDualMul r ξ₁ ξ₂ := rfl
  rw [← hx12, hcomp (x₁ * x₂), e.map_mul, map_mul (rotaBaxterShiftHom hP), ← hcomp x₁,
    ← hcomp x₂]
  rfl

/-- Converse direction (part 2): for $\mu \neq 0$, `skewQuadraticTensor` gives rise to a
factorizable anti-Leibniz bialgebra $(A, \cdot, \Delta_r)$. -/
theorem isFactorizable_skewQuadraticTensor {μ : k} (hμ : μ ≠ 0)
    {B : A →ₗ[k] A →ₗ[k] k} {P : A →ₗ[k] A} (hRB : IsSkewQuadraticRotaBaxter μ B P) :
    IsFactorizable
      (skewQuadraticTensor μ B (isSkewQuadraticRotaBaxter_iff μ B P |>.mp hRB).1 P) := by
  rw [isFactorizable_iff, isQuasiTriangular_iff]
  refine ⟨⟨isALYBESolution_skewQuadraticTensor hμ hRB,
    isInvariant_skewQuadraticTensor_sub_comm hμ hRB⟩, ?_⟩
  rw [rFactorMap_skewQuadraticTensor hμ hRB]
  exact (formEquiv B (isSkewQuadraticRotaBaxter_iff μ B P |>.mp hRB).1).symm.bijective

/-- Explicit one-to-one correspondence between factorizable $r$-matrices on a finite-dimensional
anti-Leibniz algebra $A$ and skew-quadratic Rota-Baxter anti-Leibniz algebra structures on $A$ of
nonzero weight $\mu$. -/
noncomputable def factorizableEquivSkewQuadraticRB {μ : k} (hμ : μ ≠ 0) :
    { r : A ⊗[k] A // IsFactorizable r } ≃ SkewQuadraticRotaBaxterAlgebra k A μ where
  toFun r := skewQuadraticRBOfFactorizable μ r.2
  invFun S :=
    ⟨skewQuadraticTensor μ S.form
      ((isSkewQuadraticRotaBaxter_iff μ S.form S.rotaBaxter).mp S.isSkewQuadratic).1
      S.rotaBaxter,
     isFactorizable_skewQuadraticTensor hμ S.isSkewQuadratic⟩
  left_inv := fun ⟨r, hr⟩ ↦ Subtype.ext <| by
    dsimp only [skewQuadraticRBOfFactorizable]
    let hnd := (isSkewQuadraticRotaBaxter_iff μ (factorizableForm hr)
      (factorizableRotaBaxter μ hr) |>.mp (isSkewQuadraticRotaBaxter_factorizable μ hr)).1
    refine rSharpEquiv.injective (LinearMap.ext fun ξ ↦ ?_)
    simp only [rSharpEquiv_apply, rSharp_skewQuadraticTensor, LinearMap.smul_apply,
      LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.add_apply,
      LinearMap.id_apply]
    have hfe : (formEquiv (factorizableForm hr) hnd).symm ξ = rFactorMap r ξ := by
      apply (formEquiv (factorizableForm hr) hnd).injective
      ext a₂
      rw [LinearEquiv.apply_symm_apply, formEquiv_apply, factorizableForm_apply,
        ← rFactorEquiv_apply hr, LinearEquiv.symm_apply_apply]
    change μ⁻¹ • (factorizableRotaBaxter μ hr ((formEquiv (factorizableForm hr) hnd).symm ξ) +
      μ • (formEquiv (factorizableForm hr) hnd).symm ξ) = rSharp r ξ
    rw [hfe, factorizableRotaBaxter_apply]
    have hsymm : (rFactorEquiv hr).symm (rFactorMap r ξ) = ξ := by
      rw [← rFactorEquiv_apply hr, LinearEquiv.symm_apply_apply]
    rw [hsymm, rFactorMap_apply, smul_sub]
    have hlin : μ • rSharp (TensorProduct.comm k A A r) ξ +
        (μ • rSharp r ξ - μ • rSharp (TensorProduct.comm k A A r) ξ) =
        μ • rSharp r ξ := by abel
    rw [hlin, smul_smul, inv_mul_cancel₀ hμ, one_smul]
  right_inv S := by
    let hnd := ((isSkewQuadraticRotaBaxter_iff μ S.form S.rotaBaxter).mp S.isSkewQuadratic).1
    let hr := isFactorizable_skewQuadraticTensor hμ S.isSkewQuadratic
    have hsymm : ∀ a : A, (rFactorEquiv hr).symm a = formEquiv S.form hnd a := fun a ↦
      (rFactorEquiv hr).injective <| by
        rw [(rFactorEquiv hr).apply_symm_apply, rFactorEquiv_apply,
          rFactorMap_skewQuadraticTensor hμ S.isSkewQuadratic, LinearEquiv.coe_toLinearMap,
          LinearEquiv.symm_apply_apply]
    refine SkewQuadraticRotaBaxterAlgebra.ext ?_ ?_
    · ext a₁ a₂
      change factorizableForm hr a₁ a₂ = S.form a₁ a₂
      rw [factorizableForm_apply, hsymm, formEquiv_apply]
    · ext a
      change factorizableRotaBaxter μ hr a = S.rotaBaxter a
      rw [factorizableRotaBaxter_apply, hsymm, rSharp_comm_skewQuadraticTensor S.isSkewQuadratic]
      simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        LinearEquiv.symm_apply_apply, smul_smul, mul_inv_cancel₀ hμ, one_smul]

/-- Involution $r \mapsto \tau(r)$ on factorizable $2$-tensors. -/
def factorizableCommEquiv :
    { r : A ⊗[k] A // IsFactorizable r } ≃ { r : A ⊗[k] A // IsFactorizable r } where
  toFun r := ⟨TensorProduct.comm k A A r.1, (isFactorizable_comm_iff r.1).mpr r.2⟩
  invFun r := ⟨TensorProduct.comm k A A r.1, (isFactorizable_comm_iff r.1).mpr r.2⟩
  left_inv r := Subtype.ext (TensorProduct.comm_comm k A A r.1)
  right_inv r := Subtype.ext (TensorProduct.comm_comm k A A r.1)

/-- Forward commutativity of the correspondence square: sending $r \mapsto \tau(r)$ and applying
`factorizableEquivSkewQuadraticRB` equals applying `SkewQuadraticRotaBaxterAlgebra.dualEquiv`. -/
theorem factorizableEquivSkewQuadraticRB_comm {μ : k} (hμ : μ ≠ 0)
    (r : { r : A ⊗[k] A // IsFactorizable r }) :
    factorizableEquivSkewQuadraticRB hμ (factorizableCommEquiv r) =
      SkewQuadraticRotaBaxterAlgebra.dualEquiv (factorizableEquivSkewQuadraticRB hμ r) :=
  SkewQuadraticRotaBaxterAlgebra.ext (factorizableForm_comm r.2)
    (factorizableRotaBaxter_comm μ r.2)

/-- Inverse commutativity of the correspondence square: applying
`SkewQuadraticRotaBaxterAlgebra.dualEquiv` and `(factorizableEquivSkewQuadraticRB hμ).symm` equals
applying `factorizableCommEquiv`. -/
theorem factorizableEquivSkewQuadraticRB_symm_dual {μ : k} (hμ : μ ≠ 0)
    (S : SkewQuadraticRotaBaxterAlgebra k A μ) :
    (factorizableEquivSkewQuadraticRB hμ).symm (SkewQuadraticRotaBaxterAlgebra.dualEquiv S) =
      factorizableCommEquiv ((factorizableEquivSkewQuadraticRB hμ).symm S) := by
  apply (factorizableEquivSkewQuadraticRB hμ).injective
  rw [Equiv.apply_symm_apply, factorizableEquivSkewQuadraticRB_comm hμ, Equiv.apply_symm_apply]

end ConverseAndEquiv

/-! ### Corollaries: dual Rota-Baxter operator and bialgebra isomorphism -/

section DualRotaBaxterCorollary
variable {k A : Type*} [Field k] [AntiLeibnizRing A] [AntiLeibnizAlgebra k A]

/-- If $r \in A \otimes_k A$ is factorizable with $P = \mu \tau(r)^\sharp \mathcal{I}^{-1}$, then
$-\mu \mathrm{id} - P$ is also a Rota-Baxter operator of weight $\mu$ on $(A, \cdot)$. -/
theorem isRotaBaxterWeight_neg_id_sub_factorizableRotaBaxter (μ : k) {r : A ⊗[k] A}
    (hr : IsFactorizable r) :
    IsRotaBaxterWeight μ (-μ • LinearMap.id - factorizableRotaBaxter μ hr) := by
  have heq : -μ • LinearMap.id - factorizableRotaBaxter μ hr =
      -(μ • LinearMap.id + factorizableRotaBaxter μ hr) := by
    ext a
    simp only [LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.add_apply,
      LinearMap.smul_apply, neg_smul]
    abel
  rw [heq, isRotaBaxterWeight_neg_add_iff]
  exact ((isSkewQuadraticRotaBaxter_iff μ _ _).mp
    (isSkewQuadraticRotaBaxter_factorizable μ hr)).2.2.2.1

/-- If $r \in A \otimes_k A$ is factorizable with $P = \mu \tau(r)^\sharp \mathcal{I}^{-1}$, then
$-\mu \mathrm{id} - P$ is a Rota-Baxter operator of weight $\mu$ on the quadratic anti-Leibniz
algebra $(A, \cdot, \mathfrak{B}_{\mathcal{I}})$. -/
theorem isSkewQuadraticRotaBaxter_neg_id_sub_factorizableRotaBaxter (μ : k) {r : A ⊗[k] A}
    (hr : IsFactorizable r) :
    IsSkewQuadraticRotaBaxter μ (factorizableForm hr)
      (-μ • LinearMap.id - factorizableRotaBaxter μ hr) := by
  have heq : -μ • LinearMap.id - factorizableRotaBaxter μ hr =
      -(μ • LinearMap.id + factorizableRotaBaxter μ hr) := by
    ext a
    simp only [LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.add_apply,
      LinearMap.smul_apply, neg_smul]
    abel
  rw [heq, ← isSkewQuadraticRotaBaxter_sameForm_dual_iff]
  exact isSkewQuadraticRotaBaxter_factorizable μ hr

/-- If $r \in A \otimes_k A$ is factorizable with $P = \mu \tau(r)^\sharp \mathcal{I}^{-1}$, then
$-\mu \mathrm{id} - P$ also makes $(A, \cdot, -\mathfrak{B}_{\mathcal{I}}, -\mu \mathrm{id} - P)$
a skew-quadratic Rota-Baxter anti-Leibniz algebra of weight $\mu$. -/
theorem isSkewQuadraticRotaBaxter_neg_form_neg_id_sub_factorizableRotaBaxter (μ : k)
    {r : A ⊗[k] A} (hr : IsFactorizable r) :
    IsSkewQuadraticRotaBaxter μ (-factorizableForm hr)
      (-μ • LinearMap.id - factorizableRotaBaxter μ hr) := by
  have heq : -μ • LinearMap.id - factorizableRotaBaxter μ hr =
      -(μ • LinearMap.id + factorizableRotaBaxter μ hr) := by
    ext a
    simp only [LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.add_apply,
      LinearMap.smul_apply, neg_smul]
    abel
  rw [heq, ← isSkewQuadraticRotaBaxter_neg_dual_iff]
  exact isSkewQuadraticRotaBaxter_factorizable μ hr

end DualRotaBaxterCorollary

section BialgebraIsomorphismCorollary

private theorem isAntiLeibnizBialgebra_of_equiv {R B C : Type*} [CommRing R]
    [AntiLeibnizRing B] [AntiLeibnizAlgebra R B] [AntiLeibnizRing C] [AntiLeibnizAlgebra R C]
    (e : AntiLeibnizEquiv R B C) {ΔB : B →ₗ[R] B ⊗[R] B} {ΔC : C →ₗ[R] C ⊗[R] C}
    (hB : IsAntiLeibnizBialgebra ΔB)
    (hcomul : ∀ b : B,
      ΔC (e b) = TensorProduct.map e.toLinearEquiv.toLinearMap e.toLinearEquiv.toLinearMap (ΔB b)) :
    IsAntiLeibnizBialgebra ΔC := by
  let f : B →ₗ[R] C := e.toLinearEquiv.toLinearMap
  have hf_mul : ∀ x y : B, f (x * y) = f x * f y := e.map_mul'
  have hcomul' : ∀ b : B, ΔC (f b) = TensorProduct.map f f (ΔB b) := hcomul
  have hcomm : ∀ t : B ⊗[R] B,
      TensorProduct.comm R C C (TensorProduct.map f f t) =
        TensorProduct.map f f (TensorProduct.comm R B B t) := fun t ↦
    TensorProduct.inductionOn t (fun _ _ ↦ rfl) fun _ _ hx hy ↦ by
      simp only [map_add, hx, hy]
  have hlL : ∀ (x : B) (t : B ⊗[R] B),
      (leftMul R C (f x)).lTensor C (TensorProduct.map f f t) =
        TensorProduct.map f f ((leftMul R B x).lTensor B t) := fun x t ↦
    TensorProduct.inductionOn t
      (fun u v ↦ by
        simp only [TensorProduct.map_tmul, LinearMap.lTensor_tmul, leftMul_apply]
        change f u ⊗ₜ[R] (f x * f v) = f u ⊗ₜ[R] f (x * v)
        rw [hf_mul])
      fun _ _ hx hy ↦ by simp only [map_add, hx, hy]
  have hlR : ∀ (x : B) (t : B ⊗[R] B),
      (leftMul R C (f x)).rTensor C (TensorProduct.map f f t) =
        TensorProduct.map f f ((leftMul R B x).rTensor B t) := fun x t ↦
    TensorProduct.inductionOn t
      (fun u v ↦ by
        simp only [TensorProduct.map_tmul, LinearMap.rTensor_tmul, leftMul_apply]
        change (f x * f u) ⊗ₜ[R] f v = f (x * u) ⊗ₜ[R] f v
        rw [hf_mul])
      fun _ _ hx hy ↦ by simp only [map_add, hx, hy]
  have hrL : ∀ (x : B) (t : B ⊗[R] B),
      (rightMul R C (f x)).lTensor C (TensorProduct.map f f t) =
        TensorProduct.map f f ((rightMul R B x).lTensor B t) := fun x t ↦
    TensorProduct.inductionOn t
      (fun u v ↦ by
        simp only [TensorProduct.map_tmul, LinearMap.lTensor_tmul, rightMul_apply]
        change f u ⊗ₜ[R] (f v * f x) = f u ⊗ₜ[R] f (v * x)
        rw [hf_mul])
      fun _ _ hx hy ↦ by simp only [map_add, hx, hy]
  have hrR : ∀ (x : B) (t : B ⊗[R] B),
      (rightMul R C (f x)).rTensor C (TensorProduct.map f f t) =
        TensorProduct.map f f ((rightMul R B x).rTensor B t) := fun x t ↦
    TensorProduct.inductionOn t
      (fun u v ↦ by
        simp only [TensorProduct.map_tmul, LinearMap.rTensor_tmul, rightMul_apply]
        change (f u * f x) ⊗ₜ[R] f v = f (u * x) ⊗ₜ[R] f v
        rw [hf_mul])
      fun _ _ hx hy ↦ by simp only [map_add, hx, hy]
  have hrT : ∀ t : B ⊗[R] B,
      ΔC.rTensor C (TensorProduct.map f f t) =
        TensorProduct.map (TensorProduct.map f f) f (ΔB.rTensor B t) := fun t ↦
    TensorProduct.inductionOn t
      (fun u v ↦ by
        simp only [TensorProduct.map_tmul, LinearMap.rTensor_tmul]
        change ΔC (f u) ⊗ₜ[R] f v = TensorProduct.map (TensorProduct.map f f) f (ΔB u ⊗ₜ[R] v)
        rw [hcomul' u, TensorProduct.map_tmul])
      fun _ _ hx hy ↦ by simp only [map_add, hx, hy]
  have hlT : ∀ t : B ⊗[R] B,
      (TensorProduct.assoc R C C C).symm (ΔC.lTensor C (TensorProduct.map f f t)) =
        TensorProduct.map (TensorProduct.map f f) f
          ((TensorProduct.assoc R B B B).symm (ΔB.lTensor B t)) := fun t ↦
    TensorProduct.inductionOn t
      (fun u v ↦ by
        simp only [TensorProduct.map_tmul, LinearMap.lTensor_tmul]
        rw [hcomul' v]
        exact TensorProduct.inductionOn (ΔB v) (fun _ _ ↦ rfl) fun _ _ hx hy ↦ by
          simp only [map_add, TensorProduct.tmul_add, hx, hy])
      fun _ _ hx hy ↦ by simp only [map_add, hx, hy]
  have hcomm3 : ∀ w : (B ⊗[R] B) ⊗[R] B,
      (TensorProduct.comm R C C).rTensor C (TensorProduct.map (TensorProduct.map f f) f w) =
        TensorProduct.map (TensorProduct.map f f) f ((TensorProduct.comm R B B).rTensor B w) :=
    fun w ↦ TensorProduct.inductionOn w
      (fun uv z ↦ TensorProduct.inductionOn uv (fun _ _ ↦ rfl) fun _ _ hx hy ↦ by
        simp only [map_add, TensorProduct.add_tmul, hx, hy])
      fun _ _ hx hy ↦ by simp only [map_add, hx, hy]
  refine ⟨fun c ↦ ?_, fun c₁ c₂ ↦ ?_, fun c₁ c₂ ↦ ?_⟩
  · obtain ⟨b, rfl⟩ := e.surjective c
    change ΔC.rTensor C (ΔC (f b)) +
        (TensorProduct.assoc R C C C).symm (ΔC.lTensor C (ΔC (f b))) +
        (TensorProduct.comm R C C).rTensor C
          ((TensorProduct.assoc R C C C).symm (ΔC.lTensor C (ΔC (f b)))) = 0
    rw [hcomul' b, hrT, hlT, hcomm3, ← map_add, ← map_add]
    exact (congrArg (TensorProduct.map (TensorProduct.map f f) f) (hB.1 b)).trans (map_zero _)
  · obtain ⟨b₁, rfl⟩ := e.surjective c₁
    obtain ⟨b₂, rfl⟩ := e.surjective c₂
    change ΔC (f b₁ * f b₂) +
        ((rightMul R C (f b₂)).lTensor C - (rightMul R C (f b₂)).rTensor C +
          (leftMul R C (f b₂)).rTensor C) (ΔC (f b₁) - TensorProduct.comm R C C (ΔC (f b₁))) +
        ((leftMul R C (f b₁)).lTensor C + (leftMul R C (f b₁)).rTensor C) (ΔC (f b₂)) = 0
    rw [← hf_mul b₁ b₂, hcomul' (b₁ * b₂), hcomul' b₁, hcomul' b₂, hcomm, ← map_sub]
    simp only [LinearMap.add_apply, LinearMap.sub_apply, hrL, hrR, hlR, hlL]
    have hpull :
        TensorProduct.map f f (ΔB (b₁ * b₂)) +
          (TensorProduct.map f f
              ((rightMul R B b₂).lTensor B (ΔB b₁ - TensorProduct.comm R B B (ΔB b₁))) -
            TensorProduct.map f f
              ((rightMul R B b₂).rTensor B (ΔB b₁ - TensorProduct.comm R B B (ΔB b₁))) +
            TensorProduct.map f f
              ((leftMul R B b₂).rTensor B (ΔB b₁ - TensorProduct.comm R B B (ΔB b₁)))) +
          (TensorProduct.map f f ((leftMul R B b₁).lTensor B (ΔB b₂)) +
            TensorProduct.map f f ((leftMul R B b₁).rTensor B (ΔB b₂))) =
          TensorProduct.map f f (bialgExpr₁ ΔB b₁ b₂) := by
      change _ = TensorProduct.map f f
        (ΔB (b₁ * b₂) +
          ((rightMul R B b₂).lTensor B - (rightMul R B b₂).rTensor B +
            (leftMul R B b₂).rTensor B) (ΔB b₁ - TensorProduct.comm R B B (ΔB b₁)) +
          ((leftMul R B b₁).lTensor B + (leftMul R B b₁).rTensor B) (ΔB b₂))
      simp only [LinearMap.add_apply, LinearMap.sub_apply, map_add, map_sub]
      abel
    rw [hpull, hB.2.1 b₁ b₂, map_zero]
  · obtain ⟨b₁, rfl⟩ := e.surjective c₁
    obtain ⟨b₂, rfl⟩ := e.surjective c₂
    change (rightMul R C (f b₁)).rTensor C (ΔC (f b₂)) -
        TensorProduct.comm R C C ((rightMul R C (f b₂)).rTensor C (ΔC (f b₁))) = 0
    rw [hcomul' b₁, hcomul' b₂, hrR, hrR, hcomm, ← map_sub]
    exact (congrArg (TensorProduct.map f f) (hB.2.2 b₁ b₂)).trans (map_zero _)

variable {k A : Type*} [Field k] [AntiLeibnizRing A] [AntiLeibnizAlgebra k A]
  [FiniteDimensional k A]

private noncomputable def comulOfDualMul {V : Type*} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V]
    (m : Module.Dual k V →ₗ[k] Module.Dual k V →ₗ[k] Module.Dual k V) :
    V →ₗ[k] V ⊗[k] V :=
  TensorProduct.map (Module.evalEquiv k V).symm.toLinearMap
      (Module.evalEquiv k V).symm.toLinearMap ∘ₗ
    (TensorProduct.dualDistribEquiv k (Module.Dual k V) (Module.Dual k V)).symm.toLinearMap ∘ₗ
    Module.Dual.transpose (TensorProduct.lift m) ∘ₗ
    (Module.evalEquiv k V).toLinearMap

private theorem comulDualMul_comulOfDualMul {V : Type*} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V]
    (m : Module.Dual k V →ₗ[k] Module.Dual k V →ₗ[k] Module.Dual k V) :
    comulDualMul (comulOfDualMul m) = m := by
  ext ξ₁ ξ₂ v
  rw [comulDualMul_apply]
  let φ := Module.Dual.transpose (TensorProduct.lift m) (Module.evalEquiv k V v)
  have hgen : ∀ t : Module.Dual k (Module.Dual k V) ⊗[k] Module.Dual k (Module.Dual k V),
      dualPair2 ξ₁ ξ₂
        (TensorProduct.map (Module.evalEquiv k V).symm.toLinearMap
          (Module.evalEquiv k V).symm.toLinearMap t) =
        TensorProduct.dualDistribEquiv k (Module.Dual k V) (Module.Dual k V) t (ξ₁ ⊗ₜ[k] ξ₂) :=
    fun t ↦ TensorProduct.inductionOn t
      (fun F₁ F₂ ↦ by
        simp only [TensorProduct.map_tmul, LinearEquiv.coe_toLinearMap, dualPair2_tmul,
          TensorProduct.dualDistribEquiv_tmul_tmul]
        have h₁ : ξ₁ ((Module.evalEquiv k V).symm F₁) = F₁ ξ₁ :=
          Module.apply_evalEquiv_symm_apply (R := k) (M := V) ξ₁ F₁
        have h₂ : ξ₂ ((Module.evalEquiv k V).symm F₂) = F₂ ξ₂ :=
          Module.apply_evalEquiv_symm_apply (R := k) (M := V) ξ₂ F₂
        rw [h₁, h₂, mul_comm])
      fun _ _ hx hy ↦ by simp only [map_add, LinearMap.add_apply, hx, hy]
  change dualPair2 ξ₁ ξ₂
    (TensorProduct.map (Module.evalEquiv k V).symm.toLinearMap
      (Module.evalEquiv k V).symm.toLinearMap
      ((TensorProduct.dualDistribEquiv k (Module.Dual k V) (Module.Dual k V)).symm φ)) = _
  rw [hgen, LinearEquiv.apply_symm_apply]
  rfl

/-- Comultiplication $\Delta_{A^*} : (A^*, \cdot_r) \to_k (A^*, \cdot_r) \otimes_k (A^*, \cdot_r)$
dual to multiplication in $(A, \cdot)$, characterized by
$\langle \Delta_{A^*}(\xi), a_1 \otimes a_2 \rangle = \langle \xi, a_1 a_2 \rangle$. -/
noncomputable def coboundaryMulDualComul (r : A ⊗[k] A) :
    CoboundaryDual r →ₗ[k] CoboundaryDual r ⊗[k] CoboundaryDual r :=
  TensorProduct.map (BilAlg.ofVal (coboundaryDualMul r)).toLinearMap
      (BilAlg.ofVal (coboundaryDualMul r)).toLinearMap ∘ₗ
    (TensorProduct.dualDistribEquiv k A A).symm.toLinearMap ∘ₗ
    Module.Dual.transpose (TensorProduct.lift (mulBil k A)) ∘ₗ
    (BilAlg.toVal (coboundaryDualMul r)).toLinearMap

/-- Defining pairing identity $\langle \Delta_{A^*}(\xi), a_1 \otimes a_2 \rangle =
\langle \xi, a_1 a_2 \rangle$ for `coboundaryMulDualComul`. -/
theorem dualPair2_coboundaryMulDualComul (r : A ⊗[k] A) (ξ : CoboundaryDual r) (a₁ a₂ : A) :
    dualPair2 (Module.evalEquiv k A a₁ ∘ₗ (BilAlg.toVal (coboundaryDualMul r)).toLinearMap)
      (Module.evalEquiv k A a₂ ∘ₗ (BilAlg.toVal (coboundaryDualMul r)).toLinearMap)
      (coboundaryMulDualComul r ξ) = ξ (a₁ * a₂) := by
  let φ := Module.Dual.transpose (TensorProduct.lift (mulBil k A))
    (BilAlg.toVal (coboundaryDualMul r) ξ)
  have hgen : ∀ t : Module.Dual k A ⊗[k] Module.Dual k A,
      dualPair2 (Module.evalEquiv k A a₁ ∘ₗ (BilAlg.toVal (coboundaryDualMul r)).toLinearMap)
        (Module.evalEquiv k A a₂ ∘ₗ (BilAlg.toVal (coboundaryDualMul r)).toLinearMap)
        (TensorProduct.map (BilAlg.ofVal (coboundaryDualMul r)).toLinearMap
          (BilAlg.ofVal (coboundaryDualMul r)).toLinearMap t) =
        TensorProduct.dualDistribEquiv k A A t (a₁ ⊗ₜ[k] a₂) := fun t ↦
    TensorProduct.inductionOn t (fun f g ↦ by simp; ring) fun _ _ hx hy ↦ by
      simp only [map_add, LinearMap.add_apply]; rw [hx, hy]
  change dualPair2 _ _ (TensorProduct.map _ _ ((TensorProduct.dualDistribEquiv k A A).symm φ)) = _
  rw [hgen, LinearEquiv.apply_symm_apply]; rfl

/-- When $r$ is quasi-triangular on a finite-dimensional anti-Leibniz algebra $A$,
$(A^*, \cdot_r, \Delta_{A^*})$ is an anti-Leibniz bialgebra. -/
theorem isAntiLeibnizBialgebra_coboundaryMulDualComul {r : A ⊗[k] A}
    (hqt : IsQuasiTriangular r) :
    let _ : IsAntiLeibnizMul (coboundaryDualMul r) := hqt.isAntiLeibnizMul_coboundaryDualMul
    IsAntiLeibnizBialgebra (coboundaryMulDualComul r) := by
  intro _
  let hbi := hqt.isAntiLeibnizBialgebra
  let _ : IsAntiLeibnizMul (comulDualMul (coboundaryComul r)) := hbi.1.isAntiLeibnizMul
  let e : AntiLeibnizEquiv k (CoalgDual (coboundaryComul r)) (CoboundaryDual r) :=
    { toLinearEquiv :=
        (BilAlg.toVal (comulDualMul (coboundaryComul r))).trans
          (BilAlg.ofVal (coboundaryDualMul r))
      map_mul' := fun x y ↦ (BilAlg.toVal (coboundaryDualMul r)).injective <| by
        change comulDualMul (coboundaryComul r)
            (BilAlg.toVal (comulDualMul (coboundaryComul r)) x)
            (BilAlg.toVal (comulDualMul (coboundaryComul r)) y) =
          coboundaryDualMul r
            (BilAlg.toVal (comulDualMul (coboundaryComul r)) x)
            (BilAlg.toVal (comulDualMul (coboundaryComul r)) y)
        rw [coboundaryDualMul_eq_comulDualMul] }
  refine isAntiLeibnizBialgebra_of_equiv e (isAntiLeibnizBialgebra_dual hbi) fun x ↦ ?_
  refine sub_eq_zero.mp (eq_zero_of_dualPair2_zero_rb fun Ψ₁ Ψ₂ ↦ ?_)
  let F₁ : Module.Dual k (Module.Dual k A) :=
    Ψ₁ ∘ₗ (BilAlg.ofVal (coboundaryDualMul r)).toLinearMap
  let F₂ : Module.Dual k (Module.Dual k A) :=
    Ψ₂ ∘ₗ (BilAlg.ofVal (coboundaryDualMul r)).toLinearMap
  let a₁ := (Module.evalEquiv k A).symm F₁
  let a₂ := (Module.evalEquiv k A).symm F₂
  have hΨ₁ : Ψ₁ = Module.evalEquiv k A a₁ ∘ₗ (BilAlg.toVal (coboundaryDualMul r)).toLinearMap :=
    LinearMap.ext fun ξ ↦ by
      have h := LinearMap.congr_fun ((Module.evalEquiv k A).apply_symm_apply F₁)
        (BilAlg.toVal (coboundaryDualMul r) ξ)
      exact h.symm
  have hΨ₂ : Ψ₂ = Module.evalEquiv k A a₂ ∘ₗ (BilAlg.toVal (coboundaryDualMul r)).toLinearMap :=
    LinearMap.ext fun ξ ↦ by
      have h := LinearMap.congr_fun ((Module.evalEquiv k A).apply_symm_apply F₂)
        (BilAlg.toVal (coboundaryDualMul r) ξ)
      exact h.symm
  have hmap : ∀ t : CoalgDual (coboundaryComul r) ⊗[k] CoalgDual (coboundaryComul r),
      dualPair2 Ψ₁ Ψ₂ (TensorProduct.map e.toLinearEquiv.toLinearMap
        e.toLinearEquiv.toLinearMap t) =
        dualPair2 (Ψ₁ ∘ₗ e.toLinearEquiv.toLinearMap)
          (Ψ₂ ∘ₗ e.toLinearEquiv.toLinearMap) t := fun t ↦
    TensorProduct.inductionOn t (fun _ _ ↦ rfl) fun _ _ hx hy ↦ by
      simp only [map_add, hx, hy]
  rw [map_sub, sub_eq_zero, hmap, hΨ₁, hΨ₂, dualPair2_coboundaryMulDualComul]
  exact (dualPair2_mulDualComul (coboundaryComul r) x a₁ a₂).symm

omit [FiniteDimensional k A] in
/-- Anti-Leibniz algebra isomorphism $\mu^{-1} \mathcal{I} : (A^*, \cdot_r) \simeq (A, \cdot_P)$
for a factorizable tensor $r$ and $\mu \neq 0$, where $P = \mu \tau(r)^\sharp \mathcal{I}^{-1}$. -/
noncomputable def factorizableDerivedAlgebraEquiv {μ : k} (hμ : μ ≠ 0) {r : A ⊗[k] A}
    (hr : IsFactorizable r) :
    AntiLeibnizEquiv k (CoboundaryDual r)
      (RotaBaxterDerived μ (factorizableRotaBaxter μ hr)) :=
  let uμ : kˣ := Units.mk0 μ hμ
  { toLinearEquiv :=
      (BilAlg.toVal (coboundaryDualMul r)).trans
        (((rFactorEquiv hr).trans (DistribMulAction.toLinearEquiv k A uμ⁻¹)).trans
          (BilAlg.ofVal (rotaBaxterDerivedBil μ (factorizableRotaBaxter μ hr))))
    map_mul' := fun ξ₁ ξ₂ ↦ by
      let u₁ := BilAlg.toVal (coboundaryDualMul r) ξ₁
      let u₂ := BilAlg.toVal (coboundaryDualMul r) ξ₂
      let a₁ := rFactorEquiv hr u₁
      let a₂ := rFactorEquiv hr u₂
      apply (BilAlg.toVal (rotaBaxterDerivedBil μ (factorizableRotaBaxter μ hr))).injective
      change μ⁻¹ • rFactorEquiv hr (coboundaryDualMul r u₁ u₂) =
        rotaBaxterDerivedBil μ (factorizableRotaBaxter μ hr) (μ⁻¹ • a₁) (μ⁻¹ • a₂)
      rw [rFactorEquiv_apply]
      have hu₁ : u₁ = (rFactorEquiv hr).symm a₁ := ((rFactorEquiv hr).symm_apply_apply u₁).symm
      have hu₂ : u₂ = (rFactorEquiv hr).symm a₂ := ((rFactorEquiv hr).symm_apply_apply u₂).symm
      rw [hu₁, hu₂, rFactorMap_coboundaryDualMul_symm hr a₁ a₂,
        rotaBaxterDerivedBil_apply, factorizableRotaBaxter_apply, factorizableRotaBaxter_apply]
      simp only [map_smul, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul]
      have hμ1 : μ⁻¹ * (μ * μ⁻¹) = μ⁻¹ := by
        rw [mul_inv_cancel₀ hμ, mul_one]
      have hμ2 : μ * μ⁻¹ * μ⁻¹ = μ⁻¹ := by
        rw [mul_inv_cancel₀ hμ, one_mul]
      have hμ3 : μ * (μ⁻¹ * μ⁻¹) = μ⁻¹ := by
        rw [← mul_assoc, mul_inv_cancel₀ hμ, one_mul]
      rw [hμ1, hμ2, hμ3] }

omit [FiniteDimensional k A] in
/-- Evaluation of `factorizableDerivedAlgebraEquiv`. -/
@[simp, grind =] theorem factorizableDerivedAlgebraEquiv_apply {μ : k} (hμ : μ ≠ 0)
    {r : A ⊗[k] A} (hr : IsFactorizable r) (ξ : CoboundaryDual r) :
    BilAlg.toVal (rotaBaxterDerivedBil μ (factorizableRotaBaxter μ hr))
      (factorizableDerivedAlgebraEquiv hμ hr ξ) =
      μ⁻¹ • rFactorMap r (BilAlg.toVal (coboundaryDualMul r) ξ) := by
  change μ⁻¹ • rFactorEquiv hr (BilAlg.toVal (coboundaryDualMul r) ξ) = _
  rw [rFactorEquiv_apply]

omit [FiniteDimensional k A] in
/-- Dual multiplication $-\mu^{-1} \mathcal{I}^{-1}(\mathcal{I}(\xi_1) \mathcal{I}(\xi_2))$
defining the comultiplication $\Delta_{\mathcal{I}}$ on $(A, \cdot_P)$. -/
noncomputable def factorizableDerivedDualMul (μ : k) {r : A ⊗[k] A} (hr : IsFactorizable r) :
    Module.Dual k (RotaBaxterDerived μ (factorizableRotaBaxter μ hr)) →ₗ[k]
      Module.Dual k (RotaBaxterDerived μ (factorizableRotaBaxter μ hr)) →ₗ[k]
        Module.Dual k (RotaBaxterDerived μ (factorizableRotaBaxter μ hr)) :=
  let P := factorizableRotaBaxter μ hr
  let tv := (BilAlg.toVal (rotaBaxterDerivedBil μ P)).toLinearMap
  let ov := (BilAlg.ofVal (rotaBaxterDerivedBil μ P)).toLinearMap
  LinearMap.mk₂ k
    (fun ξ₁ ξ₂ ↦
      (-μ⁻¹ • (rFactorEquiv hr).symm
          (rFactorEquiv hr (ξ₁ ∘ₗ ov) * rFactorEquiv hr (ξ₂ ∘ₗ ov))) ∘ₗ
        tv)
    (fun ξ₁ ξ₂ η ↦ LinearMap.ext fun a ↦ by
      simp only [LinearMap.add_comp, map_add, add_mul, neg_smul, smul_add,
        LinearMap.comp_apply, LinearMap.add_apply])
    (fun c ξ₁ ξ₂ ↦ LinearMap.ext fun a ↦ by
      simp only [LinearMap.smul_comp, map_smul, smul_mul_assoc, LinearMap.comp_apply,
        LinearMap.smul_apply, smul_eq_mul]
      ring)
    (fun ξ₁ η₁ η₂ ↦ LinearMap.ext fun a ↦ by
      simp only [LinearMap.add_comp, map_add, mul_add, neg_smul, smul_add,
        LinearMap.comp_apply, LinearMap.add_apply])
    (fun c ξ₁ ξ₂ ↦ LinearMap.ext fun a ↦ by
      simp only [LinearMap.smul_comp, map_smul, mul_smul_comm, LinearMap.comp_apply,
        LinearMap.smul_apply, smul_eq_mul]
      ring)

/-- Comultiplication $\Delta_{\mathcal{I}}$ on the derived algebra
$A_P = \mathrm{RotaBaxterDerived}\;\mu\;P$ characterized by
$\Delta_{\mathcal{I}}^*(\xi_1 \otimes \xi_2) =
-\mu^{-1} \mathcal{I}^{-1}(\mathcal{I}(\xi_1) \mathcal{I}(\xi_2))$. -/
noncomputable def factorizableDerivedComul (μ : k) {r : A ⊗[k] A} (hr : IsFactorizable r) :
    RotaBaxterDerived μ (factorizableRotaBaxter μ hr) →ₗ[k]
      RotaBaxterDerived μ (factorizableRotaBaxter μ hr) ⊗[k]
        RotaBaxterDerived μ (factorizableRotaBaxter μ hr) :=
  comulOfDualMul (factorizableDerivedDualMul μ hr)

/-- Defining dual-multiplication formula for `factorizableDerivedComul`:
$\Delta_{\mathcal{I}}^*(\xi_1 \otimes \xi_2) =
-\mu^{-1} \mathcal{I}^{-1}(\mathcal{I}(\xi_1) \mathcal{I}(\xi_2))$. -/
@[simp, grind =] theorem comulDualMul_factorizableDerivedComul (μ : k) {r : A ⊗[k] A}
    (hr : IsFactorizable r)
    (ξ₁ ξ₂ : Module.Dual k (RotaBaxterDerived μ (factorizableRotaBaxter μ hr))) :
    comulDualMul (factorizableDerivedComul μ hr) ξ₁ ξ₂ =
      (-μ⁻¹ • (rFactorEquiv hr).symm
        (rFactorEquiv hr (ξ₁ ∘ₗ
            (BilAlg.ofVal (rotaBaxterDerivedBil μ (factorizableRotaBaxter μ hr))).toLinearMap) *
          rFactorEquiv hr (ξ₂ ∘ₗ
            (BilAlg.ofVal (rotaBaxterDerivedBil μ (factorizableRotaBaxter μ hr))).toLinearMap))) ∘ₗ
        (BilAlg.toVal (rotaBaxterDerivedBil μ (factorizableRotaBaxter μ hr))).toLinearMap := by
  rw [factorizableDerivedComul, comulDualMul_comulOfDualMul]
  simp [factorizableDerivedDualMul]

/-- `factorizableDerivedAlgebraEquiv` intertwines `coboundaryMulDualComul r` and
`factorizableDerivedComul μ hr`. -/
theorem map_comul_factorizableDerivedAlgebraEquiv {μ : k} (hμ : μ ≠ 0) {r : A ⊗[k] A}
    (hr : IsFactorizable r) (ξ : CoboundaryDual r) :
    let φ := (factorizableDerivedAlgebraEquiv hμ hr).toLinearEquiv.toLinearMap
    TensorProduct.map φ φ (coboundaryMulDualComul r ξ) =
      factorizableDerivedComul μ hr (factorizableDerivedAlgebraEquiv hμ hr ξ) := by
  intro φ
  let P := factorizableRotaBaxter μ hr
  let ov := (BilAlg.ofVal (rotaBaxterDerivedBil μ P)).toLinearMap
  refine sub_eq_zero.mp (eq_zero_of_dualPair2_zero_rb fun η₁ η₂ ↦ ?_)
  rw [map_sub, sub_eq_zero]
  have hmap : ∀ t : CoboundaryDual r ⊗[k] CoboundaryDual r,
      dualPair2 η₁ η₂ (TensorProduct.map φ φ t) = dualPair2 (η₁ ∘ₗ φ) (η₂ ∘ₗ φ) t := fun t ↦
    TensorProduct.inductionOn t (fun _ _ ↦ rfl) fun _ _ hx hy ↦ by
      simp only [map_add, hx, hy]
  have hpull : ∀ η : Module.Dual k (RotaBaxterDerived μ P),
      η ∘ₗ φ = Module.evalEquiv k A (-μ⁻¹ • rFactorEquiv hr (η ∘ₗ ov)) ∘ₗ
        (BilAlg.toVal (coboundaryDualMul r)).toLinearMap := fun η ↦
    LinearMap.ext fun ψ ↦ by
      have happ : φ ψ = ov (μ⁻¹ • rFactorMap r (BilAlg.toVal (coboundaryDualMul r) ψ)) := by
        apply (BilAlg.toVal (rotaBaxterDerivedBil μ P)).injective
        rw [show ov (μ⁻¹ • rFactorMap r (BilAlg.toVal (coboundaryDualMul r) ψ)) =
          BilAlg.ofVal (rotaBaxterDerivedBil μ P)
            (μ⁻¹ • rFactorMap r (BilAlg.toVal (coboundaryDualMul r) ψ)) from rfl,
          BilAlg.toVal_ofVal]
        exact factorizableDerivedAlgebraEquiv_apply hμ hr ψ
      rw [LinearMap.comp_apply, happ, ← LinearMap.comp_apply η ov, map_smul, smul_eq_mul,
        dual_rFactorMap_skew]
      simp only [rFactorEquiv_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        Module.evalEquiv_apply, neg_smul, map_neg, map_smul, LinearMap.neg_apply,
        LinearMap.smul_apply, Module.Dual.eval_apply, smul_eq_mul, mul_neg]
  rw [hmap, hpull η₁, hpull η₂, dualPair2_coboundaryMulDualComul]
  rw [← comulDualMul_apply, comulDualMul_factorizableDerivedComul]
  rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    factorizableDerivedAlgebraEquiv_apply hμ hr ξ]
  let b₁ := rFactorEquiv hr (η₁ ∘ₗ ov)
  let b₂ := rFactorEquiv hr (η₂ ∘ₗ ov)
  have hskew : (rFactorEquiv hr).symm (b₁ * b₂) (rFactorMap r (BilAlg.toVal _ ξ)) =
      -ξ (b₁ * b₂) := by
    have h := dual_rFactorMap_skew r (BilAlg.toVal (coboundaryDualMul r) ξ)
      ((rFactorEquiv hr).symm (b₁ * b₂))
    have hb : rFactorMap r ((rFactorEquiv hr).symm (b₁ * b₂)) = b₁ * b₂ := by
      rw [← rFactorEquiv_apply hr]
      exact (rFactorEquiv hr).apply_symm_apply (b₁ * b₂)
    rw [hb] at h
    exact h
  simp only [LinearMap.smul_apply, neg_smul, LinearMap.neg_apply, map_smul, smul_eq_mul]
  rw [show rFactorEquiv hr
      (η₁ ∘ₗ (BilAlg.ofVal (rotaBaxterDerivedBil μ (factorizableRotaBaxter μ hr))).toLinearMap) =
        b₁ from rfl,
    show rFactorEquiv hr
      (η₂ ∘ₗ (BilAlg.ofVal (rotaBaxterDerivedBil μ (factorizableRotaBaxter μ hr))).toLinearMap) =
        b₂ from rfl,
    hskew, neg_mul_neg, smul_mul_assoc, mul_smul_comm, map_smul, map_smul, smul_eq_mul,
    smul_eq_mul]
  ring

/-- For any factorizable tensor $r$ on a finite-dimensional anti-Leibniz algebra $A$ and any
$\mu \neq 0$, $(A, \cdot_P, \Delta_{\mathcal{I}})$ is an anti-Leibniz bialgebra. -/
theorem isAntiLeibnizBialgebra_factorizableDerivedComul {μ : k} (hμ : μ ≠ 0) {r : A ⊗[k] A}
    (hr : IsFactorizable r) :
    let _ : IsAntiLeibnizMul (rotaBaxterDerivedBil μ (factorizableRotaBaxter μ hr)) :=
      ((isSkewQuadraticRotaBaxter_iff μ _ _).mp
        (isSkewQuadraticRotaBaxter_factorizable μ hr)).2.2.2.1.isAntiLeibnizMul
    IsAntiLeibnizBialgebra (factorizableDerivedComul μ hr) := by
  intro _
  let _ : IsAntiLeibnizMul (coboundaryDualMul r) :=
    hr.isQuasiTriangular.isAntiLeibnizMul_coboundaryDualMul
  exact isAntiLeibnizBialgebra_of_equiv (factorizableDerivedAlgebraEquiv hμ hr)
    (isAntiLeibnizBialgebra_coboundaryMulDualComul hr.isQuasiTriangular)
    fun ξ ↦ (map_comul_factorizableDerivedAlgebraEquiv hμ hr ξ).symm

/-- Bundled anti-Leibniz bialgebra constructor on `CoboundaryDual r` for quasi-triangular $r$. -/
@[instance_reducible]
noncomputable def coboundaryDualAntiLeibnizBialgebra {r : A ⊗[k] A} (hqt : IsQuasiTriangular r) :
    let _ : IsAntiLeibnizMul (coboundaryDualMul r) := hqt.isAntiLeibnizMul_coboundaryDualMul
    AntiLeibnizBialgebra k (CoboundaryDual r) :=
  let _ : IsAntiLeibnizMul (coboundaryDualMul r) := hqt.isAntiLeibnizMul_coboundaryDualMul
  let hbi := isAntiLeibnizBialgebra_coboundaryMulDualComul hqt
  { comul := coboundaryMulDualComul r
    coalg_anti_leibniz := hbi.1
    bialg_compat₁ := hbi.2.1
    bialg_compat₂ := hbi.2.2 }

/-- Bundled anti-Leibniz bialgebra constructor on
`RotaBaxterDerived μ (factorizableRotaBaxter μ hr)` for $\mu \neq 0$ and factorizable $r$. -/
@[instance_reducible]
noncomputable def factorizableDerivedAntiLeibnizBialgebra {μ : k} (hμ : μ ≠ 0) {r : A ⊗[k] A}
    (hr : IsFactorizable r) :
    let _ : IsAntiLeibnizMul (rotaBaxterDerivedBil μ (factorizableRotaBaxter μ hr)) :=
      ((isSkewQuadraticRotaBaxter_iff μ _ _).mp
        (isSkewQuadraticRotaBaxter_factorizable μ hr)).2.2.2.1.isAntiLeibnizMul
    AntiLeibnizBialgebra k (RotaBaxterDerived μ (factorizableRotaBaxter μ hr)) :=
  let _ : IsAntiLeibnizMul (rotaBaxterDerivedBil μ (factorizableRotaBaxter μ hr)) :=
    ((isSkewQuadraticRotaBaxter_iff μ _ _).mp
      (isSkewQuadraticRotaBaxter_factorizable μ hr)).2.2.2.1.isAntiLeibnizMul
  let hbi := isAntiLeibnizBialgebra_factorizableDerivedComul hμ hr
  { comul := factorizableDerivedComul μ hr
    coalg_anti_leibniz := hbi.1
    bialg_compat₁ := hbi.2.1
    bialg_compat₂ := hbi.2.2 }

/-- Bundled anti-Leibniz bialgebra isomorphism
$\mu^{-1} \mathcal{I} : (A^*, \cdot_r, \Delta_{A^*}) \simeq (A, \cdot_P, \Delta_{\mathcal{I}})$
for a factorizable tensor $r$ and $\mu \neq 0$. -/
noncomputable def factorizableBialgebraEquiv {μ : k} (hμ : μ ≠ 0) {r : A ⊗[k] A}
    (hr : IsFactorizable r) :
    let _ : IsAntiLeibnizMul (coboundaryDualMul r) :=
      hr.isQuasiTriangular.isAntiLeibnizMul_coboundaryDualMul
    let _ : AntiLeibnizBialgebra k (CoboundaryDual r) :=
      coboundaryDualAntiLeibnizBialgebra hr.isQuasiTriangular
    let _ : IsAntiLeibnizMul (rotaBaxterDerivedBil μ (factorizableRotaBaxter μ hr)) :=
      ((isSkewQuadraticRotaBaxter_iff μ _ _).mp
        (isSkewQuadraticRotaBaxter_factorizable μ hr)).2.2.2.1.isAntiLeibnizMul
    let _ : AntiLeibnizBialgebra k (RotaBaxterDerived μ (factorizableRotaBaxter μ hr)) :=
      factorizableDerivedAntiLeibnizBialgebra hμ hr
    AntiLeibnizBialgebraEquiv k (CoboundaryDual r)
      (RotaBaxterDerived μ (factorizableRotaBaxter μ hr)) := by
  intro _ _ _ _
  exact
    { toAntiLeibnizEquiv := factorizableDerivedAlgebraEquiv hμ hr
      map_comul' := map_comul_factorizableDerivedAlgebraEquiv hμ hr }

end BialgebraIsomorphismCorollary

end Papers.arxiv_2412_20028
