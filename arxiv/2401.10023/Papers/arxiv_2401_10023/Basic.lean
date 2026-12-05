module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Arturo Niño, María Camila Ramírez, and Armando Reyes, "A first approach to the Burchnall-Chaundy
theory for quadratic algebras having PBW bases", arXiv:2401.10023 (v1),
https://arxiv.org/abs/2401.10023. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2401.10023/README.md. -/

public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Algebra.MonoidAlgebra.Grading
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Basis
public import Mathlib.Data.Matrix.Basic
public import TauCeti.Algebra.RingQuot
public import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Quotient

import Mathlib.LinearAlgebra.FreeAlgebra

/-!
# Quadratic Algebras $Q(a, b, c)$, Grading, PBW Bases, and Normal Forms

This module constructs the quadratic skew Ore algebra
$Q(a, b, c) := R\langle x, y \rangle / \langle yx - a x^2 - b xy - c y^2 \rangle$
over a commutative ring `R`, together with its universal property, companion matrix, total-degree
grading, PBW basis normal form, $y$-degree, and homogeneous bases.

## Main declarations

- `QuadraticSkewAlgebraRel.Rel`, `QuadraticSkewAlgebra`: presentation of $Q(a, b, c)$ as a
  quotient of `FreeAlgebra R (Fin 2)`.
- `QuadraticSkewAlgebra.x`, `QuadraticSkewAlgebra.y`, `QuadraticSkewAlgebra.y_mul_x`,
  `QuadraticSkewAlgebra.IsQuadPair`, `QuadraticSkewAlgebra.lift`,
  `QuadraticSkewAlgebra.algHom_ext`, `QuadraticSkewAlgebra.induction_on`: generators and universal
  property.
- `QuadraticSkewAlgebra.companionMatrix`: the $2 \times 2$ companion matrix
  $\begin{pmatrix} b & a \\ -c & 1 \end{pmatrix}$.
- `QuadraticSkewAlgebra.totalDegSubmodule`, `QuadraticSkewAlgebra.instGradedAlgebra`: total-degree
  grading $Q(a, b, c) = \bigoplus_{n \in \mathbb{N}} H_n$.
- `QuadraticSkewAlgebra.pbwMonomial`, `QuadraticSkewAlgebra.HasPBWBasis`,
  `QuadraticSkewAlgebra.pbwBasis`, `QuadraticSkewAlgebra.gamma`,
  `QuadraticSkewAlgebra.xAlgHom`, `QuadraticSkewAlgebra.yCoeff`, `QuadraticSkewAlgebra.yDeg`,
  `QuadraticSkewAlgebra.homogeneousBasis`: PBW basis coordinates, normal form over $R[x]$,
  $y$-degree, and homogeneous bases of $H_n$.

## Source correspondence

- Section 2: `QuadraticSkewAlgebra`, `y_mul_x`, `companionMatrix`,
  `HasPBWBasis`, `yCoeff`, `yDeg`, `totalDegSubmodule`.
- Section 3.1: `gamma` ($\gamma_{i, j}$), `totalDegSubmodule`,
  `homogeneousBasis`.
-/

public section

noncomputable section

open scoped DirectSum BigOperators
open Polynomial

namespace Papers.arxiv_2401_10023

namespace QuadraticSkewAlgebraRel

/-- Generating binary relation on `FreeAlgebra R (Fin 2)` encoding the quadratic relation
$y x = a x^2 + b x y + c y^2$, where index `0` represents $x$ and index `1` represents $y$. -/
inductive Rel (R : Type*) [CommRing R] (a b c : R) :
    FreeAlgebra R (Fin 2) → FreeAlgebra R (Fin 2) → Prop
  /-- The defining relation $y x = a x^2 + b x y + c y^2$. -/
  | quad :
      Rel R a b c
        (FreeAlgebra.ι R 1 * FreeAlgebra.ι R 0)
        (a • (FreeAlgebra.ι R 0 * FreeAlgebra.ι R 0) +
          b • (FreeAlgebra.ι R 0 * FreeAlgebra.ι R 1) +
          c • (FreeAlgebra.ι R 1 * FreeAlgebra.ι R 1))

end QuadraticSkewAlgebraRel

/-- The quadratic algebra
$Q(a, b, c) = R\langle x, y \rangle / \langle y x - a x^2 - b x y - c y^2 \rangle$
over a commutative ring `R`. -/
@[expose]
def QuadraticSkewAlgebra (R : Type*) [CommRing R] (a b c : R) : Type _ :=
  RingQuot (QuadraticSkewAlgebraRel.Rel R a b c)

namespace QuadraticSkewAlgebra

section Instances

variable (R : Type*) [CommRing R] (a b c : R)

instance instRing : Ring (QuadraticSkewAlgebra R a b c) :=
  inferInstanceAs (Ring (RingQuot (QuadraticSkewAlgebraRel.Rel R a b c)))

instance instInhabited : Inhabited (QuadraticSkewAlgebra R a b c) :=
  inferInstanceAs (Inhabited (RingQuot (QuadraticSkewAlgebraRel.Rel R a b c)))

instance (priority := 900) instSMul {S : Type*} [CommSemiring S] [Algebra S R] :
    SMul S (QuadraticSkewAlgebra R a b c) :=
  inferInstanceAs (SMul S (RingQuot (QuadraticSkewAlgebraRel.Rel R a b c)))

instance (priority := 900) instAlgebraTower {S : Type*} [CommSemiring S] [Algebra S R] :
    Algebra S (QuadraticSkewAlgebra R a b c) :=
  inferInstanceAs (Algebra S (RingQuot (QuadraticSkewAlgebraRel.Rel R a b c)))

instance instAlgebra : Algebra R (QuadraticSkewAlgebra R a b c) :=
  inferInstance

instance instIsScalarTower {S₁ S₂ : Type*} [CommSemiring S₁] [CommSemiring S₂]
    [SMul S₁ S₂] [Algebra S₁ R] [Algebra S₂ R] [IsScalarTower S₁ S₂ R] :
    IsScalarTower S₁ S₂ (QuadraticSkewAlgebra R a b c) :=
  inferInstanceAs (IsScalarTower S₁ S₂ (RingQuot (QuadraticSkewAlgebraRel.Rel R a b c)))

instance instSMulCommClass {S₁ S₂ : Type*} [CommSemiring S₁] [CommSemiring S₂]
    [Algebra S₁ R] [Algebra S₂ R] :
    SMulCommClass S₁ S₂ (QuadraticSkewAlgebra R a b c) :=
  inferInstanceAs (SMulCommClass S₁ S₂ (RingQuot (QuadraticSkewAlgebraRel.Rel R a b c)))

end Instances

section Generators

variable {R : Type*} [CommRing R] {a b c : R}

/-- Predicate characterizing pairs `(u, v)` in an `R`-algebra satisfying the quadratic relation
$v u = a u^2 + b u v + c v^2$. -/
@[expose]
def IsQuadPair {A : Type*} [Ring A] [Algebra R A] (a b c : R) (u v : A) : Prop :=
  v * u = a • u ^ 2 + b • (u * v) + c • v ^ 2

theorem isQuadPair_def {A : Type*} [Ring A] [Algebra R A] (a b c : R) (u v : A) :
    IsQuadPair (R := R) a b c u v = (v * u = a • u ^ 2 + b • (u * v) + c • v ^ 2) :=
  rfl

@[simp, grind =]
theorem isQuadPair_iff {A : Type*} [Ring A] [Algebra R A] (a b c : R) (u v : A) :
    IsQuadPair (R := R) a b c u v ↔ v * u = a • u ^ 2 + b • (u * v) + c • v ^ 2 :=
  Iff.rfl

variable (R a b c)

/-- The canonical quotient homomorphism from `FreeAlgebra R (Fin 2)` onto $Q(a, b, c)$. -/
abbrev mkQuot : FreeAlgebra R (Fin 2) →ₐ[R] QuadraticSkewAlgebra R a b c :=
  RingQuot.mkAlgHom R (QuadraticSkewAlgebraRel.Rel R a b c)

/-- The canonical generator $x \in Q(a, b, c)$. -/
@[expose]
def x : QuadraticSkewAlgebra R a b c :=
  mkQuot R a b c (FreeAlgebra.ι R 0)

theorem x_def :
    x R a b c = RingQuot.mkAlgHom R (QuadraticSkewAlgebraRel.Rel R a b c) (FreeAlgebra.ι R 0) :=
  rfl

/-- The canonical generator $y \in Q(a, b, c)$. -/
@[expose]
def y : QuadraticSkewAlgebra R a b c :=
  mkQuot R a b c (FreeAlgebra.ι R 1)

theorem y_def :
    y R a b c = RingQuot.mkAlgHom R (QuadraticSkewAlgebraRel.Rel R a b c) (FreeAlgebra.ι R 1) :=
  rfl

/-- The defining quadratic commutation relation $y x = a x^2 + b x y + c y^2$ in $Q(a, b, c)$. -/
theorem y_mul_x :
    y R a b c * x R a b c =
      a • x R a b c ^ 2 + b • (x R a b c * y R a b c) + c • y R a b c ^ 2 := by
  have h :
      mkQuot R a b c (FreeAlgebra.ι R 1 * FreeAlgebra.ι R 0) =
        mkQuot R a b c
          (a • (FreeAlgebra.ι R 0 * FreeAlgebra.ι R 0) +
            b • (FreeAlgebra.ι R 0 * FreeAlgebra.ι R 1) +
            c • (FreeAlgebra.ι R 1 * FreeAlgebra.ι R 1)) :=
    RingQuot.mkAlgHom_rel R QuadraticSkewAlgebraRel.Rel.quad
  simp only [map_mul, map_add, map_smul] at h
  change y R a b c * x R a b c =
    a • (x R a b c * x R a b c) + b • (x R a b c * y R a b c) + c • (y R a b c * y R a b c) at h
  simpa only [sq] using h

/-- The canonical generators `(x, y)` form a quadratic pair in $Q(a, b, c)$. -/
theorem isQuadPair_x_y :
    IsQuadPair (R := R) a b c (x R a b c) (y R a b c) :=
  y_mul_x R a b c

/-- The $2 \times 2$ companion matrix $\begin{pmatrix} b & a \\ -c & 1 \end{pmatrix}$ of
$Q(a, b, c)$. -/
@[expose]
def companionMatrix (a b c : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => b
    | 0, 1 => a
    | 1, 0 => -c
    | 1, 1 => 1

theorem companionMatrix_def (a b c : R) :
    companionMatrix R a b c =
      Matrix.of fun i j ↦ match i, j with
        | 0, 0 => b
        | 0, 1 => a
        | 1, 0 => -c
        | 1, 1 => 1 :=
  rfl

@[simp, grind =] theorem companionMatrix_zero_zero : companionMatrix R a b c 0 0 = b := rfl
@[simp, grind =] theorem companionMatrix_zero_one : companionMatrix R a b c 0 1 = a := rfl
@[simp, grind =] theorem companionMatrix_one_zero : companionMatrix R a b c 1 0 = -c := rfl
@[simp, grind =] theorem companionMatrix_one_one : companionMatrix R a b c 1 1 = 1 := rfl

section Universal

variable {R a b c} {A : Type*} [Ring A] [Algebra R A]

/-- Evaluating `FreeAlgebra.lift` on a quadratic pair respects `QuadraticSkewAlgebraRel.Rel`. -/
theorem lift_rel {u v : A} (h : IsQuadPair (R := R) a b c u v)
    (p q : FreeAlgebra R (Fin 2)) (hpq : QuadraticSkewAlgebraRel.Rel R a b c p q) :
    FreeAlgebra.lift R (fun i : Fin 2 ↦ match i with | 0 => u | 1 => v) p =
      FreeAlgebra.lift R (fun i : Fin 2 ↦ match i with | 0 => u | 1 => v) q := by
  rcases hpq
  simp only [map_mul, map_add, map_smul, FreeAlgebra.lift_ι_apply]
  rw [← sq, ← sq]
  exact h

variable (R a b c) in
/-- Universal property equivalence for `QuadraticSkewAlgebra R a b c`: `R`-algebra
homomorphisms out of $Q(a, b, c)$ into `A` correspond bijectively to pairs `(u, v)` satisfying
$v u = a u^2 + b u v + c v^2$. -/
@[expose]
def lift :
    { p : A × A // IsQuadPair (R := R) a b c p.1 p.2 } ≃
      (QuadraticSkewAlgebra R a b c →ₐ[R] A) where
  toFun p :=
    RingQuot.liftAlgHom R
      ⟨FreeAlgebra.lift R (fun i : Fin 2 ↦ match i with | 0 => p.1.1 | 1 => p.1.2),
        lift_rel p.2⟩
  invFun f :=
    ⟨(f (x R a b c), f (y R a b c)), by
      rw [isQuadPair_iff]
      have h := congrArg f (y_mul_x R a b c)
      simpa only [map_mul, map_add, map_smul, map_pow] using h⟩
  left_inv p := by
    ext
    · exact (RingQuot.liftAlgHom_mkAlgHom_apply (S := R) (s := QuadraticSkewAlgebraRel.Rel R a b c)
        (FreeAlgebra.lift R (fun i : Fin 2 ↦ match i with | 0 => p.1.1 | 1 => p.1.2))
        (lift_rel p.2) (FreeAlgebra.ι R 0)).trans (FreeAlgebra.lift_ι_apply _ 0)
    · exact (RingQuot.liftAlgHom_mkAlgHom_apply (S := R) (s := QuadraticSkewAlgebraRel.Rel R a b c)
        (FreeAlgebra.lift R (fun i : Fin 2 ↦ match i with | 0 => p.1.1 | 1 => p.1.2))
        (lift_rel p.2) (FreeAlgebra.ι R 1)).trans (FreeAlgebra.lift_ι_apply _ 1)
  right_inv f := by
    let f' : RingQuot (QuadraticSkewAlgebraRel.Rel R a b c) →ₐ[R] A := f
    have hrel : ∀ p q, QuadraticSkewAlgebraRel.Rel R a b c p q →
        FreeAlgebra.lift R
            (fun i : Fin 2 ↦ match i with | 0 => f (x R a b c) | 1 => f (y R a b c)) p =
          FreeAlgebra.lift R
            (fun i : Fin 2 ↦ match i with | 0 => f (x R a b c) | 1 => f (y R a b c)) q := by
      refine lift_rel ?_
      rw [isQuadPair_iff]
      have h := congrArg f (y_mul_x R a b c)
      simpa only [map_mul, map_add, map_smul, map_pow] using h
    change RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R _, hrel⟩ = f'
    apply RingQuot.ringQuot_ext'
    apply FreeAlgebra.hom_ext
    funext i
    fin_cases i
    · exact (RingQuot.liftAlgHom_mkAlgHom_apply (S := R) (s := QuadraticSkewAlgebraRel.Rel R a b c)
        _ hrel (FreeAlgebra.ι R 0)).trans ((FreeAlgebra.lift_ι_apply _ 0).trans rfl)
    · exact (RingQuot.liftAlgHom_mkAlgHom_apply (S := R) (s := QuadraticSkewAlgebraRel.Rel R a b c)
        _ hrel (FreeAlgebra.ι R 1)).trans ((FreeAlgebra.lift_ι_apply _ 1).trans rfl)

@[simp, grind =]
theorem lift_x (p : { p : A × A // IsQuadPair (R := R) a b c p.1 p.2 }) :
    lift R a b c p (x R a b c) = p.1.1 := by
  change (RingQuot.liftAlgHom R _) (RingQuot.mkAlgHom R _ (FreeAlgebra.ι R 0)) = p.1.1
  exact (RingQuot.liftAlgHom_mkAlgHom_apply (S := R) (s := QuadraticSkewAlgebraRel.Rel R a b c)
    (FreeAlgebra.lift R (fun i : Fin 2 ↦ match i with | 0 => p.1.1 | 1 => p.1.2))
    (lift_rel p.2) (FreeAlgebra.ι R 0)).trans (FreeAlgebra.lift_ι_apply _ 0)

@[simp, grind =]
theorem lift_y (p : { p : A × A // IsQuadPair (R := R) a b c p.1 p.2 }) :
    lift R a b c p (y R a b c) = p.1.2 := by
  change (RingQuot.liftAlgHom R _) (RingQuot.mkAlgHom R _ (FreeAlgebra.ι R 1)) = p.1.2
  exact (RingQuot.liftAlgHom_mkAlgHom_apply (S := R) (s := QuadraticSkewAlgebraRel.Rel R a b c)
    (FreeAlgebra.lift R (fun i : Fin 2 ↦ match i with | 0 => p.1.1 | 1 => p.1.2))
    (lift_rel p.2) (FreeAlgebra.ι R 1)).trans (FreeAlgebra.lift_ι_apply _ 1)

@[simp]
theorem lift_symm_apply (f : QuadraticSkewAlgebra R a b c →ₐ[R] A) :
    ((lift R a b c).symm f).1 = (f (x R a b c), f (y R a b c)) :=
  rfl

/-- Two `R`-algebra homomorphisms out of $Q(a, b, c)$ agree if they agree on `x` and `y`. -/
@[ext]
theorem algHom_ext {f g : QuadraticSkewAlgebra R a b c →ₐ[R] A}
    (hx : f (x R a b c) = g (x R a b c)) (hy : f (y R a b c) = g (y R a b c)) : f = g := by
  apply (lift R a b c).symm.injective
  ext <;> simp [hx, hy]

/-- Structural induction principle for elements of `QuadraticSkewAlgebra R a b c`. -/
@[elab_as_elim]
theorem induction_on {P : QuadraticSkewAlgebra R a b c → Prop}
    (z : QuadraticSkewAlgebra R a b c)
    (algebraMap_case : ∀ r : R, P (algebraMap R _ r))
    (x_case : P (x R a b c))
    (y_case : P (y R a b c))
    (add_case : ∀ u v, P u → P v → P (u + v))
    (mul_case : ∀ u v, P u → P v → P (u * v)) : P z := by
  obtain ⟨f, rfl⟩ := RingQuot.mkAlgHom_surjective R (QuadraticSkewAlgebraRel.Rel R a b c) z
  induction f using FreeAlgebra.induction with
  | grade0 r =>
    change P (mkQuot R a b c (algebraMap R _ r))
    rw [AlgHom.commutes]
    exact algebraMap_case r
  | grade1 i =>
    fin_cases i
    · exact x_case
    · exact y_case
  | mul u v hu hv =>
    change P (mkQuot R a b c (u * v))
    rw [map_mul]
    exact mul_case _ _ hu hv
  | add u v hu hv =>
    change P (mkQuot R a b c (u + v))
    rw [map_add]
    exact add_case _ _ hu hv

end Universal

end Generators

/-! ### Total-degree grading $Q(a, b, c) = \bigoplus_{n \in \mathbb{N}} H_n$ -/

section Grading

variable (R : Type*) [CommRing R]

private def freeWordDeg : Additive (FreeMonoid (Fin 2)) →+ ℕ where
  toFun w := (Additive.toMul w).toList.length
  map_zero' := rfl
  map_add' u v := by
    change ((Additive.toMul u) * (Additive.toMul v)).toList.length = _
    simp [FreeMonoid.toList_mul]

private def toAddMonoidAlg :
    FreeAlgebra R (Fin 2) →ₐ[R] AddMonoidAlgebra R (Additive (FreeMonoid (Fin 2))) :=
  FreeAlgebra.lift R (fun i ↦ AddMonoidAlgebra.single (Additive.ofMul (FreeMonoid.of i)) 1)

private def addMonoidToFreeHom :
    Multiplicative (Additive (FreeMonoid (Fin 2))) →* FreeAlgebra R (Fin 2) where
  toFun w := FreeMonoid.lift (FreeAlgebra.ι R) (Multiplicative.toAdd w).toMul
  map_one' := map_one _
  map_mul' u v := by
    change FreeMonoid.lift (FreeAlgebra.ι R) (Additive.toMul (u.toAdd + v.toAdd)) = _
    rw [toMul_add, map_mul]

private def ofAddMonoidAlg :
    AddMonoidAlgebra R (Additive (FreeMonoid (Fin 2))) →ₐ[R] FreeAlgebra R (Fin 2) :=
  AddMonoidAlgebra.lift R _ _ (addMonoidToFreeHom R)

private theorem ofAddMonoidAlg_single (w : FreeMonoid (Fin 2)) (r : R) :
    ofAddMonoidAlg R (AddMonoidAlgebra.single (Additive.ofMul w) r) =
      r • FreeMonoid.lift (FreeAlgebra.ι R) w := by
  change AddMonoidAlgebra.lift R _ _ (addMonoidToFreeHom R)
      (AddMonoidAlgebra.single (Additive.ofMul w) r) = _
  rw [AddMonoidAlgebra.lift_single, Algebra.smul_def]
  rfl

private theorem toAddMonoidAlg_ofList (l : List (Fin 2)) :
    toAddMonoidAlg R (ofAddMonoidAlg R
      (AddMonoidAlgebra.single (Additive.ofMul (FreeMonoid.ofList l)) 1)) =
      AddMonoidAlgebra.single (Additive.ofMul (FreeMonoid.ofList l)) 1 := by
  induction l with
  | nil =>
    rw [ofAddMonoidAlg_single, one_smul]
    change toAddMonoidAlg R (FreeMonoid.lift (FreeAlgebra.ι R) 1) = 1
    simp
  | cons a t ih =>
    have hcons : FreeMonoid.ofList (a :: t) = FreeMonoid.of a * FreeMonoid.ofList t := rfl
    rw [ofAddMonoidAlg_single, one_smul, hcons, map_mul, FreeMonoid.lift_eval_of, map_mul]
    rw [← one_smul R (FreeMonoid.lift (FreeAlgebra.ι R) (FreeMonoid.ofList t)),
      ← ofAddMonoidAlg_single, ih, toAddMonoidAlg, FreeAlgebra.lift_ι_apply,
      AddMonoidAlgebra.single_mul_single, one_mul, ← ofMul_mul]

private theorem toAddMonoidAlg_comp_ofAddMonoidAlg :
    (toAddMonoidAlg R).comp (ofAddMonoidAlg R) =
      AlgHom.id R (AddMonoidAlgebra R (Additive (FreeMonoid (Fin 2)))) := by
  apply AlgHom.toRingHom_injective
  apply AddMonoidAlgebra.ringHom_ext
  · intro r
    simp only [RingHom.coe_coe, AlgHom.id_apply]
    change toAddMonoidAlg R (ofAddMonoidAlg R (AddMonoidAlgebra.single 0 r)) =
      AddMonoidAlgebra.single 0 r
    have h0 : (0 : Additive (FreeMonoid (Fin 2))) = Additive.ofMul 1 := rfl
    rw [h0, ofAddMonoidAlg_single, map_one, Algebra.smul_def, mul_one, AlgHom.commutes]
    rfl
  · intro w
    exact toAddMonoidAlg_ofList R (Additive.toMul w).toList

private theorem ofAddMonoidAlg_comp_toAddMonoidAlg :
    (ofAddMonoidAlg R).comp (toAddMonoidAlg R) = AlgHom.id R (FreeAlgebra R (Fin 2)) := by
  apply FreeAlgebra.hom_ext
  funext i
  change ofAddMonoidAlg R (toAddMonoidAlg R (FreeAlgebra.ι R i)) = FreeAlgebra.ι R i
  simp [toAddMonoidAlg, ofAddMonoidAlg_single]

private theorem ofAddMonoidAlg_surjective : Function.Surjective (ofAddMonoidAlg R) :=
  fun x ↦ ⟨toAddMonoidAlg R x, by
    simpa only [AlgHom.comp_apply, AlgHom.id_apply] using
      DFunLike.congr_fun (ofAddMonoidAlg_comp_toAddMonoidAlg R) x⟩

private theorem ofAddMonoidAlg_injective : Function.Injective (ofAddMonoidAlg R) := by
  intro x y h
  have := congrArg (toAddMonoidAlg R) h
  rw [← AlgHom.comp_apply, ← AlgHom.comp_apply, toAddMonoidAlg_comp_ofAddMonoidAlg] at this
  exact this

private def freeGrade (n : ℕ) : Submodule R (FreeAlgebra R (Fin 2)) :=
  (AddMonoidAlgebra.gradeBy R freeWordDeg n).map (ofAddMonoidAlg R).toLinearMap

private instance freeGrade_gradedMonoid : SetLike.GradedMonoid (freeGrade R) where
  one_mem := ⟨1, SetLike.GradedOne.one_mem, (ofAddMonoidAlg R).map_one⟩
  mul_mem := by
    rintro i j _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨x * y, SetLike.GradedMul.mul_mem hx hy, (ofAddMonoidAlg R).map_mul _ _⟩

private instance freeGrade_gradedAlgebra : GradedAlgebra (freeGrade R) := by
  refine DirectSum.IsInternal.gradedAlgebra ?_
  refine TauCeti.GradedAlgebra.isInternal_map _ (ofAddMonoidAlg R)
    (ofAddMonoidAlg_surjective R) ?_
  refine fun i z hz ↦ ?_
  have hz0 : z = 0 := ofAddMonoidAlg_injective R (by
    rw [map_zero]
    exact hz)
  subst hz0
  change (DirectSum.decompose (AddMonoidAlgebra.gradeBy R freeWordDeg) 0 i :
      AddMonoidAlgebra R (Additive (FreeMonoid (Fin 2)))) ∈ RingHom.ker (ofAddMonoidAlg R)
  rw [DirectSum.decompose_zero, DirectSum.zero_apply, ZeroMemClass.coe_zero]
  exact Ideal.zero_mem _

private theorem freeAlgebra_ι_mem_freeGrade_one (i : Fin 2) :
    FreeAlgebra.ι R i ∈ freeGrade R 1 := by
  refine ⟨AddMonoidAlgebra.single (Additive.ofMul (FreeMonoid.of i)) 1, ?_, ?_⟩
  · exact AddMonoidAlgebra.single_mem_gradeBy freeWordDeg _ _
  · simp [ofAddMonoidAlg_single]

private theorem freeRel_isHomogeneous (a b c : R) {p q : FreeAlgebra R (Fin 2)}
    (hpq : QuadraticSkewAlgebraRel.Rel R a b c p q) :
    SetLike.IsHomogeneousElem (freeGrade R) (p - q) := by
  rcases hpq
  refine ⟨2, ?_⟩
  have hι : ∀ i : Fin 2, FreeAlgebra.ι R i ∈ freeGrade R 1 := freeAlgebra_ι_mem_freeGrade_one R
  have h10 : FreeAlgebra.ι R 1 * FreeAlgebra.ι R 0 ∈ freeGrade R 2 :=
    SetLike.GradedMul.mul_mem (hι 1) (hι 0)
  have h00 : FreeAlgebra.ι R 0 * FreeAlgebra.ι R 0 ∈ freeGrade R 2 :=
    SetLike.GradedMul.mul_mem (hι 0) (hι 0)
  have h01 : FreeAlgebra.ι R 0 * FreeAlgebra.ι R 1 ∈ freeGrade R 2 :=
    SetLike.GradedMul.mul_mem (hι 0) (hι 1)
  have h11 : FreeAlgebra.ι R 1 * FreeAlgebra.ι R 1 ∈ freeGrade R 2 :=
    SetLike.GradedMul.mul_mem (hι 1) (hι 1)
  exact Submodule.sub_mem _ h10
    (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ a h00)
      (Submodule.smul_mem _ b h01)) (Submodule.smul_mem _ c h11))

/-- The $n$-th total-degree homogeneous component $H_n \subseteq Q(a, b, c)$. -/
def totalDegSubmodule (a b c : R) (n : ℕ) : Submodule R (QuadraticSkewAlgebra R a b c) :=
  (freeGrade R n).map (mkQuot R a b c).toLinearMap

/-- The total-degree submodules $H_n$ decompose $Q(a, b, c)$ as an internal direct sum. -/
theorem totalDegSubmodule_isInternal (a b c : R) :
    DirectSum.IsInternal (totalDegSubmodule R a b c) := by
  let f := mkQuot R a b c
  have hker : (RingHom.ker f).IsHomogeneous (freeGrade R) :=
    RingQuot.isHomogeneous_ker_mkAlgHom (freeGrade R) (QuadraticSkewAlgebraRel.Rel R a b c)
      (fun _ _ h ↦ freeRel_isHomogeneous R a b c h)
  exact TauCeti.GradedAlgebra.isInternal_map (freeGrade R) f
    (RingQuot.mkAlgHom_surjective R (QuadraticSkewAlgebraRel.Rel R a b c)) hker

instance instGradedMonoid (a b c : R) :
    SetLike.GradedMonoid (totalDegSubmodule R a b c) where
  one_mem := ⟨1, SetLike.GradedOne.one_mem, (mkQuot R a b c).map_one⟩
  mul_mem := by
    rintro i j _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨x * y, SetLike.GradedMul.mul_mem hx hy, (mkQuot R a b c).map_mul _ _⟩

instance instGradedAlgebra (a b c : R) : GradedAlgebra (totalDegSubmodule R a b c) :=
  DirectSum.IsInternal.gradedAlgebra (totalDegSubmodule_isInternal R a b c)

variable {R} (a b c : R)

/-- The generator $x$ lies in the degree-$1$ homogeneous component $H_1$. -/
theorem x_mem_totalDegSubmodule_one :
    x R a b c ∈ totalDegSubmodule R a b c 1 :=
  ⟨FreeAlgebra.ι R 0, freeAlgebra_ι_mem_freeGrade_one R 0, rfl⟩

/-- The generator $y$ lies in the degree-$1$ homogeneous component $H_1$. -/
theorem y_mem_totalDegSubmodule_one :
    y R a b c ∈ totalDegSubmodule R a b c 1 :=
  ⟨FreeAlgebra.ι R 1, freeAlgebra_ι_mem_freeGrade_one R 1, rfl⟩

/-- The PBW monomial $x^m y^n$ lies in the homogeneous component $H_{m + n}$. -/
theorem x_pow_mul_y_pow_mem_totalDegSubmodule (m n : ℕ) :
    x R a b c ^ m * y R a b c ^ n ∈ totalDegSubmodule R a b c (m + n) := by
  have hxm : x R a b c ^ m ∈ totalDegSubmodule R a b c m := by
    simpa using SetLike.pow_mem_graded m (x_mem_totalDegSubmodule_one a b c)
  have hyn : y R a b c ^ n ∈ totalDegSubmodule R a b c n := by
    simpa using SetLike.pow_mem_graded n (y_mem_totalDegSubmodule_one a b c)
  exact SetLike.GradedMul.mul_mem hxm hyn

/-- Product closure $H_m \cdot H_n \subseteq H_{m + n}$. -/
theorem totalDegSubmodule_mul_mem {m n : ℕ} {p q : QuadraticSkewAlgebra R a b c}
    (hp : p ∈ totalDegSubmodule R a b c m) (hq : q ∈ totalDegSubmodule R a b c n) :
    p * q ∈ totalDegSubmodule R a b c (m + n) :=
  SetLike.GradedMul.mul_mem hp hq

end Grading

/-! ### PBW basis, normal form over $R[x]$, and $y$-degree -/

section PBWBasis

variable (R : Type*) [CommRing R] (a b c : R)

/-- The PBW monomial $x^m y^n \in Q(a, b, c)$ indexed by `p = (m, n) : ℕ × ℕ`. -/
@[expose]
def pbwMonomial (p : ℕ × ℕ) : QuadraticSkewAlgebra R a b c :=
  x R a b c ^ p.1 * y R a b c ^ p.2

@[simp, grind =]
theorem pbwMonomial_apply (m n : ℕ) :
    pbwMonomial R a b c (m, n) = x R a b c ^ m * y R a b c ^ n :=
  rfl

/-- Property that the ordered monomials $\{x^m y^n \mid m, n \in \mathbb{N}\}$ form an
`R`-module basis (PBW basis) of $Q(a, b, c)$. -/
@[expose]
def HasPBWBasis : Prop :=
  LinearIndependent R (pbwMonomial R a b c) ∧
    Submodule.span R (Set.range (pbwMonomial R a b c)) = ⊤

theorem hasPBWBasis_def :
    HasPBWBasis R a b c =
      (LinearIndependent R (pbwMonomial R a b c) ∧
        Submodule.span R (Set.range (pbwMonomial R a b c)) = ⊤) :=
  rfl

@[simp, grind =]
theorem hasPBWBasis_iff :
    HasPBWBasis R a b c ↔
      LinearIndependent R (pbwMonomial R a b c) ∧
        Submodule.span R (Set.range (pbwMonomial R a b c)) = ⊤ :=
  Iff.rfl

variable {R a b c}

/-- The PBW `R`-basis `{x^m * y^n}` of `QuadraticSkewAlgebra R a b c`, constructed from a proof
of `HasPBWBasis R a b c`. -/
def pbwBasis (hpbw : HasPBWBasis R a b c) :
    Module.Basis (ℕ × ℕ) R (QuadraticSkewAlgebra R a b c) :=
  Module.Basis.mk hpbw.1 (le_of_eq hpbw.2.symm)

@[simp, grind =]
theorem pbwBasis_apply (hpbw : HasPBWBasis R a b c) (m n : ℕ) :
    pbwBasis hpbw (m, n) = x R a b c ^ m * y R a b c ^ n := by
  simp [pbwBasis]

theorem repr_sum_eq (hpbw : HasPBWBasis R a b c) (q : QuadraticSkewAlgebra R a b c) :
    ∑ mn ∈ ((pbwBasis hpbw).repr q).support,
      ((pbwBasis hpbw).repr q mn) • pbwBasis hpbw mn = q := by
  have hlin := (pbwBasis hpbw).linearCombination_repr q
  rwa [Finsupp.linearCombination_apply, Finsupp.sum] at hlin

/-- The PBW coordinate extraction map $\gamma_{i, j} : Q(a, b, c) \to R$ returning the
coefficient of $x^i y^j$ in the PBW basis expansion. -/
def gamma (hpbw : HasPBWBasis R a b c) (i j : ℕ) :
    QuadraticSkewAlgebra R a b c →ₗ[R] R :=
  (pbwBasis hpbw).coord (i, j)

theorem gamma_apply (hpbw : HasPBWBasis R a b c) (i j : ℕ) (q : QuadraticSkewAlgebra R a b c) :
    gamma hpbw i j q = (pbwBasis hpbw).repr q (i, j) := by
  rw [gamma, Module.Basis.coord_apply]

@[simp, grind =]
theorem gamma_pbwMonomial (hpbw : HasPBWBasis R a b c) (i j m n : ℕ) :
    gamma hpbw i j (x R a b c ^ m * y R a b c ^ n) =
      if i = m ∧ j = n then 1 else 0 := by
  rw [gamma, ← pbwBasis_apply hpbw m n, Module.Basis.coord_apply, Module.Basis.repr_self,
    Finsupp.single_apply]
  congr 1
  simp [Prod.ext_iff, eq_comm]

theorem eq_iff_gamma_eq (hpbw : HasPBWBasis R a b c) (p q : QuadraticSkewAlgebra R a b c) :
    p = q ↔ ∀ i j, gamma hpbw i j p = gamma hpbw i j q := by
  constructor
  · rintro rfl _ _; rfl
  · intro h
    apply (pbwBasis hpbw).ext_elem
    rintro ⟨i, j⟩
    exact h i j

variable (R a b c) in
/-- Canonical algebra embedding $R[x] \to Q(a, b, c)$ sending the polynomial indeterminate
to $x$. -/
def xAlgHom : R[X] →ₐ[R] QuadraticSkewAlgebra R a b c :=
  Polynomial.aeval (x R a b c)

@[simp, grind =]
theorem xAlgHom_X : xAlgHom R a b c Polynomial.X = x R a b c :=
  Polynomial.aeval_X _

@[simp, grind =]
theorem xAlgHom_C (r : R) : xAlgHom R a b c (Polynomial.C r) = algebraMap R _ r :=
  Polynomial.aeval_C _ _

@[simp, grind =]
theorem xAlgHom_X_pow (m : ℕ) : xAlgHom R a b c (Polynomial.X ^ m) = x R a b c ^ m := by
  simp [map_pow]

/-- Left normal-form coefficient $\pi_j : Q(a, b, c) \to R[x]$ returning the $R[x]$-coefficient
of $y^j$ in $q = \sum_j \pi_j(q)(x) y^j$. -/
def yCoeff (hpbw : HasPBWBasis R a b c) (j : ℕ) :
    QuadraticSkewAlgebra R a b c →ₗ[R] R[X] :=
  (pbwBasis hpbw).constr R fun mn ↦ if mn.2 = j then Polynomial.X ^ mn.1 else 0

@[simp, grind =]
theorem yCoeff_pbwMonomial (hpbw : HasPBWBasis R a b c) (j m n : ℕ) :
    yCoeff hpbw j (x R a b c ^ m * y R a b c ^ n) =
      if n = j then Polynomial.X ^ m else 0 := by
  rw [yCoeff, ← pbwBasis_apply hpbw m n, Module.Basis.constr_basis]

theorem yCoeff_xAlgHom_mul_y_pow (hpbw : HasPBWBasis R a b c) (j n : ℕ) (p : R[X]) :
    yCoeff hpbw j (xAlgHom R a b c p * y R a b c ^ n) = if n = j then p else 0 := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ hp₁ hp₂ =>
    rw [map_add, add_mul, map_add, hp₁, hp₂]
    split_ifs <;> simp
  | monomial m r =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul (xAlgHom R a b c), xAlgHom_C, xAlgHom_X_pow,
      ← Algebra.smul_def, smul_mul_assoc, map_smul, yCoeff_pbwMonomial]
    split_ifs with h
    · rw [Polynomial.C_mul_X_pow_eq_monomial, Algebra.smul_def, Polynomial.algebraMap_eq,
        Polynomial.C_mul_X_pow_eq_monomial]
    · simp

theorem yCoeff_xAlgHom (hpbw : HasPBWBasis R a b c) (j : ℕ) (p : R[X]) :
    yCoeff hpbw j (xAlgHom R a b c p) = if j = 0 then p else 0 := by
  simpa [eq_comm] using yCoeff_xAlgHom_mul_y_pow hpbw j 0 p

/-- Left multiplication by elements of $R[x]$ multiplies every $y$-coefficient on the left. -/
theorem yCoeff_xAlgHom_mul (hpbw : HasPBWBasis R a b c) (j : ℕ) (p : R[X])
    (q : QuadraticSkewAlgebra R a b c) :
    yCoeff hpbw j (xAlgHom R a b c p * q) = p * yCoeff hpbw j q := by
  conv_lhs => rw [← repr_sum_eq hpbw q]
  conv_rhs => rw [← repr_sum_eq hpbw q]
  rw [Finset.mul_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ⟨m, n⟩ _ ↦ ?_
  rw [pbwBasis_apply, mul_smul_comm, map_smul, map_smul, ← mul_assoc,
    ← xAlgHom_X_pow (R := R) (a := a) (b := b) (c := c), ← map_mul (xAlgHom R a b c),
    yCoeff_xAlgHom_mul_y_pow, xAlgHom_X_pow, yCoeff_pbwMonomial]
  split_ifs <;> simp

/-- Under a PBW basis, the embedding `xAlgHom : R[X] →ₐ[R] Q(a, b, c)` is injective. -/
theorem xAlgHom_injective (hpbw : HasPBWBasis R a b c) :
    Function.Injective (xAlgHom R a b c) := by
  intro p q h
  have h0 := congrArg (yCoeff hpbw 0) h
  have hp : xAlgHom R a b c p = xAlgHom R a b c p * y R a b c ^ 0 := by simp
  have hq : xAlgHom R a b c q = xAlgHom R a b c q * y R a b c ^ 0 := by simp
  rw [hp, hq, yCoeff_xAlgHom_mul_y_pow, yCoeff_xAlgHom_mul_y_pow] at h0
  simpa using h0

theorem coeff_yCoeff (hpbw : HasPBWBasis R a b c) (i j : ℕ) (q : QuadraticSkewAlgebra R a b c) :
    (yCoeff hpbw j q).coeff i = gamma hpbw i j q := by
  conv_lhs => rw [← repr_sum_eq hpbw q]
  conv_rhs => rw [← repr_sum_eq hpbw q]
  rw [map_sum, ← Polynomial.lcoeff_apply, map_sum, map_sum (gamma hpbw i j)]
  refine Finset.sum_congr rfl fun ⟨m, n⟩ _ ↦ ?_
  rw [pbwBasis_apply, map_smul, map_smul, Polynomial.lcoeff_apply, yCoeff_pbwMonomial, map_smul,
    gamma_pbwMonomial]
  by_cases hnj : n = j
  · subst hnj
    by_cases him : i = m
    · subst him; simp
    · simp [him]
  · simp [hnj, Ne.symm hnj]

/-- The finite set of $y$-exponents appearing in the normal form of `q`. -/
def ySupport (hpbw : HasPBWBasis R a b c) (q : QuadraticSkewAlgebra R a b c) : Finset ℕ :=
  ((pbwBasis hpbw).repr q).support.image Prod.snd

theorem yCoeff_eq_zero_of_notMem_ySupport (hpbw : HasPBWBasis R a b c)
    {q : QuadraticSkewAlgebra R a b c} {j : ℕ} (hj : j ∉ ySupport hpbw q) :
    yCoeff hpbw j q = 0 := by
  ext i
  rw [coeff_yCoeff, Polynomial.coeff_zero, gamma, Module.Basis.coord_apply]
  by_contra hne
  have hmem : (i, j) ∈ ((pbwBasis hpbw).repr q).support := Finsupp.mem_support_iff.mpr hne
  exact hj (Finset.mem_image.mpr ⟨(i, j), hmem, rfl⟩)

theorem sum_xAlgHom_yCoeff_ySupport (hpbw : HasPBWBasis R a b c)
    (q : QuadraticSkewAlgebra R a b c) :
    ∑ j ∈ ySupport hpbw q, xAlgHom R a b c (yCoeff hpbw j q) * y R a b c ^ j = q := by
  classical
  have hfib :
      ∑ mn ∈ ((pbwBasis hpbw).repr q).support,
        ((pbwBasis hpbw).repr q mn) • pbwBasis hpbw mn =
      ∑ j ∈ ((pbwBasis hpbw).repr q).support.image Prod.snd,
        ∑ mn ∈ ((pbwBasis hpbw).repr q).support with mn.2 = j,
          ((pbwBasis hpbw).repr q mn) • pbwBasis hpbw mn := by
    rw [Finset.sum_fiberwise_of_maps_to (fun _ hx ↦ Finset.mem_image_of_mem _ hx)]
  have hmain :
      ∑ j ∈ ySupport hpbw q, xAlgHom R a b c (yCoeff hpbw j q) * y R a b c ^ j =
      ∑ j ∈ ((pbwBasis hpbw).repr q).support.image Prod.snd,
        ∑ mn ∈ ((pbwBasis hpbw).repr q).support with mn.2 = j,
          ((pbwBasis hpbw).repr q mn) • pbwBasis hpbw mn := by
    rw [ySupport]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hyc :
        yCoeff hpbw j q =
          ∑ mn ∈ ((pbwBasis hpbw).repr q).support with mn.2 = j,
            Polynomial.C ((pbwBasis hpbw).repr q mn) * Polynomial.X ^ mn.1 := by
      ext i
      rw [coeff_yCoeff, gamma, Module.Basis.coord_apply, ← Polynomial.lcoeff_apply, map_sum]
      simp_rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        mul_ite, mul_one, mul_zero]
      by_cases hmem : (i, j) ∈ ((pbwBasis hpbw).repr q).support
      · rw [Finset.sum_eq_single (i, j)]
        · simp
        · rintro ⟨m, n⟩ hmn hne
          simp only [Finset.mem_filter] at hmn
          have hm : m ≠ i := fun hm_eq ↦ hne (Prod.ext hm_eq hmn.2)
          simp [hm.symm]
        · intro hnot
          exfalso
          exact hnot (Finset.mem_filter.mpr ⟨hmem, rfl⟩)
      · have hz : (pbwBasis hpbw).repr q (i, j) = 0 :=
          Finsupp.notMem_support_iff.mp hmem
        rw [hz]
        symm
        refine Finset.sum_eq_zero fun ⟨m, n⟩ hmn ↦ ?_
        simp only [Finset.mem_filter] at hmn
        have hm : i ≠ m := fun hm_eq ↦ hmem (by subst hm_eq; rw [← hmn.2]; exact hmn.1)
        simp [hm]
    rw [hyc, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun mn hmn ↦ ?_
    simp only [Finset.mem_filter] at hmn
    rw [map_mul, xAlgHom_C, xAlgHom_X_pow, ← Algebra.smul_def, smul_mul_assoc,
      ← hmn.2, pbwBasis_apply]
  exact hmain.trans (hfib.symm.trans (repr_sum_eq hpbw q))

theorem sum_range_xAlgHom_yCoeff_eq (hpbw : HasPBWBasis R a b c)
    {q : QuadraticSkewAlgebra R a b c} {N : ℕ}
    (hN : ∀ j, N < j → yCoeff hpbw j q = 0) :
    ∑ j ∈ Finset.range (N + 1), xAlgHom R a b c (yCoeff hpbw j q) * y R a b c ^ j = q := by
  classical
  have h1 :
      ∑ j ∈ Finset.range (N + 1), xAlgHom R a b c (yCoeff hpbw j q) * y R a b c ^ j =
      ∑ j ∈ Finset.range (N + 1) ∪ ySupport hpbw q,
        xAlgHom R a b c (yCoeff hpbw j q) * y R a b c ^ j := by
    refine Finset.sum_subset Finset.subset_union_left ?_
    intro j _ hjnot
    have hlt : N < j := by
      rw [Finset.mem_range] at hjnot
      omega
    rw [hN j hlt, map_zero, zero_mul]
  have h2 :
      ∑ j ∈ ySupport hpbw q, xAlgHom R a b c (yCoeff hpbw j q) * y R a b c ^ j =
      ∑ j ∈ Finset.range (N + 1) ∪ ySupport hpbw q,
        xAlgHom R a b c (yCoeff hpbw j q) * y R a b c ^ j := by
    refine Finset.sum_subset Finset.subset_union_right ?_
    intro j _ hjnot
    rw [yCoeff_eq_zero_of_notMem_ySupport hpbw hjnot, map_zero, zero_mul]
  exact (h1.trans h2.symm).trans (sum_xAlgHom_yCoeff_ySupport hpbw q)

theorem eq_iff_yCoeff_eq (hpbw : HasPBWBasis R a b c) (p q : QuadraticSkewAlgebra R a b c) :
    p = q ↔ ∀ j, yCoeff hpbw j p = yCoeff hpbw j q := by
  rw [eq_iff_gamma_eq hpbw]
  constructor
  · intro h j
    ext i
    rw [coeff_yCoeff, coeff_yCoeff, h i j]
  · intro h i j
    rw [← coeff_yCoeff hpbw, ← coeff_yCoeff hpbw, h j]

/-- The degree of `q` with respect to $y$ in its PBW normal form, returning `0` for `q = 0`. -/
def yDeg (hpbw : HasPBWBasis R a b c) (q : QuadraticSkewAlgebra R a b c) : ℕ :=
  (ySupport hpbw q).sup id

@[simp, grind =]
theorem yDeg_zero (hpbw : HasPBWBasis R a b c) : yDeg hpbw 0 = 0 := by
  simp [yDeg, ySupport]

theorem yCoeff_eq_zero_of_yDeg_lt (hpbw : HasPBWBasis R a b c)
    {q : QuadraticSkewAlgebra R a b c} {j : ℕ} (hj : yDeg hpbw q < j) :
    yCoeff hpbw j q = 0 := by
  refine yCoeff_eq_zero_of_notMem_ySupport hpbw fun hmem ↦ ?_
  have hle : j ≤ yDeg hpbw q := Finset.le_sup (f := id) hmem
  omega

theorem yDeg_le_of_yCoeff_eq_zero (hpbw : HasPBWBasis R a b c)
    {q : QuadraticSkewAlgebra R a b c} {N : ℕ} (hN : ∀ j, N < j → yCoeff hpbw j q = 0) :
    yDeg hpbw q ≤ N := by
  refine Finset.sup_le fun j hj ↦ ?_
  change j ≤ N
  by_contra hlt
  have hnot : N < j := by omega
  have hzero := hN j hnot
  rcases Finset.mem_image.mp hj with ⟨⟨i, j'⟩, hmem, rfl⟩
  have hne : (pbwBasis hpbw).repr q (i, j') ≠ 0 := Finsupp.mem_support_iff.mp hmem
  have hcoeff : (yCoeff hpbw j' q).coeff i = (pbwBasis hpbw).repr q (i, j') :=
    coeff_yCoeff hpbw i j' q
  rw [hzero, Polynomial.coeff_zero] at hcoeff
  exact hne hcoeff.symm

@[simp, grind =]
theorem yDeg_xAlgHom (hpbw : HasPBWBasis R a b c) (p : R[X]) :
    yDeg hpbw (xAlgHom R a b c p) = 0 := by
  rw [← Nat.le_zero]
  refine yDeg_le_of_yCoeff_eq_zero hpbw fun j hj ↦ ?_
  rw [yCoeff_xAlgHom]
  split_ifs with hj0
  · omega
  · rfl

/-- Normal-form expansion $q = \sum_{j = 0}^{\deg_y q} \pi_j(q)(x) y^j$ over $R[x]$. -/
theorem sum_range_yDeg_xAlgHom_yCoeff (hpbw : HasPBWBasis R a b c)
    (q : QuadraticSkewAlgebra R a b c) :
    ∑ j ∈ Finset.range (yDeg hpbw q + 1),
      xAlgHom R a b c (yCoeff hpbw j q) * y R a b c ^ j = q :=
  sum_range_xAlgHom_yCoeff_eq hpbw fun _ hj ↦ yCoeff_eq_zero_of_yDeg_lt hpbw hj

/-- A nonzero element `q` has a nonzero leading coefficient $\pi_{\deg_y q}(q) \in R[x]$. -/
theorem yCoeff_yDeg_ne_zero (hpbw : HasPBWBasis R a b c) {q : QuadraticSkewAlgebra R a b c}
    (hq : q ≠ 0) : yCoeff hpbw (yDeg hpbw q) q ≠ 0 := by
  intro hzero
  have hsup : (ySupport hpbw q).Nonempty := by
    rw [ySupport, Finset.image_nonempty, Finsupp.support_nonempty_iff]
    exact fun hrepr ↦ hq ((pbwBasis hpbw).repr.injective (by rw [hrepr, map_zero]))
  obtain ⟨j, hjmem, hjval⟩ := Finset.exists_mem_eq_sup (ySupport hpbw q) hsup id
  have hjdeg : j = yDeg hpbw q := hjval.symm
  subst hjdeg
  rcases Finset.mem_image.mp hjmem with ⟨⟨i, k⟩, hmem, hk⟩
  dsimp at hk
  have hne : (pbwBasis hpbw).repr q (i, k) ≠ 0 := Finsupp.mem_support_iff.mp hmem
  have h0 : gamma hpbw i k q = 0 := by
    rw [← coeff_yCoeff hpbw, hk, hzero, Polynomial.coeff_zero]
  rw [gamma_apply] at h0
  exact hne h0

/-- Total degree of `q` in the PBW basis (`max (m + n)` over nonzero terms, `0` for `q = 0`). -/
def totalDegBound (hpbw : HasPBWBasis R a b c) (q : QuadraticSkewAlgebra R a b c) : ℕ :=
  ((pbwBasis hpbw).repr q).support.sup (fun mn ↦ mn.1 + mn.2)

theorem gamma_eq_zero_of_totalDegBound_lt (hpbw : HasPBWBasis R a b c)
    {q : QuadraticSkewAlgebra R a b c} {m n : ℕ} (h : totalDegBound hpbw q < m + n) :
    gamma hpbw m n q = 0 := by
  rw [gamma, Module.Basis.coord_apply]
  by_contra hne
  have hle : m + n ≤ totalDegBound hpbw q :=
    Finset.le_sup (f := fun mn : ℕ × ℕ ↦ mn.1 + mn.2) (Finsupp.mem_support_iff.mpr hne)
  omega

theorem yDeg_le_totalDegBound (hpbw : HasPBWBasis R a b c)
    (q : QuadraticSkewAlgebra R a b c) :
    yDeg hpbw q ≤ totalDegBound hpbw q := by
  refine Finset.sup_le fun j hj ↦ ?_
  change j ≤ totalDegBound hpbw q
  rcases Finset.mem_image.mp hj with ⟨⟨i, j'⟩, hmem, rfl⟩
  have hle : i + j' ≤ totalDegBound hpbw q :=
    Finset.le_sup (f := fun mn : ℕ × ℕ ↦ mn.1 + mn.2) hmem
  exact le_trans (Nat.le_add_left j' i) hle

/-- Membership in $H_n$ is equivalent to all nonzero PBW coordinates having total degree `n`. -/
theorem mem_totalDegSubmodule_iff (hpbw : HasPBWBasis R a b c) (n : ℕ)
    (q : QuadraticSkewAlgebra R a b c) :
    q ∈ totalDegSubmodule R a b c n ↔ ∀ i j, gamma hpbw i j q ≠ 0 → i + j = n := by
  classical
  constructor
  · intro hq i j hij
    have hdec : DirectSum.decompose (totalDegSubmodule R a b c) q =
        DirectSum.of (fun d ↦ totalDegSubmodule R a b c d) n ⟨q, hq⟩ :=
      DirectSum.decompose_of_mem (totalDegSubmodule R a b c) hq
    let g_elem : ℕ × ℕ → QuadraticSkewAlgebra R a b c :=
      fun mn ↦ ((pbwBasis hpbw).repr q mn) • pbwBasis hpbw mn
    have hg_mem : ∀ mn, g_elem mn ∈ totalDegSubmodule R a b c (mn.1 + mn.2) := fun mn ↦
      Submodule.smul_mem _ _ (by
        rw [pbwBasis_apply]
        exact x_pow_mul_y_pow_mem_totalDegSubmodule a b c mn.1 mn.2)
    have hdec_sum :
        DirectSum.decompose (totalDegSubmodule R a b c) q =
          ∑ mn ∈ ((pbwBasis hpbw).repr q).support,
            DirectSum.of (fun d ↦ totalDegSubmodule R a b c d) (mn.1 + mn.2)
              ⟨g_elem mn, hg_mem mn⟩ := by
      conv_lhs => rw [← repr_sum_eq hpbw q, ← DirectSum.decomposeAlgEquiv_apply]
      rw [map_sum]
      refine Finset.sum_congr rfl fun mn _ ↦ ?_
      rw [DirectSum.decomposeAlgEquiv_apply]
      exact DirectSum.decompose_of_mem _ (hg_mem mn)
    by_contra hne
    have hcomp := congrArg
      (fun z : ⨁ d, totalDegSubmodule R a b c d ↦ (z (i + j) : QuadraticSkewAlgebra R a b c))
      (hdec.symm.trans hdec_sum)
    have hcomp_lhs :
        ((DirectSum.of (fun d ↦ totalDegSubmodule R a b c d) n ⟨q, hq⟩ (i + j) :
            totalDegSubmodule R a b c (i + j)) : QuadraticSkewAlgebra R a b c) = 0 := by
      rw [DirectSum.of_eq_of_ne n (i + j) _ hne, ZeroMemClass.coe_zero]
    have hcoe_of : ∀ {d₁ d₂ : ℕ} (h : d₁ = d₂) (v : totalDegSubmodule R a b c d₁),
        ((DirectSum.of (fun d ↦ totalDegSubmodule R a b c d) d₁ v d₂ :
            totalDegSubmodule R a b c d₂) : QuadraticSkewAlgebra R a b c) =
          (v : QuadraticSkewAlgebra R a b c) := by
      rintro d₁ d₂ rfl v
      simp [DirectSum.of_eq_same]
    have hcomp_rhs :
        ((∑ mn ∈ ((pbwBasis hpbw).repr q).support,
            DirectSum.of (fun d ↦ totalDegSubmodule R a b c d) (mn.1 + mn.2)
              ⟨g_elem mn, hg_mem mn⟩ :
            ⨁ d, totalDegSubmodule R a b c d) (i + j) : QuadraticSkewAlgebra R a b c) =
          ∑ mn ∈ ((pbwBasis hpbw).repr q).support with mn.1 + mn.2 = i + j, g_elem mn := by
      simp only [DirectSum.sum_apply, Submodule.coe_sum]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun mn _ ↦ ?_
      split_ifs with heq
      · exact hcoe_of heq ⟨g_elem mn, hg_mem mn⟩
      · rw [DirectSum.of_eq_of_ne (mn.1 + mn.2) (i + j) _ (Ne.symm heq), ZeroMemClass.coe_zero]
    have hzero_sum :
        ∑ mn ∈ ((pbwBasis hpbw).repr q).support with mn.1 + mn.2 = i + j, g_elem mn = 0 :=
      (hcomp_rhs.symm.trans hcomp.symm).trans hcomp_lhs
    have hcoeff := congrArg ((pbwBasis hpbw).coord (i, j)) hzero_sum
    rw [map_zero, map_sum, Finset.sum_eq_single (i, j)] at hcoeff
    · simp only [g_elem, map_smul, Module.Basis.coord_apply, Module.Basis.repr_self,
        Finsupp.single_eq_same, smul_eq_mul, mul_one] at hcoeff
      exact hij (by rw [gamma_apply]; exact hcoeff)
    · intro mn _ hmn_ne
      simp only [g_elem, map_smul, Module.Basis.coord_apply, Module.Basis.repr_self,
        Finsupp.single_apply, hmn_ne, ↓reduceIte, smul_zero]
    · intro hnot
      exfalso
      exact hnot (Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hij, rfl⟩)
  · intro h
    rw [← repr_sum_eq hpbw q]
    refine Submodule.sum_mem _ fun ⟨i, j⟩ hij ↦ Submodule.smul_mem _ _ ?_
    have hij_eq := h i j (Finsupp.mem_support_iff.mp hij)
    rw [pbwBasis_apply, ← hij_eq]
    exact x_pow_mul_y_pow_mem_totalDegSubmodule a b c i j

theorem totalDegBound_of_mem_totalDegSubmodule (hpbw : HasPBWBasis R a b c)
    {n : ℕ} {q : QuadraticSkewAlgebra R a b c} (hq : q ∈ totalDegSubmodule R a b c n) :
    totalDegBound hpbw q ≤ n := by
  refine Finset.sup_le fun ⟨i, j⟩ hij ↦ ?_
  have heq := (mem_totalDegSubmodule_iff hpbw n q).mp hq i j (Finsupp.mem_support_iff.mp hij)
  exact le_of_eq heq

/-- The ordered basis $(x^n, x^{n-1} y, \dots, y^n)$ of the homogeneous component $H_n$. -/
def homogeneousBasis (hpbw : HasPBWBasis R a b c) (n : ℕ) :
    Module.Basis (Fin (n + 1)) R (totalDegSubmodule R a b c n) := by
  refine Module.Basis.mk (v := fun i : Fin (n + 1) ↦
    ⟨x R a b c ^ (n - i.1) * y R a b c ^ i.1, by
      have heq : (n - i.1) + i.1 = n := Nat.sub_add_cancel (Nat.le_of_lt_succ i.isLt)
      simpa only [heq] using x_pow_mul_y_pow_mem_totalDegSubmodule a b c (n - i.1) i.1⟩) ?_ ?_
  · rw [Fintype.linearIndependent_iff]
    intro coeff hc i
    have hval : ∑ k : Fin (n + 1), coeff k • (x R a b c ^ (n - k.1) * y R a b c ^ k.1) = 0 := by
      have hc' := congrArg Subtype.val hc
      simpa only [Submodule.coe_sum, SetLike.val_smul, ZeroMemClass.coe_zero] using hc'
    have hcoord := congrArg (gamma hpbw (n - i.1) i.1) hval
    rw [map_zero, map_sum, Finset.sum_eq_single i] at hcoord
    · simpa using hcoord
    · intro k _ hk
      rw [map_smul, gamma_pbwMonomial]
      have hne : ¬ (n - i.1 = n - k.1 ∧ i.1 = k.1) := fun h ↦ hk (Fin.ext h.2.symm)
      simp [hne]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · intro ⟨q, hq⟩ _
    classical
    have hmem := (mem_totalDegSubmodule_iff hpbw n q).mp hq
    have hsum :
        (⟨q, hq⟩ : totalDegSubmodule R a b c n) =
        ∑ mn ∈ ((pbwBasis hpbw).repr q).support,
          if hdeg : mn.1 + mn.2 = n then
            ((pbwBasis hpbw).repr q mn) •
              (⟨x R a b c ^ (n - mn.2) * y R a b c ^ mn.2, by
                have heq : (n - mn.2) + mn.2 = n := Nat.sub_add_cancel (by omega)
                simpa only [heq] using
                  x_pow_mul_y_pow_mem_totalDegSubmodule a b c (n - mn.2) mn.2⟩ :
                totalDegSubmodule R a b c n)
          else 0 := by
      ext
      dsimp
      conv_lhs => rw [← repr_sum_eq hpbw q]
      simp only [Submodule.coe_sum]
      refine Finset.sum_congr rfl fun mn hmn ↦ ?_
      have hgamma : gamma hpbw mn.1 mn.2 q ≠ 0 := by
        rw [gamma_apply]
        exact Finsupp.mem_support_iff.mp hmn
      have hdeg := hmem mn.1 mn.2 hgamma
      split_ifs
      have hm_eq : n - mn.2 = mn.1 := by omega
      change ((pbwBasis hpbw).repr q mn) • (pbwBasis hpbw mn) =
        ((pbwBasis hpbw).repr q mn) • (x R a b c ^ (n - mn.2) * y R a b c ^ mn.2)
      rw [pbwBasis_apply, hm_eq]
    rw [hsum]
    refine Submodule.sum_mem _ fun mn _ ↦ ?_
    split_ifs with hdeg
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨mn.2, by omega⟩, rfl⟩)
    · exact Submodule.zero_mem _

@[simp, grind =]
theorem homogeneousBasis_apply (hpbw : HasPBWBasis R a b c) (n : ℕ) (i : Fin (n + 1)) :
    (homogeneousBasis hpbw n i : QuadraticSkewAlgebra R a b c) =
      x R a b c ^ (n - i.1) * y R a b c ^ i.1 := by
  rw [homogeneousBasis, Module.Basis.mk_apply]

@[simp, grind =]
theorem homogeneousBasis_repr_apply (hpbw : HasPBWBasis R a b c) (n : ℕ)
    (v : totalDegSubmodule R a b c n) (i : Fin (n + 1)) :
    (homogeneousBasis hpbw n).repr v i =
      gamma hpbw (n - i.1) i.1 (v : QuadraticSkewAlgebra R a b c) := by
  have hv :
      (v : QuadraticSkewAlgebra R a b c) =
        ∑ j : Fin (n + 1),
          ((homogeneousBasis hpbw n).repr v j) • (x R a b c ^ (n - j.1) * y R a b c ^ j.1) := by
    have hlin := (homogeneousBasis hpbw n).sum_repr v
    have hval := congrArg Subtype.val hlin
    simpa only [Submodule.coe_sum, SetLike.val_smul, homogeneousBasis_apply] using hval.symm
  conv_rhs => rw [hv]
  rw [map_sum, Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    rw [map_smul, gamma_pbwMonomial]
    have hne : ¬ (n - i.1 = n - j.1 ∧ i.1 = j.1) := fun h ↦ hji (Fin.ext h.2.symm)
    simp [hne]
  · intro hi; exact absurd (Finset.mem_univ i) hi

end PBWBasis

end QuadraticSkewAlgebra

end Papers.arxiv_2401_10023
