module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Danchev, Arash Javan, Omid
   Hasanzadeh, Ahmad Moussavi, "Rings with $u-1$ Quasinilpotent for Each Unit $u$",
   arXiv:2402.15455v1, https://arxiv.org/abs/2402.15455, DOI:
   https://doi.org/10.1142/s0219498825502470. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.Algebra.MonoidAlgebra.Defs
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2402_15455.BasicConstructions
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import TauCeti.RingTheory.TwoSidedIdeal.Quotient

/-!
# Quotient and Matrix Rings Characterizing UQ Rings

This module formalizes Section 5 ("Some Specific Classes of UQ Rings") of `arXiv:2402.15455v1`
(*Rings with $u - 1$ quasinilpotent for each unit $u$*, by Peter Danchev, Arash Javan, Omid
Hasanzadeh, and Ahmad Moussavi), proved under standard Lean axioms over arbitrary associative
unital rings `R`:

1. **Quotient ring presentations**:
   $A_{n,m}(R) = R[x, y \mid x^n = x y = y^m = 0]$,
   $B_{n,m}(R) = R\langle x, y \mid x^n = x y = y^m = 0\rangle$, and
   $C_n(R) = R\langle x, y \mid x^2 = x y x \cdots = y^2 = 0\rangle$ (with alternating word of
   length $n - 1$).
2. **Matrix subrings**:
   the block upper-Toeplitz subring $T_{n,m}(R) \le T_{n+m}(R)$, Wang's overlapping upper-Toeplitz
   subring $S_{n,m}(R) \le T_{n+m-1}(R)$, and the parity-$2$ periodic upper-Toeplitz subring
   $U_n(R) \le T_n(R)$, together with unit characterizations and good-subring properties inside
   upper-triangular matrix rings.
3. **Matrix representations (Lemma 5.1, Example 5.2, Corollary 5.3, Lemma 5.4)**:
   explicit ring isomorphisms $A_{n,m}(R) \simeq T_{n,m}(R)$ ($n, m \ge 1$), the repaired
   isomorphism $B_{n,m}(R) \simeq S_{m,n}(R)$ ($n, m \ge 1$) along with a counterexample
   $B_{2,3}(\mathbb{F}_2) \not\simeq S_{2,3}(\mathbb{F}_2)$, $C_n(R) \simeq U_n(R)$ ($n \ge 2$),
   small-index examples including $U_4(R) \simeq T(T(R, R), M_2(R))$, unit descriptions via
   $\nabla_I, \nabla_J, \nabla_K$, and equivalences with `IsUQRing R`.

## Source correspondence

- `main.tex` Section 5 (lines 865–1052, `arXiv:2402.15455v1`): definitions of $A_{n,m}(R)$,
  $B_{n,m}(R)$, $C_n(R)$, $S_{n,m}(R)$, $T_{n,m}(R)$, $U_n(R)$, Lemma 5.1
  (`\label{section 3 lemma}`, lines 923–992), Example 5.2 (lines 994–1020), $\nabla$ sets and
  Corollary 5.3 (`\label{unit}`, lines 1022–1040), and Lemma 5.4 (lines 1044–1052).

## Formalization Notes

- In `main.tex` Lemma 5.1(2) (lines 928, 957–975), $B_{n,m}(R)$ is isomorphic to $S_{m,n}(R)$
  rather than $S_{n,m}(R)$ when $n \ne m$, witnessed by
  $B_{2,3}(\mathbb{F}_2) \not\simeq S_{2,3}(\mathbb{F}_2)$
  (`not_nonempty_noncommQuotRingB_two_three_ringEquiv_overlapToeplitzS_two_three`).
  Furthermore, the nondegenerate matrix isomorphisms require $n, m \ge 1$ for $A_{n,m}(R)$ and
  $B_{n,m}(R)$, and $n \ge 2$ for $C_n(R)$. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2402_15455

open scoped Polynomial

/-! ### Alternating words and presentation rings $A_{n,m}(R)$, $B_{n,m}(R)$, $C_n(R)$ -/

section PresentationRings

/-- Alternating product of length `k` starting with `x`: `1, x, x*y, x*y*x, ...`. -/
def altProd {M : Type*} [Monoid M] (x y : M) : ℕ → M
  | 0 => 1
  | k + 1 => altProd x y k * (if Even k then x else y)

/-- Alternating product of length `k` starting with `y`: `1, y, y*x, y*x*y, ...`. -/
def altProdY {M : Type*} [Monoid M] (x y : M) : ℕ → M
  | 0 => 1
  | k + 1 => altProdY x y k * (if Even k then y else x)

@[simp]
theorem altProd_zero {M : Type*} [Monoid M] (x y : M) : altProd x y 0 = 1 := by rfl

@[simp]
theorem altProd_succ {M : Type*} [Monoid M] (x y : M) (k : ℕ) :
    altProd x y (k + 1) = altProd x y k * (if Even k then x else y) := by rfl

@[simp]
theorem altProdY_zero {M : Type*} [Monoid M] (x y : M) : altProdY x y 0 = 1 := by rfl

@[simp]
theorem altProdY_succ {M : Type*} [Monoid M] (x y : M) (k : ℕ) :
    altProdY x y (k + 1) = altProdY x y k * (if Even k then y else x) := by rfl

theorem map_altProd {M N F : Type*} [Monoid M] [Monoid N] [FunLike F M N]
    [MonoidHomClass F M N] (f : F) (x y : M) (k : ℕ) :
    f (altProd x y k) = altProd (f x) (f y) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [altProd_succ, map_mul, ih]
    split_ifs <;> rfl

theorem map_altProdY {M N F : Type*} [Monoid M] [Monoid N] [FunLike F M N]
    [MonoidHomClass F M N] (f : F) (x y : M) (k : ℕ) :
    f (altProdY x y k) = altProdY (f x) (f y) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [altProdY_succ, map_mul, ih]
    split_ifs <;> rfl

theorem mul_altProdY {M : Type*} [Monoid M] (x y : M) (k : ℕ) :
    x * altProdY x y k = altProd x y (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [altProdY_succ, ← mul_assoc, ih, altProd_succ]
    congr 1
    by_cases hk : Even k
    · have hne : ¬ Even (k + 1) := by simp [Nat.even_add_one, hk]
      simp [hk, hne]
    · have he : Even (k + 1) := by simp [Nat.even_add_one, hk]
      simp [hk, he]

theorem mul_altProd {M : Type*} [Monoid M] (x y : M) (k : ℕ) :
    y * altProd x y k = altProdY x y (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [altProd_succ, ← mul_assoc, ih, altProdY_succ]
    congr 1
    by_cases hk : Even k
    · have hne : ¬ Even (k + 1) := by simp [Nat.even_add_one, hk]
      simp [hk, hne]
    · have he : Even (k + 1) := by simp [Nat.even_add_one, hk]
      simp [hk, he]

/-- The alternating word `x * y * x * ...` of length `k` in `FreeMonoid Bool`. -/
def altWordBool (k : ℕ) : FreeMonoid Bool :=
  altProd (FreeMonoid.of false) (FreeMonoid.of true) k

theorem altWordBool_def (k : ℕ) :
    altWordBool k = altProd (FreeMonoid.of false) (FreeMonoid.of true) k := by
  rfl

/-- The two-sided defining ideal of $A_{n,m}(R) = R[x, y \mid x^n = x y = y^m = 0]$ inside
`(R[X])[X]`. -/
noncomputable def idealA (n m : ℕ) (R : Type*) [Ring R] : TwoSidedIdeal R[X][X] :=
  TwoSidedIdeal.span
    ({(Polynomial.C Polynomial.X) ^ n, Polynomial.C Polynomial.X * Polynomial.X,
      Polynomial.X ^ m} : Set R[X][X])

theorem idealA_def (n m : ℕ) (R : Type*) [Ring R] :
    idealA n m R = TwoSidedIdeal.span
      ({(Polynomial.C Polynomial.X) ^ n, Polynomial.C Polynomial.X * Polynomial.X,
        Polynomial.X ^ m} : Set R[X][X]) := by
  rfl

/-- The commutative-variable quotient ring $A_{n,m}(R) = R[x, y \mid x^n = x y = y^m = 0]$ over
an arbitrary ring `R`. -/
abbrev CommQuotRingA (n m : ℕ) (R : Type*) [Ring R] : Type _ :=
  R[X][X] ⧸ idealA n m R

/-- Scalar embedding $R \to+* A_{n,m}(R)$. -/
noncomputable def coeffA (n m : ℕ) (R : Type*) [Ring R] : R →+* CommQuotRingA n m R :=
  (TwoSidedIdeal.Quotient.mkRingHom (idealA n m R)).comp
    (Polynomial.C.comp Polynomial.C)

theorem coeffA_def (n m : ℕ) (R : Type*) [Ring R] :
    coeffA n m R = (TwoSidedIdeal.Quotient.mkRingHom (idealA n m R)).comp
      (Polynomial.C.comp Polynomial.C) := by
  rfl

/-- The generator $x$ in $A_{n,m}(R)$. -/
noncomputable def genXA (n m : ℕ) (R : Type*) [Ring R] : CommQuotRingA n m R :=
  TwoSidedIdeal.Quotient.mkRingHom (idealA n m R) (Polynomial.C Polynomial.X)

theorem genXA_def (n m : ℕ) (R : Type*) [Ring R] :
    genXA n m R = TwoSidedIdeal.Quotient.mkRingHom (idealA n m R) (Polynomial.C Polynomial.X) := by
  rfl

/-- The generator $y$ in $A_{n,m}(R)$. -/
noncomputable def genYA (n m : ℕ) (R : Type*) [Ring R] : CommQuotRingA n m R :=
  TwoSidedIdeal.Quotient.mkRingHom (idealA n m R) Polynomial.X

theorem genYA_def (n m : ℕ) (R : Type*) [Ring R] :
    genYA n m R = TwoSidedIdeal.Quotient.mkRingHom (idealA n m R) Polynomial.X := by
  rfl

section CommQuotRingAAPI

variable {n m : ℕ} {R : Type*} [Ring R]

@[simp]
theorem genXA_pow : genXA n m R ^ n = 0 := by
  rw [genXA, ← map_pow, TwoSidedIdeal.Quotient.coe_mkRingHom,
    TwoSidedIdeal.Quotient.eq_zero_iff_mem]
  exact TwoSidedIdeal.subset_span (Set.mem_insert _ _)

@[simp]
theorem genXA_mul_genYA : genXA n m R * genYA n m R = 0 := by
  rw [genXA, genYA, ← map_mul, TwoSidedIdeal.Quotient.coe_mkRingHom,
    TwoSidedIdeal.Quotient.eq_zero_iff_mem]
  exact TwoSidedIdeal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _))

@[simp]
theorem genYA_pow : genYA n m R ^ m = 0 := by
  rw [genYA, ← map_pow, TwoSidedIdeal.Quotient.coe_mkRingHom,
    TwoSidedIdeal.Quotient.eq_zero_iff_mem]
  exact TwoSidedIdeal.subset_span
    (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))

theorem commute_genXA_genYA : Commute (genXA n m R) (genYA n m R) :=
  (Polynomial.commute_X (Polynomial.C Polynomial.X)).symm.map
    (TwoSidedIdeal.Quotient.mkRingHom (idealA n m R))

@[simp]
theorem genYA_mul_genXA : genYA n m R * genXA n m R = 0 := by
  rw [← commute_genXA_genYA.eq, genXA_mul_genYA]

theorem commute_coeffA_genXA (r : R) : Commute (coeffA n m R r) (genXA n m R) := by
  have h : Commute (Polynomial.C r) (Polynomial.X : R[X]) := (Polynomial.commute_X _).symm
  exact (h.map (Polynomial.C : R[X] →+* R[X][X])).map
    (TwoSidedIdeal.Quotient.mkRingHom (idealA n m R))

theorem commute_coeffA_genYA (r : R) : Commute (coeffA n m R r) (genYA n m R) := by
  have h : Commute (Polynomial.C (Polynomial.C r)) (Polynomial.X : R[X][X]) :=
    (Polynomial.commute_X (Polynomial.C (Polynomial.C r))).symm
  exact h.map (TwoSidedIdeal.Quotient.mkRingHom (idealA n m R))

private noncomputable def evalTwoPoly {S : Type*} [Semiring S] (φ : R →+* S) (x y : S)
    (hφx : ∀ r : R, Commute (φ r) x) (hφy : ∀ r : R, Commute (φ r) y) (hxy : Commute x y) :
    R[X][X] →+* S :=
  let ψ₁ : R[X] →+* S := Polynomial.eval₂RingHom' φ x hφx
  have hψ₁y : ∀ p : R[X], Commute (ψ₁ p) y := fun p ↦ by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact hp.add_left hq
    | monomial k a =>
      have hk : ψ₁ (Polynomial.monomial k a) = φ a * x ^ k := by
        simp [ψ₁, Polynomial.eval₂_monomial]
      rw [hk]
      exact (hφy a).mul_left (hxy.pow_left k)
  Polynomial.eval₂RingHom' ψ₁ y hψ₁y

/-- Universal property of $A_{n,m}(R)$: lift a ring homomorphism `φ : R →+* S` and commuting
images `x, y : S` satisfying $x^n = 0$, $x y = 0$, $y^m = 0$ to `CommQuotRingA n m R →+* S`. -/
noncomputable def liftA {S : Type*} [Ring S] (φ : R →+* S) (x y : S)
    (hφx : ∀ r : R, Commute (φ r) x) (hφy : ∀ r : R, Commute (φ r) y)
    (hxy_comm : Commute x y) (hx : x ^ n = 0) (hxy : x * y = 0) (hy : y ^ m = 0) :
    CommQuotRingA n m R →+* S :=
  let ψ := evalTwoPoly φ x y hφx hφy hxy_comm
  have hker : ∀ a ∈ idealA n m R, ψ a = 0 := fun a ha ↦
    (TwoSidedIdeal.mem_ker ψ.toNonUnitalRingHom).mp <|
      TwoSidedIdeal.span_le.mpr (by
        rintro z (rfl | rfl | rfl) <;>
          refine (TwoSidedIdeal.mem_ker ψ.toNonUnitalRingHom).mpr ?_
        · change ψ ((Polynomial.C Polynomial.X) ^ n) = 0
          simp only [ψ, evalTwoPoly, map_pow, Polynomial.eval₂RingHom'_apply,
            Polynomial.eval₂_C, Polynomial.eval₂_X]
          exact hx
        · change ψ (Polynomial.C Polynomial.X * Polynomial.X) = 0
          simp only [ψ, evalTwoPoly, map_mul, Polynomial.eval₂RingHom'_apply,
            Polynomial.eval₂_C, Polynomial.eval₂_X]
          exact hxy
        · change ψ (Polynomial.X ^ m) = 0
          simp only [ψ, evalTwoPoly, map_pow, Polynomial.eval₂RingHom'_apply,
            Polynomial.eval₂_X]
          exact hy) ha
  let g := TwoSidedIdeal.Quotient.lift (idealA n m R) ψ.toNonUnitalRingHom hker
  { toFun := g
    map_one' := by
      change g 1 = 1
      rw [← TwoSidedIdeal.Quotient.mk_one, TwoSidedIdeal.Quotient.lift_mk]
      exact map_one ψ
    map_mul' := g.map_mul'
    map_zero' := g.map_zero'
    map_add' := g.map_add' }

@[simp]
theorem liftA_coeffA {S : Type*} [Ring S] (φ : R →+* S) (x y : S)
    (hφx : ∀ r : R, Commute (φ r) x) (hφy : ∀ r : R, Commute (φ r) y)
    (hxy_comm : Commute x y) (hx : x ^ n = 0) (hxy : x * y = 0) (hy : y ^ m = 0) (r : R) :
    liftA φ x y hφx hφy hxy_comm hx hxy hy (coeffA n m R r) = φ r := by
  rw [coeffA, RingHom.comp_apply, TwoSidedIdeal.Quotient.coe_mkRingHom]
  refine (TwoSidedIdeal.Quotient.lift_mk _ _ _ _).trans ?_
  change evalTwoPoly φ x y hφx hφy hxy_comm (Polynomial.C (Polynomial.C r)) = φ r
  simp [evalTwoPoly]

@[simp]
theorem liftA_genXA {S : Type*} [Ring S] (φ : R →+* S) (x y : S)
    (hφx : ∀ r : R, Commute (φ r) x) (hφy : ∀ r : R, Commute (φ r) y)
    (hxy_comm : Commute x y) (hx : x ^ n = 0) (hxy : x * y = 0) (hy : y ^ m = 0) :
    liftA φ x y hφx hφy hxy_comm hx hxy hy (genXA n m R) = x := by
  rw [genXA, TwoSidedIdeal.Quotient.coe_mkRingHom]
  refine (TwoSidedIdeal.Quotient.lift_mk _ _ _ _).trans ?_
  change evalTwoPoly φ x y hφx hφy hxy_comm (Polynomial.C Polynomial.X) = x
  simp [evalTwoPoly]

@[simp]
theorem liftA_genYA {S : Type*} [Ring S] (φ : R →+* S) (x y : S)
    (hφx : ∀ r : R, Commute (φ r) x) (hφy : ∀ r : R, Commute (φ r) y)
    (hxy_comm : Commute x y) (hx : x ^ n = 0) (hxy : x * y = 0) (hy : y ^ m = 0) :
    liftA φ x y hφx hφy hxy_comm hx hxy hy (genYA n m R) = y := by
  rw [genYA, TwoSidedIdeal.Quotient.coe_mkRingHom]
  refine (TwoSidedIdeal.Quotient.lift_mk _ _ _ _).trans ?_
  change evalTwoPoly φ x y hφx hφy hxy_comm Polynomial.X = y
  simp [evalTwoPoly]

/-- Induction principle for $A_{n,m}(R)$ from scalars `coeffA` and generators `genXA`,
`genYA`. -/
@[elab_as_elim]
theorem commQuotRingA_induction {P : CommQuotRingA n m R → Prop}
    (hcoeff : ∀ r : R, P (coeffA n m R r))
    (hadd : ∀ a b : CommQuotRingA n m R, P a → P b → P (a + b))
    (hmulX : ∀ a : CommQuotRingA n m R, P a → P (a * genXA n m R))
    (hmulY : ∀ a : CommQuotRingA n m R, P a → P (a * genYA n m R))
    (a : CommQuotRingA n m R) : P a := by
  induction a using TwoSidedIdeal.Quotient.induction_on with | h F =>
  rw [← TwoSidedIdeal.Quotient.coe_mkRingHom]
  induction F using Polynomial.induction_on' with
  | add F₁ F₂ h₁ h₂ => rw [map_add]; exact hadd _ _ h₁ h₂
  | monomial j p =>
    induction j with
    | zero =>
      rw [Polynomial.monomial_zero_left]
      induction p using Polynomial.induction_on' with
      | add p₁ p₂ hp₁ hp₂ =>
        rw [Polynomial.C_add, map_add]
        exact hadd _ _ hp₁ hp₂
      | monomial i r =>
        induction i with
        | zero =>
          rw [Polynomial.monomial_zero_left]
          exact hcoeff r
        | succ i ih =>
          rw [← Polynomial.C_mul_X_pow_eq_monomial, pow_succ, ← mul_assoc,
            Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_mul, map_mul]
          exact hmulX _ ih
    | succ j ih =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, pow_succ, ← mul_assoc,
        Polynomial.C_mul_X_pow_eq_monomial, map_mul]
      exact hmulY _ ih

/-- Ring homomorphisms out of $A_{n,m}(R)$ are uniquely determined on scalars, `genXA`, and
`genYA`. -/
theorem commQuotRingA_hom_ext {S : Type*} [Ring S] {f g : CommQuotRingA n m R →+* S}
    (hcoeff : ∀ r : R, f (coeffA n m R r) = g (coeffA n m R r))
    (hX : f (genXA n m R) = g (genXA n m R))
    (hY : f (genYA n m R) = g (genYA n m R)) : f = g := by
  ext a
  induction a using commQuotRingA_induction with
  | hcoeff r => exact hcoeff r
  | hadd a b ha hb => rw [map_add, map_add, ha, hb]
  | hmulX a ha => rw [map_mul, map_mul, ha, hX]
  | hmulY a ha => rw [map_mul, map_mul, ha, hY]

end CommQuotRingAAPI

/-- The free generator $x$ in $R\langle x, y \rangle = R[\mathrm{FreeMonoid\ Bool}]$. -/
noncomputable def freeGenX (R : Type*) [Ring R] : MonoidAlgebra R (FreeMonoid Bool) :=
  MonoidAlgebra.single (FreeMonoid.of false) (1 : R)

theorem freeGenX_def (R : Type*) [Ring R] :
    freeGenX R = MonoidAlgebra.single (FreeMonoid.of false) (1 : R) := by
  rfl

/-- The free generator $y$ in $R\langle x, y \rangle = R[\mathrm{FreeMonoid\ Bool}]$. -/
noncomputable def freeGenY (R : Type*) [Ring R] : MonoidAlgebra R (FreeMonoid Bool) :=
  MonoidAlgebra.single (FreeMonoid.of true) (1 : R)

theorem freeGenY_def (R : Type*) [Ring R] :
    freeGenY R = MonoidAlgebra.single (FreeMonoid.of true) (1 : R) := by
  rfl

private noncomputable def liftFreeTwo {R S : Type*} [Ring R] [Ring S] (φ : R →+* S) (x y : S)
    (hφx : ∀ r : R, Commute (φ r) x) (hφy : ∀ r : R, Commute (φ r) y) :
    MonoidAlgebra R (FreeMonoid Bool) →+* S :=
  let g : FreeMonoid Bool →* S := FreeMonoid.lift fun b : Bool ↦ if b then y else x
  have hcomm : ∀ r : R, ∀ w : FreeMonoid Bool, Commute (φ r) (g w) := fun r w ↦ by
    induction w using FreeMonoid.recOn with | ofList l =>
    induction l with
    | nil =>
      have h1 : FreeMonoid.ofList ([] : List Bool) = 1 := rfl
      rw [h1, map_one]
      exact Commute.one_right _
    | cons b l ih =>
      have hmul : FreeMonoid.ofList (b :: l) = FreeMonoid.of b * FreeMonoid.ofList l := rfl
      rw [hmul, map_mul]
      have hb : Commute (φ r) (g (FreeMonoid.of b)) := by
        cases b <;> simp [g, hφx r, hφy r]
      exact hb.mul_right ih
  MonoidAlgebra.liftNCRingHom φ g hcomm

private lemma liftFreeTwo_single_one {R S : Type*} [Ring R] [Ring S] (φ : R →+* S) (x y : S)
    (hφx : ∀ r : R, Commute (φ r) x) (hφy : ∀ r : R, Commute (φ r) y) (r : R) :
    liftFreeTwo φ x y hφx hφy (MonoidAlgebra.singleOneRingHom r) = φ r := by
  simp [liftFreeTwo, MonoidAlgebra.singleOneRingHom]

private lemma liftFreeTwo_freeGenX {R S : Type*} [Ring R] [Ring S] (φ : R →+* S) (x y : S)
    (hφx : ∀ r : R, Commute (φ r) x) (hφy : ∀ r : R, Commute (φ r) y) :
    liftFreeTwo φ x y hφx hφy (freeGenX R) = x := by
  simp [liftFreeTwo, freeGenX]

private lemma liftFreeTwo_freeGenY {R S : Type*} [Ring R] [Ring S] (φ : R →+* S) (x y : S)
    (hφx : ∀ r : R, Commute (φ r) x) (hφy : ∀ r : R, Commute (φ r) y) :
    liftFreeTwo φ x y hφx hφy (freeGenY R) = y := by
  simp [liftFreeTwo, freeGenY]

private theorem monoidAlgebra_freeTwo_induction {R : Type*} [Ring R]
    {P : MonoidAlgebra R (FreeMonoid Bool) → Prop}
    (hcoeff : ∀ r : R, P (MonoidAlgebra.singleOneRingHom r))
    (hadd : ∀ a b, P a → P b → P (a + b))
    (hmulX : ∀ a, P a → P (a * freeGenX R))
    (hmulY : ∀ a, P a → P (a * freeGenY R)) (a : MonoidAlgebra R (FreeMonoid Bool)) : P a := by
  rw [← MonoidAlgebra.sum_coeff_single a]
  suffices h : ∀ f : FreeMonoid Bool →₀ R,
      P (f.sum (fun w r ↦ MonoidAlgebra.single w r)) from h a.coeff
  intro f
  induction f using Finsupp.induction with
  | zero =>
    simpa using hcoeff 0
  | single_add w r f hwf hfn ih =>
    rw [Finsupp.sum_add_index' (fun _ ↦ MonoidAlgebra.single_zero _)
      (fun _ _ _ ↦ MonoidAlgebra.single_add _ _ _),
      Finsupp.sum_single_index (MonoidAlgebra.single_zero _)]
    refine hadd _ _ ?_ ih
    have hsplit : MonoidAlgebra.single w r =
        MonoidAlgebra.singleOneRingHom r * MonoidAlgebra.single w (1 : R) := by
      simp [MonoidAlgebra.singleOneRingHom, MonoidAlgebra.single_mul_single]
    rw [hsplit]
    have hlist : ∀ l : List Bool, P (MonoidAlgebra.singleOneRingHom r *
        MonoidAlgebra.single (FreeMonoid.ofList l) (1 : R)) := fun l ↦ by
      induction l using List.reverseRecOn with
      | nil =>
        have h1 : FreeMonoid.ofList ([] : List Bool) = 1 := rfl
        rw [h1, ← MonoidAlgebra.one_def, mul_one]
        exact hcoeff r
      | append_singleton l b ihl =>
        have hmul_w : MonoidAlgebra.single (FreeMonoid.ofList (l ++ [b])) (1 : R) =
            MonoidAlgebra.single (FreeMonoid.ofList l) (1 : R) *
              MonoidAlgebra.single (FreeMonoid.of b) (1 : R) := by
          rw [MonoidAlgebra.single_mul_single, mul_one]
          rfl
        rw [hmul_w, ← mul_assoc]
        cases b
        · exact hmulX _ ihl
        · exact hmulY _ ihl
    exact hlist (FreeMonoid.toList w)

/-- The two-sided defining ideal of $B_{n,m}(R) = R\langle x, y \mid x^n = x y = y^m = 0\rangle$. -/
noncomputable def idealB (n m : ℕ) (R : Type*) [Ring R] :
    TwoSidedIdeal (MonoidAlgebra R (FreeMonoid Bool)) :=
  TwoSidedIdeal.span
    ({freeGenX R ^ n, freeGenX R * freeGenY R, freeGenY R ^ m} :
      Set (MonoidAlgebra R (FreeMonoid Bool)))

theorem idealB_def (n m : ℕ) (R : Type*) [Ring R] :
    idealB n m R = TwoSidedIdeal.span
      ({freeGenX R ^ n, freeGenX R * freeGenY R, freeGenY R ^ m} :
        Set (MonoidAlgebra R (FreeMonoid Bool))) := by
  rfl

/-- The noncommutative quotient ring
$B_{n,m}(R) = R\langle x, y \mid x^n = x y = y^m = 0\rangle$. -/
abbrev NoncommQuotRingB (n m : ℕ) (R : Type*) [Ring R] : Type _ :=
  MonoidAlgebra R (FreeMonoid Bool) ⧸ idealB n m R

/-- Scalar embedding $R \to+* B_{n,m}(R)$. -/
noncomputable def coeffB (n m : ℕ) (R : Type*) [Ring R] : R →+* NoncommQuotRingB n m R :=
  (TwoSidedIdeal.Quotient.mkRingHom (idealB n m R)).comp MonoidAlgebra.singleOneRingHom

theorem coeffB_def (n m : ℕ) (R : Type*) [Ring R] :
    coeffB n m R =
      (TwoSidedIdeal.Quotient.mkRingHom (idealB n m R)).comp MonoidAlgebra.singleOneRingHom := by
  rfl

/-- The generator $x$ in $B_{n,m}(R)$. -/
noncomputable def genXB (n m : ℕ) (R : Type*) [Ring R] : NoncommQuotRingB n m R :=
  TwoSidedIdeal.Quotient.mkRingHom (idealB n m R) (freeGenX R)

theorem genXB_def (n m : ℕ) (R : Type*) [Ring R] :
    genXB n m R = TwoSidedIdeal.Quotient.mkRingHom (idealB n m R) (freeGenX R) := by
  rfl

/-- The generator $y$ in $B_{n,m}(R)$. -/
noncomputable def genYB (n m : ℕ) (R : Type*) [Ring R] : NoncommQuotRingB n m R :=
  TwoSidedIdeal.Quotient.mkRingHom (idealB n m R) (freeGenY R)

theorem genYB_def (n m : ℕ) (R : Type*) [Ring R] :
    genYB n m R = TwoSidedIdeal.Quotient.mkRingHom (idealB n m R) (freeGenY R) := by
  rfl

section NoncommQuotRingBAPI

variable {n m : ℕ} {R : Type*} [Ring R]

@[simp]
theorem genXB_pow : genXB n m R ^ n = 0 := by
  rw [genXB, ← map_pow, TwoSidedIdeal.Quotient.coe_mkRingHom,
    TwoSidedIdeal.Quotient.eq_zero_iff_mem]
  exact TwoSidedIdeal.subset_span (Set.mem_insert _ _)

@[simp]
theorem genXB_mul_genYB : genXB n m R * genYB n m R = 0 := by
  rw [genXB, genYB, ← map_mul, TwoSidedIdeal.Quotient.coe_mkRingHom,
    TwoSidedIdeal.Quotient.eq_zero_iff_mem]
  exact TwoSidedIdeal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _))

@[simp]
theorem genYB_pow : genYB n m R ^ m = 0 := by
  rw [genYB, ← map_pow, TwoSidedIdeal.Quotient.coe_mkRingHom,
    TwoSidedIdeal.Quotient.eq_zero_iff_mem]
  exact TwoSidedIdeal.subset_span
    (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))

theorem commute_coeffB_genXB (r : R) : Commute (coeffB n m R r) (genXB n m R) := by
  rw [coeffB, genXB, RingHom.comp_apply, Commute, SemiconjBy, ← map_mul, ← map_mul]
  congr 1
  simp [freeGenX, MonoidAlgebra.singleOneRingHom, MonoidAlgebra.single_mul_single]

theorem commute_coeffB_genYB (r : R) : Commute (coeffB n m R r) (genYB n m R) := by
  rw [coeffB, genYB, RingHom.comp_apply, Commute, SemiconjBy, ← map_mul, ← map_mul]
  congr 1
  simp [freeGenY, MonoidAlgebra.singleOneRingHom, MonoidAlgebra.single_mul_single]

/-- Universal property of $B_{n,m}(R)$: lift a ring homomorphism `φ : R →+* S` and images
`x, y : S` commuting with `φ` and satisfying $x^n = 0$, $x y = 0$, $y^m = 0$ to
`NoncommQuotRingB n m R →+* S`. -/
noncomputable def liftB {S : Type*} [Ring S] (φ : R →+* S) (x y : S)
    (hφx : ∀ r : R, Commute (φ r) x) (hφy : ∀ r : R, Commute (φ r) y)
    (hx : x ^ n = 0) (hxy : x * y = 0) (hy : y ^ m = 0) :
    NoncommQuotRingB n m R →+* S :=
  let ψ := liftFreeTwo φ x y hφx hφy
  have hker : ∀ a ∈ idealB n m R, ψ a = 0 := fun a ha ↦
    (TwoSidedIdeal.mem_ker ψ.toNonUnitalRingHom).mp <|
      TwoSidedIdeal.span_le.mpr (by
        rintro z (rfl | rfl | rfl) <;>
          refine (TwoSidedIdeal.mem_ker ψ.toNonUnitalRingHom).mpr ?_
        · change ψ (freeGenX R ^ n) = 0
          rw [map_pow, liftFreeTwo_freeGenX]
          exact hx
        · change ψ (freeGenX R * freeGenY R) = 0
          rw [map_mul, liftFreeTwo_freeGenX, liftFreeTwo_freeGenY]
          exact hxy
        · change ψ (freeGenY R ^ m) = 0
          rw [map_pow, liftFreeTwo_freeGenY]
          exact hy) ha
  let g := TwoSidedIdeal.Quotient.lift (idealB n m R) ψ.toNonUnitalRingHom hker
  { toFun := g
    map_one' := by
      change g 1 = 1
      rw [← TwoSidedIdeal.Quotient.mk_one, TwoSidedIdeal.Quotient.lift_mk]
      exact map_one ψ
    map_mul' := g.map_mul'
    map_zero' := g.map_zero'
    map_add' := g.map_add' }

@[simp]
theorem liftB_coeffB {S : Type*} [Ring S] (φ : R →+* S) (x y : S)
    (hφx : ∀ r : R, Commute (φ r) x) (hφy : ∀ r : R, Commute (φ r) y)
    (hx : x ^ n = 0) (hxy : x * y = 0) (hy : y ^ m = 0) (r : R) :
    liftB φ x y hφx hφy hx hxy hy (coeffB n m R r) = φ r := by
  rw [coeffB, RingHom.comp_apply, TwoSidedIdeal.Quotient.coe_mkRingHom]
  exact (TwoSidedIdeal.Quotient.lift_mk _ _ _ _).trans (liftFreeTwo_single_one φ x y hφx hφy r)

@[simp]
theorem liftB_genXB {S : Type*} [Ring S] (φ : R →+* S) (x y : S)
    (hφx : ∀ r : R, Commute (φ r) x) (hφy : ∀ r : R, Commute (φ r) y)
    (hx : x ^ n = 0) (hxy : x * y = 0) (hy : y ^ m = 0) :
    liftB φ x y hφx hφy hx hxy hy (genXB n m R) = x := by
  rw [genXB, TwoSidedIdeal.Quotient.coe_mkRingHom]
  exact (TwoSidedIdeal.Quotient.lift_mk _ _ _ _).trans (liftFreeTwo_freeGenX φ x y hφx hφy)

@[simp]
theorem liftB_genYB {S : Type*} [Ring S] (φ : R →+* S) (x y : S)
    (hφx : ∀ r : R, Commute (φ r) x) (hφy : ∀ r : R, Commute (φ r) y)
    (hx : x ^ n = 0) (hxy : x * y = 0) (hy : y ^ m = 0) :
    liftB φ x y hφx hφy hx hxy hy (genYB n m R) = y := by
  rw [genYB, TwoSidedIdeal.Quotient.coe_mkRingHom]
  exact (TwoSidedIdeal.Quotient.lift_mk _ _ _ _).trans (liftFreeTwo_freeGenY φ x y hφx hφy)

/-- Induction principle for $B_{n,m}(R)$ from scalars `coeffB` and generators `genXB`,
`genYB`. -/
@[elab_as_elim]
theorem noncommQuotRingB_induction {P : NoncommQuotRingB n m R → Prop}
    (hcoeff : ∀ r : R, P (coeffB n m R r))
    (hadd : ∀ a b : NoncommQuotRingB n m R, P a → P b → P (a + b))
    (hmulX : ∀ a : NoncommQuotRingB n m R, P a → P (a * genXB n m R))
    (hmulY : ∀ a : NoncommQuotRingB n m R, P a → P (a * genYB n m R))
    (a : NoncommQuotRingB n m R) : P a := by
  induction a using TwoSidedIdeal.Quotient.induction_on with | h F =>
  rw [← TwoSidedIdeal.Quotient.coe_mkRingHom]
  induction F using monoidAlgebra_freeTwo_induction with
  | hcoeff r => exact hcoeff r
  | hadd F₁ F₂ h₁ h₂ => rw [map_add]; exact hadd _ _ h₁ h₂
  | hmulX F hF => rw [map_mul]; exact hmulX _ hF
  | hmulY F hF => rw [map_mul]; exact hmulY _ hF

/-- Ring homomorphisms out of $B_{n,m}(R)$ are uniquely determined on scalars, `genXB`, and
`genYB`. -/
theorem noncommQuotRingB_hom_ext {S : Type*} [Ring S] {f g : NoncommQuotRingB n m R →+* S}
    (hcoeff : ∀ r : R, f (coeffB n m R r) = g (coeffB n m R r))
    (hX : f (genXB n m R) = g (genXB n m R))
    (hY : f (genYB n m R) = g (genYB n m R)) : f = g := by
  ext a
  induction a using noncommQuotRingB_induction with
  | hcoeff r => exact hcoeff r
  | hadd a b ha hb => rw [map_add, map_add, ha, hb]
  | hmulX a ha => rw [map_mul, map_mul, ha, hX]
  | hmulY a ha => rw [map_mul, map_mul, ha, hY]

end NoncommQuotRingBAPI

/-- The two-sided defining ideal of
$C_n(R) = R\langle x, y \mid x^2 = x y x \cdots = y^2 = 0\rangle$. -/
noncomputable def idealC (n : ℕ) (R : Type*) [Ring R] :
    TwoSidedIdeal (MonoidAlgebra R (FreeMonoid Bool)) :=
  TwoSidedIdeal.span
    ({freeGenX R ^ 2, MonoidAlgebra.single (altWordBool (n - 1)) (1 : R),
      freeGenY R ^ 2} : Set (MonoidAlgebra R (FreeMonoid Bool)))

theorem idealC_def (n : ℕ) (R : Type*) [Ring R] :
    idealC n R = TwoSidedIdeal.span
      ({freeGenX R ^ 2, MonoidAlgebra.single (altWordBool (n - 1)) (1 : R),
        freeGenY R ^ 2} : Set (MonoidAlgebra R (FreeMonoid Bool))) := by
  rfl

/-- The alternating-word quotient ring
$C_n(R) = R\langle x, y \mid x^2 = x y x \cdots = y^2 = 0\rangle$. -/
abbrev AltQuotRingC (n : ℕ) (R : Type*) [Ring R] : Type _ :=
  MonoidAlgebra R (FreeMonoid Bool) ⧸ idealC n R

/-- Scalar embedding $R \to+* C_n(R)$. -/
noncomputable def coeffC (n : ℕ) (R : Type*) [Ring R] : R →+* AltQuotRingC n R :=
  (TwoSidedIdeal.Quotient.mkRingHom (idealC n R)).comp MonoidAlgebra.singleOneRingHom

theorem coeffC_def (n : ℕ) (R : Type*) [Ring R] :
    coeffC n R =
      (TwoSidedIdeal.Quotient.mkRingHom (idealC n R)).comp MonoidAlgebra.singleOneRingHom := by
  rfl

/-- The generator $x$ in $C_n(R)$. -/
noncomputable def genXC (n : ℕ) (R : Type*) [Ring R] : AltQuotRingC n R :=
  TwoSidedIdeal.Quotient.mkRingHom (idealC n R) (freeGenX R)

theorem genXC_def (n : ℕ) (R : Type*) [Ring R] :
    genXC n R = TwoSidedIdeal.Quotient.mkRingHom (idealC n R) (freeGenX R) := by
  rfl

/-- The generator $y$ in $C_n(R)$. -/
noncomputable def genYC (n : ℕ) (R : Type*) [Ring R] : AltQuotRingC n R :=
  TwoSidedIdeal.Quotient.mkRingHom (idealC n R) (freeGenY R)

theorem genYC_def (n : ℕ) (R : Type*) [Ring R] :
    genYC n R = TwoSidedIdeal.Quotient.mkRingHom (idealC n R) (freeGenY R) := by
  rfl

section AltQuotRingCAPI

variable {n : ℕ} {R : Type*} [Ring R]

private lemma single_altWordBool (k : ℕ) :
    MonoidAlgebra.single (altWordBool k) (1 : R) = altProd (freeGenX R) (freeGenY R) k := by
  induction k with
  | zero =>
    simp [altWordBool, MonoidAlgebra.one_def]
  | succ k ih =>
    rw [altWordBool, altProd_succ, ← altWordBool]
    split_ifs with hk
    · calc
        MonoidAlgebra.single (altWordBool k * FreeMonoid.of false) (1 : R)
            = MonoidAlgebra.single (altWordBool k) 1 *
                MonoidAlgebra.single (FreeMonoid.of false) 1 := by
              rw [MonoidAlgebra.single_mul_single, mul_one]
        _ = altProd (freeGenX R) (freeGenY R) (k + 1) := by
              rw [ih, altProd_succ]; simp [hk, freeGenX]
    · calc
        MonoidAlgebra.single (altWordBool k * FreeMonoid.of true) (1 : R)
            = MonoidAlgebra.single (altWordBool k) 1 *
                MonoidAlgebra.single (FreeMonoid.of true) 1 := by
              rw [MonoidAlgebra.single_mul_single, mul_one]
        _ = altProd (freeGenX R) (freeGenY R) (k + 1) := by
              rw [ih, altProd_succ]; simp [hk, freeGenY]

@[simp]
theorem genXC_sq : genXC n R ^ 2 = 0 := by
  rw [genXC, ← map_pow, TwoSidedIdeal.Quotient.coe_mkRingHom,
    TwoSidedIdeal.Quotient.eq_zero_iff_mem]
  exact TwoSidedIdeal.subset_span (Set.mem_insert _ _)

@[simp]
theorem genYC_sq : genYC n R ^ 2 = 0 := by
  rw [genYC, ← map_pow, TwoSidedIdeal.Quotient.coe_mkRingHom,
    TwoSidedIdeal.Quotient.eq_zero_iff_mem]
  exact TwoSidedIdeal.subset_span
    (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))

@[simp]
theorem altProd_genXC_genYC_pred :
    altProd (genXC n R) (genYC n R) (n - 1) = 0 := by
  rw [genXC, genYC, ← map_altProd, ← single_altWordBool,
    TwoSidedIdeal.Quotient.coe_mkRingHom, TwoSidedIdeal.Quotient.eq_zero_iff_mem]
  exact TwoSidedIdeal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _))

theorem commute_coeffC_genXC (r : R) : Commute (coeffC n R r) (genXC n R) := by
  rw [coeffC, genXC, RingHom.comp_apply, Commute, SemiconjBy, ← map_mul, ← map_mul]
  congr 1
  simp [freeGenX, MonoidAlgebra.singleOneRingHom, MonoidAlgebra.single_mul_single]

theorem commute_coeffC_genYC (r : R) : Commute (coeffC n R r) (genYC n R) := by
  rw [coeffC, genYC, RingHom.comp_apply, Commute, SemiconjBy, ← map_mul, ← map_mul]
  congr 1
  simp [freeGenY, MonoidAlgebra.singleOneRingHom, MonoidAlgebra.single_mul_single]

/-- Universal property of $C_n(R)$: lift a ring homomorphism `φ : R →+* S` and images
`x, y : S` commuting with `φ` and satisfying $x^2 = 0$, $\mathrm{altProd}\,x\,y\,(n-1) = 0$,
$y^2 = 0$ to `AltQuotRingC n R →+* S`. -/
noncomputable def liftC {S : Type*} [Ring S] (φ : R →+* S) (x y : S)
    (hφx : ∀ r : R, Commute (φ r) x) (hφy : ∀ r : R, Commute (φ r) y)
    (hx2 : x ^ 2 = 0) (halt : altProd x y (n - 1) = 0) (hy2 : y ^ 2 = 0) :
    AltQuotRingC n R →+* S :=
  let ψ := liftFreeTwo φ x y hφx hφy
  have hker : ∀ a ∈ idealC n R, ψ a = 0 := fun a ha ↦
    (TwoSidedIdeal.mem_ker ψ.toNonUnitalRingHom).mp <|
      TwoSidedIdeal.span_le.mpr (by
        rintro z (rfl | rfl | rfl) <;>
          refine (TwoSidedIdeal.mem_ker ψ.toNonUnitalRingHom).mpr ?_
        · change ψ (freeGenX R ^ 2) = 0
          rw [map_pow, liftFreeTwo_freeGenX]
          exact hx2
        · change ψ (MonoidAlgebra.single (altWordBool (n - 1)) (1 : R)) = 0
          rw [single_altWordBool, map_altProd, liftFreeTwo_freeGenX, liftFreeTwo_freeGenY]
          exact halt
        · change ψ (freeGenY R ^ 2) = 0
          rw [map_pow, liftFreeTwo_freeGenY]
          exact hy2) ha
  let g := TwoSidedIdeal.Quotient.lift (idealC n R) ψ.toNonUnitalRingHom hker
  { toFun := g
    map_one' := by
      change g 1 = 1
      rw [← TwoSidedIdeal.Quotient.mk_one, TwoSidedIdeal.Quotient.lift_mk]
      exact map_one ψ
    map_mul' := g.map_mul'
    map_zero' := g.map_zero'
    map_add' := g.map_add' }

@[simp]
theorem liftC_coeffC {S : Type*} [Ring S] (φ : R →+* S) (x y : S)
    (hφx : ∀ r : R, Commute (φ r) x) (hφy : ∀ r : R, Commute (φ r) y)
    (hx2 : x ^ 2 = 0) (halt : altProd x y (n - 1) = 0) (hy2 : y ^ 2 = 0) (r : R) :
    liftC φ x y hφx hφy hx2 halt hy2 (coeffC n R r) = φ r := by
  rw [coeffC, RingHom.comp_apply, TwoSidedIdeal.Quotient.coe_mkRingHom]
  exact (TwoSidedIdeal.Quotient.lift_mk _ _ _ _).trans (liftFreeTwo_single_one φ x y hφx hφy r)

@[simp]
theorem liftC_genXC {S : Type*} [Ring S] (φ : R →+* S) (x y : S)
    (hφx : ∀ r : R, Commute (φ r) x) (hφy : ∀ r : R, Commute (φ r) y)
    (hx2 : x ^ 2 = 0) (halt : altProd x y (n - 1) = 0) (hy2 : y ^ 2 = 0) :
    liftC φ x y hφx hφy hx2 halt hy2 (genXC n R) = x := by
  rw [genXC, TwoSidedIdeal.Quotient.coe_mkRingHom]
  exact (TwoSidedIdeal.Quotient.lift_mk _ _ _ _).trans (liftFreeTwo_freeGenX φ x y hφx hφy)

@[simp]
theorem liftC_genYC {S : Type*} [Ring S] (φ : R →+* S) (x y : S)
    (hφx : ∀ r : R, Commute (φ r) x) (hφy : ∀ r : R, Commute (φ r) y)
    (hx2 : x ^ 2 = 0) (halt : altProd x y (n - 1) = 0) (hy2 : y ^ 2 = 0) :
    liftC φ x y hφx hφy hx2 halt hy2 (genYC n R) = y := by
  rw [genYC, TwoSidedIdeal.Quotient.coe_mkRingHom]
  exact (TwoSidedIdeal.Quotient.lift_mk _ _ _ _).trans (liftFreeTwo_freeGenY φ x y hφx hφy)

/-- Induction principle for $C_n(R)$ from scalars `coeffC` and generators `genXC`, `genYC`. -/
@[elab_as_elim]
theorem altQuotRingC_induction {P : AltQuotRingC n R → Prop}
    (hcoeff : ∀ r : R, P (coeffC n R r))
    (hadd : ∀ a b : AltQuotRingC n R, P a → P b → P (a + b))
    (hmulX : ∀ a : AltQuotRingC n R, P a → P (a * genXC n R))
    (hmulY : ∀ a : AltQuotRingC n R, P a → P (a * genYC n R))
    (a : AltQuotRingC n R) : P a := by
  induction a using TwoSidedIdeal.Quotient.induction_on with | h F =>
  rw [← TwoSidedIdeal.Quotient.coe_mkRingHom]
  induction F using monoidAlgebra_freeTwo_induction with
  | hcoeff r => exact hcoeff r
  | hadd F₁ F₂ h₁ h₂ => rw [map_add]; exact hadd _ _ h₁ h₂
  | hmulX F hF => rw [map_mul]; exact hmulX _ hF
  | hmulY F hF => rw [map_mul]; exact hmulY _ hF

/-- Ring homomorphisms out of $C_n(R)$ are uniquely determined on scalars, `genXC`, and
`genYC`. -/
theorem altQuotRingC_hom_ext {S : Type*} [Ring S] {f g : AltQuotRingC n R →+* S}
    (hcoeff : ∀ r : R, f (coeffC n R r) = g (coeffC n R r))
    (hX : f (genXC n R) = g (genXC n R))
    (hY : f (genYC n R) = g (genYC n R)) : f = g := by
  ext a
  induction a using altQuotRingC_induction with
  | hcoeff r => exact hcoeff r
  | hadd a b ha hb => rw [map_add, map_add, ha, hb]
  | hmulX a ha => rw [map_mul, map_mul, ha, hX]
  | hmulY a ha => rw [map_mul, map_mul, ha, hY]

end AltQuotRingCAPI

end PresentationRings

/-! ### Matrix subrings $T_{n,m}(R)$, $S_{n,m}(R)$, $U_n(R)$ -/

section MatrixSubrings

private lemma sum_Icc_upper_mul {N : ℕ} {R : Type*} [Ring R]
    {A B : Matrix (Fin N) (Fin N) R} (hA : A.IsUpperTriangular) (hB : B.IsUpperTriangular)
    (a b : Fin N) :
    (A * B) a b = ∑ k ∈ Finset.Icc a b, A a k * B k b := by
  rw [Matrix.mul_apply, ← Finset.sum_subset (Finset.subset_univ (Finset.Icc a b))]
  intro k _ hk
  simp only [Finset.mem_Icc, not_and_or, not_le] at hk
  rcases hk with hka | hbk
  · rw [hA hka, zero_mul]
  · rw [hB hbk, mul_zero]

private lemma diagonal_entry_eq_of_diff {N : ℕ} {R : Type*} [Ring R] (r : R)
    {i j i' j' : Fin N} (hij : i ≤ j) (hi'j' : i' ≤ j') (hdiff : j.1 - i.1 = j'.1 - i'.1) :
    Matrix.diagonal (fun _ : Fin N ↦ r) i j = Matrix.diagonal (fun _ : Fin N ↦ r) i' j' := by
  have hij' : i = j ↔ i' = j' := by
    simp only [Fin.ext_iff]
    have h1 : i.1 ≤ j.1 := hij
    have h2 : i'.1 ≤ j'.1 := hi'j'
    omega
  by_cases h : i = j
  · rw [h, hij'.mp h, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
  · rw [Matrix.diagonal_apply_ne _ h, Matrix.diagonal_apply_ne _ (mt hij'.mpr h)]

private lemma block_mul_toeplitz {N : ℕ} {R : Type*} [Ring R]
    {A B : Matrix (Fin N) (Fin N) R} (hA : A.IsUpperTriangular) (hB : B.IsUpperTriangular)
    (L U : ℕ)
    (hAt : ∀ i j i' j' : Fin N, L ≤ i.1 → i ≤ j → j.1 < U →
      L ≤ i'.1 → i' ≤ j' → j'.1 < U → j.1 - i.1 = j'.1 - i'.1 → A i j = A i' j')
    (hBt : ∀ i j i' j' : Fin N, L ≤ i.1 → i ≤ j → j.1 < U →
      L ≤ i'.1 → i' ≤ j' → j'.1 < U → j.1 - i.1 = j'.1 - i'.1 → B i j = B i' j')
    {i j i' j' : Fin N} (hLi : L ≤ i.1) (hij : i ≤ j) (hjU : j.1 < U)
    (hLi' : L ≤ i'.1) (hi'j' : i' ≤ j') (hj'U : j'.1 < U)
    (hdiff : j.1 - i.1 = j'.1 - i'.1) :
    (A * B) i j = (A * B) i' j' := by
  rw [sum_Icc_upper_mul hA hB i j, sum_Icc_upper_mul hA hB i' j']
  refine Finset.sum_bij
    (fun k hk ↦ ⟨k.1 - i.1 + i'.1, by
      simp only [Finset.mem_Icc, Fin.le_iff_val_le_val] at hk; have := j'.isLt; omega⟩)
    (fun k hk ↦ by simp only [Finset.mem_Icc, Fin.le_iff_val_le_val] at hk ⊢; omega)
    (fun k₁ hk₁ k₂ hk₂ heq ↦ by
      simp only [Finset.mem_Icc, Fin.le_iff_val_le_val] at hk₁ hk₂
      have hval : k₁.1 - i.1 + i'.1 = k₂.1 - i.1 + i'.1 := congrArg Fin.val heq
      ext; omega)
    (fun k' hk' ↦ by
      simp only [Finset.mem_Icc, Fin.le_iff_val_le_val] at hk'
      exact ⟨⟨k'.1 - i'.1 + i.1, by have := j.isLt; omega⟩,
        by simp only [Finset.mem_Icc, Fin.le_iff_val_le_val]; omega, by ext; dsimp; omega⟩)
    (fun k hk ↦ by
      simp only [Finset.mem_Icc, Fin.le_iff_val_le_val] at hk
      let k' : Fin N := ⟨k.1 - i.1 + i'.1, by have := j'.isLt; omega⟩
      have hik : i ≤ k := Fin.le_iff_val_le_val.mpr hk.1
      have hkj : k ≤ j := Fin.le_iff_val_le_val.mpr hk.2
      have hik' : i' ≤ k' := Fin.le_iff_val_le_val.mpr (by dsimp [k']; omega)
      have hkj' : k' ≤ j' := Fin.le_iff_val_le_val.mpr (by dsimp [k']; omega)
      have hLk : L ≤ k.1 := le_trans hLi hk.1
      have hLk' : L ≤ k'.1 := by dsimp [k']; omega
      have hkU : k.1 < U := lt_of_le_of_lt hk.2 hjU
      have hk'U : k'.1 < U := by dsimp [k']; omega
      rw [hAt i k i' k' hLi hik hkU hLi' hik' hk'U (by dsimp [k']; omega),
        hBt k j k' j' hLk hkj hjU hLk' hkj' hj'U (by dsimp [k']; omega)])

private lemma diagonal_mem_blockToeplitzSubringT_carrier (n m : ℕ) (R : Type*) [Ring R] (r : R) :
    let d := Matrix.diagonal (fun _ : Fin (n + m) ↦ r)
    d.IsUpperTriangular ∧
    (∀ i j : Fin (n + m), d i i = d j j) ∧
    (∀ i j : Fin (n + m), i.1 < n → n ≤ j.1 → d i j = 0) ∧
    (∀ i j i' j' : Fin (n + m), i ≤ j → j.1 < n → i' ≤ j' → j'.1 < n →
      j.1 - i.1 = j'.1 - i'.1 → d i j = d i' j') ∧
    (∀ i j i' j' : Fin (n + m), n ≤ i.1 → i ≤ j → n ≤ i'.1 → i' ≤ j' →
      j.1 - i.1 = j'.1 - i'.1 → d i j = d i' j') :=
  ⟨Matrix.blockTriangular_diagonal _, fun _ _ ↦ by simp,
    fun _ _ _ _ ↦ Matrix.diagonal_apply_ne _ (fun h ↦ by have := congrArg Fin.val h; omega),
    fun _ _ _ _ hij _ hi'j' _ hdiff ↦ diagonal_entry_eq_of_diff r hij hi'j' hdiff,
    fun _ _ _ _ _ hij _ hi'j' hdiff ↦ diagonal_entry_eq_of_diff r hij hi'j' hdiff⟩

/-- The block upper-Toeplitz subring $T_{n,m}(R) \le T_{n+m}(R)$, consisting of block-diagonal
pairs of an $n \times n$ upper-Toeplitz matrix and an $m \times m$ upper-Toeplitz matrix sharing
the same diagonal scalar. -/
def blockToeplitzSubringT (n m : ℕ) (R : Type*) [Ring R] :
    Subring (Matrix (Fin (n + m)) (Fin (n + m)) R) where
  carrier := {M |
    M.IsUpperTriangular ∧
    (∀ i j : Fin (n + m), M i i = M j j) ∧
    (∀ i j : Fin (n + m), i.1 < n → n ≤ j.1 → M i j = 0) ∧
    (∀ i j i' j' : Fin (n + m), i ≤ j → j.1 < n → i' ≤ j' → j'.1 < n →
      j.1 - i.1 = j'.1 - i'.1 → M i j = M i' j') ∧
    (∀ i j i' j' : Fin (n + m), n ≤ i.1 → i ≤ j → n ≤ i'.1 → i' ≤ j' →
      j.1 - i.1 = j'.1 - i'.1 → M i j = M i' j')}
  zero_mem' := ⟨Matrix.blockTriangular_zero, fun _ _ ↦ rfl, fun _ _ _ _ ↦ rfl,
    fun _ _ _ _ _ _ _ _ _ ↦ rfl, fun _ _ _ _ _ _ _ _ _ ↦ rfl⟩
  one_mem' := by
    simpa [Matrix.diagonal_one] using diagonal_mem_blockToeplitzSubringT_carrier n m R 1
  add_mem' {A B} hA hB := ⟨hA.1.add hB.1, fun i j ↦ by simp [hA.2.1 i j, hB.2.1 i j],
    fun i j hi hj ↦ by simp [hA.2.2.1 i j hi hj, hB.2.2.1 i j hi hj],
    fun i j i' j' hij hjn hi'j' hj'n hdiff ↦ by
      simp [Matrix.add_apply, hA.2.2.2.1 i j i' j' hij hjn hi'j' hj'n hdiff,
        hB.2.2.2.1 i j i' j' hij hjn hi'j' hj'n hdiff],
    fun i j i' j' hni hij hni' hi'j' hdiff ↦ by
      simp [Matrix.add_apply, hA.2.2.2.2 i j i' j' hni hij hni' hi'j' hdiff,
        hB.2.2.2.2 i j i' j' hni hij hni' hi'j' hdiff]⟩
  neg_mem' {A} hA := ⟨hA.1.neg, fun i j ↦ by simp [hA.2.1 i j],
    fun i j hi hj ↦ by simp [hA.2.2.1 i j hi hj],
    fun i j i' j' hij hjn hi'j' hj'n hdiff ↦ by
      simp [Matrix.neg_apply, hA.2.2.2.1 i j i' j' hij hjn hi'j' hj'n hdiff],
    fun i j i' j' hni hij hni' hi'j' hdiff ↦ by
      simp [Matrix.neg_apply, hA.2.2.2.2 i j i' j' hni hij hni' hi'j' hdiff]⟩
  mul_mem' {A B} hA hB := by
    refine ⟨hA.1.mul hB.1, fun i j ↦ ?_, fun i j hi hj ↦ ?_, ?_, ?_⟩
    · rw [Matrix.mul_apply_diag_of_isUpperTriangular hA.1 hB.1,
        Matrix.mul_apply_diag_of_isUpperTriangular hA.1 hB.1, hA.2.1 i j, hB.2.1 i j]
    · rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hk : k.1 < n
      · rw [hB.2.2.1 k j hk hj, mul_zero]
      · rw [hA.2.2.1 i k hi (not_lt.mp hk), zero_mul]
    · intro i j i' j' hij hjn hi'j' hj'n hdiff
      exact block_mul_toeplitz hA.1 hB.1 0 n
        (fun a b a' b' _ hab hbn _ ha'b' hb'n hd ↦ hA.2.2.2.1 a b a' b' hab hbn ha'b' hb'n hd)
        (fun a b a' b' _ hab hbn _ ha'b' hb'n hd ↦ hB.2.2.2.1 a b a' b' hab hbn ha'b' hb'n hd)
        (Nat.zero_le _) hij hjn (Nat.zero_le _) hi'j' hj'n hdiff
    · intro i j i' j' hni hij hni' hi'j' hdiff
      exact block_mul_toeplitz hA.1 hB.1 n (n + m)
        (fun a b a' b' ha hab _ ha' ha'b' _ hd ↦ hA.2.2.2.2 a b a' b' ha hab ha' ha'b' hd)
        (fun a b a' b' ha hab _ ha' ha'b' _ hd ↦ hB.2.2.2.2 a b a' b' ha hab ha' ha'b' hd)
        hni hij j.isLt hni' hi'j' j'.isLt hdiff

theorem blockToeplitzSubringT_def (n m : ℕ) (R : Type*) [Ring R] :
    (blockToeplitzSubringT n m R : Set (Matrix (Fin (n + m)) (Fin (n + m)) R)) = {M |
      M.IsUpperTriangular ∧
      (∀ i j : Fin (n + m), M i i = M j j) ∧
      (∀ i j : Fin (n + m), i.1 < n → n ≤ j.1 → M i j = 0) ∧
      (∀ i j i' j' : Fin (n + m), i ≤ j → j.1 < n → i' ≤ j' → j'.1 < n →
        j.1 - i.1 = j'.1 - i'.1 → M i j = M i' j') ∧
      (∀ i j i' j' : Fin (n + m), n ≤ i.1 → i ≤ j → n ≤ i'.1 → i' ≤ j' →
        j.1 - i.1 = j'.1 - i'.1 → M i j = M i' j')} := by rfl

@[simp]
theorem mem_blockToeplitzSubringT {n m : ℕ} {R : Type*} [Ring R]
    {M : Matrix (Fin (n + m)) (Fin (n + m)) R} :
    M ∈ blockToeplitzSubringT n m R ↔
      M.IsUpperTriangular ∧
      (∀ i j : Fin (n + m), M i i = M j j) ∧
      (∀ i j : Fin (n + m), i.1 < n → n ≤ j.1 → M i j = 0) ∧
      (∀ i j i' j' : Fin (n + m), i ≤ j → j.1 < n → i' ≤ j' → j'.1 < n →
        j.1 - i.1 = j'.1 - i'.1 → M i j = M i' j') ∧
      (∀ i j i' j' : Fin (n + m), n ≤ i.1 → i ≤ j → n ≤ i'.1 → i' ≤ j' →
        j.1 - i.1 = j'.1 - i'.1 → M i j = M i' j') := by rfl

theorem blockToeplitzSubringT_le_upperTriangularSubring (n m : ℕ) (R : Type*) [Ring R] :
    blockToeplitzSubringT n m R ≤ Matrix.upperTriangularSubring (Fin (n + m)) R :=
  fun _ hM ↦ Matrix.mem_upperTriangularSubring.mpr hM.1

private lemma diagonal_mem_overlapToeplitzSubringS_carrier (n m : ℕ) (R : Type*) [Ring R] (r : R) :
    let d := Matrix.diagonal (fun _ : Fin (n + m - 1) ↦ r)
    d.IsUpperTriangular ∧
    (∀ i j : Fin (n + m - 1), d i i = d j j) ∧
    (∀ i j i' j' : Fin (n + m - 1), i ≤ j → j.1 < n → i' ≤ j' → j'.1 < n →
      j.1 - i.1 = j'.1 - i'.1 → d i j = d i' j') ∧
    (∀ i j i' j' : Fin (n + m - 1), n - 1 ≤ i.1 → i ≤ j → n - 1 ≤ i'.1 → i' ≤ j' →
      j.1 - i.1 = j'.1 - i'.1 → d i j = d i' j') :=
  ⟨Matrix.blockTriangular_diagonal _, fun _ _ ↦ by simp,
    fun _ _ _ _ hij _ hi'j' _ hdiff ↦ diagonal_entry_eq_of_diff r hij hi'j' hdiff,
    fun _ _ _ _ _ hij _ hi'j' hdiff ↦ diagonal_entry_eq_of_diff r hij hi'j' hdiff⟩

/-- Wang's overlapping upper-Toeplitz subring $S_{n,m}(R) \le T_{n+m-1}(R)$, with an $n \times n$
top-left upper-Toeplitz block and an $m \times m$ bottom-right upper-Toeplitz block overlapping at
$(n - 1, n - 1)$ and arbitrary top-right $(n - 1) \times (m - 1)$ entries. -/
def overlapToeplitzSubringS (n m : ℕ) (R : Type*) [Ring R] :
    Subring (Matrix (Fin (n + m - 1)) (Fin (n + m - 1)) R) where
  carrier := {M |
    M.IsUpperTriangular ∧
    (∀ i j : Fin (n + m - 1), M i i = M j j) ∧
    (∀ i j i' j' : Fin (n + m - 1), i ≤ j → j.1 < n → i' ≤ j' → j'.1 < n →
      j.1 - i.1 = j'.1 - i'.1 → M i j = M i' j') ∧
    (∀ i j i' j' : Fin (n + m - 1), n - 1 ≤ i.1 → i ≤ j → n - 1 ≤ i'.1 → i' ≤ j' →
      j.1 - i.1 = j'.1 - i'.1 → M i j = M i' j')}
  zero_mem' := ⟨Matrix.blockTriangular_zero, fun _ _ ↦ rfl,
    fun _ _ _ _ _ _ _ _ _ ↦ rfl, fun _ _ _ _ _ _ _ _ _ ↦ rfl⟩
  one_mem' := by
    simpa [Matrix.diagonal_one] using diagonal_mem_overlapToeplitzSubringS_carrier n m R 1
  add_mem' {A B} hA hB := ⟨hA.1.add hB.1, fun i j ↦ by simp [hA.2.1 i j, hB.2.1 i j],
    fun i j i' j' hij hjn hi'j' hj'n hdiff ↦ by
      simp [Matrix.add_apply, hA.2.2.1 i j i' j' hij hjn hi'j' hj'n hdiff,
        hB.2.2.1 i j i' j' hij hjn hi'j' hj'n hdiff],
    fun i j i' j' hni hij hni' hi'j' hdiff ↦ by
      simp [Matrix.add_apply, hA.2.2.2 i j i' j' hni hij hni' hi'j' hdiff,
        hB.2.2.2 i j i' j' hni hij hni' hi'j' hdiff]⟩
  neg_mem' {A} hA := ⟨hA.1.neg, fun i j ↦ by simp [hA.2.1 i j],
    fun i j i' j' hij hjn hi'j' hj'n hdiff ↦ by
      simp [Matrix.neg_apply, hA.2.2.1 i j i' j' hij hjn hi'j' hj'n hdiff],
    fun i j i' j' hni hij hni' hi'j' hdiff ↦ by
      simp [Matrix.neg_apply, hA.2.2.2 i j i' j' hni hij hni' hi'j' hdiff]⟩
  mul_mem' {A B} hA hB := by
    refine ⟨hA.1.mul hB.1, fun i j ↦ ?_, ?_, ?_⟩
    · rw [Matrix.mul_apply_diag_of_isUpperTriangular hA.1 hB.1,
        Matrix.mul_apply_diag_of_isUpperTriangular hA.1 hB.1, hA.2.1 i j, hB.2.1 i j]
    · intro i j i' j' hij hjn hi'j' hj'n hdiff
      exact block_mul_toeplitz hA.1 hB.1 0 n
        (fun a b a' b' _ hab hbn _ ha'b' hb'n hd ↦ hA.2.2.1 a b a' b' hab hbn ha'b' hb'n hd)
        (fun a b a' b' _ hab hbn _ ha'b' hb'n hd ↦ hB.2.2.1 a b a' b' hab hbn ha'b' hb'n hd)
        (Nat.zero_le _) hij hjn (Nat.zero_le _) hi'j' hj'n hdiff
    · intro i j i' j' hni hij hni' hi'j' hdiff
      exact block_mul_toeplitz hA.1 hB.1 (n - 1) (n + m - 1)
        (fun a b a' b' ha hab _ ha' ha'b' _ hd ↦ hA.2.2.2 a b a' b' ha hab ha' ha'b' hd)
        (fun a b a' b' ha hab _ ha' ha'b' _ hd ↦ hB.2.2.2 a b a' b' ha hab ha' ha'b' hd)
        hni hij j.isLt hni' hi'j' j'.isLt hdiff

theorem overlapToeplitzSubringS_def (n m : ℕ) (R : Type*) [Ring R] :
    (overlapToeplitzSubringS n m R : Set (Matrix (Fin (n + m - 1)) (Fin (n + m - 1)) R)) = {M |
      M.IsUpperTriangular ∧
      (∀ i j : Fin (n + m - 1), M i i = M j j) ∧
      (∀ i j i' j' : Fin (n + m - 1), i ≤ j → j.1 < n → i' ≤ j' → j'.1 < n →
        j.1 - i.1 = j'.1 - i'.1 → M i j = M i' j') ∧
      (∀ i j i' j' : Fin (n + m - 1), n - 1 ≤ i.1 → i ≤ j → n - 1 ≤ i'.1 → i' ≤ j' →
        j.1 - i.1 = j'.1 - i'.1 → M i j = M i' j')} := by rfl

@[simp]
theorem mem_overlapToeplitzSubringS {n m : ℕ} {R : Type*} [Ring R]
    {M : Matrix (Fin (n + m - 1)) (Fin (n + m - 1)) R} :
    M ∈ overlapToeplitzSubringS n m R ↔
      M.IsUpperTriangular ∧
      (∀ i j : Fin (n + m - 1), M i i = M j j) ∧
      (∀ i j i' j' : Fin (n + m - 1), i ≤ j → j.1 < n → i' ≤ j' → j'.1 < n →
        j.1 - i.1 = j'.1 - i'.1 → M i j = M i' j') ∧
      (∀ i j i' j' : Fin (n + m - 1), n - 1 ≤ i.1 → i ≤ j → n - 1 ≤ i'.1 → i' ≤ j' →
        j.1 - i.1 = j'.1 - i'.1 → M i j = M i' j') := by rfl

theorem overlapToeplitzSubringS_le_upperTriangularSubring (n m : ℕ) (R : Type*) [Ring R] :
    overlapToeplitzSubringS n m R ≤ Matrix.upperTriangularSubring (Fin (n + m - 1)) R :=
  fun _ hM ↦ Matrix.mem_upperTriangularSubring.mpr hM.1

private lemma diagonal_mem_periodicToeplitzSubringU_carrier (n : ℕ) (R : Type*) [Ring R] (r : R) :
    let d := Matrix.diagonal (fun _ : Fin n ↦ r)
    d.IsUpperTriangular ∧
    (∀ i j : Fin n, d i i = d j j) ∧
    (∀ i j i' j' : Fin n, i ≤ j → i' ≤ j' → j.1 - i.1 = j'.1 - i'.1 →
      i.1 % 2 = i'.1 % 2 → d i j = d i' j') :=
  ⟨Matrix.blockTriangular_diagonal _, fun _ _ ↦ by simp,
    fun _ _ _ _ hij hi'j' hdiff _ ↦ diagonal_entry_eq_of_diff r hij hi'j' hdiff⟩

/-- The parity-$2$ periodic upper-Toeplitz subring $U_n(R) \le T_n(R)$, consisting of
upper-triangular matrices with constant main diagonal whose $(i, j)$ entry depends only on
$j - i$ and $i \bmod 2$. -/
def periodicToeplitzSubringU (n : ℕ) (R : Type*) [Ring R] :
    Subring (Matrix (Fin n) (Fin n) R) where
  carrier := {M |
    M.IsUpperTriangular ∧
    (∀ i j : Fin n, M i i = M j j) ∧
    (∀ i j i' j' : Fin n, i ≤ j → i' ≤ j' → j.1 - i.1 = j'.1 - i'.1 →
      i.1 % 2 = i'.1 % 2 → M i j = M i' j')}
  zero_mem' := ⟨Matrix.blockTriangular_zero, fun _ _ ↦ rfl, fun _ _ _ _ _ _ _ _ ↦ rfl⟩
  one_mem' := by
    simpa [Matrix.diagonal_one] using diagonal_mem_periodicToeplitzSubringU_carrier n R 1
  add_mem' {A B} hA hB := ⟨hA.1.add hB.1, fun i j ↦ by simp [hA.2.1 i j, hB.2.1 i j],
    fun i j i' j' hij hi'j' hdiff hmod ↦ by
      simp [Matrix.add_apply, hA.2.2 i j i' j' hij hi'j' hdiff hmod,
        hB.2.2 i j i' j' hij hi'j' hdiff hmod]⟩
  neg_mem' {A} hA := ⟨hA.1.neg, fun i j ↦ by simp [hA.2.1 i j],
    fun i j i' j' hij hi'j' hdiff hmod ↦ by
      simp [Matrix.neg_apply, hA.2.2 i j i' j' hij hi'j' hdiff hmod]⟩
  mul_mem' {A B} hA hB := by
    refine ⟨hA.1.mul hB.1, fun i j ↦ ?_, fun i j i' j' hij hi'j' hdiff hmod ↦ ?_⟩
    · rw [Matrix.mul_apply_diag_of_isUpperTriangular hA.1 hB.1,
        Matrix.mul_apply_diag_of_isUpperTriangular hA.1 hB.1, hA.2.1 i j, hB.2.1 i j]
    · rw [sum_Icc_upper_mul hA.1 hB.1 i j, sum_Icc_upper_mul hA.1 hB.1 i' j']
      refine Finset.sum_bij
        (fun k hk ↦ ⟨k.1 - i.1 + i'.1, by
          simp only [Finset.mem_Icc, Fin.le_iff_val_le_val] at hk; have := j'.isLt; omega⟩)
        (fun k hk ↦ by simp only [Finset.mem_Icc, Fin.le_iff_val_le_val] at hk ⊢; omega)
        (fun k₁ hk₁ k₂ hk₂ heq ↦ by
          simp only [Finset.mem_Icc, Fin.le_iff_val_le_val] at hk₁ hk₂
          have hval : k₁.1 - i.1 + i'.1 = k₂.1 - i.1 + i'.1 := congrArg Fin.val heq
          ext; omega)
        (fun k' hk' ↦ by
          simp only [Finset.mem_Icc, Fin.le_iff_val_le_val] at hk'
          exact ⟨⟨k'.1 - i'.1 + i.1, by have := j.isLt; omega⟩,
            by simp only [Finset.mem_Icc, Fin.le_iff_val_le_val]; omega, by ext; dsimp; omega⟩)
        (fun k hk ↦ by
          simp only [Finset.mem_Icc, Fin.le_iff_val_le_val] at hk
          let k' : Fin n := ⟨k.1 - i.1 + i'.1, by have := j'.isLt; omega⟩
          have hik : i ≤ k := Fin.le_iff_val_le_val.mpr hk.1
          have hkj : k ≤ j := Fin.le_iff_val_le_val.mpr hk.2
          have hik' : i' ≤ k' := Fin.le_iff_val_le_val.mpr (by dsimp [k']; omega)
          have hkj' : k' ≤ j' := Fin.le_iff_val_le_val.mpr (by dsimp [k']; omega)
          have hkmod : k.1 % 2 = k'.1 % 2 := by dsimp [k']; omega
          rw [hA.2.2 i k i' k' hik hik' (by dsimp [k']; omega) hmod,
            hB.2.2 k j k' j' hkj hkj' (by dsimp [k']; omega) hkmod])

theorem periodicToeplitzSubringU_def (n : ℕ) (R : Type*) [Ring R] :
    (periodicToeplitzSubringU n R : Set (Matrix (Fin n) (Fin n) R)) = {M |
      M.IsUpperTriangular ∧
      (∀ i j : Fin n, M i i = M j j) ∧
      (∀ i j i' j' : Fin n, i ≤ j → i' ≤ j' → j.1 - i.1 = j'.1 - i'.1 →
        i.1 % 2 = i'.1 % 2 → M i j = M i' j')} := by rfl

@[simp]
theorem mem_periodicToeplitzSubringU {n : ℕ} {R : Type*} [Ring R]
    {M : Matrix (Fin n) (Fin n) R} :
    M ∈ periodicToeplitzSubringU n R ↔
      M.IsUpperTriangular ∧
      (∀ i j : Fin n, M i i = M j j) ∧
      (∀ i j i' j' : Fin n, i ≤ j → i' ≤ j' → j.1 - i.1 = j'.1 - i'.1 →
        i.1 % 2 = i'.1 % 2 → M i j = M i' j') := by rfl

theorem periodicToeplitzSubringU_le_upperTriangularSubring (n : ℕ) (R : Type*) [Ring R] :
    periodicToeplitzSubringU n R ≤ Matrix.upperTriangularSubring (Fin n) R :=
  fun _ hM ↦ Matrix.mem_upperTriangularSubring.mpr hM.1

section ConstDiagSubringAPI

private def diagZeroHomOfTri {N : ℕ} [NeZero N] {R : Type*} [Ring R]
    (K : Subring (Matrix (Fin N) (Fin N) R))
    (hK_tri : K ≤ Matrix.upperTriangularSubring (Fin N) R) : K →+* R where
  toFun M := M.1 0 0
  map_one' := Matrix.one_apply_eq 0
  map_mul' A B := Matrix.mul_apply_diag_of_isUpperTriangular
    (Matrix.mem_upperTriangularSubring.mp (hK_tri A.2))
    (Matrix.mem_upperTriangularSubring.mp (hK_tri B.2)) 0
  map_zero' := rfl
  map_add' _ _ := rfl

private def scalarDiagHomOfMem {N : ℕ} {R : Type*} [Ring R]
    (K : Subring (Matrix (Fin N) (Fin N) R))
    (hK_scalar : ∀ r : R, Matrix.diagonal (fun _ : Fin N ↦ r) ∈ K) : R →+* K where
  toFun r := ⟨Matrix.diagonal (fun _ ↦ r), hK_scalar r⟩
  map_one' := Subtype.ext Matrix.diagonal_one
  map_mul' _ _ := Subtype.ext (Matrix.diagonal_mul_diagonal _ _).symm
  map_zero' := Subtype.ext Matrix.diagonal_zero
  map_add' _ _ := Subtype.ext (Matrix.diagonal_add _ _).symm

private lemma isUnit_of_constDiagSubring_iff {N : ℕ} [NeZero N] {R : Type*} [Ring R]
    (K : Subring (Matrix (Fin N) (Fin N) R))
    (hK_tri : K ≤ Matrix.upperTriangularSubring (Fin N) R)
    (hK_diag : ∀ M ∈ K, ∀ i j : Fin N, M i i = M j j)
    (hK_scalar : ∀ r : R, Matrix.diagonal (fun _ : Fin N ↦ r) ∈ K)
    {M : K} :
    IsUnit M ↔ IsUnit (M.1 0 0) := by
  constructor
  · intro hM
    exact hM.map (diagZeroHomOfTri K hK_tri)
  · intro h0
    let u := h0.unit
    let D : K := scalarDiagHomOfMem K hK_scalar (u : R)
    let Dinv : K := scalarDiagHomOfMem K hK_scalar (↑u⁻¹ : R)
    have hDDinv : D * Dinv = 1 := by
      simp only [D, Dinv, ← map_mul, Units.mul_inv, map_one]
    have hDinvD : Dinv * D = 1 := by
      simp only [D, Dinv, ← map_mul, Units.inv_mul, map_one]
    have hDu : IsUnit D := ⟨⟨D, Dinv, hDDinv, hDinvD⟩, rfl⟩
    let N0 : K := 1 - Dinv * M
    have hN0 : N0.1 0 0 = 0 := by
      have hmul : (Dinv.1 * M.1) 0 0 = Dinv.1 0 0 * M.1 0 0 :=
        Matrix.mul_apply_diag_of_isUpperTriangular
          (Matrix.mem_upperTriangularSubring.mp (hK_tri Dinv.2))
          (Matrix.mem_upperTriangularSubring.mp (hK_tri M.2)) 0
      change (1 - Dinv.1 * M.1) 0 0 = 0
      rw [Matrix.sub_apply, Matrix.one_apply_eq, hmul]
      have hDinv0 : Dinv.1 0 0 = ↑u⁻¹ := Matrix.diagonal_apply_eq _ 0
      rw [hDinv0]
      exact sub_eq_zero.mpr (Units.inv_mul u).symm
    have hN0diag : ∀ i : Fin N, N0.1 i i = 0 := fun i ↦ by
      rw [hK_diag N0.1 N0.2 i 0, hN0]
    have hN0nil : IsNilpotent N0 := ⟨N, Subtype.ext (by
      simpa [Fintype.card_fin] using
        Matrix.pow_card_eq_zero_of_isUpperTriangular_of_diag_eq_zero
          (Matrix.mem_upperTriangularSubring.mp (hK_tri N0.2)) hN0diag)⟩
    have h1N : IsUnit (Dinv * M) := by simpa [N0] using hN0nil.isUnit_one_sub
    have hMeq : M = D * (Dinv * M) := by rw [← mul_assoc, hDDinv, one_mul]
    exact hMeq ▸ hDu.mul h1N

private lemma isGoodSubring_inclusion_of_constDiagSubring {N : ℕ} [NeZero N] {R : Type*} [Ring R]
    (K : Subring (Matrix (Fin N) (Fin N) R))
    (hK_tri : K ≤ Matrix.upperTriangularSubring (Fin N) R)
    (hK_diag : ∀ M ∈ K, ∀ i j : Fin N, M i i = M j j)
    (hK_scalar : ∀ r : R, Matrix.diagonal (fun _ : Fin N ↦ r) ∈ K) :
    IsGoodSubring (Subring.inclusion hK_tri).range := by
  rw [isGoodSubring_iff]
  rintro ⟨_, M, rfl⟩ hU
  have h0 : IsUnit (M.1 0 0) :=
    (isUnit_upperTriangularSubring_iff.mp hU) 0
  have hM : IsUnit M :=
    (isUnit_of_constDiagSubring_iff K hK_tri hK_diag hK_scalar).mpr h0
  exact hM.map (Subring.inclusion hK_tri).rangeRestrict

private lemma isUQRing_iff_of_constDiagSubring {N : ℕ} [NeZero N] {R : Type*} [Ring R]
    (K : Subring (Matrix (Fin N) (Fin N) R))
    (hK_tri : K ≤ Matrix.upperTriangularSubring (Fin N) R)
    (hK_diag : ∀ M ∈ K, ∀ i j : Fin N, M i i = M j j)
    (hK_scalar : ∀ r : R, Matrix.diagonal (fun _ : Fin N ↦ r) ∈ K) :
    IsUQRing K ↔ IsUQRing R := by
  constructor
  · intro hK
    let i := scalarDiagHomOfMem K hK_scalar
    let p := diagZeroHomOfTri K hK_tri
    have hpi : ∀ r : R, p (i r) = r := fun r ↦ Matrix.diagonal_apply_eq _ 0
    have hgood : IsGoodSubring i.range := by
      rw [isGoodSubring_iff]
      rintro ⟨_, r, rfl⟩ hr
      exact (by simpa [hpi r] using hr.map p : IsUnit r).map i.rangeRestrict
    have hRange : IsUQRing i.range := hgood.isUQRing
    let eqv : R ≃+* i.range :=
      { toFun := i.rangeRestrict
        invFun := fun s ↦ p s.1
        left_inv := hpi
        right_inv := fun s ↦ by rcases s with ⟨_, r, rfl⟩; exact Subtype.ext (congr_arg i (hpi r))
        map_mul' := map_mul i.rangeRestrict
        map_add' := map_add i.rangeRestrict }
    exact (isUQRing_ringEquiv_iff eqv).mpr hRange
  · intro hR
    let incl := Subring.inclusion hK_tri
    have hRange : IsUQRing incl.range :=
      (isGoodSubring_inclusion_of_constDiagSubring K hK_tri hK_diag hK_scalar).isUQRing
    let eqv : K ≃+* incl.range :=
      { toFun := incl.rangeRestrict
        invFun := fun x ↦ ⟨x.1.1, by
          rcases x.2 with ⟨M, hM⟩
          have hval : M.1 = x.1.1 := congr_arg Subtype.val hM
          exact hval ▸ M.2⟩
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun x ↦ by rcases x with ⟨_, M, rfl⟩; rfl
        map_mul' := fun x y ↦ map_mul incl.rangeRestrict x y
        map_add' := fun x y ↦ map_add incl.rangeRestrict x y }
    exact (isUQRing_ringEquiv_iff eqv).mpr hRange

theorem isUnit_blockToeplitzSubringT_iff {n m : ℕ} [NeZero n] {R : Type*} [Ring R]
    {M : blockToeplitzSubringT n m R} :
    IsUnit M ↔ IsUnit (M.1 0 0) := by
  have : NeZero (n + m) := ⟨by have := NeZero.ne n; omega⟩
  exact isUnit_of_constDiagSubring_iff (blockToeplitzSubringT n m R)
    (blockToeplitzSubringT_le_upperTriangularSubring n m R)
    (fun _ hM ↦ hM.2.1) (diagonal_mem_blockToeplitzSubringT_carrier n m R)

private lemma overlapSize_pos (n m : ℕ) [NeZero n] [NeZero m] : 0 < n + m - 1 := by
  have hn := NeZero.pos n
  have hm := NeZero.pos m
  omega

theorem isUnit_overlapToeplitzSubringS_iff {n m : ℕ} [NeZero n] [NeZero m] {R : Type*} [Ring R]
    {M : overlapToeplitzSubringS n m R} :
    IsUnit M ↔ IsUnit (M.1 ⟨0, by have := NeZero.pos n; have := NeZero.pos m; omega⟩
      ⟨0, by have := NeZero.pos n; have := NeZero.pos m; omega⟩) := by
  have : NeZero (n + m - 1) := ⟨(overlapSize_pos n m).ne'⟩
  exact isUnit_of_constDiagSubring_iff (overlapToeplitzSubringS n m R)
    (overlapToeplitzSubringS_le_upperTriangularSubring n m R)
    (fun _ hM ↦ hM.2.1) (diagonal_mem_overlapToeplitzSubringS_carrier n m R)

theorem isUnit_periodicToeplitzSubringU_iff {n : ℕ} [NeZero n] {R : Type*} [Ring R]
    {M : periodicToeplitzSubringU n R} :
    IsUnit M ↔ IsUnit (M.1 0 0) :=
  isUnit_of_constDiagSubring_iff (periodicToeplitzSubringU n R)
    (periodicToeplitzSubringU_le_upperTriangularSubring n R)
    (fun _ hM ↦ hM.2.1) (diagonal_mem_periodicToeplitzSubringU_carrier n R)

theorem isGoodSubring_blockToeplitzSubringT (n m : ℕ) [NeZero n] (R : Type*) [Ring R] :
    IsGoodSubring
      (Subring.inclusion (blockToeplitzSubringT_le_upperTriangularSubring n m R)).range := by
  have : NeZero (n + m) := ⟨by have := NeZero.ne n; omega⟩
  exact isGoodSubring_inclusion_of_constDiagSubring (blockToeplitzSubringT n m R)
    (blockToeplitzSubringT_le_upperTriangularSubring n m R)
    (fun _ hM ↦ hM.2.1) (diagonal_mem_blockToeplitzSubringT_carrier n m R)

theorem isGoodSubring_overlapToeplitzSubringS (n m : ℕ) [NeZero n] [NeZero m] (R : Type*)
    [Ring R] :
    IsGoodSubring
      (Subring.inclusion (overlapToeplitzSubringS_le_upperTriangularSubring n m R)).range := by
  have : NeZero (n + m - 1) := ⟨(overlapSize_pos n m).ne'⟩
  exact isGoodSubring_inclusion_of_constDiagSubring (overlapToeplitzSubringS n m R)
    (overlapToeplitzSubringS_le_upperTriangularSubring n m R)
    (fun _ hM ↦ hM.2.1) (diagonal_mem_overlapToeplitzSubringS_carrier n m R)

theorem isGoodSubring_periodicToeplitzSubringU (n : ℕ) [NeZero n] (R : Type*) [Ring R] :
    IsGoodSubring
      (Subring.inclusion (periodicToeplitzSubringU_le_upperTriangularSubring n R)).range :=
  isGoodSubring_inclusion_of_constDiagSubring (periodicToeplitzSubringU n R)
    (periodicToeplitzSubringU_le_upperTriangularSubring n R)
    (fun _ hM ↦ hM.2.1) (diagonal_mem_periodicToeplitzSubringU_carrier n R)

theorem isUQRing_blockToeplitzSubringT_iff {n m : ℕ} [NeZero n] {R : Type*} [Ring R] :
    IsUQRing (blockToeplitzSubringT n m R) ↔ IsUQRing R := by
  have : NeZero (n + m) := ⟨by have := NeZero.ne n; omega⟩
  exact isUQRing_iff_of_constDiagSubring (blockToeplitzSubringT n m R)
    (blockToeplitzSubringT_le_upperTriangularSubring n m R)
    (fun _ hM ↦ hM.2.1) (diagonal_mem_blockToeplitzSubringT_carrier n m R)

theorem isUQRing_overlapToeplitzSubringS_iff {n m : ℕ} [NeZero n] [NeZero m] {R : Type*}
    [Ring R] :
    IsUQRing (overlapToeplitzSubringS n m R) ↔ IsUQRing R := by
  have : NeZero (n + m - 1) := ⟨(overlapSize_pos n m).ne'⟩
  exact isUQRing_iff_of_constDiagSubring (overlapToeplitzSubringS n m R)
    (overlapToeplitzSubringS_le_upperTriangularSubring n m R)
    (fun _ hM ↦ hM.2.1) (diagonal_mem_overlapToeplitzSubringS_carrier n m R)

theorem isUQRing_periodicToeplitzSubringU_iff {n : ℕ} [NeZero n] {R : Type*} [Ring R] :
    IsUQRing (periodicToeplitzSubringU n R) ↔ IsUQRing R :=
  isUQRing_iff_of_constDiagSubring (periodicToeplitzSubringU n R)
    (periodicToeplitzSubringU_le_upperTriangularSubring n R)
    (fun _ hM ↦ hM.2.1) (diagonal_mem_periodicToeplitzSubringU_carrier n R)

end ConstDiagSubringAPI

end MatrixSubrings

end Papers.arxiv_2402_15455

end
