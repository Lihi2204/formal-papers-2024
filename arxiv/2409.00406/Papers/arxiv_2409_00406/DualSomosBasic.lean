module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. W. E. Harrow, A. N. W. Hone, "Casting
   more light in the shadows: dual Somos-5 sequences", arXiv:2409.00406 (v1),
   https://arxiv.org/abs/2409.00406. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.DualNumber
public import Mathlib.RingTheory.DualNumber
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

public import PaperLib.Algebra.DualNumber.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Somos-5 and Dual Somos-5 Basics

Foundational definitions and algebraic identities for Section 1 and Section 2 of Harrow and Hone,
*Casting more light in the shadows: dual Somos-5 sequences* (`arXiv:2409.00406v1`).

## Main declarations

* `IsSomos5`: the Somos-5 recurrence relation `x n * x (n + 5) = α * x (n + 1) * x (n + 4) +
  β * x (n + 2) * x (n + 3)` over any semiring `R`.
* `IsDualSomos5`, `IsDualSomos5Ovsienko1`, `IsDualSomos5Ovsienko2`: the dual Somos-5 recurrence
  over `DualNumber R` and the two Ovsienko–Tabachnikov specializations.
* `isDualSomos5_iff`: even/odd decomposition into `IsSomos5` (`evenDualSomos5`) and the
  inhomogeneous linearized recurrence (`IsOddDualSomos5` / `IsLinearizedShadow`).
* `twoInvariant`, `twoInvariant_add_two`: the 2-invariant `K n` and its period-2 conservation law.
* `somos5InvariantI`, `somos5InvariantJ`, `somos5InvariantI_add_one`,
  `somos5InvariantJ_add_one`: the degree-5 homogeneous invariants `I, J` and their invariance
  along any Somos-5 orbit, plus their expression via `twoInvariant`.
* `dualJ1`, `dualJ1CoeffC`, `dualJ1NumD`, `somos5InvariantJ_dualNumber`: even/odd components
  of `I, J` in `DualNumber R`, including the explicit linear form for `J^(1)` and `I^(1)`.
* `dualUnitInv`, `mul_dualUnitInv`, `dualReciprocal_eq`: standard reciprocal in `R[ε]` and the
  3-parameter scaling symmetry `scaleParityShift` (`x_{2k-1} ↦ A₋ x_{2k-1}`, `x_{2k} ↦ A₊ x_{2k}`,
  `x_n ↦ B^n x_n`).
* `baseSomos5Nat`: the classical Somos-5 sequence (OEIS A006721) on `ℕ`, verified up to index 12.

## Source correspondence

* `S5shadows.tex` `\label{origs5}`, `\label{ScalingSymmetries}`.

## Formalization Notes

* In `S5shadows.tex:353` (`arXiv:2409.00406v1`), `D_n` prints an extraneous middle term
  `α^(1) * x_n * x_{n+2}^2 * x_{n+4}`; `dualJ1NumD` uses the mathematically exact expression
  omitting that term (counterexample verified in `ErrataCounterexamples`).
-/

@[expose] public section

namespace Papers.arxiv_2409_00406

open DualNumber TrivSqZeroExt

section Recurrences

variable {R : Type*}

/-- The Somos-5 recurrence relation `x n * x (n + 5) = α * x (n + 1) * x (n + 4) +
β * x (n + 2) * x (n + 3)` for all `n : ℤ`. -/
def IsSomos5 [Mul R] [Add R] (α β : R) (x : ℤ → R) : Prop :=
  ∀ n : ℤ, x n * x (n + 5) = α * x (n + 1) * x (n + 4) + β * x (n + 2) * x (n + 3)

theorem isSomos5_def [Mul R] [Add R] (α β : R) (x : ℤ → R) :
    IsSomos5 α β x =
      (∀ n : ℤ, x n * x (n + 5) = α * x (n + 1) * x (n + 4) + β * x (n + 2) * x (n + 3)) :=
  rfl

@[simp, grind =]
theorem isSomos5_iff [Mul R] [Add R] {α β : R} {x : ℤ → R} :
    IsSomos5 α β x ↔
      ∀ n : ℤ, x n * x (n + 5) = α * x (n + 1) * x (n + 4) + β * x (n + 2) * x (n + 3) :=
  Iff.rfl

/-- The dual Somos-5 recurrence over `DualNumber R` (`R[ε]`). -/
def IsDualSomos5 [CommRing R] (α β : DualNumber R) (X : ℤ → DualNumber R) : Prop :=
  IsSomos5 α β X

theorem isDualSomos5_def [CommRing R] (α β : DualNumber R) (X : ℤ → DualNumber R) :
    IsDualSomos5 α β X = IsSomos5 α β X :=
  rfl

@[simp, grind =]
theorem isDualSomos5_iff_isSomos5 [CommRing R] {α β : DualNumber R} {X : ℤ → DualNumber R} :
    IsDualSomos5 α β X ↔ IsSomos5 α β X :=
  Iff.rfl

/-- Odd (`ε^1`) linear inhomogeneous Somos-5 recurrence satisfied by `(y_n)` when
`X_n = x_n + ε y_n`, `α = α₀ + ε α₁`, `β = β₀ + ε β₁`. -/
def IsOddDualSomos5 [CommRing R] (α₀ β₀ α₁ β₁ : R) (x y : ℤ → R) : Prop :=
  ∀ n : ℤ,
    x n * y (n + 5) + y n * x (n + 5) -
      α₀ * (x (n + 1) * y (n + 4) + y (n + 1) * x (n + 4)) -
      β₀ * (x (n + 2) * y (n + 3) + y (n + 2) * x (n + 3)) =
    α₁ * x (n + 1) * x (n + 4) + β₁ * x (n + 2) * x (n + 3)

theorem isOddDualSomos5_def [CommRing R] (α₀ β₀ α₁ β₁ : R) (x y : ℤ → R) :
    IsOddDualSomos5 α₀ β₀ α₁ β₁ x y =
      (∀ n : ℤ,
        x n * y (n + 5) + y n * x (n + 5) -
          α₀ * (x (n + 1) * y (n + 4) + y (n + 1) * x (n + 4)) -
          β₀ * (x (n + 2) * y (n + 3) + y (n + 2) * x (n + 3)) =
        α₁ * x (n + 1) * x (n + 4) + β₁ * x (n + 2) * x (n + 3)) :=
  rfl

@[simp, grind =]
theorem isOddDualSomos5_iff [CommRing R] {α₀ β₀ α₁ β₁ : R} {x y : ℤ → R} :
    IsOddDualSomos5 α₀ β₀ α₁ β₁ x y ↔
      ∀ n : ℤ,
        x n * y (n + 5) + y n * x (n + 5) -
          α₀ * (x (n + 1) * y (n + 4) + y (n + 1) * x (n + 4)) -
          β₀ * (x (n + 2) * y (n + 3) + y (n + 2) * x (n + 3)) =
        α₁ * x (n + 1) * x (n + 4) + β₁ * x (n + 2) * x (n + 3) :=
  Iff.rfl

/-- Homogeneous linearized Somos-5 recurrence defining shadow sequences (`α₁ = β₁ = 0`). -/
def IsLinearizedShadow [CommRing R] (α₀ β₀ : R) (x y : ℤ → R) : Prop :=
  IsOddDualSomos5 α₀ β₀ 0 0 x y

theorem isLinearizedShadow_def [CommRing R] (α₀ β₀ : R) (x y : ℤ → R) :
    IsLinearizedShadow α₀ β₀ x y = IsOddDualSomos5 α₀ β₀ 0 0 x y :=
  rfl

@[simp, grind =]
theorem isLinearizedShadow_iff [CommRing R] {α₀ β₀ : R} {x y : ℤ → R} :
    IsLinearizedShadow α₀ β₀ x y ↔
      ∀ n : ℤ,
        x n * y (n + 5) + y n * x (n + 5) -
          α₀ * (x (n + 1) * y (n + 4) + y (n + 1) * x (n + 4)) -
          β₀ * (x (n + 2) * y (n + 3) + y (n + 2) * x (n + 3)) = 0 := by
  simp [isLinearizedShadow_def, isOddDualSomos5_iff]

/-- Equivalence between `IsDualSomos5` and the coupled even/odd system (`evenDualSomos5` +
`oddDualSomos5`). -/
theorem isDualSomos5_iff [CommRing R] {α β : DualNumber R} {X : ℤ → DualNumber R} :
    IsDualSomos5 α β X ↔
      IsSomos5 α.fst β.fst (fun n ↦ (X n).fst) ∧
      IsOddDualSomos5 α.fst β.fst α.snd β.snd (fun n ↦ (X n).fst) (fun n ↦ (X n).snd) := by
  constructor
  · intro h
    refine ⟨fun n ↦ ?_, fun n ↦ ?_⟩
    · have hn := congrArg TrivSqZeroExt.fst (h n)
      simpa using hn
    · have hn := congrArg TrivSqZeroExt.snd (h n)
      simp only [DualNumber.snd_mul, TrivSqZeroExt.snd_add, TrivSqZeroExt.fst_mul] at hn
      linear_combination hn
  · rintro ⟨he, ho⟩ n
    ext
    · simpa using he n
    · have hne := ho n
      simp only [DualNumber.snd_mul, TrivSqZeroExt.snd_add, TrivSqZeroExt.fst_mul]
      linear_combination hne

/-- First Ovsienko–Tabachnikov specialization: `α = 1 + α₁ ε`, `β = 1`. -/
def IsDualSomos5Ovsienko1 [CommRing R] (α₁ : R) (X : ℤ → DualNumber R) : Prop :=
  IsDualSomos5 (inl 1 + inr α₁) 1 X

theorem isDualSomos5Ovsienko1_def [CommRing R] (α₁ : R) (X : ℤ → DualNumber R) :
    IsDualSomos5Ovsienko1 α₁ X = IsDualSomos5 (inl 1 + inr α₁) 1 X :=
  rfl

@[simp, grind =]
theorem isDualSomos5Ovsienko1_iff [CommRing R] {α₁ : R} {X : ℤ → DualNumber R} :
    IsDualSomos5Ovsienko1 α₁ X ↔
      IsSomos5 1 1 (fun n ↦ (X n).fst) ∧
      IsOddDualSomos5 1 1 α₁ 0 (fun n ↦ (X n).fst) (fun n ↦ (X n).snd) := by
  rw [isDualSomos5Ovsienko1_def, isDualSomos5_iff]
  simp

/-- Second Ovsienko–Tabachnikov specialization: `α = 1`, `β = 1 + β₁ ε`. -/
def IsDualSomos5Ovsienko2 [CommRing R] (β₁ : R) (X : ℤ → DualNumber R) : Prop :=
  IsDualSomos5 1 (inl 1 + inr β₁) X

theorem isDualSomos5Ovsienko2_def [CommRing R] (β₁ : R) (X : ℤ → DualNumber R) :
    IsDualSomos5Ovsienko2 β₁ X = IsDualSomos5 1 (inl 1 + inr β₁) X :=
  rfl

@[simp, grind =]
theorem isDualSomos5Ovsienko2_iff [CommRing R] {β₁ : R} {X : ℤ → DualNumber R} :
    IsDualSomos5Ovsienko2 β₁ X ↔
      IsSomos5 1 1 (fun n ↦ (X n).fst) ∧
      IsOddDualSomos5 1 1 0 β₁ (fun n ↦ (X n).fst) (fun n ↦ (X n).snd) := by
  rw [isDualSomos5Ovsienko2_def, isDualSomos5_iff]
  simp

/-- Homogeneity of `IsLinearizedShadow` under linear combinations. -/
theorem isLinearizedShadow_add_smul [CommRing R] {α₀ β₀ : R} {x y₁ y₂ : ℤ → R} (c₁ c₂ : R)
    (h₁ : IsLinearizedShadow α₀ β₀ x y₁) (h₂ : IsLinearizedShadow α₀ β₀ x y₂) :
    IsLinearizedShadow α₀ β₀ x (fun n ↦ c₁ * y₁ n + c₂ * y₂ n) := by
  intro n
  have e₁ := h₁ n
  have e₂ := h₂ n
  linear_combination c₁ * e₁ + c₂ * e₂

end Recurrences

section ClassicalSequence

/-- The classical Somos-5 sequence `(1, 1, 1, 1, 1, 2, 3, 5, 11, 37, 83, 274, 1217, ...)`
(OEIS A006721) on `ℕ` computed via exact integer division. -/
def baseSomos5Nat : ℕ → ℤ
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | 3 => 1
  | 4 => 1
  | n + 5 => (baseSomos5Nat (n + 1) * baseSomos5Nat (n + 4) +
      baseSomos5Nat (n + 2) * baseSomos5Nat (n + 3)) / baseSomos5Nat n

/-- Bidirectional extension of the classical Somos-5 sequence to `ℤ` using the palindrome
symmetry `x (-n) = x (4 + n)` (so `x(-1) = x(5) = 2`, `x(-2) = x(6) = 3`, etc.). -/
def baseSomos5Seq (n : ℤ) : ℤ :=
  if 0 ≤ n then baseSomos5Nat n.toNat else baseSomos5Nat (4 - n).toNat

theorem baseSomos5Seq_def (n : ℤ) :
    baseSomos5Seq n =
      if 0 ≤ n then baseSomos5Nat n.toNat else baseSomos5Nat (4 - n).toNat :=
  rfl

@[simp]
theorem baseSomos5Nat_zero : baseSomos5Nat 0 = 1 := rfl
@[simp]
theorem baseSomos5Nat_one : baseSomos5Nat 1 = 1 := rfl
@[simp]
theorem baseSomos5Nat_two : baseSomos5Nat 2 = 1 := rfl
@[simp]
theorem baseSomos5Nat_three : baseSomos5Nat 3 = 1 := rfl
@[simp]
theorem baseSomos5Nat_four : baseSomos5Nat 4 = 1 := rfl

theorem baseSomos5Nat_add_five_def (n : ℕ) :
    baseSomos5Nat (n + 5) =
      (baseSomos5Nat (n + 1) * baseSomos5Nat (n + 4) +
        baseSomos5Nat (n + 2) * baseSomos5Nat (n + 3)) / baseSomos5Nat n :=
  rfl

theorem baseSomos5Nat_five : baseSomos5Nat 5 = 2 := by decide
theorem baseSomos5Nat_six : baseSomos5Nat 6 = 3 := by decide
theorem baseSomos5Nat_seven : baseSomos5Nat 7 = 5 := by decide
theorem baseSomos5Nat_eight : baseSomos5Nat 8 = 11 := by decide
theorem baseSomos5Nat_nine : baseSomos5Nat 9 = 37 := by decide
theorem baseSomos5Nat_ten : baseSomos5Nat 10 = 83 := by decide
theorem baseSomos5Nat_eleven : baseSomos5Nat 11 = 274 := by decide
theorem baseSomos5Nat_twelve : baseSomos5Nat 12 = 1217 := by decide

theorem baseSomos5Nat_ne_zero_le_twelve (n : ℕ) (hn : n ≤ 12) : baseSomos5Nat n ≠ 0 := by
  interval_cases n <;> decide

theorem baseSomos5Nat_exact_le_seven (n : ℕ) (hn : n ≤ 7) :
    baseSomos5Nat n * baseSomos5Nat (n + 5) =
      baseSomos5Nat (n + 1) * baseSomos5Nat (n + 4) +
      baseSomos5Nat (n + 2) * baseSomos5Nat (n + 3) := by
  interval_cases n <;> decide

end ClassicalSequence

section Invariants

variable {R : Type*}

/-- The 2-invariant `K n = (x n * x (n + 4) + α * x (n + 2)^2) / (x (n + 1) * x (n + 3))`
of a Somos-5 sequence over any commutative ring `R` using `Ring.inverse` (handling fields and
`DualNumber K` uniformly). -/
noncomputable def twoInvariant [CommRing R] (α : R) (x : ℤ → R) (n : ℤ) : R :=
  (x n * x (n + 4) + α * x (n + 2) ^ 2) * Ring.inverse (x (n + 1) * x (n + 3))

theorem twoInvariant_def [CommRing R] (α : R) (x : ℤ → R) (n : ℤ) :
    twoInvariant α x n =
      (x n * x (n + 4) + α * x (n + 2) ^ 2) * Ring.inverse (x (n + 1) * x (n + 3)) :=
  rfl

@[simp, grind =]
theorem twoInvariant_apply [CommRing R] (α : R) (x : ℤ → R) (n : ℤ) :
    twoInvariant α x n =
      (x n * x (n + 4) + α * x (n + 2) ^ 2) * Ring.inverse (x (n + 1) * x (n + 3)) :=
  rfl

/-- Two-step shift invariance of `twoInvariant` along any Somos-5 sequence with unit values
`IsUnit (x m)` (works over any `CommRing R`, including `DualNumber K`). -/
theorem twoInvariant_add_two [CommRing R] {α β : R} {x : ℤ → R} (hx : IsSomos5 α β x)
    (hu : ∀ m : ℤ, IsUnit (x m)) (n : ℤ) :
    twoInvariant α x (n + 2) = twoInvariant α x n := by
  have hn0 := hx n
  have hn1 := hx (n + 1)
  have u1 : IsUnit (x (n + 1)) := hu (n + 1)
  have u3 : IsUnit (x (n + 3)) := hu (n + 3)
  have u5 : IsUnit (x (n + 5)) := hu (n + 5)
  have hu13 : IsUnit (x (n + 1) * x (n + 3)) := u1.mul u3
  have hu35 : IsUnit (x (n + 3) * x (n + 5)) := u3.mul u5
  have hi13 := Ring.mul_inverse_cancel _ hu13
  have hi35 := Ring.mul_inverse_cancel _ hu35
  rw [twoInvariant_apply, twoInvariant_apply,
    show n + 2 + 4 = n + 6 by ring, show n + 2 + 2 = n + 4 by ring,
    show n + 2 + 1 = n + 3 by ring, show n + 2 + 3 = n + 5 by ring]
  apply (hu13.mul hu35).mul_right_cancel
  have hdiff :
      (x (n + 2) * x (n + 6) + α * x (n + 4) ^ 2) * (x (n + 1) * x (n + 3)) -
        (x n * x (n + 4) + α * x (n + 2) ^ 2) * (x (n + 3) * x (n + 5)) = 0 := by
    have e1 : x (n + 1) * x (n + 6) =
        α * x (n + 2) * x (n + 5) + β * x (n + 3) * x (n + 4) := by
      simpa [show n + 1 + 1 = n + 2 by ring, show n + 1 + 2 = n + 3 by ring,
        show n + 1 + 3 = n + 4 by ring, show n + 1 + 4 = n + 5 by ring,
        show n + 1 + 5 = n + 6 by ring] using hn1
    have e0 : x n * x (n + 5) =
        α * x (n + 1) * x (n + 4) + β * x (n + 2) * x (n + 3) := hn0
    linear_combination (x (n + 2) * x (n + 3)) * e1 - (x (n + 4) * x (n + 3)) * e0
  calc
    ((x (n + 2) * x (n + 6) + α * x (n + 4) ^ 2) * Ring.inverse (x (n + 3) * x (n + 5))) *
        ((x (n + 1) * x (n + 3)) * (x (n + 3) * x (n + 5)))
        = (x (n + 2) * x (n + 6) + α * x (n + 4) ^ 2) * (x (n + 1) * x (n + 3)) *
            ((x (n + 3) * x (n + 5)) * Ring.inverse (x (n + 3) * x (n + 5))) := by ring
    _ = (x (n + 2) * x (n + 6) + α * x (n + 4) ^ 2) * (x (n + 1) * x (n + 3)) := by
          rw [hi35, mul_one]
    _ = (x n * x (n + 4) + α * x (n + 2) ^ 2) * (x (n + 3) * x (n + 5)) :=
          sub_eq_zero.mp hdiff
    _ = ((x n * x (n + 4) + α * x (n + 2) ^ 2) * Ring.inverse (x (n + 1) * x (n + 3))) *
          ((x (n + 1) * x (n + 3)) * (x (n + 3) * x (n + 5))) := by
          calc (x n * x (n + 4) + α * x (n + 2) ^ 2) * (x (n + 3) * x (n + 5))
              = (x n * x (n + 4) + α * x (n + 2) ^ 2) * (x (n + 3) * x (n + 5)) *
                  ((x (n + 1) * x (n + 3)) * Ring.inverse (x (n + 1) * x (n + 3))) := by
                    rw [hi13, mul_one]
            _ = _ := by ring

/-- Homogeneous degree-5 numerator of the invariant `I`. -/
def invariantINum [CommRing R] (α β : R) (x : ℤ → R) (n : ℤ) : R :=
  x n ^ 2 * x (n + 2) * x (n + 4) ^ 2 +
    α * (x (n + 1) ^ 3 * x (n + 3) * x (n + 4) + x n * x (n + 2) ^ 3 * x (n + 4) +
      x n * x (n + 1) * x (n + 3) ^ 3) +
    β * x (n + 1) ^ 2 * x (n + 2) * x (n + 3) ^ 2

/-- Homogeneous degree-5 numerator of the invariant `J`. -/
def invariantJNum [CommRing R] (α β : R) (x : ℤ → R) (n : ℤ) : R :=
  x n ^ 2 * x (n + 3) ^ 2 * x (n + 4) + x n * x (n + 1) ^ 2 * x (n + 4) ^ 2 +
    α * (x (n + 1) ^ 2 * x (n + 2) ^ 2 * x (n + 4) + x n * x (n + 2) ^ 2 * x (n + 3) ^ 2) +
    β * x (n + 1) * x (n + 2) ^ 3 * x (n + 3)

/-- Product of 5 consecutive entries `x_n x_{n+1} x_{n+2} x_{n+3} x_{n+4}`. -/
def fiveProd [CommRing R] (x : ℤ → R) (n : ℤ) : R :=
  x n * x (n + 1) * x (n + 2) * x (n + 3) * x (n + 4)

/-- The first conserved quantity `I` at window `n`, computed over any `CommRing R` via
`Ring.inverse`. -/
noncomputable def somos5InvariantI [CommRing R] (α β : R) (x : ℤ → R) (n : ℤ) : R :=
  invariantINum α β x n * Ring.inverse (fiveProd x n)

/-- The second conserved quantity `J` at window `n`, computed over any `CommRing R` via
`Ring.inverse`. -/
noncomputable def somos5InvariantJ [CommRing R] (α β : R) (x : ℤ → R) (n : ℤ) : R :=
  invariantJNum α β x n * Ring.inverse (fiveProd x n)

theorem invariantINum_def [CommRing R] (α β : R) (x : ℤ → R) (n : ℤ) :
    invariantINum α β x n =
      x n ^ 2 * x (n + 2) * x (n + 4) ^ 2 +
        α * (x (n + 1) ^ 3 * x (n + 3) * x (n + 4) + x n * x (n + 2) ^ 3 * x (n + 4) +
          x n * x (n + 1) * x (n + 3) ^ 3) +
        β * x (n + 1) ^ 2 * x (n + 2) * x (n + 3) ^ 2 :=
  rfl

theorem invariantJNum_def [CommRing R] (α β : R) (x : ℤ → R) (n : ℤ) :
    invariantJNum α β x n =
      x n ^ 2 * x (n + 3) ^ 2 * x (n + 4) + x n * x (n + 1) ^ 2 * x (n + 4) ^ 2 +
        α * (x (n + 1) ^ 2 * x (n + 2) ^ 2 * x (n + 4) + x n * x (n + 2) ^ 2 * x (n + 3) ^ 2) +
        β * x (n + 1) * x (n + 2) ^ 3 * x (n + 3) :=
  rfl

theorem fiveProd_def [CommRing R] (x : ℤ → R) (n : ℤ) :
    fiveProd x n = x n * x (n + 1) * x (n + 2) * x (n + 3) * x (n + 4) :=
  rfl

theorem somos5InvariantI_def [CommRing R] (α β : R) (x : ℤ → R) (n : ℤ) :
    somos5InvariantI α β x n = invariantINum α β x n * Ring.inverse (fiveProd x n) :=
  rfl

theorem somos5InvariantJ_def [CommRing R] (α β : R) (x : ℤ → R) (n : ℤ) :
    somos5InvariantJ α β x n = invariantJNum α β x n * Ring.inverse (fiveProd x n) :=
  rfl

private lemma isUnit_fiveProd [CommRing R] {x : ℤ → R} (hu : ∀ m : ℤ, IsUnit (x m)) (n : ℤ) :
    IsUnit (fiveProd x n) :=
  ((((hu n).mul (hu (n + 1))).mul (hu (n + 2))).mul (hu (n + 3))).mul (hu (n + 4))

/-- Polynomial identity showing `invariantINum` is conserved in one shift under Somos-5. -/
theorem invariantINum_shift_identity [CommRing R] {α β : R} {x : ℤ → R} (n : ℤ)
    (hx : x n * x (n + 5) = α * x (n + 1) * x (n + 4) + β * x (n + 2) * x (n + 3)) :
    invariantINum α β x (n + 1) * x n - invariantINum α β x n * x (n + 5) = 0 := by
  have h1 : invariantINum α β x (n + 1) =
      x (n + 1) ^ 2 * x (n + 3) * x (n + 5) ^ 2 +
        α * (x (n + 2) ^ 3 * x (n + 4) * x (n + 5) +
          x (n + 1) * x (n + 3) ^ 3 * x (n + 5) + x (n + 1) * x (n + 2) * x (n + 4) ^ 3) +
        β * x (n + 2) ^ 2 * x (n + 3) * x (n + 4) ^ 2 := by
    simp only [invariantINum_def, add_assoc]
    norm_num
  rw [h1, invariantINum_def]
  linear_combination
    (x (n + 1) ^ 2 * x (n + 3) * x (n + 5) - x n * x (n + 2) * x (n + 4) ^ 2) * hx

/-- Polynomial identity showing `invariantJNum` is conserved in one shift under Somos-5. -/
theorem invariantJNum_shift_identity [CommRing R] {α β : R} {x : ℤ → R} (n : ℤ)
    (hx : x n * x (n + 5) = α * x (n + 1) * x (n + 4) + β * x (n + 2) * x (n + 3)) :
    invariantJNum α β x (n + 1) * x n - invariantJNum α β x n * x (n + 5) = 0 := by
  have h1 : invariantJNum α β x (n + 1) =
      x (n + 1) ^ 2 * x (n + 4) ^ 2 * x (n + 5) +
        x (n + 1) * x (n + 2) ^ 2 * x (n + 5) ^ 2 +
        α * (x (n + 2) ^ 2 * x (n + 3) ^ 2 * x (n + 5) +
          x (n + 1) * x (n + 3) ^ 2 * x (n + 4) ^ 2) +
        β * x (n + 2) * x (n + 3) ^ 3 * x (n + 4) := by
    simp only [invariantJNum_def, add_assoc]
    norm_num
  rw [h1, invariantJNum_def]
  linear_combination
    (x (n + 1) * x (n + 2) ^ 2 * x (n + 5) - x n * x (n + 3) ^ 2 * x (n + 4)) * hx

/-- One-step invariance of `somos5InvariantI` along any Somos-5 orbit with unit entries. -/
theorem somos5InvariantI_add_one [CommRing R] {α β : R} {x : ℤ → R} (hx : IsSomos5 α β x)
    (hu : ∀ m : ℤ, IsUnit (x m)) (n : ℤ) :
    somos5InvariantI α β x (n + 1) = somos5InvariantI α β x n := by
  have hfn : IsUnit (fiveProd x n) := isUnit_fiveProd hu n
  have hfn1 : IsUnit (fiveProd x (n + 1)) := isUnit_fiveProd hu (n + 1)
  have hinv := invariantINum_shift_identity n (hx n)
  apply (hfn.mul hfn1).mul_right_cancel
  calc
    somos5InvariantI α β x (n + 1) * (fiveProd x n * fiveProd x (n + 1))
        = invariantINum α β x (n + 1) *
            (fiveProd x (n + 1) * Ring.inverse (fiveProd x (n + 1))) *
            fiveProd x n := by rw [somos5InvariantI_def]; ring
    _ = invariantINum α β x (n + 1) * fiveProd x n := by
          rw [Ring.mul_inverse_cancel _ hfn1, mul_one]
    _ = (invariantINum α β x (n + 1) * x n) *
          (x (n + 1) * x (n + 2) * x (n + 3) * x (n + 4)) := by
          simp only [fiveProd_def]; ring
    _ = (invariantINum α β x n * x (n + 5)) *
          (x (n + 1) * x (n + 2) * x (n + 3) * x (n + 4)) := by
          rw [sub_eq_zero.mp hinv]
    _ = invariantINum α β x n * fiveProd x (n + 1) := by
          simp only [fiveProd_def, add_assoc]
          norm_num; ring
    _ = invariantINum α β x n * (fiveProd x n * Ring.inverse (fiveProd x n)) *
          fiveProd x (n + 1) := by rw [Ring.mul_inverse_cancel _ hfn, mul_one]
    _ = somos5InvariantI α β x n * (fiveProd x n * fiveProd x (n + 1)) := by
          rw [somos5InvariantI_def]; ring

/-- One-step invariance of `somos5InvariantJ` along any Somos-5 orbit with unit entries. -/
theorem somos5InvariantJ_add_one [CommRing R] {α β : R} {x : ℤ → R} (hx : IsSomos5 α β x)
    (hu : ∀ m : ℤ, IsUnit (x m)) (n : ℤ) :
    somos5InvariantJ α β x (n + 1) = somos5InvariantJ α β x n := by
  have hfn : IsUnit (fiveProd x n) := isUnit_fiveProd hu n
  have hfn1 : IsUnit (fiveProd x (n + 1)) := isUnit_fiveProd hu (n + 1)
  have hinv := invariantJNum_shift_identity n (hx n)
  apply (hfn.mul hfn1).mul_right_cancel
  calc
    somos5InvariantJ α β x (n + 1) * (fiveProd x n * fiveProd x (n + 1))
        = invariantJNum α β x (n + 1) *
            (fiveProd x (n + 1) * Ring.inverse (fiveProd x (n + 1))) *
            fiveProd x n := by rw [somos5InvariantJ_def]; ring
    _ = invariantJNum α β x (n + 1) * fiveProd x n := by
          rw [Ring.mul_inverse_cancel _ hfn1, mul_one]
    _ = (invariantJNum α β x (n + 1) * x n) *
          (x (n + 1) * x (n + 2) * x (n + 3) * x (n + 4)) := by
          simp only [fiveProd_def]; ring
    _ = (invariantJNum α β x n * x (n + 5)) *
          (x (n + 1) * x (n + 2) * x (n + 3) * x (n + 4)) := by
          rw [sub_eq_zero.mp hinv]
    _ = invariantJNum α β x n * fiveProd x (n + 1) := by
          simp only [fiveProd_def, add_assoc]
          norm_num; ring
    _ = invariantJNum α β x n * (fiveProd x n * Ring.inverse (fiveProd x n)) *
          fiveProd x (n + 1) := by rw [Ring.mul_inverse_cancel _ hfn, mul_one]
    _ = somos5InvariantJ α β x n * (fiveProd x n * fiveProd x (n + 1)) := by
          rw [somos5InvariantJ_def]; ring

/-- Global shift invariance of `somos5InvariantI`: `I(m) = I(n)` for all `m, n : ℤ`. -/
theorem somos5InvariantI_eq [CommRing R] {α β : R} {x : ℤ → R} (hx : IsSomos5 α β x)
    (hu : ∀ m : ℤ, IsUnit (x m)) (m n : ℤ) :
    somos5InvariantI α β x m = somos5InvariantI α β x n := by
  have hstep : ∀ k : ℤ, somos5InvariantI α β x k = somos5InvariantI α β x 0 := fun k ↦ by
    induction k using Int.induction_on with
    | zero => rfl
    | succ k ih => rw [somos5InvariantI_add_one hx hu, ih]
    | pred k ih => rw [← somos5InvariantI_add_one hx hu (-(k : ℤ) - 1),
        show -(k : ℤ) - 1 + 1 = -(k : ℤ) by ring, ih]
  rw [hstep m, hstep n]

/-- Global shift invariance of `somos5InvariantJ`: `J(m) = J(n)` for all `m, n : ℤ`. -/
theorem somos5InvariantJ_eq [CommRing R] {α β : R} {x : ℤ → R} (hx : IsSomos5 α β x)
    (hu : ∀ m : ℤ, IsUnit (x m)) (m n : ℤ) :
    somos5InvariantJ α β x m = somos5InvariantJ α β x n := by
  have hstep : ∀ k : ℤ, somos5InvariantJ α β x k = somos5InvariantJ α β x 0 := fun k ↦ by
    induction k using Int.induction_on with
    | zero => rfl
    | succ k ih => rw [somos5InvariantJ_add_one hx hu, ih]
    | pred k ih => rw [← somos5InvariantJ_add_one hx hu (-(k : ℤ) - 1),
        show -(k : ℤ) - 1 + 1 = -(k : ℤ) by ring, ih]
  rw [hstep m, hstep n]

/-- Relation between `I = K_n + K_{n+1}` and `somos5InvariantI` along any Somos-5 orbit. -/
theorem twoInvariant_add_eq_somos5InvariantI [CommRing R] {α β : R} {x : ℤ → R}
    (hx : IsSomos5 α β x) (hu : ∀ m : ℤ, IsUnit (x m)) (n : ℤ) :
    twoInvariant α x n + twoInvariant α x (n + 1) = somos5InvariantI α β x n := by
  have hn0 := hx n
  have h13 : IsUnit (x (n + 1) * x (n + 3)) := (hu (n + 1)).mul (hu (n + 3))
  have h24 : IsUnit (x (n + 2) * x (n + 4)) := (hu (n + 2)).mul (hu (n + 4))
  have h5p : IsUnit (fiveProd x n) := isUnit_fiveProd hu n
  apply (h13.mul h24 |>.mul h5p).mul_right_cancel
  have hI5 : somos5InvariantI α β x n * fiveProd x n = invariantINum α β x n := by
    rw [somos5InvariantI_def, mul_assoc, Ring.inverse_mul_cancel _ h5p, mul_one]
  have hK0 : twoInvariant α x n * (x (n + 1) * x (n + 3)) =
      x n * x (n + 4) + α * x (n + 2) ^ 2 := by
    rw [twoInvariant_apply, mul_assoc, Ring.inverse_mul_cancel _ h13, mul_one]
  have hK1 : twoInvariant α x (n + 1) * (x (n + 2) * x (n + 4)) =
      x (n + 1) * x (n + 5) + α * x (n + 3) ^ 2 := by
    rw [twoInvariant_apply, mul_assoc, show n + 1 + 4 = n + 5 by ring,
      show n + 1 + 2 = n + 3 by ring, show n + 1 + 1 = n + 2 by ring,
      show n + 1 + 3 = n + 4 by ring, Ring.inverse_mul_cancel _ h24, mul_one]
  calc
    (twoInvariant α x n + twoInvariant α x (n + 1)) *
        (x (n + 1) * x (n + 3) * (x (n + 2) * x (n + 4)) * fiveProd x n)
        = (twoInvariant α x n * (x (n + 1) * x (n + 3))) *
            (x (n + 2) * x (n + 4)) * fiveProd x n +
          (twoInvariant α x (n + 1) * (x (n + 2) * x (n + 4))) *
            (x (n + 1) * x (n + 3)) * fiveProd x n := by ring
    _ = (x n * x (n + 4) + α * x (n + 2) ^ 2) * (x (n + 2) * x (n + 4)) * fiveProd x n +
          (x (n + 1) * x (n + 5) + α * x (n + 3) ^ 2) * (x (n + 1) * x (n + 3)) *
            fiveProd x n := by rw [hK0, hK1]
    _ = invariantINum α β x n * (x (n + 1) * x (n + 3) * (x (n + 2) * x (n + 4))) := by
          rw [invariantINum_def, fiveProd_def]
          linear_combination (x (n + 1) ^ 3 * x (n + 2) * x (n + 3) ^ 2 * x (n + 4)) * hn0
    _ = somos5InvariantI α β x n *
          (x (n + 1) * x (n + 3) * (x (n + 2) * x (n + 4)) * fiveProd x n) := by
          calc
            invariantINum α β x n * (x (n + 1) * x (n + 3) * (x (n + 2) * x (n + 4)))
                = (somos5InvariantI α β x n * fiveProd x n) *
                    (x (n + 1) * x (n + 3) * (x (n + 2) * x (n + 4))) := by rw [hI5]
            _ = _ := by ring

/-- Relation `K_n * K_{n+1} - β = α * J` (stated product-cleared so it holds even if `α` is
not a unit, e.g., when `α = 0`). -/
theorem twoInvariant_mul_sub_eq_mul_somos5InvariantJ [CommRing R] {α β : R} {x : ℤ → R}
    (hx : IsSomos5 α β x) (hu : ∀ m : ℤ, IsUnit (x m)) (n : ℤ) :
    twoInvariant α x n * twoInvariant α x (n + 1) - β = α * somos5InvariantJ α β x n := by
  have hn0 := hx n
  have h13 : IsUnit (x (n + 1) * x (n + 3)) := (hu (n + 1)).mul (hu (n + 3))
  have h24 : IsUnit (x (n + 2) * x (n + 4)) := (hu (n + 2)).mul (hu (n + 4))
  have h5p : IsUnit (fiveProd x n) := isUnit_fiveProd hu n
  apply h5p.mul_right_cancel
  have hJ5 : somos5InvariantJ α β x n * fiveProd x n = invariantJNum α β x n := by
    rw [somos5InvariantJ_def, mul_assoc, Ring.inverse_mul_cancel _ h5p, mul_one]
  have hK0 : twoInvariant α x n * (x (n + 1) * x (n + 3)) =
      x n * x (n + 4) + α * x (n + 2) ^ 2 := by
    rw [twoInvariant_apply, mul_assoc, Ring.inverse_mul_cancel _ h13, mul_one]
  have hK1 : twoInvariant α x (n + 1) * (x (n + 2) * x (n + 4)) =
      x (n + 1) * x (n + 5) + α * x (n + 3) ^ 2 := by
    rw [twoInvariant_apply, mul_assoc, show n + 1 + 4 = n + 5 by ring,
      show n + 1 + 2 = n + 3 by ring, show n + 1 + 1 = n + 2 by ring,
      show n + 1 + 3 = n + 4 by ring, Ring.inverse_mul_cancel _ h24, mul_one]
  have hf5 : fiveProd x n = x n * (x (n + 1) * x (n + 3)) * (x (n + 2) * x (n + 4)) := by
    rw [fiveProd_def]; ring
  calc
    (twoInvariant α x n * twoInvariant α x (n + 1) - β) * fiveProd x n
        = x n * (twoInvariant α x n * (x (n + 1) * x (n + 3))) *
            (twoInvariant α x (n + 1) * (x (n + 2) * x (n + 4))) -
          β * fiveProd x n := by rw [hf5]; ring
    _ = x n * (x n * x (n + 4) + α * x (n + 2) ^ 2) *
          (x (n + 1) * x (n + 5) + α * x (n + 3) ^ 2) - β * fiveProd x n := by
          rw [hK0, hK1]
    _ = α * invariantJNum α β x n := by
          rw [invariantJNum_def, fiveProd_def]
          linear_combination (x (n + 1) * (x n * x (n + 4) + α * x (n + 2) ^ 2)) * hn0
    _ = α * somos5InvariantJ α β x n * fiveProd x n := by rw [mul_assoc, hJ5]

end Invariants

section DualAlgebraAndSymmetries

variable {R : Type*}

/-- Standard reciprocal of a dual number `(x + ε y)⁻¹ = x⁻¹ (1 - ε x⁻¹ y)` over a commutative
ring with `x` a unit. -/
def dualUnitInv [CommRing R] (xInv y : R) : DualNumber R :=
  inl xInv - inr (xInv ^ 2 * y)

theorem dualUnitInv_def [CommRing R] (xInv y : R) :
    dualUnitInv xInv y = inl xInv - inr (xInv ^ 2 * y) :=
  rfl

/-- Exact product identity `(x + ε y) * dualUnitInv xInv y = 1` whenever `x * xInv = 1`. -/
theorem mul_dualUnitInv [CommRing R] {x xInv y : R} (hx : x * xInv = 1) :
    (inl x + inr y) * dualUnitInv xInv y = 1 := by
  ext
  · simp [dualUnitInv, hx]
  · simp only [dualUnitInv, DualNumber.snd_mul, TrivSqZeroExt.fst_add,
      TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero, TrivSqZeroExt.snd_sub,
      TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_sub, TrivSqZeroExt.snd_add,
      TrivSqZeroExt.fst_sub, sub_zero, TrivSqZeroExt.snd_one, zero_add]
    calc x * -(xInv ^ 2 * y) + y * xInv
        = y * xInv * (1 - x * xInv) := by ring
      _ = 0 := by rw [hx, sub_self, mul_zero]

/-- Explicit reciprocal formula `(x + ε y)⁻¹` in a field `K`. -/
theorem dualReciprocal_eq {K : Type*} [Field K] {x y : K} (hx : x ≠ 0) :
    Ring.inverse (inl x + inr y : DualNumber K) =
      inl x⁻¹ * (1 - inr (x⁻¹ * y)) := by
  have hm : (inl x + inr y : DualNumber K) * dualUnitInv x⁻¹ y = 1 :=
    mul_dualUnitInv (mul_inv_cancel₀ hx)
  let u : (DualNumber K)ˣ :=
    ⟨inl x + inr y, dualUnitInv x⁻¹ y, hm, by rw [mul_comm]; exact hm⟩
  have hinv : Ring.inverse (inl x + inr y : DualNumber K) = dualUnitInv x⁻¹ y :=
    Ring.inverse_unit u
  rw [hinv, dualUnitInv]
  ext <;> simp [sq, mul_assoc]

/-- Even-part `J^(0)` of the dual invariant `J`. -/
noncomputable def dualJ0 [CommRing R] (α₀ β₀ : R) (x : ℤ → R) (n : ℤ) : R :=
  somos5InvariantJ α₀ β₀ x n

theorem dualJ0_def [CommRing R] (α₀ β₀ : R) (x : ℤ → R) (n : ℤ) :
    dualJ0 α₀ β₀ x n = somos5InvariantJ α₀ β₀ x n :=
  rfl

/-- Coefficients `C_n^{(j)}` (`j : Fin 5`) appearing in `J^(1)`. -/
def dualJ1CoeffC [CommRing R] (α₀ β₀ : R) (x : ℤ → R) (n : ℤ) : Fin 5 → R
  | 0 => α₀ * x (n + 1) ^ 2 * x (n + 2) ^ 2 * x (n + 4) +
      β₀ * x (n + 1) * x (n + 2) ^ 3 * x (n + 3) - x n ^ 2 * x (n + 3) ^ 2 * x (n + 4)
  | 1 => α₀ * (x n * x (n + 2) ^ 2 * x (n + 3) ^ 2 -
      x (n + 1) ^ 2 * x (n + 2) ^ 2 * x (n + 4)) +
      x n ^ 2 * x (n + 3) ^ 2 * x (n + 4) - x n * x (n + 1) ^ 2 * x (n + 4) ^ 2
  | 2 => x n ^ 2 * x (n + 3) ^ 2 * x (n + 4) + x n * x (n + 1) ^ 2 * x (n + 4) ^ 2 -
      α₀ * (x (n + 1) ^ 2 * x (n + 2) ^ 2 * x (n + 4) +
        x n * x (n + 2) ^ 2 * x (n + 3) ^ 2) -
      2 * β₀ * x (n + 1) * x (n + 2) ^ 3 * x (n + 3)
  | 3 => α₀ * (x (n + 1) ^ 2 * x (n + 2) ^ 2 * x (n + 4) -
      x n * x (n + 2) ^ 2 * x (n + 3) ^ 2) +
      x n * x (n + 1) ^ 2 * x (n + 4) ^ 2 - x n ^ 2 * x (n + 3) ^ 2 * x (n + 4)
  | 4 => α₀ * x n * x (n + 2) ^ 2 * x (n + 3) ^ 2 +
      β₀ * x (n + 1) * x (n + 2) ^ 3 * x (n + 3) - x n * x (n + 1) ^ 2 * x (n + 4) ^ 2

/-- Corrected numerator `D_n` (`S5shadows.tex:353` had an extraneous `α₁ x_n x_{n+2}^2 x_{n+4}`
term). -/
def dualJ1NumD [CommRing R] (α₁ β₁ : R) (x : ℤ → R) (n : ℤ) : R :=
  α₁ * (x (n + 1) ^ 2 * x (n + 2) ^ 2 * x (n + 4) +
    x n * x (n + 2) ^ 2 * x (n + 3) ^ 2) +
  β₁ * x (n + 1) * x (n + 2) ^ 3 * x (n + 3)

/-- Explicit formula for `J^(1)`, using `Ring.inverse` over any
`CommRing R`. -/
noncomputable def dualJ1 [CommRing R] (α₀ β₀ α₁ β₁ : R) (x y : ℤ → R) (n : ℤ) : R :=
  (dualJ1NumD α₁ β₁ x n -
    ∑ j : Fin 5, dualJ1CoeffC α₀ β₀ x n j * Ring.inverse (x (n + j)) * y (n + j)) *
    Ring.inverse (fiveProd x n)

/-- Coefficients `\bar{A}_n^{(j)}` (`j : Fin 5`) appearing in `I^(1)`. -/
def dualI1CoeffAbar [CommRing R] (α₀ β₀ : R) (x : ℤ → R) (n : ℤ) : Fin 5 → R
  | 0 => α₀ * x (n + 1) ^ 3 * x (n + 3) * x (n + 4) +
      β₀ * x (n + 1) ^ 2 * x (n + 2) * x (n + 3) ^ 2 - x n ^ 2 * x (n + 2) * x (n + 4) ^ 2
  | 1 => x n ^ 2 * x (n + 2) * x (n + 4) ^ 2 +
      α₀ * (x n * x (n + 2) ^ 3 * x (n + 4) - 2 * x (n + 1) ^ 3 * x (n + 3) * x (n + 4)) -
      β₀ * x (n + 1) ^ 2 * x (n + 2) * x (n + 3) ^ 2
  | 2 => α₀ * (x (n + 1) ^ 3 * x (n + 3) * x (n + 4) -
      2 * x n * x (n + 2) ^ 3 * x (n + 4) + x n * x (n + 1) * x (n + 3) ^ 3)
  | 3 => x n ^ 2 * x (n + 2) * x (n + 4) ^ 2 +
      α₀ * (x n * x (n + 2) ^ 3 * x (n + 4) - 2 * x n * x (n + 1) * x (n + 3) ^ 3) -
      β₀ * x (n + 1) ^ 2 * x (n + 2) * x (n + 3) ^ 2
  | 4 => α₀ * x n * x (n + 1) * x (n + 3) ^ 3 +
      β₀ * x (n + 1) ^ 2 * x (n + 2) * x (n + 3) ^ 2 - x n ^ 2 * x (n + 2) * x (n + 4) ^ 2

/-- Numerator `\bar{B}_n` appearing in `I^(1)`. -/
def dualI1NumBbar [CommRing R] (α₁ β₁ : R) (x : ℤ → R) (n : ℤ) : R :=
  α₁ * (x (n + 1) ^ 3 * x (n + 3) * x (n + 4) + x n * x (n + 2) ^ 3 * x (n + 4) +
    x n * x (n + 1) * x (n + 3) ^ 3) +
  β₁ * x (n + 1) ^ 2 * x (n + 2) * x (n + 3) ^ 2

/-- Explicit formula for `I^(1)`. -/
noncomputable def dualI1 [CommRing R] (α₀ β₀ α₁ β₁ : R) (x y : ℤ → R) (n : ℤ) : R :=
  (dualI1NumBbar α₁ β₁ x n -
    ∑ j : Fin 5, dualI1CoeffAbar α₀ β₀ x n j * Ring.inverse (x (n + j)) * y (n + j)) *
    Ring.inverse (fiveProd x n)

theorem dualJ1NumD_def [CommRing R] (α₁ β₁ : R) (x : ℤ → R) (n : ℤ) :
    dualJ1NumD α₁ β₁ x n =
      α₁ * (x (n + 1) ^ 2 * x (n + 2) ^ 2 * x (n + 4) +
        x n * x (n + 2) ^ 2 * x (n + 3) ^ 2) +
      β₁ * x (n + 1) * x (n + 2) ^ 3 * x (n + 3) :=
  rfl

theorem dualJ1_def [CommRing R] (α₀ β₀ α₁ β₁ : R) (x y : ℤ → R) (n : ℤ) :
    dualJ1 α₀ β₀ α₁ β₁ x y n =
      (dualJ1NumD α₁ β₁ x n -
        ∑ j : Fin 5, dualJ1CoeffC α₀ β₀ x n j * Ring.inverse (x (n + j)) * y (n + j)) *
        Ring.inverse (fiveProd x n) :=
  rfl

theorem dualI1NumBbar_def [CommRing R] (α₁ β₁ : R) (x : ℤ → R) (n : ℤ) :
    dualI1NumBbar α₁ β₁ x n =
      α₁ * (x (n + 1) ^ 3 * x (n + 3) * x (n + 4) + x n * x (n + 2) ^ 3 * x (n + 4) +
        x n * x (n + 1) * x (n + 3) ^ 3) +
      β₁ * x (n + 1) ^ 2 * x (n + 2) * x (n + 3) ^ 2 :=
  rfl

theorem dualI1_def [CommRing R] (α₀ β₀ α₁ β₁ : R) (x y : ℤ → R) (n : ℤ) :
    dualI1 α₀ β₀ α₁ β₁ x y n =
      (dualI1NumBbar α₁ β₁ x n -
        ∑ j : Fin 5, dualI1CoeffAbar α₀ β₀ x n j * Ring.inverse (x (n + j)) * y (n + j)) *
        Ring.inverse (fiveProd x n) :=
  rfl

private lemma fst_snd_ringInverse_dualNumber [CommRing R] (z : DualNumber R)
    (hz : IsUnit z.fst) :
    IsUnit z ∧
      (Ring.inverse z).fst = Ring.inverse z.fst ∧
      (Ring.inverse z).snd = -(Ring.inverse z.fst ^ 2 * z.snd) := by
  have hz_eq : inl z.fst + inr z.snd = z := by ext <;> simp
  have hmul : z * dualUnitInv (Ring.inverse z.fst) z.snd = 1 := by
    have hm := mul_dualUnitInv (y := z.snd) (Ring.mul_inverse_cancel _ hz)
    rwa [hz_eq] at hm
  let u : (DualNumber R)ˣ :=
    ⟨z, dualUnitInv (Ring.inverse z.fst) z.snd, hmul, by rw [mul_comm]; exact hmul⟩
  have hu : IsUnit z := ⟨u, rfl⟩
  have hinv : Ring.inverse z = dualUnitInv (Ring.inverse z.fst) z.snd :=
    Ring.inverse_unit u
  refine ⟨hu, ?_, ?_⟩
  · simp [hinv, dualUnitInv]
  · simp [hinv, dualUnitInv]

private lemma fiveProd_snd_dualNumber [CommRing R] (X : ℤ → DualNumber R) (n : ℤ) :
    let x := fun m ↦ (X m).fst
    let y := fun m ↦ (X m).snd
    (fiveProd X n).snd =
      y n * x (n + 1) * x (n + 2) * x (n + 3) * x (n + 4) +
      x n * y (n + 1) * x (n + 2) * x (n + 3) * x (n + 4) +
      x n * x (n + 1) * y (n + 2) * x (n + 3) * x (n + 4) +
      x n * x (n + 1) * x (n + 2) * y (n + 3) * x (n + 4) +
      x n * x (n + 1) * x (n + 2) * x (n + 3) * y (n + 4) := by
  simp only [fiveProd_def, DualNumber.snd_mul, TrivSqZeroExt.fst_mul]
  ring

/-- The even and odd components of `somos5InvariantJ` over `DualNumber R` equal `dualJ0` and
`dualJ1` respectively. -/
theorem somos5InvariantJ_dualNumber [CommRing R] (α β : DualNumber R) (X : ℤ → DualNumber R)
    (n : ℤ) (hu : ∀ j : Fin 5, IsUnit (X (n + j)).fst) :
    let x := fun m ↦ (X m).fst
    let y := fun m ↦ (X m).snd
    (somos5InvariantJ α β X n).fst = dualJ0 α.fst β.fst x n ∧
    (somos5InvariantJ α β X n).snd = dualJ1 α.fst β.fst α.snd β.snd x y n := by
  intro x y
  have h0 := hu 0; have h1 := hu 1; have h2 := hu 2; have h3 := hu 3; have h4 := hu 4
  have hx0 : IsUnit (x n) := by simpa [x] using h0
  have hx1 : IsUnit (x (n + 1)) := by simpa [x] using h1
  have hx2 : IsUnit (x (n + 2)) := by simpa [x] using h2
  have hx3 : IsUnit (x (n + 3)) := by simpa [x] using h3
  have hx4 : IsUnit (x (n + 4)) := by simpa [x] using h4
  have h5x : IsUnit (fiveProd x n) := ((((hx0.mul hx1).mul hx2).mul hx3).mul hx4)
  have h5X_fst : (fiveProd X n).fst = fiveProd x n := by simp [fiveProd_def, x]
  have h5X_unit_fst : IsUnit (fiveProd X n).fst := by rw [h5X_fst]; exact h5x
  obtain ⟨_, hinv_fst, hinv_snd⟩ := fst_snd_ringInverse_dualNumber (fiveProd X n) h5X_unit_fst
  rw [h5X_fst] at hinv_fst hinv_snd
  have hJnum_fst : (invariantJNum α β X n).fst = invariantJNum α.fst β.fst x n := by
    simp [invariantJNum_def, x]
  refine ⟨?_, ?_⟩
  · rw [somos5InvariantJ_def, TrivSqZeroExt.fst_mul, hJnum_fst, hinv_fst, dualJ0_def,
      somos5InvariantJ_def]
  · apply (h5x.mul h5x).mul_right_cancel
    have hi0 : Ring.inverse (x n) * fiveProd x n =
        x (n + 1) * x (n + 2) * x (n + 3) * x (n + 4) := by
      calc Ring.inverse (x n) * fiveProd x n
          = (Ring.inverse (x n) * x n) *
              (x (n + 1) * x (n + 2) * x (n + 3) * x (n + 4)) := by
              simp only [fiveProd_def]; ring
        _ = x (n + 1) * x (n + 2) * x (n + 3) * x (n + 4) := by
              rw [Ring.inverse_mul_cancel _ hx0, one_mul]
    have hi1 : Ring.inverse (x (n + 1)) * fiveProd x n =
        x n * x (n + 2) * x (n + 3) * x (n + 4) := by
      calc Ring.inverse (x (n + 1)) * fiveProd x n
          = (Ring.inverse (x (n + 1)) * x (n + 1)) *
              (x n * x (n + 2) * x (n + 3) * x (n + 4)) := by
              simp only [fiveProd_def]; ring
        _ = x n * x (n + 2) * x (n + 3) * x (n + 4) := by
              rw [Ring.inverse_mul_cancel _ hx1, one_mul]
    have hi2 : Ring.inverse (x (n + 2)) * fiveProd x n =
        x n * x (n + 1) * x (n + 3) * x (n + 4) := by
      calc Ring.inverse (x (n + 2)) * fiveProd x n
          = (Ring.inverse (x (n + 2)) * x (n + 2)) *
              (x n * x (n + 1) * x (n + 3) * x (n + 4)) := by
              simp only [fiveProd_def]; ring
        _ = x n * x (n + 1) * x (n + 3) * x (n + 4) := by
              rw [Ring.inverse_mul_cancel _ hx2, one_mul]
    have hi3 : Ring.inverse (x (n + 3)) * fiveProd x n =
        x n * x (n + 1) * x (n + 2) * x (n + 4) := by
      calc Ring.inverse (x (n + 3)) * fiveProd x n
          = (Ring.inverse (x (n + 3)) * x (n + 3)) *
              (x n * x (n + 1) * x (n + 2) * x (n + 4)) := by
              simp only [fiveProd_def]; ring
        _ = x n * x (n + 1) * x (n + 2) * x (n + 4) := by
              rw [Ring.inverse_mul_cancel _ hx3, one_mul]
    have hi4 : Ring.inverse (x (n + 4)) * fiveProd x n =
        x n * x (n + 1) * x (n + 2) * x (n + 3) := by
      calc Ring.inverse (x (n + 4)) * fiveProd x n
          = (Ring.inverse (x (n + 4)) * x (n + 4)) *
              (x n * x (n + 1) * x (n + 2) * x (n + 3)) := by
              simp only [fiveProd_def]; ring
        _ = x n * x (n + 1) * x (n + 2) * x (n + 3) := by
              rw [Ring.inverse_mul_cancel _ hx4, one_mul]
    have hif5 : Ring.inverse (fiveProd x n) * fiveProd x n = 1 :=
      Ring.inverse_mul_cancel _ h5x
    have hif5sq : Ring.inverse (fiveProd x n) ^ 2 * (fiveProd x n * fiveProd x n) = 1 := by
      calc Ring.inverse (fiveProd x n) ^ 2 * (fiveProd x n * fiveProd x n)
          = (Ring.inverse (fiveProd x n) * fiveProd x n) *
              (Ring.inverse (fiveProd x n) * fiveProd x n) := by ring
        _ = 1 := by rw [hif5, mul_one]
    have hlhs : (somos5InvariantJ α β X n).snd * (fiveProd x n * fiveProd x n) =
        (invariantJNum α β X n).snd * fiveProd x n -
          invariantJNum α.fst β.fst x n * (fiveProd X n).snd := by
      rw [somos5InvariantJ_def, DualNumber.snd_mul, hJnum_fst, hinv_fst, hinv_snd]
      calc (invariantJNum α.fst β.fst x n *
              -(Ring.inverse (fiveProd x n) ^ 2 * (fiveProd X n).snd) +
            (invariantJNum α β X n).snd * Ring.inverse (fiveProd x n)) *
              (fiveProd x n * fiveProd x n)
          = (invariantJNum α β X n).snd *
              (Ring.inverse (fiveProd x n) * fiveProd x n) * fiveProd x n -
            invariantJNum α.fst β.fst x n * (fiveProd X n).snd *
              (Ring.inverse (fiveProd x n) ^ 2 * (fiveProd x n * fiveProd x n)) := by ring
        _ = (invariantJNum α β X n).snd * fiveProd x n -
              invariantJNum α.fst β.fst x n * (fiveProd X n).snd := by
              rw [hif5, hif5sq, mul_one, mul_one]
    have hrhs : dualJ1 α.fst β.fst α.snd β.snd x y n * (fiveProd x n * fiveProd x n) =
        dualJ1NumD α.snd β.snd x n * fiveProd x n -
          (dualJ1CoeffC α.fst β.fst x n 0 * (x (n + 1) * x (n + 2) * x (n + 3) * x (n + 4)) *
             y n +
           dualJ1CoeffC α.fst β.fst x n 1 * (x n * x (n + 2) * x (n + 3) * x (n + 4)) *
             y (n + 1) +
           dualJ1CoeffC α.fst β.fst x n 2 * (x n * x (n + 1) * x (n + 3) * x (n + 4)) *
             y (n + 2) +
           dualJ1CoeffC α.fst β.fst x n 3 * (x n * x (n + 1) * x (n + 2) * x (n + 4)) *
             y (n + 3) +
           dualJ1CoeffC α.fst β.fst x n 4 * (x n * x (n + 1) * x (n + 2) * x (n + 3)) *
             y (n + 4)) := by
      rw [dualJ1_def, Fin.sum_univ_five]
      norm_num only [Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.reduceMod]
      rw [add_zero]
      calc ((dualJ1NumD α.snd β.snd x n -
              (dualJ1CoeffC α.fst β.fst x n 0 * Ring.inverse (x n) * y n +
               dualJ1CoeffC α.fst β.fst x n 1 * Ring.inverse (x (n + 1)) * y (n + 1) +
               dualJ1CoeffC α.fst β.fst x n 2 * Ring.inverse (x (n + 2)) * y (n + 2) +
               dualJ1CoeffC α.fst β.fst x n 3 * Ring.inverse (x (n + 3)) * y (n + 3) +
               dualJ1CoeffC α.fst β.fst x n 4 * Ring.inverse (x (n + 4)) * y (n + 4))) *
              Ring.inverse (fiveProd x n)) * (fiveProd x n * fiveProd x n)
          = (dualJ1NumD α.snd β.snd x n * fiveProd x n -
              (dualJ1CoeffC α.fst β.fst x n 0 * (Ring.inverse (x n) * fiveProd x n) * y n +
               dualJ1CoeffC α.fst β.fst x n 1 * (Ring.inverse (x (n + 1)) * fiveProd x n) *
                 y (n + 1) +
               dualJ1CoeffC α.fst β.fst x n 2 * (Ring.inverse (x (n + 2)) * fiveProd x n) *
                 y (n + 2) +
               dualJ1CoeffC α.fst β.fst x n 3 * (Ring.inverse (x (n + 3)) * fiveProd x n) *
                 y (n + 3) +
               dualJ1CoeffC α.fst β.fst x n 4 * (Ring.inverse (x (n + 4)) * fiveProd x n) *
                 y (n + 4))) *
              (Ring.inverse (fiveProd x n) * fiveProd x n) := by ring
        _ = _ := by rw [hif5, mul_one, hi0, hi1, hi2, hi3, hi4]
    rw [hlhs, hrhs, fiveProd_snd_dualNumber X n]
    simp only [invariantJNum_def, dualJ1NumD_def, dualJ1CoeffC, fiveProd_def, x, y,
      TrivSqZeroExt.snd_add, DualNumber.snd_mul, TrivSqZeroExt.fst_add,
      TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_pow, TrivSqZeroExt.snd_pow,
      Nat.pred_eq_sub_one, Nat.reduceSub]
    ring

/-- The even and odd components of `somos5InvariantI` over `DualNumber R` equal `I^(0)` and
`dualI1` respectively. -/
theorem somos5InvariantI_dualNumber [CommRing R] (α β : DualNumber R) (X : ℤ → DualNumber R)
    (n : ℤ) (hu : ∀ j : Fin 5, IsUnit (X (n + j)).fst) :
    let x := fun m ↦ (X m).fst
    let y := fun m ↦ (X m).snd
    (somos5InvariantI α β X n).fst = somos5InvariantI α.fst β.fst x n ∧
    (somos5InvariantI α β X n).snd = dualI1 α.fst β.fst α.snd β.snd x y n := by
  intro x y
  have h0 := hu 0; have h1 := hu 1; have h2 := hu 2; have h3 := hu 3; have h4 := hu 4
  have hx0 : IsUnit (x n) := by simpa [x] using h0
  have hx1 : IsUnit (x (n + 1)) := by simpa [x] using h1
  have hx2 : IsUnit (x (n + 2)) := by simpa [x] using h2
  have hx3 : IsUnit (x (n + 3)) := by simpa [x] using h3
  have hx4 : IsUnit (x (n + 4)) := by simpa [x] using h4
  have h5x : IsUnit (fiveProd x n) := ((((hx0.mul hx1).mul hx2).mul hx3).mul hx4)
  have h5X_fst : (fiveProd X n).fst = fiveProd x n := by simp [fiveProd_def, x]
  have h5X_unit_fst : IsUnit (fiveProd X n).fst := by rw [h5X_fst]; exact h5x
  obtain ⟨_, hinv_fst, hinv_snd⟩ := fst_snd_ringInverse_dualNumber (fiveProd X n) h5X_unit_fst
  rw [h5X_fst] at hinv_fst hinv_snd
  have hInum_fst : (invariantINum α β X n).fst = invariantINum α.fst β.fst x n := by
    simp [invariantINum_def, x]
  refine ⟨?_, ?_⟩
  · rw [somos5InvariantI_def, TrivSqZeroExt.fst_mul, hInum_fst, hinv_fst, somos5InvariantI_def]
  · apply (h5x.mul h5x).mul_right_cancel
    have hi0 : Ring.inverse (x n) * fiveProd x n =
        x (n + 1) * x (n + 2) * x (n + 3) * x (n + 4) := by
      calc Ring.inverse (x n) * fiveProd x n
          = (Ring.inverse (x n) * x n) *
              (x (n + 1) * x (n + 2) * x (n + 3) * x (n + 4)) := by
              simp only [fiveProd_def]; ring
        _ = x (n + 1) * x (n + 2) * x (n + 3) * x (n + 4) := by
              rw [Ring.inverse_mul_cancel _ hx0, one_mul]
    have hi1 : Ring.inverse (x (n + 1)) * fiveProd x n =
        x n * x (n + 2) * x (n + 3) * x (n + 4) := by
      calc Ring.inverse (x (n + 1)) * fiveProd x n
          = (Ring.inverse (x (n + 1)) * x (n + 1)) *
              (x n * x (n + 2) * x (n + 3) * x (n + 4)) := by
              simp only [fiveProd_def]; ring
        _ = x n * x (n + 2) * x (n + 3) * x (n + 4) := by
              rw [Ring.inverse_mul_cancel _ hx1, one_mul]
    have hi2 : Ring.inverse (x (n + 2)) * fiveProd x n =
        x n * x (n + 1) * x (n + 3) * x (n + 4) := by
      calc Ring.inverse (x (n + 2)) * fiveProd x n
          = (Ring.inverse (x (n + 2)) * x (n + 2)) *
              (x n * x (n + 1) * x (n + 3) * x (n + 4)) := by
              simp only [fiveProd_def]; ring
        _ = x n * x (n + 1) * x (n + 3) * x (n + 4) := by
              rw [Ring.inverse_mul_cancel _ hx2, one_mul]
    have hi3 : Ring.inverse (x (n + 3)) * fiveProd x n =
        x n * x (n + 1) * x (n + 2) * x (n + 4) := by
      calc Ring.inverse (x (n + 3)) * fiveProd x n
          = (Ring.inverse (x (n + 3)) * x (n + 3)) *
              (x n * x (n + 1) * x (n + 2) * x (n + 4)) := by
              simp only [fiveProd_def]; ring
        _ = x n * x (n + 1) * x (n + 2) * x (n + 4) := by
              rw [Ring.inverse_mul_cancel _ hx3, one_mul]
    have hi4 : Ring.inverse (x (n + 4)) * fiveProd x n =
        x n * x (n + 1) * x (n + 2) * x (n + 3) := by
      calc Ring.inverse (x (n + 4)) * fiveProd x n
          = (Ring.inverse (x (n + 4)) * x (n + 4)) *
              (x n * x (n + 1) * x (n + 2) * x (n + 3)) := by
              simp only [fiveProd_def]; ring
        _ = x n * x (n + 1) * x (n + 2) * x (n + 3) := by
              rw [Ring.inverse_mul_cancel _ hx4, one_mul]
    have hif5 : Ring.inverse (fiveProd x n) * fiveProd x n = 1 :=
      Ring.inverse_mul_cancel _ h5x
    have hif5sq : Ring.inverse (fiveProd x n) ^ 2 * (fiveProd x n * fiveProd x n) = 1 := by
      calc Ring.inverse (fiveProd x n) ^ 2 * (fiveProd x n * fiveProd x n)
          = (Ring.inverse (fiveProd x n) * fiveProd x n) *
              (Ring.inverse (fiveProd x n) * fiveProd x n) := by ring
        _ = 1 := by rw [hif5, mul_one]
    have hlhs : (somos5InvariantI α β X n).snd * (fiveProd x n * fiveProd x n) =
        (invariantINum α β X n).snd * fiveProd x n -
          invariantINum α.fst β.fst x n * (fiveProd X n).snd := by
      rw [somos5InvariantI_def, DualNumber.snd_mul, hInum_fst, hinv_fst, hinv_snd]
      calc (invariantINum α.fst β.fst x n *
              -(Ring.inverse (fiveProd x n) ^ 2 * (fiveProd X n).snd) +
            (invariantINum α β X n).snd * Ring.inverse (fiveProd x n)) *
              (fiveProd x n * fiveProd x n)
          = (invariantINum α β X n).snd *
              (Ring.inverse (fiveProd x n) * fiveProd x n) * fiveProd x n -
            invariantINum α.fst β.fst x n * (fiveProd X n).snd *
              (Ring.inverse (fiveProd x n) ^ 2 * (fiveProd x n * fiveProd x n)) := by ring
        _ = (invariantINum α β X n).snd * fiveProd x n -
              invariantINum α.fst β.fst x n * (fiveProd X n).snd := by
              rw [hif5, hif5sq, mul_one, mul_one]
    have hrhs : dualI1 α.fst β.fst α.snd β.snd x y n * (fiveProd x n * fiveProd x n) =
        dualI1NumBbar α.snd β.snd x n * fiveProd x n -
          (dualI1CoeffAbar α.fst β.fst x n 0 * (x (n + 1) * x (n + 2) * x (n + 3) * x (n + 4)) *
             y n +
           dualI1CoeffAbar α.fst β.fst x n 1 * (x n * x (n + 2) * x (n + 3) * x (n + 4)) *
             y (n + 1) +
           dualI1CoeffAbar α.fst β.fst x n 2 * (x n * x (n + 1) * x (n + 3) * x (n + 4)) *
             y (n + 2) +
           dualI1CoeffAbar α.fst β.fst x n 3 * (x n * x (n + 1) * x (n + 2) * x (n + 4)) *
             y (n + 3) +
           dualI1CoeffAbar α.fst β.fst x n 4 * (x n * x (n + 1) * x (n + 2) * x (n + 3)) *
             y (n + 4)) := by
      rw [dualI1_def, Fin.sum_univ_five]
      norm_num only [Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.reduceMod]
      rw [add_zero]
      calc ((dualI1NumBbar α.snd β.snd x n -
              (dualI1CoeffAbar α.fst β.fst x n 0 * Ring.inverse (x n) * y n +
               dualI1CoeffAbar α.fst β.fst x n 1 * Ring.inverse (x (n + 1)) * y (n + 1) +
               dualI1CoeffAbar α.fst β.fst x n 2 * Ring.inverse (x (n + 2)) * y (n + 2) +
               dualI1CoeffAbar α.fst β.fst x n 3 * Ring.inverse (x (n + 3)) * y (n + 3) +
               dualI1CoeffAbar α.fst β.fst x n 4 * Ring.inverse (x (n + 4)) * y (n + 4))) *
              Ring.inverse (fiveProd x n)) * (fiveProd x n * fiveProd x n)
          = (dualI1NumBbar α.snd β.snd x n * fiveProd x n -
              (dualI1CoeffAbar α.fst β.fst x n 0 * (Ring.inverse (x n) * fiveProd x n) * y n +
               dualI1CoeffAbar α.fst β.fst x n 1 * (Ring.inverse (x (n + 1)) * fiveProd x n) *
                 y (n + 1) +
               dualI1CoeffAbar α.fst β.fst x n 2 * (Ring.inverse (x (n + 2)) * fiveProd x n) *
                 y (n + 2) +
               dualI1CoeffAbar α.fst β.fst x n 3 * (Ring.inverse (x (n + 3)) * fiveProd x n) *
                 y (n + 3) +
               dualI1CoeffAbar α.fst β.fst x n 4 * (Ring.inverse (x (n + 4)) * fiveProd x n) *
                 y (n + 4))) *
              (Ring.inverse (fiveProd x n) * fiveProd x n) := by ring
        _ = _ := by rw [hif5, mul_one, hi0, hi1, hi2, hi3, hi4]
    rw [hlhs, hrhs, fiveProd_snd_dualNumber X n]
    simp only [invariantINum_def, dualI1NumBbar_def, dualI1CoeffAbar, fiveProd_def, x, y,
      TrivSqZeroExt.snd_add, DualNumber.snd_mul, TrivSqZeroExt.fst_add,
      TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_pow, TrivSqZeroExt.snd_pow,
      Nat.pred_eq_sub_one, Nat.reduceSub]
    ring

/-- The 3-parameter scaling symmetry
`(A_-, A_+, B) ↦ (x_{2k-1} ↦ A_- x_{2k-1}, x_{2k} ↦ A_+ x_{2k}, x_n ↦ B^n x_n)` over any
commutative ring `R`, defined for integer indices `n : ℤ` using units `(A₋ A₊ B : Rˣ)`. -/
def scaleParityShift [CommRing R] (Aminus Aplus B : Rˣ) (x : ℤ → R) (n : ℤ) : R :=
  (if n % 2 = 0 then (Aplus : R) else (Aminus : R)) * ((B ^ n : Rˣ) : R) * x n

theorem scaleParityShift_def [CommRing R] (Aminus Aplus B : Rˣ) (x : ℤ → R) (n : ℤ) :
    scaleParityShift Aminus Aplus B x n =
      (if n % 2 = 0 then (Aplus : R) else (Aminus : R)) * ((B ^ n : Rˣ) : R) * x n :=
  rfl

/-- Scaling by `(A_-, A_+, B) ∈ (Rˣ)³` preserves `IsSomos5 α β` (and hence `IsDualSomos5 α β`
when `R = DualNumber S`). -/
theorem isSomos5_scaleParityShift [CommRing R] (Aminus Aplus B : Rˣ) {α β : R} {x : ℤ → R}
    (hx : IsSomos5 α β x) :
    IsSomos5 α β (scaleParityShift Aminus Aplus B x) := by
  intro n
  have hn := hx n
  have hB1 : (B ^ n : Rˣ) * B ^ (n + 5) = B ^ (n + 1) * B ^ (n + 4) := by
    rw [← zpow_add, ← zpow_add]; congr 1; ring
  have hB2 : (B ^ n : Rˣ) * B ^ (n + 5) = B ^ (n + 2) * B ^ (n + 3) := by
    rw [← zpow_add, ← zpow_add]; congr 1; ring
  have hB1' : ((B ^ n : Rˣ) : R) * ((B ^ (n + 5) : Rˣ) : R) =
      ((B ^ (n + 1) : Rˣ) : R) * ((B ^ (n + 4) : Rˣ) : R) := by
    simpa [Units.val_mul] using congrArg Units.val hB1
  have hB2' : ((B ^ n : Rˣ) : R) * ((B ^ (n + 5) : Rˣ) : R) =
      ((B ^ (n + 2) : Rˣ) : R) * ((B ^ (n + 3) : Rˣ) : R) := by
    simpa [Units.val_mul] using congrArg Units.val hB2
  simp only [scaleParityShift_def]
  have h14 :
      (if n % 2 = 0 then (Aplus : R) else (Aminus : R)) *
        (if (n + 5) % 2 = 0 then (Aplus : R) else (Aminus : R)) =
      (if (n + 1) % 2 = 0 then (Aplus : R) else (Aminus : R)) *
        (if (n + 4) % 2 = 0 then (Aplus : R) else (Aminus : R)) := by
    by_cases h : n % 2 = 0
    · have h1 : (n + 1) % 2 ≠ 0 := by omega
      have h4 : (n + 4) % 2 = 0 := by omega
      have h5 : (n + 5) % 2 ≠ 0 := by omega
      simp [h, h1, h4, h5, mul_comm]
    · have h1 : (n + 1) % 2 = 0 := by omega
      have h4 : (n + 4) % 2 ≠ 0 := by omega
      have h5 : (n + 5) % 2 = 0 := by omega
      simp [h, h1, h4, h5, mul_comm]
  have h23 :
      (if n % 2 = 0 then (Aplus : R) else (Aminus : R)) *
        (if (n + 5) % 2 = 0 then (Aplus : R) else (Aminus : R)) =
      (if (n + 2) % 2 = 0 then (Aplus : R) else (Aminus : R)) *
        (if (n + 3) % 2 = 0 then (Aplus : R) else (Aminus : R)) := by
    by_cases h : n % 2 = 0
    · have h2 : (n + 2) % 2 = 0 := by omega
      have h3 : (n + 3) % 2 ≠ 0 := by omega
      have h5 : (n + 5) % 2 ≠ 0 := by omega
      simp [h, h2, h3, h5]
    · have h3 : (n + 3) % 2 = 0 := by omega
      have h5 : (n + 5) % 2 = 0 := by omega
      simp [h, h3, h5]
  calc
    ((if n % 2 = 0 then (Aplus : R) else (Aminus : R)) * ((B ^ n : Rˣ) : R) * x n) *
        ((if (n + 5) % 2 = 0 then (Aplus : R) else (Aminus : R)) * ((B ^ (n + 5) : Rˣ) : R) *
          x (n + 5))
        = ((if n % 2 = 0 then (Aplus : R) else (Aminus : R)) *
            (if (n + 5) % 2 = 0 then (Aplus : R) else (Aminus : R))) *
            (((B ^ n : Rˣ) : R) * ((B ^ (n + 5) : Rˣ) : R)) * (x n * x (n + 5)) := by ring
    _ = ((if n % 2 = 0 then (Aplus : R) else (Aminus : R)) *
            (if (n + 5) % 2 = 0 then (Aplus : R) else (Aminus : R))) *
            (((B ^ n : Rˣ) : R) * ((B ^ (n + 5) : Rˣ) : R)) *
            (α * x (n + 1) * x (n + 4) + β * x (n + 2) * x (n + 3)) := by rw [hn]
    _ = α * ((if (n + 1) % 2 = 0 then (Aplus : R) else (Aminus : R)) *
            ((B ^ (n + 1) : Rˣ) : R) * x (n + 1)) *
          ((if (n + 4) % 2 = 0 then (Aplus : R) else (Aminus : R)) *
            ((B ^ (n + 4) : Rˣ) : R) * x (n + 4)) +
        β * ((if (n + 2) % 2 = 0 then (Aplus : R) else (Aminus : R)) *
            ((B ^ (n + 2) : Rˣ) : R) * x (n + 2)) *
          ((if (n + 3) % 2 = 0 then (Aplus : R) else (Aminus : R)) *
            ((B ^ (n + 3) : Rˣ) : R) * x (n + 3)) := by
          rw [mul_add]
          congr 1
          · rw [h14, hB1']; ring
          · rw [h23, hB2']; ring

/-- Evaluating `dualUnitInv` on the dual-number scaling `B = 1 + b * ε` gives
`B^n = 1 + n * b * ε`. -/
theorem unitExpEps_zpow [CommRing R] (b : R) (n : ℤ) :
    (((expEps R (Multiplicative.ofAdd b)) ^ n : (DualNumber R)ˣ) : DualNumber R) =
      inl 1 + inr ((n : R) * b) := by
  have hm : (expEps R (Multiplicative.ofAdd b) : (DualNumber R)ˣ) ^ n =
      expEps R (Multiplicative.ofAdd ((n : R) * b)) := by
    calc (expEps R (Multiplicative.ofAdd b)) ^ n
        = expEps R (Multiplicative.ofAdd (n • b)) := by
            rw [← map_zpow]; rfl
      _ = expEps R (Multiplicative.ofAdd ((n : R) * b)) := by simp [zsmul_eq_mul]
  rw [hm, DualNumber.coe_expEps]
  ext <;> simp

end DualAlgebraAndSymmetries

section HankelMatrix

namespace NumberWall

/-- The `m × m` Hankel matrix `(b (offset + i + j))_{0 ≤ i, j < m}`. -/
def hankelMatrix {R : Type*} (b : ℕ → R) (m offset : ℕ) : Matrix (Fin m) (Fin m) R :=
  Matrix.of fun i j ↦ b (offset + i.val + j.val)

@[simp]
theorem hankelMatrix_apply {R : Type*} (b : ℕ → R) (m offset : ℕ) (i j : Fin m) :
    hankelMatrix b m offset i j = b (offset + i.val + j.val) :=
  rfl

/-- The `m × m` Hankel determinant `det (b (offset + i + j))_{0 ≤ i, j < m}`. -/
def hankelDet {R : Type*} [CommRing R] (b : ℕ → R) (m offset : ℕ) : R :=
  (hankelMatrix b m offset).det

theorem hankelDet_def {R : Type*} [CommRing R] (b : ℕ → R) (m offset : ℕ) :
    hankelDet b m offset = (hankelMatrix b m offset).det :=
  rfl

@[simp]
theorem hankelDet_zero {R : Type*} [CommRing R] (b : ℕ → R) (offset : ℕ) :
    hankelDet b 0 offset = 1 := by
  simp [hankelDet]

end NumberWall

end HankelMatrix

end Papers.arxiv_2409_00406

end
