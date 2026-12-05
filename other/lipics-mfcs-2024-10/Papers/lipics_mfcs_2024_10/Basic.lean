module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melissa Antonelli, Arnaud Durand, and
   Juha Kontinen, "A New Characterization of $\mathrm{FAC}^{0}$ via Discrete Ordinary
   Differential Equations", lipics-mfcs-2024-10, DOI:
   https://doi.org/10.4230/LIPIcs.MFCS.2024.10. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.Size

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Basic Arithmetic, Discrete ODEs, and Restricted Length-ODE Schemas

This module formalizes Section 2.1, Section 2.2 (Definitions 1 and 7), and Section 3.1 of
Melissa Antonelli, Arnaud Durand, and Juha Kontinen, *"A New Characterization of FAC⁰ via Discrete
Ordinary Differential Equations"* (LIPIcs MFCS 2024, doi:10.4230/LIPIcs.MFCS.2024.10).

## Main definitions

- Binary arithmetic primitives (Notation 1): `binLen` (`ℓ`), `alpha` (`α`), `div2`, `s0`, `s1`,
  `sgInt`, `sgNat`, `cosgNat`, `bitOf` (`BIT`), `smash` (`#`).
- Discrete `λ`-ODEs and linear `λ`-ODEs over `ℤ` (Definitions 2, 3, 4): `IsLambdaODE`,
  `IsLengthODE`, `SgPolyExpr`, `SgPolyExpr.deg`, `IsEssConst`, `IsEssLinear`, `IsLinearLengthODE`.
- Bounded recursion on notation (Definition 1, `IsBRN`) and concatenation recursion on notation
  (Definition 7, `IsCRN`, `crn`).
- Restricted length-ODE schemas over `ℕ` (Definitions 10, 14, 16, 23, 25):
  `IsLengthODE1` / `lengthODE1`, `IsLengthODE2` / `lengthODE2`, `IsLengthODE3` / `lengthODE3`,
  `IsLengthODE2Star` / `lengthODE2Star`, `IsLengthODE1Star` / `lengthODE1Star`.

## Main results

- Fundamental closed-form solutions for length-ODEs (`isLengthODE_eq_sum`,
  `isLinearLengthODE_eq_sum`), Example 5 (`twoPowLen_isLinearLengthODE`,
  `shiftPowLen_isLinearLengthODE`), and each restricted schema (`lengthODE1_eq_sum`,
  `lengthODE2_eq_sum`, `lengthODE3_eq_div`, `lengthODE1Star_eq_sum`).
- Remark 11 (`sgNat_le_one`, `eq_sgNat_of_le_one`) and Remark 13
  (`exists_le_binLen_via_lengthODE1`, `forall_le_binLen_via_lengthODE1`).
-/

public section

namespace Papers.lipics_mfcs_2024_10

open Finset

/-! ### Notation 1: Binary Length and Basic Arithmetic Primitives -/

/-- Binary length `ℓ(x)` (Notation 1): `ℓ(0) = 0`, and `ℓ(x) = ⌈log₂(x + 1)⌉` for `x ≠ 0`. -/
@[expose] def binLen (x : ℕ) : ℕ := Nat.size x

/-- `α(u) = 2^u - 1` (Notation 1): the greatest natural number of binary length `u`. -/
@[expose] def alpha (u : ℕ) : ℕ := 2 ^ u - 1

/-- Integer division by `2` on `ℕ` (Notation 1). -/
@[expose] def div2 (x : ℕ) : ℕ := x / 2

/-- Binary successor `s₀(x) = 2x` (Definition 1). -/
@[expose] def s0 (x : ℕ) : ℕ := 2 * x

/-- Binary successor `s₁(x) = 2x + 1` (Definition 1). -/
@[expose] def s1 (x : ℕ) : ℕ := 2 * x + 1

/-- Sign function `sg : ℤ → ℤ` taking value `1` for `x > 0` and `0` otherwise (Section 2.1). -/
@[expose] def sgInt (x : ℤ) : ℤ := if 0 < x then 1 else 0

/-- Sign function `sg : ℕ → ℕ` taking value `1` for `x > 0` and `0` for `x = 0`. -/
@[expose] def sgNat (x : ℕ) : ℕ := if 0 < x then 1 else 0

/-- Co-sign function `cosg(x) = 1 - sg(x)` on `ℕ` (Remark 13). -/
@[expose] def cosgNat (x : ℕ) : ℕ := 1 - sgNat x

/-- The `y`-th binary bit `BIT(x, y)` of `x` (0-indexed from the least significant bit). -/
@[expose] def bitOf (x y : ℕ) : ℕ := if x.testBit y then 1 else 0

/-- The smash function `x # y = 2^(ℓ(x) * ℓ(y))` (Section 2.2). -/
@[expose] def smash (x y : ℕ) : ℕ := 2 ^ (binLen x * binLen y)

/-- Binary population count `bcount(x)` (Example 24): the sum of the binary bits of `x`. -/
@[expose] def bcount (x : ℕ) : ℕ := ∑ u ∈ Finset.range (binLen x), bitOf x u

@[simp] theorem binLen_zero : binLen 0 = 0 := Nat.size_zero

@[simp] theorem binLen_one : binLen 1 = 1 := by simp [binLen]

theorem binLen_eq_zero_iff {x : ℕ} : binLen x = 0 ↔ x = 0 := Nat.size_eq_zero

theorem binLen_pos_iff {x : ℕ} : 0 < binLen x ↔ 0 < x := by
  rw [Nat.pos_iff_ne_zero, Nat.pos_iff_ne_zero, ne_eq, binLen_eq_zero_iff]

theorem lt_two_pow_binLen (x : ℕ) : x < 2 ^ binLen x := Nat.lt_size_self x

theorem two_pow_pred_le_of_pos {x : ℕ} (hx : 0 < x) : 2 ^ (binLen x - 1) ≤ x := by
  have h1 : 1 ≤ binLen x := binLen_pos_iff.mpr hx
  have h := Nat.size_le.mp (show binLen x ≤ binLen x from le_rfl)
  by_contra hlt
  push Not at hlt
  have hle : binLen x ≤ binLen x - 1 := Nat.size_le.mpr hlt
  omega

theorem binLen_le_iff {x k : ℕ} : binLen x ≤ k ↔ x < 2 ^ k := Nat.size_le

theorem lt_binLen_iff {x k : ℕ} : k < binLen x ↔ 2 ^ k ≤ x := by
  rw [← not_le, binLen_le_iff, not_lt]

theorem binLen_mono : Monotone binLen := fun _ _ h ↦ Nat.size_le_size h

@[simp] theorem binLen_two_pow (k : ℕ) : binLen (2 ^ k) = k + 1 := by
  apply le_antisymm
  · rw [binLen_le_iff, pow_succ]
    have : 0 < 2 ^ k := Nat.two_pow_pos k
    omega
  · by_contra h
    have hle : binLen (2 ^ k) ≤ k := by omega
    rw [binLen_le_iff] at hle
    omega

@[simp] theorem binLen_alpha (u : ℕ) : binLen (alpha u) = u := by
  cases u with
  | zero => simp [alpha]
  | succ u =>
    apply le_antisymm
    · rw [binLen_le_iff, alpha]
      have : 0 < 2 ^ (u + 1) := Nat.two_pow_pos (u + 1)
      omega
    · by_contra h
      have hle : binLen (alpha (u + 1)) ≤ u := by omega
      rw [binLen_le_iff, alpha, pow_succ] at hle
      have : 1 ≤ 2 ^ u := Nat.one_le_two_pow
      omega

theorem alpha_add_one (u : ℕ) : alpha u + 1 = 2 ^ u := by
  have : 1 ≤ 2 ^ u := Nat.one_le_two_pow
  simp only [alpha]
  omega

theorem binLen_succ_eq_ite (x : ℕ) :
    binLen (x + 1) = if x = alpha (binLen x) then binLen x + 1 else binLen x := by
  have hlt := lt_two_pow_binLen x
  have hpow : 1 ≤ 2 ^ binLen x := Nat.one_le_two_pow
  split_ifs with hx
  · conv_lhs => rw [hx, alpha_add_one, binLen_two_pow]
  · apply le_antisymm
    · rw [binLen_le_iff]
      simp only [alpha] at hx
      omega
    · exact binLen_mono (Nat.le_succ x)

theorem binLen_succ_sub_binLen (x : ℕ) :
    binLen (x + 1) - binLen x = if x = alpha (binLen x) then 1 else 0 := by
  rw [binLen_succ_eq_ite]
  split_ifs <;> omega

theorem binLen_succ_sub_binLen_int (x : ℕ) :
    (binLen (x + 1) : ℤ) - (binLen x : ℤ) = if x = alpha (binLen x) then 1 else 0 := by
  rw [binLen_succ_eq_ite]
  split_ifs <;> push_cast <;> omega

theorem binLen_s1 (x : ℕ) : binLen (2 * x + 1) = binLen x + 1 := by
  have h1 := lt_two_pow_binLen x
  apply le_antisymm
  · rw [binLen_le_iff, pow_succ]
    omega
  · cases x with
    | zero => simp
    | succ x =>
      have h2 : 2 ^ (binLen (x + 1) - 1) ≤ x + 1 := two_pow_pred_le_of_pos (Nat.succ_pos x)
      have hp : 1 ≤ binLen (x + 1) := binLen_pos_iff.mpr (Nat.succ_pos x)
      have h3 : 2 ^ binLen (x + 1) ≤ 2 * (x + 1) + 1 := by
        have heq : 2 ^ binLen (x + 1) = 2 * 2 ^ (binLen (x + 1) - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel hp]
        omega
      by_contra h
      have hle : binLen (2 * (x + 1) + 1) ≤ binLen (x + 1) := by omega
      rw [binLen_le_iff] at hle
      omega

theorem binLen_s0_of_pos {x : ℕ} (hx : 0 < x) : binLen (2 * x) = binLen x + 1 := by
  have h1 := lt_two_pow_binLen x
  have h2 := two_pow_pred_le_of_pos hx
  have hp : 1 ≤ binLen x := binLen_pos_iff.mpr hx
  apply le_antisymm
  · rw [binLen_le_iff, pow_succ]
    omega
  · have h3 : 2 ^ binLen x ≤ 2 * x := by
      have heq : 2 ^ binLen x = 2 * 2 ^ (binLen x - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hp]
      omega
    by_contra h
    have hle : binLen (2 * x) ≤ binLen x := by omega
    rw [binLen_le_iff] at hle
    omega

theorem binLen_div_two (x : ℕ) : binLen (x / 2) = binLen x - 1 := by
  rcases eq_or_ne (x / 2) 0 with h0 | hne
  · rw [h0, binLen_zero]
    have hx : x ≤ 1 := by omega
    interval_cases x <;> simp
  · have hpos : 0 < x / 2 := Nat.pos_of_ne_zero hne
    rcases Nat.even_or_odd' x with ⟨k, rfl | rfl⟩
    · have hk : 0 < k := by omega
      rw [Nat.mul_div_right k (by omega), binLen_s0_of_pos hk]
      omega
    · have hdiv : (2 * k + 1) / 2 = k := by omega
      rw [hdiv, binLen_s1]
      omega

theorem binLen_mul_two_pow_of_pos {x : ℕ} (hx : 0 < x) (k : ℕ) :
    binLen (x * 2 ^ k) = binLen x + k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← mul_assoc, mul_comm (x * 2 ^ k) 2,
      binLen_s0_of_pos (Nat.mul_pos hx (Nat.two_pow_pos k)), ih]
    omega

theorem bitOf_eq_div_mod (x y : ℕ) : bitOf x y = (x / 2 ^ y) % 2 := by
  simp only [bitOf, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
  have hlt : (x / 2 ^ y) % 2 < 2 := Nat.mod_lt _ (by omega)
  split_ifs with h <;> omega

theorem bitOf_le_one (x y : ℕ) : bitOf x y ≤ 1 := by
  rw [bitOf_eq_div_mod]
  omega

theorem bitOf_eq_zero_of_ge {x y : ℕ} (hy : binLen x ≤ y) : bitOf x y = 0 := by
  rw [bitOf_eq_div_mod]
  have h1 : x < 2 ^ y := (lt_two_pow_binLen x).trans_le (Nat.pow_le_pow_right (by omega) hy)
  rw [Nat.div_eq_of_lt h1, Nat.zero_mod]

theorem sum_bitOf_mul_two_pow (x : ℕ) :
    ∑ u ∈ Finset.range (binLen x), bitOf x u * 2 ^ u = x := by
  have hgen : ∀ n, ∀ y, y < 2 ^ n → ∑ u ∈ Finset.range n, bitOf y u * 2 ^ u = y := by
    intro n
    induction n with
    | zero =>
      intro y hy
      simp at hy
      simp [hy]
    | succ n ih =>
      intro y hy
      rw [Finset.sum_range_succ']
      have hdiv : y / 2 < 2 ^ n := by rw [pow_succ] at hy; omega
      have hstep : ∑ k ∈ Finset.range n, bitOf y (k + 1) * 2 ^ (k + 1) =
          2 * ∑ k ∈ Finset.range n, bitOf (y / 2) k * 2 ^ k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [bitOf_eq_div_mod, bitOf_eq_div_mod, pow_succ', Nat.div_div_eq_div_mul,
          mul_comm 2 (2 ^ k)]
        ring
      rw [hstep, ih (y / 2) hdiv, bitOf_eq_div_mod]
      simp only [pow_zero, Nat.div_one, mul_one]
      omega
  exact hgen (binLen x) x (lt_two_pow_binLen x)

@[simp] theorem sgNat_zero : sgNat 0 = 0 := rfl

theorem sgNat_eq_one_iff {x : ℕ} : sgNat x = 1 ↔ 0 < x := by
  simp [sgNat]

theorem sgNat_eq_zero_iff {x : ℕ} : sgNat x = 0 ↔ x = 0 := by
  simp [sgNat]

theorem sgNat_le_one (x : ℕ) : sgNat x ≤ 1 := by
  simp only [sgNat]
  split_ifs <;> omega

/-- Remark 11: any `{0, 1}`-valued function equals its own `sg`. -/
theorem eq_sgNat_of_le_one {x : ℕ} (hx : x ≤ 1) : x = sgNat x := by
  interval_cases x <;> rfl

theorem cosgNat_le_one (x : ℕ) : cosgNat x ≤ 1 := by
  simp only [cosgNat]
  omega

theorem cosgNat_eq_one_iff {x : ℕ} : cosgNat x = 1 ↔ x = 0 := by
  simp only [cosgNat, sgNat]
  split_ifs <;> simp <;> omega

theorem cosgNat_eq_zero_iff {x : ℕ} : cosgNat x = 0 ↔ 0 < x := by
  simp only [cosgNat, sgNat]
  split_ifs <;> simp <;> omega

/-! ### Section 2.1: Bounded Recursion on Notation, `λ`-ODEs, and `sg`-Polynomials -/

/-- Definition 1 (Bounded Recursion on Notation, BRN): `f : ℕ^(p+1) → ℕ` is defined by BRN from
`g, h₀, h₁, k` if `f(0, y) = g(y)`, `f(2x, y) = h₀(f(x, y), x, y)` for `x ≠ 0`,
`f(2x + 1, y) = h₁(f(x, y), x, y)`, and `f(x, y) ≤ k(x, y)`. -/
def IsBRN {p : ℕ} (g : (Fin p → ℕ) → ℕ)
    (h0 h1 : ℕ → (Fin (p + 1) → ℕ) → ℕ)
    (k f : (Fin (p + 1) → ℕ) → ℕ) : Prop :=
  (∀ y, f (Fin.cons 0 y) = g y) ∧
  (∀ x y, x ≠ 0 → f (Fin.cons (s0 x) y) = h0 (f (Fin.cons x y)) (Fin.cons x y)) ∧
  (∀ x y, f (Fin.cons (s1 x) y) = h1 (f (Fin.cons x y)) (Fin.cons x y)) ∧
  (∀ v, f v ≤ k v)

/-- Definition 2 (`λ`-ODE Schema): `∂f(x, y) / ∂λ = h(f(x, y), x, y)` means
`f(x + 1, y) = f(x, y) + (λ(x + 1, y) - λ(x, y)) * h(f(x, y), x, y)`. -/
def IsLambdaODE {p d : ℕ} (lam : (Fin (p + 1) → ℕ) → ℤ)
    (h : (Fin d → ℤ) → (Fin (p + 1) → ℕ) → (Fin d → ℤ))
    (f : (Fin (p + 1) → ℕ) → (Fin d → ℤ)) : Prop :=
  ∀ x y i,
    f (Fin.cons (x + 1) y) i =
      f (Fin.cons x y) i +
        (lam (Fin.cons (x + 1) y) - lam (Fin.cons x y)) * h (f (Fin.cons x y)) (Fin.cons x y) i

/-- Specialization of Definition 2 to `λ(x, y) = ℓ(x)` (length-ODE). -/
def IsLengthODE {p d : ℕ}
    (h : (Fin d → ℤ) → (Fin (p + 1) → ℕ) → (Fin d → ℤ))
    (f : (Fin (p + 1) → ℕ) → (Fin d → ℤ)) : Prop :=
  IsLambdaODE (fun v ↦ (binLen (v 0) : ℤ)) h f

/-- Any solution of a length-ODE is constant on integers of the same binary length. -/
theorem isLengthODE_eq_of_binLen_eq {p d : ℕ}
    {h : (Fin d → ℤ) → (Fin (p + 1) → ℕ) → (Fin d → ℤ)}
    {f : (Fin (p + 1) → ℕ) → (Fin d → ℤ)}
    (hf : IsLengthODE h f) :
    ∀ x y, f (Fin.cons x y) = f (Fin.cons (alpha (binLen x)) y) := by
  have hstep : ∀ u k, k < 2 ^ u →
      ∀ y, f (Fin.cons (2 ^ u + k) y) = f (Fin.cons (2 ^ u) y) := by
    intro u k
    induction k with
    | zero => intro _ _; rfl
    | succ k ih =>
      intro hk y
      have hlen1 : binLen (2 ^ u + k) = u + 1 := by
        apply le_antisymm
        · rw [binLen_le_iff, pow_succ]; omega
        · by_contra hlt
          have hle : binLen (2 ^ u + k) ≤ u := by omega
          rw [binLen_le_iff] at hle; omega
      have hlen2 : binLen (2 ^ u + k + 1) = u + 1 := by
        apply le_antisymm
        · rw [binLen_le_iff, pow_succ]; omega
        · by_contra hlt
          have hle : binLen (2 ^ u + k + 1) ≤ u := by omega
          rw [binLen_le_iff] at hle; omega
      funext i
      have hode := hf (2 ^ u + k) y i
      simp only [Fin.cons_zero] at hode
      rw [show 2 ^ u + (k + 1) = 2 ^ u + k + 1 by omega, hode, hlen1, hlen2, sub_self,
        zero_mul, add_zero]
      exact congrFun (ih (by omega) y) i
  intro x y
  cases x with
  | zero => simp [alpha]
  | succ x =>
    set u := binLen (x + 1) - 1
    have hu : binLen (x + 1) = u + 1 := by
      have : 1 ≤ binLen (x + 1) := binLen_pos_iff.mpr (Nat.succ_pos x)
      omega
    have hge : 2 ^ u ≤ x + 1 := two_pow_pred_le_of_pos (Nat.succ_pos x)
    have hlt : x + 1 < 2 ^ (u + 1) := by rw [← hu]; exact lt_two_pow_binLen (x + 1)
    have h1 := hstep u (x + 1 - 2 ^ u) (by rw [pow_succ] at hlt; omega) y
    have h2 := hstep u (2 ^ u - 1) (by have := Nat.two_pow_pos u; omega) y
    rw [show 2 ^ u + (x + 1 - 2 ^ u) = x + 1 by omega] at h1
    rw [show 2 ^ u + (2 ^ u - 1) = alpha (binLen (x + 1)) by
      rw [hu, alpha, pow_succ]; have := Nat.two_pow_pos u; omega] at h2
    exact h1.trans h2.symm

/-- Fundamental closed-form summation formula for a length-ODE (Section 2.1):
`f(x, y) = f(0, y) + ∑_{u < ℓ(x)} h(f(α(u), y), α(u), y)`. -/
theorem isLengthODE_eq_sum {p d : ℕ}
    {h : (Fin d → ℤ) → (Fin (p + 1) → ℕ) → (Fin d → ℤ)}
    {f : (Fin (p + 1) → ℕ) → (Fin d → ℤ)}
    (hf : IsLengthODE h f) (x : ℕ) (y : Fin p → ℕ) (i : Fin d) :
    f (Fin.cons x y) i =
      f (Fin.cons 0 y) i +
        ∑ u ∈ Finset.range (binLen x),
          h (f (Fin.cons (alpha u) y)) (Fin.cons (alpha u) y) i := by
  have hmain : ∀ m, f (Fin.cons (alpha m) y) i =
      f (Fin.cons 0 y) i +
        ∑ u ∈ Finset.range m,
          h (f (Fin.cons (alpha u) y)) (Fin.cons (alpha u) y) i := by
    intro m
    induction m with
    | zero => simp [alpha]
    | succ m ih =>
      have hode := hf (alpha m) y i
      simp only [Fin.cons_zero] at hode
      rw [alpha_add_one, binLen_two_pow, binLen_alpha] at hode
      have hdiff : ((m + 1 : ℕ) : ℤ) - (m : ℤ) = 1 := by push_cast; ring
      rw [hdiff, one_mul] at hode
      have heq := congrFun (isLengthODE_eq_of_binLen_eq hf (2 ^ m) y) i
      rw [binLen_two_pow] at heq
      rw [← heq, hode, ih, Finset.sum_range_succ, add_assoc]
  rw [congrFun (isLengthODE_eq_of_binLen_eq hf x y) i, hmain]

/-- Definition 3 (`sg`-polynomial expression): built from integer constants, variables,
`+`, `-`, `×`, and `sg`. -/
inductive SgPolyExpr (n : ℕ) : Type
  | const (c : ℤ) : SgPolyExpr n
  | var (idx : Fin n) : SgPolyExpr n
  | add (P Q : SgPolyExpr n) : SgPolyExpr n
  | sub (P Q : SgPolyExpr n) : SgPolyExpr n
  | mul (P Q : SgPolyExpr n) : SgPolyExpr n
  | sg (P : SgPolyExpr n) : SgPolyExpr n

/-- Evaluation of a `sg`-polynomial expression at an integer assignment. -/
def SgPolyExpr.eval {n : ℕ} (v : Fin n → ℤ) : SgPolyExpr n → ℤ
  | .const c => c
  | .var i => v i
  | .add P Q => P.eval v + Q.eval v
  | .sub P Q => P.eval v - Q.eval v
  | .mul P Q => P.eval v * Q.eval v
  | .sg P => sgInt (P.eval v)

/-- Definition 3: degree `deg(S, P)` of a set of variables `S` in a `sg`-polynomial expression. -/
def SgPolyExpr.deg {n : ℕ} (S : Finset (Fin n)) : SgPolyExpr n → ℕ
  | .const _ => 0
  | .var i => if i ∈ S then 1 else 0
  | .add P Q => max (P.deg S) (Q.deg S)
  | .sub P Q => max (P.deg S) (Q.deg S)
  | .mul P Q => P.deg S + Q.deg S
  | .sg _ => 0

/-- Definition 3: `P` is essentially constant in `S` when `deg(S, P) = 0`. -/
def SgPolyExpr.IsEssConst {n : ℕ} (S : Finset (Fin n)) (P : SgPolyExpr n) : Prop :=
  P.deg S = 0

/-- Definition 3: `P` is essentially linear in `S` when `deg(S, P) = 1`. -/
def SgPolyExpr.IsEssLinear {n : ℕ} (S : Finset (Fin n)) (P : SgPolyExpr n) : Prop :=
  P.deg S = 1

/-- Any `sg`-polynomial expression of degree at most `1` in a set of variables `S` splits
into an essentially constant linear combination of variables in `S` plus an essentially constant
term (Section 2.1, normal form for Definition 4). -/
theorem SgPolyExpr.exists_affine_decomp {n : ℕ} (S : Finset (Fin n)) (P : SgPolyExpr n)
    (hdeg : P.deg S ≤ 1) :
    ∃ (A : Fin n → SgPolyExpr n) (B : SgPolyExpr n),
      (∀ i, (A i).IsEssConst S) ∧ B.IsEssConst S ∧
      ∀ v, P.eval v = (∑ i ∈ S, (A i).eval v * v i) + B.eval v := by
  induction P with
  | const c =>
    refine ⟨fun _ ↦ .const 0, .const c, fun _ ↦ rfl, rfl, fun v ↦ ?_⟩
    simp [SgPolyExpr.eval]
  | var j =>
    by_cases hj : j ∈ S
    · refine ⟨fun i ↦ if i = j then .const 1 else .const 0, .const 0,
        fun i ↦ by dsimp only; split_ifs <;> rfl, rfl, fun v ↦ ?_⟩
      simp only [SgPolyExpr.eval, add_zero]
      rw [Finset.sum_eq_single j]
      · simp [SgPolyExpr.eval]
      · intro i _ hij
        simp [hij, SgPolyExpr.eval]
      · intro h; exact absurd hj h
    · refine ⟨fun _ ↦ .const 0, .var j, fun _ ↦ rfl, by simp [SgPolyExpr.IsEssConst,
        SgPolyExpr.deg, hj], fun v ↦ ?_⟩
      simp [SgPolyExpr.eval]
  | add P Q ihP ihQ =>
    simp only [SgPolyExpr.deg, Nat.max_le] at hdeg
    obtain ⟨AP, BP, hAP, hBP, hevP⟩ := ihP hdeg.1
    obtain ⟨AQ, BQ, hAQ, hBQ, hevQ⟩ := ihQ hdeg.2
    simp only [SgPolyExpr.IsEssConst] at hAP hBP hAQ hBQ
    refine ⟨fun i ↦ .add (AP i) (AQ i), .add BP BQ,
      fun i ↦ by simp [SgPolyExpr.IsEssConst, SgPolyExpr.deg, hAP i, hAQ i],
      by simp [SgPolyExpr.IsEssConst, SgPolyExpr.deg, hBP, hBQ], fun v ↦ ?_⟩
    simp only [SgPolyExpr.eval, hevP v, hevQ v, add_mul, Finset.sum_add_distrib]
    ring
  | sub P Q ihP ihQ =>
    simp only [SgPolyExpr.deg, Nat.max_le] at hdeg
    obtain ⟨AP, BP, hAP, hBP, hevP⟩ := ihP hdeg.1
    obtain ⟨AQ, BQ, hAQ, hBQ, hevQ⟩ := ihQ hdeg.2
    simp only [SgPolyExpr.IsEssConst] at hAP hBP hAQ hBQ
    refine ⟨fun i ↦ .sub (AP i) (AQ i), .sub BP BQ,
      fun i ↦ by simp [SgPolyExpr.IsEssConst, SgPolyExpr.deg, hAP i, hAQ i],
      by simp [SgPolyExpr.IsEssConst, SgPolyExpr.deg, hBP, hBQ], fun v ↦ ?_⟩
    simp only [SgPolyExpr.eval, hevP v, hevQ v, sub_mul, Finset.sum_sub_distrib]
    ring
  | mul P Q ihP ihQ =>
    simp only [SgPolyExpr.deg] at hdeg
    by_cases hP : P.deg S = 0
    · obtain ⟨AQ, BQ, hAQ, hBQ, hevQ⟩ := ihQ (by omega)
      simp only [SgPolyExpr.IsEssConst] at hAQ hBQ
      refine ⟨fun i ↦ .mul P (AQ i), .mul P BQ,
        fun i ↦ by simp [SgPolyExpr.IsEssConst, SgPolyExpr.deg, hP, hAQ i],
        by simp [SgPolyExpr.IsEssConst, SgPolyExpr.deg, hP, hBQ], fun v ↦ ?_⟩
      simp only [SgPolyExpr.eval, hevQ v, mul_add, Finset.mul_sum, mul_assoc]
    · have hQ : Q.deg S = 0 := by omega
      obtain ⟨AP, BP, hAP, hBP, hevP⟩ := ihP (by omega)
      simp only [SgPolyExpr.IsEssConst] at hAP hBP
      refine ⟨fun i ↦ .mul (AP i) Q, .mul BP Q,
        fun i ↦ by simp [SgPolyExpr.IsEssConst, SgPolyExpr.deg, hQ, hAP i],
        by simp [SgPolyExpr.IsEssConst, SgPolyExpr.deg, hQ, hBP], fun v ↦ ?_⟩
      simp only [SgPolyExpr.eval, hevP v, add_mul, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
  | sg P _ =>
    refine ⟨fun _ ↦ .const 0, .sg P, fun _ ↦ rfl, rfl, fun v ↦ ?_⟩
    simp [SgPolyExpr.eval]

/-- Definition 4 (Linear length-ODE in matrix form):
`f(0, y) = g(y)` and `∂f(x, y) / ∂ℓ = A(f(x, y), x, y) * f(x, y) + B(f(x, y), x, y)`. -/
def IsLinearLengthODE {p d : ℕ}
    (g : (Fin p → ℕ) → (Fin d → ℤ))
    (A : (Fin d → ℤ) → (Fin (p + 1) → ℕ) → Matrix (Fin d) (Fin d) ℤ)
    (B : (Fin d → ℤ) → (Fin (p + 1) → ℕ) → (Fin d → ℤ))
    (f : (Fin (p + 1) → ℕ) → (Fin d → ℤ)) : Prop :=
  (∀ y, f (Fin.cons 0 y) = g y) ∧
  IsLengthODE (fun z v ↦ Matrix.mulVec (A z v) z + B z v) f

/-- Ordered product `∏_{t = a}^{b - 1} M(t)` of matrices (with `1` when `b ≤ a`). -/
def matrixRangeProd {d : ℕ} (M : ℕ → Matrix (Fin d) (Fin d) ℤ) :
    ℕ → ℕ → Matrix (Fin d) (Fin d) ℤ
  | _, 0 => 1
  | a, b + 1 => if a ≤ b then M b * matrixRangeProd M a b else 1

theorem matrixRangeProd_self {d : ℕ} (M : ℕ → Matrix (Fin d) (Fin d) ℤ) (a : ℕ) :
    matrixRangeProd M a a = 1 := by
  cases a with
  | zero => rfl
  | succ a => simp [matrixRangeProd]

theorem matrixRangeProd_succ_of_le {d : ℕ} (M : ℕ → Matrix (Fin d) (Fin d) ℤ)
    {a b : ℕ} (hab : a ≤ b) :
    matrixRangeProd M a (b + 1) = M b * matrixRangeProd M a b := by
  simp [matrixRangeProd, hab]

/-- Closed-form matrix solution of a linear length-ODE (Section 2.1, equation after Def. 4):
`f(x, y) = (∏_{t=0}^{ℓ(x)-1} (I + A_t)) g(y) + ∑_{u<ℓ(x)} (∏_{t=u+1}^{ℓ(x)-1} (I + A_t)) B_u`. -/
theorem isLinearLengthODE_eq_sum {p d : ℕ}
    {g : (Fin p → ℕ) → (Fin d → ℤ)}
    {A : (Fin d → ℤ) → (Fin (p + 1) → ℕ) → Matrix (Fin d) (Fin d) ℤ}
    {B : (Fin d → ℤ) → (Fin (p + 1) → ℕ) → (Fin d → ℤ)}
    {f : (Fin (p + 1) → ℕ) → (Fin d → ℤ)}
    (hf : IsLinearLengthODE g A B f) (x : ℕ) (y : Fin p → ℕ) :
    let M : ℕ → Matrix (Fin d) (Fin d) ℤ := fun t ↦
      1 + A (f (Fin.cons (alpha t) y)) (Fin.cons (alpha t) y)
    let b : ℕ → Fin d → ℤ := fun u ↦
      B (f (Fin.cons (alpha u) y)) (Fin.cons (alpha u) y)
    f (Fin.cons x y) =
      Matrix.mulVec (matrixRangeProd M 0 (binLen x)) (g y) +
        ∑ u ∈ Finset.range (binLen x),
          Matrix.mulVec (matrixRangeProd M (u + 1) (binLen x)) (b u) := by
  intro M b
  have hmain : ∀ m, f (Fin.cons (alpha m) y) =
      Matrix.mulVec (matrixRangeProd M 0 m) (g y) +
        ∑ u ∈ Finset.range m,
          Matrix.mulVec (matrixRangeProd M (u + 1) m) (b u) := by
    intro m
    induction m with
    | zero =>
      simp only [alpha, pow_zero, Nat.sub_self, hf.1 y, matrixRangeProd, Finset.range_zero,
        Finset.sum_empty, add_zero, Matrix.one_mulVec]
    | succ m ih =>
      have hstep : f (Fin.cons (alpha (m + 1)) y) =
          Matrix.mulVec (M m) (f (Fin.cons (alpha m) y)) + b m := by
        have heq := isLengthODE_eq_of_binLen_eq hf.2 (2 ^ m) y
        rw [binLen_two_pow] at heq
        funext i
        have hode := hf.2 (alpha m) y i
        simp only [Fin.cons_zero] at hode
        rw [alpha_add_one, binLen_two_pow, binLen_alpha] at hode
        have hdiff : ((m + 1 : ℕ) : ℤ) - (m : ℤ) = 1 := by push_cast; ring
        rw [hdiff, one_mul] at hode
        rw [← congrFun heq i, hode]
        simp only [M, b, Pi.add_apply, Matrix.add_mulVec, Matrix.one_mulVec]
        ring
      rw [hstep, ih, Matrix.mulVec_add, Matrix.mulVec_mulVec,
        ← matrixRangeProd_succ_of_le M (Nat.zero_le m),
        Finset.sum_range_succ, matrixRangeProd_self, Matrix.one_mulVec, add_assoc]
      congr 1
      congr 1
      rw [Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      have hum : u + 1 ≤ m := Finset.mem_range.mp hu
      rw [Matrix.mulVec_mulVec, ← matrixRangeProd_succ_of_le M hum]
  rw [isLengthODE_eq_of_binLen_eq hf.2 x y, hmain]

/-- Example 5 (part 1): `x ↦ 2^(ℓ(x))` is the solution of `f(0) = 1`, `∂f/∂ℓ = f`. -/
theorem twoPowLen_isLinearLengthODE :
    IsLinearLengthODE (p := 0) (d := 1)
      (fun _ _ ↦ 1) (fun _ _ _ _ ↦ 1) (fun _ _ _ ↦ 0)
      (fun v _ ↦ (2 : ℤ) ^ binLen (v 0)) := by
  refine ⟨fun _ ↦ by funext _; simp, fun x y i ↦ ?_⟩
  simp only [Fin.cons_zero, Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one, one_mul,
    add_zero]
  rw [binLen_succ_sub_binLen_int, binLen_succ_eq_ite]
  split_ifs <;> ring

/-- Example 5 (part 2): `(x, y) ↦ 2^(ℓ(x)) * y` is the solution of `f(0, y) = y`, `∂f/∂ℓ = f`. -/
theorem shiftPowLen_isLinearLengthODE :
    IsLinearLengthODE (p := 1) (d := 1)
      (fun y _ ↦ (y 0 : ℤ)) (fun _ _ _ _ ↦ 1) (fun _ _ _ ↦ 0)
      (fun v _ ↦ (2 : ℤ) ^ binLen (v 0) * (v 1 : ℤ)) := by
  refine ⟨fun y ↦ by funext _; simp, fun x y i ↦ ?_⟩
  simp only [Fin.cons_zero, Fin.cons_one, Pi.add_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_one, one_mul, add_zero]
  rw [binLen_succ_sub_binLen_int, binLen_succ_eq_ite]
  split_ifs <;> ring

/-! ### Section 2.2: Concatenation Recursion on Notation (Definition 7) -/

/-- Definition 7 (Concatenation Recursion on Notation, CRN):
`f(0, y) = g(y)`, `f(2x, y) = 2 * f(x, y) + h₀(x, y)` for `x ≠ 0`,
`f(2x + 1, y) = 2 * f(x, y) + h₁(x, y)` for all `x`, where `h₀, h₁` take values in `{0, 1}`. -/
def IsCRN {p : ℕ} (g : (Fin p → ℕ) → ℕ) (h0 h1 f : (Fin (p + 1) → ℕ) → ℕ) : Prop :=
  (∀ v, h0 v ≤ 1) ∧ (∀ v, h1 v ≤ 1) ∧
  (∀ y, f (Fin.cons 0 y) = g y) ∧
  (∀ x y, x ≠ 0 → f (Fin.cons (s0 x) y) = 2 * f (Fin.cons x y) + h0 (Fin.cons x y)) ∧
  (∀ x y, f (Fin.cons (s1 x) y) = 2 * f (Fin.cons x y) + h1 (Fin.cons x y))

/-- Canonical function defined by CRN from `g, h₀, h₁` (clamping `h₀, h₁` modulo `2` if needed,
and agreeing exactly with `IsCRN` whenever `h₀, h₁ ≤ 1`). -/
def crnAux {p : ℕ} (g : (Fin p → ℕ) → ℕ) (h0 h1 : (Fin (p + 1) → ℕ) → ℕ)
    (y : Fin p → ℕ) : ℕ → ℕ
  | 0 => g y
  | x + 1 =>
    let q := (x + 1) / 2
    let r := (x + 1) % 2
    2 * crnAux g h0 h1 y q + (if r = 0 then h0 (Fin.cons q y) else h1 (Fin.cons q y))

/-- The CRN operator on `(Fin (p + 1) → ℕ) → ℕ`. -/
def crn {p : ℕ} (g : (Fin p → ℕ) → ℕ) (h0 h1 : (Fin (p + 1) → ℕ) → ℕ) :
    (Fin (p + 1) → ℕ) → ℕ :=
  fun v ↦ crnAux g h0 h1 (Fin.tail v) (v 0)

theorem crn_zero {p : ℕ} (g : (Fin p → ℕ) → ℕ) (h0 h1 : (Fin (p + 1) → ℕ) → ℕ)
    (y : Fin p → ℕ) : crn g h0 h1 (Fin.cons 0 y) = g y := by
  simp [crn, crnAux]

theorem crn_s0 {p : ℕ} (g : (Fin p → ℕ) → ℕ) (h0 h1 : (Fin (p + 1) → ℕ) → ℕ)
    {x : ℕ} (hx : x ≠ 0) (y : Fin p → ℕ) :
    crn g h0 h1 (Fin.cons (s0 x) y) =
      2 * crn g h0 h1 (Fin.cons x y) + h0 (Fin.cons x y) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hx
  have h1 : s0 (k + 1) = (2 * k + 1) + 1 := by simp [s0]; omega
  have hd : (2 * k + 1 + 1) / 2 = k + 1 := by omega
  have hm : (2 * k + 1 + 1) % 2 = 0 := by omega
  simp only [crn, Fin.cons_zero, Fin.tail_cons]
  rw [h1, crnAux.eq_2]
  simp only [hd, hm, ite_true]

theorem crn_s1 {p : ℕ} (g : (Fin p → ℕ) → ℕ) (h0 h1 : (Fin (p + 1) → ℕ) → ℕ)
    (x : ℕ) (y : Fin p → ℕ) :
    crn g h0 h1 (Fin.cons (s1 x) y) =
      2 * crn g h0 h1 (Fin.cons x y) + h1 (Fin.cons x y) := by
  have h1' : s1 x = (2 * x) + 1 := rfl
  have hd : (2 * x + 1) / 2 = x := by omega
  have hm : (2 * x + 1) % 2 = 1 := by omega
  simp only [crn, Fin.cons_zero, Fin.tail_cons]
  rw [h1', crnAux.eq_2]
  simp only [hd, hm, Nat.one_ne_zero, ite_false]

theorem crn_isCRN {p : ℕ} {g : (Fin p → ℕ) → ℕ} {h0 h1 : (Fin (p + 1) → ℕ) → ℕ}
    (hh0 : ∀ v, h0 v ≤ 1) (hh1 : ∀ v, h1 v ≤ 1) :
    IsCRN g h0 h1 (crn g h0 h1) :=
  ⟨hh0, hh1, crn_zero g h0 h1, fun _ y hx ↦ crn_s0 g h0 h1 hx y, crn_s1 g h0 h1⟩

theorem isCRN_unique {p : ℕ} {g : (Fin p → ℕ) → ℕ} {h0 h1 f : (Fin (p + 1) → ℕ) → ℕ}
    (hf : IsCRN g h0 h1 f) : f = crn g h0 h1 := by
  funext v
  rw [← Fin.cons_self_tail v]
  generalize Fin.tail v = y
  generalize v 0 = x
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    cases x with
    | zero => rw [hf.2.2.1 y, crn_zero]
    | succ x =>
      rcases Nat.even_or_odd' (x + 1) with ⟨q, hq | hq⟩
      · have hq0 : q ≠ 0 := by omega
        have hqlt : q < x + 1 := by omega
        rw [hq]
        change f (Fin.cons (s0 q) y) = crn g h0 h1 (Fin.cons (s0 q) y)
        rw [hf.2.2.2.1 q y hq0, crn_s0 g h0 h1 hq0 y, ih q hqlt]
      · have hqlt : q < x + 1 := by omega
        rw [hq]
        change f (Fin.cons (s1 q) y) = crn g h0 h1 (Fin.cons (s1 q) y)
        rw [hf.2.2.2.2 q y, crn_s1 g h0 h1 q y, ih q hqlt]

/-! ### Section 3.1 & 3.3: Restricted Length-ODE Schemas Over `ℕ` -/

/-- Definition 10 (`ℓ-ODE₁` Schema): `f(0, y) = g(y)` and `∂f(x, y) / ∂ℓ = f(x, y) + h(x, y)`
where `h` takes values in `{0, 1}`. -/
def IsLengthODE1 {p : ℕ} (g : (Fin p → ℕ) → ℕ) (h f : (Fin (p + 1) → ℕ) → ℕ) : Prop :=
  (∀ v, h v ≤ 1) ∧
  (∀ y, f (Fin.cons 0 y) = g y) ∧
  (∀ x y, f (Fin.cons (x + 1) y) =
    f (Fin.cons x y) +
      (binLen (x + 1) - binLen x) * (f (Fin.cons x y) + h (Fin.cons x y)))

/-- Definition 14 (`ℓ-ODE₂` Schema): `f(0, y) = g(y)` and
`∂f(x, y) / ∂ℓ = (2^(ℓ(k(y))) - 1) * f(x, y) + h(x, y)` where `h(x, y) ∈ {0, 1}` and
`h(x, y) ≠ 0 → k(y) ≠ 0`. -/
def IsLengthODE2 {p : ℕ} (g k : (Fin p → ℕ) → ℕ) (h f : (Fin (p + 1) → ℕ) → ℕ) : Prop :=
  (∀ v, h v ≤ 1) ∧
  (∀ x y, h (Fin.cons x y) ≠ 0 → k y ≠ 0) ∧
  (∀ y, f (Fin.cons 0 y) = g y) ∧
  (∀ x y, f (Fin.cons (x + 1) y) =
    f (Fin.cons x y) +
      (binLen (x + 1) - binLen x) *
        ((2 ^ binLen (k y) - 1) * f (Fin.cons x y) + h (Fin.cons x y)))

/-- Definition 23 (`ℓ-ODE₂*` Schema): same as `ℓ-ODE₂` without the `h(x, y) ≠ 0 → k(y) ≠ 0`
constraint. -/
def IsLengthODE2Star {p : ℕ} (g k : (Fin p → ℕ) → ℕ) (h f : (Fin (p + 1) → ℕ) → ℕ) : Prop :=
  (∀ v, h v ≤ 1) ∧
  (∀ y, f (Fin.cons 0 y) = g y) ∧
  (∀ x y, f (Fin.cons (x + 1) y) =
    f (Fin.cons x y) +
      (binLen (x + 1) - binLen x) *
        ((2 ^ binLen (k y) - 1) * f (Fin.cons x y) + h (Fin.cons x y)))

/-- Definition 25 (`ℓ-ODE₁*` Schema): `f(0, y) = g(y)` and
`∂f(x, y) / ∂ℓ = k(x, y) * f(x, y) + h(x, y)` where `h, k : ℕ^(p+1) → {0, 1}`. -/
def IsLengthODE1Star {p : ℕ} (g : (Fin p → ℕ) → ℕ) (h k f : (Fin (p + 1) → ℕ) → ℕ) : Prop :=
  (∀ v, h v ≤ 1) ∧ (∀ v, k v ≤ 1) ∧
  (∀ y, f (Fin.cons 0 y) = g y) ∧
  (∀ x y, f (Fin.cons (x + 1) y) =
    f (Fin.cons x y) +
      (binLen (x + 1) - binLen x) * (k (Fin.cons x y) * f (Fin.cons x y) + h (Fin.cons x y)))

/-- Definition 16 (`ℓ-ODE₃` Schema): `f(0, y) = g(y)` and `∂f(x, y) / ∂ℓ = -⌈f(x, y) / 2⌉`,
where `⌈z / 2⌉ = z - (z / 2)`. -/
def IsLengthODE3 {p : ℕ} (g : (Fin p → ℕ) → ℕ) (f : (Fin (p + 1) → ℕ) → ℕ) : Prop :=
  (∀ y, f (Fin.cons 0 y) = g y) ∧
  (∀ x y, f (Fin.cons (x + 1) y) =
    f (Fin.cons x y) -
      (binLen (x + 1) - binLen x) * (f (Fin.cons x y) - div2 (f (Fin.cons x y))))

/-- Explicit recursive solution of `ℓ-ODE₂*` (and hence `ℓ-ODE₂` and `ℓ-ODE₁`). -/
def lengthODE2Aux {p : ℕ} (g k : (Fin p → ℕ) → ℕ) (h : (Fin (p + 1) → ℕ) → ℕ)
    (y : Fin p → ℕ) : ℕ → ℕ
  | 0 => g y
  | x + 1 =>
    let cur := lengthODE2Aux g k h y x
    cur + (binLen (x + 1) - binLen x) * ((2 ^ binLen (k y) - 1) * cur + h (Fin.cons x y))

/-- Canonical solution operator for `ℓ-ODE₂` and `ℓ-ODE₂*`. -/
def lengthODE2 {p : ℕ} (g k : (Fin p → ℕ) → ℕ) (h : (Fin (p + 1) → ℕ) → ℕ) :
    (Fin (p + 1) → ℕ) → ℕ :=
  fun v ↦ lengthODE2Aux g k h (Fin.tail v) (v 0)

/-- Canonical solution operator for `ℓ-ODE₁` (special case of `ℓ-ODE₂` with `k(y) = 1`). -/
def lengthODE1 {p : ℕ} (g : (Fin p → ℕ) → ℕ) (h : (Fin (p + 1) → ℕ) → ℕ) :
    (Fin (p + 1) → ℕ) → ℕ :=
  lengthODE2 g (fun _ ↦ 1) h

/-- Explicit recursive solution of `ℓ-ODE₁*`. -/
def lengthODE1StarAux {p : ℕ} (g : (Fin p → ℕ) → ℕ) (h k : (Fin (p + 1) → ℕ) → ℕ)
    (y : Fin p → ℕ) : ℕ → ℕ
  | 0 => g y
  | x + 1 =>
    let cur := lengthODE1StarAux g h k y x
    cur + (binLen (x + 1) - binLen x) * (k (Fin.cons x y) * cur + h (Fin.cons x y))

/-- Canonical solution operator for `ℓ-ODE₁*`. -/
def lengthODE1Star {p : ℕ} (g : (Fin p → ℕ) → ℕ) (h k : (Fin (p + 1) → ℕ) → ℕ) :
    (Fin (p + 1) → ℕ) → ℕ :=
  fun v ↦ lengthODE1StarAux g h k (Fin.tail v) (v 0)

/-- Explicit recursive solution of `ℓ-ODE₃`. -/
def lengthODE3Aux {p : ℕ} (g : (Fin p → ℕ) → ℕ) (y : Fin p → ℕ) : ℕ → ℕ
  | 0 => g y
  | x + 1 =>
    let cur := lengthODE3Aux g y x
    cur - (binLen (x + 1) - binLen x) * (cur - div2 cur)

/-- Canonical solution operator for `ℓ-ODE₃`. -/
def lengthODE3 {p : ℕ} (g : (Fin p → ℕ) → ℕ) : (Fin (p + 1) → ℕ) → ℕ :=
  fun v ↦ lengthODE3Aux g (Fin.tail v) (v 0)

theorem lengthODE2_isLengthODE2Star {p : ℕ} {g k : (Fin p → ℕ) → ℕ}
    {h : (Fin (p + 1) → ℕ) → ℕ} (hh : ∀ v, h v ≤ 1) :
    IsLengthODE2Star g k h (lengthODE2 g k h) :=
  ⟨hh, fun _ ↦ rfl, fun _ _ ↦ rfl⟩

theorem lengthODE2_isLengthODE2 {p : ℕ} {g k : (Fin p → ℕ) → ℕ}
    {h : (Fin (p + 1) → ℕ) → ℕ} (hh : ∀ v, h v ≤ 1)
    (hk : ∀ x y, h (Fin.cons x y) ≠ 0 → k y ≠ 0) :
    IsLengthODE2 g k h (lengthODE2 g k h) :=
  ⟨hh, hk, fun _ ↦ rfl, fun _ _ ↦ rfl⟩

theorem lengthODE1_isLengthODE1 {p : ℕ} {g : (Fin p → ℕ) → ℕ}
    {h : (Fin (p + 1) → ℕ) → ℕ} (hh : ∀ v, h v ≤ 1) :
    IsLengthODE1 g h (lengthODE1 g h) := by
  refine ⟨hh, fun _ ↦ rfl, fun x y ↦ ?_⟩
  change lengthODE2Aux g (fun _ ↦ 1) h y (x + 1) = _
  simp [lengthODE2Aux, lengthODE1, lengthODE2]

theorem lengthODE1Star_isLengthODE1Star {p : ℕ} {g : (Fin p → ℕ) → ℕ}
    {h k : (Fin (p + 1) → ℕ) → ℕ} (hh : ∀ v, h v ≤ 1) (hk : ∀ v, k v ≤ 1) :
    IsLengthODE1Star g h k (lengthODE1Star g h k) :=
  ⟨hh, hk, fun _ ↦ rfl, fun _ _ ↦ rfl⟩

theorem lengthODE3_isLengthODE3 {p : ℕ} (g : (Fin p → ℕ) → ℕ) :
    IsLengthODE3 g (lengthODE3 g) :=
  ⟨fun _ ↦ rfl, fun _ _ ↦ rfl⟩

theorem isLengthODE2Star_unique {p : ℕ} {g k : (Fin p → ℕ) → ℕ}
    {h f : (Fin (p + 1) → ℕ) → ℕ} (hf : IsLengthODE2Star g k h f) :
    f = lengthODE2 g k h := by
  funext v
  rw [← Fin.cons_self_tail v]
  generalize Fin.tail v = y
  generalize v 0 = x
  induction x with
  | zero => exact hf.2.1 y
  | succ x ih =>
    rw [hf.2.2 x y, ih]
    rfl

theorem isLengthODE2_unique {p : ℕ} {g k : (Fin p → ℕ) → ℕ}
    {h f : (Fin (p + 1) → ℕ) → ℕ} (hf : IsLengthODE2 g k h f) :
    f = lengthODE2 g k h :=
  isLengthODE2Star_unique ⟨hf.1, hf.2.2.1, hf.2.2.2⟩

theorem isLengthODE1_unique {p : ℕ} {g : (Fin p → ℕ) → ℕ}
    {h f : (Fin (p + 1) → ℕ) → ℕ} (hf : IsLengthODE1 g h f) :
    f = lengthODE1 g h := by
  apply isLengthODE2Star_unique (k := fun _ ↦ 1)
  refine ⟨hf.1, hf.2.1, fun x y ↦ ?_⟩
  simpa using hf.2.2 x y

theorem isLengthODE1Star_unique {p : ℕ} {g : (Fin p → ℕ) → ℕ}
    {h k f : (Fin (p + 1) → ℕ) → ℕ} (hf : IsLengthODE1Star g h k f) :
    f = lengthODE1Star g h k := by
  funext v
  rw [← Fin.cons_self_tail v]
  generalize Fin.tail v = y
  generalize v 0 = x
  induction x with
  | zero => exact hf.2.2.1 y
  | succ x ih =>
    rw [hf.2.2.2 x y, ih]
    rfl

theorem isLengthODE3_unique {p : ℕ} {g : (Fin p → ℕ) → ℕ}
    {f : (Fin (p + 1) → ℕ) → ℕ} (hf : IsLengthODE3 g f) :
    f = lengthODE3 g := by
  funext v
  rw [← Fin.cons_self_tail v]
  generalize Fin.tail v = y
  generalize v 0 = x
  induction x with
  | zero => exact hf.1 y
  | succ x ih =>
    rw [hf.2 x y, ih]
    rfl

/-- `ℓ-ODE₁` is a special case of `ℓ-ODE₂` with `k(y) = 1`. -/
theorem isLengthODE2_of_isLengthODE1 {p : ℕ} {g : (Fin p → ℕ) → ℕ}
    {h f : (Fin (p + 1) → ℕ) → ℕ} (hf : IsLengthODE1 g h f) :
    IsLengthODE2 g (fun _ ↦ 1) h f := by
  refine ⟨hf.1, fun _ _ _ ↦ Nat.one_ne_zero, hf.2.1, fun x y ↦ ?_⟩
  simpa using hf.2.2 x y

/-- Helper: any recurrence `F (x + 1) = if binLen (x + 1) = binLen x then F x else step x (F x)`
depends only on `binLen x` and satisfies `F (alpha (m + 1)) = step (alpha m) (F (alpha m))`. -/
private theorem lengthRec_eq_of_step {α : Type*} (F : ℕ → α) (step : ℕ → α → α)
    (hstep : ∀ x, F (x + 1) = if x = alpha (binLen x) then step x (F x) else F x) :
    (∀ x, F x = F (alpha (binLen x))) ∧
    (∀ m, F (alpha (m + 1)) = step (alpha m) (F (alpha m))) := by
  have hconst : ∀ u k, k < 2 ^ u → F (2 ^ u + k) = F (2 ^ u) := by
    intro u k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      have hlen : binLen (2 ^ u + k) = u + 1 := by
        apply le_antisymm
        · rw [binLen_le_iff, pow_succ]; omega
        · by_contra hlt
          have hle : binLen (2 ^ u + k) ≤ u := by omega
          rw [binLen_le_iff] at hle; omega
      have hne : 2 ^ u + k ≠ alpha (binLen (2 ^ u + k)) := by
        rw [hlen, alpha, pow_succ]; omega
      rw [show 2 ^ u + (k + 1) = (2 ^ u + k) + 1 by omega, hstep]
      simp only [hne, ite_false]
      exact ih (by omega)
  have h1 : ∀ x, F x = F (alpha (binLen x)) := by
    intro x
    cases x with
    | zero => simp [alpha]
    | succ x =>
      set u := binLen (x + 1) - 1
      have hu : binLen (x + 1) = u + 1 := by
        have : 1 ≤ binLen (x + 1) := binLen_pos_iff.mpr (Nat.succ_pos x)
        omega
      have hge : 2 ^ u ≤ x + 1 := two_pow_pred_le_of_pos (Nat.succ_pos x)
      have hlt : x + 1 < 2 ^ (u + 1) := by rw [← hu]; exact lt_two_pow_binLen (x + 1)
      have ha := hconst u (x + 1 - 2 ^ u) (by rw [pow_succ] at hlt; omega)
      have hb := hconst u (2 ^ u - 1) (by have := Nat.two_pow_pos u; omega)
      rw [show 2 ^ u + (x + 1 - 2 ^ u) = x + 1 by omega] at ha
      rw [show 2 ^ u + (2 ^ u - 1) = alpha (binLen (x + 1)) by
        rw [hu, alpha, pow_succ]; have := Nat.two_pow_pos u; omega] at hb
      exact ha.trans hb.symm
  refine ⟨h1, fun m ↦ ?_⟩
  have hjump := hstep (alpha m)
  rw [alpha_add_one, binLen_alpha] at hjump
  simp only [ite_true] at hjump
  have h2 := h1 (2 ^ m)
  rw [binLen_two_pow] at h2
  rw [← h2, hjump]

/-- Closed-form solution of `ℓ-ODE₂` and `ℓ-ODE₂*` (Proofs of Propositions 15 & 20):
`f(x, y) = 2^(ℓ(k(y)) * ℓ(x)) * g(y) + ∑_{u < ℓ(x)} 2^(ℓ(k(y)) * (ℓ(x) - 1 - u)) * h(α(u), y)`.
-/
theorem lengthODE2_eq_sum {p : ℕ} (g k : (Fin p → ℕ) → ℕ) (h : (Fin (p + 1) → ℕ) → ℕ)
    (x : ℕ) (y : Fin p → ℕ) :
    lengthODE2 g k h (Fin.cons x y) =
      2 ^ (binLen (k y) * binLen x) * g y +
        ∑ u ∈ Finset.range (binLen x),
          2 ^ (binLen (k y) * (binLen x - 1 - u)) * h (Fin.cons (alpha u) y) := by
  set L := binLen (k y)
  have hpow : 1 ≤ 2 ^ L := Nat.one_le_two_pow
  have hrec := lengthRec_eq_of_step (fun t ↦ lengthODE2Aux g k h y t)
    (fun t cur ↦ 2 ^ L * cur + h (Fin.cons t y)) (fun t ↦ by
      simp only [lengthODE2Aux, binLen_succ_sub_binLen]
      split_ifs
      · simp only [one_mul]
        have hmul : (2 ^ L - 1) * lengthODE2Aux g k h y t + lengthODE2Aux g k h y t =
            2 ^ L * lengthODE2Aux g k h y t := by
          rw [← Nat.add_one_mul, Nat.sub_add_cancel hpow]
        dsimp only [L] at hmul ⊢
        linarith
      · simp)
  have hmain : ∀ m, lengthODE2Aux g k h y (alpha m) =
      2 ^ (L * m) * g y +
        ∑ u ∈ Finset.range m, 2 ^ (L * (m - 1 - u)) * h (Fin.cons (alpha u) y) := by
    intro m
    induction m with
    | zero => simp [alpha, lengthODE2Aux]
    | succ m ih =>
      rw [hrec.2 m, ih, mul_add, ← mul_assoc, ← pow_add,
        show L + L * m = L * (m + 1) by ring, Finset.sum_range_succ, Nat.add_sub_cancel,
        Nat.sub_self, mul_zero, pow_zero, one_mul, add_assoc]
      congr 1
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      have hum : u < m := Finset.mem_range.mp hu
      rw [← mul_assoc, ← pow_add, show L + L * (m - 1 - u) = L * (m - u) by
        have hsub : m - 1 - u + 1 = m - u := by omega
        calc L + L * (m - 1 - u) = L * (m - 1 - u + 1) := by ring
          _ = L * (m - u) := by rw [hsub]]
  change lengthODE2Aux g k h y x = _
  rw [hrec.1 x, hmain]

/-- Closed-form solution of `ℓ-ODE₁` (Proof of Proposition 12):
`f(x, y) = 2^(ℓ(x)) * g(y) + ∑_{u < ℓ(x)} 2^(ℓ(x) - 1 - u) * h(α(u), y)`. -/
theorem lengthODE1_eq_sum {p : ℕ} (g : (Fin p → ℕ) → ℕ) (h : (Fin (p + 1) → ℕ) → ℕ)
    (x : ℕ) (y : Fin p → ℕ) :
    lengthODE1 g h (Fin.cons x y) =
      2 ^ binLen x * g y +
        ∑ u ∈ Finset.range (binLen x),
          2 ^ (binLen x - 1 - u) * h (Fin.cons (alpha u) y) := by
  simpa [lengthODE1] using lengthODE2_eq_sum g (fun _ ↦ 1) h x y

/-- Specialization of `ℓ-ODE₂*` when `k(y) = 0`:
`g(y) + ∑_{u < ℓ(x)} h(α(u), y)`. -/
theorem lengthODE2_zero_k {p : ℕ} (g : (Fin p → ℕ) → ℕ) (h : (Fin (p + 1) → ℕ) → ℕ)
    (x : ℕ) (y : Fin p → ℕ) :
    lengthODE2 g (fun _ ↦ 0) h (Fin.cons x y) =
      g y + ∑ u ∈ Finset.range (binLen x), h (Fin.cons (alpha u) y) := by
  simpa using lengthODE2_eq_sum g (fun _ ↦ 0) h x y

/-- Closed-form solution of `ℓ-ODE₁*` (Definition 25):
`f(x, y) = 2^(∑_{t<ℓ(x)} k_t) * g(y) + ∑_{u<ℓ(x)} 2^(∑_{t=u+1}^{ℓ(x)-1} k_t) * h_u`. -/
theorem lengthODE1Star_eq_sum {p : ℕ} (g : (Fin p → ℕ) → ℕ)
    {h k : (Fin (p + 1) → ℕ) → ℕ} (hk : ∀ v, k v ≤ 1) (x : ℕ) (y : Fin p → ℕ) :
    lengthODE1Star g h k (Fin.cons x y) =
      2 ^ (∑ t ∈ Finset.range (binLen x), k (Fin.cons (alpha t) y)) * g y +
        ∑ u ∈ Finset.range (binLen x),
          2 ^ (∑ t ∈ Finset.Ico (u + 1) (binLen x), k (Fin.cons (alpha t) y)) *
            h (Fin.cons (alpha u) y) := by
  have hk_pow : ∀ t, 1 + k (Fin.cons t y) = 2 ^ k (Fin.cons t y) := by
    intro t
    have := hk (Fin.cons t y)
    interval_cases k (Fin.cons t y) <;> rfl
  have hrec := lengthRec_eq_of_step (fun t ↦ lengthODE1StarAux g h k y t)
    (fun t cur ↦ 2 ^ k (Fin.cons t y) * cur + h (Fin.cons t y)) (fun t ↦ by
      simp only [lengthODE1StarAux, binLen_succ_sub_binLen]
      split_ifs
      · simp only [one_mul, ← hk_pow t]
        ring
      · simp)
  have hmain : ∀ m, lengthODE1StarAux g h k y (alpha m) =
      2 ^ (∑ t ∈ Finset.range m, k (Fin.cons (alpha t) y)) * g y +
        ∑ u ∈ Finset.range m,
          2 ^ (∑ t ∈ Finset.Ico (u + 1) m, k (Fin.cons (alpha t) y)) *
            h (Fin.cons (alpha u) y) := by
    intro m
    induction m with
    | zero => simp [alpha, lengthODE1StarAux]
    | succ m ih =>
      rw [hrec.2 m, ih, mul_add, ← mul_assoc, ← pow_add,
        Finset.sum_range_succ, add_comm (k (Fin.cons (alpha m) y)),
        Finset.sum_range_succ, Finset.Ico_self, Finset.sum_empty, pow_zero, one_mul, add_assoc]
      congr 1
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      have hum : u + 1 ≤ m := Finset.mem_range.mp hu
      rw [← mul_assoc, ← pow_add, Finset.sum_Ico_succ_top hum,
        add_comm (k (Fin.cons (alpha m) y))]
  change lengthODE1StarAux g h k y x = _
  rw [hrec.1 x, hmain]

/-- Closed-form solution of `ℓ-ODE₃` (Definition 16, Appendix A.3):
`lengthODE3 g (x, y) = g(y) / 2^(ℓ(x))`. -/
theorem lengthODE3_eq_div {p : ℕ} (g : (Fin p → ℕ) → ℕ) (x : ℕ) (y : Fin p → ℕ) :
    lengthODE3 g (Fin.cons x y) = g y / 2 ^ binLen x := by
  have hrec := lengthRec_eq_of_step (fun t ↦ lengthODE3Aux g y t)
    (fun _ cur ↦ cur / 2) (fun t ↦ by
      simp only [lengthODE3Aux, binLen_succ_sub_binLen, div2]
      split_ifs
      · have : lengthODE3Aux g y t / 2 ≤ lengthODE3Aux g y t := Nat.div_le_self _ 2
        omega
      · simp)
  have hmain : ∀ m, lengthODE3Aux g y (alpha m) = g y / 2 ^ m := by
    intro m
    induction m with
    | zero => simp [alpha, lengthODE3Aux]
    | succ m ih =>
      rw [hrec.2 m, ih, Nat.div_div_eq_div_mul, ← pow_succ]
  change lengthODE3Aux g y x = _
  rw [hrec.1 x, hmain]

/-! ### Remark 13: Bounded Quantification via `ℓ-ODE₁` -/

/-- Remark 13 (existential bounded quantification):
`sg(f(x, y)) = 1 ↔ ∃ z ≤ ℓ(x), h_R(z, y) = 1`, where `f` is defined by `ℓ-ODE₁` from
`g(y) = h_R(0, y)` and `h(t, y) = h_R(ℓ(t + 1), y)`. -/
theorem exists_le_binLen_via_lengthODE1 {p : ℕ} (hR : (Fin (p + 1) → ℕ) → ℕ)
    (hhR : ∀ v, hR v ≤ 1) (x : ℕ) (y : Fin p → ℕ) :
    let f := lengthODE1 (fun y ↦ hR (Fin.cons 0 y))
      (fun v ↦ hR (Fin.cons (binLen (v 0 + 1)) (Fin.tail v)))
    sgNat (f (Fin.cons x y)) = 1 ↔ ∃ z ≤ binLen x, hR (Fin.cons z y) = 1 := by
  intro f
  dsimp only [f]
  rw [sgNat_eq_one_iff, lengthODE1_eq_sum]
  constructor
  · intro hpos
    by_contra hall
    push Not at hall
    have h0 : hR (Fin.cons 0 y) = 0 := by
      have hne := hall 0 (Nat.zero_le _)
      have hle := hhR (Fin.cons 0 y)
      omega
    have hsum : ∑ u ∈ Finset.range (binLen x),
        2 ^ (binLen x - 1 - u) *
          hR (Fin.cons (binLen (alpha u + 1)) y) = 0 := by
      refine Finset.sum_eq_zero fun u hu ↦ ?_
      rw [alpha_add_one, binLen_two_pow]
      have hne := hall (u + 1) (Finset.mem_range.mp hu)
      have hle := hhR (Fin.cons (u + 1) y)
      have : hR (Fin.cons (u + 1) y) = 0 := by omega
      simp [this]
    simp only [Fin.cons_zero, Fin.tail_cons] at hpos
    rw [h0, mul_zero, zero_add, hsum] at hpos
    exact Nat.lt_irrefl 0 hpos
  · rintro ⟨z, hz, hRz⟩
    simp only [Fin.cons_zero, Fin.tail_cons]
    cases z with
    | zero =>
      rw [hRz, mul_one]
      have : 0 < 2 ^ binLen x := Nat.two_pow_pos _
      omega
    | succ u =>
      have hu : u ∈ Finset.range (binLen x) := Finset.mem_range.mpr (by omega)
      have hterm : 0 < 2 ^ (binLen x - 1 - u) * hR (Fin.cons (binLen (alpha u + 1)) y) := by
        rw [alpha_add_one, binLen_two_pow, hRz, mul_one]
        exact Nat.two_pow_pos _
      have hle := Finset.single_le_sum (f := fun u ↦
        2 ^ (binLen x - 1 - u) * hR (Fin.cons (binLen (alpha u + 1)) y))
        (fun _ _ ↦ Nat.zero_le _) hu
      omega

/-- Remark 13 (universal bounded quantification):
`cosg(f(x, y)) = 1 ↔ ∀ z ≤ ℓ(x), h_R(z, y) = 1`, where `f` is defined by `ℓ-ODE₁` using
`cosg ∘ h_R`. -/
theorem forall_le_binLen_via_lengthODE1 {p : ℕ} (hR : (Fin (p + 1) → ℕ) → ℕ)
    (hhR : ∀ v, hR v ≤ 1) (x : ℕ) (y : Fin p → ℕ) :
    let hC := fun v ↦ cosgNat (hR v)
    let f := lengthODE1 (fun y ↦ hC (Fin.cons 0 y))
      (fun v ↦ hC (Fin.cons (binLen (v 0 + 1)) (Fin.tail v)))
    cosgNat (f (Fin.cons x y)) = 1 ↔ ∀ z ≤ binLen x, hR (Fin.cons z y) = 1 := by
  intro hC f
  have h1 : sgNat (f (Fin.cons x y)) = 1 ↔ ∃ z ≤ binLen x, hC (Fin.cons z y) = 1 :=
    exists_le_binLen_via_lengthODE1 hC (fun v ↦ cosgNat_le_one (hR v)) x y
  have hcosg : cosgNat (f (Fin.cons x y)) = 1 ↔ sgNat (f (Fin.cons x y)) ≠ 1 := by
    rw [cosgNat_eq_one_iff, ne_eq, sgNat_eq_one_iff]
    omega
  rw [hcosg, ne_eq, not_congr h1]
  push Not
  refine forall_congr' fun z ↦ imp_congr_right fun _ ↦ ?_
  have hle := hhR (Fin.cons z y)
  simp only [hC, cosgNat, sgNat]
  interval_cases hR (Fin.cons z y) <;> simp

end Papers.lipics_mfcs_2024_10
