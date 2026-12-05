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

public import Papers.arxiv_2409_00406.DualSomosBasic
public import Papers.arxiv_2409_00406.DualQRTBiHamiltonian

import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Somos-5 Scaling Shadows and the Algebraic Fourth Shadow

Formalization under standard Lean axioms of the scaling-symmetry shadows `y^{(i)}, y^{(ii)},
y^{(iii)}` (Example 4.2), bidirectional integer prefix sums, and the algebraic fourth shadow
`\bar{y}^{(iv)}_n` (Corollary 4.3) from Section 4 of Harrow and Hone, *Casting more light in the
shadows: dual Somos-5 sequences* (`arXiv:2409.00406v1`).

## Main declarations

* `shadowY1`, `shadowY2`, `shadowY3`, `shadowY1_add_shadowY2`, `isLinearizedShadow_shadowY1`,
  `isLinearizedShadow_shadowY2`, `isLinearizedShadow_self`, `shadowY3_linearized_identity`,
  `isLinearizedShadow_shadowY3`: the three scaling-symmetry Somos-5 shadow sequences and
  Example 4.2.
* `intPrefixSum`, `intPrefixSum_zero`, `intPrefixSum_add_one`, `intPrefixSum_sub_one`:
  bidirectional integer prefix sum `\sum_{j=0}^{n-1} f(j)` over any `AddCommGroup`.
* `shadowY4Bar`, `shadowY4Bar_step`, `dualShadowV_shadowY4Bar`,
  `isLinearizedShadow_shadowY4Bar`: the algebraic fourth shadow `\bar{y}^{(iv)}_n`, Corollary 4.3,
  its shadow QRT ratio `v_n = w_n (w_{n+1} - w_{n-1})`, and global proof of the linearized
  shadow recurrence.

## Source correspondence

* `S5shadows.tex` `\label{linearizedOddSomos5}`,
  `\label{yivreln}` (`S5shadows.tex:544–670`).

## Formalization Notes

* In `S5shadows.tex:649` (`arXiv:2409.00406v1`), Lemma 4.2 writes the shifted ratio
  `w_n = x_n x_{n+3} / (x_{n+1} x_{n+2})` instead of `\eqref{oldVolterraSolution}`
  (`w_n = x_{n+2} x_{n-1} / (x_{n+1} x_n)`, formalized as `volterraSub`); `shadowY4Bar` uses
  `volterraSub`, matching Corollary 4.3 (`\eqref{yivreln}`) and Table 1.
-/

public section

namespace Papers.arxiv_2409_00406

/-! ### 1. Scaling shadow sequences `y^{(i)}`, `y^{(ii)}`, `y^{(iii)}` and Example 4.2 -/

section ScalingShadows

variable {R : Type*} [CommRing R]

/-- First scaling shadow sequence `y_n^{(i)}`: `x_n` for `n` even and `0` for
`n` odd. -/
def shadowY1 (x : ℤ → R) (n : ℤ) : R :=
  if n % 2 = 0 then x n else 0

theorem shadowY1_def (x : ℤ → R) :
    shadowY1 x = fun n ↦ if n % 2 = 0 then x n else 0 := by
  rfl

@[simp, grind =]
theorem shadowY1_apply (x : ℤ → R) (n : ℤ) :
    shadowY1 x n = if n % 2 = 0 then x n else 0 := by
  rfl

/-- Second scaling shadow sequence `y_n^{(ii)}`: `0` for `n` even and `x_n`
for `n` odd. -/
def shadowY2 (x : ℤ → R) (n : ℤ) : R :=
  if n % 2 = 0 then 0 else x n

theorem shadowY2_def (x : ℤ → R) :
    shadowY2 x = fun n ↦ if n % 2 = 0 then 0 else x n := by
  rfl

@[simp, grind =]
theorem shadowY2_apply (x : ℤ → R) (n : ℤ) :
    shadowY2 x n = if n % 2 = 0 then 0 else x n := by
  rfl

/-- Third scaling shadow sequence `y_n^{(iii)} = n x_n`. -/
def shadowY3 (x : ℤ → R) (n : ℤ) : R :=
  (n : R) * x n

theorem shadowY3_def (x : ℤ → R) :
    shadowY3 x = fun n : ℤ ↦ (n : R) * x n := by
  rfl

@[simp, grind =]
theorem shadowY3_apply (x : ℤ → R) (n : ℤ) :
    shadowY3 x n = (n : R) * x n := by
  rfl

/-- Parity decomposition `y_n^{(i)} + y_n^{(ii)} = x_n` (`S5shadows.tex:625`). -/
theorem shadowY1_add_shadowY2 (x : ℤ → R) (n : ℤ) :
    shadowY1 x n + shadowY2 x n = x n := by
  rw [shadowY1_apply, shadowY2_apply]
  split_ifs <;> simp

/-- Even-index scaling shadow `shadowY1 x` satisfies the linearized Somos-5 recurrence. -/
theorem isLinearizedShadow_shadowY1 {α₀ β₀ : R} {x : ℤ → R} (hx : IsSomos5 α₀ β₀ x) :
    IsLinearizedShadow α₀ β₀ x (shadowY1 x) := by
  rw [isLinearizedShadow_iff]
  intro n
  have hxn := isSomos5_iff.mp hx n
  simp only [shadowY1_apply]
  by_cases h : n % 2 = 0
  · have h1 : (n + 1) % 2 ≠ 0 := by omega
    have h2 : (n + 2) % 2 = 0 := by omega
    have h3 : (n + 3) % 2 ≠ 0 := by omega
    have h4 : (n + 4) % 2 = 0 := by omega
    have h5 : (n + 5) % 2 ≠ 0 := by omega
    simp only [h, h1, h2, h3, h4, h5, ite_true, ite_false]
    linear_combination hxn
  · have h1 : (n + 1) % 2 = 0 := by omega
    have h2 : (n + 2) % 2 ≠ 0 := by omega
    have h3 : (n + 3) % 2 = 0 := by omega
    have h4 : (n + 4) % 2 ≠ 0 := by omega
    have h5 : (n + 5) % 2 = 0 := by omega
    simp only [h, h1, h2, h3, h4, h5, ite_true, ite_false]
    linear_combination hxn

/-- Odd-index scaling shadow `shadowY2 x` satisfies the linearized Somos-5 recurrence. -/
theorem isLinearizedShadow_shadowY2 {α₀ β₀ : R} {x : ℤ → R} (hx : IsSomos5 α₀ β₀ x) :
    IsLinearizedShadow α₀ β₀ x (shadowY2 x) := by
  rw [isLinearizedShadow_iff]
  intro n
  have hxn := isSomos5_iff.mp hx n
  simp only [shadowY2_apply]
  by_cases h : n % 2 = 0
  · have h1 : (n + 1) % 2 ≠ 0 := by omega
    have h2 : (n + 2) % 2 = 0 := by omega
    have h3 : (n + 3) % 2 ≠ 0 := by omega
    have h4 : (n + 4) % 2 = 0 := by omega
    have h5 : (n + 5) % 2 ≠ 0 := by omega
    simp only [h, h1, h2, h3, h4, h5, ite_true, ite_false]
    linear_combination hxn
  · have h1 : (n + 1) % 2 = 0 := by omega
    have h2 : (n + 2) % 2 ≠ 0 := by omega
    have h3 : (n + 3) % 2 = 0 := by omega
    have h4 : (n + 4) % 2 ≠ 0 := by omega
    have h5 : (n + 5) % 2 = 0 := by omega
    simp only [h, h1, h2, h3, h4, h5, ite_true, ite_false]
    linear_combination hxn

/-- The base sequence `x` itself is a linearized shadow (`x = shadowY1 x + shadowY2 x`,
`S5shadows.tex:625`). -/
theorem isLinearizedShadow_self {α₀ β₀ : R} {x : ℤ → R} (hx : IsSomos5 α₀ β₀ x) :
    IsLinearizedShadow α₀ β₀ x x := by
  have hsum := isLinearizedShadow_add_smul (1 : R) (1 : R)
    (isLinearizedShadow_shadowY1 hx) (isLinearizedShadow_shadowY2 hx)
  simpa only [one_mul, shadowY1_add_shadowY2] using hsum

/-- Explicit polynomial factorization of Example 4.2 (`S5shadows.tex:613–620`) upon substituting
`y_n^{(iii)} = n x_n` into `\eqref{linearizedOddSomos5}`. -/
theorem shadowY3_linearized_identity (α₀ β₀ : R) (x : ℤ → R) (n : ℤ) :
    x n * shadowY3 x (n + 5) + shadowY3 x n * x (n + 5) -
      α₀ * (x (n + 1) * shadowY3 x (n + 4) + shadowY3 x (n + 1) * x (n + 4)) -
      β₀ * (x (n + 2) * shadowY3 x (n + 3) + shadowY3 x (n + 2) * x (n + 3)) =
    (2 * (n : R) + 5) *
      (x n * x (n + 5) - α₀ * x (n + 1) * x (n + 4) - β₀ * x (n + 2) * x (n + 3)) := by
  simp only [shadowY3_apply]
  push_cast
  ring

/-- Shift-scaling shadow `shadowY3 x` (`n x_n`) satisfies the linearized Somos-5 recurrence. -/
theorem isLinearizedShadow_shadowY3 {α₀ β₀ : R} {x : ℤ → R} (hx : IsSomos5 α₀ β₀ x) :
    IsLinearizedShadow α₀ β₀ x (shadowY3 x) := by
  rw [isLinearizedShadow_iff]
  intro n
  rw [shadowY3_linearized_identity]
  have hxn := isSomos5_iff.mp hx n
  linear_combination (2 * (n : R) + 5) * hxn

end ScalingShadows

/-! ### 2. Bidirectional prefix sum, algebraic fourth shadow `\bar{y}^{(iv)}_n`, Corollary 4.3 -/

section FourthAlgebraicShadow

/-- Bidirectional integer prefix sum `\sum_{j=0}^{n-1} f(j)` defined for all `n : ℤ` with the
telescoping convention `intPrefixSum f 0 = 0` and `intPrefixSum f (n + 1) = intPrefixSum f n + f n`.
-/
def intPrefixSum {G : Type*} [AddCommGroup G] (f : ℤ → G) (n : ℤ) : G :=
  if 0 ≤ n then ∑ j ∈ Finset.range n.toNat, f j
  else -∑ j ∈ Finset.range (-n).toNat, f (-1 - j)

theorem intPrefixSum_def {G : Type*} [AddCommGroup G] (f : ℤ → G) (n : ℤ) :
    intPrefixSum f n =
      if 0 ≤ n then ∑ j ∈ Finset.range n.toNat, f j
      else -∑ j ∈ Finset.range (-n).toNat, f (-1 - j) := by
  rfl

@[simp]
theorem intPrefixSum_zero {G : Type*} [AddCommGroup G] (f : ℤ → G) :
    intPrefixSum f 0 = 0 := by
  simp [intPrefixSum_def]

/-- Fundamental one-step telescoping identity for `intPrefixSum` across all `n : ℤ`. -/
@[simp]
theorem intPrefixSum_add_one {G : Type*} [AddCommGroup G] (f : ℤ → G) (n : ℤ) :
    intPrefixSum f (n + 1) = intPrefixSum f n + f n := by
  by_cases hn : 0 ≤ n
  · have hn1 : 0 ≤ n + 1 := by omega
    have hto : (n + 1).toNat = n.toNat + 1 := by omega
    have hcast : ((n.toNat : ℕ) : ℤ) = n := Int.toNat_of_nonneg hn
    rw [intPrefixSum_def, intPrefixSum_def, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hn1)),
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h hn)), hto, Finset.sum_range_succ, hcast]
  · by_cases hn1 : n = -1
    · subst hn1
      simp [intPrefixSum_def]
    · have hneg1 : ¬ (0 ≤ n + 1) := by omega
      have hto : (-n).toNat = ((-(n + 1)).toNat) + 1 := by omega
      have hcast : -1 - ((-(n + 1)).toNat : ℤ) = n := by omega
      rw [intPrefixSum_def, intPrefixSum_def,
        ite_eq_right_iff.mpr (fun h ↦ False.elim (hneg1 h)),
        ite_eq_right_iff.mpr (fun h ↦ False.elim (hn h)), hto, Finset.sum_range_succ, hcast]
      abel

theorem intPrefixSum_sub_one {G : Type*} [AddCommGroup G] (f : ℤ → G) (n : ℤ) :
    intPrefixSum f (n - 1) = intPrefixSum f n - f (n - 1) := by
  have h := intPrefixSum_add_one f (n - 1)
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

variable {R : Type*} [CommRing R]

/-- Algebraic fourth Somos-5 shadow sequence `\bar{y}_n^{(iv)} = x_n \sum_{j=0}^{n-1} w_j`,
defined using `volterraSub x` (`\eqref{oldVolterraSolution}`). -/
noncomputable def shadowY4Bar (x : ℤ → R) (n : ℤ) : R :=
  x n * intPrefixSum (volterraSub x) n

theorem shadowY4Bar_def (x : ℤ → R) :
    shadowY4Bar x = fun n ↦ x n * intPrefixSum (volterraSub x) n := by
  rfl

@[simp, grind =]
theorem shadowY4Bar_apply (x : ℤ → R) (n : ℤ) :
    shadowY4Bar x n = x n * intPrefixSum (volterraSub x) n := by
  rfl

/-- At `n = 0`, the algebraic fourth shadow vanishes: `\bar{y}_0^{(iv)} = 0`. -/
theorem shadowY4Bar_zero (x : ℤ → R) : shadowY4Bar x 0 = 0 := by
  simp [shadowY4Bar_apply]

/-- **Corollary 4.3** (`\label{yivreln}`, `S5shadows.tex:666–670`): first-order inhomogeneous
relation `x_n \bar{y}_{n+1}^{(iv)} = x_{n+1} \bar{y}_n^{(iv)} + x_{n-1} x_{n+2}`. -/
theorem shadowY4Bar_step {x : ℤ → R} {n : ℤ} (hu₀ : IsUnit (x n)) (hu₁ : IsUnit (x (n + 1))) :
    x n * shadowY4Bar x (n + 1) = x (n + 1) * shadowY4Bar x n + x (n - 1) * x (n + 2) := by
  have hprod : IsUnit (x (n + 1) * x n) := hu₁.mul hu₀
  rw [shadowY4Bar_apply, shadowY4Bar_apply, intPrefixSum_add_one, volterraSub_apply]
  calc x n * (x (n + 1) * (intPrefixSum (volterraSub x) n +
          x (n + 2) * x (n - 1) * Ring.inverse (x (n + 1) * x n)))
      = x (n + 1) * (x n * intPrefixSum (volterraSub x) n) +
          x (n - 1) * x (n + 2) *
            ((x (n + 1) * x n) * Ring.inverse (x (n + 1) * x n)) := by ring
    _ = x (n + 1) * (x n * intPrefixSum (volterraSub x) n) + x (n - 1) * x (n + 2) := by
        rw [Ring.mul_inverse_cancel _ hprod, mul_one]

/-- Odd QRT shadow component `v_n = dualShadowV x (shadowY4Bar x) n` equals
`w_n (w_{n+1} - w_{n-1})` whenever `x_n` and `x_{n+1}` are units. -/
theorem dualShadowV_shadowY4Bar {x : ℤ → R} {n : ℤ}
    (hu₀ : IsUnit (x n)) (hu₁ : IsUnit (x (n + 1))) :
    dualShadowV x (shadowY4Bar x) n =
      volterraSub x n * (volterraSub x (n + 1) - volterraSub x (n - 1)) := by
  have hp : IsUnit (x (n + 1) * x n) := hu₁.mul hu₀
  have hp1 : IsUnit (x (n + 1) ^ 2 * x n) := (hu₁.pow 2).mul hu₀
  have hp0 : IsUnit (x (n + 1) * x n ^ 2) := hu₁.mul (hu₀.pow 2)
  apply (hp.pow 2).mul_right_cancel
  have hi : Ring.inverse (x (n + 1) * x n) * (x (n + 1) * x n) ^ 2 = x (n + 1) * x n := by
    calc Ring.inverse (x (n + 1) * x n) * (x (n + 1) * x n) ^ 2
        = (Ring.inverse (x (n + 1) * x n) * (x (n + 1) * x n)) * (x (n + 1) * x n) := by ring
      _ = x (n + 1) * x n := by rw [Ring.inverse_mul_cancel _ hp, one_mul]
  have hi1 : Ring.inverse (x (n + 1) ^ 2 * x n) * (x (n + 1) * x n) ^ 2 = x n := by
    calc Ring.inverse (x (n + 1) ^ 2 * x n) * (x (n + 1) * x n) ^ 2
        = (Ring.inverse (x (n + 1) ^ 2 * x n) * (x (n + 1) ^ 2 * x n)) * x n := by ring
      _ = x n := by rw [Ring.inverse_mul_cancel _ hp1, one_mul]
  have hi0 : Ring.inverse (x (n + 1) * x n ^ 2) * (x (n + 1) * x n) ^ 2 = x (n + 1) := by
    calc Ring.inverse (x (n + 1) * x n ^ 2) * (x (n + 1) * x n) ^ 2
        = (Ring.inverse (x (n + 1) * x n ^ 2) * (x (n + 1) * x n ^ 2)) * x (n + 1) := by ring
      _ = x (n + 1) := by rw [Ring.inverse_mul_cancel _ hp0, one_mul]
  have hs2 : intPrefixSum (volterraSub x) (n + 2) =
      intPrefixSum (volterraSub x) n + volterraSub x n + volterraSub x (n + 1) := by
    rw [show n + 2 = (n + 1) + 1 by ring, intPrefixSum_add_one, intPrefixSum_add_one]
  have hsm1 : intPrefixSum (volterraSub x) (n - 1) =
      intPrefixSum (volterraSub x) n - volterraSub x (n - 1) := intPrefixSum_sub_one _ n
  rw [dualShadowV_apply, shadowY4Bar_apply, shadowY4Bar_apply, shadowY4Bar_apply, shadowY4Bar_apply,
    hs2, intPrefixSum_add_one, hsm1]
  calc (x (n - 1) * (x (n + 2) * (intPrefixSum (volterraSub x) n + volterraSub x n +
            volterraSub x (n + 1))) * Ring.inverse (x (n + 1) * x n) -
          x (n - 1) * x (n + 2) *
            (x (n + 1) * (intPrefixSum (volterraSub x) n + volterraSub x n)) *
            Ring.inverse (x (n + 1) ^ 2 * x n) -
          x (n - 1) * x (n + 2) * (x n * intPrefixSum (volterraSub x) n) *
            Ring.inverse (x (n + 1) * x n ^ 2) +
          x (n + 2) * (x (n - 1) * (intPrefixSum (volterraSub x) n - volterraSub x (n - 1))) *
            Ring.inverse (x (n + 1) * x n)) * (x (n + 1) * x n) ^ 2
      = x (n - 1) * x (n + 2) * (intPrefixSum (volterraSub x) n + volterraSub x n +
            volterraSub x (n + 1)) * (Ring.inverse (x (n + 1) * x n) * (x (n + 1) * x n) ^ 2) -
          x (n - 1) * x (n + 2) * x (n + 1) * (intPrefixSum (volterraSub x) n + volterraSub x n) *
            (Ring.inverse (x (n + 1) ^ 2 * x n) * (x (n + 1) * x n) ^ 2) -
          x (n - 1) * x (n + 2) * x n * intPrefixSum (volterraSub x) n *
            (Ring.inverse (x (n + 1) * x n ^ 2) * (x (n + 1) * x n) ^ 2) +
          x (n - 1) * x (n + 2) * (intPrefixSum (volterraSub x) n - volterraSub x (n - 1)) *
            (Ring.inverse (x (n + 1) * x n) * (x (n + 1) * x n) ^ 2) := by ring
    _ = x (n + 2) * x (n - 1) * (x (n + 1) * x n) *
          (volterraSub x (n + 1) - volterraSub x (n - 1)) := by
        rw [hi, hi1, hi0]; ring
    _ = volterraSub x n * (volterraSub x (n + 1) - volterraSub x (n - 1)) *
          (x (n + 1) * x n) ^ 2 := by
        calc x (n + 2) * x (n - 1) * (x (n + 1) * x n) *
              (volterraSub x (n + 1) - volterraSub x (n - 1))
            = x (n + 2) * x (n - 1) * (Ring.inverse (x (n + 1) * x n) * (x (n + 1) * x n) ^ 2) *
                (volterraSub x (n + 1) - volterraSub x (n - 1)) := by rw [hi]
          _ = _ := by rw [volterraSub_apply x n]; ring

/-- Global shadow theorem for `shadowY4Bar`: along any Somos-5 sequence of units,
`shadowY4Bar x` satisfies the homogeneous 5th-order linearized Somos-5 recurrence on all of `ℤ`. -/
theorem isLinearizedShadow_shadowY4Bar {α₀ β₀ : R} {x : ℤ → R} (hx : IsSomos5 α₀ β₀ x)
    (hu : ∀ m : ℤ, IsUnit (x m)) :
    IsLinearizedShadow α₀ β₀ x (shadowY4Bar x) := by
  rw [isLinearizedShadow_iff]
  intro n
  set S0 := intPrefixSum (volterraSub x) n
  have hS1 : intPrefixSum (volterraSub x) (n + 1) = S0 + volterraSub x n :=
    intPrefixSum_add_one _ n
  have hS2 : intPrefixSum (volterraSub x) (n + 2) =
      S0 + volterraSub x n + volterraSub x (n + 1) := by
    rw [show n + 2 = (n + 1) + 1 by ring, intPrefixSum_add_one, hS1]
  have hS3 : intPrefixSum (volterraSub x) (n + 3) =
      S0 + volterraSub x n + volterraSub x (n + 1) + volterraSub x (n + 2) := by
    rw [show n + 3 = (n + 2) + 1 by ring, intPrefixSum_add_one, hS2]
  have hS4 : intPrefixSum (volterraSub x) (n + 4) =
      S0 + volterraSub x n + volterraSub x (n + 1) + volterraSub x (n + 2) +
        volterraSub x (n + 3) := by
    rw [show n + 4 = (n + 3) + 1 by ring, intPrefixSum_add_one, hS3]
  have hS5 : intPrefixSum (volterraSub x) (n + 5) =
      S0 + volterraSub x n + volterraSub x (n + 1) + volterraSub x (n + 2) +
        volterraSub x (n + 3) + volterraSub x (n + 4) := by
    rw [show n + 5 = (n + 4) + 1 by ring, intPrefixSum_add_one, hS4]
  have hw0 : volterraSub x n * (x (n + 1) * x n) = x (n + 2) * x (n - 1) := by
    rw [volterraSub_apply, mul_assoc, Ring.inverse_mul_cancel _ ((hu (n + 1)).mul (hu n)), mul_one]
  have hw1 : volterraSub x (n + 1) * (x (n + 2) * x (n + 1)) = x (n + 3) * x n := by
    rw [volterraSub_apply, show n + 1 + 2 = n + 3 by ring, show n + 1 - 1 = n by ring,
      show n + 1 + 1 = n + 2 by ring, mul_assoc,
      Ring.inverse_mul_cancel _ ((hu (n + 2)).mul (hu (n + 1))), mul_one]
  have hw3 : volterraSub x (n + 3) * (x (n + 4) * x (n + 3)) = x (n + 5) * x (n + 2) := by
    rw [volterraSub_apply, show n + 3 + 2 = n + 5 by ring, show n + 3 - 1 = n + 2 by ring,
      show n + 3 + 1 = n + 4 by ring, mul_assoc,
      Ring.inverse_mul_cancel _ ((hu (n + 4)).mul (hu (n + 3))), mul_one]
  have hw4 : volterraSub x (n + 4) * (x (n + 5) * x (n + 4)) = x (n + 6) * x (n + 3) := by
    rw [volterraSub_apply, show n + 4 + 2 = n + 6 by ring, show n + 4 - 1 = n + 3 by ring,
      show n + 4 + 1 = n + 5 by ring, mul_assoc,
      Ring.inverse_mul_cancel _ ((hu (n + 5)).mul (hu (n + 4))), mul_one]
  have e_m1 : x (n - 1) * x (n + 4) = α₀ * x n * x (n + 3) + β₀ * x (n + 1) * x (n + 2) := by
    simpa only [show n - 1 + 5 = n + 4 by ring, show n - 1 + 1 = n by ring,
      show n - 1 + 4 = n + 3 by ring, show n - 1 + 2 = n + 1 by ring,
      show n - 1 + 3 = n + 2 by ring] using isSomos5_iff.mp hx (n - 1)
  have e_0 : x n * x (n + 5) = α₀ * x (n + 1) * x (n + 4) + β₀ * x (n + 2) * x (n + 3) :=
    isSomos5_iff.mp hx n
  have e_1 : x (n + 1) * x (n + 6) = α₀ * x (n + 2) * x (n + 5) + β₀ * x (n + 3) * x (n + 4) := by
    simpa only [show n + 1 + 5 = n + 6 by ring, show n + 1 + 1 = n + 2 by ring,
      show n + 1 + 4 = n + 5 by ring, show n + 1 + 2 = n + 3 by ring,
      show n + 1 + 3 = n + 4 by ring] using isSomos5_iff.mp hx (n + 1)
  apply ((hu (n + 1)).mul (hu (n + 4))).mul_right_cancel
  rw [zero_mul]
  simp only [shadowY4Bar_apply, hS1, hS2, hS3, hS4, hS5]
  change (x n * (x (n + 5) * (S0 + volterraSub x n + volterraSub x (n + 1) +
            volterraSub x (n + 2) + volterraSub x (n + 3) + volterraSub x (n + 4))) +
        x n * S0 * x (n + 5) -
        α₀ * (x (n + 1) * (x (n + 4) * (S0 + volterraSub x n + volterraSub x (n + 1) +
            volterraSub x (n + 2) + volterraSub x (n + 3))) +
          x (n + 1) * (S0 + volterraSub x n) * x (n + 4)) -
        β₀ * (x (n + 2) * (x (n + 3) * (S0 + volterraSub x n + volterraSub x (n + 1) +
            volterraSub x (n + 2))) +
          x (n + 2) * (S0 + volterraSub x n + volterraSub x (n + 1)) * x (n + 3))) *
      (x (n + 1) * x (n + 4)) = 0
  linear_combination
    (2 * S0 + 2 * volterraSub x n + volterraSub x (n + 1) + volterraSub x (n + 2) +
        volterraSub x (n + 3)) * (x (n + 1) * x (n + 4)) * e_0 +
      x n * x (n + 1) * hw4 - x (n + 4) * x (n + 5) * hw0 +
      β₀ * x (n + 1) * x (n + 2) * hw3 - β₀ * x (n + 3) * x (n + 4) * hw1 +
      x n * x (n + 3) * e_1 - x (n + 2) * x (n + 5) * e_m1

end FourthAlgebraicShadow

end Papers.arxiv_2409_00406

end
