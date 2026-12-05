module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kunle Adegoke, Robert Frontczak, Taras Goy,
   "Combinatorial sums, series and integrals involving odd harmonic numbers", arXiv:2401.02470,
   https://arxiv.org/abs/2401.02470v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kunle Adegoke, Robert Frontczak, and Taras Goy, "Combinatorial sums, series and integrals involving
odd harmonic numbers", arXiv:2401.02470 (arXiv:2401.02470v1), https://arxiv.org/abs/2401.02470v1.
Original paper copyright © 2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2401_02470/README.md.
-/

public import PaperLib.Data.Int.Lucas
public import PaperLib.NumberTheory.Harmonic.Defs
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.Data.Int.Fib.Basic
public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.NumberTheory.Real.GoldenRatio

import TauCeti.Combinatorics.Enumerative.Catalan

/-!
# Combinatorial Sequences, Binet Identities, and Dyadic Harmonic Relations

This module establishes the shared combinatorial sequences and elementary identities used across
the formalization of Adegoke, Frontczak, and Goy (*Combinatorial sums, series and integrals
involving odd harmonic numbers*, `arXiv:2401.02470v1`), proved entirely under standard Lean axioms:
* positivity, Binet formula over `ℝ`, and the quartic identity `L_{4m} - 5 F_{2m}^2 = 2` for the
  canonical two-sided integer Lucas numbers `Int.lucas`, together with general two-sided
  `gibonacci` sequences over arbitrary rings, recurrences, negative-index symmetries, and Binet
  formulas over `ℝ`;
* extended Catalan numbers `catalanExt` (incorporating $C_{-1} = -1/2$);
* dyadic relations linking `harmonic` and `Harmonic.oddHarmonic`, together with stepping formulas
  for `Harmonic.oddHarmonic` and `Harmonic.genHarmonic`.

## Main declarations

* `Papers.arxiv_2401_02470.lucas_pos_of_nonneg`,
  `Papers.arxiv_2401_02470.lucas_even_pos`,
  `Papers.arxiv_2401_02470.coe_lucas_eq`,
  `Papers.arxiv_2401_02470.lucas_four_mul_sub_five_mul_fib_two_mul_sq`,
  `Papers.arxiv_2401_02470.goldenRatio_add_two`
* `Papers.arxiv_2401_02470.gibonacci`, `Papers.arxiv_2401_02470.gibonacci_zero`,
  `Papers.arxiv_2401_02470.gibonacci_one`, `Papers.arxiv_2401_02470.gibonacci_add_two`,
  `Papers.arxiv_2401_02470.gibonacci_neg_sub`, `Papers.arxiv_2401_02470.gibonacci_eq`
* `Papers.arxiv_2401_02470.catalanExt`, `Papers.arxiv_2401_02470.catalanExt_natCast`,
  `Papers.arxiv_2401_02470.catalanExt_neg_one`,
  `Papers.arxiv_2401_02470.catalanExt_succ_eq`
* `Papers.arxiv_2401_02470.harmonic_eq_half_add_oddHarmonic`,
  `Papers.arxiv_2401_02470.harmonic_two_mul`,
  `Papers.arxiv_2401_02470.harmonic_two_mul_sub_one`,
  `Papers.arxiv_2401_02470.harmonic_two_mul_add_one`,
  `Papers.arxiv_2401_02470.oddHarmonic_one_succ`,
  `Papers.arxiv_2401_02470.harmonic_nonneg`,
  `Papers.arxiv_2401_02470.genHarmonic_two_succ`

## Source correspondence

* Section 1 of `arXiv:2401.02470v1`: dyadic harmonic relations (`\eqref{eq.lreuv6s}`), Lucas and
  Fibonacci Binet formulas (`\eqref{bine}`), and gibonacci recurrence and Binet formula
  (`\eqref{binet-gibo}`).
* Section 2 Remark of `arXiv:2401.02470v1`: extended Catalan value $C_{-1} = -1/2$.
* Section 6 of `arXiv:2401.02470v1`: identity $L_{4m} - 5 F_{2m}^2 = 2$.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_02470

open scoped goldenRatio

/-! ### Lucas Identities and Gibonacci Sequences -/

/-- Positivity of `Int.lucas` at non-negative indices. -/
theorem lucas_pos_of_nonneg {n : ℤ} (hn : 0 ≤ n) : 0 < Int.lucas n := by
  have hne : Int.lucas n ≠ 0 := Int.lucas_ne_zero n
  rw [Int.lucas_of_nonneg hn] at hne ⊢
  exact lt_of_le_of_ne (Int.natCast_nonneg _) hne.symm

/-- Positivity of `Int.lucas` at all even integers. -/
theorem lucas_even_pos {r : ℤ} (hr : Even r) : 0 < Int.lucas r := by
  obtain ⟨k, rfl⟩ := hr
  rw [← two_mul]
  exact Int.lucas_two_mul_pos k

/-- Binet formula for two-sided integer Lucas numbers: $L_n = \varphi^n + \psi^n$ for all
$n \in \mathbb{Z}$. -/
theorem coe_lucas_eq (n : ℤ) : (Int.lucas n : ℝ) = φ ^ n + ψ ^ n := by
  have hrt : √5 ≠ 0 := by positivity
  rw [Int.lucas_eq_fib_sub_one_add_fib_add_one, Int.cast_add, Real.coe_intFib_eq,
    Real.coe_intFib_eq]
  have hphi_p : φ ^ (n + 1) = φ * φ ^ n := by
    rw [zpow_add₀ Real.goldenRatio_ne_zero, zpow_one, mul_comm]
  have hphi_m : φ ^ (n - 1) = -ψ * φ ^ n := by
    rw [zpow_sub₀ Real.goldenRatio_ne_zero, zpow_one, div_eq_mul_inv, Real.inv_goldenRatio,
      mul_comm]
  have hpsi_p : ψ ^ (n + 1) = ψ * ψ ^ n := by
    rw [zpow_add₀ Real.goldenConj_ne_zero, zpow_one, mul_comm]
  have hpsi_m : ψ ^ (n - 1) = -φ * ψ ^ n := by
    rw [zpow_sub₀ Real.goldenConj_ne_zero, zpow_one, div_eq_mul_inv, Real.inv_goldenConj,
      mul_comm]
  rw [hphi_p, hphi_m, hpsi_p, hpsi_m, ← add_div,
    show (-ψ * φ ^ n - -φ * ψ ^ n) + (φ * φ ^ n - ψ * ψ ^ n) =
      (φ - ψ) * (φ ^ n + ψ ^ n) by ring,
    Real.goldenRatio_sub_goldenConj, mul_div_cancel_left₀ _ hrt]

/-- Identity $L_{4m} - 5 F_{2m}^2 = 2$ for all $m \in \mathbb{Z}$. -/
theorem lucas_four_mul_sub_five_mul_fib_two_mul_sq (m : ℤ) :
    Int.lucas (4 * m) - 5 * (Int.fib (2 * m)) ^ 2 = 2 := by
  have h1 := Int.lucas_two_mul (2 * m)
  have h2 := Int.lucas_sq_sub_five_mul_fib_sq (2 * m)
  have hev : Even (2 * m).natAbs := ⟨m.natAbs, by omega⟩
  rw [hev.neg_one_pow, mul_one, show 2 * (2 * m) = 4 * m by ring] at h1
  rw [hev.neg_one_pow, mul_one] at h2
  omega

/-- Golden ratio algebraic identity $\varphi + 2 = \sqrt{5}\,\varphi$. -/
theorem goldenRatio_add_two : Real.goldenRatio + 2 = √5 * Real.goldenRatio := by
  rw [← Real.goldenRatio_sub_goldenConj, sub_mul, ← sq, Real.goldenRatio_sq,
    Real.goldenConj_mul_goldenRatio]
  ring

/-- Two-sided gibonacci sequence `G_j(a, b)` over any ring `R`, defined by
$G_j(a, b) = a F_{j-1} + b F_j$ so that $G_0 = a$, $G_1 = b$, and $G_{j+2} = G_{j+1} + G_j$ for
all $j \in \mathbb{Z}$. -/
def gibonacci {R : Type*} [Ring R] (a b : R) (j : ℤ) : R :=
  a * (Int.fib (j - 1) : R) + b * (Int.fib j : R)

section GibonacciAPI

variable {R : Type*} [Ring R]

/-- Definitional expansion of `gibonacci`. -/
theorem gibonacci_def (a b : R) (j : ℤ) :
    gibonacci a b j = a * (Int.fib (j - 1) : R) + b * (Int.fib j : R) := rfl

@[simp, grind =]
theorem gibonacci_zero (a b : R) : gibonacci a b 0 = a := by simp [gibonacci_def]

@[simp, grind =]
theorem gibonacci_one (a b : R) : gibonacci a b 1 = b := by simp [gibonacci_def]

@[simp, grind =]
theorem gibonacci_zero_one (j : ℤ) : gibonacci (0 : R) 1 j = (Int.fib j : R) := by
  simp [gibonacci_def]

@[simp, grind =]
theorem gibonacci_two_one (j : ℤ) : gibonacci (2 : R) 1 j = (Int.lucas j : R) := by
  rw [gibonacci_def, Int.lucas_eq_fib_sub_one_add_fib_add_one]
  have h : Int.fib (j + 1) = Int.fib (j - 1) + Int.fib j := by
    simpa [show j - 1 + 2 = j + 1 by ring, show j - 1 + 1 = j by ring] using
      Int.fib_add_two (j - 1)
  push_cast [h]
  rw [two_mul, one_mul]
  abel

/-- Two-sided recurrence $G_{j+2}(a, b) = G_j(a, b) + G_{j+1}(a, b)$ for all $j \in \mathbb{Z}$. -/
theorem gibonacci_add_two (a b : R) (j : ℤ) :
    gibonacci a b (j + 2) = gibonacci a b j + gibonacci a b (j + 1) := by
  simp only [gibonacci_def]
  have h1 : Int.fib (j + 1) = Int.fib (j - 1) + Int.fib j := by
    simpa [show j - 1 + 2 = j + 1 by ring, show j - 1 + 1 = j by ring] using
      Int.fib_add_two (j - 1)
  have h2 := Int.fib_add_two j
  rw [show j + 2 - 1 = j + 1 by ring]
  push_cast [h1, h2]
  simp only [mul_add]
  abel_nf

/-- Backward recurrence $G_{-j}(a, b) = G_{-(j-2)}(a, b) - G_{-(j-1)}(a, b)$. -/
theorem gibonacci_neg_sub (a b : R) (j : ℤ) :
    gibonacci a b (-j) = gibonacci a b (-(j - 2)) - gibonacci a b (-(j - 1)) := by
  have h := gibonacci_add_two a b (-j)
  rw [show -j + 2 = -(j - 2) by ring, show -j + 1 = -(j - 1) by ring] at h
  exact eq_sub_of_add_eq h.symm

end GibonacciAPI

/-- Binet-like formula for real two-sided gibonacci sequences:
$G_j(a, b) = \frac{(b - a\psi)\varphi^j + (a\varphi - b)\psi^j}{\varphi - \psi}$ for all
$a, b \in \mathbb{R}$ and $j \in \mathbb{Z}$. -/
theorem gibonacci_eq (a b : ℝ) (j : ℤ) :
    gibonacci a b j = ((b - a * ψ) * φ ^ j + (a * φ - b) * ψ ^ j) / (φ - ψ) := by
  rw [gibonacci_def, Real.coe_intFib_eq, Real.coe_intFib_eq, Real.goldenRatio_sub_goldenConj]
  have hrt : √5 ≠ 0 := by positivity
  have hphi : φ ^ (j - 1) = -ψ * φ ^ j := by
    rw [zpow_sub₀ Real.goldenRatio_ne_zero, zpow_one, div_eq_mul_inv, Real.inv_goldenRatio,
      mul_comm]
  have hpsi : ψ ^ (j - 1) = -φ * ψ ^ j := by
    rw [zpow_sub₀ Real.goldenConj_ne_zero, zpow_one, div_eq_mul_inv, Real.inv_goldenConj,
      mul_comm]
  rw [hphi, hpsi]
  field_simp [hrt]
  ring

/-! ### Extended Catalan Numbers and Dyadic Harmonic Relations -/

/-- Catalan numbers extended to $\mathbb{Z}$ with $C_{-1} = -1/2$, satisfying
$(n + 2) C_{n+1} = (4n + 2) C_n$ for $n \ge -1$, and defaulting to `0` for `n < -1`. -/
noncomputable def catalanExt (n : ℤ) : ℝ :=
  if n = -1 then -1 / 2 else if 0 ≤ n then (catalan n.toNat : ℝ) else 0

/-- Definitional expansion of `catalanExt`. -/
theorem catalanExt_def (n : ℤ) :
    catalanExt n = if n = -1 then -1 / 2 else if 0 ≤ n then (catalan n.toNat : ℝ) else 0 := rfl

@[simp, grind =]
theorem catalanExt_natCast (n : ℕ) : catalanExt (n : ℤ) = (catalan n : ℝ) := by
  have h1 : (n : ℤ) ≠ -1 := by omega
  have h2 : (0 : ℤ) ≤ n := Int.natCast_nonneg n
  simp [catalanExt_def, h1, h2]

@[simp, grind =]
theorem catalanExt_neg_one : catalanExt (-1) = -1 / 2 := by simp [catalanExt_def]

/-- Extended Catalan recurrence $((n : ℝ) + 2) C_{n+1} = (4n + 2) C_n$ for all `n ≥ -1`. -/
theorem catalanExt_succ_eq {n : ℤ} (hn : -1 ≤ n) :
    ((n : ℝ) + 2) * catalanExt (n + 1) = (4 * (n : ℝ) + 2) * catalanExt n := by
  rcases eq_or_lt_of_le hn with rfl | hpos
  · rw [show (-1 : ℤ) + 1 = ((0 : ℕ) : ℤ) by rfl, catalanExt_natCast]
    norm_num
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ n)
    rw [show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by push_cast; ring,
      catalanExt_natCast, catalanExt_natCast]
    have hk : ((k + 2 : ℕ) : ℝ) * (catalan (k + 1) : ℝ) =
        (2 * (2 * k + 1) : ℕ) * (catalan k : ℝ) := by
      exact_mod_cast Nat.add_two_mul_catalan_succ k
    push_cast at hk ⊢
    linear_combination hk

/-- General dyadic harmonic identity $H_n = \frac{1}{2} H_{\lfloor n / 2 \rfloor} +
O_{\lceil n / 2 \rceil}$ for all $n \in \mathbb{N}$. -/
theorem harmonic_eq_half_add_oddHarmonic (n : ℕ) :
    (harmonic n : ℝ) =
      1 / 2 * (harmonic (n / 2) : ℝ) + Harmonic.oddHarmonic ((n + 1) / 2) 1 := by
  rw [← Harmonic.genHarmonic_one, ← Harmonic.genHarmonic_one]
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [← two_mul, show (2 * k) / 2 = k by omega, show (2 * k + 1) / 2 = k by omega,
      Harmonic.genHarmonic_two_mul, Real.rpow_neg_one, one_div]
    ring
  · rw [show (2 * k + 1) / 2 = k by omega, show (2 * k + 1 + 1) / 2 = k + 1 by omega,
      Harmonic.genHarmonic_two_mul_add_one, Real.rpow_neg_one, one_div]
    ring

/-- Even-index dyadic relation $H_{2n} = \frac{1}{2} H_n + O_n$ for all $n \in \mathbb{N}$. -/
theorem harmonic_two_mul (n : ℕ) :
    (harmonic (2 * n) : ℝ) = 1 / 2 * (harmonic n : ℝ) + Harmonic.oddHarmonic n 1 := by
  simpa [show (2 * n) / 2 = n by omega, show (2 * n + 1) / 2 = n by omega] using
    harmonic_eq_half_add_oddHarmonic (2 * n)

/-- Odd-index dyadic relation $H_{2n - 1} = \frac{1}{2} H_{n - 1} + O_n$ for all $n \ge 1$. -/
theorem harmonic_two_mul_sub_one {n : ℕ} (hn : 1 ≤ n) :
    (harmonic (2 * n - 1) : ℝ) = 1 / 2 * (harmonic (n - 1) : ℝ) + Harmonic.oddHarmonic n 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega, show k + 1 - 1 = k by omega,
    ← Harmonic.genHarmonic_one, ← Harmonic.genHarmonic_one,
    Harmonic.genHarmonic_two_mul_add_one, Real.rpow_neg_one, one_div]
  ring

/-- Odd-index dyadic relation shifted form $H_{2n + 1} = \frac{1}{2} H_n + O_{n + 1}$. -/
theorem harmonic_two_mul_add_one (n : ℕ) :
    (harmonic (2 * n + 1) : ℝ) = 1 / 2 * (harmonic n : ℝ) + Harmonic.oddHarmonic (n + 1) 1 := by
  simpa [show 2 * (n + 1) - 1 = 2 * n + 1 by omega, show n + 1 - 1 = n by omega] using
    harmonic_two_mul_sub_one (n := n + 1) (by omega)

/-- Stepping formula $O_{n+1} = O_n + \frac{1}{2n + 1}$. -/
@[simp]
theorem oddHarmonic_one_succ (n : ℕ) :
    Harmonic.oddHarmonic (n + 1) 1 = Harmonic.oddHarmonic n 1 + 1 / (2 * (n : ℝ) + 1) := by
  rw [Harmonic.oddHarmonic_succ, Real.rpow_neg_one, one_div]

/-- Nonnegativity of `harmonic n` cast to `ℝ`. -/
theorem harmonic_nonneg (n : ℕ) : 0 ≤ (harmonic n : ℝ) := by
  rw [← Harmonic.genHarmonic_one]
  exact Harmonic.genHarmonic_nonneg n 1

/-- Stepping formula $H_{n+1,2} = H_{n,2} + \frac{1}{(n + 1)^2}$ for second-order harmonic
numbers. -/
theorem genHarmonic_two_succ (n : ℕ) :
    Harmonic.genHarmonic (n + 1) 2 = Harmonic.genHarmonic n 2 + 1 / ((n : ℝ) + 1) ^ 2 := by
  rw [Harmonic.genHarmonic_succ, show (-(2 : ℝ)) = -((2 : ℕ) : ℝ) by norm_num,
    Real.rpow_neg (by positivity), Real.rpow_natCast, one_div]
  push_cast
  rfl

end Papers.arxiv_2401_02470
