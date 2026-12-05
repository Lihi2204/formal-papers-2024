module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: T. Raptis, "On the intimate association
   between even binary palindromic words and the Collatz-Hailstone iterations", arXiv:2408.00805
   (v1), https://arxiv.org/abs/2408.00805, DOI: https://doi.org/10.13140/RG.2.2.11363.36643.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Data.Nat.Popcount
public import PaperLib.NumberTheory.Collatz.Accelerated
public import Mathlib.Data.Nat.PadicValNat

import Mathlib.Data.Nat.Size
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Trailing Zeros Sequence and Single-Branch Collatz-Hailstone Dynamics

This module formalizes Section 2 of T. Raptis, *On the intimate association between even binary
palindromic words and the Collatz-Hailstone iterations* (`arXiv:2408.00805v1`), bridging the
paper's trailing zeros sequence (TZS), binary bit-length, and single-branch Collatz-Hailstone
iteration to the canonical `Mathlib` and `PaperLib` carriers (`padicValNat`, `Nat.divMaxPow`,
`Nat.size`, `Nat.popcount`, `Nat.collatzClassicStep`, and `Nat.collatzSyracuseStep`).

## Main declarations

- `Papers.arxiv_2408_00805.tzs`, `Papers.arxiv_2408_00805.oddPart`,
  `Papers.arxiv_2408_00805.bitLen`, `Papers.arxiv_2408_00805.digitSum`:
  trailing zeros sequence ($2$-adic valuation $\nu_2(x)$), odd part $\sigma_{\mathrm{odd}}(x)$,
  binary bit-length $l_2(x)$, and binary digit sum $ds_2(x)$.
- `Papers.arxiv_2408_00805.oddPart_mul_two_pow_tzs`, `Papers.arxiv_2408_00805.tzs_eq_sum_dvd`:
  exact factorization $x = \sigma_{\mathrm{odd}}(x) 2^{t(x)}$ and divisibility-indicator sum
  formula $t(x) = \sum_{i=1}^{l_2(x)} \mathbf{1}_{2^i \mid x}$ for $x \ge 1$.
- `Papers.arxiv_2408_00805.chStep`, `Papers.arxiv_2408_00805.chStepBranched`,
  `Papers.arxiv_2408_00805.chStepAffine`, `Papers.arxiv_2408_00805.chStepRat`:
  the single-branch Collatz-Hailstone map $x \mapsto (3 / 2^{t(x)}) x + 1$, its parity-switched
  form (Eq. (2)), and its affine decomposition $A(x)x + B(x)$ with $B(x) = 1$ (Eq. (3)).
- `Papers.arxiv_2408_00805.chStepRat_eq_chStep`,
  `Papers.arxiv_2408_00805.chStepBranched_eq_chStepRat`,
  `Papers.arxiv_2408_00805.iterate_collatzClassicStep_tzs_add_one_eq_chStep`,
  `Papers.arxiv_2408_00805.collatzConjecture_iff_chStep`:
  exact equivalence between Eq. (2), Eq. (3), and `Nat.collatzClassicStep` trajectories
  (including reaching `1` under `Nat.collatzClassicStep` vs. reaching `4` under `chStep`).
- `Papers.arxiv_2408_00805.chStep_eq_self_iff`,
  `Papers.arxiv_2408_00805.fixedPoint_equation_iff`:
  uniqueness of the positive integer fixed point $x = 4$ (Eq. (4)).

## Source correspondence

- `Raptis-HailstoneV3-2024.tex` (`Section 2`, lines 86–177):
  - Eq. (1) (lines 90–97): classical branched Collatz-Hailstone map (`Nat.collatzClassicStep`).
  - Lines 105–127: odd part $\sigma_{\mathrm{odd}}(x)$, trailing zeros sequence $t(x)$,
    binary logarithm $l_2(x)$, and divisibility-indicator sum for $t(x)$.
  - Eq. (2) (lines 142–144): parity-switched expression `chStepBranched`.
  - Lines 149–154 & Eq. (3) (lines 156–158): affine coefficients $A(x), B(x)$ with $B(x) = 1$
    and single-branch Collatz-Hailstone map `chStep` / `chStepRat`.
  - Eq. (4) (lines 166–174): fixed-point equation $(1 - 1/x) 2^{t(x)} = 3$ and unique positive
    integer root $x = 4$.

## Formalization notes

- In `Raptis-HailstoneV3-2024.tex` line 121 (`arXiv:2408.00805v1`), the divisibility-indicator
  sum for $t(x)$ starts at $i = 0$ ($\sum_{i=0}^{l_2(x)} 1_\chi(\bmod(x, 2^i) = 0)$), which
  includes the always-true $2^0 = 1 \mid x$ term and equals $t(x) + 1$ for every $x \ge 1$;
  starting at $i = 1$ gives $t(x)$ (`tzs_eq_sum_dvd`). See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2408_00805

open Finset

/-! ### 1. Trailing Zeros Sequence, Odd Part, Bit-Length, and Digit Sum -/

/-- The trailing zeros sequence (TZS) $t(x) = \nu_2(x)$, defined via Mathlib's $2$-adic
valuation `padicValNat 2 x` (with `tzs 0 = 0`). -/
def tzs (x : ℕ) : ℕ :=
  padicValNat 2 x

/-- Definitional unfolding of `tzs`. -/
lemma tzs_def (x : ℕ) : tzs x = padicValNat 2 x :=
  rfl

/-- The odd part $\sigma_{\mathrm{odd}}(x) = x / 2^{t(x)}$, defined via `Nat.divMaxPow 2 x`. -/
def oddPart (x : ℕ) : ℕ :=
  x.divMaxPow 2

/-- Definitional unfolding of `oddPart`. -/
lemma oddPart_def (x : ℕ) : oddPart x = x.divMaxPow 2 :=
  rfl

/-- Binary bit-length $l_2(x)$, defined via `Nat.size x` ($l_2(0) = 0$ and
$l_2(x) = 1 + \lfloor \log_2 x \rfloor$ for $x \ge 1$). -/
def bitLen (x : ℕ) : ℕ :=
  x.size

/-- Definitional unfolding of `bitLen`. -/
lemma bitLen_def (x : ℕ) : bitLen x = x.size :=
  rfl

/-- Binary digit sum (Hamming weight) $ds_2(x)$, defined via `Nat.popcount x`. -/
def digitSum (x : ℕ) : ℕ :=
  x.popcount

/-- Definitional unfolding of `digitSum`. -/
lemma digitSum_def (x : ℕ) : digitSum x = x.popcount :=
  rfl

/-- Relation between `tzs x` and `multiplicity 2 x` for every natural number `x`. -/
theorem tzs_eq_multiplicity (x : ℕ) : tzs x = multiplicity 2 x :=
  Nat.padicValNat_def

@[simp, grind =]
theorem tzs_zero : tzs 0 = 0 := by
  rw [tzs_eq_multiplicity]
  simp

@[simp, grind =]
theorem tzs_one : tzs 1 = 0 := by
  rw [tzs_eq_multiplicity]
  simp

@[simp, grind =]
theorem oddPart_zero : oddPart 0 = 0 := by
  simp [oddPart_def]

@[simp, grind =]
theorem oddPart_one : oddPart 1 = 1 := by
  simp [oddPart_def]

@[simp, grind =]
theorem bitLen_zero : bitLen 0 = 0 := by
  rw [bitLen_def, Nat.size_zero]

@[simp, grind =]
theorem bitLen_one : bitLen 1 = 1 := by
  rw [bitLen_def, Nat.size_one]

@[simp, grind =]
theorem digitSum_zero : digitSum 0 = 0 := by
  simp [digitSum_def]

@[simp, grind =]
theorem digitSum_one : digitSum 1 = 1 := by
  simp [digitSum_def]

/-- Every positive integer `x` factors as $x = \sigma_{\mathrm{odd}}(x) \cdot 2^{t(x)}$. -/
theorem oddPart_mul_two_pow_tzs (x : ℕ) : oddPart x * 2 ^ tzs x = x := by
  rw [oddPart_def, tzs_eq_multiplicity, mul_comm]
  exact Nat.pow_multiplicity_mul_divMaxPow 2 x

/-- Exact division characterization of `oddPart x`: $\sigma_{\mathrm{odd}}(x) = x / 2^{t(x)}$. -/
theorem oddPart_eq_div_two_pow_tzs (x : ℕ) : oddPart x = x / 2 ^ tzs x := by
  have hpow : 0 < 2 ^ tzs x := pow_pos (by omega) _
  calc
    oddPart x = (oddPart x * 2 ^ tzs x) / 2 ^ tzs x := (Nat.mul_div_cancel _ hpow).symm
    _ = x / 2 ^ tzs x := by rw [oddPart_mul_two_pow_tzs]

/-- For every nonzero natural number `x`, `oddPart x` is odd. -/
theorem odd_oddPart {x : ℕ} (hx : x ≠ 0) : Odd (oddPart x) := by
  rw [oddPart_def, Nat.not_even_iff_odd.symm]
  intro hev
  exact Nat.not_dvd_divMaxPow (by omega : 1 < 2) hx (even_iff_two_dvd.mp hev)

/-- For every nonzero natural number `x`, `oddPart x` is positive. -/
theorem oddPart_pos {x : ℕ} (hx : x ≠ 0) : 0 < oddPart x := by
  obtain ⟨m, hm⟩ := odd_oddPart hx
  omega

/-- For every odd natural number `x`, `tzs x = 0`. -/
theorem tzs_of_odd {x : ℕ} (hx : Odd x) : tzs x = 0 := by
  rw [tzs_eq_multiplicity]
  exact multiplicity_eq_zero_of_not_dvd (fun hdvd ↦
    Nat.not_even_iff_odd.mpr hx (even_iff_two_dvd.mpr hdvd))

/-- For every odd natural number `x`, `oddPart x = x`. -/
theorem oddPart_of_odd {x : ℕ} (hx : Odd x) : oddPart x = x := by
  have h := oddPart_mul_two_pow_tzs x
  rw [tzs_of_odd hx, pow_zero, mul_one] at h
  exact h

/-- Doubling a nonzero natural number increments `tzs` by `1`: $t(2x) = t(x) + 1$. -/
theorem tzs_two_mul {x : ℕ} (hx : x ≠ 0) : tzs (2 * x) = tzs x + 1 := by
  rw [tzs_eq_multiplicity, tzs_eq_multiplicity]
  apply le_antisymm
  · by_contra hgt
    have hle : multiplicity 2 x + 2 ≤ multiplicity 2 (2 * x) := by omega
    have hdvd : 2 ^ (multiplicity 2 x + 2) ∣ 2 * x :=
      (Nat.pow_dvd_iff_le_multiplicity (by omega : 2 ≠ 1) (by omega : 2 * x ≠ 0)).mpr hle
    rw [pow_succ', mul_dvd_mul_iff_left (by omega : 2 ≠ 0)] at hdvd
    have hle' := (Nat.pow_dvd_iff_le_multiplicity (by omega : 2 ≠ 1) hx).mp hdvd
    omega
  · rw [← Nat.pow_dvd_iff_le_multiplicity (by omega : 2 ≠ 1) (by omega : 2 * x ≠ 0), pow_succ']
    exact mul_dvd_mul_left 2
      ((Nat.pow_dvd_iff_le_multiplicity (by omega : 2 ≠ 1) hx).mpr le_rfl)

/-- Doubling any natural number preserves its odd part: $\sigma_{\mathrm{odd}}(2x) =
\sigma_{\mathrm{odd}}(x)$. -/
theorem oddPart_two_mul (x : ℕ) : oddPart (2 * x) = oddPart x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have h1 := oddPart_mul_two_pow_tzs (2 * x)
    have h2 := oddPart_mul_two_pow_tzs x
    rw [tzs_two_mul hx, pow_succ, ← mul_assoc] at h1
    have hpow : 0 < 2 ^ tzs x := pow_pos (by omega) _
    have h3 : oddPart (2 * x) * 2 = oddPart x * 2 := Nat.eq_of_mul_eq_mul_right hpow (by linarith)
    omega

/-- Bit-length characterization for positive integers: $2^{l_2(x) - 1} \le x < 2^{l_2(x)}$. -/
theorem two_pow_bitLen_sub_one_le_and_lt {x : ℕ} (hx : 1 ≤ x) :
    2 ^ (bitLen x - 1) ≤ x ∧ x < 2 ^ bitLen x := by
  rw [bitLen_def]
  refine ⟨?_, Nat.lt_size_self x⟩
  have hpos : 0 < x.size := Nat.size_pos.mpr (by omega)
  have h1 : x.size - 1 + 1 = x.size := by omega
  by_contra hlt
  push Not at hlt
  have hsz : x.size ≤ x.size - 1 := by
    rw [Nat.size_le]
    simpa [h1] using hlt
  omega

/-- Upper bound on bit-length in terms of powers of two: $x < 2^L \iff l_2(x) \le L$. -/
theorem bitLen_le_iff_lt_two_pow (x L : ℕ) : bitLen x ≤ L ↔ x < 2 ^ L := by
  rw [bitLen_def, Nat.size_le]

/-- Strict lower bound on bit-length: $2^L \le x \iff L < l_2(x)$. -/
theorem lt_bitLen_iff_two_pow_le (x L : ℕ) : L < bitLen x ↔ 2 ^ L ≤ x := by
  rw [← not_le, bitLen_le_iff_lt_two_pow, not_lt]

/-- Bit-length of `2 * x` for positive `x`: $l_2(2x) = l_2(x) + 1$. -/
theorem bitLen_two_mul {x : ℕ} (hx : 1 ≤ x) : bitLen (2 * x) = bitLen x + 1 := by
  apply le_antisymm
  · rw [bitLen_le_iff_lt_two_pow, pow_succ']
    have hlt : x < 2 ^ bitLen x := (bitLen_le_iff_lt_two_pow x (bitLen x)).mp le_rfl
    omega
  · by_contra hlt
    push Not at hlt
    have hlt' : 2 * x < 2 ^ bitLen x := (bitLen_le_iff_lt_two_pow (2 * x) (bitLen x)).mp (by omega)
    have hle : 2 ^ (bitLen x - 1) ≤ x := (two_pow_bitLen_sub_one_le_and_lt hx).1
    have hpos : 1 ≤ bitLen x := by
      have : 0 < bitLen x := (lt_bitLen_iff_two_pow_le x 0).mpr (by simpa using hx)
      omega
    have hpow : 2 ^ bitLen x = 2 * 2 ^ (bitLen x - 1) := by
      conv_lhs => rw [show bitLen x = (bitLen x - 1) + 1 by omega, pow_succ']
    omega

/-- Bit-length of `2 * x + 1`: $l_2(2x + 1) = l_2(x) + 1$. -/
theorem bitLen_two_mul_add_one (x : ℕ) : bitLen (2 * x + 1) = bitLen x + 1 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · apply le_antisymm
    · rw [bitLen_le_iff_lt_two_pow, pow_succ']
      have hlt : x < 2 ^ bitLen x := (bitLen_le_iff_lt_two_pow x (bitLen x)).mp le_rfl
      omega
    · by_contra hlt
      push Not at hlt
      have hlt' : 2 * x + 1 < 2 ^ bitLen x :=
        (bitLen_le_iff_lt_two_pow (2 * x + 1) (bitLen x)).mp (by omega)
      have hle : 2 ^ (bitLen x - 1) ≤ x := (two_pow_bitLen_sub_one_le_and_lt (by omega)).1
      have hpos : 1 ≤ bitLen x := by
        have : 0 < bitLen x := (lt_bitLen_iff_two_pow_le x 0).mpr (by omega)
        omega
      have hpow : 2 ^ bitLen x = 2 * 2 ^ (bitLen x - 1) := by
        conv_lhs => rw [show bitLen x = (bitLen x - 1) + 1 by omega, pow_succ']
      omega

/-- For every nonzero natural number `x`, $t(x) < l_2(x)$. -/
theorem tzs_lt_bitLen {x : ℕ} (hx : 1 ≤ x) : tzs x < bitLen x := by
  rw [lt_bitLen_iff_two_pow_le]
  calc
    2 ^ tzs x = 1 * 2 ^ tzs x := (one_mul _).symm
    _ ≤ oddPart x * 2 ^ tzs x := Nat.mul_le_mul_right _ (oddPart_pos (by omega))
    _ = x := oddPart_mul_two_pow_tzs x

/-- Divisibility characterization of `tzs x` for `x ≠ 0`: $2^i \mid x \iff i \le t(x)$. -/
theorem two_pow_dvd_iff_le_tzs {x i : ℕ} (hx : x ≠ 0) : 2 ^ i ∣ x ↔ i ≤ tzs x := by
  rw [tzs_eq_multiplicity, ← Nat.pow_dvd_iff_le_multiplicity (by omega : 2 ≠ 1) hx]

/-- Divisibility-indicator sum formula for the trailing zeros sequence (corrected lower limit
$i = 1$): for every $x \ge 1$,
$$t(x) = \sum_{i=1}^{l_2(x)} \mathbf{1}_{x \equiv 0 \pmod{2^i}}.$$ -/
theorem tzs_eq_sum_dvd {x : ℕ} (hx : 1 ≤ x) :
    tzs x = ∑ i ∈ Icc 1 (bitLen x), if x % 2 ^ i = 0 then 1 else 0 := by
  have hx0 : x ≠ 0 := by omega
  have hlt : tzs x < bitLen x := tzs_lt_bitLen hx
  have hfilter :
      (Icc 1 (bitLen x)).filter (fun i ↦ x % 2 ^ i = 0) = Icc 1 (tzs x) := by
    ext i
    simp only [mem_filter, mem_Icc, ← Nat.dvd_iff_mod_eq_zero, two_pow_dvd_iff_le_tzs hx0]
    omega
  calc
    tzs x = #(Icc 1 (tzs x)) := by simp
    _ = #((Icc 1 (bitLen x)).filter (fun i ↦ x % 2 ^ i = 0)) := by rw [hfilter]
    _ = ∑ i ∈ Icc 1 (bitLen x), if x % 2 ^ i = 0 then 1 else 0 := by
      rw [Finset.card_filter]

/-! ### 2. Single-Branch Collatz-Hailstone Reduction and Fixed-Point Theorem -/

/-- The single-branch Collatz-Hailstone map on natural numbers:
$$T_{\mathrm{CH}}(x) = 3 \sigma_{\mathrm{odd}}(x) + 1 = \frac{3x}{2^{t(x)}} + 1.$$ -/
def chStep (x : ℕ) : ℕ :=
  3 * oddPart x + 1

/-- Definitional unfolding of `chStep`. -/
lemma chStep_def (x : ℕ) : chStep x = 3 * oddPart x + 1 :=
  rfl

/-- Rational single-branch Collatz-Hailstone map (Eq. (3) of `arXiv:2408.00805v1`):
$$x \mapsto \left(\frac{3}{2^{t(x)}}\right) x + 1.$$ -/
def chStepRat (x : ℕ) : ℚ :=
  ((3 : ℚ) / (2 : ℚ) ^ tzs x) * (x : ℚ) + 1

/-- Definitional unfolding of `chStepRat`. -/
lemma chStepRat_def (x : ℕ) : chStepRat x = ((3 : ℚ) / (2 : ℚ) ^ tzs x) * (x : ℚ) + 1 :=
  rfl

/-- Parity-switched Collatz-Hailstone expression (Eq. (2) of `arXiv:2408.00805v1`):
$$2^{-t(x)} (3x + (x \bmod 2)) + 1 - (x \bmod 2).$$ -/
def chStepBranched (x : ℕ) : ℚ :=
  ((2 : ℚ) ^ tzs x)⁻¹ * (3 * (x : ℚ) + ((x % 2 : ℕ) : ℚ)) + 1 - ((x % 2 : ℕ) : ℚ)

/-- Definitional unfolding of `chStepBranched`. -/
lemma chStepBranched_def (x : ℕ) :
    chStepBranched x =
      ((2 : ℚ) ^ tzs x)⁻¹ * (3 * (x : ℚ) + ((x % 2 : ℕ) : ℚ)) + 1 - ((x % 2 : ℕ) : ℚ) :=
  rfl

/-- Affine decomposition $A(x) x + B(x)$ (line 149 of `arXiv:2408.00805v1`), where
$A(x) = 3 / 2^{t(x)}$ and $B(x) = 1 + (x \bmod 2)(2^{-t(x)} - 1)$. -/
def chStepAffine (x : ℕ) : ℚ :=
  ((3 : ℚ) / (2 : ℚ) ^ tzs x) * (x : ℚ) +
    (1 + ((x % 2 : ℕ) : ℚ) * (((2 : ℚ) ^ tzs x)⁻¹ - 1))

/-- Definitional unfolding of `chStepAffine`. -/
lemma chStepAffine_def (x : ℕ) :
    chStepAffine x =
      ((3 : ℚ) / (2 : ℚ) ^ tzs x) * (x : ℚ) +
        (1 + ((x % 2 : ℕ) : ℚ) * (((2 : ℚ) ^ tzs x)⁻¹ - 1)) :=
  rfl

/-- Complementarity identity $B(x) = 1$ (line 153): $(x \bmod 2)(2^{-t(x)} - 1) = 0$ for every
`x : ℕ`. -/
theorem affine_offset_eq_one (x : ℕ) :
    1 + ((x % 2 : ℕ) : ℚ) * (((2 : ℚ) ^ tzs x)⁻¹ - 1) = 1 := by
  rcases Nat.even_or_odd' x with ⟨k, rfl | rfl⟩
  · simp
  · have hodd : Odd (2 * k + 1) := ⟨k, rfl⟩
    simp [tzs_of_odd hodd]

/-- Eq. (2) coincides with the affine form $A(x)x + B(x)$ for every `x : ℕ`. -/
theorem chStepBranched_eq_chStepAffine (x : ℕ) : chStepBranched x = chStepAffine x := by
  rw [chStepBranched_def, chStepAffine_def]
  ring

/-- Eq. (2) reduces to the single-branch formula Eq. (3) for every `x : ℕ`. -/
theorem chStepBranched_eq_chStepRat (x : ℕ) : chStepBranched x = chStepRat x := by
  rw [chStepBranched_eq_chStepAffine, chStepAffine_def, chStepRat_def, affine_offset_eq_one]

/-- Eq. (3) agrees with the natural-number map `chStep x` for every `x : ℕ`. -/
theorem chStepRat_eq_chStep (x : ℕ) : chStepRat x = (chStep x : ℚ) := by
  rw [chStepRat_def, chStep_def]
  have hfac : (oddPart x : ℚ) * (2 : ℚ) ^ tzs x = (x : ℚ) := by
    exact_mod_cast oddPart_mul_two_pow_tzs x
  have hpow_ne : (2 : ℚ) ^ tzs x ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [← hfac]
  push_cast
  field_simp [hpow_ne]

/-- For every nonzero `x`, iterating the classical Collatz map `Nat.collatzClassicStep`
`tzs x + 1` times yields `chStep x` (realizing $f_1 \circ f_0^{t(x)}$ in one step). -/
theorem iterate_collatzClassicStep_tzs_add_one_eq_chStep {x : ℕ} (hx : x ≠ 0) :
    Nat.collatzClassicStep^[tzs x + 1] x = chStep x := by
  rw [Function.iterate_succ_apply']
  have hhalf : Nat.collatzClassicStep^[tzs x] x = oddPart x := by
    calc
      Nat.collatzClassicStep^[tzs x] x =
          Nat.collatzClassicStep^[tzs x] (2 ^ tzs x * oddPart x) := by
        rw [mul_comm, oddPart_mul_two_pow_tzs]
      _ = oddPart x := Nat.iterate_collatzClassicStep_two_pow_mul (tzs x) (oddPart x)
  rw [hhalf, Nat.collatzClassicStep_of_odd (odd_oddPart hx), chStep_def]

/-- For every odd `x`, `chStep x` equals $2^{\nu_2(3x + 1)}$ times the accelerated Syracuse
step `Nat.collatzSyracuseStep x`. -/
theorem chStep_of_odd_eq_two_pow_mul_syracuse {x : ℕ} (hx : Odd x) :
    chStep x = 2 ^ multiplicity 2 (3 * x + 1) * Nat.collatzSyracuseStep x := by
  rw [chStep_def, oddPart_of_odd hx, Nat.two_pow_mul_collatzSyracuseStep]

/-- For every nonzero `x`, `chStep x` is even and positive (`4 ≤ chStep x`). -/
theorem four_le_chStep {x : ℕ} (hx : x ≠ 0) : 4 ≤ chStep x := by
  have hodd := oddPart_pos hx
  rw [chStep_def]
  omega

/-- Every positive power of two maps under `chStep` to `4`: $T_{\mathrm{CH}}(2^k) = 4$. -/
@[simp, grind =]
theorem chStep_two_pow (k : ℕ) : chStep (2 ^ k) = 4 := by
  rw [chStep_def, oddPart_def, Nat.divMaxPow_base_pow (by omega : 2 ≠ 0) k]

/-- Unique positive integer fixed point of `chStep` (Eq. (4) of `arXiv:2408.00805v1`):
for $x \ge 1$, $T_{\mathrm{CH}}(x) = x \iff x = 4$. -/
theorem chStep_eq_self_iff {x : ℕ} (hx : 1 ≤ x) : chStep x = x ↔ x = 4 := by
  constructor
  · intro hfix
    have hfac : oddPart x * 2 ^ tzs x = x := oddPart_mul_two_pow_tzs x
    rw [chStep_def] at hfix
    have heq : 3 * oddPart x + 1 = oddPart x * 2 ^ tzs x := by omega
    have hprod : oddPart x * (2 ^ tzs x - 3) = 1 := by
      have hge3 : 3 ≤ 2 ^ tzs x := by
        have hm1 : 1 ≤ oddPart x := oddPart_pos (by omega)
        nlinarith
      zify [hge3] at heq ⊢
      linarith
    have hm1 : oddPart x = 1 := (mul_eq_one.mp hprod).1
    have hp2 : 2 ^ tzs x - 3 = 1 := (mul_eq_one.mp hprod).2
    have hp4 : 2 ^ tzs x = 4 := by omega
    rw [← hfac, hm1, hp4, one_mul]
  · rintro rfl
    exact chStep_two_pow 2

/-- Rational fixed-point equation (Eq. (4) of `arXiv:2408.00805v1`): for every positive integer
$x \ge 1$,
$$\left(1 - \frac{1}{x}\right) 2^{t(x)} = 3 \iff x = 4.$$ -/
theorem fixedPoint_equation_iff {x : ℕ} (hx : 1 ≤ x) :
    (1 - 1 / (x : ℚ)) * (2 : ℚ) ^ tzs x = 3 ↔ x = 4 := by
  have hx_ne : (x : ℚ) ≠ 0 := by positivity
  have hpow_ne : (2 : ℚ) ^ tzs x ≠ 0 := pow_ne_zero _ (by norm_num)
  have hrat :
      (1 - 1 / (x : ℚ)) * (2 : ℚ) ^ tzs x = 3 ↔ chStepRat x = (x : ℚ) := by
    rw [chStepRat_def]
    constructor
    · intro h
      have hmul : ((x : ℚ) - 1) * (2 : ℚ) ^ tzs x = 3 * (x : ℚ) := by
        calc
          ((x : ℚ) - 1) * (2 : ℚ) ^ tzs x =
              (x : ℚ) * ((1 - 1 / (x : ℚ)) * (2 : ℚ) ^ tzs x) := by
            field_simp [hx_ne]
          _ = (x : ℚ) * 3 := by rw [h]
          _ = 3 * (x : ℚ) := by ring
      field_simp [hpow_ne]
      linarith
    · intro h
      have hmul : 3 * (x : ℚ) + (2 : ℚ) ^ tzs x = (x : ℚ) * (2 : ℚ) ^ tzs x := by
        have h' : (3 * (x : ℚ) + (2 : ℚ) ^ tzs x) / (2 : ℚ) ^ tzs x = (x : ℚ) := by
          convert h using 1
          field_simp [hpow_ne]
        exact (div_eq_iff hpow_ne).mp h'
      field_simp [hx_ne]
      linarith
  rw [hrat, chStepRat_eq_chStep]
  exact_mod_cast chStep_eq_self_iff hx

private theorem chStep_iterate_ne_zero {n₀ : ℕ} (hn₀ : n₀ ≠ 0) (k : ℕ) :
    chStep^[k] n₀ ≠ 0 := by
  induction k with
  | zero => exact hn₀
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have := four_le_chStep ih
    omega

private theorem exists_iterate_collatzClassicStep_eq_chStep {n₀ : ℕ} (hn₀ : n₀ ≠ 0) (k : ℕ) :
    ∃ m : ℕ, Nat.collatzClassicStep^[m] n₀ = chStep^[k] n₀ := by
  induction k with
  | zero => exact ⟨0, rfl⟩
  | succ k ih =>
    obtain ⟨m, hm⟩ := ih
    refine ⟨tzs (chStep^[k] n₀) + 1 + m, ?_⟩
    rw [Function.iterate_add_apply, hm]
    nth_rw 2 [Function.iterate_succ_apply']
    exact iterate_collatzClassicStep_tzs_add_one_eq_chStep (chStep_iterate_ne_zero hn₀ k)

/-- Connection between `chStep` trajectories and the classical Collatz conjecture: every
positive integer $n_0 \ge 1$ reaches `1` under `Nat.collatzClassicStep` iff every positive
integer $n_0 \ge 1$ reaches `4` under `chStep`. -/
theorem collatzConjecture_iff_chStep :
    (∀ n₀ : ℕ, 1 ≤ n₀ → ∃ m : ℕ, Nat.collatzClassicStep^[m] n₀ = 1) ↔
      ∀ n₀ : ℕ, 1 ≤ n₀ → ∃ k : ℕ, chStep^[k] n₀ = 4 := by
  constructor
  · intro hcol n₀ hn₀
    obtain ⟨m, hm1⟩ := hcol n₀ hn₀
    have hreach4 : ∀ r n : ℕ, 1 ≤ n → Nat.collatzClassicStep^[r] n = 1 →
        ∃ k : ℕ, chStep^[k] n = 4 := by
      intro r
      induction r using Nat.strong_induction_on with
      | ind r ih =>
        intro n hn hr
        have hstep1 : Nat.collatzClassicStep^[tzs n + 1] n = chStep n :=
          iterate_collatzClassicStep_tzs_add_one_eq_chStep (by omega)
        by_cases hle : tzs n + 1 ≤ r
        · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
          rw [add_comm, Function.iterate_add_apply, hstep1] at hr
          have hch_pos : 1 ≤ chStep n := by
            have := four_le_chStep (by omega : n ≠ 0)
            omega
          obtain ⟨k, hk⟩ := ih d (by omega) (chStep n) hch_pos hr
          exact ⟨k + 1, by rw [Function.iterate_succ_apply]; exact hk⟩
        · have hr_lt : r ≤ tzs n := by omega
          have hdiv : 2 ^ r ∣ n :=
            (two_pow_dvd_iff_le_tzs (by omega : n ≠ 0)).mpr hr_lt
          obtain ⟨q, rfl⟩ := hdiv
          have hq : Nat.collatzClassicStep^[r] (2 ^ r * q) = q :=
            Nat.iterate_collatzClassicStep_two_pow_mul r q
          rw [hq] at hr
          have hq1 : q = 1 := hr
          subst hq1
          rw [mul_one]
          exact ⟨1, by simp⟩
    exact hreach4 m n₀ hn₀ hm1
  · intro hch n₀ hn₀
    obtain ⟨k, hk⟩ := hch n₀ hn₀
    obtain ⟨m, hm⟩ := exists_iterate_collatzClassicStep_eq_chStep (by omega : n₀ ≠ 0) k
    rw [hk] at hm
    refine ⟨m + 2, ?_⟩
    rw [add_comm m 2, Function.iterate_add_apply, hm]
    rfl

end Papers.arxiv_2408_00805
