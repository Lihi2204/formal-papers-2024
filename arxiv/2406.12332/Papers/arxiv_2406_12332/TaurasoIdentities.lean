module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Tewodros Amdeberhan and Roberto Tauraso, "Congruences for sums of MacMahon's $q$-Catalan
polynomials", arXiv:2406.12332 (2024), https://arxiv.org/abs/2406.12332. Original paper
copyright (c) 2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2406_12332/README.md. -/

public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import Mathlib.NumberTheory.LegendreSymbol.Basic

import Mathlib.Tactic

/-!
# Tauraso's $q$-Binomial Telescoping Identities

This module proves the characteristic-free Gaussian $q$-binomial sum identities of Tauraso (2013)
over any commutative ring, expressing $\sum_{k = 0}^{n - 1} q^k \binom{2k}{k}_q$ and
$\sum_{k = 0}^{n - 1} q^{k + 1} \binom{2k}{k + 1}_q$ as finite linear combinations of shifted
central $q$-binomial coefficients $\binom{2n}{n + k}_q$ weighted by Legendre symbols modulo $3$
and quadratic powers of $q$. These identities provide the algebraic reduction of MacMahon's
$q$-Catalan congruences in Section 2 of `arXiv:2406.12332v1`.

## Main declarations

- `Papers.arxiv_2406_12332.qBinom_three_step_telescope`: three-step $q$-Pascal telescoping
  relation expressing a
  weighted difference of step-$1$ shifts $\binom{2n + 2}{n + r + j}_q - \binom{2n}{n + r + j - 1}_q$
  as a step-$3$ difference across index $r \mapsto r + 3$.
- `Papers.arxiv_2406_12332.tauExpOne`, `Papers.arxiv_2406_12332.tauExpTwo`: non-negative integer
  exponents
  $\lfloor (2k^2 - k (\frac{k}{3}) - 1) / 3 \rfloor$ and
  $\lfloor (2k^2 - k (\frac{k - 1}{3})) / 3 \rfloor$, together with exact divisibility and
  non-negativity guards `Papers.arxiv_2406_12332.tauExpOne_num_nonneg`,
  `Papers.arxiv_2406_12332.three_dvd_tauExpOne_num`,
  `Papers.arxiv_2406_12332.three_mul_tauExpOne_eq`,
  `Papers.arxiv_2406_12332.tauExpTwo_num_nonneg`,
  `Papers.arxiv_2406_12332.three_dvd_tauExpTwo_num`, and
  `Papers.arxiv_2406_12332.three_mul_tauExpTwo_eq`.
- `Papers.arxiv_2406_12332.sum_pow_mul_qBinom_central`: identity
  $\sum_{k = 0}^{n - 1} q^k \binom{2k}{k}_q =
  \sum_{k = 1}^n (\frac{k}{3}) q^{\mathrm{tauExpOne}(k)} \binom{2n}{n + k}_q$.
- `Papers.arxiv_2406_12332.sum_pow_succ_mul_qBinom_succ`: identity
  $\sum_{k = 0}^{n - 1} q^{k + 1} \binom{2k}{k + 1}_q =
  \sum_{k = 1}^n (\frac{k - 1}{3}) q^{\mathrm{tauExpTwo}(k)} \binom{2n}{n + k}_q$.

## Source correspondence

- `main.tex` (`\label{reduce}`, lines 153–163):
  - Tauraso (2013), Theorem 4.1 (underlying `\label{LP}`, lines 153–158):
    `Papers.arxiv_2406_12332.tauExpOne`, `Papers.arxiv_2406_12332.sum_pow_mul_qBinom_central`.
  - Tauraso (2013), Theorem 4.2 (displayed identity, lines 159–163):
    `Papers.arxiv_2406_12332.tauExpTwo`, `Papers.arxiv_2406_12332.sum_pow_succ_mul_qBinom_succ`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2406_12332

open QAnalogue

section ThreeStepTelescope

variable {A : Type*} [CommRing A]

/-- Three-step $q$-binomial telescoping identity over a commutative ring `A`: a weighted linear
combination of $\binom{2n + 2}{n + r + 2}_q - \binom{2n}{n + r + 1}_q$ and
$\binom{2n + 2}{n + r + 3}_q - \binom{2n}{n + r + 2}_q$ telescopes to a step-$3$ difference
$q^n \binom{2n}{n + r}_q - q^{n + 4r + 6} \binom{2n}{n + r + 3}_q$. -/
theorem qBinom_three_step_telescope (q : A) (n r : ℕ) :
    q ^ r * (qBinom q (2 * n + 2) (n + r + 2) - qBinom q (2 * n) (n + r + 1)) -
      q ^ (3 * r + 3) * (qBinom q (2 * n + 2) (n + r + 3) - qBinom q (2 * n) (n + r + 2)) =
    q ^ n * qBinom q (2 * n) (n + r) - q ^ (n + 4 * r + 6) * qBinom q (2 * n) (n + r + 3) := by
  rcases lt_or_ge r n with hlt | hge
  · have hb1 : qBinom q (2 * n + 2) (n + r + 2) - qBinom q (2 * n) (n + r + 1) =
        q ^ (n + r + 2) * qBinom q (2 * n + 1) (n + r + 2) +
          q ^ (n - r) * qBinom q (2 * n) (n + r) := by
      rw [qBinom_succ_succ q (2 * n + 1) (n + r + 1), qBinom_succ_succ' q (2 * n) (n + r),
        show 2 * n - (n + r) = n - r by omega]
      ring
    have hb2 : qBinom q (2 * n + 2) (n + r + 3) - qBinom q (2 * n) (n + r + 2) =
        q ^ (n + r + 3) * qBinom q (2 * n) (n + r + 3) +
          q ^ (n - 1 - r) * qBinom q (2 * n + 1) (n + r + 2) := by
      rw [qBinom_succ_succ' q (2 * n + 1) (n + r + 2), qBinom_succ_succ q (2 * n) (n + r + 2),
        show 2 * n + 1 - (n + r + 2) = n - 1 - r by omega]
      ring
    have hexp1 : r + (n + r + 2) = n + 2 * r + 2 := by omega
    have hexp2 : r + (n - r) = n := by omega
    have hexp3 : (3 * r + 3) + (n + r + 3) = n + 4 * r + 6 := by omega
    have hexp4 : (3 * r + 3) + (n - 1 - r) = n + 2 * r + 2 := by omega
    rw [hb1, hb2]
    calc
      q ^ r * (q ^ (n + r + 2) * qBinom q (2 * n + 1) (n + r + 2) +
          q ^ (n - r) * qBinom q (2 * n) (n + r)) -
        q ^ (3 * r + 3) * (q ^ (n + r + 3) * qBinom q (2 * n) (n + r + 3) +
          q ^ (n - 1 - r) * qBinom q (2 * n + 1) (n + r + 2))
        = (q ^ r * q ^ (n + r + 2)) * qBinom q (2 * n + 1) (n + r + 2) +
            (q ^ r * q ^ (n - r)) * qBinom q (2 * n) (n + r) -
            (q ^ (3 * r + 3) * q ^ (n + r + 3)) * qBinom q (2 * n) (n + r + 3) -
            (q ^ (3 * r + 3) * q ^ (n - 1 - r)) * qBinom q (2 * n + 1) (n + r + 2) := by ring
      _ = q ^ (n + 2 * r + 2) * qBinom q (2 * n + 1) (n + r + 2) +
            q ^ n * qBinom q (2 * n) (n + r) -
            q ^ (n + 4 * r + 6) * qBinom q (2 * n) (n + r + 3) -
            q ^ (n + 2 * r + 2) * qBinom q (2 * n + 1) (n + r + 2) := by
          rw [← pow_add, ← pow_add, ← pow_add, ← pow_add, hexp1, hexp2, hexp3, hexp4]
      _ = q ^ n * qBinom q (2 * n) (n + r) -
            q ^ (n + 4 * r + 6) * qBinom q (2 * n) (n + r + 3) := by ring
  · rcases eq_or_lt_of_le hge with rfl | hgt
    · have hnn : n + n = 2 * n := by omega
      rw [hnn, qBinom_self, qBinom_self,
        qBinom_eq_zero_of_lt q (by omega : 2 * n < 2 * n + 1),
        qBinom_eq_zero_of_lt q (by omega : 2 * n + 2 < 2 * n + 3),
        qBinom_eq_zero_of_lt q (by omega : 2 * n < 2 * n + 2),
        qBinom_eq_zero_of_lt q (by omega : 2 * n < 2 * n + 3)]
      ring
    · rw [qBinom_eq_zero_of_lt q (by omega : 2 * n + 2 < n + r + 2),
        qBinom_eq_zero_of_lt q (by omega : 2 * n < n + r + 1),
        qBinom_eq_zero_of_lt q (by omega : 2 * n + 2 < n + r + 3),
        qBinom_eq_zero_of_lt q (by omega : 2 * n < n + r + 2),
        qBinom_eq_zero_of_lt q (by omega : 2 * n < n + r),
        qBinom_eq_zero_of_lt q (by omega : 2 * n < n + r + 3)]
      ring

end ThreeStepTelescope

section Exponents

private lemma legendreSym_three_two : legendreSym 3 2 = -1 := by decide

private lemma legendreSym_three_three_mul (m : ℤ) : legendreSym 3 (3 * m) = 0 := by
  have hmod : (3 * m) % (3 : ℕ) = 0 := by omega
  rw [legendreSym.mod 3, hmod, legendreSym.at_zero]

private lemma legendreSym_three_three_mul_add_one (m : ℤ) : legendreSym 3 (3 * m + 1) = 1 := by
  have hmod : (3 * m + 1) % (3 : ℕ) = 1 := by omega
  rw [legendreSym.mod 3, hmod, legendreSym.at_one]

private lemma legendreSym_three_three_mul_add_two (m : ℤ) : legendreSym 3 (3 * m + 2) = -1 := by
  have hmod : (3 * m + 2) % (3 : ℕ) = 2 := by omega
  rw [legendreSym.mod 3, hmod, legendreSym_three_two]

private lemma legendreSym_three_three_mul_sub_one (m : ℤ) : legendreSym 3 (3 * m - 1) = -1 := by
  have hmod : (3 * m - 1) % (3 : ℕ) = 2 := by omega
  rw [legendreSym.mod 3, hmod, legendreSym_three_two]

private lemma nat_mod_three_cases (k : ℕ) : ∃ m, k = 3 * m ∨ k = 3 * m + 1 ∨ k = 3 * m + 2 :=
  ⟨k / 3, by omega⟩

private lemma ediv_three_mul_toNat (s : ℕ) : ((3 * (s : ℤ)) / 3).toNat = s := by omega

private lemma ediv_three_mul_add_two_toNat (s : ℕ) :
    ((3 * (s : ℤ) + 2) / 3).toNat = s := by omega

private lemma ediv_three_mul_sub_one_toNat (s : ℕ) :
    ((3 * (s : ℤ) - 1) / 3).toNat = s - 1 := by omega

/-- The quadratic $q$-exponent $\lfloor (2k^2 - k (\frac{k}{3}) - 1) / 3 \rfloor$ appearing in
the central $q$-binomial sum identity `Papers.arxiv_2406_12332.sum_pow_mul_qBinom_central`. -/
def tauExpOne (k : ℕ) : ℕ := ((2 * (k : ℤ) ^ 2 - (k : ℤ) * legendreSym 3 k - 1) / 3).toNat

/-- Explicit unfolding of `Papers.arxiv_2406_12332.tauExpOne`. -/
lemma tauExpOne_def (k : ℕ) :
    tauExpOne k = ((2 * (k : ℤ) ^ 2 - (k : ℤ) * legendreSym 3 k - 1) / 3).toNat := rfl

/-- When $(\frac{k}{3}) \neq 0$, the numerator $2k^2 - k (\frac{k}{3}) - 1$ of
`Papers.arxiv_2406_12332.tauExpOne` is non-negative. -/
lemma tauExpOne_num_nonneg {k : ℕ} (h : legendreSym 3 (k : ℤ) ≠ 0) :
    0 ≤ 2 * (k : ℤ) ^ 2 - (k : ℤ) * legendreSym 3 k - 1 := by
  obtain ⟨m, rfl | rfl | rfl⟩ := nat_mod_three_cases k
  · exfalso
    apply h
    push_cast
    exact legendreSym_three_three_mul m
  · have hleg : legendreSym 3 ((3 * m + 1 : ℕ) : ℤ) = 1 := by
      push_cast
      exact legendreSym_three_three_mul_add_one m
    have hval : 2 * ((3 * m + 1 : ℕ) : ℤ) ^ 2 -
        ((3 * m + 1 : ℕ) : ℤ) * legendreSym 3 ((3 * m + 1 : ℕ) : ℤ) - 1 =
        18 * (m : ℤ) ^ 2 + 9 * (m : ℤ) := by
      rw [hleg]
      push_cast
      ring
    rw [hval]
    positivity
  · have hleg : legendreSym 3 ((3 * m + 2 : ℕ) : ℤ) = -1 := by
      push_cast
      exact legendreSym_three_three_mul_add_two m
    have hval : 2 * ((3 * m + 2 : ℕ) : ℤ) ^ 2 -
        ((3 * m + 2 : ℕ) : ℤ) * legendreSym 3 ((3 * m + 2 : ℕ) : ℤ) - 1 =
        18 * (m : ℤ) ^ 2 + 27 * (m : ℤ) + 9 := by
      rw [hleg]
      push_cast
      ring
    rw [hval]
    positivity

/-- When $(\frac{k}{3}) \neq 0$, the numerator $2k^2 - k (\frac{k}{3}) - 1$ of
`Papers.arxiv_2406_12332.tauExpOne` is divisible by $3$ in $\mathbb{Z}$. -/
lemma three_dvd_tauExpOne_num {k : ℕ} (h : legendreSym 3 (k : ℤ) ≠ 0) :
    (3 : ℤ) ∣ 2 * (k : ℤ) ^ 2 - (k : ℤ) * legendreSym 3 k - 1 := by
  obtain ⟨m, rfl | rfl | rfl⟩ := nat_mod_three_cases k
  · exfalso
    apply h
    push_cast
    exact legendreSym_three_three_mul m
  · refine ⟨6 * (m : ℤ) ^ 2 + 3 * (m : ℤ), ?_⟩
    have hleg : legendreSym 3 ((3 * m + 1 : ℕ) : ℤ) = 1 := by
      push_cast
      exact legendreSym_three_three_mul_add_one m
    rw [hleg]
    push_cast
    ring
  · refine ⟨6 * (m : ℤ) ^ 2 + 9 * (m : ℤ) + 3, ?_⟩
    have hleg : legendreSym 3 ((3 * m + 2 : ℕ) : ℤ) = -1 := by
      push_cast
      exact legendreSym_three_three_mul_add_two m
    rw [hleg]
    push_cast
    ring

/-- Exact division identity $3 \cdot \mathrm{tauExpOne}(k) = 2k^2 - k (\frac{k}{3}) - 1$ whenever
$(\frac{k}{3}) \neq 0$. -/
lemma three_mul_tauExpOne_eq {k : ℕ} (h : legendreSym 3 (k : ℤ) ≠ 0) :
    3 * (tauExpOne k : ℤ) = 2 * (k : ℤ) ^ 2 - (k : ℤ) * legendreSym 3 k - 1 := by
  have hnn := tauExpOne_num_nonneg h
  obtain ⟨d, hd⟩ := three_dvd_tauExpOne_num h
  rw [tauExpOne_def, hd, Int.mul_ediv_cancel_left _ (by decide : (3 : ℤ) ≠ 0),
    Int.toNat_of_nonneg (by omega : 0 ≤ d)]

/-- Evaluation $\mathrm{tauExpOne}(0) = 0$. -/
@[simp, grind =]
lemma tauExpOne_zero : tauExpOne 0 = 0 := by decide

/-- Evaluation $\mathrm{tauExpOne}(1) = 0$. -/
@[simp, grind =]
lemma tauExpOne_one : tauExpOne 1 = 0 := by decide

/-- Evaluation $\mathrm{tauExpOne}(2) = 3$. -/
@[simp, grind =]
lemma tauExpOne_two : tauExpOne 2 = 3 := by decide

/-- Closed-form evaluation $\mathrm{tauExpOne}(3m) = 6m^2 - 1$ in $\mathbb{N}$. -/
@[simp, grind =]
lemma tauExpOne_three_mul (m : ℕ) : tauExpOne (3 * m) = 6 * m ^ 2 - 1 := by
  rw [tauExpOne_def]
  have hleg : legendreSym 3 ((3 * m : ℕ) : ℤ) = 0 := by
    push_cast
    exact legendreSym_three_three_mul m
  have hnum : 2 * ((3 * m : ℕ) : ℤ) ^ 2 -
      ((3 * m : ℕ) : ℤ) * legendreSym 3 ((3 * m : ℕ) : ℤ) - 1 =
      3 * ((6 * m ^ 2 : ℕ) : ℤ) - 1 := by
    rw [hleg]
    push_cast
    ring
  rw [hnum, ediv_three_mul_sub_one_toNat]

/-- Closed-form evaluation $\mathrm{tauExpOne}(3m + 1) = 6m^2 + 3m$. -/
@[simp, grind =]
lemma tauExpOne_three_mul_add_one (m : ℕ) : tauExpOne (3 * m + 1) = 6 * m ^ 2 + 3 * m := by
  rw [tauExpOne_def]
  have hleg : legendreSym 3 ((3 * m + 1 : ℕ) : ℤ) = 1 := by
    push_cast
    exact legendreSym_three_three_mul_add_one m
  have hnum : 2 * ((3 * m + 1 : ℕ) : ℤ) ^ 2 -
      ((3 * m + 1 : ℕ) : ℤ) * legendreSym 3 ((3 * m + 1 : ℕ) : ℤ) - 1 =
      3 * ((6 * m ^ 2 + 3 * m : ℕ) : ℤ) := by
    rw [hleg]
    push_cast
    ring
  rw [hnum, ediv_three_mul_toNat]

/-- Closed-form evaluation $\mathrm{tauExpOne}(3m + 2) = 6m^2 + 9m + 3$. -/
@[simp, grind =]
lemma tauExpOne_three_mul_add_two (m : ℕ) : tauExpOne (3 * m + 2) = 6 * m ^ 2 + 9 * m + 3 := by
  rw [tauExpOne_def]
  have hleg : legendreSym 3 ((3 * m + 2 : ℕ) : ℤ) = -1 := by
    push_cast
    exact legendreSym_three_three_mul_add_two m
  have hnum : 2 * ((3 * m + 2 : ℕ) : ℤ) ^ 2 -
      ((3 * m + 2 : ℕ) : ℤ) * legendreSym 3 ((3 * m + 2 : ℕ) : ℤ) - 1 =
      3 * ((6 * m ^ 2 + 9 * m + 3 : ℕ) : ℤ) := by
    rw [hleg]
    push_cast
    ring
  rw [hnum, ediv_three_mul_toNat]

/-- Closed-form evaluation $\mathrm{tauExpOne}(3m + 3) = 6m^2 + 12m + 5$. -/
@[simp, grind =]
lemma tauExpOne_three_mul_add_three (m : ℕ) :
    tauExpOne (3 * m + 3) = 6 * m ^ 2 + 12 * m + 5 := by
  rw [show 3 * m + 3 = 3 * (m + 1) from rfl, tauExpOne_three_mul]
  have hsq : 6 * (m + 1) ^ 2 = (6 * m ^ 2 + 12 * m + 5) + 1 := by ring
  rw [hsq, Nat.add_sub_cancel]

/-- The quadratic $q$-exponent $\lfloor (2k^2 - k (\frac{k - 1}{3})) / 3 \rfloor$ appearing in
the shifted $q$-binomial sum identity `Papers.arxiv_2406_12332.sum_pow_succ_mul_qBinom_succ`. -/
def tauExpTwo (k : ℕ) : ℕ := ((2 * (k : ℤ) ^ 2 - (k : ℤ) * legendreSym 3 (k - 1)) / 3).toNat

/-- Explicit unfolding of `Papers.arxiv_2406_12332.tauExpTwo`. -/
lemma tauExpTwo_def (k : ℕ) :
    tauExpTwo k = ((2 * (k : ℤ) ^ 2 - (k : ℤ) * legendreSym 3 (k - 1)) / 3).toNat := rfl

/-- For every $k \in \mathbb{N}$, the numerator $2k^2 - k (\frac{k - 1}{3})$ of
`Papers.arxiv_2406_12332.tauExpTwo` is non-negative. -/
lemma tauExpTwo_num_nonneg (k : ℕ) :
    0 ≤ 2 * (k : ℤ) ^ 2 - (k : ℤ) * legendreSym 3 ((k : ℤ) - 1) := by
  obtain ⟨m, rfl | rfl | rfl⟩ := nat_mod_three_cases k
  · have hleg : legendreSym 3 (((3 * m : ℕ) : ℤ) - 1) = -1 := by
      push_cast
      exact legendreSym_three_three_mul_sub_one m
    have hval : 2 * ((3 * m : ℕ) : ℤ) ^ 2 -
        ((3 * m : ℕ) : ℤ) * legendreSym 3 (((3 * m : ℕ) : ℤ) - 1) =
        18 * (m : ℤ) ^ 2 + 3 * (m : ℤ) := by
      rw [hleg]
      push_cast
      ring
    rw [hval]
    positivity
  · have hleg : legendreSym 3 (((3 * m + 1 : ℕ) : ℤ) - 1) = 0 := by
      rw [show ((3 * m + 1 : ℕ) : ℤ) - 1 = 3 * (m : ℤ) by push_cast; ring]
      exact legendreSym_three_three_mul m
    have hval : 2 * ((3 * m + 1 : ℕ) : ℤ) ^ 2 -
        ((3 * m + 1 : ℕ) : ℤ) * legendreSym 3 (((3 * m + 1 : ℕ) : ℤ) - 1) =
        18 * (m : ℤ) ^ 2 + 12 * (m : ℤ) + 2 := by
      rw [hleg]
      push_cast
      ring
    rw [hval]
    positivity
  · have hleg : legendreSym 3 (((3 * m + 2 : ℕ) : ℤ) - 1) = 1 := by
      rw [show ((3 * m + 2 : ℕ) : ℤ) - 1 = 3 * (m : ℤ) + 1 by push_cast; ring]
      exact legendreSym_three_three_mul_add_one m
    have hval : 2 * ((3 * m + 2 : ℕ) : ℤ) ^ 2 -
        ((3 * m + 2 : ℕ) : ℤ) * legendreSym 3 (((3 * m + 2 : ℕ) : ℤ) - 1) =
        18 * (m : ℤ) ^ 2 + 21 * (m : ℤ) + 6 := by
      rw [hleg]
      push_cast
      ring
    rw [hval]
    positivity

/-- When $(\frac{k - 1}{3}) \neq 0$, the numerator $2k^2 - k (\frac{k - 1}{3})$ of
`Papers.arxiv_2406_12332.tauExpTwo` is divisible by $3$ in $\mathbb{Z}$. -/
lemma three_dvd_tauExpTwo_num {k : ℕ} (h : legendreSym 3 ((k : ℤ) - 1) ≠ 0) :
    (3 : ℤ) ∣ 2 * (k : ℤ) ^ 2 - (k : ℤ) * legendreSym 3 ((k : ℤ) - 1) := by
  obtain ⟨m, rfl | rfl | rfl⟩ := nat_mod_three_cases k
  · refine ⟨6 * (m : ℤ) ^ 2 + (m : ℤ), ?_⟩
    have hleg : legendreSym 3 (((3 * m : ℕ) : ℤ) - 1) = -1 := by
      push_cast
      exact legendreSym_three_three_mul_sub_one m
    rw [hleg]
    push_cast
    ring
  · exfalso
    apply h
    rw [show ((3 * m + 1 : ℕ) : ℤ) - 1 = 3 * (m : ℤ) by push_cast; ring]
    exact legendreSym_three_three_mul m
  · refine ⟨6 * (m : ℤ) ^ 2 + 7 * (m : ℤ) + 2, ?_⟩
    have hleg : legendreSym 3 (((3 * m + 2 : ℕ) : ℤ) - 1) = 1 := by
      rw [show ((3 * m + 2 : ℕ) : ℤ) - 1 = 3 * (m : ℤ) + 1 by push_cast; ring]
      exact legendreSym_three_three_mul_add_one m
    rw [hleg]
    push_cast
    ring

/-- Exact division identity $3 \cdot \mathrm{tauExpTwo}(k) = 2k^2 - k (\frac{k - 1}{3})$ whenever
$(\frac{k - 1}{3}) \neq 0$. -/
lemma three_mul_tauExpTwo_eq {k : ℕ} (h : legendreSym 3 ((k : ℤ) - 1) ≠ 0) :
    3 * (tauExpTwo k : ℤ) = 2 * (k : ℤ) ^ 2 - (k : ℤ) * legendreSym 3 ((k : ℤ) - 1) := by
  have hnn := tauExpTwo_num_nonneg k
  obtain ⟨d, hd⟩ := three_dvd_tauExpTwo_num h
  rw [tauExpTwo_def, hd, Int.mul_ediv_cancel_left _ (by decide : (3 : ℤ) ≠ 0),
    Int.toNat_of_nonneg (by omega : 0 ≤ d)]

/-- Evaluation $\mathrm{tauExpTwo}(0) = 0$. -/
@[simp, grind =]
lemma tauExpTwo_zero : tauExpTwo 0 = 0 := by decide

/-- Evaluation $\mathrm{tauExpTwo}(1) = 0$. -/
@[simp, grind =]
lemma tauExpTwo_one : tauExpTwo 1 = 0 := by decide

/-- Evaluation $\mathrm{tauExpTwo}(2) = 2$. -/
@[simp, grind =]
lemma tauExpTwo_two : tauExpTwo 2 = 2 := by decide

/-- Closed-form evaluation $\mathrm{tauExpTwo}(3m) = 6m^2 + m$. -/
@[simp, grind =]
lemma tauExpTwo_three_mul (m : ℕ) : tauExpTwo (3 * m) = 6 * m ^ 2 + m := by
  rw [tauExpTwo_def]
  have hleg : legendreSym 3 (((3 * m : ℕ) : ℤ) - 1) = -1 := by
    push_cast
    exact legendreSym_three_three_mul_sub_one m
  have hnum : 2 * ((3 * m : ℕ) : ℤ) ^ 2 -
      ((3 * m : ℕ) : ℤ) * legendreSym 3 (((3 * m : ℕ) : ℤ) - 1) =
      3 * ((6 * m ^ 2 + m : ℕ) : ℤ) := by
    rw [hleg]
    push_cast
    ring
  rw [hnum, ediv_three_mul_toNat]

/-- Closed-form evaluation $\mathrm{tauExpTwo}(3m + 1) = 6m^2 + 4m$. -/
@[simp, grind =]
lemma tauExpTwo_three_mul_add_one (m : ℕ) : tauExpTwo (3 * m + 1) = 6 * m ^ 2 + 4 * m := by
  rw [tauExpTwo_def]
  have hleg : legendreSym 3 (((3 * m + 1 : ℕ) : ℤ) - 1) = 0 := by
    rw [show ((3 * m + 1 : ℕ) : ℤ) - 1 = 3 * (m : ℤ) by push_cast; ring]
    exact legendreSym_three_three_mul m
  have hnum : 2 * ((3 * m + 1 : ℕ) : ℤ) ^ 2 -
      ((3 * m + 1 : ℕ) : ℤ) * legendreSym 3 (((3 * m + 1 : ℕ) : ℤ) - 1) =
      3 * ((6 * m ^ 2 + 4 * m : ℕ) : ℤ) + 2 := by
    rw [hleg]
    push_cast
    ring
  rw [hnum, ediv_three_mul_add_two_toNat]

/-- Closed-form evaluation $\mathrm{tauExpTwo}(3m + 2) = 6m^2 + 7m + 2$. -/
@[simp, grind =]
lemma tauExpTwo_three_mul_add_two (m : ℕ) : tauExpTwo (3 * m + 2) = 6 * m ^ 2 + 7 * m + 2 := by
  rw [tauExpTwo_def]
  have hleg : legendreSym 3 (((3 * m + 2 : ℕ) : ℤ) - 1) = 1 := by
    rw [show ((3 * m + 2 : ℕ) : ℤ) - 1 = 3 * (m : ℤ) + 1 by push_cast; ring]
    exact legendreSym_three_three_mul_add_one m
  have hnum : 2 * ((3 * m + 2 : ℕ) : ℤ) ^ 2 -
      ((3 * m + 2 : ℕ) : ℤ) * legendreSym 3 (((3 * m + 2 : ℕ) : ℤ) - 1) =
      3 * ((6 * m ^ 2 + 7 * m + 2 : ℕ) : ℤ) := by
    rw [hleg]
    push_cast
    ring
  rw [hnum, ediv_three_mul_toNat]

/-- Closed-form evaluation $\mathrm{tauExpTwo}(3m + 3) = 6m^2 + 13m + 7$. -/
@[simp, grind =]
lemma tauExpTwo_three_mul_add_three (m : ℕ) :
    tauExpTwo (3 * m + 3) = 6 * m ^ 2 + 13 * m + 7 := by
  rw [show 3 * m + 3 = 3 * (m + 1) from rfl, tauExpTwo_three_mul]
  ring

end Exponents

section SumIdentities

variable {A : Type*} [CommRing A]

private lemma sum_Icc_qBinom_eq_of_le (f : ℕ → A) (q : A) {n N : ℕ} (hle : n ≤ N) :
    ∑ k ∈ Finset.Icc 1 n, f k * qBinom q (2 * n) (n + k) =
      ∑ k ∈ Finset.Icc 1 N, f k * qBinom q (2 * n) (n + k) := by
  refine Finset.sum_subset (Finset.Icc_subset_Icc_right hle) fun k hk hnot ↦ ?_
  rw [Finset.mem_Icc] at hk hnot
  rw [qBinom_eq_zero_of_lt q (by omega : 2 * n < n + k), mul_zero]

private lemma sum_Icc_three_mul (f : ℕ → A) (M : ℕ) :
    ∑ k ∈ Finset.Icc 1 (3 * M), f k =
      ∑ m ∈ Finset.range M, (f (3 * m + 1) + f (3 * m + 2) + f (3 * m + 3)) := by
  induction M with
  | zero => simp
  | succ M ih =>
    have h1 : 1 ≤ 3 * M + 1 := by omega
    have h2 : 1 ≤ 3 * M + 2 := by omega
    have h3 : 1 ≤ 3 * M + 3 := by omega
    rw [show 3 * (M + 1) = (3 * M + 2) + 1 from rfl, Finset.sum_Icc_succ_top h3,
      show 3 * M + 2 = (3 * M + 1) + 1 from rfl, Finset.sum_Icc_succ_top h2,
      show 3 * M + 1 = (3 * M) + 1 from rfl, Finset.sum_Icc_succ_top h1,
      ih, Finset.sum_range_succ]
    abel

private lemma central_step_block (q : A) (n m : ℕ) :
    let d : ℕ → A := fun k ↦ qBinom q (2 * n + 2) (n + 1 + k) - qBinom q (2 * n) (n + k)
    let f : ℕ → A := fun k ↦ (legendreSym 3 (k : ℤ) : A) * q ^ tauExpOne k * d k
    f (3 * m + 1) + f (3 * m + 2) + f (3 * m + 3) =
      q ^ n * q ^ (6 * m ^ 2) * qBinom q (2 * n) (n + 3 * m) -
        q ^ n * q ^ (6 * (m + 1) ^ 2) * qBinom q (2 * n) (n + 3 * (m + 1)) := by
  intro d f
  have hleg3 : legendreSym 3 (3 * (m : ℤ) + 3) = 0 := by
    rw [show 3 * (m : ℤ) + 3 = 3 * ((m : ℤ) + 1) by ring]
    exact legendreSym_three_three_mul ((m : ℤ) + 1)
  have hd1 : d (3 * m + 1) =
      qBinom q (2 * n + 2) (n + 3 * m + 2) - qBinom q (2 * n) (n + 3 * m + 1) := by
    dsimp [d]
    rw [show n + 1 + (3 * m + 1) = n + 3 * m + 2 by omega,
      show n + (3 * m + 1) = n + 3 * m + 1 by omega]
  have hd2 : d (3 * m + 2) =
      qBinom q (2 * n + 2) (n + 3 * m + 3) - qBinom q (2 * n) (n + 3 * m + 2) := by
    dsimp [d]
    rw [show n + 1 + (3 * m + 2) = n + 3 * m + 3 by omega,
      show n + (3 * m + 2) = n + 3 * m + 2 by omega]
  have hf : f (3 * m + 1) + f (3 * m + 2) + f (3 * m + 3) =
      q ^ (6 * m ^ 2) *
        (q ^ (3 * m) * (qBinom q (2 * n + 2) (n + 3 * m + 2) - qBinom q (2 * n) (n + 3 * m + 1)) -
          q ^ (3 * (3 * m) + 3) *
            (qBinom q (2 * n + 2) (n + 3 * m + 3) - qBinom q (2 * n) (n + 3 * m + 2))) := by
    dsimp [f]
    rw [legendreSym_three_three_mul_add_one, legendreSym_three_three_mul_add_two, hleg3,
      tauExpOne_three_mul_add_one, tauExpOne_three_mul_add_two, hd1, hd2]
    push_cast
    rw [pow_add q (6 * m ^ 2) (3 * m),
      show 6 * m ^ 2 + 9 * m + 3 = 6 * m ^ 2 + (3 * (3 * m) + 3) by ring,
      pow_add q (6 * m ^ 2) (3 * (3 * m) + 3)]
    ring
  rw [hf, qBinom_three_step_telescope q n (3 * m)]
  have hexp : 6 * m ^ 2 + (n + 4 * (3 * m) + 6) = n + 6 * (m + 1) ^ 2 := by ring
  rw [mul_sub, ← mul_assoc (q ^ (6 * m ^ 2)) (q ^ n), ← pow_add q (6 * m ^ 2) n,
    add_comm (6 * m ^ 2) n, pow_add q n (6 * m ^ 2),
    ← mul_assoc (q ^ (6 * m ^ 2)) (q ^ (n + 4 * (3 * m) + 6)),
    ← pow_add q (6 * m ^ 2) (n + 4 * (3 * m) + 6), hexp, pow_add q n (6 * (m + 1) ^ 2),
    show n + 3 * m + 3 = n + 3 * (m + 1) by omega]

/-- Identity for the $q$-weighted sum of central Gaussian $q$-binomial coefficients over any
commutative ring `A`:
$\sum_{k = 0}^{n - 1} q^k \binom{2k}{k}_q =
\sum_{k = 1}^n (\frac{k}{3}) q^{\mathrm{tauExpOne}(k)} \binom{2n}{n + k}_q$. -/
theorem sum_pow_mul_qBinom_central (q : A) (n : ℕ) :
    ∑ k ∈ Finset.range n, q ^ k * qBinom q (2 * k) k =
      ∑ k ∈ Finset.Icc 1 n, (legendreSym 3 (k : ℤ) : A) * q ^ tauExpOne k *
        qBinom q (2 * n) (n + k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    let w : ℕ → A := fun k ↦ (legendreSym 3 (k : ℤ) : A) * q ^ tauExpOne k
    let g : ℕ → A := fun m ↦ q ^ n * q ^ (6 * m ^ 2) * qBinom q (2 * n) (n + 3 * m)
    have hSn : ∑ k ∈ Finset.Icc 1 n, w k * qBinom q (2 * n) (n + k) =
        ∑ k ∈ Finset.Icc 1 (3 * (n + 1)), w k * qBinom q (2 * n) (n + k) :=
      sum_Icc_qBinom_eq_of_le w q (by omega)
    have hSn1 : ∑ k ∈ Finset.Icc 1 (n + 1), w k * qBinom q (2 * (n + 1)) (n + 1 + k) =
        ∑ k ∈ Finset.Icc 1 (3 * (n + 1)), w k * qBinom q (2 * (n + 1)) (n + 1 + k) :=
      sum_Icc_qBinom_eq_of_le w q (by omega)
    have hdiff :
        (∑ k ∈ Finset.Icc 1 (n + 1), w k * qBinom q (2 * (n + 1)) (n + 1 + k)) -
          (∑ k ∈ Finset.Icc 1 n, w k * qBinom q (2 * n) (n + k)) =
        q ^ n * qBinom q (2 * n) n := by
      rw [hSn1, hSn, ← Finset.sum_sub_distrib]
      have hcongr : ∑ k ∈ Finset.Icc 1 (3 * (n + 1)),
            (w k * qBinom q (2 * (n + 1)) (n + 1 + k) - w k * qBinom q (2 * n) (n + k)) =
          ∑ k ∈ Finset.Icc 1 (3 * (n + 1)),
            w k * (qBinom q (2 * n + 2) (n + 1 + k) - qBinom q (2 * n) (n + k)) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [show 2 * (n + 1) = 2 * n + 2 by omega, mul_sub]
      rw [hcongr, sum_Icc_three_mul]
      have htel : ∑ m ∈ Finset.range (n + 1),
            (w (3 * m + 1) *
                (qBinom q (2 * n + 2) (n + 1 + (3 * m + 1)) - qBinom q (2 * n) (n + (3 * m + 1))) +
              w (3 * m + 2) *
                (qBinom q (2 * n + 2) (n + 1 + (3 * m + 2)) - qBinom q (2 * n) (n + (3 * m + 2))) +
              w (3 * m + 3) *
                (qBinom q (2 * n + 2) (n + 1 + (3 * m + 3)) - qBinom q (2 * n) (n + (3 * m + 3)))) =
          ∑ m ∈ Finset.range (n + 1), (g m - g (m + 1)) := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        exact central_step_block q n m
      rw [htel, Finset.sum_range_sub' g (n + 1)]
      dsimp [g]
      rw [qBinom_eq_zero_of_lt q (by omega : 2 * n < n + 3 * (n + 1))]
      simp
    rw [Finset.sum_range_succ, ih]
    exact eq_of_sub_eq_zero (by rw [← hdiff]; abel)

private lemma succ_step_block (q : A) (n m : ℕ) :
    let d : ℕ → A := fun k ↦ qBinom q (2 * n + 2) (n + 1 + k) - qBinom q (2 * n) (n + k)
    let f : ℕ → A := fun k ↦ (legendreSym 3 ((k : ℤ) - 1) : A) * q ^ tauExpTwo k * d k
    f (3 * m + 1) + f (3 * m + 2) + f (3 * m + 3) =
      q ^ (n + 1) * q ^ (6 * m ^ 2 + 4 * m) * qBinom q (2 * n) (n + 3 * m + 1) -
        q ^ (n + 1) * q ^ (6 * (m + 1) ^ 2 + 4 * (m + 1)) *
          qBinom q (2 * n) (n + 3 * (m + 1) + 1) := by
  intro d f
  have hleg1 : legendreSym 3 (3 * (m : ℤ) + 1 - 1) = 0 := by
    rw [show 3 * (m : ℤ) + 1 - 1 = 3 * (m : ℤ) by ring]
    exact legendreSym_three_three_mul m
  have hleg2 : legendreSym 3 (3 * (m : ℤ) + 2 - 1) = 1 := by
    rw [show 3 * (m : ℤ) + 2 - 1 = 3 * (m : ℤ) + 1 by ring]
    exact legendreSym_three_three_mul_add_one m
  have hleg3 : legendreSym 3 (3 * (m : ℤ) + 3 - 1) = -1 := by
    rw [show 3 * (m : ℤ) + 3 - 1 = 3 * (m : ℤ) + 2 by ring]
    exact legendreSym_three_three_mul_add_two m
  have hd2 : d (3 * m + 2) =
      qBinom q (2 * n + 2) (n + (3 * m + 1) + 2) - qBinom q (2 * n) (n + (3 * m + 1) + 1) := by
    dsimp [d]
    rw [show n + 1 + (3 * m + 2) = n + (3 * m + 1) + 2 by omega,
      show n + (3 * m + 2) = n + (3 * m + 1) + 1 by omega]
  have hd3 : d (3 * m + 3) =
      qBinom q (2 * n + 2) (n + (3 * m + 1) + 3) - qBinom q (2 * n) (n + (3 * m + 1) + 2) := by
    dsimp [d]
    rw [show n + 1 + (3 * m + 3) = n + (3 * m + 1) + 3 by omega,
      show n + (3 * m + 3) = n + (3 * m + 1) + 2 by omega]
  have hf : f (3 * m + 1) + f (3 * m + 2) + f (3 * m + 3) =
      q ^ (6 * m ^ 2 + 4 * m + 1) *
        (q ^ (3 * m + 1) *
            (qBinom q (2 * n + 2) (n + (3 * m + 1) + 2) -
              qBinom q (2 * n) (n + (3 * m + 1) + 1)) -
          q ^ (3 * (3 * m + 1) + 3) *
            (qBinom q (2 * n + 2) (n + (3 * m + 1) + 3) -
              qBinom q (2 * n) (n + (3 * m + 1) + 2))) := by
    dsimp [f]
    rw [hleg1, hleg2, hleg3, tauExpTwo_three_mul_add_two, tauExpTwo_three_mul_add_three, hd2, hd3]
    push_cast
    rw [show 6 * m ^ 2 + 7 * m + 2 = (6 * m ^ 2 + 4 * m + 1) + (3 * m + 1) by ring,
      pow_add q (6 * m ^ 2 + 4 * m + 1) (3 * m + 1),
      show 6 * m ^ 2 + 13 * m + 7 = (6 * m ^ 2 + 4 * m + 1) + (3 * (3 * m + 1) + 3) by ring,
      pow_add q (6 * m ^ 2 + 4 * m + 1) (3 * (3 * m + 1) + 3)]
    ring
  rw [hf, qBinom_three_step_telescope q n (3 * m + 1)]
  have hexp1 : (6 * m ^ 2 + 4 * m + 1) + n = (n + 1) + (6 * m ^ 2 + 4 * m) := by omega
  have hexp2 : (6 * m ^ 2 + 4 * m + 1) + (n + 4 * (3 * m + 1) + 6) =
      (n + 1) + (6 * (m + 1) ^ 2 + 4 * (m + 1)) := by ring
  rw [mul_sub, ← mul_assoc (q ^ (6 * m ^ 2 + 4 * m + 1)) (q ^ n),
    ← pow_add q (6 * m ^ 2 + 4 * m + 1) n, hexp1, pow_add q (n + 1) (6 * m ^ 2 + 4 * m),
    ← mul_assoc (q ^ (6 * m ^ 2 + 4 * m + 1)) (q ^ (n + 4 * (3 * m + 1) + 6)),
    ← pow_add q (6 * m ^ 2 + 4 * m + 1) (n + 4 * (3 * m + 1) + 6), hexp2,
    pow_add q (n + 1) (6 * (m + 1) ^ 2 + 4 * (m + 1)),
    show n + (3 * m + 1) = n + 3 * m + 1 by omega,
    show n + 3 * m + 1 + 3 = n + 3 * (m + 1) + 1 by omega]

/-- Identity for the $q$-weighted sum of sub-central Gaussian $q$-binomial coefficients over any
commutative ring `A`:
$\sum_{k = 0}^{n - 1} q^{k + 1} \binom{2k}{k + 1}_q =
\sum_{k = 1}^n (\frac{k - 1}{3}) q^{\mathrm{tauExpTwo}(k)} \binom{2n}{n + k}_q$. -/
theorem sum_pow_succ_mul_qBinom_succ (q : A) (n : ℕ) :
    ∑ k ∈ Finset.range n, q ^ (k + 1) * qBinom q (2 * k) (k + 1) =
      ∑ k ∈ Finset.Icc 1 n, (legendreSym 3 ((k : ℤ) - 1) : A) * q ^ tauExpTwo k *
        qBinom q (2 * n) (n + k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    let w : ℕ → A := fun k ↦ (legendreSym 3 ((k : ℤ) - 1) : A) * q ^ tauExpTwo k
    let g : ℕ → A :=
      fun m ↦ q ^ (n + 1) * q ^ (6 * m ^ 2 + 4 * m) * qBinom q (2 * n) (n + 3 * m + 1)
    have hSn : ∑ k ∈ Finset.Icc 1 n, w k * qBinom q (2 * n) (n + k) =
        ∑ k ∈ Finset.Icc 1 (3 * (n + 1)), w k * qBinom q (2 * n) (n + k) :=
      sum_Icc_qBinom_eq_of_le w q (by omega)
    have hSn1 : ∑ k ∈ Finset.Icc 1 (n + 1), w k * qBinom q (2 * (n + 1)) (n + 1 + k) =
        ∑ k ∈ Finset.Icc 1 (3 * (n + 1)), w k * qBinom q (2 * (n + 1)) (n + 1 + k) :=
      sum_Icc_qBinom_eq_of_le w q (by omega)
    have hdiff :
        (∑ k ∈ Finset.Icc 1 (n + 1), w k * qBinom q (2 * (n + 1)) (n + 1 + k)) -
          (∑ k ∈ Finset.Icc 1 n, w k * qBinom q (2 * n) (n + k)) =
        q ^ (n + 1) * qBinom q (2 * n) (n + 1) := by
      rw [hSn1, hSn, ← Finset.sum_sub_distrib]
      have hcongr : ∑ k ∈ Finset.Icc 1 (3 * (n + 1)),
            (w k * qBinom q (2 * (n + 1)) (n + 1 + k) - w k * qBinom q (2 * n) (n + k)) =
          ∑ k ∈ Finset.Icc 1 (3 * (n + 1)),
            w k * (qBinom q (2 * n + 2) (n + 1 + k) - qBinom q (2 * n) (n + k)) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [show 2 * (n + 1) = 2 * n + 2 by omega, mul_sub]
      rw [hcongr, sum_Icc_three_mul]
      have htel : ∑ m ∈ Finset.range (n + 1),
            (w (3 * m + 1) *
                (qBinom q (2 * n + 2) (n + 1 + (3 * m + 1)) - qBinom q (2 * n) (n + (3 * m + 1))) +
              w (3 * m + 2) *
                (qBinom q (2 * n + 2) (n + 1 + (3 * m + 2)) - qBinom q (2 * n) (n + (3 * m + 2))) +
              w (3 * m + 3) *
                (qBinom q (2 * n + 2) (n + 1 + (3 * m + 3)) - qBinom q (2 * n) (n + (3 * m + 3)))) =
          ∑ m ∈ Finset.range (n + 1), (g m - g (m + 1)) := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        exact succ_step_block q n m
      rw [htel, Finset.sum_range_sub' g (n + 1)]
      dsimp [g]
      rw [qBinom_eq_zero_of_lt q (by omega : 2 * n < n + 3 * (n + 1) + 1)]
      simp
    rw [Finset.sum_range_succ, ih]
    exact eq_of_sub_eq_zero (by rw [← hdiff]; abel)

end SumIdentities

end Papers.arxiv_2406_12332
