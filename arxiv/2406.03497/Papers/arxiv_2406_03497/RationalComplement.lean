module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evelina Dubovski, "Divisor Functions:
   Train-like Structure and Density Properties", arXiv:2406.03497,
   https://arxiv.org/abs/2406.03497. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Topology.MetricSpace.Basic
public import Papers.arxiv_2406_03497.Basic

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rational Complement Density and Non-Range Constructions

Formalization of Section 4 ("Density of the complement within rationals") of Evelina Dubovski,
"Divisor Functions: Train-like Structure and Density Properties" (`arXiv:2406.03497`):

* **Rationality for natural exponents**: for every $s \in \mathbb{N}$, the range
  $R(f_s) = \{f_s(n) : n \ge 1\}$ lies inside $\mathbb{Q}$.
* **Composite reciprocal obstruction**: for every $s \in \mathbb{N}$ with $s > 0$ and every
  composite $n > 1$, the rational number $1 + 1 / n^s$ does not belong to $R(f_s)$.
* **Sharp non-range witness**: for $s \in \mathbb{N}$ with $s > 0$, $N \in \mathbb{N}$ with $N > 0$,
  and prime $P > N$, the rational number $f_s(N) - \frac{1}{P^s N^{s+1}}$ lies strictly below
  $f_s(N)$ and outside $R(f_s)$.
* **Density of $\mathbb{Q} \setminus R(f_s)$ in $[1, \infty)$**: for every integer $s \ge 0$, every
  open subinterval $(a, b) \subseteq [1, \infty)$ contains infinitely many rationals outside
  $R(f_s)$. At $s = 1$, $\mathbb{Q} \cap R(f_1)$ and $\mathbb{Q} \cap [1, \infty) \setminus R(f_1)$
  form a complementary partition of $\mathbb{Q} \cap [1, \infty)$ into two dense subsets of
  $[1, \infty)$.
* **Irrationality at non-integer exponents**: at prime arguments $p$, $f_s(p) \in \mathbb{Q}$ if
  and only if $p^{-s} \in \mathbb{Q}$ (equivalently $p^s \in \mathbb{Q}$), and at prime powers
  $p^k$ ($k > 0$), $f_s(p^k) \notin \mathbb{Q}$ whenever $\{1, p^{-s}, \dots, p^{-ks}\}$ is
  $\mathbb{Q}$-linearly independent (in particular unconditionally for $s = 1 / 2$).

## Main declarations

- `Papers.arxiv_2406_03497.mem_posDivisorRange_natCast_rat`,
  `Papers.arxiv_2406_03497.posDivisorRange_natCast_subset_rat`.
- `Papers.arxiv_2406_03497.divisorRatio_natCast_ne_one_add_inv_pow`,
  `Papers.arxiv_2406_03497.one_add_inv_pow_not_mem_posDivisorRange`.
- `Papers.arxiv_2406_03497.nonRangeWitnessRat`,
  `Papers.arxiv_2406_03497.nonRangeWitnessRat_def`,
  `Papers.arxiv_2406_03497.cast_nonRangeWitnessRat`,
  `Papers.arxiv_2406_03497.cast_nonRangeWitnessRat_lt`,
  `Papers.arxiv_2406_03497.sub_inv_prime_pow_mul_not_mem`,
  `Papers.arxiv_2406_03497.nonRangeWitnessRat_not_mem_posDivisorRange`.
- `Papers.arxiv_2406_03497.rational_complement_dense`,
  `Papers.arxiv_2406_03497.rational_complement_infinite_btwn`,
  `Papers.arxiv_2406_03497.Ici_one_subset_closure_rational_complement`,
  `Papers.arxiv_2406_03497.dense_rational_complement`,
  `Papers.arxiv_2406_03497.posDivisorRange_one_dense_btwn`,
  `Papers.arxiv_2406_03497.posDivisorRange_one_rat_dense_btwn`,
  `Papers.arxiv_2406_03497.Ici_one_subset_closure_posDivisorRange_one`,
  `Papers.arxiv_2406_03497.rat_Ici_one_partition`.
- `Papers.arxiv_2406_03497.divisorRatio_prime_mem_rat_iff`,
  `Papers.arxiv_2406_03497.divisorRatio_prime_mem_rat_iff_rpow`,
  `Papers.arxiv_2406_03497.divisorRatio_prime_not_mem_rat`,
  `Papers.arxiv_2406_03497.divisorRatio_prime_pow_not_mem_rat_of_linearIndependent`,
  `Papers.arxiv_2406_03497.divisorRatio_prime_pow_half_not_mem_rat`.

## Source correspondence

- `main.tex` (`arXiv:2406.03497`), Section 4 (lines 569–637) and
  Conclusions (lines 729–730):
  - Line 571: rationality $R(f_s) \subseteq \mathbb{Q}$ for $s \in \mathbb{N}$
    (`posDivisorRange_natCast_subset_rat`, `mem_posDivisorRange_natCast_rat`).
  - Lemma 5 (`\label{lm5}`, lines 579–599): $1 + 1 / n^s \notin R(f_s)$ for composite $n$ and
    positive integer $s$ (`one_add_inv_pow_not_mem_posDivisorRange`,
    `divisorRatio_natCast_ne_one_add_inv_pow`).
  - Lines 602–612: sharp non-range construction `nonRangeWitnessRat` and
    `sub_inv_prime_pow_mul_not_mem` replacing Corollary `\label{cor3}`.
  - Theorem 6 (lines 624–636 & 729): density of $\mathbb{Q} \setminus R(f_s)$ in $[1, \infty)$ for
    integer $s \ge 0$ (`rational_complement_dense`, `rational_complement_infinite_btwn`,
    `dense_rational_complement`) and partition of $\mathbb{Q} \cap [1, \infty)$ at $s = 1$
    (`rat_Ici_one_partition`).
  - Line 627 context: irrationality of $f_s(p)$ and $f_s(p^k)$ when $p^{ks} \notin \mathbb{Q}$
    (`divisorRatio_prime_not_mem_rat`,
    `divisorRatio_prime_pow_not_mem_rat_of_linearIndependent`,
    `divisorRatio_prime_pow_half_not_mem_rat`).

## Formalization Notes

- Corollary `\label{cor3}` (lines 602–612) claims $(1 + 1 / n^s) f_s(N) \notin R(f_s)$ whenever
  $n$ is composite and coprime to $N$, which fails e.g. at $s = 1$, $N = 3$, $n = 8$ where
  $(1 + 1 / 8) f_1(3) = 3 / 2 = f_1(2) \in R(f_1)$. We replace it with the unconditionally valid
  witness $f_s(N) - 1 / (P^s N^{s+1}) \notin R(f_s)$ for prime $P > N$ (`nonRangeWitnessRat`,
  `sub_inv_prime_pow_mul_not_mem`).
- Theorem 6 (lines 624–636) states $s \ge 0$ in its header and claims on line 627 that $R(f_s)$ is
  irrational for fractional $s$, whereas $f_s(2) = 1 + 2^{-s} \in \mathbb{Q}$ whenever
  $2^s \in \mathbb{Q}$ (e.g. $2^s = 3$). Per lines 576 and 729 of the paper, Theorem 6 is
  formalized for integer $s \ge 0$ (`s : ℕ`). See `Papers/arxiv_2406_03497/Errata.lean` and
  `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2406_03497

section RationalityAndObstructions

/-- For every natural exponent $s \in \mathbb{N}$ and real $x \in R(f_s)$, there exists a rational
number $q \in \mathbb{Q}$ whose real cast equals $x$. -/
theorem mem_posDivisorRange_natCast_rat {s : ℕ} {x : ℝ}
    (hx : x ∈ posDivisorRange (s : ℝ)) : ∃ q : ℚ, (q : ℝ) = x := by
  rcases mem_posDivisorRange.mp hx with ⟨n, _, rfl⟩
  exact ⟨divisorRatioRat s n, cast_divisorRatioRat s n⟩

/-- For every natural exponent $s \in \mathbb{N}$, the range $R(f_s)$ is contained in the image of
$\mathbb{Q}$ in $\mathbb{R}$. -/
theorem posDivisorRange_natCast_subset_rat (s : ℕ) :
    posDivisorRange (s : ℝ) ⊆ Set.range ((↑) : ℚ → ℝ) :=
  fun _ hx ↦ mem_posDivisorRange_natCast_rat hx

/-- For every positive natural exponent $s > 0$, composite natural number $n > 1$, and natural
number $m$, $f_s(m) \neq 1 + 1 / n^s$. -/
theorem divisorRatio_natCast_ne_one_add_inv_pow {s : ℕ} (hs : 0 < s) {n : ℕ}
    (hn1 : 1 < n) (hn2 : ¬ n.Prime) (m : ℕ) :
    divisorRatio (s : ℝ) m ≠ 1 + 1 / (n : ℝ) ^ s := by
  intro hm_eq
  have hm_eq_real : divisorRatio (s : ℝ) m = 1 + 1 / (n : ℝ) ^ s := hm_eq
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · rw [divisorRatio_zero] at hm_eq
    have hpos : (0 : ℝ) < 1 + 1 / (n : ℝ) ^ s := by positivity
    linarith
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm_pos) with rfl | hm_gt
  · rw [divisorRatio_one] at hm_eq
    have hpos : (0 : ℝ) < 1 / (n : ℝ) ^ s := by positivity
    linarith
  by_cases hm_prime : m.Prime
  · rw [divisorRatio_prime_eq_one_add_div hm_prime, Real.rpow_natCast] at hm_eq
    have hinv : 1 / (m : ℝ) ^ s = 1 / (n : ℝ) ^ s := add_left_cancel hm_eq
    have hpow : (m : ℝ) ^ s = (n : ℝ) ^ s := by simpa using congrArg Inv.inv hinv
    have hpow_nat : m ^ s = n ^ s := by exact_mod_cast hpow
    have hmn : m = n := Nat.pow_left_injective hs.ne' hpow_nat
    exact hn2 (hmn ▸ hm_prime)
  have hm_pow_ne : ((m ^ s : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero s hm_pos.ne')
  have hn_pow_ne : ((n ^ s : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero s (by omega))
  have h_lhs : divisorRatio (s : ℝ) m =
      ((ArithmeticFunction.sigma s m : ℕ) : ℝ) / ((m ^ s : ℕ) : ℝ) := by
    rw [divisorRatio_def, sigmaReal_natCast, Real.rpow_natCast, Nat.cast_pow]
  have h_rhs : (1 : ℝ) + 1 / (n : ℝ) ^ s =
      ((n ^ s + 1 : ℕ) : ℝ) / ((n ^ s : ℕ) : ℝ) := by
    push_cast
    field_simp
  rw [h_lhs, h_rhs, div_eq_div_iff hm_pow_ne hn_pow_ne] at hm_eq
  have h_nat : n ^ s * ArithmeticFunction.sigma s m = (n ^ s + 1) * m ^ s := by
    have h_nat' : ArithmeticFunction.sigma s m * n ^ s = (n ^ s + 1) * m ^ s := by
      exact_mod_cast hm_eq
    linarith
  have hcop : Nat.Coprime (n ^ s) (n ^ s + 1) :=
    (Nat.coprime_self_add_right).mpr (Nat.coprime_one_right (n ^ s))
  have hdvd_pow : n ^ s ∣ m ^ s :=
    hcop.dvd_of_dvd_mul_left ⟨ArithmeticFunction.sigma s m, h_nat.symm⟩
  have hdvd : n ∣ m := (Nat.pow_dvd_pow_iff hs.ne').mp hdvd_pow
  have hratio_le : divisorRatio (s : ℝ) n ≤ divisorRatio (s : ℝ) m := by
    rcases eq_or_lt_of_le (Nat.le_of_dvd hm_pos hdvd) with rfl | hlt
    · exact le_rfl
    · exact (divisorRatio_dvd_lt (by omega) hdvd hlt).le
  obtain ⟨d, hd_dvd, hd1, hdn⟩ := Nat.exists_dvd_of_not_prime2 hn1 hn2
  have hsub : ({1, d, n} : Finset ℕ) ⊆ n.divisors := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl
    · exact Nat.one_mem_divisors.mpr (by omega)
    · exact Nat.mem_divisors.mpr ⟨hd_dvd, by omega⟩
    · exact Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩
  have hsum_le : ∑ k ∈ ({1, d, n} : Finset ℕ), 1 / (k : ℝ) ^ s ≤ divisorRatio (s : ℝ) n := by
    rw [divisorRatio_eq_sum_one_div_rpow (by omega)]
    simp_rw [Real.rpow_natCast]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦ by positivity
  have h1d : (1 : ℕ) ≠ d := by omega
  have h1n : (1 : ℕ) ≠ n := by omega
  have hdn' : d ≠ n := by omega
  have hsum_eq : ∑ k ∈ ({1, d, n} : Finset ℕ), 1 / (k : ℝ) ^ s =
      1 + 1 / (d : ℝ) ^ s + 1 / (n : ℝ) ^ s := by
    rw [Finset.sum_insert (by simp [h1d, h1n]), Finset.sum_insert (by simp [hdn']),
      Finset.sum_singleton]
    simp only [Nat.cast_one, one_pow, div_one]
    ring
  have hd_pos : (0 : ℝ) < 1 / (d : ℝ) ^ s := by positivity
  linarith

/-- For every positive natural exponent $s > 0$ and composite natural number $n > 1$,
$1 + 1 / n^s$ does not belong to $R(f_s)$. -/
theorem one_add_inv_pow_not_mem_posDivisorRange {s : ℕ} (hs : 0 < s) {n : ℕ}
    (hn1 : 1 < n) (hn2 : ¬ n.Prime) :
    1 + 1 / ((n : ℝ) ^ s) ∉ posDivisorRange (s : ℝ) := by
  rintro ⟨m, _, hm⟩
  exact divisorRatio_natCast_ne_one_add_inv_pow hs hn1 hn2 m hm

/-- Rational witness $f_s(N) - \frac{1}{P^s N^{s+1}} \in \mathbb{Q}$ lying strictly below
$f_s(N)$ and outside $R(f_s)$ when $s > 0$, $N > 0$, and $P > N$ is prime. -/
def nonRangeWitnessRat (s N P : ℕ) : ℚ :=
  divisorRatioRat s N - 1 / ((P ^ s * N ^ (s + 1) : ℕ) : ℚ)

/-- Definitional unfolding of `nonRangeWitnessRat`. -/
theorem nonRangeWitnessRat_def (s N P : ℕ) :
    nonRangeWitnessRat s N P = divisorRatioRat s N - 1 / ((P ^ s * N ^ (s + 1) : ℕ) : ℚ) :=
  rfl

/-- Real cast of `nonRangeWitnessRat s N P`. -/
theorem cast_nonRangeWitnessRat (s N P : ℕ) :
    ((nonRangeWitnessRat s N P : ℚ) : ℝ) =
      divisorRatio (s : ℝ) N - 1 / ((P : ℝ) ^ s * (N : ℝ) ^ (s + 1)) := by
  rw [nonRangeWitnessRat_def]
  push_cast
  rw [cast_divisorRatioRat]

/-- For positive $N$ and $P$, `nonRangeWitnessRat s N P` is strictly less than $f_s(N)$. -/
theorem cast_nonRangeWitnessRat_lt (s : ℕ) {N P : ℕ} (hN : 0 < N) (hP : 0 < P) :
    ((nonRangeWitnessRat s N P : ℚ) : ℝ) < divisorRatio (s : ℝ) N := by
  rw [cast_nonRangeWitnessRat]
  exact sub_lt_self _ (by positivity)

/-- For $s > 0$, $N > 0$, and prime $P > N$, $f_s(N) - \frac{1}{P^s N^{s+1}}$ does not belong to
$R(f_s)$. -/
theorem sub_inv_prime_pow_mul_not_mem {s : ℕ} (hs : 0 < s) {N : ℕ} (hN : 0 < N)
    {P : ℕ} (hP : P.Prime) (hNP : N < P) :
    divisorRatio (s : ℝ) N - 1 / ((P : ℝ) ^ s * (N : ℝ) ^ (s + 1)) ∉
      posDivisorRange (s : ℝ) := by
  rintro ⟨m, hm_pos, hm_eq⟩
  have hm_eq_real : divisorRatio (s : ℝ) m =
      divisorRatio (s : ℝ) N - 1 / ((P : ℝ) ^ s * (N : ℝ) ^ (s + 1)) := hm_eq
  let σ : ℕ := ArithmeticFunction.sigma s N
  have hσ_pos : 1 ≤ σ := by
    dsimp [σ]
    rw [ArithmeticFunction.sigma_apply]
    simpa using Finset.single_le_sum (f := fun d ↦ d ^ s) (fun _ _ ↦ Nat.zero_le _)
      (Nat.one_mem_divisors.mpr hN.ne')
  have hPs_ge : 2 ≤ P ^ s := calc
    2 ≤ P := hP.two_le
    _ = P ^ 1 := (pow_one P).symm
    _ ≤ P ^ s := Nat.pow_le_pow_right hP.pos hs
  have hN_ge : 1 ≤ N := hN
  have hprod_ge : 2 ≤ P ^ s * N * σ := calc
    2 ≤ P ^ s := hPs_ge
    _ = P ^ s * 1 * 1 := by ring
    _ ≤ P ^ s * N * σ := by gcongr
  let A : ℕ := P ^ s * N * σ - 1
  have hA1 : A + 1 = P ^ s * N * σ := Nat.sub_add_cancel (by omega)
  have hA_cast : ((A : ℕ) : ℝ) = (P : ℝ) ^ s * (N : ℝ) * (σ : ℝ) - 1 := by
    dsimp [A]
    rw [Nat.cast_sub (by omega)]
    push_cast
    rfl
  have hden_ne : ((P ^ s * N ^ (s + 1) : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (mul_ne_zero (pow_ne_zero s hP.ne_zero) (pow_ne_zero (s + 1) hN.ne'))
  have hNs_ne : (N : ℝ) ^ s ≠ 0 := pow_ne_zero s (Nat.cast_ne_zero.mpr hN.ne')
  have hPs_ne : (P : ℝ) ^ s ≠ 0 := pow_ne_zero s (Nat.cast_ne_zero.mpr hP.ne_zero)
  have hm_pow_ne : ((m ^ s : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero s hm_pos.ne')
  have h_lhs : divisorRatio (s : ℝ) m =
      ((ArithmeticFunction.sigma s m : ℕ) : ℝ) / ((m ^ s : ℕ) : ℝ) := by
    rw [divisorRatio_def, sigmaReal_natCast, Real.rpow_natCast, Nat.cast_pow]
  have h_rhs : divisorRatio (s : ℝ) N - 1 / ((P : ℝ) ^ s * (N : ℝ) ^ (s + 1)) =
      ((A : ℕ) : ℝ) / ((P ^ s * N ^ (s + 1) : ℕ) : ℝ) := by
    rw [divisorRatio_def, sigmaReal_natCast, Real.rpow_natCast, hA_cast]
    push_cast
    field_simp
    ring
  rw [h_lhs, h_rhs, div_eq_div_iff hm_pow_ne hden_ne] at hm_eq
  have h_nat : (P ^ s * N ^ (s + 1)) * ArithmeticFunction.sigma s m = A * m ^ s := by
    have h_nat' : ArithmeticFunction.sigma s m * (P ^ s * N ^ (s + 1)) = A * m ^ s := by
      exact_mod_cast hm_eq
    linarith
  have hcopP : Nat.Coprime P A := by
    rw [hP.coprime_iff_not_dvd]
    intro hPA
    have hP_prod : P ∣ P ^ s * N * σ :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self P hs.ne') N) σ
    rw [← hA1] at hP_prod
    exact hP.not_dvd_one ((Nat.dvd_add_right hPA).mp hP_prod)
  have hcopN : Nat.Coprime N A := by
    rw [Nat.Coprime, ← Nat.dvd_one]
    have hg_prod : Nat.gcd N A ∣ P ^ s * N * σ :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Nat.gcd_dvd_left N A) (P ^ s)) σ
    rw [← hA1] at hg_prod
    exact (Nat.dvd_add_right (Nat.gcd_dvd_right N A)).mp hg_prod
  have hcop_all : Nat.Coprime (P ^ s * N ^ (s + 1)) A :=
    (hcopP.pow_left s).mul_left (hcopN.pow_left (s + 1))
  have hdvd_prod : P ^ s * N ^ (s + 1) ∣ m ^ s :=
    hcop_all.dvd_of_dvd_mul_left ⟨ArithmeticFunction.sigma s m, h_nat.symm⟩
  have hPm : P ∣ m :=
    (Nat.pow_dvd_pow_iff hs.ne').mp (dvd_trans (dvd_mul_right (P ^ s) (N ^ (s + 1))) hdvd_prod)
  have hNs_dvd : N ^ s ∣ N ^ (s + 1) := ⟨N, pow_succ N s⟩
  have hNm_dvd : N ∣ m :=
    (Nat.pow_dvd_pow_iff hs.ne').mp
      (dvd_trans hNs_dvd (dvd_trans (dvd_mul_left (N ^ (s + 1)) (P ^ s)) hdvd_prod))
  have hPm_le : P ≤ m := Nat.le_of_dvd hm_pos hPm
  have hNm_lt : N < m := lt_of_lt_of_le hNP hPm_le
  have hratio_lt : divisorRatio (s : ℝ) N < divisorRatio (s : ℝ) m :=
    divisorRatio_dvd_lt hN hNm_dvd hNm_lt
  have hsub_pos : (0 : ℝ) < 1 / ((P : ℝ) ^ s * (N : ℝ) ^ (s + 1)) := by positivity
  linarith

/-- For $s > 0$, $N > 0$, and prime $P > N$, `nonRangeWitnessRat s N P` lies outside $R(f_s)$. -/
theorem nonRangeWitnessRat_not_mem_posDivisorRange {s : ℕ} (hs : 0 < s) {N : ℕ}
    (hN : 0 < N) {P : ℕ} (hP : P.Prime) (hNP : N < P) :
    ((nonRangeWitnessRat s N P : ℚ) : ℝ) ∉ posDivisorRange (s : ℝ) := by
  rw [cast_nonRangeWitnessRat]
  exact sub_inv_prime_pow_mul_not_mem hs hN hP hNP

end RationalityAndObstructions

section RationalComplementDensity

/-- For every integer $s \ge 0$ and every open subinterval $(a, b) \subseteq [1, \infty)$, there
exists a rational $q \in (a, b)$ outside $R(f_s)$. -/
theorem rational_complement_dense (s : ℕ) {a b : ℝ} (ha : 1 ≤ a) (hab : a < b) :
    ∃ q : ℚ, a < (q : ℝ) ∧ (q : ℝ) < b ∧ (q : ℝ) ∉ posDivisorRange (s : ℝ) := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · have ha_pos : 0 < a := zero_lt_one.trans_le ha
    obtain ⟨q₁, hq₁a, hq₁b⟩ := exists_rat_btwn hab
    have hq₁_pos : (0 : ℝ) < (q₁ : ℝ) := ha_pos.trans hq₁a
    by_cases hnat : ∃ k : ℕ, (q₁ : ℝ) = (k : ℝ)
    · rcases hnat with ⟨k, hk⟩
      have hkb : (k : ℝ) < b := hk ▸ hq₁b
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.mpr hkb)
      refine ⟨(k : ℚ) + 1 / ((m + 2 : ℕ) : ℚ), ?_, ?_, ?_⟩
      · have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 2) := by positivity
        push_cast
        linarith
      · have hle : (1 : ℝ) / ((m : ℝ) + 2) ≤ 1 / ((m : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by linarith)
        push_cast
        linarith
      · rintro ⟨n, _, hn⟩
        rw [Nat.cast_zero, divisorRatio_zero_eq_card_divisors] at hn
        have hlt1 : (k : ℝ) < ((n.divisors.card : ℕ) : ℝ) := by
          have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 2) := by positivity
          rw [hn]
          push_cast
          linarith
        have hlt2 : ((n.divisors.card : ℕ) : ℝ) < ((k + 1 : ℕ) : ℝ) := by
          have hlt_one : (1 : ℝ) / ((m : ℝ) + 2) < 1 :=
            (div_lt_one (by positivity)).mpr (by linarith)
          rw [hn]
          push_cast
          linarith
        have hk1 : k < n.divisors.card := Nat.cast_lt.mp hlt1
        have hk2 : n.divisors.card < k + 1 := Nat.cast_lt.mp hlt2
        omega
    · refine ⟨q₁, hq₁a, hq₁b, ?_⟩
      rintro ⟨n, _, hn⟩
      rw [Nat.cast_zero, divisorRatio_zero_eq_card_divisors] at hn
      exact hnat ⟨n.divisors.card, hn.symm⟩
  · by_cases hex : ∃ N : ℕ, 0 < N ∧ a < divisorRatio (s : ℝ) N ∧ divisorRatio (s : ℝ) N < b
    · rcases hex with ⟨N, hN, haN, hNb⟩
      have h1_lt_N : 1 < N := by
        by_contra hle
        have hN1 : N = 1 := by omega
        subst hN1
        rw [divisorRatio_one] at haN
        linarith
      have hN_pos : 0 < N := zero_lt_one.trans h1_lt_N
      set δ : ℝ := divisorRatio (s : ℝ) N - a
      have hδ : 0 < δ := sub_pos.mpr haN
      obtain ⟨M, hM⟩ := exists_nat_gt (1 / δ)
      obtain ⟨P, hPM, hP⟩ := Nat.exists_infinite_primes (max N M + 1)
      have hNP : N < P := by omega
      have hMP : M < P := by omega
      have hP_gt : 1 / δ < (P : ℝ) := lt_trans hM (Nat.cast_lt.mpr hMP)
      have hP_le_Ps : (P : ℝ) ≤ (P : ℝ) ^ s :=
        le_self_pow₀ (by exact_mod_cast hP.one_lt.le) hs.ne'
      have h1_le_Ns : (1 : ℝ) ≤ (N : ℝ) ^ (s + 1) :=
        one_le_pow₀ (by exact_mod_cast hN_pos)
      have hP_le_den : (P : ℝ) ≤ (P : ℝ) ^ s * (N : ℝ) ^ (s + 1) := calc
        (P : ℝ) = (P : ℝ) * 1 := (mul_one _).symm
        _ ≤ (P : ℝ) ^ s * (N : ℝ) ^ (s + 1) := by gcongr
      have hden_gt : 1 / δ < (P : ℝ) ^ s * (N : ℝ) ^ (s + 1) := lt_of_lt_of_le hP_gt hP_le_den
      have herr_lt : 1 / ((P : ℝ) ^ s * (N : ℝ) ^ (s + 1)) < δ := by
        simpa [one_div_one_div] using one_div_lt_one_div_of_lt (by positivity) hden_gt
      refine ⟨nonRangeWitnessRat s N P, ?_, ?_,
        nonRangeWitnessRat_not_mem_posDivisorRange hs hN_pos hP hNP⟩
      · rw [cast_nonRangeWitnessRat]
        linarith
      · exact lt_trans (cast_nonRangeWitnessRat_lt s hN_pos hP.pos) hNb
    · obtain ⟨q, hqa, hqb⟩ := exists_rat_btwn hab
      refine ⟨q, hqa, hqb, ?_⟩
      rintro ⟨N, hN, hNq⟩
      exact hex ⟨N, hN, hNq ▸ hqa, hNq ▸ hqb⟩

/-- For every integer $s \ge 0$ and every open subinterval $(a, b) \subseteq [1, \infty)$, there
are infinitely many rationals $q \in (a, b)$ outside $R(f_s)$. -/
theorem rational_complement_infinite_btwn (s : ℕ) {a b : ℝ} (ha : 1 ≤ a) (hab : a < b) :
    Set.Infinite {q : ℚ | a < (q : ℝ) ∧ (q : ℝ) < b ∧ (q : ℝ) ∉ posDivisorRange (s : ℝ)} := by
  by_contra hfin
  rw [Set.not_infinite] at hfin
  set S : Set ℚ := {q : ℚ | a < (q : ℝ) ∧ (q : ℝ) < b ∧ (q : ℝ) ∉ posDivisorRange (s : ℝ)}
  obtain ⟨q₀, hq₀⟩ := rational_complement_dense s ha hab
  have hne : hfin.toFinset.Nonempty := ⟨q₀, hfin.mem_toFinset.mpr hq₀⟩
  set q_min : ℚ := hfin.toFinset.min' hne
  have hq_min_mem : q_min ∈ S := hfin.mem_toFinset.mp (Finset.min'_mem hfin.toFinset hne)
  obtain ⟨q₁, hq₁a, hq₁min, hq₁_not⟩ := rational_complement_dense s ha hq_min_mem.1
  have hq₁_mem : q₁ ∈ S := ⟨hq₁a, lt_trans hq₁min hq_min_mem.2.1, hq₁_not⟩
  have hle : q_min ≤ q₁ := Finset.min'_le hfin.toFinset q₁ (hfin.mem_toFinset.mpr hq₁_mem)
  exact not_lt_of_ge (Rat.cast_le.mpr hle) hq₁min

private lemma one_add_sum_one_div_le_prod_primes (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    1 + ∑ p ∈ S, (1 : ℝ) / (p : ℝ) ≤ ∏ p ∈ S, (1 + 1 / ((p : ℝ) - 1)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p T hpT ih =>
    have hp : p.Prime := hS p (Finset.mem_insert_self p T)
    have hT : ∀ q ∈ T, q.Prime := fun q hq ↦ hS q (Finset.mem_insert_of_mem hq)
    have ih' := ih hT
    have hp_gt : (1 : ℝ) < (p : ℝ) := Nat.one_lt_cast.mpr hp.one_lt
    have hsum_nonneg : 0 ≤ ∑ q ∈ T, (1 : ℝ) / (q : ℝ) :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    have hinv_le : (1 : ℝ) / (p : ℝ) ≤ 1 / ((p : ℝ) - 1) :=
      one_div_le_one_div_of_le (by linarith) (by linarith)
    have hmul_nonneg : 0 ≤ (∑ q ∈ T, (1 : ℝ) / (q : ℝ)) * (1 / ((p : ℝ) - 1)) := by positivity
    rw [Finset.sum_insert hpT, Finset.prod_insert hpT]
    calc
      1 + ((1 : ℝ) / (p : ℝ) + ∑ q ∈ T, (1 : ℝ) / (q : ℝ))
        ≤ (1 + ∑ q ∈ T, (1 : ℝ) / (q : ℝ)) + 1 / ((p : ℝ) - 1) +
            (∑ q ∈ T, (1 : ℝ) / (q : ℝ)) * (1 / ((p : ℝ) - 1)) := by linarith
      _ = (1 + ∑ q ∈ T, (1 : ℝ) / (q : ℝ)) * (1 + 1 / ((p : ℝ) - 1)) := by ring
      _ ≤ (∏ q ∈ T, (1 + 1 / ((q : ℝ) - 1))) * (1 + 1 / ((p : ℝ) - 1)) := by
          gcongr
      _ = (1 + 1 / ((p : ℝ) - 1)) * ∏ q ∈ T, (1 + 1 / ((q : ℝ) - 1)) := mul_comm _ _

private lemma tendsto_finset_prod_atTop {ι : Type*} (S : Finset ι) (f : ι → ℕ → ℝ) (g : ι → ℝ)
    (hf : ∀ i ∈ S, Filter.Tendsto (f i) Filter.atTop (nhds (g i))) :
    Filter.Tendsto (fun k ↦ ∏ i ∈ S, f i k) Filter.atTop (nhds (∏ i ∈ S, g i)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i T hiT ih =>
    simp only [Finset.prod_insert hiT]
    exact (hf i (Finset.mem_insert_self i T)).mul
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Every open subinterval $(a, b) \subseteq [1, \infty)$ contains $f_1(n)$ for some positive
natural number $n$. -/
theorem posDivisorRange_one_dense_btwn {a b : ℝ} (ha : 1 ≤ a) (hab : a < b) :
    ∃ n : ℕ, 0 < n ∧ a < divisorRatio 1 n ∧ divisorRatio 1 n < b := by
  let c : ℝ := (a + b) / 2
  let δ : ℝ := (b - a) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hac : a < c := by dsimp [c]; linarith
  have hcb : c < b := by dsimp [c]; linarith
  have hc_pos : 0 < c := by dsimp [c]; linarith
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * c / δ + 1)
  let T : ℕ → Finset ℕ := fun N ↦ (Finset.range N).filter (fun p ↦ M < p ∧ p.Prime)
  let Q : Finset ℕ → ℝ := fun S ↦ ∏ p ∈ S, (1 + 1 / ((p : ℝ) - 1))
  have hT_prime : ∀ N p, p ∈ T N → p.Prime := fun N p hp ↦ (Finset.mem_filter.mp hp).2.2
  have hnot_all_le : ¬ ∀ N : ℕ, Q (T N) ≤ a := by
    intro hle
    have hsum_le : ∀ N : ℕ,
        ∑ i ∈ Finset.range N, Set.indicator {p : ℕ | p.Prime} (fun n : ℕ ↦ (1 : ℝ) / n) i ≤
          (∑ i ∈ Finset.range (M + 1), (1 : ℝ) / i) + a := by
      intro N
      have h_ind_eq :
          ∑ i ∈ Finset.range N, Set.indicator {p : ℕ | p.Prime} (fun n : ℕ ↦ (1 : ℝ) / n) i =
            ∑ i ∈ (Finset.range N).filter Nat.Prime, (1 : ℝ) / i := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hi : i.Prime
        · simp [hi]
        · simp [hi]
      have hsplit :
          ∑ i ∈ (Finset.range N).filter Nat.Prime, (1 : ℝ) / i =
            ∑ i ∈ ((Finset.range N).filter Nat.Prime).filter (· ≤ M), (1 : ℝ) / i +
            ∑ i ∈ ((Finset.range N).filter Nat.Prime).filter (fun p ↦ ¬ p ≤ M), (1 : ℝ) / i :=
        (Finset.sum_filter_add_sum_filter_not ((Finset.range N).filter Nat.Prime)
          (· ≤ M) (fun i ↦ (1 : ℝ) / i)).symm
      have hlow_sub :
          ((Finset.range N).filter Nat.Prime).filter (· ≤ M) ⊆ Finset.range (M + 1) := by
        intro p hp
        rw [Finset.mem_filter] at hp
        exact Finset.mem_range.mpr (by omega)
      have hlow_le :
          ∑ i ∈ ((Finset.range N).filter Nat.Prime).filter (· ≤ M), (1 : ℝ) / i ≤
            ∑ i ∈ Finset.range (M + 1), (1 : ℝ) / i :=
        Finset.sum_le_sum_of_subset_of_nonneg hlow_sub fun _ _ _ ↦ by positivity
      have hhigh_eq : ((Finset.range N).filter Nat.Prime).filter (fun p ↦ ¬ p ≤ M) = T N := by
        ext p
        simp only [T, Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro ⟨⟨hp1, hp2⟩, hp3⟩
          exact ⟨hp1, by omega, hp2⟩
        · rintro ⟨hp1, hp2, hp3⟩
          exact ⟨⟨hp1, hp3⟩, by omega⟩
      have hTN_le : ∑ p ∈ T N, (1 : ℝ) / (p : ℝ) ≤ a := by
        have h1 := one_add_sum_one_div_le_prod_primes (T N) (hT_prime N)
        have h2 := hle N
        linarith
      rw [h_ind_eq, hsplit, hhigh_eq]
      linarith
    exact not_summable_one_div_on_primes
      (summable_of_sum_range_le
        (fun n ↦ by by_cases hn : n.Prime <;> simp [hn]) hsum_le)
  have hex_Q : ∃ N : ℕ, a < Q (T N) ∧ Q (T N) < b := by
    by_contra hno
    apply hnot_all_le
    intro N
    induction N with
    | zero =>
      have hT0 : T 0 = ∅ := by simp [T]
      simpa [Q, hT0] using ha
    | succ N ih =>
      by_cases hN : M < N ∧ N.Prime
      · have hTN_succ : T (N + 1) = insert N (T N) := by
          ext p
          simp only [T, Finset.mem_insert, Finset.mem_filter, Finset.mem_range]
          constructor
          · rintro ⟨hp1, hp2, hp3⟩
            rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hp1) with rfl | hlt
            · exact Or.inl rfl
            · exact Or.inr ⟨hlt, hp2, hp3⟩
          · rintro (rfl | ⟨hlt, hp2, hp3⟩)
            · exact ⟨Nat.lt_succ_self _, hN.1, hN.2⟩
            · exact ⟨Nat.lt_succ_of_lt hlt, hp2, hp3⟩
        have hN_not_mem : N ∉ T N := by
          simp [T]
        have hQ_eq : Q (T (N + 1)) = Q (T N) * (1 + 1 / ((N : ℝ) - 1)) := by
          dsimp only [Q]
          rw [hTN_succ, Finset.prod_insert hN_not_mem, mul_comm]
        have hN_gt : 2 * c / δ < (N : ℝ) - 1 := by
          have hMN : (M : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hN.1
          linarith
        have hN_sub_pos : 0 < (N : ℝ) - 1 := lt_trans (by positivity) hN_gt
        have hinv_lt : 1 / ((N : ℝ) - 1) < δ / (2 * c) := by
          have h1 : 1 / ((N : ℝ) - 1) < 1 / (2 * c / δ) :=
            one_div_lt_one_div_of_lt (by positivity) hN_gt
          simpa [one_div_div] using h1
        have hQ_nonneg : 0 ≤ Q (T N) :=
          Finset.prod_nonneg fun p hp ↦ by
            have hp_gt : (1 : ℝ) < (p : ℝ) := Nat.one_lt_cast.mpr (hT_prime N p hp).one_lt
            positivity
        have hQ_lt_b : Q (T (N + 1)) < b := by
          have hmul_lt : Q (T N) * (1 / ((N : ℝ) - 1)) < c * (δ / (2 * c)) := by
            rcases eq_or_lt_of_le hQ_nonneg with h0 | hpos
            · rw [← h0, zero_mul]
              positivity
            · exact mul_lt_mul' (ih.trans hac.le) hinv_lt (one_div_pos.mpr hN_sub_pos).le hc_pos
          have hcancel : c * (δ / (2 * c)) = δ / 2 := by
            field_simp
          have hQ_add : Q (T (N + 1)) = Q (T N) + Q (T N) * (1 / ((N : ℝ) - 1)) := by
            rw [hQ_eq]
            ring
          dsimp [c, δ] at hcancel hmul_lt ⊢
          linarith
        by_contra hgt
        exact hno ⟨N + 1, lt_of_not_ge hgt, hQ_lt_b⟩
      · have hTN_succ : T (N + 1) = T N := by
          ext p
          simp only [T, Finset.mem_filter, Finset.mem_range]
          constructor
          · rintro ⟨hp1, hp2, hp3⟩
            refine ⟨?_, hp2, hp3⟩
            by_contra hge
            have hpN : p = N := by omega
            subst hpN
            exact hN ⟨hp2, hp3⟩
          · rintro ⟨hp1, hp2, hp3⟩
            exact ⟨Nat.lt_succ_of_lt hp1, hp2, hp3⟩
        rw [hTN_succ]
        exact ih
  obtain ⟨N, haQ, hQb⟩ := hex_Q
  set S : Finset ℕ := T N
  have htend_each : ∀ p ∈ S,
      Filter.Tendsto (fun k : ℕ ↦ divisorRatio 1 (p ^ k)) Filter.atTop
        (nhds (1 + 1 / ((p : ℝ) - 1))) := by
    intro p hp
    have hp_prime : p.Prime := hT_prime N p hp
    have hp_gt : (1 : ℝ) < (p : ℝ) := Nat.one_lt_cast.mpr hp_prime.one_lt
    have hp_pos : (0 : ℝ) < (p : ℝ) := zero_lt_one.trans hp_gt
    have hp_sub_ne : (p : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr hp_gt.ne'
    have hinv_nonneg : 0 ≤ (p : ℝ)⁻¹ := inv_nonneg.mpr hp_pos.le
    have hinv_lt_one : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp_gt
    have htend_pow : Filter.Tendsto (fun k : ℕ ↦ ((p : ℝ)⁻¹) ^ k) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hinv_nonneg hinv_lt_one
    have htend_sub : Filter.Tendsto
        (fun k : ℕ ↦ 1 + 1 / ((p : ℝ) - 1) - ((p : ℝ)⁻¹) ^ k / ((p : ℝ) - 1))
        Filter.atTop (nhds (1 + 1 / ((p : ℝ) - 1) - 0 / ((p : ℝ) - 1))) :=
      tendsto_const_nhds.sub (htend_pow.div_const ((p : ℝ) - 1))
    rw [zero_div, sub_zero] at htend_sub
    refine htend_sub.congr fun k ↦ ?_
    rw [divisorRatio_prime_pow_eq_sub one_pos hp_prime k, Real.rpow_one, mul_one,
      Real.rpow_neg hp_pos.le, Real.rpow_natCast, inv_pow]
    field_simp
    ring
  have htend_prod :
      Filter.Tendsto (fun k : ℕ ↦ divisorRatio 1 (∏ p ∈ S, p ^ k)) Filter.atTop (nhds (Q S)) := by
    have htend' :
        Filter.Tendsto (fun k : ℕ ↦ ∏ p ∈ S, divisorRatio 1 (p ^ k)) Filter.atTop (nhds (Q S)) :=
      tendsto_finset_prod_atTop S (fun p k ↦ divisorRatio 1 (p ^ k))
        (fun p ↦ 1 + 1 / ((p : ℝ) - 1)) htend_each
    refine htend'.congr fun k ↦ ?_
    exact (divisorRatio_prod_prime_pow (hT_prime N) (fun _ ↦ k)).symm
  obtain ⟨k, hka, hkb⟩ := (htend_prod.eventually (isOpen_Ioo.mem_nhds ⟨haQ, hQb⟩)).exists
  refine ⟨∏ p ∈ S, p ^ k, ?_, hka, hkb⟩
  exact Finset.prod_pos fun p hp ↦ pow_pos (hT_prime N p hp).pos k

/-- Every open subinterval $(a, b) \subseteq [1, \infty)$ contains a rational number in $R(f_1)$. -/
theorem posDivisorRange_one_rat_dense_btwn {a b : ℝ} (ha : 1 ≤ a) (hab : a < b) :
    ∃ q : ℚ, a < (q : ℝ) ∧ (q : ℝ) < b ∧ (q : ℝ) ∈ posDivisorRange 1 := by
  obtain ⟨n, hn, han, hnb⟩ := posDivisorRange_one_dense_btwn ha hab
  refine ⟨divisorRatioRat 1 n, ?_, ?_, ?_⟩
  · simpa [cast_divisorRatioRat] using han
  · simpa [cast_divisorRatioRat] using hnb
  · rw [cast_divisorRatioRat]
    exact ⟨n, hn, by simp⟩

/-- For every integer $s \ge 0$, $[1, \infty)$ is contained in the closure of
$\mathbb{Q} \cap [1, \infty) \setminus R(f_s)$. -/
theorem Ici_one_subset_closure_rational_complement (s : ℕ) :
    Set.Ici (1 : ℝ) ⊆
      closure (((↑) : ℚ → ℝ) '' {q : ℚ | 1 ≤ (q : ℝ) ∧ (q : ℝ) ∉ posDivisorRange (s : ℝ)}) := by
  intro y hy
  have hy1 : 1 ≤ y := hy
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨q, hyq, hqε, hq_not⟩ := rational_complement_dense s hy1 (lt_add_of_pos_right y hε)
  refine ⟨(q : ℝ), ⟨q, ⟨by linarith, hq_not⟩, rfl⟩, ?_⟩
  rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hyq), neg_sub]
  linarith

/-- For every integer $s \ge 0$, $\mathbb{Q} \cap [1, \infty) \setminus R(f_s)$ is dense in
$[1, \infty)$. -/
theorem dense_rational_complement (s : ℕ) :
    Dense ((Subtype.val : Set.Ici (1 : ℝ) → ℝ) ⁻¹'
      (((↑) : ℚ → ℝ) '' {q : ℚ | 1 ≤ (q : ℝ) ∧ (q : ℝ) ∉ posDivisorRange (s : ℝ)})) := by
  rw [Metric.dense_iff]
  intro u r hr
  have hu1 : 1 ≤ (u : ℝ) := u.prop
  obtain ⟨q, huq, hqr, hq_not⟩ :=
    rational_complement_dense s hu1 (lt_add_of_pos_right (u : ℝ) hr)
  have hq1 : 1 ≤ (q : ℝ) := hu1.trans huq.le
  refine ⟨⟨(q : ℝ), hq1⟩, ?_, ⟨q, ⟨hq1, hq_not⟩, rfl⟩⟩
  change dist (q : ℝ) (u : ℝ) < r
  rw [Real.dist_eq, abs_of_pos (sub_pos.mpr huq)]
  linarith

/-- $[1, \infty)$ is contained in the closure of $R(f_1)$. -/
theorem Ici_one_subset_closure_posDivisorRange_one :
    Set.Ici (1 : ℝ) ⊆ closure (posDivisorRange 1) := by
  intro y hy
  have hy1 : 1 ≤ y := hy
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨n, hn, hyn, hnε⟩ := posDivisorRange_one_dense_btwn hy1 (lt_add_of_pos_right y hε)
  refine ⟨divisorRatio 1 n, ⟨n, hn, rfl⟩, ?_⟩
  rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hyn), neg_sub]
  linarith

/-- At $s = 1$, the sets $\{q \in \mathbb{Q} : 1 \le q,\, q \in R(f_1)\}$ and
$\{q \in \mathbb{Q} : 1 \le q,\, q \notin R(f_1)\}$ form a complementary partition of
$\{q \in \mathbb{Q} : 1 \le q\}$ into two dense subsets of $[1, \infty)$. -/
theorem rat_Ici_one_partition :
    ({q : ℚ | 1 ≤ (q : ℝ) ∧ (q : ℝ) ∈ posDivisorRange 1} ∪
      {q : ℚ | 1 ≤ (q : ℝ) ∧ (q : ℝ) ∉ posDivisorRange 1} =
      {q : ℚ | 1 ≤ (q : ℝ)}) ∧
    Disjoint
      {q : ℚ | 1 ≤ (q : ℝ) ∧ (q : ℝ) ∈ posDivisorRange 1}
      {q : ℚ | 1 ≤ (q : ℝ) ∧ (q : ℝ) ∉ posDivisorRange 1} ∧
    Dense
      ((Subtype.val : Set.Ici (1 : ℝ) → ℝ) ⁻¹'
        (((↑) : ℚ → ℝ) '' {q : ℚ | 1 ≤ (q : ℝ) ∧ (q : ℝ) ∈ posDivisorRange 1})) ∧
    Dense
      ((Subtype.val : Set.Ici (1 : ℝ) → ℝ) ⁻¹'
        (((↑) : ℚ → ℝ) '' {q : ℚ | 1 ≤ (q : ℝ) ∧ (q : ℝ) ∉ posDivisorRange 1})) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext q
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    tauto
  · rw [Set.disjoint_left]
    rintro q ⟨_, hmem⟩ ⟨_, hnot⟩
    exact hnot hmem
  · rw [Metric.dense_iff]
    intro u r hr
    have hu1 : 1 ≤ (u : ℝ) := u.prop
    obtain ⟨q, huq, hqr, hq_mem⟩ :=
      posDivisorRange_one_rat_dense_btwn hu1 (lt_add_of_pos_right (u : ℝ) hr)
    have hq1 : 1 ≤ (q : ℝ) := hu1.trans huq.le
    refine ⟨⟨(q : ℝ), hq1⟩, ?_, ⟨q, ⟨hq1, hq_mem⟩, rfl⟩⟩
    change dist (q : ℝ) (u : ℝ) < r
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr huq)]
    linarith
  · simpa using dense_rational_complement 1

end RationalComplementDensity

section IrrationalityRemark

/-- For any real exponent $s$ and prime $p$, $f_s(p) \in \mathbb{Q}$ if and only if
$p^{-s} \in \mathbb{Q}$. -/
theorem divisorRatio_prime_mem_rat_iff (s : ℝ) {p : ℕ} (hp : p.Prime) :
    divisorRatio s p ∈ Set.range ((↑) : ℚ → ℝ) ↔
      (p : ℝ) ^ (-s) ∈ Set.range ((↑) : ℚ → ℝ) := by
  rw [divisorRatio_prime hp]
  constructor
  · rintro ⟨q, hq⟩
    refine ⟨q - 1, ?_⟩
    push_cast
    linarith
  · rintro ⟨q, hq⟩
    refine ⟨1 + q, ?_⟩
    push_cast
    linarith

/-- For any real exponent $s$ and prime $p$, $f_s(p) \in \mathbb{Q}$ if and only if
$p^s \in \mathbb{Q}$. -/
theorem divisorRatio_prime_mem_rat_iff_rpow (s : ℝ) {p : ℕ} (hp : p.Prime) :
    divisorRatio s p ∈ Set.range ((↑) : ℚ → ℝ) ↔
      (p : ℝ) ^ s ∈ Set.range ((↑) : ℚ → ℝ) := by
  rw [divisorRatio_prime_mem_rat_iff s hp, Real.rpow_neg (Nat.cast_nonneg p) s]
  constructor
  · rintro ⟨q, hq⟩
    refine ⟨q⁻¹, ?_⟩
    rw [Rat.cast_inv, hq, inv_inv]
  · rintro ⟨q, hq⟩
    refine ⟨q⁻¹, ?_⟩
    rw [Rat.cast_inv, hq]

/-- For any real exponent $s$ and prime $p$ with $p^s \notin \mathbb{Q}$, $f_s(p)$ is
irrational. -/
theorem divisorRatio_prime_not_mem_rat (s : ℝ) {p : ℕ} (hp : p.Prime)
    (hnot : (p : ℝ) ^ s ∉ Set.range ((↑) : ℚ → ℝ)) :
    divisorRatio s p ∉ Set.range ((↑) : ℚ → ℝ) :=
  fun hmem ↦ hnot ((divisorRatio_prime_mem_rat_iff_rpow s hp).mp hmem)

/-- For any real exponent $s$, prime $p$, and $k > 0$, if $\{1, p^{-s}, \dots, p^{-ks}\}$ is
$\mathbb{Q}$-linearly independent, then $f_s(p^k) \notin \mathbb{Q}$. -/
theorem divisorRatio_prime_pow_not_mem_rat_of_linearIndependent (s : ℝ) {p : ℕ}
    (hp : p.Prime) {k : ℕ} (hk : 0 < k)
    (hli : LinearIndependent ℚ
      (fun i : Finset.range (k + 1) ↦ (p : ℝ) ^ (-((i : ℕ) : ℝ) * s))) :
    divisorRatio s (p ^ k) ∉ Set.range ((↑) : ℚ → ℝ) := by
  rintro ⟨q, hq⟩
  rw [divisorRatio_prime_pow_eq_geom_sum hp k] at hq
  have hsum :
      ∑ i : Finset.range (k + 1), (1 : ℚ) • (p : ℝ) ^ (-((i : ℕ) : ℝ) * s) =
        q • (p : ℝ) ^ (-(((⟨0, Finset.mem_range.mpr (Nat.succ_pos k)⟩ :
          Finset.range (k + 1)) : ℕ) : ℝ) * s) := by
    simp only [Nat.cast_zero, neg_zero, zero_mul, Real.rpow_zero, Rat.smul_def, mul_one]
    rw [hq, ← Finset.sum_coe_sort (Finset.range (k + 1))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Real.rpow_natCast ((p : ℝ) ^ (-s)) i, ← Real.rpow_mul (Nat.cast_nonneg p),
      Rat.cast_one, one_mul, neg_mul, mul_comm, neg_mul]
  have hsub_sum :
      ∑ i : Finset.range (k + 1),
          (if (i : ℕ) = 0 then (1 : ℚ) - q else 1) • (p : ℝ) ^ (-((i : ℕ) : ℝ) * s) =
        (∑ i : Finset.range (k + 1), (1 : ℚ) • (p : ℝ) ^ (-((i : ℕ) : ℝ) * s)) -
          ∑ i : Finset.range (k + 1),
            (if (i : ℕ) = 0 then q else 0) • (p : ℝ) ^ (-((i : ℕ) : ℝ) * s) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs with hi
    · rw [sub_smul]
    · simp
  have hzero :
      ∑ i : Finset.range (k + 1),
          (if (i : ℕ) = 0 then (1 : ℚ) - q else 1) • (p : ℝ) ^ (-((i : ℕ) : ℝ) * s) = 0 := by
    rw [hsub_sum, hsum, Finset.sum_eq_single ⟨0, Finset.mem_range.mpr (Nat.succ_pos k)⟩]
    · simp
    · intro i _ hi
      have hi0 : (i : ℕ) ≠ 0 := fun h ↦ hi (Subtype.ext h)
      simp [hi0]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))
  have hcoord :=
    (linearIndependent_iff'.mp hli) Finset.univ
      (fun i ↦ if (i : ℕ) = 0 then (1 : ℚ) - q else 1) hzero
      ⟨1, Finset.mem_range.mpr (by omega)⟩ (Finset.mem_univ _)
  simp at hcoord

private lemma divisorRatio_prime_pow_half_decomp {p : ℕ} (hp : p.Prime) :
    ∀ k : ℕ, ∃ a b : ℚ, (k = 0 → b = 0) ∧ (0 < k → 0 < b) ∧
      divisorRatio (1 / 2) (p ^ k) = (a : ℝ) + (b : ℝ) * (p : ℝ) ^ (-(1 / 2 : ℝ)) := by
  intro k
  induction k with
  | zero =>
    refine ⟨1, 0, fun _ ↦ rfl, fun h ↦ False.elim (Nat.not_lt_zero 0 h), ?_⟩
    simp
  | succ k ih =>
    rcases ih with ⟨a, b, hb0, hbpos, heq⟩
    have hsucc : divisorRatio (1 / 2) (p ^ (k + 1)) =
        divisorRatio (1 / 2) (p ^ k) + ((p : ℝ) ^ (-(1 / 2 : ℝ))) ^ (k + 1) := by
      rw [divisorRatio_prime_pow_eq_geom_sum hp (k + 1), Finset.sum_range_succ,
        ← divisorRatio_prime_pow_eq_geom_sum hp k]
    rcases Nat.even_or_odd (k + 1) with ⟨m, hm⟩ | ⟨m, hm⟩
    · have hm_eq : k + 1 = 2 * m := by omega
      have hb_pos' : 0 < b := by
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · omega
        · exact hbpos hk
      refine ⟨a + ((p ^ m : ℕ) : ℚ)⁻¹, b, fun h ↦ False.elim (Nat.succ_ne_zero k h),
        fun _ ↦ hb_pos', ?_⟩
      rw [hsucc, heq, hm_eq]
      have hterm : ((p : ℝ) ^ (-(1 / 2 : ℝ))) ^ (2 * m) = ((((p ^ m : ℕ) : ℚ)⁻¹ : ℚ) : ℝ) := by
        rw [← Real.rpow_natCast ((p : ℝ) ^ (-(1 / 2 : ℝ))) (2 * m),
          ← Real.rpow_mul (Nat.cast_nonneg p)]
        have hexp : -(1 / 2 : ℝ) * ((2 * m : ℕ) : ℝ) = -(m : ℝ) := by
          push_cast
          ring
        rw [hexp, Real.rpow_neg (Nat.cast_nonneg p) m, Real.rpow_natCast, Rat.cast_inv]
        push_cast
        rfl
      rw [hterm]
      push_cast
      ring
    · have hm_eq : k + 1 = 2 * m + 1 := hm
      have hb_nonneg : 0 ≤ b := by
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · rw [hb0 rfl]
        · exact (hbpos hk).le
      have hinv_pos : (0 : ℚ) < ((p ^ m : ℕ) : ℚ)⁻¹ := by
        have hp_pos : 0 < p ^ m := pow_pos hp.pos m
        positivity
      refine ⟨a, b + ((p ^ m : ℕ) : ℚ)⁻¹, fun h ↦ False.elim (Nat.succ_ne_zero k h),
        fun _ ↦ by linarith, ?_⟩
      rw [hsucc, heq, hm_eq]
      have hterm : ((p : ℝ) ^ (-(1 / 2 : ℝ))) ^ (2 * m + 1) =
          ((((p ^ m : ℕ) : ℚ)⁻¹ : ℚ) : ℝ) * (p : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [pow_succ, ← Real.rpow_natCast ((p : ℝ) ^ (-(1 / 2 : ℝ))) (2 * m),
          ← Real.rpow_mul (Nat.cast_nonneg p)]
        have hexp : -(1 / 2 : ℝ) * ((2 * m : ℕ) : ℝ) = -(m : ℝ) := by
          push_cast
          ring
        rw [hexp, Real.rpow_neg (Nat.cast_nonneg p) m, Real.rpow_natCast, Rat.cast_inv]
        push_cast
        rfl
      rw [hterm]
      push_cast
      ring

/-- At $s = 1 / 2$, $f_{1/2}(p^k)$ is irrational for every prime $p$ and $k > 0$. -/
theorem divisorRatio_prime_pow_half_not_mem_rat {p : ℕ} (hp : p.Prime) {k : ℕ} (hk : 0 < k) :
    divisorRatio (1 / 2) (p ^ k) ∉ Set.range ((↑) : ℚ → ℝ) := by
  rintro ⟨q, hq⟩
  obtain ⟨a, b, _, hbpos, heq⟩ := divisorRatio_prime_pow_half_decomp hp k
  have hmul : (b : ℝ) * (p : ℝ) ^ (-(1 / 2 : ℝ)) = ((q - a : ℚ) : ℝ) := by
    push_cast
    linarith
  have hb_ne : (b : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr (hbpos hk).ne'
  have hrpow : (p : ℝ) ^ (-(1 / 2 : ℝ)) = (((q - a) / b : ℚ) : ℝ) := by
    rw [Rat.cast_div]
    exact (eq_div_iff_mul_eq hb_ne).mpr (by rw [mul_comm]; exact hmul)
  have hsqrt : Real.sqrt p = ((b / (q - a) : ℚ) : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    have hneg : (p : ℝ) ^ (1 / 2 : ℝ) = ((p : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ := by
      rw [Real.rpow_neg (Nat.cast_nonneg p), inv_inv]
    rw [hneg, hrpow, ← Rat.cast_inv, inv_div]
  exact hp.irrational_sqrt ⟨b / (q - a), hsqrt.symm⟩

end IrrationalityRemark

end Papers.arxiv_2406_03497
