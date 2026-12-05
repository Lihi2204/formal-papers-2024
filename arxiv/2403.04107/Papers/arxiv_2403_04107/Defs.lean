module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ende Pan, Ce Xu, "General Mneimneh-type
   Binomial Sum involving Harmonic Numbers", arXiv:2403.04107, https://arxiv.org/abs/2403.04107.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.Bisnomial.PolynomialConvention
public import PaperLib.Combinatorics.Enumerative.Stirling
public import PaperLib.NumberTheory.MultipleZeta.MultipleHarmonicUnit
public import PaperLib.NumberTheory.MultipleZeta.SeqHarmonicSum

import PaperLib.Combinatorics.Enumerative.StirlingGenerating
import PaperLib.NumberTheory.MultipleZeta.EulerSum

/-!
# Bell Polynomials, Harmonic Bell Numbers, Multiple Harmonic Sums, and Stirling Preliminaries

Foundational definitions and Section 1 & Section 2.1–2.2 preliminaries for
*General Mneimneh-type Binomial Sum involving Harmonic Numbers* (`arXiv:2403.04107`,
`main.tex`, dated 2024-03-06):

1. Exponential partial and complete Bell polynomials (`partialBellPoly`, `completeBellPoly`),
   bridged to `Combinatorics.expBellPoly` and `expOrdBellPoly`, with generating function,
   recurrence, and degree `0`–`4` formulas.
2. Harmonic Bell numbers (`harmonicBell`) $Y_k(n)$ and explicit forms $Y_1(n)$–$Y_5(n)$.
3. Alternating harmonic numbers (`altHarmonic`) $\bar{H}_k$.
4. Multiple harmonic sums and star sums (`mhs`, `mhss`), Stirling generating functions,
   low-column harmonic evaluations of `Nat.stirlingFirst`, and
   $\zeta_n^\star(\{1\}_m) = \frac{1}{m!} Y_m(n)$, together with convergence of `mhs` to
   classical multiple zeta values (`tendsto_mhs_multipleZeta`).
5. Weighted repeated-unit multiple harmonic star sums (`weightedMhssUnit`)
   $\zeta_n^\star(\{1\}_r; x)$, `x = 1` specialization, and `seqHarmonicStarSum` bridge.

## Main declarations

- `Papers.arxiv_2403_04107.partialBellPoly`, `partialBellPoly_def`,
  `partialBellPoly_rat_eq_expBellPoly`, `partialBellPoly_eq_coeff_pow_powerSeries`,
  `partialBellPoly_succ_succ_rec`.
- `Papers.arxiv_2403_04107.completeBellPoly`, `completeBellPoly_def`,
  `completeBellPoly_eq_factorial_mul_expOrdBellPoly`, `completeBellPoly_zero`,
  `completeBellPoly_succ`, `completeBellPoly_one` – `completeBellPoly_four`.
- `Papers.arxiv_2403_04107.harmonicBell`, `harmonicBell_def`, `harmonicBell_zero`,
  `harmonicBell_zero_right`, `harmonicBell_succ`, `harmonicBell_one` – `harmonicBell_five`.
- `Papers.arxiv_2403_04107.altHarmonic`, `altHarmonic_def`, `altHarmonic_zero`,
  `altHarmonic_succ`, `altHarmonic_eq_sum_Icc`.
- `Papers.arxiv_2403_04107.mhs`, `mhss`, `mhss_eq_unsignedHarmonicStar`,
  `mhs_replicate_one_eq_multipleHarmonicUnit`, `mhs_replicate_one_succ_rec`,
  `mhss_replicate_one_succ_rec`, `tendsto_mhs_multipleZeta`,
  `ascPochhammer_mul_eq_sum_stirlingFirst`, `prod_one_add_div_eq_sum_stirlingFirst`,
  `hasSum_stirlingFirst_log_pow`, `stirlingFirst_eq_factorial_mul_mhs_replicate_one`,
  `stirlingFirst_one_right_eval` – `stirlingFirst_five_right_eval`,
  `mhss_replicate_one_eq_harmonicBell_div_factorial`.
- `Papers.arxiv_2403_04107.weightedMhssUnit`, `weightedMhssUnit_def`,
  `weightedMhssUnit_one_eq_mhss`, `weightedMhssUnit_eq_sum_antitone`,
  `weightedMhssUnit_eq_seqHarmonicStarSum`.

## Source correspondence

Corresponds to `main.tex` (Section 1 and Subsections 2.1–2.2):
- Alternating harmonic numbers (line 261): `altHarmonic`.
- Stirling generating functions (`\label{SN-Dgf}`, lines 287–300):
  `ascPochhammer_mul_eq_sum_stirlingFirst`, `prod_one_add_div_eq_sum_stirlingFirst`,
  `hasSum_stirlingFirst_log_pow` (with ordered partial-sum extension to $[-1, 1)$ in
  `IntegralsAndSums.lean`), `stirlingFirst_one_right_eval` – `stirlingFirst_five_right_eval`.
- Multiple harmonic sums, Stirling bridge, and MZV limit (`\label{equ-Str-mhs-1}`, lines 304–323):
  `mhs`, `mhs_singleton`, `stirlingFirst_eq_factorial_mul_mhs_replicate_one`,
  `tendsto_mhs_multipleZeta`.
- Bell polynomials (lines 327–349): `partialBellPoly`, `completeBellPoly`,
  `partialBellPoly_eq_coeff_pow_powerSeries`, `completeBellPoly_succ`,
  `completeBellPoly_one` – `completeBellPoly_four`.
- Harmonic Bell numbers and MHSS bridge (`\label{equ-Str-mhss-1}`,
  lines 353–374): `harmonicBell`, `mhss`, `harmonicBell_one` – `harmonicBell_five`,
  `mhss_replicate_one_eq_harmonicBell_div_factorial`.
- Weighted repeated-unit MHSS (line 393): `weightedMhssUnit`.

## Formalization Notes

None (the `k = 0` start-index discrepancy for the logarithmic power generating series at
`main.tex:291` is formalized separately in `Errata.lean`; here `hasSum_stirlingFirst_log_pow`
assumes `1 ≤ k` and `|x| < 1`, while `IntegralsAndSums.lean` establishes partial-sum convergence on
the full stated interval `x ∈ Set.Ico (-1 : ℝ) 1`).
-/

public section

namespace Papers.arxiv_2403_04107

open scoped PowerSeries Topology
open PaperLib

/-! ### Exponential Partial and Complete Bell Polynomials -/

section BellPolynomials

section PartialBellPoly

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The exponential partial Bell polynomial $B_{n, k}(x_1, \dots, x_n)$ over a commutative
$\mathbb{Q}$-algebra $R$, defined via `ordBellPoly` by
$B_{n, k}(x) = \frac{n!}{k!} \widehat{B}_{n, k}(x_1 / 1!, x_2 / 2!, \dots)$. -/
def partialBellPoly (n k : ℕ) (x : ℕ → R) : R :=
  algebraMap ℚ R ((n.factorial : ℚ) / (k.factorial : ℚ)) *
    ordBellPoly n k (fun m ↦ x m * algebraMap ℚ R (1 / (m.factorial : ℚ)))

/-- Definitional unfolding of `partialBellPoly`. -/
theorem partialBellPoly_def (n k : ℕ) (x : ℕ → R) :
    partialBellPoly n k x =
      algebraMap ℚ R ((n.factorial : ℚ) / (k.factorial : ℚ)) *
        ordBellPoly n k (fun m ↦ x m * algebraMap ℚ R (1 / (m.factorial : ℚ))) := by
  rfl

/-- Boundary vanishing $B_{n + 1, 0}(x) = 0$. -/
@[simp, grind =]
theorem partialBellPoly_succ_zero (n : ℕ) (x : ℕ → R) :
    partialBellPoly (n + 1) 0 x = 0 := by simp [partialBellPoly_def]

/-- Boundary vanishing $B_{0, k + 1}(x) = 0$. -/
@[simp, grind =]
theorem partialBellPoly_zero_succ (k : ℕ) (x : ℕ → R) :
    partialBellPoly 0 (k + 1) x = 0 := by simp [partialBellPoly_def]

/-- Vanishing above the diagonal: $B_{n, k}(x) = 0$ whenever $n < k$. -/
theorem partialBellPoly_eq_zero_of_lt {n k : ℕ} (h : n < k) (x : ℕ → R) :
    partialBellPoly n k x = 0 := by rw [partialBellPoly_def, ordBellPoly_eq_zero_of_lt h, mul_zero]

/-- Diagonal evaluation $B_{n, n}(x) = x_1^n$. -/
@[simp, grind =]
theorem partialBellPoly_self (n : ℕ) (x : ℕ → R) : partialBellPoly n n x = x 1 ^ n := by
  rw [partialBellPoly_def, div_self (by positivity), map_one, one_mul, ordBellPoly_self]; simp

/-- Base value $B_{0, 0}(x) = 1$. -/
@[grind =]
theorem partialBellPoly_zero_zero (x : ℕ → R) : partialBellPoly 0 0 x = 1 := by simp

/-- First-column evaluation $B_{n, 1}(x) = x_n$ for $n \ge 1$. -/
theorem partialBellPoly_one {n : ℕ} (hn : 1 ≤ n) (x : ℕ → R) :
    partialBellPoly n 1 x = x n := by
  rw [partialBellPoly_def, ordBellPoly_one hn, Nat.factorial_one, Nat.cast_one, div_one,
    mul_left_comm, ← map_mul, mul_one_div_cancel (by positivity), map_one, mul_one]

/-- Support congruence: $B_{n, k}(x)$ depends only on $x_1, \dots, x_n$. -/
theorem partialBellPoly_congr {n k : ℕ} {x y : ℕ → R} (h : ∀ m, 1 ≤ m → m ≤ n → x m = y m) :
    partialBellPoly n k x = partialBellPoly n k y := by
  rw [partialBellPoly_def, partialBellPoly_def]
  congr 1; exact ordBellPoly_congr fun m hm1 hm2 ↦ by rw [h m hm1 hm2]

/-- Ring homomorphisms between commutative $\mathbb{Q}$-algebras preserve `partialBellPoly`. -/
theorem map_partialBellPoly {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S)
    (n k : ℕ) (x : ℕ → R) :
    f (partialBellPoly n k x) = partialBellPoly n k (fun m ↦ f (x m)) := by
  rw [partialBellPoly_def, partialBellPoly_def, map_mul, RingHom.map_rat_algebraMap,
    map_ordBellPoly]
  congr 1; exact ordBellPoly_congr fun m _ _ ↦ by rw [map_mul, RingHom.map_rat_algebraMap]

private theorem coeff_inv_factorial_smul_pow_powerSeries (n k : ℕ) (x : ℕ → R) :
    PowerSeries.coeff n
        (algebraMap ℚ R (1 / (k.factorial : ℚ)) •
          (PowerSeries.mk fun m ↦
            if m = 0 then 0 else x m * algebraMap ℚ R (1 / (m.factorial : ℚ))) ^ k) =
      algebraMap ℚ R (1 / (n.factorial : ℚ)) * partialBellPoly n k x := by
  let f : PowerSeries R :=
    PowerSeries.mk fun m ↦ if m = 0 then 0 else x m * algebraMap ℚ R (1 / (m.factorial : ℚ))
  have hf0 : PowerSeries.constantCoeff f = 0 := by simp [f]
  have hpow : PowerSeries.coeff n (f ^ k) =
      ordBellPoly n k (fun m ↦ x m * algebraMap ℚ R (1 / (m.factorial : ℚ))) := by
    rw [PowerSeries.coeff_pow_of_constantCoeff_eq_zero hf0]
    exact ordBellPoly_congr fun m hm1 _ ↦ by simp [f, show m ≠ 0 by omega]
  rw [PowerSeries.coeff_smul, smul_eq_mul, hpow, partialBellPoly_def, ← mul_assoc, ← map_mul]
  congr 2
  have hn : (n.factorial : ℚ) ≠ 0 := by positivity
  have hk : (k.factorial : ℚ) ≠ 0 := by positivity
  field_simp

/-- Exponential generating-function identity for `partialBellPoly`:
$B_{n, k}(x) = n!\, [t^n]\, \frac{1}{k!} \left(\sum_{m \ge 1} x_m \frac{t^m}{m!}\right)^k$. -/
theorem partialBellPoly_eq_coeff_pow_powerSeries (n k : ℕ) (x : ℕ → R) :
    partialBellPoly n k x =
      (n.factorial : R) *
        PowerSeries.coeff n
          (algebraMap ℚ R (1 / (k.factorial : ℚ)) •
            (PowerSeries.mk fun m ↦
              if m = 0 then 0 else x m * algebraMap ℚ R (1 / (m.factorial : ℚ))) ^ k) := by
  rw [coeff_inv_factorial_smul_pow_powerSeries, ← mul_assoc, ← map_natCast (algebraMap ℚ R),
    ← map_mul, mul_one_div_cancel (by positivity), map_one, one_mul]

private lemma algebraMap_inv_succ_factorial_mul_succ (m : ℕ) :
    algebraMap ℚ R (1 / ((m + 1).factorial : ℚ)) * ((m : R) + 1) =
      algebraMap ℚ R (1 / (m.factorial : ℚ)) := by
  rw [← show ((m + 1 : ℕ) : R) = (m : R) + 1 by push_cast; rfl,
    ← map_natCast (algebraMap ℚ R), ← map_mul]
  congr 1; rw [Nat.factorial_succ]; push_cast
  have hm : (m.factorial : ℚ) ≠ 0 := by positivity
  have hm1 : (m : ℚ) + 1 ≠ 0 := by positivity
  field_simp

/-- Convolution recurrence for `partialBellPoly`:
$B_{n + 1, k + 1}(x) = \sum_{j = 0}^{n} \binom{n}{j} x_{n + 1 - j} B_{j, k}(x)$. -/
theorem partialBellPoly_succ_succ_rec (n k : ℕ) (x : ℕ → R) :
    partialBellPoly (n + 1) (k + 1) x =
      ∑ j ∈ Finset.range (n + 1), (n.choose j : R) * x (n + 1 - j) * partialBellPoly j k x := by
  let f : PowerSeries R :=
    PowerSeries.mk fun m ↦ if m = 0 then 0 else x m * algebraMap ℚ R (1 / (m.factorial : ℚ))
  have hderiv :
      d⁄dX (algebraMap ℚ R (1 / ((k + 1).factorial : ℚ)) • f ^ (k + 1)) =
        (algebraMap ℚ R (1 / (k.factorial : ℚ)) • f ^ k) * d⁄dX f := by
    rw [Derivation.map_smul, PowerSeries.derivative_pow, Nat.add_sub_cancel,
      PowerSeries.smul_eq_C_mul, PowerSeries.smul_eq_C_mul,
      ← map_natCast (PowerSeries.C : R →+* R⟦X⟧)]
    have hcoeff : algebraMap ℚ R (1 / ((k + 1).factorial : ℚ)) * ((k + 1 : ℕ) : R) =
        algebraMap ℚ R (1 / (k.factorial : ℚ)) := by
      simpa [Nat.cast_add, Nat.cast_one] using algebraMap_inv_succ_factorial_mul_succ (R := R) k
    rw [← mul_assoc, ← mul_assoc, ← map_mul (PowerSeries.C : R →+* R⟦X⟧), hcoeff]
  have hcoeff := congrArg (PowerSeries.coeff n) hderiv
  rw [PowerSeries.coeff_derivative, coeff_inv_factorial_smul_pow_powerSeries, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hcoeff
  have hlhs : (n.factorial : R) * (algebraMap ℚ R (1 / ((n + 1).factorial : ℚ)) *
      partialBellPoly (n + 1) (k + 1) x * ((n : R) + 1)) =
      partialBellPoly (n + 1) (k + 1) x := by
    calc (n.factorial : R) * (algebraMap ℚ R (1 / ((n + 1).factorial : ℚ)) *
          partialBellPoly (n + 1) (k + 1) x * ((n : R) + 1))
        = (n.factorial : R) * (algebraMap ℚ R (1 / ((n + 1).factorial : ℚ)) * ((n : R) + 1)) *
            partialBellPoly (n + 1) (k + 1) x := by ring
      _ = partialBellPoly (n + 1) (k + 1) x := by
          rw [algebraMap_inv_succ_factorial_mul_succ, ← map_natCast (algebraMap ℚ R), ← map_mul,
            mul_one_div_cancel (by positivity), map_one, one_mul]
  have hrhs := congrArg ((n.factorial : R) * ·) hcoeff
  rw [hlhs, Finset.mul_sum] at hrhs; rw [hrhs]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hj1 := coeff_inv_factorial_smul_pow_powerSeries j k x
  have hj2 : PowerSeries.coeff (n - j) (d⁄dX f) =
      x (n + 1 - j) * algebraMap ℚ R (1 / ((n - j).factorial : ℚ)) := by
    rw [PowerSeries.coeff_derivative]
    have hne : n - j + 1 ≠ 0 := Nat.succ_ne_zero _
    simp only [f, PowerSeries.coeff_mk, hne, ↓reduceIte]
    rw [show n - j + 1 = n + 1 - j by omega, mul_assoc]
    congr 1; rw [show n + 1 - j = n - j + 1 by omega]
    exact algebraMap_inv_succ_factorial_mul_succ (n - j)
  have hchoose : (n.factorial : R) * algebraMap ℚ R (1 / (j.factorial : ℚ)) *
      algebraMap ℚ R (1 / ((n - j).factorial : ℚ)) = (n.choose j : R) := by
    rw [← map_natCast (algebraMap ℚ R), ← map_mul, ← map_mul]
    have hq : (n.choose j : ℚ) * (j.factorial : ℚ) * ((n - j).factorial : ℚ) =
        (n.factorial : ℚ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjn
    have h1 : (j.factorial : ℚ) ≠ 0 := by positivity
    have h2 : ((n - j).factorial : ℚ) ≠ 0 := by positivity
    have hchq : (n.factorial : ℚ) * (1 / (j.factorial : ℚ)) *
        (1 / ((n - j).factorial : ℚ)) = (n.choose j : ℚ) := by field_simp; linarith
    rw [hchq, map_natCast]
  rw [hj1, hj2, ← hchoose]; ring

end PartialBellPoly

/-- Bridge identifying `partialBellPoly` over `ℚ` with `Combinatorics.expBellPoly`. -/
theorem partialBellPoly_rat_eq_expBellPoly (n k : ℕ) (x : ℕ → ℚ) :
    partialBellPoly n k x = Combinatorics.expBellPoly n k x := by
  rw [partialBellPoly_def, Combinatorics.expBellPoly_def]; simp [div_eq_mul_inv]

section CompleteBellPoly

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The exponential complete Bell polynomial $Y_n(x_1, \dots, x_n) = \sum_{k=0}^n B_{n, k}(x)$
over a commutative $\mathbb{Q}$-algebra $R$. -/
def completeBellPoly (n : ℕ) (x : ℕ → R) : R :=
  ∑ k ∈ Finset.range (n + 1), partialBellPoly n k x

/-- Definitional unfolding of `completeBellPoly`. -/
theorem completeBellPoly_def (n : ℕ) (x : ℕ → R) :
    completeBellPoly n x = ∑ k ∈ Finset.range (n + 1), partialBellPoly n k x := by rfl

/-- Support congruence: $Y_n(x)$ depends only on $x_1, \dots, x_n$. -/
theorem completeBellPoly_congr {n : ℕ} {x y : ℕ → R} (h : ∀ m, 1 ≤ m → m ≤ n → x m = y m) :
    completeBellPoly n x = completeBellPoly n y := by
  rw [completeBellPoly_def, completeBellPoly_def]
  exact Finset.sum_congr rfl fun k _ ↦ partialBellPoly_congr h

/-- Base value $Y_0(x) = 1$. -/
@[simp, grind =]
theorem completeBellPoly_zero (x : ℕ → R) : completeBellPoly 0 x = 1 := by
  simp [completeBellPoly_def]

/-- Recurrence relation for the complete Bell polynomials:
$Y_{n + 1}(x) = \sum_{j = 0}^{n} \binom{n}{j} x_{n + 1 - j} Y_j(x)$. -/
theorem completeBellPoly_succ (n : ℕ) (x : ℕ → R) :
    completeBellPoly (n + 1) x =
      ∑ j ∈ Finset.range (n + 1), (n.choose j : R) * x (n + 1 - j) * completeBellPoly j x := by
  rw [completeBellPoly_def, Finset.sum_range_succ', partialBellPoly_succ_zero, add_zero]
  simp_rw [partialBellPoly_succ_succ_rec]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [← Finset.mul_sum, completeBellPoly_def]; congr 1
  refine (Finset.sum_subset (Finset.range_mono (by omega)) fun k hk hknot ↦ ?_).symm
  rw [Finset.mem_range] at hk hknot; exact partialBellPoly_eq_zero_of_lt (by omega) x

/-- Explicit formula $Y_1(x_1) = x_1$. -/
@[simp, grind =]
theorem completeBellPoly_one (x : ℕ → R) : completeBellPoly 1 x = x 1 := by
  rw [completeBellPoly_succ, Finset.sum_range_one]; simp

/-- Explicit formula $Y_2(x_1, x_2) = x_1^2 + x_2$. -/
theorem completeBellPoly_two (x : ℕ → R) : completeBellPoly 2 x = x 1 ^ 2 + x 2 := by
  rw [completeBellPoly_succ, Finset.sum_range_succ, Finset.sum_range_one, completeBellPoly_zero,
    completeBellPoly_one]
  norm_num [Nat.choose]; ring

/-- Explicit formula $Y_3(x_1, x_2, x_3) = x_1^3 + 3 x_1 x_2 + x_3$. -/
theorem completeBellPoly_three (x : ℕ → R) :
    completeBellPoly 3 x = x 1 ^ 3 + 3 * x 1 * x 2 + x 3 := by
  rw [completeBellPoly_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    completeBellPoly_zero, completeBellPoly_one, completeBellPoly_two]
  norm_num [Nat.choose]; ring

/-- Explicit formula
$Y_4(x_1, x_2, x_3, x_4) = x_1^4 + 6 x_1^2 x_2 + 4 x_1 x_3 + 3 x_2^2 + x_4$. -/
theorem completeBellPoly_four (x : ℕ → R) :
    completeBellPoly 4 x =
      x 1 ^ 4 + 6 * x 1 ^ 2 * x 2 + 4 * x 1 * x 3 + 3 * x 2 ^ 2 + x 4 := by
  rw [completeBellPoly_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one, completeBellPoly_zero, completeBellPoly_one, completeBellPoly_two,
    completeBellPoly_three]
  norm_num [Nat.choose]; ring

end CompleteBellPoly

/-- Bridge over $\mathbb{R}$ relating `completeBellPoly` and `expOrdBellPoly`:
$Y_n(x) = n!\, Q_n(m \mapsto x_m / m!; 1)$. -/
theorem completeBellPoly_eq_factorial_mul_expOrdBellPoly (n : ℕ) (x : ℕ → ℝ) :
    completeBellPoly n x =
      (n.factorial : ℝ) * expOrdBellPoly n (fun m ↦ x m / (m.factorial : ℝ)) 1 := by
  rw [completeBellPoly_def, expOrdBellPoly_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [partialBellPoly_def, one_pow, one_div]
  have hord : ordBellPoly n k (fun m ↦ x m * algebraMap ℚ ℝ (1 / (m.factorial : ℚ))) =
      ordBellPoly n k (fun m ↦ x m / (m.factorial : ℝ)) :=
    ordBellPoly_congr fun m _ _ ↦ by
      simp only [eq_ratCast, Rat.cast_div, Rat.cast_one, Rat.cast_natCast, mul_one_div]
  rw [hord]; simp only [eq_ratCast, Rat.cast_div, Rat.cast_natCast]; ring

end BellPolynomials

/-! ### Harmonic Bell Numbers -/

section HarmonicBell

/-- The harmonic Bell number
$Y_k(n) := Y_k(H_n, 1!\, H_n^{(2)}, 2!\, H_n^{(3)}, \dots, (k - 1)!\, H_n^{(k)})$. -/
noncomputable def harmonicBell (k n : ℕ) : ℝ :=
  completeBellPoly k (fun r ↦ ((r - 1).factorial : ℝ) * Harmonic.genHarmonic n (r : ℝ))

/-- Definitional unfolding of `harmonicBell`. -/
theorem harmonicBell_def (k n : ℕ) :
    harmonicBell k n =
      completeBellPoly k (fun r ↦ ((r - 1).factorial : ℝ) * Harmonic.genHarmonic n (r : ℝ)) := by
  rfl

/-- Base value $Y_0(n) = 1$. -/
@[simp, grind =]
theorem harmonicBell_zero (n : ℕ) : harmonicBell 0 n = 1 := by simp [harmonicBell_def]

/-- For $1 \le k$, $Y_k(0) = 0$. -/
@[simp, grind =]
theorem harmonicBell_zero_right {k : ℕ} (hk : 1 ≤ k) : harmonicBell k 0 = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [harmonicBell_def, completeBellPoly_succ]
  exact Finset.sum_eq_zero fun j _ ↦ by simp

/-- Recurrence relation for the harmonic Bell numbers:
$Y_{k + 1}(n) = \sum_{j = 0}^{k} \binom{k}{j} (k - j)!\, H_n^{(k + 1 - j)} Y_j(n)$. -/
theorem harmonicBell_succ (k n : ℕ) :
    harmonicBell (k + 1) n =
      ∑ j ∈ Finset.range (k + 1),
        (k.choose j : ℝ) *
          (((k - j).factorial : ℝ) * Harmonic.genHarmonic n ((k + 1 - j : ℕ) : ℝ)) *
          harmonicBell j n := by
  rw [harmonicBell_def, completeBellPoly_succ]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [show k + 1 - j - 1 = k - j by omega, ← harmonicBell_def]

/-- Explicit evaluation $Y_1(n) = H_n$. -/
@[simp, grind =]
theorem harmonicBell_one (n : ℕ) : harmonicBell 1 n = (harmonic n : ℝ) := by simp [harmonicBell_def]

/-- Explicit evaluation $Y_2(n) = H_n^2 + H_n^{(2)}$. -/
theorem harmonicBell_two (n : ℕ) :
    harmonicBell 2 n = (harmonic n : ℝ) ^ 2 + Harmonic.genHarmonic n 2 := by
  rw [harmonicBell_def, completeBellPoly_two]; simp

/-- Explicit evaluation $Y_3(n) = H_n^3 + 3 H_n H_n^{(2)} + 2 H_n^{(3)}$. -/
theorem harmonicBell_three (n : ℕ) :
    harmonicBell 3 n =
      (harmonic n : ℝ) ^ 3 + 3 * (harmonic n : ℝ) * Harmonic.genHarmonic n 2 +
        2 * Harmonic.genHarmonic n 3 := by
  rw [harmonicBell_def, completeBellPoly_three]; simp

/-- Explicit evaluation
$Y_4(n) = H_n^4 + 8 H_n H_n^{(3)} + 6 H_n^2 H_n^{(2)} + 3 (H_n^{(2)})^2 + 6 H_n^{(4)}$. -/
theorem harmonicBell_four (n : ℕ) :
    harmonicBell 4 n =
      (harmonic n : ℝ) ^ 4 + 8 * (harmonic n : ℝ) * Harmonic.genHarmonic n 3 +
        6 * (harmonic n : ℝ) ^ 2 * Harmonic.genHarmonic n 2 +
        3 * (Harmonic.genHarmonic n 2) ^ 2 + 6 * Harmonic.genHarmonic n 4 := by
  rw [harmonicBell_def, completeBellPoly_four]; simp; ring

/-- Explicit evaluation
$Y_5(n) = H_n^5 + 10 H_n^3 H_n^{(2)} + 20 H_n^2 H_n^{(3)} + 15 H_n (H_n^{(2)})^2
+ 30 H_n H_n^{(4)} + 20 H_n^{(2)} H_n^{(3)} + 24 H_n^{(5)}$. -/
theorem harmonicBell_five (n : ℕ) :
    harmonicBell 5 n =
      (harmonic n : ℝ) ^ 5 + 10 * (harmonic n : ℝ) ^ 3 * Harmonic.genHarmonic n 2 +
        20 * (harmonic n : ℝ) ^ 2 * Harmonic.genHarmonic n 3 +
        15 * (harmonic n : ℝ) * (Harmonic.genHarmonic n 2) ^ 2 +
        30 * (harmonic n : ℝ) * Harmonic.genHarmonic n 4 +
        20 * Harmonic.genHarmonic n 2 * Harmonic.genHarmonic n 3 +
        24 * Harmonic.genHarmonic n 5 := by
  rw [harmonicBell_succ 4 n, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one, harmonicBell_zero, harmonicBell_one,
    harmonicBell_two, harmonicBell_three, harmonicBell_four]
  norm_num [Nat.choose, Nat.factorial]; ring

/-- Nonnegativity of `harmonicBell k n` for all $k, n \in \mathbb{N}$. -/
theorem harmonicBell_nonneg (k n : ℕ) : 0 ≤ harmonicBell k n := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [harmonicBell_succ]
      refine Finset.sum_nonneg fun j hj ↦ ?_
      have hjk : j < k + 1 := Finset.mem_range.mp hj
      exact mul_nonneg (mul_nonneg (by positivity)
        (mul_nonneg (by positivity) (Harmonic.genHarmonic_nonneg _ _))) (ih j hjk)

end HarmonicBell

/-! ### Alternating Harmonic Numbers -/

section AltHarmonic

/-- The $k$-th alternating harmonic number
$\bar{H}_k := \sum_{j=1}^k \frac{(-1)^{j-1}}{j}$ with $\bar{H}_0 = 0$. -/
def altHarmonic (k : ℕ) : ℚ := ∑ j ∈ Finset.range k, (-1 : ℚ) ^ j / ((j : ℚ) + 1)

/-- Definitional unfolding of `altHarmonic`. -/
theorem altHarmonic_def (k : ℕ) :
    altHarmonic k = ∑ j ∈ Finset.range k, (-1 : ℚ) ^ j / ((j : ℚ) + 1) := by rfl

/-- At $k = 0$, $\bar{H}_0 = 0$. -/
@[simp, grind =]
theorem altHarmonic_zero : altHarmonic 0 = 0 := by simp [altHarmonic_def]

/-- Step recursion $\bar{H}_{k + 1} = \bar{H}_k + \frac{(-1)^k}{k + 1}$. -/
@[simp, grind =]
theorem altHarmonic_succ (k : ℕ) :
    altHarmonic (k + 1) = altHarmonic k + (-1 : ℚ) ^ k / ((k : ℚ) + 1) := by
  rw [altHarmonic_def, Finset.sum_range_succ, ← altHarmonic_def]

/-- Reindexed `Finset.Icc 1 k` form $\bar{H}_k = \sum_{j=1}^k \frac{(-1)^{j - 1}}{j}$. -/
theorem altHarmonic_eq_sum_Icc (k : ℕ) :
    altHarmonic k = ∑ j ∈ Finset.Icc 1 k, (-1 : ℚ) ^ (j - 1) / (j : ℚ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [altHarmonic_succ, ih, Finset.sum_Icc_succ_top (Nat.succ_pos k), Nat.add_sub_cancel]
    push_cast; rfl

end AltHarmonic

/-! ### Multiple Harmonic Sums, Star Sums, and Stirling Number Identities -/

section MultipleHarmonicAndStirling

/-- The finite multiple harmonic sum
$\zeta_n(k_1, \dots, k_r) =
\sum_{n \ge n_1 > \dots > n_r > 0} \frac{1}{n_1^{k_1} \cdots n_r^{k_r}}$,
specialized from `MultipleZeta.seqHarmonicSum`. -/
noncomputable def mhs (n : ℕ) (k : List ℕ) : ℝ :=
  MultipleZeta.seqHarmonicSum n (k.map fun kj m ↦ (1 : ℝ) / (m : ℝ) ^ kj)

/-- The finite multiple harmonic star sum
$\zeta_n^\star(k_1, \dots, k_r) =
\sum_{n \ge n_1 \ge \dots \ge n_r > 0} \frac{1}{n_1^{k_1} \cdots n_r^{k_r}}$,
specialized from `MultipleZeta.seqHarmonicStarSum`. -/
noncomputable def mhss (n : ℕ) (k : List ℕ) : ℝ :=
  MultipleZeta.seqHarmonicStarSum n (k.map fun kj m ↦ (1 : ℝ) / (m : ℝ) ^ kj)

/-- Definitional unfolding of `mhs`. -/
theorem mhs_def (n : ℕ) (k : List ℕ) :
    mhs n k = MultipleZeta.seqHarmonicSum n (k.map fun kj m ↦ (1 : ℝ) / (m : ℝ) ^ kj) := by rfl

/-- Definitional unfolding of `mhss`. -/
theorem mhss_def (n : ℕ) (k : List ℕ) : mhss n k =
    MultipleZeta.seqHarmonicStarSum n (k.map fun kj m ↦ (1 : ℝ) / (m : ℝ) ^ kj) := by rfl

/-- Empty-list evaluation $\zeta_n(\varnothing) = 1$. -/
@[simp, grind =]
theorem mhs_nil (n : ℕ) : mhs n [] = 1 := by simp [mhs_def]

/-- Empty-list evaluation $\zeta_n^\star(\varnothing) = 1$. -/
@[simp, grind =]
theorem mhss_nil (n : ℕ) : mhss n [] = 1 := by simp [mhss_def]

/-- Vanishing $\zeta_n(k) = 0$ when $n < \mathrm{length}(k)$. -/
@[simp, grind =]
theorem mhs_of_lt_length {n : ℕ} {k : List ℕ} (h : n < k.length) : mhs n k = 0 := by
  rw [mhs_def]; exact MultipleZeta.seqHarmonicSum_of_lt_length (by simpa using h)

/-- Boundary vanishing $\zeta_0(k) = 0$ for nonempty $k$. -/
@[simp, grind =]
theorem mhs_zero_of_ne_nil {k : List ℕ} (hk : k ≠ []) : mhs 0 k = 0 :=
  mhs_of_lt_length (List.length_pos_of_ne_nil hk)

/-- Boundary vanishing $\zeta_0^\star(k) = 0$ for nonempty $k$. -/
@[simp, grind =]
theorem mhss_zero_of_ne_nil {k : List ℕ} (hk : k ≠ []) : mhss 0 k = 0 := by
  rw [mhss_def]; exact MultipleZeta.seqHarmonicStarSum_zero_of_ne_nil (by simpa using hk)

/-- Head-unfolding formula for `mhs`:
$\zeta_n(k_1, \mathrm{ks}) = \sum_{m = 1}^n \frac{1}{m^{k_1}} \zeta_{m - 1}(\mathrm{ks})$. -/
theorem mhs_cons (n kj : ℕ) (ks : List ℕ) :
    mhs n (kj :: ks) = ∑ m ∈ Finset.Icc 1 n, (1 / (m : ℝ) ^ kj) * mhs (m - 1) ks := by
  simp [mhs_def]

/-- Head-unfolding formula for `mhss`:
$\zeta_n^\star(k_1, \mathrm{ks}) = \sum_{m = 1}^n \frac{1}{m^{k_1}} \zeta_m^\star(\mathrm{ks})$. -/
theorem mhss_cons (n kj : ℕ) (ks : List ℕ) :
    mhss n (kj :: ks) = ∑ m ∈ Finset.Icc 1 n, (1 / (m : ℝ) ^ kj) * mhss m ks := by simp [mhss_def]

/-- Upper-endpoint step recurrence for `mhs`:
$\zeta_{n + 1}(k_1, \mathrm{ks}) = \zeta_n(k_1, \mathrm{ks}) +
\frac{1}{(n + 1)^{k_1}} \zeta_n(\mathrm{ks})$. -/
@[grind =]
theorem mhs_succ (n kj : ℕ) (ks : List ℕ) :
    mhs (n + 1) (kj :: ks) = mhs n (kj :: ks) + (1 / (n + 1 : ℝ) ^ kj) * mhs n ks := by
  simp only [mhs_def, List.map_cons, MultipleZeta.seqHarmonicSum_succ]; push_cast; rfl

/-- Upper-endpoint step recurrence for `mhss`:
$\zeta_{n + 1}^\star(k_1, \mathrm{ks}) = \zeta_n^\star(k_1, \mathrm{ks}) +
\frac{1}{(n + 1)^{k_1}} \zeta_{n + 1}^\star(\mathrm{ks})$. -/
@[grind =]
theorem mhss_succ (n kj : ℕ) (ks : List ℕ) :
    mhss (n + 1) (kj :: ks) =
      mhss n (kj :: ks) + (1 / (n + 1 : ℝ) ^ kj) * mhss (n + 1) ks := by
  simp only [mhss_def, List.map_cons, MultipleZeta.seqHarmonicStarSum_succ]; push_cast; rfl

/-- Depth-$1$ evaluation $\zeta_n(k_1) = H_n^{(k_1)}$. -/
@[simp, grind =]
theorem mhs_singleton (n kj : ℕ) : mhs n [kj] = Harmonic.genHarmonic n kj := by
  rw [mhs_def, List.map_singleton, MultipleZeta.seqHarmonicSum_singleton,
    Harmonic.genHarmonic_natCast]

/-- Depth-$1$ evaluation $\zeta_n^\star(k_1) = H_n^{(k_1)}$. -/
@[simp, grind =]
theorem mhss_singleton (n kj : ℕ) : mhss n [kj] = Harmonic.genHarmonic n kj := by
  rw [mhss_def, List.map_singleton, MultipleZeta.seqHarmonicStarSum_singleton,
    Harmonic.genHarmonic_natCast]

/-- Bridge identifying `mhss` with `MultipleZeta.unsignedHarmonicStar`. -/
theorem mhss_eq_unsignedHarmonicStar (n : ℕ) (k : List ℕ) :
    mhss n k = MultipleZeta.unsignedHarmonicStar n k := by
  rw [mhss_def, MultipleZeta.seqHarmonicStarSum_eq_sum_antitone,
    MultipleZeta.unsignedHarmonicStar_def]
  have hlen : (k.map fun kj (m : ℕ) ↦ (1 : ℝ) / (m : ℝ) ^ kj).length = k.length := by simp
  let e : {u : Fin k.length → Fin n // Antitone u} ≃
      {u : Fin (k.map fun kj (m : ℕ) ↦ (1 : ℝ) / (m : ℝ) ^ kj).length → Fin n // Antitone u} :=
    { toFun := fun u ↦ ⟨fun i ↦ u.1 (i.cast hlen), fun _ _ hij ↦ u.2 hij⟩
      invFun := fun u ↦ ⟨fun i ↦ u.1 (i.cast hlen.symm), fun _ _ hij ↦ u.2 hij⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← e.sum_comp]; refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [← (finCongr hlen.symm).prod_comp]; refine Finset.prod_congr rfl fun i _ ↦ ?_
  change (k.map fun kj (m : ℕ) ↦ (1 : ℝ) / (m : ℝ) ^ kj)[(i.cast hlen.symm).1]
      ((u.1 i : ℕ) + 1) = 1 / ((u.1 i : ℕ) + 1 : ℝ) ^ k[i]
  simp [one_div]

/-- Step recurrence for repeated-unit `mhs`:
$\zeta_{n + 1}(\{1\}_{r + 1}) = \zeta_n(\{1\}_{r + 1}) + \frac{\zeta_n(\{1\}_r)}{n + 1}$. -/
theorem mhs_replicate_one_succ_rec (n r : ℕ) :
    mhs (n + 1) (List.replicate (r + 1) 1) =
      mhs n (List.replicate (r + 1) 1) + mhs n (List.replicate r 1) / (n + 1 : ℝ) := by
  rw [List.replicate_succ, mhs_succ, pow_one, one_div_mul_eq_div]

/-- Step recurrence for repeated-unit `mhss`:
$\zeta_{n + 1}^\star(\{1\}_{r + 1}) =
\zeta_n^\star(\{1\}_{r + 1}) + \frac{\zeta_{n + 1}^\star(\{1\}_r)}{n + 1}$. -/
theorem mhss_replicate_one_succ_rec (n r : ℕ) :
    mhss (n + 1) (List.replicate (r + 1) 1) =
      mhss n (List.replicate (r + 1) 1) + mhss (n + 1) (List.replicate r 1) / (n + 1 : ℝ) := by
  rw [List.replicate_succ, mhss_succ, pow_one, one_div_mul_eq_div]

/-- Bridge identifying repeated-unit `mhs` with `MultipleZeta.multipleHarmonicUnit`. -/
theorem mhs_replicate_one_eq_multipleHarmonicUnit (n r : ℕ) :
    mhs n (List.replicate r 1) = MultipleZeta.multipleHarmonicUnit n r := by
  induction n generalizing r with
  | zero => cases r <;> simp
  | succ n ih =>
    cases r with
    | zero => simp
    | succ r =>
      rw [mhs_replicate_one_succ_rec, MultipleZeta.multipleHarmonicUnit_succ_succ, ih (r + 1), ih r]

/-- Bridge identifying `mhs` on positive indices with `MultipleZeta.multipleHarmonic`. -/
theorem mhs_eq_multipleHarmonic_ofPosList (n : ℕ) (k : List ℕ) (hk : ∀ c ∈ k, 1 ≤ c) :
    mhs n k = MultipleZeta.multipleHarmonic n (MultipleZeta.SignedIndex.ofPosList k hk) := by
  rw [mhs_def, MultipleZeta.seqHarmonicSum_eq_sum_strictAnti, MultipleZeta.multipleHarmonic_def]
  have hlen1 : (k.map fun kj (m : ℕ) ↦ (1 : ℝ) / (m : ℝ) ^ kj).length = k.length := by simp
  have hlen2 : (MultipleZeta.SignedIndex.ofPosList k hk).length = k.length :=
    MultipleZeta.SignedIndex.length_ofPosList k hk
  have hlen : (k.map fun kj (m : ℕ) ↦ (1 : ℝ) / (m : ℝ) ^ kj).length =
      (MultipleZeta.SignedIndex.ofPosList k hk).length := hlen1.trans hlen2.symm
  let e : {u : Fin (MultipleZeta.SignedIndex.ofPosList k hk).length → Fin n // StrictAnti u} ≃
      {u : Fin (k.map fun kj (m : ℕ) ↦ (1 : ℝ) / (m : ℝ) ^ kj).length → Fin n // StrictAnti u} :=
    { toFun := fun u ↦ ⟨fun i ↦ u.1 (i.cast hlen), fun _ _ hij ↦ u.2 hij⟩
      invFun := fun u ↦ ⟨fun i ↦ u.1 (i.cast hlen.symm), fun _ _ hij ↦ u.2 hij⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [← (finCongr hlen2.symm).prod_comp]
  symm
  rw [← (finCongr hlen1.symm).prod_comp]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hsgn : (MultipleZeta.SignedIndex.ofPosList k hk)[i.cast hlen2.symm].sgn = 1 :=
    MultipleZeta.SignedIndex.getElem_ofPosList_sgn k hk i
  have habs : (MultipleZeta.SignedIndex.ofPosList k hk)[i.cast hlen2.symm].abs = k[i] :=
    MultipleZeta.SignedIndex.getElem_ofPosList_abs k hk i
  change (MultipleZeta.SignedIndex.ofPosList k hk)[i.cast hlen2.symm].sgn ^
      ((u.1 (i.cast hlen2.symm) : ℕ) + 1) /
      (((u.1 (i.cast hlen2.symm) : ℕ) + 1 : ℝ) ^
        (MultipleZeta.SignedIndex.ofPosList k hk)[i.cast hlen2.symm].abs) =
    (k.map fun kj (m : ℕ) ↦ (1 : ℝ) / (m : ℝ) ^ kj)[(i.cast hlen1.symm).1]
      ((u.1 (i.cast hlen2.symm) : ℕ) + 1)
  rw [hsgn, habs, one_pow]
  simp [one_div]

/-- Convergence of finite multiple harmonic sums to classical multiple zeta values as
$n \to \infty$: for $k = (k_1, \dots, k_r) \in \mathbb{N}_{\ge 1}^r$ with $k_1 \ge 2$ when $k$ is
nonempty, $\lim_{n \to \infty} \zeta_n(k) = \zeta(k)$. -/
theorem tendsto_mhs_multipleZeta {k : List ℕ} (hk : ∀ c ∈ k, 1 ≤ c)
    (hhead : ∀ hne : k ≠ [], 2 ≤ k.head hne) :
    Filter.Tendsto (fun n ↦ mhs n k) Filter.atTop (𝓝 (MultipleZeta.multipleZeta k)) := by
  let s := MultipleZeta.SignedIndex.ofPosList k hk
  have hs_head : ∀ hne : s ≠ [], 2 ≤ (s.head hne).abs := by
    cases k with
    | nil =>
      intro hne
      exact (hne (MultipleZeta.SignedIndex.ofPosList_nil hk)).elim
    | cons c cs =>
      intro _
      have hc2 : 2 ≤ c := hhead (List.cons_ne_nil c cs)
      dsimp only [s]
      simp only [MultipleZeta.SignedIndex.ofPosList_cons, List.head_cons,
        MultipleZeta.SignedIndex.ofPos_abs]
      exact hc2
  have htend := MultipleZeta.tendsto_multipleHarmonic (s := s) hs_head
  have heul : MultipleZeta.eulerSum s = ∑' u, MultipleZeta.eulerSumTerm s u :=
    MultipleZeta.eulerSum_eq_tsum hs_head
  have hmzv : MultipleZeta.eulerSum s = MultipleZeta.multipleZeta k :=
    MultipleZeta.eulerSum_pos_eq_multipleZeta hk hhead
  rw [← heul, hmzv] at htend
  simpa only [mhs_eq_multipleHarmonic_ofPosList _ k hk] using htend

/-- Rising-Pochhammer expansion for unsigned Stirling numbers of the first kind:
$x \cdot (x + 1)^{\overline{n}} = \sum_{k = 0}^n s(n + 1, k + 1)\, x^{k + 1}$. -/
theorem ascPochhammer_mul_eq_sum_stirlingFirst {S : Type*} [CommSemiring S] (n : ℕ) (x : S) :
    x * (ascPochhammer S n).eval (x + 1) =
      ∑ k ∈ Finset.range (n + 1), (Nat.stirlingFirst (n + 1) (k + 1) : S) * x ^ (k + 1) := by
  have h1 : x * (ascPochhammer S n).eval (x + 1) = (ascPochhammer S (n + 1)).eval x := by
    rw [ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
  rw [h1, ascPochhammer_eq_sum_stirlingFirst, Polynomial.eval_finsetSum, Finset.sum_range_succ']
  simp only [Nat.stirlingFirst_succ_zero, Nat.cast_zero, zero_smul, Polynomial.eval_zero, add_zero]
  exact Finset.sum_congr rfl fun k _ ↦ by simp [smul_eq_mul]

/-- Factorial product generating polynomial for unsigned Stirling numbers of the first kind:
$n!\, x \prod_{j=1}^n \left(1 + \frac{x}{j}\right) = \sum_{k = 0}^n s(n + 1, k + 1)\, x^{k + 1}$. -/
theorem prod_one_add_div_eq_sum_stirlingFirst {F : Type*} [Field F] [CharZero F]
    (n : ℕ) (x : F) :
    (n.factorial : F) * x * ∏ j ∈ Finset.Icc 1 n, (1 + x / (j : F)) =
      ∑ k ∈ Finset.range (n + 1), (Nat.stirlingFirst (n + 1) (k + 1) : F) * x ^ (k + 1) := by
  have hprod :
      (n.factorial : F) * x * ∏ j ∈ Finset.Icc 1 n, (1 + x / (j : F)) =
        (ascPochhammer F (n + 1)).eval x := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.factorial_succ, Finset.prod_Icc_succ_top (Nat.succ_pos n)]; push_cast
      have hn : ((n : F) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      have hfactor : ((n : F) + 1) * (1 + x / ((n : F) + 1)) = x + ((n : F) + 1) := by
        field_simp; ring
      calc
        (((n : F) + 1) * (n.factorial : F)) * x *
            ((∏ j ∈ Finset.Icc 1 n, (1 + x / (j : F))) * (1 + x / ((n : F) + 1)))
            = ((n.factorial : F) * x * ∏ j ∈ Finset.Icc 1 n, (1 + x / (j : F))) *
                (((n : F) + 1) * (1 + x / ((n : F) + 1))) := by ring
        _ = (ascPochhammer F (n + 1)).eval x * (x + ((n : F) + 1)) := by rw [ih, hfactor]
        _ = (ascPochhammer F (n + 2)).eval x := by
            conv_rhs => rw [ascPochhammer_succ_eval]
            push_cast; rfl
  rw [hprod, ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one,
    ascPochhammer_mul_eq_sum_stirlingFirst]

/-- Logarithmic-power exponential generating series for unsigned Stirling numbers of the first
kind on $(-1, 1)$ for $k \ge 1$:
$(-1)^k k! \sum_{n = 1}^\infty s(n, k) \frac{x^n}{n!} = \log^k(1 - x)$. -/
theorem hasSum_stirlingFirst_log_pow {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : |x| < 1) :
    HasSum
      (fun n : ℕ ↦ (-1 : ℝ) ^ k * (k.factorial : ℝ) *
        ((Nat.stirlingFirst (n + 1) k : ℝ) * x ^ (n + 1) / ((n + 1).factorial : ℝ)))
      (Real.log (1 - x) ^ k) := by
  have hbase := Real.hasSum_signedStirlingFirst_div_factorial k (t := -x) (by rwa [abs_neg])
  have h0 : Nat.signedStirlingFirst 0 k = 0 := Nat.signedStirlingFirst_eq_zero_of_lt hk
  have hshift :
      HasSum (fun n : ℕ ↦
          (Nat.signedStirlingFirst (n + 1) k : ℝ) * (-x) ^ (n + 1) / ((n + 1).factorial : ℝ))
        (Real.log (1 - x) ^ k / (k.factorial : ℝ)) := by
    simpa [h0, sub_eq_add_neg] using (hasSum_nat_add_iff' 1).mpr hbase
  have hmul := hshift.mul_left (k.factorial : ℝ)
  have hk0 : (k.factorial : ℝ) ≠ 0 := by positivity
  rw [mul_div_cancel₀ _ hk0] at hmul
  refine hmul.congr_fun fun n ↦ ?_
  symm
  by_cases hkn : k ≤ n + 1
  · rw [Nat.signedStirlingFirst_def, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
      Int.cast_natCast, neg_eq_neg_one_mul x, mul_pow]
    have hsign : (-1 : ℝ) ^ (n + 1 - k) * (-1 : ℝ) ^ (n + 1) = (-1 : ℝ) ^ k := by
      rw [← pow_add, show n + 1 - k + (n + 1) = 2 * (n + 1 - k) + k by omega, pow_add, pow_mul]
      norm_num
    calc
      (k.factorial : ℝ) *
          (((-1 : ℝ) ^ (n + 1 - k) * (Nat.stirlingFirst (n + 1) k : ℝ)) *
            ((-1 : ℝ) ^ (n + 1) * x ^ (n + 1)) / ((n + 1).factorial : ℝ))
          = ((-1 : ℝ) ^ (n + 1 - k) * (-1 : ℝ) ^ (n + 1)) * (k.factorial : ℝ) *
              ((Nat.stirlingFirst (n + 1) k : ℝ) * x ^ (n + 1) /
                ((n + 1).factorial : ℝ)) := by ring
      _ = (-1 : ℝ) ^ k * (k.factorial : ℝ) *
            ((Nat.stirlingFirst (n + 1) k : ℝ) * x ^ (n + 1) / ((n + 1).factorial : ℝ)) := by
          rw [hsign]
  · have hlt : n + 1 < k := by omega
    simp [Nat.stirlingFirst_eq_zero_of_lt hlt, Nat.signedStirlingFirst_eq_zero_of_lt hlt]

/-- Bridge expressing unsigned Stirling numbers of the first kind in terms of repeated-unit
multiple harmonic sums: for $n, k \ge 1$,
$s(n, k) = (n - 1)!\, \zeta_{n - 1}(\{1\}_{k - 1})$. -/
theorem stirlingFirst_eq_factorial_mul_mhs_replicate_one {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (Nat.stirlingFirst n k : ℝ) =
      ((n - 1).factorial : ℝ) * mhs (n - 1) (List.replicate (k - 1) 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk
  clear hn hk; simp only [Nat.add_sub_cancel]
  induction m generalizing r with
  | zero =>
    cases r with
    | zero => simp [Nat.stirlingFirst_self]
    | succ r => simp [Nat.stirlingFirst_eq_zero_of_lt (by omega : 1 < r + 2)]
  | succ m ih =>
    cases r with
    | zero => simp [Nat.stirlingFirst_one_right]
    | succ r =>
      rw [Nat.stirlingFirst_succ_succ, Nat.cast_add, Nat.cast_mul, ih (r + 1), ih r,
        mhs_replicate_one_succ_rec, Nat.factorial_succ, mul_add]
      push_cast
      have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
      field_simp

private lemma genHarmonic_succ_natCast (m s : ℕ) :
    Harmonic.genHarmonic (m + 1) (s : ℝ) =
      Harmonic.genHarmonic m (s : ℝ) + 1 / ((m : ℝ) + 1) ^ s := by
  rw [Harmonic.genHarmonic_succ, Real.rpow_neg (by positivity), Real.rpow_natCast, one_div]
  push_cast; rfl

/-- Closed-form evaluation $s(n, 1) = (n - 1)!$ for $n \ge 1$. -/
theorem stirlingFirst_one_right_eval {n : ℕ} (hn : 1 ≤ n) :
    (Nat.stirlingFirst n 1 : ℝ) = ((n - 1).factorial : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp [Nat.stirlingFirst_one_right]

/-- Closed-form evaluation $s(n, 2) = (n - 1)!\, H_{n - 1}$ for $n \ge 1$. -/
theorem stirlingFirst_two_right_eval {n : ℕ} (hn : 1 ≤ n) :
    (Nat.stirlingFirst n 2 : ℝ) = ((n - 1).factorial : ℝ) * (harmonic (n - 1) : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn; rw [Nat.add_sub_cancel]
  induction m with
  | zero => simp [Nat.stirlingFirst_eq_zero_of_lt (by decide : 1 < 2)]
  | succ m ih =>
    rw [Nat.stirlingFirst_succ_succ, Nat.cast_add, Nat.cast_mul, ih, Nat.stirlingFirst_one_right,
      harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, Nat.factorial_succ]
    push_cast
    have hm : (m : ℝ) + 1 ≠ 0 := by positivity
    field_simp

/-- Closed-form evaluation
$s(n, 3) = \frac{(n - 1)!}{2}\left(H_{n - 1}^2 - H_{n - 1}^{(2)}\right)$ for $n \ge 1$. -/
theorem stirlingFirst_three_right_eval {n : ℕ} (hn : 1 ≤ n) :
    (Nat.stirlingFirst n 3 : ℝ) =
      ((n - 1).factorial : ℝ) / 2 *
        ((harmonic (n - 1) : ℝ) ^ 2 - Harmonic.genHarmonic (n - 1) 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn; rw [Nat.add_sub_cancel]
  induction m with
  | zero => simp [Nat.stirlingFirst_eq_zero_of_lt (by decide : 1 < 3)]
  | succ m ih =>
    have h2 := stirlingFirst_two_right_eval (Nat.succ_pos m); rw [Nat.succ_sub_one] at h2
    rw [Nat.stirlingFirst_succ_succ, Nat.cast_add, Nat.cast_mul, ih, h2, harmonic_succ,
      Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
      genHarmonic_succ_natCast, Nat.factorial_succ]
    push_cast
    have hm : (m : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring

/-- Closed-form evaluation
$s(n, 4) = \frac{(n - 1)!}{6}\left(H_{n - 1}^3 - 3 H_{n - 1} H_{n - 1}^{(2)}
+ 2 H_{n - 1}^{(3)}\right)$ for $n \ge 1$. -/
theorem stirlingFirst_four_right_eval {n : ℕ} (hn : 1 ≤ n) :
    (Nat.stirlingFirst n 4 : ℝ) =
      ((n - 1).factorial : ℝ) / 6 *
        ((harmonic (n - 1) : ℝ) ^ 3 -
          3 * (harmonic (n - 1) : ℝ) * Harmonic.genHarmonic (n - 1) 2 +
          2 * Harmonic.genHarmonic (n - 1) 3) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn; rw [Nat.add_sub_cancel]
  induction m with
  | zero => simp [Nat.stirlingFirst_eq_zero_of_lt (by decide : 1 < 4)]
  | succ m ih =>
    have h3 := stirlingFirst_three_right_eval (Nat.succ_pos m); rw [Nat.succ_sub_one] at h3
    rw [Nat.stirlingFirst_succ_succ, Nat.cast_add, Nat.cast_mul, ih, h3, harmonic_succ,
      Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
      genHarmonic_succ_natCast, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
      genHarmonic_succ_natCast, Nat.factorial_succ]
    push_cast
    have hm : (m : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring

/-- Closed-form evaluation
$s(n, 5) = \frac{(n - 1)!}{24}\left(H_{n - 1}^4 - 6 H_{n - 1}^{(4)}
- 6 H_{n - 1}^2 H_{n - 1}^{(2)} + 3 (H_{n - 1}^{(2)})^2
+ 8 H_{n - 1} H_{n - 1}^{(3)}\right)$ for $n \ge 1$. -/
theorem stirlingFirst_five_right_eval {n : ℕ} (hn : 1 ≤ n) :
    (Nat.stirlingFirst n 5 : ℝ) =
      ((n - 1).factorial : ℝ) / 24 *
        ((harmonic (n - 1) : ℝ) ^ 4 - 6 * Harmonic.genHarmonic (n - 1) 4 -
          6 * (harmonic (n - 1) : ℝ) ^ 2 * Harmonic.genHarmonic (n - 1) 2 +
          3 * (Harmonic.genHarmonic (n - 1) 2) ^ 2 +
          8 * (harmonic (n - 1) : ℝ) * Harmonic.genHarmonic (n - 1) 3) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn; rw [Nat.add_sub_cancel]
  induction m with
  | zero => simp [Nat.stirlingFirst_eq_zero_of_lt (by decide : 1 < 5)]
  | succ m ih =>
    have h4 := stirlingFirst_four_right_eval (Nat.succ_pos m); rw [Nat.succ_sub_one] at h4
    rw [Nat.stirlingFirst_succ_succ, Nat.cast_add, Nat.cast_mul, ih, h4, harmonic_succ,
      Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
      genHarmonic_succ_natCast, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
      genHarmonic_succ_natCast, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
      genHarmonic_succ_natCast, Nat.factorial_succ]
    push_cast
    have hm : (m : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring

/-- Identity connecting repeated-unit multiple harmonic star sums to harmonic Bell numbers:
$\zeta_n^\star(\{1\}_m) = \frac{1}{m!} Y_m(n)$ for all $n, m \in \mathbb{N}$. -/
theorem mhss_replicate_one_eq_harmonicBell_div_factorial (n m : ℕ) :
    mhss n (List.replicate m 1) = harmonicBell m n / (m.factorial : ℝ) := by
  let G : ℕ → PowerSeries ℝ := fun k ↦ PowerSeries.mk fun r ↦ mhss k (List.replicate r 1)
  let L : ℕ → PowerSeries ℝ :=
    fun k ↦ PowerSeries.mk fun j ↦ Harmonic.genHarmonic k ((j + 1 : ℕ) : ℝ)
  have hG0 : G 0 = 1 := by ext r; cases r <;> simp [G]
  have hG_step : ∀ k : ℕ,
      (1 - PowerSeries.C (1 / (k + 1 : ℝ)) * PowerSeries.X) * G (k + 1) = G k := by
    intro k; ext r
    cases r with
    | zero => simp [sub_mul, one_mul, map_sub, G]
    | succ r =>
      simp only [sub_mul, one_mul, mul_assoc, map_sub, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_succ_X_mul, G, PowerSeries.coeff_mk]
      rw [mhss_replicate_one_succ_rec]; ring
  have hL0 : L 0 = 0 := by ext j; simp [L]
  have hL_step : ∀ k : ℕ,
      (1 - PowerSeries.C (1 / (k + 1 : ℝ)) * PowerSeries.X) * (L (k + 1) - L k) =
        PowerSeries.C (1 / (k + 1 : ℝ)) := by
    intro k; let c : ℝ := 1 / (k + 1 : ℝ)
    have hdiff : L (k + 1) - L k = PowerSeries.mk fun j ↦ c ^ (j + 1) := by
      ext j; have hk0 : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
      simp only [L, map_sub, PowerSeries.coeff_mk, Harmonic.genHarmonic_succ,
        add_sub_cancel_left, one_div, c]
      rw [show ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 by push_cast; rfl, Real.rpow_neg hk0,
        Real.rpow_natCast, inv_pow]
    rw [hdiff]; ext r
    cases r with
    | zero => simp [c]
    | succ r =>
      simp only [sub_mul, one_mul, mul_assoc, map_sub, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, PowerSeries.coeff_succ_C]
      rw [pow_succ']; ring
  have hODE : ∀ k : ℕ, d⁄dX (G k) = G k * L k := by
    intro k; induction k with
    | zero => rw [hG0, hL0, PowerSeries.derivative_one, mul_zero]
    | succ k ih =>
      let c : ℝ := 1 / (k + 1 : ℝ)
      let u : PowerSeries ℝ := 1 - PowerSeries.C c * PowerSeries.X
      have hu_deriv : d⁄dX u = -PowerSeries.C c := by
        simp [u, Derivation.leibniz, PowerSeries.derivative_C, PowerSeries.derivative_X]
      have hprod := congrArg (fun p : PowerSeries ℝ ↦ d⁄dX p) (hG_step k)
      change d⁄dX (u * G (k + 1)) = d⁄dX (G k) at hprod
      rw [Derivation.leibniz, hu_deriv, smul_eq_mul, smul_eq_mul, ih, ← hG_step k] at hprod
      have hu_mul : u * d⁄dX (G (k + 1)) = u * (G (k + 1) * L (k + 1)) := by
        have hstep : u * (L (k + 1) - L k) = PowerSeries.C c := hL_step k
        linear_combination hprod - G (k + 1) * hstep
      have hu_unit : IsUnit u := by rw [PowerSeries.isUnit_iff_constantCoeff]; simp [u]
      exact hu_unit.mul_left_cancel hu_mul
  have hfac_eq : ∀ r : ℕ, (r.factorial : ℝ) * mhss n (List.replicate r 1) = harmonicBell r n := by
    intro r; induction r using Nat.strong_induction_on with
    | ind r ih =>
      cases r with
      | zero => simp
      | succ r =>
        have hcoeff := congrArg (PowerSeries.coeff r) (hODE n)
        rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hcoeff
        simp only [G, L, PowerSeries.coeff_mk] at hcoeff
        have hlhs : (r.factorial : ℝ) * (mhss n (List.replicate (r + 1) 1) * ((r : ℝ) + 1)) =
            ((r + 1).factorial : ℝ) * mhss n (List.replicate (r + 1) 1) := by
          rw [Nat.factorial_succ]; push_cast; ring
        have hrhs := congrArg ((r.factorial : ℝ) * ·) hcoeff
        rw [hlhs, Finset.mul_sum] at hrhs; rw [hrhs, harmonicBell_succ]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hch : (r.choose j : ℝ) * ((r - j).factorial : ℝ) * (j.factorial : ℝ) =
            (r.factorial : ℝ) := by
          rw [mul_right_comm]; exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjr
        rw [show r - j + 1 = r + 1 - j by omega, ← ih j (Nat.lt_succ_iff.mpr hjr), ← hch]
        ring
  have hm : (m.factorial : ℝ) ≠ 0 := by positivity
  exact (eq_div_iff hm).mpr (by rw [mul_comm]; exact hfac_eq m)

end MultipleHarmonicAndStirling

/-! ### Weighted Repeated-Unit Multiple Harmonic Star Sums -/

section WeightedMhssUnit

/-- The weighted repeated-unit multiple harmonic star sum
$\zeta_n^\star(\{1\}_r; x) := \sum_{n \ge n_1 \ge \cdots \ge n_r > 0}
\frac{x^{n_r}}{n_1 \cdots n_r}$, with $\zeta_n^\star(\varnothing; x) := x^n$. -/
noncomputable def weightedMhssUnit : ℕ → ℕ → ℝ → ℝ
  | n, 0, x => x ^ n
  | n, r + 1, x => ∑ k ∈ Finset.Icc 1 n, weightedMhssUnit k r x / (k : ℝ)

/-- Definitional unfolding of `weightedMhssUnit`. -/
theorem weightedMhssUnit_def (n r : ℕ) (x : ℝ) :
    weightedMhssUnit n r x =
      match r with
      | 0 => x ^ n
      | r' + 1 => ∑ k ∈ Finset.Icc 1 n, weightedMhssUnit k r' x / (k : ℝ) := by
  cases r <;> rfl

/-- Depth-$0$ evaluation $\zeta_n^\star(\varnothing; x) = x^n$. -/
@[simp, grind =]
theorem weightedMhssUnit_zero_right (n : ℕ) (x : ℝ) : weightedMhssUnit n 0 x = x ^ n := by rfl

/-- Depth-step recurrence
$\zeta_n^\star(\{1\}_{r + 1}; x) = \sum_{k = 1}^n \frac{\zeta_k^\star(\{1\}_r; x)}{k}$. -/
@[simp, grind =]
theorem weightedMhssUnit_succ_right (n r : ℕ) (x : ℝ) :
    weightedMhssUnit n (r + 1) x =
      ∑ k ∈ Finset.Icc 1 n, weightedMhssUnit k r x / (k : ℝ) := by rfl

/-- At $n = 0$ and positive depth $r + 1$, $\zeta_0^\star(\{1\}_{r + 1}; x) = 0$. -/
@[grind =]
theorem weightedMhssUnit_zero_left_succ (r : ℕ) (x : ℝ) :
    weightedMhssUnit 0 (r + 1) x = 0 := by simp

/-- At $x = 1$, $\zeta_n^\star(\{1\}_r; 1)$ coincides with $\zeta_n^\star(\{1\}_r)$. -/
theorem weightedMhssUnit_one_eq_mhss (n r : ℕ) :
    weightedMhssUnit n r 1 = mhss n (List.replicate r 1) := by
  induction r generalizing n with
  | zero => simp
  | succ r ih =>
    rw [weightedMhssUnit_succ_right, List.replicate_succ, mhss_cons]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [ih k, pow_one, one_div_mul_eq_div]

/-- For $r \ge 1$, `weightedMhssUnit n r x` equals `MultipleZeta.seqHarmonicStarSum` on the
$r$-element list $[k \mapsto 1 / k, \dots, k \mapsto 1 / k, k \mapsto x^k / k]$. -/
theorem weightedMhssUnit_eq_seqHarmonicStarSum (n : ℕ) {r : ℕ} (hr : 1 ≤ r) (x : ℝ) :
    weightedMhssUnit n r x =
      MultipleZeta.seqHarmonicStarSum n
        (List.replicate (r - 1) (fun m : ℕ ↦ (1 : ℝ) / (m : ℝ)) ++
          [fun m : ℕ ↦ x ^ m / (m : ℝ)]) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hr
  clear hr; rw [Nat.add_sub_cancel]
  induction m generalizing n with
  | zero => simp [weightedMhssUnit_succ_right, div_eq_mul_inv]
  | succ m ih =>
    rw [weightedMhssUnit_succ_right, List.replicate_succ, List.cons_append,
      MultipleZeta.seqHarmonicStarSum_cons]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [ih k, one_div_mul_eq_div]

/-- Explicit sum over antitone tuples for `weightedMhssUnit n r x` when $r \ge 1$:
$\zeta_n^\star(\{1\}_r; x) =
\sum_{n \ge n_1 \ge \cdots \ge n_r \ge 1} \frac{x^{n_r}}{n_1 \cdots n_r}$. -/
theorem weightedMhssUnit_eq_sum_antitone (n : ℕ) {r : ℕ} (hr : 1 ≤ r) (x : ℝ) :
    weightedMhssUnit n r x =
      ∑ k : {k : Fin r → Fin n // Antitone k},
        x ^ ((k.1 ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ : ℕ) + 1) /
          ∏ i : Fin r, ((k.1 i : ℕ) + 1 : ℝ) := by
  rw [weightedMhssUnit_eq_seqHarmonicStarSum n hr x,
    MultipleZeta.seqHarmonicStarSum_eq_sum_antitone]
  let fs : List (ℕ → ℝ) :=
    List.replicate (r - 1) (fun m : ℕ ↦ (1 : ℝ) / (m : ℝ)) ++ [fun m : ℕ ↦ x ^ m / (m : ℝ)]
  have hlen : fs.length = r := by
    simp only [fs, List.length_append, List.length_replicate, List.length_singleton]; omega
  let e : {k : Fin r → Fin n // Antitone k} ≃ {k : Fin fs.length → Fin n // Antitone k} :=
    { toFun := fun k ↦ ⟨fun i ↦ k.1 (i.cast hlen), fun _ _ hij ↦ k.2 hij⟩
      invFun := fun k ↦ ⟨fun i ↦ k.1 (i.cast hlen.symm), fun _ _ hij ↦ k.2 hij⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← (finCongr hlen.symm).prod_comp]
  let iLast : Fin r := ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩
  have hsplit := Finset.mul_prod_erase Finset.univ
    (fun i : Fin r ↦ fs[(i.cast hlen.symm).1] ((k.1 i : ℕ) + 1)) (Finset.mem_univ iLast)
  have hlast : fs[(iLast.cast hlen.symm).1] ((k.1 iLast : ℕ) + 1) =
      x ^ ((k.1 iLast : ℕ) + 1) / ((k.1 iLast : ℕ) + 1 : ℝ) := by simp [fs, iLast]
  have hother : ∀ i ∈ Finset.univ.erase iLast,
      fs[(i.cast hlen.symm).1] ((k.1 i : ℕ) + 1) = (1 : ℝ) / ((k.1 i : ℕ) + 1 : ℝ) := by
    intro i hi
    have hne : i ≠ iLast := (Finset.mem_erase.mp hi).1
    have hi_lt : i.1 < r := i.2
    have hlt : i.1 < r - 1 := by have hi_ne : i.1 ≠ r - 1 := fun h ↦ hne (Fin.ext h); omega
    simp only [fs, Fin.val_cast]; rw [List.getElem_append_left (by simp [hlt])]; simp
  have hprod_other : ∏ i ∈ Finset.univ.erase iLast,
      fs[(i.cast hlen.symm).1] ((k.1 i : ℕ) + 1) =
      1 / ∏ i ∈ Finset.univ.erase iLast, ((k.1 i : ℕ) + 1 : ℝ) := by
    rw [Finset.prod_congr rfl hother]; simp_rw [one_div]; rw [Finset.prod_inv_distrib]
  have hdenom :
      ((k.1 iLast : ℕ) + 1 : ℝ) * ∏ i ∈ Finset.univ.erase iLast, ((k.1 i : ℕ) + 1 : ℝ) =
        ∏ i : Fin r, ((k.1 i : ℕ) + 1 : ℝ) :=
    Finset.mul_prod_erase Finset.univ (fun i : Fin r ↦ ((k.1 i : ℕ) + 1 : ℝ))
      (Finset.mem_univ iLast)
  change (∏ i : Fin r, fs[(i.cast hlen.symm).1] ((k.1 i : ℕ) + 1)) = _
  rw [← hsplit, hlast, hprod_other, div_mul_div_comm, mul_one, hdenom]

end WeightedMhssUnit

end Papers.arxiv_2403_04107

end
