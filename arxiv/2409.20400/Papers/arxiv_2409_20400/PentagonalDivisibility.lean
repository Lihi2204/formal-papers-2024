module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tewodros Amdeberhan, George E. Andrews,
   Roberto Tauraso, "Further study on MacMahon-type sums of divisors", arXiv:2409.20400v1,
   https://arxiv.org/abs/2409.20400, DOI: https://doi.org/10.1007/s40993-024-00611-9. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Enumerative.Pentagonal.Basic
public import Mathlib.Combinatorics.Enumerative.Pentagonal.PowerSeries
public import Mathlib.RingTheory.PowerSeries.Expand
public import Papers.arxiv_2409_20400.ChebyshevGenerating

import Mathlib.Analysis.Calculus.LogDerivUniformlyOn
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.NumberTheory.ModularForms.DedekindEta
import Papers.arxiv_2409_20400.QuasiModularNegTwo

/-!
# Pentagonal Factorization, Modulo-$3$ Divisibility, and Analytic Proof of Theorem 1.1

Formalization of Theorem 2.2 and Section 3 (Lemma 3.1 `\label{Lm1}`, the
analytic proof of Theorem 1.1 `\label{ThmU2(1,q)}`, and Theorem 3.1 `\label{MO3n+1}`) of
Amdeberhan–Andrews–Tauraso, *Further study on MacMahon-type sums of divisors*
(`arXiv:2409.20400v1`), under standard Lean axioms.

## Main declarations

- `pentagonalWeightedSeries`, `triangularSeries`, `hasSum_powerSeries_mul`,
  `hasSum_pentagonalSeries`, `hasSum_expand_pentagonalSeries`, `hasSum_triangularSeries`:
  pentagonal/triangular series and Cauchy-product bridges on $\|q\| < 1$.
- `cast_coeff_modifiedChebyshev_shift_rat`, `shiftedChebyshevIntCoeff`,
  `cast_shiftedChebyshevIntCoeff`, `tprod_one_sub_pow_three_mul_macMahonSeries_one`,
  `expand_three_pentagonalSeries_mul_macMahonPowerSeries_one`,
  `macMahonCoeff_one_three_mul_add_two`: coefficient bridges and Theorem 2.2.
- `tsum_pow_div_one_sub_sq_eq_inv_tprod_mul_pentagonal`,
  `tsum_pow_three_div_one_sub_sq_eq_inv_tprod_mul_pentagonal`,
  `expand_three_pentagonalSeries_mul_sigma_eq_weighted`, `macMahonSeries_one_two_analytic`,
  `dvd_macMahonCoeff_one_three_three_mul_add_one`,
  `macMahonCoeff_one_three_three_mul_add_one_modEq`: Lemma 3.1, Theorem 1.1, and Theorem 3.1.

## Source correspondence

- `main.tex` (`arXiv:2409.20400v1`):
  - Section 2, Theorem 2.2 (`\label{MO3n+2}`, lines 173–180):
    `tprod_one_sub_pow_three_mul_macMahonSeries_one`,
    `expand_three_pentagonalSeries_mul_macMahonPowerSeries_one`,
    `macMahonCoeff_one_three_mul_add_two`.
  - Section 3 (Lemma 3.1 `\label{Lm1}`, Theorem 1.1, Theorem 3.1 `\label{MO3n+1}`, lines 189–267):
    `tsum_pow_div_one_sub_sq_eq_inv_tprod_mul_pentagonal`,
    `tsum_pow_three_div_one_sub_sq_eq_inv_tprod_mul_pentagonal`,
    `expand_three_pentagonalSeries_mul_sigma_eq_weighted`, `macMahonSeries_one_two_analytic`,
    `dvd_macMahonCoeff_one_three_three_mul_add_one`,
    `macMahonCoeff_one_three_three_mul_add_one_modEq`.
-/

public noncomputable section

open Complex Filter Function Polynomial Topology
open scoped ArithmeticFunction.sigma Real

namespace Papers.arxiv_2409_20400

/-! ### 1. Pentagonal Numbers, Formal Series, and Cauchy-Product Bridges -/

section PentagonalAndTriangularSeries

private lemma natCast_pentagonal_neg (n : ℤ) :
    (pentagonal (-n) : ℤ) = n * (3 * n + 1) / 2 := by
  rw [← two_mul_natCast_pentagonal_neg n, Int.mul_ediv_cancel_left _ (by decide)]

private lemma pentagonal_neg_eq_toNat_div (n : ℤ) :
    pentagonal (-n) = (n * (3 * n + 1)).toNat / 2 := by
  have h1 := two_mul_natCast_pentagonal_neg n
  have h2 := (Int.pentagonal_add_nonneg_and_dvd n).2.2
  omega

private lemma pentagonal_eq_toNat_div (n : ℤ) :
    pentagonal n = (n * (3 * n - 1)).toNat / 2 := by
  have h1 := two_mul_natCast_pentagonal n
  have h2 := (Int.pentagonal_sub_nonneg_and_dvd n).2.2
  omega

/-- Formal weighted pentagonal series $\sum_{n \in \mathbb{Z}} (-1)^n \mathrm{pentagonal}(n)\,
X^{\mathrm{pentagonal}(n)} \in \mathbb{Z}\llbracket X \rrbracket$. -/
def pentagonalWeightedSeries : PowerSeries ℤ :=
  PowerSeries.mk fun k ↦ (k : ℤ) * (PowerSeries.pentagonalSeries ℤ).coeff k

/-- Coefficient of `pentagonalWeightedSeries` at `pentagonal n`. -/
theorem coeff_pentagonalWeightedSeries_pentagonal (n : ℤ) :
    pentagonalWeightedSeries.coeff (pentagonal n) =
      (-1 : ℤ) ^ n.natAbs * (pentagonal n : ℤ) := by
  rw [pentagonalWeightedSeries, PowerSeries.coeff_mk,
    PowerSeries.coeff_pentagonalSeries_pentagonal, Int.coe_negOnePow, mul_comm]

/-- Vanishing of `pentagonalWeightedSeries` outside generalized pentagonal exponents. -/
theorem coeff_pentagonalWeightedSeries_eq_zero {k : ℕ} (hk : k ∉ Set.range pentagonal) :
    pentagonalWeightedSeries.coeff k = 0 := by
  rw [pentagonalWeightedSeries, PowerSeries.coeff_mk,
    PowerSeries.coeff_pentagonalSeries_eq_zero ℤ hk, mul_zero]

private lemma triangular_strictMono : StrictMono (fun n : ℕ ↦ n * (n + 1) / 2) := by
  intro a b hab; dsimp only
  have ha := Nat.mul_div_cancel' (Nat.even_mul_succ_self a).two_dvd
  have hb := Nat.mul_div_cancel' (Nat.even_mul_succ_self b).two_dvd
  have hlt : a * (a + 1) < b * (b + 1) := by nlinarith
  omega

/-- Formal triangular-exponent power series $\sum_{n \ge 0} c(n) X^{\binom{n+1}{2}} \in
\mathbb{Z}\llbracket X \rrbracket$. -/
def triangularSeries (c : ℕ → ℤ) : PowerSeries ℤ :=
  PowerSeries.mk fun k ↦ ∑ n ∈ Finset.range (k + 1), if n * (n + 1) / 2 = k then c n else 0

/-- Coefficient of `triangularSeries c` at $n(n + 1)/2$. -/
theorem coeff_triangularSeries_triangular (c : ℕ → ℤ) (n : ℕ) :
    (triangularSeries c).coeff (n * (n + 1) / 2) = c n := by
  rw [triangularSeries, PowerSeries.coeff_mk]
  have hle : n ≤ n * (n + 1) / 2 := by
    have h2 := Nat.mul_div_cancel' (Nat.even_mul_succ_self n).two_dvd
    rcases n with _ | n; · simp
    · nlinarith
  rw [Finset.sum_eq_single n]
  · simp
  · intro m _ hm; exact ite_eq_right fun h ↦ hm (triangular_strictMono.injective h)
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hle)) h

/-- Vanishing of `triangularSeries c` at non-triangular exponents. -/
theorem coeff_triangularSeries_eq_zero (c : ℕ → ℤ) {k : ℕ}
    (hk : ∀ n : ℕ, n * (n + 1) / 2 ≠ k) :
    (triangularSeries c).coeff k = 0 := by
  rw [triangularSeries, PowerSeries.coeff_mk]
  exact Finset.sum_eq_zero fun n _ ↦ ite_eq_right (hk n)

private lemma neg_one_zpow_eq_natAbs (n : ℤ) :
    (-1 : ℂ) ^ n = (-1 : ℂ) ^ n.natAbs := by
  cases n with
  | ofNat m => simp
  | negSucc m =>
    rw [Int.natAbs_negSucc, Int.negSucc_eq, zpow_neg,
      show ((m : ℤ) + 1) = ((m + 1 : ℕ) : ℤ) by push_cast; ring,
      zpow_natCast, ← inv_pow, inv_neg, inv_one]

private lemma hasSum_of_injective_range {ι κ : Type*} {e : ι → κ} (he : Function.Injective e)
    {g : κ → ℂ} {S : ℂ} (hsup : ∀ k, k ∉ Set.range e → g k = 0)
    (h : HasSum (fun i : ι ↦ g (e i)) S) : HasSum g S :=
  (hasSum_subtype_iff_of_support_subset fun k hk ↦ by
    by_contra hnot; exact hk (hsup k hnot)).mp (((Equiv.ofInjective e he).hasSum_iff).mp h)

/-- Analytic Cauchy-product bridge for integer power series on `ℂ`. -/
theorem hasSum_powerSeries_mul {F G : PowerSeries ℤ} {q A B : ℂ}
    (hF : HasSum (fun k : ℕ ↦ (F.coeff k : ℂ) * q ^ k) A)
    (hG : HasSum (fun k : ℕ ↦ (G.coeff k : ℂ) * q ^ k) B) :
    HasSum (fun n : ℕ ↦ ((F * G).coeff n : ℂ) * q ^ n) (A * B) := by
  have hprod := hasSum_sum_range_mul_of_summable_norm hF.summable.norm hG.summable.norm
  rw [hF.tsum_eq, hG.tsum_eq] at hprod
  refine hprod.congr_fun fun n ↦ ?_
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦
    F.coeff i * G.coeff j), Int.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [Int.cast_mul, show q ^ n = q ^ k * q ^ (n - k) by rw [← pow_add, Nat.add_sub_of_le hkn]]
  ring

/-- Unit-disk convergence of `PowerSeries.pentagonalSeries ℤ` to Euler's infinite product
$(q; q)_\infty$. -/
theorem hasSum_pentagonalSeries {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun k : ℕ ↦ ((PowerSeries.pentagonalSeries ℤ).coeff k : ℂ) * q ^ k)
      (∏' m : ℕ, (1 - q ^ (m + 1))) := by
  refine hasSum_of_injective_range pentagonal_injective (fun k hk ↦ ?_) ?_
  · rw [PowerSeries.coeff_pentagonalSeries_eq_zero ℤ hk, Int.cast_zero, zero_mul]
  · exact (Complex.hasSum_pentagonal_sub hq).congr_fun fun n ↦ by
      rw [PowerSeries.coeff_pentagonalSeries_pentagonal, Int.coe_negOnePow, Int.cast_pow,
        Int.cast_neg, Int.cast_one, ← neg_one_zpow_eq_natAbs, pentagonal_eq_toNat_div]

/-- Unit-disk convergence of `PowerSeries.expand d hd (PowerSeries.pentagonalSeries ℤ)` to
$(q^d; q^d)_\infty$. -/
theorem hasSum_expand_pentagonalSeries {d : ℕ} (hd : d ≠ 0) {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum
      (fun k : ℕ ↦
        ((PowerSeries.expand d hd (PowerSeries.pentagonalSeries ℤ)).coeff k : ℂ) * q ^ k)
      (∏' m : ℕ, (1 - q ^ (d * (m + 1)))) := by
  have hqd : ‖q ^ d‖ < 1 := TauCeti.norm_pow_lt_one hq hd
  rw [← (tprod_congr fun m ↦ by rw [← pow_mul] :
    (∏' m : ℕ, (1 - (q ^ d) ^ (m + 1))) = ∏' m : ℕ, (1 - q ^ (d * (m + 1))))]
  refine hasSum_of_injective_range (mul_right_injective₀ hd) (fun k hk ↦ ?_) ?_
  · rw [PowerSeries.coeff_expand, ite_eq_right (fun ⟨m, hm⟩ ↦ hk ⟨m, hm.symm⟩), Int.cast_zero,
      zero_mul]
  · exact (hasSum_pentagonalSeries hqd).congr_fun fun k ↦ by
      rw [PowerSeries.coeff_expand_mul, pow_mul]

/-- Unit-disk convergence transfer from triangular exponents to `triangularSeries c`. -/
theorem hasSum_triangularSeries {c : ℕ → ℤ} {q S : ℂ}
    (h : HasSum (fun n : ℕ ↦ (c n : ℂ) * q ^ (n * (n + 1) / 2)) S) :
    HasSum (fun k : ℕ ↦ ((triangularSeries c).coeff k : ℂ) * q ^ k) S := by
  refine hasSum_of_injective_range triangular_strictMono.injective (fun k hk ↦ ?_) ?_
  · rw [coeff_triangularSeries_eq_zero c (fun n hn ↦ hk ⟨n, hn⟩), Int.cast_zero, zero_mul]
  · exact h.congr_fun fun n ↦ by rw [coeff_triangularSeries_triangular]

/-- Rational-to-complex transfer for $[X^t]\,to_n((X + a + 2) / 4)$. -/
theorem cast_coeff_modifiedChebyshev_shift_rat (a : ℚ) (n t : ℕ) :
    ((modifiedChebyshev ℂ n).comp ((X + C (a : ℂ) + 2) * C (1 / 4 : ℂ))).coeff t =
      ((((modifiedChebyshev ℚ n).comp ((X + C a + 2) * C (1 / 4 : ℚ))).coeff t : ℚ) : ℂ) := by
  have hmap : ((modifiedChebyshev ℚ n).comp ((X + C a + 2) * C (1 / 4 : ℚ))).map (Rat.castHom ℂ) =
      (modifiedChebyshev ℂ n).comp ((X + C (a : ℂ) + 2) * C (1 / 4 : ℂ)) := by
    rw [Polynomial.map_comp, map_modifiedChebyshev]
    congr 1; simp [Polynomial.map_mul, Polynomial.map_add]
  rw [← hmap, coeff_map]; rfl

/-- Integer-valued binomial formula for $[X^t]\,to_n((X + a + 2)/4)$ when $a \in \mathbb{Z}$. -/
def shiftedChebyshevIntCoeff (a : ℤ) (t n : ℕ) : ℤ :=
  ∑ k ∈ Finset.Icc t n, (-1 : ℤ) ^ (n + k) *
    (((n + k + 1).choose (2 * k + 1) + (n + k).choose (2 * k + 1) : ℕ) : ℤ) *
    (k.choose t : ℤ) * (a + 2) ^ (k - t)

/-- Explicit definition of `shiftedChebyshevIntCoeff`. -/
theorem shiftedChebyshevIntCoeff_def (a : ℤ) (t n : ℕ) :
    shiftedChebyshevIntCoeff a t n =
      ∑ k ∈ Finset.Icc t n, (-1 : ℤ) ^ (n + k) *
        (((n + k + 1).choose (2 * k + 1) + (n + k).choose (2 * k + 1) : ℕ) : ℤ) *
        (k.choose t : ℤ) * (a + 2) ^ (k - t) := by rfl

/-- Complex coercion of `shiftedChebyshevIntCoeff a t n` equals $[X^t]\,to_n((X + a + 2)/4)$. -/
theorem cast_shiftedChebyshevIntCoeff (a : ℤ) (t n : ℕ) :
    ((modifiedChebyshev ℂ n).comp ((X + C (a : ℂ) + 2) * C (1 / 4 : ℂ))).coeff t =
      (shiftedChebyshevIntCoeff a t n : ℂ) := by
  have h := cast_coeff_modifiedChebyshev_shift_rat (a : ℚ) n t
  rw [Rat.cast_intCast] at h
  rw [h, coeff_modifiedChebyshev_shift_intCast_eq_sum_Icc a n t, shiftedChebyshevIntCoeff_def]
  simp

end PentagonalAndTriangularSeries

/-! ### 2. Formal `a = 1` Factorization and Theorem 2.2 -/

section TheoremTwoTwo

/-- Analytic `a = 1` factorization on the open unit disk $\|q\| < 1$:
$(q^3; q^3)_\infty U_t(1, q) = \sum_{n \ge 0} ([X^t]\,to_n((X + 3)/4)) q^{\binom{n+1}{2}}$. -/
theorem tprod_one_sub_pow_three_mul_macMahonSeries_one (t : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    (∏' m : ℕ, (1 - q ^ (3 * (m + 1)))) * macMahonSeries 1 t q =
      ∑' n : ℕ, (shiftedChebyshevIntCoeff 1 t n : ℂ) * q ^ (n * (n + 1) / 2) := by
  have h1 : (1 : ℤ) ∈ macMahonParamSet := abs_le_two_iff_mem_macMahonParamSet.mp (by norm_num)
  have hq3 : ‖q ^ 3‖ < 1 := TauCeti.norm_pow_lt_one hq (by decide)
  have hfac : ∀ m : ℕ,
      (1 + (1 : ℂ) * q ^ (m + 1) + q ^ (2 * (m + 1))) * (1 - q ^ (m + 1)) =
        1 - q ^ (3 * (m + 1)) := fun m ↦ by
    rw [show q ^ (2 * (m + 1)) = (q ^ (m + 1)) ^ 2 by rw [mul_comm, pow_mul],
      show q ^ (3 * (m + 1)) = (q ^ (m + 1)) ^ 3 by rw [mul_comm, pow_mul]]; ring
  have hm3 : Multipliable (fun m : ℕ ↦ 1 - q ^ (3 * (m + 1))) :=
    (ModularForm.multipliable_one_sub_pow hq3).congr fun m ↦ by rw [← pow_mul]
  have hne3 : (∏' m : ℕ, (1 - q ^ (3 * (m + 1)))) ≠ 0 := by
    rw [show (∏' m : ℕ, (1 - q ^ (3 * (m + 1)))) = ∏' m : ℕ, (1 - (q ^ 3) ^ (m + 1)) from
      tprod_congr fun m ↦ by rw [pow_mul]]
    exact TauCeti.tprod_one_sub_pow_ne_zero hq3
  have hth := macMahonSeries_eq_tprod_inv_mul_tsum_coeff_modifiedChebyshev_of_mem h1 t hq
  simp only [Int.cast_one] at hth
  have hpinv : (∏' m : ℕ, ((1 + (1 : ℂ) * q ^ (m + 1) + q ^ (2 * (m + 1))) *
        (1 - q ^ (m + 1)))⁻¹) = (∏' m : ℕ, (1 - q ^ (3 * (m + 1))))⁻¹ := by
    rw [← hm3.tprod_inv₀ hne3]; exact tprod_congr fun m ↦ by rw [hfac m]
  rw [hth, hpinv, ← mul_assoc, mul_inv_cancel₀ hne3, one_mul]
  refine tsum_congr fun n ↦ ?_
  have hc := cast_shiftedChebyshevIntCoeff 1 t n; simp only [Int.cast_one] at hc; rw [hc]

/-- Formal `a = 1` power-series factorization in $\mathbb{Z}\llbracket X \rrbracket$:
$(X^3; X^3)_\infty \cdot \sum_{n \ge 0} \mathrm{MO}(1, t; n) X^n =
\sum_{n \ge 0} ([X^t]\,to_n((X+3)/4)) X^{\binom{n+1}{2}}$. -/
theorem expand_three_pentagonalSeries_mul_macMahonPowerSeries_one (t : ℕ) :
    PowerSeries.expand 3 (by decide) (PowerSeries.pentagonalSeries ℤ) *
        macMahonPowerSeries ℤ 1 t =
      triangularSeries (shiftedChebyshevIntCoeff 1 t) := by
  have h1 : (1 : ℤ) ∈ macMahonParamSet := abs_le_two_iff_mem_macMahonParamSet.mp (by norm_num)
  refine PowerSeries.ext fun k ↦ ?_
  have hC := eq_of_hasSum_pow_unitDisk
    (c := fun k ↦ (((PowerSeries.expand 3 (by decide) (PowerSeries.pentagonalSeries ℤ) *
      macMahonPowerSeries ℤ 1 t).coeff k : ℤ) : ℂ))
    (d := fun k ↦ (((triangularSeries (shiftedChebyshevIntCoeff 1 t)).coeff k : ℤ) : ℂ))
    (g := fun q ↦ (∏' m : ℕ, (1 - q ^ (3 * (m + 1)))) * macMahonSeries 1 t q)
    (fun {q} hq ↦ hasSum_powerSeries_mul (hasSum_expand_pentagonalSeries (by decide) hq)
      (by simpa [macMahonCoeff_def] using hasSum_macMahonCoeff h1 t hq))
    (fun {q} hq ↦ by
      rw [tprod_one_sub_pow_three_mul_macMahonSeries_one t hq]
      have hs := (summable_norm_coeff_modifiedChebyshev_shift_mul_pow_triangular (1 : ℂ) t hq)
      refine hasSum_triangularSeries ((hs.of_norm.congr fun n ↦ ?_).hasSum)
      have hc := cast_shiftedChebyshevIntCoeff 1 t n; simp only [Int.cast_one] at hc; rw [hc])
    k
  exact_mod_cast hC

private lemma triangular_mod_three (m : ℕ) :
    m * (m + 1) / 2 % 3 = if m % 3 = 1 then 1 else 0 := by
  have h2 := Nat.mul_div_cancel' (Nat.even_mul_succ_self m).two_dvd
  set k := m / 3
  rcases (by omega : m = 3 * k ∨ m = 3 * k + 1 ∨ m = 3 * k + 2) with hm | hm | hm
  · have hmul : 2 * (m * (m + 1) / 2) = 3 * (k * (3 * k + 1)) := by rw [h2, hm]; ring
    rw [ite_eq_right (by omega : m % 3 ≠ 1)]; omega
  · have hmul : 2 * (m * (m + 1) / 2) = 3 * (3 * k * k + 3 * k) + 2 := by rw [h2, hm]; ring
    rw [ite_eq_left (by omega : m % 3 = 1)]; omega
  · have hmul : 2 * (m * (m + 1) / 2) = 3 * ((3 * k + 2) * (k + 1)) := by rw [h2, hm]; ring
    rw [ite_eq_right (by omega : m % 3 ≠ 1)]; omega

/-- **Theorem 2.2 (`\label{MO3n+2}`, `main.tex` lines 173–180)**: for every $t, n \in \mathbb{N}$,
$\mathrm{MO}(1, t; 3n + 2) = 0$. -/
theorem macMahonCoeff_one_three_mul_add_two (t n : ℕ) : macMahonCoeff 1 t (3 * n + 2) = 0 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hcoeff := congrArg (PowerSeries.coeff (3 * n + 2))
      (expand_three_pentagonalSeries_mul_macMahonPowerSeries_one t)
    have hrhs : (triangularSeries (shiftedChebyshevIntCoeff 1 t)).coeff (3 * n + 2) = 0 :=
      coeff_triangularSeries_eq_zero _ fun m hm ↦ by
        have ht := triangular_mod_three m; split_ifs at ht <;> omega
    rw [hrhs, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦
        (PowerSeries.expand 3 (by decide) (PowerSeries.pentagonalSeries ℤ)).coeff i *
          (macMahonPowerSeries ℤ 1 t).coeff j),
      Finset.sum_range_succ'] at hcoeff
    have htail : ∑ k ∈ Finset.range (3 * n + 2),
        (PowerSeries.expand 3 (by decide) (PowerSeries.pentagonalSeries ℤ)).coeff (k + 1) *
          (macMahonPowerSeries ℤ 1 t).coeff (3 * n + 2 - (k + 1)) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      by_cases hdvd : 3 ∣ (k + 1)
      · obtain ⟨d, hd⟩ := hdvd
        have hklt : k < 3 * n + 2 := Finset.mem_range.mp hk
        rw [show 3 * n + 2 - (k + 1) = 3 * (n - d) + 2 by omega, ← macMahonCoeff_def,
          ih (n - d) (by omega), mul_zero]
      · rw [PowerSeries.coeff_expand, ite_eq_right hdvd, zero_mul]
    have h0 : (PowerSeries.pentagonalSeries ℤ).coeff 0 = 1 := by
      simpa [pentagonal_def] using PowerSeries.coeff_pentagonalSeries_pentagonal ℤ 0
    rw [htail, zero_add, PowerSeries.coeff_expand, ite_eq_left (dvd_zero 3), Nat.zero_div,
      h0, one_mul, Nat.sub_zero, ← macMahonCoeff_def] at hcoeff
    exact hcoeff

end TheoremTwoTwo

/-! ### 3. Lemma 3.1, Analytic Theorem 1.1, and Theorem 3.1 -/

section LemmaThreeOneAndApplications

private lemma tsum_mul_pow_div_one_sub_eq_tsum_pow_div_one_sub_sq {w : ℂ} (hw : ‖w‖ < 1) :
    (∑' n : ℕ, ((n + 1 : ℕ) : ℂ) * w ^ (n + 1) / (1 - w ^ (n + 1))) =
      ∑' m : ℕ, w ^ (m + 1) / (1 - w ^ (m + 1)) ^ 2 := by
  have h1 : (∑' n : ℕ, ((n + 1 : ℕ) : ℂ) * w ^ (n + 1) / (1 - w ^ (n + 1))) =
      lambertMoment 1 w := by
    rw [lambertMoment_def]; exact tsum_congr fun n ↦ by rw [pow_one]
  rw [h1, ← macMahonSeries_neg_two_one_eq_lambertMoment hw, macMahonSeries_one]
  refine tsum_congr fun m ↦ ?_
  rw [macMahonTerm_def, show 1 + (-2 : ℂ) * w ^ (m + 1) + w ^ (2 * (m + 1)) =
    (1 - w ^ (m + 1)) ^ 2 by rw [mul_comm 2 (m + 1), pow_mul]; ring]

private lemma summable_norm_pentagonal_ball {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℤ ↦ r ^ pentagonal (-n)) :=
  ((Equiv.ofInjective _ (pentagonal_injective.comp neg_injective)).summable_iff).mpr
    ((summable_geometric_of_lt_one hr0 hr1).comp_injective Subtype.val_injective)

/-- Base logarithmic-derivative pentagonal identity on the open unit disk $\|w\| < 1$:
$$\sum_{n=1}^\infty \frac{w^n}{(1 - w^n)^2} =
  \frac{1}{(w; w)_\infty} \sum_{n \in \mathbb{Z}} (-1)^{n - 1} \omega(n)\, w^{\omega(n)},$$
where $\omega(n) = n(3n + 1)/2 = \mathrm{pentagonal}(-n)$. -/
theorem tsum_pow_div_one_sub_sq_eq_inv_tprod_mul_pentagonal {w : ℂ} (hw : ‖w‖ < 1) :
    (∑' n : ℕ, w ^ (n + 1) / (1 - w ^ (n + 1)) ^ 2) =
      (∏' m : ℕ, (1 - w ^ (m + 1)))⁻¹ *
        ∑' n : ℤ, (-1 : ℂ) ^ (n - 1) * ((n * (3 * n + 1) / 2 : ℤ) : ℂ) *
          w ^ pentagonal (-n) := by
  let P : ℂ → ℂ := fun z ↦ ∏' m : ℕ, (1 - z ^ (m + 1))
  have hPne : P w ≠ 0 := TauCeti.tprod_one_sub_pow_ne_zero hw
  have h1w : ∀ m : ℕ, 1 - w ^ (m + 1) ≠ 0 := fun m h0 ↦ by
    have h1 : ‖w ^ (m + 1)‖ = 1 := by rw [← sub_eq_zero.mp h0, norm_one]
    rw [norm_pow] at h1
    exact (pow_lt_one₀ (norm_nonneg w) hw (Nat.succ_ne_zero m)).ne h1
  have hld_term : ∀ m : ℕ,
      logDeriv (fun z : ℂ ↦ 1 - z ^ (m + 1)) w =
        -(((m + 1 : ℕ) : ℂ) * w ^ m) / (1 - w ^ (m + 1)) := fun m ↦ by
    rw [logDeriv_apply]
    have hd : HasDerivAt (fun z : ℂ ↦ 1 - z ^ (m + 1)) (-(((m + 1 : ℕ) : ℂ) * w ^ m)) w := by
      simpa using (hasDerivAt_pow (m + 1) w).const_sub (1 : ℂ)
    rw [hd.deriv]
  have hld_sum : Summable (fun m : ℕ ↦ logDeriv (fun z : ℂ ↦ 1 - z ^ (m + 1)) w) := by
    have hbase : Summable (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) * ‖w‖ ^ m / (1 - ‖w‖)) := by
      have hg := (hasSum_coe_mul_geometric_of_norm_lt_one (r := ‖w‖)
        (by simpa [Real.norm_of_nonneg (norm_nonneg w)] using hw)).summable
      have h1 : Summable (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) * ‖w‖ ^ m) :=
        (hg.add (summable_geometric_of_lt_one (norm_nonneg w) hw)).congr fun m ↦ by
          push_cast; ring
      simpa only [div_eq_mul_inv] using h1.mul_right (1 - ‖w‖)⁻¹
    refine (hbase.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ ?_).of_norm
    rw [hld_term m, norm_div, norm_neg, norm_mul, Complex.norm_natCast, norm_pow]
    have hden : 1 - ‖w‖ ≤ ‖1 - w ^ (m + 1)‖ := by
      have htri := norm_sub_norm_le (1 : ℂ) (w ^ (m + 1))
      rw [norm_one, norm_pow] at htri
      have hpow : ‖w‖ ^ (m + 1) ≤ ‖w‖ := pow_le_of_le_one (norm_nonneg w) hw.le (Nat.succ_ne_zero m)
      linarith
    exact div_le_div_of_nonneg_left (by positivity) (sub_pos.mpr hw) hden
  have hld := logDeriv_tprod_eq_tsum (f := fun m (z : ℂ) ↦ 1 - z ^ (m + 1)) Metric.isOpen_ball
    (by simpa [Metric.mem_ball, dist_zero_right] using hw) h1w
    (fun m ↦ ((differentiable_const (1 : ℂ)).sub (differentiable_pow (m + 1))).differentiableOn)
    hld_sum ModularForm.multipliableLocallyUniformlyOn_one_sub_pow hPne
  have hLHS : w * deriv P w =
      -P w * ∑' m : ℕ, w ^ (m + 1) / (1 - w ^ (m + 1)) ^ 2 := by
    have hdp : deriv P w = P w * logDeriv P w := by rw [logDeriv_apply]; field_simp [hPne]
    have hneg_sum : (∑' m : ℕ, w * logDeriv (fun z ↦ 1 - z ^ (m + 1)) w) =
        -∑' m : ℕ, w ^ (m + 1) / (1 - w ^ (m + 1)) ^ 2 := by
      rw [← tsum_mul_pow_div_one_sub_eq_tsum_pow_div_one_sub_sq hw, ← tsum_neg]
      exact tsum_congr fun m ↦ by rw [hld_term m, pow_succ]; ring
    rw [hdp]; change w * (P w * logDeriv (fun z ↦ ∏' m : ℕ, (1 - z ^ (m + 1))) w) = _
    rw [hld, ← mul_assoc, mul_comm w (P w), mul_assoc, ← tsum_mul_left, hneg_sum]; ring
  set r : ℝ := (‖w‖ + 1) / 2
  have hr0 : 0 < r := by positivity
  have hwr : ‖w‖ < r := by dsimp [r]; linarith
  have hr1 : r < 1 := by dsimp [r]; linarith
  let G : ℤ → ℂ → ℂ := fun n z ↦ (-1 : ℂ) ^ n * z ^ pentagonal (-n)
  have hderiv := Complex.hasSum_deriv_of_summable_norm (F := G)
    (u := fun n : ℤ ↦ r ^ pentagonal (-n)) (summable_norm_pentagonal_ball hr0.le hr1)
    (fun n ↦ ((differentiable_pow _).const_mul _).differentiableOn)
    (Metric.isOpen_ball (x := (0 : ℂ)) (ε := r))
    (fun n z hz ↦ by
      rw [Metric.mem_ball, dist_zero_right] at hz
      simp only [G, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg z) hz.le _)
    (by simpa [Metric.mem_ball, dist_zero_right] using hwr)
  have hP_eq : P =ᶠ[𝓝 w] fun z : ℂ ↦ ∑' n : ℤ, G n z := by
    filter_upwards [(Metric.isOpen_ball (x := (0 : ℂ)) (ε := 1)).mem_nhds
      (by simpa [Metric.mem_ball, dist_zero_right] using hw)] with z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    dsimp only [P, G]; rw [← (Complex.hasSum_pentagonal_add hz).tsum_eq]
    exact tsum_congr fun n ↦ by rw [pentagonal_neg_eq_toNat_div]
  rw [← hP_eq.deriv_eq] at hderiv
  have hRHS : w * deriv P w =
      ∑' n : ℤ, (-1 : ℂ) ^ n * ((n * (3 * n + 1) / 2 : ℤ) : ℂ) * w ^ pentagonal (-n) := by
    refine (hderiv.mul_left w).tsum_eq.symm.trans (tsum_congr fun n ↦ ?_)
    have hd : HasDerivAt (G n)
        ((-1 : ℂ) ^ n * ((pentagonal (-n) : ℂ) * w ^ (pentagonal (-n) - 1))) w :=
      (hasDerivAt_pow _ w).const_mul _
    rw [hd.deriv]
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [pentagonal_def]
    · have hpos : 1 ≤ pentagonal (-n) := Nat.pos_of_ne_zero fun h ↦
        hn0 (neg_eq_zero.mp (pentagonal_injective (by simpa [pentagonal_def] using h)))
      have hcast : ((pentagonal (-n) : ℕ) : ℂ) = ((n * (3 * n + 1) / 2 : ℤ) : ℂ) := by
        exact_mod_cast natCast_pentagonal_neg n
      rw [hcast, show w * ((-1 : ℂ) ^ n * (((n * (3 * n + 1) / 2 : ℤ) : ℂ) *
          w ^ (pentagonal (-n) - 1))) = (-1 : ℂ) ^ n * ((n * (3 * n + 1) / 2 : ℤ) : ℂ) *
          (w ^ (pentagonal (-n) - 1) * w) by ring,
        ← pow_succ, Nat.sub_add_cancel hpos]
  have heq : P w * ∑' m : ℕ, w ^ (m + 1) / (1 - w ^ (m + 1)) ^ 2 =
      ∑' n : ℤ, (-1 : ℂ) ^ (n - 1) * ((n * (3 * n + 1) / 2 : ℤ) : ℂ) *
        w ^ pentagonal (-n) := by
    have hneg : -(w * deriv P w) = P w * ∑' m : ℕ, w ^ (m + 1) / (1 - w ^ (m + 1)) ^ 2 := by
      rw [hLHS]; ring
    rw [← hneg, hRHS, ← tsum_neg]
    refine tsum_congr fun n ↦ ?_
    rw [show (-1 : ℂ) ^ (n - 1) = -((-1 : ℂ) ^ n) by
      rw [sub_eq_add_neg, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]; norm_num]; ring
  rw [← heq, ← mul_assoc, inv_mul_cancel₀ hPne, one_mul]

/-- **Lemma 3.1 (`\label{Lm1}`, `main.tex` lines 189–206)**: for all $\|q\| < 1$,
$$\sum_{n=1}^\infty \frac{q^{3n}}{(1 - q^{3n})^2} =
  \frac{1}{(q^3; q^3)_\infty}
  \sum_{n \in \mathbb{Z}} (-1)^{n - 1} \omega(n)\, q^{3 \omega(n)},$$
where $\omega(n) = n(3n + 1)/2 = \mathrm{pentagonal}(-n)$. -/
theorem tsum_pow_three_div_one_sub_sq_eq_inv_tprod_mul_pentagonal {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, q ^ (3 * (n + 1)) / (1 - q ^ (3 * (n + 1))) ^ 2) =
      (∏' m : ℕ, (1 - q ^ (3 * (m + 1))))⁻¹ *
        ∑' n : ℤ, (-1 : ℂ) ^ (n - 1) * ((n * (3 * n + 1) / 2 : ℤ) : ℂ) *
          q ^ (3 * pentagonal (-n)) := by
  have h := tsum_pow_div_one_sub_sq_eq_inv_tprod_mul_pentagonal
    (TauCeti.norm_pow_lt_one hq (by decide : 3 ≠ 0))
  simpa only [← pow_mul] using h

/-- Formal power-series counterpart of Lemma 3.1 in
$\mathbb{Z}\llbracket X \rrbracket$:
$$(X^3; X^3)_\infty \cdot \sum_{k \ge 1} \sigma_1(k)\, X^{3k} =
  -\sum_{n \in \mathbb{Z}} (-1)^n \mathrm{pentagonal}(n)\, X^{3\,\mathrm{pentagonal}(n)}.$$ -/
theorem expand_three_pentagonalSeries_mul_sigma_eq_weighted :
    PowerSeries.expand 3 (by decide) (PowerSeries.pentagonalSeries ℤ) *
        PowerSeries.expand 3 (by decide)
          (PowerSeries.mk fun k ↦ if k = 0 then (0 : ℤ) else (σ 1 k : ℤ)) =
      -PowerSeries.expand 3 (by decide) pentagonalWeightedSeries := by
  let S : PowerSeries ℤ := PowerSeries.mk fun k ↦ if k = 0 then (0 : ℤ) else (σ 1 k : ℤ)
  have h1 : PowerSeries.pentagonalSeries ℤ * S = -pentagonalWeightedSeries := by
    refine PowerSeries.ext fun k ↦ ?_
    have hC := eq_of_hasSum_pow_unitDisk
      (c := fun k ↦ (((PowerSeries.pentagonalSeries ℤ * S).coeff k : ℤ) : ℂ))
      (d := fun k ↦ ((((-pentagonalWeightedSeries).coeff k : ℤ) : ℂ)))
      (g := fun q ↦ (∏' m : ℕ, (1 - q ^ (m + 1))) *
        ∑' m : ℕ, q ^ (m + 1) / (1 - q ^ (m + 1)) ^ 2)
      (fun {q} hq ↦ by
        have hlam : lambertMoment 1 q = ∑' m : ℕ, q ^ (m + 1) / (1 - q ^ (m + 1)) ^ 2 := by
          rw [← macMahonSeries_neg_two_one_eq_lambertMoment hq, macMahonSeries_one]
          refine tsum_congr fun m ↦ ?_
          rw [macMahonTerm_def, show 1 + (-2 : ℂ) * q ^ (m + 1) + q ^ (2 * (m + 1)) =
            (1 - q ^ (m + 1)) ^ 2 by rw [mul_comm 2 (m + 1), pow_mul]; ring]
        have hS : HasSum (fun k : ℕ ↦ (S.coeff k : ℂ) * q ^ k)
            (∑' m : ℕ, q ^ (m + 1) / (1 - q ^ (m + 1)) ^ 2) := by
          rw [← hlam]
          refine (hasSum_lambertMomentSeries 1 hq).congr_fun fun k ↦ ?_
          rw [coeff_lambertMomentSeries_eq_sigma]; dsimp only [S]; rw [PowerSeries.coeff_mk]
          rcases eq_or_ne k 0 with rfl | hk0; · simp
          · rw [ite_eq_right hk0, Int.cast_natCast]
        exact hasSum_powerSeries_mul (hasSum_pentagonalSeries hq) hS)
      (fun {q} hq ↦ by
        rw [tsum_pow_div_one_sub_sq_eq_inv_tprod_mul_pentagonal hq, ← mul_assoc,
          mul_inv_cancel₀ (TauCeti.tprod_one_sub_pow_ne_zero hq), one_mul]
        refine hasSum_of_injective_range (pentagonal_injective.comp neg_injective)
          (fun k hk ↦ ?_) ?_
        · have hk' : k ∉ Set.range pentagonal := fun ⟨n, hn⟩ ↦ hk ⟨-n, by simpa using hn⟩
          rw [map_neg, coeff_pentagonalWeightedSeries_eq_zero hk', neg_zero, Int.cast_zero,
            zero_mul]
        · have hmaj : Summable (fun k : ℕ ↦ (k : ℝ) * ‖q‖ ^ k) :=
            (hasSum_coe_mul_geometric_of_norm_lt_one (r := ‖q‖)
              (by simpa [Real.norm_of_nonneg (norm_nonneg q)] using hq)).summable
          have hsub : Summable (fun n : ℤ ↦ (pentagonal (-n) : ℝ) * ‖q‖ ^ pentagonal (-n)) :=
            ((Equiv.ofInjective _
              (pentagonal_injective.comp neg_injective)).summable_iff).mpr
              (hmaj.comp_injective Subtype.val_injective)
          have hsumZ : Summable (fun n : ℤ ↦
              (-1 : ℂ) ^ (n - 1) * ((n * (3 * n + 1) / 2 : ℤ) : ℂ) *
                q ^ pentagonal (-n)) := by
            refine (hsub.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_).of_norm
            rw [norm_mul, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, norm_pow]
            have hcast : ‖((n * (3 * n + 1) / 2 : ℤ) : ℂ)‖ = (pentagonal (-n) : ℝ) := by
              rw [← natCast_pentagonal_neg n, Int.cast_natCast, Complex.norm_natCast]
            rw [hcast]
          refine hsumZ.hasSum.congr_fun fun n ↦ ?_
          rw [map_neg, Function.comp_apply, coeff_pentagonalWeightedSeries_pentagonal,
            Int.cast_neg, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
            Int.natAbs_neg, ← neg_one_zpow_eq_natAbs, natCast_pentagonal_neg n,
            show (-1 : ℂ) ^ (n - 1) = -((-1 : ℂ) ^ n) by
              rw [sub_eq_add_neg, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]; norm_num]; ring)
      k
    exact_mod_cast hC
  simpa only [map_mul, map_neg] using congrArg (PowerSeries.expand 3 (by decide)) h1

/-- **Analytic proof of Theorem 1.1 (`\label{ThmU2(1,q)}`, `main.tex` lines 208–238)**: derived
directly from Theorem 2.1 (`a = 1, t = 2`), the modulo-$3$ closed forms of
$[X^2]\,to_n((X+3)/4)$ in `CyclotomicChebyshev`, and Lemma 3.1. -/
theorem macMahonSeries_one_two_analytic {q : ℂ} (hq : ‖q‖ < 1) :
    macMahonSeries 1 2 q = ∑' n : ℕ, q ^ (3 * (n + 1)) / (1 - q ^ (3 * (n + 1))) ^ 2 := by
  have hq3 : ‖q ^ 3‖ < 1 := TauCeti.norm_pow_lt_one hq (by decide)
  have hne3 : (∏' m : ℕ, (1 - q ^ (3 * (m + 1)))) ≠ 0 := by
    rw [show (∏' m : ℕ, (1 - q ^ (3 * (m + 1)))) = ∏' m : ℕ, (1 - (q ^ 3) ^ (m + 1)) from
      tprod_congr fun m ↦ by rw [pow_mul]]
    exact TauCeti.tprod_one_sub_pow_ne_zero hq3
  have hfac := tprod_one_sub_pow_three_mul_macMahonSeries_one 2 hq
  let e : ℤ → ℕ := fun k ↦ match k with
    | Int.ofNat j => 3 * j
    | Int.negSucc j => 3 * j + 2
  have he_inj : Function.Injective e := fun a b hab ↦ by
    cases a <;> cases b <;> dsimp only [e] at hab <;> first | omega | (congr 1; omega)
  have hcast_eq : ∀ n : ℕ, (shiftedChebyshevIntCoeff 1 2 n : ℂ) =
      ((((modifiedChebyshev ℚ n).comp ((X + C 3) * C (1 / 4 : ℚ))).coeff 2 : ℚ) : ℂ) := fun n ↦ by
    rw [← cast_shiftedChebyshevIntCoeff 1 2 n, show (C ((1 : ℤ) : ℂ)) = C ((1 : ℚ) : ℂ) by simp,
      cast_coeff_modifiedChebyshev_shift_rat 1 n 2]
    congr 2; rw [show (X + C (1 : ℚ) + 2 : ℚ[X]) = X + C 3 by rw [map_one, map_ofNat]; ring]
  have hzero : ∀ n : ℕ, n ∉ Set.range e →
      (shiftedChebyshevIntCoeff 1 2 n : ℂ) * q ^ (n * (n + 1) / 2) = 0 := fun n hn ↦ by
    have h0 : n % 3 ≠ 0 := fun h ↦ hn ⟨Int.ofNat (n / 3), by change 3 * (n / 3) = n; omega⟩
    have h2 : n % 3 ≠ 2 := fun h ↦ hn ⟨Int.negSucc (n / 3), by change 3 * (n / 3) + 2 = n; omega⟩
    rw [show n = 3 * (n / 3) + 1 by omega, hcast_eq,
      coeff_two_modifiedChebyshev_add_three_div_four_three_mul_add_one, Rat.cast_zero, zero_mul]
  have hcomp : ∀ k : ℤ,
      (shiftedChebyshevIntCoeff 1 2 (e k) : ℂ) * q ^ (e k * (e k + 1) / 2) =
        (-1 : ℂ) ^ (k - 1) * ((k * (3 * k + 1) / 2 : ℤ) : ℂ) *
          q ^ (3 * pentagonal (-k)) := fun k ↦ by
    cases k with
    | ofNat j =>
      dsimp only [e]; rw [Int.ofNat_eq_natCast, hcast_eq,
        coeff_two_modifiedChebyshev_add_three_div_four_three_mul j]
      have hexp : 3 * j * (3 * j + 1) / 2 = 3 * pentagonal (-(j : ℤ)) := by
        have h1 := Nat.mul_div_cancel' (Nat.even_mul_succ_self (3 * j)).two_dvd
        have h2 := two_mul_natCast_pentagonal_neg (j : ℤ)
        have h3 : 2 * (3 * pentagonal (-(j : ℤ))) = 3 * j * (3 * j + 1) := by zify; linarith
        omega
      have hval : (((j : ℤ) * (3 * (j : ℤ) + 1) / 2 : ℤ) : ℂ) =
          (j : ℂ) * (3 * (j : ℂ) + 1) / 2 := by
        have h2 : (2 : ℤ) * ((j : ℤ) * (3 * (j : ℤ) + 1) / 2) =
            (j : ℤ) * (3 * (j : ℤ) + 1) := by
          rw [← natCast_pentagonal_neg, two_mul_natCast_pentagonal_neg]
        have h2C := congrArg (Int.cast (R := ℂ)) h2
        push_cast at h2C; linear_combination h2C / 2
      rw [hexp, hval]; push_cast; ring
    | negSucc j =>
      dsimp only [e]; rw [Int.negSucc_eq, hcast_eq,
        coeff_two_modifiedChebyshev_add_three_div_four_three_mul_add_two j]
      have hexp :
          (3 * j + 2) * (3 * j + 2 + 1) / 2 = 3 * pentagonal (-(-((j : ℤ) + 1))) := by
        have h1 := Nat.mul_div_cancel' (Nat.even_mul_succ_self (3 * j + 2)).two_dvd
        have h2 := two_mul_natCast_pentagonal_neg (-((j : ℤ) + 1))
        have h3 : 2 * (3 * pentagonal (-(-((j : ℤ) + 1)))) =
            (3 * j + 2) * (3 * j + 2 + 1) := by zify; linarith
        omega
      have hval : ((-((j : ℤ) + 1) * (3 * (-((j : ℤ) + 1)) + 1) / 2 : ℤ) : ℂ) =
          ((j : ℂ) + 1) * (3 * (j : ℂ) + 2) / 2 := by
        have h2 : (2 : ℤ) * (-((j : ℤ) + 1) * (3 * (-((j : ℤ) + 1)) + 1) / 2) =
            (-((j : ℤ) + 1)) * (3 * (-((j : ℤ) + 1)) + 1) := by
          rw [← natCast_pentagonal_neg, two_mul_natCast_pentagonal_neg]
        have h2C := congrArg (Int.cast (R := ℂ)) h2
        push_cast at h2C; linear_combination h2C / 2
      have hsign : (-1 : ℂ) ^ (-((j : ℤ) + 1) - 1) = (-1 : ℂ) ^ (j : ℤ) := by
        rw [show -((j : ℤ) + 1) - 1 = -(j : ℤ) - 2 by ring, sub_eq_add_neg,
          zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), show (-1 : ℂ) ^ (-2 : ℤ) = 1 by norm_num,
          mul_one, zpow_neg, ← inv_zpow, inv_neg, inv_one]
      rw [hexp, hval, hsign]; push_cast; ring
  have hsN : Summable (fun n : ℕ ↦ (shiftedChebyshevIntCoeff 1 2 n : ℂ) * q ^ (n * (n + 1) / 2)) :=
    ((summable_norm_coeff_modifiedChebyshev_shift_mul_pow_triangular (1 : ℂ) 2 hq).of_norm).congr
      fun n ↦ by
        have hc := cast_shiftedChebyshevIntCoeff 1 2 n; simp only [Int.cast_one] at hc; rw [hc]
  have hsZ : HasSum (fun k : ℤ ↦ (-1 : ℂ) ^ (k - 1) * ((k * (3 * k + 1) / 2 : ℤ) : ℂ) *
        q ^ (3 * pentagonal (-k)))
      (∑' n : ℕ, (shiftedChebyshevIntCoeff 1 2 n : ℂ) * q ^ (n * (n + 1) / 2)) := by
    have hsub : HasSum (fun x : Set.range e ↦
        (shiftedChebyshevIntCoeff 1 2 x : ℂ) * q ^ ((x : ℕ) * ((x : ℕ) + 1) / 2))
        (∑' n : ℕ, (shiftedChebyshevIntCoeff 1 2 n : ℂ) * q ^ (n * (n + 1) / 2)) :=
      (hasSum_subtype_iff_of_support_subset fun n hn ↦ by
        by_contra hnot; exact hn (hzero n hnot)).mpr hsN.hasSum
    exact (((Equiv.ofInjective e he_inj).hasSum_iff).mpr hsub).congr_fun fun k ↦ (hcomp k).symm
  rw [tsum_pow_three_div_one_sub_sq_eq_inv_tprod_mul_pentagonal hq, hsZ.tsum_eq, ← hfac,
    ← mul_assoc, inv_mul_cancel₀ hne3, one_mul]

private lemma three_dvd_shiftedChebyshevIntCoeff_one_three (r : ℕ) :
    (3 : ℤ) ∣ shiftedChebyshevIntCoeff 1 3 (3 * r + 1) := by
  rw [shiftedChebyshevIntCoeff_def]
  refine Finset.dvd_sum fun k hk ↦ ?_
  rcases eq_or_lt_of_le (Finset.mem_Icc.mp hk).1 with rfl | hk4
  · have hbinQ := choose_add_choose_eq_mul_div (3 * r + 1) 3
    have h7 : 7 * ((3 * r + 5).choose 7 + (3 * r + 4).choose 7) =
        3 * (2 * r + 1) * (3 * r + 4).choose 6 := by
      have hq : (7 : ℚ) * (((3 * r + 5).choose 7 + (3 * r + 4).choose 7 : ℕ) : ℚ) =
          3 * (2 * (r : ℚ) + 1) * ((3 * r + 4).choose 6 : ℚ) := by
        have h1 : (2 * ((3 * r + 1 : ℕ) : ℚ) + 1) = 3 * (2 * (r : ℚ) + 1) := by push_cast; ring
        rw [show 3 * r + 1 + 3 + 1 = 3 * r + 5 by omega,
          show 3 * r + 1 + 3 = 3 * r + 4 by omega,
          show 2 * 3 + 1 = 7 by norm_num, show 2 * 3 = 6 by norm_num, h1] at hbinQ
        push_cast at hbinQ ⊢; linarith
      exact_mod_cast hq
    have hdvd_nat : 3 ∣ ((3 * r + 5).choose 7 + (3 * r + 4).choose 7) :=
      (show Nat.Coprime 3 7 by decide).dvd_of_dvd_mul_left
        ⟨(2 * r + 1) * (3 * r + 4).choose 6, by linarith⟩
    have hdvd_int : (3 : ℤ) ∣ (((3 * r + 1 + 3 + 1).choose (2 * 3 + 1) +
        (3 * r + 1 + 3).choose (2 * 3 + 1) : ℕ) : ℤ) := by
      simpa [show 3 * r + 1 + 3 + 1 = 3 * r + 5 by omega,
        show 3 * r + 1 + 3 = 3 * r + 4 by omega] using Int.natCast_dvd_natCast.mpr hdvd_nat
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hdvd_int _) _) _
  · have hpow : (3 : ℤ) ∣ ((1 : ℤ) + 2) ^ (k - 3) := by
      rw [show (1 : ℤ) + 2 = 3 by norm_num]; exact dvd_pow_self 3 (by omega)
    exact dvd_mul_of_dvd_right hpow _

/-- **Theorem 3.1 (`\label{MO3n+1}`, `main.tex` lines 245–267, divisibility form)**: for every
$n \in \mathbb{N}$, $3 \mid \mathrm{MO}(1, 3; 3n + 1)$. -/
theorem dvd_macMahonCoeff_one_three_three_mul_add_one (n : ℕ) :
    (3 : ℤ) ∣ macMahonCoeff 1 3 (3 * n + 1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hcoeff := congrArg (PowerSeries.coeff (3 * n + 1))
      (expand_three_pentagonalSeries_mul_macMahonPowerSeries_one 3)
    have hrhs_dvd :
        (3 : ℤ) ∣ (triangularSeries (shiftedChebyshevIntCoeff 1 3)).coeff (3 * n + 1) := by
      by_cases hex : ∃ m : ℕ, m * (m + 1) / 2 = 3 * n + 1
      · obtain ⟨m, hm⟩ := hex
        have ht := triangular_mod_three m
        have hmod : m % 3 = 1 := by
          split_ifs at ht with h1
          · exact h1
          · omega
        rw [← hm, coeff_triangularSeries_triangular, show m = 3 * (m / 3) + 1 by omega]
        exact three_dvd_shiftedChebyshevIntCoeff_one_three (m / 3)
      · rw [coeff_triangularSeries_eq_zero _ fun m hm ↦ hex ⟨m, hm⟩]; exact dvd_zero 3
    have h0 : (PowerSeries.pentagonalSeries ℤ).coeff 0 = 1 := by
      simpa [pentagonal_def] using PowerSeries.coeff_pentagonalSeries_pentagonal ℤ 0
    rw [PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦
        (PowerSeries.expand 3 (by decide) (PowerSeries.pentagonalSeries ℤ)).coeff i *
          (macMahonPowerSeries ℤ 1 3).coeff j),
      Finset.sum_range_succ', PowerSeries.coeff_expand, ite_eq_left (dvd_zero 3), Nat.zero_div,
      h0, one_mul, Nat.sub_zero, ← macMahonCoeff_def] at hcoeff
    have htail_dvd : (3 : ℤ) ∣ ∑ k ∈ Finset.range (3 * n + 1),
        (PowerSeries.expand 3 (by decide) (PowerSeries.pentagonalSeries ℤ)).coeff (k + 1) *
          (macMahonPowerSeries ℤ 1 3).coeff (3 * n + 1 - (k + 1)) := by
      refine Finset.dvd_sum fun k hk ↦ ?_
      by_cases hdvd : 3 ∣ (k + 1)
      · obtain ⟨d, hd⟩ := hdvd
        have hklt : k < 3 * n + 1 := Finset.mem_range.mp hk
        rw [show 3 * n + 1 - (k + 1) = 3 * (n - d) + 1 by omega, ← macMahonCoeff_def]
        exact dvd_mul_of_dvd_right (ih (n - d) (by omega)) _
      · rw [PowerSeries.coeff_expand, ite_eq_right hdvd, zero_mul]; exact dvd_zero 3
    rw [← hcoeff] at hrhs_dvd
    exact (dvd_add_right htail_dvd).mp hrhs_dvd

/-- **Theorem 3.1 (`\label{MO3n+1}`, `main.tex` lines 245–267, congruence form)**: for every
$n \in \mathbb{N}$, $\mathrm{MO}(1, 3; 3n + 1) \equiv 0 \pmod 3$. -/
theorem macMahonCoeff_one_three_three_mul_add_one_modEq (n : ℕ) :
    macMahonCoeff 1 3 (3 * n + 1) ≡ 0 [ZMOD 3] :=
  Int.modEq_zero_iff_dvd.mpr (dvd_macMahonCoeff_one_three_three_mul_add_one n)

end LemmaThreeOneAndApplications

end Papers.arxiv_2409_20400

end
