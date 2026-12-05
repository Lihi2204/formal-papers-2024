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

public import PaperLib.NumberTheory.ModularForms.JacobiTheta.JordanKronecker
public import PaperLib.NumberTheory.ModularForms.JacobiTheta.TripleProductExt
public import Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable
public import Papers.arxiv_2409_20400.Defs

import Mathlib.Analysis.Calculus.LogDerivUniformlyOn
import TauCeti.Analysis.SpecialFunctions.QPochhammer
import TauCeti.Topology.Algebra.InfiniteSum.NatInt

/-!
# Section 7 Theta Functions and Lambert-Series Identities for $U_1(a, q)$

Unit-disk and upper half-plane Jacobi theta functions $\theta_2, \theta_3$, together with the
Section 7 Lambert-series, pentagonal logarithmic-derivative, and cubic theta-quotient identities
for $U_1(0, q)$, $U_1(1, q)$, and $U_1(-1, q)$ from `main.tex`
(lines 513–541).

## Main declarations

- `thetaThreeSeries`, `thetaThreeUpper`, `thetaThreeUpper_eq_jacobiTheta_two_mul`,
  `thetaThreeSeries_neg_eq_tprod_div`, `thetaThreeSeries_ne_zero`: unit-disk and upper half-plane
  theta function $\theta_3(q) = \sum_{n \in \mathbb{Z}} q^{n^2}$.
- `thetaTwoUpper`, `thetaTwoProdSeries`, `thetaTwoProdSeries_qParam_eq`: upper half-plane theta
  function $\theta_2(q) = \sum_{n \in \mathbb{Z}} q^{(n + 1/2)^2}$ and its unit-disk product
  $\theta_2(q)\theta_2(q^3)$.
- `macMahonSeries_zero_one`, `macMahonUpper_zero_one`: Jacobi's two-squares identity
  $U_1(0, q) = (\theta_3(q)^2 - 1)/4$ (`line 516` and `Lemma 7.1(1)`).
- `macMahonSeries_one_one_eq_lambert_mod_three`,
  `macMahonSeries_one_one_eq_pentagonal_logDeriv`: mod-$3$ Lambert representation and pentagonal
  logarithmic-derivative formula for $U_1(1, q)$ (`lines 518–526`).
- `one_add_two_mul_macMahonSeries_neg_one_one`, `macMahonSeries_neg_one_one_eq_cubic_theta`:
  bilateral Lambert representation and cubic theta quotient for $U_1(-1, q)$ (`lines 530–541`).

## Source correspondence

- `main.tex` (`arXiv:2409.20400v1`), Section 7 (lines 513–541):
  - Line 514: `thetaThreeSeries`, `thetaThreeUpper`, `thetaTwoUpper`, `thetaTwoProdSeries`.
  - Line 516 & Lemma 7.1(1) (`\label{basecases}`, line 562): `macMahonSeries_zero_one`,
    `macMahonUpper_zero_one`.
  - Lines 518–526: `macMahonSeries_one_one_eq_lambert_mod_three`,
    `macMahonSeries_one_one_eq_pentagonal_logDeriv`.
  - Lines 530–541: `one_add_two_mul_macMahonSeries_neg_one_one`,
    `macMahonSeries_neg_one_one_eq_cubic_theta`.

## Formalization Notes

None in lines 513–541 (the line 551 bilateral-index erratum is documented and formalized in
`Papers.arxiv_2409_20400.ThetaAltFormulas`, and the line 568 denominator typo is documented and
formalized in `Papers.arxiv_2409_20400.ThetaBaseCases`).
-/

public noncomputable section

open UpperHalfPlane hiding I
open Complex Real Filter
open scoped Topology

namespace Papers.arxiv_2409_20400

/-! ### Unit-Disk and Upper Half-Plane Jacobi Theta Functions -/

/-- Jacobi's unit-disk theta function $\theta_3(q) = \sum_{n \in \mathbb{Z}} q^{n^2}$. -/
def thetaThreeSeries (q : ℂ) : ℂ := ∑' n : ℤ, q ^ (n ^ 2).toNat

/-- Explicit definition of `thetaThreeSeries`. -/
theorem thetaThreeSeries_def (q : ℂ) : thetaThreeSeries q = ∑' n : ℤ, q ^ (n ^ 2).toNat := (rfl)

@[simp] theorem thetaThreeSeries_zero : thetaThreeSeries 0 = 1 := by
  rw [thetaThreeSeries, tsum_eq_single (0 : ℤ)]
  · simp
  · intro n hn
    have hpos : 0 < n ^ 2 := sq_pos_iff.mpr hn
    exact zero_pow (by omega)

/-- Infinite-product representation $\theta_3(q) = (q^2; q^2)_\infty (-q; q^2)_\infty^2$ on
$\|q\| < 1$. -/
theorem thetaThreeSeries_eq_tprod {q : ℂ} (hq : ‖q‖ < 1) :
    thetaThreeSeries q =
      (∏' n : ℕ, (1 - q ^ (2 * (n + 1)))) * ∏' n : ℕ, (1 + q ^ (2 * n + 1)) ^ 2 :=
  Complex.tsum_pow_sq_int_eq_tprod hq

private lemma tprod_one_add_pow_odd_sq {q : ℂ} (hq : ‖q‖ < 1) :
    (∏' n : ℕ, (1 + q ^ (2 * n + 1)) ^ 2) = (∏' n : ℕ, (1 + q ^ (2 * n + 1))) ^ 2 := by
  have h := TauCeti.multipliable_one_add_pow_odd hq
  simpa only [sq] using h.tprod_mul h

/-- Euler-product quotient $\theta_3(-q) = \frac{(q; q)_\infty}{(-q; q)_\infty}$ on $\|q\| < 1$. -/
theorem thetaThreeSeries_neg_eq_tprod_div {q : ℂ} (hq : ‖q‖ < 1) :
    thetaThreeSeries (-q) =
      (∏' n : ℕ, (1 - q ^ (n + 1))) / ∏' n : ℕ, (1 + q ^ (n + 1)) := by
  have hnq : ‖-q‖ < 1 := by simpa using hq
  have hprod_ne : (∏' n : ℕ, (1 + q ^ (n + 1))) ≠ 0 := fun h0 ↦ by
    have h1 := TauCeti.tprod_one_add_pow_mul_tprod_one_sub_pow_odd hq
    rw [h0, zero_mul] at h1; exact zero_ne_one h1
  rw [eq_div_iff hprod_ne, thetaThreeSeries_eq_tprod hnq, tprod_one_add_pow_odd_sq hnq]
  have heven : (∏' n : ℕ, (1 - (-q) ^ (2 * (n + 1)))) = ∏' n : ℕ, (1 - (q ^ 2) ^ (n + 1)) :=
    tprod_congr fun n ↦ by rw [pow_mul, neg_sq]
  have hodd : (∏' n : ℕ, (1 + (-q) ^ (2 * n + 1))) = ∏' n : ℕ, (1 - q ^ (2 * n + 1)) :=
    tprod_congr fun n ↦ by
      have hp : (-q) ^ (2 * n + 1) = -(q ^ (2 * n + 1)) := by
        rw [pow_succ, pow_succ, pow_mul, pow_mul, neg_sq]; ring
      rw [hp, sub_eq_add_neg]
  rw [heven, hodd, TauCeti.tprod_one_sub_pow_eq_tprod_one_sub_pow_odd_mul hq]
  have h1 := TauCeti.tprod_one_add_pow_mul_tprod_one_sub_pow_odd hq
  calc (∏' n : ℕ, (1 - (q ^ 2) ^ (n + 1))) * (∏' n : ℕ, (1 - q ^ (2 * n + 1))) ^ 2 *
        ∏' n : ℕ, (1 + q ^ (n + 1))
      = ((∏' n : ℕ, (1 - q ^ (2 * n + 1))) * ∏' n : ℕ, (1 - (q ^ 2) ^ (n + 1))) *
          ((∏' n : ℕ, (1 + q ^ (n + 1))) * ∏' n : ℕ, (1 - q ^ (2 * n + 1))) := by ring
    _ = (∏' n : ℕ, (1 - q ^ (2 * n + 1))) * ∏' n : ℕ, (1 - (q ^ 2) ^ (n + 1)) := by
          rw [h1, mul_one]

/-- Nonvanishing $\theta_3(q) \neq 0$ on the open unit disk $\|q\| < 1$. -/
theorem thetaThreeSeries_ne_zero {q : ℂ} (hq : ‖q‖ < 1) : thetaThreeSeries q ≠ 0 := by
  have hnq : ‖-q‖ < 1 := by simpa using hq
  have h := thetaThreeSeries_neg_eq_tprod_div hnq
  rw [neg_neg] at h
  rw [h]
  refine div_ne_zero (TauCeti.tprod_one_sub_pow_ne_zero hnq) fun h0 ↦ ?_
  have h1 := TauCeti.tprod_one_add_pow_mul_tprod_one_sub_pow_odd hnq
  rw [h0, zero_mul] at h1; exact zero_ne_one h1

/-- Upper half-plane lift $\tau \mapsto \theta_3(e^{2\pi i \tau})$. -/
def thetaThreeUpper (τ : ℍ) : ℂ := thetaThreeSeries (Function.Periodic.qParam 1 τ)

/-- Explicit definition of `thetaThreeUpper`. -/
theorem thetaThreeUpper_def (τ : ℍ) :
    thetaThreeUpper τ = thetaThreeSeries (Function.Periodic.qParam 1 τ) := (rfl)

/-- Agreement $\theta_3(e^{2\pi i \tau}) = \text{jacobiTheta}(2\tau)$ on $\mathbb{H}$. -/
theorem thetaThreeUpper_eq_jacobiTheta_two_mul (τ : ℍ) :
    thetaThreeUpper τ = jacobiTheta (2 * (τ : ℂ)) := by
  rw [thetaThreeUpper, thetaThreeSeries, jacobiTheta]
  refine tsum_congr fun n ↦ ?_
  rw [Function.Periodic.qParam, ← Complex.exp_nat_mul]
  congr 1
  have hcast : (((n ^ 2).toNat : ℕ) : ℂ) = (n : ℂ) ^ 2 := by
    have hn : ((n ^ 2).toNat : ℤ) = n ^ 2 := Int.toNat_of_nonneg (sq_nonneg n)
    exact_mod_cast hn
  rw [hcast]; push_cast; ring

/-- Upper half-plane theta function
$\theta_2(e^{2\pi i \tau}) = \sum_{n \in \mathbb{Z}} e^{2\pi i (n + 1/2)^2 \tau}$. -/
def thetaTwoUpper (τ : ℍ) : ℂ :=
  ∑' n : ℤ, cexp (2 * π * I * ((n : ℂ) + 1 / 2) ^ 2 * (τ : ℂ))

/-- Explicit definition of `thetaTwoUpper`. -/
theorem thetaTwoUpper_def (τ : ℍ) :
    thetaTwoUpper τ = ∑' n : ℤ, cexp (2 * π * I * ((n : ℂ) + 1 / 2) ^ 2 * (τ : ℂ)) := (rfl)

/-- Unit-disk product series representing $\theta_2(q)\theta_2(q^3)$ without fractional powers:
$q \Bigl(\sum_{n \in \mathbb{Z}} q^{n(n+1)}\Bigr)\Bigl(\sum_{m \in \mathbb{Z}} q^{3m(m+1)}\Bigr)$.
-/
def thetaTwoProdSeries (q : ℂ) : ℂ :=
  q * (∑' n : ℤ, q ^ (n * (n + 1)).toNat) * ∑' m : ℤ, q ^ (3 * (m * (m + 1)).toNat)

/-- Explicit definition of `thetaTwoProdSeries`. -/
theorem thetaTwoProdSeries_def (q : ℂ) :
    thetaTwoProdSeries q =
      q * (∑' n : ℤ, q ^ (n * (n + 1)).toNat) * ∑' m : ℤ, q ^ (3 * (m * (m + 1)).toNat) := (rfl)

@[simp] theorem thetaTwoProdSeries_zero : thetaTwoProdSeries 0 = 0 := by
  simp [thetaTwoProdSeries]

/-- Agreement of `thetaTwoProdSeries (qParam 1 τ)` with $\theta_2(q)\theta_2(q^3)$ on $\mathbb{H}$.
-/
theorem thetaTwoProdSeries_qParam_eq (τ : ℍ) :
    thetaTwoProdSeries (Function.Periodic.qParam 1 τ) =
      thetaTwoUpper τ * thetaTwoUpper ⟨3 * (τ : ℂ), by
        simpa [Complex.mul_im] using mul_pos (by norm_num : (0 : ℝ) < 3) τ.im_pos⟩ := by
  rw [thetaTwoProdSeries, thetaTwoUpper, thetaTwoUpper]
  have h1 : ∀ n : ℤ, cexp (2 * π * I * ((n : ℂ) + 1 / 2) ^ 2 * (τ : ℂ)) =
      cexp (π * I * (τ : ℂ) / 2) * Function.Periodic.qParam 1 τ ^ (n * (n + 1)).toNat := fun n ↦ by
    rw [Function.Periodic.qParam, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    have hcast : (((n * (n + 1)).toNat : ℕ) : ℂ) = (n : ℂ) * ((n : ℂ) + 1) := by
      have hn : ((n * (n + 1)).toNat : ℤ) = n * (n + 1) :=
        Int.toNat_of_nonneg (Int.mul_add_one_nonneg_and_dvd n).1
      exact_mod_cast hn
    rw [hcast]; push_cast; ring
  have h3 : ∀ m : ℤ, cexp (2 * π * I * ((m : ℂ) + 1 / 2) ^ 2 * (3 * (τ : ℂ))) =
      cexp (3 * π * I * (τ : ℂ) / 2) *
        Function.Periodic.qParam 1 τ ^ (3 * (m * (m + 1)).toNat) := fun m ↦ by
    rw [Function.Periodic.qParam, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    have hcast : (((m * (m + 1)).toNat : ℕ) : ℂ) = (m : ℂ) * ((m : ℂ) + 1) := by
      have hm : ((m * (m + 1)).toNat : ℤ) = m * (m + 1) :=
        Int.toNat_of_nonneg (Int.mul_add_one_nonneg_and_dvd m).1
      exact_mod_cast hm
    push_cast [hcast]; ring
  simp_rw [h1, h3, tsum_mul_left]
  have hpref : cexp (π * I * (τ : ℂ) / 2) * cexp (3 * π * I * (τ : ℂ) / 2) =
      Function.Periodic.qParam 1 τ := by
    rw [← Complex.exp_add, Function.Periodic.qParam]; congr 1; push_cast; ring
  calc Function.Periodic.qParam 1 τ *
        (∑' n : ℤ, Function.Periodic.qParam 1 τ ^ (n * (n + 1)).toNat) *
        (∑' m : ℤ, Function.Periodic.qParam 1 τ ^ (3 * (m * (m + 1)).toNat))
      = (cexp (π * I * (τ : ℂ) / 2) * cexp (3 * π * I * (τ : ℂ) / 2)) *
          (∑' n : ℤ, Function.Periodic.qParam 1 τ ^ (n * (n + 1)).toNat) *
          (∑' m : ℤ, Function.Periodic.qParam 1 τ ^ (3 * (m * (m + 1)).toNat)) := by rw [hpref]
    _ = (cexp (π * I * (τ : ℂ) / 2) *
          ∑' n : ℤ, Function.Periodic.qParam 1 τ ^ (n * (n + 1)).toNat) *
        (cexp (3 * π * I * (τ : ℂ) / 2) *
          ∑' m : ℤ, Function.Periodic.qParam 1 τ ^ (3 * (m * (m + 1)).toNat)) := by ring

/-! ### Line 516 & Lemma 7.1(1): $U_1(0, q) = (\theta_3(q)^2 - 1) / 4$ -/

private lemma one_add_zpow_ne_zero_of_norm_lt_one {w : ℂ} (hw0 : 0 < ‖w‖) (hw1 : ‖w‖ < 1)
    (n : ℤ) : 1 - (-1 : ℂ) * w ^ n ≠ 0 := by
  rw [neg_mul, one_mul, sub_neg_eq_add]
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · intro h0
    have hnorm := congrArg norm (eq_neg_of_add_eq_zero_right h0)
    rw [norm_zpow, norm_neg, norm_one] at hnorm
    have hgt : 1 < ‖w‖ ^ n := by
      rw [show n = -((-n).toNat : ℤ) by omega, zpow_neg, zpow_natCast,
        one_lt_inv₀ (pow_pos hw0 _)]
      exact pow_lt_one₀ hw0.le hw1 (by omega)
    linarith
  · norm_num
  · intro h0
    have hnorm := congrArg norm (eq_neg_of_add_eq_zero_right h0)
    rw [norm_zpow, norm_neg, norm_one] at hnorm
    have hlt : ‖w‖ ^ n < 1 := by
      rw [show n = (n.toNat : ℤ) by omega, zpow_natCast]
      exact pow_lt_one₀ hw0.le hw1 (by omega)
    linarith

private lemma tsum_int_split_zero {f : ℤ → ℂ} (hf : Summable f) :
    (∑' n : ℤ, f n) = f 0 + (∑' m : ℕ, f ((m + 1 : ℕ) : ℤ)) + ∑' m : ℕ, f (-(m + 1 : ℕ) : ℤ) := by
  have hpos : Summable fun m : ℕ ↦ f (m : ℤ) := hf.comp_injective fun _ _ h ↦ Int.ofNat_inj.mp h
  have hneg : Summable fun m : ℕ ↦ f (-(m + 1 : ℕ) : ℤ) :=
    hf.comp_injective (i := fun m : ℕ ↦ (-(m + 1 : ℕ) : ℤ)) fun _ _ h ↦ by dsimp only at h; omega
  have h1 := hf.hasSum.nat_add_neg_add_one.tsum_eq
  rw [show (fun m : ℕ ↦ f (m : ℤ) + f (-((m : ℤ) + 1))) =
      fun m : ℕ ↦ f (m : ℤ) + f (-(m + 1 : ℕ) : ℤ) by ext m; simp,
    hpos.tsum_add hneg, hpos.tsum_eq_zero_add] at h1
  simpa only [Nat.cast_zero] using h1.symm

/-- **Line 516 & Lemma 7.1(1)**: for $\|q\| < 1$,
$$U_1(0, q) = \sum_{n \ge 1} \frac{q^n}{1 + q^{2n}} = \frac{\theta_3(q)^2 - 1}{4}.$$ -/
theorem macMahonSeries_zero_one {q : ℂ} (hq : ‖q‖ < 1) :
    macMahonSeries 0 1 q = (thetaThreeSeries q ^ 2 - 1) / 4 := by
  rcases eq_or_ne q 0 with rfl | hqne
  · simp [macMahonSeries_one]
  have hq0 : 0 < ‖q‖ := norm_pos_iff.mpr hqne
  have hq2_0 : 0 < ‖q ^ 2‖ := by rw [norm_pow]; exact pow_pos hq0 2
  have hq2_lt_q : ‖q ^ 2‖ < ‖q‖ := by rw [norm_pow, sq]; nlinarith
  have hq2_1 : ‖q ^ 2‖ < 1 := hq2_lt_q.trans hq
  have hcq := one_add_zpow_ne_zero_of_norm_lt_one hq2_0 hq2_1
  have hsum := Complex.summable_zpow_div_one_sub_mul_zpow hq2_0 hq2_lt_q hq
    (by norm_num : (-1 : ℂ) ≠ 0)
  have hjk := Complex.tsum_jordan_kronecker hq2_0 hq2_lt_q hq (by norm_num : (-1 : ℂ) ≠ 0) hcq
  have hlhs : (∑' n : ℤ, q ^ n / (1 - (-1 : ℂ) * (q ^ 2) ^ n)) =
      1 / 2 + 2 * macMahonSeries 0 1 q := by
    rw [tsum_int_split_zero hsum, macMahonSeries_one]
    have h0 : q ^ (0 : ℤ) / (1 - (-1 : ℂ) * (q ^ 2) ^ (0 : ℤ)) = 1 / 2 := by norm_num
    have hpos : ∀ m : ℕ, q ^ ((m + 1 : ℕ) : ℤ) / (1 - (-1 : ℂ) * (q ^ 2) ^ ((m + 1 : ℕ) : ℤ)) =
        macMahonTerm 0 q (m + 1) := fun m ↦ by
      rw [macMahonTerm_def, zpow_natCast, zpow_natCast, neg_mul, one_mul, sub_neg_eq_add,
        zero_mul, add_zero, ← pow_mul]
    have hneg : ∀ m : ℕ, q ^ (-(m + 1 : ℕ) : ℤ) / (1 - (-1 : ℂ) * (q ^ 2) ^ (-(m + 1 : ℕ) : ℤ)) =
        macMahonTerm 0 q (m + 1) := fun m ↦ by
      have hqm : q ^ (m + 1) ≠ 0 := pow_ne_zero _ hqne
      have hden : 1 + (q ^ (m + 1)) ^ 2 ≠ 0 := by
        have h := one_add_mul_pow_add_pow_two_mul_ne_zero_of_mem_macMahonParamSet
          (a := 0) (by simp) hq (Nat.succ_pos m)
        simpa only [Int.cast_zero, zero_mul, add_zero, mul_comm 2 (m + 1), pow_mul] using h
      rw [macMahonTerm_def, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, neg_mul, one_mul,
        sub_neg_eq_add, zero_mul, add_zero, ← pow_mul, mul_comm 2 (m + 1), pow_mul]
      set x : ℂ := q ^ (m + 1)
      field_simp [hqm, hden]; rw [add_comm (x ^ 2), div_self hden]
    rw [h0, tsum_congr hpos, tsum_congr hneg]; ring
  have hnum : TauCeti.qTheta (q ^ 2) (-1 * q) = (∏' n : ℕ, (1 + q ^ (2 * n + 1))) ^ 2 := by
    have h := JacobiTheta.qTheta_sq_neg_mul hq (1 : ℂ)
    simp only [mul_one, inv_one, ← sq] at h
    rw [neg_one_mul, h, tprod_one_add_pow_odd_sq hq]
  have heuler : (∏' n : ℕ, (1 + (q ^ 2) ^ (n + 1))) * (∏' n : ℕ, (1 - q ^ (2 * n + 1))) *
      (∏' n : ℕ, (1 + q ^ (2 * n + 1))) = 1 := by
    rw [mul_assoc, TauCeti.tprod_one_sub_pow_odd_mul_tprod_one_add_pow_odd hq,
      TauCeti.tprod_one_add_pow_mul_tprod_one_sub_pow_odd hq2_1]
  have hden_ne : (∏' n : ℕ, (1 + (q ^ 2) ^ (n + 1))) * (∏' n : ℕ, (1 - q ^ (2 * n + 1))) ≠ 0 :=
    fun h0 ↦ by rw [h0, zero_mul] at heuler; exact zero_ne_one heuler
  have hθ : thetaThreeSeries q =
      (∏' n : ℕ, (1 - (q ^ 2) ^ (n + 1))) * (∏' n : ℕ, (1 + q ^ (2 * n + 1))) ^ 2 := by
    rw [thetaThreeSeries_eq_tprod hq, tprod_one_add_pow_odd_sq hq]
    exact congrArg (· * _) (tprod_congr fun n ↦ by rw [pow_mul])
  rw [hlhs, hnum, TauCeti.qTheta_neg_one hq2_1, TauCeti.qTheta_sq_self hq] at hjk
  have hrhs : (∏' n : ℕ, (1 - (q ^ 2) ^ (n + 1))) ^ 2 * (∏' n : ℕ, (1 + q ^ (2 * n + 1))) ^ 2 /
      (2 * (∏' n : ℕ, (1 + (q ^ 2) ^ (n + 1))) ^ 2 * (∏' n : ℕ, (1 - q ^ (2 * n + 1))) ^ 2) =
      thetaThreeSeries q ^ 2 / 2 := by
    rw [hθ]
    have hden_sq : 2 * (∏' n : ℕ, (1 + (q ^ 2) ^ (n + 1))) ^ 2 *
        (∏' n : ℕ, (1 - q ^ (2 * n + 1))) ^ 2 ≠ 0 := by
      convert mul_ne_zero (two_ne_zero (α := ℂ)) (pow_ne_zero 2 hden_ne) using 1; ring
    rw [div_eq_div_iff hden_sq two_ne_zero]
    calc (∏' n : ℕ, (1 - (q ^ 2) ^ (n + 1))) ^ 2 * (∏' n : ℕ, (1 + q ^ (2 * n + 1))) ^ 2 * 2
        = (∏' n : ℕ, (1 - (q ^ 2) ^ (n + 1))) ^ 2 * (∏' n : ℕ, (1 + q ^ (2 * n + 1))) ^ 2 * 2 *
            (((∏' n : ℕ, (1 + (q ^ 2) ^ (n + 1))) * (∏' n : ℕ, (1 - q ^ (2 * n + 1))) *
              (∏' n : ℕ, (1 + q ^ (2 * n + 1)))) ^ 2) := by rw [heuler, one_pow, mul_one]
      _ = ((∏' n : ℕ, (1 - (q ^ 2) ^ (n + 1))) * (∏' n : ℕ, (1 + q ^ (2 * n + 1))) ^ 2) ^ 2 *
            (2 * (∏' n : ℕ, (1 + (q ^ 2) ^ (n + 1))) ^ 2 *
              (∏' n : ℕ, (1 - q ^ (2 * n + 1))) ^ 2) := by ring
  rw [hrhs] at hjk
  linear_combination hjk / 2

/-- Upper half-plane form of Lemma 7.1(1):
$U_1(0, e^{2\pi i \tau}) = (\theta_3(e^{2\pi i \tau})^2 - 1)/4$. -/
theorem macMahonUpper_zero_one (τ : ℍ) :
    macMahonUpper 0 1 τ = (thetaThreeUpper τ ^ 2 - 1) / 4 := by
  rw [macMahonUpper_apply, thetaThreeUpper_def]
  exact macMahonSeries_zero_one (Function.Periodic.norm_qParam_lt_one one_pos τ.im_pos)

/-! ### Lines 518–526: Mod-$3$ Lambert Series and Pentagonal Log-Derivative for $U_1(1, q)$ -/

private lemma summable_geom_mod_three {q : ℂ} (hq : ‖q‖ < 1) (r : ℕ) (hr : 1 ≤ r) :
    Summable fun p : ℕ × ℕ ↦ q ^ ((3 * p.1 + r) * (p.2 + 1)) := by
  have hprod : Summable fun p : ℕ × ℕ ↦ ‖q‖ ^ p.1 * ‖q‖ ^ p.2 :=
    (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_of_nonneg
      (summable_geometric_of_lt_one (norm_nonneg q) hq)
      (fun _ ↦ by positivity) (fun _ ↦ by positivity)
  refine (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun ⟨k, j⟩ ↦ ?_) hprod).of_norm
  rw [norm_pow, ← pow_add]
  exact pow_le_pow_of_le_one (norm_nonneg q) hq.le (by nlinarith)

private lemma tsum_geom_mod_three_row {q : ℂ} (hq : ‖q‖ < 1) {r : ℕ} (hr : 1 ≤ r) (k : ℕ) :
    (∑' j : ℕ, q ^ ((3 * k + r) * (j + 1))) = q ^ (3 * k + r) / (1 - q ^ (3 * k + r)) := by
  have hlt : ‖q ^ (3 * k + r)‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
  rw [div_eq_mul_inv, ← ((hasSum_geometric_of_norm_lt_one hlt).mul_left _).tsum_eq]
  exact tsum_congr fun j ↦ by rw [← pow_mul, mul_add, mul_one, pow_add, mul_comm]

private lemma summable_lambert_mod_three {q : ℂ} (hq : ‖q‖ < 1) {r : ℕ} (hr : 1 ≤ r) :
    Summable fun k : ℕ ↦ q ^ (3 * k + r) / (1 - q ^ (3 * k + r)) :=
  (summable_geom_mod_three hq r hr).prod.congr (tsum_geom_mod_three_row hq hr)

/-- **Lines 525–526**: mod-$3$ Lambert series representation of $U_1(1, q)$ on $\|q\| < 1$:
$$U_1(1, q) = \sum_{k = 0}^\infty \left(\frac{q^{3k+1}}{1 - q^{3k+1}} -
  \frac{q^{3k+2}}{1 - q^{3k+2}}\right).$$ -/
theorem macMahonSeries_one_one_eq_lambert_mod_three {q : ℂ} (hq : ‖q‖ < 1) :
    macMahonSeries 1 1 q =
      ∑' k : ℕ, (q ^ (3 * k + 1) / (1 - q ^ (3 * k + 1)) -
        q ^ (3 * k + 2) / (1 - q ^ (3 * k + 2))) := by
  have hs1 := summable_geom_mod_three hq 1 (by omega)
  have hs2 := summable_geom_mod_three hq 2 (by omega)
  have hcol : ∀ r : ℕ, 1 ≤ r → ∀ j : ℕ,
      (∑' k : ℕ, q ^ ((3 * k + r) * (j + 1))) =
        q ^ (r * (j + 1)) / (1 - q ^ (3 * (j + 1))) := fun r hr j ↦ by
    have hlt : ‖q ^ (3 * (j + 1))‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
    rw [div_eq_mul_inv, ← ((hasSum_geometric_of_norm_lt_one hlt).mul_left _).tsum_eq]
    exact tsum_congr fun k ↦ by rw [← pow_mul, ← pow_add]; congr 1; ring
  have hcol1 : Summable fun j : ℕ ↦ q ^ (1 * (j + 1)) / (1 - q ^ (3 * (j + 1))) :=
    hs1.prod_symm.prod.congr (hcol 1 (by omega))
  have hcol2 : Summable fun j : ℕ ↦ q ^ (2 * (j + 1)) / (1 - q ^ (3 * (j + 1))) :=
    hs2.prod_symm.prod.congr (hcol 2 (by omega))
  have h1 : (∑' k : ℕ, q ^ (3 * k + 1) / (1 - q ^ (3 * k + 1))) =
      ∑' j : ℕ, q ^ (1 * (j + 1)) / (1 - q ^ (3 * (j + 1))) := by
    simp_rw [← tsum_geom_mod_three_row hq (by omega : 1 ≤ 1), ← hcol 1 (by omega)]
    exact (hs1.tsum_comm (f := fun k j ↦ q ^ ((3 * k + 1) * (j + 1)))).symm
  have h2 : (∑' k : ℕ, q ^ (3 * k + 2) / (1 - q ^ (3 * k + 2))) =
      ∑' j : ℕ, q ^ (2 * (j + 1)) / (1 - q ^ (3 * (j + 1))) := by
    simp_rw [← tsum_geom_mod_three_row hq (by omega : 1 ≤ 2), ← hcol 2 (by omega)]
    exact (hs2.tsum_comm (f := fun k j ↦ q ^ ((3 * k + 2) * (j + 1)))).symm
  rw [(summable_lambert_mod_three hq (by omega)).tsum_sub
    (summable_lambert_mod_three hq (by omega)), h1, h2, ← hcol1.tsum_sub hcol2, macMahonSeries_one]
  refine tsum_congr fun j ↦ ?_
  have hne3 : 1 - q ^ (3 * (j + 1)) ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    have := congrArg norm h.symm; rw [norm_pow, norm_one] at this
    exact (pow_lt_one₀ (norm_nonneg q) hq (by omega)).ne this
  have hne2 : 1 + q ^ (j + 1) + (q ^ (j + 1)) ^ 2 ≠ 0 := by
    have h := one_add_mul_pow_add_pow_two_mul_ne_zero_of_mem_macMahonParamSet
      (a := 1) (by simp) hq (Nat.succ_pos j)
    simpa only [Int.cast_one, one_mul, mul_comm 2 (j + 1), pow_mul] using h
  rw [macMahonTerm_def, one_mul, one_mul]
  rw [show q ^ (3 * (j + 1)) = (q ^ (j + 1)) ^ 3 by rw [mul_comm, pow_mul]] at hne3 ⊢
  rw [show q ^ (2 * (j + 1)) = (q ^ (j + 1)) ^ 2 by rw [mul_comm, pow_mul]]
  set x : ℂ := q ^ (j + 1)
  field_simp [hne3, hne2]; ring

/-- **Lines 518–526**: pentagonal logarithmic-derivative formula for $U_1(1, q)$ on $\|q\| < 1$:
$$U_1(1, q) =
  \frac{\sum_{n \in \mathbb{Z}} (-1)^n\, n\, q^{\omega(n)}}
    {\sum_{n \in \mathbb{Z}} (-1)^n\, q^{\omega(n)}},$$
where $\omega(n) = n(3n + 1)/2$. -/
theorem macMahonSeries_one_one_eq_pentagonal_logDeriv {q : ℂ} (hq : ‖q‖ < 1) :
    macMahonSeries 1 1 q =
      (∑' n : ℤ, (-1 : ℂ) ^ n * (n : ℂ) * q ^ ((n * (3 * n + 1)).toNat / 2)) /
        ∑' n : ℤ, (-1 : ℂ) ^ n * q ^ ((n * (3 * n + 1)).toNat / 2) := by
  rcases eq_or_ne q 0 with rfl | hqne
  · have hden : (∑' n : ℤ, (-1 : ℂ) ^ n * (0 : ℂ) ^ ((n * (3 * n + 1)).toNat / 2)) = 1 := by
      rw [← Complex.tprod_one_sub_pow_eq_tsum_pentagonal_add (by simp)]; simp
    have hnum : (∑' n : ℤ, (-1 : ℂ) ^ n * (n : ℂ) *
        (0 : ℂ) ^ ((n * (3 * n + 1)).toNat / 2)) = 0 := by
      rw [show (fun n : ℤ ↦ (-1 : ℂ) ^ n * (n : ℂ) * (0 : ℂ) ^ ((n * (3 * n + 1)).toNat / 2)) =
          fun _ ↦ 0 by
        ext n; rcases eq_or_ne n 0 with rfl | hn
        · simp
        · have h2 := (Int.pentagonal_add_nonneg_and_dvd n).2.2
          have hge : 2 ≤ n * (3 * n + 1) := by
            rcases lt_or_gt_of_ne hn with hlt | hgt <;> nlinarith
          rw [zero_pow (by omega), mul_zero], tsum_zero]
    rw [hnum, hden, zero_div, macMahonSeries_one]; simp
  have hq3 : ‖q ^ 3‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  let U : Set ℂ := Metric.ball (1 : ℂ) (1 / 2)
  have hU_open : IsOpen U := Metric.isOpen_ball
  have h1U : (1 : ℂ) ∈ U := Metric.mem_ball_self (by norm_num)
  have hU_norm : ∀ ζ ∈ U, (1 / 2 : ℝ) < ‖ζ‖ ∧ ‖ζ‖ < 3 / 2 := fun ζ hζ ↦ by
    rw [Metric.mem_ball, dist_eq_norm] at hζ
    have h1 := norm_sub_norm_le 1 ζ; have h2 := norm_sub_norm_le ζ 1
    rw [norm_one] at h1 h2; rw [norm_sub_rev] at h1; constructor <;> linarith
  have hU_ne : ∀ ζ ∈ U, ζ ≠ 0 := fun ζ hζ ↦ norm_pos_iff.mp (by linarith [(hU_norm ζ hζ).1])
  let P₁ : ℂ → ℂ := fun ζ ↦ ∏' k : ℕ, (1 - (q ^ 3) ^ (k + 1) * (q⁻¹ * ζ))
  let P₂ : ℂ → ℂ := fun ζ ↦ ∏' k : ℕ, (1 - (q ^ 3) ^ (k + 1) * (q ^ 2 * ζ)⁻¹)
  let F_L : ℂ → ℂ := fun ζ ↦ (∏' k : ℕ, (1 - (q ^ 3) ^ (k + 1))) * (P₁ ζ * P₂ ζ)
  let F_R : ℂ → ℂ := fun ζ ↦ ∑' n : ℤ, (-1 : ℂ) ^ n * q ^ ((n * (3 * n + 1)).toNat / 2) * ζ ^ n
  have hEq : Set.EqOn F_L F_R U := fun ζ hζ ↦ by
    have hP1 : P₁ ζ = (1 - ζ * q ^ 2) * ∏' k : ℕ, (1 - (q ^ 3) ^ (k + 1) * (ζ * q ^ 2)) := by
      simpa only [P₁, show q ^ 3 * (q⁻¹ * ζ) = ζ * q ^ 2 by field_simp [hqne]] using
        TauCeti.tprod_one_sub_pow_mul_eq hq3 (q⁻¹ * ζ)
    have hP2 : P₂ ζ = ∏' k : ℕ, (1 - (q ^ 3) ^ (k + 1) * (ζ * q ^ 2)⁻¹) :=
      tprod_congr fun k ↦ by rw [mul_comm (q ^ 2) ζ]
    have hFL_eq : F_L ζ = (∏' k : ℕ, (1 - (q ^ 3) ^ (k + 1))) *
        TauCeti.qTheta (q ^ 3) (ζ * q ^ 2) := by
      dsimp only [F_L]; rw [TauCeti.qTheta_eq_mul_tprod_mul_tprod hq3, hP1, hP2]; ring
    rw [hFL_eq, Complex.mul_qTheta_eq_tsum hq3 (mul_ne_zero (hU_ne ζ hζ) (pow_ne_zero 2 hqne))]
    refine tsum_congr fun n ↦ ?_
    have h1 := (Int.mul_sub_one_nonneg_and_dvd n).2.2
    have h2 := (Int.pentagonal_add_nonneg_and_dvd n).2.2
    have hexp : (3 : ℤ) * (((n * (n - 1)).toNat / 2 : ℕ) : ℤ) + (2 : ℤ) * n =
        (((n * (3 * n + 1)).toNat / 2 : ℕ) : ℤ) := by linarith
    rw [mul_assoc, mul_zpow, ← zpow_natCast (q ^ 3), ← zpow_natCast q ((n * (3 * n + 1)).toNat / 2),
      ← zpow_natCast q 3, ← zpow_mul, ← zpow_natCast q 2, ← zpow_mul,
      mul_left_comm (q ^ _), ← zpow_add₀ hqne, show ((3 : ℕ) : ℤ) = 3 from rfl,
      show ((2 : ℕ) : ℤ) = 2 from rfl, hexp, ← mul_assoc]; ring
  have hgeom2 : Summable fun m : ℕ ↦ (2 : ℝ) ^ m * ‖q‖ ^ (m * m) := by
    obtain ⟨N, hN⟩ := eventually_atTop.mp <|
      (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq).eventually
        (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
    rw [← summable_nat_add_iff N]
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
      (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1))
    have hle : ‖q‖ ^ (k + N) ≤ 1 / 4 := hN (k + N) (by omega)
    calc (2 : ℝ) ^ (k + N) * ‖q‖ ^ ((k + N) * (k + N))
        = (2 * ‖q‖ ^ (k + N)) ^ (k + N) := by rw [pow_mul, mul_pow]
      _ ≤ (1 / 2 : ℝ) ^ (k + N) := pow_le_pow_left₀ (by positivity) (by linarith) _
      _ ≤ (1 / 2 : ℝ) ^ k := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hu : Summable fun n : ℤ ↦ (2 : ℝ) ^ n.natAbs * ‖q‖ ^ (n.natAbs * n.natAbs) := by
    rw [summable_int_iff_summable_nat_and_neg]; exact ⟨by simpa using hgeom2, by simpa using hgeom2⟩
  have hle_u : ∀ (n : ℤ) (ζ : ℂ), ζ ∈ U →
      ‖(-1 : ℂ) ^ n * q ^ ((n * (3 * n + 1)).toNat / 2) * ζ ^ n‖ ≤
        (2 : ℝ) ^ n.natAbs * ‖q‖ ^ (n.natAbs * n.natAbs) := fun n ζ hζ ↦ by
    rw [norm_mul, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, norm_pow, norm_zpow]
    have hζ_le : ‖ζ‖ ^ n ≤ (2 : ℝ) ^ n.natAbs := by
      obtain ⟨hlo, hhi⟩ := hU_norm ζ hζ
      rcases le_or_gt 0 n with hn | hn
      · have h1 : ‖ζ‖ ^ n = ‖ζ‖ ^ n.natAbs := by
          conv_lhs => rw [show n = (n.natAbs : ℤ) by omega]
          rw [zpow_natCast]
        rw [h1]; exact pow_le_pow_left₀ (by linarith) (by linarith) _
      · have h1 : ‖ζ‖ ^ n = (‖ζ‖⁻¹) ^ n.natAbs := by
          conv_lhs => rw [show n = -(n.natAbs : ℤ) by omega]
          rw [zpow_neg, zpow_natCast, ← inv_pow]
        rw [h1]
        exact pow_le_pow_left₀ (by positivity)
          ((inv_le_comm₀ (by linarith : (0 : ℝ) < ‖ζ‖) (by norm_num : (0 : ℝ) < 2)).mpr
            (by linarith)) _
    have hω_ge : n.natAbs * n.natAbs ≤ (n * (3 * n + 1)).toNat / 2 := by
      have h2 := (Int.pentagonal_add_nonneg_and_dvd n).2.2
      have hsq : (2 : ℤ) * ((n.natAbs * n.natAbs : ℕ) : ℤ) ≤ n * (3 * n + 1) := by
        rw [Nat.cast_mul]
        rcases le_or_gt 0 n with hn | hn
        · rw [Int.natAbs_of_nonneg hn]; nlinarith
        · rw [show (n.natAbs : ℤ) = -n by omega]; nlinarith
      exact_mod_cast (by linarith : ((n.natAbs * n.natAbs : ℕ) : ℤ) ≤
        (((n * (3 * n + 1)).toNat / 2 : ℕ) : ℤ))
    calc ‖q‖ ^ ((n * (3 * n + 1)).toNat / 2) * ‖ζ‖ ^ n
        ≤ ‖q‖ ^ (n.natAbs * n.natAbs) * (2 : ℝ) ^ n.natAbs :=
          mul_le_mul (pow_le_pow_of_le_one (norm_nonneg q) hq.le hω_ge) hζ_le
            (zpow_nonneg (norm_nonneg ζ) n) (by positivity)
      _ = (2 : ℝ) ^ n.natAbs * ‖q‖ ^ (n.natAbs * n.natAbs) := by ring
  have hFR_deriv : deriv F_R 1 =
      ∑' n : ℤ, (-1 : ℂ) ^ n * (n : ℂ) * q ^ ((n * (3 * n + 1)).toNat / 2) := by
    have hdiff : ∀ n : ℤ, DifferentiableOn ℂ
        (fun ζ : ℂ ↦ (-1 : ℂ) ^ n * q ^ ((n * (3 * n + 1)).toNat / 2) * ζ ^ n) U := fun n ζ hζ ↦
      ((differentiableAt_zpow.mpr (Or.inl (hU_ne ζ hζ))).const_mul _).differentiableWithinAt
    rw [← (Complex.hasSum_deriv_of_summable_norm hu hdiff hU_open hle_u h1U).tsum_eq]
    refine tsum_congr fun n ↦ ?_
    have hd := (hasDerivAt_zpow n (1 : ℂ) (Or.inl one_ne_zero)).const_mul
      ((-1 : ℂ) ^ n * q ^ ((n * (3 * n + 1)).toNat / 2))
    rw [hd.deriv, one_zpow, mul_one]; ring
  have hlogEq : logDeriv F_L 1 =
      (∑' n : ℤ, (-1 : ℂ) ^ n * (n : ℂ) * q ^ ((n * (3 * n + 1)).toNat / 2)) /
        ∑' n : ℤ, (-1 : ℂ) ^ n * q ^ ((n * (3 * n + 1)).toNat / 2) := by
    rw [logDeriv_apply, hEq h1U,
      (Filter.eventuallyEq_of_mem (hU_open.mem_nhds h1U) hEq).deriv_eq, hFR_deriv]
    exact congrArg (_ / ·) (tsum_congr fun n ↦ by simp)
  have hpow2 : ∀ k : ℕ, (q ^ 3) ^ (k + 1) * q⁻¹ = q ^ (3 * k + 2) := fun k ↦ by
    rw [← pow_mul, show 3 * (k + 1) = (3 * k + 2) + 1 by omega, pow_succ,
      mul_assoc, mul_inv_cancel₀ hqne, mul_one]
  have hpow1 : ∀ k : ℕ, (q ^ 3) ^ (k + 1) * (q ^ 2)⁻¹ = q ^ (3 * k + 1) := fun k ↦ by
    rw [← pow_mul, show 3 * (k + 1) = (3 * k + 1) + 2 by omega, pow_add,
      mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hqne), mul_one]
  have hne_pow : ∀ m : ℕ, 1 ≤ m → 1 - q ^ m ≠ 0 := fun m hm h0 ↦ by
    have := congrArg norm (sub_eq_zero.mp h0).symm; rw [norm_pow, norm_one] at this
    exact (pow_lt_one₀ (norm_nonneg q) hq (by omega)).ne this
  have hP1_ne : P₁ 1 ≠ 0 := TauCeti.tprod_one_sub_pow_mul_ne_zero hq3 fun k ↦ by
    rw [mul_one, hpow2]; exact hne_pow _ (by omega)
  have hP2_ne : P₂ 1 ≠ 0 := TauCeti.tprod_one_sub_pow_mul_ne_zero hq3 fun k ↦ by
    rw [mul_one, hpow1]; exact hne_pow _ (by omega)
  have hP1_diff : DifferentiableAt ℂ P₁ 1 :=
    (TauCeti.differentiableOn_tprod_one_sub_pow_mul (w := fun ζ : ℂ ↦ q⁻¹ * ζ) hU_open
      (differentiableOn_const (q ^ 3)) (fun _ _ ↦ hq3) (by fun_prop)).differentiableAt
      (hU_open.mem_nhds h1U)
  have hP2_diff : DifferentiableAt ℂ P₂ 1 :=
    (TauCeti.differentiableOn_tprod_one_sub_pow_mul (w := fun ζ : ℂ ↦ (q ^ 2 * ζ)⁻¹) hU_open
      (differentiableOn_const (q ^ 3)) (fun _ _ ↦ hq3) fun ζ hζ ↦
        ((differentiableAt_id.const_mul (q ^ 2)).inv
          (mul_ne_zero (pow_ne_zero 2 hqne) (hU_ne ζ hζ))).differentiableWithinAt).differentiableAt
      (hU_open.mem_nhds h1U)
  have hP1_ld : logDeriv P₁ 1 = ∑' k : ℕ, -(q ^ (3 * k + 2) / (1 - q ^ (3 * k + 2))) := by
    have hterm (k : ℕ) : logDeriv (fun ζ : ℂ ↦ 1 - (q ^ 3) ^ (k + 1) * (q⁻¹ * ζ)) 1 =
        -(q ^ (3 * k + 2) / (1 - q ^ (3 * k + 2))) := by
      have hfun : (fun ζ : ℂ ↦ 1 - (q ^ 3) ^ (k + 1) * (q⁻¹ * ζ)) =
          fun ζ : ℂ ↦ 1 - q ^ (3 * k + 2) * ζ := funext fun ζ ↦ by rw [← mul_assoc, hpow2]
      rw [hfun]
      have hd : HasDerivAt (fun ζ : ℂ ↦ 1 - q ^ (3 * k + 2) * ζ) (-(q ^ (3 * k + 2))) 1 := by
        simpa using ((hasDerivAt_id (1 : ℂ)).const_mul (q ^ (3 * k + 2))).const_sub 1
      rw [logDeriv_apply, hd.deriv, mul_one, neg_div]
    have hmlu := (TauCeti.hasProdLocallyUniformlyOn_one_sub_pow_mul (q := fun _ ↦ q ^ 3)
      (w := fun ζ : ℂ ↦ q⁻¹ * ζ) hU_open continuousOn_const (fun _ _ ↦ hq3)
      (continuous_const.mul continuous_id).continuousOn).multipliableLocallyUniformlyOn
    have hlt := logDeriv_tprod_eq_tsum (f := fun k ζ ↦ 1 - (q ^ 3) ^ (k + 1) * (q⁻¹ * ζ))
      hU_open h1U (fun k ↦ by rw [mul_one, hpow2]; exact hne_pow _ (by omega))
      (fun k ↦ by fun_prop)
      (by simpa only [hterm] using (summable_lambert_mod_three hq (by omega)).neg) hmlu hP1_ne
    simpa only [hterm] using hlt
  have hP2_ld : logDeriv P₂ 1 = ∑' k : ℕ, q ^ (3 * k + 1) / (1 - q ^ (3 * k + 1)) := by
    have hterm (k : ℕ) : logDeriv (fun ζ : ℂ ↦ 1 - (q ^ 3) ^ (k + 1) * (q ^ 2 * ζ)⁻¹) 1 =
        q ^ (3 * k + 1) / (1 - q ^ (3 * k + 1)) := by
      have hfun : (fun ζ : ℂ ↦ 1 - (q ^ 3) ^ (k + 1) * (q ^ 2 * ζ)⁻¹) =
          fun ζ : ℂ ↦ 1 - q ^ (3 * k + 1) * ζ⁻¹ := funext fun ζ ↦ by
        rw [mul_inv, ← mul_assoc, hpow1]
      rw [hfun]
      have hd := ((hasDerivAt_inv one_ne_zero).const_mul (q ^ (3 * k + 1))).const_sub 1
      rw [logDeriv_apply, hd.deriv]; simp
    have hmlu := (TauCeti.hasProdLocallyUniformlyOn_one_sub_pow_mul (q := fun _ ↦ q ^ 3)
      (w := fun ζ : ℂ ↦ (q ^ 2 * ζ)⁻¹) hU_open continuousOn_const (fun _ _ ↦ hq3)
      ((continuous_const.mul continuous_id).continuousOn.inv₀ fun ζ hζ ↦
        mul_ne_zero (pow_ne_zero 2 hqne) (hU_ne ζ hζ))).multipliableLocallyUniformlyOn
    have hlt := logDeriv_tprod_eq_tsum (f := fun k ζ ↦ 1 - (q ^ 3) ^ (k + 1) * (q ^ 2 * ζ)⁻¹)
      hU_open h1U (fun k ↦ by rw [mul_one, hpow1]; exact hne_pow _ (by omega))
      (fun k ζ hζ ↦ ((differentiableAt_const 1).fun_sub
        (((differentiableAt_id.const_mul (q ^ 2)).inv
          (mul_ne_zero (pow_ne_zero 2 hqne) (hU_ne ζ hζ))).const_mul _)).differentiableWithinAt)
      (by simpa only [hterm] using summable_lambert_mod_three hq (by omega)) hmlu hP2_ne
    simpa only [hterm] using hlt
  have hlogFL : logDeriv F_L 1 =
      ∑' k : ℕ, (q ^ (3 * k + 1) / (1 - q ^ (3 * k + 1)) -
        q ^ (3 * k + 2) / (1 - q ^ (3 * k + 2))) := by
    have hconst := logDeriv_const_mul (f := P₁ * P₂) 1 (∏' k : ℕ, (1 - (q ^ 3) ^ (k + 1)))
      (TauCeti.tprod_one_sub_pow_ne_zero hq3)
    change logDeriv (fun ζ ↦ (∏' k : ℕ, (1 - (q ^ 3) ^ (k + 1))) * (P₁ * P₂) ζ) 1 = _
    rw [hconst, logDeriv_mul 1 hP1_ne hP2_ne hP1_diff hP2_diff, hP1_ld, hP2_ld, add_comm,
      ← (summable_lambert_mod_three hq (by omega)).tsum_add
        (summable_lambert_mod_three hq (by omega)).neg]
    exact tsum_congr fun k ↦ by ring
  rw [macMahonSeries_one_one_eq_lambert_mod_three hq, ← hlogFL, hlogEq]

/-! ### Lines 530–541: Bilateral Lambert Formula and Cubic Theta Quotient for $U_1(-1, q)$ -/

private lemma tsum_bilat_two_mul_eq {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) :
    (∑' n : ℤ, q ^ (2 * n) / (1 + q ^ (3 * n))) = ∑' n : ℤ, q ^ n / (1 + q ^ (3 * n)) := by
  have hqne : q ≠ 0 := norm_pos_iff.mp hq0
  have hq3_0 : 0 < ‖q ^ 3‖ := by rw [norm_pow]; exact pow_pos hq0 3
  have hq3_1 : ‖q ^ 3‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ hq0.le hq1 (by norm_num)
  rw [← (Equiv.neg ℤ).tsum_eq (fun n : ℤ ↦ q ^ (2 * n) / (1 + q ^ (3 * n)))]
  refine tsum_congr fun n ↦ ?_
  simp only [Equiv.neg_apply, mul_neg, zpow_neg]
  have hqn : q ^ n ≠ 0 := zpow_ne_zero n hqne
  have hq2n : q ^ (2 * n) = (q ^ n) ^ 2 := by rw [mul_comm, zpow_mul]; rfl
  have hq3n : q ^ (3 * n) = (q ^ n) ^ 3 := by rw [mul_comm, zpow_mul]; rfl
  have hden : 1 + (q ^ n) ^ 3 ≠ 0 := by
    have h := one_add_zpow_ne_zero_of_norm_lt_one hq3_0 hq3_1 n
    rw [neg_mul, one_mul, sub_neg_eq_add, ← zpow_natCast q 3, ← zpow_mul,
      show ((3 : ℕ) : ℤ) = 3 from rfl, hq3n] at h
    exact h
  rw [hq2n, hq3n]
  set x : ℂ := q ^ n
  field_simp [hqn, hden]; rw [add_comm (x ^ 3), div_self hden]

/-- **Line 530**: bilateral Lambert representation
$1 + 2 U_1(-1, q) = \sum_{n \in \mathbb{Z}} \frac{q^n}{1 + q^{3n}} +
  \sum_{n \in \mathbb{Z}} \frac{q^{2n}}{1 + q^{3n}}$ for $0 < \|q\| < 1$. -/
theorem one_add_two_mul_macMahonSeries_neg_one_one {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) :
    1 + 2 * macMahonSeries (-1) 1 q =
      (∑' n : ℤ, q ^ n / (1 + q ^ (3 * n))) + ∑' n : ℤ, q ^ (2 * n) / (1 + q ^ (3 * n)) := by
  have hqne : q ≠ 0 := norm_pos_iff.mp hq0
  have hq3_0 : 0 < ‖q ^ 3‖ := by rw [norm_pow]; exact pow_pos hq0 3
  have hq3_lt_q : ‖q ^ 3‖ < ‖q‖ := by
    rw [norm_pow, show ‖q‖ ^ 3 = ‖q‖ * ‖q‖ ^ 2 by ring]
    nlinarith [pow_lt_one₀ hq0.le hq1 two_ne_zero]
  have hs1 : Summable fun n : ℤ ↦ q ^ n / (1 + q ^ (3 * n)) :=
    (Complex.summable_zpow_div_one_sub_mul_zpow hq3_0 hq3_lt_q hq1
      (by norm_num : (-1 : ℂ) ≠ 0)).congr fun n ↦ by
        rw [neg_mul, one_mul, sub_neg_eq_add, ← zpow_natCast q 3, ← zpow_mul]; rfl
  rw [tsum_bilat_two_mul_eq hq0 hq1, ← two_mul, tsum_int_split_zero hs1, macMahonSeries_one]
  have h0 : q ^ (0 : ℤ) / (1 + q ^ (3 * (0 : ℤ))) = 1 / 2 := by norm_num
  have hterm (m : ℕ) : q ^ ((m + 1 : ℕ) : ℤ) / (1 + q ^ (3 * ((m + 1 : ℕ) : ℤ))) +
      q ^ (-(m + 1 : ℕ) : ℤ) / (1 + q ^ (3 * (-(m + 1 : ℕ) : ℤ))) =
      macMahonTerm (-1) q (m + 1) := by
    have hqm : q ^ (m + 1) ≠ 0 := pow_ne_zero _ hqne
    have hden3 : 1 + (q ^ (m + 1)) ^ 3 ≠ 0 := by
      have h := one_add_zpow_ne_zero_of_norm_lt_one hq3_0 (hq3_lt_q.trans hq1) ((m + 1 : ℕ) : ℤ)
      rw [neg_mul, one_mul, sub_neg_eq_add, zpow_natCast, ← pow_mul, mul_comm 3 (m + 1),
        pow_mul] at h
      exact h
    have hden2 : 1 + (-1 : ℂ) * q ^ (m + 1) + (q ^ (m + 1)) ^ 2 ≠ 0 := by
      have h := one_add_mul_pow_add_pow_two_mul_ne_zero_of_mem_macMahonParamSet
        (a := -1) (by simp) hq1 (Nat.succ_pos m)
      simpa only [Int.cast_neg, Int.cast_one, mul_comm 2 (m + 1), pow_mul] using h
    rw [macMahonTerm_def, mul_neg, zpow_neg, zpow_neg, zpow_natCast,
      show (3 : ℤ) * ((m + 1 : ℕ) : ℤ) = ((3 * (m + 1) : ℕ) : ℤ) by push_cast; ring,
      zpow_natCast, show q ^ (3 * (m + 1)) = (q ^ (m + 1)) ^ 3 by rw [mul_comm, pow_mul],
      show q ^ (2 * (m + 1)) = (q ^ (m + 1)) ^ 2 by rw [mul_comm, pow_mul]]
    set x : ℂ := q ^ (m + 1)
    have hden3' : x ^ 3 + 1 ≠ 0 := by rwa [add_comm]
    have hden3_inv : 1 + (x ^ 3)⁻¹ ≠ 0 := by
      rw [show 1 + (x ^ 3)⁻¹ = (x ^ 3 + 1) / x ^ 3 by field_simp [hqm]]
      exact div_ne_zero hden3' (pow_ne_zero 3 hqm)
    have hden2' : 1 - x + x ^ 2 ≠ 0 := by
      convert hden2 using 1; ring
    rw [show 1 + (-1 : ℂ) * x + x ^ 2 = 1 - x + x ^ 2 by ring]
    field_simp [hqm, hden3, hden3', hden3_inv, hden2']; ring
  have hs_pos : Summable fun m : ℕ ↦ q ^ ((m + 1 : ℕ) : ℤ) / (1 + q ^ (3 * ((m + 1 : ℕ) : ℤ))) :=
    hs1.comp_injective (i := fun m : ℕ ↦ ((m + 1 : ℕ) : ℤ)) fun _ _ h ↦ by dsimp only at h; omega
  have hs_neg : Summable fun m : ℕ ↦ q ^ (-(m + 1 : ℕ) : ℤ) / (1 + q ^ (3 * (-(m + 1 : ℕ) : ℤ))) :=
    hs1.comp_injective (i := fun m : ℕ ↦ (-(m + 1 : ℕ) : ℤ)) fun _ _ h ↦ by dsimp only at h; omega
  rw [h0, add_assoc, ← hs_pos.tsum_add hs_neg, tsum_congr hterm]; ring

private lemma qTheta_pow_three_neg_mul {s : ℂ} (hs : ‖s‖ < 1) :
    TauCeti.qTheta (s ^ 3) (-s) * ∏' n : ℕ, (1 + (s ^ 3) ^ (n + 1)) =
      ∏' n : ℕ, (1 + s ^ (n + 1)) := by
  rcases eq_or_ne s 0 with rfl | hs0
  · simp [TauCeti.qTheta_def]
  have hs3 : ‖s ^ 3‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg s) hs (by norm_num)
  have hm1 : Multipliable fun n : ℕ ↦ 1 + s ^ (3 * n + 1) :=
    (TauCeti.multipliable_one_sub_pow_mul hs3 (-(s ^ 2)⁻¹)).congr fun n ↦ by
      rw [mul_neg, sub_neg_eq_add, ← pow_mul, show 3 * (n + 1) = (3 * n + 1) + 2 by ring,
        pow_add, mul_inv_cancel_right₀ (pow_ne_zero 2 hs0)]
  have h2 : ∀ n : ℕ, 1 - (s ^ 3) ^ (n + 1) * (-s)⁻¹ = 1 + s ^ (3 * n + 2) := fun n ↦ by
    rw [inv_neg, mul_neg, sub_neg_eq_add, ← pow_mul, show 3 * (n + 1) = (3 * n + 2) + 1 by ring,
      pow_succ, mul_inv_cancel_right₀ hs0]
  have h3 : ∀ n : ℕ, 1 + (s ^ 3) ^ (n + 1) = 1 + s ^ (3 * n + 3) := fun n ↦ by ring
  have hsplit : (∏' n : ℕ, (1 + s ^ (n + 1))) =
      ∏' n : ℕ, (1 + s ^ (3 * n + 1)) * (1 + s ^ (3 * n + 2)) * (1 + s ^ (3 * n + 3)) := by
    rw [← ((TauCeti.multipliable_one_add_pow hs).hasProd.prod_fin_mul_add_nat 3).tprod_eq]
    exact tprod_congr fun n ↦ by
      simp only [Fin.prod_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two]; ring_nf
  have h4 : (1 + s) * ∏' n : ℕ, (1 - (s ^ 3) ^ (n + 1) * (-s)) =
      ∏' n : ℕ, (1 + s ^ (3 * n + 1)) := by
    rw [tprod_eq_zero_mul' (f := fun n ↦ 1 + s ^ (3 * n + 1))
      (by simpa only [mul_neg, sub_neg_eq_add, ← pow_mul, ← pow_succ] using
        TauCeti.multipliable_one_sub_pow_mul hs3 (-s))]
    exact congrArg₂ (· * ·) (by norm_num) (tprod_congr fun n ↦ by ring)
  have hgroup : (∏' n : ℕ, (1 + s ^ (3 * n + 1))) * (∏' n : ℕ, (1 + s ^ (3 * n + 2))) *
      ∏' n : ℕ, (1 + s ^ (3 * n + 3)) =
      ∏' n : ℕ, (1 + s ^ (3 * n + 1)) * (1 + s ^ (3 * n + 2)) * (1 + s ^ (3 * n + 3)) := by
    have hm2 := (TauCeti.multipliable_one_sub_pow_mul hs3 (-s)⁻¹).congr h2
    have hm3 := (TauCeti.multipliable_one_add_pow hs3).congr h3
    rw [← hm1.tprod_mul hm2, ← (hm1.mul hm2).tprod_mul hm3]
  rw [hsplit, ← hgroup, TauCeti.qTheta_def, sub_neg_eq_add,
    (TauCeti.multipliable_one_sub_pow_mul hs3 _).tprod_mul
      (TauCeti.multipliable_one_sub_pow_mul hs3 _), ← mul_assoc, h4, tprod_congr h2, tprod_congr h3]

/-- **Lines 533–541**: cubic theta quotient formula for $U_1(-1, q)$ on $\|q\| < 1$:
$$U_1(-1, q) = \frac{1}{2}\left(\frac{\theta_3(-q^3)^3}{\theta_3(-q)} - 1\right).$$ -/
theorem macMahonSeries_neg_one_one_eq_cubic_theta {q : ℂ} (hq : ‖q‖ < 1) :
    macMahonSeries (-1) 1 q =
      (thetaThreeSeries (-q ^ 3) ^ 3 / thetaThreeSeries (-q) - 1) / 2 := by
  rcases eq_or_ne q 0 with rfl | hqne
  · simp [macMahonSeries_one]
  have hq0 : 0 < ‖q‖ := norm_pos_iff.mpr hqne
  have hq3_0 : 0 < ‖q ^ 3‖ := by rw [norm_pow]; exact pow_pos hq0 3
  have hq3_lt_q : ‖q ^ 3‖ < ‖q‖ := by
    rw [norm_pow, show ‖q‖ ^ 3 = ‖q‖ * ‖q‖ ^ 2 by ring]
    nlinarith [pow_lt_one₀ hq0.le hq two_ne_zero]
  have hq3_1 : ‖q ^ 3‖ < 1 := hq3_lt_q.trans hq
  have hjk := Complex.tsum_jordan_kronecker hq3_0 hq3_lt_q hq (by norm_num : (-1 : ℂ) ≠ 0)
    (one_add_zpow_ne_zero_of_norm_lt_one hq3_0 hq3_1)
  have hbilat := one_add_two_mul_macMahonSeries_neg_one_one hq0 hq
  rw [tsum_bilat_two_mul_eq hq0 hq, ← two_mul] at hbilat
  have hlhs : (∑' n : ℤ, q ^ n / (1 + q ^ (3 * n))) =
      (∏' n : ℕ, (1 - (q ^ 3) ^ (n + 1))) ^ 2 * TauCeti.qTheta (q ^ 3) (-q) /
        (TauCeti.qTheta (q ^ 3) (-1) * TauCeti.qTheta (q ^ 3) q) := by
    convert hjk using 1
    · refine tsum_congr fun n ↦ ?_
      rw [neg_mul, one_mul, sub_neg_eq_add, ← zpow_natCast q 3, ← zpow_mul]; rfl
    · rw [neg_one_mul]
  have hP1m_ne : (∏' n : ℕ, (1 - q ^ (n + 1))) ≠ 0 := TauCeti.tprod_one_sub_pow_ne_zero hq
  have hP3m_ne : (∏' n : ℕ, (1 - (q ^ 3) ^ (n + 1))) ≠ 0 := TauCeti.tprod_one_sub_pow_ne_zero hq3_1
  have hP1p_ne : (∏' n : ℕ, (1 + q ^ (n + 1))) ≠ 0 := fun h0 ↦ by
    have h := TauCeti.tprod_one_add_pow_mul_tprod_one_sub_pow_odd hq
    rw [h0, zero_mul] at h; exact zero_ne_one h
  have hP3p_ne : (∏' n : ℕ, (1 + (q ^ 3) ^ (n + 1))) ≠ 0 := fun h0 ↦ by
    have h := TauCeti.tprod_one_add_pow_mul_tprod_one_sub_pow_odd hq3_1
    rw [h0, zero_mul] at h; exact zero_ne_one h
  have hrhs : (∏' n : ℕ, (1 - (q ^ 3) ^ (n + 1))) ^ 2 * TauCeti.qTheta (q ^ 3) (-q) /
      (TauCeti.qTheta (q ^ 3) (-1) * TauCeti.qTheta (q ^ 3) q) =
      (1 / 2 : ℂ) * (thetaThreeSeries (-q ^ 3) ^ 3 / thetaThreeSeries (-q)) := by
    rw [TauCeti.qTheta_neg_one hq3_1, thetaThreeSeries_neg_eq_tprod_div hq,
      thetaThreeSeries_neg_eq_tprod_div hq3_1,
      eq_div_of_mul_eq hP3p_ne (qTheta_pow_three_neg_mul hq),
      eq_div_of_mul_eq hP3m_ne (TauCeti.qTheta_pow_three_self_mul hq)]
    field_simp [hP1m_ne, hP3m_ne, hP1p_ne, hP3p_ne]
  rw [hlhs, hrhs] at hbilat
  linear_combination hbilat / 2

end Papers.arxiv_2409_20400

end
