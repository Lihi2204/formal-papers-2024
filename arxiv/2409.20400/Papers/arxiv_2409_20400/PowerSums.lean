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

public import Papers.arxiv_2409_20400.Defs

import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import TauCeti.NumberTheory.ModularForms.QExpansion.Basic

/-!
# Power-Sum Series, Logarithmic Generating Functions, and Newton–Girard Recurrences

Formalization of the Section 6 power-sum series $H_r(a, q) = \sum_{m \ge 1} Q_m(a, q)^r$, the
analytic logarithmic generating-function identity
$-\log F(-x; a, q) = \sum_{r \ge 1} H_r(a, q)\,x^r / r$ on the open unit disk, and the formal,
unit-disk, and upper half-plane Newton–Girard recurrences linking $U_t(a, q)$ and $H_r(a, q)$ in
`arXiv:2409.20400v1`.

## Main declarations

- `macMahonPowerSumSeries`, `macMahonPowerSum`, `macMahonPowerSumUpper`,
  `hasSum_macMahonPowerSumSeries_of_abs_le_two`: formal, unit-disk, and upper half-plane power
  sums $H_r(a, q)$.
- `hasSum_macMahonPowerSum_mul_pow_div`, `cexp_neg_tsum_macMahonPowerSum_eq_tsum_macMahonSeries`:
  analytic logarithmic generating identity $-\log F(-x; a, q) = \sum_{r \ge 1} H_r(a, q) x^r / r$.
- `mul_macMahonPowerSeries_eq_sum_macMahonPowerSumSeries`,
  `mul_macMahonSeries_eq_sum_macMahonPowerSum`,
  `mul_macMahonUpper_eq_sum_macMahonPowerSumUpper`: formal, unit-disk, and upper half-plane
  Newton–Girard recurrences.

## Source correspondence

- `main.tex`, Section 6 intro (lines 409–415, 434–439):
  `macMahonPowerSumSeries`, `macMahonPowerSum`, `macMahonPowerSumUpper`,
  `hasSum_macMahonPowerSum_mul_pow_div`, `cexp_neg_tsum_macMahonPowerSum_eq_tsum_macMahonSeries`,
  `mul_macMahonPowerSeries_eq_sum_macMahonPowerSumSeries`,
  `mul_macMahonSeries_eq_sum_macMahonPowerSum`,
  `mul_macMahonUpper_eq_sum_macMahonPowerSumUpper`.

## Formalization Notes

None.
-/

public noncomputable section

open UpperHalfPlane hiding I
open Real Complex Filter Function Matrix.SpecialLinearGroup ModularGroup EisensteinSeries
open scoped ArithmeticFunction.sigma Manifold MatrixGroups ModularForm Polynomial Topology

namespace Papers.arxiv_2409_20400

open ModularForm


/-! ### 1. Power-Sum Series $H_r(a, q)$, Logarithmic Generating Series, and Newton–Girard -/

section PowerSumAndNewtonGirard
private lemma sum_Icc_one_eq_sum_range {M : Type*} [AddCommMonoid M] (N : ℕ) (f : ℕ → M) :
    (∑ m ∈ Finset.Icc 1 N, f m) = ∑ k ∈ Finset.range N, f (k + 1) :=
  Finset.sum_bij (fun m _ ↦ m - 1)
    (fun m hm ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hm; omega))
    (fun m₁ hm₁ m₂ hm₂ h ↦ by rw [Finset.mem_Icc] at hm₁ hm₂; omega)
    (fun k hk ↦ ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hk; omega⟩,
      by omega⟩)
    (fun m hm ↦ by rw [Nat.sub_add_cancel (Finset.mem_Icc.mp hm).1])
private lemma hasSum_comm_nat {F : ℕ → ℕ → ℂ} (hrow : ∀ m, Summable (fun n ↦ ‖F m n‖))
    (hmaj : Summable (fun m ↦ ∑' n, ‖F m n‖)) :
    HasSum (fun n ↦ ∑' m, F m n) (∑' m, ∑' n, F m n) := by
  let uNN : (Σ _ : ℕ, ℕ) → NNReal := fun p ↦ ⟨‖F p.1 p.2‖, norm_nonneg _⟩
  have huNN : Summable uNN := NNReal.summable_sigma.mpr
    ⟨fun m ↦ NNReal.summable_coe.mp (hrow m), NNReal.summable_coe.mp <|
      hmaj.congr fun m ↦ (NNReal.coe_tsum (f := fun n ↦ uNN ⟨m, n⟩)).symm⟩
  have hp_norm : Summable (fun p : ℕ × ℕ ↦ ‖F p.1 p.2‖) :=
    (Equiv.sigmaEquivProd ℕ ℕ).summable_iff.mp (NNReal.summable_coe.mpr huNN)
  have hp : Summable (Function.uncurry F) := hp_norm.of_norm
  exact hp.tsum_comm ▸ hp.prod_symm.prod.hasSum
private lemma coeff_pow_macMahonFactorSeries_of_lt (R : Type*) [CommRing R] (a : R) {m r n : ℕ}
    (hn : n < r * m) : (macMahonFactorSeries R a m ^ r).coeff n = 0 := by
  induction r generalizing n with
  | zero => simp at hn
  | succ r ih =>
    rw [pow_succ', PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun kl hkl ↦ ?_
    have hsum := Finset.mem_antidiagonal.mp hkl
    by_cases h1 : kl.1 < m
    · rw [coeff_macMahonFactorSeries_of_lt R a h1, zero_mul]
    · have hrm : (r + 1) * m = r * m + m := by ring
      rw [ih (by omega), mul_zero]

/-- The formal MacMahon power-sum series $H_r(a, X) = \sum_{m \ge 1} Q_m(a, X)^r \in
R\llbracket X \rrbracket$ for $r \ge 1$, and $0$ for $r = 0$, over any commutative ring $R$. -/
def macMahonPowerSumSeries (R : Type*) [CommRing R] (a : R) (r : ℕ) : PowerSeries R :=
  if r = 0 then 0 else PowerSeries.mk fun n ↦
    ∑ m ∈ Finset.Icc 1 n, (macMahonFactorSeries R a m ^ r).coeff n
/-- Explicit definition of `macMahonPowerSumSeries`. -/
theorem macMahonPowerSumSeries_def (R : Type*) [CommRing R] (a : R) (r : ℕ) :
    macMahonPowerSumSeries R a r = if r = 0 then 0 else PowerSeries.mk fun n ↦
      ∑ m ∈ Finset.Icc 1 n, (macMahonFactorSeries R a m ^ r).coeff n := (rfl)
@[simp, grind =] theorem macMahonPowerSumSeries_zero (R : Type*) [CommRing R] (a : R) :
    macMahonPowerSumSeries R a 0 = 0 := by simp [macMahonPowerSumSeries]
/-- Positive-exponent formula for `macMahonPowerSumSeries`. -/
theorem macMahonPowerSumSeries_of_pos (R : Type*) [CommRing R] (a : R) {r : ℕ} (hr : 1 ≤ r) :
    macMahonPowerSumSeries R a r = PowerSeries.mk fun n ↦
      ∑ m ∈ Finset.Icc 1 n, (macMahonFactorSeries R a m ^ r).coeff n := by
  rw [macMahonPowerSumSeries, ite_eq_right (Nat.pos_iff_ne_zero.mp hr)]
/-- Degree-$n$ coefficient of `macMahonPowerSumSeries`. -/
@[simp, grind =] theorem coeff_macMahonPowerSumSeries (R : Type*) [CommRing R] (a : R) (r n : ℕ) :
    (macMahonPowerSumSeries R a r).coeff n =
      if r = 0 then 0 else ∑ m ∈ Finset.Icc 1 n, (macMahonFactorSeries R a m ^ r).coeff n := by
  rcases eq_or_ne r 0 with rfl | hr <;> simp [macMahonPowerSumSeries, *]
/-- Positive-exponent coefficient formula for `macMahonPowerSumSeries`. -/
theorem coeff_macMahonPowerSumSeries_of_pos (R : Type*) [CommRing R] (a : R) {r : ℕ} (hr : 1 ≤ r)
    (n : ℕ) : (macMahonPowerSumSeries R a r).coeff n =
      ∑ m ∈ Finset.Icc 1 n, (macMahonFactorSeries R a m ^ r).coeff n := by
  rw [coeff_macMahonPowerSumSeries, ite_eq_right (Nat.pos_iff_ne_zero.mp hr)]
/-- Vanishing `[X^n] H_r(a, X) = 0` for $n < r$. -/
theorem coeff_macMahonPowerSumSeries_of_lt (R : Type*) [CommRing R] (a : R) {r n : ℕ}
    (hn : n < r) : (macMahonPowerSumSeries R a r).coeff n = 0 := by
  rw [coeff_macMahonPowerSumSeries, ite_eq_right (by omega)]
  exact Finset.sum_eq_zero fun m hm ↦
    coeff_pow_macMahonFactorSeries_of_lt R a (by have := (Finset.mem_Icc.mp hm).1; nlinarith)
/-- Coincidence $H_1(a, X) = U_1(a, X)$ in $R\llbracket X \rrbracket$. -/
@[simp] theorem macMahonPowerSumSeries_one (R : Type*) [CommRing R] (a : R) :
    macMahonPowerSumSeries R a 1 = macMahonPowerSeries R a 1 := by
  ext n; rw [coeff_macMahonPowerSumSeries_of_pos R a le_rfl, coeff_macMahonPowerSeries_one]; simp
/-- Ring-homomorphism functoriality of `macMahonPowerSumSeries`. -/
@[simp] theorem map_macMahonPowerSumSeries {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (a : R) (r : ℕ) :
    PowerSeries.map f (macMahonPowerSumSeries R a r) = macMahonPowerSumSeries S (f a) r := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  ext n; simp only [PowerSeries.coeff_map, coeff_macMahonPowerSumSeries, hr, ite_false, map_sum]
  exact Finset.sum_congr rfl fun m _ ↦ by
    rw [← PowerSeries.coeff_map, map_pow, map_macMahonFactorSeries]
private lemma coeff_macMahonPowerSumSeries_eq_sum_Icc_of_le (R : Type*) [CommRing R] (a : R)
    {r n N : ℕ} (hr : 1 ≤ r) (hnN : n ≤ N) :
    (macMahonPowerSumSeries R a r).coeff n =
      (∑ m ∈ Finset.Icc 1 N, macMahonFactorSeries R a m ^ r).coeff n := by
  rw [coeff_macMahonPowerSumSeries_of_pos R a hr n, map_sum]
  refine Finset.sum_subset (Finset.Icc_subset_Icc_right hnN) fun m hmN hmn ↦ ?_
  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hmN).1
  have hgt : n < m := by rw [Finset.mem_Icc] at hmn; omega
  exact coeff_pow_macMahonFactorSeries_of_lt R a (by nlinarith)

/-- The analytic MacMahon power-sum series $H_r(a, q) = \sum_{m=1}^\infty Q_m(a, q)^r$ for
$r \ge 1$, and $0$ for $r = 0$. -/
def macMahonPowerSum (a : ℂ) (r : ℕ) (q : ℂ) : ℂ :=
  if r = 0 then 0 else ∑' m : ℕ, macMahonTerm a q (m + 1) ^ r
/-- Explicit definition of `macMahonPowerSum`. -/
theorem macMahonPowerSum_def (a : ℂ) (r : ℕ) (q : ℂ) : macMahonPowerSum a r q =
    if r = 0 then 0 else ∑' m : ℕ, macMahonTerm a q (m + 1) ^ r := (rfl)
@[simp, grind =] theorem macMahonPowerSum_zero (a q : ℂ) : macMahonPowerSum a 0 q = 0 := by
  simp [macMahonPowerSum]
/-- Positive-exponent formula for `macMahonPowerSum`. -/
theorem macMahonPowerSum_of_pos (a : ℂ) {r : ℕ} (hr : 1 ≤ r) (q : ℂ) :
    macMahonPowerSum a r q = ∑' m : ℕ, macMahonTerm a q (m + 1) ^ r := by
  rw [macMahonPowerSum, ite_eq_right (Nat.pos_iff_ne_zero.mp hr)]
@[simp] theorem macMahonPowerSum_zero_q (a : ℂ) (r : ℕ) : macMahonPowerSum a r 0 = 0 := by
  rcases eq_or_ne r 0 with rfl | hr <;> simp [macMahonPowerSum, zero_pow, *]
/-- Coincidence $H_1(a, q) = U_1(a, q)$. -/
@[simp] theorem macMahonPowerSum_one (a q : ℂ) : macMahonPowerSum a 1 q = macMahonSeries a 1 q := by
  simp [macMahonPowerSum, macMahonSeries_one]

/-- The upper half-plane lift $\tau \mapsto H_r(a, e^{2\pi i \tau})$ of `macMahonPowerSum`. -/
def macMahonPowerSumUpper (a : ℂ) (r : ℕ) (τ : ℍ) : ℂ :=
  macMahonPowerSum a r (Function.Periodic.qParam 1 τ)
/-- Explicit function-level definition of `macMahonPowerSumUpper`. -/
theorem macMahonPowerSumUpper_def (a : ℂ) (r : ℕ) : macMahonPowerSumUpper a r =
    fun τ : ℍ ↦ macMahonPowerSum a r (Function.Periodic.qParam 1 τ) := (rfl)
@[simp, grind =] theorem macMahonPowerSumUpper_apply (a : ℂ) (r : ℕ) (τ : ℍ) :
    macMahonPowerSumUpper a r τ = macMahonPowerSum a r (Function.Periodic.qParam 1 τ) := (rfl)
@[simp] theorem macMahonPowerSumUpper_zero (a : ℂ) : macMahonPowerSumUpper a 0 = 0 := by
  ext τ; simp
@[simp] theorem macMahonPowerSumUpper_one (a : ℂ) :
    macMahonPowerSumUpper a 1 = macMahonUpper a 1 := by ext τ; simp

/-- Absolute summability $\sum_{m=0}^\infty \|Q_{m+1}(a, q)\|^r < \infty$ for $r \ge 1$ and
$\|q\| < 1$. -/
theorem summable_norm_pow_macMahonTerm (a : ℂ) {r : ℕ} (hr : 1 ≤ r) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable (fun m : ℕ ↦ ‖macMahonTerm a q (m + 1) ^ r‖) := by
  have hsum := summable_norm_macMahonTerm a hq
  set S : ℝ := ∑' m : ℕ, ‖macMahonTerm a q (m + 1)‖
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
    (hsum.mul_left (S ^ (r - 1)))
  have hle : ‖macMahonTerm a q (m + 1)‖ ≤ S := hsum.le_tsum m fun _ _ ↦ norm_nonneg _
  rw [norm_pow, show r = (r - 1) + 1 by omega, pow_succ]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hle (r - 1)) (norm_nonneg _)

/-- Summability of $m \mapsto Q_{m+1}(a, q)^r$ for $r \ge 1$ and $\|q\| < 1$. -/
theorem summable_pow_macMahonTerm (a : ℂ) {r : ℕ} (hr : 1 ≤ r) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable (fun m : ℕ ↦ macMahonTerm a q (m + 1) ^ r) :=
  (summable_norm_pow_macMahonTerm a hr hq).of_norm

private lemma powerSeries_pow_eval_hasSum {P : PowerSeries ℂ} {q p : ℂ} {B : ℝ} (hB : 0 ≤ B)
    (hP_norm : Summable (fun k : ℕ ↦ ‖P.coeff k * q ^ k‖))
    (hP : HasSum (fun k : ℕ ↦ P.coeff k * q ^ k) p)
    (hP_le : (∑' k : ℕ, ‖P.coeff k * q ^ k‖) ≤ B) :
    ∀ r : ℕ, 1 ≤ r → Summable (fun n : ℕ ↦ ‖(P ^ r).coeff n * q ^ n‖) ∧
      HasSum (fun n : ℕ ↦ (P ^ r).coeff n * q ^ n) (p ^ r) ∧
      (∑' n : ℕ, ‖(P ^ r).coeff n * q ^ n‖) ≤ B ^ r
  | 0, hr => absurd hr (by omega)
  | 1, _ => by simp only [pow_one]; exact ⟨hP_norm, hP, hP_le⟩
  | r + 2, _ => by
    obtain ⟨ih_s, ih_hs, ih_le⟩ :=
      powerSeries_pow_eval_hasSum hB hP_norm hP hP_le (r + 1) (by omega)
    have hterm (n : ℕ) : (P ^ (r + 2)).coeff n * q ^ n = ∑ kl ∈ Finset.antidiagonal n,
        ((P ^ (r + 1)).coeff kl.1 * q ^ kl.1) * (P.coeff kl.2 * q ^ kl.2) := by
      rw [pow_succ, PowerSeries.coeff_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun kl hkl ↦ by
        rw [← Finset.mem_antidiagonal.mp hkl, pow_add]; ring
    simp_rw [hterm]
    have hsum_norm := summable_norm_sum_mul_antidiagonal_of_summable_norm ih_s hP_norm
    have htsum_eq := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm ih_s hP_norm
    rw [ih_hs.tsum_eq, hP.tsum_eq, ← pow_succ] at htsum_eq
    have ih_nn : Summable (fun k : ℕ ↦ ‖‖(P ^ (r + 1)).coeff k * q ^ k‖‖) := by simpa using ih_s
    have hP_nn : Summable (fun k : ℕ ↦ ‖‖P.coeff k * q ^ k‖‖) := by simpa using hP_norm
    have hreal_sum := summable_norm_sum_mul_antidiagonal_of_summable_norm ih_nn hP_nn
    have hreal_eq := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm ih_nn hP_nn
    refine ⟨hsum_norm, htsum_eq ▸ hsum_norm.of_norm.hasSum, ?_⟩
    have hle1 : (∑' n : ℕ, ‖∑ kl ∈ Finset.antidiagonal n,
        ((P ^ (r + 1)).coeff kl.1 * q ^ kl.1) * (P.coeff kl.2 * q ^ kl.2)‖) ≤
        (∑' k : ℕ, ‖(P ^ (r + 1)).coeff k * q ^ k‖) * (∑' k : ℕ, ‖P.coeff k * q ^ k‖) := by
      rw [hreal_eq]
      exact Summable.tsum_le_tsum
        (fun n ↦ (norm_sum_le _ _).trans_eq (by simp_rw [norm_mul])) hsum_norm hreal_sum.of_norm
    exact hle1.trans (pow_succ B (r + 1) ▸
      mul_le_mul ih_le hP_le (tsum_nonneg fun _ ↦ norm_nonneg _) (pow_nonneg hB _))

/-- Analytic-to-formal power-series bridge for `macMahonPowerSumSeries`: when $|a| \le 2$ and
$\|q\| < 1$, `macMahonPowerSumSeries ℂ (a : ℂ) r` converges at $q$ to
`macMahonPowerSum (a : ℂ) r q`. -/
theorem hasSum_macMahonPowerSumSeries_of_abs_le_two {a : ℝ} (ha : |a| ≤ 2) (r : ℕ) {q : ℂ}
    (hq : ‖q‖ < 1) : HasSum (fun n : ℕ ↦ (macMahonPowerSumSeries ℂ (a : ℂ) r).coeff n * q ^ n)
      (macMahonPowerSum (a : ℂ) r q) := by
  rcases eq_or_ne r 0 with rfl | hr0
  · simp
  have hr : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr hr0
  let F : ℕ → ℕ → ℂ := fun m n ↦ (macMahonFactorSeries ℂ (a : ℂ) (m + 1) ^ r).coeff n * q ^ n
  have hterm_major (m : ℕ) :
      ‖q‖ ^ (m + 1) / (1 - ‖q‖ ^ (m + 1)) ^ 2 = ‖macMahonTerm (-2 : ℂ) (‖q‖ : ℂ) (m + 1)‖ := by
    have hsub : 1 + (-2 : ℂ) * (‖q‖ : ℂ) ^ (m + 1) + (‖q‖ : ℂ) ^ (2 * (m + 1)) =
        (((1 - ‖q‖ ^ (m + 1)) ^ 2 : ℝ) : ℂ) := by push_cast; rw [mul_comm 2 (m + 1), pow_mul]; ring
    rw [macMahonTerm_def, hsub, norm_div, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg q), Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
  have hF_row (m : ℕ) : Summable (fun n : ℕ ↦ ‖F m n‖) ∧
      HasSum (fun n : ℕ ↦ F m n) (macMahonTerm (a : ℂ) q (m + 1) ^ r) ∧
      (∑' n : ℕ, ‖F m n‖) ≤ ‖macMahonTerm (-2 : ℂ) (‖q‖ : ℂ) (m + 1) ^ r‖ := by
    obtain ⟨hs, hhs, hle⟩ := hasSum_coeff_macMahonFactorSeries ha hq (Nat.le_add_left 1 m)
    obtain ⟨hps, hphs, hple⟩ := powerSeries_pow_eval_hasSum
      (div_nonneg (pow_nonneg (norm_nonneg q) _) (sq_nonneg _)) hs hhs hle r hr
    exact ⟨hps, hphs, hple.trans_eq (by rw [hterm_major, norm_pow])⟩
  have hq_lt : ‖(‖q‖ : ℂ)‖ < 1 := by simpa [Real.norm_of_nonneg (norm_nonneg q)] using hq
  have hmajor : Summable (fun m : ℕ ↦ ∑' n : ℕ, ‖F m n‖) :=
    (summable_norm_pow_macMahonTerm (-2 : ℂ) hr hq_lt).of_nonneg_of_le
      (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) (fun m ↦ (hF_row m).2.2)
  have htot := hasSum_comm_nat (fun m ↦ (hF_row m).1) hmajor
  have hrhs : (∑' m : ℕ, ∑' n : ℕ, F m n) = macMahonPowerSum (a : ℂ) r q := by
    rw [macMahonPowerSum_of_pos (a : ℂ) hr q]; exact tsum_congr fun m ↦ (hF_row m).2.1.tsum_eq
  rw [hrhs] at htot
  refine htot.congr_fun fun n ↦ ?_
  rw [tsum_eq_sum (s := Finset.range n) fun m hm ↦ by
    have hgt : n < r * (m + 1) := by rw [Finset.mem_range] at hm; nlinarith
    dsimp [F]; rw [coeff_pow_macMahonFactorSeries_of_lt ℂ (a : ℂ) hgt, zero_mul]]
  rw [coeff_macMahonPowerSumSeries_of_pos ℂ (a : ℂ) hr n, sum_Icc_one_eq_sum_range, Finset.sum_mul]

/-- Analytic-to-formal power-series bridge for $a \in \{-2, -1, 0, 1, 2\}$ and $\|q\| < 1$. -/
theorem hasSum_macMahonPowerSumSeries {a : ℤ} (ha : a ∈ macMahonParamSet) (r : ℕ) {q : ℂ}
    (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ ((macMahonPowerSumSeries ℤ a r).coeff n : ℂ) * q ^ n)
      (macMahonPowerSum (a : ℂ) r q) := by
  have ha' : |(a : ℝ)| ≤ 2 := by exact_mod_cast abs_le_two_iff_mem_macMahonParamSet.mpr ha
  have hcast : (Int.castRingHom ℂ) a = (a : ℂ) := by simp
  refine (hasSum_macMahonPowerSumSeries_of_abs_le_two ha' r hq).congr_fun fun n ↦ ?_
  rw [Complex.ofReal_intCast, ← hcast, ← map_macMahonPowerSumSeries, PowerSeries.coeff_map]; simp

private lemma upperHalfPlane_qExpansion_props {c : ℕ → ℂ} {g : ℂ → ℂ}
    (hc : ∀ {q : ℂ}, ‖q‖ < 1 → HasSum (fun n : ℕ ↦ c n * q ^ n) (g q)) :
    (∀ τ : ℍ, HasSum (fun n : ℕ ↦ c n * Function.Periodic.qParam 1 τ ^ n)
        (g (Function.Periodic.qParam 1 τ))) ∧
      IsBoundedAtImInfty (fun τ : ℍ ↦ g (Function.Periodic.qParam 1 τ)) ∧
      Function.Periodic ((fun τ : ℍ ↦ g (Function.Periodic.qParam 1 τ)) ∘ ofComplex) 1 ∧
      MDiff (fun τ : ℍ ↦ g (Function.Periodic.qParam 1 τ)) ∧
      qExpansion 1 (fun τ : ℍ ↦ g (Function.Periodic.qParam 1 τ)) = PowerSeries.mk c := by
  have hsum : ∀ τ : ℍ, HasSum (fun n : ℕ ↦ c n * Function.Periodic.qParam 1 τ ^ n)
      (g (Function.Periodic.qParam 1 τ)) :=
    fun τ ↦ hc (Function.Periodic.norm_qParam_lt_one one_pos τ.im_pos)
  have hbdd : IsBoundedAtImInfty (fun τ : ℍ ↦ g (Function.Periodic.qParam 1 τ)) :=
    UpperHalfPlane.isBoundedAtImInfty_of_hasSum_qExpansion one_pos fun τ ↦ by
      simpa [smul_eq_mul] using hsum τ
  have hper : Function.Periodic ((fun τ : ℍ ↦ g (Function.Periodic.qParam 1 τ)) ∘ ofComplex) 1 :=
    TauCeti.UpperHalfPlane.periodic_qParam_comp_ofComplex.comp g
  have hfp := hasFPowerSeriesOnBall_of_hasSum_unitDisk hc
  have hmdiff : MDiff (fun τ : ℍ ↦ g (Function.Periodic.qParam 1 τ)) := fun τ ↦ by
    rw [mdifferentiableAt_iff]
    have hq_mem : Function.Periodic.qParam 1 (τ : ℂ) ∈ Metric.eball (0 : ℂ) 1 := by
      rw [← ENNReal.coe_one, Metric.eball_coe, NNReal.coe_one, Metric.mem_ball, dist_zero_right]
      exact Function.Periodic.norm_qParam_lt_one one_pos τ.im_pos
    have hcomp_diff : DifferentiableAt ℂ (fun w : ℂ ↦ g (Function.Periodic.qParam 1 w)) (τ : ℂ) :=
      ((hfp.analyticAt_of_mem hq_mem).differentiableAt).comp (τ : ℂ)
        (Function.Periodic.differentiable_qParam (τ : ℂ))
    refine hcomp_diff.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with w hw
    simp [ofComplex_apply_of_im_pos hw]
  have hana : AnalyticAt ℂ (cuspFunction 1 (fun τ : ℍ ↦ g (Function.Periodic.qParam 1 τ))) 0 :=
    UpperHalfPlane.analyticAt_cuspFunction_zero one_pos hper hmdiff hbdd
  refine ⟨hsum, hbdd, hper, hmdiff, ?_⟩
  ext n; rw [PowerSeries.coeff_mk]
  exact (TauCeti.UpperHalfPlane.qExpansion_coeff_unique one_pos hana
    (fun τ ↦ by simpa [smul_eq_mul] using hsum τ) n).symm

/-- Convergent $q$-expansion of `macMahonPowerSumUpper` on $\mathbb{H}$ for
$a \in \{-2, -1, 0, 1, 2\}$. -/
theorem hasSum_qExpansion_macMahonPowerSumUpper {a : ℤ} (ha : a ∈ macMahonParamSet) (r : ℕ)
    (τ : ℍ) : HasSum (fun n : ℕ ↦
        ((macMahonPowerSumSeries ℤ a r).coeff n : ℂ) * Function.Periodic.qParam 1 τ ^ n)
      (macMahonPowerSumUpper (a : ℂ) r τ) :=
  (upperHalfPlane_qExpansion_props (hasSum_macMahonPowerSumSeries ha r)).1 τ
/-- Boundedness of `macMahonPowerSumUpper (a : ℂ) r` at $i\infty$ for
$a \in \{-2, -1, 0, 1, 2\}$. -/
theorem isBoundedAtImInfty_macMahonPowerSumUpper {a : ℤ} (ha : a ∈ macMahonParamSet) (r : ℕ) :
    IsBoundedAtImInfty (macMahonPowerSumUpper (a : ℂ) r) :=
  (upperHalfPlane_qExpansion_props (hasSum_macMahonPowerSumSeries ha r)).2.1
/-- Period-$1$ translation invariance of `macMahonPowerSumUpper a r` on $\mathbb{H}$. -/
theorem periodic_macMahonPowerSumUpper_comp_ofComplex (a : ℂ) (r : ℕ) :
    Function.Periodic (macMahonPowerSumUpper a r ∘ ofComplex) 1 :=
  TauCeti.UpperHalfPlane.periodic_qParam_comp_ofComplex.comp (macMahonPowerSum a r)
/-- Holomorphy of `macMahonPowerSumUpper (a : ℂ) r` on $\mathbb{H}$ for
$a \in \{-2, -1, 0, 1, 2\}$. -/
theorem mdifferentiable_macMahonPowerSumUpper {a : ℤ} (ha : a ∈ macMahonParamSet) (r : ℕ) :
    MDiff (macMahonPowerSumUpper (a : ℂ) r) :=
  (upperHalfPlane_qExpansion_props (hasSum_macMahonPowerSumSeries ha r)).2.2.2.1
/-- Identification of `qExpansion 1 (macMahonPowerSumUpper (a : ℂ) r)` with
`macMahonPowerSumSeries ℂ (a : ℂ) r` for $a \in \{-2, -1, 0, 1, 2\}$. -/
theorem qExpansion_macMahonPowerSumUpper {a : ℤ} (ha : a ∈ macMahonParamSet) (r : ℕ) :
    qExpansion 1 (macMahonPowerSumUpper (a : ℂ) r) = macMahonPowerSumSeries ℂ (a : ℂ) r := by
  have hcast : (Int.castRingHom ℂ) a = (a : ℂ) := by simp
  rw [macMahonPowerSumUpper_def,
    (upperHalfPlane_qExpansion_props (hasSum_macMahonPowerSumSeries ha r)).2.2.2.2]
  ext n; rw [PowerSeries.coeff_mk, ← hcast, ← map_macMahonPowerSumSeries, PowerSeries.coeff_map]
  simp

/-- **Logarithmic generating-series identity**: for $\|q\| < 1$ and $x \in \mathbb{C}$ satisfying
$\|x\| \sum_{m=0}^\infty \|Q_{m+1}(a, q)\| < 1$, we have
$\sum_{r=0}^\infty H_{r+1}(a, q) x^{r+1}/(r + 1) = -\sum_{m=0}^\infty \log(1 - x Q_{m+1}(a, q))$. -/
theorem hasSum_macMahonPowerSum_mul_pow_div (a : ℂ) {q x : ℂ} (hq : ‖q‖ < 1)
    (hx : ‖x‖ * (∑' m : ℕ, ‖macMahonTerm a q (m + 1)‖) < 1) :
    HasSum (fun r : ℕ ↦ macMahonPowerSum a (r + 1) q * x ^ (r + 1) / (r + 1 : ℂ))
      (-∑' m : ℕ, Complex.log (1 - x * macMahonTerm a q (m + 1))) := by
  have hQ_sum := summable_norm_macMahonTerm a hq
  set C : ℝ := ‖x‖ * (∑' m : ℕ, ‖macMahonTerm a q (m + 1)‖)
  have h1_sub_C : 0 < 1 - C := sub_pos.mpr hx
  have hxQ_le (m : ℕ) : ‖x * macMahonTerm a q (m + 1)‖ ≤ C := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hQ_sum.le_tsum m fun _ _ ↦ norm_nonneg _) (norm_nonneg x)
  have hxQ_lt (m : ℕ) : ‖x * macMahonTerm a q (m + 1)‖ < 1 := (hxQ_le m).trans_lt hx
  let G : ℕ → ℕ → ℂ := fun m r ↦ (x * macMahonTerm a q (m + 1)) ^ (r + 1) / (r + 1 : ℂ)
  have hG_norm_le (m r : ℕ) : ‖G m r‖ ≤ ‖x * macMahonTerm a q (m + 1)‖ ^ (r + 1) := by
    dsimp [G]
    rw [← Nat.cast_add_one, norm_div, norm_pow, Complex.norm_natCast]
    exact div_le_self (pow_nonneg (norm_nonneg _) _) (by exact_mod_cast Nat.le_add_left 1 r)
  have hG_row_norm (m : ℕ) : Summable (fun r : ℕ ↦ ‖G m r‖) ∧
      (∑' r : ℕ, ‖G m r‖) ≤ (‖x‖ / (1 - C)) * ‖macMahonTerm a q (m + 1)‖ := by
    set u : ℝ := ‖x * macMahonTerm a q (m + 1)‖
    have hgeom : HasSum (fun r : ℕ ↦ u ^ (r + 1)) (u / (1 - u)) := by
      simpa only [pow_succ', div_eq_mul_inv] using
        (hasSum_geometric_of_lt_one (norm_nonneg _) (hxQ_lt m)).mul_left u
    have hs : Summable (fun r : ℕ ↦ ‖G m r‖) :=
      hgeom.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (hG_norm_le m)
    refine ⟨hs, (Summable.tsum_le_tsum (hG_norm_le m) hs hgeom.summable).trans ?_⟩
    rw [hgeom.tsum_eq]
    exact (div_le_div_of_nonneg_left (norm_nonneg _) h1_sub_C
      (sub_le_sub_left (hxQ_le m) 1)).trans_eq (by rw [norm_mul]; ring)
  have hmajor : Summable (fun m : ℕ ↦ ∑' r : ℕ, ‖G m r‖) :=
    (hQ_sum.mul_left (‖x‖ / (1 - C))).of_nonneg_of_le
      (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) (fun m ↦ (hG_row_norm m).2)
  have htot := hasSum_comm_nat (fun m ↦ (hG_row_norm m).1) hmajor
  have hrhs : (∑' m : ℕ, ∑' r : ℕ, G m r) =
      -∑' m : ℕ, Complex.log (1 - x * macMahonTerm a q (m + 1)) := by
    rw [← tsum_neg]
    exact tsum_congr fun m ↦ (Complex.hasSum_taylorSeries_neg_log' (hxQ_lt m)).tsum_eq
  rw [hrhs] at htot
  refine htot.congr_fun fun r ↦ ?_
  have hrewrite : (fun m : ℕ ↦ G m r) =
      fun m : ℕ ↦ macMahonTerm a q (m + 1) ^ (r + 1) * (x ^ (r + 1) / (r + 1 : ℂ)) := by
    ext m; dsimp [G]; rw [mul_pow]; ring
  rw [hrewrite, tsum_mul_right, macMahonPowerSum_of_pos a (Nat.le_add_left 1 r) q, mul_div_assoc]

/-- **Exponential generating-series identity**: for $\|q\| < 1$ and $x \in \mathbb{C}$ satisfying
$\|x\| \sum_{m=0}^\infty \|Q_{m+1}(a, q)\| < 1$, we have
$\exp\bigl(-\sum_{r=0}^\infty H_{r+1}(a, q) x^{r+1}/(r + 1)\bigr) =
\sum_{t=0}^\infty U_t(a, q) (-x)^t$. -/
theorem cexp_neg_tsum_macMahonPowerSum_eq_tsum_macMahonSeries (a : ℂ) {q x : ℂ} (hq : ‖q‖ < 1)
    (hx : ‖x‖ * (∑' m : ℕ, ‖macMahonTerm a q (m + 1)‖) < 1) :
    Complex.exp (-∑' r : ℕ, macMahonPowerSum a (r + 1) q * x ^ (r + 1) / (r + 1 : ℂ)) =
      ∑' t : ℕ, macMahonSeries a t q * (-x) ^ t := by
  rw [(hasSum_macMahonPowerSum_mul_pow_div a hq hx).tsum_eq, neg_neg]
  have hne : ∀ m : ℕ, 1 - x * macMahonTerm a q (m + 1) ≠ 0 := fun m h0 ↦ by
    have h1 : x * macMahonTerm a q (m + 1) = 1 := (sub_eq_zero.mp h0).symm
    have hnorm : ‖x * macMahonTerm a q (m + 1)‖ < 1 := by
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_left
        ((summable_norm_macMahonTerm a hq).le_tsum m fun _ _ ↦ norm_nonneg _)
        (norm_nonneg x)).trans_lt hx
    rw [h1, norm_one] at hnorm; exact lt_irrefl 1 hnorm
  have hsum_log : Summable (fun m : ℕ ↦ Complex.log (1 - x * macMahonTerm a q (m + 1))) :=
    (Complex.summable_log_one_add_of_summable
      ((summable_macMahonTerm a hq).mul_left (-x))).congr fun m ↦ by ring_nf
  rw [Complex.cexp_tsum_eq_tprod hne hsum_log,
    show (∏' m : ℕ, (1 - x * macMahonTerm a q (m + 1))) =
      ∏' m : ℕ, (1 + (-x) * macMahonTerm a q (m + 1)) from tprod_congr fun _ ↦ by ring,
    (hasSum_macMahonSeries_mul_pow a (-x) hq).tsum_eq]

private lemma eval_esymm_eq_sum_boundedFinset {A : Type*} [CommRing A] (g : ℕ → A) (N k : ℕ) :
    MvPolynomial.eval (fun i : Fin N ↦ g ((i : ℕ) + 1)) (MvPolynomial.esymm (Fin N) A k) =
      ∑ u ∈ StrictPosTuple.boundedFinset k N, ∏ j : Fin k, g (u j) := by
  rw [MvPolynomial.esymm, map_sum]
  have hmap_univ : (Finset.univ : Finset (Fin N)).map Fin.valEmbedding = Finset.range N := by
    ext m; simp
  have hpow : (Finset.range N).powersetCard k =
      ((Finset.univ : Finset (Fin N)).powersetCard k).map
        (Finset.mapEmbedding Fin.valEmbedding).toEmbedding := by
    rw [← hmap_univ, Finset.powersetCard_map]
  have h1 : (∑ s ∈ (Finset.univ : Finset (Fin N)).powersetCard k,
        MvPolynomial.eval (fun i : Fin N ↦ g ((i : ℕ) + 1)) (∏ i ∈ s, MvPolynomial.X i)) =
      ∑ S ∈ (Finset.range N).powersetCard k, ∏ m ∈ S, g (m + 1) := by
    rw [hpow, Finset.sum_map]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [map_prod]; simp only [MvPolynomial.eval_X]
    change (∏ i ∈ s, g ((i : ℕ) + 1)) = ∏ m ∈ s.map Fin.valEmbedding, g (m + 1)
    rw [Finset.prod_map]; rfl
  rw [h1]; symm
  refine Finset.sum_bij (fun u _ ↦ (StrictPosTuple.equivFinsetCard k u).1)
    (fun u hu ↦ Finset.mem_powersetCard.mpr ⟨fun m hm ↦ ?_,
      (StrictPosTuple.equivFinsetCard k u).2⟩)
    (fun _ _ _ _ h ↦ (StrictPosTuple.equivFinsetCard k).injective (Subtype.ext h))
    (fun S hS ↦ ⟨(StrictPosTuple.equivFinsetCard k).symm ⟨S, (Finset.mem_powersetCard.mp hS).2⟩,
      StrictPosTuple.mem_boundedFinset.mpr fun j ↦ ?_,
      congrArg Subtype.val ((StrictPosTuple.equivFinsetCard k).apply_symm_apply
        ⟨S, (Finset.mem_powersetCard.mp hS).2⟩)⟩)
    (fun u _ ↦ ?_)
  · obtain ⟨j, rfl⟩ := (StrictPosTuple.mem_equivFinsetCard_iff u m).mp hm
    have hle := StrictPosTuple.mem_boundedFinset.mp hu j
    have hpos := u.one_le j; rw [Finset.mem_range]; omega
  · obtain ⟨hS_sub, hS_card⟩ := Finset.mem_powersetCard.mp hS
    have hmem := hS_sub (Finset.orderEmbOfFin_mem S hS_card j)
    rw [Finset.mem_range] at hmem
    rw [StrictPosTuple.equivFinsetCard_symm_apply]; dsimp only; omega
  · rw [StrictPosTuple.prod_equivFinsetCard]
    exact Finset.prod_congr rfl fun j _ ↦ by rw [Nat.sub_add_cancel (u.one_le j)]
private lemma eval_psum_eq_sum_Icc {A : Type*} [CommRing A] (g : ℕ → A) (N j : ℕ) :
    MvPolynomial.eval (fun i : Fin N ↦ g ((i : ℕ) + 1)) (MvPolynomial.psum (Fin N) A j) =
      ∑ m ∈ Finset.Icc 1 N, g m ^ j := by
  rw [MvPolynomial.psum, map_sum]; simp only [map_pow, MvPolynomial.eval_X]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ g (k + 1) ^ j), sum_Icc_one_eq_sum_range]
private lemma finite_newton_girard {A : Type*} [CommRing A] (g : ℕ → A) (N t : ℕ) :
    (t : A) * (∑ u ∈ StrictPosTuple.boundedFinset t N, ∏ i : Fin t, g (u i)) =
      ∑ j ∈ Finset.Icc 1 t, (-1 : A) ^ (j - 1) *
        (∑ u ∈ StrictPosTuple.boundedFinset (t - j) N, ∏ i : Fin (t - j), g (u i)) *
        (∑ m ∈ Finset.Icc 1 N, g m ^ j) := by
  classical
  have h := congrArg (MvPolynomial.eval (fun i : Fin N ↦ g ((i : ℕ) + 1)))
    (MvPolynomial.mul_esymm_eq_sum (Fin N) A t)
  simp only [map_mul, map_natCast, map_pow, map_neg, map_one, map_sum, Finset.mul_sum] at h
  rw [eval_esymm_eq_sum_boundedFinset] at h; rw [h]
  refine Finset.sum_bij (fun a _ ↦ a.2)
    (fun a ha ↦ by
      rw [Finset.mem_filter, Finset.mem_antidiagonal] at ha; rw [Finset.mem_Icc]; omega)
    (fun a₁ ha₁ a₂ ha₂ heq ↦ by
      rw [Finset.mem_filter, Finset.mem_antidiagonal] at ha₁ ha₂; exact Prod.ext (by omega) heq)
    (fun j hj ↦ ⟨(t - j, j), by
      rw [Finset.mem_Icc] at hj; rw [Finset.mem_filter, Finset.mem_antidiagonal]; omega, rfl⟩)
    (fun a ha ↦ ?_)
  rw [Finset.mem_filter, Finset.mem_antidiagonal] at ha
  have ha1 : a.1 = t - a.2 := by omega
  have hexp : (t + 1) + (t - a.2) = 2 * (t - a.2 + 1) + (a.2 - 1) := by omega
  have hsign : (-1 : A) ^ (t + 1) * (-1 : A) ^ a.1 = (-1 : A) ^ (a.2 - 1) := by
    rw [ha1, ← pow_add, hexp, pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
  rw [eval_esymm_eq_sum_boundedFinset, eval_psum_eq_sum_Icc, ← mul_assoc, ← mul_assoc, hsign, ha1]
/-- **Formal Newton–Girard recurrence**: over any commutative ring $R$ and for every
$t \in \mathbb{N}$,
$t\,U_t(a, X) = \sum_{j=1}^t (-1)^{j-1} U_{t-j}(a, X)\,H_j(a, X)$ in $R\llbracket X \rrbracket$. -/
theorem mul_macMahonPowerSeries_eq_sum_macMahonPowerSumSeries (R : Type*) [CommRing R] (a : R)
    (t : ℕ) : (t : PowerSeries R) * macMahonPowerSeries R a t =
      ∑ j ∈ Finset.Icc 1 t, (-1 : PowerSeries R) ^ (j - 1) *
        macMahonPowerSeries R a (t - j) * macMahonPowerSumSeries R a j := by
  ext n
  have hfin := congrArg (PowerSeries.coeff n)
    (finite_newton_girard (fun m ↦ macMahonFactorSeries R a m) n t)
  have hU_le (k m : ℕ) (hm : m ≤ n) :
      (∑ u ∈ StrictPosTuple.boundedFinset k n,
          ∏ i : Fin k, macMahonFactorSeries R a (u i)).coeff m =
        (macMahonPowerSeries R a k).coeff m := by
    rw [map_sum, coeff_macMahonPowerSeries]
    exact (Finset.sum_subset
      (fun u hu ↦ StrictPosTuple.mem_boundedFinset.mpr fun i ↦
        (StrictPosTuple.mem_boundedFinset.mp hu i).trans hm)
      (fun u _ hum ↦ coeff_prod_macMahonFactorSeries_of_notMem_boundedFinset R a hum)).symm
  have hLHS : ((t : PowerSeries R) * ∑ u ∈ StrictPosTuple.boundedFinset t n,
        ∏ i : Fin t, macMahonFactorSeries R a (u i)).coeff n =
      ((t : PowerSeries R) * macMahonPowerSeries R a t).coeff n := by
    rw [show (t : PowerSeries R) = PowerSeries.C (t : R) by simp, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_C_mul, hU_le t n le_rfl]
  rw [hLHS] at hfin; rw [hfin, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  have hsign (P : PowerSeries R) (m : ℕ) :
      ((-1 : PowerSeries R) ^ (j - 1) * P).coeff m = (-1 : R) ^ (j - 1) * P.coeff m := by
    rw [show (-1 : PowerSeries R) ^ (j - 1) = PowerSeries.C ((-1 : R) ^ (j - 1)) by simp,
      PowerSeries.coeff_C_mul]
  rw [mul_assoc, mul_assoc, hsign, hsign]
  congr 1; rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun kl hkl ↦ ?_
  have hsum := Finset.mem_antidiagonal.mp hkl
  rw [hU_le (t - j) kl.1 (by omega),
    coeff_macMahonPowerSumSeries_eq_sum_Icc_of_le R a hj1 (by omega : kl.2 ≤ n)]
private lemma tendsto_boundedFinset_atTop (k : ℕ) :
    Tendsto (StrictPosTuple.boundedFinset k) atTop atTop := by
  rw [tendsto_atTop_atTop]; intro F
  refine ⟨F.sup fun s ↦ ∑ i : Fin k, s i, fun N hN s hs ↦
    StrictPosTuple.mem_boundedFinset.mpr fun i ↦ ?_⟩
  exact (s.apply_le_sum i).trans
    ((Finset.le_sup (f := fun u : StrictPosTuple k ↦ ∑ j, u j) hs).trans hN)
/-- **Analytic Newton–Girard recurrence on the open unit disk**: for all $a \in \mathbb{C}$,
$t \in \mathbb{N}$, and $\|q\| < 1$,
$t\,U_t(a, q) = \sum_{j=1}^t (-1)^{j-1} U_{t-j}(a, q)\,H_j(a, q)$. -/
theorem mul_macMahonSeries_eq_sum_macMahonPowerSum (a : ℂ) (t : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    (t : ℂ) * macMahonSeries a t q =
      ∑ j ∈ Finset.Icc 1 t, (-1 : ℂ) ^ (j - 1) *
        macMahonSeries a (t - j) q * macMahonPowerSum a j q := by
  have hU_tend (k : ℕ) : Tendsto (fun N : ℕ ↦ ∑ u ∈ StrictPosTuple.boundedFinset k N,
        ∏ i : Fin k, macMahonTerm a q (u i)) atTop (𝓝 (macMahonSeries a k q)) := by
    rw [macMahonSeries_def]
    exact (summable_prod_macMahonTerm a k hq).hasSum.comp (tendsto_boundedFinset_atTop k)
  have hH_tend (j : ℕ) (hj : 1 ≤ j) :
      Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.Icc 1 N, macMahonTerm a q m ^ j)
        atTop (𝓝 (macMahonPowerSum a j q)) := by
    rw [macMahonPowerSum_of_pos a hj q]
    exact ((summable_pow_macMahonTerm a hj hq).hasSum.comp tendsto_finset_range).congr
      fun N ↦ (sum_Icc_one_eq_sum_range N _).symm
  have hLHS := (hU_tend t).const_mul (t : ℂ)
  have hRHS := tendsto_finsetSum (Finset.Icc 1 t) fun j hj ↦
    (((hU_tend (t - j)).const_mul ((-1 : ℂ) ^ (j - 1))).mul
      (hH_tend j (Finset.mem_Icc.mp hj).1))
  exact tendsto_nhds_unique hLHS
    (hRHS.congr fun N ↦ (finite_newton_girard (fun m ↦ macMahonTerm a q m) N t).symm)
/-- **Upper half-plane Newton–Girard recurrence**: for all $a \in \mathbb{C}$ and
$t \in \mathbb{N}$,
$t\,U_t(a, q(\tau)) = \sum_{j=1}^t (-1)^{j-1} U_{t-j}(a, q(\tau))\,H_j(a, q(\tau))$ on
$\mathbb{H}$. -/
theorem mul_macMahonUpper_eq_sum_macMahonPowerSumUpper (a : ℂ) (t : ℕ) :
    (t : ℂ) • macMahonUpper a t =
      ∑ j ∈ Finset.Icc 1 t, (-1 : ℂ) ^ (j - 1) •
        (macMahonUpper a (t - j) * macMahonPowerSumUpper a j) := by
  ext τ
  simp only [Pi.smul_apply, Finset.sum_apply, Pi.mul_apply, smul_eq_mul, macMahonUpper_apply,
    macMahonPowerSumUpper_apply, ← mul_assoc]
  exact mul_macMahonSeries_eq_sum_macMahonPowerSum a t
    (Function.Periodic.norm_qParam_lt_one one_pos τ.im_pos)
end PowerSumAndNewtonGirard

end Papers.arxiv_2409_20400

end
