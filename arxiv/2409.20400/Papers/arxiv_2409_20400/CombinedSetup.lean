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

public import Papers.arxiv_2409_20400.PentagonalDivisibility
public import Papers.arxiv_2409_20400.QuasiModularNegTwo

import Mathlib.NumberTheory.ModularForms.DedekindEta

/-!
# Combined Parameter Specializations, Pentagonal/Bilateral Examples, and Proposition 7.1(b)

Formalization of Section 5, Example 7.1(2,3), and Proposition 7.1(b) of
Amdeberhan–Andrews–Tauraso, *Further study on MacMahon-type sums of divisors*
(`arXiv:2409.20400v1`), under standard Lean axioms.

## Main declarations

- `macMahonGenSeries`, `macMahonGenSeries_eq_tprod_inv_mul_tsum_modifiedChebyshev`,
  `macMahonSeries_eq_tprod_inv_mul_tsum_hypergeom`: generating series $F(x; a, q)$ and `[x^t]`
  hypergeometric formula (`main.tex` lines 366–373).
- `macMahonSeries_neg_two`, `pentagonalSeries_cube_mul_macMahonPowerSeries_neg_two`,
  `macMahonSeries_two`, `expand_two_sq_mul_macMahonPowerSeries_two`, `macMahonSeries_neg_one`,
  `pentagonal_sq_expand_six_mul_macMahonPowerSeries_neg_one`,
  `macMahonSeries_one_eq_inv_tprod_mul_tsum`, `macMahonSeries_zero_param`,
  `pentagonal_expand_four_mul_macMahonPowerSeries_zero`: analytic and formal specializations for
  $a \in \{-2, 2, -1, 1, 0\}$.
- `verbatimOneCoeff`, `coeff_one_verbatim_macMahon_one_ne`,
  `macMahonSeries_one_one_ne_verbatim_at_one_half`, `not_forall_macMahonSeries_one_verbatim`:
  formal `[X^1]` and analytic $q = 1/2$ counterexamples for `main.tex` line 397.
- `macMahonSeries_one_two_eq_neg_div_pentagonal`, `macMahonUpper_one_two_eq_sub_E2_div`,
  `macMahonSeries_zero_one_eq_bilateral`: Example 7.1(2) and Example 7.1(3).
- `inv_tprod_mul_tsum_macMahonChebyshevSeq_pred`, `macMahonSeries_one_zero_ne_prop71_verbatim_zero`,
  `macMahonSeries_one_one_ne_prop71_verbatim_zero`,
  `macMahonSeries_one_one_ne_prop71_verbatim_one_half`, `not_forall_prop71_verbatim`: sharp
  repaired Proposition 7.1(b) identity and counterexamples at $t = 1, 2$ and $q = 0, 1/2$.

## Source correspondence

- `main.tex` (`arXiv:2409.20400v1`):
  - Section 5 (`\label{coeffCheby}`, lines 362–405):
    `macMahonGenSeries` through `pentagonal_expand_four_mul_macMahonPowerSeries_zero`.
  - Section 7, Example 7.1(2,3) & Proposition 7.1(b) (lines 584–597):
    `macMahonSeries_one_two_eq_neg_div_pentagonal` through `not_forall_prop71_verbatim`.

## Formalization Notes

- **Section 5 (`main.tex` line 397, `arXiv:2409.20400v1`)**: prints $(-1)^k$ instead of
  $(-1)^{n+k}$; refuted formally (`coeff_one_verbatim_macMahon_one_ne`) and at $q = 1/2$
  (`macMahonSeries_one_one_ne_verbatim_at_one_half`, `not_forall_macMahonSeries_one_verbatim`), and
  repaired in `macMahonSeries_one_eq_inv_tprod_mul_tsum`.
- **Proposition 7.1(b) (`main.tex` lines 594–596, `arXiv:2409.20400v1`)**: prints $U_{t-1}(1, q)$
  on the LHS; refuted at $t = 1, 2$ and $q = 0, 1/2$ (`not_forall_prop71_verbatim`) and repaired in
  `inv_tprod_mul_tsum_macMahonChebyshevSeq_pred`.
-/

public noncomputable section

open UpperHalfPlane hiding I
open Complex Filter Function Polynomial Topology
open scoped ArithmeticFunction.sigma ModularForm Real

namespace Papers.arxiv_2409_20400

section SectionFiveSpecializations

/-- Combined generating series $F(x; a, q) = \sum_{t \ge 0} U_t(a, q)\,x^t$ (`main.tex` 366). -/
def macMahonGenSeries (x a q : ℂ) : ℂ := ∑' t : ℕ, macMahonSeries a t q * x ^ t

/-- Explicit definition of `macMahonGenSeries`. -/
theorem macMahonGenSeries_def (x a q : ℂ) :
    macMahonGenSeries x a q = ∑' t : ℕ, macMahonSeries a t q * x ^ t := by rfl

/-- Core Chebyshev representation of $F(x; a, q)$ (`main.tex` line 368). -/
theorem macMahonGenSeries_eq_tprod_inv_mul_tsum_modifiedChebyshev {a : ℤ}
    (ha : a ∈ macMahonParamSet) (x : ℂ) {q : ℂ} (hq : ‖q‖ < 1) :
    macMahonGenSeries x (a : ℂ) q =
      (∏' m : ℕ, ((1 + (a : ℂ) * q ^ (m + 1) + q ^ (2 * (m + 1))) * (1 - q ^ (m + 1)))⁻¹) *
        ∑' n : ℕ, (modifiedChebyshev ℂ n).eval ((x + (a : ℂ) + 2) / 4) * q ^ (n * (n + 1) / 2) :=
  tsum_macMahonSeries_mul_pow_of_mem_macMahonParamSet ha x hq

/-- General Section 5 `[x^t]` hypergeometric expansion (`main.tex` lines 370–373). -/
theorem macMahonSeries_eq_tprod_inv_mul_tsum_hypergeom {a : ℤ} (ha : a ∈ macMahonParamSet)
    (t : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    macMahonSeries (a : ℂ) t q =
      (∏' m : ℕ, ((1 + (a : ℂ) * q ^ (m + 1) + q ^ (2 * (m + 1))) * (1 - q ^ (m + 1)))⁻¹) *
        ∑' n : ℕ, ((2 * (n : ℂ) + 1) * ∑ k ∈ Finset.range (n + 1),
          (-1 : ℂ) ^ (n + k) * (((n + k + 1).choose (2 * k + 1) : ℂ) / ((n : ℂ) + k + 1)) *
            (k.choose t : ℂ) * ((a : ℂ) + 2) ^ ((k : ℤ) - t)) * q ^ (n * (n + 1) / 2) := by
  rw [macMahonSeries_eq_tprod_inv_mul_tsum_coeff_modifiedChebyshev_of_mem ha t hq]
  congr 1; refine tsum_congr fun n ↦ ?_
  have hc := cast_coeff_modifiedChebyshev_shift_rat (a : ℚ) n t
  rw [Rat.cast_intCast] at hc; rw [hc, coeff_modifiedChebyshev_shift (a : ℚ) n t]; push_cast
  congr 1; congr 1; exact Finset.sum_congr rfl fun k _ ↦ by ring

private lemma multipliable_and_ne_zero_one_sub_pow_mul (d : ℕ) (hd : d ≠ 0) {q : ℂ} (hq : ‖q‖ < 1) :
    Multipliable (fun m : ℕ ↦ 1 - q ^ (d * (m + 1))) ∧ (∏' m : ℕ, (1 - q ^ (d * (m + 1)))) ≠ 0 := by
  have hqd : ‖q ^ d‖ < 1 := TauCeti.norm_pow_lt_one hq hd
  refine ⟨(ModularForm.multipliable_one_sub_pow hqd).congr fun m ↦ by rw [← pow_mul], ?_⟩
  rw [show (∏' m : ℕ, (1 - q ^ (d * (m + 1)))) = ∏' m : ℕ, (1 - (q ^ d) ^ (m + 1)) from
    tprod_congr fun m ↦ by rw [pow_mul]]
  exact TauCeti.tprod_one_sub_pow_ne_zero hqd

private lemma pinv_eq_div (a : ℤ) {q : ℂ} (hq : ‖q‖ < 1) {num den : ℕ → ℂ} (hnum : Multipliable num)
    (hne_num : (∏' m, num m) ≠ 0) (hne_den : (∏' m, den m) ≠ 0)
    (hid : ∀ m, (1 + (a : ℂ) * q ^ (m + 1) + q ^ (2 * (m + 1))) * (1 - q ^ (m + 1)) * num m =
      den m) :
    (∏' m : ℕ, ((1 + (a : ℂ) * q ^ (m + 1) + q ^ (2 * (m + 1))) * (1 - q ^ (m + 1)))⁻¹) =
      (∏' m, num m) / (∏' m, den m) := by
  let f : ℕ → ℂ := fun m ↦ (1 + (a : ℂ) * q ^ (m + 1) + q ^ (2 * (m + 1))) * (1 - q ^ (m + 1))
  have hf : Multipliable f := by
    have hgeom : Summable (fun m : ℕ ↦ (‖(a : ℂ)‖ + 1) * ‖q‖ ^ (m + 1)) :=
      ((summable_nat_add_iff 1).mpr
        (summable_geometric_of_lt_one (norm_nonneg q) hq)).mul_left (‖(a : ℂ)‖ + 1)
    have hq_sum : Summable (fun m : ℕ ↦ ‖(a : ℂ) * q ^ (m + 1) + q ^ (2 * (m + 1))‖) :=
      hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_pow, norm_pow, mul_comm 2, pow_mul, sq]
        nlinarith [pow_nonneg (norm_nonneg q) (m + 1),
          pow_le_one₀ (norm_nonneg q) hq.le (n := m + 1)]
    exact ((multipliable_one_add_of_summable hq_sum).congr fun m ↦ by ring).mul
      (ModularForm.multipliable_one_sub_pow hq)
  have hprod_eq : (∏' m, f m) * (∏' m, num m) = ∏' m, den m := by
    rw [← hf.tprod_mul hnum]; exact tprod_congr hid
  have hf_ne : (∏' m, f m) ≠ 0 := fun h0 ↦ hne_den (by rw [← hprod_eq, h0, zero_mul])
  change (∏' m, (f m)⁻¹) = _; rw [hf.tprod_inv₀ hf_ne, ← hprod_eq]; field_simp [hf_ne, hne_num]

private lemma tprod_pow_eq (d k : ℕ) (hd : d ≠ 0) {q : ℂ} (hq : ‖q‖ < 1) :
    (∏' m : ℕ, (1 - q ^ (d * (m + 1))) ^ k) = (∏' m : ℕ, (1 - q ^ (d * (m + 1)))) ^ k := by
  obtain ⟨hm, _⟩ := multipliable_and_ne_zero_one_sub_pow_mul d hd hq
  induction k with
  | zero => simp
  | succ k ih =>
    have hmk : Multipliable (fun m : ℕ ↦ (1 - q ^ (d * (m + 1))) ^ k) := by
      clear ih; induction k with
      | zero => simp
      | succ j ihj => exact (ihj.mul hm).congr fun m ↦ (pow_succ _ _).symm
    rw [pow_succ, ← ih, ← hmk.tprod_mul hm]; exact tprod_congr fun m ↦ pow_succ _ _

private lemma hasSum_pentagonal_pow (d k : ℕ) (hd : d ≠ 0) {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦
      ((PowerSeries.expand d hd (PowerSeries.pentagonalSeries ℤ) ^ k).coeff n : ℂ) * q ^ n)
      ((∏' m : ℕ, (1 - q ^ (d * (m + 1)))) ^ k) := by
  have hp := hasSum_expand_pentagonalSeries hd hq
  induction k with
  | zero =>
    simpa [pow_zero] using hasSum_single 0
      (f := fun n : ℕ ↦ ((1 : PowerSeries ℤ).coeff n : ℂ) * q ^ n)
      fun n hn ↦ by simp [PowerSeries.coeff_one, hn]
  | succ j ih => simpa only [pow_succ] using hasSum_powerSeries_mul ih hp

private lemma formal_mul_macMahonPowerSeries_eq {a : ℤ} (ha : a ∈ macMahonParamSet) (t : ℕ)
    (D N : PowerSeries ℤ) (c : ℕ → ℤ) {gD gN : ℂ → ℂ}
    (hD : ∀ {q : ℂ}, ‖q‖ < 1 → HasSum (fun k : ℕ ↦ (D.coeff k : ℂ) * q ^ k) (gD q))
    (hN : ∀ {q : ℂ}, ‖q‖ < 1 → HasSum (fun k : ℕ ↦ (N.coeff k : ℂ) * q ^ k) (gN q))
    (hc : ∀ n : ℕ, ((modifiedChebyshev ℂ n).comp ((X + C (a : ℂ) + 2) * C (1 / 4 : ℂ))).coeff t =
      (c n : ℂ))
    (hprod : ∀ {q : ℂ}, ‖q‖ < 1 → gD q *
      (∏' m : ℕ, ((1 + (a : ℂ) * q ^ (m + 1) + q ^ (2 * (m + 1))) * (1 - q ^ (m + 1)))⁻¹) =
        gN q) :
    D * macMahonPowerSeries ℤ a t = N * triangularSeries c := by
  refine PowerSeries.ext fun k ↦ ?_
  have hC := eq_of_hasSum_pow_unitDisk
    (c := fun k ↦ (((D * macMahonPowerSeries ℤ a t).coeff k : ℤ) : ℂ))
    (d := fun k ↦ (((N * triangularSeries c).coeff k : ℤ) : ℂ))
    (g := fun q ↦ gD q * macMahonSeries (a : ℂ) t q)
    (fun {q} hq ↦ hasSum_powerSeries_mul (hD hq)
      (by simpa [macMahonCoeff_def] using hasSum_macMahonCoeff ha t hq))
    (fun {q} hq ↦ by
      rw [macMahonSeries_eq_tprod_inv_mul_tsum_coeff_modifiedChebyshev_of_mem ha t hq,
        ← mul_assoc, hprod hq]
      have hs := summable_norm_coeff_modifiedChebyshev_shift_mul_pow_triangular (a : ℂ) t hq
      exact hasSum_powerSeries_mul (hN hq) (hasSum_triangularSeries
        (hs.of_norm.hasSum.congr_fun fun n ↦ by rw [hc n]))) k
  exact_mod_cast hC

private lemma pinv_neg_two {q : ℂ} (hq : ‖q‖ < 1) :
    (∏' m : ℕ, ((1 + (-2 : ℂ) * q ^ (m + 1) + q ^ (2 * (m + 1))) * (1 - q ^ (m + 1)))⁻¹) =
      1 / (∏' m : ℕ, (1 - q ^ (m + 1))) ^ 3 := by
  obtain ⟨_, hne1⟩ := multipliable_and_ne_zero_one_sub_pow_mul 1 one_ne_zero hq
  have hpow := tprod_pow_eq 1 3 one_ne_zero hq; simp only [one_mul] at hne1 hpow
  have hp := pinv_eq_div (-2) hq (num := fun _ ↦ (1 : ℂ))
    (den := fun m ↦ (1 - q ^ (m + 1)) ^ 3) multipliable_one (by simp)
    (hpow.symm ▸ pow_ne_zero 3 hne1) fun m ↦ by
      simp only [Int.cast_neg, Int.cast_ofNat, mul_one]
      rw [show q ^ (2 * (m + 1)) = (q ^ (m + 1)) ^ 2 by rw [mul_comm, pow_mul]]; ring
  simpa only [Int.cast_neg, Int.cast_ofNat, tprod_one, hpow] using hp

private lemma pinv_two {q : ℂ} (hq : ‖q‖ < 1) :
    (∏' m : ℕ, ((1 + (2 : ℂ) * q ^ (m + 1) + q ^ (2 * (m + 1))) * (1 - q ^ (m + 1)))⁻¹) =
      (∏' m : ℕ, (1 - q ^ (m + 1))) / (∏' m : ℕ, (1 - q ^ (2 * (m + 1)))) ^ 2 := by
  obtain ⟨hm1, hne1⟩ := multipliable_and_ne_zero_one_sub_pow_mul 1 one_ne_zero hq
  obtain ⟨_, hne2⟩ := multipliable_and_ne_zero_one_sub_pow_mul 2 two_ne_zero hq
  have hpow := tprod_pow_eq 2 2 two_ne_zero hq; simp only [one_mul] at hm1 hne1
  have hp := pinv_eq_div 2 hq hm1 hne1 (hpow.symm ▸ pow_ne_zero 2 hne2) fun m ↦ by
    simp only [Int.cast_ofNat]
    rw [show q ^ (2 * (m + 1)) = (q ^ (m + 1)) ^ 2 by rw [mul_comm, pow_mul]]; ring
  simpa only [Int.cast_ofNat, hpow] using hp

private lemma pinv_neg_one {q : ℂ} (hq : ‖q‖ < 1) :
    (∏' m : ℕ, ((1 + (-1 : ℂ) * q ^ (m + 1) + q ^ (2 * (m + 1))) * (1 - q ^ (m + 1)))⁻¹) =
      ((∏' m : ℕ, (1 - q ^ (2 * (m + 1)))) * ∏' m : ℕ, (1 - q ^ (3 * (m + 1)))) /
        ((∏' m : ℕ, (1 - q ^ (m + 1))) ^ 2 * ∏' m : ℕ, (1 - q ^ (6 * (m + 1)))) := by
  obtain ⟨hm1, hne1⟩ := multipliable_and_ne_zero_one_sub_pow_mul 1 one_ne_zero hq
  obtain ⟨hm2, hne2⟩ := multipliable_and_ne_zero_one_sub_pow_mul 2 two_ne_zero hq
  obtain ⟨hm3, hne3⟩ := multipliable_and_ne_zero_one_sub_pow_mul 3 (by decide) hq
  obtain ⟨hm6, hne6⟩ := multipliable_and_ne_zero_one_sub_pow_mul 6 (by decide) hq
  simp only [one_mul] at hm1 hne1; have hnum_eq := hm2.tprod_mul hm3
  have hden_eq : (∏' m, ((1 - q ^ (m + 1)) ^ 2 * (1 - q ^ (6 * (m + 1))))) =
      (∏' m, (1 - q ^ (m + 1))) ^ 2 * ∏' m, (1 - q ^ (6 * (m + 1))) := by
    rw [((hm1.mul hm1).congr fun m ↦ (sq _).symm).tprod_mul hm6]
    have hsq := tprod_pow_eq 1 2 one_ne_zero hq; simp only [one_mul] at hsq; rw [hsq]
  have hp := pinv_eq_div (-1) hq (hm2.mul hm3) (hnum_eq ▸ mul_ne_zero hne2 hne3)
    (hden_eq ▸ mul_ne_zero (pow_ne_zero 2 hne1) hne6) fun m ↦ by
      simp only [Int.cast_neg, Int.cast_one]
      rw [show q ^ (2 * (m + 1)) = (q ^ (m + 1)) ^ 2 by rw [mul_comm, pow_mul],
        show q ^ (3 * (m + 1)) = (q ^ (m + 1)) ^ 3 by rw [mul_comm, pow_mul],
        show q ^ (6 * (m + 1)) = (q ^ (m + 1)) ^ 6 by rw [mul_comm, pow_mul]]; ring
  simpa only [Int.cast_neg, Int.cast_one, hnum_eq, hden_eq] using hp

private lemma pinv_zero {q : ℂ} (hq : ‖q‖ < 1) :
    (∏' m : ℕ, ((1 + (0 : ℂ) * q ^ (m + 1) + q ^ (2 * (m + 1))) * (1 - q ^ (m + 1)))⁻¹) =
      (∏' m : ℕ, (1 - q ^ (2 * (m + 1)))) /
        ((∏' m : ℕ, (1 - q ^ (m + 1))) * ∏' m : ℕ, (1 - q ^ (4 * (m + 1)))) := by
  obtain ⟨hm1, hne1⟩ := multipliable_and_ne_zero_one_sub_pow_mul 1 one_ne_zero hq
  obtain ⟨hm2, hne2⟩ := multipliable_and_ne_zero_one_sub_pow_mul 2 two_ne_zero hq
  obtain ⟨hm4, hne4⟩ := multipliable_and_ne_zero_one_sub_pow_mul 4 (by decide) hq
  simp only [one_mul] at hm1 hne1; have hden_eq := hm1.tprod_mul hm4
  have hp := pinv_eq_div 0 hq hm2 hne2 (hden_eq ▸ mul_ne_zero hne1 hne4) fun m ↦ by
    simp only [Int.cast_zero, zero_mul, add_zero]
    rw [show q ^ (2 * (m + 1)) = (q ^ (m + 1)) ^ 2 by rw [mul_comm, pow_mul],
      show q ^ (4 * (m + 1)) = (q ^ (m + 1)) ^ 4 by rw [mul_comm, pow_mul]]; ring
  simpa only [Int.cast_zero, hden_eq] using hp

/-- **Section 5 specialization $a = -2$ (`\label{Mac-2}`, `main.tex` line 378, analytic form)**. -/
theorem macMahonSeries_neg_two (t : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    macMahonSeries (-2) t q =
      (∏' m : ℕ, (1 - q ^ (m + 1)))⁻¹ ^ 3 *
        ∑' n : ℕ, (-1 : ℂ) ^ (n + t) * ((2 * (n : ℂ) + 1) / (2 * (t : ℂ) + 1)) *
          ((n + t).choose (2 * t) : ℂ) * q ^ (n * (n + 1) / 2) := by
  have hm : (-2 : ℤ) ∈ macMahonParamSet := abs_le_two_iff_mem_macMahonParamSet.mp (by norm_num)
  have hth := macMahonSeries_eq_tprod_inv_mul_tsum_coeff_modifiedChebyshev_of_mem hm t hq
  simp only [Int.cast_neg, Int.cast_ofNat] at hth
  rw [hth, pinv_neg_two hq, one_div, inv_pow]; congr 1; refine tsum_congr fun n ↦ ?_
  have hc := cast_coeff_modifiedChebyshev_shift_rat (-2 : ℚ) n t
  simp only [Rat.cast_neg, Rat.cast_ofNat] at hc
  rw [hc, show (X + C (-2 : ℚ) + 2) * C (1 / 4 : ℚ) = X * C (1 / 4 : ℚ) by
    rw [map_neg, map_ofNat]; ring, coeff_modifiedChebyshev_div_four n t]; push_cast; ring

/-- **Section 5 specialization $a = -2$ (formal power-series form)**. -/
theorem pentagonalSeries_cube_mul_macMahonPowerSeries_neg_two (t : ℕ) :
    (PowerSeries.pentagonalSeries ℤ) ^ 3 * macMahonPowerSeries ℤ (-2) t =
      triangularSeries (fun n ↦ (-1 : ℤ) ^ (n + t) *
        (((n + t + 1).choose (2 * t + 1) + (n + t).choose (2 * t + 1) : ℕ) : ℤ)) := by
  have hm : (-2 : ℤ) ∈ macMahonParamSet := abs_le_two_iff_mem_macMahonParamSet.mp (by norm_num)
  simpa only [one_mul] using
    formal_mul_macMahonPowerSeries_eq hm t ((PowerSeries.pentagonalSeries ℤ) ^ 3) 1
      (fun n ↦ (-1 : ℤ) ^ (n + t) *
        (((n + t + 1).choose (2 * t + 1) + (n + t).choose (2 * t + 1) : ℕ) : ℤ))
      (gD := fun q ↦ (∏' m : ℕ, (1 - q ^ (m + 1))) ^ 3) (gN := fun _ ↦ 1)
      (fun {q} hq ↦ by simpa [PowerSeries.expand_one, one_mul] using
        hasSum_pentagonal_pow 1 3 one_ne_zero hq)
      (fun {q} hq ↦ by simpa using hasSum_pentagonal_pow 1 0 one_ne_zero hq)
      (fun n ↦ by
        have hc := cast_coeff_modifiedChebyshev_shift_rat (-2 : ℚ) n t
        simp only [Int.cast_neg, Int.cast_ofNat, Rat.cast_neg, Rat.cast_ofNat] at hc ⊢
        rw [hc, show (X + C (-2 : ℚ) + 2) * C (1 / 4 : ℚ) = X * C (1 / 4 : ℚ) by
          rw [map_neg, map_ofNat]; ring, coeff_modifiedChebyshev_div_four_eq_add_choose n t]
        push_cast; rfl)
      (fun {q} hq ↦ by
        have hne := pow_ne_zero 3 (TauCeti.tprod_one_sub_pow_ne_zero hq)
        simp only [Int.cast_neg, Int.cast_ofNat]; rw [pinv_neg_two hq, mul_one_div_cancel hne])

/-- **Section 5 specialization $a = 2$ (`\label{Mac2}`, `main.tex` line 387, analytic form)**. -/
theorem macMahonSeries_two (t : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    macMahonSeries 2 t q =
      (∏' m : ℕ, (1 - q ^ (m + 1))) / (∏' m : ℕ, (1 - q ^ (2 * (m + 1)))) ^ 2 *
        ∑' n : ℕ, ((n + t).choose (2 * t) : ℂ) * q ^ (n * (n + 1) / 2) := by
  have hm : (2 : ℤ) ∈ macMahonParamSet := abs_le_two_iff_mem_macMahonParamSet.mp (by norm_num)
  have hth := macMahonSeries_eq_tprod_inv_mul_tsum_coeff_modifiedChebyshev_of_mem hm t hq
  simp only [Int.cast_ofNat] at hth; rw [hth, pinv_two hq]; congr 1; refine tsum_congr fun n ↦ ?_
  have hc := cast_coeff_modifiedChebyshev_shift_rat (2 : ℚ) n t
  simp only [Rat.cast_ofNat] at hc
  rw [hc, show (X + C (2 : ℚ) + 2 : ℚ[X]) = X + 4 by rw [map_ofNat]; ring,
    coeff_modifiedChebyshev_add_four_div_four n t]; push_cast; rfl

/-- **Section 5 specialization $a = 2$ (formal power-series form)**. -/
theorem expand_two_sq_mul_macMahonPowerSeries_two (t : ℕ) :
    PowerSeries.expand 2 (by decide) (PowerSeries.pentagonalSeries ℤ) ^ 2 *
        macMahonPowerSeries ℤ 2 t =
      PowerSeries.pentagonalSeries ℤ *
        triangularSeries (fun n ↦ ((n + t).choose (2 * t) : ℤ)) := by
  have hm : (2 : ℤ) ∈ macMahonParamSet := abs_le_two_iff_mem_macMahonParamSet.mp (by norm_num)
  exact formal_mul_macMahonPowerSeries_eq hm t
    (PowerSeries.expand 2 (by decide) (PowerSeries.pentagonalSeries ℤ) ^ 2)
    (PowerSeries.pentagonalSeries ℤ)
    (fun n ↦ ((n + t).choose (2 * t) : ℤ))
    (gD := fun q ↦ (∏' m : ℕ, (1 - q ^ (2 * (m + 1)))) ^ 2)
    (gN := fun q ↦ ∏' m : ℕ, (1 - q ^ (m + 1)))
    (fun {q} hq ↦ hasSum_pentagonal_pow 2 2 two_ne_zero hq)
    (fun {q} hq ↦ hasSum_pentagonalSeries hq)
    (fun n ↦ by
      have hc := cast_coeff_modifiedChebyshev_shift_rat (2 : ℚ) n t
      simp only [Int.cast_ofNat, Rat.cast_ofNat] at hc ⊢
      rw [hc, show (X + C (2 : ℚ) + 2 : ℚ[X]) = X + 4 by rw [map_ofNat]; ring,
        coeff_modifiedChebyshev_add_four_div_four n t]; simp)
    (fun {q} hq ↦ by
      obtain ⟨_, hne2⟩ := multipliable_and_ne_zero_one_sub_pow_mul 2 two_ne_zero hq
      simp only [Int.cast_ofNat]; rw [pinv_two hq, mul_div_cancel₀ _ (pow_ne_zero 2 hne2)])

/-- **Section 5 specialization $a = -1$ (`main.tex` lines 393–394, analytic form)**. -/
theorem macMahonSeries_neg_one (t : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    macMahonSeries (-1) t q =
      ((∏' m : ℕ, (1 - q ^ (2 * (m + 1)))) * ∏' m : ℕ, (1 - q ^ (3 * (m + 1)))) /
        ((∏' m : ℕ, (1 - q ^ (m + 1))) ^ 2 * ∏' m : ℕ, (1 - q ^ (6 * (m + 1)))) *
        ∑' n : ℕ, (∑ k ∈ Finset.range (n + 1),
          (-1 : ℂ) ^ (n + k) * (2 * (n : ℂ) + 1) *
            (((n + k + 1).choose (2 * k + 1) : ℂ) / ((n : ℂ) + k + 1)) *
            (k.choose t : ℂ)) * q ^ (n * (n + 1) / 2) := by
  have hm : (-1 : ℤ) ∈ macMahonParamSet := abs_le_two_iff_mem_macMahonParamSet.mp (by norm_num)
  have hth := macMahonSeries_eq_tprod_inv_mul_tsum_hypergeom hm t hq
  simp only [Int.cast_neg, Int.cast_one] at hth
  rw [hth, pinv_neg_one hq]; congr 1; refine tsum_congr fun n ↦ ?_
  rw [Finset.mul_sum]; congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [show (-1 : ℂ) + 2 = 1 by norm_num, one_zpow, mul_one]; ring

/-- **Section 5 specialization $a = -1$ (formal power-series form)**. -/
theorem pentagonal_sq_expand_six_mul_macMahonPowerSeries_neg_one (t : ℕ) :
    ((PowerSeries.pentagonalSeries ℤ) ^ 2 *
        PowerSeries.expand 6 (by decide) (PowerSeries.pentagonalSeries ℤ)) *
        macMahonPowerSeries ℤ (-1) t =
      (PowerSeries.expand 2 (by decide) (PowerSeries.pentagonalSeries ℤ) *
        PowerSeries.expand 3 (by decide) (PowerSeries.pentagonalSeries ℤ)) *
        triangularSeries (shiftedChebyshevIntCoeff (-1) t) := by
  have hm : (-1 : ℤ) ∈ macMahonParamSet := abs_le_two_iff_mem_macMahonParamSet.mp (by norm_num)
  exact formal_mul_macMahonPowerSeries_eq hm t
    ((PowerSeries.pentagonalSeries ℤ) ^ 2 *
      PowerSeries.expand 6 (by decide) (PowerSeries.pentagonalSeries ℤ))
    (PowerSeries.expand 2 (by decide) (PowerSeries.pentagonalSeries ℤ) *
      PowerSeries.expand 3 (by decide) (PowerSeries.pentagonalSeries ℤ))
    (shiftedChebyshevIntCoeff (-1) t)
    (gD := fun q ↦ (∏' m : ℕ, (1 - q ^ (m + 1))) ^ 2 * ∏' m : ℕ, (1 - q ^ (6 * (m + 1))))
    (gN := fun q ↦ (∏' m : ℕ, (1 - q ^ (2 * (m + 1)))) * ∏' m : ℕ, (1 - q ^ (3 * (m + 1))))
    (fun {q} hq ↦ hasSum_powerSeries_mul
      (by simpa [PowerSeries.expand_one, one_mul] using hasSum_pentagonal_pow 1 2 one_ne_zero hq)
      (hasSum_expand_pentagonalSeries (d := 6) (by decide) hq))
    (fun {q} hq ↦ hasSum_powerSeries_mul (hasSum_expand_pentagonalSeries (d := 2) (by decide) hq)
      (hasSum_expand_pentagonalSeries (d := 3) (by decide) hq))
    (fun n ↦ cast_shiftedChebyshevIntCoeff (-1) t n)
    (fun {q} hq ↦ by
      obtain ⟨_, hne6⟩ := multipliable_and_ne_zero_one_sub_pow_mul 6 (by decide) hq
      have hne := mul_ne_zero (pow_ne_zero 2 (TauCeti.tprod_one_sub_pow_ne_zero hq)) hne6
      simp only [Int.cast_neg, Int.cast_one]; rw [pinv_neg_one hq, mul_div_cancel₀ _ hne])

/-- **Repaired Section 5 specialization $a = 1$ (`main.tex` lines 396–397 with $(-1)^{n+k}$)**. -/
theorem macMahonSeries_one_eq_inv_tprod_mul_tsum (t : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    macMahonSeries 1 t q =
      (∏' m : ℕ, (1 - q ^ (3 * (m + 1))))⁻¹ *
        ∑' n : ℕ, (∑ k ∈ Finset.range (n + 1),
          (-1 : ℂ) ^ (n + k) * (2 * (n : ℂ) + 1) *
            (((n + k + 1).choose (2 * k + 1) : ℂ) / ((n : ℂ) + k + 1)) *
            (k.choose t : ℂ) * (3 : ℂ) ^ ((k : ℤ) - t)) * q ^ (n * (n + 1) / 2) := by
  obtain ⟨_, hne3⟩ := multipliable_and_ne_zero_one_sub_pow_mul 3 (by decide) hq
  have hinv := congrArg ((∏' m : ℕ, (1 - q ^ (3 * (m + 1))))⁻¹ * ·)
    (tprod_one_sub_pow_three_mul_macMahonSeries_one t hq)
  rw [← mul_assoc, inv_mul_cancel₀ hne3, one_mul] at hinv; rw [hinv]; congr 1
  refine tsum_congr fun n ↦ ?_
  have hc := cast_shiftedChebyshevIntCoeff 1 t n
  have hr := cast_coeff_modifiedChebyshev_shift_rat 1 n t
  simp only [Int.cast_one, Rat.cast_one] at hc hr
  rw [← hc, hr, coeff_modifiedChebyshev_shift 1 n t, Finset.mul_sum]; push_cast
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [show (1 : ℂ) + 2 = 3 by norm_num]; ring

/-- Integer inner sum of the verbatim printed `main.tex` line-397 formula (with $(-1)^k$). -/
def verbatimOneCoeff (t n : ℕ) : ℤ := (-1 : ℤ) ^ n * shiftedChebyshevIntCoeff 1 t n

/-- Relation between `verbatimOneCoeff` and the printed $(-1)^k$ sum at `main.tex` line 397. -/
theorem cast_verbatimOneCoeff_eq_sum (t n : ℕ) :
    (verbatimOneCoeff t n : ℂ) =
      ∑ k ∈ Finset.range (n + 1),
        (-1 : ℂ) ^ k * (2 * (n : ℂ) + 1) *
          (((n + k + 1).choose (2 * k + 1) : ℂ) / ((n : ℂ) + k + 1)) *
          (k.choose t : ℂ) * (3 : ℂ) ^ ((k : ℤ) - t) := by
  have hc := cast_shiftedChebyshevIntCoeff 1 t n
  have hr := cast_coeff_modifiedChebyshev_shift_rat 1 n t
  simp only [Int.cast_one, Rat.cast_one] at hc hr
  rw [verbatimOneCoeff, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, ← hc, hr,
    coeff_modifiedChebyshev_shift 1 n t]; push_cast
  rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsign : (-1 : ℂ) ^ n * (-1 : ℂ) ^ (n + k) = (-1 : ℂ) ^ k := by
    rw [pow_add, ← mul_assoc, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul]
  rw [show (1 : ℂ) + 2 = 3 by norm_num]
  have hmul : (-1 : ℂ) ^ n * ((2 * (n : ℂ) + 1) * ((-1 : ℂ) ^ (n + k) *
      ((n + k + 1).choose (2 * k + 1) : ℂ) / ((n : ℂ) + k + 1) * (k.choose t : ℂ) *
      (3 : ℂ) ^ ((k : ℤ) - t))) =
      ((-1 : ℂ) ^ n * ((-1 : ℂ) ^ n * (-1 : ℂ) ^ k)) * (2 * (n : ℂ) + 1) *
        (((n + k + 1).choose (2 * k + 1) : ℂ) / ((n : ℂ) + k + 1)) *
        (k.choose t : ℂ) * (3 : ℂ) ^ ((k : ℤ) - t) := by rw [pow_add]; ring
  rw [hmul, ← pow_add, hsign]

/-- **Formal `[X^1]` erratum counterexample (`main.tex` line 397)**: $-1 \ne 1$. -/
theorem coeff_one_verbatim_macMahon_one_ne :
    (triangularSeries (verbatimOneCoeff 1)).coeff 1 ≠
      (PowerSeries.expand 3 (by decide) (PowerSeries.pentagonalSeries ℤ) *
        macMahonPowerSeries ℤ 1 1).coeff 1 := by
  rw [expand_three_pentagonalSeries_mul_macMahonPowerSeries_one 1,
    show (1 : ℕ) = 1 * (1 + 1) / 2 by rfl, coeff_triangularSeries_triangular,
    coeff_triangularSeries_triangular, verbatimOneCoeff, shiftedChebyshevIntCoeff_def]
  decide

private lemma abs_macMahonChebyshevSeq_zero_le (n : ℕ) : |macMahonChebyshevSeq 0 n| ≤ 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp [macMahonChebyshevSeq_zero_zero]
    | 1 => simp [macMahonChebyshevSeq_zero_one]
    | 2 =>
      have h := macMahonChebyshevSeq_zero_recurrence 0
      rw [macMahonChebyshevSeq_zero_one, macMahonChebyshevSeq_zero_zero] at h
      rw [show macMahonChebyshevSeq 0 2 = -1 by linarith]; norm_num
    | m + 3 =>
      have h1 := macMahonChebyshevSeq_zero_recurrence (m + 1)
      have h0 := macMahonChebyshevSeq_zero_recurrence m
      rw [show macMahonChebyshevSeq 0 (m + 3) = -macMahonChebyshevSeq 0 m by linarith, abs_neg]
      exact ih m (by omega)

private lemma macMahonChebyshevSeq_one_init :
    macMahonChebyshevSeq 1 0 = 0 ∧ macMahonChebyshevSeq 1 1 = 1 ∧
      macMahonChebyshevSeq 1 2 = 1 ∧ macMahonChebyshevSeq 1 3 = -1 := by
  have hf0 : macMahonChebyshevSeq 1 0 = 0 := macMahonChebyshevSeq_succ_zero 0
  have hf1 : macMahonChebyshevSeq 1 1 = 1 := by
    have h1 := macMahonChebyshevSeq_succ_one_sub_zero 0
    rwa [macMahonChebyshevSeq_succ_zero, sub_zero, macMahonChebyshevSeq_zero_zero] at h1
  have hf2 : macMahonChebyshevSeq 1 2 = 1 := by
    have hr := macMahonChebyshevSeq_succ_recurrence 0 0
    rw [hf0, hf1, macMahonChebyshevSeq_zero_one] at hr; linarith
  have hf3 : macMahonChebyshevSeq 1 3 = -1 := by
    have hr := macMahonChebyshevSeq_succ_recurrence 0 1
    have hz := macMahonChebyshevSeq_zero_recurrence 0
    rw [macMahonChebyshevSeq_zero_one, macMahonChebyshevSeq_zero_zero] at hz
    change macMahonChebyshevSeq 1 3 - macMahonChebyshevSeq 1 2 + macMahonChebyshevSeq 1 1 =
      macMahonChebyshevSeq 0 2 at hr
    rw [hf1, hf2] at hr; linarith
  exact ⟨hf0, hf1, hf2, hf3⟩

private lemma abs_macMahonChebyshevSeq_one_le (n : ℕ) : |macMahonChebyshevSeq 1 n| ≤ (n : ℚ) := by
  obtain ⟨hf0, hf1, hf2, _⟩ := macMahonChebyshevSeq_one_init
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp [hf0]
    | 1 => rw [hf1]; norm_num
    | 2 => rw [hf2]; norm_num
    | m + 3 =>
      have hr1 := macMahonChebyshevSeq_succ_recurrence 0 (m + 1)
      have hr0 := macMahonChebyshevSeq_succ_recurrence 0 m
      rw [show macMahonChebyshevSeq 1 (m + 3) = -macMahonChebyshevSeq 1 m +
          macMahonChebyshevSeq 0 (m + 2) + macMahonChebyshevSeq 0 (m + 1) by linarith]
      have hm := ih m (by omega)
      have ha2 := abs_macMahonChebyshevSeq_zero_le (m + 2)
      have ha1 := abs_macMahonChebyshevSeq_zero_le (m + 1)
      push_cast; linarith [abs_add_le (-macMahonChebyshevSeq 1 m + macMahonChebyshevSeq 0 (m + 2))
        (macMahonChebyshevSeq 0 (m + 1)), abs_add_le (-macMahonChebyshevSeq 1 m)
        (macMahonChebyshevSeq 0 (m + 2)), abs_neg (macMahonChebyshevSeq 1 m)]

private lemma shiftedChebyshevIntCoeff_one_eq_macMahonChebyshevSeq (t n : ℕ) :
    (shiftedChebyshevIntCoeff 1 t n : ℚ) = macMahonChebyshevSeq t n := by
  have hc := coeff_modifiedChebyshev_shift_intCast_eq_sum_Icc 1 n t
  rw [← shiftedChebyshevIntCoeff_def] at hc
  rw [macMahonChebyshevSeq_eq_coeff_modifiedChebyshev, ← hc]
  congr 2; rw [Int.cast_one, map_one, map_ofNat, show (X + 1 + 2 : ℚ[X]) = X + 3 by ring]

private lemma summable_macMahonChebyshevSeq_shift (t s : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ ↦ (macMahonChebyshevSeq t (n + s) : ℂ) * q ^ (n * (n + 1) / 2)) := by
  have hmaj := (summable_pow_mul_norm_pow_triangular (B := 3) (by norm_num) hq).mul_left
    ((3 : ℝ) ^ s)
  refine (hmaj.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_).of_norm
  rw [norm_mul, norm_pow, ← mul_assoc, ← pow_add, add_comm s n]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [← shiftedChebyshevIntCoeff_one_eq_macMahonChebyshevSeq, Rat.cast_intCast,
    ← cast_shiftedChebyshevIntCoeff 1 t (n + s), Int.cast_one]
  simpa only [norm_one, show (1 : ℝ) + 2 = 3 by norm_num] using
    norm_coeff_modifiedChebyshev_shift_le (1 : ℂ) (n + s) t

private lemma ne_tsum_triangular_half {a b : ℕ → ℝ} {aC bC : ℕ → ℂ}
    (haC : Summable (fun n ↦ aC n * (1 / 2 : ℂ) ^ (n * (n + 1) / 2)))
    (hbC : Summable (fun n ↦ bC n * (1 / 2 : ℂ) ^ (n * (n + 1) / 2)))
    (ha_eq : ∀ n, aC n = (a n : ℂ)) (hb_eq : ∀ n, bC n = (b n : ℂ))
    (hu : ∀ n, |a n - b n| ≤ 2 * (n : ℝ) + 1)
    (hinit : 1 / 2 < |(a 0 - b 0) + (a 1 - b 1) * (1 / 2) + (a 2 - b 2) * (1 / 8)|) :
    (∑' n : ℕ, aC n * (1 / 2 : ℂ) ^ (n * (n + 1) / 2)) ≠
      ∑' n : ℕ, bC n * (1 / 2 : ℂ) ^ (n * (n + 1) / 2) := by
  intro heq
  let u : ℕ → ℝ := fun n ↦ a n - b n
  have hq : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  have h3_bound : ∀ n : ℕ, 2 * (n : ℝ) + 1 ≤ 3 * (3 : ℝ) ^ n := fun n ↦ by
    induction n with
    | zero => norm_num
    | succ k ih =>
      have hpow : (1 : ℝ) ≤ (3 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      rw [pow_succ]; push_cast; nlinarith
  have hmaj : Summable (fun n : ℕ ↦ 3 * ((3 : ℝ) ^ n * (1 / 2 : ℝ) ^ (n * (n + 1) / 2))) :=
    ((summable_pow_mul_norm_pow_triangular (B := 3) (by norm_num) hq).congr fun n ↦ by
      rw [one_div, norm_inv, Complex.norm_ofNat, inv_pow, one_div, inv_pow]).mul_left 3
  have hsum : Summable (fun n : ℕ ↦ u n * (1 / 2 : ℝ) ^ (n * (n + 1) / 2)) := by
    refine (hmaj.of_nonneg_of_le (fun _ ↦ abs_nonneg _) fun n ↦ ?_).of_abs
    have hp : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (n * (n + 1) / 2) := by positivity
    rw [abs_mul, abs_of_nonneg hp, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((hu n).trans (h3_bound n)) hp
  have hzero : (∑' n : ℕ, u n * (1 / 2 : ℝ) ^ (n * (n + 1) / 2)) = 0 := by
    refine Complex.ofReal_eq_zero.mp ?_
    rw [Complex.ofReal_tsum]
    have hcongr : (∑' n : ℕ, ((u n * (1 / 2 : ℝ) ^ (n * (n + 1) / 2) : ℝ) : ℂ)) =
        ∑' n : ℕ, (aC n * (1 / 2 : ℂ) ^ (n * (n + 1) / 2) -
          bC n * (1 / 2 : ℂ) ^ (n * (n + 1) / 2)) :=
      tsum_congr fun n ↦ by rw [ha_eq n, hb_eq n]; dsimp [u]; push_cast; ring
    rw [hcongr, (haC.hasSum.sub hbC.hasSum).tsum_eq, heq, sub_self]
  have hsplit := hsum.sum_add_tsum_nat_add 3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, hzero] at hsplit
  have h16_bound : ∀ k : ℕ, 2 * ((k + 3 : ℕ) : ℝ) + 1 ≤ 16 * (2 : ℝ) ^ k := fun k ↦ by
    induction k with
    | zero => norm_num
    | succ m ihm =>
      have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
      rw [pow_succ]; push_cast at ihm ⊢; nlinarith
  have hgeom : Summable (fun k : ℕ ↦ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hterm : ∀ k : ℕ, |u (k + 3) * (1 / 2 : ℝ) ^ ((k + 3) * (k + 3 + 1) / 2)| ≤
      (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k := fun k ↦ by
    have hp : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ ((k + 3) * (k + 4) / 2) := by positivity
    have hexp : 2 * k + 6 ≤ (k + 3) * (k + 4) / 2 := by
      have h2 := Nat.mul_div_cancel' (Nat.even_mul_succ_self (k + 3)).two_dvd
      rw [show k + 3 + 1 = k + 4 by omega] at h2; nlinarith
    have hp_le : (1 / 2 : ℝ) ^ ((k + 3) * (k + 4) / 2) ≤ (1 / 2 : ℝ) ^ (2 * k + 6) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hexp
    rw [show k + 3 + 1 = k + 4 by omega, abs_mul, abs_of_nonneg hp]
    calc |u (k + 3)| * (1 / 2 : ℝ) ^ ((k + 3) * (k + 4) / 2)
        ≤ (16 * (2 : ℝ) ^ k) * (1 / 2 : ℝ) ^ (2 * k + 6) :=
          mul_le_mul ((hu (k + 3)).trans (h16_bound k)) hp_le hp (by positivity)
      _ = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k := by
          rw [pow_add, pow_mul, show (1 / 2 : ℝ) ^ 2 = (2 : ℝ)⁻¹ * (1 / 2) by norm_num, mul_pow]
          have h2k : (2 : ℝ) ^ k * ((2 : ℝ)⁻¹) ^ k = 1 := by rw [← mul_pow]; norm_num
          calc 16 * (2 : ℝ) ^ k * ((((2 : ℝ)⁻¹) ^ k * (1 / 2 : ℝ) ^ k) * (1 / 2 : ℝ) ^ 6)
              = 16 * ((2 : ℝ) ^ k * ((2 : ℝ)⁻¹) ^ k) * (1 / 2 : ℝ) ^ 6 * (1 / 2 : ℝ) ^ k := by
                ring
            _ = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k := by rw [h2k]; norm_num
  have htsum_abs : Summable (fun k : ℕ ↦
      ‖u (k + 3) * (1 / 2 : ℝ) ^ ((k + 3) * (k + 3 + 1) / 2)‖) :=
    hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ by rw [Real.norm_eq_abs]; exact hterm k
  have htail : |∑' k : ℕ, u (k + 3) * (1 / 2 : ℝ) ^ ((k + 3) * (k + 3 + 1) / 2)| ≤ 1 / 2 := by
    have hnorm := norm_tsum_le_tsum_norm htsum_abs; rw [Real.norm_eq_abs] at hnorm
    refine hnorm.trans ((htsum_abs.tsum_le_tsum (fun k ↦ by
      rw [Real.norm_eq_abs]; exact hterm k) hgeom).trans ?_)
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  have heq_neg : u 0 + u 1 * (1 / 2) + u 2 * (1 / 8) =
      -∑' k : ℕ, u (k + 3) * (1 / 2 : ℝ) ^ ((k + 3) * (k + 3 + 1) / 2) := by
    norm_num at hsplit; linarith
  have h012 : |u 0 + u 1 * (1 / 2) + u 2 * (1 / 8)| ≤ 1 / 2 := by rw [heq_neg, abs_neg]; exact htail
  dsimp [u] at h012; linarith

/-- **Analytic erratum counterexample (`main.tex` line 397)** at $t = 1, q = 1/2$. -/
theorem macMahonSeries_one_one_ne_verbatim_at_one_half :
    macMahonSeries 1 1 (1 / 2 : ℂ) ≠
      (∏' m : ℕ, (1 - (1 / 2 : ℂ) ^ (3 * (m + 1))))⁻¹ *
        ∑' n : ℕ, (∑ k ∈ Finset.range (n + 1),
          (-1 : ℂ) ^ k * (2 * (n : ℂ) + 1) *
            (((n + k + 1).choose (2 * k + 1) : ℂ) / ((n : ℂ) + k + 1)) *
            (k.choose 1 : ℂ) * (3 : ℂ) ^ ((k : ℤ) - 1)) * (1 / 2 : ℂ) ^ (n * (n + 1) / 2) := by
  have hq : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  obtain ⟨_, hne3⟩ := multipliable_and_ne_zero_one_sub_pow_mul 3 (by decide) hq
  have hinv_eq : macMahonSeries 1 1 (1 / 2 : ℂ) =
      (∏' m : ℕ, (1 - (1 / 2 : ℂ) ^ (3 * (m + 1))))⁻¹ *
        ∑' n : ℕ, (shiftedChebyshevIntCoeff 1 1 n : ℂ) * (1 / 2 : ℂ) ^ (n * (n + 1) / 2) := by
    have h1 := congrArg ((∏' m : ℕ, (1 - (1 / 2 : ℂ) ^ (3 * (m + 1))))⁻¹ * ·)
      (tprod_one_sub_pow_three_mul_macMahonSeries_one 1 hq)
    rwa [← mul_assoc, inv_mul_cancel₀ hne3, one_mul] at h1
  have hrhs : (∑' n : ℕ, (∑ k ∈ Finset.range (n + 1),
        (-1 : ℂ) ^ k * (2 * (n : ℂ) + 1) *
          (((n + k + 1).choose (2 * k + 1) : ℂ) / ((n : ℂ) + k + 1)) *
          (k.choose 1 : ℂ) * (3 : ℂ) ^ ((k : ℤ) - 1)) * (1 / 2 : ℂ) ^ (n * (n + 1) / 2)) =
      ∑' n : ℕ, (verbatimOneCoeff 1 n : ℂ) * (1 / 2 : ℂ) ^ (n * (n + 1) / 2) :=
    tsum_congr fun n ↦ by
      have hc := cast_verbatimOneCoeff_eq_sum 1 n; simp only [Nat.cast_one] at hc; rw [hc]
  rw [hinv_eq, hrhs]; intro heq
  have hsA : Summable (fun n : ℕ ↦
      (shiftedChebyshevIntCoeff 1 1 n : ℂ) * (1 / 2 : ℂ) ^ (n * (n + 1) / 2)) :=
    (summable_macMahonChebyshevSeq_shift 1 0 hq).congr fun n ↦ by
      rw [add_zero, ← shiftedChebyshevIntCoeff_one_eq_macMahonChebyshevSeq, Rat.cast_intCast]
  have hsB : Summable (fun n : ℕ ↦
      (verbatimOneCoeff 1 n : ℂ) * (1 / 2 : ℂ) ^ (n * (n + 1) / 2)) :=
    hsA.norm.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ by
      simp [verbatimOneCoeff]) |>.of_norm
  have hb_all : ∀ n, |(shiftedChebyshevIntCoeff 1 1 n : ℝ)| ≤ n := fun n ↦ by
    have hq_le := abs_macMahonChebyshevSeq_one_le n
    rw [← shiftedChebyshevIntCoeff_one_eq_macMahonChebyshevSeq] at hq_le; exact_mod_cast hq_le
  have hs0 : shiftedChebyshevIntCoeff 1 1 0 = 0 := by rw [shiftedChebyshevIntCoeff_def]; decide
  have hs1 : shiftedChebyshevIntCoeff 1 1 1 = 1 := by rw [shiftedChebyshevIntCoeff_def]; decide
  have hs2 : shiftedChebyshevIntCoeff 1 1 2 = 1 := by rw [shiftedChebyshevIntCoeff_def]; decide
  exact ne_tsum_triangular_half
    (a := fun n ↦ (shiftedChebyshevIntCoeff 1 1 n : ℝ))
    (b := fun n ↦ (verbatimOneCoeff 1 n : ℝ))
    hsA hsB (fun _ ↦ by norm_cast) (fun _ ↦ by norm_cast)
    (fun n ↦ by
      have hv : |(verbatimOneCoeff 1 n : ℝ)| ≤ n := by
        dsimp [verbatimOneCoeff]; rw [Int.cast_mul, abs_mul, Int.cast_pow, Int.cast_neg,
          Int.cast_one, abs_pow, abs_neg, abs_one, one_pow, one_mul]; exact hb_all n
      linarith [abs_sub (shiftedChebyshevIntCoeff 1 1 n : ℝ) (verbatimOneCoeff 1 n : ℝ),
        hb_all n, hv])
    (by dsimp [verbatimOneCoeff]; rw [hs0, hs1, hs2]; norm_num)
    (mul_left_cancel₀ (inv_ne_zero hne3) heq)

/-- Universal negation of the verbatim printed `main.tex` line-397 formula on $\|q\| < 1$. -/
theorem not_forall_macMahonSeries_one_verbatim :
    ¬ ∀ (t : ℕ) {q : ℂ}, ‖q‖ < 1 →
      macMahonSeries 1 t q =
        (∏' m : ℕ, (1 - q ^ (3 * (m + 1))))⁻¹ *
          ∑' n : ℕ, (∑ k ∈ Finset.range (n + 1),
            (-1 : ℂ) ^ k * (2 * (n : ℂ) + 1) *
              (((n + k + 1).choose (2 * k + 1) : ℂ) / ((n : ℂ) + k + 1)) *
              (k.choose t : ℂ) * (3 : ℂ) ^ ((k : ℤ) - t)) * q ^ (n * (n + 1) / 2) :=
  fun h ↦ macMahonSeries_one_one_ne_verbatim_at_one_half (h 1 (by norm_num))

/-- **Section 5 specialization $a = 0$ (`main.tex` lines 402–403, analytic form)**. -/
theorem macMahonSeries_zero_param (t : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    macMahonSeries 0 t q =
      (∏' m : ℕ, (1 - q ^ (2 * (m + 1)))) /
        ((∏' m : ℕ, (1 - q ^ (m + 1))) * ∏' m : ℕ, (1 - q ^ (4 * (m + 1)))) *
        ∑' n : ℕ, (-1 : ℂ) ^ (n + (n + t) / 2) * (((n + t) / 2).choose t : ℂ) *
          q ^ (n * (n + 1) / 2) := by
  have hm : (0 : ℤ) ∈ macMahonParamSet := abs_le_two_iff_mem_macMahonParamSet.mp (by norm_num)
  have hth := macMahonSeries_eq_tprod_inv_mul_tsum_coeff_modifiedChebyshev_of_mem hm t hq
  simp only [Int.cast_zero] at hth; rw [hth, pinv_zero hq]; congr 1; refine tsum_congr fun n ↦ ?_
  rw [show (X + C (0 : ℂ) + 2 : ℂ[X]) = X + C 2 by rw [map_zero, map_ofNat]; ring,
    coeff_modifiedChebyshev_add_two_div_four_field ℂ n t]

/-- **Section 5 specialization $a = 0$ (formal power-series form)**. -/
theorem pentagonal_expand_four_mul_macMahonPowerSeries_zero (t : ℕ) :
    (PowerSeries.pentagonalSeries ℤ *
        PowerSeries.expand 4 (by decide) (PowerSeries.pentagonalSeries ℤ)) *
        macMahonPowerSeries ℤ 0 t =
      PowerSeries.expand 2 (by decide) (PowerSeries.pentagonalSeries ℤ) *
        triangularSeries (fun n ↦
          (-1 : ℤ) ^ (n + (n + t) / 2) * (((n + t) / 2).choose t : ℤ)) := by
  have hm : (0 : ℤ) ∈ macMahonParamSet := abs_le_two_iff_mem_macMahonParamSet.mp (by norm_num)
  exact formal_mul_macMahonPowerSeries_eq hm t
    (PowerSeries.pentagonalSeries ℤ *
      PowerSeries.expand 4 (by decide) (PowerSeries.pentagonalSeries ℤ))
    (PowerSeries.expand 2 (by decide) (PowerSeries.pentagonalSeries ℤ))
    (fun n ↦ (-1 : ℤ) ^ (n + (n + t) / 2) * (((n + t) / 2).choose t : ℤ))
    (gD := fun q ↦ (∏' m : ℕ, (1 - q ^ (m + 1))) * ∏' m : ℕ, (1 - q ^ (4 * (m + 1))))
    (gN := fun q ↦ ∏' m : ℕ, (1 - q ^ (2 * (m + 1))))
    (fun {q} hq ↦ hasSum_powerSeries_mul (hasSum_pentagonalSeries hq)
      (hasSum_expand_pentagonalSeries (d := 4) (by decide) hq))
    (fun {q} hq ↦ hasSum_expand_pentagonalSeries (d := 2) (by decide) hq)
    (fun n ↦ by
      simp only [Int.cast_zero, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
        Int.cast_natCast]
      rw [show (X + C (0 : ℂ) + 2 : ℂ[X]) = X + C 2 by rw [map_zero, map_ofNat]; ring,
        coeff_modifiedChebyshev_add_two_div_four_field ℂ n t])
    (fun {q} hq ↦ by
      obtain ⟨_, hne4⟩ := multipliable_and_ne_zero_one_sub_pow_mul 4 (by decide) hq
      simp only [Int.cast_zero]; rw [pinv_zero hq,
        mul_div_cancel₀ _ (mul_ne_zero (TauCeti.tprod_one_sub_pow_ne_zero hq) hne4)])

end SectionFiveSpecializations

section ExamplesAndProp71

/-- **Example 7.1(2) (`main.tex` line 584, pentagonal quotient form)** on $\|q\| < 1$. -/
theorem macMahonSeries_one_two_eq_neg_div_pentagonal {q : ℂ} (hq : ‖q‖ < 1) :
    macMahonSeries 1 2 q =
      -(∑' n : ℤ, (-1 : ℂ) ^ n * ((n * (3 * n + 1) / 2 : ℤ) : ℂ) *
          q ^ (3 * ((n * (3 * n + 1)).toNat / 2))) /
        (∑' n : ℤ, (-1 : ℂ) ^ n * q ^ (3 * ((n * (3 * n + 1)).toNat / 2))) := by
  have hq3 : ‖q ^ 3‖ < 1 := TauCeti.norm_pow_lt_one hq (by decide : 3 ≠ 0)
  have hp_eq : (∏' m : ℕ, (1 - q ^ (3 * (m + 1)))) =
      ∑' n : ℤ, (-1 : ℂ) ^ n * q ^ (3 * ((n * (3 * n + 1)).toNat / 2)) := by
    have he := Complex.tprod_one_sub_pow_eq_tsum_pentagonal_add hq3
    simp only [← pow_mul] at he; exact he
  have hpent : ∀ n : ℤ, pentagonal (-n) = (n * (3 * n + 1)).toNat / 2 := fun n ↦ by
    have h1 := two_mul_natCast_pentagonal_neg n
    have h2 := (Int.pentagonal_add_nonneg_and_dvd n).2.2
    omega
  have hts := tsum_pow_three_div_one_sub_sq_eq_inv_tprod_mul_pentagonal hq
  simp_rw [hpent] at hts
  rw [macMahonSeries_one_two_analytic hq, hts, hp_eq, div_eq_inv_mul, ← tsum_neg]
  congr 1; refine tsum_congr fun n ↦ ?_
  rw [show (-1 : ℂ) ^ (n - 1) = -((-1 : ℂ) ^ n) by
    rw [sub_eq_add_neg, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]; norm_num]; ring

/-- **Example 7.1(2) (`main.tex` line 584, Eisenstein $E_2$ form on $\mathbb{H}$)**. -/
theorem macMahonUpper_one_two_eq_sub_E2_div (τ : ℍ) :
    macMahonUpper 1 2 τ =
      (1 - EisensteinSeries.E2 ((⟨3, by norm_num⟩ : {x : ℝ // 0 < x}) • τ)) / 24 := by
  let τ₃ : ℍ := (⟨3, by norm_num⟩ : {x : ℝ // 0 < x}) • τ
  have hq3 : Function.Periodic.qParam 1 (τ₃ : ℂ) = Function.Periodic.qParam 1 (τ : ℂ) ^ 3 := by
    simp only [τ₃, UpperHalfPlane.coe_pos_real_smul, Complex.real_smul,
      Complex.ofReal_ofNat, Function.Periodic.qParam, Complex.ofReal_one, div_one]
    rw [← Complex.exp_nat_mul]; congr 1; ring
  have hq : ‖Function.Periodic.qParam 1 (τ : ℂ)‖ < 1 :=
    Function.Periodic.norm_qParam_lt_one one_pos τ.im_pos
  have hlam : lambertMoment 1 (Function.Periodic.qParam 1 (τ : ℂ) ^ 3) =
      ∑' m : ℕ, Function.Periodic.qParam 1 (τ : ℂ) ^ (3 * (m + 1)) /
        (1 - Function.Periodic.qParam 1 (τ : ℂ) ^ (3 * (m + 1))) ^ 2 := by
    rw [← macMahonSeries_neg_two_one_eq_lambertMoment
      (TauCeti.norm_pow_lt_one hq (by decide : 3 ≠ 0)), macMahonSeries_one]
    refine tsum_congr fun m ↦ ?_
    rw [macMahonTerm_def, ← pow_mul, ← pow_mul, show 3 * (2 * (m + 1)) = 2 * (3 * (m + 1)) by ring,
      show 1 + (-2 : ℂ) * Function.Periodic.qParam 1 (τ : ℂ) ^ (3 * (m + 1)) +
        Function.Periodic.qParam 1 (τ : ℂ) ^ (2 * (3 * (m + 1))) =
        (1 - Function.Periodic.qParam 1 (τ : ℂ) ^ (3 * (m + 1))) ^ 2 by
        rw [mul_comm 2 (3 * (m + 1)), pow_mul]; ring]
  rw [← lambertMomentUpper_one_eq_sub_E2_div τ₃, lambertMomentUpper_apply, hq3, hlam,
    macMahonUpper_apply, macMahonSeries_one_two_analytic hq]

/-- **Example 7.1(3) (`main.tex` line 585)**: bilateral series representation of $U_1(0, q)$. -/
theorem macMahonSeries_zero_one_eq_bilateral {q : ℂ} (hq : ‖q‖ < 1) :
    macMahonSeries 0 1 q =
      ((∏' m : ℕ, (1 - q ^ (2 * (m + 1)))) *
          ∑' n : ℤ, (-1 : ℂ) ^ n * (n : ℂ) * q ^ (((2 * n + 1) * (2 * n)).toNat / 2)) /
        ((∏' m : ℕ, (1 - q ^ (m + 1))) * ∏' m : ℕ, (1 - q ^ (4 * (m + 1)))) := by
  rw [macMahonSeries_zero_param 1 hq, mul_div_right_comm]; congr 1
  let e : ℤ ≃ ℕ :=
    { toFun := fun z ↦ if 0 ≤ z then 2 * z.toNat else 2 * (-z).toNat - 1
      invFun := fun m ↦ if m % 2 = 0 then ((m / 2 : ℕ) : ℤ) else -(((m + 1) / 2 : ℕ) : ℤ)
      left_inv := fun z ↦ by
        dsimp only; by_cases hz : 0 ≤ z
        · rw [ite_eq_left hz, ite_eq_left (by omega : 2 * z.toNat % 2 = 0),
            Nat.mul_div_right _ (by decide : 0 < 2), Int.toNat_of_nonneg hz]
        · rw [ite_eq_right hz, ite_eq_right (by omega : ¬ (2 * (-z).toNat - 1) % 2 = 0),
            show 2 * (-z).toNat - 1 + 1 = 2 * (-z).toNat by omega,
            Nat.mul_div_right _ (by decide : 0 < 2), Int.toNat_of_nonneg (by omega : 0 ≤ -z),
            neg_neg]
      right_inv := fun m ↦ by
        dsimp only; by_cases hm : m % 2 = 0
        · rw [ite_eq_left hm, ite_eq_left (by positivity : (0 : ℤ) ≤ ((m / 2 : ℕ) : ℤ)),
            Int.toNat_natCast]; omega
        · rw [ite_eq_right hm, ite_eq_right (by omega : ¬ (0 : ℤ) ≤ -(((m + 1) / 2 : ℕ) : ℤ)),
            neg_neg, Int.toNat_natCast]; omega }
  rw [← e.tsum_eq]; refine tsum_congr fun z ↦ ?_
  change (-1 : ℂ) ^ ((if 0 ≤ z then 2 * z.toNat else 2 * (-z).toNat - 1) +
      ((if 0 ≤ z then 2 * z.toNat else 2 * (-z).toNat - 1) + 1) / 2) *
      ((((if 0 ≤ z then 2 * z.toNat else 2 * (-z).toNat - 1) + 1) / 2).choose 1 : ℂ) *
      q ^ ((if 0 ≤ z then 2 * z.toNat else 2 * (-z).toNat - 1) *
        ((if 0 ≤ z then 2 * z.toNat else 2 * (-z).toNat - 1) + 1) / 2) = _
  split_ifs with hz
  · set k : ℕ := z.toNat
    have hzk : z = (k : ℤ) := (Int.toNat_of_nonneg hz).symm
    have hpow : (-1 : ℂ) ^ (2 * k + k) = (-1 : ℂ) ^ z := by
      rw [hzk, zpow_natCast, pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
    have hexp : 2 * k * (2 * k + 1) / 2 = ((2 * z + 1) * (2 * z)).toNat / 2 := by
      rw [hzk, show (2 * (k : ℤ) + 1) * (2 * (k : ℤ)) = ((2 * k * (2 * k + 1) : ℕ) : ℤ) by
        push_cast; ring, Int.toNat_natCast]
    rw [show (2 * k + 1) / 2 = k by omega, hpow, Nat.choose_one_right, hexp, hzk, Int.cast_natCast]
  · set k : ℕ := (-z).toNat
    have hk_pos : 1 ≤ k := by omega
    have hzk : z = -(k : ℤ) := by have := Int.toNat_of_nonneg (by omega : 0 ≤ -z); omega
    have hpow : (-1 : ℂ) ^ (2 * k - 1 + k) = -((-1 : ℂ) ^ z) := by
      have hinv : ((-1 : ℂ) ^ k)⁻¹ = (-1 : ℂ) ^ k := by
        rw [← inv_pow, show (-1 : ℂ)⁻¹ = -1 by norm_num]
      rw [hzk, zpow_neg, zpow_natCast, hinv, show 2 * k - 1 + k = 2 * (k - 1) + k + 1 by omega,
        pow_succ, pow_add, pow_mul, neg_one_sq, one_pow, one_mul]; ring
    have hexp : (2 * k - 1) * (2 * k - 1 + 1) / 2 = ((2 * z + 1) * (2 * z)).toNat / 2 := by
      rw [hzk, show (2 * -(k : ℤ) + 1) * (2 * -(k : ℤ)) = (((2 * k - 1) * (2 * k) : ℕ) : ℤ) by
        have hk1 : ((2 * k - 1 : ℕ) : ℤ) = 2 * (k : ℤ) - 1 := by omega
        push_cast [hk1]; ring, Int.toNat_natCast, show 2 * k - 1 + 1 = 2 * k by omega]
    rw [show (2 * k - 1 + 1) / 2 = k by omega, hpow, Nat.choose_one_right, hexp, hzk,
      Int.cast_neg, Int.cast_natCast]; ring

/-- **Sharp repaired Proposition 7.1(b) (`main.tex` lines 594–596)** for $t \ge 1$, $\|q\| < 1$. -/
theorem inv_tprod_mul_tsum_macMahonChebyshevSeq_pred {t : ℕ} (ht : 1 ≤ t) {q : ℂ}
    (hq : ‖q‖ < 1) :
    (∏' m : ℕ, (1 - q ^ (3 * (m + 1))))⁻¹ *
        ∑' n : ℕ, (macMahonChebyshevSeq (t - 1) (n + 1) : ℂ) * q ^ (n * (n + 1) / 2) =
      macMahonSeries 1 t q + (∏' m : ℕ, (1 - q ^ (3 * (m + 1))))⁻¹ *
        ((∑' n : ℕ, (macMahonChebyshevSeq t (n + 2) : ℂ) * q ^ (n * (n + 1) / 2)) -
          ∑' n : ℕ, (macMahonChebyshevSeq t (n + 1) : ℂ) * q ^ (n * (n + 1) / 2)) := by
  obtain ⟨_, hne3⟩ := multipliable_and_ne_zero_one_sub_pow_mul 3 (by decide) hq
  have hU : macMahonSeries 1 t q = (∏' m : ℕ, (1 - q ^ (3 * (m + 1))))⁻¹ *
      ∑' n : ℕ, (macMahonChebyshevSeq t n : ℂ) * q ^ (n * (n + 1) / 2) := by
    have h1 := congrArg ((∏' m : ℕ, (1 - q ^ (3 * (m + 1))))⁻¹ * ·)
      (tprod_one_sub_pow_three_mul_macMahonSeries_one t hq)
    rw [← mul_assoc, inv_mul_cancel₀ hne3, one_mul] at h1; rw [h1]; congr 1
    exact tsum_congr fun n ↦ by
      rw [← shiftedChebyshevIntCoeff_one_eq_macMahonChebyshevSeq, Rat.cast_intCast]
  rw [hU, ← mul_add]; congr 1
  have hs0 := summable_macMahonChebyshevSeq_shift t 0 hq
  have hs1 := summable_macMahonChebyshevSeq_shift t 1 hq
  have hs2 := summable_macMahonChebyshevSeq_shift t 2 hq
  simp only [add_zero] at hs0
  rw [← (hs2.hasSum.sub hs1.hasSum).tsum_eq, ← (hs0.hasSum.add (hs2.sub hs1).hasSum).tsum_eq]
  refine tsum_congr fun n ↦ ?_
  have hrec := congrArg (Rat.cast : ℚ → ℂ) (macMahonChebyshevSeq_recurrence ht n)
  push_cast at hrec; rw [← hrec]; ring

private lemma tsum_macMahonChebyshevSeq_zero_q (t : ℕ) :
    (∑' n : ℕ, (macMahonChebyshevSeq t (n + 1) : ℂ) * (0 : ℂ) ^ (n * (n + 1) / 2)) =
      (macMahonChebyshevSeq t 1 : ℂ) := by
  rw [tsum_eq_single 0 fun n hn ↦ by
    rcases n with _ | m
    · exact absurd rfl hn
    · have h2 := Nat.mul_div_cancel' (Nat.even_mul_succ_self (m + 1)).two_dvd
      have hne : (m + 1) * (m + 1 + 1) / 2 ≠ 0 := by intro h0; rw [h0] at h2; nlinarith
      rw [zero_pow hne, mul_zero]]; simp

private lemma tprod_three_zero_q : (∏' m : ℕ, (1 - (0 : ℂ) ^ (3 * (m + 1)))) = 1 := by
  rw [show (fun m : ℕ ↦ 1 - (0 : ℂ) ^ (3 * (m + 1))) = fun _ ↦ (1 : ℂ) from
    funext fun m ↦ by rw [zero_pow (by omega), sub_zero], tprod_one]

/-- **Counterexample to verbatim Proposition 7.1(b) at $t = 1, q = 0$**: $1 \ne 0$. -/
theorem macMahonSeries_one_zero_ne_prop71_verbatim_zero :
    macMahonSeries 1 (1 - 1) 0 ≠
      macMahonSeries 1 1 0 + (∏' m : ℕ, (1 - (0 : ℂ) ^ (3 * (m + 1))))⁻¹ *
        ((∑' n : ℕ, (macMahonChebyshevSeq 1 (n + 2) : ℂ) * (0 : ℂ) ^ (n * (n + 1) / 2)) -
          ∑' n : ℕ, (macMahonChebyshevSeq 1 (n + 1) : ℂ) * (0 : ℂ) ^ (n * (n + 1) / 2)) := by
  rw [← inv_tprod_mul_tsum_macMahonChebyshevSeq_pred (t := 1) le_rfl (q := 0) (by norm_num),
    Nat.sub_self, macMahonSeries_zero, tprod_three_zero_q, tsum_macMahonChebyshevSeq_zero_q,
    macMahonChebyshevSeq_zero_one, Rat.cast_zero, inv_one, mul_zero]; exact one_ne_zero

/-- **Counterexample to verbatim Proposition 7.1(b) at $t = 2, q = 0$**: $0 \ne 1$. -/
theorem macMahonSeries_one_one_ne_prop71_verbatim_zero :
    macMahonSeries 1 (2 - 1) 0 ≠
      macMahonSeries 1 2 0 + (∏' m : ℕ, (1 - (0 : ℂ) ^ (3 * (m + 1))))⁻¹ *
        ((∑' n : ℕ, (macMahonChebyshevSeq 2 (n + 2) : ℂ) * (0 : ℂ) ^ (n * (n + 1) / 2)) -
          ∑' n : ℕ, (macMahonChebyshevSeq 2 (n + 1) : ℂ) * (0 : ℂ) ^ (n * (n + 1) / 2)) := by
  obtain ⟨_, hf1, _, _⟩ := macMahonChebyshevSeq_one_init
  rw [← inv_tprod_mul_tsum_macMahonChebyshevSeq_pred (t := 2) (by decide) (q := 0) (by norm_num),
    show 2 - 1 = 1 by rfl, show macMahonSeries 1 1 0 = 0 by simp [macMahonSeries_one],
    tprod_three_zero_q, tsum_macMahonChebyshevSeq_zero_q, hf1, Rat.cast_one, inv_one, mul_one]
  exact zero_ne_one

/-- **Non-zero interior counterexample to verbatim Proposition 7.1(b) at $t = 2, q = 1/2$**. -/
theorem macMahonSeries_one_one_ne_prop71_verbatim_one_half :
    macMahonSeries 1 (2 - 1) (1 / 2 : ℂ) ≠
      macMahonSeries 1 2 (1 / 2 : ℂ) +
        (∏' m : ℕ, (1 - (1 / 2 : ℂ) ^ (3 * (m + 1))))⁻¹ *
          ((∑' n : ℕ, (macMahonChebyshevSeq 2 (n + 2) : ℂ) * (1 / 2 : ℂ) ^ (n * (n + 1) / 2)) -
            ∑' n : ℕ, (macMahonChebyshevSeq 2 (n + 1) : ℂ) * (1 / 2 : ℂ) ^ (n * (n + 1) / 2)) := by
  have hq : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  rw [← inv_tprod_mul_tsum_macMahonChebyshevSeq_pred (t := 2) (by decide) hq, show 2 - 1 = 1 by rfl]
  obtain ⟨_, hne3⟩ := multipliable_and_ne_zero_one_sub_pow_mul 3 (by decide) hq
  have hU1 : macMahonSeries 1 1 (1 / 2 : ℂ) =
      (∏' m : ℕ, (1 - (1 / 2 : ℂ) ^ (3 * (m + 1))))⁻¹ *
        ∑' n : ℕ, (macMahonChebyshevSeq 1 n : ℂ) * (1 / 2 : ℂ) ^ (n * (n + 1) / 2) := by
    have h1 := congrArg ((∏' m : ℕ, (1 - (1 / 2 : ℂ) ^ (3 * (m + 1))))⁻¹ * ·)
      (tprod_one_sub_pow_three_mul_macMahonSeries_one 1 hq)
    rw [← mul_assoc, inv_mul_cancel₀ hne3, one_mul] at h1; rw [h1]; congr 1
    exact tsum_congr fun n ↦ by
      rw [← shiftedChebyshevIntCoeff_one_eq_macMahonChebyshevSeq, Rat.cast_intCast]
  rw [hU1]; intro heq
  obtain ⟨hf0, hf1, hf2, hf3⟩ := macMahonChebyshevSeq_one_init
  have hsB := summable_macMahonChebyshevSeq_shift 1 0 hq; simp only [add_zero] at hsB
  exact ne_tsum_triangular_half
    (a := fun n ↦ (macMahonChebyshevSeq 1 (n + 1) : ℝ))
    (b := fun n ↦ (macMahonChebyshevSeq 1 n : ℝ))
    (summable_macMahonChebyshevSeq_shift 1 1 hq) hsB
    (fun _ ↦ by simp) (fun _ ↦ by simp)
    (fun n ↦ by
      have hb1 : |(macMahonChebyshevSeq 1 (n + 1) : ℝ)| ≤ (n : ℝ) + 1 := by
        exact_mod_cast abs_macMahonChebyshevSeq_one_le (n + 1)
      have hb0 : |(macMahonChebyshevSeq 1 n : ℝ)| ≤ (n : ℝ) := by
        exact_mod_cast abs_macMahonChebyshevSeq_one_le n
      linarith [abs_sub (macMahonChebyshevSeq 1 (n + 1) : ℝ)
        (macMahonChebyshevSeq 1 n : ℝ)])
    (by rw [hf0, hf1, hf2, hf3]; norm_num) (mul_left_cancel₀ (inv_ne_zero hne3) heq).symm

/-- Universal negation of the verbatim Proposition 7.1(b) formula across $t \ge 1$, $\|q\| < 1$. -/
theorem not_forall_prop71_verbatim :
    ¬ ∀ {t : ℕ}, 1 ≤ t → ∀ {q : ℂ}, ‖q‖ < 1 →
      macMahonSeries 1 (t - 1) q =
        macMahonSeries 1 t q + (∏' m : ℕ, (1 - q ^ (3 * (m + 1))))⁻¹ *
          ((∑' n : ℕ, (macMahonChebyshevSeq t (n + 2) : ℂ) * q ^ (n * (n + 1) / 2)) -
            ∑' n : ℕ, (macMahonChebyshevSeq t (n + 1) : ℂ) * q ^ (n * (n + 1) / 2)) :=
  fun h ↦ macMahonSeries_one_one_ne_prop71_verbatim_one_half (h (by decide) (by norm_num))

end ExamplesAndProp71

end Papers.arxiv_2409_20400

end
