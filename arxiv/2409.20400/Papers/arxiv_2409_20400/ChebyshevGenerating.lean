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

public import PaperLib.NumberTheory.ModularForms.JacobiTheta.TripleProductExt
public import Papers.arxiv_2409_20400.CyclotomicChebyshev
public import Papers.arxiv_2409_20400.Defs

import Mathlib.NumberTheory.ModularForms.DedekindEta

/-!
# Andrews–Rose Chebyshev Generating Functions and the Core Bivariate Identity

Formalization of Section 2 (through Theorem 2.1) of Amdeberhan–Andrews–Tauraso,
*Further study on MacMahon-type sums of divisors* (`arXiv:2409.20400v1`), under standard Lean
axioms. Starting from Jacobi's triple product on the open unit disk, we prove the Andrews–Rose
Chebyshev generating identities in both modified Chebyshev $to_n(x/4)$ and odd Chebyshev
$T_{2n+1}(x/2)$ forms, refute the misprinted `U_t(-2, q)` argument on line 136 while proving the
repaired `q^2` identity, and derive the core bivariate generating identity together
with its coefficientwise `[x^t]` extraction for every parameter $a \in \mathbb{C}$ without unit-disk
denominator zeros.

## Main declarations

- `summable_pow_mul_norm_pow_triangular`, `sum_norm_coeff_modifiedChebyshev_shift_le`,
  `norm_modifiedChebyshev_eval_shift_le`, `norm_coeff_modifiedChebyshev_shift_le`,
  `summable_norm_coeff_modifiedChebyshev_shift_mul_pow_triangular`: super-exponential triangular
  decay and weighted $\ell^1$ coefficient bounds for $to_n((X + a + 2) / 4)$.
- `hasSum_modifiedChebyshev_triangular`, `tsum_modifiedChebyshev_triangular`,
  `tsum_modifiedChebyshev_triangular_eq_tsum_macMahonSeries`, `andrews_rose_chebyshev_T`,
  `andrews_rose_chebyshev_T_eq_tsum_macMahonSeries`: Andrews–Rose generating identities in
  modified Chebyshev and odd Chebyshev $T_{2n+1}$ forms.
- `andrews_rose_verbatim_ne_at_one_half`, `not_forall_andrews_rose_verbatim`: concrete
  counterexample at $(q, x) = (1/2, 1)$ and universal refutation of the misprinted `U_t(-2, q)`
  argument on line 136.
- `tsum_macMahonSeries_mul_pow_eq_tsum_modifiedChebyshev`,
  `tsum_macMahonSeries_mul_pow_of_mem_macMahonParamSet`,
  `macMahonSeries_eq_tprod_inv_mul_tsum_coeff_modifiedChebyshev`,
  `macMahonSeries_eq_tprod_inv_mul_tsum_coeff_modifiedChebyshev_of_mem`: core bivariate generating
  identity and its general `[x^t]` coefficient extraction.

## Source correspondence

- `main.tex` (`arXiv:2409.20400v1`):
  - Section 2 (`\label{ChebyAR}`, lines 134–149): `hasSum_modifiedChebyshev_triangular`,
    `tsum_modifiedChebyshev_triangular`, `tsum_modifiedChebyshev_triangular_eq_tsum_macMahonSeries`,
    `andrews_rose_chebyshev_T`, `andrews_rose_chebyshev_T_eq_tsum_macMahonSeries`,
    `andrews_rose_verbatim_ne_at_one_half`, `not_forall_andrews_rose_verbatim`.
  - Section 2, Theorem 2.1 (`\label{id2}`, lines 152–168):
    `tsum_macMahonSeries_mul_pow_eq_tsum_modifiedChebyshev`,
    `tsum_macMahonSeries_mul_pow_of_mem_macMahonParamSet`,
    `macMahonSeries_eq_tprod_inv_mul_tsum_coeff_modifiedChebyshev`,
    `macMahonSeries_eq_tprod_inv_mul_tsum_coeff_modifiedChebyshev_of_mem`.

## Formalization Notes

- **Section 2 (`main.tex` line 136, `arXiv:2409.20400v1`)**: the printed
  right-hand side writes $(q^2; q^2)_\infty^3 \sum_{t \ge 0} U_t(-2, q) x^{2t+1}$ with nome $q$
  instead of $q^2$. At $q = 1/2$ and $x = 1$, every $t \ge 1$ term satisfies
  $U_t(-2, 1/4) \le U_t(-2, 1/2)$ with strict inequality at $t = 1$, refuting the verbatim claim
  (`andrews_rose_verbatim_ne_at_one_half`, `not_forall_andrews_rose_verbatim`); replacing $q$ by
  $q^2$ yields the valid identity `andrews_rose_chebyshev_T_eq_tsum_macMahonSeries`.
-/

public noncomputable section

open Complex Filter Function Polynomial Topology
open scoped Real

namespace Papers.arxiv_2409_20400

/-! ### 1. Triangular Decay and Weighted $\ell^1$ Bounds for Shifted Modified Chebyshev -/

section GrowthBounds

/-- Super-exponential triangular decay: for any $B \ge 0$ and $\|q\| < 1$,
$\sum_{n=0}^\infty B^n \|q\|^{n(n+1)/2} < \infty$. -/
theorem summable_pow_mul_norm_pow_triangular {B : ℝ} (hB : 0 ≤ B) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ ↦ B ^ n * ‖q‖ ^ (n * (n + 1) / 2)) := by
  have htend : Tendsto (fun k : ℕ ↦ B * ‖q‖ ^ k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq).const_mul B
  obtain ⟨K, hK⟩ := (htend.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists
  refine Summable.of_norm_bounded_eventually
    (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)) ?_
  filter_upwards [Nat.cofinite_eq_atTop ▸ Filter.eventually_ge_atTop (2 * K)] with n hn
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hB n) (pow_nonneg (norm_nonneg q) _))]
  have hexp : K * n ≤ n * (n + 1) / 2 := by
    have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) :=
      Nat.mul_div_cancel' (Nat.even_mul_succ_self n).two_dvd
    nlinarith
  calc B ^ n * ‖q‖ ^ (n * (n + 1) / 2)
      ≤ B ^ n * ‖q‖ ^ (K * n) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (norm_nonneg q) hq.le hexp)
          (pow_nonneg hB n)
    _ = (B * ‖q‖ ^ K) ^ n := by rw [mul_pow, ← pow_mul]
    _ ≤ (1 / 2 : ℝ) ^ n :=
        pow_le_pow_left₀ (mul_nonneg hB (pow_nonneg (norm_nonneg q) K)) (le_of_lt hK) n

private lemma natDegree_modifiedChebyshev_shift_le (a : ℂ) (n : ℕ) :
    ((modifiedChebyshev ℂ n).comp ((X + C a + 2) * C (1 / 4 : ℂ))).natDegree ≤ n := by
  have hlin : ((X + C a + 2) * C (1 / 4 : ℂ)).natDegree ≤ 1 := by
    refine natDegree_mul_le.trans ?_
    have h1 : (X + C a + 2 : ℂ[X]).natDegree ≤ 1 :=
      (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (by simp)) (by simp))
    simpa using h1
  exact natDegree_comp_le.trans (by nlinarith [natDegree_modifiedChebyshev_le ℂ n])

/-- Weighted $\ell^1$ coefficient bound for the shifted modified Chebyshev polynomial
$to_n((X + a + 2) / 4)$: for every $a \in \mathbb{C}$, $R \ge 0$, and $n \in \mathbb{N}$,
$\sum_{t=0}^n \|[X^t]\,to_n((X + a + 2)/4)\| R^t \le (R + \|a\| + 1)^n$. -/
theorem sum_norm_coeff_modifiedChebyshev_shift_le (a : ℂ) {R : ℝ} (hR : 0 ≤ R) (n : ℕ) :
    (∑ t ∈ Finset.range (n + 1),
        ‖((modifiedChebyshev ℂ n).comp ((X + C a + 2) * C (1 / 4 : ℂ))).coeff t‖ * R ^ t) ≤
      (R + ‖a‖ + 1) ^ n := by
  let p : ℕ → ℂ[X] := fun k ↦ (modifiedChebyshev ℂ k).comp ((X + C a + 2) * C (1 / 4 : ℂ))
  have hdeg : ∀ k, (p k).natDegree ≤ k := natDegree_modifiedChebyshev_shift_le a
  have h4 : (4 : ℂ[X]) * ((X + C a + 2) * C (1 / 4 : ℂ)) = X + C a + 2 := by
    calc (4 : ℂ[X]) * ((X + C a + 2) * C (1 / 4 : ℂ))
        = (X + C a + 2) * (C (4 : ℂ) * C (1 / 4 : ℂ)) := by rw [C_ofNat]; ring
      _ = X + C a + 2 := by rw [← C_mul]; norm_num
  have hp0 : p 0 = 1 := by simp [p]
  have hp1 : p 1 = X + C (a - 1) := by
    simp only [p, modifiedChebyshev_one, sub_comp, mul_comp, ofNat_comp, X_comp, Nat.cast_ofNat,
      map_sub, map_one]
    rw [h4]; ring
  have hrec : ∀ k, p (k + 2) = (X + C a) * p (k + 1) - p k := fun k ↦ by
    have h := congrArg (fun f : ℂ[X] ↦ f.comp ((X + C a + 2) * C (1 / 4 : ℂ)))
      (modifiedChebyshev_add_two ℂ k)
    simp only [sub_comp, mul_comp, ofNat_comp, X_comp, Nat.cast_ofNat] at h
    have hu : (4 : ℂ[X]) * ((X + C a + 2) * C (1 / 4 : ℂ)) - 2 = X + C a := by rw [h4]; ring
    simpa only [p, hu] using h
  set B : ℝ := R + ‖a‖ + 1
  have hB1 : 1 ≤ B := by dsimp [B]; linarith [norm_nonneg a]
  change (∑ t ∈ Finset.range (n + 1), ‖(p n).coeff t‖ * R ^ t) ≤ B ^ n
  induction n using Nat.twoStepInduction with
  | zero => simp [hp0]
  | one =>
    rw [hp1, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [coeff_add, coeff_X_zero, coeff_C_zero, zero_add, pow_zero, mul_one, coeff_X_one,
      coeff_C_succ, add_zero, norm_one, pow_one, one_mul, B]
    linarith [show ‖a - 1‖ ≤ ‖a‖ + 1 by simpa using norm_sub_le a 1]
  | more k ih0 ih1 =>
    have hbound : ∀ t ∈ Finset.range (k + 3),
        ‖(p (k + 2)).coeff t‖ * R ^ t ≤
          (if t = 0 then 0 else ‖(p (k + 1)).coeff (t - 1)‖ * R ^ t) +
            ‖a‖ * ‖(p (k + 1)).coeff t‖ * R ^ t + ‖(p k).coeff t‖ * R ^ t := fun t _ ↦ by
      rw [hrec k, add_mul, coeff_sub, coeff_add, coeff_C_mul]
      have htri : ‖(X * p (k + 1)).coeff t + a * (p (k + 1)).coeff t - (p k).coeff t‖ ≤
          ‖(X * p (k + 1)).coeff t‖ + ‖a * (p (k + 1)).coeff t‖ + ‖(p k).coeff t‖ := by
        linarith [norm_sub_le ((X * p (k + 1)).coeff t + a * (p (k + 1)).coeff t) ((p k).coeff t),
          norm_add_le ((X * p (k + 1)).coeff t) (a * (p (k + 1)).coeff t)]
      refine (mul_le_mul_of_nonneg_right htri (pow_nonneg hR t)).trans ?_
      rw [add_mul, add_mul, norm_mul]
      gcongr
      rcases t with _ | t <;> simp [coeff_X_mul]
    have hsum1 : (∑ t ∈ Finset.range (k + 3),
        if t = 0 then 0 else ‖(p (k + 1)).coeff (t - 1)‖ * R ^ t) =
        R * ∑ t ∈ Finset.range (k + 2), ‖(p (k + 1)).coeff t‖ * R ^ t := by
      rw [Finset.sum_range_succ', ite_eq_left rfl, add_zero, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [ite_eq_right (Nat.succ_ne_zero t), Nat.add_sub_cancel, pow_succ']; ring
    have hsum2 : (∑ t ∈ Finset.range (k + 3), ‖(p (k + 1)).coeff t‖ * R ^ t) =
        ∑ t ∈ Finset.range (k + 2), ‖(p (k + 1)).coeff t‖ * R ^ t := by
      rw [Finset.sum_range_succ, coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hdeg (k + 1))
        (Nat.lt_succ_self _)), norm_zero, zero_mul, add_zero]
    have hsum3 : (∑ t ∈ Finset.range (k + 3), ‖(p k).coeff t‖ * R ^ t) =
        ∑ t ∈ Finset.range (k + 1), ‖(p k).coeff t‖ * R ^ t := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ,
        coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hdeg k) (by omega)),
        coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hdeg k) (by omega))]
      simp
    calc (∑ t ∈ Finset.range (k + 3), ‖(p (k + 2)).coeff t‖ * R ^ t)
        ≤ (∑ t ∈ Finset.range (k + 3),
            ((if t = 0 then 0 else ‖(p (k + 1)).coeff (t - 1)‖ * R ^ t) +
              ‖a‖ * ‖(p (k + 1)).coeff t‖ * R ^ t + ‖(p k).coeff t‖ * R ^ t)) :=
          Finset.sum_le_sum hbound
      _ = R * (∑ t ∈ Finset.range (k + 2), ‖(p (k + 1)).coeff t‖ * R ^ t) +
            ‖a‖ * (∑ t ∈ Finset.range (k + 2), ‖(p (k + 1)).coeff t‖ * R ^ t) +
            (∑ t ∈ Finset.range (k + 1), ‖(p k).coeff t‖ * R ^ t) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hsum1, hsum3]
          simp_rw [mul_assoc, ← Finset.mul_sum, hsum2]
      _ ≤ R * B ^ (k + 1) + ‖a‖ * B ^ (k + 1) + B ^ k := by gcongr
      _ ≤ R * B ^ (k + 1) + ‖a‖ * B ^ (k + 1) + B ^ (k + 1) := by gcongr; exact Nat.le_succ k
      _ = B ^ (k + 2) := by rw [pow_succ']; dsimp [B]; ring

/-- Uniform evaluation bound $\|to_n((x + a + 2)/4)\| \le (\|x\| + \|a\| + 1)^n$. -/
theorem norm_modifiedChebyshev_eval_shift_le (a x : ℂ) (n : ℕ) :
    ‖(modifiedChebyshev ℂ n).eval ((x + a + 2) / 4)‖ ≤ (‖x‖ + ‖a‖ + 1) ^ n := by
  let p : ℂ[X] := (modifiedChebyshev ℂ n).comp ((X + C a + 2) * C (1 / 4 : ℂ))
  have heval : (modifiedChebyshev ℂ n).eval ((x + a + 2) / 4) = p.eval x := by
    simp only [p, eval_comp, eval_mul, eval_add, eval_X, eval_C, eval_ofNat]; ring_nf
  rw [heval, eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_modifiedChebyshev_shift_le a n))]
  calc ‖∑ t ∈ Finset.range (n + 1), p.coeff t * x ^ t‖
      ≤ ∑ t ∈ Finset.range (n + 1), ‖p.coeff t * x ^ t‖ := norm_sum_le _ _
    _ = ∑ t ∈ Finset.range (n + 1), ‖p.coeff t‖ * ‖x‖ ^ t := by simp_rw [norm_mul, norm_pow]
    _ ≤ (‖x‖ + ‖a‖ + 1) ^ n := sum_norm_coeff_modifiedChebyshev_shift_le a (norm_nonneg x) n

/-- Single-coefficient bound $\|[X^t]\,to_n((X + a + 2)/4)\| \le (\|a\| + 2)^n$. -/
theorem norm_coeff_modifiedChebyshev_shift_le (a : ℂ) (n t : ℕ) :
    ‖((modifiedChebyshev ℂ n).comp ((X + C a + 2) * C (1 / 4 : ℂ))).coeff t‖ ≤ (‖a‖ + 2) ^ n := by
  by_cases htn : t ≤ n
  · have h1 := sum_norm_coeff_modifiedChebyshev_shift_le a zero_le_one n
    have hmem : t ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le htn)
    have hle := Finset.single_le_sum (f := fun i ↦
      ‖((modifiedChebyshev ℂ n).comp ((X + C a + 2) * C (1 / 4 : ℂ))).coeff i‖ * (1 : ℝ) ^ i)
      (fun _ _ ↦ by positivity) hmem
    simpa only [one_pow, mul_one, show (1 : ℝ) + ‖a‖ + 1 = ‖a‖ + 2 by ring] using hle.trans h1
  · have hdeg := lt_of_le_of_lt (natDegree_modifiedChebyshev_shift_le a n) (not_le.mp htn)
    rw [coeff_eq_zero_of_natDegree_lt hdeg, norm_zero]; positivity

/-- Absolute summability of $n \mapsto ([X^t]\,to_n((X + a + 2)/4))\, q^{n(n+1)/2}$ on
$\|q\| < 1$. -/
theorem summable_norm_coeff_modifiedChebyshev_shift_mul_pow_triangular (a : ℂ) (t : ℕ) {q : ℂ}
    (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ ↦
      ‖((modifiedChebyshev ℂ n).comp ((X + C a + 2) * C (1 / 4 : ℂ))).coeff t *
        q ^ (n * (n + 1) / 2)‖) := by
  refine (summable_pow_mul_norm_pow_triangular (by positivity : (0 : ℝ) ≤ ‖a‖ + 2)
    hq).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_right (norm_coeff_modifiedChebyshev_shift_le a n t)
    (pow_nonneg (norm_nonneg q) _)

end GrowthBounds

/-! ### 2. Andrews–Rose Chebyshev Identities and Line-136 Erratum -/

section AndrewsRose

private lemma exists_sq_eq_complex (z : ℂ) : ∃ w : ℂ, w ^ 2 = z := by
  rcases eq_or_ne z 0 with rfl | hz
  · exact ⟨0, by norm_num⟩
  · refine ⟨z ^ (1 / 2 : ℂ), ?_⟩
    rw [sq, ← Complex.cpow_add _ _ hz]; norm_num

private lemma exists_laurent_param {x : ℂ} (hx : x ≠ 0) :
    ∃ ζ : ℂ, ζ ≠ 0 ∧ ζ + ζ⁻¹ ≠ 0 ∧ (ζ + ζ⁻¹) ^ 2 = x := by
  obtain ⟨w, hw⟩ := exists_sq_eq_complex x
  obtain ⟨s, hs⟩ := exists_sq_eq_complex (x - 4)
  let ζ : ℂ := (w + s) / 2
  have hquad : ζ ^ 2 - w * ζ + 1 = 0 := by dsimp only [ζ]; linear_combination (hs - hw) / 4
  have hζ : ζ ≠ 0 := fun h0 ↦ by rw [h0] at hquad; norm_num at hquad
  have hsum : ζ + ζ⁻¹ = w := by
    apply mul_right_cancel₀ hζ; rw [add_mul, inv_mul_cancel₀ hζ, ← sq]; linear_combination hquad
  refine ⟨ζ, hζ, fun h0 ↦ ?_, by rw [hsum, hw]⟩
  rw [h0] at hsum; rw [← hsum, zero_pow two_ne_zero] at hw; exact hx hw.symm

private lemma hasSum_modifiedChebyshev_triangular_of_ne_zero {x q : ℂ} (hx : x ≠ 0)
    (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (modifiedChebyshev ℂ n).eval (x / 4) * q ^ (n * (n + 1) / 2))
      ((∏' m : ℕ, (1 - q ^ (m + 1))) ^ 3 *
        ∏' m : ℕ, (1 + x * q ^ (m + 1) / (1 - q ^ (m + 1)) ^ 2)) := by
  obtain ⟨ζ, hζ, hζsum, hζsq⟩ := exists_laurent_param hx
  have hz : ζ ^ 2 ≠ 0 := pow_ne_zero 2 hζ
  have hpair :=
    ((Complex.hasSum_triangular_jacobi_triple_product hq hz).mul_left ζ).nat_add_neg_add_one
  have hlhs : ∀ n : ℕ,
      (ζ + ζ⁻¹) * ((modifiedChebyshev ℂ n).eval (x / 4) * q ^ (n * (n + 1) / 2)) =
        ζ * (q ^ (((n : ℤ) * ((n : ℤ) + 1)).toNat / 2) * (ζ ^ 2) ^ (n : ℤ)) +
          ζ * (q ^ ((-((n : ℤ) + 1) * (-((n : ℤ) + 1) + 1)).toNat / 2) *
            (ζ ^ 2) ^ (-((n : ℤ) + 1))) := fun n ↦ by
    have hpos : (((n : ℤ) * ((n : ℤ) + 1)).toNat / 2) = n * (n + 1) / 2 := by norm_cast
    have hneg : ((-((n : ℤ) + 1) * (-((n : ℤ) + 1) + 1)).toNat / 2) = n * (n + 1) / 2 := by
      have : -((n : ℤ) + 1) * (-((n : ℤ) + 1) + 1) = (n : ℤ) * ((n : ℤ) + 1) := by ring
      rw [this, hpos]
    have hp1 : ζ * (ζ ^ 2) ^ (n : ℤ) = ζ ^ (2 * n + 1) := by
      rw [zpow_natCast, ← pow_mul, pow_succ', mul_comm 2 n]
    have hp2 : ζ * (ζ ^ 2) ^ (-((n : ℤ) + 1)) = (ζ⁻¹) ^ (2 * n + 1) := by
      rw [zpow_neg, show ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) by push_cast; ring,
        zpow_natCast, ← pow_mul, show 2 * (n + 1) = (2 * n + 1) + 1 by ring, pow_succ,
        mul_inv, inv_pow, ← mul_assoc, mul_comm ζ, mul_assoc, mul_inv_cancel₀ hζ, mul_one]
    rw [hpos, hneg]; symm
    calc ζ * (q ^ (n * (n + 1) / 2) * (ζ ^ 2) ^ (n : ℤ)) +
            ζ * (q ^ (n * (n + 1) / 2) * (ζ ^ 2) ^ (-((n : ℤ) + 1)))
        = (ζ * (ζ ^ 2) ^ (n : ℤ) + ζ * (ζ ^ 2) ^ (-((n : ℤ) + 1))) * q ^ (n * (n + 1) / 2) := by
          ring
      _ = (ζ ^ (2 * n + 1) + (ζ⁻¹) ^ (2 * n + 1)) * q ^ (n * (n + 1) / 2) := by rw [hp1, hp2]
      _ = (ζ + ζ⁻¹) * ((modifiedChebyshev ℂ n).eval (x / 4) * q ^ (n * (n + 1) / 2)) := by
          rw [← add_inv_mul_modifiedChebyshev_eval_sq_div_four hζ n, hζsq]; ring
  have h1q_ne : ∀ m : ℕ, 1 - q ^ (m + 1) ≠ 0 := fun m h0 ↦ by
    have h1 : ‖q ^ (m + 1)‖ = 1 := by rw [← sub_eq_zero.mp h0, norm_one]
    rw [norm_pow] at h1
    exact (pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero m)).ne h1
  have hm_sub : Multipliable (fun m : ℕ ↦ 1 - q ^ (m + 1)) :=
    ModularForm.multipliable_one_sub_pow hq
  have hm_sub2 : Multipliable (fun m : ℕ ↦ (1 - q ^ (m + 1)) ^ 2) := by
    simpa only [sq] using hm_sub.mul hm_sub
  have hm_fac : Multipliable (fun m : ℕ ↦ 1 + x * q ^ (m + 1) / (1 - q ^ (m + 1)) ^ 2) := by
    refine (multipliable_one_add_mul_macMahonTerm (-2) x hq).congr fun m ↦ ?_
    rw [macMahonTerm_def, show 1 + (-2 : ℂ) * q ^ (m + 1) + q ^ (2 * (m + 1)) =
      (1 - q ^ (m + 1)) ^ 2 by rw [mul_comm 2 (m + 1), pow_mul]; ring, mul_div_assoc']
  have hm_inv : Multipliable (fun m : ℕ ↦ 1 + q ^ (m + 1) * (ζ ^ 2)⁻¹) :=
    (TauCeti.multipliable_one_sub_pow_mul hq (-(ζ ^ 2)⁻¹)).congr fun m ↦ by ring
  have hm_pos : Multipliable (fun m : ℕ ↦ 1 + q ^ (m + 1) * ζ ^ 2) :=
    (TauCeti.multipliable_one_sub_pow_mul hq (-(ζ ^ 2))).congr fun m ↦ by ring
  have hsub_sq : (∏' m : ℕ, (1 - q ^ (m + 1))) ^ 2 = ∏' m : ℕ, (1 - q ^ (m + 1)) ^ 2 := by
    rw [sq, ← hm_sub.tprod_mul hm_sub]; exact tprod_congr fun m ↦ (sq _).symm
  have hprod_eq :
      (∏' m : ℕ, (1 + q ^ (m + 1) * (ζ ^ 2)⁻¹)) * (∏' m : ℕ, (1 + q ^ (m + 1) * ζ ^ 2)) =
        (∏' m : ℕ, (1 - q ^ (m + 1))) ^ 2 *
          ∏' m : ℕ, (1 + x * q ^ (m + 1) / (1 - q ^ (m + 1)) ^ 2) := by
    rw [← hm_inv.tprod_mul hm_pos, hsub_sq, ← hm_sub2.tprod_mul hm_fac]
    refine tprod_congr fun m ↦ ?_
    have hsum2 : ζ ^ 2 + (ζ ^ 2)⁻¹ = x - 2 := by
      rw [← hζsq]; field_simp [hζ]; ring
    have hden : (1 - q ^ (m + 1)) ^ 2 ≠ 0 := pow_ne_zero 2 (h1q_ne m)
    calc (1 + q ^ (m + 1) * (ζ ^ 2)⁻¹) * (1 + q ^ (m + 1) * ζ ^ 2)
        = 1 + (ζ ^ 2 + (ζ ^ 2)⁻¹) * q ^ (m + 1) +
            ((ζ ^ 2)⁻¹ * ζ ^ 2) * (q ^ (m + 1)) ^ 2 := by ring
      _ = 1 + (x - 2) * q ^ (m + 1) + (q ^ (m + 1)) ^ 2 := by
          rw [hsum2, inv_mul_cancel₀ hz, one_mul]
      _ = (1 - q ^ (m + 1)) ^ 2 * (1 + x * q ^ (m + 1) / (1 - q ^ (m + 1)) ^ 2) := by
          rw [mul_add, mul_one, mul_div_cancel₀ _ hden]; ring
  have hrhs :
      ζ * ((1 + (ζ ^ 2)⁻¹) * (∏' m : ℕ, (1 - q ^ (m + 1))) *
          (∏' m : ℕ, (1 + q ^ (m + 1) * (ζ ^ 2)⁻¹)) * (∏' m : ℕ, (1 + q ^ (m + 1) * ζ ^ 2))) =
        (ζ + ζ⁻¹) * ((∏' m : ℕ, (1 - q ^ (m + 1))) ^ 3 *
          ∏' m : ℕ, (1 + x * q ^ (m + 1) / (1 - q ^ (m + 1)) ^ 2)) := by
    have hpre : ζ * (1 + (ζ ^ 2)⁻¹) = ζ + ζ⁻¹ := by field_simp [hζ]
    calc ζ * ((1 + (ζ ^ 2)⁻¹) * (∏' m : ℕ, (1 - q ^ (m + 1))) *
            (∏' m : ℕ, (1 + q ^ (m + 1) * (ζ ^ 2)⁻¹)) * (∏' m : ℕ, (1 + q ^ (m + 1) * ζ ^ 2)))
        = (ζ * (1 + (ζ ^ 2)⁻¹)) * (∏' m : ℕ, (1 - q ^ (m + 1))) *
            ((∏' m : ℕ, (1 + q ^ (m + 1) * (ζ ^ 2)⁻¹)) *
              (∏' m : ℕ, (1 + q ^ (m + 1) * ζ ^ 2))) := by ring
      _ = (ζ + ζ⁻¹) * ((∏' m : ℕ, (1 - q ^ (m + 1))) ^ 3 *
            ∏' m : ℕ, (1 + x * q ^ (m + 1) / (1 - q ^ (m + 1)) ^ 2)) := by
          rw [hpre, hprod_eq]; ring
  rw [hrhs] at hpair
  exact (hasSum_mul_left_iff hζsum).mp (hpair.congr_fun hlhs)

/-- **Andrews–Rose modified Chebyshev identity (`HasSum` form)**: for every $x \in \mathbb{C}$
and $\|q\| < 1$,
$$\sum_{n=0}^\infty to_n\!\left(\frac{x}{4}\right) q^{\binom{n+1}{2}} =
  (q; q)_\infty^3 \prod_{m=1}^\infty \left(1 + \frac{x q^m}{(1 - q^m)^2}\right).$$ -/
theorem hasSum_modifiedChebyshev_triangular (x : ℂ) {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (modifiedChebyshev ℂ n).eval (x / 4) * q ^ (n * (n + 1) / 2))
      ((∏' m : ℕ, (1 - q ^ (m + 1))) ^ 3 *
        ∏' m : ℕ, (1 + x * q ^ (m + 1) / (1 - q ^ (m + 1)) ^ 2)) := by
  rcases ne_or_eq x 0 with hx | rfl
  · exact hasSum_modifiedChebyshev_triangular_of_ne_zero hx hq
  · have hbound : ∀ (n : ℕ) (w : ℂ), ‖w‖ ≤ 1 →
        ‖(modifiedChebyshev ℂ n).eval (w / 4) * q ^ (n * (n + 1) / 2)‖ ≤
          (4 : ℝ) ^ n * ‖q‖ ^ (n * (n + 1) / 2) := fun n w hw ↦ by
      rw [norm_mul, norm_pow]
      have hb := norm_modifiedChebyshev_eval_shift_le (-2) w n
      simp only [show (w + (-2 : ℂ) + 2) / 4 = w / 4 by ring, norm_neg,
        show ‖(2 : ℂ)‖ = 2 by norm_num] at hb
      exact mul_le_mul_of_nonneg_right
        (hb.trans (pow_le_pow_left₀ (by positivity) (by linarith) n))
        (pow_nonneg (norm_nonneg q) _)
    have hsum0 :
        Summable (fun n : ℕ ↦ (modifiedChebyshev ℂ n).eval (0 / 4) * q ^ (n * (n + 1) / 2)) :=
      ((summable_pow_mul_norm_pow_triangular (by norm_num : (0 : ℝ) ≤ 4) hq).of_nonneg_of_le
        (fun _ ↦ norm_nonneg _) fun n ↦ hbound n 0 (by simp)).of_norm
    have hcont_lhs : ContinuousOn
        (fun w : ℂ ↦ ∑' n : ℕ, (modifiedChebyshev ℂ n).eval (w / 4) * q ^ (n * (n + 1) / 2))
        (Metric.closedBall (0 : ℂ) 1) :=
      continuousOn_tsum (u := fun n : ℕ ↦ (4 : ℝ) ^ n * ‖q‖ ^ (n * (n + 1) / 2))
        (fun n ↦ (((modifiedChebyshev ℂ n).continuous.comp (continuous_id.div_const 4)).mul
          continuous_const).continuousOn)
        (summable_pow_mul_norm_pow_triangular (by norm_num) hq) fun n w hw ↦
          hbound n w (by simpa [Metric.mem_closedBall, dist_zero_right] using hw)
    set C : ℝ := ∑' m : ℕ, ‖macMahonTerm (-2) q (m + 1)‖
    have hcont_rhs : ContinuousOn
        (fun w : ℂ ↦ (∏' m : ℕ, (1 - q ^ (m + 1))) ^ 3 *
          ∑' t : ℕ, macMahonSeries (-2) t q * w ^ t)
        (Metric.closedBall (0 : ℂ) 1) := by
      refine continuousOn_const.mul (continuousOn_tsum (u := fun t : ℕ ↦ C ^ t / t.factorial)
        (fun t ↦ (continuous_const.mul (continuous_pow t)).continuousOn)
        (Real.summable_pow_div_factorial C) fun t w hw ↦ ?_)
      rw [Metric.mem_closedBall, dist_zero_right] at hw
      rw [norm_mul, norm_pow]
      have hU : ‖macMahonSeries (-2) t q‖ ≤ C ^ t / t.factorial := by
        rw [macMahonSeries_def]
        refine (norm_tsum_le_tsum_norm (summable_norm_prod_macMahonTerm (-2) t hq)).trans ?_
        simpa only [norm_prod] using
          tsum_prod_norm_strictPosTuple_le (summable_norm_macMahonTerm (-2) hq) t
      calc ‖macMahonSeries (-2) t q‖ * ‖w‖ ^ t
          ≤ ‖macMahonSeries (-2) t q‖ * 1 :=
            mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg w) hw) (norm_nonneg _)
        _ ≤ C ^ t / t.factorial := by linarith
    have hseq_tend : Tendsto (fun k : ℕ ↦ (1 / ((k + 1 : ℕ) : ℂ))) atTop (𝓝 (0 : ℂ)) := by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℂ)
    have hseq_mem : ∀ k : ℕ, (1 / ((k + 1 : ℕ) : ℂ)) ∈ Metric.closedBall (0 : ℂ) 1 := fun k ↦ by
      rw [Metric.mem_closedBall, dist_zero_right, one_div, norm_inv, Complex.norm_natCast]
      exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos k)
    have hlim_l := (hcont_lhs.continuousWithinAt (by simp)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq_tend
        (Eventually.of_forall hseq_mem))
    have hlim_r := (hcont_rhs.continuousWithinAt (by simp)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq_tend
        (Eventually.of_forall hseq_mem))
    have hagree : ∀ k : ℕ,
        (∑' n : ℕ, (modifiedChebyshev ℂ n).eval ((1 / ((k + 1 : ℕ) : ℂ)) / 4) *
            q ^ (n * (n + 1) / 2)) =
          (∏' m : ℕ, (1 - q ^ (m + 1))) ^ 3 *
            ∑' t : ℕ, macMahonSeries (-2) t q * (1 / ((k + 1 : ℕ) : ℂ)) ^ t := fun k ↦ by
      have hk : (1 / ((k + 1 : ℕ) : ℂ)) ≠ 0 := by
        rw [one_div]; exact inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k))
      rw [(hasSum_modifiedChebyshev_triangular_of_ne_zero hk hq).tsum_eq,
        (hasSum_macMahonSeries_mul_pow (-2) _ hq).tsum_eq]
      congr 1; refine tprod_congr fun m ↦ ?_
      rw [macMahonTerm_def, show 1 + (-2 : ℂ) * q ^ (m + 1) + q ^ (2 * (m + 1)) =
        (1 - q ^ (m + 1)) ^ 2 by rw [mul_comm 2 (m + 1), pow_mul]; ring, mul_div_assoc']
    have heq0 := tendsto_nhds_unique hlim_l (hlim_r.congr fun k ↦ (hagree k).symm)
    have hrhs0 : (∏' m : ℕ, (1 - q ^ (m + 1))) ^ 3 *
        ∑' t : ℕ, macMahonSeries (-2) t q * (0 : ℂ) ^ t =
        (∏' m : ℕ, (1 - q ^ (m + 1))) ^ 3 *
          ∏' m : ℕ, (1 + 0 * q ^ (m + 1) / (1 - q ^ (m + 1)) ^ 2) := by
      rw [tsum_eq_single 0 fun t ht ↦ by rw [zero_pow ht, mul_zero]]; simp
    rw [← hrhs0, ← heq0]; exact hsum0.hasSum

/-- **Andrews–Rose modified Chebyshev identity (`tsum` product form)**: for $x \in \mathbb{C}$ and
$\|q\| < 1$,
$\sum_{n=0}^\infty to_n(x/4) q^{\binom{n+1}{2}} =
(q; q)_\infty^3 \prod_{m=1}^\infty (1 + x q^m / (1 - q^m)^2)$. -/
theorem tsum_modifiedChebyshev_triangular (x : ℂ) {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (modifiedChebyshev ℂ n).eval (x / 4) * q ^ (n * (n + 1) / 2)) =
      (∏' m : ℕ, (1 - q ^ (m + 1))) ^ 3 *
        ∏' m : ℕ, (1 + x * q ^ (m + 1) / (1 - q ^ (m + 1)) ^ 2) :=
  (hasSum_modifiedChebyshev_triangular x hq).tsum_eq

/-- **Andrews–Rose modified Chebyshev identity (`MacMahon` series form)**: for all
$x \in \mathbb{C}$ and $\|q\| < 1$,
$\sum_{n=0}^\infty to_n(x/4) q^{\binom{n+1}{2}} =
(q; q)_\infty^3 \sum_{t=0}^\infty U_t(-2, q) x^t$. -/
theorem tsum_modifiedChebyshev_triangular_eq_tsum_macMahonSeries (x : ℂ) {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (modifiedChebyshev ℂ n).eval (x / 4) * q ^ (n * (n + 1) / 2)) =
      (∏' m : ℕ, (1 - q ^ (m + 1))) ^ 3 * ∑' t : ℕ, macMahonSeries (-2) t q * x ^ t := by
  rw [tsum_modifiedChebyshev_triangular x hq, (hasSum_macMahonSeries_mul_pow (-2) x hq).tsum_eq]
  congr 1; refine tprod_congr fun m ↦ ?_
  rw [macMahonTerm_def, show 1 + (-2 : ℂ) * q ^ (m + 1) + q ^ (2 * (m + 1)) =
    (1 - q ^ (m + 1)) ^ 2 by rw [mul_comm 2 (m + 1), pow_mul]; ring, mul_div_assoc']

/-- **Andrews–Rose Chebyshev identity (`\label{ChebyAR}`, product form)**: for $x \in \mathbb{C}$
and $\|q\| < 1$,
$2 \sum_{n=0}^\infty T_{2n+1}(x/2) q^{n^2+n} =
x (q^2; q^2)_\infty^3 \prod_{m=1}^\infty (1 + x^2 q^{2m} / (1 - q^{2m})^2)$. -/
theorem andrews_rose_chebyshev_T (x : ℂ) {q : ℂ} (hq : ‖q‖ < 1) :
    2 * (∑' n : ℕ, (Chebyshev.T ℂ (2 * n + 1)).eval (x / 2) * q ^ (n ^ 2 + n)) =
      x * (∏' m : ℕ, (1 - q ^ (2 * (m + 1)))) ^ 3 *
        ∏' m : ℕ, (1 + x ^ 2 * q ^ (2 * (m + 1)) / (1 - q ^ (2 * (m + 1))) ^ 2) := by
  have hq2 : ‖q ^ 2‖ < 1 := TauCeti.norm_pow_lt_one hq two_ne_zero
  have h := congrArg (x * ·) (tsum_modifiedChebyshev_triangular (x ^ 2) hq2)
  rw [← tsum_mul_left] at h
  have hlhs : ∀ n : ℕ,
      2 * ((Chebyshev.T ℂ (2 * n + 1)).eval (x / 2) * q ^ (n ^ 2 + n)) =
        x * ((modifiedChebyshev ℂ n).eval (x ^ 2 / 4) * (q ^ 2) ^ (n * (n + 1) / 2)) := fun n ↦ by
    have hT := congrArg (Polynomial.eval (x / 2)) (X_mul_modifiedChebyshev_comp_sq ℂ n)
    simp only [eval_mul, eval_X, eval_comp, eval_pow] at hT
    have hpow : (q ^ 2) ^ (n * (n + 1) / 2) = q ^ (n ^ 2 + n) := by
      rw [← pow_mul, Nat.mul_div_cancel' (Nat.even_mul_succ_self n).two_dvd]; congr 1; ring
    rw [← hT, hpow, show (x / 2) ^ 2 = x ^ 2 / 4 by ring]; ring
  rw [← tsum_mul_left, tsum_congr hlhs, h, mul_assoc]
  congr 1; congr 1
  · congr 1; exact tprod_congr fun m ↦ by rw [← pow_mul]
  · exact tprod_congr fun m ↦ by rw [← pow_mul]

/-- **Repaired Andrews–Rose Chebyshev identity (`\label{ChebyAR}`, MacMahon series form)**: for
all $x \in \mathbb{C}$ and $\|q\| < 1$,
$2 \sum_{n=0}^\infty T_{2n+1}(x/2) q^{n^2+n} =
(q^2; q^2)_\infty^3 \sum_{t=0}^\infty U_t(-2, q^2) x^{2t+1}$. -/
theorem andrews_rose_chebyshev_T_eq_tsum_macMahonSeries (x : ℂ) {q : ℂ} (hq : ‖q‖ < 1) :
    2 * (∑' n : ℕ, (Chebyshev.T ℂ (2 * n + 1)).eval (x / 2) * q ^ (n ^ 2 + n)) =
      (∏' m : ℕ, (1 - q ^ (2 * (m + 1)))) ^ 3 *
        ∑' t : ℕ, macMahonSeries (-2) t (q ^ 2) * x ^ (2 * t + 1) := by
  have hq2 : ‖q ^ 2‖ < 1 := TauCeti.norm_pow_lt_one hq two_ne_zero
  have hfac : (∏' m : ℕ, (1 - q ^ (2 * (m + 1)))) ^ 3 *
      ∏' m : ℕ, (1 + x ^ 2 * q ^ (2 * (m + 1)) / (1 - q ^ (2 * (m + 1))) ^ 2) =
      (∏' m : ℕ, (1 - q ^ (2 * (m + 1)))) ^ 3 *
        ∑' t : ℕ, macMahonSeries (-2) t (q ^ 2) * (x ^ 2) ^ t := by
    have h := (tsum_modifiedChebyshev_triangular (x ^ 2) hq2).symm.trans
      (tsum_modifiedChebyshev_triangular_eq_tsum_macMahonSeries (x ^ 2) hq2)
    simpa only [← pow_mul] using h
  rw [andrews_rose_chebyshev_T x hq, mul_assoc, hfac, ← mul_assoc, mul_comm x, mul_assoc,
    ← tsum_mul_left]
  congr 1; exact tsum_congr fun t ↦ by rw [← pow_mul, pow_succ]; ring

private lemma macMahonTerm_neg_two_ofReal_eq (r : ℝ) (m : ℕ) :
    macMahonTerm (-2) (r : ℂ) m = ((r ^ m / (1 - r ^ m) ^ 2 : ℝ) : ℂ) := by
  rw [macMahonTerm_def]; push_cast; congr 1; rw [mul_comm 2 m, pow_mul]; ring

private lemma macMahonTerm_neg_two_real_lt {r₁ r₂ : ℝ} (h0 : 0 < r₁) (h12 : r₁ < r₂) (h2 : r₂ < 1)
    {m : ℕ} (hm : 1 ≤ m) :
    r₁ ^ m / (1 - r₁ ^ m) ^ 2 < r₂ ^ m / (1 - r₂ ^ m) ^ 2 := by
  have ha0 : 0 < r₁ ^ m := pow_pos h0 m
  have hab : r₁ ^ m < r₂ ^ m := pow_lt_pow_left₀ h12 h0.le (Nat.pos_iff_ne_zero.mp hm)
  have hb1 : r₂ ^ m < 1 := pow_lt_one₀ (lt_trans h0 h12).le h2 (Nat.pos_iff_ne_zero.mp hm)
  have ha1 : r₁ ^ m < 1 := lt_trans hab hb1
  have hab1 : r₁ ^ m * r₂ ^ m < 1 := by nlinarith
  rw [div_lt_div_iff₀ (sq_pos_of_pos (sub_pos.mpr ha1)) (sq_pos_of_pos (sub_pos.mpr hb1))]
  nlinarith

private lemma re_macMahonSeries_neg_two_ofReal {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (t : ℕ) :
    Summable (fun s : StrictPosTuple t ↦ ∏ i : Fin t, (r ^ (s i) / (1 - r ^ (s i)) ^ 2)) ∧
      (macMahonSeries (-2) t (r : ℂ)).re =
        ∑' s : StrictPosTuple t, ∏ i : Fin t, (r ^ (s i) / (1 - r ^ (s i)) ^ 2) := by
  have hrC : ‖(r : ℂ)‖ < 1 := by rw [Complex.norm_real, Real.norm_of_nonneg hr0.le]; exact hr1
  have hsum := Complex.reCLM.hasSum (summable_prod_macMahonTerm (-2) t hrC).hasSum
  have hcongr : ∀ s : StrictPosTuple t,
      Complex.reCLM (∏ i : Fin t, macMahonTerm (-2) (r : ℂ) (s i)) =
        ∏ i : Fin t, (r ^ (s i) / (1 - r ^ (s i)) ^ 2) := fun s ↦ by
    have hprod : (∏ i : Fin t, macMahonTerm (-2) (r : ℂ) (s i)) =
        ((∏ i : Fin t, (r ^ (s i) / (1 - r ^ (s i)) ^ 2) : ℝ) : ℂ) := by
      rw [Complex.ofReal_prod]
      exact Finset.prod_congr rfl fun i _ ↦ macMahonTerm_neg_two_ofReal_eq r (s i)
    rw [hprod]; exact Complex.ofReal_re _
  have hsum' := hsum.congr_fun fun s ↦ (hcongr s).symm
  refine ⟨hsum'.summable, ?_⟩
  change Complex.reCLM (macMahonSeries (-2) t (r : ℂ)) = _
  rw [macMahonSeries_def]; exact hsum'.tsum_eq.symm

/-- **Erratum counterexample (`main.tex` line 136)**: at $q = 1/2$ and $x = 1$, replacing $q^2$ by
$q$ in the Andrews–Rose MacMahon series fails because $U_t(-2, 1/4) \le U_t(-2, 1/2)$ for all $t$
with strict inequality at $t = 1$. -/
theorem andrews_rose_verbatim_ne_at_one_half :
    2 * (∑' n : ℕ, (Chebyshev.T ℂ (2 * n + 1)).eval ((1 : ℂ) / 2) * (1 / 2 : ℂ) ^ (n ^ 2 + n)) ≠
      (∏' m : ℕ, (1 - (1 / 2 : ℂ) ^ (2 * (m + 1)))) ^ 3 *
        ∑' t : ℕ, macMahonSeries (-2) t (1 / 2 : ℂ) * (1 : ℂ) ^ (2 * t + 1) := by
  have hq : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  have hq2 : ‖((1 / 2 : ℂ) ^ 2)‖ < 1 := TauCeti.norm_pow_lt_one hq two_ne_zero
  rw [andrews_rose_chebyshev_T_eq_tsum_macMahonSeries 1 hq]
  have hPne : (∏' m : ℕ, (1 - (1 / 2 : ℂ) ^ (2 * (m + 1)))) ^ 3 ≠ 0 := by
    refine pow_ne_zero 3 ?_
    have heq : (∏' m : ℕ, (1 - (1 / 2 : ℂ) ^ (2 * (m + 1)))) =
        ∏' m : ℕ, (1 - ((1 / 2 : ℂ) ^ 2) ^ (m + 1)) := tprod_congr fun m ↦ by rw [pow_mul]
    rw [heq]; exact TauCeti.tprod_one_sub_pow_ne_zero hq2
  intro heq
  have hsum_eq := mul_left_cancel₀ hPne heq
  have h14 : ((1 / 2 : ℂ) ^ 2) = (((1 / 4 : ℝ) : ℂ)) := by push_cast; norm_num
  have h12 : (1 / 2 : ℂ) = (((1 / 2 : ℝ) : ℂ)) := by push_cast; rfl
  have hs1 := Complex.reCLM.hasSum
    (by simpa only [one_pow, mul_one] using (summable_macMahonSeries_mul_pow (-2) 1 hq2).hasSum)
  have hs2 := Complex.reCLM.hasSum
    (by simpa only [one_pow, mul_one] using (summable_macMahonSeries_mul_pow (-2) 1 hq).hasSum)
  have hle_t : ∀ t : ℕ,
      (macMahonSeries (-2) t ((1 / 2 : ℂ) ^ 2)).re ≤ (macMahonSeries (-2) t (1 / 2 : ℂ)).re := by
    intro t
    obtain ⟨h1s, h1eq⟩ :=
      re_macMahonSeries_neg_two_ofReal (r := 1 / 4) (by norm_num) (by norm_num) t
    obtain ⟨h2s, h2eq⟩ :=
      re_macMahonSeries_neg_two_ofReal (r := 1 / 2) (by norm_num) (by norm_num) t
    rw [h14, h12, h1eq, h2eq]
    refine h1s.tsum_le_tsum (fun s ↦ ?_) h2s
    refine Finset.prod_le_prod₀ (fun i _ ↦ by positivity) fun i _ ↦
      (macMahonTerm_neg_two_real_lt (by norm_num) (by norm_num) (by norm_num) (s.one_le i)).le
  have hlt1 :
      (macMahonSeries (-2) 1 ((1 / 2 : ℂ) ^ 2)).re < (macMahonSeries (-2) 1 (1 / 2 : ℂ)).re := by
    have hm1 := Complex.reCLM.hasSum (summable_macMahonTerm (-2) hq2).hasSum
    have hm2 := Complex.reCLM.hasSum (summable_macMahonTerm (-2) hq).hasSum
    have hre1 : (macMahonSeries (-2) 1 ((1 / 2 : ℂ) ^ 2)).re =
        ∑' m : ℕ, (macMahonTerm (-2) ((1 / 2 : ℂ) ^ 2) (m + 1)).re := by
      rw [macMahonSeries_one]; exact hm1.tsum_eq.symm
    have hre2 : (macMahonSeries (-2) 1 (1 / 2 : ℂ)).re =
        ∑' m : ℕ, (macMahonTerm (-2) (1 / 2 : ℂ) (m + 1)).re := by
      rw [macMahonSeries_one]; exact hm2.tsum_eq.symm
    have hlt_m : ∀ m : ℕ, (macMahonTerm (-2) ((1 / 2 : ℂ) ^ 2) (m + 1)).re <
        (macMahonTerm (-2) (1 / 2 : ℂ) (m + 1)).re := fun m ↦ by
      rw [h14, h12, macMahonTerm_neg_two_ofReal_eq, macMahonTerm_neg_two_ofReal_eq,
        Complex.ofReal_re, Complex.ofReal_re]
      exact macMahonTerm_neg_two_real_lt (by norm_num) (by norm_num) (by norm_num) (Nat.succ_pos m)
    rw [hre1, hre2]
    exact hm1.summable.tsum_lt_tsum (i := 0) (fun m ↦ (hlt_m m).le) (hlt_m 0) hm2.summable
  have hre : (∑' t : ℕ, (macMahonSeries (-2) t ((1 / 2 : ℂ) ^ 2)).re) =
      ∑' t : ℕ, (macMahonSeries (-2) t (1 / 2 : ℂ)).re := by
    have h := congrArg Complex.re hsum_eq
    simp only [one_pow, mul_one] at h
    exact hs1.tsum_eq.trans (h.trans hs2.tsum_eq.symm)
  exact (hs1.summable.tsum_lt_tsum hle_t hlt1 hs2.summable).ne hre

/-- **Universal refutation of the verbatim line-136 claim**: the identity with
`U_t(-2, q)` in place of `U_t(-2, q^2)` does not hold across the open unit disk. -/
theorem not_forall_andrews_rose_verbatim :
    ¬ ∀ q : ℂ, ‖q‖ < 1 → ∀ x : ℂ,
      2 * (∑' n : ℕ, (Chebyshev.T ℂ (2 * n + 1)).eval (x / 2) * q ^ (n ^ 2 + n)) =
        (∏' m : ℕ, (1 - q ^ (2 * (m + 1)))) ^ 3 *
          ∑' t : ℕ, macMahonSeries (-2) t q * x ^ (2 * t + 1) :=
  fun h ↦ andrews_rose_verbatim_ne_at_one_half (h (1 / 2) (by norm_num) 1)

end AndrewsRose

/-! ### 3. Core Bivariate Generating Identity and `[x^t]` Extraction -/

section CoreIdentity

private lemma multipliable_and_ne_zero_quad_mul_one_sub (a : ℂ) {q : ℂ} (hq : ‖q‖ < 1)
    (hden : ∀ m : ℕ, 1 + a * q ^ (m + 1) + q ^ (2 * (m + 1)) ≠ 0) :
    Multipliable (fun m : ℕ ↦ (1 + a * q ^ (m + 1) + q ^ (2 * (m + 1))) * (1 - q ^ (m + 1))) ∧
      (∏' m : ℕ, (1 + a * q ^ (m + 1) + q ^ (2 * (m + 1))) * (1 - q ^ (m + 1))) ≠ 0 := by
  have hsum_q : Summable (fun m : ℕ ↦ ‖a * q ^ (m + 1) + q ^ (2 * (m + 1))‖) := by
    have h1 : Summable (fun m : ℕ ↦ ‖a‖ * ‖q‖ ^ (m + 1)) :=
      ((summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (norm_nonneg q) hq)).mul_left _
    have h2 : Summable (fun m : ℕ ↦ (‖q‖ ^ 2) ^ (m + 1)) :=
      (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (sq_nonneg _)
        (pow_lt_one₀ (norm_nonneg q) hq two_ne_zero))
    refine (h1.add h2).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ ?_
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_pow, norm_pow, pow_mul]
  have hm_quad : Multipliable (fun m : ℕ ↦ 1 + a * q ^ (m + 1) + q ^ (2 * (m + 1))) := by
    simpa only [add_assoc] using multipliable_one_add_of_summable hsum_q
  have hm_sub : Multipliable (fun m : ℕ ↦ 1 - q ^ (m + 1)) :=
    ModularForm.multipliable_one_sub_pow hq
  have hne_quad : (∏' m : ℕ, (1 + a * q ^ (m + 1) + q ^ (2 * (m + 1)))) ≠ 0 := by
    simpa only [add_assoc] using tprod_one_add_ne_zero_of_summable
      (f := fun m : ℕ ↦ a * q ^ (m + 1) + q ^ (2 * (m + 1)))
      (fun m ↦ by simpa only [add_assoc] using hden m) hsum_q
  refine ⟨hm_quad.mul hm_sub, ?_⟩
  rw [hm_quad.tprod_mul hm_sub]
  exact mul_ne_zero hne_quad (TauCeti.tprod_one_sub_pow_ne_zero hq)

/-- **Theorem 2.1**: for every $a, x, q \in \mathbb{C}$ with $\|q\| < 1$ and
$1 + a q^m + q^{2m} \ne 0$ for all $m \ge 1$,
$$\sum_{t=0}^\infty U_t(a, q) x^t =
  \Bigl(\prod_{m=1}^\infty \frac{1}{(1 + a q^m + q^{2m})(1 - q^m)}\Bigr)
  \sum_{n=0}^\infty to_n\!\left(\frac{x + a + 2}{4}\right) q^{\binom{n+1}{2}}.$$ -/
theorem tsum_macMahonSeries_mul_pow_eq_tsum_modifiedChebyshev (a x : ℂ) {q : ℂ} (hq : ‖q‖ < 1)
    (hden : ∀ m : ℕ, 1 + a * q ^ (m + 1) + q ^ (2 * (m + 1)) ≠ 0) :
    (∑' t : ℕ, macMahonSeries a t q * x ^ t) =
      (∏' m : ℕ, ((1 + a * q ^ (m + 1) + q ^ (2 * (m + 1))) * (1 - q ^ (m + 1)))⁻¹) *
        ∑' n : ℕ, (modifiedChebyshev ℂ n).eval ((x + a + 2) / 4) * q ^ (n * (n + 1) / 2) := by
  obtain ⟨hm_den, hne_den⟩ := multipliable_and_ne_zero_quad_mul_one_sub a hq hden
  rw [hm_den.tprod_inv₀ hne_den, (hasSum_macMahonSeries_mul_pow a x hq).tsum_eq,
    tsum_modifiedChebyshev_triangular (x + a + 2) hq]
  have hm_gen := multipliable_one_add_mul_macMahonTerm a x hq
  have hm_sub : Multipliable (fun m : ℕ ↦ 1 - q ^ (m + 1)) :=
    ModularForm.multipliable_one_sub_pow hq
  have hm_sub3 : Multipliable (fun m : ℕ ↦ (1 - q ^ (m + 1)) ^ 3) :=
    ((hm_sub.mul hm_sub).mul hm_sub).congr fun m ↦ by ring
  have hsub3 : (∏' m : ℕ, (1 - q ^ (m + 1))) ^ 3 = ∏' m : ℕ, (1 - q ^ (m + 1)) ^ 3 := by
    rw [pow_succ, sq, ← hm_sub.tprod_mul hm_sub, ← (hm_sub.mul hm_sub).tprod_mul hm_sub]
    exact tprod_congr fun m ↦ by ring
  have hm_rhs :
      Multipliable (fun m : ℕ ↦ 1 + (x + a + 2) * q ^ (m + 1) / (1 - q ^ (m + 1)) ^ 2) := by
    refine (multipliable_one_add_mul_macMahonTerm (-2) (x + a + 2) hq).congr fun m ↦ ?_
    rw [macMahonTerm_def, show 1 + (-2 : ℂ) * q ^ (m + 1) + q ^ (2 * (m + 1)) =
      (1 - q ^ (m + 1)) ^ 2 by rw [mul_comm 2 (m + 1), pow_mul]; ring, mul_div_assoc']
  have h1q_ne : ∀ m : ℕ, 1 - q ^ (m + 1) ≠ 0 := fun m h0 ↦ by
    have h1 : ‖q ^ (m + 1)‖ = 1 := by rw [← sub_eq_zero.mp h0, norm_one]
    rw [norm_pow] at h1
    exact (pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero m)).ne h1
  have hmul :
      (∏' m : ℕ, (1 + a * q ^ (m + 1) + q ^ (2 * (m + 1))) * (1 - q ^ (m + 1))) *
          (∏' m : ℕ, (1 + x * macMahonTerm a q (m + 1))) =
        (∏' m : ℕ, (1 - q ^ (m + 1))) ^ 3 *
          ∏' m : ℕ, (1 + (x + a + 2) * q ^ (m + 1) / (1 - q ^ (m + 1)) ^ 2) := by
    rw [← hm_den.tprod_mul hm_gen, hsub3, ← hm_sub3.tprod_mul hm_rhs]
    refine tprod_congr fun m ↦ ?_
    have hdm := hden m; have h1m := h1q_ne m
    rw [macMahonTerm_def]
    rw [show q ^ (2 * (m + 1)) = (q ^ (m + 1)) ^ 2 by rw [mul_comm, pow_mul]] at hdm ⊢
    field_simp [hdm, h1m]; ring
  rw [← hmul, ← mul_assoc, inv_mul_cancel₀ hne_den, one_mul]

/-- Specialization of Theorem 2.1 to $a \in \{-2, -1, 0, 1, 2\}$. -/
theorem tsum_macMahonSeries_mul_pow_of_mem_macMahonParamSet {a : ℤ} (ha : a ∈ macMahonParamSet)
    (x : ℂ) {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' t : ℕ, macMahonSeries (a : ℂ) t q * x ^ t) =
      (∏' m : ℕ, ((1 + (a : ℂ) * q ^ (m + 1) + q ^ (2 * (m + 1))) * (1 - q ^ (m + 1)))⁻¹) *
        ∑' n : ℕ, (modifiedChebyshev ℂ n).eval ((x + (a : ℂ) + 2) / 4) * q ^ (n * (n + 1) / 2) :=
  tsum_macMahonSeries_mul_pow_eq_tsum_modifiedChebyshev (a : ℂ) x hq fun m ↦
    one_add_mul_pow_add_pow_two_mul_ne_zero_of_mem_macMahonParamSet ha hq (Nat.succ_pos m)

/-- **Coefficientwise `[x^t]` form of Theorem 2.1**: for $a, q \in \mathbb{C}$ with $\|q\| < 1$
and $1 + a q^m + q^{2m} \ne 0$ for all $m \ge 1$, and every $t \in \mathbb{N}$,
$$U_t(a, q) =
  \Bigl(\prod_{m=1}^\infty \frac{1}{(1 + a q^m + q^{2m})(1 - q^m)}\Bigr)
  \sum_{n=0}^\infty \bigl([X^t]\,to_n((X + a + 2)/4)\bigr)\, q^{\binom{n+1}{2}}.$$ -/
theorem macMahonSeries_eq_tprod_inv_mul_tsum_coeff_modifiedChebyshev (a : ℂ) (t : ℕ) {q : ℂ}
    (hq : ‖q‖ < 1) (hden : ∀ m : ℕ, 1 + a * q ^ (m + 1) + q ^ (2 * (m + 1)) ≠ 0) :
    macMahonSeries a t q =
      (∏' m : ℕ, ((1 + a * q ^ (m + 1) + q ^ (2 * (m + 1))) * (1 - q ^ (m + 1)))⁻¹) *
        ∑' n : ℕ,
          ((modifiedChebyshev ℂ n).comp ((X + C a + 2) * C (1 / 4 : ℂ))).coeff t *
            q ^ (n * (n + 1) / 2) := by
  let Pinv : ℂ := ∏' m : ℕ, ((1 + a * q ^ (m + 1) + q ^ (2 * (m + 1))) * (1 - q ^ (m + 1)))⁻¹
  let p : ℕ → ℂ[X] := fun n ↦ (modifiedChebyshev ℂ n).comp ((X + C a + 2) * C (1 / 4 : ℂ))
  have hdeg : ∀ n, (p n).natDegree ≤ n := natDegree_modifiedChebyshev_shift_le a
  have hhas_rhs : ∀ {x : ℂ}, ‖x‖ < 1 →
      HasSum (fun k : ℕ ↦ (Pinv * ∑' n : ℕ, (p n).coeff k * q ^ (n * (n + 1) / 2)) * x ^ k)
        (∑' k : ℕ, macMahonSeries a k q * x ^ k) := fun {x} _ ↦ by
    let F : ℕ → ℕ → ℂ := fun n k ↦ (p n).coeff k * q ^ (n * (n + 1) / 2) * x ^ k
    have hF0 : ∀ n k, k ∉ Finset.range (n + 1) → F n k = 0 := fun n k hk ↦ by
      rw [Finset.mem_range, not_lt] at hk
      simp [F, coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hdeg n) hk)]
    have hrow_norm : ∀ n, Summable (fun k : ℕ ↦ ‖F n k‖) := fun n ↦
      summable_of_ne_finset_zero (s := Finset.range (n + 1)) fun k hk ↦ by simp [hF0 n k hk]
    have hrow_tsum : ∀ n, (∑' k : ℕ, ‖F n k‖) ≤ (‖x‖ + ‖a‖ + 1) ^ n * ‖q‖ ^ (n * (n + 1) / 2) :=
      fun n ↦ by
        rw [tsum_eq_sum (s := Finset.range (n + 1)) fun k hk ↦ by simp [hF0 n k hk]]
        have hsum_eq : (∑ k ∈ Finset.range (n + 1), ‖F n k‖) =
            (∑ k ∈ Finset.range (n + 1), ‖(p n).coeff k‖ * ‖x‖ ^ k) * ‖q‖ ^ (n * (n + 1) / 2) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun k _ ↦ by simp only [F, norm_mul, norm_pow]; ring
        rw [hsum_eq]
        exact mul_le_mul_of_nonneg_right
          (sum_norm_coeff_modifiedChebyshev_shift_le a (norm_nonneg x) n)
          (pow_nonneg (norm_nonneg q) _)
    have hmaj : Summable (fun n : ℕ ↦ ∑' k : ℕ, ‖F n k‖) :=
      (summable_pow_mul_norm_pow_triangular (by positivity) hq).of_nonneg_of_le
        (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) hrow_tsum
    let uNN : (Σ _ : ℕ, ℕ) → NNReal := fun z ↦ ⟨‖F z.1 z.2‖, norm_nonneg _⟩
    have huNN : Summable uNN := NNReal.summable_sigma.mpr
      ⟨fun n ↦ NNReal.summable_coe.mp (hrow_norm n), NNReal.summable_coe.mp <|
        hmaj.congr fun n ↦ (NNReal.coe_tsum (f := fun k ↦ uNN ⟨n, k⟩)).symm⟩
    have hprod_norm : Summable (fun z : ℕ × ℕ ↦ ‖F z.1 z.2‖) :=
      (Equiv.sigmaEquivProd ℕ ℕ).summable_iff.mp (NNReal.summable_coe.mpr huNN)
    have hprod : Summable (Function.uncurry F) := hprod_norm.of_norm
    have hswap : HasSum (fun k : ℕ ↦ ∑' n : ℕ, F n k) (∑' n : ℕ, ∑' k : ℕ, F n k) :=
      hprod.tsum_comm ▸ hprod.prod_symm.prod.hasSum
    have heval : ∀ n : ℕ, (∑' k : ℕ, F n k) =
        (modifiedChebyshev ℂ n).eval ((x + a + 2) / 4) * q ^ (n * (n + 1) / 2) := fun n ↦ by
      rw [tsum_eq_sum (s := Finset.range (n + 1)) (hF0 n)]
      have hev : (modifiedChebyshev ℂ n).eval ((x + a + 2) / 4) = (p n).eval x := by
        simp only [p, eval_comp, eval_mul, eval_add, eval_X, eval_C, eval_ofNat]; ring_nf
      rw [hev, eval_eq_sum_range' (Nat.lt_succ_of_le (hdeg n)), Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ by dsimp [F]; ring
    have hsum_eq : Pinv * (∑' n : ℕ, ∑' k : ℕ, F n k) = ∑' k : ℕ, macMahonSeries a k q * x ^ k := by
      rw [tsum_macMahonSeries_mul_pow_eq_tsum_modifiedChebyshev a x hq hden]
      exact congrArg (Pinv * ·) (tsum_congr heval)
    rw [← hsum_eq]
    refine (hswap.mul_left Pinv).congr_fun fun k ↦ ?_
    rw [mul_assoc, ← tsum_mul_right]
  exact eq_of_hasSum_pow_unitDisk
    (fun {x} _ ↦ (summable_macMahonSeries_mul_pow a x hq).hasSum) hhas_rhs t

/-- Coefficientwise `[x^t]` identity specialized to $a \in \{-2, -1, 0, 1, 2\}$. -/
theorem macMahonSeries_eq_tprod_inv_mul_tsum_coeff_modifiedChebyshev_of_mem {a : ℤ}
    (ha : a ∈ macMahonParamSet) (t : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    macMahonSeries (a : ℂ) t q =
      (∏' m : ℕ, ((1 + (a : ℂ) * q ^ (m + 1) + q ^ (2 * (m + 1))) * (1 - q ^ (m + 1)))⁻¹) *
        ∑' n : ℕ,
          ((modifiedChebyshev ℂ n).comp ((X + C (a : ℂ) + 2) * C (1 / 4 : ℂ))).coeff t *
            q ^ (n * (n + 1) / 2) :=
  macMahonSeries_eq_tprod_inv_mul_tsum_coeff_modifiedChebyshev (a : ℂ) t hq fun m ↦
    one_add_mul_pow_add_pow_two_mul_ne_zero_of_mem_macMahonParamSet ha hq (Nat.succ_pos m)

end CoreIdentity

end Papers.arxiv_2409_20400

end
