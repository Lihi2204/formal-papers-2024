module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Y. Wang, Max Wenqiang Xu, "Average
   sizes of mixed character sums", arXiv:2411.14181, https://arxiv.org/abs/2411.14181, DOI:
   https://doi.org/10.1017/prm.2026.10123. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_14181.Defs

import PaperLib.NumberTheory.Analytic.FareyArcs.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Papers.arxiv_2411_14181.CleanCounting
import Papers.arxiv_2411_14181.ShortSumBound

/-!
# Main Theorem: Average Size of Mixed Character Sums (`arXiv:2411.14181`)

Completes the formalization of *Average sizes of mixed character sums* by Victor Y. Wang and
Max Wenqiang Xu (`main.tex`, Sections 1 and 4):

- Large-range (`\sqrt{r} \le x \le r`) and full-range (`1 \le x \le r`) smoothly weighted
  fourth-moment upper bounds.
- Theorem 1.1: uniform square-root average size
  $\sqrt{x} \ll \mathbb{E}_{\chi \bmod r} |\sum_{1 \le n \le x} \chi(n) e(n\theta) w(n/x)| \ll
  \sqrt{x}$ for $x_0(w) \le x \le r$ under the Diophantine condition `\eqref{1.4}`.
- Joint intended-domain non-vacuity check specializing Theorem 1.1 to $\theta = \sqrt{2}$ and
  `w = smoothUnitBump` over an unbounded sequence of primes $r$.
- Section 1 Remark: unweighted second-moment bound at $x = r$, exact periodicity identity for
  $x = m r$ (repairing the literal `1 - e((x - r)\theta)` numerator in `main.tex:228` to
  `1 - e(x\theta)` with a compiling counterexample), and the conditional prime-pair triangle
  inequality showing necessity of $x \le r$.

## Main declarations

- `exists_charAvg_norm_weightedMixedCharSum_pow_four_le_of_sqrt_le`: large-range weighted fourth
  moment bound for $\sqrt{r} \le x \le r$.
- `exists_charAvg_norm_weightedMixedCharSum_pow_four_le`: full-range weighted fourth moment
  bound $\mathbb{E}_{\chi} |\sum_{1 \le n \le x} \chi(n) e(n\theta) w(n/x)|^4 \le C_4 x^2$ for
  $1 \le x \le r$.
- `exists_charAvg_norm_weightedMixedCharSum_bounds`: Theorem 1.1.
- `exists_charAvg_norm_weightedMixedCharSum_bounds_sqrt_two_smoothUnitBump`: non-vacuity
  specialization to $\theta = \sqrt{2}$ and `smoothUnitBump` with prime $r \ge x_0$.
- `charAvg_norm_mixedCharSum_sq_eq`, `charAvg_norm_mixedCharSum_le_sqrt`,
  `charAvg_norm_mixedCharSum_mul_nat`, `charAvg_norm_mixedCharSum_mul_nat_le`,
  `remark_periodicity_literal_counterexample`, `exists_prime_mem_pair_le_norm_one_sub_stdExp`,
  `remark_exists_infinitely_many_primes_unweighted_mul_le`: Section 1 Remark estimates, sharp
  periodicity repair, and literal typo counterexample.

## Source correspondence

`main.tex` (Sections 1 and 4):
- `\label{eqn: 4 upper weight}` (lines 199–201 and 934–969):
  `exists_charAvg_norm_weightedMixedCharSum_pow_four_le_of_sqrt_le` and
  `exists_charAvg_norm_weightedMixedCharSum_pow_four_le`.
- Theorem 1.1 (`\label{THM: main}`, lines 165–177):
  `exists_charAvg_norm_weightedMixedCharSum_bounds`, with intended-domain witness
  `exists_charAvg_norm_weightedMixedCharSum_bounds_sqrt_two_smoothUnitBump`.
- Section 1 Remark (lines 223–246): `charAvg_norm_mixedCharSum_sq_eq`,
  `charAvg_norm_mixedCharSum_le_sqrt`, `charAvg_norm_mixedCharSum_mul_nat`,
  `charAvg_norm_mixedCharSum_mul_nat_le`, `remark_periodicity_literal_counterexample`,
  `exists_prime_mem_pair_le_norm_one_sub_stdExp`, and
  `remark_exists_infinitely_many_primes_unweighted_mul_le`.

## Formalization Notes

In `main.tex` (`arXiv:2411.14181`), the unnumbered display in the
Section 1 Remark (line 228) prints $\frac{|1 - e((x - r)\theta)|}{|1 - e(r\theta)|}$ in place of
$\frac{|1 - e(x\theta)|}{|1 - e(r\theta)|}$ for $x \equiv 0 \pmod{r}$. Refuted at
$\theta = \sqrt{2}$, $r = 3$, $x = 6$ by `remark_periodicity_literal_counterexample`, and
repaired by `charAvg_norm_mixedCharSum_mul_nat`.
-/

public section

namespace Papers.arxiv_2411_14181

open scoped ContDiff
open DirichletCharacter

/-! ### 1. Large-range and full-range weighted fourth-moment upper bounds -/

/-- **Large-range weighted fourth-moment upper bound (`\label{eqn: 4 upper weight}`,
$\sqrt{r} \le x \le r$)**: combining the dyadic Fourier-Poisson decomposition (with $\delta = 1$
and $A = 2$), the congruent residue-class tail bound, and Theorem 4.4 yields $\mathbb{E}_{\chi
\bmod r} |\sum_{1 \le n \le x} \chi(n)
e(n\theta) w(n/x)|^4 \le C_4 x^2$ uniformly for all primes $r$ and $\sqrt{r} \le x \le r$. -/
theorem exists_charAvg_norm_weightedMixedCharSum_pow_four_le_of_sqrt_le
    {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) (hsupp : tsupport w ⊆ Set.Icc 0 1)
    {θ C : ℝ} (hθ_irr : Irrational θ) (hC : 0 < C)
    (hθ : ∀ q : ℕ, 1 ≤ q → C * Real.exp (-(q : ℝ) ^ ((1 : ℝ) / 4)) ≤
      Real.distInt ((q : ℝ) * θ)) :
    ∃ C₄ : ℝ, 0 < C₄ ∧
      ∀ {r : ℕ}, r.Prime → ∀ {x : ℝ}, Real.sqrt r ≤ x → x ≤ (r : ℝ) →
        charAvg r (fun χ ↦ ‖weightedMixedCharSum χ w θ x‖ ^ 4) ≤ C₄ * x ^ 2 := by
  obtain ⟨C_dyad, hC_dyad_pos, hdyad⟩ :=
    exists_charAvg_norm_weightedMixedCharSum_pow_four_le_dyadic hw hsupp
      (δ := 1) one_pos (A := 2) (by norm_num)
  obtain ⟨C_k, hC_k_pos, hk⟩ :=
    exists_norm_tsum_congr_neg_approxNum_le hθ_irr hw hsupp (N := 2) le_rfl
  obtain ⟨K, hK_pos, hN4⟩ := exists_dualQuadCongCount_le hC hθ
  refine ⟨8 * C_k ^ 4 + C_dyad * (K * 9 * 2 + K * 63 * 2), by positivity, ?_⟩
  intro r hr x hx_lo hx_hi
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr.two_le
  have hr_pos : (0 : ℝ) < r := by positivity
  have hrx_sq : (r : ℝ) ≤ x ^ 2 := by
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg r) hx_lo 2
    rwa [Real.sq_sqrt hr_pos.le] at hsq
  have hx1 : 1 ≤ x := by
    have hx_nn : 0 ≤ x := (Real.sqrt_nonneg r).trans hx_lo
    by_contra hlt
    push Not at hlt
    have hx2_lt : x ^ 2 < 1 := by nlinarith
    linarith
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  obtain ⟨hsum_term, hbd_dyad⟩ := hdyad hr θ hx_pos
  have htail_avg :
      charAvg r (fun χ ↦ ‖∑' q : ℤ,
        modTwistFourier r χ θ (-approxNum r θ + q * (r : ℤ)) *
          archTwistFourier w θ x r (-approxNum r θ + q * (r : ℤ))‖ ^ 4) ≤
        C_k ^ 4 * x ^ 2 := by
    have hpt : ∀ χ : DirichletCharacter ℂ r,
        ‖∑' q : ℤ,
          modTwistFourier r χ θ (-approxNum r θ + q * (r : ℤ)) *
            archTwistFourier w θ x r (-approxNum r θ + q * (r : ℤ))‖ ^ 4 ≤
          C_k ^ 4 * x ^ 2 := by
      intro χ
      have h1 := hk hr χ hx1
      rw [show (1 - ((2 : ℕ) : ℤ) : ℤ) = (-1 : ℤ) by decide, zpow_neg_one] at h1
      have hle_Ck : C_k * x⁻¹ ≤ C_k :=
        mul_le_of_le_one_right hC_k_pos.le (inv_le_one_of_one_le₀ hx1)
      have hpow :
          ‖∑' q : ℤ,
            modTwistFourier r χ θ (-approxNum r θ + q * (r : ℤ)) *
              archTwistFourier w θ x r (-approxNum r θ + q * (r : ℤ))‖ ^ 4 ≤
            C_k ^ 4 :=
        (pow_le_pow_left₀ (norm_nonneg _) (h1.trans hle_Ck) 4)
      have hx2_ge : 1 ≤ x ^ 2 := one_le_pow₀ hx1
      exact hpow.trans (le_mul_of_one_le_right (pow_nonneg hC_k_pos.le 4) hx2_ge)
    exact (charAvg_mono hr.two_le hpt).trans_eq (charAvg_const hr _)
  let W : ℕ → ℝ := fun j ↦ ((2 : ℝ) ^ (-(1 : ℝ))) ^ j
  let term : ℕ → ℝ := fun j ↦
    (W j) ^ (-3 : ℤ) *
      (x / (1 + if 1 ≤ j then (dyadicFreqScale x r j * x / (r : ℝ)) ^ 2 else 0)) ^ 4 *
      ((r : ℝ) ^ 2)⁻¹ * (dualQuadCongCount r (approxNum r θ) (dyadicFreqSet x r j) : ℝ)
  let T₀ : ℝ := 2 + (r : ℝ) / x
  have hT₀_pos : 0 < T₀ := by positivity
  have hbox1 : x ^ 4 / (r : ℝ) ^ 2 * T₀ ^ 2 ≤ 9 * x ^ 2 := by
    have hxr_le : x / (r : ℝ) ≤ 1 := (div_le_one hr_pos).mpr hx_hi
    have hlin : 0 ≤ 2 * x / (r : ℝ) + 1 := by positivity
    have hlin_ub : 2 * x / (r : ℝ) + 1 ≤ 3 := by rw [mul_div_assoc]; linarith
    have hsq_ub : (2 * x / (r : ℝ) + 1) ^ 2 ≤ 9 := by nlinarith
    have hid : x ^ 4 / (r : ℝ) ^ 2 * T₀ ^ 2 = x ^ 2 * (2 * x / (r : ℝ) + 1) ^ 2 := by
      dsimp only [T₀]
      field_simp [hx_pos.ne', hr_pos.ne']
    rw [hid]
    exact (mul_le_mul_of_nonneg_left hsq_ub (sq_nonneg x)).trans_eq (mul_comm _ _)
  have hbox2 : x ^ 4 / (r : ℝ) ^ 2 * T₀ ^ 4 / (r : ℝ) ≤ 63 * x ^ 2 := by
    have hT₀_div_r : T₀ ^ 2 / (r : ℝ) ≤ 7 := by
      have hid : T₀ ^ 2 / (r : ℝ) = 4 / (r : ℝ) + 4 / x + (r : ℝ) / x ^ 2 := by
        dsimp only [T₀]
        field_simp [hx_pos.ne', hr_pos.ne']
        ring
      have h4r : 4 / (r : ℝ) ≤ 2 := (div_le_iff₀ hr_pos).mpr (by linarith)
      have h4x : 4 / x ≤ 4 := (div_le_iff₀ hx_pos).mpr (by linarith)
      have hrx2 : (r : ℝ) / x ^ 2 ≤ 1 := (div_le_one (sq_pos_of_pos hx_pos)).mpr hrx_sq
      linarith
    calc x ^ 4 / (r : ℝ) ^ 2 * T₀ ^ 4 / (r : ℝ)
        = (x ^ 4 / (r : ℝ) ^ 2 * T₀ ^ 2) * (T₀ ^ 2 / (r : ℝ)) := by ring
      _ ≤ (9 * x ^ 2) * 7 := mul_le_mul hbox1 hT₀_div_r (by positivity) (by positivity)
      _ = 63 * x ^ 2 := by ring
  let maj : ℕ → ℝ := fun j ↦
    K * (9 * x ^ 2) * (1 / 8 : ℝ) ^ j + K * (63 * x ^ 2) * (1 / 2 : ℝ) ^ j
  have hmaj_sum : Summable maj :=
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (K * (9 * x ^ 2))).add
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (K * (63 * x ^ 2)))
  have hterm_le : ∀ j : ℕ, term j ≤ maj j := by
    intro j
    have hW_eq : (W j) ^ (-3 : ℤ) = (8 : ℝ) ^ j := by
      dsimp only [W]
      rw [Real.rpow_neg_one, inv_pow, show (-3 : ℤ) = -((3 : ℕ) : ℤ) by decide,
        zpow_neg, zpow_natCast, inv_pow, inv_inv, ← pow_mul, mul_comm j 3, pow_mul,
        show (2 : ℝ) ^ 3 = 8 by norm_num]
    have hfrac_le :
        (x / (1 + if 1 ≤ j then (dyadicFreqScale x r j * x / (r : ℝ)) ^ 2 else 0)) ^ 4 ≤
          x ^ 4 * ((256 : ℝ) ^ j)⁻¹ := by
      cases j with
      | zero =>
        simp only [Nat.not_le.mpr zero_lt_one, ↓reduceIte, add_zero, div_one, pow_zero, inv_one,
          mul_one, le_refl]
      | succ j' =>
        simp only [Nat.one_le_iff_ne_zero, ne_eq, Nat.succ_ne_zero, not_false_eq_true, ↓reduceIte]
        have hTj_eq : dyadicFreqScale x r (j' + 1) = (2 : ℝ) ^ (j' + 1) * T₀ := by
          rw [dyadicFreqScale_def]
        have hD_ge : (2 : ℝ) ^ (j' + 1) ≤ dyadicFreqScale x r (j' + 1) * x / (r : ℝ) := by
          rw [hTj_eq]
          have hmul' : (2 : ℝ) ^ (j' + 1) * T₀ * x / (r : ℝ) =
              (2 : ℝ) ^ (j' + 1) * (2 * x / (r : ℝ) + 1) := by
            dsimp only [T₀]
            field_simp [hx_pos.ne', hr_pos.ne']
          rw [hmul']
          exact le_mul_of_one_le_right (by positivity)
            (le_add_of_nonneg_of_le (div_nonneg (mul_nonneg zero_le_two hx_pos.le) hr_pos.le)
              le_rfl)
        have hden_ge : ((2 : ℝ) ^ (j' + 1)) ^ 2 ≤
            1 + (dyadicFreqScale x r (j' + 1) * x / (r : ℝ)) ^ 2 := by
          have hsq := pow_le_pow_left₀ (by positivity) hD_ge 2
          linarith
        have hdiv : x / (1 + (dyadicFreqScale x r (j' + 1) * x / (r : ℝ)) ^ 2) ≤
            x / ((2 : ℝ) ^ (j' + 1)) ^ 2 :=
          div_le_div_of_nonneg_left hx_pos.le (by positivity) hden_ge
        have hpow4 := pow_le_pow_left₀ (by positivity) hdiv 4
        refine hpow4.trans_eq ?_
        rw [div_pow, div_eq_mul_inv, ← pow_mul, ← pow_mul,
          show (j' + 1) * (2 * 4) = 8 * (j' + 1) by ring, pow_mul,
          show (2 : ℝ) ^ 8 = 256 by norm_num]
    have hcount := hN4 hr hx_pos j
    have hTj_eq : dyadicFreqScale x r j = (2 : ℝ) ^ j * T₀ := by rw [dyadicFreqScale_def]
    rw [hTj_eq] at hcount
    have hprod_le :
        term j ≤ (8 : ℝ) ^ j * (x ^ 4 * ((256 : ℝ) ^ j)⁻¹) * ((r : ℝ) ^ 2)⁻¹ *
          (K * (((2 : ℝ) ^ j * T₀) ^ 2 + ((2 : ℝ) ^ j * T₀) ^ 4 / (r : ℝ))) := by
      dsimp only [term]
      rw [hW_eq]
      exact mul_le_mul
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hfrac_le (by positivity)) (by positivity))
        hcount (Nat.cast_nonneg _) (by positivity)
    have hcomb :
        (8 : ℝ) ^ j * (x ^ 4 * ((256 : ℝ) ^ j)⁻¹) * ((r : ℝ) ^ 2)⁻¹ *
            (K * (((2 : ℝ) ^ j * T₀) ^ 2 + ((2 : ℝ) ^ j * T₀) ^ 4 / (r : ℝ))) =
          K * (x ^ 4 / (r : ℝ) ^ 2 * T₀ ^ 2) * (1 / 8 : ℝ) ^ j +
            K * (x ^ 4 / (r : ℝ) ^ 2 * T₀ ^ 4 / (r : ℝ)) * (1 / 2 : ℝ) ^ j := by
      have h18 : (8 : ℝ) ^ j * ((256 : ℝ) ^ j)⁻¹ * ((2 : ℝ) ^ j) ^ 2 = (1 / 8 : ℝ) ^ j := by
        rw [← pow_mul, mul_comm j 2, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num,
          ← inv_pow, ← mul_pow, ← mul_pow]
        congr 1
        norm_num
      have h12 : (8 : ℝ) ^ j * ((256 : ℝ) ^ j)⁻¹ * ((2 : ℝ) ^ j) ^ 4 = (1 / 2 : ℝ) ^ j := by
        rw [← pow_mul, mul_comm j 4, pow_mul, show (2 : ℝ) ^ 4 = 16 by norm_num,
          ← inv_pow, ← mul_pow, ← mul_pow]
        congr 1
        norm_num
      calc
        (8 : ℝ) ^ j * (x ^ 4 * ((256 : ℝ) ^ j)⁻¹) * ((r : ℝ) ^ 2)⁻¹ *
            (K * (((2 : ℝ) ^ j * T₀) ^ 2 + ((2 : ℝ) ^ j * T₀) ^ 4 / (r : ℝ)))
          = K * (x ^ 4 / (r : ℝ) ^ 2 * T₀ ^ 2) *
              ((8 : ℝ) ^ j * ((256 : ℝ) ^ j)⁻¹ * ((2 : ℝ) ^ j) ^ 2) +
            K * (x ^ 4 / (r : ℝ) ^ 2 * T₀ ^ 4 / (r : ℝ)) *
              ((8 : ℝ) ^ j * ((256 : ℝ) ^ j)⁻¹ * ((2 : ℝ) ^ j) ^ 4) := by ring
        _ = K * (x ^ 4 / (r : ℝ) ^ 2 * T₀ ^ 2) * (1 / 8 : ℝ) ^ j +
            K * (x ^ 4 / (r : ℝ) ^ 2 * T₀ ^ 4 / (r : ℝ)) * (1 / 2 : ℝ) ^ j := by
          rw [h18, h12]
    refine (hprod_le.trans_eq hcomb).trans ?_
    dsimp only [maj]
    gcongr
  have htsum_term :
      (∑' j : ℕ, term j) ≤ (K * 9 * 2 + K * 63 * 2) * x ^ 2 := by
    have hsum1 : Summable (fun j : ℕ ↦ K * (9 * x ^ 2) * (1 / 8 : ℝ) ^ j) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have hsum2 : Summable (fun j : ℕ ↦ K * (63 * x ^ 2) * (1 / 2 : ℝ) ^ j) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have hle_tsum := Summable.tsum_le_tsum hterm_le hsum_term hmaj_sum
    rw [Summable.tsum_add hsum1 hsum2, tsum_mul_left, tsum_mul_left,
      tsum_geometric_of_lt_one (by norm_num) (by norm_num),
      tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at hle_tsum
    have h87 : (1 - (1 / 8 : ℝ))⁻¹ ≤ 2 := by norm_num
    have h12 : (1 - (1 / 2 : ℝ))⁻¹ = (2 : ℝ) := by norm_num
    rw [h12] at hle_tsum
    have hmul_le :
        K * (9 * x ^ 2) * (1 - (1 / 8 : ℝ))⁻¹ ≤ K * (9 * x ^ 2) * 2 :=
      mul_le_mul_of_nonneg_left h87 (by positivity)
    linarith
  calc charAvg r (fun χ ↦ ‖weightedMixedCharSum χ w θ x‖ ^ 4)
      ≤ 8 * charAvg r (fun χ ↦ ‖∑' q : ℤ,
          modTwistFourier r χ θ (-approxNum r θ + q * (r : ℤ)) *
            archTwistFourier w θ x r (-approxNum r θ + q * (r : ℤ))‖ ^ 4) +
          C_dyad * ∑' j : ℕ, term j := hbd_dyad
    _ ≤ 8 * (C_k ^ 4 * x ^ 2) + C_dyad * ((K * 9 * 2 + K * 63 * 2) * x ^ 2) :=
        add_le_add (mul_le_mul_of_nonneg_left htail_avg (by positivity))
          (mul_le_mul_of_nonneg_left htsum_term hC_dyad_pos.le)
    _ = (8 * C_k ^ 4 + C_dyad * (K * 9 * 2 + K * 63 * 2)) * x ^ 2 := by ring

/-- **Full-range weighted fourth-moment upper bound**: for any
$C^\infty$ weight $w : \mathbb{R} \to \mathbb{R}$ supported in $[0, 1]$ and any irrational $\theta$
satisfying $\|q\theta\| \ge C \exp(-q^{1/4})$ for all $q \ge 1$ ($C > 0$), there exists
$C_4 > 0$ depending only on $w, \theta, C$ such that
$\mathbb{E}_{\chi \bmod r} |\sum_{1 \le n \le x} \chi(n) e(n\theta) w(n/x)|^4 \le C_4 x^2$ for
every prime $r$ and every $1 \le x \le r$. -/
theorem exists_charAvg_norm_weightedMixedCharSum_pow_four_le
    {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) (hsupp : tsupport w ⊆ Set.Icc 0 1)
    {θ C : ℝ} (hθ_irr : Irrational θ) (hC : 0 < C)
    (hθ : ∀ q : ℕ, 1 ≤ q → C * Real.exp (-(q : ℝ) ^ ((1 : ℝ) / 4)) ≤
      Real.distInt ((q : ℝ) * θ)) :
    ∃ C₄ : ℝ, 0 < C₄ ∧
      ∀ {r : ℕ}, r.Prime → ∀ {x : ℝ}, 1 ≤ x → x ≤ (r : ℝ) →
        charAvg r (fun χ ↦ ‖weightedMixedCharSum χ w θ x‖ ^ 4) ≤ C₄ * x ^ 2 := by
  obtain ⟨C_w, hCw, _, hps⟩ := exists_weightedMixedCharSum_pow_four_partial_summation hw hsupp
  obtain ⟨C_short, hCs, hshort⟩ :=
    exists_charAvg_norm_mixedCharSum_pow_four_le_of_le_sqrt hθ_irr hC hθ
  obtain ⟨C_large, hCl, hlarge⟩ :=
    exists_charAvg_norm_weightedMixedCharSum_pow_four_le_of_sqrt_le hw hsupp hθ_irr hC hθ
  refine ⟨max (C_w * C_short) C_large, lt_of_lt_of_le hCl (le_max_right _ _), ?_⟩
  intro r hr x hx1 hxr
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  rcases le_or_gt x (Real.sqrt r) with hle | hgt
  · have hbd := hps hr θ hx_pos hCs.le fun n hn ↦ by
      rcases Finset.mem_Icc.mp hn with ⟨hn1, hnx⟩
      have hnr : (n : ℝ) ≤ Real.sqrt r :=
        ((Nat.cast_le.mpr hnx).trans (Nat.floor_le hx_pos.le)).trans hle
      exact hshort hr (by exact_mod_cast hn1) hnr
    exact hbd.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg x))
  · exact (hlarge hr hgt.le hxr).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg x))

/-! ### 2. Main theorem and intended-domain non-vacuity -/

/-- **Theorem 1.1**: for any $C^\infty$ weight
$w : \mathbb{R} \to \mathbb{R}$ with `tsupport w ⊆ [0, 1]` and
$\int_0^1 w(t)^2\, \mathrm{d}t > 0$, there exists $x_0 \ge 2$ depending only on $w$ such that
for every irrational $\theta \in \mathbb{R}$ satisfying $\|q\theta\| \ge C \exp(-q^{1/4})$ for
all $q \ge 1$ ($C > 0$), there exist constants $0 < c_1, c_2$ depending only on $w, \theta, C$ such
that for every prime $r$ and every $x_0 \le x \le r$,
$$c_1 \sqrt{x} \le \mathbb{E}_{\chi \bmod r} \Big|\sum_{1 \le n \le x} \chi(n) e(n\theta)
w(n/x)\Big| \le c_2 \sqrt{x}.$$ -/
theorem exists_charAvg_norm_weightedMixedCharSum_bounds
    {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) (hsupp : tsupport w ⊆ Set.Icc 0 1)
    (hpos : 0 < ∫ t in (0 : ℝ)..1, (w t) ^ 2) :
    ∃ x₀ : ℝ, 2 ≤ x₀ ∧
      ∀ {θ C : ℝ}, Irrational θ → 0 < C →
        (∀ q : ℕ, 1 ≤ q → C * Real.exp (-(q : ℝ) ^ ((1 : ℝ) / 4)) ≤
          Real.distInt ((q : ℝ) * θ)) →
        ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
          ∀ {r : ℕ}, r.Prime → ∀ {x : ℝ}, x₀ ≤ x → x ≤ (r : ℝ) →
            c₁ * Real.sqrt x ≤ charAvg r (fun χ ↦ ‖weightedMixedCharSum χ w θ x‖) ∧
              charAvg r (fun χ ↦ ‖weightedMixedCharSum χ w θ x‖) ≤ c₂ * Real.sqrt x := by
  obtain ⟨x₀, c₁_sq, c₂_sq, hx₀2, hc₁_sq, hc₂_sq, hsq⟩ :=
    exists_charAvg_norm_weightedMixedCharSum_sq_bounds hw hsupp hpos
  refine ⟨x₀, hx₀2, ?_⟩
  intro θ C hθ_irr hC hθ
  obtain ⟨C₄, hC₄, h4⟩ :=
    exists_charAvg_norm_weightedMixedCharSum_pow_four_le hw hsupp hθ_irr hC hθ
  refine ⟨Real.sqrt (c₁_sq ^ 3 / C₄), Real.sqrt c₂_sq,
    Real.sqrt_pos.mpr (by positivity), Real.sqrt_pos.mpr hc₂_sq, ?_⟩
  intro r hr x hx₀ hxr
  have hx1 : 1 ≤ x := by linarith
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  have havg_nn : 0 ≤ charAvg r (fun χ ↦ ‖weightedMixedCharSum χ w θ x‖) :=
    charAvg_nonneg hr.two_le fun _ ↦ norm_nonneg _
  obtain ⟨hsq_lo, hsq_hi⟩ := hsq hr θ hx₀ hxr
  constructor
  · have hholder := charAvg_sq_pow_three_le_mul_pow_four hr
      (f := fun χ ↦ ‖weightedMixedCharSum χ w θ x‖) (fun _ ↦ norm_nonneg _)
    have h4bd := h4 hr hx1 hxr
    have hcub : (c₁_sq * x) ^ 3 ≤
        (charAvg r (fun χ ↦ ‖weightedMixedCharSum χ w θ x‖)) ^ 2 * (C₄ * x ^ 2) :=
      (pow_le_pow_left₀ (by positivity) hsq_lo 3).trans
        (hholder.trans (mul_le_mul_of_nonneg_left h4bd (sq_nonneg _)))
    have hid : (c₁_sq * x) ^ 3 = (c₁_sq ^ 3 / C₄ * x) * (C₄ * x ^ 2) := by
      field_simp [hC₄.ne']
    rw [hid] at hcub
    have hsq_lb := le_of_mul_le_mul_right hcub (by positivity : 0 < C₄ * x ^ 2)
    calc Real.sqrt (c₁_sq ^ 3 / C₄) * Real.sqrt x
        = Real.sqrt (c₁_sq ^ 3 / C₄ * x) := (Real.sqrt_mul (by positivity) x).symm
      _ ≤ Real.sqrt ((charAvg r (fun χ ↦ ‖weightedMixedCharSum χ w θ x‖)) ^ 2) :=
          Real.sqrt_le_sqrt hsq_lb
      _ = charAvg r (fun χ ↦ ‖weightedMixedCharSum χ w θ x‖) := Real.sqrt_sq havg_nn
  · have hcs := (charAvg_sq_le hr (fun χ ↦ ‖weightedMixedCharSum χ w θ x‖)).trans hsq_hi
    calc charAvg r (fun χ ↦ ‖weightedMixedCharSum χ w θ x‖)
        = Real.sqrt ((charAvg r (fun χ ↦ ‖weightedMixedCharSum χ w θ x‖)) ^ 2) :=
          (Real.sqrt_sq havg_nn).symm
      _ ≤ Real.sqrt (c₂_sq * x) := Real.sqrt_le_sqrt hcs
      _ = Real.sqrt c₂_sq * Real.sqrt x := Real.sqrt_mul hc₂_sq.le x

/-- **Joint intended-domain non-vacuity of Theorem 1.1**: specializes Theorem 1.1 to the
quadratic irrational $\theta = \sqrt{2}$ and the smooth unit-interval bump weight
`smoothUnitBump`, and verifies existence of arbitrarily large primes $r \ge x_0$ so that the
regime $x_0 \le x \le r$ is non-empty. -/
theorem exists_charAvg_norm_weightedMixedCharSum_bounds_sqrt_two_smoothUnitBump :
    ∃ x₀ c₁ c₂ : ℝ, 2 ≤ x₀ ∧ 0 < c₁ ∧ 0 < c₂ ∧
      (∃ r : ℕ, r.Prime ∧ x₀ ≤ (r : ℝ)) ∧
      ∀ {r : ℕ}, r.Prime → ∀ {x : ℝ}, x₀ ≤ x → x ≤ (r : ℝ) →
        c₁ * Real.sqrt x ≤
            charAvg r (fun χ ↦ ‖weightedMixedCharSum χ smoothUnitBump (Real.sqrt 2) x‖) ∧
          charAvg r (fun χ ↦ ‖weightedMixedCharSum χ smoothUnitBump (Real.sqrt 2) x‖) ≤
            c₂ * Real.sqrt x := by
  obtain ⟨x₀, hx₀, hmain⟩ := exists_charAvg_norm_weightedMixedCharSum_bounds
    contDiff_smoothUnitBump tsupport_smoothUnitBump_subset intervalIntegral_smoothUnitBump_sq_pos
  obtain ⟨hirr, C, hC, hθ⟩ := irrational_and_exists_exp_le_distInt_sqrt_two
  obtain ⟨c₁, c₂, hc₁, hc₂, hbd⟩ := hmain hirr hC hθ
  obtain ⟨r, hr_ge, hr_prime⟩ := Nat.exists_infinite_primes ⌈x₀⌉₊
  have hx₀r : x₀ ≤ (r : ℝ) := (Nat.le_ceil x₀).trans (by exact_mod_cast hr_ge)
  exact ⟨x₀, c₁, c₂, hx₀, hc₁, hc₂, ⟨r, hr_prime, hx₀r⟩, hbd⟩

/-! ### 3. Section 1 Remark: periodicity, necessity of `x ≤ r`, and typo refutation -/

private lemma stdExp_natCast_mul_ne_one_of_irrational {r : ℕ} (hr : 1 ≤ r) {θ : ℝ}
    (hθ_irr : Irrational θ) :
    CircleMethod.stdExp ((r : ℝ) * θ) ≠ 1 := by
  intro heq
  have hnorm : ‖CircleMethod.stdExp ((r : ℝ) * θ) - 1‖ = 0 := by simp [heq]
  have hdist_le : 4 * Real.distInt ((r : ℝ) * θ) ≤ 0 :=
    (CircleMethod.four_mul_distInt_le_norm_stdExp_sub_one _).trans_eq hnorm
  have hdist0 : Real.distInt ((r : ℝ) * θ) = 0 :=
    le_antisymm (by linarith) (Real.distInt_nonneg _)
  obtain ⟨m, hm⟩ := Real.distInt_eq_zero_iff.mp hdist0
  have hr_ne : (r : ℝ) ≠ 0 := by positivity
  exact hθ_irr.ne_rational m r (by rw [Int.cast_natCast, eq_div_iff hr_ne, mul_comm]; exact hm)

private lemma geom_sum_mul_one_sub {z : ℂ} (m : ℕ) :
    (1 - z) * ∑ q ∈ Finset.range m, z ^ q = 1 - z ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
    ring

private lemma mixedCharSum_mul_nat {r : ℕ} (hr : 1 ≤ r) (χ : DirichletCharacter ℂ r) (θ : ℝ)
    (m : ℕ) :
    mixedCharSum χ θ ((m * r : ℕ) : ℝ) =
      (∑ q ∈ Finset.range m, CircleMethod.stdExp ((r : ℝ) * θ) ^ q) *
        mixedCharSum χ θ (r : ℝ) := by
  rw [mixedCharSum_def, mixedCharSum_def, Nat.floor_natCast, Nat.floor_natCast,
    Finset.sum_mul]
  have hswap :
      (∑ q ∈ Finset.range m,
        CircleMethod.stdExp ((r : ℝ) * θ) ^ q *
          ∑ n ∈ Finset.Icc 1 r, χ n * CircleMethod.stdExp ((n : ℝ) * θ)) =
      ∑ p ∈ Finset.range m ×ˢ Finset.Icc 1 r,
        χ p.2 * CircleMethod.stdExp ((p.1 * r + p.2 : ℕ) * θ) := by
    symm
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    push_cast
    rw [add_mul, CircleMethod.stdExp_add, mul_assoc, CircleMethod.stdExp_nat_mul]
    ring
  rw [hswap]
  symm
  refine Finset.sum_bij (fun p _ ↦ p.1 * r + p.2) ?_ ?_ ?_ ?_
  · intro p hp
    rcases Finset.mem_product.mp hp with ⟨hq, hj⟩
    rw [Finset.mem_range] at hq
    rw [Finset.mem_Icc] at hj ⊢
    refine ⟨by nlinarith, ?_⟩
    have hm : p.1 + 1 ≤ m := hq
    nlinarith
  · intro p₁ hp₁ p₂ hp₂ heq
    rcases Finset.mem_product.mp hp₁ with ⟨_, hj₁⟩
    rcases Finset.mem_product.mp hp₂ with ⟨_, hj₂⟩
    rw [Finset.mem_Icc] at hj₁ hj₂
    have hsub : p₁.1 * r + (p₁.2 - 1) = p₂.1 * r + (p₂.2 - 1) := by omega
    have h1lt : p₁.2 - 1 < r := by omega
    have h2lt : p₂.2 - 1 < r := by omega
    have hq_eq : p₁.1 = p₂.1 := by
      have hd1 := congrArg (· / r) hsub
      rw [mul_comm p₁.1 r, mul_comm p₂.1 r] at hd1
      rwa [Nat.mul_add_div hr, Nat.mul_add_div hr, Nat.div_eq_of_lt h1lt,
        Nat.div_eq_of_lt h2lt, add_zero, add_zero] at hd1
    have hj_eq : p₁.2 = p₂.2 := by
      have hm1 := congrArg (· % r) hsub
      rw [mul_comm p₁.1 r, mul_comm p₂.1 r, Nat.mul_add_mod, Nat.mul_add_mod,
        Nat.mod_eq_of_lt h1lt, Nat.mod_eq_of_lt h2lt] at hm1
      omega
    exact Prod.ext hq_eq hj_eq
  · intro n hn
    rw [Finset.mem_Icc] at hn
    refine ⟨((n - 1) / r, (n - 1) % r + 1), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
    · rw [Finset.mem_range]
      have hdiv_lt : n - 1 < m * r := by omega
      exact (Nat.div_lt_iff_lt_mul hr).mpr hdiv_lt
    · rw [Finset.mem_Icc]
      exact ⟨by omega, Nat.succ_le_of_lt (Nat.mod_lt _ hr)⟩
    · dsimp only
      have hdm := Nat.div_add_mod (n - 1) r
      rw [mul_comm r] at hdm
      omega
  · intro p _
    have hcast : ((p.1 * r + p.2 : ℕ) : ZMod r) = (p.2 : ZMod r) := by
      push_cast
      simp
    simp only [hcast]

/-- **Unweighted second moment at $x = r$**: for any prime $r$ and $\theta \in \mathbb{R}$,
$\mathbb{E}_{\chi \bmod r} |\sum_{1 \le n \le r} \chi(n) e(n\theta)|^2 = r - 1$. -/
theorem charAvg_norm_mixedCharSum_sq_eq {r : ℕ} (hr : r.Prime) (θ : ℝ) :
    charAvg r (fun χ ↦ ‖mixedCharSum χ θ r‖ ^ 2) = (r : ℝ) - 1 := by
  have h1 : (fun χ : DirichletCharacter ℂ r ↦ ‖mixedCharSum χ θ r‖ ^ 2) =
      fun χ ↦ ‖weightedMixedCharSum χ (fun _ ↦ 1) θ r‖ ^ 2 := by
    ext χ
    rw [weightedMixedCharSum_const_one]
  rw [h1, charAvg_norm_weightedMixedCharSum_sq hr _ θ le_rfl, Nat.floor_natCast,
    min_eq_right (Nat.sub_le r 1)]
  simp only [one_pow, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
  have hr1 : 1 ≤ r := hr.one_le
  rw [show r - 1 + 1 - 1 = r - 1 by omega, Nat.cast_sub hr1, Nat.cast_one]

/-- **Easy upper bound for the unweighted sum at $x = r$** (Section 1 Remark): for every prime $r$
and $\theta \in \mathbb{R}$, $\mathbb{E}_{\chi \bmod r} |\sum_{1 \le n \le r} \chi(n) e(n\theta)|
\le \sqrt{r}$. -/
theorem charAvg_norm_mixedCharSum_le_sqrt {r : ℕ} (hr : r.Prime) (θ : ℝ) :
    charAvg r (fun χ ↦ ‖mixedCharSum χ θ r‖) ≤ Real.sqrt r := by
  have hnn : 0 ≤ charAvg r (fun χ ↦ ‖mixedCharSum χ θ r‖) :=
    charAvg_nonneg hr.two_le fun _ ↦ norm_nonneg _
  have hcs : charAvg r (fun χ ↦ ‖mixedCharSum χ θ r‖) ^ 2 ≤ (r : ℝ) := by
    refine (charAvg_sq_le hr _).trans ?_
    rw [charAvg_norm_mixedCharSum_sq_eq hr θ]
    linarith
  calc charAvg r (fun χ ↦ ‖mixedCharSum χ θ r‖)
      = Real.sqrt (charAvg r (fun χ ↦ ‖mixedCharSum χ θ r‖) ^ 2) := (Real.sqrt_sq hnn).symm
    _ ≤ Real.sqrt r := Real.sqrt_le_sqrt hcs

/-- **Repaired periodicity identity in the Section 1 Remark (`main.tex:228`)**: for any prime $r$,
irrational $\theta$, and $x = m r$ ($m \in \mathbb{N}$),
$\mathbb{E}_{\chi \bmod r} |\sum_{1 \le n \le mr} \chi(n) e(n\theta)| =
\frac{|1 - e(mr\theta)|}{|1 - e(r\theta)|}
\mathbb{E}_{\chi \bmod r} |\sum_{1 \le n \le r} \chi(n) e(n\theta)|$. -/
theorem charAvg_norm_mixedCharSum_mul_nat {r : ℕ} (hr : r.Prime) {θ : ℝ} (hθ_irr : Irrational θ)
    (m : ℕ) :
    charAvg r (fun χ ↦ ‖mixedCharSum χ θ ((m * r : ℕ) : ℝ)‖) =
      (‖1 - CircleMethod.stdExp (((m * r : ℕ) : ℝ) * θ)‖ /
        ‖1 - CircleMethod.stdExp ((r : ℝ) * θ)‖) *
        charAvg r (fun χ ↦ ‖mixedCharSum χ θ r‖) := by
  let z : ℂ := CircleMethod.stdExp ((r : ℝ) * θ)
  have hz_ne : z ≠ 1 := stdExp_natCast_mul_ne_one_of_irrational hr.one_le hθ_irr
  have h1z_ne : 1 - z ≠ 0 := sub_ne_zero.mpr hz_ne.symm
  have hgeom : (∑ q ∈ Finset.range m, z ^ q) = (1 - z ^ m) / (1 - z) :=
    eq_div_of_mul_eq h1z_ne (by rw [mul_comm]; exact geom_sum_mul_one_sub m)
  have hz_pow : z ^ m = CircleMethod.stdExp (((m * r : ℕ) : ℝ) * θ) := by
    dsimp only [z]
    rw [← CircleMethod.stdExp_nat_mul]
    congr 1
    push_cast
    ring
  have hcoeff : ‖∑ q ∈ Finset.range m, z ^ q‖ =
      ‖1 - CircleMethod.stdExp (((m * r : ℕ) : ℝ) * θ)‖ /
        ‖1 - CircleMethod.stdExp ((r : ℝ) * θ)‖ := by
    rw [hgeom, hz_pow, norm_div]
  have hpt : (fun χ : DirichletCharacter ℂ r ↦ ‖mixedCharSum χ θ ((m * r : ℕ) : ℝ)‖) =
      fun χ ↦ (‖1 - CircleMethod.stdExp (((m * r : ℕ) : ℝ) * θ)‖ /
        ‖1 - CircleMethod.stdExp ((r : ℝ) * θ)‖) * ‖mixedCharSum χ θ r‖ := by
    ext χ
    rw [mixedCharSum_mul_nat hr.one_le χ θ m, norm_mul, hcoeff]
  rw [hpt, charAvg_mul_left]

/-- **Periodicity upper bound for $x = m r$** (Section 1 Remark): for any prime $r$, irrational
$\theta$, and $m \in \mathbb{N}$,
$\mathbb{E}_{\chi \bmod r} |\sum_{1 \le n \le mr} \chi(n) e(n\theta)| \le
\frac{2}{|1 - e(r\theta)|} \sqrt{r}$. -/
theorem charAvg_norm_mixedCharSum_mul_nat_le {r : ℕ} (hr : r.Prime) {θ : ℝ} (hθ_irr : Irrational θ)
    (m : ℕ) :
    charAvg r (fun χ ↦ ‖mixedCharSum χ θ ((m * r : ℕ) : ℝ)‖) ≤
      (2 / ‖1 - CircleMethod.stdExp ((r : ℝ) * θ)‖) * Real.sqrt r := by
  rw [charAvg_norm_mixedCharSum_mul_nat hr hθ_irr m]
  have hnum : ‖1 - CircleMethod.stdExp (((m * r : ℕ) : ℝ) * θ)‖ ≤ 2 := by
    calc ‖1 - CircleMethod.stdExp (((m * r : ℕ) : ℝ) * θ)‖
        ≤ ‖(1 : ℂ)‖ + ‖CircleMethod.stdExp (((m * r : ℕ) : ℝ) * θ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_one, CircleMethod.norm_stdExp]; norm_num
  have havg_nn : 0 ≤ charAvg r (fun χ ↦ ‖mixedCharSum χ θ r‖) :=
    charAvg_nonneg hr.two_le fun _ ↦ norm_nonneg _
  have hden_pos : 0 < ‖1 - CircleMethod.stdExp ((r : ℝ) * θ)‖ :=
    norm_pos_iff.mpr
      (sub_ne_zero.mpr (stdExp_natCast_mul_ne_one_of_irrational hr.one_le hθ_irr).symm)
  exact mul_le_mul (div_le_div_of_nonneg_right hnum hden_pos.le)
    (charAvg_norm_mixedCharSum_le_sqrt hr θ) havg_nn (by positivity)

/-- **Counterexample to the literal Section 1 Remark display (`main.tex:228`)**: with the
printed numerator $|1 - e((x - r)\theta)|$ instead of $|1 - e(x\theta)|$, the identity fails at
$\theta = \sqrt{2}$ (which satisfies `\eqref{1.4}`), prime $r = 3$, and $x = 2r = 6 > r$. -/
theorem remark_periodicity_literal_counterexample :
    ∃ θ C : ℝ, Irrational θ ∧ 0 < C ∧
      (∀ q : ℕ, 1 ≤ q → C * Real.exp (-(q : ℝ) ^ ((1 : ℝ) / 4)) ≤
        Real.distInt ((q : ℝ) * θ)) ∧
      ∃ r m : ℕ, r.Prime ∧ 2 ≤ m ∧
        charAvg r (fun χ ↦ ‖mixedCharSum χ θ ((m * r : ℕ) : ℝ)‖) ≠
          (‖1 - CircleMethod.stdExp ((((m * r : ℕ) : ℝ) - r) * θ)‖ /
            ‖1 - CircleMethod.stdExp ((r : ℝ) * θ)‖) *
            charAvg r (fun χ ↦ ‖mixedCharSum χ θ r‖) := by
  obtain ⟨hirr, C, hC, hθ⟩ := irrational_and_exists_exp_le_distInt_sqrt_two
  refine ⟨Real.sqrt 2, C, hirr, hC, hθ, 3, 2, by decide, le_rfl, ?_⟩
  rw [charAvg_norm_mixedCharSum_mul_nat (by decide) hirr 2]
  set z : ℂ := CircleMethod.stdExp ((3 : ℝ) * Real.sqrt 2)
  have hz_ne : z ≠ 1 := stdExp_natCast_mul_ne_one_of_irrational (by decide) hirr
  have h1z_ne : 1 - z ≠ 0 := sub_ne_zero.mpr hz_ne.symm
  have hnorm1z_pos : 0 < ‖1 - z‖ := norm_pos_iff.mpr h1z_ne
  have havg_pos : 0 < charAvg 3 (fun χ ↦ ‖mixedCharSum χ (Real.sqrt 2) 3‖) := by
    by_contra hle
    push Not at hle
    have hnn : 0 ≤ charAvg 3 (fun χ ↦ ‖mixedCharSum χ (Real.sqrt 2) 3‖) :=
      charAvg_nonneg (by decide) fun _ ↦ norm_nonneg _
    have h0 : charAvg 3 (fun χ ↦ ‖mixedCharSum χ (Real.sqrt 2) 3‖) = 0 := le_antisymm hle hnn
    rw [charAvg_def] at h0
    have hsum0 : ∑ χ : DirichletCharacter ℂ 3, ‖mixedCharSum χ (Real.sqrt 2) 3‖ = 0 := by
      rcases mul_eq_zero.mp h0 with hinv | hsum
      · norm_num at hinv
      · exact hsum
    have hall : ∀ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ 3)),
        ‖mixedCharSum χ (Real.sqrt 2) 3‖ = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun χ _ ↦ norm_nonneg _).mp hsum0
    have hsq0 : charAvg 3 (fun χ ↦ ‖mixedCharSum χ (Real.sqrt 2) 3‖ ^ 2) = 0 := by
      rw [charAvg_def]
      have hs2 : ∑ χ : DirichletCharacter ℂ 3, ‖mixedCharSum χ (Real.sqrt 2) 3‖ ^ 2 = 0 :=
        Finset.sum_eq_zero fun χ hχ ↦ by simp [hall χ hχ]
      rw [hs2, mul_zero]
    have hsq2 := charAvg_norm_mixedCharSum_sq_eq (r := 3) (by decide) (Real.sqrt 2)
    rw [Nat.cast_ofNat] at hsq2
    linarith
  intro heq
  have hlhs_num :
      CircleMethod.stdExp (((2 * 3 : ℕ) : ℝ) * Real.sqrt 2) = z ^ 2 := by
    dsimp only [z]
    rw [← CircleMethod.stdExp_nat_mul]
    congr 1
    push_cast
    ring
  have hrhs_num :
      (((2 * 3 : ℕ) : ℝ) - (3 : ℕ)) * Real.sqrt 2 = (3 : ℝ) * Real.sqrt 2 := by
    norm_num
  rw [hlhs_num, hrhs_num] at heq
  have heq_coeff : ‖1 - z ^ 2‖ / ‖1 - z‖ = ‖1 - z‖ / ‖1 - z‖ :=
    mul_right_cancel₀ havg_pos.ne' heq
  rw [div_self hnorm1z_pos.ne'] at heq_coeff
  have h1z2 : 1 - z ^ 2 = (1 - z) * (1 + z) := by ring
  rw [h1z2, norm_mul, mul_div_cancel_left₀ _ hnorm1z_pos.ne'] at heq_coeff
  have hz_norm : ‖z‖ = 1 := CircleMethod.norm_stdExp _
  have hz_mul_star : z * star z = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz_norm, one_pow,
      Complex.ofReal_one]
  have h1z_mul_star : (1 + z) * star (1 + z) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, heq_coeff, one_pow,
      Complex.ofReal_one]
  have hsum_star : z + star z = -1 := by
    have hpow : (1 + z) * star (1 + z) = 1 + z + star z + z * star z := by
      rw [star_add, star_one]; ring
    rw [hpow, hz_mul_star] at h1z_mul_star
    have : 2 + (z + star z) = 1 := by linear_combination h1z_mul_star
    linear_combination this
  have hquad : z ^ 2 + z + 1 = 0 := by
    have hmul := congrArg (z * ·) hsum_star
    rw [mul_add, hz_mul_star, mul_neg_one] at hmul
    linear_combination hmul
  have hcube : z ^ 3 = 1 := by
    have : z ^ 3 - 1 = (z - 1) * (z ^ 2 + z + 1) := by ring
    rw [hquad, mul_zero] at this
    exact sub_eq_zero.mp this
  have hstd9 : CircleMethod.stdExp ((9 : ℕ) * Real.sqrt 2) = 1 := by
    calc CircleMethod.stdExp ((9 : ℕ) * Real.sqrt 2)
        = CircleMethod.stdExp ((3 : ℕ) * ((3 : ℝ) * Real.sqrt 2)) := by
          congr 1; push_cast; ring
      _ = z ^ 3 := CircleMethod.stdExp_nat_mul 3 _
      _ = 1 := hcube
  exact stdExp_natCast_mul_ne_one_of_irrational (by decide : 1 ≤ 9) hirr hstd9

/-- **Triangle inequality for prime pairs (`main.tex:239-243`)**: for irrational $\theta$, integer
$c \ge 1$, and any $p \in \mathbb{N}$, at least one of $r \in \{p, p + c\}$ satisfies
$|1 - e(r\theta)| \ge \frac{1}{2}|1 - e(c\theta)| > 0$. -/
theorem exists_prime_mem_pair_le_norm_one_sub_stdExp
    {θ : ℝ} (hθ_irr : Irrational θ) {c : ℕ} (hc : 1 ≤ c) :
    0 < ‖1 - CircleMethod.stdExp ((c : ℝ) * θ)‖ / 2 ∧
      ∀ p : ℕ, ∃ r : ℕ, (r = p ∨ r = p + c) ∧
        ‖1 - CircleMethod.stdExp ((c : ℝ) * θ)‖ / 2 ≤
          ‖1 - CircleMethod.stdExp ((r : ℝ) * θ)‖ := by
  have hc_pos : 0 < ‖1 - CircleMethod.stdExp ((c : ℝ) * θ)‖ / 2 :=
    half_pos (norm_pos_iff.mpr
      (sub_ne_zero.mpr (stdExp_natCast_mul_ne_one_of_irrational hc hθ_irr).symm))
  refine ⟨hc_pos, fun p ↦ ?_⟩
  have hdiff :
      CircleMethod.stdExp ((p : ℝ) * θ) - CircleMethod.stdExp (((p + c : ℕ) : ℝ) * θ) =
        CircleMethod.stdExp ((p : ℝ) * θ) * (1 - CircleMethod.stdExp ((c : ℝ) * θ)) := by
    rw [Nat.cast_add, add_mul, CircleMethod.stdExp_add]
    ring
  have htri :
      ‖1 - CircleMethod.stdExp ((c : ℝ) * θ)‖ ≤
        ‖1 - CircleMethod.stdExp ((p : ℝ) * θ)‖ +
          ‖1 - CircleMethod.stdExp (((p + c : ℕ) : ℝ) * θ)‖ := by
    have hnorm_eq :
        ‖CircleMethod.stdExp ((p : ℝ) * θ) -
            CircleMethod.stdExp (((p + c : ℕ) : ℝ) * θ)‖ =
          ‖1 - CircleMethod.stdExp ((c : ℝ) * θ)‖ := by
      rw [hdiff, norm_mul, CircleMethod.norm_stdExp, one_mul]
    have hsplit :
        CircleMethod.stdExp ((p : ℝ) * θ) - CircleMethod.stdExp (((p + c : ℕ) : ℝ) * θ) =
          (1 - CircleMethod.stdExp (((p + c : ℕ) : ℝ) * θ)) -
            (1 - CircleMethod.stdExp ((p : ℝ) * θ)) := by ring
    rw [← hnorm_eq, hsplit]
    exact (norm_sub_le _ _).trans_eq (add_comm _ _)
  rcases le_total ‖1 - CircleMethod.stdExp ((p : ℝ) * θ)‖
      ‖1 - CircleMethod.stdExp (((p + c : ℕ) : ℝ) * θ)‖ with hle | hge
  · exact ⟨p + c, Or.inr rfl, by linarith⟩
  · exact ⟨p, Or.inl rfl, by linarith⟩

/-- **Necessity of $x \le r$ via bounded prime gaps (`main.tex:233-245`)**: if $c \ge 2$ satisfies
that $p + c$ is prime for infinitely many primes $p$, then for any irrational $\theta$ there exists
$C_{\mathrm{rem}} > 0$ and arbitrarily large primes $r$ such that
$\mathbb{E}_{\chi \bmod r} |\sum_{1 \le n \le mr} \chi(n) e(n\theta)| \le
C_{\mathrm{rem}} \sqrt{r}$ for every $m \in \mathbb{N}$ (showing failure of $\asymp \sqrt{x}$
when $x / r = m \to \infty$). -/
theorem remark_exists_infinitely_many_primes_unweighted_mul_le
    {θ : ℝ} (hθ_irr : Irrational θ) {c : ℕ} (hc : 2 ≤ c)
    (hinf : ∀ N : ℕ, ∃ p : ℕ, N ≤ p ∧ p.Prime ∧ (p + c).Prime) :
    ∃ C_rem : ℝ, 0 < C_rem ∧ ∀ N : ℕ, ∃ r : ℕ, N ≤ r ∧ r.Prime ∧
      ∀ m : ℕ, charAvg r (fun χ ↦ ‖mixedCharSum χ θ ((m * r : ℕ) : ℝ)‖) ≤
        C_rem * Real.sqrt r := by
  obtain ⟨hδ_pos, hpair⟩ :=
    exists_prime_mem_pair_le_norm_one_sub_stdExp hθ_irr (Nat.one_le_of_lt hc)
  set δ : ℝ := ‖1 - CircleMethod.stdExp ((c : ℝ) * θ)‖ / 2
  refine ⟨2 / δ, by positivity, fun N ↦ ?_⟩
  obtain ⟨p, hpN, hp_prime, hpc_prime⟩ := hinf N
  obtain ⟨r, hr_mem, hδ_le⟩ := hpair p
  have hrN : N ≤ r := by rcases hr_mem with rfl | rfl <;> omega
  have hr_prime : r.Prime := by rcases hr_mem with rfl | rfl <;> assumption
  refine ⟨r, hrN, hr_prime, fun m ↦ ?_⟩
  refine (charAvg_norm_mixedCharSum_mul_nat_le hr_prime hθ_irr m).trans ?_
  have hdiv_le : 2 / ‖1 - CircleMethod.stdExp ((r : ℝ) * θ)‖ ≤ 2 / δ :=
    div_le_div_of_nonneg_left (by norm_num) hδ_pos hδ_le
  exact mul_le_mul_of_nonneg_right hdiv_le (Real.sqrt_nonneg _)

end Papers.arxiv_2411_14181
