module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Rongrong Xu, Yuankui Ma, Taekyun Kim, Dae San Kim, and Salah Boulaaras,
"Probabilistic Central Bell Polynomials", arXiv:2403.00468 (v1),
https://arxiv.org/abs/2403.00468. Original paper copyright (c) 2024 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Papers.arxiv_2403_00468.ExplicitFormulas

import PaperLib.Combinatorics.Enumerative.StirlingGenerating
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Incomplete-Bell Bridges, Recurrences, Convolutions, and Higher Derivatives

This module establishes the incomplete-Bell representations, odd-moment recurrence, binomial
convolution, binomial-Bell expansion, power-shift incomplete-Bell identity, Stirling composition,
higher-order derivative formula, and even-index specialization (`Equation (41)` and
`Theorem 2.7`--`Theorem 2.14`) of Rongrong Xu, Yuankui Ma, Taekyun Kim, Dae San Kim, and
Salah Boulaaras, *Probabilistic Central Bell Polynomials* (`arXiv:2403.00468v1`,
`main.tex`).

## Main declarations

- `Papers.arxiv_2403_00468.probCentralFactorialSecond_eq_incompleteBellPoly`,
  `Papers.arxiv_2403_00468.probCentralFactorialSecond_eq_incompleteBellPoly_odd`,
  `Papers.arxiv_2403_00468.probCentralFactorialSecond_eq_incompleteBellPoly_cutoff`:
  incomplete-Bell representations of $T^Y(n, k)$ over the odd-moment sequence.
- `Papers.arxiv_2403_00468.probCentralBellPoly_eq_sum_incompleteBellPoly`,
  `Papers.arxiv_2403_00468.probCentralBellPoly_eq_completeBellPoly`: incomplete-Bell and
  complete-Bell representations of $B_n^{(c, Y)}(x)$.
- `Papers.arxiv_2403_00468.probCentralBellPoly_succ`: odd-moment binomial recurrence for
  $B_{n + 1}^{(c, Y)}(x)$.
- `Papers.arxiv_2403_00468.probCentralBellPoly_add`: binomial convolution formula for
  $B_n^{(c, Y)}(x + y)$.
- `Papers.arxiv_2403_00468.probCentralBellPoly_eq_sum_choose_incompleteBellPoly`: expansion of
  $B_n^{(c, Y)}(x)$ in terms of `Ring.choose x k` and `incompleteBellPoly` at
  `probCentralBellNumber`.
- `Papers.arxiv_2403_00468.sum_choose_mul_pow_probCentralFactorialSecond_eq_incompleteBellPoly`:
  identity between $\sum_{j=0}^{n-k} \binom{n}{k} k^j x^j T^Y(n - k, j)$ and
  $B_{n, k}(B_0^{(c, Y)}(x), 2 B_1^{(c, Y)}(x), \dots)$.
- `Papers.arxiv_2403_00468.incompleteBellPoly_probCentralBellPoly_eq_sum_stirlingSecond`:
  Stirling expansion of $B_{n, k}(B_1^{(c, Y)}(x), B_2^{(c, Y)}(x), \dots)$.
- `Papers.arxiv_2403_00468.eval_iterate_derivative_probCentralBellPolynomial`,
  `Papers.arxiv_2403_00468.iteratedDeriv_probCentralBellPoly`: $k$-th derivative formulas for
  $B_n^{(c, Y)}(x)$.
- `Papers.arxiv_2403_00468.probCentralFactorialSecond_two_mul`,
  `Papers.arxiv_2403_00468.probCentralFactorialSecond_two_mul_odd`: even-index incomplete-Bell
  representations of $T^Y(2n, 2k)$.

## Source correspondence

Source file: `main.tex` (`arXiv:2403.00468v1`):

- Theorem `2.7` (`main.tex:296-301`): `probCentralBellPoly_eq_sum_incompleteBellPoly`,
  `probCentralBellPoly_eq_completeBellPoly`.
- Theorem `2.8` (`main.tex:310-315`): `probCentralBellPoly_succ`.
- Theorem `2.9` (`main.tex:324-329`): `probCentralBellPoly_add`.
- Theorem `2.10` (`main.tex:338-343`): `probCentralBellPoly_eq_sum_choose_incompleteBellPoly`.
- Theorem `2.11` (`main.tex:361-366`):
  `sum_choose_mul_pow_probCentralFactorialSecond_eq_incompleteBellPoly`.
- Theorem `2.12` (`main.tex:374-379`):
  `incompleteBellPoly_probCentralBellPoly_eq_sum_stirlingSecond`.
- Theorem `2.13` (`main.tex:386-391`): `eval_iterate_derivative_probCentralBellPolynomial`,
  `iteratedDeriv_probCentralBellPoly`.
- Equation `(41)` and Theorem `2.14` (`main.tex:400-415`):
  `probCentralFactorialSecond_eq_incompleteBellPoly`,
  `probCentralFactorialSecond_eq_incompleteBellPoly_odd`,
  `probCentralFactorialSecond_eq_incompleteBellPoly_cutoff`,
  `probCentralFactorialSecond_two_mul`, `probCentralFactorialSecond_two_mul_odd`.
-/

public section

namespace Papers.arxiv_2403_00468

open Finset MeasureTheory ProbabilityTheory
open scoped Polynomial PowerSeries

section BellIdentities

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma odd_parity_weight (m : ℕ) (hm : 1 ≤ m) :
    (1 / 2 : ℝ) ^ m * (1 - (-1 : ℝ) ^ m) =
      if Even m then 0 else (1 / 2 : ℝ) ^ (m - 1) := by
  by_cases hev : Even m
  · obtain ⟨r, rfl⟩ := hev
    have hev2 : Even (r + r) := ⟨r, rfl⟩
    have h1 : (-1 : ℝ) ^ (r + r) = 1 := by
      rw [← two_mul, pow_mul]
      norm_num
    simp [hev2, h1]
  · have hodd : Odd m := Nat.not_even_iff_odd.mp hev
    obtain ⟨r, rfl⟩ := hodd
    have hnot : ¬ Even (2 * r + 1) := Nat.not_even_iff_odd.mpr ⟨r, rfl⟩
    simp only [hnot, ↓reduceIte, Nat.add_sub_cancel]
    rw [pow_succ (1 / 2 : ℝ) (2 * r), pow_succ (-1 : ℝ) (2 * r), pow_mul (-1 : ℝ) 2 r]
    norm_num
    ring

/-- Incomplete-Bell representation of `probCentralFactorialSecond`:
$$T^Y(n, k) = B_{n, k}\!\left(m \mapsto \frac{1 - (-1)^m}{2^m} E[Y^m]\right).$$ -/
theorem probCentralFactorialSecond_eq_incompleteBellPoly (Y : Ω → ℝ) (μ : Measure Ω) (n k : ℕ) :
    probCentralFactorialSecond Y μ n k =
      Combinatorics.incompleteBellPoly n k
        (fun m ↦ (1 / 2 : ℝ) ^ m * (1 - (-1 : ℝ) ^ m) * moment Y m μ) := by
  rw [probCentralFactorialSecond_def, rescale_half_sub_neg_half_mgfSeries]
  have hc := PowerSeries.coeff_inv_factorial_smul_expGenSeries_pow n k
    (fun m ↦ (1 / 2 : ℝ) ^ m * (1 - (-1 : ℝ) ^ m) * moment Y m μ)
  rw [eq_ratCast, Rat.cast_inv, Rat.cast_natCast, eq_ratCast, Rat.cast_inv, Rat.cast_natCast] at hc
  rw [hc, ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), one_mul]

/-- Parity-explicit incomplete-Bell representation of `probCentralFactorialSecond` displaying the
alternating zeros at even indices:
$$T^Y(n, k) = B_{n, k}\!\left(E[Y], 0, \frac{1}{2^2} E[Y^3], 0, \dots\right).$$ -/
theorem probCentralFactorialSecond_eq_incompleteBellPoly_odd (Y : Ω → ℝ) (μ : Measure Ω)
    (n k : ℕ) :
    probCentralFactorialSecond Y μ n k =
      Combinatorics.incompleteBellPoly n k
        (fun m ↦ if Even m then 0 else (1 / 2 : ℝ) ^ (m - 1) * moment Y m μ) := by
  rw [probCentralFactorialSecond_eq_incompleteBellPoly]
  refine Combinatorics.incompleteBellPoly_congr fun m hm1 _ ↦ ?_
  rw [odd_parity_weight m hm1]
  split_ifs <;> ring

/-- Incomplete-Bell sum representation of `probCentralBellPoly`:
$$B_n^{(c, Y)}(x) = \sum_{k=0}^{n} B_{n, k}\!\left(m \mapsto
\frac{x (1 - (-1)^m)}{2^m} E[Y^m]\right).$$ -/
theorem probCentralBellPoly_eq_sum_incompleteBellPoly (Y : Ω → ℝ) (μ : Measure Ω)
    (n : ℕ) (x : ℝ) :
    probCentralBellPoly Y μ n x =
      ∑ k ∈ Finset.range (n + 1),
        Combinatorics.incompleteBellPoly n k
          (fun m ↦ x * (1 / 2 : ℝ) ^ m * (1 - (-1 : ℝ) ^ m) * moment Y m μ) := by
  rw [probCentralBellPoly_def]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [probCentralFactorialSecond_eq_incompleteBellPoly, mul_comm _ (x ^ k),
    ← Combinatorics.incompleteBellPoly_smul]
  exact Combinatorics.incompleteBellPoly_congr fun m _ _ ↦ by ring

/-- Complete-Bell representation of `probCentralBellPoly`:
$$B_n^{(c, Y)}(x) = B_n\!\left(m \mapsto \frac{x (1 - (-1)^m)}{2^m} E[Y^m]\right).$$ -/
theorem probCentralBellPoly_eq_completeBellPoly (Y : Ω → ℝ) (μ : Measure Ω) (n : ℕ) (x : ℝ) :
    probCentralBellPoly Y μ n x =
      Combinatorics.completeBellPoly n
        (fun m ↦ x * (1 / 2 : ℝ) ^ m * (1 - (-1 : ℝ) ^ m) * moment Y m μ) := by
  rw [Combinatorics.completeBellPoly_def, probCentralBellPoly_eq_sum_incompleteBellPoly]

/-- Odd-moment binomial recurrence for `probCentralBellPoly`:
$$B_{n + 1}^{(c, Y)}(x) = x \sum_{l = 0}^{\lfloor n / 2 \rfloor} \binom{n}{2l}
\left(\frac{1}{2}\right)^{2l} E[Y^{2l + 1}]\, B_{n - 2l}^{(c, Y)}(x).$$ -/
theorem probCentralBellPoly_succ (Y : Ω → ℝ) (μ : Measure Ω) (n : ℕ) (x : ℝ) :
    probCentralBellPoly Y μ (n + 1) x =
      x * ∑ l ∈ Finset.range (n / 2 + 1),
        (n.choose (2 * l) : ℝ) * (1 / 2 : ℝ) ^ (2 * l) * moment Y (2 * l + 1) μ *
          probCentralBellPoly Y μ (n - 2 * l) x := by
  let a : ℕ → ℝ := fun m ↦ x * (1 / 2 : ℝ) ^ m * (1 - (-1 : ℝ) ^ m) * moment Y m μ
  rw [probCentralBellPoly_eq_completeBellPoly Y μ (n + 1) x,
    Combinatorics.completeBellPoly_succ_eq_sum_choose n a]
  have hterm : ∑ j ∈ range (n + 1), (n.choose j : ℝ) * a (j + 1) *
        Combinatorics.completeBellPoly (n - j) a =
      ∑ j ∈ (range (n + 1)).filter Even, (n.choose j : ℝ) * a (j + 1) *
        probCentralBellPoly Y μ (n - j) x := by
    rw [sum_filter]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [← probCentralBellPoly_eq_completeBellPoly Y μ (n - j) x]
    split_ifs with hev
    · rfl
    · obtain ⟨l, rfl⟩ := Nat.not_even_iff_odd.mp hev
      have ha0 : a (2 * l + 1 + 1) = 0 := by
        dsimp [a]
        rw [show 2 * l + 1 + 1 = 2 * (l + 1) by omega, pow_mul (-1 : ℝ) 2 (l + 1)]
        norm_num
      rw [ha0, mul_zero, zero_mul]
  rw [hterm, mul_sum]
  symm
  refine sum_bij (fun l _ ↦ 2 * l) ?_ ?_ ?_ ?_
  · intro l hl
    have hln : l ≤ n / 2 := Nat.lt_succ_iff.mp (mem_range.mp hl)
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), ⟨l, by ring⟩⟩
  · intro l₁ _ l₂ _ heq
    omega
  · intro j hj
    obtain ⟨hj_lt, ⟨l, rfl⟩⟩ := mem_filter.mp hj
    have hln : l + l < n + 1 := mem_range.mp hj_lt
    exact ⟨l, mem_range.mpr (by omega), by omega⟩
  · intro l _
    dsimp [a]
    rw [pow_succ (1 / 2 : ℝ) (2 * l), pow_succ (-1 : ℝ) (2 * l), pow_mul (-1 : ℝ) 2 l]
    norm_num
    ring

private lemma constantCoeff_centralDiff_mgfSeries (Y : Ω → ℝ) (μ : Measure Ω) :
    PowerSeries.constantCoeff
      (PowerSeries.rescale (1 / 2 : ℝ) (mgfSeries Y μ) -
        PowerSeries.rescale (-1 / 2 : ℝ) (mgfSeries Y μ)) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, map_sub,
    PowerSeries.coeff_rescale, PowerSeries.coeff_rescale]
  simp

/-- Binomial convolution formula for `probCentralBellPoly`:
$$B_n^{(c, Y)}(x + y) = \sum_{k=0}^{n} \binom{n}{k} B_k^{(c, Y)}(x)\, B_{n - k}^{(c, Y)}(y).$$ -/
theorem probCentralBellPoly_add (Y : Ω → ℝ) (μ : Measure Ω) (n : ℕ) (x y : ℝ) :
    probCentralBellPoly Y μ n (x + y) =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * probCentralBellPoly Y μ k x * probCentralBellPoly Y μ (n - k) y := by
  let d : ℝ⟦X⟧ := PowerSeries.rescale (1 / 2 : ℝ) (mgfSeries Y μ) -
    PowerSeries.rescale (-1 / 2 : ℝ) (mgfSeries Y μ)
  have hd0 : PowerSeries.constantCoeff d = 0 := constantCoeff_centralDiff_mgfSeries Y μ
  have hx0 : PowerSeries.constantCoeff (PowerSeries.C x * d) = 0 := by
    rw [map_mul, hd0, mul_zero]
  have hy0 : PowerSeries.constantCoeff (PowerSeries.C y * d) = 0 := by
    rw [map_mul, hd0, mul_zero]
  have hadd : PowerSeries.C (x + y) * d = PowerSeries.C x * d + PowerSeries.C y * d := by
    rw [map_add, add_mul]
  have hprod := subst_exp_add hx0 hy0
  rw [← hadd, subst_exp_probCentralBellPoly Y μ (x + y),
    subst_exp_probCentralBellPoly Y μ x, subst_exp_probCentralBellPoly Y μ y] at hprod
  have hc := congrArg (fun f ↦ (n.factorial : ℝ) * PowerSeries.coeff n f) hprod
  have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [PowerSeries.coeff_mk, ← mul_assoc, mul_inv_cancel₀ hnf, one_mul, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, mul_sum] at hc
  rw [hc]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  have hch : (n.choose k : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ) =
      (n.factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hnkf : ((n - k).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
  have hfac : (n.factorial : ℝ) * (k.factorial : ℝ)⁻¹ * ((n - k).factorial : ℝ)⁻¹ =
      (n.choose k : ℝ) := by
    field_simp [hkf, hnkf]
    linarith
  calc
    (n.factorial : ℝ) * (((k.factorial : ℝ)⁻¹ * probCentralBellPoly Y μ k x) *
        (((n - k).factorial : ℝ)⁻¹ * probCentralBellPoly Y μ (n - k) y))
      = ((n.factorial : ℝ) * (k.factorial : ℝ)⁻¹ * ((n - k).factorial : ℝ)⁻¹) *
          probCentralBellPoly Y μ k x * probCentralBellPoly Y μ (n - k) y := by ring
    _ = _ := by rw [hfac]

/-- Expansion of `probCentralBellPoly` in the falling-factorial binomial basis `Ring.choose x k`
with coefficients `incompleteBellPoly` evaluated at `probCentralBellNumber`:
$$B_n^{(c, Y)}(x) = \sum_{k=0}^{n} \binom{x}{k} k!\,
B_{n, k}\!\left(B_1^{(c, Y)}, B_2^{(c, Y)}, \dots\right).$$ -/
theorem probCentralBellPoly_eq_sum_choose_incompleteBellPoly (Y : Ω → ℝ) (μ : Measure Ω)
    (n : ℕ) (x : ℝ) :
    probCentralBellPoly Y μ n x =
      ∑ k ∈ Finset.range (n + 1),
        Ring.choose x k * (k.factorial : ℝ) *
          Combinatorics.incompleteBellPoly n k (fun m ↦ probCentralBellNumber Y μ m) := by
  let d : ℝ⟦X⟧ := PowerSeries.rescale (1 / 2 : ℝ) (mgfSeries Y μ) -
    PowerSeries.rescale (-1 / 2 : ℝ) (mgfSeries Y μ)
  have hd0 : PowerSeries.constantCoeff d = 0 := constantCoeff_centralDiff_mgfSeries Y μ
  have hd_sub : PowerSeries.HasSubst d := PowerSeries.HasSubst.of_constantCoeff_zero' hd0
  have hbin := congrArg (fun f : ℝ⟦X⟧ ↦ f.subst d)
    (PowerSeries.subst_binomialSeries_exp_sub_one x)
  have hrhs : (PowerSeries.rescale x (PowerSeries.exp ℝ)).subst d =
      PowerSeries.mk fun m ↦ (m.factorial : ℝ)⁻¹ * probCentralBellPoly Y μ m x := by
    have hcx_sub : PowerSeries.HasSubst (x • PowerSeries.X : ℝ⟦X⟧) :=
      PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
    rw [PowerSeries.rescale_eq_subst,
      PowerSeries.subst_comp_subst_apply hcx_sub hd_sub,
      PowerSeries.subst_smul hd_sub, PowerSeries.subst_X hd_sub, PowerSeries.smul_eq_C_mul,
      subst_exp_probCentralBellPoly Y μ x]
  have hexp_sub : (PowerSeries.exp ℝ - 1).subst d =
      PowerSeries.expGenSeries (fun m ↦ probCentralBellNumber Y μ m) := by
    rw [PowerSeries.subst_sub hd_sub, PowerSeries.subst_one, ← one_mul d,
      ← map_one (PowerSeries.C (R := ℝ)), subst_exp_probCentralBellPoly Y μ 1]
    ext m
    cases m with
    | zero =>
      simp [probCentralBellNumber_def]
    | succ m =>
      simp [probCentralBellNumber_def]
  rw [PowerSeries.subst_comp_subst_apply PowerSeries.HasSubst.exp_sub_one hd_sub,
    hexp_sub, hrhs] at hbin
  have hc := congrArg (fun f ↦ (n.factorial : ℝ) * PowerSeries.coeff n f) hbin.symm
  have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [PowerSeries.coeff_mk, ← mul_assoc, mul_inv_cancel₀ hnf, one_mul,
    PowerSeries.coeff_subst_eq_sum_range _ (PowerSeries.constantCoeff_expGenSeries _) n,
    mul_sum] at hc
  rw [hc]
  refine sum_congr rfl fun k _ ↦ ?_
  have hpow := PowerSeries.coeff_inv_factorial_smul_expGenSeries_pow n k
    (fun m ↦ probCentralBellNumber Y μ m)
  rw [PowerSeries.coeff_smul, smul_eq_mul, eq_ratCast, Rat.cast_inv, Rat.cast_natCast,
    eq_ratCast, Rat.cast_inv, Rat.cast_natCast] at hpow
  have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hpow' : PowerSeries.coeff n
      ((PowerSeries.expGenSeries (fun m ↦ probCentralBellNumber Y μ m)) ^ k) =
      (k.factorial : ℝ) *
        ((n.factorial : ℝ)⁻¹ *
          Combinatorics.incompleteBellPoly n k (fun m ↦ probCentralBellNumber Y μ m)) := by
    calc
      PowerSeries.coeff n ((PowerSeries.expGenSeries _) ^ k)
        = (k.factorial : ℝ) * ((k.factorial : ℝ)⁻¹ *
            PowerSeries.coeff n ((PowerSeries.expGenSeries _) ^ k)) := by
          rw [← mul_assoc, mul_inv_cancel₀ hkf, one_mul]
      _ = _ := by rw [hpow]
  rw [PowerSeries.binomialSeries_coeff, smul_eq_mul, smul_eq_mul, mul_one, hpow']
  field_simp [hnf]

private lemma subst_exp_pow_eq {R : Type*} [CommRing R] [Algebra ℚ R] {u : R⟦X⟧}
    (hu : PowerSeries.constantCoeff u = 0) (k : ℕ) :
    ((PowerSeries.exp R).subst u) ^ k =
      (PowerSeries.exp R).subst (PowerSeries.C (k : R) * u) := by
  induction k with
  | zero =>
    rw [pow_zero, Nat.cast_zero, map_zero, zero_mul]
    change (1 : R⟦X⟧) = (PowerSeries.exp R).subst (0 : R⟦X⟧)
    have h0 : PowerSeries.constantCoeff (0 : R⟦X⟧) = 0 := map_zero _
    ext m
    rw [PowerSeries.coeff_subst_eq_sum_range (PowerSeries.exp R) h0 m]
    cases m with
    | zero => simp
    | succ m =>
      symm
      rw [PowerSeries.coeff_one]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      refine Finset.sum_eq_zero (M := R) fun r _ ↦ ?_
      rw [smul_eq_mul]
      cases r with
      | zero =>
        simp only [pow_zero, PowerSeries.coeff_one, Nat.add_eq_zero_iff, one_ne_zero,
          and_false, ↓reduceIte, mul_zero]
      | succ r =>
        rw [zero_pow (Nat.succ_ne_zero r), map_zero, mul_zero]
  | succ k ih =>
    have hku : PowerSeries.constantCoeff (PowerSeries.C (k : R) * u) = 0 := by
      rw [map_mul, hu, mul_zero]
    rw [pow_succ, ih, ← subst_exp_add hku hu]
    congr 1
    rw [Nat.cast_succ, map_add, map_one, add_mul, one_mul]

/-- Shift-weighted incomplete-Bell identity for `probCentralFactorialSecond` and
`probCentralBellPoly`: for $k \le n$,
$$\sum_{j=0}^{n - k} \binom{n}{k} k^j x^j T^Y(n - k, j) =
B_{n, k}\!\left(B_0^{(c, Y)}(x), 2 B_1^{(c, Y)}(x), 3 B_2^{(c, Y)}(x), \dots\right).$$ -/
theorem sum_choose_mul_pow_probCentralFactorialSecond_eq_incompleteBellPoly (Y : Ω → ℝ)
    (μ : Measure Ω) {n k : ℕ} (hkn : k ≤ n) (x : ℝ) :
    ∑ j ∈ Finset.range (n - k + 1),
        (n.choose k : ℝ) * (k : ℝ) ^ j * x ^ j *
          probCentralFactorialSecond Y μ (n - k) j =
      Combinatorics.incompleteBellPoly n k
        (fun m ↦ (m : ℝ) * probCentralBellPoly Y μ (m - 1) x) := by
  let d : ℝ⟦X⟧ := PowerSeries.rescale (1 / 2 : ℝ) (mgfSeries Y μ) -
    PowerSeries.rescale (-1 / 2 : ℝ) (mgfSeries Y μ)
  have hd0 : PowerSeries.constantCoeff d = 0 := constantCoeff_centralDiff_mgfSeries Y μ
  have hcx0 : PowerSeries.constantCoeff (PowerSeries.C x * d) = 0 := by
    rw [map_mul, hd0, mul_zero]
  let g : ℝ⟦X⟧ := PowerSeries.X * (PowerSeries.exp ℝ).subst (PowerSeries.C x * d)
  have hg_exp : g =
      PowerSeries.expGenSeries (fun m ↦ (m : ℝ) * probCentralBellPoly Y μ (m - 1) x) := by
    dsimp [g]
    rw [subst_exp_probCentralBellPoly Y μ x]
    ext m
    cases m with
    | zero => simp
    | succ r =>
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, PowerSeries.coeff_expGenSeries_succ,
        Nat.add_sub_cancel, eq_ratCast, Rat.cast_inv, Rat.cast_natCast, Nat.factorial_succ]
      have hrf : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
      have hr1 : ((r : ℝ) + 1) ≠ 0 := by positivity
      push_cast
      field_simp [hrf, hr1]
  have hrhs : (n.factorial : ℝ) * PowerSeries.coeff n (((k.factorial : ℝ)⁻¹) • g ^ k) =
      Combinatorics.incompleteBellPoly n k
        (fun m ↦ (m : ℝ) * probCentralBellPoly Y μ (m - 1) x) := by
    rw [hg_exp]
    have hc := PowerSeries.coeff_inv_factorial_smul_expGenSeries_pow n k
      (fun m ↦ (m : ℝ) * probCentralBellPoly Y μ (m - 1) x)
    rw [eq_ratCast, Rat.cast_inv, Rat.cast_natCast, eq_ratCast, Rat.cast_inv, Rat.cast_natCast]
      at hc
    rw [hc, ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), one_mul]
  have hg_pow : g ^ k =
      PowerSeries.X ^ k *
        PowerSeries.mk (fun m ↦ (m.factorial : ℝ)⁻¹ * probCentralBellPoly Y μ m ((k : ℝ) * x)) := by
    dsimp [g]
    rw [mul_pow, subst_exp_pow_eq hcx0 k, ← mul_assoc, ← map_mul,
      subst_exp_probCentralBellPoly Y μ ((k : ℝ) * x)]
  rw [← hrhs, hg_pow, PowerSeries.coeff_smul, smul_eq_mul, PowerSeries.coeff_X_pow_mul']
  simp only [hkn, ↓reduceIte]
  rw [PowerSeries.coeff_mk, probCentralBellPoly_def Y μ (n - k) ((k : ℝ) * x)]
  have hch : (n.choose k : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ) =
      (n.factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hnkf : ((n - k).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
  have hfac : (n.factorial : ℝ) * (k.factorial : ℝ)⁻¹ * ((n - k).factorial : ℝ)⁻¹ =
      (n.choose k : ℝ) := by
    field_simp [hkf, hnkf]
    linarith
  calc
    ∑ j ∈ range (n - k + 1),
        (n.choose k : ℝ) * (k : ℝ) ^ j * x ^ j * probCentralFactorialSecond Y μ (n - k) j
      = (n.choose k : ℝ) *
          ∑ j ∈ range (n - k + 1),
            probCentralFactorialSecond Y μ (n - k) j * ((k : ℝ) * x) ^ j := by
        rw [mul_sum]
        refine sum_congr rfl fun j _ ↦ ?_
        rw [mul_pow]
        ring
    _ = (n.factorial : ℝ) *
          ((k.factorial : ℝ)⁻¹ * (((n - k).factorial : ℝ)⁻¹ *
            ∑ j ∈ range (n - k + 1),
              probCentralFactorialSecond Y μ (n - k) j * ((k : ℝ) * x) ^ j)) := by
        rw [← hfac]
        ring

/-- Stirling composition identity for `incompleteBellPoly` evaluated at `probCentralBellPoly`:
$$B_{n, k}\!\left(B_1^{(c, Y)}(x), B_2^{(c, Y)}(x), \dots\right) =
\sum_{j = k}^{n} \genfrac{\{}{\}}{0pt}{}{j}{k} T^Y(n, j)\, x^j.$$ -/
theorem incompleteBellPoly_probCentralBellPoly_eq_sum_stirlingSecond (Y : Ω → ℝ)
    (μ : Measure Ω) (n k : ℕ) (x : ℝ) :
    Combinatorics.incompleteBellPoly n k (fun m ↦ probCentralBellPoly Y μ m x) =
      ∑ j ∈ Finset.Icc k n,
        (Nat.stirlingSecond j k : ℝ) * probCentralFactorialSecond Y μ n j * x ^ j := by
  let d : ℝ⟦X⟧ := PowerSeries.rescale (1 / 2 : ℝ) (mgfSeries Y μ) -
    PowerSeries.rescale (-1 / 2 : ℝ) (mgfSeries Y μ)
  let u : ℝ⟦X⟧ := PowerSeries.C x * d
  have hu0 : PowerSeries.constantCoeff u = 0 := by
    rw [map_mul, ← PowerSeries.coeff_zero_eq_constantCoeff_apply (φ := d), map_sub,
      PowerSeries.coeff_rescale, PowerSeries.coeff_rescale]
    simp
  have hu_sub : PowerSeries.HasSubst u := PowerSeries.HasSubst.of_constantCoeff_zero' hu0
  have hexp_gen : PowerSeries.expGenSeries (fun m ↦ probCentralBellPoly Y μ m x) =
      (PowerSeries.exp ℝ - 1).subst u := by
    rw [PowerSeries.subst_sub hu_sub, PowerSeries.subst_one, subst_exp_probCentralBellPoly Y μ x]
    ext m
    cases m with
    | zero => simp
    | succ m => simp
  have hseries : ((k.factorial : ℝ)⁻¹) •
      (PowerSeries.expGenSeries (fun m ↦ probCentralBellPoly Y μ m x)) ^ k =
      (PowerSeries.stirlingSecondPow ℝ k).subst u := by
    rw [hexp_gen, PowerSeries.stirlingSecondPow_eq_inv_factorial_smul_exp_sub_one_pow,
      PowerSeries.subst_smul hu_sub, PowerSeries.subst_pow hu_sub, eq_ratCast, one_div,
      Rat.cast_inv, Rat.cast_natCast]
  have hc := congrArg (fun f ↦ (n.factorial : ℝ) * PowerSeries.coeff n f) hseries
  have hpow := PowerSeries.coeff_inv_factorial_smul_expGenSeries_pow n k
    (fun m ↦ probCentralBellPoly Y μ m x)
  rw [eq_ratCast, Rat.cast_inv, Rat.cast_natCast, eq_ratCast, Rat.cast_inv, Rat.cast_natCast]
    at hpow
  have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [hpow, ← mul_assoc, mul_inv_cancel₀ hnf, one_mul,
    PowerSeries.coeff_subst_eq_sum_range _ hu0 n, mul_sum] at hc
  rw [hc]
  have hterm : ∀ j : ℕ,
      (n.factorial : ℝ) * (PowerSeries.coeff j (PowerSeries.stirlingSecondPow ℝ k) •
          PowerSeries.coeff n (u ^ j)) =
        (Nat.stirlingSecond j k : ℝ) * probCentralFactorialSecond Y μ n j * x ^ j := fun j ↦ by
    have hjf : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    have hd_j := congrArg (PowerSeries.coeff n) (inv_factorial_smul_centralDiff_mgfSeries_pow Y μ j)
    rw [PowerSeries.coeff_smul, PowerSeries.coeff_mk, smul_eq_mul] at hd_j
    change (j.factorial : ℝ)⁻¹ * PowerSeries.coeff n (d ^ j) = _ at hd_j
    have hd_coeff : PowerSeries.coeff n (d ^ j) =
        (j.factorial : ℝ) * ((n.factorial : ℝ)⁻¹ * probCentralFactorialSecond Y μ n j) := by
      calc
        PowerSeries.coeff n (d ^ j)
          = (j.factorial : ℝ) * ((j.factorial : ℝ)⁻¹ * PowerSeries.coeff n (d ^ j)) := by
            rw [← mul_assoc, mul_inv_cancel₀ hjf, one_mul]
        _ = _ := by rw [hd_j]
    rw [smul_eq_mul]
    dsimp [u]
    rw [PowerSeries.coeff_stirlingSecondPow, eq_ratCast, Rat.cast_div,
      Rat.cast_natCast, Rat.cast_natCast, mul_pow, ← map_pow, PowerSeries.coeff_C_mul, hd_coeff]
    field_simp [hjf, hnf]
  simp_rw [hterm]
  rcases le_or_gt k n with hkn | hnk
  · symm
    refine sum_subset (fun j hj ↦ mem_range.mpr (by have := mem_Icc.mp hj; omega))
      fun j hj hnot ↦ ?_
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have hjk : j < k := by rw [mem_Icc, not_and_or] at hnot; omega
    rw [Nat.stirlingSecond_eq_zero_of_lt hjk, Nat.cast_zero, zero_mul, zero_mul]
  · rw [Icc_eq_empty (by omega), sum_empty]
    refine sum_eq_zero fun j hj ↦ ?_
    have hjk : j < k := lt_of_le_of_lt (Nat.lt_succ_iff.mp (mem_range.mp hj)) hnk
    rw [Nat.stirlingSecond_eq_zero_of_lt hjk, Nat.cast_zero, zero_mul, zero_mul]

private lemma iterate_derivative_X_pow (k m : ℕ) :
    Polynomial.derivative^[k] (Polynomial.X ^ m : ℝ[X]) =
      if k ≤ m then
        Polynomial.C ((k.factorial : ℝ) * (m.choose k : ℝ)) * Polynomial.X ^ (m - k)
      else 0 := by
  induction k generalizing m with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    cases m with
    | zero =>
      rw [ih 0]
      have hnot : ¬ k + 1 ≤ 0 := by omega
      simp only [hnot, ↓reduceIte]
      by_cases hk0 : k ≤ 0
      · simp [hk0]
      · simp [hk0]
    | succ m =>
      rw [ih (m + 1)]
      by_cases hkm : k + 1 ≤ m + 1
      · have hkm' : k ≤ m + 1 := by omega
        simp only [hkm', hkm, ↓reduceIte]
        rw [show m + 1 - k = (m - k) + 1 by omega,
          show m + 1 - (k + 1) = m - k by omega, Polynomial.derivative_C_mul,
          Polynomial.derivative_X_pow, Nat.add_sub_cancel, ← mul_assoc, ← map_mul]
        congr 2
        have hch1 : ((m + 1).choose k : ℝ) * (k.factorial : ℝ) * ((m + 1 - k).factorial : ℝ) =
            ((m + 1).factorial : ℝ) := by
          exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkm'
        have hch2 : ((m + 1).choose (k + 1) : ℝ) * ((k + 1).factorial : ℝ) *
            ((m - k).factorial : ℝ) = ((m + 1).factorial : ℝ) := by
          have h := Nat.choose_mul_factorial_mul_factorial hkm
          rw [Nat.add_sub_add_right] at h
          exact_mod_cast h
        have hsub : m + 1 - k = m - k + 1 := by omega
        rw [hsub, Nat.factorial_succ (m - k)] at hch1
        have hmkf : ((m - k).factorial : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - k))
        push_cast at hch1 hch2 ⊢
        apply mul_right_cancel₀ hmkf
        linarith
      · by_cases hkm0 : k ≤ m + 1
        · have heq : k = m + 1 := by omega
          subst heq
          simp only [le_rfl, hkm, ↓reduceIte, Nat.sub_self, pow_zero, mul_one,
            Polynomial.derivative_C]
        · simp only [hkm0, hkm, ↓reduceIte, map_zero]

private lemma iteratedDeriv_eval_polynomial (P : ℝ[X]) (k : ℕ) (x : ℝ) :
    iteratedDeriv k (fun y : ℝ ↦ P.eval y) x = (Polynomial.derivative^[k] P).eval x := by
  induction k generalizing P x with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, Function.iterate_succ_apply']
    have hfun : iteratedDeriv k (fun y : ℝ ↦ P.eval y) =
        fun y : ℝ ↦ (Polynomial.derivative^[k] P).eval y := funext fun y ↦ ih P y
    rw [hfun]
    exact ((Polynomial.derivative^[k] P).hasDerivAt x).deriv

/-- Polynomial $k$-th derivative formula for `probCentralBellPolynomial`:
$$\left(\frac{\mathrm{d}}{\mathrm{d}X}\right)^k B_n^{(c, Y)}(x) =
k! \sum_{j = 0}^{n - k} \binom{n}{j} B_j^{(c, Y)}(x)\, T^Y(n - j, k).$$ -/
theorem eval_iterate_derivative_probCentralBellPolynomial (Y : Ω → ℝ) (μ : Measure Ω)
    (n k : ℕ) (x : ℝ) :
    (Polynomial.derivative^[k] (probCentralBellPolynomial Y μ n)).eval x =
      (k.factorial : ℝ) *
        ∑ j ∈ Finset.range (n - k + 1),
          (n.choose j : ℝ) * probCentralBellPoly Y μ j x *
            probCentralFactorialSecond Y μ (n - j) k := by
  let d : ℝ⟦X⟧ := PowerSeries.rescale (1 / 2 : ℝ) (mgfSeries Y μ) -
    PowerSeries.rescale (-1 / 2 : ℝ) (mgfSeries Y μ)
  have hd0 : PowerSeries.constantCoeff d = 0 := constantCoeff_centralDiff_mgfSeries Y μ
  have hcx0 : PowerSeries.constantCoeff (PowerSeries.C x * d) = 0 := by
    rw [map_mul, hd0, mul_zero]
  let P_series : ℝ⟦X⟧ := (((k.factorial : ℝ)⁻¹) • d ^ k) *
    (PowerSeries.exp ℝ).subst (PowerSeries.C x * d)
  have hrhs_prod : (n.factorial : ℝ) * PowerSeries.coeff n P_series =
      ∑ j ∈ range (n - k + 1),
        (n.choose j : ℝ) * probCentralBellPoly Y μ j x *
          probCentralFactorialSecond Y μ (n - j) k := by
    dsimp [P_series]
    rw [mul_comm (((k.factorial : ℝ)⁻¹) • d ^ k),
      inv_factorial_smul_centralDiff_mgfSeries_pow Y μ k,
      subst_exp_probCentralBellPoly Y μ x, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, mul_sum]
    have hfull : ∑ j ∈ range (n + 1),
          (n.factorial : ℝ) *
            (PowerSeries.coeff j
                (PowerSeries.mk fun m ↦ (m.factorial : ℝ)⁻¹ * probCentralBellPoly Y μ m x) *
              PowerSeries.coeff (n - j)
                (PowerSeries.mk fun m ↦ (m.factorial : ℝ)⁻¹ * probCentralFactorialSecond Y μ m k)) =
        ∑ j ∈ range (n + 1),
          (n.choose j : ℝ) * probCentralBellPoly Y μ j x *
            probCentralFactorialSecond Y μ (n - j) k := by
      refine sum_congr rfl fun j hj ↦ ?_
      have hjn : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
      rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]
      have hch : (n.choose j : ℝ) * (j.factorial : ℝ) * ((n - j).factorial : ℝ) =
          (n.factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjn
      have hjf : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
      have hnjf : ((n - j).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - j))
      have hfac : (n.factorial : ℝ) * (j.factorial : ℝ)⁻¹ * ((n - j).factorial : ℝ)⁻¹ =
          (n.choose j : ℝ) := by
        field_simp [hjf, hnjf]
        linarith
      calc
        (n.factorial : ℝ) * (((j.factorial : ℝ)⁻¹ * probCentralBellPoly Y μ j x) *
            (((n - j).factorial : ℝ)⁻¹ * probCentralFactorialSecond Y μ (n - j) k))
          = ((n.factorial : ℝ) * (j.factorial : ℝ)⁻¹ * ((n - j).factorial : ℝ)⁻¹) *
              probCentralBellPoly Y μ j x * probCentralFactorialSecond Y μ (n - j) k := by ring
        _ = _ := by rw [hfac]
    rw [hfull]
    symm
    refine sum_subset (range_mono (by omega)) fun j hj hnot ↦ ?_
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have hlt : n - j < k := by rw [mem_range] at hnot; omega
    rw [probCentralFactorialSecond_eq_zero_of_lt Y μ hlt, mul_zero]
  have hlhs_prod : (k.factorial : ℝ) * ((n.factorial : ℝ) * PowerSeries.coeff n P_series) =
      (Polynomial.derivative^[k] (probCentralBellPolynomial Y μ n)).eval x := by
    have hexp_eval : (Polynomial.derivative^[k] (probCentralBellPolynomial Y μ n)).eval x =
        ∑ m ∈ range (n + 1),
          (if k ≤ m then
            (k.factorial : ℝ) * (m.choose k : ℝ) *
              probCentralFactorialSecond Y μ n m * x ^ (m - k)
          else 0) := by
      have hlin : ∀ q : ℕ, Polynomial.derivative^[q] (probCentralBellPolynomial Y μ n) =
          ∑ m ∈ range (n + 1),
            Polynomial.C (probCentralFactorialSecond Y μ n m) *
              (Polynomial.derivative^[q] (Polynomial.X ^ m)) := fun q ↦ by
        rw [probCentralBellPolynomial_def]
        induction q with
        | zero => simp
        | succ r ih =>
          rw [Function.iterate_succ_apply', ih, map_sum]
          refine sum_congr rfl fun m _ ↦ ?_
          rw [Polynomial.derivative_C_mul, Function.iterate_succ_apply']
      rw [hlin k, Polynomial.eval_finsetSum]
      refine sum_congr rfl fun m _ ↦ ?_
      rw [iterate_derivative_X_pow]
      by_cases hkm : k ≤ m
      · simp [hkm]
        ring
      · simp [hkm]
    rw [hexp_eval]
    dsimp [P_series]
    have hmul_sum : PowerSeries.coeff n ((((k.factorial : ℝ)⁻¹) • d ^ k) *
        (PowerSeries.exp ℝ).subst (PowerSeries.C x * d)) =
        ∑ r ∈ range (n + 1),
          (k.factorial : ℝ)⁻¹ * (r.factorial : ℝ)⁻¹ * x ^ r *
            PowerSeries.coeff n (d ^ (r + k)) := by
      -- Multiply coefficientwise: `[X^n] (d^k * subst exp (C x * d))` via truncation!
      have hsub_eq : PowerSeries.coeff n ((((k.factorial : ℝ)⁻¹) • d ^ k) *
          (PowerSeries.exp ℝ).subst (PowerSeries.C x * d)) =
          PowerSeries.coeff n ((((k.factorial : ℝ)⁻¹) • d ^ k) *
            ∑ r ∈ range (n + 1),
              PowerSeries.C ((r.factorial : ℝ)⁻¹ * x ^ r) * d ^ r) := by
        rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
        refine sum_congr rfl fun pq hpq ↦ ?_
        have hqn : pq.2 ≤ n := by
          have hmem := Finset.mem_antidiagonal.mp hpq
          omega
        congr 1
        rw [PowerSeries.coeff_subst_eq_sum_range (PowerSeries.exp ℝ) hcx0 pq.2, map_sum]
        have htrim : ∑ r ∈ range (n + 1),
              PowerSeries.coeff pq.2 (PowerSeries.C ((r.factorial : ℝ)⁻¹ * x ^ r) * d ^ r) =
            ∑ r ∈ range (pq.2 + 1),
              PowerSeries.coeff pq.2 (PowerSeries.C ((r.factorial : ℝ)⁻¹ * x ^ r) * d ^ r) := by
          symm
          refine sum_subset (range_mono (by omega)) fun r hr hnot ↦ ?_
          have hlt : pq.2 < r := by rw [mem_range] at hnot; omega
          rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_pow_of_constantCoeff_eq_zero hd0,
            ordBellPoly_eq_zero_of_lt hlt, mul_zero]
        rw [htrim]
        refine sum_congr rfl fun r _ ↦ ?_
        rw [PowerSeries.coeff_exp, eq_ratCast, one_div, Rat.cast_inv, Rat.cast_natCast,
          smul_eq_mul, mul_pow, ← map_pow, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
          ← mul_assoc]
      rw [hsub_eq, mul_sum, map_sum]
      refine sum_congr rfl fun r _ ↦ ?_
      have hprod_eq : (((k.factorial : ℝ)⁻¹) • d ^ k) *
          (PowerSeries.C ((r.factorial : ℝ)⁻¹ * x ^ r) * d ^ r) =
          PowerSeries.C ((k.factorial : ℝ)⁻¹ * (r.factorial : ℝ)⁻¹ * x ^ r) *
            d ^ (r + k) := by
        rw [PowerSeries.smul_eq_C_mul, pow_add, map_mul, map_mul, map_mul]
        ring
      rw [hprod_eq, PowerSeries.coeff_C_mul]
    rw [hmul_sum, mul_sum, mul_sum]
    rcases le_or_gt k n with hkn | hnk
    · have htrim_r : ∑ r ∈ range (n + 1),
            (k.factorial : ℝ) * ((n.factorial : ℝ) *
              ((k.factorial : ℝ)⁻¹ * (r.factorial : ℝ)⁻¹ * x ^ r *
                PowerSeries.coeff n (d ^ (r + k)))) =
          ∑ r ∈ range (n - k + 1),
            (k.factorial : ℝ) * ((n.factorial : ℝ) *
              ((k.factorial : ℝ)⁻¹ * (r.factorial : ℝ)⁻¹ * x ^ r *
                PowerSeries.coeff n (d ^ (r + k)))) := by
        symm
        refine sum_subset (range_mono (by omega)) fun r hr hnot ↦ ?_
        have hlt : n < r + k := by rw [mem_range] at hnot; omega
        rw [PowerSeries.coeff_pow_of_constantCoeff_eq_zero hd0,
          ordBellPoly_eq_zero_of_lt hlt, mul_zero, mul_zero, mul_zero]
      have htrim_m : ∑ m ∈ range (n + 1),
            (if k ≤ m then
              (k.factorial : ℝ) * (m.choose k : ℝ) *
                probCentralFactorialSecond Y μ n m * x ^ (m - k)
            else 0) =
          ∑ r ∈ range (n - k + 1),
            (k.factorial : ℝ) * ((r + k).choose k : ℝ) *
              probCentralFactorialSecond Y μ n (r + k) * x ^ r := by
        have hsplit : n + 1 = k + (n - k + 1) := by omega
        rw [hsplit, sum_range_add]
        have hz : ∑ m ∈ range k,
            (if k ≤ m then
              (k.factorial : ℝ) * (m.choose k : ℝ) *
                probCentralFactorialSecond Y μ n m * x ^ (m - k)
            else 0) = 0 :=
          sum_eq_zero fun m hm ↦ by
            have hnot : ¬ k ≤ m := by have := mem_range.mp hm; omega
            simp [hnot]
        rw [hz, zero_add]
        refine sum_congr rfl fun r _ ↦ ?_
        have hkr : k ≤ k + r := Nat.le_add_right k r
        simp only [hkr, ↓reduceIte]
        rw [Nat.add_sub_cancel_left, add_comm k r]
      rw [htrim_r, htrim_m]
      refine sum_congr rfl fun r _ ↦ ?_
      have hd_rk := congrArg (PowerSeries.coeff n)
        (inv_factorial_smul_centralDiff_mgfSeries_pow Y μ (r + k))
      rw [PowerSeries.coeff_smul, PowerSeries.coeff_mk, smul_eq_mul] at hd_rk
      change (((r + k).factorial : ℝ)⁻¹ * PowerSeries.coeff n (d ^ (r + k))) = _ at hd_rk
      have hrkf : ((r + k).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (r + k))
      have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hrf : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
      have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      have hd_coeff : PowerSeries.coeff n (d ^ (r + k)) =
          ((r + k).factorial : ℝ) *
            ((n.factorial : ℝ)⁻¹ * probCentralFactorialSecond Y μ n (r + k)) := by
        calc
          PowerSeries.coeff n (d ^ (r + k))
            = ((r + k).factorial : ℝ) *
                (((r + k).factorial : ℝ)⁻¹ * PowerSeries.coeff n (d ^ (r + k))) := by
              rw [← mul_assoc, mul_inv_cancel₀ hrkf, one_mul]
          _ = _ := by rw [hd_rk]
      have hch : ((r + k).choose k : ℝ) * (k.factorial : ℝ) * (r.factorial : ℝ) =
          ((r + k).factorial : ℝ) := by
        have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left k r)
        rw [Nat.add_sub_cancel_right] at h
        exact_mod_cast h
      rw [hd_coeff]
      field_simp [hkf, hrf, hnf]
      linear_combination probCentralFactorialSecond Y μ n (r + k) * x ^ r * hch.symm
    · have hl0 : ∑ r ∈ range (n + 1),
          (k.factorial : ℝ) * ((n.factorial : ℝ) *
            ((k.factorial : ℝ)⁻¹ * (r.factorial : ℝ)⁻¹ * x ^ r *
              PowerSeries.coeff n (d ^ (r + k)))) = 0 := by
        refine sum_eq_zero fun r _ ↦ ?_
        have hlt : n < r + k := by omega
        rw [PowerSeries.coeff_pow_of_constantCoeff_eq_zero hd0,
          ordBellPoly_eq_zero_of_lt hlt, mul_zero, mul_zero, mul_zero]
      have hr0 : ∑ m ∈ range (n + 1),
          (if k ≤ m then
            (k.factorial : ℝ) * (m.choose k : ℝ) *
              probCentralFactorialSecond Y μ n m * x ^ (m - k)
          else 0) = 0 := by
        refine sum_eq_zero fun m hm ↦ ?_
        have hnot : ¬ k ≤ m := by have := mem_range.mp hm; omega
        simp [hnot]
      rw [hl0, hr0]
  rw [← hrhs_prod, ← hlhs_prod]

/-- Analytic $k$-th derivative formula (`iteratedDeriv`) for `probCentralBellPoly`:
$$\left(\frac{\mathrm{d}}{\mathrm{d}x}\right)^k B_n^{(c, Y)}(x) =
k! \sum_{j = 0}^{n - k} \binom{n}{j} B_j^{(c, Y)}(x)\, T^Y(n - j, k).$$ -/
theorem iteratedDeriv_probCentralBellPoly (Y : Ω → ℝ) (μ : Measure Ω)
    (n k : ℕ) (x : ℝ) :
    iteratedDeriv k (probCentralBellPoly Y μ n) x =
      (k.factorial : ℝ) *
        ∑ j ∈ Finset.range (n - k + 1),
          (n.choose j : ℝ) * probCentralBellPoly Y μ j x *
            probCentralFactorialSecond Y μ (n - j) k := by
  have hfun : probCentralBellPoly Y μ n =
      fun y : ℝ ↦ (probCentralBellPolynomial Y μ n).eval y :=
    funext fun y ↦ (eval_probCentralBellPolynomial Y μ n y).symm
  rw [hfun, iteratedDeriv_eval_polynomial, eval_iterate_derivative_probCentralBellPolynomial]

/-- Active-support incomplete-Bell representation of `probCentralFactorialSecond` truncated above
index $n - k + 1$:
$$T^Y(n, k) = B_{n, k}\!\left(E[Y], 0, \left(\frac{1}{2}\right)^2 E[Y^3], 0, \dots,
\left(\frac{1}{2}\right)^{n - k + 1} E[Y^{n - k + 1}] (1 - (-1)^{n - k + 1})\right).$$ -/
theorem probCentralFactorialSecond_eq_incompleteBellPoly_cutoff (Y : Ω → ℝ) (μ : Measure Ω)
    (n k : ℕ) :
    probCentralFactorialSecond Y μ n k =
      Combinatorics.incompleteBellPoly n k
        (fun m ↦ if m ≤ n - k + 1 then
          (1 / 2 : ℝ) ^ m * (1 - (-1 : ℝ) ^ m) * moment Y m μ else 0) := by
  rcases eq_or_ne k 0 with rfl | hk0
  · cases n with
    | zero => simp
    | succ n => simp
  · rcases le_or_gt k n with hkn | hnk
    · rw [probCentralFactorialSecond_eq_incompleteBellPoly]
      refine Combinatorics.incompleteBellPoly_congr_sub (Nat.pos_of_ne_zero hk0) hkn
        fun m _ hle ↦ ?_
      simp [hle]
    · rw [probCentralFactorialSecond_eq_zero_of_lt Y μ hnk,
        Combinatorics.incompleteBellPoly_eq_zero_of_lt hnk]

/-- Even-index incomplete-Bell representation of $T^Y(2n, 2k)$ over the active odd moments up to
$2n - 2k + 1$:
$$T^Y(2n, 2k) = B_{2n, 2k}\!\left(E[Y], 0, \left(\frac{1}{2}\right)^2 E[Y^3], 0, \dots,
\left(\frac{1}{2}\right)^{2n - 2k} E[Y^{2n - 2k + 1}]\right).$$ -/
theorem probCentralFactorialSecond_two_mul (Y : Ω → ℝ) (μ : Measure Ω) (n k : ℕ) :
    probCentralFactorialSecond Y μ (2 * n) (2 * k) =
      Combinatorics.incompleteBellPoly (2 * n) (2 * k)
        (fun m ↦ if m ≤ 2 * n - 2 * k + 1 ∧ Odd m then
          (1 / 2 : ℝ) ^ (m - 1) * moment Y m μ else 0) := by
  rcases eq_or_ne k 0 with rfl | hk0
  · cases n with
    | zero => simp
    | succ n =>
      have h2 : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
      rw [mul_zero, h2, probCentralFactorialSecond_succ_zero,
        Combinatorics.incompleteBellPoly_succ_zero]
  · rcases le_or_gt k n with hkn | hnk
    · rw [probCentralFactorialSecond_eq_incompleteBellPoly_odd]
      refine Combinatorics.incompleteBellPoly_congr_sub (by omega : 1 ≤ 2 * k)
        (by omega : 2 * k ≤ 2 * n) fun m _ hle ↦ ?_
      by_cases hev : Even m
      · have hno : ¬ Odd m := Nat.not_odd_iff_even.mpr hev
        simp [hev, hno]
      · have hodd : Odd m := Nat.not_even_iff_odd.mp hev
        simp [hev, hodd, hle]
    · have hlt : 2 * n < 2 * k := by omega
      rw [probCentralFactorialSecond_eq_zero_of_lt Y μ hlt,
        Combinatorics.incompleteBellPoly_eq_zero_of_lt hlt]

/-- Infinite-sequence odd-moment incomplete-Bell representation of $T^Y(2n, 2k)$. -/
theorem probCentralFactorialSecond_two_mul_odd (Y : Ω → ℝ) (μ : Measure Ω) (n k : ℕ) :
    probCentralFactorialSecond Y μ (2 * n) (2 * k) =
      Combinatorics.incompleteBellPoly (2 * n) (2 * k)
        (fun m ↦ if Odd m then (1 / 2 : ℝ) ^ (m - 1) * moment Y m μ else 0) := by
  rw [probCentralFactorialSecond_eq_incompleteBellPoly_odd]
  refine Combinatorics.incompleteBellPoly_congr fun m _ _ ↦ ?_
  by_cases hev : Even m
  · have hno : ¬ Odd m := Nat.not_odd_iff_even.mpr hev
    simp [hev, hno]
  · have hodd : Odd m := Nat.not_even_iff_odd.mp hev
    simp [hev, hodd]

end BellIdentities

end Papers.arxiv_2403_00468
