module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco Cirelli, Pablo Groisman, Ruojun
   Huang, Hernán Vivas, "Scaling Limit of the Kuramoto Model on Random Geometric Graphs",
   arXiv:2402.15311, https://arxiv.org/abs/2402.15311, DOI: https://doi.org/10.1137/24m1641518.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_15311.KuramotoGraph

import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Counterexamples for Source Statement Discrepancies

Constructs explicit counterexamples verifying the two mathematical discrepancies documented in
`Papers/arxiv_2402_15311/README.md` (`## Formalization Notes`) for
`main_black.tex`:

1. **Bernstein exponent (`\label{bernstein}`, line 462)**: the paper states the tail upper bound
   $2n \exp(-2\lambda^2 / (v + \lambda/3))$ with factor $2$ in the numerator of the exponent
   instead of the classical Bernstein exponent $-\lambda^2 / (2(v + \lambda/3))$. For a single
   symmetric $\mathrm{Bernoulli}(1/2)$ random variable ($n = 1$, $p = 1/2$, $v = 1/2$,
   $\lambda = 1/2$), the exact deviation probability is $1$, whereas
   $2 \exp(-2(1/2)^2 / (1/2 + (1/2)/3)) = 2 \exp(-3/4) < 1$.
2. **Non-persistent minimizer at first zero-crossing (`\label{max-disc}`, lines 991--998)**: in
   the proof of the discrete comparison principle, the paper defines
   $t_* := \inf \{t \ge 0 : \min_i w(t, i) < 0\}$ under $w(0, i) \ge 0$, selects an arbitrary
   minimizer $i_*$ of $w(t_*, \cdot)$, and asserts $\frac{d}{dt} w(t_*, i_*) \le 0$. When $t_* = 0$
   with simultaneous zeros $w(0, 0) = w(0, 1) = 0$, the index $i_* = 0$ for
   $w(t, 0) = t$, $w(t, 1) = -t$ achieves $\min_i w(0, i) = 0$ yet has
   $\frac{d}{dt} w(0, 0) = 1 > 0$.

## Main declarations

- `bernstein_source_exponent_false`: disproof of the source Bernstein exponent
  $-2\lambda^2 / (v + \lambda/3)$ on a symmetric $\mathrm{Bernoulli}(1/2)$ trial.
- `arbitrary_minimizer_deriv_not_nonpos`: disproof that an arbitrary minimizer at the first
  crossing time $t_* = \inf \{t \ge 0 : \min_i w(t, i) < 0\}$ satisfies
  $\frac{d}{dt} w(t_*, i_*) \le 0$.

## Source correspondence (`main_black.tex`)

- Line 462: `bernstein_source_exponent_false`.
- Lines 991--998: `arbitrary_minimizer_deriv_not_nonpos`.

## Formalization notes

See `Papers/arxiv_2402_15311/README.md` (`## Formalization Notes`).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal

namespace Papers.arxiv_2402_15311

/-! ### Counterexample 1: Bernstein exponent (`\label{bernstein}`, line 462) -/

/-- For a single symmetric $\mathrm{Bernoulli}(1/2)$ variable $X : \mathrm{Bool} \to \mathbb{R}$
($X(\mathrm{true}) = 1$, $X(\mathrm{false}) = 0$) with mean $p = 1/2$ and deviation threshold
$\lambda = 1/2$, we have $\mathbb{P}(|X - p| \ge \lambda) = 1$, whereas the source Bernstein
expression $2 \exp(-2\lambda^2 / (p + \lambda/3)) = 2 \exp(-3/4)$ is strictly less than $1$. -/
theorem bernstein_source_exponent_false :
    ∃ (μ : Measure Bool) (_ : IsProbabilityMeasure μ) (X : Bool → ℝ) (p lam : ℝ),
      (∀ b, X b = 0 ∨ X b = 1) ∧
      (∫ b, X b ∂μ = p) ∧
      0 < p ∧ 0 < lam ∧
      2 * Real.exp (-2 * lam ^ 2 / (p + lam / 3)) < μ.real {b | lam ≤ |X b - p|} := by
  let μ : Measure Bool := (2 : ℝ≥0∞)⁻¹ • Measure.count
  have hprob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    simp only [μ, smul_apply, Measure.count_univ, ENat.card_eq_coe_fintype_card,
      Fintype.card_bool, Nat.cast_ofNat, ENat.toENNReal_ofNat, smul_eq_mul]
    exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top
  let X : Bool → ℝ := fun b ↦ if b then 1 else 0
  refine ⟨μ, hprob, X, 1 / 2, 1 / 2, ?_, ?_, by norm_num, by norm_num, ?_⟩
  · intro b; cases b <;> simp [X]
  · rw [integral_fintype (Integrable.of_finite)]
    simp only [μ, Measure.real_def, smul_apply, smul_eq_mul, mul_one,
      Fintype.sum_bool, X, ↓reduceIte, Bool.false_eq_true]
    norm_num
  · have hset : {b : Bool | (1 / 2 : ℝ) ≤ |X b - 1 / 2|} = Set.univ := by
      ext b; cases b <;> simp [X]; norm_num
    rw [hset, probReal_univ]
    have hexp : Real.exp (3 / 4 : ℝ) > 2 := by
      have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4) 3
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hsum
      norm_num at hsum
      linarith
    have hnum : -2 * (1 / 2 : ℝ) ^ 2 / (1 / 2 + (1 / 2) / 3) = -(3 / 4 : ℝ) := by norm_num
    rw [hnum, Real.exp_neg]
    calc
      2 * (Real.exp (3 / 4 : ℝ))⁻¹ < 2 * (2 : ℝ)⁻¹ := by
        gcongr
      _ = 1 := by norm_num

/-! ### Counterexample 2: Non-persistent minimizer (`\label{max-disc}`, lines 991--998) -/

/-- For $n = 2$ and $w(t, 0) = t$, $w(t, 1) = -t$, we have $w(0, i) \ge 0$ for all
$i \in \mathrm{Fin}\ 2$, the first zero-crossing time is
$t_* = \inf \{t \ge 0 : \exists i, w(t, i) < 0\} = 0$, index $i_* = 0$ achieves
$\min_i w(t_*, i) = 0$, yet $\frac{d}{dt} w(t_*, 0) = 1 > 0$. -/
theorem arbitrary_minimizer_deriv_not_nonpos :
    ∃ (w w' : ℝ → Fin 2 → ℝ) (t_star : ℝ) (i_star : Fin 2),
      (∀ i : Fin 2, 0 ≤ w 0 i) ∧
      (∃ t > 0, ∃ i : Fin 2, w t i < 0) ∧
      (∀ t : ℝ, ∀ i : Fin 2, HasDerivAt (fun s ↦ w s i) (w' t i) t) ∧
      t_star = sInf {t : ℝ | 0 ≤ t ∧ ∃ i : Fin 2, w t i < 0} ∧
      w t_star i_star = 0 ∧
      (∀ j : Fin 2, w t_star i_star ≤ w t_star j) ∧
      0 < w' t_star i_star := by
  let w : ℝ → Fin 2 → ℝ := fun t i ↦ if i = 0 then t else -t
  let w' : ℝ → Fin 2 → ℝ := fun _ i ↦ if i = 0 then 1 else -1
  refine ⟨w, w', 0, 0, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp [w]
  · exact ⟨1, zero_lt_one, 1, by simp [w]⟩
  · intro t i
    fin_cases i
    · simpa [w, w'] using (hasDerivAt_id' t)
    · simpa [w, w'] using (hasDerivAt_neg t)
  · have hset : {t : ℝ | 0 ≤ t ∧ ∃ i : Fin 2, w t i < 0} = Set.Ioi 0 := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_Ioi, Fin.exists_fin_two, w, ↓reduceIte,
        Fin.isValue, one_ne_zero]
      constructor
      · rintro ⟨ht, ht0 | ht1⟩ <;> linarith
      · intro ht; exact ⟨ht.le, Or.inr (by linarith)⟩
    rw [hset, csInf_Ioi]
  · simp [w]
  · intro j; fin_cases j <;> simp [w]
  · simp [w']

end Papers.arxiv_2402_15311
