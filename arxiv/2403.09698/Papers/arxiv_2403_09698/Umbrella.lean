module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos A. Pérez Aparicio, "New
   Generalizations of Morrie's Law and the Euler Product Formula", arXiv:2403.09698 (v1),
   https://arxiv.org/abs/2403.09698v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_09698.MorrieAndEuler
public import Papers.arxiv_2403_09698.SincProducts
public import Papers.arxiv_2403_09698.GammaAndFiniteProducts

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# New Generalizations of Morrie's Law and the Euler Product Formula

Formalization of Carlos A. Pérez Aparicio, *New Generalizations of Morrie's Law and the Euler
Product Formula* (`arXiv:2403.09698v1`), under standard Lean axioms.

## Scope and Mathematical Summary

All theorems, specializations, and numerical evaluations in Sections 1–3 of `arXiv:2403.09698v1`
are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with
two compiled-source discrepancies formally disproved on genuine carriers and repaired:

1. **Morrie's Law, Euler's Sinc Product, and Viète's Formula**
   (`Papers.arxiv_2403_09698.MorrieAndEuler`):
   - Multiplicative and rational forms of Morrie's law over `ℂ` and `ℝ` (`morrieLaw_complex`,
     `morrieLaw_real`), plus the cosecant identity (`morrieLaw_csc_complex`, `morrieLaw_csc_real`).
   - Euler's infinite cosine product $\prod_{k=0}^\infty \cos(2^{-k-1} z) = \mathrm{sinc}(z)$
     across all of `ℂ` and `ℝ` (`hasProd_cos_two_zpow_complex`, `eulerSincProd_complex`,
     `hasProd_cos_two_zpow_real`, `eulerSincProd_real`) and Viète's infinite product for $2/\pi$
     at $z = \pi/2$ (`vieteFormula_hasProd`, `vieteFormula`).
   - Generalized $q$-sine-cosecant finite telescoping product over `ℤ` and `ℕ` indices and its
     inductive step (`genMorrieLaw_int_complex`, `genMorrieLaw_succ_complex`,
     `genMorrieLaw_int_real`, `genMorrieLaw_succ_real`).

2. **Infinite Trigonometric and Cosine-Sum Representations of Sinc**
   (`Papers.arxiv_2403_09698.SincProducts`):
   - Exponential-trigonometric infinite product for $\sin(z)/z$ with integer base $q \ge 2$ over
     `ℂ` and `ℝ` (`qTrigSincProd_hasProd_complex`, `qTrigSincProd_complex`,
     `qTrigSincProd_hasProd_real`, `qTrigSincProd_real`) and its base-3 specialization
     (`qTrigSincProd_three_complex`, `qTrigSincProd_three_real`).
   - Telescoping $q$-sine-cosecant infinite product (`qSinCscSincProd_hasProd_complex`,
     `qSinCscSincProd_complex`, `qSinCscSincProd_hasProd_real`, `qSinCscSincProd_real`).
   - Finite cosine-sum infinite product $\prod_{k=0}^\infty \frac{1}{q} \sum_{n=1}^q
     \cos\!\bigl(\frac{(2n-1)z}{(2q)^{k+1}}\bigr) = \mathrm{sinc}(z)$ for all $q \ge 1$ over `ℂ`
     and `ℝ` (`hasProd_qCosSum_complex`, `qCosSumSincProd_complex`, `hasProd_qCosSum_real`,
     `qCosSumSincProd_real`).

3. **Double Gamma Product, Finite Fractional Products, and Nested Radical Evaluations**
   (`Papers.arxiv_2403_09698.GammaAndFiniteProducts` and umbrella corollaries below):
   - Exact evaluation of the double Gamma product via Gauss's multiplication formula as
     $\prod_{k=0}^\infty \mathrm{sinc}(q^{-k} z)$ (`gammaOuterProd_complex`,
     `gammaOuterProd_real`), counterexample disproving equality with $\sin(z)/z$ at $q = 3$,
     $z = \pi/2$ (`not_gammaOuterProd_eq_sin_div`), and the repaired telescoping ratio of
     consecutive inner Gamma blocks (`gammaRatioSincProd_complex`, `gammaRatioSincProd_real`).
   - Disproof of the printed finite fractional product with $\cot$
     (`not_finiteFractionalCotProd_real`, `not_finiteFractionalCotProd_complex`), counterexample
     showing principal-branch complex power failure when trigonometric real parts are negative
     (`not_finiteFractionalCscProd_complex_unrestricted`), inductive step, and repaired finite
     fractional $\csc$ product over `ℝ` and `ℂ` (`finiteFractionalCscProd_real`,
     `finiteFractionalCscProd_complex`).
   - Nested radical evaluations of the $q = 4$ leading factor `table1LeadingFactor` and the
     parameter $\frac{2n \sin(\pi/(2n))}{\pi}$ (`table1_row1_col1`–`table1_row4_col2`), together
     with the corresponding full infinite product evaluations `table1_row1_infinite_prod`–
     `table1_row4_infinite_prod` for $n \in \{4, 5, 2, 3\}$.

## Formalization Notes

See `README.md#formalization-notes` for full details of the two compiled-source discrepancies
in Section 3 (Equations (11) and (12)/(14)).
-/

@[expose] public section

namespace Papers.arxiv_2403_09698

private theorem table1_infinite_prod_of_eval {n : ℕ} (hn : 2 ≤ n) {v : ℝ}
    (hv : 2 * (n : ℝ) * Real.sin (Real.pi / (2 * n)) / Real.pi = v) :
    ∏' k : ℕ,
      (4 : ℝ) ^ (-((4 : ℤ) ^ k * ((k : ℤ) * (4 - 1) + 4))) *
        (Real.pi / (2 * n)) ^ ((4 - 1) * (4 : ℤ) ^ k) *
        Real.cos ((Real.pi / (2 * n)) * (4 : ℝ) ^ (-(k : ℤ) - 1)) ^ (-((4 : ℤ) ^ (k + 1))) *
        Real.cos ((Real.pi / (2 * n)) * (4 : ℝ) ^ (-(k : ℤ))) ^ ((4 : ℤ) ^ k) *
        Real.tan ((Real.pi / (2 * n)) * (4 : ℝ) ^ (-(k : ℤ) - 1)) ^ (-((4 : ℤ) ^ (k + 1))) *
        Real.tan ((Real.pi / (2 * n)) * (4 : ℝ) ^ (-(k : ℤ))) ^ ((4 : ℤ) ^ k) = v := by
  let x : ℝ := Real.pi / (2 * n)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hx_pos : 0 < x := by dsimp [x]; positivity
  have hx_le : x ≤ Real.pi / 4 := by
    dsimp [x]
    gcongr
    exact_mod_cast (by omega : 4 ≤ 2 * n)
  have hcos : ∀ k : ℕ, Real.cos (x * (4 : ℝ) ^ (-(k : ℤ))) ≠ 0 := by
    intro k
    have hpow_le : (4 : ℝ) ^ (-(k : ℤ)) ≤ 1 := by
      rw [zpow_neg, zpow_natCast]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    have harg_pos : 0 < x * (4 : ℝ) ^ (-(k : ℤ)) := mul_pos hx_pos (zpow_pos (by norm_num) _)
    have harg_lt : x * (4 : ℝ) ^ (-(k : ℤ)) < Real.pi / 2 := by
      have h1 : x * (4 : ℝ) ^ (-(k : ℤ)) ≤ Real.pi / 4 :=
        (mul_le_of_le_one_right hx_pos.le hpow_le).trans hx_le
      linarith [Real.pi_pos]
    exact (Real.cos_pos_of_mem_Ioo ⟨by linarith, harg_lt⟩).ne'
  have hsin : ∀ k : ℕ, Real.sin (x * (4 : ℝ) ^ (-(k : ℤ) - 1)) ≠ 0 := by
    intro k
    have hexp : -(k : ℤ) - 1 = -((k + 1 : ℕ) : ℤ) := by omega
    have hpow_le : (4 : ℝ) ^ (-(k : ℤ) - 1) ≤ 1 := by
      rw [hexp, zpow_neg, zpow_natCast]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    have harg_pos : 0 < x * (4 : ℝ) ^ (-(k : ℤ) - 1) := mul_pos hx_pos (zpow_pos (by norm_num) _)
    have harg_lt : x * (4 : ℝ) ^ (-(k : ℤ) - 1) < Real.pi := by
      have h1 : x * (4 : ℝ) ^ (-(k : ℤ) - 1) ≤ Real.pi / 4 :=
        (mul_le_of_le_one_right hx_pos.le hpow_le).trans hx_le
      linarith [Real.pi_pos]
    exact (Real.sin_pos_of_pos_of_lt_pi harg_pos harg_lt).ne'
  have hprod := qTrigSincProd_real (q := 4) (by omega) hx_pos.ne' hcos hsin
  have hsinc_eq : Real.sin x / x = v := by
    rw [← hv]
    dsimp [x]
    have hpi0 : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi0, hn_pos.ne']
  simpa [x, hsinc_eq] using hprod

/-- Full infinite product evaluation for row 1 (`n = 4`, `z = π / 8`) of Table 1 at base `q = 4`,
whose `k = 0` factor is `table1LeadingFactor (π / 8)` (`table1_row1_col1`). -/
theorem table1_row1_infinite_prod :
    ∏' k : ℕ,
      (4 : ℝ) ^ (-((4 : ℤ) ^ k * ((k : ℤ) * (4 - 1) + 4))) *
        (Real.pi / (2 * 4)) ^ ((4 - 1) * (4 : ℤ) ^ k) *
        Real.cos ((Real.pi / (2 * 4)) * (4 : ℝ) ^ (-(k : ℤ) - 1)) ^ (-((4 : ℤ) ^ (k + 1))) *
        Real.cos ((Real.pi / (2 * 4)) * (4 : ℝ) ^ (-(k : ℤ))) ^ ((4 : ℤ) ^ k) *
        Real.tan ((Real.pi / (2 * 4)) * (4 : ℝ) ^ (-(k : ℤ) - 1)) ^ (-((4 : ℤ) ^ (k + 1))) *
        Real.tan ((Real.pi / (2 * 4)) * (4 : ℝ) ^ (-(k : ℤ))) ^ ((4 : ℤ) ^ k) =
      4 * √(2 - √2) / Real.pi :=
  table1_infinite_prod_of_eval (n := 4) (by omega) table1_row1_col2

/-- Full infinite product evaluation for row 2 (`n = 5`, `z = π / 10`) of Table 1 at base `q = 4`,
whose `k = 0` factor is `table1LeadingFactor (π / 10)` (`table1_row2_col1`). -/
theorem table1_row2_infinite_prod :
    ∏' k : ℕ,
      (4 : ℝ) ^ (-((4 : ℤ) ^ k * ((k : ℤ) * (4 - 1) + 4))) *
        (Real.pi / (2 * 5)) ^ ((4 - 1) * (4 : ℤ) ^ k) *
        Real.cos ((Real.pi / (2 * 5)) * (4 : ℝ) ^ (-(k : ℤ) - 1)) ^ (-((4 : ℤ) ^ (k + 1))) *
        Real.cos ((Real.pi / (2 * 5)) * (4 : ℝ) ^ (-(k : ℤ))) ^ ((4 : ℤ) ^ k) *
        Real.tan ((Real.pi / (2 * 5)) * (4 : ℝ) ^ (-(k : ℤ) - 1)) ^ (-((4 : ℤ) ^ (k + 1))) *
        Real.tan ((Real.pi / (2 * 5)) * (4 : ℝ) ^ (-(k : ℤ))) ^ ((4 : ℤ) ^ k) =
      5 * (√5 - 1) / (2 * Real.pi) :=
  table1_infinite_prod_of_eval (n := 5) (by omega) table1_row2_col2

/-- Full infinite product evaluation for row 3 (`n = 2`, `z = π / 4`) of Table 1 at base `q = 4`,
whose `k = 0` factor is `table1LeadingFactor (π / 4)` (`table1_row3_col1`). -/
theorem table1_row3_infinite_prod :
    ∏' k : ℕ,
      (4 : ℝ) ^ (-((4 : ℤ) ^ k * ((k : ℤ) * (4 - 1) + 4))) *
        (Real.pi / (2 * 2)) ^ ((4 - 1) * (4 : ℤ) ^ k) *
        Real.cos ((Real.pi / (2 * 2)) * (4 : ℝ) ^ (-(k : ℤ) - 1)) ^ (-((4 : ℤ) ^ (k + 1))) *
        Real.cos ((Real.pi / (2 * 2)) * (4 : ℝ) ^ (-(k : ℤ))) ^ ((4 : ℤ) ^ k) *
        Real.tan ((Real.pi / (2 * 2)) * (4 : ℝ) ^ (-(k : ℤ) - 1)) ^ (-((4 : ℤ) ^ (k + 1))) *
        Real.tan ((Real.pi / (2 * 2)) * (4 : ℝ) ^ (-(k : ℤ))) ^ ((4 : ℤ) ^ k) =
      2 * √2 / Real.pi :=
  table1_infinite_prod_of_eval (n := 2) (by omega) table1_row3_col2

/-- Full infinite product evaluation for row 4 (`n = 3`, `z = π / 6`) of Table 1 at base `q = 4`,
whose `k = 0` factor is `table1LeadingFactor (π / 6)` (`table1_row4_col1`). -/
theorem table1_row4_infinite_prod :
    ∏' k : ℕ,
      (4 : ℝ) ^ (-((4 : ℤ) ^ k * ((k : ℤ) * (4 - 1) + 4))) *
        (Real.pi / (2 * 3)) ^ ((4 - 1) * (4 : ℤ) ^ k) *
        Real.cos ((Real.pi / (2 * 3)) * (4 : ℝ) ^ (-(k : ℤ) - 1)) ^ (-((4 : ℤ) ^ (k + 1))) *
        Real.cos ((Real.pi / (2 * 3)) * (4 : ℝ) ^ (-(k : ℤ))) ^ ((4 : ℤ) ^ k) *
        Real.tan ((Real.pi / (2 * 3)) * (4 : ℝ) ^ (-(k : ℤ) - 1)) ^ (-((4 : ℤ) ^ (k + 1))) *
        Real.tan ((Real.pi / (2 * 3)) * (4 : ℝ) ^ (-(k : ℤ))) ^ ((4 : ℤ) ^ k) =
      3 / Real.pi :=
  table1_infinite_prod_of_eval (n := 3) (by omega) table1_row4_col2

end Papers.arxiv_2403_09698
