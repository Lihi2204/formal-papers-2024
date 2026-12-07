module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos A. Pérez Aparicio, "New
   Generalizations of Morrie's Law and the Euler Product Formula", arXiv:2403.09698 (v2),
   https://arxiv.org/abs/2403.09698v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.GammaMultiplication
public import PaperLib.Analysis.SpecialFunctions.Sinc
public import PaperLib.Analysis.SpecialFunctions.ComplexSinc
public import Papers.arxiv_2403_09698.MorrieAndEuler
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt

import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Gamma Product Formula, Finite Fractional Products, and Nested Radical Evaluations

This module formalizes Section 3 (Equations (11)–(14) and Example 1 / Table 1) of Carlos A.
Pérez Aparicio, *New Generalizations of Morrie's Law and the Euler Product Formula*
(`arXiv:2403.09698v2`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2403_09698.gammaOuterProd_hasProd_complex`,
  `Papers.arxiv_2403_09698.gammaOuterProd_complex`,
  `Papers.arxiv_2403_09698.gammaOuterProd_int_hasProd_complex`,
  `Papers.arxiv_2403_09698.gammaOuterProd_int_complex`,
  `Papers.arxiv_2403_09698.gammaOuterProd_hasProd_real`,
  `Papers.arxiv_2403_09698.gammaOuterProd_real`,
  `Papers.arxiv_2403_09698.gammaOuterProd_int_hasProd_real`,
  `Papers.arxiv_2403_09698.gammaOuterProd_int_real`:
  Exact evaluation of the outer Gamma product over `k : ℕ` in terms of `sinc (q ^ (-k) * z)`
  over `ℂ` and `ℝ`.
* `Papers.arxiv_2403_09698.not_gammaOuterProd_eq_sin_div`:
  Formal counterexample at `q = 3`, `z = π / 2` disproving the printed Equation (11).
* `Papers.arxiv_2403_09698.gammaRatioSincProd_hasProd_complex`,
  `Papers.arxiv_2403_09698.gammaRatioSincProd_complex`,
  `Papers.arxiv_2403_09698.gammaRatioSincProd_hasProd_real`,
  `Papers.arxiv_2403_09698.gammaRatioSincProd_real`:
  Repaired telescoping ratio of consecutive Gamma inner blocks converging to `sin z / z`.
* `Papers.arxiv_2403_09698.genMorrieLaw_restated_complex`,
  `Papers.arxiv_2403_09698.genMorrieLaw_restated_real`:
  Restatement of Equation (13) over `ℂ` and `ℝ`.
* `Papers.arxiv_2403_09698.not_finiteFractionalCotProd_real`,
  `Papers.arxiv_2403_09698.not_finiteFractionalCotProd_complex`:
  Formal counterexamples disproving the printed Equation (12) with `cot`.
* `Papers.arxiv_2403_09698.not_finiteFractionalCscProd_complex_unrestricted`:
  Formal counterexample demonstrating principal-branch `cpow` failure when trig real parts fail.
* `Papers.arxiv_2403_09698.finiteFractionalCscProd_step_real`,
  `Papers.arxiv_2403_09698.finiteFractionalCscProd_real`,
  `Papers.arxiv_2403_09698.finiteFractionalCscProd_real_of_lt_pi_div_two`,
  `Papers.arxiv_2403_09698.finiteFractionalCscProd_step_complex`,
  `Papers.arxiv_2403_09698.finiteFractionalCscProd_complex`,
  `Papers.arxiv_2403_09698.finiteFractionalCscProd_complex_of_real_pos`:
  Inductive step (Equation (14)) and repaired finite fractional product (Equation (12) with `csc`)
  over `ℝ` and `ℂ`.
* `Papers.arxiv_2403_09698.table1LeadingFactor`,
  `Papers.arxiv_2403_09698.table1LeadingFactor_def`,
  `Papers.arxiv_2403_09698.table1LeadingFactor_eq`,
  `Papers.arxiv_2403_09698.table1_row1_col1`, `Papers.arxiv_2403_09698.table1_row1_col2`,
  `Papers.arxiv_2403_09698.table1_row2_col1`, `Papers.arxiv_2403_09698.table1_row2_col2`,
  `Papers.arxiv_2403_09698.table1_row3_col1`, `Papers.arxiv_2403_09698.table1_row3_col2`,
  `Papers.arxiv_2403_09698.table1_row4_col1`, `Papers.arxiv_2403_09698.table1_row4_col2`:
  All four rows (eight exact radical identities) of Example 1 / Table 1.

## Source correspondence

* `main.tex` (`arXiv:2403.09698v2`):
  - Section 3, Equation (11): `gammaOuterProd_hasProd_complex`, `gammaOuterProd_complex`,
    `gammaOuterProd_int_hasProd_complex`, `gammaOuterProd_int_complex`,
    `gammaOuterProd_hasProd_real`, `gammaOuterProd_real`, `gammaOuterProd_int_hasProd_real`,
    `gammaOuterProd_int_real`, `not_gammaOuterProd_eq_sin_div`,
    `gammaRatioSincProd_hasProd_complex`, `gammaRatioSincProd_complex`,
    `gammaRatioSincProd_hasProd_real`, `gammaRatioSincProd_real`.
  - Section 3, Equation (13): `genMorrieLaw_restated_complex`, `genMorrieLaw_restated_real`.
  - Section 3, Equations (12) and (14): `not_finiteFractionalCotProd_real`,
    `not_finiteFractionalCotProd_complex`, `not_finiteFractionalCscProd_complex_unrestricted`,
    `finiteFractionalCscProd_step_real`, `finiteFractionalCscProd_real`,
    `finiteFractionalCscProd_real_of_lt_pi_div_two`, `finiteFractionalCscProd_step_complex`,
    `finiteFractionalCscProd_complex`, `finiteFractionalCscProd_complex_of_real_pos`.
  - Section 3, Example 1 / Table 1: `table1LeadingFactor`, `table1LeadingFactor_def`,
    `table1LeadingFactor_eq`, `table1_row1_col1`, `table1_row1_col2`, `table1_row2_col1`,
    `table1_row2_col2`, `table1_row3_col1`, `table1_row3_col2`, `table1_row4_col1`,
    `table1_row4_col2`.

## Formalization Notes

* Section 3, Equation (11): printed double product evaluates to
  $\prod_{k=0}^\infty \mathrm{sinc}(q^{-k} z) \ne \sin(z)/z$ (disproved at $q = 3$,
  $z = \pi/2$ in `not_gammaOuterProd_eq_sin_div`); repaired by taking the ratio of the $k$-th
  inner block to the $(k+1)$-th inner block (`gammaRatioSincProd_hasProd_complex`).
* Section 3, Equation (12): printed product contains $\cot^{q^{-k-1}}(z q^{k+1})$ instead of
  $\csc^{q^{-k-1}}(z q^{k+1})$ (disproved at $q = 3, m = 1, n = 2, z = \pi/36$ in
  `not_finiteFractionalCotProd_real`); repaired with $\csc$ (`finiteFractionalCscProd_real`,
  `finiteFractionalCscProd_complex`). Furthermore, over $\mathbb{C}$ with principal-branch `cpow`,
  the identity requires branch-cut compatibility such as positive real parts of $\cos(z q^k)$
  and $\sin(z q^k)$ (`not_finiteFractionalCscProd_complex_unrestricted`).
-/

@[expose] public section

namespace Papers.arxiv_2403_09698

open Filter PaperLib
open scoped Topology

/-! ### Part 1: Double Gamma Product Evaluation, Disproof, and Repaired Ratio -/

private lemma three_mul_two_pow_le_factorial (n : ℕ) :
    3 * 2 ^ n ≤ Nat.factorial (2 * n + 3) := by
  induction n with
  | zero => decide
  | succ n ih =>
    have h1 : 2 * (n + 1) + 3 = (2 * n + 3 + 1) + 1 := by omega
    rw [h1, Nat.factorial_succ, Nat.factorial_succ]
    have h2 : 2 ≤ (2 * n + 3 + 1 + 1) * (2 * n + 3 + 1) := by nlinarith
    calc 3 * 2 ^ (n + 1) = 2 * (3 * 2 ^ n) := by ring
      _ ≤ (2 * n + 3 + 1 + 1) * (2 * n + 3 + 1) * Nat.factorial (2 * n + 3) :=
        Nat.mul_le_mul h2 ih
      _ = (2 * n + 3 + 1 + 1) * ((2 * n + 3 + 1) * Nat.factorial (2 * n + 3)) := by ring

private lemma norm_sinc_sub_one_le {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖Complex.sinc w - 1‖ ≤ ‖w‖ ^ 2 := by
  let g : ℕ → ℂ := fun n ↦ (-1 : ℂ) ^ n * w ^ (2 * n) / (Nat.factorial (2 * n + 1) : ℂ)
  have hshift : HasSum (fun n : ℕ ↦ g (n + 1)) (Complex.sinc w - g 0) := by
    simpa [g, Finset.sum_range_one] using (hasSum_nat_add_iff' 1).mpr (Complex.hasSum_sinc w)
  have hg0 : g 0 = 1 := by simp [g]
  rw [hg0] at hshift
  have hbound : ∀ n : ℕ, ‖g (n + 1)‖ ≤ ‖w‖ ^ 2 * (1 / 3 : ℝ) * (1 / 2 : ℝ) ^ n := by
    intro n
    have hfac : (3 : ℝ) * (2 : ℝ) ^ n ≤ (Nat.factorial (2 * (n + 1) + 1) : ℝ) := by
      exact_mod_cast three_mul_two_pow_le_factorial n
    have hpow : ‖w‖ ^ (2 * (n + 1)) ≤ ‖w‖ ^ 2 := by
      calc ‖w‖ ^ (2 * (n + 1)) = ‖w‖ ^ 2 * ‖w‖ ^ (2 * n) := by ring
        _ ≤ ‖w‖ ^ 2 * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg w) hw) (sq_nonneg _)
        _ = ‖w‖ ^ 2 := mul_one _
    have hinv : (Nat.factorial (2 * (n + 1) + 1) : ℝ)⁻¹ ≤ (1 / 3 : ℝ) * (1 / 2 : ℝ) ^ n := by
      calc (Nat.factorial (2 * (n + 1) + 1) : ℝ)⁻¹ ≤ (3 * (2 : ℝ) ^ n)⁻¹ :=
          inv_anti₀ (by positivity) hfac
        _ = (1 / 3 : ℝ) * (1 / 2 : ℝ) ^ n := by rw [mul_inv, ← inv_pow]; norm_num
    simp only [g, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, div_eq_mul_inv,
      norm_inv, Complex.norm_natCast]
    calc ‖w‖ ^ (2 * (n + 1)) * (Nat.factorial (2 * (n + 1) + 1) : ℝ)⁻¹
        ≤ ‖w‖ ^ 2 * ((1 / 3 : ℝ) * (1 / 2 : ℝ) ^ n) :=
          mul_le_mul hpow hinv (by positivity) (sq_nonneg _)
      _ = ‖w‖ ^ 2 * (1 / 3 : ℝ) * (1 / 2 : ℝ) ^ n := by ring
      _ = _ := by norm_num
  have hgeom : Summable (fun n : ℕ ↦ ‖w‖ ^ 2 * (1 / 3 : ℝ) * (1 / 2 : ℝ) ^ n) :=
    (summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).mul_left
      (‖w‖ ^ 2 * (1 / 3 : ℝ))
  have hnorm_sum : Summable (fun n : ℕ ↦ ‖g (n + 1)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound hgeom
  rw [← hshift.tsum_eq]
  have hgeom_eq : ∑' n : ℕ, ‖w‖ ^ 2 * (1 / 3 : ℝ) * (1 / 2 : ℝ) ^ n = (2 / 3 : ℝ) * ‖w‖ ^ 2 := by
    rw [tsum_mul_left,
      tsum_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)]; ring
  calc ‖∑' n : ℕ, g (n + 1)‖ ≤ ∑' n : ℕ, ‖g (n + 1)‖ := norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' n : ℕ, ‖w‖ ^ 2 * (1 / 3 : ℝ) * (1 / 2 : ℝ) ^ n :=
        hnorm_sum.tsum_le_tsum hbound hgeom
    _ = (2 / 3 : ℝ) * ‖w‖ ^ 2 := hgeom_eq
    _ ≤ ‖w‖ ^ 2 := by linarith [sq_nonneg ‖w‖]

private lemma summable_sinc_zpow_sub_one {q : ℕ} (hq : 2 ≤ q) (z : ℂ) :
    Summable (fun k : ℕ ↦ Complex.sinc ((q : ℂ) ^ (-(k : ℤ)) * z) - 1) := by
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  have htend : Tendsto (fun k : ℕ ↦ (q : ℝ)⁻¹ ^ k * ‖z‖) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by positivity) (inv_lt_one_of_one_lt₀ hq1)).mul_const ‖z‖
  have hev : ∀ᶠ k : ℕ in atTop,
      ‖Complex.sinc ((q : ℂ) ^ (-(k : ℤ)) * z) - 1‖ ≤ ‖z‖ ^ 2 * ((q : ℝ)⁻¹ ^ 2) ^ k := by
    filter_upwards [htend.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1))] with k hk
    have hnorm : ‖(q : ℂ) ^ (-(k : ℤ)) * z‖ = (q : ℝ)⁻¹ ^ k * ‖z‖ := by
      rw [norm_mul, norm_zpow, Complex.norm_natCast, zpow_neg, zpow_natCast, inv_pow]
    have hle := norm_sinc_sub_one_le (hnorm ▸ hk)
    rw [hnorm] at hle
    calc ‖Complex.sinc ((q : ℂ) ^ (-(k : ℤ)) * z) - 1‖ ≤ ((q : ℝ)⁻¹ ^ k * ‖z‖) ^ 2 := hle
      _ = ‖z‖ ^ 2 * ((q : ℝ)⁻¹ ^ 2) ^ k := by ring
  have hsq_lt : (q : ℝ)⁻¹ ^ 2 < 1 := by
    have hinv : (q : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq1
    nlinarith [inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ q)]
  rw [← Nat.cofinite_eq_atTop] at hev
  exact Summable.of_norm_bounded_eventually
    ((summable_geometric_of_lt_one (sq_nonneg _) hsq_lt).mul_left (‖z‖ ^ 2)) hev

private lemma multipliable_sinc_zpow {q : ℕ} (hq : 2 ≤ q) (z : ℂ) :
    Multipliable (fun k : ℕ ↦ Complex.sinc ((q : ℂ) ^ (-(k : ℤ)) * z)) := by
  have hdecomp :
      (fun k : ℕ ↦ Complex.sinc ((q : ℂ) ^ (-(k : ℤ)) * z)) =
        fun k : ℕ ↦ 1 + (Complex.sinc ((q : ℂ) ^ (-(k : ℤ)) * z) - 1) := by ext k; ring
  rw [hdecomp]
  exact Complex.multipliable_one_add_of_summable (summable_sinc_zpow_sub_one hq z)

private lemma gammaInnerProd_nat_complex {q : ℕ} (hq : 0 < q) (k : ℕ) (z : ℂ) :
    (∏ k₁ ∈ Finset.Icc 1 q,
      Complex.Gamma ((k₁ : ℂ) / q) ^ 2 /
        (Complex.Gamma (((k₁ : ℂ) - (q : ℂ) ^ (-(k : ℤ)) * z / Real.pi) / q) *
          Complex.Gamma (((q : ℂ) ^ (-(k : ℤ)) * z / Real.pi + (k₁ : ℂ)) / q))) =
      Complex.sinc ((q : ℂ) ^ (-(k : ℤ)) * z) := by
  have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h := Complex.prod_Icc_Gamma_sub_mul_Gamma_add hq ((q : ℂ) ^ (-(k : ℤ)) * z / Real.pi)
  rw [mul_div_cancel₀ _ hpi0] at h
  refine (Finset.prod_congr rfl fun k₁ _ ↦ ?_).trans h
  rw [add_comm ((q : ℂ) ^ (-(k : ℤ)) * z / Real.pi) (k₁ : ℂ)]

private lemma prod_Icc_int_eq_nat {M : Type*} [CommMonoid M] (q : ℤ) (hq : 0 < q) (f : ℤ → M) :
    (∏ k₁ ∈ Finset.Icc (1 : ℤ) q, f k₁) = ∏ k₁ ∈ Finset.Icc (1 : ℕ) q.toNat, f (k₁ : ℤ) := by
  refine Finset.prod_bij (fun (k₁ : ℤ) _ ↦ k₁.toNat)
    (fun k₁ hk₁ ↦ by rw [Finset.mem_Icc] at hk₁ ⊢; omega)
    (fun a ha b hb hab ↦ by rw [Finset.mem_Icc] at ha hb; omega)
    (fun j hj ↦ by
      rw [Finset.mem_Icc] at hj
      exact ⟨(j : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
    (fun k₁ hk₁ ↦ by rw [Finset.mem_Icc] at hk₁; rw [show ((k₁.toNat : ℕ) : ℤ) = k₁ by omega])

private lemma gammaInnerProd_int_complex {q : ℤ} (hq : 0 < q) (k : ℕ) (z : ℂ) :
    (∏ k₁ ∈ Finset.Icc (1 : ℤ) q,
      Complex.Gamma ((k₁ : ℂ) / q) ^ 2 /
        (Complex.Gamma (((k₁ : ℂ) - (q : ℂ) ^ (-(k : ℤ)) * z / Real.pi) / q) *
          Complex.Gamma (((q : ℂ) ^ (-(k : ℤ)) * z / Real.pi + (k₁ : ℂ)) / q))) =
      Complex.sinc ((q : ℂ) ^ (-(k : ℤ)) * z) := by
  have hq_eq : ((q.toNat : ℕ) : ℂ) = (q : ℂ) := by
    exact_mod_cast (Int.toNat_of_nonneg hq.le : ((q.toNat : ℕ) : ℤ) = q)
  rw [prod_Icc_int_eq_nat q hq]
  simpa [hq_eq] using gammaInnerProd_nat_complex (by omega : 0 < q.toNat) k z

/-- For every integer `q ≥ 2` and `z : ℂ`, the double Gamma product has `HasProd` equal to
`∏' k : ℕ, Complex.sinc (q ^ (-k) * z)`. -/
theorem gammaOuterProd_hasProd_complex {q : ℕ} (hq : 2 ≤ q) (z : ℂ) :
    HasProd
      (fun k : ℕ ↦ ∏ k₁ ∈ Finset.Icc 1 q,
        Complex.Gamma ((k₁ : ℂ) / q) ^ 2 /
          (Complex.Gamma (((k₁ : ℂ) - (q : ℂ) ^ (-(k : ℤ)) * z / Real.pi) / q) *
            Complex.Gamma (((q : ℂ) ^ (-(k : ℤ)) * z / Real.pi + (k₁ : ℂ)) / q)))
      (∏' k : ℕ, Complex.sinc ((q : ℂ) ^ (-(k : ℤ)) * z)) :=
  (multipliable_sinc_zpow hq z).hasProd.congr_fun fun k ↦
    gammaInnerProd_nat_complex (by omega : 0 < q) k z

/-- For every integer `q ≥ 2` and `z : ℂ`, the double Gamma product evaluates to
`∏' k : ℕ, Complex.sinc (q ^ (-k) * z)`. -/
theorem gammaOuterProd_complex {q : ℕ} (hq : 2 ≤ q) (z : ℂ) :
    ∏' k : ℕ, (∏ k₁ ∈ Finset.Icc 1 q,
      Complex.Gamma ((k₁ : ℂ) / q) ^ 2 /
        (Complex.Gamma (((k₁ : ℂ) - (q : ℂ) ^ (-(k : ℤ)) * z / Real.pi) / q) *
          Complex.Gamma (((q : ℂ) ^ (-(k : ℤ)) * z / Real.pi + (k₁ : ℂ)) / q))) =
      ∏' k : ℕ, Complex.sinc ((q : ℂ) ^ (-(k : ℤ)) * z) :=
  (gammaOuterProd_hasProd_complex hq z).tprod_eq

/-- Integer-indexed `HasProd` evaluation of the double Gamma product for `2 < q` on `ℂ`. -/
theorem gammaOuterProd_int_hasProd_complex {q : ℤ} (hq : 2 < q) (z : ℂ) :
    HasProd
      (fun k : ℕ ↦ ∏ k₁ ∈ Finset.Icc (1 : ℤ) q,
        Complex.Gamma ((k₁ : ℂ) / q) ^ 2 /
          (Complex.Gamma (((k₁ : ℂ) - (q : ℂ) ^ (-(k : ℤ)) * z / Real.pi) / q) *
            Complex.Gamma (((q : ℂ) ^ (-(k : ℤ)) * z / Real.pi + (k₁ : ℂ)) / q)))
      (∏' k : ℕ, Complex.sinc ((q : ℂ) ^ (-(k : ℤ)) * z)) := by
  have h := (multipliable_sinc_zpow (by omega : 2 ≤ q.toNat) z).hasProd
  have hq_eq : ((q.toNat : ℕ) : ℂ) = (q : ℂ) := by
    exact_mod_cast (Int.toNat_of_nonneg (by omega) : ((q.toNat : ℕ) : ℤ) = q)
  simp_rw [hq_eq] at h
  exact h.congr_fun fun k ↦ gammaInnerProd_int_complex (by omega) k z

/-- Integer-indexed evaluation of the double Gamma product for `2 < q` on `ℂ`. -/
theorem gammaOuterProd_int_complex {q : ℤ} (hq : 2 < q) (z : ℂ) :
    ∏' k : ℕ, (∏ k₁ ∈ Finset.Icc (1 : ℤ) q,
      Complex.Gamma ((k₁ : ℂ) / q) ^ 2 /
        (Complex.Gamma (((k₁ : ℂ) - (q : ℂ) ^ (-(k : ℤ)) * z / Real.pi) / q) *
          Complex.Gamma (((q : ℂ) ^ (-(k : ℤ)) * z / Real.pi + (k₁ : ℂ)) / q))) =
      ∏' k : ℕ, Complex.sinc ((q : ℂ) ^ (-(k : ℤ)) * z) :=
  (gammaOuterProd_int_hasProd_complex hq z).tprod_eq

private lemma hasProd_sinc_zpow_real {q : ℕ} (hq : 2 ≤ q) (x : ℝ) :
    HasProd (fun k : ℕ ↦ Real.sinc ((q : ℝ) ^ (-(k : ℤ)) * x))
      (∏' k : ℕ, Real.sinc ((q : ℝ) ^ (-(k : ℤ)) * x)) := by
  have hre := (Complex.continuous_re.tendsto _).comp (multipliable_sinc_zpow hq (x : ℂ)).hasProd
  have hR : HasProd (fun k : ℕ ↦ Real.sinc ((q : ℝ) ^ (-(k : ℤ)) * x))
      (∏' k : ℕ, Complex.sinc ((q : ℂ) ^ (-(k : ℤ)) * (x : ℂ))).re := by
    refine hre.congr fun s ↦ ?_; dsimp
    rw [show ∏ k ∈ s, Complex.sinc ((q : ℂ) ^ (-(k : ℤ)) * (x : ℂ)) =
        ((∏ k ∈ s, Real.sinc ((q : ℝ) ^ (-(k : ℤ)) * x) : ℝ) : ℂ) by
      rw [Complex.ofReal_prod]
      exact Finset.prod_congr rfl fun k _ ↦ by rw [← Complex.sinc_ofReal]; push_cast; rfl,
      Complex.ofReal_re]
  rw [hR.tprod_eq]; exact hR

/-- For every integer `q ≥ 2` and `x : ℝ`, the real double Gamma product has `HasProd` equal to
`∏' k : ℕ, Real.sinc (q ^ (-k) * x)`. -/
theorem gammaOuterProd_hasProd_real {q : ℕ} (hq : 2 ≤ q) (x : ℝ) :
    HasProd
      (fun k : ℕ ↦ ∏ k₁ ∈ Finset.Icc 1 q,
        Real.Gamma ((k₁ : ℝ) / q) ^ 2 /
          (Real.Gamma (((k₁ : ℝ) - (q : ℝ) ^ (-(k : ℤ)) * x / Real.pi) / q) *
            Real.Gamma (((q : ℝ) ^ (-(k : ℤ)) * x / Real.pi + (k₁ : ℝ)) / q)))
      (∏' k : ℕ, Real.sinc ((q : ℝ) ^ (-(k : ℤ)) * x)) := by
  refine (hasProd_sinc_zpow_real hq x).congr_fun fun k ↦ ?_
  have h := Real.prod_Icc_Gamma_sub_mul_Gamma_add (by omega : 0 < q)
    ((q : ℝ) ^ (-(k : ℤ)) * x / Real.pi)
  rw [mul_div_cancel₀ _ Real.pi_ne_zero] at h
  refine (Finset.prod_congr rfl fun k₁ _ ↦ ?_).trans h
  rw [add_comm ((q : ℝ) ^ (-(k : ℤ)) * x / Real.pi) (k₁ : ℝ)]

/-- For every integer `q ≥ 2` and `x : ℝ`, the real double Gamma product evaluates to
`∏' k : ℕ, Real.sinc (q ^ (-k) * x)`. -/
theorem gammaOuterProd_real {q : ℕ} (hq : 2 ≤ q) (x : ℝ) :
    ∏' k : ℕ, (∏ k₁ ∈ Finset.Icc 1 q,
      Real.Gamma ((k₁ : ℝ) / q) ^ 2 /
        (Real.Gamma (((k₁ : ℝ) - (q : ℝ) ^ (-(k : ℤ)) * x / Real.pi) / q) *
          Real.Gamma (((q : ℝ) ^ (-(k : ℤ)) * x / Real.pi + (k₁ : ℝ)) / q))) =
      ∏' k : ℕ, Real.sinc ((q : ℝ) ^ (-(k : ℤ)) * x) :=
  (gammaOuterProd_hasProd_real hq x).tprod_eq

/-- Integer-indexed `HasProd` evaluation of the real double Gamma product for `2 < q`. -/
theorem gammaOuterProd_int_hasProd_real {q : ℤ} (hq : 2 < q) (x : ℝ) :
    HasProd
      (fun k : ℕ ↦ ∏ k₁ ∈ Finset.Icc (1 : ℤ) q,
        Real.Gamma ((k₁ : ℝ) / q) ^ 2 /
          (Real.Gamma (((k₁ : ℝ) - (q : ℝ) ^ (-(k : ℤ)) * x / Real.pi) / q) *
            Real.Gamma (((q : ℝ) ^ (-(k : ℤ)) * x / Real.pi + (k₁ : ℝ)) / q)))
      (∏' k : ℕ, Real.sinc ((q : ℝ) ^ (-(k : ℤ)) * x)) := by
  have hq_eq : ((q.toNat : ℕ) : ℝ) = (q : ℝ) := by
    exact_mod_cast (Int.toNat_of_nonneg (by omega) : ((q.toNat : ℕ) : ℤ) = q)
  have h := gammaOuterProd_hasProd_real (by omega : 2 ≤ q.toNat) x
  simp_rw [hq_eq] at h
  exact h.congr_fun fun k ↦ prod_Icc_int_eq_nat q (by omega)
    (fun k₁ : ℤ ↦ Real.Gamma ((k₁ : ℝ) / q) ^ 2 /
      (Real.Gamma (((k₁ : ℝ) - (q : ℝ) ^ (-(k : ℤ)) * x / Real.pi) / q) *
        Real.Gamma (((q : ℝ) ^ (-(k : ℤ)) * x / Real.pi + (k₁ : ℝ)) / q)))

/-- Integer-indexed evaluation of the real double Gamma product for `2 < q`. -/
theorem gammaOuterProd_int_real {q : ℤ} (hq : 2 < q) (x : ℝ) :
    ∏' k : ℕ, (∏ k₁ ∈ Finset.Icc (1 : ℤ) q,
      Real.Gamma ((k₁ : ℝ) / q) ^ 2 /
        (Real.Gamma (((k₁ : ℝ) - (q : ℝ) ^ (-(k : ℤ)) * x / Real.pi) / q) *
          Real.Gamma (((q : ℝ) ^ (-(k : ℤ)) * x / Real.pi + (k₁ : ℝ)) / q))) =
      ∏' k : ℕ, Real.sinc ((q : ℝ) ^ (-(k : ℤ)) * x) := by
  have hq_eq : ((q.toNat : ℕ) : ℝ) = (q : ℝ) := by
    exact_mod_cast (Int.toNat_of_nonneg (by omega) : ((q.toNat : ℕ) : ℤ) = q)
  have h := gammaOuterProd_real (by omega : 2 ≤ q.toNat) x
  simp_rw [hq_eq] at h
  rw [← h]
  exact tprod_congr fun k ↦ prod_Icc_int_eq_nat q (by omega)
    (fun k₁ : ℤ ↦ Real.Gamma ((k₁ : ℝ) / q) ^ 2 /
      (Real.Gamma (((k₁ : ℝ) - (q : ℝ) ^ (-(k : ℤ)) * x / Real.pi) / q) *
        Real.Gamma (((q : ℝ) ^ (-(k : ℤ)) * x / Real.pi + (k₁ : ℝ)) / q)))

/-- Counterexample at `q = 3` and `z = π / 2` disproving the printed infinite double Gamma product
identity: the left-hand side evaluates to `∏' k, Real.sinc (π / (2 * 3 ^ k)) ≤ 6 / π ^ 2 < 2 / π`,
whereas `sin (π / 2) / (π / 2) = 2 / π`. -/
theorem not_gammaOuterProd_eq_sin_div :
    ¬ (∀ (q : ℤ), 2 < q → ∀ (z : ℂ), z ≠ 0 →
      (∀ k : ℕ, ∀ k₁ ∈ Finset.Icc (1 : ℤ) q,
        Complex.Gamma (((k₁ : ℂ) - (q : ℂ) ^ (-(k : ℤ)) * z / Real.pi) / q) ≠ 0 ∧
        Complex.Gamma (((q : ℂ) ^ (-(k : ℤ)) * z / Real.pi + (k₁ : ℂ)) / q) ≠ 0) →
      ∏' k : ℕ, (∏ k₁ ∈ Finset.Icc (1 : ℤ) q,
        Complex.Gamma ((k₁ : ℂ) / q) ^ 2 /
          (Complex.Gamma (((k₁ : ℂ) - (q : ℂ) ^ (-(k : ℤ)) * z / Real.pi) / q) *
            Complex.Gamma (((q : ℂ) ^ (-(k : ℤ)) * z / Real.pi + (k₁ : ℂ)) / q))) =
      Complex.sin z / z) := by
  intro h
  have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hz0 : (Real.pi / 2 : ℂ) ≠ 0 := div_ne_zero hpi0 two_ne_zero
  have hnonvanish : ∀ k : ℕ, ∀ k₁ ∈ Finset.Icc (1 : ℤ) 3,
      Complex.Gamma (((k₁ : ℂ) - (3 : ℂ) ^ (-(k : ℤ)) * (Real.pi / 2 : ℂ) / Real.pi) / 3) ≠ 0 ∧
      Complex.Gamma (((3 : ℂ) ^ (-(k : ℤ)) * (Real.pi / 2 : ℂ) / Real.pi + (k₁ : ℂ)) / 3) ≠ 0 := by
    intro k k₁ hk₁; rw [Finset.mem_Icc] at hk₁
    let m : ℕ := k₁.toNat
    have hm_eq : (m : ℂ) = (k₁ : ℂ) := by
      have : ((m : ℕ) : ℤ) = k₁ := by omega
      exact_mod_cast this
    have hnot_int : ∀ n : ℤ, n ≠ 0 →
        (3 : ℂ) ^ (-(k : ℤ)) * (Real.pi / 2 : ℂ) / Real.pi ≠ n := by
      intro n hn heq
      have hre := congrArg Complex.re heq
      have harg_eq : (3 : ℂ) ^ (-(k : ℤ)) * (Real.pi / 2 : ℂ) / Real.pi =
          (((2 * (3 : ℝ) ^ k)⁻¹ : ℝ) : ℂ) := by
        rw [zpow_neg, zpow_natCast]; push_cast; field_simp [hpi0]
      rw [harg_eq, Complex.ofReal_re, Complex.intCast_re] at hre
      have hlt : (2 * (3 : ℝ) ^ k)⁻¹ < 1 := inv_lt_one_of_one_lt₀
        (by have : (1 : ℝ) ≤ (3 : ℝ) ^ k := one_le_pow₀ (by norm_num); linarith)
      rcases lt_or_gt_of_ne hn with hn_neg | hn_pos
      · linarith only [hre, show (n : ℝ) ≤ -1 by exact_mod_cast (by omega : n ≤ -1),
          show (0 : ℝ) < (2 * (3 : ℝ) ^ k)⁻¹ by positivity]
      · linarith only [hre, hlt, show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast (by omega : 1 ≤ n)]
    have hG := Complex.Gamma_sub_div_ne_zero_of_not_int
      (Finset.mem_Icc.mpr ⟨by omega, by omega⟩ : m ∈ Finset.Icc 1 3) hnot_int
    rw [hm_eq, add_comm (k₁ : ℂ), show ((3 : ℕ) : ℂ) = (3 : ℂ) from Nat.cast_ofNat] at hG
    exact hG
  have heq := h 3 (by omega) (Real.pi / 2 : ℂ) hz0 hnonvanish
  rw [gammaOuterProd_int_complex (by omega : (2 : ℤ) < 3) (Real.pi / 2 : ℂ),
    show ((3 : ℤ) : ℂ) = (3 : ℂ) from Int.cast_ofNat 3] at heq
  let f : ℕ → ℝ := fun k ↦ Real.sinc ((3 : ℝ) ^ (-(k : ℤ)) * (Real.pi / 2))
  have hf_prod : HasProd f (∏' k : ℕ, f k) := by
    have hp := hasProd_sinc_zpow_real (by omega : 2 ≤ 3) (Real.pi / 2)
    rw [show ((3 : ℕ) : ℝ) = (3 : ℝ) from Nat.cast_ofNat] at hp
    exact hp
  have hC_eq : ∏' k : ℕ, Complex.sinc ((3 : ℂ) ^ (-(k : ℤ)) * (Real.pi / 2 : ℂ)) =
      ((∏' k : ℕ, f k : ℝ) : ℂ) := by
    have hcast : ∀ s : Finset ℕ,
        ∏ k ∈ s, Complex.sinc ((3 : ℂ) ^ (-(k : ℤ)) * (Real.pi / 2 : ℂ)) =
          ((∏ k ∈ s, f k : ℝ) : ℂ) := fun s ↦ by
      rw [Complex.ofReal_prod]
      exact Finset.prod_congr rfl fun k _ ↦ by simp only [f, ← Complex.sinc_ofReal]; push_cast; rfl
    have hmult := (multipliable_sinc_zpow (by omega : 2 ≤ 3) (Real.pi / 2 : ℂ)).hasProd
    rw [show ((3 : ℕ) : ℂ) = (3 : ℂ) from Nat.cast_ofNat] at hmult
    have hR : HasProd f (∏' k : ℕ, Complex.sinc ((3 : ℂ) ^ (-(k : ℤ)) * (Real.pi / 2 : ℂ))).re :=
      ((Complex.continuous_re.tendsto _).comp hmult).congr fun s ↦ by
        dsimp; rw [hcast s, Complex.ofReal_re]
    have him : (∏' k : ℕ, Complex.sinc ((3 : ℂ) ^ (-(k : ℤ)) * (Real.pi / 2 : ℂ))).im = 0 :=
      tendsto_nhds_unique (((Complex.continuous_im.tendsto _).comp hmult).congr fun s ↦ by
        dsimp; rw [hcast s, Complex.ofReal_im]) tendsto_const_nhds
    exact Complex.ext hR.tprod_eq.symm him
  have hrhs : Complex.sin (Real.pi / 2 : ℂ) / (Real.pi / 2 : ℂ) = ((2 / Real.pi : ℝ) : ℂ) := by
    rw [show Complex.sin (Real.pi / 2 : ℂ) = 1 by simp]; push_cast; ring
  rw [hC_eq, hrhs, Complex.ofReal_inj] at heq
  have hf0 : f 0 = 2 / Real.pi := by
    simp only [f, Nat.cast_zero, neg_zero, zpow_zero, one_mul, Real.sinc_pi_div_two]
  have hf1 : f 1 = 3 / Real.pi := by
    have harg1 : (3 : ℝ) ^ (-(1 : ℕ) : ℤ) * (Real.pi / 2) = Real.pi / 6 := by
      rw [show (-(1 : ℕ) : ℤ) = -1 from rfl, zpow_neg_one]; ring
    simp only [f, harg1, Real.sinc_of_ne_zero (by positivity : Real.pi / 6 ≠ 0),
      Real.sin_pi_div_six]; ring
  have h0 : ∀ k : ℕ, 0 ≤ f (2 + k) := fun k ↦ Real.sinc_nonneg_of_abs_le_pi (by
    rw [abs_of_nonneg (by positivity)]
    have hle1 : (3 : ℝ) ^ (-((2 + k : ℕ) : ℤ)) ≤ 1 := by
      rw [zpow_neg, zpow_natCast]; exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    linarith [Real.pi_pos, mul_le_of_le_one_left (by positivity : 0 ≤ Real.pi / 2) hle1])
  have hle : ∏' k : ℕ, f k ≤ f 0 * f 1 := by
    refine le_of_tendsto ((tendsto_add_atTop_iff_nat 2).mpr hf_prod.tendsto_prod_nat)
      (Eventually.of_forall fun N ↦ ?_)
    rw [add_comm N 2, Finset.prod_range_add, Finset.prod_range_succ, Finset.prod_range_one]
    have htail : ∏ k ∈ Finset.range N, f (2 + k) ≤ 1 := by
      induction N with
      | zero => simp
      | succ n ih =>
        rw [Finset.prod_range_succ]
        exact (mul_le_mul_of_nonneg_left (Real.sinc_le_one _)
          (Finset.prod_nonneg fun k _ ↦ h0 k)).trans (by simpa using ih)
    exact (mul_le_mul_of_nonneg_left htail (by rw [hf0, hf1]; positivity)).trans (mul_one _).le
  rw [hf0, hf1, heq] at hle
  have hlt : (2 / Real.pi) * (3 / Real.pi) < 2 / Real.pi :=
    mul_lt_of_lt_one_right (by positivity) ((div_lt_one Real.pi_pos).mpr Real.pi_gt_three)
  linarith only [hle, hlt]

private lemma multipliable_of_nat_add_one {g : ℕ → ℂ}
    (hg : Multipliable (fun k : ℕ ↦ g (k + 1))) : Multipliable g := by
  refine ⟨g 0 * ∏' k : ℕ, g (k + 1), ?_⟩
  change Tendsto (fun s : Finset ℕ ↦ ∏ k ∈ s, g k) atTop (𝓝 (g 0 * ∏' k : ℕ, g (k + 1)))
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hmul⟩ := Metric.continuousAt_iff.mp
    (continuous_const_mul (g 0)).continuousAt ε hε
  obtain ⟨t₀, ht₀⟩ := Metric.tendsto_atTop.mp hg.hasProd δ hδ
  refine ⟨insert 0 (t₀.image Nat.succ), fun s hs ↦ ?_⟩
  let t : Finset ℕ := (s.erase 0).image Nat.pred
  have ht_sub : t₀ ⊆ t := fun k hk ↦ Finset.mem_image.mpr
    ⟨k + 1, Finset.mem_erase.mpr ⟨Nat.succ_ne_zero k,
      hs (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hk))⟩, rfl⟩
  have hs_eq : s = insert 0 (t.image Nat.succ) := by
    ext k; rcases k with _ | k
    · simp [hs (Finset.mem_insert_self 0 _)]
    · rw [Finset.mem_insert, Finset.mem_image, or_iff_right (Nat.succ_ne_zero k)]
      simp only [Nat.succ_eq_add_one, add_left_inj, exists_eq_right, t, Finset.mem_image,
        Finset.mem_erase]
      exact ⟨fun hk ↦ ⟨k + 1, ⟨Nat.succ_ne_zero k, hk⟩, rfl⟩, fun ⟨m, ⟨hm0, hms⟩, hm⟩ ↦ by
        cases m with | zero => exact absurd rfl hm0 | succ m => cases hm; exact hms⟩
  rw [show ∏ k ∈ s, g k = g 0 * ∏ k ∈ t, g (k + 1) by
    conv_lhs => rw [hs_eq]
    rw [Finset.prod_insert (by simp), Finset.prod_image (fun a _ b _ h ↦ Nat.succ.inj h)]]
  exact hmul (ht₀ t ht_sub)

/-- Repaired telescoping ratio of consecutive Gamma inner blocks: for `2 ≤ q`, `z ≠ 0`, and
`sin (z * q ^ (-k - 1)) ≠ 0` for all `k`, the infinite product of block ratios equals
`sin z / z` (as `HasProd`). -/
theorem gammaRatioSincProd_hasProd_complex {q : ℤ} (hq : 2 ≤ q) {z : ℂ} (hz : z ≠ 0)
    (hsin : ∀ k : ℕ, Complex.sin (z * (q : ℂ) ^ (-(k : ℤ) - 1)) ≠ 0) :
    HasProd
      (fun k : ℕ ↦
        (∏ k₁ ∈ Finset.Icc (1 : ℤ) q,
          Complex.Gamma ((k₁ : ℂ) / q) ^ 2 /
            (Complex.Gamma (((k₁ : ℂ) - (q : ℂ) ^ (-(k : ℤ)) * z / Real.pi) / q) *
              Complex.Gamma (((q : ℂ) ^ (-(k : ℤ)) * z / Real.pi + (k₁ : ℂ)) / q))) /
        (∏ k₁ ∈ Finset.Icc (1 : ℤ) q,
          Complex.Gamma ((k₁ : ℂ) / q) ^ 2 /
            (Complex.Gamma (((k₁ : ℂ) - (q : ℂ) ^ (-(k : ℤ) - 1) * z / Real.pi) / q) *
              Complex.Gamma (((q : ℂ) ^ (-(k : ℤ) - 1) * z / Real.pi + (k₁ : ℂ)) / q))))
      (Complex.sin z / z) := by
  have hq0 : (q : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
  let a : ℕ → ℂ := fun k ↦ Complex.sinc ((q : ℂ) ^ (-(k : ℤ)) * z)
  have hfun_eq :
      (fun k : ℕ ↦
        (∏ k₁ ∈ Finset.Icc (1 : ℤ) q,
          Complex.Gamma ((k₁ : ℂ) / q) ^ 2 /
            (Complex.Gamma (((k₁ : ℂ) - (q : ℂ) ^ (-(k : ℤ)) * z / Real.pi) / q) *
              Complex.Gamma (((q : ℂ) ^ (-(k : ℤ)) * z / Real.pi + (k₁ : ℂ)) / q))) /
        (∏ k₁ ∈ Finset.Icc (1 : ℤ) q,
          Complex.Gamma ((k₁ : ℂ) / q) ^ 2 /
            (Complex.Gamma (((k₁ : ℂ) - (q : ℂ) ^ (-(k : ℤ) - 1) * z / Real.pi) / q) *
              Complex.Gamma (((q : ℂ) ^ (-(k : ℤ) - 1) * z / Real.pi + (k₁ : ℂ)) / q)))) =
        fun k : ℕ ↦ a k / a (k + 1) := by
    ext k
    rw [gammaInnerProd_int_complex (by omega : 0 < q) k z,
      show -(k : ℤ) - 1 = -((k + 1 : ℕ) : ℤ) by omega,
      gammaInnerProd_int_complex (by omega : 0 < q) (k + 1) z]
  rw [hfun_eq]
  have ha_succ_ne : ∀ k : ℕ, a (k + 1) ≠ 0 := fun k ↦ by
    have hexp : -((k + 1 : ℕ) : ℤ) = -(k : ℤ) - 1 := by omega
    rw [show a (k + 1) = Complex.sinc ((q : ℂ) ^ (-((k + 1 : ℕ) : ℤ)) * z) from rfl,
      Complex.sinc_of_ne_zero (mul_ne_zero (zpow_ne_zero _ hq0) hz), hexp,
      mul_comm ((q : ℂ) ^ (-(k : ℤ) - 1)) z]
    exact div_ne_zero (hsin k) (mul_ne_zero hz (zpow_ne_zero _ hq0))
  have hq_eq : ((q.toNat : ℕ) : ℂ) = (q : ℂ) := by
    exact_mod_cast (Int.toNat_of_nonneg (by omega) : ((q.toNat : ℕ) : ℤ) = q)
  have hsum_a : Summable (fun k : ℕ ↦ a k - 1) := by
    simpa [a, hq_eq] using summable_sinc_zpow_sub_one (by omega : 2 ≤ q.toNat) z
  have htend_a : Tendsto a atTop (𝓝 1) := by
    simpa using hsum_a.tendsto_atTop_zero.add_const 1
  have hmult_ratio : Multipliable (fun k : ℕ ↦ a k / a (k + 1)) := by
    refine multipliable_of_nat_add_one ?_
    rw [show (fun k : ℕ ↦ a (k + 1) / a (k + 2)) =
        fun k : ℕ ↦ 1 + (a (k + 1) - a (k + 2)) / a (k + 2) from
      funext fun k ↦ by have hne := ha_succ_ne (k + 1); field_simp [hne]; ring]
    refine Complex.multipliable_one_add_of_summable (Summable.of_norm ?_)
    have htend_inv : Tendsto (fun k : ℕ ↦ ‖(a (k + 2))⁻¹‖) atTop (𝓝 1) := by
      simpa using (((tendsto_add_atTop_iff_nat 2).mpr htend_a).inv₀ one_ne_zero).norm
    obtain ⟨C, hC⟩ := htend_inv.bddAbove_range
    have hC_nonneg : 0 ≤ C := le_trans (norm_nonneg _) (hC ⟨0, rfl⟩)
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      ((((summable_nat_add_iff 1).mpr hsum_a.norm).add
        ((summable_nat_add_iff 2).mpr hsum_a.norm)).mul_left C)
    rw [div_eq_mul_inv, mul_comm, norm_mul]
    have h2 : ‖a (k + 1) - a (k + 2)‖ ≤ ‖a (k + 1) - 1‖ + ‖a (k + 2) - 1‖ := by
      calc ‖a (k + 1) - a (k + 2)‖ = ‖(a (k + 1) - 1) - (a (k + 2) - 1)‖ := by ring_nf
        _ ≤ ‖a (k + 1) - 1‖ + ‖a (k + 2) - 1‖ := norm_sub_le _ _
    exact mul_le_mul (hC ⟨k, rfl⟩) h2 (norm_nonneg _) hC_nonneg
  rw [hmult_ratio.hasProd_iff_tendsto_nat]
  have htele : ∀ m : ℕ, ∏ k ∈ Finset.range (m + 1), a k / a (k + 1) = a 0 / a (m + 1) :=
    fun m ↦ Nat.rec (by simp)
      (fun m ih ↦ by rw [Finset.prod_range_succ, ih, div_mul_div_cancel₀ (ha_succ_ne m)]) m
  have hlim : Tendsto (fun N : ℕ ↦ a 0 / a N) atTop (𝓝 (Complex.sin z / z)) := by
    have ha0 : a 0 = Complex.sin z / z := by simp [a, Complex.sinc_of_ne_zero hz]
    rw [← ha0]
    convert (tendsto_const_nhds (x := a 0)).div htend_a one_ne_zero using 1
    simp
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, N = m + 1 := ⟨N - 1, by omega⟩
  exact (htele m).symm

/-- Repaired telescoping ratio of consecutive Gamma inner blocks on `ℂ` (in `∏'` form). -/
theorem gammaRatioSincProd_complex {q : ℤ} (hq : 2 ≤ q) {z : ℂ} (hz : z ≠ 0)
    (hsin : ∀ k : ℕ, Complex.sin (z * (q : ℂ) ^ (-(k : ℤ) - 1)) ≠ 0) :
    ∏' k : ℕ,
      (∏ k₁ ∈ Finset.Icc (1 : ℤ) q,
        Complex.Gamma ((k₁ : ℂ) / q) ^ 2 /
          (Complex.Gamma (((k₁ : ℂ) - (q : ℂ) ^ (-(k : ℤ)) * z / Real.pi) / q) *
            Complex.Gamma (((q : ℂ) ^ (-(k : ℤ)) * z / Real.pi + (k₁ : ℂ)) / q))) /
      (∏ k₁ ∈ Finset.Icc (1 : ℤ) q,
        Complex.Gamma ((k₁ : ℂ) / q) ^ 2 /
          (Complex.Gamma (((k₁ : ℂ) - (q : ℂ) ^ (-(k : ℤ) - 1) * z / Real.pi) / q) *
            Complex.Gamma (((q : ℂ) ^ (-(k : ℤ) - 1) * z / Real.pi + (k₁ : ℂ)) / q))) =
      Complex.sin z / z :=
  (gammaRatioSincProd_hasProd_complex hq hz hsin).tprod_eq

/-- Repaired telescoping ratio of consecutive Gamma inner blocks on `ℝ` (as `HasProd`). -/
theorem gammaRatioSincProd_hasProd_real {q : ℤ} (hq : 2 ≤ q) {x : ℝ} (hx : x ≠ 0)
    (hsin : ∀ k : ℕ, Real.sin (x * (q : ℝ) ^ (-(k : ℤ) - 1)) ≠ 0) :
    HasProd
      (fun k : ℕ ↦
        (∏ k₁ ∈ Finset.Icc (1 : ℤ) q,
          Real.Gamma ((k₁ : ℝ) / q) ^ 2 /
            (Real.Gamma (((k₁ : ℝ) - (q : ℝ) ^ (-(k : ℤ)) * x / Real.pi) / q) *
              Real.Gamma (((q : ℝ) ^ (-(k : ℤ)) * x / Real.pi + (k₁ : ℝ)) / q))) /
        (∏ k₁ ∈ Finset.Icc (1 : ℤ) q,
          Real.Gamma ((k₁ : ℝ) / q) ^ 2 /
            (Real.Gamma (((k₁ : ℝ) - (q : ℝ) ^ (-(k : ℤ) - 1) * x / Real.pi) / q) *
              Real.Gamma (((q : ℝ) ^ (-(k : ℤ) - 1) * x / Real.pi + (k₁ : ℝ)) / q))))
      (Real.sin x / x) := by
  have hsinC : ∀ k : ℕ, Complex.sin ((x : ℂ) * (q : ℂ) ^ (-(k : ℤ) - 1)) ≠ 0 := fun k ↦ by
    rw [show Complex.sin ((x : ℂ) * (q : ℂ) ^ (-(k : ℤ) - 1)) =
      ((Real.sin (x * (q : ℝ) ^ (-(k : ℤ) - 1)) : ℝ) : ℂ) by push_cast; rfl]
    exact Complex.ofReal_ne_zero.mpr (hsin k)
  have hre := (Complex.continuous_re.tendsto _).comp
    (gammaRatioSincProd_hasProd_complex hq (Complex.ofReal_ne_zero.mpr hx) hsinC)
  rw [show (Complex.sin (x : ℂ) / (x : ℂ)).re = Real.sin x / x by
    rw [show Complex.sin (x : ℂ) / (x : ℂ) = ((Real.sin x / x : ℝ) : ℂ) by push_cast; rfl,
      Complex.ofReal_re]] at hre
  let B_C : ℤ → ℂ := fun m ↦ ∏ k₁ ∈ Finset.Icc (1 : ℤ) q,
    Complex.Gamma ((k₁ : ℂ) / q) ^ 2 /
      (Complex.Gamma (((k₁ : ℂ) - (q : ℂ) ^ m * (x : ℂ) / Real.pi) / q) *
        Complex.Gamma (((q : ℂ) ^ m * (x : ℂ) / Real.pi + (k₁ : ℂ)) / q))
  let B_R : ℤ → ℝ := fun m ↦ ∏ k₁ ∈ Finset.Icc (1 : ℤ) q,
    Real.Gamma ((k₁ : ℝ) / q) ^ 2 /
      (Real.Gamma (((k₁ : ℝ) - (q : ℝ) ^ m * x / Real.pi) / q) *
        Real.Gamma (((q : ℝ) ^ m * x / Real.pi + (k₁ : ℝ)) / q))
  have hinner : ∀ m : ℤ, B_C m = ((B_R m : ℝ) : ℂ) := fun m ↦ by
    dsimp [B_C, B_R]; rw [Complex.ofReal_prod]
    exact Finset.prod_congr rfl fun k₁ _ ↦ by
      push_cast; simp only [← Complex.Gamma_ofReal]; push_cast; rfl
  refine hre.congr fun s ↦ ?_; dsimp
  change (∏ k ∈ s, B_C (-(k : ℤ)) / B_C (-(k : ℤ) - 1)).re =
    ∏ k ∈ s, B_R (-(k : ℤ)) / B_R (-(k : ℤ) - 1)
  rw [show (∏ k ∈ s, B_C (-(k : ℤ)) / B_C (-(k : ℤ) - 1)) =
      ((∏ k ∈ s, B_R (-(k : ℤ)) / B_R (-(k : ℤ) - 1) : ℝ) : ℂ) by
    rw [Complex.ofReal_prod]
    exact Finset.prod_congr rfl fun k _ ↦ by
      rw [hinner (-(k : ℤ)), hinner (-(k : ℤ) - 1), Complex.ofReal_div], Complex.ofReal_re]

/-- Repaired telescoping ratio of consecutive Gamma inner blocks on `ℝ` (in `∏'` form). -/
theorem gammaRatioSincProd_real {q : ℤ} (hq : 2 ≤ q) {x : ℝ} (hx : x ≠ 0)
    (hsin : ∀ k : ℕ, Real.sin (x * (q : ℝ) ^ (-(k : ℤ) - 1)) ≠ 0) :
    ∏' k : ℕ,
      (∏ k₁ ∈ Finset.Icc (1 : ℤ) q,
        Real.Gamma ((k₁ : ℝ) / q) ^ 2 /
          (Real.Gamma (((k₁ : ℝ) - (q : ℝ) ^ (-(k : ℤ)) * x / Real.pi) / q) *
            Real.Gamma (((q : ℝ) ^ (-(k : ℤ)) * x / Real.pi + (k₁ : ℝ)) / q))) /
      (∏ k₁ ∈ Finset.Icc (1 : ℤ) q,
        Real.Gamma ((k₁ : ℝ) / q) ^ 2 /
          (Real.Gamma (((k₁ : ℝ) - (q : ℝ) ^ (-(k : ℤ) - 1) * x / Real.pi) / q) *
            Real.Gamma (((q : ℝ) ^ (-(k : ℤ) - 1) * x / Real.pi + (k₁ : ℝ)) / q))) =
      Real.sin x / x :=
  (gammaRatioSincProd_hasProd_real hq hx hsin).tprod_eq

/-! ### Part 2: Finite Fractional Products (Equations (12)–(14)) -/

/-- Restatement of the generalized telescoping $q$-sine-cosecant product over `ℂ`. -/
theorem genMorrieLaw_restated_complex {q m n : ℤ} (hmn : m ≤ n) (hq : q ≠ 0) {z : ℂ}
    (hsin : Complex.sin (z * (q : ℂ) ^ n) ≠ 0) :
    ∏ k ∈ Finset.Ico m n, (q : ℂ) * Complex.sin (z * (q : ℂ) ^ k) *
      (Complex.sin (z * (q : ℂ) ^ (k + 1)))⁻¹ =
    (q : ℂ) ^ (n - m) * Complex.sin (z * (q : ℂ) ^ m) *
      (Complex.sin (z * (q : ℂ) ^ n))⁻¹ :=
  genMorrieLaw_int_complex hmn hq hsin

/-- Restatement of the generalized telescoping $q$-sine-cosecant product over `ℝ`. -/
theorem genMorrieLaw_restated_real {q m n : ℤ} (hmn : m ≤ n) (hq : q ≠ 0) {x : ℝ}
    (hsin : Real.sin (x * (q : ℝ) ^ n) ≠ 0) :
    ∏ k ∈ Finset.Ico m n, (q : ℝ) * Real.sin (x * (q : ℝ) ^ k) *
      (Real.sin (x * (q : ℝ) ^ (k + 1)))⁻¹ =
    (q : ℝ) ^ (n - m) * Real.sin (x * (q : ℝ) ^ m) *
      (Real.sin (x * (q : ℝ) ^ n))⁻¹ :=
  genMorrieLaw_int_real hmn hq hsin

private lemma prod_Ico_succ_top_int {M : Type*} [CommMonoid M] {m n : ℤ} (hmn : m ≤ n)
    (f : ℤ → M) :
    (∏ k ∈ Finset.Ico m (n + 1), f k) = (∏ k ∈ Finset.Ico m n, f k) * f n := by
  have hIco : Finset.Ico m (n + 1) = insert n (Finset.Ico m n) := by
    ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  rw [hIco, Finset.prod_insert (by simp), mul_comm]

private lemma cscProd_q_exp_eq {F : Type*} [Field F] (q m n : ℤ) (hq : (q : F) ≠ 0) :
    ((n : F) * (q : F) ^ (-n) - m * (q : F) ^ (-m)) +
        (q : F) ^ (-n - 1) * (n * (-q) + n + 1) =
      ((n + 1 : ℤ) : F) * (q : F) ^ (-(n + 1)) - m * (q : F) ^ (-m) := by
  have hexp_n1 : -(n + 1 : ℤ) = -n - 1 := by omega
  have hq_rel : (q : F) ^ (-n) = (q : F) * (q : F) ^ (-n - 1) := by
    have hexp : -n = 1 + (-n - 1) := by omega
    conv_lhs => rw [hexp, zpow_add₀ hq, zpow_one]
  rw [hexp_n1, hq_rel]; push_cast; ring

private lemma cscProd_z_exp_eq {F : Type*} [Field F] (q m n : ℤ) (hq : (q : F) ≠ 0) :
    ((q : F) ^ (-n) - (q : F) ^ (-m)) + (-((q - 1 : F) * (q : F) ^ (-n - 1))) =
      (q : F) ^ (-(n + 1)) - (q : F) ^ (-m) := by
  have hexp_n1 : -(n + 1 : ℤ) = -n - 1 := by omega
  have hq_rel : (q : F) ^ (-n) = (q : F) * (q : F) ^ (-n - 1) := by
    have hexp : -n = 1 + (-n - 1) := by omega
    conv_lhs => rw [hexp, zpow_add₀ hq, zpow_one]
  rw [hexp_n1, hq_rel]; ring

private lemma trig_pos_of_lt_pi_div_two {q m n : ℤ} (hq : 1 ≤ q) (hm : 0 ≤ m)
    {x : ℝ} (hx0 : 0 < x) (hxpi : x * (q : ℝ) ^ n < Real.pi / 2) :
    ∀ k ∈ Finset.Icc m n, 0 < Real.cos (x * (q : ℝ) ^ k) ∧ 0 < Real.sin (x * (q : ℝ) ^ k) := by
  intro k hk; rw [Finset.mem_Icc] at hk
  have hk0 : 0 ≤ k := by omega
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have harg_pos : 0 < x * (q : ℝ) ^ k := mul_pos hx0 (zpow_pos (by linarith) k)
  have hpow_le : (q : ℝ) ^ k ≤ (q : ℝ) ^ n := by
    have hkn : k ≤ n := hk.2
    lift k to ℕ using hk0; lift n to ℕ using (by omega : 0 ≤ n)
    rw [zpow_natCast, zpow_natCast]; exact pow_le_pow_right₀ hq1 (by exact_mod_cast hkn)
  have harg_lt : x * (q : ℝ) ^ k < Real.pi / 2 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hpow_le hx0.le) hxpi
  exact ⟨Real.cos_pos_of_mem_Ioo ⟨by linarith, harg_lt⟩,
    Real.sin_pos_of_pos_of_lt_pi harg_pos (by linarith [Real.pi_pos])⟩

/-- Inductive step over `ℝ` for the repaired finite fractional product: multiplying the right-hand
side at `n` by the `n`-th factor (with `csc`) yields the right-hand side at `n + 1`. -/
theorem finiteFractionalCscProd_step_real {q m n : ℤ} (hq : 0 < q) {z : ℝ} (hz : 0 < z)
    (htrig : ∀ k ∈ Finset.Icc n (n + 1),
      0 < Real.cos (z * (q : ℝ) ^ k) ∧ 0 < Real.sin (z * (q : ℝ) ^ k)) :
    ((q : ℝ) ^ ((n : ℝ) * (q : ℝ) ^ (-n) - m * (q : ℝ) ^ (-m)) *
        z ^ ((q : ℝ) ^ (-n) - (q : ℝ) ^ (-m)) *
        Real.cos (z * (q : ℝ) ^ m) ^ ((q : ℝ) ^ (-m)) *
        Real.tan (z * (q : ℝ) ^ m) ^ ((q : ℝ) ^ (-m)) *
        Real.cos (z * (q : ℝ) ^ n) ^ (-(q : ℝ) ^ (-n)) *
        (Real.cos (z * (q : ℝ) ^ n) / Real.sin (z * (q : ℝ) ^ n)) ^ ((q : ℝ) ^ (-n))) *
      ((q : ℝ) ^ ((q : ℝ) ^ (-n - 1) * (n * (-q) + n + 1)) *
        z ^ (-((q - 1 : ℝ) * (q : ℝ) ^ (-n - 1))) *
        Real.cos (z * (q : ℝ) ^ n) ^ ((q : ℝ) ^ (-n)) *
        Real.tan (z * (q : ℝ) ^ n) ^ ((q : ℝ) ^ (-n)) *
        (Real.sin (z * (q : ℝ) ^ (n + 1)))⁻¹ ^ ((q : ℝ) ^ (-n - 1))) =
    (q : ℝ) ^ (((n + 1 : ℤ) : ℝ) * (q : ℝ) ^ (-(n + 1)) - m * (q : ℝ) ^ (-m)) *
      z ^ ((q : ℝ) ^ (-(n + 1)) - (q : ℝ) ^ (-m)) *
      Real.cos (z * (q : ℝ) ^ m) ^ ((q : ℝ) ^ (-m)) *
      Real.tan (z * (q : ℝ) ^ m) ^ ((q : ℝ) ^ (-m)) *
      Real.cos (z * (q : ℝ) ^ (n + 1)) ^ (-(q : ℝ) ^ (-(n + 1))) *
      (Real.cos (z * (q : ℝ) ^ (n + 1)) /
        Real.sin (z * (q : ℝ) ^ (n + 1))) ^ ((q : ℝ) ^ (-(n + 1))) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Int.cast_pos.mpr hq
  obtain ⟨hcos_n, hsin_n⟩ := htrig n (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
  obtain ⟨hcos_n1, hsin_n1⟩ := htrig (n + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
  have hexp_n1 : -(n + 1 : ℤ) = -n - 1 := by omega
  have hq_pow : (q : ℝ) ^ ((n : ℝ) * (q : ℝ) ^ (-n) - m * (q : ℝ) ^ (-m)) *
      (q : ℝ) ^ ((q : ℝ) ^ (-n - 1) * (n * (-q) + n + 1)) =
      (q : ℝ) ^ (((n + 1 : ℤ) : ℝ) * (q : ℝ) ^ (-(n + 1)) - m * (q : ℝ) ^ (-m)) := by
    rw [← Real.rpow_add hq_pos, cscProd_q_exp_eq q m n hq_pos.ne']
  have hz_pow : z ^ ((q : ℝ) ^ (-n) - (q : ℝ) ^ (-m)) *
      z ^ (-((q - 1 : ℝ) * (q : ℝ) ^ (-n - 1))) =
      z ^ ((q : ℝ) ^ (-(n + 1)) - (q : ℝ) ^ (-m)) := by
    rw [← Real.rpow_add hz, cscProd_z_exp_eq q m n hq_pos.ne']
  have htrig_n :
      (Real.cos (z * (q : ℝ) ^ n) ^ (-(q : ℝ) ^ (-n)) *
          (Real.cos (z * (q : ℝ) ^ n) / Real.sin (z * (q : ℝ) ^ n)) ^ ((q : ℝ) ^ (-n))) *
        (Real.cos (z * (q : ℝ) ^ n) ^ ((q : ℝ) ^ (-n)) *
          Real.tan (z * (q : ℝ) ^ n) ^ ((q : ℝ) ^ (-n))) = 1 := by
    rw [Real.tan_eq_sin_div_cos, Real.div_rpow hcos_n.le hsin_n.le,
      Real.div_rpow hsin_n.le hcos_n.le, Real.rpow_neg hcos_n.le]
    field_simp [(Real.rpow_pos_of_pos hcos_n _).ne', (Real.rpow_pos_of_pos hsin_n _).ne']
  have htrig_n1 :
      (Real.sin (z * (q : ℝ) ^ (n + 1)))⁻¹ ^ ((q : ℝ) ^ (-n - 1)) =
        Real.cos (z * (q : ℝ) ^ (n + 1)) ^ (-(q : ℝ) ^ (-(n + 1))) *
          (Real.cos (z * (q : ℝ) ^ (n + 1)) /
            Real.sin (z * (q : ℝ) ^ (n + 1))) ^ ((q : ℝ) ^ (-(n + 1))) := by
    rw [hexp_n1, Real.inv_rpow hsin_n1.le, Real.div_rpow hcos_n1.le hsin_n1.le,
      Real.rpow_neg hcos_n1.le]
    field_simp [(Real.rpow_pos_of_pos hcos_n1 _).ne']
  calc
    _ = ((q : ℝ) ^ ((n : ℝ) * (q : ℝ) ^ (-n) - m * (q : ℝ) ^ (-m)) *
          (q : ℝ) ^ ((q : ℝ) ^ (-n - 1) * (n * (-q) + n + 1))) *
        (z ^ ((q : ℝ) ^ (-n) - (q : ℝ) ^ (-m)) * z ^ (-((q - 1 : ℝ) * (q : ℝ) ^ (-n - 1)))) *
        Real.cos (z * (q : ℝ) ^ m) ^ ((q : ℝ) ^ (-m)) *
        Real.tan (z * (q : ℝ) ^ m) ^ ((q : ℝ) ^ (-m)) *
        ((Real.cos (z * (q : ℝ) ^ n) ^ (-(q : ℝ) ^ (-n)) *
            (Real.cos (z * (q : ℝ) ^ n) / Real.sin (z * (q : ℝ) ^ n)) ^ ((q : ℝ) ^ (-n))) *
          (Real.cos (z * (q : ℝ) ^ n) ^ ((q : ℝ) ^ (-n)) *
            Real.tan (z * (q : ℝ) ^ n) ^ ((q : ℝ) ^ (-n)))) *
        (Real.sin (z * (q : ℝ) ^ (n + 1)))⁻¹ ^ ((q : ℝ) ^ (-n - 1)) := by ring
    _ = _ := by rw [hq_pow, hz_pow, htrig_n, htrig_n1]; ring

/-- Repaired finite fractional product identity over `ℝ` (with `csc` in place of `cot`), for
`0 < q`, `m ≤ n`, `0 < z`, and positive `cos` and `sin` on `Finset.Icc m n`. -/
theorem finiteFractionalCscProd_real {q m n : ℤ} (hq : 0 < q) (hmn : m ≤ n) {z : ℝ}
    (hz : 0 < z)
    (htrig : ∀ k ∈ Finset.Icc m n,
      0 < Real.cos (z * (q : ℝ) ^ k) ∧ 0 < Real.sin (z * (q : ℝ) ^ k)) :
    ∏ k ∈ Finset.Ico m n,
      (q : ℝ) ^ ((q : ℝ) ^ (-k - 1) * (k * (-q) + k + 1)) *
        z ^ (-((q - 1 : ℝ) * (q : ℝ) ^ (-k - 1))) *
        Real.cos (z * (q : ℝ) ^ k) ^ ((q : ℝ) ^ (-k)) *
        Real.tan (z * (q : ℝ) ^ k) ^ ((q : ℝ) ^ (-k)) *
        (Real.sin (z * (q : ℝ) ^ (k + 1)))⁻¹ ^ ((q : ℝ) ^ (-k - 1)) =
    (q : ℝ) ^ ((n : ℝ) * (q : ℝ) ^ (-n) - m * (q : ℝ) ^ (-m)) *
      z ^ ((q : ℝ) ^ (-n) - (q : ℝ) ^ (-m)) *
      Real.cos (z * (q : ℝ) ^ m) ^ ((q : ℝ) ^ (-m)) *
      Real.tan (z * (q : ℝ) ^ m) ^ ((q : ℝ) ^ (-m)) *
      Real.cos (z * (q : ℝ) ^ n) ^ (-(q : ℝ) ^ (-n)) *
      (Real.cos (z * (q : ℝ) ^ n) / Real.sin (z * (q : ℝ) ^ n)) ^ ((q : ℝ) ^ (-n)) := by
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, n = m + d := ⟨(n - m).toNat, by omega⟩
  induction d with
  | zero =>
    obtain ⟨hcos_m, hsin_m⟩ := htrig m (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
    simp only [CharP.cast_eq_zero, add_zero, Finset.Ico_self, Finset.prod_empty, sub_self,
      Real.rpow_zero, one_mul, Real.tan_eq_sin_div_cos, Real.div_rpow hsin_m.le hcos_m.le,
      Real.div_rpow hcos_m.le hsin_m.le, Real.rpow_neg hcos_m.le]
    field_simp [(Real.rpow_pos_of_pos hcos_m _).ne', (Real.rpow_pos_of_pos hsin_m _).ne']
  | succ d ih =>
    have hmd : m ≤ m + (d : ℤ) := by omega
    have hsucc : m + ((d + 1 : ℕ) : ℤ) = (m + (d : ℤ)) + 1 := by omega
    have hih := ih hmd (fun k hk ↦ htrig k (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1,
      by have := (Finset.mem_Icc.mp hk).2; omega⟩))
    rw [hsucc, prod_Ico_succ_top_int hmd, hih]
    exact finiteFractionalCscProd_step_real hq hz fun k hk ↦ htrig k
      (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hk).1; omega,
        by have := (Finset.mem_Icc.mp hk).2; omega⟩)

/-- Repaired finite fractional product identity over `ℝ` on `(0, π / 2)` when `1 ≤ q`, `0 ≤ m`,
`m ≤ n`, `0 < z`, and `z * q ^ n < π / 2`. -/
theorem finiteFractionalCscProd_real_of_lt_pi_div_two {q m n : ℤ} (hq : 1 ≤ q) (hm : 0 ≤ m)
    (hmn : m ≤ n) {z : ℝ} (hz : 0 < z) (hzpi : z * (q : ℝ) ^ n < Real.pi / 2) :
    ∏ k ∈ Finset.Ico m n,
      (q : ℝ) ^ ((q : ℝ) ^ (-k - 1) * (k * (-q) + k + 1)) *
        z ^ (-((q - 1 : ℝ) * (q : ℝ) ^ (-k - 1))) *
        Real.cos (z * (q : ℝ) ^ k) ^ ((q : ℝ) ^ (-k)) *
        Real.tan (z * (q : ℝ) ^ k) ^ ((q : ℝ) ^ (-k)) *
        (Real.sin (z * (q : ℝ) ^ (k + 1)))⁻¹ ^ ((q : ℝ) ^ (-k - 1)) =
    (q : ℝ) ^ ((n : ℝ) * (q : ℝ) ^ (-n) - m * (q : ℝ) ^ (-m)) *
      z ^ ((q : ℝ) ^ (-n) - (q : ℝ) ^ (-m)) *
      Real.cos (z * (q : ℝ) ^ m) ^ ((q : ℝ) ^ (-m)) *
      Real.tan (z * (q : ℝ) ^ m) ^ ((q : ℝ) ^ (-m)) *
      Real.cos (z * (q : ℝ) ^ n) ^ (-(q : ℝ) ^ (-n)) *
      (Real.cos (z * (q : ℝ) ^ n) / Real.sin (z * (q : ℝ) ^ n)) ^ ((q : ℝ) ^ (-n)) :=
  finiteFractionalCscProd_real (by omega) hmn hz (trig_pos_of_lt_pi_div_two hq hm hz hzpi)

/-- Counterexample at `q = 3, m = 1, n = 2, z = π / 36` disproving the printed finite fractional
product formula with `cot` over `ℝ`. -/
theorem not_finiteFractionalCotProd_real :
    ¬ (∀ (q m n : ℤ), 2 < q → 0 < m → m ≤ n → ∀ (z : ℝ), 0 < z →
      (∀ k ∈ Finset.Icc m n,
        0 < Real.cos (z * (q : ℝ) ^ k) ∧ 0 < Real.sin (z * (q : ℝ) ^ k)) →
      ∏ k ∈ Finset.Ico m n,
        (q : ℝ) ^ ((q : ℝ) ^ (-k - 1) * (k * (-q) + k + 1)) *
          z ^ (-((q - 1 : ℝ) * (q : ℝ) ^ (-k - 1))) *
          Real.cos (z * (q : ℝ) ^ k) ^ ((q : ℝ) ^ (-k)) *
          Real.tan (z * (q : ℝ) ^ k) ^ ((q : ℝ) ^ (-k)) *
          (Real.cos (z * (q : ℝ) ^ (k + 1)) /
            Real.sin (z * (q : ℝ) ^ (k + 1))) ^ ((q : ℝ) ^ (-k - 1)) =
      (q : ℝ) ^ ((n : ℝ) * (q : ℝ) ^ (-n) - m * (q : ℝ) ^ (-m)) *
        z ^ ((q : ℝ) ^ (-n) - (q : ℝ) ^ (-m)) *
        Real.cos (z * (q : ℝ) ^ m) ^ ((q : ℝ) ^ (-m)) *
        Real.tan (z * (q : ℝ) ^ m) ^ ((q : ℝ) ^ (-m)) *
        Real.cos (z * (q : ℝ) ^ n) ^ (-(q : ℝ) ^ (-n)) *
        (Real.cos (z * (q : ℝ) ^ n) / Real.sin (z * (q : ℝ) ^ n)) ^ ((q : ℝ) ^ (-n))) := by
  intro h
  let z : ℝ := Real.pi / 36
  have hz_pos : 0 < z := by positivity
  have hz_pi : z * (3 : ℝ) ^ (2 : ℤ) < Real.pi / 2 := by
    have : z * (3 : ℝ) ^ (2 : ℤ) = Real.pi / 4 := by dsimp [z]; ring
    rw [this]; linarith [Real.pi_pos]
  have htrig := trig_pos_of_lt_pi_div_two (q := 3) (m := 1) (n := 2) (by omega) (by omega)
    hz_pos hz_pi
  have hcot := h 3 1 2 (by omega) (by omega) (by omega) z hz_pos htrig
  have hcsc := finiteFractionalCscProd_real_of_lt_pi_div_two
    (q := 3) (m := 1) (n := 2) (by omega) (by omega) (by omega) hz_pos hz_pi
  have hIco : Finset.Ico (1 : ℤ) 2 = {1} := by decide
  rw [hIco, Finset.prod_singleton] at hcot hcsc
  obtain ⟨hcos2, hsin2⟩ := htrig 2 (by decide)
  rw [show (1 : ℤ) + 1 = 2 from rfl, show -(1 : ℤ) - 1 = -2 from rfl,
    show ((3 : ℤ) : ℝ) ^ (-2 : ℤ) = (1 / 9 : ℝ) by norm_num] at hcot hcsc
  have hdiv_rpow :
      (Real.cos (z * ((3 : ℤ) : ℝ) ^ (2 : ℤ)) /
          Real.sin (z * ((3 : ℤ) : ℝ) ^ (2 : ℤ))) ^ (1 / 9 : ℝ) =
        Real.cos (z * ((3 : ℤ) : ℝ) ^ (2 : ℤ)) ^ (1 / 9 : ℝ) *
          (Real.sin (z * ((3 : ℤ) : ℝ) ^ (2 : ℤ)))⁻¹ ^ (1 / 9 : ℝ) := by
    rw [Real.div_rpow hcos2.le hsin2.le, Real.inv_rpow hsin2.le, div_eq_mul_inv]
  set R := ((3 : ℤ) : ℝ) ^ (((2 : ℤ) : ℝ) * (1 / 9 : ℝ) -
      ((1 : ℤ) : ℝ) * ((3 : ℤ) : ℝ) ^ (-1 : ℤ)) *
    z ^ ((1 / 9 : ℝ) - ((3 : ℤ) : ℝ) ^ (-1 : ℤ)) *
    Real.cos (z * ((3 : ℤ) : ℝ) ^ (1 : ℤ)) ^ (((3 : ℤ) : ℝ) ^ (-1 : ℤ)) *
    Real.tan (z * ((3 : ℤ) : ℝ) ^ (1 : ℤ)) ^ (((3 : ℤ) : ℝ) ^ (-1 : ℤ)) *
    Real.cos (z * ((3 : ℤ) : ℝ) ^ (2 : ℤ)) ^ (-(1 / 9 : ℝ)) *
    (Real.cos (z * ((3 : ℤ) : ℝ) ^ (2 : ℤ)) /
      Real.sin (z * ((3 : ℤ) : ℝ) ^ (2 : ℤ))) ^ (1 / 9 : ℝ)
  have hR_pos : 0 < R := by
    obtain ⟨hcos1, hsin1⟩ := htrig 1 (by decide)
    have htan1 : 0 < Real.tan (z * ((3 : ℤ) : ℝ) ^ (1 : ℤ)) := by
      rw [Real.tan_eq_sin_div_cos]; exact div_pos hsin1 hcos1
    dsimp [R]; positivity
  have hcot' : R * Real.cos (z * ((3 : ℤ) : ℝ) ^ (2 : ℤ)) ^ (1 / 9 : ℝ) = R := by
    calc R * Real.cos (z * ((3 : ℤ) : ℝ) ^ (2 : ℤ)) ^ (1 / 9 : ℝ)
        = (((3 : ℤ) : ℝ) ^ ((1 / 9 : ℝ) * (((1 : ℤ) : ℝ) * -((3 : ℤ) : ℝ) +
              ((1 : ℤ) : ℝ) + 1)) *
            z ^ (-((((3 : ℤ) : ℝ) - 1) * (1 / 9 : ℝ))) *
            Real.cos (z * ((3 : ℤ) : ℝ) ^ (1 : ℤ)) ^ (((3 : ℤ) : ℝ) ^ (-(1 : ℤ))) *
            Real.tan (z * ((3 : ℤ) : ℝ) ^ (1 : ℤ)) ^ (((3 : ℤ) : ℝ) ^ (-(1 : ℤ))) *
            (Real.sin (z * ((3 : ℤ) : ℝ) ^ (2 : ℤ)))⁻¹ ^ (1 / 9 : ℝ)) *
            Real.cos (z * ((3 : ℤ) : ℝ) ^ (2 : ℤ)) ^ (1 / 9 : ℝ) := by rw [← hcsc]
      _ = _ := by rw [hdiv_rpow]; ring
      _ = R := hcot
  have hcos_lt : Real.cos (z * ((3 : ℤ) : ℝ) ^ (2 : ℤ)) < 1 := by
    rw [show z * ((3 : ℤ) : ℝ) ^ (2 : ℤ) = Real.pi / 4 by dsimp [z]; norm_num; ring,
      Real.cos_pi_div_four]
    linarith [Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num : (2 : ℝ) < 2 ^ 2)]
  have hrpow_lt : Real.cos (z * ((3 : ℤ) : ℝ) ^ (2 : ℤ)) ^ (1 / 9 : ℝ) < 1 := by
    simpa using Real.rpow_lt_rpow hcos2.le hcos_lt (by norm_num : (0 : ℝ) < 1 / 9)
  linarith [mul_left_cancel₀ hR_pos.ne' (hcot'.trans (mul_one R).symm)]

private lemma re_pos_ne_zero {u : ℂ} (hu : 0 < u.re) : u ≠ 0 := by
  intro h; rw [h, Complex.zero_re] at hu; exact lt_irrefl 0 hu

private lemma abs_arg_lt_pi_div_two_of_re_pos {u : ℂ} (hu : 0 < u.re) :
    -Real.pi / 2 < Complex.arg u ∧ Complex.arg u < Real.pi / 2 := by
  rcases abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hu)) with ⟨h1, h2⟩
  exact ⟨by linarith, h2⟩

private lemma mul_cpow_of_re_pos {u v : ℂ} (hu : 0 < u.re) (hv : 0 < v.re) (w : ℂ) :
    (u * v) ^ w = u ^ w * v ^ w := by
  obtain ⟨hu1, hu2⟩ := abs_arg_lt_pi_div_two_of_re_pos hu
  obtain ⟨hv1, hv2⟩ := abs_arg_lt_pi_div_two_of_re_pos hv
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero (re_pos_ne_zero hu) (re_pos_ne_zero hv)),
    Complex.cpow_def_of_ne_zero (re_pos_ne_zero hu),
    Complex.cpow_def_of_ne_zero (re_pos_ne_zero hv),
    Complex.log_mul (re_pos_ne_zero hu) (re_pos_ne_zero hv) ⟨by linarith, by linarith⟩,
    add_mul, Complex.exp_add]

private lemma inv_re_pos_of_re_pos {u : ℂ} (hu : 0 < u.re) : 0 < u⁻¹.re := by
  rw [Complex.inv_re]; exact div_pos hu (Complex.normSq_pos.mpr (re_pos_ne_zero hu))

private lemma inv_cpow_of_re_pos {u : ℂ} (hu : 0 < u.re) (w : ℂ) : u⁻¹ ^ w = u ^ (-w) := by
  rw [Complex.inv_cpow u w (by linarith [(abs_arg_lt_pi_div_two_of_re_pos hu).2, Real.pi_pos]),
    Complex.cpow_neg]

private lemma div_cpow_of_re_pos {u v : ℂ} (hu : 0 < u.re) (hv : 0 < v.re) (w : ℂ) :
    (u / v) ^ w = u ^ w / v ^ w := by
  rw [div_eq_mul_inv, mul_cpow_of_re_pos hu (inv_re_pos_of_re_pos hv) w,
    inv_cpow_of_re_pos hv w, Complex.cpow_neg, div_eq_mul_inv]

/-- Inductive step over `ℂ` for the repaired finite fractional product under positive-real-part
branch-cut conditions on `cos` and `sin`. -/
theorem finiteFractionalCscProd_step_complex {q m n : ℤ} (hq : 0 < q) {z : ℂ} (hz : z ≠ 0)
    (htrig : ∀ k ∈ Finset.Icc n (n + 1),
      0 < (Complex.cos (z * (q : ℂ) ^ k)).re ∧ 0 < (Complex.sin (z * (q : ℂ) ^ k)).re) :
    ((q : ℂ) ^ ((n : ℂ) * (q : ℂ) ^ (-n) - m * (q : ℂ) ^ (-m)) *
        z ^ ((q : ℂ) ^ (-n) - (q : ℂ) ^ (-m)) *
        Complex.cos (z * (q : ℂ) ^ m) ^ ((q : ℂ) ^ (-m)) *
        Complex.tan (z * (q : ℂ) ^ m) ^ ((q : ℂ) ^ (-m)) *
        Complex.cos (z * (q : ℂ) ^ n) ^ (-(q : ℂ) ^ (-n)) *
        (Complex.cos (z * (q : ℂ) ^ n) /
          Complex.sin (z * (q : ℂ) ^ n)) ^ ((q : ℂ) ^ (-n))) *
      ((q : ℂ) ^ ((q : ℂ) ^ (-n - 1) * (n * (-q) + n + 1)) *
        z ^ (-((q - 1 : ℂ) * (q : ℂ) ^ (-n - 1))) *
        Complex.cos (z * (q : ℂ) ^ n) ^ ((q : ℂ) ^ (-n)) *
        Complex.tan (z * (q : ℂ) ^ n) ^ ((q : ℂ) ^ (-n)) *
        (Complex.sin (z * (q : ℂ) ^ (n + 1)))⁻¹ ^ ((q : ℂ) ^ (-n - 1))) =
    (q : ℂ) ^ (((n + 1 : ℤ) : ℂ) * (q : ℂ) ^ (-(n + 1)) - m * (q : ℂ) ^ (-m)) *
      z ^ ((q : ℂ) ^ (-(n + 1)) - (q : ℂ) ^ (-m)) *
      Complex.cos (z * (q : ℂ) ^ m) ^ ((q : ℂ) ^ (-m)) *
      Complex.tan (z * (q : ℂ) ^ m) ^ ((q : ℂ) ^ (-m)) *
      Complex.cos (z * (q : ℂ) ^ (n + 1)) ^ (-(q : ℂ) ^ (-(n + 1))) *
      (Complex.cos (z * (q : ℂ) ^ (n + 1)) /
        Complex.sin (z * (q : ℂ) ^ (n + 1))) ^ ((q : ℂ) ^ (-(n + 1))) := by
  have hq0 : (q : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hq.ne'
  obtain ⟨hcos_n, hsin_n⟩ := htrig n (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
  obtain ⟨hcos_n1, hsin_n1⟩ := htrig (n + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
  have hexp_n1 : -(n + 1 : ℤ) = -n - 1 := by omega
  have hq_pow : (q : ℂ) ^ ((n : ℂ) * (q : ℂ) ^ (-n) - m * (q : ℂ) ^ (-m)) *
      (q : ℂ) ^ ((q : ℂ) ^ (-n - 1) * (n * (-q) + n + 1)) =
      (q : ℂ) ^ (((n + 1 : ℤ) : ℂ) * (q : ℂ) ^ (-(n + 1)) - m * (q : ℂ) ^ (-m)) := by
    rw [← Complex.cpow_add _ _ hq0, cscProd_q_exp_eq q m n hq0]
  have hz_pow : z ^ ((q : ℂ) ^ (-n) - (q : ℂ) ^ (-m)) *
      z ^ (-((q - 1 : ℂ) * (q : ℂ) ^ (-n - 1))) =
      z ^ ((q : ℂ) ^ (-(n + 1)) - (q : ℂ) ^ (-m)) := by
    rw [← Complex.cpow_add _ _ hz, cscProd_z_exp_eq q m n hq0]
  have htrig_n :
      (Complex.cos (z * (q : ℂ) ^ n) ^ (-(q : ℂ) ^ (-n)) *
          (Complex.cos (z * (q : ℂ) ^ n) /
            Complex.sin (z * (q : ℂ) ^ n)) ^ ((q : ℂ) ^ (-n))) *
        (Complex.cos (z * (q : ℂ) ^ n) ^ ((q : ℂ) ^ (-n)) *
          Complex.tan (z * (q : ℂ) ^ n) ^ ((q : ℂ) ^ (-n))) = 1 := by
    rw [Complex.tan_eq_sin_div_cos, div_cpow_of_re_pos hcos_n hsin_n,
      div_cpow_of_re_pos hsin_n hcos_n, Complex.cpow_neg]
    field_simp [Complex.cpow_ne_zero_iff.mpr (Or.inl (re_pos_ne_zero hcos_n)),
      Complex.cpow_ne_zero_iff.mpr (Or.inl (re_pos_ne_zero hsin_n))]
  have htrig_n1 :
      (Complex.sin (z * (q : ℂ) ^ (n + 1)))⁻¹ ^ ((q : ℂ) ^ (-n - 1)) =
        Complex.cos (z * (q : ℂ) ^ (n + 1)) ^ (-(q : ℂ) ^ (-(n + 1))) *
          (Complex.cos (z * (q : ℂ) ^ (n + 1)) /
            Complex.sin (z * (q : ℂ) ^ (n + 1))) ^ ((q : ℂ) ^ (-(n + 1))) := by
    rw [hexp_n1, inv_cpow_of_re_pos hsin_n1, div_cpow_of_re_pos hcos_n1 hsin_n1,
      Complex.cpow_neg, Complex.cpow_neg]
    field_simp [Complex.cpow_ne_zero_iff.mpr (Or.inl (re_pos_ne_zero hcos_n1))]
  calc
    _ = ((q : ℂ) ^ ((n : ℂ) * (q : ℂ) ^ (-n) - m * (q : ℂ) ^ (-m)) *
          (q : ℂ) ^ ((q : ℂ) ^ (-n - 1) * (n * (-q) + n + 1))) *
        (z ^ ((q : ℂ) ^ (-n) - (q : ℂ) ^ (-m)) * z ^ (-((q - 1 : ℂ) * (q : ℂ) ^ (-n - 1)))) *
        Complex.cos (z * (q : ℂ) ^ m) ^ ((q : ℂ) ^ (-m)) *
        Complex.tan (z * (q : ℂ) ^ m) ^ ((q : ℂ) ^ (-m)) *
        ((Complex.cos (z * (q : ℂ) ^ n) ^ (-(q : ℂ) ^ (-n)) *
            (Complex.cos (z * (q : ℂ) ^ n) / Complex.sin (z * (q : ℂ) ^ n)) ^ ((q : ℂ) ^ (-n))) *
          (Complex.cos (z * (q : ℂ) ^ n) ^ ((q : ℂ) ^ (-n)) *
            Complex.tan (z * (q : ℂ) ^ n) ^ ((q : ℂ) ^ (-n)))) *
        (Complex.sin (z * (q : ℂ) ^ (n + 1)))⁻¹ ^ ((q : ℂ) ^ (-n - 1)) := by ring
    _ = _ := by rw [hq_pow, hz_pow, htrig_n, htrig_n1]; ring

/-- Repaired finite fractional product identity over `ℂ` (with `csc` in place of `cot`), under
positive-real-part branch-cut hypotheses on `cos (z * q ^ k)` and `sin (z * q ^ k)`. -/
theorem finiteFractionalCscProd_complex {q m n : ℤ} (hq : 0 < q) (hmn : m ≤ n) {z : ℂ}
    (hz : z ≠ 0)
    (htrig : ∀ k ∈ Finset.Icc m n,
      0 < (Complex.cos (z * (q : ℂ) ^ k)).re ∧ 0 < (Complex.sin (z * (q : ℂ) ^ k)).re) :
    ∏ k ∈ Finset.Ico m n,
      (q : ℂ) ^ ((q : ℂ) ^ (-k - 1) * (k * (-q) + k + 1)) *
        z ^ (-((q - 1 : ℂ) * (q : ℂ) ^ (-k - 1))) *
        Complex.cos (z * (q : ℂ) ^ k) ^ ((q : ℂ) ^ (-k)) *
        Complex.tan (z * (q : ℂ) ^ k) ^ ((q : ℂ) ^ (-k)) *
        (Complex.sin (z * (q : ℂ) ^ (k + 1)))⁻¹ ^ ((q : ℂ) ^ (-k - 1)) =
    (q : ℂ) ^ ((n : ℂ) * (q : ℂ) ^ (-n) - m * (q : ℂ) ^ (-m)) *
      z ^ ((q : ℂ) ^ (-n) - (q : ℂ) ^ (-m)) *
      Complex.cos (z * (q : ℂ) ^ m) ^ ((q : ℂ) ^ (-m)) *
      Complex.tan (z * (q : ℂ) ^ m) ^ ((q : ℂ) ^ (-m)) *
      Complex.cos (z * (q : ℂ) ^ n) ^ (-(q : ℂ) ^ (-n)) *
      (Complex.cos (z * (q : ℂ) ^ n) /
        Complex.sin (z * (q : ℂ) ^ n)) ^ ((q : ℂ) ^ (-n)) := by
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, n = m + d := ⟨(n - m).toNat, by omega⟩
  induction d with
  | zero =>
    obtain ⟨hcos_m, hsin_m⟩ := htrig m (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
    simp only [CharP.cast_eq_zero, add_zero, Finset.Ico_self, Finset.prod_empty, sub_self,
      Complex.cpow_zero, one_mul, Complex.tan_eq_sin_div_cos,
      div_cpow_of_re_pos hsin_m hcos_m, div_cpow_of_re_pos hcos_m hsin_m, Complex.cpow_neg]
    field_simp [Complex.cpow_ne_zero_iff.mpr (Or.inl (re_pos_ne_zero hcos_m)),
      Complex.cpow_ne_zero_iff.mpr (Or.inl (re_pos_ne_zero hsin_m))]
  | succ d ih =>
    have hmd : m ≤ m + (d : ℤ) := by omega
    have hsucc : m + ((d + 1 : ℕ) : ℤ) = (m + (d : ℤ)) + 1 := by omega
    have hih := ih hmd (fun k hk ↦ htrig k (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1,
      by have := (Finset.mem_Icc.mp hk).2; omega⟩))
    rw [hsucc, prod_Ico_succ_top_int hmd, hih]
    exact finiteFractionalCscProd_step_complex hq hz fun k hk ↦ htrig k
      (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hk).1; omega,
        by have := (Finset.mem_Icc.mp hk).2; omega⟩)

private lemma cos_sin_re_ofReal (q k : ℤ) (x : ℝ) :
    (Complex.cos ((x : ℂ) * (q : ℂ) ^ k)).re = Real.cos (x * (q : ℝ) ^ k) ∧
      (Complex.sin ((x : ℂ) * (q : ℂ) ^ k)).re = Real.sin (x * (q : ℝ) ^ k) := by
  have hc : Complex.cos ((x : ℂ) * (q : ℂ) ^ k) = ((Real.cos (x * (q : ℝ) ^ k) : ℝ) : ℂ) := by
    push_cast; rfl
  have hs : Complex.sin ((x : ℂ) * (q : ℂ) ^ k) = ((Real.sin (x * (q : ℝ) ^ k) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hc, hs, Complex.ofReal_re, Complex.ofReal_re]; exact ⟨rfl, rfl⟩

/-- Repaired finite fractional product identity over `ℂ` specialized to a positive real argument
`x` with `x * q ^ n < π / 2`. -/
theorem finiteFractionalCscProd_complex_of_real_pos {q m n : ℤ} (hq : 1 ≤ q) (hm : 0 ≤ m)
    (hmn : m ≤ n) {x : ℝ} (hx0 : 0 < x) (hxpi : x * (q : ℝ) ^ n < Real.pi / 2) :
    ∏ k ∈ Finset.Ico m n,
      (q : ℂ) ^ ((q : ℂ) ^ (-k - 1) * (k * (-q) + k + 1)) *
        (x : ℂ) ^ (-((q - 1 : ℂ) * (q : ℂ) ^ (-k - 1))) *
        Complex.cos ((x : ℂ) * (q : ℂ) ^ k) ^ ((q : ℂ) ^ (-k)) *
        Complex.tan ((x : ℂ) * (q : ℂ) ^ k) ^ ((q : ℂ) ^ (-k)) *
        (Complex.sin ((x : ℂ) * (q : ℂ) ^ (k + 1)))⁻¹ ^ ((q : ℂ) ^ (-k - 1)) =
    (q : ℂ) ^ ((n : ℂ) * (q : ℂ) ^ (-n) - m * (q : ℂ) ^ (-m)) *
      (x : ℂ) ^ ((q : ℂ) ^ (-n) - (q : ℂ) ^ (-m)) *
      Complex.cos ((x : ℂ) * (q : ℂ) ^ m) ^ ((q : ℂ) ^ (-m)) *
      Complex.tan ((x : ℂ) * (q : ℂ) ^ m) ^ ((q : ℂ) ^ (-m)) *
      Complex.cos ((x : ℂ) * (q : ℂ) ^ n) ^ (-(q : ℂ) ^ (-n)) *
      (Complex.cos ((x : ℂ) * (q : ℂ) ^ n) /
        Complex.sin ((x : ℂ) * (q : ℂ) ^ n)) ^ ((q : ℂ) ^ (-n)) := by
  refine finiteFractionalCscProd_complex (by omega) hmn (Complex.ofReal_ne_zero.mpr hx0.ne')
    fun k hk ↦ ?_
  rw [(cos_sin_re_ofReal q k x).1, (cos_sin_re_ofReal q k x).2]
  exact trig_pos_of_lt_pi_div_two hq hm hx0 hxpi k hk

/-- Counterexample at `q = 3, m = 1, n = 2, z = π / 36` disproving the printed finite fractional
product formula with `cot` over `ℂ`. -/
theorem not_finiteFractionalCotProd_complex :
    ¬ (∀ (q m n : ℤ), 2 < q → 0 < m → m ≤ n → ∀ (z : ℂ), z ≠ 0 →
      (∀ k ∈ Finset.Icc m n,
        0 < (Complex.cos (z * (q : ℂ) ^ k)).re ∧ 0 < (Complex.sin (z * (q : ℂ) ^ k)).re) →
      ∏ k ∈ Finset.Ico m n,
        (q : ℂ) ^ ((q : ℂ) ^ (-k - 1) * (k * (-q) + k + 1)) *
          z ^ (-((q - 1 : ℂ) * (q : ℂ) ^ (-k - 1))) *
          Complex.cos (z * (q : ℂ) ^ k) ^ ((q : ℂ) ^ (-k)) *
          Complex.tan (z * (q : ℂ) ^ k) ^ ((q : ℂ) ^ (-k)) *
          (Complex.cos (z * (q : ℂ) ^ (k + 1)) /
            Complex.sin (z * (q : ℂ) ^ (k + 1))) ^ ((q : ℂ) ^ (-k - 1)) =
      (q : ℂ) ^ ((n : ℂ) * (q : ℂ) ^ (-n) - m * (q : ℂ) ^ (-m)) *
        z ^ ((q : ℂ) ^ (-n) - (q : ℂ) ^ (-m)) *
        Complex.cos (z * (q : ℂ) ^ m) ^ ((q : ℂ) ^ (-m)) *
        Complex.tan (z * (q : ℂ) ^ m) ^ ((q : ℂ) ^ (-m)) *
        Complex.cos (z * (q : ℂ) ^ n) ^ (-(q : ℂ) ^ (-n)) *
        (Complex.cos (z * (q : ℂ) ^ n) /
          Complex.sin (z * (q : ℂ) ^ n)) ^ ((q : ℂ) ^ (-n))) := by
  intro h
  apply not_finiteFractionalCotProd_real
  intro q m n hq hm hmn x hx htrig
  have hC := h q m n hq hm hmn (x : ℂ) (Complex.ofReal_ne_zero.mpr hx.ne') fun k hk ↦ by
    rw [(cos_sin_re_ofReal q k x).1, (cos_sin_re_ofReal q k x).2]; exact htrig k hk
  have hq0 : (0 : ℝ) ≤ q := by exact_mod_cast (by omega : (0 : ℤ) ≤ q)
  let termC : ℤ → ℂ := fun k ↦
    (q : ℂ) ^ ((q : ℂ) ^ (-k - 1) * (k * (-q) + k + 1)) *
      (x : ℂ) ^ (-((q - 1 : ℂ) * (q : ℂ) ^ (-k - 1))) *
      Complex.cos ((x : ℂ) * (q : ℂ) ^ k) ^ ((q : ℂ) ^ (-k)) *
      Complex.tan ((x : ℂ) * (q : ℂ) ^ k) ^ ((q : ℂ) ^ (-k)) *
      (Complex.cos ((x : ℂ) * (q : ℂ) ^ (k + 1)) /
        Complex.sin ((x : ℂ) * (q : ℂ) ^ (k + 1))) ^ ((q : ℂ) ^ (-k - 1))
  let termR : ℤ → ℝ := fun k ↦
    (q : ℝ) ^ ((q : ℝ) ^ (-k - 1) * (k * (-q) + k + 1)) *
      x ^ (-((q - 1 : ℝ) * (q : ℝ) ^ (-k - 1))) *
      Real.cos (x * (q : ℝ) ^ k) ^ ((q : ℝ) ^ (-k)) *
      Real.tan (x * (q : ℝ) ^ k) ^ ((q : ℝ) ^ (-k)) *
      (Real.cos (x * (q : ℝ) ^ (k + 1)) /
        Real.sin (x * (q : ℝ) ^ (k + 1))) ^ ((q : ℝ) ^ (-k - 1))
  have hcast_term : ∀ k ∈ Finset.Ico m n, termC k = ((termR k : ℝ) : ℂ) := by
    intro k hk; rw [Finset.mem_Ico] at hk
    obtain ⟨hck, hsk⟩ := htrig k (Finset.mem_Icc.mpr ⟨hk.1, by omega⟩)
    obtain ⟨hck1, hsk1⟩ := htrig (k + 1) (Finset.mem_Icc.mpr ⟨by omega, hk.2⟩)
    have htk : 0 ≤ Real.tan (x * (q : ℝ) ^ k) := by
      rw [Real.tan_eq_sin_div_cos]; exact div_nonneg hsk.le hck.le
    dsimp [termC, termR]; symm
    simp only [Complex.ofReal_mul, Complex.ofReal_tan, Complex.ofReal_cpow hq0,
      Complex.ofReal_cpow hx.le, Complex.ofReal_cpow hck.le, Complex.ofReal_cpow htk,
      Complex.ofReal_cpow (div_nonneg hck1.le hsk1.le)]
    push_cast; rfl
  obtain ⟨hcm, hsm⟩ := htrig m (Finset.mem_Icc.mpr ⟨le_rfl, hmn⟩)
  obtain ⟨hcn, hsn⟩ := htrig n (Finset.mem_Icc.mpr ⟨hmn, le_rfl⟩)
  have htm : 0 ≤ Real.tan (x * (q : ℝ) ^ m) := by
    rw [Real.tan_eq_sin_div_cos]; exact div_nonneg hsm.le hcm.le
  have hlhs : (∏ k ∈ Finset.Ico m n, termC k) = ((∏ k ∈ Finset.Ico m n, termR k : ℝ) : ℂ) := by
    rw [Complex.ofReal_prod]; exact Finset.prod_congr rfl hcast_term
  have hrhs :
      (q : ℂ) ^ ((n : ℂ) * (q : ℂ) ^ (-n) - m * (q : ℂ) ^ (-m)) *
        (x : ℂ) ^ ((q : ℂ) ^ (-n) - (q : ℂ) ^ (-m)) *
        Complex.cos ((x : ℂ) * (q : ℂ) ^ m) ^ ((q : ℂ) ^ (-m)) *
        Complex.tan ((x : ℂ) * (q : ℂ) ^ m) ^ ((q : ℂ) ^ (-m)) *
        Complex.cos ((x : ℂ) * (q : ℂ) ^ n) ^ (-(q : ℂ) ^ (-n)) *
        (Complex.cos ((x : ℂ) * (q : ℂ) ^ n) /
          Complex.sin ((x : ℂ) * (q : ℂ) ^ n)) ^ ((q : ℂ) ^ (-n)) =
      (((q : ℝ) ^ ((n : ℝ) * (q : ℝ) ^ (-n) - m * (q : ℝ) ^ (-m)) *
        x ^ ((q : ℝ) ^ (-n) - (q : ℝ) ^ (-m)) *
        Real.cos (x * (q : ℝ) ^ m) ^ ((q : ℝ) ^ (-m)) *
        Real.tan (x * (q : ℝ) ^ m) ^ ((q : ℝ) ^ (-m)) *
        Real.cos (x * (q : ℝ) ^ n) ^ (-(q : ℝ) ^ (-n)) *
        (Real.cos (x * (q : ℝ) ^ n) / Real.sin (x * (q : ℝ) ^ n)) ^ ((q : ℝ) ^ (-n)) : ℝ) : ℂ) := by
    symm
    simp only [Complex.ofReal_mul, Complex.ofReal_tan, Complex.ofReal_cpow hq0,
      Complex.ofReal_cpow hx.le, Complex.ofReal_cpow hcm.le, Complex.ofReal_cpow htm,
      Complex.ofReal_cpow hcn.le, Complex.ofReal_cpow (div_nonneg hcn.le hsn.le)]
    push_cast; rfl
  change (∏ k ∈ Finset.Ico m n, termC k) = _ at hC
  rw [hlhs, hrhs, Complex.ofReal_inj] at hC
  exact hC

/-- Counterexample at `q = 3, m = 1, n = 3, z = π / 12` disproving the unrestricted complex
principal-branch `cpow` version of the finite fractional `csc` product identity, where
`z * 3 ^ 2 = 3 * π / 4` has `cos (3 * π / 4) < 0` and `tan (3 * π / 4) < 0`, introducing a
`exp (2 * π * I / 9)` branch factor on the left-hand side. -/
theorem not_finiteFractionalCscProd_complex_unrestricted :
    ¬ (∀ (q m n : ℤ), 2 < q → 0 < m → m ≤ n → ∀ (z : ℂ), z ≠ 0 →
      (∀ k ∈ Finset.Icc m n,
        Complex.cos (z * (q : ℂ) ^ k) ≠ 0 ∧ Complex.sin (z * (q : ℂ) ^ k) ≠ 0) →
      ∏ k ∈ Finset.Ico m n,
        (q : ℂ) ^ ((q : ℂ) ^ (-k - 1) * (k * (-q) + k + 1)) *
          z ^ (-((q - 1 : ℂ) * (q : ℂ) ^ (-k - 1))) *
          Complex.cos (z * (q : ℂ) ^ k) ^ ((q : ℂ) ^ (-k)) *
          Complex.tan (z * (q : ℂ) ^ k) ^ ((q : ℂ) ^ (-k)) *
          (Complex.sin (z * (q : ℂ) ^ (k + 1)))⁻¹ ^ ((q : ℂ) ^ (-k - 1)) =
      (q : ℂ) ^ ((n : ℂ) * (q : ℂ) ^ (-n) - m * (q : ℂ) ^ (-m)) *
        z ^ ((q : ℂ) ^ (-n) - (q : ℂ) ^ (-m)) *
        Complex.cos (z * (q : ℂ) ^ m) ^ ((q : ℂ) ^ (-m)) *
        Complex.tan (z * (q : ℂ) ^ m) ^ ((q : ℂ) ^ (-m)) *
        Complex.cos (z * (q : ℂ) ^ n) ^ (-(q : ℂ) ^ (-n)) *
        (Complex.cos (z * (q : ℂ) ^ n) /
          Complex.sin (z * (q : ℂ) ^ n)) ^ ((q : ℂ) ^ (-n))) := by
  intro h
  let z : ℂ := (Real.pi / 12 : ℝ)
  have hz0 : z ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have h2neC : ((√2 / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have h2reC : 0 < (((√2 / 2 : ℝ) : ℂ)).re := by rw [Complex.ofReal_re]; positivity
  have hcos1 : Complex.cos (z * (3 : ℂ) ^ (1 : ℤ)) = ((√2 / 2 : ℝ) : ℂ) := by
    rw [show z * (3 : ℂ) ^ (1 : ℤ) = ((Real.pi / 4 : ℝ) : ℂ) by push_cast [z]; ring,
      ← Complex.ofReal_cos, Real.cos_pi_div_four]
  have hsin1 : Complex.sin (z * (3 : ℂ) ^ (1 : ℤ)) = ((√2 / 2 : ℝ) : ℂ) := by
    rw [show z * (3 : ℂ) ^ (1 : ℤ) = ((Real.pi / 4 : ℝ) : ℂ) by push_cast [z]; ring,
      ← Complex.ofReal_sin, Real.sin_pi_div_four]
  have htan1 : Complex.tan (z * (3 : ℂ) ^ (1 : ℤ)) = 1 := by
    rw [Complex.tan_eq_sin_div_cos, hsin1, hcos1, div_self h2neC]
  have hcos2 : Complex.cos (z * (3 : ℂ) ^ (2 : ℤ)) = ((-√2 / 2 : ℝ) : ℂ) := by
    rw [show z * (3 : ℂ) ^ (2 : ℤ) = ((3 * Real.pi / 4 : ℝ) : ℂ) by push_cast [z]; ring,
      ← Complex.ofReal_cos, show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring,
      Real.cos_pi_sub, Real.cos_pi_div_four]; push_cast; ring
  have hsin2 : Complex.sin (z * (3 : ℂ) ^ (2 : ℤ)) = ((√2 / 2 : ℝ) : ℂ) := by
    rw [show z * (3 : ℂ) ^ (2 : ℤ) = ((3 * Real.pi / 4 : ℝ) : ℂ) by push_cast [z]; ring,
      ← Complex.ofReal_sin, show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring,
      Real.sin_pi_sub, Real.sin_pi_div_four]
  have htan2 : Complex.tan (z * (3 : ℂ) ^ (2 : ℤ)) = ((-1 : ℝ) : ℂ) := by
    rw [Complex.tan_eq_sin_div_cos, hsin2, hcos2]; push_cast; field_simp [h2neC]
  have hcos3 : Complex.cos (z * (3 : ℂ) ^ (3 : ℤ)) = ((√2 / 2 : ℝ) : ℂ) := by
    rw [show z * (3 : ℂ) ^ (3 : ℤ) = ((9 * Real.pi / 4 : ℝ) : ℂ) by push_cast [z]; ring,
      ← Complex.ofReal_cos, show 9 * Real.pi / 4 = Real.pi / 4 + 2 * Real.pi by ring,
      Real.cos_add_two_pi, Real.cos_pi_div_four]
  have hsin3 : Complex.sin (z * (3 : ℂ) ^ (3 : ℤ)) = ((√2 / 2 : ℝ) : ℂ) := by
    rw [show z * (3 : ℂ) ^ (3 : ℤ) = ((9 * Real.pi / 4 : ℝ) : ℂ) by push_cast [z]; ring,
      ← Complex.ofReal_sin, show 9 * Real.pi / 4 = Real.pi / 4 + 2 * Real.pi by ring,
      Real.sin_add_two_pi, Real.sin_pi_div_four]
  have hnonzero : ∀ k ∈ Finset.Icc (1 : ℤ) 3,
      Complex.cos (z * (3 : ℂ) ^ k) ≠ 0 ∧ Complex.sin (z * (3 : ℂ) ^ k) ≠ 0 := by
    intro k hk; rw [Finset.mem_Icc] at hk
    rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl
    · rw [hcos1, hsin1]; exact ⟨h2neC, h2neC⟩
    · rw [hcos2, hsin2]
      exact ⟨fun h0 ↦ by
        have hre := congrArg Complex.re h0
        rw [Complex.ofReal_re, Complex.zero_re] at hre
        linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)], h2neC⟩
    · rw [hcos3, hsin3]; exact ⟨h2neC, h2neC⟩
  have heq := h 3 1 3 (by omega) (by omega) (by omega) z hz0 hnonzero
  rw [show Finset.Ico (1 : ℤ) 3 = {1, 2} by decide,
    Finset.prod_insert (by decide), Finset.prod_singleton] at heq
  simp only [show (1 : ℤ) + 1 = 2 from rfl, show (2 : ℤ) + 1 = 3 from rfl,
    show -(1 : ℤ) - 1 = -2 from rfl, show -(2 : ℤ) - 1 = -3 from rfl,
    Int.cast_one, Int.cast_ofNat] at heq
  have hneg_cos2 : ((-√2 / 2 : ℝ) : ℂ) ^ (1 / 9 : ℂ) =
      ((√2 / 2 : ℝ) : ℂ) ^ (1 / 9 : ℂ) * Complex.exp (Real.pi * Complex.I * (1 / 9)) := by
    rw [Complex.ofReal_cpow_of_nonpos (by linarith [Real.sqrt_nonneg 2]) (1 / 9 : ℂ),
      ← Complex.ofReal_neg, show -(-√2 / 2 : ℝ) = √2 / 2 by ring]
  have hneg_tan2 : ((-1 : ℝ) : ℂ) ^ (1 / 9 : ℂ) =
      Complex.exp (Real.pi * Complex.I * (1 / 9)) := by
    rw [Complex.ofReal_cpow_of_nonpos (by norm_num) (1 / 9 : ℂ)]; simp
  rw [hcos1, htan1, hsin2, hcos2, htan2, hcos3, hsin3, div_self h2neC,
    show (3 : ℂ) ^ (-1 : ℤ) = (1 / 3 : ℂ) by rw [zpow_neg, zpow_one]; norm_num,
    show (3 : ℂ) ^ (-2 : ℤ) = (1 / 9 : ℂ) by rw [zpow_neg]; norm_num,
    show (3 : ℂ) ^ (-3 : ℤ) = (1 / 27 : ℂ) by rw [zpow_neg]; norm_num,
    Complex.one_cpow, Complex.one_cpow, hneg_cos2, hneg_tan2,
    inv_cpow_of_re_pos h2reC, inv_cpow_of_re_pos h2reC] at heq
  let P : ℂ := (3 : ℂ) ^ (-(2 / 9 : ℂ)) * z ^ (-(8 / 27 : ℂ)) *
    ((√2 / 2 : ℝ) : ℂ) ^ (1 / 3 : ℂ) * ((√2 / 2 : ℝ) : ℂ) ^ (-(1 / 27 : ℂ))
  have hcpow_ne : ∀ {u : ℂ}, u ≠ 0 → ∀ w : ℂ, u ^ w ≠ 0 :=
    fun hu _ ↦ Complex.cpow_ne_zero_iff.mpr (Or.inl hu)
  have hP_ne : P ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero
    (hcpow_ne (by norm_num) _) (hcpow_ne hz0 _)) (hcpow_ne h2neC _)) (hcpow_ne h2neC _)
  have hL :
      ((3 : ℂ) ^ ((1 / 9 : ℂ) * (1 * -3 + 1 + 1)) * z ^ (-((3 - 1 : ℂ) * (1 / 9 : ℂ))) *
        ((√2 / 2 : ℝ) : ℂ) ^ (1 / 3 : ℂ) * 1 * ((√2 / 2 : ℝ) : ℂ) ^ (-(1 / 9 : ℂ))) *
      ((3 : ℂ) ^ ((1 / 27 : ℂ) * (2 * -3 + 2 + 1)) * z ^ (-((3 - 1 : ℂ) * (1 / 27 : ℂ))) *
        (((√2 / 2 : ℝ) : ℂ) ^ (1 / 9 : ℂ) * Complex.exp (Real.pi * Complex.I * (1 / 9))) *
        Complex.exp (Real.pi * Complex.I * (1 / 9)) * ((√2 / 2 : ℝ) : ℂ) ^ (-(1 / 27 : ℂ))) =
      P * Complex.exp (2 * Real.pi * Complex.I / 9) := by
    calc _ = ((3 : ℂ) ^ ((1 / 9 : ℂ) * (1 * -3 + 1 + 1)) *
          (3 : ℂ) ^ ((1 / 27 : ℂ) * (2 * -3 + 2 + 1))) *
        (z ^ (-((3 - 1 : ℂ) * (1 / 9 : ℂ))) * z ^ (-((3 - 1 : ℂ) * (1 / 27 : ℂ)))) *
        ((√2 / 2 : ℝ) : ℂ) ^ (1 / 3 : ℂ) *
        (((√2 / 2 : ℝ) : ℂ) ^ (-(1 / 9 : ℂ)) * ((√2 / 2 : ℝ) : ℂ) ^ (1 / 9 : ℂ)) *
        ((√2 / 2 : ℝ) : ℂ) ^ (-(1 / 27 : ℂ)) *
        (Complex.exp (Real.pi * Complex.I * (1 / 9)) *
          Complex.exp (Real.pi * Complex.I * (1 / 9))) := by ring
      _ = _ := by
        have hqL : (1 / 9 : ℂ) * (1 * -3 + 1 + 1) + (1 / 27 : ℂ) * (2 * -3 + 2 + 1) =
            -(2 / 9 : ℂ) := by ring
        have hzL : -((3 - 1 : ℂ) * (1 / 9 : ℂ)) + -((3 - 1 : ℂ) * (1 / 27 : ℂ)) =
            -(8 / 27 : ℂ) := by ring
        rw [← Complex.cpow_add _ _ (by norm_num), hqL, ← Complex.cpow_add _ _ hz0, hzL,
          ← Complex.cpow_add _ _ h2neC, neg_add_cancel, Complex.cpow_zero, ← Complex.exp_add,
          show Real.pi * Complex.I * (1 / 9) + Real.pi * Complex.I * (1 / 9) =
            2 * Real.pi * Complex.I / 9 by ring]
        dsimp [P]; ring
  have hR :
      (3 : ℂ) ^ (3 * (1 / 27 : ℂ) - 1 * (1 / 3 : ℂ)) * z ^ ((1 / 27 : ℂ) - (1 / 3 : ℂ)) *
        ((√2 / 2 : ℝ) : ℂ) ^ (1 / 3 : ℂ) * 1 * ((√2 / 2 : ℝ) : ℂ) ^ (-(1 / 27 : ℂ)) * 1 = P := by
    rw [show 3 * (1 / 27 : ℂ) - 1 * (1 / 3 : ℂ) = -(2 / 9 : ℂ) by ring,
      show (1 / 27 : ℂ) - (1 / 3 : ℂ) = -(8 / 27 : ℂ) by ring]
    dsimp [P]; ring
  have hexp_one : Complex.exp (2 * Real.pi * Complex.I / 9) = 1 :=
    mul_left_cancel₀ hP_ne ((hL.symm.trans (heq.trans hR)).trans (mul_one P).symm)
  have hcos_one : Real.cos (2 * Real.pi / 9) = 1 := by
    have hre := congrArg Complex.re hexp_one
    rw [show 2 * (Real.pi : ℂ) * Complex.I / 9 = ((2 * Real.pi / 9 : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_mul_I] at hre
    simp only [Complex.add_re, ← Complex.ofReal_cos, Complex.ofReal_re, Complex.mul_re,
      ← Complex.ofReal_sin, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one,
      sub_self, add_zero, Complex.one_re] at hre
    exact hre
  have hlt : Real.cos (2 * Real.pi / 9) < 1 := by
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
      ⟨by positivity, by linarith [Real.pi_pos]⟩ (by positivity)
  linarith

/-! ### Part 3: Example 1 (Table 1) — All Four Radical Evaluations -/

/-- Leading `k = 0` factor at `q = 4` in the nested-radical infinite product evaluations. -/
noncomputable def table1LeadingFactor (w : ℝ) : ℝ :=
  (4 : ℝ) ^ (-4 : ℤ) * w ^ 3 * Real.cos (w / 4) ^ (-4 : ℤ) * Real.cos w *
    Real.tan (w / 4) ^ (-4 : ℤ) * Real.tan w

/-- Definitional unfolding of `table1LeadingFactor`. -/
@[simp]
theorem table1LeadingFactor_def (w : ℝ) :
    table1LeadingFactor w =
      (4 : ℝ) ^ (-4 : ℤ) * w ^ 3 * Real.cos (w / 4) ^ (-4 : ℤ) * Real.cos w *
        Real.tan (w / 4) ^ (-4 : ℤ) * Real.tan w := rfl

/-- Simplified sine form of `table1LeadingFactor w` away from cosine zeros. -/
theorem table1LeadingFactor_eq {w : ℝ} (hc4 : Real.cos (w / 4) ≠ 0) (hc : Real.cos w ≠ 0) :
    table1LeadingFactor w =
      (4 : ℝ) ^ (-4 : ℤ) * w ^ 3 * Real.sin (w / 4) ^ (-4 : ℤ) * Real.sin w := by
  rw [table1LeadingFactor_def, Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, div_zpow]
  field_simp [zpow_ne_zero (-4) hc4, hc]

private lemma sub_sqrt_nonneg {x : ℝ} (hx : x ≤ 4) : 0 ≤ 2 - √x := by
  linarith [Real.sqrt_le_iff.mpr ⟨by norm_num, (by linarith : x ≤ 2 ^ 2)⟩]

private lemma two_sub_sqrt_two_nonneg : 0 ≤ 2 - √2 := sub_sqrt_nonneg (by norm_num)
private lemma two_sub_sqrt_add_two_nonneg : 0 ≤ 2 - √(√2 + 2) :=
  sub_sqrt_nonneg (by linarith [two_sub_sqrt_two_nonneg])
private lemma two_sub_sqrt_nested_nonneg : 0 ≤ 2 - √(√(√2 + 2) + 2) :=
  sub_sqrt_nonneg (by linarith [two_sub_sqrt_add_two_nonneg])

private lemma sin_eq_sqrt_half {θ c : ℝ} (h0 : 0 ≤ θ) (hpi : θ ≤ Real.pi)
    (hc : 0 ≤ 2 - c) (hcos : Real.cos (2 * θ) = c / 2) :
    Real.sin θ = √(2 - c) / 2 := by
  refine (sq_eq_sq₀ (Real.sin_nonneg_of_nonneg_of_le_pi h0 hpi) (by positivity)).mp ?_
  have h2 : Real.cos (2 * θ) = 1 - 2 * Real.sin θ ^ 2 := by
    rw [Real.cos_two_mul, Real.cos_sq']; ring
  rw [hcos] at h2; rw [div_pow, Real.sq_sqrt hc]; linarith

private lemma cos_eq_sqrt_half {θ c : ℝ} (h0 : -(Real.pi / 2) ≤ θ) (hpi : θ ≤ Real.pi / 2)
    (hc : 0 ≤ c + 2) (hcos : Real.cos (2 * θ) = c / 2) :
    Real.cos θ = √(c + 2) / 2 := by
  refine (sq_eq_sq₀ (Real.cos_nonneg_of_mem_Icc ⟨h0, hpi⟩) (by positivity)).mp ?_
  have h2 := Real.cos_two_mul θ
  rw [hcos] at h2; rw [div_pow, Real.sq_sqrt hc]; linarith

private lemma sin_pi_div_eight_eq : Real.sin (Real.pi / 8) = √(2 - √2) / 2 :=
  sin_eq_sqrt_half (by positivity) (by linarith [Real.pi_pos]) two_sub_sqrt_two_nonneg
    (by rw [show 2 * (Real.pi / 8) = Real.pi / 4 by ring, Real.cos_pi_div_four])
private lemma cos_pi_div_eight_eq : Real.cos (Real.pi / 8) = √(√2 + 2) / 2 :=
  cos_eq_sqrt_half (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) (by positivity)
    (by rw [show 2 * (Real.pi / 8) = Real.pi / 4 by ring, Real.cos_pi_div_four])
private lemma sin_pi_div_sixteen_eq : Real.sin (Real.pi / 16) = √(2 - √(√2 + 2)) / 2 :=
  sin_eq_sqrt_half (by positivity) (by linarith [Real.pi_pos]) two_sub_sqrt_add_two_nonneg
    (by rw [show 2 * (Real.pi / 16) = Real.pi / 8 by ring, cos_pi_div_eight_eq])
private lemma cos_pi_div_sixteen_eq : Real.cos (Real.pi / 16) = √(√(√2 + 2) + 2) / 2 :=
  cos_eq_sqrt_half (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) (by positivity)
    (by rw [show 2 * (Real.pi / 16) = Real.pi / 8 by ring, cos_pi_div_eight_eq])
private lemma sin_pi_div_thirty_two_eq :
    Real.sin (Real.pi / 32) = √(2 - √(√(√2 + 2) + 2)) / 2 :=
  sin_eq_sqrt_half (by positivity) (by linarith [Real.pi_pos]) two_sub_sqrt_nested_nonneg
    (by rw [show 2 * (Real.pi / 32) = Real.pi / 16 by ring, cos_pi_div_sixteen_eq])

private lemma sin_pi_div_ten_eq : Real.sin (Real.pi / 10) = (√5 - 1) / 4 := by
  set θ : ℝ := Real.pi / 10
  set s : ℝ := Real.sin θ
  set c : ℝ := Real.cos θ
  have hc_pos : 0 < c := Real.cos_pos_of_mem_Ioo
    ⟨by dsimp [θ]; linarith [Real.pi_pos], by dsimp [θ]; linarith [Real.pi_pos]⟩
  have hcomp : Real.sin (2 * θ) = Real.cos (3 * θ) := by
    rw [show 3 * θ = Real.pi / 2 - 2 * θ by dsimp [θ]; ring, Real.cos_pi_div_two_sub]
  have hcos3 : Real.cos (3 * θ) = c * (1 - 4 * s ^ 2) := by
    rw [show 3 * θ = 2 * θ + θ by ring, Real.cos_add, Real.cos_two_mul θ, Real.cos_sq' θ,
      Real.sin_two_mul θ]; ring
  have hquad : 2 * s = 1 - 4 * s ^ 2 := mul_left_cancel₀ hc_pos.ne'
    (by calc c * (2 * s) = Real.sin (2 * θ) := by rw [Real.sin_two_mul θ]; ring
      _ = Real.cos (3 * θ) := hcomp
      _ = c * (1 - 4 * s ^ 2) := hcos3)
  have hsq : (4 * s + 1) ^ 2 = √5 ^ 2 := by
    rw [Real.sq_sqrt (by norm_num)]; linear_combination 4 * hquad
  have hs_pos : 0 < s := Real.sin_pos_of_pos_of_lt_pi
    (by dsimp [θ]; positivity) (by dsimp [θ]; linarith [Real.pi_pos])
  linarith [(sq_eq_sq₀ (by linarith [hs_pos]) (by positivity)).mp hsq]

private lemma cos_pi_div_ten_eq : Real.cos (Real.pi / 10) = √((√5 + 5) / 8) := by
  refine (sq_eq_sq₀ (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],
    by linarith [Real.pi_pos]⟩) (by positivity)).mp ?_
  have hid := Real.cos_sq' (Real.pi / 10)
  rw [sin_pi_div_ten_eq] at hid
  rw [Real.sq_sqrt (by positivity), hid]
  linear_combination -1 / 16 * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)

private lemma sqrt_two_sub_sqrt_two_mul_add_one :
    √(2 - √2) * (√2 + 1) = √(√2 + 2) := by
  refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
  rw [mul_pow, Real.sq_sqrt two_sub_sqrt_two_nonneg, Real.sq_sqrt (by positivity)]
  linear_combination -√2 * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)

private lemma sqrt_two_sub_one_mul_sqrt_three_mul :
    (√2 - 1) * √(3 * (√2 + 2)) = √3 * √(2 - √2) := by
  have h21 : 0 ≤ √2 - 1 := by linarith [Real.one_le_sqrt.mpr (by norm_num : (1 : ℝ) ≤ 2)]
  refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by norm_num),
    Real.sq_sqrt two_sub_sqrt_two_nonneg]
  have h2sq : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  ring_nf
  rw [show √2 ^ 3 = 2 * √2 by rw [pow_succ, h2sq, mul_comm]]; ring

private lemma sqrt_two_sub_one_mul_sqrt_half_prod :
    (√2 - 1) * √((1 / 2 : ℝ) * (√2 + 2) * (√5 + 5)) =
      2 * √(2 - √2) * √((√5 + 5) / 8) := by
  have h21 : 0 ≤ √2 - 1 := by linarith [Real.one_le_sqrt.mpr (by norm_num : (1 : ℝ) ≤ 2)]
  refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
  rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity),
    Real.sq_sqrt two_sub_sqrt_two_nonneg, Real.sq_sqrt (by positivity)]
  ring_nf
  rw [show √2 ^ 3 = 2 * √2 by rw [pow_succ, Real.sq_sqrt (by norm_num), mul_comm]]
  ring

private lemma cos_pi_div_ne_zero {n : ℕ} (hn : 3 ≤ n) : Real.cos (Real.pi / n) ≠ 0 :=
  (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, show (0 : ℝ) < Real.pi / n by positivity],
    div_lt_div_of_pos_left Real.pi_pos (by norm_num) (by exact_mod_cast (by omega : 2 < n))⟩).ne'

private lemma table1LeadingFactor_pi_div {n : ℕ} (hn : 3 ≤ n) :
    table1LeadingFactor (Real.pi / n) =
      (Real.pi / n) ^ 3 / (256 * Real.sin (Real.pi / (4 * n : ℕ)) ^ 4) *
        Real.sin (Real.pi / n) := by
  have hdiv : (Real.pi / (n : ℝ)) / 4 = Real.pi / ((4 * n : ℕ) : ℝ) := by push_cast; ring
  rw [table1LeadingFactor_eq (by rw [hdiv]; exact cos_pi_div_ne_zero (by omega))
      (cos_pi_div_ne_zero hn), hdiv, show (4 : ℝ) ^ (-4 : ℤ) = 1 / 256 by norm_num,
    show Real.sin (Real.pi / (4 * n : ℕ)) ^ (-4 : ℤ) =
      (Real.sin (Real.pi / (4 * n : ℕ)) ^ 4)⁻¹ by
      rw [show (-4 : ℤ) = -((4 : ℕ) : ℤ) by decide, zpow_neg, zpow_natCast]]
  ring

/-- Nested-radical evaluation of `table1LeadingFactor` at `w = π / 8` (`n = 4`). -/
theorem table1_row1_col1 :
    table1LeadingFactor (Real.pi / 8) =
      √(2 - √2) * Real.pi ^ 3 / (16384 * (2 - √(√(√2 + 2) + 2)) ^ 2) := by
  rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, table1LeadingFactor_pi_div (by omega),
    show ((4 * 8 : ℕ) : ℝ) = 32 by norm_num, show ((8 : ℕ) : ℝ) = 8 by norm_num,
    sin_pi_div_thirty_two_eq, sin_pi_div_eight_eq, div_pow, div_pow,
    show √(2 - √(√(√2 + 2) + 2)) ^ 4 = (2 - √(√(√2 + 2) + 2)) ^ 2 by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt two_sub_sqrt_nested_nonneg]]
  ring_nf
  rw [mul_right_comm _ _ √(2 - √2), mul_assoc,
    show (1 / 1024 : ℝ) = (1024 : ℝ)⁻¹ by norm_num, ← mul_inv]
  congr 2; ring

/-- Nested-radical evaluation of the `z` parameter `2 * n * sin (π / (2 * n)) / π` at `n = 4`. -/
theorem table1_row1_col2 :
    2 * (4 : ℝ) * Real.sin (Real.pi / (2 * 4)) / Real.pi = 4 * √(2 - √2) / Real.pi := by
  rw [show Real.pi / (2 * 4) = Real.pi / 8 by ring, sin_pi_div_eight_eq]; ring

/-- Nested-radical evaluation of `table1LeadingFactor` at `w = π / 10` (`n = 5`). -/
theorem table1_row2_col1 :
    table1LeadingFactor (Real.pi / 10) =
      √((1 - 2 / √5) * (√5 / 8 + 5 / 8)) * Real.pi ^ 3 /
        (256000 * ((1 / 4 : ℝ) * (√2 - 1) * √((1 / 2 : ℝ) * (√2 + 2) * (√5 + 5)) -
          (1 / 8 : ℝ) * √(2 - √2) * (√2 + 1) * (√5 - 1)) ^ 4) := by
  have hnum : √((1 - 2 / √5) * (√5 / 8 + 5 / 8)) = (√5 - 1) / 4 := by
    have h1 : 0 ≤ 1 - 2 / √5 := by
      rw [sub_nonneg, div_le_one (by positivity)]; exact Real.le_sqrt_of_sq_le (by norm_num)
    refine (sq_eq_sq₀ (by positivity)
      (by linarith [Real.one_le_sqrt.mpr (by norm_num : (1 : ℝ) ≤ 5)])).mp ?_
    rw [Real.sq_sqrt (by positivity)]
    have h5sq : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    field_simp [show √5 ≠ 0 by positivity]; ring_nf
    rw [show √5 ^ 3 = 5 * √5 by rw [pow_succ, h5sq, mul_comm], h5sq]; ring
  have hsin40 : Real.sin (Real.pi / 40) =
      (1 / 4 : ℝ) * (√2 - 1) * √((1 / 2 : ℝ) * (√2 + 2) * (√5 + 5)) -
        (1 / 8 : ℝ) * √(2 - √2) * (√2 + 1) * (√5 - 1) := by
    rw [show Real.pi / 40 = Real.pi / 8 - Real.pi / 10 by ring, Real.sin_sub,
      sin_pi_div_eight_eq, cos_pi_div_ten_eq, cos_pi_div_eight_eq, sin_pi_div_ten_eq,
      mul_assoc (1 / 4 : ℝ), sqrt_two_sub_one_mul_sqrt_half_prod,
      mul_assoc (1 / 8 : ℝ), sqrt_two_sub_sqrt_two_mul_add_one]; ring
  rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, table1LeadingFactor_pi_div (by omega),
    show ((4 * 10 : ℕ) : ℝ) = 40 by norm_num, show ((10 : ℕ) : ℝ) = 10 by norm_num,
    sin_pi_div_ten_eq, hnum, ← hsin40]; ring

/-- Nested-radical evaluation of the `z` parameter `2 * n * sin (π / (2 * n)) / π` at `n = 5`. -/
theorem table1_row2_col2 :
    2 * (5 : ℝ) * Real.sin (Real.pi / (2 * 5)) / Real.pi = 5 * (√5 - 1) / (2 * Real.pi) := by
  rw [show Real.pi / (2 * 5) = Real.pi / 10 by ring, sin_pi_div_ten_eq]; ring

/-- Nested-radical evaluation of `table1LeadingFactor` at `w = π / 4` (`n = 2`). -/
theorem table1_row3_col1 :
    table1LeadingFactor (Real.pi / 4) =
      Real.pi ^ 3 / (1024 * √2 * (2 - √(√2 + 2)) ^ 2) := by
  rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, table1LeadingFactor_pi_div (by omega),
    show ((4 * 4 : ℕ) : ℝ) = 16 by norm_num, show ((4 : ℕ) : ℝ) = 4 by norm_num,
    sin_pi_div_sixteen_eq, Real.sin_pi_div_four, div_pow, div_pow,
    show √(2 - √(√2 + 2)) ^ 4 = (2 - √(√2 + 2)) ^ 2 by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt two_sub_sqrt_add_two_nonneg]]
  field_simp [show √2 ≠ 0 by positivity]; rw [Real.sq_sqrt (by norm_num)]; ring

/-- Nested-radical evaluation of the `z` parameter `2 * n * sin (π / (2 * n)) / π` at `n = 2`. -/
theorem table1_row3_col2 :
    2 * (2 : ℝ) * Real.sin (Real.pi / (2 * 2)) / Real.pi = 2 * √2 / Real.pi := by
  rw [show Real.pi / (2 * 2) = Real.pi / 4 by ring, Real.sin_pi_div_four]; ring

/-- Nested-radical evaluation of `table1LeadingFactor` at `w = π / 6` (`n = 3`). -/
theorem table1_row4_col1 :
    table1LeadingFactor (Real.pi / 6) =
      Real.pi ^ 3 /
        (110592 * ((1 / 4 : ℝ) * √(2 - √2) * (√2 + 1) -
          (1 / 4 : ℝ) * (√2 - 1) * √(3 * (√2 + 2))) ^ 4) := by
  have hsin24 : Real.sin (Real.pi / 24) =
      (1 / 4 : ℝ) * √(2 - √2) * (√2 + 1) - (1 / 4 : ℝ) * (√2 - 1) * √(3 * (√2 + 2)) := by
    rw [show Real.pi / 24 = Real.pi / 6 - Real.pi / 8 by ring, Real.sin_sub,
      Real.sin_pi_div_six, cos_pi_div_eight_eq, Real.cos_pi_div_six, sin_pi_div_eight_eq,
      mul_assoc (1 / 4 : ℝ), sqrt_two_sub_sqrt_two_mul_add_one,
      mul_assoc (1 / 4 : ℝ), sqrt_two_sub_one_mul_sqrt_three_mul]; ring
  rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, table1LeadingFactor_pi_div (by omega),
    show ((4 * 6 : ℕ) : ℝ) = 24 by norm_num, show ((6 : ℕ) : ℝ) = 6 by norm_num,
    Real.sin_pi_div_six, ← hsin24]; ring

/-- Nested-radical evaluation of the `z` parameter `2 * n * sin (π / (2 * n)) / π` at `n = 3`. -/
theorem table1_row4_col2 :
    2 * (3 : ℝ) * Real.sin (Real.pi / (2 * 3)) / Real.pi = 3 / Real.pi := by
  rw [show Real.pi / (2 * 3) = Real.pi / 6 by ring, Real.sin_pi_div_six]; ring

end Papers.arxiv_2403_09698
