module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melvyn B. Nathanson, David A. Ross, "Linear
   equations and multiplicative polynomial equations in infinitely many variables",
   arXiv:2405.01766, https://arxiv.org/abs/2405.01766, DOI:
   https://doi.org/10.1080/00927872.2024.2438729. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Papers.arxiv_2405_01766.Compactness

import Mathlib.Analysis.PSeriesComplex
import Mathlib.NumberTheory.LSeries.Dirichlet

/-!
# Linear Equations and Multiplicative Polynomials: Application to Dirichlet Series

This module formalizes Section 5 (Dirichlet multiplicative polynomials and Dirichlet series
interpolation in infinitely many variables) of Melvyn B. Nathanson and David A. Ross, *Linear
equations and multiplicative polynomial equations in infinitely many variables*
(`arxiv-2405.01766`), together with intended-domain joint non-vacuity witnesses built from
finite-support coordinate truncations for Theorems 4, 5, and 6.

## Main declarations

* `ENNReal.toReal_multConjExp_pos`, `ENNReal.inv_toReal_multConjExp_of_ne_top`,
  `ENNReal.inv_toReal_multConjExp_top`, `ENNReal.one_lt_re_mul_multConjExp_iff`: positivity and
  reciprocal formulas for `(ENNReal.multConjExp q d).toReal` (`(q - d) / q` for finite `q > d ≥ 1`
  and `1` at `q = ∞`) and equivalence between `((ENNReal.multConjExp q d).toReal)⁻¹ < s.re` and
  `1 < (((ENNReal.multConjExp q d).toReal : ℂ) * s).re`.
* `Complex.summable_norm_one_div_pnat_cpow`, `Complex.summable_one_div_pnat_cpow`,
  `riemannZeta_eq_tsum_one_div_pnat_cpow`, `riemannZeta_mul_multConjExp_eq_tsum`,
  `summable_norm_one_div_pnat_cpow_mul_multConjExp`, `norm_one_div_pnat_cpow_rpow`: absolute
  convergence and `ℕ+`-indexed Dirichlet series expansion of `riemannZeta`, specialized to
  `((ENNReal.multConjExp q d).toReal : ℂ) * s`, and the unconditional norm identity
  `‖1 / (j : ℂ) ^ s‖ ^ r = ‖1 / (j : ℂ) ^ ((r : ℂ) * s)‖`.
* `lp.memℓp_one_div_pnat_cpow`, `lp.dirichletSeq`, `lp.dirichletSeq_def`, `lp.dirichletSeq_apply`,
  `lp.summable_norm_pow_div_pnat_cpow`, `lp.summable_pow_div_pnat_cpow`,
  `lp.powPairing_dirichletSeq`: membership of `(1 / j^s)_{j ∈ ℕ+}` in
  `ℓ^{multConjExp q d}(ℕ+, ℂ)` and power pairing `(a_d, x^d) = ∑' j : ℕ+, x_j^d / j^s`.
* `dirichletMultPolyCoeffs`, `dirichletMultPolyCoeffs_def`, `dirichletMultPolyCoeffs_apply`,
  `multCoeff_dirichletMultPolyCoeffs`, `summable_norm_dirichletMultPolyTerm`,
  `summable_dirichletMultPolyTerm`, `tsum_dirichletMultPolyTerm_eq_prod`,
  `multPolyEval_dirichletMultPolyCoeffs`, `multPolyEval_dirichletMultPolyCoeffs_eq_factored`:
  general `q`-multiplicative Dirichlet polynomials of degree at most `D`, their multiplicative
  coefficients `1 / ∏ r, j_r^{s_{d_r}}`, multi-index absolute summability, product factorization,
  and explicit multi-index and factored series evaluations.
* `lp.summable_norm_dirichletSeries`, `lp.summable_dirichletSeries`,
  `multPolyEval_dirichletMultPolyCoeffs_one_two`: the `D = 1, q = 2` specialization to classical
  Dirichlet series `∑' n : ℕ+, x_n / n^s` for `1 / 2 < s.re` and `x ∈ ℓ^2(ℕ+, ℂ)`.
* `exists_dirichlet_series_solution_of_approx`: existence of a norm-bounded `ℓ^2(ℕ+, ℂ)` Dirichlet
  series taking prescribed values `(b_i)_{i ∈ I}` at infinitely many points `(s_i)_{i ∈ I}` with
  `1 / 2 < (s_i).re` from norm-bounded `ε`-approximate solutions on finite subsets.
* `exists_finitelySupported_dirichlet_zeta_approx`,
  `exists_nontrivial_dirichlet_zeta_interpolation`, `quadratic_dirichlet_re_gt`,
  `exists_finitelySupported_quadratic_dirichlet_approx`,
  `exists_nontrivial_quadratic_dirichlet_multPoly_norm_solution`,
  `exists_nontrivial_quadratic_dirichlet_multPoly_solution`: non-tautological intended-domain
  witnesses via finite-support coordinate truncations on `ℕ+` for vertical-line zeta interpolation
  (`s_i = 1 + i I`, `b_i = ζ(s_i + 1)`) and nonlinear degree-`2` Dirichlet multiplicative polynomial
  systems in `ℓ^3(ℕ+, ℂ)`.

## Source correspondence

* Section 5, lines 1036–1059: `ENNReal.toReal_multConjExp_pos`,
  `ENNReal.inv_toReal_multConjExp_of_ne_top`, `ENNReal.inv_toReal_multConjExp_top`,
  `ENNReal.one_lt_re_mul_multConjExp_iff`, `Complex.summable_norm_one_div_pnat_cpow`,
  `Complex.summable_one_div_pnat_cpow`, `riemannZeta_eq_tsum_one_div_pnat_cpow`,
  `riemannZeta_mul_multConjExp_eq_tsum`, `summable_norm_one_div_pnat_cpow_mul_multConjExp`,
  `norm_one_div_pnat_cpow_rpow`, `lp.memℓp_one_div_pnat_cpow`, `lp.dirichletSeq`,
  `lp.summable_norm_pow_div_pnat_cpow`, `lp.powPairing_dirichletSeq`.
* Section 5, lines 1062–1099: `dirichletMultPolyCoeffs`, `multCoeff_dirichletMultPolyCoeffs`,
  `summable_norm_dirichletMultPolyTerm`, `tsum_dirichletMultPolyTerm_eq_prod`,
  `multPolyEval_dirichletMultPolyCoeffs`, `multPolyEval_dirichletMultPolyCoeffs_eq_factored`,
  `lp.summable_norm_dirichletSeries`, `lp.summable_dirichletSeries`,
  `multPolyEval_dirichletMultPolyCoeffs_one_two`.
* Section 5, lines 1106–1128, `\label{MP:theorem:Dirichlet}`:
  `exists_dirichlet_series_solution_of_approx`.

## Implementation notes

* For general complex `s` and non-integer real exponent `r = q / (q - d)`, the principal-branch
  complex power `(1 / (j : ℂ) ^ s) ^ (r : ℂ)` on line 1046 need not equal `1 / (j : ℂ) ^ (r * s)`
  in `ℂ` due to argument wrapping across `(-π, π]`. However, their norms agree unconditionally for
  every `j : ℕ+`, `s : ℂ`, and `r : ℝ`: `norm_one_div_pnat_cpow_rpow` proves
  `‖1 / (j : ℂ) ^ s‖ ^ r = ‖1 / (j : ℂ) ^ ((r : ℂ) * s)‖` (both equal `1 / (j : ℝ) ^ (r * s.re)`),
  which directly establishes `Memℓp` membership in `lp.memℓp_one_div_pnat_cpow`.
* After defining `a_{Δ, J} = 1 / (j_1^{s_{d_1}} ⋯ j_k^{s_{d_k}})` on line 1070 of `main.tex`, the
  expanded prose displays on lines 1078 and 1086 write `j_1^{s_1} ⋯ j_k^{s_k}` in place of
  `j_1^{s_{d_1}} ⋯ j_k^{s_{d_k}}`. All definitions and theorems here follow the faithful indexing
  `s ⟨(Δ r : ℕ), mem_Icc_of_mem_multDegTuples hΔ r⟩` from line 1070.
* `ENNReal.inv_toReal_multConjExp_top` is left untagged because `@[simp] ENNReal.multConjExp_top`
  already reduces `((ENNReal.multConjExp ∞ d).toReal)⁻¹` to `1` in `simp` normal form (`simpNF`).
-/

public section

open Filter Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2405_01766

/-! ### Multiplicative conjugate threshold and Riemann zeta on `ℕ+` -/

namespace ENNReal

/-- For `1 ≤ d` and `d < q`, the real value `(ENNReal.multConjExp q d).toReal` is strictly
positive. -/
theorem toReal_multConjExp_pos {q : ℝ≥0∞} {d : ℕ} (hd : 1 ≤ d) (hdq : (d : ℝ≥0∞) < q) :
    0 < (ENNReal.multConjExp q d).toReal :=
  ENNReal.toReal_pos (zero_lt_one.trans_le (ENNReal.one_le_multConjExp hd hdq)).ne'
    (ENNReal.multConjExp_ne_top hd hdq)

/-- For finite `q` satisfying `1 ≤ d` and `d < q`, `((ENNReal.multConjExp q d).toReal)⁻¹` equals
`(q.toReal - d) / q.toReal`. -/
theorem inv_toReal_multConjExp_of_ne_top {q : ℝ≥0∞} {d : ℕ} (hd : 1 ≤ d)
    (hdq : (d : ℝ≥0∞) < q) (hq : q ≠ ∞) :
    ((ENNReal.multConjExp q d).toReal)⁻¹ = (q.toReal - d) / q.toReal := by
  rw [ENNReal.toReal_multConjExp_of_ne_top hd hdq hq, inv_div]

/-- At `q = ∞` with `d ≠ 0`, `((ENNReal.multConjExp ∞ d).toReal)⁻¹` equals `1`. -/
theorem inv_toReal_multConjExp_top {d : ℕ} (hd : d ≠ 0) :
    ((ENNReal.multConjExp ∞ d).toReal)⁻¹ = 1 := by
  simp [ENNReal.multConjExp_top hd]

/-- For `1 ≤ d`, `d < q`, and `s : ℂ`, the zeta-convergence threshold
`1 < (((ENNReal.multConjExp q d).toReal : ℂ) * s).re` holds if and only if
`((ENNReal.multConjExp q d).toReal)⁻¹ < s.re`. -/
theorem one_lt_re_mul_multConjExp_iff {q : ℝ≥0∞} {d : ℕ} (hd : 1 ≤ d)
    (hdq : (d : ℝ≥0∞) < q) (s : ℂ) :
    1 < (((ENNReal.multConjExp q d).toReal : ℂ) * s).re ↔
      ((ENNReal.multConjExp q d).toReal)⁻¹ < s.re := by
  have hp : 0 < (ENNReal.multConjExp q d).toReal := ENNReal.toReal_multConjExp_pos hd hdq
  rw [Complex.re_ofReal_mul, inv_eq_one_div, div_lt_iff₀' hp]

end ENNReal

namespace Complex

/-- For `s : ℂ` with `1 < s.re`, the norm series `∑' j : ℕ+, ‖1 / (j : ℂ) ^ s‖` is summable. -/
theorem summable_norm_one_div_pnat_cpow {s : ℂ} (hs : 1 < s.re) :
    Summable (fun j : ℕ+ ↦ ‖1 / (j : ℂ) ^ s‖) :=
  summable_pnat_iff_summable_nat.mpr (Complex.summable_one_div_nat_cpow.mpr hs).norm

/-- For `s : ℂ` with `1 < s.re`, the `ℕ+`-indexed Dirichlet series `∑' j : ℕ+, 1 / (j : ℂ) ^ s`
is summable in `ℂ`. -/
theorem summable_one_div_pnat_cpow {s : ℂ} (hs : 1 < s.re) :
    Summable (fun j : ℕ+ ↦ 1 / (j : ℂ) ^ s) :=
  (Complex.summable_norm_one_div_pnat_cpow hs).of_norm

end Complex

/-- For `s : ℂ` with `1 < s.re`, `riemannZeta s` equals the `ℕ+`-indexed Dirichlet series
`∑' j : ℕ+, 1 / (j : ℂ) ^ s`. -/
theorem riemannZeta_eq_tsum_one_div_pnat_cpow {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s = ∑' j : ℕ+, 1 / (j : ℂ) ^ s := by
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs,
    tsum_pnat_eq_tsum_succ (f := fun n : ℕ ↦ 1 / (n : ℂ) ^ s)]
  refine tsum_congr fun n ↦ ?_
  rw [Nat.cast_add, Nat.cast_one]

/-- When `1 ≤ d`, `d < q`, and `((ENNReal.multConjExp q d).toReal)⁻¹ < s.re`,
`riemannZeta (((ENNReal.multConjExp q d).toReal : ℂ) * s)` expands as the `ℕ+`-indexed series
`∑' j : ℕ+, 1 / (j : ℂ) ^ (((ENNReal.multConjExp q d).toReal : ℂ) * s)`. -/
theorem riemannZeta_mul_multConjExp_eq_tsum {q : ℝ≥0∞} {d : ℕ} {s : ℂ}
    (hd : 1 ≤ d) (hdq : (d : ℝ≥0∞) < q)
    (hs : ((ENNReal.multConjExp q d).toReal)⁻¹ < s.re) :
    riemannZeta (((ENNReal.multConjExp q d).toReal : ℂ) * s) =
      ∑' j : ℕ+, 1 / (j : ℂ) ^ (((ENNReal.multConjExp q d).toReal : ℂ) * s) :=
  riemannZeta_eq_tsum_one_div_pnat_cpow ((ENNReal.one_lt_re_mul_multConjExp_iff hd hdq s).mpr hs)

/-- When `1 ≤ d`, `d < q`, and `((ENNReal.multConjExp q d).toReal)⁻¹ < s.re`, the series
`∑' j : ℕ+, 1 / (j : ℂ) ^ (((ENNReal.multConjExp q d).toReal : ℂ) * s)` converges absolutely. -/
theorem summable_norm_one_div_pnat_cpow_mul_multConjExp {q : ℝ≥0∞} {d : ℕ} {s : ℂ}
    (hd : 1 ≤ d) (hdq : (d : ℝ≥0∞) < q)
    (hs : ((ENNReal.multConjExp q d).toReal)⁻¹ < s.re) :
    Summable (fun j : ℕ+ ↦ ‖1 / (j : ℂ) ^ (((ENNReal.multConjExp q d).toReal : ℂ) * s)‖) :=
  Complex.summable_norm_one_div_pnat_cpow
    ((ENNReal.one_lt_re_mul_multConjExp_iff hd hdq s).mpr hs)

/-- Unconditional norm power identity on `ℕ+`: for every `s : ℂ`, `j : ℕ+`, and `r : ℝ`,
`‖1 / (j : ℂ) ^ s‖ ^ r = ‖1 / (j : ℂ) ^ ((r : ℂ) * s)‖`. -/
theorem norm_one_div_pnat_cpow_rpow (s : ℂ) (j : ℕ+) (r : ℝ) :
    ‖1 / (j : ℂ) ^ s‖ ^ r = ‖1 / (j : ℂ) ^ ((r : ℂ) * s)‖ := by
  have hj_nonneg : (0 : ℝ) ≤ (j : ℕ) := Nat.cast_nonneg (j : ℕ)
  rw [norm_div, norm_one, norm_div, norm_one,
    Complex.norm_natCast_cpow_of_pos j.pos s,
    Complex.norm_natCast_cpow_of_pos j.pos ((r : ℂ) * s),
    Complex.re_ofReal_mul, one_div, one_div,
    Real.inv_rpow (Real.rpow_nonneg hj_nonneg s.re),
    ← Real.rpow_mul hj_nonneg, mul_comm s.re r]

namespace lp

/-- For `1 ≤ d`, `d < q`, and `((ENNReal.multConjExp q d).toReal)⁻¹ < s.re`, the Dirichlet
coefficient sequence `j ↦ 1 / (j : ℂ) ^ s` belongs to `ℓ^{multConjExp q d}(ℕ+, ℂ)`. -/
theorem memℓp_one_div_pnat_cpow {q : ℝ≥0∞} {d : ℕ} {s : ℂ}
    (hd : 1 ≤ d) (hdq : (d : ℝ≥0∞) < q)
    (hs : ((ENNReal.multConjExp q d).toReal)⁻¹ < s.re) :
    Memℓp (fun j : ℕ+ ↦ 1 / (j : ℂ) ^ s) (ENNReal.multConjExp q d) := by
  apply memℓp_gen
  refine (summable_norm_one_div_pnat_cpow_mul_multConjExp hd hdq hs).congr fun j ↦ ?_
  exact (norm_one_div_pnat_cpow_rpow s j (ENNReal.multConjExp q d).toReal).symm

/-- The Dirichlet sequence `a_d = (1 / j^s)_{j ∈ ℕ+}` in `ℓ^{multConjExp q d}(ℕ+, ℂ)` for
`1 ≤ d`, `d < q`, and `((ENNReal.multConjExp q d).toReal)⁻¹ < s.re`. -/
noncomputable def dirichletSeq {q : ℝ≥0∞} {d : ℕ} {s : ℂ}
    (hd : 1 ≤ d) (hdq : (d : ℝ≥0∞) < q)
    (hs : ((ENNReal.multConjExp q d).toReal)⁻¹ < s.re) :
    lp (α := ℕ+) (fun _ ↦ ℂ) (ENNReal.multConjExp q d) :=
  ⟨fun j ↦ 1 / (j : ℂ) ^ s, memℓp_one_div_pnat_cpow hd hdq hs⟩

/-- Definitional unfolding of `lp.dirichletSeq`. -/
theorem dirichletSeq_def {q : ℝ≥0∞} {d : ℕ} {s : ℂ}
    (hd : 1 ≤ d) (hdq : (d : ℝ≥0∞) < q)
    (hs : ((ENNReal.multConjExp q d).toReal)⁻¹ < s.re) :
    lp.dirichletSeq hd hdq hs =
      ⟨fun j ↦ 1 / (j : ℂ) ^ s, memℓp_one_div_pnat_cpow hd hdq hs⟩ := by
  rfl

@[simp, grind =]
theorem dirichletSeq_apply {q : ℝ≥0∞} {d : ℕ} {s : ℂ}
    (hd : 1 ≤ d) (hdq : (d : ℝ≥0∞) < q)
    (hs : ((ENNReal.multConjExp q d).toReal)⁻¹ < s.re) (j : ℕ+) :
    lp.dirichletSeq hd hdq hs j = 1 / (j : ℂ) ^ s := by
  rfl

/-- For `1 ≤ d`, `d < q`, `((ENNReal.multConjExp q d).toReal)⁻¹ < s.re`, and `x ∈ ℓ^q(ℕ+, ℂ)`,
the power Dirichlet series `∑' j : ℕ+, (x j) ^ d / (j : ℂ) ^ s` converges absolutely. -/
theorem summable_norm_pow_div_pnat_cpow {q : ℝ≥0∞} {d : ℕ} {s : ℂ}
    (hd : 1 ≤ d) (hdq : (d : ℝ≥0∞) < q)
    (hs : ((ENNReal.multConjExp q d).toReal)⁻¹ < s.re)
    (x : lp (α := ℕ+) (fun _ ↦ ℂ) q) :
    Summable (fun j : ℕ+ ↦ ‖(x j) ^ d / (j : ℂ) ^ s‖) := by
  refine (lp.summable_norm_mul_pow hd hdq (lp.dirichletSeq hd hdq hs) x).congr fun j ↦ ?_
  rw [dirichletSeq_apply, one_div_mul_eq_div]

/-- For `1 ≤ d`, `d < q`, `((ENNReal.multConjExp q d).toReal)⁻¹ < s.re`, and `x ∈ ℓ^q(ℕ+, ℂ)`,
the power Dirichlet series `∑' j : ℕ+, (x j) ^ d / (j : ℂ) ^ s` is summable in `ℂ`. -/
theorem summable_pow_div_pnat_cpow {q : ℝ≥0∞} {d : ℕ} {s : ℂ}
    (hd : 1 ≤ d) (hdq : (d : ℝ≥0∞) < q)
    (hs : ((ENNReal.multConjExp q d).toReal)⁻¹ < s.re)
    (x : lp (α := ℕ+) (fun _ ↦ ℂ) q) :
    Summable (fun j : ℕ+ ↦ (x j) ^ d / (j : ℂ) ^ s) :=
  (summable_norm_pow_div_pnat_cpow hd hdq hs x).of_norm

/-- The power pairing `(a_d, x^d)` of `lp.dirichletSeq hd hdq hs` with `x ∈ ℓ^q(ℕ+, ℂ)` equals
`∑' j : ℕ+, (x j) ^ d / (j : ℂ) ^ s`. -/
@[simp, grind =]
theorem powPairing_dirichletSeq {q : ℝ≥0∞} {d : ℕ} {s : ℂ}
    (hd : 1 ≤ d) (hdq : (d : ℝ≥0∞) < q)
    (hs : ((ENNReal.multConjExp q d).toReal)⁻¹ < s.re)
    (x : lp (α := ℕ+) (fun _ ↦ ℂ) q) :
    lp.powPairing (lp.dirichletSeq hd hdq hs) x = ∑' j : ℕ+, (x j) ^ d / (j : ℂ) ^ s := by
  rw [lp.powPairing_def]
  refine tsum_congr fun j ↦ ?_
  rw [dirichletSeq_apply, one_div_mul_eq_div]

end lp

/-! ### Dirichlet multiplicative polynomials and classical `D = 1, q = 2` specialization -/

/-- The `q`-multiplicative Dirichlet polynomial coefficient family of degree at most `D` associated
to exponents `s : Finset.Icc 1 D → ℂ` satisfying
`((ENNReal.multConjExp q d).toReal)⁻¹ < (s d).re` for all `d ∈ {1, …, D}`. -/
noncomputable def dirichletMultPolyCoeffs {D : ℕ} {q : ℝ≥0∞} (hDq : (D : ℝ≥0∞) < q)
    (s : Finset.Icc 1 D → ℂ)
    (hs : ∀ d : Finset.Icc 1 D, ((ENNReal.multConjExp q d).toReal)⁻¹ < (s d).re) :
    MultPolyCoeffs ℂ D q :=
  fun d ↦ lp.dirichletSeq (Finset.mem_Icc.mp d.2).1
    ((Nat.cast_le.mpr (Finset.mem_Icc.mp d.2).2).trans_lt hDq) (hs d)

/-- Definitional unfolding of `dirichletMultPolyCoeffs`. -/
theorem dirichletMultPolyCoeffs_def {D : ℕ} {q : ℝ≥0∞} (hDq : (D : ℝ≥0∞) < q)
    (s : Finset.Icc 1 D → ℂ)
    (hs : ∀ d : Finset.Icc 1 D, ((ENNReal.multConjExp q d).toReal)⁻¹ < (s d).re)
    (d : Finset.Icc 1 D) :
    dirichletMultPolyCoeffs hDq s hs d =
      lp.dirichletSeq (Finset.mem_Icc.mp d.2).1
        ((Nat.cast_le.mpr (Finset.mem_Icc.mp d.2).2).trans_lt hDq) (hs d) := by
  rfl

@[simp, grind =]
theorem dirichletMultPolyCoeffs_apply {D : ℕ} {q : ℝ≥0∞} (hDq : (D : ℝ≥0∞) < q)
    (s : Finset.Icc 1 D → ℂ)
    (hs : ∀ d : Finset.Icc 1 D, ((ENNReal.multConjExp q d).toReal)⁻¹ < (s d).re)
    (d : Finset.Icc 1 D) (j : ℕ+) :
    dirichletMultPolyCoeffs hDq s hs d j = 1 / (j : ℂ) ^ (s d) := by
  rfl

/-- Multiplicative coefficient formula for `dirichletMultPolyCoeffs`: for `Δ ∈ 𝒟_k` and
`J : Fin k → ℕ+`, `a_{Δ, J} = 1 / ∏ r : Fin k, (J r : ℂ) ^ (s_{d_r})`. -/
theorem multCoeff_dirichletMultPolyCoeffs {D k : ℕ} {q : ℝ≥0∞} (hDq : (D : ℝ≥0∞) < q)
    (s : Finset.Icc 1 D → ℂ)
    (hs : ∀ d : Finset.Icc 1 D, ((ENNReal.multConjExp q d).toReal)⁻¹ < (s d).re)
    (Δ : Fin k → ℕ+) (hΔ : Δ ∈ multDegTuples D k) (J : Fin k → ℕ+) :
    multCoeff (dirichletMultPolyCoeffs hDq s hs) Δ hΔ J =
      1 / ∏ r : Fin k, (J r : ℂ) ^ (s ⟨(Δ r : ℕ), mem_Icc_of_mem_multDegTuples hΔ r⟩) := by
  rw [multCoeff_def]
  simp_rw [dirichletMultPolyCoeffs_apply]
  rw [Finset.prod_div_distrib, Finset.prod_const_one]

private lemma dirichletMultPolyTerm_eq {D k : ℕ} {q : ℝ≥0∞} (hDq : (D : ℝ≥0∞) < q)
    (s : Finset.Icc 1 D → ℂ)
    (hs : ∀ d : Finset.Icc 1 D, ((ENNReal.multConjExp q d).toReal)⁻¹ < (s d).re)
    (x : lp (α := ℕ+) (fun _ ↦ ℂ) q)
    (Δ : Fin k → ℕ+) (hΔ : Δ ∈ multDegTuples D k) (J : Fin k → ℕ+) :
    multCoeff (dirichletMultPolyCoeffs hDq s hs) Δ hΔ J *
        multMonomial (fun j ↦ x j) Δ J =
      (∏ r : Fin k, x (J r) ^ (Δ r : ℕ)) /
        (∏ r : Fin k, (J r : ℂ) ^ (s ⟨(Δ r : ℕ), mem_Icc_of_mem_multDegTuples hΔ r⟩)) := by
  rw [multCoeff_dirichletMultPolyCoeffs, multMonomial_def, one_div_mul_eq_div]

/-- Multi-index absolute convergence for a Dirichlet multiplicative polynomial: when `1 ≤ D < q`,
`x ∈ ℓ^q(ℕ+, ℂ)`, and `Δ ∈ 𝒟_k`, the series over `J : Fin k → ℕ+` of
`‖(∏ r, x_{J_r}^{d_r}) / (∏ r, J_r^{s_{d_r}})‖` is summable. -/
theorem summable_norm_dirichletMultPolyTerm {D k : ℕ} {q : ℝ≥0∞}
    (hD : 1 ≤ D) (hDq : (D : ℝ≥0∞) < q)
    (s : Finset.Icc 1 D → ℂ)
    (hs : ∀ d : Finset.Icc 1 D, ((ENNReal.multConjExp q d).toReal)⁻¹ < (s d).re)
    (x : lp (α := ℕ+) (fun _ ↦ ℂ) q)
    (Δ : Fin k → ℕ+) (hΔ : Δ ∈ multDegTuples D k) :
    Summable (fun J : Fin k → ℕ+ ↦
      ‖(∏ r : Fin k, x (J r) ^ (Δ r : ℕ)) /
        (∏ r : Fin k, (J r : ℂ) ^ (s ⟨(Δ r : ℕ), mem_Icc_of_mem_multDegTuples hΔ r⟩))‖) := by
  refine (summable_norm_multPolyTerm hD hDq (dirichletMultPolyCoeffs hDq s hs) x Δ hΔ).congr
    fun J ↦ ?_
  rw [dirichletMultPolyTerm_eq]

/-- Summability in `ℂ` of each multi-index Dirichlet monomial series for `1 ≤ D < q` and
`x ∈ ℓ^q(ℕ+, ℂ)`. -/
theorem summable_dirichletMultPolyTerm {D k : ℕ} {q : ℝ≥0∞}
    (hD : 1 ≤ D) (hDq : (D : ℝ≥0∞) < q)
    (s : Finset.Icc 1 D → ℂ)
    (hs : ∀ d : Finset.Icc 1 D, ((ENNReal.multConjExp q d).toReal)⁻¹ < (s d).re)
    (x : lp (α := ℕ+) (fun _ ↦ ℂ) q)
    (Δ : Fin k → ℕ+) (hΔ : Δ ∈ multDegTuples D k) :
    Summable (fun J : Fin k → ℕ+ ↦
      (∏ r : Fin k, x (J r) ^ (Δ r : ℕ)) /
        (∏ r : Fin k, (J r : ℂ) ^ (s ⟨(Δ r : ℕ), mem_Icc_of_mem_multDegTuples hΔ r⟩))) :=
  (summable_norm_dirichletMultPolyTerm hD hDq s hs x Δ hΔ).of_norm

/-- Multi-index Fubini factorization for Dirichlet multiplicative polynomials: for `1 ≤ D < q`,
`x ∈ ℓ^q(ℕ+, ℂ)`, and `Δ ∈ 𝒟_k`, the multi-index series over `J : Fin k → ℕ+` factors as
`∏ r : Fin k, ∑' j : ℕ+, x_j^{d_r} / j^{s_{d_r}}`. -/
theorem tsum_dirichletMultPolyTerm_eq_prod {D k : ℕ} {q : ℝ≥0∞}
    (hD : 1 ≤ D) (hDq : (D : ℝ≥0∞) < q)
    (s : Finset.Icc 1 D → ℂ)
    (hs : ∀ d : Finset.Icc 1 D, ((ENNReal.multConjExp q d).toReal)⁻¹ < (s d).re)
    (x : lp (α := ℕ+) (fun _ ↦ ℂ) q)
    (Δ : Fin k → ℕ+) (hΔ : Δ ∈ multDegTuples D k) :
    (∑' J : Fin k → ℕ+,
      (∏ r : Fin k, x (J r) ^ (Δ r : ℕ)) /
        (∏ r : Fin k, (J r : ℂ) ^ (s ⟨(Δ r : ℕ), mem_Icc_of_mem_multDegTuples hΔ r⟩))) =
      ∏ r : Fin k, ∑' j : ℕ+, (x j) ^ (Δ r : ℕ) /
        (j : ℂ) ^ (s ⟨(Δ r : ℕ), mem_Icc_of_mem_multDegTuples hΔ r⟩) := by
  have hcongr :
      (∑' J : Fin k → ℕ+,
        (∏ r : Fin k, x (J r) ^ (Δ r : ℕ)) /
          (∏ r : Fin k, (J r : ℂ) ^ (s ⟨(Δ r : ℕ), mem_Icc_of_mem_multDegTuples hΔ r⟩))) =
        ∑' J : Fin k → ℕ+,
          multCoeff (dirichletMultPolyCoeffs hDq s hs) Δ hΔ J *
            multMonomial (fun j ↦ x j) Δ J :=
    tsum_congr fun J ↦ (dirichletMultPolyTerm_eq hDq s hs x Δ hΔ J).symm
  rw [hcongr, tsum_multPolyTerm_eq_prod hD hDq (dirichletMultPolyCoeffs hDq s hs) x Δ hΔ]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  rw [dirichletMultPolyCoeffs_def, lp.powPairing_dirichletSeq]

/-- Explicit multi-index series expansion of `multPolyEval (dirichletMultPolyCoeffs hDq s hs) x`. -/
theorem multPolyEval_dirichletMultPolyCoeffs {D : ℕ} {q : ℝ≥0∞} (hDq : (D : ℝ≥0∞) < q)
    (s : Finset.Icc 1 D → ℂ)
    (hs : ∀ d : Finset.Icc 1 D, ((ENNReal.multConjExp q d).toReal)⁻¹ < (s d).re)
    (x : lp (α := ℕ+) (fun _ ↦ ℂ) q) :
    multPolyEval (dirichletMultPolyCoeffs hDq s hs) x =
      ∑ k ∈ Finset.Icc 1 D, ∑ Δ ∈ (multDegTuples D k).attach,
        ∑' J : Fin k → ℕ+,
          (∏ r : Fin k, x (J r) ^ (Δ.1 r : ℕ)) /
            (∏ r : Fin k,
              (J r : ℂ) ^ (s ⟨(Δ.1 r : ℕ), mem_Icc_of_mem_multDegTuples Δ.2 r⟩)) := by
  rw [multPolyEval_def]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun Δ _ ↦ tsum_congr fun J ↦ ?_
  exact dirichletMultPolyTerm_eq hDq s hs x Δ.1 Δ.2 J

/-- Factored product-of-series evaluation of `multPolyEval (dirichletMultPolyCoeffs hDq s hs) x`
for `1 ≤ D < q` and `x ∈ ℓ^q(ℕ+, ℂ)`. -/
theorem multPolyEval_dirichletMultPolyCoeffs_eq_factored {D : ℕ} {q : ℝ≥0∞}
    (hD : 1 ≤ D) (hDq : (D : ℝ≥0∞) < q)
    (s : Finset.Icc 1 D → ℂ)
    (hs : ∀ d : Finset.Icc 1 D, ((ENNReal.multConjExp q d).toReal)⁻¹ < (s d).re)
    (x : lp (α := ℕ+) (fun _ ↦ ℂ) q) :
    multPolyEval (dirichletMultPolyCoeffs hDq s hs) x =
      ∑ k ∈ Finset.Icc 1 D, ∑ Δ ∈ (multDegTuples D k).attach,
        ∏ r : Fin k, ∑' j : ℕ+, (x j) ^ (Δ.1 r : ℕ) /
          (j : ℂ) ^ (s ⟨(Δ.1 r : ℕ), mem_Icc_of_mem_multDegTuples Δ.2 r⟩) := by
  rw [multPolyEval_dirichletMultPolyCoeffs]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun Δ _ ↦ ?_
  exact tsum_dirichletMultPolyTerm_eq_prod hD hDq s hs x Δ.1 Δ.2

private lemma inv_toReal_multConjExp_two_one_lt {s : ℂ} (hs : 1 / 2 < s.re) :
    ((ENNReal.multConjExp 2 1).toReal)⁻¹ < s.re := by
  rw [ENNReal.multConjExp_two_one, ENNReal.toReal_ofNat]
  linarith

namespace lp

/-- For `s : ℂ` with `1 / 2 < s.re` and `x ∈ ℓ^2(ℕ+, ℂ)`, the Dirichlet series
`∑' n : ℕ+, x n / (n : ℂ) ^ s` converges absolutely. -/
theorem summable_norm_dirichletSeries {s : ℂ} (hs : 1 / 2 < s.re)
    (x : lp (α := ℕ+) (fun _ ↦ ℂ) 2) :
    Summable (fun n : ℕ+ ↦ ‖x n / (n : ℂ) ^ s‖) := by
  simpa only [pow_one] using
    lp.summable_norm_pow_div_pnat_cpow (q := 2) (d := 1) le_rfl (by norm_num)
      (inv_toReal_multConjExp_two_one_lt hs) x

/-- For `s : ℂ` with `1 / 2 < s.re` and `x ∈ ℓ^2(ℕ+, ℂ)`, the Dirichlet series
`∑' n : ℕ+, x n / (n : ℂ) ^ s` is summable in `ℂ`. -/
theorem summable_dirichletSeries {s : ℂ} (hs : 1 / 2 < s.re)
    (x : lp (α := ℕ+) (fun _ ↦ ℂ) 2) :
    Summable (fun n : ℕ+ ↦ x n / (n : ℂ) ^ s) :=
  (lp.summable_norm_dirichletSeries hs x).of_norm

end lp

/-- At `D = 1` and `q = 2`, `multPolyEval` of `dirichletMultPolyCoeffs` specializes to the
classical Dirichlet series `∑' n : ℕ+, x n / (n : ℂ) ^ (s ⟨1, _⟩)` for `x ∈ ℓ^2(ℕ+, ℂ)`. -/
theorem multPolyEval_dirichletMultPolyCoeffs_one_two
    (s : Finset.Icc 1 1 → ℂ)
    (hs : ∀ d : Finset.Icc 1 1, ((ENNReal.multConjExp 2 d).toReal)⁻¹ < (s d).re)
    (x : lp (α := ℕ+) (fun _ ↦ ℂ) 2) :
    multPolyEval (dirichletMultPolyCoeffs (D := 1) (q := 2) (by norm_num) s hs) x =
      ∑' n : ℕ+, x n / (n : ℂ) ^ (s ⟨1, by simp⟩) := by
  rw [multPolyEval_one (by norm_num : (1 : ℝ≥0∞) < 2)]
  refine tsum_congr fun n ↦ ?_
  rw [dirichletMultPolyCoeffs_apply, one_div_mul_eq_div]

/-! ### Existence of Dirichlet series taking prescribed values on `1 / 2 < Re(s)` -/

/-- Let `I` be an infinite index set, let `b, s : I → ℂ` satisfy `1 / 2 < (s i).re` for all
`i : I`, and let `M > 0`. If for every finite subset `S ⊆ I` and every `ε > 0` there exists
`x ∈ ℓ^2(ℕ+, ℂ)` with `‖x‖ ≤ M` such that
`‖(∑' n : ℕ+, x n / (n : ℂ) ^ (s i)) - b i‖ ≤ ε` for all `i ∈ S`, then there exists
`x ∈ ℓ^2(ℕ+, ℂ)` with `‖x‖ ≤ M` such that `∑' n : ℕ+, x n / (n : ℂ) ^ (s i) = b i` for all
`i : I`. -/
theorem exists_dirichlet_series_solution_of_approx {I : Type*} [Infinite I]
    (b s : I → ℂ) (hs : ∀ i : I, 1 / 2 < (s i).re) {M : ℝ} (hM : 0 < M)
    (happrox : ∀ (S : Finset I) (ε : ℝ), 0 < ε →
      ∃ x : lp (α := ℕ+) (fun _ ↦ ℂ) 2,
        ‖x‖ ≤ M ∧ ∀ i ∈ S, ‖(∑' n : ℕ+, x n / (n : ℂ) ^ (s i)) - b i‖ ≤ ε) :
    ∃ x : lp (α := ℕ+) (fun _ ↦ ℂ) 2,
      ‖x‖ ≤ M ∧ ∀ i : I, (∑' n : ℕ+, x n / (n : ℂ) ^ (s i)) = b i := by
  let a : I → lp (α := ℕ+) (fun _ ↦ ℂ) 2 := fun i ↦
    ⟨fun n ↦ 1 / (n : ℂ) ^ (s i),
      ENNReal.multConjExp_two_one ▸
        lp.memℓp_one_div_pnat_cpow (q := 2) (d := 1) le_rfl (by norm_num)
          (inv_toReal_multConjExp_two_one_lt (hs i))⟩
  have hpair : ∀ (i : I) (x : lp (α := ℕ+) (fun _ ↦ ℂ) 2),
      lp.pairing (a i) x = ∑' n : ℕ+, x n / (n : ℂ) ^ (s i) := by
    intro i x
    rw [lp.pairing_def]
    exact tsum_congr fun n ↦ one_div_mul_eq_div ((n : ℂ) ^ (s i)) (x n)
  obtain ⟨x, hxM, hx⟩ := lp.exists_linear_solution_of_approx ENNReal.isConjugatePair_two_two a hM b
    fun S ε hε ↦ by
      obtain ⟨x, hxM, hxS⟩ := happrox S ε hε
      refine ⟨x, hxM, fun i hi ↦ ?_⟩
      rw [hpair i x]
      exact hxS i hi
  exact ⟨x, hxM, fun i ↦ (hpair i x).symm.trans (hx i)⟩

/-! ### Intended-domain joint non-vacuity witnesses via finite-support truncations -/

private def truncCoord {𝕜 : Type*} [RCLike 𝕜] {q : ℝ≥0∞}
    (x : lp (α := ℕ+) (fun _ ↦ 𝕜) q) (N : ℕ+) : lp (α := ℕ+) (fun _ ↦ 𝕜) q :=
  ⟨fun j ↦ if j ≤ N then x j else 0,
    (lp.memℓp x).mono' fun j ↦ by split_ifs <;> simp⟩

private lemma truncCoord_apply_of_le {𝕜 : Type*} [RCLike 𝕜] {q : ℝ≥0∞}
    (x : lp (α := ℕ+) (fun _ ↦ 𝕜) q) {N j : ℕ+} (hj : j ≤ N) :
    truncCoord x N j = x j :=
  ite_eq_left hj

private lemma truncCoord_apply_of_gt {𝕜 : Type*} [RCLike 𝕜] {q : ℝ≥0∞}
    (x : lp (α := ℕ+) (fun _ ↦ 𝕜) q) {N j : ℕ+} (hj : N < j) :
    truncCoord x N j = 0 :=
  ite_eq_right (not_le_of_gt hj)

private lemma norm_truncCoord_apply_le {𝕜 : Type*} [RCLike 𝕜] {q : ℝ≥0∞}
    (x : lp (α := ℕ+) (fun _ ↦ 𝕜) q) (N j : ℕ+) :
    ‖truncCoord x N j‖ ≤ ‖x j‖ := by
  change ‖if j ≤ N then x j else 0‖ ≤ ‖x j‖
  split_ifs
  · exact le_rfl
  · simp

private lemma norm_truncCoord_le {𝕜 : Type*} [RCLike 𝕜] {q : ℝ≥0∞} (hq : q ≠ 0)
    (x : lp (α := ℕ+) (fun _ ↦ 𝕜) q) (N : ℕ+) :
    ‖truncCoord x N‖ ≤ ‖x‖ :=
  lp.norm_mono hq (norm_truncCoord_apply_le x N)

private lemma tendsto_toClosedBallOmega_truncCoord {𝕜 : Type*} [RCLike 𝕜] {q : ℝ≥0∞}
    (hq : 1 ≤ q) {M : ℝ} (x : lp (α := ℕ+) (fun _ ↦ 𝕜) q) (hxM : ‖x‖ ≤ M) :
    Tendsto
      (fun N : ℕ+ ↦ lp.toClosedBallOmega hq (truncCoord x N)
        ((norm_truncCoord_le (zero_lt_one.trans_le hq).ne' x N).trans hxM))
      atTop
      (𝓝 (lp.toClosedBallOmega hq x hxM)) := by
  rw [tendsto_subtype_rng, tendsto_pi_nhds]
  intro j
  rw [tendsto_subtype_rng]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop j] with N hN
  rw [lp.coe_toClosedBallOmega_apply, lp.coe_toClosedBallOmega_apply, truncCoord_apply_of_le x hN]

private lemma exists_truncCoord_multPolyEval_approx {𝕜 : Type*} [RCLike 𝕜] {I : Type*}
    {D : ℕ} {q : ℝ≥0∞} (hD : 1 ≤ D) (hDq : (D : ℝ≥0∞) < q)
    (a : I → MultPolyCoeffs 𝕜 D q) (x : lp (α := ℕ+) (fun _ ↦ 𝕜) q)
    {M : ℝ} (hM : 0 ≤ M) (hxM : ‖x‖ ≤ M) (S : Finset I) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ+, ∀ i ∈ S, ‖multPolyEval (a i) (truncCoord x N) - multPolyEval (a i) x‖ ≤ ε := by
  have hq1 : 1 ≤ q := (Nat.one_le_cast.mpr hD).trans hDq.le
  have htend : ∀ i : I,
      Tendsto (fun N : ℕ+ ↦ multPolyEval (a i) (truncCoord x N)) atTop
        (𝓝 (multPolyEval (a i) x)) := by
    intro i
    have hc := (continuous_multPolyEval_closedBallOmega hD hDq (a i) hM).continuousAt.tendsto.comp
      (tendsto_toClosedBallOmega_truncCoord hq1 x hxM)
    simpa only [Function.comp_def, lp.ofClosedBallOmega_toClosedBallOmega] using hc
  have hev : ∀ᶠ N : ℕ+ in atTop,
      ∀ i ∈ S, ‖multPolyEval (a i) (truncCoord x N) - multPolyEval (a i) x‖ ≤ ε := by
    rw [eventually_all_finset]
    intro i _
    filter_upwards [Metric.tendsto_nhds.mp (htend i) ε hε] with N hN
    rw [dist_eq_norm] at hN
    exact hN.le
  exact hev.exists

/-- Finite-support coordinate-truncation approximation on the vertical line `s_i = 1 + i I` for
`i ∈ ℕ+`: there exists `M > 0` such that for every finite subset `S ⊆ ℕ+` and every `ε > 0`, a
sequence `x ∈ ℓ^2(ℕ+, ℂ)` supported on `{1, …, N}` with `‖x‖ ≤ M` simultaneously `ε`-approximates
`riemannZeta (s_i + 1)` at all `i ∈ S`. -/
theorem exists_finitelySupported_dirichlet_zeta_approx :
    ∃ M : ℝ, 0 < M ∧ ∀ (S : Finset ℕ+) (ε : ℝ), 0 < ε →
      ∃ (N : ℕ+) (x : lp (α := ℕ+) (fun _ ↦ ℂ) 2),
        (∀ n : ℕ+, N < n → x n = 0) ∧
        ‖x‖ ≤ M ∧
        ∀ i ∈ S,
          ‖(∑' n : ℕ+, x n / (n : ℂ) ^ ((1 : ℂ) + (i : ℂ) * Complex.I)) -
            riemannZeta (((1 : ℂ) + (i : ℂ) * Complex.I) + 1)‖ ≤ ε := by
  let xStar : lp (α := ℕ+) (fun _ ↦ ℂ) 2 :=
    ⟨fun n ↦ 1 / (n : ℂ), by
      have hm := lp.memℓp_one_div_pnat_cpow (q := 2) (d := 1) (s := 1) le_rfl (by norm_num)
        (inv_toReal_multConjExp_two_one_lt (by norm_num : (1 / 2 : ℝ) < (1 : ℂ).re))
      rw [ENNReal.multConjExp_two_one] at hm
      exact hm.mono' fun n ↦ by rw [Complex.cpow_one]⟩
  have hxStar_ne : xStar ≠ 0 := by
    intro h0
    have h1 : xStar 1 = 0 := by rw [h0]; rfl
    change (1 : ℂ) / ((1 : ℕ+) : ℂ) = 0 at h1
    norm_num at h1
  let M : ℝ := ‖xStar‖
  have hM : 0 < M := norm_pos_iff.mpr hxStar_ne
  let s : ℕ+ → Finset.Icc 1 1 → ℂ := fun i _ ↦ (1 : ℂ) + (i : ℂ) * Complex.I
  have hs : ∀ (i : ℕ+) (d : Finset.Icc 1 1),
      ((ENNReal.multConjExp 2 d).toReal)⁻¹ < (s i d).re := by
    intro i d
    have hd1 : (d : ℕ) = 1 := le_antisymm (Finset.mem_Icc.mp d.2).2 (Finset.mem_Icc.mp d.2).1
    have hre : (s i d).re = 1 := by simp [s]
    rw [hd1, hre, ENNReal.multConjExp_two_one, ENNReal.toReal_ofNat]
    norm_num
  let a : ℕ+ → MultPolyCoeffs ℂ 1 2 :=
    fun i ↦ dirichletMultPolyCoeffs (D := 1) (q := 2) (by norm_num) (s i) (hs i)
  have heval : ∀ (i : ℕ+) (y : lp (α := ℕ+) (fun _ ↦ ℂ) 2),
      multPolyEval (a i) y = ∑' n : ℕ+, y n / (n : ℂ) ^ ((1 : ℂ) + (i : ℂ) * Complex.I) := by
    intro i y
    exact multPolyEval_dirichletMultPolyCoeffs_one_two (s i) (hs i) y
  have heval_star : ∀ i : ℕ+,
      multPolyEval (a i) xStar = riemannZeta (((1 : ℂ) + (i : ℂ) * Complex.I) + 1) := by
    intro i
    have hre2 : 1 < (((1 : ℂ) + (i : ℂ) * Complex.I) + 1).re := by
      have : (((1 : ℂ) + (i : ℂ) * Complex.I) + 1).re = 2 := by simp; norm_num
      linarith
    rw [heval i xStar, riemannZeta_eq_tsum_one_div_pnat_cpow hre2]
    refine tsum_congr fun n ↦ ?_
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.ne_zero
    change (1 / (n : ℂ)) / (n : ℂ) ^ ((1 : ℂ) + (i : ℂ) * Complex.I) =
      1 / (n : ℂ) ^ (((1 : ℂ) + (i : ℂ) * Complex.I) + 1)
    rw [div_div, Complex.cpow_add ((1 : ℂ) + (i : ℂ) * Complex.I) 1 hn0, Complex.cpow_one,
      mul_comm]
  refine ⟨M, hM, fun S ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := exists_truncCoord_multPolyEval_approx (D := 1) (q := 2) le_rfl (by norm_num)
    a xStar hM.le le_rfl S hε
  refine ⟨N, truncCoord xStar N, fun n hn ↦ truncCoord_apply_of_gt xStar hn,
    norm_truncCoord_le (by norm_num) xStar N, fun i hi ↦ ?_⟩
  have hi' := hN i hi
  rwa [heval i (truncCoord xStar N), heval_star i] at hi'

/-- Non-vacuity witness for infinite Dirichlet series systems: on the infinite vertical-line
sequence `s_i = 1 + i I` (`i ∈ ℕ+`, with `(s_i).re = 1 > 1 / 2` and distinct nonzero imaginary
parts), finite-support coordinate truncations and `exists_dirichlet_series_solution_of_approx`
produce `M > 0` and a nonzero sequence `x ∈ ℓ^2(ℕ+, ℂ)` with `‖x‖ ≤ M` satisfying
`∑' n : ℕ+, x n / (n : ℂ) ^ (1 + i I) = riemannZeta ((1 + i I) + 1)` for all `i ∈ ℕ+`. -/
theorem exists_nontrivial_dirichlet_zeta_interpolation :
    ∃ (M : ℝ) (x : lp (α := ℕ+) (fun _ ↦ ℂ) 2),
      0 < M ∧ x ≠ 0 ∧ ‖x‖ ≤ M ∧
      ∀ i : ℕ+,
        (∑' n : ℕ+, x n / (n : ℂ) ^ ((1 : ℂ) + (i : ℂ) * Complex.I)) =
          riemannZeta (((1 : ℂ) + (i : ℂ) * Complex.I) + 1) := by
  obtain ⟨M, hM, happrox_fin⟩ := exists_finitelySupported_dirichlet_zeta_approx
  let s : ℕ+ → ℂ := fun i ↦ (1 : ℂ) + (i : ℂ) * Complex.I
  let b : ℕ+ → ℂ := fun i ↦ riemannZeta (s i + 1)
  have hs : ∀ i : ℕ+, 1 / 2 < (s i).re := by
    intro i
    have : (s i).re = 1 := by simp [s]
    linarith
  obtain ⟨x, hxM, hx⟩ := exists_dirichlet_series_solution_of_approx b s hs hM fun S ε hε ↦ by
    obtain ⟨_, y, -, hyM, hyS⟩ := happrox_fin S ε hε
    exact ⟨y, hyM, hyS⟩
  have hx_ne : x ≠ 0 := by
    intro h0
    have h1 := hx 1
    rw [h0] at h1
    simp only [lp.coeFn_zero, Pi.zero_apply, zero_div, tsum_zero] at h1
    have hre : 1 < (s 1 + 1).re := by
      have : (s 1 + 1).re = 2 := by simp [s]; norm_num
      linarith
    exact riemannZeta_ne_zero_of_one_lt_re hre h1.symm
  exact ⟨M, x, hM, hx_ne, hxM, hx⟩

/-- For every `i : ℕ+` and `d ∈ Finset.Icc 1 2`, the exponent `s_{i, d} = i + d` exceeds the
`q = 3` Dirichlet convergence threshold `((ENNReal.multConjExp 3 d).toReal)⁻¹`. -/
theorem quadratic_dirichlet_re_gt (i : ℕ+) (d : Finset.Icc 1 2) :
    ((ENNReal.multConjExp 3 d).toReal)⁻¹ < (((i : ℕ) + (d : ℕ) : ℂ)).re := by
  have hd_mem := Finset.mem_Icc.mp d.2
  have hd_lt : ((d : ℕ) : ℝ≥0∞) < 3 :=
    (Nat.cast_le.mpr hd_mem.2).trans_lt (by norm_num : ((2 : ℕ) : ℝ≥0∞) < 3)
  have hp_ge_one : 1 ≤ (ENNReal.multConjExp 3 d).toReal := by
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_mono (ENNReal.multConjExp_ne_top hd_mem.1 hd_lt)
      (ENNReal.one_le_multConjExp hd_mem.1 hd_lt)
  have hinv_le : ((ENNReal.multConjExp 3 d).toReal)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hp_ge_one
  have hre : (((i : ℕ) + (d : ℕ) : ℂ)).re = (i : ℝ) + (d : ℝ) := by simp
  have hi_ge : (1 : ℝ) ≤ (i : ℕ) := Nat.one_le_cast.mpr i.pos
  have hd_ge : (1 : ℝ) ≤ (d : ℕ) := Nat.one_le_cast.mpr hd_mem.1
  linarith

private lemma memℓp_half_pow_three_real :
    Memℓp (fun j : ℕ+ ↦ (1 / 2 : ℝ) ^ (j : ℕ)) 3 := by
  apply memℓp_gen
  have hgeom : Summable (fun n : ℕ ↦ (1 / 8 : ℝ) ^ n) :=
    summable_geometric_of_lt_one (by positivity) (by norm_num)
  refine (summable_pnat_iff_summable_nat.mpr hgeom).congr fun j ↦ ?_
  have hnonneg : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (j : ℕ) := by positivity
  have htoReal : (3 : ℝ≥0∞).toReal = (3 : ℕ) := by norm_num
  rw [htoReal, Real.rpow_natCast, Real.norm_of_nonneg hnonneg, ← pow_mul, mul_comm (j : ℕ) 3,
    pow_mul]
  norm_num

private lemma multPolyEval_quadratic_dirichlet_half_ne_zero (i : ℕ+)
    (xStar : lp (α := ℕ+) (fun _ ↦ ℂ) 3)
    (hxStar : ∀ j : ℕ+, xStar j = (1 / 2 : ℂ) ^ (j : ℕ)) :
    multPolyEval
      (dirichletMultPolyCoeffs (D := 2) (q := 3) (by norm_num)
        (fun d ↦ ((i : ℕ) + (d : ℕ) : ℂ)) (quadratic_dirichlet_re_gt i)) xStar ≠ 0 := by
  rw [multPolyEval_dirichletMultPolyCoeffs_eq_factored (by decide : 1 ≤ 2) (by norm_num)]
  have hfactor : ∀ d : Finset.Icc 1 2,
      ∃ c : ℝ, 0 < c ∧
        (∑' j : ℕ+, (xStar j) ^ (d : ℕ) / (j : ℂ) ^ (((i : ℕ) + (d : ℕ) : ℂ))) = (c : ℂ) := by
    intro d
    let f : ℕ+ → ℝ := fun j ↦
      ((1 / 2 : ℝ) ^ (j : ℕ)) ^ (d : ℕ) / ((j : ℕ) : ℝ) ^ ((i : ℕ) + (d : ℕ))
    have hf_pos : ∀ j : ℕ+, 0 < f j := fun j ↦ by
      have hj_pos : (0 : ℝ) < (j : ℕ) := Nat.cast_pos.mpr j.pos
      positivity
    have hf_sum : Summable f := by
      have hgeom : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) :=
        summable_geometric_of_lt_one (by positivity) (by norm_num)
      refine Summable.of_nonneg_of_le (fun j ↦ (hf_pos j).le) (fun j ↦ ?_)
        (summable_pnat_iff_summable_nat.mpr hgeom)
      have hd1 : 1 ≤ (d : ℕ) := (Finset.mem_Icc.mp d.2).1
      have hpow_le : ((1 / 2 : ℝ) ^ (j : ℕ)) ^ (d : ℕ) ≤ (1 / 2 : ℝ) ^ (j : ℕ) := by
        simpa using pow_le_pow_of_le_one (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (j : ℕ))
          (pow_le_one₀ (by positivity) (by norm_num)) hd1
      have hden_ge : (1 : ℝ) ≤ ((j : ℕ) : ℝ) ^ ((i : ℕ) + (d : ℕ)) :=
        one_le_pow₀ (Nat.one_le_cast.mpr j.pos)
      exact (div_le_self (by positivity) hden_ge).trans hpow_le
    refine ⟨∑' j : ℕ+, f j, Summable.tsum_pos hf_sum (fun j ↦ (hf_pos j).le) 1 (hf_pos 1), ?_⟩
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun j ↦ ?_
    have hexp : (((i : ℕ) + (d : ℕ) : ℂ)) = (((i : ℕ) + (d : ℕ) : ℕ) : ℂ) := by push_cast; rfl
    rw [hxStar j, hexp, Complex.cpow_natCast]
    push_cast [f]
    rfl
  choose c hc_pos hc_eq using hfactor
  have hval :
      (∑ k ∈ Finset.Icc 1 2, ∑ Δ ∈ (multDegTuples 2 k).attach,
        ∏ r : Fin k, ∑' j : ℕ+, (xStar j) ^ (Δ.1 r : ℕ) /
          (j : ℂ) ^ (((i : ℕ) + (Δ.1 r : ℕ) : ℂ))) =
        ((∑ k ∈ Finset.Icc 1 2, ∑ Δ ∈ (multDegTuples 2 k).attach,
          ∏ r : Fin k, c ⟨(Δ.1 r : ℕ), mem_Icc_of_mem_multDegTuples Δ.2 r⟩ : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun Δ _ ↦
      Finset.prod_congr rfl fun r _ ↦ ?_
    exact hc_eq ⟨(Δ.1 r : ℕ), mem_Icc_of_mem_multDegTuples Δ.2 r⟩
  rw [hval, Complex.ofReal_ne_zero]
  have hsum_pos : 0 < ∑ k ∈ Finset.Icc 1 2, ∑ Δ ∈ (multDegTuples 2 k).attach,
      ∏ r : Fin k, c ⟨(Δ.1 r : ℕ), mem_Icc_of_mem_multDegTuples Δ.2 r⟩ := by
    refine Finset.sum_pos (fun k hk ↦ ?_) ⟨1, by simp⟩
    have hcard : 0 < (multDegTuples 2 k).card := by
      rw [card_multDegTuples]
      have hk' := Finset.mem_Icc.mp hk
      exact Nat.choose_pos hk'.2
    refine Finset.sum_pos (fun Δ _ ↦ Finset.prod_pos fun r _ ↦ hc_pos _) ?_
    exact Finset.attach_nonempty_iff.mpr (Finset.card_pos.mp hcard)
  exact hsum_pos.ne'

/-- Finite-support coordinate-truncation approximation for the nonlinear degree-`2` Dirichlet
multiplicative polynomial system in `ℓ^3(ℕ+, ℂ)` with exponents `s_{i, d} = i + d` (`i ∈ ℕ+`,
`d ∈ {1, 2}`): there exist nonzero right-hand sides `b : ℕ+ → ℂ` and `M > 0` such that for every
`ε > 0` and finite `S ⊆ ℕ+`, a finitely supported sequence `x ∈ ℓ^3(ℕ+, ℂ)` supported on
`{1, …, N}` satisfies `‖x j‖ ≤ (1 / 2) ^ (j : ℕ)` for all `j`, `‖x‖ ≤ M`, and `ε`-approximates
`b i` for all `i ∈ S`. -/
theorem exists_finitelySupported_quadratic_dirichlet_approx :
    ∃ (b : ℕ+ → ℂ) (M : ℝ),
      (∀ i : ℕ+, b i ≠ 0) ∧ 0 < M ∧
      ∀ (ε : ℝ), 0 < ε → ∀ S : Finset ℕ+,
        ∃ (N : ℕ+) (x : lp (α := ℕ+) (fun _ ↦ ℂ) 3),
          (∀ j : ℕ+, N < j → x j = 0) ∧
          (∀ j : ℕ+, ‖x j‖ ≤ (1 / 2 : ℝ) ^ (j : ℕ)) ∧
          ‖x‖ ≤ M ∧
          ∀ i ∈ S,
            ‖multPolyEval
              (dirichletMultPolyCoeffs (D := 2) (q := 3) (by norm_num)
                (fun d ↦ ((i : ℕ) + (d : ℕ) : ℂ)) (quadratic_dirichlet_re_gt i)) x - b i‖ ≤ ε := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  let m : lp (α := ℕ+) (fun _ ↦ ℝ) 3 := ⟨fun j ↦ (1 / 2 : ℝ) ^ (j : ℕ), memℓp_half_pow_three_real⟩
  have hm_ne : m ≠ 0 := by
    intro h0
    have h1 : m 1 = 0 := by rw [h0]; rfl
    change (1 / 2 : ℝ) ^ (1 : ℕ) = 0 at h1
    norm_num at h1
  let M : ℝ := ‖m‖
  have hM : 0 < M := norm_pos_iff.mpr hm_ne
  let xStar : lp (α := ℕ+) (fun _ ↦ ℂ) 3 :=
    ⟨fun j ↦ (1 / 2 : ℂ) ^ (j : ℕ), (lp.memℓp m).mono' fun j ↦ by
      have hnonneg : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (j : ℕ) := by positivity
      change ‖(1 / 2 : ℂ) ^ (j : ℕ)‖ ≤ ‖(1 / 2 : ℝ) ^ (j : ℕ)‖
      rw [norm_pow, Real.norm_of_nonneg hnonneg]
      norm_num⟩
  have hxStar_coord : ∀ j : ℕ+, ‖xStar j‖ ≤ m j := fun j ↦ by
    change ‖(1 / 2 : ℂ) ^ (j : ℕ)‖ ≤ (1 / 2 : ℝ) ^ (j : ℕ)
    rw [norm_pow]
    norm_num
  have hxStar_M : ‖xStar‖ ≤ M :=
    lp.norm_mono (by norm_num) fun j ↦
      (hxStar_coord j).trans_eq (Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ m j)).symm
  let a : ℕ+ → MultPolyCoeffs ℂ 2 3 :=
    fun i ↦ dirichletMultPolyCoeffs (D := 2) (q := 3) (by norm_num)
      (fun d ↦ ((i : ℕ) + (d : ℕ) : ℂ)) (quadratic_dirichlet_re_gt i)
  let b : ℕ+ → ℂ := fun i ↦ multPolyEval (a i) xStar
  have hb_ne : ∀ i : ℕ+, b i ≠ 0 :=
    fun i ↦ multPolyEval_quadratic_dirichlet_half_ne_zero i xStar fun _ ↦ rfl
  refine ⟨b, M, hb_ne, hM, fun ε hε S ↦ ?_⟩
  obtain ⟨N, hN⟩ := exists_truncCoord_multPolyEval_approx (D := 2) (q := 3) (by decide)
    (by norm_num) a xStar hM.le hxStar_M S hε
  refine ⟨N, truncCoord xStar N, fun j hj ↦ truncCoord_apply_of_gt xStar hj,
    fun j ↦ (norm_truncCoord_apply_le xStar N j).trans (hxStar_coord j),
    (norm_truncCoord_le (by norm_num) xStar N).trans hxStar_M, hN⟩

/-- Intended-domain nonlinear degree-`2` Dirichlet multiplicative polynomial norm-ball witness in
`ℓ^3(ℕ+, ℂ)`: applying `exists_exact_solution_multPoly_of_approx` to finite-support coordinate
truncations yields nonzero right-hand sides `b : ℕ+ → ℂ`, `M > 0`, and a nonzero solution
`x ∈ ℓ^3(ℕ+, ℂ)` with `‖x‖ ≤ M` solving the infinite degree-`2` Dirichlet system. -/
theorem exists_nontrivial_quadratic_dirichlet_multPoly_norm_solution :
    ∃ (b : ℕ+ → ℂ) (M : ℝ) (x : lp (α := ℕ+) (fun _ ↦ ℂ) 3),
      (∀ i : ℕ+, b i ≠ 0) ∧ 0 < M ∧ x ≠ 0 ∧ ‖x‖ ≤ M ∧
      ∀ i : ℕ+,
        multPolyEval
          (dirichletMultPolyCoeffs (D := 2) (q := 3) (by norm_num)
            (fun d ↦ ((i : ℕ) + (d : ℕ) : ℂ)) (quadratic_dirichlet_re_gt i)) x = b i := by
  obtain ⟨b, M, hb_ne, hM, happrox_fin⟩ := exists_finitelySupported_quadratic_dirichlet_approx
  let a : ℕ+ → MultPolyCoeffs ℂ 2 3 :=
    fun i ↦ dirichletMultPolyCoeffs (D := 2) (q := 3) (by norm_num)
      (fun d ↦ ((i : ℕ) + (d : ℕ) : ℂ)) (quadratic_dirichlet_re_gt i)
  obtain ⟨x, hxM, hx⟩ := exists_exact_solution_multPoly_of_approx (D := 2) (q := 3) (by decide)
    (by norm_num) a hM b fun ε hε S ↦ by
      obtain ⟨_, y, -, -, hyM, hyS⟩ := happrox_fin ε hε S
      exact ⟨y, hyM, hyS⟩
  have hx_ne : x ≠ 0 := by
    intro h0
    have h1 := hx 1
    rw [h0, multPolyEval_zero_right] at h1
    exact hb_ne 1 h1.symm
  exact ⟨b, M, x, hb_ne, hM, hx_ne, hxM, hx⟩

/-- Intended-domain nonlinear degree-`2` Dirichlet multiplicative polynomial coordinate-bounded
witness in `ℓ^3(ℕ+, ℂ)`: applying `exists_exact_solution_multPoly_of_coord_bound` to finite-support
coordinate truncations yields nonzero right-hand sides `b : ℕ+ → ℂ` and a nonzero solution
`x ∈ ℓ^3(ℕ+, ℂ)` satisfying `‖x j‖ ≤ (1 / 2) ^ (j : ℕ)` for all `j : ℕ+` and solving the infinite
degree-`2` Dirichlet multiplicative polynomial system. -/
theorem exists_nontrivial_quadratic_dirichlet_multPoly_solution :
    ∃ (b : ℕ+ → ℂ) (x : lp (α := ℕ+) (fun _ ↦ ℂ) 3),
      (∀ i : ℕ+, b i ≠ 0) ∧ x ≠ 0 ∧
      (∀ j : ℕ+, ‖x j‖ ≤ (1 / 2 : ℝ) ^ (j : ℕ)) ∧
      ∀ i : ℕ+,
        multPolyEval
          (dirichletMultPolyCoeffs (D := 2) (q := 3) (by norm_num)
            (fun d ↦ ((i : ℕ) + (d : ℕ) : ℂ)) (quadratic_dirichlet_re_gt i)) x = b i := by
  obtain ⟨b, _, hb_ne, _, happrox_fin⟩ := exists_finitelySupported_quadratic_dirichlet_approx
  let m : lp (α := ℕ+) (fun _ ↦ ℝ) 3 := ⟨fun j ↦ (1 / 2 : ℝ) ^ (j : ℕ), memℓp_half_pow_three_real⟩
  have hm : ∀ j : ℕ+, 0 ≤ m j := fun j ↦ by
    change (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (j : ℕ)
    positivity
  let a : ℕ+ → MultPolyCoeffs ℂ 2 3 :=
    fun i ↦ dirichletMultPolyCoeffs (D := 2) (q := 3) (by norm_num)
      (fun d ↦ ((i : ℕ) + (d : ℕ) : ℂ)) (quadratic_dirichlet_re_gt i)
  obtain ⟨x, hxm, hx⟩ := exists_exact_solution_multPoly_of_coord_bound (D := 2) (q := 3) (by decide)
    (by norm_num) a b m hm fun ε hε S ↦ by
      obtain ⟨_, y, -, hym, -, hyS⟩ := happrox_fin ε hε S
      exact ⟨y, hym, hyS⟩
  have hx_ne : x ≠ 0 := by
    intro h0
    have h1 := hx 1
    rw [h0, multPolyEval_zero_right] at h1
    exact hb_ne 1 h1.symm
  exact ⟨b, x, hb_ne, hx_ne, hxm, hx⟩

end Papers.arxiv_2405_01766

end
