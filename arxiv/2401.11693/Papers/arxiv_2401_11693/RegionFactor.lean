module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hannah K. Wayment-Steele, "A translation of
   "On the positive representation of polynomials" by Ernst Meissner", arXiv:2401.11693 (v1),
   https://arxiv.org/abs/2401.11693v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Polynomial.RealNonnegative
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2401_11693.Defs

import PaperLib.FieldTheory.IsRealClosed.Polynomial
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Representation Factors for Open Annular Sector Regions

This module formalizes Section 1.3 ("Construction of the representation factors via a region $G$")
of Ernst Meissner's 1911 paper *Über positive Darstellungen von Polynomen* (English translation in
`arXiv:2401.11693v1`), constructing a single positive-coefficient polynomial $G(x)$ that
simultaneously clears all irreducible real quadratic factors whose complex roots lie in a given
open circular slit/annular sector $G(r_1, r_2, \psi)$.

## Main declarations

* `Papers.arxiv_2401_11693.regionAlphaOne`, `Papers.arxiv_2401_11693.regionAlpha`:
  Meissner's sequence $\alpha_1 > 2 \cos \psi / (r_1 / r_2)$ and
  $\alpha_k = \alpha_1^k (\cos \psi)^{k(k-1)}$.
* `Papers.arxiv_2401_11693.regionDeg`: minimal degree $n \ge 1$ satisfying
  $(\cos \psi)^{2n-1} < 1 / (2 \alpha_1)$.
* `Papers.arxiv_2401_11693.regionFactorPoly`: the representation factor polynomial
  $G(x) = \sum_{k=0}^n (\alpha_k / r_2^k) x^k$ of the annular sector $G(r_1, r_2, \psi)$, together
  with `hasPositiveCoeffs_regionFactorPoly`.
* `Papers.arxiv_2401_11693.regionBeta`, `Papers.arxiv_2401_11693.regionGamma`: the expanded
  product coefficients $\beta_k$ of $(x^2 - 2 r \cos \phi \, x + r^2) G(x)$ and their
  angle-boundary lower bounds $\gamma_k$, with `quadratic_mul_regionFactorPoly_eq`,
  `regionGamma_nonneg`, `regionGamma_lt_regionBeta`, and
  `hasPositiveCoeffs_quadratic_mul_regionFactorPoly`.
* `Papers.arxiv_2401_11693.hasPositiveCoeffs_mul_regionFactorPoly_of_roots_mem_annularSector`
  and `Papers.arxiv_2401_11693.hasPositiveCoeffs_mul_regionFactorPoly_pow`: root-containment
  bridges showing that multiplying any monic irreducible real quadratic (or positive-on-$[0,\infty)$
  polynomial of degree $\le 2m$) whose complex roots lie in `annularSector r₁ r₂ ψ` by
  `regionFactorPoly r₁ r₂ ψ` (respectively its $m$-th power) yields strictly positive coefficients.

## Source correspondence

In `Positive_Rational_Polynomials.tex`:

* Section 1.3 (`eq. (7)`, lines 253–265, Fig. 7): parameter region $r_1 < r < r_2$,
  $\psi < \phi \le \pi$.
* Section 1.3 (`eq. (8)`, lines 274–308): `regionFactorPoly`, `regionBeta`,
  `quadratic_mul_regionFactorPoly_eq`.
* Section 1.3 (`eq. (9)`, lines 309–350): `regionGamma`, `regionAlphaOne`, `regionAlpha`,
  `regionDeg`, `regionGamma_zero_eq`, `regionGamma_of_one_le_of_lt_eq`, `regionGamma_deg_eq`,
  `regionGamma_lt_regionBeta`, `hasPositiveCoeffs_quadratic_mul_regionFactorPoly`.

## Formalization Notes

* In `Positive_Rational_Polynomials.tex`, Section 1.3 (lines 293
  and 317), the display equations for $\beta_n$ and $\gamma_n$ contain a typographical index slip
  writing $-2\alpha_{n-1}\xi\cos\phi + \alpha_{n-1}$ and $-2\alpha_{n-1}\xi\cos\psi + \alpha_{n-1}$
  instead of $-2\alpha_n\xi\cos\phi + \alpha_{n-1}$ and $-2\alpha_n\xi\cos\psi + \alpha_{n-1}$; line
  344 immediately uses the true formula $\gamma_n = \alpha_{n-1} - 2\alpha_n\xi\cos\psi$ to obtain
  $\gamma_n = \alpha_{n-1}(1 - 2\alpha_1\xi(\cos\psi)^{2n-1})$.
-/

public section

namespace Papers.arxiv_2401_11693

open Polynomial

section SequenceDefs

/-- Explicit choice $\alpha_1 = 2 \cos \psi / (r_1 / r_2) + 1$ satisfying Meissner's inequality
$\alpha_1 > 2 \cos \psi / \varepsilon$ where $\varepsilon = r_1 / r_2$. -/
@[expose] noncomputable def regionAlphaOne (r₁ r₂ ψ : ℝ) : ℝ :=
  2 * Real.cos ψ / (r₁ / r₂) + 1

/-- Unfolding equation for `regionAlphaOne`. -/
theorem regionAlphaOne_def (r₁ r₂ ψ : ℝ) :
    regionAlphaOne r₁ r₂ ψ = 2 * Real.cos ψ / (r₁ / r₂) + 1 :=
  rfl

/-- Strict lower bound `2 * Real.cos ψ / (r₁ / r₂) < regionAlphaOne r₁ r₂ ψ`. -/
theorem regionAlphaOne_gt_two_cos_div (r₁ r₂ ψ : ℝ) :
    2 * Real.cos ψ / (r₁ / r₂) < regionAlphaOne r₁ r₂ ψ := by
  rw [regionAlphaOne_def]
  linarith

/-- Positivity of `regionAlphaOne r₁ r₂ ψ` on the annular sector parameter domain `0 < r₁ < r₂`,
`0 < ψ < π / 2`. -/
theorem regionAlphaOne_pos {r₁ r₂ ψ : ℝ} (hr₁ : 0 < r₁) (hr₂ : r₁ < r₂) (hψ₀ : 0 < ψ)
    (hψ₁ : ψ < Real.pi / 2) : 0 < regionAlphaOne r₁ r₂ ψ := by
  have hcos : 0 < Real.cos ψ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hψ₁⟩
  have hε : 0 < r₁ / r₂ := div_pos hr₁ (hr₁.trans hr₂)
  have hdiv : 0 < 2 * Real.cos ψ / (r₁ / r₂) := div_pos (mul_pos two_pos hcos) hε
  linarith [regionAlphaOne_gt_two_cos_div r₁ r₂ ψ]

/-- Meissner's geometric-quadratic sequence $\alpha_k = \alpha_1^k (\cos \psi)^{k(k-1)}$ used to
build the uniform representation factor of the annular sector $G(r_1, r_2, \psi)$. -/
@[expose] noncomputable def regionAlpha (r₁ r₂ ψ : ℝ) (k : ℕ) : ℝ :=
  regionAlphaOne r₁ r₂ ψ ^ k * Real.cos ψ ^ (k * (k - 1))

/-- Unfolding equation for `regionAlpha`. -/
theorem regionAlpha_def (r₁ r₂ ψ : ℝ) (k : ℕ) :
    regionAlpha r₁ r₂ ψ k = regionAlphaOne r₁ r₂ ψ ^ k * Real.cos ψ ^ (k * (k - 1)) :=
  rfl

/-- Base value $\alpha_0 = 1$. -/
@[simp]
theorem regionAlpha_zero (r₁ r₂ ψ : ℝ) : regionAlpha r₁ r₂ ψ 0 = 1 := by
  simp [regionAlpha_def]

/-- First value $\alpha_1$ agrees with `regionAlphaOne`. -/
@[simp]
theorem regionAlpha_one (r₁ r₂ ψ : ℝ) : regionAlpha r₁ r₂ ψ 1 = regionAlphaOne r₁ r₂ ψ := by
  simp [regionAlpha_def]

/-- Every term `regionAlpha r₁ r₂ ψ k` is strictly positive for `0 < r₁ < r₂` and
`0 < ψ < π / 2`. -/
theorem regionAlpha_pos {r₁ r₂ ψ : ℝ} (hr₁ : 0 < r₁) (hr₂ : r₁ < r₂) (hψ₀ : 0 < ψ)
    (hψ₁ : ψ < Real.pi / 2) (k : ℕ) : 0 < regionAlpha r₁ r₂ ψ k := by
  have hα₁ : 0 < regionAlphaOne r₁ r₂ ψ := regionAlphaOne_pos hr₁ hr₂ hψ₀ hψ₁
  have hcos : 0 < Real.cos ψ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hψ₁⟩
  rw [regionAlpha_def]
  exact mul_pos (pow_pos hα₁ k) (pow_pos hcos _)

/-- One-step ratio recurrence $\alpha_k = \alpha_{k-1} \cdot \alpha_1 (\cos \psi)^{2k-2}$ for
`1 ≤ k`. -/
theorem regionAlpha_eq_prev_mul (r₁ r₂ ψ : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    regionAlpha r₁ r₂ ψ k =
      regionAlpha r₁ r₂ ψ (k - 1) * (regionAlphaOne r₁ r₂ ψ * Real.cos ψ ^ (2 * k - 2)) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  simp only [regionAlpha_def, Nat.add_sub_cancel]
  have hexp : (m + 1) * m = m * (m - 1) + (2 * (m + 1) - 2) := by
    cases m with
    | zero => simp
    | succ j =>
      have hj : j + 1 - 1 = j := Nat.add_sub_cancel j 1
      have hsub : 2 * (j + 1 + 1) - 2 = 2 * j + 2 := by omega
      rw [hj, hsub]
      ring
  rw [hexp, pow_add, pow_succ]
  ring

/-- Two-step ratio recurrence $\alpha_{k+1} = \alpha_{k-1} (\alpha_1 (\cos \psi)^{2k-1})^2$ for
`1 ≤ k`. -/
theorem regionAlpha_succ_eq_prev_mul_sq (r₁ r₂ ψ : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    regionAlpha r₁ r₂ ψ (k + 1) =
      regionAlpha r₁ r₂ ψ (k - 1) * (regionAlphaOne r₁ r₂ ψ * Real.cos ψ ^ (2 * k - 1)) ^ 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  simp only [regionAlpha_def, Nat.add_sub_cancel]
  have hexp : (m + 2) * (m + 1) = m * (m - 1) + 2 * (2 * (m + 1) - 1) := by
    cases m with
    | zero => simp
    | succ j =>
      have hj : j + 1 - 1 = j := Nat.add_sub_cancel j 1
      have hsub : 2 * (j + 1 + 1) - 1 = 2 * j + 3 := by omega
      rw [hj, hsub]
      ring
  have hcos :
      Real.cos ψ ^ (m * (m - 1) + 2 * (2 * (m + 1) - 1)) =
        Real.cos ψ ^ (m * (m - 1)) * (Real.cos ψ ^ (2 * (m + 1) - 1)) ^ 2 := by
    rw [pow_add, mul_comm 2 (2 * (m + 1) - 1), pow_mul, pow_mul]
  have hαexp :
      regionAlphaOne r₁ r₂ ψ ^ (m + 1 + 1) =
        regionAlphaOne r₁ r₂ ψ ^ m * regionAlphaOne r₁ r₂ ψ ^ 2 := by
    ring
  rw [hexp, hcos, hαexp]
  ring

/-- Existence of a positive integer $n \ge 1$ satisfying Meissner's stopping criterion
$(\cos \psi)^{2n-1} < 1 / (2 \alpha_1)$ whenever $0 < r_1 < r_2$ and $0 < \psi < \pi / 2$. -/
theorem exists_regionDeg {r₁ r₂ ψ : ℝ} (hr₁ : 0 < r₁) (hr₂ : r₁ < r₂) (hψ₀ : 0 < ψ)
    (hψ₁ : ψ < Real.pi / 2) :
    ∃ n : ℕ, 1 ≤ n ∧ Real.cos ψ ^ (2 * n - 1) < 1 / (2 * regionAlphaOne r₁ r₂ ψ) := by
  have hcos_pos : 0 < Real.cos ψ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hψ₁⟩
  have hcos_lt_one : Real.cos ψ < 1 := by
    have hlt := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [Real.pi_pos]) hψ₀
    simpa using hlt
  have hα₁ : 0 < regionAlphaOne r₁ r₂ ψ := regionAlphaOne_pos hr₁ hr₂ hψ₀ hψ₁
  have hbound : 0 < 1 / (2 * regionAlphaOne r₁ r₂ ψ) :=
    one_div_pos.mpr (mul_pos two_pos hα₁)
  obtain ⟨m, hm⟩ :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hcos_pos.le hcos_lt_one).eventually
      (gt_mem_nhds hbound)).exists
  refine ⟨m + 1, by omega, ?_⟩
  have hle : Real.cos ψ ^ (2 * (m + 1) - 1) ≤ Real.cos ψ ^ m :=
    pow_le_pow_of_le_one hcos_pos.le hcos_lt_one.le (by omega)
  exact lt_of_le_of_lt hle hm

/-- Minimal degree $n \ge 1$ chosen for the representation factor polynomial $G(x)$ so that
$(\cos \psi)^{2n-1} < 1 / (2 \alpha_1)$ on valid parameter domains (and `1` otherwise). -/
@[expose] noncomputable def regionDeg (r₁ r₂ ψ : ℝ) : ℕ := by
  classical
  exact if h : ∃ n : ℕ, 1 ≤ n ∧ Real.cos ψ ^ (2 * n - 1) < 1 / (2 * regionAlphaOne r₁ r₂ ψ) then
    Nat.find h
  else 1

/-- `regionDeg r₁ r₂ ψ` is always at least `1`. -/
theorem one_le_regionDeg (r₁ r₂ ψ : ℝ) : 1 ≤ regionDeg r₁ r₂ ψ := by
  classical
  unfold regionDeg
  split_ifs with h
  · exact (Nat.find_spec h).1
  · exact le_rfl

/-- Specification of `regionDeg r₁ r₂ ψ` on `0 < r₁ < r₂`, `0 < ψ < π / 2`: `1 ≤ n` and
$(\cos \psi)^{2n-1} < 1 / (2 \alpha_1)$. -/
theorem regionDeg_spec {r₁ r₂ ψ : ℝ} (hr₁ : 0 < r₁) (hr₂ : r₁ < r₂) (hψ₀ : 0 < ψ)
    (hψ₁ : ψ < Real.pi / 2) :
    1 ≤ regionDeg r₁ r₂ ψ ∧
      Real.cos ψ ^ (2 * regionDeg r₁ r₂ ψ - 1) < 1 / (2 * regionAlphaOne r₁ r₂ ψ) := by
  classical
  have hex := exists_regionDeg hr₁ hr₂ hψ₀ hψ₁
  unfold regionDeg
  split_ifs with h
  · exact Nat.find_spec h
  · exact (h hex).elim

/-- Meissner's representation factor polynomial
$G(x) = \sum_{k=0}^n \frac{\alpha_k}{r_2^k} x^k$ for the annular sector $G(r_1, r_2, \psi)$. -/
@[expose] noncomputable def regionFactorPoly (r₁ r₂ ψ : ℝ) : ℝ[X] :=
  ∑ k ∈ Finset.range (regionDeg r₁ r₂ ψ + 1), C (regionAlpha r₁ r₂ ψ k / r₂ ^ k) * X ^ k

/-- Unfolding equation for `regionFactorPoly`. -/
theorem regionFactorPoly_def (r₁ r₂ ψ : ℝ) :
    regionFactorPoly r₁ r₂ ψ =
      ∑ k ∈ Finset.range (regionDeg r₁ r₂ ψ + 1), C (regionAlpha r₁ r₂ ψ k / r₂ ^ k) * X ^ k :=
  rfl

/-- Coefficient formula for `regionFactorPoly r₁ r₂ ψ`. -/
@[simp]
theorem coeff_regionFactorPoly (r₁ r₂ ψ : ℝ) (k : ℕ) :
    (regionFactorPoly r₁ r₂ ψ).coeff k =
      if k ≤ regionDeg r₁ r₂ ψ then regionAlpha r₁ r₂ ψ k / r₂ ^ k else 0 := by
  rw [regionFactorPoly_def, finsetSum_coeff]
  by_cases hk : k ≤ regionDeg r₁ r₂ ψ
  · rw [ite_eq_left_iff.mpr (fun h ↦ (h hk).elim),
      Finset.sum_eq_single k (fun i _ hi ↦ by simp [coeff_C_mul, coeff_X_pow, hi.symm])
        (fun h ↦ (h (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).elim)]
    simp
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hk h).elim), Finset.sum_eq_zero]
    intro i hi
    have hne : k ≠ i := by rw [Finset.mem_range] at hi; omega
    simp [coeff_C_mul, coeff_X_pow, hne]

/-- Natural degree of `regionFactorPoly r₁ r₂ ψ` equals `regionDeg r₁ r₂ ψ` when `0 < r₁ < r₂` and
`0 < ψ < π / 2`. -/
theorem natDegree_regionFactorPoly {r₁ r₂ ψ : ℝ} (hr₁ : 0 < r₁) (hr₂ : r₁ < r₂) (hψ₀ : 0 < ψ)
    (hψ₁ : ψ < Real.pi / 2) :
    (regionFactorPoly r₁ r₂ ψ).natDegree = regionDeg r₁ r₂ ψ := by
  have hr₂_pos : 0 < r₂ := hr₁.trans hr₂
  refine le_antisymm ?_ ?_
  · refine natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ ?_
    rw [coeff_regionFactorPoly, ite_eq_right_iff.mpr (fun h ↦ by omega)]
  · refine le_natDegree_of_ne_zero ?_
    rw [coeff_regionFactorPoly, ite_eq_left_iff.mpr (fun h ↦ (h le_rfl).elim)]
    exact div_ne_zero (regionAlpha_pos hr₁ hr₂ hψ₀ hψ₁ _).ne' (pow_ne_zero _ hr₂_pos.ne')

/-- For `0 < r₁ < r₂` and `0 < ψ < π / 2`, the representation factor `regionFactorPoly r₁ r₂ ψ`
has strictly positive coefficients. -/
theorem hasPositiveCoeffs_regionFactorPoly {r₁ r₂ ψ : ℝ} (hr₁ : 0 < r₁) (hr₂ : r₁ < r₂)
    (hψ₀ : 0 < ψ) (hψ₁ : ψ < Real.pi / 2) :
    HasPositiveCoeffs (regionFactorPoly r₁ r₂ ψ) := by
  have hr₂_pos : 0 < r₂ := hr₁.trans hr₂
  have hdeg := natDegree_regionFactorPoly hr₁ hr₂ hψ₀ hψ₁
  have hne : regionFactorPoly r₁ r₂ ψ ≠ 0 := by
    intro h0
    have hcoeff := congrArg (fun p : ℝ[X] ↦ p.coeff 0) h0
    simp at hcoeff
  refine ⟨hne, fun i hi ↦ ?_⟩
  rw [hdeg] at hi
  rw [coeff_regionFactorPoly, ite_eq_left_iff.mpr (fun h ↦ (h hi).elim)]
  exact div_pos (regionAlpha_pos hr₁ hr₂ hψ₀ hψ₁ i) (pow_pos hr₂_pos i)

end SequenceDefs

section ProductAndBounds

/-- Normalized middle coefficients $\beta_k$ ($0 \le k \le n$) in the product expansion
$(x^2 - 2 r \cos \phi \, x + r^2) G(x)$, with $\xi = r / r_2$. -/
@[expose] noncomputable def regionBeta (r₁ r₂ ψ r φ : ℝ) (k : ℕ) : ℝ :=
  let n := regionDeg r₁ r₂ ψ
  let ξ := r / r₂
  if k = 0 then
    regionAlpha r₁ r₂ ψ 1 * ξ - 2 * regionAlpha r₁ r₂ ψ 0 * Real.cos φ
  else if k < n then
    regionAlpha r₁ r₂ ψ (k + 1) * ξ ^ 2 - 2 * regionAlpha r₁ r₂ ψ k * ξ * Real.cos φ +
      regionAlpha r₁ r₂ ψ (k - 1)
  else
    regionAlpha r₁ r₂ ψ (n - 1) - 2 * regionAlpha r₁ r₂ ψ n * ξ * Real.cos φ

/-- Evaluation of `regionBeta` at `k = 0`. -/
@[simp]
theorem regionBeta_zero (r₁ r₂ ψ r φ : ℝ) :
    regionBeta r₁ r₂ ψ r φ 0 =
      regionAlpha r₁ r₂ ψ 1 * (r / r₂) - 2 * regionAlpha r₁ r₂ ψ 0 * Real.cos φ := by
  simp [regionBeta]

/-- Evaluation of `regionBeta` for `1 ≤ k < regionDeg r₁ r₂ ψ`. -/
theorem regionBeta_of_one_le_of_lt (r₁ r₂ ψ r φ : ℝ) {k : ℕ} (hk₁ : 1 ≤ k)
    (hkn : k < regionDeg r₁ r₂ ψ) :
    regionBeta r₁ r₂ ψ r φ k =
      regionAlpha r₁ r₂ ψ (k + 1) * (r / r₂) ^ 2 -
        2 * regionAlpha r₁ r₂ ψ k * (r / r₂) * Real.cos φ + regionAlpha r₁ r₂ ψ (k - 1) := by
  simp [regionBeta, Nat.ne_of_gt hk₁, hkn]

/-- Evaluation of `regionBeta` at `k = regionDeg r₁ r₂ ψ`. -/
@[simp]
theorem regionBeta_deg (r₁ r₂ ψ r φ : ℝ) :
    regionBeta r₁ r₂ ψ r φ (regionDeg r₁ r₂ ψ) =
      regionAlpha r₁ r₂ ψ (regionDeg r₁ r₂ ψ - 1) -
        2 * regionAlpha r₁ r₂ ψ (regionDeg r₁ r₂ ψ) * (r / r₂) * Real.cos φ := by
  have hn : regionDeg r₁ r₂ ψ ≠ 0 := by linarith [one_le_regionDeg r₁ r₂ ψ]
  simp [regionBeta, hn]

/-- Angle-boundary lower-bound coefficients $\gamma_k$ ($0 \le k \le n$) obtained by replacing
$\cos \phi$ with $\cos \psi$ in `regionBeta`, with $\xi = r / r_2$. -/
@[expose] noncomputable def regionGamma (r₁ r₂ ψ r : ℝ) (k : ℕ) : ℝ :=
  let n := regionDeg r₁ r₂ ψ
  let ξ := r / r₂
  if k = 0 then
    regionAlpha r₁ r₂ ψ 1 * ξ - 2 * regionAlpha r₁ r₂ ψ 0 * Real.cos ψ
  else if k < n then
    regionAlpha r₁ r₂ ψ (k + 1) * ξ ^ 2 - 2 * regionAlpha r₁ r₂ ψ k * ξ * Real.cos ψ +
      regionAlpha r₁ r₂ ψ (k - 1)
  else
    regionAlpha r₁ r₂ ψ (n - 1) - 2 * regionAlpha r₁ r₂ ψ n * ξ * Real.cos ψ

/-- `regionGamma r₁ r₂ ψ r k` coincides with `regionBeta r₁ r₂ ψ r ψ k`. -/
theorem regionGamma_eq_regionBeta (r₁ r₂ ψ r : ℝ) (k : ℕ) :
    regionGamma r₁ r₂ ψ r k = regionBeta r₁ r₂ ψ r ψ k :=
  rfl

/-- Evaluation of `regionGamma` at `k = 0`. -/
@[simp]
theorem regionGamma_zero (r₁ r₂ ψ r : ℝ) :
    regionGamma r₁ r₂ ψ r 0 =
      regionAlpha r₁ r₂ ψ 1 * (r / r₂) - 2 * regionAlpha r₁ r₂ ψ 0 * Real.cos ψ := by
  simp [regionGamma]

/-- Evaluation of `regionGamma` for `1 ≤ k < regionDeg r₁ r₂ ψ`. -/
theorem regionGamma_of_one_le_of_lt (r₁ r₂ ψ r : ℝ) {k : ℕ} (hk₁ : 1 ≤ k)
    (hkn : k < regionDeg r₁ r₂ ψ) :
    regionGamma r₁ r₂ ψ r k =
      regionAlpha r₁ r₂ ψ (k + 1) * (r / r₂) ^ 2 -
        2 * regionAlpha r₁ r₂ ψ k * (r / r₂) * Real.cos ψ + regionAlpha r₁ r₂ ψ (k - 1) := by
  simp [regionGamma, Nat.ne_of_gt hk₁, hkn]

/-- Evaluation of `regionGamma` at `k = regionDeg r₁ r₂ ψ`. -/
@[simp]
theorem regionGamma_deg (r₁ r₂ ψ r : ℝ) :
    regionGamma r₁ r₂ ψ r (regionDeg r₁ r₂ ψ) =
      regionAlpha r₁ r₂ ψ (regionDeg r₁ r₂ ψ - 1) -
        2 * regionAlpha r₁ r₂ ψ (regionDeg r₁ r₂ ψ) * (r / r₂) * Real.cos ψ := by
  have hn : regionDeg r₁ r₂ ψ ≠ 0 := by linarith [one_le_regionDeg r₁ r₂ ψ]
  simp [regionGamma, hn]

private lemma coeff_quadratic_mul (a b : ℝ) (g : ℝ[X]) (m : ℕ) :
    ((X ^ 2 - C a * X + C b) * g).coeff m =
      (if 2 ≤ m then g.coeff (m - 2) else 0) -
        a * (if 1 ≤ m then g.coeff (m - 1) else 0) + b * g.coeff m := by
  have hdecomp :
      (X ^ 2 - C a * X + C b) * g = X ^ 2 * g - C a * (X * g) + C b * g := by
    ring
  rw [hdecomp, coeff_add, coeff_sub, coeff_X_pow_mul', coeff_C_mul, ← pow_one X,
    coeff_X_pow_mul', coeff_C_mul]

private lemma coeff_sum_Icc_shift (n : ℕ) (f : ℕ → ℝ) (m : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, C (f k) * X ^ (k + 1)).coeff m =
      if 1 ≤ m - 1 ∧ m - 1 ≤ n ∧ 2 ≤ m then f (m - 1) else 0 := by
  rw [finsetSum_coeff]
  by_cases hm : 1 ≤ m - 1 ∧ m - 1 ≤ n ∧ 2 ≤ m
  · have hmem : m - 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨hm.1, hm.2.1⟩
    rw [ite_eq_left_iff.mpr (fun h ↦ (h hm).elim), Finset.sum_eq_single (m - 1)]
    · have hm1 : m - 1 + 1 = m := by omega
      simp [coeff_C_mul, coeff_X_pow, hm1]
    · intro k _ hkne
      have hne : m ≠ k + 1 := by omega
      simp [coeff_C_mul, coeff_X_pow, hne]
    · intro hnot; exact (hnot hmem).elim
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hm h).elim), Finset.sum_eq_zero]
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hne : m ≠ k + 1 := by omega
    simp [coeff_C_mul, coeff_X_pow, hne]

private lemma ite_true_eq {α : Sort*} {P : Prop} [Decidable P] (h : P) (a b : α) :
    (if P then a else b) = a :=
  ite_eq_left_iff.mpr fun hn ↦ (hn h).elim

private lemma ite_false_eq {α : Sort*} {P : Prop} [Decidable P] (h : ¬ P) (a b : α) :
    (if P then a else b) = b :=
  ite_eq_right_iff.mpr fun hp ↦ (h hp).elim

private lemma coeff_regionProduct_rhs (r₁ r₂ ψ r φ : ℝ) (m : ℕ) :
    (C (regionAlpha r₁ r₂ ψ 0 * r ^ 2) + C (regionBeta r₁ r₂ ψ r φ 0 * r) * X +
        (∑ k ∈ Finset.Icc 1 (regionDeg r₁ r₂ ψ),
          C (regionBeta r₁ r₂ ψ r φ k / r₂ ^ (k - 1)) * X ^ (k + 1)) +
        C (regionAlpha r₁ r₂ ψ (regionDeg r₁ r₂ ψ) / r₂ ^ regionDeg r₁ r₂ ψ) *
          X ^ (regionDeg r₁ r₂ ψ + 2)).coeff m =
      (if m = 0 then regionAlpha r₁ r₂ ψ 0 * r ^ 2 else 0) +
        (if m = 1 then regionBeta r₁ r₂ ψ r φ 0 * r else 0) +
        (if 2 ≤ m ∧ m - 1 ≤ regionDeg r₁ r₂ ψ then
          regionBeta r₁ r₂ ψ r φ (m - 1) / r₂ ^ (m - 2) else 0) +
        (if m = regionDeg r₁ r₂ ψ + 2 then
          regionAlpha r₁ r₂ ψ (regionDeg r₁ r₂ ψ) / r₂ ^ regionDeg r₁ r₂ ψ else 0) := by
  rw [coeff_add, coeff_add, coeff_add, coeff_C, coeff_C_mul, coeff_X,
    coeff_sum_Icc_shift, coeff_C_mul, coeff_X_pow]
  have h1 : regionBeta r₁ r₂ ψ r φ 0 * r * (if 1 = m then (1 : ℝ) else 0) =
      if m = 1 then regionBeta r₁ r₂ ψ r φ 0 * r else 0 := by
    by_cases h : m = 1 <;> simp [h, eq_comm]
  have hmid : (if 1 ≤ m - 1 ∧ m - 1 ≤ regionDeg r₁ r₂ ψ ∧ 2 ≤ m then
        regionBeta r₁ r₂ ψ r φ (m - 1) / r₂ ^ (m - 1 - 1) else 0) =
      if 2 ≤ m ∧ m - 1 ≤ regionDeg r₁ r₂ ψ then
        regionBeta r₁ r₂ ψ r φ (m - 1) / r₂ ^ (m - 2) else 0 := by
    by_cases hm : 2 ≤ m ∧ m - 1 ≤ regionDeg r₁ r₂ ψ
    · have hm' : 1 ≤ m - 1 ∧ m - 1 ≤ regionDeg r₁ r₂ ψ ∧ 2 ≤ m := ⟨by omega, hm.2, hm.1⟩
      have hsub : m - 1 - 1 = m - 2 := by omega
      rw [ite_true_eq hm', ite_true_eq hm, hsub]
    · have hm' : ¬ (1 ≤ m - 1 ∧ m - 1 ≤ regionDeg r₁ r₂ ψ ∧ 2 ≤ m) := by omega
      rw [ite_false_eq hm', ite_false_eq hm]
  have htop : regionAlpha r₁ r₂ ψ (regionDeg r₁ r₂ ψ) / r₂ ^ regionDeg r₁ r₂ ψ *
        (if m = regionDeg r₁ r₂ ψ + 2 then (1 : ℝ) else 0) =
      if m = regionDeg r₁ r₂ ψ + 2 then
        regionAlpha r₁ r₂ ψ (regionDeg r₁ r₂ ψ) / r₂ ^ regionDeg r₁ r₂ ψ else 0 := by
    by_cases h : m = regionDeg r₁ r₂ ψ + 2 <;> simp [h]
  rw [h1, hmid, htop]

/-- Exact polynomial product identity (Eq. (8) of Meissner):
$(x^2 - 2 r \cos \phi \, x + r^2) G(x) = \alpha_0 r^2 + \beta_0 r x +
  \sum_{k=1}^n \frac{\beta_k}{r_2^{k-1}} x^{k+1} + \frac{\alpha_n}{r_2^n} x^{n+2}$. -/
theorem quadratic_mul_regionFactorPoly_eq (r₁ r₂ ψ r φ : ℝ) :
    (X ^ 2 - C (2 * r * Real.cos φ) * X + C (r ^ 2)) * regionFactorPoly r₁ r₂ ψ =
      C (regionAlpha r₁ r₂ ψ 0 * r ^ 2) + C (regionBeta r₁ r₂ ψ r φ 0 * r) * X +
        (∑ k ∈ Finset.Icc 1 (regionDeg r₁ r₂ ψ),
          C (regionBeta r₁ r₂ ψ r φ k / r₂ ^ (k - 1)) * X ^ (k + 1)) +
        C (regionAlpha r₁ r₂ ψ (regionDeg r₁ r₂ ψ) / r₂ ^ regionDeg r₁ r₂ ψ) *
          X ^ (regionDeg r₁ r₂ ψ + 2) := by
  have hn : 1 ≤ regionDeg r₁ r₂ ψ := one_le_regionDeg r₁ r₂ ψ
  ext m
  rw [coeff_quadratic_mul, coeff_regionProduct_rhs, coeff_regionFactorPoly,
    coeff_regionFactorPoly, coeff_regionFactorPoly]
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  rcases eq_or_ne m 1 with rfl | hm1
  · have hnot2 : ¬ (2 ≤ 1) := by omega
    have hnotmid : ¬ (2 ≤ 1 ∧ 1 - 1 ≤ regionDeg r₁ r₂ ψ) := by omega
    have hnetop : 1 ≠ regionDeg r₁ r₂ ψ + 2 := by omega
    rw [ite_false_eq hnot2, ite_true_eq (le_refl 1), Nat.sub_self, ite_true_eq (Nat.zero_le _),
      ite_true_eq hn, ite_false_eq one_ne_zero, ite_true_eq (rfl : (1 : ℕ) = 1),
      ite_false_eq hnotmid, ite_false_eq hnetop, regionBeta_zero, regionAlpha_zero,
      regionAlpha_one, pow_zero, pow_one, div_one]
    ring
  by_cases hmn : m ≤ regionDeg r₁ r₂ ψ
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have hk₁ : 1 ≤ k := by omega
    have hkn : k < regionDeg r₁ r₂ ψ := by omega
    have h2le : 2 ≤ k + 1 := by omega
    have h1le : 1 ≤ k + 1 := by omega
    have hsub2 : k + 1 - 2 = k - 1 := by omega
    have hsub1 : k + 1 - 1 = k := by omega
    have hne0 : k + 1 ≠ 0 := by omega
    have hne1 : k + 1 ≠ 1 := by omega
    have hmid : 2 ≤ k + 1 ∧ k ≤ regionDeg r₁ r₂ ψ := ⟨h2le, by omega⟩
    have hne_top : k + 1 ≠ regionDeg r₁ r₂ ψ + 2 := by omega
    rw [ite_true_eq h2le, ite_true_eq h1le, hsub2, hsub1,
      ite_true_eq (show k - 1 ≤ regionDeg r₁ r₂ ψ by omega),
      ite_true_eq (show k ≤ regionDeg r₁ r₂ ψ by omega), ite_true_eq hmn,
      ite_false_eq hne0, ite_false_eq hne1, ite_true_eq hmid, ite_false_eq hne_top,
      regionBeta_of_one_le_of_lt r₁ r₂ ψ r φ hk₁ hkn]
    have hpow_k : r₂ ^ k = r₂ ^ (k - 1) * r₂ := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
    have hpow_k1 : r₂ ^ (k + 1) = r₂ ^ (k - 1) * r₂ ^ 2 := by
      rw [pow_succ, hpow_k]; ring
    rw [hpow_k, hpow_k1]
    ring
  by_cases hmn1 : m = regionDeg r₁ r₂ ψ + 1
  · rw [hmn1]
    have h2le : 2 ≤ regionDeg r₁ r₂ ψ + 1 := by omega
    have h1le : 1 ≤ regionDeg r₁ r₂ ψ + 1 := by omega
    have hsub2 : regionDeg r₁ r₂ ψ + 1 - 2 = regionDeg r₁ r₂ ψ - 1 := by omega
    have hsub1 : regionDeg r₁ r₂ ψ + 1 - 1 = regionDeg r₁ r₂ ψ := by omega
    have hne0 : regionDeg r₁ r₂ ψ + 1 ≠ 0 := by omega
    have hne1 : regionDeg r₁ r₂ ψ + 1 ≠ 1 := by omega
    have hmid : 2 ≤ regionDeg r₁ r₂ ψ + 1 ∧
        regionDeg r₁ r₂ ψ ≤ regionDeg r₁ r₂ ψ := ⟨h2le, le_refl _⟩
    have hne_top : regionDeg r₁ r₂ ψ + 1 ≠ regionDeg r₁ r₂ ψ + 2 := by omega
    have hnot_top : ¬ (regionDeg r₁ r₂ ψ + 1 ≤ regionDeg r₁ r₂ ψ) := by omega
    rw [ite_true_eq h2le, ite_true_eq h1le, hsub2, hsub1,
      ite_true_eq (Nat.sub_le _ 1), ite_true_eq (le_refl _), ite_false_eq hnot_top,
      ite_false_eq hne0, ite_false_eq hne1, ite_true_eq hmid, ite_false_eq hne_top,
      regionBeta_deg]
    have hpow_n : r₂ ^ regionDeg r₁ r₂ ψ = r₂ ^ (regionDeg r₁ r₂ ψ - 1) * r₂ := by
      conv_lhs => rw [show regionDeg r₁ r₂ ψ = (regionDeg r₁ r₂ ψ - 1) + 1 by omega, pow_succ]
    rw [hpow_n]
    ring
  by_cases hmn2 : m = regionDeg r₁ r₂ ψ + 2
  · rw [hmn2]
    have h2le : 2 ≤ regionDeg r₁ r₂ ψ + 2 := by omega
    have h1le : 1 ≤ regionDeg r₁ r₂ ψ + 2 := by omega
    have hsub2 : regionDeg r₁ r₂ ψ + 2 - 2 = regionDeg r₁ r₂ ψ := by omega
    have hsub1 : regionDeg r₁ r₂ ψ + 2 - 1 = regionDeg r₁ r₂ ψ + 1 := by omega
    have hne0 : regionDeg r₁ r₂ ψ + 2 ≠ 0 := by omega
    have hne1 : regionDeg r₁ r₂ ψ + 2 ≠ 1 := by omega
    have hnot_mid : ¬ (2 ≤ regionDeg r₁ r₂ ψ + 2 ∧
        regionDeg r₁ r₂ ψ + 1 ≤ regionDeg r₁ r₂ ψ) := by omega
    have hnot_1 : ¬ (regionDeg r₁ r₂ ψ + 1 ≤ regionDeg r₁ r₂ ψ) := by omega
    have hnot_2 : ¬ (regionDeg r₁ r₂ ψ + 2 ≤ regionDeg r₁ r₂ ψ) := by omega
    rw [ite_true_eq h2le, ite_true_eq h1le, hsub2, hsub1,
      ite_true_eq (le_refl _), ite_false_eq hnot_1, ite_false_eq hnot_2,
      ite_false_eq hne0, ite_false_eq hne1, ite_false_eq hnot_mid, ite_true_eq rfl]
    ring
  · have hgt : regionDeg r₁ r₂ ψ + 2 < m := by omega
    have hnot_2 : ¬ (m - 2 ≤ regionDeg r₁ r₂ ψ) := by omega
    have hnot_1 : ¬ (m - 1 ≤ regionDeg r₁ r₂ ψ) := by omega
    have hnot_0 : ¬ (m ≤ regionDeg r₁ r₂ ψ) := by omega
    have hnot_mid : ¬ (2 ≤ m ∧ m - 1 ≤ regionDeg r₁ r₂ ψ) := by omega
    have h2le : 2 ≤ m := by omega
    have h1le : 1 ≤ m := by omega
    rw [ite_true_eq h2le, ite_true_eq h1le, ite_false_eq hnot_2, ite_false_eq hnot_1,
      ite_false_eq hnot_0, ite_false_eq hm0, ite_false_eq hm1, ite_false_eq hnot_mid,
      ite_false_eq hmn2]
    ring

/-- Factorized expression $\gamma_0 = \xi (\alpha_1 - 2 \cos \psi / \xi)$ for `r ≠ 0` and
`r₂ ≠ 0`. -/
theorem regionGamma_zero_eq (r₁ r₂ ψ r : ℝ) (hr : r ≠ 0) (hr₂ : r₂ ≠ 0) :
    regionGamma r₁ r₂ ψ r 0 =
      (r / r₂) * (regionAlphaOne r₁ r₂ ψ - 2 * Real.cos ψ / (r / r₂)) := by
  have hξ : r / r₂ ≠ 0 := div_ne_zero hr hr₂
  rw [regionGamma_zero, regionAlpha_one, regionAlpha_zero]
  field_simp [hξ]

/-- Strict positivity $\gamma_0 > 0$ when $0 < r_1 < r_2$, $0 < \psi < \pi / 2$, and $r_1 < r$. -/
theorem regionGamma_zero_pos {r₁ r₂ ψ r : ℝ} (hr₁ : 0 < r₁) (hr₂ : r₁ < r₂) (hψ₀ : 0 < ψ)
    (hψ₁ : ψ < Real.pi / 2) (hr_lo : r₁ < r) :
    0 < regionGamma r₁ r₂ ψ r 0 := by
  have hr₂_pos : 0 < r₂ := hr₁.trans hr₂
  have hr_pos : 0 < r := hr₁.trans hr_lo
  have hξ_pos : 0 < r / r₂ := div_pos hr_pos hr₂_pos
  have hε_lt_ξ : r₁ / r₂ < r / r₂ := div_lt_div_of_pos_right hr_lo hr₂_pos
  have hε_pos : 0 < r₁ / r₂ := div_pos hr₁ hr₂_pos
  have hcos : 0 < Real.cos ψ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hψ₁⟩
  have hdiv_lt : 2 * Real.cos ψ / (r / r₂) < 2 * Real.cos ψ / (r₁ / r₂) :=
    div_lt_div_of_pos_left (mul_pos two_pos hcos) hε_pos hε_lt_ξ
  rw [regionGamma_zero_eq r₁ r₂ ψ r hr_pos.ne' hr₂_pos.ne']
  exact mul_pos hξ_pos (by linarith [regionAlphaOne_gt_two_cos_div r₁ r₂ ψ])

/-- Exact completed-square identity
$\gamma_k = \alpha_{k-1} (\alpha_1 \xi (\cos \psi)^{2k-1} - 1)^2$ for $1 \le k < n$. -/
theorem regionGamma_of_one_le_of_lt_eq (r₁ r₂ ψ r : ℝ) {k : ℕ} (hk₁ : 1 ≤ k)
    (hkn : k < regionDeg r₁ r₂ ψ) :
    regionGamma r₁ r₂ ψ r k =
      regionAlpha r₁ r₂ ψ (k - 1) *
        (regionAlphaOne r₁ r₂ ψ * (r / r₂) * Real.cos ψ ^ (2 * k - 1) - 1) ^ 2 := by
  rw [regionGamma_of_one_le_of_lt r₁ r₂ ψ r hk₁ hkn,
    regionAlpha_succ_eq_prev_mul_sq r₁ r₂ ψ hk₁,
    regionAlpha_eq_prev_mul r₁ r₂ ψ hk₁]
  have hexp : 2 * k - 1 = (2 * k - 2) + 1 := by omega
  rw [hexp, pow_succ]
  ring

/-- Nonnegativity $\gamma_k \ge 0$ for $1 \le k < n$ when $0 < r_1 < r_2$ and $0 < \psi < \pi / 2$.
-/
theorem regionGamma_of_one_le_of_lt_nonneg {r₁ r₂ ψ r : ℝ} (hr₁ : 0 < r₁) (hr₂ : r₁ < r₂)
    (hψ₀ : 0 < ψ) (hψ₁ : ψ < Real.pi / 2) {k : ℕ} (hk₁ : 1 ≤ k)
    (hkn : k < regionDeg r₁ r₂ ψ) :
    0 ≤ regionGamma r₁ r₂ ψ r k := by
  rw [regionGamma_of_one_le_of_lt_eq r₁ r₂ ψ r hk₁ hkn]
  exact mul_nonneg (regionAlpha_pos hr₁ hr₂ hψ₀ hψ₁ _).le (sq_nonneg _)

/-- Exact factorization $\gamma_n = \alpha_{n-1} (1 - 2 \alpha_1 \xi (\cos \psi)^{2n-1})$ at the
top index $n = \mathrm{regionDeg}(r_1, r_2, \psi)$. -/
theorem regionGamma_deg_eq (r₁ r₂ ψ r : ℝ) :
    regionGamma r₁ r₂ ψ r (regionDeg r₁ r₂ ψ) =
      regionAlpha r₁ r₂ ψ (regionDeg r₁ r₂ ψ - 1) *
        (1 - 2 * regionAlphaOne r₁ r₂ ψ * (r / r₂) * Real.cos ψ ^ (2 * regionDeg r₁ r₂ ψ - 1)) := by
  have hn : 1 ≤ regionDeg r₁ r₂ ψ := one_le_regionDeg r₁ r₂ ψ
  rw [regionGamma_deg, regionAlpha_eq_prev_mul r₁ r₂ ψ hn]
  have hexp : 2 * regionDeg r₁ r₂ ψ - 1 = (2 * regionDeg r₁ r₂ ψ - 2) + 1 := by omega
  rw [hexp, pow_succ]
  ring

/-- Strict positivity $\gamma_n > 0$ when $0 < r_1 < r_2$, $0 < \psi < \pi / 2$, and $r < r_2$. -/
theorem regionGamma_deg_pos {r₁ r₂ ψ r : ℝ} (hr₁ : 0 < r₁) (hr₂ : r₁ < r₂) (hψ₀ : 0 < ψ)
    (hψ₁ : ψ < Real.pi / 2) (hr_hi : r < r₂) :
    0 < regionGamma r₁ r₂ ψ r (regionDeg r₁ r₂ ψ) := by
  have hr₂_pos : 0 < r₂ := hr₁.trans hr₂
  have hα₁ : 0 < regionAlphaOne r₁ r₂ ψ := regionAlphaOne_pos hr₁ hr₂ hψ₀ hψ₁
  have hcos : 0 < Real.cos ψ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hψ₁⟩
  have hspec := (regionDeg_spec hr₁ hr₂ hψ₀ hψ₁).2
  have hcos_pow_pos : 0 < Real.cos ψ ^ (2 * regionDeg r₁ r₂ ψ - 1) := pow_pos hcos _
  have hprod_lt :
      2 * regionAlphaOne r₁ r₂ ψ * Real.cos ψ ^ (2 * regionDeg r₁ r₂ ψ - 1) < 1 := by
    have hmul := mul_lt_mul_of_pos_left hspec (mul_pos two_pos hα₁)
    rwa [mul_one_div_cancel (mul_pos two_pos hα₁).ne'] at hmul
  have hξ_lt_one : r / r₂ < 1 := (div_lt_one hr₂_pos).mpr hr_hi
  have hrem_pos :
      0 < 1 - 2 * regionAlphaOne r₁ r₂ ψ * (r / r₂) * Real.cos ψ ^ (2 * regionDeg r₁ r₂ ψ - 1) := by
    have hstep :
        2 * regionAlphaOne r₁ r₂ ψ * (r / r₂) * Real.cos ψ ^ (2 * regionDeg r₁ r₂ ψ - 1) <
          2 * regionAlphaOne r₁ r₂ ψ * 1 * Real.cos ψ ^ (2 * regionDeg r₁ r₂ ψ - 1) := by
      have hpos1 : 0 < 2 * regionAlphaOne r₁ r₂ ψ := mul_pos two_pos hα₁
      exact mul_lt_mul_of_pos_right
        (mul_lt_mul_of_pos_left hξ_lt_one hpos1) hcos_pow_pos
    linarith
  rw [regionGamma_deg_eq]
  exact mul_pos (regionAlpha_pos hr₁ hr₂ hψ₀ hψ₁ _) hrem_pos

/-- Nonnegativity $\gamma_k \ge 0$ for all $k \le n$ whenever $0 < r_1 < r < r_2$ and
$0 < \psi < \pi / 2$. -/
theorem regionGamma_nonneg {r₁ r₂ ψ r : ℝ} (hr₁ : 0 < r₁) (hr₂ : r₁ < r₂) (hψ₀ : 0 < ψ)
    (hψ₁ : ψ < Real.pi / 2) (hr_lo : r₁ < r) (hr_hi : r < r₂) {k : ℕ}
    (hk : k ≤ regionDeg r₁ r₂ ψ) :
    0 ≤ regionGamma r₁ r₂ ψ r k := by
  rcases eq_or_ne k 0 with rfl | hk0
  · exact (regionGamma_zero_pos hr₁ hr₂ hψ₀ hψ₁ hr_lo).le
  rcases lt_or_eq_of_le hk with hkn | rfl
  · exact regionGamma_of_one_le_of_lt_nonneg hr₁ hr₂ hψ₀ hψ₁ (Nat.pos_of_ne_zero hk0) hkn
  · exact (regionGamma_deg_pos hr₁ hr₂ hψ₀ hψ₁ hr_hi).le

/-- Strict comparison $\gamma_k < \beta_k$ for all $k \le n$ whenever
`QuadraticInRegion r₁ r₂ ψ r φ` holds ($r_1 < r < r_2$ and $\psi < \phi \le \pi$) with
$0 < r_1 < r_2$ and $0 < \psi < \pi / 2$. -/
theorem regionGamma_lt_regionBeta {r₁ r₂ ψ r φ : ℝ} (hr₁ : 0 < r₁) (hr₂ : r₁ < r₂)
    (hψ₀ : 0 < ψ) (hψ₁ : ψ < Real.pi / 2) (hq : QuadraticInRegion r₁ r₂ ψ r φ) {k : ℕ}
    (hk : k ≤ regionDeg r₁ r₂ ψ) :
    regionGamma r₁ r₂ ψ r k < regionBeta r₁ r₂ ψ r φ k := by
  obtain ⟨hr_lo, hr_hi, hψφ, hφ_pi⟩ := hq
  have hr₂_pos : 0 < r₂ := hr₁.trans hr₂
  have hr_pos : 0 < r := hr₁.trans hr_lo
  have hξ_pos : 0 < r / r₂ := div_pos hr_pos hr₂_pos
  have hcos_lt : Real.cos φ < Real.cos ψ :=
    Real.cos_lt_cos_of_nonneg_of_le_pi hψ₀.le hφ_pi hψφ
  rcases eq_or_ne k 0 with rfl | hk0
  · rw [regionGamma_zero, regionBeta_zero, regionAlpha_zero]
    linarith
  rcases lt_or_eq_of_le hk with hkn | rfl
  · have hk₁ : 1 ≤ k := Nat.pos_of_ne_zero hk0
    rw [regionGamma_of_one_le_of_lt r₁ r₂ ψ r hk₁ hkn,
      regionBeta_of_one_le_of_lt r₁ r₂ ψ r φ hk₁ hkn]
    have hα_pos : 0 < regionAlpha r₁ r₂ ψ k := regionAlpha_pos hr₁ hr₂ hψ₀ hψ₁ k
    have hprod_pos : 0 < 2 * regionAlpha r₁ r₂ ψ k * (r / r₂) :=
      mul_pos (mul_pos two_pos hα_pos) hξ_pos
    have hmul := mul_lt_mul_of_pos_left hcos_lt hprod_pos
    linarith
  · rw [regionGamma_deg, regionBeta_deg]
    have hα_pos : 0 < regionAlpha r₁ r₂ ψ (regionDeg r₁ r₂ ψ) :=
      regionAlpha_pos hr₁ hr₂ hψ₀ hψ₁ _
    have hprod_pos : 0 < 2 * regionAlpha r₁ r₂ ψ (regionDeg r₁ r₂ ψ) * (r / r₂) :=
      mul_pos (mul_pos two_pos hα_pos) hξ_pos
    have hmul := mul_lt_mul_of_pos_left hcos_lt hprod_pos
    linarith

/-- Strict positivity $\beta_k > 0$ for all $k \le n$ whenever `QuadraticInRegion r₁ r₂ ψ r φ`
holds on $0 < r_1 < r_2$ and $0 < \psi < \pi / 2$. -/
theorem regionBeta_pos {r₁ r₂ ψ r φ : ℝ} (hr₁ : 0 < r₁) (hr₂ : r₁ < r₂) (hψ₀ : 0 < ψ)
    (hψ₁ : ψ < Real.pi / 2) (hq : QuadraticInRegion r₁ r₂ ψ r φ) {k : ℕ}
    (hk : k ≤ regionDeg r₁ r₂ ψ) :
    0 < regionBeta r₁ r₂ ψ r φ k :=
  lt_of_le_of_lt (regionGamma_nonneg hr₁ hr₂ hψ₀ hψ₁ hq.1 hq.2.1 hk)
    (regionGamma_lt_regionBeta hr₁ hr₂ hψ₀ hψ₁ hq hk)

/-- Multiplying any quadratic $x^2 - 2 r \cos \phi \, x + r^2$ in the annular sector
`QuadraticInRegion r₁ r₂ ψ r φ` by `regionFactorPoly r₁ r₂ ψ` produces a polynomial with strictly
positive coefficients. -/
theorem hasPositiveCoeffs_quadratic_mul_regionFactorPoly {r₁ r₂ ψ r φ : ℝ} (hr₁ : 0 < r₁)
    (hr₂ : r₁ < r₂) (hψ₀ : 0 < ψ) (hψ₁ : ψ < Real.pi / 2)
    (hq : QuadraticInRegion r₁ r₂ ψ r φ) :
    HasPositiveCoeffs
      ((X ^ 2 - C (2 * r * Real.cos φ) * X + C (r ^ 2)) * regionFactorPoly r₁ r₂ ψ) := by
  set n := regionDeg r₁ r₂ ψ
  set P := (X ^ 2 - C (2 * r * Real.cos φ) * X + C (r ^ 2)) * regionFactorPoly r₁ r₂ ψ
  have hr₂_pos : 0 < r₂ := hr₁.trans hr₂
  have hr_pos : 0 < r := hr₁.trans hq.1
  have hP_eq := quadratic_mul_regionFactorPoly_eq r₁ r₂ ψ r φ
  have hcoeff_m : ∀ m : ℕ, P.coeff m =
      (if m = 0 then regionAlpha r₁ r₂ ψ 0 * r ^ 2 else 0) +
      (if m = 1 then regionBeta r₁ r₂ ψ r φ 0 * r else 0) +
      (if 2 ≤ m ∧ m - 1 ≤ n then regionBeta r₁ r₂ ψ r φ (m - 1) / r₂ ^ (m - 2) else 0) +
      (if m = n + 2 then regionAlpha r₁ r₂ ψ n / r₂ ^ n else 0) := by
    intro m
    rw [show P = _ from hP_eq, coeff_regionProduct_rhs]
  have hP_ne : P ≠ 0 := by
    intro h0
    have hc := congrArg (fun p : ℝ[X] ↦ p.coeff 0) h0
    rw [hcoeff_m 0, ite_true_eq (rfl : (0 : ℕ) = 0), ite_false_eq zero_ne_one,
      ite_false_eq (show ¬ (2 ≤ 0 ∧ 0 - 1 ≤ n) by omega),
      ite_false_eq (show 0 ≠ n + 2 by omega),
      regionAlpha_zero, one_mul, add_zero, add_zero, add_zero, coeff_zero] at hc
    exact (sq_pos_of_pos hr_pos).ne' hc
  have hdeg_le : P.natDegree ≤ n + 2 := by
    refine natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ ?_
    rw [hcoeff_m m]
    have h0 : m ≠ 0 := by omega
    have h1 : m ≠ 1 := by omega
    have hk : ¬ (2 ≤ m ∧ m - 1 ≤ n) := by omega
    have htop : m ≠ n + 2 := by omega
    rw [ite_false_eq h0, ite_false_eq h1, ite_false_eq hk, ite_false_eq htop]
    ring
  refine ⟨hP_ne, fun m hm ↦ ?_⟩
  have hm_le : m ≤ n + 2 := hm.trans hdeg_le
  rw [hcoeff_m m]
  rcases eq_or_ne m 0 with rfl | hm0
  · rw [ite_true_eq (rfl : (0 : ℕ) = 0), ite_false_eq zero_ne_one,
      ite_false_eq (show ¬ (2 ≤ 0 ∧ 0 - 1 ≤ n) by omega),
      ite_false_eq (show 0 ≠ n + 2 by omega),
      regionAlpha_zero, one_mul, add_zero, add_zero, add_zero]
    exact sq_pos_of_pos hr_pos
  rcases eq_or_ne m 1 with rfl | hm1
  · have h12 : (1 : ℕ) ≠ n + 2 := by omega
    have hk1 : ¬ (2 ≤ 1 ∧ 1 - 1 ≤ n) := by omega
    rw [ite_false_eq one_ne_zero, ite_true_eq (rfl : (1 : ℕ) = 1),
      ite_false_eq hk1, ite_false_eq h12, zero_add, add_zero, add_zero]
    exact mul_pos (regionBeta_pos hr₁ hr₂ hψ₀ hψ₁ hq (Nat.zero_le n)) hr_pos
  by_cases hmn1 : m ≤ n + 1
  · have hk₁ : 2 ≤ m := by omega
    have hkn : m - 1 ≤ n := by omega
    have htop : m ≠ n + 2 := by omega
    rw [ite_false_eq hm0, ite_false_eq hm1, ite_true_eq (⟨hk₁, hkn⟩ : 2 ≤ m ∧ m - 1 ≤ n),
      ite_false_eq htop, zero_add, zero_add, add_zero]
    exact div_pos (regionBeta_pos hr₁ hr₂ hψ₀ hψ₁ hq hkn) (pow_pos hr₂_pos _)
  · have hmeq : m = n + 2 := by omega
    rw [hmeq]
    have h0 : n + 2 ≠ 0 := by omega
    have h1 : n + 2 ≠ 1 := by omega
    have hk : ¬ (2 ≤ n + 2 ∧ n + 2 - 1 ≤ n) := by omega
    rw [ite_false_eq h0, ite_false_eq h1, ite_false_eq hk, ite_true_eq rfl,
      zero_add, zero_add, zero_add]
    exact div_pos (regionAlpha_pos hr₁ hr₂ hψ₀ hψ₁ n) (pow_pos hr₂_pos n)

end ProductAndBounds

section ComplexRootBridge

/-- Any monic irreducible real quadratic `q : ℝ[X]` whose complex roots lie in
`annularSector r₁ r₂ ψ` takes the trigonometric form $x^2 - 2 r \cos \phi \, x + r^2$ with
`QuadraticInRegion r₁ r₂ ψ r φ`. -/
theorem exists_quadraticInRegion_of_isMonicIrreducibleQuadratic {r₁ r₂ ψ : ℝ} {q : ℝ[X]}
    (hq_irr : q.IsMonicIrreducibleQuadratic)
    (hq_roots : ∀ z : ℂ, (q.map (algebraMap ℝ ℂ)).IsRoot z → z ∈ annularSector r₁ r₂ ψ) :
    ∃ r φ : ℝ, QuadraticInRegion r₁ r₂ ψ r φ ∧
      q = X ^ 2 - C (2 * r * Real.cos φ) * X + C (r ^ 2) := by
  obtain ⟨b, c, hc, rfl⟩ :=
    Polynomial.isMonicIrreducibleQuadratic_iff_exists_sq_add_C_pos.mp hq_irr
  set s := Real.sqrt c
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hc
  have hs_sq : s ^ 2 = c := Real.sq_sqrt hc.le
  set z : ℂ := Complex.ofReal b + Complex.I * Complex.ofReal s
  have hz_re : z.re = b := by simp [z]
  have hz_im : z.im = s := by simp [z]
  have hz_root :
      (((X - C b) ^ 2 + C c : ℝ[X]).map (algebraMap ℝ ℂ)).IsRoot z := by
    rw [IsRoot, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X,
      Polynomial.map_C, Polynomial.map_C, eval_add, eval_pow, eval_sub, eval_X, eval_C, eval_C]
    have hdiff : z - (algebraMap ℝ ℂ) b = Complex.I * (s : ℂ) := by
      simp [z]
    rw [hdiff, mul_pow, Complex.I_sq, ← Complex.ofReal_pow, hs_sq]
    simp
  have hz_mem : z ∈ annularSector r₁ r₂ ψ := hq_roots z hz_root
  rw [mem_annularSector_iff] at hz_mem
  obtain ⟨hr₁, hr₂, hψ⟩ := hz_mem
  have harg_nonneg : 0 ≤ Complex.arg z := Complex.arg_nonneg_iff.mpr (hz_im ▸ hs_pos.le)
  rw [abs_of_nonneg harg_nonneg] at hψ
  refine ⟨‖z‖, Complex.arg z, ⟨hr₁, hr₂, hψ, Complex.arg_le_pi z⟩, ?_⟩
  have hcos : ‖z‖ * Real.cos (Complex.arg z) = b := by
    rw [Complex.norm_mul_cos_arg z, hz_re]
  have hnorm_sq : ‖z‖ ^ 2 = b ^ 2 + c := by
    rw [Complex.sq_norm, Complex.normSq_apply, hz_re, hz_im]
    linarith [show s * s = s ^ 2 by ring]
  rw [show 2 * ‖z‖ * Real.cos (Complex.arg z) = 2 * (‖z‖ * Real.cos (Complex.arg z)) by ring,
    hcos, hnorm_sq]
  rw [sub_sq]
  simp only [map_mul, map_ofNat, map_pow, map_add]
  ring

/-- If `q : ℝ[X]` is a monic irreducible real quadratic whose complex roots lie in
`annularSector r₁ r₂ ψ` (with `0 < r₁ < r₂` and `0 < ψ < π / 2`), then
`q * regionFactorPoly r₁ r₂ ψ` has strictly positive coefficients. -/
theorem hasPositiveCoeffs_mul_regionFactorPoly_of_roots_mem_annularSector {r₁ r₂ ψ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : r₁ < r₂) (hψ₀ : 0 < ψ) (hψ₁ : ψ < Real.pi / 2) {q : ℝ[X]}
    (hq_irr : q.IsMonicIrreducibleQuadratic)
    (hq_roots : ∀ z : ℂ, (q.map (algebraMap ℝ ℂ)).IsRoot z → z ∈ annularSector r₁ r₂ ψ) :
    HasPositiveCoeffs (q * regionFactorPoly r₁ r₂ ψ) := by
  obtain ⟨r, φ, hq_reg, rfl⟩ :=
    exists_quadraticInRegion_of_isMonicIrreducibleQuadratic hq_irr hq_roots
  exact hasPositiveCoeffs_quadratic_mul_regionFactorPoly hr₁ hr₂ hψ₀ hψ₁ hq_reg

/-- Uniform clearing theorem for any real polynomial `p : ℝ[X]` with `0 < p.leadingCoeff`,
`p(x) > 0` for all `x ≥ 0`, and all complex roots in `annularSector r₁ r₂ ψ`: for every
`m ≥ p.natDegree / 2`, `p * (regionFactorPoly r₁ r₂ ψ) ^ m` has strictly positive coefficients. -/
theorem hasPositiveCoeffs_mul_regionFactorPoly_pow {r₁ r₂ ψ : ℝ} (hr₁ : 0 < r₁) (hr₂ : r₁ < r₂)
    (hψ₀ : 0 < ψ) (hψ₁ : ψ < Real.pi / 2) {p : ℝ[X]} (hp_lc : 0 < p.leadingCoeff)
    (hp_pos : ∀ x : ℝ, 0 ≤ x → 0 < p.eval x)
    (hp_roots : ∀ z : ℂ, (p.map (algebraMap ℝ ℂ)).IsRoot z → z ∈ annularSector r₁ r₂ ψ)
    {m : ℕ} (hm : p.natDegree / 2 ≤ m) :
    HasPositiveCoeffs (p * regionFactorPoly r₁ r₂ ψ ^ m) := by
  suffices ∀ d : ℕ, ∀ p : ℝ[X], p.natDegree = d → 0 < p.leadingCoeff →
      (∀ x : ℝ, 0 ≤ x → 0 < p.eval x) →
      (∀ z : ℂ, (p.map (algebraMap ℝ ℂ)).IsRoot z → z ∈ annularSector r₁ r₂ ψ) →
      ∀ m : ℕ, p.natDegree / 2 ≤ m → HasPositiveCoeffs (p * regionFactorPoly r₁ r₂ ψ ^ m) from
    this p.natDegree p rfl hp_lc hp_pos hp_roots m hm
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro p hd hp_lc hp_pos hp_roots m hm
    have hG : HasPositiveCoeffs (regionFactorPoly r₁ r₂ ψ) :=
      hasPositiveCoeffs_regionFactorPoly hr₁ hr₂ hψ₀ hψ₁
    have hp0 : p ≠ 0 := by
      rintro rfl
      simp at hp_lc
    rcases eq_or_ne d 0 with rfl | hd0
    · have hp_eq : p = C (p.coeff 0) := eq_C_of_natDegree_eq_zero hd
      have hc0 : 0 < p.coeff 0 := by
        have h0 := hp_pos 0 le_rfl
        rw [hp_eq, eval_C] at h0
        exact h0
      rw [hp_eq]
      exact (hG.pow m).smul hc0
    · have hp_unit : ¬ IsUnit p := by
        intro hu
        exact hd0 (hd ▸ natDegree_eq_zero_of_isUnit hu)
      have h_ufd := leadingCoeff_mul_prod_normalizedFactors p
      have hne_empty : UniqueFactorizationMonoid.normalizedFactors p ≠ 0 := by
        intro hemp
        rw [hemp, Multiset.prod_zero, mul_one] at h_ufd
        have hdeg0 : p.natDegree = 0 := by
          rw [← h_ufd, natDegree_C]
        exact hd0 (hd ▸ hdeg0)
      obtain ⟨f, hf_mem⟩ := Multiset.exists_mem_of_ne_zero hne_empty
      obtain ⟨hf_irr, hf_mon, hf_dvd⟩ :=
        (Polynomial.mem_normalizedFactors_iff hp0).mp hf_mem
      obtain ⟨p', hp'_eq⟩ := hf_dvd
      have hp'_ne : p' ≠ 0 := right_ne_zero_of_mul (hp'_eq ▸ hp0)
      have hp'_lc : 0 < p'.leadingCoeff := by
        have hlc := congrArg leadingCoeff hp'_eq
        rw [leadingCoeff_mul, hf_mon.leadingCoeff, one_mul] at hlc
        rwa [← hlc]
      have hp'_roots : ∀ z : ℂ, (p'.map (algebraMap ℝ ℂ)).IsRoot z → z ∈ annularSector r₁ r₂ ψ :=
        fun z hz ↦ hp_roots z (by
          rw [IsRoot, hp'_eq, Polynomial.map_mul, eval_mul, hz.eq_zero, mul_zero])
      rcases Polynomial.natDegree_eq_one_or_two_of_irreducible hf_irr with hf1 | hf2
      · set r := -f.coeff 0
        have hf_eq : f = X - C r := by
          conv_lhs => rw [hf_mon.eq_X_add_C hf1]
          simp [r, sub_eq_add_neg]
        have hr_neg : r < 0 := by
          by_contra hge
          push Not at hge
          have h0 := hp_pos r hge
          rw [hp'_eq, hf_eq, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul] at h0
          exact h0.false
        have hf_pos_coeffs : HasPositiveCoeffs f := by
          rw [hf_eq, sub_eq_add_neg, ← map_neg]
          exact hasPositiveCoeffs_X_add_C (neg_pos.mpr hr_neg)
        have hp'_pos : ∀ x : ℝ, 0 ≤ x → 0 < p'.eval x := fun x hx ↦
          pos_of_mul_pos_right (by simpa [hp'_eq] using hp_pos x hx)
            (hf_pos_coeffs.eval_pos hx).le
        have hp'_deg : p'.natDegree + 1 = d := by
          have hmul := natDegree_mul hf_mon.ne_zero hp'_ne
          rw [← hp'_eq, hd, hf1] at hmul
          omega
        have hih := ih p'.natDegree (by omega) p' rfl hp'_lc hp'_pos hp'_roots m (by omega)
        have hmul_eq :
            p * regionFactorPoly r₁ r₂ ψ ^ m = f * (p' * regionFactorPoly r₁ r₂ ψ ^ m) := by
          rw [hp'_eq, mul_assoc]
        rw [hmul_eq]
        exact hf_pos_coeffs.mul hih
      · have hf_quad : f.IsMonicIrreducibleQuadratic := ⟨hf_mon, hf2, hf_irr⟩
        have hp'_pos : ∀ x : ℝ, 0 ≤ x → 0 < p'.eval x := fun x hx ↦
          pos_of_mul_pos_right (by simpa [hp'_eq] using hp_pos x hx)
            (hf_quad.isPosRealPoly x).le
        have hf_roots : ∀ z : ℂ, (f.map (algebraMap ℝ ℂ)).IsRoot z → z ∈ annularSector r₁ r₂ ψ :=
          fun z hz ↦ hp_roots z (by
            rw [IsRoot, hp'_eq, Polynomial.map_mul, eval_mul, hz.eq_zero, zero_mul])
        have hp'_deg : p'.natDegree + 2 = d := by
          have hmul := natDegree_mul hf_mon.ne_zero hp'_ne
          rw [← hp'_eq, hd, hf2] at hmul
          omega
        obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
        have hih := ih p'.natDegree (by omega) p' rfl hp'_lc hp'_pos hp'_roots m' (by omega)
        have hfG := hasPositiveCoeffs_mul_regionFactorPoly_of_roots_mem_annularSector
          hr₁ hr₂ hψ₀ hψ₁ hf_quad hf_roots
        have hmul_eq :
            p * regionFactorPoly r₁ r₂ ψ ^ (m' + 1) =
              (f * regionFactorPoly r₁ r₂ ψ) * (p' * regionFactorPoly r₁ r₂ ψ ^ m') := by
          rw [hp'_eq, pow_succ']
          ring
        rw [hmul_eq]
        exact hfG.mul hih

end ComplexRootBridge

section ErrataCounterexample

/-- Concrete counterexample showing that the printed last-term formulas
`-2 * α_{n-1} * ξ * cos φ + α_{n-1}` and `-2 * α_{n-1} * ξ * cos ψ + α_{n-1}` in Section 1.3
(lines 293 and 317 of `Positive_Rational_Polynomials.tex`) disagree with the true product
coefficient `regionBeta r₁ r₂ ψ r φ n = α_{n-1} - 2 * α_n * ξ * cos φ` and lower bound
`regionGamma r₁ r₂ ψ r n = α_{n-1} - 2 * α_n * ξ * cos ψ` (used on line 344). -/
theorem regionBeta_and_regionGamma_last_counterexample :
    let r₁ : ℝ := 1 / 2
    let r₂ : ℝ := 1
    let ψ : ℝ := Real.pi / 3
    let r : ℝ := 3 / 4
    let φ : ℝ := 2 * Real.pi / 3
    let n : ℕ := regionDeg r₁ r₂ ψ
    let ξ : ℝ := r / r₂
    QuadraticInRegion r₁ r₂ ψ r φ ∧
      n = 2 ∧
      regionBeta r₁ r₂ ψ r φ n ≠
        -2 * regionAlpha r₁ r₂ ψ (n - 1) * ξ * Real.cos φ + regionAlpha r₁ r₂ ψ (n - 1) ∧
      regionGamma r₁ r₂ ψ r n ≠
        -2 * regionAlpha r₁ r₂ ψ (n - 1) * ξ * Real.cos ψ + regionAlpha r₁ r₂ ψ (n - 1) := by
  dsimp only
  have hcos : Real.cos (Real.pi / 3) = 1 / 2 := Real.cos_pi_div_three
  have hcosφ : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, hcos]
    ring
  have hα₁ : regionAlphaOne (1 / 2) 1 (Real.pi / 3) = 3 := by
    rw [regionAlphaOne_def, hcos]
    norm_num
  have hn : regionDeg (1 / 2) 1 (Real.pi / 3) = 2 := by
    have hspec := regionDeg_spec (r₁ := 1 / 2) (r₂ := 1) (ψ := Real.pi / 3)
      (by norm_num) (by norm_num) (by positivity) (by linarith [Real.pi_pos])
    rw [hcos, hα₁] at hspec
    have hne1 : regionDeg (1 / 2) 1 (Real.pi / 3) ≠ 1 := by
      intro h1
      rw [h1] at hspec
      norm_num at hspec
    have hlt3 : regionDeg (1 / 2) 1 (Real.pi / 3) < 3 := by
      by_contra hge
      have hge3 : 3 ≤ regionDeg (1 / 2) 1 (Real.pi / 3) := by omega
      have hmin : ∃ m : ℕ, 1 ≤ m ∧
          Real.cos (Real.pi / 3) ^ (2 * m - 1) <
            1 / (2 * regionAlphaOne (1 / 2) 1 (Real.pi / 3)) := by
        refine ⟨2, by decide, ?_⟩
        rw [hcos, hα₁]
        norm_num
      have hfind_le : regionDeg (1 / 2) 1 (Real.pi / 3) ≤ 2 := by
        classical
        unfold regionDeg
        split_ifs with h
        · exact Nat.find_min' h (by rw [hcos, hα₁]; norm_num)
        · exact (h hmin).elim
      omega
    omega
  have hα_1 : regionAlpha (1 / 2) 1 (Real.pi / 3) 1 = 3 := by
    rw [regionAlpha_one, hα₁]
  have hα_2 : regionAlpha (1 / 2) 1 (Real.pi / 3) 2 = 9 / 4 := by
    rw [regionAlpha_def, hα₁, hcos]
    norm_num
  refine ⟨⟨by norm_num, by norm_num, by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, hn,
    ?_, ?_⟩
  · rw [regionBeta_deg, hn]
    norm_num [hα_1, hα_2, hcosφ]
  · rw [regionGamma_deg, hn]
    norm_num [hα_1, hα_2, hcos]

end ErrataCounterexample

end Papers.arxiv_2401_11693
