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

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2401_11693.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Hurwitz Reduction, Geometric Interpretation, and Support-Function ODE

This module formalizes Sections 1.1 and 1.2 of Ernst Meissner's 1911 paper *Über positive
Darstellungen von Polynomen* (`arXiv:2401.11693v1`):

1. **Hurwitz Multiplier & Inequality System (Section 1.1, eqs. (4)–(5))**:
   * `hurwitzMultiplier`: the degree-`n` multiplier polynomial
     $Q_1(x) = \sum_{k=0}^n (a_k / r^k) x^k$.
   * `hurwitzDiffSeq` and `HurwitzSystemSolution`: the linear difference expressions
     $b_k = a_{k-1} + a_{k+1} - 2 a_k \cos \phi$ (with $a_{-1} = a_{n+1} = 0$) and the strict
     positivity system $a_k > 0$, $b_k > 0$ for $0 \le k \le n$.
   * `quadratic_mul_hurwitzMultiplier_eq` and
     `hasPositiveRepresentation_quadratic_of_hurwitzSystem`:
     the polynomial product identity (eq. (4)) showing that any solution to eq. (5) yields a
     positive representation of $x^2 - 2 r \cos \phi \, x + r^2$.

2. **Hesse Line Geometry & Minimal $n$ (Section 1.2, Figs. 1–4)**:
   * `hesseLine`, `hesseIntersectLeft`, `hesseIntersectRight`: Hesse normal-form lines $g(p, u)$
     and their intersections, proving the segment-length formula
     $(p_1 + p_3 - 2 p_2 \cos \phi) / \sin \phi$ and concurrency criterion.
   * `hurwitzDegenerateSeq`: Hurwitz's boundary solution $a_k = (a_0 / \sin \phi) \sin((k + 1)\phi)$
     giving $b_k = 0$ for $k < n$.
   * `not_hurwitzSystemSolution_of_le_pi` and `exists_hurwitzSystemSolution_of_pi_lt`: necessity
     and sufficiency of the minimal-degree condition $(n + 1)\phi \le \pi < (n + 2)\phi$.

3. **Support-Function Differential Inequality Equivalence (Section 1.2, eq. (6), Figs. 5–6)**:
   * `support_second_diff_eq_integral`: integral identity expressing
     $p(u - \phi) + p(u + \phi) - 2 p(u) \cos \phi$ via $p(u + s) + p''(u + s)$.
   * `pi_lt_of_support_ode_pos` and `hurwitzSystemSolution_of_support_ode`: boundary necessity
     $\pi < u_1$ and construction of Hurwitz system solutions $a_k = p((k + 1)\phi)$ from any
     $C^2$ support function satisfying $p(u) + p''(u) > 0$ on $(0, u_1)$.

## Main declarations

* `Papers.arxiv_2401_11693.hurwitzMultiplier`
* `Papers.arxiv_2401_11693.hurwitzDiffSeq`
* `Papers.arxiv_2401_11693.HurwitzSystemSolution`
* `Papers.arxiv_2401_11693.quadratic_mul_hurwitzMultiplier_eq`
* `Papers.arxiv_2401_11693.hasPositiveRepresentation_quadratic_of_hurwitzSystem`
* `Papers.arxiv_2401_11693.hesseLine`
* `Papers.arxiv_2401_11693.not_hurwitzSystemSolution_of_le_pi`
* `Papers.arxiv_2401_11693.exists_hurwitzSystemSolution_of_pi_lt`
* `Papers.arxiv_2401_11693.support_second_diff_eq_integral`
* `Papers.arxiv_2401_11693.pi_lt_of_support_ode_pos`
* `Papers.arxiv_2401_11693.hurwitzSystemSolution_of_support_ode`

## Source correspondence

In `Positive_Rational_Polynomials.tex`:

* Section 1.1 (`eqs. (4)–(5)`, lines 104–133): `hurwitzMultiplier`, `hurwitzDiffSeq`,
  `HurwitzSystemSolution`, `quadratic_mul_hurwitzMultiplier_eq`,
  `hasPositiveRepresentation_quadratic_of_hurwitzSystem`.
* Section 1.2 (`Figs. 1–4`, lines 134–192): `hesseLine`, `hesseIntersectLeft`,
  `hesseIntersectRight`, `hesseIntersect_signed_diff`, `hesseLine_concurrent_iff`,
  `hurwitzDegenerateSeq`, `not_hurwitzSystemSolution_of_le_pi`,
  `exists_hurwitzSystemSolution_of_pi_lt`.
* Section 1.2 (`eq. (6)`, `Figs. 5–6`, lines 193–241): `support_second_diff_eq_integral`,
  `pi_lt_of_support_ode_pos`, `hurwitzSystemSolution_of_support_ode`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_11693

open Polynomial

section HurwitzSystem

/-- Hurwitz multiplier polynomial $Q_1(x) = \sum_{k=0}^n \frac{a_k}{r^k} x^k$ from eq. (4). -/
@[expose] noncomputable def hurwitzMultiplier (r : ℝ) (a : ℕ → ℝ) (n : ℕ) : ℝ[X] :=
  ∑ k ∈ Finset.range (n + 1), C (a k / r ^ k) * X ^ k

/-- Unapplied unfolding equation for `hurwitzMultiplier`. -/
theorem hurwitzMultiplier_def :
    hurwitzMultiplier =
      fun (r : ℝ) (a : ℕ → ℝ) (n : ℕ) ↦ ∑ k ∈ Finset.range (n + 1), C (a k / r ^ k) * X ^ k :=
  rfl

/-- Coefficient formula for `hurwitzMultiplier`. -/
@[simp, grind =]
theorem coeff_hurwitzMultiplier (r : ℝ) (a : ℕ → ℝ) (n k : ℕ) :
    (hurwitzMultiplier r a n).coeff k = if k ≤ n then a k / r ^ k else 0 := by
  rw [hurwitzMultiplier_def, finsetSum_coeff]
  by_cases hk : k ≤ n
  · rw [ite_eq_left_iff.mpr (fun h ↦ (h hk).elim),
      Finset.sum_eq_single k (fun i _ hi ↦ by simp [coeff_C_mul, coeff_X_pow, hi.symm])
        (fun h ↦ (h (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).elim)]
    simp
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hk h).elim), Finset.sum_eq_zero]
    intro i hi
    have hne : k ≠ i := by rw [Finset.mem_range] at hi; omega
    simp [coeff_C_mul, coeff_X_pow, hne]

/-- Hurwitz second-difference sequence $b_k = a_{k-1} + a_{k+1} - 2 a_k \cos \phi$ with boundary
convention $a_{-1} = a_{n+1} = 0$ from eq. (5). -/
@[expose] noncomputable def hurwitzDiffSeq (φ : ℝ) (a : ℕ → ℝ) (n k : ℕ) : ℝ :=
  (if 0 < k ∧ k ≤ n + 1 then a (k - 1) else 0) +
    (if k < n then a (k + 1) else 0) -
    2 * (if k ≤ n then a k else 0) * Real.cos φ

/-- Unapplied unfolding equation for `hurwitzDiffSeq`. -/
theorem hurwitzDiffSeq_def :
    hurwitzDiffSeq = fun (φ : ℝ) (a : ℕ → ℝ) (n k : ℕ) ↦
      (if 0 < k ∧ k ≤ n + 1 then a (k - 1) else 0) +
        (if k < n then a (k + 1) else 0) -
        2 * (if k ≤ n then a k else 0) * Real.cos φ :=
  rfl

/-- Zero-extended sequence on `ℤ` agreeing with `a` on `{0, ..., n}` and `0` elsewhere. -/
@[expose] noncomputable def hurwitzExtend (a : ℕ → ℝ) (n : ℕ) (m : ℤ) : ℝ :=
  if 0 ≤ m ∧ m ≤ n then a m.toNat else 0

/-- Equivalence between `hurwitzDiffSeq` and the zero-extended formula on `ℤ`. -/
theorem hurwitzDiffSeq_eq_extend (φ : ℝ) (a : ℕ → ℝ) (n k : ℕ) :
    hurwitzDiffSeq φ a n k =
      hurwitzExtend a n ((k : ℤ) - 1) + hurwitzExtend a n ((k : ℤ) + 1) -
        2 * hurwitzExtend a n k * Real.cos φ := by
  rw [hurwitzDiffSeq_def]
  simp only [hurwitzExtend]
  have h1 : (0 ≤ (k : ℤ) - 1 ∧ (k : ℤ) - 1 ≤ n) ↔ (0 < k ∧ k ≤ n + 1) := by omega
  have h2 : (0 ≤ (k : ℤ) + 1 ∧ (k : ℤ) + 1 ≤ n) ↔ k < n := by omega
  have h3 : (0 ≤ (k : ℤ) ∧ (k : ℤ) ≤ n) ↔ k ≤ n := by omega
  have ht1 : ((k : ℤ) - 1).toNat = k - 1 := by omega
  have ht2 : ((k : ℤ) + 1).toNat = k + 1 := by omega
  have ht3 : ((k : ℤ)).toNat = k := Int.toNat_natCast k
  simp only [h1, h2, h3, ht1, ht2, ht3]

/-- Formula for `hurwitzDiffSeq` at `k = 0` when `1 ≤ n`. -/
theorem hurwitzDiffSeq_zero_of_pos (φ : ℝ) (a : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    hurwitzDiffSeq φ a n 0 = a 1 - 2 * a 0 * Real.cos φ := by
  have h0n : 0 < n := by omega
  have h0le : 0 ≤ n := Nat.zero_le n
  simp [hurwitzDiffSeq_def, h0n, h0le]

/-- Formula for `hurwitzDiffSeq` at `k = n = 0`. -/
theorem hurwitzDiffSeq_zero_zero (φ : ℝ) (a : ℕ → ℝ) :
    hurwitzDiffSeq φ a 0 0 = -2 * a 0 * Real.cos φ := by
  simp [hurwitzDiffSeq_def]

/-- Formula for `hurwitzDiffSeq` at interior indices `0 < k < n`. -/
theorem hurwitzDiffSeq_interior (φ : ℝ) (a : ℕ → ℝ) {n k : ℕ} (hk0 : 0 < k) (hkn : k < n) :
    hurwitzDiffSeq φ a n k = a (k - 1) + a (k + 1) - 2 * a k * Real.cos φ := by
  have h1 : 0 < k ∧ k ≤ n + 1 := ⟨hk0, by omega⟩
  have h2 : k ≤ n := by omega
  simp [hurwitzDiffSeq_def, h1, hkn, h2]

/-- Formula for `hurwitzDiffSeq` at `k = n` when `1 ≤ n`. -/
theorem hurwitzDiffSeq_last_of_pos (φ : ℝ) (a : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    hurwitzDiffSeq φ a n n = a (n - 1) - 2 * a n * Real.cos φ := by
  have h1 : 0 < n ∧ n ≤ n + 1 := ⟨by omega, Nat.le_succ n⟩
  simp [hurwitzDiffSeq_def, h1]

/-- Hurwitz's linear system of strict inequalities (eq. (5)): `a k > 0` and `b k > 0` for all
`0 ≤ k ≤ n`. -/
@[expose] def HurwitzSystemSolution (φ : ℝ) (a : ℕ → ℝ) (n : ℕ) : Prop :=
  (∀ k ≤ n, 0 < a k) ∧ (∀ k ≤ n, 0 < hurwitzDiffSeq φ a n k)

/-- Unapplied unfolding equation for `HurwitzSystemSolution`. -/
theorem hurwitzSystemSolution_def :
    HurwitzSystemSolution =
      fun (φ : ℝ) (a : ℕ → ℝ) (n : ℕ) ↦
        (∀ k ≤ n, 0 < a k) ∧ (∀ k ≤ n, 0 < hurwitzDiffSeq φ a n k) :=
  rfl

/-- Characterization of `HurwitzSystemSolution`. -/
@[simp, grind =]
theorem hurwitzSystemSolution_iff {φ : ℝ} {a : ℕ → ℝ} {n : ℕ} :
    HurwitzSystemSolution φ a n ↔
      (∀ k ≤ n, 0 < a k) ∧ (∀ k ≤ n, 0 < hurwitzDiffSeq φ a n k) :=
  Iff.rfl

/-- Helper computing the `m`-th coefficient of the inner polynomial on the right-hand side of
eq. (4). -/
private lemma inner_rhs_coeff (r φ : ℝ) (a : ℕ → ℝ) (n m : ℕ) :
    (C (a 0) +
      (∑ k ∈ Finset.range (n + 1), C (hurwitzDiffSeq φ a n k / r ^ (k + 1)) * X ^ (k + 1)) +
      C (a n / r ^ (n + 2)) * X ^ (n + 2)).coeff m =
      (if m = 0 then a 0 else 0) +
        (if 1 ≤ m ∧ m ≤ n + 1 then hurwitzDiffSeq φ a n (m - 1) / r ^ m else 0) +
        (if m = n + 2 then a n / r ^ (n + 2) else 0) := by
  rw [coeff_add, coeff_add, coeff_C, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
  have hsum :
      (∑ k ∈ Finset.range (n + 1),
        (C (hurwitzDiffSeq φ a n k / r ^ (k + 1)) * X ^ (k + 1)).coeff m) =
        if 1 ≤ m ∧ m ≤ n + 1 then hurwitzDiffSeq φ a n (m - 1) / r ^ m else 0 := by
    by_cases hm : 1 ≤ m ∧ m ≤ n + 1
    · have hmem : m - 1 ∈ Finset.range (n + 1) := by
        rw [Finset.mem_range]; omega
      rw [ite_eq_left_iff.mpr (fun h ↦ (h hm).elim), Finset.sum_eq_single (m - 1)]
      · have hm1 : m - 1 + 1 = m := by omega
        simp [coeff_C_mul, coeff_X_pow, hm1]
      · intro k _ hkne
        have hne : m ≠ k + 1 := by omega
        simp [coeff_C_mul, coeff_X_pow, hne]
      · intro hnot; exact (hnot hmem).elim
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hm h).elim), Finset.sum_eq_zero]
      intro k hk
      rw [Finset.mem_range] at hk
      have hne : m ≠ k + 1 := by omega
      simp [coeff_C_mul, coeff_X_pow, hne]
  rw [hsum]
  by_cases hm0 : m = 0 <;> by_cases hmn2 : m = n + 2 <;> simp [hm0, hmn2]

/-- Exact polynomial product identity (eq. (4)) relating the quadratic
$x^2 - 2 r \cos \phi \, x + r^2$ and `hurwitzMultiplier r a n`. -/
theorem quadratic_mul_hurwitzMultiplier_eq {r : ℝ} (hr : r ≠ 0) (φ : ℝ) (a : ℕ → ℝ) (n : ℕ) :
    (X ^ 2 - C (2 * r * Real.cos φ) * X + C (r ^ 2)) * hurwitzMultiplier r a n =
      C (r ^ 2) * (C (a 0) +
        (∑ k ∈ Finset.range (n + 1), C (hurwitzDiffSeq φ a n k / r ^ (k + 1)) * X ^ (k + 1)) +
        C (a n / r ^ (n + 2)) * X ^ (n + 2)) := by
  ext m
  set Q₁ := hurwitzMultiplier r a n
  have hL :
      ((X ^ 2 - C (2 * r * Real.cos φ) * X + C (r ^ 2)) * Q₁).coeff m =
        (if 2 ≤ m then Q₁.coeff (m - 2) else 0) -
          2 * r * Real.cos φ * (if 1 ≤ m then Q₁.coeff (m - 1) else 0) +
          r ^ 2 * Q₁.coeff m := by
    rw [add_mul, sub_mul, coeff_add, coeff_sub]
    have hc1 : (X ^ 2 * Q₁).coeff m = if 2 ≤ m then Q₁.coeff (m - 2) else 0 := by
      rw [coeff_X_pow_mul']
    have hc2 : (C (2 * r * Real.cos φ) * X * Q₁).coeff m =
        2 * r * Real.cos φ * (if 1 ≤ m then Q₁.coeff (m - 1) else 0) := by
      rw [mul_assoc, coeff_C_mul, ← pow_one X, coeff_X_pow_mul']
    have hc3 : (C (r ^ 2) * Q₁).coeff m = r ^ 2 * Q₁.coeff m := coeff_C_mul _
    rw [hc1, hc2, hc3]
  rw [hL, coeff_C_mul, inner_rhs_coeff]
  dsimp only [Q₁]
  simp only [coeff_hurwitzMultiplier]
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  · by_cases hm1 : m = 1
    · subst hm1
      rcases eq_or_ne n 0 with rfl | hn0
      · simp [hurwitzDiffSeq_zero_zero]
        field_simp [hr]
      · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
        simp [hn1, hurwitzDiffSeq_zero_of_pos φ a hn1]
        field_simp [hr]
        ring
    · by_cases hmn1 : m ≤ n + 1
      · have hm2 : 2 ≤ m := by omega
        have hm1_pos : 1 ≤ m := by omega
        have hm_sub2_le : m - 2 ≤ n := by omega
        have hm_sub1_le : m - 1 ≤ n := by omega
        have hm_ne_n2 : m ≠ n + 2 := by omega
        have h1m : 1 ≤ m ∧ m ≤ n + 1 := ⟨hm1_pos, hmn1⟩
        simp only [hm2, ↓reduceIte, hm_sub2_le, hm1_pos, hm_sub1_le, hm0, h1m, and_self, hm_ne_n2,
          zero_add, add_zero]
        have hp2 : r ^ m = r ^ 2 * r ^ (m - 2) := by
          rw [← pow_add]; congr 1; omega
        have hp1 : r ^ (m - 1) = r * r ^ (m - 2) := by
          rw [← pow_succ']; congr 1; omega
        rw [hurwitzDiffSeq_def]
        have h0_lt : 0 < m - 1 ∧ m - 1 ≤ n + 1 := ⟨by omega, by omega⟩
        have hm_sub1_sub : m - 1 - 1 = m - 2 := by omega
        have hm_sub1_add : m - 1 + 1 = m := by omega
        simp only [h0_lt, and_self, ↓reduceIte, hm_sub1_sub, hm_sub1_add, hm_sub1_le]
        by_cases hmn : m ≤ n
        · have hm_lt : m - 1 < n := by omega
          simp only [hmn, ↓reduceIte, hm_lt]
          rw [hp2, hp1]
          field_simp [hr]
          ring
        · have hm_not_lt : ¬ m - 1 < n := by omega
          simp only [hmn, ↓reduceIte, hm_not_lt]
          rw [hp2, hp1]
          field_simp [hr]
          ring
      · by_cases hmn2 : m = n + 2
        · subst hmn2
          have h2le : 2 ≤ n + 2 := by omega
          have h1le : 1 ≤ n + 2 := by omega
          have hnot_sub1 : ¬ n + 2 - 1 ≤ n := by omega
          have hnot_le : ¬ n + 2 ≤ n := by omega
          have hne0 : n + 2 ≠ 0 := by omega
          have hnot_le_n1 : ¬ n + 2 ≤ n + 1 := by omega
          simp only [h2le, ↓reduceIte, Nat.add_sub_cancel, le_refl, h1le, hnot_sub1, hnot_le,
            hne0, hnot_le_n1, and_false, zero_add]
          have hp : r ^ (n + 2) = r ^ 2 * r ^ n := by rw [← pow_add]; ring_nf
          rw [hp]
          field_simp [hr]
          ring
        · have h1 : ¬ m - 2 ≤ n := by omega
          have h2 : ¬ m - 1 ≤ n := by omega
          have h3 : ¬ m ≤ n := by omega
          have h4 : ¬ (1 ≤ m ∧ m ≤ n + 1) := by omega
          simp [h1, h2, h3, hm0, h4, hmn2]

/-- Any solution of Hurwitz's inequality system yields `HasPositiveCoeffs` for `hurwitzMultiplier`.
-/
theorem hasPositiveCoeffs_hurwitzMultiplier {r φ : ℝ} (hr : 0 < r) {a : ℕ → ℝ} {n : ℕ}
    (hsol : HurwitzSystemSolution φ a n) :
    HasPositiveCoeffs (hurwitzMultiplier r a n) := by
  set Q₁ := hurwitzMultiplier r a n
  have hcn : 0 < Q₁.coeff n := by
    simp only [Q₁, coeff_hurwitzMultiplier, le_refl, ↓reduceIte]
    exact div_pos (hsol.1 n (le_refl n)) (pow_pos hr n)
  have hne : Q₁ ≠ 0 := by
    intro h
    rw [h, coeff_zero] at hcn
    exact lt_irrefl 0 hcn
  have hdeg : Q₁.natDegree ≤ n := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    simp [Q₁, coeff_hurwitzMultiplier, Nat.not_le.mpr hk]
  refine ⟨hne, fun k hk ↦ ?_⟩
  have hkn : k ≤ n := hk.trans hdeg
  simp only [Q₁, coeff_hurwitzMultiplier, hkn, ↓reduceIte]
  exact div_pos (hsol.1 k hkn) (pow_pos hr k)

/-- Any solution of Hurwitz's inequality system yields `HasPositiveCoeffs` for the product
$(x^2 - 2 r \cos \phi \, x + r^2) Q_1(x)$. -/
theorem hasPositiveCoeffs_quadratic_mul_hurwitzMultiplier {r φ : ℝ} (hr : 0 < r) {a : ℕ → ℝ}
    {n : ℕ} (hsol : HurwitzSystemSolution φ a n) :
    HasPositiveCoeffs
      ((X ^ 2 - C (2 * r * Real.cos φ) * X + C (r ^ 2)) * hurwitzMultiplier r a n) := by
  rw [quadratic_mul_hurwitzMultiplier_eq hr.ne' φ a n]
  set P : ℝ[X] := C (a 0) +
    (∑ k ∈ Finset.range (n + 1), C (hurwitzDiffSeq φ a n k / r ^ (k + 1)) * X ^ (k + 1)) +
    C (a n / r ^ (n + 2)) * X ^ (n + 2)
  have hcn2 : 0 < P.coeff (n + 2) := by
    dsimp only [P]
    rw [inner_rhs_coeff]
    have h1 : n + 2 ≠ 0 := by omega
    have h2 : ¬ (1 ≤ n + 2 ∧ n + 2 ≤ n + 1) := by omega
    simp only [h1, ↓reduceIte, h2, zero_add]
    exact div_pos (hsol.1 n (le_refl n)) (pow_pos hr (n + 2))
  have hP_ne : P ≠ 0 := by
    intro h
    rw [h, coeff_zero] at hcn2
    exact lt_irrefl 0 hcn2
  have hP_deg : P.natDegree ≤ n + 2 := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro m hm
    dsimp only [P]
    rw [inner_rhs_coeff]
    simp [show m ≠ 0 by omega, show ¬ (1 ≤ m ∧ m ≤ n + 1) by omega, show m ≠ n + 2 by omega]
  have hP_pos : HasPositiveCoeffs P := by
    refine ⟨hP_ne, fun m hm ↦ ?_⟩
    have hm_le : m ≤ n + 2 := hm.trans hP_deg
    dsimp only [P]
    rw [inner_rhs_coeff]
    rcases eq_or_ne m 0 with rfl | hm0
    · simp [hsol.1 0 (Nat.zero_le n)]
    · by_cases hmn1 : m ≤ n + 1
      · have hm1 : 1 ≤ m ∧ m ≤ n + 1 := ⟨by omega, hmn1⟩
        have hmn2 : m ≠ n + 2 := by omega
        simp only [hm0, ↓reduceIte, hm1, hmn2, zero_add, add_zero]
        exact div_pos (hsol.2 (m - 1) (by omega)) (pow_pos hr m)
      · have hmn2 : m = n + 2 := by omega
        rcases hmn2 with rfl
        have h2 : ¬ (1 ≤ n + 2 ∧ n + 2 ≤ n + 1) := by omega
        simp only [hm0, ↓reduceIte, h2, zero_add]
        exact div_pos (hsol.1 n (le_refl n)) (pow_pos hr (n + 2))
  exact hP_pos.smul (sq_pos_of_pos hr)

/-- Sufficiency of Hurwitz's inequality system (Section 1.1): if `0 < r` and
`HurwitzSystemSolution φ a n`, then $x^2 - 2 r \cos \phi \, x + r^2$ admits a positive
representation. -/
theorem hasPositiveRepresentation_quadratic_of_hurwitzSystem {r φ : ℝ} (hr : 0 < r) {a : ℕ → ℝ}
    {n : ℕ} (hsol : HurwitzSystemSolution φ a n) :
    HasPositiveRepresentation (X ^ 2 - C (2 * r * Real.cos φ) * X + C (r ^ 2)) :=
  ⟨hurwitzMultiplier r a n,
    (X ^ 2 - C (2 * r * Real.cos φ) * X + C (r ^ 2)) * hurwitzMultiplier r a n,
    hasPositiveCoeffs_hurwitzMultiplier hr hsol,
    hasPositiveCoeffs_quadratic_mul_hurwitzMultiplier hr hsol,
    rfl⟩

end HurwitzSystem

section GeometricInterpretation

/-- Line $g(p, u)$ in Hesse normal form at signed distance `p` from the origin making angle `u`
with the positive $x$-axis (Section 1.2). -/
@[expose] def hesseLine (p u : ℝ) : Set (ℝ × ℝ) :=
  {q : ℝ × ℝ | -q.1 * Real.sin u + q.2 * Real.cos u = p}

/-- Unapplied unfolding equation for `hesseLine`. -/
theorem hesseLine_def :
    hesseLine = fun p u : ℝ ↦ {q : ℝ × ℝ | -q.1 * Real.sin u + q.2 * Real.cos u = p} :=
  rfl

/-- Membership characterization for `hesseLine`. -/
@[simp, grind =]
theorem mem_hesseLine_iff {p u : ℝ} {q : ℝ × ℝ} :
    q ∈ hesseLine p u ↔ -q.1 * Real.sin u + q.2 * Real.cos u = p :=
  Iff.rfl

/-- Intersection point of `hesseLine p₁ (u - φ)` and `hesseLine p₂ u` (for `Real.sin φ ≠ 0`). -/
@[expose] noncomputable def hesseIntersectLeft (p₁ p₂ u φ : ℝ) : ℝ × ℝ :=
  let t := (p₁ - p₂ * Real.cos φ) / Real.sin φ
  (-p₂ * Real.sin u + t * Real.cos u, p₂ * Real.cos u + t * Real.sin u)

/-- Intersection point of `hesseLine p₂ u` and `hesseLine p₃ (u + φ)` (for `Real.sin φ ≠ 0`). -/
@[expose] noncomputable def hesseIntersectRight (p₂ p₃ u φ : ℝ) : ℝ × ℝ :=
  let t := (p₂ * Real.cos φ - p₃) / Real.sin φ
  (-p₂ * Real.sin u + t * Real.cos u, p₂ * Real.cos u + t * Real.sin u)

/-- `hesseIntersectLeft p₁ p₂ u φ` lies on both `hesseLine p₁ (u - φ)` and `hesseLine p₂ u`
whenever `Real.sin φ ≠ 0`. -/
theorem hesseIntersectLeft_mem {p₁ p₂ u φ : ℝ} (hsin : Real.sin φ ≠ 0) :
    hesseIntersectLeft p₁ p₂ u φ ∈ hesseLine p₁ (u - φ) ∩ hesseLine p₂ u := by
  simp only [Set.mem_inter_iff, mem_hesseLine_iff, hesseIntersectLeft]
  refine ⟨?_, ?_⟩
  · rw [Real.sin_sub, Real.cos_sub]
    have hsc : Real.sin u ^ 2 + Real.cos u ^ 2 = 1 := Real.sin_sq_add_cos_sq u
    calc
      -(-p₂ * Real.sin u + (p₁ - p₂ * Real.cos φ) / Real.sin φ * Real.cos u) *
            (Real.sin u * Real.cos φ - Real.cos u * Real.sin φ) +
          (p₂ * Real.cos u + (p₁ - p₂ * Real.cos φ) / Real.sin φ * Real.sin u) *
            (Real.cos u * Real.cos φ + Real.sin u * Real.sin φ)
        = (p₂ * Real.cos φ + (p₁ - p₂ * Real.cos φ) / Real.sin φ * Real.sin φ) *
            (Real.sin u ^ 2 + Real.cos u ^ 2) := by ring
      _ = p₁ := by
          rw [hsc, mul_one, div_mul_cancel₀ _ hsin]
          ring
  · have hsc : Real.sin u ^ 2 + Real.cos u ^ 2 = 1 := Real.sin_sq_add_cos_sq u
    calc
      -(-p₂ * Real.sin u + (p₁ - p₂ * Real.cos φ) / Real.sin φ * Real.cos u) * Real.sin u +
          (p₂ * Real.cos u + (p₁ - p₂ * Real.cos φ) / Real.sin φ * Real.sin u) * Real.cos u
        = p₂ * (Real.sin u ^ 2 + Real.cos u ^ 2) := by ring
      _ = p₂ := by rw [hsc, mul_one]

/-- `hesseIntersectRight p₂ p₃ u φ` lies on both `hesseLine p₂ u` and `hesseLine p₃ (u + φ)`
whenever `Real.sin φ ≠ 0`. -/
theorem hesseIntersectRight_mem {p₂ p₃ u φ : ℝ} (hsin : Real.sin φ ≠ 0) :
    hesseIntersectRight p₂ p₃ u φ ∈ hesseLine p₂ u ∩ hesseLine p₃ (u + φ) := by
  simp only [Set.mem_inter_iff, mem_hesseLine_iff, hesseIntersectRight]
  refine ⟨?_, ?_⟩
  · have hsc : Real.sin u ^ 2 + Real.cos u ^ 2 = 1 := Real.sin_sq_add_cos_sq u
    calc
      -(-p₂ * Real.sin u + (p₂ * Real.cos φ - p₃) / Real.sin φ * Real.cos u) * Real.sin u +
          (p₂ * Real.cos u + (p₂ * Real.cos φ - p₃) / Real.sin φ * Real.sin u) * Real.cos u
        = p₂ * (Real.sin u ^ 2 + Real.cos u ^ 2) := by ring
      _ = p₂ := by rw [hsc, mul_one]
  · rw [Real.sin_add, Real.cos_add]
    have hsc : Real.sin u ^ 2 + Real.cos u ^ 2 = 1 := Real.sin_sq_add_cos_sq u
    calc
      -(-p₂ * Real.sin u + (p₂ * Real.cos φ - p₃) / Real.sin φ * Real.cos u) *
            (Real.sin u * Real.cos φ + Real.cos u * Real.sin φ) +
          (p₂ * Real.cos u + (p₂ * Real.cos φ - p₃) / Real.sin φ * Real.sin u) *
            (Real.cos u * Real.cos φ - Real.sin u * Real.sin φ)
        = (p₂ * Real.cos φ - (p₂ * Real.cos φ - p₃) / Real.sin φ * Real.sin φ) *
            (Real.sin u ^ 2 + Real.cos u ^ 2) := by ring
      _ = p₃ := by
          rw [hsc, mul_one, div_mul_cancel₀ _ hsin]
          ring

/-- Uniqueness of the intersection point of `hesseLine p₁ (u - φ)` and `hesseLine p₂ u`. -/
theorem eq_hesseIntersectLeft {p₁ p₂ u φ : ℝ} (hsin : Real.sin φ ≠ 0) {q : ℝ × ℝ}
    (hq₁ : q ∈ hesseLine p₁ (u - φ)) (hq₂ : q ∈ hesseLine p₂ u) :
    q = hesseIntersectLeft p₁ p₂ u φ := by
  rw [mem_hesseLine_iff, Real.sin_sub, Real.cos_sub] at hq₁
  rw [mem_hesseLine_iff] at hq₂
  have hsc : Real.sin u ^ 2 + Real.cos u ^ 2 = 1 := Real.sin_sq_add_cos_sq u
  have ht : q.1 * Real.cos u + q.2 * Real.sin u = (p₁ - p₂ * Real.cos φ) / Real.sin φ := by
    rw [eq_div_iff hsin]
    calc
      (q.1 * Real.cos u + q.2 * Real.sin u) * Real.sin φ
        = (-q.1 * (Real.sin u * Real.cos φ - Real.cos u * Real.sin φ) +
              q.2 * (Real.cos u * Real.cos φ + Real.sin u * Real.sin φ)) -
            (-q.1 * Real.sin u + q.2 * Real.cos u) * Real.cos φ := by ring
      _ = p₁ - p₂ * Real.cos φ := by rw [hq₁, hq₂]
  ext
  · dsimp only [hesseIntersectLeft]
    calc
      q.1 = -(-q.1 * Real.sin u + q.2 * Real.cos u) * Real.sin u +
              (q.1 * Real.cos u + q.2 * Real.sin u) * Real.cos u +
              q.1 * (1 - (Real.sin u ^ 2 + Real.cos u ^ 2)) := by ring
      _ = -p₂ * Real.sin u + (p₁ - p₂ * Real.cos φ) / Real.sin φ * Real.cos u := by
          rw [hq₂, ht, hsc]; ring
  · dsimp only [hesseIntersectLeft]
    calc
      q.2 = (-q.1 * Real.sin u + q.2 * Real.cos u) * Real.cos u +
              (q.1 * Real.cos u + q.2 * Real.sin u) * Real.sin u +
              q.2 * (1 - (Real.sin u ^ 2 + Real.cos u ^ 2)) := by ring
      _ = p₂ * Real.cos u + (p₁ - p₂ * Real.cos φ) / Real.sin φ * Real.sin u := by
          rw [hq₂, ht, hsc]; ring

/-- Signed segment length along `(Real.cos u, Real.sin u)` between `hesseIntersectLeft p₁ p₂ u φ`
and `hesseIntersectRight p₂ p₃ u φ` (Section 1.2, Figs. 1–2). -/
theorem hesseIntersect_signed_diff (p₁ p₂ p₃ u φ : ℝ) :
    let q₁ := hesseIntersectLeft p₁ p₂ u φ
    let q₂ := hesseIntersectRight p₂ p₃ u φ
    (q₁.1 - q₂.1) * Real.cos u + (q₁.2 - q₂.2) * Real.sin u =
      (p₁ + p₃ - 2 * p₂ * Real.cos φ) / Real.sin φ := by
  dsimp only [hesseIntersectLeft, hesseIntersectRight]
  have hsc : Real.sin u ^ 2 + Real.cos u ^ 2 = 1 := Real.sin_sq_add_cos_sq u
  calc
    ((-p₂ * Real.sin u + (p₁ - p₂ * Real.cos φ) / Real.sin φ * Real.cos u) -
          (-p₂ * Real.sin u + (p₂ * Real.cos φ - p₃) / Real.sin φ * Real.cos u)) * Real.cos u +
        ((p₂ * Real.cos u + (p₁ - p₂ * Real.cos φ) / Real.sin φ * Real.sin u) -
          (p₂ * Real.cos u + (p₂ * Real.cos φ - p₃) / Real.sin φ * Real.sin u)) * Real.sin u
      = ((p₁ - p₂ * Real.cos φ) / Real.sin φ - (p₂ * Real.cos φ - p₃) / Real.sin φ) *
          (Real.sin u ^ 2 + Real.cos u ^ 2) := by ring
    _ = (p₁ + p₃ - 2 * p₂ * Real.cos φ) / Real.sin φ := by
        rw [hsc, mul_one]; ring

/-- Concurrency characterization (Section 1.2): for `Real.sin φ ≠ 0`, the three Hesse lines
`hesseLine p₁ (u - φ)`, `hesseLine p₂ u`, and `hesseLine p₃ (u + φ)` pass through a common point
if and only if `p₁ + p₃ - 2 * p₂ * Real.cos φ = 0`. -/
theorem hesseLine_concurrent_iff {p₁ p₂ p₃ u φ : ℝ} (hsin : Real.sin φ ≠ 0) :
    (∃ q : ℝ × ℝ,
        q ∈ hesseLine p₁ (u - φ) ∧ q ∈ hesseLine p₂ u ∧ q ∈ hesseLine p₃ (u + φ)) ↔
      p₁ + p₃ - 2 * p₂ * Real.cos φ = 0 := by
  constructor
  · rintro ⟨q, hq₁, hq₂, hq₃⟩
    have hq_eq : q = hesseIntersectLeft p₁ p₂ u φ := eq_hesseIntersectLeft hsin hq₁ hq₂
    rcases hq_eq with rfl
    have hL2 := (hesseIntersectLeft_mem (p₁ := p₁) (p₂ := p₂) (u := u) hsin).2
    have hR2 := (hesseIntersectRight_mem (p₂ := p₂) (p₃ := p₃) (u := u) hsin).1
    have hR := (hesseIntersectRight_mem (p₂ := p₂) (p₃ := p₃) (u := u) hsin).2
    rw [mem_hesseLine_iff] at hL2 hR2
    rw [mem_hesseLine_iff, Real.sin_add, Real.cos_add] at hq₃ hR
    have h1 := hesseIntersect_signed_diff p₁ p₂ p₃ u φ
    dsimp only at h1
    set a := hesseIntersectLeft p₁ p₂ u φ
    set b := hesseIntersectRight p₂ p₃ u φ
    have hq₃' : -a.1 * (Real.sin u * Real.cos φ + Real.cos u * Real.sin φ) +
        a.2 * (Real.cos u * Real.cos φ - Real.sin u * Real.sin φ) = p₃ := hq₃
    have hR' : -b.1 * (Real.sin u * Real.cos φ + Real.cos u * Real.sin φ) +
        b.2 * (Real.cos u * Real.cos φ - Real.sin u * Real.sin φ) = p₃ := hR
    have hsin_eq : -(a.1 - b.1) * Real.sin u + (a.2 - b.2) * Real.cos u = 0 := by linarith
    have hcos_eq : (a.1 - b.1) * Real.cos u + (a.2 - b.2) * Real.sin u = 0 := by
      have h3 : (-(a.1 - b.1) * Real.sin u + (a.2 - b.2) * Real.cos u) * Real.cos φ -
          ((a.1 - b.1) * Real.cos u + (a.2 - b.2) * Real.sin u) * Real.sin φ = 0 := by
        linarith
      rw [hsin_eq, zero_mul, zero_sub, neg_eq_zero, mul_eq_zero] at h3
      exact h3.resolve_right hsin
    rw [hcos_eq] at h1
    exact (div_eq_zero_iff.mp h1.symm).resolve_right hsin
  · intro hzero
    refine ⟨hesseIntersectLeft p₁ p₂ u φ, (hesseIntersectLeft_mem hsin).1,
      (hesseIntersectLeft_mem hsin).2, ?_⟩
    have hR := (hesseIntersectRight_mem (p₂ := p₂) (p₃ := p₃) (u := u) hsin).2
    have h1 := hesseIntersect_signed_diff p₁ p₂ p₃ u φ
    dsimp only at h1
    rw [hzero, zero_div] at h1
    have h2 : -((hesseIntersectLeft p₁ p₂ u φ).1 - (hesseIntersectRight p₂ p₃ u φ).1) *
          Real.sin u +
        ((hesseIntersectLeft p₁ p₂ u φ).2 - (hesseIntersectRight p₂ p₃ u φ).2) *
          Real.cos u = 0 := by
      have hL2 := (hesseIntersectLeft_mem (p₁ := p₁) (p₂ := p₂) (u := u) hsin).2
      have hR2 := (hesseIntersectRight_mem (p₂ := p₂) (p₃ := p₃) (u := u) hsin).1
      rw [mem_hesseLine_iff] at hL2 hR2
      linarith
    rw [mem_hesseLine_iff, Real.sin_add, Real.cos_add] at hR ⊢
    calc
      -(hesseIntersectLeft p₁ p₂ u φ).1 * (Real.sin u * Real.cos φ + Real.cos u * Real.sin φ) +
          (hesseIntersectLeft p₁ p₂ u φ).2 * (Real.cos u * Real.cos φ - Real.sin u * Real.sin φ)
        = (-(hesseIntersectRight p₂ p₃ u φ).1 *
              (Real.sin u * Real.cos φ + Real.cos u * Real.sin φ) +
            (hesseIntersectRight p₂ p₃ u φ).2 *
              (Real.cos u * Real.cos φ - Real.sin u * Real.sin φ)) +
            (-((hesseIntersectLeft p₁ p₂ u φ).1 - (hesseIntersectRight p₂ p₃ u φ).1) * Real.sin u +
              ((hesseIntersectLeft p₁ p₂ u φ).2 - (hesseIntersectRight p₂ p₃ u φ).2) * Real.cos u) *
              Real.cos φ -
            (((hesseIntersectLeft p₁ p₂ u φ).1 - (hesseIntersectRight p₂ p₃ u φ).1) * Real.cos u +
              ((hesseIntersectLeft p₁ p₂ u φ).2 - (hesseIntersectRight p₂ p₃ u φ).2) * Real.sin u) *
              Real.sin φ := by ring
      _ = p₃ := by rw [hR, h2, h1]; ring

/-- Hurwitz's degenerate trigonometric sequence $a_k = \frac{a_0}{\sin \phi} \sin((k + 1)\phi)$
(Section 1.2 footnote, Fig. 3). -/
@[expose] noncomputable def hurwitzDegenerateSeq (a₀ φ : ℝ) (k : ℕ) : ℝ :=
  (a₀ / Real.sin φ) * Real.sin ((k + 1 : ℝ) * φ)

/-- Trigonometric three-term identity $\sin(m\phi) + \sin((m+2)\phi) = 2\sin((m+1)\phi)\cos\phi$.
-/
private lemma sin_add_sin_two_step (m : ℕ) (φ : ℝ) :
    Real.sin ((m : ℝ) * φ) + Real.sin ((m + 2 : ℝ) * φ) =
      2 * Real.sin ((m + 1 : ℝ) * φ) * Real.cos φ := by
  have hsub : Real.sin ((m : ℝ) * φ) =
      Real.sin ((m + 1 : ℝ) * φ) * Real.cos φ - Real.cos ((m + 1 : ℝ) * φ) * Real.sin φ := by
    have heq : (m : ℝ) * φ = (m + 1 : ℝ) * φ - φ := by ring
    rw [heq, Real.sin_sub]
  have hadd : Real.sin ((m + 2 : ℝ) * φ) =
      Real.sin ((m + 1 : ℝ) * φ) * Real.cos φ + Real.cos ((m + 1 : ℝ) * φ) * Real.sin φ := by
    have heq : (m + 2 : ℝ) * φ = (m + 1 : ℝ) * φ + φ := by ring
    rw [heq, Real.sin_add]
  linarith

/-- Properties of Hurwitz's degenerate trigonometric sequence (Section 1.2 footnote, Fig. 3):
for `0 < a₀`, `0 < φ`, `(n + 1) * φ < Real.pi`, and `Real.pi ≤ (n + 2) * φ`
(with `φ < Real.pi / 2`), we have `a k > 0` for `k ≤ n`, `hurwitzDiffSeq φ a n k = 0` for
`k < n`, and `hurwitzDiffSeq φ a n n > 0` whenever `Real.pi < (n + 2) * φ`. -/
theorem hurwitzDegenerateSeq_properties {a₀ φ : ℝ} (ha₀ : 0 < a₀) (hφ0 : 0 < φ)
    (hφ2 : φ < Real.pi / 2) {n : ℕ} (h1 : (n + 1 : ℝ) * φ < Real.pi)
    (h2 : Real.pi ≤ (n + 2 : ℝ) * φ) :
    (∀ k ≤ n, 0 < hurwitzDegenerateSeq a₀ φ k) ∧
      (∀ k < n, hurwitzDiffSeq φ (hurwitzDegenerateSeq a₀ φ) n k = 0) ∧
      (Real.pi < (n + 2 : ℝ) * φ → 0 < hurwitzDiffSeq φ (hurwitzDegenerateSeq a₀ φ) n n) := by
  have hφ_pi : φ < Real.pi := by linarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ0 hφ_pi
  have hn1 : 1 ≤ n := by
    by_contra hlt
    have hn0 : n = 0 := by omega
    rcases hn0 with rfl
    simp only [Nat.cast_zero, zero_add] at h2
    linarith [Real.pi_pos]
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    dsimp only [hurwitzDegenerateSeq]
    have hpos1 : 0 < (k + 1 : ℝ) * φ := mul_pos (by positivity) hφ0
    have hlt1 : (k + 1 : ℝ) * φ < Real.pi := by
      have hle : (k + 1 : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast Nat.succ_le_succ hk
      nlinarith
    exact mul_pos (div_pos ha₀ hsin_pos) (Real.sin_pos_of_pos_of_lt_pi hpos1 hlt1)
  · intro k hk
    rcases eq_or_ne k 0 with rfl | hk0
    · rw [hurwitzDiffSeq_zero_of_pos φ _ hn1]
      dsimp only [hurwitzDegenerateSeq]
      have htri := sin_add_sin_two_step 0 φ
      simp only [Nat.cast_zero, zero_mul, Real.sin_zero, zero_add, one_mul] at htri
      have heq1 : ((1 : ℕ) + 1 : ℝ) * φ = 2 * φ := by norm_num
      have heq0 : ((0 : ℕ) + 1 : ℝ) * φ = φ := by norm_num
      rw [heq1, heq0, htri]
      ring
    · rw [hurwitzDiffSeq_interior φ _ (Nat.pos_of_ne_zero hk0) hk]
      dsimp only [hurwitzDegenerateSeq]
      have htri := sin_add_sin_two_step k φ
      have hsub1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hk0), Nat.cast_one]
      have ha1 : (((k - 1 : ℕ) + 1 : ℝ) * φ) = (k : ℝ) * φ := by rw [hsub1]; ring
      have ha2 : (((k + 1 : ℕ) + 1 : ℝ) * φ) = (k + 2 : ℝ) * φ := by push_cast; ring
      rw [ha1, ha2]
      calc
        a₀ / Real.sin φ * Real.sin ((k : ℝ) * φ) +
            a₀ / Real.sin φ * Real.sin ((k + 2 : ℝ) * φ) -
            2 * (a₀ / Real.sin φ * Real.sin ((k + 1 : ℝ) * φ)) * Real.cos φ
          = (a₀ / Real.sin φ) *
              (Real.sin ((k : ℝ) * φ) + Real.sin ((k + 2 : ℝ) * φ) -
                2 * Real.sin ((k + 1 : ℝ) * φ) * Real.cos φ) := by ring
        _ = 0 := by rw [htri, sub_self, mul_zero]
  · intro hgt
    rw [hurwitzDiffSeq_last_of_pos φ _ hn1]
    dsimp only [hurwitzDegenerateSeq]
    have hsub1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub hn1, Nat.cast_one]
    have ha1 : (((n - 1 : ℕ) + 1 : ℝ) * φ) = (n : ℝ) * φ := by rw [hsub1]; ring
    have htri := sin_add_sin_two_step n φ
    rw [ha1]
    calc
      a₀ / Real.sin φ * Real.sin ((n : ℝ) * φ) -
          2 * (a₀ / Real.sin φ * Real.sin ((n + 1 : ℝ) * φ)) * Real.cos φ
        = (a₀ / Real.sin φ) *
            ((Real.sin ((n : ℝ) * φ) + Real.sin ((n + 2 : ℝ) * φ) -
              2 * Real.sin ((n + 1 : ℝ) * φ) * Real.cos φ) -
              Real.sin ((n + 2 : ℝ) * φ)) := by ring
      _ = -(a₀ / Real.sin φ) * Real.sin ((n + 2 : ℝ) * φ) := by rw [htri]; ring
      _ > 0 := by
          have hsin_eq : Real.sin ((n + 2 : ℝ) * φ) = -Real.sin ((n + 2 : ℝ) * φ - Real.pi) := by
            rw [Real.sin_sub_pi, neg_neg]
          have hpos_sub : 0 < (n + 2 : ℝ) * φ - Real.pi := by linarith
          have hlt_sub : (n + 2 : ℝ) * φ - Real.pi < Real.pi := by linarith
          have hsin_neg : Real.sin ((n + 2 : ℝ) * φ) < 0 := by
            rw [hsin_eq]
            exact neg_lt_zero.mpr (Real.sin_pos_of_pos_of_lt_pi hpos_sub hlt_sub)
          nlinarith [div_pos ha₀ hsin_pos]

/-- Telescoping identity for `hurwitzDiffSeq φ a n k * Real.sin ((k + 1) * φ)` (Section 1.2
footnote). -/
private lemma hurwitzDiffSeq_mul_sin_eq_sub (φ : ℝ) (a : ℕ → ℝ) (n k : ℕ) :
    hurwitzDiffSeq φ a n k * Real.sin ((k + 1 : ℝ) * φ) =
      ((if 0 < k ∧ k ≤ n + 1 then a (k - 1) else 0) * Real.sin ((k + 1 : ℝ) * φ) -
        (if k ≤ n then a k else 0) * Real.sin ((k : ℝ) * φ)) -
      ((if k + 1 ≤ n + 1 then a k else 0) * Real.sin (((k + 1 : ℕ) + 1 : ℝ) * φ) -
        (if k < n then a (k + 1) else 0) * Real.sin ((k + 1 : ℝ) * φ)) := by
  rw [hurwitzDiffSeq_def]
  have htri : Real.sin ((k : ℝ) * φ) + Real.sin ((k + 2 : ℝ) * φ) =
      2 * Real.sin ((k + 1 : ℝ) * φ) * Real.cos φ := sin_add_sin_two_step k φ
  have hk_iff : k + 1 ≤ n + 1 ↔ k ≤ n := Nat.succ_le_succ_iff
  have hk2 : (((k + 1 : ℕ) + 1 : ℝ)) = (k + 2 : ℝ) := by push_cast; ring
  simp only [hk_iff, hk2]
  calc
    ((if 0 < k ∧ k ≤ n + 1 then a (k - 1) else 0) +
          (if k < n then a (k + 1) else 0) -
          2 * (if k ≤ n then a k else 0) * Real.cos φ) * Real.sin ((k + 1 : ℝ) * φ)
      = (if 0 < k ∧ k ≤ n + 1 then a (k - 1) else 0) * Real.sin ((k + 1 : ℝ) * φ) +
          (if k < n then a (k + 1) else 0) * Real.sin ((k + 1 : ℝ) * φ) -
          (if k ≤ n then a k else 0) * (2 * Real.sin ((k + 1 : ℝ) * φ) * Real.cos φ) := by ring
    _ = ((if 0 < k ∧ k ≤ n + 1 then a (k - 1) else 0) * Real.sin ((k + 1 : ℝ) * φ) -
          (if k ≤ n then a k else 0) * Real.sin ((k : ℝ) * φ)) -
        ((if k ≤ n then a k else 0) * Real.sin ((k + 2 : ℝ) * φ) -
          (if k < n then a (k + 1) else 0) * Real.sin ((k + 1 : ℝ) * φ)) := by
        rw [← htri]; ring

/-- Necessity of `Real.pi < (n + 2 : ℝ) * φ` (Section 1.2 footnote, Fig. 4): if
`(n + 2 : ℝ) * φ ≤ Real.pi`, no solution to Hurwitz's inequality system exists. -/
theorem not_hurwitzSystemSolution_of_le_pi {φ : ℝ} (hφ0 : 0 < φ) {n : ℕ}
    (hle : (n + 2 : ℝ) * φ ≤ Real.pi) :
    ¬ ∃ a : ℕ → ℝ, HurwitzSystemSolution φ a n := by
  rintro ⟨a, hsol⟩
  let f : ℕ → ℝ := fun k ↦
    (if 0 < k ∧ k ≤ n + 1 then a (k - 1) else 0) * Real.sin ((k + 1 : ℝ) * φ) -
      (if k ≤ n then a k else 0) * Real.sin ((k : ℝ) * φ)
  have hsum_pos :
      0 < ∑ k ∈ Finset.range (n + 1), hurwitzDiffSeq φ a n k * Real.sin ((k + 1 : ℝ) * φ) := by
    refine Finset.sum_pos (fun k hk ↦ ?_) ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩
    rw [Finset.mem_range, Nat.lt_succ_iff] at hk
    have hb : 0 < hurwitzDiffSeq φ a n k := hsol.2 k hk
    have hpos1 : 0 < (k + 1 : ℝ) * φ := mul_pos (by positivity) hφ0
    have hlt1 : (k + 1 : ℝ) * φ < Real.pi := by
      have hle' : (k + 1 : ℝ) < (n + 2 : ℝ) := by exact_mod_cast (show k + 1 < n + 2 by omega)
      nlinarith
    exact mul_pos hb (Real.sin_pos_of_pos_of_lt_pi hpos1 hlt1)
  have hsum_eq :
      (∑ k ∈ Finset.range (n + 1), hurwitzDiffSeq φ a n k * Real.sin ((k + 1 : ℝ) * φ)) =
        f 0 - f (n + 1) := by
    have hterm : ∀ k ∈ Finset.range (n + 1),
        hurwitzDiffSeq φ a n k * Real.sin ((k + 1 : ℝ) * φ) = f k - f (k + 1) := by
      intro k _
      have h := hurwitzDiffSeq_mul_sin_eq_sub φ a n k
      dsimp only [f]
      rw [h]
      have h1 : 0 < k + 1 := Nat.succ_pos k
      have h2 : k + 1 ≤ n + 1 ↔ k ≤ n := Nat.succ_le_succ_iff
      have h3 : k + 1 - 1 = k := Nat.succ_sub_one k
      have h4 : k + 1 ≤ n ↔ k < n := Nat.succ_le_iff
      have h5 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; rfl
      simp only [h1, true_and, h2, h3, h4, h5]
    rw [Finset.sum_congr rfl hterm, Finset.sum_range_sub']
  have hf0 : f 0 = 0 := by simp [f]
  have hfn1 : f (n + 1) = a n * Real.sin ((n + 2 : ℝ) * φ) := by
    dsimp only [f]
    have h1 : 0 < n + 1 ∧ n + 1 ≤ n + 1 := ⟨Nat.succ_pos n, le_refl _⟩
    have h2 : ¬ n + 1 ≤ n := Nat.not_succ_le_self n
    have h3 : ((n + 1 : ℕ) + 1 : ℝ) * φ = (n + 2 : ℝ) * φ := by push_cast; ring
    simp only [h1, and_self, ↓reduceIte, Nat.add_sub_cancel, h2, zero_mul, sub_zero]
    rw [h3]
  rw [hsum_eq, hf0, hfn1, zero_sub] at hsum_pos
  have hsin_nonneg : 0 ≤ Real.sin ((n + 2 : ℝ) * φ) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg (by positivity) hφ0.le) hle
  have han_pos : 0 < a n := hsol.1 n (le_refl n)
  linarith [mul_nonneg han_pos.le hsin_nonneg]

/-- One-step extension of a Hurwitz system solution from length `n` to `n + 1` when
`0 < φ < Real.pi / 2`. -/
theorem HurwitzSystemSolution.succ {φ : ℝ} (hφ0 : 0 < φ) (hφ2 : φ < Real.pi / 2) {a : ℕ → ℝ}
    {n : ℕ} (hsol : HurwitzSystemSolution φ a n) :
    HurwitzSystemSolution φ (fun k ↦ if k ≤ n then a k else a n / (4 * Real.cos φ)) (n + 1) := by
  have hcos_pos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hφ2⟩
  set ε : ℝ := a n / (4 * Real.cos φ)
  have hε_pos : 0 < ε := div_pos (hsol.1 n (le_refl n)) (by linarith)
  let a' : ℕ → ℝ := fun k ↦ if k ≤ n then a k else ε
  refine ⟨?_, ?_⟩
  · intro k hk
    dsimp only [a']
    split_ifs with hkn
    · exact hsol.1 k hkn
    · exact hε_pos
  · intro k hk
    by_cases hkn : k < n
    · have hsame : hurwitzDiffSeq φ a' (n + 1) k = hurwitzDiffSeq φ a n k := by
        simp only [hurwitzDiffSeq_def, a']
        have h1 : (0 < k ∧ k ≤ n + 1 + 1) ↔ (0 < k ∧ k ≤ n + 1) := by omega
        have h2 : k < n + 1 ↔ True := iff_of_true (by omega) trivial
        have h3 : k < n ↔ True := iff_of_true hkn trivial
        have h4 : k ≤ n + 1 ↔ True := iff_of_true (by omega) trivial
        have h5 : k ≤ n ↔ True := iff_of_true (by omega) trivial
        have h6 : k - 1 ≤ n := by omega
        have h7 : k + 1 ≤ n := by omega
        simp [h1, h2, h3, h4, h5, h6, h7]
      rw [hsame]
      exact hsol.2 k (by omega)
    · by_cases hkeq : k = n
      · rw [hkeq]
        have hrel : hurwitzDiffSeq φ a' (n + 1) n = hurwitzDiffSeq φ a n n + ε := by
          simp only [hurwitzDiffSeq_def, a']
          have h1 : (0 < n ∧ n ≤ n + 1 + 1) ↔ (0 < n ∧ n ≤ n + 1) := by omega
          have h2 : n < n + 1 := Nat.lt_succ_self n
          have h3 : ¬ n < n := Nat.lt_irrefl n
          have h4 : n ≤ n + 1 := Nat.le_succ n
          have h5 : ¬ n + 1 ≤ n := Nat.not_succ_le_self n
          have hsub : n - 1 ≤ n := Nat.sub_le n 1
          simp only [h1, h2, h3, h4, h5, hsub, le_refl, ↓reduceIte, add_zero]
          by_cases hpos : 0 < n
          · simp only [hpos, and_self, ↓reduceIte]
            ring
          · simp only [hpos, false_and, ↓reduceIte]
            ring
        rw [hrel]
        linarith [hsol.2 n (le_refl n)]
      · have hkn1 : k = n + 1 := by omega
        rw [hkn1, hurwitzDiffSeq_last_of_pos φ a' (by omega)]
        dsimp only [a', ε]
        simp only [Nat.add_sub_cancel, le_refl, ↓reduceIte, Nat.not_succ_le_self]
        have hcancel : 2 * (a n / (4 * Real.cos φ)) * Real.cos φ = a n / 2 := by
          field_simp [hcos_pos.ne']
          ring
        rw [hcancel]
        linarith [hsol.1 n (le_refl n)]

end GeometricInterpretation

section SupportFunctionODE

/-- Antiderivative for the right half `[0, φ]` in `support_second_diff_eq_integral`. -/
private lemma hasDerivAt_support_right {p : ℝ → ℝ} (hp : ContDiff ℝ 2 p) (u φ s : ℝ) :
    HasDerivAt
      (fun t ↦ deriv p (u + t) * Real.sin (φ - t) + p (u + t) * Real.cos (φ - t))
      ((p (u + s) + deriv (deriv p) (u + s)) * Real.sin (φ - s)) s := by
  have hp1 : Differentiable ℝ p := hp.differentiable (by decide)
  have hp2 : Differentiable ℝ (deriv p) := hp.differentiable_deriv_two
  have h_arg : HasDerivAt (fun t : ℝ ↦ u + t) 1 s := (hasDerivAt_id s).const_add u
  have h_sub : HasDerivAt (fun t : ℝ ↦ φ - t) (-1) s := (hasDerivAt_id s).const_sub φ
  have hdp : HasDerivAt (fun t ↦ deriv p (u + t)) (deriv (deriv p) (u + s) * 1) s :=
    (hp2 (u + s)).hasDerivAt.comp s h_arg
  have hp0 : HasDerivAt (fun t ↦ p (u + t)) (deriv p (u + s) * 1) s :=
    (hp1 (u + s)).hasDerivAt.comp s h_arg
  have hsin : HasDerivAt (fun t ↦ Real.sin (φ - t)) (Real.cos (φ - s) * -1) s :=
    (Real.hasDerivAt_sin (φ - s)).comp s h_sub
  have hcos : HasDerivAt (fun t ↦ Real.cos (φ - t)) (-Real.sin (φ - s) * -1) s :=
    (Real.hasDerivAt_cos (φ - s)).comp s h_sub
  convert (hdp.mul hsin).add (hp0.mul hcos) using 1
  ring

/-- Antiderivative for the left half `[-φ, 0]` in `support_second_diff_eq_integral`. -/
private lemma hasDerivAt_support_left {p : ℝ → ℝ} (hp : ContDiff ℝ 2 p) (u φ s : ℝ) :
    HasDerivAt
      (fun t ↦ deriv p (u + t) * Real.sin (φ + t) - p (u + t) * Real.cos (φ + t))
      ((p (u + s) + deriv (deriv p) (u + s)) * Real.sin (φ + s)) s := by
  have hp1 : Differentiable ℝ p := hp.differentiable (by decide)
  have hp2 : Differentiable ℝ (deriv p) := hp.differentiable_deriv_two
  have h_arg : HasDerivAt (fun t : ℝ ↦ u + t) 1 s := (hasDerivAt_id s).const_add u
  have h_add : HasDerivAt (fun t : ℝ ↦ φ + t) 1 s := (hasDerivAt_id s).const_add φ
  have hdp : HasDerivAt (fun t ↦ deriv p (u + t)) (deriv (deriv p) (u + s) * 1) s :=
    (hp2 (u + s)).hasDerivAt.comp s h_arg
  have hp0 : HasDerivAt (fun t ↦ p (u + t)) (deriv p (u + s) * 1) s :=
    (hp1 (u + s)).hasDerivAt.comp s h_arg
  have hsin : HasDerivAt (fun t ↦ Real.sin (φ + t)) (Real.cos (φ + s) * 1) s :=
    (Real.hasDerivAt_sin (φ + s)).comp s h_add
  have hcos : HasDerivAt (fun t ↦ Real.cos (φ + t)) (-Real.sin (φ + s) * 1) s :=
    (Real.hasDerivAt_cos (φ + s)).comp s h_add
  convert (hdp.mul hsin).sub (hp0.mul hcos) using 1
  ring

/-- Continuity of `(p (u + s) + deriv (deriv p) (u + s)) * Real.sin (φ - s)` for `ContDiff ℝ 2 p`.
-/
private lemma continuous_support_right {p : ℝ → ℝ} (hp : ContDiff ℝ 2 p) (u φ : ℝ) :
    Continuous fun s : ℝ ↦ (p (u + s) + deriv (deriv p) (u + s)) * Real.sin (φ - s) := by
  have hp0 : Continuous p := hp.continuous
  have hp2 : Continuous (deriv (deriv p)) := (hp.deriv' (n := 1)).continuous_deriv (le_refl 1)
  exact ((hp0.comp (continuous_const.add continuous_id)).add
    (hp2.comp (continuous_const.add continuous_id))).mul
    (Real.continuous_sin.comp (continuous_const.sub continuous_id))

/-- Continuity of `(p (u + s) + deriv (deriv p) (u + s)) * Real.sin (φ + s)` for `ContDiff ℝ 2 p`.
-/
private lemma continuous_support_left {p : ℝ → ℝ} (hp : ContDiff ℝ 2 p) (u φ : ℝ) :
    Continuous fun s : ℝ ↦ (p (u + s) + deriv (deriv p) (u + s)) * Real.sin (φ + s) := by
  have hp0 : Continuous p := hp.continuous
  have hp2 : Continuous (deriv (deriv p)) := (hp.deriv' (n := 1)).continuous_deriv (le_refl 1)
  exact ((hp0.comp (continuous_const.add continuous_id)).add
    (hp2.comp (continuous_const.add continuous_id))).mul
    (Real.continuous_sin.comp (continuous_const.add continuous_id))

/-- Right-side FTC evaluation on `[0, b]` for `support_second_diff_eq_integral`. -/
private lemma integral_support_right {p : ℝ → ℝ} (hp : ContDiff ℝ 2 p) (u φ b : ℝ) :
    (∫ s in (0 : ℝ)..b, (p (u + s) + deriv (deriv p) (u + s)) * Real.sin (φ - s)) =
      (deriv p (u + b) * Real.sin (φ - b) + p (u + b) * Real.cos (φ - b)) -
        (deriv p u * Real.sin φ + p u * Real.cos φ) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ hasDerivAt_support_right hp u φ s)
    ((continuous_support_right hp u φ).intervalIntegrable 0 b)]
  simp

/-- Left-side FTC evaluation on `[-φ, 0]` for `support_second_diff_eq_integral`. -/
private lemma integral_support_left {p : ℝ → ℝ} (hp : ContDiff ℝ 2 p) (u φ : ℝ) :
    (∫ s in (-φ)..(0 : ℝ), (p (u + s) + deriv (deriv p) (u + s)) * Real.sin (φ + s)) =
      p (u - φ) + deriv p u * Real.sin φ - p u * Real.cos φ := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ hasDerivAt_support_left hp u φ s)
    ((continuous_support_left hp u φ).intervalIntegrable (-φ) 0)]
  have heq : u + -φ = u - φ := sub_eq_add_neg u φ
  rw [heq]
  simp only [add_zero, add_neg_cancel, Real.sin_zero, mul_zero, Real.cos_zero, mul_one, zero_sub]
  ring

/-- Integral representation of the second difference of a $C^2$ support function (Section 1.2,
eq. (6)):
$$p(u - \phi) + p(u + \phi) - 2 p(u) \cos \phi =
  \int_{-\phi}^{\phi} (p(u + s) + p''(u + s)) \sin(\phi - |s|)\,ds.$$ -/
theorem support_second_diff_eq_integral {p : ℝ → ℝ} (hp : ContDiff ℝ 2 p) (u : ℝ) {φ : ℝ}
    (hφ : 0 < φ) :
    p (u - φ) + p (u + φ) - 2 * p u * Real.cos φ =
      ∫ s in (-φ)..φ, (p (u + s) + deriv (deriv p) (u + s)) * Real.sin (φ - |s|) := by
  have hp0 : Continuous p := hp.continuous
  have hp2 : Continuous (deriv (deriv p)) := (hp.deriv' (n := 1)).continuous_deriv (le_refl 1)
  have hcont_full : Continuous fun s : ℝ ↦
      (p (u + s) + deriv (deriv p) (u + s)) * Real.sin (φ - |s|) :=
    ((hp0.comp (continuous_const.add continuous_id)).add
      (hp2.comp (continuous_const.add continuous_id))).mul
      (Real.continuous_sin.comp (continuous_const.sub continuous_abs))
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont_full.intervalIntegrable (-φ) 0) (hcont_full.intervalIntegrable 0 φ)]
  have hleft :
      (∫ s in (-φ)..(0 : ℝ), (p (u + s) + deriv (deriv p) (u + s)) * Real.sin (φ - |s|)) =
        ∫ s in (-φ)..(0 : ℝ), (p (u + s) + deriv (deriv p) (u + s)) * Real.sin (φ + s) := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le (by linarith)] at hs
    rw [abs_of_nonpos hs.2, sub_neg_eq_add]
  have hright :
      (∫ s in (0 : ℝ)..φ, (p (u + s) + deriv (deriv p) (u + s)) * Real.sin (φ - |s|)) =
        ∫ s in (0 : ℝ)..φ, (p (u + s) + deriv (deriv p) (u + s)) * Real.sin (φ - s) := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le hφ.le] at hs
    rw [abs_of_nonneg hs.1]
  rw [hleft, hright, integral_support_left hp u φ, integral_support_right hp u φ φ]
  simp only [sub_self, Real.sin_zero, mul_zero, Real.cos_zero, mul_one, zero_add]
  ring

/-- Boundary derivative sign: if `0 < u₁`, `p` is differentiable at `u₁`, `p u₁ = 0`, and
`0 < p u` on `(0, u₁)`, then `deriv p u₁ ≤ 0`. -/
private lemma deriv_nonpos_of_pos_on_Ioo {p : ℝ → ℝ} {u₁ : ℝ} (hu₁ : 0 < u₁)
    (hdiff : DifferentiableAt ℝ p u₁) (hp_u₁ : p u₁ = 0)
    (hp_pos : ∀ u ∈ Set.Ioo 0 u₁, 0 < p u) :
    deriv p u₁ ≤ 0 := by
  have htend := hdiff.hasDerivAt.tendsto_slope_zero_left
  have hev : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Iio 0), t⁻¹ * (p (u₁ + t) - p u₁) ≤ 0 := by
    have h1 : Set.Iio (0 : ℝ) ∈ nhdsWithin 0 (Set.Iio 0) := self_mem_nhdsWithin
    have h2 : Set.Ioo (-u₁) 0 ∈ nhdsWithin 0 (Set.Iio 0) :=
      Ioo_mem_nhdsLT (neg_lt_zero.mpr hu₁)
    filter_upwards [Filter.inter_mem h1 h2] with t ⟨ht0, htu₁, _⟩
    have hmem : u₁ + t ∈ Set.Ioo 0 u₁ := ⟨by linarith, by linarith⟩
    rw [hp_u₁, sub_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr ht0.le) (hp_pos (u₁ + t) hmem).le
  exact le_of_tendsto htend (hev.mono fun t ht ↦ by simpa [smul_eq_mul] using ht)

/-- Boundary necessity for the support-function ODE (Section 1.2, eq. (6)): if `0 < u₁`,
`ContDiff ℝ 2 p`, `p 0 = 0`, `p u₁ = 0`, `p u > 0` on `(0, u₁)`, and `p u + p'' u > 0` on
`(0, u₁)`, then `Real.pi < u₁`. -/
theorem pi_lt_of_support_ode_pos {p : ℝ → ℝ} {u₁ : ℝ} (hu₁ : 0 < u₁) (hp : ContDiff ℝ 2 p)
    (hp0 : p 0 = 0) (hp_u₁ : p u₁ = 0) (hp_pos : ∀ u ∈ Set.Ioo 0 u₁, 0 < p u)
    (hode : ∀ u ∈ Set.Ioo 0 u₁, 0 < p u + deriv (deriv p) u) :
    Real.pi < u₁ := by
  by_contra hle
  replace hle : u₁ ≤ Real.pi := not_lt.mp hle
  have hp1 : Differentiable ℝ p := hp.differentiable (by decide)
  have hp2 : Differentiable ℝ (deriv p) := hp.differentiable_deriv_two
  have hp_cont : Continuous p := hp.continuous
  have hp2_cont : Continuous (deriv (deriv p)) := (hp.deriv' (n := 1)).continuous_deriv (le_refl 1)
  have hderiv_G : ∀ u : ℝ,
      HasDerivAt (fun t ↦ deriv p t * Real.sin t - p t * Real.cos t)
        ((p u + deriv (deriv p) u) * Real.sin u) u := by
    intro u
    convert (((hp2 u).hasDerivAt.mul (Real.hasDerivAt_sin u)).sub
      ((hp1 u).hasDerivAt.mul (Real.hasDerivAt_cos u))) using 1
    ring
  have hcont_G' : Continuous fun u : ℝ ↦ (p u + deriv (deriv p) u) * Real.sin u :=
    (hp_cont.add hp2_cont).mul Real.continuous_sin
  have hint_eq :
      (∫ u in (0 : ℝ)..u₁, (p u + deriv (deriv p) u) * Real.sin u) =
        deriv p u₁ * Real.sin u₁ := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hderiv_G u)
      (hcont_G'.intervalIntegrable 0 u₁)]
    simp [hp0, hp_u₁]
  have hint_pos : 0 < ∫ u in (0 : ℝ)..u₁, (p u + deriv (deriv p) u) * Real.sin u := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on
      (hcont_G'.intervalIntegrable 0 u₁) (fun u hu ↦ ?_) hu₁
    exact mul_pos (hode u hu)
      (Real.sin_pos_of_pos_of_lt_pi hu.1 (lt_of_lt_of_le hu.2 hle))
  rw [hint_eq] at hint_pos
  have hsin_nonneg : 0 ≤ Real.sin u₁ := Real.sin_nonneg_of_nonneg_of_le_pi hu₁.le hle
  have hdp_nonpos : deriv p u₁ ≤ 0 := deriv_nonpos_of_pos_on_Ioo hu₁ (hp1 u₁) hp_u₁ hp_pos
  linarith [mul_nonpos_of_nonpos_of_nonneg hdp_nonpos hsin_nonneg]

/-- Support-function solution theorem (Section 1.2, eq. (6), Fig. 6): any $C^2$ function `p`
vanishing at `0` and `u₁` with `p u > 0` and `p u + p'' u > 0` on `(0, u₁)` generates a solution
`a k = p ((k + 1) * φ)` to Hurwitz's inequality system for every `0 < φ < Real.pi / 2` and `n : ℕ`
satisfying `(n + 1 : ℝ) * φ < u₁ ≤ (n + 2 : ℝ) * φ`. -/
theorem hurwitzSystemSolution_of_support_ode {p : ℝ → ℝ} {u₁ : ℝ} (hu₁ : 0 < u₁)
    (hp : ContDiff ℝ 2 p) (hp0 : p 0 = 0) (hp_u₁ : p u₁ = 0)
    (hp_pos : ∀ u ∈ Set.Ioo 0 u₁, 0 < p u)
    (hode : ∀ u ∈ Set.Ioo 0 u₁, 0 < p u + deriv (deriv p) u)
    {φ : ℝ} (hφ0 : 0 < φ) (hφ2 : φ < Real.pi / 2) {n : ℕ}
    (hn1 : (n + 1 : ℝ) * φ < u₁) (hn2 : u₁ ≤ (n + 2 : ℝ) * φ) :
    HurwitzSystemSolution φ (fun k ↦ p ((k + 1 : ℝ) * φ)) n := by
  have hφ_pi : φ < Real.pi := by linarith [Real.pi_pos]
  have hp_cont : Continuous p := hp.continuous
  have hp2_cont : Continuous (deriv (deriv p)) := (hp.deriv' (n := 1)).continuous_deriv (le_refl 1)
  refine ⟨?_, ?_⟩
  · intro k hk
    refine hp_pos ((k + 1 : ℝ) * φ) ⟨mul_pos (by positivity) hφ0, ?_⟩
    have hle : (k + 1 : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast Nat.succ_le_succ hk
    nlinarith
  · intro k hk
    by_cases hkn : k < n
    · let u : ℝ := (k + 1 : ℝ) * φ
      have hdiff_eq : hurwitzDiffSeq φ (fun j ↦ p ((j + 1 : ℝ) * φ)) n k =
          p (u - φ) + p (u + φ) - 2 * p u * Real.cos φ := by
        rcases eq_or_ne k 0 with rfl | hk0
        · have hn_pos : 1 ≤ n := by omega
          rw [hurwitzDiffSeq_zero_of_pos φ _ hn_pos]
          have hu0 : u - φ = 0 := by dsimp only [u]; ring
          have hu1 : u + φ = ((1 : ℕ) + 1 : ℝ) * φ := by dsimp only [u]; norm_num; ring
          rw [hu0, hu1, hp0]
          ring
        · rw [hurwitzDiffSeq_interior φ _ (Nat.pos_of_ne_zero hk0) hkn]
          have hum : u - φ = ((k - 1 : ℕ) + 1 : ℝ) * φ := by
            have hk1 : k - 1 + 1 = k := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hk0)
            have hk1' : ((k - 1 : ℕ) + 1 : ℝ) = (k : ℝ) := by exact_mod_cast hk1
            rw [hk1']; dsimp only [u]; ring
          have hup : u + φ = ((k + 1 : ℕ) + 1 : ℝ) * φ := by
            dsimp only [u]; push_cast; ring
          rw [hum, hup]
      rw [hdiff_eq, support_second_diff_eq_integral hp u hφ0]
      have hcont : Continuous fun s : ℝ ↦
          (p (u + s) + deriv (deriv p) (u + s)) * Real.sin (φ - |s|) :=
        ((hp_cont.comp (continuous_const.add continuous_id)).add
          (hp2_cont.comp (continuous_const.add continuous_id))).mul
          (Real.continuous_sin.comp (continuous_const.sub continuous_abs))
      refine intervalIntegral.intervalIntegral_pos_of_pos_on
        (hcont.intervalIntegrable (-φ) φ) (fun s hs ↦ ?_) (by linarith)
      have hus_pos : 0 < u + s := by
        dsimp only [u]
        have : 0 ≤ (k : ℝ) * φ := mul_nonneg (Nat.cast_nonneg k) hφ0.le
        linarith [hs.1]
      have hus_lt : u + s < u₁ := by
        dsimp only [u]
        have hle : (k + 2 : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast (show k + 2 ≤ n + 1 by omega)
        nlinarith [hs.2]
      have hsin_pos : 0 < Real.sin (φ - |s|) := by
        refine Real.sin_pos_of_pos_of_lt_pi ?_ ?_
        · linarith [abs_lt.mpr hs]
        · linarith [abs_nonneg s]
      exact mul_pos (hode (u + s) ⟨hus_pos, hus_lt⟩) hsin_pos
    · have hkeq : k = n := by omega
      subst hkeq
      let u : ℝ := (k + 1 : ℝ) * φ
      let δ : ℝ := u₁ - u
      have hδ_pos : 0 < δ := by dsimp only [δ, u]; linarith
      have hδ_le : δ ≤ φ := by dsimp only [δ, u]; linarith
      have huδ : u + δ = u₁ := by dsimp only [δ]; ring
      have hleft_pos :
          0 < ∫ s in (-φ)..(0 : ℝ), (p (u + s) + deriv (deriv p) (u + s)) * Real.sin (φ + s) := by
        refine intervalIntegral.intervalIntegral_pos_of_pos_on
          ((continuous_support_left hp u φ).intervalIntegrable (-φ) 0)
          (fun s hs ↦ ?_) (by linarith)
        have hus_pos : 0 < u + s := by
          dsimp only [u]
          have : 0 ≤ (k : ℝ) * φ := mul_nonneg (Nat.cast_nonneg k) hφ0.le
          linarith [hs.1]
        have hus_lt : u + s < u₁ := by linarith [hs.2]
        have hsin_pos : 0 < Real.sin (φ + s) :=
          Real.sin_pos_of_pos_of_lt_pi (by linarith [hs.1]) (by linarith [hs.2])
        exact mul_pos (hode (u + s) ⟨hus_pos, hus_lt⟩) hsin_pos
      have hright_pos :
          0 < ∫ s in (0 : ℝ)..δ, (p (u + s) + deriv (deriv p) (u + s)) * Real.sin (φ - s) := by
        refine intervalIntegral.intervalIntegral_pos_of_pos_on
          ((continuous_support_right hp u φ).intervalIntegrable 0 δ)
          (fun s hs ↦ ?_) hδ_pos
        have hus_pos : 0 < u + s := by
          dsimp only [u]
          linarith [hs.1, mul_pos (by positivity : (0 : ℝ) < k + 1) hφ0]
        have hus_lt : u + s < u₁ := by dsimp only [δ] at hs; linarith [hs.2]
        have hsin_pos : 0 < Real.sin (φ - s) :=
          Real.sin_pos_of_pos_of_lt_pi (by linarith [hs.2]) (by linarith [hs.1])
        exact mul_pos (hode (u + s) ⟨hus_pos, hus_lt⟩) hsin_pos
      have hsum_int :
          (∫ s in (-φ)..(0 : ℝ), (p (u + s) + deriv (deriv p) (u + s)) * Real.sin (φ + s)) +
            (∫ s in (0 : ℝ)..δ, (p (u + s) + deriv (deriv p) (u + s)) * Real.sin (φ - s)) =
            (p (u - φ) - 2 * p u * Real.cos φ) + deriv p u₁ * Real.sin (φ - δ) := by
        rw [integral_support_left hp u φ, integral_support_right hp u φ δ, huδ, hp_u₁]
        ring
      have hbase_eq : hurwitzDiffSeq φ (fun j ↦ p ((j + 1 : ℝ) * φ)) k k =
          p (u - φ) - 2 * p u * Real.cos φ := by
        rcases eq_or_ne k 0 with rfl | hk0
        · rw [hurwitzDiffSeq_zero_zero]
          have hu0 : u - φ = 0 := by dsimp only [u]; ring
          rw [hu0, hp0]
          ring
        · rw [hurwitzDiffSeq_last_of_pos φ _ (Nat.one_le_iff_ne_zero.mpr hk0)]
          have hum : u - φ = ((k - 1 : ℕ) + 1 : ℝ) * φ := by
            have hk1 : k - 1 + 1 = k := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hk0)
            have hk1' : ((k - 1 : ℕ) + 1 : ℝ) = (k : ℝ) := by exact_mod_cast hk1
            rw [hk1']; dsimp only [u]; ring
          rw [hum]
      have hdp_nonpos : deriv p u₁ ≤ 0 :=
        deriv_nonpos_of_pos_on_Ioo hu₁ ((hp.differentiable (by decide)) u₁) hp_u₁ hp_pos
      have hsin_nonneg : 0 ≤ Real.sin (φ - δ) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      rw [hbase_eq]
      linarith [mul_nonpos_of_nonpos_of_nonneg hdp_nonpos hsin_nonneg]

/-- Minimal-$n$ constructive existence via the sine support function `p u = sin (π u / u₁)`. -/
private lemma exists_hurwitzSystemSolution_of_le_pi_lt {φ : ℝ} (hφ0 : 0 < φ)
    (hφ2 : φ < Real.pi / 2) {n : ℕ} (h1 : (n + 1 : ℝ) * φ ≤ Real.pi)
    (h2 : Real.pi < (n + 2 : ℝ) * φ) :
    ∃ a : ℕ → ℝ, HurwitzSystemSolution φ a n := by
  let u₁ : ℝ := (Real.pi + (n + 2 : ℝ) * φ) / 2
  have hpi_lt : Real.pi < u₁ := by dsimp only [u₁]; linarith
  have hu₁_pos : 0 < u₁ := lt_trans Real.pi_pos hpi_lt
  have hn1_lt : (n + 1 : ℝ) * φ < u₁ := by dsimp only [u₁]; linarith
  have hn2_lt : u₁ < (n + 2 : ℝ) * φ := by dsimp only [u₁]; linarith
  let c : ℝ := Real.pi / u₁
  let p : ℝ → ℝ := fun u ↦ Real.sin (c * u)
  have hc_pos : 0 < c := div_pos Real.pi_pos hu₁_pos
  have hc_lt_one : c < 1 := (div_lt_one hu₁_pos).mpr hpi_lt
  have hp_cd : ContDiff ℝ 2 p :=
    Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
  have hp0 : p 0 = 0 := by simp [p]
  have hp_u₁ : p u₁ = 0 := by
    dsimp only [p, c]
    rw [div_mul_cancel₀ _ hu₁_pos.ne', Real.sin_pi]
  have hp_pos : ∀ u ∈ Set.Ioo 0 u₁, 0 < p u := by
    intro u hu
    refine Real.sin_pos_of_pos_of_lt_pi (mul_pos hc_pos hu.1) ?_
    calc
      c * u < c * u₁ := mul_lt_mul_of_pos_left hu.2 hc_pos
      _ = Real.pi := div_mul_cancel₀ _ hu₁_pos.ne'
  have hode : ∀ u ∈ Set.Ioo 0 u₁, 0 < p u + deriv (deriv p) u := by
    intro u hu
    have hderiv1 : deriv p = fun x ↦ c * Real.cos (c * x) := by
      ext x
      have hd : HasDerivAt p (Real.cos (c * x) * (c * 1)) x :=
        (Real.hasDerivAt_sin (c * x)).comp x ((hasDerivAt_id x).const_mul c)
      simpa [mul_comm] using hd.deriv
    have hderiv2 : deriv (deriv p) u = -c ^ 2 * Real.sin (c * u) := by
      rw [hderiv1]
      have hd : HasDerivAt (fun x ↦ c * Real.cos (c * x)) (c * (-Real.sin (c * u) * (c * 1))) u :=
        ((Real.hasDerivAt_cos (c * u)).comp u ((hasDerivAt_id u).const_mul c)).const_mul c
      convert hd.deriv using 1
      ring
    rw [hderiv2]
    have hfac : p u + -c ^ 2 * Real.sin (c * u) = (1 - c ^ 2) * p u := by
      dsimp only [p]; ring
    rw [hfac]
    have hc2 : 0 < 1 - c ^ 2 := by nlinarith
    exact mul_pos hc2 (hp_pos u hu)
  exact ⟨fun k ↦ p ((k + 1 : ℝ) * φ),
    hurwitzSystemSolution_of_support_ode hu₁_pos hp_cd hp0 hp_u₁ hp_pos hode
      hφ0 hφ2 hn1_lt hn2_lt.le⟩

/-- Constructive existence of a Hurwitz system solution (Section 1.2): for every `0 < φ < π / 2`
and every `n : ℕ` with `Real.pi < (n + 2 : ℝ) * φ`, there exists `a : ℕ → ℝ` satisfying
`HurwitzSystemSolution φ a n`. -/
theorem exists_hurwitzSystemSolution_of_pi_lt {φ : ℝ} (hφ0 : 0 < φ) (hφ2 : φ < Real.pi / 2)
    (n : ℕ) (hn : Real.pi < (n + 2 : ℝ) * φ) :
    ∃ a : ℕ → ℝ, HurwitzSystemSolution φ a n := by
  induction n with
  | zero =>
    refine exists_hurwitzSystemSolution_of_le_pi_lt hφ0 hφ2 ?_ hn
    simp only [Nat.cast_zero, zero_add, one_mul]
    linarith [Real.pi_pos]
  | succ m ih =>
    by_cases hm : ((m + 1 : ℕ) + 1 : ℝ) * φ ≤ Real.pi
    · exact exists_hurwitzSystemSolution_of_le_pi_lt hφ0 hφ2 hm hn
    · push Not at hm
      have hm' : Real.pi < (m + 2 : ℝ) * φ := by
        convert hm using 2; push_cast; ring
      obtain ⟨a, hsol⟩ := ih hm'
      exact ⟨_, hsol.succ hφ0 hφ2⟩

/-- Non-vacuity witness for `HurwitzSystemSolution`: for `φ = π / 3` and `n = 2`, a solution
exists since `(2 + 2) * (π / 3) = 4π / 3 > π`. -/
theorem exists_hurwitzSystemSolution_pi_div_three :
    ∃ a : ℕ → ℝ, HurwitzSystemSolution (Real.pi / 3) a 2 :=
  exists_hurwitzSystemSolution_of_pi_lt
    (by positivity [Real.pi_pos]) (by linarith [Real.pi_pos]) 2 (by linarith [Real.pi_pos])

end SupportFunctionODE

end Papers.arxiv_2401_11693
