module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James H. Davenport, "Towards Verified
   Polynomial Factorisation", arXiv:2409.09533, https://arxiv.org/abs/2409.09533. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Mignotte's L² Norm Lemma and Factor Coefficient Bounds

This module formalizes Section 5 ("Bounds") of James H. Davenport,
*"Towards Verified Polynomial Factorisation"* (`arXiv:2409.09533`, `main.tex:194-253`), together
with Mignotte's 1974 derivation of Landau's inequality and factor coefficient bounds directly from
Mignotte Lemma 1a.

## Main definitions

* `Papers.arxiv_2409_09533.polyL2NormSq` — the squared `L²` norm `∑ k, ‖P.coeff k‖ ^ 2` of a
  complex polynomial `P ∈ ℂ[X]`.
* `Papers.arxiv_2409_09533.polyL2Norm` — the `L²` norm `‖P‖₂ = √(polyL2NormSq P)`.
* `Papers.arxiv_2409_09533.rootMahlerMeasure` — the root-product Mahler measure
  `‖lc(P)‖ · ∏_{r ∈ P.roots} max(1, ‖r‖)`.
* `Papers.arxiv_2409_09533.coeffPrev` — the shifted coefficient `a_{k-1}` with `a_{-1} = 0`.
* `Papers.arxiv_2409_09533.summandL1a`, `Papers.arxiv_2409_09533.summandL1b` — the index-`k`
  summands in equations `(L1a)` and `(L1b)` (`main.tex:224-236`).

## Main results

* `Papers.arxiv_2409_09533.polyL2NormSq_X_add_C_mul_eq_L1a` and
  `Papers.arxiv_2409_09533.norm_sq_mul_polyL2NormSq_X_add_inv_conj_mul_eq_L1b` — exact
  expansions `(L1a)` and `(L1b)` (`main.tex:224-236`).
* `Papers.arxiv_2409_09533.summandL1a_ne_summandL1b_example` — witness that the individual
  index-`k` summands of `(L1a)` and `(L1b)` differ in general (`main.tex:237`).
* `Papers.arxiv_2409_09533.polyL2NormSq_X_add_C_mul_eq_L1a_bis` and
  `Papers.arxiv_2409_09533.norm_sq_mul_polyL2NormSq_X_add_inv_conj_mul_eq_L1b_bis` — re-grouped
  expansions `(L1a-bis)` and `(L1b-bis)` (`main.tex:238-250`).
* `Papers.arxiv_2409_09533.mignotte_lemma_1a` — Mignotte's Lemma 1a (`main.tex:204-210`):
  `‖(X + α) P‖₂ = ‖α‖ · ‖(X + ᾱ⁻¹) P‖₂` for `α ≠ 0`.
* `Papers.arxiv_2409_09533.landau_inequality` — Landau's inequality `M(P) ≤ ‖P‖₂` for every
  complex polynomial `P ∈ ℂ[X]`, proved directly by root-flipping via `mignotte_lemma_1a`.
* `Papers.arxiv_2409_09533.mignotte_factor_coeff_bound`,
  `Papers.arxiv_2409_09533.mignotte_factor_coeff_bound_uniform`, and
  `Papers.arxiv_2409_09533.two_mul_abs_coeff_lt_of_mignotte` — unconditional Mignotte
  coefficient bounds for integer polynomial factors `g ∣ f`, supplying assertion P.3
  (`main.tex:134,195`). -/

public section

namespace Papers.arxiv_2409_09533

open Polynomial

/-- Squared `L²` norm of a complex polynomial `P ∈ ℂ[X]`, defined as `∑ k ∈ P.support, ‖a_k‖ ^ 2`.
-/
noncomputable def polyL2NormSq (P : ℂ[X]) : ℝ :=
  ∑ k ∈ P.support, ‖P.coeff k‖ ^ 2

/-- The `L²` norm `‖P‖₂ = √(∑ k, ‖a_k‖ ^ 2)` of a complex polynomial `P ∈ ℂ[X]` (`main.tex:203`).
-/
noncomputable def polyL2Norm (P : ℂ[X]) : ℝ :=
  Real.sqrt (polyL2NormSq P)

/-- The squared `L²` norm of a complex polynomial is nonnegative. -/
theorem polyL2NormSq_nonneg (P : ℂ[X]) : 0 ≤ polyL2NormSq P :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- The `L²` norm of a complex polynomial is nonnegative. -/
theorem polyL2Norm_nonneg (P : ℂ[X]) : 0 ≤ polyL2Norm P :=
  Real.sqrt_nonneg _

/-- The square of the `L²` norm equals `polyL2NormSq`. -/
@[simp]
theorem polyL2Norm_sq (P : ℂ[X]) : polyL2Norm P ^ 2 = polyL2NormSq P :=
  Real.sq_sqrt (polyL2NormSq_nonneg P)

/-- The squared `L²` norm of the zero polynomial is `0`. -/
@[simp]
theorem polyL2NormSq_zero : polyL2NormSq 0 = 0 := by
  simp [polyL2NormSq]

/-- The `L²` norm of the zero polynomial is `0`. -/
@[simp]
theorem polyL2Norm_zero : polyL2Norm 0 = 0 := by
  simp [polyL2Norm]

/-- `polyL2NormSq P` expressed as a sum over `Finset.range (m + 1)` for any `m ≥ P.natDegree`. -/
theorem polyL2NormSq_eq_sum_range (P : ℂ[X]) {m : ℕ} (hm : P.natDegree ≤ m) :
    polyL2NormSq P = ∑ k ∈ Finset.range (m + 1), ‖P.coeff k‖ ^ 2 := by
  rw [polyL2NormSq]
  refine Finset.sum_subset (fun k hk ↦ Finset.mem_range.mpr ?_) ?_
  · exact Nat.lt_succ_of_le ((le_natDegree_of_mem_supp k hk).trans hm)
  · intro k _ hk
    simp only [mem_support_iff, not_not] at hk
    simp [hk]

/-- The leading coefficient norm is bounded by the `L²` norm: `‖P.leadingCoeff‖ ≤ ‖P‖₂`. -/
theorem norm_leadingCoeff_le_polyL2Norm (P : ℂ[X]) :
    ‖P.leadingCoeff‖ ≤ polyL2Norm P := by
  by_cases hP : P = 0
  · simp [hP]
  · have hmem : P.natDegree ∈ P.support := by
      rw [Polynomial.mem_support_iff, Polynomial.coeff_natDegree]
      exact Polynomial.leadingCoeff_ne_zero.mpr hP
    have hsq : ‖P.leadingCoeff‖ ^ 2 ≤ polyL2NormSq P := by
      rw [polyL2NormSq, ← Polynomial.coeff_natDegree]
      exact Finset.single_le_sum (f := fun k ↦ ‖P.coeff k‖ ^ 2) (fun _ _ ↦ sq_nonneg _) hmem
    calc ‖P.leadingCoeff‖ = Real.sqrt (‖P.leadingCoeff‖ ^ 2) :=
          (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (polyL2NormSq P) := Real.sqrt_le_sqrt hsq

/-- Shifted coefficient `a_{k-1}` of `P`, with the convention `a_{-1} = 0` (`main.tex:218`). -/
def coeffPrev (P : ℂ[X]) : ℕ → ℂ
  | 0 => 0
  | k + 1 => P.coeff k

/-- `coeffPrev P 0 = 0`. -/
@[simp]
theorem coeffPrev_zero (P : ℂ[X]) : coeffPrev P 0 = 0 := by
  simp [coeffPrev]

/-- `coeffPrev P (k + 1) = P.coeff k`. -/
@[simp]
theorem coeffPrev_succ (P : ℂ[X]) (k : ℕ) : coeffPrev P (k + 1) = P.coeff k := by
  simp [coeffPrev]

/-- Coefficient formula `((X + α) P)_k = a_{k-1} + α a_k` (`main.tex:215-216`). -/
theorem coeff_X_add_C_mul (P : ℂ[X]) (α : ℂ) (k : ℕ) :
    ((X + C α) * P).coeff k = coeffPrev P k + α * P.coeff k := by
  rw [add_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul]
  cases k with
  | zero => simp
  | succ k => simp [Polynomial.coeff_X_mul]

/-- The sum of `‖a_{k-1}‖ ^ 2` for `0 ≤ k ≤ m + 1` equals `polyL2NormSq P` when `deg P ≤ m`. -/
theorem sum_norm_sq_coeffPrev (P : ℂ[X]) {m : ℕ} (hm : P.natDegree ≤ m) :
    ∑ k ∈ Finset.range (m + 2), ‖coeffPrev P k‖ ^ 2 = polyL2NormSq P := by
  rw [Finset.sum_range_succ']
  simp only [coeffPrev_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    add_zero, coeffPrev_succ]
  exact (polyL2NormSq_eq_sum_range P hm).symm

/-- The sum of `‖a_k‖ ^ 2` for `0 ≤ k ≤ m + 1` equals `polyL2NormSq P` when `deg P ≤ m`. -/
theorem sum_norm_sq_coeff_succ (P : ℂ[X]) {m : ℕ} (hm : P.natDegree ≤ m) :
    ∑ k ∈ Finset.range (m + 2), ‖P.coeff k‖ ^ 2 = polyL2NormSq P := by
  rw [Finset.sum_range_succ, ← polyL2NormSq_eq_sum_range P hm]
  have hzero : P.coeff (m + 1) = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le hm)
  simp [hzero]

/-- The index-`k` summand in equation `(L1a)` (`main.tex:224-227`):
`|a_{k-1}|^2 + α a_k conj(a_{k-1}) + conj(α) a_{k-1} conj(a_k) + |α^2| |a_k|^2`. -/
noncomputable def summandL1a (P : ℂ[X]) (α : ℂ) (k : ℕ) : ℂ :=
  ((‖coeffPrev P k‖ ^ 2 : ℝ) : ℂ) +
    α * P.coeff k * starRingEnd ℂ (coeffPrev P k) +
    starRingEnd ℂ α * coeffPrev P k * starRingEnd ℂ (P.coeff k) +
    ((‖α ^ 2‖ * ‖P.coeff k‖ ^ 2 : ℝ) : ℂ)

/-- The index-`k` summand in equation `(L1b)` (`main.tex:233-236`):
`|α^2| |a_{k-1}|^2 + α a_k conj(a_{k-1}) + conj(α) a_{k-1} conj(a_k) + |a_k|^2`. -/
noncomputable def summandL1b (P : ℂ[X]) (α : ℂ) (k : ℕ) : ℂ :=
  ((‖α ^ 2‖ * ‖coeffPrev P k‖ ^ 2 : ℝ) : ℂ) +
    α * P.coeff k * starRingEnd ℂ (coeffPrev P k) +
    starRingEnd ℂ α * coeffPrev P k * starRingEnd ℂ (P.coeff k) +
    ((‖P.coeff k‖ ^ 2 : ℝ) : ℂ)

private lemma complex_norm_sq_add_mul (u v α : ℂ) :
    ((‖u + α * v‖ ^ 2 : ℝ) : ℂ) =
      ((‖u‖ ^ 2 : ℝ) : ℂ) + α * v * starRingEnd ℂ u +
        starRingEnd ℂ α * u * starRingEnd ℂ v + ((‖α ^ 2‖ * ‖v‖ ^ 2 : ℝ) : ℂ) := by
  have hmul : ∀ z : ℂ, z * starRingEnd ℂ z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z ↦ by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have h1 := hmul (u + α * v)
  have hu := hmul u
  have hv := hmul v
  have hα := hmul α
  rw [← h1, map_add, map_mul, Complex.norm_pow, Complex.ofReal_mul, ← hu, ← hv, ← hα]
  ring

private lemma complex_norm_sq_mul_add_inv_conj (u v α : ℂ) (hα : α ≠ 0) :
    ((‖α‖ ^ 2 * ‖u + (starRingEnd ℂ α)⁻¹ * v‖ ^ 2 : ℝ) : ℂ) =
      ((‖α ^ 2‖ * ‖u‖ ^ 2 : ℝ) : ℂ) + α * v * starRingEnd ℂ u +
        starRingEnd ℂ α * u * starRingEnd ℂ v + ((‖v‖ ^ 2 : ℝ) : ℂ) := by
  have hαc : starRingEnd ℂ α ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hα
  have hmul : ∀ z : ℂ, z * starRingEnd ℂ z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z ↦ by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have h1 := hmul (u + (starRingEnd ℂ α)⁻¹ * v)
  have hu := hmul u
  have hv := hmul v
  have hαn := hmul α
  rw [Complex.ofReal_mul, Complex.norm_pow, Complex.ofReal_mul, ← h1, ← hu, ← hv, ← hαn]
  simp only [map_add, map_mul, map_inv₀, Complex.conj_conj]
  field_simp [hα, hαc]
  ring

private lemma natDegree_X_add_C_mul_le (P : ℂ[X]) (α : ℂ) {m : ℕ} (hm : P.natDegree ≤ m) :
    ((X + C α) * P).natDegree ≤ m + 1 := by
  by_cases hP : P = 0
  · simp [hP]
  · calc ((X + C α) * P).natDegree
        ≤ (X + C α).natDegree + P.natDegree := Polynomial.natDegree_mul_le
      _ = 1 + P.natDegree := by rw [Polynomial.natDegree_X_add_C]
      _ ≤ m + 1 := by omega

/-- Equation `(L1a)` (`main.tex:224-227`): expanding `‖(X + α) P‖₂²` yields the sum of
`summandL1a P α k` over `0 ≤ k ≤ m + 1` for any `m ≥ P.natDegree`. -/
theorem polyL2NormSq_X_add_C_mul_eq_L1a (P : ℂ[X]) (α : ℂ) {m : ℕ} (hm : P.natDegree ≤ m) :
    ((polyL2NormSq ((X + C α) * P) : ℝ) : ℂ) =
      ∑ k ∈ Finset.range (m + 2), summandL1a P α k := by
  rw [polyL2NormSq_eq_sum_range _ (natDegree_X_add_C_mul_le P α hm), Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [coeff_X_add_C_mul, summandL1a, complex_norm_sq_add_mul]

/-- Equation `(L1b)` (`main.tex:233-236`): expanding `|α|² ‖(X + ᾱ⁻¹) P‖₂²` directly yields the
sum of `summandL1b P α k` over `0 ≤ k ≤ m + 1` for any `m ≥ P.natDegree` and `α ≠ 0`. -/
theorem norm_sq_mul_polyL2NormSq_X_add_inv_conj_mul_eq_L1b (P : ℂ[X]) {α : ℂ} (hα : α ≠ 0)
    {m : ℕ} (hm : P.natDegree ≤ m) :
    ((‖α‖ ^ 2 * polyL2NormSq ((X + C (starRingEnd ℂ α)⁻¹) * P) : ℝ) : ℂ) =
      ∑ k ∈ Finset.range (m + 2), summandL1b P α k := by
  rw [polyL2NormSq_eq_sum_range _ (natDegree_X_add_C_mul_le P _ hm), Finset.mul_sum,
    Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [coeff_X_add_C_mul, summandL1b, complex_norm_sq_mul_add_inv_conj _ _ α hα]

/-- Concrete witness for the remark at `main.tex:237`: for `P = 1`, `α = 2`, and `k = 0`, the
index-`k` summands in `(L1a)` and `(L1b)` genuinely differ (`4 ≠ 1`). -/
theorem summandL1a_ne_summandL1b_example :
    summandL1a (1 : ℂ[X]) (2 : ℂ) 0 ≠ summandL1b (1 : ℂ[X]) (2 : ℂ) 0 := by
  simp only [summandL1a, summandL1b, coeffPrev_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, Complex.ofReal_zero, map_zero, mul_zero, add_zero, zero_add,
    Polynomial.coeff_one, ↓reduceIte, mul_one]
  norm_num

/-- Equation `(L1a-bis)` (`main.tex:243-245`): re-grouping the sum `(L1a)` gives
`‖P‖₂² + ∑_{k=0}^{m+1} (α a_k conj(a_{k-1}) + conj(α) a_{k-1} conj(a_k)) + |α²| ‖P‖₂²`. -/
theorem polyL2NormSq_X_add_C_mul_eq_L1a_bis (P : ℂ[X]) (α : ℂ) {m : ℕ} (hm : P.natDegree ≤ m) :
    ((polyL2NormSq ((X + C α) * P) : ℝ) : ℂ) =
      ((polyL2NormSq P : ℝ) : ℂ) +
        ∑ k ∈ Finset.range (m + 2),
          (α * P.coeff k * starRingEnd ℂ (coeffPrev P k) +
            starRingEnd ℂ α * coeffPrev P k * starRingEnd ℂ (P.coeff k)) +
        ((‖α ^ 2‖ * polyL2NormSq P : ℝ) : ℂ) := by
  rw [polyL2NormSq_X_add_C_mul_eq_L1a P α hm]
  have hsplit :
      ∑ k ∈ Finset.range (m + 2), summandL1a P α k =
        (∑ k ∈ Finset.range (m + 2), ((‖coeffPrev P k‖ ^ 2 : ℝ) : ℂ)) +
        (∑ k ∈ Finset.range (m + 2),
          (α * P.coeff k * starRingEnd ℂ (coeffPrev P k) +
            starRingEnd ℂ α * coeffPrev P k * starRingEnd ℂ (P.coeff k))) +
        (∑ k ∈ Finset.range (m + 2), ((‖α ^ 2‖ * ‖P.coeff k‖ ^ 2 : ℝ) : ℂ)) := by
    simp only [summandL1a, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsplit, ← Complex.ofReal_sum, sum_norm_sq_coeffPrev P hm, ← Complex.ofReal_sum,
    ← Finset.mul_sum, sum_norm_sq_coeff_succ P hm]

/-- Equation `(L1b-bis)` (`main.tex:247-249`): re-grouping the sum `(L1b)` gives
`|α²| ‖P‖₂² + ∑_{k=0}^{m+1} (α a_k conj(a_{k-1}) + conj(α) a_{k-1} conj(a_k)) + ‖P‖₂²`. -/
theorem norm_sq_mul_polyL2NormSq_X_add_inv_conj_mul_eq_L1b_bis (P : ℂ[X]) {α : ℂ} (hα : α ≠ 0)
    {m : ℕ} (hm : P.natDegree ≤ m) :
    ((‖α‖ ^ 2 * polyL2NormSq ((X + C (starRingEnd ℂ α)⁻¹) * P) : ℝ) : ℂ) =
      ((‖α ^ 2‖ * polyL2NormSq P : ℝ) : ℂ) +
        ∑ k ∈ Finset.range (m + 2),
          (α * P.coeff k * starRingEnd ℂ (coeffPrev P k) +
            starRingEnd ℂ α * coeffPrev P k * starRingEnd ℂ (P.coeff k)) +
        ((polyL2NormSq P : ℝ) : ℂ) := by
  rw [norm_sq_mul_polyL2NormSq_X_add_inv_conj_mul_eq_L1b P hα hm]
  have hsplit :
      ∑ k ∈ Finset.range (m + 2), summandL1b P α k =
        (∑ k ∈ Finset.range (m + 2), ((‖α ^ 2‖ * ‖coeffPrev P k‖ ^ 2 : ℝ) : ℂ)) +
        (∑ k ∈ Finset.range (m + 2),
          (α * P.coeff k * starRingEnd ℂ (coeffPrev P k) +
            starRingEnd ℂ α * coeffPrev P k * starRingEnd ℂ (P.coeff k))) +
        (∑ k ∈ Finset.range (m + 2), ((‖P.coeff k‖ ^ 2 : ℝ) : ℂ)) := by
    simp only [summandL1b, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsplit, ← Complex.ofReal_sum, ← Finset.mul_sum, sum_norm_sq_coeffPrev P hm,
    ← Complex.ofReal_sum, sum_norm_sq_coeff_succ P hm]

/-- Squared form of Mignotte's Lemma 1a (`main.tex:204-250`):
`‖(X + α) P‖₂² = ‖α‖² · ‖(X + ᾱ⁻¹) P‖₂²` for all `P ∈ ℂ[X]` and `α ≠ 0`. -/
theorem polyL2NormSq_X_add_C_mul_eq (P : ℂ[X]) {α : ℂ} (hα : α ≠ 0) :
    polyL2NormSq ((X + C α) * P) =
      ‖α‖ ^ 2 * polyL2NormSq ((X + C (starRingEnd ℂ α)⁻¹) * P) := by
  apply Complex.ofReal_injective
  rw [polyL2NormSq_X_add_C_mul_eq_L1a_bis P α le_rfl,
    norm_sq_mul_polyL2NormSq_X_add_inv_conj_mul_eq_L1b_bis P hα le_rfl]
  ring

/-- **Mignotte's Lemma 1a** (`main.tex:204-210`, Lemma in Section 5.1):
for any complex polynomial `P ∈ ℂ[X]` and any nonzero `α ∈ ℂ`,
`‖(X + α) P(X)‖₂ = |α| · ‖(X + ᾱ⁻¹) P(X)‖₂`. -/
theorem mignotte_lemma_1a (P : ℂ[X]) {α : ℂ} (hα : α ≠ 0) :
    polyL2Norm ((X + C α) * P) = ‖α‖ * polyL2Norm ((X + C (starRingEnd ℂ α)⁻¹) * P) := by
  rw [polyL2Norm, polyL2Norm, polyL2NormSq_X_add_C_mul_eq P hα,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg α)]

/-! ### Mignotte's Derivation of Landau's Inequality & Factor Coefficient Bounds -/

/-- The root-product Mahler measure `M(P) = ‖lc(P)‖ · ∏_{r ∈ P.roots} max(1, ‖r‖)` of a complex
polynomial `P ∈ ℂ[X]`. -/
noncomputable def rootMahlerMeasure (P : ℂ[X]) : ℝ :=
  ‖P.leadingCoeff‖ * (P.roots.map fun r ↦ max 1 ‖r‖).prod

/-- `rootMahlerMeasure P` is nonnegative. -/
theorem rootMahlerMeasure_nonneg (P : ℂ[X]) : 0 ≤ rootMahlerMeasure P := by
  refine mul_nonneg (norm_nonneg _) ?_
  exact Multiset.prod_nonneg fun x hx ↦ by
    obtain ⟨r, _, rfl⟩ := Multiset.mem_map.mp hx
    exact le_trans zero_le_one (le_max_left 1 ‖r‖)

/-- The product `∏_{r ∈ P.roots} max(1, ‖r‖)` is at least `1`. -/
theorem one_le_prod_max_one_norm_roots (P : ℂ[X]) :
    1 ≤ (P.roots.map fun r ↦ max 1 ‖r‖).prod :=
  Multiset.one_le_prod fun x hx ↦ by
    obtain ⟨r, _, rfl⟩ := Multiset.mem_map.mp hx
    exact le_max_left 1 ‖r‖

/-- If `1 ≤ ‖P.leadingCoeff‖`, then `1 ≤ rootMahlerMeasure P`. -/
theorem one_le_rootMahlerMeasure_of_one_le_norm_leadingCoeff {P : ℂ[X]}
    (hlc : 1 ≤ ‖P.leadingCoeff‖) : 1 ≤ rootMahlerMeasure P := by
  rw [rootMahlerMeasure]
  exact one_le_mul_of_one_le_of_one_le hlc (one_le_prod_max_one_norm_roots P)

/-- Multiplicativity of `rootMahlerMeasure` on nonzero complex polynomials. -/
theorem rootMahlerMeasure_mul {P Q : ℂ[X]} (hPQ : P * Q ≠ 0) :
    rootMahlerMeasure (P * Q) = rootMahlerMeasure P * rootMahlerMeasure Q := by
  rw [rootMahlerMeasure, rootMahlerMeasure, rootMahlerMeasure, Polynomial.leadingCoeff_mul,
    Complex.norm_mul, Polynomial.roots_mul hPQ, Multiset.map_add, Multiset.prod_add]
  ring

private lemma exists_poly_same_lc_and_norm_eq (s : Multiset ℂ) :
    ∀ Q : ℂ[X], ∃ R : ℂ[X],
      R.leadingCoeff = (Q * (s.map fun r ↦ X - C r).prod).leadingCoeff ∧
      polyL2Norm (Q * (s.map fun r ↦ X - C r).prod) =
        (s.map fun r ↦ max 1 ‖r‖).prod * polyL2Norm R := by
  induction s using Multiset.induction_on with
  | empty =>
    intro Q
    exact ⟨Q, by simp, by simp⟩
  | cons r s ih =>
    intro Q
    have hprod_cons :
        Q * ((r ::ₘ s).map fun a ↦ X - C a).prod =
          (X + C (-r)) * (Q * (s.map fun a ↦ X - C a).prod) := by
      rw [Multiset.map_cons, Multiset.prod_cons, map_neg, ← sub_eq_add_neg]
      ring
    by_cases hr : ‖r‖ ≤ 1
    · obtain ⟨R, hR_lc, hR_norm⟩ := ih ((X - C r) * Q)
      have heq : (X - C r) * Q * (s.map fun a ↦ X - C a).prod =
          Q * ((r ::ₘ s).map fun a ↦ X - C a).prod := by
        rw [Multiset.map_cons, Multiset.prod_cons]
        ring
      refine ⟨R, heq ▸ hR_lc, ?_⟩
      rw [← heq, Multiset.map_cons, Multiset.prod_cons, max_eq_left hr, one_mul, hR_norm]
    · push Not at hr
      have hr0 : r ≠ 0 := by
        intro h0; rw [h0, norm_zero] at hr; linarith
      have hneg0 : -r ≠ 0 := neg_ne_zero.mpr hr0
      set α : ℂ := (starRingEnd ℂ (-r))⁻¹
      obtain ⟨R, hR_lc, hR_norm⟩ := ih ((X + C α) * Q)
      have hmon_sub : (X - C r : ℂ[X]).Monic := Polynomial.monic_X_sub_C r
      have hmon_add : (X + C α : ℂ[X]).Monic := Polynomial.monic_X_add_C α
      have hlc_eq :
          ((X + C α) * Q * (s.map fun a ↦ X - C a).prod).leadingCoeff =
            (Q * ((r ::ₘ s).map fun a ↦ X - C a).prod).leadingCoeff := by
        rw [Multiset.map_cons, Multiset.prod_cons, mul_left_comm Q,
          Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_mul,
          Polynomial.leadingCoeff_mul, hmon_add.leadingCoeff, hmon_sub.leadingCoeff,
          one_mul, one_mul, Polynomial.leadingCoeff_mul]
      refine ⟨R, hR_lc.trans hlc_eq, ?_⟩
      have hnorm_flip := mignotte_lemma_1a (Q * (s.map fun a ↦ X - C a).prod) hneg0
      rw [hprod_cons, hnorm_flip, norm_neg, Multiset.map_cons, Multiset.prod_cons,
        max_eq_right hr.le]
      have hassoc : (X + C α) * (Q * (s.map fun a ↦ X - C a).prod) =
          (X + C α) * Q * (s.map fun a ↦ X - C a).prod := by ring
      rw [hassoc, hR_norm]
      ring

private lemma continuous_poly_eval (P : ℂ[X]) : Continuous (fun z : ℂ ↦ P.eval z) := by
  have hfun : (fun z : ℂ ↦ P.eval z) =
      fun z ↦ ∑ j ∈ Finset.range (P.natDegree + 1), P.coeff j * z ^ j := by
    ext z
    exact Polynomial.eval_eq_sum_range z
  rw [hfun]
  fun_prop

private lemma complex_poly_exists_global_min (P : ℂ[X]) (hdeg : 1 ≤ P.natDegree) :
    ∃ z₀ : ℂ, ∀ z : ℂ, ‖P.eval z₀‖ ≤ ‖P.eval z‖ := by
  have hP0 : P ≠ 0 := fun h0 ↦ by simp [h0] at hdeg
  set n : ℕ := P.natDegree
  set A : ℝ := ‖P.leadingCoeff‖
  have hA : 0 < A := norm_pos_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hP0)
  set B : ℝ := ∑ j ∈ Finset.range n, ‖P.coeff j‖
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  set R : ℝ := max 1 ((B + ‖P.eval 0‖ + 1) / A)
  have hR1 : 1 ≤ R := le_max_left _ _
  have hR0 : 0 ≤ R := le_trans zero_le_one hR1
  have hRA : B + ‖P.eval 0‖ + 1 ≤ A * R := by
    have hdiv : (B + ‖P.eval 0‖ + 1) / A ≤ R := le_max_right _ _
    have := (div_le_iff₀ hA).mp hdiv
    linarith
  have hlarge : ∀ z : ℂ, R ≤ ‖z‖ → ‖P.eval 0‖ ≤ ‖P.eval z‖ := by
    intro z hz
    have hz1 : 1 ≤ ‖z‖ := le_trans hR1 hz
    have heval : P.eval z =
        P.leadingCoeff * z ^ n + ∑ j ∈ Finset.range n, P.coeff j * z ^ j := by
      rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, Polynomial.coeff_natDegree, add_comm]
    have hsum_le : ‖∑ j ∈ Finset.range n, P.coeff j * z ^ j‖ ≤ B * ‖z‖ ^ (n - 1) := by
      calc ‖∑ j ∈ Finset.range n, P.coeff j * z ^ j‖
          ≤ ∑ j ∈ Finset.range n, ‖P.coeff j * z ^ j‖ := norm_sum_le _ _
        _ ≤ ∑ j ∈ Finset.range n, ‖P.coeff j‖ * ‖z‖ ^ (n - 1) := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            rw [Complex.norm_mul, Complex.norm_pow]
            refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
            exact pow_le_pow_right₀ hz1 (by simp only [Finset.mem_range] at hj; omega)
        _ = B * ‖z‖ ^ (n - 1) := (Finset.sum_mul _ _ _).symm
    have hlead : ‖P.leadingCoeff * z ^ n‖ = A * ‖z‖ * ‖z‖ ^ (n - 1) := by
      rw [Complex.norm_mul, Complex.norm_pow]
      have hn_eq : n = (n - 1) + 1 := by omega
      conv_lhs => rw [hn_eq, pow_succ]
      ring
    have hrev : ‖P.leadingCoeff * z ^ n‖ - ‖∑ j ∈ Finset.range n, P.coeff j * z ^ j‖ ≤
        ‖P.eval z‖ := by
      have htri := norm_add_le (P.eval z) (-(∑ j ∈ Finset.range n, P.coeff j * z ^ j))
      have hsub : P.eval z + -(∑ j ∈ Finset.range n, P.coeff j * z ^ j) =
          P.leadingCoeff * z ^ n := by rw [heval]; ring
      rw [hsub, norm_neg] at htri
      linarith
    have hpow_ge1 : (1 : ℝ) ≤ ‖z‖ ^ (n - 1) := one_le_pow₀ hz1
    have hAz : B + ‖P.eval 0‖ + 1 ≤ A * ‖z‖ := hRA.trans (mul_le_mul_of_nonneg_left hz hA.le)
    nlinarith [norm_nonneg (P.eval 0)]
  set φ : ℝ × ℝ → ℂ := fun p ↦ (p.1 : ℂ) + (p.2 : ℂ) * Complex.I
  set K : Set ℂ := φ '' (Set.Icc (-R) R ×ˢ Set.Icc (-R) R)
  have hφ_cont : Continuous φ :=
    (Complex.continuous_ofReal.comp continuous_fst).add
      ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)
  have hK_compact : IsCompact K := (isCompact_Icc.prod isCompact_Icc).image hφ_cont
  have h0K : (0 : ℂ) ∈ K := by
    refine ⟨(0, 0), ⟨⟨by linarith, hR0⟩, ⟨by linarith, hR0⟩⟩, ?_⟩
    simp [φ]
  obtain ⟨z₀, hz₀K, hz₀min⟩ := hK_compact.exists_isMinOn ⟨0, h0K⟩
    (continuous_norm.comp (continuous_poly_eval P)).continuousOn
  refine ⟨z₀, fun z ↦ ?_⟩
  by_cases hzR : ‖z‖ ≤ R
  · have hzK : z ∈ K := by
      refine ⟨(z.re, z.im), ⟨?_, ?_⟩, Complex.re_add_im z⟩
      · have hre := Complex.abs_re_le_norm z
        exact abs_le.mp (hre.trans hzR)
      · have him := Complex.abs_im_le_norm z
        exact abs_le.mp (him.trans hzR)
    exact hz₀min hzK
  · exact (hz₀min h0K).trans (hlarge z (le_of_not_ge hzR))

private lemma complex_poly_exists_root (P : ℂ[X]) (hdeg : 1 ≤ P.natDegree) :
    ∃ z : ℂ, P.eval z = 0 := by
  classical
  obtain ⟨z₀, hz₀⟩ := complex_poly_exists_global_min P hdeg
  refine ⟨z₀, ?_⟩
  by_contra h0
  set Q : ℂ[X] := C (P.eval z₀)⁻¹ * P.comp (X + C z₀)
  have hQ_eval : ∀ w : ℂ, Q.eval w = (P.eval z₀)⁻¹ * P.eval (w + z₀) := fun w ↦ by
    simp [Q, Polynomial.eval_comp]
  have hQ_ge1 : ∀ w : ℂ, 1 ≤ ‖Q.eval w‖ := fun w ↦ by
    rw [hQ_eval, Complex.norm_mul, norm_inv]
    have hpos : 0 < ‖P.eval z₀‖ := norm_pos_iff.mpr h0
    rw [inv_mul_eq_div, one_le_div hpos]
    exact hz₀ (w + z₀)
  have hQ_coeff0 : Q.coeff 0 = 1 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, hQ_eval, zero_add, inv_mul_cancel₀ h0]
  have hQ_deg : Q.natDegree = P.natDegree := by
    rw [Polynomial.natDegree_C_mul (inv_ne_zero h0), Polynomial.natDegree_comp,
      Polynomial.natDegree_X_add_C, mul_one]
  have hex : ∃ k : ℕ, 1 ≤ k ∧ Q.coeff k ≠ 0 := by
    refine ⟨Q.natDegree, hQ_deg ▸ hdeg, ?_⟩
    rw [Polynomial.coeff_natDegree]
    exact Polynomial.leadingCoeff_ne_zero.mpr fun hQ0 ↦ by simp [hQ0] at hQ_deg; omega
  set k : ℕ := Nat.find hex
  have hk_spec : 1 ≤ k ∧ Q.coeff k ≠ 0 := Nat.find_spec hex
  have hk_pos : 1 ≤ k := hk_spec.1
  have hc_ne : Q.coeff k ≠ 0 := hk_spec.2
  have hk_min : ∀ j : ℕ, 1 ≤ j → j < k → Q.coeff j = 0 := by
    intro j hj1 hjk
    by_contra hne
    exact Nat.find_min hex hjk ⟨hj1, hne⟩
  have hk_le : k ≤ Q.natDegree := by
    by_contra hgt
    exact hc_ne (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega))
  set c : ℂ := Q.coeff k
  have hc_norm_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc_ne
  set θ : ℝ := (Real.pi - Complex.arg c) / (k : ℝ)
  set u : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  have hu_norm : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have hcu : c * u ^ k = -(‖c‖ : ℂ) := by
    have hk_ne_c : ((k : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    have huk : u ^ k = Complex.exp ((((Real.pi - Complex.arg c : ℝ) : ℂ)) * Complex.I) := by
      rw [← Complex.exp_nat_mul]
      congr 1
      simp only [θ, Complex.ofReal_div, Complex.ofReal_sub]
      field_simp [hk_ne_c]
      push_cast
      ring
    calc c * u ^ k
        = (‖c‖ * Complex.exp ((Complex.arg c : ℂ) * Complex.I)) *
            Complex.exp ((((Real.pi - Complex.arg c : ℝ) : ℂ)) * Complex.I) := by
          rw [Complex.norm_mul_exp_arg_mul_I, huk]
      _ = ‖c‖ * Complex.exp ((Real.pi : ℂ) * Complex.I) := by
          rw [mul_assoc, ← Complex.exp_add]
          congr 2
          push_cast
          ring
      _ = -(‖c‖ : ℂ) := by
          rw [Complex.exp_pi_mul_I]
          ring
  set M : ℝ := ∑ j ∈ Finset.Ico (k + 1) (Q.natDegree + 1), ‖Q.coeff j‖
  have hM_nonneg : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  set t : ℝ := min (1 / 2) (min (1 / (‖c‖ + 1)) (‖c‖ / (2 * (M + 1))))
  have ht_pos : 0 < t := by
    refine lt_min (by positivity) (lt_min (by positivity) ?_)
    positivity
  have ht_le1 : t ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have ht_c : t * ‖c‖ < 1 := by
    have ht1 : t ≤ 1 / (‖c‖ + 1) := (min_le_right _ _).trans (min_le_left _ _)
    have hmul : t * (‖c‖ + 1) ≤ 1 := by
      have := mul_le_mul_of_nonneg_right ht1 (by linarith : 0 ≤ ‖c‖ + 1)
      rwa [one_div_mul_cancel (by linarith : ‖c‖ + 1 ≠ 0)] at this
    linarith
  have ht_M : t * M < ‖c‖ := by
    have ht2 : t ≤ ‖c‖ / (2 * (M + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    have hmul : t * (2 * (M + 1)) ≤ ‖c‖ := by
      have := mul_le_mul_of_nonneg_right ht2 (by linarith : 0 ≤ 2 * (M + 1))
      rwa [div_mul_cancel₀ _ (by linarith : 2 * (M + 1) ≠ 0)] at this
    nlinarith
  have htk_le_t : t ^ k ≤ t := by
    have hk1 : k = (k - 1) + 1 := by omega
    conv_lhs => rw [hk1, pow_succ]
    exact mul_le_of_le_one_left ht_pos.le (pow_le_one₀ ht_pos.le ht_le1)
  have htk_c_lt : t ^ k * ‖c‖ < 1 :=
    (mul_le_mul_of_nonneg_right htk_le_t hc_norm_pos.le).trans_lt ht_c
  set w : ℂ := (t : ℂ) * u
  have hw_norm : ‖w‖ = t := by
    rw [Complex.norm_mul, hu_norm, mul_one, Complex.norm_of_nonneg ht_pos.le]
  have hsplit_eval : Q.eval w =
      (1 + c * w ^ k) + ∑ j ∈ Finset.Ico (k + 1) (Q.natDegree + 1), Q.coeff j * w ^ j := by
    rw [Polynomial.eval_eq_sum_range]
    have hsplit1 : Finset.range (Q.natDegree + 1) =
        Finset.range (k + 1) ∪ Finset.Ico (k + 1) (Q.natDegree + 1) := by
      ext j
      simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
      omega
    have hdisj1 : Disjoint (Finset.range (k + 1)) (Finset.Ico (k + 1) (Q.natDegree + 1)) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [Finset.mem_range, Finset.mem_Ico] at hj1 hj2
      omega
    rw [hsplit1, Finset.sum_union hdisj1]
    congr 1
    rw [Finset.sum_range_succ]
    have hmid : ∑ j ∈ Finset.range (k - 1), Q.coeff (j + 1) * w ^ (j + 1) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      simp only [Finset.mem_range] at hj
      rw [hk_min (j + 1) (by omega) (by omega), zero_mul]
    have hk_sub : k = (k - 1) + 1 := by omega
    have hzero : ∑ j ∈ Finset.range k, Q.coeff j * w ^ j = 1 := by
      conv_lhs => rw [hk_sub, Finset.sum_range_succ']
      rw [hmid, zero_add, hQ_coeff0, pow_zero, mul_one]
    rw [hzero]
  have hmain_norm : ‖1 + c * w ^ k‖ = 1 - t ^ k * ‖c‖ := by
    have heq : (1 : ℂ) + c * w ^ k = ((1 - t ^ k * ‖c‖ : ℝ) : ℂ) := by
      calc (1 : ℂ) + c * w ^ k
          = 1 + ((t : ℂ) ^ k) * (c * u ^ k) := by rw [mul_pow]; ring
        _ = 1 + ((t : ℂ) ^ k) * (-(‖c‖ : ℂ)) := by rw [hcu]
        _ = ((1 - t ^ k * ‖c‖ : ℝ) : ℂ) := by push_cast; ring
    rw [heq, Complex.norm_of_nonneg (by linarith)]
  have htail_norm :
      ‖∑ j ∈ Finset.Ico (k + 1) (Q.natDegree + 1), Q.coeff j * w ^ j‖ ≤ t ^ (k + 1) * M := by
    calc ‖∑ j ∈ Finset.Ico (k + 1) (Q.natDegree + 1), Q.coeff j * w ^ j‖
        ≤ ∑ j ∈ Finset.Ico (k + 1) (Q.natDegree + 1), ‖Q.coeff j * w ^ j‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.Ico (k + 1) (Q.natDegree + 1), ‖Q.coeff j‖ * t ^ (k + 1) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          rw [Complex.norm_mul, Complex.norm_pow, hw_norm]
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          exact pow_le_pow_of_le_one ht_pos.le ht_le1 (Finset.mem_Ico.mp hj).1
      _ = t ^ (k + 1) * M := by rw [← Finset.sum_mul, mul_comm]
  have hQ_lt1 : ‖Q.eval w‖ < 1 := by
    have htri := norm_add_le (1 + c * w ^ k)
      (∑ j ∈ Finset.Ico (k + 1) (Q.natDegree + 1), Q.coeff j * w ^ j)
    rw [← hsplit_eval, hmain_norm] at htri
    have htk_pos : 0 < t ^ k := pow_pos ht_pos k
    have hdiff : t ^ (k + 1) * M < t ^ k * ‖c‖ := by
      rw [pow_succ, mul_assoc]
      exact mul_lt_mul_of_pos_left ht_M htk_pos
    linarith
  linarith [hQ_ge1 w]

private lemma complex_splits (P : ℂ[X]) : P.Splits := by
  suffices h : ∀ n : ℕ, ∀ P : ℂ[X], P.natDegree ≤ n → P.Splits from h P.natDegree P le_rfl
  intro n
  induction n with
  | zero =>
    intro P hdeg
    rw [Polynomial.eq_C_of_natDegree_eq_zero (Nat.le_zero.mp hdeg)]
    exact Polynomial.Splits.C _
  | succ n ih =>
    intro P hdeg
    by_cases h0 : P.natDegree = 0
    · rw [Polynomial.eq_C_of_natDegree_eq_zero h0]
      exact Polynomial.Splits.C _
    · obtain ⟨r, hr⟩ := complex_poly_exists_root P (by omega)
      obtain ⟨Q, hQ⟩ := Polynomial.dvd_iff_isRoot.mpr hr
      have hP0 : P ≠ 0 := fun hP ↦ by simp [hP] at h0
      have hQ0 : Q ≠ 0 := fun hQ0 ↦ hP0 (by simp [hQ, hQ0])
      have hdegQ : Q.natDegree ≤ n := by
        have hsum : P.natDegree = (X - C r : ℂ[X]).natDegree + Q.natDegree := by
          rw [hQ, Polynomial.natDegree_mul (Polynomial.monic_X_sub_C r).ne_zero hQ0]
        rw [Polynomial.natDegree_X_sub_C] at hsum
        omega
      rw [hQ]
      exact (Polynomial.Splits.X_sub_C r).mul (ih Q hdegQ)

/-- **Landau's inequality** (`M(P) ≤ ‖P‖₂`) for every complex polynomial `P ∈ ℂ[X]`, proved
directly from Mignotte's Lemma 1a (`mignotte_lemma_1a`) by reflecting roots outside the unit
circle. -/
theorem landau_inequality (P : ℂ[X]) :
    rootMahlerMeasure P ≤ polyL2Norm P := by
  by_cases hP0 : P = 0
  · simp [hP0, rootMahlerMeasure]
  · have hP : P.Splits := complex_splits P
    have hfac : P = C P.leadingCoeff * (P.roots.map fun r ↦ X - C r).prod := hP.eq_prod_roots
    obtain ⟨R, hR_lc, hR_norm⟩ := exists_poly_same_lc_and_norm_eq P.roots (C P.leadingCoeff)
    rw [← hfac] at hR_lc hR_norm
    rw [rootMahlerMeasure, hR_norm, ← hR_lc, mul_comm]
    refine mul_le_mul_of_nonneg_left (norm_leadingCoeff_le_polyL2Norm R) ?_
    exact le_trans zero_le_one (one_le_prod_max_one_norm_roots P)

private lemma norm_multiset_sum_le (s : Multiset ℂ) : ‖s.sum‖ ≤ (s.map norm).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.sum_cons, Multiset.map_cons, Multiset.sum_cons]
    exact (norm_add_le a s.sum).trans (add_le_add le_rfl ih)

private lemma complex_norm_one : ‖(1 : ℂ)‖ = 1 := by
  rw [Complex.norm_def, Complex.normSq_one, Real.sqrt_one]

private lemma norm_multiset_prod_eq (s : Multiset ℂ) : ‖s.prod‖ = (s.map norm).prod := by
  induction s using Multiset.induction_on with
  | empty =>
    simp only [Multiset.prod_zero, Multiset.map_zero, complex_norm_one]
  | cons a s ih =>
    rw [Multiset.prod_cons, Complex.norm_mul, Multiset.map_cons, Multiset.prod_cons, ih]

/-- Coefficient bound via Vieta's formulas: for every `P ∈ ℂ[X]` and every `k`,
`‖P.coeff k‖ ≤ C(deg P, k) · M(P)`. -/
theorem norm_coeff_le_choose_mul_rootMahlerMeasure (P : ℂ[X]) (k : ℕ) :
    ‖P.coeff k‖ ≤ (P.natDegree.choose k : ℝ) * rootMahlerMeasure P := by
  classical
  have hP : P.Splits := complex_splits P
  by_cases hP0 : P = 0
  · simp [hP0, rootMahlerMeasure]
  rcases lt_or_ge P.natDegree k with hlt | hk
  · simp [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, Nat.choose_eq_zero_of_lt hlt]
  have hvieta := Polynomial.coeff_eq_esymm_roots_of_splits hP hk
  rw [hvieta, Complex.norm_mul, Complex.norm_mul, Complex.norm_pow, norm_neg, complex_norm_one,
    one_pow, mul_one, rootMahlerMeasure, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  set m : ℕ := P.natDegree - k
  have hcard : P.roots.card = P.natDegree := (Polynomial.splits_iff_card_roots).mp hP
  have hterm : ∀ t ∈ P.roots.powersetCard m,
      ‖t.prod‖ ≤ (P.roots.map fun r ↦ max 1 ‖r‖).prod := by
    intro t ht
    have hle : t ≤ P.roots := (Multiset.mem_powersetCard.mp ht).1
    obtain ⟨u, hu⟩ := Multiset.le_iff_exists_add.mp hle
    have ht_le : ‖t.prod‖ ≤ (t.map fun r ↦ max 1 ‖r‖).prod := by
      rw [norm_multiset_prod_eq]
      exact Multiset.prod_map_le_prod_map₀ norm (fun r ↦ max 1 ‖r‖)
        (fun _ _ ↦ norm_nonneg _) (fun r _ ↦ le_max_right 1 ‖r‖)
    have hu_ge : 1 ≤ (u.map fun r ↦ max 1 ‖r‖).prod :=
      Multiset.one_le_prod fun x hx ↦ by
        obtain ⟨r, _, rfl⟩ := Multiset.mem_map.mp hx
        exact le_max_left 1 ‖r‖
    calc ‖t.prod‖ ≤ (t.map fun r ↦ max 1 ‖r‖).prod := ht_le
      _ ≤ (t.map fun r ↦ max 1 ‖r‖).prod * (u.map fun r ↦ max 1 ‖r‖).prod :=
          le_mul_of_one_le_right (le_trans (norm_nonneg _) ht_le) hu_ge
      _ = (P.roots.map fun r ↦ max 1 ‖r‖).prod := by
          rw [hu, Multiset.map_add, Multiset.prod_add]
  rw [Multiset.esymm]
  calc ‖((P.roots.powersetCard m).map Multiset.prod).sum‖
      ≤ (((P.roots.powersetCard m).map Multiset.prod).map norm).sum :=
        norm_multiset_sum_le _
    _ = ((P.roots.powersetCard m).map fun t ↦ ‖t.prod‖).sum := by
        rw [Multiset.map_map]; rfl
    _ ≤ ((P.roots.powersetCard m).map fun _ ↦ (P.roots.map fun r ↦ max 1 ‖r‖).prod).sum :=
        Multiset.sum_map_le_sum_map _ _ hterm
    _ = ((P.roots.powersetCard m).card : ℝ) * (P.roots.map fun r ↦ max 1 ‖r‖).prod := by
        simp [Multiset.map_const', nsmul_eq_mul]
    _ = (P.natDegree.choose k : ℝ) * (P.roots.map fun r ↦ max 1 ‖r‖).prod := by
        rw [Multiset.card_powersetCard, hcard, Nat.choose_symm hk]

private lemma choose_middle_mono {a b : ℕ} (h : a ≤ b) :
    a.choose (a / 2) ≤ b.choose (b / 2) := by
  induction b, h using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih =>
    refine ih.trans ?_
    rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · have h1 : (r + r) / 2 = r := by omega
      have h2 : (r + r + 1) / 2 = r := by omega
      rw [h1, h2]
      exact Nat.choose_le_succ (r + r) r
    · have h1 : (2 * r + 1) / 2 = r := by omega
      have h2 : (2 * r + 1 + 1) / 2 = r + 1 := by omega
      rw [h1, h2, Nat.choose_succ_succ]
      omega

/-- **Mignotte's factor coefficient bound** (`main.tex:195,252-253`):
for any nonzero `f ∈ ℤ[X]` and any factor `g ∣ f` in `ℤ[X]`,
`|g_k| ≤ C(deg g, k) · ‖f‖₂`. -/
theorem mignotte_factor_coeff_bound {f g : ℤ[X]} (hf : f ≠ 0) (hg : g ∣ f) (k : ℕ) :
    |(g.coeff k : ℝ)| ≤ (g.natDegree.choose k : ℝ) * polyL2Norm (f.map (Int.castRingHom ℂ)) := by
  obtain ⟨h, hfh⟩ := hg
  have hh0 : h ≠ 0 := by
    rintro rfl
    exact hf (by simp [hfh])
  set gC : ℂ[X] := g.map (Int.castRingHom ℂ)
  set hC : ℂ[X] := h.map (Int.castRingHom ℂ)
  have hfC : f.map (Int.castRingHom ℂ) = gC * hC := by
    rw [hfh, Polynomial.map_mul]
  have hinj : Function.Injective (Int.castRingHom ℂ) := Int.cast_injective
  have hfC0 : gC * hC ≠ 0 := by
    rw [← hfC]
    exact (Polynomial.map_ne_zero_iff hinj).mpr hf
  have hlc_h : (1 : ℝ) ≤ ‖hC.leadingCoeff‖ := by
    have hlc_eq : hC.leadingCoeff = (h.leadingCoeff : ℂ) := by
      simpa [hC] using (Polynomial.leadingCoeff_map_of_injective hinj h)
    rw [hlc_eq, Complex.norm_intCast]
    have hne : h.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hh0
    have hpos : (1 : ℤ) ≤ |h.leadingCoeff| := Int.one_le_abs hne
    exact_mod_cast hpos
  have hM_h : 1 ≤ rootMahlerMeasure hC :=
    one_le_rootMahlerMeasure_of_one_le_norm_leadingCoeff hlc_h
  have hdeg_g : gC.natDegree = g.natDegree :=
    Polynomial.natDegree_map_eq_of_injective hinj g
  have hcoeff_g : ‖gC.coeff k‖ = |(g.coeff k : ℝ)| := by
    simp [gC]
  calc |(g.coeff k : ℝ)|
      = ‖gC.coeff k‖ := hcoeff_g.symm
    _ ≤ (gC.natDegree.choose k : ℝ) * rootMahlerMeasure gC :=
        norm_coeff_le_choose_mul_rootMahlerMeasure gC k
    _ ≤ (gC.natDegree.choose k : ℝ) * (rootMahlerMeasure gC * rootMahlerMeasure hC) := by
        gcongr
        exact le_mul_of_one_le_right (rootMahlerMeasure_nonneg gC) hM_h
    _ = (g.natDegree.choose k : ℝ) * rootMahlerMeasure (f.map (Int.castRingHom ℂ)) := by
        rw [hdeg_g, hfC, rootMahlerMeasure_mul hfC0]
    _ ≤ (g.natDegree.choose k : ℝ) * polyL2Norm (f.map (Int.castRingHom ℂ)) := by
        gcongr
        exact landau_inequality _

/-- Uniform Mignotte factor coefficient bound independent of `g` and `k`:
`|g_k| ≤ C(deg f, ⌊deg f / 2⌋) · ‖f‖₂`. -/
theorem mignotte_factor_coeff_bound_uniform {f g : ℤ[X]} (hf : f ≠ 0) (hg : g ∣ f) (k : ℕ) :
    |(g.coeff k : ℝ)| ≤
      (f.natDegree.choose (f.natDegree / 2) : ℝ) * polyL2Norm (f.map (Int.castRingHom ℂ)) := by
  have hdeg : g.natDegree ≤ f.natDegree := Polynomial.natDegree_le_of_dvd hg hf
  have hch : g.natDegree.choose k ≤ f.natDegree.choose (f.natDegree / 2) :=
    (Nat.choose_le_middle k g.natDegree).trans (choose_middle_mono hdeg)
  calc |(g.coeff k : ℝ)|
      ≤ (g.natDegree.choose k : ℝ) * polyL2Norm (f.map (Int.castRingHom ℂ)) :=
        mignotte_factor_coeff_bound hf hg k
    _ ≤ (f.natDegree.choose (f.natDegree / 2) : ℝ) * polyL2Norm (f.map (Int.castRingHom ℂ)) :=
        mul_le_mul_of_nonneg_right (mod_cast hch) (polyL2Norm_nonneg _)

/-- Integer-arithmetic bridge from Mignotte's uniform bound to assertion P.3 (`main.tex:134`):
if `4 · C(deg f, ⌊deg f / 2⌋)² · ∑_{k ∈ f.support} |f_k|² < M²`, then every factor `g ∣ f` in
`ℤ[X]` satisfies `2 * |g_k| < M`. -/
theorem two_mul_abs_coeff_lt_of_mignotte {f g : ℤ[X]} (hf : f ≠ 0) (hg : g ∣ f) {M : ℕ}
    (hM : 4 * (f.natDegree.choose (f.natDegree / 2)) ^ 2 *
      (∑ j ∈ f.support, (f.coeff j).natAbs ^ 2) < M ^ 2)
    (k : ℕ) :
    2 * |g.coeff k| < (M : ℤ) := by
  have hsq_eq : polyL2NormSq (f.map (Int.castRingHom ℂ)) =
      ((∑ j ∈ f.support, (f.coeff j).natAbs ^ 2 : ℕ) : ℝ) := by
    rw [polyL2NormSq, Nat.cast_sum]
    have hsupp : (f.map (Int.castRingHom ℂ)).support = f.support := by
      ext j
      simp [mem_support_iff]
    rw [hsupp]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Polynomial.coeff_map]
    simp only [eq_intCast, Complex.norm_intCast, Nat.cast_pow, Nat.cast_natAbs, Int.cast_abs,
      sq_abs]
  have hbound := mignotte_factor_coeff_bound_uniform hf hg k
  have hreal : (2 * |(g.coeff k : ℝ)|) ^ 2 < ((M : ℝ)) ^ 2 := by
    calc (2 * |(g.coeff k : ℝ)|) ^ 2
        ≤ (2 * ((f.natDegree.choose (f.natDegree / 2) : ℝ) *
            polyL2Norm (f.map (Int.castRingHom ℂ)))) ^ 2 := by
          gcongr
      _ = 4 * (f.natDegree.choose (f.natDegree / 2) : ℝ) ^ 2 *
            polyL2Norm (f.map (Int.castRingHom ℂ)) ^ 2 := by ring
      _ = 4 * (f.natDegree.choose (f.natDegree / 2) : ℝ) ^ 2 *
            ((∑ j ∈ f.support, (f.coeff j).natAbs ^ 2 : ℕ) : ℝ) := by
          rw [polyL2Norm_sq, hsq_eq]
      _ < (M : ℝ) ^ 2 := by exact_mod_cast hM
  have hlt : 2 * |(g.coeff k : ℝ)| < (M : ℝ) := by
    nlinarith [abs_nonneg (g.coeff k : ℝ), Nat.cast_nonneg (α := ℝ) M]
  exact_mod_cast hlt

end Papers.arxiv_2409_09533
