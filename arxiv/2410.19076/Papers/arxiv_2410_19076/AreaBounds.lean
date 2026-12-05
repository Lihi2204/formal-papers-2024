module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charles Gong, "Minimizing Monochromatic
   Subgraphs of $K_{n,n}$", arXiv:2410.19076, https://arxiv.org/abs/2410.19076. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algebraic Area Bounds for Rectangle Colorings

Self-contained algebraic and analytic inequalities bounding sums of side-length products
$\sum_i c_i d_i$ and side-length extrema $\sum_i \min\{c_i, d_i\}$, $\sum_i \max\{c_i, d_i\}$
under per-color perimeter constraints $c_i + d_i \le k$ and subset projection constraints.

## Main declarations

- **Single-subset area upper bounds**:
  `Papers.arxiv_2410_19076.sum_mul_le_sub_inv_card`,
  `Papers.arxiv_2410_19076.sum_mul_le_sub_inv_fin`,
  `Papers.arxiv_2410_19076.sum_mul_eq_sub_inv_card`, and
  `Papers.arxiv_2410_19076.sum_mul_le_sub_inv_fin_sharp`.
- **Sum-of-minima and sum-of-maxima bounds from total area**:
  `Papers.arxiv_2410_19076.sum_min_and_sum_max_bounds`,
  `Papers.arxiv_2410_19076.sum_min_and_sum_max_bounds_fin`,
  `Papers.arxiv_2410_19076.sum_min_and_sum_max_subset_bounds`,
  `Papers.arxiv_2410_19076.sum_subset_le_of_sum_mul_ge_one`,
  `Papers.arxiv_2410_19076.sum_min_and_sum_max_fin_take_bounds`, and
  `Papers.arxiv_2410_19076.sum_min_and_sum_max_bounds_fin_sharp`.
- **Two-subset cross-projection area bounds**:
  `Papers.arxiv_2410_19076.sum_mul_le_of_inter_diff_cross`,
  `Papers.arxiv_2410_19076.sum_union_mul_le_cross`,
  `Papers.arxiv_2410_19076.sum_mul_le_of_partition_cross_fin`, and
  `Papers.arxiv_2410_19076.sum_mul_le_of_partition_cross_fin_sharp`.
- **Two-subset same-projection area bounds**:
  `Papers.arxiv_2410_19076.sum_mul_le_of_inter_diff_same`,
  `Papers.arxiv_2410_19076.sum_union_mul_le_same`,
  `Papers.arxiv_2410_19076.sum_mul_le_of_partition_same_fin`, and
  `Papers.arxiv_2410_19076.sum_mul_le_of_partition_same_fin_sharp`.

## Source correspondence

Charles Gong, *Minimizing Monochromatic Subgraphs of $K_{n,n}$*, `arXiv:2410.19076`
(`duluth_paper.tex`):
- Section 5, Lemma 3 (lines 711–753): `sum_mul_le_sub_inv_card`, `sum_mul_le_sub_inv_fin`,
  `sum_mul_eq_sub_inv_card`, `sum_mul_le_sub_inv_fin_sharp`.
- Section 5, Lemma 4 (lines 755–808): `sum_min_and_sum_max_bounds`,
  `sum_min_and_sum_max_bounds_fin`, `sum_min_and_sum_max_bounds_fin_sharp`.
- Section 5, Corollary 1 (lines 810–829): `sum_min_and_sum_max_subset_bounds`,
  `sum_subset_le_of_sum_mul_ge_one`, `sum_min_and_sum_max_fin_take_bounds`.
- Section 5, Lemma 6 (lines 984–1094): `sum_mul_le_of_inter_diff_cross`,
  `sum_union_mul_le_cross`, `sum_mul_le_of_partition_cross_fin`,
  `sum_mul_le_of_partition_cross_fin_sharp`.
- Section 5, Lemma 7 (lines 1168–1272): `sum_mul_le_of_inter_diff_same`,
  `sum_union_mul_le_same`, `sum_mul_le_of_partition_same_fin`,
  `sum_mul_le_of_partition_same_fin_sharp`.

Where the paper states ambient interval assumptions such as $c_i, d_i \le 1$, $k \in (0, 1]$, or
$1 - (r - s)\frac{k^2}{4} \in [0, 1]$ for compactness in its Lagrange-multiplier proofs, the
elementary quadratic-completion and Cauchy–Schwarz proofs establish the bounds without those
extra upper bounds (for instance, $\frac{r k^2}{4 s} - \frac{1}{s} \ge 0$ holds automatically
whenever $\sum_{i \in [r]} c_i d_i \ge 1$ and $0 \le c_i$, $c_i + d_i \le k$).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2410_19076

/-! ### Private algebraic helpers -/

private lemma mul_le_mul_sub_of_add_le {c d k : ℝ} (hc : 0 ≤ c) (hcd : c + d ≤ k) :
    c * d ≤ c * (k - c) :=
  mul_le_mul_of_nonneg_left (by linarith) hc

private lemma mul_le_sq_div_four_of_add_le {c d k : ℝ} (hc : 0 ≤ c) (hcd : c + d ≤ k) :
    c * d ≤ k ^ 2 / 4 := by
  have h1 : c * d ≤ c * (k - c) := mul_le_mul_sub_of_add_le hc hcd
  have h2 : 0 ≤ (c - k / 2) ^ 2 := sq_nonneg (c - k / 2)
  linarith

private lemma sum_mul_le_tangent {ι : Type*} (T : Finset ι) {c d : ι → ℝ} {k : ℝ} (e : ℝ)
    (hc : ∀ i ∈ T, 0 ≤ c i) (hcd : ∀ i ∈ T, c i + d i ≤ k) :
    ∑ i ∈ T, c i * d i ≤
      (T.card : ℝ) * (e * (k - e)) - (2 * e - k) * ((∑ i ∈ T, c i) - (T.card : ℝ) * e) := by
  have hle : ∑ i ∈ T, c i * d i ≤ ∑ i ∈ T, (e * (k - e) - (2 * e - k) * (c i - e)) :=
    Finset.sum_le_sum fun i hi ↦ by
      have hmul := mul_le_mul_sub_of_add_le (hc i hi) (hcd i hi)
      have hsq : 0 ≤ (c i - e) ^ 2 := sq_nonneg _
      have hid : c i * (k - c i) =
          e * (k - e) - (c i - e) ^ 2 - (2 * e - k) * (c i - e) := by ring
      linarith
  have hrhs : ∑ i ∈ T, (e * (k - e) - (2 * e - k) * (c i - e)) =
      (T.card : ℝ) * (e * (k - e)) - (2 * e - k) * ((∑ i ∈ T, c i) - (T.card : ℝ) * e) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
      Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  linarith

private lemma sum_le_card_mul_add_sqrt_of_sum_mul_sub_ge {ι : Type*} {S : Finset ι}
    (hS : S.Nonempty) {u : ι → ℝ} {k A : ℝ}
    (hsum : A ≤ ∑ i ∈ S, u i * (k - u i)) :
    0 ≤ k ^ 2 / 4 - A / (S.card : ℝ) ∧
      ∑ i ∈ S, u i ≤
        (S.card : ℝ) * (k / 2 + Real.sqrt (k ^ 2 / 4 - A / (S.card : ℝ))) := by
  set n : ℝ := (S.card : ℝ)
  have hn : 0 < n := Nat.cast_pos.mpr hS.card_pos
  have hsq_sum : ∑ i ∈ S, (u i - k / 2) ^ 2 ≤ n * (k ^ 2 / 4) - A := by
    have hid : ∑ i ∈ S, (u i - k / 2) ^ 2 =
        n * (k ^ 2 / 4) - ∑ i ∈ S, u i * (k - u i) := by
      have hterm : ∀ i, (u i - k / 2) ^ 2 = k ^ 2 / 4 - u i * (k - u i) := fun i ↦ by ring
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      rfl
    linarith
  have hrad : 0 ≤ k ^ 2 / 4 - A / n := by
    have hnonneg : 0 ≤ ∑ i ∈ S, (u i - k / 2) ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    have hmul : 0 ≤ n * (k ^ 2 / 4) - A := le_trans hnonneg hsq_sum
    have hdiv : A / n ≤ k ^ 2 / 4 := by
      rw [div_le_iff₀ hn]
      linarith
    linarith
  refine ⟨hrad, ?_⟩
  have hcs : (∑ i ∈ S, (u i - k / 2)) ^ 2 ≤ n * ∑ i ∈ S, (u i - k / 2) ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have hbound_sq : (∑ i ∈ S, (u i - k / 2)) ^ 2 ≤
      (n * Real.sqrt (k ^ 2 / 4 - A / n)) ^ 2 := by
    calc
      (∑ i ∈ S, (u i - k / 2)) ^ 2 ≤ n * ∑ i ∈ S, (u i - k / 2) ^ 2 := hcs
      _ ≤ n * (n * (k ^ 2 / 4) - A) :=
        mul_le_mul_of_nonneg_left hsq_sum hn.le
      _ = n ^ 2 * (k ^ 2 / 4 - A / n) := by
        field_simp [hn.ne']
      _ = (n * Real.sqrt (k ^ 2 / 4 - A / n)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hrad]
  have h_nonneg_rhs : 0 ≤ n * Real.sqrt (k ^ 2 / 4 - A / n) :=
    mul_nonneg hn.le (Real.sqrt_nonneg _)
  have hlin : ∑ i ∈ S, (u i - k / 2) ≤ n * Real.sqrt (k ^ 2 / 4 - A / n) :=
    (abs_le_of_sq_le_sq' hbound_sq h_nonneg_rhs).2
  have hsplit : ∑ i ∈ S, (u i - k / 2) = (∑ i ∈ S, u i) - n * (k / 2) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  linarith

/-! ### Single-subset area upper bounds -/

/-- For a nonempty finite index set `S`, if each `c i` is nonnegative, `c i + d i ≤ k` on `S`,
`1 ≤ ∑ i ∈ S, c i`, and `k ≤ 2 / |S|`, then `∑ i ∈ S, c i * d i ≤ k - 1 / |S|`. -/
theorem sum_mul_le_sub_inv_card {ι : Type*} {S : Finset ι} (hS : S.Nonempty)
    {c d : ι → ℝ} {k : ℝ}
    (hc : ∀ i ∈ S, 0 ≤ c i) (hcd : ∀ i ∈ S, c i + d i ≤ k)
    (hsum : 1 ≤ ∑ i ∈ S, c i) (hks : k ≤ 2 / (S.card : ℝ)) :
    ∑ i ∈ S, c i * d i ≤ k - 1 / (S.card : ℝ) := by
  set n : ℝ := (S.card : ℝ)
  have hn : 0 < n := Nat.cast_pos.mpr hS.card_pos
  have htan := sum_mul_le_tangent S (1 / n) hc hcd
  have hrhs : n * ((1 / n) * (k - 1 / n)) - (2 * (1 / n) - k) * ((∑ i ∈ S, c i) - n * (1 / n)) =
      k - 1 / n - (2 / n - k) * ((∑ i ∈ S, c i) - 1) := by
    field_simp [hn.ne']
  have hrem : 0 ≤ (2 / n - k) * ((∑ i ∈ S, c i) - 1) :=
    mul_nonneg (by linarith) (by linarith)
  linarith

/-- On `Fin s` with `0 < s`, if `0 ≤ c i` and `c i + d i ≤ k` for all `i`, `1 ≤ ∑ i, c i`, and
`k ≤ 2 / s`, then `∑ i, c i * d i ≤ k - 1 / s`. -/
theorem sum_mul_le_sub_inv_fin {s : ℕ} (hs : 0 < s) {c d : Fin s → ℝ} {k : ℝ}
    (hc : ∀ i, 0 ≤ c i) (hsum : 1 ≤ ∑ i, c i)
    (hcd : ∀ i, c i + d i ≤ k) (hks : k ≤ 2 / (s : ℝ)) :
    ∑ i, c i * d i ≤ k - 1 / (s : ℝ) := by
  have hne : (Finset.univ : Finset (Fin s)).Nonempty := by
    rw [Finset.univ_nonempty_iff]
    exact Fin.pos_iff_nonempty.mp hs
  simpa using sum_mul_le_sub_inv_card hne (fun i _ ↦ hc i) (fun i _ ↦ hcd i) hsum
    (by simpa using hks)

/-- Constant profiles `c i = 1 / |S|` and `d i = k - 1 / |S|` on a nonempty finite set `S`
achieve exact equality `∑ i ∈ S, c i * d i = k - 1 / |S|`. -/
theorem sum_mul_eq_sub_inv_card {ι : Type*} {S : Finset ι} (hS : S.Nonempty) (k : ℝ) :
    ∑ _i ∈ S, (1 / (S.card : ℝ)) * (k - 1 / (S.card : ℝ)) = k - 1 / (S.card : ℝ) := by
  have hn : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_pos.ne'
  rw [Finset.sum_const, nsmul_eq_mul]
  field_simp [hn]

/-- Concrete sharpness witness on `Fin 2` at `k = 11 / 12`: `c = (1 / 2, 1 / 2)` and
`d = (5 / 12, 5 / 12)` lie in `[0, 1]`, satisfy `∑ i, c i = 1` and `c i + d i = 11 / 12 ≤ 2 / 2`,
and achieve `∑ i, c i * d i = 11 / 12 - 1 / 2`. -/
theorem sum_mul_le_sub_inv_fin_sharp :
    ∃ (c d : Fin 2 → ℝ),
      (∀ i, c i ∈ Set.Icc 0 1) ∧
      (∀ i, d i ∈ Set.Icc 0 1) ∧
      1 ≤ ∑ i, c i ∧
      (∀ i, c i + d i ≤ 11 / 12) ∧
      (11 / 12 : ℝ) ≤ 2 / (2 : ℝ) ∧
      ∑ i, c i * d i = 11 / 12 - 1 / (2 : ℝ) := by
  refine ⟨fun _ ↦ 1 / 2, fun _ ↦ 5 / 12, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _
    constructor <;> norm_num
  · intro _
    constructor <;> norm_num
  · norm_num
  · intro _
    norm_num
  · norm_num
  · norm_num

/-! ### Sum-of-minima and sum-of-maxima bounds -/

/-- For a nonempty finite set `S`, if `0 ≤ c i`, `0 ≤ d i`, and `c i + d i ≤ k` for all `i ∈ S`,
and `A ≤ ∑ i ∈ S, c i * d i`, then `∑ i ∈ S, min (c i) (d i)` and `∑ i ∈ S, max (c i) (d i)`
lie between `|S| * (k / 2 - √(k ^ 2 / 4 - A / |S|))` and
`|S| * (k / 2 + √(k ^ 2 / 4 - A / |S|))`. -/
theorem sum_min_and_sum_max_bounds {ι : Type*} {S : Finset ι} (hS : S.Nonempty)
    {c d : ι → ℝ} {k A : ℝ}
    (hc : ∀ i ∈ S, 0 ≤ c i) (hd : ∀ i ∈ S, 0 ≤ d i)
    (hcd : ∀ i ∈ S, c i + d i ≤ k) (hsum : A ≤ ∑ i ∈ S, c i * d i) :
    (S.card : ℝ) * (k / 2 - Real.sqrt (k ^ 2 / 4 - A / (S.card : ℝ))) ≤
        ∑ i ∈ S, min (c i) (d i) ∧
      ∑ i ∈ S, min (c i) (d i) ≤ ∑ i ∈ S, max (c i) (d i) ∧
      ∑ i ∈ S, max (c i) (d i) ≤
        (S.card : ℝ) * (k / 2 + Real.sqrt (k ^ 2 / 4 - A / (S.card : ℝ))) := by
  have hmax_quad : A ≤ ∑ i ∈ S, max (c i) (d i) * (k - max (c i) (d i)) := by
    refine le_trans hsum (Finset.sum_le_sum fun i hi ↦ ?_)
    have hu_nonneg : 0 ≤ max (c i) (d i) := le_trans (hc i hi) (le_max_left _ _)
    have hv_le : min (c i) (d i) ≤ k - max (c i) (d i) := by
      have hadd : min (c i) (d i) + max (c i) (d i) = c i + d i := min_add_max (c i) (d i)
      linarith [hcd i hi]
    calc
      c i * d i = max (c i) (d i) * min (c i) (d i) :=
        (min_mul_max (c i) (d i)).symm.trans (mul_comm _ _)
      _ ≤ max (c i) (d i) * (k - max (c i) (d i)) :=
        mul_le_mul_of_nonneg_left hv_le hu_nonneg
  have hmin_quad : A ≤ ∑ i ∈ S, (k - min (c i) (d i)) * (k - (k - min (c i) (d i))) := by
    refine le_trans hsum (Finset.sum_le_sum fun i hi ↦ ?_)
    have hv_nonneg : 0 ≤ min (c i) (d i) := le_min (hc i hi) (hd i hi)
    have hu_le : max (c i) (d i) ≤ k - min (c i) (d i) := by
      have hadd : min (c i) (d i) + max (c i) (d i) = c i + d i := min_add_max (c i) (d i)
      linarith [hcd i hi]
    calc
      c i * d i = min (c i) (d i) * max (c i) (d i) := (min_mul_max (c i) (d i)).symm
      _ ≤ min (c i) (d i) * (k - min (c i) (d i)) :=
        mul_le_mul_of_nonneg_left hu_le hv_nonneg
      _ = (k - min (c i) (d i)) * (k - (k - min (c i) (d i))) := by ring
  have hmax_bound := (sum_le_card_mul_add_sqrt_of_sum_mul_sub_ge hS hmax_quad).2
  have hmin_raw := (sum_le_card_mul_add_sqrt_of_sum_mul_sub_ge hS hmin_quad).2
  have hmin_split : ∑ i ∈ S, (k - min (c i) (d i)) =
      (S.card : ℝ) * k - ∑ i ∈ S, min (c i) (d i) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  refine ⟨by linarith, Finset.sum_le_sum fun i _ ↦ min_le_max, hmax_bound⟩

/-- On `Fin s` with `0 < s`, if `0 ≤ c i`, `0 ≤ d i`, and `c i + d i ≤ k` for all `i`, and
`A ≤ ∑ i, c i * d i`, then `∑ i, min (c i) (d i)` and `∑ i, max (c i) (d i)` lie between
`s * (k / 2 - √(k ^ 2 / 4 - A / s))` and `s * (k / 2 + √(k ^ 2 / 4 - A / s))`. -/
theorem sum_min_and_sum_max_bounds_fin {s : ℕ} (hs : 0 < s)
    {c d : Fin s → ℝ} {k A : ℝ}
    (hc : ∀ i, 0 ≤ c i) (hd : ∀ i, 0 ≤ d i)
    (hcd : ∀ i, c i + d i ≤ k) (hsum : A ≤ ∑ i, c i * d i) :
    (s : ℝ) * (k / 2 - Real.sqrt (k ^ 2 / 4 - A / (s : ℝ))) ≤
        ∑ i, min (c i) (d i) ∧
      ∑ i, min (c i) (d i) ≤ ∑ i, max (c i) (d i) ∧
      ∑ i, max (c i) (d i) ≤
        (s : ℝ) * (k / 2 + Real.sqrt (k ^ 2 / 4 - A / (s : ℝ))) := by
  have hne : (Finset.univ : Finset (Fin s)).Nonempty := by
    rw [Finset.univ_nonempty_iff]
    exact Fin.pos_iff_nonempty.mp hs
  simpa using sum_min_and_sum_max_bounds hne (fun i _ ↦ hc i) (fun i _ ↦ hd i)
    (fun i _ ↦ hcd i) hsum

/-- Concrete sharpness witness on `Fin 2` at `k = 1` and `A = 3 / 8`: `c = (3 / 4, 3 / 4)` and
`d = (1 / 4, 1 / 4)` lie in `[0, 1]`, satisfy `c i + d i ≤ 1` and `3 / 8 ≤ ∑ i, c i * d i`, and
attain both the lower bound on `∑ i, min (c i) (d i)` and the upper bound on
`∑ i, max (c i) (d i)` simultaneously. -/
theorem sum_min_and_sum_max_bounds_fin_sharp :
    ∃ (c d : Fin 2 → ℝ),
      (∀ i, c i ∈ Set.Icc 0 1) ∧
      (∀ i, d i ∈ Set.Icc 0 1) ∧
      (∀ i, c i + d i ≤ 1) ∧
      (3 / 8 : ℝ) ≤ ∑ i, c i * d i ∧
      ∑ i, min (c i) (d i) =
        (2 : ℝ) * (1 / 2 - Real.sqrt (1 ^ 2 / 4 - (3 / 8 : ℝ) / (2 : ℝ))) ∧
      ∑ i, max (c i) (d i) =
        (2 : ℝ) * (1 / 2 + Real.sqrt (1 ^ 2 / 4 - (3 / 8 : ℝ) / (2 : ℝ))) := by
  refine ⟨fun _ ↦ 3 / 4, fun _ ↦ 1 / 4, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _
    constructor <;> norm_num
  · intro _
    constructor <;> norm_num
  · intro _
    norm_num
  · norm_num
  · have hrad : (1 : ℝ) ^ 2 / 4 - (3 / 8 : ℝ) / (2 : ℝ) = (1 / 4 : ℝ) ^ 2 := by norm_num
    rw [hrad, Real.sqrt_sq (by norm_num)]
    norm_num
  · have hrad : (1 : ℝ) ^ 2 / 4 - (3 / 8 : ℝ) / (2 : ℝ) = (1 / 4 : ℝ) ^ 2 := by norm_num
    rw [hrad, Real.sqrt_sq (by norm_num)]
    norm_num

/-! ### Subset sum bounds under unit total area -/

private lemma one_sub_compl_mul_sq_le_sum_subset {r : ℕ} (S : Finset (Fin r))
    {c d : Fin r → ℝ} {k : ℝ}
    (hc : ∀ i, 0 ≤ c i) (hcd : ∀ i, c i + d i ≤ k) (hsum : 1 ≤ ∑ i, c i * d i) :
    1 - ((r : ℝ) - (S.card : ℝ)) * (k ^ 2 / 4) ≤ ∑ i ∈ S, c i * d i := by
  have hsplit : ∑ i, c i * d i = ∑ i ∈ S, c i * d i + ∑ i ∈ Sᶜ, c i * d i :=
    (Finset.sum_add_sum_compl S _).symm
  have hcompl : ∑ i ∈ Sᶜ, c i * d i ≤ ((r : ℝ) - (S.card : ℝ)) * (k ^ 2 / 4) := by
    have hle : ∑ i ∈ Sᶜ, c i * d i ≤ ∑ _i ∈ Sᶜ, (k ^ 2 / 4) :=
      Finset.sum_le_sum fun i _ ↦ mul_le_sq_div_four_of_add_le (hc i) (hcd i)
    have hcard_le : S.card ≤ r := by
      simpa using S.card_le_univ
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_compl, Fintype.card_fin,
      Nat.cast_sub hcard_le] at hle
    exact hle
  linarith

/-- For any nonempty subset `S : Finset (Fin r)`, if `0 ≤ c i`, `0 ≤ d i`, and `c i + d i ≤ k`
for all `i : Fin r`, and `1 ≤ ∑ i, c i * d i`, then `∑ i ∈ S, min (c i) (d i)` and
`∑ i ∈ S, max (c i) (d i)` lie between `|S| * (k / 2 - √(r * k ^ 2 / (4 * |S|) - 1 / |S|))` and
`|S| * (k / 2 + √(r * k ^ 2 / (4 * |S|) - 1 / |S|))`. -/
theorem sum_min_and_sum_max_subset_bounds {r : ℕ} {S : Finset (Fin r)} (hS : S.Nonempty)
    {c d : Fin r → ℝ} {k : ℝ}
    (hc : ∀ i, 0 ≤ c i) (hd : ∀ i, 0 ≤ d i)
    (hcd : ∀ i, c i + d i ≤ k) (hsum : 1 ≤ ∑ i, c i * d i) :
    (S.card : ℝ) *
        (k / 2 - Real.sqrt ((r : ℝ) * k ^ 2 / (4 * (S.card : ℝ)) - 1 / (S.card : ℝ))) ≤
        ∑ i ∈ S, min (c i) (d i) ∧
      ∑ i ∈ S, min (c i) (d i) ≤ ∑ i ∈ S, max (c i) (d i) ∧
      ∑ i ∈ S, max (c i) (d i) ≤
        (S.card : ℝ) *
          (k / 2 + Real.sqrt ((r : ℝ) * k ^ 2 / (4 * (S.card : ℝ)) - 1 / (S.card : ℝ))) := by
  have hA := one_sub_compl_mul_sq_le_sum_subset S hc hcd hsum
  have hbounds := sum_min_and_sum_max_bounds hS (fun i _ ↦ hc i) (fun i _ ↦ hd i)
    (fun i _ ↦ hcd i) hA
  have hn : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_pos.ne'
  have hrad_eq : k ^ 2 / 4 - (1 - ((r : ℝ) - (S.card : ℝ)) * (k ^ 2 / 4)) / (S.card : ℝ) =
      (r : ℝ) * k ^ 2 / (4 * (S.card : ℝ)) - 1 / (S.card : ℝ) := by
    field_simp [hn]
    ring
  rwa [hrad_eq] at hbounds

/-- For any nonempty subset `S : Finset (Fin r)`, if `0 ≤ c i` and `c i + d i ≤ k` for all
`i : Fin r`, and `1 ≤ ∑ i, c i * d i`, then
`∑ i ∈ S, c i ≤ |S| * (k / 2 + √(r * k ^ 2 / (4 * |S|) - 1 / |S|))`. -/
theorem sum_subset_le_of_sum_mul_ge_one {r : ℕ} {S : Finset (Fin r)} (hS : S.Nonempty)
    {c d : Fin r → ℝ} {k : ℝ}
    (hc : ∀ i, 0 ≤ c i) (hcd : ∀ i, c i + d i ≤ k) (hsum : 1 ≤ ∑ i, c i * d i) :
    ∑ i ∈ S, c i ≤
      (S.card : ℝ) *
        (k / 2 + Real.sqrt ((r : ℝ) * k ^ 2 / (4 * (S.card : ℝ)) - 1 / (S.card : ℝ))) := by
  have hA : 1 - ((r : ℝ) - (S.card : ℝ)) * (k ^ 2 / 4) ≤ ∑ i ∈ S, c i * (k - c i) := by
    refine le_trans (one_sub_compl_mul_sq_le_sum_subset S hc hcd hsum)
      (Finset.sum_le_sum fun i _ ↦ mul_le_mul_sub_of_add_le (hc i) (hcd i))
  have hbound := (sum_le_card_mul_add_sqrt_of_sum_mul_sub_ge hS hA).2
  have hn : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_pos.ne'
  have hrad_eq : k ^ 2 / 4 - (1 - ((r : ℝ) - (S.card : ℝ)) * (k ^ 2 / 4)) / (S.card : ℝ) =
      (r : ℝ) * k ^ 2 / (4 * (S.card : ℝ)) - 1 / (S.card : ℝ) := by
    field_simp [hn]
    ring
  rwa [hrad_eq] at hbound

/-- For `0 < s` and `s ≤ r`, if `0 ≤ c i`, `0 ≤ d i`, and `c i + d i ≤ k` for all `i : Fin r`,
and `1 ≤ ∑ i, c i * d i`, then the sums of `min (c i) (d i)` and `max (c i) (d i)` over the
initial segment `Fin.castLE hsr` of length `s` lie between
`s * (k / 2 - √(r * k ^ 2 / (4 * s) - 1 / s))` and
`s * (k / 2 + √(r * k ^ 2 / (4 * s) - 1 / s))`. -/
theorem sum_min_and_sum_max_fin_take_bounds {r s : ℕ} (hs : 0 < s) (hsr : s ≤ r)
    {c d : Fin r → ℝ} {k : ℝ}
    (hc : ∀ i, 0 ≤ c i) (hd : ∀ i, 0 ≤ d i)
    (hcd : ∀ i, c i + d i ≤ k) (hsum : 1 ≤ ∑ i, c i * d i) :
    (s : ℝ) * (k / 2 - Real.sqrt ((r : ℝ) * k ^ 2 / (4 * (s : ℝ)) - 1 / (s : ℝ))) ≤
        ∑ i : Fin s, min (c (Fin.castLE hsr i)) (d (Fin.castLE hsr i)) ∧
      ∑ i : Fin s, min (c (Fin.castLE hsr i)) (d (Fin.castLE hsr i)) ≤
        ∑ i : Fin s, max (c (Fin.castLE hsr i)) (d (Fin.castLE hsr i)) ∧
      ∑ i : Fin s, max (c (Fin.castLE hsr i)) (d (Fin.castLE hsr i)) ≤
        (s : ℝ) * (k / 2 + Real.sqrt ((r : ℝ) * k ^ 2 / (4 * (s : ℝ)) - 1 / (s : ℝ))) := by
  let emb : Fin s ↪ Fin r := Fin.castLEEmb hsr
  let S : Finset (Fin r) := Finset.univ.map emb
  have hcard : S.card = s := by
    simp [S]
  have hS : S.Nonempty := by
    rw [← Finset.card_pos, hcard]
    exact hs
  have hbounds := sum_min_and_sum_max_subset_bounds hS hc hd hcd hsum
  simp only [S, hcard, Finset.sum_map] at hbounds
  exact hbounds

/-! ### Two-subset cross-projection area bounds -/

/-- Given pairwise disjoint finite sets `I`, `O₁`, `O₂` with `O₁` nonempty and
`|O₁| = |O₂|`, if `0 ≤ c i` and `c i + d i ≤ k` on `I ∪ O₁ ∪ O₂`, `k < 2 / (|I| + |O₁|)`,
`1 ≤ ∑ i ∈ I ∪ O₁, c i`, and `1 ≤ ∑ i ∈ I ∪ O₂, d i`, then for
`e = (2 - |I| * k) / (2 * |O₁|)` one has
`∑ i ∈ I ∪ O₁ ∪ O₂, c i * d i ≤ |I| * (k ^ 2 / 4) + 2 * |O₁| * (e * (k - e))`. -/
theorem sum_mul_le_of_inter_diff_cross {ι : Type*} [DecidableEq ι]
    {I O₁ O₂ : Finset ι} (hIO₁ : Disjoint I O₁) (hIO₂ : Disjoint I O₂)
    (hO₁O₂ : Disjoint O₁ O₂) (hO₁ : O₁.Nonempty) (hcard : O₁.card = O₂.card)
    {c d : ι → ℝ} {k : ℝ}
    (hc : ∀ i ∈ I ∪ O₁ ∪ O₂, 0 ≤ c i)
    (hcd : ∀ i ∈ I ∪ O₁ ∪ O₂, c i + d i ≤ k)
    (hk : k < 2 / ((I.card : ℝ) + (O₁.card : ℝ)))
    (hc_sum : 1 ≤ ∑ i ∈ I ∪ O₁, c i) (hd_sum : 1 ≤ ∑ i ∈ I ∪ O₂, d i) :
    let e := (2 - (I.card : ℝ) * k) / (2 * (O₁.card : ℝ))
    ∑ i ∈ I ∪ O₁ ∪ O₂, c i * d i ≤
      (I.card : ℝ) * (k ^ 2 / 4) + 2 * (O₁.card : ℝ) * (e * (k - e)) := by
  intro e
  set p : ℝ := (I.card : ℝ)
  set q : ℝ := (O₁.card : ℝ)
  have hp_nonneg : 0 ≤ p := Nat.cast_nonneg _
  have hq_pos : 0 < q := Nat.cast_pos.mpr hO₁.card_pos
  have hpq_pos : 0 < p + q := by linarith
  have hk_mul : (p + q) * k < 2 := by
    have hlt := (lt_div_iff₀ hpq_pos).mp hk
    linarith
  set t : ℝ := (2 - (p + q) * k) / (2 * q)
  have ht_pos : 0 < t := div_pos (by linarith) (by positivity)
  have he_eq : e = k / 2 + t := by
    dsimp only [e, t, p, q]
    field_simp [hq_pos.ne']
    ring
  have hcard_O₂ : (O₂.card : ℝ) = q := by
    simp [q, hcard]
  have hdisj_left : Disjoint (I ∪ O₁) O₂ := Finset.disjoint_union_left.mpr ⟨hIO₂, hO₁O₂⟩
  have hsum_split : ∑ i ∈ I ∪ O₁ ∪ O₂, c i * d i =
      (∑ i ∈ I, c i * d i) + (∑ i ∈ O₁, c i * d i) + ∑ i ∈ O₂, c i * d i := by
    rw [Finset.sum_union hdisj_left, Finset.sum_union hIO₁]
  have hI_bound : ∑ i ∈ I, c i * d i ≤ p * (k ^ 2 / 4) := by
    have htan := sum_mul_le_tangent I (k / 2)
      (fun i hi ↦ hc i (Finset.mem_union_left _ (Finset.mem_union_left _ hi)))
      (fun i hi ↦ hcd i (Finset.mem_union_left _ (Finset.mem_union_left _ hi)))
    linarith [show p * (k ^ 2 / 4) = (I.card : ℝ) * ((k / 2) * (k - k / 2)) -
      (2 * (k / 2) - k) * ((∑ i ∈ I, c i) - (I.card : ℝ) * (k / 2)) by dsimp only [p]; ring]
  have hO₁_bound : ∑ i ∈ O₁, c i * d i ≤
      q * (e * (k - e)) - 2 * t * ((∑ i ∈ O₁, c i) - q * e) := by
    have htan := sum_mul_le_tangent O₁ e
      (fun i hi ↦ hc i (Finset.mem_union_left _ (Finset.mem_union_right _ hi)))
      (fun i hi ↦ hcd i (Finset.mem_union_left _ (Finset.mem_union_right _ hi)))
    have hslope : 2 * e - k = 2 * t := by rw [he_eq]; ring
    rw [hslope] at htan
    exact htan
  have hO₂_bound : ∑ i ∈ O₂, c i * d i ≤
      q * (e * (k - e)) + 2 * t * ((∑ i ∈ O₂, c i) - q * (k - e)) := by
    have htan := sum_mul_le_tangent O₂ (k - e)
      (fun i hi ↦ hc i (Finset.mem_union_right _ hi))
      (fun i hi ↦ hcd i (Finset.mem_union_right _ hi))
    have hrhs : (O₂.card : ℝ) * ((k - e) * (k - (k - e))) -
        (2 * (k - e) - k) * ((∑ i ∈ O₂, c i) - (O₂.card : ℝ) * (k - e)) =
        q * (e * (k - e)) + 2 * t * ((∑ i ∈ O₂, c i) - q * (k - e)) := by
      rw [hcard_O₂, he_eq]
      ring
    linarith
  have hc_split : ∑ i ∈ I ∪ O₁, c i = (∑ i ∈ I, c i) + ∑ i ∈ O₁, c i :=
    Finset.sum_union hIO₁
  have hd_upper : ∑ i ∈ I ∪ O₂, d i ≤
      (p + q) * k - ((∑ i ∈ I, c i) + ∑ i ∈ O₂, c i) := by
    have hle : ∑ i ∈ I ∪ O₂, d i ≤ ∑ i ∈ I ∪ O₂, (k - c i) :=
      Finset.sum_le_sum fun i hi ↦ by
        have hmem : i ∈ I ∪ O₁ ∪ O₂ := by
          rcases Finset.mem_union.mp hi with hI | hO₂
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ hI)
          · exact Finset.mem_union_right _ hO₂
        linarith [hcd i hmem]
    have hcard_IO₂ : ((I ∪ O₂).card : ℝ) = p + q := by
      rw [Finset.card_union_of_disjoint hIO₂, Nat.cast_add, hcard_O₂]
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard_IO₂,
      Finset.sum_union hIO₂ (f := c)] at hle
    exact hle
  have hdiff_ge : 2 - (p + q) * k ≤ (∑ i ∈ O₁, c i) - ∑ i ∈ O₂, c i := by
    linarith
  have hqe : q * (2 * e - k) = 2 - (p + q) * k := by
    rw [he_eq]
    dsimp only [t]
    field_simp [hq_pos.ne']
    ring
  have hslack_nonneg :
      0 ≤ ((∑ i ∈ O₁, c i) - q * e) - ((∑ i ∈ O₂, c i) - q * (k - e)) := by
    have hid : ((∑ i ∈ O₁, c i) - q * e) - ((∑ i ∈ O₂, c i) - q * (k - e)) =
        ((∑ i ∈ O₁, c i) - ∑ i ∈ O₂, c i) - q * (2 * e - k) := by ring
    linarith
  have hpen : 0 ≤ 2 * t *
      (((∑ i ∈ O₁, c i) - q * e) - ((∑ i ∈ O₂, c i) - q * (k - e))) :=
    mul_nonneg (by linarith) hslack_nonneg
  linarith

private lemma inter_sdiff_decomp {ι : Type*} [DecidableEq ι] {R₁ R₂ : Finset ι}
    (hcard : R₁.card = R₂.card) :
    (R₁ ∩ R₂ ∪ R₁ \ R₂ = R₁) ∧
    (R₁ ∩ R₂ ∪ R₂ \ R₁ = R₂) ∧
    ((R₁ ∩ R₂) ∪ (R₁ \ R₂) ∪ (R₂ \ R₁) = R₁ ∪ R₂) ∧
    Disjoint (R₁ ∩ R₂) (R₁ \ R₂) ∧
    Disjoint (R₁ ∩ R₂) (R₂ \ R₁) ∧
    Disjoint (R₁ \ R₂) (R₂ \ R₁) ∧
    (R₁ \ R₂).card = (R₂ \ R₁).card ∧
    ((R₁ ∩ R₂).card : ℝ) + ((R₁ \ R₂).card : ℝ) = (R₁.card : ℝ) := by
  have hR₁_eq : R₁ ∩ R₂ ∪ R₁ \ R₂ = R₁ := by
    rw [Finset.union_comm, Finset.sdiff_union_inter]
  have hR₂_eq : R₁ ∩ R₂ ∪ R₂ \ R₁ = R₂ := by
    rw [Finset.inter_comm, Finset.union_comm, Finset.sdiff_union_inter]
  have hunion_eq : (R₁ ∩ R₂) ∪ (R₁ \ R₂) ∪ (R₂ \ R₁) = R₁ ∪ R₂ := by
    rw [hR₁_eq, Finset.union_sdiff_self_eq_union]
  have hIO₁ : Disjoint (R₁ ∩ R₂) (R₁ \ R₂) := (Finset.disjoint_sdiff_inter R₁ R₂).symm
  have hIO₂ : Disjoint (R₁ ∩ R₂) (R₂ \ R₁) := by
    rw [Finset.inter_comm]
    exact (Finset.disjoint_sdiff_inter R₂ R₁).symm
  have hO₁O₂ : Disjoint (R₁ \ R₂) (R₂ \ R₁) := disjoint_sdiff_sdiff
  have hcard_sdiff : (R₁ \ R₂).card = (R₂ \ R₁).card := by
    have h1 := Finset.card_inter_add_card_sdiff R₁ R₂
    have h2 := Finset.card_inter_add_card_sdiff R₂ R₁
    rw [Finset.inter_comm] at h2
    omega
  have hcard_R₁ : ((R₁ ∩ R₂).card : ℝ) + ((R₁ \ R₂).card : ℝ) = (R₁.card : ℝ) := by
    exact_mod_cast Finset.card_inter_add_card_sdiff R₁ R₂
  exact ⟨hR₁_eq, hR₂_eq, hunion_eq, hIO₁, hIO₂, hO₁O₂, hcard_sdiff, hcard_R₁⟩

/-- Two-subset form of `sum_mul_le_of_inter_diff_cross`: for equal-sized finite sets `R₁`, `R₂`
with `R₁ \ R₂` nonempty, `0 ≤ c i` and `c i + d i ≤ k` on `R₁ ∪ R₂`, `k < 2 / |R₁|`,
`1 ≤ ∑ i ∈ R₁, c i`, and `1 ≤ ∑ i ∈ R₂, d i`, one has
`∑ i ∈ R₁ ∪ R₂, c i * d i ≤ |R₁ ∩ R₂| * (k ^ 2 / 4) + 2 * |R₁ \ R₂| * (e * (k - e))`
with `e = (2 - |R₁ ∩ R₂| * k) / (2 * |R₁ \ R₂|)`. -/
theorem sum_union_mul_le_cross {ι : Type*} [DecidableEq ι]
    {R₁ R₂ : Finset ι} (hcard : R₁.card = R₂.card) (hdiff : (R₁ \ R₂).Nonempty)
    {c d : ι → ℝ} {k : ℝ}
    (hc : ∀ i ∈ R₁ ∪ R₂, 0 ≤ c i)
    (hcd : ∀ i ∈ R₁ ∪ R₂, c i + d i ≤ k)
    (hk : k < 2 / (R₁.card : ℝ))
    (hc_sum : 1 ≤ ∑ i ∈ R₁, c i) (hd_sum : 1 ≤ ∑ i ∈ R₂, d i) :
    let e := (2 - ((R₁ ∩ R₂).card : ℝ) * k) / (2 * ((R₁ \ R₂).card : ℝ))
    ∑ i ∈ R₁ ∪ R₂, c i * d i ≤
      ((R₁ ∩ R₂).card : ℝ) * (k ^ 2 / 4) +
        2 * ((R₁ \ R₂).card : ℝ) * (e * (k - e)) := by
  obtain ⟨hR₁_eq, hR₂_eq, hunion_eq, hIO₁, hIO₂, hO₁O₂, hcard_sdiff, hcard_R₁⟩ :=
    inter_sdiff_decomp hcard
  have hres := sum_mul_le_of_inter_diff_cross hIO₁ hIO₂ hO₁O₂ hdiff hcard_sdiff
    (by rwa [hunion_eq]) (by rwa [hunion_eq]) (by rwa [hcard_R₁])
    (by rwa [hR₁_eq]) (by rwa [hR₂_eq])
  rwa [hunion_eq] at hres

/-- Partition form of `sum_mul_le_of_inter_diff_cross` on `Fin s`: if `Fin s` is partitioned into
pairwise disjoint sets `I`, `O₁`, `O₂` with `1 ≤ |O₁|` and `|O₁| = |O₂|`, `0 ≤ c i` and
`c i + d i ≤ k` for all `i`, `k < 2 / (|I| + |O₁|)`, `1 ≤ ∑ i ∈ I ∪ O₁, c i`, and
`1 ≤ ∑ i ∈ I ∪ O₂, d i`, then for `e = (2 - |I| * k) / (2 * |O₁|)` one has
`∑ i, c i * d i ≤ |I| * (k ^ 2 / 4) + 2 * |O₁| * (e * (k - e))`. -/
theorem sum_mul_le_of_partition_cross_fin {s : ℕ}
    {I O₁ O₂ : Finset (Fin s)} (hIO₁ : Disjoint I O₁) (hIO₂ : Disjoint I O₂)
    (hO₁O₂ : Disjoint O₁ O₂) (hpart : I ∪ O₁ ∪ O₂ = Finset.univ)
    (hO₁ : 1 ≤ O₁.card) (hcard : O₁.card = O₂.card)
    {c d : Fin s → ℝ} {k : ℝ}
    (hc : ∀ i, 0 ≤ c i) (hcd : ∀ i, c i + d i ≤ k)
    (hk : k < 2 / ((I.card : ℝ) + (O₁.card : ℝ)))
    (hc_sum : 1 ≤ ∑ i ∈ I ∪ O₁, c i) (hd_sum : 1 ≤ ∑ i ∈ I ∪ O₂, d i) :
    let e := (2 - (I.card : ℝ) * k) / (2 * (O₁.card : ℝ))
    ∑ i, c i * d i ≤
      (I.card : ℝ) * (k ^ 2 / 4) + 2 * (O₁.card : ℝ) * (e * (k - e)) := by
  have hO₁_ne : O₁.Nonempty := Finset.card_pos.mp hO₁
  have hres := sum_mul_le_of_inter_diff_cross hIO₁ hIO₂ hO₁O₂ hO₁_ne hcard
    (fun i _ ↦ hc i) (fun i _ ↦ hcd i) hk hc_sum hd_sum
  simpa only [hpart] using hres

/-- Concrete sharpness witness on `Fin 3` at `k = 5 / 6` with `I = {0}`, `O₁ = {1}`, `O₂ = {2}`:
`c = (5 / 12, 7 / 12, 1 / 4)` and `d = (5 / 12, 1 / 4, 7 / 12)` lie in `[0, 1]`, satisfy all
hypotheses of `sum_mul_le_of_partition_cross_fin`, and attain exact equality
`∑ i, c i * d i = 67 / 144`. -/
theorem sum_mul_le_of_partition_cross_fin_sharp :
    let I : Finset (Fin 3) := {0}
    let O₁ : Finset (Fin 3) := {1}
    let O₂ : Finset (Fin 3) := {2}
    let k : ℝ := 5 / 6
    let e : ℝ := (2 - (I.card : ℝ) * k) / (2 * (O₁.card : ℝ))
    ∃ (c d : Fin 3 → ℝ),
      Disjoint I O₁ ∧ Disjoint I O₂ ∧ Disjoint O₁ O₂ ∧
      I ∪ O₁ ∪ O₂ = Finset.univ ∧
      1 ≤ O₁.card ∧ O₁.card = O₂.card ∧
      (∀ i, c i ∈ Set.Icc 0 1) ∧
      (∀ i, d i ∈ Set.Icc 0 1) ∧
      (∀ i, c i + d i ≤ k) ∧
      k < 2 / ((I.card : ℝ) + (O₁.card : ℝ)) ∧
      1 ≤ ∑ i ∈ I ∪ O₁, c i ∧
      1 ≤ ∑ i ∈ I ∪ O₂, d i ∧
      ∑ i, c i * d i =
        (I.card : ℝ) * (k ^ 2 / 4) + 2 * (O₁.card : ℝ) * (e * (k - e)) := by
  intro I O₁ O₂ k e
  refine ⟨![5 / 12, 7 / 12, 1 / 4], ![5 / 12, 1 / 4, 7 / 12],
    by decide, by decide, by decide, by decide, by decide, by decide,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> constructor <;> norm_num
  · intro i
    fin_cases i <;> constructor <;> norm_num
  · intro i
    fin_cases i <;> norm_num [k]
  · norm_num [I, O₁, k]
  · norm_num [I, O₁]
  · norm_num [I, O₂]
  · rw [Fin.sum_univ_three]
    norm_num [I, O₁, k, e]

/-! ### Two-subset same-projection area bounds -/

/-- Given pairwise disjoint finite sets `I`, `O₁`, `O₂` with `O₁` nonempty and `|O₁| = |O₂|`
(allowing `I = ∅`), if `0 ≤ c i` and `c i + d i ≤ k` on `I ∪ O₁ ∪ O₂`,
`k < 2 / (|I| + |O₁|)`, `1 ≤ ∑ i ∈ I ∪ O₁, c i`, and `1 ≤ ∑ i ∈ I ∪ O₂, c i`, then for
`e₁ = (2 + |I| * k) / (2 * |I| + |O₁|) - k / 2` and
`e₂ = (1 + |I| * (k / 2)) / (2 * |I| + |O₁|)` one has
`∑ i ∈ I ∪ O₁ ∪ O₂, c i * d i ≤ |I| * (e₁ * (k - e₁)) + 2 * |O₁| * (e₂ * (k - e₂))`. -/
theorem sum_mul_le_of_inter_diff_same {ι : Type*} [DecidableEq ι]
    {I O₁ O₂ : Finset ι} (hIO₁ : Disjoint I O₁) (hIO₂ : Disjoint I O₂)
    (hO₁O₂ : Disjoint O₁ O₂) (hO₁ : O₁.Nonempty) (hcard : O₁.card = O₂.card)
    {c d : ι → ℝ} {k : ℝ}
    (hc : ∀ i ∈ I ∪ O₁ ∪ O₂, 0 ≤ c i)
    (hcd : ∀ i ∈ I ∪ O₁ ∪ O₂, c i + d i ≤ k)
    (hk : k < 2 / ((I.card : ℝ) + (O₁.card : ℝ)))
    (hc_sum₁ : 1 ≤ ∑ i ∈ I ∪ O₁, c i) (hc_sum₂ : 1 ≤ ∑ i ∈ I ∪ O₂, c i) :
    let e₁ := (2 + (I.card : ℝ) * k) / (2 * (I.card : ℝ) + (O₁.card : ℝ)) - k / 2
    let e₂ := (1 + (I.card : ℝ) * (k / 2)) / (2 * (I.card : ℝ) + (O₁.card : ℝ))
    ∑ i ∈ I ∪ O₁ ∪ O₂, c i * d i ≤
      (I.card : ℝ) * (e₁ * (k - e₁)) + 2 * (O₁.card : ℝ) * (e₂ * (k - e₂)) := by
  intro e₁ e₂
  set p : ℝ := (I.card : ℝ)
  set q : ℝ := (O₁.card : ℝ)
  have hp_nonneg : 0 ≤ p := Nat.cast_nonneg _
  have hq_pos : 0 < q := Nat.cast_pos.mpr hO₁.card_pos
  have hpq_pos : 0 < p + q := by linarith
  have h2pq_pos : 0 < 2 * p + q := by linarith
  have hk_mul : (p + q) * k < 2 := by
    have hlt := (lt_div_iff₀ hpq_pos).mp hk
    linarith
  set t : ℝ := (2 - (p + q) * k) / (2 * (2 * p + q))
  have ht_pos : 0 < t := div_pos (by linarith) (by positivity)
  have he₁_eq : e₁ = k / 2 + 2 * t := by
    dsimp only [e₁, t, p, q]
    field_simp [h2pq_pos.ne']
    ring
  have he₂_eq : e₂ = k / 2 + t := by
    dsimp only [e₂, t, p, q]
    field_simp [h2pq_pos.ne']
    ring
  have hcard_O₂ : (O₂.card : ℝ) = q := by
    simp [q, hcard]
  have hdisj_left : Disjoint (I ∪ O₁) O₂ := Finset.disjoint_union_left.mpr ⟨hIO₂, hO₁O₂⟩
  have hsum_split : ∑ i ∈ I ∪ O₁ ∪ O₂, c i * d i =
      (∑ i ∈ I, c i * d i) + (∑ i ∈ O₁, c i * d i) + ∑ i ∈ O₂, c i * d i := by
    rw [Finset.sum_union hdisj_left, Finset.sum_union hIO₁]
  have hI_bound : ∑ i ∈ I, c i * d i ≤
      p * (e₁ * (k - e₁)) - 4 * t * ((∑ i ∈ I, c i) - p * e₁) := by
    have htan := sum_mul_le_tangent I e₁
      (fun i hi ↦ hc i (Finset.mem_union_left _ (Finset.mem_union_left _ hi)))
      (fun i hi ↦ hcd i (Finset.mem_union_left _ (Finset.mem_union_left _ hi)))
    have hslope : 2 * e₁ - k = 4 * t := by rw [he₁_eq]; ring
    rw [hslope] at htan
    exact htan
  have hO₁_bound : ∑ i ∈ O₁, c i * d i ≤
      q * (e₂ * (k - e₂)) - 2 * t * ((∑ i ∈ O₁, c i) - q * e₂) := by
    have htan := sum_mul_le_tangent O₁ e₂
      (fun i hi ↦ hc i (Finset.mem_union_left _ (Finset.mem_union_right _ hi)))
      (fun i hi ↦ hcd i (Finset.mem_union_left _ (Finset.mem_union_right _ hi)))
    have hslope : 2 * e₂ - k = 2 * t := by rw [he₂_eq]; ring
    rw [hslope] at htan
    exact htan
  have hO₂_bound : ∑ i ∈ O₂, c i * d i ≤
      q * (e₂ * (k - e₂)) - 2 * t * ((∑ i ∈ O₂, c i) - q * e₂) := by
    have htan := sum_mul_le_tangent O₂ e₂
      (fun i hi ↦ hc i (Finset.mem_union_right _ hi))
      (fun i hi ↦ hcd i (Finset.mem_union_right _ hi))
    have hslope : 2 * e₂ - k = 2 * t := by rw [he₂_eq]; ring
    rw [hslope, hcard_O₂] at htan
    exact htan
  have hc_split₁ : ∑ i ∈ I ∪ O₁, c i = (∑ i ∈ I, c i) + ∑ i ∈ O₁, c i :=
    Finset.sum_union hIO₁
  have hc_split₂ : ∑ i ∈ I ∪ O₂, c i = (∑ i ∈ I, c i) + ∑ i ∈ O₂, c i :=
    Finset.sum_union hIO₂
  have hpq_e : p * e₁ + q * e₂ = 1 := by
    rw [he₁_eq, he₂_eq]
    dsimp only [t]
    field_simp [h2pq_pos.ne']
    ring
  have hslack_nonneg :
      0 ≤ 2 * ((∑ i ∈ I, c i) - p * e₁) + ((∑ i ∈ O₁, c i) - q * e₂) +
        ((∑ i ∈ O₂, c i) - q * e₂) := by linarith
  have hpen : 0 ≤ 2 * t *
      (2 * ((∑ i ∈ I, c i) - p * e₁) + ((∑ i ∈ O₁, c i) - q * e₂) +
        ((∑ i ∈ O₂, c i) - q * e₂)) :=
    mul_nonneg (by linarith) hslack_nonneg
  linarith

/-- Two-subset form of `sum_mul_le_of_inter_diff_same`: for distinct equal-sized finite sets
`R₁ ≠ R₂`, if `0 ≤ c i` and `c i + d i ≤ k` on `R₁ ∪ R₂`, `k < 2 / |R₁|`,
`1 ≤ ∑ i ∈ R₁, c i`, and `1 ≤ ∑ i ∈ R₂, c i`, then
`∑ i ∈ R₁ ∪ R₂, c i * d i ≤ p * (e₁ * (k - e₁)) + 2 * q * (e₂ * (k - e₂))`
with `p = |R₁ ∩ R₂|`, `q = |R₁ \ R₂|`, `e₁ = (2 + p * k) / (2 * p + q) - k / 2`, and
`e₂ = (1 + p * (k / 2)) / (2 * p + q)`. -/
theorem sum_union_mul_le_same {ι : Type*} [DecidableEq ι]
    {R₁ R₂ : Finset ι} (hcard : R₁.card = R₂.card) (hne : R₁ ≠ R₂)
    {c d : ι → ℝ} {k : ℝ}
    (hc : ∀ i ∈ R₁ ∪ R₂, 0 ≤ c i)
    (hcd : ∀ i ∈ R₁ ∪ R₂, c i + d i ≤ k)
    (hk : k < 2 / (R₁.card : ℝ))
    (hc_sum₁ : 1 ≤ ∑ i ∈ R₁, c i) (hc_sum₂ : 1 ≤ ∑ i ∈ R₂, c i) :
    let p := ((R₁ ∩ R₂).card : ℝ)
    let q := ((R₁ \ R₂).card : ℝ)
    let e₁ := (2 + p * k) / (2 * p + q) - k / 2
    let e₂ := (1 + p * (k / 2)) / (2 * p + q)
    ∑ i ∈ R₁ ∪ R₂, c i * d i ≤
      p * (e₁ * (k - e₁)) + 2 * q * (e₂ * (k - e₂)) := by
  have hdiff : (R₁ \ R₂).Nonempty := by
    rw [Finset.sdiff_nonempty]
    intro hsub
    exact hne (Finset.eq_of_subset_of_card_le hsub (by omega))
  obtain ⟨hR₁_eq, hR₂_eq, hunion_eq, hIO₁, hIO₂, hO₁O₂, hcard_sdiff, hcard_R₁⟩ :=
    inter_sdiff_decomp hcard
  have hres := sum_mul_le_of_inter_diff_same hIO₁ hIO₂ hO₁O₂ hdiff hcard_sdiff
    (by rwa [hunion_eq]) (by rwa [hunion_eq]) (by rwa [hcard_R₁])
    (by rwa [hR₁_eq]) (by rwa [hR₂_eq])
  rwa [hunion_eq] at hres

/-- Partition form of `sum_mul_le_of_inter_diff_same` on `Fin s`: if `Fin s` is partitioned into
pairwise disjoint sets `I`, `O₁`, `O₂` with `1 ≤ |O₁|` and `|O₁| = |O₂|`, `0 ≤ c i` and
`c i + d i ≤ k` for all `i`, `k < 2 / (|I| + |O₁|)`, `1 ≤ ∑ i ∈ I ∪ O₁, c i`, and
`1 ≤ ∑ i ∈ I ∪ O₂, c i`, then for `e₁ = (2 + |I| * k) / (2 * |I| + |O₁|) - k / 2` and
`e₂ = (1 + |I| * (k / 2)) / (2 * |I| + |O₁|)` one has
`∑ i, c i * d i ≤ |I| * (e₁ * (k - e₁)) + 2 * |O₁| * (e₂ * (k - e₂))`. -/
theorem sum_mul_le_of_partition_same_fin {s : ℕ}
    {I O₁ O₂ : Finset (Fin s)} (hIO₁ : Disjoint I O₁) (hIO₂ : Disjoint I O₂)
    (hO₁O₂ : Disjoint O₁ O₂) (hpart : I ∪ O₁ ∪ O₂ = Finset.univ)
    (hO₁ : 1 ≤ O₁.card) (hcard : O₁.card = O₂.card)
    {c d : Fin s → ℝ} {k : ℝ}
    (hc : ∀ i, 0 ≤ c i) (hcd : ∀ i, c i + d i ≤ k)
    (hk : k < 2 / ((I.card : ℝ) + (O₁.card : ℝ)))
    (hc_sum₁ : 1 ≤ ∑ i ∈ I ∪ O₁, c i) (hc_sum₂ : 1 ≤ ∑ i ∈ I ∪ O₂, c i) :
    let e₁ := (2 + (I.card : ℝ) * k) / (2 * (I.card : ℝ) + (O₁.card : ℝ)) - k / 2
    let e₂ := (1 + (I.card : ℝ) * (k / 2)) / (2 * (I.card : ℝ) + (O₁.card : ℝ))
    ∑ i, c i * d i ≤
      (I.card : ℝ) * (e₁ * (k - e₁)) + 2 * (O₁.card : ℝ) * (e₂ * (k - e₂)) := by
  have hO₁_ne : O₁.Nonempty := Finset.card_pos.mp hO₁
  have hres := sum_mul_le_of_inter_diff_same hIO₁ hIO₂ hO₁O₂ hO₁_ne hcard
    (fun i _ ↦ hc i) (fun i _ ↦ hcd i) hk hc_sum₁ hc_sum₂
  simpa only [hpart] using hres

/-- Concrete sharpness witness on `Fin 3` at `k = 7 / 9` with `I = {0}`, `O₁ = {1}`, `O₂ = {2}`:
`c = (29 / 54, 25 / 54, 25 / 54)` and `d = (13 / 54, 17 / 54, 17 / 54)` lie in `[0, 1]`, satisfy
all hypotheses of `sum_mul_le_of_partition_same_fin`, and attain exact equality
`∑ i, c i * d i = 409 / 972`. -/
theorem sum_mul_le_of_partition_same_fin_sharp :
    let I : Finset (Fin 3) := {0}
    let O₁ : Finset (Fin 3) := {1}
    let O₂ : Finset (Fin 3) := {2}
    let k : ℝ := 7 / 9
    let e₁ : ℝ := (2 + (I.card : ℝ) * k) / (2 * (I.card : ℝ) + (O₁.card : ℝ)) - k / 2
    let e₂ : ℝ := (1 + (I.card : ℝ) * (k / 2)) / (2 * (I.card : ℝ) + (O₁.card : ℝ))
    ∃ (c d : Fin 3 → ℝ),
      Disjoint I O₁ ∧ Disjoint I O₂ ∧ Disjoint O₁ O₂ ∧
      I ∪ O₁ ∪ O₂ = Finset.univ ∧
      1 ≤ O₁.card ∧ O₁.card = O₂.card ∧
      (∀ i, c i ∈ Set.Icc 0 1) ∧
      (∀ i, d i ∈ Set.Icc 0 1) ∧
      (∀ i, c i + d i ≤ k) ∧
      k < 2 / ((I.card : ℝ) + (O₁.card : ℝ)) ∧
      1 ≤ ∑ i ∈ I ∪ O₁, c i ∧
      1 ≤ ∑ i ∈ I ∪ O₂, c i ∧
      ∑ i, c i * d i =
        (I.card : ℝ) * (e₁ * (k - e₁)) + 2 * (O₁.card : ℝ) * (e₂ * (k - e₂)) := by
  intro I O₁ O₂ k e₁ e₂
  refine ⟨![29 / 54, 25 / 54, 25 / 54], ![13 / 54, 17 / 54, 17 / 54],
    by decide, by decide, by decide, by decide, by decide, by decide,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> constructor <;> norm_num
  · intro i
    fin_cases i <;> constructor <;> norm_num
  · intro i
    fin_cases i <;> norm_num [k]
  · norm_num [I, O₁, k]
  · norm_num [I, O₁]
  · norm_num [I, O₂]
  · rw [Fin.sum_univ_three]
    norm_num [I, O₁, k, e₁, e₂]

end Papers.arxiv_2410_19076

end
