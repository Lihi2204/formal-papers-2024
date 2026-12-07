module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Mahesh Krishna, "Functional
   Delsarte-Goethals-Seidel-Kabatianskii-Levenshtein-Pfender Bound", arXiv:2411.05047 (v2),
   https://arxiv.org/abs/2411.05047v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_05047.MetricCode

/-!
# Nonlinear Functional DGSKLP Bounds in Pointed Metric Spaces

This module formalizes the two nonlinear metric-code upper bounds of K. Mahesh Krishna,
*Functional Delsarte-Goethals-Seidel-Kabatianskii-Levenshtein-Pfender Bound* (`arXiv:2411.05047v2`):
1. The nonlinear (functional) Delsarte-Goethals-Seidel-Kabatianskii-Levenshtein-Pfender upper bound
   for `(n, θ)`-metric codes in pointed metric spaces `(M, m₀)`, proved via the paper's shifted
   test function `ψ(r) = φ(r) + c` on both `Set.Icc (-1 : ℝ) 1 → ℝ` and `ℝ → ℝ`, together with the
   normalized reciprocal bound `n ≤ 1 / c`, extremal `metricCodeMax` / `nonlinearKissingNumber`
   corollaries, and sharpness of `1 ≤ n` at `n = 0`.
2. The discrete-image generalization where `φ` is defined solely on the finite pairing set
   `{f_j(τ_k) : 1 ≤ j, k ≤ n}` and `φ(r) + c ≤ 0` is required only on off-diagonal pairings
   `{f_j(τ_k) : 1 ≤ j, k ≤ n, j ≠ k}`.

## Main declarations

* `Papers.arxiv_2411_05047.IsMetricCode.pfender_quad_bound`,
  `Papers.arxiv_2411_05047.IsMetricCode.pfender_bound`,
  `Papers.arxiv_2411_05047.IsMetricCode.pfender_bound_inv`,
  `Papers.arxiv_2411_05047.IsMetricCode.pfender_quad_bound_real`,
  `Papers.arxiv_2411_05047.IsMetricCode.pfender_bound_real`,
  `Papers.arxiv_2411_05047.IsMetricCode.pfender_bound_inv_real`: Functional DGSKLP upper bounds
  for `(n, θ)`-metric codes on `[-1, 1]` and `ℝ`.
* `Papers.arxiv_2411_05047.metricCodeMax_le_pfender_floor`,
  `Papers.arxiv_2411_05047.nonlinearKissingNumber_le_pfender_floor`,
  `Papers.arxiv_2411_05047.not_pfender_bound_zero`: extremal metric-code / kissing-number bounds
  and sharpness of `1 ≤ n` at `n = 0`.
* `Papers.arxiv_2411_05047.metricCodePairings`,
  `Papers.arxiv_2411_05047.metricCodeOffDiagPairings`,
  `Papers.arxiv_2411_05047.IsMetricCode.pfender_quad_bound_discrete`,
  `Papers.arxiv_2411_05047.IsMetricCode.pfender_bound_discrete`,
  `Papers.arxiv_2411_05047.IsMetricCode.pfender_bound_inv_discrete`,
  `Papers.arxiv_2411_05047.IsMetricCode.pfender_quad_bound_discrete_real`,
  `Papers.arxiv_2411_05047.IsMetricCode.pfender_bound_discrete_real`,
  `Papers.arxiv_2411_05047.IsMetricCode.pfender_bound_inv_discrete_real`,
  `Papers.arxiv_2411_05047.pfender_bound_from_discrete`: discrete-image generalization of the
  Functional DGSKLP bound.

## Source correspondence

Read against `CODES.tex` (`arXiv:2411.05047v2`), Section 2:
* Theorem 2.8 (lines 278–309): `IsMetricCode.pfender_quad_bound`,
  `IsMetricCode.pfender_bound`, `IsMetricCode.pfender_bound_inv`,
  `IsMetricCode.pfender_quad_bound_real`, `IsMetricCode.pfender_bound_real`,
  `IsMetricCode.pfender_bound_inv_real`, `metricCodeMax_le_pfender_floor`,
  `nonlinearKissingNumber_le_pfender_floor`, and `not_pfender_bound_zero`.
* Theorem 2.9 (discrete-image theorem, lines 311–329): `metricCodePairings`,
  `metricCodeOffDiagPairings`, `IsMetricCode.pfender_quad_bound_discrete`,
  `IsMetricCode.pfender_bound_discrete`, `IsMetricCode.pfender_bound_inv_discrete`,
  `IsMetricCode.pfender_quad_bound_discrete_real`, `IsMetricCode.pfender_bound_discrete_real`,
  `IsMetricCode.pfender_bound_inv_discrete_real`, and `pfender_bound_from_discrete`.

## Formalization Notes

Because Lean's `ℕ` includes `0` whereas `1 ≤ j ≤ n` in `CODES.tex` indexes nonempty tuples, the
unnormalized quotient bounds `(n : ℝ) ≤ (φ 1 + c) / c` carry `(hn : 1 ≤ n)` (certified necessary at
`n = 0` by `not_pfender_bound_zero`, and needed in the discrete-image domain so that
`1 ∈ metricCodePairings f τ`). The quadratic inequalities and the `ℝ → ℝ` / `[-1, 1] → ℝ` normalized
reciprocal bounds `(n : ℝ) ≤ 1 / c` hold for all `n : ℕ`.
-/

public section

namespace Papers.arxiv_2411_05047

open Finset

/-! ### 1. Functional DGSKLP Bound on `[-1, 1]` and `ℝ` -/

section IntervalPfenderBound

/-- **Functional DGSKLP quadratic inequality** (`Set.Icc (-1 : ℝ) 1 → ℝ` domain): for any
`(n, θ)`-metric code `(f, τ)` in `(M, m₀)` and any `φ : Set.Icc (-1 : ℝ) 1 → ℝ` and `c : ℝ`
satisfying `0 ≤ ∑ j, ∑ k, φ ⟨f j (τ k), _⟩` and `φ r + c ≤ 0` for all `r ∈ [-1, 1]` with
`r ≤ Real.cos θ`, shifting by `ψ r = φ r + c` yields `c * n ^ 2 ≤ n * (φ 1 + c)`. -/
theorem IsMetricCode.pfender_quad_bound {M : Type*} [MetricSpace M] {m₀ : M} {n : ℕ} {θ : ℝ}
    {f : Fin n → PointedLipschitzFun M m₀} {τ : Fin n → M}
    (hcode : IsMetricCode m₀ θ f τ) {φ : Set.Icc (-1 : ℝ) 1 → ℝ} {c : ℝ}
    (hsum : 0 ≤ ∑ j : Fin n, ∑ k : Fin n, φ ⟨f j (τ k), hcode.apply_mem_Icc j k⟩)
    (hneg : ∀ r : Set.Icc (-1 : ℝ) 1, (r : ℝ) ≤ Real.cos θ → φ r + c ≤ 0) :
    c * (n : ℝ) ^ 2 ≤ (n : ℝ) * (φ ⟨1, by norm_num⟩ + c) := by
  let ψ : Set.Icc (-1 : ℝ) 1 → ℝ := fun r ↦ φ r + c
  have hc_sum : c * (n : ℝ) ^ 2 = ∑ _j : Fin n, ∑ _k : Fin n, c := by
    simp [Finset.sum_const, nsmul_eq_mul]
    ring
  have hrow (j : Fin n) :
      ∑ k : Fin n, ψ ⟨f j (τ k), hcode.apply_mem_Icc j k⟩ ≤ φ ⟨1, by norm_num⟩ + c := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
    have hdiag : (⟨f j (τ j), hcode.apply_mem_Icc j j⟩ : Set.Icc (-1 : ℝ) 1) =
        ⟨1, by norm_num⟩ := Subtype.ext (hcode.apply_self j)
    have hoff : ∑ k ∈ Finset.univ.erase j, ψ ⟨f j (τ k), hcode.apply_mem_Icc j k⟩ ≤ 0 :=
      Finset.sum_nonpos fun k hk ↦
        hneg ⟨f j (τ k), hcode.apply_mem_Icc j k⟩
          (hcode.apply_le_cos (Finset.ne_of_mem_erase hk).symm)
    dsimp only [ψ] at hoff ⊢
    rw [hdiag]
    linarith
  calc c * (n : ℝ) ^ 2
      ≤ (∑ j : Fin n, ∑ k : Fin n, φ ⟨f j (τ k), hcode.apply_mem_Icc j k⟩) +
          c * (n : ℝ) ^ 2 := by linarith
    _ = (∑ j : Fin n, ∑ k : Fin n, φ ⟨f j (τ k), hcode.apply_mem_Icc j k⟩) +
          ∑ _j : Fin n, ∑ _k : Fin n, c := by rw [hc_sum]
    _ = ∑ j : Fin n, ∑ k : Fin n, ψ ⟨f j (τ k), hcode.apply_mem_Icc j k⟩ := by
          dsimp only [ψ]
          simp_rw [← Finset.sum_add_distrib]
    _ ≤ ∑ _j : Fin n, (φ ⟨1, by norm_num⟩ + c) := Finset.sum_le_sum fun j _ ↦ hrow j
    _ = (n : ℝ) * (φ ⟨1, by norm_num⟩ + c) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **Functional Delsarte-Goethals-Seidel-Kabatianskii-Levenshtein-Pfender Bound**
(`Set.Icc (-1 : ℝ) 1 → ℝ` domain): for any `(n, θ)`-metric code `(f, τ)` in `(M, m₀)` with
`1 ≤ n`, any `0 < c`, and any `φ : Set.Icc (-1 : ℝ) 1 → ℝ` satisfying
`0 ≤ ∑ j, ∑ k, φ ⟨f j (τ k), _⟩` and `φ r + c ≤ 0` for all `r ∈ [-1, 1]` with `r ≤ Real.cos θ`,
one has `(n : ℝ) ≤ (φ 1 + c) / c`. -/
theorem IsMetricCode.pfender_bound {M : Type*} [MetricSpace M] {m₀ : M} {n : ℕ} {θ : ℝ}
    {f : Fin n → PointedLipschitzFun M m₀} {τ : Fin n → M}
    (hcode : IsMetricCode m₀ θ f τ) (hn : 1 ≤ n) {φ : Set.Icc (-1 : ℝ) 1 → ℝ} {c : ℝ}
    (hc : 0 < c)
    (hsum : 0 ≤ ∑ j : Fin n, ∑ k : Fin n, φ ⟨f j (τ k), hcode.apply_mem_Icc j k⟩)
    (hneg : ∀ r : Set.Icc (-1 : ℝ) 1, (r : ℝ) ≤ Real.cos θ → φ r + c ≤ 0) :
    (n : ℝ) ≤ (φ ⟨1, by norm_num⟩ + c) / c := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hquad := hcode.pfender_quad_bound hsum hneg
  rw [le_div_iff₀ hc]
  nlinarith

/-- **Normalized reciprocal Functional DGSKLP Bound** (`Set.Icc (-1 : ℝ) 1 → ℝ` domain): if in
addition `φ 1 + c ≤ 1`, then `(n : ℝ) ≤ 1 / c` for every `n : ℕ`. -/
theorem IsMetricCode.pfender_bound_inv {M : Type*} [MetricSpace M] {m₀ : M} {n : ℕ} {θ : ℝ}
    {f : Fin n → PointedLipschitzFun M m₀} {τ : Fin n → M}
    (hcode : IsMetricCode m₀ θ f τ) {φ : Set.Icc (-1 : ℝ) 1 → ℝ} {c : ℝ}
    (hc : 0 < c)
    (hsum : 0 ≤ ∑ j : Fin n, ∑ k : Fin n, φ ⟨f j (τ k), hcode.apply_mem_Icc j k⟩)
    (hneg : ∀ r : Set.Icc (-1 : ℝ) 1, (r : ℝ) ≤ Real.cos θ → φ r + c ≤ 0)
    (hle : φ ⟨1, by norm_num⟩ + c ≤ 1) :
    (n : ℝ) ≤ 1 / c := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using (one_div_pos.mpr hc).le
  · exact (hcode.pfender_bound hn hc hsum hneg).trans (div_le_div_of_nonneg_right hle hc.le)

/-- **Functional DGSKLP quadratic inequality** (`ℝ → ℝ` domain): if `0 ≤ ∑ j, ∑ k, φ (f j (τ k))`
and `φ r + c ≤ 0` for all `r ∈ [-1, Real.cos θ]`, then `c * n ^ 2 ≤ n * (φ 1 + c)`. -/
theorem IsMetricCode.pfender_quad_bound_real {M : Type*} [MetricSpace M] {m₀ : M} {n : ℕ} {θ : ℝ}
    {f : Fin n → PointedLipschitzFun M m₀} {τ : Fin n → M}
    (hcode : IsMetricCode m₀ θ f τ) {φ : ℝ → ℝ} {c : ℝ}
    (hsum : 0 ≤ ∑ j : Fin n, ∑ k : Fin n, φ (f j (τ k)))
    (hneg : ∀ r ∈ Set.Icc (-1 : ℝ) (Real.cos θ), φ r + c ≤ 0) :
    c * (n : ℝ) ^ 2 ≤ (n : ℝ) * (φ 1 + c) :=
  hcode.pfender_quad_bound (φ := fun r ↦ φ r.1) hsum fun r hr ↦ hneg r.1 ⟨r.2.1, hr⟩

/-- **Functional Delsarte-Goethals-Seidel-Kabatianskii-Levenshtein-Pfender Bound** (`ℝ → ℝ`
domain): for `1 ≤ n` and `0 < c`, if `0 ≤ ∑ j, ∑ k, φ (f j (τ k))` and `φ r + c ≤ 0` for all
`r ∈ [-1, Real.cos θ]`, then `(n : ℝ) ≤ (φ 1 + c) / c`. -/
theorem IsMetricCode.pfender_bound_real {M : Type*} [MetricSpace M] {m₀ : M} {n : ℕ} {θ : ℝ}
    {f : Fin n → PointedLipschitzFun M m₀} {τ : Fin n → M}
    (hcode : IsMetricCode m₀ θ f τ) (hn : 1 ≤ n) {φ : ℝ → ℝ} {c : ℝ}
    (hc : 0 < c)
    (hsum : 0 ≤ ∑ j : Fin n, ∑ k : Fin n, φ (f j (τ k)))
    (hneg : ∀ r ∈ Set.Icc (-1 : ℝ) (Real.cos θ), φ r + c ≤ 0) :
    (n : ℝ) ≤ (φ 1 + c) / c :=
  hcode.pfender_bound hn hc (φ := fun r ↦ φ r.1) hsum fun r hr ↦ hneg r.1 ⟨r.2.1, hr⟩

/-- **Normalized reciprocal Functional DGSKLP Bound** (`ℝ → ℝ` domain): if additionally
`φ 1 + c ≤ 1`, then `(n : ℝ) ≤ 1 / c` for every `n : ℕ`. -/
theorem IsMetricCode.pfender_bound_inv_real {M : Type*} [MetricSpace M] {m₀ : M} {n : ℕ} {θ : ℝ}
    {f : Fin n → PointedLipschitzFun M m₀} {τ : Fin n → M}
    (hcode : IsMetricCode m₀ θ f τ) {φ : ℝ → ℝ} {c : ℝ}
    (hc : 0 < c)
    (hsum : 0 ≤ ∑ j : Fin n, ∑ k : Fin n, φ (f j (τ k)))
    (hneg : ∀ r ∈ Set.Icc (-1 : ℝ) (Real.cos θ), φ r + c ≤ 0)
    (hle : φ 1 + c ≤ 1) :
    (n : ℝ) ≤ 1 / c :=
  hcode.pfender_bound_inv hc (φ := fun r ↦ φ r.1) hsum (fun r hr ↦ hneg r.1 ⟨r.2.1, hr⟩) hle

/-- Extremal metric-code cardinality bound induced by a kernel `φ : ℝ → ℝ` with nonnegative
double sums across all `(n, θ)`-metric codes in `(M, m₀)`. -/
theorem metricCodeMax_le_pfender_floor {M : Type*} [MetricSpace M] {m₀ : M} {θ : ℝ}
    {φ : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hsum : ∀ {n : ℕ} {f : Fin n → PointedLipschitzFun M m₀} {τ : Fin n → M},
      IsMetricCode m₀ θ f τ → 0 ≤ ∑ j : Fin n, ∑ k : Fin n, φ (f j (τ k)))
    (hneg : ∀ r ∈ Set.Icc (-1 : ℝ) (Real.cos θ), φ r + c ≤ 0) :
    metricCodeMax M m₀ θ ≤ Nat.floor ((φ 1 + c) / c) := by
  refine metricCodeMax_le fun n ⟨f, τ, hcode⟩ ↦ ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Nat.zero_le _
  · exact Nat.le_floor (hcode.pfender_bound_real hn hc (hsum hcode) hneg)

/-- Extremal nonlinear kissing number bound (`θ = π / 3`) induced by a kernel `φ : ℝ → ℝ`. -/
theorem nonlinearKissingNumber_le_pfender_floor {M : Type*} [MetricSpace M] {m₀ : M}
    {φ : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hsum : ∀ {n : ℕ} {f : Fin n → PointedLipschitzFun M m₀} {τ : Fin n → M},
      IsMetricCode m₀ (Real.pi / 3) f τ → 0 ≤ ∑ j : Fin n, ∑ k : Fin n, φ (f j (τ k)))
    (hneg : ∀ r ∈ Set.Icc (-1 : ℝ) (1 / 2), φ r + c ≤ 0) :
    nonlinearKissingNumber M m₀ ≤ Nat.floor ((φ 1 + c) / c) := by
  rw [nonlinearKissingNumber_def]
  refine metricCodeMax_le_pfender_floor hc hsum ?_
  rwa [Real.cos_pi_div_three]

/-- Sharpness of `1 ≤ n` in the unnormalized bound `(n : ℝ) ≤ (φ 1 + c) / c`: at `n = 0` on
`(ℝ, 0)`, the constant function `φ = -2` with `c = 1` satisfies `IsMetricCode`, `0 < c`, the
double-sum nonnegativity `0 ≤ 0`, and `φ r + c = -1 ≤ 0` on `[-1, 1]`, while
`(φ 1 + c) / c = -1 < 0`. -/
theorem not_pfender_bound_zero :
    let f : Fin 0 → PointedLipschitzFun ℝ 0 := Fin.elim0
    let τ : Fin 0 → ℝ := Fin.elim0
    let φ : Set.Icc (-1 : ℝ) 1 → ℝ := fun _ ↦ -2
    let c : ℝ := 1
    ∃ hcode : IsMetricCode 0 (Real.pi / 3) f τ,
      0 < c ∧
      (0 ≤ ∑ j : Fin 0, ∑ k : Fin 0, φ ⟨f j (τ k), hcode.apply_mem_Icc j k⟩) ∧
      (∀ r : Set.Icc (-1 : ℝ) 1, (r : ℝ) ≤ Real.cos (Real.pi / 3) → φ r + c ≤ 0) ∧
      ¬ ((0 : ℝ) ≤ (φ ⟨1, by norm_num⟩ + c) / c) := by
  dsimp only
  refine ⟨⟨fun j ↦ j.elim0, fun j ↦ j.elim0, fun j ↦ j.elim0, fun j ↦ j.elim0⟩,
    zero_lt_one, by simp, fun _ _ ↦ by norm_num, by norm_num⟩

end IntervalPfenderBound

/-! ### 2. Discrete-Image Generalization on `{f_j(τ_k) : 1 ≤ j, k ≤ n}` -/

section DiscretePfenderBound

/-- The finite pairing image `{f j (τ k) : j, k ∈ Fin n} ⊆ ℝ` of a pair `(f, τ)` in a pointed
metric space `(M, m₀)`. -/
@[expose]
def metricCodePairings {M : Type*} [MetricSpace M] {m₀ : M} {n : ℕ}
    (f : Fin n → PointedLipschitzFun M m₀) (τ : Fin n → M) : Set ℝ :=
  {r : ℝ | ∃ j k : Fin n, f j (τ k) = r}

/-- Definitional unfolding of `metricCodePairings`. -/
theorem metricCodePairings_def {M : Type*} [MetricSpace M] {m₀ : M} {n : ℕ}
    (f : Fin n → PointedLipschitzFun M m₀) (τ : Fin n → M) :
    metricCodePairings f τ = {r : ℝ | ∃ j k : Fin n, f j (τ k) = r} := rfl

@[simp, grind =]
theorem mem_metricCodePairings_iff {M : Type*} [MetricSpace M] {m₀ : M} {n : ℕ}
    {f : Fin n → PointedLipschitzFun M m₀} {τ : Fin n → M} {r : ℝ} :
    r ∈ metricCodePairings f τ ↔ ∃ j k : Fin n, f j (τ k) = r :=
  Iff.rfl

/-- Every evaluation `f j (τ k)` belongs to `metricCodePairings f τ`. -/
theorem apply_mem_metricCodePairings {M : Type*} [MetricSpace M] {m₀ : M} {n : ℕ}
    (f : Fin n → PointedLipschitzFun M m₀) (τ : Fin n → M) (j k : Fin n) :
    f j (τ k) ∈ metricCodePairings f τ :=
  ⟨j, k, rfl⟩

/-- For any `(n, θ)`-metric code `(f, τ)` with `1 ≤ n`, the diagonal value `1` lies in
`metricCodePairings f τ`. -/
theorem IsMetricCode.one_mem_pairings {M : Type*} [MetricSpace M] {m₀ : M} {n : ℕ} {θ : ℝ}
    {f : Fin n → PointedLipschitzFun M m₀} {τ : Fin n → M}
    (hcode : IsMetricCode m₀ θ f τ) (hn : 1 ≤ n) :
    (1 : ℝ) ∈ metricCodePairings f τ :=
  ⟨⟨0, hn⟩, ⟨0, hn⟩, hcode.apply_self ⟨0, hn⟩⟩

/-- Every value in `metricCodePairings f τ` for an `(n, θ)`-metric code lies in `[-1, 1]`. -/
theorem IsMetricCode.pairings_subset_Icc {M : Type*} [MetricSpace M] {m₀ : M} {n : ℕ} {θ : ℝ}
    {f : Fin n → PointedLipschitzFun M m₀} {τ : Fin n → M}
    (hcode : IsMetricCode m₀ θ f τ) :
    metricCodePairings f τ ⊆ Set.Icc (-1 : ℝ) 1 := by
  rintro r ⟨j, k, rfl⟩
  exact hcode.apply_mem_Icc j k

/-- The off-diagonal pairing image `{f j (τ k) : j, k ∈ Fin n, j ≠ k} ⊆ ℝ` of `(f, τ)`. -/
@[expose]
def metricCodeOffDiagPairings {M : Type*} [MetricSpace M] {m₀ : M} {n : ℕ}
    (f : Fin n → PointedLipschitzFun M m₀) (τ : Fin n → M) : Set ℝ :=
  {r : ℝ | ∃ j k : Fin n, j ≠ k ∧ f j (τ k) = r}

/-- Definitional unfolding of `metricCodeOffDiagPairings`. -/
theorem metricCodeOffDiagPairings_def {M : Type*} [MetricSpace M] {m₀ : M} {n : ℕ}
    (f : Fin n → PointedLipschitzFun M m₀) (τ : Fin n → M) :
    metricCodeOffDiagPairings f τ = {r : ℝ | ∃ j k : Fin n, j ≠ k ∧ f j (τ k) = r} := rfl

@[simp, grind =]
theorem mem_metricCodeOffDiagPairings_iff {M : Type*} [MetricSpace M] {m₀ : M} {n : ℕ}
    {f : Fin n → PointedLipschitzFun M m₀} {τ : Fin n → M} {r : ℝ} :
    r ∈ metricCodeOffDiagPairings f τ ↔ ∃ j k : Fin n, j ≠ k ∧ f j (τ k) = r :=
  Iff.rfl

/-- Every off-diagonal evaluation `f j (τ k)` (`j ≠ k`) belongs to
`metricCodeOffDiagPairings f τ`. -/
theorem apply_mem_metricCodeOffDiagPairings {M : Type*} [MetricSpace M] {m₀ : M} {n : ℕ}
    (f : Fin n → PointedLipschitzFun M m₀) (τ : Fin n → M) {j k : Fin n} (hjk : j ≠ k) :
    f j (τ k) ∈ metricCodeOffDiagPairings f τ :=
  ⟨j, k, hjk, rfl⟩

/-- `metricCodeOffDiagPairings f τ` is contained in `metricCodePairings f τ`. -/
theorem metricCodeOffDiagPairings_subset_pairings {M : Type*} [MetricSpace M] {m₀ : M} {n : ℕ}
    (f : Fin n → PointedLipschitzFun M m₀) (τ : Fin n → M) :
    metricCodeOffDiagPairings f τ ⊆ metricCodePairings f τ := by
  rintro r ⟨j, k, _, rfl⟩
  exact ⟨j, k, rfl⟩

/-- Every off-diagonal pairing of an `(n, θ)`-metric code lies in `[-1, Real.cos θ]`. -/
theorem IsMetricCode.offDiagPairings_subset_Icc_cos {M : Type*} [MetricSpace M] {m₀ : M} {n : ℕ}
    {θ : ℝ} {f : Fin n → PointedLipschitzFun M m₀} {τ : Fin n → M}
    (hcode : IsMetricCode m₀ θ f τ) :
    metricCodeOffDiagPairings f τ ⊆ Set.Icc (-1 : ℝ) (Real.cos θ) := by
  rintro r ⟨j, k, hjk, rfl⟩
  exact hcode.apply_mem_Icc_cos hjk

/-- **Discrete-image Functional DGSKLP quadratic inequality** (`metricCodePairings f τ → ℝ`
domain): for `1 ≤ n`, if `φ : metricCodePairings f τ → ℝ` satisfies
`0 ≤ ∑ j, ∑ k, φ ⟨f j (τ k), _⟩` and `φ r + c ≤ 0` on `metricCodeOffDiagPairings f τ`, then
`c * n ^ 2 ≤ n * (φ 1 + c)`. -/
theorem IsMetricCode.pfender_quad_bound_discrete {M : Type*} [MetricSpace M] {m₀ : M} {n : ℕ}
    {θ : ℝ} {f : Fin n → PointedLipschitzFun M m₀} {τ : Fin n → M}
    (hcode : IsMetricCode m₀ θ f τ) (hn : 1 ≤ n)
    {φ : metricCodePairings f τ → ℝ} {c : ℝ}
    (hsum : 0 ≤ ∑ j : Fin n, ∑ k : Fin n,
      φ ⟨f j (τ k), apply_mem_metricCodePairings f τ j k⟩)
    (hneg : ∀ r : metricCodePairings f τ,
      (r : ℝ) ∈ metricCodeOffDiagPairings f τ → φ r + c ≤ 0) :
    c * (n : ℝ) ^ 2 ≤ (n : ℝ) * (φ ⟨1, hcode.one_mem_pairings hn⟩ + c) := by
  let ψ : metricCodePairings f τ → ℝ := fun r ↦ φ r + c
  have hc_sum : c * (n : ℝ) ^ 2 = ∑ _j : Fin n, ∑ _k : Fin n, c := by
    simp [Finset.sum_const, nsmul_eq_mul]
    ring
  have hrow (j : Fin n) :
      ∑ k : Fin n, ψ ⟨f j (τ k), apply_mem_metricCodePairings f τ j k⟩ ≤
        φ ⟨1, hcode.one_mem_pairings hn⟩ + c := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
    have hdiag : (⟨f j (τ j), apply_mem_metricCodePairings f τ j j⟩ : metricCodePairings f τ) =
        ⟨1, hcode.one_mem_pairings hn⟩ := Subtype.ext (hcode.apply_self j)
    have hoff : ∑ k ∈ Finset.univ.erase j,
        ψ ⟨f j (τ k), apply_mem_metricCodePairings f τ j k⟩ ≤ 0 :=
      Finset.sum_nonpos fun k hk ↦
        hneg ⟨f j (τ k), apply_mem_metricCodePairings f τ j k⟩
          (apply_mem_metricCodeOffDiagPairings f τ (Finset.ne_of_mem_erase hk).symm)
    dsimp only [ψ] at hoff ⊢
    rw [hdiag]
    linarith
  calc c * (n : ℝ) ^ 2
      ≤ (∑ j : Fin n, ∑ k : Fin n, φ ⟨f j (τ k), apply_mem_metricCodePairings f τ j k⟩) +
          c * (n : ℝ) ^ 2 := by linarith
    _ = (∑ j : Fin n, ∑ k : Fin n, φ ⟨f j (τ k), apply_mem_metricCodePairings f τ j k⟩) +
          ∑ _j : Fin n, ∑ _k : Fin n, c := by rw [hc_sum]
    _ = ∑ j : Fin n, ∑ k : Fin n, ψ ⟨f j (τ k), apply_mem_metricCodePairings f τ j k⟩ := by
          dsimp only [ψ]
          simp_rw [← Finset.sum_add_distrib]
    _ ≤ ∑ _j : Fin n, (φ ⟨1, hcode.one_mem_pairings hn⟩ + c) :=
          Finset.sum_le_sum fun j _ ↦ hrow j
    _ = (n : ℝ) * (φ ⟨1, hcode.one_mem_pairings hn⟩ + c) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **Discrete-image Functional DGSKLP Bound** (`metricCodePairings f τ → ℝ` domain): for any
`(n, θ)`-metric code `(f, τ)` with `1 ≤ n`, any `0 < c`, and any
`φ : metricCodePairings f τ → ℝ` satisfying `0 ≤ ∑ j, ∑ k, φ ⟨f j (τ k), _⟩` and `φ r + c ≤ 0`
for all `r ∈ metricCodeOffDiagPairings f τ`, one has `(n : ℝ) ≤ (φ 1 + c) / c`. -/
theorem IsMetricCode.pfender_bound_discrete {M : Type*} [MetricSpace M] {m₀ : M} {n : ℕ}
    {θ : ℝ} {f : Fin n → PointedLipschitzFun M m₀} {τ : Fin n → M}
    (hcode : IsMetricCode m₀ θ f τ) (hn : 1 ≤ n)
    {φ : metricCodePairings f τ → ℝ} {c : ℝ} (hc : 0 < c)
    (hsum : 0 ≤ ∑ j : Fin n, ∑ k : Fin n,
      φ ⟨f j (τ k), apply_mem_metricCodePairings f τ j k⟩)
    (hneg : ∀ r : metricCodePairings f τ,
      (r : ℝ) ∈ metricCodeOffDiagPairings f τ → φ r + c ≤ 0) :
    (n : ℝ) ≤ (φ ⟨1, hcode.one_mem_pairings hn⟩ + c) / c := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hquad := hcode.pfender_quad_bound_discrete hn hsum hneg
  rw [le_div_iff₀ hc]
  nlinarith

/-- **Normalized reciprocal discrete-image Functional DGSKLP Bound**
(`metricCodePairings f τ → ℝ` domain): if additionally `φ 1 + c ≤ 1`, then `(n : ℝ) ≤ 1 / c`. -/
theorem IsMetricCode.pfender_bound_inv_discrete {M : Type*} [MetricSpace M] {m₀ : M} {n : ℕ}
    {θ : ℝ} {f : Fin n → PointedLipschitzFun M m₀} {τ : Fin n → M}
    (hcode : IsMetricCode m₀ θ f τ) (hn : 1 ≤ n)
    {φ : metricCodePairings f τ → ℝ} {c : ℝ} (hc : 0 < c)
    (hsum : 0 ≤ ∑ j : Fin n, ∑ k : Fin n,
      φ ⟨f j (τ k), apply_mem_metricCodePairings f τ j k⟩)
    (hneg : ∀ r : metricCodePairings f τ,
      (r : ℝ) ∈ metricCodeOffDiagPairings f τ → φ r + c ≤ 0)
    (hle : φ ⟨1, hcode.one_mem_pairings hn⟩ + c ≤ 1) :
    (n : ℝ) ≤ 1 / c :=
  (hcode.pfender_bound_discrete hn hc hsum hneg).trans (div_le_div_of_nonneg_right hle hc.le)

/-- **Discrete-image Functional DGSKLP quadratic inequality** (`ℝ → ℝ` domain, valid for all
`n : ℕ`): if `0 ≤ ∑ j, ∑ k, φ (f j (τ k))` and `φ r + c ≤ 0` for all
`r ∈ metricCodeOffDiagPairings f τ`, then `c * n ^ 2 ≤ n * (φ 1 + c)`. -/
theorem IsMetricCode.pfender_quad_bound_discrete_real {M : Type*} [MetricSpace M] {m₀ : M}
    {n : ℕ} {θ : ℝ} {f : Fin n → PointedLipschitzFun M m₀} {τ : Fin n → M}
    (hcode : IsMetricCode m₀ θ f τ) {φ : ℝ → ℝ} {c : ℝ}
    (hsum : 0 ≤ ∑ j : Fin n, ∑ k : Fin n, φ (f j (τ k)))
    (hneg : ∀ r ∈ metricCodeOffDiagPairings f τ, φ r + c ≤ 0) :
    c * (n : ℝ) ^ 2 ≤ (n : ℝ) * (φ 1 + c) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact hcode.pfender_quad_bound_discrete hn (φ := fun r ↦ φ r.1) hsum fun r hr ↦ hneg r.1 hr

/-- **Discrete-image Functional DGSKLP Bound** (`ℝ → ℝ` domain): for `1 ≤ n` and `0 < c`, if
`0 ≤ ∑ j, ∑ k, φ (f j (τ k))` and `φ r + c ≤ 0` for all `r ∈ metricCodeOffDiagPairings f τ`, then
`(n : ℝ) ≤ (φ 1 + c) / c`. -/
theorem IsMetricCode.pfender_bound_discrete_real {M : Type*} [MetricSpace M] {m₀ : M} {n : ℕ}
    {θ : ℝ} {f : Fin n → PointedLipschitzFun M m₀} {τ : Fin n → M}
    (hcode : IsMetricCode m₀ θ f τ) (hn : 1 ≤ n) {φ : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hsum : 0 ≤ ∑ j : Fin n, ∑ k : Fin n, φ (f j (τ k)))
    (hneg : ∀ r ∈ metricCodeOffDiagPairings f τ, φ r + c ≤ 0) :
    (n : ℝ) ≤ (φ 1 + c) / c :=
  hcode.pfender_bound_discrete hn hc (φ := fun r ↦ φ r.1) hsum fun r hr ↦ hneg r.1 hr

/-- **Normalized reciprocal discrete-image Functional DGSKLP Bound** (`ℝ → ℝ` domain, valid for
all `n : ℕ`): if additionally `φ 1 + c ≤ 1`, then `(n : ℝ) ≤ 1 / c`. -/
theorem IsMetricCode.pfender_bound_inv_discrete_real {M : Type*} [MetricSpace M] {m₀ : M}
    {n : ℕ} {θ : ℝ} {f : Fin n → PointedLipschitzFun M m₀} {τ : Fin n → M}
    (hcode : IsMetricCode m₀ θ f τ) {φ : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hsum : 0 ≤ ∑ j : Fin n, ∑ k : Fin n, φ (f j (τ k)))
    (hneg : ∀ r ∈ metricCodeOffDiagPairings f τ, φ r + c ≤ 0)
    (hle : φ 1 + c ≤ 1) :
    (n : ℝ) ≤ 1 / c := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using (one_div_pos.mpr hc).le
  · exact hcode.pfender_bound_inv_discrete hn hc (φ := fun r ↦ φ r.1) hsum
      (fun r hr ↦ hneg r.1 hr) hle

/-- Derivation of the interval-domain Functional DGSKLP bound directly from the discrete-image
theorem by restricting `φ : Set.Icc (-1 : ℝ) 1 → ℝ` along `hcode.pairings_subset_Icc`. -/
theorem pfender_bound_from_discrete {M : Type*} [MetricSpace M] {m₀ : M} {n : ℕ} {θ : ℝ}
    {f : Fin n → PointedLipschitzFun M m₀} {τ : Fin n → M}
    (hcode : IsMetricCode m₀ θ f τ) (hn : 1 ≤ n) {φ : Set.Icc (-1 : ℝ) 1 → ℝ} {c : ℝ}
    (hc : 0 < c)
    (hsum : 0 ≤ ∑ j : Fin n, ∑ k : Fin n, φ ⟨f j (τ k), hcode.apply_mem_Icc j k⟩)
    (hneg : ∀ r : Set.Icc (-1 : ℝ) 1, (r : ℝ) ≤ Real.cos θ → φ r + c ≤ 0) :
    (n : ℝ) ≤ (φ ⟨1, by norm_num⟩ + c) / c :=
  hcode.pfender_bound_discrete hn hc
    (φ := fun r ↦ φ ⟨r.1, hcode.pairings_subset_Icc r.2⟩) hsum
    fun r hr ↦ hneg ⟨r.1, hcode.pairings_subset_Icc r.2⟩
      (hcode.offDiagPairings_subset_Icc_cos hr).2

end DiscretePfenderBound

end Papers.arxiv_2411_05047
