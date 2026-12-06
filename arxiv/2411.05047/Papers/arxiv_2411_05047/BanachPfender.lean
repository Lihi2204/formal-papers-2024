module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Mahesh Krishna, "Functional
   Delsarte-Goethals-Seidel-Kabatianskii-Levenshtein-Pfender Bound", arXiv:2411.05047 (v1),
   https://arxiv.org/abs/2411.05047v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_05047.FunctionalCode
public import Papers.arxiv_2411_05047.PfenderBound

/-!
# Banach-Space Functional DGSKLP Bounds and Non-Hilbert Tightness Witnesses

This module specializes the nonlinear Functional
Delsarte-Goethals-Seidel-Kabatianskii-Levenshtein-Pfender bounds of `PfenderBound.lean` to
`(n, θ)`-functional codes in real normed and Banach spaces, recovers Pfender's Euclidean spherical
code bound via the Riesz representation equivalence of `FunctionalCode.lean`, and constructs an
explicit family of `(2 * d, π / 2)`-functional codes in the non-Hilbert Banach spaces `Fin d → ℝ`
(`ℓ^∞(Fin d)` for `2 ≤ d`) that simultaneously satisfy all hypotheses of both the interval and
discrete-image bounds and achieve exact equality `2 * d = (φ 1 + c) / c = 1 / c`.

## Main declarations

* `Papers.arxiv_2411_05047.IsFunctionalCode.pfender_quad_bound`,
  `Papers.arxiv_2411_05047.IsFunctionalCode.pfender_bound`,
  `Papers.arxiv_2411_05047.IsFunctionalCode.pfender_bound_inv`,
  `Papers.arxiv_2411_05047.IsFunctionalCode.pfender_quad_bound_real`,
  `Papers.arxiv_2411_05047.IsFunctionalCode.pfender_bound_real`,
  `Papers.arxiv_2411_05047.IsFunctionalCode.pfender_bound_inv_real`: interval Functional DGSKLP
  bounds for `(n, θ)`-functional codes in real normed and Banach spaces.
* `Papers.arxiv_2411_05047.functionalCodePairings`,
  `Papers.arxiv_2411_05047.functionalCodeOffDiagPairings`,
  `Papers.arxiv_2411_05047.IsFunctionalCode.pfender_bound_discrete`,
  `Papers.arxiv_2411_05047.IsFunctionalCode.pfender_bound_inv_discrete`,
  `Papers.arxiv_2411_05047.IsFunctionalCode.pfender_bound_discrete_real`,
  `Papers.arxiv_2411_05047.IsFunctionalCode.pfender_bound_inv_discrete_real`: discrete-image
  Functional DGSKLP bounds for `(n, θ)`-functional codes.
* `Papers.arxiv_2411_05047.functionalCodeMax_le_pfender_floor`,
  `Papers.arxiv_2411_05047.functionalKissingNumber_le_pfender_floor`,
  `Papers.arxiv_2411_05047.pfender_euclidean_from_functional`: extremal functional-code /
  kissing-number bounds and recovery of Pfender's Euclidean spherical code bound.
* `Papers.arxiv_2411_05047.linfty_not_parallelogram`,
  `Papers.arxiv_2411_05047.linftyCrossVec`,
  `Papers.arxiv_2411_05047.linftyCrossDual`,
  `Papers.arxiv_2411_05047.isFunctionalCode_linftyCross`,
  `Papers.arxiv_2411_05047.isMetricCode_linftyCross`,
  `Papers.arxiv_2411_05047.linftyPfenderKernel`,
  `Papers.arxiv_2411_05047.linftyCross_pfender_sharp`: non-Hilbert Banach space (`ℓ^∞(Fin d)`,
  `2 ≤ d`) joint non-vacuity and exact tightness witnesses.

## Source correspondence

Read against `CODES.tex` (`arXiv:2411.05047v1`), Section 1 (Theorem 1.4) and Section 2
(Definition 2.2, Theorem 2.8, and Theorem 2.9, lines 311–329).

## Formalization Notes

As in `PfenderBound.lean`, the unnormalized quotient bounds `(n : ℝ) ≤ (φ 1 + c) / c` carry
`(hn : 1 ≤ n)` (certified necessary at `n = 0` by `not_pfender_bound_zero`), and the
discrete-image bounds over `functionalCodePairings f τ` also carry `1 ≤ n` so that
`1 ∈ functionalCodePairings f τ`. The quadratic bounds and the normalized reciprocal bounds on
`[-1, 1]` and `ℝ` hold for all `n : ℕ`.
-/

public section

namespace Papers.arxiv_2411_05047

open Finset
open scoped RealInnerProductSpace

/-! ### 1. Banach and Normed-Space Functional Code Bounds -/

section FunctionalPfenderBound

/-- **Functional DGSKLP quadratic inequality** for `(n, θ)`-functional codes in real normed
spaces (`Set.Icc (-1 : ℝ) 1 → ℝ` domain). -/
theorem IsFunctionalCode.pfender_quad_bound {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {n : ℕ} {θ : ℝ} {f : Fin n → StrongDual ℝ X} {τ : Fin n → X}
    (hcode : IsFunctionalCode θ f τ) {φ : Set.Icc (-1 : ℝ) 1 → ℝ} {c : ℝ}
    (hsum : 0 ≤ ∑ j : Fin n, ∑ k : Fin n, φ ⟨f j (τ k), hcode.apply_mem_Icc j k⟩)
    (hneg : ∀ r : Set.Icc (-1 : ℝ) 1, (r : ℝ) ≤ Real.cos θ → φ r + c ≤ 0) :
    c * (n : ℝ) ^ 2 ≤ (n : ℝ) * (φ ⟨1, by norm_num⟩ + c) :=
  hcode.isMetricCode.pfender_quad_bound hsum hneg

/-- **Functional DGSKLP Bound** for `(n, θ)`-functional codes in real normed and Banach spaces
(`Set.Icc (-1 : ℝ) 1 → ℝ` domain). -/
theorem IsFunctionalCode.pfender_bound {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {n : ℕ} {θ : ℝ} {f : Fin n → StrongDual ℝ X} {τ : Fin n → X}
    (hcode : IsFunctionalCode θ f τ) (hn : 1 ≤ n) {φ : Set.Icc (-1 : ℝ) 1 → ℝ} {c : ℝ}
    (hc : 0 < c)
    (hsum : 0 ≤ ∑ j : Fin n, ∑ k : Fin n, φ ⟨f j (τ k), hcode.apply_mem_Icc j k⟩)
    (hneg : ∀ r : Set.Icc (-1 : ℝ) 1, (r : ℝ) ≤ Real.cos θ → φ r + c ≤ 0) :
    (n : ℝ) ≤ (φ ⟨1, by norm_num⟩ + c) / c :=
  hcode.isMetricCode.pfender_bound hn hc hsum hneg

/-- **Normalized reciprocal Functional DGSKLP Bound** for `(n, θ)`-functional codes in real
normed and Banach spaces (`Set.Icc (-1 : ℝ) 1 → ℝ` domain). -/
theorem IsFunctionalCode.pfender_bound_inv {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {n : ℕ} {θ : ℝ} {f : Fin n → StrongDual ℝ X} {τ : Fin n → X}
    (hcode : IsFunctionalCode θ f τ) {φ : Set.Icc (-1 : ℝ) 1 → ℝ} {c : ℝ}
    (hc : 0 < c)
    (hsum : 0 ≤ ∑ j : Fin n, ∑ k : Fin n, φ ⟨f j (τ k), hcode.apply_mem_Icc j k⟩)
    (hneg : ∀ r : Set.Icc (-1 : ℝ) 1, (r : ℝ) ≤ Real.cos θ → φ r + c ≤ 0)
    (hle : φ ⟨1, by norm_num⟩ + c ≤ 1) :
    (n : ℝ) ≤ 1 / c :=
  hcode.isMetricCode.pfender_bound_inv hc hsum hneg hle

/-- **Functional DGSKLP quadratic inequality** for `(n, θ)`-functional codes (`ℝ → ℝ` domain). -/
theorem IsFunctionalCode.pfender_quad_bound_real {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {n : ℕ} {θ : ℝ} {f : Fin n → StrongDual ℝ X} {τ : Fin n → X}
    (hcode : IsFunctionalCode θ f τ) {φ : ℝ → ℝ} {c : ℝ}
    (hsum : 0 ≤ ∑ j : Fin n, ∑ k : Fin n, φ (f j (τ k)))
    (hneg : ∀ r ∈ Set.Icc (-1 : ℝ) (Real.cos θ), φ r + c ≤ 0) :
    c * (n : ℝ) ^ 2 ≤ (n : ℝ) * (φ 1 + c) :=
  hcode.isMetricCode.pfender_quad_bound_real hsum hneg

/-- **Functional DGSKLP Bound** for `(n, θ)`-functional codes in real normed and Banach spaces
(`ℝ → ℝ` domain). -/
theorem IsFunctionalCode.pfender_bound_real {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {n : ℕ} {θ : ℝ} {f : Fin n → StrongDual ℝ X} {τ : Fin n → X}
    (hcode : IsFunctionalCode θ f τ) (hn : 1 ≤ n) {φ : ℝ → ℝ} {c : ℝ}
    (hc : 0 < c)
    (hsum : 0 ≤ ∑ j : Fin n, ∑ k : Fin n, φ (f j (τ k)))
    (hneg : ∀ r ∈ Set.Icc (-1 : ℝ) (Real.cos θ), φ r + c ≤ 0) :
    (n : ℝ) ≤ (φ 1 + c) / c :=
  hcode.isMetricCode.pfender_bound_real hn hc hsum hneg

/-- **Normalized reciprocal Functional DGSKLP Bound** for `(n, θ)`-functional codes (`ℝ → ℝ`
domain). -/
theorem IsFunctionalCode.pfender_bound_inv_real {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {n : ℕ} {θ : ℝ} {f : Fin n → StrongDual ℝ X} {τ : Fin n → X}
    (hcode : IsFunctionalCode θ f τ) {φ : ℝ → ℝ} {c : ℝ}
    (hc : 0 < c)
    (hsum : 0 ≤ ∑ j : Fin n, ∑ k : Fin n, φ (f j (τ k)))
    (hneg : ∀ r ∈ Set.Icc (-1 : ℝ) (Real.cos θ), φ r + c ≤ 0)
    (hle : φ 1 + c ≤ 1) :
    (n : ℝ) ≤ 1 / c :=
  hcode.isMetricCode.pfender_bound_inv_real hc hsum hneg hle

/-- The finite pairing image `{f j (τ k) : j, k ∈ Fin n} ⊆ ℝ` of a functional pair `(f, τ)` in a
real normed space `X`. -/
@[expose]
def functionalCodePairings {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {n : ℕ}
    (f : Fin n → StrongDual ℝ X) (τ : Fin n → X) : Set ℝ :=
  {r : ℝ | ∃ j k : Fin n, f j (τ k) = r}

/-- Definitional unfolding of `functionalCodePairings`. -/
theorem functionalCodePairings_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {n : ℕ}
    (f : Fin n → StrongDual ℝ X) (τ : Fin n → X) :
    functionalCodePairings f τ = {r : ℝ | ∃ j k : Fin n, f j (τ k) = r} := rfl

@[simp, grind =]
theorem mem_functionalCodePairings_iff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {n : ℕ} {f : Fin n → StrongDual ℝ X} {τ : Fin n → X} {r : ℝ} :
    r ∈ functionalCodePairings f τ ↔ ∃ j k : Fin n, f j (τ k) = r :=
  Iff.rfl

/-- Every evaluation `f j (τ k)` belongs to `functionalCodePairings f τ`. -/
theorem apply_mem_functionalCodePairings {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {n : ℕ} (f : Fin n → StrongDual ℝ X) (τ : Fin n → X) (j k : Fin n) :
    f j (τ k) ∈ functionalCodePairings f τ :=
  ⟨j, k, rfl⟩

/-- For any `(n, θ)`-functional code `(f, τ)` with `1 ≤ n`, `1 ∈ functionalCodePairings f τ`. -/
theorem IsFunctionalCode.one_mem_pairings {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {n : ℕ} {θ : ℝ} {f : Fin n → StrongDual ℝ X} {τ : Fin n → X}
    (hcode : IsFunctionalCode θ f τ) (hn : 1 ≤ n) :
    (1 : ℝ) ∈ functionalCodePairings f τ :=
  hcode.isMetricCode.one_mem_pairings hn

/-- The off-diagonal pairing image `{f j (τ k) : j, k ∈ Fin n, j ≠ k} ⊆ ℝ` of a functional pair
`(f, τ)`. -/
@[expose]
def functionalCodeOffDiagPairings {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {n : ℕ}
    (f : Fin n → StrongDual ℝ X) (τ : Fin n → X) : Set ℝ :=
  {r : ℝ | ∃ j k : Fin n, j ≠ k ∧ f j (τ k) = r}

/-- Definitional unfolding of `functionalCodeOffDiagPairings`. -/
theorem functionalCodeOffDiagPairings_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {n : ℕ} (f : Fin n → StrongDual ℝ X) (τ : Fin n → X) :
    functionalCodeOffDiagPairings f τ = {r : ℝ | ∃ j k : Fin n, j ≠ k ∧ f j (τ k) = r} := rfl

@[simp, grind =]
theorem mem_functionalCodeOffDiagPairings_iff {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {n : ℕ} {f : Fin n → StrongDual ℝ X} {τ : Fin n → X} {r : ℝ} :
    r ∈ functionalCodeOffDiagPairings f τ ↔ ∃ j k : Fin n, j ≠ k ∧ f j (τ k) = r :=
  Iff.rfl

/-- **Discrete-image Functional DGSKLP Bound** for `(n, θ)`-functional codes in real normed and
Banach spaces (`functionalCodePairings f τ → ℝ` domain). -/
theorem IsFunctionalCode.pfender_bound_discrete {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {n : ℕ} {θ : ℝ} {f : Fin n → StrongDual ℝ X} {τ : Fin n → X}
    (hcode : IsFunctionalCode θ f τ) (hn : 1 ≤ n)
    {φ : functionalCodePairings f τ → ℝ} {c : ℝ} (hc : 0 < c)
    (hsum : 0 ≤ ∑ j : Fin n, ∑ k : Fin n,
      φ ⟨f j (τ k), apply_mem_functionalCodePairings f τ j k⟩)
    (hneg : ∀ r : functionalCodePairings f τ,
      (r : ℝ) ∈ functionalCodeOffDiagPairings f τ → φ r + c ≤ 0) :
    (n : ℝ) ≤ (φ ⟨1, hcode.one_mem_pairings hn⟩ + c) / c :=
  hcode.isMetricCode.pfender_bound_discrete hn hc hsum hneg

/-- **Normalized reciprocal discrete-image Functional DGSKLP Bound** for `(n, θ)`-functional
codes (`functionalCodePairings f τ → ℝ` domain). -/
theorem IsFunctionalCode.pfender_bound_inv_discrete {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {n : ℕ} {θ : ℝ} {f : Fin n → StrongDual ℝ X} {τ : Fin n → X}
    (hcode : IsFunctionalCode θ f τ) (hn : 1 ≤ n)
    {φ : functionalCodePairings f τ → ℝ} {c : ℝ} (hc : 0 < c)
    (hsum : 0 ≤ ∑ j : Fin n, ∑ k : Fin n,
      φ ⟨f j (τ k), apply_mem_functionalCodePairings f τ j k⟩)
    (hneg : ∀ r : functionalCodePairings f τ,
      (r : ℝ) ∈ functionalCodeOffDiagPairings f τ → φ r + c ≤ 0)
    (hle : φ ⟨1, hcode.one_mem_pairings hn⟩ + c ≤ 1) :
    (n : ℝ) ≤ 1 / c :=
  hcode.isMetricCode.pfender_bound_inv_discrete hn hc hsum hneg hle

/-- **Discrete-image Functional DGSKLP Bound** for `(n, θ)`-functional codes (`ℝ → ℝ` domain). -/
theorem IsFunctionalCode.pfender_bound_discrete_real {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {n : ℕ} {θ : ℝ} {f : Fin n → StrongDual ℝ X} {τ : Fin n → X}
    (hcode : IsFunctionalCode θ f τ) (hn : 1 ≤ n) {φ : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hsum : 0 ≤ ∑ j : Fin n, ∑ k : Fin n, φ (f j (τ k)))
    (hneg : ∀ r ∈ functionalCodeOffDiagPairings f τ, φ r + c ≤ 0) :
    (n : ℝ) ≤ (φ 1 + c) / c :=
  hcode.isMetricCode.pfender_bound_discrete_real hn hc hsum hneg

/-- **Normalized reciprocal discrete-image Functional DGSKLP Bound** for `(n, θ)`-functional
codes (`ℝ → ℝ` domain, valid for all `n : ℕ`). -/
theorem IsFunctionalCode.pfender_bound_inv_discrete_real {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {n : ℕ} {θ : ℝ} {f : Fin n → StrongDual ℝ X} {τ : Fin n → X}
    (hcode : IsFunctionalCode θ f τ) {φ : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hsum : 0 ≤ ∑ j : Fin n, ∑ k : Fin n, φ (f j (τ k)))
    (hneg : ∀ r ∈ functionalCodeOffDiagPairings f τ, φ r + c ≤ 0)
    (hle : φ 1 + c ≤ 1) :
    (n : ℝ) ≤ 1 / c :=
  hcode.isMetricCode.pfender_bound_inv_discrete_real hc hsum hneg hle

/-- Extremal functional-code cardinality bound induced by a kernel `φ : ℝ → ℝ` with nonnegative
double sums across all `(n, θ)`-functional codes in `X`. -/
theorem functionalCodeMax_le_pfender_floor {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {θ : ℝ} {φ : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hsum : ∀ {n : ℕ} {f : Fin n → StrongDual ℝ X} {τ : Fin n → X},
      IsFunctionalCode θ f τ → 0 ≤ ∑ j : Fin n, ∑ k : Fin n, φ (f j (τ k)))
    (hneg : ∀ r ∈ Set.Icc (-1 : ℝ) (Real.cos θ), φ r + c ≤ 0) :
    functionalCodeMax X θ ≤ Nat.floor ((φ 1 + c) / c) := by
  refine functionalCodeMax_le fun n ⟨f, τ, hcode⟩ ↦ ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Nat.zero_le _
  · exact Nat.le_floor (hcode.pfender_bound_real hn hc (hsum hcode) hneg)

/-- Extremal functional kissing number bound (`θ = π / 3`) induced by a kernel `φ : ℝ → ℝ`. -/
theorem functionalKissingNumber_le_pfender_floor {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {φ : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hsum : ∀ {n : ℕ} {f : Fin n → StrongDual ℝ X} {τ : Fin n → X},
      IsFunctionalCode (Real.pi / 3) f τ → 0 ≤ ∑ j : Fin n, ∑ k : Fin n, φ (f j (τ k)))
    (hneg : ∀ r ∈ Set.Icc (-1 : ℝ) (1 / 2), φ r + c ≤ 0) :
    functionalKissingNumber X ≤ Nat.floor ((φ 1 + c) / c) := by
  rw [functionalKissingNumber_def]
  refine functionalCodeMax_le_pfender_floor hc hsum ?_
  rwa [Real.cos_pi_div_three]

/-- Recovery of Pfender's Euclidean spherical code bound directly from the Riesz functional-code
embedding `isFunctionalCode_toDual_of_isSphericalCode` and `IsFunctionalCode.pfender_bound_real`.
-/
theorem pfender_euclidean_from_functional {d n : ℕ} (hn : 1 ≤ n) {θ : ℝ}
    {τ : Fin n → EuclideanSpace ℝ (Fin d)} (hcode : IsEuclideanSphericalCode d n θ τ)
    {φ : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hsum : 0 ≤ ∑ j : Fin n, ∑ k : Fin n, φ ⟪τ j, τ k⟫)
    (hneg : ∀ r ∈ Set.Icc (-1 : ℝ) (Real.cos θ), φ r + c ≤ 0) :
    (n : ℝ) ≤ (φ 1 + c) / c := by
  have hfunc := isFunctionalCode_toDual_of_isSphericalCode (H := EuclideanSpace ℝ (Fin d)) hcode
  refine hfunc.pfender_bound_real hn hc ?_ hneg
  simpa only [InnerProductSpace.toDual_apply_apply] using hsum

end FunctionalPfenderBound

/-! ### 2. Non-Hilbert Banach Space (`ℓ^∞(Fin d)`) Joint Non-Vacuity and Exact Tightness -/

section NonHilbertBanachWitness

private lemma norm_pi_single_one {d : ℕ} (i : Fin d) :
    ‖(Pi.single i (1 : ℝ) : Fin d → ℝ)‖ = 1 := by
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun k ↦ ?_
    by_cases hki : k = i
    · subst hki; simp
    · rw [Pi.single_eq_of_ne hki]; simp
  · simpa using norm_le_pi_norm (Pi.single i (1 : ℝ) : Fin d → ℝ) i

/-- For every `2 ≤ d`, the sup-norm Banach space `Fin d → ℝ` (`ℓ^∞(Fin d)`) fails the
parallelogram law `‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2)`, certifying that its norm
is not induced by any inner product. -/
theorem linfty_not_parallelogram {d : ℕ} (hd : 2 ≤ d) :
    ∃ x y : Fin d → ℝ, ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 ≠ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  let i₀ : Fin d := ⟨0, by omega⟩
  let i₁ : Fin d := ⟨1, by omega⟩
  have hne : i₀ ≠ i₁ := fun h ↦ by
    have hv := congrArg Fin.val h
    simp [i₀, i₁] at hv
  let e₀ : Fin d → ℝ := Pi.single i₀ 1
  let e₁ : Fin d → ℝ := Pi.single i₁ 1
  refine ⟨e₀, e₁, ?_⟩
  have hx : ‖e₀‖ = 1 := norm_pi_single_one i₀
  have hy : ‖e₁‖ = 1 := norm_pi_single_one i₁
  have hsum : ‖e₀ + e₁‖ = 1 := by
    apply le_antisymm
    · refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun k ↦ ?_
      change ‖e₀ k + e₁ k‖ ≤ 1
      by_cases hk0 : k = i₀
      · subst hk0
        simp only [e₀, e₁, Pi.single_eq_same, Pi.single_eq_of_ne hne]
        norm_num
      · by_cases hk1 : k = i₁
        · subst hk1
          simp only [e₀, e₁, Pi.single_eq_same, Pi.single_eq_of_ne hne.symm]
          norm_num
        · simp only [e₀, e₁, Pi.single_eq_of_ne hk0, Pi.single_eq_of_ne hk1]
          norm_num
    · have hle := norm_le_pi_norm (e₀ + e₁) i₀
      have hval : (e₀ + e₁) i₀ = 1 := by
        change e₀ i₀ + e₁ i₀ = 1
        simp only [e₀, e₁, Pi.single_eq_same, Pi.single_eq_of_ne hne]
        ring
      rwa [hval, norm_one] at hle
  have hdiff : ‖e₀ - e₁‖ = 1 := by
    apply le_antisymm
    · refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun k ↦ ?_
      change ‖e₀ k - e₁ k‖ ≤ 1
      by_cases hk0 : k = i₀
      · subst hk0
        simp only [e₀, e₁, Pi.single_eq_same, Pi.single_eq_of_ne hne]
        norm_num
      · by_cases hk1 : k = i₁
        · subst hk1
          simp only [e₀, e₁, Pi.single_eq_same, Pi.single_eq_of_ne hne.symm]
          norm_num
        · simp only [e₀, e₁, Pi.single_eq_of_ne hk0, Pi.single_eq_of_ne hk1]
          norm_num
    · have hle := norm_le_pi_norm (e₀ - e₁) i₀
      have hval : (e₀ - e₁) i₀ = 1 := by
        change e₀ i₀ - e₁ i₀ = 1
        simp only [e₀, e₁, Pi.single_eq_same, Pi.single_eq_of_ne hne]
        ring
      rwa [hval, norm_one] at hle
  rw [hx, hy, hsum, hdiff]
  norm_num

/-- Signed standard basis vectors `{± e_i}_{i < d}` in the Banach space `Fin d → ℝ`
(`ℓ^∞(Fin d)`). -/
@[expose]
def linftyCrossVec (d : ℕ) (j : Fin (2 * d)) : Fin d → ℝ :=
  if h : (j : ℕ) < d then Pi.single ⟨j, h⟩ 1
  else -Pi.single ⟨j - d, by omega⟩ 1

/-- Signed coordinate evaluation functionals `{± proj_i}_{i < d}` in `StrongDual ℝ (Fin d → ℝ)`.
-/
@[expose]
def linftyCrossDual (d : ℕ) (j : Fin (2 * d)) : StrongDual ℝ (Fin d → ℝ) :=
  if h : (j : ℕ) < d then ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) ⟨j, h⟩
  else -ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) ⟨j - d, by omega⟩

private lemma norm_proj_fin_eq_one {d : ℕ} (i : Fin d) :
    ‖(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i :
        StrongDual ℝ (Fin d → ℝ))‖ = 1 := by
  let p : StrongDual ℝ (Fin d → ℝ) := ContinuousLinearMap.proj (R := ℝ) i
  change ‖p‖ = 1
  apply le_antisymm
  · refine p.opNorm_le_bound zero_le_one fun x ↦ ?_
    simpa [p, one_mul] using norm_le_pi_norm x i
  · have h := p.le_opNorm (Pi.single i (1 : ℝ))
    have hnorm : ‖(Pi.single i (1 : ℝ) : Fin d → ℝ)‖ = 1 := norm_pi_single_one i
    have happly : ‖p (Pi.single i (1 : ℝ))‖ = 1 := by simp [p]
    rw [hnorm, happly, mul_one] at h
    exact h

private lemma linftyCrossDual_apply_eq_one_or_nonpos {d : ℕ} (j k : Fin (2 * d)) :
    (j = k ∧ linftyCrossDual d j (linftyCrossVec d k) = 1) ∨
    (j ≠ k ∧ (linftyCrossDual d j (linftyCrossVec d k) = 0 ∨
      linftyCrossDual d j (linftyCrossVec d k) = -1)) := by
  by_cases hjk : j = k
  · subst hjk
    left
    refine ⟨rfl, ?_⟩
    unfold linftyCrossDual linftyCrossVec
    split_ifs with hj <;> simp
  · right
    refine ⟨hjk, ?_⟩
    have hval : (j : ℕ) ≠ (k : ℕ) := Fin.val_ne_of_ne hjk
    unfold linftyCrossDual linftyCrossVec
    split_ifs with hj hk hk
    · have hne : (⟨(j : ℕ), hj⟩ : Fin d) ≠ ⟨(k : ℕ), hk⟩ := fun h ↦ hval (Fin.mk.inj h)
      left; simp [hne.symm]
    · by_cases heq : (⟨(j : ℕ), hj⟩ : Fin d) = ⟨(k : ℕ) - d, by omega⟩
      · right; simp [heq]
      · left; simp [Ne.symm heq]
    · by_cases heq : (⟨(j : ℕ) - d, by omega⟩ : Fin d) = ⟨(k : ℕ), hk⟩
      · right; simp [heq]
      · left; simp [Ne.symm heq]
    · have hne : (⟨(j : ℕ) - d, by omega⟩ : Fin d) ≠ ⟨(k : ℕ) - d, by omega⟩ := fun h ↦ by
        have := Fin.mk.inj h; omega
      left; simp [hne.symm]

/-- For every `d : ℕ`, `(linftyCrossDual d, linftyCrossVec d)` is a `(2 * d, π / 2)`-functional
code in the Banach space `Fin d → ℝ` (`ℓ^∞(Fin d)`). -/
theorem isFunctionalCode_linftyCross (d : ℕ) :
    IsFunctionalCode (Real.pi / 2) (linftyCrossDual d) (linftyCrossVec d) := by
  refine ⟨fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, fun j k hjk ↦ ?_⟩
  · unfold linftyCrossDual
    split_ifs with hj
    · exact norm_proj_fin_eq_one ⟨j, hj⟩
    · rw [norm_neg]; exact norm_proj_fin_eq_one ⟨j - d, by omega⟩
  · unfold linftyCrossVec
    split_ifs with hj
    · exact norm_pi_single_one ⟨j, hj⟩
    · rw [norm_neg]; exact norm_pi_single_one ⟨j - d, by omega⟩
  · rcases linftyCrossDual_apply_eq_one_or_nonpos j j with ⟨_, h⟩ | ⟨hne, _⟩
    · exact h
    · exact (hne rfl).elim
  · rw [Real.cos_pi_div_two]
    rcases linftyCrossDual_apply_eq_one_or_nonpos j k with ⟨heq, _⟩ | ⟨_, h0 | hm1⟩
    · exact (hjk heq).elim
    · linarith
    · linarith

/-- Induced `(2 * d, π / 2)`-metric code in `(Fin d → ℝ, 0)`. -/
theorem isMetricCode_linftyCross (d : ℕ) :
    IsMetricCode (0 : Fin d → ℝ) (Real.pi / 2)
      (fun j ↦ StrongDual.toPointedLipschitzFun (linftyCrossDual d j))
      (linftyCrossVec d) :=
  (isFunctionalCode_linftyCross d).isMetricCode

/-- Normalized quadratic Pfender test kernel `φ_d(r) = r * (r + 1) / 2 - 1 / (2 * d)`. -/
@[expose]
noncomputable def linftyPfenderKernel (d : ℕ) (r : ℝ) : ℝ :=
  r * (r + 1) / 2 - 1 / (2 * (d : ℝ))

/-- Definitional formula for `linftyPfenderKernel`. -/
theorem linftyPfenderKernel_def (d : ℕ) (r : ℝ) :
    linftyPfenderKernel d r = r * (r + 1) / 2 - 1 / (2 * (d : ℝ)) := rfl

/-- **Joint non-vacuity and exact tightness on non-Hilbert Banach spaces (`ℓ^∞(Fin d)`, `2 ≤ d`)**:
the `(2 * d, π / 2)`-functional code `(linftyCrossDual d, linftyCrossVec d)` on `Fin d → ℝ` (whose
norm fails the parallelogram law) together with `φ = linftyPfenderKernel d` and `c = 1 / (2 * d)`
simultaneously satisfies every hypothesis of the interval and discrete-image Functional DGSKLP
bounds (including `φ 1 + c ≤ 1`) and achieves exact equality `2 * d = (φ 1 + c) / c = 1 / c`. -/
theorem linftyCross_pfender_sharp {d : ℕ} (hd : 2 ≤ d) :
    let c : ℝ := 1 / (2 * (d : ℝ))
    let φ : ℝ → ℝ := linftyPfenderKernel d
    (∃ x y : Fin d → ℝ, ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 ≠ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2)) ∧
    IsFunctionalCode (Real.pi / 2) (linftyCrossDual d) (linftyCrossVec d) ∧
    0 < c ∧
    (∑ j : Fin (2 * d), ∑ k : Fin (2 * d), φ (linftyCrossDual d j (linftyCrossVec d k)) = 0) ∧
    (∀ r ∈ Set.Icc (-1 : ℝ) (Real.cos (Real.pi / 2)), φ r + c ≤ 0) ∧
    (∀ r ∈ functionalCodeOffDiagPairings (linftyCrossDual d) (linftyCrossVec d), φ r + c ≤ 0) ∧
    φ 1 + c = 1 ∧
    ((2 * d : ℕ) : ℝ) = (φ 1 + c) / c ∧
    ((2 * d : ℕ) : ℝ) = 1 / c := by
  dsimp only
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2d_ne : (2 * (d : ℝ)) ≠ 0 := by positivity
  have hquad_delta (j k : Fin (2 * d)) :
      linftyCrossDual d j (linftyCrossVec d k) *
        (linftyCrossDual d j (linftyCrossVec d k) + 1) / 2 =
      if j = k then 1 else 0 := by
    rcases linftyCrossDual_apply_eq_one_or_nonpos j k with ⟨rfl, h1⟩ | ⟨hne, h0 | hm1⟩
    · simp [h1]
    · simp [hne, h0]
    · simp [hne, hm1]
  have hsum_zero :
      ∑ j : Fin (2 * d), ∑ k : Fin (2 * d),
        linftyPfenderKernel d (linftyCrossDual d j (linftyCrossVec d k)) = 0 := by
    have hrow (j : Fin (2 * d)) :
        ∑ k : Fin (2 * d),
          linftyPfenderKernel d (linftyCrossDual d j (linftyCrossVec d k)) = 0 := by
      simp_rw [linftyPfenderKernel_def, Finset.sum_sub_distrib, hquad_delta]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat, nsmul_eq_mul]
      field_simp [h2d_ne]
      ring
    simp_rw [hrow, Finset.sum_const_zero]
  have hneg_interval :
      ∀ r ∈ Set.Icc (-1 : ℝ) (Real.cos (Real.pi / 2)),
        linftyPfenderKernel d r + 1 / (2 * (d : ℝ)) ≤ 0 := by
    rw [Real.cos_pi_div_two]
    rintro r ⟨hr1, hr0⟩
    rw [linftyPfenderKernel_def]
    nlinarith
  refine ⟨linfty_not_parallelogram hd, isFunctionalCode_linftyCross d, by positivity,
    hsum_zero, hneg_interval, ?_, ?_, ?_, ?_⟩
  · intro r hr
    exact hneg_interval r
      ((isFunctionalCode_linftyCross d).isMetricCode.offDiagPairings_subset_Icc_cos hr)
  · rw [linftyPfenderKernel_def]; ring
  · rw [linftyPfenderKernel_def]; push_cast; field_simp [h2d_ne]; ring
  · push_cast; field_simp [h2d_ne]

end NonHilbertBanachWitness

end Papers.arxiv_2411_05047
