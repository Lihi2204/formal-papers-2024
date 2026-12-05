module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jake A. Soloff, Rina Foygel Barber, Rebecca Willett, "Building a stable classifier with the
inflated argmax", arXiv:2405.14064 (v1), https://arxiv.org/abs/2405.14064. Original paper
copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Statistics.Resampling.Bootstrap
public import PaperLib.Statistics.Resampling.Subsampling
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Papers.arxiv_2405_14064.CompatibilityAndOptimality
public import Papers.arxiv_2405_14064.StabilityFramework

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Probability.Moments.Chebyshev

/-!
# Bagging Tail Stability and Main Selection Stability Guarantees

Formalizes the derandomized bagging methodology, Hilbert-space leave-one-out covariance
contraction, and main selection stability theorems from Sections 3 and 3.1 of Soloff, Barber, and
Willett (`arXiv:2405.14064v1`).

## Main declarations

- `bootstrapInclusionProb`, `subbaggingInclusionProb`: single-sample inclusion probabilities
  $p_{n,m}^{\mathrm{boot}} = 1 - (1 - 1/n)^m$ and $p_{n,m}^{\mathrm{sub}} = m/n$.
- `simplexAverage`, `bootstrapBagging`, `subbagging`: derandomized bootstrap bagging and
  without-replacement subbagging on `Convexity.StdSimplex ℝ (Fin L)`.
- `simplexToEuclidean_bootstrapBagging_eq_integral`,
  `simplexToEuclidean_subbagging_eq_integral`: Bochner integral bridges to
  `ProbabilityTheory.bootstrapSampleLaw` and `ProbabilityTheory.subsampleSampleLaw`.
- `average_norm_sub_sq_simplex_le`, `sum_dist_sq_bootstrapBagging_le`,
  `sum_dist_sq_subbagging_le`: simplex variance bound $1 - 1/L$ and leave-one-out squared-distance
  contraction bounds.
- `hasTailStability_bootstrapBagging`, `hasTailStability_subbagging`,
  `hasSelectionStability_inflatedArgmax_bootstrapBagging`,
  `hasSelectionStability_inflatedArgmax_subbagging`: tail stability and two-stage selection
  stability for bootstrap bagging and subbagging.

## Source correspondence

Source: `arXiv:2405.14064v1` (`src/body.tex`).

- Definition 6 (`\label{def:bagging}`, Section 3.1): `bootstrapInclusionProb`,
  `subbaggingInclusionProb`, `simplexAverage`, `bootstrapBagging`, `subbagging`,
  `simplexToEuclidean_bootstrapBagging_eq_integral`, `simplexToEuclidean_subbagging_eq_integral`.
- Theorem 7 (`\label{thm:bagging-stability}`, Section 3.1): `average_norm_sub_sq_simplex_le`,
  `sum_dist_sq_bootstrapBagging_le`, `hasTailStability_bootstrapBagging`,
  `sum_dist_sq_subbagging_le`, `hasTailStability_subbagging`.
- Theorem 5 (`\label{thm:main}`, Section 3, Eq. 1):
  `hasSelectionStability_inflatedArgmax_bootstrapBagging`,
  `hasSelectionStability_inflatedArgmax_subbagging`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_2405_14064

/-! ### Uniform inclusion probabilities and bagging definitions (Definition 6, `def:bagging`) -/

section BaggingDefinitions

/-- One-point bag inclusion probability for bootstrap resampling of size `m` from sample size `n`:
$p_{n,m}^{\mathrm{boot}} = 1 - (1 - 1/n)^m$. -/
noncomputable def bootstrapInclusionProb (n m : ℕ) : ℝ :=
  1 - (1 - (n : ℝ)⁻¹) ^ m

/-- Unfolding formula for `bootstrapInclusionProb`. -/
theorem bootstrapInclusionProb_def (n m : ℕ) :
    bootstrapInclusionProb n m = 1 - (1 - (n : ℝ)⁻¹) ^ m :=
  rfl

/-- One-point bag inclusion probability for without-replacement subbagging of size `m` from sample
size `n`: $p_{n,m}^{\mathrm{sub}} = m / n$. -/
noncomputable def subbaggingInclusionProb (n m : ℕ) : ℝ :=
  (m : ℝ) / (n : ℝ)

/-- Unfolding formula for `subbaggingInclusionProb`. -/
theorem subbaggingInclusionProb_def (n m : ℕ) :
    subbaggingInclusionProb n m = (m : ℝ) / (n : ℝ) :=
  rfl

/-- For `n ≥ 1`, `0 ≤ bootstrapInclusionProb n m`. -/
theorem bootstrapInclusionProb_nonneg {n m : ℕ} (hn : 1 ≤ n) :
    0 ≤ bootstrapInclusionProb n m := by
  rw [bootstrapInclusionProb_def, sub_nonneg]
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hinv_le : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hn1
  have hnonneg : 0 ≤ 1 - (n : ℝ)⁻¹ := by linarith
  have hle1 : 1 - (n : ℝ)⁻¹ ≤ 1 := by linarith [show (0 : ℝ) ≤ (n : ℝ)⁻¹ by positivity]
  exact pow_le_one₀ hnonneg hle1

/-- For `n ≥ 1` and `m ≥ 1`, `0 < bootstrapInclusionProb n m`. -/
theorem bootstrapInclusionProb_pos {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    0 < bootstrapInclusionProb n m := by
  rw [bootstrapInclusionProb_def, sub_pos]
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hinv_pos : (0 : ℝ) < (n : ℝ)⁻¹ := inv_pos.mpr (by linarith)
  have hinv_le : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hn1
  exact pow_lt_one₀ (by linarith) (by linarith)
    (Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.mp hm)).ne'

/-- For `2 ≤ n`, `1 - bootstrapInclusionProb n m = (1 - 1/n)^m > 0`. -/
theorem one_sub_bootstrapInclusionProb_pos {n m : ℕ} (hn : 2 ≤ n) :
    0 < 1 - bootstrapInclusionProb n m := by
  rw [bootstrapInclusionProb_def, sub_sub_cancel]
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : 0 < 1 - (n : ℝ)⁻¹ := by
    have : (n : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hn2
    linarith
  exact pow_pos hpos m

/-- `0 ≤ subbaggingInclusionProb n m`. -/
theorem subbaggingInclusionProb_nonneg (n m : ℕ) :
    0 ≤ subbaggingInclusionProb n m := by
  rw [subbaggingInclusionProb_def]
  positivity

/-- For `1 ≤ n` and `1 ≤ m`, `0 < subbaggingInclusionProb n m`. -/
theorem subbaggingInclusionProb_pos {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    0 < subbaggingInclusionProb n m := by
  rw [subbaggingInclusionProb_def]
  exact div_pos (Nat.cast_pos.mpr hm) (Nat.cast_pos.mpr hn)

/-- For `m < n`, `0 < 1 - subbaggingInclusionProb n m`. -/
theorem one_sub_subbaggingInclusionProb_pos {n m : ℕ} (hmn : m < n) :
    0 < 1 - subbaggingInclusionProb n m := by
  rw [subbaggingInclusionProb_def]
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le m) hmn)
  have hlt : (m : ℝ) < n := Nat.cast_lt.mpr hmn
  rw [sub_pos, div_lt_one hn]
  exact hlt

/-- Convexity simplex average of a family `f : ι → Convexity.StdSimplex ℝ (Fin L)` over a
nonempty finite index type `ι`. -/
noncomputable def simplexAverage {ι : Type*} [Fintype ι] [Nonempty ι] {L : ℕ}
    (f : ι → Convexity.StdSimplex ℝ (Fin L)) : Convexity.StdSimplex ℝ (Fin L) where
  weights := Finsupp.equivFunOnFinite.symm fun j ↦
    ((Fintype.card ι : ℝ))⁻¹ * ∑ r : ι, (f r).weights j
  nonneg j := by
    simp only [Finsupp.coe_equivFunOnFinite_symm]
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun r _ ↦ (f r).weights_nonneg j)
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp only [Finsupp.coe_equivFunOnFinite_symm, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp_rw [(f _).total_of_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact inv_mul_cancel₀ hcard

/-- Unfolding formula for coordinates of `simplexAverage`. -/
@[simp]
theorem simplexAverage_weights {ι : Type*} [Fintype ι] [Nonempty ι] {L : ℕ}
    (f : ι → Convexity.StdSimplex ℝ (Fin L)) (j : Fin L) :
    (simplexAverage f).weights j = ((Fintype.card ι : ℝ))⁻¹ * ∑ r : ι, (f r).weights j := by
  simp [simplexAverage]

/-- `simplexToEuclidean` maps `simplexAverage` to the Euclidean space average
`(|ι| : ℝ)⁻¹ • ∑ r, simplexToEuclidean (f r)`. -/
theorem simplexToEuclidean_simplexAverage {ι : Type*} [Fintype ι] [Nonempty ι] {L : ℕ}
    (f : ι → Convexity.StdSimplex ℝ (Fin L)) :
    simplexToEuclidean (simplexAverage f) =
      ((Fintype.card ι : ℝ))⁻¹ • ∑ r : ι, simplexToEuclidean (f r) := by
  ext j
  have hsum : (∑ r : ι, simplexToEuclidean (f r)) j = ∑ r : ι, (f r).weights j := by
    change (EuclideanSpace.proj j) (∑ r : ι, simplexToEuclidean (f r)) = _
    rw [map_sum]
    rfl
  change (simplexAverage f).weights j =
    ((Fintype.card ι : ℝ))⁻¹ * (∑ r : ι, simplexToEuclidean (f r)) j
  rw [simplexAverage_weights, hsum]

/-- Derandomized bootstrap-bagged learning algorithm $\widetilde{\mathcal{A}}_m(\mathcal{D})(x) =
\mathbb{E}_r[\mathcal{A}(\mathcal{D}^r)(x)]$, averaging over all bags `r : Fin m → Fin n` when
`1 ≤ n` (and returning `A n D x` on empty datasets `n = 0`). -/
noncomputable def bootstrapBagging {𝒳 : Type*} {L : ℕ}
    (A : ∀ m : ℕ, (Fin m → 𝒳 × Fin L) → 𝒳 → Convexity.StdSimplex ℝ (Fin L))
    (m n : ℕ) (D : Fin n → 𝒳 × Fin L) (x : 𝒳) : Convexity.StdSimplex ℝ (Fin L) :=
  if hn : 0 < n then
    let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    simplexAverage fun r : Fin m → Fin n ↦ A m (bagDataset D r) x
  else
    A n D x

/-- Unfolding formula for `bootstrapBagging` on nonempty datasets `n > 0`. -/
theorem bootstrapBagging_of_pos {𝒳 : Type*} {L : ℕ}
    (A : ∀ m : ℕ, (Fin m → 𝒳 × Fin L) → 𝒳 → Convexity.StdSimplex ℝ (Fin L))
    (m : ℕ) {n : ℕ} (hn : 0 < n) (D : Fin n → 𝒳 × Fin L) (x : 𝒳) :
    let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    bootstrapBagging A m n D x =
      simplexAverage fun r : Fin m → Fin n ↦ A m (bagDataset D r) x := by
  simp [bootstrapBagging, hn]

/-- Unfolding formula for `bootstrapBagging` on empty datasets `¬ 0 < n`. -/
theorem bootstrapBagging_of_not_pos {𝒳 : Type*} {L : ℕ}
    (A : ∀ m : ℕ, (Fin m → 𝒳 × Fin L) → 𝒳 → Convexity.StdSimplex ℝ (Fin L))
    (m : ℕ) {n : ℕ} (hn : ¬ 0 < n) (D : Fin n → 𝒳 × Fin L) (x : 𝒳) :
    bootstrapBagging A m n D x = A n D x := by
  simp [bootstrapBagging, hn]

/-- Derandomized subbagged learning algorithm $\widetilde{\mathcal{A}}_m(\mathcal{D})(x) =
\mathbb{E}_r[\mathcal{A}(\mathcal{D}^r)(x)]$, averaging over all injective bags
`r : Fin m ↪ Fin n` when `m ≤ n` (and returning `A n D x` if `n < m`). -/
noncomputable def subbagging {𝒳 : Type*} {L : ℕ}
    (A : ∀ m : ℕ, (Fin m → 𝒳 × Fin L) → 𝒳 → Convexity.StdSimplex ℝ (Fin L))
    (m n : ℕ) (D : Fin n → 𝒳 × Fin L) (x : 𝒳) : Convexity.StdSimplex ℝ (Fin L) :=
  if hmn : m ≤ n then
    let _ : Nonempty (Fin m ↪ Fin n) := ⟨⟨Fin.castLE hmn, Fin.castLE_injective hmn⟩⟩
    simplexAverage fun r : Fin m ↪ Fin n ↦ A m (bagDataset D r) x
  else
    A n D x

/-- Unfolding formula for `subbagging` when `m ≤ n`. -/
theorem subbagging_of_le {𝒳 : Type*} {L : ℕ}
    (A : ∀ m : ℕ, (Fin m → 𝒳 × Fin L) → 𝒳 → Convexity.StdSimplex ℝ (Fin L))
    {m n : ℕ} (hmn : m ≤ n) (D : Fin n → 𝒳 × Fin L) (x : 𝒳) :
    let _ : Nonempty (Fin m ↪ Fin n) := ⟨⟨Fin.castLE hmn, Fin.castLE_injective hmn⟩⟩
    subbagging A m n D x =
      simplexAverage fun r : Fin m ↪ Fin n ↦ A m (bagDataset D r) x := by
  simp [subbagging, hmn]

/-- Unfolding formula for `subbagging` when `¬ m ≤ n`. -/
theorem subbagging_of_not_le {𝒳 : Type*} {L : ℕ}
    (A : ∀ m : ℕ, (Fin m → 𝒳 × Fin L) → 𝒳 → Convexity.StdSimplex ℝ (Fin L))
    {m n : ℕ} (hmn : ¬ m ≤ n) (D : Fin n → 𝒳 × Fin L) (x : 𝒳) :
    subbagging A m n D x = A n D x := by
  simp [subbagging, hmn]

/-- **Bootstrap resampling law bridge**: on `n ≥ 1`,
`simplexToEuclidean (bootstrapBagging A m n D x)` equals the Bochner expectation of
`y ↦ simplexToEuclidean (A m y x)` under `ProbabilityTheory.bootstrapSampleLaw (Fin m) D`. -/
theorem simplexToEuclidean_bootstrapBagging_eq_integral {𝒳 : Type*} [MeasurableSpace 𝒳]
    {L m n : ℕ} (hn : 0 < n)
    (A : ∀ k : ℕ, (Fin k → 𝒳 × Fin L) → 𝒳 → Convexity.StdSimplex ℝ (Fin L))
    (D : Fin n → 𝒳 × Fin L) (x : 𝒳)
    (hA : StronglyMeasurable fun y : Fin m → 𝒳 × Fin L ↦ simplexToEuclidean (A m y x)) :
    let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    simplexToEuclidean (bootstrapBagging A m n D x) =
      ∫ y : Fin m → 𝒳 × Fin L, simplexToEuclidean (A m y x)
        ∂ProbabilityTheory.bootstrapSampleLaw (Fin m) D := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [bootstrapBagging_of_pos A m hn D x, simplexToEuclidean_simplexAverage]
  dsimp only
  have hint := ProbabilityTheory.integral_bootstrapSampleLaw (ι := Fin m) hA D
  rw [hint, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]
  rfl

/-- **Subbagging resampling law bridge**: for `m ≤ n`,
`simplexToEuclidean (subbagging A m n D x)` equals the Bochner expectation of
`y ↦ simplexToEuclidean (A m y x)` under `ProbabilityTheory.subsampleSampleLaw (Fin m) D`. -/
theorem simplexToEuclidean_subbagging_eq_integral {𝒳 : Type*} [MeasurableSpace 𝒳]
    {L m n : ℕ} (hmn : m ≤ n)
    (A : ∀ k : ℕ, (Fin k → 𝒳 × Fin L) → 𝒳 → Convexity.StdSimplex ℝ (Fin L))
    (D : Fin n → 𝒳 × Fin L) (x : 𝒳)
    (hA : StronglyMeasurable fun y : Fin m → 𝒳 × Fin L ↦ simplexToEuclidean (A m y x)) :
    simplexToEuclidean (subbagging A m n D x) =
      ∫ y : Fin m → 𝒳 × Fin L, simplexToEuclidean (A m y x)
        ∂ProbabilityTheory.subsampleSampleLaw (Fin m) D := by
  let _ : Nonempty (Fin m ↪ Fin n) := ⟨⟨Fin.castLE hmn, Fin.castLE_injective hmn⟩⟩
  rw [subbagging_of_le A hmn D x, simplexToEuclidean_simplexAverage,
    ProbabilityTheory.integral_subsampleSampleLaw hA D,
    ProbabilityTheory.orderedUStatistic_def]
  rfl

end BaggingDefinitions

/-! ### Symmetric Hilbert-space covariance contraction for bagging -/

section BaggingVarianceContraction

/-- Variance of a finite family of vectors in a real inner product space satisfies the
second-moment decomposition
`|R|⁻¹ * ∑ r, ‖f r - fbar‖ ^ 2 = (|R|⁻¹ * ∑ r, ‖f r‖ ^ 2) - ‖fbar‖ ^ 2`. -/
theorem average_norm_sub_sq_eq_sub_norm_sq {R E : Type*} [Fintype R] [Nonempty R]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (f : R → E) :
    let fbar : E := ((Fintype.card R : ℝ))⁻¹ • ∑ r : R, f r
    ((Fintype.card R : ℝ))⁻¹ * ∑ r : R, ‖f r - fbar‖ ^ 2 =
      ((Fintype.card R : ℝ))⁻¹ * ∑ r : R, ‖f r‖ ^ 2 - ‖fbar‖ ^ 2 := by
  intro fbar
  have hR : (Fintype.card R : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsum : ∑ r : R, f r = (Fintype.card R : ℝ) • fbar := by
    dsimp [fbar]
    rw [smul_smul, mul_inv_cancel₀ hR, one_smul]
  have hterm : ∀ r : R, ‖f r - fbar‖ ^ 2 = ‖f r‖ ^ 2 - 2 * ⟪f r, fbar⟫ + ‖fbar‖ ^ 2 := fun r ↦
    norm_sub_sq_real (f r) fbar
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← sum_inner, hsum, real_inner_smul_left, real_inner_self_eq_norm_sq,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp [hR]
  ring

/-- Every finite average of simplex points has variance at most `1 - 1 / L` in
`EuclideanSpace ℝ (Fin L)`. -/
theorem average_norm_sub_sq_simplex_le {R : Type*} [Fintype R] [Nonempty R] {L : ℕ} [NeZero L]
    (g : R → Convexity.StdSimplex ℝ (Fin L)) :
    let f : R → EuclideanSpace ℝ (Fin L) := fun r ↦ simplexToEuclidean (g r)
    let fbar : EuclideanSpace ℝ (Fin L) := ((Fintype.card R : ℝ))⁻¹ • ∑ r : R, f r
    ((Fintype.card R : ℝ))⁻¹ * ∑ r : R, ‖f r - fbar‖ ^ 2 ≤ 1 - (1 : ℝ) / (L : ℝ) := by
  intro f fbar
  rw [average_norm_sub_sq_eq_sub_norm_sq f]
  have h1 : ((Fintype.card R : ℝ))⁻¹ * ∑ r : R, ‖f r‖ ^ 2 ≤ 1 := by
    have hR_pos : (0 : ℝ) < Fintype.card R := Nat.cast_pos.mpr Fintype.card_pos
    rw [inv_mul_le_one₀ hR_pos]
    calc
      ∑ r : R, ‖f r‖ ^ 2 ≤ ∑ _r : R, (1 : ℝ) :=
        Finset.sum_le_sum fun r _ ↦ norm_sq_simplexToEuclidean_le (g r)
      _ = Fintype.card R := by simp
  have hfbar : fbar = simplexToEuclidean (simplexAverage g) :=
    (simplexToEuclidean_simplexAverage g).symm
  have h2 : (1 : ℝ) / (L : ℝ) ≤ ‖fbar‖ ^ 2 := by
    rw [hfbar]
    exact one_div_le_norm_sq_simplexToEuclidean (simplexAverage g)
  linarith

private lemma leaveOneOut_sq_sum_le_of_symmetric_mem {ι R E : Type*} [Fintype ι]
    [Fintype R] [Nonempty R] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (mem : ι → R → Prop) [∀ i r, Decidable (mem i r)] (f : R → E)
    {p q₂ : ℝ} (hp1 : p < 1)
    (hmiss : ∀ i : ι,
      ((Finset.univ.filter fun r : R ↦ ¬ mem i r).card : ℝ) / (Fintype.card R : ℝ) = 1 - p)
    (hpair : ∀ i j : ι, i ≠ j →
      ((Finset.univ.filter fun r : R ↦ ¬ mem i r ∧ ¬ mem j r).card : ℝ) /
        (Fintype.card R : ℝ) = q₂)
    (hq2_le : q₂ ≤ (1 - p) ^ 2) (hq2_le_q : q₂ ≤ 1 - p) :
    let fbar : E := ((Fintype.card R : ℝ))⁻¹ • ∑ r : R, f r
    let floo : ι → E := fun i ↦
      (((Finset.univ.filter fun r : R ↦ ¬ mem i r).card : ℝ))⁻¹ •
        ∑ r ∈ Finset.univ.filter fun r : R ↦ ¬ mem i r, f r
    ∑ i : ι, ‖fbar - floo i‖ ^ 2 ≤
      (((1 - p) - q₂) / (1 - p) ^ 2) * (((Fintype.card R : ℝ))⁻¹ * ∑ r : R, ‖f r - fbar‖ ^ 2) := by
  classical
  intro fbar floo
  have hR_pos : (0 : ℝ) < Fintype.card R := Nat.cast_pos.mpr Fintype.card_pos
  have hR_ne : (Fintype.card R : ℝ) ≠ 0 := hR_pos.ne'
  have hq_pos : 0 < 1 - p := sub_pos.mpr hp1
  let Z : R → E := fun r ↦ f r - fbar
  have hZ_sum : ∑ r : R, Z r = 0 := by
    simp_rw [Z, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      ← Nat.cast_smul_eq_nsmul ℝ]
    have hsum : ∑ r : R, f r = (Fintype.card R : ℝ) • fbar := by
      dsimp [fbar]
      rw [smul_smul, mul_inv_cancel₀ hR_ne, one_smul]
    rw [hsum, sub_self]
  let u : ι → E := fun i ↦ fbar - floo i
  let χ : ι → R → ℝ := fun i r ↦ (if mem i r then (1 : ℝ) else 0) - p
  have hmiss_card : ∀ i : ι,
      ((Finset.univ.filter fun r : R ↦ ¬ mem i r).card : ℝ) = (1 - p) * Fintype.card R := by
    intro i
    have h := hmiss i
    rwa [div_eq_iff hR_ne] at h
  have hmiss_ne : ∀ i : ι,
      ((Finset.univ.filter fun r : R ↦ ¬ mem i r).card : ℝ) ≠ 0 := by
    intro i
    rw [hmiss_card i]
    exact mul_ne_zero hq_pos.ne' hR_ne
  have hu_repr : ∀ i : ι,
      u i = ((1 - p) * Fintype.card R)⁻¹ • ∑ r : R, χ i r • Z r := by
    intro i
    let M : Finset R := Finset.univ.filter fun r ↦ ¬ mem i r
    have hM_sum : ∑ r ∈ M, Z r = (M.card : ℝ) • (floo i - fbar) := by
      simp_rw [Z, Finset.sum_sub_distrib, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ]
      have hfloo : ∑ r ∈ M, f r = (M.card : ℝ) • floo i := by
        dsimp [floo, M]
        rw [smul_smul, mul_inv_cancel₀ (hmiss_ne i), one_smul]
      rw [hfloo, smul_sub]
    have hχ_sum : ∑ r : R, χ i r • Z r = -∑ r ∈ M, Z r := by
      have hterm : ∀ r : R, χ i r • Z r =
          ((1 - p) • Z r) - (if ¬ mem i r then Z r else 0) := fun r ↦ by
        dsimp [χ]
        by_cases hr : mem i r
        · simp [hr]
        · have h1 : ((0 : ℝ) - p) = (1 - p) - 1 := by ring
          simp only [hr, ↓reduceIte, not_false_eq_true, h1, sub_smul, one_smul]
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.smul_sum, hZ_sum, smul_zero, zero_sub,
        ← Finset.sum_filter]
      rfl
    have hcard_eq : (M.card : ℝ) = (1 - p) * Fintype.card R := hmiss_card i
    calc
      u i = fbar - floo i := rfl
      _ = ((M.card : ℝ))⁻¹ • ((M.card : ℝ) • (fbar - floo i)) := by
          rw [smul_smul, inv_mul_cancel₀ (hmiss_ne i), one_smul]
      _ = ((M.card : ℝ))⁻¹ • (-(M.card : ℝ) • (floo i - fbar)) := by
          congr 1; simp only [neg_smul, smul_sub]; abel
      _ = ((1 - p) * Fintype.card R)⁻¹ • ∑ r : R, χ i r • Z r := by
          rw [hχ_sum, hM_sum, ← hcard_eq, neg_smul]
  let S : ℝ := ∑ i : ι, ‖u i‖ ^ 2
  let V : ℝ := ((Fintype.card R : ℝ))⁻¹ * ∑ r : R, ‖Z r‖ ^ 2
  let gR : R → E := fun r ↦ ∑ i : ι, χ i r • u i
  let Cnorm : ℝ := ((Fintype.card R : ℝ))⁻¹ * ∑ r : R, ‖gR r‖ ^ 2
  have hS_eq : S = ((1 - p) * Fintype.card R)⁻¹ * ∑ r : R, ⟪gR r, Z r⟫ := by
    have hu_inner : ∀ i : ι,
        ‖u i‖ ^ 2 = ((1 - p) * Fintype.card R)⁻¹ * ∑ r : R, χ i r * ⟪u i, Z r⟫ := fun i ↦ by
      rw [← real_inner_self_eq_norm_sq]
      conv_rhs =>
        rw [← Finset.sum_congr rfl fun r _ ↦ real_inner_smul_right (u i) (Z r) (χ i r)]
      rw [← inner_sum, ← real_inner_smul_right, ← hu_repr i]
    calc
      S = ∑ i : ι, ((1 - p) * Fintype.card R)⁻¹ * ∑ r : R, χ i r * ⟪u i, Z r⟫ :=
          Finset.sum_congr rfl fun i _ ↦ hu_inner i
      _ = ((1 - p) * Fintype.card R)⁻¹ * ∑ i : ι, ∑ r : R, ⟪χ i r • u i, Z r⟫ := by
          rw [← Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
          rw [real_inner_smul_left]
      _ = ((1 - p) * Fintype.card R)⁻¹ * ∑ r : R, ⟪gR r, Z r⟫ := by
          rw [Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          dsimp [gR]
          rw [sum_inner]
  have hS_sq_le : S ^ 2 ≤ ((1 - p)⁻¹ ^ 2) * Cnorm * V := by
    have hsum_le : |∑ r : R, ⟪gR r, Z r⟫| ≤ ∑ r : R, ‖gR r‖ * ‖Z r‖ :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun r _ ↦ abs_real_inner_le_norm (gR r) (Z r))
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun r ↦ ‖gR r‖) (fun r ↦ ‖Z r‖)
    have hinner_sq : (∑ r : R, ⟪gR r, Z r⟫) ^ 2 ≤ (∑ r : R, ‖gR r‖ ^ 2) * ∑ r : R, ‖Z r‖ ^ 2 := by
      have h1 : (∑ r : R, ⟪gR r, Z r⟫) ^ 2 ≤ (∑ r : R, ‖gR r‖ * ‖Z r‖) ^ 2 := by
        rw [← sq_abs (∑ r : R, ⟪gR r, Z r⟫)]
        exact (sq_le_sq₀ (abs_nonneg _)
          (Finset.sum_nonneg fun r _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr hsum_le
      exact le_trans h1 hcs
    rw [hS_eq, mul_pow, inv_pow, mul_pow]
    have hCnorm_eq : ((Fintype.card R : ℝ) ^ 2)⁻¹ * ((∑ r : R, ‖gR r‖ ^ 2) * ∑ r : R, ‖Z r‖ ^ 2) =
        Cnorm * V := by
      dsimp [Cnorm, V]
      ring
    calc
      (((1 - p) ^ 2 * (Fintype.card R : ℝ) ^ 2)⁻¹ : ℝ) * (∑ r : R, ⟪gR r, Z r⟫) ^ 2
        = ((1 - p) ^ 2)⁻¹ * ((Fintype.card R : ℝ) ^ 2)⁻¹ * (∑ r : R, ⟪gR r, Z r⟫) ^ 2 := by
            rw [mul_inv, mul_assoc]
      _ ≤ ((1 - p) ^ 2)⁻¹ * ((Fintype.card R : ℝ) ^ 2)⁻¹ *
            ((∑ r : R, ‖gR r‖ ^ 2) * ∑ r : R, ‖Z r‖ ^ 2) := by
          gcongr
      _ = ((1 - p)⁻¹ ^ 2) * Cnorm * V := by rw [inv_pow, mul_assoc, hCnorm_eq, ← mul_assoc]
  have hcov_pair : ∀ i j : ι,
      ((Fintype.card R : ℝ))⁻¹ * ∑ r : R, χ i r * χ j r =
        if i = j then p * (1 - p) else q₂ - (1 - p) ^ 2 := by
    intro i j
    let a : ι → R → ℝ := fun k r ↦ if ¬ mem k r then 1 else 0
    have ha_sum : ∀ k : ι, ∑ r : R, a k r = (1 - p) * Fintype.card R := fun k ↦ by
      have h1 : ∑ r : R, a k r = ((Finset.univ.filter fun r : R ↦ ¬ mem k r).card : ℝ) := by
        simp [a, Finset.sum_ite]
      rw [h1, hmiss_card k]
    have hχ_eq : ∀ k r, χ k r = (1 - p) - a k r := fun k r ↦ by
      dsimp [χ, a]
      split_ifs <;> ring
    have hprod_sum : ∑ r : R, χ i r * χ j r =
        (∑ r : R, a i r * a j r) - (1 - p) ^ 2 * Fintype.card R := by
      have hexp : ∀ r : R, χ i r * χ j r =
          a i r * a j r - (1 - p) * a i r - (1 - p) * a j r + (1 - p) ^ 2 := fun r ↦ by
        rw [hχ_eq i r, hχ_eq j r]
        ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ha_sum i, ha_sum j, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring
    rw [hprod_sum, mul_sub]
    split_ifs with hij
    · subst hij
      have haa : ∑ r : R, a i r * a i r = (1 - p) * Fintype.card R := by
        have : ∀ r : R, a i r * a i r = a i r := fun r ↦ by dsimp [a]; split_ifs <;> norm_num
        simp_rw [this]
        exact ha_sum i
      rw [haa]
      field_simp [hR_ne]
      ring
    · have hpair_card :
          ∑ r : R, a i r * a j r = q₂ * Fintype.card R := by
        have h1 : ∀ r : R, a i r * a j r =
            if ¬ mem i r ∧ ¬ mem j r then (1 : ℝ) else 0 := fun r ↦ by
          dsimp [a]
          by_cases h1 : ¬ mem i r <;> by_cases h2 : ¬ mem j r <;> simp [h1, h2]
        have h2 : ∑ r : R, a i r * a j r =
            ((Finset.univ.filter fun r : R ↦ ¬ mem i r ∧ ¬ mem j r).card : ℝ) := by
          simp_rw [h1, Finset.sum_ite]
          simp
        rw [h2, ← div_eq_iff hR_ne]
        exact hpair i j hij
      rw [hpair_card]
      field_simp [hR_ne]
  have hCnorm_le : Cnorm ≤ ((1 - p) - q₂) * S := by
    have hdiag_eq : p * (1 - p) - (q₂ - (1 - p) ^ 2) = (1 - p) - q₂ := by ring
    have hCnorm_exp : Cnorm = ((1 - p) - q₂) * S + (q₂ - (1 - p) ^ 2) * ‖∑ i : ι, u i‖ ^ 2 := by
      have hnorm_sum : ∀ r : R,
          ‖gR r‖ ^ 2 = ∑ i : ι, ∑ j : ι, (χ i r * χ j r) * ⟪u i, u j⟫ := fun r ↦ by
        dsimp [gR]
        rw [← real_inner_self_eq_norm_sq, sum_inner]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [inner_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [real_inner_smul_left, real_inner_smul_right]
        ring
      have hnorm_u_sum : ‖∑ i : ι, u i‖ ^ 2 = ∑ i : ι, ∑ j : ι, ⟪u i, u j⟫ := by
        rw [← real_inner_self_eq_norm_sq, sum_inner]
        refine Finset.sum_congr rfl fun i _ ↦ inner_sum Finset.univ u (u i)
      calc
        Cnorm = ((Fintype.card R : ℝ))⁻¹ *
            ∑ r : R, ∑ i : ι, ∑ j : ι, (χ i r * χ j r) * ⟪u i, u j⟫ := by
            dsimp [Cnorm]
            simp_rw [hnorm_sum]
        _ = ∑ i : ι, ∑ j : ι, (((Fintype.card R : ℝ))⁻¹ * ∑ r : R, χ i r * χ j r) * ⟪u i, u j⟫ := by
            rw [Finset.sum_comm]
            simp_rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp_rw [← mul_assoc]
            rw [← Finset.sum_mul]
        _ = ∑ i : ι, ∑ j : ι,
              ((if i = j then (1 - p) - q₂ else 0) + (q₂ - (1 - p) ^ 2)) * ⟪u i, u j⟫ := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            rw [hcov_pair i j]
            split_ifs
            · congr 1; linarith
            · ring
        _ = ∑ i : ι, ((1 - p) - q₂) * ⟪u i, u i⟫ +
              (q₂ - (1 - p) ^ 2) * ∑ i : ι, ∑ j : ι, ⟪u i, u j⟫ := by
            simp_rw [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
            rw [Finset.mul_sum (s := Finset.univ) (f := fun i ↦ ⟪u i, u i⟫)]
            congr 1
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.sum_eq_single i]
            · simp
            · intro j _ hij
              simp [hij.symm]
            · intro hi
              exact absurd (Finset.mem_univ i) hi
        _ = ((1 - p) - q₂) * S + (q₂ - (1 - p) ^ 2) * ‖∑ i : ι, u i‖ ^ 2 := by
            simp_rw [real_inner_self_eq_norm_sq, ← Finset.mul_sum, hnorm_u_sum]
            rfl
    have hnonpos : (q₂ - (1 - p) ^ 2) * ‖∑ i : ι, u i‖ ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hq2_le) (sq_nonneg _)
    linarith
  rcases (Finset.sum_nonneg fun i _ ↦ sq_nonneg (‖u i‖)).eq_or_lt with hS0 | hS_pos
  · rw [← hS0]
    exact mul_nonneg (div_nonneg (sub_nonneg.mpr hq2_le_q) (sq_nonneg _))
      (mul_nonneg (inv_nonneg.mpr hR_pos.le) (Finset.sum_nonneg fun r _ ↦ sq_nonneg _))
  · have hV_nonneg : 0 ≤ V :=
      mul_nonneg (inv_nonneg.mpr hR_pos.le) (Finset.sum_nonneg fun r _ ↦ sq_nonneg _)
    have hmain_sq : S ^ 2 ≤ ((1 - p)⁻¹ ^ 2) * (((1 - p) - q₂) * S) * V :=
      le_trans hS_sq_le (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hCnorm_le (sq_nonneg _)) hV_nonneg)
    have hmul : S * S ≤ (((1 - p) - q₂) / (1 - p) ^ 2 * V) * S := by
      have heq1 : S * S = S ^ 2 := by ring
      have heq2 : ((1 - p) - q₂) / (1 - p) ^ 2 * V * S =
          ((1 - p)⁻¹ ^ 2) * (((1 - p) - q₂) * S) * V := by
        rw [div_eq_mul_inv, inv_pow]; ring
      rw [heq1, heq2]
      exact hmain_sq
    exact le_of_mul_le_mul_right hmul hS_pos

end BaggingVarianceContraction

/-! ### Combinatorial identities and bounds for bootstrap and subbagging -/

section BaggingCombinatorics

private lemma bootstrap_miss_card {n m : ℕ} (i : Fin n) :
    ((Finset.univ.filter fun r : Fin m → Fin n ↦ ¬ ∃ k, r k = i).card : ℝ) /
        (Fintype.card (Fin m → Fin n) : ℝ) =
      1 - bootstrapInclusionProb n m := by
  classical
  have hn_pos : 0 < n := Fin.pos i
  have hn1 : 1 ≤ n := hn_pos
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  let S : Finset (Fin m → Fin n) := Fintype.piFinset fun _ : Fin m ↦ Finset.univ.erase i
  have hfilter : (Finset.univ.filter fun r : Fin m → Fin n ↦ ¬ ∃ k, r k = i) = S := by
    ext r
    simp [S, Finset.mem_filter, Fintype.mem_piFinset]
  have hcardS : S.card = (n - 1) ^ m := by
    simp [S]
  rw [hfilter, hcardS, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    Nat.cast_pow, Nat.cast_pow, Nat.cast_sub hn1, Nat.cast_one, ← div_pow,
    bootstrapInclusionProb_def, sub_sub_cancel]
  congr 1
  field_simp [hn_ne]

private lemma bootstrap_pair_miss_card {n m : ℕ} {i j : Fin n} (hij : i ≠ j) :
    ((Finset.univ.filter fun r : Fin m → Fin n ↦
        (¬ ∃ k, r k = i) ∧ (¬ ∃ k, r k = j)).card : ℝ) /
        (Fintype.card (Fin m → Fin n) : ℝ) =
      (1 - 2 / (n : ℝ)) ^ m := by
  classical
  have hn_pos : 0 < n := Fin.pos i
  have hn2 : 2 ≤ n := by
    by_contra! hlt
    have : n = 1 := by omega
    subst this
    exact hij (Subsingleton.elim i j)
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  let S : Finset (Fin m → Fin n) :=
    Fintype.piFinset fun _ : Fin m ↦ (Finset.univ.erase i).erase j
  have hfilter : (Finset.univ.filter fun r : Fin m → Fin n ↦
      (¬ ∃ k, r k = i) ∧ (¬ ∃ k, r k = j)) = S := by
    ext r
    simp only [S, Finset.mem_filter, Finset.mem_univ, Fintype.mem_piFinset, Finset.mem_erase,
      true_and, and_true, not_exists, ne_eq]
    exact ⟨fun ⟨hi, hj⟩ k ↦ ⟨hj k, hi k⟩, fun h ↦ ⟨fun k ↦ (h k).2, fun k ↦ (h k).1⟩⟩
  have hcard_er : ((Finset.univ.erase i).erase j).card = n - 2 := by
    have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    rw [Finset.card_erase_of_mem hj_mem, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin]
    omega
  have hcardS : S.card = (n - 2) ^ m := by
    simp [S, hcard_er]
  rw [hfilter, hcardS, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    Nat.cast_pow, Nat.cast_pow, Nat.cast_sub hn2, Nat.cast_ofNat, ← div_pow]
  congr 1
  field_simp [hn_ne]

private lemma bootstrap_ratio_bound {n m : ℕ} (hn : 2 ≤ n) :
    ((1 - bootstrapInclusionProb n m) - (1 - 2 / (n : ℝ)) ^ m) /
        (1 - bootstrapInclusionProb n m) ^ 2 ≤
      ((n : ℝ) / ((n : ℝ) - 1)) *
        (bootstrapInclusionProb n m / (1 - bootstrapInclusionProb n m)) := by
  let p := bootstrapInclusionProb n m
  have h1p : 1 - p = (1 - (n : ℝ)⁻¹) ^ m := by
    dsimp [p]
    rw [bootstrapInclusionProb_def, sub_sub_cancel]
  have h1p_pos : 0 < 1 - p := one_sub_bootstrapInclusionProb_pos hn
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  let a : ℝ := ((n : ℝ) - 2) / ((n : ℝ) - 1)
  let b : ℝ := ((n : ℝ) - 1) / (n : ℝ)
  have hb_eq : b = 1 - (n : ℝ)⁻¹ := by
    dsimp [b]
    field_simp [hn_pos.ne']
  have hab_eq : (1 - 2 / (n : ℝ)) = a * b := by
    dsimp [a, b]
    field_simp [hn_pos.ne', hn1_pos.ne']
  have hab_pow : (1 - 2 / (n : ℝ)) ^ m = a ^ m * (1 - p) := by
    rw [hab_eq, mul_pow, hb_eq, ← h1p]
  have ha0 : 0 ≤ a := div_nonneg (by linarith) hn1_pos.le
  have hab_le : a ≤ b := by
    dsimp [a, b]
    rw [div_le_div_iff₀ hn1_pos hn_pos]
    nlinarith
  have hsum_le : ∑ k ∈ Finset.range m, a ^ k ≤ ∑ k ∈ Finset.range m, b ^ k :=
    Finset.sum_le_sum fun k _ ↦ pow_le_pow_left₀ ha0 hab_le k
  have hgeom_a : 1 - a ^ m = ((n : ℝ) - 1)⁻¹ * ∑ k ∈ Finset.range m, a ^ k := by
    have ha1 : 1 - a = ((n : ℝ) - 1)⁻¹ := by
      dsimp [a]
      field_simp [hn1_pos.ne']
      ring
    have hg := geom_sum_mul a m
    have h1 : (1 - a) * ∑ k ∈ Finset.range m, a ^ k = 1 - a ^ m := by linarith
    rw [← h1, ha1]
  have hgeom_b : 1 - b ^ m = (n : ℝ)⁻¹ * ∑ k ∈ Finset.range m, b ^ k := by
    have hb1 : 1 - b = (n : ℝ)⁻¹ := by
      dsimp [b]
      field_simp [hn_pos.ne']
      ring
    have hg := geom_sum_mul b m
    have h1 : (1 - b) * ∑ k ∈ Finset.range m, b ^ k = 1 - b ^ m := by linarith
    rw [← h1, hb1]
  have hbound : 1 - a ^ m ≤ ((n : ℝ) / ((n : ℝ) - 1)) * p := by
    have hp_eq : p = 1 - b ^ m := by
      dsimp [p]
      rw [bootstrapInclusionProb_def, ← hb_eq]
    rw [hp_eq, hgeom_a, hgeom_b]
    calc
      ((n : ℝ) - 1)⁻¹ * ∑ k ∈ Finset.range m, a ^ k
        ≤ ((n : ℝ) - 1)⁻¹ * ∑ k ∈ Finset.range m, b ^ k :=
          mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hn1_pos.le)
      _ = ((n : ℝ) / ((n : ℝ) - 1)) * ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range m, b ^ k) := by
          field_simp [hn_pos.ne', hn1_pos.ne']
  have hnum : (1 - p) - (1 - 2 / (n : ℝ)) ^ m = (1 - p) * (1 - a ^ m) := by
    rw [hab_pow]
    ring
  change ((1 - p) - (1 - 2 / (n : ℝ)) ^ m) / (1 - p) ^ 2 ≤
    ((n : ℝ) / ((n : ℝ) - 1)) * (p / (1 - p))
  rw [hnum, div_le_iff₀ (sq_pos_of_pos h1p_pos)]
  calc
    (1 - p) * (1 - a ^ m) ≤ (1 - p) * (((n : ℝ) / ((n : ℝ) - 1)) * p) :=
      mul_le_mul_of_nonneg_left hbound h1p_pos.le
    _ = ((n : ℝ) / ((n : ℝ) - 1)) * (p / (1 - p)) * (1 - p) ^ 2 := by
        field_simp [h1p_pos.ne']

private lemma bootstrap_q2_le_sq {n m : ℕ} (hn : 2 ≤ n) :
    (1 - 2 / (n : ℝ)) ^ m ≤ (1 - bootstrapInclusionProb n m) ^ 2 := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : 0 ≤ 1 - 2 / (n : ℝ) := by
    have : 2 / (n : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hn2
    linarith
  have h2 : 1 - 2 / (n : ℝ) ≤ (1 - (n : ℝ)⁻¹) ^ 2 := by
    have : (1 - (n : ℝ)⁻¹) ^ 2 - (1 - 2 / (n : ℝ)) = ((n : ℝ)⁻¹) ^ 2 := by ring
    linarith [sq_nonneg ((n : ℝ)⁻¹)]
  calc
    (1 - 2 / (n : ℝ)) ^ m ≤ ((1 - (n : ℝ)⁻¹) ^ 2) ^ m := pow_le_pow_left₀ h1 h2 m
    _ = ((1 - (n : ℝ)⁻¹) ^ m) ^ 2 := by rw [← pow_mul, mul_comm 2 m, pow_mul]
    _ = (1 - bootstrapInclusionProb n m) ^ 2 := by
        rw [bootstrapInclusionProb_def, sub_sub_cancel]

private lemma descFactorial_mul_sub {n m : ℕ} (hmn : m ≤ n) :
    (n - m) * n.descFactorial m = n * (n - 1).descFactorial m := by
  induction m with
  | zero => simp
  | succ k ih =>
      have hk : k ≤ n := Nat.le_of_succ_le hmn
      have ih' := ih hk
      rw [Nat.descFactorial_succ, Nat.descFactorial_succ]
      have hsub : n - 1 - k = n - (k + 1) := by omega
      rw [hsub]
      calc
        (n - (k + 1)) * ((n - k) * n.descFactorial k)
          = (n - (k + 1)) * ((n - k) * n.descFactorial k) := rfl
        _ = (n - (k + 1)) * (n * (n - 1).descFactorial k) := by rw [ih']
        _ = n * ((n - (k + 1)) * (n - 1).descFactorial k) := by ring

private lemma subbagging_avoid_bij {m n : ℕ} (i : Fin n) {β : Type*} [AddCommMonoid β]
    (f : (Fin m ↪ Fin n) → β) :
    (Finset.univ.filter fun r : Fin m ↪ Fin n ↦ ¬ ∃ k, r k = i).card =
        Fintype.card (Fin m ↪ Fin (n - 1)) ∧
      ∑ r ∈ Finset.univ.filter (fun r : Fin m ↪ Fin n ↦ ¬ ∃ k, r k = i), f r =
        ∑ s : Fin m ↪ Fin (n - 1), f (s.trans (dropIthEmb i)) := by
  classical
  let M : Finset (Fin m ↪ Fin n) := Finset.univ.filter fun r ↦ ¬ ∃ k, r k = i
  let φ : (Fin m ↪ Fin (n - 1)) → (Fin m ↪ Fin n) := fun s ↦ s.trans (dropIthEmb i)
  have hφ_inj : Function.Injective φ := fun s₁ s₂ h ↦
    DFunLike.ext s₁ s₂ fun k ↦ (dropIthEmb i).injective (DFunLike.congr_fun h k)
  have hmem : ∀ s ∈ (Finset.univ : Finset (Fin m ↪ Fin (n - 1))), φ s ∈ M := by
    intro s _
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rintro ⟨k, hk⟩
    exact dropIthEmb_ne i (s k) hk
  have hsurj : ∀ r ∈ M,
      ∃ s, ∃ (_ : s ∈ (Finset.univ : Finset (Fin m ↪ Fin (n - 1)))), φ s = r := by
    intro r hr
    rw [Finset.mem_filter] at hr
    have hne : ∀ k, r k ≠ i := fun k hk ↦ hr.2 ⟨k, hk⟩
    let sFun : Fin m → Fin (n - 1) := fun k ↦
      Classical.choose (exists_dropIthEmb_eq_of_ne (hne k))
    have hs_spec : ∀ k, dropIthEmb i (sFun k) = r k := fun k ↦
      Classical.choose_spec (exists_dropIthEmb_eq_of_ne (hne k))
    have hs_inj : Function.Injective sFun := fun k₁ k₂ hk ↦
      r.injective (by rw [← hs_spec k₁, ← hs_spec k₂, hk])
    exact ⟨⟨sFun, hs_inj⟩, Finset.mem_univ _, DFunLike.ext _ _ fun k ↦ hs_spec k⟩
  exact ⟨(Finset.card_bij (s := Finset.univ) (t := M) (fun s _ ↦ φ s) hmem
      (fun _ _ _ _ h ↦ hφ_inj h) hsurj).symm,
    (Finset.sum_bij (s := Finset.univ) (t := M) (fun s _ ↦ φ s) hmem
      (fun _ _ _ _ h ↦ hφ_inj h) hsurj (fun _ _ ↦ rfl)).symm⟩

private lemma subbagging_miss_card {n m : ℕ} (hmn : m ≤ n) (i : Fin n) :
    ((Finset.univ.filter fun r : Fin m ↪ Fin n ↦ ¬ ∃ k, r k = i).card : ℝ) /
        (Fintype.card (Fin m ↪ Fin n) : ℝ) =
      1 - subbaggingInclusionProb n m := by
  have hn_pos : 0 < n := Fin.pos i
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  have hS_card := (subbagging_avoid_bij (m := m) i (fun _ ↦ (0 : ℕ))).1
  rw [hS_card, Fintype.card_embedding_eq, Fintype.card_embedding_eq, Fintype.card_fin,
    Fintype.card_fin, Fintype.card_fin]
  have hpos_desc : (0 : ℝ) < n.descFactorial m := by
    exact_mod_cast Nat.descFactorial_pos.mpr hmn
  have hid : ((n - m : ℕ) : ℝ) * (n.descFactorial m : ℝ) =
      (n : ℝ) * ((n - 1).descFactorial m : ℝ) := by
    exact_mod_cast descFactorial_mul_sub hmn
  rw [subbaggingInclusionProb_def, div_eq_iff hpos_desc.ne', sub_mul]
  have hcast : ((n - m : ℕ) : ℝ) = (n : ℝ) - m := by
    rw [Nat.cast_sub hmn]
  calc
    (((n - 1).descFactorial m : ℝ))
      = ((n : ℝ) * ((n - 1).descFactorial m : ℝ)) / (n : ℝ) := by field_simp [hn_ne]
    _ = (((n - m : ℕ) : ℝ) * (n.descFactorial m : ℝ)) / (n : ℝ) := by rw [hid]
    _ = ((n : ℝ) - m) * (n.descFactorial m : ℝ) / (n : ℝ) := by rw [hcast]
    _ = 1 * (n.descFactorial m : ℝ) - (m : ℝ) / (n : ℝ) * (n.descFactorial m : ℝ) := by
        field_simp [hn_ne]

private lemma subbagging_pair_miss_card {n m : ℕ} (hmn : m < n) {i j : Fin n} (hij : i ≠ j) :
    ((Finset.univ.filter fun r : Fin m ↪ Fin n ↦
        (¬ ∃ k, r k = i) ∧ (¬ ∃ k, r k = j)).card : ℝ) /
        (Fintype.card (Fin m ↪ Fin n) : ℝ) =
      (((n : ℝ) - m) * ((n : ℝ) - m - 1)) / ((n : ℝ) * ((n : ℝ) - 1)) := by
  classical
  have hn2 : 2 ≤ n := by
    by_contra! hlt
    have : n ≤ 1 := by omega
    have hpos : 0 < n := Fin.pos i
    have : n = 1 := by omega
    subst this
    exact hij (Subsingleton.elim i j)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast lt_of_lt_of_le (by norm_num) hn2
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    linarith
  let A := {a : Fin n // a ≠ i ∧ a ≠ j}
  have hA_card : Fintype.card A = n - 2 := by
    change Fintype.card {a : Fin n // a ≠ i ∧ a ≠ j} = n - 2
    rw [Fintype.card_subtype]
    have hsub : (Finset.univ.filter fun a : Fin n ↦ a ≠ i ∧ a ≠ j) =
        (Finset.univ.erase i).erase j := by
      ext a
      simp [Finset.mem_erase, and_comm]
    have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    rw [hsub, Finset.card_erase_of_mem hj_mem, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin]
    omega
  let S : Finset (Fin m ↪ Fin n) :=
    Finset.univ.filter fun r ↦ (¬ ∃ k, r k = i) ∧ (¬ ∃ k, r k = j)
  let φ : (Fin m ↪ A) → (Fin m ↪ Fin n) := fun s ↦ s.trans ⟨Subtype.val, Subtype.val_injective⟩
  have hφ_inj : Function.Injective φ := fun s₁ s₂ h ↦
    DFunLike.ext s₁ s₂ fun k ↦ Subtype.ext (DFunLike.congr_fun h k)
  have hS_card : S.card = Fintype.card (Fin m ↪ A) := by
    refine (Finset.card_bij (s := Finset.univ) (t := S) (fun s _ ↦ φ s) ?_
      (fun _ _ _ _ h ↦ hφ_inj h) ?_).symm
    · intro s _
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_, ?_⟩
      · rintro ⟨k, hk⟩
        exact (s k).2.1 hk
      · rintro ⟨k, hk⟩
        exact (s k).2.2 hk
    · intro r hr
      rw [Finset.mem_filter] at hr
      let sFun : Fin m → A := fun k ↦
        ⟨r k, fun hk ↦ hr.2.1 ⟨k, hk⟩, fun hk ↦ hr.2.2 ⟨k, hk⟩⟩
      have hs_inj : Function.Injective sFun := fun k₁ k₂ hk ↦
        r.injective (congrArg Subtype.val hk)
      refine ⟨⟨sFun, hs_inj⟩, Finset.mem_univ _, ?_⟩
      exact DFunLike.ext _ _ fun _ ↦ rfl
  change (S.card : ℝ) / (Fintype.card (Fin m ↪ Fin n) : ℝ) = _
  rw [hS_card, Fintype.card_embedding_eq, Fintype.card_embedding_eq, Fintype.card_fin,
    Fintype.card_fin, hA_card]
  have hpos_desc : (0 : ℝ) < n.descFactorial m := by
    exact_mod_cast Nat.descFactorial_pos.mpr hmn.le
  have hid1 : ((n - m : ℕ) : ℝ) * (n.descFactorial m : ℝ) =
      (n : ℝ) * ((n - 1).descFactorial m : ℝ) := by
    exact_mod_cast descFactorial_mul_sub hmn.le
  have hmn1 : m ≤ n - 1 := Nat.le_pred_of_lt hmn
  have hid2 : (((n - 1) - m : ℕ) : ℝ) * ((n - 1).descFactorial m : ℝ) =
      ((n - 1 : ℕ) : ℝ) * (((n - 1) - 1).descFactorial m : ℝ) := by
    exact_mod_cast descFactorial_mul_sub hmn1
  have hnm_cast : ((n - m : ℕ) : ℝ) = (n : ℝ) - m := by rw [Nat.cast_sub hmn.le]
  have hnm1_cast : (((n - 1) - m : ℕ) : ℝ) = (n : ℝ) - m - 1 := by
    have : n - 1 - m = n - (m + 1) := by omega
    rw [this, Nat.cast_sub hmn]
    push_cast
    ring
  have hn1_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hn2_eq : (n - 1) - 1 = n - 2 := rfl
  rw [hn2_eq] at hid2
  rw [hnm1_cast, hn1_cast] at hid2
  rw [hnm_cast] at hid1
  rw [div_eq_div_iff hpos_desc.ne' (mul_ne_zero hn_pos.ne' hn1_pos.ne')]
  nlinarith

private lemma subbagging_q2_le_sq {n m : ℕ} (hn : 2 ≤ n) (hmn : m < n) :
    (((n : ℝ) - m) * ((n : ℝ) - m - 1)) / ((n : ℝ) * ((n : ℝ) - 1)) ≤
      (1 - subbaggingInclusionProb n m) ^ 2 := by
  have hn2' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hm_nonneg : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hm_lt : (m : ℝ) < n := Nat.cast_lt.mpr hmn
  have h1p : 1 - subbaggingInclusionProb n m = ((n : ℝ) - m) / (n : ℝ) := by
    rw [subbaggingInclusionProb_def]
    field_simp [hn_pos.ne']
  rw [h1p, div_pow, div_le_div_iff₀ (mul_pos hn_pos hn1_pos) (sq_pos_of_pos hn_pos)]
  have hdiff : ((n : ℝ) - m) ^ 2 * ((n : ℝ) * ((n : ℝ) - 1)) -
      ((n : ℝ) - m) * ((n : ℝ) - m - 1) * (n : ℝ) ^ 2 =
      ((n : ℝ) - m) * (m : ℝ) * (n : ℝ) := by ring
  have hnonneg : 0 ≤ ((n : ℝ) - m) * (m : ℝ) * (n : ℝ) := by
    have : 0 ≤ (n : ℝ) - m := by linarith
    positivity
  linarith

private lemma subbagging_ratio_bound {n m : ℕ} (hn : 2 ≤ n) (hmn : m < n) :
    ((1 - subbaggingInclusionProb n m) -
        (((n : ℝ) - m) * ((n : ℝ) - m - 1)) / ((n : ℝ) * ((n : ℝ) - 1))) /
        (1 - subbaggingInclusionProb n m) ^ 2 ≤
      ((n : ℝ) / ((n : ℝ) - 1)) *
        (subbaggingInclusionProb n m / (1 - subbaggingInclusionProb n m)) := by
  have hn2' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have h1p_pos : 0 < 1 - subbaggingInclusionProb n m := one_sub_subbaggingInclusionProb_pos hmn
  rw [subbaggingInclusionProb_def] at h1p_pos ⊢
  have hnm_pos : (0 : ℝ) < (n : ℝ) - m := by
    have : (m : ℝ) < n := Nat.cast_lt.mpr hmn
    linarith
  have h1 : 1 - (m : ℝ) / (n : ℝ) = ((n : ℝ) - m) / (n : ℝ) := by field_simp [hn_pos.ne']
  rw [h1]
  have heq :
      (((n : ℝ) - m) / (n : ℝ) -
        ((n : ℝ) - m) * ((n : ℝ) - m - 1) / ((n : ℝ) * ((n : ℝ) - 1))) /
        (((n : ℝ) - m) / (n : ℝ)) ^ 2 =
      ((n : ℝ) / ((n : ℝ) - 1)) * ((m : ℝ) / (n : ℝ) / (((n : ℝ) - m) / (n : ℝ))) := by
    field_simp [hn_pos.ne', hn1_pos.ne', hnm_pos.ne']
    ring
  exact le_of_eq heq

end BaggingCombinatorics

/-! ### Leave-one-out bag equivalences and Theorems 5 and 7 (`thm:bagging-stability`, `thm:main`) -/

section BaggingTailStability

private lemma bootstrap_avoid_bij {m n : ℕ} (i : Fin n) {β : Type*} [AddCommMonoid β]
    (f : (Fin m → Fin n) → β) :
    (Finset.univ.filter fun r : Fin m → Fin n ↦ ¬ ∃ k, r k = i).card =
        Fintype.card (Fin m → Fin (n - 1)) ∧
      ∑ r ∈ Finset.univ.filter (fun r : Fin m → Fin n ↦ ¬ ∃ k, r k = i), f r =
        ∑ s : Fin m → Fin (n - 1), f (dropIthEmb i ∘ s) := by
  classical
  let M : Finset (Fin m → Fin n) := Finset.univ.filter fun r ↦ ¬ ∃ k, r k = i
  let φ : (Fin m → Fin (n - 1)) → (Fin m → Fin n) := fun s ↦ dropIthEmb i ∘ s
  have hφ_inj : Function.Injective φ := fun s₁ s₂ h ↦
    funext fun k ↦ (dropIthEmb i).injective (congr_fun h k)
  have hmem : ∀ s ∈ (Finset.univ : Finset (Fin m → Fin (n - 1))), φ s ∈ M := by
    intro s _
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rintro ⟨k, hk⟩
    exact dropIthEmb_ne i (s k) hk
  have hsurj : ∀ r ∈ M,
      ∃ s, ∃ (_ : s ∈ (Finset.univ : Finset (Fin m → Fin (n - 1)))), φ s = r := by
    intro r hr
    rw [Finset.mem_filter] at hr
    have hne : ∀ k, r k ≠ i := fun k hk ↦ hr.2 ⟨k, hk⟩
    exact ⟨fun k ↦ Classical.choose (exists_dropIthEmb_eq_of_ne (hne k)),
      Finset.mem_univ _, funext fun k ↦ Classical.choose_spec (exists_dropIthEmb_eq_of_ne (hne k))⟩
  exact ⟨(Finset.card_bij (s := Finset.univ) (t := M) (fun s _ ↦ φ s) hmem
      (fun _ _ _ _ h ↦ hφ_inj h) hsurj).symm,
    (Finset.sum_bij (s := Finset.univ) (t := M) (fun s _ ↦ φ s) hmem
      (fun _ _ _ _ h ↦ hφ_inj h) hsurj (fun _ _ ↦ rfl)).symm⟩

private lemma bootstrapBagging_loo_eq {𝒳 : Type*} {L m n : ℕ} (hn : 2 ≤ n)
    (A : ∀ k : ℕ, (Fin k → 𝒳 × Fin L) → 𝒳 → Convexity.StdSimplex ℝ (Fin L))
    (D : Fin n → 𝒳 × Fin L) (x : 𝒳) (i : Fin n) :
    let M : Finset (Fin m → Fin n) := Finset.univ.filter fun r ↦ ¬ ∃ k, r k = i
    ((M.card : ℝ))⁻¹ • ∑ r ∈ M, simplexToEuclidean (A m (bagDataset D r) x) =
      simplexToEuclidean (bootstrapBagging A m (n - 1) (dropIth D i) x) := by
  intro M
  have hn1 : 0 < n - 1 := by omega
  let _ : Nonempty (Fin (n - 1)) := ⟨⟨0, hn1⟩⟩
  have hbij := bootstrap_avoid_bij i
    (fun r : Fin m → Fin n ↦ simplexToEuclidean (A m (bagDataset D r) x))
  rw [bootstrapBagging_of_pos A m hn1 (dropIth D i) x, simplexToEuclidean_simplexAverage,
    hbij.1, hbij.2]
  simp only [bagDataset_dropIth]

private lemma subbagging_loo_eq {𝒳 : Type*} {L m n : ℕ} (hmn : m < n)
    (A : ∀ k : ℕ, (Fin k → 𝒳 × Fin L) → 𝒳 → Convexity.StdSimplex ℝ (Fin L))
    (D : Fin n → 𝒳 × Fin L) (x : 𝒳) (i : Fin n) :
    let M : Finset (Fin m ↪ Fin n) := Finset.univ.filter fun r ↦ ¬ ∃ k, r k = i
    ((M.card : ℝ))⁻¹ • ∑ r ∈ M, simplexToEuclidean (A m (bagDataset D r) x) =
      simplexToEuclidean (subbagging A m (n - 1) (dropIth D i) x) := by
  intro M
  have hmn1 : m ≤ n - 1 := Nat.le_pred_of_lt hmn
  let _ : Nonempty (Fin m ↪ Fin (n - 1)) := ⟨⟨Fin.castLE hmn1, Fin.castLE_injective hmn1⟩⟩
  have hbij := subbagging_avoid_bij i
    (fun r : Fin m ↪ Fin n ↦ simplexToEuclidean (A m (bagDataset D r) x))
  rw [subbagging_of_le A hmn1 (dropIth D i) x, simplexToEuclidean_simplexAverage,
    hbij.1, hbij.2]
  simp only [bagDataset_dropIth, Function.Embedding.coe_trans, Function.comp_def]

/-- Leave-one-out squared-distance bound for bootstrap bagging: for $n \ge 2$, $L \ge 1$, any bag
size $m$, any base learning algorithm $\mathcal{A}$, any dataset $\mathcal{D}$ of size $n$, and
any test feature $x \in \mathcal{X}$,
$$\sum_{i=1}^n \|\widetilde{\mathcal{A}}_m(\mathcal{D})(x) -
\widetilde{\mathcal{A}}_m(\mathcal{D}^{\setminus i})(x)\|^2 \le
\frac{n}{n-1}\left(1 - \frac{1}{L}\right) \frac{p_{n,m}}{1 - p_{n,m}}.$$ -/
theorem sum_dist_sq_bootstrapBagging_le {𝒳 : Type*} {L m n : ℕ} [NeZero L] (hn : 2 ≤ n)
    (A : ∀ k : ℕ, (Fin k → 𝒳 × Fin L) → 𝒳 → Convexity.StdSimplex ℝ (Fin L))
    (D : Fin n → 𝒳 × Fin L) (x : 𝒳) :
    ∑ i : Fin n,
      dist (simplexToEuclidean (bootstrapBagging A m n D x))
        (simplexToEuclidean (bootstrapBagging A m (n - 1) (dropIth D i) x)) ^ 2 ≤
      ((n : ℝ) / ((n : ℝ) - 1)) * (1 - (1 : ℝ) / (L : ℝ)) *
        (bootstrapInclusionProb n m / (1 - bootstrapInclusionProb n m)) := by
  classical
  have hn_pos : 0 < n := lt_of_lt_of_le (by norm_num) hn
  let _ : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
  let g : (Fin m → Fin n) → Convexity.StdSimplex ℝ (Fin L) := fun r ↦ A m (bagDataset D r) x
  let f : (Fin m → Fin n) → EuclideanSpace ℝ (Fin L) := fun r ↦ simplexToEuclidean (g r)
  let mem : Fin n → (Fin m → Fin n) → Prop := fun i r ↦ ∃ k, r k = i
  let p := bootstrapInclusionProb n m
  let q₂ : ℝ := (1 - 2 / (n : ℝ)) ^ m
  have hp1 : p < 1 := by
    have := one_sub_bootstrapInclusionProb_pos (m := m) hn
    linarith
  have hq2_le_q : q₂ ≤ 1 - p := by
    have h1 := bootstrap_q2_le_sq (m := m) hn
    have h1p_nonneg : 0 ≤ 1 - p := (one_sub_bootstrapInclusionProb_pos (m := m) hn).le
    have h1p_le_one : 1 - p ≤ 1 := by
      have := bootstrapInclusionProb_nonneg (m := m) (Nat.one_le_of_lt hn_pos)
      linarith
    nlinarith
  have hloo := leaveOneOut_sq_sum_le_of_symmetric_mem mem f hp1
    (fun i ↦ bootstrap_miss_card i) (fun i j hij ↦ bootstrap_pair_miss_card hij)
    (bootstrap_q2_le_sq hn) hq2_le_q
  have hvar := average_norm_sub_sq_simplex_le g
  have hratio := bootstrap_ratio_bound (m := m) hn
  have h1p_pos : 0 < 1 - p := one_sub_bootstrapInclusionProb_pos hn
  have hvar_nonneg : 0 ≤
      ((Fintype.card (Fin m → Fin n) : ℝ))⁻¹ *
        ∑ r : Fin m → Fin n, ‖f r - ((Fintype.card (Fin m → Fin n) : ℝ))⁻¹ • ∑ s, f s‖ ^ 2 :=
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun r _ ↦ sq_nonneg _)
  have hLHS : ∑ i : Fin n,
      dist (simplexToEuclidean (bootstrapBagging A m n D x))
        (simplexToEuclidean (bootstrapBagging A m (n - 1) (dropIth D i) x)) ^ 2 =
      ∑ i : Fin n,
        ‖((Fintype.card (Fin m → Fin n) : ℝ))⁻¹ • ∑ r, f r -
          (((Finset.univ.filter fun r : Fin m → Fin n ↦ ¬ mem i r).card : ℝ))⁻¹ •
            ∑ r ∈ Finset.univ.filter fun r : Fin m → Fin n ↦ ¬ mem i r, f r‖ ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [dist_eq_norm, bootstrapBagging_of_pos A m hn_pos D x, simplexToEuclidean_simplexAverage,
      bootstrapBagging_loo_eq hn A D x i]
  rw [hLHS]
  calc
    _ ≤ (((1 - p) - q₂) / (1 - p) ^ 2) *
          (((Fintype.card (Fin m → Fin n) : ℝ))⁻¹ *
            ∑ r : Fin m → Fin n, ‖f r - ((Fintype.card (Fin m → Fin n) : ℝ))⁻¹ • ∑ s, f s‖ ^ 2) :=
        hloo
    _ ≤ (((n : ℝ) / ((n : ℝ) - 1)) * (p / (1 - p))) * (1 - (1 : ℝ) / (L : ℝ)) :=
        mul_le_mul hratio hvar hvar_nonneg
          (mul_nonneg (div_nonneg (by positivity)
              (by linarith [show (2 : ℝ) ≤ n by exact_mod_cast hn]))
            (div_nonneg (bootstrapInclusionProb_nonneg (Nat.one_le_of_lt hn_pos)) h1p_pos.le))
    _ = ((n : ℝ) / ((n : ℝ) - 1)) * (1 - (1 : ℝ) / (L : ℝ)) *
          (bootstrapInclusionProb n m / (1 - bootstrapInclusionProb n m)) := by
        dsimp [p]
        ring

/-- For $n \ge 2$, $L \ge 1$, any bag size $m$, any $\varepsilon > 0$, and any base learning
algorithm $\mathcal{A}$, the derandomized bootstrap-bagged algorithm $\widetilde{\mathcal{A}}_m$
has tail stability $(\varepsilon, \delta)$ at sample size $n$ with
$$\delta = \varepsilon^{-2} \cdot \frac{1 - 1/L}{n - 1} \cdot
\frac{p_{n,m}^{\mathrm{boot}}}{1 - p_{n,m}^{\mathrm{boot}}}.$$ -/
theorem hasTailStability_bootstrapBagging {𝒳 : Type*} {L m n : ℕ} [NeZero L] (hn : 2 ≤ n)
    (A : ∀ k : ℕ, (Fin k → 𝒳 × Fin L) → 𝒳 → Convexity.StdSimplex ℝ (Fin L))
    {ε : ℝ} (hε : 0 < ε) :
    HasTailStability (bootstrapBagging A m) n ε
      ((ε ^ 2)⁻¹ * ((1 - (1 : ℝ) / (L : ℝ)) / ((n : ℝ) - 1)) *
        (bootstrapInclusionProb n m / (1 - bootstrapInclusionProb n m))) := by
  classical
  rw [hasTailStability_def]
  intro D x
  have hn_pos : 0 < n := lt_of_lt_of_le (by norm_num) hn
  have hn_cast : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hsum_sq := sum_dist_sq_bootstrapBagging_le (m := m) hn A D x
  have hmarkov :
      (∑ i : Fin n,
        if ε ≤ dist (simplexToEuclidean (bootstrapBagging A m n D x))
            (simplexToEuclidean (bootstrapBagging A m (n - 1) (dropIth D i) x))
          then (1 : ℝ) else 0) * ε ^ 2 ≤
        ∑ i : Fin n,
          dist (simplexToEuclidean (bootstrapBagging A m n D x))
            (simplexToEuclidean (bootstrapBagging A m (n - 1) (dropIth D i) x)) ^ 2 := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    split_ifs with hge
    · rw [one_mul]
      exact (sq_le_sq₀ hε.le dist_nonneg).mpr hge
    · rw [zero_mul]
      exact sq_nonneg _
  have hle_div :
      (∑ i : Fin n,
        if ε ≤ dist (simplexToEuclidean (bootstrapBagging A m n D x))
            (simplexToEuclidean (bootstrapBagging A m (n - 1) (dropIth D i) x))
          then (1 : ℝ) else 0) ≤
      (ε ^ 2)⁻¹ *
        (((n : ℝ) / ((n : ℝ) - 1)) * (1 - (1 : ℝ) / (L : ℝ)) *
          (bootstrapInclusionProb n m / (1 - bootstrapInclusionProb n m))) := by
    rw [← div_eq_inv_mul, le_div_iff₀ (sq_pos_of_pos hε)]
    exact le_trans hmarkov hsum_sq
  calc
    (n : ℝ)⁻¹ * ∑ i : Fin n,
        (if ε ≤ dist (simplexToEuclidean (bootstrapBagging A m n D x))
            (simplexToEuclidean (bootstrapBagging A m (n - 1) (dropIth D i) x))
          then (1 : ℝ) else 0)
      ≤ (n : ℝ)⁻¹ * ((ε ^ 2)⁻¹ *
          (((n : ℝ) / ((n : ℝ) - 1)) * (1 - (1 : ℝ) / (L : ℝ)) *
            (bootstrapInclusionProb n m / (1 - bootstrapInclusionProb n m)))) :=
        mul_le_mul_of_nonneg_left hle_div (inv_nonneg.mpr hn_cast.le)
    _ = (ε ^ 2)⁻¹ * ((1 - (1 : ℝ) / (L : ℝ)) / ((n : ℝ) - 1)) *
          (bootstrapInclusionProb n m / (1 - bootstrapInclusionProb n m)) := by
        field_simp [hn_cast.ne', (show (n : ℝ) - 1 ≠ 0 by linarith)]

/-- For $n \ge 2$, $L \ge 1$, any bag size $m$, any $\varepsilon > 0$, and any base learning
algorithm $\mathcal{A}$, the two-stage classifier
$\argmax^\varepsilon \circ \widetilde{\mathcal{A}}_m$ with bootstrap bagging satisfies selection
stability $\delta$ at sample size $n$ with
$$\delta = \varepsilon^{-2} \cdot \frac{1 - 1/L}{n - 1} \cdot
\frac{p_{n,m}^{\mathrm{boot}}}{1 - p_{n,m}^{\mathrm{boot}}}.$$ -/
theorem hasSelectionStability_inflatedArgmax_bootstrapBagging {𝒳 : Type*} {L m n : ℕ} [NeZero L]
    (hn : 2 ≤ n)
    (A : ∀ k : ℕ, (Fin k → 𝒳 × Fin L) → 𝒳 → Convexity.StdSimplex ℝ (Fin L))
    {ε : ℝ} (hε : 0 < ε) :
    HasSelectionStability
      (twoStageClassifier (fun w ↦ inflatedArgmax ε (simplexToEuclidean w))
        (bootstrapBagging A m))
      n
      ((ε ^ 2)⁻¹ * ((1 - (1 : ℝ) / (L : ℝ)) / ((n : ℝ) - 1)) *
        (bootstrapInclusionProb n m / (1 - bootstrapInclusionProb n m))) :=
  hasSelectionStability_twoStageClassifier (hasTailStability_bootstrapBagging hn A hε)
    (isEpsCompatible_inflatedArgmax hε)

/-- Leave-one-out squared-distance bound for subbagging: for $n \ge 2$, $m < n$, $L \ge 1$, any
base learning algorithm $\mathcal{A}$, any dataset $\mathcal{D}$ of size $n$, and any test feature
$x \in \mathcal{X}$,
$$\sum_{i=1}^n \|\widetilde{\mathcal{A}}_m(\mathcal{D})(x) -
\widetilde{\mathcal{A}}_m(\mathcal{D}^{\setminus i})(x)\|^2 \le
\frac{n}{n-1}\left(1 - \frac{1}{L}\right)
\frac{p_{n,m}^{\mathrm{sub}}}{1 - p_{n,m}^{\mathrm{sub}}}.$$ -/
theorem sum_dist_sq_subbagging_le {𝒳 : Type*} {L m n : ℕ} [NeZero L]
    (hn : 2 ≤ n) (hmn : m < n)
    (A : ∀ k : ℕ, (Fin k → 𝒳 × Fin L) → 𝒳 → Convexity.StdSimplex ℝ (Fin L))
    (D : Fin n → 𝒳 × Fin L) (x : 𝒳) :
    ∑ i : Fin n,
      dist (simplexToEuclidean (subbagging A m n D x))
        (simplexToEuclidean (subbagging A m (n - 1) (dropIth D i) x)) ^ 2 ≤
      ((n : ℝ) / ((n : ℝ) - 1)) * (1 - (1 : ℝ) / (L : ℝ)) *
        (subbaggingInclusionProb n m / (1 - subbaggingInclusionProb n m)) := by
  classical
  let _ : Nonempty (Fin m ↪ Fin n) := ⟨⟨Fin.castLE hmn.le, Fin.castLE_injective hmn.le⟩⟩
  let g : (Fin m ↪ Fin n) → Convexity.StdSimplex ℝ (Fin L) := fun r ↦ A m (bagDataset D r) x
  let f : (Fin m ↪ Fin n) → EuclideanSpace ℝ (Fin L) := fun r ↦ simplexToEuclidean (g r)
  let mem : Fin n → (Fin m ↪ Fin n) → Prop := fun i r ↦ ∃ k, r k = i
  let p := subbaggingInclusionProb n m
  let q₂ : ℝ := (((n : ℝ) - m) * ((n : ℝ) - m - 1)) / ((n : ℝ) * ((n : ℝ) - 1))
  have hp1 : p < 1 := by
    have := one_sub_subbaggingInclusionProb_pos hmn
    linarith
  have hq2_le_q : q₂ ≤ 1 - p := by
    have h1 := subbagging_q2_le_sq hn hmn
    have h1p_nonneg : 0 ≤ 1 - p := (one_sub_subbaggingInclusionProb_pos hmn).le
    have h1p_le_one : 1 - p ≤ 1 := by
      have := subbaggingInclusionProb_nonneg n m
      linarith
    nlinarith
  have hloo := leaveOneOut_sq_sum_le_of_symmetric_mem mem f hp1
    (fun i ↦ subbagging_miss_card hmn.le i) (fun i j hij ↦ subbagging_pair_miss_card hmn hij)
    (subbagging_q2_le_sq hn hmn) hq2_le_q
  have hvar := average_norm_sub_sq_simplex_le g
  have hratio := subbagging_ratio_bound hn hmn
  have h1p_pos : 0 < 1 - p := one_sub_subbaggingInclusionProb_pos hmn
  have hvar_nonneg : 0 ≤
      ((Fintype.card (Fin m ↪ Fin n) : ℝ))⁻¹ *
        ∑ r : Fin m ↪ Fin n, ‖f r - ((Fintype.card (Fin m ↪ Fin n) : ℝ))⁻¹ • ∑ s, f s‖ ^ 2 :=
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun r _ ↦ sq_nonneg _)
  have hLHS : ∑ i : Fin n,
      dist (simplexToEuclidean (subbagging A m n D x))
        (simplexToEuclidean (subbagging A m (n - 1) (dropIth D i) x)) ^ 2 =
      ∑ i : Fin n,
        ‖((Fintype.card (Fin m ↪ Fin n) : ℝ))⁻¹ • ∑ r, f r -
          (((Finset.univ.filter fun r : Fin m ↪ Fin n ↦ ¬ mem i r).card : ℝ))⁻¹ •
            ∑ r ∈ Finset.univ.filter fun r : Fin m ↪ Fin n ↦ ¬ mem i r, f r‖ ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [dist_eq_norm, subbagging_of_le A hmn.le D x, simplexToEuclidean_simplexAverage,
      subbagging_loo_eq hmn A D x i]
  rw [hLHS]
  calc
    _ ≤ (((1 - p) - q₂) / (1 - p) ^ 2) *
          (((Fintype.card (Fin m ↪ Fin n) : ℝ))⁻¹ *
            ∑ r : Fin m ↪ Fin n, ‖f r - ((Fintype.card (Fin m ↪ Fin n) : ℝ))⁻¹ • ∑ s, f s‖ ^ 2) :=
        hloo
    _ ≤ (((n : ℝ) / ((n : ℝ) - 1)) * (p / (1 - p))) * (1 - (1 : ℝ) / (L : ℝ)) :=
        mul_le_mul hratio hvar hvar_nonneg
          (mul_nonneg (div_nonneg (by positivity)
              (by linarith [show (2 : ℝ) ≤ n by exact_mod_cast hn]))
            (div_nonneg (subbaggingInclusionProb_nonneg n m) h1p_pos.le))
    _ = ((n : ℝ) / ((n : ℝ) - 1)) * (1 - (1 : ℝ) / (L : ℝ)) *
          (subbaggingInclusionProb n m / (1 - subbaggingInclusionProb n m)) := by
        dsimp [p]
        ring

/-- For $n \ge 2$, $m < n$, $L \ge 1$, any $\varepsilon > 0$, and any base learning algorithm
$\mathcal{A}$, the derandomized subbagged algorithm $\widetilde{\mathcal{A}}_m$ has tail stability
$(\varepsilon, \delta)$ at sample size $n$ with
$$\delta = \varepsilon^{-2} \cdot \frac{1 - 1/L}{n - 1} \cdot
\frac{p_{n,m}^{\mathrm{sub}}}{1 - p_{n,m}^{\mathrm{sub}}}.$$ -/
theorem hasTailStability_subbagging {𝒳 : Type*} {L m n : ℕ} [NeZero L] (hn : 2 ≤ n) (hmn : m < n)
    (A : ∀ k : ℕ, (Fin k → 𝒳 × Fin L) → 𝒳 → Convexity.StdSimplex ℝ (Fin L))
    {ε : ℝ} (hε : 0 < ε) :
    HasTailStability (subbagging A m) n ε
      ((ε ^ 2)⁻¹ * ((1 - (1 : ℝ) / (L : ℝ)) / ((n : ℝ) - 1)) *
        (subbaggingInclusionProb n m / (1 - subbaggingInclusionProb n m))) := by
  classical
  rw [hasTailStability_def]
  intro D x
  have hn_pos : 0 < n := lt_of_lt_of_le (by norm_num) hn
  have hn_cast : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hn2' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hsum_sq := sum_dist_sq_subbagging_le (m := m) hn hmn A D x
  have hmarkov :
      (∑ i : Fin n,
        if ε ≤ dist (simplexToEuclidean (subbagging A m n D x))
            (simplexToEuclidean (subbagging A m (n - 1) (dropIth D i) x))
          then (1 : ℝ) else 0) * ε ^ 2 ≤
        ∑ i : Fin n,
          dist (simplexToEuclidean (subbagging A m n D x))
            (simplexToEuclidean (subbagging A m (n - 1) (dropIth D i) x)) ^ 2 := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    split_ifs with hge
    · rw [one_mul]
      exact (sq_le_sq₀ hε.le dist_nonneg).mpr hge
    · rw [zero_mul]
      exact sq_nonneg _
  have hle_div :
      (∑ i : Fin n,
        if ε ≤ dist (simplexToEuclidean (subbagging A m n D x))
            (simplexToEuclidean (subbagging A m (n - 1) (dropIth D i) x))
          then (1 : ℝ) else 0) ≤
      (ε ^ 2)⁻¹ *
        (((n : ℝ) / ((n : ℝ) - 1)) * (1 - (1 : ℝ) / (L : ℝ)) *
          (subbaggingInclusionProb n m / (1 - subbaggingInclusionProb n m))) := by
    rw [← div_eq_inv_mul, le_div_iff₀ (sq_pos_of_pos hε)]
    exact le_trans hmarkov hsum_sq
  calc
    (n : ℝ)⁻¹ * ∑ i : Fin n,
        (if ε ≤ dist (simplexToEuclidean (subbagging A m n D x))
            (simplexToEuclidean (subbagging A m (n - 1) (dropIth D i) x))
          then (1 : ℝ) else 0)
      ≤ (n : ℝ)⁻¹ * ((ε ^ 2)⁻¹ *
          (((n : ℝ) / ((n : ℝ) - 1)) * (1 - (1 : ℝ) / (L : ℝ)) *
            (subbaggingInclusionProb n m / (1 - subbaggingInclusionProb n m)))) :=
        mul_le_mul_of_nonneg_left hle_div (inv_nonneg.mpr hn_cast.le)
    _ = (ε ^ 2)⁻¹ * ((1 - (1 : ℝ) / (L : ℝ)) / ((n : ℝ) - 1)) *
          (subbaggingInclusionProb n m / (1 - subbaggingInclusionProb n m)) := by
        field_simp [hn_cast.ne', (show (n : ℝ) - 1 ≠ 0 by linarith)]

/-- For $n \ge 2$, $m < n$, $L \ge 1$, any $\varepsilon > 0$, and any base learning algorithm
$\mathcal{A}$, the two-stage classifier $\argmax^\varepsilon \circ \widetilde{\mathcal{A}}_m$ with
subbagging satisfies selection stability $\delta$ at sample size $n$ with
$$\delta = \varepsilon^{-2} \cdot \frac{1 - 1/L}{n - 1} \cdot
\frac{p_{n,m}^{\mathrm{sub}}}{1 - p_{n,m}^{\mathrm{sub}}}.$$ -/
theorem hasSelectionStability_inflatedArgmax_subbagging {𝒳 : Type*} {L m n : ℕ} [NeZero L]
    (hn : 2 ≤ n) (hmn : m < n)
    (A : ∀ k : ℕ, (Fin k → 𝒳 × Fin L) → 𝒳 → Convexity.StdSimplex ℝ (Fin L))
    {ε : ℝ} (hε : 0 < ε) :
    HasSelectionStability
      (twoStageClassifier (fun w ↦ inflatedArgmax ε (simplexToEuclidean w))
        (subbagging A m))
      n
      ((ε ^ 2)⁻¹ * ((1 - (1 : ℝ) / (L : ℝ)) / ((n : ℝ) - 1)) *
        (subbaggingInclusionProb n m / (1 - subbaggingInclusionProb n m))) :=
  hasSelectionStability_twoStageClassifier (hasTailStability_subbagging hn hmn A hε)
    (isEpsCompatible_inflatedArgmax hε)

end BaggingTailStability

end Papers.arxiv_2405_14064
