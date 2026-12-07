module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jake A. Soloff, Rina Foygel Barber, Rebecca Willett, "Building a stable classifier with the
inflated argmax", arXiv:2405.14064 (v2), https://arxiv.org/abs/2405.14064. Original paper
copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Papers.arxiv_2405_14064.BaggingStability
public import Papers.arxiv_2405_14064.CompatibilityAndOptimality
public import Papers.arxiv_2405_14064.StabilityFramework

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Probability.Moments.Chebyshev

/-!
# Extension to Randomized Base Learning Algorithms (Appendix B)

Formalizes the randomized base-learner bagging extensions from Appendix B of Soloff, Barber, and
Willett (`arXiv:2405.14064v2`).

## Main declarations

- `randBootstrapBagging`, `randSubbagging`: seedwise derandomized bootstrap bagging and subbagging
  for randomized base learners $\mathcal{A}(\mathcal{D}; \xi)$.
- `hasRandTailStability_randBootstrapBagging`, `hasRandTailStability_randSubbagging`: randomized
  tail stability under arbitrary probability seed spaces $(\Omega, P)$.
- `hasRandSelectionStability_inflatedArgmax_randBootstrapBagging`,
  `hasRandSelectionStability_inflatedArgmax_randSubbagging`: randomized selection stability of
  $\argmax^\varepsilon \circ \widetilde{\mathcal{A}}_m$ under arbitrary probability seed spaces.
- `hasRandSelectionStability_uniformIcc_inflatedArgmax_randBootstrapBagging`,
  `hasRandSelectionStability_uniformIcc_inflatedArgmax_randSubbagging`: specialization to seeds
  $\xi \sim \mathrm{Uniform}[0, 1]$ (`volume.restrict (Set.Icc (0 : ℝ) 1)`).

## Source correspondence

Source: `arXiv:2405.14064v2` (`src/appendix.tex`).

- Appendix B (`sec:random`, randomized extensions of Definition 7, Theorem 8, and
  Theorem 6): `randBootstrapBagging`, `randSubbagging`, `hasRandTailStability_randBootstrapBagging`,
  `hasRandTailStability_randSubbagging`,
  `hasRandSelectionStability_inflatedArgmax_randBootstrapBagging`,
  `hasRandSelectionStability_inflatedArgmax_randSubbagging`,
  `hasRandSelectionStability_uniformIcc_inflatedArgmax_randBootstrapBagging`,
  `hasRandSelectionStability_uniformIcc_inflatedArgmax_randSubbagging`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_2405_14064

/-! ### Extension to randomized base learning algorithms (Appendix B, `sec:random`) -/

section RandomizedBagging

/-- Derandomized bootstrap bagging applied seedwise to a randomized base learning algorithm
$\mathcal{A}(\mathcal{D}; \xi)(x)$. -/
@[expose] noncomputable def randBootstrapBagging {𝒳 Ω : Type*} {L : ℕ}
    (A : ∀ m : ℕ, (Fin m → 𝒳 × Fin L) → 𝒳 → Ω → Convexity.StdSimplex ℝ (Fin L))
    (m n : ℕ) (D : Fin n → 𝒳 × Fin L) (x : 𝒳) (ω : Ω) : Convexity.StdSimplex ℝ (Fin L) :=
  bootstrapBagging (fun k D' x' ↦ A k D' x' ω) m n D x

/-- Unfolding formula for `randBootstrapBagging`. -/
theorem randBootstrapBagging_def {𝒳 Ω : Type*} {L : ℕ}
    (A : ∀ m : ℕ, (Fin m → 𝒳 × Fin L) → 𝒳 → Ω → Convexity.StdSimplex ℝ (Fin L))
    (m n : ℕ) (D : Fin n → 𝒳 × Fin L) (x : 𝒳) (ω : Ω) :
    randBootstrapBagging A m n D x ω =
      bootstrapBagging (fun k D' x' ↦ A k D' x' ω) m n D x :=
  rfl

/-- Derandomized subbagging applied seedwise to a randomized base learning algorithm
$\mathcal{A}(\mathcal{D}; \xi)(x)$. -/
@[expose] noncomputable def randSubbagging {𝒳 Ω : Type*} {L : ℕ}
    (A : ∀ m : ℕ, (Fin m → 𝒳 × Fin L) → 𝒳 → Ω → Convexity.StdSimplex ℝ (Fin L))
    (m n : ℕ) (D : Fin n → 𝒳 × Fin L) (x : 𝒳) (ω : Ω) : Convexity.StdSimplex ℝ (Fin L) :=
  subbagging (fun k D' x' ↦ A k D' x' ω) m n D x

/-- Unfolding formula for `randSubbagging`. -/
theorem randSubbagging_def {𝒳 Ω : Type*} {L : ℕ}
    (A : ∀ m : ℕ, (Fin m → 𝒳 × Fin L) → 𝒳 → Ω → Convexity.StdSimplex ℝ (Fin L))
    (m n : ℕ) (D : Fin n → 𝒳 × Fin L) (x : 𝒳) (ω : Ω) :
    randSubbagging A m n D x ω =
      subbagging (fun k D' x' ↦ A k D' x' ω) m n D x :=
  rfl

private lemma measureReal_ge_sum_le_of_forall_sum_sq_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {n : ℕ} (d : Fin n → Ω → ℝ)
    (hd_meas : ∀ i : Fin n, Measurable (d i))
    (hd_nonneg : ∀ i ω, 0 ≤ d i ω) (hd_le : ∀ i ω, d i ω ≤ 2)
    {B : ℝ} (hsum : ∀ ω : Ω, ∑ i : Fin n, (d i ω) ^ 2 ≤ B)
    {ε : ℝ} (hε : 0 < ε) :
    ∑ i : Fin n, P.real {ω | ε ≤ d i ω} ≤ (ε ^ 2)⁻¹ * B := by
  have hint_i : ∀ i : Fin n, Integrable (fun ω ↦ ‖d i ω‖ ^ 2) P := by
    intro i
    have hcont : Continuous fun t : ℝ ↦ ‖t‖ ^ 2 := continuous_norm.pow 2
    refine Integrable.of_bound (hcont.measurable.comp (hd_meas i)).aestronglyMeasurable 4 ?_
    refine Filter.Eventually.of_forall fun ω ↦ ?_
    rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (hd_nonneg i ω)]
    nlinarith [hd_nonneg i ω, hd_le i ω]
  have hcheb : ∀ i : Fin n, P.real {ω | ε ≤ d i ω} ≤ (∫ ω, (d i ω) ^ 2 ∂P) / ε ^ 2 := by
    intro i
    have hset : {ω | ε ≤ d i ω} = {ω | ε ≤ ‖d i ω‖} := by
      ext ω
      simp [abs_of_nonneg (hd_nonneg i ω)]
    rw [hset]
    have hmeas_le := TauCeti.meas_ge_le_integral_norm_sq_div_sq (hint_i i) hε
    rw [measureReal_def]
    have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeas_le
    rw [ENNReal.toReal_ofReal] at htoReal
    · simpa only [Real.norm_eq_abs, sq_abs] using htoReal
    · exact div_nonneg (integral_nonneg fun ω ↦ sq_nonneg _) (sq_nonneg ε)
  have hint_sum : Integrable (fun ω ↦ ∑ i : Fin n, (d i ω) ^ 2) P := by
    refine integrable_finsetSum Finset.univ fun i _ ↦ ?_
    simpa only [Real.norm_eq_abs, sq_abs] using hint_i i
  calc
    ∑ i : Fin n, P.real {ω | ε ≤ d i ω}
      ≤ ∑ i : Fin n, (∫ ω, (d i ω) ^ 2 ∂P) / ε ^ 2 := Finset.sum_le_sum fun i _ ↦ hcheb i
    _ = (ε ^ 2)⁻¹ * ∑ i : Fin n, ∫ ω, (d i ω) ^ 2 ∂P := by
        simp_rw [div_eq_inv_mul, ← Finset.mul_sum]
    _ = (ε ^ 2)⁻¹ * ∫ ω, (∑ i : Fin n, (d i ω) ^ 2) ∂P := by
        rw [integral_finsetSum Finset.univ fun i _ ↦ by
          simpa only [Real.norm_eq_abs, sq_abs] using hint_i i]
    _ ≤ (ε ^ 2)⁻¹ * ∫ _ω : Ω, B ∂P := by
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (sq_nonneg ε))
        exact integral_mono hint_sum (integrable_const B) hsum
    _ = (ε ^ 2)⁻¹ * B := by simp

private lemma dist_simplexToEuclidean_le_two {L : ℕ}
    (u v : Convexity.StdSimplex ℝ (Fin L)) :
    dist (simplexToEuclidean u) (simplexToEuclidean v) ≤ 2 := by
  have hu : ‖simplexToEuclidean u‖ ≤ 1 := by
    have h1 := norm_sq_simplexToEuclidean_le u
    nlinarith [norm_nonneg (simplexToEuclidean u)]
  have hv : ‖simplexToEuclidean v‖ ≤ 1 := by
    have h1 := norm_sq_simplexToEuclidean_le v
    nlinarith [norm_nonneg (simplexToEuclidean v)]
  calc
    dist (simplexToEuclidean u) (simplexToEuclidean v)
      ≤ dist (simplexToEuclidean u) 0 + dist 0 (simplexToEuclidean v) := dist_triangle _ _ _
    _ = ‖simplexToEuclidean u‖ + ‖simplexToEuclidean v‖ := by simp [dist_zero_left]
    _ ≤ 2 := by linarith

/-- For any probability space $(\Omega, P)$, $n \ge 2$, $L \ge 1$, any bag size $m$,
$\varepsilon > 0$, and any measurable randomized base learning algorithm
$\mathcal{A}(\mathcal{D}; \xi)$, the bootstrap-bagged algorithm $\widetilde{\mathcal{A}}_m$
satisfies randomized tail stability $(\varepsilon, \delta)$ under $P$. -/
theorem hasRandTailStability_randBootstrapBagging {𝒳 Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {L m n : ℕ} [NeZero L] (hn : 2 ≤ n)
    (A : ∀ k : ℕ, (Fin k → 𝒳 × Fin L) → 𝒳 → Ω → Convexity.StdSimplex ℝ (Fin L))
    (hMeas : ∀ k (D : Fin k → 𝒳 × Fin L) (x : 𝒳),
      Measurable fun ω ↦ simplexToEuclidean (A k D x ω))
    {ε : ℝ} (hε : 0 < ε) :
    HasRandTailStability P (randBootstrapBagging A m) n ε
      ((ε ^ 2)⁻¹ * ((1 - (1 : ℝ) / (L : ℝ)) / ((n : ℝ) - 1)) *
        (bootstrapInclusionProb n m / (1 - bootstrapInclusionProb n m))) := by
  rw [hasRandTailStability_def]
  intro D x
  have hn_pos : 0 < n := lt_of_lt_of_le (by norm_num) hn
  have hn_cast : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  let p := bootstrapInclusionProb n m
  have hmeas_bag : ∀ k (D' : Fin k → 𝒳 × Fin L),
      Measurable fun ω ↦ simplexToEuclidean (randBootstrapBagging A m k D' x ω) := by
    intro k D'
    by_cases hk : 0 < k
    · let _ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
      have heq : (fun ω ↦ simplexToEuclidean (randBootstrapBagging A m k D' x ω)) =
          fun ω ↦ ((Fintype.card (Fin m → Fin k) : ℝ))⁻¹ •
            ∑ r : Fin m → Fin k, simplexToEuclidean (A m (bagDataset D' r) x ω) := by
        ext ω
        rw [randBootstrapBagging_def, bootstrapBagging_of_pos _ m hk D' x,
          simplexToEuclidean_simplexAverage]
      rw [heq]
      exact (Finset.measurable_sum Finset.univ fun r _ ↦
        hMeas m (bagDataset D' r) x).const_smul (((Fintype.card (Fin m → Fin k) : ℝ))⁻¹)
    · have heq : (fun ω ↦ simplexToEuclidean (randBootstrapBagging A m k D' x ω)) =
          fun ω ↦ simplexToEuclidean (A k D' x ω) := by
        ext ω
        rw [randBootstrapBagging_def, bootstrapBagging_of_not_pos _ m hk]
      rw [heq]
      exact hMeas k D' x
  let d : Fin n → Ω → ℝ := fun i ω ↦
    dist (simplexToEuclidean (randBootstrapBagging A m n D x ω))
      (simplexToEuclidean (randBootstrapBagging A m (n - 1) (dropIth D i) x ω))
  have hsum := measureReal_ge_sum_le_of_forall_sum_sq_le P d
    (fun i ↦ (hmeas_bag n D).dist (hmeas_bag (n - 1) (dropIth D i)))
    (fun i ω ↦ dist_nonneg)
    (fun i ω ↦ dist_simplexToEuclidean_le_two _ _)
    (fun ω ↦ sum_dist_sq_bootstrapBagging_le (m := m) hn (fun k D' x' ↦ A k D' x' ω) D x) hε
  change (n : ℝ)⁻¹ * ∑ i : Fin n, P.real {ω | ε ≤ d i ω} ≤
    (ε ^ 2)⁻¹ * ((1 - (1 : ℝ) / (L : ℝ)) / ((n : ℝ) - 1)) * (p / (1 - p))
  calc
    (n : ℝ)⁻¹ * ∑ i : Fin n, P.real {ω | ε ≤ d i ω}
      ≤ (n : ℝ)⁻¹ * ((ε ^ 2)⁻¹ *
          (((n : ℝ) / ((n : ℝ) - 1)) * (1 - (1 : ℝ) / (L : ℝ)) * (p / (1 - p)))) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hn_cast.le)
    _ = (ε ^ 2)⁻¹ * ((1 - (1 : ℝ) / (L : ℝ)) / ((n : ℝ) - 1)) * (p / (1 - p)) := by
        field_simp [hn_cast.ne', (show (n : ℝ) - 1 ≠ 0 by linarith)]

private lemma measurable_finset_sum_euclid {Ω ι : Type*} [MeasurableSpace Ω] {L : ℕ}
    (s : Finset ι) (f : ι → Ω → EuclideanSpace ℝ (Fin L)) (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable fun ω ↦ ∑ i ∈ s, f i ω := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [measurable_const]
  | insert a s ha ih =>
    have h1 : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω :=
      funext fun ω ↦ Finset.sum_insert ha
    rw [h1]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- For any probability space $(\Omega, P)$, $n \ge 2$, $m < n$, $L \ge 1$, $\varepsilon > 0$, and
any measurable randomized base learning algorithm $\mathcal{A}(\mathcal{D}; \xi)$, the subbagged
algorithm $\widetilde{\mathcal{A}}_m$ satisfies randomized tail stability $(\varepsilon, \delta)$
under $P$. -/
theorem hasRandTailStability_randSubbagging {𝒳 Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {L m n : ℕ} [NeZero L] (hn : 2 ≤ n) (hmn : m < n)
    (A : ∀ k : ℕ, (Fin k → 𝒳 × Fin L) → 𝒳 → Ω → Convexity.StdSimplex ℝ (Fin L))
    (hMeas : ∀ k (D : Fin k → 𝒳 × Fin L) (x : 𝒳),
      Measurable fun ω ↦ simplexToEuclidean (A k D x ω))
    {ε : ℝ} (hε : 0 < ε) :
    HasRandTailStability P (randSubbagging A m) n ε
      ((ε ^ 2)⁻¹ * ((1 - (1 : ℝ) / (L : ℝ)) / ((n : ℝ) - 1)) *
        (subbaggingInclusionProb n m / (1 - subbaggingInclusionProb n m))) := by
  rw [hasRandTailStability_def]
  intro D x
  have hn_pos : 0 < n := lt_of_lt_of_le (by norm_num) hn
  have hn_cast : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  let p := subbaggingInclusionProb n m
  have hmeas_bag : ∀ k (D' : Fin k → 𝒳 × Fin L),
      Measurable fun ω ↦ simplexToEuclidean (randSubbagging A m k D' x ω) := by
    intro k D'
    by_cases hk : m ≤ k
    · let _ : Nonempty (Fin m ↪ Fin k) := ⟨⟨Fin.castLE hk, Fin.castLE_injective hk⟩⟩
      have heq : (fun ω ↦ simplexToEuclidean (randSubbagging A m k D' x ω)) =
          fun ω ↦ simplexToEuclidean
            (simplexAverage fun r : Fin m ↪ Fin k ↦ A m (bagDataset D' r) x ω) := by
        ext ω
        rw [randSubbagging_def, subbagging_of_le _ hk]
      rw [heq]
      simp_rw [simplexToEuclidean_simplexAverage]
      generalize hs : (Finset.univ : Finset (Fin m ↪ Fin k)) = s
      exact (measurable_finset_sum_euclid s
        (fun r ω ↦ simplexToEuclidean (A m (bagDataset D' r) x ω))
        fun r _ ↦ hMeas m (bagDataset D' r) x).const_smul (_ : ℝ)
    · have heq : (fun ω ↦ simplexToEuclidean (randSubbagging A m k D' x ω)) =
          fun ω ↦ simplexToEuclidean (A k D' x ω) := by
        ext ω
        rw [randSubbagging_def, subbagging_of_not_le _ hk]
      rw [heq]
      exact hMeas k D' x
  let d : Fin n → Ω → ℝ := fun i ω ↦
    dist (simplexToEuclidean (randSubbagging A m n D x ω))
      (simplexToEuclidean (randSubbagging A m (n - 1) (dropIth D i) x ω))
  have hsum := measureReal_ge_sum_le_of_forall_sum_sq_le P d
    (fun i ↦ (hmeas_bag n D).dist (hmeas_bag (n - 1) (dropIth D i)))
    (fun i ω ↦ dist_nonneg)
    (fun i ω ↦ dist_simplexToEuclidean_le_two _ _)
    (fun ω ↦ sum_dist_sq_subbagging_le (m := m) hn hmn (fun k D' x' ↦ A k D' x' ω) D x) hε
  change (n : ℝ)⁻¹ * ∑ i : Fin n, P.real {ω | ε ≤ d i ω} ≤
    (ε ^ 2)⁻¹ * ((1 - (1 : ℝ) / (L : ℝ)) / ((n : ℝ) - 1)) * (p / (1 - p))
  calc
    (n : ℝ)⁻¹ * ∑ i : Fin n, P.real {ω | ε ≤ d i ω}
      ≤ (n : ℝ)⁻¹ * ((ε ^ 2)⁻¹ *
          (((n : ℝ) / ((n : ℝ) - 1)) * (1 - (1 : ℝ) / (L : ℝ)) * (p / (1 - p)))) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hn_cast.le)
    _ = (ε ^ 2)⁻¹ * ((1 - (1 : ℝ) / (L : ℝ)) / ((n : ℝ) - 1)) * (p / (1 - p)) := by
        field_simp [hn_cast.ne', (show (n : ℝ) - 1 ≠ 0 by linarith)]

/-- For any probability space $(\Omega, P)$, $n \ge 2$, $L \ge 1$, any bag size $m$,
$\varepsilon > 0$, and any measurable randomized base learning algorithm $\mathcal{A}$, the
two-stage classifier $\argmax^\varepsilon \circ \widetilde{\mathcal{A}}_m$ with bootstrap bagging
satisfies randomized selection stability $\delta$ under $P$. -/
theorem hasRandSelectionStability_inflatedArgmax_randBootstrapBagging {𝒳 Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {L m n : ℕ} [NeZero L]
    (hn : 2 ≤ n)
    (A : ∀ k : ℕ, (Fin k → 𝒳 × Fin L) → 𝒳 → Ω → Convexity.StdSimplex ℝ (Fin L))
    (hMeas : ∀ k (D : Fin k → 𝒳 × Fin L) (x : 𝒳),
      Measurable fun ω ↦ simplexToEuclidean (A k D x ω))
    {ε : ℝ} (hε : 0 < ε) :
    HasRandSelectionStability P
      (randTwoStageClassifier (fun w ↦ inflatedArgmax ε (simplexToEuclidean w))
        (randBootstrapBagging A m))
      n
      ((ε ^ 2)⁻¹ * ((1 - (1 : ℝ) / (L : ℝ)) / ((n : ℝ) - 1)) *
        (bootstrapInclusionProb n m / (1 - bootstrapInclusionProb n m))) :=
  hasRandSelectionStability_randTwoStageClassifier P
    (hasRandTailStability_randBootstrapBagging P hn A hMeas hε)
    (isEpsCompatible_inflatedArgmax hε)

/-- For any probability space $(\Omega, P)$, $n \ge 2$, $m < n$, $L \ge 1$, $\varepsilon > 0$, and
any measurable randomized base learning algorithm $\mathcal{A}$, the two-stage classifier
$\argmax^\varepsilon \circ \widetilde{\mathcal{A}}_m$ with subbagging satisfies randomized
selection stability $\delta$ under $P$. -/
theorem hasRandSelectionStability_inflatedArgmax_randSubbagging {𝒳 Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {L m n : ℕ} [NeZero L]
    (hn : 2 ≤ n) (hmn : m < n)
    (A : ∀ k : ℕ, (Fin k → 𝒳 × Fin L) → 𝒳 → Ω → Convexity.StdSimplex ℝ (Fin L))
    (hMeas : ∀ k (D : Fin k → 𝒳 × Fin L) (x : 𝒳),
      Measurable fun ω ↦ simplexToEuclidean (A k D x ω))
    {ε : ℝ} (hε : 0 < ε) :
    HasRandSelectionStability P
      (randTwoStageClassifier (fun w ↦ inflatedArgmax ε (simplexToEuclidean w))
        (randSubbagging A m))
      n
      ((ε ^ 2)⁻¹ * ((1 - (1 : ℝ) / (L : ℝ)) / ((n : ℝ) - 1)) *
        (subbaggingInclusionProb n m / (1 - subbaggingInclusionProb n m))) :=
  hasRandSelectionStability_randTwoStageClassifier P
    (hasRandTailStability_randSubbagging P hn hmn A hMeas hε)
    (isEpsCompatible_inflatedArgmax hε)

/-- Under the uniform seed measure `volume.restrict (Set.Icc (0 : ℝ) 1)` on $[0, 1]$, the
two-stage bootstrap-bagged classifier $\argmax^\varepsilon \circ \widetilde{\mathcal{A}}_m$
satisfies randomized selection stability $\delta$. -/
theorem hasRandSelectionStability_uniformIcc_inflatedArgmax_randBootstrapBagging
    {𝒳 : Type*} {L m n : ℕ} [NeZero L] (hn : 2 ≤ n)
    (A : ∀ k : ℕ, (Fin k → 𝒳 × Fin L) → 𝒳 → ℝ → Convexity.StdSimplex ℝ (Fin L))
    (hMeas : ∀ k (D : Fin k → 𝒳 × Fin L) (x : 𝒳),
      Measurable fun ξ : ℝ ↦ simplexToEuclidean (A k D x ξ))
    {ε : ℝ} (hε : 0 < ε) :
    HasRandSelectionStability ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))
      (randTwoStageClassifier (fun w ↦ inflatedArgmax ε (simplexToEuclidean w))
        (randBootstrapBagging A m))
      n
      ((ε ^ 2)⁻¹ * ((1 - (1 : ℝ) / (L : ℝ)) / ((n : ℝ) - 1)) *
        (bootstrapInclusionProb n m / (1 - bootstrapInclusionProb n m))) := by
  have : IsProbabilityMeasure ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩
  exact hasRandSelectionStability_inflatedArgmax_randBootstrapBagging
    ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)) hn A hMeas hε

/-- Under the uniform seed measure `volume.restrict (Set.Icc (0 : ℝ) 1)` on $[0, 1]$, the
two-stage subbagged classifier $\argmax^\varepsilon \circ \widetilde{\mathcal{A}}_m$ satisfies
randomized selection stability $\delta$. -/
theorem hasRandSelectionStability_uniformIcc_inflatedArgmax_randSubbagging
    {𝒳 : Type*} {L m n : ℕ} [NeZero L] (hn : 2 ≤ n) (hmn : m < n)
    (A : ∀ k : ℕ, (Fin k → 𝒳 × Fin L) → 𝒳 → ℝ → Convexity.StdSimplex ℝ (Fin L))
    (hMeas : ∀ k (D : Fin k → 𝒳 × Fin L) (x : 𝒳),
      Measurable fun ξ : ℝ ↦ simplexToEuclidean (A k D x ξ))
    {ε : ℝ} (hε : 0 < ε) :
    HasRandSelectionStability ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))
      (randTwoStageClassifier (fun w ↦ inflatedArgmax ε (simplexToEuclidean w))
        (randSubbagging A m))
      n
      ((ε ^ 2)⁻¹ * ((1 - (1 : ℝ) / (L : ℝ)) / ((n : ℝ) - 1)) *
        (subbaggingInclusionProb n m / (1 - subbaggingInclusionProb n m))) := by
  have : IsProbabilityMeasure ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩
  exact hasRandSelectionStability_inflatedArgmax_randSubbagging
    ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)) hn hmn A hMeas hε

end RandomizedBagging

end Papers.arxiv_2405_14064
