module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rotem Assouline, Arnon Chor, Shay Sadovsky,
   "A refinement of the \v{S}id\'ak-Khatri inequality and a strong Gaussian correlation
   conjecture", arXiv:2407.15684, https://arxiv.org/abs/2407.15684. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Rotem Assouline, Arnon Chor, and Shay Sadovsky,
"A refinement of the Šidák-Khatri inequality and a strong Gaussian correlation conjecture",
arXiv:2407.15684 (v1), https://arxiv.org/abs/2407.15684. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2407_15684/README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import Mathlib.Analysis.Convex.Measure
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Core Definitions, Unconditional Sets, and Gaussian Convex Regularity

Foundational definitions and regularity lemmas for the formalization of Assouline, Chor, and
Sadovsky, *A refinement of the Šidák-Khatri inequality and a strong Gaussian correlation
conjecture* (`arXiv:2407.15684v1`):

1. **Probabilistic strong Gaussian correlation conjecture**
   (`ProbStrongGaussianCorrelationConjecture`): universe-polymorphic predicate for zero-mean jointly
   Gaussian random vectors `X : Fin n → Ω → ℝ` and extended-nonnegative coordinate thresholds
   `s, t : Fin n → ℝ≥0∞`, together with universe independence via canonical pushforward to
   `Fin n → ℝ` and equivalence with the real-valued probability formulation via `Measure.real`.
2. **Unconditional sets in Euclidean space** (`IsUnconditional`): coordinatewise sign-invariance
   `∀ i, |y i| = |x i|`, origin symmetry, coordinate-reflection characterization, stability under
   intersections, Minkowski sums, and topological closures, downward-closedness of unconditional
   convex sets under coordinatewise absolute-value domination and on the nonnegative orthant, and
   positive/negative planar witnesses on `EuclideanSpace ℝ (Fin 2)`.
3. **Standard Gaussian regularity for convex closures, Minkowski sums, and convex hulls**:
   vanishing `stdGaussian E` measure of convex frontiers, null measurability of convex sets, Borel
   measurability of Minkowski sums of closed sets in finite dimension, and invariance of
   `stdGaussian E` under replacing convex sets by their closures inside intersections, Minkowski
   sums, and convex hulls of unions.

## Main declarations

- `ProbStrongGaussianCorrelationConjecture`,
  `probStrongGaussianCorrelationConjecture_def`,
  `probStrongGaussianCorrelationConjecture_iff`,
  `probStrongGaussianCorrelationConjecture_iff_typeZero`,
  `measure_abs_le_mul_le_iff_measureReal`,
  `probStrongGaussianCorrelationConjecture_iff_measureReal`
- `IsUnconditional`, `isUnconditional_def`, `isUnconditional_iff`,
  `IsUnconditional.neg_mem`, `IsUnconditional.abs_mem_iff`,
  `isUnconditional_iff_reflect`, `IsUnconditional.inter`, `IsUnconditional.add`,
  `IsUnconditional.closure`, `IsUnconditional.mem_of_abs_le`,
  `IsUnconditional.mem_of_nonneg_le`, `isUnconditional_closedBall_zero`,
  `isUnconditional_abs_le`, `not_isUnconditional_diagSlab_fin_two`
- `stdGaussian_frontier_eq_zero_of_convex`,
  `nullMeasurableSet_stdGaussian_of_convex`,
  `stdGaussian_closure_eq_of_convex`,
  `closure_neg_mem_of_neg_mem`,
  `stdGaussian_closure_inter_closure_eq_of_convex`,
  `measurableSet_add_of_isClosed`,
  `stdGaussian_closure_add_closure_eq_of_convex`,
  `stdGaussian_convexHull_closure_eq`,
  `stdGaussian_convexHull_closure_union_eq`

## Source correspondence

- Source file: `Arxiv-Note.tex` (`arXiv:2407.15684v1`)
  - `\label{conj:strong-GCI-prob}` (lines 265–273):
    `ProbStrongGaussianCorrelationConjecture`,
    `probStrongGaussianCorrelationConjecture_iff_typeZero`,
    `probStrongGaussianCorrelationConjecture_iff_measureReal`
  - Section 3.2, unconditional convex sets and nonnegative-orthant monotonicity (lines 459–472):
    `IsUnconditional`, `isUnconditional_iff_reflect`,
    `IsUnconditional.mem_of_nonneg_le`
  - Section 2 background on origin-symmetric convex sets, Minkowski sums, convex hulls, and
    Gaussian measure `γ_d` (lines 311–316):
    `stdGaussian_closure_eq_of_convex`,
    `measurableSet_add_of_isClosed`,
    `stdGaussian_closure_add_closure_eq_of_convex`,
    `stdGaussian_convexHull_closure_union_eq`

## Formalization Notes

None.
-/

public section

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal Pointwise Topology

namespace Papers.arxiv_2407_15684

/-! ### 1. Probabilistic Strong Gaussian Correlation Conjecture -/

universe u

/-- **Probabilistic strong Gaussian correlation conjecture**: for every family of `n` zero-mean
jointly Gaussian real random variables `X : Fin n → Ω → ℝ` on a measurable space `(Ω, P)` and all
extended-nonnegative thresholds `s, t : Fin n → ℝ≥0∞`,
`P {ω | ∀ i, ENNReal.ofReal |X i ω| ≤ s i} * P {ω | ∀ i, ENNReal.ofReal |X i ω| ≤ t i} ≤
  P {ω | ∀ i, ENNReal.ofReal |X i ω| ≤ s i + t i} *
    P {ω | ∀ i, ENNReal.ofReal |X i ω| ≤ min (s i) (t i)}`. -/
def ProbStrongGaussianCorrelationConjecture : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) (n : ℕ) (X : Fin n → Ω → ℝ),
    HasGaussianLaw (fun ω i ↦ X i ω) P →
    (∀ i, ∫ ω, X i ω ∂P = 0) →
    ∀ s t : Fin n → ℝ≥0∞,
      P {ω | ∀ i, ENNReal.ofReal |X i ω| ≤ s i} *
          P {ω | ∀ i, ENNReal.ofReal |X i ω| ≤ t i} ≤
        P {ω | ∀ i, ENNReal.ofReal |X i ω| ≤ s i + t i} *
          P {ω | ∀ i, ENNReal.ofReal |X i ω| ≤ min (s i) (t i)}

/-- Definitional unfolding of `ProbabilityTheory.ProbStrongGaussianCorrelationConjecture`. -/
theorem probStrongGaussianCorrelationConjecture_def :
    ProbStrongGaussianCorrelationConjecture.{u} =
      ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) (n : ℕ) (X : Fin n → Ω → ℝ),
        HasGaussianLaw (fun ω i ↦ X i ω) P →
        (∀ i, ∫ ω, X i ω ∂P = 0) →
        ∀ s t : Fin n → ℝ≥0∞,
          P {ω | ∀ i, ENNReal.ofReal |X i ω| ≤ s i} *
              P {ω | ∀ i, ENNReal.ofReal |X i ω| ≤ t i} ≤
            P {ω | ∀ i, ENNReal.ofReal |X i ω| ≤ s i + t i} *
              P {ω | ∀ i, ENNReal.ofReal |X i ω| ≤ min (s i) (t i)} := by
  rfl

@[simp, grind =]
theorem probStrongGaussianCorrelationConjecture_iff :
    ProbStrongGaussianCorrelationConjecture.{u} ↔
      ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) (n : ℕ) (X : Fin n → Ω → ℝ),
        HasGaussianLaw (fun ω i ↦ X i ω) P →
        (∀ i, ∫ ω, X i ω ∂P = 0) →
        ∀ s t : Fin n → ℝ≥0∞,
          P {ω | ∀ i, ENNReal.ofReal |X i ω| ≤ s i} *
              P {ω | ∀ i, ENNReal.ofReal |X i ω| ≤ t i} ≤
            P {ω | ∀ i, ENNReal.ofReal |X i ω| ≤ s i + t i} *
              P {ω | ∀ i, ENNReal.ofReal |X i ω| ≤ min (s i) (t i)} :=
  Iff.rfl

private lemma measurableSet_pi_ofReal_abs_le {n : ℕ} (r : Fin n → ℝ≥0∞) :
    MeasurableSet {y : Fin n → ℝ | ∀ i, ENNReal.ofReal |y i| ≤ r i} := by
  have heq : {y : Fin n → ℝ | ∀ i, ENNReal.ofReal |y i| ≤ r i} =
      ⋂ i : Fin n, {y : Fin n → ℝ | ENNReal.ofReal |y i| ≤ r i} := by
    ext y
    simp
  rw [heq]
  exact MeasurableSet.iInter fun i ↦
    (isClosed_le (ENNReal.continuous_ofReal.comp (continuous_abs.comp (continuous_apply i)))
      continuous_const).measurableSet

private lemma probStrongGaussianCorrelationConjecture_iff_canonical :
    ProbStrongGaussianCorrelationConjecture.{u} ↔
      ∀ (n : ℕ) (μ : Measure (Fin n → ℝ)) [IsGaussian μ],
        (∀ i, ∫ y, y i ∂μ = 0) →
        ∀ s t : Fin n → ℝ≥0∞,
          μ {y | ∀ i, ENNReal.ofReal |y i| ≤ s i} *
              μ {y | ∀ i, ENNReal.ofReal |y i| ≤ t i} ≤
            μ {y | ∀ i, ENNReal.ofReal |y i| ≤ s i + t i} *
              μ {y | ∀ i, ENNReal.ofReal |y i| ≤ min (s i) (t i)} := by
  constructor
  · intro hu n μ _ hmean s t
    let e : (Fin n → ℝ) ≃ᵐ ULift.{u, 0} (Fin n → ℝ) :=
      (MeasurableEquiv.ulift.{0, u} (α := Fin n → ℝ)).symm
    let P' : Measure (ULift.{u, 0} (Fin n → ℝ)) := μ.map e
    let X' : Fin n → ULift.{u, 0} (Fin n → ℝ) → ℝ := fun i ω' ↦ (e.symm ω') i
    have hmap_eq : P'.map (fun ω' i ↦ X' i ω') = μ := by
      have hcomp : (fun (ω' : ULift.{u, 0} (Fin n → ℝ)) i ↦ X' i ω') = e.symm := rfl
      rw [hcomp, Measure.map_map e.symm.measurable e.measurable]
      simp
    have hX' : HasGaussianLaw (fun ω' i ↦ X' i ω') P' :=
      ⟨e.symm.measurable.aemeasurable, by rwa [hmap_eq]⟩
    have hmean' : ∀ i : Fin n, ∫ ω', X' i ω' ∂P' = 0 := fun i ↦ by
      have hm : Measurable (fun ω' : ULift.{u, 0} (Fin n → ℝ) ↦ (e.symm ω') i) :=
        (measurable_pi_apply i).comp e.symm.measurable
      rw [integral_map e.measurable.aemeasurable hm.aestronglyMeasurable]
      exact hmean i
    have hpull : ∀ r : Fin n → ℝ≥0∞,
        P' {ω' | ∀ i, ENNReal.ofReal |X' i ω'| ≤ r i} =
          μ {y | ∀ i, ENNReal.ofReal |y i| ≤ r i} := fun r ↦ by
      rw [e.map_apply]
      rfl
    have hineq := hu P' n X' hX' hmean' s t
    simpa only [hpull] using hineq
  · intro hcan Ω _ P n X hX hmean s t
    let Φ : Ω → (Fin n → ℝ) := fun ω i ↦ X i ω
    let μ : Measure (Fin n → ℝ) := P.map Φ
    have : IsGaussian μ := hX.isGaussian_map
    have hμ_mean : ∀ i : Fin n, ∫ y, y i ∂μ = 0 := fun i ↦ by
      rw [integral_map hX.aemeasurable (continuous_apply i).aestronglyMeasurable]
      exact hmean i
    have hpull : ∀ r : Fin n → ℝ≥0∞,
        μ {y : Fin n → ℝ | ∀ i, ENNReal.ofReal |y i| ≤ r i} =
          P {ω | ∀ i, ENNReal.ofReal |X i ω| ≤ r i} := fun r ↦ by
      rw [Measure.map_apply_of_aemeasurable hX.aemeasurable (measurableSet_pi_ofReal_abs_le r)]
      rfl
    have hineq := hcan n μ hμ_mean s t
    simpa only [hpull] using hineq

/-- **Universe independence of `ProbStrongGaussianCorrelationConjecture`**: the statement over
sample spaces in `Type u` is equivalent to the statement over sample spaces in `Type 0`. -/
theorem probStrongGaussianCorrelationConjecture_iff_typeZero :
    ProbStrongGaussianCorrelationConjecture.{u} ↔
      ProbStrongGaussianCorrelationConjecture.{0} :=
  probStrongGaussianCorrelationConjecture_iff_canonical.{u}.trans
    probStrongGaussianCorrelationConjecture_iff_canonical.{0}.symm

/-- For any jointly Gaussian random vector `X : Fin n → Ω → ℝ`, the `ℝ≥0∞` coordinate-box
correlation inequality at thresholds `s, t : Fin n → ℝ≥0∞` is equivalent to the corresponding
real-probability `P.real` inequality in `ℝ`. -/
theorem measure_abs_le_mul_le_iff_measureReal
    {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ} {X : Fin n → Ω → ℝ}
    (hX : HasGaussianLaw (fun ω i ↦ X i ω) P) (s t : Fin n → ℝ≥0∞) :
    (P {ω | ∀ i, ENNReal.ofReal |X i ω| ≤ s i} *
          P {ω | ∀ i, ENNReal.ofReal |X i ω| ≤ t i} ≤
        P {ω | ∀ i, ENNReal.ofReal |X i ω| ≤ s i + t i} *
          P {ω | ∀ i, ENNReal.ofReal |X i ω| ≤ min (s i) (t i)}) ↔
      (P.real {ω | ∀ i, ENNReal.ofReal |X i ω| ≤ s i} *
          P.real {ω | ∀ i, ENNReal.ofReal |X i ω| ≤ t i} ≤
        P.real {ω | ∀ i, ENNReal.ofReal |X i ω| ≤ s i + t i} *
          P.real {ω | ∀ i, ENNReal.ofReal |X i ω| ≤ min (s i) (t i)}) := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hlt1 : P {ω | ∀ i, ENNReal.ofReal |X i ω| ≤ s i} *
      P {ω | ∀ i, ENNReal.ofReal |X i ω| ≤ t i} ≠ ⊤ :=
    ENNReal.mul_ne_top (measure_ne_top P _) (measure_ne_top P _)
  have hlt2 : P {ω | ∀ i, ENNReal.ofReal |X i ω| ≤ s i + t i} *
      P {ω | ∀ i, ENNReal.ofReal |X i ω| ≤ min (s i) (t i)} ≠ ⊤ :=
    ENNReal.mul_ne_top (measure_ne_top P _) (measure_ne_top P _)
  rw [← ENNReal.toReal_le_toReal hlt1 hlt2, ENNReal.toReal_mul, ENNReal.toReal_mul]
  rfl

/-- Real-probability (`Measure.real`) characterization of
`ProbStrongGaussianCorrelationConjecture`. -/
theorem probStrongGaussianCorrelationConjecture_iff_measureReal :
    ProbStrongGaussianCorrelationConjecture.{u} ↔
      ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) (n : ℕ) (X : Fin n → Ω → ℝ),
        HasGaussianLaw (fun ω i ↦ X i ω) P →
        (∀ i, ∫ ω, X i ω ∂P = 0) →
        ∀ s t : Fin n → ℝ≥0∞,
          P.real {ω | ∀ i, ENNReal.ofReal |X i ω| ≤ s i} *
              P.real {ω | ∀ i, ENNReal.ofReal |X i ω| ≤ t i} ≤
            P.real {ω | ∀ i, ENNReal.ofReal |X i ω| ≤ s i + t i} *
              P.real {ω | ∀ i, ENNReal.ofReal |X i ω| ≤ min (s i) (t i)} := by
  rw [probStrongGaussianCorrelationConjecture_iff]
  exact forall_congr' fun Ω ↦ forall_congr' fun _ ↦ forall_congr' fun P ↦
    forall_congr' fun n ↦ forall_congr' fun X ↦ imp_congr_right fun hX ↦
      forall_congr' fun _ ↦ forall_congr' fun s ↦ forall_congr' fun t ↦
        measure_abs_le_mul_le_iff_measureReal hX s t

/-! ### 2. Unconditional Sets in Euclidean Space -/

section GeneralIndex

variable {ι : Type*}

/-- A subset `K` of `EuclideanSpace ℝ ι` is **unconditional** if membership in `K` is invariant
under arbitrary coordinatewise sign changes (`∀ i, |y i| = |x i|`). -/
def IsUnconditional (K : Set (EuclideanSpace ℝ ι)) : Prop :=
  ∀ ⦃x : EuclideanSpace ℝ ι⦄, x ∈ K → ∀ y : EuclideanSpace ℝ ι, (∀ i, |y i| = |x i|) → y ∈ K

/-- Definitional unfolding of `IsUnconditional`. -/
theorem isUnconditional_def (K : Set (EuclideanSpace ℝ ι)) :
    IsUnconditional K =
      ∀ ⦃x : EuclideanSpace ℝ ι⦄, x ∈ K → ∀ y : EuclideanSpace ℝ ι, (∀ i, |y i| = |x i|) → y ∈ K :=
  by rfl

@[simp, grind =]
theorem isUnconditional_iff {K : Set (EuclideanSpace ℝ ι)} :
    IsUnconditional K ↔
      ∀ ⦃x : EuclideanSpace ℝ ι⦄, x ∈ K → ∀ y : EuclideanSpace ℝ ι, (∀ i, |y i| = |x i|) → y ∈ K :=
  Iff.rfl

/-- Every unconditional set in `EuclideanSpace ℝ ι` is origin-symmetric. -/
theorem IsUnconditional.neg_mem {K : Set (EuclideanSpace ℝ ι)} (hK : IsUnconditional K) :
    ∀ x ∈ K, -x ∈ K :=
  fun x hx ↦ hK hx (-x) fun i ↦ by simp

/-- For an unconditional set `K`, a vector `x` belongs to `K` if and only if its coordinatewise
absolute-value vector belongs to `K`. -/
theorem IsUnconditional.abs_mem_iff {K : Set (EuclideanSpace ℝ ι)} (hK : IsUnconditional K)
    {x : EuclideanSpace ℝ ι} :
    WithLp.toLp 2 (fun i ↦ |x i|) ∈ K ↔ x ∈ K :=
  ⟨fun h ↦ hK h x fun i ↦ by simp, fun h ↦ hK h (WithLp.toLp 2 fun i ↦ |x i|) fun i ↦ by simp⟩

/-- The intersection of two unconditional sets is unconditional. -/
theorem IsUnconditional.inter {K T : Set (EuclideanSpace ℝ ι)}
    (hK : IsUnconditional K) (hT : IsUnconditional T) : IsUnconditional (K ∩ T) :=
  fun _ hx y hy ↦ ⟨hK hx.1 y hy, hT hx.2 y hy⟩

/-- The Minkowski sum of two unconditional sets is unconditional. -/
theorem IsUnconditional.add {K T : Set (EuclideanSpace ℝ ι)}
    (hK : IsUnconditional K) (hT : IsUnconditional T) : IsUnconditional (K + T) := by
  classical
  rintro _ ⟨u, hu, v, hv, rfl⟩ w hw
  let s : ι → ℝ := fun i ↦ if w i = u i + v i then 1 else -1
  have hs_abs : ∀ i, |s i| = 1 := fun i ↦ by
    dsimp only [s]
    split_ifs <;> norm_num
  let u' : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i ↦ s i * u i
  let v' : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i ↦ s i * v i
  refine ⟨u', hK hu u' fun i ↦ ?_, v', hT hv v' fun i ↦ ?_, ?_⟩
  · change |s i * u i| = |u i|
    rw [abs_mul, hs_abs i, one_mul]
  · change |s i * v i| = |v i|
    rw [abs_mul, hs_abs i, one_mul]
  · ext i
    change s i * u i + s i * v i = w i
    rw [← mul_add]
    dsimp only [s]
    split_ifs with h
    · rw [one_mul, h]
    · have hwi : |w i| = |u i + v i| := hw i
      rcases abs_eq_abs.mp hwi with h' | h'
      · exact False.elim (h h')
      · linarith

/-- The topological closure of an unconditional set is unconditional. -/
theorem IsUnconditional.closure {K : Set (EuclideanSpace ℝ ι)}
    (hK : IsUnconditional K) : IsUnconditional (closure K) := by
  classical
  intro x hx y hy
  let s : ι → ℝ := fun i ↦ if y i = x i then 1 else -1
  have hs_abs : ∀ i, |s i| = 1 := fun i ↦ by
    dsimp only [s]
    split_ifs <;> norm_num
  let F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι :=
    fun z ↦ WithLp.toLp 2 fun i ↦ s i * z i
  have hF_cont : Continuous F :=
    (PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun i ↦ continuous_const.mul (PiLp.continuous_apply 2 _ i))
  have hF_img : F '' K ⊆ K := by
    rintro _ ⟨z, hz, rfl⟩
    refine hK hz (F z) fun i ↦ ?_
    change |s i * z i| = |z i|
    rw [abs_mul, hs_abs i, one_mul]
  have hFx : F x = y := by
    ext i
    change s i * x i = y i
    dsimp only [s]
    split_ifs with h
    · rw [one_mul, h]
    · rcases abs_eq_abs.mp (hy i) with h' | h'
      · exact False.elim (h h')
      · linarith
  rw [← hFx]
  exact closure_mono hF_img (image_closure_subset_closure_image hF_cont ⟨x, hx, rfl⟩)

/-- Every coordinate box `{x | ∀ i, |x i| ≤ a i}` in `EuclideanSpace ℝ ι` is unconditional. -/
theorem isUnconditional_abs_le (a : ι → ℝ) :
    IsUnconditional ({x : EuclideanSpace ℝ ι | ∀ i, |x i| ≤ a i} : Set (EuclideanSpace ℝ ι)) :=
  fun _ hx _ hy i ↦ (hy i).le.trans (hx i)

end GeneralIndex

section Reflection

variable {ι : Type*} [DecidableEq ι] [Finite ι]

/-- **Coordinate hyperplane reflection characterization of unconditional sets**: in finite
dimension, a set `K ⊆ EuclideanSpace ℝ ι` is unconditional if and only if it is closed under
negating any single coordinate. -/
theorem isUnconditional_iff_reflect {K : Set (EuclideanSpace ℝ ι)} :
    IsUnconditional K ↔
      ∀ (i : ι) (x : EuclideanSpace ℝ ι), x ∈ K →
        WithLp.toLp 2 (Function.update x.ofLp i (-x i)) ∈ K := by
  constructor
  · intro hK i x hx
    refine hK hx (WithLp.toLp 2 (Function.update x.ofLp i (-x i))) fun j ↦ ?_
    change |Function.update x.ofLp i (-x i) j| = |x j|
    rcases eq_or_ne j i with rfl | hji
    · simp
    · simp [hji]
  · intro hrefl x hx y hyx
    let _ : Fintype ι := Fintype.ofFinite ι
    let flipOn : Finset ι → EuclideanSpace ℝ ι :=
      fun S ↦ WithLp.toLp 2 fun i ↦ if i ∈ S then -x i else x i
    have hflip_mem : ∀ S : Finset ι, flipOn S ∈ K := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        have h0 : flipOn ∅ = x := by
          ext i
          simp [flipOn]
        rwa [h0]
      | @insert a S ha ih =>
        have hstep : flipOn (insert a S) =
            WithLp.toLp 2 (Function.update (flipOn S).ofLp a (-(flipOn S) a)) := by
          ext j
          change (if j ∈ insert a S then -x j else x j) =
            Function.update (flipOn S).ofLp a (-(flipOn S) a) j
          rcases eq_or_ne j a with rfl | hja
          · simp [flipOn, ha]
          · simp [flipOn, hja]
        rw [hstep]
        exact hrefl a (flipOn S) ih
    let S₀ : Finset ι := Finset.univ.filter fun i ↦ y i ≠ x i
    have hy_eq : y = flipOn S₀ := by
      ext i
      change y i = if i ∈ S₀ then -x i else x i
      simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases h : y i = x i
      · simp [h]
      · simp only [ne_eq, h, not_false_eq_true, ↓reduceIte]
        rcases abs_eq_abs.mp (hyx i) with h' | h'
        · exact False.elim (h h')
        · exact h'
    rw [hy_eq]
    exact hflip_mem S₀

end Reflection

section FiniteDimOrder

private lemma mem_update_of_abs_le {ι : Type*} [DecidableEq ι] {K : Set (EuclideanSpace ℝ ι)}
    (hK_conv : Convex ℝ K) (hK_unc : IsUnconditional K)
    {y : EuclideanSpace ℝ ι} (hy : y ∈ K) (i : ι) {c : ℝ} (hc : |c| ≤ |y i|) :
    WithLp.toLp 2 (Function.update y.ofLp i c) ∈ K := by
  by_cases hy0 : y i = 0
  · have hc0 : c = 0 := abs_nonpos_iff.mp (by simpa [hy0] using hc)
    have heq : WithLp.toLp 2 (Function.update y.ofLp i c) = y := by
      ext j
      change Function.update y.ofLp i c j = y j
      rcases eq_or_ne j i with rfl | hji
      · simp [hc0, hy0]
      · simp [hji]
    rwa [heq]
  · let y' : EuclideanSpace ℝ ι := WithLp.toLp 2 (Function.update y.ofLp i (-y i))
    have hy' : y' ∈ K := by
      refine hK_unc hy y' fun j ↦ ?_
      change |Function.update y.ofLp i (-y i) j| = |y j|
      rcases eq_or_ne j i with rfl | hji
      · simp
      · simp [hji]
    let θ : ℝ := 1 / 2 + c / (2 * y i)
    have hθ_abs : |c / (2 * y i)| ≤ 1 / 2 := by
      rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hy_pos : 0 < 2 * |y i| := mul_pos (by norm_num) (abs_pos.mpr hy0)
      rw [div_le_div_iff₀ hy_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    have hθ_bounds := abs_le.mp hθ_abs
    have hθ0 : 0 ≤ θ := by dsimp only [θ]; linarith [hθ_bounds.1]
    have hθ1 : 0 ≤ 1 - θ := by dsimp only [θ]; linarith [hθ_bounds.2]
    have hcomb : (1 - θ) • y' + θ • y = WithLp.toLp 2 (Function.update y.ofLp i c) := by
      ext j
      change (1 - θ) * y' j + θ * y j = Function.update y.ofLp i c j
      by_cases hji : j = i
      · subst hji
        change (1 - θ) * Function.update y.ofLp j (-y j) j + θ * y j =
          Function.update y.ofLp j c j
        simp only [Function.update_self, θ]
        field_simp [hy0]
        ring
      · change (1 - θ) * Function.update y.ofLp i (-y i) j + θ * y j =
          Function.update y.ofLp i c j
        simp only [Function.update_of_ne hji]
        ring
    rw [← hcomb]
    exact hK_conv hy' hy hθ1 hθ0 (sub_add_cancel 1 θ)

variable {ι : Type*} [Finite ι]

/-- **Coordinatewise absolute-value monotonicity of unconditional convex sets**: if `K` is convex
and unconditional in `EuclideanSpace ℝ ι`, `y ∈ K`, and `|x i| ≤ |y i|` for every coordinate `i`,
then `x ∈ K`. -/
theorem IsUnconditional.mem_of_abs_le {K : Set (EuclideanSpace ℝ ι)}
    (hK_conv : Convex ℝ K) (hK_unc : IsUnconditional K)
    {x y : EuclideanSpace ℝ ι} (hxy : ∀ i, |x i| ≤ |y i|) (hy : y ∈ K) : x ∈ K := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  let blend : Finset ι → EuclideanSpace ℝ ι :=
    fun S ↦ WithLp.toLp 2 fun i ↦ if i ∈ S then x i else y i
  have hblend : ∀ S : Finset ι, blend S ∈ K := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      have h0 : blend ∅ = y := by
        ext i
        simp [blend]
      rwa [h0]
    | @insert a S ha ih =>
      have hstep : blend (insert a S) =
          WithLp.toLp 2 (Function.update (blend S).ofLp a (x a)) := by
        ext j
        change (if j ∈ insert a S then x j else y j) =
          Function.update (blend S).ofLp a (x a) j
        rcases eq_or_ne j a with rfl | hja
        · simp
        · simp [blend, hja]
      have ha_le : |x a| ≤ |(blend S) a| := by
        have hba : (blend S) a = y a := by
          change (if a ∈ S then x a else y a) = y a
          simp [ha]
        rw [hba]
        exact hxy a
      rw [hstep]
      exact mem_update_of_abs_le hK_conv hK_unc ih a ha_le
  have huniv : blend Finset.univ = x := by
    ext i
    simp [blend]
  rw [← huniv]
  exact hblend Finset.univ

/-- **Nonnegative-orthant downward-closedness of unconditional convex sets**: if `K` is convex and
unconditional in `EuclideanSpace ℝ ι`, `0 ≤ x`, `x ≤ y`, and `y ∈ K`, then `x ∈ K`. -/
theorem IsUnconditional.mem_of_nonneg_le {K : Set (EuclideanSpace ℝ ι)}
    (hK_conv : Convex ℝ K) (hK_unc : IsUnconditional K)
    {x y : EuclideanSpace ℝ ι} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ∈ K) : x ∈ K := by
  refine hK_unc.mem_of_abs_le hK_conv (fun i ↦ ?_) hy
  have hxi : 0 ≤ x i := hx i
  have hxyi : x i ≤ y i := hxy i
  rw [abs_of_nonneg hxi, abs_of_nonneg (hxi.trans hxyi)]
  exact hxyi

end FiniteDimOrder

section ClosedBallUnconditional

variable {ι : Type*} [Fintype ι]

/-- Every origin-centered closed Euclidean `ℓ²` ball in `EuclideanSpace ℝ ι` is unconditional. -/
theorem isUnconditional_closedBall_zero (r : ℝ) :
    IsUnconditional (Metric.closedBall (0 : EuclideanSpace ℝ ι) r) := by
  intro x hx y hy
  simp only [Metric.mem_closedBall, dist_zero_right] at hx ⊢
  have hnorm : ‖y‖ = ‖x‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simpa only [Real.norm_eq_abs] using congrArg (· ^ 2) (hy i)
  exact hnorm.le.trans hx

end ClosedBallUnconditional

section PlanarWitnesses

/-- The diagonal slab `{x | |x 0 + x 1| ≤ 1}` in `EuclideanSpace ℝ (Fin 2)` is convex and
origin-symmetric, but is **not** unconditional. -/
theorem not_isUnconditional_diagSlab_fin_two :
    Convex ℝ {x : EuclideanSpace ℝ (Fin 2) | |x 0 + x 1| ≤ 1} ∧
      (∀ x ∈ {x : EuclideanSpace ℝ (Fin 2) | |x 0 + x 1| ≤ 1},
        -x ∈ {x : EuclideanSpace ℝ (Fin 2) | |x 0 + x 1| ≤ 1}) ∧
      ¬ IsUnconditional ({x : EuclideanSpace ℝ (Fin 2) | |x 0 + x 1| ≤ 1} :
          Set (EuclideanSpace ℝ (Fin 2))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx y hy a b ha hb hab
    change |a * x 0 + b * y 0 + (a * x 1 + b * y 1)| ≤ 1
    have hsplit : a * x 0 + b * y 0 + (a * x 1 + b * y 1) =
        a * (x 0 + x 1) + b * (y 0 + y 1) := by ring
    rw [hsplit]
    calc
      |a * (x 0 + x 1) + b * (y 0 + y 1)|
          ≤ |a * (x 0 + x 1)| + |b * (y 0 + y 1)| := abs_add_le _ _
      _ = a * |x 0 + x 1| + b * |y 0 + y 1| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * 1 + b * 1 :=
            add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
      _ = 1 := by linarith
  · intro x hx
    change |-x 0 + -x 1| ≤ 1
    have hneg : -x 0 + -x 1 = -(x 0 + x 1) := by ring
    rw [hneg, abs_neg]
    exact hx
  · intro hunc
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
    let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    have hx : x ∈ {z : EuclideanSpace ℝ (Fin 2) | |z 0 + z 1| ≤ 1} := by
      change |(1 : ℝ) + (-1)| ≤ 1
      norm_num
    have hyx : ∀ i : Fin 2, |y i| = |x i| := by
      rw [Fin.forall_fin_two]
      change |(1 : ℝ)| = |(1 : ℝ)| ∧ |(1 : ℝ)| = |(-1 : ℝ)|
      norm_num
    have hy := hunc hx y hyx
    change |(1 : ℝ) + 1| ≤ 1 at hy
    norm_num at hy

end PlanarWitnesses

/-! ### 3. Standard Gaussian Convex Closure and Minkowski-Sum Regularity -/

section TopologicalSymmetry

variable {E : Type*} [Neg E] [TopologicalSpace E] [ContinuousNeg E]

/-- If a set `K` is symmetric under negation, then so is its topological closure `closure K`. -/
theorem closure_neg_mem_of_neg_mem {K : Set E} (hK : ∀ x ∈ K, -x ∈ K) :
    ∀ x ∈ closure K, -x ∈ closure K := by
  intro x hx
  have hmap : (- · : E → E) '' K ⊆ K := by
    rintro _ ⟨y, hy, rfl⟩
    exact hK y hy
  exact closure_mono hmap (image_closure_subset_closure_image continuous_neg ⟨x, hx, rfl⟩)

end TopologicalSymmetry

section ClosedMinkowskiSum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- In a finite-dimensional real normed space, the Minkowski sum `K + T` of two closed sets is
Borel measurable, since it is a countable union of compact sums of bounded slices. -/
theorem measurableSet_add_of_isClosed {K T : Set E} (hK : IsClosed K) (hT : IsClosed T) :
    MeasurableSet (K + T) := by
  have heq : K + T = ⋃ m : ℕ, (K ∩ Metric.closedBall 0 m) + (T ∩ Metric.closedBall 0 m) := by
    apply Subset.antisymm
    · rintro _ ⟨x, hx, y, hy, rfl⟩
      obtain ⟨m, hm⟩ := exists_nat_ge (max ‖x‖ ‖y‖)
      refine mem_iUnion.mpr ⟨m, x, ⟨hx, ?_⟩, y, ⟨hy, ?_⟩, rfl⟩
      · simp only [Metric.mem_closedBall, dist_zero_right]
        exact (le_max_left ‖x‖ ‖y‖).trans hm
      · simp only [Metric.mem_closedBall, dist_zero_right]
        exact (le_max_right ‖x‖ ‖y‖).trans hm
    · exact iUnion_subset fun m ↦ Set.add_subset_add inter_subset_left inter_subset_left
  rw [heq]
  refine MeasurableSet.iUnion fun m ↦ ?_
  have hKm : IsCompact (K ∩ Metric.closedBall (0 : E) m) :=
    (isCompact_closedBall (0 : E) m).of_isClosed_subset
      (hK.inter Metric.isClosed_closedBall) inter_subset_right
  have hTm : IsCompact (T ∩ Metric.closedBall (0 : E) m) :=
    (isCompact_closedBall (0 : E) m).of_isClosed_subset
      (hT.inter Metric.isClosed_closedBall) inter_subset_right
  exact (hKm.add hTm).isClosed.measurableSet

end ClosedMinkowskiSum

section StdGaussianConvexRegularity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The topological frontier of any convex set in a finite-dimensional real inner product space has
standard Gaussian measure zero. -/
theorem stdGaussian_frontier_eq_zero_of_convex {K : Set E} (hK : Convex ℝ K) :
    stdGaussian E (frontier K) = 0 := by
  rw [TauCeti.Probability.stdGaussian_eq_withDensity_norm E,
    withDensity_apply _ isClosed_frontier.measurableSet]
  exact setLIntegral_measure_zero (frontier K) _
    (hK.addHaar_frontier (μ := (volume : Measure E)))

/-- Every convex set in a finite-dimensional real inner product space is null-measurable with
respect to `stdGaussian E`. -/
theorem nullMeasurableSet_stdGaussian_of_convex {K : Set E} (hK : Convex ℝ K) :
    NullMeasurableSet K (stdGaussian E) :=
  nullMeasurableSet_of_null_frontier (stdGaussian_frontier_eq_zero_of_convex hK)

/-- Replacing a convex set by its topological closure leaves its standard Gaussian measure
unchanged. -/
theorem stdGaussian_closure_eq_of_convex {K : Set E} (hK : Convex ℝ K) :
    stdGaussian E (closure K) = stdGaussian E K :=
  measure_closure_of_null_frontier (stdGaussian_frontier_eq_zero_of_convex hK)

/-- For any two convex sets `K` and `T`, intersecting their closures has the same standard Gaussian
measure as `K ∩ T`. -/
theorem stdGaussian_closure_inter_closure_eq_of_convex {K T : Set E}
    (hK : Convex ℝ K) (hT : Convex ℝ T) :
    stdGaussian E (closure K ∩ closure T) = stdGaussian E (K ∩ T) := by
  apply le_antisymm _ (measure_mono (Set.inter_subset_inter subset_closure subset_closure))
  have hsub : closure K ∩ closure T ⊆ (K ∩ T) ∪ (frontier K ∪ frontier T) := by
    rintro x ⟨hxK, hxT⟩
    by_cases h1 : x ∈ K
    · by_cases h2 : x ∈ T
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr (Or.inr ⟨hxT, fun hxin ↦ h2 (interior_subset hxin)⟩)
    · exact Or.inr (Or.inl ⟨hxK, fun hxin ↦ h1 (interior_subset hxin)⟩)
  calc
    stdGaussian E (closure K ∩ closure T)
        ≤ stdGaussian E ((K ∩ T) ∪ (frontier K ∪ frontier T)) := measure_mono hsub
    _ ≤ stdGaussian E (K ∩ T) + stdGaussian E (frontier K ∪ frontier T) := measure_union_le _ _
    _ ≤ stdGaussian E (K ∩ T) + (stdGaussian E (frontier K) + stdGaussian E (frontier T)) :=
        add_le_add_right (measure_union_le _ _) _
    _ = stdGaussian E (K ∩ T) := by
        rw [stdGaussian_frontier_eq_zero_of_convex hK,
          stdGaussian_frontier_eq_zero_of_convex hT, add_zero, add_zero]

/-- For any two convex sets `K` and `T`, the Minkowski sum `closure K + closure T` has the same
standard Gaussian measure as `K + T`. -/
theorem stdGaussian_closure_add_closure_eq_of_convex {K T : Set E}
    (hK : Convex ℝ K) (hT : Convex ℝ T) :
    stdGaussian E (closure K + closure T) = stdGaussian E (K + T) := by
  apply le_antisymm _ (measure_mono (Set.add_subset_add subset_closure subset_closure))
  have hsub : closure K + closure T ⊆ closure (K + T) := by
    rintro _ ⟨x, hx, y, hy, rfl⟩
    have hprod : (x, y) ∈ closure (K ×ˢ T) := by
      rw [closure_prod_eq]
      exact ⟨hx, hy⟩
    have himg : (fun p : E × E ↦ p.1 + p.2) '' (K ×ˢ T) = K + T := Set.image_prod (· + ·)
    rw [← himg]
    exact image_closure_subset_closure_image continuous_add ⟨(x, y), hprod, rfl⟩
  exact (measure_mono hsub).trans_eq (stdGaussian_closure_eq_of_convex (hK.add hT))

/-- For any set `S : Set E`, taking the convex hull of `closure S` gives the same standard Gaussian
measure as `convexHull ℝ S`. -/
theorem stdGaussian_convexHull_closure_eq (S : Set E) :
    stdGaussian E (convexHull ℝ (closure S)) = stdGaussian E (convexHull ℝ S) := by
  apply le_antisymm _ (measure_mono (convexHull_mono subset_closure))
  have hsub : convexHull ℝ (closure S) ⊆ closure (convexHull ℝ S) :=
    convexHull_min (closure_mono (subset_convexHull ℝ S)) (convex_convexHull ℝ S).closure
  exact (measure_mono hsub).trans_eq (stdGaussian_closure_eq_of_convex (convex_convexHull ℝ S))

/-- For any two sets `K, T : Set E`, taking the convex hull of `closure K ∪ closure T` gives the
same standard Gaussian measure as `convexHull ℝ (K ∪ T)`. -/
theorem stdGaussian_convexHull_closure_union_eq (K T : Set E) :
    stdGaussian E (convexHull ℝ (closure K ∪ closure T)) =
      stdGaussian E (convexHull ℝ (K ∪ T)) := by
  rw [← closure_union, stdGaussian_convexHull_closure_eq]

end StdGaussianConvexRegularity

end Papers.arxiv_2407_15684
