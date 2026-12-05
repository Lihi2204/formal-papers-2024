module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jon Henshaw, Aviv Gibali, and Thomas Humphries,
"Plug-and-play superiorization", arXiv:2410.23401 (v2), https://arxiv.org/abs/2410.23401.
Original paper copyright (c) 2024-2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import PaperLib.Optimization.FirstOrder.ConvexGradient
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.UniformSpace.Cauchy

/-!
# Perturbation Resilience and Conventional/Adaptive Superiorization Theory

This module develops the general operator-theoretic foundations of the superiorization methodology
over real normed and Hilbert spaces, specializing directly to `EuclideanSpace ℝ (Fin J)`:

- **Convex feasibility and sum-of-distances proximity**: the convex feasibility intersection
  `Papers.arxiv_2410_23401.convexFeasibleSet` (`⋂ i, C i`) and the finite sum-of-distances
  proximity function `Papers.arxiv_2410_23401.infDistSumProximity` (`∑ i, Metric.infDist x (C i)`),
  together with convexity, closedness, nonnegativity, `(Fintype.card ι)`-Lipschitz and uniform
  continuity, and the exact zero-locus characterization on nonempty closed sets.
- **Basic, perturbed, and admissible iterations**: unperturbed fixed-point iterates
  `Papers.arxiv_2410_23401.basicIter`, additive superiorized iterates
  `Papers.arxiv_2410_23401.perturbedIter` (`x^{k+1} = P (x^k + β_k • ν^k)`), shift identities, and
  `Papers.arxiv_2410_23401.IsAdmissiblePerturbation` (nonnegative summable step sizes paired with
  norm-bounded directions), including shift closure and cofinite invariance for finitely many
  unrolled warm-start perturbations.
- **Bounded and strong perturbation resilience**:
  `Papers.arxiv_2410_23401.IsBoundedPerturbationResilient`,
  `Papers.arxiv_2410_23401.IsEpsCompatible`, `Papers.arxiv_2410_23401.HasIterOutput`,
  `Papers.arxiv_2410_23401.iterOutput` (first `ε`-compatible iterate),
  `Papers.arxiv_2410_23401.IsStronglyPerturbationResilient`, problem-family variants, and strict
  positive-step termination
  `Papers.arxiv_2410_23401.exists_pos_step_lt_of_isStronglyPerturbationResilient`.
- **Herman–Garduño–Davidi–Censor sufficient conditions**: equivalent-norm nonexpansiveness
  `Papers.arxiv_2410_23401.IsEquivNormNonexpansive` (unifying `1`-Lipschitz operators and
  diagonally weighted Euclidean norms), the quantitative tail drift bound
  `Papers.arxiv_2410_23401.norm_perturbedIter_sub_basicIter_le_of_isEquivNormNonexpansive`,
  unconditional proofs of bounded perturbation resilience on complete spaces and strong
  perturbation resilience under `Papers.arxiv_2410_23401.IsBoundedlyConvergent` and uniform
  continuity of `Pr`, and fixed-point identification for convergent perturbed trajectories.
- **Conventional and adaptive superiorization mechanisms**: normalized negative gradient directions
  `Papers.arxiv_2410_23401.negUnitDir`, geometric backtracking finite termination for initial and
  subsequent inner-loop steps, aggregated multi-step perturbation summability (`≤ α / (1 - γ)`) and
  admissibility `Papers.arxiv_2410_23401.isAdmissiblePerturbation_aggregatedPerturbation`, the
  adaptive subgradient/gradient level-projector step `Papers.arxiv_2410_23401.adaptiveSupStep`,
  desirability numbers `Papers.arxiv_2410_23401.desirabilityNumber`, noisy/noiseless level updates,
  and Cegielski's cutter inequality `Papers.arxiv_2410_23401.norm_adaptiveSupStep_sub_sq_le`.
- **Concrete Euclidean benchmarks and hypothesis sharpness**: a non-degenerate contraction witness
  on `EuclideanSpace ℝ (Fin 2)` and a counterexample on `EuclideanSpace ℝ (Fin 1)` proving that
  `id` with `Pr x = ‖x‖` is `1`-Lipschitz and pointwise convergent yet neither boundedly convergent
  nor strongly perturbation resilient.

## Main declarations

- `Papers.arxiv_2410_23401.convexFeasibleSet`, `Papers.arxiv_2410_23401.infDistSumProximity`,
  `Papers.arxiv_2410_23401.lipschitzWith_infDistSumProximity`,
  `Papers.arxiv_2410_23401.infDistSumProximity_eq_zero_iff_mem_convexFeasibleSet`.
- `Papers.arxiv_2410_23401.basicIter`, `Papers.arxiv_2410_23401.perturbedIter`,
  `Papers.arxiv_2410_23401.perturbedIter_shift`,
  `Papers.arxiv_2410_23401.IsAdmissiblePerturbation`,
  `Papers.arxiv_2410_23401.IsAdmissiblePerturbation.shift`,
  `Papers.arxiv_2410_23401.IsAdmissiblePerturbation.of_cofinite_eq`.
- `Papers.arxiv_2410_23401.IsBoundedPerturbationResilient`,
  `Papers.arxiv_2410_23401.IsFamilyBoundedPerturbationResilient`,
  `Papers.arxiv_2410_23401.IsEpsCompatible`, `Papers.arxiv_2410_23401.HasIterOutput`,
  `Papers.arxiv_2410_23401.iterOutput`,
  `Papers.arxiv_2410_23401.IsStronglyPerturbationResilient`,
  `Papers.arxiv_2410_23401.IsFamilyStronglyPerturbationResilient`,
  `Papers.arxiv_2410_23401.exists_pos_step_lt_of_isStronglyPerturbationResilient`.
- `Papers.arxiv_2410_23401.IsEquivNormNonexpansive`,
  `Papers.arxiv_2410_23401.LipschitzWith.isEquivNormNonexpansive`,
  `Papers.arxiv_2410_23401.norm_perturbedIter_sub_basicIter_le_of_isEquivNormNonexpansive`,
  `Papers.arxiv_2410_23401.isBoundedPerturbationResilient_of_isEquivNormNonexpansive`,
  `Papers.arxiv_2410_23401.isBoundedPerturbationResilient_of_lipschitzWith_one`,
  `Papers.arxiv_2410_23401.isFixedPt_of_tendsto_perturbedIter`,
  `Papers.arxiv_2410_23401.IsBoundedlyConvergent`,
  `Papers.arxiv_2410_23401.isStronglyPerturbationResilient_of_isEquivNormNonexpansive`,
  `Papers.arxiv_2410_23401.isStronglyPerturbationResilient_of_lipschitzWith_one`.
- `Papers.arxiv_2410_23401.negUnitDir`,
  `Papers.arxiv_2410_23401.exists_geom_descent_of_hasGradientAt`,
  `Papers.arxiv_2410_23401.exists_geom_descent_of_lt_of_continuousAt`,
  `Papers.arxiv_2410_23401.aggregatedPerturbation`,
  `Papers.arxiv_2410_23401.summable_norm_aggregatedPerturbation`,
  `Papers.arxiv_2410_23401.tsum_norm_aggregatedPerturbation_le`,
  `Papers.arxiv_2410_23401.isAdmissiblePerturbation_aggregatedPerturbation`.
- `Papers.arxiv_2410_23401.adaptiveSupStep`, `Papers.arxiv_2410_23401.desirabilityNumber`,
  `Papers.arxiv_2410_23401.adaptiveLevelNextNoisy`,
  `Papers.arxiv_2410_23401.adaptiveLevelNextNoiseless`,
  `Papers.arxiv_2410_23401.norm_adaptiveSupStep_sub_sq_le`,
  `Papers.arxiv_2410_23401.norm_adaptiveSupStep_sub_le`.
- `Papers.arxiv_2410_23401.exists_perturbationResilient_contraction_fin2`,
  `Papers.arxiv_2410_23401.not_isBoundedlyConvergent_id_norm_fin1`,
  `Papers.arxiv_2410_23401.not_isStronglyPerturbationResilient_id_norm_fin1`.

## Source correspondence

- `arXiv:2410.23401v2`, Section 2.1:
  - Convex feasibility problem (Eq. (1)) and sum-of-distances proximity:
    `Papers.arxiv_2410_23401.convexFeasibleSet`, `Papers.arxiv_2410_23401.infDistSumProximity`.
  - Basic iteration (Eq. (2)) and superiorized iteration (Eq. (3)):
    `Papers.arxiv_2410_23401.basicIter`, `Papers.arxiv_2410_23401.perturbedIter`,
    `Papers.arxiv_2410_23401.IsAdmissiblePerturbation`.
  - Definition 1 (bounded perturbation resilience):
    `Papers.arxiv_2410_23401.IsBoundedPerturbationResilient`,
    `Papers.arxiv_2410_23401.IsFamilyBoundedPerturbationResilient`.
  - Definition 2 (strong perturbation resilience):
    `Papers.arxiv_2410_23401.IsEpsCompatible`, `Papers.arxiv_2410_23401.HasIterOutput`,
    `Papers.arxiv_2410_23401.iterOutput`,
    `Papers.arxiv_2410_23401.IsStronglyPerturbationResilient`,
    `Papers.arxiv_2410_23401.IsFamilyStronglyPerturbationResilient`,
    `Papers.arxiv_2410_23401.exists_pos_step_lt_of_isStronglyPerturbationResilient`.
  - Algorithm 1 and Section 2.2 aggregated inner-loop perturbation remark:
    `Papers.arxiv_2410_23401.negUnitDir`,
    `Papers.arxiv_2410_23401.exists_geom_descent_of_hasGradientAt`,
    `Papers.arxiv_2410_23401.exists_geom_descent_of_lt_of_continuousAt`,
    `Papers.arxiv_2410_23401.aggregatedPerturbation`,
    `Papers.arxiv_2410_23401.isAdmissiblePerturbation_aggregatedPerturbation`.
  - Algorithm 2: `Papers.arxiv_2410_23401.adaptiveSupStep`,
    `Papers.arxiv_2410_23401.desirabilityNumber`,
    `Papers.arxiv_2410_23401.adaptiveLevelNextNoisy`,
    `Papers.arxiv_2410_23401.adaptiveLevelNextNoiseless`,
    `Papers.arxiv_2410_23401.norm_adaptiveSupStep_sub_sq_le`.
- `arXiv:2410.23401v2`, Section 2.4 (Herman–Garduño–Davidi–Censor resilience criterion):
  `Papers.arxiv_2410_23401.IsEquivNormNonexpansive`,
  `Papers.arxiv_2410_23401.IsBoundedlyConvergent`,
  `Papers.arxiv_2410_23401.isBoundedPerturbationResilient_of_isEquivNormNonexpansive`,
  `Papers.arxiv_2410_23401.isStronglyPerturbationResilient_of_isEquivNormNonexpansive`.
- `arXiv:2410.23401v2`, Section 5 (finitely many unrolled warm-start perturbations followed by
  summable perturbations):
  `Papers.arxiv_2410_23401.IsAdmissiblePerturbation.of_cofinite_eq`.
-/

@[expose] public section

open Filter Set Topology PaperLib.Optimization.FirstOrder
open scoped BigOperators InnerProductSpace NNReal

namespace Papers.arxiv_2410_23401

/-! ### 1. Convex Feasibility Problem and Sum-of-Distances Proximity -/

section ConvexFeasibility

/-- The feasible intersection `⋂ i, C i` of an indexed family of constraint sets `C : ι → Set E`. -/
def convexFeasibleSet {ι : Type*} {E : Type*} (C : ι → Set E) : Set E :=
  ⋂ i, C i

/-- Definitional unfolding of `Papers.arxiv_2410_23401.convexFeasibleSet`. -/
theorem convexFeasibleSet_def {ι : Type*} {E : Type*} (C : ι → Set E) :
    convexFeasibleSet C = ⋂ i, C i :=
  rfl

@[simp, grind =]
theorem mem_convexFeasibleSet_iff {ι : Type*} {E : Type*} {C : ι → Set E} {x : E} :
    x ∈ convexFeasibleSet C ↔ ∀ i, x ∈ C i :=
  Set.mem_iInter

/-- If each constraint set `C i` is convex over `ℝ`, then `convexFeasibleSet C` is convex. -/
theorem convex_convexFeasibleSet {ι : Type*} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {C : ι → Set E} (hC : ∀ i, Convex ℝ (C i)) :
    Convex ℝ (convexFeasibleSet C) :=
  convex_iInter hC

/-- If each constraint set `C i` is closed, then `convexFeasibleSet C` is closed. -/
theorem isClosed_convexFeasibleSet {ι : Type*} {E : Type*} [TopologicalSpace E]
    {C : ι → Set E} (hC : ∀ i, IsClosed (C i)) :
    IsClosed (convexFeasibleSet C) :=
  isClosed_iInter hC

/-- Sum-of-distances proximity function `x ↦ ∑ i, Metric.infDist x (C i)` measuring constraint
violation across a finite family of sets `C : ι → Set E`. -/
noncomputable def infDistSumProximity {ι : Type*} [Fintype ι] {E : Type*} [PseudoMetricSpace E]
    (C : ι → Set E) (x : E) : ℝ :=
  ∑ i, Metric.infDist x (C i)

/-- Function-level unfolding of `Papers.arxiv_2410_23401.infDistSumProximity`. -/
theorem infDistSumProximity_def {ι : Type*} [Fintype ι] {E : Type*} [PseudoMetricSpace E]
    (C : ι → Set E) :
    infDistSumProximity C = fun x ↦ ∑ i, Metric.infDist x (C i) :=
  rfl

@[simp, grind =]
theorem infDistSumProximity_apply {ι : Type*} [Fintype ι] {E : Type*} [PseudoMetricSpace E]
    (C : ι → Set E) (x : E) :
    infDistSumProximity C x = ∑ i, Metric.infDist x (C i) :=
  rfl

/-- `Papers.arxiv_2410_23401.infDistSumProximity` takes nonnegative values everywhere. -/
theorem infDistSumProximity_nonneg {ι : Type*} [Fintype ι] {E : Type*} [PseudoMetricSpace E]
    (C : ι → Set E) (x : E) :
    0 ≤ infDistSumProximity C x :=
  Finset.sum_nonneg fun _ _ ↦ Metric.infDist_nonneg

/-- `Papers.arxiv_2410_23401.infDistSumProximity` across `ι` sets is Lipschitz with constant
`Fintype.card ι`. -/
theorem lipschitzWith_infDistSumProximity {ι : Type*} [Fintype ι] {E : Type*}
    [PseudoMetricSpace E] (C : ι → Set E) :
    LipschitzWith (Fintype.card ι) (infDistSumProximity C) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  calc
    dist (infDistSumProximity C x) (infDistSumProximity C y)
      = ‖∑ i, (Metric.infDist x (C i) - Metric.infDist y (C i))‖ := by
          rw [Real.dist_eq, infDistSumProximity_apply, infDistSumProximity_apply,
            ← Finset.sum_sub_distrib, Real.norm_eq_abs]
    _ ≤ ∑ i : ι, ‖Metric.infDist x (C i) - Metric.infDist y (C i)‖ := norm_sum_le _ _
    _ ≤ ∑ _i : ι, dist x y := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          simpa [Real.dist_eq, Real.norm_eq_abs] using
            (Metric.lipschitz_infDist_pt (C i)).dist_le_mul x y
    _ = (Fintype.card ι : ℝ≥0) * dist x y := by
          simp [Finset.sum_const, nsmul_eq_mul]

/-- `infDistSumProximity` is uniformly continuous on any pseudometric space. -/
theorem uniformContinuous_infDistSumProximity {ι : Type*} [Fintype ι] {E : Type*}
    [PseudoMetricSpace E] (C : ι → Set E) :
    UniformContinuous (infDistSumProximity C) :=
  (lipschitzWith_infDistSumProximity C).uniformContinuous

/-- For nonempty closed constraint sets `C i`, `infDistSumProximity C x = 0` holds if and only if
`x` belongs to `convexFeasibleSet C`. -/
theorem infDistSumProximity_eq_zero_iff_mem_convexFeasibleSet {ι : Type*} [Fintype ι] {E : Type*}
    [PseudoMetricSpace E] {C : ι → Set E} (hClosed : ∀ i, IsClosed (C i))
    (hNe : ∀ i, (C i).Nonempty) (x : E) :
    infDistSumProximity C x = 0 ↔ x ∈ convexFeasibleSet C := by
  rw [infDistSumProximity_apply,
    Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ Metric.infDist_nonneg), mem_convexFeasibleSet_iff]
  refine ⟨fun h i ↦ ?_, fun h i _ ↦ Metric.infDist_zero_of_mem (h i)⟩
  rw [← (hClosed i).closure_eq, Metric.mem_closure_iff_infDist_zero (hNe i)]
  exact h i (Finset.mem_univ i)

end ConvexFeasibility

/-! ### 2. Basic Iterations, Perturbed Iterations, and Admissible Perturbations -/

section Iterations

/-- Iterate sequence `x^k = P^[k] x₀` of a basic operator `P : E → E` starting from `x₀`. -/
def basicIter {E : Type*} (P : E → E) (x₀ : E) (k : ℕ) : E :=
  P^[k] x₀

/-- Definitional unfolding of `Papers.arxiv_2410_23401.basicIter`. -/
theorem basicIter_def {E : Type*} (P : E → E) (x₀ : E) (k : ℕ) :
    basicIter P x₀ k = P^[k] x₀ :=
  rfl

@[simp, grind =]
theorem basicIter_zero {E : Type*} (P : E → E) (x₀ : E) :
    basicIter P x₀ 0 = x₀ :=
  rfl

@[simp, grind =]
theorem basicIter_succ {E : Type*} (P : E → E) (x₀ : E) (k : ℕ) :
    basicIter P x₀ (k + 1) = P (basicIter P x₀ k) :=
  Function.iterate_succ_apply' P k x₀

/-- Semigroup addition identity for `Papers.arxiv_2410_23401.basicIter`. -/
theorem basicIter_add {E : Type*} (P : E → E) (x₀ : E) (m n : ℕ) :
    basicIter P (basicIter P x₀ m) n = basicIter P x₀ (m + n) := by
  rw [basicIter_def, basicIter_def, basicIter_def, ← Function.iterate_add_apply, Nat.add_comm]

/-- Superiorized (additively perturbed) iterate sequence defined recursively by `x^0 = x₀` and
`x^{k+1} = P (x^k + β k • ν k)`. -/
def perturbedIter {E : Type*} [Add E] [SMul ℝ E] (P : E → E) (β : ℕ → ℝ) (ν : ℕ → E)
    (x₀ : E) : ℕ → E
  | 0 => x₀
  | k + 1 => P (perturbedIter P β ν x₀ k + β k • ν k)

/-- Recursive specification of `Papers.arxiv_2410_23401.perturbedIter`. -/
theorem perturbedIter_def {E : Type*} [Add E] [SMul ℝ E] (P : E → E) (β : ℕ → ℝ) (ν : ℕ → E)
    (x₀ : E) :
    perturbedIter P β ν x₀ 0 = x₀ ∧
      ∀ k, perturbedIter P β ν x₀ (k + 1) = P (perturbedIter P β ν x₀ k + β k • ν k) :=
  ⟨rfl, fun _ ↦ rfl⟩

@[simp, grind =]
theorem perturbedIter_zero {E : Type*} [Add E] [SMul ℝ E] (P : E → E) (β : ℕ → ℝ) (ν : ℕ → E)
    (x₀ : E) :
    perturbedIter P β ν x₀ 0 = x₀ :=
  rfl

@[simp, grind =]
theorem perturbedIter_succ {E : Type*} [Add E] [SMul ℝ E] (P : E → E) (β : ℕ → ℝ) (ν : ℕ → E)
    (x₀ : E) (k : ℕ) :
    perturbedIter P β ν x₀ (k + 1) = P (perturbedIter P β ν x₀ k + β k • ν k) :=
  rfl

@[simp]
theorem perturbedIter_zero_beta {E : Type*} [AddCommMonoid E] [Module ℝ E] (P : E → E)
    (ν : ℕ → E) (x₀ : E) :
    perturbedIter P 0 ν x₀ = basicIter P x₀ := by
  ext k
  induction k with
  | zero => rfl
  | succ k ih => simp [ih]

/-- Time-shift identity for `Papers.arxiv_2410_23401.perturbedIter`: restarting from
`perturbedIter P β ν x₀ m` with shifted schedules `k ↦ β (m + k)` and `k ↦ ν (m + k)` reproduces
step `m + n`. -/
theorem perturbedIter_shift {E : Type*} [Add E] [SMul ℝ E] (P : E → E) (β : ℕ → ℝ) (ν : ℕ → E)
    (x₀ : E) (m n : ℕ) :
    perturbedIter P (fun k ↦ β (m + k)) (fun k ↦ ν (m + k)) (perturbedIter P β ν x₀ m) n =
      perturbedIter P β ν x₀ (m + n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [perturbedIter_succ, ih, Nat.add_succ, perturbedIter_succ]

end Iterations

section AdmissiblePerturbations

variable {E : Type*} [SeminormedAddCommGroup E]

/-- A perturbation pair `(β, ν)` is *admissible* for superiorization if all step sizes `β k` are
nonnegative, `∑ k, β k` is summable, and the direction sequence `ν` is norm-bounded. -/
def IsAdmissiblePerturbation (β : ℕ → ℝ) (ν : ℕ → E) : Prop :=
  (∀ k, 0 ≤ β k) ∧ Summable β ∧ Bornology.IsBounded (Set.range ν)

/-- Definitional unfolding of `Papers.arxiv_2410_23401.IsAdmissiblePerturbation`. -/
theorem isAdmissiblePerturbation_def (β : ℕ → ℝ) (ν : ℕ → E) :
    IsAdmissiblePerturbation β ν =
      ((∀ k, 0 ≤ β k) ∧ Summable β ∧ Bornology.IsBounded (Set.range ν)) :=
  rfl

@[simp, grind =]
theorem isAdmissiblePerturbation_iff {β : ℕ → ℝ} {ν : ℕ → E} :
    IsAdmissiblePerturbation β ν ↔
      (∀ k, 0 ≤ β k) ∧ Summable β ∧ Bornology.IsBounded (Set.range ν) :=
  Iff.rfl

/-- Every admissible perturbation has a nonnegative uniform norm bound `M` on its directions `ν`. -/
theorem IsAdmissiblePerturbation.exists_norm_le {β : ℕ → ℝ} {ν : ℕ → E}
    (h : IsAdmissiblePerturbation β ν) :
    ∃ M ≥ 0, ∀ k, ‖ν k‖ ≤ M := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp h.2.2
  exact ⟨max C 0, le_max_right C 0,
    fun k ↦ (hC (ν k) (Set.mem_range_self k)).trans (le_max_left C 0)⟩

/-- Construct `Papers.arxiv_2410_23401.IsAdmissiblePerturbation` from a pointwise norm bound
`∀ k, ‖ν k‖ ≤ M`. -/
theorem isAdmissiblePerturbation_of_norm_le {β : ℕ → ℝ} {ν : ℕ → E} {M : ℝ}
    (hβ₀ : ∀ k, 0 ≤ β k) (hβ : Summable β) (hν : ∀ k, ‖ν k‖ ≤ M) :
    IsAdmissiblePerturbation β ν := by
  refine ⟨hβ₀, hβ, isBounded_iff_forall_norm_le.mpr ⟨M, ?_⟩⟩
  rintro _ ⟨k, rfl⟩
  exact hν k

/-- If `(β, ν)` is an admissible perturbation, then `k ↦ β k * ‖ν k‖` is summable. -/
theorem IsAdmissiblePerturbation.summable_mul_norm {β : ℕ → ℝ} {ν : ℕ → E}
    (h : IsAdmissiblePerturbation β ν) :
    Summable (fun k ↦ β k * ‖ν k‖) := by
  obtain ⟨M, _, hM⟩ := h.exists_norm_le
  exact Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (h.1 k) (norm_nonneg (ν k)))
    (fun k ↦ mul_le_mul_of_nonneg_left (hM k) (h.1 k)) (h.2.1.mul_right M)

/-- Shifting an admissible perturbation `(β, ν)` by `m` indices preserves admissibility. -/
theorem IsAdmissiblePerturbation.shift {β : ℕ → ℝ} {ν : ℕ → E}
    (h : IsAdmissiblePerturbation β ν) (m : ℕ) :
    IsAdmissiblePerturbation (fun k ↦ β (m + k)) (fun k ↦ ν (m + k)) := by
  refine ⟨fun k ↦ h.1 (m + k), ?_, ?_⟩
  · have hshift : (fun k ↦ β (m + k)) = fun k ↦ β (k + m) := by
      ext k; rw [Nat.add_comm]
    rw [hshift]
    exact (summable_nat_add_iff m).mpr h.2.1
  · refine h.2.2.subset ?_
    rintro _ ⟨k, rfl⟩
    exact Set.mem_range_self (m + k)

/-- Modifying an admissible perturbation `(β, ν)` on finitely many initial indices `k < K₀`
(preserving `0 ≤ β' k`) preserves admissibility, modeling hybrid unrolled warm-start schedules. -/
theorem IsAdmissiblePerturbation.of_cofinite_eq {β β' : ℕ → ℝ} {ν ν' : ℕ → E}
    (h : IsAdmissiblePerturbation β ν) (hβ'₀ : ∀ k, 0 ≤ β' k) {K₀ : ℕ}
    (hβ_eq : ∀ k ≥ K₀, β' k = β k) (hν_eq : ∀ k ≥ K₀, ν' k = ν k) :
    IsAdmissiblePerturbation β' ν' := by
  have hβ_tail : (fun k ↦ β' (k + K₀)) = fun k ↦ β (k + K₀) := by
    ext k
    exact hβ_eq (k + K₀) (Nat.le_add_left K₀ k)
  have hβ'_sum : Summable β' :=
    (summable_nat_add_iff K₀).mp (hβ_tail ▸ (summable_nat_add_iff K₀).mpr h.2.1)
  obtain ⟨M, hM₀, hM⟩ := h.exists_norm_le
  let B : ℝ := max M (∑ i ∈ Finset.range K₀, ‖ν' i‖)
  refine isAdmissiblePerturbation_of_norm_le hβ'₀ hβ'_sum (M := B) fun k ↦ ?_
  by_cases hk : K₀ ≤ k
  · rw [hν_eq k hk]
    exact (hM k).trans (le_max_left _ _)
  · have hk_mem : k ∈ Finset.range K₀ := Finset.mem_range.mpr (Nat.lt_of_not_ge hk)
    have hle_sum : ‖ν' k‖ ≤ ∑ i ∈ Finset.range K₀, ‖ν' i‖ :=
      Finset.single_le_sum (fun i _ ↦ norm_nonneg (ν' i)) hk_mem
    exact hle_sum.trans (le_max_right _ _)

end AdmissiblePerturbations

section AdmissiblePerturbationsNormedSpace

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- If `(β, ν)` is an admissible perturbation in a real seminormed space, then the perturbation
norms `k ↦ ‖β k • ν k‖` are summable. -/
theorem IsAdmissiblePerturbation.summable_norm_smul {β : ℕ → ℝ} {ν : ℕ → E}
    (h : IsAdmissiblePerturbation β ν) :
    Summable (fun k ↦ ‖β k • ν k‖) := by
  have heq : (fun k ↦ ‖β k • ν k‖) = fun k ↦ β k * ‖ν k‖ := by
    ext k
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (h.1 k)]
  rw [heq]
  exact h.summable_mul_norm

end AdmissiblePerturbationsNormedSpace

/-! ### 3. Bounded and Strong Perturbation Resilience -/

section PerturbationResilienceDefs

/-- A point `x` is *`ε`-compatible* with proximity function `Pr` if `Pr x ≤ ε`. -/
def IsEpsCompatible {E : Type*} (Pr : E → ℝ) (ε : ℝ) (x : E) : Prop :=
  Pr x ≤ ε

/-- Definitional unfolding of `Papers.arxiv_2410_23401.IsEpsCompatible`. -/
theorem isEpsCompatible_def {E : Type*} (Pr : E → ℝ) (ε : ℝ) (x : E) :
    IsEpsCompatible Pr ε x = (Pr x ≤ ε) :=
  rfl

@[simp, grind =]
theorem isEpsCompatible_iff {E : Type*} {Pr : E → ℝ} {ε : ℝ} {x : E} :
    IsEpsCompatible Pr ε x ↔ Pr x ≤ ε :=
  Iff.rfl

/-- Monotonicity of `Papers.arxiv_2410_23401.IsEpsCompatible` with respect to the compatibility
threshold. -/
theorem IsEpsCompatible.mono {E : Type*} {Pr : E → ℝ} {ε ε' : ℝ} {x : E}
    (h : IsEpsCompatible Pr ε x) (hε : ε ≤ ε') :
    IsEpsCompatible Pr ε' x :=
  h.trans hε

/-- An iterate sequence `seq : ℕ → E` has a well-defined `ε`-output under proximity function `Pr`
if at least one iterate `seq k` is `ε`-compatible. -/
def HasIterOutput {E : Type*} (seq : ℕ → E) (Pr : E → ℝ) (ε : ℝ) : Prop :=
  ∃ k : ℕ, IsEpsCompatible Pr ε (seq k)

/-- Definitional unfolding of `Papers.arxiv_2410_23401.HasIterOutput`. -/
theorem hasIterOutput_def {E : Type*} (seq : ℕ → E) (Pr : E → ℝ) (ε : ℝ) :
    HasIterOutput seq Pr ε = (∃ k : ℕ, IsEpsCompatible Pr ε (seq k)) :=
  rfl

@[simp, grind =]
theorem hasIterOutput_iff {E : Type*} {seq : ℕ → E} {Pr : E → ℝ} {ε : ℝ} :
    HasIterOutput seq Pr ε ↔ ∃ k : ℕ, IsEpsCompatible Pr ε (seq k) :=
  Iff.rfl

/-- Monotonicity of `Papers.arxiv_2410_23401.HasIterOutput` in the tolerance `ε`. -/
theorem HasIterOutput.mono {E : Type*} {seq : ℕ → E} {Pr : E → ℝ} {ε ε' : ℝ}
    (h : HasIterOutput seq Pr ε) (hε : ε ≤ ε') :
    HasIterOutput seq Pr ε' :=
  let ⟨k, hk⟩ := h
  ⟨k, hk.mono hε⟩

/-- The *output* of an iterate sequence `seq` at tolerance `ε` with respect to `Pr`: the first
`ε`-compatible iterate `some (seq k)` if one exists, and `none` otherwise. -/
noncomputable def iterOutput {E : Type*} (seq : ℕ → E) (Pr : E → ℝ) (ε : ℝ) : Option E := by
  classical
  exact if h : ∃ k : ℕ, IsEpsCompatible Pr ε (seq k) then some (seq (Nat.find h)) else none

/-- Definitional unfolding of `Papers.arxiv_2410_23401.iterOutput`. -/
theorem iterOutput_def {E : Type*} (seq : ℕ → E) (Pr : E → ℝ) (ε : ℝ) :
    iterOutput seq Pr ε = (by
      classical
      exact if h : ∃ k : ℕ, IsEpsCompatible Pr ε (seq k) then some (seq (Nat.find h)) else none) :=
  rfl

@[simp]
theorem isSome_iterOutput_iff {E : Type*} {seq : ℕ → E} {Pr : E → ℝ} {ε : ℝ} :
    (iterOutput seq Pr ε).isSome ↔ HasIterOutput seq Pr ε := by
  classical
  rw [iterOutput_def, hasIterOutput_def]
  split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
  · exact ⟨fun hs ↦ False.elim (by simp at hs), fun hh ↦ absurd hh h⟩

@[simp]
theorem iterOutput_eq_none_iff {E : Type*} {seq : ℕ → E} {Pr : E → ℝ} {ε : ℝ} :
    iterOutput seq Pr ε = none ↔ ¬ HasIterOutput seq Pr ε := by
  classical
  rw [iterOutput_def, hasIterOutput_def]
  split_ifs with h
  · exact ⟨fun hs ↦ False.elim (by simp at hs), fun hh ↦ hh h⟩
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩

/-- Whenever `iterOutput seq Pr ε = some y`, `y` is the earliest `ε`-compatible iterate in `seq`:
`seq k = y`, `Pr y ≤ ε`, and `ε < Pr (seq j)` for every `j < k`. -/
theorem exists_first_index_of_iterOutput_eq_some {E : Type*} {seq : ℕ → E} {Pr : E → ℝ} {ε : ℝ}
    {y : E} (hy : iterOutput seq Pr ε = some y) :
    ∃ k : ℕ, seq k = y ∧ IsEpsCompatible Pr ε y ∧ ∀ j < k, ε < Pr (seq j) := by
  classical
  rw [iterOutput_def] at hy
  split_ifs at hy with h
  have hseq : seq (Nat.find h) = y := Option.some.inj hy
  refine ⟨Nat.find h, hseq, hseq ▸ Nat.find_spec h, fun j hj ↦ ?_⟩
  exact not_le.mp (isEpsCompatible_iff.not.mp (Nat.find_min h hj))

/-- Any returned value `iterOutput seq Pr ε = some y` is `ε`-compatible with `Pr`. -/
theorem isEpsCompatible_of_iterOutput_eq_some {E : Type*} {seq : ℕ → E} {Pr : E → ℝ} {ε : ℝ}
    {y : E} (hy : iterOutput seq Pr ε = some y) :
    IsEpsCompatible Pr ε y :=
  (exists_first_index_of_iterOutput_eq_some hy).choose_spec.2.1

end PerturbationResilienceDefs

section PerturbationResilienceNormed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An operator `P : E → E` is *bounded perturbation resilient* with respect to solution set `S` if
convergence of `basicIter P x₀` into `S` from every `x₀` implies convergence of
`perturbedIter P β ν x₀` into `S` from every `x₀` for every admissible perturbation `(β, ν)`. -/
def IsBoundedPerturbationResilient (P : E → E) (S : Set E) : Prop :=
  (∀ x₀ : E, ∃ xStar ∈ S, Tendsto (basicIter P x₀) atTop (𝓝 xStar)) →
    ∀ (β : ℕ → ℝ) (ν : ℕ → E), IsAdmissiblePerturbation β ν →
      ∀ x₀ : E, ∃ yStar ∈ S, Tendsto (perturbedIter P β ν x₀) atTop (𝓝 yStar)

/-- Definitional unfolding of `Papers.arxiv_2410_23401.IsBoundedPerturbationResilient`. -/
theorem isBoundedPerturbationResilient_def (P : E → E) (S : Set E) :
    IsBoundedPerturbationResilient P S =
      ((∀ x₀ : E, ∃ xStar ∈ S, Tendsto (basicIter P x₀) atTop (𝓝 xStar)) →
        ∀ (β : ℕ → ℝ) (ν : ℕ → E), IsAdmissiblePerturbation β ν →
          ∀ x₀ : E, ∃ yStar ∈ S, Tendsto (perturbedIter P β ν x₀) atTop (𝓝 yStar)) :=
  rfl

@[simp, grind =]
theorem isBoundedPerturbationResilient_iff {P : E → E} {S : Set E} :
    IsBoundedPerturbationResilient P S ↔
      ((∀ x₀ : E, ∃ xStar ∈ S, Tendsto (basicIter P x₀) atTop (𝓝 xStar)) →
        ∀ (β : ℕ → ℝ) (ν : ℕ → E), IsAdmissiblePerturbation β ν →
          ∀ x₀ : E, ∃ yStar ∈ S, Tendsto (perturbedIter P β ν x₀) atTop (𝓝 yStar)) :=
  Iff.rfl

/-- An operator `P : E → E` is *strongly perturbation resilient* with respect to proximity function
`Pr : E → ℝ` if:
1. there exists `ε > 0` for which `basicIter P x₀` attains an `ε`-compatible iterate from every
   `x₀ : E`; and
2. for every `ε > 0` such that `basicIter P x` attains an `ε`-compatible iterate from every `x`,
   every admissible perturbation `(β, ν)`, every initial state `x₀`, and every `ε' > ε`,
   `perturbedIter P β ν x₀` attains an `ε'`-compatible iterate. -/
def IsStronglyPerturbationResilient (P : E → E) (Pr : E → ℝ) : Prop :=
  (∃ ε > 0, ∀ x₀ : E, HasIterOutput (basicIter P x₀) Pr ε) ∧
    (∀ ε > 0, (∀ x : E, HasIterOutput (basicIter P x) Pr ε) →
      ∀ (β : ℕ → ℝ) (ν : ℕ → E), IsAdmissiblePerturbation β ν →
        ∀ (x₀ : E) {ε' : ℝ}, ε < ε' → HasIterOutput (perturbedIter P β ν x₀) Pr ε')

/-- Definitional unfolding of `Papers.arxiv_2410_23401.IsStronglyPerturbationResilient`. -/
theorem isStronglyPerturbationResilient_def (P : E → E) (Pr : E → ℝ) :
    IsStronglyPerturbationResilient P Pr =
      ((∃ ε > 0, ∀ x₀ : E, HasIterOutput (basicIter P x₀) Pr ε) ∧
        (∀ ε > 0, (∀ x : E, HasIterOutput (basicIter P x) Pr ε) →
          ∀ (β : ℕ → ℝ) (ν : ℕ → E), IsAdmissiblePerturbation β ν →
            ∀ (x₀ : E) {ε' : ℝ}, ε < ε' → HasIterOutput (perturbedIter P β ν x₀) Pr ε')) :=
  rfl

@[simp, grind =]
theorem isStronglyPerturbationResilient_iff {P : E → E} {Pr : E → ℝ} :
    IsStronglyPerturbationResilient P Pr ↔
      (∃ ε > 0, ∀ x₀ : E, HasIterOutput (basicIter P x₀) Pr ε) ∧
        (∀ ε > 0, (∀ x : E, HasIterOutput (basicIter P x) Pr ε) →
          ∀ (β : ℕ → ℝ) (ν : ℕ → E), IsAdmissiblePerturbation β ν →
            ∀ (x₀ : E) {ε' : ℝ}, ε < ε' → HasIterOutput (perturbedIter P β ν x₀) Pr ε') :=
  Iff.rfl

/-- **Strict positive-step termination**: under `IsStronglyPerturbationResilient P Pr`, whenever
`basicIter P` has an `ε`-compatible output everywhere (`0 < ε`) and `ε < ε'`, every admissible
perturbed trajectory satisfies the strict post-step stopping criterion
`Pr (perturbedIter P β ν x₀ (k + 1)) < ε'` for some `k : ℕ`. -/
theorem exists_pos_step_lt_of_isStronglyPerturbationResilient {P : E → E} {Pr : E → ℝ}
    (hSPR : IsStronglyPerturbationResilient P Pr) {ε : ℝ} (hε : 0 < ε)
    (hBasic : ∀ x : E, HasIterOutput (basicIter P x) Pr ε) {β : ℕ → ℝ} {ν : ℕ → E}
    (hAdm : IsAdmissiblePerturbation β ν) (x₀ : E) {ε' : ℝ} (hε' : ε < ε') :
    ∃ k : ℕ, Pr (perturbedIter P β ν x₀ (k + 1)) < ε' := by
  have hmid₁ : ε < (ε + ε') / 2 := by linarith
  have hmid₂ : (ε + ε') / 2 < ε' := by linarith
  obtain ⟨k, hk⟩ := hSPR.2 ε hε hBasic (fun i ↦ β (1 + i)) (fun i ↦ ν (1 + i))
    (hAdm.shift 1) (perturbedIter P β ν x₀ 1) hmid₁
  rw [perturbedIter_shift P β ν x₀ 1 k, Nat.add_comm 1 k, isEpsCompatible_iff] at hk
  exact ⟨k, hk.trans_lt hmid₂⟩

end PerturbationResilienceNormed

section PerturbationResilienceFamily

variable {α : Type*} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Problem-family bounded perturbation resilience across all problem instances `T ∈ 𝕋`. -/
def IsFamilyBoundedPerturbationResilient (𝕋 : Set α) (P : α → E → E) (S : α → Set E) : Prop :=
  ∀ T ∈ 𝕋, IsBoundedPerturbationResilient (P T) (S T)

/-- Definitional unfolding of `Papers.arxiv_2410_23401.IsFamilyBoundedPerturbationResilient`. -/
theorem isFamilyBoundedPerturbationResilient_def (𝕋 : Set α) (P : α → E → E)
    (S : α → Set E) :
    IsFamilyBoundedPerturbationResilient 𝕋 P S =
      (∀ T ∈ 𝕋, IsBoundedPerturbationResilient (P T) (S T)) :=
  rfl

@[simp, grind =]
theorem isFamilyBoundedPerturbationResilient_iff {𝕋 : Set α} {P : α → E → E}
    {S : α → Set E} :
    IsFamilyBoundedPerturbationResilient 𝕋 P S ↔
      ∀ T ∈ 𝕋, IsBoundedPerturbationResilient (P T) (S T) :=
  Iff.rfl

/-- Problem-family strong perturbation resilience across all problem instances `T ∈ 𝕋`. -/
def IsFamilyStronglyPerturbationResilient (𝕋 : Set α) (P : α → E → E) (Pr : α → E → ℝ) : Prop :=
  ∀ T ∈ 𝕋, IsStronglyPerturbationResilient (P T) (Pr T)

/-- Definitional unfolding of `Papers.arxiv_2410_23401.IsFamilyStronglyPerturbationResilient`. -/
theorem isFamilyStronglyPerturbationResilient_def (𝕋 : Set α) (P : α → E → E)
    (Pr : α → E → ℝ) :
    IsFamilyStronglyPerturbationResilient 𝕋 P Pr =
      (∀ T ∈ 𝕋, IsStronglyPerturbationResilient (P T) (Pr T)) :=
  rfl

@[simp, grind =]
theorem isFamilyStronglyPerturbationResilient_iff {𝕋 : Set α} {P : α → E → E}
    {Pr : α → E → ℝ} :
    IsFamilyStronglyPerturbationResilient 𝕋 P Pr ↔
      ∀ T ∈ 𝕋, IsStronglyPerturbationResilient (P T) (Pr T) :=
  Iff.rfl

end PerturbationResilienceFamily

/-! ### 4. Herman–Garduño–Davidi–Censor Sufficient Conditions -/

section EquivNormNonexpansive

/-- An operator `P : E → E` is *nonexpansive with respect to an equivalent metric* if `E` admits a
symmetric, triangle-inequality distance `d` bi-Lipschitz equivalent to `‖· - ·‖` under which
`d (P x) (P y) ≤ d x y` for all `x, y : E`. This encompasses both `LipschitzWith 1 P` and
diagonally weighted Euclidean norms. -/
def IsEquivNormNonexpansive {E : Type*} [SeminormedAddCommGroup E] (P : E → E) : Prop :=
  ∃ (d : E → E → ℝ) (c₁ c₂ : ℝ),
    0 < c₁ ∧ 0 < c₂ ∧
    (∀ x, d x x = 0) ∧
    (∀ x y, d x y = d y x) ∧
    (∀ x y z, d x z ≤ d x y + d y z) ∧
    (∀ x y, c₁ * ‖x - y‖ ≤ d x y ∧ d x y ≤ c₂ * ‖x - y‖) ∧
    (∀ x y, d (P x) (P y) ≤ d x y)

/-- Definitional unfolding of `Papers.arxiv_2410_23401.IsEquivNormNonexpansive`. -/
theorem isEquivNormNonexpansive_def {E : Type*} [SeminormedAddCommGroup E] (P : E → E) :
    IsEquivNormNonexpansive P =
      (∃ (d : E → E → ℝ) (c₁ c₂ : ℝ),
        0 < c₁ ∧ 0 < c₂ ∧
        (∀ x, d x x = 0) ∧
        (∀ x y, d x y = d y x) ∧
        (∀ x y z, d x z ≤ d x y + d y z) ∧
        (∀ x y, c₁ * ‖x - y‖ ≤ d x y ∧ d x y ≤ c₂ * ‖x - y‖) ∧
        (∀ x y, d (P x) (P y) ≤ d x y)) :=
  rfl

private lemma norm_sub_triangle {E : Type*} [SeminormedAddCommGroup E] (x y z : E) :
    ‖x - z‖ ≤ ‖x - y‖ + ‖y - z‖ := by
  simpa only [dist_eq_norm] using dist_triangle x y z

/-- Every `1`-Lipschitz (standard-norm nonexpansive) operator satisfies
`Papers.arxiv_2410_23401.IsEquivNormNonexpansive`. -/
theorem LipschitzWith.isEquivNormNonexpansive {E : Type*} [SeminormedAddCommGroup E]
    {P : E → E} (hP : LipschitzWith 1 P) :
    IsEquivNormNonexpansive P := by
  refine ⟨fun x y ↦ ‖x - y‖, 1, 1, zero_lt_one, zero_lt_one,
    fun x ↦ by simp, fun x y ↦ norm_sub_rev x y, fun x y z ↦ norm_sub_triangle x y z,
    fun x y ↦ ⟨by simp, by simp⟩, fun x y ↦ ?_⟩
  simpa [dist_eq_norm] using hP.dist_le_mul x y

/-- Any operator satisfying `Papers.arxiv_2410_23401.IsEquivNormNonexpansive` is Lipschitz (hence
continuous) in the ambient norm. -/
theorem IsEquivNormNonexpansive.continuous {E : Type*} [SeminormedAddCommGroup E] {P : E → E}
    (hP : IsEquivNormNonexpansive P) :
    Continuous P := by
  obtain ⟨d, c₁, c₂, hc₁, hc₂, _, _, _, hequiv, hnonexp⟩ := hP
  have hlip : LipschitzWith (Real.toNNReal (c₂ / c₁)) P := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal (c₂ / c₁) (div_nonneg hc₂.le hc₁.le)]
    have h1 : c₁ * ‖P x - P y‖ ≤ c₂ * ‖x - y‖ :=
      (hequiv (P x) (P y)).1.trans ((hnonexp x y).trans (hequiv x y).2)
    rwa [div_mul_eq_mul_div, le_div_iff₀ hc₁, mul_comm]
  exact hlip.continuous

/-- **Tail drift bound**: if `IsEquivNormNonexpansive P`, there exists `K > 0` such that for any
schedules `β, ν`, initial point `x₀`, and `m ≤ k`, the perturbed iterate at step `k` deviates from
the unperturbed trajectory restarted at `perturbedIter P β ν x₀ m` by at most
`K * ∑ i ∈ Finset.Ico m k, ‖β i • ν i‖`. -/
theorem norm_perturbedIter_sub_basicIter_le_of_isEquivNormNonexpansive
    {E : Type*} [SeminormedAddCommGroup E] [SMul ℝ E] {P : E → E}
    (hP : IsEquivNormNonexpansive P) :
    ∃ K > 0, ∀ (β : ℕ → ℝ) (ν : ℕ → E) (x₀ : E) ⦃m k : ℕ⦄, m ≤ k →
      ‖perturbedIter P β ν x₀ k - basicIter P (perturbedIter P β ν x₀ m) (k - m)‖ ≤
        K * ∑ i ∈ Finset.Ico m k, ‖β i • ν i‖ := by
  obtain ⟨d, c₁, c₂, hc₁, hc₂, hd_self, _, hd_tri, hd_equiv, hd_nonexp⟩ := hP
  refine ⟨c₂ / c₁, div_pos hc₂ hc₁, fun β ν x₀ m k hmk ↦ ?_⟩
  have hd_step : ∀ n : ℕ,
      d (perturbedIter P β ν x₀ (m + n)) (basicIter P (perturbedIter P β ν x₀ m) n) ≤
        c₂ * ∑ i ∈ Finset.Ico m (m + n), ‖β i • ν i‖ := by
    intro n
    induction n with
    | zero => simp [hd_self]
    | succ n ih =>
      set u := perturbedIter P β ν x₀ (m + n)
      set v := basicIter P (perturbedIter P β ν x₀ m) n
      set w := β (m + n) • ν (m + n)
      calc
        d (perturbedIter P β ν x₀ (m + (n + 1)))
            (basicIter P (perturbedIter P β ν x₀ m) (n + 1))
          = d (P (u + w)) (P v) := by rw [← Nat.add_assoc, perturbedIter_succ, basicIter_succ]
        _ ≤ d (u + w) v := hd_nonexp (u + w) v
        _ ≤ d (u + w) u + d u v := hd_tri (u + w) u v
        _ ≤ c₂ * ‖(u + w) - u‖ + c₂ * ∑ i ∈ Finset.Ico m (m + n), ‖β i • ν i‖ :=
            add_le_add (hd_equiv (u + w) u).2 ih
        _ = c₂ * ∑ i ∈ Finset.Ico m (m + (n + 1)), ‖β i • ν i‖ := by
            rw [add_sub_cancel_left, ← Nat.add_assoc,
              Finset.sum_Ico_succ_top (Nat.le_add_right m n), mul_add, add_comm]
  have h1 :
      c₁ * ‖perturbedIter P β ν x₀ (m + (k - m)) -
          basicIter P (perturbedIter P β ν x₀ m) (k - m)‖ ≤
        c₂ * ∑ i ∈ Finset.Ico m (m + (k - m)), ‖β i • ν i‖ :=
    (hd_equiv _ _).1.trans (hd_step (k - m))
  rw [Nat.add_sub_of_le hmk] at h1
  rwa [div_mul_eq_mul_div, le_div_iff₀ hc₁, mul_comm]

end EquivNormNonexpansive

section HGDCTheorems

private lemma exists_tail_sum_Ico_lt {f : ℕ → ℝ} (hf₀ : ∀ i, 0 ≤ f i) (hf : Summable f)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, ∀ k ≥ M, ∑ i ∈ Finset.Ico M k, f i < ε := by
  have hcauchy : CauchySeq (fun n ↦ ∑ i ∈ Finset.range n, f i) :=
    hf.hasSum.tendsto_sum_nat.cauchySeq
  obtain ⟨M, hM⟩ := Metric.cauchySeq_iff.mp hcauchy ε hε
  refine ⟨M, fun k hk ↦ ?_⟩
  have hdist := hM k hk M le_rfl
  have hsub : ∑ i ∈ Finset.Ico M k, f i =
      (∑ i ∈ Finset.range k, f i) - ∑ i ∈ Finset.range M, f i :=
    Finset.sum_Ico_eq_sub _ hk
  have hnonneg : 0 ≤ ∑ i ∈ Finset.Ico M k, f i := Finset.sum_nonneg fun i _ ↦ hf₀ i
  rw [Real.dist_eq, ← hsub, abs_of_nonneg hnonneg] at hdist
  exact hdist

/-- **Fixed-point identification**: if `P` is nonexpansive in an equivalent norm and an admissible
perturbed trajectory `perturbedIter P β ν x₀` converges to `yStar`, then `P yStar = yStar`. -/
theorem isFixedPt_of_tendsto_perturbedIter {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : E → E} (hP : IsEquivNormNonexpansive P) {β : ℕ → ℝ} {ν : ℕ → E}
    (hAdm : IsAdmissiblePerturbation β ν) {x₀ yStar : E}
    (hy : Tendsto (perturbedIter P β ν x₀) atTop (𝓝 yStar)) :
    P yStar = yStar := by
  have hsmul_zero : Tendsto (fun k ↦ β k • ν k) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hAdm.summable_norm_smul.tendsto_atTop_zero
  have harg : Tendsto (fun k ↦ perturbedIter P β ν x₀ k + β k • ν k) atTop (𝓝 yStar) := by
    simpa using hy.add hsmul_zero
  have hP_lim : Tendsto (fun k ↦ perturbedIter P β ν x₀ (k + 1)) atTop (𝓝 (P yStar)) :=
    hP.continuous.continuousAt.tendsto.comp harg
  have hshift_lim : Tendsto (fun k ↦ perturbedIter P β ν x₀ (k + 1)) atTop (𝓝 yStar) :=
    (tendsto_add_atTop_iff_nat 1).mpr hy
  exact tendsto_nhds_unique hP_lim hshift_lim

/-- **Herman–Garduño–Davidi–Censor bounded perturbation resilience**: on a complete real normed
space, every operator `P` nonexpansive in an equivalent norm is bounded perturbation resilient with
respect to any closed solution set `S`. -/
theorem isBoundedPerturbationResilient_of_isEquivNormNonexpansive
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {P : E → E}
    {S : Set E} (hP : IsEquivNormNonexpansive P) (hS : IsClosed S) :
    IsBoundedPerturbationResilient P S := by
  intro hBasic β ν hAdm x₀
  obtain ⟨K, hKpos, hDrift⟩ := norm_perturbedIter_sub_basicIter_le_of_isEquivNormNonexpansive hP
  set y : ℕ → E := perturbedIter P β ν x₀
  have hclose : ∀ ε > 0, ∃ x_M ∈ S, ∃ N : ℕ, ∀ k ≥ N, ‖y k - x_M‖ < ε := by
    intro ε hε
    obtain ⟨M, hM⟩ := exists_tail_sum_Ico_lt (fun i ↦ norm_nonneg _) hAdm.summable_norm_smul
      (div_pos hε (mul_pos two_pos hKpos))
    obtain ⟨x_M, hx_M_mem, hx_M_lim⟩ := hBasic (y M)
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hx_M_lim (ε / 2) (half_pos hε)
    refine ⟨x_M, hx_M_mem, M + N₀, fun k hk ↦ ?_⟩
    have hkM : M ≤ k := (Nat.le_add_right M N₀).trans hk
    have hkN₀ : N₀ ≤ k - M := Nat.le_sub_of_add_le' hk
    have hdr : ‖y k - basicIter P (y M) (k - M)‖ < ε / 2 := by
      calc
        ‖y k - basicIter P (y M) (k - M)‖
          ≤ K * ∑ i ∈ Finset.Ico M k, ‖β i • ν i‖ := hDrift β ν x₀ hkM
        _ < K * (ε / (2 * K)) := mul_lt_mul_of_pos_left (hM k hkM) hKpos
        _ = ε / 2 := by field_simp [hKpos.ne']
    have hbas : ‖basicIter P (y M) (k - M) - x_M‖ < ε / 2 := by
      simpa [dist_eq_norm] using hN₀ (k - M) hkN₀
    calc
      ‖y k - x_M‖ ≤ ‖y k - basicIter P (y M) (k - M)‖ + ‖basicIter P (y M) (k - M) - x_M‖ :=
        norm_sub_triangle (y k) (basicIter P (y M) (k - M)) x_M
      _ < ε / 2 + ε / 2 := add_lt_add hdr hbas
      _ = ε := add_halves ε
  have hcauchy : CauchySeq y := by
    refine Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_
    obtain ⟨x_M, _, N, hN⟩ := hclose (ε / 2) (half_pos hε)
    refine ⟨N, fun p hp q hq ↦ ?_⟩
    rw [dist_eq_norm]
    calc
      ‖y p - y q‖ ≤ ‖y p - x_M‖ + ‖x_M - y q‖ := norm_sub_triangle (y p) x_M (y q)
      _ = ‖y p - x_M‖ + ‖y q - x_M‖ := by rw [norm_sub_rev x_M (y q)]
      _ < ε / 2 + ε / 2 := add_lt_add (hN p hp) (hN q hq)
      _ = ε := add_halves ε
  obtain ⟨yStar, hyStar⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨yStar, ?_, hyStar⟩
  rw [← hS.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨x_M, hx_M_mem, N, hN⟩ := hclose (ε / 2) (half_pos hε)
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hyStar (ε / 2) (half_pos hε)
  let k := max N N₁
  refine ⟨x_M, hx_M_mem, ?_⟩
  rw [dist_eq_norm]
  calc
    ‖yStar - x_M‖ ≤ ‖yStar - y k‖ + ‖y k - x_M‖ := norm_sub_triangle yStar (y k) x_M
    _ = ‖y k - yStar‖ + ‖y k - x_M‖ := by rw [norm_sub_rev yStar (y k)]
    _ < ε / 2 + ε / 2 := add_lt_add
        (by simpa [dist_eq_norm] using hN₁ k (le_max_right N N₁)) (hN k (le_max_left N N₁))
    _ = ε := add_halves ε

/-- Corollary of `isBoundedPerturbationResilient_of_isEquivNormNonexpansive` for `1`-Lipschitz
operators on complete real normed spaces. -/
theorem isBoundedPerturbationResilient_of_lipschitzWith_one
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {P : E → E}
    {S : Set E} (hP : LipschitzWith 1 P) (hS : IsClosed S) :
    IsBoundedPerturbationResilient P S :=
  isBoundedPerturbationResilient_of_isEquivNormNonexpansive
    (LipschitzWith.isEquivNormNonexpansive hP) hS

/-- An operator `P : E → E` is *boundedly convergent* relative to proximity function `Pr : E → ℝ`
if `basicIter P x₀` converges from every starting point `x₀ : E` and there exists a uniform bound
`B ≥ 0` on `Pr xStar` across all basic-iteration limits `xStar`. -/
def IsBoundedlyConvergent {E : Type*} [TopologicalSpace E] (P : E → E) (Pr : E → ℝ) : Prop :=
  (∀ x₀ : E, ∃ xStar : E, Tendsto (basicIter P x₀) atTop (𝓝 xStar)) ∧
    ∃ B ≥ 0, ∀ x₀ xStar : E, Tendsto (basicIter P x₀) atTop (𝓝 xStar) → Pr xStar ≤ B

/-- Definitional unfolding of `Papers.arxiv_2410_23401.IsBoundedlyConvergent`. -/
theorem isBoundedlyConvergent_def {E : Type*} [TopologicalSpace E] (P : E → E) (Pr : E → ℝ) :
    IsBoundedlyConvergent P Pr =
      ((∀ x₀ : E, ∃ xStar : E, Tendsto (basicIter P x₀) atTop (𝓝 xStar)) ∧
        ∃ B ≥ 0, ∀ x₀ xStar : E, Tendsto (basicIter P x₀) atTop (𝓝 xStar) → Pr xStar ≤ B) :=
  rfl

@[simp, grind =]
theorem isBoundedlyConvergent_iff {E : Type*} [TopologicalSpace E] {P : E → E} {Pr : E → ℝ} :
    IsBoundedlyConvergent P Pr ↔
      (∀ x₀ : E, ∃ xStar : E, Tendsto (basicIter P x₀) atTop (𝓝 xStar)) ∧
        ∃ B ≥ 0, ∀ x₀ xStar : E, Tendsto (basicIter P x₀) atTop (𝓝 xStar) → Pr xStar ≤ B :=
  Iff.rfl

/-- **Herman–Garduño–Davidi–Censor strong perturbation resilience**: if `P` is nonexpansive in an
equivalent norm, boundedly convergent relative to `Pr`, and `Pr` is uniformly continuous, then `P`
is strongly perturbation resilient with respect to `Pr`. -/
theorem isStronglyPerturbationResilient_of_isEquivNormNonexpansive
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P : E → E} {Pr : E → ℝ}
    (hP : IsEquivNormNonexpansive P) (hBC : IsBoundedlyConvergent P Pr)
    (hUC : UniformContinuous Pr) :
    IsStronglyPerturbationResilient P Pr := by
  refine ⟨?_, ?_⟩
  · obtain ⟨hConv, B, hB₀, hBound⟩ := hBC
    refine ⟨B + 1, by linarith, fun x₀ ↦ ?_⟩
    obtain ⟨xStar, hxStar⟩ := hConv x₀
    have hPrLim : Tendsto (fun k ↦ Pr (basicIter P x₀ k)) atTop (𝓝 (Pr xStar)) :=
      hUC.continuous.continuousAt.tendsto.comp hxStar
    have hlt : Pr xStar < B + 1 := by linarith [hBound x₀ xStar hxStar]
    obtain ⟨k, hk⟩ := (hPrLim.eventually (Iio_mem_nhds hlt)).exists
    exact ⟨k, le_of_lt hk⟩
  · intro ε _ hOut β ν hAdm x₀ ε' hε'
    obtain ⟨δ, hδpos, hδ⟩ := Metric.uniformContinuous_iff.mp hUC (ε' - ε) (sub_pos.mpr hε')
    obtain ⟨K, hKpos, hDrift⟩ := norm_perturbedIter_sub_basicIter_le_of_isEquivNormNonexpansive hP
    obtain ⟨M, hM⟩ := exists_tail_sum_Ico_lt (fun i ↦ norm_nonneg _) hAdm.summable_norm_smul
      (div_pos hδpos hKpos)
    obtain ⟨n, hn⟩ := hOut (perturbedIter P β ν x₀ M)
    refine ⟨M + n, ?_⟩
    have hdist :
        dist (perturbedIter P β ν x₀ (M + n)) (basicIter P (perturbedIter P β ν x₀ M) n) < δ := by
      rw [dist_eq_norm]
      have hdrift_step := hDrift β ν x₀ (Nat.le_add_right M n)
      rw [Nat.add_sub_cancel_left] at hdrift_step
      calc
        ‖perturbedIter P β ν x₀ (M + n) - basicIter P (perturbedIter P β ν x₀ M) n‖
          ≤ K * ∑ i ∈ Finset.Ico M (M + n), ‖β i • ν i‖ := hdrift_step
        _ < K * (δ / K) := mul_lt_mul_of_pos_left (hM (M + n) (Nat.le_add_right M n)) hKpos
        _ = δ := mul_div_cancel₀ δ hKpos.ne'
    have hPr_diff := hδ hdist
    rw [Real.dist_eq] at hPr_diff
    rw [isEpsCompatible_iff] at hn ⊢
    linarith [(abs_lt.mp hPr_diff).2]

/-- Corollary of `isStronglyPerturbationResilient_of_isEquivNormNonexpansive` for `1`-Lipschitz
operators. -/
theorem isStronglyPerturbationResilient_of_lipschitzWith_one
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P : E → E} {Pr : E → ℝ}
    (hP : LipschitzWith 1 P) (hBC : IsBoundedlyConvergent P Pr) (hUC : UniformContinuous Pr) :
    IsStronglyPerturbationResilient P Pr :=
  isStronglyPerturbationResilient_of_isEquivNormNonexpansive
    (LipschitzWith.isEquivNormNonexpansive hP) hBC hUC

end HGDCTheorems

/-! ### 5. Conventional and Adaptive Superiorization Algorithms -/

section ConventionalNormed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Normalized negative direction `-(‖g‖⁻¹ • g)` (evaluating cleanly to `0` at `g = 0`). -/
noncomputable def negUnitDir (g : E) : E :=
  -(‖g‖⁻¹ • g)

/-- Definitional unfolding of `Papers.arxiv_2410_23401.negUnitDir`. -/
theorem negUnitDir_def (g : E) : negUnitDir g = -(‖g‖⁻¹ • g) :=
  rfl

@[simp]
theorem negUnitDir_zero : negUnitDir (0 : E) = 0 := by
  simp [negUnitDir_def]

/-- For every nonzero vector `g`, `negUnitDir g` has unit norm. -/
theorem norm_negUnitDir_eq_one {g : E} (hg : g ≠ 0) : ‖negUnitDir g‖ = 1 := by
  have hnorm : ‖g‖ ≠ 0 := norm_ne_zero_iff.mpr hg
  rw [negUnitDir_def, norm_neg, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (norm_nonneg g)), inv_mul_cancel₀ hnorm]

/-- `negUnitDir g` always has norm at most `1`. -/
theorem norm_negUnitDir_le_one (g : E) : ‖negUnitDir g‖ ≤ 1 := by
  by_cases hg : g = 0
  · simp [hg]
  · exact (norm_negUnitDir_eq_one hg).le

/-- **Subsequent inner-step finite termination**: if an intermediate inner iterate `y` already
satisfies `ϕ y < ϕ x` and `ϕ` is continuous at `y`, then for any direction `ν` with `‖ν‖ ≤ 1`,
`0 < α`, `γ ∈ (0, 1)`, and `l₀ : ℕ`, geometric backtracking terminates strictly below `ϕ x` at
some exponent `l > l₀`. -/
theorem exists_geom_descent_of_lt_of_continuousAt {ϕ : E → ℝ} {x y : E} (hyx : ϕ y < ϕ x)
    (hCont : ContinuousAt ϕ y) {α γ : ℝ} (hα : 0 < α) (hγ : γ ∈ Set.Ioo 0 1)
    (ν : E) (hν : ‖ν‖ ≤ 1) (l₀ : ℕ) :
    ∃ l > l₀, ϕ (y + (α * γ ^ l) • ν) < ϕ x := by
  obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousAt_iff.mp hCont (ϕ x - ϕ y) (sub_pos.mpr hyx)
  have hlim : Tendsto (fun l : ℕ ↦ α * γ ^ l) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hγ.1.le hγ.2).const_mul α
  obtain ⟨L₁, hL₁⟩ := (hlim.eventually (Iio_mem_nhds hδpos)).exists_forall_of_atTop
  let l := max (l₀ + 1) L₁
  refine ⟨l, (Nat.lt_succ_self l₀).trans_le (le_max_left _ _), ?_⟩
  have hstep_pos : 0 ≤ α * γ ^ l := mul_nonneg hα.le (pow_nonneg hγ.1.le l)
  have hdist : dist (y + (α * γ ^ l) • ν) y < δ := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hstep_pos]
    exact (mul_le_of_le_one_right hstep_pos hν).trans_lt (hL₁ l (le_max_right _ _))
  have hval := hδ hdist
  rw [Real.dist_eq] at hval
  linarith [(abs_lt.mp hval).2]

/-- Aggregated outer-step displacement `w^k = ∑ n : Fin N, (α * γ ^ ℓ k n) • ν k n` combining `N`
inner geometric-step perturbations into a single outer-step perturbation. -/
def aggregatedPerturbation (α γ : ℝ) (N : ℕ) (ℓ : ℕ → Fin N → ℕ) (ν : ℕ → Fin N → E)
    (k : ℕ) : E :=
  ∑ n : Fin N, (α * γ ^ ℓ k n) • ν k n

/-- Function-level unfolding of `Papers.arxiv_2410_23401.aggregatedPerturbation`. -/
theorem aggregatedPerturbation_def (α γ : ℝ) (N : ℕ) (ℓ : ℕ → Fin N → ℕ) (ν : ℕ → Fin N → E) :
    aggregatedPerturbation α γ N ℓ ν = fun k ↦ ∑ n : Fin N, (α * γ ^ ℓ k n) • ν k n :=
  rfl

@[simp, grind =]
theorem aggregatedPerturbation_apply (α γ : ℝ) (N : ℕ) (ℓ : ℕ → Fin N → ℕ)
    (ν : ℕ → Fin N → E) (k : ℕ) :
    aggregatedPerturbation α γ N ℓ ν k = ∑ n : Fin N, (α * γ ^ ℓ k n) • ν k n :=
  rfl

/-- Polar decomposition identity `‖w‖ • (‖w‖⁻¹ • w) = w` for any vector `w : E`. -/
theorem norm_smul_inv_norm_smul_eq (w : E) : ‖w‖ • (‖w‖⁻¹ • w) = w := by
  by_cases hw : w = 0
  · simp [hw]
  · rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hw), one_smul]

private lemma sum_norm_aggregatedPerturbation_le {α γ : ℝ} (hα : 0 < α) (hγ : γ ∈ Set.Ioo 0 1)
    {N : ℕ} {ℓ : ℕ → Fin N → ℕ} (hℓ : Function.Injective (fun p : ℕ × Fin N ↦ ℓ p.1 p.2))
    {ν : ℕ → Fin N → E} (hν : ∀ k n, ‖ν k n‖ ≤ 1) (s : Finset ℕ) :
    ∑ k ∈ s, ‖aggregatedPerturbation α γ N ℓ ν k‖ ≤ α / (1 - γ) := by
  have hg_sum : Summable (fun m : ℕ ↦ α * γ ^ m) :=
    (summable_geometric_of_lt_one hγ.1.le hγ.2).mul_left α
  have hg_tsum : ∑' m : ℕ, α * γ ^ m = α / (1 - γ) := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one hγ.1.le hγ.2, div_eq_mul_inv]
  calc
    ∑ k ∈ s, ‖aggregatedPerturbation α γ N ℓ ν k‖
      ≤ ∑ k ∈ s, ∑ n : Fin N, (α * γ ^ ℓ k n) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          calc
            ‖∑ n : Fin N, (α * γ ^ ℓ k n) • ν k n‖
              ≤ ∑ n : Fin N, ‖(α * γ ^ ℓ k n) • ν k n‖ := norm_sum_le _ _
            _ ≤ ∑ n : Fin N, (α * γ ^ ℓ k n) := by
                  refine Finset.sum_le_sum fun n _ ↦ ?_
                  have hpos : 0 ≤ α * γ ^ ℓ k n := mul_nonneg hα.le (pow_nonneg hγ.1.le _)
                  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hpos]
                  exact mul_le_of_le_one_right hpos (hν k n)
    _ = ∑ p ∈ s ×ˢ (Finset.univ : Finset (Fin N)), α * γ ^ ℓ p.1 p.2 :=
          (Finset.sum_product s Finset.univ (fun p ↦ α * γ ^ ℓ p.1 p.2)).symm
    _ = ∑ m ∈ (s ×ˢ (Finset.univ : Finset (Fin N))).image (fun p ↦ ℓ p.1 p.2), α * γ ^ m := by
          rw [Finset.sum_image (fun _ _ _ _ h ↦ hℓ h)]
    _ ≤ ∑' m : ℕ, α * γ ^ m :=
          hg_sum.sum_le_tsum _ (fun m _ ↦ mul_nonneg hα.le (pow_nonneg hγ.1.le m))
    _ = α / (1 - γ) := hg_tsum

/-- **Aggregated perturbation summability**: for any `0 < α`, `γ ∈ (0, 1)`, direction family
`‖ν k n‖ ≤ 1`, and strictly increasing/injective exponent schedule `ℓ`, the norms of the
aggregated inner-loop displacements `aggregatedPerturbation α γ N ℓ ν` are summable. -/
theorem summable_norm_aggregatedPerturbation {α γ : ℝ} (hα : 0 < α) (hγ : γ ∈ Set.Ioo 0 1)
    {N : ℕ} {ℓ : ℕ → Fin N → ℕ} (hℓ : Function.Injective (fun p : ℕ × Fin N ↦ ℓ p.1 p.2))
    {ν : ℕ → Fin N → E} (hν : ∀ k n, ‖ν k n‖ ≤ 1) :
    Summable (fun k ↦ ‖aggregatedPerturbation α γ N ℓ ν k‖) :=
  summable_of_sum_le (fun _ ↦ norm_nonneg _)
    (sum_norm_aggregatedPerturbation_le hα hγ hℓ hν)

/-- Quantitative geometric bound `∑' k, ‖aggregatedPerturbation α γ N ℓ ν k‖ ≤ α / (1 - γ)`. -/
theorem tsum_norm_aggregatedPerturbation_le {α γ : ℝ} (hα : 0 < α) (hγ : γ ∈ Set.Ioo 0 1)
    {N : ℕ} {ℓ : ℕ → Fin N → ℕ} (hℓ : Function.Injective (fun p : ℕ × Fin N ↦ ℓ p.1 p.2))
    {ν : ℕ → Fin N → E} (hν : ∀ k n, ‖ν k n‖ ≤ 1) :
    ∑' k, ‖aggregatedPerturbation α γ N ℓ ν k‖ ≤ α / (1 - γ) :=
  Real.tsum_le_of_sum_le (fun _ ↦ norm_nonneg _)
    (sum_norm_aggregatedPerturbation_le hα hγ hℓ hν)

/-- **Aggregated perturbation admissibility**: normalizing
`w k = aggregatedPerturbation α γ N ℓ ν k` into step sizes `‖w k‖` and unit/zero directions
`‖w k‖⁻¹ • w k` yields an admissible perturbation whose product recovers `w k` at every outer
step `k`. -/
theorem isAdmissiblePerturbation_aggregatedPerturbation {α γ : ℝ} (hα : 0 < α)
    (hγ : γ ∈ Set.Ioo 0 1) {N : ℕ} {ℓ : ℕ → Fin N → ℕ}
    (hℓ : Function.Injective (fun p : ℕ × Fin N ↦ ℓ p.1 p.2)) {ν : ℕ → Fin N → E}
    (hν : ∀ k n, ‖ν k n‖ ≤ 1) :
    let w := aggregatedPerturbation α γ N ℓ ν
    IsAdmissiblePerturbation (fun k ↦ ‖w k‖) (fun k ↦ ‖w k‖⁻¹ • w k) ∧
      ∀ k, ‖w k‖ • (‖w k‖⁻¹ • w k) = w k := by
  intro w
  refine ⟨isAdmissiblePerturbation_of_norm_le (fun k ↦ norm_nonneg (w k))
    (summable_norm_aggregatedPerturbation hα hγ hℓ hν) (M := 1) fun k ↦ ?_,
    fun k ↦ norm_smul_inv_norm_smul_eq (w k)⟩
  have hneg : ‖negUnitDir (w k)‖ ≤ 1 := norm_negUnitDir_le_one (w k)
  rwa [negUnitDir_def, norm_neg] at hneg

end ConventionalNormed

section ConventionalHilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Initial inner-step finite termination**: if `ϕ` has nonzero gradient `g` at `x`, `0 < α`,
and `γ ∈ (0, 1)`, then for every `l₀ : ℕ` there exists `l > l₀` with strict descent
`ϕ (x + (α * γ ^ l) • negUnitDir g) < ϕ x`. -/
theorem exists_geom_descent_of_hasGradientAt {ϕ : E → ℝ} {g x : E}
    (hgrad : HasGradientAt ϕ g x) (hg : g ≠ 0) {α γ : ℝ} (hα : 0 < α)
    (hγ : γ ∈ Set.Ioo 0 1) (l₀ : ℕ) :
    ∃ l > l₀, ϕ (x + (α * γ ^ l) • negUnitDir g) < ϕ x := by
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • negUnitDir g) (negUnitDir g) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (negUnitDir g)).const_add x
  have hcomp : HasDerivAt (fun t : ℝ ↦ ϕ (x + t • negUnitDir g)) (-‖g‖) 0 := by
    have hfderiv : HasFDerivAt ϕ (innerSL ℝ g) (x + (0 : ℝ) • negUnitDir g) := by
      simpa using hasGradientAt_iff_hasFDerivAt_innerSL.mp hgrad
    have h1 := hfderiv.comp_hasDerivAt 0 hline
    have hinner : (innerSL ℝ g) (negUnitDir g) = -‖g‖ := by
      rw [innerSL_apply_apply, negUnitDir_def, inner_neg_right, inner_smul_right,
        real_inner_self_eq_norm_sq, sq, ← mul_assoc,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hg), one_mul]
    rwa [hinner] at h1
  have hneg : -‖g‖ < 0 := neg_lt_zero.mpr (norm_pos_iff.mpr hg)
  have hslope := hcomp.tendsto_slope_zero.eventually (Iio_mem_nhds hneg)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hslope
  obtain ⟨δ, hδpos, hδ⟩ := hslope
  have hlim : Tendsto (fun l : ℕ ↦ α * γ ^ l) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hγ.1.le hγ.2).const_mul α
  obtain ⟨L₁, hL₁⟩ := (hlim.eventually (Iio_mem_nhds hδpos)).exists_forall_of_atTop
  let l := max (l₀ + 1) L₁
  refine ⟨l, (Nat.lt_succ_self l₀).trans_le (le_max_left _ _), ?_⟩
  set t := α * γ ^ l
  have ht_pos : 0 < t := mul_pos hα (pow_pos hγ.1 l)
  have ht_lt : dist t 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
    exact hL₁ l (le_max_right _ _)
  have hquot : t⁻¹ * (ϕ (x + t • negUnitDir g) - ϕ x) < 0 := by
    simpa [zero_add, zero_smul, add_zero, smul_eq_mul] using
      hδ ht_lt (Set.mem_compl_singleton_iff.mpr ht_pos.ne')
  have hmul := mul_lt_mul_of_pos_left hquot ht_pos
  rw [← mul_assoc, mul_inv_cancel₀ ht_pos.ne', one_mul, mul_zero] at hmul
  exact sub_neg.mp hmul

end ConventionalHilbert

section AdaptiveSuperiorization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Adaptive superiorization perturbation step: leaves `x` unchanged when `ϕ x < αLevel`, and
otherwise takes the subgradient/gradient level-projection step
`x + ((ϕ x - αLevel) / ‖grad x‖) • negUnitDir (grad x)`. -/
noncomputable def adaptiveSupStep (ϕ : E → ℝ) (grad : E → E) (αLevel : ℝ) (x : E) : E :=
  if ϕ x < αLevel then x else x + ((ϕ x - αLevel) / ‖grad x‖) • negUnitDir (grad x)

/-- Definitional unfolding of `Papers.arxiv_2410_23401.adaptiveSupStep`. -/
theorem adaptiveSupStep_def (ϕ : E → ℝ) (grad : E → E) (αLevel : ℝ) (x : E) :
    adaptiveSupStep ϕ grad αLevel x =
      if ϕ x < αLevel then x else x + ((ϕ x - αLevel) / ‖grad x‖) • negUnitDir (grad x) :=
  rfl

/-- Below the target level `αLevel`, `adaptiveSupStep` acts as the identity. -/
theorem adaptiveSupStep_of_lt (ϕ : E → ℝ) (grad : E → E) {αLevel : ℝ} {x : E}
    (h : ϕ x < αLevel) :
    adaptiveSupStep ϕ grad αLevel x = x := by
  rw [adaptiveSupStep_def]
  simp [h]

/-- At or above the target level `αLevel`, `adaptiveSupStep` moves along `negUnitDir (grad x)`. -/
theorem adaptiveSupStep_of_ge (ϕ : E → ℝ) (grad : E → E) {αLevel : ℝ} {x : E}
    (h : αLevel ≤ ϕ x) :
    adaptiveSupStep ϕ grad αLevel x = x + ((ϕ x - αLevel) / ‖grad x‖) • negUnitDir (grad x) := by
  rw [adaptiveSupStep_def]
  simp [not_lt.mpr h]

/-- At a stationary point `grad x = 0`, `adaptiveSupStep` leaves `x` fixed. -/
theorem adaptiveSupStep_of_grad_eq_zero (ϕ : E → ℝ) (grad : E → E) (αLevel : ℝ) {x : E}
    (hg : grad x = 0) :
    adaptiveSupStep ϕ grad αLevel x = x := by
  rw [adaptiveSupStep_def, hg, negUnitDir_zero, smul_zero, add_zero, ite_self]

end AdaptiveSuperiorization

section DesirabilityAndLevelUpdate

/-- Desirability number `ζ_k = (Pr z - Pr x) / Pr x` measuring the relative proximity change caused
by the superiorization step `z` from `x`. -/
noncomputable def desirabilityNumber {E : Type*} (Pr : E → ℝ) (x z : E) : ℝ :=
  (Pr z - Pr x) / Pr x

/-- Definitional unfolding of `Papers.arxiv_2410_23401.desirabilityNumber`. -/
theorem desirabilityNumber_def {E : Type*} (Pr : E → ℝ) (x z : E) :
    desirabilityNumber Pr x z = (Pr z - Pr x) / Pr x :=
  rfl

@[simp]
theorem desirabilityNumber_self {E : Type*} (Pr : E → ℝ) (x : E) :
    desirabilityNumber Pr x x = 0 := by
  simp [desirabilityNumber_def]

/-- When `0 < Pr x`, `0 < desirabilityNumber Pr x z` holds iff `Pr` strictly increased
(`Pr x < Pr z`). -/
theorem desirabilityNumber_pos_iff {E : Type*} {Pr : E → ℝ} {x z : E} (hx : 0 < Pr x) :
    0 < desirabilityNumber Pr x z ↔ Pr x < Pr z := by
  rw [desirabilityNumber_def, div_pos_iff_of_pos_right hx, sub_pos]

/-- When `0 < Pr x`, `desirabilityNumber Pr x z < 0` holds iff `Pr` strictly decreased
(`Pr z < Pr x`). -/
theorem desirabilityNumber_neg_iff {E : Type*} {Pr : E → ℝ} {x z : E} (hx : 0 < Pr x) :
    desirabilityNumber Pr x z < 0 ↔ Pr z < Pr x := by
  rw [desirabilityNumber_def, div_lt_iff₀ hx, zero_mul, sub_neg]

/-- Noisy-data adaptive level update `α_{k+1} = α_k + max ϵ (-ζ_k * α_k)`. -/
noncomputable def adaptiveLevelNextNoisy (αLevel ζ ϵ : ℝ) : ℝ :=
  αLevel + max ϵ (-ζ * αLevel)

/-- Definitional unfolding of `Papers.arxiv_2410_23401.adaptiveLevelNextNoisy`. -/
theorem adaptiveLevelNextNoisy_def (αLevel ζ ϵ : ℝ) :
    adaptiveLevelNextNoisy αLevel ζ ϵ = αLevel + max ϵ (-ζ * αLevel) :=
  rfl

/-- Noiseless-data adaptive level update `α_{k+1} = α_k + max ϵ (ζ_k * α_k)`. -/
noncomputable def adaptiveLevelNextNoiseless (αLevel ζ ϵ : ℝ) : ℝ :=
  αLevel + max ϵ (ζ * αLevel)

/-- Definitional unfolding of `Papers.arxiv_2410_23401.adaptiveLevelNextNoiseless`. -/
theorem adaptiveLevelNextNoiseless_def (αLevel ζ ϵ : ℝ) :
    adaptiveLevelNextNoiseless αLevel ζ ϵ = αLevel + max ϵ (ζ * αLevel) :=
  rfl

/-- The noisy adaptive level rule increments `αLevel` by at least `ϵ`. -/
theorem add_le_adaptiveLevelNextNoisy (αLevel ζ ϵ : ℝ) :
    αLevel + ϵ ≤ adaptiveLevelNextNoisy αLevel ζ ϵ :=
  add_le_add_right (le_max_left ϵ (-ζ * αLevel)) αLevel

/-- The noiseless adaptive level rule increments `αLevel` by at least `ϵ`. -/
theorem add_le_adaptiveLevelNextNoiseless (αLevel ζ ϵ : ℝ) :
    αLevel + ϵ ≤ adaptiveLevelNextNoiseless αLevel ζ ϵ :=
  add_le_add_right (le_max_left ϵ (ζ * αLevel)) αLevel

/-- When `0 ≤ ζ`, `0 ≤ αLevel`, and `0 ≤ ϵ`, the noisy level update advances at the minimal
rate `αLevel + ϵ`. -/
theorem adaptiveLevelNextNoisy_eq_add_of_nonneg {αLevel ζ ϵ : ℝ} (hα : 0 ≤ αLevel)
    (hζ : 0 ≤ ζ) (hϵ : 0 ≤ ϵ) :
    adaptiveLevelNextNoisy αLevel ζ ϵ = αLevel + ϵ := by
  rw [adaptiveLevelNextNoisy_def, max_eq_left]
  linarith [mul_nonneg hζ hα]

end DesirabilityAndLevelUpdate

section AdaptiveHilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Cegielski gradient level-projector cutter inequality**: for any convex function `ϕ : E → ℝ`
with gradient `grad` everywhere and any sublevel point `u` (`ϕ u ≤ αLevel`), the adaptive
superiorization step `adaptiveSupStep ϕ grad αLevel x` satisfies
`‖adaptiveSupStep ϕ grad αLevel x - u‖ ^ 2 ≤ ‖x - u‖ ^ 2 - (ϕ x - αLevel) ^ 2 / ‖grad x‖ ^ 2`
whenever `αLevel ≤ ϕ x` (with `(ϕ x - αLevel) ^ 2 / ‖grad x‖ ^ 2 = 0` when `grad x = 0`), and
leaves `x` unchanged when `ϕ x < αLevel`. -/
theorem norm_adaptiveSupStep_sub_sq_le {ϕ : E → ℝ} {grad : E → E}
    (hconv : ConvexOn ℝ Set.univ ϕ) (hgrad : ∀ y, HasGradientAt ϕ (grad y) y)
    {αLevel : ℝ} (x : E) {u : E} (hu : ϕ u ≤ αLevel) :
    ‖adaptiveSupStep ϕ grad αLevel x - u‖ ^ 2 ≤
      ‖x - u‖ ^ 2 - if ϕ x < αLevel then 0 else (ϕ x - αLevel) ^ 2 / ‖grad x‖ ^ 2 := by
  split_ifs with hlt
  · rw [adaptiveSupStep_of_lt ϕ grad hlt, sub_zero]
  · have hge : αLevel ≤ ϕ x := not_lt.mp hlt
    by_cases hg0 : grad x = 0
    · rw [adaptiveSupStep_of_ge ϕ grad hge, hg0, negUnitDir_zero, smul_zero, add_zero, norm_zero,
        zero_pow (by norm_num : 2 ≠ 0), div_zero, sub_zero]
    · set g := grad x
      have hgnorm : ‖g‖ ≠ 0 := norm_ne_zero_iff.mpr hg0
      have hgnorm_sq_pos : 0 < ‖g‖ ^ 2 := sq_pos_of_ne_zero hgnorm
      set t : ℝ := (ϕ x - αLevel) / ‖g‖ ^ 2
      have ht_nonneg : 0 ≤ t := div_nonneg (sub_nonneg.mpr hge) hgnorm_sq_pos.le
      have hstep_eq : adaptiveSupStep ϕ grad αLevel x - u = (x - u) - t • g := by
        rw [adaptiveSupStep_of_ge ϕ grad hge, negUnitDir_def, smul_neg, ← sub_eq_add_neg,
          smul_smul]
        have hscalar : (ϕ x - αLevel) / ‖g‖ * ‖g‖⁻¹ = t := by
          dsimp [t]; field_simp [hgnorm]
        rw [hscalar, sub_right_comm]
      have htan : ϕ x + ⟪g, u - x⟫_ℝ ≤ ϕ u :=
        (convexOn_iff_tangent_le_of_hasGradientAt convex_univ (fun y _ ↦ hgrad y)).mp hconv
          x (Set.mem_univ x) u (Set.mem_univ u)
      have hinner : ⟪x - u, g⟫_ℝ ≥ ϕ x - αLevel := by
        have hrev : ⟪g, u - x⟫_ℝ = -⟪x - u, g⟫_ℝ := by
          rw [real_inner_comm, ← inner_neg_left, neg_sub]
        linarith
      calc
        ‖adaptiveSupStep ϕ grad αLevel x - u‖ ^ 2
          = ‖(x - u) - t • g‖ ^ 2 := by rw [hstep_eq]
        _ = ‖x - u‖ ^ 2 - 2 * ⟪x - u, t • g⟫_ℝ + ‖t • g‖ ^ 2 := norm_sub_sq_real (x - u) (t • g)
        _ = ‖x - u‖ ^ 2 - 2 * t * ⟪x - u, g⟫_ℝ + t ^ 2 * ‖g‖ ^ 2 := by
              rw [inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht_nonneg, mul_pow]
              ring
        _ ≤ ‖x - u‖ ^ 2 - 2 * t * (ϕ x - αLevel) + t ^ 2 * ‖g‖ ^ 2 := by
              nlinarith [mul_le_mul_of_nonneg_left hinner (mul_nonneg zero_le_two ht_nonneg)]
        _ = ‖x - u‖ ^ 2 - (ϕ x - αLevel) ^ 2 / ‖g‖ ^ 2 := by
              dsimp [t]
              field_simp [hgnorm]
              ring

/-- Fejér nonexpansiveness of `adaptiveSupStep` toward every `αLevel`-sublevel point `u`. -/
theorem norm_adaptiveSupStep_sub_le {ϕ : E → ℝ} {grad : E → E}
    (hconv : ConvexOn ℝ Set.univ ϕ) (hgrad : ∀ y, HasGradientAt ϕ (grad y) y)
    {αLevel : ℝ} (x : E) {u : E} (hu : ϕ u ≤ αLevel) :
    ‖adaptiveSupStep ϕ grad αLevel x - u‖ ≤ ‖x - u‖ := by
  have hsub_nonneg :
      0 ≤ if ϕ x < αLevel then (0 : ℝ) else (ϕ x - αLevel) ^ 2 / ‖grad x‖ ^ 2 := by
    split_ifs
    · exact le_rfl
    · exact div_nonneg (sq_nonneg _) (sq_nonneg _)
  have hsq : ‖adaptiveSupStep ϕ grad αLevel x - u‖ ^ 2 ≤ ‖x - u‖ ^ 2 :=
    (norm_adaptiveSupStep_sub_sq_le hconv hgrad x hu).trans (sub_le_self _ hsub_nonneg)
  nlinarith [norm_nonneg (adaptiveSupStep ϕ grad αLevel x - u), norm_nonneg (x - u)]

end AdaptiveHilbert

/-! ### 6. Intended-Domain Benchmarks and Hypothesis Sharpness -/

section Benchmarks

/-- Concrete non-degenerate benchmark on `EuclideanSpace ℝ (Fin 2)`: the contraction
`P x = (1 / 2) • x` with residual proximity `Pr x = ‖x‖` is `1`-Lipschitz, boundedly convergent,
bounded perturbation resilient relative to `{0}`, and strongly perturbation resilient. -/
theorem exists_perturbationResilient_contraction_fin2 :
    let P : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ (1 / 2 : ℝ) • x
    let Pr : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖x‖
    (∃ x₀ : EuclideanSpace ℝ (Fin 2), x₀ ≠ 0 ∧ P x₀ ≠ x₀) ∧
      LipschitzWith 1 P ∧
      IsBoundedlyConvergent P Pr ∧
      IsBoundedPerturbationResilient P {0} ∧
      IsStronglyPerturbationResilient P Pr := by
  intro P Pr
  have hlip : LipschitzWith 1 P := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul, ← smul_sub, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    linarith [norm_nonneg (x - y)]
  have hiter : ∀ x₀ : EuclideanSpace ℝ (Fin 2),
      basicIter P x₀ = fun k ↦ ((1 / 2 : ℝ) ^ k) • x₀ := by
    intro x₀
    funext k
    induction k with
    | zero => simp [P]
    | succ k ih =>
      rw [basicIter_succ, ih]
      dsimp [P]
      rw [smul_smul, pow_succ']
  have hconv : ∀ x₀ : EuclideanSpace ℝ (Fin 2), Tendsto (basicIter P x₀) atTop (𝓝 0) := by
    intro x₀
    have hpow : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hsmul := hpow.smul_const x₀
    rw [zero_smul] at hsmul
    rwa [hiter x₀]
  have hBC : IsBoundedlyConvergent P Pr := by
    refine ⟨fun x₀ ↦ ⟨0, hconv x₀⟩, 0, le_rfl, fun x₀ xStar hx ↦ ?_⟩
    have heq : xStar = 0 := tendsto_nhds_unique hx (hconv x₀)
    simp [Pr, heq]
  have hUC : UniformContinuous Pr := lipschitzWith_one_norm.uniformContinuous
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have he₀_norm : ‖e₀‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 0
  have he₀_ne : e₀ ≠ 0 := norm_ne_zero_iff.mp (by rw [he₀_norm]; exact one_ne_zero)
  have hPe₀_ne : P e₀ ≠ e₀ := by
    intro h
    have hn : ‖P e₀‖ = ‖e₀‖ := congrArg norm h
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), he₀_norm] at hn
    norm_num at hn
  exact ⟨⟨e₀, he₀_ne, hPe₀_ne⟩, hlip, hBC,
    isBoundedPerturbationResilient_of_lipschitzWith_one hlip isClosed_singleton,
    isStronglyPerturbationResilient_of_lipschitzWith_one hlip hBC hUC⟩

/-- **Sharpness of `IsBoundedlyConvergent`**: on `EuclideanSpace ℝ (Fin 1)`, the identity operator
`id` is `1`-Lipschitz and converges pointwise everywhere, and `x ↦ ‖x‖` is uniformly continuous,
yet `id` is not boundedly convergent with respect to `‖·‖`. -/
theorem not_isBoundedlyConvergent_id_norm_fin1 :
    LipschitzWith 1 (id : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) ∧
      (∀ x₀ : EuclideanSpace ℝ (Fin 1), Tendsto (basicIter id x₀) atTop (𝓝 x₀)) ∧
      UniformContinuous (fun x : EuclideanSpace ℝ (Fin 1) ↦ ‖x‖) ∧
      ¬ IsBoundedlyConvergent (id : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
          (fun x ↦ ‖x‖) := by
  have hid : ∀ x₀ : EuclideanSpace ℝ (Fin 1), basicIter id x₀ = fun _ ↦ x₀ := by
    intro x₀
    ext k
    induction k with
    | zero => rfl
    | succ k ih => simp [ih]
  refine ⟨LipschitzWith.id, fun x₀ ↦ by rw [hid x₀]; exact tendsto_const_nhds,
    lipschitzWith_one_norm.uniformContinuous, ?_⟩
  rintro ⟨_, B, hB₀, hBound⟩
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have he₀_norm : ‖e₀‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 1)).1 0
  let x₀ : EuclideanSpace ℝ (Fin 1) := (B + 1) • e₀
  have hlim : Tendsto (basicIter id x₀) atTop (𝓝 x₀) := by
    rw [hid x₀]
    exact tendsto_const_nhds
  have hle : ‖x₀‖ ≤ B := hBound x₀ x₀ hlim
  have hx₀_norm : ‖x₀‖ = B + 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith), he₀_norm, mul_one]
  linarith

/-- **Sharpness of `IsBoundedlyConvergent` in strong perturbation resilience**: on
`EuclideanSpace ℝ (Fin 1)`, `id` is `1`-Lipschitz and `x ↦ ‖x‖` is uniformly continuous, yet `id`
is not strongly perturbation resilient with respect to `‖·‖`. -/
theorem not_isStronglyPerturbationResilient_id_norm_fin1 :
    ¬ IsStronglyPerturbationResilient
        (id : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) (fun x ↦ ‖x‖) := by
  rintro ⟨⟨ε, hε, hOut⟩, _⟩
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have he₀_norm : ‖e₀‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 1)).1 0
  let x₀ : EuclideanSpace ℝ (Fin 1) := (ε + 1) • e₀
  have hid : ∀ n : ℕ, basicIter id x₀ n = x₀ := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => simp [ih]
  obtain ⟨k, hk⟩ := hOut x₀
  rw [hid k, isEpsCompatible_iff, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (by linarith), he₀_norm, mul_one] at hk
  linarith

end Benchmarks

end Papers.arxiv_2410_23401
