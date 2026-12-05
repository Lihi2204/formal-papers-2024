module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Hong Dai, Kangkang Deng, Hui Zhang, "A
   cut-and-project perspective for linearized Bregman iterations", arXiv:2404.09776,
   https://arxiv.org/abs/2404.09776, DOI: https://doi.org/10.1093/imanum/drag022. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_09776.RatesAndLinear
public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import PaperLib.Statistics.HighDimensional.SoftThresholding
public import Mathlib.Analysis.InnerProductSpace.Adjoint

import Papers.arxiv_2404_09776.Convergence

/-!
# Split Feasibility Problems, Explicit Noise Projections, and Surjective Non-Optimality

Formalization of split feasibility formulations (`\eqref{CFP}`, `\eqref{pro:fea}`,
`\eqref{pro:bil:fea}`), explicit projection residuals under Gaussian (`\eqref{11}`) and uniform
(`\eqref{12}`) noise models, and the surjective non-optimality counterexample from
`arXiv:2404.09776` (`N-LBreI.tex`, L127–131, L313, L661–676, and
Section 6.2 L974–1028), under standard Lean axioms in `namespace Papers.arxiv_2404_09776`.

## Main declarations

- **Half-squared distance**: `halfSqInfDist`, `infDist_eq_norm_sub_metricProj`,
  `convexOn_halfSqInfDist`, `hasFDerivAt_halfSqInfDist`, `gradient_halfSqInfDist`,
  `norm_sub_metricProj_sub_le`, `isGradientLipschitz_halfSqInfDist`.
- **Single-set & multi-set split feasibility**: `norm_adjoint_comp_self_eq_sq`,
  `norm_comp_adjoint_self_eq_sq`, `splitFeasSingleObj`, `gradient_splitFeasSingleObj`,
  `isGradientLipschitz_splitFeasSingleObj`, `optSet_splitFeasSingleObj_eq_preimage`,
  `convinner_splitFeasSingleObj`, `thrate_splitFeasSingleObj`, `splitFeasSumObj`,
  `splitFeasHalfSumObj`, `convexOn_splitFeasSumObj`, `gradient_splitFeasSumObj`,
  `isGradientLipschitz_splitFeasSumObj`, `optSet_splitFeasSumObj_eq_iInter`.
- **Noise projections & non-optimality**: `sub_metricProj_closedBall_eq`,
  `splitFeasL2NoiseResidual`, `sub_metricProj_linfBall_eq`, `splitFeasLInfNoiseResidual`,
  `exists_surjective_splitFeas_not_tendsto_bilevelSol`.

## Notation

In `N-LBreI.tex:1025`, the `\ell_\infty`-box set definition omits the superscript `\sigma` on `b`
while L994 and `\eqref{12}` at L1027 write `b^\sigma`; we use `bσ` uniformly.
-/

public section

namespace Papers.arxiv_2404_09776

open Filter Set Topology
open scoped InnerProductSpace

/-! ### Half-Squared Distance to a Closed Convex Set -/

section HalfSqInfDistBasic
variable {F : Type*} [PseudoMetricSpace F]
/-- Half-squared distance `(1 / 2) * Metric.infDist y Q ^ 2` from `y` to a set `Q`. -/
@[expose] noncomputable def halfSqInfDist (Q : Set F) (y : F) : ℝ :=
  (1 / 2) * Metric.infDist y Q ^ 2
/-- Definitional unfolding of `halfSqInfDist`. -/
theorem halfSqInfDist_def (Q : Set F) :
    halfSqInfDist Q = fun y : F ↦ (1 / 2) * Metric.infDist y Q ^ 2 := rfl
/-- Evaluation formula for `halfSqInfDist`. -/
@[simp, grind =] theorem halfSqInfDist_apply (Q : Set F) (y : F) :
    halfSqInfDist Q y = (1 / 2) * Metric.infDist y Q ^ 2 := rfl
/-- Nonnegativity of `halfSqInfDist`. -/
theorem halfSqInfDist_nonneg (Q : Set F) (y : F) : 0 ≤ halfSqInfDist Q y := by
  rw [halfSqInfDist_apply]; positivity
/-- Vanishing of `halfSqInfDist Q y` for `y ∈ Q`. -/
theorem halfSqInfDist_eq_zero_of_mem {Q : Set F} {y : F} (hy : y ∈ Q) :
    halfSqInfDist Q y = 0 := by
  rw [halfSqInfDist_apply, Metric.infDist_zero_of_mem hy, sq, mul_zero, mul_zero]
/-- Zero characterization `halfSqInfDist Q y = 0 ↔ y ∈ Q` for a nonempty closed set `Q`. -/
theorem halfSqInfDist_eq_zero_iff {Q : Set F} (hne : Q.Nonempty) (hclosed : IsClosed Q) {y : F} :
    halfSqInfDist Q y = 0 ↔ y ∈ Q := by
  rw [halfSqInfDist_apply, mul_eq_zero]
  simp only [one_div, inv_eq_zero, OfNat.ofNat_ne_zero, false_or, ne_eq, not_false_eq_true,
    pow_eq_zero_iff]
  exact (hclosed.mem_iff_infDist_zero hne).symm
end HalfSqInfDistBasic

section HalfSqInfDistHilbert
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
/-- On a nonempty closed convex set `Q`, `Metric.infDist y Q = ‖y - metricProj Q y‖`. -/
theorem infDist_eq_norm_sub_metricProj {Q : Set F} (hne : Q.Nonempty) (hclosed : IsClosed Q)
    (hconv : Convex ℝ Q) (y : F) :
    Metric.infDist y Q = ‖y - Optimization.metricProj Q y‖ := by
  rw [Optimization.metricProj_eq_hilbertProjection hne hclosed hconv y,
    GameTheory.norm_sub_hilbertProjection_eq_iInf Q hne hclosed.isComplete hconv y,
    Metric.infDist_eq_iInf]
  congr 1 with w; exact dist_eq_norm y w.1
/-- On nonempty closed convex `Q`, `halfSqInfDist Q y = (1 / 2) * ‖y - metricProj Q y‖^2`. -/
theorem halfSqInfDist_eq_half_norm_sub_metricProj {Q : Set F} (hne : Q.Nonempty)
    (hclosed : IsClosed Q) (hconv : Convex ℝ Q) (y : F) :
    halfSqInfDist Q y = (1 / 2) * ‖y - Optimization.metricProj Q y‖ ^ 2 := by
  rw [halfSqInfDist_apply, infDist_eq_norm_sub_metricProj hne hclosed hconv y]
/-- Tangent lower bound for `halfSqInfDist Q` at `y`. -/
theorem halfSqInfDist_add_inner_sub_metricProj_le {Q : Set F} (hne : Q.Nonempty)
    (hclosed : IsClosed Q) (hconv : Convex ℝ Q) (y z : F) :
    halfSqInfDist Q y + ⟪y - Optimization.metricProj Q y, z - y⟫_ℝ ≤ halfSqInfDist Q z := by
  set p := Optimization.metricProj Q y; set q := Optimization.metricProj Q z
  rw [halfSqInfDist_eq_half_norm_sub_metricProj hne hclosed hconv y,
    halfSqInfDist_eq_half_norm_sub_metricProj hne hclosed hconv z]
  have hvi := Optimization.inner_sub_metricProj_le_zero hne hclosed hconv y
    (Optimization.metricProj_mem hne hclosed hconv z)
  have hsq : ‖z - q‖ ^ 2 =
      ‖y - p‖ ^ 2 + 2 * ⟪y - p, (z - y) - (q - p)⟫_ℝ + ‖(z - y) - (q - p)‖ ^ 2 := by
    rw [show z - q = (y - p) + ((z - y) - (q - p)) by abel]; exact norm_add_sq_real _ _
  rw [inner_sub_right] at hsq; linarith [sq_nonneg ‖(z - y) - (q - p)‖]
/-- Quadratic smoothness upper bound for `halfSqInfDist Q` at `y`. -/
theorem halfSqInfDist_le_add_inner_sub_metricProj_add_half_norm_sq {Q : Set F} (hne : Q.Nonempty)
    (hclosed : IsClosed Q) (hconv : Convex ℝ Q) (y z : F) :
    halfSqInfDist Q z ≤ halfSqInfDist Q y + ⟪y - Optimization.metricProj Q y, z - y⟫_ℝ +
      (1 / 2) * ‖z - y‖ ^ 2 := by
  set p := Optimization.metricProj Q y
  have hdist : Metric.infDist z Q ≤ ‖z - p‖ := by
    simpa only [dist_eq_norm] using
      Metric.infDist_le_dist_of_mem (Optimization.metricProj_mem hne hclosed hconv y)
  have hsq : ‖z - p‖ ^ 2 = ‖y - p‖ ^ 2 + 2 * ⟪y - p, z - y⟫_ℝ + ‖z - y‖ ^ 2 := by
    rw [show z - p = (y - p) + (z - y) by abel]; exact norm_add_sq_real _ _
  rw [halfSqInfDist_apply, halfSqInfDist_eq_half_norm_sub_metricProj hne hclosed hconv y]
  linarith [sq_le_sq' (by linarith [Metric.infDist_nonneg (x := z) (s := Q)]) hdist]
/-- Global convexity of `halfSqInfDist Q` for a nonempty closed convex set `Q`. -/
theorem convexOn_halfSqInfDist {Q : Set F} (hne : Q.Nonempty) (hclosed : IsClosed Q)
    (hconv : Convex ℝ Q) : ConvexOn ℝ Set.univ (halfSqInfDist Q) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  set z := a • u + b • v
  have hu := halfSqInfDist_add_inner_sub_metricProj_le hne hclosed hconv z u
  have hv := halfSqInfDist_add_inner_sub_metricProj_le hne hclosed hconv z v
  have hcomb : a • (u - z) + b • (v - z) = 0 := by
    dsimp only [z]; rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul, sub_self]
  have hinner : a * ⟪z - Optimization.metricProj Q z, u - z⟫_ℝ +
      b * ⟪z - Optimization.metricProj Q z, v - z⟫_ℝ = 0 := by
    rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right, hcomb,
      inner_zero_right]
  simp only [smul_eq_mul]
  nlinarith [mul_le_mul_of_nonneg_left hu ha, mul_le_mul_of_nonneg_left hv hb,
    show a * halfSqInfDist Q z + b * halfSqInfDist Q z = halfSqInfDist Q z by
      rw [← add_mul, hab, one_mul]]
/-- Fréchet derivative `innerSL ℝ (y - Optimization.metricProj Q y)` of `halfSqInfDist Q`. -/
theorem hasFDerivAt_halfSqInfDist {Q : Set F} (hne : Q.Nonempty) (hclosed : IsClosed Q)
    (hconv : Convex ℝ Q) (y : F) :
    HasFDerivAt (halfSqInfDist Q) (innerSL ℝ (y - Optimization.metricProj Q y)) y := by
  rw [hasFDerivAt_iff_tendsto]
  refine squeeze_zero (g := fun z ↦ (1 / 2 : ℝ) * ‖z - y‖)
    (fun z ↦ mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _)) (fun z ↦ ?_) ?_
  · have hlo := halfSqInfDist_add_inner_sub_metricProj_le hne hclosed hconv y z
    have hhi := halfSqInfDist_le_add_inner_sub_metricProj_add_half_norm_sq hne hclosed hconv y z
    have habs : ‖halfSqInfDist Q z - halfSqInfDist Q y -
        (innerSL ℝ (y - Optimization.metricProj Q y)) (z - y)‖ ≤ (1 / 2) * ‖z - y‖ ^ 2 := by
      rw [Real.norm_eq_abs, innerSL_apply_apply]; exact abs_le.mpr ⟨by linarith, by linarith⟩
    by_cases h0 : ‖z - y‖ = 0
    · simp [h0]
    · exact (mul_le_mul_of_nonneg_left habs (inv_nonneg.mpr (norm_nonneg _))).trans_eq
        (by field_simp)
  · simpa [sub_self, norm_zero, mul_zero] using
      (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul ((continuous_sub_right y).norm.tendsto y)
/-- Gradient characterization `HasGradientAt` for `halfSqInfDist Q`. -/
theorem hasGradientAt_halfSqInfDist {Q : Set F} (hne : Q.Nonempty) (hclosed : IsClosed Q)
    (hconv : Convex ℝ Q) (y : F) :
    HasGradientAt (halfSqInfDist Q) (y - Optimization.metricProj Q y) y :=
  hasGradientAt_iff_hasFDerivAt.mpr (hasFDerivAt_halfSqInfDist hne hclosed hconv y)
/-- Global differentiability of `halfSqInfDist Q` for nonempty closed convex `Q`. -/
theorem differentiable_halfSqInfDist {Q : Set F} (hne : Q.Nonempty) (hclosed : IsClosed Q)
    (hconv : Convex ℝ Q) : Differentiable ℝ (halfSqInfDist Q) :=
  fun y ↦ (hasFDerivAt_halfSqInfDist hne hclosed hconv y).differentiableAt
/-- Gradient formula `gradient (halfSqInfDist Q) y = y - Optimization.metricProj Q y`. -/
theorem gradient_halfSqInfDist {Q : Set F} (hne : Q.Nonempty) (hclosed : IsClosed Q)
    (hconv : Convex ℝ Q) (y : F) :
    gradient (halfSqInfDist Q) y = y - Optimization.metricProj Q y :=
  (hasGradientAt_halfSqInfDist hne hclosed hconv y).gradient
/-- Non-expansiveness (`1`-Lipschitz continuity) of `y ↦ y - Optimization.metricProj Q y`
for a nonempty closed convex set `Q`. -/
theorem norm_sub_metricProj_sub_le {Q : Set F} (hne : Q.Nonempty) (hclosed : IsClosed Q)
    (hconv : Convex ℝ Q) (y z : F) :
    ‖(y - Optimization.metricProj Q y) - (z - Optimization.metricProj Q z)‖ ≤ ‖y - z‖ := by
  set p := Optimization.metricProj Q y; set q := Optimization.metricProj Q z
  have hpq : ⟪y - p, q - p⟫_ℝ ≤ 0 :=
    Optimization.inner_sub_metricProj_le_zero hne hclosed hconv y
      (Optimization.metricProj_mem hne hclosed hconv z)
  have hqp : ⟪z - q, p - q⟫_ℝ ≤ 0 :=
    Optimization.inner_sub_metricProj_le_zero hne hclosed hconv z
      (Optimization.metricProj_mem hne hclosed hconv y)
  have hinner : 0 ≤ ⟪(y - p) - (z - q), p - q⟫_ℝ := by
    rw [inner_sub_left, show ⟪y - p, p - q⟫_ℝ = -⟪y - p, q - p⟫_ℝ by
      rw [← inner_neg_right, neg_sub]]
    linarith
  have hexp : ‖y - z‖ ^ 2 =
      ‖(y - p) - (z - q)‖ ^ 2 + 2 * ⟪(y - p) - (z - q), p - q⟫_ℝ + ‖p - q‖ ^ 2 := by
    rw [show y - z = ((y - p) - (z - q)) + (p - q) by abel]
    exact norm_add_sq_real _ _
  exact (abs_le_of_sq_le_sq' (by linarith [sq_nonneg ‖p - q‖]) (norm_nonneg _)).2
/-- `halfSqInfDist Q` is `1`-gradient-Lipschitz for every nonempty closed convex `Q`. -/
theorem isGradientLipschitz_halfSqInfDist {Q : Set F} (hne : Q.Nonempty) (hclosed : IsClosed Q)
    (hconv : Convex ℝ Q) : IsGradientLipschitz 1 (halfSqInfDist Q) := by
  refine isGradientLipschitz_of_differentiable zero_lt_one
    (differentiable_halfSqInfDist hne hclosed hconv) fun u v ↦ ?_
  rw [gradient_halfSqInfDist hne hclosed hconv u, gradient_halfSqInfDist hne hclosed hconv v,
    one_mul]
  exact norm_sub_metricProj_sub_le hne hclosed hconv u v
end HalfSqInfDistHilbert

/-! ### Single-Set and Multi-Set Split Feasibility Formulations -/

section SplitFeasibilityOperators
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
/-- Operator norm identity `‖A† ∘L A‖ = ‖A‖ ^ 2`. -/
theorem norm_adjoint_comp_self_eq_sq (A : E →L[ℝ] F) : ‖A.adjoint.comp A‖ = ‖A‖ ^ 2 := by
  rw [ContinuousLinearMap.norm_adjoint_comp_self, sq]
/-- Operator norm identity `‖A ∘L A†‖ = ‖A‖ ^ 2`. -/
theorem norm_comp_adjoint_self_eq_sq (A : E →L[ℝ] F) : ‖A.comp A.adjoint‖ = ‖A‖ ^ 2 := by
  rw [show A.comp A.adjoint = (A.adjoint).adjoint.comp A.adjoint from by
    rw [ContinuousLinearMap.adjoint_adjoint], ContinuousLinearMap.norm_adjoint_comp_self,
    ContinuousLinearMap.adjoint.norm_map, sq]
private lemma norm_adjoint_sub_metricProj_le {Q : Set F} (hne : Q.Nonempty) (hclosed : IsClosed Q)
    (hconv : Convex ℝ Q) (A : E →L[ℝ] F) (u v : E) :
    ‖A.adjoint (A u - Optimization.metricProj Q (A u)) -
        A.adjoint (A v - Optimization.metricProj Q (A v))‖ ≤ ‖A‖ ^ 2 * ‖u - v‖ := by
  rw [← map_sub]; refine (A.adjoint.le_opNorm _).trans ?_
  rw [ContinuousLinearMap.adjoint.norm_map]
  refine (mul_le_mul_of_nonneg_left (norm_sub_metricProj_sub_le hne hclosed hconv (A u) (A v))
    (norm_nonneg A)).trans ?_
  rw [← map_sub]
  exact (mul_le_mul_of_nonneg_left (A.le_opNorm _) (norm_nonneg A)).trans_eq (by ring)
end SplitFeasibilityOperators

section SingleSplitBasic
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]
/-- Single-set split feasibility inner objective `(1 / 2) * dist(A x, Q) ^ 2`
(`N-LBreI.tex:662, 980`). -/
@[expose] noncomputable def splitFeasSingleObj (Q : Set F) (A : E →L[ℝ] F) (x : E) : ℝ :=
  halfSqInfDist Q (A x)
/-- Definitional unfolding of `splitFeasSingleObj`. -/
theorem splitFeasSingleObj_def (Q : Set F) (A : E →L[ℝ] F) :
    splitFeasSingleObj Q A = fun x : E ↦ halfSqInfDist Q (A x) := rfl
/-- Reduction of `splitFeasSingleObj` to `halfSqInfDist`. -/
theorem splitFeasSingleObj_eq_halfSqInfDist (Q : Set F) (A : E →L[ℝ] F) (x : E) :
    splitFeasSingleObj Q A x = halfSqInfDist Q (A x) := rfl
/-- Evaluation formula for `splitFeasSingleObj`. -/
@[simp, grind =] theorem splitFeasSingleObj_apply (Q : Set F) (A : E →L[ℝ] F) (x : E) :
    splitFeasSingleObj Q A x = (1 / 2) * Metric.infDist (A x) Q ^ 2 := rfl
/-- Nonnegativity of `splitFeasSingleObj`. -/
theorem splitFeasSingleObj_nonneg (Q : Set F) (A : E →L[ℝ] F) (x : E) :
    0 ≤ splitFeasSingleObj Q A x := halfSqInfDist_nonneg Q (A x)
/-- When `(A ⁻¹' Q).Nonempty` for nonempty closed `Q`, `optSet` equals `A ⁻¹' Q`. -/
theorem optSet_splitFeasSingleObj_eq_preimage {Q : Set F} (hne : Q.Nonempty)
    (hclosed : IsClosed Q) {A : E →L[ℝ] F} (hfeas : (A ⁻¹' Q).Nonempty) :
    optSet (splitFeasSingleObj Q A) = A ⁻¹' Q := by
  obtain ⟨x₀, hx₀⟩ := hfeas
  have h0 : splitFeasSingleObj Q A x₀ = 0 := halfSqInfDist_eq_zero_of_mem hx₀
  ext x; rw [mem_optSet_iff, mem_preimage, ← halfSqInfDist_eq_zero_iff hne hclosed]
  refine ⟨fun h ↦ le_antisymm ((h x₀).trans_eq h0) (halfSqInfDist_nonneg Q (A x)), fun hx y ↦ ?_⟩
  rw [splitFeasSingleObj_eq_halfSqInfDist, hx]; exact splitFeasSingleObj_nonneg Q A y
/-- When `(A ⁻¹' Q).Nonempty` for nonempty closed `Q`, `optVal (splitFeasSingleObj Q A) = 0`. -/
theorem optVal_splitFeasSingleObj_eq_zero {Q : Set F} (hne : Q.Nonempty) (hclosed : IsClosed Q)
    {A : E →L[ℝ] F} (hfeas : (A ⁻¹' Q).Nonempty) :
    optVal (splitFeasSingleObj Q A) = 0 := by
  obtain ⟨x₀, hx₀⟩ := hfeas
  have hmem : x₀ ∈ optSet (splitFeasSingleObj Q A) := by
    rw [optSet_splitFeasSingleObj_eq_preimage hne hclosed ⟨x₀, hx₀⟩]; exact hx₀
  rw [optVal_eq_of_mem_optSet hmem, splitFeasSingleObj_eq_halfSqInfDist,
    halfSqInfDist_eq_zero_of_mem (mem_preimage.mp hx₀)]
end SingleSplitBasic

section SingleSplitConvexDiff
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
/-- Global convexity of `splitFeasSingleObj Q A` for nonempty closed convex `Q`. -/
theorem convexOn_splitFeasSingleObj {Q : Set F} (hne : Q.Nonempty) (hclosed : IsClosed Q)
    (hconv : Convex ℝ Q) (A : E →L[ℝ] F) : ConvexOn ℝ Set.univ (splitFeasSingleObj Q A) :=
  convexOn_comp_continuousLinearMap (convexOn_halfSqInfDist hne hclosed hconv) A
/-- Global differentiability of `splitFeasSingleObj Q A` for nonempty closed convex `Q`. -/
theorem differentiable_splitFeasSingleObj {Q : Set F} (hne : Q.Nonempty) (hclosed : IsClosed Q)
    (hconv : Convex ℝ Q) (A : E →L[ℝ] F) : Differentiable ℝ (splitFeasSingleObj Q A) :=
  fun x ↦ (differentiable_halfSqInfDist hne hclosed hconv (A x)).comp x A.differentiableAt
end SingleSplitConvexDiff

section SingleSplitHilbert
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
/-- Gradient formula `∇f(x) = A† (A x - P_Q(A x))` for `f(x) = (1 / 2) * dist(A x, Q) ^ 2`. -/
theorem gradient_splitFeasSingleObj {Q : Set F} (hne : Q.Nonempty) (hclosed : IsClosed Q)
    (hconv : Convex ℝ Q) (A : E →L[ℝ] F) (x : E) :
    gradient (splitFeasSingleObj Q A) x = A.adjoint (A x - Optimization.metricProj Q (A x)) := by
  rw [splitFeasSingleObj_def,
    gradient_comp_continuousLinearMap A (differentiable_halfSqInfDist hne hclosed hconv) x,
    gradient_halfSqInfDist hne hclosed hconv (A x)]
/-- `splitFeasSingleObj Q A` is `‖A‖ ^ 2`-gradient-Lipschitz when `A ≠ 0` and `Q` is nonempty,
closed, and convex. -/
theorem isGradientLipschitz_splitFeasSingleObj {Q : Set F} (hne : Q.Nonempty)
    (hclosed : IsClosed Q) (hconv : Convex ℝ Q) {A : E →L[ℝ] F} (hA : A ≠ 0) :
    IsGradientLipschitz (‖A‖ ^ 2) (splitFeasSingleObj Q A) := by
  refine isGradientLipschitz_of_differentiable (sq_pos_of_pos (norm_pos_iff.mpr hA))
    (differentiable_splitFeasSingleObj hne hclosed hconv A) fun u v ↦ ?_
  rw [gradient_splitFeasSingleObj hne hclosed hconv A u,
    gradient_splitFeasSingleObj hne hclosed hconv A v]
  exact norm_adjoint_sub_metricProj_le hne hclosed hconv A u v
/-- `splitFeasSingleObj Q A` is `‖A† ∘L A‖`-gradient-Lipschitz (`N-LBreI.tex:984`). -/
theorem isGradientLipschitz_splitFeasSingleObj_norm_adjoint_comp {Q : Set F} (hne : Q.Nonempty)
    (hclosed : IsClosed Q) (hconv : Convex ℝ Q) {A : E →L[ℝ] F} (hA : A ≠ 0) :
    IsGradientLipschitz ‖A.adjoint.comp A‖ (splitFeasSingleObj Q A) := by
  rw [norm_adjoint_comp_self_eq_sq]
  exact isGradientLipschitz_splitFeasSingleObj hne hclosed hconv hA
end SingleSplitHilbert

section SingleSplitConvergence
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
/-- Feasible-point convergence (`convinner` applied to `\eqref{pro:bil:fea}`, `N-LBreI.tex:674`).
-/
theorem convinner_splitFeasSingleObj {μ : ℝ} {ω : E → ℝ} {Q : Set F} {A : E →L[ℝ] F}
    {t : ℕ → ℝ} {x xStar : ℕ → E} (hμ : 0 < μ) (hω : StrongConvexOn Set.univ μ ω)
    (hneQ : Q.Nonempty) (hclosedQ : IsClosed Q) (hconvQ : Convex ℝ Q) (hA : A ≠ 0)
    (hfeas : (A ⁻¹' Q).Nonempty) (hseq : IsCutProjectSeq ω (splitFeasSingleObj Q A) t x xStar)
    (hstep : IsExactDualStepSeq ω (‖A‖ ^ 2) (splitFeasSingleObj Q A) t x xStar ∨
      ∃ c ∈ Set.Ioo 0 (2 * μ / ‖A‖ ^ 2), ∀ k : ℕ, t k = c) :
    ∃ xLim : E, A xLim ∈ Q ∧ Tendsto x atTop (𝓝 xLim) := by
  have hopt_ne : (optSet (splitFeasSingleObj Q A)).Nonempty := by
    rwa [optSet_splitFeasSingleObj_eq_preimage hneQ hclosedQ hfeas]
  obtain ⟨xLim, hxLim, htend⟩ := convinner hμ hω
    (convexOn_splitFeasSingleObj hneQ hclosedQ hconvQ A)
    (isGradientLipschitz_splitFeasSingleObj hneQ hclosedQ hconvQ hA) hopt_ne hseq hstep
  rw [optSet_splitFeasSingleObj_eq_preimage hneQ hclosedQ hfeas] at hxLim
  exact ⟨xLim, hxLim, htend⟩
/-- Monotonicity and sublinear objective convergence (`thrate` for `\eqref{pro:bil:fea}`,
`N-LBreI.tex:675`). -/
theorem thrate_splitFeasSingleObj {μ : ℝ} {ω : E → ℝ} {Q : Set F} {A : E →L[ℝ] F}
    {t : ℕ → ℝ} {x xStar : ℕ → E} (hμ : 0 < μ) (hω : StrongConvexOn Set.univ μ ω)
    (hneQ : Q.Nonempty) (hclosedQ : IsClosed Q) (hconvQ : Convex ℝ Q) (hA : A ≠ 0)
    (hfeas : (A ⁻¹' Q).Nonempty) (hseq : IsCutProjectSeq ω (splitFeasSingleObj Q A) t x xStar) :
    ((∀ k : ℕ, t k ∈ Set.Ioc 0 (2 * μ / ‖A‖ ^ 2)) →
        Antitone fun k : ℕ ↦ splitFeasSingleObj Q A (x k)) ∧
      ((∀ k : ℕ, t k ∈ Set.Ioc 0 (μ / ‖A‖ ^ 2)) → ∀ T : ℕ,
        splitFeasSingleObj Q A (x (T + 1)) ≤
          infBregmanDist ω (A ⁻¹' Q) (x 0) (xStar 0) / ∑ k ∈ Finset.range (T + 1), t k) ∧
      (∀ {ν : ℝ}, IsGradientLipschitz ν ω → (∀ k : ℕ, t k ∈ Set.Ioo 0 (2 * μ / ‖A‖ ^ 2)) →
        ∀ T : ℕ, splitFeasSingleObj Q A (x (T + 1)) ≤
          splitFeasSingleObj Q A (x 0) / (1 + splitFeasSingleObj Q A (x 0) *
            ∑ k ∈ Finset.range (T + 1),
              quadSublinearRate μ (‖A‖ ^ 2) ν
                (infBregmanDist ω (A ⁻¹' Q) (x 0) (xStar 0)) (t k))) := by
  have hopt_ne : (optSet (splitFeasSingleObj Q A)).Nonempty := by
    rwa [optSet_splitFeasSingleObj_eq_preimage hneQ hclosedQ hfeas]
  have hth := thrate hμ hω (convexOn_splitFeasSingleObj hneQ hclosedQ hconvQ A)
    (isGradientLipschitz_splitFeasSingleObj hneQ hclosedQ hconvQ hA) hopt_ne hseq
  rw [optSet_splitFeasSingleObj_eq_preimage hneQ hclosedQ hfeas,
    optVal_splitFeasSingleObj_eq_zero hneQ hclosedQ hfeas] at hth
  simpa only [sub_zero] using hth
end SingleSplitConvergence

section MultiSplitBasic
variable {N : ℕ} {E : Type*} {F : Fin N → Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [∀ i : Fin N, NormedAddCommGroup (F i)] [∀ i : Fin N, NormedSpace ℝ (F i)]
/-- Multi-set split feasibility inner objective `f(x) = ∑ i, dist(A_i x, Q_i)^2` from
`\eqref{CFP}` (`N-LBreI.tex:127–131, 313`). -/
@[expose] noncomputable def splitFeasSumObj (A : ∀ i : Fin N, E →L[ℝ] F i)
    (Q : ∀ i : Fin N, Set (F i)) (x : E) : ℝ :=
  ∑ i : Fin N, Metric.infDist (A i x) (Q i) ^ 2
/-- Definitional unfolding of `splitFeasSumObj`. -/
theorem splitFeasSumObj_def (A : ∀ i : Fin N, E →L[ℝ] F i) (Q : ∀ i : Fin N, Set (F i)) :
    splitFeasSumObj A Q = fun x : E ↦ ∑ i : Fin N, Metric.infDist (A i x) (Q i) ^ 2 := rfl
/-- Evaluation formula for `splitFeasSumObj`. -/
@[simp, grind =] theorem splitFeasSumObj_apply (A : ∀ i : Fin N, E →L[ℝ] F i)
    (Q : ∀ i : Fin N, Set (F i)) (x : E) :
    splitFeasSumObj A Q x = ∑ i : Fin N, Metric.infDist (A i x) (Q i) ^ 2 := rfl
/-- Nonnegativity of `splitFeasSumObj`. -/
theorem splitFeasSumObj_nonneg (A : ∀ i : Fin N, E →L[ℝ] F i) (Q : ∀ i : Fin N, Set (F i))
    (x : E) : 0 ≤ splitFeasSumObj A Q x := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
/-- Half-scaled multi-set split feasibility objective `(1 / 2) * ∑ i, dist(A_i x, Q_i)^2`. -/
@[expose] noncomputable def splitFeasHalfSumObj (A : ∀ i : Fin N, E →L[ℝ] F i)
    (Q : ∀ i : Fin N, Set (F i)) (x : E) : ℝ :=
  ∑ i : Fin N, halfSqInfDist (Q i) (A i x)
/-- Definitional unfolding of `splitFeasHalfSumObj`. -/
theorem splitFeasHalfSumObj_def (A : ∀ i : Fin N, E →L[ℝ] F i) (Q : ∀ i : Fin N, Set (F i)) :
    splitFeasHalfSumObj A Q = fun x : E ↦ ∑ i : Fin N, halfSqInfDist (Q i) (A i x) := rfl
/-- Reduction of `splitFeasHalfSumObj` to a sum of `halfSqInfDist` terms. -/
theorem splitFeasHalfSumObj_eq_sum_halfSqInfDist (A : ∀ i : Fin N, E →L[ℝ] F i)
    (Q : ∀ i : Fin N, Set (F i)) (x : E) :
    splitFeasHalfSumObj A Q x = ∑ i : Fin N, halfSqInfDist (Q i) (A i x) := rfl
/-- Evaluation formula for `splitFeasHalfSumObj`. -/
@[simp, grind =] theorem splitFeasHalfSumObj_apply (A : ∀ i : Fin N, E →L[ℝ] F i)
    (Q : ∀ i : Fin N, Set (F i)) (x : E) :
    splitFeasHalfSumObj A Q x = ∑ i : Fin N, (1 / 2) * Metric.infDist (A i x) (Q i) ^ 2 := rfl
/-- Scaling identity `splitFeasHalfSumObj A Q x = (1 / 2) * splitFeasSumObj A Q x`. -/
theorem splitFeasHalfSumObj_eq_half_mul_splitFeasSumObj (A : ∀ i : Fin N, E →L[ℝ] F i)
    (Q : ∀ i : Fin N, Set (F i)) (x : E) :
    splitFeasHalfSumObj A Q x = (1 / 2) * splitFeasSumObj A Q x := by
  rw [splitFeasHalfSumObj_apply, splitFeasSumObj_apply, Finset.mul_sum]
/-- Scaling identity `splitFeasSumObj A Q x = 2 * splitFeasHalfSumObj A Q x`. -/
theorem splitFeasSumObj_eq_two_mul_splitFeasHalfSumObj (A : ∀ i : Fin N, E →L[ℝ] F i)
    (Q : ∀ i : Fin N, Set (F i)) (x : E) :
    splitFeasSumObj A Q x = 2 * splitFeasHalfSumObj A Q x := by
  rw [splitFeasHalfSumObj_eq_half_mul_splitFeasSumObj]; ring
private lemma splitFeasSumObj_eq_zero_of_mem {A : ∀ i : Fin N, E →L[ℝ] F i}
    {Q : ∀ i : Fin N, Set (F i)} {x : E} (hx : ∀ i : Fin N, A i x ∈ Q i) :
    splitFeasSumObj A Q x = 0 := by
  rw [splitFeasSumObj_apply]
  exact Finset.sum_eq_zero fun i _ ↦ by rw [Metric.infDist_zero_of_mem (hx i), sq, mul_zero]
/-- Minimizer set of `\eqref{CFP}` (`N-LBreI.tex:313`): `⋂ i, {x | A i x ∈ Q i}`. -/
theorem optSet_splitFeasSumObj_eq_iInter {A : ∀ i : Fin N, E →L[ℝ] F i}
    {Q : ∀ i : Fin N, Set (F i)} (hne : ∀ i : Fin N, (Q i).Nonempty)
    (hclosed : ∀ i : Fin N, IsClosed (Q i))
    (hfeas : (⋂ i : Fin N, {x : E | A i x ∈ Q i}).Nonempty) :
    optSet (splitFeasSumObj A Q) = ⋂ i : Fin N, {x : E | A i x ∈ Q i} := by
  obtain ⟨x₀, hx₀⟩ := hfeas
  have h0 : splitFeasSumObj A Q x₀ = 0 :=
    splitFeasSumObj_eq_zero_of_mem fun i ↦ by simpa using mem_iInter.mp hx₀ i
  ext x; rw [mem_optSet_iff, mem_iInter]
  refine ⟨fun h i ↦ ?_, fun hx y ↦ ?_⟩
  · have hsum0 : ∑ j : Fin N, Metric.infDist (A j x) (Q j) ^ 2 = 0 :=
      le_antisymm ((h x₀).trans_eq h0) (splitFeasSumObj_nonneg A Q x)
    have hterm : Metric.infDist (A i x) (Q i) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _).mp hsum0 i (Finset.mem_univ i)
    exact ((hclosed i).mem_iff_infDist_zero (hne i)).mpr (sq_eq_zero_iff.mp hterm)
  · rw [splitFeasSumObj_eq_zero_of_mem hx]; exact splitFeasSumObj_nonneg A Q y
/-- Zero optimal value `optVal (splitFeasSumObj A Q) = 0` when feasible. -/
theorem optVal_splitFeasSumObj_eq_zero {A : ∀ i : Fin N, E →L[ℝ] F i}
    {Q : ∀ i : Fin N, Set (F i)} (hne : ∀ i : Fin N, (Q i).Nonempty)
    (hclosed : ∀ i : Fin N, IsClosed (Q i))
    (hfeas : (⋂ i : Fin N, {x : E | A i x ∈ Q i}).Nonempty) :
    optVal (splitFeasSumObj A Q) = 0 := by
  obtain ⟨x₀, hx₀⟩ := hfeas
  have hmem : x₀ ∈ optSet (splitFeasSumObj A Q) := by
    rw [optSet_splitFeasSumObj_eq_iInter hne hclosed ⟨x₀, hx₀⟩]; exact hx₀
  rw [optVal_eq_of_mem_optSet hmem]
  exact splitFeasSumObj_eq_zero_of_mem fun i ↦ by simpa using mem_iInter.mp hx₀ i
/-- Minimizer set of `splitFeasHalfSumObj A Q`. -/
theorem optSet_splitFeasHalfSumObj_eq_iInter {A : ∀ i : Fin N, E →L[ℝ] F i}
    {Q : ∀ i : Fin N, Set (F i)} (hne : ∀ i : Fin N, (Q i).Nonempty)
    (hclosed : ∀ i : Fin N, IsClosed (Q i))
    (hfeas : (⋂ i : Fin N, {x : E | A i x ∈ Q i}).Nonempty) :
    optSet (splitFeasHalfSumObj A Q) = ⋂ i : Fin N, {x : E | A i x ∈ Q i} := by
  rw [← optSet_splitFeasSumObj_eq_iInter hne hclosed hfeas]
  ext x; simp only [mem_optSet_iff, splitFeasHalfSumObj_eq_half_mul_splitFeasSumObj]
  exact ⟨fun h y ↦ by linarith [h y], fun h y ↦ by linarith [h y]⟩
end MultiSplitBasic

section MultiSplitConvex
variable {N : ℕ} {E : Type*} {F : Fin N → Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [∀ i : Fin N, NormedAddCommGroup (F i)]
  [∀ i : Fin N, InnerProductSpace ℝ (F i)] [∀ i : Fin N, CompleteSpace (F i)]
/-- Global convexity of `splitFeasHalfSumObj A Q` for nonempty closed convex `Q i`. -/
theorem convexOn_splitFeasHalfSumObj {A : ∀ i : Fin N, E →L[ℝ] F i}
    {Q : ∀ i : Fin N, Set (F i)} (hne : ∀ i : Fin N, (Q i).Nonempty)
    (hclosed : ∀ i : Fin N, IsClosed (Q i)) (hconv : ∀ i : Fin N, Convex ℝ (Q i)) :
    ConvexOn ℝ Set.univ (splitFeasHalfSumObj A Q) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  simp only [splitFeasHalfSumObj_eq_sum_halfSqInfDist, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  convert (convexOn_halfSqInfDist (hne i) (hclosed i) (hconv i)).2
    (mem_univ (A i u)) (mem_univ (A i v)) ha hb hab using 1
  simp [map_add, map_smul]
/-- Global convexity of `splitFeasSumObj A Q` for nonempty closed convex `Q i`
(`N-LBreI.tex:313`). -/
theorem convexOn_splitFeasSumObj {A : ∀ i : Fin N, E →L[ℝ] F i} {Q : ∀ i : Fin N, Set (F i)}
    (hne : ∀ i : Fin N, (Q i).Nonempty) (hclosed : ∀ i : Fin N, IsClosed (Q i))
    (hconv : ∀ i : Fin N, Convex ℝ (Q i)) : ConvexOn ℝ Set.univ (splitFeasSumObj A Q) := by
  rw [show splitFeasSumObj A Q = (2 : ℝ) • splitFeasHalfSumObj A Q from
    funext fun x ↦ splitFeasSumObj_eq_two_mul_splitFeasHalfSumObj A Q x]
  exact (convexOn_splitFeasHalfSumObj hne hclosed hconv).smul (by norm_num)
end MultiSplitConvex

section MultiSplitHilbert
variable {N : ℕ} {E : Type*} {F : Fin N → Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [CompleteSpace E] [∀ i : Fin N, NormedAddCommGroup (F i)]
  [∀ i : Fin N, InnerProductSpace ℝ (F i)] [∀ i : Fin N, CompleteSpace (F i)]
private lemma hasFDerivAt_splitFeasHalfSumObj {A : ∀ i : Fin N, E →L[ℝ] F i}
    {Q : ∀ i : Fin N, Set (F i)} (hne : ∀ i : Fin N, (Q i).Nonempty)
    (hclosed : ∀ i : Fin N, IsClosed (Q i)) (hconv : ∀ i : Fin N, Convex ℝ (Q i)) (x : E) :
    HasFDerivAt (splitFeasHalfSumObj A Q)
      (innerSL ℝ (∑ i : Fin N, (A i).adjoint (A i x - Optimization.metricProj (Q i) (A i x))))
      x := by
  have hterm (i : Fin N) : HasFDerivAt (fun y : E ↦ halfSqInfDist (Q i) (A i y))
      (innerSL ℝ ((A i).adjoint (A i x - Optimization.metricProj (Q i) (A i x)))) x := by
    refine ((hasFDerivAt_halfSqInfDist (hne i) (hclosed i) (hconv i) (A i x)).comp x
      (A i).hasFDerivAt).congr_fderiv ?_
    ext v; simp [innerSL_apply_apply, ContinuousLinearMap.adjoint_inner_left]
  rw [splitFeasHalfSumObj_def]
  simpa only [map_sum] using
    HasFDerivAt.fun_sum (u := (Finset.univ : Finset (Fin N))) fun i _ ↦ hterm i
/-- Global differentiability of `splitFeasHalfSumObj A Q`. -/
theorem differentiable_splitFeasHalfSumObj {A : ∀ i : Fin N, E →L[ℝ] F i}
    {Q : ∀ i : Fin N, Set (F i)} (hne : ∀ i : Fin N, (Q i).Nonempty)
    (hclosed : ∀ i : Fin N, IsClosed (Q i)) (hconv : ∀ i : Fin N, Convex ℝ (Q i)) :
    Differentiable ℝ (splitFeasHalfSumObj A Q) :=
  fun x ↦ (hasFDerivAt_splitFeasHalfSumObj hne hclosed hconv x).differentiableAt
/-- Gradient formula for `splitFeasHalfSumObj A Q`. -/
theorem gradient_splitFeasHalfSumObj {A : ∀ i : Fin N, E →L[ℝ] F i}
    {Q : ∀ i : Fin N, Set (F i)} (hne : ∀ i : Fin N, (Q i).Nonempty)
    (hclosed : ∀ i : Fin N, IsClosed (Q i)) (hconv : ∀ i : Fin N, Convex ℝ (Q i)) (x : E) :
    gradient (splitFeasHalfSumObj A Q) x =
      ∑ i : Fin N, (A i).adjoint (A i x - Optimization.metricProj (Q i) (A i x)) :=
  (hasGradientAt_iff_hasFDerivAt.mpr
    (hasFDerivAt_splitFeasHalfSumObj hne hclosed hconv x)).gradient
private lemma hasFDerivAt_splitFeasSumObj {A : ∀ i : Fin N, E →L[ℝ] F i}
    {Q : ∀ i : Fin N, Set (F i)} (hne : ∀ i : Fin N, (Q i).Nonempty)
    (hclosed : ∀ i : Fin N, IsClosed (Q i)) (hconv : ∀ i : Fin N, Convex ℝ (Q i)) (x : E) :
    HasFDerivAt (splitFeasSumObj A Q)
      (innerSL ℝ
        (∑ i : Fin N, (2 : ℝ) • (A i).adjoint (A i x - Optimization.metricProj (Q i) (A i x))))
      x := by
  have hd := (hasFDerivAt_splitFeasHalfSumObj (A := A) hne hclosed hconv x).const_smul (2 : ℝ)
  rw [show (2 : ℝ) • splitFeasHalfSumObj A Q = splitFeasSumObj A Q from
    funext fun y ↦ (splitFeasSumObj_eq_two_mul_splitFeasHalfSumObj A Q y).symm] at hd
  exact hd.congr_fderiv (by rw [← Finset.smul_sum, map_smul])
/-- Global differentiability of `splitFeasSumObj A Q`. -/
theorem differentiable_splitFeasSumObj {A : ∀ i : Fin N, E →L[ℝ] F i}
    {Q : ∀ i : Fin N, Set (F i)} (hne : ∀ i : Fin N, (Q i).Nonempty)
    (hclosed : ∀ i : Fin N, IsClosed (Q i)) (hconv : ∀ i : Fin N, Convex ℝ (Q i)) :
    Differentiable ℝ (splitFeasSumObj A Q) :=
  fun x ↦ (hasFDerivAt_splitFeasSumObj hne hclosed hconv x).differentiableAt
/-- Gradient formula `∇f(x) = ∑ i, 2 • A_i† (A_i x - P_{Q_i}(A_i x))`. -/
theorem gradient_splitFeasSumObj {A : ∀ i : Fin N, E →L[ℝ] F i} {Q : ∀ i : Fin N, Set (F i)}
    (hne : ∀ i : Fin N, (Q i).Nonempty) (hclosed : ∀ i : Fin N, IsClosed (Q i))
    (hconv : ∀ i : Fin N, Convex ℝ (Q i)) (x : E) :
    gradient (splitFeasSumObj A Q) x =
      ∑ i : Fin N, (2 : ℝ) • (A i).adjoint (A i x - Optimization.metricProj (Q i) (A i x)) :=
  (hasGradientAt_iff_hasFDerivAt.mpr
    (hasFDerivAt_splitFeasSumObj hne hclosed hconv x)).gradient
/-- `splitFeasHalfSumObj A Q` is `(∑ i, ‖A i‖ ^ 2)`-gradient-Lipschitz when some `A i ≠ 0`. -/
theorem isGradientLipschitz_splitFeasHalfSumObj {A : ∀ i : Fin N, E →L[ℝ] F i}
    {Q : ∀ i : Fin N, Set (F i)} (hne : ∀ i : Fin N, (Q i).Nonempty)
    (hclosed : ∀ i : Fin N, IsClosed (Q i)) (hconv : ∀ i : Fin N, Convex ℝ (Q i))
    (hA : ∃ i : Fin N, A i ≠ 0) :
    IsGradientLipschitz (∑ i : Fin N, ‖A i‖ ^ 2) (splitFeasHalfSumObj A Q) := by
  obtain ⟨i₀, hi₀⟩ := hA
  have hpos : 0 < ∑ i : Fin N, ‖A i‖ ^ 2 := Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
    ⟨i₀, Finset.mem_univ i₀, sq_pos_of_pos (norm_pos_iff.mpr hi₀)⟩
  refine isGradientLipschitz_of_differentiable hpos
    (differentiable_splitFeasHalfSumObj hne hclosed hconv) fun u v ↦ ?_
  rw [gradient_splitFeasHalfSumObj hne hclosed hconv u,
    gradient_splitFeasHalfSumObj hne hclosed hconv v, ← Finset.sum_sub_distrib, Finset.sum_mul]
  exact (norm_sum_le _ _).trans
    (Finset.sum_le_sum fun i _ ↦
      norm_adjoint_sub_metricProj_le (hne i) (hclosed i) (hconv i) (A i) u v)
/-- `splitFeasSumObj A Q` is `(2 * ∑ i, ‖A i‖ ^ 2)`-gradient-Lipschitz (`N-LBreI.tex:313`). -/
theorem isGradientLipschitz_splitFeasSumObj {A : ∀ i : Fin N, E →L[ℝ] F i}
    {Q : ∀ i : Fin N, Set (F i)} (hne : ∀ i : Fin N, (Q i).Nonempty)
    (hclosed : ∀ i : Fin N, IsClosed (Q i)) (hconv : ∀ i : Fin N, Convex ℝ (Q i))
    (hA : ∃ i : Fin N, A i ≠ 0) :
    IsGradientLipschitz (2 * ∑ i : Fin N, ‖A i‖ ^ 2) (splitFeasSumObj A Q) := by
  have hhalf := isGradientLipschitz_splitFeasHalfSumObj hne hclosed hconv hA
  refine isGradientLipschitz_of_differentiable (by linarith [hhalf.pos])
    (differentiable_splitFeasSumObj hne hclosed hconv) fun u v ↦ ?_
  have hgrad (x : E) : gradient (splitFeasSumObj A Q) x =
      (2 : ℝ) • gradient (splitFeasHalfSumObj A Q) x := by
    rw [gradient_splitFeasSumObj hne hclosed hconv x,
      gradient_splitFeasHalfSumObj hne hclosed hconv x, Finset.smul_sum]
  rw [hgrad u, hgrad v, ← smul_sub, norm_smul, Real.norm_of_nonneg (by norm_num), mul_assoc]
  exact mul_le_mul_of_nonneg_left (hhalf.hasLipschitzGrad.lipschitz u v) (by norm_num)
end MultiSplitHilbert

/-! ### Explicit Projection Residuals for Noise Models (`\eqref{11}` and `\eqref{12}`) -/

section L2NoiseProjection
variable {E F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
/-- On `Metric.closedBall bσ σ` (`0 ≤ σ`), `Optimization.metricProj` equals `projClosedBall`. -/
theorem metricProj_closedBall_eq_projClosedBall (bσ : F) {σ : ℝ} (hσ : 0 ≤ σ) (y : F) :
    Optimization.metricProj (Metric.closedBall bσ σ) y = TauCeti.projClosedBall bσ σ y :=
  ((Optimization.eq_metricProj_iff ⟨bσ, Metric.mem_closedBall_self hσ⟩
    Metric.isClosed_closedBall (convex_closedBall bσ σ)).mpr
      ⟨TauCeti.mem_closedBall_projClosedBall hσ y,
        fun _ hz ↦ TauCeti.inner_sub_projClosedBall_nonpos bσ σ y hz⟩).symm
/-- Closed-form `\ell_2`-ball projection residual (`N-LBreI.tex:1000`). -/
theorem sub_metricProj_closedBall_eq (bσ : F) {σ : ℝ} (hσ : 0 ≤ σ) (y : F) :
    y - Optimization.metricProj (Metric.closedBall bσ σ) y =
      max 0 (1 - σ / ‖y - bσ‖) • (y - bσ) := by
  rw [metricProj_closedBall_eq_projClosedBall bσ hσ y]
  by_cases hy : ‖y - bσ‖ ≤ σ
  · rw [TauCeti.projClosedBall_of_norm_sub_le hy, sub_self]
    by_cases h0 : y - bσ = 0
    · rw [h0, smul_zero]
    · rw [max_eq_left (sub_nonpos.mpr ((one_le_div (norm_pos_iff.mpr h0)).mpr hy)), zero_smul]
  · have hlt : σ < ‖y - bσ‖ := not_le.mp hy
    rw [TauCeti.projClosedBall_of_lt_norm_sub hlt,
      max_eq_right (sub_nonneg.mpr ((div_le_one (hσ.trans_lt hlt)).mpr hlt.le)),
      sub_smul, one_smul]; abel
/-- Explicit `\ell_2`-ball residual `\eqref{11}` (`N-LBreI.tex:1000`) for Gaussian noise. -/
theorem splitFeasL2NoiseResidual [NormedAddCommGroup E] [NormedSpace ℝ E] (A : E →L[ℝ] F)
    (bσ : F) {σ : ℝ} (hσ : 0 ≤ σ) (x : E) :
    A x - Optimization.metricProj (Metric.closedBall bσ σ) (A x) =
      max 0 (1 - σ / ‖A x - bσ‖) • (A x - bσ) :=
  sub_metricProj_closedBall_eq bσ hσ (A x)
/-- Gradient of `splitFeasSingleObj (Metric.closedBall bσ σ) A` matching `\eqref{11}`. -/
theorem gradient_splitFeasSingleObj_closedBall [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (A : E →L[ℝ] F) (bσ : F) {σ : ℝ} (hσ : 0 ≤ σ) (x : E) :
    gradient (splitFeasSingleObj (Metric.closedBall bσ σ) A) x =
      A.adjoint (max 0 (1 - σ / ‖A x - bσ‖) • (A x - bσ)) := by
  rw [gradient_splitFeasSingleObj ⟨bσ, Metric.mem_closedBall_self hσ⟩ Metric.isClosed_closedBall
    (convex_closedBall bσ σ) A x, splitFeasL2NoiseResidual A bσ hσ x]
end L2NoiseProjection

section LInfBallBasic
variable {ι : Type*}
/-- Closedness of the `\ell_\infty`-box `{y : EuclideanSpace ℝ ι | ∀ j, |y j - bσ j| ≤ σ}`. -/
theorem isClosed_linfBall (bσ : EuclideanSpace ℝ ι) (σ : ℝ) :
    IsClosed {y : EuclideanSpace ℝ ι | ∀ j : ι, |y j - bσ j| ≤ σ} := by
  rw [show {y : EuclideanSpace ℝ ι | ∀ j : ι, |y j - bσ j| ≤ σ} =
      ⋂ j : ι, {y : EuclideanSpace ℝ ι | |y j - bσ j| ≤ σ} by ext y; simp]
  exact isClosed_iInter fun j ↦ isClosed_le
    ((((continuous_apply j).comp (PiLp.continuous_ofLp 2 (fun _ : ι ↦ ℝ))).sub
      continuous_const).abs) continuous_const
/-- Convexity of the `\ell_\infty`-box `{y : EuclideanSpace ℝ ι | ∀ j, |y j - bσ j| ≤ σ}`. -/
theorem convex_linfBall (bσ : EuclideanSpace ℝ ι) (σ : ℝ) :
    Convex ℝ {y : EuclideanSpace ℝ ι | ∀ j : ι, |y j - bσ j| ≤ σ} := by
  intro u hu v hv a b ha hb hab j
  have hid : (a • u + b • v) j - bσ j = a * (u j - bσ j) + b * (v j - bσ j) := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linarith [show a * bσ j + b * bσ j = bσ j by rw [← add_mul, hab, one_mul]]
  rw [hid]; refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  nlinarith [hu j, hv j, abs_nonneg (u j - bσ j), abs_nonneg (v j - bσ j)]
/-- Nonemptiness of the `\ell_\infty`-box when `0 ≤ σ`. -/
theorem nonempty_linfBall (bσ : EuclideanSpace ℝ ι) {σ : ℝ} (hσ : 0 ≤ σ) :
    {y : EuclideanSpace ℝ ι | ∀ j : ι, |y j - bσ j| ≤ σ}.Nonempty :=
  ⟨bσ, fun j ↦ by simpa [sub_self, abs_zero] using hσ⟩
end LInfBallBasic

section LInfNoiseProjection
variable {ι : Type*} [Fintype ι]
/-- Closed-form `\ell_\infty`-box projection residual (`N-LBreI.tex:1027`). -/
theorem sub_metricProj_linfBall_eq (bσ : EuclideanSpace ℝ ι) {σ : ℝ} (hσ : 0 ≤ σ)
    (y : EuclideanSpace ℝ ι) :
    y - Optimization.metricProj {y : EuclideanSpace ℝ ι | ∀ j : ι, |y j - bσ j| ≤ σ} y =
      EuclideanSpace.softThreshold σ (y - bσ) := by
  let Q : Set (EuclideanSpace ℝ ι) := {y : EuclideanSpace ℝ ι | ∀ j : ι, |y j - bσ j| ≤ σ}
  let p : EuclideanSpace ℝ ι := y - EuclideanSpace.softThreshold σ (y - bσ)
  suffices hp : p = Optimization.metricProj Q y by rw [← hp]; dsimp only [p]; abel
  rw [Optimization.eq_metricProj_iff (nonempty_linfBall bσ hσ) (isClosed_linfBall bσ σ)
    (convex_linfBall bσ σ)]
  refine ⟨fun j ↦ ?_, fun z hz ↦ ?_⟩
  · have hcoord : p j - bσ j = -(Real.softThreshold σ (y j - bσ j) - (y j - bσ j)) := by
      simp only [p, PiLp.sub_apply, EuclideanSpace.softThreshold_apply]; ring
    rw [hcoord, abs_neg]; exact Real.abs_softThreshold_sub_self_le hσ (y j - bσ j)
  · rw [PiLp.inner_apply]; refine Finset.sum_nonpos fun j _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial, p, PiLp.sub_apply,
      EuclideanSpace.softThreshold_apply]
    have hmul : (z j - (y j - Real.softThreshold σ (y j - bσ j))) *
        Real.softThreshold σ (y j - bσ j) ≤ 0 := by
      have hzb := abs_le.mp (hz j)
      rcases le_or_gt |y j - bσ j| σ with habs | habs
      · rw [Real.softThreshold_of_abs_le habs, mul_zero]
      · rcases lt_abs.mp habs with hhi | hlo
        · rw [Real.softThreshold_of_ge hσ hhi.le]
          exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
        · rw [Real.softThreshold_of_le_neg hσ (by linarith)]
          exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    linarith
/-- Explicit `\ell_\infty`-box residual `\eqref{12}` (`N-LBreI.tex:1027`) for uniform noise. -/
theorem splitFeasLInfNoiseResidual {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E →L[ℝ] EuclideanSpace ℝ ι) (bσ : EuclideanSpace ℝ ι) {σ : ℝ} (hσ : 0 ≤ σ) (x : E) :
    A x - Optimization.metricProj
        {y : EuclideanSpace ℝ ι | ∀ j : ι, |y j - bσ j| ≤ σ} (A x) =
      EuclideanSpace.softThreshold σ (A x - bσ) :=
  sub_metricProj_linfBall_eq bσ hσ (A x)
/-- Gradient of `splitFeasSingleObj {y | ∀ j, |y j - bσ j| ≤ σ} A` matching `\eqref{12}`. -/
theorem gradient_splitFeasSingleObj_linfBall {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (A : E →L[ℝ] EuclideanSpace ℝ ι)
    (bσ : EuclideanSpace ℝ ι) {σ : ℝ} (hσ : 0 ≤ σ) (x : E) :
    gradient (splitFeasSingleObj {y : EuclideanSpace ℝ ι | ∀ j : ι, |y j - bσ j| ≤ σ} A) x =
      A.adjoint (EuclideanSpace.softThreshold σ (A x - bσ)) := by
  rw [gradient_splitFeasSingleObj (nonempty_linfBall bσ hσ) (isClosed_linfBall bσ σ)
    (convex_linfBall bσ σ) A x, splitFeasLInfNoiseResidual A bσ hσ x]
end LInfNoiseProjection

/-! ### Non-Optimality Counterexample Even When `A` Is Surjective -/

section SurjectiveNonOptimality
private lemma inner_fin2 (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]; ring
/-- Negative answer to optimal-solution convergence for `\eqref{pro:bil:fea}` even when `A` is
surjective (`N-LBreI.tex:675, 1007`): in `ℝ²` with `A = id`, `ω(y) = (1 / 2) * ‖y‖^2`,
`Q = {y | 1 ≤ y 0 ∧ 3 ≤ y 0 + y 1}`, `t_k = 1`, and `x_0 = x*_0 = (0, 1)`, Algorithm `\ref{ITS}`
converges to `(1, 2) ∈ optSet f`, whereas `bilevelSol ω f = (3 / 2, 3 / 2) ≠ (1, 2)`. -/
theorem exists_surjective_splitFeas_not_tendsto_bilevelSol :
    let E := EuclideanSpace ℝ (Fin 2)
    let A : E →L[ℝ] E := ContinuousLinearMap.id ℝ E
    let ω : E → ℝ := fun y ↦ (1 / 2) * ‖y‖ ^ 2
    let Q : Set E := {y | 1 ≤ y 0 ∧ 3 ≤ y 0 + y 1}
    let f : E → ℝ := splitFeasSingleObj Q A
    let t : ℕ → ℝ := fun _ ↦ 1
    let x : ℕ → E := fun k ↦
      if k = 0 then WithLp.toLp 2 ![(0 : ℝ), 1] else WithLp.toLp 2 ![(1 : ℝ), 2]
    let xStar : ℕ → E := x
    let xLim : E := WithLp.toLp 2 ![(1 : ℝ), 2]
    Function.Surjective A ∧ A ≠ 0 ∧ Q.Nonempty ∧ IsClosed Q ∧ Convex ℝ Q ∧
      StrongConvexOn Set.univ 1 ω ∧ ConvexOn ℝ Set.univ f ∧ IsGradientLipschitz 1 f ∧
      (optSet f).Nonempty ∧ IsCutProjectSeq ω f t x xStar ∧
      IsExactDualStepSeq ω 1 f t x xStar ∧ (∀ k : ℕ, t k ∈ Set.Ioo 0 (2 * (1 : ℝ) / 1)) ∧
      xStar 0 ∈ Set.range A.adjoint ∧
      xLim ∈ optSet f ∧ Tendsto x atTop (𝓝 xLim) ∧
      bilevelSol ω f = WithLp.toLp 2 ![(3 / 2 : ℝ), 3 / 2] ∧
      xLim ≠ bilevelSol ω f ∧ ¬ Tendsto x atTop (𝓝 (bilevelSol ω f)) := by
  intro E A ω Q f t x xStar xLim
  have hAne : A ≠ 0 := fun h0 ↦ by
    have hev : A (WithLp.toLp 2 ![(1 : ℝ), 0]) = 0 := by rw [h0, zero_apply]
    have hc : (WithLp.toLp 2 ![(1 : ℝ), 0] : E) 0 = (0 : E) 0 := congr_arg (fun v : E ↦ v 0) hev
    simp at hc
  have hxLim_mem : xLim ∈ Q := by change (1 : ℝ) ≤ 1 ∧ 3 ≤ 1 + 2; norm_num
  have hQne : Q.Nonempty := ⟨xLim, hxLim_mem⟩
  have hQcl : IsClosed Q := by
    have h0 : IsClosed {y : E | (1 : ℝ) ≤ y 0} :=
      isClosed_le continuous_const ((continuous_apply 0).comp (PiLp.continuous_ofLp 2 _))
    have h1 : IsClosed {y : E | (3 : ℝ) ≤ y 0 + y 1} := isClosed_le continuous_const
      (((continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)).add
        ((continuous_apply 1).comp (PiLp.continuous_ofLp 2 _)))
    simpa only [Q, ofPred_and] using h0.inter h1
  have hQconv : Convex ℝ Q := fun u hu v hv a b ha hb hab ↦ ⟨by
    change 1 ≤ a * u 0 + b * v 0; nlinarith [hu.1, hv.1], by
    change 3 ≤ (a * u 0 + b * v 0) + (a * u 1 + b * v 1); nlinarith [hu.2, hv.2]⟩
  have hω_hd (y : E) : HasFDerivAt ω (innerSL ℝ y) y := by
    rw [show ω = fun z : E ↦ ‖z‖ ^ 2 / 2 from funext fun z ↦ by simp [ω]; ring]
    exact (TauCeti.hasLipschitzGrad_half_norm_sq (E := E)).hasFDerivAt y
  have hω_grad (y : E) : gradient ω y = y :=
    (hasGradientAt_iff_hasFDerivAt.mpr (hω_hd y)).gradient
  have hsq (u v : E) : ‖u‖ ^ 2 = ‖v‖ ^ 2 + 2 * ⟪v, u - v⟫_ℝ + ‖u - v‖ ^ 2 := by
    conv_lhs => rw [show u = v + (u - v) by abel]
    exact norm_add_sq_real v (u - v)
  have hω_sc : StrongConvexOn Set.univ 1 ω :=
    strongConvexOn_of_forall_add_inner_add_half_le (fun y ↦ (hω_hd y).differentiableAt)
      fun u v ↦ by rw [hω_grad v]; simp only [ω]; linarith [hsq u v]
  have hω_sub (y : E) : y ∈ bregmanSubdiff ω y := mem_bregmanSubdiff_iff.mpr fun v ↦ by
    simp only [ω]; linarith [hsq v y, sq_nonneg ‖v - y‖]
  have hconj_grad (y : E) : gradient (fenchelConj ω) y = y :=
    (eq_gradient_fenchelConj_of_mem_bregmanSubdiff one_pos hω_sc (hω_sub y)).symm
  have hf_conv : ConvexOn ℝ Set.univ f := convexOn_splitFeasSingleObj hQne hQcl hQconv A
  have hf_lip : IsGradientLipschitz 1 f := by
    have h := isGradientLipschitz_splitFeasSingleObj hQne hQcl hQconv hAne
    rwa [show ‖A‖ = 1 from ContinuousLinearMap.norm_id, one_pow] at h
  have hopt_eq : optSet f = Q := by
    simpa [f, A, preimage_id] using
      optSet_splitFeasSingleObj_eq_preimage hQne hQcl (A := A) ⟨xLim, hxLim_mem⟩
  have hx0_mem : x 0 = WithLp.toLp 2 ![(0 : ℝ), 1] := rfl
  have hproj0 : Optimization.metricProj Q (x 0) = xLim := by
    symm; rw [Optimization.eq_metricProj_iff hQne hQcl hQconv]
    refine ⟨hxLim_mem, fun z hz ↦ ?_⟩
    rw [inner_fin2]; change (0 - 1) * (z 0 - 1) + (1 - 2) * (z 1 - 2) ≤ 0; linarith [hz.2]
  have hgrad0 : gradient f (x 0) = WithLp.toLp 2 ![(-1 : ℝ), -1] := by
    rw [show f = splitFeasSingleObj Q A from rfl,
      gradient_splitFeasSingleObj hQne hQcl hQconv A (x 0)]
    simp only [A, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply, hproj0]
    ext i; rw [PiLp.sub_apply]; fin_cases i <;> (rw [hx0_mem]; dsimp [xLim]; norm_num)
  have hgrad_succ (k : ℕ) : gradient f (x (k + 1)) = 0 := by
    rw [show f = splitFeasSingleObj Q A from rfl,
      gradient_splitFeasSingleObj hQne hQcl hQconv A (x (k + 1))]
    have hxk : x (k + 1) = xLim := by simp [x, xLim]
    simp only [A, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply, hxk,
      Optimization.metricProj_eq_self hxLim_mem, sub_self, map_zero]
  have hdual_step (k : ℕ) : xStar (k + 1) = xStar k - t k • gradient f (x k) := by
    cases k with
    | zero =>
      rw [hgrad0]; ext i; rw [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      fin_cases i <;> (dsimp [xStar, x, t]; norm_num)
    | succ k => rw [hgrad_succ k, smul_zero, sub_zero]; simp [xStar, x]
  have hseq : IsCutProjectSeq ω f t x xStar :=
    ⟨hω_sub (x 0), fun k ↦ ⟨by rw [← hdual_step k, hconj_grad], hdual_step k⟩⟩
  have hdual_sol : IsExactDualStepSeq ω 1 f t x xStar := by
    intro k; rw [isDualSol_iff_deriv_eq_zero one_pos hω_sc 1 f (x k) (xStar k) (t k)]
    refine ⟨by norm_num [t], ?_⟩; rw [← hdual_step k, hconj_grad, dualBeta_apply]
    cases k with
    | zero =>
      rw [hgrad0, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, inner_fin2, inner_fin2]
      have hxS1 : xStar (0 + 1) = xLim := rfl
      rw [hxS1, hx0_mem]; dsimp [xLim]; norm_num
    | succ k => rw [hgrad_succ k, inner_zero_left, inner_zero_left, norm_zero]; norm_num
  have hx_tend : Tendsto x atTop (𝓝 xLim) :=
    (tendsto_add_atTop_iff_nat 1).mp (by simp [x, xLim])
  let xBar : E := WithLp.toLp 2 ![(3 / 2 : ℝ), 3 / 2]
  have hxBar_mem : xBar ∈ optSet f := by
    rw [hopt_eq]; change (1 : ℝ) ≤ 3 / 2 ∧ 3 ≤ 3 / 2 + 3 / 2; norm_num
  have hxBar_isMin : IsMinOn ω (optSet f) xBar := fun y hy ↦ by
    change ω xBar ≤ ω y; rw [hopt_eq] at hy; dsimp only [ω, E]
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    have hxB0 : xBar 0 = 3 / 2 := rfl; have hxB1 : xBar 1 = 3 / 2 := rfl
    rw [hxB0, hxB1]; nlinarith [sq_nonneg (y 0 - y 1), sq_nonneg (y 0 + y 1 - 3), hy.2]
  have hbilevel : bilevelSol ω f = xBar :=
    ((eq_bilevelSol_iff one_pos hω_sc hf_conv ⟨xLim, hopt_eq ▸ hxLim_mem⟩).mpr
      ⟨hxBar_mem, hxBar_isMin⟩).symm
  have hne_lim : xLim ≠ bilevelSol ω f := by
    rw [hbilevel]; intro heq; have h0 := congr_arg (fun v : E ↦ v 0) heq
    change (1 : ℝ) = 3 / 2 at h0; norm_num at h0
  refine ⟨Function.surjective_id, hAne, hQne, hQcl, hQconv, hω_sc, hf_conv, hf_lip,
    ⟨xLim, hopt_eq ▸ hxLim_mem⟩, hseq, hdual_sol, fun _ ↦ ⟨by norm_num [t], by norm_num [t]⟩,
    ⟨xStar 0, by rw [ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply]⟩,
    hopt_eq ▸ hxLim_mem, hx_tend, hbilevel, hne_lim,
    fun hbad ↦ hne_lim (tendsto_nhds_unique hx_tend hbad)⟩
end SurjectiveNonOptimality

end Papers.arxiv_2404_09776
