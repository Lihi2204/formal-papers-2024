module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Reinhard Hansen, Chen Tong,
   "Convolution-t Distributions", arXiv:2404.00864 (v1), https://arxiv.org/abs/2404.00864v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Papers.arxiv_2404_00864.FisherMomentsBase
public import Papers.arxiv_2404_00864.FisherMomentsCluster
public import Papers.arxiv_2404_00864.ScoreHessian

import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Fisher Information Matrix Blocks and Base Cluster Moment Identities

Supporting module for Section 3.2 (`thm:ExpecScoreHess`, `Convolt.tex` lines 1019–1063 and
Appendix lines 2263–2600) of Hansen and Tong (2024, `arXiv:2404.00864v1`) under standard
Lean axioms: operator-norm Fréchet derivative composition helpers bridging `ScoreHessian` with
the closed-form Fisher blocks (`FisherMomentsBase`) and base moments (`FisherMomentsCluster`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal RealInnerProductSpace Matrix Kronecker BigOperators

namespace Papers.arxiv_2404_00864

section OperatorNormBridge

open scoped Matrix.Norms.Operator

theorem hasFDerivAt_convTLogLik_xi_comp
    {E κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Fintype κ] [DecidableEq κ] (ι : κ → Type*) [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)]
    (μ : EuclideanSpace ℝ ((k : κ) × ι k))
    (g : E →ₗ[ℝ] Matrix ((k : κ) × ι k) ((k : κ) × ι k) ℝ) {x₀ : E}
    (hΞ : (g x₀).det ≠ 0) {ν : κ → ℝ} (hν : ∀ k, 0 < ν k)
    (y : EuclideanSpace ℝ ((k : κ) × ι k)) :
    HasFDerivAt (fun x => convTLogLik ι μ (g x) ν y)
      ((frobInnerCLM (scoreXi ι μ (g x₀) ν y)).comp (LinearMap.toContinuousLinearMap g)) x₀ := by
  let G : E →L[ℝ] Matrix ((k : κ) × ι k) ((k : κ) × ι k) ℝ :=
    LinearMap.toContinuousLinearMap g
  exact (hasFDerivAt_convTLogLik_xi ι μ hΞ hν y).comp x₀ (G.hasFDerivAt (x := x₀))

theorem hasFDerivAt_scoreMu_xi_comp
    {E κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Fintype κ] [DecidableEq κ] (ι : κ → Type*) [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)]
    (μ : EuclideanSpace ℝ ((k : κ) × ι k))
    (g : E →ₗ[ℝ] Matrix ((k : κ) × ι k) ((k : κ) × ι k) ℝ) {x₀ : E}
    (hΞ : (g x₀).det ≠ 0) {ν : κ → ℝ} (hν : ∀ k, 0 < ν k)
    (y : EuclideanSpace ℝ ((k : κ) × ι k)) :
    HasFDerivAt (fun x => scoreMu ι μ (g x) ν y)
      ((hessMuXiCLM ι μ (g x₀) ν y).comp (LinearMap.toContinuousLinearMap g)) x₀ := by
  let G : E →L[ℝ] Matrix ((k : κ) × ι k) ((k : κ) × ι k) ℝ :=
    LinearMap.toContinuousLinearMap g
  exact (hasFDerivAt_scoreMu_xi ι μ hΞ hν y).comp x₀ (G.hasFDerivAt (x := x₀))

theorem hasFDerivAt_vec_scoreXi_xi_comp
    {E κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Fintype κ] [DecidableEq κ] (ι : κ → Type*) [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)]
    (μ : EuclideanSpace ℝ ((k : κ) × ι k))
    (g : E →ₗ[ℝ] Matrix ((k : κ) × ι k) ((k : κ) × ι k) ℝ) {x₀ : E}
    (hΞ : (g x₀).det ≠ 0) {ν : κ → ℝ} (hν : ∀ k, 0 < ν k)
    (y : EuclideanSpace ℝ ((k : κ) × ι k)) :
    HasFDerivAt (fun x => (scoreXi ι μ (g x) ν y).vec)
      (LinearMap.toContinuousLinearMap
        (((Matrix.vecLinearEquiv ℝ ((k : κ) × ι k) ((k : κ) × ι k)).toLinearMap.comp
          (hessXiXiCLM ι μ (g x₀) ν y).toLinearMap).comp g)) x₀ := by
  let G : E →L[ℝ] Matrix ((k : κ) × ι k) ((k : κ) × ι k) ℝ :=
    LinearMap.toContinuousLinearMap g
  let V : Matrix ((k : κ) × ι k) ((k : κ) × ι k) ℝ →L[ℝ]
      (((k : κ) × ι k) × ((k : κ) × ι k) → ℝ) :=
    LinearMap.toContinuousLinearMap
      (Matrix.vecLinearEquiv ℝ ((k : κ) × ι k) ((k : κ) × ι k)).toLinearMap
  have h := (V.hasFDerivAt.comp (g x₀) (hasFDerivAt_scoreXi_xi ι μ hΞ hν y)).comp
    x₀ (G.hasFDerivAt (x := x₀))
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)).congr_fderiv ?_
  · simp [V, Matrix.coe_vecLinearEquiv]
  · ext d; rfl

end OperatorNormBridge

end Papers.arxiv_2404_00864
