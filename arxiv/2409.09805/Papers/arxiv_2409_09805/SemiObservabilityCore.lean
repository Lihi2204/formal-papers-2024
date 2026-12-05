module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radu Precup, Andrei Stan, "On equilibrium
   in control problems with applications to evolution systems", arXiv:2409.09805 (v1),
   https://arxiv.org/abs/2409.09805v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_09805.MatricesFixedPoint
public import Papers.arxiv_2409_09805.EvolutionBielecki

import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import Mathlib.Tactic.Module
import Mathlib.Topology.MetricSpace.Lipschitz
import TauCeti.Analysis.Convex.SchauderFixedPoint
import TauCeti.Analysis.Semigroups.Identity

/-!
# Semi-Observability Core: Operators, Matrix, and Perov Existence

This module formalizes Sections 4.1--4.2 (*Fixed-point formulation* and *Perov existence and
uniqueness*) of Radu Precup and Andrei Stan, *On equilibrium in control problems with applications
to evolution systems* (`arXiv:2409.09805v1`), together with the common growth and compactness
estimates used across Section 4, under standard Lean axioms:

1. **Fixed-point formulation (`semiObsOp₁`, `semiObsOp₂`) and equivalence (Section 4.1)**: coupled
   operators `semiObsOp₁` and `semiObsOp₂` on `C(Set.Icc (0 : ℝ) T, X)` encoding the known initial
   state `y(0) = β` and the proportional controllability condition, the algebraic factorization
   `semiObsOp₁_eq_semigroupOrbit_add_duhamelIcc`, and the fixed-point equivalence
   `isFixedPt_semiObsOp_iff_isMutualControlMildSolution`.
2. **Contraction matrix `semiObsMatrix` and Perov uniqueness (Section 4.2)**: the `2 × 2` Bielecki
   contraction matrix `semiObsMatrix` (matching `bieleckiParamMatrix`) and Theorem 4.2
   (`existsUnique_mutualControlMildSolution_semiObservability`) establishing unique solvability on
   `C(Set.Icc (0 : ℝ) T, X) × {y | y(0) = β}`.
3. **Localization constants and shared growth/compactness estimates**: repaired constants
   `semiObsConst₁`, `semiObsConst₂`, `semiObsConst₁_def`, `semiObsConst₂_def`,
   `semiObsConst₁Literal`, `semiObsConst₁Literal_def`, norm/Bielecki growth bounds
   (`norm_semiObsOp₁_le`, `bieleckiNorm_semiObsOp₂_le`), continuity, and compactness of the
   Duhamel/orbit images (`isCompact_closure_image_semiObsOp₁`,
   `isCompact_closure_image_semiObsOp₂`).

## Main declarations

* `Papers.arxiv_2409_09805.semiObsOp₁`, `Papers.arxiv_2409_09805.semiObsOp₂`,
  `Papers.arxiv_2409_09805.semiObsOp₁_eq_semigroupOrbit_add_duhamelIcc`,
  `Papers.arxiv_2409_09805.isFixedPt_semiObsOp_iff_isMutualControlMildSolution`,
  `Papers.arxiv_2409_09805.isFixedPt_semiObsOp_iff_isMutualControlMildSolution_of_pos`.
* `Papers.arxiv_2409_09805.semiObsMatrix`, `Papers.arxiv_2409_09805.semiObsMatrix_nonneg`,
  `Papers.arxiv_2409_09805.semiObsMatrix_eq_bieleckiParamMatrix`,
  `Papers.arxiv_2409_09805.existsUnique_mutualControlMildSolution_semiObservability`.
* `Papers.arxiv_2409_09805.semiObsConst₁`, `Papers.arxiv_2409_09805.semiObsConst₂`,
  `Papers.arxiv_2409_09805.semiObsConst₁Literal`.

## Source correspondence

From `main.tex` (`arXiv:2409.09805v1`, Section 4, lines 735--995):

* Section 4.1 (lines 759--818, equations `(4.1)`--`(4.5)` and Lemma 4.1):
  `semiObsOp₁`, `semiObsOp₂`, `semiObsOp₁_eq_semigroupOrbit_add_duhamelIcc`,
  `isFixedPt_semiObsOp_iff_isMutualControlMildSolution`,
  `isFixedPt_semiObsOp_iff_isMutualControlMildSolution_of_pos`.
* Section 4.2 (lines 820--927, Theorem 4.2 `\label{t31}`):
  `semiObsMatrix`, `semiObsMatrix_eq_bieleckiParamMatrix`,
  `existsUnique_mutualControlMildSolution_semiObservability`.
* Section 4.3 constants (lines 989--992):
  `semiObsConst₁`, `semiObsConst₂`, `semiObsConst₁Literal`.

## Formalization Notes

* **Section 4.3, constant `C₁`** (`arXiv:2409.09805v1`, lines 990--991): integrating the constant
  affine growth term `a₁₃` over `[0, T]` in lines 976--978 yields `C_A (1 + 1 / a) T a₁₃`
  (`semiObsConst₁`) rather than the unscaled `C_A (1 + 1 / a) a₁₃` (`semiObsConst₁Literal`); see
  `counterexample_remark44_literal_C1` in `SemiObservability.lean` and
  `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2409_09805

open Filter MeasureTheory Metric Set Topology
open scoped NNReal

/-! ### 1. Semi-observability fixed-point operators and equivalence -/

section SemiObsOperators

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

private def semiObsInnerVec (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) {T : ℝ}
    (hT : 0 ≤ T) (a b k : ℝ) (F G : X → X → X)
    (hF : Continuous (Function.uncurry F)) (hG : Continuous (Function.uncurry G))
    (β : X) (x y : C(Set.Icc (0 : ℝ) T, X)) : X :=
  (1 / a) • S.realOperator T (x (iccZero hT) - k • β) + (k * (b / a)) • β +
    (1 / a) • duhamelIcc S hT
      (pairCompContinuousMap F hF x y - k • pairCompContinuousMap G hG x y) (iccEnd hT)

/-- First semi-observability fixed-point operator on `C(Set.Icc (0 : ℝ) T, X)` for a known initial
state `y(0) = β`, defined as the sum of the shifted semigroup orbit of the inferred initial state
and the Duhamel integral of `F(x, y)`. -/
noncomputable def semiObsOp₁ (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) {T : ℝ}
    (hT : 0 ≤ T) (a b k : ℝ) (F G : X → X → X)
    (hF : Continuous (Function.uncurry F)) (hG : Continuous (Function.uncurry G))
    (β : X) (x y : C(Set.Icc (0 : ℝ) T, X)) : C(Set.Icc (0 : ℝ) T, X) :=
  semigroupOrbit S T (semiObsInnerVec S hT a b k F G hF hG β x y) +
    duhamelIcc S hT (pairCompContinuousMap F hF x y)

/-- Definitional expansion of `semiObsOp₁`. -/
theorem semiObsOp₁_def (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) {T : ℝ}
    (hT : 0 ≤ T) (a b k : ℝ) (F G : X → X → X)
    (hF : Continuous (Function.uncurry F)) (hG : Continuous (Function.uncurry G))
    (β : X) (x y : C(Set.Icc (0 : ℝ) T, X)) :
    semiObsOp₁ S hT a b k F G hF hG β x y =
      semigroupOrbit S T ((1 / a) • S.realOperator T (x (iccZero hT) - k • β) +
        (k * (b / a)) • β + (1 / a) • duhamelIcc S hT
          (pairCompContinuousMap F hF x y - k • pairCompContinuousMap G hG x y) (iccEnd hT)) +
        duhamelIcc S hT (pairCompContinuousMap F hF x y) := by
  rfl

/-- Equivalence between `semiObsOp₁` and its factored `semigroupOrbit + duhamelIcc` form. -/
theorem semiObsOp₁_eq_semigroupOrbit_add_duhamelIcc
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) {T : ℝ} (hT : 0 ≤ T)
    (a b k : ℝ) (F G : X → X → X)
    (hF : Continuous (Function.uncurry F)) (hG : Continuous (Function.uncurry G))
    (β : X) (x y : C(Set.Icc (0 : ℝ) T, X)) :
    semiObsOp₁ S hT a b k F G hF hG β x y =
      semigroupOrbit S T ((1 / a) • S.realOperator T (x (iccZero hT) - k • β) +
        (k * (b / a)) • β + (1 / a) • duhamelIcc S hT
          (pairCompContinuousMap F hF x y - k • pairCompContinuousMap G hG x y) (iccEnd hT)) +
        duhamelIcc S hT (pairCompContinuousMap F hF x y) := by
  rfl

/-- Pointwise evaluation of `semiObsOp₁` in the single-semigroup `S(t + T)` and `S(t + T - s)`
integral form. -/
@[simp, grind =]
theorem semiObsOp₁_apply (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) {T : ℝ}
    (hT : 0 ≤ T) (a b k : ℝ) (F G : X → X → X)
    (hF : Continuous (Function.uncurry F)) (hG : Continuous (Function.uncurry G))
    (β : X) (x y : C(Set.Icc (0 : ℝ) T, X)) (t : Set.Icc (0 : ℝ) T) :
    semiObsOp₁ S hT a b k F G hF hG β x y t =
      (1 / a) • S.realOperator ((t : ℝ) + T) (x (iccZero hT) - k • β) +
        (k * (b / a)) • S.realOperator (t : ℝ) β +
        duhamelIcc S hT (pairCompContinuousMap F hF x y) t +
        (1 / a) • ∫ s in (0 : ℝ)..T, S.realOperator ((t : ℝ) + T - s)
          ((pairCompContinuousMap F hF x y - k • pairCompContinuousMap G hG x y)
            (Set.projIcc 0 T hT s)) := by
  rw [semiObsOp₁_def, ContinuousMap.add_apply, semigroupOrbit_apply]
  simp only [map_add, map_smul, S.realOperator_add_apply (t : ℝ) T t.2.1 hT,
    realOperator_duhamelIcc_iccEnd S hT _ t.2.1]
  abel

/-- Evaluation of `semiObsOp₁` at the initial endpoint `iccZero hT`. -/
theorem semiObsOp₁_iccZero (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) {T : ℝ}
    (hT : 0 ≤ T) (a b k : ℝ) (F G : X → X → X)
    (hF : Continuous (Function.uncurry F)) (hG : Continuous (Function.uncurry G))
    (β : X) (x y : C(Set.Icc (0 : ℝ) T, X)) :
    semiObsOp₁ S hT a b k F G hF hG β x y (iccZero hT) =
      (1 / a) • S.realOperator T (x (iccZero hT) - k • β) + (k * (b / a)) • β +
        (1 / a) • duhamelIcc S hT
          (pairCompContinuousMap F hF x y - k • pairCompContinuousMap G hG x y) (iccEnd hT) := by
  rw [semiObsOp₁_def, ContinuousMap.add_apply, semigroupOrbit_iccZero, duhamelIcc_iccZero,
    add_zero]

/-- Second semi-observability fixed-point operator on `C(Set.Icc (0 : ℝ) T, X)` with prescribed
initial value `β`. -/
noncomputable def semiObsOp₂ (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) {T : ℝ}
    (hT : 0 ≤ T) (G : X → X → X) (hG : Continuous (Function.uncurry G))
    (β : X) (x y : C(Set.Icc (0 : ℝ) T, X)) : C(Set.Icc (0 : ℝ) T, X) :=
  semigroupOrbit S T β + duhamelIcc S hT (pairCompContinuousMap G hG x y)

/-- Definitional expansion of `semiObsOp₂`. -/
theorem semiObsOp₂_def (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) {T : ℝ}
    (hT : 0 ≤ T) (G : X → X → X) (hG : Continuous (Function.uncurry G))
    (β : X) (x y : C(Set.Icc (0 : ℝ) T, X)) :
    semiObsOp₂ S hT G hG β x y =
      semigroupOrbit S T β + duhamelIcc S hT (pairCompContinuousMap G hG x y) := by
  rfl

/-- Pointwise evaluation of `semiObsOp₂`. -/
@[simp, grind =]
theorem semiObsOp₂_apply (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) {T : ℝ}
    (hT : 0 ≤ T) (G : X → X → X) (hG : Continuous (Function.uncurry G))
    (β : X) (x y : C(Set.Icc (0 : ℝ) T, X)) (t : Set.Icc (0 : ℝ) T) :
    semiObsOp₂ S hT G hG β x y t =
      S.realOperator (t : ℝ) β + duhamelIcc S hT (pairCompContinuousMap G hG x y) t := by
  rw [semiObsOp₂_def, ContinuousMap.add_apply, semigroupOrbit_apply]

/-- Evaluation of `semiObsOp₂` at the initial endpoint `iccZero hT`. -/
theorem semiObsOp₂_iccZero (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) {T : ℝ}
    (hT : 0 ≤ T) (G : X → X → X) (hG : Continuous (Function.uncurry G))
    (β : X) (x y : C(Set.Icc (0 : ℝ) T, X)) :
    semiObsOp₂ S hT G hG β x y (iccZero hT) = β := by
  rw [semiObsOp₂_def, ContinuousMap.add_apply, semigroupOrbit_iccZero, duhamelIcc_iccZero,
    add_zero]

/-- Equivalence between fixed points `(x, y)` of `(semiObsOp₁, semiObsOp₂)` and mild solutions of
the mutual control problem satisfying `y (iccZero hT) = β`, for `0 ≤ T` and `a ≠ 0`. -/
theorem isFixedPt_semiObsOp_iff_isMutualControlMildSolution
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) {T : ℝ} (hT : 0 ≤ T)
    {a b k : ℝ} (ha : a ≠ 0) {F G : X → X → X}
    (hF : Continuous (Function.uncurry F)) (hG : Continuous (Function.uncurry G))
    (β : X) (x y : C(Set.Icc (0 : ℝ) T, X)) :
    (x = semiObsOp₁ S hT a b k F G hF hG β x y ∧ y = semiObsOp₂ S hT G hG β x y) ↔
      IsMutualControlMildSolution S hT a b k F G x y ∧ y (iccZero hT) = β := by
  rw [isMutualControlMildSolution_iff_duhamelIcc hT hF hG]
  let x₀ : X := x (iccZero hT)
  let wF : C(Set.Icc (0 : ℝ) T, X) := pairCompContinuousMap F hF x y
  let wG : C(Set.Icc (0 : ℝ) T, X) := pairCompContinuousMap G hG x y
  let IF : X := duhamelIcc S hT wF (iccEnd hT)
  let IG : X := duhamelIcc S hT wG (iccEnd hT)
  have hIFG : duhamelIcc S hT (wF - k • wG) (iccEnd hT) = IF - k • IG := by
    rw [duhamelIcc_sub, duhamelIcc_smul, ContinuousMap.sub_apply, ContinuousMap.smul_apply]
  constructor
  · rintro ⟨hx, hy⟩
    have hy0 : y (iccZero hT) = β := by
      have h0 := DFunLike.congr_fun hy (iccZero hT)
      rwa [semiObsOp₂_iccZero] at h0
    have hy_mild : y = semigroupOrbit S T (y (iccZero hT)) + duhamelIcc S hT wG := by
      rw [hy0]; exact hy
    have hx0 : x₀ = (1 / a) • S.realOperator T (x₀ - k • β) + (k * (b / a)) • β +
        (1 / a) • (IF - k • IG) := by
      have h0 := DFunLike.congr_fun hx (iccZero hT)
      rw [semiObsOp₁_iccZero, hIFG] at h0
      exact h0
    have hx_mild : x = semigroupOrbit S T x₀ + duhamelIcc S hT wF := by
      rw [semiObsOp₁_eq_semigroupOrbit_add_duhamelIcc, hIFG, ← hx0] at hx
      exact hx
    refine ⟨⟨hx_mild, hy_mild, ?_⟩, hy0⟩
    have hxT : x (iccEnd hT) = S.realOperator T x₀ + IF := by
      have hT_eval := DFunLike.congr_fun hx_mild (iccEnd hT)
      simpa only [ContinuousMap.add_apply, semigroupOrbit_apply, coe_iccEnd] using hT_eval
    have hyT : y (iccEnd hT) = S.realOperator T β + IG := by
      have hT_eval := DFunLike.congr_fun hy (iccEnd hT)
      simpa only [semiObsOp₂_apply, coe_iccEnd] using hT_eval
    have hax0 : a • x₀ = S.realOperator T (x₀ - k • β) + (k * b) • β + (IF - k • IG) := by
      calc a • x₀
          = (a * (1 / a)) • S.realOperator T (x₀ - k • β) + (a * (k * (b / a))) • β +
              (a * (1 / a)) • (IF - k • IG) := by
            conv_lhs => rw [hx0, smul_add, smul_add, smul_smul, smul_smul, smul_smul]
        _ = S.realOperator T (x₀ - k • β) + (k * b) • β + (IF - k • IG) := by
            have h1 : a * (1 / a) = 1 := mul_one_div_cancel ha
            have h2 : a * (k * (b / a)) = k * b := by field_simp [ha]
            rw [h1, h2, one_smul, one_smul]
    rw [hxT, hyT, hy0, hax0, map_sub, map_smul]
    module
  · rintro ⟨⟨hx_mild, hy_mild, hctrl⟩, hy0⟩
    have hy : y = semiObsOp₂ S hT G hG β x y := by
      rw [semiObsOp₂_def, ← hy0]; exact hy_mild
    have hxT : x (iccEnd hT) = S.realOperator T x₀ + IF := by
      have hT_eval := DFunLike.congr_fun hx_mild (iccEnd hT)
      simpa only [ContinuousMap.add_apply, semigroupOrbit_apply, coe_iccEnd] using hT_eval
    have hyT : y (iccEnd hT) = S.realOperator T β + IG := by
      have hT_eval := DFunLike.congr_fun hy (iccEnd hT)
      simpa only [semiObsOp₂_apply, coe_iccEnd] using hT_eval
    rw [hxT, hyT, hy0] at hctrl
    have hax0 : a • x₀ = S.realOperator T (x₀ - k • β) + (k * b) • β + (IF - k • IG) := by
      have hdiff : (S.realOperator T (x₀ - k • β) + (k * b) • β + (IF - k • IG)) - a • x₀ =
          ((S.realOperator T x₀ + IF) - a • x₀) - k • ((S.realOperator T β + IG) - b • β) := by
        rw [map_sub, map_smul]; module
      exact (sub_eq_zero.mp (hdiff.trans (sub_eq_zero.mpr hctrl))).symm
    have hx0_rhs : (1 / a) • S.realOperator T (x₀ - k • β) + (k * (b / a)) • β +
        (1 / a) • (IF - k • IG) = x₀ := by
      calc (1 / a) • S.realOperator T (x₀ - k • β) + (k * (b / a)) • β + (1 / a) • (IF - k • IG)
          = (1 / a) • (S.realOperator T (x₀ - k • β) + (k * b) • β + (IF - k • IG)) := by
            rw [smul_add, smul_add, smul_smul]
            congr 1; congr 1; congr 1; field_simp [ha]
        _ = (1 / a) • (a • x₀) := by rw [← hax0]
        _ = x₀ := by rw [smul_smul, one_div_mul_cancel ha, one_smul]
    refine ⟨?_, hy⟩
    rw [semiObsOp₁_eq_semigroupOrbit_add_duhamelIcc, hIFG, hx0_rhs]
    exact hx_mild

/-- Specialization of `isFixedPt_semiObsOp_iff_isMutualControlMildSolution` for `0 < a`. -/
theorem isFixedPt_semiObsOp_iff_isMutualControlMildSolution_of_pos
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) {T : ℝ} (hT : 0 ≤ T)
    {a : ℝ} (ha : 0 < a) (b k : ℝ) {F G : X → X → X}
    (hF : Continuous (Function.uncurry F)) (hG : Continuous (Function.uncurry G))
    (β : X) (x y : C(Set.Icc (0 : ℝ) T, X)) :
    (x = semiObsOp₁ S hT a b k F G hF hG β x y ∧ y = semiObsOp₂ S hT G hG β x y) ↔
      IsMutualControlMildSolution S hT a b k F G x y ∧ y (iccZero hT) = β :=
  isFixedPt_semiObsOp_iff_isMutualControlMildSolution S hT ha.ne' hF hG β x y

end SemiObsOperators

/-! ### 2. Semi-observability contraction matrix and Perov existence/uniqueness -/

/-- Parameter-dependent `2 × 2` Bielecki contraction matrix governing the semi-observability
operator `(semiObsOp₁, semiObsOp₂)` on `C(Set.Icc (0 : ℝ) T, X) × WithBielecki θ T X`. -/
def semiObsMatrix (T C_A a k a₁₁ a₁₂ a₂₁ a₂₂ θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  C_A • Matrix.of
    ![![1 / a + (1 + 1 / a) * T * a₁₁ + (k / a) * T * a₂₁,
        ((1 + 1 / a) * a₁₂ + (k / a) * a₂₂) * expPosFactor T θ],
      ![T * a₂₁,
        a₂₂ * expNegFactor T θ]]

/-- Definitional expansion of `semiObsMatrix`. -/
theorem semiObsMatrix_def (T C_A a k a₁₁ a₁₂ a₂₁ a₂₂ θ : ℝ) :
    semiObsMatrix T C_A a k a₁₁ a₁₂ a₂₁ a₂₂ θ =
      C_A • Matrix.of
        ![![1 / a + (1 + 1 / a) * T * a₁₁ + (k / a) * T * a₂₁,
            ((1 + 1 / a) * a₁₂ + (k / a) * a₂₂) * expPosFactor T θ],
          ![T * a₂₁,
            a₂₂ * expNegFactor T θ]] := by
  rfl

/-- Top-left `(0, 0)` entry of `semiObsMatrix`. -/
@[simp, grind =]
theorem semiObsMatrix_zero_zero (T C_A a k a₁₁ a₁₂ a₂₁ a₂₂ θ : ℝ) :
    semiObsMatrix T C_A a k a₁₁ a₁₂ a₂₁ a₂₂ θ 0 0 =
      C_A * (1 / a + (1 + 1 / a) * T * a₁₁ + (k / a) * T * a₂₁) := by
  simp [semiObsMatrix]

/-- Top-right `(0, 1)` entry of `semiObsMatrix`. -/
@[simp, grind =]
theorem semiObsMatrix_zero_one (T C_A a k a₁₁ a₁₂ a₂₁ a₂₂ θ : ℝ) :
    semiObsMatrix T C_A a k a₁₁ a₁₂ a₂₁ a₂₂ θ 0 1 =
      C_A * (((1 + 1 / a) * a₁₂ + (k / a) * a₂₂) * expPosFactor T θ) := by
  simp [semiObsMatrix]

/-- Bottom-left `(1, 0)` entry of `semiObsMatrix`. -/
@[simp, grind =]
theorem semiObsMatrix_one_zero (T C_A a k a₁₁ a₁₂ a₂₁ a₂₂ θ : ℝ) :
    semiObsMatrix T C_A a k a₁₁ a₁₂ a₂₁ a₂₂ θ 1 0 = C_A * (T * a₂₁) := by
  simp [semiObsMatrix]

/-- Bottom-right `(1, 1)` entry of `semiObsMatrix`. -/
@[simp, grind =]
theorem semiObsMatrix_one_one (T C_A a k a₁₁ a₁₂ a₂₁ a₂₂ θ : ℝ) :
    semiObsMatrix T C_A a k a₁₁ a₁₂ a₂₁ a₂₂ θ 1 1 =
      C_A * (a₂₂ * expNegFactor T θ) := by
  simp [semiObsMatrix]

/-- Entrywise nonnegativity of `semiObsMatrix` under nonnegative parameters. -/
theorem semiObsMatrix_nonneg {T C_A a k a₁₁ a₁₂ a₂₁ a₂₂ θ : ℝ}
    (hT : 0 ≤ T) (hCA : 0 ≤ C_A) (ha : 0 ≤ a) (hk : 0 ≤ k)
    (ha₁₁ : 0 ≤ a₁₁) (ha₁₂ : 0 ≤ a₁₂) (ha₂₁ : 0 ≤ a₂₁) (ha₂₂ : 0 ≤ a₂₂) :
    ∀ i j, 0 ≤ semiObsMatrix T C_A a k a₁₁ a₁₂ a₂₁ a₂₂ θ i j := by
  have hexpP := expPosFactor_nonneg hT θ
  have hexpN := expNegFactor_nonneg hT θ
  rw [Fin.forall_fin_two]
  refine ⟨?_, ?_⟩ <;> rw [Fin.forall_fin_two]
  · refine ⟨?_, ?_⟩
    · rw [semiObsMatrix_zero_zero]; positivity
    · rw [semiObsMatrix_zero_one]; positivity
  · refine ⟨?_, ?_⟩
    · rw [semiObsMatrix_one_zero]; positivity
    · rw [semiObsMatrix_one_one]; positivity

/-- Identification of `semiObsMatrix` with `bieleckiParamMatrix` at the effective coefficients
`(m₁₁, m₁₂, m₂₁, m₂₂)`. -/
theorem semiObsMatrix_eq_bieleckiParamMatrix (T C_A a k a₁₁ a₁₂ a₂₁ a₂₂ θ : ℝ) :
    semiObsMatrix T C_A a k a₁₁ a₁₂ a₂₁ a₂₂ θ =
      bieleckiParamMatrix T
        (C_A * (1 / a + (1 + 1 / a) * T * a₁₁ + (k / a) * T * a₂₁))
        (C_A * ((1 + 1 / a) * a₁₂ + (k / a) * a₂₂))
        (C_A * (T * a₂₁))
        (C_A * a₂₂) θ := by
  rw [bieleckiParamMatrix_def]
  ext i j
  fin_cases i <;> fin_cases j
  · simp [semiObsMatrix_zero_zero, mul_assoc]
  · simp [semiObsMatrix_zero_one, mul_assoc]
  · simp [semiObsMatrix_one_zero, mul_assoc]
  · simp [semiObsMatrix_one_one, mul_assoc]

/-- First repaired Schauder/Avramescu localization constant `C₁`:
`(1 / a) * C_A * (1 + b) * k * normβ + C_A * (k / a) * T * a₂₃ + C_A * (1 + 1 / a) * T * a₁₃`. -/
def semiObsConst₁ (T C_A a b k a₁₃ a₂₃ normβ : ℝ) : ℝ :=
  (1 / a) * C_A * (1 + b) * k * normβ + C_A * (k / a) * T * a₂₃ +
    C_A * (1 + 1 / a) * T * a₁₃

/-- Definitional expansion of `semiObsConst₁`. -/
theorem semiObsConst₁_def (T C_A a b k a₁₃ a₂₃ normβ : ℝ) :
    semiObsConst₁ T C_A a b k a₁₃ a₂₃ normβ =
      (1 / a) * C_A * (1 + b) * k * normβ + C_A * (k / a) * T * a₂₃ +
        C_A * (1 + 1 / a) * T * a₁₃ := by
  rfl

/-- Nonnegativity of `semiObsConst₁` under nonnegative parameters. -/
theorem semiObsConst₁_nonneg {T C_A a b k a₁₃ a₂₃ normβ : ℝ}
    (hT : 0 ≤ T) (hCA : 0 ≤ C_A) (ha : 0 ≤ a) (hb : 0 ≤ b) (hk : 0 ≤ k)
    (ha₁₃ : 0 ≤ a₁₃) (ha₂₃ : 0 ≤ a₂₃) (hβ : 0 ≤ normβ) :
    0 ≤ semiObsConst₁ T C_A a b k a₁₃ a₂₃ normβ := by
  dsimp [semiObsConst₁]
  positivity

/-- Second Schauder/Avramescu localization constant `C₂ := C_A * normβ + C_A * T * a₂₃`. -/
def semiObsConst₂ (T C_A a₂₃ normβ : ℝ) : ℝ :=
  C_A * normβ + C_A * T * a₂₃

/-- Definitional expansion of `semiObsConst₂`. -/
theorem semiObsConst₂_def (T C_A a₂₃ normβ : ℝ) :
    semiObsConst₂ T C_A a₂₃ normβ = C_A * normβ + C_A * T * a₂₃ := by
  rfl

/-- Nonnegativity of `semiObsConst₂` under nonnegative parameters. -/
theorem semiObsConst₂_nonneg {T C_A a₂₃ normβ : ℝ}
    (hT : 0 ≤ T) (hCA : 0 ≤ C_A) (ha₂₃ : 0 ≤ a₂₃) (hβ : 0 ≤ normβ) :
    0 ≤ semiObsConst₂ T C_A a₂₃ normβ := by
  dsimp [semiObsConst₂]
  positivity

/-- Unscaled constant `C₁Literal` omitting the horizon factor `T` on the affine growth term
`C_A * (1 + 1 / a) * a₁₃`. -/
def semiObsConst₁Literal (T C_A a b k a₁₃ a₂₃ normβ : ℝ) : ℝ :=
  (1 / a) * C_A * (1 + b) * k * normβ + C_A * (k / a) * T * a₂₃ +
    C_A * (1 + 1 / a) * a₁₃

/-- Definitional expansion of `semiObsConst₁Literal`. -/
theorem semiObsConst₁Literal_def (T C_A a b k a₁₃ a₂₃ normβ : ℝ) :
    semiObsConst₁Literal T C_A a b k a₁₃ a₂₃ normβ =
      (1 / a) * C_A * (1 + b) * k * normβ + C_A * (k / a) * T * a₂₃ +
        C_A * (1 + 1 / a) * a₁₃ := by
  rfl

section CommonEstimates

/-- Joint continuity on `X × X` of a binary map `F : X → X → X` satisfying componentwise Lipschitz
bounds. -/
lemma continuous_uncurry_of_lipschitz {X : Type*} [SeminormedAddCommGroup X]
    {F : X → X → X} {a₁₁ a₁₂ : ℝ} (ha₁₁ : 0 ≤ a₁₁) (ha₁₂ : 0 ≤ a₁₂)
    (hF_lip : ∀ x x' y y' : X, ‖F x y - F x' y'‖ ≤ a₁₁ * ‖x - x'‖ + a₁₂ * ‖y - y'‖) :
    Continuous (Function.uncurry F) := by
  let L : ℝ≥0 := ⟨a₁₁ + a₁₂, add_nonneg ha₁₁ ha₁₂⟩
  have hLip : LipschitzWith L (Function.uncurry F) := by
    refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
    change dist (F p.1 p.2) (F q.1 q.2) ≤ (a₁₁ + a₁₂) * dist p q
    rw [dist_eq_norm]
    have h1 : ‖p.1 - q.1‖ ≤ dist p q := by
      rw [← dist_eq_norm]; exact le_max_left (dist p.1 q.1) (dist p.2 q.2)
    have h2 : ‖p.2 - q.2‖ ≤ dist p q := by
      rw [← dist_eq_norm]; exact le_max_right (dist p.1 q.1) (dist p.2 q.2)
    calc ‖F p.1 p.2 - F q.1 q.2‖
        ≤ a₁₁ * ‖p.1 - q.1‖ + a₁₂ * ‖p.2 - q.2‖ := hF_lip p.1 q.1 p.2 q.2
      _ ≤ a₁₁ * dist p q + a₁₂ * dist p q :=
          add_le_add (mul_le_mul_of_nonneg_left h1 ha₁₁) (mul_le_mul_of_nonneg_left h2 ha₁₂)
      _ = (a₁₁ + a₁₂) * dist p q := (add_mul a₁₁ a₁₂ (dist p q)).symm
  exact hLip.continuous

/-- Nonnegativity of a semigroup operator-norm bound `C_A` on `[0, 2 * T]`. -/
lemma norm_CA_nonneg_of_bound_two_mul {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) {T C_A : ℝ} (hT : 0 ≤ T)
    (hCA : ∀ t ∈ Set.Icc (0 : ℝ) (2 * T), ‖S.realOperator t‖ ≤ C_A) :
    0 ≤ C_A :=
  (norm_nonneg (S.realOperator 0)).trans (hCA 0 ⟨le_rfl, by linarith⟩)

/-- For any `C₀`-semigroup bound `C_A` on `[0, 2 * T]` (`T ≥ 0`), `‖β‖ ≤ C_A * ‖β‖` via `S(0) = id`
when `β ≠ 0`. -/
lemma norm_le_CA_mul_norm_of_bound_two_mul {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X]
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) {T C_A : ℝ} (hT : 0 ≤ T)
    (hCA : ∀ t ∈ Set.Icc (0 : ℝ) (2 * T), ‖S.realOperator t‖ ≤ C_A) (β : X) :
    ‖β‖ ≤ C_A * ‖β‖ := by
  rcases eq_or_lt_of_le (norm_nonneg β) with h0 | hpos
  · rw [← h0, mul_zero]
  · have : Nontrivial X := ⟨⟨β, 0, fun h ↦ by simp [h] at hpos⟩⟩
    have h1 : (1 : ℝ) ≤ C_A := by
      have h0 := hCA 0 ⟨le_rfl, by linarith⟩
      rw [TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_zero,
        ContinuousLinearMap.norm_id] at h0
      exact h0
    exact le_mul_of_one_le_left hpos.le h1

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

private lemma norm_semiObsOp₁_sub_le
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    {T a b k C_A a₁₁ a₁₂ a₂₁ a₂₂ θ : ℝ}
    (hT : 0 ≤ T) (ha : 0 < a) (hk : 0 < k)
    (hCA : ∀ t ∈ Set.Icc (0 : ℝ) (2 * T), ‖S.realOperator t‖ ≤ C_A)
    {F G : X → X → X}
    (hF : Continuous (Function.uncurry F)) (hG : Continuous (Function.uncurry G))
    (ha₁₁ : 0 ≤ a₁₁) (ha₁₂ : 0 ≤ a₁₂) (ha₂₁ : 0 ≤ a₂₁) (ha₂₂ : 0 ≤ a₂₂)
    (hF_lip : ∀ x x' y y' : X, ‖F x y - F x' y'‖ ≤ a₁₁ * ‖x - x'‖ + a₁₂ * ‖y - y'‖)
    (hG_lip : ∀ x x' y y' : X, ‖G x y - G x' y'‖ ≤ a₂₁ * ‖x - x'‖ + a₂₂ * ‖y - y'‖)
    (β : X) (x x' y y' : C(Set.Icc (0 : ℝ) T, X)) :
    ‖semiObsOp₁ S hT a b k F G hF hG β x y - semiObsOp₁ S hT a b k F G hF hG β x' y'‖ ≤
      semiObsMatrix T C_A a k a₁₁ a₁₂ a₂₁ a₂₂ θ 0 0 * ‖x - x'‖ +
        semiObsMatrix T C_A a k a₁₁ a₁₂ a₂₁ a₂₂ θ 0 1 * bieleckiNorm θ (y - y') := by
  have hCA_nn : 0 ≤ C_A := norm_CA_nonneg_of_bound_two_mul S hT hCA
  have hCA_Icc : ∀ r ∈ Set.Icc (0 : ℝ) T, ‖S.realOperator r‖ ≤ C_A :=
    fun r hr ↦ hCA r ⟨hr.1, by linarith [hr.2]⟩
  let wF := pairCompContinuousMap F hF x y
  let wF' := pairCompContinuousMap F hF x' y'
  let wG := pairCompContinuousMap G hG x y
  let wG' := pairCompContinuousMap G hG x' y'
  let dw : ℝ → X := fun s ↦ (wF - wF') (Set.projIcc 0 T hT s)
  let dg : ℝ → X := fun s ↦ (wG - wG') (Set.projIcc 0 T hT s)
  have hdw_cont : Continuous dw := (wF - wF').continuous.comp continuous_projIcc
  have hdg_cont : Continuous dg := (wG - wG').continuous.comp continuous_projIcc
  have hdw_bound : ∀ s : ℝ, ‖dw s‖ ≤ a₁₁ * ‖x - x'‖ + a₁₂ * ‖(y - y') (Set.projIcc 0 T hT s)‖ :=
    fun s ↦ by
      simp only [dw, ContinuousMap.sub_apply, wF, wF', pairCompContinuousMap_apply]
      have hx_s : ‖x (Set.projIcc 0 T hT s) - x' (Set.projIcc 0 T hT s)‖ ≤ ‖x - x'‖ :=
        (x - x').norm_coe_le_norm (Set.projIcc 0 T hT s)
      exact (hF_lip _ _ _ _).trans (add_le_add (mul_le_mul_of_nonneg_left hx_s ha₁₁) le_rfl)
  have hdg_bound : ∀ s : ℝ, ‖dg s‖ ≤ a₂₁ * ‖x - x'‖ + a₂₂ * ‖(y - y') (Set.projIcc 0 T hT s)‖ :=
    fun s ↦ by
      simp only [dg, ContinuousMap.sub_apply, wG, wG', pairCompContinuousMap_apply]
      have hx_s : ‖x (Set.projIcc 0 T hT s) - x' (Set.projIcc 0 T hT s)‖ ≤ ‖x - x'‖ :=
        (x - x').norm_coe_le_norm (Set.projIcc 0 T hT s)
      exact (hG_lip _ _ _ _).trans (add_le_add (mul_le_mul_of_nonneg_left hx_s ha₂₁) le_rfl)
  have hint_y : ∫ s in (0 : ℝ)..T, ‖(y - y') (Set.projIcc 0 T hT s)‖ ≤
      bieleckiNorm θ (y - y') * expPosFactor T θ := by
    rw [expPosFactor_eq_integral]
    exact integral_norm_le_bieleckiNorm_mul hT θ (y - y')
  refine (ContinuousMap.norm_le _ (by
    have hnn := semiObsMatrix_nonneg hT hCA_nn ha.le hk.le ha₁₁ ha₁₂ ha₂₁ ha₂₂ (θ := θ)
    exact add_nonneg (mul_nonneg (hnn 0 0) (norm_nonneg _))
      (mul_nonneg (hnn 0 1) (bieleckiNorm_nonneg θ _)))).mpr fun t ↦ ?_
  rw [ContinuousMap.sub_apply, semiObsOp₁_apply, semiObsOp₁_apply]
  have hdiff_eq :
      ((1 / a) • S.realOperator ((t : ℝ) + T) (x (iccZero hT) - k • β) +
          (k * (b / a)) • S.realOperator (t : ℝ) β + duhamelIcc S hT wF t +
          (1 / a) • ∫ s in (0 : ℝ)..T, S.realOperator ((t : ℝ) + T - s)
            ((wF - k • wG) (Set.projIcc 0 T hT s))) -
        ((1 / a) • S.realOperator ((t : ℝ) + T) (x' (iccZero hT) - k • β) +
          (k * (b / a)) • S.realOperator (t : ℝ) β + duhamelIcc S hT wF' t +
          (1 / a) • ∫ s in (0 : ℝ)..T, S.realOperator ((t : ℝ) + T - s)
            ((wF' - k • wG') (Set.projIcc 0 T hT s))) =
      (1 / a) • S.realOperator ((t : ℝ) + T) (x (iccZero hT) - x' (iccZero hT)) +
        duhamelIcc S hT (wF - wF') t +
        (1 / a) • ∫ s in (0 : ℝ)..T, S.realOperator ((t : ℝ) + T - s) (dw s - k • dg s) := by
    have hx_sub : S.realOperator ((t : ℝ) + T) (x (iccZero hT) - k • β) -
        S.realOperator ((t : ℝ) + T) (x' (iccZero hT) - k • β) =
        S.realOperator ((t : ℝ) + T) (x (iccZero hT) - x' (iccZero hT)) := by
      rw [← map_sub]; congr 1; abel
    have hduh_sub : duhamelIcc S hT wF t - duhamelIcc S hT wF' t =
        duhamelIcc S hT (wF - wF') t := by
      rw [duhamelIcc_sub, ContinuousMap.sub_apply]
    have hu : Continuous (fun p : ℝ × X ↦ S.realOperator p.1 p.2) :=
      continuousOn_univ.mp (S.continuousOn_realOperator_apply
        continuous_fst.continuousOn continuous_snd.continuousOn)
    have hint1 : IntervalIntegrable (fun s ↦ S.realOperator ((t : ℝ) + T - s)
        ((wF - k • wG) (Set.projIcc 0 T hT s))) volume 0 T :=
      (hu.comp ((continuous_const.sub continuous_id).prodMk
        ((wF - k • wG).continuous.comp continuous_projIcc))).intervalIntegrable 0 T
    have hint2 : IntervalIntegrable (fun s ↦ S.realOperator ((t : ℝ) + T - s)
        ((wF' - k • wG') (Set.projIcc 0 T hT s))) volume 0 T :=
      (hu.comp ((continuous_const.sub continuous_id).prodMk
        ((wF' - k • wG').continuous.comp continuous_projIcc))).intervalIntegrable 0 T
    have hint_sub : (∫ s in (0 : ℝ)..T, S.realOperator ((t : ℝ) + T - s)
          ((wF - k • wG) (Set.projIcc 0 T hT s))) -
        (∫ s in (0 : ℝ)..T, S.realOperator ((t : ℝ) + T - s)
          ((wF' - k • wG') (Set.projIcc 0 T hT s))) =
        ∫ s in (0 : ℝ)..T, S.realOperator ((t : ℝ) + T - s) (dw s - k • dg s) := by
      rw [← intervalIntegral.integral_sub hint1 hint2]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [← map_sub]
      congr 1
      dsimp [dw, dg]
      module
    rw [← hx_sub, ← hduh_sub, ← hint_sub, smul_sub, smul_sub]
    abel
  have htT_mem : (t : ℝ) + T ∈ Set.Icc (0 : ℝ) (2 * T) :=
    ⟨add_nonneg t.2.1 hT, by linarith [t.2.2]⟩
  have hterm1 : ‖(1 / a) • S.realOperator ((t : ℝ) + T) (x (iccZero hT) - x' (iccZero hT))‖ ≤
      (1 / a) * C_A * ‖x - x'‖ := by
    rw [norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr ha.le)]
    calc (1 / a) * ‖S.realOperator ((t : ℝ) + T) (x (iccZero hT) - x' (iccZero hT))‖
        ≤ (1 / a) * (C_A * ‖x (iccZero hT) - x' (iccZero hT)‖) :=
          mul_le_mul_of_nonneg_left (((S.realOperator _).le_opNorm _).trans
            (mul_le_mul_of_nonneg_right (hCA _ htT_mem) (norm_nonneg _)))
            (one_div_nonneg.mpr ha.le)
      _ ≤ (1 / a) * (C_A * ‖x - x'‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            ((x - x').norm_coe_le_norm (iccZero hT)) hCA_nn) (one_div_nonneg.mpr ha.le)
      _ = (1 / a) * C_A * ‖x - x'‖ := by ring
  have hint_t_le_T : ∫ s in (0 : ℝ)..(t : ℝ), ‖(wF - wF') (Set.projIcc 0 T hT s)‖ ≤
      ∫ s in (0 : ℝ)..T, (a₁₁ * ‖x - x'‖ + a₁₂ * ‖(y - y') (Set.projIcc 0 T hT s)‖) := by
    have hint_f : IntervalIntegrable (fun s ↦ ‖(wF - wF') (Set.projIcc 0 T hT s)‖) volume 0 T :=
      ((wF - wF').continuous.comp continuous_projIcc).norm.intervalIntegrable 0 T
    have hint_g : IntervalIntegrable
        (fun s ↦ a₁₁ * ‖x - x'‖ + a₁₂ * ‖(y - y') (Set.projIcc 0 T hT s)‖) volume 0 T :=
      (continuous_const.add (continuous_const.mul
        ((y - y').continuous.comp continuous_projIcc).norm)).intervalIntegrable 0 T
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hint_f.mono_set (by
        rw [Set.uIcc_of_le t.2.1, Set.uIcc_of_le hT]; exact Set.Icc_subset_Icc le_rfl t.2.2))
      (hint_f.mono_set (by
        rw [Set.uIcc_of_le t.2.2, Set.uIcc_of_le hT]; exact Set.Icc_subset_Icc t.2.1 le_rfl))
    have hrem : 0 ≤ ∫ s in (t : ℝ)..T, ‖(wF - wF') (Set.projIcc 0 T hT s)‖ :=
      intervalIntegral.integral_nonneg t.2.2 fun s _ ↦ norm_nonneg _
    have h0T : ∫ s in (0 : ℝ)..T, ‖(wF - wF') (Set.projIcc 0 T hT s)‖ ≤
        ∫ s in (0 : ℝ)..T, (a₁₁ * ‖x - x'‖ + a₁₂ * ‖(y - y') (Set.projIcc 0 T hT s)‖) :=
      intervalIntegral.integral_mono_on hT hint_f hint_g fun s _ ↦ hdw_bound s
    linarith
  have hint_rhs1 : ∫ s in (0 : ℝ)..T,
      (a₁₁ * ‖x - x'‖ + a₁₂ * ‖(y - y') (Set.projIcc 0 T hT s)‖) ≤
      T * a₁₁ * ‖x - x'‖ + a₁₂ * (bieleckiNorm θ (y - y') * expPosFactor T θ) := by
    have h1 : IntervalIntegrable (fun _ : ℝ ↦ a₁₁ * ‖x - x'‖) volume 0 T :=
      intervalIntegrable_const
    have h2 : IntervalIntegrable (fun s : ℝ ↦ a₁₂ * ‖(y - y') (Set.projIcc 0 T hT s)‖)
        volume 0 T :=
      (continuous_const.mul ((y - y').continuous.comp continuous_projIcc).norm).intervalIntegrable
        0 T
    rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const, smul_eq_mul, sub_zero,
      intervalIntegral.integral_const_mul]
    have hmul : a₁₂ * ∫ s in (0 : ℝ)..T, ‖(y - y') (Set.projIcc 0 T hT s)‖ ≤
        a₁₂ * (bieleckiNorm θ (y - y') * expPosFactor T θ) :=
      mul_le_mul_of_nonneg_left hint_y ha₁₂
    linarith [show T * (a₁₁ * ‖x - x'‖) = T * a₁₁ * ‖x - x'‖ by ring]
  have hterm2 : ‖duhamelIcc S hT (wF - wF') t‖ ≤
      C_A * (T * a₁₁ * ‖x - x'‖ + a₁₂ * (bieleckiNorm θ (y - y') * expPosFactor T θ)) := by
    calc ‖duhamelIcc S hT (wF - wF') t‖
        ≤ C_A * ∫ s in (0 : ℝ)..(t : ℝ), ‖(wF - wF') (Set.projIcc 0 T hT s)‖ :=
          norm_duhamelIcc_apply_le_integral S hT hCA_Icc (wF - wF') t
      _ ≤ C_A * (T * a₁₁ * ‖x - x'‖ + a₁₂ * (bieleckiNorm θ (y - y') * expPosFactor T θ)) :=
          mul_le_mul_of_nonneg_left (hint_t_le_T.trans hint_rhs1) hCA_nn
  have hterm3_int : ‖∫ s in (0 : ℝ)..T, S.realOperator ((t : ℝ) + T - s) (dw s - k • dg s)‖ ≤
      C_A * ((T * a₁₁ + k * T * a₂₁) * ‖x - x'‖ +
        (a₁₂ + k * a₂₂) * (bieleckiNorm θ (y - y') * expPosFactor T θ)) := by
    have hu : Continuous (fun p : ℝ × X ↦ S.realOperator p.1 p.2) :=
      continuousOn_univ.mp (S.continuousOn_realOperator_apply
        continuous_fst.continuousOn continuous_snd.continuousOn)
    have hcont_l : Continuous (fun s : ℝ ↦ S.realOperator ((t : ℝ) + T - s) (dw s - k • dg s)) :=
      hu.comp ((continuous_const.sub continuous_id).prodMk (hdw_cont.sub (hdg_cont.const_smul k)))
    have hcont_r : Continuous (fun s : ℝ ↦
        C_A * ((a₁₁ + k * a₂₁) * ‖x - x'‖ + (a₁₂ + k * a₂₂) * ‖(y - y') (Set.projIcc 0 T hT s)‖)) :=
      continuous_const.mul (continuous_const.add (continuous_const.mul
        ((y - y').continuous.comp continuous_projIcc).norm))
    calc ‖∫ s in (0 : ℝ)..T, S.realOperator ((t : ℝ) + T - s) (dw s - k • dg s)‖
        ≤ ∫ s in (0 : ℝ)..T, ‖S.realOperator ((t : ℝ) + T - s) (dw s - k • dg s)‖ :=
          intervalIntegral.norm_integral_le_integral_norm hT
      _ ≤ ∫ s in (0 : ℝ)..T, C_A * ((a₁₁ + k * a₂₁) * ‖x - x'‖ +
            (a₁₂ + k * a₂₂) * ‖(y - y') (Set.projIcc 0 T hT s)‖) := by
          refine intervalIntegral.integral_mono_on hT (hcont_l.norm.intervalIntegrable 0 T)
            (hcont_r.intervalIntegrable 0 T) fun s hs ↦ ?_
          have hts : (t : ℝ) + T - s ∈ Set.Icc (0 : ℝ) (2 * T) :=
            ⟨by linarith [t.2.1, hs.2], by linarith [t.2.2, hs.1]⟩
          have hnorm_diff : ‖dw s - k • dg s‖ ≤ (a₁₁ + k * a₂₁) * ‖x - x'‖ +
              (a₁₂ + k * a₂₂) * ‖(y - y') (Set.projIcc 0 T hT s)‖ := by
            calc ‖dw s - k • dg s‖
                ≤ ‖dw s‖ + ‖k • dg s‖ := norm_sub_le _ _
              _ = ‖dw s‖ + k * ‖dg s‖ := by rw [norm_smul, Real.norm_of_nonneg hk.le]
              _ ≤ (a₁₁ * ‖x - x'‖ + a₁₂ * ‖(y - y') (Set.projIcc 0 T hT s)‖) +
                    k * (a₂₁ * ‖x - x'‖ + a₂₂ * ‖(y - y') (Set.projIcc 0 T hT s)‖) :=
                  add_le_add (hdw_bound s) (mul_le_mul_of_nonneg_left (hdg_bound s) hk.le)
              _ = (a₁₁ + k * a₂₁) * ‖x - x'‖ +
                    (a₁₂ + k * a₂₂) * ‖(y - y') (Set.projIcc 0 T hT s)‖ := by ring
          exact ((S.realOperator _).le_opNorm _).trans
            (mul_le_mul (hCA _ hts) hnorm_diff (norm_nonneg _) hCA_nn)
      _ = C_A * ∫ s in (0 : ℝ)..T, ((a₁₁ + k * a₂₁) * ‖x - x'‖ +
            (a₁₂ + k * a₂₂) * ‖(y - y') (Set.projIcc 0 T hT s)‖) :=
          intervalIntegral.integral_const_mul _ _
      _ ≤ C_A * ((T * a₁₁ + k * T * a₂₁) * ‖x - x'‖ +
            (a₁₂ + k * a₂₂) * (bieleckiNorm θ (y - y') * expPosFactor T θ)) := by
          refine mul_le_mul_of_nonneg_left ?_ hCA_nn
          have h1 : IntervalIntegrable (fun _ : ℝ ↦ (a₁₁ + k * a₂₁) * ‖x - x'‖) volume 0 T :=
            intervalIntegrable_const
          have h2 : IntervalIntegrable
              (fun s : ℝ ↦ (a₁₂ + k * a₂₂) * ‖(y - y') (Set.projIcc 0 T hT s)‖) volume 0 T :=
            (continuous_const.mul
              ((y - y').continuous.comp continuous_projIcc).norm).intervalIntegrable 0 T
          rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const, smul_eq_mul,
            sub_zero, intervalIntegral.integral_const_mul]
          have hmul : (a₁₂ + k * a₂₂) * ∫ s in (0 : ℝ)..T, ‖(y - y') (Set.projIcc 0 T hT s)‖ ≤
              (a₁₂ + k * a₂₂) * (bieleckiNorm θ (y - y') * expPosFactor T θ) :=
            mul_le_mul_of_nonneg_left hint_y (by positivity)
          linarith [show T * ((a₁₁ + k * a₂₁) * ‖x - x'‖) =
            (T * a₁₁ + k * T * a₂₁) * ‖x - x'‖ by ring]
  have hterm3 : ‖(1 / a) • ∫ s in (0 : ℝ)..T,
        S.realOperator ((t : ℝ) + T - s) (dw s - k • dg s)‖ ≤
      (1 / a) * (C_A * ((T * a₁₁ + k * T * a₂₁) * ‖x - x'‖ +
        (a₁₂ + k * a₂₂) * (bieleckiNorm θ (y - y') * expPosFactor T θ))) := by
    rw [norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr ha.le)]
    exact mul_le_mul_of_nonneg_left hterm3_int (one_div_nonneg.mpr ha.le)
  rw [hdiff_eq]
  have htri3 : ‖(1 / a) • S.realOperator ((t : ℝ) + T) (x (iccZero hT) - x' (iccZero hT)) +
        duhamelIcc S hT (wF - wF') t +
        (1 / a) • ∫ s in (0 : ℝ)..T, S.realOperator ((t : ℝ) + T - s) (dw s - k • dg s)‖ ≤
      ‖(1 / a) • S.realOperator ((t : ℝ) + T) (x (iccZero hT) - x' (iccZero hT))‖ +
        ‖duhamelIcc S hT (wF - wF') t‖ +
        ‖(1 / a) • ∫ s in (0 : ℝ)..T, S.realOperator ((t : ℝ) + T - s) (dw s - k • dg s)‖ :=
    le_trans (norm_add_le _ _) (add_le_add (norm_add_le _ _) le_rfl)
  calc ‖(1 / a) • S.realOperator ((t : ℝ) + T) (x (iccZero hT) - x' (iccZero hT)) +
          duhamelIcc S hT (wF - wF') t +
          (1 / a) • ∫ s in (0 : ℝ)..T, S.realOperator ((t : ℝ) + T - s) (dw s - k • dg s)‖
      ≤ ‖(1 / a) • S.realOperator ((t : ℝ) + T) (x (iccZero hT) - x' (iccZero hT))‖ +
          ‖duhamelIcc S hT (wF - wF') t‖ +
          ‖(1 / a) • ∫ s in (0 : ℝ)..T, S.realOperator ((t : ℝ) + T - s) (dw s - k • dg s)‖ :=
        htri3
    _ ≤ (1 / a) * C_A * ‖x - x'‖ +
          C_A * (T * a₁₁ * ‖x - x'‖ + a₁₂ * (bieleckiNorm θ (y - y') * expPosFactor T θ)) +
          (1 / a) * (C_A * ((T * a₁₁ + k * T * a₂₁) * ‖x - x'‖ +
            (a₁₂ + k * a₂₂) * (bieleckiNorm θ (y - y') * expPosFactor T θ))) :=
        add_le_add (add_le_add hterm1 hterm2) hterm3
    _ = semiObsMatrix T C_A a k a₁₁ a₁₂ a₂₁ a₂₂ θ 0 0 * ‖x - x'‖ +
          semiObsMatrix T C_A a k a₁₁ a₁₂ a₂₁ a₂₂ θ 0 1 * bieleckiNorm θ (y - y') := by
        simp only [semiObsMatrix_zero_zero, semiObsMatrix_zero_one]
        ring

/-- Bielecki-norm Lipschitz difference estimate for `semiObsOp₂` in terms of row `1` of
`semiObsMatrix`. -/
lemma bieleckiNorm_semiObsOp₂_sub_le
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    {T a k C_A a₁₁ a₁₂ a₂₁ a₂₂ θ : ℝ}
    (hT : 0 ≤ T) (hθ : 0 ≤ θ)
    (hCA : ∀ t ∈ Set.Icc (0 : ℝ) (2 * T), ‖S.realOperator t‖ ≤ C_A)
    {G : X → X → X} (hG : Continuous (Function.uncurry G))
    (ha₂₁ : 0 ≤ a₂₁) (ha₂₂ : 0 ≤ a₂₂)
    (hG_lip : ∀ x x' y y' : X, ‖G x y - G x' y'‖ ≤ a₂₁ * ‖x - x'‖ + a₂₂ * ‖y - y'‖)
    (β : X) (x x' y y' : C(Set.Icc (0 : ℝ) T, X)) :
    bieleckiNorm θ (semiObsOp₂ S hT G hG β x y - semiObsOp₂ S hT G hG β x' y') ≤
      semiObsMatrix T C_A a k a₁₁ a₁₂ a₂₁ a₂₂ θ 1 0 * ‖x - x'‖ +
        semiObsMatrix T C_A a k a₁₁ a₁₂ a₂₁ a₂₂ θ 1 1 * bieleckiNorm θ (y - y') := by
  have hCA_nn : 0 ≤ C_A := norm_CA_nonneg_of_bound_two_mul S hT hCA
  have hCA_Icc : ∀ r ∈ Set.Icc (0 : ℝ) T, ‖S.realOperator r‖ ≤ C_A :=
    fun r hr ↦ hCA r ⟨hr.1, by linarith [hr.2]⟩
  let wG := pairCompContinuousMap G hG x y
  let wG' := pairCompContinuousMap G hG x' y'
  refine (bieleckiNorm_le_iff (add_nonneg
    (mul_nonneg (mul_nonneg hCA_nn (mul_nonneg hT ha₂₁)) (norm_nonneg _))
    (mul_nonneg (mul_nonneg hCA_nn (mul_nonneg ha₂₂ (expNegFactor_nonneg hT θ)))
      (bieleckiNorm_nonneg θ _))) _).mpr fun t ↦ ?_
  have hsub_op : semiObsOp₂ S hT G hG β x y - semiObsOp₂ S hT G hG β x' y' =
      duhamelIcc S hT (wG - wG') := by
    rw [semiObsOp₂_def, semiObsOp₂_def, duhamelIcc_sub]
    abel
  rw [hsub_op]
  have hint_t : ∫ s in (0 : ℝ)..(t : ℝ), ‖(wG - wG') (Set.projIcc 0 T hT s)‖ ≤
      (t : ℝ) * a₂₁ * ‖x - x'‖ +
        a₂₂ * ∫ s in (0 : ℝ)..(t : ℝ), ‖(y - y') (Set.projIcc 0 T hT s)‖ := by
    have hint_l : IntervalIntegrable (fun s ↦ ‖(wG - wG') (Set.projIcc 0 T hT s)‖)
        volume 0 (t : ℝ) :=
      ((wG - wG').continuous.comp continuous_projIcc).norm.intervalIntegrable 0 (t : ℝ)
    have hint_r : IntervalIntegrable
        (fun s ↦ a₂₁ * ‖x - x'‖ + a₂₂ * ‖(y - y') (Set.projIcc 0 T hT s)‖) volume 0 (t : ℝ) :=
      (continuous_const.add (continuous_const.mul
        ((y - y').continuous.comp continuous_projIcc).norm)).intervalIntegrable 0 (t : ℝ)
    have hmono := intervalIntegral.integral_mono_on t.2.1 hint_l hint_r fun s _ ↦ by
      simp only [ContinuousMap.sub_apply, wG, wG', pairCompContinuousMap_apply]
      have hx_s : ‖x (Set.projIcc 0 T hT s) - x' (Set.projIcc 0 T hT s)‖ ≤ ‖x - x'‖ :=
        (x - x').norm_coe_le_norm (Set.projIcc 0 T hT s)
      exact (hG_lip _ _ _ _).trans (add_le_add (mul_le_mul_of_nonneg_left hx_s ha₂₁) le_rfl)
    have h1 : IntervalIntegrable (fun _ : ℝ ↦ a₂₁ * ‖x - x'‖) volume 0 (t : ℝ) :=
      intervalIntegrable_const
    have h2 : IntervalIntegrable (fun s : ℝ ↦ a₂₂ * ‖(y - y') (Set.projIcc 0 T hT s)‖)
        volume 0 (t : ℝ) :=
      (continuous_const.mul ((y - y').continuous.comp continuous_projIcc).norm).intervalIntegrable
        0 (t : ℝ)
    rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const, smul_eq_mul, sub_zero,
      intervalIntegral.integral_const_mul] at hmono
    linarith [show (t : ℝ) * (a₂₁ * ‖x - x'‖) = (t : ℝ) * a₂₁ * ‖x - x'‖ by ring]
  have hnorm_pt : ‖duhamelIcc S hT (wG - wG') t‖ ≤
      C_A * ((t : ℝ) * a₂₁ * ‖x - x'‖ +
        a₂₂ * ∫ s in (0 : ℝ)..(t : ℝ), ‖(y - y') (Set.projIcc 0 T hT s)‖) :=
    (norm_duhamelIcc_apply_le_integral S hT hCA_Icc (wG - wG') t).trans
      (mul_le_mul_of_nonneg_left hint_t hCA_nn)
  have hexp_t : Real.exp (-θ * (t : ℝ)) * (t : ℝ) ≤ T := by
    have hexp1 : Real.exp (-θ * (t : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [t.2.1])
    exact (mul_le_of_le_one_left t.2.1 hexp1).trans t.2.2
  have hexp_int : Real.exp (-θ * (t : ℝ)) *
      (∫ s in (0 : ℝ)..(t : ℝ), ‖(y - y') (Set.projIcc 0 T hT s)‖) ≤
      bieleckiNorm θ (y - y') * expNegFactor T θ := by
    rw [expNegFactor_eq_integral]
    exact exp_neg_mul_integral_norm_le_bieleckiNorm_mul hT θ (y - y') t
  calc Real.exp (-θ * (t : ℝ)) * ‖duhamelIcc S hT (wG - wG') t‖
      ≤ Real.exp (-θ * (t : ℝ)) * (C_A * ((t : ℝ) * a₂₁ * ‖x - x'‖ +
          a₂₂ * ∫ s in (0 : ℝ)..(t : ℝ), ‖(y - y') (Set.projIcc 0 T hT s)‖)) :=
        mul_le_mul_of_nonneg_left hnorm_pt (Real.exp_nonneg _)
    _ = C_A * (a₂₁ * ‖x - x'‖ * (Real.exp (-θ * (t : ℝ)) * (t : ℝ)) +
          a₂₂ * (Real.exp (-θ * (t : ℝ)) *
            ∫ s in (0 : ℝ)..(t : ℝ), ‖(y - y') (Set.projIcc 0 T hT s)‖)) := by ring
    _ ≤ C_A * (a₂₁ * ‖x - x'‖ * T + a₂₂ * (bieleckiNorm θ (y - y') * expNegFactor T θ)) := by
        refine mul_le_mul_of_nonneg_left (add_le_add
          (mul_le_mul_of_nonneg_left hexp_t (mul_nonneg ha₂₁ (norm_nonneg _)))
          (mul_le_mul_of_nonneg_left hexp_int ha₂₂)) hCA_nn
    _ = semiObsMatrix T C_A a k a₁₁ a₁₂ a₂₁ a₂₂ θ 1 0 * ‖x - x'‖ +
          semiObsMatrix T C_A a k a₁₁ a₁₂ a₂₁ a₂₂ θ 1 1 * bieleckiNorm θ (y - y') := by
        simp only [semiObsMatrix_one_zero, semiObsMatrix_one_one]; ring

/-- Uniform-norm affine growth bound for `semiObsOp₁` in terms of row `0` of `semiObsMatrix` and
`semiObsConst₁`. -/
lemma norm_semiObsOp₁_le
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    {T a b k C_A a₁₁ a₁₂ a₁₃ a₂₁ a₂₂ a₂₃ θ : ℝ}
    (hT : 0 ≤ T) (ha : 0 < a) (hb : 0 < b) (hk : 0 < k)
    (hCA : ∀ t ∈ Set.Icc (0 : ℝ) (2 * T), ‖S.realOperator t‖ ≤ C_A)
    {F G : X → X → X}
    (hF : Continuous (Function.uncurry F)) (hG : Continuous (Function.uncurry G))
    (ha₁₁ : 0 ≤ a₁₁) (ha₁₂ : 0 ≤ a₁₂) (ha₁₃ : 0 ≤ a₁₃)
    (ha₂₁ : 0 ≤ a₂₁) (ha₂₂ : 0 ≤ a₂₂) (ha₂₃ : 0 ≤ a₂₃)
    (hF_growth : ∀ x y : X, ‖F x y‖ ≤ a₁₁ * ‖x‖ + a₁₂ * ‖y‖ + a₁₃)
    (hG_growth : ∀ x y : X, ‖G x y‖ ≤ a₂₁ * ‖x‖ + a₂₂ * ‖y‖ + a₂₃)
    (β : X) (x y : C(Set.Icc (0 : ℝ) T, X)) :
    ‖semiObsOp₁ S hT a b k F G hF hG β x y‖ ≤
      semiObsMatrix T C_A a k a₁₁ a₁₂ a₂₁ a₂₂ θ 0 0 * ‖x‖ +
        semiObsMatrix T C_A a k a₁₁ a₁₂ a₂₁ a₂₂ θ 0 1 * bieleckiNorm θ y +
        semiObsConst₁ T C_A a b k a₁₃ a₂₃ ‖β‖ := by
  have hCA_nn : 0 ≤ C_A := norm_CA_nonneg_of_bound_two_mul S hT hCA
  have hCA_Icc : ∀ r ∈ Set.Icc (0 : ℝ) T, ‖S.realOperator r‖ ≤ C_A :=
    fun r hr ↦ hCA r ⟨hr.1, by linarith [hr.2]⟩
  let wF := pairCompContinuousMap F hF x y
  let wG := pairCompContinuousMap G hG x y
  have hwF_bound : ∀ s : ℝ, ‖wF (Set.projIcc 0 T hT s)‖ ≤
      a₁₁ * ‖x‖ + a₁₂ * ‖y (Set.projIcc 0 T hT s)‖ + a₁₃ := fun s ↦ by
    have hx_s : ‖x (Set.projIcc 0 T hT s)‖ ≤ ‖x‖ := x.norm_coe_le_norm _
    have h0 := hF_growth (x (Set.projIcc 0 T hT s)) (y (Set.projIcc 0 T hT s))
    have h1 := mul_le_mul_of_nonneg_left hx_s ha₁₁
    have hwf : wF (Set.projIcc 0 T hT s) =
        F (x (Set.projIcc 0 T hT s)) (y (Set.projIcc 0 T hT s)) :=
      pairCompContinuousMap_apply F hF x y _
    rw [hwf]
    linarith
  have hwG_bound : ∀ s : ℝ, ‖wG (Set.projIcc 0 T hT s)‖ ≤
      a₂₁ * ‖x‖ + a₂₂ * ‖y (Set.projIcc 0 T hT s)‖ + a₂₃ := fun s ↦ by
    have hx_s : ‖x (Set.projIcc 0 T hT s)‖ ≤ ‖x‖ := x.norm_coe_le_norm _
    have h0 := hG_growth (x (Set.projIcc 0 T hT s)) (y (Set.projIcc 0 T hT s))
    have h1 := mul_le_mul_of_nonneg_left hx_s ha₂₁
    have hwg : wG (Set.projIcc 0 T hT s) =
        G (x (Set.projIcc 0 T hT s)) (y (Set.projIcc 0 T hT s)) :=
      pairCompContinuousMap_apply G hG x y _
    rw [hwg]
    linarith
  have hint_y : ∫ s in (0 : ℝ)..T, ‖(y (Set.projIcc 0 T hT s))‖ ≤
      bieleckiNorm θ y * expPosFactor T θ := by
    rw [expPosFactor_eq_integral]
    exact integral_norm_le_bieleckiNorm_mul hT θ y
  have hint_wF : ∫ s in (0 : ℝ)..T, ‖wF (Set.projIcc 0 T hT s)‖ ≤
      T * a₁₁ * ‖x‖ + a₁₂ * (bieleckiNorm θ y * expPosFactor T θ) + T * a₁₃ := by
    have hf : IntervalIntegrable (fun s ↦ ‖wF (Set.projIcc 0 T hT s)‖) volume 0 T :=
      (wF.continuous.comp continuous_projIcc).norm.intervalIntegrable 0 T
    have hg : IntervalIntegrable
        (fun s ↦ (a₁₁ * ‖x‖ + a₁₃) + a₁₂ * ‖y (Set.projIcc 0 T hT s)‖) volume 0 T :=
      (continuous_const.add (continuous_const.mul
        (y.continuous.comp continuous_projIcc).norm)).intervalIntegrable 0 T
    have hmono := intervalIntegral.integral_mono_on hT hf hg fun s _ ↦ by
      linarith [hwF_bound s]
    have h1 : IntervalIntegrable (fun _ : ℝ ↦ a₁₁ * ‖x‖ + a₁₃) volume 0 T :=
      intervalIntegrable_const
    have h2 : IntervalIntegrable (fun s : ℝ ↦ a₁₂ * ‖y (Set.projIcc 0 T hT s)‖) volume 0 T :=
      (continuous_const.mul (y.continuous.comp continuous_projIcc).norm).intervalIntegrable 0 T
    rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const, smul_eq_mul, sub_zero,
      intervalIntegral.integral_const_mul] at hmono
    have hmul : a₁₂ * ∫ s in (0 : ℝ)..T, ‖y (Set.projIcc 0 T hT s)‖ ≤
        a₁₂ * (bieleckiNorm θ y * expPosFactor T θ) :=
      mul_le_mul_of_nonneg_left hint_y ha₁₂
    linarith [show T * (a₁₁ * ‖x‖ + a₁₃) = T * a₁₁ * ‖x‖ + T * a₁₃ by ring]
  have hint_wG : ∫ s in (0 : ℝ)..T, ‖wG (Set.projIcc 0 T hT s)‖ ≤
      T * a₂₁ * ‖x‖ + a₂₂ * (bieleckiNorm θ y * expPosFactor T θ) + T * a₂₃ := by
    have hf : IntervalIntegrable (fun s ↦ ‖wG (Set.projIcc 0 T hT s)‖) volume 0 T :=
      (wG.continuous.comp continuous_projIcc).norm.intervalIntegrable 0 T
    have hg : IntervalIntegrable
        (fun s ↦ (a₂₁ * ‖x‖ + a₂₃) + a₂₂ * ‖y (Set.projIcc 0 T hT s)‖) volume 0 T :=
      (continuous_const.add (continuous_const.mul
        (y.continuous.comp continuous_projIcc).norm)).intervalIntegrable 0 T
    have hmono := intervalIntegral.integral_mono_on hT hf hg fun s _ ↦ by
      linarith [hwG_bound s]
    have h1 : IntervalIntegrable (fun _ : ℝ ↦ a₂₁ * ‖x‖ + a₂₃) volume 0 T :=
      intervalIntegrable_const
    have h2 : IntervalIntegrable (fun s : ℝ ↦ a₂₂ * ‖y (Set.projIcc 0 T hT s)‖) volume 0 T :=
      (continuous_const.mul (y.continuous.comp continuous_projIcc).norm).intervalIntegrable 0 T
    rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const, smul_eq_mul, sub_zero,
      intervalIntegral.integral_const_mul] at hmono
    have hmul : a₂₂ * ∫ s in (0 : ℝ)..T, ‖y (Set.projIcc 0 T hT s)‖ ≤
        a₂₂ * (bieleckiNorm θ y * expPosFactor T θ) :=
      mul_le_mul_of_nonneg_left hint_y ha₂₂
    linarith [show T * (a₂₁ * ‖x‖ + a₂₃) = T * a₂₁ * ‖x‖ + T * a₂₃ by ring]
  have hM_nn := semiObsMatrix_nonneg hT hCA_nn ha.le hk.le ha₁₁ ha₁₂ ha₂₁ ha₂₂ (θ := θ)
  have hC1_nn := semiObsConst₁_nonneg hT hCA_nn ha.le hb.le hk.le ha₁₃ ha₂₃ (norm_nonneg β)
  refine (ContinuousMap.norm_le _ (add_nonneg (add_nonneg
    (mul_nonneg (hM_nn 0 0) (norm_nonneg _))
    (mul_nonneg (hM_nn 0 1) (bieleckiNorm_nonneg θ _))) hC1_nn)).mpr fun t ↦ ?_
  rw [semiObsOp₁_apply]
  have htT : (t : ℝ) + T ∈ Set.Icc (0 : ℝ) (2 * T) := ⟨add_nonneg t.2.1 hT, by linarith [t.2.2]⟩
  have ht_mem : (t : ℝ) ∈ Set.Icc (0 : ℝ) (2 * T) := ⟨t.2.1, by linarith [t.2.2]⟩
  have hterm1 : ‖(1 / a) • S.realOperator ((t : ℝ) + T) (x (iccZero hT) - k • β)‖ ≤
      (1 / a) * C_A * (‖x‖ + k * ‖β‖) := by
    rw [norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr ha.le)]
    have hdiff : ‖x (iccZero hT) - k • β‖ ≤ ‖x‖ + k * ‖β‖ :=
      (norm_sub_le _ _).trans (add_le_add (x.norm_coe_le_norm _)
        (by rw [norm_smul, Real.norm_of_nonneg hk.le]))
    have hle := mul_le_mul_of_nonneg_left (((S.realOperator _).le_opNorm _).trans
      (mul_le_mul (hCA _ htT) hdiff (norm_nonneg _) hCA_nn)) (one_div_nonneg.mpr ha.le)
    linarith [show (1 / a) * (C_A * (‖x‖ + k * ‖β‖)) = (1 / a) * C_A * (‖x‖ + k * ‖β‖) by ring]
  have hterm2 : ‖(k * (b / a)) • S.realOperator (t : ℝ) β‖ ≤ (k * (b / a)) * C_A * ‖β‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    calc (k * (b / a)) * ‖S.realOperator (t : ℝ) β‖
        ≤ (k * (b / a)) * (C_A * ‖β‖) := mul_le_mul_of_nonneg_left
          (((S.realOperator _).le_opNorm _).trans (mul_le_mul_of_nonneg_right
            (hCA _ ht_mem) (norm_nonneg _))) (by positivity)
      _ = (k * (b / a)) * C_A * ‖β‖ := by ring
  have hterm3 : ‖duhamelIcc S hT wF t‖ ≤
      C_A * (T * a₁₁ * ‖x‖ + a₁₂ * (bieleckiNorm θ y * expPosFactor T θ) + T * a₁₃) := by
    have hint_f : IntervalIntegrable (fun s ↦ ‖wF (Set.projIcc 0 T hT s)‖) volume 0 T :=
      (wF.continuous.comp continuous_projIcc).norm.intervalIntegrable 0 T
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hint_f.mono_set (by
        rw [Set.uIcc_of_le t.2.1, Set.uIcc_of_le hT]; exact Set.Icc_subset_Icc le_rfl t.2.2))
      (hint_f.mono_set (by
        rw [Set.uIcc_of_le t.2.2, Set.uIcc_of_le hT]; exact Set.Icc_subset_Icc t.2.1 le_rfl))
    have hrem : 0 ≤ ∫ s in (t : ℝ)..T, ‖wF (Set.projIcc 0 T hT s)‖ :=
      intervalIntegral.integral_nonneg t.2.2 fun s _ ↦ norm_nonneg _
    have hle_T : ∫ s in (0 : ℝ)..(t : ℝ), ‖wF (Set.projIcc 0 T hT s)‖ ≤
        ∫ s in (0 : ℝ)..T, ‖wF (Set.projIcc 0 T hT s)‖ := by linarith
    exact (norm_duhamelIcc_apply_le_integral S hT hCA_Icc wF t).trans
      (mul_le_mul_of_nonneg_left (hle_T.trans hint_wF) hCA_nn)
  have hterm4 : ‖(1 / a) • ∫ s in (0 : ℝ)..T, S.realOperator ((t : ℝ) + T - s)
        ((wF - k • wG) (Set.projIcc 0 T hT s))‖ ≤
      (1 / a) * C_A * ((T * a₁₁ * ‖x‖ + a₁₂ * (bieleckiNorm θ y * expPosFactor T θ) + T * a₁₃) +
        k * (T * a₂₁ * ‖x‖ + a₂₂ * (bieleckiNorm θ y * expPosFactor T θ) + T * a₂₃)) := by
    rw [norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr ha.le)]
    have hu : Continuous (fun p : ℝ × X ↦ S.realOperator p.1 p.2) :=
      continuousOn_univ.mp (S.continuousOn_realOperator_apply
        continuous_fst.continuousOn continuous_snd.continuousOn)
    have hcont_l : Continuous (fun s : ℝ ↦
        S.realOperator ((t : ℝ) + T - s) ((wF - k • wG) (Set.projIcc 0 T hT s))) :=
      hu.comp ((continuous_const.sub continuous_id).prodMk
        ((wF - k • wG).continuous.comp continuous_projIcc))
    have hcont_r : Continuous (fun s : ℝ ↦
        C_A * (‖wF (Set.projIcc 0 T hT s)‖ + k * ‖wG (Set.projIcc 0 T hT s)‖)) :=
      continuous_const.mul ((wF.continuous.comp continuous_projIcc).norm.add
        (continuous_const.mul (wG.continuous.comp continuous_projIcc).norm))
    have h1 : IntervalIntegrable (fun s : ℝ ↦ ‖wF (Set.projIcc 0 T hT s)‖) volume 0 T :=
      (wF.continuous.comp continuous_projIcc).norm.intervalIntegrable 0 T
    have h2 : IntervalIntegrable (fun s : ℝ ↦ k * ‖wG (Set.projIcc 0 T hT s)‖) volume 0 T :=
      (continuous_const.mul (wG.continuous.comp continuous_projIcc).norm).intervalIntegrable 0 T
    have hint_bound : ‖∫ s in (0 : ℝ)..T,
          S.realOperator ((t : ℝ) + T - s) ((wF - k • wG) (Set.projIcc 0 T hT s))‖ ≤
        C_A * ((T * a₁₁ * ‖x‖ + a₁₂ * (bieleckiNorm θ y * expPosFactor T θ) + T * a₁₃) +
          k * (T * a₂₁ * ‖x‖ + a₂₂ * (bieleckiNorm θ y * expPosFactor T θ) + T * a₂₃)) := by
      calc ‖∫ s in (0 : ℝ)..T, S.realOperator ((t : ℝ) + T - s)
            ((wF - k • wG) (Set.projIcc 0 T hT s))‖
          ≤ ∫ s in (0 : ℝ)..T, ‖S.realOperator ((t : ℝ) + T - s)
              ((wF - k • wG) (Set.projIcc 0 T hT s))‖ :=
            intervalIntegral.norm_integral_le_integral_norm hT
        _ ≤ ∫ s in (0 : ℝ)..T,
              C_A * (‖wF (Set.projIcc 0 T hT s)‖ + k * ‖wG (Set.projIcc 0 T hT s)‖) := by
            refine intervalIntegral.integral_mono_on hT (hcont_l.norm.intervalIntegrable 0 T)
              (hcont_r.intervalIntegrable 0 T) fun s hs ↦ ?_
            have hts : (t : ℝ) + T - s ∈ Set.Icc (0 : ℝ) (2 * T) :=
              ⟨by linarith [t.2.1, hs.2], by linarith [t.2.2, hs.1]⟩
            have hnorm_fg : ‖(wF - k • wG) (Set.projIcc 0 T hT s)‖ ≤
                ‖wF (Set.projIcc 0 T hT s)‖ + k * ‖wG (Set.projIcc 0 T hT s)‖ := by
              simp only [ContinuousMap.sub_apply, ContinuousMap.smul_apply]
              have hsm := norm_smul k (wG (Set.projIcc 0 T hT s))
              rw [Real.norm_of_nonneg hk.le] at hsm
              linarith [norm_sub_le (wF (Set.projIcc 0 T hT s))
                (k • wG (Set.projIcc 0 T hT s))]
            exact ((S.realOperator _).le_opNorm _).trans
              (mul_le_mul (hCA _ hts) hnorm_fg (norm_nonneg _) hCA_nn)
        _ = C_A * ((∫ s in (0 : ℝ)..T, ‖wF (Set.projIcc 0 T hT s)‖) +
              k * ∫ s in (0 : ℝ)..T, ‖wG (Set.projIcc 0 T hT s)‖) := by
            rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add h1 h2,
              intervalIntegral.integral_const_mul]
        _ ≤ C_A * ((T * a₁₁ * ‖x‖ + a₁₂ * (bieleckiNorm θ y * expPosFactor T θ) + T * a₁₃) +
              k * (T * a₂₁ * ‖x‖ + a₂₂ * (bieleckiNorm θ y * expPosFactor T θ) + T * a₂₃)) :=
            mul_le_mul_of_nonneg_left
              (add_le_add hint_wF (mul_le_mul_of_nonneg_left hint_wG hk.le)) hCA_nn
    calc (1 / a) * ‖∫ s in (0 : ℝ)..T, S.realOperator ((t : ℝ) + T - s)
            ((wF - k • wG) (Set.projIcc 0 T hT s))‖
        ≤ (1 / a) * (C_A * ((T * a₁₁ * ‖x‖ + a₁₂ * (bieleckiNorm θ y * expPosFactor T θ) +
            T * a₁₃) + k * (T * a₂₁ * ‖x‖ + a₂₂ * (bieleckiNorm θ y * expPosFactor T θ) +
            T * a₂₃))) := mul_le_mul_of_nonneg_left hint_bound (one_div_nonneg.mpr ha.le)
      _ = (1 / a) * C_A * ((T * a₁₁ * ‖x‖ + a₁₂ * (bieleckiNorm θ y * expPosFactor T θ) +
            T * a₁₃) + k * (T * a₂₁ * ‖x‖ + a₂₂ * (bieleckiNorm θ y * expPosFactor T θ) +
            T * a₂₃)) := by ring
  have htri4 : ‖(1 / a) • S.realOperator ((t : ℝ) + T) (x (iccZero hT) - k • β) +
          (k * (b / a)) • S.realOperator (t : ℝ) β + duhamelIcc S hT wF t +
          (1 / a) • ∫ s in (0 : ℝ)..T, S.realOperator ((t : ℝ) + T - s)
            ((wF - k • wG) (Set.projIcc 0 T hT s))‖ ≤
        ‖(1 / a) • S.realOperator ((t : ℝ) + T) (x (iccZero hT) - k • β)‖ +
          ‖(k * (b / a)) • S.realOperator (t : ℝ) β‖ + ‖duhamelIcc S hT wF t‖ +
          ‖(1 / a) • ∫ s in (0 : ℝ)..T, S.realOperator ((t : ℝ) + T - s)
            ((wF - k • wG) (Set.projIcc 0 T hT s))‖ :=
    le_trans (norm_add_le _ _) (add_le_add (le_trans (norm_add_le _ _)
      (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
  calc ‖(1 / a) • S.realOperator ((t : ℝ) + T) (x (iccZero hT) - k • β) +
          (k * (b / a)) • S.realOperator (t : ℝ) β + duhamelIcc S hT wF t +
          (1 / a) • ∫ s in (0 : ℝ)..T, S.realOperator ((t : ℝ) + T - s)
            ((wF - k • wG) (Set.projIcc 0 T hT s))‖
      ≤ ‖(1 / a) • S.realOperator ((t : ℝ) + T) (x (iccZero hT) - k • β)‖ +
          ‖(k * (b / a)) • S.realOperator (t : ℝ) β‖ + ‖duhamelIcc S hT wF t‖ +
          ‖(1 / a) • ∫ s in (0 : ℝ)..T, S.realOperator ((t : ℝ) + T - s)
            ((wF - k • wG) (Set.projIcc 0 T hT s))‖ := htri4
    _ ≤ (1 / a) * C_A * (‖x‖ + k * ‖β‖) + (k * (b / a)) * C_A * ‖β‖ +
          C_A * (T * a₁₁ * ‖x‖ + a₁₂ * (bieleckiNorm θ y * expPosFactor T θ) + T * a₁₃) +
          (1 / a) * C_A * ((T * a₁₁ * ‖x‖ + a₁₂ * (bieleckiNorm θ y * expPosFactor T θ) +
            T * a₁₃) + k * (T * a₂₁ * ‖x‖ + a₂₂ * (bieleckiNorm θ y * expPosFactor T θ) +
            T * a₂₃)) :=
        add_le_add (add_le_add (add_le_add hterm1 hterm2) hterm3) hterm4
    _ = semiObsMatrix T C_A a k a₁₁ a₁₂ a₂₁ a₂₂ θ 0 0 * ‖x‖ +
          semiObsMatrix T C_A a k a₁₁ a₁₂ a₂₁ a₂₂ θ 0 1 * bieleckiNorm θ y +
          semiObsConst₁ T C_A a b k a₁₃ a₂₃ ‖β‖ := by
        simp only [semiObsMatrix_zero_zero, semiObsMatrix_zero_one, semiObsConst₁]
        field_simp [ha.ne']
        ring

/-- Bielecki-norm affine growth bound for `semiObsOp₂` in terms of row `1` of `semiObsMatrix` and
`semiObsConst₂`. -/
lemma bieleckiNorm_semiObsOp₂_le
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    {T a k C_A a₁₁ a₁₂ a₂₁ a₂₂ a₂₃ θ : ℝ}
    (hT : 0 ≤ T) (hθ : 0 ≤ θ)
    (hCA : ∀ t ∈ Set.Icc (0 : ℝ) (2 * T), ‖S.realOperator t‖ ≤ C_A)
    {G : X → X → X} (hG : Continuous (Function.uncurry G))
    (ha₂₁ : 0 ≤ a₂₁) (ha₂₂ : 0 ≤ a₂₂) (ha₂₃ : 0 ≤ a₂₃)
    (hG_growth : ∀ x y : X, ‖G x y‖ ≤ a₂₁ * ‖x‖ + a₂₂ * ‖y‖ + a₂₃)
    (β : X) (x y : C(Set.Icc (0 : ℝ) T, X)) :
    bieleckiNorm θ (semiObsOp₂ S hT G hG β x y) ≤
      semiObsMatrix T C_A a k a₁₁ a₁₂ a₂₁ a₂₂ θ 1 0 * ‖x‖ +
        semiObsMatrix T C_A a k a₁₁ a₁₂ a₂₁ a₂₂ θ 1 1 * bieleckiNorm θ y +
        semiObsConst₂ T C_A a₂₃ ‖β‖ := by
  have hCA_nn : 0 ≤ C_A := norm_CA_nonneg_of_bound_two_mul S hT hCA
  have hCA_Icc : ∀ r ∈ Set.Icc (0 : ℝ) T, ‖S.realOperator r‖ ≤ C_A :=
    fun r hr ↦ hCA r ⟨hr.1, by linarith [hr.2]⟩
  let wG := pairCompContinuousMap G hG x y
  refine (bieleckiNorm_le_iff (add_nonneg (add_nonneg
    (mul_nonneg (mul_nonneg hCA_nn (mul_nonneg hT ha₂₁)) (norm_nonneg _))
    (mul_nonneg (mul_nonneg hCA_nn (mul_nonneg ha₂₂ (expNegFactor_nonneg hT θ)))
      (bieleckiNorm_nonneg θ _)))
    (semiObsConst₂_nonneg hT hCA_nn ha₂₃ (norm_nonneg β))) _).mpr fun t ↦ ?_
  rw [semiObsOp₂_apply]
  have hint_t : ∫ s in (0 : ℝ)..(t : ℝ), ‖wG (Set.projIcc 0 T hT s)‖ ≤
      (t : ℝ) * a₂₁ * ‖x‖ + a₂₂ * (∫ s in (0 : ℝ)..(t : ℝ), ‖y (Set.projIcc 0 T hT s)‖) +
        (t : ℝ) * a₂₃ := by
    have hf : IntervalIntegrable (fun s ↦ ‖wG (Set.projIcc 0 T hT s)‖) volume 0 (t : ℝ) :=
      (wG.continuous.comp continuous_projIcc).norm.intervalIntegrable 0 (t : ℝ)
    have hg : IntervalIntegrable
        (fun s ↦ (a₂₁ * ‖x‖ + a₂₃) + a₂₂ * ‖y (Set.projIcc 0 T hT s)‖) volume 0 (t : ℝ) :=
      (continuous_const.add (continuous_const.mul
        (y.continuous.comp continuous_projIcc).norm)).intervalIntegrable 0 (t : ℝ)
    have hmono := intervalIntegral.integral_mono_on t.2.1 hf hg fun s _ ↦ by
      have hx_s : ‖x (Set.projIcc 0 T hT s)‖ ≤ ‖x‖ := x.norm_coe_le_norm _
      have h0 := hG_growth (x (Set.projIcc 0 T hT s)) (y (Set.projIcc 0 T hT s))
      have h1 := mul_le_mul_of_nonneg_left hx_s ha₂₁
      have hwg : wG (Set.projIcc 0 T hT s) =
          G (x (Set.projIcc 0 T hT s)) (y (Set.projIcc 0 T hT s)) :=
        pairCompContinuousMap_apply G hG x y _
      rw [hwg]
      linarith
    have h1 : IntervalIntegrable (fun _ : ℝ ↦ a₂₁ * ‖x‖ + a₂₃) volume 0 (t : ℝ) :=
      intervalIntegrable_const
    have h2 : IntervalIntegrable (fun s : ℝ ↦ a₂₂ * ‖y (Set.projIcc 0 T hT s)‖)
        volume 0 (t : ℝ) :=
      (continuous_const.mul (y.continuous.comp continuous_projIcc).norm).intervalIntegrable
        0 (t : ℝ)
    rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const, smul_eq_mul, sub_zero,
      intervalIntegral.integral_const_mul] at hmono
    linarith [show (t : ℝ) * (a₂₁ * ‖x‖ + a₂₃) = (t : ℝ) * a₂₁ * ‖x‖ + (t : ℝ) * a₂₃ by ring]
  have ht_mem : (t : ℝ) ∈ Set.Icc (0 : ℝ) (2 * T) := ⟨t.2.1, by linarith [t.2.2]⟩
  have hnorm_pt : ‖S.realOperator (t : ℝ) β + duhamelIcc S hT wG t‖ ≤
      C_A * ‖β‖ + C_A * ((t : ℝ) * a₂₁ * ‖x‖ +
        a₂₂ * (∫ s in (0 : ℝ)..(t : ℝ), ‖y (Set.projIcc 0 T hT s)‖) + (t : ℝ) * a₂₃) :=
    (norm_add_le _ _).trans (add_le_add
      (((S.realOperator _).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hCA _ ht_mem)
        (norm_nonneg _)))
      ((norm_duhamelIcc_apply_le_integral S hT hCA_Icc wG t).trans
        (mul_le_mul_of_nonneg_left hint_t hCA_nn)))
  have hexp1 : Real.exp (-θ * (t : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [t.2.1])
  have hexp_t : Real.exp (-θ * (t : ℝ)) * (t : ℝ) ≤ T :=
    (mul_le_of_le_one_left t.2.1 hexp1).trans t.2.2
  have hexp_int : Real.exp (-θ * (t : ℝ)) *
      (∫ s in (0 : ℝ)..(t : ℝ), ‖y (Set.projIcc 0 T hT s)‖) ≤
      bieleckiNorm θ y * expNegFactor T θ := by
    rw [expNegFactor_eq_integral]
    exact exp_neg_mul_integral_norm_le_bieleckiNorm_mul hT θ y t
  have hring : Real.exp (-θ * (t : ℝ)) * (C_A * ‖β‖ + C_A * ((t : ℝ) * a₂₁ * ‖x‖ +
        a₂₂ * (∫ s in (0 : ℝ)..(t : ℝ), ‖y (Set.projIcc 0 T hT s)‖) + (t : ℝ) * a₂₃)) =
      C_A * ‖β‖ * Real.exp (-θ * (t : ℝ)) +
        C_A * ((a₂₁ * ‖x‖ + a₂₃) * (Real.exp (-θ * (t : ℝ)) * (t : ℝ)) +
          a₂₂ * (Real.exp (-θ * (t : ℝ)) *
            ∫ s in (0 : ℝ)..(t : ℝ), ‖y (Set.projIcc 0 T hT s)‖)) := by ring
  calc Real.exp (-θ * (t : ℝ)) * ‖S.realOperator (t : ℝ) β + duhamelIcc S hT wG t‖
      ≤ Real.exp (-θ * (t : ℝ)) * (C_A * ‖β‖ + C_A * ((t : ℝ) * a₂₁ * ‖x‖ +
          a₂₂ * (∫ s in (0 : ℝ)..(t : ℝ), ‖y (Set.projIcc 0 T hT s)‖) + (t : ℝ) * a₂₃)) :=
        mul_le_mul_of_nonneg_left hnorm_pt (Real.exp_nonneg _)
    _ = C_A * ‖β‖ * Real.exp (-θ * (t : ℝ)) +
          C_A * ((a₂₁ * ‖x‖ + a₂₃) * (Real.exp (-θ * (t : ℝ)) * (t : ℝ)) +
            a₂₂ * (Real.exp (-θ * (t : ℝ)) *
              ∫ s in (0 : ℝ)..(t : ℝ), ‖y (Set.projIcc 0 T hT s)‖)) := hring
    _ ≤ C_A * ‖β‖ * 1 +
          C_A * ((a₂₁ * ‖x‖ + a₂₃) * T + a₂₂ * (bieleckiNorm θ y * expNegFactor T θ)) := by
        refine add_le_add (mul_le_mul_of_nonneg_left hexp1 (mul_nonneg hCA_nn (norm_nonneg _)))
          (mul_le_mul_of_nonneg_left (add_le_add
            (mul_le_mul_of_nonneg_left hexp_t (by positivity))
            (mul_le_mul_of_nonneg_left hexp_int ha₂₂)) hCA_nn)
    _ = semiObsMatrix T C_A a k a₁₁ a₁₂ a₂₁ a₂₂ θ 1 0 * ‖x‖ +
          semiObsMatrix T C_A a k a₁₁ a₁₂ a₂₁ a₂₂ θ 1 1 * bieleckiNorm θ y +
          semiObsConst₂ T C_A a₂₃ ‖β‖ := by
        simp only [semiObsMatrix_one_zero, semiObsMatrix_one_one, semiObsConst₂]; ring

/-- Joint continuity of `semiObsOp₁` on `C(Set.Icc (0 : ℝ) T, X) × WithBielecki θ T X`. -/
lemma continuous_semiObsOp₁_prod
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) {T : ℝ} (hT : 0 ≤ T)
    (a b k : ℝ) (F G : X → X → X)
    (hF : Continuous (Function.uncurry F)) (hG : Continuous (Function.uncurry G))
    (β : X) (θ : ℝ) :
    Continuous (fun p : C(Set.Icc (0 : ℝ) T, X) × WithBielecki θ T X ↦
      semiObsOp₁ S hT a b k F G hF hG β p.1 p.2.toContinuousMap) := by
  have hpair : Continuous (fun p : C(Set.Icc (0 : ℝ) T, X) × WithBielecki θ T X ↦
      (p.1, p.2.toContinuousMap)) :=
    continuous_fst.prodMk (continuous_toContinuousMap.comp continuous_snd)
  have hwF : Continuous (fun p : C(Set.Icc (0 : ℝ) T, X) × WithBielecki θ T X ↦
      pairCompContinuousMap F hF p.1 p.2.toContinuousMap) :=
    (continuous_pairCompContinuousMap hF).comp hpair
  have hwG : Continuous (fun p : C(Set.Icc (0 : ℝ) T, X) × WithBielecki θ T X ↦
      pairCompContinuousMap G hG p.1 p.2.toContinuousMap) :=
    (continuous_pairCompContinuousMap hG).comp hpair
  have hx0 : Continuous (fun p : C(Set.Icc (0 : ℝ) T, X) × WithBielecki θ T X ↦
      p.1 (iccZero hT)) :=
    (continuous_eval_const (iccZero hT)).comp continuous_fst
  have hinner : Continuous (fun p : C(Set.Icc (0 : ℝ) T, X) × WithBielecki θ T X ↦
      semiObsInnerVec S hT a b k F G hF hG β p.1 p.2.toContinuousMap) := by
    have h1 : Continuous (fun p : C(Set.Icc (0 : ℝ) T, X) × WithBielecki θ T X ↦
        (1 / a) • S.realOperator T (p.1 (iccZero hT) - k • β)) :=
      ((S.realOperator T).continuous.comp (hx0.sub continuous_const)).const_smul (1 / a)
    have h3 : Continuous (fun p : C(Set.Icc (0 : ℝ) T, X) × WithBielecki θ T X ↦
        (1 / a) • duhamelIcc S hT
          (pairCompContinuousMap F hF p.1 p.2.toContinuousMap -
            k • pairCompContinuousMap G hG p.1 p.2.toContinuousMap) (iccEnd hT)) :=
      ((continuous_eval_const (iccEnd hT)).comp
        ((continuous_duhamelIcc S hT).comp (hwF.sub (hwG.const_smul k)))).const_smul (1 / a)
    exact (h1.add continuous_const).add h3
  have horb : Continuous (fun p : C(Set.Icc (0 : ℝ) T, X) × WithBielecki θ T X ↦
      semigroupOrbit S T (semiObsInnerVec S hT a b k F G hF hG β p.1 p.2.toContinuousMap)) := by
    have heq : (fun p : C(Set.Icc (0 : ℝ) T, X) × WithBielecki θ T X ↦
        semigroupOrbit S T (semiObsInnerVec S hT a b k F G hF hG β p.1 p.2.toContinuousMap)) =
        (fun p ↦ semigroupOrbitCLM S T
          (semiObsInnerVec S hT a b k F G hF hG β p.1 p.2.toContinuousMap)) := by
      ext1 p; exact (semigroupOrbitCLM_apply S T _).symm
    rw [heq]
    exact (semigroupOrbitCLM S T).continuous.comp hinner
  exact horb.add ((continuous_duhamelIcc S hT).comp hwF)

/-- Joint continuity of `semiObsOp₂` into `WithBielecki θ T X` on
`C(Set.Icc (0 : ℝ) T, X) × WithBielecki θ T X`. -/
lemma continuous_semiObsOp₂_prod
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) {T : ℝ} (hT : 0 ≤ T)
    (G : X → X → X) (hG : Continuous (Function.uncurry G)) (β : X) (θ : ℝ) :
    Continuous (fun p : C(Set.Icc (0 : ℝ) T, X) × WithBielecki θ T X ↦
      WithBielecki.ofContinuousMap (θ := θ)
        (semiObsOp₂ S hT G hG β p.1 p.2.toContinuousMap)) := by
  have hpair : Continuous (fun p : C(Set.Icc (0 : ℝ) T, X) × WithBielecki θ T X ↦
      (p.1, p.2.toContinuousMap)) :=
    continuous_fst.prodMk (continuous_toContinuousMap.comp continuous_snd)
  have hwG : Continuous (fun p : C(Set.Icc (0 : ℝ) T, X) × WithBielecki θ T X ↦
      pairCompContinuousMap G hG p.1 p.2.toContinuousMap) :=
    (continuous_pairCompContinuousMap hG).comp hpair
  exact continuous_ofContinuousMap.comp
    (continuous_const.add ((continuous_duhamelIcc S hT).comp hwG))

/-- Precompactness in `C(Set.Icc (0 : ℝ) T, X)` of the image of a bounded set `D` under
`semiObsOp₁` when `S` is a compact `C₀`-semigroup and `F, G` have affine linear growth. -/
lemma isCompact_closure_image_semiObsOp₁
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) {T : ℝ} (hT : 0 < T)
    (a b k a₁₁ a₁₂ a₁₃ a₂₁ a₂₂ a₂₃ : ℝ)
    {F G : X → X → X}
    (hF : Continuous (Function.uncurry F)) (hG : Continuous (Function.uncurry G))
    (ha₁₁ : 0 ≤ a₁₁) (ha₁₂ : 0 ≤ a₁₂) (ha₁₃ : 0 ≤ a₁₃)
    (ha₂₁ : 0 ≤ a₂₁) (ha₂₂ : 0 ≤ a₂₂) (ha₂₃ : 0 ≤ a₂₃)
    (hF_growth : ∀ x y : X, ‖F x y‖ ≤ a₁₁ * ‖x‖ + a₁₂ * ‖y‖ + a₁₃)
    (hG_growth : ∀ x y : X, ‖G x y‖ ≤ a₂₁ * ‖x‖ + a₂₂ * ‖y‖ + a₂₃)
    (hS_compact : IsCompactSemigroup S) (β : X) {θ R₁ R₂ : ℝ} (hθ : 0 ≤ θ)
    (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂)
    {D : Set (C(Set.Icc (0 : ℝ) T, X) × WithBielecki θ T X)}
    (hD : ∀ p ∈ D, ‖p.1‖ ≤ R₁ ∧ ‖p.2‖ ≤ R₂) :
    IsCompact (closure ((fun p : C(Set.Icc (0 : ℝ) T, X) × WithBielecki θ T X ↦
      semiObsOp₁ S hT.le a b k F G hF hG β p.1 p.2.toContinuousMap) '' D)) := by
  let R₂' : ℝ := Real.exp (θ * T) * R₂
  have hy_unif : ∀ p ∈ D, ‖p.2.toContinuousMap‖ ≤ R₂' := fun p hp ↦ by
    have hnb :
        ‖p.2.toContinuousMap‖ ≤ Real.exp (max 0 (θ * T)) * bieleckiNorm θ p.2.toContinuousMap :=
      norm_le_exp_max_mul_bieleckiNorm θ p.2.toContinuousMap
    rw [max_eq_right (mul_nonneg hθ hT.le)] at hnb
    exact hnb.trans (mul_le_mul_of_nonneg_left (hD p hp).2 (Real.exp_nonneg _))
  let B_F : ℝ := a₁₁ * R₁ + a₁₂ * R₂' + a₁₃
  let B_G : ℝ := a₂₁ * R₁ + a₂₂ * R₂' + a₂₃
  have hR₂' : 0 ≤ R₂' := mul_nonneg (Real.exp_nonneg _) hR₂
  have hB_F : 0 ≤ B_F := by positivity
  let W_F : Set C(Set.Icc (0 : ℝ) T, X) :=
    (fun p : C(Set.Icc (0 : ℝ) T, X) × WithBielecki θ T X ↦
      pairCompContinuousMap F hF p.1 p.2.toContinuousMap) '' D
  have hW_F_bdd : Bornology.IsBounded W_F := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨B_F, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    refine (ContinuousMap.norm_le _ hB_F).mpr fun s ↦ ?_
    simp only [pairCompContinuousMap_apply]
    have h0 := hF_growth (p.1 s) (p.2.toContinuousMap s)
    have hx := mul_le_mul_of_nonneg_left ((p.1.norm_coe_le_norm s).trans (hD p hp).1) ha₁₁
    have hy := mul_le_mul_of_nonneg_left
      ((p.2.toContinuousMap.norm_coe_le_norm s).trans (hy_unif p hp)) ha₁₂
    linarith
  let W_FG : Set C(Set.Icc (0 : ℝ) T, X) :=
    (fun p : C(Set.Icc (0 : ℝ) T, X) × WithBielecki θ T X ↦
      pairCompContinuousMap F hF p.1 p.2.toContinuousMap -
        k • pairCompContinuousMap G hG p.1 p.2.toContinuousMap) '' D
  have hW_FG_bdd : Bornology.IsBounded W_FG := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨B_F + |k| * B_G, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    refine (ContinuousMap.norm_le _ (by positivity)).mpr fun s ↦ ?_
    simp only [ContinuousMap.sub_apply, ContinuousMap.smul_apply, pairCompContinuousMap_apply]
    have hFs : ‖F (p.1 s) (p.2.toContinuousMap s)‖ ≤ B_F := by
      have h0 := hF_growth (p.1 s) (p.2.toContinuousMap s)
      have hx := mul_le_mul_of_nonneg_left ((p.1.norm_coe_le_norm s).trans (hD p hp).1) ha₁₁
      have hy := mul_le_mul_of_nonneg_left
        ((p.2.toContinuousMap.norm_coe_le_norm s).trans (hy_unif p hp)) ha₁₂
      linarith
    have hGs : ‖G (p.1 s) (p.2.toContinuousMap s)‖ ≤ B_G := by
      have h0 := hG_growth (p.1 s) (p.2.toContinuousMap s)
      have hx := mul_le_mul_of_nonneg_left ((p.1.norm_coe_le_norm s).trans (hD p hp).1) ha₂₁
      have hy := mul_le_mul_of_nonneg_left
        ((p.2.toContinuousMap.norm_coe_le_norm s).trans (hy_unif p hp)) ha₂₂
      linarith
    calc ‖F (p.1 s) (p.2.toContinuousMap s) - k • G (p.1 s) (p.2.toContinuousMap s)‖
        ≤ ‖F (p.1 s) (p.2.toContinuousMap s)‖ + ‖k • G (p.1 s) (p.2.toContinuousMap s)‖ :=
          norm_sub_le _ _
      _ = ‖F (p.1 s) (p.2.toContinuousMap s)‖ + |k| * ‖G (p.1 s) (p.2.toContinuousMap s)‖ := by
          rw [norm_smul, Real.norm_eq_abs]
      _ ≤ B_F + |k| * B_G := add_le_add hFs (mul_le_mul_of_nonneg_left hGs (abs_nonneg k))
  let r₀ : ℝ := R₁ + |k| * ‖β‖
  let K_S : Set X := closure ((S.realOperator T : X →ₗ[ℝ] X) '' Metric.closedBall 0 r₀)
  have hK_S : IsCompact K_S :=
    (hS_compact.isCompactOperator_realOperator hT).isCompact_closure_image_closedBall
      (f := (S.realOperator T : X →ₗ[ℝ] X)) r₀
  let K_D1 : Set X := closure ((fun w : C(Set.Icc (0 : ℝ) T, X) ↦
    duhamelIcc S hT.le w (iccEnd hT.le)) '' W_FG)
  have hK_D1 : IsCompact K_D1 :=
    hS_compact.isCompact_closure_duhamel_eval hT.le (iccEnd hT.le) hW_FG_bdd
  let K_in : Set X := (fun q : X × X ↦ (1 / a) • q.1 + (k * (b / a)) • β + (1 / a) • q.2) ''
    (K_S ×ˢ K_D1)
  have hK_in : IsCompact K_in := (hK_S.prod hK_D1).image
    (((continuous_fst.const_smul (1 / a)).add continuous_const).add
      (continuous_snd.const_smul (1 / a)))
  let K_orb : Set C(Set.Icc (0 : ℝ) T, X) := (semigroupOrbitCLM S T) '' K_in
  have hK_orb : IsCompact K_orb := hK_in.image (semigroupOrbitCLM S T).continuous
  let K_D2 : Set C(Set.Icc (0 : ℝ) T, X) := closure (duhamelIcc S hT.le '' W_F)
  have hK_D2 : IsCompact K_D2 := hS_compact.isCompact_closure_image_duhamelIcc hT.le hW_F_bdd
  let K_tot : Set C(Set.Icc (0 : ℝ) T, X) := (fun q ↦ q.1 + q.2) '' (K_orb ×ˢ K_D2)
  have hK_tot : IsCompact K_tot := (hK_orb.prod hK_D2).image continuous_add
  refine hK_tot.of_isClosed_subset isClosed_closure (closure_minimal ?_ hK_tot.isClosed)
  rintro _ ⟨p, hp, rfl⟩
  have hx0_ball : p.1 (iccZero hT.le) - k • β ∈ Metric.closedBall 0 r₀ := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hnorm_p1 : ‖p.1 (iccZero hT.le)‖ ≤ R₁ := (p.1.norm_coe_le_norm _).trans (hD p hp).1
    have hnorm_k : ‖k • β‖ = |k| * ‖β‖ := by rw [norm_smul, Real.norm_eq_abs]
    linarith [norm_sub_le (p.1 (iccZero hT.le)) (k • β)]
  have h1_mem : S.realOperator T (p.1 (iccZero hT.le) - k • β) ∈ K_S :=
    subset_closure ⟨p.1 (iccZero hT.le) - k • β, hx0_ball, rfl⟩
  have h2_mem : duhamelIcc S hT.le (pairCompContinuousMap F hF p.1 p.2.toContinuousMap -
      k • pairCompContinuousMap G hG p.1 p.2.toContinuousMap) (iccEnd hT.le) ∈ K_D1 :=
    subset_closure ⟨_, ⟨p, hp, rfl⟩, rfl⟩
  have hin_mem : semiObsInnerVec S hT.le a b k F G hF hG β p.1 p.2.toContinuousMap ∈ K_in :=
    ⟨(S.realOperator T (p.1 (iccZero hT.le) - k • β),
      duhamelIcc S hT.le (pairCompContinuousMap F hF p.1 p.2.toContinuousMap -
        k • pairCompContinuousMap G hG p.1 p.2.toContinuousMap) (iccEnd hT.le)),
      ⟨h1_mem, h2_mem⟩, rfl⟩
  have horb_mem : semigroupOrbit S T
      (semiObsInnerVec S hT.le a b k F G hF hG β p.1 p.2.toContinuousMap) ∈ K_orb :=
    ⟨_, hin_mem, semigroupOrbitCLM_apply S T _⟩
  have hduh_mem : duhamelIcc S hT.le (pairCompContinuousMap F hF p.1 p.2.toContinuousMap) ∈ K_D2 :=
    subset_closure ⟨_, ⟨p, hp, rfl⟩, rfl⟩
  exact ⟨(semigroupOrbit S T (semiObsInnerVec S hT.le a b k F G hF hG β p.1 p.2.toContinuousMap),
    duhamelIcc S hT.le (pairCompContinuousMap F hF p.1 p.2.toContinuousMap)),
    ⟨horb_mem, hduh_mem⟩, rfl⟩

/-- Precompactness in `WithBielecki θ T X` of the image of a bounded set `D` under `semiObsOp₂`
when `S` is a compact `C₀`-semigroup and `G` has affine linear growth. -/
lemma isCompact_closure_image_semiObsOp₂
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) {T : ℝ} (hT : 0 ≤ T)
    (a₂₁ a₂₂ a₂₃ : ℝ) {G : X → X → X} (hG : Continuous (Function.uncurry G))
    (ha₂₁ : 0 ≤ a₂₁) (ha₂₂ : 0 ≤ a₂₂) (ha₂₃ : 0 ≤ a₂₃)
    (hG_growth : ∀ x y : X, ‖G x y‖ ≤ a₂₁ * ‖x‖ + a₂₂ * ‖y‖ + a₂₃)
    (hS_compact : IsCompactSemigroup S) (β : X) {θ R₁ R₂ : ℝ} (hθ : 0 ≤ θ)
    (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂)
    {D : Set (C(Set.Icc (0 : ℝ) T, X) × WithBielecki θ T X)}
    (hD : ∀ p ∈ D, ‖p.1‖ ≤ R₁ ∧ ‖p.2‖ ≤ R₂) :
    IsCompact (closure ((fun p : C(Set.Icc (0 : ℝ) T, X) × WithBielecki θ T X ↦
      WithBielecki.ofContinuousMap (θ := θ)
        (semiObsOp₂ S hT G hG β p.1 p.2.toContinuousMap)) '' D)) := by
  let R₂' : ℝ := Real.exp (θ * T) * R₂
  have hy_unif : ∀ p ∈ D, ‖p.2.toContinuousMap‖ ≤ R₂' := fun p hp ↦ by
    have hnb :
        ‖p.2.toContinuousMap‖ ≤ Real.exp (max 0 (θ * T)) * bieleckiNorm θ p.2.toContinuousMap :=
      norm_le_exp_max_mul_bieleckiNorm θ p.2.toContinuousMap
    rw [max_eq_right (mul_nonneg hθ hT)] at hnb
    exact hnb.trans (mul_le_mul_of_nonneg_left (hD p hp).2 (Real.exp_nonneg _))
  let B_G : ℝ := a₂₁ * R₁ + a₂₂ * R₂' + a₂₃
  have hR₂' : 0 ≤ R₂' := mul_nonneg (Real.exp_nonneg _) hR₂
  let W_G : Set C(Set.Icc (0 : ℝ) T, X) :=
    (fun p : C(Set.Icc (0 : ℝ) T, X) × WithBielecki θ T X ↦
      pairCompContinuousMap G hG p.1 p.2.toContinuousMap) '' D
  have hW_G_bdd : Bornology.IsBounded W_G := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨B_G, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    refine (ContinuousMap.norm_le _ (by positivity)).mpr fun s ↦ ?_
    simp only [pairCompContinuousMap_apply]
    have h0 := hG_growth (p.1 s) (p.2.toContinuousMap s)
    have hx := mul_le_mul_of_nonneg_left ((p.1.norm_coe_le_norm s).trans (hD p hp).1) ha₂₁
    have hy := mul_le_mul_of_nonneg_left
      ((p.2.toContinuousMap.norm_coe_le_norm s).trans (hy_unif p hp)) ha₂₂
    linarith
  let K_D : Set C(Set.Icc (0 : ℝ) T, X) := closure (duhamelIcc S hT '' W_G)
  have hK_D : IsCompact K_D := hS_compact.isCompact_closure_image_duhamelIcc hT hW_G_bdd
  let K_C : Set C(Set.Icc (0 : ℝ) T, X) := (fun u ↦ semigroupOrbit S T β + u) '' K_D
  have hK_C : IsCompact K_C := hK_D.image (continuous_const.add continuous_id)
  let K_B : Set (WithBielecki θ T X) := WithBielecki.ofContinuousMap '' K_C
  have hK_B : IsCompact K_B := hK_C.image continuous_ofContinuousMap
  refine hK_B.of_isClosed_subset isClosed_closure (closure_minimal ?_ hK_B.isClosed)
  rintro _ ⟨p, hp, rfl⟩
  refine ⟨semiObsOp₂ S hT G hG β p.1 p.2.toContinuousMap, ?_, rfl⟩
  exact ⟨duhamelIcc S hT (pairCompContinuousMap G hG p.1 p.2.toContinuousMap),
    subset_closure ⟨_, ⟨p, hp, rfl⟩, rfl⟩, rfl⟩

end CommonEstimates

section PerovExistence

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- Under global Lipschitz conditions on `F` and `G` and convergence to zero of `semiObsMatrix` for
some `θ ≥ 0`, for every scalar `b : ℝ` and prescribed initial state `β : X`, the semi-observability
mutual control problem admits a unique mild solution `(x, y)` in
`C(Set.Icc (0 : ℝ) T, X) × C(Set.Icc (0 : ℝ) T, X)` with `y (iccZero hT.le) = β`. -/
theorem existsUnique_mutualControlMildSolution_semiObservability
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    {T a k C_A a₁₁ a₁₂ a₂₁ a₂₂ : ℝ} (b : ℝ)
    (hT : 0 < T) (ha : 0 < a) (hk : 0 < k)
    (hCA : ∀ t ∈ Set.Icc (0 : ℝ) (2 * T), ‖S.realOperator t‖ ≤ C_A)
    {F G : X → X → X}
    (ha₁₁ : 0 ≤ a₁₁) (ha₁₂ : 0 ≤ a₁₂) (ha₂₁ : 0 ≤ a₂₁) (ha₂₂ : 0 ≤ a₂₂)
    (hF_lip : ∀ x x' y y' : X, ‖F x y - F x' y'‖ ≤ a₁₁ * ‖x - x'‖ + a₁₂ * ‖y - y'‖)
    (hG_lip : ∀ x x' y y' : X, ‖G x y - G x' y'‖ ≤ a₂₁ * ‖x - x'‖ + a₂₂ * ‖y - y'‖)
    (hM_conv : ∃ θ ≥ 0, IsConvergentToZero (semiObsMatrix T C_A a k a₁₁ a₁₂ a₂₁ a₂₂ θ))
    (β : X) :
    ∃! p : C(Set.Icc (0 : ℝ) T, X) × C(Set.Icc (0 : ℝ) T, X),
      IsMutualControlMildSolution S hT.le a b k F G p.1 p.2 ∧ p.2 (iccZero hT.le) = β := by
  have hF : Continuous (Function.uncurry F) := continuous_uncurry_of_lipschitz ha₁₁ ha₁₂ hF_lip
  have hG : Continuous (Function.uncurry G) := continuous_uncurry_of_lipschitz ha₂₁ ha₂₂ hG_lip
  obtain ⟨θ, hθ, hconv⟩ := hM_conv
  have hCA_nn : 0 ≤ C_A := norm_CA_nonneg_of_bound_two_mul S hT.le hCA
  let M := semiObsMatrix T C_A a k a₁₁ a₁₂ a₂₁ a₂₂ θ
  have hM_nn : ∀ i j, 0 ≤ M i j :=
    semiObsMatrix_nonneg hT.le hCA_nn ha.le hk.le ha₁₁ ha₁₂ ha₂₁ ha₂₂
  let X₁ := C(Set.Icc (0 : ℝ) T, X)
  let X₂ := {y : WithBielecki θ T X // y.toContinuousMap (iccZero hT.le) = β}
  have : Nonempty X₂ :=
    ⟨⟨WithBielecki.ofContinuousMap (ContinuousMap.const _ β), rfl⟩⟩
  let N₁ : X₁ × X₂ → X₁ := fun p ↦ semiObsOp₁ S hT.le a b k F G hF hG β p.1 p.2.1.toContinuousMap
  let N₂ : X₁ × X₂ → X₂ := fun p ↦
    ⟨WithBielecki.ofContinuousMap (semiObsOp₂ S hT.le G hG β p.1 p.2.1.toContinuousMap),
      semiObsOp₂_iccZero S hT.le G hG β p.1 p.2.1.toContinuousMap⟩
  have hcontr : ∀ x u : X₁, ∀ y v : X₂,
      dist (N₁ (x, y)) (N₁ (u, v)) ≤ M 0 0 * dist x u + M 0 1 * dist y v ∧
      dist (N₂ (x, y)) (N₂ (u, v)) ≤ M 1 0 * dist x u + M 1 1 * dist y v := by
    intro x u y v
    have hy_dist : dist y v = bieleckiNorm θ (y.1.toContinuousMap - v.1.toContinuousMap) :=
      (dist_withBielecki y.1 v.1).trans (bieleckiDist_def _ _ _)
    have h1 : dist (N₁ (x, y)) (N₁ (u, v)) ≤ M 0 0 * dist x u + M 0 1 * dist y v := by
      rw [dist_eq_norm, dist_eq_norm, hy_dist]
      exact norm_semiObsOp₁_sub_le S hT.le ha hk hCA hF hG ha₁₁ ha₁₂ ha₂₁ ha₂₂ hF_lip hG_lip
        β x u y.1.toContinuousMap v.1.toContinuousMap
    have h2 : dist (N₂ (x, y)) (N₂ (u, v)) ≤ M 1 0 * dist x u + M 1 1 * dist y v := by
      change dist (N₂ (x, y)).1 (N₂ (u, v)).1 ≤ _
      have hsub2 : dist (N₂ (x, y)).1 (N₂ (u, v)).1 =
          bieleckiNorm θ (semiObsOp₂ S hT.le G hG β x y.1.toContinuousMap -
            semiObsOp₂ S hT.le G hG β u v.1.toContinuousMap) :=
        (dist_withBielecki _ _).trans (bieleckiDist_def _ _ _)
      rw [hsub2, dist_eq_norm, hy_dist]
      exact bieleckiNorm_semiObsOp₂_sub_le S hT.le hθ hCA hG ha₂₁ ha₂₂ hG_lip
        β x u y.1.toContinuousMap v.1.toContinuousMap
    exact ⟨h1, h2⟩
  obtain ⟨⟨x, ⟨y, hy_init⟩⟩, hfp, hfp_uniq⟩ :=
    existsUnique_fixedPt_perov_prod_of_isConvergentToZero hM_nn hconv hcontr
  refine ⟨(x, y.toContinuousMap), ?_, ?_⟩
  · have hx_fp : x = semiObsOp₁ S hT.le a b k F G hF hG β x y.toContinuousMap :=
      congr_arg Prod.fst hfp
    have hy_fp : y.toContinuousMap = semiObsOp₂ S hT.le G hG β x y.toContinuousMap :=
      congr_arg (fun q : X₁ × X₂ ↦ q.2.1.toContinuousMap) hfp
    exact (isFixedPt_semiObsOp_iff_isMutualControlMildSolution_of_pos S hT.le ha b k hF hG
      β x y.toContinuousMap).mp ⟨hx_fp, hy_fp⟩
  · rintro ⟨x', y'⟩ hsol
    have hfp' := (isFixedPt_semiObsOp_iff_isMutualControlMildSolution_of_pos S hT.le ha b k hF hG
      β x' y').mpr hsol
    have hy'_init : (WithBielecki.ofContinuousMap (θ := θ) (T := T) y').toContinuousMap
        (iccZero hT.le) = β := by
      have h0 := DFunLike.congr_fun hfp'.2 (iccZero hT.le)
      rwa [semiObsOp₂_iccZero] at h0
    let q : X₁ × X₂ := (x', ⟨WithBielecki.ofContinuousMap y', hy'_init⟩)
    have hq : q = (N₁ q, N₂ q) := by
      refine Prod.ext hfp'.1 (Subtype.ext (WithBielecki.ext ?_))
      rw [toContinuousMap_ofContinuousMap, toContinuousMap_ofContinuousMap]
      exact hfp'.2
    have hq_eq := hfp_uniq q hq
    have hx'_eq : x' = x := congr_arg Prod.fst hq_eq
    have hy'_eq : y' = y.toContinuousMap := by
      have h := congr_arg (fun z : X₁ × X₂ ↦ z.2.1.toContinuousMap) hq_eq
      simpa only [q, toContinuousMap_ofContinuousMap] using h
    exact Prod.ext hx'_eq hy'_eq

end PerovExistence

end Papers.arxiv_2409_09805

end

end
