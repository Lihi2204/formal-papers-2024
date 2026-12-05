module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niclas Göring, Florian Hess, Manuel
   Brenner, Zahra Monfared, Daniel Durstewitz, "Out-of-Domain Generalization in Dynamical
   Systems Reconstruction", arXiv:2402.18377 (v1), https://arxiv.org/abs/2402.18377v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Papers.arxiv_2402_18377.Basics

import PaperLib.Analysis.ODE.BoundedLipschitzFlow
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Shared ODE and Flow Helpers for Discrepancy Counterexamples

This module provides shared finite-dimensional Euclidean flow builders, 1D asymptotic stability
and Lyapunov exponent lemmas, planar rotation flows, and almost-everywhere topological error
evaluation lemmas used across the counterexample modules for `arXiv:2402.18377v1`.

## Main declarations

- `mkVec1`, `mkVec2`, `coord0`, `emb0`, `coord2_0`, `coord2_1`, `bump45`, `bump916`
- `oneDimVecField`, `oneDimFlow`, `oneDimFlow_stable_eq_props`
- `twoDimFlow`, `planarRotationCLM`, `planarRotationFlow`
- `topologicalError_eq_zero_of_ae`, `topologicalError_eq_one_of_ae`
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2402_18377

section CoordinatesAndBumps

/-- Canonical embedding of a real scalar into `EuclideanSpace ℝ (Fin 1)`. -/
def mkVec1 (a : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  (WithLp.equiv 2 (Fin 1 → ℝ)).symm fun _ ↦ a

/-- Definitional equality for `mkVec1`. -/
lemma mkVec1_def (a : ℝ) : mkVec1 a = (WithLp.equiv 2 (Fin 1 → ℝ)).symm fun _ ↦ a := by
  rw [mkVec1]

/-- Coordinate evaluation of `mkVec1`. -/
@[simp, grind =]
lemma mkVec1_zero (a : ℝ) : mkVec1 a 0 = a := by rw [mkVec1_def]; rfl

/-- Coordinate reconstruction in `EuclideanSpace ℝ (Fin 1)`. -/
lemma eq_mkVec1 (x : EuclideanSpace ℝ (Fin 1)) : x = mkVec1 (x 0) := by
  ext i; fin_cases i; simp [mkVec1_zero]

/-- First coordinate linear map on `EuclideanSpace ℝ (Fin 1)`. -/
def coord0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).toContinuousLinearMap

/-- Evaluation of `coord0`. -/
@[simp, grind =]
lemma coord0_apply (x : EuclideanSpace ℝ (Fin 1)) : coord0 x = x 0 := by rw [coord0]; rfl

/-- Isometric embedding of `ℝ` into `EuclideanSpace ℝ (Fin 1)`. -/
def emb0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun _ : Fin 1 ↦ ContinuousLinearMap.id ℝ ℝ)

/-- Evaluation of `emb0`. -/
@[simp, grind =]
lemma emb0_apply (a : ℝ) : emb0 a = mkVec1 a := by rw [emb0, mkVec1_def]; rfl

/-- Measurability of `{x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Ico a b}`. -/
lemma measurableSet_coord0_Ico {a b : ℝ} :
    MeasurableSet {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Ico a b} :=
  measurableSet_Ico.preimage coord0.continuous.measurable

/-- Measurability of `{x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Ioc a b}`. -/
lemma measurableSet_coord0_Ioc {a b : ℝ} :
    MeasurableSet {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Ioc a b} :=
  measurableSet_Ioc.preimage coord0.continuous.measurable

/-- Canonical embedding of `(a, b)` into `EuclideanSpace ℝ (Fin 2)`. -/
def mkVec2 (a b : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![a, b]

/-- Definitional equality for `mkVec2`. -/
lemma mkVec2_def (a b : ℝ) : mkVec2 a b = (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![a, b] := by
  rw [mkVec2]

/-- First coordinate evaluation of `mkVec2`. -/
@[simp, grind =]
lemma mkVec2_zero (a b : ℝ) : mkVec2 a b 0 = a := by rw [mkVec2_def]; rfl

/-- Second coordinate evaluation of `mkVec2`. -/
@[simp, grind =]
lemma mkVec2_one (a b : ℝ) : mkVec2 a b 1 = b := by rw [mkVec2_def]; rfl

/-- First coordinate projection on `EuclideanSpace ℝ (Fin 2)`. -/
def coord2_0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).toContinuousLinearMap

/-- Second coordinate projection on `EuclideanSpace ℝ (Fin 2)`. -/
def coord2_1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).toContinuousLinearMap

/-- Evaluation of `coord2_0`. -/
@[simp, grind =]
lemma coord2_0_apply (p : EuclideanSpace ℝ (Fin 2)) : coord2_0 p = p 0 := by rw [coord2_0]; rfl

/-- Evaluation of `coord2_1`. -/
@[simp, grind =]
lemma coord2_1_apply (p : EuclideanSpace ℝ (Fin 2)) : coord2_1 p = p 1 := by rw [coord2_1]; rfl

/-- Smooth radial cutoff bump function equal to `1` on `[-4, 4]` and `0` outside `(-5, 5)`. -/
def bump45 : ContDiffBump (0 : ℝ) where
  rIn := 4
  rOut := 5
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

/-- Inner radius of `bump45`. -/
@[simp, grind =] lemma bump45_rIn : bump45.rIn = 4 := by rw [bump45]

/-- Outer radius of `bump45`. -/
@[simp, grind =] lemma bump45_rOut : bump45.rOut = 5 := by rw [bump45]

/-- Smooth cutoff bump function equal to `1` on `[-9, 9]` and `0` outside `(-16, 16)`. -/
def bump916 : ContDiffBump (0 : ℝ) where
  rIn := 9
  rOut := 16
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

/-- Inner radius of `bump916`. -/
@[simp, grind =] lemma bump916_rIn : bump916.rIn = 9 := by rw [bump916]

/-- Outer radius of `bump916`. -/
@[simp, grind =] lemma bump916_rOut : bump916.rOut = 16 := by rw [bump916]

/-- Bump function equals `1` when `|z| ≤ b.rIn`. -/
lemma bump_one_of_abs_le (b : ContDiffBump (0 : ℝ)) {z : ℝ} (hz : |z| ≤ b.rIn) :
    ⇑b z = 1 :=
  b.one_of_mem_closedBall (by simpa [Real.dist_eq] using hz)

/-- Bump function vanishes when `b.rOut ≤ |z|`. -/
lemma bump_zero_of_abs_ge (b : ContDiffBump (0 : ℝ)) {z : ℝ} (hz : b.rOut ≤ |z|) :
    ⇑b z = 0 := by
  by_contra hne
  have hmem : z ∈ Metric.ball (0 : ℝ) b.rOut := by rw [← b.support_eq]; exact hne
  simp only [Metric.mem_ball, Real.dist_eq, sub_zero] at hmem; linarith

/-- Multiplication by `bump45` preserves `ContDiff ℝ 1`. -/
lemma contDiff_bump45_mul {p : ℝ → ℝ} (hp : ContDiff ℝ 1 p) :
    ContDiff ℝ 1 (fun z ↦ ⇑bump45 z * p z) :=
  (bump45.contDiff : ContDiff ℝ 1 ⇑bump45).mul hp

/-- Multiplication by `bump45` yields a globally bounded function when `p` is continuous. -/
lemma bdd_bump45_mul {p : ℝ → ℝ} (hp : Continuous p) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z : ℝ, |⇑bump45 z * p z| ≤ M := by
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hp.continuousOn : ContinuousOn p (Icc (-5 : ℝ) 5))
  refine ⟨max M₀ 0, le_max_right _ _, fun z ↦ ?_⟩
  by_cases hz : |z| ≤ 5
  · calc |⇑bump45 z * p z| = |⇑bump45 z| * |p z| := abs_mul _ _
      _ ≤ 1 * M₀ := by
          gcongr
          · rw [abs_of_nonneg bump45.nonneg]; exact bump45.le_one
          · simpa [Real.norm_eq_abs] using hM₀ z (abs_le.mp hz)
      _ ≤ max M₀ 0 := by linarith [le_max_left M₀ 0]
  · push Not at hz
    rw [bump_zero_of_abs_ge bump45 (by simpa using hz.le), zero_mul, abs_zero]
    exact le_max_right _ _

end CoordinatesAndBumps

section TopologicalErrorHelpers

/-- `topologicalError` vanishes when `topologicalAgreeIndicator = 1` a.e. on `U`. -/
lemma topologicalError_eq_zero_of_ae {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X]
    {φ φR : Flow ℝ X} {epsLam epsDist : ℝ} {U : Set X}
    (hU : MeasurableSet U) (hpos : 0 < volume.real U)
    (hae : ∀ᵐ x ∂volume, x ∈ U → topologicalAgreeIndicator φ φR epsLam epsDist x = 1) :
    topologicalError φ φR epsLam epsDist U = 0 := by
  rw [topologicalError_def, setIntegral_congr_ae hU hae, setIntegral_const, smul_eq_mul,
    mul_one, inv_mul_cancel₀ hpos.ne', sub_self]

/-- `topologicalError` equals `1` when `topologicalAgreeIndicator = 0` a.e. on `U`. -/
lemma topologicalError_eq_one_of_ae {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X]
    {φ φR : Flow ℝ X} {epsLam epsDist : ℝ} {U : Set X} (hU : MeasurableSet U)
    (hae : ∀ᵐ x ∂volume, x ∈ U → topologicalAgreeIndicator φ φR epsLam epsDist x = 0) :
    topologicalError φ φR epsLam epsDist U = 1 := by
  rw [topologicalError_def, setIntegral_congr_ae hU hae]; simp

end TopologicalErrorHelpers

section OneDimODEHelpers

/-- Vector field on `EuclideanSpace ℝ (Fin 1)` induced by a scalar function `v : ℝ → ℝ`. -/
def oneDimVecField (v : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  mkVec1 (v (x 0))

/-- Evaluation of `oneDimVecField`. -/
@[simp, grind =]
lemma oneDimVecField_apply (v : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    oneDimVecField v x = mkVec1 (v (x 0)) := by rw [oneDimVecField]

/-- Any `C¹` scalar vector field lifts to a locally Lipschitz vector field on `ℝ¹`. -/
lemma oneDimVecField_locallyLipschitz {v : ℝ → ℝ} (hv : ContDiff ℝ 1 v) :
    ∀ x : EuclideanSpace ℝ (Fin 1),
      ∃ r > 0, ∃ L : ℝ≥0, LipschitzOnWith L (oneDimVecField v) (Metric.ball x r) := by
  intro x
  obtain ⟨L, s, hs, hL⟩ := hv.locallyLipschitz (x 0)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hs
  refine ⟨r, hr, L, fun y hy z hz ↦ ?_⟩
  have hy0 : y 0 ∈ Metric.ball (x 0) r := by
    simpa [Metric.mem_ball, EuclideanSpace.dist_eq] using hy
  have hz0 : z 0 ∈ Metric.ball (x 0) r := by
    simpa [Metric.mem_ball, EuclideanSpace.dist_eq] using hz
  have hdist : dist (oneDimVecField v y) (oneDimVecField v z) = dist (v (y 0)) (v (z 0)) := by
    simp [oneDimVecField, EuclideanSpace.dist_eq]
  have hyz : dist (y 0) (z 0) = dist y z := by simp [EuclideanSpace.dist_eq]
  rw [edist_dist, hdist]
  refine (edist_dist (v (y 0)) (v (z 0))).symm.trans_le (((hL.mono hball) hy0 hz0).trans_eq ?_)
  rw [edist_dist, hyz, ← edist_dist]

/-- A global scalar bound on `|v z|` gives a global norm bound on `oneDimVecField v`. -/
lemma oneDimVecField_bdd {v : ℝ → ℝ} (hv : ∃ M : ℝ, 0 ≤ M ∧ ∀ z, |v z| ≤ M) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : EuclideanSpace ℝ (Fin 1), ‖oneDimVecField v x‖ ≤ M := by
  rcases hv with ⟨M, hM0, hM⟩
  refine ⟨M, hM0, fun x ↦ ?_⟩
  have hnorm : ‖oneDimVecField v x‖ = |v (x 0)| := by
    simp [oneDimVecField, mkVec1, EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]
  rw [hnorm]; exact hM (x 0)

/-- Global continuous flow generated by a bounded $C^1$ scalar vector field `v` on `ℝ¹`. -/
def oneDimFlow (v : ℝ → ℝ) (hv_c1 : ContDiff ℝ 1 v)
    (hv_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ z, |v z| ≤ M) : Flow ℝ (EuclideanSpace ℝ (Fin 1)) where
  toFun t x := ODE.boundedLipschitzFlow (oneDimVecField v) (oneDimVecField_locallyLipschitz hv_c1)
    (oneDimVecField_bdd hv_bdd) x t
  cont' := (ODE.continuous_boundedLipschitzFlow (oneDimVecField v)
    (oneDimVecField_locallyLipschitz hv_c1) (oneDimVecField_bdd hv_bdd)).comp
    (continuous_snd.prodMk continuous_fst)
  map_add' t s x := by
    rw [add_comm]
    exact ODE.boundedLipschitzFlow_add (oneDimVecField v) (oneDimVecField_locallyLipschitz hv_c1)
      (oneDimVecField_bdd hv_bdd) x s t
  map_zero' x := ODE.boundedLipschitzFlow_zero (oneDimVecField v)
    (oneDimVecField_locallyLipschitz hv_c1) (oneDimVecField_bdd hv_bdd) x

/-- Vector ODE derivative along trajectories of `oneDimFlow`. -/
lemma oneDimFlow_hasDerivAt_vec {v : ℝ → ℝ} (hv_c1 : ContDiff ℝ 1 v)
    (hv_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ z, |v z| ≤ M) (x : EuclideanSpace ℝ (Fin 1)) (t : ℝ) :
    HasDerivAt (fun s ↦ oneDimFlow v hv_c1 hv_bdd s x)
      (oneDimVecField v (oneDimFlow v hv_c1 hv_bdd t x)) t :=
  ODE.hasDerivAt_boundedLipschitzFlow (oneDimVecField v)
    (oneDimVecField_locallyLipschitz hv_c1) (oneDimVecField_bdd hv_bdd) x t

/-- Scalar coordinate ODE derivative along trajectories of `oneDimFlow`. -/
lemma oneDimFlow_hasDerivAt {v : ℝ → ℝ} (hv_c1 : ContDiff ℝ 1 v)
    (hv_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ z, |v z| ≤ M) (x : EuclideanSpace ℝ (Fin 1)) (t : ℝ) :
    HasDerivAt (fun s ↦ oneDimFlow v hv_c1 hv_bdd s x 0)
      (v (oneDimFlow v hv_c1 hv_bdd t x 0)) t :=
  coord0.hasFDerivAt.comp_hasDerivAt t (oneDimFlow_hasDerivAt_vec hv_c1 hv_bdd x t)

/-- Uniqueness of scalar trajectories solving `y' = v(y)` against `oneDimFlow`. -/
lemma oneDimFlow_eq_of_hasDerivAt {v : ℝ → ℝ} (hv_c1 : ContDiff ℝ 1 v)
    (hv_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ z, |v z| ≤ M) {y : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 1)}
    (hy0 : y 0 = x 0) (hyd : ∀ t : ℝ, HasDerivAt y (v (y t)) t) (t : ℝ) :
    oneDimFlow v hv_c1 hv_bdd t x 0 = y t := by
  have hvec : ∀ s : ℝ, HasDerivAt (fun r ↦ mkVec1 (y r)) (oneDimVecField v (mkVec1 (y s))) s :=
    fun s ↦ emb0.hasFDerivAt.comp_hasDerivAt s (hyd s)
  have heq := congrFun (ODE.eq_boundedLipschitzFlow (oneDimVecField v)
    (oneDimVecField_locallyLipschitz hv_c1) (oneDimVecField_bdd hv_bdd) hvec) t
  have hx_eq : mkVec1 (y 0) = x := by rw [hy0, ← eq_mkVec1 x]
  rw [hx_eq] at heq
  exact congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) heq.symm

/-- Equilibria remain fixed for all `t` under `oneDimFlow`. -/
lemma oneDimFlow_eq_self_of_zero {v : ℝ → ℝ} (hv_c1 : ContDiff ℝ 1 v)
    (hv_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ z, |v z| ≤ M) {y0 : ℝ} (hv0 : v y0 = 0) (t : ℝ) :
    oneDimFlow v hv_c1 hv_bdd t (mkVec1 y0) = mkVec1 y0 :=
  ODE.boundedLipschitzFlow_eq_self_of_zero (oneDimVecField v)
    (oneDimVecField_locallyLipschitz hv_c1) (oneDimVecField_bdd hv_bdd)
    (by ext i; fin_cases i; simp [oneDimVecField, hv0]) t

private lemma oneDimFlow_gt_of_gt {v : ℝ → ℝ} (hv_c1 : ContDiff ℝ 1 v)
    (hv_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ z, |v z| ≤ M) {ystar x0 : ℝ}
    (hv0 : v ystar = 0) (hx0 : ystar < x0) (t : ℝ) :
    ystar < oneDimFlow v hv_c1 hv_bdd t (mkVec1 x0) 0 := by
  let φ := oneDimFlow v hv_c1 hv_bdd
  let y : ℝ → ℝ := fun s ↦ φ s (mkVec1 x0) 0
  have hy_cont : Continuous y :=
    coord0.continuous.comp (φ.continuous continuous_id (continuous_const (y := mkVec1 x0)))
  by_contra hle; push Not at hle
  have h0 : ystar < y 0 := by simpa [y, φ] using hx0
  obtain ⟨r, _, hr⟩ : ∃ r, r ∈ Set.univ ∧ y r = ystar := by
    rcases le_total 0 t with ht | ht
    · obtain ⟨r, _, hr⟩ := intermediate_value_Icc' ht hy_cont.continuousOn ⟨hle, h0.le⟩
      exact ⟨r, trivial, hr⟩
    · obtain ⟨r, _, hr⟩ := intermediate_value_Icc ht hy_cont.continuousOn ⟨hle, h0.le⟩
      exact ⟨r, trivial, hr⟩
  have hfix : φ r (mkVec1 x0) = mkVec1 ystar := by
    rw [eq_mkVec1 (φ r (mkVec1 x0))]; exact congrArg mkVec1 hr
  have hback := congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ φ (-r) z 0) hfix
  have hleft : φ (-r) (φ r (mkVec1 x0)) 0 = x0 := by
    rw [← φ.map_add, neg_add_cancel, φ.map_zero]; rfl
  have hright : φ (-r) (mkVec1 ystar) 0 = ystar := by
    rw [oneDimFlow_eq_self_of_zero hv_c1 hv_bdd hv0 (-r), mkVec1_zero]
  rw [hleft, hright] at hback; linarith

private lemma oneDimFlow_le_init_of_Ioc {v : ℝ → ℝ} (hv_c1 : ContDiff ℝ 1 v)
    (hv_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ z, |v z| ≤ M) {ystar b : ℝ}
    (hv0 : v ystar = 0) (hv_neg : ∀ z ∈ Ioc ystar b, v z < 0)
    {x0 : ℝ} (hx0 : x0 ∈ Ioc ystar b) (t : ℝ) (ht : 0 ≤ t) :
    oneDimFlow v hv_c1 hv_bdd t (mkVec1 x0) 0 ≤ x0 := by
  let φ := oneDimFlow v hv_c1 hv_bdd
  let y : ℝ → ℝ := fun s ↦ φ s (mkVec1 x0) 0
  have hy_cont : Continuous y :=
    coord0.continuous.comp (φ.continuous continuous_id (continuous_const (y := mkVec1 x0)))
  by_contra hgt_t; push Not at hgt_t
  let S : Set ℝ := {s ∈ Icc 0 t | y s ≤ x0}
  have hS0 : (0 : ℝ) ∈ S := ⟨⟨le_rfl, ht⟩, by simp [y, φ]⟩
  have hS_closed : IsClosed S := isClosed_Icc.inter (isClosed_Iic.preimage hy_cont)
  have hS_bdd : BddAbove S := ⟨t, fun _ hs ↦ hs.1.2⟩
  let s₀ := sSup S
  have hs₀_mem : s₀ ∈ S := hS_closed.csSup_mem ⟨0, hS0⟩ hS_bdd
  have hs₀_lt_t : s₀ < t :=
    lt_of_le_of_ne hs₀_mem.1.2 fun heq ↦ by linarith [hs₀_mem.2, heq ▸ hs₀_mem.2]
  have hgt_after : ∀ r ∈ Ioc s₀ t, x0 < y r := by
    intro r hr; by_contra hle_r; push Not at hle_r
    exact not_lt.mpr (le_csSup hS_bdd ⟨⟨hs₀_mem.1.1.trans hr.1.le, hr.2⟩, hle_r⟩) hr.1
  have hge_s₀ : x0 ≤ y s₀ := by
    have htend_r : Tendsto y (𝓝[>] s₀) (𝓝 (y s₀)) := hy_cont.continuousWithinAt
    refine ge_of_tendsto htend_r ?_
    filter_upwards [Ioo_mem_nhdsGT hs₀_lt_t] with r hr
    exact (hgt_after r ⟨hr.1, hr.2.le⟩).le
  have hy_s₀_eq : y s₀ = x0 := le_antisymm hs₀_mem.2 hge_s₀
  have hv_s₀_neg : v (y s₀) < 0 := hv_neg (y s₀)
    ⟨oneDimFlow_gt_of_gt hv_c1 hv_bdd hv0 hx0.1 s₀, hy_s₀_eq.le.trans hx0.2⟩
  have hslope : Tendsto (slope y s₀) (𝓝[>] s₀) (𝓝 (v (y s₀))) :=
    (hasDerivAt_iff_tendsto_slope.mp
      (oneDimFlow_hasDerivAt hv_c1 hv_bdd (mkVec1 x0) s₀)).mono_left
      (nhdsWithin_mono s₀ fun _ (hr : s₀ < _) ↦ hr.ne')
  obtain ⟨r, hr_neg, hr_mem⟩ :=
    ((hslope.eventually (Iio_mem_nhds hv_s₀_neg)).and (Ioo_mem_nhdsGT hs₀_lt_t)).exists
  rw [slope_def_field] at hr_neg
  have hsub_pos : 0 < r - s₀ := sub_pos.mpr hr_mem.1
  have hyr_lt : y r < y s₀ := by
    have hnum := ((div_neg_iff.mp hr_neg).resolve_left (fun h ↦ by linarith [h.2])).1; linarith
  linarith [hgt_after r ⟨hr_mem.1, hr_mem.2.le⟩]

/-- Forward invariance and convergence to `ystar` from the right on `Ioc ystar b`. -/
lemma oneDimFlow_tendsto_of_Ioc {v : ℝ → ℝ} (hv_c1 : ContDiff ℝ 1 v)
    (hv_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ z, |v z| ≤ M) {ystar b : ℝ}
    (hv0 : v ystar = 0) (hv_neg : ∀ z ∈ Ioc ystar b, v z < 0)
    {x0 : ℝ} (hx0 : x0 ∈ Ioc ystar b) :
    (∀ t ≥ 0, oneDimFlow v hv_c1 hv_bdd t (mkVec1 x0) 0 ∈ Ioc ystar x0) ∧
      Tendsto (fun t : ℝ ↦ oneDimFlow v hv_c1 hv_bdd t (mkVec1 x0) 0) atTop (𝓝 ystar) := by
  let φ := oneDimFlow v hv_c1 hv_bdd
  let y : ℝ → ℝ := fun t ↦ φ t (mkVec1 x0) 0
  have hy_cont : Continuous y :=
    coord0.continuous.comp (φ.continuous continuous_id (continuous_const (y := mkVec1 x0)))
  have hy_gt : ∀ t : ℝ, ystar < y t := oneDimFlow_gt_of_gt hv_c1 hv_bdd hv0 hx0.1
  have hy_mem : ∀ t ≥ 0, y t ∈ Ioc ystar x0 := fun t ht ↦
    ⟨hy_gt t, oneDimFlow_le_init_of_Ioc hv_c1 hv_bdd hv0 hv_neg hx0 t ht⟩
  have hy_anti : ∀ s t : ℝ, 0 ≤ s → s ≤ t → y t ≤ y s := by
    intro s t hs hst
    have hys_mem : y s ∈ Ioc ystar b := ⟨(hy_mem s hs).1, (hy_mem s hs).2.trans hx0.2⟩
    have hsub := oneDimFlow_le_init_of_Ioc hv_c1 hv_bdd hv0 hv_neg hys_mem (t - s)
      (sub_nonneg.mpr hst)
    have hshift : φ (t - s) (mkVec1 (y s)) 0 = y t := by
      dsimp only [y]; rw [← eq_mkVec1 (φ s (mkVec1 x0)), ← φ.map_add, sub_add_cancel]
    rwa [hshift] at hsub
  refine ⟨hy_mem, ?_⟩
  let L := sInf (y '' Ici 0)
  have hbdd_below : BddBelow (y '' Ici 0) := ⟨ystar, by rintro _ ⟨t, _, rfl⟩; exact (hy_gt t).le⟩
  have hne : (y '' Ici 0).Nonempty := ⟨y 0, 0, le_rfl, rfl⟩
  have htend : Tendsto y atTop (𝓝 L) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨_, ⟨T, hT0, rfl⟩, hLT⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right L hε)
    refine ⟨T, fun t ht ↦ ?_⟩
    have h1 : L ≤ y t := csInf_le hbdd_below ⟨t, hT0.trans ht, rfl⟩
    have h2 : y t ≤ y T := hy_anti T t hT0 ht
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  have hL_ge : ystar ≤ L := le_csInf hne (by rintro _ ⟨t, _, rfl⟩; exact (hy_gt t).le)
  have hL_le : L ≤ b := (csInf_le hbdd_below ⟨0, le_rfl, rfl⟩).trans (by simpa [y, φ] using hx0.2)
  have hL_eq : L = ystar := by
    by_contra hneL
    have hvL_neg : v L < 0 := hv_neg L ⟨lt_of_le_of_ne hL_ge (Ne.symm hneL), hL_le⟩
    have hvtend : Tendsto (fun t ↦ v (y t)) atTop (𝓝 (v L)) :=
      (hv_c1.continuous.tendsto L).comp htend
    obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp hvtend (-v L / 2) (by linarith)
    have hstep : ∀ n : ℕ, y (T + n) ≤ y T + n * (v L / 2) := by
      intro n; induction n with
      | zero => simp
      | succ n ih =>
        have hlt_step : T + (n : ℝ) < T + ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
        obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope y (fun r ↦ v (y r)) hlt_step
          hy_cont.continuousOn (fun r _ ↦ oneDimFlow_hasDerivAt hv_c1 hv_bdd (mkVec1 x0) r)
        have hvc := hT c (by linarith [hc.1])
        rw [Real.dist_eq, abs_lt] at hvc
        have hdiff : (T + ((n + 1 : ℕ) : ℝ)) - (T + (n : ℝ)) = 1 := by push_cast; ring
        rw [hdiff, div_one] at hslope
        have hcast_eq : T + ((n + 1 : ℕ) : ℝ) = (T + (n : ℝ)) + 1 := by push_cast; ring
        have hcast_rhs : y T + ((n + 1 : ℕ) : ℝ) * (v L / 2) =
            (y T + (n : ℝ) * (v L / 2)) + v L / 2 := by push_cast; ring
        rw [hcast_eq] at hslope ⊢; rw [hcast_rhs]; linarith [hvc.2]
    obtain ⟨N, hN⟩ := exists_nat_gt ((y T - ystar) / (-v L / 2))
    have hN' : y T - ystar < N * (-v L / 2) := (div_lt_iff₀ (by linarith)).mp hN
    linarith [hstep N, hy_gt (T + N)]
  rwa [hL_eq] at htend

/-- Forward invariance and convergence to `ystar` from the left on `Ico a ystar`. -/
lemma oneDimFlow_tendsto_of_Ico {v : ℝ → ℝ} (hv_c1 : ContDiff ℝ 1 v)
    (hv_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ z, |v z| ≤ M) {a ystar : ℝ}
    (hv0 : v ystar = 0) (hv_pos : ∀ z ∈ Ico a ystar, 0 < v z)
    {x0 : ℝ} (hx0 : x0 ∈ Ico a ystar) :
    (∀ t ≥ 0, oneDimFlow v hv_c1 hv_bdd t (mkVec1 x0) 0 ∈ Ico x0 ystar) ∧
      Tendsto (fun t : ℝ ↦ oneDimFlow v hv_c1 hv_bdd t (mkVec1 x0) 0) atTop (𝓝 ystar) := by
  let v' : ℝ → ℝ := fun z ↦ -v (-z)
  have hv'_c1 : ContDiff ℝ 1 v' := (hv_c1.comp contDiff_neg).neg
  have hv'_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ z, |v' z| ≤ M := by
    rcases hv_bdd with ⟨M, hM0, hM⟩; exact ⟨M, hM0, fun z ↦ by simpa [v'] using hM (-z)⟩
  have hrel : ∀ t z, oneDimFlow v hv_c1 hv_bdd t (mkVec1 z) 0 =
      -oneDimFlow v' hv'_c1 hv'_bdd t (mkVec1 (-z)) 0 := by
    intro t z; symm; rw [neg_eq_iff_eq_neg]
    have hy0' : -(oneDimFlow v hv_c1 hv_bdd 0 (mkVec1 z) 0) = (mkVec1 (-z)) 0 := by
      rw [(oneDimFlow v hv_c1 hv_bdd).map_zero]; rfl
    refine oneDimFlow_eq_of_hasDerivAt hv'_c1 hv'_bdd
      (y := fun s ↦ -(oneDimFlow v hv_c1 hv_bdd s (mkVec1 z) 0)) (x := mkVec1 (-z))
      hy0' (fun s ↦ ?_) t
    exact (oneDimFlow_hasDerivAt hv_c1 hv_bdd (mkVec1 z) s).neg.congr_deriv (by simp [v'])
  rcases hx0 with ⟨hx0_1, hx0_2⟩
  obtain ⟨hmem, htend⟩ := oneDimFlow_tendsto_of_Ioc hv'_c1 hv'_bdd
    (by simp [v', hv0]) (fun z hz ↦ by
      simp only [v', Left.neg_neg_iff]
      exact hv_pos (-z) ⟨by linarith [hz.2], by linarith [hz.1]⟩)
    ⟨neg_lt_neg hx0_2, neg_le_neg hx0_1⟩
  refine ⟨fun t ht ↦ ?_, ?_⟩
  · have hm := hmem t ht; rw [hrel]; exact ⟨by linarith [hm.2], by linarith [hm.1]⟩
  · have hneg := htend.neg; rw [neg_neg] at hneg; simpa only [hrel] using hneg

/-- Singleton `ω`-limit set from scalar convergence in `EuclideanSpace ℝ (Fin 1)`. -/
lemma omegaLimitPt_oneDimFlow_eq_singleton {v : ℝ → ℝ} (hv_c1 : ContDiff ℝ 1 v)
    (hv_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ z, |v z| ≤ M) {x : EuclideanSpace ℝ (Fin 1)} {ystar : ℝ}
    (htend : Tendsto (fun t : ℝ ↦ oneDimFlow v hv_c1 hv_bdd t x 0) atTop (𝓝 ystar)) :
    (oneDimFlow v hv_c1 hv_bdd).omegaLimitPt x = {mkVec1 ystar} := by
  have htend_vec :
      Tendsto (fun t : ℝ ↦ oneDimFlow v hv_c1 hv_bdd t x) atTop (𝓝 (mkVec1 ystar)) := by
    have heq : (fun t : ℝ ↦ oneDimFlow v hv_c1 hv_bdd t x) =
        fun t ↦ emb0 (oneDimFlow v hv_c1 hv_bdd t x 0) :=
      funext fun t ↦ eq_mkVec1 (oneDimFlow v hv_c1 hv_bdd t x)
    rw [heq]; exact (emb0.continuous.tendsto ystar).comp htend
  ext z; rw [Flow.mem_omegaLimitPt_iff_exists_seq]
  exact ⟨fun ⟨_, hs_top, hs_lim⟩ ↦ mem_singleton_iff.mpr (tendsto_nhds_unique hs_lim
    (htend_vec.comp hs_top)), fun h ↦ ⟨fun n : ℕ ↦ (n : ℝ), tendsto_natCast_atTop_atTop,
    h ▸ htend_vec.comp tendsto_natCast_atTop_atTop⟩⟩

private lemma lyapunovExponent_oneDimFlow_eq_of_tendsto {v : ℝ → ℝ} (hv_c1 : ContDiff ℝ 1 v)
    (hv_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ z, |v z| ≤ M) {x : EuclideanSpace ℝ (Fin 1)}
    (hvx0 : v (x 0) ≠ 0) {ystar lam : ℝ} (hlam : lam < 0) (hv0 : v ystar = 0)
    (hdv : HasDerivAt v lam ystar)
    (hne_y : ∀ t ≥ 0, oneDimFlow v hv_c1 hv_bdd t x 0 ≠ ystar)
    (htend : Tendsto (fun t : ℝ ↦ oneDimFlow v hv_c1 hv_bdd t x 0) atTop (𝓝 ystar)) :
    lyapunovExponent (oneDimFlow v hv_c1 hv_bdd) x ⟨0, by simp⟩ = lam := by
  let φ := oneDimFlow v hv_c1 hv_bdd
  let y : ℝ → ℝ := fun t ↦ φ t x 0
  have hy_deriv : ∀ t : ℝ, HasDerivAt y (v (y t)) t := oneDimFlow_hasDerivAt hv_c1 hv_bdd x
  have hy_diff : Differentiable ℝ y := fun t ↦ (hy_deriv t).differentiableAt
  have hy_c1 : ContDiff ℝ 1 y := by
    rw [contDiff_one_iff_deriv]
    have heq : deriv y = fun t ↦ v (y t) := funext fun t ↦ (hy_deriv t).deriv
    rw [heq]; exact ⟨hy_diff, hv_c1.continuous.comp hy_diff.continuous⟩
  have hy_strict : HasStrictDerivAt y (v (x 0)) 0 :=
    hy_c1.contDiffAt.hasStrictDerivAt (by simpa [y, φ] using hy_deriv 0) one_ne_zero
  let hf_strict := hy_strict.hasStrictFDerivAt_equiv hvx0
  let ph := hf_strict.toOpenPartialHomeomorph y
  have hph_map : ph 0 = x 0 := by
    have hcoe : (ph : ℝ → ℝ) = y := hf_strict.toOpenPartialHomeomorph_coe; simp [hcoe, y, φ]
  have hph0 : ph.symm (x 0) = 0 := by
    rw [← hph_map]; exact ph.left_inv hf_strict.mem_toOpenPartialHomeomorph_source
  have hph_target : x 0 ∈ ph.target := by
    rw [← hph_map]; exact ph.map_source hf_strict.mem_toOpenPartialHomeomorph_source
  have hsym_inv : ∀ᶠ u in 𝓝 (x 0), y (ph.symm u) = u := by
    filter_upwards [ph.open_target.mem_nhds hph_target] with u hu; exact ph.right_inv hu
  have hsym_deriv : HasDerivAt ph.symm (v (x 0))⁻¹ (x 0) :=
    HasDerivAt.of_local_left_inverse (ph.symm.continuousAt hph_target)
      (by rw [hph0]; simpa [y, φ] using hy_deriv 0) hvx0 hsym_inv
  have hsing : ∀ t : ℝ, singularValuesAt φ t x ⟨0, by simp⟩ = |v (y t) * (v (x 0))⁻¹| := by
    intro t
    have hcomp_deriv : HasDerivAt (fun u : ℝ ↦ y (t + ph.symm u))
        (v (y t) * (v (x 0))⁻¹) (x 0) := by
      have hd1 : HasDerivAt y (v (y t)) (t + ph.symm (x 0)) := by simpa [hph0] using hy_deriv t
      exact hd1.comp (x 0) (hsym_deriv.const_add t)
    have hev_eq : (fun x' : EuclideanSpace ℝ (Fin 1) ↦ φ t x') =ᶠ[𝓝 x]
        fun x' ↦ mkVec1 (y (t + ph.symm (x' 0))) := by
      filter_upwards [(coord0.continuous.tendsto x) hsym_inv] with x' hx'
      change y (ph.symm (x' 0)) = x' 0 at hx'
      have hx'_vec : mkVec1 (y (ph.symm (x' 0))) = x' := by rw [hx', ← eq_mkVec1]
      calc φ t x' = φ t (mkVec1 (y (ph.symm (x' 0)))) := by rw [hx'_vec]
        _ = φ t (φ (ph.symm (x' 0)) x) := by rw [← eq_mkVec1]
        _ = φ (t + ph.symm (x' 0)) x := (φ.map_add t (ph.symm (x' 0)) x).symm
        _ = mkVec1 (y (t + ph.symm (x' 0))) := eq_mkVec1 _
    let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
      (v (y t) * (v (x 0))⁻¹) • (emb0.comp coord0)
    have hfderiv_eq : fderiv ℝ (φ t) x = L := by
      refine HasFDerivAt.fderiv ?_
      have h2 : HasFDerivAt
          (fun x' : EuclideanSpace ℝ (Fin 1) ↦ mkVec1 (y (t + ph.symm (x' 0)))) L x := by
        refine (emb0.hasFDerivAt.comp x
          (hcomp_deriv.hasFDerivAt.comp x coord0.hasFDerivAt)).congr_fderiv ?_
        ext u i; fin_cases i
        simp [L, ContinuousLinearMap.toSpanSingleton_apply, mul_comm]
      exact h2.congr_of_eventuallyEq hev_eq
    rw [singularValuesAt_def]; dsimp only
    have hsym := isSymmetric_adjoint_comp_self (fderiv ℝ (φ t) x)
    have hadj : ∀ u : EuclideanSpace ℝ (Fin 1),
        ((fderiv ℝ (φ t) x).adjoint.comp (fderiv ℝ (φ t) x)) u =
          ((v (y t) * (v (x 0))⁻¹) ^ 2) • u := by
      intro u; refine ext_inner_right ℝ fun w ↦ ?_
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left, hfderiv_eq]
      simp only [L, smul_apply, ContinuousLinearMap.comp_apply,
        PiLp.inner_apply, Fin.sum_univ_one, PiLp.smul_apply, smul_eq_mul, RCLike.inner_apply,
        conj_trivial, emb0_apply, coord0_apply, mkVec1_zero]
      ring
    let idx0 : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 1))) := ⟨0, by simp⟩
    let vec := hsym.eigenvectorBasis rfl idx0
    have heig := hsym.apply_eigenvectorBasis rfl idx0
    change ((fderiv ℝ (φ t) x).adjoint.comp (fderiv ℝ (φ t) x))
        (vec : EuclideanSpace ℝ (Fin 1)) =
      hsym.eigenvalues rfl idx0 • (vec : EuclideanSpace ℝ (Fin 1)) at heig
    rw [hadj] at heig
    have hev_val : hsym.eigenvalues rfl idx0 = (v (y t) * (v (x 0))⁻¹) ^ 2 := by
      by_contra hne
      have h0 : ((v (y t) * (v (x 0))⁻¹) ^ 2 - hsym.eigenvalues rfl idx0) •
          (vec : EuclideanSpace ℝ (Fin 1)) = 0 := by rw [sub_smul, ← heig, sub_self]
      rcases smul_eq_zero.mp h0 with hc | hv0
      · exact hne (sub_eq_zero.mp hc).symm
      · exact (hsym.eigenvectorBasis rfl).orthonormal.ne_zero idx0 hv0
    change Real.sqrt (hsym.eigenvalues rfl (Fin.rev idx0)) = _
    have hrev : Fin.rev idx0 = idx0 := by ext; simp [idx0]
    rw [hrev, hev_val, Real.sqrt_sq_eq_abs]
  refine lyapunovExponent_eq_of_tendsto ?_
  have hslope_tend : Tendsto (fun z : ℝ ↦ v z / (z - ystar)) (𝓝[≠] ystar) (𝓝 lam) := by
    have hd := hasDerivAt_iff_tendsto_slope.mp hdv
    have heq_slope : slope v ystar = fun z ↦ v z / (z - ystar) := by
      ext z; simp [slope_def_field, hv0]
    rwa [heq_slope] at hd
  have hy_nhds_ne : Tendsto y atTop (𝓝[≠] ystar) := by
    rw [tendsto_nhdsWithin_iff]; refine ⟨htend, ?_⟩
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; exact hne_y t ht
  have hratio_tend : Tendsto (fun t ↦ v (y t) / (y t - ystar)) atTop (𝓝 lam) :=
    hslope_tend.comp hy_nhds_ne
  have hlog_dist : Tendsto (fun t : ℝ ↦ t⁻¹ * Real.log |y t - ystar|) atTop (𝓝 lam) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    let δ : ℝ := min (ε / 2) (-lam / 2)
    obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp hratio_tend δ (lt_min (by linarith) (by linarith))
    let T₁ := max T₀ 1
    have hT₁_pos : 0 < T₁ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    let g : ℝ → ℝ := fun t ↦ Real.log |y t - ystar|
    have hg_deriv : ∀ t ≥ T₁, HasDerivAt g (v (y t) / (y t - ystar)) t := by
      intro t ht
      have hne0 : y t - ystar ≠ 0 := sub_ne_zero.mpr (hne_y t (le_trans (by linarith) ht))
      have hd_log := (Real.hasDerivAt_log hne0).comp t ((hy_deriv t).sub_const ystar)
      have hev_log : (fun s ↦ Real.log (y s - ystar)) =ᶠ[𝓝 t] g := by
        filter_upwards [(hy_diff.continuous.sub continuous_const).continuousAt.eventually_ne
          hne0] with s hs
        by_cases hpos_s : 0 < y s - ystar
        · simp only [g, abs_of_pos hpos_s]
        · push Not at hpos_s
          simp only [g, abs_of_neg (lt_of_le_of_ne hpos_s hs), Real.log_neg_eq_log]
      convert hd_log.congr_of_eventuallyEq hev_log.symm using 1; ring
    obtain ⟨T₂, hT₂⟩ := Metric.tendsto_atTop.mp
      (by simpa using tendsto_inv_atTop_zero.mul_const (g T₁ - lam * T₁)) (ε / 3) (by linarith)
    refine ⟨max (T₁ + 1) T₂, fun t ht ↦ ?_⟩
    have ht1 : T₁ < t := by linarith [le_max_left (T₁ + 1) T₂]
    have ht0 : 0 < t := lt_trans hT₁_pos ht1
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g (fun r ↦ v (y r) / (y r - ystar))
      ht1 (fun r hr ↦ (hg_deriv r hr.1).continuousAt.continuousWithinAt)
      (fun r hr ↦ hg_deriv r hr.1.le)
    have hvc := hT₀ c ((le_max_left T₀ 1).trans hc.1.le)
    rw [Real.dist_eq, abs_lt] at hvc
    have hsub_pos : 0 < t - T₁ := sub_pos.mpr ht1
    have hdiff_eq : g t - g T₁ = (v (y c) / (y c - ystar)) * (t - T₁) :=
      (div_eq_iff hsub_pos.ne').mp hslope.symm
    have hbound1 : |g t - lam * t - (g T₁ - lam * T₁)| ≤ (ε / 2) * t := by
      have hid_alg : g t - lam * t - (g T₁ - lam * T₁) =
          (v (y c) / (y c - ystar) - lam) * (t - T₁) := by linarith
      rw [hid_alg, abs_mul, abs_of_pos hsub_pos]
      have habs_v : |v (y c) / (y c - ystar) - lam| ≤ ε / 2 :=
        (abs_lt.mpr hvc).le.trans (min_le_left _ _)
      nlinarith
    have hC_bound := hT₂ t (le_trans (le_max_right _ _) ht)
    rw [Real.dist_eq, sub_zero] at hC_bound
    have hsplit : t⁻¹ * g t - lam =
        t⁻¹ * (g t - lam * t - (g T₁ - lam * T₁)) + t⁻¹ * (g T₁ - lam * T₁) := by
      field_simp [ht0.ne']; ring
    rw [Real.dist_eq, hsplit]
    calc |t⁻¹ * (g t - lam * t - (g T₁ - lam * T₁)) + t⁻¹ * (g T₁ - lam * T₁)|
        ≤ |t⁻¹ * (g t - lam * t - (g T₁ - lam * T₁))| + |t⁻¹ * (g T₁ - lam * T₁)| :=
          abs_add_le _ _
      _ = t⁻¹ * |g t - lam * t - (g T₁ - lam * T₁)| + |t⁻¹ * (g T₁ - lam * T₁)| := by
          rw [abs_mul, abs_of_pos (inv_pos.mpr ht0)]
      _ ≤ t⁻¹ * ((ε / 2) * t) + ε / 3 := by gcongr
      _ < ε := by
          have h1 : t⁻¹ * ((ε / 2) * t) = ε / 2 := by field_simp [ht0.ne']
          linarith
  have hfactor_tend : Tendsto
      (fun t : ℝ ↦ t⁻¹ * Real.log (|v (y t) / (y t - ystar)| / |v (x 0)|)) atTop (𝓝 0) := by
    have hpos : |lam| / |v (x 0)| ≠ 0 :=
      div_ne_zero (abs_pos.mpr hlam.ne).ne' (abs_pos.mpr hvx0).ne'
    simpa using tendsto_inv_atTop_zero.mul
      ((Real.continuousAt_log hpos).tendsto.comp ((hratio_tend.abs).div_const _))
  have hev_v_ne : ∀ᶠ t : ℝ in atTop, v (y t) ≠ 0 := by
    filter_upwards [hratio_tend.eventually
      (Metric.ball_mem_nhds lam (div_pos (abs_pos.mpr hlam.ne) zero_lt_two))] with t ht hvt0
    rw [Real.dist_eq, hvt0, zero_div, zero_sub, abs_neg] at ht; linarith [abs_pos.mpr hlam.ne]
  have hev_eq : (fun t : ℝ ↦ t⁻¹ * Real.log (singularValuesAt φ t x ⟨0, by simp⟩)) =ᶠ[atTop]
      fun t : ℝ ↦ t⁻¹ * Real.log (|v (y t) / (y t - ystar)| / |v (x 0)|) +
        t⁻¹ * Real.log |y t - ystar| := by
    filter_upwards [eventually_ge_atTop (0 : ℝ), hev_v_ne] with t ht hvt
    rw [hsing]
    have hne_sub : |y t - ystar| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr (hne_y t ht))
    have hne_fac : |v (y t) / (y t - ystar)| / |v (x 0)| ≠ 0 :=
      div_ne_zero (by rw [abs_div]; exact div_ne_zero (abs_ne_zero.mpr hvt) hne_sub)
        (abs_ne_zero.mpr hvx0)
    have hprod : |v (y t) * (v (x 0))⁻¹| =
        (|v (y t) / (y t - ystar)| / |v (x 0)|) * |y t - ystar| := by
      rw [abs_mul, abs_inv, abs_div, div_div, mul_comm |y t - ystar| |v (x 0)|, ← div_div,
        div_mul_cancel₀ _ hne_sub, div_eq_mul_inv]
    rw [hprod, Real.log_mul hne_fac hne_sub, mul_add]
  simpa using (hfactor_tend.add hlog_dist).congr' hev_eq.symm

/-- On `[a, b] \ {ystar}`, a hyperbolic sink `ystar` attracts every trajectory to `{ystar}` with
Lyapunov exponent `v'(ystar) = lam < 0`. -/
lemma oneDimFlow_stable_eq_props {v : ℝ → ℝ} (hv_c1 : ContDiff ℝ 1 v)
    (hv_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ z, |v z| ≤ M) {a ystar b lam z : ℝ}
    (hv0 : v ystar = 0) (hv_pos : ∀ w ∈ Ico a ystar, 0 < v w)
    (hv_neg : ∀ w ∈ Ioc ystar b, v w < 0)
    (hlam : lam < 0) (hdv : HasDerivAt v lam ystar)
    (hz : z ∈ Icc a b) (hz_ne : z ≠ ystar) :
    (oneDimFlow v hv_c1 hv_bdd).omegaLimitPt (mkVec1 z) = {mkVec1 ystar} ∧
      lyapunovExponent (oneDimFlow v hv_c1 hv_bdd) (mkVec1 z) ⟨0, by simp⟩ = lam := by
  rcases lt_or_gt_of_ne hz_ne with hlt | hgt
  · obtain ⟨hmem, htend⟩ := oneDimFlow_tendsto_of_Ico hv_c1 hv_bdd hv0 hv_pos ⟨hz.1, hlt⟩
    exact ⟨omegaLimitPt_oneDimFlow_eq_singleton hv_c1 hv_bdd htend,
      lyapunovExponent_oneDimFlow_eq_of_tendsto hv_c1 hv_bdd
        (ne_of_gt (hv_pos z ⟨hz.1, hlt⟩)) hlam hv0 hdv
        (fun t ht ↦ ne_of_lt (hmem t ht).2) htend⟩
  · obtain ⟨hmem, htend⟩ := oneDimFlow_tendsto_of_Ioc hv_c1 hv_bdd hv0 hv_neg ⟨hgt, hz.2⟩
    exact ⟨omegaLimitPt_oneDimFlow_eq_singleton hv_c1 hv_bdd htend,
      lyapunovExponent_oneDimFlow_eq_of_tendsto hv_c1 hv_bdd
        (ne_of_lt (hv_neg z ⟨hgt, hz.2⟩)) hlam hv0 hdv
        (fun t ht ↦ ne_of_gt (hmem t ht).1) htend⟩

end OneDimODEHelpers

section TwoDimAndRotationHelpers

/-- Local Lipschitzness of any $C^1$ map on a normed vector space. -/
lemma locallyLipschitz_of_contDiff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} (hf : ContDiff ℝ 1 f) :
    ∀ x : E, ∃ r > 0, ∃ L : ℝ≥0, LipschitzOnWith L f (Metric.ball x r) := by
  intro x
  obtain ⟨L, s, hs, hL⟩ := hf.locallyLipschitz x
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hs
  exact ⟨r, hr, L, hL.mono hball⟩

/-- Any continuous function on `EuclideanSpace ℝ (Fin 2)` vanishing outside `(p 0)² + (p 1)² < 16`
is globally bounded. -/
lemma bdd_of_support_closedBall4 {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : Continuous f)
    (hzero : ∀ p : EuclideanSpace ℝ (Fin 2), 16 ≤ (p 0) ^ 2 + (p 1) ^ 2 → f p = 0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ p : EuclideanSpace ℝ (Fin 2), |f p| ≤ M := by
  obtain ⟨M₀, hM₀⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 4).exists_bound_of_continuousOn
      hf.continuousOn
  refine ⟨max M₀ 0, le_max_right _ _, fun p ↦ ?_⟩
  by_cases hp : p ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 4
  · calc |f p| ≤ M₀ := by simpa [Real.norm_eq_abs] using hM₀ p hp
      _ ≤ max M₀ 0 := le_max_left _ _
  · simp only [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two,
      Real.norm_eq_abs, sq_abs, not_le] at hp
    have hsq : 16 < (p 0) ^ 2 + (p 1) ^ 2 := by
      have hpos : 0 ≤ (p 0) ^ 2 + (p 1) ^ 2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
      nlinarith [Real.sq_sqrt hpos]
    rw [hzero p hsq.le, abs_zero]; exact le_max_right _ _

/-- Global continuous flow generated by a bounded $C^1$ vector field on
`EuclideanSpace ℝ (Fin 2)`. -/
def twoDimFlow (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (hv_c1 : ContDiff ℝ 1 v)
    (hv_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ p, ‖v p‖ ≤ M) : Flow ℝ (EuclideanSpace ℝ (Fin 2)) where
  toFun t p := ODE.boundedLipschitzFlow v (locallyLipschitz_of_contDiff hv_c1) hv_bdd p t
  cont' := (ODE.continuous_boundedLipschitzFlow v (locallyLipschitz_of_contDiff hv_c1)
    hv_bdd).comp (continuous_snd.prodMk continuous_fst)
  map_add' t s p := by
    rw [add_comm]
    exact ODE.boundedLipschitzFlow_add v (locallyLipschitz_of_contDiff hv_c1) hv_bdd p s t
  map_zero' p := ODE.boundedLipschitzFlow_zero v (locallyLipschitz_of_contDiff hv_c1) hv_bdd p

/-- ODE derivative along trajectories of `twoDimFlow`. -/
lemma twoDimFlow_hasDerivAt (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (hv_c1 : ContDiff ℝ 1 v) (hv_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ p, ‖v p‖ ≤ M)
    (p : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    HasDerivAt (fun s ↦ twoDimFlow v hv_c1 hv_bdd s p)
      (v (twoDimFlow v hv_c1 hv_bdd t p)) t :=
  ODE.hasDerivAt_boundedLipschitzFlow v (locallyLipschitz_of_contDiff hv_c1) hv_bdd p t

/-- Global uniqueness of ODE solutions against `twoDimFlow`. -/
lemma twoDimFlow_eq_of_hasDerivAt (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (hv_c1 : ContDiff ℝ 1 v) (hv_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ p, ‖v p‖ ≤ M)
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγd : ∀ s : ℝ, HasDerivAt γ (v (γ s)) s) (t : ℝ) :
    twoDimFlow v hv_c1 hv_bdd t (γ 0) = γ t :=
  (congrFun (ODE.eq_boundedLipschitzFlow v (locallyLipschitz_of_contDiff hv_c1) hv_bdd hγd)
    t).symm

/-- Continuous linear rotation operator $R(t)$ on `EuclideanSpace ℝ (Fin 2)`. -/
def planarRotationCLM (t : ℝ) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  { toFun := fun x ↦ (WithLp.equiv 2 (Fin 2 → ℝ)).symm
      ![Real.cos t * x 0 - Real.sin t * x 1, Real.sin t * x 0 + Real.cos t * x 1]
    map_add' := fun x y ↦ by ext i; fin_cases i <;> simp <;> ring
    map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp <;> ring
    cont := by
      have h0 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦
          Real.cos t * x 0 - Real.sin t * x 1 := by fun_prop
      have h1 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦
          Real.sin t * x 0 + Real.cos t * x 1 := by fun_prop
      exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.continuous.comp
        (continuous_pi fun i ↦ by fin_cases i <;> assumption) }

/-- Coordinate evaluation of `planarRotationCLM` at index `0`. -/
@[simp, grind =]
lemma planarRotationCLM_apply_zero (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    planarRotationCLM t x 0 = Real.cos t * x 0 - Real.sin t * x 1 := by
  rw [planarRotationCLM]; rfl

/-- Coordinate evaluation of `planarRotationCLM` at index `1`. -/
@[simp, grind =]
lemma planarRotationCLM_apply_one (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    planarRotationCLM t x 1 = Real.sin t * x 0 + Real.cos t * x 1 := by
  rw [planarRotationCLM]; rfl

/-- Unit-speed planar rotation flow on `EuclideanSpace ℝ (Fin 2)`. -/
def planarRotationFlow : Flow ℝ (EuclideanSpace ℝ (Fin 2)) where
  toFun t x := planarRotationCLM t x
  cont' := by
    have h0 : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
        Real.cos p.1 * p.2 0 - Real.sin p.1 * p.2 1 := by fun_prop
    have h1 : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
        Real.sin p.1 * p.2 0 + Real.cos p.1 * p.2 1 := by fun_prop
    exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.continuous.comp
      (continuous_pi fun i ↦ by fin_cases i <;> assumption)
  map_add' t s x := by ext i; fin_cases i <;> simp [Real.cos_add, Real.sin_add] <;> ring
  map_zero' x := by ext i; fin_cases i <;> simp

/-- Definitional equality for `planarRotationFlow`. -/
lemma planarRotationFlow_def :
    (planarRotationFlow : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) =
      fun t x ↦ planarRotationCLM t x := by
  rw [planarRotationFlow]

/-- Evaluation of `planarRotationFlow`. -/
@[simp, grind =]
lemma planarRotationFlow_apply (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    planarRotationFlow t x = planarRotationCLM t x := by
  rw [planarRotationFlow_def]

/-- Orthogonality $R(t)^* R(t) = I$ of `planarRotationCLM t`. -/
lemma planarRotationCLM_adjoint_comp_self (t : ℝ) :
    (planarRotationCLM t).adjoint.comp (planarRotationCLM t) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
  refine ContinuousLinearMap.ext fun x ↦ ext_inner_right ℝ fun y ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.id_apply]
  simp only [PiLp.inner_apply, Fin.sum_univ_two, planarRotationCLM_apply_zero,
    planarRotationCLM_apply_one, RCLike.inner_apply, conj_trivial]
  have hcs : Real.cos t ^ 2 + Real.sin t ^ 2 = 1 := Real.cos_sq_add_sin_sq t
  calc (Real.cos t * y 0 - Real.sin t * y 1) * (Real.cos t * x 0 - Real.sin t * x 1) +
        (Real.sin t * y 0 + Real.cos t * y 1) * (Real.sin t * x 0 + Real.cos t * x 1)
      = (Real.cos t ^ 2 + Real.sin t ^ 2) * (y 0 * x 0 + y 1 * x 1) := by ring
    _ = y 0 * x 0 + y 1 * x 1 := by rw [hcs, one_mul]

/-- All singular values of `planarRotationFlow` equal `1`. -/
lemma singularValuesAt_planarRotationFlow (t : ℝ) (x : EuclideanSpace ℝ (Fin 2))
    (i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))) :
    singularValuesAt planarRotationFlow t x i = 1 := by
  rw [singularValuesAt_def]; dsimp only
  have hfderiv : fderiv ℝ (planarRotationFlow t) x = planarRotationCLM t :=
    (planarRotationCLM t).hasFDerivAt.fderiv
  have hsym := isSymmetric_adjoint_comp_self (fderiv ℝ (planarRotationFlow t) x)
  have hid : (fderiv ℝ (planarRotationFlow t) x).adjoint.comp
      (fderiv ℝ (planarRotationFlow t) x) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [hfderiv, planarRotationCLM_adjoint_comp_self]
  let k : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) := Fin.rev i
  let v := hsym.eigenvectorBasis rfl k
  have heig : (v : EuclideanSpace ℝ (Fin 2)) =
      hsym.eigenvalues rfl k • (v : EuclideanSpace ℝ (Fin 2)) :=
    (congrArg (fun f : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) ↦
      f (v : EuclideanSpace ℝ (Fin 2))) hid).symm.trans (hsym.apply_eigenvectorBasis rfl k)
  have hμ : hsym.eigenvalues rfl k = 1 := by
    by_contra hne
    have h0 : (1 - hsym.eigenvalues rfl k) • (v : EuclideanSpace ℝ (Fin 2)) = 0 := by
      rw [sub_smul, one_smul, ← heig, sub_self]
    rcases smul_eq_zero.mp h0 with hc | hv0
    · exact hne (sub_eq_zero.mp hc).symm
    · exact (hsym.eigenvectorBasis rfl).orthonormal.ne_zero k hv0
  change Real.sqrt (hsym.eigenvalues rfl k) = 1
  rw [hμ, Real.sqrt_one]

/-- `planarRotationFlow` satisfies the planar harmonic oscillator ODE $\dot{x} = -y$,
$\dot{y} = x$. -/
lemma planarRotation_hasDerivAt (p : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    HasDerivAt (fun s ↦ planarRotationFlow s p)
      (mkVec2 (-(planarRotationFlow t p 1)) (planarRotationFlow t p 0)) t := by
  have hd0 : HasDerivAt (fun s ↦ planarRotationFlow s p 0) (-(planarRotationFlow t p 1)) t :=
    (((Real.hasDerivAt_cos t).mul_const (p 0)).sub
      ((Real.hasDerivAt_sin t).mul_const (p 1))).congr_deriv
      (by simp only [planarRotationFlow_apply, planarRotationCLM_apply_one]; ring)
  have hd1 : HasDerivAt (fun s ↦ planarRotationFlow s p 1) (planarRotationFlow t p 0) t :=
    (((Real.hasDerivAt_sin t).mul_const (p 0)).add
      ((Real.hasDerivAt_cos t).mul_const (p 1))).congr_deriv
      (by simp only [planarRotationFlow_apply, planarRotationCLM_apply_zero]; ring)
  let emb2 := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm
  have hpi : HasDerivAt (fun s (j : Fin 2) ↦ planarRotationFlow s p j)
      (fun j : Fin 2 ↦ if j = 0 then -(planarRotationFlow t p 1) else planarRotationFlow t p 0)
      t := by
    rw [hasDerivAt_pi]; intro j; fin_cases j
    · simpa using hd0
    · simpa using hd1
  have heq_fun : (fun s ↦ planarRotationFlow s p) =
      emb2 ∘ fun s (j : Fin 2) ↦ planarRotationFlow s p j :=
    funext fun s ↦ PiLp.ext fun j ↦ rfl
  rw [heq_fun]
  convert emb2.hasFDerivAt.comp_hasDerivAt t hpi using 1
  apply PiLp.ext; intro j; fin_cases j <;> simp [mkVec2_def, emb2]

/-- Squared Euclidean norm is invariant along `planarRotationFlow`. -/
lemma planarRotation_sq_sum (p : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    (planarRotationFlow t p 0) ^ 2 + (planarRotationFlow t p 1) ^ 2 = (p 0) ^ 2 + (p 1) ^ 2 := by
  simp only [planarRotationFlow_apply, planarRotationCLM_apply_zero, planarRotationCLM_apply_one]
  have hcs := Real.cos_sq_add_sin_sq t
  calc (Real.cos t * p 0 - Real.sin t * p 1) ^ 2 + (Real.sin t * p 0 + Real.cos t * p 1) ^ 2
      = (Real.cos t ^ 2 + Real.sin t ^ 2) * ((p 0) ^ 2 + (p 1) ^ 2) := by ring
    _ = (p 0) ^ 2 + (p 1) ^ 2 := by rw [hcs, one_mul]

end TwoDimAndRotationHelpers

end Papers.arxiv_2402_18377
