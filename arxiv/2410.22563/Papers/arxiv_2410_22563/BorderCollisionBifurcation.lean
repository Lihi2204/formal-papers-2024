module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Indranil Ghosh, David J. W. Simpson,
   "Robust chaos in $\mathbb{R}^n$", arXiv:2410.22563 (v1), https://arxiv.org/abs/2410.22563.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_22563.PolytopeInvariance
public import Papers.arxiv_2410_22563.Lyapunov
public import Papers.arxiv_2410_22563.ObservableForm
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.OpenPartialHomeomorph.Composition
import Mathlib.Topology.Order.IntermediateValue

/-!
# Local Robust Chaos in Piecewise-`C¹` Border-Collision Bifurcations

This module formalizes §7 of Ghosh and Simpson (`arXiv:2410.22563v1`), establishing that a
continuous piecewise-`C¹` map undergoing a generic border-collision bifurcation whose
piecewise-linear approximation is observable and satisfies the one-direction-of-expansion
conditions creates a local chaotic attractor with a positive Lyapunov exponent for all
sufficiently small parameter values `ν > 0` (`\label{th:hots}`). It also verifies all hypotheses
of this theorem on the concrete three-dimensional nonlinear border-collision map
(`\label{eq:exampleMap}`). All results are proved under standard Lean axioms.

## Main declarations

* `piecewiseBcbMap`, `piecewiseBcbMap_of_le`, `piecewiseBcbMap_of_ge`,
  `continuous_piecewiseBcbMap`: two-piece map `g(y; ν)` switched across `{h(y) = 0}` and its
  continuity under matching on the switching manifold.
* `gradAtZero`, `spatialJacobianAtZero`, `paramDerivAtZero`, `fderiv_eq_sum_gradAtZero`,
  `fderiv_spatial_eq_matVec`, `fderiv_prod_at_zero`, `paramDerivAtZero_eq_of_eq_on_zeroSet`:
  first derivatives `σ = ∇h(0)`, `Â_L, Â_R`, `b̂` at the bifurcation point `(0, 0)` and their
  Fréchet-derivative representations.
* `border_collision_robust_chaos`: Theorem 7.1 (`\label{th:hots}`), proving persistence of a
  linearly scaling trapping region `S ⊆ closedBall 0 (ν * s)`, a compact invariant attractor
  `Λ ⊆ closedBall 0 (δ * s)`, existence of an orbit in `Λ` avoiding `{h = 0}`, and uniform
  positivity of the upper Lyapunov exponent along every orbit in `Λ` avoiding `{h = 0}`.
* `exampleBcbH`, `exampleBcbL`, `exampleBcbR`, `exampleBcb_robust_chaos`: the concrete 3D
  nonlinear border-collision map (`\label{eq:exampleMap}`) and full verification of all
  hypotheses of `border_collision_robust_chaos`.

## Source correspondence

* `\label{eq:generalMap}`, `\label{eq:sigma}`, `\label{eq:ball}`: `piecewiseBcbMap`,
  `gradAtZero`, `spatialJacobianAtZero`, `paramDerivAtZero`.
* `\label{th:hots}`, `\label{it:1}`, `\label{it:2}`, `\label{it:3}`, `\label{eq:hotsProof10}`,
  `\label{eq:hotsProof20}`: `border_collision_robust_chaos`.
* `\label{eq:exampleMap}`: `exampleBcbH`, `exampleBcbL`, `exampleBcbR`,
  `exampleBcb_robust_chaos`.
-/

public section

open scoped BigOperators Topology
open Polynomial

namespace Papers.arxiv_2410_22563

/-! ### Piecewise-`C¹` Border-Collision Map and Derivatives at `(0, 0)` -/

/-- Two-piece map `g(y; ν)` given by `gL(y, ν)` for `h(y) ≤ 0` and `gR(y, ν)` for `h(y) > 0`
(`\label{eq:generalMap}`). -/
noncomputable def piecewiseBcbMap {n : ℕ}
    (gL gR : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (ν : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  if h y ≤ 0 then gL (y, ν) else gR (y, ν)

lemma piecewiseBcbMap_def {n : ℕ}
    (gL gR : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (ν : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    piecewiseBcbMap gL gR h ν y = if h y ≤ 0 then gL (y, ν) else gR (y, ν) := by rfl

/-- Evaluation of `piecewiseBcbMap` on the left region `h(y) ≤ 0`. -/
lemma piecewiseBcbMap_of_le {n : ℕ}
    (gL gR : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (ν : ℝ)
    {y : EuclideanSpace ℝ (Fin n)} (hy : h y ≤ 0) :
    piecewiseBcbMap gL gR h ν y = gL (y, ν) := by
  simp [piecewiseBcbMap_def, hy]

/-- Evaluation of `piecewiseBcbMap` on the strict right region `0 < h(y)`. -/
lemma piecewiseBcbMap_of_pos {n : ℕ}
    (gL gR : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (ν : ℝ)
    {y : EuclideanSpace ℝ (Fin n)} (hy : 0 < h y) :
    piecewiseBcbMap gL gR h ν y = gR (y, ν) := by
  have hnot : ¬ h y ≤ 0 := not_le.mpr hy
  simp [piecewiseBcbMap_def, hnot]

/-- Evaluation of `piecewiseBcbMap` on the right region `0 ≤ h(y)` when the pieces match on
`{h(y) = 0}`. -/
lemma piecewiseBcbMap_of_ge {n : ℕ}
    (gL gR : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (ν : ℝ)
    (heq : ∀ y : EuclideanSpace ℝ (Fin n), h y = 0 → gL (y, ν) = gR (y, ν))
    {y : EuclideanSpace ℝ (Fin n)} (hy : 0 ≤ h y) :
    piecewiseBcbMap gL gR h ν y = gR (y, ν) := by
  rcases hy.eq_or_lt with h0 | hpos
  · rw [piecewiseBcbMap_of_le gL gR h ν h0.symm.le]; exact heq y h0.symm
  · exact piecewiseBcbMap_of_pos gL gR h ν hpos

/-- Continuity of `piecewiseBcbMap` when `gL`, `gR`, and `h` are continuous and the pieces match
on `{h(y) = 0}`. -/
lemma continuous_piecewiseBcbMap {n : ℕ}
    {gL gR : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → ℝ} {ν : ℝ}
    (hgL : Continuous fun y ↦ gL (y, ν)) (hgR : Continuous fun y ↦ gR (y, ν))
    (hh : Continuous h)
    (heq : ∀ y : EuclideanSpace ℝ (Fin n), h y = 0 → gL (y, ν) = gR (y, ν)) :
    Continuous (piecewiseBcbMap gL gR h ν) :=
  Continuous.if_le hgL hgR hh continuous_const heq

/-- Gradient vector `σ = ∇h(0)` of the switching function `h` at the origin
(`\label{eq:sigma}`). -/
noncomputable def gradAtZero {n : ℕ} (h : EuclideanSpace ℝ (Fin n) → ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ fderiv ℝ h 0 (EuclideanSpace.single i 1)

lemma gradAtZero_def {n : ℕ} (h : EuclideanSpace ℝ (Fin n) → ℝ) :
    gradAtZero h = WithLp.toLp 2 fun i ↦ fderiv ℝ h 0 (EuclideanSpace.single i 1) := by rfl

@[simp]
lemma gradAtZero_apply {n : ℕ} (h : EuclideanSpace ℝ (Fin n) → ℝ) (i : Fin n) :
    gradAtZero h i = fderiv ℝ h 0 (EuclideanSpace.single i 1) := by rfl

/-- Spatial Jacobian matrix `D_y g(0, 0)` at the bifurcation point. -/
noncomputable def spatialJacobianAtZero {n : ℕ}
    (g : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ fderiv ℝ (fun y ↦ g (y, 0)) 0 (EuclideanSpace.single j 1) i

lemma spatialJacobianAtZero_def {n : ℕ}
    (g : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n)) :
    spatialJacobianAtZero g =
      Matrix.of fun i j ↦ fderiv ℝ (fun y ↦ g (y, 0)) 0 (EuclideanSpace.single j 1) i := by rfl

@[simp]
lemma spatialJacobianAtZero_apply {n : ℕ}
    (g : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    spatialJacobianAtZero g i j =
      fderiv ℝ (fun y ↦ g (y, 0)) 0 (EuclideanSpace.single j 1) i := by
  rfl

/-- Parameter derivative vector `∂_ν g(0, 0)` at the bifurcation point. -/
noncomputable def paramDerivAtZero {n : ℕ}
    (g : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  fderiv ℝ (fun ν ↦ g (0, ν)) 0 1

lemma paramDerivAtZero_def {n : ℕ}
    (g : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n)) :
    paramDerivAtZero g = fderiv ℝ (fun ν ↦ g (0, ν)) 0 1 := by rfl

private lemma euclideanSpace_sum_apply {ι : Type*} {n : ℕ}
    (s : Finset ι) (f : ι → EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    (∑ i ∈ s, f i) j = ∑ i ∈ s, f i j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma euclideanSpace_eq_sum_single {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    v = ∑ i : Fin n, v i • EuclideanSpace.single i (1 : ℝ) := by
  ext j
  rw [euclideanSpace_sum_apply]
  simp [PiLp.single_apply]

/-- The Fréchet derivative of `h` at `0` equals the inner product with `gradAtZero h`. -/
lemma fderiv_eq_sum_gradAtZero {n : ℕ} (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ h 0 v = ∑ i : Fin n, gradAtZero h i * v i := by
  conv_lhs => rw [euclideanSpace_eq_sum_single v]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, mul_comm, gradAtZero_apply]

/-- The spatial Fréchet derivative of `y ↦ g (y, 0)` at `0` equals multiplication by
`spatialJacobianAtZero g`. -/
lemma fderiv_spatial_eq_matVec {n : ℕ}
    (g : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fun y ↦ g (y, 0)) 0 v = matVec (spatialJacobianAtZero g) v := by
  ext i
  conv_lhs => rw [euclideanSpace_eq_sum_single v]
  rw [map_sum, euclideanSpace_sum_apply, matVec_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [map_smul, PiLp.smul_apply, smul_eq_mul, mul_comm, spatialJacobianAtZero_apply]

/-- The spatial Fréchet derivative of `y ↦ g (y, 0)` at `0` as a continuous linear map. -/
lemma fderiv_spatial_eq_matVecCLM {n : ℕ}
    (g : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fun y ↦ g (y, 0)) 0 = matVecCLM (spatialJacobianAtZero g) :=
  ContinuousLinearMap.ext fun v ↦ (fderiv_spatial_eq_matVec g v).trans (matVecCLM_apply _ v).symm

/-- Joint Fréchet derivative of a `C¹` map `g : ℝ^n × ℝ → ℝ^n` at `(0, 0)` in terms of its
spatial Jacobian and parameter derivative. -/
lemma fderiv_prod_at_zero {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n)} (hg : ContDiff ℝ 1 g)
    (v : EuclideanSpace ℝ (Fin n)) (s : ℝ) :
    fderiv ℝ g (0, 0) (v, s) =
      matVec (spatialJacobianAtZero g) v + s • paramDerivAtZero g := by
  have hdiff : HasFDerivAt g (fderiv ℝ g (0, 0)) ((0 : EuclideanSpace ℝ (Fin n)), (0 : ℝ)) :=
    ((hg.differentiable one_ne_zero) (0, 0)).hasFDerivAt
  have hsp : HasFDerivAt (fun y ↦ g (y, (0 : ℝ)))
      ((fderiv ℝ g (0, 0)).comp (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) ℝ)) 0 :=
    HasFDerivAt.comp (f := fun y : EuclideanSpace ℝ (Fin n) ↦ (y, (0 : ℝ))) (g := g) 0 hdiff
      ((hasFDerivAt_id (0 : EuclideanSpace ℝ (Fin n))).prodMk
        (hasFDerivAt_const (0 : ℝ) (0 : EuclideanSpace ℝ (Fin n))))
  have hpa : HasFDerivAt (fun t : ℝ ↦ g ((0 : EuclideanSpace ℝ (Fin n)), t))
      ((fderiv ℝ g (0, 0)).comp (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n)) ℝ)) 0 :=
    HasFDerivAt.comp (f := fun t : ℝ ↦ ((0 : EuclideanSpace ℝ (Fin n)), t)) (g := g) 0 hdiff
      ((hasFDerivAt_const (0 : EuclideanSpace ℝ (Fin n)) (0 : ℝ)).prodMk (hasFDerivAt_id (0 : ℝ)))
  have hv_eq : fderiv ℝ g (0, 0) (v, (0 : ℝ)) = matVec (spatialJacobianAtZero g) v := by
    rw [← fderiv_spatial_eq_matVec g v, hsp.fderiv]; rfl
  have hs_eq :
      fderiv ℝ g (0, 0) ((0 : EuclideanSpace ℝ (Fin n)), s) = s • paramDerivAtZero g := by
    have h1 : fderiv ℝ g (0, 0) ((0 : EuclideanSpace ℝ (Fin n)), 1) = paramDerivAtZero g := by
      rw [paramDerivAtZero_def, hpa.fderiv]; rfl
    have hsm : ((0 : EuclideanSpace ℝ (Fin n)), s) =
        s • ((0 : EuclideanSpace ℝ (Fin n)), (1 : ℝ)) := by ext <;> simp
    rw [hsm, map_smul, h1]
  have hsplit : (v, s) = (v, (0 : ℝ)) + ((0 : EuclideanSpace ℝ (Fin n)), s) := by ext <;> simp
  rw [hsplit, map_add, hv_eq, hs_eq]

/-- If `gL` and `gR` coincide on `{h(y) = 0} × ℝ` and `h(0) = 0`, then their parameter derivatives
at `(0, 0)` coincide. -/
lemma paramDerivAtZero_eq_of_eq_on_zeroSet {n : ℕ}
    {gL gR : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → ℝ} (hh0 : h 0 = 0)
    (heq : ∀ (y : EuclideanSpace ℝ (Fin n)) (ν : ℝ), h y = 0 → gL (y, ν) = gR (y, ν)) :
    paramDerivAtZero gL = paramDerivAtZero gR := by
  have hfun : (fun ν : ℝ ↦ gL (0, ν)) = (fun ν : ℝ ↦ gR (0, ν)) := funext fun ν ↦ heq 0 ν hh0
  rw [paramDerivAtZero_def, paramDerivAtZero_def, hfun]

/-! ### Local Normal-Form Coordinate Change and Spatial Blow-Up Helpers -/

private noncomputable def linArgCLM {n : ℕ} (P₀ : Matrix (Fin n) (Fin n) ℝ) (c : ℝ)
    (γ : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (matVecCLM P₀⁻¹).comp
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) ℝ +
      (c⁻¹ • ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) ℝ).smulRight γ)

private lemma linArgCLM_apply {n : ℕ} (P₀ : Matrix (Fin n) (Fin n) ℝ) (c : ℝ)
    (γ : EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin n) × ℝ) :
    linArgCLM P₀ c γ p = matVec P₀⁻¹ (p.1 + (p.2 / c) • γ) := by
  simp [linArgCLM, div_eq_inv_mul]

private noncomputable def shiftCLM {n : ℕ} (c : ℝ) (γ : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (c⁻¹ • ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) ℝ).smulRight γ

private lemma shiftCLM_apply {n : ℕ} (c : ℝ) (γ : EuclideanSpace ℝ (Fin n))
    (p : EuclideanSpace ℝ (Fin n) × ℝ) :
    shiftCLM c γ p = (p.2 / c) • γ := by
  simp [shiftCLM, div_eq_inv_mul]

private def bcnfLinCLM {n : ℕ} (a : Fin n → ℝ) :
    EuclideanSpace ℝ (Fin n) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (matVecCLM (bcnfMatrix a)).comp (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) ℝ) +
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) ℝ).smulRight (bcnfVec n)

private lemma bcnfLinCLM_apply {n : ℕ} (a : Fin n → ℝ)
    (p : EuclideanSpace ℝ (Fin n) × ℝ) :
    bcnfLinCLM a p = matVec (bcnfMatrix a) p.1 + p.2 • bcnfVec n := by
  simp [bcnfLinCLM]

private noncomputable def radRetract {n : ℕ} (t : ℝ)
    (u : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (t / max t ‖u‖) • u

private lemma continuous_radRetract {n : ℕ} {t : ℝ} (ht : 0 < t) :
    Continuous (radRetract (n := n) t) :=
  (continuous_const.div (continuous_const.max continuous_norm) fun u ↦
    (lt_of_lt_of_le ht (le_max_left t ‖u‖)).ne').smul continuous_id

private lemma radRetract_eq_self {n : ℕ} {t : ℝ} (ht : 0 < t)
    {u : EuclideanSpace ℝ (Fin n)} (hu : u ∈ Metric.closedBall 0 t) :
    radRetract t u = u := by
  have hle : ‖u‖ ≤ t := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
  simp [radRetract, max_eq_left hle, div_self ht.ne']

private lemma radRetract_mem_closedBall {n : ℕ} {t : ℝ} (ht : 0 < t)
    (u : EuclideanSpace ℝ (Fin n)) :
    radRetract t u ∈ Metric.closedBall 0 t := by
  rw [Metric.mem_closedBall, dist_zero_right, radRetract, norm_smul, Real.norm_eq_abs]
  have hm : 0 < max t ‖u‖ := lt_of_lt_of_le ht (le_max_left t ‖u‖)
  rw [abs_of_pos (div_pos ht hm), div_mul_eq_mul_div, div_le_iff₀ hm]
  exact mul_le_mul_of_nonneg_left (le_max_right t ‖u‖) ht.le

private lemma firstCoord_radRetract_eq_zero_iff {n : ℕ} {t : ℝ} (ht : 0 < t)
    (u : EuclideanSpace ℝ (Fin n)) :
    firstCoord (radRetract t u) = 0 ↔ firstCoord u = 0 := by
  have hfac : 0 < t / max t ‖u‖ := div_pos ht (lt_of_lt_of_le ht (le_max_left t ‖u‖))
  rw [radRetract, firstCoord_smul, mul_eq_zero]
  exact ⟨fun h ↦ h.resolve_left hfac.ne', fun h ↦ Or.inr h⟩

/-- The transformed nonlinear error `E_Z` is `C¹` on a ball around `(0, 0)` and vanishes to first
order at `(0, 0)`. -/
private lemma error_term_contDiff_and_fderiv_zero {n : ℕ}
    {gZ : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → ℝ}
    {σ bHat : EuclideanSpace ℝ (Fin n)}
    {P₀ : Matrix (Fin n) (Fin n) ℝ} {aZ : Fin n → ℝ} {ρ₀ : ℝ}
    (φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hn0 : 0 < n) (hc : shiftElimScalar (matVec P₀ bHat) ≠ 0) (hP₀ : IsUnit P₀.det)
    (hgZ : ContDiff ℝ 1 gZ) (hgZ0 : gZ (0, 0) = 0)
    (hh : ContDiff ℝ 1 h) (hh0 : h 0 = 0)
    (hσ : ∀ v : EuclideanSpace ℝ (Fin n), fderiv ℝ h 0 v = ∑ i : Fin n, σ i * v i)
    (hbHat : paramDerivAtZero gZ = bHat)
    (hsim : P₀ * spatialJacobianAtZero gZ = bcnfMatrix aZ * P₀)
    (hφ_symm0 : φ.symm 0 = 0)
    (hφ_cd : ContDiffOn ℝ 1 φ.symm φ.target)
    (hφ_strict : HasStrictFDerivAt φ.symm
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) 0)
    (hball : ∀ p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n) × ℝ) ρ₀,
      linArgCLM P₀ (shiftElimScalar (matVec P₀ bHat)) (shiftElimVec (matVec P₀ bHat)) p ∈
        φ.target) :
    let c := shiftElimScalar (matVec P₀ bHat)
    let γ := shiftElimVec (matVec P₀ bHat)
    let E : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n) :=
      fun p ↦
        matVecCLM P₀ (linearizeManifold h σ (gZ (φ.symm (linArgCLM P₀ c γ p), p.2 / c))) -
          shiftCLM c γ p - bcnfLinCLM aZ p
    ContDiffOn ℝ 1 E (Metric.ball (0 : EuclideanSpace ℝ (Fin n) × ℝ) ρ₀) ∧
      E (0, 0) = 0 ∧ fderiv ℝ E (0, 0) = 0 := by
  intro c γ E
  have hy_cd : ContDiffOn ℝ 1 (fun p ↦ φ.symm (linArgCLM P₀ c γ p))
      (Metric.ball (0 : EuclideanSpace ℝ (Fin n) × ℝ) ρ₀) :=
    hφ_cd.comp (linArgCLM P₀ c γ).contDiff.contDiffOn hball
  have hpair_cd : ContDiffOn ℝ 1 (fun p ↦ (φ.symm (linArgCLM P₀ c γ p), p.2 / c))
      (Metric.ball (0 : EuclideanSpace ℝ (Fin n) × ℝ) ρ₀) :=
    hy_cd.prodMk ((contDiff_snd.div_const c).contDiffOn)
  have hG_cd : ContDiffOn ℝ 1
      (fun p ↦ matVecCLM P₀ (linearizeManifold h σ (gZ (φ.symm (linArgCLM P₀ c γ p), p.2 / c))))
      (Metric.ball (0 : EuclideanSpace ℝ (Fin n) × ℝ) ρ₀) :=
    ((matVecCLM P₀).contDiff.comp ((contDiff_linearizeManifold σ hh).comp hgZ)).contDiffOn.comp
      hpair_cd (fun _ _ ↦ Set.mem_univ _)
  have hE_cd : ContDiffOn ℝ 1 E (Metric.ball (0 : EuclideanSpace ℝ (Fin n) × ℝ) ρ₀) :=
    (hG_cd.sub (shiftCLM c γ).contDiff.contDiffOn).sub (bcnfLinCLM aZ).contDiff.contDiffOn
  have hlin0 : linArgCLM P₀ c γ (0, 0) = 0 := by rw [linArgCLM_apply]; simp
  have hE0 : E (0, 0) = 0 := by
    simp [E, hlin0, shiftCLM_apply, bcnfLinCLM_apply, hφ_symm0, hgZ0, linearizeManifold_zero hh0]
  have hy_fderiv : HasFDerivAt (fun p ↦ φ.symm (linArgCLM P₀ c γ p))
      (linArgCLM P₀ c γ) (0, 0) := by
    have h1 : HasFDerivAt φ.symm (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))
        (linArgCLM P₀ c γ (0, 0)) := by
      rw [hlin0]; exact hφ_strict.hasFDerivAt
    have hcomp := h1.comp (0, 0) (linArgCLM P₀ c γ).hasFDerivAt
    rw [ContinuousLinearMap.id_comp] at hcomp
    exact hcomp
  have hpair_fderiv : HasFDerivAt (fun p ↦ (φ.symm (linArgCLM P₀ c γ p), p.2 / c))
      ((linArgCLM P₀ c γ).prod (c⁻¹ • ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) ℝ))
      (0, 0) := by
    have hsnd : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ p.2 / c)
        (c⁻¹ • ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) ℝ) (0, 0) := by
      have h1 : (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ p.2 / c) =
          (c⁻¹ • ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) ℝ) := by
        ext p; simp [div_eq_inv_mul]
      rw [h1]
      exact (c⁻¹ • ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) ℝ).hasFDerivAt
    exact hy_fderiv.prodMk hsnd
  have hgZ_fderiv : HasFDerivAt (fun p ↦ gZ (φ.symm (linArgCLM P₀ c γ p), p.2 / c))
      ((fderiv ℝ gZ (0, 0)).comp
        ((linArgCLM P₀ c γ).prod (c⁻¹ • ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) ℝ)))
      (0, 0) := by
    have h0 : (φ.symm (linArgCLM P₀ c γ (0, 0)), (0 : ℝ) / c) = (0, 0) := by
      rw [hlin0, hφ_symm0, zero_div]
    have hdiff : HasFDerivAt gZ (fderiv ℝ gZ (0, 0))
        (φ.symm (linArgCLM P₀ c γ (0, 0)), (0 : ℝ) / c) := by
      rw [h0]; exact ((hgZ.differentiable one_ne_zero) (0, 0)).hasFDerivAt
    exact hdiff.comp (0, 0) hpair_fderiv
  have hlin_fderiv :
      HasFDerivAt (fun p ↦ linearizeManifold h σ (gZ (φ.symm (linArgCLM P₀ c γ p), p.2 / c)))
        ((fderiv ℝ gZ (0, 0)).comp
          ((linArgCLM P₀ c γ).prod
            (c⁻¹ • ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) ℝ))) (0, 0) := by
    have h0 : gZ (φ.symm (linArgCLM P₀ c γ (0, 0)), (0 : ℝ) / c) = 0 := by
      rw [hlin0, hφ_symm0, zero_div, hgZ0]
    have hlm : HasFDerivAt (linearizeManifold h σ)
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))
        (gZ (φ.symm (linArgCLM P₀ c γ (0, 0)), (0 : ℝ) / c)) := by
      rw [h0]; exact (hasStrictFDerivAt_linearizeManifold_zero hh hσ).hasFDerivAt
    have hcomp := hlm.comp (0, 0) hgZ_fderiv
    rw [ContinuousLinearMap.id_comp] at hcomp
    exact hcomp
  have hG_fderiv :
      HasFDerivAt
        (fun p ↦ matVecCLM P₀
            (linearizeManifold h σ (gZ (φ.symm (linArgCLM P₀ c γ p), p.2 / c))) -
          shiftCLM c γ p)
        ((matVecCLM P₀).comp ((fderiv ℝ gZ (0, 0)).comp
          ((linArgCLM P₀ c γ).prod
            (c⁻¹ • ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) ℝ))) - shiftCLM c γ)
        (0, 0) :=
    ((matVecCLM P₀).hasFDerivAt.comp (0, 0) hlin_fderiv).sub (shiftCLM c γ).hasFDerivAt
  have hG_eq :
      (matVecCLM P₀).comp ((fderiv ℝ gZ (0, 0)).comp
        ((linArgCLM P₀ c γ).prod
          (c⁻¹ • ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) ℝ))) - shiftCLM c γ =
      bcnfLinCLM aZ := by
    refine ContinuousLinearMap.ext fun ⟨dx, dμ⟩ ↦ ?_
    simp only [sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      smul_apply, ContinuousLinearMap.coe_snd', smul_eq_mul, matVecCLM_apply, linArgCLM_apply,
      shiftCLM_apply, bcnfLinCLM_apply]
    rw [← div_eq_inv_mul, fderiv_prod_at_zero hgZ, hbHat, matVec_add, matVec_smul, ← matVec_mul,
      ← matVec_mul, hsim, Matrix.mul_assoc, Matrix.mul_nonsing_inv P₀ hP₀, Matrix.mul_one,
      matVec_add, matVec_smul]
    have hcomb :
        matVec (bcnfMatrix aZ) dx + (dμ / c) • matVec (bcnfMatrix aZ) γ +
            (dμ / c) • matVec P₀ bHat - (dμ / c) • γ =
          matVec (bcnfMatrix aZ) dx +
            (dμ / c) • (matVec (bcnfMatrix aZ) γ - γ + matVec P₀ bHat) := by
      ext j; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [hcomb, bcnfMatrix_shiftElimVec aZ (matVec P₀ bHat) hn0, smul_smul, div_mul_cancel₀ dμ hc]
  have hE_fderiv :
      HasFDerivAt E (0 : EuclideanSpace ℝ (Fin n) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin n)) (0, 0) := by
    have hsub := hG_fderiv.sub (bcnfLinCLM aZ).hasFDerivAt
    rwa [hG_eq, sub_self] at hsub
  exact ⟨hE_cd, hE0, hE_fderiv.fderiv⟩

/-- Uniform `C⁰` and `C¹` smallness of the blown-up nonlinear error `u ↦ μ⁻¹ • E (μ • u, μ)` on
`closedBall 0 t` as `μ → 0⁺`. -/
private lemma blowup_error_small {n : ℕ}
    {E : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n)}
    {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (hE_cd : ContDiffOn ℝ 1 E (Metric.ball (0 : EuclideanSpace ℝ (Fin n) × ℝ) ρ₀))
    (hE0 : E (0, 0) = 0) (hfderiv0 : fderiv ℝ E (0, 0) = 0)
    {t ε : ℝ} (ht : 0 < t) (hε : 0 < ε) :
    ∃ δ > 0, ∀ μ : ℝ, 0 < μ → μ < δ →
      (∀ u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) t,
        (μ • u, μ) ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n) × ℝ) ρ₀) ∧
      (∀ u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) t,
        ‖μ⁻¹ • E (μ • u, μ)‖ < ε) ∧
      (∀ u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) t,
        HasFDerivAt (fun u' ↦ μ⁻¹ • E (μ • u', μ))
          ((fderiv ℝ E (μ • u, μ)).comp
            (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) ℝ)) u ∧
        ‖(fderiv ℝ E (μ • u, μ)).comp
            (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) ℝ)‖ < ε) := by
  let M : ℝ := max t 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right t 1)
  have ht_le_M : t ≤ M := le_max_left t 1
  have h1_le_M : 1 ≤ M := le_max_right t 1
  let η : ℝ := min (ε / (2 * M)) (ε / 2)
  have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
  have hcont_fd : ContinuousAt (fderiv ℝ E) (0, 0) :=
    (hE_cd.continuousOn_fderiv_of_isOpen Metric.isOpen_ball le_rfl).continuousAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hρ₀))
  have hev_fd : ∀ᶠ p in 𝓝 (0 : EuclideanSpace ℝ (Fin n) × ℝ), ‖fderiv ℝ E p‖ < η := by
    have hbm : Metric.ball (0 : EuclideanSpace ℝ (Fin n) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin n)) η ∈
        𝓝 (fderiv ℝ E (0, 0)) := by rw [hfderiv0]; exact Metric.ball_mem_nhds 0 hη_pos
    exact (hcont_fd.eventually hbm).mono fun p hp ↦ by simpa [Metric.mem_ball, dist_zero_right]
      using hp
  rcases Metric.mem_nhds_iff.mp hev_fd with ⟨ρ₁, hρ₁_pos, hρ₁_sub⟩
  let ρ : ℝ := min ρ₀ ρ₁
  have hρ_pos : 0 < ρ := lt_min hρ₀ hρ₁_pos
  have hρ_sub_ρ₀ : Metric.ball (0 : EuclideanSpace ℝ (Fin n) × ℝ) ρ ⊆
      Metric.ball (0 : EuclideanSpace ℝ (Fin n) × ℝ) ρ₀ :=
    Metric.ball_subset_ball (min_le_left ρ₀ ρ₁)
  have hρ_fd : ∀ p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n) × ℝ) ρ, ‖fderiv ℝ E p‖ ≤ η :=
    fun p hp ↦ (hρ₁_sub (Metric.ball_subset_ball (min_le_right ρ₀ ρ₁) hp)).le
  let δ : ℝ := ρ / (M + 1)
  have hδ_pos : 0 < δ := by positivity
  have hinl_norm : ‖ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) ℝ‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    change ‖(v, (0 : ℝ))‖ ≤ 1 * ‖v‖
    rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg v), one_mul]
  refine ⟨δ, hδ_pos, fun μ hμ_pos hμ_lt ↦ ?_⟩
  have hnorm_p : ∀ u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) t,
      ‖(μ • u, μ)‖ ≤ μ * M := fun u hu ↦ by
    have hu_le : ‖u‖ ≤ t := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
    rw [Prod.norm_def, norm_smul, Real.norm_eq_abs, abs_of_pos hμ_pos]
    exact max_le (mul_le_mul_of_nonneg_left (hu_le.trans ht_le_M) hμ_pos.le)
      (by calc μ = μ * 1 := (mul_one μ).symm
            _ ≤ μ * M := mul_le_mul_of_nonneg_left h1_le_M hμ_pos.le)
  have hmem_ρ : ∀ u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) t,
      (μ • u, μ) ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n) × ℝ) ρ := fun u hu ↦ by
    rw [Metric.mem_ball, dist_zero_right]
    have h1 : μ * (M + 1) < ρ := (lt_div_iff₀ (by positivity : 0 < M + 1)).mp hμ_lt
    exact (hnorm_p u hu).trans_lt (by nlinarith)
  have hdiff_ρ : DifferentiableOn ℝ E (Metric.ball (0 : EuclideanSpace ℝ (Fin n) × ℝ) ρ) :=
    (hE_cd.differentiableOn one_ne_zero).mono hρ_sub_ρ₀
  refine ⟨fun u hu ↦ hρ_sub_ρ₀ (hmem_ρ u hu), fun u hu ↦ ?_, fun u hu ↦ ?_⟩
  · have hmem := hmem_ρ u hu
    have hmvt :=
      (convex_ball (0 : EuclideanSpace ℝ (Fin n) × ℝ) ρ).norm_image_sub_le_of_norm_fderiv_le
        (fun z hz ↦ (hdiff_ρ z hz).differentiableAt (Metric.isOpen_ball.mem_nhds hz))
        hρ_fd (Metric.mem_ball_self hρ_pos) hmem
    rw [sub_zero, show E 0 = 0 from hE0, sub_zero] at hmvt
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hμ_pos)]
    calc μ⁻¹ * ‖E (μ • u, μ)‖ ≤ μ⁻¹ * (η * ‖(μ • u, μ)‖) :=
          mul_le_mul_of_nonneg_left hmvt (inv_nonneg.mpr hμ_pos.le)
      _ ≤ μ⁻¹ * (η * (μ * M)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hnorm_p u hu) hη_pos.le)
            (inv_nonneg.mpr hμ_pos.le)
      _ = η * M := by field_simp [hμ_pos.ne']
      _ ≤ (ε / (2 * M)) * M := mul_le_mul_of_nonneg_right (min_le_left _ _) hM_pos.le
      _ = ε / 2 := by field_simp [hM_pos.ne']
      _ < ε := by linarith
  · have hmem := hmem_ρ u hu
    have hE_at : HasFDerivAt E (fderiv ℝ E (μ • u, μ)) (μ • u, μ) :=
      ((hdiff_ρ (μ • u, μ) hmem).differentiableAt (Metric.isOpen_ball.mem_nhds hmem)).hasFDerivAt
    have harg : HasFDerivAt (fun u' : EuclideanSpace ℝ (Fin n) ↦ (μ • u', μ))
        (μ • ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) ℝ) u := by
      have h1 := ((hasFDerivAt_id (𝕜 := ℝ) u).const_smul μ).prodMk
        (hasFDerivAt_const (𝕜 := ℝ) μ u)
      have heq : (μ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).prod
          (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) =
          μ • ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) ℝ := by ext v <;> simp
      rwa [heq] at h1
    have hcomp := (hE_at.comp u harg).const_smul μ⁻¹
    have hclm_eq :
        μ⁻¹ • (fderiv ℝ E (μ • u, μ)).comp
            (μ • ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) ℝ) =
          (fderiv ℝ E (μ • u, μ)).comp
            (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) ℝ) := by
      ext v; simp [smul_smul, inv_mul_cancel₀ hμ_pos.ne']
    rw [hclm_eq] at hcomp
    refine ⟨hcomp, ?_⟩
    have hfd_lt : ‖fderiv ℝ E (μ • u, μ)‖ < η :=
      hρ₁_sub (Metric.ball_subset_ball (min_le_right ρ₀ ρ₁) hmem)
    calc ‖(fderiv ℝ E (μ • u, μ)).comp (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) ℝ)‖
        ≤ ‖fderiv ℝ E (μ • u, μ)‖ *
            ‖ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) ℝ‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖fderiv ℝ E (μ • u, μ)‖ * 1 := mul_le_mul_of_nonneg_left hinl_norm (norm_nonneg _)
      _ = ‖fderiv ℝ E (μ • u, μ)‖ := mul_one _
      _ < η := hfd_lt
      _ ≤ ε / 2 := min_le_right _ _
      _ < ε := by linarith

/-! ### Main Border-Collision Bifurcation Theorem (`\label{th:hots}`) -/

/-- Theorem 7.1 (`\label{th:hots}`): a continuous piecewise-`C¹` map undergoing a generic
border-collision bifurcation whose piecewise-linear approximation is observable, unfolds
transversely in the right half-space, and satisfies the one-direction-of-expansion bounds creates
a local robust chaotic attractor with a positive Lyapunov exponent for all sufficiently small
`ν > 0`. -/
theorem border_collision_robust_chaos {n : ℕ}
    {gL gR : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → ℝ} {α β r : ℝ}
    (hgL : ContDiff ℝ 1 gL) (hgR : ContDiff ℝ 1 gR) (hh : ContDiff ℝ 1 h)
    (heq : ∀ (y : EuclideanSpace ℝ (Fin n)) (ν : ℝ), h y = 0 → gL (y, ν) = gR (y, ν))
    (hg0 : gL (0, 0) = 0) (hh0 : h 0 = 0)
    (hobs : ∀ (μ : ℂ) (v : Fin n → ℂ), v ≠ 0 →
      ((spatialJacobianAtZero gL).map (algebraMap ℝ ℂ)).mulVec v = μ • v →
      ∑ i : Fin n, (gradAtZero h i : ℂ) * v i ≠ 0)
    (htrans : 0 < ∑ i : Fin n, gradAtZero h i *
      matVec (1 - spatialJacobianAtZero gR)⁻¹ (paramDerivAtZero gL) i)
    (hspec : HasOneUnstableDirection (spatialJacobianAtZero gL) (spatialJacobianAtZero gR) α β r)
    (hrA : r * (n - 1 : ℝ) < (3 / 7) * (1 - 1 / α))
    (hrB : r * (n - 1 : ℝ) < (3 / 7) * (1 - 1 / β))
    (hrC : r * (n - 1 : ℝ) < (1 / 10) * (1 / α + 1 / β - 1)) :
    ∃ δ > 0, ∃ s > 0, ∃ c > 1, ∀ ν : ℝ, 0 < ν → ν < δ →
      let g := piecewiseBcbMap gL gR h ν
      ∃ S : Set (EuclideanSpace ℝ (Fin n)),
        IsTrappingRegion g S ∧
        S ⊆ Metric.closedBall 0 (ν * s) ∧
        let Λ := trappingAttractor g S
        Λ.Nonempty ∧
        IsCompact Λ ∧
        g '' Λ = Λ ∧
        Λ ⊆ Metric.closedBall 0 (δ * s) ∧
        (∃ y ∈ Λ, ∀ j : ℕ, h (g^[j] y) ≠ 0) ∧
        ∀ y ∈ Λ, (∀ j : ℕ, h (g^[j] y) ≠ 0) →
          ∃ w : EuclideanSpace ℝ (Fin n), w ≠ 0 ∧
            (∀ k : ℕ, DifferentiableAt ℝ (g^[k]) y) ∧
            Real.log c ≤ upperLyapunovExp g y w ∧
            0 < upperLyapunovExp g y w := by
  let AL : Matrix (Fin n) (Fin n) ℝ := spatialJacobianAtZero gL
  let AR : Matrix (Fin n) (Fin n) ℝ := spatialJacobianAtZero gR
  let σ : EuclideanSpace ℝ (Fin n) := gradAtZero h
  let bHat : EuclideanSpace ℝ (Fin n) := paramDerivAtZero gL
  rcases (hasOneUnstableDirection_def ..).mp hspec with ⟨hn2, hα, hβ, hr0, _, _, _⟩
  have hn0 : 0 < n := by omega
  have hσ_ne : σ ≠ 0 := by
    intro h0
    have hsum0 : ∑ i : Fin n, σ i * matVec (1 - AR)⁻¹ bHat i = 0 := by simp [h0]
    linarith [htrans]
  have hgR0 : gR (0, 0) = 0 := (heq 0 0 hh0).symm.trans hg0
  have hbHatR : paramDerivAtZero gR = bHat := (paramDerivAtZero_eq_of_eq_on_zeroSet hh0 heq).symm
  have hker := (fderiv_eq_on_ker_of_eq_on_zeroSet hgL hgR hh hh0 hσ_ne
    (fderiv_eq_sum_gradAtZero h) heq).1
  rcases exists_rankOne_sub_of_eq_on_ker AL AR σ hσ_ne (fun w hw ↦ by
    rw [← fderiv_spatial_eq_matVec gL w, ← fderiv_spatial_eq_matVec gR w]; exact hker w hw) with
    ⟨ξ, hξ⟩
  let P₀ : Matrix (Fin n) (Fin n) ℝ := observableTransform AL σ
  have hP₀ : IsUnit P₀.det :=
    isUnit_det_observableTransform AL σ (isUnit_det_observabilityMatrix AL σ hobs)
  let aL : Fin n → ℝ := charPolyCoeffsVec AL
  have hsimL : P₀ * AL = bcnfMatrix aL * P₀ := observableTransform_mul_left AL σ
  rcases observableTransform_mul_right AL AR σ ξ hn0 hξ with ⟨aR, hsimR⟩
  rcases (hasOneUnstableDirection_bcnf_iff aL aR α β r).mp
    (hasOneUnstableDirection_of_similar hP₀ hsimL hsimR hspec) with ⟨lamL, lamR, hExp⟩
  have hΔR_pos : 0 < bcnfDelta aR := bcnfDelta_pos_of_right hExp
  have hinv_bcnfR : IsUnit (1 - bcnfMatrix aR).det := by
    rw [det_one_sub_bcnfMatrix aR]; exact isUnit_iff_ne_zero.mpr hΔR_pos.ne'
  have hinvAR : IsUnit (1 - AR).det := by
    have hsim1 : P₀ * (1 - AR) = (1 - bcnfMatrix aR) * P₀ := by
      rw [mul_sub, sub_mul, mul_one, one_mul, hsimR]
    have hdet : (1 - AR).det = (1 - bcnfMatrix aR).det := by
      have h1 := congrArg Matrix.det hsim1
      rw [Matrix.det_mul, Matrix.det_mul] at h1
      exact mul_left_cancel₀ hP₀.ne_zero (by linarith)
    rwa [hdet]
  let bTil : EuclideanSpace ℝ (Fin n) := matVec P₀ bHat
  let γ : EuclideanSpace ℝ (Fin n) := shiftElimVec bTil
  let cShift : ℝ := shiftElimScalar bTil
  have hcShift_pos : 0 < cShift := by
    rw [show cShift = bcnfDelta aR * ∑ i : Fin n, σ i * matVec (1 - AR)⁻¹ bHat i from
      shiftElimScalar_eq_bcnfDelta_mul hn0 hP₀ hsimR (observableTransform_firstRow AL σ hn0)
        hinvAR]
    exact mul_pos hΔR_pos htrans
  rcases exists_localInverse_linearizeManifold hh hh0 hσ_ne (fderiv_eq_sum_gradAtZero h) with
    ⟨φ, h0s, h0t, hφ_eq, _, hφ_symm0, hφ_cd, hφ_strict, hφ_h⟩
  -- Local Lipschitz bound ‖φ.symm z‖ ≤ 2 ‖z‖ on a ball around 0
  have hφ_lip_exists : ∃ rLip > 0,
      Metric.ball (0 : EuclideanSpace ℝ (Fin n)) rLip ⊆ φ.target ∧
      ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) rLip, ‖φ.symm z‖ ≤ 2 * ‖z‖ := by
    have hcont_fd : ContinuousAt (fderiv ℝ φ.symm) 0 :=
      (hφ_cd.continuousOn_fderiv_of_isOpen φ.open_target le_rfl).continuousAt
        (φ.open_target.mem_nhds h0t)
    have hnorm_id : ‖fderiv ℝ φ.symm 0‖ < 2 := by
      rw [hφ_strict.hasFDerivAt.fderiv]
      exact lt_of_le_of_lt ContinuousLinearMap.norm_id_le (by norm_num)
    have hev : ∀ᶠ z in 𝓝 (0 : EuclideanSpace ℝ (Fin n)),
        z ∈ φ.target ∧ ‖fderiv ℝ φ.symm z‖ < 2 :=
      Filter.Eventually.and (φ.open_target.mem_nhds h0t)
        (hcont_fd.norm.eventually (Iio_mem_nhds hnorm_id))
    rcases Metric.mem_nhds_iff.mp hev with ⟨rLip, hrLip_pos, hrLip_sub⟩
    refine ⟨rLip, hrLip_pos, fun z hz ↦ (hrLip_sub hz).1, fun z hz ↦ ?_⟩
    have hdiff_ball : DifferentiableOn ℝ φ.symm (Metric.ball 0 rLip) :=
      (hφ_cd.differentiableOn one_ne_zero).mono (fun w hw ↦ (hrLip_sub hw).1)
    have hmvt :=
      (convex_ball (0 : EuclideanSpace ℝ (Fin n)) rLip).norm_image_sub_le_of_norm_fderiv_le
        (fun w hw ↦ (hdiff_ball w hw).differentiableAt (Metric.isOpen_ball.mem_nhds hw))
        (fun w hw ↦ (hrLip_sub hw).2.le) (Metric.mem_ball_self hrLip_pos) hz
    simpa [hφ_symm0] using hmvt
  rcases hφ_lip_exists with ⟨rLip, hrLip_pos, hrLip_sub, hrLip_bound⟩
  -- Choose ball radius ρ₀ around 0 so linArg stays in ball 0 rLip and gL, gR land in φ.source
  have hρ₀_exists : ∃ ρ₀ > 0,
      ∀ p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n) × ℝ) ρ₀,
        linArgCLM P₀ cShift γ p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) rLip ∧
        gL (φ.symm (linArgCLM P₀ cShift γ p), p.2 / cShift) ∈ φ.source ∧
        gR (φ.symm (linArgCLM P₀ cShift γ p), p.2 / cShift) ∈ φ.source := by
    have hlin0 : linArgCLM P₀ cShift γ 0 = 0 := map_zero _
    have h1 : ∀ᶠ p in 𝓝 (0 : EuclideanSpace ℝ (Fin n) × ℝ),
        linArgCLM P₀ cShift γ p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) rLip :=
      (linArgCLM P₀ cShift γ).continuous.continuousAt.eventually
        (by rw [hlin0]; exact Metric.ball_mem_nhds 0 hrLip_pos)
    have hy_cont : ContinuousAt (fun p ↦ φ.symm (linArgCLM P₀ cShift γ p)) 0 :=
      (φ.symm.continuousAt (by rw [hlin0]; exact h0t)).comp
        (linArgCLM P₀ cShift γ).continuous.continuousAt
    have hpair_cont : ContinuousAt (fun p ↦ (φ.symm (linArgCLM P₀ cShift γ p), p.2 / cShift)) 0 :=
      hy_cont.prodMk (continuous_snd.div_const cShift).continuousAt
    have hpair0 :
        (φ.symm (linArgCLM P₀ cShift γ 0), (0 : EuclideanSpace ℝ (Fin n) × ℝ).2 / cShift) =
          (0, 0) := by simp [hlin0, hφ_symm0]
    have h2 : ∀ᶠ p in 𝓝 (0 : EuclideanSpace ℝ (Fin n) × ℝ),
        gL (φ.symm (linArgCLM P₀ cShift γ p), p.2 / cShift) ∈ φ.source := by
      have hc : ContinuousAt
          (fun p ↦ gL (φ.symm (linArgCLM P₀ cShift γ p), p.2 / cShift)) 0 :=
        (hgL.continuous.continuousAt).comp hpair_cont
      exact hc.eventually (by dsimp only; rw [hpair0, hg0]; exact φ.open_source.mem_nhds h0s)
    have h3 : ∀ᶠ p in 𝓝 (0 : EuclideanSpace ℝ (Fin n) × ℝ),
        gR (φ.symm (linArgCLM P₀ cShift γ p), p.2 / cShift) ∈ φ.source := by
      have hc : ContinuousAt
          (fun p ↦ gR (φ.symm (linArgCLM P₀ cShift γ p), p.2 / cShift)) 0 :=
        (hgR.continuous.continuousAt).comp hpair_cont
      exact hc.eventually (by dsimp only; rw [hpair0, hgR0]; exact φ.open_source.mem_nhds h0s)
    rcases Metric.mem_nhds_iff.mp (h1.and (h2.and h3)) with ⟨ρ₀, hρ₀_pos, hρ₀_sub⟩
    exact ⟨ρ₀, hρ₀_pos, fun p hp ↦ ⟨(hρ₀_sub hp).1, (hρ₀_sub hp).2.1, (hρ₀_sub hp).2.2⟩⟩
  rcases hρ₀_exists with ⟨ρ₀, hρ₀_pos, hρ₀_prop⟩
  -- Coordinate-changed pieces and first-order error terms
  let GMapL : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n) := fun p ↦
    matVecCLM P₀ (linearizeManifold h σ (gL (φ.symm (linArgCLM P₀ cShift γ p), p.2 / cShift))) -
      shiftCLM cShift γ p
  let GMapR : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n) := fun p ↦
    matVecCLM P₀ (linearizeManifold h σ (gR (φ.symm (linArgCLM P₀ cShift γ p), p.2 / cShift))) -
      shiftCLM cShift γ p
  let EL : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n) :=
    fun p ↦ GMapL p - bcnfLinCLM aL p
  let ER : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n) :=
    fun p ↦ GMapR p - bcnfLinCLM aR p
  have hEL_props := error_term_contDiff_and_fderiv_zero φ hn0 hcShift_pos.ne' hP₀ hgL hg0 hh hh0
    (fderiv_eq_sum_gradAtZero h) rfl hsimL hφ_symm0 hφ_cd hφ_strict
    (fun p hp ↦ hrLip_sub (hρ₀_prop p hp).1)
  have hER_props := error_term_contDiff_and_fderiv_zero φ hn0 hcShift_pos.ne' hP₀ hgR hgR0 hh hh0
    (fderiv_eq_sum_gradAtZero h) hbHatR hsimR hφ_symm0 hφ_cd hφ_strict
    (fun p hp ↦ hrLip_sub (hρ₀_prop p hp).1)
  -- Trapping region Ω_trap for the BCNF containing X in its interior
  rcases exists_trappingRegion_perturbedOmega_with_fixedPointX hExp hrA hrC with
    ⟨ν₀, hν₀_pos, hΩ_all⟩
  let νTrap : ℝ := ν₀ / 2
  have hΩ_pair := hΩ_all νTrap (half_pos hν₀_pos) (half_lt_self hν₀_pos)
  let ΩTrap : Set (EuclideanSpace ℝ (Fin n)) := perturbedOmega aL aR α r νTrap
  have hΩ_trap : IsTrappingRegion (bcnfMap aL aR) ΩTrap := hΩ_pair.1
  have hX_int : fixedPointX aR ∈ interior ΩTrap := hΩ_pair.2
  have hΩ_comp : IsCompact ΩTrap := isCompact_perturbedOmega aL aR α r νTrap
  rcases (Metric.isBounded_iff_subset_closedBall 0).mp hΩ_comp.isBounded with ⟨t₀, ht₀⟩
  let t : ℝ := max t₀ 0 + 1
  have ht_pos : 0 < t := by dsimp only [t]; linarith [le_max_right t₀ 0]
  have hΩ_sub_ball : ΩTrap ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) t :=
    ht₀.trans (Metric.closedBall_subset_ball (by dsimp only [t]; linarith [le_max_left t₀ 0]))
  have hX_pos : 0 < firstCoord (fixedPointX aR) := by
    rw [firstCoord_eq_apply _ hn0, fixedPointX_apply]; simpa using hΔR_pos
  have hopen_intR : IsOpen (interior ΩTrap ∩ rightHalfSpace n) := by
    rw [rightHalfSpace_def]
    exact isOpen_interior.inter (isOpen_lt continuous_const (continuous_firstCoord n))
  rcases Metric.isOpen_iff.mp hopen_intR (fixedPointX aR)
      ⟨hX_int, mem_rightHalfSpace_iff.mpr hX_pos⟩ with
    ⟨rX₀, hrX₀_pos, hrX₀_sub⟩
  let rX : ℝ := rX₀ / 2
  have hrX_pos : 0 < rX := half_pos hrX₀_pos
  have hrX_sub : Metric.closedBall (fixedPointX aR) rX ⊆ interior ΩTrap ∩ rightHalfSpace n :=
    (Metric.closedBall_subset_ball (half_lt_self hrX₀_pos)).trans hrX₀_sub
  -- Robustness tolerances for trapping, cone invariance/expansion, and fixed-point persistence
  rcases isTrappingRegion_of_uniform_close (continuous_bcnfMap aL aR) hΩ_trap with
    ⟨εTrap, hεTrap_pos, htrap_close⟩
  rcases exists_conePsi_robust_clm hExp hrA hrB hrC with
    ⟨ηCone, hηCone_pos, cCone, hcCone, hcone_rob⟩
  let Dfix : ℝ := 2 * (‖matVecCLM (1 - bcnfMatrix aR)⁻¹‖ + 1)
  have hDfix_pos : 0 < Dfix := by dsimp only [Dfix]; positivity
  let ε : ℝ := min (min εTrap ηCone) (min Dfix⁻¹ (rX / Dfix))
  have hε_pos : 0 < ε :=
    lt_min (lt_min hεTrap_pos hηCone_pos) (lt_min (by positivity) (by positivity))
  rcases blowup_error_small hρ₀_pos hEL_props.1 hEL_props.2.1 hEL_props.2.2 ht_pos hε_pos with
    ⟨δL, hδL_pos, hEL_small⟩
  rcases blowup_error_small hρ₀_pos hER_props.1 hER_props.2.1 hER_props.2.2 ht_pos hε_pos with
    ⟨δR, hδR_pos, hER_small⟩
  let δμ : ℝ := min δL δR
  let δ : ℝ := δμ / cShift
  have hδ_pos : 0 < δ := div_pos (lt_min hδL_pos hδR_pos) hcShift_pos
  let s : ℝ := 2 * (‖matVecCLM P₀⁻¹‖ + 1) * (cShift * t + ‖γ‖ + 1)
  have hs_pos : 0 < s := by
    have h1 : 0 < ‖matVecCLM P₀⁻¹‖ + 1 := by positivity
    have h2 : 0 < cShift * t + ‖γ‖ + 1 := by positivity
    dsimp only [s]; positivity
  refine ⟨δ, hδ_pos, s, hs_pos, cCone, hcCone, fun ν hν_pos hν_lt ↦ ?_⟩
  intro g
  let μ : ℝ := cShift * ν
  have hμ_pos : 0 < μ := mul_pos hcShift_pos hν_pos
  have hμ_lt_δμ : μ < δμ := by
    have := (lt_div_iff₀ hcShift_pos).mp hν_lt; dsimp only [μ]; linarith
  have hμ_div_c : μ / cShift = ν := by dsimp only [μ]; field_simp [hcShift_pos.ne']
  have hEL_μ := hEL_small μ hμ_pos (lt_of_lt_of_le hμ_lt_δμ (min_le_left δL δR))
  have hER_μ := hER_small μ hμ_pos (lt_of_lt_of_le hμ_lt_δμ (min_le_right δL δR))
  -- Blow-up map q (extended continuously outside closedBall 0 t via radRetract)
  let qL : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun u ↦ bcnfLeft aL u + μ⁻¹ • EL (μ • u, μ)
  let qR : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun u ↦ bcnfRight aR u + μ⁻¹ • ER (μ • u, μ)
  let qExt : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun u ↦ if firstCoord u ≤ 0 then qL (radRetract t u) else qR (radRetract t u)
  have hqL_eq_G : ∀ u : EuclideanSpace ℝ (Fin n), qL u = μ⁻¹ • GMapL (μ • u, μ) := fun u ↦ by
    dsimp only [qL, EL]
    rw [bcnfLeft_def, bcnfLinCLM_apply]
    dsimp only
    rw [matVec_smul, ← smul_add, smul_sub, smul_smul, inv_mul_cancel₀ hμ_pos.ne', one_smul]
    abel
  have hqR_eq_G : ∀ u : EuclideanSpace ℝ (Fin n), qR u = μ⁻¹ • GMapR (μ • u, μ) := fun u ↦ by
    dsimp only [qR, ER]
    rw [bcnfRight_def, bcnfLinCLM_apply]
    dsimp only
    rw [matVec_smul, ← smul_add, smul_sub, smul_smul, inv_mul_cancel₀ hμ_pos.ne', one_smul]
    abel
  -- Affine conjugacy Homeomorph and OpenPartialHomeomorph ψ
  let affineH : Homeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) :=
    { toFun := fun u ↦ matVec P₀⁻¹ (μ • u + (μ / cShift) • γ)
      invFun := fun z ↦ μ⁻¹ • (matVec P₀ z - (μ / cShift) • γ)
      left_inv := fun u ↦ by
        dsimp only
        rw [← matVec_mul, Matrix.mul_nonsing_inv P₀ hP₀, matVec_one, add_sub_cancel_right,
          smul_smul, inv_mul_cancel₀ hμ_pos.ne', one_smul]
      right_inv := fun z ↦ by
        dsimp only
        rw [smul_smul, mul_inv_cancel₀ hμ_pos.ne', one_smul, sub_add_cancel, ← matVec_mul,
          Matrix.nonsing_inv_mul P₀ hP₀, matVec_one]
      continuous_toFun :=
        (continuous_matVec P₀⁻¹).comp ((continuous_id.const_smul μ).add continuous_const)
      continuous_invFun :=
        ((continuous_matVec P₀).sub continuous_const).const_smul μ⁻¹ }
  let ψ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) :=
    affineH.toOpenPartialHomeomorph.trans φ.symm
  have haffine_eq : ∀ u, affineH u = linArgCLM P₀ cShift γ (μ • u, μ) := fun u ↦ by
    simp [affineH, linArgCLM_apply]
  have hψ_apply : ∀ u, ψ u = φ.symm (linArgCLM P₀ cShift γ (μ • u, μ)) := fun u ↦ by
    rw [OpenPartialHomeomorph.trans_apply, Homeomorph.toOpenPartialHomeomorph_apply, haffine_eq]
  have hball_src : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) t ⊆ ψ.source := fun u hu ↦ by
    rw [OpenPartialHomeomorph.trans_source]
    refine ⟨Set.mem_univ u, ?_⟩
    rw [Set.mem_preimage, Homeomorph.toOpenPartialHomeomorph_apply, haffine_eq]
    exact hrLip_sub (hρ₀_prop (μ • u, μ) (hEL_μ.1 u hu)).1
  have hψ_h : ∀ u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) t,
      h (ψ u) = μ * firstCoord u := fun u hu ↦ by
    rw [hψ_apply u, hφ_h _ (hrLip_sub (hρ₀_prop (μ • u, μ) (hEL_μ.1 u hu)).1),
      ← firstCoord_matVec_observableTransform AL σ hn0, linArgCLM_apply, ← matVec_mul,
      Matrix.mul_nonsing_inv P₀ hP₀, matVec_one, firstCoord_add, firstCoord_smul,
      firstCoord_smul, firstCoord_shiftElimVec, mul_zero, add_zero]
  -- Global continuity of qExt
  have hqExt_cont : Continuous qExt := by
    have harg_cont : Continuous fun u : EuclideanSpace ℝ (Fin n) ↦ (μ • radRetract t u, μ) :=
      ((continuous_radRetract ht_pos).const_smul μ).prodMk continuous_const
    have hqL_cont : Continuous fun u ↦ qL (radRetract t u) :=
      ((continuous_bcnfLeft aL).comp (continuous_radRetract ht_pos)).add
        ((hEL_props.1.continuousOn.comp_continuous harg_cont fun u ↦
          hEL_μ.1 (radRetract t u) (radRetract_mem_closedBall ht_pos u)).const_smul μ⁻¹)
    have hqR_cont : Continuous fun u ↦ qR (radRetract t u) :=
      ((continuous_bcnfRight aR).comp (continuous_radRetract ht_pos)).add
        ((hER_props.1.continuousOn.comp_continuous harg_cont fun u ↦
          hER_μ.1 (radRetract t u) (radRetract_mem_closedBall ht_pos u)).const_smul μ⁻¹)
    refine Continuous.if_le hqL_cont hqR_cont (continuous_firstCoord n) continuous_const
      fun u hu ↦ ?_
    let v := radRetract t u
    have hv_ball : v ∈ Metric.closedBall 0 t := radRetract_mem_closedBall ht_pos u
    have hhv0 : h (ψ v) = 0 := by
      rw [hψ_h v hv_ball, (firstCoord_radRetract_eq_zero_iff ht_pos u).mpr hu, mul_zero]
    rw [hqL_eq_G v, hqR_eq_G v]
    dsimp only [GMapL, GMapR]
    rw [← hψ_apply v, heq (ψ v) (μ / cShift) hhv0]
  -- Conjugacy g (ψ u) = ψ (qExt u) on closedBall 0 t
  have hconj_ball : ∀ u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) t,
      g (ψ u) = ψ (qExt u) := by
    intro u hu
    have hret : radRetract t u = u := radRetract_eq_self ht_pos hu
    have hhu : h (ψ u) = μ * firstCoord u := hψ_h u hu
    have hle_iff : h (ψ u) ≤ 0 ↔ firstCoord u ≤ 0 := by
      rw [hhu]
      exact ⟨fun h ↦ nonpos_of_mul_nonpos_right h hμ_pos,
        fun h ↦ mul_nonpos_of_nonneg_of_nonpos hμ_pos.le h⟩
    have hprop := hρ₀_prop (μ • u, μ) (hEL_μ.1 u hu)
    have hψ_G : ∀ (gZ : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n)),
        gZ (ψ u, ν) ∈ φ.source →
        ψ (μ⁻¹ • (matVecCLM P₀ (linearizeManifold h σ (gZ (φ.symm (linArgCLM P₀ cShift γ
          (μ • u, μ)), μ / cShift))) - shiftCLM cShift γ (μ • u, μ))) = gZ (ψ u, ν) := by
      intro gZ hsrc
      rw [hψ_apply, linArgCLM_apply]
      dsimp only
      rw [smul_smul, mul_inv_cancel₀ hμ_pos.ne', one_smul, shiftCLM_apply, sub_add_cancel,
        matVecCLM_apply, ← matVec_mul, Matrix.nonsing_inv_mul P₀ hP₀, matVec_one, hμ_div_c,
        ← hψ_apply u, ← hφ_eq _ hsrc]
      exact φ.left_inv hsrc
    dsimp only [g]
    by_cases hfc : firstCoord u ≤ 0
    · rw [piecewiseBcbMap_of_le gL gR h ν (hle_iff.mpr hfc)]
      have hsrc : gL (ψ u, ν) ∈ φ.source := by rw [hψ_apply u, ← hμ_div_c]; exact hprop.2.1
      simpa [qExt, hfc, hret, hqL_eq_G u, GMapL] using (hψ_G gL hsrc).symm
    · have hpos : 0 < h (ψ u) := lt_of_not_ge (fun hle ↦ hfc (hle_iff.mp hle))
      rw [piecewiseBcbMap_of_pos gL gR h ν hpos]
      have hsrc : gR (ψ u, ν) ∈ φ.source := by rw [hψ_apply u, ← hμ_div_c]; exact hprop.2.2
      simpa [qExt, hfc, hret, hqR_eq_G u, GMapR] using (hψ_G gR hsrc).symm
  -- Trapping region persistence on ΩTrap
  have hqExt_trap : IsTrappingRegion qExt ΩTrap := by
    refine htrap_close qExt fun u hu ↦ ?_
    have hu_cb : u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) t :=
      Metric.ball_subset_closedBall (hΩ_sub_ball hu)
    have hret : radRetract t u = u := radRetract_eq_self ht_pos hu_cb
    by_cases hfc : firstCoord u ≤ 0
    · rw [show qExt u - bcnfMap aL aR u = μ⁻¹ • EL (μ • u, μ) by
        simp [qExt, qL, bcnfMap_def, hfc, hret]]
      exact (hEL_μ.2.1 u hu_cb).trans_le ((min_le_left _ _).trans (min_le_left _ _))
    · rw [show qExt u - bcnfMap aL aR u = μ⁻¹ • ER (μ • u, μ) by
        simp [qExt, qR, bcnfMap_def, hfc, hret]]
      exact (hER_μ.2.1 u hu_cb).trans_le ((min_le_left _ _).trans (min_le_left _ _))
  -- Transfer trapping region and attractor via ψ
  have hΩ_sub_src : ΩTrap ⊆ ψ.source :=
    hΩ_sub_ball.trans (Metric.ball_subset_closedBall.trans hball_src)
  have hconj_Ω : ∀ u ∈ ΩTrap, g (ψ u) = ψ (qExt u) :=
    fun u hu ↦ hconj_ball u (Metric.ball_subset_closedBall (hΩ_sub_ball hu))
  rcases isTrappingRegion_conj_openPartialHomeomorph ψ hqExt_trap hΩ_sub_src hconj_Ω with
    ⟨hS_trap, hΛ_eq⟩
  -- Continuity of g and linear-scaling ball bound S ⊆ closedBall 0 (ν * s)
  have hg_cont : Continuous g :=
    continuous_piecewiseBcbMap
      (hgL.continuous.comp (continuous_id.prodMk continuous_const))
      (hgR.continuous.comp (continuous_id.prodMk continuous_const))
      hh.continuous (fun y hy ↦ heq y ν hy)
  have hS_ball : ψ '' ΩTrap ⊆ Metric.closedBall 0 (ν * s) := by
    rintro y ⟨u, hu, rfl⟩
    have hu_cb : u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) t :=
      Metric.ball_subset_closedBall (hΩ_sub_ball hu)
    have hu_norm : ‖u‖ ≤ t := by simpa [Metric.mem_closedBall, dist_zero_right] using hu_cb
    rw [Metric.mem_closedBall, dist_zero_right, hψ_apply u]
    have hlip := hrLip_bound _ (hρ₀_prop (μ • u, μ) (hEL_μ.1 u hu_cb)).1
    have harg_rew : linArgCLM P₀ cShift γ (μ • u, μ) = ν • matVecCLM P₀⁻¹ (cShift • u + γ) := by
      rw [linArgCLM_apply]; dsimp only
      have hμu : μ • u = (ν * cShift) • u := by congr 1; dsimp only [μ]; ring
      rw [hμ_div_c, matVecCLM_apply, ← matVec_smul, smul_add, smul_smul, hμu]
    have hinner : ‖cShift • u + γ‖ ≤ cShift * t + ‖γ‖ + 1 := by
      calc ‖cShift • u + γ‖ ≤ ‖cShift • u‖ + ‖γ‖ := norm_add_le _ _
        _ = cShift * ‖u‖ + ‖γ‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hcShift_pos]
        _ ≤ cShift * t + ‖γ‖ + 1 := by nlinarith
    have hmat_bound : ‖matVecCLM P₀⁻¹ (cShift • u + γ)‖ ≤
        (‖matVecCLM P₀⁻¹‖ + 1) * (cShift * t + ‖γ‖ + 1) :=
      ((matVecCLM P₀⁻¹).le_opNorm _).trans
        (mul_le_mul (by linarith) hinner (norm_nonneg _) (by positivity))
    calc ‖φ.symm (linArgCLM P₀ cShift γ (μ • u, μ))‖
        ≤ 2 * ‖linArgCLM P₀ cShift γ (μ • u, μ)‖ := hlip
      _ = 2 * (ν * ‖matVecCLM P₀⁻¹ (cShift • u + γ)‖) := by
          rw [harg_rew, norm_smul, Real.norm_eq_abs, abs_of_pos hν_pos]
      _ ≤ 2 * (ν * ((‖matVecCLM P₀⁻¹‖ + 1) * (cShift * t + ‖γ‖ + 1))) := by nlinarith
      _ = ν * s := by dsimp only [s]; ring
  -- Local Fréchet derivatives of qExt on ball 0 t off Σ
  have hqExt_fderiv_neg : ∀ u ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) t,
      firstCoord u < 0 →
      HasFDerivAt qExt
        (matVecCLM (bcnfMatrix aL) +
          (fderiv ℝ EL (μ • u, μ)).comp
            (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) ℝ)) u := by
    intro u hu hfc
    have hopen : IsOpen (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) t ∩ leftHalfSpace n) := by
      rw [leftHalfSpace_def]
      exact Metric.isOpen_ball.inter (isOpen_lt (continuous_firstCoord n) continuous_const)
    have hev : qExt =ᶠ[𝓝 u] qL := by
      filter_upwards [hopen.mem_nhds ⟨hu, mem_leftHalfSpace_iff.mpr hfc⟩] with z hz
      have hzle : firstCoord z ≤ 0 := (mem_leftHalfSpace_iff.mp hz.2).le
      simp [qExt, hzle, radRetract_eq_self ht_pos (Metric.ball_subset_closedBall hz.1)]
    exact ((hasFDerivAt_bcnfLeft aL u).add
      (hEL_μ.2.2 u (Metric.ball_subset_closedBall hu)).1).congr_of_eventuallyEq hev
  have hqExt_fderiv_pos : ∀ u ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) t,
      0 < firstCoord u →
      HasFDerivAt qExt
        (matVecCLM (bcnfMatrix aR) +
          (fderiv ℝ ER (μ • u, μ)).comp
            (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) ℝ)) u := by
    intro u hu hfc
    have hopen : IsOpen (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) t ∩ rightHalfSpace n) := by
      rw [rightHalfSpace_def]
      exact Metric.isOpen_ball.inter (isOpen_lt continuous_const (continuous_firstCoord n))
    have hev : qExt =ᶠ[𝓝 u] qR := by
      filter_upwards [hopen.mem_nhds ⟨hu, mem_rightHalfSpace_iff.mpr hfc⟩] with z hz
      have hnot : ¬ firstCoord z ≤ 0 := not_le.mpr (mem_rightHalfSpace_iff.mp hz.2)
      simp [qExt, hnot, radRetract_eq_self ht_pos (Metric.ball_subset_closedBall hz.1)]
    exact ((hasFDerivAt_bcnfRight aR u).add
      (hER_μ.2.2 u (Metric.ball_subset_closedBall hu)).1).congr_of_eventuallyEq hev
  -- Fixed-point persistence near X giving a switching-manifold-avoiding orbit in Λ
  have hfix_exists : ∃ Xμ ∈ Metric.closedBall (fixedPointX aR) rX, qExt Xμ = Xμ := by
    have hX_fix : matVec (bcnfMatrix aR) (fixedPointX aR) + bcnfVec n = fixedPointX aR := by
      rw [← bcnfRight_def]; exact bcnfRight_fixedPointX hn0 hΔR_pos.ne'
    refine exists_fixedPoint_near_of_c1_small hinv_bcnfR hX_fix hrX_pos ?_ ?_ ?_
    · intro u hu
      have hmem := hrX_sub hu
      exact (hqExt_fderiv_pos u (hΩ_sub_ball (interior_subset hmem.1))
        (mem_rightHalfSpace_iff.mp hmem.2)).differentiableAt
    · intro u hu
      have hmem := hrX_sub hu
      have hu_b := hΩ_sub_ball (interior_subset hmem.1)
      rw [(hqExt_fderiv_pos u hu_b (mem_rightHalfSpace_iff.mp hmem.2)).fderiv,
        add_sub_cancel_left]
      exact (hER_μ.2.2 u (Metric.ball_subset_closedBall hu_b)).2.le.trans
        ((min_le_right _ _).trans (min_le_left _ _))
    · have hX_cb : fixedPointX aR ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) t :=
        Metric.ball_subset_closedBall (hΩ_sub_ball (interior_subset hX_int))
      have hnot : ¬ firstCoord (fixedPointX aR) ≤ 0 := not_le.mpr hX_pos
      rw [show qExt (fixedPointX aR) - (matVec (bcnfMatrix aR) (fixedPointX aR) + bcnfVec n) =
          μ⁻¹ • ER (μ • fixedPointX aR, μ) by
        simp [qExt, qR, bcnfRight_def, hnot, radRetract_eq_self ht_pos hX_cb]]
      exact (hER_μ.2.1 (fixedPointX aR) hX_cb).le.trans
        ((min_le_right _ _).trans (min_le_right _ _))
  -- C¹ smoothness of ψ and ψ.symm on ball 0 t and its image, giving two-sided Dψ bounds on ΩTrap
  have hψ_cd : ContDiffOn ℝ 1 ψ (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) t) := by
    have haff_cd :
        ContDiff ℝ 1 (affineH : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) := by
      have heq_aff : (affineH : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =
          fun u ↦ matVecCLM P₀⁻¹ (μ • u + (μ / cShift) • γ) := by
        ext u; simp [affineH, matVecCLM_apply]
      rw [heq_aff]
      exact (matVecCLM P₀⁻¹).contDiff.comp ((contDiff_id.const_smul μ).add contDiff_const)
    have heq_ψ : (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =
        φ.symm ∘ affineH := by
      ext u; rw [OpenPartialHomeomorph.trans_apply, Homeomorph.toOpenPartialHomeomorph_apply]; rfl
    rw [heq_ψ]
    exact hφ_cd.comp haff_cd.contDiffOn fun u hu ↦ by
      have hmem := hball_src (Metric.ball_subset_closedBall hu)
      rw [OpenPartialHomeomorph.trans_source] at hmem
      exact hmem.2
  have hψ_inv_cd : ContDiffOn ℝ 1 ψ.symm (ψ '' Metric.ball (0 : EuclideanSpace ℝ (Fin n)) t) := by
    have hinv_cd : ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin n) ↦
        affineH.symm (linearizeManifold h σ y)) := by
      have heq_inv : (fun y : EuclideanSpace ℝ (Fin n) ↦ affineH.symm (linearizeManifold h σ y)) =
          fun y ↦ μ⁻¹ • (matVecCLM P₀ (linearizeManifold h σ y) - (μ / cShift) • γ) := by
        ext y; simp [affineH, matVecCLM_apply]
      rw [heq_inv]
      exact (((matVecCLM P₀).contDiff.comp (contDiff_linearizeManifold σ hh)).sub
        contDiff_const).const_smul μ⁻¹
    refine hinv_cd.contDiffOn.congr fun y hy ↦ ?_
    rcases hy with ⟨u, hu, rfl⟩
    rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.trans_apply]
    have hmem := hball_src (Metric.ball_subset_closedBall hu)
    rw [OpenPartialHomeomorph.trans_source] at hmem
    have hsrc : ψ u ∈ φ.source := by
      rw [OpenPartialHomeomorph.trans_apply]
      exact φ.map_target hmem.2
    rw [φ.symm_symm, hφ_eq _ hsrc]
    rfl
  rcases exists_fderiv_bounds_of_contDiffOn_openPartialHomeomorph ψ Metric.isOpen_ball
      hΩ_sub_ball (Metric.ball_subset_closedBall.trans hball_src) hΩ_comp hψ_cd hψ_inv_cd with
    ⟨mLow, hmLow_pos, MHigh, hMHigh_pos, hDψ_low, hDψ_high⟩
  -- Assemble all conclusions for S = ψ '' ΩTrap
  refine ⟨ψ '' ΩTrap, hS_trap, hS_ball, trappingAttractor_nonempty hg_cont hS_trap,
    isCompact_trappingAttractor hg_cont hS_trap, image_trappingAttractor hg_cont hS_trap,
    ?_, ?_, ?_⟩
  · intro y hy
    exact Metric.closedBall_subset_closedBall (mul_le_mul_of_nonneg_right hν_lt.le hs_pos.le)
      (hS_ball (interior_subset (trappingAttractor_subset_interior hS_trap hy)))
  · rcases hfix_exists with ⟨Xμ, hXμ_ball, hXμ_fix⟩
    have hXμ_Ω : Xμ ∈ ΩTrap := interior_subset (hrX_sub hXμ_ball).1
    have hXμ_attr : Xμ ∈ trappingAttractor qExt ΩTrap := by
      rw [trappingAttractor_def, Set.mem_iInter]
      exact fun k ↦ ⟨Xμ, hXμ_Ω, Function.IsFixedPt.iterate hXμ_fix k⟩
    have hy_fix : g (ψ Xμ) = ψ Xμ := by rw [hconj_Ω Xμ hXμ_Ω, hXμ_fix]
    refine ⟨ψ Xμ, by rw [hΛ_eq]; exact Set.mem_image_of_mem ψ hXμ_attr, fun j ↦ ?_⟩
    rw [Function.IsFixedPt.iterate hy_fix j,
      hψ_h Xμ (Metric.ball_subset_closedBall (hΩ_sub_ball hXμ_Ω))]
    exact (mul_pos hμ_pos (mem_rightHalfSpace_iff.mp (hrX_sub hXμ_ball).2)).ne'
  · intro y hyΛ horbit
    rw [hΛ_eq] at hyΛ
    rcases hyΛ with ⟨u, hu_attr, rfl⟩
    have hu_Ω : u ∈ ΩTrap :=
      interior_subset (trappingAttractor_subset_interior hqExt_trap hu_attr)
    have hΩ_inv : qExt '' ΩTrap ⊆ ΩTrap :=
      ((isTrappingRegion_def ..).mp hqExt_trap).2.2.trans interior_subset
    have hu_orb_Ω : ∀ j : ℕ, qExt^[j] u ∈ ΩTrap := fun j ↦ by
      induction j with
      | zero => exact hu_Ω
      | succ j ih =>
          rw [Function.iterate_succ_apply']; exact hΩ_inv (Set.mem_image_of_mem qExt ih)
    have horb_conj : ∀ j : ℕ, g^[j] (ψ u) = ψ (qExt^[j] u) := fun j ↦ by
      induction j with
      | zero => rfl
      | succ j ih =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
            hconj_Ω (qExt^[j] u) (hu_orb_Ω j)]
    have hu_avoid : ∀ j : ℕ, firstCoord (qExt^[j] u) ≠ 0 := fun j hj0 ↦
      horbit j (by
        rw [horb_conj j, hψ_h _ (Metric.ball_subset_closedBall (hΩ_sub_ball (hu_orb_Ω j))),
          hj0, mul_zero])
    let Mcone : ℝ :=
      max 1 (max ‖matVecCLM (bcnfMatrix aL)‖ ‖matVecCLM (bcnfMatrix aR)‖ + ηCone)
    have hv_slice : bcnfVec n ∈ coneSlicePsi1 n α β r := by
      rw [mem_coneSlicePsi1_iff]
      refine ⟨firstCoord_bcnfVec hn0, fun i hi ↦ ?_⟩
      have hi0 : i.val ≠ 0 := by omega
      simp only [bcnfVec_apply, hi0, ↓reduceIte, abs_zero, boundN_def]
      have hmin : 0 ≤ min α β - 1 := sub_nonneg.mpr (le_min hα.le hβ.le)
      positivity
    have h0_cone : (0 : EuclideanSpace ℝ (Fin n)) ∈ conePsi n α β r :=
      mem_conePsi_iff.mpr ⟨0, bcnfVec n, hv_slice, by simp⟩
    have hv_cone : bcnfVec n ∈ conePsi n α β r :=
      mem_conePsi_iff.mpr ⟨1, bcnfVec n, hv_slice, (one_smul ℝ _).symm⟩
    have hv_ne : bcnfVec n ≠ 0 := fun h0 ↦ by
      have := congrArg firstCoord h0; rw [firstCoord_bcnfVec hn0, firstCoord_zero] at this
      norm_num at this
    have hD_cone : ∀ j : ℕ, ∃ L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n),
        HasFDerivAt qExt L (qExt^[j] u) ∧ ‖L‖ ≤ Mcone ∧
        (∀ v ∈ conePsi n α β r, L v ∈ conePsi n α β r ∧ cCone * ‖v‖ ≤ ‖L v‖) := by
      intro j
      let uj := qExt^[j] u
      have huj_b : uj ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) t := hΩ_sub_ball (hu_orb_Ω j)
      have huj_cb := Metric.ball_subset_closedBall huj_b
      have hstep : ∀ {L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)},
          HasFDerivAt qExt L uj → ‖L‖ ≤ Mcone →
          (‖L - matVecCLM (bcnfMatrix aL)‖ < ηCone ∨ ‖L - matVecCLM (bcnfMatrix aR)‖ < ηCone) →
          ∃ L' : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n),
            HasFDerivAt qExt L' uj ∧ ‖L'‖ ≤ Mcone ∧
            (∀ v ∈ conePsi n α β r, L' v ∈ conePsi n α β r ∧ cCone * ‖v‖ ≤ ‖L' v‖) := by
        intro L hfd hnorm hcl
        have hrob := hcone_rob L hcl
        refine ⟨L, hfd, hnorm, fun v hv ↦ ⟨?_, hrob.2 v hv⟩⟩
        rcases hrob.1 v hv with hint | hzero
        · exact interior_subset hint
        · rw [Set.mem_singleton_iff.mp hzero]; exact h0_cone
      rcases lt_or_gt_of_ne (hu_avoid j) with hneg | hpos
      · let DL := (fderiv ℝ EL (μ • uj, μ)).comp
          (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) ℝ)
        have hDL_lt : ‖DL‖ < ηCone :=
          (hEL_μ.2.2 uj huj_cb).2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
        have hnorm_sum : ‖matVecCLM (bcnfMatrix aL) + DL‖ ≤ Mcone :=
          ((norm_add_le _ _).trans
            (add_le_add (le_max_left _ _) hDL_lt.le)).trans (le_max_right _ _)
        exact hstep (hqExt_fderiv_neg uj huj_b hneg) hnorm_sum (Or.inl (by simpa using hDL_lt))
      · let DR := (fderiv ℝ ER (μ • uj, μ)).comp
          (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) ℝ)
        have hDR_lt : ‖DR‖ < ηCone :=
          (hER_μ.2.2 uj huj_cb).2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
        have hnorm_sum : ‖matVecCLM (bcnfMatrix aR) + DR‖ ≤ Mcone :=
          ((norm_add_le _ _).trans
            (add_le_add (le_max_right _ _) hDR_lt.le)).trans (le_max_right _ _)
        exact hstep (hqExt_fderiv_pos uj huj_b hpos) hnorm_sum (Or.inr (by simpa using hDR_lt))
    have hMcone_ge1 : (1 : ℝ) ≤ Mcone := le_max_left _ _
    rcases fderiv_iterate_cone_bounds_of_orbit (zero_le_one.trans hcCone.le)
        (zero_le_one.trans hMcone_ge1) hD_cone with
      ⟨hq_diff, hq_bounds⟩
    have hψU_open : IsOpen (ψ '' Metric.ball (0 : EuclideanSpace ℝ (Fin n)) t) :=
      (ψ.isOpen_image_iff_of_subset_source (Metric.ball_subset_closedBall.trans hball_src)).mpr
        Metric.isOpen_ball
    exact ⟨fderiv ℝ ψ u (bcnfVec n), positive_lyapunov_conj ψ Metric.isOpen_ball hΩ_sub_ball
      (Metric.ball_subset_closedBall.trans hball_src) hqExt_cont hΩ_inv
      (fun z hz ↦ hconj_ball z (Metric.ball_subset_closedBall hz))
      (fun z hz ↦ (hψ_cd.differentiableOn one_ne_zero z hz).differentiableAt
        (Metric.isOpen_ball.mem_nhds hz))
      (fun z hz ↦ (hψ_inv_cd.differentiableOn one_ne_zero z hz).differentiableAt
        (hψU_open.mem_nhds hz))
      hmLow_pos hMHigh_pos hDψ_low hDψ_high hu_Ω hv_ne hcCone (le_max_left _ _)
      hq_diff (fun k _ ↦ (hq_bounds (bcnfVec n) hv_cone k).2.1)
      (fun k _ ↦ (hq_bounds (bcnfVec n) hv_cone k).2.2)⟩

/-! ### Concrete 3D Nonlinear Border-Collision Witness (`\label{eq:exampleMap}`) -/

/-- Linear switching function `h(y) = y₁ + y₂ + y₃` of the 3D example
(`\label{eq:exampleMap}`). -/
def exampleBcbH (y : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  y 0 + y 1 + y 2

lemma exampleBcbH_def (y : EuclideanSpace ℝ (Fin 3)) :
    exampleBcbH y = y 0 + y 1 + y 2 := by rfl

/-- Left `C¹` piece of the concrete 3D nonlinear border-collision map
(`\label{eq:exampleMap}`). -/
noncomputable def exampleBcbL (p : EuclideanSpace ℝ (Fin 3) × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2
    ![(3 / 100 : ℝ) * p.1 2, (3 / 100 : ℝ) * p.1 0 - (p.1 1) ^ 2 + p.2,
      (6 / 5 : ℝ) * (p.1 0 + p.1 1 + p.1 2)]

lemma exampleBcbL_def (p : EuclideanSpace ℝ (Fin 3) × ℝ) :
    exampleBcbL p = WithLp.toLp 2
      ![(3 / 100 : ℝ) * p.1 2, (3 / 100 : ℝ) * p.1 0 - (p.1 1) ^ 2 + p.2,
        (6 / 5 : ℝ) * (p.1 0 + p.1 1 + p.1 2)] := by rfl

/-- Right `C¹` piece of the concrete 3D nonlinear border-collision map
(`\label{eq:exampleMap}`). -/
noncomputable def exampleBcbR (p : EuclideanSpace ℝ (Fin 3) × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2
    ![(3 / 100 : ℝ) * p.1 2, (3 / 100 : ℝ) * p.1 0 - (p.1 1) ^ 2 + p.2,
      -(6 / 5 : ℝ) * (p.1 0 + p.1 1 + p.1 2)]

lemma exampleBcbR_def (p : EuclideanSpace ℝ (Fin 3) × ℝ) :
    exampleBcbR p = WithLp.toLp 2
      ![(3 / 100 : ℝ) * p.1 2, (3 / 100 : ℝ) * p.1 0 - (p.1 1) ^ 2 + p.2,
        -(6 / 5 : ℝ) * (p.1 0 + p.1 1 + p.1 2)] := by rfl

private def coordCLM {n : ℕ} (i : Fin n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  { toFun := fun y ↦ y i
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl
    cont := PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i }

private lemma coordCLM_apply {n : ℕ} (i : Fin n) (y : EuclideanSpace ℝ (Fin n)) :
    coordCLM i y = y i := rfl

private noncomputable def exampleMat (κ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 0, (3 / 100 : ℝ); (3 / 100 : ℝ), 0, 0; κ, κ, κ]

private noncomputable def examplePiece (κ : ℝ) (p : EuclideanSpace ℝ (Fin 3) × ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2
    ![(3 / 100 : ℝ) * p.1 2, (3 / 100 : ℝ) * p.1 0 - (p.1 1) ^ 2 + p.2,
      κ * (p.1 0 + p.1 1 + p.1 2)]

private lemma contDiff_exampleBcbH : ContDiff ℝ 1 exampleBcbH :=
  (((coordCLM (0 : Fin 3)).contDiff).add (coordCLM (1 : Fin 3)).contDiff).add
    (coordCLM (2 : Fin 3)).contDiff

private lemma contDiff_examplePiece (κ : ℝ) : ContDiff ℝ 1 (examplePiece κ) := by
  have hc : ∀ i : Fin 3, ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ p.1 i) := fun i ↦
    (coordCLM i).contDiff.comp contDiff_fst
  have heq : examplePiece κ = fun p ↦
      ((3 / 100 : ℝ) * p.1 2) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
      ((3 / 100 : ℝ) * p.1 0 - (p.1 1) ^ 2 + p.2) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
      (κ * (p.1 0 + p.1 1 + p.1 2)) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
    ext p i; fin_cases i <;> simp [examplePiece]
  rw [heq]
  exact (((contDiff_const.mul (hc 2)).smul contDiff_const).add
    ((((contDiff_const.mul (hc 0)).sub ((hc 1).pow 2)).add contDiff_snd).smul contDiff_const)).add
    ((contDiff_const.mul (((hc 0).add (hc 1)).add (hc 2))).smul contDiff_const)

private lemma gradAtZero_exampleBcbH :
    gradAtZero exampleBcbH = WithLp.toLp 2 ![(1 : ℝ), 1, 1] := by
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := coordCLM 0 + coordCLM 1 + coordCLM 2
  have hlin : exampleBcbH = L := by ext y; rfl
  have hfd : fderiv ℝ exampleBcbH 0 = L := by rw [hlin]; exact L.hasFDerivAt.fderiv
  ext i
  rw [gradAtZero_apply, hfd]
  fin_cases i <;> simp [L, coordCLM_apply]

private lemma spatialJacobianAtZero_examplePiece (κ : ℝ) :
    spatialJacobianAtZero (examplePiece κ) = exampleMat κ := by
  have hsub : (fun y : EuclideanSpace ℝ (Fin 3) ↦ examplePiece κ (y, 0)) =
      fun y ↦ matVecCLM (exampleMat κ) y -
        (y 1 * y 1) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) := by
    ext y i
    fin_cases i <;> simp [examplePiece, exampleMat, matVec_apply, Fin.sum_univ_three] <;> ring
  have hsq0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 1 * y 1)
      (0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) 0 := by
    have h1 := ((coordCLM (1 : Fin 3)).hasFDerivAt (x := 0)).fun_mul
      ((coordCLM (1 : Fin 3)).hasFDerivAt (x := 0))
    have h0 : coordCLM (1 : Fin 3) 0 = 0 := rfl
    rw [h0, zero_smul, add_zero] at h1
    exact h1
  have hfd : fderiv ℝ (fun y ↦ examplePiece κ (y, 0)) 0 = matVecCLM (exampleMat κ) := by
    rw [hsub]
    have h1 := (matVecCLM (exampleMat κ)).hasFDerivAt.fun_sub
      (hsq0.smul_const (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)))
    simp only [ContinuousLinearMap.zero_smulRight, sub_zero] at h1
    exact h1.fderiv
  ext i j
  rw [spatialJacobianAtZero_apply, hfd, matVecCLM_apply, matVec_apply]
  fin_cases i <;> fin_cases j <;> simp [PiLp.single_apply]

private lemma paramDerivAtZero_exampleBcbL :
    paramDerivAtZero exampleBcbL = WithLp.toLp 2 ![(0 : ℝ), 1, 0] := by
  let e1 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![(0 : ℝ), 1, 0]
  have hfun : (fun ν : ℝ ↦ exampleBcbL (0, ν)) = fun ν ↦ ν • e1 := by
    ext ν i; fin_cases i <;> simp [exampleBcbL, e1]
  rw [paramDerivAtZero_def, hfun]
  have hfd : HasFDerivAt (fun ν : ℝ ↦ ν • e1) ((ContinuousLinearMap.id ℝ ℝ).smulRight e1) 0 :=
    (hasFDerivAt_id (0 : ℝ)).smul_const e1
  rw [hfd.fderiv]; simp [e1]

/-- Cubic factorization helper: if a monic cubic `X^3 + c₂ X^2 + c₁ X + c₀` has real root `μ` and
the quotient quadratic has negative discriminant and constant term at most `r^2`, then its
complexification splits as `(X - μ) (X - λ₁) (X - λ₂)` with `‖λᵢ‖ ≤ r`. -/
private lemma cubic_factor_with_complex_roots {A : Matrix (Fin 3) (Fin 3) ℝ}
    {c₂ c₁ c₀ μ r : ℝ} (hr0 : 0 ≤ r)
    (hchar : A.charpoly = X ^ 3 + C c₂ * X ^ 2 + C c₁ * X + C c₀)
    (hroot : μ ^ 3 + c₂ * μ ^ 2 + c₁ * μ + c₀ = 0)
    (hdisc : (c₂ + μ) ^ 2 < 4 * (c₁ + μ * (c₂ + μ)))
    (hbound : c₁ + μ * (c₂ + μ) ≤ r ^ 2) :
    ∃ lam : Fin 2 → ℂ, IsSingleUnstableEigenvalue A μ r lam := by
  let b : ℝ := c₂ + μ
  let q : ℝ := c₁ + μ * b
  have hΔ : 0 < q - b ^ 2 / 4 := by dsimp only [b, q]; linarith
  let y : ℝ := Real.sqrt (q - b ^ 2 / 4)
  have hy_sq : y ^ 2 = q - b ^ 2 / 4 := Real.sq_sqrt hΔ.le
  let z1 : ℂ := ⟨-b / 2, y⟩
  let z2 : ℂ := ⟨-b / 2, -y⟩
  refine ⟨![z1, z2], (isSingleUnstableEigenvalue_def ..).mpr ⟨?_, ?_⟩⟩
  · rw [Matrix.charpoly_map, hchar]
    have hsplit_R :
        X ^ 3 + C c₂ * X ^ 2 + C c₁ * X + C c₀ = (X - C μ) * (X ^ 2 + C b * X + C q) := by
      have h1 : (X - C μ) * (X ^ 2 + C b * X + C q) =
          X ^ 3 + C (b - μ) * X ^ 2 + C (q - μ * b) * X + C (-(μ * q)) := by
        simp only [map_sub, map_mul, map_neg]; ring
      rw [h1, show b - μ = c₂ by dsimp only [b]; ring,
        show q - μ * b = c₁ by dsimp only [q]; ring,
        show -(μ * q) = c₀ by dsimp only [b, q]; linarith]
    rw [hsplit_R, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
      Fin.prod_univ_two]
    congr 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_C]
    have hsum : z1 + z2 = -((b : ℂ)) := by apply Complex.ext <;> simp [z1, z2]
    have hprod : z1 * z2 = (q : ℂ) := by
      apply Complex.ext
      · simp only [z1, z2, Complex.mul_re, Complex.ofReal_re]; nlinarith [hy_sq]
      · simp only [z1, z2, Complex.mul_im, Complex.ofReal_im]; ring
    calc (X : Polynomial ℂ) ^ 2 + C (algebraMap ℝ ℂ b) * X + C (algebraMap ℝ ℂ q)
        = X ^ 2 - C (z1 + z2) * X + C (z1 * z2) := by
            change X ^ 2 + C (b : ℂ) * X + C (q : ℂ) = _; rw [hsum, hprod, map_neg]; ring
      _ = (X - C z1) * (X - C z2) := by simp only [map_add, map_mul]; ring
  · intro j
    have hnorm_sq : ∀ s : ℝ, ‖(⟨-b / 2, s⟩ : ℂ)‖ ^ 2 = (-b / 2) ^ 2 + s ^ 2 := fun s ↦ by
      rw [Complex.sq_norm, Complex.normSq_apply]; dsimp only; ring
    fin_cases j
    · change ‖z1‖ ≤ r
      exact le_of_sq_le_sq
        (by rw [hnorm_sq y, hy_sq]; dsimp only [b, q] at hbound ⊢; linarith) hr0
    · change ‖z2‖ ≤ r
      exact le_of_sq_le_sq
        (by rw [hnorm_sq (-y), neg_sq, hy_sq]; dsimp only [b, q] at hbound ⊢; linarith) hr0

/-- Verification of all hypotheses of `border_collision_robust_chaos` for the concrete 3D
nonlinear border-collision map (`\label{eq:exampleMap}`). -/
theorem exampleBcb_robust_chaos :
    ∃ δ > 0, ∃ s > 0, ∃ c > 1, ∀ ν : ℝ, 0 < ν → ν < δ →
      let g := piecewiseBcbMap exampleBcbL exampleBcbR exampleBcbH ν
      ∃ S : Set (EuclideanSpace ℝ (Fin 3)),
        IsTrappingRegion g S ∧
        S ⊆ Metric.closedBall 0 (ν * s) ∧
        let Λ := trappingAttractor g S
        Λ.Nonempty ∧
        IsCompact Λ ∧
        g '' Λ = Λ ∧
        Λ ⊆ Metric.closedBall 0 (δ * s) ∧
        (∃ y ∈ Λ, ∀ j : ℕ, exampleBcbH (g^[j] y) ≠ 0) ∧
        ∀ y ∈ Λ, (∀ j : ℕ, exampleBcbH (g^[j] y) ≠ 0) →
          ∃ w : EuclideanSpace ℝ (Fin 3), w ≠ 0 ∧
            (∀ k : ℕ, DifferentiableAt ℝ (g^[k]) y) ∧
            Real.log c ≤ upperLyapunovExp g y w ∧
            0 < upperLyapunovExp g y w := by
  let pL : ℝ → ℝ := fun x ↦ x ^ 3 - (6 / 5) * x ^ 2 - (9 / 250) * x - 27 / 25000
  let pR : ℝ → ℝ := fun x ↦ x ^ 3 + (6 / 5) * x ^ 2 + (9 / 250) * x + 27 / 25000
  have hpL_cont : Continuous pL := by fun_prop
  have hpR_cont : Continuous pR := by fun_prop
  rcases intermediate_value_Icc (by norm_num : (1229 / 1000 : ℝ) ≤ 1230 / 1000)
      hpL_cont.continuousOn
      (show (0 : ℝ) ∈ Set.Icc (pL (1229 / 1000)) (pL (1230 / 1000)) by
        dsimp only [pL]; constructor <;> norm_num) with ⟨α, ⟨hα_lo, hα_hi⟩, hα_root⟩
  rcases intermediate_value_Icc (by norm_num : -(1171 / 1000 : ℝ) ≤ -(1170 / 1000))
      hpR_cont.continuousOn
      (show (0 : ℝ) ∈ Set.Icc (pR (-(1171 / 1000))) (pR (-(1170 / 1000))) by
        dsimp only [pR]; constructor <;> norm_num) with ⟨mβ, ⟨hmβ_lo, hmβ_hi⟩, hmβ_root⟩
  let β : ℝ := -mβ
  have hβ_lo : (1170 / 1000 : ℝ) ≤ β := by dsimp only [β]; linarith
  have hβ_hi : β ≤ (1171 / 1000 : ℝ) := by dsimp only [β]; linarith
  have hcharL : (exampleMat (6 / 5)).charpoly =
      X ^ 3 + C (-(6 / 5 : ℝ)) * X ^ 2 + C (-(9 / 250 : ℝ)) * X + C (-(27 / 25000 : ℝ)) := by
    have h1 : (C (6 / 5 : ℝ)) * C (3 / 100 : ℝ) = C (9 / 250 : ℝ) := by rw [← map_mul]; norm_num
    have h2 : (C (6 / 5 : ℝ)) * C (3 / 100 : ℝ) ^ 2 = C (27 / 25000 : ℝ) := by
      rw [← map_pow, ← map_mul]; norm_num
    rw [Matrix.charpoly, Matrix.det_fin_three]
    simp only [Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_ne, ne_eq, Fin.reduceEq,
      not_false_eq_true, exampleMat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, map_zero, map_neg]
    linear_combination -X * h1 - h2
  have hcharR : (exampleMat (-(6 / 5))).charpoly =
      X ^ 3 + C (6 / 5 : ℝ) * X ^ 2 + C (9 / 250 : ℝ) * X + C (27 / 25000 : ℝ) := by
    have h1 : (C (6 / 5 : ℝ)) * C (3 / 100 : ℝ) = C (9 / 250 : ℝ) := by rw [← map_mul]; norm_num
    have h2 : (C (6 / 5 : ℝ)) * C (3 / 100 : ℝ) ^ 2 = C (27 / 25000 : ℝ) := by
      rw [← map_pow, ← map_mul]; norm_num
    rw [Matrix.charpoly, Matrix.det_fin_three]
    simp only [Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_ne, ne_eq, Fin.reduceEq,
      not_false_eq_true, exampleMat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, map_zero, map_neg]
    linear_combination X * h1 + h2
  have hspecL : ∃ lamL : Fin 2 → ℂ,
      IsSingleUnstableEigenvalue (exampleMat (6 / 5)) α (31 / 1000) lamL := by
    have hqL : α * (-(9 / 250) + α * (-(6 / 5) + α)) = 27 / 25000 := by
      dsimp only [pL] at hα_root; linarith
    exact cubic_factor_with_complex_roots (by norm_num) hcharL
      (by dsimp only [pL] at hα_root; linarith) (by nlinarith) (by nlinarith)
  have hspecR : ∃ lamR : Fin 2 → ℂ,
      IsSingleUnstableEigenvalue (exampleMat (-(6 / 5))) (-β) (31 / 1000) lamR := by
    have hqR : β * (9 / 250 + (-β) * (6 / 5 + (-β))) = 27 / 25000 := by
      dsimp only [pR, β] at hmβ_root ⊢; linarith
    exact cubic_factor_with_complex_roots (by norm_num) hcharR
      (by dsimp only [pR, β] at hmβ_root ⊢; linarith) (by nlinarith) (by nlinarith)
  have hobs : ∀ (μ : ℂ) (v : Fin 3 → ℂ), v ≠ 0 →
      ((exampleMat (6 / 5)).map (algebraMap ℝ ℂ)).mulVec v = μ • v →
      ∑ i : Fin 3,
        ((WithLp.toLp 2 ![(1 : ℝ), 1, 1] : EuclideanSpace ℝ (Fin 3)) i : ℂ) * v i ≠ 0 := by
    intro μ v hv_ne hv_eig hsum
    have h012 : v 0 + v 1 + v 2 = 0 := by simpa [Fin.sum_univ_three] using hsum
    have hrow0 : (3 / 100 : ℂ) * v 2 = μ * v 0 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three, exampleMat] using congrFun hv_eig 0
    have hrow1 : (3 / 100 : ℂ) * v 0 = μ * v 1 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three, exampleMat] using congrFun hv_eig 1
    have hrow2 : (6 / 5 : ℂ) * (v 0 + v 1 + v 2) = μ * v 2 := by
      have h' : (6 / 5 : ℂ) * v 0 + (6 / 5 : ℂ) * v 1 + (6 / 5 : ℂ) * v 2 = μ * v 2 := by
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three, exampleMat] using congrFun hv_eig 2
      linear_combination h'
    rw [h012, mul_zero] at hrow2
    have hv2 : v 2 = 0 := by
      by_cases hμ : μ = 0
      · rw [hμ, zero_mul] at hrow0; exact (mul_eq_zero.mp hrow0).resolve_left (by norm_num)
      · exact (mul_eq_zero.mp hrow2.symm).resolve_left hμ
    have hv0 : v 0 = 0 := by
      by_cases hμ : μ = 0
      · rw [hμ, zero_mul] at hrow1; exact (mul_eq_zero.mp hrow1).resolve_left (by norm_num)
      · rw [hv2, mul_zero] at hrow0; exact (mul_eq_zero.mp hrow0.symm).resolve_left hμ
    have hv1 : v 1 = 0 := by linear_combination h012 - hv0 - hv2
    exact hv_ne (funext fun i ↦ by fin_cases i <;> assumption)
  have htrans : 0 < ∑ i : Fin 3,
      (WithLp.toLp 2 ![(1 : ℝ), 1, 1] : EuclideanSpace ℝ (Fin 3)) i *
        matVec (1 - exampleMat (-(6 / 5)))⁻¹ (WithLp.toLp 2 ![(0 : ℝ), 1, 0]) i := by
    have hdet_R : (1 - exampleMat (-(6 / 5))).det = 55927 / 25000 := by
      rw [Matrix.det_fin_three]; simp [exampleMat]; norm_num
    have hinv_R : IsUnit (1 - exampleMat (-(6 / 5))).det := by
      rw [hdet_R]; exact isUnit_iff_ne_zero.mpr (by norm_num)
    let zEx : EuclideanSpace ℝ (Fin 3) :=
      WithLp.toLp 2 ![-(900 / 55927 : ℝ), 55900 / 55927, -(30000 / 55927)]
    have hz_eq : matVec (1 - exampleMat (-(6 / 5))) zEx = WithLp.toLp 2 ![(0 : ℝ), 1, 0] := by
      ext i; fin_cases i <;> simp [zEx, exampleMat, matVec_apply, Fin.sum_univ_three] <;> norm_num
    have hinv_apply :
        matVec (1 - exampleMat (-(6 / 5)))⁻¹ (WithLp.toLp 2 ![(0 : ℝ), 1, 0]) = zEx := by
      rw [← hz_eq, ← matVec_mul, Matrix.nonsing_inv_mul _ hinv_R, matVec_one]
    rw [hinv_apply]; simp [zEx, Fin.sum_univ_three]; norm_num
  have hα_pos : 0 < α := by linarith
  have hβ_pos : 0 < β := by linarith
  have hrA : (31 / 1000 : ℝ) * ((3 : ℕ) - 1 : ℝ) < (3 / 7) * (1 - 1 / α) := by
    have h1 : α⁻¹ ≤ 1000 / 1229 := by
      rw [← one_div, div_le_div_iff₀ hα_pos (by norm_num)]; linarith
    norm_num; linarith
  have hrB : (31 / 1000 : ℝ) * ((3 : ℕ) - 1 : ℝ) < (3 / 7) * (1 - 1 / β) := by
    have h1 : β⁻¹ ≤ 1000 / 1170 := by
      rw [← one_div, div_le_div_iff₀ hβ_pos (by norm_num)]; linarith
    norm_num; linarith
  have hrC : (31 / 1000 : ℝ) * ((3 : ℕ) - 1 : ℝ) < (1 / 10) * (1 / α + 1 / β - 1) := by
    have h1 : 1000 / 1230 ≤ α⁻¹ := by
      rw [← one_div, div_le_div_iff₀ (by norm_num) hα_pos]; linarith
    have h2 : 1000 / 1171 ≤ β⁻¹ := by
      rw [← one_div, div_le_div_iff₀ (by norm_num) hβ_pos]; linarith
    norm_num; linarith
  have hJL : spatialJacobianAtZero exampleBcbL = exampleMat (6 / 5) :=
    spatialJacobianAtZero_examplePiece (6 / 5)
  have hJR : spatialJacobianAtZero exampleBcbR = exampleMat (-(6 / 5)) :=
    spatialJacobianAtZero_examplePiece (-(6 / 5))
  refine border_collision_robust_chaos (α := α) (β := β) (r := 31 / 1000)
    (contDiff_examplePiece (6 / 5)) (contDiff_examplePiece (-(6 / 5))) contDiff_exampleBcbH
    ?_ ?_ ?_ ?_ ?_ ?_ hrA hrB hrC
  · intro y ν hy; ext i; fin_cases i <;> simp [exampleBcbL, exampleBcbR, exampleBcbH] at hy ⊢
    linarith
  · ext i; fin_cases i <;> simp [exampleBcbL]
  · simp [exampleBcbH]
  · simpa [hJL, gradAtZero_exampleBcbH] using hobs
  · simpa [hJR, gradAtZero_exampleBcbH, paramDerivAtZero_exampleBcbL] using htrans
  · rw [hJL, hJR, hasOneUnstableDirection_def]
    exact ⟨by omega, by linarith, by linarith, by norm_num, by norm_num, hspecL, hspecR⟩

end Papers.arxiv_2410_22563
