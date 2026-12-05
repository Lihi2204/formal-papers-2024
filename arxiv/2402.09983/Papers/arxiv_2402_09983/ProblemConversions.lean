module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jason Rader, Terry Lyons, and Patrick Kidger,
   "Optimistix: modular optimisation in JAX and Equinox", arXiv:2402.09983 (v1),
   https://arxiv.org/abs/2402.09983. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.AdjointSensitivity.FirstOrder
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Order.Filter.Extr
public import Mathlib.Topology.MetricSpace.Contracting

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Problem Conversions and First-Order Optimality Bridges

This module formalizes the problem-lowering maps between fixed-point iteration, root-finding,
nonlinear least-squares, and unconstrained scalar minimisation from Optimistix, together with
their Fréchet and coordinate-Jacobian calculus, first-order stationarity conditions,
local-minimiser-to-root recovery theorems, and sharpness/contraction witnesses.

Given a self-map $f : G \to G$ on an additive group, fixed-point equations $f(x) = x$ lower to
root-finding via the residual $r(x) = f(x) - x$ (`Optimization.fixedPointToRootMap`) and its
parametric counterpart $F(x, \theta) = f(x, \theta) - x$ (`Optimization.paramFixedPointToRootMap`).
Given a residual map $r : \alpha \to (\iota \to \mathbb{R})$ or $r : \alpha \to E$ into a normed
space, root-finding $r(x) = 0$ lowers to nonlinear least-squares and scalar minimisation via
$g(x) = \sum_i r(x)_i^2$ (`Optimization.rootToLeastSquaresObj`) and $g(x) = \lVert r(x) \rVert^2$
(`Optimization.normSqLeastSquaresObj`), with composite fixed-point-to-minimisation objective
`Optimization.fixedPointToMinObj`.

## Main declarations

* `Optimization.fixedPointToRootMap`, `Optimization.paramFixedPointToRootMap`,
  `Optimization.fixedPointToRootMap_eq_zero_iff`,
  `Optimization.setOf_fixedPointToRootMap_eq_zero`,
  `Optimization.paramFixedPointToRootMap_eq_zero_iff`: fixed-point-to-root residual maps and
  exact fixed-point equivalences.
* `Optimization.hasFDerivAt_fixedPointToRootMap`,
  `Optimization.hasStrictFDerivAt_fixedPointToRootMap`,
  `Optimization.hasFDerivAt_paramFixedPointToRootMap`,
  `Optimization.coordJacobian_fixedPointToRootMap`,
  `Optimization.partialJacX_curry_paramFixedPointToRootMap`,
  `Optimization.partialJacU_curry_paramFixedPointToRootMap`: Fréchet, coordinate-Jacobian, and
  partial-Jacobian bridges for fixed-point residuals.
* `Optimization.normSqLeastSquaresObj`, `Optimization.rootToLeastSquaresObj`,
  `Optimization.fixedPointToMinObj`, `Optimization.rootToLeastSquaresObj_eq_euclidean_norm_sq`,
  `Optimization.isMinOn_univ_normSqLeastSquaresObj_iff_eq_zero`,
  `Optimization.isMinOn_univ_rootToLeastSquaresObj_iff_eq_zero`,
  `Optimization.isMinOn_univ_fixedPointToMinObj_iff_isFixedPt`: least-squares and minimisation
  objectives, Euclidean $L^2$ norm bridge, and exact global-minimiser equivalences when a root or
  fixed point exists.
* `Optimization.hasFDerivAt_normSqLeastSquaresObj`,
  `Optimization.inner_apply_eq_zero_of_isLocalMin_normSqLeastSquaresObj`,
  `Optimization.eq_zero_of_isLocalMin_normSqLeastSquaresObj_of_denseRange`,
  `Optimization.eq_zero_of_isLocalMin_normSqLeastSquaresObj_of_surjective`,
  `Optimization.hasFDerivAt_rootToLeastSquaresObj`,
  `Optimization.coordGrad_rootToLeastSquaresObj`,
  `Optimization.mulVec_transpose_coordJacobian_eq_zero_of_isLocalMin`,
  `Optimization.eq_zero_of_isLocalMin_rootToLeastSquaresObj_of_injective`,
  `Optimization.eq_zero_of_isLocalMin_rootToLeastSquaresObj_of_isUnit_det`,
  `Optimization.isFixedPt_of_isLocalMin_fixedPointToMinObj_of_isUnit_det`: first-order
  inner-product and coordinate calculus, normal-equation stationarity $J_r(x)^\top r(x) = 0$, and
  exact recovery of roots and fixed points from local minimisers under nondegeneracy.
* `Optimization.spuriousResidual`,
  `Optimization.isMinOn_univ_rootToLeastSquaresObj_spuriousResidual`,
  `Optimization.det_coordJacobian_spuriousResidual_zero`,
  `Optimization.contractionMapFin2`,
  `Optimization.isLocalMin_fixedPointToMinObj_contractionMapFin2_iff`: hypothesis-sharpness
  spurious global/local minimiser on `Fin 2 → ℝ` and coupled contraction fixed-point recovery
  witness.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2402.09983v1`):
* `\label{sec:interoperability}` (Section 4, lines 596–638): problem-type conversions between
  fixed-point iteration $f(x) = x$, root-finding $f(x) - x = 0$, nonlinear least-squares
  $\min_x \sum_i f(x)_i^2$, and scalar minimisation $g(x) = \sum_i f(x)_i^2$, formalized by
  `fixedPointToRootMap`, `rootToLeastSquaresObj`, `normSqLeastSquaresObj`, `fixedPointToMinObj`,
  their global-minimiser equivalences, first-order stationarity, local-minimiser-to-root theorems,
  and sharpness/contraction witnesses.
* `\label{sec:diff}` (Section 5.1, line 671): parametric fixed-point nonlinear system
  $F(x, \theta) = f(x, \theta) - x$ and its state/parameter Jacobian identities, formalized by
  `paramFixedPointToRootMap`, `paramFixedPointToRootMap_eq_zero_iff`,
  `hasFDerivAt_paramFixedPointToRootMap`, `partialJacX_curry_paramFixedPointToRootMap`, and
  `partialJacU_curry_paramFixedPointToRootMap`.

-/

@[expose] public section

namespace Papers.arxiv_2402_09983

open Filter Set Topology
open scoped Matrix NNReal RealInnerProductSpace

/-! ### 1. Fixed-Point to Root-Finding Lowering -/

section FixedPointGroup

variable {G P : Type*} [AddGroup G]

/-- Residual map `x ↦ f x - x` lowering a fixed-point equation `f x = x` on an additive group `G`
to the root-finding problem `f x - x = 0`. -/
def fixedPointToRootMap (f : G → G) (x : G) : G :=
  f x - x

lemma fixedPointToRootMap_def (f : G → G) :
    fixedPointToRootMap f = fun x ↦ f x - x := rfl

@[grind =] lemma fixedPointToRootMap_apply (f : G → G) (x : G) :
    fixedPointToRootMap f x = f x - x := rfl

@[simp, grind =] lemma fixedPointToRootMap_pi_apply {ι H : Type*} [AddGroup H]
    (f : (ι → H) → (ι → H)) (x : ι → H) (i : ι) :
    fixedPointToRootMap f x i = f x i - x i := rfl

/-- The fixed-point residual of the identity map is identically zero. -/
@[simp] theorem fixedPointToRootMap_id :
    fixedPointToRootMap (id : G → G) = 0 := by
  ext x
  simp [fixedPointToRootMap_apply]

/-- Evaluating `fixedPointToRootMap` on a constant self-map `Function.const G c` gives `c - x`. -/
theorem fixedPointToRootMap_const (c x : G) :
    fixedPointToRootMap (Function.const G c) x = c - x := rfl

/-- Exact fixed-point-to-root equivalence: `fixedPointToRootMap f x = 0` if and only if `x` is a
fixed point of `f`. -/
@[simp, grind =] theorem fixedPointToRootMap_eq_zero_iff (f : G → G) (x : G) :
    fixedPointToRootMap f x = 0 ↔ Function.IsFixedPt f x := by
  rw [fixedPointToRootMap_apply, sub_eq_zero]
  rfl

/-- The zero locus of `fixedPointToRootMap f` coincides with `Function.fixedPoints f`. -/
theorem setOf_fixedPointToRootMap_eq_zero (f : G → G) :
    {x : G | fixedPointToRootMap f x = 0} = Function.fixedPoints f := by
  ext x
  exact fixedPointToRootMap_eq_zero_iff f x

/-- Parametric fixed-point residual `(x, θ) ↦ f (x, θ) - x` lowering a parameterised fixed-point
equation `f (x, θ) = x` to the root-finding equation `F (x, θ) = 0`. -/
def paramFixedPointToRootMap (f : G × P → G) (xp : G × P) : G :=
  f xp - xp.1

lemma paramFixedPointToRootMap_def (f : G × P → G) :
    paramFixedPointToRootMap f = fun xp ↦ f xp - xp.1 := rfl

@[grind =] lemma paramFixedPointToRootMap_apply (f : G × P → G) (xp : G × P) :
    paramFixedPointToRootMap f xp = f xp - xp.1 := rfl

lemma paramFixedPointToRootMap_mk (f : G × P → G) (x : G) (θ : P) :
    paramFixedPointToRootMap f (x, θ) = fixedPointToRootMap (fun y ↦ f (y, θ)) x := rfl

@[simp, grind =] lemma paramFixedPointToRootMap_pi_apply {ι H : Type*} [AddGroup H]
    (f : (ι → H) × P → (ι → H)) (xp : (ι → H) × P) (i : ι) :
    paramFixedPointToRootMap f xp i = f xp i - xp.1 i := rfl

/-- Parametric fixed-point-to-root equivalence: `paramFixedPointToRootMap f (x, θ) = 0` if and
only if `x` is a fixed point of `y ↦ f (y, θ)`. -/
@[simp, grind =] theorem paramFixedPointToRootMap_eq_zero_iff (f : G × P → G) (x : G) (θ : P) :
    paramFixedPointToRootMap f (x, θ) = 0 ↔ Function.IsFixedPt (fun y ↦ f (y, θ)) x := by
  rw [paramFixedPointToRootMap_mk, fixedPointToRootMap_eq_zero_iff]

end FixedPointGroup

section FixedPointCalculus

variable {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Fréchet derivative of `fixedPointToRootMap f` at `x`: subtracting the identity shifts the
derivative `Df` by `-ContinuousLinearMap.id ℝ E`. -/
theorem hasFDerivAt_fixedPointToRootMap {f : E → E} {Df : E →L[ℝ] E} {x : E}
    (hf : HasFDerivAt f Df x) :
    HasFDerivAt (fixedPointToRootMap f) (Df - ContinuousLinearMap.id ℝ E) x := by
  rw [fixedPointToRootMap_def]
  exact hf.sub (hasFDerivAt_id x)

/-- Strict Fréchet derivative of `fixedPointToRootMap f` at `x`. -/
theorem hasStrictFDerivAt_fixedPointToRootMap {f : E → E} {Df : E →L[ℝ] E} {x : E}
    (hf : HasStrictFDerivAt f Df x) :
    HasStrictFDerivAt (fixedPointToRootMap f) (Df - ContinuousLinearMap.id ℝ E) x := by
  rw [fixedPointToRootMap_def]
  exact hf.sub (hasStrictFDerivAt_id x)

/-- `fixedPointToRootMap f` is differentiable at `x` if and only if `f` is differentiable at `x`. -/
theorem differentiableAt_fixedPointToRootMap_iff {f : E → E} {x : E} :
    DifferentiableAt ℝ (fixedPointToRootMap f) x ↔ DifferentiableAt ℝ f x := by
  refine ⟨fun h ↦ ?_, fun h ↦ (hasFDerivAt_fixedPointToRootMap h.hasFDerivAt).differentiableAt⟩
  have heq : f = fun y ↦ fixedPointToRootMap f y + y := by
    ext y
    simp [fixedPointToRootMap_apply]
  rw [heq]
  exact h.add differentiableAt_id

/-- Fréchet derivative formula `fderiv ℝ (fixedPointToRootMap f) x = fderiv ℝ f x - id` for a map
`f` differentiable at `x`. -/
theorem fderiv_fixedPointToRootMap {f : E → E} {x : E} (hf : DifferentiableAt ℝ f x) :
    fderiv ℝ (fixedPointToRootMap f) x = fderiv ℝ f x - ContinuousLinearMap.id ℝ E :=
  (hasFDerivAt_fixedPointToRootMap hf.hasFDerivAt).fderiv

/-- Joint Fréchet derivative of `paramFixedPointToRootMap f` on `E × P`. -/
theorem hasFDerivAt_paramFixedPointToRootMap {f : E × P → E} {Df : E × P →L[ℝ] E} {xp : E × P}
    (hf : HasFDerivAt f Df xp) :
    HasFDerivAt (paramFixedPointToRootMap f) (Df - ContinuousLinearMap.fst ℝ E P) xp := by
  rw [paramFixedPointToRootMap_def]
  exact hf.sub (hasFDerivAt_fst (𝕜 := ℝ) (E := E) (F := P))

/-- Strict joint Fréchet derivative of `paramFixedPointToRootMap f` on `E × P`. -/
theorem hasStrictFDerivAt_paramFixedPointToRootMap {f : E × P → E} {Df : E × P →L[ℝ] E}
    {xp : E × P} (hf : HasStrictFDerivAt f Df xp) :
    HasStrictFDerivAt (paramFixedPointToRootMap f) (Df - ContinuousLinearMap.fst ℝ E P) xp := by
  rw [paramFixedPointToRootMap_def]
  exact hf.sub (hasStrictFDerivAt_fst (𝕜 := ℝ) (E := E) (F := P))

end FixedPointCalculus

section FixedPointCoordJacobian

/-- Coordinate Jacobian of `fixedPointToRootMap f` on `ι → ℝ`: subtracting `x` subtracts the
identity matrix `1` from `AdjointSensitivity.coordJacobian f x`. -/
theorem coordJacobian_fixedPointToRootMap {ι : Type*} [Finite ι] [DecidableEq ι]
    {f : (ι → ℝ) → (ι → ℝ)} {x : ι → ℝ} (hf : DifferentiableAt ℝ f x) :
    AdjointSensitivity.coordJacobian (fixedPointToRootMap f) x =
      AdjointSensitivity.coordJacobian f x - 1 := by
  cases nonempty_fintype ι
  ext i j
  have hfi : DifferentiableAt ℝ (fun z ↦ f z i) x := (differentiableAt_pi.mp hf) i
  have hsub : HasFDerivAt (fun z : ι → ℝ ↦ fixedPointToRootMap f z i)
      (fderiv ℝ (fun z ↦ f z i) x - ContinuousLinearMap.proj (R := ℝ) i) x := by
    simp only [fixedPointToRootMap_pi_apply]
    exact hfi.hasFDerivAt.fun_sub (hasFDerivAt_apply i x)
  rw [AdjointSensitivity.coordJacobian_apply, Matrix.sub_apply,
    AdjointSensitivity.coordJacobian_apply, Matrix.one_apply, hsub.fderiv,
    sub_apply, ContinuousLinearMap.proj_apply, Pi.single_apply]

/-- State partial Jacobian of the curried parametric fixed-point residual
`(x, θ) ↦ f (x, θ) - x` equals `partialJacX (Function.curry f) x θ - 1`. -/
theorem partialJacX_curry_paramFixedPointToRootMap {ι κ : Type*} [Finite ι] [DecidableEq ι]
    {f : (ι → ℝ) × (κ → ℝ) → (ι → ℝ)} {x : ι → ℝ} {θ : κ → ℝ}
    (hf : DifferentiableAt ℝ (fun y ↦ f (y, θ)) x) :
    AdjointSensitivity.partialJacX (Function.curry (paramFixedPointToRootMap f)) x θ =
      AdjointSensitivity.partialJacX (Function.curry f) x θ - 1 := by
  rw [AdjointSensitivity.partialJacX_def, AdjointSensitivity.partialJacX_def]
  exact coordJacobian_fixedPointToRootMap hf

/-- Parameter partial Jacobian of the curried parametric fixed-point residual
`(x, θ) ↦ f (x, θ) - x` coincides with `partialJacU (Function.curry f) x θ`. -/
theorem partialJacU_curry_paramFixedPointToRootMap {ι κ : Type*} [Finite ι] [Finite κ]
    [DecidableEq κ] {f : (ι → ℝ) × (κ → ℝ) → (ι → ℝ)} {x : ι → ℝ} {θ : κ → ℝ}
    (hf : DifferentiableAt ℝ (fun θ' ↦ f (x, θ')) θ) :
    AdjointSensitivity.partialJacU (Function.curry (paramFixedPointToRootMap f)) x θ =
      AdjointSensitivity.partialJacU (Function.curry f) x θ := by
  cases nonempty_fintype ι
  cases nonempty_fintype κ
  ext i j
  have hfi : DifferentiableAt ℝ (fun θ' ↦ f (x, θ') i) θ := (differentiableAt_pi.mp hf) i
  have hsub : HasFDerivAt (fun θ' : κ → ℝ ↦ f (x, θ') i - x i)
      (fderiv ℝ (fun θ' ↦ f (x, θ') i) θ - 0) θ :=
    hfi.hasFDerivAt.fun_sub (hasFDerivAt_const (x i) θ)
  rw [AdjointSensitivity.partialJacU_apply, AdjointSensitivity.partialJacU_apply]
  change fderiv ℝ (fun θ' ↦ f (x, θ') i - x i) θ (Pi.single j 1) =
    fderiv ℝ (fun θ' ↦ f (x, θ') i) θ (Pi.single j 1)
  rw [hsub.fderiv, sub_zero]

end FixedPointCoordJacobian

/-! ### 2. Root-Finding to Nonlinear Least-Squares & Minimisation Lowering -/

section NormSqLeastSquaresSeminormed

variable {α E : Type*} [SeminormedAddCommGroup E]

/-- Squared-norm least-squares objective `x ↦ ‖r x‖ ^ 2` associated with a residual map
`r : α → E`. -/
noncomputable def normSqLeastSquaresObj (r : α → E) (x : α) : ℝ :=
  ‖r x‖ ^ 2

lemma normSqLeastSquaresObj_def (r : α → E) :
    normSqLeastSquaresObj r = fun x ↦ ‖r x‖ ^ 2 := rfl

@[grind =] lemma normSqLeastSquaresObj_apply (r : α → E) (x : α) :
    normSqLeastSquaresObj r x = ‖r x‖ ^ 2 := rfl

@[simp] theorem normSqLeastSquaresObj_zero :
    normSqLeastSquaresObj (0 : α → E) = 0 := by
  ext x
  simp [normSqLeastSquaresObj_apply]

/-- Nonnegativity of the squared-norm least-squares objective `normSqLeastSquaresObj r`. -/
theorem normSqLeastSquaresObj_nonneg (r : α → E) (x : α) :
    0 ≤ normSqLeastSquaresObj r x :=
  sq_nonneg ‖r x‖

lemma normSqLeastSquaresObj_eq_zero_of_eq_zero {r : α → E} {x : α} (hx : r x = 0) :
    normSqLeastSquaresObj r x = 0 := by
  simp [normSqLeastSquaresObj_apply, hx]

/-- Any root `r x = 0` is a global minimiser of `normSqLeastSquaresObj r` on `Set.univ`. -/
theorem isMinOn_univ_normSqLeastSquaresObj_of_eq_zero {r : α → E} {x : α} (hx : r x = 0) :
    IsMinOn (normSqLeastSquaresObj r) Set.univ x := by
  intro y _
  rw [normSqLeastSquaresObj_eq_zero_of_eq_zero hx]
  exact normSqLeastSquaresObj_nonneg r y

/-- Whenever `r x = 0`, `0` is the least value in the range of `normSqLeastSquaresObj r`. -/
theorem isLeast_range_normSqLeastSquaresObj_of_eq_zero {r : α → E} {x : α} (hx : r x = 0) :
    IsLeast (Set.range (normSqLeastSquaresObj r)) 0 := by
  refine ⟨⟨x, normSqLeastSquaresObj_eq_zero_of_eq_zero hx⟩, ?_⟩
  rintro _ ⟨y, rfl⟩
  exact normSqLeastSquaresObj_nonneg r y

end NormSqLeastSquaresSeminormed

section NormSqLeastSquaresNormed

variable {α E : Type*} [NormedAddCommGroup E]

/-- On a normed group `E`, `normSqLeastSquaresObj r x = 0` if and only if `r x = 0`. -/
@[simp, grind =] theorem normSqLeastSquaresObj_eq_zero_iff (r : α → E) (x : α) :
    normSqLeastSquaresObj r x = 0 ↔ r x = 0 := by
  rw [normSqLeastSquaresObj_apply, sq_eq_zero_iff, norm_eq_zero]

/-- When `r : α → E` admits at least one root, the global minimisers of `normSqLeastSquaresObj r`
coincide with the roots of `r`. -/
theorem isMinOn_univ_normSqLeastSquaresObj_iff_eq_zero {r : α → E} (hroot : ∃ x₀, r x₀ = 0)
    (x : α) :
    IsMinOn (normSqLeastSquaresObj r) Set.univ x ↔ r x = 0 := by
  refine ⟨fun hmin ↦ ?_, isMinOn_univ_normSqLeastSquaresObj_of_eq_zero⟩
  obtain ⟨x₀, hx₀⟩ := hroot
  have hle : normSqLeastSquaresObj r x ≤ normSqLeastSquaresObj r x₀ := hmin (Set.mem_univ x₀)
  rw [normSqLeastSquaresObj_eq_zero_of_eq_zero hx₀] at hle
  exact (normSqLeastSquaresObj_eq_zero_iff r x).mp
    (le_antisymm hle (normSqLeastSquaresObj_nonneg r x))

/-- When `f : E → E` admits at least one fixed point on a normed group `E`, the global minimisers
of `normSqLeastSquaresObj (fixedPointToRootMap f)` coincide with the fixed points of `f`. -/
theorem isMinOn_univ_normSqLeastSquaresObj_fixedPointToRootMap_iff_isFixedPt {f : E → E}
    (hfp : ∃ x₀, Function.IsFixedPt f x₀) (x : E) :
    IsMinOn (normSqLeastSquaresObj (fixedPointToRootMap f)) Set.univ x ↔
      Function.IsFixedPt f x := by
  have hroot : ∃ x₀, fixedPointToRootMap f x₀ = 0 :=
    let ⟨x₀, hx₀⟩ := hfp
    ⟨x₀, (fixedPointToRootMap_eq_zero_iff f x₀).mpr hx₀⟩
  rw [isMinOn_univ_normSqLeastSquaresObj_iff_eq_zero hroot, fixedPointToRootMap_eq_zero_iff]

end NormSqLeastSquaresNormed

section RootToLeastSquaresCoord

variable {α ι : Type*} [Fintype ι]

/-- Coordinate sum-of-squares objective `x ↦ ∑ i, (r x i) ^ 2` lowering a root-finding problem
`r x = 0` to nonlinear least-squares and unconstrained scalar minimisation. -/
noncomputable def rootToLeastSquaresObj (r : α → ι → ℝ) (x : α) : ℝ :=
  ∑ i : ι, (r x i) ^ 2

lemma rootToLeastSquaresObj_def (r : α → ι → ℝ) :
    rootToLeastSquaresObj r = fun x ↦ ∑ i : ι, (r x i) ^ 2 := rfl

@[grind =] lemma rootToLeastSquaresObj_apply (r : α → ι → ℝ) (x : α) :
    rootToLeastSquaresObj r x = ∑ i : ι, (r x i) ^ 2 := rfl

@[simp] theorem rootToLeastSquaresObj_zero :
    rootToLeastSquaresObj (0 : α → ι → ℝ) = 0 := by
  ext x
  simp [rootToLeastSquaresObj_apply]

/-- Identification of `rootToLeastSquaresObj r x` with the squared Euclidean $L^2$ norm
`‖WithLp.toLp 2 (r x)‖ ^ 2`. -/
theorem rootToLeastSquaresObj_eq_euclidean_norm_sq (r : α → ι → ℝ) (x : α) :
    rootToLeastSquaresObj r x = ‖WithLp.toLp 2 (r x)‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  rfl

/-- Bridge expressing `rootToLeastSquaresObj r` as `normSqLeastSquaresObj` after embedding into
`EuclideanSpace ℝ ι` via `WithLp.toLp 2`. -/
theorem rootToLeastSquaresObj_eq_normSqLeastSquaresObj (r : α → ι → ℝ) (x : α) :
    rootToLeastSquaresObj r x = normSqLeastSquaresObj (fun y ↦ WithLp.toLp 2 (r y)) x :=
  rootToLeastSquaresObj_eq_euclidean_norm_sq r x

/-- Nonnegativity of `rootToLeastSquaresObj r x = ∑ i, (r x i) ^ 2`. -/
theorem rootToLeastSquaresObj_nonneg (r : α → ι → ℝ) (x : α) :
    0 ≤ rootToLeastSquaresObj r x :=
  Finset.sum_nonneg fun i _ ↦ sq_nonneg (r x i)

/-- `rootToLeastSquaresObj r x = 0` if and only if every residual component vanishes (`r x = 0`). -/
@[simp, grind =] theorem rootToLeastSquaresObj_eq_zero_iff (r : α → ι → ℝ) (x : α) :
    rootToLeastSquaresObj r x = 0 ↔ r x = 0 := by
  rw [rootToLeastSquaresObj_apply, Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg (r x i))]
  simp [funext_iff]

/-- Any root `r x = 0` is a global minimiser of `rootToLeastSquaresObj r` on `Set.univ`. -/
theorem isMinOn_univ_rootToLeastSquaresObj_of_eq_zero {r : α → ι → ℝ} {x : α} (hx : r x = 0) :
    IsMinOn (rootToLeastSquaresObj r) Set.univ x := by
  intro y _
  rw [(rootToLeastSquaresObj_eq_zero_iff r x).mpr hx]
  exact rootToLeastSquaresObj_nonneg r y

/-- Whenever `r x = 0`, `0` is the least value in the range of `rootToLeastSquaresObj r`. -/
theorem isLeast_range_rootToLeastSquaresObj_of_eq_zero {r : α → ι → ℝ} {x : α} (hx : r x = 0) :
    IsLeast (Set.range (rootToLeastSquaresObj r)) 0 := by
  refine ⟨⟨x, (rootToLeastSquaresObj_eq_zero_iff r x).mpr hx⟩, ?_⟩
  rintro _ ⟨y, rfl⟩
  exact rootToLeastSquaresObj_nonneg r y

/-- When `r : α → ι → ℝ` admits at least one root, the global minimisers of
`rootToLeastSquaresObj r` coincide with the roots of `r`. -/
theorem isMinOn_univ_rootToLeastSquaresObj_iff_eq_zero {r : α → ι → ℝ}
    (hroot : ∃ x₀, r x₀ = 0) (x : α) :
    IsMinOn (rootToLeastSquaresObj r) Set.univ x ↔ r x = 0 := by
  refine ⟨fun hmin ↦ ?_, isMinOn_univ_rootToLeastSquaresObj_of_eq_zero⟩
  obtain ⟨x₀, hx₀⟩ := hroot
  have hle : rootToLeastSquaresObj r x ≤ rootToLeastSquaresObj r x₀ := hmin (Set.mem_univ x₀)
  rw [(rootToLeastSquaresObj_eq_zero_iff r x₀).mpr hx₀] at hle
  exact (rootToLeastSquaresObj_eq_zero_iff r x).mp
    (le_antisymm hle (rootToLeastSquaresObj_nonneg r x))

/-- Composite sum-of-squares objective `x ↦ ∑ i, (f x i - x i) ^ 2` lowering a coordinate
fixed-point problem `f x = x` to unconstrained scalar minimisation. -/
noncomputable def fixedPointToMinObj (f : (ι → ℝ) → (ι → ℝ)) (x : ι → ℝ) : ℝ :=
  rootToLeastSquaresObj (fixedPointToRootMap f) x

lemma fixedPointToMinObj_def (f : (ι → ℝ) → (ι → ℝ)) :
    fixedPointToMinObj f = rootToLeastSquaresObj (fixedPointToRootMap f) := rfl

@[grind =] lemma fixedPointToMinObj_apply (f : (ι → ℝ) → (ι → ℝ)) (x : ι → ℝ) :
    fixedPointToMinObj f x = rootToLeastSquaresObj (fixedPointToRootMap f) x := rfl

lemma fixedPointToMinObj_eq_sum (f : (ι → ℝ) → (ι → ℝ)) (x : ι → ℝ) :
    fixedPointToMinObj f x = ∑ i : ι, (f x i - x i) ^ 2 := rfl

@[simp] theorem fixedPointToMinObj_id :
    fixedPointToMinObj (id : (ι → ℝ) → (ι → ℝ)) = 0 := by
  rw [fixedPointToMinObj_def, fixedPointToRootMap_id, rootToLeastSquaresObj_zero]

/-- Nonnegativity of `fixedPointToMinObj f x`. -/
theorem fixedPointToMinObj_nonneg (f : (ι → ℝ) → (ι → ℝ)) (x : ι → ℝ) :
    0 ≤ fixedPointToMinObj f x :=
  rootToLeastSquaresObj_nonneg (fixedPointToRootMap f) x

/-- `fixedPointToMinObj f x = 0` if and only if `x` is a fixed point of `f`. -/
@[simp, grind =] theorem fixedPointToMinObj_eq_zero_iff (f : (ι → ℝ) → (ι → ℝ)) (x : ι → ℝ) :
    fixedPointToMinObj f x = 0 ↔ Function.IsFixedPt f x := by
  rw [fixedPointToMinObj_apply, rootToLeastSquaresObj_eq_zero_iff, fixedPointToRootMap_eq_zero_iff]

/-- Any fixed point `Function.IsFixedPt f x` is a global minimiser of `fixedPointToMinObj f` on
`Set.univ`. -/
theorem isMinOn_univ_fixedPointToMinObj_of_isFixedPt {f : (ι → ℝ) → (ι → ℝ)} {x : ι → ℝ}
    (hx : Function.IsFixedPt f x) :
    IsMinOn (fixedPointToMinObj f) Set.univ x :=
  isMinOn_univ_rootToLeastSquaresObj_of_eq_zero ((fixedPointToRootMap_eq_zero_iff f x).mpr hx)

/-- Whenever `x` is a fixed point of `f`, `0` is the least value in the range of
`fixedPointToMinObj f`. -/
theorem isLeast_range_fixedPointToMinObj_of_isFixedPt {f : (ι → ℝ) → (ι → ℝ)} {x : ι → ℝ}
    (hx : Function.IsFixedPt f x) :
    IsLeast (Set.range (fixedPointToMinObj f)) 0 :=
  isLeast_range_rootToLeastSquaresObj_of_eq_zero ((fixedPointToRootMap_eq_zero_iff f x).mpr hx)

/-- When `f : (ι → ℝ) → (ι → ℝ)` admits at least one fixed point, the global minimisers of
`fixedPointToMinObj f` coincide with the fixed points of `f`. -/
theorem isMinOn_univ_fixedPointToMinObj_iff_isFixedPt {f : (ι → ℝ) → (ι → ℝ)}
    (hfp : ∃ x₀, Function.IsFixedPt f x₀) (x : ι → ℝ) :
    IsMinOn (fixedPointToMinObj f) Set.univ x ↔ Function.IsFixedPt f x := by
  have hroot : ∃ x₀, fixedPointToRootMap f x₀ = 0 :=
    let ⟨x₀, hx₀⟩ := hfp
    ⟨x₀, (fixedPointToRootMap_eq_zero_iff f x₀).mpr hx₀⟩
  rw [fixedPointToMinObj_def, isMinOn_univ_rootToLeastSquaresObj_iff_eq_zero hroot,
    fixedPointToRootMap_eq_zero_iff]

end RootToLeastSquaresCoord

/-! ### 3. First-Order Calculus, Stationarity & Local-Minimiser-to-Root Theorems -/

section HilbertSpaceCalculus

variable {E H : Type*} [NormedAddCommGroup E] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Fréchet derivative of `normSqLeastSquaresObj r` for a residual map `r : E → H` into a real
inner product space `H`. -/
theorem hasFDerivAt_normSqLeastSquaresObj [NormedSpace ℝ E] {r : E → H} {Dr : E →L[ℝ] H} {x : E}
    (hr : HasFDerivAt r Dr x) :
    HasFDerivAt (normSqLeastSquaresObj r) (2 • (innerSL ℝ (r x)).comp Dr) x := by
  rw [normSqLeastSquaresObj_def]
  exact hr.norm_sq

/-- First-order variational stationarity of `normSqLeastSquaresObj r` at a local minimiser: `r x`
is orthogonal to the range of `Dr`. -/
theorem inner_apply_eq_zero_of_isLocalMin_normSqLeastSquaresObj [NormedSpace ℝ E]
    {r : E → H} {Dr : E →L[ℝ] H} {x : E}
    (hmin : IsLocalMin (normSqLeastSquaresObj r) x) (hr : HasFDerivAt r Dr x) (v : E) :
    ⟪r x, Dr v⟫ = 0 := by
  have hzero := DFunLike.congr_fun
    (hmin.hasFDerivAt_eq_zero (hasFDerivAt_normSqLeastSquaresObj hr)) v
  simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    zero_apply] at hzero
  exact (nsmul_eq_zero_iff_right (by norm_num : (2 : ℕ) ≠ 0)).mp hzero

/-- If `x` is a local minimiser of `normSqLeastSquaresObj r` into a real inner product space `H`
and `Dr : E →L[ℝ] H` has dense range, then `x` is a genuine root (`r x = 0`). -/
theorem eq_zero_of_isLocalMin_normSqLeastSquaresObj_of_denseRange [NormedSpace ℝ E]
    {r : E → H} {Dr : E →L[ℝ] H} {x : E}
    (hmin : IsLocalMin (normSqLeastSquaresObj r) x) (hr : HasFDerivAt r Dr x)
    (hdense : DenseRange Dr) :
    r x = 0 := by
  let L : H →L[ℝ] ℝ := innerSL ℝ (r x)
  have hsub : Set.range Dr ⊆ L ⁻¹' {0} := by
    rintro _ ⟨v, rfl⟩
    exact inner_apply_eq_zero_of_isLocalMin_normSqLeastSquaresObj hmin hr v
  have hclosed : IsClosed (L ⁻¹' {0}) := isClosed_singleton.preimage L.continuous
  have hmem : r x ∈ L ⁻¹' {0} :=
    (closure_minimal hsub hclosed) (hdense (r x))
  have horth : ⟪r x, r x⟫ = 0 := hmem
  exact inner_self_eq_zero.mp horth

/-- If `x` is a local minimiser of `normSqLeastSquaresObj r` and `Dr : E →L[ℝ] H` is surjective,
then `x` is a genuine root (`r x = 0`). -/
theorem eq_zero_of_isLocalMin_normSqLeastSquaresObj_of_surjective [NormedSpace ℝ E]
    {r : E → H} {Dr : E →L[ℝ] H} {x : E}
    (hmin : IsLocalMin (normSqLeastSquaresObj r) x) (hr : HasFDerivAt r Dr x)
    (hsurj : Function.Surjective Dr) :
    r x = 0 :=
  eq_zero_of_isLocalMin_normSqLeastSquaresObj_of_denseRange hmin hr hsurj.denseRange

end HilbertSpaceCalculus

section CoordinateLeastSquaresCalculus

/-- Fréchet derivative of `rootToLeastSquaresObj r` on any normed space `E` when every coordinate
residual `x ↦ r x i` has Fréchet derivative `L i` at `x`. -/
theorem hasFDerivAt_rootToLeastSquaresObj {E m : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype m]
    {r : E → m → ℝ} {L : m → (E →L[ℝ] ℝ)} {x : E}
    (hr : ∀ i, HasFDerivAt (fun y ↦ r y i) (L i) x) :
    HasFDerivAt (rootToLeastSquaresObj r) (∑ i : m, (2 * r x i) • L i) x := by
  rw [rootToLeastSquaresObj_def]
  refine HasFDerivAt.fun_sum fun i _ ↦ ?_
  have hmul : HasFDerivAt (fun y ↦ r y i * r y i) (r x i • L i + r x i • L i) x :=
    (hr i).fun_mul (hr i)
  have hsq : (fun y ↦ (r y i) ^ 2) = fun y ↦ r y i * r y i := by
    ext y
    exact sq (r y i)
  have hlin : r x i • L i + r x i • L i = (2 * r x i) • L i := by
    rw [← add_smul, two_mul]
  rwa [← hsq, hlin] at hmul

/-- Differentiability of `rootToLeastSquaresObj r` at `x` from coordinatewise differentiability of
`r`. -/
theorem differentiableAt_rootToLeastSquaresObj {E m : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype m]
    {r : E → m → ℝ} {x : E} (hr : ∀ i, DifferentiableAt ℝ (fun y ↦ r y i) x) :
    DifferentiableAt ℝ (rootToLeastSquaresObj r) x :=
  (hasFDerivAt_rootToLeastSquaresObj fun i ↦ (hr i).hasFDerivAt).differentiableAt

/-- Global differentiability of `rootToLeastSquaresObj r` from coordinatewise differentiability of
`r`. -/
theorem differentiable_rootToLeastSquaresObj {E m : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype m]
    {r : E → m → ℝ} (hr : ∀ i, Differentiable ℝ (fun y ↦ r y i)) :
    Differentiable ℝ (rootToLeastSquaresObj r) :=
  fun x ↦ differentiableAt_rootToLeastSquaresObj fun i ↦ hr i x

/-- Coordinate gradient formula `∇(∑_i r_i(x)^2) = 2 J_r(x)ᵀ r(x)` for `rootToLeastSquaresObj r`
on `(n → ℝ) → (m → ℝ)`. -/
theorem coordGrad_rootToLeastSquaresObj {n m : Type*} [Finite n] [DecidableEq n] [Fintype m]
    {r : (n → ℝ) → (m → ℝ)} {x : n → ℝ}
    (hr : ∀ i, DifferentiableAt ℝ (fun y ↦ r y i) x) :
    AdjointSensitivity.coordGrad (rootToLeastSquaresObj r) x =
      2 • ((AdjointSensitivity.coordJacobian r x)ᵀ *ᵥ r x) := by
  cases nonempty_fintype n
  have hd := hasFDerivAt_rootToLeastSquaresObj fun i ↦ (hr i).hasFDerivAt
  ext j
  rw [AdjointSensitivity.coordGrad_apply, hd.fderiv, sum_apply,
    Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat, Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_apply, smul_eq_mul, Matrix.transpose_apply,
    AdjointSensitivity.coordJacobian_apply]
  ring

/-- Coordinate gradient formula for the composite fixed-point minimisation objective:
`∇(fixedPointToMinObj f)(x) = 2 (J_f(x) - I)ᵀ (f(x) - x)`. -/
theorem coordGrad_fixedPointToMinObj {n : Type*} [Fintype n] [DecidableEq n]
    {f : (n → ℝ) → (n → ℝ)} {x : n → ℝ} (hf : DifferentiableAt ℝ f x) :
    AdjointSensitivity.coordGrad (fixedPointToMinObj f) x =
      2 • ((AdjointSensitivity.coordJacobian f x - 1)ᵀ *ᵥ fixedPointToRootMap f x) := by
  have hf_root : DifferentiableAt ℝ (fixedPointToRootMap f) x :=
    differentiableAt_fixedPointToRootMap_iff.mpr hf
  have hr : ∀ i, DifferentiableAt ℝ (fun y ↦ fixedPointToRootMap f y i) x :=
    differentiableAt_pi.mp hf_root
  rw [fixedPointToMinObj_def, coordGrad_rootToLeastSquaresObj hr,
    coordJacobian_fixedPointToRootMap hf]

/-- First-order stationarity of `rootToLeastSquaresObj r` at a local minimiser: the coordinate
gradient vanishes. -/
theorem coordGrad_rootToLeastSquaresObj_eq_zero_of_isLocalMin
    {n m : Type*} [Finite n] [DecidableEq n] [Fintype m]
    {r : (n → ℝ) → (m → ℝ)} {x : n → ℝ}
    (hmin : IsLocalMin (rootToLeastSquaresObj r) x)
    (hr : ∀ i, DifferentiableAt ℝ (fun y ↦ r y i) x) :
    AdjointSensitivity.coordGrad (rootToLeastSquaresObj r) x = 0 := by
  cases nonempty_fintype n
  have hd := hasFDerivAt_rootToLeastSquaresObj fun i ↦ (hr i).hasFDerivAt
  have hzero := hmin.hasFDerivAt_eq_zero hd
  ext j
  rw [AdjointSensitivity.coordGrad_apply, hd.fderiv, hzero, zero_apply, Pi.zero_apply]

/-- Normal-equation stationarity `(coordJacobian r x)ᵀ *ᵥ r x = 0` at any local minimiser of
`rootToLeastSquaresObj r`. -/
theorem mulVec_transpose_coordJacobian_eq_zero_of_isLocalMin
    {n m : Type*} [Finite n] [DecidableEq n] [Fintype m]
    {r : (n → ℝ) → (m → ℝ)} {x : n → ℝ}
    (hmin : IsLocalMin (rootToLeastSquaresObj r) x)
    (hr : ∀ i, DifferentiableAt ℝ (fun y ↦ r y i) x) :
    (AdjointSensitivity.coordJacobian r x)ᵀ *ᵥ r x = 0 := by
  have hgrad := coordGrad_rootToLeastSquaresObj_eq_zero_of_isLocalMin hmin hr
  rw [coordGrad_rootToLeastSquaresObj hr] at hgrad
  exact (nsmul_eq_zero_iff_right (by norm_num : (2 : ℕ) ≠ 0)).mp hgrad

/-- **Local-Minimiser-to-Root Theorem**: if `x` is a local minimiser of `rootToLeastSquaresObj r`,
`r` is coordinatewise differentiable at `x`, and `(coordJacobian r x)ᵀ` has trivial kernel, then
`x` is a genuine root (`r x = 0`). -/
theorem eq_zero_of_isLocalMin_rootToLeastSquaresObj_of_injective
    {n m : Type*} [Finite n] [DecidableEq n] [Fintype m]
    {r : (n → ℝ) → (m → ℝ)} {x : n → ℝ}
    (hmin : IsLocalMin (rootToLeastSquaresObj r) x)
    (hr : ∀ i, DifferentiableAt ℝ (fun y ↦ r y i) x)
    (hinj : Function.Injective (AdjointSensitivity.coordJacobian r x)ᵀ.mulVecLin) :
    r x = 0 := by
  apply hinj
  rw [Matrix.mulVecLin_apply, map_zero]
  exact mulVec_transpose_coordJacobian_eq_zero_of_isLocalMin hmin hr

/-- Square-system corollary: at any local minimiser of `rootToLeastSquaresObj r` for
`r : (n → ℝ) → (n → ℝ)` with nonsingular Jacobian determinant, `r x = 0`. -/
theorem eq_zero_of_isLocalMin_rootToLeastSquaresObj_of_isUnit_det
    {n : Type*} [Fintype n] [DecidableEq n] {r : (n → ℝ) → (n → ℝ)} {x : n → ℝ}
    (hmin : IsLocalMin (rootToLeastSquaresObj r) x)
    (hr : ∀ i, DifferentiableAt ℝ (fun y ↦ r y i) x)
    (hdet : IsUnit (AdjointSensitivity.coordJacobian r x).det) :
    r x = 0 := by
  refine eq_zero_of_isLocalMin_rootToLeastSquaresObj_of_injective hmin hr ?_
  have hdetT : IsUnit (AdjointSensitivity.coordJacobian r x)ᵀ.det := by
    rwa [Matrix.det_transpose]
  intro v w hvw
  have hmv : (AdjointSensitivity.coordJacobian r x)ᵀ *ᵥ v =
      (AdjointSensitivity.coordJacobian r x)ᵀ *ᵥ w := hvw
  calc
    v = 1 *ᵥ v := (Matrix.one_mulVec v).symm
    _ = ((AdjointSensitivity.coordJacobian r x)ᵀ⁻¹ *
          (AdjointSensitivity.coordJacobian r x)ᵀ) *ᵥ v := by
        rw [Matrix.nonsing_inv_mul _ hdetT]
    _ = (AdjointSensitivity.coordJacobian r x)ᵀ⁻¹ *ᵥ
          ((AdjointSensitivity.coordJacobian r x)ᵀ *ᵥ v) :=
        (Matrix.mulVec_mulVec _ _ _).symm
    _ = (AdjointSensitivity.coordJacobian r x)ᵀ⁻¹ *ᵥ
          ((AdjointSensitivity.coordJacobian r x)ᵀ *ᵥ w) := by
        rw [hmv]
    _ = ((AdjointSensitivity.coordJacobian r x)ᵀ⁻¹ *
          (AdjointSensitivity.coordJacobian r x)ᵀ) *ᵥ w :=
        Matrix.mulVec_mulVec _ _ _
    _ = 1 *ᵥ w := by rw [Matrix.nonsing_inv_mul _ hdetT]
    _ = w := Matrix.one_mulVec w

/-- Fixed-point corollary: if `x` is a local minimiser of `fixedPointToMinObj f`, `f` is
differentiable at `x`, and `coordJacobian f x - 1` has invertible determinant, then `x` is a
fixed point of `f`. -/
theorem isFixedPt_of_isLocalMin_fixedPointToMinObj_of_isUnit_det
    {n : Type*} [Fintype n] [DecidableEq n] {f : (n → ℝ) → (n → ℝ)} {x : n → ℝ}
    (hmin : IsLocalMin (fixedPointToMinObj f) x)
    (hf : DifferentiableAt ℝ f x)
    (hdet : IsUnit (AdjointSensitivity.coordJacobian f x - 1).det) :
    Function.IsFixedPt f x := by
  have hf_root : DifferentiableAt ℝ (fixedPointToRootMap f) x :=
    differentiableAt_fixedPointToRootMap_iff.mpr hf
  have hr : ∀ i, DifferentiableAt ℝ (fun y ↦ fixedPointToRootMap f y i) x :=
    differentiableAt_pi.mp hf_root
  have hdet' : IsUnit (AdjointSensitivity.coordJacobian (fixedPointToRootMap f) x).det := by
    rwa [coordJacobian_fixedPointToRootMap hf]
  exact (fixedPointToRootMap_eq_zero_iff f x).mp
    (eq_zero_of_isLocalMin_rootToLeastSquaresObj_of_isUnit_det hmin hr hdet')

end CoordinateLeastSquaresCalculus

/-! ### 4. Spurious-Local-Minimum Sharpness & Contraction Fixed-Point Witnesses -/

section SpuriousWitness

/-- Smooth residual map `x ↦ ![x 0 ^ 2 + 1, x 1]` on `Fin 2 → ℝ` admitting no roots and attaining
a spurious global and local least-squares minimum at `0` with singular Jacobian. -/
noncomputable def spuriousResidual (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![x 0 ^ 2 + 1, x 1]

lemma spuriousResidual_def (x : Fin 2 → ℝ) :
    spuriousResidual x = ![x 0 ^ 2 + 1, x 1] := rfl

@[simp, grind =] lemma spuriousResidual_apply_zero (x : Fin 2 → ℝ) :
    spuriousResidual x 0 = x 0 ^ 2 + 1 := rfl

@[simp, grind =] lemma spuriousResidual_apply_one (x : Fin 2 → ℝ) :
    spuriousResidual x 1 = x 1 := rfl

/-- `spuriousResidual` is globally `ℝ`-differentiable on `Fin 2 → ℝ`. -/
theorem differentiable_spuriousResidual : Differentiable ℝ spuriousResidual := by
  rw [differentiable_pi]
  refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · have hfn : (fun x : Fin 2 → ℝ ↦ spuriousResidual x 0) = fun x ↦ x 0 * x 0 + 1 := by
      ext x
      rw [spuriousResidual_apply_zero, sq]
    rw [hfn]
    exact ((differentiable_apply (0 : Fin 2)).fun_mul (differentiable_apply (0 : Fin 2))).fun_add
      (differentiable_const (1 : ℝ))
  · exact differentiable_apply (1 : Fin 2)

/-- `spuriousResidual` has no root anywhere on `Fin 2 → ℝ`. -/
theorem spuriousResidual_ne_zero (x : Fin 2 → ℝ) : spuriousResidual x ≠ 0 := by
  intro h
  have h0 : spuriousResidual x 0 = 0 := congr_fun h 0
  rw [spuriousResidual_apply_zero] at h0
  linarith [sq_nonneg (x 0)]

/-- At the origin `0 : Fin 2 → ℝ`, `spuriousResidual 0 ≠ 0`. -/
theorem spuriousResidual_zero_ne_zero : spuriousResidual 0 ≠ 0 :=
  spuriousResidual_ne_zero 0

/-- `0 : Fin 2 → ℝ` is a global minimiser of `rootToLeastSquaresObj spuriousResidual` on
`Set.univ`. -/
theorem isMinOn_univ_rootToLeastSquaresObj_spuriousResidual :
    IsMinOn (rootToLeastSquaresObj spuriousResidual) Set.univ 0 := by
  intro x _
  change rootToLeastSquaresObj spuriousResidual 0 ≤ rootToLeastSquaresObj spuriousResidual x
  rw [rootToLeastSquaresObj_apply, rootToLeastSquaresObj_apply, Fin.sum_univ_two, Fin.sum_univ_two,
    spuriousResidual_apply_zero, spuriousResidual_apply_one,
    spuriousResidual_apply_zero, spuriousResidual_apply_one]
  simp only [Pi.zero_apply]
  nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]

/-- `0 : Fin 2 → ℝ` is a local minimiser of `rootToLeastSquaresObj spuriousResidual`. -/
theorem isLocalMin_rootToLeastSquaresObj_spuriousResidual :
    IsLocalMin (rootToLeastSquaresObj spuriousResidual) 0 :=
  isMinOn_univ_rootToLeastSquaresObj_spuriousResidual.isLocalMin Filter.univ_mem

/-- At the spurious minimiser `0 : Fin 2 → ℝ`, the Jacobian of `spuriousResidual` has determinant
zero, demonstrating sharpness of the nonsingularity hypothesis in
`eq_zero_of_isLocalMin_rootToLeastSquaresObj_of_isUnit_det`. -/
theorem det_coordJacobian_spuriousResidual_zero :
    (AdjointSensitivity.coordJacobian spuriousResidual 0).det = 0 := by
  have hd0 : HasFDerivAt (fun z : Fin 2 → ℝ ↦ spuriousResidual z 0)
      (0 : (Fin 2 → ℝ) →L[ℝ] ℝ) 0 := by
    have hp : HasFDerivAt (fun z : Fin 2 → ℝ ↦ z 0) (ContinuousLinearMap.proj (R := ℝ) 0) 0 :=
      hasFDerivAt_apply (0 : Fin 2) 0
    have hmul : HasFDerivAt (fun z : Fin 2 → ℝ ↦ z 0 * z 0 + 1)
        (((0 : Fin 2 → ℝ) 0 • ContinuousLinearMap.proj (R := ℝ) 0 +
          (0 : Fin 2 → ℝ) 0 • ContinuousLinearMap.proj (R := ℝ) 0) + 0) 0 :=
      (hp.fun_mul hp).fun_add (hasFDerivAt_const (1 : ℝ) 0)
    have hfn : (fun z : Fin 2 → ℝ ↦ spuriousResidual z 0) = fun z ↦ z 0 * z 0 + 1 := by
      ext z
      rw [spuriousResidual_apply_zero, sq]
    rw [hfn]
    simpa using hmul
  rw [Matrix.det_fin_two, AdjointSensitivity.coordJacobian_apply,
    AdjointSensitivity.coordJacobian_apply (i := 0) (j := 1), hd0.fderiv]
  simp

/-- Bundled sharpness witness: there exists a globally differentiable residual map on `Fin 2 → ℝ`
whose least-squares objective attains both a global and local minimum at `0`, yet `0` is not a
root and the Jacobian at `0` is singular. -/
theorem exists_spurious_localMin_rootToLeastSquaresObj :
    ∃ r : (Fin 2 → ℝ) → (Fin 2 → ℝ),
      Differentiable ℝ r ∧
      IsMinOn (rootToLeastSquaresObj r) Set.univ 0 ∧
      IsLocalMin (rootToLeastSquaresObj r) 0 ∧
      r 0 ≠ 0 ∧
      (AdjointSensitivity.coordJacobian r 0).det = 0 :=
  ⟨spuriousResidual, differentiable_spuriousResidual,
    isMinOn_univ_rootToLeastSquaresObj_spuriousResidual,
    isLocalMin_rootToLeastSquaresObj_spuriousResidual,
    spuriousResidual_zero_ne_zero,
    det_coordJacobian_spuriousResidual_zero⟩

end SpuriousWitness

section ContractionFixedPointWitness

/-- Coupled affine contraction on `Fin 2 → ℝ` with Lipschitz constant `1 / 2` in the sup-norm and
unique fixed point `![2, 1]`. -/
noncomputable def contractionMapFin2 (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![(1 / 4 : ℝ) * x 0 + (1 / 4 : ℝ) * x 1 + 5 / 4, (1 / 2 : ℝ) * x 1 + 1 / 2]

/-- Explicit fixed point `![2, 1]` of `contractionMapFin2`. -/
noncomputable def contractionFixedPtFin2 : Fin 2 → ℝ :=
  ![2, 1]

lemma contractionMapFin2_def (x : Fin 2 → ℝ) :
    contractionMapFin2 x =
      ![(1 / 4 : ℝ) * x 0 + (1 / 4 : ℝ) * x 1 + 5 / 4, (1 / 2 : ℝ) * x 1 + 1 / 2] := rfl

@[simp, grind =] lemma contractionMapFin2_apply_zero (x : Fin 2 → ℝ) :
    contractionMapFin2 x 0 = (1 / 4 : ℝ) * x 0 + (1 / 4 : ℝ) * x 1 + 5 / 4 := rfl

@[simp, grind =] lemma contractionMapFin2_apply_one (x : Fin 2 → ℝ) :
    contractionMapFin2 x 1 = (1 / 2 : ℝ) * x 1 + 1 / 2 := rfl

lemma contractionFixedPtFin2_def :
    contractionFixedPtFin2 = ![2, 1] := rfl

@[simp, grind =] lemma contractionFixedPtFin2_apply_zero :
    contractionFixedPtFin2 0 = 2 := rfl

@[simp, grind =] lemma contractionFixedPtFin2_apply_one :
    contractionFixedPtFin2 1 = 1 := rfl

/-- `contractionMapFin2` is a `1 / 2`-contraction on `Fin 2 → ℝ`. -/
theorem contractingWith_contractionMapFin2 :
    ContractingWith (1 / 2) contractionMapFin2 := by
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  rw [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat,
    dist_pi_le_iff (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) * dist x y)]
  refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · have h0 : dist (x 0) (y 0) ≤ dist x y := dist_le_pi_dist x y 0
    have h1 : dist (x 1) (y 1) ≤ dist x y := dist_le_pi_dist x y 1
    rw [Real.dist_eq, contractionMapFin2_apply_zero, contractionMapFin2_apply_zero]
    rw [Real.dist_eq] at h0 h1
    have htri :
        |((1 / 4 : ℝ) * x 0 + (1 / 4 : ℝ) * x 1 + 5 / 4) -
            ((1 / 4 : ℝ) * y 0 + (1 / 4 : ℝ) * y 1 + 5 / 4)| ≤
          (1 / 4 : ℝ) * |x 0 - y 0| + (1 / 4 : ℝ) * |x 1 - y 1| := by
      have heq :
          ((1 / 4 : ℝ) * x 0 + (1 / 4 : ℝ) * x 1 + 5 / 4) -
            ((1 / 4 : ℝ) * y 0 + (1 / 4 : ℝ) * y 1 + 5 / 4) =
            (1 / 4 : ℝ) * (x 0 - y 0) + (1 / 4 : ℝ) * (x 1 - y 1) := by ring
      rw [heq]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    linarith
  · have h1 : dist (x 1) (y 1) ≤ dist x y := dist_le_pi_dist x y 1
    rw [Real.dist_eq, contractionMapFin2_apply_one, contractionMapFin2_apply_one]
    rw [Real.dist_eq] at h1
    have heq :
        ((1 / 2 : ℝ) * x 1 + 1 / 2) - ((1 / 2 : ℝ) * y 1 + 1 / 2) =
          (1 / 2 : ℝ) * (x 1 - y 1) := by ring
    rw [heq, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    linarith

/-- `contractionMapFin2` is globally `ℝ`-differentiable on `Fin 2 → ℝ`. -/
theorem differentiable_contractionMapFin2 : Differentiable ℝ contractionMapFin2 := by
  rw [differentiable_pi]
  refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · exact (((differentiable_apply (0 : Fin 2)).const_mul (1 / 4 : ℝ)).fun_add
      ((differentiable_apply (1 : Fin 2)).const_mul (1 / 4 : ℝ))).fun_add
      (differentiable_const (5 / 4 : ℝ))
  · exact ((differentiable_apply (1 : Fin 2)).const_mul (1 / 2 : ℝ)).fun_add
      (differentiable_const (1 / 2 : ℝ))

/-- `contractionFixedPtFin2 = ![2, 1]` is the unique fixed point of `contractionMapFin2`. -/
theorem isFixedPt_contractionMapFin2_iff (x : Fin 2 → ℝ) :
    Function.IsFixedPt contractionMapFin2 x ↔ x = contractionFixedPtFin2 := by
  refine ⟨fun h ↦ ?_, fun hx ↦ ?_⟩
  · have h0 : contractionMapFin2 x 0 = x 0 := congr_fun h 0
    have h1 : contractionMapFin2 x 1 = x 1 := congr_fun h 1
    rw [contractionMapFin2_apply_zero] at h0
    rw [contractionMapFin2_apply_one] at h1
    ext i
    revert i
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · rw [contractionFixedPtFin2_apply_zero]; linarith
    · rw [contractionFixedPtFin2_apply_one]; linarith
  · subst hx
    change contractionMapFin2 contractionFixedPtFin2 = contractionFixedPtFin2
    ext i
    revert i
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · norm_num [contractionMapFin2_apply_zero, contractionFixedPtFin2_apply_zero,
        contractionFixedPtFin2_apply_one]
    · norm_num [contractionMapFin2_apply_one, contractionFixedPtFin2_apply_one]

/-- At every point `x : Fin 2 → ℝ`, `coordJacobian contractionMapFin2 x - 1` has nonzero
determinant `3 / 8` and is therefore invertible. -/
theorem isUnit_det_coordJacobian_contractionMapFin2_sub_one (x : Fin 2 → ℝ) :
    IsUnit (AdjointSensitivity.coordJacobian contractionMapFin2 x - 1).det := by
  have hd0 : HasFDerivAt (fun z : Fin 2 → ℝ ↦ contractionMapFin2 z 0)
      ((1 / 4 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2) +
        (1 / 4 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2) + 0) x :=
    (((hasFDerivAt_apply (0 : Fin 2) x).const_mul (1 / 4 : ℝ)).fun_add
      ((hasFDerivAt_apply (1 : Fin 2) x).const_mul (1 / 4 : ℝ))).fun_add
      (hasFDerivAt_const (5 / 4 : ℝ) x)
  have hd1 : HasFDerivAt (fun z : Fin 2 → ℝ ↦ contractionMapFin2 z 1)
      ((1 / 2 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2) + 0) x :=
    ((hasFDerivAt_apply (1 : Fin 2) x).const_mul (1 / 2 : ℝ)).fun_add
      (hasFDerivAt_const (1 / 2 : ℝ) x)
  rw [isUnit_iff_ne_zero, Matrix.det_fin_two]
  simp only [Matrix.sub_apply, AdjointSensitivity.coordJacobian_apply, hd0.fderiv, hd1.fderiv,
    Matrix.one_apply, add_apply, smul_apply, zero_apply, ContinuousLinearMap.proj_apply,
    Pi.single_apply, smul_eq_mul]
  norm_num

/-- Global minimisation of `fixedPointToMinObj contractionMapFin2` uniquely recovers
`contractionFixedPtFin2 = ![2, 1]`. -/
theorem isMinOn_univ_fixedPointToMinObj_contractionMapFin2_iff (x : Fin 2 → ℝ) :
    IsMinOn (fixedPointToMinObj contractionMapFin2) Set.univ x ↔ x = contractionFixedPtFin2 := by
  have hfp : ∃ x₀, Function.IsFixedPt contractionMapFin2 x₀ :=
    ⟨contractionFixedPtFin2, (isFixedPt_contractionMapFin2_iff contractionFixedPtFin2).mpr rfl⟩
  rw [isMinOn_univ_fixedPointToMinObj_iff_isFixedPt hfp, isFixedPt_contractionMapFin2_iff]

/-- Even local minimisation of `fixedPointToMinObj contractionMapFin2` uniquely recovers
`contractionFixedPtFin2 = ![2, 1]`, with zero spurious local minima. -/
theorem isLocalMin_fixedPointToMinObj_contractionMapFin2_iff (x : Fin 2 → ℝ) :
    IsLocalMin (fixedPointToMinObj contractionMapFin2) x ↔ x = contractionFixedPtFin2 := by
  refine ⟨fun hmin ↦ ?_, fun hx ↦ ?_⟩
  · have hfp := isFixedPt_of_isLocalMin_fixedPointToMinObj_of_isUnit_det hmin
      (differentiable_contractionMapFin2 x)
      (isUnit_det_coordJacobian_contractionMapFin2_sub_one x)
    exact (isFixedPt_contractionMapFin2_iff x).mp hfp
  · exact ((isMinOn_univ_fixedPointToMinObj_contractionMapFin2_iff x).mpr hx).isLocalMin
      Filter.univ_mem

end ContractionFixedPointWitness

end Papers.arxiv_2402_09983
