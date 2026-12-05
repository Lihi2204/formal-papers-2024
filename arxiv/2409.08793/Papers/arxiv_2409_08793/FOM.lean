module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toby van Gastelen, Wouter Edeling, Benjamin
   Sanderse, "Modeling Advection-Dominated Flows with Space-Local Reduced-Order Models",
   arXiv:2409.08793, https://arxiv.org/abs/2409.08793. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Full-Order Model: 1D Linear Advection and Energy Conservation

Formalization of Section 2 ("Full-order model") of Toby van Gastelen, Wouter Edeling, and
Benjamin Sanderse, *Modeling Advection-Dominated Flows with Space-Local Reduced-Order Models*
(`arXiv:2409.08793`), establishing continuous and semi-discrete energy conservation and closed-form
matrix-exponential initial-value solvability for the one-dimensional linear advection equation with
periodic boundary conditions:

1. **Continuous advection equation and energy conservation**:
   The spatial $L^2([0, L])$ inner product `continuousInner`, continuous energy
   `continuousEnergy`, integration-by-parts identities, differentiation under the interval integral
   for `continuousEnergy`, the classical periodic advection predicate `IsPeriodicAdvectionSol`,
   continuous energy conservation (`hasDerivAt_continuousEnergy_advection`,
   `continuousEnergy_advection_eq`), and general $C^1$ periodic traveling waves.
2. **Periodic central finite-difference discretization**:
   Uniform grid spacing `gridSpacing`, the periodic central difference operator
   `centralDiffMatrix` on `ZMod N`, its stencil action `centralDiffMatrix_mulVec`, exact
   skew-symmetry `centralDiffMatrix_transpose`, and the vanishing quadratic-form identity
   `skewSymm_dotProduct_mulVec_self` for arbitrary real skew-symmetric matrices.
3. **Semi-discrete FOM, matrix-exponential IVP solvability, and discrete energy conservation**:
   Weighted discrete energy `discreteEnergy`, the semi-discrete ODE predicate `IsFOMSolution`,
   closed-form matrix-exponential trajectories `matrixExpSol` and `fomExpSol` with global IVP
   existence and uniqueness (`hasDerivAt_matrixExpSol`, `eq_matrixExpSol_of_hasDerivAt`,
   `existsUnique_hasDerivAt_mulVec`, `isFOMSolution_fomExpSol`, `isFOMSolution_eq_fomExpSol`,
   `existsUnique_isFOMSolution`), discrete energy conservation
   (`hasDerivAt_discreteEnergy_of_skewSymm`, `discreteEnergy_conserved_of_skewSymm`),
   specializations to `centralDiffMatrix`, and discharged closed-form energy conservation
   (`discreteEnergy_fomExpSol_conserved`, `discreteEnergy_fomExpSol_centralDiff_conserved`).
4. **Non-vacuity witnesses**:
   An explicit periodic traveling sine-wave solution of the continuous PDE with positive energy
   $\pi / 2$, nontriviality of `centralDiffMatrix 4 h`, and an exact non-constant periodic Fourier
   mode solving the `N = 4` semi-discrete FOM with positive conserved discrete energy `h`.

## Main declarations

* `Papers.arxiv_2409_08793.continuousInner`, `Papers.arxiv_2409_08793.continuousEnergy`,
  `Papers.arxiv_2409_08793.continuousInner_deriv_skew`,
  `Papers.arxiv_2409_08793.continuousInner_self_deriv_eq_zero`,
  `Papers.arxiv_2409_08793.hasDerivAt_continuousEnergy`,
  `Papers.arxiv_2409_08793.hasDerivAt_continuousEnergy_of_pde`,
  `Papers.arxiv_2409_08793.IsPeriodicAdvectionSol`,
  `Papers.arxiv_2409_08793.hasDerivAt_continuousEnergy_advection`,
  `Papers.arxiv_2409_08793.continuousEnergy_advection_eq`,
  `Papers.arxiv_2409_08793.isPeriodicAdvectionSol_travelingWave`.
* `Papers.arxiv_2409_08793.gridSpacing`,
  `Papers.arxiv_2409_08793.centralDiffMatrix`,
  `Papers.arxiv_2409_08793.centralDiffMatrix_mulVec`,
  `Papers.arxiv_2409_08793.centralDiffMatrix_transpose`,
  `Papers.arxiv_2409_08793.skewSymm_dotProduct_mulVec_self`.
* `Papers.arxiv_2409_08793.discreteEnergy`,
  `Papers.arxiv_2409_08793.IsFOMSolution`,
  `Papers.arxiv_2409_08793.matrixExpSol`,
  `Papers.arxiv_2409_08793.matrixExpSol_zero`,
  `Papers.arxiv_2409_08793.hasDerivAt_matrixExpSol`,
  `Papers.arxiv_2409_08793.eq_matrixExpSol_of_hasDerivAt`,
  `Papers.arxiv_2409_08793.existsUnique_hasDerivAt_mulVec`,
  `Papers.arxiv_2409_08793.fomExpSol`,
  `Papers.arxiv_2409_08793.fomExpSol_zero`,
  `Papers.arxiv_2409_08793.isFOMSolution_fomExpSol`,
  `Papers.arxiv_2409_08793.isFOMSolution_eq_fomExpSol`,
  `Papers.arxiv_2409_08793.existsUnique_isFOMSolution`,
  `Papers.arxiv_2409_08793.hasDerivAt_discreteEnergy`,
  `Papers.arxiv_2409_08793.hasDerivAt_discreteEnergy_of_skewSymm`,
  `Papers.arxiv_2409_08793.discreteEnergy_conserved_of_skewSymm`,
  `Papers.arxiv_2409_08793.hasDerivAt_discreteEnergy_centralDiff`,
  `Papers.arxiv_2409_08793.discreteEnergy_conserved_centralDiff`,
  `Papers.arxiv_2409_08793.discreteEnergy_fomExpSol_conserved`,
  `Papers.arxiv_2409_08793.discreteEnergy_fomExpSol_centralDiff_conserved`.

## Source correspondence

* `main.tex`, Section  (lines 273–322):
  * `\eqref{eq:advection_equation}`: `IsPeriodicAdvectionSol`.
  * `\eqref{eq:energy}`: `continuousInner`, `continuousEnergy`.
  * `\eqref{eq:energy_conservation}`: `continuousInner_deriv_skew`,
    `hasDerivAt_continuousEnergy_of_pde`, `hasDerivAt_continuousEnergy_advection`,
    `continuousEnergy_advection_eq`.
  * `\eqref{eq:stencil}`–`\eqref{eq:semi-discrete}`: `gridSpacing`, `centralDiffMatrix`,
    `centralDiffMatrix_mulVec`, `centralDiffMatrix_transpose`, `IsFOMSolution`, `matrixExpSol`,
    `fomExpSol`, `isFOMSolution_fomExpSol`, `existsUnique_isFOMSolution`.
  * `\eqref{eq:discr_E_conservation}`: `discreteEnergy`, `hasDerivAt_discreteEnergy`,
    `hasDerivAt_discreteEnergy_of_skewSymm`, `discreteEnergy_conserved_of_skewSymm`,
    `hasDerivAt_discreteEnergy_centralDiff`, `discreteEnergy_conserved_centralDiff`,
    `discreteEnergy_fomExpSol_conserved`, `discreteEnergy_fomExpSol_centralDiff_conserved`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_08793

open Matrix MeasureTheory
open scoped Topology Matrix

/-! ### 1. Continuous 1D Linear Advection Equation and Energy Conservation -/

section ContinuousAdvection

/-- The $L^2([0, L])$ spatial inner product `(a, b) := ∫ x in (0 : ℝ)..L, a x * b x`. -/
noncomputable def continuousInner (L : ℝ) (a b : ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..L, a x * b x

/-- Definitional expansion of `continuousInner`. -/
theorem continuousInner_def (L : ℝ) (a b : ℝ → ℝ) :
    continuousInner L a b = ∫ x in (0 : ℝ)..L, a x * b x :=
  rfl

@[simp]
theorem continuousInner_zero_length (a b : ℝ → ℝ) : continuousInner 0 a b = 0 := by
  simp [continuousInner]

@[simp]
theorem continuousInner_zero_left (L : ℝ) (b : ℝ → ℝ) :
    continuousInner L (fun _ ↦ 0) b = 0 := by
  simp [continuousInner]

@[simp]
theorem continuousInner_zero_right (L : ℝ) (a : ℝ → ℝ) :
    continuousInner L a (fun _ ↦ 0) = 0 := by
  simp [continuousInner]

/-- Symmetry of the continuous spatial inner product `continuousInner`. -/
theorem continuousInner_comm (L : ℝ) (a b : ℝ → ℝ) :
    continuousInner L a b = continuousInner L b a := by
  simp only [continuousInner_def, mul_comm]

/-- Nonnegativity of `continuousInner L a a` on `[0, L]` when `0 ≤ L`. -/
theorem continuousInner_nonneg {L : ℝ} (hL : 0 ≤ L) (a : ℝ → ℝ) :
    0 ≤ continuousInner L a a := by
  rw [continuousInner_def]
  exact intervalIntegral.integral_nonneg hL fun x _ ↦ mul_self_nonneg (a x)

/-- Integration by parts for `continuousInner`:
`(a, b') = (a(L) b(L) - a(0) b(0)) - (a', b)`. -/
theorem continuousInner_deriv_eq_sub {L : ℝ} {a a' b b' : ℝ → ℝ}
    (ha : ∀ x ∈ Set.uIcc 0 L, HasDerivAt a (a' x) x)
    (hb : ∀ x ∈ Set.uIcc 0 L, HasDerivAt b (b' x) x)
    (ha' : IntervalIntegrable a' volume 0 L)
    (hb' : IntervalIntegrable b' volume 0 L) :
    continuousInner L a b' = (a L * b L - a 0 * b 0) - continuousInner L a' b := by
  simpa only [continuousInner_def] using
    intervalIntegral.integral_mul_deriv_eq_deriv_mul ha hb ha' hb'

/-- Periodic integration by parts: when `a L * b L = a 0 * b 0`, the boundary term cancels and
`(a, b') = -(a', b)`. -/
theorem continuousInner_deriv_skew {L : ℝ} {a a' b b' : ℝ → ℝ}
    (ha : ∀ x ∈ Set.uIcc 0 L, HasDerivAt a (a' x) x)
    (hb : ∀ x ∈ Set.uIcc 0 L, HasDerivAt b (b' x) x)
    (ha' : IntervalIntegrable a' volume 0 L)
    (hb' : IntervalIntegrable b' volume 0 L)
    (hbc : a L * b L = a 0 * b 0) :
    continuousInner L a b' = -continuousInner L a' b := by
  rw [continuousInner_deriv_eq_sub ha hb ha' hb', hbc, sub_self, zero_sub]

/-- A periodic differentiable function is orthogonal in `continuousInner` to its derivative:
`(a, a') = 0` when `a L = a 0`. -/
theorem continuousInner_self_deriv_eq_zero {L : ℝ} {a a' : ℝ → ℝ}
    (ha : ∀ x ∈ Set.uIcc 0 L, HasDerivAt a (a' x) x)
    (ha' : IntervalIntegrable a' volume 0 L)
    (hper : a L = a 0) :
    continuousInner L a a' = 0 := by
  have hskew : continuousInner L a a' = -continuousInner L a' a :=
    continuousInner_deriv_skew ha ha ha' ha' (by rw [hper])
  rw [continuousInner_comm L a' a] at hskew
  linarith

/-- Total continuous $L^2$ energy `E(t) := (1 / 2) * (u(·, t), u(·, t))` on `[0, L]`. -/
noncomputable def continuousEnergy (L : ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * continuousInner L (fun x ↦ u x t) (fun x ↦ u x t)

/-- Definitional expansion of `continuousEnergy`. -/
theorem continuousEnergy_def (L : ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ) :
    continuousEnergy L u t = (1 / 2 : ℝ) * continuousInner L (fun x ↦ u x t) (fun x ↦ u x t) :=
  rfl

@[simp]
theorem continuousEnergy_zero_length (u : ℝ → ℝ → ℝ) (t : ℝ) :
    continuousEnergy 0 u t = 0 := by
  simp [continuousEnergy]

@[simp]
theorem continuousEnergy_zero (L t : ℝ) :
    continuousEnergy L (fun _ _ ↦ 0) t = 0 := by
  simp [continuousEnergy]

/-- Nonnegativity of `continuousEnergy` on `[0, L]` when `0 ≤ L`. -/
theorem continuousEnergy_nonneg {L : ℝ} (hL : 0 ≤ L) (u : ℝ → ℝ → ℝ) (t : ℝ) :
    0 ≤ continuousEnergy L u t :=
  mul_nonneg (by positivity) (continuousInner_nonneg hL _)

/-- Differentiation under the interval integral for `continuousEnergy`:
under joint continuity of `u` and its time derivative `ut` on `U ×ˢ Set.uIcc 0 L`,
`dE/dt (t₀) = (u(·, t₀), ut(·, t₀))`. -/
theorem hasDerivAt_continuousEnergy {L t₀ : ℝ} {U : Set ℝ} {u ut : ℝ → ℝ → ℝ}
    (hU : U ∈ 𝓝 t₀)
    (hu_cont : ContinuousOn (fun p : ℝ × ℝ ↦ u p.2 p.1) (U ×ˢ Set.uIcc 0 L))
    (hut_deriv : ∀ t ∈ U, ∀ x ∈ Set.uIcc 0 L, HasDerivAt (fun s ↦ u x s) (ut x t) t)
    (hut_cont : ContinuousOn (fun p : ℝ × ℝ ↦ ut p.2 p.1) (U ×ˢ Set.uIcc 0 L)) :
    HasDerivAt (continuousEnergy L u)
      (continuousInner L (fun x ↦ u x t₀) (fun x ↦ ut x t₀)) t₀ := by
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hU
  let s : Set ℝ := Metric.ball t₀ δ
  have hs_nhds : s ∈ 𝓝 t₀ := Metric.ball_mem_nhds t₀ hδ_pos
  have hs_sub : s ⊆ U := Metric.ball_subset_closedBall.trans hδ_sub
  let F : ℝ → ℝ → ℝ := fun t x ↦ u x t * u x t
  let F' : ℝ → ℝ → ℝ := fun t x ↦ 2 * u x t * ut x t
  have hF_cont_on : ∀ t ∈ U, ContinuousOn (F t) (Set.uIcc 0 L) := fun t ht ↦ by
    have hslice : ContinuousOn (fun x ↦ u x t) (Set.uIcc 0 L) :=
      hu_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        fun x hx ↦ ⟨ht, hx⟩
    exact hslice.mul hslice
  have hF'_cont_on : ContinuousOn (fun p : ℝ × ℝ ↦ F' p.1 p.2) (U ×ˢ Set.uIcc 0 L) :=
    ((continuousOn_const.mul hu_cont).mul hut_cont)
  have hF'_slice : ContinuousOn (F' t₀) (Set.uIcc 0 L) :=
    hF'_cont_on.comp (continuous_const.prodMk continuous_id).continuousOn
      fun x hx ↦ ⟨mem_of_mem_nhds hU, hx⟩
  have hF_meas : ∀ᶠ t in 𝓝 t₀, AEStronglyMeasurable (F t) (volume.restrict (Set.uIoc 0 L)) :=
    Filter.Eventually.mono hs_nhds fun t ht ↦
      ((hF_cont_on t (hs_sub ht)).mono Set.uIoc_subset_uIcc).aestronglyMeasurable
        measurableSet_uIoc
  have hF_int : IntervalIntegrable (F t₀) volume 0 L :=
    (hF_cont_on t₀ (mem_of_mem_nhds hU)).intervalIntegrable
  have hF'_meas : AEStronglyMeasurable (F' t₀) (volume.restrict (Set.uIoc 0 L)) :=
    (hF'_slice.mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
  let K : Set (ℝ × ℝ) := Metric.closedBall t₀ δ ×ˢ Set.uIcc 0 L
  have hK_compact : IsCompact K := IsCompact.prod (isCompact_closedBall t₀ δ) isCompact_uIcc
  have hK_sub : K ⊆ U ×ˢ Set.uIcc 0 L := Set.prod_mono hδ_sub Set.Subset.rfl
  obtain ⟨C, hC⟩ := hK_compact.bddAbove_image
    ((hF'_cont_on.mono hK_sub).norm)
  have h_bound : ∀ᵐ x ∂volume, x ∈ Set.uIoc 0 L → ∀ t ∈ s, ‖F' t x‖ ≤ C :=
    Filter.Eventually.of_forall fun x hx t ht ↦ by
      apply hC
      refine ⟨(t, x), ⟨Metric.ball_subset_closedBall ht, Set.uIoc_subset_uIcc hx⟩, rfl⟩
  have h_diff : ∀ᵐ x ∂volume, x ∈ Set.uIoc 0 L → ∀ t ∈ s, HasDerivAt (fun τ ↦ F τ x) (F' t x) t :=
    Filter.Eventually.of_forall fun x hx t ht ↦ by
      have hxu := hut_deriv t (hs_sub ht) x (Set.uIoc_subset_uIcc hx)
      have heq : ut x t * u x t + u x t * ut x t = F' t x := by simp only [F']; ring
      exact (hxu.fun_mul hxu).congr_deriv heq
  have hderiv_int := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    hs_nhds hF_meas hF_int hF'_meas h_bound intervalIntegrable_const h_diff).2
  have hval : (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..L, F' t₀ x =
      continuousInner L (fun x ↦ u x t₀) (fun x ↦ ut x t₀) := by
    rw [← intervalIntegral.integral_const_mul, continuousInner_def]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    simp only [F']
    ring
  rw [← hval]
  exact (hderiv_int.const_mul (1 / 2 : ℝ))

/-- Pointwise-PDE energy conservation for the 1D linear advection equation:
if `u` satisfies `∂_t u = -c * ∂_x u` on `[0, L]` at `t₀` with periodic boundary value
`u L t₀ = u 0 t₀` and continuous partial derivatives near `t₀`, then
`HasDerivAt (continuousEnergy L u) 0 t₀`. -/
theorem hasDerivAt_continuousEnergy_of_pde {L c t₀ : ℝ} {U : Set ℝ}
    {u ut : ℝ → ℝ → ℝ} {ux : ℝ → ℝ}
    (hU : U ∈ 𝓝 t₀)
    (hu_cont : ContinuousOn (fun p : ℝ × ℝ ↦ u p.2 p.1) (U ×ˢ Set.uIcc 0 L))
    (hut_deriv : ∀ t ∈ U, ∀ x ∈ Set.uIcc 0 L, HasDerivAt (fun s ↦ u x s) (ut x t) t)
    (hut_cont : ContinuousOn (fun p : ℝ × ℝ ↦ ut p.2 p.1) (U ×ˢ Set.uIcc 0 L))
    (hux_deriv : ∀ x ∈ Set.uIcc 0 L, HasDerivAt (fun y ↦ u y t₀) (ux x) x)
    (hux_int : IntervalIntegrable ux volume 0 L)
    (hpde : ∀ x ∈ Set.uIcc 0 L, ut x t₀ = -c * ux x)
    (hper : u L t₀ = u 0 t₀) :
    HasDerivAt (continuousEnergy L u) 0 t₀ := by
  have hE := hasDerivAt_continuousEnergy hU hu_cont hut_deriv hut_cont
  have hinner : continuousInner L (fun x ↦ u x t₀) (fun x ↦ ut x t₀) = 0 := by
    have hcongr : continuousInner L (fun x ↦ u x t₀) (fun x ↦ ut x t₀) =
        -c * continuousInner L (fun x ↦ u x t₀) ux := by
      rw [continuousInner_def, continuousInner_def, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [hpde x hx]
      ring
    rw [hcongr, continuousInner_self_deriv_eq_zero hux_deriv hux_int hper, mul_zero]
  rwa [hinner] at hE

/-- Predicate characterizing a classical $C^1$ spatially `L`-periodic solution `u : ℝ → ℝ → ℝ`
(`(x, t) ↦ u x t`) to the 1D linear advection equation `∂_t u = -c * ∂_x u` on `[0, L]`
with `0 < L`. -/
structure IsPeriodicAdvectionSol (L c : ℝ) (u : ℝ → ℝ → ℝ) : Prop where
  L_pos : 0 < L
  contDiff : ContDiff ℝ 1 (Function.uncurry u)
  periodic : ∀ x t : ℝ, u (x + L) t = u x t
  pde : ∀ x t : ℝ, deriv (fun s ↦ u x s) t = -c * deriv (fun y ↦ u y t) x

/-- Characterization of `IsPeriodicAdvectionSol` as a conjunction of its defining properties. -/
theorem isPeriodicAdvectionSol_iff (L c : ℝ) (u : ℝ → ℝ → ℝ) :
    IsPeriodicAdvectionSol L c u ↔
      0 < L ∧ ContDiff ℝ 1 (Function.uncurry u) ∧ (∀ x t : ℝ, u (x + L) t = u x t) ∧
        (∀ x t : ℝ, deriv (fun s ↦ u x s) t = -c * deriv (fun y ↦ u y t) x) :=
  ⟨fun h ↦ ⟨h.L_pos, h.contDiff, h.periodic, h.pde⟩,
   fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

private lemma hasDerivAt_time_of_contDiff {u : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ 1 (Function.uncurry u)) (x t : ℝ) :
    HasDerivAt (fun s ↦ u x s) ((fderiv ℝ (Function.uncurry u) (x, t)) (0, 1)) t := by
  have hdiff : HasFDerivAt (Function.uncurry u) (fderiv ℝ (Function.uncurry u) (x, t)) (x, t) :=
    (hu.differentiable one_ne_zero (x, t)).hasFDerivAt
  have hpath : HasDerivAt (fun s ↦ (x, s)) ((0 : ℝ), (1 : ℝ)) t :=
    (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
  simpa only [Function.comp_def, Function.uncurry_apply_pair] using hdiff.comp_hasDerivAt t hpath

private lemma hasDerivAt_space_of_contDiff {u : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ 1 (Function.uncurry u)) (x t : ℝ) :
    HasDerivAt (fun y ↦ u y t) ((fderiv ℝ (Function.uncurry u) (x, t)) (1, 0)) x := by
  have hdiff : HasFDerivAt (Function.uncurry u) (fderiv ℝ (Function.uncurry u) (x, t)) (x, t) :=
    (hu.differentiable one_ne_zero (x, t)).hasFDerivAt
  have hpath : HasDerivAt (fun y ↦ (y, t)) ((1 : ℝ), (0 : ℝ)) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x t)
  simpa only [Function.comp_def, Function.uncurry_apply_pair] using hdiff.comp_hasDerivAt x hpath

/-- Continuous energy conservation (differential form): for any classical $C^1$ periodic
advection solution `u`, the total energy `continuousEnergy L u` has zero time derivative at
every `t : ℝ`. -/
theorem hasDerivAt_continuousEnergy_advection {L c : ℝ} {u : ℝ → ℝ → ℝ}
    (hsol : IsPeriodicAdvectionSol L c u) (t : ℝ) :
    HasDerivAt (continuousEnergy L u) 0 t := by
  let ut : ℝ → ℝ → ℝ := fun x s ↦ (fderiv ℝ (Function.uncurry u) (x, s)) (0, 1)
  let ux : ℝ → ℝ := fun x ↦ (fderiv ℝ (Function.uncurry u) (x, t)) (1, 0)
  have hu_cont : Continuous (fun p : ℝ × ℝ ↦ u p.2 p.1) :=
    (hsol.contDiff.continuous).comp continuous_swap
  have hut_cont : Continuous (fun p : ℝ × ℝ ↦ ut p.2 p.1) :=
    ((hsol.contDiff.continuous_fderiv_apply one_ne_zero).comp
      (continuous_swap.prodMk continuous_const))
  have hux_cont : Continuous ux :=
    (hsol.contDiff.continuous_fderiv_apply one_ne_zero).comp
      ((continuous_id.prodMk continuous_const).prodMk continuous_const)
  refine hasDerivAt_continuousEnergy_of_pde (c := c) Filter.univ_mem hu_cont.continuousOn
    (fun s _ x _ ↦ hasDerivAt_time_of_contDiff hsol.contDiff x s)
    hut_cont.continuousOn
    (fun x _ ↦ hasDerivAt_space_of_contDiff hsol.contDiff x t)
    hux_cont.continuousOn.intervalIntegrable ?_ ?_
  · intro x _
    rw [← (hasDerivAt_time_of_contDiff hsol.contDiff x t).deriv,
      ← (hasDerivAt_space_of_contDiff hsol.contDiff x t).deriv]
    exact hsol.pde x t
  · simpa only [zero_add] using hsol.periodic 0 t

/-- Continuous energy conservation (integral form): for any classical $C^1$ periodic advection
solution `u`, `continuousEnergy L u t = continuousEnergy L u 0` for all `t : ℝ`. -/
theorem continuousEnergy_advection_eq {L c : ℝ} {u : ℝ → ℝ → ℝ}
    (hsol : IsPeriodicAdvectionSol L c u) (t : ℝ) :
    continuousEnergy L u t = continuousEnergy L u 0 := by
  have hdiff : Differentiable ℝ (continuousEnergy L u) := fun s ↦
    (hasDerivAt_continuousEnergy_advection hsol s).differentiableAt
  have hderiv : ∀ s : ℝ, deriv (continuousEnergy L u) s = 0 := fun s ↦
    (hasDerivAt_continuousEnergy_advection hsol s).deriv
  exact is_const_of_deriv_eq_zero hdiff hderiv t 0

/-- Continuous energy conservation expressed in terms of the initial condition `u(·, 0) = u₀`. -/
theorem continuousEnergy_advection_eq_init {L c : ℝ} {u : ℝ → ℝ → ℝ} {u₀ : ℝ → ℝ}
    (hsol : IsPeriodicAdvectionSol L c u) (hinit : ∀ x : ℝ, u x 0 = u₀ x) (t : ℝ) :
    continuousEnergy L u t = (1 / 2 : ℝ) * continuousInner L u₀ u₀ := by
  rw [continuousEnergy_advection_eq hsol t, continuousEnergy_def]
  simp_rw [hinit]

/-- Exact traveling-wave solutions: if `u₀ : ℝ → ℝ` is `C¹` and `L`-periodic (`0 < L`), then
`u x t := u₀ (x - c * t)` is a periodic solution to `∂_t u = -c * ∂_x u`. -/
theorem isPeriodicAdvectionSol_travelingWave {L c : ℝ} (hL : 0 < L) {u₀ : ℝ → ℝ}
    (hu₀ : ContDiff ℝ 1 u₀) (hper : ∀ x : ℝ, u₀ (x + L) = u₀ x) :
    IsPeriodicAdvectionSol L c (fun x t ↦ u₀ (x - c * t)) where
  L_pos := hL
  contDiff := by
    have hlin : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ p.1 - c * p.2) :=
      contDiff_fst.sub (contDiff_const.mul contDiff_snd)
    exact hu₀.comp hlin
  periodic x t := by
    have harg : x + L - c * t = (x - c * t) + L := by ring
    rw [harg, hper (x - c * t)]
  pde x t := by
    have hd := (hu₀.differentiable one_ne_zero (x - c * t)).hasDerivAt
    have ht : HasDerivAt (fun s ↦ u₀ (x - c * s)) (deriv u₀ (x - c * t) * (-c)) t := by
      have harg : HasDerivAt (fun s ↦ x - c * s) (-c) t := by
        simpa using ((hasDerivAt_id t).const_mul c).const_sub x
      exact hd.comp t harg
    have hx : HasDerivAt (fun y ↦ u₀ (y - c * t)) (deriv u₀ (x - c * t) * 1) x := by
      have harg : HasDerivAt (fun y ↦ y - c * t) 1 x :=
        (hasDerivAt_id x).sub_const (c * t)
      exact hd.comp x harg
    rw [ht.deriv, hx.deriv]
    ring

end ContinuousAdvection

/-! ### 2. Periodic 1D Central Finite-Difference Discretization -/

section CentralDifference

/-- Uniform grid spacing `h := L / N` on a domain of length `L` discretized with `N` points. -/
noncomputable def gridSpacing (L : ℝ) (N : ℕ) : ℝ := L / (N : ℝ)

/-- Definitional expansion of `gridSpacing`. -/
theorem gridSpacing_def (L : ℝ) (N : ℕ) : gridSpacing L N = L / (N : ℝ) := rfl

@[simp]
theorem gridSpacing_zero_length (N : ℕ) : gridSpacing 0 N = 0 := by
  simp [gridSpacing]

/-- Positivity of the uniform grid spacing `L / N` when `0 < L` and `[NeZero N]`. -/
theorem gridSpacing_pos {L : ℝ} (hL : 0 < L) (N : ℕ) [NeZero N] : 0 < gridSpacing L N :=
  div_pos hL (Nat.cast_pos.mpr (NeZero.pos N))

/-- Nonnegativity of `gridSpacing L N` whenever `0 ≤ L`. -/
theorem gridSpacing_nonneg {L : ℝ} (hL : 0 ≤ L) (N : ℕ) : 0 ≤ gridSpacing L N :=
  div_nonneg hL (Nat.cast_nonneg N)

/-- Periodic 1D central finite-difference matrix on `ZMod N` with grid spacing `h`:
`(D i j) = ((if j = i + 1 then 1 else 0) - (if j = i - 1 then 1 else 0)) / (2 * h)`.
Defined uniformly for all `N : ℕ` (collapsing to `0` for `N = 1, 2` where `i + 1 = i - 1`). -/
noncomputable def centralDiffMatrix (N : ℕ) (h : ℝ) : Matrix (ZMod N) (ZMod N) ℝ :=
  Matrix.of fun i j ↦
    ((if j = i + 1 then (1 : ℝ) else 0) - (if j = i - 1 then 1 else 0)) / (2 * h)

/-- Definitional expansion of `centralDiffMatrix`. -/
theorem centralDiffMatrix_def (N : ℕ) (h : ℝ) :
    centralDiffMatrix N h = Matrix.of fun i j ↦
      ((if j = i + 1 then (1 : ℝ) else 0) - (if j = i - 1 then 1 else 0)) / (2 * h) :=
  rfl

/-- Entrywise formula for `centralDiffMatrix`. -/
@[simp, grind =]
theorem centralDiffMatrix_apply (N : ℕ) (h : ℝ) (i j : ZMod N) :
    centralDiffMatrix N h i j =
      ((if j = i + 1 then (1 : ℝ) else 0) - (if j = i - 1 then 1 else 0)) / (2 * h) :=
  rfl

/-- Matrix-vector action of `centralDiffMatrix`:
`((centralDiffMatrix N h) *ᵥ u) i = (u (i + 1) - u (i - 1)) / (2 * h)`. -/
theorem centralDiffMatrix_mulVec (N : ℕ) [NeZero N] (h : ℝ) (u : ZMod N → ℝ) (i : ZMod N) :
    (centralDiffMatrix N h *ᵥ u) i = (u (i + 1) - u (i - 1)) / (2 * h) := by
  simp only [Matrix.mulVec, dotProduct, centralDiffMatrix_apply]
  have hterm : ∀ j : ZMod N,
      ((if j = i + 1 then (1 : ℝ) else 0) - (if j = i - 1 then 1 else 0)) / (2 * h) * u j =
        ((if j = i + 1 then u j else 0) - (if j = i - 1 then u j else 0)) / (2 * h) := fun j ↦ by
    split_ifs <;> ring
  simp_rw [hterm, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

/-- Constant vectors lie in the kernel of `centralDiffMatrix`. -/
theorem centralDiffMatrix_mulVec_const (N : ℕ) [NeZero N] (h c : ℝ) :
    centralDiffMatrix N h *ᵥ (fun _ ↦ c) = 0 := by
  ext i
  simp [centralDiffMatrix_mulVec]

/-- Skew-symmetry of the periodic central difference operator:
`(centralDiffMatrix N h)ᵀ = -centralDiffMatrix N h` for every `N : ℕ` and `h : ℝ`. -/
theorem centralDiffMatrix_transpose (N : ℕ) (h : ℝ) :
    (centralDiffMatrix N h)ᵀ = -centralDiffMatrix N h := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.neg_apply, centralDiffMatrix_apply]
  have h1 : (i = j + 1) ↔ (j = i - 1) :=
    ⟨fun heq ↦ by rw [heq, add_sub_cancel_right], fun heq ↦ by rw [heq, sub_add_cancel]⟩
  have h2 : (i = j - 1) ↔ (j = i + 1) :=
    ⟨fun heq ↦ by rw [heq, sub_add_cancel], fun heq ↦ by rw [heq, add_sub_cancel_right]⟩
  simp only [h1, h2]
  ring

/-- Any real skew-symmetric matrix `D` (`Dᵀ = -D`) satisfies `v ⬝ᵥ (D *ᵥ v) = 0`. -/
theorem skewSymm_dotProduct_mulVec_self {ι : Type*} [Fintype ι] {D : Matrix ι ι ℝ}
    (hD : Dᵀ = -D) (v : ι → ℝ) : v ⬝ᵥ (D *ᵥ v) = 0 := by
  have hsym : v ⬝ᵥ (D *ᵥ v) = -(v ⬝ᵥ (D *ᵥ v)) := by
    calc
      v ⬝ᵥ (D *ᵥ v) = (v ᵥ* D) ⬝ᵥ v := Matrix.dotProduct_mulVec v D v
      _ = (Dᵀ *ᵥ v) ⬝ᵥ v := by rw [← Matrix.mulVec_transpose]
      _ = ((-D) *ᵥ v) ⬝ᵥ v := by rw [hD]
      _ = -(D *ᵥ v ⬝ᵥ v) := by rw [Matrix.neg_mulVec, neg_dotProduct]
      _ = -(v ⬝ᵥ (D *ᵥ v)) := by rw [dotProduct_comm]
  linarith

/-- Quadratic-form cancellation for `centralDiffMatrix`: `v ⬝ᵥ (centralDiffMatrix N h *ᵥ v) = 0`. -/
theorem centralDiffMatrix_dotProduct_mulVec_self (N : ℕ) [NeZero N] (h : ℝ) (v : ZMod N → ℝ) :
    v ⬝ᵥ (centralDiffMatrix N h *ᵥ v) = 0 :=
  skewSymm_dotProduct_mulVec_self (centralDiffMatrix_transpose N h) v

end CentralDifference

/-! ### 3. Semi-Discrete Full-Order Model and Discrete Energy Conservation -/

section DiscreteFOM

/-- Discrete FOM energy `E_h(u) := (h / 2) * (u ⬝ᵥ u)` approximating `(1 / 2) * ∫ u^2 dx`. -/
noncomputable def discreteEnergy {ι : Type*} [Fintype ι] (h : ℝ) (u : ι → ℝ) : ℝ :=
  (h / 2) * (u ⬝ᵥ u)

/-- Definitional expansion of `discreteEnergy`. -/
theorem discreteEnergy_def {ι : Type*} [Fintype ι] (h : ℝ) (u : ι → ℝ) :
    discreteEnergy h u = (h / 2) * (u ⬝ᵥ u) :=
  rfl

@[simp, grind =]
theorem discreteEnergy_zero {ι : Type*} [Fintype ι] (h : ℝ) :
    discreteEnergy h (0 : ι → ℝ) = 0 := by
  simp [discreteEnergy]

@[simp]
theorem discreteEnergy_zero_spacing {ι : Type*} [Fintype ι] (u : ι → ℝ) :
    discreteEnergy 0 u = 0 := by
  simp [discreteEnergy]

/-- Nonnegativity of `discreteEnergy` for nonnegative grid spacing `h`. -/
theorem discreteEnergy_nonneg {ι : Type*} [Fintype ι] {h : ℝ} (hh : 0 ≤ h) (u : ι → ℝ) :
    0 ≤ discreteEnergy h u := by
  rw [discreteEnergy_def]
  refine mul_nonneg (div_nonneg hh zero_le_two) ?_
  exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (u i)

/-- Quadratic scaling of `discreteEnergy` under scalar multiplication. -/
theorem discreteEnergy_smul {ι : Type*} [Fintype ι] (h r : ℝ) (u : ι → ℝ) :
    discreteEnergy h (r • u) = r ^ 2 * discreteEnergy h u := by
  simp only [discreteEnergy_def, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  ring

/-- Predicate stating that `u : ℝ → ι → ℝ` solves the semi-discrete FOM ODE
`du/dt = -c • (D *ᵥ u t)` for all `t : ℝ`. -/
def IsFOMSolution {ι : Type*} [Fintype ι] (D : Matrix ι ι ℝ) (c : ℝ) (u : ℝ → ι → ℝ) : Prop :=
  ∀ t : ℝ, HasDerivAt u (-c • (D *ᵥ u t)) t

/-- Definitional expansion of `IsFOMSolution`. -/
theorem isFOMSolution_def {ι : Type*} [Fintype ι] (D : Matrix ι ι ℝ) (c : ℝ) (u : ℝ → ι → ℝ) :
    IsFOMSolution D c u ↔ ∀ t : ℝ, HasDerivAt u (-c • (D *ᵥ u t)) t :=
  Iff.rfl

/-- Componentwise characterization of `IsFOMSolution`. -/
theorem isFOMSolution_iff_pointwise {ι : Type*} [Fintype ι] (D : Matrix ι ι ℝ) (c : ℝ)
    (u : ℝ → ι → ℝ) :
    IsFOMSolution D c u ↔ ∀ t : ℝ, ∀ i : ι, HasDerivAt (fun s ↦ u s i) (-c * (D *ᵥ u t) i) t :=
  forall_congr' fun t ↦ by simp only [hasDerivAt_pi, Pi.smul_apply, smul_eq_mul]

/-- Closed-form matrix-exponential trajectory `t ↦ exp(t • M) *ᵥ u₀` solving the linear
constant-coefficient matrix ODE `du/dt = M *ᵥ u`. -/
noncomputable def matrixExpSol {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (u₀ : ι → ℝ) (t : ℝ) : ι → ℝ :=
  NormedSpace.exp (t • M) *ᵥ u₀

/-- Definitional expansion of `matrixExpSol`. -/
theorem matrixExpSol_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (u₀ : ι → ℝ) (t : ℝ) :
    matrixExpSol M u₀ t = NormedSpace.exp (t • M) *ᵥ u₀ :=
  rfl

/-- Initial value of `matrixExpSol` at `t = 0`: `exp(0 • M) *ᵥ u₀ = u₀`. -/
@[simp]
theorem matrixExpSol_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (u₀ : ι → ℝ) :
    matrixExpSol M u₀ 0 = u₀ := by
  simp [matrixExpSol_def]

open scoped Matrix.Norms.Operator in
/-- Time derivative of `matrixExpSol M u₀`:
`HasDerivAt (matrixExpSol M u₀) (M *ᵥ matrixExpSol M u₀ t) t` for all `t : ℝ`. -/
theorem hasDerivAt_matrixExpSol {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (u₀ : ι → ℝ) (t : ℝ) :
    HasDerivAt (matrixExpSol M u₀) (M *ᵥ matrixExpSol M u₀ t) t := by
  have hexp : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • M)) (M * NormedSpace.exp (t • M)) t :=
    hasDerivAt_exp_smul_const' M t
  have hpi : HasDerivAt (matrixExpSol M u₀) ((M * NormedSpace.exp (t • M)) *ᵥ u₀) t := by
    refine hasDerivAt_pi.mpr fun i ↦ ?_
    have hcomp : ∀ j : ι,
        HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • M) i j * u₀ j)
          ((M * NormedSpace.exp (t • M)) i j * u₀ j) t := fun j ↦
      (hasDerivAt_pi.mp (hasDerivAt_pi.mp hexp i) j).mul_const (u₀ j)
    exact HasDerivAt.fun_sum fun j _ ↦ hcomp j
  rwa [← Matrix.mulVec_mulVec] at hpi

open scoped Matrix.Norms.Operator in
/-- Uniqueness for the linear constant-coefficient matrix ODE `du/dt = M *ᵥ u`:
any global solution `u` satisfies `u t = matrixExpSol M (u 0) t` for all `t : ℝ`. -/
theorem eq_matrixExpSol_of_hasDerivAt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} {u : ℝ → ι → ℝ} (hu : ∀ t : ℝ, HasDerivAt u (M *ᵥ u t) t) (t : ℝ) :
    u t = matrixExpSol M (u 0) t := by
  let w : ℝ → ι → ℝ := fun s ↦ NormedSpace.exp ((-s) • M) *ᵥ u s
  have hw_deriv : ∀ s : ℝ, ∀ i : ι, HasDerivAt (fun τ ↦ w τ i) 0 s := by
    intro s i
    have hexp : HasDerivAt (fun τ : ℝ ↦ NormedSpace.exp (τ • M))
        (NormedSpace.exp ((-s) • M) * M) (-s) :=
      hasDerivAt_exp_smul_const M (-s)
    have hexp_ij : ∀ j : ι,
        HasDerivAt (fun τ : ℝ ↦ NormedSpace.exp ((-τ) • M) i j)
          ((-(NormedSpace.exp ((-s) • M) * M)) i j) s := fun j ↦ by
      simpa [Function.comp_def] using
        (hasDerivAt_pi.mp (hasDerivAt_pi.mp hexp i) j).comp s (hasDerivAt_neg s)
    have hcomp : ∀ j : ι,
        HasDerivAt (fun τ : ℝ ↦ NormedSpace.exp ((-τ) • M) i j * u τ j)
          ((-(NormedSpace.exp ((-s) • M) * M)) i j * u s j +
            NormedSpace.exp ((-s) • M) i j * (M *ᵥ u s) j) s := fun j ↦
      (hexp_ij j).mul (hasDerivAt_pi.mp (hu s) j)
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ hcomp j
    have hzero : ∑ j : ι,
        ((-(NormedSpace.exp ((-s) • M) * M)) i j * u s j +
          NormedSpace.exp ((-s) • M) i j * (M *ᵥ u s) j) = 0 := by
      rw [Finset.sum_add_distrib]
      have h1 : ∑ j : ι, (-(NormedSpace.exp ((-s) • M) * M)) i j * u s j =
          -((NormedSpace.exp ((-s) • M) * M) *ᵥ u s) i := by
        simp [Matrix.mulVec, dotProduct]
      have h2 : ∑ j : ι, NormedSpace.exp ((-s) • M) i j * (M *ᵥ u s) j =
          (NormedSpace.exp ((-s) • M) *ᵥ (M *ᵥ u s)) i := rfl
      rw [h1, h2, ← Matrix.mulVec_mulVec]
      ring
    rwa [hzero] at hsum
  have hwt : NormedSpace.exp ((-t) • M) *ᵥ u t = u 0 := by
    ext i
    have hconst : w t i = w 0 i :=
      is_const_of_deriv_eq_zero (fun s ↦ (hw_deriv s i).differentiableAt)
        (fun s ↦ (hw_deriv s i).deriv) t 0
    simpa [w] using hconst
  have hcomm : Commute (t • M) ((-t) • M) := ((Commute.refl M).smul_left t).smul_right (-t)
  calc
    u t = (1 : Matrix ι ι ℝ) *ᵥ u t := (Matrix.one_mulVec (u t)).symm
    _ = NormedSpace.exp ((t + -t) • M) *ᵥ u t := by
      rw [add_neg_cancel, zero_smul, NormedSpace.exp_zero]
    _ = NormedSpace.exp (t • M + (-t) • M) *ᵥ u t := by rw [add_smul]
    _ = (NormedSpace.exp (t • M) * NormedSpace.exp ((-t) • M)) *ᵥ u t := by
          rw [Matrix.exp_add_of_commute (t • M) ((-t) • M) hcomm]
    _ = NormedSpace.exp (t • M) *ᵥ (NormedSpace.exp ((-t) • M) *ᵥ u t) :=
          (Matrix.mulVec_mulVec (u t) _ _).symm
    _ = NormedSpace.exp (t • M) *ᵥ u 0 := by rw [hwt]
    _ = matrixExpSol M (u 0) t := rfl

/-- Global existence and uniqueness for the linear constant-coefficient matrix IVP
`du/dt = M *ᵥ u`, `u(0) = u₀`. -/
theorem existsUnique_hasDerivAt_mulVec {ι : Type*} [Fintype ι]
    (M : Matrix ι ι ℝ) (u₀ : ι → ℝ) :
    ∃! u : ℝ → ι → ℝ, (∀ t : ℝ, HasDerivAt u (M *ᵥ u t) t) ∧ u 0 = u₀ := by
  classical
  refine ⟨matrixExpSol M u₀, ⟨hasDerivAt_matrixExpSol M u₀, matrixExpSol_zero M u₀⟩, ?_⟩
  rintro u ⟨hu, hu0⟩
  ext t
  rw [eq_matrixExpSol_of_hasDerivAt hu t, hu0]

/-- Closed-form matrix-exponential FOM solution `t ↦ exp(t • (-c • D)) *ᵥ u₀` for
`du/dt = -c • (D *ᵥ u)`. -/
noncomputable def fomExpSol {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : Matrix ι ι ℝ) (c : ℝ) (u₀ : ι → ℝ) : ℝ → ι → ℝ :=
  matrixExpSol (-c • D) u₀

/-- Definitional expansion of `fomExpSol`. -/
theorem fomExpSol_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : Matrix ι ι ℝ) (c : ℝ) (u₀ : ι → ℝ) :
    fomExpSol D c u₀ = matrixExpSol (-c • D) u₀ :=
  rfl

/-- Initial value of `fomExpSol` at `t = 0`: `fomExpSol D c u₀ 0 = u₀`. -/
@[simp]
theorem fomExpSol_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : Matrix ι ι ℝ) (c : ℝ) (u₀ : ι → ℝ) :
    fomExpSol D c u₀ 0 = u₀ :=
  matrixExpSol_zero (-c • D) u₀

/-- Global existence: `fomExpSol D c u₀` is a global solution to the semi-discrete FOM ODE
`du/dt = -c • (D *ᵥ u)` for every matrix `D`, wave speed `c`, and initial vector `u₀`. -/
theorem isFOMSolution_fomExpSol {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : Matrix ι ι ℝ) (c : ℝ) (u₀ : ι → ℝ) :
    IsFOMSolution D c (fomExpSol D c u₀) := by
  intro t
  simpa only [fomExpSol_def, Matrix.smul_mulVec] using
    hasDerivAt_matrixExpSol (-c • D) u₀ t

/-- Global uniqueness: every solution `u` of `IsFOMSolution D c u` equals `fomExpSol D c (u 0)`
at every time `t : ℝ`. -/
theorem isFOMSolution_eq_fomExpSol {ι : Type*} [Fintype ι] [DecidableEq ι]
    {D : Matrix ι ι ℝ} {c : ℝ} {u : ℝ → ι → ℝ} (hsol : IsFOMSolution D c u) (t : ℝ) :
    u t = fomExpSol D c (u 0) t := by
  have hu : ∀ s : ℝ, HasDerivAt u ((-c • D) *ᵥ u s) s := fun s ↦ by
    simpa only [Matrix.smul_mulVec] using hsol s
  exact eq_matrixExpSol_of_hasDerivAt hu t

/-- Global IVP existence and uniqueness for the semi-discrete FOM: for any `D`, `c`, and initial
state `u₀`, there exists a unique global solution `u` with `IsFOMSolution D c u` and `u 0 = u₀`. -/
theorem existsUnique_isFOMSolution {ι : Type*} [Fintype ι]
    (D : Matrix ι ι ℝ) (c : ℝ) (u₀ : ι → ℝ) :
    ∃! u : ℝ → ι → ℝ, IsFOMSolution D c u ∧ u 0 = u₀ := by
  classical
  refine ⟨fomExpSol D c u₀, ⟨isFOMSolution_fomExpSol D c u₀, fomExpSol_zero D c u₀⟩, ?_⟩
  rintro u ⟨hsol, hu0⟩
  ext t
  rw [isFOMSolution_eq_fomExpSol hsol t, hu0]

/-- Time derivative of `discreteEnergy h (u t)` along a differentiable state trajectory `u` with
`HasDerivAt u u' t`: `dE_h/dt = h * (u t ⬝ᵥ u')`. -/
theorem hasDerivAt_discreteEnergy {ι : Type*} [Fintype ι] {h t : ℝ} {u : ℝ → ι → ℝ} {u' : ι → ℝ}
    (hu : HasDerivAt u u' t) :
    HasDerivAt (fun s ↦ discreteEnergy h (u s)) (h * (u t ⬝ᵥ u')) t := by
  have hcomp : ∀ i : ι,
      HasDerivAt (fun s ↦ u s i * u s i) (u' i * u t i + u t i * u' i) t := fun i ↦ by
    have hi := hasDerivAt_pi.mp hu i
    exact hi.mul hi
  have hsum : HasDerivAt (fun s ↦ u s ⬝ᵥ u s)
      (∑ i : ι, (u' i * u t i + u t i * u' i)) t :=
    HasDerivAt.fun_sum fun i _ ↦ hcomp i
  have hscaled := hsum.const_mul (h / 2)
  have hval : (h / 2) * ∑ i : ι, (u' i * u t i + u t i * u' i) = h * (u t ⬝ᵥ u') := by
    simp only [dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  simpa only [discreteEnergy_def, hval] using hscaled

/-- Instantaneous discrete energy conservation: if `Dᵀ = -D` and `du/dt = -c • (D *ᵥ u t)` at
`t`, then `discreteEnergy h (u ·)` has zero derivative at `t`. -/
theorem hasDerivAt_discreteEnergy_of_skewSymm {ι : Type*} [Fintype ι] {D : Matrix ι ι ℝ}
    (hD : Dᵀ = -D) {c h t : ℝ} {u : ℝ → ι → ℝ} (hu : HasDerivAt u (-c • (D *ᵥ u t)) t) :
    HasDerivAt (fun s ↦ discreteEnergy h (u s)) 0 t := by
  have hE := hasDerivAt_discreteEnergy (h := h) hu
  have hzero : h * (u t ⬝ᵥ (-c • (D *ᵥ u t))) = 0 := by
    rw [dotProduct_smul, smul_eq_mul, skewSymm_dotProduct_mulVec_self hD (u t), mul_zero, mul_zero]
  rwa [hzero] at hE

/-- Interval energy conservation for any skew-symmetric semi-discrete FOM on `Set.uIcc t₀ t₁`. -/
theorem discreteEnergy_conserved_of_skewSymm_on {ι : Type*} [Fintype ι] {D : Matrix ι ι ℝ}
    (hD : Dᵀ = -D) {c h t₀ t₁ : ℝ} {u : ℝ → ι → ℝ}
    (hu : ∀ s ∈ Set.uIcc t₀ t₁, HasDerivAt u (-c • (D *ᵥ u s)) s) :
    discreteEnergy h (u t₁) = discreteEnergy h (u t₀) := by
  have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s ↦ discreteEnergy h (u s))
    (fun s hs ↦ hasDerivAt_discreteEnergy_of_skewSymm hD (hu s hs)) intervalIntegrable_const
  simp only [intervalIntegral.integral_zero] at hsub
  linarith

/-- Global discrete energy conservation: if `Dᵀ = -D` and `IsFOMSolution D c u`, then
`discreteEnergy h (u t) = discreteEnergy h (u 0)` for all `t : ℝ`. -/
theorem discreteEnergy_conserved_of_skewSymm {ι : Type*} [Fintype ι] {D : Matrix ι ι ℝ}
    (hD : Dᵀ = -D) {c h : ℝ} {u : ℝ → ι → ℝ} (hsol : IsFOMSolution D c u) (t : ℝ) :
    discreteEnergy h (u t) = discreteEnergy h (u 0) :=
  discreteEnergy_conserved_of_skewSymm_on hD fun s _ ↦ hsol s

/-- Specialization of instantaneous discrete energy conservation to `centralDiffMatrix N h`. -/
theorem hasDerivAt_discreteEnergy_centralDiff {N : ℕ} [NeZero N] {c h t : ℝ}
    {u : ℝ → ZMod N → ℝ} (hu : HasDerivAt u (-c • (centralDiffMatrix N h *ᵥ u t)) t) :
    HasDerivAt (fun s ↦ discreteEnergy h (u s)) 0 t :=
  hasDerivAt_discreteEnergy_of_skewSymm (centralDiffMatrix_transpose N h) hu

/-- Specialization of global discrete energy conservation to `centralDiffMatrix N h`. -/
theorem discreteEnergy_conserved_centralDiff {N : ℕ} [NeZero N] {c h : ℝ} {u : ℝ → ZMod N → ℝ}
    (hsol : IsFOMSolution (centralDiffMatrix N h) c u) (t : ℝ) :
    discreteEnergy h (u t) = discreteEnergy h (u 0) :=
  discreteEnergy_conserved_of_skewSymm (centralDiffMatrix_transpose N h) hsol t

/-- Specialization of interval discrete energy conservation to `centralDiffMatrix N h`. -/
theorem discreteEnergy_conserved_centralDiff_on {N : ℕ} [NeZero N] {c h t₀ t₁ : ℝ}
    {u : ℝ → ZMod N → ℝ}
    (hu : ∀ s ∈ Set.uIcc t₀ t₁, HasDerivAt u (-c • (centralDiffMatrix N h *ᵥ u s)) s) :
    discreteEnergy h (u t₁) = discreteEnergy h (u t₀) :=
  discreteEnergy_conserved_of_skewSymm_on (centralDiffMatrix_transpose N h) hu

/-- Discharged closed-form energy conservation for any skew-symmetric spatial operator `D`:
`discreteEnergy h (fomExpSol D c u₀ t) = discreteEnergy h u₀` for all `t : ℝ`. -/
theorem discreteEnergy_fomExpSol_conserved {ι : Type*} [Fintype ι] [DecidableEq ι]
    {D : Matrix ι ι ℝ} (hD : Dᵀ = -D) (c h : ℝ) (u₀ : ι → ℝ) (t : ℝ) :
    discreteEnergy h (fomExpSol D c u₀ t) = discreteEnergy h u₀ := by
  have hcons :=
    discreteEnergy_conserved_of_skewSymm (h := h) hD (isFOMSolution_fomExpSol D c u₀) t
  rwa [fomExpSol_zero] at hcons

/-- Discharged closed-form energy conservation for the periodic central-difference FOM:
`discreteEnergy h (fomExpSol (centralDiffMatrix N h) c u₀ t) = discreteEnergy h u₀`
for all `N` (`[NeZero N]`), `c`, `h`, `u₀`, and `t : ℝ`. -/
theorem discreteEnergy_fomExpSol_centralDiff_conserved (N : ℕ) [NeZero N] (c h : ℝ)
    (u₀ : ZMod N → ℝ) (t : ℝ) :
    discreteEnergy h (fomExpSol (centralDiffMatrix N h) c u₀ t) = discreteEnergy h u₀ :=
  discreteEnergy_fomExpSol_conserved (centralDiffMatrix_transpose N h) c h u₀ t

end DiscreteFOM

/-! ### 4. Non-Vacuity Witnesses -/

section Witnesses

/-- Traveling sine-wave solution `u(x, t) = sin(x - c t)` on `[0, 2π]` is a genuine
`IsPeriodicAdvectionSol`. -/
theorem isPeriodicAdvectionSol_travelingSine (c : ℝ) :
    IsPeriodicAdvectionSol (2 * Real.pi) c (fun x t ↦ Real.sin (x - c * t)) :=
  isPeriodicAdvectionSol_travelingWave (by positivity) Real.contDiff_sin
    fun x ↦ Real.sin_add_two_pi x

/-- The traveling sine-wave solution has strictly positive conserved energy `π / 2`. -/
theorem continuousEnergy_travelingSine (c t : ℝ) :
    continuousEnergy (2 * Real.pi) (fun x s ↦ Real.sin (x - c * s)) t = Real.pi / 2 := by
  have hcons := continuousEnergy_advection_eq (isPeriodicAdvectionSol_travelingSine c) t
  rw [hcons, continuousEnergy_def, continuousInner_def]
  have hderiv : ∀ x ∈ Set.uIcc 0 (2 * Real.pi),
      HasDerivAt (fun y ↦ (y - Real.sin y * Real.cos y) / 2)
        (Real.sin (x - c * 0) * Real.sin (x - c * 0)) x := fun x _ ↦ by
    have htrig : (1 - (Real.cos x * Real.cos x + Real.sin x * (-Real.sin x))) / 2 =
        Real.sin (x - c * 0) * Real.sin (x - c * 0) := by
      have hsc := Real.sin_sq_add_cos_sq x
      simp only [mul_zero, sub_zero]
      linarith
    exact (((hasDerivAt_id' x).fun_sub
      ((Real.hasDerivAt_sin x).fun_mul (Real.hasDerivAt_cos x))).div_const 2).congr_deriv htrig
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((Real.continuous_sin.comp (continuous_id.sub continuous_const)).mul
      (Real.continuous_sin.comp
        (continuous_id.sub continuous_const))).continuousOn.intervalIntegrable
  rw [hint]
  simp only [Real.sin_two_pi, Real.cos_two_pi, Real.sin_zero, Real.cos_zero]
  ring

/-- Non-degeneracy of the central difference matrix on `ZMod 4` when `h ≠ 0`. -/
theorem centralDiffMatrix_four_ne_zero {h : ℝ} (hh : h ≠ 0) :
    centralDiffMatrix 4 h ≠ 0 := by
  intro heq
  have h01 : centralDiffMatrix 4 h (0 : ZMod 4) (1 : ZMod 4) = 0 := by rw [heq]; rfl
  have hval : centralDiffMatrix 4 h (0 : ZMod 4) (1 : ZMod 4) = 1 / (2 * h) := by
    simp only [centralDiffMatrix_apply, zero_add, zero_sub, ite_true]
    have hne : ((1 : ZMod 4) ≠ (-1 : ZMod 4)) := by decide
    simp [hne]
  rw [hval] at h01
  exact div_ne_zero one_ne_zero (mul_ne_zero two_ne_zero hh) h01

/-- Exact periodic discrete Fourier mode on `ZMod 4` solving `du/dt = -c D u` with angular
frequency `ω = c / h`. -/
noncomputable def discreteFourierModeFour (c h t : ℝ) : ZMod 4 → ℝ
  | 0 => Real.cos (c / h * t)
  | 1 => Real.sin (c / h * t)
  | 2 => -Real.cos (c / h * t)
  | 3 => -Real.sin (c / h * t)

/-- Definitional expansion of `discreteFourierModeFour`. -/
theorem discreteFourierModeFour_def (c h t : ℝ) (i : ZMod 4) :
    discreteFourierModeFour c h t i =
      match i with
      | 0 => Real.cos (c / h * t)
      | 1 => Real.sin (c / h * t)
      | 2 => -Real.cos (c / h * t)
      | 3 => -Real.sin (c / h * t) := by
  fin_cases i <;> rfl

/-- When `h ≠ 0`, `discreteFourierModeFour c h` is a genuine nontrivial solution of the
semi-discrete central-difference FOM on `ZMod 4`. -/
theorem isFOMSolution_discreteFourierModeFour {c h : ℝ} (hh : h ≠ 0) :
    IsFOMSolution (centralDiffMatrix 4 h) c (discreteFourierModeFour c h) := by
  rw [isFOMSolution_iff_pointwise]
  intro t i
  have harg : HasDerivAt (fun s ↦ c / h * s) (c / h) t := by
    simpa using (hasDerivAt_id t).const_mul (c / h)
  have hcos : HasDerivAt (fun s ↦ Real.cos (c / h * s)) (-Real.sin (c / h * t) * (c / h)) t :=
    (Real.hasDerivAt_cos (c / h * t)).comp t harg
  have hsin : HasDerivAt (fun s ↦ Real.sin (c / h * s)) (Real.cos (c / h * t) * (c / h)) t :=
    (Real.hasDerivAt_sin (c / h * t)).comp t harg
  fin_cases i
  · change HasDerivAt (fun s ↦ Real.cos (c / h * s))
      (-c * (centralDiffMatrix 4 h *ᵥ discreteFourierModeFour c h t) 0) t
    rw [centralDiffMatrix_mulVec]
    have hval : (-c * ((discreteFourierModeFour c h t (0 + 1) -
        discreteFourierModeFour c h t (0 - 1)) / (2 * h))) = -Real.sin (c / h * t) * (c / h) := by
      change -c * ((discreteFourierModeFour c h t 1 -
        discreteFourierModeFour c h t 3) / (2 * h)) = _
      simp only [discreteFourierModeFour]
      field_simp
      ring
    rwa [hval]
  · change HasDerivAt (fun s ↦ Real.sin (c / h * s))
      (-c * (centralDiffMatrix 4 h *ᵥ discreteFourierModeFour c h t) 1) t
    rw [centralDiffMatrix_mulVec]
    have hval : (-c * ((discreteFourierModeFour c h t (1 + 1) -
        discreteFourierModeFour c h t (1 - 1)) / (2 * h))) = Real.cos (c / h * t) * (c / h) := by
      change -c * ((discreteFourierModeFour c h t 2 -
        discreteFourierModeFour c h t 0) / (2 * h)) = _
      simp only [discreteFourierModeFour]
      field_simp
      ring
    rwa [hval]
  · change HasDerivAt (fun s ↦ -Real.cos (c / h * s))
      (-c * (centralDiffMatrix 4 h *ᵥ discreteFourierModeFour c h t) 2) t
    rw [centralDiffMatrix_mulVec]
    have hval : (-c * ((discreteFourierModeFour c h t (2 + 1) -
        discreteFourierModeFour c h t (2 - 1)) / (2 * h))) =
        -(-Real.sin (c / h * t) * (c / h)) := by
      change -c * ((discreteFourierModeFour c h t 3 -
        discreteFourierModeFour c h t 1) / (2 * h)) = _
      simp only [discreteFourierModeFour]
      field_simp
      ring
    rw [hval]
    exact hcos.neg
  · change HasDerivAt (fun s ↦ -Real.sin (c / h * s))
      (-c * (centralDiffMatrix 4 h *ᵥ discreteFourierModeFour c h t) 3) t
    rw [centralDiffMatrix_mulVec]
    have hval : (-c * ((discreteFourierModeFour c h t (3 + 1) -
        discreteFourierModeFour c h t (3 - 1)) / (2 * h))) =
        -(Real.cos (c / h * t) * (c / h)) := by
      change -c * ((discreteFourierModeFour c h t 0 -
        discreteFourierModeFour c h t 2) / (2 * h)) = _
      simp only [discreteFourierModeFour]
      field_simp
      ring
    rw [hval]
    exact hsin.neg

/-- The `ZMod 4` Fourier FOM solution has constant discrete energy equal to `h` (positive when
`0 < h`). -/
theorem discreteEnergy_discreteFourierModeFour (c h t : ℝ) :
    discreteEnergy h (discreteFourierModeFour c h t) = h := by
  change (h / 2) * ∑ i : Fin 4,
      discreteFourierModeFour c h t i * discreteFourierModeFour c h t i = h
  rw [Fin.sum_univ_four]
  change (h / 2) * (discreteFourierModeFour c h t 0 * discreteFourierModeFour c h t 0 +
    discreteFourierModeFour c h t 1 * discreteFourierModeFour c h t 1 +
    discreteFourierModeFour c h t 2 * discreteFourierModeFour c h t 2 +
    discreteFourierModeFour c h t 3 * discreteFourierModeFour c h t 3) = h
  simp only [discreteFourierModeFour]
  have hsum : Real.cos (c / h * t) * Real.cos (c / h * t) +
      Real.sin (c / h * t) * Real.sin (c / h * t) +
      -Real.cos (c / h * t) * -Real.cos (c / h * t) +
      -Real.sin (c / h * t) * -Real.sin (c / h * t) = 2 := by
    have hsc := Real.sin_sq_add_cos_sq (c / h * t)
    linarith [show Real.sin (c / h * t) * Real.sin (c / h * t) = Real.sin (c / h * t) ^ 2 by ring,
      show Real.cos (c / h * t) * Real.cos (c / h * t) = Real.cos (c / h * t) ^ 2 by ring]
  rw [hsum]
  ring

end Witnesses

end Papers.arxiv_2409_08793
