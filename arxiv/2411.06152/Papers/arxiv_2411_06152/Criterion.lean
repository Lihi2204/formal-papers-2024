module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xi Deng, Zhen-hua Jiang, Omar K. Matar,
   Chao Yan, "On the convection boundedness of numerical schemes across discontinuities",
   arXiv:2411.06152, https://arxiv.org/abs/2411.06152v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteVolume.LaxFriedrichs
public import PaperLib.NumericalAnalysis.FiniteVolume.RiemannSolver
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-!
# Convection Boundedness Criterion Across Discontinuities

Formalization of Sections 1 and 2 of Xi Deng, Zhen-hua Jiang, Omar K. Matar, and Chao Yan,
*"On the convection boundedness of numerical schemes across discontinuities"*
(`arXiv:2411.06152v1`):

1. **Godunov's order-barrier motivation**: direct connection between linear finite-stencil
   advection schemes on `ℤ → ℝ` and `NumericalAnalysis.FiniteVolume.godunov_order_barrier` /
   `NumericalAnalysis.FiniteVolume.godunov_tvd_order_barrier`, establishing that no linear monotone
   or TVD finite-stencil advection scheme can achieve second-order accuracy for fractional Courant
   numbers $0 < c < 1$.
2. **1D linear advection PDE and finite-volume discretization**: time-dependent uniform cell
   averages `cellAvgTime`, rigorous derivation of the semi-discrete finite-volume equation
   `semiDiscrete_advection_eq` via differentiation under the interval integral and the fundamental
   theorem of calculus, and the explicit Euler conservative update `advectionStep`,
   `advectionSchemeStep`, and `advectionIter` linked to
   `NumericalAnalysis.FiniteVolume.conservativeUpdate`.
3. **Perfect isolated discontinuities**: `IsPerfectIsolatedDiscontinuity` and
   `IsDecreasingIsolatedDiscontinuity`, reflection duality
   `isDecreasingIsolatedDiscontinuity_iff_neg`, the canonical three-value step family
   `isolatedDiscontinuityProfile`, and concrete non-vacuity witnesses.
4. **Convection boundedness criterion across discontinuities**: `SatisfiesConvectionBoundedness` and
   the global no-overshoot and no-undershoot theorem
   `SatisfiesConvectionBoundedness.no_overshoot_undershoot`.
5. **Normalised variables**: `normalisedCellAvg` and `normalisedInterfaceVal` with affine
   invariance, $[0, 1)$ bounds on isolated discontinuities, and exact interface value
   reconstruction.
6. **Necessary conditions and exact NVD characterization**: finite-stencil and constant-consistency
   predicates (`HasFiniteStencil`, `IsConstantConsistent`), necessity of the NVD region
   $\tilde{\phi}_{i+1/2} \le \frac{1}{c}\tilde{\phi}_i$ and $\tilde{\phi}_{i+1/2} \le 1$
   (`convectionBoundedness_necessary`, `convectionBoundedness_necessary_of_finiteStencil`),
   sufficiency (`satisfiesConvectionBoundedness_of_nvd`), the full equivalence
   `satisfiesConvectionBoundedness_iff_nvd` on $\tilde{\phi}_i \le \tilde{\phi}_{i+1/2}$, and
   concrete positive and negative witnesses (`upwind_satisfiesConvectionBoundedness`,
   `laxWendroff_violates_convectionBoundedness`).

## Main declarations

- `Papers.arxiv_2411_06152`: `godunov_monotone_advection_barrier`,
  `godunov_tvd_advection_barrier`, `not_monotone_and_secondOrder_advection_of_mem_Ioo`,
  `cellAvgTime`, `cellAvgTime_def`, `semiDiscrete_advection_eq`, `advectionStep`,
  `advectionStep_def`, `advectionSchemeStep`, `advectionSchemeStep_def`, `advectionIter`,
  `advectionIter_def`, `advectionIter_zero`, `advectionIter_succ`, `advectionStep_const`,
  `advectionStep_eq_conservativeUpdate`, `IsPerfectIsolatedDiscontinuity`,
  `isPerfectIsolatedDiscontinuity_def`, `isPerfectIsolatedDiscontinuity_iff`,
  `IsDecreasingIsolatedDiscontinuity`, `isDecreasingIsolatedDiscontinuity_def`,
  `isDecreasingIsolatedDiscontinuity_iff`, `IsPerfectIsolatedDiscontinuity.left_const`,
  `IsPerfectIsolatedDiscontinuity.left_le`, `IsPerfectIsolatedDiscontinuity.lt_right`,
  `IsPerfectIsolatedDiscontinuity.right_const`, `IsPerfectIsolatedDiscontinuity.left_lt_right`,
  `IsPerfectIsolatedDiscontinuity.sub_pos`, `IsPerfectIsolatedDiscontinuity.sub_ne_zero`,
  `IsPerfectIsolatedDiscontinuity.mem_Icc`, `isDecreasingIsolatedDiscontinuity_iff_neg`,
  `isolatedDiscontinuityProfile`, `isolatedDiscontinuityProfile_def`,
  `isolatedDiscontinuityProfile_of_le`, `isolatedDiscontinuityProfile_self`,
  `isolatedDiscontinuityProfile_of_ge`,
  `isPerfectIsolatedDiscontinuity_isolatedDiscontinuityProfile`,
  `isPerfectIsolatedDiscontinuity_unitStep`, `isPerfectIsolatedDiscontinuity_heaviside`,
  `SatisfiesConvectionBoundedness`, `satisfiesConvectionBoundedness_def`,
  `satisfiesConvectionBoundedness_iff`, `SatisfiesConvectionBoundedness.left_eq`,
  `SatisfiesConvectionBoundedness.right_eq`,
  `SatisfiesConvectionBoundedness.no_overshoot_undershoot`, `normalisedCellAvg`,
  `normalisedCellAvg_def`, `normalisedInterfaceVal`, `normalisedInterfaceVal_def`,
  `normalisedCellAvg_affine`, `normalisedInterfaceVal_affine`,
  `normalisedCellAvg_isolatedDiscontinuityProfile`, `normalisedCellAvg_nonneg`,
  `normalisedCellAvg_lt_one`, `normalisedCellAvg_pos`, `interfaceVal_eq_of_normalised`,
  `HasFiniteStencil`, `hasFiniteStencil_def`, `hasFiniteStencil_iff`, `IsConstantConsistent`,
  `isConstantConsistent_def`, `isConstantConsistent_iff`, `convectionBoundedness_necessary`,
  `convectionBoundedness_necessary_of_finiteStencil`, `satisfiesConvectionBoundedness_of_nvd`,
  `satisfiesConvectionBoundedness_iff_nvd`, `upwindRecon`, `upwindRecon_def`,
  `hasFiniteStencil_upwindRecon`, `isConstantConsistent_upwindRecon`, `laxWendroffRecon`,
  `laxWendroffRecon_def`, `hasFiniteStencil_laxWendroffRecon`,
  `isConstantConsistent_laxWendroffRecon`,
  `advectionSchemeStep_laxWendroffRecon_eq_linearStencilStep`,
  `upwind_satisfiesConvectionBoundedness`, `upwind_half_satisfiesConvectionBoundedness`,
  `laxWendroff_violates_convectionBoundedness`,
  `laxWendroff_half_violates_convectionBoundedness`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2411.06152v1`), Sections 1 and 2:
- Section 1 (Introduction, Godunov order barrier): `godunov_monotone_advection_barrier`,
  `godunov_tvd_advection_barrier`, `not_monotone_and_secondOrder_advection_of_mem_Ioo`.
- Section 2: `cellAvgTime`,
  `semiDiscrete_advection_eq`.
- Section 2: `advectionStep`, `advectionSchemeStep`, `advectionIter`,
  `advectionStep_const`, `advectionStep_eq_conservativeUpdate`.
- Section 2: `IsPerfectIsolatedDiscontinuity`,
  `IsDecreasingIsolatedDiscontinuity`, `isolatedDiscontinuityProfile`.
- Section 2 (Convection boundedness criterion and normalised variables):
  `SatisfiesConvectionBoundedness`, `SatisfiesConvectionBoundedness.no_overshoot_undershoot`,
  `normalisedCellAvg`, `normalisedInterfaceVal`, `interfaceVal_eq_of_normalised`.
- Section 2 (Necessary conditions and NVD characterization): `HasFiniteStencil`,
  `IsConstantConsistent`, `convectionBoundedness_necessary`,
  `convectionBoundedness_necessary_of_finiteStencil`, `satisfiesConvectionBoundedness_of_nvd`,
  `satisfiesConvectionBoundedness_iff_nvd`, `upwind_satisfiesConvectionBoundedness`,
  `laxWendroff_violates_convectionBoundedness`.

## Formalization Notes

1. **Implicit plateau flux-consistency hypothesis in Proposition 1**: In `main.tex`
   (`arXiv:2411.06152v1`), Section 2, lines 188–196, the proof of Proposition 1 deduces
   $\phi_{i-3/2}^n = \phi_{i-1/2}^n = \bar{\phi}_{i-1}^n$ and
   $\phi_{i+3/2}^n = \phi_{i+1/2}^n$ (i.e., $\phi_{i+3/2}^n = \bar{\phi}_{i+1}^n$) from
   $\bar{\phi}_{j}^{n+1} = \bar{\phi}_{j}^{n}$ on the far-field plateaus. Because adding any
   nonzero constant offset to all interface fluxes leaves conservative differences
   $\phi_{j+1/2} - \phi_{j-1/2}$ (and hence `SatisfiesConvectionBoundedness`) invariant while
   shifting `normalisedInterfaceVal`, `convectionBoundedness_necessary` explicitly requires the
   far-field plateau flux-consistency conditions `hexL : ∃ k ≤ i - 1, φHalf k = φ (i - 1)` and
   `hexR : ∃ k ≥ i + 1, φHalf k = φ (i + 1)`, which are discharged automatically for any
   finite-stencil, constant-consistent reconstruction scheme in
   `convectionBoundedness_necessary_of_finiteStencil`.
2. **Typographical index slips in the proof of Proposition 1**: Two minor index slips appear in
   `main.tex` lines 191 and 193, while the proposition statement itself is unaffected:
   - On line 191, the right-hand numerator of the third inequality is printed as
     $\bar{\phi}_{i+1}^n - \bar{\phi}_{i-1}^n$ rather than $\bar{\phi}_i^n - \bar{\phi}_{i-1}^n$,
     which follows from the preceding inequality $\bar{\phi}_{i-1}^n \le c\bar{\phi}_{i-1}^n -
     c\phi_{i+1/2}^n + \bar{\phi}_i^n$ and yields
     $\tilde{\phi}_{i+1/2}^n \le \frac{1}{c}\tilde{\phi}_i^n$.
   - On line 193, from $\bar{\phi}_{i+2}^{n+1} = \bar{\phi}_{i+3}^{n+1} = \bar{\phi}_{i+1}^n$, the
     interface identity is printed as $\phi_{i+3/2}^n = \phi_{i+1/2}^n = \bar{\phi}_{i+1}^n$
     rather than $\phi_{i+5/2}^n = \phi_{i+3/2}^n = \bar{\phi}_{i+1}^n$ (line 195 uses
     $\phi_{i+3/2}^n = \bar{\phi}_{i+1}^n$ while keeping $\phi_{i+1/2}^n$ general).
-/

public section

namespace Papers.arxiv_2411_06152

open NumericalAnalysis.FiniteVolume

/-! ### 1. Godunov's Order-Barrier Motivation -/

section GodunovBarrier

/-- Godunov's order-barrier theorem for monotone linear finite-stencil advection schemes on
`ℤ → ℝ`: any monotone, second-order accurate linear finite-stencil scheme at Courant number `c`
forces `c` to be an integer. -/
theorem godunov_monotone_advection_barrier {c : ℝ} {S : Finset ℤ} {w : ℤ → ℝ}
    (hmono : IsMonotoneLinearStencil S w) (hord : IsSecondOrderAdvectionStencil c S w) :
    ∃ m : ℤ, c = m :=
  godunov_order_barrier hmono hord

/-- Godunov's order-barrier theorem for total-variation-diminishing linear finite-stencil advection
schemes on `ℤ → ℝ`: any TVD, second-order accurate linear finite-stencil scheme at Courant number
`c` forces `c` to be an integer. -/
theorem godunov_tvd_advection_barrier {c : ℝ} {S : Finset ℤ} {w : ℤ → ℝ}
    (htvd : ∀ u : ℤ → ℝ, HasBoundedDiscreteTV u →
      discreteTotalVariation (linearStencilStep S w u) ≤ discreteTotalVariation u)
    (hord : IsSecondOrderAdvectionStencil c S w) :
    ∃ m : ℤ, c = m :=
  godunov_tvd_order_barrier htvd hord

/-- For any strictly fractional Courant number `0 < c < 1`, no linear finite-stencil scheme can be
both monotone and second-order accurate for linear advection. -/
theorem not_monotone_and_secondOrder_advection_of_mem_Ioo {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (S : Finset ℤ) (w : ℤ → ℝ) :
    ¬ (IsMonotoneLinearStencil S w ∧ IsSecondOrderAdvectionStencil c S w) :=
  not_monotone_and_secondOrder_of_mem_Ioo hc0 hc1 S w

end GodunovBarrier

/-! ### 2. 1D Linear Advection PDE and Finite-Volume Discretization -/

section AdvectionDiscretization

/-- Exact spatial cell average
$\bar{\phi}_i(t) = \frac{1}{h} \int_{x_{i - 1/2}}^{x_{i + 1/2}} \phi(x, t)\,dx$
over cell `i` of uniform width `h` at time `t`. -/
@[expose] noncomputable def cellAvgTime (h : ℝ) (φ : ℝ → ℝ → ℝ) (i : ℤ) (t : ℝ) : ℝ :=
  cellAverageInt h (fun x ↦ φ x t) i

theorem cellAvgTime_def (h : ℝ) (φ : ℝ → ℝ → ℝ) (i : ℤ) (t : ℝ) :
    cellAvgTime h φ i t = cellAverageInt h (fun x ↦ φ x t) i := rfl

/-- Exact semi-discrete finite-volume conservation identity for 1D linear advection: if `0 < h`,
`φ : ℝ → ℝ → ℝ` is $C^1$ on $\mathbb{R} \times \mathbb{R}$, and
$\partial_t \phi(x, t) + u\,\partial_x \phi(x, t) = 0$ everywhere, then for every cell `i : ℤ` and
time `t₀ : ℝ`, the cell average `cellAvgTime h φ i` has time derivative
$-\frac{u}{h}(\phi(x_{i+1/2}, t_0) - \phi(x_{i-1/2}, t_0))$ at `t₀`. -/
theorem semiDiscrete_advection_eq {h u : ℝ} (hh : 0 < h) {φ : ℝ → ℝ → ℝ}
    (hφ : ContDiff ℝ 1 (Function.uncurry φ))
    (hpde : ∀ x t : ℝ, deriv (fun s ↦ φ x s) t + u * deriv (fun y ↦ φ y t) x = 0)
    (i : ℤ) (t₀ : ℝ) :
    HasDerivAt (cellAvgTime h φ i)
      (-(u / h) * (φ (cellRightEdge h i) t₀ - φ (cellLeftEdge h i) t₀)) t₀ := by
  set a : ℝ := cellLeftEdge h i
  set b : ℝ := cellRightEdge h i
  have hab : a < b := cellLeftEdge_lt_cellRightEdge hh i
  have hdiff : Differentiable ℝ (Function.uncurry φ) := hφ.differentiable_one
  have hcont : Continuous (Function.uncurry φ) := hdiff.continuous
  let φt : ℝ → ℝ → ℝ := fun t x ↦ deriv (fun s ↦ φ x s) t
  let φx : ℝ → ℝ → ℝ := fun x t ↦ deriv (fun y ↦ φ y t) x
  have ht_fderiv : ∀ x t : ℝ,
      HasDerivAt (fun s ↦ φ x s) (fderiv ℝ (Function.uncurry φ) (x, t) (0, 1)) t :=
    fun x t ↦ (hdiff (x, t)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t x).prodMk (hasDerivAt_id t))
  have hx_fderiv : ∀ x t : ℝ,
      HasDerivAt (fun y ↦ φ y t) (fderiv ℝ (Function.uncurry φ) (x, t) (1, 0)) x := by
    intro x t
    have hx_line : HasDerivAt (fun y : ℝ ↦ (y, t)) (1, 0) x :=
      (hasDerivAt_id x).prodMk (hasDerivAt_const x t)
    exact (hdiff (x, t)).hasFDerivAt.comp_hasDerivAt x hx_line
  have ht_eq : ∀ x t : ℝ, φt t x = fderiv ℝ (Function.uncurry φ) (x, t) (0, 1) :=
    fun x t ↦ (ht_fderiv x t).deriv
  have hx_eq : ∀ x t : ℝ, φx x t = fderiv ℝ (Function.uncurry φ) (x, t) (1, 0) :=
    fun x t ↦ (hx_fderiv x t).deriv
  have ht_deriv : ∀ x t : ℝ, HasDerivAt (fun s ↦ φ x s) (φt t x) t := fun x t ↦ by
    rw [ht_eq x t]; exact ht_fderiv x t
  have hx_deriv : ∀ x t : ℝ, HasDerivAt (fun y ↦ φ y t) (φx x t) x := fun x t ↦ by
    rw [hx_eq x t]; exact hx_fderiv x t
  have hcont_fderiv :
      Continuous (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ fderiv ℝ (Function.uncurry φ) p.1 p.2) :=
    hφ.continuous_fderiv_apply one_ne_zero
  have hcont_t : Continuous (fun q : ℝ × ℝ ↦ φt q.2 q.1) := by
    have hEq : (fun q : ℝ × ℝ ↦ φt q.2 q.1) =
        fun q : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry φ) q (0, 1) := by
      ext q; exact ht_eq q.1 q.2
    rw [hEq]
    exact hcont_fderiv.comp (continuous_id.prodMk continuous_const)
  have hcont_x : Continuous (fun q : ℝ × ℝ ↦ φx q.1 q.2) := by
    have hEq : (fun q : ℝ × ℝ ↦ φx q.1 q.2) =
        fun q : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry φ) q (1, 0) := by
      ext q; exact hx_eq q.1 q.2
    rw [hEq]
    exact hcont_fderiv.comp (continuous_id.prodMk continuous_const)
  have hK : IsCompact (Set.Icc a b ×ˢ Set.Icc (t₀ - 1) (t₀ + 1)) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hcont_t.continuousOn
  have hs : Set.Icc (t₀ - 1) (t₀ + 1) ∈ nhds t₀ :=
    Icc_mem_nhds (by linarith) (by linarith)
  have hF_meas : ∀ᶠ t in nhds t₀,
      MeasureTheory.AEStronglyMeasurable (fun x ↦ φ x t)
        (MeasureTheory.volume.restrict (Set.uIoc a b)) :=
    Filter.Eventually.of_forall fun t ↦
      (hcont.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
  have hF_int : IntervalIntegrable (fun x ↦ φ x t₀) MeasureTheory.volume a b :=
    (hcont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable a b
  have hF'_meas : MeasureTheory.AEStronglyMeasurable (φt t₀)
      (MeasureTheory.volume.restrict (Set.uIoc a b)) :=
    (hcont_t.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
  have h_bound : ∀ᵐ x ∂MeasureTheory.volume, x ∈ Set.uIoc a b →
      ∀ t ∈ Set.Icc (t₀ - 1) (t₀ + 1), ‖φt t x‖ ≤ C := by
    refine Filter.Eventually.of_forall fun x hx t ht ↦ ?_
    rw [Set.uIoc_of_le hab.le] at hx
    exact hC (x, t) ⟨Set.Ioc_subset_Icc_self hx, ht⟩
  have h_diff : ∀ᵐ x ∂MeasureTheory.volume, x ∈ Set.uIoc a b →
      ∀ t ∈ Set.Icc (t₀ - 1) (t₀ + 1), HasDerivAt (fun s ↦ φ x s) (φt t x) t :=
    Filter.Eventually.of_forall fun x _ t _ ↦ ht_deriv x t
  have hint_deriv : HasDerivAt (fun t ↦ ∫ x in a..b, φ x t) (∫ x in a..b, φt t₀ x) t₀ :=
    (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas hF_int
      hF'_meas h_bound intervalIntegrable_const h_diff).2
  have hφt_neg : (fun x ↦ φt t₀ x) = fun x ↦ (-u) * φx x t₀ := by
    ext x
    have hp := hpde x t₀
    change φt t₀ x + u * φx x t₀ = 0 at hp
    linarith
  have hx_int : IntervalIntegrable (fun x ↦ φx x t₀) MeasureTheory.volume a b :=
    (hcont_x.comp (continuous_id.prodMk continuous_const)).intervalIntegrable a b
  have hftc : ∫ x in a..b, φx x t₀ = φ b t₀ - φ a t₀ :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hx_deriv x t₀) hx_int
  have hint_val : ∫ x in a..b, φt t₀ x = (-u) * (φ b t₀ - φ a t₀) := by
    rw [hφt_neg, intervalIntegral.integral_const_mul, hftc]
  have hcell_eq : cellAvgTime h φ i = fun t ↦ h⁻¹ * ∫ x in a..b, φ x t := by
    ext t
    rw [cellAvgTime_def, cellAverageInt_def, smul_eq_mul]
  rw [hcell_eq]
  refine (hint_deriv.const_mul h⁻¹).congr_deriv ?_
  rw [hint_val]
  ring

/-- Explicit Euler finite-volume advection step
$\bar{\phi}_i^{n+1} = \bar{\phi}_i^n - c\,(\phi_{i + 1/2} - \phi_{i - 1/2})$
at Courant number `c`, where `φHalf j` is the reconstructed interface value $\phi_{j + 1/2}$. -/
@[expose] def advectionStep (c : ℝ) (φ φHalf : ℤ → ℝ) (i : ℤ) : ℝ :=
  φ i - c * (φHalf i - φHalf (i - 1))

theorem advectionStep_def (c : ℝ) (φ φHalf : ℤ → ℝ) (i : ℤ) :
    advectionStep c φ φHalf i = φ i - c * (φHalf i - φHalf (i - 1)) := rfl

/-- Single explicit Euler finite-volume step driven by a cell-interface reconstruction operator
`R : (ℤ → ℝ) → ℤ → ℝ`, where `R φ j` is the reconstructed value $\phi_{j + 1/2}$. -/
@[expose] def advectionSchemeStep (c : ℝ) (R : (ℤ → ℝ) → ℤ → ℝ) (φ : ℤ → ℝ) (i : ℤ) : ℝ :=
  advectionStep c φ (R φ) i

theorem advectionSchemeStep_def (c : ℝ) (R : (ℤ → ℝ) → ℤ → ℝ) (φ : ℤ → ℝ) (i : ℤ) :
    advectionSchemeStep c R φ i = advectionStep c φ (R φ) i := rfl

/-- Multi-step explicit Euler finite-volume evolution after `n` time steps under reconstruction `R`
at Courant number `c`. -/
@[expose] def advectionIter (c : ℝ) (R : (ℤ → ℝ) → ℤ → ℝ) (n : ℕ) (φ : ℤ → ℝ) : ℤ → ℝ :=
  (advectionSchemeStep c R)^[n] φ

theorem advectionIter_def (c : ℝ) (R : (ℤ → ℝ) → ℤ → ℝ) (n : ℕ) (φ : ℤ → ℝ) :
    advectionIter c R n φ = (advectionSchemeStep c R)^[n] φ := rfl

@[simp, grind =]
theorem advectionIter_zero (c : ℝ) (R : (ℤ → ℝ) → ℤ → ℝ) (φ : ℤ → ℝ) :
    advectionIter c R 0 φ = φ := rfl

@[simp, grind =]
theorem advectionIter_succ (c : ℝ) (R : (ℤ → ℝ) → ℤ → ℝ) (n : ℕ) (φ : ℤ → ℝ) :
    advectionIter c R (n + 1) φ = advectionSchemeStep c R (advectionIter c R n φ) :=
  Function.iterate_succ_apply' _ _ _

/-- Constant cell averages with constant interface values are preserved by `advectionStep`. -/
@[simp]
theorem advectionStep_const (c v f0 : ℝ) (i : ℤ) :
    advectionStep c (fun _ ↦ v) (fun _ ↦ f0) i = v := by
  simp [advectionStep]

/-- Identification of `advectionStep` with `NumericalAnalysis.FiniteVolume.conservativeUpdate` for
the linear advection flux $f(\phi) = u\,\phi$ when $h \neq 0$ and $c = u\,\Delta t / h$. -/
theorem advectionStep_eq_conservativeUpdate {c u dt h : ℝ} (hh : h ≠ 0)
    (hc : c = u * dt / h) (φ φHalf : ℤ → ℝ) (i : ℤ) :
    advectionStep c φ φHalf i =
      conservativeUpdate dt h φ (fun k ↦ u * φHalf k) i := by
  rw [advectionStep_def, hc, conservativeUpdate_def, smul_eq_mul]
  field_simp [hh]

end AdvectionDiscretization

/-! ### 3. Perfect Isolated Discontinuities -/

section IsolatedDiscontinuity

/-- Cell `i` contains an increasing perfect isolated discontinuity if
$\dotsb = \bar{\phi}_{i-2} = \bar{\phi}_{i-1} \le \bar{\phi}_i < \bar{\phi}_{i+1} =
\bar{\phi}_{i+2} = \dotsb$. -/
@[expose] def IsPerfectIsolatedDiscontinuity (φ : ℤ → ℝ) (i : ℤ) : Prop :=
  (∀ k : ℤ, k ≤ i - 1 → φ k = φ (i - 1)) ∧ φ (i - 1) ≤ φ i ∧ φ i < φ (i + 1) ∧
    (∀ k : ℤ, i + 1 ≤ k → φ k = φ (i + 1))

theorem isPerfectIsolatedDiscontinuity_def (φ : ℤ → ℝ) (i : ℤ) :
    IsPerfectIsolatedDiscontinuity φ i =
      ((∀ k : ℤ, k ≤ i - 1 → φ k = φ (i - 1)) ∧ φ (i - 1) ≤ φ i ∧ φ i < φ (i + 1) ∧
        (∀ k : ℤ, i + 1 ≤ k → φ k = φ (i + 1))) := rfl

@[simp, grind =]
theorem isPerfectIsolatedDiscontinuity_iff (φ : ℤ → ℝ) (i : ℤ) :
    IsPerfectIsolatedDiscontinuity φ i ↔
      (∀ k : ℤ, k ≤ i - 1 → φ k = φ (i - 1)) ∧ φ (i - 1) ≤ φ i ∧ φ i < φ (i + 1) ∧
        (∀ k : ℤ, i + 1 ≤ k → φ k = φ (i + 1)) := Iff.rfl

/-- Cell `i` contains a decreasing perfect isolated discontinuity if
$\dotsb = \bar{\phi}_{i-2} = \bar{\phi}_{i-1} \ge \bar{\phi}_i > \bar{\phi}_{i+1} =
\bar{\phi}_{i+2} = \dotsb$. -/
@[expose] def IsDecreasingIsolatedDiscontinuity (φ : ℤ → ℝ) (i : ℤ) : Prop :=
  (∀ k : ℤ, k ≤ i - 1 → φ k = φ (i - 1)) ∧ φ i ≤ φ (i - 1) ∧ φ (i + 1) < φ i ∧
    (∀ k : ℤ, i + 1 ≤ k → φ k = φ (i + 1))

theorem isDecreasingIsolatedDiscontinuity_def (φ : ℤ → ℝ) (i : ℤ) :
    IsDecreasingIsolatedDiscontinuity φ i =
      ((∀ k : ℤ, k ≤ i - 1 → φ k = φ (i - 1)) ∧ φ i ≤ φ (i - 1) ∧ φ (i + 1) < φ i ∧
        (∀ k : ℤ, i + 1 ≤ k → φ k = φ (i + 1))) := rfl

@[simp, grind =]
theorem isDecreasingIsolatedDiscontinuity_iff (φ : ℤ → ℝ) (i : ℤ) :
    IsDecreasingIsolatedDiscontinuity φ i ↔
      (∀ k : ℤ, k ≤ i - 1 → φ k = φ (i - 1)) ∧ φ i ≤ φ (i - 1) ∧ φ (i + 1) < φ i ∧
        (∀ k : ℤ, i + 1 ≤ k → φ k = φ (i + 1)) := Iff.rfl

namespace IsPerfectIsolatedDiscontinuity

variable {φ : ℤ → ℝ} {i : ℤ}

/-- All cells at or to the left of `i - 1` share the constant left plateau value `φ (i - 1)`. -/
theorem left_const (h : IsPerfectIsolatedDiscontinuity φ i) {k : ℤ} (hk : k ≤ i - 1) :
    φ k = φ (i - 1) :=
  h.1 k hk

/-- Monotonicity across the left edge of the discontinuity cell: `φ (i - 1) ≤ φ i`. -/
theorem left_le (h : IsPerfectIsolatedDiscontinuity φ i) : φ (i - 1) ≤ φ i :=
  h.2.1

/-- Strict jump across the right edge of the discontinuity cell: `φ i < φ (i + 1)`. -/
theorem lt_right (h : IsPerfectIsolatedDiscontinuity φ i) : φ i < φ (i + 1) :=
  h.2.2.1

/-- All cells at or to the right of `i + 1` share the constant right plateau value `φ (i + 1)`. -/
theorem right_const (h : IsPerfectIsolatedDiscontinuity φ i) {k : ℤ} (hk : i + 1 ≤ k) :
    φ k = φ (i + 1) :=
  h.2.2.2 k hk

/-- Strict jump between the left and right plateau values: `φ (i - 1) < φ (i + 1)`. -/
theorem left_lt_right (h : IsPerfectIsolatedDiscontinuity φ i) : φ (i - 1) < φ (i + 1) :=
  h.2.1.trans_lt h.2.2.1

/-- Strict positivity of the total discontinuity jump `φ (i + 1) - φ (i - 1)`. -/
theorem sub_pos (h : IsPerfectIsolatedDiscontinuity φ i) : 0 < φ (i + 1) - φ (i - 1) :=
  _root_.sub_pos.mpr h.left_lt_right

/-- Nonvanishing of the total discontinuity jump `φ (i + 1) - φ (i - 1)`. -/
theorem sub_ne_zero (h : IsPerfectIsolatedDiscontinuity φ i) : φ (i + 1) - φ (i - 1) ≠ 0 :=
  h.sub_pos.ne'

/-- Every cell value of an isolated discontinuity profile lies in the closed interval
`[φ (i - 1), φ (i + 1)]`. -/
theorem mem_Icc (h : IsPerfectIsolatedDiscontinuity φ i) (k : ℤ) :
    φ k ∈ Set.Icc (φ (i - 1)) (φ (i + 1)) := by
  rcases lt_trichotomy k i with hk | rfl | hk
  · have hk_eq : φ k = φ (i - 1) := h.left_const (by omega)
    rw [hk_eq]
    exact Set.left_mem_Icc.mpr h.left_lt_right.le
  · exact ⟨h.left_le, h.lt_right.le⟩
  · have hk_eq : φ k = φ (i + 1) := h.right_const (by omega)
    rw [hk_eq]
    exact Set.right_mem_Icc.mpr h.left_lt_right.le

end IsPerfectIsolatedDiscontinuity

/-- Sign-reversal duality: `φ` has a decreasing isolated discontinuity at `i` if and only if
`-φ` has an increasing perfect isolated discontinuity at `i`. -/
theorem isDecreasingIsolatedDiscontinuity_iff_neg (φ : ℤ → ℝ) (i : ℤ) :
    IsDecreasingIsolatedDiscontinuity φ i ↔ IsPerfectIsolatedDiscontinuity (fun k ↦ -φ k) i := by
  simp [IsDecreasingIsolatedDiscontinuity, IsPerfectIsolatedDiscontinuity, neg_le_neg_iff,
    neg_lt_neg_iff]

/-- Canonical three-value isolated discontinuity profile taking value `a` on `(-∞, i - 1]`,
`m` at `i`, and `b` on `[i + 1, +∞)`. -/
@[expose] def isolatedDiscontinuityProfile (a m b : ℝ) (i k : ℤ) : ℝ :=
  if k ≤ i - 1 then a else if k = i then m else b

theorem isolatedDiscontinuityProfile_def (a m b : ℝ) (i k : ℤ) :
    isolatedDiscontinuityProfile a m b i k =
      if k ≤ i - 1 then a else if k = i then m else b := rfl

@[simp, grind =]
theorem isolatedDiscontinuityProfile_of_le (a m b : ℝ) {i k : ℤ} (hk : k ≤ i - 1) :
    isolatedDiscontinuityProfile a m b i k = a := by
  simp [isolatedDiscontinuityProfile, hk]

@[simp, grind =]
theorem isolatedDiscontinuityProfile_self (a m b : ℝ) (i : ℤ) :
    isolatedDiscontinuityProfile a m b i i = m := by
  have h1 : ¬ i ≤ i - 1 := by omega
  simp [isolatedDiscontinuityProfile, h1]

@[simp, grind =]
theorem isolatedDiscontinuityProfile_of_ge (a m b : ℝ) {i k : ℤ} (hk : i + 1 ≤ k) :
    isolatedDiscontinuityProfile a m b i k = b := by
  have h1 : ¬ k ≤ i - 1 := by omega
  have h2 : k ≠ i := by omega
  simp [isolatedDiscontinuityProfile, h1, h2]

/-- `isolatedDiscontinuityProfile a m b i` defines a perfect isolated discontinuity at cell `i`
whenever `a ≤ m` and `m < b`. -/
theorem isPerfectIsolatedDiscontinuity_isolatedDiscontinuityProfile {a m b : ℝ}
    (ham : a ≤ m) (hmb : m < b) (i : ℤ) :
    IsPerfectIsolatedDiscontinuity (isolatedDiscontinuityProfile a m b i) i := by
  rw [isPerfectIsolatedDiscontinuity_iff]
  refine ⟨fun k hk ↦ ?_, ?_, ?_, fun k hk ↦ ?_⟩
  · rw [isolatedDiscontinuityProfile_of_le a m b hk,
      isolatedDiscontinuityProfile_of_le a m b le_rfl]
  · rw [isolatedDiscontinuityProfile_of_le a m b le_rfl,
      isolatedDiscontinuityProfile_self a m b i]
    exact ham
  · rw [isolatedDiscontinuityProfile_self a m b i,
      isolatedDiscontinuityProfile_of_ge a m b le_rfl]
    exact hmb
  · rw [isolatedDiscontinuityProfile_of_ge a m b hk,
      isolatedDiscontinuityProfile_of_ge a m b le_rfl]

/-- Concrete non-vacuity witness: the smeared step profile `(0, 1/2, 1)` at cell `0` is a perfect
isolated discontinuity. -/
theorem isPerfectIsolatedDiscontinuity_unitStep :
    IsPerfectIsolatedDiscontinuity (isolatedDiscontinuityProfile 0 (1 / 2) 1 0) 0 :=
  isPerfectIsolatedDiscontinuity_isolatedDiscontinuityProfile (by norm_num) (by norm_num) 0

/-- Concrete non-vacuity witness: the sharp Heaviside step profile `(0, 0, 1)` at cell `0` is a
perfect isolated discontinuity. -/
theorem isPerfectIsolatedDiscontinuity_heaviside :
    IsPerfectIsolatedDiscontinuity (isolatedDiscontinuityProfile 0 0 1 0) 0 :=
  isPerfectIsolatedDiscontinuity_isolatedDiscontinuityProfile (by norm_num) (by norm_num) 0

end IsolatedDiscontinuity

/-! ### 4. Convection Boundedness Criterion Across Discontinuities -/

section ConvectionBoundednessCriterion

/-- Convection boundedness criterion across an isolated discontinuity at cell `i`: the updated
profile `φNext` satisfies
$\dotsb = \bar{\phi}_{i-2}^{n+1} = \bar{\phi}_{i-1}^{n+1} \le \bar{\phi}_i^{n+1} <
\bar{\phi}_{i+1}^{n+1} \le \bar{\phi}_{i+2}^{n+1} = \dotsb$
with undisturbed far-field plateau values $\bar{\phi}_{i-2}^{n+1} = \bar{\phi}_{i-2}^n$ and
$\bar{\phi}_{i+2}^{n+1} = \bar{\phi}_{i+2}^n$. -/
@[expose] def SatisfiesConvectionBoundedness (φ φNext : ℤ → ℝ) (i : ℤ) : Prop :=
  (∀ k : ℤ, k ≤ i - 1 → φNext k = φNext (i - 1)) ∧
    φNext (i - 1) ≤ φNext i ∧ φNext i < φNext (i + 1) ∧ φNext (i + 1) ≤ φNext (i + 2) ∧
    (∀ k : ℤ, i + 2 ≤ k → φNext k = φNext (i + 2)) ∧
    φNext (i - 2) = φ (i - 2) ∧ φNext (i + 2) = φ (i + 2)

theorem satisfiesConvectionBoundedness_def (φ φNext : ℤ → ℝ) (i : ℤ) :
    SatisfiesConvectionBoundedness φ φNext i =
      ((∀ k : ℤ, k ≤ i - 1 → φNext k = φNext (i - 1)) ∧
        φNext (i - 1) ≤ φNext i ∧ φNext i < φNext (i + 1) ∧ φNext (i + 1) ≤ φNext (i + 2) ∧
        (∀ k : ℤ, i + 2 ≤ k → φNext k = φNext (i + 2)) ∧
        φNext (i - 2) = φ (i - 2) ∧ φNext (i + 2) = φ (i + 2)) := rfl

@[simp, grind =]
theorem satisfiesConvectionBoundedness_iff (φ φNext : ℤ → ℝ) (i : ℤ) :
    SatisfiesConvectionBoundedness φ φNext i ↔
      (∀ k : ℤ, k ≤ i - 1 → φNext k = φNext (i - 1)) ∧
        φNext (i - 1) ≤ φNext i ∧ φNext i < φNext (i + 1) ∧ φNext (i + 1) ≤ φNext (i + 2) ∧
        (∀ k : ℤ, i + 2 ≤ k → φNext k = φNext (i + 2)) ∧
        φNext (i - 2) = φ (i - 2) ∧ φNext (i + 2) = φ (i + 2) := Iff.rfl

namespace SatisfiesConvectionBoundedness

variable {φ φNext : ℤ → ℝ} {i : ℤ}

/-- On the left plateau `k ≤ i - 1`, `φNext k` equals the undisturbed left plateau value
`φ (i - 2)`. -/
theorem left_eq (h : SatisfiesConvectionBoundedness φ φNext i) {k : ℤ} (hk : k ≤ i - 1) :
    φNext k = φ (i - 2) :=
  (h.1 k hk).trans ((h.1 (i - 2) (by omega)).symm.trans h.2.2.2.2.2.1)

/-- On the right plateau `i + 2 ≤ k`, `φNext k` equals the undisturbed right plateau value
`φ (i + 2)`. -/
theorem right_eq (h : SatisfiesConvectionBoundedness φ φNext i) {k : ℤ} (hk : i + 2 ≤ k) :
    φNext k = φ (i + 2) :=
  (h.2.2.2.2.1 k hk).trans h.2.2.2.2.2.2

/-- Absence of overshoots and undershoots: if `φ` has a perfect isolated discontinuity at `i` and
`φNext` satisfies the convection boundedness criterion at `i`, then every updated cell value
`φNext k` lies between `φ (i - 1)` and `φ (i + 1)`. -/
theorem no_overshoot_undershoot (hφ : IsPerfectIsolatedDiscontinuity φ i)
    (hcb : SatisfiesConvectionBoundedness φ φNext i) (k : ℤ) :
    φ (i - 1) ≤ φNext k ∧ φNext k ≤ φ (i + 1) := by
  have hL : φNext (i - 1) = φ (i - 1) :=
    (hcb.left_eq le_rfl).trans (hφ.left_const (by omega))
  have hR : φNext (i + 2) = φ (i + 1) :=
    (hcb.right_eq le_rfl).trans (hφ.right_const (by omega))
  rcases lt_trichotomy k i with hk | rfl | hk
  · have hk_eq : φNext k = φ (i - 2) := hcb.left_eq (by omega)
    have hL2 : φ (i - 2) = φ (i - 1) := hφ.left_const (by omega)
    rw [hk_eq, hL2]
    exact ⟨le_rfl, hφ.left_lt_right.le⟩
  · refine ⟨?_, ?_⟩
    · rw [← hL]; exact hcb.2.1
    · rw [← hR]; exact hcb.2.2.1.le.trans hcb.2.2.2.1
  · rcases eq_or_lt_of_le (by omega : i + 1 ≤ k) with rfl | hk2
    · refine ⟨?_, ?_⟩
      · rw [← hL]; exact hcb.2.1.trans hcb.2.2.1.le
      · rw [← hR]; exact hcb.2.2.2.1
    · have hk_eq : φNext k = φ (i + 2) := hcb.right_eq (by omega)
      have hR2 : φ (i + 2) = φ (i + 1) := hφ.right_const (by omega)
      rw [hk_eq, hR2]
      exact ⟨hφ.left_lt_right.le, le_rfl⟩

end SatisfiesConvectionBoundedness

end ConvectionBoundednessCriterion

/-! ### 5. Normalised Variables -/

section NormalisedVariables

/-- Normalised cell average
$\tilde{\phi}_i = \frac{\bar{\phi}_i - \bar{\phi}_{i-1}}{\bar{\phi}_{i+1} - \bar{\phi}_{i-1}}$
at cell `i`. -/
@[expose] noncomputable def normalisedCellAvg (φ : ℤ → ℝ) (i : ℤ) : ℝ :=
  (φ i - φ (i - 1)) / (φ (i + 1) - φ (i - 1))

theorem normalisedCellAvg_def (φ : ℤ → ℝ) (i : ℤ) :
    normalisedCellAvg φ i = (φ i - φ (i - 1)) / (φ (i + 1) - φ (i - 1)) := rfl

/-- Normalised reconstructed interface variable
$\tilde{\phi}_{i+1/2} = \frac{\phi_{i+1/2} - \bar{\phi}_{i-1}}{\bar{\phi}_{i+1} - \bar{\phi}_{i-1}}$
at interface $i + 1/2$. -/
@[expose] noncomputable def normalisedInterfaceVal (φ : ℤ → ℝ) (φHalf : ℝ) (i : ℤ) : ℝ :=
  (φHalf - φ (i - 1)) / (φ (i + 1) - φ (i - 1))

theorem normalisedInterfaceVal_def (φ : ℤ → ℝ) (φHalf : ℝ) (i : ℤ) :
    normalisedInterfaceVal φ φHalf i = (φHalf - φ (i - 1)) / (φ (i + 1) - φ (i - 1)) := rfl

/-- Scale and shift (affine) invariance of `normalisedCellAvg` for any nonzero scaling factor
`a`. -/
theorem normalisedCellAvg_affine {a : ℝ} (ha : a ≠ 0) (b : ℝ) (φ : ℤ → ℝ) (i : ℤ) :
    normalisedCellAvg (fun k ↦ a * φ k + b) i = normalisedCellAvg φ i := by
  rw [normalisedCellAvg_def, normalisedCellAvg_def]
  have hnum : (a * φ i + b) - (a * φ (i - 1) + b) = a * (φ i - φ (i - 1)) := by ring
  have hden : (a * φ (i + 1) + b) - (a * φ (i - 1) + b) = a * (φ (i + 1) - φ (i - 1)) := by ring
  rw [hnum, hden, mul_div_mul_left _ _ ha]

/-- Scale and shift (affine) invariance of `normalisedInterfaceVal` for any nonzero scaling factor
`a`. -/
theorem normalisedInterfaceVal_affine {a : ℝ} (ha : a ≠ 0) (b : ℝ) (φ : ℤ → ℝ) (φHalf : ℝ)
    (i : ℤ) :
    normalisedInterfaceVal (fun k ↦ a * φ k + b) (a * φHalf + b) i =
      normalisedInterfaceVal φ φHalf i := by
  rw [normalisedInterfaceVal_def, normalisedInterfaceVal_def]
  have hnum : (a * φHalf + b) - (a * φ (i - 1) + b) = a * (φHalf - φ (i - 1)) := by ring
  have hden : (a * φ (i + 1) + b) - (a * φ (i - 1) + b) = a * (φ (i + 1) - φ (i - 1)) := by ring
  rw [hnum, hden, mul_div_mul_left _ _ ha]

/-- Closed-form normalised cell average `(m - a) / (b - a)` on the canonical step profile
`isolatedDiscontinuityProfile a m b i`. -/
theorem normalisedCellAvg_isolatedDiscontinuityProfile (a m b : ℝ) (i : ℤ) :
    normalisedCellAvg (isolatedDiscontinuityProfile a m b i) i = (m - a) / (b - a) := by
  rw [normalisedCellAvg_def, isolatedDiscontinuityProfile_self,
    isolatedDiscontinuityProfile_of_le a m b le_rfl,
    isolatedDiscontinuityProfile_of_ge a m b le_rfl]

/-- Nonnegativity of `normalisedCellAvg φ i` across a perfect isolated discontinuity. -/
theorem normalisedCellAvg_nonneg {φ : ℤ → ℝ} {i : ℤ}
    (hφ : IsPerfectIsolatedDiscontinuity φ i) :
    0 ≤ normalisedCellAvg φ i :=
  div_nonneg (sub_nonneg.mpr hφ.left_le) hφ.sub_pos.le

/-- Strict upper bound `normalisedCellAvg φ i < 1` across a perfect isolated discontinuity. -/
theorem normalisedCellAvg_lt_one {φ : ℤ → ℝ} {i : ℤ}
    (hφ : IsPerfectIsolatedDiscontinuity φ i) :
    normalisedCellAvg φ i < 1 :=
  (div_lt_one hφ.sub_pos).mpr (sub_lt_sub_right hφ.lt_right _)

/-- Strict positivity `0 < normalisedCellAvg φ i` when the discontinuity cell value satisfies
`φ (i - 1) < φ i`. -/
theorem normalisedCellAvg_pos {φ : ℤ → ℝ} {i : ℤ}
    (hφ : IsPerfectIsolatedDiscontinuity φ i) (hstrict : φ (i - 1) < φ i) :
    0 < normalisedCellAvg φ i :=
  div_pos (sub_pos.mpr hstrict) hφ.sub_pos

/-- Exact interface value recovery from its normalised variable whenever `φ (i - 1) ≠ φ (i + 1)`:
$\phi_{i+1/2} = \bar{\phi}_{i-1} + (\bar{\phi}_{i+1} - \bar{\phi}_{i-1})\,\tilde{\phi}_{i+1/2}$. -/
theorem interfaceVal_eq_of_normalised {φ : ℤ → ℝ} {φHalf : ℝ} {i : ℤ}
    (hne : φ (i - 1) ≠ φ (i + 1)) :
    φHalf = φ (i - 1) + (φ (i + 1) - φ (i - 1)) * normalisedInterfaceVal φ φHalf i := by
  rw [normalisedInterfaceVal_def, mul_div_cancel₀ _ (sub_ne_zero.mpr hne.symm)]
  ring

end NormalisedVariables

/-! ### 6. Necessary Conditions and Exact NVD Characterization -/

section NVDCharacterization

/-- A cell-interface reconstruction operator `R : (ℤ → ℝ) → ℤ → ℝ` has finite stencil `S : Finset ℤ`
if `R φ j` depends only on the cell averages `{φ (j + k) | k ∈ S}`. -/
@[expose] def HasFiniteStencil (S : Finset ℤ) (R : (ℤ → ℝ) → ℤ → ℝ) : Prop :=
  ∀ φ ψ j, (∀ k ∈ S, φ (j + k) = ψ (j + k)) → R φ j = R ψ j

theorem hasFiniteStencil_def (S : Finset ℤ) (R : (ℤ → ℝ) → ℤ → ℝ) :
    HasFiniteStencil S R = (∀ φ ψ j, (∀ k ∈ S, φ (j + k) = ψ (j + k)) → R φ j = R ψ j) := rfl

@[simp, grind =]
theorem hasFiniteStencil_iff (S : Finset ℤ) (R : (ℤ → ℝ) → ℤ → ℝ) :
    HasFiniteStencil S R ↔ ∀ φ ψ j, (∀ k ∈ S, φ (j + k) = ψ (j + k)) → R φ j = R ψ j := Iff.rfl

/-- A cell-interface reconstruction operator `R` is constant-consistent if it reproduces every
spatially constant cell-average profile `fun _ ↦ v` identically. -/
@[expose] def IsConstantConsistent (R : (ℤ → ℝ) → ℤ → ℝ) : Prop :=
  ∀ v j, R (fun _ ↦ v) j = v

theorem isConstantConsistent_def (R : (ℤ → ℝ) → ℤ → ℝ) :
    IsConstantConsistent R = (∀ v j, R (fun _ ↦ v) j = v) := rfl

@[simp, grind =]
theorem isConstantConsistent_iff (R : (ℤ → ℝ) → ℤ → ℝ) :
    IsConstantConsistent R ↔ ∀ v j, R (fun _ ↦ v) j = v := Iff.rfl

private lemma flux_const_left_of_convectionBoundedness {c : ℝ} (hc0 : 0 < c)
    {φ φNext φHalf : ℤ → ℝ} {i : ℤ} (hφ : IsPerfectIsolatedDiscontinuity φ i)
    (hNext : ∀ j, φNext j = advectionStep c φ φHalf j)
    (hcb : SatisfiesConvectionBoundedness φ φNext i)
    (hex : ∃ k ≤ i - 1, φHalf k = φ (i - 1)) :
    φHalf (i - 1) = φ (i - 1) := by
  have hstep : ∀ j ≤ i - 1, φHalf j = φHalf (j - 1) := by
    intro j hj
    have h1 : φNext j = φ (i - 1) := (hcb.left_eq hj).trans (hφ.left_const (by omega))
    have h2 : φNext j = φ (i - 1) - c * (φHalf j - φHalf (j - 1)) := by
      rw [hNext j, advectionStep_def, hφ.left_const hj]
    have hmul : c * (φHalf j - φHalf (j - 1)) = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hc0.ne')
  obtain ⟨k, hk_le, hk_eq⟩ := hex
  obtain ⟨n, hn⟩ : ∃ n : ℕ, i - 1 = k + n := ⟨(i - 1 - k).toNat, by omega⟩
  have hconst : ∀ m : ℕ, k + m ≤ i - 1 → φHalf (k + m) = φ (i - 1) := by
    intro m
    induction m with
    | zero =>
      intro _
      simpa using hk_eq
    | succ m ih =>
      intro hm
      have hprev : φHalf (k + m) = φ (i - 1) := ih (by omega)
      have hstep_m := hstep (k + (m + 1 : ℕ)) hm
      have hidx : k + (m + 1 : ℕ) - 1 = k + m := by omega
      rwa [hidx, hprev] at hstep_m
  have hres := hconst n (by omega)
  rwa [← hn] at hres

private lemma flux_const_right_of_convectionBoundedness {c : ℝ} (hc0 : 0 < c)
    {φ φNext φHalf : ℤ → ℝ} {i : ℤ} (hφ : IsPerfectIsolatedDiscontinuity φ i)
    (hNext : ∀ j, φNext j = advectionStep c φ φHalf j)
    (hcb : SatisfiesConvectionBoundedness φ φNext i)
    (hex : ∃ k ≥ i + 1, φHalf k = φ (i + 1)) :
    φHalf (i + 1) = φ (i + 1) := by
  have hstep : ∀ j ≥ i + 1, φHalf (j + 1) = φHalf j := by
    intro j hj
    have h1 : φNext (j + 1) = φ (i + 1) :=
      (hcb.right_eq (by omega)).trans (hφ.right_const (by omega))
    have h2 : φNext (j + 1) = φ (i + 1) - c * (φHalf (j + 1) - φHalf j) := by
      rw [hNext (j + 1), advectionStep_def, hφ.right_const (by omega), add_sub_cancel_right]
    have hmul : c * (φHalf (j + 1) - φHalf j) = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hc0.ne')
  obtain ⟨k, hk_ge, hk_eq⟩ := hex
  obtain ⟨n, hn⟩ : ∃ n : ℕ, k = (i + 1) + n := ⟨(k - (i + 1)).toNat, by omega⟩
  have hconst : ∀ m : ℕ, φHalf ((i + 1) + m) = φHalf (i + 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hstep_m := hstep ((i + 1) + m) (by omega)
      have hidx : (i + 1) + (m + 1 : ℕ) = ((i + 1) + m) + 1 := by omega
      rwa [hidx, hstep_m]
  have hres := hconst n
  rw [← hn, hk_eq] at hres
  exact hres.symm

/-- Necessary NVD conditions for the convection boundedness criterion across an isolated
discontinuity: if $0 < c$, cell `i` contains a perfect isolated discontinuity, `φNext` is given
by `advectionStep c φ φHalf` with matching far-field plateau fluxes, and
`SatisfiesConvectionBoundedness φ φNext i` holds, then
$\tilde{\phi}_{i+1/2} \le \frac{1}{c}\,\tilde{\phi}_i$ and $\tilde{\phi}_{i+1/2} \le 1$. -/
theorem convectionBoundedness_necessary {c : ℝ} (hc0 : 0 < c)
    {φ φNext φHalf : ℤ → ℝ} {i : ℤ} (hφ : IsPerfectIsolatedDiscontinuity φ i)
    (hNext : ∀ j, φNext j = advectionStep c φ φHalf j)
    (hcb : SatisfiesConvectionBoundedness φ φNext i)
    (hexL : ∃ k ≤ i - 1, φHalf k = φ (i - 1))
    (hexR : ∃ k ≥ i + 1, φHalf k = φ (i + 1)) :
    normalisedInterfaceVal φ (φHalf i) i ≤ (1 / c) * normalisedCellAvg φ i ∧
      normalisedInterfaceVal φ (φHalf i) i ≤ 1 := by
  have hHalfL : φHalf (i - 1) = φ (i - 1) :=
    flux_const_left_of_convectionBoundedness hc0 hφ hNext hcb hexL
  have hHalfR : φHalf (i + 1) = φ (i + 1) :=
    flux_const_right_of_convectionBoundedness hc0 hφ hNext hcb hexR
  have hD : 0 < φ (i + 1) - φ (i - 1) := hφ.sub_pos
  have hNextL : φNext (i - 1) = φ (i - 1) :=
    (hcb.left_eq le_rfl).trans (hφ.left_const (by omega))
  have hNextI : φNext i = φ i - c * (φHalf i - φ (i - 1)) := by
    rw [hNext i, advectionStep_def, hHalfL]
  have hNextI1 : φNext (i + 1) = φ (i + 1) - c * (φ (i + 1) - φHalf i) := by
    rw [hNext (i + 1), advectionStep_def, add_sub_cancel_right, hHalfR]
  have hNextR : φNext (i + 2) = φ (i + 1) :=
    (hcb.right_eq le_rfl).trans (hφ.right_const (by omega))
  have hineq1 : c * (φHalf i - φ (i - 1)) ≤ φ i - φ (i - 1) := by
    have hle := hcb.2.1
    rw [hNextL, hNextI] at hle
    linarith
  have hineq2 : φHalf i ≤ φ (i + 1) := by
    have hle := hcb.2.2.2.1
    rw [hNextI1, hNextR] at hle
    have hmul : 0 ≤ c * (φ (i + 1) - φHalf i) := by linarith
    have hsub : 0 ≤ φ (i + 1) - φHalf i := nonneg_of_mul_nonneg_right hmul hc0
    linarith
  refine ⟨?_, ?_⟩
  · rw [normalisedInterfaceVal_def, normalisedCellAvg_def]
    have hdiv : (c * (φHalf i - φ (i - 1))) / (φ (i + 1) - φ (i - 1)) ≤
        (φ i - φ (i - 1)) / (φ (i + 1) - φ (i - 1)) :=
      div_le_div_of_nonneg_right hineq1 hD.le
    have hc_mul : c * ((φHalf i - φ (i - 1)) / (φ (i + 1) - φ (i - 1))) ≤
        (φ i - φ (i - 1)) / (φ (i + 1) - φ (i - 1)) := by
      rwa [mul_div_assoc']
    rw [one_div]
    exact (le_inv_mul_iff₀ hc0).mpr hc_mul
  · rw [normalisedInterfaceVal_def, div_le_one hD]
    linarith

/-- Necessary NVD conditions for any finite-stencil, constant-consistent reconstruction scheme `R`
satisfying the convection boundedness criterion across an isolated discontinuity at Courant number
$0 < c$. -/
theorem convectionBoundedness_necessary_of_finiteStencil {c : ℝ} (hc0 : 0 < c)
    {S : Finset ℤ} {R : (ℤ → ℝ) → ℤ → ℝ} (hS : HasFiniteStencil S R)
    (hC : IsConstantConsistent R) {φ : ℤ → ℝ} {i : ℤ}
    (hφ : IsPerfectIsolatedDiscontinuity φ i)
    (hcb : SatisfiesConvectionBoundedness φ (advectionSchemeStep c R φ) i) :
    normalisedInterfaceVal φ (R φ i) i ≤ (1 / c) * normalisedCellAvg φ i ∧
      normalisedInterfaceVal φ (R φ i) i ≤ 1 := by
  have hexL : ∃ k ≤ i - 1, R φ k = φ (i - 1) := by
    by_cases hne : S.Nonempty
    · refine ⟨min (i - 1) (i - 1 - S.max' hne), min_le_left _ _, ?_⟩
      have hmatch : ∀ s ∈ S, φ (min (i - 1) (i - 1 - S.max' hne) + s) = φ (i - 1) := by
        intro s hs
        have hs_le : s ≤ S.max' hne := S.le_max' s hs
        exact hφ.left_const (by omega)
      rw [hS φ (fun _ ↦ φ (i - 1)) _ hmatch, hC]
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne
      refine ⟨i - 1, le_rfl, ?_⟩
      rw [hS φ (fun _ ↦ φ (i - 1)) (i - 1) (fun s hs ↦ absurd hs (Finset.notMem_empty s)), hC]
  have hexR : ∃ k ≥ i + 1, R φ k = φ (i + 1) := by
    by_cases hne : S.Nonempty
    · refine ⟨max (i + 1) (i + 1 - S.min' hne), le_max_left _ _, ?_⟩
      have hmatch : ∀ s ∈ S, φ (max (i + 1) (i + 1 - S.min' hne) + s) = φ (i + 1) := by
        intro s hs
        have hmin_le : S.min' hne ≤ s := S.min'_le s hs
        exact hφ.right_const (by omega)
      rw [hS φ (fun _ ↦ φ (i + 1)) _ hmatch, hC]
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne
      refine ⟨i + 1, le_rfl, ?_⟩
      rw [hS φ (fun _ ↦ φ (i + 1)) (i + 1) (fun s hs ↦ absurd hs (Finset.notMem_empty s)), hC]
  exact convectionBoundedness_necessary hc0 hφ (fun _ ↦ rfl) hcb hexL hexR

/-- Sufficient NVD conditions for the convection boundedness criterion across an isolated
discontinuity: if $0 < c < 1$, `φ` has a perfect isolated discontinuity at `i`, the plateau fluxes
match `φ (i - 1)` on `k ≤ i - 1` and `φ (i + 1)` on `k ≥ i + 1`, and
$\tilde{\phi}_i \le \tilde{\phi}_{i+1/2} \le \min(\frac{1}{c}\tilde{\phi}_i, 1)$, then
`advectionStep c φ φHalf` satisfies `SatisfiesConvectionBoundedness φ _ i`. -/
theorem satisfiesConvectionBoundedness_of_nvd {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    {φ φHalf : ℤ → ℝ} {i : ℤ} (hφ : IsPerfectIsolatedDiscontinuity φ i)
    (hHalfL : ∀ k ≤ i - 1, φHalf k = φ (i - 1))
    (hHalfR : ∀ k ≥ i + 1, φHalf k = φ (i + 1))
    (hnvdLow : normalisedCellAvg φ i ≤ normalisedInterfaceVal φ (φHalf i) i)
    (hnvdCfl : normalisedInterfaceVal φ (φHalf i) i ≤ (1 / c) * normalisedCellAvg φ i)
    (hnvdTop : normalisedInterfaceVal φ (φHalf i) i ≤ 1) :
    SatisfiesConvectionBoundedness φ (advectionStep c φ φHalf) i := by
  have hD : 0 < φ (i + 1) - φ (i - 1) := hφ.sub_pos
  have hφ_le_half : φ i ≤ φHalf i := by
    rw [normalisedCellAvg_def, normalisedInterfaceVal_def] at hnvdLow
    have hsub := (div_le_div_iff_of_pos_right hD).mp hnvdLow
    linarith
  have hc_mul_le : c * (φHalf i - φ (i - 1)) ≤ φ i - φ (i - 1) := by
    rw [normalisedInterfaceVal_def, normalisedCellAvg_def, one_div] at hnvdCfl
    have hc_mul : c * ((φHalf i - φ (i - 1)) / (φ (i + 1) - φ (i - 1))) ≤
        (φ i - φ (i - 1)) / (φ (i + 1) - φ (i - 1)) :=
      (le_inv_mul_iff₀ hc0).mp hnvdCfl
    rw [mul_div_assoc'] at hc_mul
    exact (div_le_div_iff_of_pos_right hD).mp hc_mul
  have hhalf_le_R : φHalf i ≤ φ (i + 1) := by
    rw [normalisedInterfaceVal_def, div_le_one hD] at hnvdTop
    linarith
  have hleft : ∀ k ≤ i - 1, advectionStep c φ φHalf k = φ (i - 1) := by
    intro k hk
    rw [advectionStep_def, hφ.left_const hk, hHalfL k hk, hHalfL (k - 1) (by omega)]
    ring
  have hright : ∀ k ≥ i + 2, advectionStep c φ φHalf k = φ (i + 1) := by
    intro k hk
    rw [advectionStep_def, hφ.right_const (by omega), hHalfR k (by omega),
      hHalfR (k - 1) (by omega)]
    ring
  have hNextI : advectionStep c φ φHalf i = φ i - c * (φHalf i - φ (i - 1)) := by
    rw [advectionStep_def, hHalfL (i - 1) le_rfl]
  have hNextI1 : advectionStep c φ φHalf (i + 1) = φ (i + 1) - c * (φ (i + 1) - φHalf i) := by
    rw [advectionStep_def, add_sub_cancel_right, hHalfR (i + 1) le_rfl]
  rw [satisfiesConvectionBoundedness_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    rw [hleft k hk, hleft (i - 1) le_rfl]
  · rw [hleft (i - 1) le_rfl, hNextI]
    linarith
  · rw [hNextI, hNextI1]
    have hdiff : (φ (i + 1) - c * (φ (i + 1) - φHalf i)) -
        (φ i - c * (φHalf i - φ (i - 1))) =
        (1 - c) * (φ (i + 1) - φ i) + c * (φHalf i - φ i) +
          c * (φHalf i - φ (i - 1)) := by
      ring
    have t1 : 0 < (1 - c) * (φ (i + 1) - φ i) :=
      mul_pos (sub_pos.mpr hc1) (sub_pos.mpr hφ.lt_right)
    have t2 : 0 ≤ c * (φHalf i - φ i) :=
      mul_nonneg hc0.le (sub_nonneg.mpr hφ_le_half)
    have t3 : 0 ≤ c * (φHalf i - φ (i - 1)) :=
      mul_nonneg hc0.le (sub_nonneg.mpr (hφ.left_le.trans hφ_le_half))
    linarith
  · rw [hNextI1, hright (i + 2) le_rfl]
    have t : 0 ≤ c * (φ (i + 1) - φHalf i) :=
      mul_nonneg hc0.le (sub_nonneg.mpr hhalf_le_R)
    linarith
  · intro k hk
    rw [hright k hk, hright (i + 2) le_rfl]
  · rw [hleft (i - 2) (by omega)]
    exact (hφ.left_const (by omega)).symm
  · rw [hright (i + 2) le_rfl]
    exact (hφ.right_const (by omega)).symm

/-- Exact NVD characterization of the convection boundedness criterion across an isolated
discontinuity when $\tilde{\phi}_i \le \tilde{\phi}_{i+1/2}$:
`SatisfiesConvectionBoundedness φ (advectionStep c φ φHalf) i` holds if and only if
$\tilde{\phi}_{i+1/2} \le \frac{1}{c}\,\tilde{\phi}_i$ and $\tilde{\phi}_{i+1/2} \le 1$. -/
theorem satisfiesConvectionBoundedness_iff_nvd {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    {φ φHalf : ℤ → ℝ} {i : ℤ} (hφ : IsPerfectIsolatedDiscontinuity φ i)
    (hHalfL : ∀ k ≤ i - 1, φHalf k = φ (i - 1))
    (hHalfR : ∀ k ≥ i + 1, φHalf k = φ (i + 1))
    (hnvdLow : normalisedCellAvg φ i ≤ normalisedInterfaceVal φ (φHalf i) i) :
    SatisfiesConvectionBoundedness φ (advectionStep c φ φHalf) i ↔
      normalisedInterfaceVal φ (φHalf i) i ≤ (1 / c) * normalisedCellAvg φ i ∧
        normalisedInterfaceVal φ (φHalf i) i ≤ 1 := by
  refine ⟨fun hcb ↦ ?_, fun ⟨hcfl, htop⟩ ↦ ?_⟩
  · exact convectionBoundedness_necessary hc0 hφ (fun _ ↦ rfl) hcb
      ⟨i - 1, le_rfl, hHalfL (i - 1) le_rfl⟩ ⟨i + 1, le_rfl, hHalfR (i + 1) le_rfl⟩
  · exact satisfiesConvectionBoundedness_of_nvd hc0 hc1 hφ hHalfL hHalfR hnvdLow hcfl htop

/-- First-order upwind cell-interface reconstruction $\phi_{j + 1/2} = \bar{\phi}_j$ for positive
advection speed. -/
@[expose] def upwindRecon (φ : ℤ → ℝ) (j : ℤ) : ℝ :=
  φ j

theorem upwindRecon_def (φ : ℤ → ℝ) (j : ℤ) : upwindRecon φ j = φ j := rfl

/-- `upwindRecon` uses the single-cell stencil `{0}`. -/
theorem hasFiniteStencil_upwindRecon : HasFiniteStencil ({0} : Finset ℤ) upwindRecon := by
  intro φ ψ j h
  simpa [upwindRecon] using h 0 (Finset.mem_singleton_self 0)

/-- `upwindRecon` is constant-consistent. -/
theorem isConstantConsistent_upwindRecon : IsConstantConsistent upwindRecon :=
  fun _ _ ↦ rfl

/-- Positive witness: the first-order upwind scheme satisfies the convection boundedness criterion
across any perfect isolated discontinuity for every Courant number `0 < c < 1`. -/
theorem upwind_satisfiesConvectionBoundedness {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    {φ : ℤ → ℝ} {i : ℤ} (hφ : IsPerfectIsolatedDiscontinuity φ i) :
    SatisfiesConvectionBoundedness φ (advectionSchemeStep c upwindRecon φ) i := by
  change SatisfiesConvectionBoundedness φ (advectionStep c φ (upwindRecon φ)) i
  have hnorm : normalisedInterfaceVal φ (upwindRecon φ i) i = normalisedCellAvg φ i := rfl
  refine satisfiesConvectionBoundedness_of_nvd hc0 hc1 hφ
    (fun k hk ↦ hφ.left_const hk) (fun k hk ↦ hφ.right_const hk) (by rw [hnorm]) ?_ ?_
  · rw [hnorm]
    have h1c : 1 ≤ 1 / c := one_le_one_div hc0 hc1.le
    calc normalisedCellAvg φ i = 1 * normalisedCellAvg φ i := (one_mul _).symm
      _ ≤ (1 / c) * normalisedCellAvg φ i :=
          mul_le_mul_of_nonneg_right h1c (normalisedCellAvg_nonneg hφ)
  · rw [hnorm]
    exact (normalisedCellAvg_lt_one hφ).le

/-- Concrete zero-hypothesis positive witness: the first-order upwind scheme at Courant number
`c = 1 / 2` satisfies the convection boundedness criterion on the smeared step profile. -/
theorem upwind_half_satisfiesConvectionBoundedness :
    SatisfiesConvectionBoundedness (isolatedDiscontinuityProfile 0 (1 / 2) 1 0)
      (advectionSchemeStep (1 / 2) upwindRecon
        (isolatedDiscontinuityProfile 0 (1 / 2) 1 0)) 0 :=
  upwind_satisfiesConvectionBoundedness (by norm_num) (by norm_num)
    isPerfectIsolatedDiscontinuity_unitStep

/-- Lax–Wendroff cell-interface reconstruction
$\phi_{j + 1/2} = \frac{1 + c}{2}\bar{\phi}_j + \frac{1 - c}{2}\bar{\phi}_{j+1}$
at Courant number `c`. -/
@[expose] noncomputable def laxWendroffRecon (c : ℝ) (φ : ℤ → ℝ) (j : ℤ) : ℝ :=
  ((1 + c) / 2) * φ j + ((1 - c) / 2) * φ (j + 1)

theorem laxWendroffRecon_def (c : ℝ) (φ : ℤ → ℝ) (j : ℤ) :
    laxWendroffRecon c φ j = ((1 + c) / 2) * φ j + ((1 - c) / 2) * φ (j + 1) := rfl

/-- `laxWendroffRecon c` uses the two-cell stencil `{0, 1}`. -/
theorem hasFiniteStencil_laxWendroffRecon (c : ℝ) :
    HasFiniteStencil ({0, 1} : Finset ℤ) (laxWendroffRecon c) := by
  intro φ ψ j h
  have h0 : φ j = ψ j := by simpa using h 0 (by decide)
  have h1 : φ (j + 1) = ψ (j + 1) := h 1 (by decide)
  rw [laxWendroffRecon_def, laxWendroffRecon_def, h0, h1]

/-- `laxWendroffRecon c` is constant-consistent for every `c : ℝ`. -/
theorem isConstantConsistent_laxWendroffRecon (c : ℝ) :
    IsConstantConsistent (laxWendroffRecon c) := by
  intro v j
  rw [laxWendroffRecon_def]
  ring

/-- The finite-volume step with `laxWendroffRecon c` coincides with the three-point second-order
Lax–Wendroff linear stencil scheme on `{-1, 0, 1}`. -/
theorem advectionSchemeStep_laxWendroffRecon_eq_linearStencilStep (c : ℝ) (φ : ℤ → ℝ) (j : ℤ) :
    advectionSchemeStep c (laxWendroffRecon c) φ j =
      linearStencilStep ({(-1 : ℤ), 0, 1} : Finset ℤ)
        (fun k ↦ if k = -1 then (c + c ^ 2) / 2
          else if k = 0 then 1 - c ^ 2
          else if k = 1 then (c ^ 2 - c) / 2
          else 0) φ j := by
  let w : ℤ → ℝ := fun k ↦
    if k = -1 then (c + c ^ 2) / 2
    else if k = 0 then 1 - c ^ 2
    else if k = 1 then (c ^ 2 - c) / 2
    else 0
  have hw_neg1 : w (-1) = (c + c ^ 2) / 2 := by simp [w]
  have hw_zero : w 0 = 1 - c ^ 2 := by simp [w]
  have hw_one : w 1 = (c ^ 2 - c) / 2 := by simp [w]
  rw [advectionSchemeStep_def, advectionStep_def, laxWendroffRecon_def, laxWendroffRecon_def,
    linearStencilStep_def]
  change φ j - c * (((1 + c) / 2 * φ j + (1 - c) / 2 * φ (j + 1)) -
      ((1 + c) / 2 * φ (j - 1) + (1 - c) / 2 * φ (j - 1 + 1))) =
    ∑ k ∈ ({(-1 : ℤ), 0, 1} : Finset ℤ), w k * φ (j + k)
  rw [Finset.sum_insert (by decide : (-1 : ℤ) ∉ ({0, 1} : Finset ℤ)),
    Finset.sum_insert (by decide : (0 : ℤ) ∉ ({1} : Finset ℤ)), Finset.sum_singleton,
    hw_neg1, hw_zero, hw_one]
  have hj1 : j - 1 + 1 = j := by omega
  have hj2 : j + (-1 : ℤ) = j - 1 := by omega
  have hj3 : j + (0 : ℤ) = j := by omega
  have hj4 : j + (1 : ℤ) = j + 1 := by omega
  rw [hj1, hj2, hj3, hj4]
  ring

/-- Negative witness: for every fractional Courant number `0 < c < 1`, the second-order
Lax–Wendroff scheme violates the convection boundedness criterion across the sharp unit step
`isolatedDiscontinuityProfile 0 0 1 0`. -/
theorem laxWendroff_violates_convectionBoundedness {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    ¬ SatisfiesConvectionBoundedness (isolatedDiscontinuityProfile 0 0 1 0)
      (advectionSchemeStep c (laxWendroffRecon c)
        (isolatedDiscontinuityProfile 0 0 1 0)) 0 := by
  intro hcb
  have hnec := convectionBoundedness_necessary_of_finiteStencil hc0
    (hasFiniteStencil_laxWendroffRecon c) (isConstantConsistent_laxWendroffRecon c)
    isPerfectIsolatedDiscontinuity_heaviside hcb
  have havg : normalisedCellAvg (isolatedDiscontinuityProfile 0 0 1 0) 0 = 0 := by
    rw [normalisedCellAvg_isolatedDiscontinuityProfile]
    ring
  have hval : normalisedInterfaceVal (isolatedDiscontinuityProfile 0 0 1 0)
      (laxWendroffRecon c (isolatedDiscontinuityProfile 0 0 1 0) 0) 0 = (1 - c) / 2 := by
    rw [normalisedInterfaceVal_def, laxWendroffRecon_def,
      isolatedDiscontinuityProfile_of_le 0 0 1 le_rfl,
      isolatedDiscontinuityProfile_self 0 0 1 0,
      isolatedDiscontinuityProfile_of_ge 0 0 1 le_rfl]
    ring
  have hle := hnec.1
  rw [havg, hval, mul_zero] at hle
  linarith

/-- Concrete zero-hypothesis negative witness: at Courant number `c = 1 / 2`, the Lax–Wendroff
scheme violates the convection boundedness criterion across the sharp unit step. -/
theorem laxWendroff_half_violates_convectionBoundedness :
    ¬ SatisfiesConvectionBoundedness (isolatedDiscontinuityProfile 0 0 1 0)
      (advectionSchemeStep (1 / 2) (laxWendroffRecon (1 / 2))
        (isolatedDiscontinuityProfile 0 0 1 0)) 0 :=
  laxWendroff_violates_convectionBoundedness (by norm_num) (by norm_num)

end NVDCharacterization

end Papers.arxiv_2411_06152
