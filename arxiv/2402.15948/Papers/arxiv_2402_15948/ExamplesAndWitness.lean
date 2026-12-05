module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Danlin Li, Johannes Milz, "Criticality
   measure-based error estimates for infinite dimensional optimization", arXiv:2402.15948,
   https://arxiv.org/abs/2402.15948, DOI: https://doi.org/10.1137/24M1647023. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Danlin Li and Johannes Milz,
"Criticality measure-based error estimates for infinite dimensional optimization",
arXiv:2402.15948 (v1, February 23, 2024), https://arxiv.org/abs/2402.15948
(published in SIAM Journal on Numerical Analysis, https://doi.org/10.1137/24m1647023).
Original paper copyright (c) 2024 Danlin Li and Johannes Milz, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors or copyright holders is implied.
See Papers/arxiv-2402.15948/README.md for full attribution details.
-/

public import Papers.arxiv_2402_15948.ErrorEstimates
public import Papers.arxiv_2402_15948.GapEstimates
public import Papers.arxiv_2402_15948.ImplicitPDE
public import Papers.arxiv_2402_15948.SparsityBox

import PaperLib.Analysis.PDE.NeumannEvolution.Spectral
import PaperLib.Analysis.Sobolev.Duality.Basic
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import TauCeti.Analysis.Sobolev.W1p.Interval.Basic
import TauCeti.Analysis.Sobolev.W1p.Zero
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Sparsity-Box Verification, Order-Optimality Examples, and 1D Elliptic Problem Witness

This module completes the formalization of `arXiv:2402.15948v1` by connecting the abstract
criticality-measure error estimates (`ErrorEstimates`, `GapEstimates`), implicit PDE state operators
(`ImplicitPDE`), and $P_0$ finite-element projection/proximity bounds (`PiecewiseConstantMesh`,
`SparsityBox`) on concrete function spaces and PDE-constrained optimization problems:

1. **Verification of Gelfand-projection, proximity-approximation, and box-projection hypotheses
   for $P_0$ discretizations (`Section 5.2`, `\label{subsect:sparsity}`)**:
   * `isGelfandProjection_p0Submodule`: instantiates `IsGelfandProjection` for the canonical
     Sobolev embedding $H^1(\Omega) \hookrightarrow L^2(\Omega)$ (`TauCeti.W1p.valueL`) and $P_0$
     control subspaces `p0Submodule` with linear error rate $\rho_\Pi(h) = c_\Pi h$.
   * `isProxApproximation_sparsityBoxReg` and `isProjApproximation_Icc`: instantiate
     `IsProxApproximation` and `IsProjApproximation` for bilateral $H^1(\Omega)$ box bounds
     $l_{H^1} \le u_{H^1}$ with linear error rate
     $\rho_{\mathrm{prox}}(h) = c_\Pi (\|\nabla l_{H^1}\|_{L^2(\Omega)} +
     \|\nabla u_{H^1}\|_{L^2(\Omega)}) h$.
2. **Exact order-optimality calculations for Theorems 1 and 2 (`Example 1`,
   `\label{example:normbased}`, and `Example 2`)**:
   * Over $\Omega = (0, 1)$ (`unitIntervalOpens`) discretized by `equidistantUnitMesh n` ($h = 1/n$)
     with $\xi(x) = -x$, $\mathbf{1}(x) = 1$, $\beta = 0$, $\tau = 1$, and $u_h^* = \Pi_h \xi$,
     `starProjection_negCoordLp_ae_eq` computes $(\Pi_h \xi)(x) = -(2j + 1)/(2n)$ on
     $(j/n, (j+1)/n)$.
   * `setIntegral_abs_negCoordLp_sub_starProjection` proves the exact $L^1(0,1)$ integral identity
     $\int_0^1 |\xi(x) - (\Pi_h \xi)(x)|\,\mathrm{d}x = n \cdot (h^2 / 4) = h / 4$, while
     `norm_negCoordLp_sub_starProjection` proves the exact $L^2(0,1)$ norm
     $\|\xi - \Pi_h \xi\|_{L^2(0,1)} = h / (2\sqrt{3})$.
   * `example_normbased_and_canbased_exact` evaluates $\chi_{\mathrm{nor}, h}(v_h^*; 1) = 0$,
     $\chi_{\mathrm{can}, h}(u_h^*; 1) = 0$, and
     $\chi_{\mathrm{nor}}(v_h^*; 1) = \chi_{\mathrm{can}}(u_h^*; 1) =
     \|\xi - \Pi_h \xi\|_{L^2(0,1)} = h / (2\sqrt{3})$, confirming $\Theta(h)$ sharpness.
3. **Joint intended-domain non-vacuity witness (`Section 6.1`, `\label{subsec:linearproblem}`)**:
   * Over $\Omega = (0, 1)$, state space $Y = H_0^1(0,1)$ (`TauCeti.w1p0Submodule`), control space
     $U = L^2(0,1)$, $\widehat{U} = H^1(0,1)$, bilinear form
     $a(y, v) = \int_0^1 y'(x) v'(x)\,\mathrm{d}x$ (`dirichletForm1D`, proved coercive via the
     1D Poincaré inequality `norm_value_le_norm_gradient_of_mem_w1p0Submodule`), and the exact
     Section 6.1 parameters $\beta = 0.001$, $l(x) = -1$, $u(x) = 1 + (1/10)\sin(2\pi x)$, and
     $\widehat{y}(x) = 100 x^2$, `section6_linearProblem_joint_witness` proves that
     `IsInfiniteDimOptProblem`, `IsDiscretizedOptProblem`, `IsGelfandProjection`,
     `IsProxApproximation`, `IsProjApproximation`, and `IsUniformlyBoundedGrad` are
     simultaneously inhabited.

## Main declarations

* `isGelfandProjection_p0Submodule`, `isProxApproximation_sparsityBoxReg`,
  `isProjApproximation_Icc`: Section 5.2 verification of Gelfand-projection, proximity-operator,
  and box-projection error rates for $P_0$ discretizations.
* `unitIntervalOpens`, `negCoordLp`, `oneUnitLp`, `starProjection_negCoordLp_ae_eq`,
  `setIntegral_abs_negCoordLp_sub_starProjection`, `norm_negCoordLp_sub_starProjection`,
  `example_normbased_and_canbased_exact`: Example 1 (`\label{example:normbased}`) and Example 2
  exact criticality measure evaluations and $\Theta(h)$ sharpness.
* `dirichletForm1D`, `norm_value_le_norm_gradient_of_mem_w1p0Submodule`,
  `isCoercive_dirichletForm1D`, `section6LinearUpperBound`, `section6LinearDesiredState`,
  `section6_linearProblem_joint_witness`: Section 6.1 (`\label{subsec:linearproblem}`) 1D linear
  elliptic PDE-constrained optimization problem jointly inhabiting all standing and error-estimate
  hypotheses.

## Source correspondence

Read against `ErrorEstimates4PDE-arXiv.tex` (`arXiv:2402.15948v1`):

* Section 4.1, Example 1 (`\label{example:normbased}`, lines 957–1021) and Section 4.2, Example 2
  (lines 1123–1132): `unitIntervalOpens`, `negCoordLp`, `oneUnitLp`,
  `starProjection_negCoordLp_ae_eq`, `setIntegral_abs_negCoordLp_sub_starProjection`,
  `norm_negCoordLp_sub_starProjection`, `example_normbased_and_canbased_exact`.
* Section 5.2 (`\label{subsect:sparsity}`, lines 1488–1530): `isGelfandProjection_p0Submodule`,
  `isProxApproximation_sparsityBoxReg`, `isProjApproximation_Icc`.
* Section 6.1 (`\label{subsec:linearproblem}`, lines 1631–1651): `dirichletForm1D`,
  `norm_value_le_norm_gradient_of_mem_w1p0Submodule`, `isCoercive_dirichletForm1D`,
  `section6LinearUpperBound`, `section6LinearDesiredState`,
  `section6_linearProblem_joint_witness`.

## Formalization notes

* **Example 1 (`\label{example:normbased}`, `arXiv:2402.15948v1`, Section 4.1, line 1014) and
  Example 2 (Section 4.2, line 1127)**:
  For $\xi(x) = -x$ on $(0, 1)$ and $n$ equidistant cells of width $h = 1/n$, line 1014 writes
  $\|\xi - \Pi_h \xi\|_{L^2(0,1)} = n \cdot (h^2 / 4) = h / 4$ (repeated in line 1127). The value
  $n \cdot (h^2 / 4) = h / 4$ is the $L^1(0,1)$ norm
  (`setIntegral_abs_negCoordLp_sub_starProjection`), whereas the $L^2(0,1)$ norm is
  $h / (2\sqrt{3})$ (`norm_negCoordLp_sub_starProjection`). Both criticality measures satisfy
  $\chi_{\mathrm{nor}}(v_h^*; 1) = \chi_{\mathrm{can}}(u_h^*; 1) = \|\xi - \Pi_h \xi\|_{L^2(0,1)} =
  h / (2\sqrt{3})$ (`example_normbased_and_canbased_exact`), so the $\Theta(h)$ order-optimality
  conclusions of Theorems 1 and 2 remain valid.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal NNReal InnerProductSpace intervalIntegral

namespace Papers.arxiv_2402_15948

/-! ### 1. Section 5.2 verification of Gelfand-projection and proximity error rates -/

section SparsityBoxVerification

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Section 5.2 verification of `IsGelfandProjection` for $P_0$ finite-element spaces**:
for any open bounded domain `Omega : Opens E` and mesh family `(cells h)` satisfying
`HasP0PoincareBound Omega hBounded (cells h) h c_Pi` (`0 ≤ c_Pi`) for $h > 0$, the canonical
Sobolev value embedding $H^1(\Omega) \hookrightarrow L^2(\Omega)$ (`TauCeti.W1p.valueL`) and
piecewise-constant subspaces `p0Submodule Omega hBounded (cells h)` satisfy `IsGelfandProjection`
with linear error rate $\rho_\Pi(h) = c_\Pi h$. -/
theorem isGelfandProjection_p0Submodule (Omega : Opens E)
    (hBounded : Bornology.IsBounded (Omega : Set E)) (cells : ℝ → Finset (Set E))
    {c_Pi : ℝ} (hc_Pi : 0 ≤ c_Pi)
    (hP : ∀ h > 0, HasP0PoincareBound Omega hBounded (cells h) h c_Pi) :
    IsGelfandProjection (fun h ↦ p0Submodule Omega hBounded (cells h))
      (TauCeti.W1p.valueL (mu := volume) (Omega := Omega) (p := 2))
      (fun h ↦ c_Pi * h) := by
  refine isGelfandProjection_iff.mpr ⟨inferInstance,
    TauCeti.W1p.surjective_inclusionInDoubleDual (by norm_num) ENNReal.coe_ne_top,
    fun u v huv ↦ TauCeti.W1p.ext_value (by simpa only [TauCeti.W1p.valueL_apply] using huv),
    TauCeti.PDE.denseRange_valueL_two Omega,
    isErrorRate_const_mul hc_Pi,
    fun v h hh ↦ ?_⟩
  rw [TauCeti.W1p.valueL_apply, norm_sub_rev]
  exact ((hP h hh).norm_sub_starProjection_le v).trans
    (mul_le_mul_of_nonneg_left (TauCeti.W1p.norm_gradient_le v) (mul_nonneg hc_Pi hh.le))

/-- **Section 5.2 verification of `IsProxApproximation` for bilateral $H^1(\Omega)$ box bounds**:
under shape-regular convex-cell meshes with `HasP0PoincareBound`, for $\beta \ge 0$, $\tau > 0$,
and $l_{H^1}, u_{H^1} \in H^1(\Omega)$ with $l \le u$, the continuous sparsity-box regularizer
`sparsityBoxReg` and its $P_0$ discretization `discSparsityBoxReg` satisfy `IsProxApproximation`
with linear error rate
$\rho_{\mathrm{prox}}(h) = c_\Pi (\|\nabla l_{H^1}\|_{L^2(\Omega)} +
\|\nabla u_{H^1}\|_{L^2(\Omega)}) h$. -/
theorem isProxApproximation_sparsityBoxReg (Omega : Opens E)
    (hBounded : Bornology.IsBounded (Omega : Set E)) (cells : ℝ → Finset (Set E))
    (h_mesh : ℝ → ℝ) {υ σ c_Pi : ℝ} (hc_Pi : 0 ≤ c_Pi)
    (hh_mesh : ∀ h > 0, h_mesh h ≤ h)
    (hMesh : ∀ h > 0, IsConvexCellMeshWith Omega (cells h) (h_mesh h) υ σ)
    (hP : ∀ h > 0, HasP0PoincareBound Omega hBounded (cells h) (h_mesh h) c_Pi)
    {l_H1 u_H1 : TauCeti.W1p volume Omega 2}
    (hl_le_u : TauCeti.W1p.value l_H1 ≤ TauCeti.W1p.value u_H1)
    {β τ : ℝ} (hβ : 0 ≤ β) (hτ : 0 < τ) :
    IsProxApproximation (fun h ↦ p0Submodule Omega hBounded (cells h))
      (sparsityBoxReg Omega β (TauCeti.W1p.value l_H1) (TauCeti.W1p.value u_H1))
      (fun h ↦ discSparsityBoxReg Omega hBounded (cells h) β
        ((p0Submodule Omega hBounded (cells h)).starProjection (TauCeti.W1p.value l_H1))
        ((p0Submodule Omega hBounded (cells h)).starProjection (TauCeti.W1p.value u_H1)))
      τ
      (fun h ↦ c_Pi * (‖TauCeti.W1p.gradient l_H1‖ + ‖TauCeti.W1p.gradient u_H1‖) * h) := by
  have hconst : 0 ≤ c_Pi * (‖TauCeti.W1p.gradient l_H1‖ + ‖TauCeti.W1p.gradient u_H1‖) :=
    mul_nonneg hc_Pi (add_nonneg (norm_nonneg _) (norm_nonneg _))
  refine isProxApproximation_iff.mpr
    ⟨isErrorRate_const_mul hconst, fun h hh v_h ↦ ?_⟩
  calc ‖proxHilbert
          (erealScaleInv
            (sparsityBoxReg Omega β (TauCeti.W1p.value l_H1) (TauCeti.W1p.value u_H1)) τ)
          (v_h : Lp ℝ 2 (volume.restrict (Omega : Set E))) -
        ((proxHilbert
          (erealScaleInv
            (discSparsityBoxReg Omega hBounded (cells h) β
              ((p0Submodule Omega hBounded (cells h)).starProjection (TauCeti.W1p.value l_H1))
              ((p0Submodule Omega hBounded (cells h)).starProjection (TauCeti.W1p.value u_H1)))
            τ)
          v_h : p0Submodule Omega hBounded (cells h)) :
          Lp ℝ 2 (volume.restrict (Omega : Set E)))‖
      ≤ c_Pi * h_mesh h * (‖TauCeti.W1p.gradient l_H1‖ + ‖TauCeti.W1p.gradient u_H1‖) :=
        norm_proxHilbert_sparsityBoxReg_sub_discSparsityBoxReg_le (hMesh h hh) (hP h hh)
          hl_le_u hβ hτ v_h
    _ = c_Pi * (‖TauCeti.W1p.gradient l_H1‖ + ‖TauCeti.W1p.gradient u_H1‖) * h_mesh h := by ring
    _ ≤ c_Pi * (‖TauCeti.W1p.gradient l_H1‖ + ‖TauCeti.W1p.gradient u_H1‖) * h :=
        mul_le_mul_of_nonneg_left (hh_mesh h hh) hconst

/-- **Section 5.2 verification of `IsProjApproximation` for bilateral $H^1(\Omega)$ box sets**:
under convex-cell meshes with `HasP0PoincareBound`, the $L^2(\Omega)$ box set
$U_{\mathrm{ad}} = [l, u]$ satisfies `IsProjApproximation` with linear error rate
$\rho_{\mathrm{proj}}(h) = c_\Pi (\|\nabla l_{H^1}\|_{L^2(\Omega)} +
\|\nabla u_{H^1}\|_{L^2(\Omega)}) h$. -/
theorem isProjApproximation_Icc (Omega : Opens E)
    (hBounded : Bornology.IsBounded (Omega : Set E)) (cells : ℝ → Finset (Set E))
    (h_mesh : ℝ → ℝ) {υ σ c_Pi : ℝ} (hc_Pi : 0 ≤ c_Pi)
    (hh_mesh : ∀ h > 0, h_mesh h ≤ h)
    (hMesh : ∀ h > 0, IsConvexCellMeshWith Omega (cells h) (h_mesh h) υ σ)
    (hP : ∀ h > 0, HasP0PoincareBound Omega hBounded (cells h) (h_mesh h) c_Pi)
    {l_H1 u_H1 : TauCeti.W1p volume Omega 2}
    (hl_le_u : TauCeti.W1p.value l_H1 ≤ TauCeti.W1p.value u_H1) :
    IsProjApproximation (fun h ↦ p0Submodule Omega hBounded (cells h))
      (Set.Icc (TauCeti.W1p.value l_H1) (TauCeti.W1p.value u_H1))
      (fun h ↦ c_Pi * (‖TauCeti.W1p.gradient l_H1‖ + ‖TauCeti.W1p.gradient u_H1‖) * h) := by
  have hconst : 0 ≤ c_Pi * (‖TauCeti.W1p.gradient l_H1‖ + ‖TauCeti.W1p.gradient u_H1‖) :=
    mul_nonneg hc_Pi (add_nonneg (norm_nonneg _) (norm_nonneg _))
  refine isProjApproximation_iff.mpr
    ⟨isErrorRate_const_mul hconst, fun h hh v_h ↦ ?_⟩
  calc ‖projHilbert (Set.Icc (TauCeti.W1p.value l_H1) (TauCeti.W1p.value u_H1))
          (v_h : Lp ℝ 2 (volume.restrict (Omega : Set E))) -
        projHilbert
          ((p0Submodule Omega hBounded (cells h)).starProjection ''
            Set.Icc (TauCeti.W1p.value l_H1) (TauCeti.W1p.value u_H1))
          (v_h : Lp ℝ 2 (volume.restrict (Omega : Set E)))‖
      ≤ c_Pi * h_mesh h * (‖TauCeti.W1p.gradient l_H1‖ + ‖TauCeti.W1p.gradient u_H1‖) :=
        norm_projHilbert_Icc_sub_projHilbert_image_starProjection_le (hMesh h hh) (hP h hh)
          hl_le_u v_h
    _ = c_Pi * (‖TauCeti.W1p.gradient l_H1‖ + ‖TauCeti.W1p.gradient u_H1‖) * h_mesh h := by ring
    _ ≤ c_Pi * (‖TauCeti.W1p.gradient l_H1‖ + ‖TauCeti.W1p.gradient u_H1‖) * h :=
        mul_le_mul_of_nonneg_left (hh_mesh h hh) hconst

end SparsityBoxVerification

/-! ### 2. Examples 1 and 2: Order-optimality on $(0, 1)$ with equidistant $P_0$ meshes -/

section OrderOptimalityExamples

/-- The open unit interval $(0, 1) \subset \mathbb{R}$. -/
def unitIntervalOpens : Opens ℝ := ⟨Set.Ioo 0 1, isOpen_Ioo⟩

private instance instIsFiniteMeasureUnitInterval :
    IsFiniteMeasure (volume.restrict (unitIntervalOpens : Set ℝ)) :=
  isFiniteMeasure_restrict_of_isBounded unitIntervalOpens (Metric.isBounded_Ioo 0 1)

/-- The lower bound control $\xi(x) = -x$ in $L^2(0, 1)$ from Example 1
(`\label{example:normbased}`). -/
def negCoordLp : Lp ℝ 2 (volume.restrict (unitIntervalOpens : Set ℝ)) :=
  (MemLp.of_bound
    (μ := volume.restrict (unitIntervalOpens : Set ℝ))
    (p := 2)
    (f := fun x : ℝ ↦ -x)
    continuous_neg.aestronglyMeasurable
    1
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      rw [Real.norm_eq_abs, abs_neg, abs_of_pos hx.1]
      exact hx.2.le)).toLp (fun x : ℝ ↦ -x)

/-- Almost-everywhere pointwise representative of `negCoordLp`. -/
theorem negCoordLp_ae_eq :
    (negCoordLp : ℝ → ℝ) =ᵐ[volume.restrict (unitIntervalOpens : Set ℝ)] fun x : ℝ ↦ -x :=
  MemLp.coeFn_toLp _

/-- The constant upper bound / linear objective gradient $\mathbf{1}(x) = 1$ in $L^2(0, 1)$. -/
def oneUnitLp : Lp ℝ 2 (volume.restrict (unitIntervalOpens : Set ℝ)) :=
  Lp.const 2 (volume.restrict (unitIntervalOpens : Set ℝ)) (1 : ℝ)

/-- Almost-everywhere pointwise representative of `oneUnitLp`. -/
theorem oneUnitLp_ae_eq :
    (oneUnitLp : ℝ → ℝ) =ᵐ[volume.restrict (unitIntervalOpens : Set ℝ)] fun _ : ℝ ↦ (1 : ℝ) :=
  Lp.coeFn_const 2 (volume.restrict (unitIntervalOpens : Set ℝ)) (1 : ℝ)

/-- Pointwise a.e. inequality $\xi \le \mathbf{1}$ on $(0, 1)$. -/
theorem negCoordLp_le_oneUnitLp : negCoordLp ≤ oneUnitLp := by
  rw [← Lp.coeFn_le]
  filter_upwards [negCoordLp_ae_eq, oneUnitLp_ae_eq, ae_restrict_mem measurableSet_Ioo]
    with x hx h1 hxI
  rw [hx, h1]
  linarith [hxI.1, hxI.2]

/-- Pointwise a.e. nonpositivity $\xi \le 0$ on $(0, 1)$. -/
theorem negCoordLp_nonpos : negCoordLp ≤ 0 := by
  rw [← Lp.coeFn_le]
  filter_upwards [negCoordLp_ae_eq, Lp.coeFn_zero ℝ 2 (volume.restrict (unitIntervalOpens : Set ℝ)),
    ae_restrict_mem measurableSet_Ioo] with x hx h0 hxI
  rw [hx, h0, Pi.zero_apply]
  linarith [hxI.1]

/-- On each equidistant subinterval $(j/n, (j+1)/n)$ ($j < n$, $1 \le n$), the $P_0$ orthogonal
projection $\Pi_h \xi$ of $\xi(x) = -x$ equals the cell midpoint value $-(2j + 1)/(2n)$ a.e. -/
theorem starProjection_negCoordLp_ae_eq
    (hBounded : Bornology.IsBounded (unitIntervalOpens : Set ℝ))
    {n j : ℕ} (hj : j < n) :
    ((p0Submodule unitIntervalOpens hBounded (equidistantUnitMesh n)).starProjection
        negCoordLp : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo ((j : ℝ) / n) (((j : ℝ) + 1) / n))]
      fun _ ↦ -((2 * (j : ℝ) + 1) / (2 * (n : ℝ))) := by
  have hn : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  set a : ℝ := (j : ℝ) / n
  set b : ℝ := ((j : ℝ) + 1) / n
  have hab : a ≤ b := div_le_div_of_nonneg_right (by linarith) hn_pos.le
  have hsub : Set.Ioo a b ⊆ (unitIntervalOpens : Set ℝ) := by
    intro x hx
    refine ⟨lt_of_le_of_lt (div_nonneg (Nat.cast_nonneg j) hn_pos.le) hx.1, lt_of_lt_of_le hx.2 ?_⟩
    rw [div_le_one hn_pos]
    exact_mod_cast Nat.succ_le_of_lt hj
  have hae_sub : (negCoordLp : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo a b)] fun x : ℝ ↦ -x :=
    ae_restrict_of_ae_restrict_of_subset hsub negCoordLp_ae_eq
  have havg : ⨍ x in Set.Ioo a b, negCoordLp x = -((2 * (j : ℝ) + 1) / (2 * (n : ℝ))) := by
    rw [setAverage_eq, integral_congr_ae hae_sub, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hab, intervalIntegral.integral_neg, integral_id,
      Real.volume_real_Ioo_of_le hab]
    dsimp only [a, b]
    have hba : ((j : ℝ) + 1) / n - (j : ℝ) / n = 1 / (n : ℝ) := by field_simp [hn_ne]; ring
    rw [hba, smul_eq_mul]
    field_simp [hn_ne]
    ring
  have hcell := starProjection_equidistantUnitMesh_ae_eq hBounded hj negCoordLp
  change ((p0Submodule unitIntervalOpens hBounded (equidistantUnitMesh n)).starProjection
      negCoordLp : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo ((j : ℝ) / n) (((j : ℝ) + 1) / n))]
    fun _ ↦ ⨍ x in Set.Ioo ((j : ℝ) / n) (((j : ℝ) + 1) / n), negCoordLp x at hcell
  filter_upwards [hcell] with x hx
  rw [hx, havg]

private lemma integral_Ioo_abs_neg_sub_midpoint {a b : ℝ} (hab : a ≤ b) :
    ∫ x in Set.Ioo a b, |-x - -((a + b) / 2)| = (b - a) ^ 2 / 4 := by
  let m : ℝ := (a + b) / 2
  have ham : a ≤ m := by dsimp only [m]; linarith
  have hmb : m ≤ b := by dsimp only [m]; linarith
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab,
    ← intervalIntegral.integral_add_adjacent_intervals
      (a := a) (b := m) (c := b)
      (Continuous.intervalIntegrable (by fun_prop) a m)
      (Continuous.intervalIntegrable (by fun_prop) m b)]
  have h1 : ∫ x in a..m, |-x - -m| = ∫ x in a..m, (m - x) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le ham] at hx
    rw [sub_neg_eq_add, abs_of_nonneg (by linarith [hx.2])]
    ring
  have h2 : ∫ x in m..b, |-x - -m| = ∫ x in m..b, (x - m) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le hmb] at hx
    rw [sub_neg_eq_add, abs_of_nonpos (by linarith [hx.1])]
    ring
  have h1_int : ∫ x in a..m, (m - x) = (m - a) ^ 2 / 2 := by
    have hderiv : ∀ x ∈ Set.uIcc a m,
        HasDerivAt (fun t : ℝ ↦ -((m - t) ^ 2 / 2)) (m - x) x := fun x _ ↦ by
      have hd : HasDerivAt (fun t : ℝ ↦ m - t) (-1) x := by
        simpa using (hasDerivAt_id x).const_sub m
      convert ((hd.pow 2).div_const (2 : ℝ)).neg using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) a m)]
    ring
  have h2_int : ∫ x in m..b, (x - m) = (b - m) ^ 2 / 2 := by
    have hderiv : ∀ x ∈ Set.uIcc m b,
        HasDerivAt (fun t : ℝ ↦ (t - m) ^ 2 / 2) (x - m) x := fun x _ ↦ by
      have hd : HasDerivAt (fun t : ℝ ↦ t - m) 1 x := (hasDerivAt_id x).sub_const m
      convert (hd.pow 2).div_const (2 : ℝ) using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) m b)]
    ring
  rw [h1, h2, h1_int, h2_int]
  dsimp only [m]
  ring

private lemma integral_Ioo_sq_neg_sub_midpoint {a b : ℝ} (hab : a ≤ b) :
    ∫ x in Set.Ioo a b, (-x - -((a + b) / 2)) ^ 2 = (b - a) ^ 3 / 12 := by
  let m : ℝ := (a + b) / 2
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab]
  have hderiv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun t : ℝ ↦ (t - m) ^ 3 / 3) ((-x - -m) ^ 2) x := fun x _ ↦ by
    have hd : HasDerivAt (fun t : ℝ ↦ t - m) 1 x := (hasDerivAt_id x).sub_const m
    convert (hd.pow 3).div_const (3 : ℝ) using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) a b)]
  dsimp only [m]
  ring

private lemma intervalIntegral_eq_sum_equidistant_prefix {n : ℕ} (hn : 1 ≤ n)
    {f : ℝ → ℝ} (hf : IntegrableOn f (Set.Ioo 0 1)) :
    ∀ m ≤ n, ∫ x in (0 : ℝ)..((m : ℝ) / n), f x =
      ∑ j ∈ Finset.range m, ∫ x in ((j : ℝ) / n)..(((j : ℝ) + 1) / n), f x := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hf_int : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → IntervalIntegrable f volume a b := by
    intro a b ha hab hb
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab]
    exact hf.mono_set (fun x hx ↦ ⟨lt_of_le_of_lt ha hx.1, lt_of_lt_of_le hx.2 hb⟩)
  intro m hm
  induction m with
  | zero => simp
  | succ k ih =>
    have hk : k ≤ n := Nat.le_of_succ_le hm
    have hk_le : (k : ℝ) / n ≤ ((k + 1 : ℕ) : ℝ) / n :=
      div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hn_pos.le
    have hk1_le : ((k + 1 : ℕ) : ℝ) / n ≤ 1 := by
      rw [div_le_one hn_pos]; exact_mod_cast hm
    rw [Finset.sum_range_succ, ← ih hk,
      ← intervalIntegral.integral_add_adjacent_intervals
        (hf_int 0 ((k : ℝ) / n) le_rfl (div_nonneg (Nat.cast_nonneg k) hn_pos.le)
          (hk_le.trans hk1_le))
        (hf_int ((k : ℝ) / n) (((k + 1 : ℕ) : ℝ) / n)
          (div_nonneg (Nat.cast_nonneg k) hn_pos.le) hk_le hk1_le)]
    push_cast
    rfl

private lemma setIntegral_Ioo_eq_sum_equidistant {n : ℕ} (hn : 1 ≤ n)
    {f : ℝ → ℝ} (hf : IntegrableOn f (Set.Ioo 0 1)) :
    ∫ x in Set.Ioo (0 : ℝ) 1, f x =
      ∑ j ∈ Finset.range n, ∫ x in Set.Ioo ((j : ℝ) / n) (((j : ℝ) + 1) / n), f x := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  have h1 : (1 : ℝ) = (n : ℝ) / n := (div_self hn_ne).symm
  conv_lhs => rw [h1]
  rw [intervalIntegral_eq_sum_equidistant_prefix hn hf n le_rfl]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hab : (j : ℝ) / n ≤ ((j : ℝ) + 1) / n :=
    div_le_div_of_nonneg_right (by linarith) hn_pos.le
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]

/-- **Exact $L^1(0, 1)$ projection error in Example 1**: for $\xi(x) = -x$ on $(0, 1)$ and $n \ge 1$
equidistant intervals of width $h = 1 / n$,
$\int_0^1 |\xi(x) - (\Pi_h \xi)(x)|\,\mathrm{d}x = n \cdot (h^2 / 4) = (1 / 4) h$. -/
theorem setIntegral_abs_negCoordLp_sub_starProjection
    (hBounded : Bornology.IsBounded (unitIntervalOpens : Set ℝ))
    {n : ℕ} (hn : 1 ≤ n) :
    ∫ x in (unitIntervalOpens : Set ℝ),
      |(negCoordLp - (p0Submodule unitIntervalOpens hBounded
        (equidistantUnitMesh n)).starProjection negCoordLp) x| =
      (1 / 4 : ℝ) * (1 / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  set d := negCoordLp -
    (p0Submodule unitIntervalOpens hBounded (equidistantUnitMesh n)).starProjection negCoordLp
  have hint : IntegrableOn (fun x : ℝ ↦ |d x|) (Set.Ioo 0 1) :=
    ((Lp.memLp d).integrable one_le_two).abs
  change ∫ x in Set.Ioo (0 : ℝ) 1, |d x| = (1 / 4 : ℝ) * (1 / (n : ℝ))
  rw [setIntegral_Ioo_eq_sum_equidistant hn hint]
  have hterm : ∀ j ∈ Finset.range n,
      ∫ x in Set.Ioo ((j : ℝ) / n) (((j : ℝ) + 1) / n), |d x| =
        (1 / (n : ℝ)) ^ 2 / 4 := by
    intro j hj
    rw [Finset.mem_range] at hj
    set a : ℝ := (j : ℝ) / n
    set b : ℝ := ((j : ℝ) + 1) / n
    have hab : a ≤ b := div_le_div_of_nonneg_right (by linarith) hn_pos.le
    have hsub : Set.Ioo a b ⊆ (unitIntervalOpens : Set ℝ) := by
      intro x hx
      refine ⟨lt_of_le_of_lt (div_nonneg (Nat.cast_nonneg j) hn_pos.le) hx.1,
        lt_of_lt_of_le hx.2 ?_⟩
      rw [div_le_one hn_pos]; exact_mod_cast Nat.succ_le_of_lt hj
    have hae : (fun x : ℝ ↦ |d x|) =ᵐ[volume.restrict (Set.Ioo a b)]
        fun x : ℝ ↦ |-x - -((a + b) / 2)| := by
      have hd_sub := ae_restrict_of_ae_restrict_of_subset hsub (Lp.coeFn_sub negCoordLp
        ((p0Submodule unitIntervalOpens hBounded (equidistantUnitMesh n)).starProjection
          negCoordLp))
      have hxi := ae_restrict_of_ae_restrict_of_subset hsub negCoordLp_ae_eq
      have hproj := starProjection_negCoordLp_ae_eq hBounded hj
      filter_upwards [hd_sub, hxi, hproj] with x hdx hxx hpx
      rw [hdx, Pi.sub_apply, hxx, hpx]
      have hmid : (a + b) / 2 = (2 * (j : ℝ) + 1) / (2 * (n : ℝ)) := by
        dsimp only [a, b]; field_simp [hn_ne]; ring
      rw [hmid]
    rw [integral_congr_ae hae, integral_Ioo_abs_neg_sub_midpoint hab]
    dsimp only [a, b]
    have hba : ((j : ℝ) + 1) / n - (j : ℝ) / n = 1 / (n : ℝ) := by field_simp [hn_ne]; ring
    rw [hba]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp [hn_ne]

/-- **Exact $L^2(0, 1)$ projection error in Examples 1 and 2**: for $\xi(x) = -x$ on $(0, 1)$ and
$n \ge 1$ equidistant intervals of width $h = 1 / n$,
$\|\xi - \Pi_h \xi\|_{L^2(0,1)} = h / (2\sqrt{3})$. -/
theorem norm_negCoordLp_sub_starProjection
    (hBounded : Bornology.IsBounded (unitIntervalOpens : Set ℝ))
    {n : ℕ} (hn : 1 ≤ n) :
    ‖negCoordLp - (p0Submodule unitIntervalOpens hBounded
        (equidistantUnitMesh n)).starProjection negCoordLp‖ =
      (1 / (n : ℝ)) / (2 * Real.sqrt 3) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  set d := negCoordLp -
    (p0Submodule unitIntervalOpens hBounded (equidistantUnitMesh n)).starProjection negCoordLp
  have hint : IntegrableOn (fun x : ℝ ↦ ‖d x‖ ^ 2) (Set.Ioo 0 1) :=
    (Lp.memLp d).norm.integrable_sq
  have hsq : ‖d‖ ^ 2 = (1 / (n : ℝ)) ^ 2 / 12 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq d]
    change ∫ x in Set.Ioo (0 : ℝ) 1, ‖d x‖ ^ 2 = (1 / (n : ℝ)) ^ 2 / 12
    rw [setIntegral_Ioo_eq_sum_equidistant hn hint]
    have hterm : ∀ j ∈ Finset.range n,
        ∫ x in Set.Ioo ((j : ℝ) / n) (((j : ℝ) + 1) / n), ‖d x‖ ^ 2 =
          (1 / (n : ℝ)) ^ 3 / 12 := by
      intro j hj
      rw [Finset.mem_range] at hj
      set a : ℝ := (j : ℝ) / n
      set b : ℝ := ((j : ℝ) + 1) / n
      have hab : a ≤ b := div_le_div_of_nonneg_right (by linarith) hn_pos.le
      have hsub : Set.Ioo a b ⊆ (unitIntervalOpens : Set ℝ) := by
        intro x hx
        refine ⟨lt_of_le_of_lt (div_nonneg (Nat.cast_nonneg j) hn_pos.le) hx.1,
          lt_of_lt_of_le hx.2 ?_⟩
        rw [div_le_one hn_pos]; exact_mod_cast Nat.succ_le_of_lt hj
      have hae : (fun x : ℝ ↦ ‖d x‖ ^ 2) =ᵐ[volume.restrict (Set.Ioo a b)]
          fun x : ℝ ↦ (-x - -((a + b) / 2)) ^ 2 := by
        have hd_sub := ae_restrict_of_ae_restrict_of_subset hsub (Lp.coeFn_sub negCoordLp
          ((p0Submodule unitIntervalOpens hBounded (equidistantUnitMesh n)).starProjection
            negCoordLp))
        have hxi := ae_restrict_of_ae_restrict_of_subset hsub negCoordLp_ae_eq
        have hproj := starProjection_negCoordLp_ae_eq hBounded hj
        filter_upwards [hd_sub, hxi, hproj] with x hdx hxx hpx
        rw [hdx, Pi.sub_apply, hxx, hpx, Real.norm_eq_abs, sq_abs]
        have hmid : (a + b) / 2 = (2 * (j : ℝ) + 1) / (2 * (n : ℝ)) := by
          dsimp only [a, b]; field_simp [hn_ne]; ring
        rw [hmid]
      rw [integral_congr_ae hae, integral_Ioo_sq_neg_sub_midpoint hab]
      dsimp only [a, b]
      have hba : ((j : ℝ) + 1) / n - (j : ℝ) / n = 1 / (n : ℝ) := by field_simp [hn_ne]; ring
      rw [hba]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp [hn_ne]
  have hrhs_nn : 0 ≤ (1 / (n : ℝ)) / (2 * Real.sqrt 3) := by positivity
  have hrhs_sq : ((1 / (n : ℝ)) / (2 * Real.sqrt 3)) ^ 2 = (1 / (n : ℝ)) ^ 2 / 12 := by
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    ring
  nlinarith [norm_nonneg d, hsq, hrhs_sq]

/-- Ambient control space $U = L^2(0, 1)$ on `unitIntervalOpens`. -/
abbrev L2UnitInterval := Lp ℝ 2 (volume.restrict (unitIntervalOpens : Set ℝ))

/-- **Exact criticality measure evaluations in Example 1 (`\label{example:normbased}`) and
Example 2**: over $\Omega = (0, 1)$ discretized by `equidistantUnitMesh n` ($n \ge 1$, $h = 1/n$)
with $\xi(x) = -x$, $\mathbf{1}(x) = 1$, $\beta = 0$, $\tau = 1$, linear objective
$\widehat{J}(u) = \langle \mathbf{1}, u \rangle_{L^2(0,1)}$,
$\psi = \mathrm{sparsityBoxReg}\ \Omega\ 0\ \xi\ \mathbf{1}$,
$\psi_h = \mathrm{discSparsityBoxReg}\ \Omega\ \dots\ 0\ (\Pi_h \xi)\ (\Pi_h \mathbf{1})$,
$u_h^* = \Pi_h \xi$, and $v_h^* = u_h^* - \mathbf{1}$:
1. $\mathrm{prox}_{\psi_h}(v_h^*) = u_h^*$ and $\mathrm{prox}_{\psi}(v_h^*) = \xi$,
2. $\chi_{\mathrm{nor}, h}(v_h^*; 1) = 0$ and $\chi_{\mathrm{can}, h}(u_h^*; 1) = 0$,
3. $\chi_{\mathrm{nor}}(v_h^*; 1) = \|\xi - \Pi_h \xi\|_{L^2(0,1)} = h / (2\sqrt{3})$, and
4. $\chi_{\mathrm{can}}(u_h^*; 1) = \|\xi - \Pi_h \xi\|_{L^2(0,1)} = h / (2\sqrt{3})$. -/
theorem example_normbased_and_canbased_exact
    (hBounded : Bornology.IsBounded (unitIntervalOpens : Set ℝ))
    {n : ℕ} (hn : 1 ≤ n) :
    let U_h : ℝ → Submodule ℝ L2UnitInterval := fun _ ↦
      p0Submodule unitIntervalOpens hBounded (equidistantUnitMesh n)
    let J : L2UnitInterval × L2UnitInterval → ℝ := fun p ↦ ⟪oneUnitLp, p.2⟫_ℝ
    let S : L2UnitInterval → L2UnitInterval := fun _ ↦ 0
    let S_h : (h : ℝ) → L2UnitInterval → U_h h := fun _ _ ↦ 0
    let ψ : L2UnitInterval → EReal := sparsityBoxReg unitIntervalOpens 0 negCoordLp oneUnitLp
    let ψ_h : (h : ℝ) → U_h h → EReal := fun _ ↦
      discSparsityBoxReg unitIntervalOpens hBounded (equidistantUnitMesh n) 0
        ((p0Submodule unitIntervalOpens hBounded (equidistantUnitMesh n)).starProjection negCoordLp)
        ((p0Submodule unitIntervalOpens hBounded (equidistantUnitMesh n)).starProjection oneUnitLp)
    let uStar_h : U_h (1 / (n : ℝ)) :=
      (p0Submodule unitIntervalOpens hBounded (equidistantUnitMesh n)).orthogonalProjectionOnto
        negCoordLp
    let vStar_h : U_h (1 / (n : ℝ)) :=
      uStar_h -
        (p0Submodule unitIntervalOpens hBounded (equidistantUnitMesh n)).orthogonalProjectionOnto
          oneUnitLp
    proxHilbert (erealScaleInv (ψ_h (1 / (n : ℝ))) 1) vStar_h = uStar_h ∧
      proxHilbert (erealScaleInv ψ 1) (vStar_h : L2UnitInterval) = negCoordLp ∧
      chiNor (discSubspaceObj J U_h U_h S_h (1 / (n : ℝ))) (ψ_h (1 / (n : ℝ))) 1 vStar_h = 0 ∧
      chiCan (discSubspaceObj J U_h U_h S_h (1 / (n : ℝ))) (ψ_h (1 / (n : ℝ))) 1 uStar_h = 0 ∧
      chiNor (reducedObj J S) ψ 1 (vStar_h : L2UnitInterval) = (1 / (n : ℝ)) / (2 * Real.sqrt 3) ∧
      chiCan (reducedObj J S) ψ 1 (uStar_h : L2UnitInterval) =
        (1 / (n : ℝ)) / (2 * Real.sqrt 3) := by
  intro U_h J S S_h ψ ψ_h uStar_h vStar_h
  have : Fact ((2 : ℝ≥0∞) ≠ (∞ : ℝ≥0∞)) := ⟨ENNReal.coe_ne_top⟩
  have hMesh := isConvexCellMeshWith_equidistantUnitMesh hn
  set K := p0Submodule unitIntervalOpens hBounded (equidistantUnitMesh n)
  have hle_proj : K.starProjection negCoordLp ≤ K.starProjection oneUnitLp :=
    starProjection_p0Submodule_mono (hBounded := hBounded) hMesh negCoordLp_le_oneUnitLp
  have hone_mem : oneUnitLp ∈ K :=
    (mem_p0Submodule_iff hMesh).2 fun _ hK ↦ ⟨1,
      ae_restrict_of_ae_restrict_of_subset (hMesh.interior_subset_omega hK)
        (Lp.coeFn_const 2 (volume.restrict (unitIntervalOpens : Set ℝ)) (1 : ℝ))⟩
  have hone_proj : K.starProjection oneUnitLp = oneUnitLp :=
    Submodule.starProjection_eq_self_iff.mpr hone_mem
  have hv_coe : (vStar_h : L2UnitInterval) = K.starProjection negCoordLp - oneUnitLp := by
    change (K.orthogonalProjectionOnto negCoordLp : L2UnitInterval) -
      (K.orthogonalProjectionOnto oneUnitLp : L2UnitInterval) = _
    rw [Submodule.coe_orthogonalProjectionOnto_apply,
      Submodule.coe_orthogonalProjectionOnto_apply, hone_proj]
  have hψ_cc : IsProperClosedConvex ψ :=
    isProperClosedConvex_sparsityBoxReg hBounded le_rfl negCoordLp_le_oneUnitLp
  have hψ_h_cc : IsProperClosedConvex (ψ_h (1 / (n : ℝ))) :=
    isProperClosedConvex_discSparsityBoxReg_starProjection hBounded hMesh le_rfl
      negCoordLp_le_oneUnitLp
  have hJ_clm : J = fun p : L2UnitInterval × L2UnitInterval ↦
      InnerProductSpace.toDual ℝ L2UnitInterval oneUnitLp p.2 := by
    ext p; simp [J]
  have hJ_diff : ContDiff ℝ 1 J := by
    rw [hJ_clm]
    exact (InnerProductSpace.toDual ℝ L2UnitInterval oneUnitLp).contDiff.comp contDiff_snd
  have hTrue : IsInfiniteDimOptProblem Set.univ J S ψ :=
    isInfiniteDimOptProblem_iff.mpr
      ⟨inferInstance, inferInstance, inferInstance, hψ_cc, hJ_diff, isOpen_univ, subset_univ _,
        contDiffOn_const⟩
  have hDisc : IsDiscretizedOptProblem Set.univ U_h U_h S_h ψ_h :=
    isDiscretizedOptProblem_of_completeSpace (fun _ _ ↦ hψ_h_cc) (fun _ _ _ _ ↦ trivial)
      (fun _ _ ↦ contDiffOn_const)
  have hgrad_red : ∀ u : L2UnitInterval, gateauxGrad (reducedObj J S) u = oneUnitLp := fun u ↦ by
    have hfun : reducedObj J S = fun z : L2UnitInterval ↦
        InnerProductSpace.toDual ℝ L2UnitInterval oneUnitLp z := by
      ext z; simp only [reducedObj_apply, J, InnerProductSpace.toDual_apply_apply]
    rw [hfun]
    exact gateauxGrad_eq_of_hasGradientAt
      (hasGradientAt_iff_hasFDerivAt.mpr
        (InnerProductSpace.toDual ℝ L2UnitInterval oneUnitLp).hasFDerivAt)
  have hgrad_amb : ∀ h : ℝ, discAmbientObj J U_h S_h h = reducedObj J S := fun _ ↦ by
    ext u; simp only [discAmbientObj_apply, reducedObj_apply, S_h, S, Submodule.coe_zero]
  have hgrad_sub : ∀ (h : ℝ) (hh : 0 < h) (u_h : U_h h),
      ((gateauxGrad (discSubspaceObj J U_h U_h S_h h) u_h : U_h h) : L2UnitInterval) = oneUnitLp :=
    fun h hh u_h ↦ by
      rw [coe_gateauxGrad_discSubspaceObj hTrue hDisc hh (Set.mem_univ (u_h : L2UnitInterval)),
        hgrad_amb h, hgrad_red, show (U_h h).starProjection = K.starProjection from rfl, hone_proj]
  have hprox_h : proxHilbert (erealScaleInv (ψ_h (1 / (n : ℝ))) 1) vStar_h = uStar_h := by
    symm
    rw [eq_proxHilbert_erealScaleInv_iff_mem_subdifferential hψ_h_cc zero_lt_one,
      TauCeti.mem_subdifferential_iff]
    have hdom_h : effectiveDom (ψ_h (1 / (n : ℝ))) =
        {z_h : U_h (1 / (n : ℝ)) |
          (z_h : L2UnitInterval) ∈ Set.Icc (K.starProjection negCoordLp)
            (K.starProjection oneUnitLp)} :=
      effectiveDom_discSparsityBoxReg unitIntervalOpens hBounded (equidistantUnitMesh n) 0
        (K.starProjection negCoordLp) (K.starProjection oneUnitLp)
    have huStar_dom : uStar_h ∈ effectiveDom (ψ_h (1 / (n : ℝ))) := by
      rw [hdom_h, Set.mem_ofPred_eq, Submodule.coe_orthogonalProjectionOnto_apply]
      exact ⟨le_rfl, hle_proj⟩
    refine ⟨discSparsityBoxReg_ne_bot unitIntervalOpens hBounded (equidistantUnitMesh n) 0 _ _
        uStar_h,
      mem_effectiveDom_iff.mp huStar_dom,
      fun z_h ↦ ?_⟩
    by_cases hz_mem :
        (z_h : L2UnitInterval) ∈ Set.Icc (K.starProjection negCoordLp)
          (K.starProjection oneUnitLp)
    · have hψ_z : ψ_h (1 / (n : ℝ)) z_h = (0 : EReal) := by
        dsimp only [ψ_h]
        rw [discSparsityBoxReg_apply, l1Penalty_zero_left, EReal.coe_zero, zero_add,
          VariationalAnalysis.charIndicator_of_mem (show z_h ∈ {w_h : U_h (1 / (n : ℝ)) |
            (w_h : L2UnitInterval) ∈
              Set.Icc (K.starProjection negCoordLp) (K.starProjection oneUnitLp)} from hz_mem)]
      have hψ_u : ψ_h (1 / (n : ℝ)) uStar_h = (0 : EReal) := by
        have hu_mem : (uStar_h : L2UnitInterval) ∈
            Set.Icc (K.starProjection negCoordLp) (K.starProjection oneUnitLp) := by
          rw [hdom_h, Set.mem_ofPred_eq] at huStar_dom
          exact huStar_dom
        dsimp only [ψ_h]
        rw [discSparsityBoxReg_apply, l1Penalty_zero_left, EReal.coe_zero, zero_add,
          VariationalAnalysis.charIndicator_of_mem (show uStar_h ∈ {w_h : U_h (1 / (n : ℝ)) |
            (w_h : L2UnitInterval) ∈
              Set.Icc (K.starProjection negCoordLp) (K.starProjection oneUnitLp)} from hu_mem)]
      rw [hψ_z, hψ_u, zero_add, ← EReal.coe_zero, EReal.coe_le_coe_iff, innerₗ_apply_apply,
        Submodule.coe_inner, Submodule.coe_sub, one_smul, Submodule.coe_sub, hv_coe,
        Submodule.coe_orthogonalProjectionOnto_apply]
      have hdiff : K.starProjection negCoordLp - oneUnitLp - K.starProjection negCoordLp =
          -oneUnitLp := by
        abel
      rw [hdiff, inner_neg_right, real_inner_comm, L2.inner_def]
      have hint_le : 0 ≤ ∫ x in (unitIntervalOpens : Set ℝ),
          ⟪oneUnitLp x, (((z_h : L2UnitInterval) - K.starProjection negCoordLp) x)⟫_ℝ := by
        refine integral_nonneg_of_ae ?_
        filter_upwards [oneUnitLp_ae_eq,
          Lp.coeFn_sub (z_h : L2UnitInterval) (K.starProjection negCoordLp),
          (Lp.coeFn_le _ _).mpr hz_mem.1] with x h1 hsub hle
        rw [h1, hsub, Pi.sub_apply, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial,
          RCLike.re_to_real, mul_one]
        exact sub_nonneg.mpr hle
      linarith
    · have hψ_z : ψ_h (1 / (n : ℝ)) z_h = ⊤ := by
        have hnot_dom : z_h ∉ effectiveDom (ψ_h (1 / (n : ℝ))) := by
          rw [hdom_h, Set.mem_ofPred_eq]; exact hz_mem
        exact not_ne_iff.mp (fun hne ↦ hnot_dom (mem_effectiveDom_iff.mpr hne))
      rw [hψ_z]
      exact le_top
  have hv_le_xi : (vStar_h : L2UnitInterval) ≤ negCoordLp := by
    have hproj_nonpos : K.starProjection negCoordLp ≤ 0 := by
      simpa only [map_zero] using
        starProjection_p0Submodule_mono (hBounded := hBounded) hMesh negCoordLp_nonpos
    rw [← Lp.coeFn_le, hv_coe]
    filter_upwards [Lp.coeFn_sub (K.starProjection negCoordLp) oneUnitLp,
      (Lp.coeFn_le _ _).mpr hproj_nonpos,
      Lp.coeFn_zero ℝ 2 (volume.restrict (unitIntervalOpens : Set ℝ)),
      oneUnitLp_ae_eq, negCoordLp_ae_eq, ae_restrict_mem measurableSet_Ioo]
      with x hsub hp0 h0 h1 hxi hxI
    rw [hsub, Pi.sub_apply, h1, hxi]
    rw [h0, Pi.zero_apply] at hp0
    linarith [hxI.2]
  have hsoft0 : softThresholdLp unitIntervalOpens hBounded 0 (vStar_h : L2UnitInterval) =
      (vStar_h : L2UnitInterval) := by
    have hconst0 : Lp.const 2 (volume.restrict (unitIntervalOpens : Set ℝ)) (0 : ℝ) = 0 := by
      ext1
      exact (Lp.coeFn_const 2 _ (0 : ℝ)).trans (Lp.coeFn_zero ℝ 2 _).symm
    rw [softThresholdLp_def]
    dsimp only
    rw [neg_zero, hconst0, Set.Icc_self,
      projHilbert_eq_hilbertProjection (Set.singleton_nonempty 0) isClosed_singleton
        (convex_singleton 0)]
    have hmem0 := GameTheory.hilbertProjection_mem ({0} : Set L2UnitInterval)
      (Set.singleton_nonempty 0) isClosed_singleton.isComplete (convex_singleton 0)
      (vStar_h : L2UnitInterval)
    rw [Set.mem_singleton_iff] at hmem0
    rw [hmem0, sub_zero]
  have hprox_true : proxHilbert (erealScaleInv ψ 1) (vStar_h : L2UnitInterval) = negCoordLp := by
    dsimp only [ψ]
    rw [proxHilbert_erealScaleInv_sparsityBoxReg hBounded le_rfl zero_lt_one
        negCoordLp_le_oneUnitLp,
      zero_div, hsoft0,
      projHilbert_Icc_eq_sup_inf negCoordLp_le_oneUnitLp,
      inf_of_le_left (hv_le_xi.trans negCoordLp_le_oneUnitLp),
      sup_of_le_left hv_le_xi]
  have hchi_nor_disc :
      chiNor (discSubspaceObj J U_h U_h S_h (1 / (n : ℝ))) (ψ_h (1 / (n : ℝ))) 1 vStar_h = 0 := by
    have hh_pos : (0 : ℝ) < 1 / (n : ℝ) := by positivity
    rw [chiNor_discSubspaceObj_eq_ambient_norm, hprox_h, hgrad_sub _ hh_pos, one_smul,
      hv_coe, Submodule.coe_orthogonalProjectionOnto_apply]
    have hzero :
        K.starProjection negCoordLp - oneUnitLp - K.starProjection negCoordLp + oneUnitLp = 0 := by
      abel
    rw [hzero, norm_zero]
  have hchi_can_disc :
      chiCan (discSubspaceObj J U_h U_h S_h (1 / (n : ℝ))) (ψ_h (1 / (n : ℝ))) 1 uStar_h = 0 := by
    have hh_pos : (0 : ℝ) < 1 / (n : ℝ) := by positivity
    rw [chiCan_discSubspaceObj_eq_ambient_norm, div_one, one_smul]
    have hsub_eq : uStar_h - gateauxGrad (discSubspaceObj J U_h U_h S_h (1 / (n : ℝ))) uStar_h =
        vStar_h := by
      apply Subtype.ext
      rw [Submodule.coe_sub, hgrad_sub _ hh_pos, hv_coe,
        Submodule.coe_orthogonalProjectionOnto_apply]
    rw [hsub_eq, hprox_h, sub_self, norm_zero]
  have hchi_nor_true :
      chiNor (reducedObj J S) ψ 1 (vStar_h : L2UnitInterval) =
        (1 / (n : ℝ)) / (2 * Real.sqrt 3) := by
    rw [chiNor_apply, hprox_true, hgrad_red, one_smul, hv_coe]
    have hvec : K.starProjection negCoordLp - oneUnitLp - negCoordLp + oneUnitLp =
        -(negCoordLp - K.starProjection negCoordLp) := by abel
    rw [hvec, norm_neg]
    exact norm_negCoordLp_sub_starProjection hBounded hn
  have hchi_can_true :
      chiCan (reducedObj J S) ψ 1 (uStar_h : L2UnitInterval) =
        (1 / (n : ℝ)) / (2 * Real.sqrt 3) := by
    rw [chiCan_apply, hgrad_red, div_one, one_smul]
    have harg : (uStar_h : L2UnitInterval) - oneUnitLp = (vStar_h : L2UnitInterval) := by
      rw [hv_coe, Submodule.coe_orthogonalProjectionOnto_apply]
    rw [harg, hprox_true, Submodule.coe_orthogonalProjectionOnto_apply, norm_sub_rev]
    exact norm_negCoordLp_sub_starProjection hBounded hn
  exact ⟨hprox_h, hprox_true, hchi_nor_disc, hchi_can_disc, hchi_nor_true, hchi_can_true⟩

end OrderOptimalityExamples

/-! ### 3. Section 6.1 joint intended-domain non-vacuity witness -/

section Section6LinearProblemWitness

/-- Homogeneous Sobolev state space $Y_0 = H_0^1(0, 1)$ on `unitIntervalOpens`. -/
abbrev StateH01UnitInterval := TauCeti.w1p0Submodule volume unitIntervalOpens 2

/-- **1D Poincaré inequality on $H_0^1(0, 1)$**: every $y \in H_0^1(0, 1)$ satisfies
$\|y\|_{L^2(0, 1)} \le \|y'\|_{L^2(0, 1)}$. -/
theorem norm_value_le_norm_gradient_of_mem_w1p0Submodule (y : StateH01UnitInterval) :
    ‖TauCeti.W1p.value (y : TauCeti.W1p volume unitIntervalOpens 2)‖ ≤
      ‖TauCeti.W1p.gradient (y : TauCeti.W1p volume unitIntervalOpens 2)‖ := by
  set yW := (y : TauCeti.W1p volume unitIntervalOpens 2)
  have hy_ae : (TauCeti.W1p.value yW : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo 0 1)]
      fun t ↦ ∫ s in (0 : ℝ)..t, TauCeti.W1p.gradient yW s :=
    TauCeti.W1p.value_ae_eq_intervalIntegral_gradient_of_mem_w1p0Submodule y.2
  have hint_g : IntegrableOn (fun s : ℝ ↦ |TauCeti.W1p.gradient yW s|) (Set.Ioo 0 1) :=
    ((Lp.memLp (TauCeti.W1p.gradient yW)).integrable one_le_two).abs
  have hg_l1_le : ∫ s in Set.Ioo (0 : ℝ) 1, |TauCeti.W1p.gradient yW s| ≤
      ‖TauCeti.W1p.gradient yW‖ := by
    have hcs := setIntegral_abs_le_sqrt_volume_mul_norm (Metric.isBounded_Ioo 0 1)
      (TauCeti.W1p.gradient yW)
    have hvol : volume.real ((unitIntervalOpens : Set ℝ)) = 1 := by
      simp [unitIntervalOpens, Real.volume_real_Ioo_of_le zero_le_one]
    change ∫ s in Set.Ioo (0 : ℝ) 1, |TauCeti.W1p.gradient yW s| ≤
      Real.sqrt (volume.real (unitIntervalOpens : Set ℝ)) * ‖TauCeti.W1p.gradient yW‖ at hcs
    rw [hvol, Real.sqrt_one, one_mul] at hcs
    exact hcs
  have hpt : ∀ᵐ t ∂volume.restrict (Set.Ioo (0 : ℝ) 1),
      ‖TauCeti.W1p.value yW t‖ ^ 2 ≤ ‖TauCeti.W1p.gradient yW‖ ^ 2 := by
    filter_upwards [hy_ae, ae_restrict_mem measurableSet_Ioo] with t ht htI
    rw [ht, Real.norm_eq_abs, sq_abs]
    have habs_le : |∫ s in (0 : ℝ)..t, TauCeti.W1p.gradient yW s| ≤
        ‖TauCeti.W1p.gradient yW‖ := by
      calc |∫ s in (0 : ℝ)..t, TauCeti.W1p.gradient yW s|
          ≤ ∫ s in (0 : ℝ)..t, |TauCeti.W1p.gradient yW s| :=
            intervalIntegral.abs_integral_le_integral_abs htI.1.le
        _ = ∫ s in Set.Ioo (0 : ℝ) t, |TauCeti.W1p.gradient yW s| := by
            rw [intervalIntegral.integral_of_le htI.1.le, integral_Ioc_eq_integral_Ioo]
        _ ≤ ∫ s in Set.Ioo (0 : ℝ) 1, |TauCeti.W1p.gradient yW s| :=
            setIntegral_mono_set hint_g (Eventually.of_forall fun _ ↦ abs_nonneg _)
              (Eventually.of_forall fun _ hx ↦ ⟨hx.1, hx.2.trans htI.2⟩)
        _ ≤ ‖TauCeti.W1p.gradient yW‖ := hg_l1_le
    nlinarith [sq_abs (∫ s in (0 : ℝ)..t, TauCeti.W1p.gradient yW s),
      abs_nonneg (∫ s in (0 : ℝ)..t, TauCeti.W1p.gradient yW s),
      norm_nonneg (TauCeti.W1p.gradient yW)]
  have hsq : ‖TauCeti.W1p.value yW‖ ^ 2 ≤ ‖TauCeti.W1p.gradient yW‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq (TauCeti.W1p.value yW)]
    calc ∫ t in ((unitIntervalOpens : Set ℝ)), ‖TauCeti.W1p.value yW t‖ ^ 2
        ≤ ∫ _t in ((unitIntervalOpens : Set ℝ)), ‖TauCeti.W1p.gradient yW‖ ^ 2 :=
          integral_mono_ae (Lp.memLp (TauCeti.W1p.value yW)).norm.integrable_sq
            (integrableOn_const (hs := by simp [unitIntervalOpens])) hpt
      _ = ‖TauCeti.W1p.gradient yW‖ ^ 2 := by
          simp [unitIntervalOpens, Real.volume_real_Ioo_of_le zero_le_one]
  nlinarith [norm_nonneg (TauCeti.W1p.value yW), norm_nonneg (TauCeti.W1p.gradient yW)]

/-- Dirichlet bilinear form $a(y, v) = \int_0^1 y'(x) v'(x)\,\mathrm{d}x$ on $H_0^1(0, 1)$. -/
def dirichletForm1D : StateH01UnitInterval →L[ℝ] StateH01UnitInterval →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    { toFun := fun y ↦
        { toFun := fun v ↦
            ⟪TauCeti.W1p.gradient (y : TauCeti.W1p volume unitIntervalOpens 2),
              TauCeti.W1p.gradient (v : TauCeti.W1p volume unitIntervalOpens 2)⟫_ℝ
          map_add' := fun v₁ v₂ ↦ by
            rw [Submodule.coe_add, TauCeti.W1p.gradient_add, inner_add_right]
          map_smul' := fun c v ↦ by
            rw [Submodule.coe_smul, ← TauCeti.W1p.gradientL_apply
                (c • (v : TauCeti.W1p volume unitIntervalOpens 2)),
              map_smul, TauCeti.W1p.gradientL_apply, real_inner_smul_right, RingHom.id_apply]
            exact (smul_eq_mul _ _).symm }
      map_add' := fun y₁ y₂ ↦ by
        ext v
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
        rw [Submodule.coe_add, TauCeti.W1p.gradient_add, inner_add_left]
      map_smul' := fun c y ↦ by
        ext v
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply]
        rw [Submodule.coe_smul, ← TauCeti.W1p.gradientL_apply
            (c • (y : TauCeti.W1p volume unitIntervalOpens 2)),
          map_smul, TauCeti.W1p.gradientL_apply, real_inner_smul_left, RingHom.id_apply]
        exact (smul_eq_mul _ _).symm }
    1
    (fun y v ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul]
      calc |⟪TauCeti.W1p.gradient (y : TauCeti.W1p volume unitIntervalOpens 2),
              TauCeti.W1p.gradient (v : TauCeti.W1p volume unitIntervalOpens 2)⟫_ℝ|
          ≤ ‖TauCeti.W1p.gradient (y : TauCeti.W1p volume unitIntervalOpens 2)‖ *
              ‖TauCeti.W1p.gradient (v : TauCeti.W1p volume unitIntervalOpens 2)‖ :=
            abs_real_inner_le_norm _ _
        _ ≤ ‖(y : TauCeti.W1p volume unitIntervalOpens 2)‖ *
              ‖(v : TauCeti.W1p volume unitIntervalOpens 2)‖ :=
            mul_le_mul (TauCeti.W1p.norm_gradient_le _) (TauCeti.W1p.norm_gradient_le _)
              (norm_nonneg _) (norm_nonneg _))

/-- Coercivity of `dirichletForm1D` on $H_0^1(0, 1)$ with coercivity constant $1 / 2$. -/
theorem isCoercive_dirichletForm1D : IsCoercive dirichletForm1D := by
  refine ⟨1 / 2, by norm_num, fun y ↦ ?_⟩
  rw [mul_assoc, ← sq]
  have hnorm_sq :=
    TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq
      (y : TauCeti.W1p volume unitIntervalOpens 2)
  have hpoinc := norm_value_le_norm_gradient_of_mem_w1p0Submodule y
  have hval_sq :
      ‖TauCeti.W1p.value (y : TauCeti.W1p volume unitIntervalOpens 2)‖ ^ 2 ≤
        ‖TauCeti.W1p.gradient (y : TauCeti.W1p volume unitIntervalOpens 2)‖ ^ 2 := by
    nlinarith [norm_nonneg (TauCeti.W1p.value (y : TauCeti.W1p volume unitIntervalOpens 2)),
      norm_nonneg (TauCeti.W1p.gradient (y : TauCeti.W1p volume unitIntervalOpens 2))]
  have hdiag : dirichletForm1D y y =
      ‖TauCeti.W1p.gradient (y : TauCeti.W1p volume unitIntervalOpens 2)‖ ^ 2 := by
    simp only [dirichletForm1D, LinearMap.mkContinuous₂_apply, LinearMap.coe_mk, AddHom.coe_mk,
      real_inner_self_eq_norm_sq]
  change (1 / 2 : ℝ) * ‖(y : TauCeti.W1p volume unitIntervalOpens 2)‖ ^ 2 ≤ dirichletForm1D y y
  linarith

private lemma memLp_section6LinearUpperBound :
    MemLp (fun x : ℝ ↦ 1 + (1 / 10 : ℝ) * Real.sin (2 * Real.pi * x)) 2
      (volume.restrict (unitIntervalOpens : Set ℝ)) :=
  MemLp.of_bound (by fun_prop) 2 (Eventually.of_forall fun x ↦ by
    rw [Real.norm_eq_abs]
    have hs := Real.abs_sin_le_one (2 * Real.pi * x)
    rw [abs_le] at hs ⊢
    constructor <;> linarith)

private lemma memLp_section6LinearUpperBound_deriv :
    MemLp (fun x : ℝ ↦ (1 / 10 : ℝ) * (2 * Real.pi) * Real.cos (2 * Real.pi * x)) 2
      (volume.restrict (unitIntervalOpens : Set ℝ)) :=
  MemLp.of_bound (by fun_prop) (2 * Real.pi) (Eventually.of_forall fun x ↦ by
    rw [Real.norm_eq_abs]
    have hc := Real.abs_cos_le_one (2 * Real.pi * x)
    have hpi : 0 ≤ 2 * Real.pi := by positivity
    rw [abs_le] at hc ⊢
    constructor <;> nlinarith)

/-- Smooth upper control bound $u(x) = 1 + (1/10)\sin(2\pi x)$ in $H^1(0, 1)$ from Section 6.1
(`\label{subsec:linearproblem}`). -/
def section6LinearUpperBound : TauCeti.W1p volume unitIntervalOpens 2 :=
  TauCeti.W1p.mk
    (memLp_section6LinearUpperBound.toLp _)
    (memLp_section6LinearUpperBound_deriv.toLp _)
    (by
      have hcd : ContDiff ℝ 1 (fun x : ℝ ↦ 1 + (1 / 10 : ℝ) * Real.sin (2 * Real.pi * x)) := by
        fun_prop
      have hw := TauCeti.hasWeakFDerivOn_gradient_of_contDiffOn (μ := volume)
        (Ω := unitIntervalOpens) hcd.contDiffOn
      refine (hw.congr_ae memLp_section6LinearUpperBound.coeFn_toLp.symm).congr_ae_deriv ?_
      filter_upwards [memLp_section6LinearUpperBound_deriv.coeFn_toLp] with x hx
      ext
      rw [hx, innerSL_apply_apply, RCLike.inner_apply, conj_trivial]
      have hderiv : HasDerivAt (fun t : ℝ ↦ 1 + (1 / 10 : ℝ) * Real.sin (2 * Real.pi * t))
          ((1 / 10 : ℝ) * (2 * Real.pi) * Real.cos (2 * Real.pi * x)) x := by
        have h1 : HasDerivAt (fun t : ℝ ↦ 2 * Real.pi * t) (2 * Real.pi) x := by
          simpa using (hasDerivAt_id x).const_mul (2 * Real.pi)
        have h2 : HasDerivAt (fun t : ℝ ↦ Real.sin (2 * Real.pi * t))
            (Real.cos (2 * Real.pi * x) * (2 * Real.pi)) x :=
          (Real.hasDerivAt_sin (2 * Real.pi * x)).comp x h1
        convert (h2.const_mul (1 / 10 : ℝ)).const_add 1 using 1
        ring
      have hgrad_eq : gradient (fun t : ℝ ↦ 1 + (1 / 10 : ℝ) * Real.sin (2 * Real.pi * t)) x =
          (1 / 10 : ℝ) * (2 * Real.pi) * Real.cos (2 * Real.pi * x) := by
        calc gradient (fun t : ℝ ↦ 1 + (1 / 10 : ℝ) * Real.sin (2 * Real.pi * t)) x
            = ⟪(InnerProductSpace.toDual ℝ ℝ).symm
                (fderiv ℝ (fun t : ℝ ↦ 1 + (1 / 10 : ℝ) * Real.sin (2 * Real.pi * t)) x),
                (1 : ℝ)⟫_ℝ := by
              rw [gradient, RCLike.inner_apply, conj_trivial]
              exact (one_mul _).symm
          _ = fderiv ℝ (fun t : ℝ ↦ 1 + (1 / 10 : ℝ) * Real.sin (2 * Real.pi * t)) x 1 :=
              InnerProductSpace.toDual_symm_apply
          _ = (1 / 10 : ℝ) * (2 * Real.pi) * Real.cos (2 * Real.pi * x) := by
              rw [hderiv.hasFDerivAt.fderiv, ContinuousLinearMap.toSpanSingleton_apply, one_smul]
      rw [hgrad_eq, innerSL_apply_apply, RCLike.inner_apply, conj_trivial])

/-- Lower control bound $l(x) = -1$ in $H^1(0, 1)$ from Section 6.1
(`\label{subsec:linearproblem}`). -/
def section6LinearLowerBound : TauCeti.W1p volume unitIntervalOpens 2 :=
  TauCeti.W1p.const (-1)

/-- Pointwise a.e. inequality $l \le u$ for the Section 6.1 box bounds. -/
theorem section6LinearLowerBound_le_upperBound :
    TauCeti.W1p.value section6LinearLowerBound ≤ TauCeti.W1p.value section6LinearUpperBound := by
  rw [← Lp.coeFn_le]
  have hl_ae : (TauCeti.W1p.value section6LinearLowerBound : ℝ → ℝ) =ᵐ[
      volume.restrict (unitIntervalOpens : Set ℝ)] fun _ ↦ (-1 : ℝ) := by
    rw [section6LinearLowerBound, TauCeti.W1p.value_const]
    exact Lp.coeFn_const 2 _ (-1)
  have hu_ae : (TauCeti.W1p.value section6LinearUpperBound : ℝ → ℝ) =ᵐ[
      volume.restrict (unitIntervalOpens : Set ℝ)]
      fun x : ℝ ↦ 1 + (1 / 10 : ℝ) * Real.sin (2 * Real.pi * x) := by
    rw [section6LinearUpperBound, TauCeti.W1p.value_mk]
    exact memLp_section6LinearUpperBound.coeFn_toLp
  filter_upwards [hl_ae, hu_ae] with x hxl hxu
  rw [hxl, hxu]
  have hs := Real.abs_sin_le_one (2 * Real.pi * x)
  rw [abs_le] at hs
  linarith [hs.1]

/-- Desired state $\widehat{y}(x) = 100 x^2$ in $L^2(0, 1)$ from Section 6.1
(`\label{subsec:linearproblem}`). -/
def section6LinearDesiredState : Lp ℝ 2 (volume.restrict (unitIntervalOpens : Set ℝ)) :=
  (MemLp.of_bound
    (μ := volume.restrict (unitIntervalOpens : Set ℝ))
    (p := 2)
    (f := fun x : ℝ ↦ 100 * x ^ 2)
    (by fun_prop)
    100
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      nlinarith [hx.1, hx.2])).toLp (fun x : ℝ ↦ 100 * x ^ 2)

/-- Right-hand-side control-to-functional operator
$B : L^2(0, 1) \to (H_0^1(0, 1))^*$, $(B u)(v) = \langle u, v \rangle_{L^2(0, 1)}$,
for the 1D elliptic PDE $-\Delta y = u$. -/
def section6LinearControlOp :
    Lp ℝ 2 (volume.restrict (unitIntervalOpens : Set ℝ)) →L[ℝ]
      StrongDual ℝ StateH01UnitInterval :=
  let toDualU :=
    (InnerProductSpace.toDual ℝ
      (Lp ℝ 2 (volume.restrict (unitIntervalOpens : Set ℝ)))).toContinuousLinearEquiv
  ((ContinuousLinearMap.compL ℝ StateH01UnitInterval
      (Lp ℝ 2 (volume.restrict (unitIntervalOpens : Set ℝ))) ℝ).flip
    (TauCeti.W1p.valueL.comp StateH01UnitInterval.subtypeL)).comp
      toDualU.toContinuousLinearMap

/-- Quadratic tracking objective $J(y, u) = \frac{1}{2} \|y - \widehat{y}\|_{L^2(0, 1)}^2$
from Section 6.1 (`\label{subsec:linearproblem}`). -/
def section6LinearTrackingObj
    (p : StateH01UnitInterval × Lp ℝ 2 (volume.restrict (unitIntervalOpens : Set ℝ))) : ℝ :=
  (1 / 2 : ℝ) * ‖TauCeti.W1p.valueL (StateH01UnitInterval.subtypeL p.1) -
    section6LinearDesiredState‖ ^ 2

/-- Mesh subdivision count $n_h = \max(1, \lceil 1/h \rceil)$ guaranteeing $1/n_h \le h$ for
every $h > 0$. -/
def section6RefineCount (h : ℝ) : ℕ :=
  max 1 (Nat.ceil (1 / h))

/-- **Joint intended-domain non-vacuity witness (`Section 6.1`, `\label{subsec:linearproblem}`)**:
on $\Omega = (0, 1)$ with state space $Y = H_0^1(0, 1)$, control space $U = L^2(0, 1)$,
$\widehat{U} = H^1(0, 1)$, refining $P_0$ control spaces
$U_h = \mathrm{p0Submodule}(\mathrm{equidistantUnitMesh}(\max(1, \lceil 1/h \rceil)))$
(mesh width $1 / n_h \le h$ for $h > 0$), conforming finite-dimensional Galerkin state subspaces
$Y_h \le H_0^1(0, 1)$, coercive Dirichlet PDE operator $-\Delta y = u$, quadratic tracking objective
$J(y, u) = \frac{1}{2} \|y - \widehat{y}\|_{L^2(0, 1)}^2$, and sparsity-box regularizer
$\psi(u) = \beta \|u\|_{L^1(0, 1)} + \delta_{[l, u]}(u)$ with $\beta = 0.001 = 1/1000$,
$l(x) = -1$, $u(x) = 1 + (1/10)\sin(2\pi x)$, and $\widehat{y}(x) = 100 x^2$, the standing
problem, discretization, Gelfand-projection, proximity-approximation, and box-projection
hypotheses (`IsInfiniteDimOptProblem`, `IsDiscretizedOptProblem`, `IsGelfandProjection`,
`IsProxApproximation`, `IsProjApproximation`) are **simultaneously inhabited**. -/
theorem section6_linearProblem_joint_witness
    (hBounded : Bornology.IsBounded (unitIntervalOpens : Set ℝ))
    (Y_h : ℝ → Submodule ℝ StateH01UnitInterval)
    [∀ h, CompleteSpace (Y_h h)]
    (hY_fin : ∀ h > 0, FiniteDimensional ℝ (Y_h h)) :
    let U_h : ℝ → Submodule ℝ L2UnitInterval := fun h ↦
      p0Submodule unitIntervalOpens hBounded (equidistantUnitMesh (section6RefineCount h))
    let S : L2UnitInterval → StateH01UnitInterval :=
      fun u ↦ isCoercive_dirichletForm1D.solutionOfFunctional (section6LinearControlOp u)
    let S_h : (h : ℝ) → L2UnitInterval → Y_h h :=
      fun h ↦ galerkinStateSolution (Y_h h) isCoercive_dirichletForm1D section6LinearControlOp
    let ψ : L2UnitInterval → EReal := sparsityBoxReg unitIntervalOpens (1 / 1000)
      (TauCeti.W1p.value section6LinearLowerBound) (TauCeti.W1p.value section6LinearUpperBound)
    let ψ_h : (h : ℝ) → U_h h → EReal := fun h ↦
      discSparsityBoxReg unitIntervalOpens hBounded
        (equidistantUnitMesh (section6RefineCount h)) (1 / 1000)
        ((p0Submodule unitIntervalOpens hBounded
            (equidistantUnitMesh (section6RefineCount h))).starProjection
          (TauCeti.W1p.value section6LinearLowerBound))
        ((p0Submodule unitIntervalOpens hBounded
            (equidistantUnitMesh (section6RefineCount h))).starProjection
          (TauCeti.W1p.value section6LinearUpperBound))
    let cGrad : ℝ := ‖TauCeti.W1p.gradient section6LinearLowerBound‖ +
      ‖TauCeti.W1p.gradient section6LinearUpperBound‖
    IsInfiniteDimOptProblem Set.univ section6LinearTrackingObj S ψ ∧
      IsDiscretizedOptProblem Set.univ U_h Y_h S_h ψ_h ∧
      (∀ h > 0, FiniteDimensional ℝ (U_h h)) ∧
      (∀ h > 0, FiniteDimensional ℝ (Y_h h)) ∧
      IsGelfandProjection U_h
        (TauCeti.W1p.valueL (mu := volume) (Omega := unitIntervalOpens) (p := 2))
        (fun h ↦ (1 / Real.pi) * h) ∧
      IsProxApproximation U_h ψ ψ_h 1 (fun h ↦ (1 / Real.pi) * cGrad * h) ∧
      IsProjApproximation U_h
        (Set.Icc (TauCeti.W1p.value section6LinearLowerBound)
          (TauCeti.W1p.value section6LinearUpperBound))
        (fun h ↦ (1 / Real.pi) * cGrad * h) := by
  intro U_h S S_h ψ ψ_h cGrad
  have : Fact ((2 : ℝ≥0∞) ≠ (∞ : ℝ≥0∞)) := ⟨ENNReal.coe_ne_top⟩
  have hn_pos : ∀ h > 0, 1 ≤ section6RefineCount h := fun _ _ ↦ le_max_left 1 _
  have hinv_le : ∀ h > 0, 1 / (section6RefineCount h : ℝ) ≤ h := fun h hh ↦ by
    have hn_cast : (1 : ℝ) ≤ (section6RefineCount h : ℝ) := by exact_mod_cast hn_pos h hh
    have hn_gt : (0 : ℝ) < (section6RefineCount h : ℝ) := by linarith
    have hceil : 1 / h ≤ (section6RefineCount h : ℝ) :=
      (Nat.le_ceil (1 / h)).trans
        (by exact_mod_cast le_max_right 1 (Nat.ceil (1 / h)))
    rw [div_le_iff₀ hn_gt]
    calc (1 : ℝ) = (1 / h) * h := (div_mul_cancel₀ 1 hh.ne').symm
      _ ≤ (section6RefineCount h : ℝ) * h := mul_le_mul_of_nonneg_right hceil hh.le
      _ = h * (section6RefineCount h : ℝ) := mul_comm _ _
  have hMesh : ∀ h > 0, IsConvexCellMeshWith unitIntervalOpens
      (equidistantUnitMesh (section6RefineCount h))
      (1 / (section6RefineCount h : ℝ)) 1 1 :=
    fun h hh ↦ isConvexCellMeshWith_equidistantUnitMesh (hn_pos h hh)
  have hPoinc : ∀ h > 0, HasP0PoincareBound unitIntervalOpens hBounded
      (equidistantUnitMesh (section6RefineCount h)) (1 / (section6RefineCount h : ℝ))
      (1 / Real.pi) :=
    fun h hh ↦ hasP0PoincareBound_equidistantUnitMesh (hn_pos h hh)
  have hpi_nonneg : 0 ≤ (1 / Real.pi : ℝ) := by positivity
  have hψ_cc : IsProperClosedConvex ψ :=
    isProperClosedConvex_sparsityBoxReg hBounded (by norm_num)
      section6LinearLowerBound_le_upperBound
  have hψ_h_cc : ∀ h > 0, IsProperClosedConvex (ψ_h h) := fun h hh ↦
    isProperClosedConvex_discSparsityBoxReg_starProjection hBounded (hMesh h hh) (by norm_num)
      section6LinearLowerBound_le_upperBound
  have hS_clm : S = isCoercive_dirichletForm1D.solutionOfFunctional.comp section6LinearControlOp :=
    rfl
  have hS_diff : ContDiff ℝ 1 S := by
    rw [hS_clm]
    exact (isCoercive_dirichletForm1D.solutionOfFunctional.comp section6LinearControlOp).contDiff
  let valState : StateH01UnitInterval →L[ℝ] L2UnitInterval :=
    TauCeti.W1p.valueL.comp StateH01UnitInterval.subtypeL
  have hJ_diff : ContDiff ℝ 1 section6LinearTrackingObj := by
    have hlin : ContDiff ℝ 1 (fun p : StateH01UnitInterval × L2UnitInterval ↦
        valState.comp (ContinuousLinearMap.fst ℝ StateH01UnitInterval L2UnitInterval) p -
          section6LinearDesiredState) :=
      (valState.comp
        (ContinuousLinearMap.fst ℝ StateH01UnitInterval L2UnitInterval)).contDiff.sub contDiff_const
    exact contDiff_const.mul ((contDiff_norm_sq ℝ).comp hlin)
  have hTrue : IsInfiniteDimOptProblem Set.univ section6LinearTrackingObj S ψ :=
    isInfiniteDimOptProblem_iff.mpr
      ⟨inferInstance, inferInstance, inferInstance, hψ_cc, hJ_diff, isOpen_univ, subset_univ _,
        hS_diff.contDiffOn⟩
  have hDisc : IsDiscretizedOptProblem Set.univ U_h Y_h S_h ψ_h :=
    isDiscretizedOptProblem_of_completeSpace hψ_h_cc (fun _ _ _ _ ↦ trivial)
      (fun h _ ↦
        (galerkinStateSolution (Y_h h) isCoercive_dirichletForm1D
          section6LinearControlOp).contDiff.contDiffOn)
  have hU_fin : ∀ h > 0, FiniteDimensional ℝ (U_h h) := fun _ _ ↦ inferInstance
  have hGelfand : IsGelfandProjection U_h
      (TauCeti.W1p.valueL (mu := volume) (Omega := unitIntervalOpens) (p := 2))
      (fun h ↦ (1 / Real.pi) * h) := by
    refine isGelfandProjection_iff.mpr ⟨inferInstance,
      TauCeti.W1p.surjective_inclusionInDoubleDual (by norm_num) ENNReal.coe_ne_top,
      fun u v huv ↦ by
        rw [TauCeti.W1p.valueL_apply, TauCeti.W1p.valueL_apply] at huv
        exact TauCeti.W1p.ext_value huv,
      TauCeti.PDE.denseRange_valueL_two unitIntervalOpens,
      isErrorRate_const_mul hpi_nonneg,
      fun v h hh ↦ ?_⟩
    rw [TauCeti.W1p.valueL_apply, norm_sub_rev]
    calc ‖TauCeti.W1p.value v - (U_h h).starProjection (TauCeti.W1p.value v)‖
        ≤ (1 / Real.pi) * (1 / (section6RefineCount h : ℝ)) * ‖TauCeti.W1p.gradient v‖ :=
          (hPoinc h hh).norm_sub_starProjection_le v
      _ ≤ (1 / Real.pi) * h * ‖v‖ :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hinv_le h hh) hpi_nonneg)
            (TauCeti.W1p.norm_gradient_le v) (norm_nonneg _)
            (mul_nonneg hpi_nonneg hh.le)
  have hcGrad_nn : 0 ≤ cGrad := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hProx : IsProxApproximation U_h ψ ψ_h 1 (fun h ↦ (1 / Real.pi) * cGrad * h) := by
    refine isProxApproximation_iff.mpr
      ⟨isErrorRate_const_mul (mul_nonneg hpi_nonneg hcGrad_nn), fun h hh (v_h : U_h h) ↦ ?_⟩
    calc ‖proxHilbert (erealScaleInv ψ 1) (v_h : L2UnitInterval) -
            (proxHilbert (H := U_h h) (erealScaleInv (H := U_h h) (ψ_h h) 1) v_h :
              L2UnitInterval)‖
        ≤ (1 / Real.pi) * (1 / (section6RefineCount h : ℝ)) * cGrad :=
          norm_proxHilbert_sparsityBoxReg_sub_discSparsityBoxReg_le (hMesh h hh) (hPoinc h hh)
            section6LinearLowerBound_le_upperBound (by norm_num) zero_lt_one
            (v_h : p0Submodule unitIntervalOpens hBounded
              (equidistantUnitMesh (section6RefineCount h)))
      _ ≤ (1 / Real.pi) * cGrad * h := by
          rw [mul_right_comm (1 / Real.pi) (1 / (section6RefineCount h : ℝ)) cGrad]
          exact mul_le_mul_of_nonneg_left (hinv_le h hh) (mul_nonneg hpi_nonneg hcGrad_nn)
  have hProj : IsProjApproximation U_h
      (Set.Icc (TauCeti.W1p.value section6LinearLowerBound)
        (TauCeti.W1p.value section6LinearUpperBound))
      (fun h ↦ (1 / Real.pi) * cGrad * h) := by
    refine isProjApproximation_iff.mpr
      ⟨isErrorRate_const_mul (mul_nonneg hpi_nonneg hcGrad_nn), fun h hh (v_h : U_h h) ↦ ?_⟩
    calc ‖projHilbert (Set.Icc (TauCeti.W1p.value section6LinearLowerBound)
              (TauCeti.W1p.value section6LinearUpperBound)) (v_h : L2UnitInterval) -
            projHilbert ((U_h h).starProjection ''
              Set.Icc (TauCeti.W1p.value section6LinearLowerBound)
                (TauCeti.W1p.value section6LinearUpperBound)) (v_h : L2UnitInterval)‖
        ≤ (1 / Real.pi) * (1 / (section6RefineCount h : ℝ)) * cGrad :=
          norm_projHilbert_Icc_sub_projHilbert_image_starProjection_le (hMesh h hh) (hPoinc h hh)
            section6LinearLowerBound_le_upperBound
            (v_h : p0Submodule unitIntervalOpens hBounded
              (equidistantUnitMesh (section6RefineCount h)))
      _ ≤ (1 / Real.pi) * cGrad * h := by
          rw [mul_right_comm (1 / Real.pi) (1 / (section6RefineCount h : ℝ)) cGrad]
          exact mul_le_mul_of_nonneg_left (hinv_le h hh) (mul_nonneg hpi_nonneg hcGrad_nn)
  exact ⟨hTrue, hDisc, hU_fin, hY_fin, hGelfand, hProx, hProj⟩

end Section6LinearProblemWitness

end Papers.arxiv_2402_15948

end
