module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiajie Chen, Joseph Nakao, Jing-Mei Qiu,
   Yang Yang, "A high-order Eulerian-Lagrangian Runge-Kutta finite volume (EL-RK-FV) method for
   scalar nonlinear conservation laws", arXiv:2405.09835, https://arxiv.org/abs/2405.09835.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Quadrature.GaussLegendreLobatto
public import PaperLib.NumericalAnalysis.TimeIntegration.AdaptiveSplitting
public import Papers.arxiv_2405_09835.NonuniformReconstruction
public import Papers.arxiv_2405_09835.SpaceTimeCharacteristic

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Two-Dimensional Strang Splitting, Gauss–Legendre Interval Averages, and 2D Burgers Benchmarks

Formalization of the two-dimensional scalar conservation law framework, finite-volume interval and
cell averages, Gauss–Legendre transverse quadrature coupling, dimensional Strang splitting sweeps,
2D Eulerian–Lagrangian CFL gains, and the six 2D Burgers numerical benchmarks (Examples 4.6–4.11)
from Jiajie Chen, Joseph Nakao, Jing-Mei Qiu, and Yang Yang,
*A high-order Eulerian-Lagrangian Runge-Kutta finite volume (EL-RK-FV) method for scalar nonlinear
conservation laws* (`arXiv:2405.09835`).

## Main declarations

All declarations live in `namespace Papers.arxiv_2405_09835`:

- **2D classical conservation laws, cell/interval averages, and Eq. (3.14) erratum**:
  `IsClassicalConservation2DOn`, `isClassicalConservation2DOn_const`,
  `isClassicalConservation2DOn_zero_right_iff`, `isClassicalConservation2DOn_zero_left_iff`,
  `isClassicalConservation2DOn_planarWave`, `exists_nonconst_isClassicalConservation2DOn_torus`,
  `isWeakConservationSolution_of_isClassicalConservation2DOn`, `intervalAvgX`, `intervalAvgY`,
  `cellAvg2D`, `cellAvg2D_eq_nonuniformCellAvg_intervalAvgX`,
  `intervalIntegral_swap_of_integrableOn`, `cellAvg2D_eq_swap_of_integrableOn`,
  `cellAvg2D_eq_nonuniformCellAvg_intervalAvgY`, `cellAvg2D_const`, `cellAvg2D_mem_Icc`,
  `paperLiteralCellAvg2D`, `paperLiteralCellAvg2D_const`,
  `paperLiteralCellAvg2D_const_ne_one_of_ne`, `paperLiteralCellAvg2D_const_ne_one`,
  `paperLiteralCellAvg2D_eq_cellAvg2D_of_uniform`.
- **Gauss–Legendre interval-average quadrature coupling**:
  `nonuniformCellAvg_eq_unitIntegral`, `nonuniformCellAvg_eq_half_refIntegral`,
  `gaussLegendreRefNode`, `strictMono_gaussLegendreRefNode`, `gaussLegendreRefNode_mem_Ioo`,
  `gaussLegendreRefWeight`, `gaussLegendreRefWeight_pos`, `sum_gaussLegendreRefWeight`,
  `half_mul_sum_gaussLegendreRefWeight`, `gaussLegendreCellNode`,
  `gaussLegendreCellNode_eq_unitNode`, `strictMono_gaussLegendreCellNode`,
  `gaussLegendreCellNode_mem_Ioo`, `gaussLegendreCellAvg`,
  `gaussLegendreCellAvg_eq_unitRule_eval`, `gaussLegendreCellAvg_const`,
  `gaussLegendreCellAvg_eval_poly_eq_nonuniformCellAvg`,
  `gaussLegendreCellAvg_evalCellPoly_eq_polyScaledAvg`, `gaussLegendreCellAvg_wenoAO3ReconPoly_eq`,
  `gaussLegendreCellAvg_eno3ReconPoly_eq`, `gaussLegendreCellAvg_mem_Icc`.
- **2D finite-volume dimensional sweeps and Strang splitting**:
  `piecewiseConstNodalRecon`, `wenoAO3NodalRecon`, `eno3NodalRecon`,
  `wenoAO3NodalRecon_quadrature_avg`, `eno3NodalRecon_quadrature_avg`, `fv2DSweepX`, `fv2DSweepY`,
  `fv2DStrangStep`, `fv2DSweepX_mass_conservation`, `fv2DSweepY_mass_conservation`,
  `fv2DStrangStep_mass_conservation`, `fv2DStrangStep_wenoAO3_mass_conservation`,
  `fv2DStrangStep_eno3_mass_conservation`, `fv2DStrangStep_const`, `fv2DStrangStep_mem_Icc`,
  `fv2DStrangStep_piecewiseConst_mem_Icc`.
- **1D/2D CFL formulas, 2D EL time-stepping gain, and 2D Burgers benchmarks**:
  `eulerian1DCFLStep`, `eulerian2DCFLStep`, `eulerian2DCFLStep_isotropic_eq`, `el2DGlobalTimeLimit`,
  `four_mul_eulerian2DCFLStep_le_el2DGlobalTimeLimit`,
  `four_mul_eulerian2DCFLStep_eq_el2DGlobalTimeLimit_symm`,
  `eulerian2DCFLStep_eight_eq_el2DGlobalTimeLimit_zero`,
  `eulerian2DCFLStep_eight_lt_el2DGlobalTimeLimit_of_pos`, `burgers2DSinInit`,
  `continuous_uncurry_burgers2DSinInit`, `burgers2DSinInit_mem_Icc`, `burgers2DSinInit_zero_zero`,
  `burgers2DSinInit_half_half`, `burgers2DSinInit_timeStep_bounds`, `burgers2DRiemannQuad`,
  `burgers2D4ShocksInit`, `burgers2D4RareInit`, `burgers2D1Shock3RareInit`,
  `burgers2D2Shocks2RareInit`, `burgers2D3Shocks1RareInit`, `riemann2DAxisJump`,
  `riemann2DAxisJump_eq_quad_trace`, `IsBurgersLaxShock`, `isBurgersLaxShock_iff_rankineHugoniot`,
  `IsBurgersRarefaction`, `isBurgersRarefaction_iff_deriv`, `riemann2DAxisSpeed`,
  `IsRiemann2DAxisShock`, `IsRiemann2DAxisRarefaction`, `riemann2DShockCount`,
  `riemann2DRarefactionCount`, `riemann2DShockCount_add_rarefactionCount`,
  `burgers2D4Shocks_classification`, `burgers2D4Rare_classification`,
  `burgers2D1Shock3Rare_classification`, `burgers2D2Shocks2Rare_classification`,
  `burgers2D3Shocks1Rare_classification`, `burgers2DRiemann_benchmark_timeStep_bounds`.

## Source correspondence

- `sec_introduction.tex`:
  - `\label{eq: hyperbolicconservationlaw}`: `IsClassicalConservation2DOn`,
    `isWeakConservationSolution_of_isClassicalConservation2DOn`.
- `sec_ELRKFV_forward.tex` (Section 3.3, lines 356–406):
  - `\label{eq: scalar2d}`, `\label{eq: splitting_x}`, `\label{eq: splitting_y}`:
    `IsClassicalConservation2DOn`, `isClassicalConservation2DOn_zero_right_iff`,
    `isClassicalConservation2DOn_zero_left_iff`, `isClassicalConservation2DOn_planarWave`.
  - Line 369 (Eq. (3.14)), `\label{eq: intervalaverages_x}`, `\label{eq: intervalaverages_y}`:
    `intervalAvgX`, `intervalAvgY`, `cellAvg2D`, `cellAvg2D_eq_nonuniformCellAvg_intervalAvgX`,
    `cellAvg2D_eq_nonuniformCellAvg_intervalAvgY`, `paperLiteralCellAvg2D`,
    `paperLiteralCellAvg2D_const_ne_one`.
  - `\label{eq: cellavg2intavg}` (lines 393–404): `nonuniformCellAvg_eq_half_refIntegral`,
    `gaussLegendreCellAvg`, `gaussLegendreCellAvg_eval_poly_eq_nonuniformCellAvg`,
    `gaussLegendreCellAvg_wenoAO3ReconPoly_eq`, `gaussLegendreCellAvg_eno3ReconPoly_eq`,
    `fv2DSweepX`, `fv2DSweepY`, `fv2DStrangStep`, `fv2DStrangStep_mass_conservation`.
- `sec_numerics.tex` (lines 10–25 & 255–449):
  - `\label{eq: CFL1d}`, `\label{eq: CFL2d}`, `\label{eq: timeconstraint2d}`: `eulerian1DCFLStep`,
    `eulerian2DCFLStep`, `el2DGlobalTimeLimit`, `four_mul_eulerian2DCFLStep_le_el2DGlobalTimeLimit`.
  - `\label{eq: burgers2d}`, `\label{eq: burgers2d_sinIC}` (Example 4.6): `burgers2DSinInit`,
    `continuous_uncurry_burgers2DSinInit`, `burgers2DSinInit_mem_Icc`,
    `burgers2DSinInit_timeStep_bounds`.
  - `\label{eq: 2DRiemann_4shock}`, `\label{eq: 2DRiemann_4rare}`,
    `\label{eq: 2DRiemann_1shock3rare}`, `\label{eq: 2DRiemann_2shocks2rare}`,
    `\label{eq: 2DRiemann_3shock1rare}` (Examples 4.7–4.11): `burgers2DRiemannQuad`,
    `burgers2D4Shocks_classification`, `burgers2D4Rare_classification`,
    `burgers2D1Shock3Rare_classification`, `burgers2D2Shocks2Rare_classification`,
    `burgers2D3Shocks1Rare_classification`, `burgers2DRiemann_benchmark_timeStep_bounds`.

## Formalization notes

- **2D cell-average denominator (`sec_ELRKFV_forward.tex`, line 369, Eq. (3.14))**:
  The 2D cell average on $I_{i, j} = I_i \times I_j$ is printed with denominator
  $\Delta x_i \Delta y_i$ instead of $\Delta x_i \Delta y_j$. On any strictly increasing nonuniform
  2D grid with $\Delta y_i \neq \Delta y_j$, `paperLiteralCellAvg2D` fails both constant
  reproduction (`≠ 1` on $u \equiv 1$) and `\label{eq: cellavg2intavg}` (line 397), as refuted on
  `[0, 2π]²` by `paperLiteralCellAvg2D_const_ne_one`. Replacing $\Delta y_i$ by $\Delta y_j$ in
  `cellAvg2D` restores both properties (`cellAvg2D_const`,
  `cellAvg2D_eq_nonuniformCellAvg_intervalAvgX`).
-/

@[expose] public section

open MeasureTheory Set
open scoped Polynomial

namespace Papers.arxiv_2405_09835

open NumericalAnalysis NumericalAnalysis.FiniteVolume PaperLib.NumericalAnalysis.FiniteVolume

/-! ### 1. 2D Scalar Conservation Laws, Cell & Interval Averages, and Eq. (3.14) Erratum -/

section ConservationAndCellAvg2D

/-- Pointwise classical solution predicate for $u_t + f(u)_x + g(u)_y = 0$ on
$X \times Y \times T \subseteq \mathbb{R}^3$, guarded with `UniqueDiffOn ℝ` on each factor. -/
def IsClassicalConservation2DOn (f g : ℝ → ℝ) (X Y T : Set ℝ) (u : ℝ → ℝ → ℝ → ℝ) : Prop :=
  UniqueDiffOn ℝ X ∧ UniqueDiffOn ℝ Y ∧ UniqueDiffOn ℝ T ∧
    ∀ x ∈ X, ∀ y ∈ Y, ∀ t ∈ T,
      DifferentiableWithinAt ℝ (fun τ ↦ u x y τ) T t ∧
      DifferentiableWithinAt ℝ (fun ξ ↦ f (u ξ y t)) X x ∧
      DifferentiableWithinAt ℝ (fun η ↦ g (u x η t)) Y y ∧
      derivWithin (fun τ ↦ u x y τ) T t + derivWithin (fun ξ ↦ f (u ξ y t)) X x +
        derivWithin (fun η ↦ g (u x η t)) Y y = 0

theorem isClassicalConservation2DOn_def (f g : ℝ → ℝ) (X Y T : Set ℝ) (u : ℝ → ℝ → ℝ → ℝ) :
    IsClassicalConservation2DOn f g X Y T u =
      (UniqueDiffOn ℝ X ∧ UniqueDiffOn ℝ Y ∧ UniqueDiffOn ℝ T ∧
        ∀ x ∈ X, ∀ y ∈ Y, ∀ t ∈ T,
          DifferentiableWithinAt ℝ (fun τ ↦ u x y τ) T t ∧
          DifferentiableWithinAt ℝ (fun ξ ↦ f (u ξ y t)) X x ∧
          DifferentiableWithinAt ℝ (fun η ↦ g (u x η t)) Y y ∧
          derivWithin (fun τ ↦ u x y τ) T t + derivWithin (fun ξ ↦ f (u ξ y t)) X x +
            derivWithin (fun η ↦ g (u x η t)) Y y = 0) := rfl

@[simp, grind =]
theorem isClassicalConservation2DOn_iff {f g : ℝ → ℝ} {X Y T : Set ℝ} {u : ℝ → ℝ → ℝ → ℝ} :
    IsClassicalConservation2DOn f g X Y T u ↔
      UniqueDiffOn ℝ X ∧ UniqueDiffOn ℝ Y ∧ UniqueDiffOn ℝ T ∧
        ∀ x ∈ X, ∀ y ∈ Y, ∀ t ∈ T,
          DifferentiableWithinAt ℝ (fun τ ↦ u x y τ) T t ∧
          DifferentiableWithinAt ℝ (fun ξ ↦ f (u ξ y t)) X x ∧
          DifferentiableWithinAt ℝ (fun η ↦ g (u x η t)) Y y ∧
          derivWithin (fun τ ↦ u x y τ) T t + derivWithin (fun ξ ↦ f (u ξ y t)) X x +
            derivWithin (fun η ↦ g (u x η t)) Y y = 0 := Iff.rfl

/-- Every constant state $u(x, y, t) = c$ solves `IsClassicalConservation2DOn` on any product of
nondegenerate compact intervals. -/
theorem isClassicalConservation2DOn_const (f g : ℝ → ℝ) (c : ℝ) {x₁ x₂ y₁ y₂ t₁ t₂ : ℝ}
    (hx : x₁ < x₂) (hy : y₁ < y₂) (ht : t₁ < t₂) :
    IsClassicalConservation2DOn f g (Icc x₁ x₂) (Icc y₁ y₂) (Icc t₁ t₂) (fun _ _ _ ↦ c) := by
  refine ⟨uniqueDiffOn_Icc hx, uniqueDiffOn_Icc hy, uniqueDiffOn_Icc ht, fun x hx' y hy' t ht' ↦ ?_⟩
  refine ⟨differentiableWithinAt_const c, differentiableWithinAt_const (f c),
    differentiableWithinAt_const (g c), ?_⟩
  rw [(hasDerivWithinAt_const t (Icc t₁ t₂) c).derivWithin (uniqueDiffOn_Icc ht t ht'),
    (hasDerivWithinAt_const x (Icc x₁ x₂) (f c)).derivWithin (uniqueDiffOn_Icc hx x hx'),
    (hasDerivWithinAt_const y (Icc y₁ y₂) (g c)).derivWithin (uniqueDiffOn_Icc hy y hy')]
  ring

/-- Directional $x$-split equivalence: for $g = 0$ and nonempty `Y`,
`IsClassicalConservation2DOn f (fun _ ↦ 0) X Y T u` holds iff `UniqueDiffOn ℝ Y` and every
$y \in Y$ slice solves `IsClassicalConservationOn f X T (fun x t ↦ u x y t)`. -/
theorem isClassicalConservation2DOn_zero_right_iff {f : ℝ → ℝ} {X Y T : Set ℝ} (hYne : Y.Nonempty)
    {u : ℝ → ℝ → ℝ → ℝ} :
    IsClassicalConservation2DOn f (fun _ ↦ 0) X Y T u ↔
      UniqueDiffOn ℝ Y ∧ ∀ y ∈ Y, IsClassicalConservationOn f X T (fun x t ↦ u x y t) := by
  constructor
  · rintro ⟨hX, hY, hT, hpde⟩
    refine ⟨hY, fun y hy ↦ isClassicalConservationOn_iff.mpr ⟨hX, hT, fun x hx t ht ↦ ?_⟩⟩
    obtain ⟨hdt, hdx, _, heq⟩ := hpde x hx y hy t ht
    rw [(hasDerivWithinAt_const y Y (0 : ℝ)).derivWithin (hY y hy), add_zero] at heq
    exact ⟨hdt, hdx, heq⟩
  · rintro ⟨hY, hslice⟩
    obtain ⟨y₀, hy₀⟩ := hYne
    obtain ⟨hX, hT, _⟩ := isClassicalConservationOn_iff.mp (hslice y₀ hy₀)
    refine ⟨hX, hY, hT, fun x hx y hy t ht ↦ ?_⟩
    obtain ⟨hdt, hdx, heq⟩ := (isClassicalConservationOn_iff.mp (hslice y hy)).2.2 x hx t ht
    refine ⟨hdt, hdx, differentiableWithinAt_const 0, ?_⟩
    rw [(hasDerivWithinAt_const y Y (0 : ℝ)).derivWithin (hY y hy), add_zero]
    exact heq

/-- Directional $y$-split equivalence: for $f = 0$ and nonempty `X`,
`IsClassicalConservation2DOn (fun _ ↦ 0) g X Y T u` holds iff `UniqueDiffOn ℝ X` and every
$x \in X$ slice solves `IsClassicalConservationOn g Y T (fun y t ↦ u x y t)`. -/
theorem isClassicalConservation2DOn_zero_left_iff {g : ℝ → ℝ} {X Y T : Set ℝ} (hXne : X.Nonempty)
    {u : ℝ → ℝ → ℝ → ℝ} :
    IsClassicalConservation2DOn (fun _ ↦ 0) g X Y T u ↔
      UniqueDiffOn ℝ X ∧ ∀ x ∈ X, IsClassicalConservationOn g Y T (fun y t ↦ u x y t) := by
  have hswap : IsClassicalConservation2DOn (fun _ ↦ 0) g X Y T u ↔
      IsClassicalConservation2DOn g (fun _ ↦ 0) Y X T (fun y x t ↦ u x y t) := by
    simp only [isClassicalConservation2DOn_iff]
    refine ⟨fun ⟨hX, hY, hT, h⟩ ↦ ⟨hY, hX, hT, fun y hy x hx t ht ↦ ?_⟩,
      fun ⟨hY, hX, hT, h⟩ ↦ ⟨hX, hY, hT, fun x hx y hy t ht ↦ ?_⟩⟩
    · obtain ⟨h1, h2, h3, h4⟩ := h x hx y hy t ht; exact ⟨h1, h3, h2, by linarith⟩
    · obtain ⟨h1, h2, h3, h4⟩ := h y hy x hx t ht; exact ⟨h1, h3, h2, by linarith⟩
  rw [hswap, isClassicalConservation2DOn_zero_right_iff hXne]

/-- Planar traveling-wave solution $u(x, y, t) = \varphi(x + y - (a + b)t)$ for linear fluxes
$f(u) = a u$, $g(u) = b u$. -/
theorem isClassicalConservation2DOn_planarWave {φ : ℝ → ℝ} (hφ : Differentiable ℝ φ) (a b : ℝ)
    {X Y T : Set ℝ} (hX : UniqueDiffOn ℝ X) (hY : UniqueDiffOn ℝ Y) (hT : UniqueDiffOn ℝ T) :
    IsClassicalConservation2DOn (fun v ↦ a * v) (fun v ↦ b * v) X Y T
      (fun x y t ↦ φ (x + y - (a + b) * t)) := by
  refine ⟨hX, hY, hT, fun x hx y hy t ht ↦ ?_⟩
  set z := x + y - (a + b) * t
  have hdt : HasDerivAt (fun τ ↦ φ (x + y - (a + b) * τ)) (deriv φ z * -(a + b)) t := by
    have hlin : HasDerivAt (fun τ ↦ x + y - (a + b) * τ) (-(a + b)) t := by
      have heq : (fun τ ↦ x + y - (a + b) * τ) = fun τ ↦ (x + y) + -(a + b) * τ :=
        funext fun τ ↦ by ring
      rw [heq]
      exact (((hasDerivAt_id t).const_mul (-(a + b))).const_add (x + y)).congr_deriv (by ring)
    exact (hφ z).hasDerivAt.comp t hlin
  have hdx : HasDerivAt (fun ξ ↦ a * φ (ξ + y - (a + b) * t)) (a * deriv φ z) x := by
    have hlin : HasDerivAt (fun ξ ↦ ξ + y - (a + b) * t) 1 x := by
      simpa using ((hasDerivAt_id x).add_const y).sub_const ((a + b) * t)
    simpa [mul_one] using ((hφ z).hasDerivAt.comp x hlin).const_mul a
  have hdy : HasDerivAt (fun η ↦ b * φ (x + η - (a + b) * t)) (b * deriv φ z) y := by
    have hlin : HasDerivAt (fun η ↦ x + η - (a + b) * t) 1 y := by
      simpa using ((hasDerivAt_id y).const_add x).sub_const ((a + b) * t)
    simpa [mul_one] using ((hφ z).hasDerivAt.comp y hlin).const_mul b
  refine ⟨hdt.differentiableAt.differentiableWithinAt,
    hdx.differentiableAt.differentiableWithinAt,
    hdy.differentiableAt.differentiableWithinAt, ?_⟩
  rw [hdt.hasDerivWithinAt.derivWithin (hT t ht), hdx.hasDerivWithinAt.derivWithin (hX x hx),
    hdy.hasDerivWithinAt.derivWithin (hY y hy)]
  ring

/-- Non-constant smooth classical 2D solution witness on $[0, 2\pi]^2 \times [0, 1]$. -/
theorem exists_nonconst_isClassicalConservation2DOn_torus (a b : ℝ) :
    ∃ u : ℝ → ℝ → ℝ → ℝ,
      IsClassicalConservation2DOn (fun v ↦ a * v) (fun v ↦ b * v)
        (Icc 0 (2 * Real.pi)) (Icc 0 (2 * Real.pi)) (Icc 0 1) u ∧
      u 0 0 0 ≠ u (Real.pi / 2) 0 0 := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  exact ⟨fun x y t ↦ Real.sin (x + y - (a + b) * t),
    isClassicalConservation2DOn_planarWave Real.differentiable_sin a b
      (uniqueDiffOn_Icc h2pi) (uniqueDiffOn_Icc h2pi) (uniqueDiffOn_Icc zero_lt_one),
    by simp [Real.sin_pi_div_two]⟩

/-- Classical-to-weak 2D soundness: every globally $C^1$ solution of
`IsClassicalConservation2DOn f g univ univ (Ici 0) u` with $C^1$ fluxes $f, g$ induces a 2D
`IsWeakConservationSolution` on `Fin 2 → ℝ`. -/
theorem isWeakConservationSolution_of_isClassicalConservation2DOn {f g : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hu : ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ u p.1 p.2.1 p.2.2))
    (hclass : IsClassicalConservation2DOn f g univ univ (Ici 0) u) :
    IsWeakConservationSolution (fun s ↦ ![f s, g s])
      (fun x : Fin 2 → ℝ ↦ u (x 0) (x 1) 0) (fun t (x : Fin 2 → ℝ) ↦ u (x 0) (x 1) t) := by
  have hfg : ContDiff ℝ 1 (fun s : ℝ ↦ ![f s, g s]) :=
    contDiff_pi.mpr fun i ↦ by fin_cases i <;> [simpa using hf; simpa using hg]
  have hu2 : ContDiff ℝ 1 (Function.uncurry fun t (x : Fin 2 → ℝ) ↦ u (x 0) (x 1) t) := by
    change ContDiff ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) ↦
      (fun q : ℝ × ℝ × ℝ ↦ u q.1 q.2.1 q.2.2) (p.2 0, (p.2 1, p.1)))
    exact hu.comp (((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).comp contDiff_snd).prodMk
      (((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1).comp contDiff_snd).prodMk contDiff_fst))
  refine isWeakConservationSolution_of_classical hfg hu2 fun t ht x ↦ ?_
  have ht_mem : t ∈ Ici (0 : ℝ) := ht
  have hpde := (hclass.2.2.2 (x 0) (mem_univ _) (x 1) (mem_univ _) t ht_mem).2.2.2
  have hut_diff : DifferentiableAt ℝ (fun s ↦ u (x 0) (x 1) s) t :=
    (hu.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))).differentiable
      one_ne_zero t
  have hdt' : derivWithin (fun τ ↦ u (x 0) (x 1) τ) (Ici 0) t =
      deriv (fun s ↦ u (x 0) (x 1) s) t :=
    hut_diff.hasDerivAt.hasDerivWithinAt.derivWithin (hclass.2.2.1 t ht_mem)
  have hdx : derivWithin (fun ξ ↦ f (u ξ (x 1) t)) univ (x 0) =
      deriv (fun ξ ↦ f (u ξ (x 1) t)) (x 0) := congrFun derivWithin_univ (x 0)
  have hdy : derivWithin (fun η ↦ g (u (x 0) η t)) univ (x 1) =
      deriv (fun η ↦ g (u (x 0) η t)) (x 1) := congrFun derivWithin_univ (x 1)
  have hsum : (∑ i : Fin 2,
      deriv (fun r ↦ (![f (u (Function.update x i r 0) (Function.update x i r 1) t),
        g (u (Function.update x i r 0) (Function.update x i r 1) t)] : Fin 2 → ℝ) i) (x i)) =
      deriv (fun ξ ↦ f (u ξ (x 1) t)) (x 0) + deriv (fun η ↦ g (u (x 0) η t)) (x 1) := by
    rw [Fin.sum_univ_two]; simp
  rw [hsum, ← hdt', ← hdx, ← hdy, ← add_assoc]
  exact hpde

/-- Fixed-$y$ spatial interval average of `u` in $x$ over $[x_L, x_R]$. -/
noncomputable def intervalAvgX (xL xR : ℝ) (u : ℝ → ℝ → ℝ) (y : ℝ) : ℝ :=
  nonuniformCellAvg xL xR (fun x ↦ u x y)

/-- Fixed-$x$ spatial interval average of `u` in $y$ over $[y_L, y_R]$. -/
noncomputable def intervalAvgY (yL yR : ℝ) (u : ℝ → ℝ → ℝ) (x : ℝ) : ℝ :=
  nonuniformCellAvg yL yR (fun y ↦ u x y)

/-- Exact 2D cell average of `u` over $[x_L, x_R] \times [y_L, y_R]$. -/
noncomputable def cellAvg2D (xL xR yL yR : ℝ) (u : ℝ → ℝ → ℝ) : ℝ :=
  ((xR - xL) * (yR - yL))⁻¹ * ∫ y in yL..yR, ∫ x in xL..xR, u x y

theorem intervalAvgX_def (xL xR : ℝ) (u : ℝ → ℝ → ℝ) (y : ℝ) :
    intervalAvgX xL xR u y = nonuniformCellAvg xL xR (fun x ↦ u x y) := rfl

theorem intervalAvgY_def (yL yR : ℝ) (u : ℝ → ℝ → ℝ) (x : ℝ) :
    intervalAvgY yL yR u x = nonuniformCellAvg yL yR (fun y ↦ u x y) := rfl

theorem cellAvg2D_def (xL xR yL yR : ℝ) (u : ℝ → ℝ → ℝ) :
    cellAvg2D xL xR yL yR u =
      ((xR - xL) * (yR - yL))⁻¹ * ∫ y in yL..yR, ∫ x in xL..xR, u x y := rfl

@[simp, grind =] theorem intervalAvgX_zero (xL xR y : ℝ) :
    intervalAvgX xL xR (fun _ _ ↦ 0) y = 0 := by simp [intervalAvgX_def]

@[simp, grind =] theorem intervalAvgY_zero (yL yR x : ℝ) :
    intervalAvgY yL yR (fun _ _ ↦ 0) x = 0 := by simp [intervalAvgY_def]

@[simp, grind =] theorem cellAvg2D_zero (xL xR yL yR : ℝ) :
    cellAvg2D xL xR yL yR (fun _ _ ↦ 0) = 0 := by simp [cellAvg2D_def]

@[simp, grind =] theorem cellAvg2D_same_left (x yL yR : ℝ) (u : ℝ → ℝ → ℝ) :
    cellAvg2D x x yL yR u = 0 := by simp [cellAvg2D_def]

@[simp, grind =] theorem cellAvg2D_same_right (xL xR y : ℝ) (u : ℝ → ℝ → ℝ) :
    cellAvg2D xL xR y y u = 0 := by simp [cellAvg2D_def]

/-- Exact iterated-average identity: `cellAvg2D` equals the $y$-cell average of `intervalAvgX`
unconditionally. -/
theorem cellAvg2D_eq_nonuniformCellAvg_intervalAvgX (xL xR yL yR : ℝ) (u : ℝ → ℝ → ℝ) :
    cellAvg2D xL xR yL yR u = nonuniformCellAvg yL yR (intervalAvgX xL xR u) := by
  rw [cellAvg2D_def, nonuniformCellAvg_def]
  simp_rw [intervalAvgX_def, nonuniformCellAvg_def]
  rw [intervalIntegral.integral_const_mul, ← mul_assoc, mul_inv_rev]

/-- Fubini swap for 2D interval integrals over $[x_L, x_R] \times [y_L, y_R]$ ($x_L \le x_R$,
$y_L \le y_R$) when `Function.uncurry u` is integrable on `Icc xL xR ×ˢ Icc yL yR`. -/
theorem intervalIntegral_swap_of_integrableOn {xL xR yL yR : ℝ} {u : ℝ → ℝ → ℝ}
    (hx : xL ≤ xR) (hy : yL ≤ yR)
    (hint : IntegrableOn (Function.uncurry u) (Icc xL xR ×ˢ Icc yL yR) volume) :
    (∫ y in yL..yR, ∫ x in xL..xR, u x y) = ∫ x in xL..xR, ∫ y in yL..yR, u x y := by
  simp_rw [intervalIntegral.integral_of_le hx, intervalIntegral.integral_of_le hy]
  have hint_ioc : IntegrableOn (Function.uncurry u) (Ioc xL xR ×ˢ Ioc yL yR) volume :=
    hint.mono_set (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hprod : Integrable (Function.uncurry u)
      ((volume.restrict (Ioc xL xR)).prod (volume.restrict (Ioc yL yR))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact hint_ioc
  exact (integral_integral_swap (f := u) hprod).symm

/-- Fubini swap form of `cellAvg2D` for integrable `u` on $[x_L, x_R] \times [y_L, y_R]$. -/
theorem cellAvg2D_eq_swap_of_integrableOn {xL xR yL yR : ℝ} {u : ℝ → ℝ → ℝ}
    (hx : xL ≤ xR) (hy : yL ≤ yR)
    (hint : IntegrableOn (Function.uncurry u) (Icc xL xR ×ˢ Icc yL yR) volume) :
    cellAvg2D xL xR yL yR u =
      ((xR - xL) * (yR - yL))⁻¹ * ∫ x in xL..xR, ∫ y in yL..yR, u x y := by
  rw [cellAvg2D_def, intervalIntegral_swap_of_integrableOn hx hy hint]

/-- Symmetric iterated-average identity: `cellAvg2D` equals `nonuniformCellAvg xL xR (intervalAvgY
yL yR u)` when `Function.uncurry u` is integrable on $[x_L, x_R] \times [y_L, y_R]$. -/
theorem cellAvg2D_eq_nonuniformCellAvg_intervalAvgY {xL xR yL yR : ℝ} {u : ℝ → ℝ → ℝ}
    (hx : xL ≤ xR) (hy : yL ≤ yR)
    (hint : IntegrableOn (Function.uncurry u) (Icc xL xR ×ˢ Icc yL yR) volume) :
    cellAvg2D xL xR yL yR u = nonuniformCellAvg xL xR (intervalAvgY yL yR u) := by
  rw [cellAvg2D_eq_swap_of_integrableOn hx hy hint, nonuniformCellAvg_def]
  simp_rw [intervalAvgY_def, nonuniformCellAvg_def]
  rw [intervalIntegral.integral_const_mul, ← mul_assoc, mul_inv]

/-- Constant reproduction of `cellAvg2D` on any nondegenerate rectangle ($x_L \neq x_R$,
$y_L \neq y_R$). -/
theorem cellAvg2D_const {xL xR yL yR : ℝ} (hx : xL ≠ xR) (hy : yL ≠ yR) (c : ℝ) :
    cellAvg2D xL xR yL yR (fun _ _ ↦ c) = c := by
  rw [cellAvg2D_eq_nonuniformCellAvg_intervalAvgX]
  have hcx : intervalAvgX xL xR (fun _ _ ↦ c) = fun _ ↦ c :=
    funext fun _ ↦ nonuniformCellAvg_const hx c
  rw [hcx, nonuniformCellAvg_const hy c]

/-- Two-dimensional maximum-principle (`[b, a]`) preservation for `cellAvg2D`. -/
theorem cellAvg2D_mem_Icc {xL xR yL yR b a : ℝ} {u : ℝ → ℝ → ℝ} (hx : xL < xR) (hy : yL < yR)
    (hint : IntegrableOn (Function.uncurry u) (Icc xL xR ×ˢ Icc yL yR) volume)
    (hbd : ∀ x ∈ Icc xL xR, ∀ y ∈ Icc yL yR, b ≤ u x y ∧ u x y ≤ a) :
    cellAvg2D xL xR yL yR u ∈ Icc b a := by
  set R := Icc xL xR ×ˢ Icc yL yR
  set S := Ioc xL xR ×ˢ Ioc yL yR
  have hR_fin : volume R < ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top measure_Icc_lt_top measure_Icc_lt_top
  have hconstR : ∀ c : ℝ, IntegrableOn (fun _ : ℝ × ℝ ↦ c) R volume := fun _ ↦
    integrableOn_const hR_fin.ne
  have hfub : ∀ f : ℝ → ℝ → ℝ, IntegrableOn (Function.uncurry f) R volume →
      (∫ y in yL..yR, ∫ x in xL..xR, f x y) = ∫ p in S, Function.uncurry f p := fun f hf ↦ by
    rw [intervalIntegral_swap_of_integrableOn hx.le hy.le hf]
    simp_rw [intervalIntegral.integral_of_le hx.le, intervalIntegral.integral_of_le hy.le]
    have hfS : IntegrableOn (Function.uncurry f) S (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      exact hf.mono_set (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    change (∫ x in Ioc xL xR, ∫ y in Ioc yL yR, Function.uncurry f (x, y)) = _
    rw [← setIntegral_prod (Function.uncurry f) hfS, ← Measure.volume_eq_prod]
  have hint_S := hint.mono_set (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hconstS : ∀ c : ℝ, IntegrableOn (fun _ : ℝ × ℝ ↦ c) S volume := fun c ↦
    (hconstR c).mono_set (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hS_meas : MeasurableSet S := measurableSet_Ioc.prod measurableSet_Ioc
  have hlo : (∫ y in yL..yR, ∫ x in xL..xR, b) ≤ ∫ y in yL..yR, ∫ x in xL..xR, u x y := by
    rw [hfub (fun _ _ ↦ b) (hconstR b), hfub u hint]
    exact setIntegral_mono_on (hconstS b) hint_S hS_meas fun p hp ↦
      (hbd p.1 (Ioc_subset_Icc_self hp.1) p.2 (Ioc_subset_Icc_self hp.2)).1
  have hhi : (∫ y in yL..yR, ∫ x in xL..xR, u x y) ≤ ∫ y in yL..yR, ∫ x in xL..xR, a := by
    rw [hfub u hint, hfub (fun _ _ ↦ a) (hconstR a)]
    exact setIntegral_mono_on hint_S (hconstS a) hS_meas fun p hp ↦
      (hbd p.1 (Ioc_subset_Icc_self hp.1) p.2 (Ioc_subset_Icc_self hp.2)).2
  have hinv : 0 ≤ ((xR - xL) * (yR - yL))⁻¹ :=
    inv_nonneg.mpr (mul_pos (sub_pos.mpr hx) (sub_pos.mpr hy)).le
  refine ⟨?_, ?_⟩
  · rw [← cellAvg2D_const hx.ne hy.ne b, cellAvg2D_def, cellAvg2D_def]
    exact mul_le_mul_of_nonneg_left hlo hinv
  · rw [← cellAvg2D_const hx.ne hy.ne a, cellAvg2D_def, cellAvg2D_def]
    exact mul_le_mul_of_nonneg_left hhi hinv

/-- Mismatched-index 2D cell-average quotient over $[x_i, x_{i+1}] \times [y_j, y_{j+1}]$ dividing
by $\Delta x_i \Delta y_i$ instead of $\Delta x_i \Delta y_j$. -/
noncomputable def paperLiteralCellAvg2D (xGrid yGrid : ℤ → ℝ) (u : ℝ → ℝ → ℝ) (i j : ℤ) : ℝ :=
  ((xGrid (i + 1) - xGrid i) * (yGrid (i + 1) - yGrid i))⁻¹ *
    ∫ y in yGrid j..yGrid (j + 1), ∫ x in xGrid i..xGrid (i + 1), u x y

theorem paperLiteralCellAvg2D_def (xGrid yGrid : ℤ → ℝ) (u : ℝ → ℝ → ℝ) (i j : ℤ) :
    paperLiteralCellAvg2D xGrid yGrid u i j =
      ((xGrid (i + 1) - xGrid i) * (yGrid (i + 1) - yGrid i))⁻¹ *
        ∫ y in yGrid j..yGrid (j + 1), ∫ x in xGrid i..xGrid (i + 1), u x y := rfl

/-- On $u \equiv c$ with $x_i \neq x_{i+1}$, `paperLiteralCellAvg2D` scales $c$ by
$\Delta y_j / \Delta y_i$. -/
theorem paperLiteralCellAvg2D_const {xGrid : ℤ → ℝ} (yGrid : ℤ → ℝ) {i : ℤ}
    (hxi : xGrid i ≠ xGrid (i + 1)) (j : ℤ) (c : ℝ) :
    paperLiteralCellAvg2D xGrid yGrid (fun _ _ ↦ c) i j =
      ((yGrid (j + 1) - yGrid j) / (yGrid (i + 1) - yGrid i)) * c := by
  have hdx : xGrid (i + 1) - xGrid i ≠ 0 := sub_ne_zero.mpr hxi.symm
  rw [paperLiteralCellAvg2D_def]
  simp only [intervalIntegral.integral_const, smul_eq_mul]
  field_simp [hdx]

/-- On any strictly increasing 2D grid with $\Delta y_j \neq \Delta y_i$, `paperLiteralCellAvg2D`
fails both constant reproduction (`≠ 1` on $u \equiv 1$) and the iterated-average identity with
`nonuniformCellAvg` of `intervalAvgX`. -/
theorem paperLiteralCellAvg2D_const_ne_one_of_ne {xGrid yGrid : ℤ → ℝ}
    (hx : StrictMono xGrid) (hy : StrictMono yGrid) {i j : ℤ}
    (hdy : yGrid (j + 1) - yGrid j ≠ yGrid (i + 1) - yGrid i) :
    paperLiteralCellAvg2D xGrid yGrid (fun _ _ ↦ 1) i j ≠ 1 ∧
      paperLiteralCellAvg2D xGrid yGrid (fun _ _ ↦ 1) i j ≠
        nonuniformCellAvg (yGrid j) (yGrid (j + 1))
          (intervalAvgX (xGrid i) (xGrid (i + 1)) (fun _ _ ↦ 1)) := by
  have hxi : xGrid i < xGrid (i + 1) := hx (by omega)
  have hyi : 0 < yGrid (i + 1) - yGrid i := sub_pos.mpr (hy (by omega))
  have hyj : yGrid j < yGrid (j + 1) := hy (by omega)
  have hne1 : paperLiteralCellAvg2D xGrid yGrid (fun _ _ ↦ 1) i j ≠ 1 := by
    rw [paperLiteralCellAvg2D_const yGrid hxi.ne j 1, mul_one]
    exact fun h ↦ hdy ((div_eq_one_iff_eq hyi.ne').mp h)
  have hiter : nonuniformCellAvg (yGrid j) (yGrid (j + 1))
      (intervalAvgX (xGrid i) (xGrid (i + 1)) (fun _ _ ↦ 1)) = 1 := by
    rw [← cellAvg2D_eq_nonuniformCellAvg_intervalAvgX]
    exact cellAvg2D_const hxi.ne hyj.ne 1
  exact ⟨hne1, by rwa [hiter]⟩

/-- Nonuniform grid witness on $[0, 2\pi]^2$: strictly increasing grids `xGrid, yGrid` spanning
$[0, 2\pi]$ at indices `0, 1, 2` for which `paperLiteralCellAvg2D` on $u \equiv 1$ at `(0, 1)`
violates both unit constant reproduction and the iterated-average identity, while `cellAvg2D`
satisfies both. -/
theorem paperLiteralCellAvg2D_const_ne_one :
    ∃ xGrid yGrid : ℤ → ℝ,
      StrictMono xGrid ∧ StrictMono yGrid ∧
      xGrid 0 = 0 ∧ xGrid 2 = 2 * Real.pi ∧ yGrid 0 = 0 ∧ yGrid 2 = 2 * Real.pi ∧
      paperLiteralCellAvg2D xGrid yGrid (fun _ _ ↦ 1) 0 1 ≠ 1 ∧
      paperLiteralCellAvg2D xGrid yGrid (fun _ _ ↦ 1) 0 1 ≠
        nonuniformCellAvg (yGrid 1) (yGrid (1 + 1))
          (intervalAvgX (xGrid 0) (xGrid (0 + 1)) (fun _ _ ↦ 1)) ∧
      cellAvg2D (xGrid 0) (xGrid (0 + 1)) (yGrid 1) (yGrid (1 + 1)) (fun _ _ ↦ 1) = 1 ∧
      cellAvg2D (xGrid 0) (xGrid (0 + 1)) (yGrid 1) (yGrid (1 + 1)) (fun _ _ ↦ 1) =
        nonuniformCellAvg (yGrid 1) (yGrid (1 + 1))
          (intervalAvgX (xGrid 0) (xGrid (0 + 1)) (fun _ _ ↦ 1)) := by
  let xGrid : ℤ → ℝ := fun k ↦ (k : ℝ) * Real.pi
  let yGrid : ℤ → ℝ := fun k ↦
    if k ≤ 1 then (k : ℝ) * (Real.pi / 2) else Real.pi / 2 + ((k : ℝ) - 1) * (3 * Real.pi / 2)
  have hpi : 0 < Real.pi := Real.pi_pos
  have hx : StrictMono xGrid := fun a b hab ↦ mul_lt_mul_of_pos_right (Int.cast_lt.mpr hab) hpi
  have hy : StrictMono yGrid := fun a b hab ↦ by
    have habR : (a : ℝ) < (b : ℝ) := Int.cast_lt.mpr hab
    dsimp only [yGrid]; split_ifs with ha hb hb
    · nlinarith
    · have ha1 : (a : ℝ) ≤ 1 := by exact_mod_cast ha
      have hb2 : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by omega : 2 ≤ b)
      nlinarith
    · omega
    · nlinarith
  have hdy : yGrid (1 + 1) - yGrid 1 ≠ yGrid (0 + 1) - yGrid 0 := by
    dsimp only [yGrid]; norm_num [hpi.ne']
  obtain ⟨hne1, hne_iter⟩ := paperLiteralCellAvg2D_const_ne_one_of_ne hx hy hdy
  exact ⟨xGrid, yGrid, hx, hy, by simp [xGrid], by simp [xGrid], by simp [yGrid],
    by dsimp [yGrid]; ring, hne1, hne_iter,
    cellAvg2D_const (hx (by omega)).ne (hy (by omega)).ne 1,
    cellAvg2D_eq_nonuniformCellAvg_intervalAvgX _ _ _ _ _⟩

/-- On any $y$-uniform grid (`yGrid (k + 1) - yGrid k = dy`), `paperLiteralCellAvg2D` coincides
with `cellAvg2D`. -/
theorem paperLiteralCellAvg2D_eq_cellAvg2D_of_uniform (xGrid : ℤ → ℝ) {yGrid : ℤ → ℝ} {dy : ℝ}
    (hunif : ∀ k : ℤ, yGrid (k + 1) - yGrid k = dy) (u : ℝ → ℝ → ℝ) (i j : ℤ) :
    paperLiteralCellAvg2D xGrid yGrid u i j =
      cellAvg2D (xGrid i) (xGrid (i + 1)) (yGrid j) (yGrid (j + 1)) u := by
  rw [paperLiteralCellAvg2D_def, cellAvg2D_def, hunif i, hunif j]

end ConservationAndCellAvg2D

/-! ### 2. Gauss–Legendre Interval-Average Quadrature Coupling -/

section GaussLegendreCellQuadrature

/-- Unit-interval affine change of variables on $[y_L, y_R]$ ($y_L \neq y_R$). -/
theorem nonuniformCellAvg_eq_unitIntegral {yL yR : ℝ} (hy : yL ≠ yR) (ψ : ℝ → ℝ) :
    nonuniformCellAvg yL yR ψ = ∫ t in (0 : ℝ)..1, ψ (yL + (yR - yL) * t) := by
  have hsub : yR - yL ≠ 0 := sub_ne_zero.mpr hy.symm
  have hfun : (fun t ↦ ψ (yL + (yR - yL) * t)) = fun t ↦ ψ ((yR - yL) * t + yL) :=
    funext fun _ ↦ by rw [add_comm]
  rw [hfun, intervalIntegral.integral_comp_mul_add ψ hsub yL]
  simp only [mul_zero, zero_add, mul_one, sub_add_cancel, smul_eq_mul, nonuniformCellAvg_def]

/-- Reference $[-1, 1]$ change-of-variables identity for `nonuniformCellAvg` ($y_L < y_R$). -/
theorem nonuniformCellAvg_eq_half_refIntegral {yL yR : ℝ} (hy : yL < yR) (ψ : ℝ → ℝ) :
    nonuniformCellAvg yL yR ψ =
      (1 / 2 : ℝ) * ∫ ξ in (-1 : ℝ)..1, ψ (yL + (yR - yL) / 2 * (ξ + 1)) := by
  have hc : (yR - yL) / 2 ≠ 0 := div_ne_zero (sub_ne_zero.mpr hy.ne') two_ne_zero
  have hfun : (fun ξ ↦ ψ (yL + (yR - yL) / 2 * (ξ + 1))) =
      fun ξ ↦ ψ ((yR - yL) / 2 * ξ + (yL + yR) / 2) := funext fun _ ↦ congrArg ψ (by ring)
  rw [hfun, intervalIntegral.integral_comp_mul_add ψ hc ((yL + yR) / 2)]
  have hL : (yR - yL) / 2 * (-1) + (yL + yR) / 2 = yL := by ring
  have hR : (yR - yL) / 2 * 1 + (yL + yR) / 2 = yR := by ring
  rw [hL, hR, smul_eq_mul, ← mul_assoc, nonuniformCellAvg_def]
  congr 1; field_simp [sub_ne_zero.mpr hy.ne']

/-- Reference Gauss–Legendre node $\xi_l = 2 \hat{\xi}_l - 1 \in (-1, 1)$ mapped from
`Quadrature.gaussLegendreUnitNodes M`. -/
noncomputable def gaussLegendreRefNode (M : ℕ) (l : Fin (M + 1)) : ℝ :=
  2 * Quadrature.gaussLegendreUnitNodes M l - 1

/-- Reference Gauss–Legendre weight $w_l = 2 \hat{w}_l$ on $[-1, 1]$ scaled from
`(Quadrature.gaussLegendreUnitRule M).weights`. -/
noncomputable def gaussLegendreRefWeight (M : ℕ) (l : Fin (M + 1)) : ℝ :=
  2 * (Quadrature.gaussLegendreUnitRule M).weights l

/-- Physical Gauss–Legendre node $y_l^{(j)} = y_L + \frac{y_R - y_L}{2}(\xi_l + 1) \in (y_L, y_R)$.
-/
noncomputable def gaussLegendreCellNode (M : ℕ) (yL yR : ℝ) (l : Fin (M + 1)) : ℝ :=
  yL + (yR - yL) / 2 * (gaussLegendreRefNode M l + 1)

/-- `(M + 1)`-point Gauss–Legendre interval-average quadrature over $[y_L, y_R]$. -/
noncomputable def gaussLegendreCellAvg (M : ℕ) (yL yR : ℝ) (ψ : ℝ → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ l : Fin (M + 1), gaussLegendreRefWeight M l * ψ (gaussLegendreCellNode M yL yR l)

theorem gaussLegendreRefNode_def (M : ℕ) (l : Fin (M + 1)) :
    gaussLegendreRefNode M l = 2 * Quadrature.gaussLegendreUnitNodes M l - 1 := rfl

theorem gaussLegendreRefWeight_def (M : ℕ) (l : Fin (M + 1)) :
    gaussLegendreRefWeight M l = 2 * (Quadrature.gaussLegendreUnitRule M).weights l := rfl

theorem gaussLegendreCellNode_def (M : ℕ) (yL yR : ℝ) (l : Fin (M + 1)) :
    gaussLegendreCellNode M yL yR l = yL + (yR - yL) / 2 * (gaussLegendreRefNode M l + 1) := rfl

theorem gaussLegendreCellAvg_def (M : ℕ) (yL yR : ℝ) (ψ : ℝ → ℝ) :
    gaussLegendreCellAvg M yL yR ψ = (1 / 2 : ℝ) * ∑ l : Fin (M + 1),
      gaussLegendreRefWeight M l * ψ (gaussLegendreCellNode M yL yR l) := rfl

/-- The reference Gauss–Legendre nodes on $[-1, 1]$ are strictly increasing. -/
theorem strictMono_gaussLegendreRefNode (M : ℕ) : StrictMono (gaussLegendreRefNode M) :=
  fun _ _ hij ↦ by
    have h := Quadrature.strictMono_gaussLegendreUnitNodes M hij
    rw [gaussLegendreRefNode_def, gaussLegendreRefNode_def]; linarith

/-- Every reference Gauss–Legendre node lies strictly inside $(-1, 1)$. -/
theorem gaussLegendreRefNode_mem_Ioo (M : ℕ) (l : Fin (M + 1)) :
    gaussLegendreRefNode M l ∈ Ioo (-1 : ℝ) 1 := by
  obtain ⟨h0, h1⟩ := Quadrature.gaussLegendreUnitNodes_mem_Ioo M l
  rw [gaussLegendreRefNode_def, mem_Ioo]; exact ⟨by linarith, by linarith⟩

/-- Every reference Gauss–Legendre weight is strictly positive. -/
theorem gaussLegendreRefWeight_pos (M : ℕ) (l : Fin (M + 1)) :
    0 < gaussLegendreRefWeight M l := by
  have hpos := (Quadrature.UnitRule.isPositive_iff _).mp
    (Quadrature.isPositive_gaussLegendreUnitRule M) l
  rw [gaussLegendreRefWeight_def]; linarith

/-- The reference Gauss–Legendre weights on $[-1, 1]$ sum to `2`. -/
@[simp, grind =]
theorem sum_gaussLegendreRefWeight (M : ℕ) :
    ∑ l : Fin (M + 1), gaussLegendreRefWeight M l = 2 := by
  simp_rw [gaussLegendreRefWeight_def]
  rw [← Finset.mul_sum, (Quadrature.isExactOfDegree_gaussLegendreUnitRule M).sum_weights, mul_one]

/-- Half the sum of reference Gauss–Legendre weights equals `1`. -/
@[grind =]
theorem half_mul_sum_gaussLegendreRefWeight (M : ℕ) :
    (1 / 2 : ℝ) * ∑ l : Fin (M + 1), gaussLegendreRefWeight M l = 1 := by
  rw [sum_gaussLegendreRefWeight]; norm_num

/-- Expressing `gaussLegendreCellNode` directly via `Quadrature.gaussLegendreUnitNodes`. -/
theorem gaussLegendreCellNode_eq_unitNode (M : ℕ) (yL yR : ℝ) (l : Fin (M + 1)) :
    gaussLegendreCellNode M yL yR l = yL + (yR - yL) * Quadrature.gaussLegendreUnitNodes M l := by
  rw [gaussLegendreCellNode_def, gaussLegendreRefNode_def]; ring

/-- For $y_L < y_R$, `gaussLegendreCellNode M yL yR` is strictly increasing. -/
theorem strictMono_gaussLegendreCellNode {yL yR : ℝ} (hy : yL < yR) (M : ℕ) :
    StrictMono (gaussLegendreCellNode M yL yR) := fun _ _ hij ↦ by
  have h := Quadrature.strictMono_gaussLegendreUnitNodes M hij
  rw [gaussLegendreCellNode_eq_unitNode, gaussLegendreCellNode_eq_unitNode]; nlinarith

/-- For $y_L < y_R$, every physical Gauss–Legendre node lies strictly inside $(y_L, y_R)$. -/
theorem gaussLegendreCellNode_mem_Ioo {yL yR : ℝ} (hy : yL < yR) (M : ℕ) (l : Fin (M + 1)) :
    gaussLegendreCellNode M yL yR l ∈ Ioo yL yR := by
  obtain ⟨h0, h1⟩ := Quadrature.gaussLegendreUnitNodes_mem_Ioo M l
  rw [gaussLegendreCellNode_eq_unitNode, mem_Ioo]; exact ⟨by nlinarith, by nlinarith⟩

/-- Exact bridge between `gaussLegendreCellAvg` and `(Quadrature.gaussLegendreUnitRule M).eval`. -/
theorem gaussLegendreCellAvg_eq_unitRule_eval (M : ℕ) (yL yR : ℝ) (ψ : ℝ → ℝ) :
    gaussLegendreCellAvg M yL yR ψ =
      (Quadrature.gaussLegendreUnitRule M).eval (fun t ↦ ψ (yL + (yR - yL) * t)) := by
  rw [gaussLegendreCellAvg_def, Quadrature.UnitRule.eval_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [gaussLegendreRefWeight_def, gaussLegendreCellNode_eq_unitNode,
    Quadrature.gaussLegendreUnitRule_nodes, smul_eq_mul]
  ring

/-- `gaussLegendreCellAvg` reproduces constant functions unconditionally. -/
theorem gaussLegendreCellAvg_const (M : ℕ) (yL yR c : ℝ) :
    gaussLegendreCellAvg M yL yR (fun _ ↦ c) = c := by
  simp_rw [gaussLegendreCellAvg_def, ← Finset.sum_mul, ← mul_assoc,
    half_mul_sum_gaussLegendreRefWeight, one_mul]

/-- **Degree-`(2 * M + 1)` polynomial exactness of `gaussLegendreCellAvg`** on $[y_L, y_R]$
($y_L < y_R$). -/
theorem gaussLegendreCellAvg_eval_poly_eq_nonuniformCellAvg {M : ℕ} {yL yR : ℝ} (hy : yL < yR)
    {P : ℝ[X]} (hP : P.natDegree ≤ 2 * M + 1) :
    gaussLegendreCellAvg M yL yR (fun y ↦ P.eval y) =
      nonuniformCellAvg yL yR (fun y ↦ P.eval y) := by
  let A : ℝ[X] := Polynomial.C yL + Polynomial.C (yR - yL) * Polynomial.X
  have hA_deg : A.natDegree ≤ 1 := Polynomial.natDegree_add_le_of_degree_le (by simp)
    (Polynomial.natDegree_mul_le.trans (by simp))
  let Q : ℝ[X] := P.comp A
  have hQ_deg : Q.natDegree ≤ 2 * M + 1 :=
    Polynomial.natDegree_comp_le.trans ((Nat.mul_le_mul_left _ hA_deg).trans (by omega))
  rw [gaussLegendreCellAvg_eq_unitRule_eval, nonuniformCellAvg_eq_unitIntegral hy.ne]
  have hQ_eval : (fun t ↦ P.eval (yL + (yR - yL) * t)) = fun t ↦ Q.eval t :=
    funext fun t ↦ by simp [Q, A, Polynomial.eval_comp]
  rw [hQ_eval]
  exact (Quadrature.UnitRule.isExactOfDegree_iff _ _).mp
    (Quadrature.isExactOfDegree_gaussLegendreUnitRule M) Q hQ_deg

/-- Equivalence of physical `gaussLegendreCellAvg` on `evalCellPoly yMid dy P` (`0 < dy`) and
reference nodal evaluation at $\xi_l / 2$ with `polyScaledAvg (-1 / 2) (1 / 2) P` for
`P.natDegree ≤ 2 * M + 1`. -/
theorem gaussLegendreCellAvg_evalCellPoly_eq_polyScaledAvg {M : ℕ} {dy : ℝ} (hdy : 0 < dy)
    (yMid : ℝ) {P : ℝ[X]} (hP : P.natDegree ≤ 2 * M + 1) :
    gaussLegendreCellAvg M (yMid - dy / 2) (yMid + dy / 2) (evalCellPoly yMid dy P) =
        polyScaledAvg (-1 / 2) (1 / 2) P ∧
      (1 / 2 : ℝ) * ∑ l : Fin (M + 1),
          gaussLegendreRefWeight M l * P.eval (gaussLegendreRefNode M l / 2) =
        polyScaledAvg (-1 / 2) (1 / 2) P := by
  have hnode : ∀ l : Fin (M + 1), gaussLegendreCellNode M (yMid - dy / 2) (yMid + dy / 2) l =
      yMid + dy * (gaussLegendreRefNode M l / 2) := fun l ↦ by rw [gaussLegendreCellNode_def]; ring
  have hhalf : ∀ l : Fin (M + 1), gaussLegendreCellNode M (-1 / 2) (1 / 2) l =
      gaussLegendreRefNode M l / 2 := fun l ↦ by rw [gaussLegendreCellNode_def]; ring
  have href : (1 / 2 : ℝ) * ∑ l : Fin (M + 1),
      gaussLegendreRefWeight M l * P.eval (gaussLegendreRefNode M l / 2) =
        polyScaledAvg (-1 / 2) (1 / 2) P := by
    have h1 : (1 / 2 : ℝ) * ∑ l : Fin (M + 1),
        gaussLegendreRefWeight M l * P.eval (gaussLegendreRefNode M l / 2) =
          gaussLegendreCellAvg M (-1 / 2) (1 / 2) (fun s ↦ P.eval s) := by
      rw [gaussLegendreCellAvg_def]; simp_rw [hhalf]
    rw [h1, gaussLegendreCellAvg_eval_poly_eq_nonuniformCellAvg (by norm_num) hP,
      nonuniformCellAvg_def, polyScaledAvg_def]
  refine ⟨?_, href⟩
  rw [gaussLegendreCellAvg_def]; simp_rw [hnode, evalCellPoly_add_mul hdy.ne']; exact href

private lemma natDegree_quadForm_le_two (a b c : ℝ) :
    (Polynomial.C c + Polynomial.C b * Polynomial.X +
      Polynomial.C a * Polynomial.X ^ 2).natDegree ≤ 2 :=
  Polynomial.natDegree_add_le_of_degree_le
    (Polynomial.natDegree_add_le_of_degree_le (by simp)
      (Polynomial.natDegree_mul_le.trans (by simp)))
    (Polynomial.natDegree_mul_le.trans (by simp))

private lemma natDegree_wenoAO3ReconPoly_le_two (ε dxM1 dx0 dxP1 uM1 u0 uP1 : ℝ) :
    (wenoAO3ReconPoly ε dxM1 dx0 dxP1 uM1 u0 uP1).natDegree ≤ 2 := by
  rw [wenoAO3ReconPoly_def]; dsimp only
  have hpc : (wenoAO3CenterPoly dxM1 dx0 dxP1 uM1 u0 uP1).natDegree ≤ 2 := by
    rw [wenoAO3CenterPoly_def]; exact natDegree_quadForm_le_two _ _ _
  have hpl : (wenoAO3LeftPoly dxM1 dx0 uM1 u0).natDegree ≤ 2 := by
    rw [wenoAO3LeftPoly_def]
    simpa only [zero_mul, Polynomial.C_0, add_zero] using
      natDegree_quadForm_le_two 0 (2 * dx0 * (u0 - uM1) / (dxM1 + dx0)) u0
  have hpr : (wenoAO3RightPoly dx0 dxP1 u0 uP1).natDegree ≤ 2 := by
    rw [wenoAO3RightPoly_def]
    simpa only [zero_mul, Polynomial.C_0, add_zero] using
      natDegree_quadForm_le_two 0 (2 * dx0 * (uP1 - u0) / (dx0 + dxP1)) u0
  refine (Polynomial.natDegree_add_le _ _).trans
    (max_le ?_ ((Polynomial.natDegree_smul_le _ _).trans hpr))
  refine (Polynomial.natDegree_add_le _ _).trans
    (max_le ?_ ((Polynomial.natDegree_smul_le _ _).trans hpl))
  refine (Polynomial.natDegree_smul_le _ _).trans
    ((Polynomial.natDegree_sub_le _ _).trans
      (max_le ?_ ((Polynomial.natDegree_smul_le _ _).trans hpr)))
  exact (Polynomial.natDegree_sub_le _ _).trans
    (max_le hpc ((Polynomial.natDegree_smul_le _ _).trans hpl))

private lemma natDegree_eno3ReconPoly_le_two (dxM2 dxM1 dx0 dxP1 dxP2 uM2 uM1 u0 uP1 uP2 : ℝ) :
    (eno3ReconPoly dxM2 dxM1 dx0 dxP1 dxP2 uM2 uM1 u0 uP1 uP2).natDegree ≤ 2 := by
  rw [eno3ReconPoly_def]; dsimp only; split_ifs
  · rw [eno3LeftPoly_def]; exact natDegree_quadForm_le_two _ _ _
  · rw [eno3RightPoly_def]; exact natDegree_quadForm_le_two _ _ _
  · rw [wenoAO3CenterPoly_def]; exact natDegree_quadForm_le_two _ _ _

/-- **Exact Gauss–Legendre recovery of WENO-AO3 transverse reconstructions** (`1 ≤ M`). -/
theorem gaussLegendreCellAvg_wenoAO3ReconPoly_eq {M : ℕ} (hM : 1 ≤ M) {ε dyM1 dy dyP1 : ℝ}
    (hε : 0 < ε) (hM1 : 0 < dyM1) (hdy : 0 < dy) (hP1 : 0 < dyP1) (yMid uM1 u0 uP1 : ℝ) :
    gaussLegendreCellAvg M (yMid - dy / 2) (yMid + dy / 2)
      (evalCellPoly yMid dy (wenoAO3ReconPoly ε dyM1 dy dyP1 uM1 u0 uP1)) = u0 := by
  have hdeg : (wenoAO3ReconPoly ε dyM1 dy dyP1 uM1 u0 uP1).natDegree ≤ 2 * M + 1 :=
    (natDegree_wenoAO3ReconPoly_le_two _ _ _ _ _ _ _).trans (by omega)
  rw [(gaussLegendreCellAvg_evalCellPoly_eq_polyScaledAvg hdy yMid hdeg).1]
  exact wenoAO3ReconPoly_cellAvg_center hε hM1 hdy hP1 uM1 u0 uP1

/-- **Exact Gauss–Legendre recovery of ENO3 transverse reconstructions** (`1 ≤ M`). -/
theorem gaussLegendreCellAvg_eno3ReconPoly_eq {M : ℕ} (hM : 1 ≤ M)
    {dyM2 dyM1 dy dyP1 dyP2 : ℝ} (hM2 : 0 < dyM2) (hM1 : 0 < dyM1) (hdy : 0 < dy)
    (hP1 : 0 < dyP1) (hP2 : 0 < dyP2) (yMid uM2 uM1 u0 uP1 uP2 : ℝ) :
    gaussLegendreCellAvg M (yMid - dy / 2) (yMid + dy / 2)
      (evalCellPoly yMid dy (eno3ReconPoly dyM2 dyM1 dy dyP1 dyP2 uM2 uM1 u0 uP1 uP2)) = u0 := by
  have hdeg : (eno3ReconPoly dyM2 dyM1 dy dyP1 dyP2 uM2 uM1 u0 uP1 uP2).natDegree ≤ 2 * M + 1 :=
    (natDegree_eno3ReconPoly_le_two _ _ _ _ _ _ _ _ _ _).trans (by omega)
  rw [(gaussLegendreCellAvg_evalCellPoly_eq_polyScaledAvg hdy yMid hdeg).1]
  exact eno3ReconPoly_cellAvg_center hM2 hM1 hdy hP1 hP2 uM2 uM1 u0 uP1 uP2

private lemma half_sum_gaussLegendreRefWeight_mem_Icc {M : ℕ} {b a : ℝ} {f : Fin (M + 1) → ℝ}
    (hf : ∀ l : Fin (M + 1), b ≤ f l ∧ f l ≤ a) :
    b ≤ (1 / 2 : ℝ) * ∑ l : Fin (M + 1), gaussLegendreRefWeight M l * f l ∧
      (1 / 2 : ℝ) * ∑ l : Fin (M + 1), gaussLegendreRefWeight M l * f l ≤ a := by
  have hw : ∀ l : Fin (M + 1), 0 ≤ gaussLegendreRefWeight M l :=
    fun l ↦ (gaussLegendreRefWeight_pos M l).le
  refine ⟨?_, ?_⟩
  · calc b = (1 / 2 : ℝ) * ∑ l : Fin (M + 1), gaussLegendreRefWeight M l * b := by
          rw [← Finset.sum_mul, ← mul_assoc, half_mul_sum_gaussLegendreRefWeight, one_mul]
      _ ≤ (1 / 2 : ℝ) * ∑ l : Fin (M + 1), gaussLegendreRefWeight M l * f l :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_left (hf l).1 (hw l)) (by positivity)
  · calc (1 / 2 : ℝ) * ∑ l : Fin (M + 1), gaussLegendreRefWeight M l * f l
        ≤ (1 / 2 : ℝ) * ∑ l : Fin (M + 1), gaussLegendreRefWeight M l * a :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_left (hf l).2 (hw l)) (by positivity)
      _ = a := by rw [← Finset.sum_mul, ← mul_assoc, half_mul_sum_gaussLegendreRefWeight, one_mul]

/-- Maximum-principle (`[b, a]`) preservation of `gaussLegendreCellAvg`. -/
theorem gaussLegendreCellAvg_mem_Icc {M : ℕ} {yL yR b a : ℝ} {ψ : ℝ → ℝ}
    (hψ : ∀ l : Fin (M + 1),
      b ≤ ψ (gaussLegendreCellNode M yL yR l) ∧ ψ (gaussLegendreCellNode M yL yR l) ≤ a) :
    gaussLegendreCellAvg M yL yR ψ ∈ Icc b a :=
  half_sum_gaussLegendreRefWeight_mem_Icc hψ

end GaussLegendreCellQuadrature

/-! ### 3. 2D Finite-Volume Dimensional Sweeps and Strang Splitting -/

section DimensionalSweepsAndStrang

/-- First-order piecewise-constant transverse nodal reconstructor. -/
def piecewiseConstNodalRecon (M : ℕ) (v : ℤ → ℝ) (k : ℤ) (_l : Fin (M + 1)) : ℝ := v k

/-- Uniform-grid WENO-AO3 transverse nodal reconstructor at local node $\xi_l / 2 \in (-1/2, 1/2)$.
-/
noncomputable def wenoAO3NodalRecon (M : ℕ) (ε h : ℝ) (v : ℤ → ℝ) (k : ℤ) (l : Fin (M + 1)) : ℝ :=
  (wenoAO3ReconPoly ε h h h (v (k - 1)) (v k) (v (k + 1))).eval (gaussLegendreRefNode M l / 2)

/-- Uniform-grid ENO3 transverse nodal reconstructor at local node $\xi_l / 2 \in (-1/2, 1/2)$. -/
noncomputable def eno3NodalRecon (M : ℕ) (h : ℝ) (v : ℤ → ℝ) (k : ℤ) (l : Fin (M + 1)) : ℝ :=
  (eno3ReconPoly h h h h h (v (k - 2)) (v (k - 1)) (v k) (v (k + 1)) (v (k + 2))).eval
    (gaussLegendreRefNode M l / 2)

/-- Finite-volume 2D $x$-directional sweep coupled via transverse Gauss–Legendre quadrature. -/
noncomputable def fv2DSweepX (M : ℕ) (recon : (ℤ → ℝ) → ℤ → Fin (M + 1) → ℝ)
    (stepX : ℝ → (ℤ → ℝ) → (ℤ → ℝ)) (dt : ℝ) (u : ℤ → ℤ → ℝ) (i j : ℤ) : ℝ :=
  (1 / 2 : ℝ) * ∑ l : Fin (M + 1),
    gaussLegendreRefWeight M l * stepX dt (fun m ↦ recon (fun k ↦ u m k) j l) i

/-- Finite-volume 2D $y$-directional sweep coupled via transverse Gauss–Legendre quadrature. -/
noncomputable def fv2DSweepY (M : ℕ) (recon : (ℤ → ℝ) → ℤ → Fin (M + 1) → ℝ)
    (stepY : ℝ → (ℤ → ℝ) → (ℤ → ℝ)) (dt : ℝ) (u : ℤ → ℤ → ℝ) (i j : ℤ) : ℝ :=
  (1 / 2 : ℝ) * ∑ l : Fin (M + 1),
    gaussLegendreRefWeight M l * stepY dt (fun n ↦ recon (fun k ↦ u k n) i l) j

/-- Full second-order 2D finite-volume Strang splitting step composing `fv2DSweepX` and
`fv2DSweepY` via `strangSplitStep`. -/
noncomputable def fv2DStrangStep (M : ℕ) (recon : (ℤ → ℝ) → ℤ → Fin (M + 1) → ℝ)
    (stepX stepY : ℝ → (ℤ → ℝ) → (ℤ → ℝ)) (dt : ℝ) (u : ℤ → ℤ → ℝ) : ℤ → ℤ → ℝ :=
  strangSplitStep (fv2DSweepX M recon stepX) (fv2DSweepY M recon stepY) dt u

theorem piecewiseConstNodalRecon_def (M : ℕ) (v : ℤ → ℝ) (k : ℤ) (l : Fin (M + 1)) :
    piecewiseConstNodalRecon M v k l = v k := rfl

theorem wenoAO3NodalRecon_def (M : ℕ) (ε h : ℝ) (v : ℤ → ℝ) (k : ℤ) (l : Fin (M + 1)) :
    wenoAO3NodalRecon M ε h v k l =
      (wenoAO3ReconPoly ε h h h (v (k - 1)) (v k) (v (k + 1))).eval
        (gaussLegendreRefNode M l / 2) := rfl

theorem eno3NodalRecon_def (M : ℕ) (h : ℝ) (v : ℤ → ℝ) (k : ℤ) (l : Fin (M + 1)) :
    eno3NodalRecon M h v k l =
      (eno3ReconPoly h h h h h (v (k - 2)) (v (k - 1)) (v k) (v (k + 1)) (v (k + 2))).eval
        (gaussLegendreRefNode M l / 2) := rfl

theorem fv2DSweepX_def (M : ℕ) (recon : (ℤ → ℝ) → ℤ → Fin (M + 1) → ℝ)
    (stepX : ℝ → (ℤ → ℝ) → (ℤ → ℝ)) (dt : ℝ) (u : ℤ → ℤ → ℝ) (i j : ℤ) :
    fv2DSweepX M recon stepX dt u i j = (1 / 2 : ℝ) * ∑ l : Fin (M + 1),
      gaussLegendreRefWeight M l * stepX dt (fun m ↦ recon (fun k ↦ u m k) j l) i := rfl

theorem fv2DSweepY_def (M : ℕ) (recon : (ℤ → ℝ) → ℤ → Fin (M + 1) → ℝ)
    (stepY : ℝ → (ℤ → ℝ) → (ℤ → ℝ)) (dt : ℝ) (u : ℤ → ℤ → ℝ) (i j : ℤ) :
    fv2DSweepY M recon stepY dt u i j = (1 / 2 : ℝ) * ∑ l : Fin (M + 1),
      gaussLegendreRefWeight M l * stepY dt (fun n ↦ recon (fun k ↦ u k n) i l) j := rfl

theorem fv2DStrangStep_def (M : ℕ) (recon : (ℤ → ℝ) → ℤ → Fin (M + 1) → ℝ)
    (stepX stepY : ℝ → (ℤ → ℝ) → (ℤ → ℝ)) (dt : ℝ) (u : ℤ → ℤ → ℝ) :
    fv2DStrangStep M recon stepX stepY dt u =
      strangSplitStep (fv2DSweepX M recon stepX) (fv2DSweepY M recon stepY) dt u := rfl

@[simp, grind =]
theorem fv2DStrangStep_apply (M : ℕ) (recon : (ℤ → ℝ) → ℤ → Fin (M + 1) → ℝ)
    (stepX stepY : ℝ → (ℤ → ℝ) → (ℤ → ℝ)) (dt : ℝ) (u : ℤ → ℤ → ℝ) (i j : ℤ) :
    fv2DStrangStep M recon stepX stepY dt u i j =
      fv2DSweepX M recon stepX (dt / 2)
        (fv2DSweepY M recon stepY dt (fv2DSweepX M recon stepX (dt / 2) u)) i j := by
  rw [fv2DStrangStep_def, strangSplitStep_apply]

/-- Unconditional Gauss–Legendre quadrature cell-average conservation for `wenoAO3NodalRecon`
(`1 ≤ M`, `0 < ε`, `0 < h`). -/
theorem wenoAO3NodalRecon_quadrature_avg {M : ℕ} (hM : 1 ≤ M) {ε h : ℝ} (hε : 0 < ε) (hh : 0 < h)
    (v : ℤ → ℝ) (k : ℤ) :
    (1 / 2 : ℝ) * ∑ l : Fin (M + 1),
      gaussLegendreRefWeight M l * wenoAO3NodalRecon M ε h v k l = v k := by
  have hdeg : (wenoAO3ReconPoly ε h h h (v (k - 1)) (v k) (v (k + 1))).natDegree ≤ 2 * M + 1 :=
    (natDegree_wenoAO3ReconPoly_le_two _ _ _ _ _ _ _).trans (by omega)
  simp_rw [wenoAO3NodalRecon_def]
  rw [(gaussLegendreCellAvg_evalCellPoly_eq_polyScaledAvg hh 0 hdeg).2]
  exact wenoAO3ReconPoly_cellAvg_center hε hh hh hh (v (k - 1)) (v k) (v (k + 1))

/-- Unconditional Gauss–Legendre quadrature cell-average conservation for `eno3NodalRecon`
(`1 ≤ M`, `0 < h`). -/
theorem eno3NodalRecon_quadrature_avg {M : ℕ} (hM : 1 ≤ M) {h : ℝ} (hh : 0 < h)
    (v : ℤ → ℝ) (k : ℤ) :
    (1 / 2 : ℝ) * ∑ l : Fin (M + 1),
      gaussLegendreRefWeight M l * eno3NodalRecon M h v k l = v k := by
  have hdeg :
      (eno3ReconPoly h h h h h (v (k - 2)) (v (k - 1)) (v k) (v (k + 1)) (v (k + 2))).natDegree ≤
        2 * M + 1 :=
    (natDegree_eno3ReconPoly_le_two _ _ _ _ _ _ _ _ _ _).trans (by omega)
  simp_rw [eno3NodalRecon_def]
  rw [(gaussLegendreCellAvg_evalCellPoly_eq_polyScaledAvg hh 0 hdeg).2]
  exact eno3ReconPoly_cellAvg_center hh hh hh hh hh
    (v (k - 2)) (v (k - 1)) (v k) (v (k + 1)) (v (k + 2))

private lemma fv2DSweepY_eq_swap_fv2DSweepX (M : ℕ) (recon : (ℤ → ℝ) → ℤ → Fin (M + 1) → ℝ)
    (stepY : ℝ → (ℤ → ℝ) → (ℤ → ℝ)) (dt : ℝ) (u : ℤ → ℤ → ℝ) (i j : ℤ) :
    fv2DSweepY M recon stepY dt u i j = fv2DSweepX M recon stepY dt (Function.swap u) j i := rfl

private lemma fv2DSweepX_sum_eq {M : ℕ} {recon : (ℤ → ℝ) → ℤ → Fin (M + 1) → ℝ}
    {stepX : ℝ → (ℤ → ℝ) → (ℤ → ℝ)} {dt : ℝ} {i₁ i₂ j₁ j₂ : ℤ}
    (hrecon : ∀ (v : ℤ → ℝ) (k : ℤ),
      (1 / 2 : ℝ) * ∑ l : Fin (M + 1), gaussLegendreRefWeight M l * recon v k l = v k)
    (hstepX : ∀ w : ℤ → ℝ, ∑ i ∈ Finset.Icc i₁ i₂, stepX dt w i = ∑ i ∈ Finset.Icc i₁ i₂, w i)
    (u : ℤ → ℤ → ℝ) :
    ∑ i ∈ Finset.Icc i₁ i₂, ∑ j ∈ Finset.Icc j₁ j₂, fv2DSweepX M recon stepX dt u i j =
      ∑ i ∈ Finset.Icc i₁ i₂, ∑ j ∈ Finset.Icc j₁ j₂, u i j := by
  rw [Finset.sum_comm, Eq.comm, Finset.sum_comm, Eq.comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h1 : ∑ i ∈ Finset.Icc i₁ i₂, fv2DSweepX M recon stepX dt u i j =
      (1 / 2 : ℝ) * ∑ l : Fin (M + 1), gaussLegendreRefWeight M l *
        ∑ i ∈ Finset.Icc i₁ i₂, stepX dt (fun m ↦ recon (fun k ↦ u m k) j l) i := by
    simp_rw [fv2DSweepX_def, ← Finset.mul_sum]
    congr 1; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
  rw [h1]
  simp_rw [hstepX, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [← Finset.mul_sum, hrecon]

/-- Exact 2D discrete mass conservation for `fv2DSweepX`. -/
theorem fv2DSweepX_mass_conservation {M : ℕ} {recon : (ℤ → ℝ) → ℤ → Fin (M + 1) → ℝ}
    {stepX : ℝ → (ℤ → ℝ) → (ℤ → ℝ)} {dt : ℝ} {i₁ i₂ j₁ j₂ : ℤ} (dx dy : ℝ)
    (hrecon : ∀ (v : ℤ → ℝ) (k : ℤ),
      (1 / 2 : ℝ) * ∑ l : Fin (M + 1), gaussLegendreRefWeight M l * recon v k l = v k)
    (hstepX : ∀ w : ℤ → ℝ, ∑ i ∈ Finset.Icc i₁ i₂, stepX dt w i = ∑ i ∈ Finset.Icc i₁ i₂, w i)
    (u : ℤ → ℤ → ℝ) :
    ∑ i ∈ Finset.Icc i₁ i₂, ∑ j ∈ Finset.Icc j₁ j₂, dx * dy * fv2DSweepX M recon stepX dt u i j =
      ∑ i ∈ Finset.Icc i₁ i₂, ∑ j ∈ Finset.Icc j₁ j₂, dx * dy * u i j := by
  simp_rw [← Finset.mul_sum]; rw [fv2DSweepX_sum_eq hrecon hstepX u]

/-- Exact 2D discrete mass conservation for `fv2DSweepY`. -/
theorem fv2DSweepY_mass_conservation {M : ℕ} {recon : (ℤ → ℝ) → ℤ → Fin (M + 1) → ℝ}
    {stepY : ℝ → (ℤ → ℝ) → (ℤ → ℝ)} {dt : ℝ} {i₁ i₂ j₁ j₂ : ℤ} (dx dy : ℝ)
    (hrecon : ∀ (v : ℤ → ℝ) (k : ℤ),
      (1 / 2 : ℝ) * ∑ l : Fin (M + 1), gaussLegendreRefWeight M l * recon v k l = v k)
    (hstepY : ∀ w : ℤ → ℝ, ∑ j ∈ Finset.Icc j₁ j₂, stepY dt w j = ∑ j ∈ Finset.Icc j₁ j₂, w j)
    (u : ℤ → ℤ → ℝ) :
    ∑ i ∈ Finset.Icc i₁ i₂, ∑ j ∈ Finset.Icc j₁ j₂, dx * dy * fv2DSweepY M recon stepY dt u i j =
      ∑ i ∈ Finset.Icc i₁ i₂, ∑ j ∈ Finset.Icc j₁ j₂, dx * dy * u i j := by
  simp_rw [← Finset.mul_sum]; congr 1
  rw [Finset.sum_comm]
  simp_rw [fv2DSweepY_eq_swap_fv2DSweepX]
  rw [fv2DSweepX_sum_eq hrecon hstepY (Function.swap u), Finset.sum_comm]

/-- **Exact 2D discrete mass conservation of `fv2DStrangStep`**. -/
theorem fv2DStrangStep_mass_conservation {M : ℕ} {recon : (ℤ → ℝ) → ℤ → Fin (M + 1) → ℝ}
    {stepX stepY : ℝ → (ℤ → ℝ) → (ℤ → ℝ)} {dt : ℝ} {i₁ i₂ j₁ j₂ : ℤ} (dx dy : ℝ)
    (hrecon : ∀ (v : ℤ → ℝ) (k : ℤ),
      (1 / 2 : ℝ) * ∑ l : Fin (M + 1), gaussLegendreRefWeight M l * recon v k l = v k)
    (hstepX : ∀ w : ℤ → ℝ,
      ∑ i ∈ Finset.Icc i₁ i₂, stepX (dt / 2) w i = ∑ i ∈ Finset.Icc i₁ i₂, w i)
    (hstepY : ∀ w : ℤ → ℝ, ∑ j ∈ Finset.Icc j₁ j₂, stepY dt w j = ∑ j ∈ Finset.Icc j₁ j₂, w j)
    (u : ℤ → ℤ → ℝ) :
    ∑ i ∈ Finset.Icc i₁ i₂, ∑ j ∈ Finset.Icc j₁ j₂,
        dx * dy * fv2DStrangStep M recon stepX stepY dt u i j =
      ∑ i ∈ Finset.Icc i₁ i₂, ∑ j ∈ Finset.Icc j₁ j₂, dx * dy * u i j := by
  simp_rw [fv2DStrangStep_apply]
  rw [fv2DSweepX_mass_conservation dx dy hrecon hstepX,
    fv2DSweepY_mass_conservation dx dy hrecon hstepY,
    fv2DSweepX_mass_conservation dx dy hrecon hstepX]

/-- Unconditional 2D discrete mass conservation of `fv2DStrangStep` with `wenoAO3NodalRecon`
(`1 ≤ M`, `0 < ε`, `0 < h`). -/
theorem fv2DStrangStep_wenoAO3_mass_conservation {M : ℕ} (hM : 1 ≤ M) {ε h : ℝ}
    (hε : 0 < ε) (hh : 0 < h) {stepX stepY : ℝ → (ℤ → ℝ) → (ℤ → ℝ)} {dt : ℝ}
    {i₁ i₂ j₁ j₂ : ℤ} (dx dy : ℝ)
    (hstepX : ∀ w : ℤ → ℝ,
      ∑ i ∈ Finset.Icc i₁ i₂, stepX (dt / 2) w i = ∑ i ∈ Finset.Icc i₁ i₂, w i)
    (hstepY : ∀ w : ℤ → ℝ, ∑ j ∈ Finset.Icc j₁ j₂, stepY dt w j = ∑ j ∈ Finset.Icc j₁ j₂, w j)
    (u : ℤ → ℤ → ℝ) :
    ∑ i ∈ Finset.Icc i₁ i₂, ∑ j ∈ Finset.Icc j₁ j₂,
        dx * dy * fv2DStrangStep M (wenoAO3NodalRecon M ε h) stepX stepY dt u i j =
      ∑ i ∈ Finset.Icc i₁ i₂, ∑ j ∈ Finset.Icc j₁ j₂, dx * dy * u i j :=
  fv2DStrangStep_mass_conservation dx dy (wenoAO3NodalRecon_quadrature_avg hM hε hh) hstepX hstepY u

/-- Unconditional 2D discrete mass conservation of `fv2DStrangStep` with `eno3NodalRecon`
(`1 ≤ M`, `0 < h`). -/
theorem fv2DStrangStep_eno3_mass_conservation {M : ℕ} (hM : 1 ≤ M) {h : ℝ} (hh : 0 < h)
    {stepX stepY : ℝ → (ℤ → ℝ) → (ℤ → ℝ)} {dt : ℝ} {i₁ i₂ j₁ j₂ : ℤ} (dx dy : ℝ)
    (hstepX : ∀ w : ℤ → ℝ,
      ∑ i ∈ Finset.Icc i₁ i₂, stepX (dt / 2) w i = ∑ i ∈ Finset.Icc i₁ i₂, w i)
    (hstepY : ∀ w : ℤ → ℝ, ∑ j ∈ Finset.Icc j₁ j₂, stepY dt w j = ∑ j ∈ Finset.Icc j₁ j₂, w j)
    (u : ℤ → ℤ → ℝ) :
    ∑ i ∈ Finset.Icc i₁ i₂, ∑ j ∈ Finset.Icc j₁ j₂,
        dx * dy * fv2DStrangStep M (eno3NodalRecon M h) stepX stepY dt u i j =
      ∑ i ∈ Finset.Icc i₁ i₂, ∑ j ∈ Finset.Icc j₁ j₂, dx * dy * u i j :=
  fv2DStrangStep_mass_conservation dx dy (eno3NodalRecon_quadrature_avg hM hh) hstepX hstepY u

/-- Constant-state preservation of `fv2DStrangStep`. -/
theorem fv2DStrangStep_const {M : ℕ} {recon : (ℤ → ℝ) → ℤ → Fin (M + 1) → ℝ}
    {stepX stepY : ℝ → (ℤ → ℝ) → (ℤ → ℝ)} {dt c : ℝ}
    (hrecon : ∀ (k : ℤ) (l : Fin (M + 1)), recon (fun _ ↦ c) k l = c)
    (hstepX : stepX (dt / 2) (fun _ ↦ c) = fun _ ↦ c)
    (hstepY : stepY dt (fun _ ↦ c) = fun _ ↦ c) :
    fv2DStrangStep M recon stepX stepY dt (fun _ _ ↦ c) = fun _ _ ↦ c := by
  have hx : fv2DSweepX M recon stepX (dt / 2) (fun _ _ ↦ c) = fun _ _ ↦ c := by
    ext i j; rw [fv2DSweepX_def]
    simp_rw [hrecon, hstepX, ← Finset.sum_mul, ← mul_assoc, half_mul_sum_gaussLegendreRefWeight,
      one_mul]
  have hy : fv2DSweepY M recon stepY dt (fun _ _ ↦ c) = fun _ _ ↦ c := by
    ext i j; rw [fv2DSweepY_def]
    simp_rw [hrecon, hstepY, ← Finset.sum_mul, ← mul_assoc, half_mul_sum_gaussLegendreRefWeight,
      one_mul]
  exact strangSplitStep_eq_self_of_fixed hx hy

/-- Maximum-principle (`[b, a]`) preservation of `fv2DStrangStep`. -/
theorem fv2DStrangStep_mem_Icc {M : ℕ} {recon : (ℤ → ℝ) → ℤ → Fin (M + 1) → ℝ}
    {stepX stepY : ℝ → (ℤ → ℝ) → (ℤ → ℝ)} {dt b a : ℝ}
    (hrecon : ∀ v : ℤ → ℝ, (∀ k, b ≤ v k ∧ v k ≤ a) → ∀ k l, b ≤ recon v k l ∧ recon v k l ≤ a)
    (hstepX : ∀ w : ℤ → ℝ, (∀ i, b ≤ w i ∧ w i ≤ a) →
      ∀ i, b ≤ stepX (dt / 2) w i ∧ stepX (dt / 2) w i ≤ a)
    (hstepY : ∀ w : ℤ → ℝ, (∀ j, b ≤ w j ∧ w j ≤ a) →
      ∀ j, b ≤ stepY dt w j ∧ stepY dt w j ≤ a)
    {u : ℤ → ℤ → ℝ} (hu : ∀ i j, b ≤ u i j ∧ u i j ≤ a) (i j : ℤ) :
    b ≤ fv2DStrangStep M recon stepX stepY dt u i j ∧
      fv2DStrangStep M recon stepX stepY dt u i j ≤ a := by
  have hX : ∀ w : ℤ → ℤ → ℝ, (∀ p q, b ≤ w p q ∧ w p q ≤ a) →
      ∀ p q, b ≤ fv2DSweepX M recon stepX (dt / 2) w p q ∧
        fv2DSweepX M recon stepX (dt / 2) w p q ≤ a := fun w hw p q ↦ by
    rw [fv2DSweepX_def]
    exact half_sum_gaussLegendreRefWeight_mem_Icc fun l ↦
      hstepX _ (fun m ↦ hrecon (fun k ↦ w m k) (fun k ↦ hw m k) q l) p
  have hY : ∀ w : ℤ → ℤ → ℝ, (∀ p q, b ≤ w p q ∧ w p q ≤ a) →
      ∀ p q, b ≤ fv2DSweepY M recon stepY dt w p q ∧
        fv2DSweepY M recon stepY dt w p q ≤ a := fun w hw p q ↦ by
    rw [fv2DSweepY_def]
    exact half_sum_gaussLegendreRefWeight_mem_Icc fun l ↦
      hstepY _ (fun n ↦ hrecon (fun k ↦ w k n) (fun k ↦ hw k n) p l) q
  rw [fv2DStrangStep_apply]
  exact hX _ (hY _ (hX u hu)) i j

/-- First-order (`piecewiseConstNodalRecon`) `[b, a]` maximum-principle preservation for
`fv2DStrangStep`. -/
theorem fv2DStrangStep_piecewiseConst_mem_Icc (M : ℕ)
    {stepX stepY : ℝ → (ℤ → ℝ) → (ℤ → ℝ)} {dt b a : ℝ}
    (hstepX : ∀ w : ℤ → ℝ, (∀ i, b ≤ w i ∧ w i ≤ a) →
      ∀ i, b ≤ stepX (dt / 2) w i ∧ stepX (dt / 2) w i ≤ a)
    (hstepY : ∀ w : ℤ → ℝ, (∀ j, b ≤ w j ∧ w j ≤ a) →
      ∀ j, b ≤ stepY dt w j ∧ stepY dt w j ≤ a)
    {u : ℤ → ℤ → ℝ} (hu : ∀ i j, b ≤ u i j ∧ u i j ≤ a) (i j : ℤ) :
    b ≤ fv2DStrangStep M (piecewiseConstNodalRecon M) stepX stepY dt u i j ∧
      fv2DStrangStep M (piecewiseConstNodalRecon M) stepX stepY dt u i j ≤ a :=
  fv2DStrangStep_mem_Icc (fun _ hv k _ ↦ hv k) hstepX hstepY hu i j

end DimensionalSweepsAndStrang

/-! ### 4. 1D/2D CFL Formulas, 2D EL Time-Stepping Gain, and 2D Burgers Benchmarks -/

section CFLGainAndBurgers2DBenchmarks

/-- One-dimensional Eulerian CFL time step `cfl * dx / maxSpeed`. -/
noncomputable def eulerian1DCFLStep (cfl dx maxSpeed : ℝ) : ℝ := cfl * dx / maxSpeed

/-- Two-dimensional Eulerian CFL time step `cfl / (maxSpeedX / dx + maxSpeedY / dy)`. -/
noncomputable def eulerian2DCFLStep (cfl dx dy maxSpeedX maxSpeedY : ℝ) : ℝ :=
  cfl / (maxSpeedX / dx + maxSpeedY / dy)

/-- Two-dimensional Eulerian–Lagrangian global post-merging time-step limit
`4 * min dx dy / (uMax - uMin)`. -/
noncomputable def el2DGlobalTimeLimit (dx dy uMin uMax : ℝ) : ℝ :=
  4 * min dx dy / (uMax - uMin)

theorem eulerian1DCFLStep_def (cfl dx maxSpeed : ℝ) :
    eulerian1DCFLStep cfl dx maxSpeed = cfl * dx / maxSpeed := rfl

theorem eulerian2DCFLStep_def (cfl dx dy maxSpeedX maxSpeedY : ℝ) :
    eulerian2DCFLStep cfl dx dy maxSpeedX maxSpeedY =
      cfl / (maxSpeedX / dx + maxSpeedY / dy) := rfl

theorem el2DGlobalTimeLimit_def (dx dy uMin uMax : ℝ) :
    el2DGlobalTimeLimit dx dy uMin uMax = 4 * min dx dy / (uMax - uMin) := rfl

@[simp, grind =]
theorem eulerian1DCFLStep_eq_cflTimeStep (cfl dx maxSpeed : ℝ) :
    eulerian1DCFLStep cfl dx maxSpeed = cflTimeStep cfl dx maxSpeed := by
  rw [eulerian1DCFLStep_def, cflTimeStep_def]

/-- Isotropic square-mesh (`dy = dx ≠ 0`, equal wave speeds) reduction of `eulerian2DCFLStep`. -/
theorem eulerian2DCFLStep_isotropic_eq (cfl : ℝ) {dx : ℝ} (hdx : dx ≠ 0) (maxSpeed : ℝ) :
    eulerian2DCFLStep cfl dx dx maxSpeed maxSpeed = (cfl / 2) * dx / maxSpeed := by
  rw [eulerian2DCFLStep_def]
  rcases eq_or_ne maxSpeed 0 with rfl | hm
  · simp
  · field_simp [hdx, hm]; ring

/-- **2D Burgers CFL gain**: on a square mesh (`0 < dx`) with `uMin < uMax` and
`M = max |uMin| |uMax|`, `0 < M` and `el2DGlobalTimeLimit` is at least **4 times** the unit-Courant
2D Eulerian CFL time step. -/
theorem four_mul_eulerian2DCFLStep_le_el2DGlobalTimeLimit {dx uMin uMax : ℝ}
    (hdx : 0 < dx) (hu : uMin < uMax) :
    0 < max |uMin| |uMax| ∧
      4 * eulerian2DCFLStep 1 dx dx (max |uMin| |uMax|) (max |uMin| |uMax|) ≤
        el2DGlobalTimeLimit dx dx uMin uMax := by
  set M := max |uMin| |uMax|
  have hM : 0 < M := by
    by_contra hle; push Not at hle
    have h1 := abs_eq_zero.mp (le_antisymm ((le_max_left |uMin| |uMax|).trans hle) (abs_nonneg _))
    have h2 := abs_eq_zero.mp (le_antisymm ((le_max_right |uMin| |uMax|).trans hle) (abs_nonneg _))
    linarith
  refine ⟨hM, ?_⟩
  have huMax_le : uMax ≤ M := (le_abs_self uMax).trans (le_max_right |uMin| |uMax|)
  have huMin_le : -uMin ≤ M := (neg_le_abs uMin).trans (le_max_left |uMin| |uMax|)
  rw [eulerian2DCFLStep_isotropic_eq 1 hdx.ne' M, el2DGlobalTimeLimit_def, min_self]
  have hratio : 2 / M ≤ 4 / (uMax - uMin) := (div_le_div_iff₀ hM (by linarith)).mpr (by linarith)
  calc 4 * ((1 / 2) * dx / M) = (2 / M) * dx := by ring
    _ ≤ (4 / (uMax - uMin)) * dx := mul_le_mul_of_nonneg_right hratio hdx.le
    _ = 4 * dx / (uMax - uMin) := by ring

/-- Tightness of the **4x** 2D CFL gain on symmetric intervals `[-uMax, uMax]` (`0 < uMax`). -/
theorem four_mul_eulerian2DCFLStep_eq_el2DGlobalTimeLimit_symm {dx uMax : ℝ}
    (hdx : dx ≠ 0) (hu : 0 < uMax) :
    4 * eulerian2DCFLStep 1 dx dx (max |-uMax| |uMax|) (max |-uMax| |uMax|) =
      el2DGlobalTimeLimit dx dx (-uMax) uMax := by
  rw [abs_neg, max_self, abs_of_pos hu, eulerian2DCFLStep_isotropic_eq 1 hdx uMax,
    el2DGlobalTimeLimit_def, min_self]
  field_simp [hu.ne']; ring

/-- Exact **8x** positive 2D CFL gain on nonnegative intervals `[0, uMax]` (`0 < dx`, `0 < uMax`).
-/
theorem eulerian2DCFLStep_eight_eq_el2DGlobalTimeLimit_zero {dx uMax : ℝ}
    (hdx : 0 < dx) (hu : 0 < uMax) :
    0 < el2DGlobalTimeLimit dx dx 0 uMax ∧
      eulerian2DCFLStep 8 dx dx uMax uMax = el2DGlobalTimeLimit dx dx 0 uMax := by
  rw [eulerian2DCFLStep_isotropic_eq 8 hdx.ne' uMax, el2DGlobalTimeLimit_def, min_self, sub_zero]
  exact ⟨by positivity, by ring⟩

/-- Strict **> 8x** 2D CFL gain on strictly positive intervals `0 < uMin < uMax` (`0 < dx`). -/
theorem eulerian2DCFLStep_eight_lt_el2DGlobalTimeLimit_of_pos {dx uMin uMax : ℝ}
    (hdx : 0 < dx) (hmin : 0 < uMin) (hmax : uMin < uMax) :
    eulerian2DCFLStep 8 dx dx uMax uMax < el2DGlobalTimeLimit dx dx uMin uMax := by
  rw [eulerian2DCFLStep_isotropic_eq 8 hdx.ne' uMax, el2DGlobalTimeLimit_def, min_self]
  have h1 : 4 * dx / uMax < 4 * dx / (uMax - uMin) :=
    div_lt_div_of_pos_left (by positivity) (by linarith) (by linarith)
  linarith [show (8 / 2 : ℝ) * dx / uMax = 4 * dx / uMax by ring]

/-- Compactly supported sinusoidal initial datum $\sin^2(\pi x)\sin^2(\pi y)$ on $[0, 1]^2$ for 2D
Burgers' equation (zero outside $[0, 1]^2$). -/
noncomputable def burgers2DSinInit (x y : ℝ) : ℝ :=
  if x ∈ Icc 0 1 ∧ y ∈ Icc 0 1 then Real.sin (Real.pi * x) ^ 2 * Real.sin (Real.pi * y) ^ 2 else 0

theorem burgers2DSinInit_def (x y : ℝ) :
    burgers2DSinInit x y =
      if x ∈ Icc 0 1 ∧ y ∈ Icc 0 1 then Real.sin (Real.pi * x) ^ 2 * Real.sin (Real.pi * y) ^ 2
      else 0 := rfl

private lemma sin_pi_clamp_sq_eq (t : ℝ) :
    (if t ∈ Icc (0 : ℝ) 1 then Real.sin (Real.pi * t) ^ 2 else 0) =
      Real.sin (Real.pi * max 0 (min 1 t)) ^ 2 := by
  rcases lt_trichotomy t 0 with ht0 | rfl | ht0
  · have hnot : t ∉ Icc (0 : ℝ) 1 := fun h ↦ by linarith [h.1]
    simp [hnot, min_eq_right (by linarith : t ≤ 1), max_eq_left ht0.le]
  · simp
  · rcases le_or_gt t 1 with ht1 | ht1
    · have hmem : t ∈ Icc (0 : ℝ) 1 := ⟨ht0.le, ht1⟩
      simp [hmem, min_eq_right ht1, max_eq_right ht0.le]
    · have hnot : t ∉ Icc (0 : ℝ) 1 := fun h ↦ by linarith [h.2]
      simp [hnot, min_eq_left ht1.le]

/-- Joint continuity of `Function.uncurry burgers2DSinInit` on $\mathbb{R} \times \mathbb{R}$. -/
theorem continuous_uncurry_burgers2DSinInit : Continuous (Function.uncurry burgers2DSinInit) := by
  have hfac : Function.uncurry burgers2DSinInit = fun p : ℝ × ℝ ↦
      Real.sin (Real.pi * max 0 (min 1 p.1)) ^ 2 * Real.sin (Real.pi * max 0 (min 1 p.2)) ^ 2 := by
    ext ⟨x, y⟩
    rw [Function.uncurry_apply_pair, burgers2DSinInit_def, ← sin_pi_clamp_sq_eq x,
      ← sin_pi_clamp_sq_eq y]
    by_cases hx : x ∈ Icc (0 : ℝ) 1 <;> by_cases hy : y ∈ Icc (0 : ℝ) 1 <;> simp [hx, hy]
  rw [hfac]; fun_prop

/-- Sharp pointwise bounds `0 ≤ burgers2DSinInit x y ≤ 1` on $\mathbb{R}^2$. -/
theorem burgers2DSinInit_mem_Icc (x y : ℝ) : burgers2DSinInit x y ∈ Icc 0 1 := by
  rw [burgers2DSinInit_def, mem_Icc]
  split_ifs
  · have h1 := Real.sin_sq_le_one (Real.pi * x)
    have h2 := Real.sin_sq_le_one (Real.pi * y)
    have h10 : 0 ≤ Real.sin (Real.pi * x) ^ 2 := sq_nonneg _
    exact ⟨by positivity, (mul_le_of_le_one_right h10 h2).trans h1⟩
  · exact ⟨le_rfl, zero_le_one⟩

/-- Lower-bound attainment `burgers2DSinInit 0 0 = 0`. -/
@[simp, grind =]
theorem burgers2DSinInit_zero_zero : burgers2DSinInit 0 0 = 0 := by simp [burgers2DSinInit_def]

/-- Upper-bound attainment `burgers2DSinInit (1 / 2) (1 / 2) = 1`. -/
@[grind =]
theorem burgers2DSinInit_half_half : burgers2DSinInit (1 / 2) (1 / 2) = 1 := by
  have hm : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hp : Real.pi * (1 / 2 : ℝ) = Real.pi / 2 := by ring
  rw [burgers2DSinInit_def, ite_eq_left_of_eq_true _ _ (eq_true ⟨hm, hm⟩), hp, Real.sin_pi_div_two]
  norm_num

/-- Time-step identities on `[0, 1]` (`0 < dx`): `el2DGlobalTimeLimit dx dx 0 1 = 4 * dx`, matching
`eulerian2DCFLStep 8 dx dx 1 1`, with `dt = (39 / 10) * dx` at `CFL = 78 / 10 < 8`. -/
theorem burgers2DSinInit_timeStep_bounds {dx : ℝ} (hdx : 0 < dx) :
    el2DGlobalTimeLimit dx dx 0 1 = 4 * dx ∧
      eulerian2DCFLStep 8 dx dx 1 1 = 4 * dx ∧
      (39 / 10 : ℝ) * dx = eulerian2DCFLStep (78 / 10) dx dx 1 1 ∧
      (39 / 10 : ℝ) * dx < el2DGlobalTimeLimit dx dx 0 1 := by
  rw [el2DGlobalTimeLimit_def, min_self, eulerian2DCFLStep_isotropic_eq 8 hdx.ne' 1,
    eulerian2DCFLStep_isotropic_eq (78 / 10) hdx.ne' 1]
  exact ⟨by ring, by ring, by ring, by linarith⟩

/-- Four-quadrant piecewise-constant 2D Riemann initial datum taking values `(a, b, c, d)` on the
four coordinate quadrants of $\mathbb{R}^2$. -/
noncomputable def burgers2DRiemannQuad (a b c d x y : ℝ) : ℝ :=
  if 0 < x then (if 0 < y then a else d) else (if 0 ≤ y then b else c)

/-- Four-shock 2D Burgers Riemann initial datum with quadrant states `(1, 2, 4, 3)`. -/
noncomputable def burgers2D4ShocksInit (x y : ℝ) : ℝ := burgers2DRiemannQuad 1 2 4 3 x y

/-- Four-rarefaction 2D Burgers Riemann initial datum with quadrant states `(4, 2, 1, 3)`. -/
noncomputable def burgers2D4RareInit (x y : ℝ) : ℝ := burgers2DRiemannQuad 4 2 1 3 x y

/-- One-shock, three-rarefaction 2D Burgers Riemann initial datum with quadrant states
`(4, 3, 2, 1)`. -/
noncomputable def burgers2D1Shock3RareInit (x y : ℝ) : ℝ := burgers2DRiemannQuad 4 3 2 1 x y

/-- Two-shock, two-rarefaction 2D Burgers Riemann initial datum with quadrant states
`(1, 3, 2, 4)`. -/
noncomputable def burgers2D2Shocks2RareInit (x y : ℝ) : ℝ := burgers2DRiemannQuad 1 3 2 4 x y

/-- Three-shock, one-rarefaction 2D Burgers Riemann initial datum with quadrant states
`(1, 2, 3, 4)`. -/
noncomputable def burgers2D3Shocks1RareInit (x y : ℝ) : ℝ := burgers2DRiemannQuad 1 2 3 4 x y

theorem burgers2DRiemannQuad_def (a b c d x y : ℝ) :
    burgers2DRiemannQuad a b c d x y =
      if 0 < x then (if 0 < y then a else d) else (if 0 ≤ y then b else c) := rfl

theorem burgers2D4ShocksInit_def (x y : ℝ) :
    burgers2D4ShocksInit x y = burgers2DRiemannQuad 1 2 4 3 x y := rfl

theorem burgers2D4RareInit_def (x y : ℝ) :
    burgers2D4RareInit x y = burgers2DRiemannQuad 4 2 1 3 x y := rfl

theorem burgers2D1Shock3RareInit_def (x y : ℝ) :
    burgers2D1Shock3RareInit x y = burgers2DRiemannQuad 4 3 2 1 x y := rfl

theorem burgers2D2Shocks2RareInit_def (x y : ℝ) :
    burgers2D2Shocks2RareInit x y = burgers2DRiemannQuad 1 3 2 4 x y := rfl

theorem burgers2D3Shocks1RareInit_def (x y : ℝ) :
    burgers2D3Shocks1RareInit x y = burgers2DRiemannQuad 1 2 3 4 x y := rfl

/-- Ordered `(uMinus, uPlus)` Riemann jump pairs across the four major-axis rays `Fin 4`
($\theta = 0, \pi/2, \pi, 3\pi/2$). -/
def riemann2DAxisJump (a b c d : ℝ) : Fin 4 → ℝ × ℝ := ![(d, a), (b, a), (c, b), (c, d)]

theorem riemann2DAxisJump_def (a b c d : ℝ) :
    riemann2DAxisJump a b c d = ![(d, a), (b, a), (c, b), (c, d)] := rfl

/-- Geometric trace identity anchoring `riemann2DAxisJump` to `burgers2DRiemannQuad` across all
four coordinate half-axes ($r > 0$, $\varepsilon > 0$). -/
theorem riemann2DAxisJump_eq_quad_trace {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) (a b c d : ℝ) :
    riemann2DAxisJump a b c d 0 =
        (burgers2DRiemannQuad a b c d r (-ε), burgers2DRiemannQuad a b c d r ε) ∧
      riemann2DAxisJump a b c d 1 =
        (burgers2DRiemannQuad a b c d (-ε) r, burgers2DRiemannQuad a b c d ε r) ∧
      riemann2DAxisJump a b c d 2 =
        (burgers2DRiemannQuad a b c d (-r) (-ε), burgers2DRiemannQuad a b c d (-r) ε) ∧
      riemann2DAxisJump a b c d 3 =
        (burgers2DRiemannQuad a b c d (-ε) (-r), burgers2DRiemannQuad a b c d ε (-r)) := by
  have hnr : ¬ 0 < -r := by linarith
  have hnε : ¬ 0 < -ε := by linarith
  have hnε0 : ¬ 0 ≤ -ε := by linarith
  have hnr0 : ¬ 0 ≤ -r := by linarith
  simp [riemann2DAxisJump_def, burgers2DRiemannQuad_def, hr, hε, hε.le, hr.le, hnr, hnε, hnε0, hnr0]

/-- Lax entropy shock condition $u_- > u_+$ for 1D Burgers' equation across an axis jump. -/
def IsBurgersLaxShock (uMinus uPlus : ℝ) : Prop := uMinus > uPlus

/-- Rarefaction-wave condition $u_- < u_+$ for 1D Burgers' equation across an axis jump. -/
def IsBurgersRarefaction (uMinus uPlus : ℝ) : Prop := uMinus < uPlus

theorem isBurgersLaxShock_def (uMinus uPlus : ℝ) :
    IsBurgersLaxShock uMinus uPlus = (uMinus > uPlus) := rfl

theorem isBurgersRarefaction_def (uMinus uPlus : ℝ) :
    IsBurgersRarefaction uMinus uPlus = (uMinus < uPlus) := rfl

@[simp, grind =] theorem isBurgersLaxShock_iff (uMinus uPlus : ℝ) :
    IsBurgersLaxShock uMinus uPlus ↔ uMinus > uPlus := Iff.rfl

@[simp, grind =] theorem isBurgersRarefaction_iff (uMinus uPlus : ℝ) :
    IsBurgersRarefaction uMinus uPlus ↔ uMinus < uPlus := Iff.rfl

/-- Equivalence between `IsBurgersLaxShock` and $f'(u_-) > \nu(u_-, u_+) > f'(u_+)$ for
`burgersFlux`. -/
theorem isBurgersLaxShock_iff_rankineHugoniot (uMinus uPlus : ℝ) :
    IsBurgersLaxShock uMinus uPlus ↔
      deriv burgersFlux uMinus > rankineHugoniotSpeed burgersFlux id uMinus uPlus ∧
        rankineHugoniotSpeed burgersFlux id uMinus uPlus > deriv burgersFlux uPlus := by
  rw [isBurgersLaxShock_iff, deriv_burgersFlux, id_eq, id_eq, rankineHugoniotSpeed_burgersFlux]
  exact ⟨fun h ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ by linarith⟩

/-- Equivalence between `IsBurgersRarefaction` and $f'(u_-) < f'(u_+)$ for `burgersFlux`. -/
theorem isBurgersRarefaction_iff_deriv (uMinus uPlus : ℝ) :
    IsBurgersRarefaction uMinus uPlus ↔ deriv burgersFlux uMinus < deriv burgersFlux uPlus := by
  simp

/-- Rankine–Hugoniot normal speed along major axis `k : Fin 4` for `(a, b, c, d)`. -/
noncomputable def riemann2DAxisSpeed (a b c d : ℝ) (k : Fin 4) : ℝ :=
  rankineHugoniotSpeed burgersFlux id (riemann2DAxisJump a b c d k).1
    (riemann2DAxisJump a b c d k).2

/-- Predicate asserting that major axis `k : Fin 4` generates a Lax entropy shock. -/
def IsRiemann2DAxisShock (a b c d : ℝ) (k : Fin 4) : Prop :=
  IsBurgersLaxShock (riemann2DAxisJump a b c d k).1 (riemann2DAxisJump a b c d k).2

/-- Predicate asserting that major axis `k : Fin 4` generates a rarefaction wave. -/
def IsRiemann2DAxisRarefaction (a b c d : ℝ) (k : Fin 4) : Prop :=
  IsBurgersRarefaction (riemann2DAxisJump a b c d k).1 (riemann2DAxisJump a b c d k).2

/-- Number of major axes (`Fin 4`) generating Lax entropy shocks for `(a, b, c, d)`. -/
noncomputable def riemann2DShockCount (a b c d : ℝ) : ℕ :=
  ∑ k : Fin 4, if (riemann2DAxisJump a b c d k).2 < (riemann2DAxisJump a b c d k).1 then 1 else 0

/-- Number of major axes (`Fin 4`) generating rarefaction waves for `(a, b, c, d)`. -/
noncomputable def riemann2DRarefactionCount (a b c d : ℝ) : ℕ :=
  ∑ k : Fin 4, if (riemann2DAxisJump a b c d k).1 < (riemann2DAxisJump a b c d k).2 then 1 else 0

theorem riemann2DAxisSpeed_def (a b c d : ℝ) (k : Fin 4) :
    riemann2DAxisSpeed a b c d k = rankineHugoniotSpeed burgersFlux id
      (riemann2DAxisJump a b c d k).1 (riemann2DAxisJump a b c d k).2 := rfl

theorem isRiemann2DAxisShock_def (a b c d : ℝ) (k : Fin 4) :
    IsRiemann2DAxisShock a b c d k =
      IsBurgersLaxShock (riemann2DAxisJump a b c d k).1 (riemann2DAxisJump a b c d k).2 := rfl

theorem isRiemann2DAxisRarefaction_def (a b c d : ℝ) (k : Fin 4) :
    IsRiemann2DAxisRarefaction a b c d k =
      IsBurgersRarefaction (riemann2DAxisJump a b c d k).1 (riemann2DAxisJump a b c d k).2 := rfl

theorem riemann2DShockCount_def (a b c d : ℝ) :
    riemann2DShockCount a b c d = ∑ k : Fin 4,
      if (riemann2DAxisJump a b c d k).2 < (riemann2DAxisJump a b c d k).1 then 1 else 0 := rfl

theorem riemann2DRarefactionCount_def (a b c d : ℝ) :
    riemann2DRarefactionCount a b c d = ∑ k : Fin 4,
      if (riemann2DAxisJump a b c d k).1 < (riemann2DAxisJump a b c d k).2 then 1 else 0 := rfl

@[simp, grind =] theorem riemann2DAxisSpeed_eq_avg (a b c d : ℝ) (k : Fin 4) :
    riemann2DAxisSpeed a b c d k =
      ((riemann2DAxisJump a b c d k).1 + (riemann2DAxisJump a b c d k).2) / 2 := by
  rw [riemann2DAxisSpeed_def, rankineHugoniotSpeed_burgersFlux]

@[simp, grind =] theorem isRiemann2DAxisShock_iff (a b c d : ℝ) (k : Fin 4) :
    IsRiemann2DAxisShock a b c d k ↔
      (riemann2DAxisJump a b c d k).1 > (riemann2DAxisJump a b c d k).2 := Iff.rfl

@[simp, grind =] theorem isRiemann2DAxisRarefaction_iff (a b c d : ℝ) (k : Fin 4) :
    IsRiemann2DAxisRarefaction a b c d k ↔
      (riemann2DAxisJump a b c d k).1 < (riemann2DAxisJump a b c d k).2 := Iff.rfl

/-- Whenever adjacent quadrant values are distinct, `riemann2DShockCount` and
`riemann2DRarefactionCount` sum to `4`. -/
theorem riemann2DShockCount_add_rarefactionCount {a b c d : ℝ}
    (hda : d ≠ a) (hba : b ≠ a) (hcb : c ≠ b) (hcd : c ≠ d) :
    riemann2DShockCount a b c d + riemann2DRarefactionCount a b c d = 4 := by
  have h1 : ∀ {u v : ℝ}, u ≠ v → (if v < u then 1 else 0) + (if u < v then 1 else 0) = 1 :=
    fun {u v} huv ↦ by
      rcases lt_or_gt_of_ne huv with h | h
      · have hn : ¬ v < u := not_lt_of_gt h
        simp [h, hn]
      · have hn : ¬ u < v := not_lt_of_gt h
        simp [h, hn]
  rw [riemann2DShockCount_def, riemann2DRarefactionCount_def, ← Finset.sum_add_distrib,
    Fin.sum_univ_four]
  simp only [riemann2DAxisJump_def, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  exact (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (h1 hda) (h1 hba)) (h1 hcb))
    (h1 hcd)).trans (by norm_num)

/-- Exact wave classification, Rankine–Hugoniot speeds `(2, 3/2, 3, 7/2)`, and `(4, 0)`
shock-rarefaction counts for quadrant states `(1, 2, 4, 3)` (`burgers2D4ShocksInit`). -/
theorem burgers2D4Shocks_classification :
    (∀ k : Fin 4, IsRiemann2DAxisShock 1 2 4 3 k) ∧
      riemann2DAxisSpeed 1 2 4 3 = ![2, 3 / 2, 3, 7 / 2] ∧
      (riemann2DShockCount 1 2 4 3, riemann2DRarefactionCount 1 2 4 3) = (4, 0) := by
  refine ⟨fun k ↦ by fin_cases k <;> norm_num [riemann2DAxisJump_def], ?_, ?_⟩
  · ext k; fin_cases k <;> norm_num [riemann2DAxisJump_def]
  · rw [riemann2DShockCount_def, riemann2DRarefactionCount_def, Fin.sum_univ_four,
      Fin.sum_univ_four]; norm_num [riemann2DAxisJump_def]

/-- Exact wave classification and `(0, 4)` shock-rarefaction counts for quadrant states
`(4, 2, 1, 3)` (`burgers2D4RareInit`). -/
theorem burgers2D4Rare_classification :
    (∀ k : Fin 4, IsRiemann2DAxisRarefaction 4 2 1 3 k) ∧
      (riemann2DShockCount 4 2 1 3, riemann2DRarefactionCount 4 2 1 3) = (0, 4) := by
  refine ⟨fun k ↦ by fin_cases k <;> norm_num [riemann2DAxisJump_def], ?_⟩
  rw [riemann2DShockCount_def, riemann2DRarefactionCount_def, Fin.sum_univ_four, Fin.sum_univ_four]
  norm_num [riemann2DAxisJump_def]

/-- Exact wave classification (shock at $\theta = 3\pi/2$ of speed `3/2`, rarefactions at
$\theta = 0, \pi/2, \pi$) and `(1, 3)` counts for quadrant states `(4, 3, 2, 1)`
(`burgers2D1Shock3RareInit`). -/
theorem burgers2D1Shock3Rare_classification :
    IsRiemann2DAxisRarefaction 4 3 2 1 0 ∧ IsRiemann2DAxisRarefaction 4 3 2 1 1 ∧
      IsRiemann2DAxisRarefaction 4 3 2 1 2 ∧ IsRiemann2DAxisShock 4 3 2 1 3 ∧
      riemann2DAxisSpeed 4 3 2 1 3 = 3 / 2 ∧
      (riemann2DShockCount 4 3 2 1, riemann2DRarefactionCount 4 3 2 1) = (1, 3) := by
  rw [riemann2DShockCount_def, riemann2DRarefactionCount_def, Fin.sum_univ_four, Fin.sum_univ_four]
  norm_num [riemann2DAxisJump_def]

/-- Exact wave classification (shocks at $\theta = 0, \pi/2$, rarefactions at $\theta = \pi,
3\pi/2$) and `(2, 2)` counts for quadrant states `(1, 3, 2, 4)` (`burgers2D2Shocks2RareInit`). -/
theorem burgers2D2Shocks2Rare_classification :
    IsRiemann2DAxisShock 1 3 2 4 0 ∧ IsRiemann2DAxisShock 1 3 2 4 1 ∧
      IsRiemann2DAxisRarefaction 1 3 2 4 2 ∧ IsRiemann2DAxisRarefaction 1 3 2 4 3 ∧
      (riemann2DShockCount 1 3 2 4, riemann2DRarefactionCount 1 3 2 4) = (2, 2) := by
  rw [riemann2DShockCount_def, riemann2DRarefactionCount_def, Fin.sum_univ_four, Fin.sum_univ_four]
  norm_num [riemann2DAxisJump_def]

/-- Exact wave classification (shocks at $\theta = 0, \pi/2, \pi$, rarefaction at
$\theta = 3\pi/2$) and `(3, 1)` counts for quadrant states `(1, 2, 3, 4)`
(`burgers2D3Shocks1RareInit`). -/
theorem burgers2D3Shocks1Rare_classification :
    IsRiemann2DAxisShock 1 2 3 4 0 ∧ IsRiemann2DAxisShock 1 2 3 4 1 ∧
      IsRiemann2DAxisShock 1 2 3 4 2 ∧ IsRiemann2DAxisRarefaction 1 2 3 4 3 ∧
      (riemann2DShockCount 1 2 3 4, riemann2DRarefactionCount 1 2 3 4) = (3, 1) := by
  rw [riemann2DShockCount_def, riemann2DRarefactionCount_def, Fin.sum_univ_four, Fin.sum_univ_four]
  norm_num [riemann2DAxisJump_def]

/-- Common range `[1, 4]` and large-CFL time-step bounds for all five 2D Burgers Riemann initial
data (`0 < dx`): `dt = (13 / 10) * dx` equals `eulerian2DCFLStep (104 / 10) dx dx 4 4` (`CFL =
104 / 10`) and strictly satisfies `dt < el2DGlobalTimeLimit dx dx 1 4 = (4 / 3) * dx`. -/
theorem burgers2DRiemann_benchmark_timeStep_bounds {dx : ℝ} (hdx : 0 < dx) :
    (∀ x y : ℝ, burgers2D4ShocksInit x y ∈ Icc 1 4 ∧ burgers2D4RareInit x y ∈ Icc 1 4 ∧
        burgers2D1Shock3RareInit x y ∈ Icc 1 4 ∧ burgers2D2Shocks2RareInit x y ∈ Icc 1 4 ∧
        burgers2D3Shocks1RareInit x y ∈ Icc 1 4) ∧
      el2DGlobalTimeLimit dx dx 1 4 = (4 / 3 : ℝ) * dx ∧
      (13 / 10 : ℝ) * dx = eulerian2DCFLStep (104 / 10) dx dx 4 4 ∧
      (13 / 10 : ℝ) * dx < el2DGlobalTimeLimit dx dx 1 4 := by
  have hmem : ∀ {a b c d : ℝ}, a ∈ Icc (1 : ℝ) 4 → b ∈ Icc (1 : ℝ) 4 →
      c ∈ Icc (1 : ℝ) 4 → d ∈ Icc (1 : ℝ) 4 → ∀ x y, burgers2DRiemannQuad a b c d x y ∈ Icc 1 4 :=
    fun ha hb hc hd x y ↦ by rw [burgers2DRiemannQuad_def]; split_ifs <;> assumption
  have h1 : (1 : ℝ) ∈ Icc 1 4 := ⟨by norm_num, by norm_num⟩
  have h2 : (2 : ℝ) ∈ Icc 1 4 := ⟨by norm_num, by norm_num⟩
  have h3 : (3 : ℝ) ∈ Icc 1 4 := ⟨by norm_num, by norm_num⟩
  have h4 : (4 : ℝ) ∈ Icc 1 4 := ⟨by norm_num, by norm_num⟩
  refine ⟨fun x y ↦ ⟨hmem h1 h2 h4 h3 x y, hmem h4 h2 h1 h3 x y, hmem h4 h3 h2 h1 x y,
    hmem h1 h3 h2 h4 x y, hmem h1 h2 h3 h4 x y⟩, ?_, ?_, ?_⟩
  · rw [el2DGlobalTimeLimit_def, min_self]; ring
  · rw [eulerian2DCFLStep_isotropic_eq (104 / 10) hdx.ne' 4]; ring
  · rw [el2DGlobalTimeLimit_def, min_self]; linarith

end CFLGainAndBurgers2DBenchmarks


end Papers.arxiv_2405_09835


