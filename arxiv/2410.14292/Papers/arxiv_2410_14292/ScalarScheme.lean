module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rémi Abgrall, Miaosen Jiao, Yongle Liu,
   Kailiang Wu, "Bound-preserving Point-Average-Moment PolynomiAl-interpreted (PAMPA) scheme:
   One-dimensional case", arXiv:2410.14292 (v2), https://arxiv.org/abs/2410.14292. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One-Dimensional Scalar Bound-Preserving PAMPA Scheme

Formalization of the one-dimensional scalar Point-Average-Moment PolynomiAl-interpreted (PAMPA)
scheme, convex flux and residual blending limiters, and scalar benchmark fluxes of
`arXiv:2410.14292v2` under standard Lean axioms:

1. **Parabolic PAMPA basis and cell reconstruction**: reference shape functions `pampaBasis0`,
   `pampaBasisHalf`, `pampaBasis1` and cell reconstruction `pampaParabolic` with nodal, integral,
   quadratic reproduction, and spatial derivative formulas.
2. **First-order and third-order scalar PAMPA schemes**: `llfFlux`, `endpointWaveSpeed`,
   `intervalWaveSpeed`, Mean Value Theorem and convex/concave secant bounds, low-order updates
   `loAvgStep` and `loPtStep` with bound preservation, and third-order residuals/updates
   `hoResRight`, `hoResLeft`, `hoAvgStep`, `hoPtStep`.
3. **Blended fluxes and residuals**: `blendedFlux`, `blendedAvgStep`, `riemannIntermState`,
   `globalAvgBlendCoeff`, `blendedResRight`, `blendedResLeft`, `blendedPtStep`,
   `globalPtBlendCoeff`, optimality, and bound preservation on `Set.Icc uMin uMax`.
4. **Scalar benchmark fluxes and Buckley–Leverett sharpness**: `linearAdvectionFlux`,
   `burgersFlux`, and non-convex `buckleyLeverettFlux` with global Lipschitz constant `3` and an
   explicit rational counterexample showing endpoint wave speeds fail on non-convex fluxes.

## Main declarations

- Parabolic reconstruction: `pampaBasis0`, `pampaBasisHalf`, `pampaBasis1`, `pampaParabolic`,
  `pampaParabolic_left`, `pampaParabolic_right`, `integral_pampaParabolic`,
  `pampaParabolic_eq_of_quadratic`, `deriv_pampaParabolic`, `deriv_pampaParabolic_left`,
  `deriv_pampaParabolic_right`, `deriv_pampaParabolic_pred_right`, `deriv_pampaParabolic_mid`.
- First-order and high-order schemes: `llfFlux`, `endpointWaveSpeed`, `intervalWaveSpeed`,
  `abs_sub_le_intervalWaveSpeed_mul`, `abs_sub_le_endpointWaveSpeed_mul`, `loResRight`,
  `loResLeft`, `loAvgStep`, `loPtStep`, `loAvgStep_mem_Icc`, `loPtStep_mem_Icc`, `posPart`,
  `negPart`, `hoResRight`, `hoResLeft`, `hoAvgStep`, `hoPtStep`.
- Convex limiting: `fluxDiff`, `blendedFlux`, `blendedAvgStep`, `riemannIntermState`,
  `avgIntermLeft`, `avgIntermRight`, `globalAvgBlendCoeff`,
  `perturbed_mem_Icc_iff_le_globalAvgBlendCoeff`, `blendedAvgStep_mem_Icc_of_le`,
  `blendedAvgStep_mem_Icc`, `blendedAvgStep_mem_Icc_of_monotone_deriv`, `resDiffRight`,
  `resDiffLeft`, `blendedResRight`, `blendedResLeft`, `blendedPtStep`, `ptRiemannLeft`,
  `ptRiemannRight`, `ptIntermLeft`, `ptIntermRight`, `globalPtBlendCoeff`,
  `blendedPtStep_mem_Icc_of_le`, `blendedPtStep_mem_Icc`, `blendedPtStep_mem_Icc_of_monotone_deriv`.
- Benchmark fluxes & sharpness: `linearAdvectionFlux`, `burgersFlux`, `buckleyLeverettFlux`,
  `buckleyLeverettDeriv`, `lipschitzWith_buckleyLeverettFlux`,
  `buckleyLeverett_endpointWaveSpeed_counterexample`.

## Source correspondence

- Section 2 (`\label{sec2}`, Eqs. `(2.1)`–`(2.9)`): parabolic reconstruction, `llfFlux`,
  `endpointWaveSpeed`, `loResRight`, `loResLeft`, `loAvgStep`, `loPtStep`, `hoResRight`,
  `hoResLeft`, `hoAvgStep`, `hoPtStep`.
- Subsection 3.1 (`\label{subsec:average}`, Eqs. `(3.1)`–`(3.6)`, Proposition 3.1): `fluxDiff`,
  `blendedFlux`, `blendedAvgStep`, `riemannIntermState`, `avgIntermLeft`, `avgIntermRight`,
  `globalAvgBlendCoeff`, `blendedAvgStep_mem_Icc`.
- Subsection 3.2 (`\label{subsec:point}`, Eqs. `(3.7)`–`(3.15)`, Proposition 3.2): `resDiffRight`,
  `resDiffLeft`, `blendedResRight`, `blendedResLeft`, `blendedPtStep`, `ptRiemannLeft`,
  `ptRiemannRight`, `ptIntermLeft`, `ptIntermRight`, `globalPtBlendCoeff`, `blendedPtStep_mem_Icc`.
- Subsection 4.1 (`\label{subsec41}`, lines 605–609, 707–716): `linearAdvectionFlux`,
  `burgersFlux`, `buckleyLeverettFlux`.

## Formalization Notes

- **Endpoint wave speed on non-convex fluxes (`arXiv:2410.14292v2`, Eq. `(2.3)`, line 289, and
  Proposition 3.1)**: For non-convex fluxes such as `buckleyLeverettFlux` (Section 4.1 Example 3),
  the two-endpoint wave speed $\alpha_j = \max(|f'(\bar{u}_{j-1/2}^n)|, |f'(\bar{u}_{j+1/2}^n)|)$
  need not bound $|f'|$ across $[\bar{u}_{j-1/2}^n, \bar{u}_{j+1/2}^n]$. Theorem
  `buckleyLeverett_endpointWaveSpeed_counterexample` exhibits 4-periodic states in $[0, 1]$ at
  $\lambda = 1 / 10$ satisfying positivity and all CFL bounds for which $u_2^* < 0$, `(3.5)` is
  negative, and `blendedAvgStep` exits $[0, 1]$ (both unclamped and clamped to $[0, 1]$). Using any
  valid secant bound such as `intervalWaveSpeed` (`blendedAvgStep_mem_Icc`), or restricting
  `endpointWaveSpeed` to convex/concave fluxes (`blendedAvgStep_mem_Icc_of_monotone_deriv`),
  restores bound preservation.
-/

@[expose] public section

namespace Papers.arxiv_2410_14292

/-! ### Parabolic PAMPA Basis and Cell Reconstruction -/

private theorem hasDerivAt_cubic (c₃ c₂ c₁ c₀ x : ℝ) :
    HasDerivAt (fun t ↦ c₃ * t ^ 3 + c₂ * t ^ 2 + c₁ * t + c₀)
      (3 * c₃ * x ^ 2 + 2 * c₂ * x + c₁) x := by
  have h := (((hasDerivAt_pow 3 x).const_mul c₃).add ((hasDerivAt_pow 2 x).const_mul c₂)).add
    (((hasDerivAt_id x).const_mul c₁).add (hasDerivAt_const x c₀))
  have hd : c₃ * (3 * x ^ (3 - 1)) + c₂ * (2 * x ^ (2 - 1)) + (c₁ * 1 + 0) =
      3 * c₃ * x ^ 2 + 2 * c₂ * x + c₁ := by ring
  rw [← hd]
  exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ by simp; ring)

/-- Left-endpoint quadratic PAMPA reference basis function $\ell_0(s) = (1 - s)(1 - 3s)$. -/
noncomputable def pampaBasis0 (s : ℝ) : ℝ := (1 - s) * (1 - 3 * s)

/-- Cell-average quadratic PAMPA reference basis function $\ell_{1/2}(s) = 6s(1 - s)$. -/
noncomputable def pampaBasisHalf (s : ℝ) : ℝ := 6 * s * (1 - s)

/-- Right-endpoint quadratic PAMPA reference basis function $\ell_1(s) = s(3s - 2)$. -/
noncomputable def pampaBasis1 (s : ℝ) : ℝ := s * (3 * s - 2)

theorem pampaBasis0_def (s : ℝ) : pampaBasis0 s = (1 - s) * (1 - 3 * s) := rfl
theorem pampaBasisHalf_def (s : ℝ) : pampaBasisHalf s = 6 * s * (1 - s) := rfl
theorem pampaBasis1_def (s : ℝ) : pampaBasis1 s = s * (3 * s - 2) := rfl

@[simp, grind =] theorem pampaBasis0_zero : pampaBasis0 0 = 1 := by rw [pampaBasis0_def]; ring
@[simp, grind =] theorem pampaBasis0_one : pampaBasis0 1 = 0 := by rw [pampaBasis0_def]; ring
@[simp, grind =] theorem pampaBasisHalf_zero : pampaBasisHalf 0 = 0 := by
  rw [pampaBasisHalf_def]; ring
@[simp, grind =] theorem pampaBasisHalf_one : pampaBasisHalf 1 = 0 := by
  rw [pampaBasisHalf_def]; ring
@[simp, grind =] theorem pampaBasis1_zero : pampaBasis1 0 = 0 := by rw [pampaBasis1_def]; ring
@[simp, grind =] theorem pampaBasis1_one : pampaBasis1 1 = 1 := by rw [pampaBasis1_def]; ring

/-- Partition-of-unity identity $\ell_0(s) + \ell_{1/2}(s) + \ell_1(s) = 1$. -/
@[simp, grind =] theorem pampaBasis_sum_eq_one (s : ℝ) :
    pampaBasis0 s + pampaBasisHalf s + pampaBasis1 s = 1 := by
  rw [pampaBasis0_def, pampaBasisHalf_def, pampaBasis1_def]; ring

/-- First-moment identity $\frac{1}{2}\ell_{1/2}(s) + \ell_1(s) = s$. -/
theorem pampaBasis_linear_eq (s : ℝ) : pampaBasisHalf s * (1 / 2) + pampaBasis1 s = s := by
  rw [pampaBasisHalf_def, pampaBasis1_def]; ring

/-- Second-moment identity $\frac{1}{3}\ell_{1/2}(s) + \ell_1(s) = s^2$. -/
theorem pampaBasis_quadratic_eq (s : ℝ) : pampaBasisHalf s * (1 / 3) + pampaBasis1 s = s ^ 2 := by
  rw [pampaBasisHalf_def, pampaBasis1_def]; ring

/-- Exact derivative $\ell_0'(s) = 6s - 4$ of `pampaBasis0`. -/
theorem hasDerivAt_pampaBasis0 (s : ℝ) : HasDerivAt pampaBasis0 (6 * s - 4) s := by
  have hd : 6 * s - 4 = 3 * 0 * s ^ 2 + 2 * 3 * s + (-4) := by ring
  rw [hd]
  exact (hasDerivAt_cubic 0 3 (-4) 1 s).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ by rw [pampaBasis0_def]; ring)

/-- Exact derivative $\ell_{1/2}'(s) = 6 - 12s$ of `pampaBasisHalf`. -/
theorem hasDerivAt_pampaBasisHalf (s : ℝ) : HasDerivAt pampaBasisHalf (6 - 12 * s) s := by
  have hd : 6 - 12 * s = 3 * 0 * s ^ 2 + 2 * (-6) * s + 6 := by ring
  rw [hd]
  exact (hasDerivAt_cubic 0 (-6) 6 0 s).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ by rw [pampaBasisHalf_def]; ring)

/-- Exact derivative $\ell_1'(s) = 6s - 2$ of `pampaBasis1`. -/
theorem hasDerivAt_pampaBasis1 (s : ℝ) : HasDerivAt pampaBasis1 (6 * s - 2) s := by
  have hd : 6 * s - 2 = 3 * 0 * s ^ 2 + 2 * 3 * s + (-2) := by ring
  rw [hd]
  exact (hasDerivAt_cubic 0 3 (-2) 0 s).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ by rw [pampaBasis1_def]; ring)

@[simp, grind =] theorem deriv_pampaBasis0 (s : ℝ) : deriv pampaBasis0 s = 6 * s - 4 :=
  (hasDerivAt_pampaBasis0 s).deriv
@[simp, grind =] theorem deriv_pampaBasisHalf (s : ℝ) : deriv pampaBasisHalf s = 6 - 12 * s :=
  (hasDerivAt_pampaBasisHalf s).deriv
@[simp, grind =] theorem deriv_pampaBasis1 (s : ℝ) : deriv pampaBasis1 s = 6 * s - 2 :=
  (hasDerivAt_pampaBasis1 s).deriv

/-- Unit-interval integral $\int_0^1 \ell_0(s)\,\mathrm{d}s = 0$. -/
@[simp, grind =] theorem integral_pampaBasis0 : (∫ s in (0 : ℝ)..1, pampaBasis0 s) = 0 := by
  have hF : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t ↦ 1 * t ^ 3 + (-2) * t ^ 2 + 1 * t + 0) (pampaBasis0 s) s := fun s _ ↦ by
    have hd : pampaBasis0 s = 3 * 1 * s ^ 2 + 2 * (-2) * s + 1 := by rw [pampaBasis0_def]; ring
    rw [hd]; exact hasDerivAt_cubic 1 (-2) 1 0 s
  have hc : Continuous pampaBasis0 := by unfold pampaBasis0; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hc.intervalIntegrable 0 1)]; norm_num

/-- Unit-interval integral $\int_0^1 \ell_{1/2}(s)\,\mathrm{d}s = 1$. -/
@[simp, grind =] theorem integral_pampaBasisHalf : (∫ s in (0 : ℝ)..1, pampaBasisHalf s) = 1 := by
  have hF : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t ↦ (-2) * t ^ 3 + 3 * t ^ 2 + 0 * t + 0) (pampaBasisHalf s) s :=
    fun s _ ↦ by
      have hd : pampaBasisHalf s = 3 * (-2) * s ^ 2 + 2 * 3 * s + 0 := by
        rw [pampaBasisHalf_def]; ring
      rw [hd]; exact hasDerivAt_cubic (-2) 3 0 0 s
  have hc : Continuous pampaBasisHalf := by unfold pampaBasisHalf; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hc.intervalIntegrable 0 1)]; norm_num

/-- Unit-interval integral $\int_0^1 \ell_1(s)\,\mathrm{d}s = 0$. -/
@[simp, grind =] theorem integral_pampaBasis1 : (∫ s in (0 : ℝ)..1, pampaBasis1 s) = 0 := by
  have hF : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t ↦ 1 * t ^ 3 + (-1) * t ^ 2 + 0 * t + 0) (pampaBasis1 s) s := fun s _ ↦ by
    have hd : pampaBasis1 s = 3 * 1 * s ^ 2 + 2 * (-1) * s + 0 := by rw [pampaBasis1_def]; ring
    rw [hd]; exact hasDerivAt_cubic 1 (-1) 0 0 s
  have hc : Continuous pampaBasis1 := by unfold pampaBasis1; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hc.intervalIntegrable 0 1)]; norm_num

/-- Cell-local parabolic PAMPA reconstruction on $[j\,\Delta x, (j + 1)\,\Delta x]$. -/
noncomputable def pampaParabolic (dx : ℝ) (uAvg uPt : ℤ → ℝ) (j : ℤ) (x : ℝ) : ℝ :=
  uPt j * pampaBasis0 ((x - j * dx) / dx) + uAvg j * pampaBasisHalf ((x - j * dx) / dx) +
    uPt (j + 1) * pampaBasis1 ((x - j * dx) / dx)

theorem pampaParabolic_def (dx : ℝ) (uAvg uPt : ℤ → ℝ) (j : ℤ) (x : ℝ) :
    pampaParabolic dx uAvg uPt j x = uPt j * pampaBasis0 ((x - j * dx) / dx) +
      uAvg j * pampaBasisHalf ((x - j * dx) / dx) +
      uPt (j + 1) * pampaBasis1 ((x - j * dx) / dx) := rfl

/-- Evaluating `pampaParabolic` at the left cell interface $x_j = j\,\Delta x$ recovers `uPt j`. -/
@[simp, grind =] theorem pampaParabolic_left (dx : ℝ) (uAvg uPt : ℤ → ℝ) (j : ℤ) :
    pampaParabolic dx uAvg uPt j (j * dx) = uPt j := by simp [pampaParabolic_def]

/-- Evaluating `pampaParabolic` at $x_{j+1} = (j + 1)\,\Delta x$ recovers `uPt (j + 1)` for
$\Delta x \neq 0$. -/
theorem pampaParabolic_right {dx : ℝ} (hdx : dx ≠ 0) (uAvg uPt : ℤ → ℝ) (j : ℤ) :
    pampaParabolic dx uAvg uPt j (((j + 1 : ℤ) : ℝ) * dx) = uPt (j + 1) := by
  have hs : ((((j + 1 : ℤ) : ℝ) * dx - j * dx) / dx) = 1 := by push_cast; field_simp; ring
  rw [pampaParabolic_def, hs]; simp

/-- Exact derivative of `pampaParabolic` at an arbitrary coordinate `x` for $\Delta x \neq 0$. -/
theorem hasDerivAt_pampaParabolic {dx : ℝ} (hdx : dx ≠ 0) (uAvg uPt : ℤ → ℝ) (j : ℤ) (x : ℝ) :
    HasDerivAt (pampaParabolic dx uAvg uPt j)
      ((uPt j * (6 * ((x - j * dx) / dx) - 4) + uAvg j * (6 - 12 * ((x - j * dx) / dx)) +
          uPt (j + 1) * (6 * ((x - j * dx) / dx) - 2)) / dx) x := by
  let s : ℝ → ℝ := fun y ↦ (y - j * dx) / dx
  have hs : HasDerivAt s ((1 - 0) / dx) x :=
    ((hasDerivAt_id x).sub (hasDerivAt_const x ((j : ℝ) * dx))).div_const dx
  have hall := ((((hasDerivAt_pampaBasis0 (s x)).comp x hs).const_mul (uPt j)).add
    (((hasDerivAt_pampaBasisHalf (s x)).comp x hs).const_mul (uAvg j))).add
    (((hasDerivAt_pampaBasis1 (s x)).comp x hs).const_mul (uPt (j + 1)))
  have hd : uPt j * ((6 * s x - 4) * ((1 - 0) / dx)) +
      uAvg j * ((6 - 12 * s x) * ((1 - 0) / dx)) +
      uPt (j + 1) * ((6 * s x - 2) * ((1 - 0) / dx)) =
      (uPt j * (6 * s x - 4) + uAvg j * (6 - 12 * s x) + uPt (j + 1) * (6 * s x - 2)) / dx := by
    field_simp; ring
  rw [← hd]
  exact hall.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ by simp [pampaParabolic_def, s])

/-- General spatial derivative formula for `pampaParabolic` at any `x` when $\Delta x \neq 0$. -/
theorem deriv_pampaParabolic {dx : ℝ} (hdx : dx ≠ 0) (uAvg uPt : ℤ → ℝ) (j : ℤ) (x : ℝ) :
    deriv (pampaParabolic dx uAvg uPt j) x =
      (uPt j * (6 * ((x - j * dx) / dx) - 4) + uAvg j * (6 - 12 * ((x - j * dx) / dx)) +
        uPt (j + 1) * (6 * ((x - j * dx) / dx) - 2)) / dx :=
  (hasDerivAt_pampaParabolic hdx uAvg uPt j x).deriv

/-- Spatial derivative of `pampaParabolic` on $I_{j+1/2}$ at its left edge $x_j = j\,\Delta x$. -/
theorem deriv_pampaParabolic_left {dx : ℝ} (hdx : dx ≠ 0) (uAvg uPt : ℤ → ℝ) (j : ℤ) :
    deriv (pampaParabolic dx uAvg uPt j) (j * dx) =
      (2 / dx) * (-2 * uPt j + 3 * uAvg j - uPt (j + 1)) := by
  rw [deriv_pampaParabolic hdx]
  have hs : ((j * dx - j * dx) / dx) = 0 := by simp
  rw [hs]; ring

/-- Spatial derivative of `pampaParabolic` on $I_{j+1/2}$ at $x_{j+1} = (j + 1)\,\Delta x$. -/
theorem deriv_pampaParabolic_right {dx : ℝ} (hdx : dx ≠ 0) (uAvg uPt : ℤ → ℝ) (j : ℤ) :
    deriv (pampaParabolic dx uAvg uPt j) (((j + 1 : ℤ) : ℝ) * dx) =
      (2 / dx) * (uPt j - 3 * uAvg j + 2 * uPt (j + 1)) := by
  rw [deriv_pampaParabolic hdx]
  have hs : ((((j + 1 : ℤ) : ℝ) * dx - j * dx) / dx) = 1 := by push_cast; field_simp; ring
  rw [hs]; ring

/-- Spatial derivative of `pampaParabolic` on $I_{j-1/2}$ at the shared interface $x_j$. -/
theorem deriv_pampaParabolic_pred_right {dx : ℝ} (hdx : dx ≠ 0) (uAvg uPt : ℤ → ℝ) (j : ℤ) :
    deriv (pampaParabolic dx uAvg uPt (j - 1)) (j * dx) =
      (2 / dx) * (uPt (j - 1) - 3 * uAvg (j - 1) + 2 * uPt j) := by
  have hj : (j : ℝ) * dx = (((j - 1 + 1 : ℤ) : ℝ) * dx) := by congr 2; omega
  rw [hj, deriv_pampaParabolic_right hdx]
  have hsub : j - 1 + 1 = j := by omega
  rw [hsub]

/-- Midpoint derivative of `pampaParabolic` at $x_{j+1/2} = (j + 1/2)\,\Delta x$. -/
theorem deriv_pampaParabolic_mid {dx : ℝ} (hdx : dx ≠ 0) (uAvg uPt : ℤ → ℝ) (j : ℤ) :
    deriv (pampaParabolic dx uAvg uPt j) (((j : ℝ) + 1 / 2) * dx) =
      (uPt (j + 1) - uPt j) / dx := by
  rw [deriv_pampaParabolic hdx]
  have hs : ((((j : ℝ) + 1 / 2) * dx - j * dx) / dx) = 1 / 2 := by field_simp; ring
  rw [hs]; ring

/-- Cell average of `pampaParabolic` over $[j\,\Delta x, (j + 1)\,\Delta x]$ equals `uAvg j`. -/
theorem integral_pampaParabolic {dx : ℝ} (hdx : dx ≠ 0) (uAvg uPt : ℤ → ℝ) (j : ℤ) :
    (∫ x in (j * dx)..(((j + 1 : ℤ) : ℝ) * dx), pampaParabolic dx uAvg uPt j x) / dx =
      uAvg j := by
  let c₃ := uPt j - 2 * uAvg j + uPt (j + 1)
  let c₂ := -2 * uPt j + 3 * uAvg j - uPt (j + 1)
  let s : ℝ → ℝ := fun x ↦ (x - j * dx) / dx
  let Q : ℝ → ℝ := fun t ↦ c₃ * t ^ 3 + c₂ * t ^ 2 + uPt j * t + 0
  have hF : ∀ x ∈ Set.uIcc ((j : ℝ) * dx) (((j + 1 : ℤ) : ℝ) * dx),
      HasDerivAt (fun y ↦ dx * Q (s y)) (pampaParabolic dx uAvg uPt j x) x := fun x _ ↦ by
    have hs : HasDerivAt s ((1 - 0) / dx) x :=
      ((hasDerivAt_id x).sub (hasDerivAt_const x ((j : ℝ) * dx))).div_const dx
    have hQ := ((hasDerivAt_cubic c₃ c₂ (uPt j) 0 (s x)).comp x hs).const_mul dx
    have hd : dx * ((3 * c₃ * s x ^ 2 + 2 * c₂ * s x + uPt j) * ((1 - 0) / dx)) =
        pampaParabolic dx uAvg uPt j x := by
      rw [pampaParabolic_def, pampaBasis0_def, pampaBasisHalf_def, pampaBasis1_def]
      simp only [s, c₃, c₂]; field_simp; ring
    rw [← hd]; exact hQ.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hc : Continuous (pampaParabolic dx uAvg uPt j) := by
    unfold pampaParabolic pampaBasis0 pampaBasisHalf pampaBasis1; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hc.intervalIntegrable _ _)]
  have hs0 : s (j * dx) = 0 := by simp [s]
  have hs1 : s (((j + 1 : ℤ) : ℝ) * dx) = 1 := by simp only [s]; push_cast; field_simp; ring
  simp only [Q, hs0, hs1, c₃, c₂]; field_simp; ring

/-- Exact reproduction of any quadratic polynomial $p(x) = c_2 x^2 + c_1 x + c_0$ by
`pampaParabolic`. -/
theorem pampaParabolic_eq_of_quadratic {dx : ℝ} (hdx : dx ≠ 0) (c₂ c₁ c₀ : ℝ)
    {p : ℝ → ℝ} (hp : ∀ x, p x = c₂ * x ^ 2 + c₁ * x + c₀)
    {uAvg uPt : ℤ → ℝ} (huPt : ∀ k : ℤ, uPt k = p (k * dx))
    (huAvg : ∀ k : ℤ, uAvg k = (∫ x in (k * dx)..(((k + 1 : ℤ) : ℝ) * dx), p x) / dx)
    (j : ℤ) (x : ℝ) : pampaParabolic dx uAvg uPt j x = p x := by
  let P : ℝ → ℝ := fun y ↦ (c₂ / 3) * y ^ 3 + (c₁ / 2) * y ^ 2 + c₀ * y + 0
  have hP : ∀ y ∈ Set.uIcc ((j : ℝ) * dx) (((j + 1 : ℤ) : ℝ) * dx), HasDerivAt P (p y) y :=
    fun y _ ↦ by
      have hd : p y = 3 * (c₂ / 3) * y ^ 2 + 2 * (c₁ / 2) * y + c₀ := by rw [hp y]; ring
      rw [hd]; exact hasDerivAt_cubic (c₂ / 3) (c₁ / 2) c₀ 0 y
  have hint : IntervalIntegrable p MeasureTheory.volume
      ((j : ℝ) * dx) (((j + 1 : ℤ) : ℝ) * dx) := by
    rw [funext hp]; exact Continuous.intervalIntegrable (by fun_prop) _ _
  have havg : uAvg j = (P (((j + 1 : ℤ) : ℝ) * dx) - P (j * dx)) / dx := by
    rw [huAvg j, intervalIntegral.integral_eq_sub_of_hasDerivAt hP hint]
  rw [pampaParabolic_def, huPt j, huPt (j + 1), havg, hp (j * dx),
    hp (((j + 1 : ℤ) : ℝ) * dx), hp x, pampaBasis0_def, pampaBasisHalf_def, pampaBasis1_def]
  simp only [P]; push_cast; field_simp; ring

/-! ### First-Order and High-Order Scalar PAMPA Schemes -/

/-- Local Lax–Friedrichs numerical flux
$\mathcal{F}^{\mathrm{LO}}(u_L, u_R) = \frac{f(u_L) + f(u_R)}{2} - \frac{\alpha}{2}(u_R - u_L)$. -/
noncomputable def llfFlux (f : ℝ → ℝ) (α uL uR : ℝ) : ℝ :=
  (f uL + f uR) / 2 - (α / 2) * (uR - uL)

theorem llfFlux_def (f : ℝ → ℝ) (α uL uR : ℝ) :
    llfFlux f α uL uR = (f uL + f uR) / 2 - (α / 2) * (uR - uL) := rfl

/-- Diagonal consistency $\mathcal{F}^{\mathrm{LO}}(u, u) = f(u)$ of `llfFlux`. -/
@[simp, grind =] theorem llfFlux_self (f : ℝ → ℝ) (α u : ℝ) : llfFlux f α u u = f u := by
  rw [llfFlux_def]; ring

/-- Monotonicity of `llfFlux` in its left state under $|f(u_2) - f(u_1)| \le \alpha |u_2 - u_1|$. -/
theorem llfFlux_mono_left {f : ℝ → ℝ} {α u₁ u₂ uR : ℝ} (hu : u₁ ≤ u₂)
    (hsec : |f u₂ - f u₁| ≤ α * |u₂ - u₁|) : llfFlux f α u₁ uR ≤ llfFlux f α u₂ uR := by
  rw [abs_of_nonneg (sub_nonneg.mpr hu)] at hsec
  rw [llfFlux_def, llfFlux_def]; linarith [(abs_le.mp hsec).1]

/-- Antitonicity of `llfFlux` in its right state under
$|f(v_2) - f(v_1)| \le \alpha |v_2 - v_1|$. -/
theorem llfFlux_antitone_right {f : ℝ → ℝ} {α uL v₁ v₂ : ℝ} (hv : v₁ ≤ v₂)
    (hsec : |f v₂ - f v₁| ≤ α * |v₂ - v₁|) : llfFlux f α uL v₂ ≤ llfFlux f α uL v₁ := by
  rw [abs_of_nonneg (sub_nonneg.mpr hv)] at hsec
  rw [llfFlux_def, llfFlux_def]; linarith [(abs_le.mp hsec).2]

/-- Two-endpoint local wave-speed estimate $\max(|f'(a)|, |f'(b)|)$. -/
noncomputable def endpointWaveSpeed (df : ℝ → ℝ) (a b : ℝ) : ℝ := max |df a| |df b|

/-- Exact interval wave-speed estimate $\sup_{u \in \mathrm{uIcc}(a, b)} |f'(u)|$. -/
noncomputable def intervalWaveSpeed (df : ℝ → ℝ) (a b : ℝ) : ℝ :=
  sSup ((fun u ↦ |df u|) '' Set.uIcc a b)

theorem endpointWaveSpeed_def (df : ℝ → ℝ) (a b : ℝ) :
    endpointWaveSpeed df a b = max |df a| |df b| := rfl
theorem intervalWaveSpeed_def (df : ℝ → ℝ) (a b : ℝ) :
    intervalWaveSpeed df a b = sSup ((fun u ↦ |df u|) '' Set.uIcc a b) := rfl
@[simp, grind =] theorem endpointWaveSpeed_self (df : ℝ → ℝ) (a : ℝ) :
    endpointWaveSpeed df a a = |df a| := max_self |df a|
theorem endpointWaveSpeed_nonneg (df : ℝ → ℝ) (a b : ℝ) : 0 ≤ endpointWaveSpeed df a b :=
  le_trans (abs_nonneg (df a)) (le_max_left _ _)
theorem endpointWaveSpeed_symm (df : ℝ → ℝ) (a b : ℝ) :
    endpointWaveSpeed df a b = endpointWaveSpeed df b a := max_comm |df a| |df b|

theorem intervalWaveSpeed_nonneg (df : ℝ → ℝ) (a b : ℝ) : 0 ≤ intervalWaveSpeed df a b := by
  rw [intervalWaveSpeed_def]
  by_cases hbdd : BddAbove ((fun u ↦ |df u|) '' Set.uIcc a b)
  · exact le_trans (abs_nonneg (df a)) (le_csSup hbdd ⟨a, Set.left_mem_uIcc, rfl⟩)
  · rw [Real.sSup_def]; split_ifs with h
    · exact False.elim (hbdd h.2)
    · exact le_rfl

theorem intervalWaveSpeed_symm (df : ℝ → ℝ) (a b : ℝ) :
    intervalWaveSpeed df a b = intervalWaveSpeed df b a := by
  rw [intervalWaveSpeed_def, intervalWaveSpeed_def, Set.uIcc_comm]

/-- When $|f'|$ is bounded above on $\mathrm{uIcc}(a, b)$, `endpointWaveSpeed` is bounded by
`intervalWaveSpeed`. -/
theorem endpointWaveSpeed_le_intervalWaveSpeed {df : ℝ → ℝ} {a b : ℝ}
    (hbdd : BddAbove ((fun u ↦ |df u|) '' Set.uIcc a b)) :
    endpointWaveSpeed df a b ≤ intervalWaveSpeed df a b :=
  max_le (le_csSup hbdd ⟨a, Set.left_mem_uIcc, rfl⟩) (le_csSup hbdd ⟨b, Set.right_mem_uIcc, rfl⟩)

/-- Mean Value Theorem secant bound $|f(b) - f(a)| \le \mathrm{intervalWaveSpeed}(f', a, b)|b-a|$.
-/
theorem abs_sub_le_intervalWaveSpeed_mul {f df : ℝ → ℝ} {a b : ℝ}
    (hdf : ∀ u ∈ Set.uIcc a b, HasDerivAt f (df u) u)
    (hbdd : BddAbove ((fun u ↦ |df u|) '' Set.uIcc a b)) :
    |f b - f a| ≤ intervalWaveSpeed df a b * |b - a| := by
  have hd_within : ∀ u ∈ Set.uIcc a b, HasDerivWithinAt f (df u) (Set.uIcc a b) u :=
    fun u hu ↦ (hdf u hu).hasDerivWithinAt
  have hbound : ∀ u ∈ Set.uIcc a b, ‖df u‖ ≤ intervalWaveSpeed df a b := fun u hu ↦ by
    rw [Real.norm_eq_abs, intervalWaveSpeed_def]; exact le_csSup hbdd ⟨u, hu, rfl⟩
  simpa [Real.norm_eq_abs] using
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd_within hbound (convex_uIcc a b)
      Set.left_mem_uIcc Set.right_mem_uIcc

/-- Continuous-derivative corollary of `abs_sub_le_intervalWaveSpeed_mul`. -/
theorem abs_sub_le_intervalWaveSpeed_mul_of_continuousOn {f df : ℝ → ℝ} {a b : ℝ}
    (hdf : ∀ u ∈ Set.uIcc a b, HasDerivAt f (df u) u) (hcont : ContinuousOn df (Set.uIcc a b)) :
    |f b - f a| ≤ intervalWaveSpeed df a b * |b - a| :=
  abs_sub_le_intervalWaveSpeed_mul hdf (isCompact_uIcc.image_of_continuousOn hcont.abs).bddAbove

private theorem bddAbove_of_monotoneOn {df : ℝ → ℝ} {a b : ℝ}
    (hmono : MonotoneOn df (Set.uIcc a b)) :
    ∀ u ∈ Set.uIcc a b, |df u| ≤ endpointWaveSpeed df a b := fun u hu ↦ by
  have hmm : max |df (min a b)| |df (max a b)| = endpointWaveSpeed df a b := by
    rw [endpointWaveSpeed_def]
    rcases le_total a b with h | h
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h, max_comm]
  rw [Set.uIcc] at hu hmono
  have h1 := hmono (Set.left_mem_Icc.mpr min_le_max) hu hu.1
  have h2 := hmono hu (Set.right_mem_Icc.mpr min_le_max) hu.2
  rw [← hmm, abs_le]
  exact ⟨le_trans (neg_le_neg (le_max_left _ _)) (le_trans (neg_abs_le _) h1),
    le_trans h2 (le_trans (le_abs_self _) (le_max_right _ _))⟩

/-- For convex fluxes ($f'$ monotone on $\mathrm{uIcc}(a, b)$), `intervalWaveSpeed` equals
`endpointWaveSpeed`. -/
theorem intervalWaveSpeed_eq_endpointWaveSpeed_of_monotoneOn {df : ℝ → ℝ} {a b : ℝ}
    (hmono : MonotoneOn df (Set.uIcc a b)) :
    intervalWaveSpeed df a b = endpointWaveSpeed df a b := by
  have hub := bddAbove_of_monotoneOn hmono
  refine le_antisymm ?_ (endpointWaveSpeed_le_intervalWaveSpeed
    ⟨endpointWaveSpeed df a b, by rintro _ ⟨u, hu, rfl⟩; exact hub u hu⟩)
  rw [intervalWaveSpeed_def]
  refine csSup_le ⟨|df a|, ⟨a, Set.left_mem_uIcc, rfl⟩⟩ ?_
  rintro _ ⟨u, hu, rfl⟩; exact hub u hu

/-- For concave fluxes ($f'$ antitone on $\mathrm{uIcc}(a, b)$), `intervalWaveSpeed` equals
`endpointWaveSpeed`. -/
theorem intervalWaveSpeed_eq_endpointWaveSpeed_of_antitoneOn {df : ℝ → ℝ} {a b : ℝ}
    (hanti : AntitoneOn df (Set.uIcc a b)) :
    intervalWaveSpeed df a b = endpointWaveSpeed df a b := by
  simpa [intervalWaveSpeed_def, endpointWaveSpeed_def, abs_neg] using
    intervalWaveSpeed_eq_endpointWaveSpeed_of_monotoneOn hanti.neg

/-- Convex/concave secant inequality $|f(b) - f(a)| \le \mathrm{endpointWaveSpeed}(f', a, b)|b-a|$.
-/
theorem abs_sub_le_endpointWaveSpeed_mul {f df : ℝ → ℝ} {a b : ℝ}
    (hdf : ∀ u ∈ Set.uIcc a b, HasDerivAt f (df u) u)
    (hm : MonotoneOn df (Set.uIcc a b) ∨ AntitoneOn df (Set.uIcc a b)) :
    |f b - f a| ≤ endpointWaveSpeed df a b * |b - a| := by
  rcases hm with hmono | hanti
  · rw [← intervalWaveSpeed_eq_endpointWaveSpeed_of_monotoneOn hmono]
    exact abs_sub_le_intervalWaveSpeed_mul hdf
      ⟨endpointWaveSpeed df a b, by rintro _ ⟨u, hu, rfl⟩; exact bddAbove_of_monotoneOn hmono u hu⟩
  · rw [← intervalWaveSpeed_eq_endpointWaveSpeed_of_antitoneOn hanti]
    refine abs_sub_le_intervalWaveSpeed_mul hdf ⟨endpointWaveSpeed df a b, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    simpa [endpointWaveSpeed_def, abs_neg] using bddAbove_of_monotoneOn hanti.neg u hu

/-- First-order rightward interface residual $\overrightarrow{\Phi}_{j-1/2}^{\mathrm{LO}}$. -/
noncomputable def loResRight (f : ℝ → ℝ) (β uAvgLeft uPtMid : ℝ) : ℝ :=
  (f uPtMid - f uAvgLeft) / 2 - (β / 2) * (uAvgLeft - uPtMid)

/-- First-order leftward interface residual $\overleftarrow{\Phi}_{j+1/2}^{\mathrm{LO}}$. -/
noncomputable def loResLeft (f : ℝ → ℝ) (β uPtMid uAvgRight : ℝ) : ℝ :=
  (f uAvgRight - f uPtMid) / 2 - (β / 2) * (uAvgRight - uPtMid)

theorem loResRight_def (f : ℝ → ℝ) (β uAvgLeft uPtMid : ℝ) :
    loResRight f β uAvgLeft uPtMid =
      (f uPtMid - f uAvgLeft) / 2 - (β / 2) * (uAvgLeft - uPtMid) := rfl
theorem loResLeft_def (f : ℝ → ℝ) (β uPtMid uAvgRight : ℝ) :
    loResLeft f β uPtMid uAvgRight =
      (f uAvgRight - f uPtMid) / 2 - (β / 2) * (uAvgRight - uPtMid) := rfl
@[simp, grind =] theorem loResRight_self (f : ℝ → ℝ) (β u : ℝ) : loResRight f β u u = 0 := by
  rw [loResRight_def]; ring
@[simp, grind =] theorem loResLeft_self (f : ℝ → ℝ) (β u : ℝ) : loResLeft f β u u = 0 := by
  rw [loResLeft_def]; ring

/-- First-order forward Euler cell-average update on cell $I_{j+1/2}$ using `llfFlux`. -/
noncomputable def loAvgStep (f : ℝ → ℝ) (lam : ℝ) (α uAvg : ℤ → ℝ) (j : ℤ) : ℝ :=
  uAvg j - lam * (llfFlux f (α (j + 1)) (uAvg j) (uAvg (j + 1)) -
    llfFlux f (α j) (uAvg (j - 1)) (uAvg j))

/-- First-order forward Euler interface point-value update at node $x_j$. -/
noncomputable def loPtStep (f : ℝ → ℝ) (lam : ℝ) (βL βR uAvg uPt : ℤ → ℝ) (j : ℤ) : ℝ :=
  uPt j - 2 * lam * (loResRight f (βL j) (uAvg (j - 1)) (uPt j) +
    loResLeft f (βR j) (uPt j) (uAvg j))

theorem loAvgStep_def (f : ℝ → ℝ) (lam : ℝ) (α uAvg : ℤ → ℝ) (j : ℤ) :
    loAvgStep f lam α uAvg j = uAvg j - lam * (llfFlux f (α (j + 1)) (uAvg j) (uAvg (j + 1)) -
      llfFlux f (α j) (uAvg (j - 1)) (uAvg j)) := rfl
theorem loPtStep_def (f : ℝ → ℝ) (lam : ℝ) (βL βR uAvg uPt : ℤ → ℝ) (j : ℤ) :
    loPtStep f lam βL βR uAvg uPt j = uPt j -
      2 * lam * (loResRight f (βL j) (uAvg (j - 1)) (uPt j) +
        loResLeft f (βR j) (uPt j) (uAvg j)) := rfl

private theorem sum_Icc_flux_diff (uAvg F : ℤ → ℝ) (lam : ℝ) {a b : ℤ} (hab : a ≤ b) :
    ∑ j ∈ Finset.Icc a b, (uAvg j - lam * (F (j + 1) - F j)) =
      (∑ j ∈ Finset.Icc a b, uAvg j) - lam * (F (b + 1) - F a) := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, b = a + n := ⟨(b - a).toNat, by omega⟩
  clear hab
  induction n with
  | zero => simp
  | succ n ih =>
    have hIcc : Finset.Icc a (a + (n + 1 : ℕ)) =
        insert (a + (n + 1 : ℕ)) (Finset.Icc a (a + n)) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : a + (n + 1 : ℕ) ∉ Finset.Icc a (a + n) := by
      simp only [Finset.mem_Icc, not_and, not_le]; omega
    rw [hIcc, Finset.sum_insert hnotmem, Finset.sum_insert hnotmem, ih]
    have hidx : a + ↑(n + 1) = a + ↑n + 1 := by push_cast; ring
    rw [hidx]; ring

/-- Discrete telescoping conservation of `loAvgStep` over `Finset.Icc a b` for $a \le b$. -/
theorem sum_Icc_loAvgStep (f : ℝ → ℝ) (lam : ℝ) (α uAvg : ℤ → ℝ) {a b : ℤ} (hab : a ≤ b) :
    ∑ j ∈ Finset.Icc a b, loAvgStep f lam α uAvg j = (∑ j ∈ Finset.Icc a b, uAvg j) -
      lam * (llfFlux f (α (b + 1)) (uAvg b) (uAvg (b + 1)) -
        llfFlux f (α a) (uAvg (a - 1)) (uAvg a)) := by
  have h := sum_Icc_flux_diff uAvg (fun k ↦ llfFlux f (α k) (uAvg (k - 1)) (uAvg k)) lam hab
  simp only [add_sub_cancel_right] at h
  exact Eq.trans (Finset.sum_congr rfl fun j _ ↦ by simp [loAvgStep_def]) h

private theorem upwind_half_mem_Icc {f : ℝ → ℝ} {uMin uMax lam α u v : ℝ}
    (hu : u ∈ Set.Icc uMin uMax) (hv : v ∈ Set.Icc uMin uMax)
    (hsec : |f u - f v| ≤ α * |u - v|) (hlam : 0 ≤ lam) (hcfl : lam * α ≤ 1 / 2) :
    u - lam * (f u - f v + α * (u - v)) ∈ Set.Icc uMin uMax := by
  rcases le_total v u with hle | hge
  · rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hsec
    obtain ⟨hl, hr⟩ := abs_le.mp hsec
    have h1 := mul_nonneg hlam (by linarith : 0 ≤ f u - f v + α * (u - v))
    have h2 := mul_le_mul_of_nonneg_left (by linarith : f u - f v + α * (u - v) ≤ 2 * α * (u - v))
      hlam
    exact ⟨by nlinarith [hv.1, sub_nonneg.mpr hle], by linarith [hu.2]⟩
  · rw [abs_of_nonpos (sub_nonpos.mpr hge)] at hsec
    obtain ⟨hl, hr⟩ := abs_le.mp hsec
    have h1 := mul_nonpos_of_nonneg_of_nonpos hlam (by linarith : f u - f v + α * (u - v) ≤ 0)
    have h2 := mul_le_mul_of_nonneg_left
      (by linarith : -2 * α * (v - u) ≤ f u - f v + α * (u - v)) hlam
    exact ⟨by linarith [hu.1], by nlinarith [hv.2, sub_nonneg.mpr hge]⟩

/-- Bound-preservation property of `loAvgStep` on `[uMin, uMax]` under interface secant bounds and
$\lambda \alpha_j \le 1/2$, $\lambda \alpha_{j+1} \le 1/2$. -/
theorem loAvgStep_mem_Icc {f : ℝ → ℝ} {uMin uMax lam : ℝ} {α uAvg : ℤ → ℝ} {j : ℤ}
    (huL : uAvg (j - 1) ∈ Set.Icc uMin uMax) (huM : uAvg j ∈ Set.Icc uMin uMax)
    (huR : uAvg (j + 1) ∈ Set.Icc uMin uMax)
    (hsecL : |f (uAvg j) - f (uAvg (j - 1))| ≤ α j * |uAvg j - uAvg (j - 1)|)
    (hsecR : |f (uAvg (j + 1)) - f (uAvg j)| ≤ α (j + 1) * |uAvg (j + 1) - uAvg j|)
    (hlam : 0 ≤ lam) (hcflL : lam * α j ≤ 1 / 2) (hcflR : lam * α (j + 1) ≤ 1 / 2) :
    loAvgStep f lam α uAvg j ∈ Set.Icc uMin uMax := by
  have haL := upwind_half_mem_Icc huM huL hsecL hlam hcflL
  have hsecR' : |(-f (uAvg j)) - (-f (uAvg (j + 1)))| ≤ α (j + 1) * |uAvg j - uAvg (j + 1)| := by
    have heq : -f (uAvg j) - -f (uAvg (j + 1)) = f (uAvg (j + 1)) - f (uAvg j) := by ring
    rw [heq, abs_sub_comm (uAvg j)]; exact hsecR
  have haR := upwind_half_mem_Icc (f := fun x ↦ -f x) huM huR hsecR' hlam hcflR
  have hsplit : loAvgStep f lam α uAvg j =
      ((uAvg j - lam * (f (uAvg j) - f (uAvg (j - 1)) + α j * (uAvg j - uAvg (j - 1)))) +
        (uAvg j - lam * (-f (uAvg j) - -f (uAvg (j + 1)) +
          α (j + 1) * (uAvg j - uAvg (j + 1))))) / 2 := by
    simp only [loAvgStep_def, llfFlux_def]; ring
  rw [hsplit]; exact ⟨by linarith [haL.1, haR.1], by linarith [haL.2, haR.2]⟩

private theorem mul_nonneg_of_le_mul_nonneg {β a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : 0 ≤ β * b) : 0 ≤ β * a := by
  rcases eq_or_lt_of_le (le_trans ha hab) with h0 | hpos
  · have ha0 : a = 0 := le_antisymm (h0 ▸ hab) ha
    simp [ha0]
  · exact mul_nonneg (nonneg_of_mul_nonneg_left hb hpos) ha

private theorem loPtStep_ge_uMin {f : ℝ → ℝ} {uMin uMax lam βL βR uL u0 uR : ℝ}
    (huL : uL ∈ Set.Icc uMin uMax) (hu0 : u0 ∈ Set.Icc uMin uMax) (huR : uR ∈ Set.Icc uMin uMax)
    (hLipL : ∀ x ∈ Set.uIcc uL u0, ∀ y ∈ Set.uIcc uL u0, |f y - f x| ≤ βL * |y - x|)
    (hLipR : ∀ x ∈ Set.uIcc u0 uR, ∀ y ∈ Set.uIcc u0 uR, |f y - f x| ≤ βR * |y - x|)
    (hlam : 0 ≤ lam) (hcflL : lam * βL ≤ 1 / 2) (hcflR : lam * βR ≤ 1 / 2) :
    uMin ≤ u0 - lam * ((f uR - f uL) - βL * (uL - u0) - βR * (uR - u0)) := by
  have hsecL := le_trans (le_abs_self _) (hLipL uL Set.left_mem_uIcc u0 Set.right_mem_uIcc)
  have hsecR := le_trans (le_abs_self _) (hLipR u0 Set.left_mem_uIcc uR Set.right_mem_uIcc)
  rcases le_total uL u0 with hL0 | h0L <;> rcases le_total u0 uR with h0R | hR0
  · rw [abs_of_nonneg (sub_nonneg.mpr hL0)] at hsecL
    rw [abs_of_nonneg (sub_nonneg.mpr h0R)] at hsecR
    have := mul_le_mul_of_nonneg_left
      (by linarith : (f uR - f uL) - βL * (uL - u0) - βR * (uR - u0) ≤ 2 * βL * (u0 - uL)) hlam
    nlinarith [huL.1]
  · rcases le_total uL uR with hLR | hRL
    · have hRL_sec := le_trans (le_abs_self _)
        (hLipL uL Set.left_mem_uIcc uR (by rw [Set.uIcc_of_le hL0]; exact ⟨hLR, hR0⟩))
      rw [abs_of_nonneg (sub_nonneg.mpr hLR)] at hRL_sec
      have := mul_le_mul_of_nonneg_left
        (by linarith : (f uR - f uL) - βL * (uL - u0) - βR * (uR - u0) ≤
          2 * βL * (uR - uL) + (βL + βR) * (u0 - uR)) hlam
      nlinarith [huL.1]
    · have hRL_sec := le_trans (le_abs_self _)
        (hLipR uL (by rw [Set.uIcc_comm, Set.uIcc_of_le hR0]; exact ⟨hRL, hL0⟩)
          uR Set.right_mem_uIcc)
      rw [abs_of_nonpos (sub_nonpos.mpr hRL)] at hRL_sec
      have := mul_le_mul_of_nonneg_left
        (by linarith : (f uR - f uL) - βL * (uL - u0) - βR * (uR - u0) ≤
          2 * βR * (uL - uR) + (βL + βR) * (u0 - uL)) hlam
      nlinarith [huR.1]
  · rcases le_total uL uR with hLR | hRL
    · have hβR0 : 0 ≤ βR * (uL - u0) := mul_nonneg_of_le_mul_nonneg (b := uR - u0)
        (sub_nonneg.mpr h0L) (by linarith) (by
          have h0 := le_trans (abs_nonneg _) (hLipR u0 Set.left_mem_uIcc uR Set.right_mem_uIcc)
          rwa [abs_of_nonneg (sub_nonneg.mpr h0R)] at h0)
      have hβL0 : 0 ≤ βL * (uL - u0) := by
        have h0 := le_trans (abs_nonneg _) (hLipL uL Set.left_mem_uIcc u0 Set.right_mem_uIcc)
        rw [abs_of_nonpos (sub_nonpos.mpr h0L)] at h0; linarith
      have hRL_sec := le_trans (le_abs_self _)
        (hLipR uL (by rw [Set.uIcc_of_le h0R]; exact ⟨h0L, hLR⟩) uR Set.right_mem_uIcc)
      rw [abs_of_nonneg (sub_nonneg.mpr hLR)] at hRL_sec
      have hd : (f uR - f uL) - βL * (uL - u0) - βR * (uR - u0) ≤ 0 := by linarith
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hlam hd, hu0.1]
    · have hβL0 : 0 ≤ βL * (uR - u0) := mul_nonneg_of_le_mul_nonneg (b := uL - u0)
        (sub_nonneg.mpr h0R) (by linarith) (by
          have h0 := le_trans (abs_nonneg _) (hLipL uL Set.left_mem_uIcc u0 Set.right_mem_uIcc)
          rw [abs_of_nonpos (sub_nonpos.mpr h0L)] at h0; linarith)
      have hβR0 : 0 ≤ βR * (uR - u0) := by
        have h0 := le_trans (abs_nonneg _) (hLipR u0 Set.left_mem_uIcc uR Set.right_mem_uIcc)
        rwa [abs_of_nonneg (sub_nonneg.mpr h0R)] at h0
      have hRL_sec := le_trans (le_abs_self _) (hLipL uL Set.left_mem_uIcc uR
        (by rw [Set.uIcc_comm, Set.uIcc_of_le h0L]; exact ⟨h0R, hRL⟩))
      rw [abs_of_nonpos (sub_nonpos.mpr hRL)] at hRL_sec
      have hd : (f uR - f uL) - βL * (uL - u0) - βR * (uR - u0) ≤ 0 := by linarith
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hlam hd, hu0.1]
  · rw [abs_of_nonpos (sub_nonpos.mpr h0L)] at hsecL
    rw [abs_of_nonpos (sub_nonpos.mpr hR0)] at hsecR
    have := mul_le_mul_of_nonneg_left
      (by linarith : (f uR - f uL) - βL * (uL - u0) - βR * (uR - u0) ≤ 2 * βR * (u0 - uR)) hlam
    nlinarith [huR.1]

/-- Bound-preservation property of `loPtStep` on `[uMin, uMax]` under interval Lipschitz bounds and
$\lambda \beta_L \le 1/2$, $\lambda \beta_R \le 1/2$. -/
theorem loPtStep_mem_Icc {f : ℝ → ℝ} {uMin uMax lam : ℝ} {βL βR uAvg uPt : ℤ → ℝ} {j : ℤ}
    (huL : uAvg (j - 1) ∈ Set.Icc uMin uMax) (huP : uPt j ∈ Set.Icc uMin uMax)
    (huR : uAvg j ∈ Set.Icc uMin uMax)
    (hLipL : ∀ x ∈ Set.uIcc (uAvg (j - 1)) (uPt j), ∀ y ∈ Set.uIcc (uAvg (j - 1)) (uPt j),
      |f y - f x| ≤ βL j * |y - x|)
    (hLipR : ∀ x ∈ Set.uIcc (uPt j) (uAvg j), ∀ y ∈ Set.uIcc (uPt j) (uAvg j),
      |f y - f x| ≤ βR j * |y - x|)
    (hlam : 0 ≤ lam) (hcflL : lam * βL j ≤ 1 / 2) (hcflR : lam * βR j ≤ 1 / 2) :
    loPtStep f lam βL βR uAvg uPt j ∈ Set.Icc uMin uMax := by
  have hform : loPtStep f lam βL βR uAvg uPt j = uPt j -
      lam * ((f (uAvg j) - f (uAvg (j - 1))) -
        βL j * (uAvg (j - 1) - uPt j) - βR j * (uAvg j - uPt j)) := by
    simp only [loPtStep_def, loResRight_def, loResLeft_def]; ring
  rw [hform]
  refine ⟨loPtStep_ge_uMin huL huP huR hLipL hLipR hlam hcflL hcflR, ?_⟩
  let g : ℝ → ℝ := fun z ↦ -f (-z)
  have hmemNeg : ∀ {z : ℝ}, z ∈ Set.Icc uMin uMax → -z ∈ Set.Icc (-uMax) (-uMin) :=
    fun hz ↦ ⟨neg_le_neg hz.2, neg_le_neg hz.1⟩
  have huIccNeg : ∀ {a b z : ℝ}, z ∈ Set.uIcc (-a) (-b) → -z ∈ Set.uIcc a b := fun {a b z} hz ↦ by
    rcases le_total a b with hab | hba
    · rw [Set.uIcc_comm, Set.uIcc_of_le (neg_le_neg hab)] at hz
      rw [Set.uIcc_of_le hab]; exact ⟨by linarith [hz.2], by linarith [hz.1]⟩
    · rw [Set.uIcc_of_le (neg_le_neg hba)] at hz
      rw [Set.uIcc_comm, Set.uIcc_of_le hba]; exact ⟨by linarith [hz.2], by linarith [hz.1]⟩
  have hgL : ∀ x ∈ Set.uIcc (-uAvg (j - 1)) (-uPt j), ∀ y ∈ Set.uIcc (-uAvg (j - 1)) (-uPt j),
      |g y - g x| ≤ βL j * |y - x| := fun x hx y hy ↦ by
    simpa [g, sub_eq_add_neg, add_comm, abs_sub_comm] using
      hLipL (-y) (huIccNeg hy) (-x) (huIccNeg hx)
  have hgR : ∀ x ∈ Set.uIcc (-uPt j) (-uAvg j), ∀ y ∈ Set.uIcc (-uPt j) (-uAvg j),
      |g y - g x| ≤ βR j * |y - x| := fun x hx y hy ↦ by
    simpa [g, sub_eq_add_neg, add_comm, abs_sub_comm] using
      hLipR (-y) (huIccNeg hy) (-x) (huIccNeg hx)
  have hneg := loPtStep_ge_uMin (hmemNeg huL) (hmemNeg huP) (hmemNeg huR) hgL hgR hlam hcflL hcflR
  simp only [g, neg_neg] at hneg; linarith

/-- Positive part $a^+ = \max(a, 0)$ of a real wave speed. -/
noncomputable def posPart (a : ℝ) : ℝ := max a 0

/-- Negative part $a^- = \min(a, 0)$ of a real wave speed. -/
noncomputable def negPart (a : ℝ) : ℝ := min a 0

theorem posPart_def (a : ℝ) : posPart a = max a 0 := rfl
theorem negPart_def (a : ℝ) : negPart a = min a 0 := rfl
@[simp] theorem posPart_nonneg (a : ℝ) : 0 ≤ posPart a := le_max_right a 0
@[simp] theorem negPart_nonpos (a : ℝ) : negPart a ≤ 0 := min_le_right a 0
@[simp, grind =] theorem posPart_add_negPart (a : ℝ) : posPart a + negPart a = a := by
  rw [posPart_def, negPart_def]
  rcases le_total a 0 with h | h
  · rw [max_eq_right h, min_eq_left h]; ring
  · rw [max_eq_left h, min_eq_right h]; ring

/-- Third-order PAMPA rightward residual
$\overrightarrow{\Phi}_{j-1/2}^{\mathrm{HO}} = a_j^+(u_{j-1} - 3\bar{u}_{j-1/2} + 2u_j)$. -/
noncomputable def hoResRight (df : ℝ → ℝ) (uAvg uPt : ℤ → ℝ) (j : ℤ) : ℝ :=
  posPart (df (uPt j)) * (uPt (j - 1) - 3 * uAvg (j - 1) + 2 * uPt j)

/-- Third-order PAMPA leftward residual
$\overleftarrow{\Phi}_{j+1/2}^{\mathrm{HO}} = a_j^-(-2u_j + 3\bar{u}_{j+1/2} - u_{j+1})$. -/
noncomputable def hoResLeft (df : ℝ → ℝ) (uAvg uPt : ℤ → ℝ) (j : ℤ) : ℝ :=
  negPart (df (uPt j)) * (-2 * uPt j + 3 * uAvg j - uPt (j + 1))

theorem hoResRight_def (df : ℝ → ℝ) (uAvg uPt : ℤ → ℝ) (j : ℤ) :
    hoResRight df uAvg uPt j =
      posPart (df (uPt j)) * (uPt (j - 1) - 3 * uAvg (j - 1) + 2 * uPt j) := rfl
theorem hoResLeft_def (df : ℝ → ℝ) (uAvg uPt : ℤ → ℝ) (j : ℤ) :
    hoResLeft df uAvg uPt j =
      negPart (df (uPt j)) * (-2 * uPt j + 3 * uAvg j - uPt (j + 1)) := rfl

/-- Equivalence between `hoResRight` and the upwinded derivative of `pampaParabolic` on $I_{j-1/2}$
at $x_j$ when $\Delta x \neq 0$. -/
theorem hoResRight_eq_deriv_pampaParabolic {dx : ℝ} (hdx : dx ≠ 0) (df : ℝ → ℝ)
    (uAvg uPt : ℤ → ℝ) (j : ℤ) :
    (dx / 2) * posPart (df (uPt j)) * deriv (pampaParabolic dx uAvg uPt (j - 1)) (j * dx) =
      hoResRight df uAvg uPt j := by
  rw [deriv_pampaParabolic_pred_right hdx, hoResRight_def]; field_simp

/-- Equivalence between `hoResLeft` and the upwinded derivative of `pampaParabolic` on $I_{j+1/2}$
at $x_j$ when $\Delta x \neq 0$. -/
theorem hoResLeft_eq_deriv_pampaParabolic {dx : ℝ} (hdx : dx ≠ 0) (df : ℝ → ℝ)
    (uAvg uPt : ℤ → ℝ) (j : ℤ) :
    (dx / 2) * negPart (df (uPt j)) * deriv (pampaParabolic dx uAvg uPt j) (j * dx) =
      hoResLeft df uAvg uPt j := by
  rw [deriv_pampaParabolic_left hdx, hoResLeft_def]; field_simp

/-- Third-order forward Euler cell-average update. -/
noncomputable def hoAvgStep (f : ℝ → ℝ) (lam : ℝ) (uAvg uPt : ℤ → ℝ) (j : ℤ) : ℝ :=
  uAvg j - lam * (f (uPt (j + 1)) - f (uPt j))

/-- Third-order forward Euler interface point-value update. -/
noncomputable def hoPtStep (df : ℝ → ℝ) (lam : ℝ) (uAvg uPt : ℤ → ℝ) (j : ℤ) : ℝ :=
  uPt j - 2 * lam * (hoResRight df uAvg uPt j + hoResLeft df uAvg uPt j)

theorem hoAvgStep_def (f : ℝ → ℝ) (lam : ℝ) (uAvg uPt : ℤ → ℝ) (j : ℤ) :
    hoAvgStep f lam uAvg uPt j = uAvg j - lam * (f (uPt (j + 1)) - f (uPt j)) := rfl
theorem hoPtStep_def (df : ℝ → ℝ) (lam : ℝ) (uAvg uPt : ℤ → ℝ) (j : ℤ) :
    hoPtStep df lam uAvg uPt j =
      uPt j - 2 * lam * (hoResRight df uAvg uPt j + hoResLeft df uAvg uPt j) := rfl

/-- Discrete telescoping conservation of `hoAvgStep` over `Finset.Icc a b` for $a \le b$. -/
theorem sum_Icc_hoAvgStep (f : ℝ → ℝ) (lam : ℝ) (uAvg uPt : ℤ → ℝ) {a b : ℤ} (hab : a ≤ b) :
    ∑ j ∈ Finset.Icc a b, hoAvgStep f lam uAvg uPt j =
      (∑ j ∈ Finset.Icc a b, uAvg j) - lam * (f (uPt (b + 1)) - f (uPt a)) :=
  sum_Icc_flux_diff uAvg (fun k ↦ f (uPt k)) lam hab

/-! ### Blended Fluxes and Cell-Average Bound Preservation -/

/-- High-order minus low-order interface flux difference $\Delta\mathcal{F}_j$. -/
noncomputable def fluxDiff (f : ℝ → ℝ) (α uAvg uPt : ℤ → ℝ) (j : ℤ) : ℝ :=
  f (uPt j) - llfFlux f (α j) (uAvg (j - 1)) (uAvg j)

/-- Convexly blended interface numerical flux
$\mathcal{F}_j = \mathcal{F}_j^{\mathrm{LO}} + \eta_j \Delta\mathcal{F}_j$. -/
noncomputable def blendedFlux (f : ℝ → ℝ) (α η uAvg uPt : ℤ → ℝ) (j : ℤ) : ℝ :=
  llfFlux f (α j) (uAvg (j - 1)) (uAvg j) + η j * fluxDiff f α uAvg uPt j

/-- Forward Euler cell-average update driven by `blendedFlux`. -/
noncomputable def blendedAvgStep (f : ℝ → ℝ) (lam : ℝ) (α η uAvg uPt : ℤ → ℝ) (j : ℤ) : ℝ :=
  uAvg j - lam * (blendedFlux f α η uAvg uPt (j + 1) - blendedFlux f α η uAvg uPt j)

theorem fluxDiff_def (f : ℝ → ℝ) (α uAvg uPt : ℤ → ℝ) (j : ℤ) :
    fluxDiff f α uAvg uPt j = f (uPt j) - llfFlux f (α j) (uAvg (j - 1)) (uAvg j) := rfl
theorem blendedFlux_def (f : ℝ → ℝ) (α η uAvg uPt : ℤ → ℝ) (j : ℤ) :
    blendedFlux f α η uAvg uPt j =
      llfFlux f (α j) (uAvg (j - 1)) (uAvg j) + η j * fluxDiff f α uAvg uPt j := rfl
theorem blendedAvgStep_def (f : ℝ → ℝ) (lam : ℝ) (α η uAvg uPt : ℤ → ℝ) (j : ℤ) :
    blendedAvgStep f lam α η uAvg uPt j =
      uAvg j - lam * (blendedFlux f α η uAvg uPt (j + 1) - blendedFlux f α η uAvg uPt j) := rfl
@[simp, grind =] theorem blendedFlux_zero_eta (f : ℝ → ℝ) (α uAvg uPt : ℤ → ℝ) (j : ℤ) :
    blendedFlux f α (fun _ ↦ 0) uAvg uPt j = llfFlux f (α j) (uAvg (j - 1)) (uAvg j) := by
  simp [blendedFlux_def]
@[simp, grind =] theorem blendedFlux_one_eta (f : ℝ → ℝ) (α uAvg uPt : ℤ → ℝ) (j : ℤ) :
    blendedFlux f α (fun _ ↦ 1) uAvg uPt j = f (uPt j) := by simp [blendedFlux_def, fluxDiff_def]
theorem blendedFlux_of_eta_zero (f : ℝ → ℝ) {α η uAvg uPt : ℤ → ℝ} {j : ℤ} (hη : η j = 0) :
    blendedFlux f α η uAvg uPt j = llfFlux f (α j) (uAvg (j - 1)) (uAvg j) := by
  simp [blendedFlux_def, hη]
theorem blendedFlux_of_eta_one (f : ℝ → ℝ) {α η uAvg uPt : ℤ → ℝ} {j : ℤ} (hη : η j = 1) :
    blendedFlux f α η uAvg uPt j = f (uPt j) := by simp [blendedFlux_def, fluxDiff_def, hη]
@[simp, grind =] theorem blendedAvgStep_zero_eta (f : ℝ → ℝ) (lam : ℝ) (α uAvg uPt : ℤ → ℝ)
    (j : ℤ) : blendedAvgStep f lam α (fun _ ↦ 0) uAvg uPt j = loAvgStep f lam α uAvg j := by
  simp [blendedAvgStep_def, loAvgStep_def]
@[simp, grind =] theorem blendedAvgStep_one_eta (f : ℝ → ℝ) (lam : ℝ) (α uAvg uPt : ℤ → ℝ)
    (j : ℤ) : blendedAvgStep f lam α (fun _ ↦ 1) uAvg uPt j = hoAvgStep f lam uAvg uPt j := by
  simp [blendedAvgStep_def, hoAvgStep_def]

/-- Exact discrete conservation of `blendedAvgStep` over `Finset.Icc a b` for $a \le b$. -/
theorem sum_Icc_blendedAvgStep (f : ℝ → ℝ) (lam : ℝ) (α η uAvg uPt : ℤ → ℝ) {a b : ℤ}
    (hab : a ≤ b) : ∑ j ∈ Finset.Icc a b, blendedAvgStep f lam α η uAvg uPt j =
      (∑ j ∈ Finset.Icc a b, uAvg j) -
        lam * (blendedFlux f α η uAvg uPt (b + 1) - blendedFlux f α η uAvg uPt a) :=
  sum_Icc_flux_diff uAvg (blendedFlux f α η uAvg uPt) lam hab

/-- Exact discrete mass conservation under periodic or matching boundary blended fluxes. -/
theorem sum_Icc_blendedAvgStep_eq_of_flux_eq (f : ℝ → ℝ) (lam : ℝ) (α η uAvg uPt : ℤ → ℝ)
    {a b : ℤ} (hab : a ≤ b)
    (hper : blendedFlux f α η uAvg uPt (b + 1) = blendedFlux f α η uAvg uPt a) :
    ∑ j ∈ Finset.Icc a b, blendedAvgStep f lam α η uAvg uPt j = ∑ j ∈ Finset.Icc a b, uAvg j := by
  rw [sum_Icc_blendedAvgStep f lam α η uAvg uPt hab, hper, sub_self, mul_zero, sub_zero]

/-- First-order Lax–Friedrichs Riemann intermediate state
$u^* = \frac{u_L + u_R}{2} - \frac{f(u_R) - f(u_L)}{2\alpha}$. -/
noncomputable def riemannIntermState (f : ℝ → ℝ) (α uL uR : ℝ) : ℝ :=
  (uL + uR) / 2 - (f uR - f uL) / (2 * α)

theorem riemannIntermState_def (f : ℝ → ℝ) (α uL uR : ℝ) :
    riemannIntermState f α uL uR = (uL + uR) / 2 - (f uR - f uL) / (2 * α) := rfl
@[simp, grind =] theorem riemannIntermState_self (f : ℝ → ℝ) (α u : ℝ) :
    riemannIntermState f α u u = u := by rw [riemannIntermState_def]; ring

/-- For $\alpha > 0$ satisfying $|f(u_R) - f(u_L)| \le \alpha |u_R - u_L|$, `riemannIntermState`
lies between $\min(u_L, u_R)$ and $\max(u_L, u_R)$. -/
theorem riemannIntermState_mem_Icc {f : ℝ → ℝ} {α uL uR : ℝ} (hα : 0 < α)
    (hsec : |f uR - f uL| ≤ α * |uR - uL|) :
    riemannIntermState f α uL uR ∈ Set.Icc (min uL uR) (max uL uR) := by
  have hdiv : |(f uR - f uL) / (2 * α)| ≤ |uR - uL| / 2 := by
    rw [abs_div, abs_of_pos (by linarith : 0 < 2 * α), div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  obtain ⟨h1, h2⟩ := abs_le.mp hdiv
  rw [riemannIntermState_def]
  rcases le_total uL uR with h | h
  · rw [min_eq_left h, max_eq_right h]
    rw [abs_of_nonneg (sub_nonneg.mpr h)] at h1 h2
    exact ⟨by linarith, by linarith⟩
  · rw [min_eq_right h, max_eq_left h]
    rw [abs_of_nonpos (sub_nonpos.mpr h)] at h1 h2
    exact ⟨by linarith, by linarith⟩

/-- If $u_L, u_R \in [u_{\min}, u_{\max}]$, $\alpha > 0$, and
$|f(u_R) - f(u_L)| \le \alpha |u_R - u_L|$, then `riemannIntermState` lies in
$[u_{\min}, u_{\max}]$. -/
theorem riemannIntermState_mem_Icc_of_bounds {f : ℝ → ℝ} {uMin uMax α uL uR : ℝ} (hα : 0 < α)
    (huL : uL ∈ Set.Icc uMin uMax) (huR : uR ∈ Set.Icc uMin uMax)
    (hsec : |f uR - f uL| ≤ α * |uR - uL|) :
    riemannIntermState f α uL uR ∈ Set.Icc uMin uMax := by
  have hm := riemannIntermState_mem_Icc hα hsec
  exact ⟨le_trans (le_min huL.1 huR.1) hm.1, le_trans hm.2 (max_le huL.2 huR.2)⟩

/-- Left perturbed intermediate cell-average state $\widetilde{u}_{j+1/2}^L$. -/
noncomputable def avgIntermLeft (f : ℝ → ℝ) (α η uAvg uPt : ℤ → ℝ) (j : ℤ) : ℝ :=
  riemannIntermState f (α j) (uAvg (j - 1)) (uAvg j) + η j * (fluxDiff f α uAvg uPt j / α j)

/-- Right perturbed intermediate cell-average state $\widetilde{u}_{j+1/2}^R$. -/
noncomputable def avgIntermRight (f : ℝ → ℝ) (α η uAvg uPt : ℤ → ℝ) (j : ℤ) : ℝ :=
  riemannIntermState f (α (j + 1)) (uAvg j) (uAvg (j + 1)) -
    η (j + 1) * (fluxDiff f α uAvg uPt (j + 1) / α (j + 1))

theorem avgIntermLeft_def (f : ℝ → ℝ) (α η uAvg uPt : ℤ → ℝ) (j : ℤ) :
    avgIntermLeft f α η uAvg uPt j = riemannIntermState f (α j) (uAvg (j - 1)) (uAvg j) +
      η j * (fluxDiff f α uAvg uPt j / α j) := rfl
theorem avgIntermRight_def (f : ℝ → ℝ) (α η uAvg uPt : ℤ → ℝ) (j : ℤ) :
    avgIntermRight f α η uAvg uPt j =
      riemannIntermState f (α (j + 1)) (uAvg j) (uAvg (j + 1)) -
        η (j + 1) * (fluxDiff f α uAvg uPt (j + 1) / α (j + 1)) := rfl

/-- Flux-form identity $\widetilde{u}_{j+1/2}^L = \bar{u}_{j+1/2} -
(-\mathcal{F}_j + f(\bar{u}_{j+1/2}))/\alpha_j$ for $\alpha_j \neq 0$. -/
theorem avgIntermLeft_eq_flux (f : ℝ → ℝ) {α η uAvg uPt : ℤ → ℝ} {j : ℤ} (hα : α j ≠ 0) :
    avgIntermLeft f α η uAvg uPt j =
      uAvg j - (-blendedFlux f α η uAvg uPt j + f (uAvg j)) / α j := by
  rw [avgIntermLeft_def, riemannIntermState_def, blendedFlux_def, llfFlux_def]; field_simp; ring

/-- Flux-form identity $\widetilde{u}_{j+1/2}^R = \bar{u}_{j+1/2} -
(\mathcal{F}_{j+1} - f(\bar{u}_{j+1/2}))/\alpha_{j+1}$ for $\alpha_{j+1} \neq 0$. -/
theorem avgIntermRight_eq_flux (f : ℝ → ℝ) {α η uAvg uPt : ℤ → ℝ} {j : ℤ} (hα : α (j + 1) ≠ 0) :
    avgIntermRight f α η uAvg uPt j =
      uAvg j - (blendedFlux f α η uAvg uPt (j + 1) - f (uAvg j)) / α (j + 1) := by
  rw [avgIntermRight_def, riemannIntermState_def, blendedFlux_def, llfFlux_def]
  simp only [add_sub_cancel_right]; field_simp; ring

/-- Convex-combination decomposition of `blendedAvgStep` when $\alpha_j, \alpha_{j+1} \neq 0$. -/
theorem blendedAvgStep_eq_convex_comb (f : ℝ → ℝ) (lam : ℝ) {α η uAvg uPt : ℤ → ℝ} {j : ℤ}
    (hαL : α j ≠ 0) (hαR : α (j + 1) ≠ 0) :
    blendedAvgStep f lam α η uAvg uPt j = (1 - lam * α j - lam * α (j + 1)) * uAvg j +
      lam * α j * avgIntermLeft f α η uAvg uPt j +
      lam * α (j + 1) * avgIntermRight f α η uAvg uPt j := by
  rw [avgIntermLeft_eq_flux f hαL, avgIntermRight_eq_flux f hαR, blendedAvgStep_def]
  field_simp; ring

/-- Optimal global cell-average flux blending coefficient (returning `1` when `dF = 0`). -/
noncomputable def globalAvgBlendCoeff (uMin uMax α uStar dF : ℝ) : ℝ :=
  if dF = 0 then 1 else min 1 ((α / |dF|) * min (uMax - uStar) (uStar - uMin))

/-- Interface sequence of global cell-average flux blending coefficients. -/
noncomputable def globalAvgBlendSeq (uMin uMax : ℝ) (f : ℝ → ℝ) (α uAvg uPt : ℤ → ℝ) (j : ℤ) :
    ℝ :=
  globalAvgBlendCoeff uMin uMax (α j) (riemannIntermState f (α j) (uAvg (j - 1)) (uAvg j))
    (fluxDiff f α uAvg uPt j)

theorem globalAvgBlendCoeff_def (uMin uMax α uStar dF : ℝ) :
    globalAvgBlendCoeff uMin uMax α uStar dF =
      if dF = 0 then 1 else min 1 ((α / |dF|) * min (uMax - uStar) (uStar - uMin)) := rfl
theorem globalAvgBlendSeq_def (uMin uMax : ℝ) (f : ℝ → ℝ) (α uAvg uPt : ℤ → ℝ) (j : ℤ) :
    globalAvgBlendSeq uMin uMax f α uAvg uPt j =
      globalAvgBlendCoeff uMin uMax (α j) (riemannIntermState f (α j) (uAvg (j - 1)) (uAvg j))
        (fluxDiff f α uAvg uPt j) := rfl
@[simp, grind =] theorem globalAvgBlendCoeff_zero_dF (uMin uMax α uStar : ℝ) :
    globalAvgBlendCoeff uMin uMax α uStar 0 = 1 := by simp [globalAvgBlendCoeff_def]

/-- Whenever $\alpha \ge 0$ and $u^* \in [u_{\min}, u_{\max}]$, `globalAvgBlendCoeff` lies in
$[0, 1]$. -/
theorem globalAvgBlendCoeff_mem_Icc {uMin uMax α uStar dF : ℝ} (hα : 0 ≤ α)
    (hu : uStar ∈ Set.Icc uMin uMax) :
    globalAvgBlendCoeff uMin uMax α uStar dF ∈ Set.Icc 0 1 := by
  rw [globalAvgBlendCoeff_def]; split_ifs
  · exact ⟨zero_le_one, le_rfl⟩
  · exact ⟨le_min zero_le_one (mul_nonneg (div_nonneg hα (abs_nonneg dF))
      (le_min (sub_nonneg.mpr hu.2) (sub_nonneg.mpr hu.1))), min_le_left _ _⟩

/-- Optimality of `globalAvgBlendCoeff` among $\eta \in [0, 1]$ keeping
$u^* \pm \eta\frac{dF}{\alpha} \in [u_{\min}, u_{\max}]$. -/
theorem perturbed_mem_Icc_iff_le_globalAvgBlendCoeff {uMin uMax α uStar dF η : ℝ} (hα : 0 < α)
    (hu : uStar ∈ Set.Icc uMin uMax) (hη : η ∈ Set.Icc 0 1) :
    (uStar + η * (dF / α) ∈ Set.Icc uMin uMax ∧ uStar - η * (dF / α) ∈ Set.Icc uMin uMax) ↔
      η ≤ globalAvgBlendCoeff uMin uMax α uStar dF := by
  rw [globalAvgBlendCoeff_def]; split_ifs with hdF
  · subst hdF; simp [hu, hη.2]
  · have habs_pos : 0 < |dF| := abs_pos.mpr hdF
    have hpert : |η * (dF / α)| = η * |dF| / α := by
      rw [abs_mul, abs_div, abs_of_nonneg hη.1, abs_of_pos hα, mul_div_assoc]
    constructor
    · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
      refine le_min hη.2 ?_
      have hb : η * |dF| / α ≤ min (uMax - uStar) (uStar - uMin) := by
        rw [← hpert]
        exact le_min (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)
      rw [div_le_iff₀ hα] at hb
      calc η = (η * |dF|) / |dF| := by field_simp
        _ ≤ (min (uMax - uStar) (uStar - uMin) * α) / |dF| :=
            div_le_div_of_nonneg_right hb (le_of_lt habs_pos)
        _ = (α / |dF|) * min (uMax - uStar) (uStar - uMin) := by ring
    · intro hle
      have hle2 := le_trans hle (min_le_right _ _)
      have hb : |η * (dF / α)| ≤ min (uMax - uStar) (uStar - uMin) := by
        rw [hpert, div_le_iff₀ hα]
        have hm := mul_le_mul_of_nonneg_right hle2 (le_of_lt habs_pos)
        have hsimp : (α / |dF|) * min (uMax - uStar) (uStar - uMin) * |dF| =
            min (uMax - uStar) (uStar - uMin) * α := by field_simp
        linarith
      obtain ⟨hp1, hp2⟩ := abs_le.mp (le_trans hb (min_le_left _ _))
      obtain ⟨hq1, hq2⟩ := abs_le.mp (le_trans hb (min_le_right _ _))
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Both perturbed states $u^* \pm \eta \frac{dF}{\alpha}$ lie in $[u_{\min}, u_{\max}]$ for
$\eta = \mathrm{globalAvgBlendCoeff}(u_{\min}, u_{\max}, \alpha, u^*, dF)$. -/
theorem globalAvgBlendCoeff_perturbed_mem_Icc {uMin uMax α uStar dF : ℝ} (hα : 0 < α)
    (hu : uStar ∈ Set.Icc uMin uMax) :
    uStar + globalAvgBlendCoeff uMin uMax α uStar dF * (dF / α) ∈ Set.Icc uMin uMax ∧
      uStar - globalAvgBlendCoeff uMin uMax α uStar dF * (dF / α) ∈ Set.Icc uMin uMax :=
  (perturbed_mem_Icc_iff_le_globalAvgBlendCoeff hα hu
    (globalAvgBlendCoeff_mem_Icc (le_of_lt hα) hu)).mpr le_rfl

private theorem convex3_mem_Icc {uMin uMax c₀ c₁ c₂ x₀ x₁ x₂ : ℝ}
    (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hsum : c₀ + c₁ + c₂ = 1)
    (hx₀ : x₀ ∈ Set.Icc uMin uMax) (hx₁ : x₁ ∈ Set.Icc uMin uMax)
    (hx₂ : x₂ ∈ Set.Icc uMin uMax) :
    c₀ * x₀ + c₁ * x₁ + c₂ * x₂ ∈ Set.Icc uMin uMax := by
  have hl₀ := mul_nonneg hc₀ (sub_nonneg.mpr hx₀.1)
  have hl₁ := mul_nonneg hc₁ (sub_nonneg.mpr hx₁.1)
  have hl₂ := mul_nonneg hc₂ (sub_nonneg.mpr hx₂.1)
  have hu₀ := mul_nonneg hc₀ (sub_nonneg.mpr hx₀.2)
  have hu₁ := mul_nonneg hc₁ (sub_nonneg.mpr hx₁.2)
  have hu₂ := mul_nonneg hc₂ (sub_nonneg.mpr hx₂.2)
  have hid1 : c₀ * x₀ + c₁ * x₁ + c₂ * x₂ - uMin =
      c₀ * (x₀ - uMin) + c₁ * (x₁ - uMin) + c₂ * (x₂ - uMin) + (c₀ + c₁ + c₂ - 1) * uMin := by ring
  have hid2 : uMax - (c₀ * x₀ + c₁ * x₁ + c₂ * x₂) =
      c₀ * (uMax - x₀) + c₁ * (uMax - x₁) + c₂ * (uMax - x₂) + (1 - (c₀ + c₁ + c₂)) * uMax := by
    ring
  rw [hsum] at hid1 hid2; exact ⟨by linarith, by linarith⟩

/-- Monotone-limiter bound preservation for `blendedAvgStep`: any nonnegative blending factors
$\eta_j, \eta_{j+1}$ bounded above by `globalAvgBlendSeq` preserve `[uMin, uMax]`. -/
theorem blendedAvgStep_mem_Icc_of_le {f : ℝ → ℝ} {uMin uMax lam : ℝ} {α η uAvg uPt : ℤ → ℝ}
    {j : ℤ} (huL : uAvg (j - 1) ∈ Set.Icc uMin uMax) (huM : uAvg j ∈ Set.Icc uMin uMax)
    (huR : uAvg (j + 1) ∈ Set.Icc uMin uMax)
    (hsecL : |f (uAvg j) - f (uAvg (j - 1))| ≤ α j * |uAvg j - uAvg (j - 1)|)
    (hsecR : |f (uAvg (j + 1)) - f (uAvg j)| ≤ α (j + 1) * |uAvg (j + 1) - uAvg j|)
    (hαL : 0 < α j) (hαR : 0 < α (j + 1)) (hlam : 0 ≤ lam) (hcfl : lam * (α j + α (j + 1)) ≤ 1)
    (hηL0 : 0 ≤ η j) (hηL : η j ≤ globalAvgBlendSeq uMin uMax f α uAvg uPt j)
    (hηR0 : 0 ≤ η (j + 1)) (hηR : η (j + 1) ≤ globalAvgBlendSeq uMin uMax f α uAvg uPt (j + 1)) :
    blendedAvgStep f lam α η uAvg uPt j ∈ Set.Icc uMin uMax := by
  have hstarL := riemannIntermState_mem_Icc_of_bounds hαL huL huM hsecL
  have hstarR := riemannIntermState_mem_Icc_of_bounds hαR huM huR hsecR
  have hηL1 : η j ≤ 1 := le_trans hηL
    (globalAvgBlendCoeff_mem_Icc (le_of_lt hαL) hstarL).2
  have hηR1 : η (j + 1) ≤ 1 := le_trans hηR (by
    rw [globalAvgBlendSeq_def, add_sub_cancel_right]
    exact (globalAvgBlendCoeff_mem_Icc (le_of_lt hαR) hstarR).2)
  have htildeL : avgIntermLeft f α η uAvg uPt j ∈ Set.Icc uMin uMax :=
    ((perturbed_mem_Icc_iff_le_globalAvgBlendCoeff hαL hstarL ⟨hηL0, hηL1⟩).mpr hηL).1
  have htildeR : avgIntermRight f α η uAvg uPt j ∈ Set.Icc uMin uMax := by
    rw [globalAvgBlendSeq_def, add_sub_cancel_right] at hηR
    exact ((perturbed_mem_Icc_iff_le_globalAvgBlendCoeff hαR hstarR ⟨hηR0, hηR1⟩).mpr hηR).2
  rw [blendedAvgStep_eq_convex_comb f lam (ne_of_gt hαL) (ne_of_gt hαR)]
  exact convex3_mem_Icc (by linarith) (mul_nonneg hlam (le_of_lt hαL))
    (mul_nonneg hlam (le_of_lt hαR)) (by ring) huM htildeL htildeR

/-- Bound-preservation theorem for `blendedAvgStep` on `[uMin, uMax]` under secant wave speeds and
CFL $\lambda(\alpha_j + \alpha_{j+1}) \le 1$. -/
theorem blendedAvgStep_mem_Icc {f : ℝ → ℝ} {uMin uMax lam : ℝ} {α η uAvg uPt : ℤ → ℝ} {j : ℤ}
    (huL : uAvg (j - 1) ∈ Set.Icc uMin uMax) (huM : uAvg j ∈ Set.Icc uMin uMax)
    (huR : uAvg (j + 1) ∈ Set.Icc uMin uMax)
    (hsecL : |f (uAvg j) - f (uAvg (j - 1))| ≤ α j * |uAvg j - uAvg (j - 1)|)
    (hsecR : |f (uAvg (j + 1)) - f (uAvg j)| ≤ α (j + 1) * |uAvg (j + 1) - uAvg j|)
    (hαL : 0 < α j) (hαR : 0 < α (j + 1)) (hlam : 0 ≤ lam) (hcfl : lam * (α j + α (j + 1)) ≤ 1)
    (hηL : η j = globalAvgBlendSeq uMin uMax f α uAvg uPt j)
    (hηR : η (j + 1) = globalAvgBlendSeq uMin uMax f α uAvg uPt (j + 1)) :
    blendedAvgStep f lam α η uAvg uPt j ∈ Set.Icc uMin uMax := by
  have hstarL := riemannIntermState_mem_Icc_of_bounds hαL huL huM hsecL
  have hstarR := riemannIntermState_mem_Icc_of_bounds hαR huM huR hsecR
  refine blendedAvgStep_mem_Icc_of_le huL huM huR hsecL hsecR hαL hαR hlam hcfl ?_
    (le_of_eq hηL) ?_ (le_of_eq hηR)
  · rw [hηL, globalAvgBlendSeq_def]
    exact (globalAvgBlendCoeff_mem_Icc (le_of_lt hαL) hstarL).1
  · rw [hηR, globalAvgBlendSeq_def, add_sub_cancel_right]
    exact (globalAvgBlendCoeff_mem_Icc (le_of_lt hαR) hstarR).1

private theorem uIcc_subset_Icc {uMin uMax a b : ℝ} (ha : a ∈ Set.Icc uMin uMax)
    (hb : b ∈ Set.Icc uMin uMax) : Set.uIcc a b ⊆ Set.Icc uMin uMax :=
  fun _x hx ↦ ⟨le_trans (le_min ha.1 hb.1) hx.1, le_trans hx.2 (max_le ha.2 hb.2)⟩

/-- Convex/concave specialization of `blendedAvgStep_mem_Icc` using `endpointWaveSpeed df`. -/
theorem blendedAvgStep_mem_Icc_of_monotone_deriv {f df : ℝ → ℝ} {uMin uMax lam : ℝ}
    {α uAvg uPt : ℤ → ℝ} {j : ℤ} (hdf : ∀ u ∈ Set.Icc uMin uMax, HasDerivAt f (df u) u)
    (hm : MonotoneOn df (Set.Icc uMin uMax) ∨ AntitoneOn df (Set.Icc uMin uMax))
    (huL : uAvg (j - 1) ∈ Set.Icc uMin uMax) (huM : uAvg j ∈ Set.Icc uMin uMax)
    (huR : uAvg (j + 1) ∈ Set.Icc uMin uMax)
    (hαL_eq : α j = endpointWaveSpeed df (uAvg (j - 1)) (uAvg j))
    (hαR_eq : α (j + 1) = endpointWaveSpeed df (uAvg j) (uAvg (j + 1)))
    (hαL : 0 < α j) (hαR : 0 < α (j + 1)) (hlam : 0 ≤ lam) (hcfl : lam * (α j + α (j + 1)) ≤ 1) :
    blendedAvgStep f lam α (globalAvgBlendSeq uMin uMax f α uAvg uPt) uAvg uPt j ∈
      Set.Icc uMin uMax := by
  have hsubL := uIcc_subset_Icc huL huM
  have hsubR := uIcc_subset_Icc huM huR
  have hsecL : |f (uAvg j) - f (uAvg (j - 1))| ≤ α j * |uAvg j - uAvg (j - 1)| := by
    rw [hαL_eq]
    exact abs_sub_le_endpointWaveSpeed_mul (fun u hu ↦ hdf u (hsubL hu))
      (hm.imp (fun h ↦ h.mono hsubL) (fun h ↦ h.mono hsubL))
  have hsecR : |f (uAvg (j + 1)) - f (uAvg j)| ≤ α (j + 1) * |uAvg (j + 1) - uAvg j| := by
    rw [hαR_eq]
    exact abs_sub_le_endpointWaveSpeed_mul (fun u hu ↦ hdf u (hsubR hu))
      (hm.imp (fun h ↦ h.mono hsubR) (fun h ↦ h.mono hsubR))
  exact blendedAvgStep_mem_Icc huL huM huR hsecL hsecR hαL hαR hlam hcfl rfl rfl

/-! ### Blended Residuals and Point-Value Bound Preservation -/

/-- High-order minus low-order rightward residual difference $\Delta\overrightarrow{\Phi}_{j-1/2}$.
-/
noncomputable def resDiffRight (f df : ℝ → ℝ) (βL uAvg uPt : ℤ → ℝ) (j : ℤ) : ℝ :=
  hoResRight df uAvg uPt j - loResRight f (βL j) (uAvg (j - 1)) (uPt j)

/-- High-order minus low-order leftward residual difference $\Delta\overleftarrow{\Phi}_{j+1/2}$. -/
noncomputable def resDiffLeft (f df : ℝ → ℝ) (βR uAvg uPt : ℤ → ℝ) (j : ℤ) : ℝ :=
  hoResLeft df uAvg uPt j - loResLeft f (βR j) (uPt j) (uAvg j)

/-- Convexly blended rightward residual $\overrightarrow{\Phi}_{j-1/2}$. -/
noncomputable def blendedResRight (f df : ℝ → ℝ) (βL θL uAvg uPt : ℤ → ℝ) (j : ℤ) : ℝ :=
  loResRight f (βL j) (uAvg (j - 1)) (uPt j) + θL j * resDiffRight f df βL uAvg uPt j

/-- Convexly blended leftward residual $\overleftarrow{\Phi}_{j+1/2}$. -/
noncomputable def blendedResLeft (f df : ℝ → ℝ) (βR θR uAvg uPt : ℤ → ℝ) (j : ℤ) : ℝ :=
  loResLeft f (βR j) (uPt j) (uAvg j) + θR j * resDiffLeft f df βR uAvg uPt j

/-- Forward Euler point-value update driven by `blendedResRight` and `blendedResLeft`. -/
noncomputable def blendedPtStep (f df : ℝ → ℝ) (lam : ℝ) (βL βR θL θR uAvg uPt : ℤ → ℝ)
    (j : ℤ) : ℝ :=
  uPt j - 2 * lam * (blendedResRight f df βL θL uAvg uPt j +
    blendedResLeft f df βR θR uAvg uPt j)

theorem resDiffRight_def (f df : ℝ → ℝ) (βL uAvg uPt : ℤ → ℝ) (j : ℤ) :
    resDiffRight f df βL uAvg uPt j =
      hoResRight df uAvg uPt j - loResRight f (βL j) (uAvg (j - 1)) (uPt j) := rfl
theorem resDiffLeft_def (f df : ℝ → ℝ) (βR uAvg uPt : ℤ → ℝ) (j : ℤ) :
    resDiffLeft f df βR uAvg uPt j =
      hoResLeft df uAvg uPt j - loResLeft f (βR j) (uPt j) (uAvg j) := rfl
theorem blendedResRight_def (f df : ℝ → ℝ) (βL θL uAvg uPt : ℤ → ℝ) (j : ℤ) :
    blendedResRight f df βL θL uAvg uPt j =
      loResRight f (βL j) (uAvg (j - 1)) (uPt j) + θL j * resDiffRight f df βL uAvg uPt j := rfl
theorem blendedResLeft_def (f df : ℝ → ℝ) (βR θR uAvg uPt : ℤ → ℝ) (j : ℤ) :
    blendedResLeft f df βR θR uAvg uPt j =
      loResLeft f (βR j) (uPt j) (uAvg j) + θR j * resDiffLeft f df βR uAvg uPt j := rfl
theorem blendedPtStep_def (f df : ℝ → ℝ) (lam : ℝ) (βL βR θL θR uAvg uPt : ℤ → ℝ) (j : ℤ) :
    blendedPtStep f df lam βL βR θL θR uAvg uPt j =
      uPt j - 2 * lam * (blendedResRight f df βL θL uAvg uPt j +
        blendedResLeft f df βR θR uAvg uPt j) := rfl
@[simp, grind =] theorem blendedResRight_zero_theta (f df : ℝ → ℝ) (βL uAvg uPt : ℤ → ℝ) (j : ℤ) :
    blendedResRight f df βL (fun _ ↦ 0) uAvg uPt j =
      loResRight f (βL j) (uAvg (j - 1)) (uPt j) := by simp [blendedResRight_def]
@[simp, grind =] theorem blendedResRight_one_theta (f df : ℝ → ℝ) (βL uAvg uPt : ℤ → ℝ) (j : ℤ) :
    blendedResRight f df βL (fun _ ↦ 1) uAvg uPt j = hoResRight df uAvg uPt j := by
  simp [blendedResRight_def, resDiffRight_def]
@[simp, grind =] theorem blendedResLeft_zero_theta (f df : ℝ → ℝ) (βR uAvg uPt : ℤ → ℝ) (j : ℤ) :
    blendedResLeft f df βR (fun _ ↦ 0) uAvg uPt j = loResLeft f (βR j) (uPt j) (uAvg j) := by
  simp [blendedResLeft_def]
@[simp, grind =] theorem blendedResLeft_one_theta (f df : ℝ → ℝ) (βR uAvg uPt : ℤ → ℝ) (j : ℤ) :
    blendedResLeft f df βR (fun _ ↦ 1) uAvg uPt j = hoResLeft df uAvg uPt j := by
  simp [blendedResLeft_def, resDiffLeft_def]
@[simp, grind =] theorem blendedPtStep_zero_theta (f df : ℝ → ℝ) (lam : ℝ) (βL βR uAvg uPt : ℤ → ℝ)
    (j : ℤ) : blendedPtStep f df lam βL βR (fun _ ↦ 0) (fun _ ↦ 0) uAvg uPt j =
      loPtStep f lam βL βR uAvg uPt j := by simp [blendedPtStep_def, loPtStep_def]
@[simp, grind =] theorem blendedPtStep_one_theta (f df : ℝ → ℝ) (lam : ℝ) (βL βR uAvg uPt : ℤ → ℝ)
    (j : ℤ) : blendedPtStep f df lam βL βR (fun _ ↦ 1) (fun _ ↦ 1) uAvg uPt j =
      hoPtStep df lam uAvg uPt j := by simp [blendedPtStep_def, hoPtStep_def]

/-- Left low-order point intermediate state $u_j^{*,L}$. -/
noncomputable def ptRiemannLeft (f : ℝ → ℝ) (βL uAvgLeft uPtMid : ℝ) : ℝ :=
  (uAvgLeft + uPtMid) / 2 - (f uPtMid - f uAvgLeft) / (2 * βL)

/-- Right low-order point intermediate state $u_j^{*,R}$. -/
noncomputable def ptRiemannRight (f : ℝ → ℝ) (βR uPtMid uAvgRight : ℝ) : ℝ :=
  (uPtMid + uAvgRight) / 2 - (f uAvgRight - f uPtMid) / (2 * βR)

theorem ptRiemannLeft_def (f : ℝ → ℝ) (βL uAvgLeft uPtMid : ℝ) :
    ptRiemannLeft f βL uAvgLeft uPtMid =
      (uAvgLeft + uPtMid) / 2 - (f uPtMid - f uAvgLeft) / (2 * βL) := rfl
theorem ptRiemannRight_def (f : ℝ → ℝ) (βR uPtMid uAvgRight : ℝ) :
    ptRiemannRight f βR uPtMid uAvgRight =
      (uPtMid + uAvgRight) / 2 - (f uAvgRight - f uPtMid) / (2 * βR) := rfl
theorem ptRiemannLeft_eq_riemannIntermState (f : ℝ → ℝ) (βL uAvgLeft uPtMid : ℝ) :
    ptRiemannLeft f βL uAvgLeft uPtMid = riemannIntermState f βL uAvgLeft uPtMid := rfl
theorem ptRiemannRight_eq_riemannIntermState (f : ℝ → ℝ) (βR uPtMid uAvgRight : ℝ) :
    ptRiemannRight f βR uPtMid uAvgRight = riemannIntermState f βR uPtMid uAvgRight := rfl

/-- Left perturbed point intermediate state $\widetilde{u}_j^L$. -/
noncomputable def ptIntermLeft (f df : ℝ → ℝ) (βL θL uAvg uPt : ℤ → ℝ) (j : ℤ) : ℝ :=
  ptRiemannLeft f (βL j) (uAvg (j - 1)) (uPt j) -
    θL j * (resDiffRight f df βL uAvg uPt j / βL j)

/-- Right perturbed point intermediate state $\widetilde{u}_j^R$. -/
noncomputable def ptIntermRight (f df : ℝ → ℝ) (βR θR uAvg uPt : ℤ → ℝ) (j : ℤ) : ℝ :=
  ptRiemannRight f (βR j) (uPt j) (uAvg j) -
    θR j * (resDiffLeft f df βR uAvg uPt j / βR j)

theorem ptIntermLeft_def (f df : ℝ → ℝ) (βL θL uAvg uPt : ℤ → ℝ) (j : ℤ) :
    ptIntermLeft f df βL θL uAvg uPt j = ptRiemannLeft f (βL j) (uAvg (j - 1)) (uPt j) -
      θL j * (resDiffRight f df βL uAvg uPt j / βL j) := rfl
theorem ptIntermRight_def (f df : ℝ → ℝ) (βR θR uAvg uPt : ℤ → ℝ) (j : ℤ) :
    ptIntermRight f df βR θR uAvg uPt j = ptRiemannRight f (βR j) (uPt j) (uAvg j) -
      θR j * (resDiffLeft f df βR uAvg uPt j / βR j) := rfl

/-- Residual identity $\widetilde{u}_j^L = u_j - \overrightarrow{\Phi}_{j-1/2} / \beta_L$ for
$\beta_L \neq 0$. -/
theorem ptIntermLeft_eq_res (f df : ℝ → ℝ) {βL θL uAvg uPt : ℤ → ℝ} {j : ℤ} (hβ : βL j ≠ 0) :
    ptIntermLeft f df βL θL uAvg uPt j =
      uPt j - blendedResRight f df βL θL uAvg uPt j / βL j := by
  rw [ptIntermLeft_def, ptRiemannLeft_def, blendedResRight_def, loResRight_def]; field_simp; ring

/-- Residual identity $\widetilde{u}_j^R = u_j - \overleftarrow{\Phi}_{j+1/2} / \beta_R$ for
$\beta_R \neq 0$. -/
theorem ptIntermRight_eq_res (f df : ℝ → ℝ) {βR θR uAvg uPt : ℤ → ℝ} {j : ℤ} (hβ : βR j ≠ 0) :
    ptIntermRight f df βR θR uAvg uPt j =
      uPt j - blendedResLeft f df βR θR uAvg uPt j / βR j := by
  rw [ptIntermRight_def, ptRiemannRight_def, blendedResLeft_def, loResLeft_def]; field_simp; ring

/-- Convex-combination decomposition of `blendedPtStep` when $\beta_{L,j}, \beta_{R,j} \neq 0$. -/
theorem blendedPtStep_eq_convex_comb (f df : ℝ → ℝ) (lam : ℝ) {βL βR θL θR uAvg uPt : ℤ → ℝ}
    {j : ℤ} (hβL : βL j ≠ 0) (hβR : βR j ≠ 0) :
    blendedPtStep f df lam βL βR θL θR uAvg uPt j =
      (1 - 2 * lam * βL j - 2 * lam * βR j) * uPt j +
        2 * lam * βL j * ptIntermLeft f df βL θL uAvg uPt j +
        2 * lam * βR j * ptIntermRight f df βR θR uAvg uPt j := by
  rw [ptIntermLeft_eq_res f df hβL, ptIntermRight_eq_res f df hβR, blendedPtStep_def]
  field_simp; ring

/-- Global point-value residual blending coefficient (returning `1` when `dPhi = 0`). -/
noncomputable def globalPtBlendCoeff (uMin uMax β uStar dPhi : ℝ) : ℝ :=
  if dPhi = 0 then 1 else min 1 ((β / |dPhi|) * min (uStar - uMin) (uMax - uStar))

/-- Sequence of leftward-cell residual blending coefficients $\theta_{j-1/2}$ at interface $x_j$. -/
noncomputable def globalPtBlendLeftSeq (uMin uMax : ℝ) (f df : ℝ → ℝ) (βL uAvg uPt : ℤ → ℝ)
    (j : ℤ) : ℝ :=
  globalPtBlendCoeff uMin uMax (βL j) (ptRiemannLeft f (βL j) (uAvg (j - 1)) (uPt j))
    (resDiffRight f df βL uAvg uPt j)

/-- Sequence of rightward-cell residual blending coefficients $\theta_{j+1/2}$ at interface
$x_j$. -/
noncomputable def globalPtBlendRightSeq (uMin uMax : ℝ) (f df : ℝ → ℝ) (βR uAvg uPt : ℤ → ℝ)
    (j : ℤ) : ℝ :=
  globalPtBlendCoeff uMin uMax (βR j) (ptRiemannRight f (βR j) (uPt j) (uAvg j))
    (resDiffLeft f df βR uAvg uPt j)

theorem globalPtBlendCoeff_def (uMin uMax β uStar dPhi : ℝ) :
    globalPtBlendCoeff uMin uMax β uStar dPhi =
      if dPhi = 0 then 1 else min 1 ((β / |dPhi|) * min (uStar - uMin) (uMax - uStar)) := rfl
theorem globalPtBlendLeftSeq_def (uMin uMax : ℝ) (f df : ℝ → ℝ) (βL uAvg uPt : ℤ → ℝ) (j : ℤ) :
    globalPtBlendLeftSeq uMin uMax f df βL uAvg uPt j =
      globalPtBlendCoeff uMin uMax (βL j) (ptRiemannLeft f (βL j) (uAvg (j - 1)) (uPt j))
        (resDiffRight f df βL uAvg uPt j) := rfl
theorem globalPtBlendRightSeq_def (uMin uMax : ℝ) (f df : ℝ → ℝ) (βR uAvg uPt : ℤ → ℝ) (j : ℤ) :
    globalPtBlendRightSeq uMin uMax f df βR uAvg uPt j =
      globalPtBlendCoeff uMin uMax (βR j) (ptRiemannRight f (βR j) (uPt j) (uAvg j))
        (resDiffLeft f df βR uAvg uPt j) := rfl
theorem globalPtBlendCoeff_eq_globalAvgBlendCoeff (uMin uMax β uStar dPhi : ℝ) :
    globalPtBlendCoeff uMin uMax β uStar dPhi = globalAvgBlendCoeff uMin uMax β uStar dPhi := by
  rw [globalPtBlendCoeff_def, globalAvgBlendCoeff_def, min_comm (uStar - uMin) (uMax - uStar)]
@[simp, grind =] theorem globalPtBlendCoeff_zero_dPhi (uMin uMax β uStar : ℝ) :
    globalPtBlendCoeff uMin uMax β uStar 0 = 1 := by simp [globalPtBlendCoeff_def]

/-- Whenever $\beta \ge 0$ and $u^* \in [u_{\min}, u_{\max}]$, `globalPtBlendCoeff` lies in
$[0, 1]$. -/
theorem globalPtBlendCoeff_mem_Icc {uMin uMax β uStar dPhi : ℝ} (hβ : 0 ≤ β)
    (hu : uStar ∈ Set.Icc uMin uMax) :
    globalPtBlendCoeff uMin uMax β uStar dPhi ∈ Set.Icc 0 1 := by
  rw [globalPtBlendCoeff_eq_globalAvgBlendCoeff]; exact globalAvgBlendCoeff_mem_Icc hβ hu

/-- Perturbed point state $u^* - \theta \frac{d\Phi}{\beta}$ lies in $[u_{\min}, u_{\max}]$ for
$\theta = \mathrm{globalPtBlendCoeff}(u_{\min}, u_{\max}, \beta, u^*, d\Phi)$. -/
theorem globalPtBlendCoeff_perturbed_mem_Icc {uMin uMax β uStar dPhi : ℝ} (hβ : 0 < β)
    (hu : uStar ∈ Set.Icc uMin uMax) :
    uStar - globalPtBlendCoeff uMin uMax β uStar dPhi * (dPhi / β) ∈ Set.Icc uMin uMax := by
  rw [globalPtBlendCoeff_eq_globalAvgBlendCoeff]
  exact (globalAvgBlendCoeff_perturbed_mem_Icc hβ hu).2

/-- Monotone-limiter bound preservation for `blendedPtStep`: any nonnegative blending factors
$\theta_{L,j}, \theta_{R,j}$ bounded above by `globalPtBlendLeftSeq` and `globalPtBlendRightSeq`
preserve `[uMin, uMax]`. -/
theorem blendedPtStep_mem_Icc_of_le {f df : ℝ → ℝ} {uMin uMax lam : ℝ}
    {βL βR θL θR uAvg uPt : ℤ → ℝ} {j : ℤ}
    (huL : uAvg (j - 1) ∈ Set.Icc uMin uMax) (huP : uPt j ∈ Set.Icc uMin uMax)
    (huR : uAvg j ∈ Set.Icc uMin uMax)
    (hsecL : |f (uPt j) - f (uAvg (j - 1))| ≤ βL j * |uPt j - uAvg (j - 1)|)
    (hsecR : |f (uAvg j) - f (uPt j)| ≤ βR j * |uAvg j - uPt j|)
    (hβL : 0 < βL j) (hβR : 0 < βR j) (hlam : 0 ≤ lam) (hcfl : 2 * lam * (βL j + βR j) ≤ 1)
    (hθL0 : 0 ≤ θL j) (hθL : θL j ≤ globalPtBlendLeftSeq uMin uMax f df βL uAvg uPt j)
    (hθR0 : 0 ≤ θR j) (hθR : θR j ≤ globalPtBlendRightSeq uMin uMax f df βR uAvg uPt j) :
    blendedPtStep f df lam βL βR θL θR uAvg uPt j ∈ Set.Icc uMin uMax := by
  have hstarL : ptRiemannLeft f (βL j) (uAvg (j - 1)) (uPt j) ∈ Set.Icc uMin uMax :=
    riemannIntermState_mem_Icc_of_bounds hβL huL huP hsecL
  have hstarR : ptRiemannRight f (βR j) (uPt j) (uAvg j) ∈ Set.Icc uMin uMax :=
    riemannIntermState_mem_Icc_of_bounds hβR huP huR hsecR
  have hθL1 : θL j ≤ 1 := le_trans hθL (globalPtBlendCoeff_mem_Icc (le_of_lt hβL) hstarL).2
  have hθR1 : θR j ≤ 1 := le_trans hθR (globalPtBlendCoeff_mem_Icc (le_of_lt hβR) hstarR).2
  have htildeL : ptIntermLeft f df βL θL uAvg uPt j ∈ Set.Icc uMin uMax := by
    rw [globalPtBlendLeftSeq_def, globalPtBlendCoeff_eq_globalAvgBlendCoeff] at hθL
    exact ((perturbed_mem_Icc_iff_le_globalAvgBlendCoeff hβL hstarL ⟨hθL0, hθL1⟩).mpr hθL).2
  have htildeR : ptIntermRight f df βR θR uAvg uPt j ∈ Set.Icc uMin uMax := by
    rw [globalPtBlendRightSeq_def, globalPtBlendCoeff_eq_globalAvgBlendCoeff] at hθR
    exact ((perturbed_mem_Icc_iff_le_globalAvgBlendCoeff hβR hstarR ⟨hθR0, hθR1⟩).mpr hθR).2
  rw [blendedPtStep_eq_convex_comb f df lam (ne_of_gt hβL) (ne_of_gt hβR)]
  exact convex3_mem_Icc (by linarith) (by nlinarith) (by nlinarith) (by ring) huP htildeL htildeR

/-- Bound-preservation theorem for `blendedPtStep` on `[uMin, uMax]` under secant wave speeds and
CFL $2\lambda(\beta_{L,j} + \beta_{R,j}) \le 1$. -/
theorem blendedPtStep_mem_Icc {f df : ℝ → ℝ} {uMin uMax lam : ℝ}
    {βL βR θL θR uAvg uPt : ℤ → ℝ} {j : ℤ}
    (huL : uAvg (j - 1) ∈ Set.Icc uMin uMax) (huP : uPt j ∈ Set.Icc uMin uMax)
    (huR : uAvg j ∈ Set.Icc uMin uMax)
    (hsecL : |f (uPt j) - f (uAvg (j - 1))| ≤ βL j * |uPt j - uAvg (j - 1)|)
    (hsecR : |f (uAvg j) - f (uPt j)| ≤ βR j * |uAvg j - uPt j|)
    (hβL : 0 < βL j) (hβR : 0 < βR j) (hlam : 0 ≤ lam) (hcfl : 2 * lam * (βL j + βR j) ≤ 1)
    (hθL : θL j = globalPtBlendLeftSeq uMin uMax f df βL uAvg uPt j)
    (hθR : θR j = globalPtBlendRightSeq uMin uMax f df βR uAvg uPt j) :
    θL j ∈ Set.Icc 0 1 ∧ θR j ∈ Set.Icc 0 1 ∧
      blendedPtStep f df lam βL βR θL θR uAvg uPt j ∈ Set.Icc uMin uMax := by
  have hstarL : ptRiemannLeft f (βL j) (uAvg (j - 1)) (uPt j) ∈ Set.Icc uMin uMax :=
    riemannIntermState_mem_Icc_of_bounds hβL huL huP hsecL
  have hstarR : ptRiemannRight f (βR j) (uPt j) (uAvg j) ∈ Set.Icc uMin uMax :=
    riemannIntermState_mem_Icc_of_bounds hβR huP huR hsecR
  have hmL : θL j ∈ Set.Icc 0 1 := hθL ▸ globalPtBlendCoeff_mem_Icc (le_of_lt hβL) hstarL
  have hmR : θR j ∈ Set.Icc 0 1 := hθR ▸ globalPtBlendCoeff_mem_Icc (le_of_lt hβR) hstarR
  exact ⟨hmL, hmR, blendedPtStep_mem_Icc_of_le huL huP huR hsecL hsecR hβL hβR hlam hcfl
    hmL.1 (le_of_eq hθL) hmR.1 (le_of_eq hθR)⟩

/-- Convex/concave specialization of `blendedPtStep_mem_Icc` using `endpointWaveSpeed df`. -/
theorem blendedPtStep_mem_Icc_of_monotone_deriv {f df : ℝ → ℝ} {uMin uMax lam : ℝ}
    {βL βR uAvg uPt : ℤ → ℝ} {j : ℤ} (hdf : ∀ u ∈ Set.Icc uMin uMax, HasDerivAt f (df u) u)
    (hm : MonotoneOn df (Set.Icc uMin uMax) ∨ AntitoneOn df (Set.Icc uMin uMax))
    (huL : uAvg (j - 1) ∈ Set.Icc uMin uMax) (huP : uPt j ∈ Set.Icc uMin uMax)
    (huR : uAvg j ∈ Set.Icc uMin uMax)
    (hβL_eq : βL j = endpointWaveSpeed df (uAvg (j - 1)) (uPt j))
    (hβR_eq : βR j = endpointWaveSpeed df (uPt j) (uAvg j))
    (hβL : 0 < βL j) (hβR : 0 < βR j) (hlam : 0 ≤ lam) (hcfl : 2 * lam * (βL j + βR j) ≤ 1) :
    blendedPtStep f df lam βL βR (globalPtBlendLeftSeq uMin uMax f df βL uAvg uPt)
        (globalPtBlendRightSeq uMin uMax f df βR uAvg uPt) uAvg uPt j ∈ Set.Icc uMin uMax := by
  have hsubL := uIcc_subset_Icc huL huP
  have hsubR := uIcc_subset_Icc huP huR
  have hsecL : |f (uPt j) - f (uAvg (j - 1))| ≤ βL j * |uPt j - uAvg (j - 1)| := by
    rw [hβL_eq]
    exact abs_sub_le_endpointWaveSpeed_mul (fun u hu ↦ hdf u (hsubL hu))
      (hm.imp (fun h ↦ h.mono hsubL) (fun h ↦ h.mono hsubL))
  have hsecR : |f (uAvg j) - f (uPt j)| ≤ βR j * |uAvg j - uPt j| := by
    rw [hβR_eq]
    exact abs_sub_le_endpointWaveSpeed_mul (fun u hu ↦ hdf u (hsubR hu))
      (hm.imp (fun h ↦ h.mono hsubR) (fun h ↦ h.mono hsubR))
  exact (blendedPtStep_mem_Icc huL huP huR hsecL hsecR hβL hβR hlam hcfl rfl rfl).2.2

/-! ### Concrete Scalar Benchmark Fluxes and Non-Convex Buckley–Leverett Sharpness -/

/-- Unit-speed linear advection flux $f(u) = u$. -/
def linearAdvectionFlux (u : ℝ) : ℝ := u

/-- Inviscid Burgers' quadratic flux $f(u) = u^2 / 2$. -/
noncomputable def burgersFlux (u : ℝ) : ℝ := u ^ 2 / 2

/-- Non-convex Buckley–Leverett two-phase porous-media flux
$f(u) = \frac{4u^2}{4u^2 + (1 - u)^2}$. -/
noncomputable def buckleyLeverettFlux (u : ℝ) : ℝ := 4 * u ^ 2 / (4 * u ^ 2 + (1 - u) ^ 2)

/-- Exact derivative $f'(u) = \frac{8u(1 - u)}{(4u^2 + (1 - u)^2)^2}$ of `buckleyLeverettFlux`. -/
noncomputable def buckleyLeverettDeriv (u : ℝ) : ℝ :=
  8 * u * (1 - u) / (4 * u ^ 2 + (1 - u) ^ 2) ^ 2

theorem linearAdvectionFlux_def (u : ℝ) : linearAdvectionFlux u = u := rfl
theorem burgersFlux_def (u : ℝ) : burgersFlux u = u ^ 2 / 2 := rfl
theorem buckleyLeverettFlux_def (u : ℝ) :
    buckleyLeverettFlux u = 4 * u ^ 2 / (4 * u ^ 2 + (1 - u) ^ 2) := rfl
theorem buckleyLeverettDeriv_def (u : ℝ) :
    buckleyLeverettDeriv u = 8 * u * (1 - u) / (4 * u ^ 2 + (1 - u) ^ 2) ^ 2 := rfl
@[simp, grind =] theorem buckleyLeverettFlux_zero : buckleyLeverettFlux 0 = 0 := by
  norm_num [buckleyLeverettFlux_def]
@[simp, grind =] theorem buckleyLeverettFlux_one : buckleyLeverettFlux 1 = 1 := by
  norm_num [buckleyLeverettFlux_def]

/-- Exact derivative $f'(u) = 1$ of `linearAdvectionFlux`. -/
theorem hasDerivAt_linearAdvectionFlux (u : ℝ) : HasDerivAt linearAdvectionFlux 1 u :=
  hasDerivAt_id u

/-- Exact derivative $f'(u) = u$ of `burgersFlux`. -/
theorem hasDerivAt_burgersFlux (u : ℝ) : HasDerivAt burgersFlux u u :=
  ((hasDerivAt_pow 2 u).div_const 2).congr_deriv (by ring)

/-- Uniform lower bound $4u^2 + (1 - u)^2 \ge 4 / 5$ for the Buckley–Leverett denominator. -/
theorem buckleyLeverett_denom_ge (u : ℝ) : 4 / 5 ≤ 4 * u ^ 2 + (1 - u) ^ 2 := by
  have hsq : 0 ≤ 5 * (u - 1 / 5) ^ 2 := by positivity
  have hid : 4 * u ^ 2 + (1 - u) ^ 2 - 4 / 5 = 5 * (u - 1 / 5) ^ 2 := by ring
  linarith

/-- Strict positivity $4u^2 + (1 - u)^2 > 0$ of the Buckley–Leverett denominator on $\mathbb{R}$. -/
theorem buckleyLeverett_denom_pos (u : ℝ) : 0 < 4 * u ^ 2 + (1 - u) ^ 2 :=
  lt_of_lt_of_le (by norm_num) (buckleyLeverett_denom_ge u)

/-- Exact differentiability of `buckleyLeverettFlux` with derivative `buckleyLeverettDeriv u`. -/
theorem hasDerivAt_buckleyLeverettFlux (u : ℝ) :
    HasDerivAt buckleyLeverettFlux (buckleyLeverettDeriv u) u := by
  have hnum : HasDerivAt (fun t : ℝ ↦ 4 * t ^ 2) (8 * u) u :=
    ((hasDerivAt_pow 2 u).const_mul 4).congr_deriv (by ring)
  have hden : HasDerivAt (fun t : ℝ ↦ 4 * t ^ 2 + (1 - t) ^ 2) (10 * u - 2) u := by
    refine ((hasDerivAt_cubic 0 5 (-2) 1 u).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ by ring)).congr_deriv (by ring)
  refine (hnum.div hden (ne_of_gt (buckleyLeverett_denom_pos u))).congr_deriv ?_
  rw [buckleyLeverettDeriv_def]; ring

@[simp, grind =] theorem deriv_buckleyLeverettFlux (u : ℝ) :
    deriv buckleyLeverettFlux u = buckleyLeverettDeriv u :=
  (hasDerivAt_buckleyLeverettFlux u).deriv

/-- Global derivative bound $|f'(u)| \le 3$ for `buckleyLeverettFlux` on $\mathbb{R}$. -/
theorem abs_buckleyLeverettDeriv_le_three (u : ℝ) : |buckleyLeverettDeriv u| ≤ 3 := by
  have hden2 : 0 < (4 * u ^ 2 + (1 - u) ^ 2) ^ 2 := sq_pos_of_pos (buckleyLeverett_denom_pos u)
  rw [buckleyLeverettDeriv_def, abs_div, abs_of_pos hden2, div_le_iff₀ hden2, abs_le]
  constructor
  · have hsos : 3 * (4 * u ^ 2 + (1 - u) ^ 2) ^ 2 + 8 * u * (1 - u) =
        3 * (5 * u ^ 2 - 2 * u) ^ 2 + 22 * (u - 1 / 11) ^ 2 + 31 / 11 := by ring
    have hpos : 0 ≤ 3 * (5 * u ^ 2 - 2 * u) ^ 2 + 22 * (u - 1 / 11) ^ 2 + 31 / 11 := by
      positivity
    linarith
  · have hsos : 3 * (4 * u ^ 2 + (1 - u) ^ 2) ^ 2 - 8 * u * (1 - u) =
        3 * (5 * u ^ 2 - 2 * u) ^ 2 + 38 * (u - 5 / 19) ^ 2 + 7 / 19 := by ring
    have hpos : 0 ≤ 3 * (5 * u ^ 2 - 2 * u) ^ 2 + 38 * (u - 5 / 19) ^ 2 + 7 / 19 := by
      positivity
    linarith

/-- Global Lipschitz continuity of `buckleyLeverettFlux` on $\mathbb{R}$ with constant $L = 3$. -/
theorem lipschitzWith_buckleyLeverettFlux : LipschitzWith 3 buckleyLeverettFlux := by
  apply lipschitzWith_of_nnNorm_deriv_le
    (fun u ↦ (hasDerivAt_buckleyLeverettFlux u).differentiableAt)
  intro u
  rw [deriv_buckleyLeverettFlux, ← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs]
  exact abs_buckleyLeverettDeriv_le_three u

/-- Global secant inequality $|f(v) - f(u)| \le 3|v - u|$ for `buckleyLeverettFlux`. -/
theorem abs_buckleyLeverettFlux_sub_le (u v : ℝ) :
    |buckleyLeverettFlux v - buckleyLeverettFlux u| ≤ 3 * |v - u| := by
  simpa [Real.dist_eq] using lipschitzWith_buckleyLeverettFlux.dist_le_mul v u

/-- Four-periodic rational cell-average profile $(1/100, 1/100, 99/100, 99/100)$ in $[0, 1]$. -/
noncomputable def blCounterAvg (k : ℤ) : ℝ := if k % 4 < 2 then 1 / 100 else 99 / 100

/-- Four-periodic rational interface point-value profile $(1/100, 1/100, 1/100, 99/100)$. -/
noncomputable def blCounterPt (k : ℤ) : ℝ := if k % 4 < 3 then 1 / 100 else 99 / 100

/-- Endpoint wave-speed sequence `endpointWaveSpeed buckleyLeverettDeriv` on `blCounterAvg`. -/
noncomputable def blCounterAlpha (k : ℤ) : ℝ :=
  endpointWaveSpeed buckleyLeverettDeriv (blCounterAvg (k - 1)) (blCounterAvg k)

/-- Clamped global blending sequence $\max(0, \eta_k)$ projecting `globalAvgBlendSeq` to $[0, 1]$.
-/
noncomputable def blCounterEtaClamped (k : ℤ) : ℝ :=
  max 0 (globalAvgBlendSeq 0 1 buckleyLeverettFlux blCounterAlpha blCounterAvg blCounterPt k)

theorem blCounterAvg_def (k : ℤ) :
    blCounterAvg k = if k % 4 < 2 then 1 / 100 else 99 / 100 := rfl
theorem blCounterPt_def (k : ℤ) :
    blCounterPt k = if k % 4 < 3 then 1 / 100 else 99 / 100 := rfl
theorem blCounterAlpha_def (k : ℤ) :
    blCounterAlpha k =
      endpointWaveSpeed buckleyLeverettDeriv (blCounterAvg (k - 1)) (blCounterAvg k) := rfl
theorem blCounterEtaClamped_def (k : ℤ) :
    blCounterEtaClamped k =
      max 0 (globalAvgBlendSeq 0 1 buckleyLeverettFlux blCounterAlpha blCounterAvg blCounterPt k) :=
  rfl

/-- Under `endpointWaveSpeed buckleyLeverettDeriv`, the Riemann intermediate state between $1/100$
and $99/100$ is strictly negative. -/
theorem buckleyLeverett_riemannIntermState_lt_zero :
    riemannIntermState buckleyLeverettFlux
        (endpointWaveSpeed buckleyLeverettDeriv (1 / 100) (99 / 100)) (1 / 100) (99 / 100) < 0 := by
  norm_num [riemannIntermState_def, endpointWaveSpeed_def, buckleyLeverettFlux_def,
    buckleyLeverettDeriv_def]

/-- Complete rational counterexample for non-convex Buckley–Leverett data on $[0, 1]$ at
$\lambda = 1 / 10$: all states lie in $[0, 1]$ and all positivity and CFL conditions hold, yet the
endpoint-wave-speed Riemann intermediate state at $k = 2$ and `blendedAvgStep` at $j = 1$ (both
unclamped and clamped into $[0, 1]$) are strictly negative. -/
theorem buckleyLeverett_endpointWaveSpeed_counterexample :
    (∀ k : ℤ, blCounterAvg k ∈ Set.Icc (0 : ℝ) 1 ∧ blCounterPt k ∈ Set.Icc (0 : ℝ) 1) ∧
    (∀ k : ℤ, 0 < blCounterAlpha k ∧ (1 / 10 : ℝ) * blCounterAlpha k ≤ 1 / 2 ∧
      (1 / 10 : ℝ) * (blCounterAlpha k + blCounterAlpha (k + 1)) < 1) ∧
    (3 : ℝ) * (1 / 10 : ℝ) ≤ 1 ∧
    riemannIntermState buckleyLeverettFlux (blCounterAlpha 2)
      (blCounterAvg 1) (blCounterAvg 2) ∉ Set.Icc (1 / 100 : ℝ) (99 / 100) ∧
    globalAvgBlendSeq 0 1 buckleyLeverettFlux blCounterAlpha blCounterAvg blCounterPt 2 < 0 ∧
    blendedAvgStep buckleyLeverettFlux (1 / 10) blCounterAlpha
      (globalAvgBlendSeq 0 1 buckleyLeverettFlux blCounterAlpha blCounterAvg blCounterPt)
      blCounterAvg blCounterPt 1 ∉ Set.Icc (0 : ℝ) 1 ∧
    (∀ k : ℤ, blCounterEtaClamped k ∈ Set.Icc (0 : ℝ) 1) ∧
    blendedAvgStep buckleyLeverettFlux (1 / 10) blCounterAlpha blCounterEtaClamped
      blCounterAvg blCounterPt 1 ∉ Set.Icc (0 : ℝ) 1 := by
  refine ⟨?_, ?_, by norm_num, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun k ↦ ⟨by rw [blCounterAvg_def]; split_ifs <;> constructor <;> norm_num,
      by rw [blCounterPt_def]; split_ifs <;> constructor <;> norm_num⟩
  · intro k
    have hpos : ∀ a b : ℝ, (a = 1 / 100 ∨ a = 99 / 100) → (b = 1 / 100 ∨ b = 99 / 100) →
        0 < endpointWaveSpeed buckleyLeverettDeriv a b ∧
          endpointWaveSpeed buckleyLeverettDeriv a b < 1 / 10 := by
      rintro a b (rfl | rfl) (rfl | rfl) <;>
        norm_num [endpointWaveSpeed_def, buckleyLeverettDeriv_def]
    have hval : ∀ m : ℤ, blCounterAvg m = 1 / 100 ∨ blCounterAvg m = 99 / 100 := fun m ↦ by
      rw [blCounterAvg_def]; split_ifs <;> simp
    obtain ⟨hk0, hk1⟩ := hpos _ _ (hval (k - 1)) (hval k)
    obtain ⟨_, hkp1⟩ := hpos _ _ (hval k) (hval (k + 1))
    rw [blCounterAlpha_def, blCounterAlpha_def, add_sub_cancel_right]
    exact ⟨hk0, by linarith, by linarith⟩
  · intro hmem
    have hlt : riemannIntermState buckleyLeverettFlux (blCounterAlpha 2)
        (blCounterAvg 1) (blCounterAvg 2) < 0 := by
      simpa [blCounterAlpha_def, blCounterAvg_def] using buckleyLeverett_riemannIntermState_lt_zero
    linarith [hmem.1]
  · norm_num [globalAvgBlendSeq_def, globalAvgBlendCoeff_def, blCounterAlpha_def, blCounterAvg_def,
      blCounterPt_def, riemannIntermState_def, fluxDiff_def, llfFlux_def, endpointWaveSpeed_def,
      buckleyLeverettFlux_def, buckleyLeverettDeriv_def]
  · intro hmem
    have hlt : blendedAvgStep buckleyLeverettFlux (1 / 10) blCounterAlpha
        (globalAvgBlendSeq 0 1 buckleyLeverettFlux blCounterAlpha blCounterAvg blCounterPt)
        blCounterAvg blCounterPt 1 < 0 := by
      norm_num [blendedAvgStep_def, blendedFlux_def, globalAvgBlendSeq_def, globalAvgBlendCoeff_def,
        blCounterAlpha_def, blCounterAvg_def, blCounterPt_def, riemannIntermState_def, fluxDiff_def,
        llfFlux_def, endpointWaveSpeed_def, buckleyLeverettFlux_def, buckleyLeverettDeriv_def]
    linarith [hmem.1]
  · intro k
    rw [blCounterEtaClamped_def, globalAvgBlendSeq_def, globalAvgBlendCoeff_def]
    refine ⟨le_max_left _ _, max_le zero_le_one ?_⟩
    split_ifs <;> [exact le_rfl; exact min_le_left _ _]
  · intro hmem
    have hlt : blendedAvgStep buckleyLeverettFlux (1 / 10) blCounterAlpha blCounterEtaClamped
        blCounterAvg blCounterPt 1 < 0 := by
      norm_num [blendedAvgStep_def, blendedFlux_def, blCounterEtaClamped_def, globalAvgBlendSeq_def,
        globalAvgBlendCoeff_def, blCounterAlpha_def, blCounterAvg_def, blCounterPt_def,
        riemannIntermState_def, fluxDiff_def, llfFlux_def, endpointWaveSpeed_def,
        buckleyLeverettFlux_def, buckleyLeverettDeriv_def]
    linarith [hmem.1]

end Papers.arxiv_2410_14292
