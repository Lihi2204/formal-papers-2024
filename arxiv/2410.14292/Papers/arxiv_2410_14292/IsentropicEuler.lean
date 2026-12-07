module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rémi Abgrall, Miaosen Jiao, Yongle Liu,
   Kailiang Wu, "Bound-preserving Point-Average-Moment PolynomiAl-interpreted (PAMPA) scheme:
   One-dimensional case", arXiv:2410.14292 (v4), https://arxiv.org/abs/2410.14292. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_14292.EulerModel

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact $\gamma = 3$ Isentropic Method-of-Characteristics Solution and Analytical Euler Benchmarks

Formalization of the exact $\gamma = 3$ isentropic method-of-characteristics solution of the
one-dimensional compressible Euler system together with the analytical near-vacuum, shock-sine,
and point-blast initial-value benchmark configurations from `arXiv:2410.14292v4` in Lean with
standard axioms:

1. **Exact $\gamma = 3$ isentropic method-of-characteristics solution**:
   Explicit characteristic density `isentropicCharDensity`, velocity `isentropicCharVelocity`, and
   conservative state `isentropicCharState` parameterized by an initial density profile $\rho_0$
   and backward acoustic characteristic feet $(x_1, x_2)$; initial-value recovery at $x_1 = x_2$;
   positivity and invariant-domain membership; acoustic characteristic eigenvalue decoupling
   (`eulerEigenvalues_isentropicCharState`); polynomial Riemann-invariant decoupling of the
   conserved state (`isentropicCharState_eq_riemann`) and Euler flux
   (`eulerFlux_isentropicCharState`); exact componentwise satisfaction of the 1D compressible Euler
   conservation law $\partial_t \mathbf{u} + \partial_x \mathbf{f}(\mathbf{u}) = \mathbf{0}$ along
   solutions of the implicit characteristic equations
   (`isentropicCharState_hasDerivAt_pde_of_eventually`, `isentropicCharState_hasDerivAt_pde`,
   `isentropicCharState_pde`); and an explicit closed-form non-constant solution witness at
   $t = 1 / 4 > 0$ (`isentropicCharState_affine_witness`).
2. **Analytical initial-value Euler benchmarks**:
   - Periodic $\gamma = 3$ near-vacuum isentropic profile (`isentropicBenchDensity`,
     `isentropicBenchInit`), $2$-periodicity, uniform positive lower bound $5 \times 10^{-6}$,
     invariant-domain membership, and exact trough density $5 \times 10^{-6}$ and pressure
     $1.25 \times 10^{-16}$ at $x = -1 / 2$.
   - Shu–Osher $\gamma = 7 / 5$ shock-sine interaction profile (`shuOsherInitState`) and global
     invariant-domain membership.
   - Sedov $\gamma = 7 / 5$ point-blast discrete cell-average and point-value initial data
     (`sedovInitAvg`, `sedovInitPt`) on the $N = 401$ mesh and global invariant-domain membership.

## Main declarations

- Exact $\gamma = 3$ isentropic characteristics: `isentropicCharDensity`,
  `isentropicCharVelocity`, `isentropicCharVelocity_eq`, `isentropicCharState`,
  `isentropicCharDensity_self`, `isentropicCharVelocity_self`, `isentropicCharState_self`,
  `isentropicCharDensity_pos`, `isentropicCharState_mem_eulerInvariantDomain`,
  `eulerSoundSpeed_isentropicCharState`, `eulerEigenvalues_isentropicCharState`,
  `isentropicCharState_eq_riemann`, `eulerFlux_isentropicCharState`,
  `isentropicCharState_hasDerivAt_pde_of_eventually`, `isentropicCharState_hasDerivAt_pde`,
  `isentropicCharState_pde`, `isentropicCharState_affine_witness`.
- Analytical benchmarks: `isentropicBenchDensity`, `isentropicBenchInit`,
  `isentropicBenchDensity_periodic`, `isentropicBenchInit_periodic`, `isentropicBenchDensity_ge`,
  `isentropicBenchInit_mem_eulerInvariantDomain`, `isentropicBenchDensity_neg_half`,
  `eulerPressure_isentropicBenchInit_neg_half`, `shuOsherInitState`,
  `shuOsherInitState_mem_eulerInvariantDomain`, `sedovInitPt`, `sedovInitAvg`,
  `sedovInit_mem_eulerInvariantDomain`.

## Source correspondence

- Subsection 4.2, Example 4 (`lines 727–743` of `PAMPA_blending.tex`, `arXiv:2410.14292v4`):
  `isentropicCharDensity`, `isentropicCharVelocity`, `isentropicCharState`,
  `isentropicCharState_eq_riemann`, `eulerFlux_isentropicCharState`,
  `isentropicCharState_hasDerivAt_pde_of_eventually`, `isentropicCharState_pde`,
  `isentropicCharState_affine_witness`, `isentropicBenchDensity`, `isentropicBenchInit`,
  `isentropicBenchDensity_neg_half`, `eulerPressure_isentropicBenchInit_neg_half`.
- Subsection 4.2, Example 6 (`lines 797–806` of `PAMPA_blending.tex`, `arXiv:2410.14292v4`):
  `shuOsherInitState`, `shuOsherInitState_mem_eulerInvariantDomain`.
- Subsection 4.2, Example 9 (`lines 871–880` of `PAMPA_blending.tex`, `arXiv:2410.14292v4`):
  `sedovInitPt`, `sedovInitAvg`, `sedovInit_mem_eulerInvariantDomain`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2410_14292

/-! ### 1. Exact $\gamma = 3$ Isentropic Method-of-Characteristics Solution -/

/-- Exact $\gamma = 3$ isentropic method-of-characteristics density
$\rho = (\rho_0(x_1) + \rho_0(x_2)) / 2$ determined by an initial density profile $\rho_0$ and
backward characteristic feet $(x_1, x_2)$. -/
noncomputable def isentropicCharDensity (ρ₀ : ℝ → ℝ) (x₁ x₂ : ℝ) : ℝ :=
  (ρ₀ x₁ + ρ₀ x₂) / 2

/-- Unfolding equation for `isentropicCharDensity`. -/
theorem isentropicCharDensity_def (ρ₀ : ℝ → ℝ) (x₁ x₂ : ℝ) :
    isentropicCharDensity ρ₀ x₁ x₂ = (ρ₀ x₁ + ρ₀ x₂) / 2 := rfl

/-- Exact $\gamma = 3$ isentropic method-of-characteristics velocity
$v = \sqrt{3}(\rho - \rho_0(x_1))$ determined by an initial density profile $\rho_0$ and backward
characteristic feet $(x_1, x_2)$. -/
noncomputable def isentropicCharVelocity (ρ₀ : ℝ → ℝ) (x₁ x₂ : ℝ) : ℝ :=
  Real.sqrt 3 * (isentropicCharDensity ρ₀ x₁ x₂ - ρ₀ x₁)

/-- Unfolding equation for `isentropicCharVelocity`. -/
theorem isentropicCharVelocity_def (ρ₀ : ℝ → ℝ) (x₁ x₂ : ℝ) :
    isentropicCharVelocity ρ₀ x₁ x₂ =
      Real.sqrt 3 * (isentropicCharDensity ρ₀ x₁ x₂ - ρ₀ x₁) := rfl

/-- Symmetric difference formula $v = \frac{\sqrt{3}}{2}(\rho_0(x_2) - \rho_0(x_1))$ for
`isentropicCharVelocity`. -/
theorem isentropicCharVelocity_eq (ρ₀ : ℝ → ℝ) (x₁ x₂ : ℝ) :
    isentropicCharVelocity ρ₀ x₁ x₂ = (Real.sqrt 3 / 2) * (ρ₀ x₂ - ρ₀ x₁) := by
  rw [isentropicCharVelocity_def, isentropicCharDensity_def]
  ring

/-- Conservative 1D Euler state $(\rho, \rho v, \rho^3 / 2 + \rho v^2 / 2)^T$ associated with the
exact $\gamma = 3$ isentropic characteristic state for pressure law $p = \rho^3$. -/
noncomputable def isentropicCharState (ρ₀ : ℝ → ℝ) (x₁ x₂ : ℝ) : Fin 3 → ℝ :=
  eulerStateOfPrimitive 3 (isentropicCharDensity ρ₀ x₁ x₂)
    (isentropicCharVelocity ρ₀ x₁ x₂) (isentropicCharDensity ρ₀ x₁ x₂ ^ 3)

/-- Unfolding equation for `isentropicCharState`. -/
theorem isentropicCharState_def (ρ₀ : ℝ → ℝ) (x₁ x₂ : ℝ) :
    isentropicCharState ρ₀ x₁ x₂ =
      eulerStateOfPrimitive 3 (isentropicCharDensity ρ₀ x₁ x₂)
        (isentropicCharVelocity ρ₀ x₁ x₂) (isentropicCharDensity ρ₀ x₁ x₂ ^ 3) := rfl

/-- At coincident characteristic feet $x_1 = x_2 = x$ (corresponding to $t = 0$),
`isentropicCharDensity` recovers $\rho_0(x)$. -/
@[simp, grind =]
theorem isentropicCharDensity_self (ρ₀ : ℝ → ℝ) (x : ℝ) :
    isentropicCharDensity ρ₀ x x = ρ₀ x := by
  rw [isentropicCharDensity_def]
  ring

/-- At coincident characteristic feet $x_1 = x_2 = x$ (corresponding to $t = 0$),
`isentropicCharVelocity` vanishes. -/
@[simp, grind =]
theorem isentropicCharVelocity_self (ρ₀ : ℝ → ℝ) (x : ℝ) :
    isentropicCharVelocity ρ₀ x x = 0 := by
  rw [isentropicCharVelocity_eq]
  ring

/-- At coincident characteristic feet $x_1 = x_2 = x$ (corresponding to $t = 0$),
`isentropicCharState` recovers the stationary isentropic state with density $\rho_0(x)$ and
pressure $\rho_0(x)^3$. -/
@[simp, grind =]
theorem isentropicCharState_self (ρ₀ : ℝ → ℝ) (x : ℝ) :
    isentropicCharState ρ₀ x x = eulerStateOfPrimitive 3 (ρ₀ x) 0 (ρ₀ x ^ 3) := by
  rw [isentropicCharState_def, isentropicCharDensity_self, isentropicCharVelocity_self]

/-- Strict positivity of `isentropicCharDensity` when $\rho_0(x_1) > 0$ and $\rho_0(x_2) > 0$. -/
theorem isentropicCharDensity_pos {ρ₀ : ℝ → ℝ} {x₁ x₂ : ℝ}
    (h₁ : 0 < ρ₀ x₁) (h₂ : 0 < ρ₀ x₂) :
    0 < isentropicCharDensity ρ₀ x₁ x₂ := by
  rw [isentropicCharDensity_def]
  linarith

/-- Whenever $\rho_0(x_1) > 0$ and $\rho_0(x_2) > 0$, `isentropicCharState` belongs to the physical
invariant domain `eulerInvariantDomain`. -/
theorem isentropicCharState_mem_eulerInvariantDomain {ρ₀ : ℝ → ℝ} {x₁ x₂ : ℝ}
    (h₁ : 0 < ρ₀ x₁) (h₂ : 0 < ρ₀ x₂) :
    isentropicCharState ρ₀ x₁ x₂ ∈ eulerInvariantDomain := by
  have hρ : 0 < isentropicCharDensity ρ₀ x₁ x₂ := isentropicCharDensity_pos h₁ h₂
  rw [isentropicCharState_def]
  exact eulerStateOfPrimitive_mem_eulerInvariantDomain (by norm_num) hρ (pow_pos hρ 3)
    (isentropicCharVelocity ρ₀ x₁ x₂)

/-- Sound speed $c = \sqrt{3}\,\rho$ on the $\gamma = 3$ isentropic state when
$\rho_0(x_1) > 0$ and $\rho_0(x_2) > 0$. -/
theorem eulerSoundSpeed_isentropicCharState {ρ₀ : ℝ → ℝ} {x₁ x₂ : ℝ}
    (h₁ : 0 < ρ₀ x₁) (h₂ : 0 < ρ₀ x₂) :
    eulerSoundSpeed 3 (isentropicCharState ρ₀ x₁ x₂) =
      Real.sqrt 3 * isentropicCharDensity ρ₀ x₁ x₂ := by
  have hρ : 0 < isentropicCharDensity ρ₀ x₁ x₂ := isentropicCharDensity_pos h₁ h₂
  have hu0 : isentropicCharState ρ₀ x₁ x₂ 0 = isentropicCharDensity ρ₀ x₁ x₂ := rfl
  have hp : eulerPressure 3 (isentropicCharState ρ₀ x₁ x₂) =
      isentropicCharDensity ρ₀ x₁ x₂ ^ 3 := by
    rw [isentropicCharState_def]
    exact eulerPressure_eulerStateOfPrimitive (by norm_num) hρ.ne' _ _
  rw [eulerSoundSpeed_def, hp, hu0]
  have hdiv : 3 * isentropicCharDensity ρ₀ x₁ x₂ ^ 3 / isentropicCharDensity ρ₀ x₁ x₂ =
      3 * isentropicCharDensity ρ₀ x₁ x₂ ^ 2 := by
    have hne : isentropicCharDensity ρ₀ x₁ x₂ ≠ 0 := hρ.ne'
    field_simp
  rw [hdiv, Real.sqrt_mul (by norm_num), Real.sqrt_sq hρ.le]

/-- Acoustic characteristic eigenvalue decoupling for $\gamma = 3$ isentropic flow: the backward
and forward acoustic speeds are $v - c = -\sqrt{3}\,\rho_0(x_1)$ and
$v + c = \sqrt{3}\,\rho_0(x_2)$. -/
theorem eulerEigenvalues_isentropicCharState {ρ₀ : ℝ → ℝ} {x₁ x₂ : ℝ}
    (h₁ : 0 < ρ₀ x₁) (h₂ : 0 < ρ₀ x₂) :
    eulerEigenvalues 3 (isentropicCharState ρ₀ x₁ x₂) =
      ![-Real.sqrt 3 * ρ₀ x₁, isentropicCharVelocity ρ₀ x₁ x₂, Real.sqrt 3 * ρ₀ x₂] := by
  have hρ : 0 < isentropicCharDensity ρ₀ x₁ x₂ := isentropicCharDensity_pos h₁ h₂
  have hv : eulerVelocity (isentropicCharState ρ₀ x₁ x₂) = isentropicCharVelocity ρ₀ x₁ x₂ := by
    rw [isentropicCharState_def]
    exact eulerVelocity_eulerStateOfPrimitive 3 hρ.ne' _ _
  rw [eulerEigenvalues_def, hv, eulerSoundSpeed_isentropicCharState h₁ h₂,
    isentropicCharVelocity_eq, isentropicCharDensity_def]
  ext i
  fin_cases i
  · change Real.sqrt 3 / 2 * (ρ₀ x₂ - ρ₀ x₁) - Real.sqrt 3 * ((ρ₀ x₁ + ρ₀ x₂) / 2) =
      -Real.sqrt 3 * ρ₀ x₁
    ring
  · rfl
  · change Real.sqrt 3 / 2 * (ρ₀ x₂ - ρ₀ x₁) + Real.sqrt 3 * ((ρ₀ x₁ + ρ₀ x₂) / 2) =
      Real.sqrt 3 * ρ₀ x₂
    ring

/-- Polynomial Riemann-invariant decoupling of `isentropicCharState` into pure functions of
$w_1 = \rho_0(x_1)$ and $w_2 = \rho_0(x_2)$:
$$\mathbf{u} = \left(\frac{w_1 + w_2}{2},\; \frac{\sqrt{3}}{4}(w_2^2 - w_1^2),\;
  \frac{w_1^3 + w_2^3}{4}\right)^T.$$ -/
theorem isentropicCharState_eq_riemann (ρ₀ : ℝ → ℝ) (x₁ x₂ : ℝ) :
    isentropicCharState ρ₀ x₁ x₂ =
      ![(ρ₀ x₁ + ρ₀ x₂) / 2,
        (Real.sqrt 3 / 4) * (ρ₀ x₂ ^ 2 - ρ₀ x₁ ^ 2),
        (ρ₀ x₁ ^ 3 + ρ₀ x₂ ^ 3) / 4] := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [isentropicCharState_def, eulerStateOfPrimitive_def, isentropicCharVelocity_eq,
    isentropicCharDensity_def]
  ext i
  fin_cases i
  · rfl
  · change (ρ₀ x₁ + ρ₀ x₂) / 2 * (Real.sqrt 3 / 2 * (ρ₀ x₂ - ρ₀ x₁)) =
      Real.sqrt 3 / 4 * (ρ₀ x₂ ^ 2 - ρ₀ x₁ ^ 2)
    ring
  · change ((ρ₀ x₁ + ρ₀ x₂) / 2) ^ 3 / (3 - 1) +
        (ρ₀ x₁ + ρ₀ x₂) / 2 * (Real.sqrt 3 / 2 * (ρ₀ x₂ - ρ₀ x₁)) ^ 2 / 2 =
      (ρ₀ x₁ ^ 3 + ρ₀ x₂ ^ 3) / 4
    calc
      ((ρ₀ x₁ + ρ₀ x₂) / 2) ^ 3 / (3 - 1) +
          (ρ₀ x₁ + ρ₀ x₂) / 2 * (Real.sqrt 3 / 2 * (ρ₀ x₂ - ρ₀ x₁)) ^ 2 / 2
        = ((ρ₀ x₁ + ρ₀ x₂) / 2) ^ 3 / 2 +
            (ρ₀ x₁ + ρ₀ x₂) / 2 * (Real.sqrt 3 ^ 2 / 4 * (ρ₀ x₂ - ρ₀ x₁) ^ 2) / 2 := by ring
      _ = (ρ₀ x₁ ^ 3 + ρ₀ x₂ ^ 3) / 4 := by rw [hsq3]; ring

/-- Polynomial Riemann-invariant decoupling of the $\gamma = 3$ Euler flux on `isentropicCharState`
when $\rho_0(x_1) + \rho_0(x_2) \neq 0$:
$$\mathbf{f}(\mathbf{u}) = \left(\frac{\sqrt{3}}{4}(w_2^2 - w_1^2),\;
  \frac{w_1^3 + w_2^3}{2},\; \frac{3\sqrt{3}}{16}(w_2^4 - w_1^4)\right)^T.$$ -/
theorem eulerFlux_isentropicCharState {ρ₀ : ℝ → ℝ} {x₁ x₂ : ℝ}
    (hρ : ρ₀ x₁ + ρ₀ x₂ ≠ 0) :
    eulerFlux 3 (isentropicCharState ρ₀ x₁ x₂) =
      ![(Real.sqrt 3 / 4) * (ρ₀ x₂ ^ 2 - ρ₀ x₁ ^ 2),
        (ρ₀ x₁ ^ 3 + ρ₀ x₂ ^ 3) / 2,
        (3 * Real.sqrt 3 / 16) * (ρ₀ x₂ ^ 4 - ρ₀ x₁ ^ 4)] := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hdens_ne : isentropicCharDensity ρ₀ x₁ x₂ ≠ 0 := by
    rw [isentropicCharDensity_def]
    exact div_ne_zero hρ (by norm_num)
  have hp : eulerPressure 3 (isentropicCharState ρ₀ x₁ x₂) = ((ρ₀ x₁ + ρ₀ x₂) / 2) ^ 3 := by
    rw [isentropicCharState_def, eulerPressure_eulerStateOfPrimitive (by norm_num) hdens_ne,
      isentropicCharDensity_def]
  have hu := isentropicCharState_eq_riemann ρ₀ x₁ x₂
  rw [eulerFlux_def, hp, hu]
  ext i
  fin_cases i
  · rfl
  · change (Real.sqrt 3 / 4 * (ρ₀ x₂ ^ 2 - ρ₀ x₁ ^ 2)) ^ 2 / ((ρ₀ x₁ + ρ₀ x₂) / 2) +
        ((ρ₀ x₁ + ρ₀ x₂) / 2) ^ 3 = (ρ₀ x₁ ^ 3 + ρ₀ x₂ ^ 3) / 2
    have hnum : (Real.sqrt 3 / 4 * (ρ₀ x₂ ^ 2 - ρ₀ x₁ ^ 2)) ^ 2 =
        (3 / 16) * (ρ₀ x₂ ^ 2 - ρ₀ x₁ ^ 2) ^ 2 := by
      calc
        (Real.sqrt 3 / 4 * (ρ₀ x₂ ^ 2 - ρ₀ x₁ ^ 2)) ^ 2
          = Real.sqrt 3 ^ 2 / 16 * (ρ₀ x₂ ^ 2 - ρ₀ x₁ ^ 2) ^ 2 := by ring
        _ = (3 / 16) * (ρ₀ x₂ ^ 2 - ρ₀ x₁ ^ 2) ^ 2 := by rw [hsq3]
    rw [hnum]
    field_simp [hρ]
    ring
  · change Real.sqrt 3 / 4 * (ρ₀ x₂ ^ 2 - ρ₀ x₁ ^ 2) *
        ((ρ₀ x₁ ^ 3 + ρ₀ x₂ ^ 3) / 4 + ((ρ₀ x₁ + ρ₀ x₂) / 2) ^ 3) / ((ρ₀ x₁ + ρ₀ x₂) / 2) =
      3 * Real.sqrt 3 / 16 * (ρ₀ x₂ ^ 4 - ρ₀ x₁ ^ 4)
    field_simp [hρ]
    ring

/-- Local filter form of the exact 1D Euler conservation theorem for the $\gamma = 3$ isentropic
method-of-characteristics state: if $x_1(x', t')$ and $x_2(x', t')$ are differentiable at $(x, t)$
in each coordinate and satisfy the characteristic equations
$x' + \sqrt{3}\,\rho_0(x_1(x', t'))\,t' - x_1(x', t') = 0$ and
$x' - \sqrt{3}\,\rho_0(x_2(x', t'))\,t' - x_2(x', t') = 0$ eventually along the spatial and
temporal slices through $(x, t)$, with $\rho_0(x_1(x, t)) > 0$ and $\rho_0(x_2(x, t)) > 0$, then
$\mathbf{u}(x, t) \in \mathcal{D}$ and each conserved component $i \in \{0, 1, 2\}$ satisfies
$\partial_t u_i(x, t) + \partial_x f_i(\mathbf{u}(x, t)) = 0$. -/
theorem isentropicCharState_hasDerivAt_pde_of_eventually
    {ρ₀ : ℝ → ℝ} {x₁ x₂ : ℝ → ℝ → ℝ} {x t dρ₁ dρ₂ dx₁ dt₁ dx₂ dt₂ : ℝ}
    (hρ₁_pos : 0 < ρ₀ (x₁ x t)) (hρ₂_pos : 0 < ρ₀ (x₂ x t))
    (hdρ₁ : HasDerivAt ρ₀ dρ₁ (x₁ x t)) (hdρ₂ : HasDerivAt ρ₀ dρ₂ (x₂ x t))
    (hdx₁ : HasDerivAt (fun x' ↦ x₁ x' t) dx₁ x)
    (hdt₁ : HasDerivAt (fun t' ↦ x₁ x t') dt₁ t)
    (hdx₂ : HasDerivAt (fun x' ↦ x₂ x' t) dx₂ x)
    (hdt₂ : HasDerivAt (fun t' ↦ x₂ x t') dt₂ t)
    (hchar₁_x : ∀ᶠ x' in nhds x, x' + Real.sqrt 3 * ρ₀ (x₁ x' t) * t - x₁ x' t = 0)
    (hchar₁_t : ∀ᶠ t' in nhds t, x + Real.sqrt 3 * ρ₀ (x₁ x t') * t' - x₁ x t' = 0)
    (hchar₂_x : ∀ᶠ x' in nhds x, x' - Real.sqrt 3 * ρ₀ (x₂ x' t) * t - x₂ x' t = 0)
    (hchar₂_t : ∀ᶠ t' in nhds t, x - Real.sqrt 3 * ρ₀ (x₂ x t') * t' - x₂ x t' = 0) :
    let u := fun x' t' ↦ isentropicCharState ρ₀ (x₁ x' t') (x₂ x' t')
    u x t ∈ eulerInvariantDomain ∧
      ∀ i : Fin 3, ∃ du_t df_x : ℝ,
        HasDerivAt (fun t' ↦ u x t' i) du_t t ∧
          HasDerivAt (fun x' ↦ eulerFlux 3 (u x' t) i) df_x x ∧
          du_t + df_x = 0 ∧
          deriv (fun t' ↦ u x t' i) t + deriv (fun x' ↦ eulerFlux 3 (u x' t) i) x = 0 := by
  intro u
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hw₁_x : HasDerivAt (fun x' ↦ ρ₀ (x₁ x' t)) (dρ₁ * dx₁) x := hdρ₁.comp x hdx₁
  have hw₁_t : HasDerivAt (fun t' ↦ ρ₀ (x₁ x t')) (dρ₁ * dt₁) t := hdρ₁.comp t hdt₁
  have hw₂_x : HasDerivAt (fun x' ↦ ρ₀ (x₂ x' t)) (dρ₂ * dx₂) x := hdρ₂.comp x hdx₂
  have hw₂_t : HasDerivAt (fun t' ↦ ρ₀ (x₂ x t')) (dρ₂ * dt₂) t := hdρ₂.comp t hdt₂
  have heq₁_x : 1 + Real.sqrt 3 * (dρ₁ * dx₁) * t - dx₁ = 0 := by
    have h₁ :=
      (((hasDerivAt_id x).add ((hw₁_x.const_mul (Real.sqrt 3)).mul_const t)).sub hdx₁)
    have h₀ := (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hchar₁_x
    exact h₁.unique h₀
  have heq₁_t :
      0 + (Real.sqrt 3 * (dρ₁ * dt₁) * t + Real.sqrt 3 * ρ₀ (x₁ x t) * 1) - dt₁ = 0 := by
    have h₁ :=
      (((hasDerivAt_const t x).add
        ((hw₁_t.const_mul (Real.sqrt 3)).mul (hasDerivAt_id t))).sub hdt₁)
    have h₀ := (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hchar₁_t
    exact h₁.unique h₀
  have hrel₁ : dt₁ = Real.sqrt 3 * ρ₀ (x₁ x t) * dx₁ := by
    calc
      dt₁ = Real.sqrt 3 * ρ₀ (x₁ x t) * dx₁ +
          dt₁ * (1 + Real.sqrt 3 * (dρ₁ * dx₁) * t - dx₁) -
          dx₁ * (0 + (Real.sqrt 3 * (dρ₁ * dt₁) * t + Real.sqrt 3 * ρ₀ (x₁ x t) * 1) - dt₁) := by
        ring
      _ = Real.sqrt 3 * ρ₀ (x₁ x t) * dx₁ := by rw [heq₁_x, heq₁_t]; ring
  have heq₂_x : 1 - Real.sqrt 3 * (dρ₂ * dx₂) * t - dx₂ = 0 := by
    have h₂ :=
      (((hasDerivAt_id x).sub ((hw₂_x.const_mul (Real.sqrt 3)).mul_const t)).sub hdx₂)
    have h₀ := (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hchar₂_x
    exact h₂.unique h₀
  have heq₂_t :
      0 - (Real.sqrt 3 * (dρ₂ * dt₂) * t + Real.sqrt 3 * ρ₀ (x₂ x t) * 1) - dt₂ = 0 := by
    have h₂ :=
      (((hasDerivAt_const t x).sub
        ((hw₂_t.const_mul (Real.sqrt 3)).mul (hasDerivAt_id t))).sub hdt₂)
    have h₀ := (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hchar₂_t
    exact h₂.unique h₀
  have hrel₂ : dt₂ = -Real.sqrt 3 * ρ₀ (x₂ x t) * dx₂ := by
    calc
      dt₂ = -Real.sqrt 3 * ρ₀ (x₂ x t) * dx₂ +
          dt₂ * (1 - Real.sqrt 3 * (dρ₂ * dx₂) * t - dx₂) -
          dx₂ * (0 - (Real.sqrt 3 * (dρ₂ * dt₂) * t + Real.sqrt 3 * ρ₀ (x₂ x t) * 1) - dt₂) := by
        ring
      _ = -Real.sqrt 3 * ρ₀ (x₂ x t) * dx₂ := by rw [heq₂_x, heq₂_t]; ring
  have hsum_ne : ∀ᶠ x' in nhds x, ρ₀ (x₁ x' t) + ρ₀ (x₂ x' t) ≠ 0 :=
    (hw₁_x.continuousAt.add hw₂_x.continuousAt).eventually_ne
      (by change ρ₀ (x₁ x t) + ρ₀ (x₂ x t) ≠ 0; linarith)
  refine ⟨isentropicCharState_mem_eulerInvariantDomain hρ₁_pos hρ₂_pos, fun i ↦ ?_⟩
  fin_cases i
  · have hdu : HasDerivAt (fun t' ↦ u x t' 0) ((dρ₁ * dt₁ + dρ₂ * dt₂) / 2) t := by
      have hfun : (fun t' ↦ u x t' 0) = fun t' ↦ (ρ₀ (x₁ x t') + ρ₀ (x₂ x t')) / 2 := by
        ext t'
        change isentropicCharState ρ₀ (x₁ x t') (x₂ x t') 0 = _
        rw [isentropicCharState_eq_riemann]
        rfl
      rw [hfun]
      exact (hw₁_t.add hw₂_t).div_const 2
    have hdf : HasDerivAt (fun x' ↦ eulerFlux 3 (u x' t) 0)
        ((Real.sqrt 3 / 4) *
          (2 * ρ₀ (x₂ x t) ^ 1 * (dρ₂ * dx₂) - 2 * ρ₀ (x₁ x t) ^ 1 * (dρ₁ * dx₁))) x := by
      have hpoly : HasDerivAt
          (fun x' ↦ (Real.sqrt 3 / 4) * (ρ₀ (x₂ x' t) ^ 2 - ρ₀ (x₁ x' t) ^ 2))
          ((Real.sqrt 3 / 4) *
            (2 * ρ₀ (x₂ x t) ^ 1 * (dρ₂ * dx₂) - 2 * ρ₀ (x₁ x t) ^ 1 * (dρ₁ * dx₁))) x := by
        simpa [Nat.cast_ofNat] using
          (((hw₂_x.pow 2).sub (hw₁_x.pow 2)).const_mul (Real.sqrt 3 / 4))
      refine hpoly.congr_of_eventuallyEq (hsum_ne.mono fun x' hx' ↦ ?_)
      change eulerFlux 3 (isentropicCharState ρ₀ (x₁ x' t) (x₂ x' t)) 0 = _
      rw [eulerFlux_isentropicCharState hx']
      rfl
    have hsum : (dρ₁ * dt₁ + dρ₂ * dt₂) / 2 +
        (Real.sqrt 3 / 4) *
          (2 * ρ₀ (x₂ x t) ^ 1 * (dρ₂ * dx₂) - 2 * ρ₀ (x₁ x t) ^ 1 * (dρ₁ * dx₁)) = 0 := by
      rw [hrel₁, hrel₂]
      ring
    have hd_eq : deriv (fun t' ↦ u x t' 0) t +
        deriv (fun x' ↦ eulerFlux 3 (u x' t) 0) x = 0 := by
      rw [hdu.deriv, hdf.deriv, hsum]
    exact ⟨_, _, hdu, hdf, hsum, hd_eq⟩
  · have hdu : HasDerivAt (fun t' ↦ u x t' 1)
        ((Real.sqrt 3 / 4) *
          (2 * ρ₀ (x₂ x t) ^ 1 * (dρ₂ * dt₂) - 2 * ρ₀ (x₁ x t) ^ 1 * (dρ₁ * dt₁))) t := by
      have hfun : (fun t' ↦ u x t' 1) =
          fun t' ↦ (Real.sqrt 3 / 4) * (ρ₀ (x₂ x t') ^ 2 - ρ₀ (x₁ x t') ^ 2) := by
        ext t'
        change isentropicCharState ρ₀ (x₁ x t') (x₂ x t') 1 = _
        rw [isentropicCharState_eq_riemann]
        rfl
      rw [hfun]
      simpa [Nat.cast_ofNat] using
        (((hw₂_t.pow 2).sub (hw₁_t.pow 2)).const_mul (Real.sqrt 3 / 4))
    have hdf : HasDerivAt (fun x' ↦ eulerFlux 3 (u x' t) 1)
        ((3 * ρ₀ (x₁ x t) ^ 2 * (dρ₁ * dx₁) + 3 * ρ₀ (x₂ x t) ^ 2 * (dρ₂ * dx₂)) / 2) x := by
      have hpoly : HasDerivAt (fun x' ↦ (ρ₀ (x₁ x' t) ^ 3 + ρ₀ (x₂ x' t) ^ 3) / 2)
          ((3 * ρ₀ (x₁ x t) ^ 2 * (dρ₁ * dx₁) + 3 * ρ₀ (x₂ x t) ^ 2 * (dρ₂ * dx₂)) / 2) x := by
        simpa [Nat.cast_ofNat] using (((hw₁_x.pow 3).add (hw₂_x.pow 3)).div_const 2)
      refine hpoly.congr_of_eventuallyEq (hsum_ne.mono fun x' hx' ↦ ?_)
      change eulerFlux 3 (isentropicCharState ρ₀ (x₁ x' t) (x₂ x' t)) 1 = _
      rw [eulerFlux_isentropicCharState hx']
      rfl
    have hsum : (Real.sqrt 3 / 4) *
          (2 * ρ₀ (x₂ x t) ^ 1 * (dρ₂ * dt₂) - 2 * ρ₀ (x₁ x t) ^ 1 * (dρ₁ * dt₁)) +
        (3 * ρ₀ (x₁ x t) ^ 2 * (dρ₁ * dx₁) + 3 * ρ₀ (x₂ x t) ^ 2 * (dρ₂ * dx₂)) / 2 = 0 := by
      rw [hrel₁, hrel₂]
      calc
        (Real.sqrt 3 / 4) *
              (2 * ρ₀ (x₂ x t) ^ 1 * (dρ₂ * (-Real.sqrt 3 * ρ₀ (x₂ x t) * dx₂)) -
                2 * ρ₀ (x₁ x t) ^ 1 * (dρ₁ * (Real.sqrt 3 * ρ₀ (x₁ x t) * dx₁))) +
            (3 * ρ₀ (x₁ x t) ^ 2 * (dρ₁ * dx₁) + 3 * ρ₀ (x₂ x t) ^ 2 * (dρ₂ * dx₂)) / 2
          = -(Real.sqrt 3 ^ 2 / 2) *
              (ρ₀ (x₁ x t) ^ 2 * dρ₁ * dx₁ + ρ₀ (x₂ x t) ^ 2 * dρ₂ * dx₂) +
            (3 * ρ₀ (x₁ x t) ^ 2 * (dρ₁ * dx₁) + 3 * ρ₀ (x₂ x t) ^ 2 * (dρ₂ * dx₂)) / 2 := by
          ring
        _ = 0 := by rw [hsq3]; ring
    have hd_eq : deriv (fun t' ↦ u x t' 1) t +
        deriv (fun x' ↦ eulerFlux 3 (u x' t) 1) x = 0 := by
      rw [hdu.deriv, hdf.deriv, hsum]
    exact ⟨_, _, hdu, hdf, hsum, hd_eq⟩
  · have hdu : HasDerivAt (fun t' ↦ u x t' 2)
        ((3 * ρ₀ (x₁ x t) ^ 2 * (dρ₁ * dt₁) + 3 * ρ₀ (x₂ x t) ^ 2 * (dρ₂ * dt₂)) / 4) t := by
      have hfun : (fun t' ↦ u x t' 2) =
          fun t' ↦ (ρ₀ (x₁ x t') ^ 3 + ρ₀ (x₂ x t') ^ 3) / 4 := by
        ext t'
        change isentropicCharState ρ₀ (x₁ x t') (x₂ x t') 2 = _
        rw [isentropicCharState_eq_riemann]
        rfl
      rw [hfun]
      simpa [Nat.cast_ofNat] using (((hw₁_t.pow 3).add (hw₂_t.pow 3)).div_const 4)
    have hdf : HasDerivAt (fun x' ↦ eulerFlux 3 (u x' t) 2)
        ((3 * Real.sqrt 3 / 16) *
          (4 * ρ₀ (x₂ x t) ^ 3 * (dρ₂ * dx₂) - 4 * ρ₀ (x₁ x t) ^ 3 * (dρ₁ * dx₁))) x := by
      have hpoly : HasDerivAt
          (fun x' ↦ (3 * Real.sqrt 3 / 16) * (ρ₀ (x₂ x' t) ^ 4 - ρ₀ (x₁ x' t) ^ 4))
          ((3 * Real.sqrt 3 / 16) *
            (4 * ρ₀ (x₂ x t) ^ 3 * (dρ₂ * dx₂) - 4 * ρ₀ (x₁ x t) ^ 3 * (dρ₁ * dx₁))) x := by
        simpa [Nat.cast_ofNat] using
          (((hw₂_x.pow 4).sub (hw₁_x.pow 4)).const_mul (3 * Real.sqrt 3 / 16))
      refine hpoly.congr_of_eventuallyEq (hsum_ne.mono fun x' hx' ↦ ?_)
      change eulerFlux 3 (isentropicCharState ρ₀ (x₁ x' t) (x₂ x' t)) 2 = _
      rw [eulerFlux_isentropicCharState hx']
      rfl
    have hsum : (3 * ρ₀ (x₁ x t) ^ 2 * (dρ₁ * dt₁) + 3 * ρ₀ (x₂ x t) ^ 2 * (dρ₂ * dt₂)) / 4 +
        (3 * Real.sqrt 3 / 16) *
          (4 * ρ₀ (x₂ x t) ^ 3 * (dρ₂ * dx₂) - 4 * ρ₀ (x₁ x t) ^ 3 * (dρ₁ * dx₁)) = 0 := by
      rw [hrel₁, hrel₂]
      ring
    have hd_eq : deriv (fun t' ↦ u x t' 2) t +
        deriv (fun x' ↦ eulerFlux 3 (u x' t) 2) x = 0 := by
      rw [hdu.deriv, hdf.deriv, hsum]
    exact ⟨_, _, hdu, hdf, hsum, hd_eq⟩

/-- Global `HasDerivAt` form of the exact 1D Euler conservation theorem for the $\gamma = 3$
isentropic method-of-characteristics solution when the characteristic equations hold globally. -/
theorem isentropicCharState_hasDerivAt_pde
    {ρ₀ : ℝ → ℝ} {x₁ x₂ : ℝ → ℝ → ℝ} {x t dρ₁ dρ₂ dx₁ dt₁ dx₂ dt₂ : ℝ}
    (hρ₁_pos : 0 < ρ₀ (x₁ x t)) (hρ₂_pos : 0 < ρ₀ (x₂ x t))
    (hdρ₁ : HasDerivAt ρ₀ dρ₁ (x₁ x t)) (hdρ₂ : HasDerivAt ρ₀ dρ₂ (x₂ x t))
    (hdx₁ : HasDerivAt (fun x' ↦ x₁ x' t) dx₁ x)
    (hdt₁ : HasDerivAt (fun t' ↦ x₁ x t') dt₁ t)
    (hdx₂ : HasDerivAt (fun x' ↦ x₂ x' t) dx₂ x)
    (hdt₂ : HasDerivAt (fun t' ↦ x₂ x t') dt₂ t)
    (hchar₁ : ∀ x' t', x' + Real.sqrt 3 * ρ₀ (x₁ x' t') * t' - x₁ x' t' = 0)
    (hchar₂ : ∀ x' t', x' - Real.sqrt 3 * ρ₀ (x₂ x' t') * t' - x₂ x' t' = 0) :
    let u := fun x' t' ↦ isentropicCharState ρ₀ (x₁ x' t') (x₂ x' t')
    u x t ∈ eulerInvariantDomain ∧
      ∀ i : Fin 3, ∃ du_t df_x : ℝ,
        HasDerivAt (fun t' ↦ u x t' i) du_t t ∧
          HasDerivAt (fun x' ↦ eulerFlux 3 (u x' t) i) df_x x ∧
          du_t + df_x = 0 ∧
          deriv (fun t' ↦ u x t' i) t + deriv (fun x' ↦ eulerFlux 3 (u x' t) i) x = 0 :=
  isentropicCharState_hasDerivAt_pde_of_eventually hρ₁_pos hρ₂_pos hdρ₁ hdρ₂ hdx₁ hdt₁ hdx₂ hdt₂
    (Filter.Eventually.of_forall fun x' ↦ hchar₁ x' t)
    (Filter.Eventually.of_forall fun t' ↦ hchar₁ x t')
    (Filter.Eventually.of_forall fun x' ↦ hchar₂ x' t)
    (Filter.Eventually.of_forall fun t' ↦ hchar₂ x t')

/-- Exact 1D Euler conservation law $\partial_t u_i(x, t) + \partial_x f_i(\mathbf{u}(x, t)) = 0$
and invariant-domain membership for the $\gamma = 3$ isentropic method-of-characteristics solution
under global characteristic equations. -/
theorem isentropicCharState_pde
    {ρ₀ : ℝ → ℝ} {x₁ x₂ : ℝ → ℝ → ℝ} {x t dρ₁ dρ₂ dx₁ dt₁ dx₂ dt₂ : ℝ}
    (hρ₁_pos : 0 < ρ₀ (x₁ x t)) (hρ₂_pos : 0 < ρ₀ (x₂ x t))
    (hdρ₁ : HasDerivAt ρ₀ dρ₁ (x₁ x t)) (hdρ₂ : HasDerivAt ρ₀ dρ₂ (x₂ x t))
    (hdx₁ : HasDerivAt (fun x' ↦ x₁ x' t) dx₁ x)
    (hdt₁ : HasDerivAt (fun t' ↦ x₁ x t') dt₁ t)
    (hdx₂ : HasDerivAt (fun x' ↦ x₂ x' t) dx₂ x)
    (hdt₂ : HasDerivAt (fun t' ↦ x₂ x t') dt₂ t)
    (hchar₁ : ∀ x' t', x' + Real.sqrt 3 * ρ₀ (x₁ x' t') * t' - x₁ x' t' = 0)
    (hchar₂ : ∀ x' t', x' - Real.sqrt 3 * ρ₀ (x₂ x' t') * t' - x₂ x' t' = 0) :
    let u := fun x' t' ↦ isentropicCharState ρ₀ (x₁ x' t') (x₂ x' t')
    u x t ∈ eulerInvariantDomain ∧
      ∀ i : Fin 3,
        deriv (fun t' ↦ u x t' i) t + deriv (fun x' ↦ eulerFlux 3 (u x' t) i) x = 0 := by
  intro u
  have hpde := isentropicCharState_hasDerivAt_pde hρ₁_pos hρ₂_pos hdρ₁ hdρ₂ hdx₁ hdt₁ hdx₂ hdt₂
    hchar₁ hchar₂
  exact ⟨hpde.1, fun i ↦ (hpde.2 i).choose_spec.choose_spec.2.2.2⟩

/-- Explicit closed-form non-constant $\gamma = 3$ isentropic characteristic solution witness at
$x = 0$ and $t = 1 / 4 > 0$ for the affine profile $\rho_0(y) = 1 + y / 2$, exhibiting nonzero
fluid velocity, invariant-domain membership, and exact satisfaction of the 1D Euler PDE. -/
theorem isentropicCharState_affine_witness :
    let ρ₀ : ℝ → ℝ := fun y ↦ 1 + y / 2
    let x₁ : ℝ → ℝ → ℝ := fun x' t' ↦
      (x' + Real.sqrt 3 * t') / (1 - (Real.sqrt 3 / 2) * t')
    let x₂ : ℝ → ℝ → ℝ := fun x' t' ↦
      (x' - Real.sqrt 3 * t') / (1 + (Real.sqrt 3 / 2) * t')
    let u : ℝ → ℝ → Fin 3 → ℝ := fun x' t' ↦
      isentropicCharState ρ₀ (x₁ x' t') (x₂ x' t')
    (0 : ℝ) < 1 / 4 ∧
      isentropicCharVelocity ρ₀ (x₁ 0 (1 / 4)) (x₂ 0 (1 / 4)) ≠ 0 ∧
      u 0 (1 / 4) ∈ eulerInvariantDomain ∧
      ∀ i : Fin 3,
        deriv (fun t' ↦ u 0 t' i) (1 / 4) +
          deriv (fun x' ↦ eulerFlux 3 (u x' (1 / 4)) i) 0 = 0 := by
  intro ρ₀ x₁ x₂ u
  have hsq3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq3_lt : Real.sqrt 3 < 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hden₁_pos : 0 < 1 - (Real.sqrt 3 / 2) * (1 / 4) := by linarith
  have hden₂_pos : 0 < 1 + (Real.sqrt 3 / 2) * (1 / 4) := by linarith
  have hchar₁_id : ∀ x' t' : ℝ, 1 - (Real.sqrt 3 / 2) * t' ≠ 0 →
      x' + Real.sqrt 3 * ρ₀ (x₁ x' t') * t' - x₁ x' t' = 0 := fun x' t' ht' ↦ by
    have ht2 : 2 - Real.sqrt 3 * t' ≠ 0 := fun h ↦ ht' (by linarith)
    dsimp only [ρ₀, x₁]
    field_simp [ht', ht2]
    ring
  have hchar₂_id : ∀ x' t' : ℝ, 1 + (Real.sqrt 3 / 2) * t' ≠ 0 →
      x' - Real.sqrt 3 * ρ₀ (x₂ x' t') * t' - x₂ x' t' = 0 := fun x' t' ht' ↦ by
    have ht2 : 2 + Real.sqrt 3 * t' ≠ 0 := fun h ↦ ht' (by linarith)
    dsimp only [ρ₀, x₂]
    field_simp [ht', ht2]
    ring
  have hρ₁_id : ∀ t' : ℝ, 1 - (Real.sqrt 3 / 2) * t' ≠ 0 →
      ρ₀ (x₁ 0 t') = 1 / (1 - (Real.sqrt 3 / 2) * t') := fun t' ht' ↦ by
    have ht2 : 2 - Real.sqrt 3 * t' ≠ 0 := fun h ↦ ht' (by linarith)
    dsimp only [ρ₀, x₁]
    field_simp [ht', ht2]
    ring
  have hρ₂_id : ∀ t' : ℝ, 1 + (Real.sqrt 3 / 2) * t' ≠ 0 →
      ρ₀ (x₂ 0 t') = 1 / (1 + (Real.sqrt 3 / 2) * t') := fun t' ht' ↦ by
    have ht2 : 2 + Real.sqrt 3 * t' ≠ 0 := fun h ↦ ht' (by linarith)
    dsimp only [ρ₀, x₂]
    field_simp [ht', ht2]
    ring
  have hρ₁_val : ρ₀ (x₁ 0 (1 / 4)) = 1 / (1 - (Real.sqrt 3 / 2) * (1 / 4)) :=
    hρ₁_id (1 / 4) hden₁_pos.ne'
  have hρ₂_val : ρ₀ (x₂ 0 (1 / 4)) = 1 / (1 + (Real.sqrt 3 / 2) * (1 / 4)) :=
    hρ₂_id (1 / 4) hden₂_pos.ne'
  have hρ₁_pos : 0 < ρ₀ (x₁ 0 (1 / 4)) := by
    rw [hρ₁_val]
    exact div_pos zero_lt_one hden₁_pos
  have hρ₂_pos : 0 < ρ₀ (x₂ 0 (1 / 4)) := by
    rw [hρ₂_val]
    exact div_pos zero_lt_one hden₂_pos
  have hv_ne : isentropicCharVelocity ρ₀ (x₁ 0 (1 / 4)) (x₂ 0 (1 / 4)) ≠ 0 := by
    rw [isentropicCharVelocity_eq, hρ₁_val, hρ₂_val]
    have hdiff_neg :
        1 / (1 + (Real.sqrt 3 / 2) * (1 / 4)) - 1 / (1 - (Real.sqrt 3 / 2) * (1 / 4)) < 0 := by
      have hlt : 1 - (Real.sqrt 3 / 2) * (1 / 4) < 1 + (Real.sqrt 3 / 2) * (1 / 4) := by linarith
      have hdiv_lt : 1 / (1 + (Real.sqrt 3 / 2) * (1 / 4)) <
          1 / (1 - (Real.sqrt 3 / 2) * (1 / 4)) :=
        one_div_lt_one_div_of_lt hden₁_pos hlt
      linarith
    exact mul_ne_zero (by positivity) hdiff_neg.ne
  have hdρ : ∀ y : ℝ, HasDerivAt ρ₀ (1 / 2) y := fun y ↦
    ((hasDerivAt_id y).div_const 2).const_add 1
  have hdx₁ : HasDerivAt (fun x' ↦ x₁ x' (1 / 4))
      (1 / (1 - (Real.sqrt 3 / 2) * (1 / 4))) 0 := by
    simpa [one_div] using
      (((hasDerivAt_id (0 : ℝ)).add_const (Real.sqrt 3 * (1 / 4))).div_const
        (1 - (Real.sqrt 3 / 2) * (1 / 4)))
  have hdx₂ : HasDerivAt (fun x' ↦ x₂ x' (1 / 4))
      (1 / (1 + (Real.sqrt 3 / 2) * (1 / 4))) 0 := by
    simpa [one_div] using
      (((hasDerivAt_id (0 : ℝ)).sub_const (Real.sqrt 3 * (1 / 4))).div_const
        (1 + (Real.sqrt 3 / 2) * (1 / 4)))
  have hnum₁_t : HasDerivAt (fun t' : ℝ ↦ 0 + Real.sqrt 3 * t') (0 + Real.sqrt 3 * 1) (1 / 4) :=
    (hasDerivAt_const (1 / 4) (0 : ℝ)).add ((hasDerivAt_id (1 / 4)).const_mul (Real.sqrt 3))
  have hden₁_t : HasDerivAt (fun t' : ℝ ↦ 1 - (Real.sqrt 3 / 2) * t')
      (0 - (Real.sqrt 3 / 2) * 1) (1 / 4) :=
    (hasDerivAt_const (1 / 4) (1 : ℝ)).sub ((hasDerivAt_id (1 / 4)).const_mul (Real.sqrt 3 / 2))
  have hdt₁ := hnum₁_t.div hden₁_t hden₁_pos.ne'
  have hnum₂_t : HasDerivAt (fun t' : ℝ ↦ 0 - Real.sqrt 3 * t') (0 - Real.sqrt 3 * 1) (1 / 4) :=
    (hasDerivAt_const (1 / 4) (0 : ℝ)).sub ((hasDerivAt_id (1 / 4)).const_mul (Real.sqrt 3))
  have hden₂_t : HasDerivAt (fun t' : ℝ ↦ 1 + (Real.sqrt 3 / 2) * t')
      (0 + (Real.sqrt 3 / 2) * 1) (1 / 4) :=
    (hasDerivAt_const (1 / 4) (1 : ℝ)).add ((hasDerivAt_id (1 / 4)).const_mul (Real.sqrt 3 / 2))
  have hdt₂ := hnum₂_t.div hden₂_t hden₂_pos.ne'
  have hchar₁_x : ∀ᶠ x' in nhds (0 : ℝ),
      x' + Real.sqrt 3 * ρ₀ (x₁ x' (1 / 4)) * (1 / 4) - x₁ x' (1 / 4) = 0 :=
    Filter.Eventually.of_forall fun x' ↦ hchar₁_id x' (1 / 4) hden₁_pos.ne'
  have hchar₁_t : ∀ᶠ t' in nhds (1 / 4 : ℝ),
      0 + Real.sqrt 3 * ρ₀ (x₁ 0 t') * t' - x₁ 0 t' = 0 :=
    (hden₁_t.continuousAt.eventually_ne hden₁_pos.ne').mono fun t' ht' ↦ hchar₁_id 0 t' ht'
  have hchar₂_x : ∀ᶠ x' in nhds (0 : ℝ),
      x' - Real.sqrt 3 * ρ₀ (x₂ x' (1 / 4)) * (1 / 4) - x₂ x' (1 / 4) = 0 :=
    Filter.Eventually.of_forall fun x' ↦ hchar₂_id x' (1 / 4) hden₂_pos.ne'
  have hchar₂_t : ∀ᶠ t' in nhds (1 / 4 : ℝ),
      0 - Real.sqrt 3 * ρ₀ (x₂ 0 t') * t' - x₂ 0 t' = 0 :=
    (hden₂_t.continuousAt.eventually_ne hden₂_pos.ne').mono fun t' ht' ↦ hchar₂_id 0 t' ht'
  have hpde := isentropicCharState_hasDerivAt_pde_of_eventually
    hρ₁_pos hρ₂_pos (hdρ _) (hdρ _) hdx₁ hdt₁ hdx₂ hdt₂
    hchar₁_x hchar₁_t hchar₂_x hchar₂_t
  exact ⟨by norm_num, hv_ne, hpde.1,
    fun i ↦ (hpde.2 i).choose_spec.choose_spec.2.2.2⟩

/-! ### 2. Analytical Initial-Value Euler Benchmarks -/

/-- Near-vacuum periodic initial density profile
$\rho_0(x) = 1 + 0.999995 \sin(\pi x)$ for the $\gamma = 3$ smooth isentropic benchmark. -/
noncomputable def isentropicBenchDensity (x : ℝ) : ℝ :=
  1 + (999995 / 1000000) * Real.sin (Real.pi * x)

/-- Unfolding equation for `isentropicBenchDensity`. -/
theorem isentropicBenchDensity_def (x : ℝ) :
    isentropicBenchDensity x = 1 + (999995 / 1000000) * Real.sin (Real.pi * x) := rfl

/-- Initial conservative state $(\rho_0(x), 0, \rho_0(x)^3 / 2)^T$ of the $\gamma = 3$ near-vacuum
isentropic benchmark. -/
noncomputable def isentropicBenchInit (x : ℝ) : Fin 3 → ℝ :=
  eulerStateOfPrimitive 3 (isentropicBenchDensity x) 0 (isentropicBenchDensity x ^ 3)

/-- Unfolding equation for `isentropicBenchInit`. -/
theorem isentropicBenchInit_def (x : ℝ) :
    isentropicBenchInit x =
      eulerStateOfPrimitive 3 (isentropicBenchDensity x) 0 (isentropicBenchDensity x ^ 3) := rfl

/-- Exact $2$-periodicity of `isentropicBenchDensity`. -/
theorem isentropicBenchDensity_periodic (x : ℝ) :
    isentropicBenchDensity (x + 2) = isentropicBenchDensity x := by
  rw [isentropicBenchDensity_def, isentropicBenchDensity_def]
  have harg : Real.pi * (x + 2) = Real.pi * x + 2 * Real.pi := by ring
  rw [harg, Real.sin_add_two_pi]

/-- Exact $2$-periodicity of `isentropicBenchInit`. -/
theorem isentropicBenchInit_periodic (x : ℝ) :
    isentropicBenchInit (x + 2) = isentropicBenchInit x := by
  rw [isentropicBenchInit_def, isentropicBenchInit_def, isentropicBenchDensity_periodic]

/-- Uniform near-vacuum positive lower bound $5 \times 10^{-6} \le \rho_0(x)$ for
`isentropicBenchDensity`. -/
theorem isentropicBenchDensity_ge (x : ℝ) :
    5 / 1000000 ≤ isentropicBenchDensity x := by
  rw [isentropicBenchDensity_def]
  have hsin : -1 ≤ Real.sin (Real.pi * x) := Real.neg_one_le_sin (Real.pi * x)
  linarith

/-- Strict positivity of `isentropicBenchDensity` across all $x \in \mathbb{R}$. -/
theorem isentropicBenchDensity_pos (x : ℝ) :
    0 < isentropicBenchDensity x := by
  have hge := isentropicBenchDensity_ge x
  linarith

/-- Every point of `isentropicBenchInit` lies strictly inside `eulerInvariantDomain`. -/
theorem isentropicBenchInit_mem_eulerInvariantDomain (x : ℝ) :
    isentropicBenchInit x ∈ eulerInvariantDomain := by
  have hρ := isentropicBenchDensity_pos x
  rw [isentropicBenchInit_def]
  exact eulerStateOfPrimitive_mem_eulerInvariantDomain (by norm_num) hρ (pow_pos hρ 3) 0

/-- Exact near-vacuum trough density $\rho_0(-1 / 2) = 5 \times 10^{-6}$ at $x = -1 / 2$. -/
theorem isentropicBenchDensity_neg_half :
    isentropicBenchDensity (-1 / 2) = 5 / 1000000 := by
  rw [isentropicBenchDensity_def]
  have harg : Real.pi * (-1 / 2 : ℝ) = -(Real.pi / 2) := by ring
  rw [harg, Real.sin_neg, Real.sin_pi_div_two]
  norm_num

/-- Exact near-vacuum trough pressure $p(-1 / 2) = 1.25 \times 10^{-16} = 125 / 10^{18}$ at
$x = -1 / 2$. -/
theorem eulerPressure_isentropicBenchInit_neg_half :
    eulerPressure 3 (isentropicBenchInit (-1 / 2)) = 125 / 10 ^ 18 := by
  have hρ := isentropicBenchDensity_pos (-1 / 2)
  rw [isentropicBenchInit_def,
    eulerPressure_eulerStateOfPrimitive (by norm_num) hρ.ne' 0 _,
    isentropicBenchDensity_neg_half]
  norm_num

/-- Initial conservative state for the $\gamma = 7 / 5$ Shu–Osher shock-sine interaction problem:
$(\rho, v, p) = (3.857143, 2.629369, 10.33333333333)$ for $x < -4$ and
$(\rho, v, p) = (1 + 0.2 \sin(5x), 0, 1)$ for $x \ge -4$. -/
noncomputable def shuOsherInitState (x : ℝ) : Fin 3 → ℝ :=
  if x < -4 then
    eulerStateOfPrimitive (7 / 5) (3857143 / 1000000) (2629369 / 1000000)
      (1033333333333 / 100000000000)
  else
    eulerStateOfPrimitive (7 / 5) (1 + (1 / 5) * Real.sin (5 * x)) 0 1

/-- Unfolding equation for `shuOsherInitState`. -/
theorem shuOsherInitState_def (x : ℝ) :
    shuOsherInitState x =
      if x < -4 then
        eulerStateOfPrimitive (7 / 5) (3857143 / 1000000) (2629369 / 1000000)
          (1033333333333 / 100000000000)
      else
        eulerStateOfPrimitive (7 / 5) (1 + (1 / 5) * Real.sin (5 * x)) 0 1 := rfl

/-- Every point of the Shu–Osher initial profile `shuOsherInitState` belongs to
`eulerInvariantDomain`. -/
theorem shuOsherInitState_mem_eulerInvariantDomain (x : ℝ) :
    shuOsherInitState x ∈ eulerInvariantDomain := by
  rw [shuOsherInitState_def]
  split_ifs
  · exact eulerStateOfPrimitive_mem_eulerInvariantDomain (by norm_num) (by norm_num) (by norm_num)
      (2629369 / 1000000)
  · have hsin : -1 ≤ Real.sin (5 * x) := Real.neg_one_le_sin (5 * x)
    exact eulerStateOfPrimitive_mem_eulerInvariantDomain (by norm_num) (by linarith) (by norm_num) 0

/-- Initial point-value grid data $(\rho_k, v_k, p_k) = (1, 0, e_{\min} / (\gamma - 1))$ with
$\gamma = 7 / 5$ and $e_{\min} = 10^{-12}$ for the Sedov point-blast problem. -/
noncomputable def sedovInitPt : ℤ → Fin 3 → ℝ := fun _ ↦
  eulerStateOfPrimitive (7 / 5) 1 0 ((1 / 10 ^ 12) / (7 / 5 - 1))

/-- Unfolding equation for `sedovInitPt`. -/
theorem sedovInitPt_def (k : ℤ) :
    sedovInitPt k = eulerStateOfPrimitive (7 / 5) 1 0 ((1 / 10 ^ 12) / (7 / 5 - 1)) := rfl

/-- Initial cell-average grid data for the $\gamma = 7 / 5$ Sedov point-blast problem on the
$N = 401$, $\Delta x = 2 / 401$ mesh, concentrating $e_{\max} = 0.538548 / \Delta x$ in cell
$k = 0$ and setting $E_k = 10^{-12}$ in all cells $k \neq 0$. -/
noncomputable def sedovInitAvg (k : ℤ) : Fin 3 → ℝ :=
  if k = 0 then
    ![1, 0, ((538548 / 1000000) / (2 / 401)) / (7 / 5 - 1)]
  else
    ![1, 0, 1 / 10 ^ 12]

/-- Unfolding equation for `sedovInitAvg`. -/
theorem sedovInitAvg_def (k : ℤ) :
    sedovInitAvg k =
      if k = 0 then
        ![1, 0, ((538548 / 1000000) / (2 / 401)) / (7 / 5 - 1)]
      else
        ![1, 0, 1 / 10 ^ 12] := rfl

/-- Every cell average of `sedovInitAvg` belongs to `eulerInvariantDomain`. -/
theorem sedovInitAvg_mem_eulerInvariantDomain (k : ℤ) :
    sedovInitAvg k ∈ eulerInvariantDomain := by
  rw [sedovInitAvg_def, mem_eulerInvariantDomain_iff, eulerInternalEnergy_def]
  split_ifs <;> norm_num

/-- Every nodal point value of `sedovInitPt` belongs to `eulerInvariantDomain`. -/
theorem sedovInitPt_mem_eulerInvariantDomain (k : ℤ) :
    sedovInitPt k ∈ eulerInvariantDomain := by
  rw [sedovInitPt_def]
  exact eulerStateOfPrimitive_mem_eulerInvariantDomain (by norm_num) (by norm_num) (by norm_num) 0

/-- Joint invariant-domain membership of the Sedov initial cell averages and point values across
all grid indices $k \in \mathbb{Z}$. -/
theorem sedovInit_mem_eulerInvariantDomain (k : ℤ) :
    sedovInitAvg k ∈ eulerInvariantDomain ∧ sedovInitPt k ∈ eulerInvariantDomain :=
  ⟨sedovInitAvg_mem_eulerInvariantDomain k, sedovInitPt_mem_eulerInvariantDomain k⟩

end Papers.arxiv_2410_14292
