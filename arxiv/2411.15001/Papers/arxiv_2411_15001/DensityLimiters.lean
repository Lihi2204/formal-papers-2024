module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gauthier Wissocq, Yongle Liu, Rémi Abgrall,
   "A Positive- And Bound-Preserving Vectorial Lattice Boltzmann Method in Two Dimensions",
   arXiv:2411.15001, https://arxiv.org/abs/2411.15001, DOI: https://doi.org/10.1137/24m1712412.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2411.15001/README.md.
-/

public import Papers.arxiv_2411_15001.BlendedScheme

/-!
# Density Flux Limiters (LMP, RLMP, PP) and Limiter Hierarchy

Formalizes Section 3.3 (`\label{sec:theta_rho}`, lines 557–642) of Wissocq, Liu, and Abgrall
(*A positive- and bound-preserving vectorial lattice Boltzmann method in two dimensions*), built on
`Papers.«arxiv-2411.15001».BlendedScheme`:

1. **Five-point stencil extrema and local bounds** (`\label{sec:density_LE}`,
   `\label{eq:LMP_minmax}`, Sec. 3.3.2):
   stencil extrema `d2q5StencilMin5` and `d2q5StencilMax5`, LMP bounds `d2q5LmpLower` and
   `d2q5LmpUpper`, and relaxed RLMP bounds `d2q5RlmpLower` ($0.999\,\mu$) and `d2q5RlmpUpper`
   ($1.001\,\nu$).
2. **Bound-based, LMP, and RLMP density flux limiters** (Sec. 3.3.1–3.3.2):
   general bound-preserving interface limiters `d2q5BoundDensityLimiterX` and
   `d2q5BoundDensityLimiterY`, specializations `d2q5LmpDensityLimiterX`/`Y` and
   `d2q5RlmpDensityLimiterX`/`Y`, sub-state containment in $[\mu, \nu]$, and macroscopic update
   preservation (`d2q5BlendedMacroStep_lmp_density`, `d2q5BlendedMacroStep_rlmp_density`, and
   strict positivity `d2q5BlendedMacroStep_rlmp_density_pos`) for `1 / 2 ≤ α < 1`, `0 < a`.
3. **Positivity-preserving (PP) density flux limiters** (Sec. 3.3.3):
   default safety margin `d2q5DefaultEps = 10⁻¹⁶`, guarded interface limiters
   `d2q5PpDensityLimiterX` and `d2q5PpDensityLimiterY`, strict sub-state density positivity for
   `0 < eps`, `0 < κ`, `0 < ρStar`, and macroscopic strict density positivity
   `d2q5BlendedMacroStep_pp_density`.
4. **Limiter hierarchy and near-vacuum counterexample** (Sec. 3.3.4):
   ordering $0 \le \theta_{\mathrm{LMP}} \le \theta_{\mathrm{RLMP}} \le \theta_{\mathrm{PP}}$
   at $\epsilon = 0$ (`d2q5DensityLimiterX_hierarchy_zero`), sharp threshold characterization
   $\epsilon \le \kappa\rho^*/|\Delta F^\rho| - \theta_{\mathrm{RLMP}}$ for $\epsilon > 0$
   (`d2q5RlmpDensityLimiterX_le_pp`, `d2q5RlmpDensityLimiterX_le_pp_iff`), and an explicit 2D
   compressible Euler near-vacuum distribution witness in `CompressibleEuler.eulerAdmissibleSet 2`
   (`ppDensityLimiter_lt_lmp_rlmp_near_vacuum_counterexample`) showing
   $\theta_{\mathrm{PP}} = 0 < \theta_{\mathrm{LMP}} < \theta_{\mathrm{RLMP}}$ at
   $\epsilon = 10^{-16}$.

## Main declarations

- Stencil extrema & bounds: `d2q5StencilMin5`, `d2q5StencilMax5`, `d2q5LmpLower`, `d2q5LmpUpper`,
  `d2q5RlmpLower`, `d2q5RlmpUpper`.
- Bound, LMP, and RLMP limiters: `d2q5BoundDensityLimiterX`, `d2q5BoundDensityLimiterY`,
  `d2q5LmpDensityLimiterX`, `d2q5LmpDensityLimiterY`, `d2q5RlmpDensityLimiterX`,
  `d2q5RlmpDensityLimiterY`, `d2q5BlendedMacroStep_lmp_density`,
  `d2q5BlendedMacroStep_rlmp_density`, `d2q5BlendedMacroStep_rlmp_density_pos`.
- Positivity-preserving limiters: `d2q5DefaultEps`, `d2q5PpDensityLimiterX`,
  `d2q5PpDensityLimiterY`, `d2q5BlendedMacroStep_pp_density`.
- Limiter hierarchy & counterexample: `d2q5LmpDensityLimiterX_le_rlmp`,
  `d2q5RlmpDensityLimiterX_le_pp_zero`, `d2q5RlmpDensityLimiterX_le_pp`,
  `d2q5RlmpDensityLimiterX_le_pp_iff`, `d2q5DensityLimiterX_hierarchy_zero`,
  `d2q5DensityLimiterX_hierarchy`, `ppDensityLimiter_lt_lmp_rlmp_near_vacuum_counterexample`.

## Source correspondence

Corresponds to `main.tex` lines 557–642 (`\label{sec:theta_rho}`):
- `\label{sec:density_LE}` and `\label{eq:LMP_minmax}` (Sec. 3.3.1, lines 562–613):
  `d2q5StencilMin5`, `d2q5StencilMax5`, `d2q5LmpLower`, `d2q5LmpUpper`,
  `d2q5BoundDensityLimiterX`, `d2q5BoundDensityLimiterY`, `d2q5LmpDensityLimiterX`,
  `d2q5LmpDensityLimiterY`, and `d2q5BlendedMacroStep_lmp_density`.
- Sec. 3.3.2 (lines 615–626): `d2q5RlmpLower`, `d2q5RlmpUpper`, `d2q5RlmpDensityLimiterX`,
  `d2q5RlmpDensityLimiterY`, `d2q5BlendedMacroStep_rlmp_density`,
  `d2q5BlendedMacroStep_rlmp_density_pos`.
- Sec. 3.3.3 (lines 628–636): `d2q5DefaultEps`, `d2q5PpDensityLimiterX`, `d2q5PpDensityLimiterY`,
  `d2q5BlendedMacroStep_pp_density`.
- Sec. 3.3.4 (lines 637–642): `d2q5LmpDensityLimiterX_le_rlmp`,
  `d2q5RlmpDensityLimiterX_le_pp_zero`, `d2q5RlmpDensityLimiterX_le_pp`,
  `d2q5DensityLimiterX_hierarchy_zero`, `d2q5DensityLimiterX_hierarchy`,
  `ppDensityLimiter_lt_lmp_rlmp_near_vacuum_counterexample`. See `README.md#formalization-notes`.
-/

@[expose] public section

open scoped BigOperators CompressibleEuler

noncomputable section

namespace Papers.arxiv_2411_15001

open VectorialLBM

/-! ### 1. Five-Point Stencil Extrema, LMP, and RLMP Bounds -/

section StencilExtremaAndBounds

/-- Minimum of five real stencil values $\min(x_0, x_1, x_2, x_3, x_4)$. -/
def d2q5StencilMin5 (x₀ x₁ x₂ x₃ x₄ : ℝ) : ℝ := min x₀ (min x₁ (min x₂ (min x₃ x₄)))

/-- Maximum of five real stencil values $\max(x_0, x_1, x_2, x_3, x_4)$. -/
def d2q5StencilMax5 (x₀ x₁ x₂ x₃ x₄ : ℝ) : ℝ := max x₀ (max x₁ (max x₂ (max x₃ x₄)))

theorem d2q5StencilMin5_def (x₀ x₁ x₂ x₃ x₄ : ℝ) :
    d2q5StencilMin5 x₀ x₁ x₂ x₃ x₄ = min x₀ (min x₁ (min x₂ (min x₃ x₄))) := rfl
theorem d2q5StencilMax5_def (x₀ x₁ x₂ x₃ x₄ : ℝ) :
    d2q5StencilMax5 x₀ x₁ x₂ x₃ x₄ = max x₀ (max x₁ (max x₂ (max x₃ x₄))) := rfl
@[simp, grind =] theorem d2q5StencilMin5_self (x : ℝ) : d2q5StencilMin5 x x x x x = x := by
  simp [d2q5StencilMin5_def]
@[simp, grind =] theorem d2q5StencilMax5_self (x : ℝ) : d2q5StencilMax5 x x x x x = x := by
  simp [d2q5StencilMax5_def]
theorem le_d2q5StencilMin5_iff (m x₀ x₁ x₂ x₃ x₄ : ℝ) :
    m ≤ d2q5StencilMin5 x₀ x₁ x₂ x₃ x₄ ↔ m ≤ x₀ ∧ m ≤ x₁ ∧ m ≤ x₂ ∧ m ≤ x₃ ∧ m ≤ x₄ := by
  simp [d2q5StencilMin5_def, le_min_iff]
theorem lt_d2q5StencilMin5_iff (m x₀ x₁ x₂ x₃ x₄ : ℝ) :
    m < d2q5StencilMin5 x₀ x₁ x₂ x₃ x₄ ↔ m < x₀ ∧ m < x₁ ∧ m < x₂ ∧ m < x₃ ∧ m < x₄ := by
  simp [d2q5StencilMin5_def, lt_min_iff]
theorem d2q5StencilMax5_le_iff (x₀ x₁ x₂ x₃ x₄ M : ℝ) :
    d2q5StencilMax5 x₀ x₁ x₂ x₃ x₄ ≤ M ↔ x₀ ≤ M ∧ x₁ ≤ M ∧ x₂ ≤ M ∧ x₃ ≤ M ∧ x₄ ≤ M := by
  simp [d2q5StencilMax5_def, max_le_iff]
theorem d2q5StencilMin5_le_d2q5StencilMax5 (x₀ x₁ x₂ x₃ x₄ : ℝ) :
    d2q5StencilMin5 x₀ x₁ x₂ x₃ x₄ ≤ d2q5StencilMax5 x₀ x₁ x₂ x₃ x₄ :=
  ((le_d2q5StencilMin5_iff _ _ _ _ _ _).mp le_rfl).1.trans
    ((d2q5StencilMax5_le_iff _ _ _ _ _ _).mp le_rfl).1

variable {F : Type*} [AddCommGroup F] [Module ℝ F]

/-- Local maximum principle (LMP) lower density bound
$\mu_{i,j}^n = \min(\rho_{i,j}^n, \rho_{i-1/2,j}^*, \rho_{i+1/2,j}^*, \rho_{i,j-1/2}^*,
\rho_{i,j+1/2}^*)$. -/
def d2q5LmpLower (f g : ℝ × F → ℝ × F) (α a : ℝ) (u : ℤ × ℤ → ℝ × F) (i j : ℤ) : ℝ :=
  d2q5StencilMin5 (u (i, j)).1 (d2q5StarStateX f α a u (i - 1) j).1
    (d2q5StarStateX f α a u i j).1 (d2q5StarStateY g α a u i (j - 1)).1
    (d2q5StarStateY g α a u i j).1

/-- Local maximum principle (LMP) upper density bound
$\nu_{i,j}^n = \max(\rho_{i,j}^n, \rho_{i-1/2,j}^*, \rho_{i+1/2,j}^*, \rho_{i,j-1/2}^*,
\rho_{i,j+1/2}^*)$. -/
def d2q5LmpUpper (f g : ℝ × F → ℝ × F) (α a : ℝ) (u : ℤ × ℤ → ℝ × F) (i j : ℤ) : ℝ :=
  d2q5StencilMax5 (u (i, j)).1 (d2q5StarStateX f α a u (i - 1) j).1
    (d2q5StarStateX f α a u i j).1 (d2q5StarStateY g α a u i (j - 1)).1
    (d2q5StarStateY g α a u i j).1

/-- Relaxed local maximum principle (RLMP) lower density bound
$\mu_{i,j}^n = 0.999 \min(\rho_{i,j}^n, \rho_{i-1/2,j}^*, \rho_{i+1/2,j}^*, \rho_{i,j-1/2}^*,
\rho_{i,j+1/2}^*)$. -/
def d2q5RlmpLower (f g : ℝ × F → ℝ × F) (α a : ℝ) (u : ℤ × ℤ → ℝ × F) (i j : ℤ) : ℝ :=
  (999 / 1000 : ℝ) * d2q5LmpLower f g α a u i j

/-- Relaxed local maximum principle (RLMP) upper density bound
$\nu_{i,j}^n = 1.001 \max(\rho_{i,j}^n, \rho_{i-1/2,j}^*, \rho_{i+1/2,j}^*, \rho_{i,j-1/2}^*,
\rho_{i,j+1/2}^*)$. -/
def d2q5RlmpUpper (f g : ℝ × F → ℝ × F) (α a : ℝ) (u : ℤ × ℤ → ℝ × F) (i j : ℤ) : ℝ :=
  (1001 / 1000 : ℝ) * d2q5LmpUpper f g α a u i j

theorem d2q5LmpLower_def (f g : ℝ × F → ℝ × F) (α a : ℝ) (u : ℤ × ℤ → ℝ × F) (i j : ℤ) :
    d2q5LmpLower f g α a u i j = d2q5StencilMin5 (u (i, j)).1
      (d2q5StarStateX f α a u (i - 1) j).1 (d2q5StarStateX f α a u i j).1
      (d2q5StarStateY g α a u i (j - 1)).1 (d2q5StarStateY g α a u i j).1 := rfl
theorem d2q5LmpUpper_def (f g : ℝ × F → ℝ × F) (α a : ℝ) (u : ℤ × ℤ → ℝ × F) (i j : ℤ) :
    d2q5LmpUpper f g α a u i j = d2q5StencilMax5 (u (i, j)).1
      (d2q5StarStateX f α a u (i - 1) j).1 (d2q5StarStateX f α a u i j).1
      (d2q5StarStateY g α a u i (j - 1)).1 (d2q5StarStateY g α a u i j).1 := rfl
theorem d2q5RlmpLower_def (f g : ℝ × F → ℝ × F) (α a : ℝ) (u : ℤ × ℤ → ℝ × F) (i j : ℤ) :
    d2q5RlmpLower f g α a u i j = (999 / 1000 : ℝ) * d2q5LmpLower f g α a u i j := rfl
theorem d2q5RlmpUpper_def (f g : ℝ × F → ℝ × F) (α a : ℝ) (u : ℤ × ℤ → ℝ × F) (i j : ℤ) :
    d2q5RlmpUpper f g α a u i j = (1001 / 1000 : ℝ) * d2q5LmpUpper f g α a u i j := rfl

theorem d2q5LmpLower_le_stencil (f g : ℝ × F → ℝ × F) (α a : ℝ) (u : ℤ × ℤ → ℝ × F) (i j : ℤ) :
    d2q5LmpLower f g α a u i j ≤ (u (i, j)).1 ∧
      d2q5LmpLower f g α a u i j ≤ (d2q5StarStateX f α a u (i - 1) j).1 ∧
      d2q5LmpLower f g α a u i j ≤ (d2q5StarStateX f α a u i j).1 ∧
      d2q5LmpLower f g α a u i j ≤ (d2q5StarStateY g α a u i (j - 1)).1 ∧
      d2q5LmpLower f g α a u i j ≤ (d2q5StarStateY g α a u i j).1 :=
  (le_d2q5StencilMin5_iff _ _ _ _ _ _).mp le_rfl

theorem stencil_le_d2q5LmpUpper (f g : ℝ × F → ℝ × F) (α a : ℝ) (u : ℤ × ℤ → ℝ × F) (i j : ℤ) :
    (u (i, j)).1 ≤ d2q5LmpUpper f g α a u i j ∧
      (d2q5StarStateX f α a u (i - 1) j).1 ≤ d2q5LmpUpper f g α a u i j ∧
      (d2q5StarStateX f α a u i j).1 ≤ d2q5LmpUpper f g α a u i j ∧
      (d2q5StarStateY g α a u i (j - 1)).1 ≤ d2q5LmpUpper f g α a u i j ∧
      (d2q5StarStateY g α a u i j).1 ≤ d2q5LmpUpper f g α a u i j :=
  (d2q5StencilMax5_le_iff _ _ _ _ _ _).mp le_rfl

theorem d2q5LmpLower_add_one_x_le_starX (f g : ℝ × F → ℝ × F) (α a : ℝ) (u : ℤ × ℤ → ℝ × F)
    (i j : ℤ) : d2q5LmpLower f g α a u (i + 1) j ≤ (d2q5StarStateX f α a u i j).1 := by
  simpa only [add_sub_cancel_right] using (d2q5LmpLower_le_stencil f g α a u (i + 1) j).2.1
theorem starX_le_d2q5LmpUpper_add_one_x (f g : ℝ × F → ℝ × F) (α a : ℝ) (u : ℤ × ℤ → ℝ × F)
    (i j : ℤ) : (d2q5StarStateX f α a u i j).1 ≤ d2q5LmpUpper f g α a u (i + 1) j := by
  simpa only [add_sub_cancel_right] using (stencil_le_d2q5LmpUpper f g α a u (i + 1) j).2.1
theorem d2q5LmpLower_add_one_y_le_starY (f g : ℝ × F → ℝ × F) (α a : ℝ) (u : ℤ × ℤ → ℝ × F)
    (i j : ℤ) : d2q5LmpLower f g α a u i (j + 1) ≤ (d2q5StarStateY g α a u i j).1 := by
  simpa only [add_sub_cancel_right] using (d2q5LmpLower_le_stencil f g α a u i (j + 1)).2.2.2.1
theorem starY_le_d2q5LmpUpper_add_one_y (f g : ℝ × F → ℝ × F) (α a : ℝ) (u : ℤ × ℤ → ℝ × F)
    (i j : ℤ) : (d2q5StarStateY g α a u i j).1 ≤ d2q5LmpUpper f g α a u i (j + 1) := by
  simpa only [add_sub_cancel_right] using (stencil_le_d2q5LmpUpper f g α a u i (j + 1)).2.2.2.1
theorem d2q5LmpLower_le_d2q5LmpUpper (f g : ℝ × F → ℝ × F) (α a : ℝ) (u : ℤ × ℤ → ℝ × F)
    (i j : ℤ) : d2q5LmpLower f g α a u i j ≤ d2q5LmpUpper f g α a u i j :=
  d2q5StencilMin5_le_d2q5StencilMax5 _ _ _ _ _

theorem le_d2q5LmpLower_iff (m : ℝ) (f g : ℝ × F → ℝ × F) (α a : ℝ) (u : ℤ × ℤ → ℝ × F)
    (i j : ℤ) :
    m ≤ d2q5LmpLower f g α a u i j ↔
      m ≤ (u (i, j)).1 ∧ m ≤ (d2q5StarStateX f α a u (i - 1) j).1 ∧
        m ≤ (d2q5StarStateX f α a u i j).1 ∧ m ≤ (d2q5StarStateY g α a u i (j - 1)).1 ∧
        m ≤ (d2q5StarStateY g α a u i j).1 := le_d2q5StencilMin5_iff _ _ _ _ _ _
theorem lt_d2q5LmpLower_iff (m : ℝ) (f g : ℝ × F → ℝ × F) (α a : ℝ) (u : ℤ × ℤ → ℝ × F)
    (i j : ℤ) :
    m < d2q5LmpLower f g α a u i j ↔
      m < (u (i, j)).1 ∧ m < (d2q5StarStateX f α a u (i - 1) j).1 ∧
        m < (d2q5StarStateX f α a u i j).1 ∧ m < (d2q5StarStateY g α a u i (j - 1)).1 ∧
        m < (d2q5StarStateY g α a u i j).1 := lt_d2q5StencilMin5_iff _ _ _ _ _ _

theorem d2q5LmpLower_nonneg (f g : ℝ × F → ℝ × F) (α a : ℝ) {u : ℤ × ℤ → ℝ × F} {i j : ℤ}
    (hC : 0 ≤ (u (i, j)).1) (hXL : 0 ≤ (d2q5StarStateX f α a u (i - 1) j).1)
    (hXR : 0 ≤ (d2q5StarStateX f α a u i j).1) (hYD : 0 ≤ (d2q5StarStateY g α a u i (j - 1)).1)
    (hYU : 0 ≤ (d2q5StarStateY g α a u i j).1) : 0 ≤ d2q5LmpLower f g α a u i j :=
  (le_d2q5LmpLower_iff 0 f g α a u i j).mpr ⟨hC, hXL, hXR, hYD, hYU⟩
theorem d2q5LmpLower_pos (f g : ℝ × F → ℝ × F) (α a : ℝ) {u : ℤ × ℤ → ℝ × F} {i j : ℤ}
    (hC : 0 < (u (i, j)).1) (hXL : 0 < (d2q5StarStateX f α a u (i - 1) j).1)
    (hXR : 0 < (d2q5StarStateX f α a u i j).1) (hYD : 0 < (d2q5StarStateY g α a u i (j - 1)).1)
    (hYU : 0 < (d2q5StarStateY g α a u i j).1) : 0 < d2q5LmpLower f g α a u i j :=
  (lt_d2q5LmpLower_iff 0 f g α a u i j).mpr ⟨hC, hXL, hXR, hYD, hYU⟩
theorem d2q5LmpUpper_nonneg (f g : ℝ × F → ℝ × F) (α a : ℝ) {u : ℤ × ℤ → ℝ × F} {i j : ℤ}
    (h : 0 ≤ d2q5LmpLower f g α a u i j) : 0 ≤ d2q5LmpUpper f g α a u i j :=
  h.trans (d2q5LmpLower_le_d2q5LmpUpper f g α a u i j)
theorem d2q5RlmpLower_le_d2q5LmpLower (f g : ℝ × F → ℝ × F) (α a : ℝ) {u : ℤ × ℤ → ℝ × F}
    {i j : ℤ} (h : 0 ≤ d2q5LmpLower f g α a u i j) :
    d2q5RlmpLower f g α a u i j ≤ d2q5LmpLower f g α a u i j := by rw [d2q5RlmpLower_def]; linarith
theorem d2q5LmpUpper_le_d2q5RlmpUpper (f g : ℝ × F → ℝ × F) (α a : ℝ) {u : ℤ × ℤ → ℝ × F}
    {i j : ℤ} (h : 0 ≤ d2q5LmpUpper f g α a u i j) :
    d2q5LmpUpper f g α a u i j ≤ d2q5RlmpUpper f g α a u i j := by rw [d2q5RlmpUpper_def]; linarith
theorem d2q5RlmpLower_le_d2q5RlmpUpper (f g : ℝ × F → ℝ × F) (α a : ℝ) {u : ℤ × ℤ → ℝ × F}
    {i j : ℤ} (h : 0 ≤ d2q5LmpLower f g α a u i j) :
    d2q5RlmpLower f g α a u i j ≤ d2q5RlmpUpper f g α a u i j :=
  (d2q5RlmpLower_le_d2q5LmpLower f g α a h).trans
    ((d2q5LmpLower_le_d2q5LmpUpper f g α a u i j).trans
      (d2q5LmpUpper_le_d2q5RlmpUpper f g α a (d2q5LmpUpper_nonneg f g α a h)))
theorem d2q5RlmpLower_nonneg (f g : ℝ × F → ℝ × F) (α a : ℝ) {u : ℤ × ℤ → ℝ × F} {i j : ℤ}
    (h : 0 ≤ d2q5LmpLower f g α a u i j) : 0 ≤ d2q5RlmpLower f g α a u i j := by
  rw [d2q5RlmpLower_def]; positivity
theorem d2q5RlmpLower_pos (f g : ℝ × F → ℝ × F) (α a : ℝ) {u : ℤ × ℤ → ℝ × F} {i j : ℤ}
    (h : 0 < d2q5LmpLower f g α a u i j) : 0 < d2q5RlmpLower f g α a u i j := by
  rw [d2q5RlmpLower_def]; positivity

end StencilExtremaAndBounds

/-! ### 2. Scalar Algebraic Helpers for Density Limiters -/

section ScalarLimiterHelpers

private def scalarBoundLimiter (κ ρStar μL νL μR νR dF : ℝ) : ℝ :=
  if dF = 0 then 1
  else if 0 < dF then κ * min (νR - ρStar) (ρStar - μL) / dF
  else -κ * min (ρStar - μR) (νL - ρStar) / dF

private def scalarPpLimiter (κ ρStar eps dF : ℝ) : ℝ :=
  if dF = 0 then 1 else max 0 (κ * ρStar / |dF| - eps)

private lemma scalarBoundLimiter_nonneg {κ ρStar μL νL μR νR dF : ℝ}
    (hκ : 0 ≤ κ) (hμL : μL ≤ ρStar) (hνL : ρStar ≤ νL) (hμR : μR ≤ ρStar) (hνR : ρStar ≤ νR) :
    0 ≤ scalarBoundLimiter κ ρStar μL νL μR νR dF := by
  dsimp only [scalarBoundLimiter]
  split_ifs with h0 hpos
  · exact zero_le_one
  · have hmin : 0 ≤ min (νR - ρStar) (ρStar - μL) :=
      le_min (sub_nonneg.mpr hνR) (sub_nonneg.mpr hμL)
    positivity
  · have hneg : 0 < -dF := neg_pos.mpr (lt_of_le_of_ne (not_lt.mp hpos) h0)
    have hmin : 0 ≤ min (ρStar - μR) (νL - ρStar) :=
      le_min (sub_nonneg.mpr hμR) (sub_nonneg.mpr hνL)
    rw [neg_mul, neg_div, ← div_neg]; positivity

private lemma scalarBoundLimiter_mono {κ ρStar μL₁ νL₁ μR₁ νR₁ μL₂ νL₂ μR₂ νR₂ dF : ℝ}
    (hκ : 0 ≤ κ) (hμL : μL₂ ≤ μL₁) (hνL : νL₁ ≤ νL₂) (hμR : μR₂ ≤ μR₁) (hνR : νR₁ ≤ νR₂) :
    scalarBoundLimiter κ ρStar μL₁ νL₁ μR₁ νR₁ dF ≤
      scalarBoundLimiter κ ρStar μL₂ νL₂ μR₂ νR₂ dF := by
  dsimp only [scalarBoundLimiter]
  split_ifs with h0 hpos
  · exact le_rfl
  · exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (min_le_min (by linarith) (by linarith)) hκ) hpos.le
  · have hneg : 0 < -dF := neg_pos.mpr (lt_of_le_of_ne (not_lt.mp hpos) h0)
    rw [neg_mul, neg_div, ← div_neg, neg_mul, neg_div, ← div_neg]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (min_le_min (by linarith) (by linarith)) hκ) hneg.le

private lemma scalarBoundLimiter_sub_bounds {κ ρStar μL νL μR νR dF θ : ℝ}
    (hκ : 0 < κ) (hμL : μL ≤ ρStar) (hνL : ρStar ≤ νL) (hμR : μR ≤ ρStar) (hνR : ρStar ≤ νR)
    (hθ0 : 0 ≤ θ) (hθ : θ ≤ scalarBoundLimiter κ ρStar μL νL μR νR dF) :
    μL ≤ ρStar - (θ / κ) * dF ∧ ρStar - (θ / κ) * dF ≤ νL ∧
      μR ≤ ρStar + (θ / κ) * dF ∧ ρStar + (θ / κ) * dF ≤ νR := by
  dsimp only [scalarBoundLimiter] at hθ
  split_ifs at hθ with h0 hpos
  · subst h0; simp [hμL, hνL, hμR, hνR]
  · have hprod : (θ / κ) * dF ≤ min (νR - ρStar) (ρStar - μL) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hκ, mul_comm _ κ]; exact (le_div_iff₀ hpos).mp hθ
    have hnonneg : 0 ≤ (θ / κ) * dF := by positivity
    have h1 := hprod.trans (min_le_left _ _); have h2 := hprod.trans (min_le_right _ _)
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · have hneg : 0 < -dF := neg_pos.mpr (lt_of_le_of_ne (not_lt.mp hpos) h0)
    rw [neg_mul, neg_div, ← div_neg] at hθ
    have hprod : (θ / κ) * (-dF) ≤ min (ρStar - μR) (νL - ρStar) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hκ, mul_comm _ κ]; exact (le_div_iff₀ hneg).mp hθ
    have hnonneg : 0 ≤ (θ / κ) * (-dF) := by positivity
    have h1 := hprod.trans (min_le_left _ _); have h2 := hprod.trans (min_le_right _ _)
    have hmul : (θ / κ) * dF = -((θ / κ) * (-dF)) := by ring
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private lemma scalarPpLimiter_nonneg (κ ρStar eps dF : ℝ) : 0 ≤ scalarPpLimiter κ ρStar eps dF := by
  dsimp only [scalarPpLimiter]; split_ifs; · exact zero_le_one
  · exact le_max_left _ _

private lemma scalarPpLimiter_anti_eps (κ ρStar dF : ℝ) {eps₁ eps₂ : ℝ} (h : eps₁ ≤ eps₂) :
    scalarPpLimiter κ ρStar eps₂ dF ≤ scalarPpLimiter κ ρStar eps₁ dF := by
  dsimp only [scalarPpLimiter]; split_ifs; · exact le_rfl
  · exact max_le_max_left _ (sub_le_sub_left h _)

private lemma scalarPpLimiter_sub_pos {κ ρStar eps dF θ : ℝ}
    (hκ : 0 < κ) (hρ : 0 < ρStar) (heps : 0 < eps)
    (hθ0 : 0 ≤ θ) (hθ : θ ≤ scalarPpLimiter κ ρStar eps dF) :
    0 < ρStar - (θ / κ) * dF ∧ 0 < ρStar + (θ / κ) * dF := by
  dsimp only [scalarPpLimiter] at hθ
  split_ifs at hθ with h0
  · subst h0; simp [hρ]
  · have habs : 0 < |dF| := abs_pos.mpr h0
    by_cases hmargin : κ * ρStar / |dF| - eps ≤ 0
    · rw [max_eq_left hmargin] at hθ; have hθ_eq : θ = 0 := le_antisymm hθ hθ0
      subst hθ_eq; simp [hρ]
    · push Not at hmargin; rw [max_eq_right hmargin.le] at hθ
      have hlt : θ < κ * ρStar / |dF| := by linarith
      have hbound : (θ / κ) * |dF| < ρStar := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ hκ]; have h1 := (lt_div_iff₀ habs).mp hlt; linarith
      have habs_le : |(θ / κ) * dF| ≤ (θ / κ) * |dF| := by
        rw [abs_mul, abs_of_nonneg (div_nonneg hθ0 hκ.le)]
      have h1 := neg_le_of_abs_le habs_le; have h2 := le_of_abs_le habs_le
      exact ⟨by linarith, by linarith⟩

private lemma scalarBoundLimiter_rlmp_le_pp_zero {κ ρStar μL νL μR νR dF : ℝ}
    (hκ : 0 ≤ κ) (hμL : 0 ≤ μL) (hμR : 0 ≤ μR) :
    scalarBoundLimiter κ ρStar ((999 / 1000 : ℝ) * μL) ((1001 / 1000 : ℝ) * νL)
      ((999 / 1000 : ℝ) * μR) ((1001 / 1000 : ℝ) * νR) dF ≤
      scalarPpLimiter κ ρStar 0 dF := by
  dsimp only [scalarBoundLimiter, scalarPpLimiter]
  split_ifs with h0 hpos
  · exact le_rfl
  · have hmin : min ((1001 / 1000 : ℝ) * νR - ρStar) (ρStar - (999 / 1000 : ℝ) * μL) ≤ ρStar :=
      (min_le_right _ _).trans (by linarith)
    rw [sub_zero, abs_of_pos hpos]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hmin hκ) hpos.le).trans
      (le_max_right (0 : ℝ) _)
  · have hlt : dF < 0 := lt_of_le_of_ne (not_lt.mp hpos) h0
    have hneg : 0 < -dF := neg_pos.mpr hlt
    have hmin : min (ρStar - (999 / 1000 : ℝ) * μR) ((1001 / 1000 : ℝ) * νL - ρStar) ≤ ρStar :=
      (min_le_left _ _).trans (by linarith)
    rw [sub_zero, abs_of_neg hlt, neg_mul, neg_div, ← div_neg]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hmin hκ) hneg.le).trans
      (le_max_right (0 : ℝ) _)

private lemma scalarBoundLimiter_le_pp {κ ρStar μL νL μR νR eps dF : ℝ}
    (heps : dF = 0 ∨ eps ≤ κ * ρStar / |dF| - scalarBoundLimiter κ ρStar μL νL μR νR dF) :
    scalarBoundLimiter κ ρStar μL νL μR νR dF ≤ scalarPpLimiter κ ρStar eps dF := by
  dsimp only [scalarPpLimiter]
  split_ifs with h0
  · dsimp only [scalarBoundLimiter]; split_ifs; exact le_rfl
  · rcases heps with rfl | hle
    · exact absurd rfl h0
    · linarith [le_max_right (0 : ℝ) (κ * ρStar / |dF| - eps)]

private lemma scalarBoundLimiter_le_pp_iff {κ ρStar μL νL μR νR eps dF : ℝ}
    (hdF : dF ≠ 0) (hpos : 0 < scalarBoundLimiter κ ρStar μL νL μR νR dF) :
    scalarBoundLimiter κ ρStar μL νL μR νR dF ≤ scalarPpLimiter κ ρStar eps dF ↔
      eps ≤ κ * ρStar / |dF| - scalarBoundLimiter κ ρStar μL νL μR νR dF := by
  dsimp only [scalarPpLimiter]
  split_ifs with h0
  · exact absurd h0 hdF
  · constructor
    · intro h; rcases le_max_iff.mp h with hle0 | hle <;> linarith
    · intro h; linarith [le_max_right (0 : ℝ) (κ * ρStar / |dF| - eps)]

end ScalarLimiterHelpers

/-! ### 3. General Bound-Based, LMP, and RLMP Density Flux Limiters -/

section BoundAndLmpLimiters

variable {F : Type*} [AddCommGroup F] [Module ℝ F]

/-- Bound-preserving density blending parameter $\theta_{i+1/2,j}^{\rho,n}$ at an $x$-interface
for arbitrary cell density bounds `μ, ν : ℤ × ℤ → ℝ`. -/
def d2q5BoundDensityLimiterX (f : ℝ × F → ℝ × F) (α a : ℝ) (μ ν : ℤ × ℤ → ℝ)
    (uDist : Fin 5 → ℤ × ℤ → ℝ × F) (i j : ℤ) : ℝ :=
  let dF := (d2q5SecondOrderDeltaFluxX f α a uDist i j).1
  let ρStar := (d2q5StarStateX f α a (d2q5MacroOfDist uDist) i j).1
  let κ := d2q5Kappa α a
  if dF = 0 then 1
  else if 0 < dF then κ * min (ν (i + 1, j) - ρStar) (ρStar - μ (i, j)) / dF
  else -κ * min (ρStar - μ (i + 1, j)) (ν (i, j) - ρStar) / dF

/-- Bound-preserving density blending parameter $\theta_{i,j+1/2}^{\rho,n}$ at a $y$-interface
for arbitrary cell density bounds `μ, ν : ℤ × ℤ → ℝ`. -/
def d2q5BoundDensityLimiterY (g : ℝ × F → ℝ × F) (α a : ℝ) (μ ν : ℤ × ℤ → ℝ)
    (uDist : Fin 5 → ℤ × ℤ → ℝ × F) (i j : ℤ) : ℝ :=
  let dG := (d2q5SecondOrderDeltaFluxY g α a uDist i j).1
  let ρStar := (d2q5StarStateY g α a (d2q5MacroOfDist uDist) i j).1
  let κ := d2q5Kappa α a
  if dG = 0 then 1
  else if 0 < dG then κ * min (ν (i, j + 1) - ρStar) (ρStar - μ (i, j)) / dG
  else -κ * min (ρStar - μ (i, j + 1)) (ν (i, j) - ρStar) / dG

theorem d2q5BoundDensityLimiterX_def (f : ℝ × F → ℝ × F) (α a : ℝ) (μ ν : ℤ × ℤ → ℝ)
    (uDist : Fin 5 → ℤ × ℤ → ℝ × F) (i j : ℤ) :
    d2q5BoundDensityLimiterX f α a μ ν uDist i j =
      let dF := (d2q5SecondOrderDeltaFluxX f α a uDist i j).1
      let ρStar := (d2q5StarStateX f α a (d2q5MacroOfDist uDist) i j).1
      let κ := d2q5Kappa α a
      if dF = 0 then 1
      else if 0 < dF then κ * min (ν (i + 1, j) - ρStar) (ρStar - μ (i, j)) / dF
      else -κ * min (ρStar - μ (i + 1, j)) (ν (i, j) - ρStar) / dF := rfl

theorem d2q5BoundDensityLimiterY_def (g : ℝ × F → ℝ × F) (α a : ℝ) (μ ν : ℤ × ℤ → ℝ)
    (uDist : Fin 5 → ℤ × ℤ → ℝ × F) (i j : ℤ) :
    d2q5BoundDensityLimiterY g α a μ ν uDist i j =
      let dG := (d2q5SecondOrderDeltaFluxY g α a uDist i j).1
      let ρStar := (d2q5StarStateY g α a (d2q5MacroOfDist uDist) i j).1
      let κ := d2q5Kappa α a
      if dG = 0 then 1
      else if 0 < dG then κ * min (ν (i, j + 1) - ρStar) (ρStar - μ (i, j)) / dG
      else -κ * min (ρStar - μ (i, j + 1)) (ν (i, j) - ρStar) / dG := rfl

theorem d2q5BoundDensityLimiterX_of_eq_maxwellian (f g : ℝ × F → ℝ × F)
    (α a : ℝ) (μ ν : ℤ × ℤ → ℝ) (u : ℤ × ℤ → ℝ × F) (i j : ℤ) :
    d2q5BoundDensityLimiterX f α a μ ν (fun k p ↦ d2q5Maxwellian f g α a k (u p)) i j = 1 := by
  rw [d2q5BoundDensityLimiterX_def]; simp [d2q5SecondOrderDeltaFluxX_of_eq_maxwellian]
theorem d2q5BoundDensityLimiterY_of_eq_maxwellian (f g : ℝ × F → ℝ × F)
    (α a : ℝ) (μ ν : ℤ × ℤ → ℝ) (u : ℤ × ℤ → ℝ × F) (i j : ℤ) :
    d2q5BoundDensityLimiterY g α a μ ν (fun k p ↦ d2q5Maxwellian f g α a k (u p)) i j = 1 := by
  rw [d2q5BoundDensityLimiterY_def]; simp [d2q5SecondOrderDeltaFluxY_of_eq_maxwellian]
theorem d2q5BoundDensityLimiterX_nonneg (f : ℝ × F → ℝ × F) {α a : ℝ}
    (hκ : 0 ≤ d2q5Kappa α a) (μ ν : ℤ × ℤ → ℝ) (uDist : Fin 5 → ℤ × ℤ → ℝ × F) (i j : ℤ)
    (hμL : μ (i, j) ≤ (d2q5StarStateX f α a (d2q5MacroOfDist uDist) i j).1)
    (hνL : (d2q5StarStateX f α a (d2q5MacroOfDist uDist) i j).1 ≤ ν (i, j))
    (hμR : μ (i + 1, j) ≤ (d2q5StarStateX f α a (d2q5MacroOfDist uDist) i j).1)
    (hνR : (d2q5StarStateX f α a (d2q5MacroOfDist uDist) i j).1 ≤ ν (i + 1, j)) :
    0 ≤ d2q5BoundDensityLimiterX f α a μ ν uDist i j :=
  scalarBoundLimiter_nonneg hκ hμL hνL hμR hνR
theorem d2q5BoundDensityLimiterY_nonneg (g : ℝ × F → ℝ × F) {α a : ℝ}
    (hκ : 0 ≤ d2q5Kappa α a) (μ ν : ℤ × ℤ → ℝ) (uDist : Fin 5 → ℤ × ℤ → ℝ × F) (i j : ℤ)
    (hμD : μ (i, j) ≤ (d2q5StarStateY g α a (d2q5MacroOfDist uDist) i j).1)
    (hνD : (d2q5StarStateY g α a (d2q5MacroOfDist uDist) i j).1 ≤ ν (i, j))
    (hμU : μ (i, j + 1) ≤ (d2q5StarStateY g α a (d2q5MacroOfDist uDist) i j).1)
    (hνU : (d2q5StarStateY g α a (d2q5MacroOfDist uDist) i j).1 ≤ ν (i, j + 1)) :
    0 ≤ d2q5BoundDensityLimiterY g α a μ ν uDist i j :=
  scalarBoundLimiter_nonneg hκ hμD hνD hμU hνU
theorem d2q5BoundDensityLimiterX_mono_bounds (f : ℝ × F → ℝ × F) {α a : ℝ}
    (hκ : 0 ≤ d2q5Kappa α a) {μ₁ ν₁ μ₂ ν₂ : ℤ × ℤ → ℝ}
    (uDist : Fin 5 → ℤ × ℤ → ℝ × F) (i j : ℤ)
    (hμL : μ₂ (i, j) ≤ μ₁ (i, j)) (hνL : ν₁ (i, j) ≤ ν₂ (i, j))
    (hμR : μ₂ (i + 1, j) ≤ μ₁ (i + 1, j)) (hνR : ν₁ (i + 1, j) ≤ ν₂ (i + 1, j)) :
    d2q5BoundDensityLimiterX f α a μ₁ ν₁ uDist i j ≤
      d2q5BoundDensityLimiterX f α a μ₂ ν₂ uDist i j :=
  scalarBoundLimiter_mono hκ hμL hνL hμR hνR
theorem d2q5BoundDensityLimiterY_mono_bounds (g : ℝ × F → ℝ × F) {α a : ℝ}
    (hκ : 0 ≤ d2q5Kappa α a) {μ₁ ν₁ μ₂ ν₂ : ℤ × ℤ → ℝ}
    (uDist : Fin 5 → ℤ × ℤ → ℝ × F) (i j : ℤ)
    (hμD : μ₂ (i, j) ≤ μ₁ (i, j)) (hνD : ν₁ (i, j) ≤ ν₂ (i, j))
    (hμU : μ₂ (i, j + 1) ≤ μ₁ (i, j + 1)) (hνU : ν₁ (i, j + 1) ≤ ν₂ (i, j + 1)) :
    d2q5BoundDensityLimiterY g α a μ₁ ν₁ uDist i j ≤
      d2q5BoundDensityLimiterY g α a μ₂ ν₂ uDist i j :=
  scalarBoundLimiter_mono hκ hμD hνD hμU hνU

/-- Sub-state density containment at an $x$-interface for `0 ≤ θx (i, j) ≤
d2q5BoundDensityLimiterX f α a μ ν uDist i j`. -/
theorem d2q5BlendedSubStateX_fst_mem_bounds_of_le (f : ℝ × F → ℝ × F) {α a : ℝ}
    (hκ : 0 < d2q5Kappa α a) (μ ν : ℤ × ℤ → ℝ) (θx : ℤ × ℤ → ℝ)
    (uDist : Fin 5 → ℤ × ℤ → ℝ × F) (i j : ℤ)
    (hμL : μ (i, j) ≤ (d2q5StarStateX f α a (d2q5MacroOfDist uDist) i j).1)
    (hνL : (d2q5StarStateX f α a (d2q5MacroOfDist uDist) i j).1 ≤ ν (i, j))
    (hμR : μ (i + 1, j) ≤ (d2q5StarStateX f α a (d2q5MacroOfDist uDist) i j).1)
    (hνR : (d2q5StarStateX f α a (d2q5MacroOfDist uDist) i j).1 ≤ ν (i + 1, j))
    (hθ0 : 0 ≤ θx (i, j)) (hθ : θx (i, j) ≤ d2q5BoundDensityLimiterX f α a μ ν uDist i j) :
    (μ (i, j) ≤ (d2q5BlendedSubStateX1 f α a θx uDist i j).1 ∧
      (d2q5BlendedSubStateX1 f α a θx uDist i j).1 ≤ ν (i, j)) ∧
    (μ (i + 1, j) ≤ (d2q5BlendedSubStateX2 f α a θx uDist i j).1 ∧
      (d2q5BlendedSubStateX2 f α a θx uDist i j).1 ≤ ν (i + 1, j)) := by
  have hb := scalarBoundLimiter_sub_bounds hκ hμL hνL hμR hνR hθ0 hθ
  simp only [d2q5BlendedSubStateX1_def, d2q5BlendedSubStateX2_def, Prod.fst_sub, Prod.fst_add,
    Prod.smul_fst, smul_eq_mul]
  exact ⟨⟨hb.1, hb.2.1⟩, hb.2.2⟩

/-- Sub-state density containment at a $y$-interface for `0 ≤ θy (i, j) ≤
d2q5BoundDensityLimiterY g α a μ ν uDist i j`. -/
theorem d2q5BlendedSubStateY_fst_mem_bounds_of_le (g : ℝ × F → ℝ × F) {α a : ℝ}
    (hκ : 0 < d2q5Kappa α a) (μ ν : ℤ × ℤ → ℝ) (θy : ℤ × ℤ → ℝ)
    (uDist : Fin 5 → ℤ × ℤ → ℝ × F) (i j : ℤ)
    (hμD : μ (i, j) ≤ (d2q5StarStateY g α a (d2q5MacroOfDist uDist) i j).1)
    (hνD : (d2q5StarStateY g α a (d2q5MacroOfDist uDist) i j).1 ≤ ν (i, j))
    (hμU : μ (i, j + 1) ≤ (d2q5StarStateY g α a (d2q5MacroOfDist uDist) i j).1)
    (hνU : (d2q5StarStateY g α a (d2q5MacroOfDist uDist) i j).1 ≤ ν (i, j + 1))
    (hθ0 : 0 ≤ θy (i, j)) (hθ : θy (i, j) ≤ d2q5BoundDensityLimiterY g α a μ ν uDist i j) :
    (μ (i, j) ≤ (d2q5BlendedSubStateY3 g α a θy uDist i j).1 ∧
      (d2q5BlendedSubStateY3 g α a θy uDist i j).1 ≤ ν (i, j)) ∧
    (μ (i, j + 1) ≤ (d2q5BlendedSubStateY4 g α a θy uDist i j).1 ∧
      (d2q5BlendedSubStateY4 g α a θy uDist i j).1 ≤ ν (i, j + 1)) := by
  have hb := scalarBoundLimiter_sub_bounds hκ hμD hνD hμU hνU hθ0 hθ
  simp only [d2q5BlendedSubStateY3_def, d2q5BlendedSubStateY4_def, Prod.fst_sub, Prod.fst_add,
    Prod.smul_fst, smul_eq_mul]
  exact ⟨⟨hb.1, hb.2.1⟩, hb.2.2⟩

private lemma convex_density_slab (μ₀ ν₀ : ℝ) :
    Convex ℝ {w : ℝ × F | μ₀ ≤ w.1 ∧ w.1 ≤ ν₀} := by
  rintro x hx y hy a b ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, smul_eq_mul] at hx hy ⊢
  have h1 : a * μ₀ ≤ a * x.1 := mul_le_mul_of_nonneg_left hx.1 ha
  have h2 : b * μ₀ ≤ b * y.1 := mul_le_mul_of_nonneg_left hy.1 hb
  have h3 : a * x.1 ≤ a * ν₀ := mul_le_mul_of_nonneg_left hx.2 ha
  have h4 : b * y.1 ≤ b * ν₀ := mul_le_mul_of_nonneg_left hy.2 hb
  exact ⟨by linarith [show (a + b) * μ₀ = μ₀ by rw [hab, one_mul]],
    by linarith [show (a + b) * ν₀ = ν₀ by rw [hab, one_mul]]⟩

/-- Macroscopic density bound preservation for arbitrary cell bounds `μ, ν` and any blending
parameters `θx, θy` bounded between `0` and `d2q5BoundDensityLimiterX` / `Y`. -/
theorem d2q5BlendedMacroStep_fst_mem_bounds_of_le (f g : ℝ × F → ℝ × F) {α a : ℝ}
    (hαlo : 1 / 2 ≤ α) (hαhi : α < 1) (ha : 0 < a) (μ ν : ℤ × ℤ → ℝ) (θx θy : ℤ × ℤ → ℝ)
    (uDist : Fin 5 → ℤ × ℤ → ℝ × F) (i j : ℤ)
    (hC : μ (i, j) ≤ (d2q5MacroOfDist uDist (i, j)).1 ∧ (d2q5MacroOfDist uDist (i, j)).1 ≤ ν (i, j))
    (hXL : μ (i - 1, j) ≤ (d2q5StarStateX f α a (d2q5MacroOfDist uDist) (i - 1) j).1 ∧
      (d2q5StarStateX f α a (d2q5MacroOfDist uDist) (i - 1) j).1 ≤ ν (i - 1, j) ∧
      μ (i, j) ≤ (d2q5StarStateX f α a (d2q5MacroOfDist uDist) (i - 1) j).1 ∧
      (d2q5StarStateX f α a (d2q5MacroOfDist uDist) (i - 1) j).1 ≤ ν (i, j))
    (hXR : μ (i, j) ≤ (d2q5StarStateX f α a (d2q5MacroOfDist uDist) i j).1 ∧
      (d2q5StarStateX f α a (d2q5MacroOfDist uDist) i j).1 ≤ ν (i, j) ∧
      μ (i + 1, j) ≤ (d2q5StarStateX f α a (d2q5MacroOfDist uDist) i j).1 ∧
      (d2q5StarStateX f α a (d2q5MacroOfDist uDist) i j).1 ≤ ν (i + 1, j))
    (hYD : μ (i, j - 1) ≤ (d2q5StarStateY g α a (d2q5MacroOfDist uDist) i (j - 1)).1 ∧
      (d2q5StarStateY g α a (d2q5MacroOfDist uDist) i (j - 1)).1 ≤ ν (i, j - 1) ∧
      μ (i, j) ≤ (d2q5StarStateY g α a (d2q5MacroOfDist uDist) i (j - 1)).1 ∧
      (d2q5StarStateY g α a (d2q5MacroOfDist uDist) i (j - 1)).1 ≤ ν (i, j))
    (hYU : μ (i, j) ≤ (d2q5StarStateY g α a (d2q5MacroOfDist uDist) i j).1 ∧
      (d2q5StarStateY g α a (d2q5MacroOfDist uDist) i j).1 ≤ ν (i, j) ∧
      μ (i, j + 1) ≤ (d2q5StarStateY g α a (d2q5MacroOfDist uDist) i j).1 ∧
      (d2q5StarStateY g α a (d2q5MacroOfDist uDist) i j).1 ≤ ν (i, j + 1))
    (hθxL0 : 0 ≤ θx (i - 1, j))
    (hθxL : θx (i - 1, j) ≤ d2q5BoundDensityLimiterX f α a μ ν uDist (i - 1) j)
    (hθxR0 : 0 ≤ θx (i, j)) (hθxR : θx (i, j) ≤ d2q5BoundDensityLimiterX f α a μ ν uDist i j)
    (hθyD0 : 0 ≤ θy (i, j - 1))
    (hθyD : θy (i, j - 1) ≤ d2q5BoundDensityLimiterY g α a μ ν uDist i (j - 1))
    (hθyU0 : 0 ≤ θy (i, j)) (hθyU : θy (i, j) ≤ d2q5BoundDensityLimiterY g α a μ ν uDist i j) :
    μ (i, j) ≤ (d2q5BlendedMacroStep f g α a θx θy uDist i j).1 ∧
      (d2q5BlendedMacroStep f g α a θx θy uDist i j).1 ≤ ν (i, j) := by
  have hκ : 0 < d2q5Kappa α a := d2q5Kappa_pos ha hαhi
  have hxR := (d2q5BlendedSubStateX_fst_mem_bounds_of_le f hκ μ ν θx uDist i j
    hXR.1 hXR.2.1 hXR.2.2.1 hXR.2.2.2 hθxR0 hθxR).1
  have hxL := (d2q5BlendedSubStateX_fst_mem_bounds_of_le f hκ μ ν θx uDist (i - 1) j
    hXL.1 hXL.2.1 (by simpa only [sub_add_cancel] using hXL.2.2.1)
    (by simpa only [sub_add_cancel] using hXL.2.2.2) hθxL0 hθxL).2
  have hxL' : μ (i, j) ≤ (d2q5BlendedSubStateX2 f α a θx uDist (i - 1) j).1 ∧
      (d2q5BlendedSubStateX2 f α a θx uDist (i - 1) j).1 ≤ ν (i, j) := by
    simpa only [sub_add_cancel] using hxL
  have hyU := (d2q5BlendedSubStateY_fst_mem_bounds_of_le g hκ μ ν θy uDist i j
    hYU.1 hYU.2.1 hYU.2.2.1 hYU.2.2.2 hθyU0 hθyU).1
  have hyD := (d2q5BlendedSubStateY_fst_mem_bounds_of_le g hκ μ ν θy uDist i (j - 1)
    hYD.1 hYD.2.1 (by simpa only [sub_add_cancel] using hYD.2.2.1)
    (by simpa only [sub_add_cancel] using hYD.2.2.2) hθyD0 hθyD).2
  have hyD' : μ (i, j) ≤ (d2q5BlendedSubStateY4 g α a θy uDist i (j - 1)).1 ∧
      (d2q5BlendedSubStateY4 g α a θy uDist i (j - 1)).1 ≤ ν (i, j) := by
    simpa only [sub_add_cancel] using hyD
  exact d2q5BlendedMacroStep_mem_convex
    (convex_density_slab (μ (i, j)) (ν (i, j))) f g hαlo hαhi ha.ne' θx θy
    hC hxR hxL' hyU hyD'

/-- LMP density blending parameter $\left(\theta_{i+1/2,j}^{\rho,n}\right)_{\mathrm{LMP}}$. -/
def d2q5LmpDensityLimiterX (f g : ℝ × F → ℝ × F) (α a : ℝ)
    (uDist : Fin 5 → ℤ × ℤ → ℝ × F) (i j : ℤ) : ℝ :=
  d2q5BoundDensityLimiterX f α a
    (fun p ↦ d2q5LmpLower f g α a (d2q5MacroOfDist uDist) p.1 p.2)
    (fun p ↦ d2q5LmpUpper f g α a (d2q5MacroOfDist uDist) p.1 p.2) uDist i j

/-- LMP density blending parameter $\left(\theta_{i,j+1/2}^{\rho,n}\right)_{\mathrm{LMP}}$. -/
def d2q5LmpDensityLimiterY (f g : ℝ × F → ℝ × F) (α a : ℝ)
    (uDist : Fin 5 → ℤ × ℤ → ℝ × F) (i j : ℤ) : ℝ :=
  d2q5BoundDensityLimiterY g α a
    (fun p ↦ d2q5LmpLower f g α a (d2q5MacroOfDist uDist) p.1 p.2)
    (fun p ↦ d2q5LmpUpper f g α a (d2q5MacroOfDist uDist) p.1 p.2) uDist i j

/-- RLMP density blending parameter $\left(\theta_{i+1/2,j}^{\rho,n}\right)_{\mathrm{RLMP}}$. -/
def d2q5RlmpDensityLimiterX (f g : ℝ × F → ℝ × F) (α a : ℝ)
    (uDist : Fin 5 → ℤ × ℤ → ℝ × F) (i j : ℤ) : ℝ :=
  d2q5BoundDensityLimiterX f α a
    (fun p ↦ d2q5RlmpLower f g α a (d2q5MacroOfDist uDist) p.1 p.2)
    (fun p ↦ d2q5RlmpUpper f g α a (d2q5MacroOfDist uDist) p.1 p.2) uDist i j

/-- RLMP density blending parameter $\left(\theta_{i,j+1/2}^{\rho,n}\right)_{\mathrm{RLMP}}$. -/
def d2q5RlmpDensityLimiterY (f g : ℝ × F → ℝ × F) (α a : ℝ)
    (uDist : Fin 5 → ℤ × ℤ → ℝ × F) (i j : ℤ) : ℝ :=
  d2q5BoundDensityLimiterY g α a
    (fun p ↦ d2q5RlmpLower f g α a (d2q5MacroOfDist uDist) p.1 p.2)
    (fun p ↦ d2q5RlmpUpper f g α a (d2q5MacroOfDist uDist) p.1 p.2) uDist i j

theorem d2q5LmpDensityLimiterX_def (f g : ℝ × F → ℝ × F) (α a : ℝ)
    (uDist : Fin 5 → ℤ × ℤ → ℝ × F) (i j : ℤ) :
    d2q5LmpDensityLimiterX f g α a uDist i j = d2q5BoundDensityLimiterX f α a
      (fun p ↦ d2q5LmpLower f g α a (d2q5MacroOfDist uDist) p.1 p.2)
      (fun p ↦ d2q5LmpUpper f g α a (d2q5MacroOfDist uDist) p.1 p.2) uDist i j := rfl
theorem d2q5LmpDensityLimiterY_def (f g : ℝ × F → ℝ × F) (α a : ℝ)
    (uDist : Fin 5 → ℤ × ℤ → ℝ × F) (i j : ℤ) :
    d2q5LmpDensityLimiterY f g α a uDist i j = d2q5BoundDensityLimiterY g α a
      (fun p ↦ d2q5LmpLower f g α a (d2q5MacroOfDist uDist) p.1 p.2)
      (fun p ↦ d2q5LmpUpper f g α a (d2q5MacroOfDist uDist) p.1 p.2) uDist i j := rfl
theorem d2q5RlmpDensityLimiterX_def (f g : ℝ × F → ℝ × F) (α a : ℝ)
    (uDist : Fin 5 → ℤ × ℤ → ℝ × F) (i j : ℤ) :
    d2q5RlmpDensityLimiterX f g α a uDist i j = d2q5BoundDensityLimiterX f α a
      (fun p ↦ d2q5RlmpLower f g α a (d2q5MacroOfDist uDist) p.1 p.2)
      (fun p ↦ d2q5RlmpUpper f g α a (d2q5MacroOfDist uDist) p.1 p.2) uDist i j := rfl
theorem d2q5RlmpDensityLimiterY_def (f g : ℝ × F → ℝ × F) (α a : ℝ)
    (uDist : Fin 5 → ℤ × ℤ → ℝ × F) (i j : ℤ) :
    d2q5RlmpDensityLimiterY f g α a uDist i j = d2q5BoundDensityLimiterY g α a
      (fun p ↦ d2q5RlmpLower f g α a (d2q5MacroOfDist uDist) p.1 p.2)
      (fun p ↦ d2q5RlmpUpper f g α a (d2q5MacroOfDist uDist) p.1 p.2) uDist i j := rfl
theorem d2q5LmpDensityLimiterX_of_eq_maxwellian (f g : ℝ × F → ℝ × F)
    (α a : ℝ) (u : ℤ × ℤ → ℝ × F) (i j : ℤ) :
    d2q5LmpDensityLimiterX f g α a (fun k p ↦ d2q5Maxwellian f g α a k (u p)) i j = 1 :=
  d2q5BoundDensityLimiterX_of_eq_maxwellian f g α a _ _ u i j
theorem d2q5LmpDensityLimiterY_of_eq_maxwellian (f g : ℝ × F → ℝ × F)
    (α a : ℝ) (u : ℤ × ℤ → ℝ × F) (i j : ℤ) :
    d2q5LmpDensityLimiterY f g α a (fun k p ↦ d2q5Maxwellian f g α a k (u p)) i j = 1 :=
  d2q5BoundDensityLimiterY_of_eq_maxwellian f g α a _ _ u i j
theorem d2q5RlmpDensityLimiterX_of_eq_maxwellian (f g : ℝ × F → ℝ × F)
    (α a : ℝ) (u : ℤ × ℤ → ℝ × F) (i j : ℤ) :
    d2q5RlmpDensityLimiterX f g α a (fun k p ↦ d2q5Maxwellian f g α a k (u p)) i j = 1 :=
  d2q5BoundDensityLimiterX_of_eq_maxwellian f g α a _ _ u i j
theorem d2q5RlmpDensityLimiterY_of_eq_maxwellian (f g : ℝ × F → ℝ × F)
    (α a : ℝ) (u : ℤ × ℤ → ℝ × F) (i j : ℤ) :
    d2q5RlmpDensityLimiterY f g α a (fun k p ↦ d2q5Maxwellian f g α a k (u p)) i j = 1 :=
  d2q5BoundDensityLimiterY_of_eq_maxwellian f g α a _ _ u i j

private lemma lmp_interface_X (f g : ℝ × F → ℝ × F) (α a : ℝ)
    (uDist : Fin 5 → ℤ × ℤ → ℝ × F) (i j : ℤ) :
    d2q5LmpLower f g α a (d2q5MacroOfDist uDist) i j ≤
      (d2q5StarStateX f α a (d2q5MacroOfDist uDist) i j).1 ∧
    (d2q5StarStateX f α a (d2q5MacroOfDist uDist) i j).1 ≤
      d2q5LmpUpper f g α a (d2q5MacroOfDist uDist) i j ∧
    d2q5LmpLower f g α a (d2q5MacroOfDist uDist) (i + 1) j ≤
      (d2q5StarStateX f α a (d2q5MacroOfDist uDist) i j).1 ∧
    (d2q5StarStateX f α a (d2q5MacroOfDist uDist) i j).1 ≤
      d2q5LmpUpper f g α a (d2q5MacroOfDist uDist) (i + 1) j :=
  ⟨(d2q5LmpLower_le_stencil f g α a _ i j).2.2.1, (stencil_le_d2q5LmpUpper f g α a _ i j).2.2.1,
    d2q5LmpLower_add_one_x_le_starX f g α a _ i j, starX_le_d2q5LmpUpper_add_one_x f g α a _ i j⟩

private lemma lmp_interface_Y (f g : ℝ × F → ℝ × F) (α a : ℝ)
    (uDist : Fin 5 → ℤ × ℤ → ℝ × F) (i j : ℤ) :
    d2q5LmpLower f g α a (d2q5MacroOfDist uDist) i j ≤
      (d2q5StarStateY g α a (d2q5MacroOfDist uDist) i j).1 ∧
    (d2q5StarStateY g α a (d2q5MacroOfDist uDist) i j).1 ≤
      d2q5LmpUpper f g α a (d2q5MacroOfDist uDist) i j ∧
    d2q5LmpLower f g α a (d2q5MacroOfDist uDist) i (j + 1) ≤
      (d2q5StarStateY g α a (d2q5MacroOfDist uDist) i j).1 ∧
    (d2q5StarStateY g α a (d2q5MacroOfDist uDist) i j).1 ≤
      d2q5LmpUpper f g α a (d2q5MacroOfDist uDist) i (j + 1) :=
  ⟨(d2q5LmpLower_le_stencil f g α a _ i j).2.2.2.2,
    (stencil_le_d2q5LmpUpper f g α a _ i j).2.2.2.2,
    d2q5LmpLower_add_one_y_le_starY f g α a _ i j, starY_le_d2q5LmpUpper_add_one_y f g α a _ i j⟩

private lemma rlmp_interface_X (f g : ℝ × F → ℝ × F) (α a : ℝ)
    (uDist : Fin 5 → ℤ × ℤ → ℝ × F) (i j : ℤ)
    (hC : 0 ≤ d2q5LmpLower f g α a (d2q5MacroOfDist uDist) i j)
    (hR : 0 ≤ d2q5LmpLower f g α a (d2q5MacroOfDist uDist) (i + 1) j) :
    d2q5RlmpLower f g α a (d2q5MacroOfDist uDist) i j ≤
      (d2q5StarStateX f α a (d2q5MacroOfDist uDist) i j).1 ∧
    (d2q5StarStateX f α a (d2q5MacroOfDist uDist) i j).1 ≤
      d2q5RlmpUpper f g α a (d2q5MacroOfDist uDist) i j ∧
    d2q5RlmpLower f g α a (d2q5MacroOfDist uDist) (i + 1) j ≤
      (d2q5StarStateX f α a (d2q5MacroOfDist uDist) i j).1 ∧
    (d2q5StarStateX f α a (d2q5MacroOfDist uDist) i j).1 ≤
      d2q5RlmpUpper f g α a (d2q5MacroOfDist uDist) (i + 1) j := by
  have hb := lmp_interface_X f g α a uDist i j
  exact ⟨(d2q5RlmpLower_le_d2q5LmpLower f g α a hC).trans hb.1,
    hb.2.1.trans (d2q5LmpUpper_le_d2q5RlmpUpper f g α a (d2q5LmpUpper_nonneg f g α a hC)),
    (d2q5RlmpLower_le_d2q5LmpLower f g α a hR).trans hb.2.2.1,
    hb.2.2.2.trans (d2q5LmpUpper_le_d2q5RlmpUpper f g α a (d2q5LmpUpper_nonneg f g α a hR))⟩

private lemma rlmp_interface_Y (f g : ℝ × F → ℝ × F) (α a : ℝ)
    (uDist : Fin 5 → ℤ × ℤ → ℝ × F) (i j : ℤ)
    (hC : 0 ≤ d2q5LmpLower f g α a (d2q5MacroOfDist uDist) i j)
    (hU : 0 ≤ d2q5LmpLower f g α a (d2q5MacroOfDist uDist) i (j + 1)) :
    d2q5RlmpLower f g α a (d2q5MacroOfDist uDist) i j ≤
      (d2q5StarStateY g α a (d2q5MacroOfDist uDist) i j).1 ∧
    (d2q5StarStateY g α a (d2q5MacroOfDist uDist) i j).1 ≤
      d2q5RlmpUpper f g α a (d2q5MacroOfDist uDist) i j ∧
    d2q5RlmpLower f g α a (d2q5MacroOfDist uDist) i (j + 1) ≤
      (d2q5StarStateY g α a (d2q5MacroOfDist uDist) i j).1 ∧
    (d2q5StarStateY g α a (d2q5MacroOfDist uDist) i j).1 ≤
      d2q5RlmpUpper f g α a (d2q5MacroOfDist uDist) i (j + 1) := by
  have hb := lmp_interface_Y f g α a uDist i j
  exact ⟨(d2q5RlmpLower_le_d2q5LmpLower f g α a hC).trans hb.1,
    hb.2.1.trans (d2q5LmpUpper_le_d2q5RlmpUpper f g α a (d2q5LmpUpper_nonneg f g α a hC)),
    (d2q5RlmpLower_le_d2q5LmpLower f g α a hU).trans hb.2.2.1,
    hb.2.2.2.trans (d2q5LmpUpper_le_d2q5RlmpUpper f g α a (d2q5LmpUpper_nonneg f g α a hU))⟩

theorem d2q5LmpDensityLimiterX_nonneg (f g : ℝ × F → ℝ × F) {α a : ℝ}
    (hκ : 0 ≤ d2q5Kappa α a) (uDist : Fin 5 → ℤ × ℤ → ℝ × F) (i j : ℤ) :
    0 ≤ d2q5LmpDensityLimiterX f g α a uDist i j :=
  let hb := lmp_interface_X f g α a uDist i j
  d2q5BoundDensityLimiterX_nonneg f hκ _ _ uDist i j hb.1 hb.2.1 hb.2.2.1 hb.2.2.2
theorem d2q5LmpDensityLimiterY_nonneg (f g : ℝ × F → ℝ × F) {α a : ℝ}
    (hκ : 0 ≤ d2q5Kappa α a) (uDist : Fin 5 → ℤ × ℤ → ℝ × F) (i j : ℤ) :
    0 ≤ d2q5LmpDensityLimiterY f g α a uDist i j :=
  let hb := lmp_interface_Y f g α a uDist i j
  d2q5BoundDensityLimiterY_nonneg g hκ _ _ uDist i j hb.1 hb.2.1 hb.2.2.1 hb.2.2.2
theorem d2q5RlmpDensityLimiterX_nonneg (f g : ℝ × F → ℝ × F) {α a : ℝ}
    (hκ : 0 ≤ d2q5Kappa α a) (uDist : Fin 5 → ℤ × ℤ → ℝ × F) (i j : ℤ)
    (hC : 0 ≤ d2q5LmpLower f g α a (d2q5MacroOfDist uDist) i j)
    (hR : 0 ≤ d2q5LmpLower f g α a (d2q5MacroOfDist uDist) (i + 1) j) :
    0 ≤ d2q5RlmpDensityLimiterX f g α a uDist i j :=
  let hb := rlmp_interface_X f g α a uDist i j hC hR
  d2q5BoundDensityLimiterX_nonneg f hκ _ _ uDist i j hb.1 hb.2.1 hb.2.2.1 hb.2.2.2
theorem d2q5RlmpDensityLimiterY_nonneg (f g : ℝ × F → ℝ × F) {α a : ℝ}
    (hκ : 0 ≤ d2q5Kappa α a) (uDist : Fin 5 → ℤ × ℤ → ℝ × F) (i j : ℤ)
    (hC : 0 ≤ d2q5LmpLower f g α a (d2q5MacroOfDist uDist) i j)
    (hU : 0 ≤ d2q5LmpLower f g α a (d2q5MacroOfDist uDist) i (j + 1)) :
    0 ≤ d2q5RlmpDensityLimiterY f g α a uDist i j :=
  let hb := rlmp_interface_Y f g α a uDist i j hC hU
  d2q5BoundDensityLimiterY_nonneg g hκ _ _ uDist i j hb.1 hb.2.1 hb.2.2.1 hb.2.2.2

theorem d2q5BlendedSubStateX_fst_mem_lmp (f g : ℝ × F → ℝ × F) {α a : ℝ}
    (hκ : 0 < d2q5Kappa α a) (uDist : Fin 5 → ℤ × ℤ → ℝ × F) (i j : ℤ) :
    (d2q5LmpLower f g α a (d2q5MacroOfDist uDist) i j ≤
        (d2q5BlendedSubStateX1 f α a
          (fun p ↦ d2q5LmpDensityLimiterX f g α a uDist p.1 p.2) uDist i j).1 ∧
      (d2q5BlendedSubStateX1 f α a
          (fun p ↦ d2q5LmpDensityLimiterX f g α a uDist p.1 p.2) uDist i j).1 ≤
        d2q5LmpUpper f g α a (d2q5MacroOfDist uDist) i j) ∧
    (d2q5LmpLower f g α a (d2q5MacroOfDist uDist) (i + 1) j ≤
        (d2q5BlendedSubStateX2 f α a
          (fun p ↦ d2q5LmpDensityLimiterX f g α a uDist p.1 p.2) uDist i j).1 ∧
      (d2q5BlendedSubStateX2 f α a
          (fun p ↦ d2q5LmpDensityLimiterX f g α a uDist p.1 p.2) uDist i j).1 ≤
        d2q5LmpUpper f g α a (d2q5MacroOfDist uDist) (i + 1) j) :=
  let hb := lmp_interface_X f g α a uDist i j
  d2q5BlendedSubStateX_fst_mem_bounds_of_le f hκ
    (fun p ↦ d2q5LmpLower f g α a (d2q5MacroOfDist uDist) p.1 p.2)
    (fun p ↦ d2q5LmpUpper f g α a (d2q5MacroOfDist uDist) p.1 p.2)
    (fun p ↦ d2q5LmpDensityLimiterX f g α a uDist p.1 p.2)
    uDist i j hb.1 hb.2.1 hb.2.2.1 hb.2.2.2
    (d2q5LmpDensityLimiterX_nonneg f g hκ.le uDist i j)
    (le_of_eq (d2q5LmpDensityLimiterX_def _ _ _ _ _ _ _))

theorem d2q5BlendedSubStateY_fst_mem_lmp (f g : ℝ × F → ℝ × F) {α a : ℝ}
    (hκ : 0 < d2q5Kappa α a) (uDist : Fin 5 → ℤ × ℤ → ℝ × F) (i j : ℤ) :
    (d2q5LmpLower f g α a (d2q5MacroOfDist uDist) i j ≤
        (d2q5BlendedSubStateY3 g α a
          (fun p ↦ d2q5LmpDensityLimiterY f g α a uDist p.1 p.2) uDist i j).1 ∧
      (d2q5BlendedSubStateY3 g α a
          (fun p ↦ d2q5LmpDensityLimiterY f g α a uDist p.1 p.2) uDist i j).1 ≤
        d2q5LmpUpper f g α a (d2q5MacroOfDist uDist) i j) ∧
    (d2q5LmpLower f g α a (d2q5MacroOfDist uDist) i (j + 1) ≤
        (d2q5BlendedSubStateY4 g α a
          (fun p ↦ d2q5LmpDensityLimiterY f g α a uDist p.1 p.2) uDist i j).1 ∧
      (d2q5BlendedSubStateY4 g α a
          (fun p ↦ d2q5LmpDensityLimiterY f g α a uDist p.1 p.2) uDist i j).1 ≤
        d2q5LmpUpper f g α a (d2q5MacroOfDist uDist) i (j + 1)) :=
  let hb := lmp_interface_Y f g α a uDist i j
  d2q5BlendedSubStateY_fst_mem_bounds_of_le g hκ
    (fun p ↦ d2q5LmpLower f g α a (d2q5MacroOfDist uDist) p.1 p.2)
    (fun p ↦ d2q5LmpUpper f g α a (d2q5MacroOfDist uDist) p.1 p.2)
    (fun p ↦ d2q5LmpDensityLimiterY f g α a uDist p.1 p.2)
    uDist i j hb.1 hb.2.1 hb.2.2.1 hb.2.2.2
    (d2q5LmpDensityLimiterY_nonneg f g hκ.le uDist i j)
    (le_of_eq (d2q5LmpDensityLimiterY_def _ _ _ _ _ _ _))

/-- **Macroscopic LMP preservation for damped blending parameters**: for `1 / 2 ≤ α < 1`, `0 < a`,
and any `0 ≤ θx ≤ d2q5LmpDensityLimiterX`, `0 ≤ θy ≤ d2q5LmpDensityLimiterY`, the updated
macroscopic density lies in `[d2q5LmpLower, d2q5LmpUpper]`. -/
theorem d2q5BlendedMacroStep_lmp_density_of_le (f g : ℝ × F → ℝ × F) {α a : ℝ}
    (hαlo : 1 / 2 ≤ α) (hαhi : α < 1) (ha : 0 < a) (θx θy : ℤ × ℤ → ℝ)
    (uDist : Fin 5 → ℤ × ℤ → ℝ × F) (i j : ℤ)
    (hθxL0 : 0 ≤ θx (i - 1, j))
    (hθxL : θx (i - 1, j) ≤ d2q5LmpDensityLimiterX f g α a uDist (i - 1) j)
    (hθxR0 : 0 ≤ θx (i, j)) (hθxR : θx (i, j) ≤ d2q5LmpDensityLimiterX f g α a uDist i j)
    (hθyD0 : 0 ≤ θy (i, j - 1))
    (hθyD : θy (i, j - 1) ≤ d2q5LmpDensityLimiterY f g α a uDist i (j - 1))
    (hθyU0 : 0 ≤ θy (i, j)) (hθyU : θy (i, j) ≤ d2q5LmpDensityLimiterY f g α a uDist i j) :
    d2q5LmpLower f g α a (d2q5MacroOfDist uDist) i j ≤
      (d2q5BlendedMacroStep f g α a θx θy uDist i j).1 ∧
    (d2q5BlendedMacroStep f g α a θx θy uDist i j).1 ≤
      d2q5LmpUpper f g α a (d2q5MacroOfDist uDist) i j := by
  have hxL := lmp_interface_X f g α a uDist (i - 1) j
  have hxR := lmp_interface_X f g α a uDist i j
  have hyD := lmp_interface_Y f g α a uDist i (j - 1)
  have hyU := lmp_interface_Y f g α a uDist i j
  exact d2q5BlendedMacroStep_fst_mem_bounds_of_le f g hαlo hαhi ha _ _ θx θy uDist i j
    ⟨(d2q5LmpLower_le_stencil f g α a _ i j).1, (stencil_le_d2q5LmpUpper f g α a _ i j).1⟩
    ⟨hxL.1, hxL.2.1, by simpa only [sub_add_cancel] using hxL.2.2.1,
      by simpa only [sub_add_cancel] using hxL.2.2.2⟩
    hxR
    ⟨hyD.1, hyD.2.1, by simpa only [sub_add_cancel] using hyD.2.2.1,
      by simpa only [sub_add_cancel] using hyD.2.2.2⟩
    hyU hθxL0 hθxL hθxR0 hθxR hθyD0 hθyD hθyU0 hθyU

/-- **Macroscopic local maximum principle (LMP) theorem**: for `1 / 2 ≤ α < 1` and `0 < a`, the
blended D2Q5 scheme with `d2q5LmpDensityLimiterX` and `d2q5LmpDensityLimiterY` satisfies
$\mu_{i,j}^n \le \rho_{i,j}^{n+1} \le \nu_{i,j}^n$. -/
theorem d2q5BlendedMacroStep_lmp_density (f g : ℝ × F → ℝ × F) {α a : ℝ}
    (hαlo : 1 / 2 ≤ α) (hαhi : α < 1) (ha : 0 < a) (uDist : Fin 5 → ℤ × ℤ → ℝ × F) (i j : ℤ) :
    d2q5LmpLower f g α a (d2q5MacroOfDist uDist) i j ≤
      (d2q5BlendedMacroStep f g α a
        (fun p ↦ d2q5LmpDensityLimiterX f g α a uDist p.1 p.2)
        (fun p ↦ d2q5LmpDensityLimiterY f g α a uDist p.1 p.2) uDist i j).1 ∧
    (d2q5BlendedMacroStep f g α a
        (fun p ↦ d2q5LmpDensityLimiterX f g α a uDist p.1 p.2)
        (fun p ↦ d2q5LmpDensityLimiterY f g α a uDist p.1 p.2) uDist i j).1 ≤
      d2q5LmpUpper f g α a (d2q5MacroOfDist uDist) i j := by
  have hκ := (d2q5Kappa_pos ha hαhi).le
  exact d2q5BlendedMacroStep_lmp_density_of_le f g hαlo hαhi ha _ _ uDist i j
    (d2q5LmpDensityLimiterX_nonneg f g hκ uDist (i - 1) j) le_rfl
    (d2q5LmpDensityLimiterX_nonneg f g hκ uDist i j) le_rfl
    (d2q5LmpDensityLimiterY_nonneg f g hκ uDist i (j - 1)) le_rfl
    (d2q5LmpDensityLimiterY_nonneg f g hκ uDist i j) le_rfl

theorem d2q5BlendedSubStateX_fst_mem_rlmp (f g : ℝ × F → ℝ × F) {α a : ℝ}
    (hκ : 0 < d2q5Kappa α a) (uDist : Fin 5 → ℤ × ℤ → ℝ × F) (i j : ℤ)
    (hC : 0 ≤ d2q5LmpLower f g α a (d2q5MacroOfDist uDist) i j)
    (hR : 0 ≤ d2q5LmpLower f g α a (d2q5MacroOfDist uDist) (i + 1) j) :
    (d2q5RlmpLower f g α a (d2q5MacroOfDist uDist) i j ≤
        (d2q5BlendedSubStateX1 f α a
          (fun p ↦ d2q5RlmpDensityLimiterX f g α a uDist p.1 p.2) uDist i j).1 ∧
      (d2q5BlendedSubStateX1 f α a
          (fun p ↦ d2q5RlmpDensityLimiterX f g α a uDist p.1 p.2) uDist i j).1 ≤
        d2q5RlmpUpper f g α a (d2q5MacroOfDist uDist) i j) ∧
    (d2q5RlmpLower f g α a (d2q5MacroOfDist uDist) (i + 1) j ≤
        (d2q5BlendedSubStateX2 f α a
          (fun p ↦ d2q5RlmpDensityLimiterX f g α a uDist p.1 p.2) uDist i j).1 ∧
      (d2q5BlendedSubStateX2 f α a
          (fun p ↦ d2q5RlmpDensityLimiterX f g α a uDist p.1 p.2) uDist i j).1 ≤
        d2q5RlmpUpper f g α a (d2q5MacroOfDist uDist) (i + 1) j) :=
  let hb := rlmp_interface_X f g α a uDist i j hC hR
  d2q5BlendedSubStateX_fst_mem_bounds_of_le f hκ
    (fun p ↦ d2q5RlmpLower f g α a (d2q5MacroOfDist uDist) p.1 p.2)
    (fun p ↦ d2q5RlmpUpper f g α a (d2q5MacroOfDist uDist) p.1 p.2)
    (fun p ↦ d2q5RlmpDensityLimiterX f g α a uDist p.1 p.2)
    uDist i j hb.1 hb.2.1 hb.2.2.1 hb.2.2.2
    (d2q5RlmpDensityLimiterX_nonneg f g hκ.le uDist i j hC hR)
    (le_of_eq (d2q5RlmpDensityLimiterX_def _ _ _ _ _ _ _))

theorem d2q5BlendedSubStateY_fst_mem_rlmp (f g : ℝ × F → ℝ × F) {α a : ℝ}
    (hκ : 0 < d2q5Kappa α a) (uDist : Fin 5 → ℤ × ℤ → ℝ × F) (i j : ℤ)
    (hC : 0 ≤ d2q5LmpLower f g α a (d2q5MacroOfDist uDist) i j)
    (hU : 0 ≤ d2q5LmpLower f g α a (d2q5MacroOfDist uDist) i (j + 1)) :
    (d2q5RlmpLower f g α a (d2q5MacroOfDist uDist) i j ≤
        (d2q5BlendedSubStateY3 g α a
          (fun p ↦ d2q5RlmpDensityLimiterY f g α a uDist p.1 p.2) uDist i j).1 ∧
      (d2q5BlendedSubStateY3 g α a
          (fun p ↦ d2q5RlmpDensityLimiterY f g α a uDist p.1 p.2) uDist i j).1 ≤
        d2q5RlmpUpper f g α a (d2q5MacroOfDist uDist) i j) ∧
    (d2q5RlmpLower f g α a (d2q5MacroOfDist uDist) i (j + 1) ≤
        (d2q5BlendedSubStateY4 g α a
          (fun p ↦ d2q5RlmpDensityLimiterY f g α a uDist p.1 p.2) uDist i j).1 ∧
      (d2q5BlendedSubStateY4 g α a
          (fun p ↦ d2q5RlmpDensityLimiterY f g α a uDist p.1 p.2) uDist i j).1 ≤
        d2q5RlmpUpper f g α a (d2q5MacroOfDist uDist) i (j + 1)) :=
  let hb := rlmp_interface_Y f g α a uDist i j hC hU
  d2q5BlendedSubStateY_fst_mem_bounds_of_le g hκ
    (fun p ↦ d2q5RlmpLower f g α a (d2q5MacroOfDist uDist) p.1 p.2)
    (fun p ↦ d2q5RlmpUpper f g α a (d2q5MacroOfDist uDist) p.1 p.2)
    (fun p ↦ d2q5RlmpDensityLimiterY f g α a uDist p.1 p.2)
    uDist i j hb.1 hb.2.1 hb.2.2.1 hb.2.2.2
    (d2q5RlmpDensityLimiterY_nonneg f g hκ.le uDist i j hC hU)
    (le_of_eq (d2q5RlmpDensityLimiterY_def _ _ _ _ _ _ _))

/-- **Macroscopic RLMP preservation for damped blending parameters**: for `1 / 2 ≤ α < 1`,
`0 < a`, nonnegative local LMP lower bounds on the five-point cell neighborhood, and
`0 ≤ θx ≤ d2q5RlmpDensityLimiterX`, `0 ≤ θy ≤ d2q5RlmpDensityLimiterY`, the updated macroscopic
density lies in `[d2q5RlmpLower, d2q5RlmpUpper]`. -/
theorem d2q5BlendedMacroStep_rlmp_density_of_le (f g : ℝ × F → ℝ × F) {α a : ℝ}
    (hαlo : 1 / 2 ≤ α) (hαhi : α < 1) (ha : 0 < a) (θx θy : ℤ × ℤ → ℝ)
    (uDist : Fin 5 → ℤ × ℤ → ℝ × F) (i j : ℤ)
    (hC : 0 ≤ d2q5LmpLower f g α a (d2q5MacroOfDist uDist) i j)
    (hL : 0 ≤ d2q5LmpLower f g α a (d2q5MacroOfDist uDist) (i - 1) j)
    (hR : 0 ≤ d2q5LmpLower f g α a (d2q5MacroOfDist uDist) (i + 1) j)
    (hD : 0 ≤ d2q5LmpLower f g α a (d2q5MacroOfDist uDist) i (j - 1))
    (hU : 0 ≤ d2q5LmpLower f g α a (d2q5MacroOfDist uDist) i (j + 1))
    (hθxL0 : 0 ≤ θx (i - 1, j))
    (hθxL : θx (i - 1, j) ≤ d2q5RlmpDensityLimiterX f g α a uDist (i - 1) j)
    (hθxR0 : 0 ≤ θx (i, j)) (hθxR : θx (i, j) ≤ d2q5RlmpDensityLimiterX f g α a uDist i j)
    (hθyD0 : 0 ≤ θy (i, j - 1))
    (hθyD : θy (i, j - 1) ≤ d2q5RlmpDensityLimiterY f g α a uDist i (j - 1))
    (hθyU0 : 0 ≤ θy (i, j)) (hθyU : θy (i, j) ≤ d2q5RlmpDensityLimiterY f g α a uDist i j) :
    d2q5RlmpLower f g α a (d2q5MacroOfDist uDist) i j ≤
      (d2q5BlendedMacroStep f g α a θx θy uDist i j).1 ∧
    (d2q5BlendedMacroStep f g α a θx θy uDist i j).1 ≤
      d2q5RlmpUpper f g α a (d2q5MacroOfDist uDist) i j := by
  have hUC := d2q5LmpUpper_le_d2q5RlmpUpper f g α a (d2q5LmpUpper_nonneg f g α a hC)
  have hLC := d2q5RlmpLower_le_d2q5LmpLower f g α a hC
  have hC' : 0 ≤ d2q5LmpLower f g α a (d2q5MacroOfDist uDist) (i - 1 + 1) j := by
    simpa only [sub_add_cancel] using hC
  have hCy' : 0 ≤ d2q5LmpLower f g α a (d2q5MacroOfDist uDist) i (j - 1 + 1) := by
    simpa only [sub_add_cancel] using hC
  have hxL := rlmp_interface_X f g α a uDist (i - 1) j hL hC'
  have hxR := rlmp_interface_X f g α a uDist i j hC hR
  have hyD := rlmp_interface_Y f g α a uDist i (j - 1) hD hCy'
  have hyU := rlmp_interface_Y f g α a uDist i j hC hU
  exact d2q5BlendedMacroStep_fst_mem_bounds_of_le f g hαlo hαhi ha _ _ θx θy uDist i j
    ⟨hLC.trans (d2q5LmpLower_le_stencil f g α a _ i j).1,
      (stencil_le_d2q5LmpUpper f g α a _ i j).1.trans hUC⟩
    ⟨hxL.1, hxL.2.1, by simpa only [sub_add_cancel] using hxL.2.2.1,
      by simpa only [sub_add_cancel] using hxL.2.2.2⟩
    hxR
    ⟨hyD.1, hyD.2.1, by simpa only [sub_add_cancel] using hyD.2.2.1,
      by simpa only [sub_add_cancel] using hyD.2.2.2⟩
    hyU hθxL0 hθxL hθxR0 hθxR hθyD0 hθyD hθyU0 hθyU

/-- **Macroscopic relaxed local maximum principle (RLMP) theorem**: for `1 / 2 ≤ α < 1`,
`0 < a`, and nonnegative local LMP lower bounds on the five-point cell neighborhood, the blended
D2Q5 scheme with `d2q5RlmpDensityLimiterX` and `d2q5RlmpDensityLimiterY` satisfies
$0.999\,\mu_{i,j}^n \le \rho_{i,j}^{n+1} \le 1.001\,\nu_{i,j}^n$. -/
theorem d2q5BlendedMacroStep_rlmp_density (f g : ℝ × F → ℝ × F) {α a : ℝ}
    (hαlo : 1 / 2 ≤ α) (hαhi : α < 1) (ha : 0 < a) (uDist : Fin 5 → ℤ × ℤ → ℝ × F) (i j : ℤ)
    (hC : 0 ≤ d2q5LmpLower f g α a (d2q5MacroOfDist uDist) i j)
    (hL : 0 ≤ d2q5LmpLower f g α a (d2q5MacroOfDist uDist) (i - 1) j)
    (hR : 0 ≤ d2q5LmpLower f g α a (d2q5MacroOfDist uDist) (i + 1) j)
    (hD : 0 ≤ d2q5LmpLower f g α a (d2q5MacroOfDist uDist) i (j - 1))
    (hU : 0 ≤ d2q5LmpLower f g α a (d2q5MacroOfDist uDist) i (j + 1)) :
    d2q5RlmpLower f g α a (d2q5MacroOfDist uDist) i j ≤
      (d2q5BlendedMacroStep f g α a
        (fun p ↦ d2q5RlmpDensityLimiterX f g α a uDist p.1 p.2)
        (fun p ↦ d2q5RlmpDensityLimiterY f g α a uDist p.1 p.2) uDist i j).1 ∧
    (d2q5BlendedMacroStep f g α a
        (fun p ↦ d2q5RlmpDensityLimiterX f g α a uDist p.1 p.2)
        (fun p ↦ d2q5RlmpDensityLimiterY f g α a uDist p.1 p.2) uDist i j).1 ≤
      d2q5RlmpUpper f g α a (d2q5MacroOfDist uDist) i j := by
  have hκ := (d2q5Kappa_pos ha hαhi).le
  have hC' : 0 ≤ d2q5LmpLower f g α a (d2q5MacroOfDist uDist) (i - 1 + 1) j := by
    simpa only [sub_add_cancel] using hC
  have hCy' : 0 ≤ d2q5LmpLower f g α a (d2q5MacroOfDist uDist) i (j - 1 + 1) := by
    simpa only [sub_add_cancel] using hC
  exact d2q5BlendedMacroStep_rlmp_density_of_le f g hαlo hαhi ha _ _ uDist i j
    hC hL hR hD hU
    (d2q5RlmpDensityLimiterX_nonneg f g hκ uDist (i - 1) j hL hC') le_rfl
    (d2q5RlmpDensityLimiterX_nonneg f g hκ uDist i j hC hR) le_rfl
    (d2q5RlmpDensityLimiterY_nonneg f g hκ uDist i (j - 1) hD hCy') le_rfl
    (d2q5RlmpDensityLimiterY_nonneg f g hκ uDist i j hC hU) le_rfl

/-- **Strict density positivity of the RLMP scheme**: when the five stencil densities at `(i, j)`
are positive (`0 < d2q5LmpLower ... i j`) and adjacent stencil lower bounds are nonnegative, the
RLMP-limited update satisfies `0 < ρ_{i,j}^{n+1}` in addition to the RLMP bounds. -/
theorem d2q5BlendedMacroStep_rlmp_density_pos (f g : ℝ × F → ℝ × F) {α a : ℝ}
    (hαlo : 1 / 2 ≤ α) (hαhi : α < 1) (ha : 0 < a) (uDist : Fin 5 → ℤ × ℤ → ℝ × F) (i j : ℤ)
    (hC : 0 < d2q5LmpLower f g α a (d2q5MacroOfDist uDist) i j)
    (hL : 0 ≤ d2q5LmpLower f g α a (d2q5MacroOfDist uDist) (i - 1) j)
    (hR : 0 ≤ d2q5LmpLower f g α a (d2q5MacroOfDist uDist) (i + 1) j)
    (hD : 0 ≤ d2q5LmpLower f g α a (d2q5MacroOfDist uDist) i (j - 1))
    (hU : 0 ≤ d2q5LmpLower f g α a (d2q5MacroOfDist uDist) i (j + 1)) :
    0 < (d2q5BlendedMacroStep f g α a
        (fun p ↦ d2q5RlmpDensityLimiterX f g α a uDist p.1 p.2)
        (fun p ↦ d2q5RlmpDensityLimiterY f g α a uDist p.1 p.2) uDist i j).1 ∧
      d2q5RlmpLower f g α a (d2q5MacroOfDist uDist) i j ≤
        (d2q5BlendedMacroStep f g α a
          (fun p ↦ d2q5RlmpDensityLimiterX f g α a uDist p.1 p.2)
          (fun p ↦ d2q5RlmpDensityLimiterY f g α a uDist p.1 p.2) uDist i j).1 ∧
      (d2q5BlendedMacroStep f g α a
          (fun p ↦ d2q5RlmpDensityLimiterX f g α a uDist p.1 p.2)
          (fun p ↦ d2q5RlmpDensityLimiterY f g α a uDist p.1 p.2) uDist i j).1 ≤
        d2q5RlmpUpper f g α a (d2q5MacroOfDist uDist) i j := by
  have hb := d2q5BlendedMacroStep_rlmp_density f g hαlo hαhi ha uDist i j hC.le hL hR hD hU
  exact ⟨(d2q5RlmpLower_pos f g α a hC).trans_le hb.1, hb⟩

end BoundAndLmpLimiters

/-! ### 4. Positivity-Preserving (PP) Density Flux Limiters -/

section PositivityPreservingLimiters

/-- Canonical safety margin $\epsilon = 10^{-16}$ for positivity-preserving limiters. -/
def d2q5DefaultEps : ℝ := (10 : ℝ) ^ (-16 : ℤ)
theorem d2q5DefaultEps_def : d2q5DefaultEps = (10 : ℝ) ^ (-16 : ℤ) := rfl
theorem d2q5DefaultEps_pos : 0 < d2q5DefaultEps := by rw [d2q5DefaultEps_def]; positivity
theorem d2q5DefaultEps_nonneg : 0 ≤ d2q5DefaultEps := d2q5DefaultEps_pos.le

variable {F : Type*} [AddCommGroup F] [Module ℝ F]

/-- Positivity-preserving (PP) density blending parameter $\theta_{i+1/2,j}^{\rho,n}$ at an
$x$-interface with margin `eps : ℝ` and zero-flux-difference guard. -/
def d2q5PpDensityLimiterX (f : ℝ × F → ℝ × F) (α a eps : ℝ)
    (uDist : Fin 5 → ℤ × ℤ → ℝ × F) (i j : ℤ) : ℝ :=
  let dF := (d2q5SecondOrderDeltaFluxX f α a uDist i j).1
  let ρStar := (d2q5StarStateX f α a (d2q5MacroOfDist uDist) i j).1
  let κ := d2q5Kappa α a
  if dF = 0 then 1 else max 0 (κ * ρStar / |dF| - eps)

/-- Positivity-preserving (PP) density blending parameter $\theta_{i,j+1/2}^{\rho,n}$ at a
$y$-interface with margin `eps : ℝ` and zero-flux-difference guard. -/
def d2q5PpDensityLimiterY (g : ℝ × F → ℝ × F) (α a eps : ℝ)
    (uDist : Fin 5 → ℤ × ℤ → ℝ × F) (i j : ℤ) : ℝ :=
  let dG := (d2q5SecondOrderDeltaFluxY g α a uDist i j).1
  let ρStar := (d2q5StarStateY g α a (d2q5MacroOfDist uDist) i j).1
  let κ := d2q5Kappa α a
  if dG = 0 then 1 else max 0 (κ * ρStar / |dG| - eps)

theorem d2q5PpDensityLimiterX_def (f : ℝ × F → ℝ × F) (α a eps : ℝ)
    (uDist : Fin 5 → ℤ × ℤ → ℝ × F) (i j : ℤ) :
    d2q5PpDensityLimiterX f α a eps uDist i j =
      let dF := (d2q5SecondOrderDeltaFluxX f α a uDist i j).1
      let ρStar := (d2q5StarStateX f α a (d2q5MacroOfDist uDist) i j).1
      let κ := d2q5Kappa α a
      if dF = 0 then 1 else max 0 (κ * ρStar / |dF| - eps) := rfl
theorem d2q5PpDensityLimiterY_def (g : ℝ × F → ℝ × F) (α a eps : ℝ)
    (uDist : Fin 5 → ℤ × ℤ → ℝ × F) (i j : ℤ) :
    d2q5PpDensityLimiterY g α a eps uDist i j =
      let dG := (d2q5SecondOrderDeltaFluxY g α a uDist i j).1
      let ρStar := (d2q5StarStateY g α a (d2q5MacroOfDist uDist) i j).1
      let κ := d2q5Kappa α a
      if dG = 0 then 1 else max 0 (κ * ρStar / |dG| - eps) := rfl
theorem d2q5PpDensityLimiterX_of_eq_maxwellian (f g : ℝ × F → ℝ × F)
    (α a eps : ℝ) (u : ℤ × ℤ → ℝ × F) (i j : ℤ) :
    d2q5PpDensityLimiterX f α a eps (fun k p ↦ d2q5Maxwellian f g α a k (u p)) i j = 1 := by
  rw [d2q5PpDensityLimiterX_def]; simp [d2q5SecondOrderDeltaFluxX_of_eq_maxwellian]
theorem d2q5PpDensityLimiterY_of_eq_maxwellian (f g : ℝ × F → ℝ × F)
    (α a eps : ℝ) (u : ℤ × ℤ → ℝ × F) (i j : ℤ) :
    d2q5PpDensityLimiterY g α a eps (fun k p ↦ d2q5Maxwellian f g α a k (u p)) i j = 1 := by
  rw [d2q5PpDensityLimiterY_def]; simp [d2q5SecondOrderDeltaFluxY_of_eq_maxwellian]
theorem d2q5PpDensityLimiterX_nonneg (f : ℝ × F → ℝ × F) (α a eps : ℝ)
    (uDist : Fin 5 → ℤ × ℤ → ℝ × F) (i j : ℤ) :
    0 ≤ d2q5PpDensityLimiterX f α a eps uDist i j := scalarPpLimiter_nonneg _ _ _ _
theorem d2q5PpDensityLimiterY_nonneg (g : ℝ × F → ℝ × F) (α a eps : ℝ)
    (uDist : Fin 5 → ℤ × ℤ → ℝ × F) (i j : ℤ) :
    0 ≤ d2q5PpDensityLimiterY g α a eps uDist i j := scalarPpLimiter_nonneg _ _ _ _
theorem d2q5PpDensityLimiterX_anti_eps (f : ℝ × F → ℝ × F) (α a : ℝ) {eps₁ eps₂ : ℝ}
    (h : eps₁ ≤ eps₂) (uDist : Fin 5 → ℤ × ℤ → ℝ × F) (i j : ℤ) :
    d2q5PpDensityLimiterX f α a eps₂ uDist i j ≤ d2q5PpDensityLimiterX f α a eps₁ uDist i j :=
  scalarPpLimiter_anti_eps _ _ _ h
theorem d2q5PpDensityLimiterY_anti_eps (g : ℝ × F → ℝ × F) (α a : ℝ) {eps₁ eps₂ : ℝ}
    (h : eps₁ ≤ eps₂) (uDist : Fin 5 → ℤ × ℤ → ℝ × F) (i j : ℤ) :
    d2q5PpDensityLimiterY g α a eps₂ uDist i j ≤ d2q5PpDensityLimiterY g α a eps₁ uDist i j :=
  scalarPpLimiter_anti_eps _ _ _ h

/-- Strict sub-state density positivity at an $x$-interface for `0 ≤ θx (i, j) ≤
d2q5PpDensityLimiterX f α a eps uDist i j` when `0 < eps`, `0 < κ`, and `0 < ρStar`. -/
theorem d2q5BlendedSubStateX_fst_pos_of_le (f : ℝ × F → ℝ × F) {α a eps : ℝ}
    (hκ : 0 < d2q5Kappa α a) (heps : 0 < eps) (θx : ℤ × ℤ → ℝ)
    (uDist : Fin 5 → ℤ × ℤ → ℝ × F) (i j : ℤ)
    (hρ : 0 < (d2q5StarStateX f α a (d2q5MacroOfDist uDist) i j).1)
    (hθ0 : 0 ≤ θx (i, j)) (hθ : θx (i, j) ≤ d2q5PpDensityLimiterX f α a eps uDist i j) :
    0 < (d2q5BlendedSubStateX1 f α a θx uDist i j).1 ∧
      0 < (d2q5BlendedSubStateX2 f α a θx uDist i j).1 := by
  have hb := scalarPpLimiter_sub_pos hκ hρ heps hθ0 hθ
  simp only [d2q5BlendedSubStateX1_def, d2q5BlendedSubStateX2_def, Prod.fst_sub, Prod.fst_add,
    Prod.smul_fst, smul_eq_mul]
  exact hb

/-- Strict sub-state density positivity at a $y$-interface for `0 ≤ θy (i, j) ≤
d2q5PpDensityLimiterY g α a eps uDist i j` when `0 < eps`, `0 < κ`, and `0 < ρStar`. -/
theorem d2q5BlendedSubStateY_fst_pos_of_le (g : ℝ × F → ℝ × F) {α a eps : ℝ}
    (hκ : 0 < d2q5Kappa α a) (heps : 0 < eps) (θy : ℤ × ℤ → ℝ)
    (uDist : Fin 5 → ℤ × ℤ → ℝ × F) (i j : ℤ)
    (hρ : 0 < (d2q5StarStateY g α a (d2q5MacroOfDist uDist) i j).1)
    (hθ0 : 0 ≤ θy (i, j)) (hθ : θy (i, j) ≤ d2q5PpDensityLimiterY g α a eps uDist i j) :
    0 < (d2q5BlendedSubStateY3 g α a θy uDist i j).1 ∧
      0 < (d2q5BlendedSubStateY4 g α a θy uDist i j).1 := by
  have hb := scalarPpLimiter_sub_pos hκ hρ heps hθ0 hθ
  simp only [d2q5BlendedSubStateY3_def, d2q5BlendedSubStateY4_def, Prod.fst_sub, Prod.fst_add,
    Prod.smul_fst, smul_eq_mul]
  exact hb

theorem d2q5BlendedSubStateX_fst_pos (f : ℝ × F → ℝ × F) {α a eps : ℝ}
    (hκ : 0 < d2q5Kappa α a) (heps : 0 < eps) (uDist : Fin 5 → ℤ × ℤ → ℝ × F) (i j : ℤ)
    (hρ : 0 < (d2q5StarStateX f α a (d2q5MacroOfDist uDist) i j).1) :
    0 < (d2q5BlendedSubStateX1 f α a
        (fun p ↦ d2q5PpDensityLimiterX f α a eps uDist p.1 p.2) uDist i j).1 ∧
      0 < (d2q5BlendedSubStateX2 f α a
        (fun p ↦ d2q5PpDensityLimiterX f α a eps uDist p.1 p.2) uDist i j).1 :=
  d2q5BlendedSubStateX_fst_pos_of_le f hκ heps _ uDist i j hρ
    (d2q5PpDensityLimiterX_nonneg f α a eps uDist i j) le_rfl

theorem d2q5BlendedSubStateY_fst_pos (g : ℝ × F → ℝ × F) {α a eps : ℝ}
    (hκ : 0 < d2q5Kappa α a) (heps : 0 < eps) (uDist : Fin 5 → ℤ × ℤ → ℝ × F) (i j : ℤ)
    (hρ : 0 < (d2q5StarStateY g α a (d2q5MacroOfDist uDist) i j).1) :
    0 < (d2q5BlendedSubStateY3 g α a
        (fun p ↦ d2q5PpDensityLimiterY g α a eps uDist p.1 p.2) uDist i j).1 ∧
      0 < (d2q5BlendedSubStateY4 g α a
        (fun p ↦ d2q5PpDensityLimiterY g α a eps uDist p.1 p.2) uDist i j).1 :=
  d2q5BlendedSubStateY_fst_pos_of_le g hκ heps _ uDist i j hρ
    (d2q5PpDensityLimiterY_nonneg g α a eps uDist i j) le_rfl

private lemma convex_pos_density : Convex ℝ {w : ℝ × F | 0 < w.1} := by
  rintro x hx y hy a b ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, smul_eq_mul] at hx hy ⊢
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1; simpa using hy
  · have hax : 0 < a * x.1 := mul_pos ha_pos hx
    have hby : 0 ≤ b * y.1 := mul_nonneg hb hy.le
    linarith

/-- Strict macroscopic density positivity for any damped PP blending parameters
`0 ≤ θx ≤ d2q5PpDensityLimiterX`, `0 ≤ θy ≤ d2q5PpDensityLimiterY` when `1 / 2 ≤ α < 1`,
`0 < a`, `0 < eps`, and the five stencil densities at `(i, j)` are positive. -/
theorem d2q5BlendedMacroStep_pp_density_of_le (f g : ℝ × F → ℝ × F) {α a eps : ℝ}
    (hαlo : 1 / 2 ≤ α) (hαhi : α < 1) (ha : 0 < a) (heps : 0 < eps) (θx θy : ℤ × ℤ → ℝ)
    (uDist : Fin 5 → ℤ × ℤ → ℝ × F) (i j : ℤ)
    (hρC : 0 < (d2q5MacroOfDist uDist (i, j)).1)
    (hρXL : 0 < (d2q5StarStateX f α a (d2q5MacroOfDist uDist) (i - 1) j).1)
    (hρXR : 0 < (d2q5StarStateX f α a (d2q5MacroOfDist uDist) i j).1)
    (hρYD : 0 < (d2q5StarStateY g α a (d2q5MacroOfDist uDist) i (j - 1)).1)
    (hρYU : 0 < (d2q5StarStateY g α a (d2q5MacroOfDist uDist) i j).1)
    (hθxL0 : 0 ≤ θx (i - 1, j))
    (hθxL : θx (i - 1, j) ≤ d2q5PpDensityLimiterX f α a eps uDist (i - 1) j)
    (hθxR0 : 0 ≤ θx (i, j)) (hθxR : θx (i, j) ≤ d2q5PpDensityLimiterX f α a eps uDist i j)
    (hθyD0 : 0 ≤ θy (i, j - 1))
    (hθyD : θy (i, j - 1) ≤ d2q5PpDensityLimiterY g α a eps uDist i (j - 1))
    (hθyU0 : 0 ≤ θy (i, j)) (hθyU : θy (i, j) ≤ d2q5PpDensityLimiterY g α a eps uDist i j) :
    0 < (d2q5BlendedMacroStep f g α a θx θy uDist i j).1 := by
  have hκ : 0 < d2q5Kappa α a := d2q5Kappa_pos ha hαhi
  have hxR := (d2q5BlendedSubStateX_fst_pos_of_le f hκ heps θx uDist i j hρXR hθxR0 hθxR).1
  have hxL := (d2q5BlendedSubStateX_fst_pos_of_le f hκ heps θx uDist (i - 1) j
    hρXL hθxL0 hθxL).2
  have hyU := (d2q5BlendedSubStateY_fst_pos_of_le g hκ heps θy uDist i j hρYU hθyU0 hθyU).1
  have hyD := (d2q5BlendedSubStateY_fst_pos_of_le g hκ heps θy uDist i (j - 1)
    hρYD hθyD0 hθyD).2
  exact d2q5BlendedMacroStep_mem_convex convex_pos_density f g hαlo hαhi ha.ne' θx θy
    hρC hxR hxL hyU hyD

/-- **Macroscopic positivity-preserving (PP) theorem**: for `1 / 2 ≤ α < 1`, `0 < a`, `0 < eps`,
and positive five-point stencil densities at `(i, j)`, the blended D2Q5 scheme with
`d2q5PpDensityLimiterX` and `d2q5PpDensityLimiterY` satisfies `0 < ρ_{i,j}^{n+1}`. -/
theorem d2q5BlendedMacroStep_pp_density (f g : ℝ × F → ℝ × F) {α a eps : ℝ}
    (hαlo : 1 / 2 ≤ α) (hαhi : α < 1) (ha : 0 < a) (heps : 0 < eps)
    (uDist : Fin 5 → ℤ × ℤ → ℝ × F) (i j : ℤ)
    (hρC : 0 < (d2q5MacroOfDist uDist (i, j)).1)
    (hρXL : 0 < (d2q5StarStateX f α a (d2q5MacroOfDist uDist) (i - 1) j).1)
    (hρXR : 0 < (d2q5StarStateX f α a (d2q5MacroOfDist uDist) i j).1)
    (hρYD : 0 < (d2q5StarStateY g α a (d2q5MacroOfDist uDist) i (j - 1)).1)
    (hρYU : 0 < (d2q5StarStateY g α a (d2q5MacroOfDist uDist) i j).1) :
    0 < (d2q5BlendedMacroStep f g α a
      (fun p ↦ d2q5PpDensityLimiterX f α a eps uDist p.1 p.2)
      (fun p ↦ d2q5PpDensityLimiterY g α a eps uDist p.1 p.2) uDist i j).1 :=
  d2q5BlendedMacroStep_pp_density_of_le f g hαlo hαhi ha heps _ _ uDist i j
    hρC hρXL hρXR hρYD hρYU
    (d2q5PpDensityLimiterX_nonneg f α a eps uDist (i - 1) j) le_rfl
    (d2q5PpDensityLimiterX_nonneg f α a eps uDist i j) le_rfl
    (d2q5PpDensityLimiterY_nonneg g α a eps uDist i (j - 1)) le_rfl
    (d2q5PpDensityLimiterY_nonneg g α a eps uDist i j) le_rfl

end PositivityPreservingLimiters

/-! ### 5. Hierarchy of Density Limiters and Near-Vacuum Counterexample -/

section LimiterHierarchy

variable {F : Type*} [AddCommGroup F] [Module ℝ F]

/-- **Hierarchy (a), x-interface**: when `0 ≤ κ` and the local LMP lower bounds at `(i, j)` and
`(i + 1, j)` are nonnegative, `0 ≤ θ_LMP ≤ θ_RLMP`. -/
theorem d2q5LmpDensityLimiterX_le_rlmp (f g : ℝ × F → ℝ × F) {α a : ℝ}
    (hκ : 0 ≤ d2q5Kappa α a) (uDist : Fin 5 → ℤ × ℤ → ℝ × F) (i j : ℤ)
    (hC : 0 ≤ d2q5LmpLower f g α a (d2q5MacroOfDist uDist) i j)
    (hR : 0 ≤ d2q5LmpLower f g α a (d2q5MacroOfDist uDist) (i + 1) j) :
    0 ≤ d2q5LmpDensityLimiterX f g α a uDist i j ∧
      d2q5LmpDensityLimiterX f g α a uDist i j ≤ d2q5RlmpDensityLimiterX f g α a uDist i j :=
  ⟨d2q5LmpDensityLimiterX_nonneg f g hκ uDist i j,
    d2q5BoundDensityLimiterX_mono_bounds f hκ uDist i j
      (d2q5RlmpLower_le_d2q5LmpLower f g α a hC)
      (d2q5LmpUpper_le_d2q5RlmpUpper f g α a (d2q5LmpUpper_nonneg f g α a hC))
      (d2q5RlmpLower_le_d2q5LmpLower f g α a hR)
      (d2q5LmpUpper_le_d2q5RlmpUpper f g α a (d2q5LmpUpper_nonneg f g α a hR))⟩

/-- **Hierarchy (a), y-interface**: when `0 ≤ κ` and the local LMP lower bounds at `(i, j)` and
`(i, j + 1)` are nonnegative, `0 ≤ θ_LMP ≤ θ_RLMP`. -/
theorem d2q5LmpDensityLimiterY_le_rlmp (f g : ℝ × F → ℝ × F) {α a : ℝ}
    (hκ : 0 ≤ d2q5Kappa α a) (uDist : Fin 5 → ℤ × ℤ → ℝ × F) (i j : ℤ)
    (hC : 0 ≤ d2q5LmpLower f g α a (d2q5MacroOfDist uDist) i j)
    (hU : 0 ≤ d2q5LmpLower f g α a (d2q5MacroOfDist uDist) i (j + 1)) :
    0 ≤ d2q5LmpDensityLimiterY f g α a uDist i j ∧
      d2q5LmpDensityLimiterY f g α a uDist i j ≤ d2q5RlmpDensityLimiterY f g α a uDist i j :=
  ⟨d2q5LmpDensityLimiterY_nonneg f g hκ uDist i j,
    d2q5BoundDensityLimiterY_mono_bounds g hκ uDist i j
      (d2q5RlmpLower_le_d2q5LmpLower f g α a hC)
      (d2q5LmpUpper_le_d2q5RlmpUpper f g α a (d2q5LmpUpper_nonneg f g α a hC))
      (d2q5RlmpLower_le_d2q5LmpLower f g α a hU)
      (d2q5LmpUpper_le_d2q5RlmpUpper f g α a (d2q5LmpUpper_nonneg f g α a hU))⟩

/-- **Hierarchy (b), x-interface at `eps = 0`**: when `0 ≤ κ` and the local LMP lower bounds at
`(i, j)` and `(i + 1, j)` are nonnegative, `θ_RLMP ≤ θ_PP(0)`. -/
theorem d2q5RlmpDensityLimiterX_le_pp_zero (f g : ℝ × F → ℝ × F) {α a : ℝ}
    (hκ : 0 ≤ d2q5Kappa α a) (uDist : Fin 5 → ℤ × ℤ → ℝ × F) (i j : ℤ)
    (hC : 0 ≤ d2q5LmpLower f g α a (d2q5MacroOfDist uDist) i j)
    (hR : 0 ≤ d2q5LmpLower f g α a (d2q5MacroOfDist uDist) (i + 1) j) :
    d2q5RlmpDensityLimiterX f g α a uDist i j ≤ d2q5PpDensityLimiterX f α a 0 uDist i j :=
  scalarBoundLimiter_rlmp_le_pp_zero hκ hC hR

/-- **Hierarchy (b), y-interface at `eps = 0`**: when `0 ≤ κ` and the local LMP lower bounds at
`(i, j)` and `(i, j + 1)` are nonnegative, `θ_RLMP ≤ θ_PP(0)`. -/
theorem d2q5RlmpDensityLimiterY_le_pp_zero (f g : ℝ × F → ℝ × F) {α a : ℝ}
    (hκ : 0 ≤ d2q5Kappa α a) (uDist : Fin 5 → ℤ × ℤ → ℝ × F) (i j : ℤ)
    (hC : 0 ≤ d2q5LmpLower f g α a (d2q5MacroOfDist uDist) i j)
    (hU : 0 ≤ d2q5LmpLower f g α a (d2q5MacroOfDist uDist) i (j + 1)) :
    d2q5RlmpDensityLimiterY f g α a uDist i j ≤ d2q5PpDensityLimiterY g α a 0 uDist i j :=
  scalarBoundLimiter_rlmp_le_pp_zero hκ hC hU

/-- **Full limiter hierarchy at `eps = 0` (x-interface)**:
$0 \le \theta_{\mathrm{LMP}} \le \theta_{\mathrm{RLMP}} \le \theta_{\mathrm{PP}}(0)$. -/
theorem d2q5DensityLimiterX_hierarchy_zero (f g : ℝ × F → ℝ × F) {α a : ℝ}
    (hκ : 0 ≤ d2q5Kappa α a) (uDist : Fin 5 → ℤ × ℤ → ℝ × F) (i j : ℤ)
    (hC : 0 ≤ d2q5LmpLower f g α a (d2q5MacroOfDist uDist) i j)
    (hR : 0 ≤ d2q5LmpLower f g α a (d2q5MacroOfDist uDist) (i + 1) j) :
    0 ≤ d2q5LmpDensityLimiterX f g α a uDist i j ∧
      d2q5LmpDensityLimiterX f g α a uDist i j ≤ d2q5RlmpDensityLimiterX f g α a uDist i j ∧
      d2q5RlmpDensityLimiterX f g α a uDist i j ≤ d2q5PpDensityLimiterX f α a 0 uDist i j :=
  let h1 := d2q5LmpDensityLimiterX_le_rlmp f g hκ uDist i j hC hR
  ⟨h1.1, h1.2, d2q5RlmpDensityLimiterX_le_pp_zero f g hκ uDist i j hC hR⟩

/-- **Full limiter hierarchy at `eps = 0` (y-interface)**:
$0 \le \theta_{\mathrm{LMP}} \le \theta_{\mathrm{RLMP}} \le \theta_{\mathrm{PP}}(0)$. -/
theorem d2q5DensityLimiterY_hierarchy_zero (f g : ℝ × F → ℝ × F) {α a : ℝ}
    (hκ : 0 ≤ d2q5Kappa α a) (uDist : Fin 5 → ℤ × ℤ → ℝ × F) (i j : ℤ)
    (hC : 0 ≤ d2q5LmpLower f g α a (d2q5MacroOfDist uDist) i j)
    (hU : 0 ≤ d2q5LmpLower f g α a (d2q5MacroOfDist uDist) i (j + 1)) :
    0 ≤ d2q5LmpDensityLimiterY f g α a uDist i j ∧
      d2q5LmpDensityLimiterY f g α a uDist i j ≤ d2q5RlmpDensityLimiterY f g α a uDist i j ∧
      d2q5RlmpDensityLimiterY f g α a uDist i j ≤ d2q5PpDensityLimiterY g α a 0 uDist i j :=
  let h1 := d2q5LmpDensityLimiterY_le_rlmp f g hκ uDist i j hC hU
  ⟨h1.1, h1.2, d2q5RlmpDensityLimiterY_le_pp_zero f g hκ uDist i j hC hU⟩

/-- **Hierarchy (c), x-interface for general `eps`**: `θ_RLMP ≤ θ_PP(eps)` whenever `dF = 0` or
`eps ≤ κ * ρStar / |dF| - θ_RLMP`. -/
theorem d2q5RlmpDensityLimiterX_le_pp (f g : ℝ × F → ℝ × F) (α a eps : ℝ)
    (uDist : Fin 5 → ℤ × ℤ → ℝ × F) (i j : ℤ)
    (heps : (d2q5SecondOrderDeltaFluxX f α a uDist i j).1 = 0 ∨
      eps ≤ d2q5Kappa α a * (d2q5StarStateX f α a (d2q5MacroOfDist uDist) i j).1 /
        |(d2q5SecondOrderDeltaFluxX f α a uDist i j).1| -
        d2q5RlmpDensityLimiterX f g α a uDist i j) :
    d2q5RlmpDensityLimiterX f g α a uDist i j ≤ d2q5PpDensityLimiterX f α a eps uDist i j :=
  scalarBoundLimiter_le_pp heps

/-- **Hierarchy (c), y-interface for general `eps`**: `θ_RLMP ≤ θ_PP(eps)` whenever `dG = 0` or
`eps ≤ κ * ρStar / |dG| - θ_RLMP`. -/
theorem d2q5RlmpDensityLimiterY_le_pp (f g : ℝ × F → ℝ × F) (α a eps : ℝ)
    (uDist : Fin 5 → ℤ × ℤ → ℝ × F) (i j : ℤ)
    (heps : (d2q5SecondOrderDeltaFluxY g α a uDist i j).1 = 0 ∨
      eps ≤ d2q5Kappa α a * (d2q5StarStateY g α a (d2q5MacroOfDist uDist) i j).1 /
        |(d2q5SecondOrderDeltaFluxY g α a uDist i j).1| -
        d2q5RlmpDensityLimiterY f g α a uDist i j) :
    d2q5RlmpDensityLimiterY f g α a uDist i j ≤ d2q5PpDensityLimiterY g α a eps uDist i j :=
  scalarBoundLimiter_le_pp heps

/-- **Sharp threshold characterization (x-interface)**: when `dF ≠ 0` and `0 < θ_RLMP`,
`θ_RLMP ≤ θ_PP(eps)` holds if and only if `eps ≤ κ * ρStar / |dF| - θ_RLMP`. -/
theorem d2q5RlmpDensityLimiterX_le_pp_iff (f g : ℝ × F → ℝ × F) (α a eps : ℝ)
    (uDist : Fin 5 → ℤ × ℤ → ℝ × F) (i j : ℤ)
    (hdF : (d2q5SecondOrderDeltaFluxX f α a uDist i j).1 ≠ 0)
    (hpos : 0 < d2q5RlmpDensityLimiterX f g α a uDist i j) :
    d2q5RlmpDensityLimiterX f g α a uDist i j ≤ d2q5PpDensityLimiterX f α a eps uDist i j ↔
      eps ≤ d2q5Kappa α a * (d2q5StarStateX f α a (d2q5MacroOfDist uDist) i j).1 /
        |(d2q5SecondOrderDeltaFluxX f α a uDist i j).1| -
        d2q5RlmpDensityLimiterX f g α a uDist i j :=
  scalarBoundLimiter_le_pp_iff hdF hpos

/-- **Sharp threshold characterization (y-interface)**: when `dG ≠ 0` and `0 < θ_RLMP`,
`θ_RLMP ≤ θ_PP(eps)` holds if and only if `eps ≤ κ * ρStar / |dG| - θ_RLMP`. -/
theorem d2q5RlmpDensityLimiterY_le_pp_iff (f g : ℝ × F → ℝ × F) (α a eps : ℝ)
    (uDist : Fin 5 → ℤ × ℤ → ℝ × F) (i j : ℤ)
    (hdG : (d2q5SecondOrderDeltaFluxY g α a uDist i j).1 ≠ 0)
    (hpos : 0 < d2q5RlmpDensityLimiterY f g α a uDist i j) :
    d2q5RlmpDensityLimiterY f g α a uDist i j ≤ d2q5PpDensityLimiterY g α a eps uDist i j ↔
      eps ≤ d2q5Kappa α a * (d2q5StarStateY g α a (d2q5MacroOfDist uDist) i j).1 /
        |(d2q5SecondOrderDeltaFluxY g α a uDist i j).1| -
        d2q5RlmpDensityLimiterY f g α a uDist i j :=
  scalarBoundLimiter_le_pp_iff hdG hpos

/-- **Full guarded limiter hierarchy (x-interface)**:
$0 \le \theta_{\mathrm{LMP}} \le \theta_{\mathrm{RLMP}} \le \theta_{\mathrm{PP}}(\epsilon)$. -/
theorem d2q5DensityLimiterX_hierarchy (f g : ℝ × F → ℝ × F) {α a : ℝ} (eps : ℝ)
    (hκ : 0 ≤ d2q5Kappa α a) (uDist : Fin 5 → ℤ × ℤ → ℝ × F) (i j : ℤ)
    (hC : 0 ≤ d2q5LmpLower f g α a (d2q5MacroOfDist uDist) i j)
    (hR : 0 ≤ d2q5LmpLower f g α a (d2q5MacroOfDist uDist) (i + 1) j)
    (heps : (d2q5SecondOrderDeltaFluxX f α a uDist i j).1 = 0 ∨
      eps ≤ d2q5Kappa α a * (d2q5StarStateX f α a (d2q5MacroOfDist uDist) i j).1 /
        |(d2q5SecondOrderDeltaFluxX f α a uDist i j).1| -
        d2q5RlmpDensityLimiterX f g α a uDist i j) :
    0 ≤ d2q5LmpDensityLimiterX f g α a uDist i j ∧
      d2q5LmpDensityLimiterX f g α a uDist i j ≤ d2q5RlmpDensityLimiterX f g α a uDist i j ∧
      d2q5RlmpDensityLimiterX f g α a uDist i j ≤ d2q5PpDensityLimiterX f α a eps uDist i j :=
  let h1 := d2q5LmpDensityLimiterX_le_rlmp f g hκ uDist i j hC hR
  ⟨h1.1, h1.2, d2q5RlmpDensityLimiterX_le_pp f g α a eps uDist i j heps⟩

/-- **Full guarded limiter hierarchy (y-interface)**:
$0 \le \theta_{\mathrm{LMP}} \le \theta_{\mathrm{RLMP}} \le \theta_{\mathrm{PP}}(\epsilon)$. -/
theorem d2q5DensityLimiterY_hierarchy (f g : ℝ × F → ℝ × F) {α a : ℝ} (eps : ℝ)
    (hκ : 0 ≤ d2q5Kappa α a) (uDist : Fin 5 → ℤ × ℤ → ℝ × F) (i j : ℤ)
    (hC : 0 ≤ d2q5LmpLower f g α a (d2q5MacroOfDist uDist) i j)
    (hU : 0 ≤ d2q5LmpLower f g α a (d2q5MacroOfDist uDist) i (j + 1))
    (heps : (d2q5SecondOrderDeltaFluxY g α a uDist i j).1 = 0 ∨
      eps ≤ d2q5Kappa α a * (d2q5StarStateY g α a (d2q5MacroOfDist uDist) i j).1 /
        |(d2q5SecondOrderDeltaFluxY g α a uDist i j).1| -
        d2q5RlmpDensityLimiterY f g α a uDist i j) :
    0 ≤ d2q5LmpDensityLimiterY f g α a uDist i j ∧
      d2q5LmpDensityLimiterY f g α a uDist i j ≤ d2q5RlmpDensityLimiterY f g α a uDist i j ∧
      d2q5RlmpDensityLimiterY f g α a uDist i j ≤ d2q5PpDensityLimiterY g α a eps uDist i j :=
  let h1 := d2q5LmpDensityLimiterY_le_rlmp f g hκ uDist i j hC hU
  ⟨h1.1, h1.2, d2q5RlmpDensityLimiterY_le_pp f g α a eps uDist i j heps⟩

end LimiterHierarchy

/-! ### 6. Near-Vacuum Counterexample to the Unguarded Limiter Hierarchy -/

section NearVacuumCounterexample

private def vacDelta : ℝ := (10 : ℝ) ^ (-18 : ℤ)
private def vacLeftState : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ := (vacDelta, 0, vacDelta)
private def vacRightState : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ :=
  (1, (3 - 6 * vacDelta) • EuclideanSpace.single 0 (1 : ℝ),
    (1 / 2 : ℝ) * (3 - 6 * vacDelta) ^ 2 + vacDelta ^ 2)
private def vacWeight (k : Fin 5) : ℝ := ![1 / 2, 1 / 8, 1 / 8, 1 / 8, 1 / 8] k
private def vacDist (k : Fin 5) (p : ℤ × ℤ) : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ :=
  if p.1 ≤ 0 then (1 / 5 : ℝ) • vacLeftState
  else (if p = (1, 0) then vacWeight k else (1 / 5 : ℝ)) • vacRightState
private lemma vacDelta_pos : 0 < vacDelta := by dsimp only [vacDelta]; positivity
private lemma vacDelta_lt : vacDelta < 1 / 100 := by dsimp only [vacDelta]; norm_num

private lemma smul_mem_eulerAdmissibleSet {d : ℕ} {c : ℝ} (hc : 0 < c)
    {U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ} (hU : U ∈ CompressibleEuler.eulerAdmissibleSet d) :
    c • U ∈ CompressibleEuler.eulerAdmissibleSet d := by
  rw [CompressibleEuler.mem_eulerAdmissibleSet_iff] at hU ⊢
  refine ⟨mul_pos hc hU.1, ?_⟩
  change c * U.2.2 - ‖c • U.2.1‖ ^ 2 / (2 * (c * U.1)) > 0
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hid : c * U.2.2 - c ^ 2 * ‖U.2.1‖ ^ 2 / (2 * (c * U.1)) =
      c * (U.2.2 - ‖U.2.1‖ ^ 2 / (2 * U.1)) := by field_simp [hc.ne', hU.1.ne']
  rw [hid]; exact mul_pos hc hU.2

private lemma vacLeftState_admissible :
    vacLeftState ∈ CompressibleEuler.eulerAdmissibleSet 2 := by
  rw [eulerAdmissibleSet_two_iff_velocity]; simp [vacLeftState, vacDelta_pos]

private lemma vacRightState_admissible :
    vacRightState ∈ CompressibleEuler.eulerAdmissibleSet 2 := by
  rw [eulerAdmissibleSet_two_iff_velocity]
  have h0 : vacRightState.2.1 0 = 3 - 6 * vacDelta := by simp [vacRightState]
  have h1 : vacRightState.2.1 1 = 0 := by simp [vacRightState]
  have hρ : vacRightState.1 = 1 := rfl
  have hE : vacRightState.2.2 = (1 / 2 : ℝ) * (3 - 6 * vacDelta) ^ 2 + vacDelta ^ 2 := rfl
  rw [hρ, h0, h1, hE]
  exact ⟨zero_lt_one, by linarith [sq_pos_of_pos vacDelta_pos]⟩

private lemma vacMacro_eq (p : ℤ × ℤ) :
    d2q5MacroOfDist vacDist p = if p.1 ≤ 0 then vacLeftState else vacRightState := by
  rw [d2q5MacroOfDist_def, Fin.sum_univ_five]; dsimp only [vacDist, vacWeight]
  split_ifs with hp hp1 <;> simp only [← add_smul] <;> norm_num

private lemma vacStarX_zero_fst :
    (d2q5StarStateX (CompressibleEuler.eulerFlux (5 / 3) 0) (1 / 2) 12
      (d2q5MacroOfDist vacDist) 0 0).1 = (3 / 2 : ℝ) * vacDelta := by
  rw [d2q5StarStateX_def, vacMacro_eq, vacMacro_eq]
  have hnot : ¬ ((0 : ℤ) + 1 ≤ 0) := by omega
  simp only [hnot, ↓reduceIte, le_refl, Prod.fst_sub, Prod.fst_add,
    Prod.smul_fst, smul_eq_mul, CompressibleEuler.eulerFlux_fst]
  have hL : vacLeftState.1 = vacDelta := rfl; have hR : vacRightState.1 = 1 := rfl
  have hmL : vacLeftState.2.1 0 = 0 := by simp [vacLeftState]
  have hmR : vacRightState.2.1 0 = 3 - 6 * vacDelta := by simp [vacRightState]
  rw [hL, hR, hmL, hmR]; ring

private lemma vacStarX_const_fst {i : ℤ} {c : ℝ} {U : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ}
    (h1 : d2q5MacroOfDist vacDist (i, 0) = U)
    (h2 : d2q5MacroOfDist vacDist (i + 1, 0) = U) (hU : U.1 = c) :
    (d2q5StarStateX (CompressibleEuler.eulerFlux (5 / 3) 0) (1 / 2) 12
      (d2q5MacroOfDist vacDist) i 0).1 = c := by
  rw [d2q5StarStateX_def, h1, h2]
  simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, sub_self, smul_zero, sub_zero, hU]; ring

private lemma vacStarY_const_fst (i j : ℤ) {c : ℝ} {U : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ}
    (h : ∀ k : ℤ, d2q5MacroOfDist vacDist (i, k) = U) (hU : U.1 = c) :
    (d2q5StarStateY (CompressibleEuler.eulerFlux (5 / 3) 1) (1 / 2) 12
      (d2q5MacroOfDist vacDist) i j).1 = c := by
  rw [d2q5StarStateY_def, h j, h (j + 1)]
  simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, sub_self, smul_zero, sub_zero, hU]; ring

private lemma vacDeltaFluxX_fst :
    (d2q5SecondOrderDeltaFluxX (CompressibleEuler.eulerFlux (5 / 3) 0) (1 / 2) 12
      vacDist 0 0).1 = (3 / 2 : ℝ) - (39 / 10 : ℝ) * vacDelta := by
  rw [d2q5SecondOrderDeltaFluxX_def, vacMacro_eq, vacMacro_eq]
  have h1 : ¬ ((1 : ℤ) ≤ 0) := by omega
  simp only [le_refl, ↓reduceIte, zero_add, h1, d2q5Maxwellian_zero, d2q5Maxwellian_one,
    Prod.smul_fst, Prod.fst_add, Prod.fst_sub, smul_eq_mul, CompressibleEuler.eulerFlux_fst]
  have hL : vacLeftState.1 = vacDelta := rfl; have hR : vacRightState.1 = 1 := rfl
  have hmL : vacLeftState.2.1 0 = 0 := by simp [vacLeftState]
  have hmR : vacRightState.2.1 0 = 3 - 6 * vacDelta := by simp [vacRightState]
  have hu0 : (vacDist 0 (0, 0)).1 = (1 / 5 : ℝ) * vacDelta := by simp [vacDist, vacLeftState]
  have hu1 : (vacDist 1 (1, 0)).1 = 1 / 8 := by simp [vacDist, vacWeight, h1, vacRightState]
  rw [hL, hR, hmL, hmR, hu0, hu1]; ring

private lemma vacLmpLower_zero :
    d2q5LmpLower (CompressibleEuler.eulerFlux (5 / 3) 0)
      (CompressibleEuler.eulerFlux (5 / 3) 1) (1 / 2) 12 (d2q5MacroOfDist vacDist) 0 0 =
      vacDelta := by
  have hL : ∀ k : ℤ, d2q5MacroOfDist vacDist (0, k) = vacLeftState := fun k ↦ by
    rw [vacMacro_eq]; simp
  have hLneg : d2q5MacroOfDist vacDist (-1, 0) = vacLeftState := by rw [vacMacro_eq]; simp
  rw [d2q5LmpLower_def, show (0 : ℤ) - 1 = -1 by norm_num, vacStarX_const_fst hLneg (hL 0) rfl,
    vacStarX_zero_fst, vacStarY_const_fst 0 (-1) hL rfl, vacStarY_const_fst 0 0 hL rfl,
    hL 0, d2q5StencilMin5_def]
  have hlt : vacDelta ≤ (3 / 2 : ℝ) * vacDelta := by linarith [vacDelta_pos]
  rw [show vacLeftState.1 = vacDelta from rfl, min_self, min_eq_right hlt, min_self, min_self]

private lemma vacLmpUpper_one :
    d2q5LmpUpper (CompressibleEuler.eulerFlux (5 / 3) 0)
      (CompressibleEuler.eulerFlux (5 / 3) 1) (1 / 2) 12 (d2q5MacroOfDist vacDist) 1 0 = 1 := by
  have hR : ∀ k : ℤ, d2q5MacroOfDist vacDist (1, k) = vacRightState := fun k ↦ by
    rw [vacMacro_eq]; simp
  have hR2 : d2q5MacroOfDist vacDist (1 + 1, 0) = vacRightState := by rw [vacMacro_eq]; simp
  rw [d2q5LmpUpper_def, show (1 : ℤ) - 1 = 0 by norm_num, show (0 : ℤ) - 1 = -1 by norm_num,
    vacStarX_zero_fst, vacStarX_const_fst (hR 0) hR2 rfl, vacStarY_const_fst 1 (-1) hR rfl,
    vacStarY_const_fst 1 0 hR rfl, hR 0, d2q5StencilMax5_def]
  have hlt : (3 / 2 : ℝ) * vacDelta ≤ 1 := by linarith [vacDelta_lt]
  rw [show vacRightState.1 = 1 from rfl, max_self, max_self, max_eq_right hlt, max_self]

/-- **Near-vacuum counterexample to the unguarded limiter hierarchy** (Section 3.3.4, line 640):
on a genuine 2D compressible Euler distribution state (`ℝ × EuclideanSpace ℝ (Fin 2) × ℝ`,
`γ = 5 / 3`, `α = 1 / 2`, `a = 12`, `eps = (10 : ℝ) ^ (-16 : ℤ)`) whose kinetic populations
and macroscopic states lie in `CompressibleEuler.eulerAdmissibleSet 2` everywhere, near-vacuum
density (`δ = 10⁻¹⁸`) yields `d2q5PpDensityLimiterX = 0 < d2q5LmpDensityLimiterX <
d2q5RlmpDensityLimiterX`. -/
theorem ppDensityLimiter_lt_lmp_rlmp_near_vacuum_counterexample :
    ∃ uDist : Fin 5 → ℤ × ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ,
      let γ : ℝ := 5 / 3
      let f := CompressibleEuler.eulerFlux γ 0
      let g := CompressibleEuler.eulerFlux γ 1
      let α : ℝ := 1 / 2
      let a : ℝ := 12
      let eps : ℝ := (10 : ℝ) ^ (-16 : ℤ)
      (∀ (k : Fin 5) (p : ℤ × ℤ), uDist k p ∈ CompressibleEuler.eulerAdmissibleSet 2) ∧
        (∀ p : ℤ × ℤ, d2q5MacroOfDist uDist p ∈ CompressibleEuler.eulerAdmissibleSet 2) ∧
        d2q5PpDensityLimiterX f α a eps uDist 0 0 = 0 ∧
        0 < d2q5LmpDensityLimiterX f g α a uDist 0 0 ∧
        d2q5LmpDensityLimiterX f g α a uDist 0 0 <
          d2q5RlmpDensityLimiterX f g α a uDist 0 0 := by
  have hdF_gt : (1 : ℝ) < 3 / 2 - (39 / 10 : ℝ) * vacDelta := by linarith [vacDelta_lt]
  have hdF_pos : (0 : ℝ) < 3 / 2 - (39 / 10 : ℝ) * vacDelta := by linarith
  refine ⟨vacDist, ?_, ?_, ?_, ?_, ?_⟩
  · intro k p; dsimp only [vacDist]
    split_ifs with hp hp1
    · exact smul_mem_eulerAdmissibleSet (by norm_num) vacLeftState_admissible
    · refine smul_mem_eulerAdmissibleSet ?_ vacRightState_admissible
      dsimp only [vacWeight]; fin_cases k <;> norm_num
    · exact smul_mem_eulerAdmissibleSet (by norm_num) vacRightState_admissible
  · intro p; rw [vacMacro_eq]; split_ifs
    · exact vacLeftState_admissible
    · exact vacRightState_admissible
  · rw [d2q5PpDensityLimiterX_def, vacDeltaFluxX_fst, vacStarX_zero_fst, d2q5Kappa_def]
    dsimp only
    split_ifs with h0
    · linarith
    · rw [abs_of_pos hdF_pos]
      have hdiv : (12 * (1 - 1 / 2 : ℝ) / 2) * ((3 / 2 : ℝ) * vacDelta) /
          (3 / 2 - (39 / 10 : ℝ) * vacDelta) < (10 : ℝ) ^ (-16 : ℤ) := by
        rw [show (12 * (1 - 1 / 2 : ℝ) / 2) * ((3 / 2 : ℝ) * vacDelta) = (9 / 2 : ℝ) * vacDelta by
          ring, div_lt_iff₀ hdF_pos]
        have hsmall : (9 / 2 : ℝ) * vacDelta < (10 : ℝ) ^ (-16 : ℤ) := by
          dsimp only [vacDelta]; norm_num
        have heps_pos : (0 : ℝ) < (10 : ℝ) ^ (-16 : ℤ) := by positivity
        nlinarith
      exact max_eq_left (sub_nonpos.mpr hdiv.le)
  · rw [d2q5LmpDensityLimiterX_def, d2q5BoundDensityLimiterX_def, vacDeltaFluxX_fst,
      vacStarX_zero_fst, d2q5Kappa_def]
    simp only [zero_add, vacLmpLower_zero, vacLmpUpper_one]
    split_ifs with h0
    · exact absurd h0 hdF_pos.ne'
    · rw [show (3 / 2 : ℝ) * vacDelta - vacDelta = (1 / 2 : ℝ) * vacDelta by ring,
        min_eq_right (by linarith [vacDelta_lt])]
      exact div_pos (by linarith [vacDelta_pos]) hdF_pos
  · rw [d2q5LmpDensityLimiterX_def, d2q5RlmpDensityLimiterX_def, d2q5BoundDensityLimiterX_def,
      d2q5BoundDensityLimiterX_def, vacDeltaFluxX_fst, vacStarX_zero_fst, d2q5Kappa_def]
    simp only [zero_add, vacLmpLower_zero, vacLmpUpper_one, d2q5RlmpLower_def, d2q5RlmpUpper_def]
    split_ifs with h0
    · exact absurd h0 hdF_pos.ne'
    · rw [show (3 / 2 : ℝ) * vacDelta - vacDelta = (1 / 2 : ℝ) * vacDelta by ring,
        show (3 / 2 : ℝ) * vacDelta - (999 / 1000 : ℝ) * vacDelta = (501 / 1000 : ℝ) * vacDelta by
          ring, min_eq_right (by linarith [vacDelta_lt]), min_eq_right (by linarith [vacDelta_lt])]
      exact div_lt_div_of_pos_right (by linarith [vacDelta_pos]) hdF_pos

end NearVacuumCounterexample

end Papers.arxiv_2411_15001
