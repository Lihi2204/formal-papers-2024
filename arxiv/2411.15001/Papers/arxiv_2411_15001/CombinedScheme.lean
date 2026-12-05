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

public import Papers.arxiv_2411_15001.DensityLimiters
public import Papers.arxiv_2411_15001.PressureGQL

/-!
# Combined Convex Flux-Limited Scheme and Multi-Step Invariance

Formalizes the combined blending rules of Section 3 (`\label{sec:positive and BP}`, line 554) and
multi-step invariant-domain preservation of Wissocq, Liu, and Abgrall (*A positive- and
bound-preserving vectorial lattice Boltzmann method in two dimensions*), uniting
`Papers.«arxiv-2411.15001».DensityLimiters` and `Papers.«arxiv-2411.15001».PressureGQL`:

1. **Combined density–pressure flux limiters** (`main.tex` line 554):
   interface blending parameters `d2q5CombinedPpLimiterX`/`Y`, `d2q5CombinedLmpLimiterX`/`Y`, and
   `d2q5CombinedRlmpLimiterX`/`Y` defined as $\min(1, \theta^{\rho,n}, \theta^{p,n})$,
   nonnegativity, unit upper bound, equilibrium reduction to `1`, and combined limiter hierarchy.
2. **One-step and `ℕ`-indexed multi-step invariant-domain preservation**:
   star-state and stencil-bound consequences of `d2q5FirstOrderMacroStep_mem_eulerAdmissibleSet`,
   one-step 2D compressible Euler admissibility (`u^{n+1} ∈ eulerAdmissibleSet 2`, `0 < ρ^{n+1}`,
   `0 < p^{n+1}`) and LMP/RLMP density bounds, `ℕ`-indexed trajectory evolution `d2q5BlendedTraj`,
   and general multi-step invariant-domain theorems under per-step Bouchut wave-speed bounds.
3. **Active combined-limiter non-vacuity witness**:
   `d2q5Combined_euler_admissible_witness` showing unblended `θ = 1` exits
   `CompressibleEuler.eulerAdmissibleSet 2` (`p = -2/3 < 0`) while all three combined limiters keep
   $0 = \theta_{\mathrm{cLMP}} < \theta_{\mathrm{cRLMP}} < \theta_{\mathrm{cPP}} < 1$ and preserve
   admissibility and density bounds.

## Main declarations

- Combined limiters & hierarchy: `d2q5CombinedPpLimiterX`, `d2q5CombinedPpLimiterY`,
  `d2q5CombinedLmpLimiterX`, `d2q5CombinedLmpLimiterY`, `d2q5CombinedRlmpLimiterX`,
  `d2q5CombinedRlmpLimiterY`, `d2q5CombinedLimiterX_hierarchy_zero`,
  `d2q5CombinedLimiterX_hierarchy`.
- One-step & multi-step combined theorems: `d2q5StarStates_mem_eulerAdmissibleSet`,
  `d2q5BlendedMacroStep_combined_pp`, `d2q5BlendedMacroStep_combined_lmp`,
  `d2q5BlendedMacroStep_combined_rlmp`, `d2q5BlendedTraj`, `d2q5BlendedTraj_combined_pp`,
  `d2q5BlendedTraj_combined_lmp`, `d2q5BlendedTraj_combined_rlmp`.
- Active witness: `d2q5Combined_euler_admissible_witness`.

## Source correspondence

Corresponds to `main.tex` line 554 and Section 3's convex
invariant-domain framework (`\label{sec:positive and BP}`). See `README.md#formalization-notes`.
-/

@[expose] public section

open scoped BigOperators CompressibleEuler

noncomputable section

namespace Papers.arxiv_2411_15001

open PaperLib VectorialLBM

/-! ### 1. Combined Density–Pressure Flux Limiters and Limiter Hierarchy -/

section CombinedLimiters

/-- Combined positivity-preserving (PP) $x$-interface blending parameter
$\theta_{i+1/2,j}^n = \min(1, \theta_{i+1/2,j}^{\rho,n}, \theta_{i+1/2,j}^{p,n})$ using the PP
density limiter. -/
def d2q5CombinedPpLimiterX
    (f : (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) → (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ))
    (α a eps : ℝ) (uDist : Fin 5 → ℤ × ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ)
    (i j : ℤ) : ℝ :=
  min 1 (min (d2q5PpDensityLimiterX f α a eps uDist i j)
    (d2q5PressureLimiterX f α a eps uDist i j))

/-- Combined positivity-preserving (PP) $y$-interface blending parameter
$\theta_{i,j+1/2}^n = \min(1, \theta_{i,j+1/2}^{\rho,n}, \theta_{i,j+1/2}^{p,n})$ using the PP
density limiter. -/
def d2q5CombinedPpLimiterY
    (g : (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) → (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ))
    (α a eps : ℝ) (uDist : Fin 5 → ℤ × ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ)
    (i j : ℤ) : ℝ :=
  min 1 (min (d2q5PpDensityLimiterY g α a eps uDist i j)
    (d2q5PressureLimiterY g α a eps uDist i j))

/-- Combined local-maximum-principle (LMP) $x$-interface blending parameter
$\theta_{i+1/2,j}^n = \min(1, \theta_{i+1/2,j}^{\rho,n}, \theta_{i+1/2,j}^{p,n})$ using the LMP
density limiter. -/
def d2q5CombinedLmpLimiterX
    (f g : (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) → (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ))
    (α a eps : ℝ) (uDist : Fin 5 → ℤ × ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ)
    (i j : ℤ) : ℝ :=
  min 1 (min (d2q5LmpDensityLimiterX f g α a uDist i j)
    (d2q5PressureLimiterX f α a eps uDist i j))

/-- Combined local-maximum-principle (LMP) $y$-interface blending parameter
$\theta_{i,j+1/2}^n = \min(1, \theta_{i,j+1/2}^{\rho,n}, \theta_{i,j+1/2}^{p,n})$ using the LMP
density limiter. -/
def d2q5CombinedLmpLimiterY
    (f g : (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) → (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ))
    (α a eps : ℝ) (uDist : Fin 5 → ℤ × ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ)
    (i j : ℤ) : ℝ :=
  min 1 (min (d2q5LmpDensityLimiterY f g α a uDist i j)
    (d2q5PressureLimiterY g α a eps uDist i j))

/-- Combined relaxed-LMP (RLMP) $x$-interface blending parameter
$\theta_{i+1/2,j}^n = \min(1, \theta_{i+1/2,j}^{\rho,n}, \theta_{i+1/2,j}^{p,n})$ using the RLMP
density limiter. -/
def d2q5CombinedRlmpLimiterX
    (f g : (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) → (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ))
    (α a eps : ℝ) (uDist : Fin 5 → ℤ × ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ)
    (i j : ℤ) : ℝ :=
  min 1 (min (d2q5RlmpDensityLimiterX f g α a uDist i j)
    (d2q5PressureLimiterX f α a eps uDist i j))

/-- Combined relaxed-LMP (RLMP) $y$-interface blending parameter
$\theta_{i,j+1/2}^n = \min(1, \theta_{i,j+1/2}^{\rho,n}, \theta_{i,j+1/2}^{p,n})$ using the RLMP
density limiter. -/
def d2q5CombinedRlmpLimiterY
    (f g : (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) → (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ))
    (α a eps : ℝ) (uDist : Fin 5 → ℤ × ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ)
    (i j : ℤ) : ℝ :=
  min 1 (min (d2q5RlmpDensityLimiterY f g α a uDist i j)
    (d2q5PressureLimiterY g α a eps uDist i j))

theorem d2q5CombinedPpLimiterX_def
    (f : (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) → (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ))
    (α a eps : ℝ) (uDist : Fin 5 → ℤ × ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) (i j : ℤ) :
    d2q5CombinedPpLimiterX f α a eps uDist i j =
      min 1 (min (d2q5PpDensityLimiterX f α a eps uDist i j)
        (d2q5PressureLimiterX f α a eps uDist i j)) := rfl

theorem d2q5CombinedPpLimiterY_def
    (g : (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) → (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ))
    (α a eps : ℝ) (uDist : Fin 5 → ℤ × ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) (i j : ℤ) :
    d2q5CombinedPpLimiterY g α a eps uDist i j =
      min 1 (min (d2q5PpDensityLimiterY g α a eps uDist i j)
        (d2q5PressureLimiterY g α a eps uDist i j)) := rfl

theorem d2q5CombinedLmpLimiterX_def
    (f g : (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) → (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ))
    (α a eps : ℝ) (uDist : Fin 5 → ℤ × ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) (i j : ℤ) :
    d2q5CombinedLmpLimiterX f g α a eps uDist i j =
      min 1 (min (d2q5LmpDensityLimiterX f g α a uDist i j)
        (d2q5PressureLimiterX f α a eps uDist i j)) := rfl

theorem d2q5CombinedLmpLimiterY_def
    (f g : (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) → (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ))
    (α a eps : ℝ) (uDist : Fin 5 → ℤ × ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) (i j : ℤ) :
    d2q5CombinedLmpLimiterY f g α a eps uDist i j =
      min 1 (min (d2q5LmpDensityLimiterY f g α a uDist i j)
        (d2q5PressureLimiterY g α a eps uDist i j)) := rfl

theorem d2q5CombinedRlmpLimiterX_def
    (f g : (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) → (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ))
    (α a eps : ℝ) (uDist : Fin 5 → ℤ × ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) (i j : ℤ) :
    d2q5CombinedRlmpLimiterX f g α a eps uDist i j =
      min 1 (min (d2q5RlmpDensityLimiterX f g α a uDist i j)
        (d2q5PressureLimiterX f α a eps uDist i j)) := rfl

theorem d2q5CombinedRlmpLimiterY_def
    (f g : (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) → (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ))
    (α a eps : ℝ) (uDist : Fin 5 → ℤ × ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) (i j : ℤ) :
    d2q5CombinedRlmpLimiterY f g α a eps uDist i j =
      min 1 (min (d2q5RlmpDensityLimiterY f g α a uDist i j)
        (d2q5PressureLimiterY g α a eps uDist i j)) := rfl

theorem d2q5CombinedPpLimiterX_nonneg
    (f : (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) → (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ))
    (α a eps : ℝ) (uDist : Fin 5 → ℤ × ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) (i j : ℤ) :
    0 ≤ d2q5CombinedPpLimiterX f α a eps uDist i j := by
  rw [d2q5CombinedPpLimiterX_def]
  exact le_min zero_le_one (le_min (d2q5PpDensityLimiterX_nonneg _ _ _ _ _ _ _)
    (d2q5PressureLimiterX_nonneg _ _ _ _ _ _ _))

theorem d2q5CombinedPpLimiterY_nonneg
    (g : (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) → (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ))
    (α a eps : ℝ) (uDist : Fin 5 → ℤ × ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) (i j : ℤ) :
    0 ≤ d2q5CombinedPpLimiterY g α a eps uDist i j := by
  rw [d2q5CombinedPpLimiterY_def]
  exact le_min zero_le_one (le_min (d2q5PpDensityLimiterY_nonneg _ _ _ _ _ _ _)
    (d2q5PressureLimiterY_nonneg _ _ _ _ _ _ _))

theorem d2q5CombinedLmpLimiterX_nonneg
    (f g : (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) → (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ))
    {α a : ℝ} (hκ : 0 ≤ d2q5Kappa α a) (eps : ℝ)
    (uDist : Fin 5 → ℤ × ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) (i j : ℤ) :
    0 ≤ d2q5CombinedLmpLimiterX f g α a eps uDist i j := by
  rw [d2q5CombinedLmpLimiterX_def]
  exact le_min zero_le_one (le_min (d2q5LmpDensityLimiterX_nonneg f g hκ uDist i j)
    (d2q5PressureLimiterX_nonneg _ _ _ _ _ _ _))

theorem d2q5CombinedLmpLimiterY_nonneg
    (f g : (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) → (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ))
    {α a : ℝ} (hκ : 0 ≤ d2q5Kappa α a) (eps : ℝ)
    (uDist : Fin 5 → ℤ × ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) (i j : ℤ) :
    0 ≤ d2q5CombinedLmpLimiterY f g α a eps uDist i j := by
  rw [d2q5CombinedLmpLimiterY_def]
  exact le_min zero_le_one (le_min (d2q5LmpDensityLimiterY_nonneg f g hκ uDist i j)
    (d2q5PressureLimiterY_nonneg _ _ _ _ _ _ _))

theorem d2q5CombinedRlmpLimiterX_nonneg
    (f g : (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) → (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ))
    {α a : ℝ} (hκ : 0 ≤ d2q5Kappa α a) (eps : ℝ)
    (uDist : Fin 5 → ℤ × ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) (i j : ℤ)
    (hC : 0 ≤ d2q5LmpLower f g α a (d2q5MacroOfDist uDist) i j)
    (hR : 0 ≤ d2q5LmpLower f g α a (d2q5MacroOfDist uDist) (i + 1) j) :
    0 ≤ d2q5CombinedRlmpLimiterX f g α a eps uDist i j := by
  rw [d2q5CombinedRlmpLimiterX_def]
  exact le_min zero_le_one (le_min (d2q5RlmpDensityLimiterX_nonneg f g hκ uDist i j hC hR)
    (d2q5PressureLimiterX_nonneg _ _ _ _ _ _ _))

theorem d2q5CombinedRlmpLimiterY_nonneg
    (f g : (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) → (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ))
    {α a : ℝ} (hκ : 0 ≤ d2q5Kappa α a) (eps : ℝ)
    (uDist : Fin 5 → ℤ × ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) (i j : ℤ)
    (hC : 0 ≤ d2q5LmpLower f g α a (d2q5MacroOfDist uDist) i j)
    (hU : 0 ≤ d2q5LmpLower f g α a (d2q5MacroOfDist uDist) i (j + 1)) :
    0 ≤ d2q5CombinedRlmpLimiterY f g α a eps uDist i j := by
  rw [d2q5CombinedRlmpLimiterY_def]
  exact le_min zero_le_one (le_min (d2q5RlmpDensityLimiterY_nonneg f g hκ uDist i j hC hU)
    (d2q5PressureLimiterY_nonneg _ _ _ _ _ _ _))

theorem d2q5CombinedPpLimiterX_le_one
    (f : (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) → (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ))
    (α a eps : ℝ) (uDist : Fin 5 → ℤ × ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) (i j : ℤ) :
    d2q5CombinedPpLimiterX f α a eps uDist i j ≤ 1 := by
  rw [d2q5CombinedPpLimiterX_def]; exact min_le_left _ _

theorem d2q5CombinedPpLimiterY_le_one
    (g : (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) → (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ))
    (α a eps : ℝ) (uDist : Fin 5 → ℤ × ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) (i j : ℤ) :
    d2q5CombinedPpLimiterY g α a eps uDist i j ≤ 1 := by
  rw [d2q5CombinedPpLimiterY_def]; exact min_le_left _ _

theorem d2q5CombinedLmpLimiterX_le_one
    (f g : (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) → (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ))
    (α a eps : ℝ) (uDist : Fin 5 → ℤ × ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) (i j : ℤ) :
    d2q5CombinedLmpLimiterX f g α a eps uDist i j ≤ 1 := by
  rw [d2q5CombinedLmpLimiterX_def]; exact min_le_left _ _

theorem d2q5CombinedLmpLimiterY_le_one
    (f g : (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) → (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ))
    (α a eps : ℝ) (uDist : Fin 5 → ℤ × ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) (i j : ℤ) :
    d2q5CombinedLmpLimiterY f g α a eps uDist i j ≤ 1 := by
  rw [d2q5CombinedLmpLimiterY_def]; exact min_le_left _ _

theorem d2q5CombinedRlmpLimiterX_le_one
    (f g : (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) → (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ))
    (α a eps : ℝ) (uDist : Fin 5 → ℤ × ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) (i j : ℤ) :
    d2q5CombinedRlmpLimiterX f g α a eps uDist i j ≤ 1 := by
  rw [d2q5CombinedRlmpLimiterX_def]; exact min_le_left _ _

theorem d2q5CombinedRlmpLimiterY_le_one
    (f g : (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) → (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ))
    (α a eps : ℝ) (uDist : Fin 5 → ℤ × ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) (i j : ℤ) :
    d2q5CombinedRlmpLimiterY f g α a eps uDist i j ≤ 1 := by
  rw [d2q5CombinedRlmpLimiterY_def]; exact min_le_left _ _

theorem d2q5CombinedPpLimiterX_le_density
    (f : (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) → (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ))
    (α a eps : ℝ) (uDist : Fin 5 → ℤ × ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) (i j : ℤ) :
    d2q5CombinedPpLimiterX f α a eps uDist i j ≤
      d2q5PpDensityLimiterX f α a eps uDist i j := by
  rw [d2q5CombinedPpLimiterX_def]; exact (min_le_right _ _).trans (min_le_left _ _)

theorem d2q5CombinedPpLimiterY_le_density
    (g : (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) → (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ))
    (α a eps : ℝ) (uDist : Fin 5 → ℤ × ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) (i j : ℤ) :
    d2q5CombinedPpLimiterY g α a eps uDist i j ≤
      d2q5PpDensityLimiterY g α a eps uDist i j := by
  rw [d2q5CombinedPpLimiterY_def]; exact (min_le_right _ _).trans (min_le_left _ _)

theorem d2q5CombinedLmpLimiterX_le_density
    (f g : (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) → (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ))
    (α a eps : ℝ) (uDist : Fin 5 → ℤ × ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) (i j : ℤ) :
    d2q5CombinedLmpLimiterX f g α a eps uDist i j ≤
      d2q5LmpDensityLimiterX f g α a uDist i j := by
  rw [d2q5CombinedLmpLimiterX_def]; exact (min_le_right _ _).trans (min_le_left _ _)

theorem d2q5CombinedLmpLimiterY_le_density
    (f g : (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) → (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ))
    (α a eps : ℝ) (uDist : Fin 5 → ℤ × ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) (i j : ℤ) :
    d2q5CombinedLmpLimiterY f g α a eps uDist i j ≤
      d2q5LmpDensityLimiterY f g α a uDist i j := by
  rw [d2q5CombinedLmpLimiterY_def]; exact (min_le_right _ _).trans (min_le_left _ _)

theorem d2q5CombinedRlmpLimiterX_le_density
    (f g : (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) → (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ))
    (α a eps : ℝ) (uDist : Fin 5 → ℤ × ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) (i j : ℤ) :
    d2q5CombinedRlmpLimiterX f g α a eps uDist i j ≤
      d2q5RlmpDensityLimiterX f g α a uDist i j := by
  rw [d2q5CombinedRlmpLimiterX_def]; exact (min_le_right _ _).trans (min_le_left _ _)

theorem d2q5CombinedRlmpLimiterY_le_density
    (f g : (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) → (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ))
    (α a eps : ℝ) (uDist : Fin 5 → ℤ × ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) (i j : ℤ) :
    d2q5CombinedRlmpLimiterY f g α a eps uDist i j ≤
      d2q5RlmpDensityLimiterY f g α a uDist i j := by
  rw [d2q5CombinedRlmpLimiterY_def]; exact (min_le_right _ _).trans (min_le_left _ _)

theorem d2q5CombinedPpLimiterX_le_pressure
    (f : (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) → (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ))
    (α a eps : ℝ) (uDist : Fin 5 → ℤ × ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) (i j : ℤ) :
    d2q5CombinedPpLimiterX f α a eps uDist i j ≤
      d2q5PressureLimiterX f α a eps uDist i j := by
  rw [d2q5CombinedPpLimiterX_def]; exact (min_le_right _ _).trans (min_le_right _ _)

theorem d2q5CombinedPpLimiterY_le_pressure
    (g : (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) → (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ))
    (α a eps : ℝ) (uDist : Fin 5 → ℤ × ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) (i j : ℤ) :
    d2q5CombinedPpLimiterY g α a eps uDist i j ≤
      d2q5PressureLimiterY g α a eps uDist i j := by
  rw [d2q5CombinedPpLimiterY_def]; exact (min_le_right _ _).trans (min_le_right _ _)

theorem d2q5CombinedLmpLimiterX_le_pressure
    (f g : (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) → (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ))
    (α a eps : ℝ) (uDist : Fin 5 → ℤ × ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) (i j : ℤ) :
    d2q5CombinedLmpLimiterX f g α a eps uDist i j ≤
      d2q5PressureLimiterX f α a eps uDist i j := by
  rw [d2q5CombinedLmpLimiterX_def]; exact (min_le_right _ _).trans (min_le_right _ _)

theorem d2q5CombinedLmpLimiterY_le_pressure
    (f g : (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) → (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ))
    (α a eps : ℝ) (uDist : Fin 5 → ℤ × ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) (i j : ℤ) :
    d2q5CombinedLmpLimiterY f g α a eps uDist i j ≤
      d2q5PressureLimiterY g α a eps uDist i j := by
  rw [d2q5CombinedLmpLimiterY_def]; exact (min_le_right _ _).trans (min_le_right _ _)

theorem d2q5CombinedRlmpLimiterX_le_pressure
    (f g : (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) → (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ))
    (α a eps : ℝ) (uDist : Fin 5 → ℤ × ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) (i j : ℤ) :
    d2q5CombinedRlmpLimiterX f g α a eps uDist i j ≤
      d2q5PressureLimiterX f α a eps uDist i j := by
  rw [d2q5CombinedRlmpLimiterX_def]; exact (min_le_right _ _).trans (min_le_right _ _)

theorem d2q5CombinedRlmpLimiterY_le_pressure
    (f g : (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) → (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ))
    (α a eps : ℝ) (uDist : Fin 5 → ℤ × ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) (i j : ℤ) :
    d2q5CombinedRlmpLimiterY f g α a eps uDist i j ≤
      d2q5PressureLimiterY g α a eps uDist i j := by
  rw [d2q5CombinedRlmpLimiterY_def]; exact (min_le_right _ _).trans (min_le_right _ _)

@[simp] theorem d2q5CombinedPpLimiterX_of_eq_maxwellian
    (f g : (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) → (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ))
    (α a eps : ℝ) (u : ℤ × ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) (i j : ℤ) :
    d2q5CombinedPpLimiterX f α a eps
      (fun k p ↦ d2q5Maxwellian f g α a k (u p)) i j = 1 := by
  rw [d2q5CombinedPpLimiterX_def, d2q5PpDensityLimiterX_of_eq_maxwellian,
    d2q5PressureLimiterX_of_eq_maxwellian, min_self, min_self]

@[simp] theorem d2q5CombinedPpLimiterY_of_eq_maxwellian
    (f g : (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) → (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ))
    (α a eps : ℝ) (u : ℤ × ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) (i j : ℤ) :
    d2q5CombinedPpLimiterY g α a eps
      (fun k p ↦ d2q5Maxwellian f g α a k (u p)) i j = 1 := by
  rw [d2q5CombinedPpLimiterY_def, d2q5PpDensityLimiterY_of_eq_maxwellian,
    d2q5PressureLimiterY_of_eq_maxwellian, min_self, min_self]

@[simp] theorem d2q5CombinedLmpLimiterX_of_eq_maxwellian
    (f g : (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) → (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ))
    (α a eps : ℝ) (u : ℤ × ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) (i j : ℤ) :
    d2q5CombinedLmpLimiterX f g α a eps
      (fun k p ↦ d2q5Maxwellian f g α a k (u p)) i j = 1 := by
  rw [d2q5CombinedLmpLimiterX_def, d2q5LmpDensityLimiterX_of_eq_maxwellian,
    d2q5PressureLimiterX_of_eq_maxwellian, min_self, min_self]

@[simp] theorem d2q5CombinedLmpLimiterY_of_eq_maxwellian
    (f g : (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) → (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ))
    (α a eps : ℝ) (u : ℤ × ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) (i j : ℤ) :
    d2q5CombinedLmpLimiterY f g α a eps
      (fun k p ↦ d2q5Maxwellian f g α a k (u p)) i j = 1 := by
  rw [d2q5CombinedLmpLimiterY_def, d2q5LmpDensityLimiterY_of_eq_maxwellian,
    d2q5PressureLimiterY_of_eq_maxwellian, min_self, min_self]

@[simp] theorem d2q5CombinedRlmpLimiterX_of_eq_maxwellian
    (f g : (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) → (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ))
    (α a eps : ℝ) (u : ℤ × ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) (i j : ℤ) :
    d2q5CombinedRlmpLimiterX f g α a eps
      (fun k p ↦ d2q5Maxwellian f g α a k (u p)) i j = 1 := by
  rw [d2q5CombinedRlmpLimiterX_def, d2q5RlmpDensityLimiterX_of_eq_maxwellian,
    d2q5PressureLimiterX_of_eq_maxwellian, min_self, min_self]

@[simp] theorem d2q5CombinedRlmpLimiterY_of_eq_maxwellian
    (f g : (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) → (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ))
    (α a eps : ℝ) (u : ℤ × ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) (i j : ℤ) :
    d2q5CombinedRlmpLimiterY f g α a eps
      (fun k p ↦ d2q5Maxwellian f g α a k (u p)) i j = 1 := by
  rw [d2q5CombinedRlmpLimiterY_def, d2q5RlmpDensityLimiterY_of_eq_maxwellian,
    d2q5PressureLimiterY_of_eq_maxwellian, min_self, min_self]

/-- **Combined limiter hierarchy at `eps = 0` (`x`-interface)**:
$0 \le \theta_{\mathrm{cLMP}} \le \theta_{\mathrm{cRLMP}} \le \theta_{\mathrm{cPP}}(0)$. -/
theorem d2q5CombinedLimiterX_hierarchy_zero
    (f g : (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) → (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ))
    {α a : ℝ} (hκ : 0 ≤ d2q5Kappa α a)
    (uDist : Fin 5 → ℤ × ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) (i j : ℤ)
    (hC : 0 ≤ d2q5LmpLower f g α a (d2q5MacroOfDist uDist) i j)
    (hR : 0 ≤ d2q5LmpLower f g α a (d2q5MacroOfDist uDist) (i + 1) j) :
    0 ≤ d2q5CombinedLmpLimiterX f g α a 0 uDist i j ∧
      d2q5CombinedLmpLimiterX f g α a 0 uDist i j ≤
        d2q5CombinedRlmpLimiterX f g α a 0 uDist i j ∧
      d2q5CombinedRlmpLimiterX f g α a 0 uDist i j ≤
        d2q5CombinedPpLimiterX f α a 0 uDist i j := by
  have hh := d2q5DensityLimiterX_hierarchy_zero f g hκ uDist i j hC hR
  rw [d2q5CombinedLmpLimiterX_def, d2q5CombinedRlmpLimiterX_def, d2q5CombinedPpLimiterX_def]
  exact ⟨le_min zero_le_one (le_min hh.1 (d2q5PressureLimiterX_nonneg _ _ _ _ _ _ _)),
    min_le_min le_rfl (min_le_min hh.2.1 le_rfl),
    min_le_min le_rfl (min_le_min hh.2.2 le_rfl)⟩

/-- **Combined limiter hierarchy at `eps = 0` (`y`-interface)**:
$0 \le \theta_{\mathrm{cLMP}} \le \theta_{\mathrm{cRLMP}} \le \theta_{\mathrm{cPP}}(0)$. -/
theorem d2q5CombinedLimiterY_hierarchy_zero
    (f g : (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) → (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ))
    {α a : ℝ} (hκ : 0 ≤ d2q5Kappa α a)
    (uDist : Fin 5 → ℤ × ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) (i j : ℤ)
    (hC : 0 ≤ d2q5LmpLower f g α a (d2q5MacroOfDist uDist) i j)
    (hU : 0 ≤ d2q5LmpLower f g α a (d2q5MacroOfDist uDist) i (j + 1)) :
    0 ≤ d2q5CombinedLmpLimiterY f g α a 0 uDist i j ∧
      d2q5CombinedLmpLimiterY f g α a 0 uDist i j ≤
        d2q5CombinedRlmpLimiterY f g α a 0 uDist i j ∧
      d2q5CombinedRlmpLimiterY f g α a 0 uDist i j ≤
        d2q5CombinedPpLimiterY g α a 0 uDist i j := by
  have hh := d2q5DensityLimiterY_hierarchy_zero f g hκ uDist i j hC hU
  rw [d2q5CombinedLmpLimiterY_def, d2q5CombinedRlmpLimiterY_def, d2q5CombinedPpLimiterY_def]
  exact ⟨le_min zero_le_one (le_min hh.1 (d2q5PressureLimiterY_nonneg _ _ _ _ _ _ _)),
    min_le_min le_rfl (min_le_min hh.2.1 le_rfl),
    min_le_min le_rfl (min_le_min hh.2.2 le_rfl)⟩

/-- **Guarded combined limiter hierarchy for general `eps` (`x`-interface)**:
$0 \le \theta_{\mathrm{cLMP}} \le \theta_{\mathrm{cRLMP}} \le \theta_{\mathrm{cPP}}(\epsilon)$. -/
theorem d2q5CombinedLimiterX_hierarchy
    (f g : (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) → (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ))
    {α a : ℝ} (eps : ℝ) (hκ : 0 ≤ d2q5Kappa α a)
    (uDist : Fin 5 → ℤ × ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) (i j : ℤ)
    (hC : 0 ≤ d2q5LmpLower f g α a (d2q5MacroOfDist uDist) i j)
    (hR : 0 ≤ d2q5LmpLower f g α a (d2q5MacroOfDist uDist) (i + 1) j)
    (heps : (d2q5SecondOrderDeltaFluxX f α a uDist i j).1 = 0 ∨
      eps ≤ d2q5Kappa α a * (d2q5StarStateX f α a (d2q5MacroOfDist uDist) i j).1 /
        |(d2q5SecondOrderDeltaFluxX f α a uDist i j).1| -
        d2q5RlmpDensityLimiterX f g α a uDist i j) :
    0 ≤ d2q5CombinedLmpLimiterX f g α a eps uDist i j ∧
      d2q5CombinedLmpLimiterX f g α a eps uDist i j ≤
        d2q5CombinedRlmpLimiterX f g α a eps uDist i j ∧
      d2q5CombinedRlmpLimiterX f g α a eps uDist i j ≤
        d2q5CombinedPpLimiterX f α a eps uDist i j := by
  have hh := d2q5DensityLimiterX_hierarchy f g eps hκ uDist i j hC hR heps
  rw [d2q5CombinedLmpLimiterX_def, d2q5CombinedRlmpLimiterX_def, d2q5CombinedPpLimiterX_def]
  exact ⟨le_min zero_le_one (le_min hh.1 (d2q5PressureLimiterX_nonneg _ _ _ _ _ _ _)),
    min_le_min le_rfl (min_le_min hh.2.1 le_rfl),
    min_le_min le_rfl (min_le_min hh.2.2 le_rfl)⟩

/-- **Guarded combined limiter hierarchy for general `eps` (`y`-interface)**:
$0 \le \theta_{\mathrm{cLMP}} \le \theta_{\mathrm{cRLMP}} \le \theta_{\mathrm{cPP}}(\epsilon)$. -/
theorem d2q5CombinedLimiterY_hierarchy
    (f g : (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) → (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ))
    {α a : ℝ} (eps : ℝ) (hκ : 0 ≤ d2q5Kappa α a)
    (uDist : Fin 5 → ℤ × ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) (i j : ℤ)
    (hC : 0 ≤ d2q5LmpLower f g α a (d2q5MacroOfDist uDist) i j)
    (hU : 0 ≤ d2q5LmpLower f g α a (d2q5MacroOfDist uDist) i (j + 1))
    (heps : (d2q5SecondOrderDeltaFluxY g α a uDist i j).1 = 0 ∨
      eps ≤ d2q5Kappa α a * (d2q5StarStateY g α a (d2q5MacroOfDist uDist) i j).1 /
        |(d2q5SecondOrderDeltaFluxY g α a uDist i j).1| -
        d2q5RlmpDensityLimiterY f g α a uDist i j) :
    0 ≤ d2q5CombinedLmpLimiterY f g α a eps uDist i j ∧
      d2q5CombinedLmpLimiterY f g α a eps uDist i j ≤
        d2q5CombinedRlmpLimiterY f g α a eps uDist i j ∧
      d2q5CombinedRlmpLimiterY f g α a eps uDist i j ≤
        d2q5CombinedPpLimiterY g α a eps uDist i j := by
  have hh := d2q5DensityLimiterY_hierarchy f g eps hκ uDist i j hC hU heps
  rw [d2q5CombinedLmpLimiterY_def, d2q5CombinedRlmpLimiterY_def, d2q5CombinedPpLimiterY_def]
  exact ⟨le_min zero_le_one (le_min hh.1 (d2q5PressureLimiterY_nonneg _ _ _ _ _ _ _)),
    min_le_min le_rfl (min_le_min hh.2.1 le_rfl),
    min_le_min le_rfl (min_le_min hh.2.2 le_rfl)⟩

end CombinedLimiters

/-! ### 2. One-Step and Multi-Step Combined Invariant-Domain Preservation -/

section CombinedInvariantDomain

/-- **Star-state admissibility and strict density positivity**: under Proposition 3's hypotheses,
all four interface star states around `(i, j)` belong to `CompressibleEuler.eulerAdmissibleSet 2`
and have strictly positive density, so `0 < d2q5LmpLower` and `0 < d2q5RlmpLower` at `(i, j)`. -/
theorem d2q5StarStates_mem_eulerAdmissibleSet {γ α β lam : ℝ}
    (hγ : 1 < γ) (hαlo : 1 / 2 ≤ α) (hαhi : α < 1) (hβ : 1 ≤ β)
    {u : ℤ × ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ} {i j : ℤ}
    (hC : u (i, j) ∈ CompressibleEuler.eulerAdmissibleSet 2)
    (hL : u (i - 1, j) ∈ CompressibleEuler.eulerAdmissibleSet 2)
    (hR : u (i + 1, j) ∈ CompressibleEuler.eulerAdmissibleSet 2)
    (hD : u (i, j - 1) ∈ CompressibleEuler.eulerAdmissibleSet 2)
    (hU : u (i, j + 1) ∈ CompressibleEuler.eulerAdmissibleSet 2)
    (hwCx : |CompressibleEuler.velocityOfCons (u (i, j)) 0| +
      Real.sqrt (CompressibleEuler.polytropicSoundSpeedSq γ (u (i, j)).1
        (CompressibleEuler.eulerPressureOfCons γ (u (i, j)))) ≤ lam)
    (hwCy : |CompressibleEuler.velocityOfCons (u (i, j)) 1| +
      Real.sqrt (CompressibleEuler.polytropicSoundSpeedSq γ (u (i, j)).1
        (CompressibleEuler.eulerPressureOfCons γ (u (i, j)))) ≤ lam)
    (hwLx : |CompressibleEuler.velocityOfCons (u (i - 1, j)) 0| +
      Real.sqrt (CompressibleEuler.polytropicSoundSpeedSq γ (u (i - 1, j)).1
        (CompressibleEuler.eulerPressureOfCons γ (u (i - 1, j)))) ≤ lam)
    (hwRx : |CompressibleEuler.velocityOfCons (u (i + 1, j)) 0| +
      Real.sqrt (CompressibleEuler.polytropicSoundSpeedSq γ (u (i + 1, j)).1
        (CompressibleEuler.eulerPressureOfCons γ (u (i + 1, j)))) ≤ lam)
    (hwDy : |CompressibleEuler.velocityOfCons (u (i, j - 1)) 1| +
      Real.sqrt (CompressibleEuler.polytropicSoundSpeedSq γ (u (i, j - 1)).1
        (CompressibleEuler.eulerPressureOfCons γ (u (i, j - 1)))) ≤ lam)
    (hwUy : |CompressibleEuler.velocityOfCons (u (i, j + 1)) 1| +
      Real.sqrt (CompressibleEuler.polytropicSoundSpeedSq γ (u (i, j + 1)).1
        (CompressibleEuler.eulerPressureOfCons γ (u (i, j + 1)))) ≤ lam) :
    let a := 2 * β * lam / (1 - α)
    d2q5StarStateX (CompressibleEuler.eulerFlux γ 0) α a u i j ∈
        CompressibleEuler.eulerAdmissibleSet 2 ∧
      d2q5StarStateX (CompressibleEuler.eulerFlux γ 0) α a u (i - 1) j ∈
        CompressibleEuler.eulerAdmissibleSet 2 ∧
      d2q5StarStateY (CompressibleEuler.eulerFlux γ 1) α a u i j ∈
        CompressibleEuler.eulerAdmissibleSet 2 ∧
      d2q5StarStateY (CompressibleEuler.eulerFlux γ 1) α a u i (j - 1) ∈
        CompressibleEuler.eulerAdmissibleSet 2 ∧
      0 < d2q5LmpLower (CompressibleEuler.eulerFlux γ 0) (CompressibleEuler.eulerFlux γ 1)
        α a u i j ∧
      0 < d2q5RlmpLower (CompressibleEuler.eulerFlux γ 0) (CompressibleEuler.eulerFlux γ 1)
        α a u i j := by
  have hinterm := d2q5FirstOrderMacroStep_mem_eulerAdmissibleSet hγ hαlo hαhi hβ
    hC hL hR hD hU hwCx hwCy hwLx hwRx hwDy hwUy
  rcases hinterm with ⟨hxR_i, hxL_i, hyU_i, hyD_i, _⟩
  have hxR : d2q5StarStateX (CompressibleEuler.eulerFlux γ 0)
      (α := α) (2 * β * lam / (1 - α)) u i j ∈ CompressibleEuler.eulerAdmissibleSet 2 := by
    rw [d2q5StarStateX_eq_d2q5IntermState]; exact hxR_i
  have hxL : d2q5StarStateX (CompressibleEuler.eulerFlux γ 0)
      (α := α) (2 * β * lam / (1 - α)) u (i - 1) j ∈ CompressibleEuler.eulerAdmissibleSet 2 := by
    rw [d2q5StarStateX_eq_d2q5IntermState, sub_add_cancel]; exact hxL_i
  have hyU : d2q5StarStateY (CompressibleEuler.eulerFlux γ 1)
      (α := α) (2 * β * lam / (1 - α)) u i j ∈ CompressibleEuler.eulerAdmissibleSet 2 := by
    rw [d2q5StarStateY_eq_d2q5IntermState]; exact hyU_i
  have hyD : d2q5StarStateY (CompressibleEuler.eulerFlux γ 1)
      (α := α) (2 * β * lam / (1 - α)) u i (j - 1) ∈ CompressibleEuler.eulerAdmissibleSet 2 := by
    rw [d2q5StarStateY_eq_d2q5IntermState, sub_add_cancel]; exact hyD_i
  have hlmp := d2q5LmpLower_pos (CompressibleEuler.eulerFlux γ 0) (CompressibleEuler.eulerFlux γ 1)
    α (2 * β * lam / (1 - α)) hC.1 hxL.1 hxR.1 hyD.1 hyU.1
  exact ⟨hxR, hxL, hyU, hyD, hlmp,
    d2q5RlmpLower_pos (CompressibleEuler.eulerFlux γ 0) (CompressibleEuler.eulerFlux γ 1)
      α (2 * β * lam / (1 - α)) hlmp⟩

/-- **One-step combined PP invariant-domain theorem**: with combined PP limiters
$\theta^n = \min(1, \theta_{\mathrm{PP}}^{\rho,n}, \theta^{p,n})$, the updated state belongs to
$\mathcal{G}_2$ (with $0 < \rho^{n+1}$ and $0 < p^{n+1}$). -/
theorem d2q5BlendedMacroStep_combined_pp {γ α β lam eps : ℝ}
    (hγ : 1 < γ) (hαlo : 1 / 2 ≤ α) (hαhi : α < 1) (hβ : 1 ≤ β) (heps : 0 < eps)
    {uDist : Fin 5 → ℤ × ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ} {i j : ℤ}
    (hC : d2q5MacroOfDist uDist (i, j) ∈ CompressibleEuler.eulerAdmissibleSet 2)
    (hL : d2q5MacroOfDist uDist (i - 1, j) ∈ CompressibleEuler.eulerAdmissibleSet 2)
    (hR : d2q5MacroOfDist uDist (i + 1, j) ∈ CompressibleEuler.eulerAdmissibleSet 2)
    (hD : d2q5MacroOfDist uDist (i, j - 1) ∈ CompressibleEuler.eulerAdmissibleSet 2)
    (hU : d2q5MacroOfDist uDist (i, j + 1) ∈ CompressibleEuler.eulerAdmissibleSet 2)
    (hwCx : |CompressibleEuler.velocityOfCons (d2q5MacroOfDist uDist (i, j)) 0| +
      Real.sqrt (CompressibleEuler.polytropicSoundSpeedSq γ (d2q5MacroOfDist uDist (i, j)).1
        (CompressibleEuler.eulerPressureOfCons γ (d2q5MacroOfDist uDist (i, j)))) ≤ lam)
    (hwCy : |CompressibleEuler.velocityOfCons (d2q5MacroOfDist uDist (i, j)) 1| +
      Real.sqrt (CompressibleEuler.polytropicSoundSpeedSq γ (d2q5MacroOfDist uDist (i, j)).1
        (CompressibleEuler.eulerPressureOfCons γ (d2q5MacroOfDist uDist (i, j)))) ≤ lam)
    (hwLx : |CompressibleEuler.velocityOfCons (d2q5MacroOfDist uDist (i - 1, j)) 0| +
      Real.sqrt (CompressibleEuler.polytropicSoundSpeedSq γ
        (d2q5MacroOfDist uDist (i - 1, j)).1
        (CompressibleEuler.eulerPressureOfCons γ (d2q5MacroOfDist uDist (i - 1, j)))) ≤ lam)
    (hwRx : |CompressibleEuler.velocityOfCons (d2q5MacroOfDist uDist (i + 1, j)) 0| +
      Real.sqrt (CompressibleEuler.polytropicSoundSpeedSq γ
        (d2q5MacroOfDist uDist (i + 1, j)).1
        (CompressibleEuler.eulerPressureOfCons γ (d2q5MacroOfDist uDist (i + 1, j)))) ≤ lam)
    (hwDy : |CompressibleEuler.velocityOfCons (d2q5MacroOfDist uDist (i, j - 1)) 1| +
      Real.sqrt (CompressibleEuler.polytropicSoundSpeedSq γ
        (d2q5MacroOfDist uDist (i, j - 1)).1
        (CompressibleEuler.eulerPressureOfCons γ (d2q5MacroOfDist uDist (i, j - 1)))) ≤ lam)
    (hwUy : |CompressibleEuler.velocityOfCons (d2q5MacroOfDist uDist (i, j + 1)) 1| +
      Real.sqrt (CompressibleEuler.polytropicSoundSpeedSq γ
        (d2q5MacroOfDist uDist (i, j + 1)).1
        (CompressibleEuler.eulerPressureOfCons γ (d2q5MacroOfDist uDist (i, j + 1)))) ≤ lam) :
    let a := 2 * β * lam / (1 - α)
    let F0 := CompressibleEuler.eulerFlux γ 0
    let F1 := CompressibleEuler.eulerFlux γ 1
    let θx := fun p : ℤ × ℤ ↦ d2q5CombinedPpLimiterX F0 α a eps uDist p.1 p.2
    let θy := fun p : ℤ × ℤ ↦ d2q5CombinedPpLimiterY F1 α a eps uDist p.1 p.2
    let uNew := d2q5BlendedMacroStep F0 F1 α a θx θy uDist i j
    uNew ∈ CompressibleEuler.eulerAdmissibleSet 2 ∧
      0 < uNew.1 ∧ 0 < CompressibleEuler.eulerPressureOfCons γ uNew := by
  intro a F0 F1 θx θy uNew
  have hadm := d2q5BlendedMacroStep_mem_eulerAdmissibleSet_of_pressureLimiter
    hγ hαlo hαhi hβ heps (θx := θx) (θy := θy)
    hC hL hR hD hU hwCx hwCy hwLx hwRx hwDy hwUy
    ⟨d2q5CombinedPpLimiterX_nonneg F0 α a eps uDist i j,
      d2q5CombinedPpLimiterX_le_pressure F0 α a eps uDist i j⟩
    ⟨d2q5CombinedPpLimiterX_nonneg F0 α a eps uDist (i - 1) j,
      d2q5CombinedPpLimiterX_le_pressure F0 α a eps uDist (i - 1) j⟩
    ⟨d2q5CombinedPpLimiterY_nonneg F1 α a eps uDist i j,
      d2q5CombinedPpLimiterY_le_pressure F1 α a eps uDist i j⟩
    ⟨d2q5CombinedPpLimiterY_nonneg F1 α a eps uDist i (j - 1),
      d2q5CombinedPpLimiterY_le_pressure F1 α a eps uDist i (j - 1)⟩
  exact ⟨hadm, hadm.1, CompressibleEuler.eulerPressureOfCons_pos hγ hadm⟩

/-- **One-step combined LMP invariant-domain theorem**: with combined LMP limiters
$\theta^n = \min(1, \theta_{\mathrm{LMP}}^{\rho,n}, \theta^{p,n})$, the updated state belongs to
$\mathcal{G}_2$ (with $0 < \rho^{n+1}$, $0 < p^{n+1}$) and satisfies
$\mu_{i,j}^n \le \rho_{i,j}^{n+1} \le \nu_{i,j}^n$. -/
theorem d2q5BlendedMacroStep_combined_lmp {γ α β lam eps : ℝ}
    (hγ : 1 < γ) (hαlo : 1 / 2 ≤ α) (hαhi : α < 1) (hβ : 1 ≤ β) (heps : 0 < eps)
    {uDist : Fin 5 → ℤ × ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ} {i j : ℤ}
    (hC : d2q5MacroOfDist uDist (i, j) ∈ CompressibleEuler.eulerAdmissibleSet 2)
    (hL : d2q5MacroOfDist uDist (i - 1, j) ∈ CompressibleEuler.eulerAdmissibleSet 2)
    (hR : d2q5MacroOfDist uDist (i + 1, j) ∈ CompressibleEuler.eulerAdmissibleSet 2)
    (hD : d2q5MacroOfDist uDist (i, j - 1) ∈ CompressibleEuler.eulerAdmissibleSet 2)
    (hU : d2q5MacroOfDist uDist (i, j + 1) ∈ CompressibleEuler.eulerAdmissibleSet 2)
    (hwCx : |CompressibleEuler.velocityOfCons (d2q5MacroOfDist uDist (i, j)) 0| +
      Real.sqrt (CompressibleEuler.polytropicSoundSpeedSq γ (d2q5MacroOfDist uDist (i, j)).1
        (CompressibleEuler.eulerPressureOfCons γ (d2q5MacroOfDist uDist (i, j)))) ≤ lam)
    (hwCy : |CompressibleEuler.velocityOfCons (d2q5MacroOfDist uDist (i, j)) 1| +
      Real.sqrt (CompressibleEuler.polytropicSoundSpeedSq γ (d2q5MacroOfDist uDist (i, j)).1
        (CompressibleEuler.eulerPressureOfCons γ (d2q5MacroOfDist uDist (i, j)))) ≤ lam)
    (hwLx : |CompressibleEuler.velocityOfCons (d2q5MacroOfDist uDist (i - 1, j)) 0| +
      Real.sqrt (CompressibleEuler.polytropicSoundSpeedSq γ
        (d2q5MacroOfDist uDist (i - 1, j)).1
        (CompressibleEuler.eulerPressureOfCons γ (d2q5MacroOfDist uDist (i - 1, j)))) ≤ lam)
    (hwRx : |CompressibleEuler.velocityOfCons (d2q5MacroOfDist uDist (i + 1, j)) 0| +
      Real.sqrt (CompressibleEuler.polytropicSoundSpeedSq γ
        (d2q5MacroOfDist uDist (i + 1, j)).1
        (CompressibleEuler.eulerPressureOfCons γ (d2q5MacroOfDist uDist (i + 1, j)))) ≤ lam)
    (hwDy : |CompressibleEuler.velocityOfCons (d2q5MacroOfDist uDist (i, j - 1)) 1| +
      Real.sqrt (CompressibleEuler.polytropicSoundSpeedSq γ
        (d2q5MacroOfDist uDist (i, j - 1)).1
        (CompressibleEuler.eulerPressureOfCons γ (d2q5MacroOfDist uDist (i, j - 1)))) ≤ lam)
    (hwUy : |CompressibleEuler.velocityOfCons (d2q5MacroOfDist uDist (i, j + 1)) 1| +
      Real.sqrt (CompressibleEuler.polytropicSoundSpeedSq γ
        (d2q5MacroOfDist uDist (i, j + 1)).1
        (CompressibleEuler.eulerPressureOfCons γ (d2q5MacroOfDist uDist (i, j + 1)))) ≤ lam) :
    let a := 2 * β * lam / (1 - α)
    let F0 := CompressibleEuler.eulerFlux γ 0
    let F1 := CompressibleEuler.eulerFlux γ 1
    let θx := fun p : ℤ × ℤ ↦ d2q5CombinedLmpLimiterX F0 F1 α a eps uDist p.1 p.2
    let θy := fun p : ℤ × ℤ ↦ d2q5CombinedLmpLimiterY F0 F1 α a eps uDist p.1 p.2
    let uNew := d2q5BlendedMacroStep F0 F1 α a θx θy uDist i j
    uNew ∈ CompressibleEuler.eulerAdmissibleSet 2 ∧
      0 < uNew.1 ∧ 0 < CompressibleEuler.eulerPressureOfCons γ uNew ∧
      d2q5LmpLower F0 F1 α a (d2q5MacroOfDist uDist) i j ≤ uNew.1 ∧
      uNew.1 ≤ d2q5LmpUpper F0 F1 α a (d2q5MacroOfDist uDist) i j := by
  intro a F0 F1 θx θy uNew
  have hc_pos : 0 < Real.sqrt (CompressibleEuler.polytropicSoundSpeedSq γ
      (d2q5MacroOfDist uDist (i, j)).1
      (CompressibleEuler.eulerPressureOfCons γ (d2q5MacroOfDist uDist (i, j)))) := by
    rw [Real.sqrt_pos, CompressibleEuler.polytropicSoundSpeedSq_def]
    exact div_pos (mul_pos (by linarith) (CompressibleEuler.eulerPressureOfCons_pos hγ hC)) hC.1
  have hlam_pos : 0 < lam := by
    linarith [abs_nonneg (CompressibleEuler.velocityOfCons (d2q5MacroOfDist uDist (i, j)) 0)]
  have h1α : 0 < 1 - α := sub_pos.mpr hαhi
  have hβ_pos : 0 < β := by linarith
  have ha_pos : 0 < a := by dsimp only [a]; positivity
  have hκ_pos : 0 < d2q5Kappa α a := d2q5Kappa_pos ha_pos hαhi
  have hadm := d2q5BlendedMacroStep_mem_eulerAdmissibleSet_of_pressureLimiter
    hγ hαlo hαhi hβ heps (θx := θx) (θy := θy)
    hC hL hR hD hU hwCx hwCy hwLx hwRx hwDy hwUy
    ⟨d2q5CombinedLmpLimiterX_nonneg F0 F1 hκ_pos.le eps uDist i j,
      d2q5CombinedLmpLimiterX_le_pressure F0 F1 α a eps uDist i j⟩
    ⟨d2q5CombinedLmpLimiterX_nonneg F0 F1 hκ_pos.le eps uDist (i - 1) j,
      d2q5CombinedLmpLimiterX_le_pressure F0 F1 α a eps uDist (i - 1) j⟩
    ⟨d2q5CombinedLmpLimiterY_nonneg F0 F1 hκ_pos.le eps uDist i j,
      d2q5CombinedLmpLimiterY_le_pressure F0 F1 α a eps uDist i j⟩
    ⟨d2q5CombinedLmpLimiterY_nonneg F0 F1 hκ_pos.le eps uDist i (j - 1),
      d2q5CombinedLmpLimiterY_le_pressure F0 F1 α a eps uDist i (j - 1)⟩
  have hlmp := d2q5BlendedMacroStep_lmp_density_of_le F0 F1 hαlo hαhi ha_pos θx θy uDist i j
    (d2q5CombinedLmpLimiterX_nonneg F0 F1 hκ_pos.le eps uDist (i - 1) j)
    (d2q5CombinedLmpLimiterX_le_density F0 F1 α a eps uDist (i - 1) j)
    (d2q5CombinedLmpLimiterX_nonneg F0 F1 hκ_pos.le eps uDist i j)
    (d2q5CombinedLmpLimiterX_le_density F0 F1 α a eps uDist i j)
    (d2q5CombinedLmpLimiterY_nonneg F0 F1 hκ_pos.le eps uDist i (j - 1))
    (d2q5CombinedLmpLimiterY_le_density F0 F1 α a eps uDist i (j - 1))
    (d2q5CombinedLmpLimiterY_nonneg F0 F1 hκ_pos.le eps uDist i j)
    (d2q5CombinedLmpLimiterY_le_density F0 F1 α a eps uDist i j)
  exact ⟨hadm, hadm.1, CompressibleEuler.eulerPressureOfCons_pos hγ hadm, hlmp⟩

/-- **One-step combined RLMP invariant-domain theorem**: with combined RLMP limiters
$\theta^n = \min(1, \theta_{\mathrm{RLMP}}^{\rho,n}, \theta^{p,n})$ and nonnegative LMP lower bounds
on the four neighbor cells `(i ± 1, j)`, `(i, j ± 1)`, the updated state belongs to $\mathcal{G}_2$
and satisfies $0.999\,\mu_{i,j}^n \le \rho_{i,j}^{n+1} \le 1.001\,\nu_{i,j}^n$. -/
theorem d2q5BlendedMacroStep_combined_rlmp {γ α β lam eps : ℝ}
    (hγ : 1 < γ) (hαlo : 1 / 2 ≤ α) (hαhi : α < 1) (hβ : 1 ≤ β) (heps : 0 < eps)
    {uDist : Fin 5 → ℤ × ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ} {i j : ℤ}
    (hC : d2q5MacroOfDist uDist (i, j) ∈ CompressibleEuler.eulerAdmissibleSet 2)
    (hL : d2q5MacroOfDist uDist (i - 1, j) ∈ CompressibleEuler.eulerAdmissibleSet 2)
    (hR : d2q5MacroOfDist uDist (i + 1, j) ∈ CompressibleEuler.eulerAdmissibleSet 2)
    (hD : d2q5MacroOfDist uDist (i, j - 1) ∈ CompressibleEuler.eulerAdmissibleSet 2)
    (hU : d2q5MacroOfDist uDist (i, j + 1) ∈ CompressibleEuler.eulerAdmissibleSet 2)
    (hwCx : |CompressibleEuler.velocityOfCons (d2q5MacroOfDist uDist (i, j)) 0| +
      Real.sqrt (CompressibleEuler.polytropicSoundSpeedSq γ (d2q5MacroOfDist uDist (i, j)).1
        (CompressibleEuler.eulerPressureOfCons γ (d2q5MacroOfDist uDist (i, j)))) ≤ lam)
    (hwCy : |CompressibleEuler.velocityOfCons (d2q5MacroOfDist uDist (i, j)) 1| +
      Real.sqrt (CompressibleEuler.polytropicSoundSpeedSq γ (d2q5MacroOfDist uDist (i, j)).1
        (CompressibleEuler.eulerPressureOfCons γ (d2q5MacroOfDist uDist (i, j)))) ≤ lam)
    (hwLx : |CompressibleEuler.velocityOfCons (d2q5MacroOfDist uDist (i - 1, j)) 0| +
      Real.sqrt (CompressibleEuler.polytropicSoundSpeedSq γ
        (d2q5MacroOfDist uDist (i - 1, j)).1
        (CompressibleEuler.eulerPressureOfCons γ (d2q5MacroOfDist uDist (i - 1, j)))) ≤ lam)
    (hwRx : |CompressibleEuler.velocityOfCons (d2q5MacroOfDist uDist (i + 1, j)) 0| +
      Real.sqrt (CompressibleEuler.polytropicSoundSpeedSq γ
        (d2q5MacroOfDist uDist (i + 1, j)).1
        (CompressibleEuler.eulerPressureOfCons γ (d2q5MacroOfDist uDist (i + 1, j)))) ≤ lam)
    (hwDy : |CompressibleEuler.velocityOfCons (d2q5MacroOfDist uDist (i, j - 1)) 1| +
      Real.sqrt (CompressibleEuler.polytropicSoundSpeedSq γ
        (d2q5MacroOfDist uDist (i, j - 1)).1
        (CompressibleEuler.eulerPressureOfCons γ (d2q5MacroOfDist uDist (i, j - 1)))) ≤ lam)
    (hwUy : |CompressibleEuler.velocityOfCons (d2q5MacroOfDist uDist (i, j + 1)) 1| +
      Real.sqrt (CompressibleEuler.polytropicSoundSpeedSq γ
        (d2q5MacroOfDist uDist (i, j + 1)).1
        (CompressibleEuler.eulerPressureOfCons γ (d2q5MacroOfDist uDist (i, j + 1)))) ≤ lam)
    (hlmpL : 0 ≤ d2q5LmpLower (CompressibleEuler.eulerFlux γ 0) (CompressibleEuler.eulerFlux γ 1)
      α (2 * β * lam / (1 - α)) (d2q5MacroOfDist uDist) (i - 1) j)
    (hlmpR : 0 ≤ d2q5LmpLower (CompressibleEuler.eulerFlux γ 0) (CompressibleEuler.eulerFlux γ 1)
      α (2 * β * lam / (1 - α)) (d2q5MacroOfDist uDist) (i + 1) j)
    (hlmpD : 0 ≤ d2q5LmpLower (CompressibleEuler.eulerFlux γ 0) (CompressibleEuler.eulerFlux γ 1)
      α (2 * β * lam / (1 - α)) (d2q5MacroOfDist uDist) i (j - 1))
    (hlmpU : 0 ≤ d2q5LmpLower (CompressibleEuler.eulerFlux γ 0) (CompressibleEuler.eulerFlux γ 1)
      α (2 * β * lam / (1 - α)) (d2q5MacroOfDist uDist) i (j + 1)) :
    let a := 2 * β * lam / (1 - α)
    let F0 := CompressibleEuler.eulerFlux γ 0
    let F1 := CompressibleEuler.eulerFlux γ 1
    let θx := fun p : ℤ × ℤ ↦ d2q5CombinedRlmpLimiterX F0 F1 α a eps uDist p.1 p.2
    let θy := fun p : ℤ × ℤ ↦ d2q5CombinedRlmpLimiterY F0 F1 α a eps uDist p.1 p.2
    let uNew := d2q5BlendedMacroStep F0 F1 α a θx θy uDist i j
    uNew ∈ CompressibleEuler.eulerAdmissibleSet 2 ∧
      0 < uNew.1 ∧ 0 < CompressibleEuler.eulerPressureOfCons γ uNew ∧
      d2q5RlmpLower F0 F1 α a (d2q5MacroOfDist uDist) i j ≤ uNew.1 ∧
      uNew.1 ≤ d2q5RlmpUpper F0 F1 α a (d2q5MacroOfDist uDist) i j := by
  intro a F0 F1 θx θy uNew
  have hstar := d2q5StarStates_mem_eulerAdmissibleSet hγ hαlo hαhi hβ
    hC hL hR hD hU hwCx hwCy hwLx hwRx hwDy hwUy
  have hc_pos : 0 < Real.sqrt (CompressibleEuler.polytropicSoundSpeedSq γ
      (d2q5MacroOfDist uDist (i, j)).1
      (CompressibleEuler.eulerPressureOfCons γ (d2q5MacroOfDist uDist (i, j)))) := by
    rw [Real.sqrt_pos, CompressibleEuler.polytropicSoundSpeedSq_def]
    exact div_pos (mul_pos (by linarith) (CompressibleEuler.eulerPressureOfCons_pos hγ hC)) hC.1
  have hlam_pos : 0 < lam := by
    linarith [abs_nonneg (CompressibleEuler.velocityOfCons (d2q5MacroOfDist uDist (i, j)) 0)]
  have h1α : 0 < 1 - α := sub_pos.mpr hαhi
  have hβ_pos : 0 < β := by linarith
  have ha_pos : 0 < a := by dsimp only [a]; positivity
  have hκ_pos : 0 < d2q5Kappa α a := d2q5Kappa_pos ha_pos hαhi
  have hlmpC := hstar.2.2.2.2.1.le
  have hlmpC' : 0 ≤ d2q5LmpLower F0 F1 α a (d2q5MacroOfDist uDist) (i - 1 + 1) j := by
    simpa only [sub_add_cancel] using hlmpC
  have hlmpCy' : 0 ≤ d2q5LmpLower F0 F1 α a (d2q5MacroOfDist uDist) i (j - 1 + 1) := by
    simpa only [sub_add_cancel] using hlmpC
  have hθxR0 := d2q5CombinedRlmpLimiterX_nonneg F0 F1 hκ_pos.le eps uDist i j hlmpC hlmpR
  have hθxL0 := d2q5CombinedRlmpLimiterX_nonneg F0 F1 hκ_pos.le eps uDist (i - 1) j hlmpL hlmpC'
  have hθyU0 := d2q5CombinedRlmpLimiterY_nonneg F0 F1 hκ_pos.le eps uDist i j hlmpC hlmpU
  have hθyD0 := d2q5CombinedRlmpLimiterY_nonneg F0 F1 hκ_pos.le eps uDist i (j - 1) hlmpD hlmpCy'
  have hadm := d2q5BlendedMacroStep_mem_eulerAdmissibleSet_of_pressureLimiter
    hγ hαlo hαhi hβ heps (θx := θx) (θy := θy)
    hC hL hR hD hU hwCx hwCy hwLx hwRx hwDy hwUy
    ⟨hθxR0, d2q5CombinedRlmpLimiterX_le_pressure F0 F1 α a eps uDist i j⟩
    ⟨hθxL0, d2q5CombinedRlmpLimiterX_le_pressure F0 F1 α a eps uDist (i - 1) j⟩
    ⟨hθyU0, d2q5CombinedRlmpLimiterY_le_pressure F0 F1 α a eps uDist i j⟩
    ⟨hθyD0, d2q5CombinedRlmpLimiterY_le_pressure F0 F1 α a eps uDist i (j - 1)⟩
  have hrlmp := d2q5BlendedMacroStep_rlmp_density_of_le F0 F1 hαlo hαhi ha_pos θx θy uDist i j
    hlmpC hlmpL hlmpR hlmpD hlmpU
    hθxL0 (d2q5CombinedRlmpLimiterX_le_density F0 F1 α a eps uDist (i - 1) j)
    hθxR0 (d2q5CombinedRlmpLimiterX_le_density F0 F1 α a eps uDist i j)
    hθyD0 (d2q5CombinedRlmpLimiterY_le_density F0 F1 α a eps uDist i (j - 1))
    hθyU0 (d2q5CombinedRlmpLimiterY_le_density F0 F1 α a eps uDist i j)
  exact ⟨hadm, hadm.1, CompressibleEuler.eulerPressureOfCons_pos hγ hadm, hrlmp⟩

/-- Recursive `ℕ`-indexed time evolution of the flux-limited blended D2Q5 kinetic distribution
with time-varying kinetic speeds `a : ℕ → ℝ` and limiter functions `θx, θy`. -/
def d2q5BlendedTraj
    (f g : (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) → (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ))
    (α : ℝ) (a : ℕ → ℝ)
    (θx θy : ℕ → (Fin 5 → ℤ × ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) → ℤ × ℤ → ℝ)
    (uDist0 : Fin 5 → ℤ × ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    ℕ → Fin 5 → ℤ × ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ
  | 0 => uDist0
  | n + 1 => fun k ⟨i, j⟩ ↦
      d2q5BlendedStep f g α (a n) (θx n (d2q5BlendedTraj f g α a θx θy uDist0 n))
        (θy n (d2q5BlendedTraj f g α a θx θy uDist0 n))
        (d2q5BlendedTraj f g α a θx θy uDist0 n) k i j

theorem d2q5BlendedTraj_zero
    (f g : (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) → (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ))
    (α : ℝ) (a : ℕ → ℝ)
    (θx θy : ℕ → (Fin 5 → ℤ × ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) → ℤ × ℤ → ℝ)
    (uDist0 : Fin 5 → ℤ × ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    d2q5BlendedTraj f g α a θx θy uDist0 0 = uDist0 := rfl

theorem d2q5BlendedTraj_succ
    (f g : (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) → (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ))
    (α : ℝ) (a : ℕ → ℝ)
    (θx θy : ℕ → (Fin 5 → ℤ × ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) → ℤ × ℤ → ℝ)
    (uDist0 : Fin 5 → ℤ × ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ)
    (n : ℕ) (k : Fin 5) (i j : ℤ) :
    d2q5BlendedTraj f g α a θx θy uDist0 (n + 1) k (i, j) =
      d2q5BlendedStep f g α (a n) (θx n (d2q5BlendedTraj f g α a θx θy uDist0 n))
        (θy n (d2q5BlendedTraj f g α a θx θy uDist0 n))
        (d2q5BlendedTraj f g α a θx θy uDist0 n) k i j := rfl

@[simp] theorem d2q5MacroOfDist_d2q5BlendedTraj_succ
    (f g : (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) → (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ))
    (α : ℝ) (a : ℕ → ℝ)
    (θx θy : ℕ → (Fin 5 → ℤ × ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) → ℤ × ℤ → ℝ)
    (uDist0 : Fin 5 → ℤ × ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ)
    (n : ℕ) (i j : ℤ) :
    d2q5MacroOfDist (d2q5BlendedTraj f g α a θx θy uDist0 (n + 1)) (i, j) =
      d2q5BlendedMacroStep f g α (a n) (θx n (d2q5BlendedTraj f g α a θx θy uDist0 n))
        (θy n (d2q5BlendedTraj f g α a θx θy uDist0 n))
        (d2q5BlendedTraj f g α a θx θy uDist0 n) i j := by
  rw [d2q5MacroOfDist_def, d2q5BlendedMacroStep_def]
  exact Finset.sum_congr rfl fun k _ ↦ d2q5BlendedTraj_succ f g α a θx θy uDist0 n k i j

/-- **Discrete conservation along `d2q5BlendedTraj`** over any finite rectangle
`Icc iMin iMax ×ˢ Icc jMin jMax` (`iMin ≤ iMax`, `jMin ≤ jMax`) under exact streaming
`dt * a n = dx`. -/
theorem sum_Icc_d2q5BlendedTraj_succ
    (f g : (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) → (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ))
    (α : ℝ) (a : ℕ → ℝ)
    (θx θy : ℕ → (Fin 5 → ℤ × ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) → ℤ × ℤ → ℝ)
    (uDist0 : Fin 5 → ℤ × ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) (n : ℕ)
    {dt dx : ℝ} (ha : a n ≠ 0) (hdx : dx ≠ 0) (hstream : dt * a n = dx)
    {iMin iMax jMin jMax : ℤ} (hi : iMin ≤ iMax) (hj : jMin ≤ jMax) :
    let u := d2q5BlendedTraj f g α a θx θy uDist0
    ∑ i ∈ Finset.Icc iMin iMax, ∑ j ∈ Finset.Icc jMin jMax,
        d2q5MacroOfDist (u (n + 1)) (i, j) =
      (∑ i ∈ Finset.Icc iMin iMax, ∑ j ∈ Finset.Icc jMin jMax,
        d2q5MacroOfDist (u n) (i, j)) - (dt / dx) •
          ((∑ j ∈ Finset.Icc jMin jMax, (d2q5BlendedFluxX f α (a n) (θx n (u n)) (u n) iMax j -
              d2q5BlendedFluxX f α (a n) (θx n (u n)) (u n) (iMin - 1) j)) +
            (∑ i ∈ Finset.Icc iMin iMax, (d2q5BlendedFluxY g α (a n) (θy n (u n)) (u n) i jMax -
              d2q5BlendedFluxY g α (a n) (θy n (u n)) (u n) i (jMin - 1)))) := by
  intro u
  simp_rw [u, d2q5MacroOfDist_d2q5BlendedTraj_succ]
  exact sum_Icc_d2q5BlendedMacroStep f g α ha hdx hstream (θx n (u n)) (θy n (u n)) (u n) hi hj

/-- **Multi-step invariant-domain preservation along `d2q5BlendedTraj`** for any step-by-step
blending parameters bounded by `[0, d2q5PressureLimiter]` under the per-step Bouchut wave-speed
CFL condition. -/
theorem d2q5BlendedTraj_mem_eulerAdmissibleSet_of_le_pressure {γ α : ℝ} {β lam : ℕ → ℝ} {eps : ℝ}
    (hγ : 1 < γ) (hαlo : 1 / 2 ≤ α) (hαhi : α < 1) (hβ : ∀ n, 1 ≤ β n) (heps : 0 < eps)
    {θx θy : ℕ → (Fin 5 → ℤ × ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) → ℤ × ℤ → ℝ}
    {uDist0 : Fin 5 → ℤ × ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ}
    (hinit : ∀ p : ℤ × ℤ, d2q5MacroOfDist uDist0 p ∈ CompressibleEuler.eulerAdmissibleSet 2)
    (hlam : ∀ (n : ℕ) (p : ℤ × ℤ) (d : Fin 2),
      let u := d2q5MacroOfDist (d2q5BlendedTraj (CompressibleEuler.eulerFlux γ 0)
        (CompressibleEuler.eulerFlux γ 1) α (fun m ↦ 2 * β m * lam m / (1 - α)) θx θy uDist0 n)
      |CompressibleEuler.velocityOfCons (u p) d| +
        Real.sqrt (CompressibleEuler.polytropicSoundSpeedSq γ (u p).1
          (CompressibleEuler.eulerPressureOfCons γ (u p))) ≤ lam n)
    (hθx : ∀ (n : ℕ) (uDist : Fin 5 → ℤ × ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) (i j : ℤ),
      0 ≤ θx n uDist (i, j) ∧
        θx n uDist (i, j) ≤ d2q5PressureLimiterX (CompressibleEuler.eulerFlux γ 0)
          α (2 * β n * lam n / (1 - α)) eps uDist i j)
    (hθy : ∀ (n : ℕ) (uDist : Fin 5 → ℤ × ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) (i j : ℤ),
      0 ≤ θy n uDist (i, j) ∧
        θy n uDist (i, j) ≤ d2q5PressureLimiterY (CompressibleEuler.eulerFlux γ 1)
          α (2 * β n * lam n / (1 - α)) eps uDist i j) :
    ∀ (n : ℕ) (p : ℤ × ℤ),
      let u := d2q5BlendedTraj (CompressibleEuler.eulerFlux γ 0) (CompressibleEuler.eulerFlux γ 1)
        α (fun m ↦ 2 * β m * lam m / (1 - α)) θx θy uDist0
      d2q5MacroOfDist (u n) p ∈ CompressibleEuler.eulerAdmissibleSet 2 ∧
        0 < (d2q5MacroOfDist (u n) p).1 ∧
        0 < CompressibleEuler.eulerPressureOfCons γ (d2q5MacroOfDist (u n) p) := by
  let a : ℕ → ℝ := fun m ↦ 2 * β m * lam m / (1 - α)
  let traj := d2q5BlendedTraj (CompressibleEuler.eulerFlux γ 0) (CompressibleEuler.eulerFlux γ 1)
    α a θx θy uDist0
  have hstep : ∀ n : ℕ, ∀ p : ℤ × ℤ,
      d2q5MacroOfDist (traj n) p ∈ CompressibleEuler.eulerAdmissibleSet 2 := by
    intro n
    induction n with
    | zero => exact hinit
    | succ n ih =>
      rintro ⟨i, j⟩
      rw [d2q5MacroOfDist_d2q5BlendedTraj_succ]
      exact d2q5BlendedMacroStep_mem_eulerAdmissibleSet_of_pressureLimiter
        hγ hαlo hαhi (hβ n) heps
        (ih (i, j)) (ih (i - 1, j)) (ih (i + 1, j)) (ih (i, j - 1)) (ih (i, j + 1))
        (hlam n (i, j) 0) (hlam n (i, j) 1) (hlam n (i - 1, j) 0) (hlam n (i + 1, j) 0)
        (hlam n (i, j - 1) 1) (hlam n (i, j + 1) 1)
        (hθx n (traj n) i j) (hθx n (traj n) (i - 1) j)
        (hθy n (traj n) i j) (hθy n (traj n) i (j - 1))
  intro n p
  have hadm := hstep n p
  exact ⟨hadm, hadm.1, CompressibleEuler.eulerPressureOfCons_pos hγ hadm⟩

/-- **Multi-step combined PP invariant-domain theorem**: along `d2q5BlendedTraj` using
`d2q5CombinedPpLimiterX`/`Y`, all macroscopic states belong to $\mathcal{G}_2$ with positive
density and pressure for all $n \in \mathbb{N}$. -/
theorem d2q5BlendedTraj_combined_pp {γ α : ℝ} {β lam : ℕ → ℝ} {eps : ℝ}
    (hγ : 1 < γ) (hαlo : 1 / 2 ≤ α) (hαhi : α < 1) (hβ : ∀ n, 1 ≤ β n) (heps : 0 < eps)
    {uDist0 : Fin 5 → ℤ × ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ}
    (hinit : ∀ p : ℤ × ℤ, d2q5MacroOfDist uDist0 p ∈ CompressibleEuler.eulerAdmissibleSet 2)
    (hlam : ∀ (n : ℕ) (p : ℤ × ℤ) (d : Fin 2),
      let a := fun m ↦ 2 * β m * lam m / (1 - α)
      let θx := fun m uDist (q : ℤ × ℤ) ↦
        d2q5CombinedPpLimiterX (CompressibleEuler.eulerFlux γ 0) α (a m) eps uDist q.1 q.2
      let θy := fun m uDist (q : ℤ × ℤ) ↦
        d2q5CombinedPpLimiterY (CompressibleEuler.eulerFlux γ 1) α (a m) eps uDist q.1 q.2
      let u := d2q5MacroOfDist (d2q5BlendedTraj (CompressibleEuler.eulerFlux γ 0)
        (CompressibleEuler.eulerFlux γ 1) α a θx θy uDist0 n)
      |CompressibleEuler.velocityOfCons (u p) d| +
        Real.sqrt (CompressibleEuler.polytropicSoundSpeedSq γ (u p).1
          (CompressibleEuler.eulerPressureOfCons γ (u p))) ≤ lam n) :
    ∀ (n : ℕ) (p : ℤ × ℤ),
      let a := fun m ↦ 2 * β m * lam m / (1 - α)
      let θx := fun m uDist (q : ℤ × ℤ) ↦
        d2q5CombinedPpLimiterX (CompressibleEuler.eulerFlux γ 0) α (a m) eps uDist q.1 q.2
      let θy := fun m uDist (q : ℤ × ℤ) ↦
        d2q5CombinedPpLimiterY (CompressibleEuler.eulerFlux γ 1) α (a m) eps uDist q.1 q.2
      let u := d2q5BlendedTraj (CompressibleEuler.eulerFlux γ 0) (CompressibleEuler.eulerFlux γ 1)
        α a θx θy uDist0
      d2q5MacroOfDist (u n) p ∈ CompressibleEuler.eulerAdmissibleSet 2 ∧
        0 < (d2q5MacroOfDist (u n) p).1 ∧
        0 < CompressibleEuler.eulerPressureOfCons γ (d2q5MacroOfDist (u n) p) :=
  d2q5BlendedTraj_mem_eulerAdmissibleSet_of_le_pressure hγ hαlo hαhi hβ heps hinit hlam
    (fun _ _ _ _ ↦ ⟨d2q5CombinedPpLimiterX_nonneg _ _ _ _ _ _ _,
      d2q5CombinedPpLimiterX_le_pressure _ _ _ _ _ _ _⟩)
    (fun _ _ _ _ ↦ ⟨d2q5CombinedPpLimiterY_nonneg _ _ _ _ _ _ _,
      d2q5CombinedPpLimiterY_le_pressure _ _ _ _ _ _ _⟩)

/-- **Multi-step combined LMP invariant-domain and local maximum principle theorem**: along
`d2q5BlendedTraj` using `d2q5CombinedLmpLimiterX`/`Y`, all macroscopic states belong to
$\mathcal{G}_2$ and each time step satisfies $\mu_{i,j}^n \le \rho_{i,j}^{n+1} \le \nu_{i,j}^n$. -/
theorem d2q5BlendedTraj_combined_lmp {γ α : ℝ} {β lam : ℕ → ℝ} {eps : ℝ}
    (hγ : 1 < γ) (hαlo : 1 / 2 ≤ α) (hαhi : α < 1) (hβ : ∀ n, 1 ≤ β n) (heps : 0 < eps)
    {uDist0 : Fin 5 → ℤ × ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ}
    (hinit : ∀ p : ℤ × ℤ, d2q5MacroOfDist uDist0 p ∈ CompressibleEuler.eulerAdmissibleSet 2)
    (hlam : ∀ (n : ℕ) (p : ℤ × ℤ) (d : Fin 2),
      let a := fun m ↦ 2 * β m * lam m / (1 - α)
      let θx := fun m uDist (q : ℤ × ℤ) ↦ d2q5CombinedLmpLimiterX
        (CompressibleEuler.eulerFlux γ 0) (CompressibleEuler.eulerFlux γ 1) α (a m) eps uDist
        q.1 q.2
      let θy := fun m uDist (q : ℤ × ℤ) ↦ d2q5CombinedLmpLimiterY
        (CompressibleEuler.eulerFlux γ 0) (CompressibleEuler.eulerFlux γ 1) α (a m) eps uDist
        q.1 q.2
      let u := d2q5MacroOfDist (d2q5BlendedTraj (CompressibleEuler.eulerFlux γ 0)
        (CompressibleEuler.eulerFlux γ 1) α a θx θy uDist0 n)
      |CompressibleEuler.velocityOfCons (u p) d| +
        Real.sqrt (CompressibleEuler.polytropicSoundSpeedSq γ (u p).1
          (CompressibleEuler.eulerPressureOfCons γ (u p))) ≤ lam n) :
    ∀ (n : ℕ) (p : ℤ × ℤ),
      let a := fun m ↦ 2 * β m * lam m / (1 - α)
      let F0 := CompressibleEuler.eulerFlux γ 0
      let F1 := CompressibleEuler.eulerFlux γ 1
      let θx := fun m uDist (q : ℤ × ℤ) ↦ d2q5CombinedLmpLimiterX F0 F1 α (a m) eps uDist q.1 q.2
      let θy := fun m uDist (q : ℤ × ℤ) ↦ d2q5CombinedLmpLimiterY F0 F1 α (a m) eps uDist q.1 q.2
      let u := d2q5BlendedTraj F0 F1 α a θx θy uDist0
      d2q5MacroOfDist (u n) p ∈ CompressibleEuler.eulerAdmissibleSet 2 ∧
        0 < (d2q5MacroOfDist (u n) p).1 ∧
        0 < CompressibleEuler.eulerPressureOfCons γ (d2q5MacroOfDist (u n) p) ∧
        d2q5LmpLower F0 F1 α (a n) (d2q5MacroOfDist (u n)) p.1 p.2 ≤
          (d2q5MacroOfDist (u (n + 1)) p).1 ∧
        (d2q5MacroOfDist (u (n + 1)) p).1 ≤
          d2q5LmpUpper F0 F1 α (a n) (d2q5MacroOfDist (u n)) p.1 p.2 := by
  intro n p a F0 F1 θx θy u
  have hadm : ∀ m : ℕ, ∀ q : ℤ × ℤ,
      d2q5MacroOfDist (u m) q ∈ CompressibleEuler.eulerAdmissibleSet 2 := by
    intro m
    induction m with
    | zero => exact hinit
    | succ m ih =>
      rintro ⟨i, j⟩
      rw [d2q5MacroOfDist_d2q5BlendedTraj_succ]
      exact (d2q5BlendedMacroStep_combined_lmp hγ hαlo hαhi (hβ m) heps
        (ih (i, j)) (ih (i - 1, j)) (ih (i + 1, j)) (ih (i, j - 1)) (ih (i, j + 1))
        (hlam m (i, j) 0) (hlam m (i, j) 1) (hlam m (i - 1, j) 0) (hlam m (i + 1, j) 0)
        (hlam m (i, j - 1) 1) (hlam m (i, j + 1) 1)).1
  have hn := hadm n p
  have hstep : d2q5MacroOfDist (u (n + 1)) p =
      d2q5BlendedMacroStep F0 F1 α (a n) (θx n (u n)) (θy n (u n)) (u n) p.1 p.2 := by
    simpa only using d2q5MacroOfDist_d2q5BlendedTraj_succ F0 F1 α a θx θy uDist0 n p.1 p.2
  have hlmp := d2q5BlendedMacroStep_combined_lmp hγ hαlo hαhi (hβ n) heps
    (hadm n (p.1, p.2)) (hadm n (p.1 - 1, p.2)) (hadm n (p.1 + 1, p.2))
    (hadm n (p.1, p.2 - 1)) (hadm n (p.1, p.2 + 1))
    (hlam n (p.1, p.2) 0) (hlam n (p.1, p.2) 1) (hlam n (p.1 - 1, p.2) 0)
    (hlam n (p.1 + 1, p.2) 0) (hlam n (p.1, p.2 - 1) 1) (hlam n (p.1, p.2 + 1) 1)
  rw [hstep]
  exact ⟨hn, hn.1, CompressibleEuler.eulerPressureOfCons_pos hγ hn, hlmp.2.2.2⟩

/-- **Multi-step combined RLMP invariant-domain and relaxed local maximum principle theorem**:
along `d2q5BlendedTraj` using `d2q5CombinedRlmpLimiterX`/`Y`, all macroscopic states belong to
$\mathcal{G}_2$ and each time step satisfies
$0.999\,\mu_{i,j}^n \le \rho_{i,j}^{n+1} \le 1.001\,\nu_{i,j}^n$. -/
theorem d2q5BlendedTraj_combined_rlmp {γ α : ℝ} {β lam : ℕ → ℝ} {eps : ℝ}
    (hγ : 1 < γ) (hαlo : 1 / 2 ≤ α) (hαhi : α < 1) (hβ : ∀ n, 1 ≤ β n) (heps : 0 < eps)
    {uDist0 : Fin 5 → ℤ × ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ}
    (hinit : ∀ p : ℤ × ℤ, d2q5MacroOfDist uDist0 p ∈ CompressibleEuler.eulerAdmissibleSet 2)
    (hlam : ∀ (n : ℕ) (p : ℤ × ℤ) (d : Fin 2),
      let a := fun m ↦ 2 * β m * lam m / (1 - α)
      let θx := fun m uDist (q : ℤ × ℤ) ↦ d2q5CombinedRlmpLimiterX
        (CompressibleEuler.eulerFlux γ 0) (CompressibleEuler.eulerFlux γ 1) α (a m) eps uDist
        q.1 q.2
      let θy := fun m uDist (q : ℤ × ℤ) ↦ d2q5CombinedRlmpLimiterY
        (CompressibleEuler.eulerFlux γ 0) (CompressibleEuler.eulerFlux γ 1) α (a m) eps uDist
        q.1 q.2
      let u := d2q5MacroOfDist (d2q5BlendedTraj (CompressibleEuler.eulerFlux γ 0)
        (CompressibleEuler.eulerFlux γ 1) α a θx θy uDist0 n)
      |CompressibleEuler.velocityOfCons (u p) d| +
        Real.sqrt (CompressibleEuler.polytropicSoundSpeedSq γ (u p).1
          (CompressibleEuler.eulerPressureOfCons γ (u p))) ≤ lam n) :
    ∀ (n : ℕ) (p : ℤ × ℤ),
      let a := fun m ↦ 2 * β m * lam m / (1 - α)
      let F0 := CompressibleEuler.eulerFlux γ 0
      let F1 := CompressibleEuler.eulerFlux γ 1
      let θx := fun m uDist (q : ℤ × ℤ) ↦ d2q5CombinedRlmpLimiterX F0 F1 α (a m) eps uDist q.1 q.2
      let θy := fun m uDist (q : ℤ × ℤ) ↦ d2q5CombinedRlmpLimiterY F0 F1 α (a m) eps uDist q.1 q.2
      let u := d2q5BlendedTraj F0 F1 α a θx θy uDist0
      d2q5MacroOfDist (u n) p ∈ CompressibleEuler.eulerAdmissibleSet 2 ∧
        0 < (d2q5MacroOfDist (u n) p).1 ∧
        0 < CompressibleEuler.eulerPressureOfCons γ (d2q5MacroOfDist (u n) p) ∧
        d2q5RlmpLower F0 F1 α (a n) (d2q5MacroOfDist (u n)) p.1 p.2 ≤
          (d2q5MacroOfDist (u (n + 1)) p).1 ∧
        (d2q5MacroOfDist (u (n + 1)) p).1 ≤
          d2q5RlmpUpper F0 F1 α (a n) (d2q5MacroOfDist (u n)) p.1 p.2 := by
  intro n p a F0 F1 θx θy u
  have hadm : ∀ m : ℕ, ∀ q : ℤ × ℤ,
      d2q5MacroOfDist (u m) q ∈ CompressibleEuler.eulerAdmissibleSet 2 := by
    intro m
    induction m with
    | zero => exact hinit
    | succ m ih =>
      rintro ⟨i, j⟩
      rw [d2q5MacroOfDist_d2q5BlendedTraj_succ]
      have hlmp : ∀ r s : ℤ,
          0 ≤ d2q5LmpLower F0 F1 α (a m) (d2q5MacroOfDist (u m)) r s := fun r s ↦
        (d2q5StarStates_mem_eulerAdmissibleSet hγ hαlo hαhi (hβ m)
          (ih (r, s)) (ih (r - 1, s)) (ih (r + 1, s)) (ih (r, s - 1)) (ih (r, s + 1))
          (hlam m (r, s) 0) (hlam m (r, s) 1) (hlam m (r - 1, s) 0) (hlam m (r + 1, s) 0)
          (hlam m (r, s - 1) 1) (hlam m (r, s + 1) 1)).2.2.2.2.1.le
      exact (d2q5BlendedMacroStep_combined_rlmp hγ hαlo hαhi (hβ m) heps
        (ih (i, j)) (ih (i - 1, j)) (ih (i + 1, j)) (ih (i, j - 1)) (ih (i, j + 1))
        (hlam m (i, j) 0) (hlam m (i, j) 1) (hlam m (i - 1, j) 0) (hlam m (i + 1, j) 0)
        (hlam m (i, j - 1) 1) (hlam m (i, j + 1) 1)
        (hlmp (i - 1) j) (hlmp (i + 1) j) (hlmp i (j - 1)) (hlmp i (j + 1))).1
  have hn := hadm n p
  have hlmp : ∀ r s : ℤ,
      0 ≤ d2q5LmpLower F0 F1 α (a n) (d2q5MacroOfDist (u n)) r s := fun r s ↦
    (d2q5StarStates_mem_eulerAdmissibleSet hγ hαlo hαhi (hβ n)
      (hadm n (r, s)) (hadm n (r - 1, s)) (hadm n (r + 1, s))
      (hadm n (r, s - 1)) (hadm n (r, s + 1))
      (hlam n (r, s) 0) (hlam n (r, s) 1) (hlam n (r - 1, s) 0) (hlam n (r + 1, s) 0)
      (hlam n (r, s - 1) 1) (hlam n (r, s + 1) 1)).2.2.2.2.1.le
  have hstep : d2q5MacroOfDist (u (n + 1)) p =
      d2q5BlendedMacroStep F0 F1 α (a n) (θx n (u n)) (θy n (u n)) (u n) p.1 p.2 := by
    simpa only using d2q5MacroOfDist_d2q5BlendedTraj_succ F0 F1 α a θx θy uDist0 n p.1 p.2
  have hrlmp := d2q5BlendedMacroStep_combined_rlmp hγ hαlo hαhi (hβ n) heps
    (hadm n (p.1, p.2)) (hadm n (p.1 - 1, p.2)) (hadm n (p.1 + 1, p.2))
    (hadm n (p.1, p.2 - 1)) (hadm n (p.1, p.2 + 1))
    (hlam n (p.1, p.2) 0) (hlam n (p.1, p.2) 1) (hlam n (p.1 - 1, p.2) 0)
    (hlam n (p.1 + 1, p.2) 0) (hlam n (p.1, p.2 - 1) 1) (hlam n (p.1, p.2 + 1) 1)
    (hlmp (p.1 - 1) p.2) (hlmp (p.1 + 1) p.2) (hlmp p.1 (p.2 - 1)) (hlmp p.1 (p.2 + 1))
  rw [hstep]
  exact ⟨hn, hn.1, CompressibleEuler.eulerPressureOfCons_pos hγ hn, hrlmp.2.2.2⟩

end CombinedInvariantDomain

/-! ### 3. Active Combined-Limiter Non-Vacuity Witness -/

section CombinedWitness

private def cwBase : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ :=
  (1, WithLp.toLp 2 ![1, 0], 2)

private def cwPerturb : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ :=
  (1, WithLp.toLp 2 ![1, 0], -2)

private def cwDist (k : Fin 5) (p : ℤ × ℤ) :
    ℝ × EuclideanSpace ℝ (Fin 2) × ℝ :=
  let F0 := CompressibleEuler.eulerFlux (5 / 3) 0
  let F1 := CompressibleEuler.eulerFlux (5 / 3) 1
  if p = (0, 0) then
    if k = 0 then d2q5Maxwellian F0 F1 (1 / 2) 12 0 cwBase - cwPerturb
    else if k = 1 then d2q5Maxwellian F0 F1 (1 / 2) 12 1 cwBase + cwPerturb
    else d2q5Maxwellian F0 F1 (1 / 2) 12 k cwBase
  else d2q5Maxwellian F0 F1 (1 / 2) 12 k cwBase

private lemma cwMacro (p : ℤ × ℤ) : d2q5MacroOfDist cwDist p = cwBase := by
  let F0 := CompressibleEuler.eulerFlux (5 / 3) (0 : Fin 2)
  let F1 := CompressibleEuler.eulerFlux (5 / 3) (1 : Fin 2)
  rw [d2q5MacroOfDist_def]
  by_cases hp : p = (0, 0)
  · subst hp
    rw [Fin.sum_univ_five]
    have hsum := d2q5Maxwellian_sum F0 F1 (1 / 2) 12 cwBase
    rw [Fin.sum_univ_five] at hsum
    have h0 : cwDist 0 (0, 0) = d2q5Maxwellian F0 F1 (1 / 2) 12 0 cwBase - cwPerturb := by
      simp [cwDist, F0, F1]
    have h1 : cwDist 1 (0, 0) = d2q5Maxwellian F0 F1 (1 / 2) 12 1 cwBase + cwPerturb := by
      simp [cwDist, F0, F1]
    have h2 : cwDist 2 (0, 0) = d2q5Maxwellian F0 F1 (1 / 2) 12 2 cwBase := by simp [cwDist, F0, F1]
    have h3 : cwDist 3 (0, 0) = d2q5Maxwellian F0 F1 (1 / 2) 12 3 cwBase := by simp [cwDist, F0, F1]
    have h4 : cwDist 4 (0, 0) = d2q5Maxwellian F0 F1 (1 / 2) 12 4 cwBase := by simp [cwDist, F0, F1]
    rw [h0, h1, h2, h3, h4]
    conv_rhs => rw [← hsum]
    abel
  · simp only [cwDist, hp, ↓reduceIte]
    exact d2q5Maxwellian_sum F0 F1 (1 / 2) 12 cwBase

private lemma cwBase_mem : cwBase ∈ CompressibleEuler.eulerAdmissibleSet 2 := by
  rw [CompressibleEuler.mem_eulerAdmissibleSet_iff, cwBase, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_two]
  norm_num

private lemma cwBase_wave :
    (|CompressibleEuler.velocityOfCons cwBase 0| +
        Real.sqrt (CompressibleEuler.polytropicSoundSpeedSq (5 / 3) cwBase.1
          (CompressibleEuler.eulerPressureOfCons (5 / 3) cwBase)) ≤ 3) ∧
      (|CompressibleEuler.velocityOfCons cwBase 1| +
        Real.sqrt (CompressibleEuler.polytropicSoundSpeedSq (5 / 3) cwBase.1
          (CompressibleEuler.eulerPressureOfCons (5 / 3) cwBase)) ≤ 3) := by
  have hns : ‖cwBase.2.1‖ ^ 2 = 1 := by
    rw [cwBase, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num [sq]
  have hp : CompressibleEuler.eulerPressureOfCons (5 / 3) cwBase = 1 := by
    rw [CompressibleEuler.eulerPressureOfCons_def, hns]
    change (5 / 3 - 1) * ((2 : ℝ) - 1 / (2 * 1)) = 1; norm_num
  have hc : CompressibleEuler.polytropicSoundSpeedSq (5 / 3) cwBase.1
      (CompressibleEuler.eulerPressureOfCons (5 / 3) cwBase) = 5 / 3 := by
    rw [CompressibleEuler.polytropicSoundSpeedSq_def, hp]
    change (5 / 3 : ℝ) * 1 / 1 = 5 / 3; norm_num
  have hsq : Real.sqrt (5 / 3 : ℝ) ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
  have hv0 : CompressibleEuler.velocityOfCons cwBase 0 = 1 := by
    rw [CompressibleEuler.velocityOfCons_apply]; change (![1, 0] : Fin 2 → ℝ) 0 / 1 = 1; norm_num
  have hv1 : CompressibleEuler.velocityOfCons cwBase 1 = 0 := by
    rw [CompressibleEuler.velocityOfCons_apply]; change (![1, 0] : Fin 2 → ℝ) 1 / 1 = 0; norm_num
  rw [hc, hv0, hv1]; exact ⟨by rw [abs_one]; linarith, by rw [abs_zero]; linarith⟩

private lemma cwDistPaperForm_eq :
    (fun k p ↦
      if p = ((0 : ℤ), (0 : ℤ)) then
        if k = (0 : Fin 5) then d2q5Maxwellian (CompressibleEuler.eulerFlux (5 / 3) 0)
            (CompressibleEuler.eulerFlux (5 / 3) 1) (1 / 2)
            (2 * 1 * 3 / (1 - 1 / 2)) 0 (1, !₂[1, 0], 2) - (1, !₂[1, 0], -2)
        else if k = 1 then d2q5Maxwellian (CompressibleEuler.eulerFlux (5 / 3) 0)
            (CompressibleEuler.eulerFlux (5 / 3) 1) (1 / 2)
            (2 * 1 * 3 / (1 - 1 / 2)) 1 (1, !₂[1, 0], 2) + (1, !₂[1, 0], -2)
        else d2q5Maxwellian (CompressibleEuler.eulerFlux (5 / 3) 0)
            (CompressibleEuler.eulerFlux (5 / 3) 1) (1 / 2)
            (2 * 1 * 3 / (1 - 1 / 2)) k (1, !₂[1, 0], 2)
      else d2q5Maxwellian (CompressibleEuler.eulerFlux (5 / 3) 0)
          (CompressibleEuler.eulerFlux (5 / 3) 1) (1 / 2)
          (2 * 1 * 3 / (1 - 1 / 2)) k (1, !₂[1, 0], 2)) = cwDist := by
  have ha : (2 * (1 : ℝ) * 3 / (1 - 1 / 2) : ℝ) = 12 := by norm_num
  rw [ha]
  rfl

private lemma cwDistTwelve_eq :
    (fun k p ↦
      if p = ((0 : ℤ), (0 : ℤ)) then
        if k = (0 : Fin 5) then d2q5Maxwellian (CompressibleEuler.eulerFlux (5 / 3) 0)
            (CompressibleEuler.eulerFlux (5 / 3) 1) (1 / 2) 12 0
            (1, WithLp.toLp 2 ![1, 0], 2) - (1, WithLp.toLp 2 ![1, 0], -2)
        else if k = 1 then d2q5Maxwellian (CompressibleEuler.eulerFlux (5 / 3) 0)
            (CompressibleEuler.eulerFlux (5 / 3) 1) (1 / 2) 12 1
            (1, WithLp.toLp 2 ![1, 0], 2) + (1, WithLp.toLp 2 ![1, 0], -2)
        else d2q5Maxwellian (CompressibleEuler.eulerFlux (5 / 3) 0)
            (CompressibleEuler.eulerFlux (5 / 3) 1) (1 / 2) 12 k
            (1, WithLp.toLp 2 ![1, 0], 2)
      else d2q5Maxwellian (CompressibleEuler.eulerFlux (5 / 3) 0)
          (CompressibleEuler.eulerFlux (5 / 3) 1) (1 / 2) 12 k
          (1, WithLp.toLp 2 ![1, 0], 2)) = cwDist := rfl

/-- **Active combined-limiter non-vacuity witness**: on `cwDist` (`γ = 5/3`, `α = 1/2`, `β = 1`,
`λ = 3`, `a = 12`, `ε = 1/20`), the unblended update exits `eulerAdmissibleSet 2` with pressure
`-2 / 3`, while the combined limiters at `(0, 0)` satisfy `0 = θ_cLMP < θ_cRLMP < θ_cPP < 1`
and all three combined one-step theorems produce admissible states satisfying the respective density
bounds. -/
theorem d2q5Combined_euler_admissible_witness :
    let γ : ℝ := 5 / 3
    let α : ℝ := 1 / 2
    let β : ℝ := 1
    let lam : ℝ := 3
    let a : ℝ := 2 * β * lam / (1 - α)
    let eps : ℝ := 1 / 20
    let F0 := CompressibleEuler.eulerFlux γ (0 : Fin 2)
    let F1 := CompressibleEuler.eulerFlux γ (1 : Fin 2)
    let base : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ := (1, WithLp.toLp 2 ![1, 0], 2)
    let perturb : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ := (1, WithLp.toLp 2 ![1, 0], -2)
    let uDist : Fin 5 → ℤ × ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ := fun k p ↦
      if p = (0, 0) then
        if k = 0 then d2q5Maxwellian F0 F1 α a 0 base - perturb
        else if k = 1 then d2q5Maxwellian F0 F1 α a 1 base + perturb
        else d2q5Maxwellian F0 F1 α a k base
      else d2q5Maxwellian F0 F1 α a k base
    let θcPp := d2q5CombinedPpLimiterX F0 α a eps uDist 0 0
    let θcLmp := d2q5CombinedLmpLimiterX F0 F1 α a eps uDist 0 0
    let θcRlmp := d2q5CombinedRlmpLimiterX F0 F1 α a eps uDist 0 0
    d2q5BlendedMacroStep F0 F1 α a 1 1 uDist 1 0 ∉ CompressibleEuler.eulerAdmissibleSet 2 ∧
      θcLmp = 0 ∧
      θcLmp < θcRlmp ∧
      θcRlmp < θcPp ∧
      θcPp < 1 ∧
      θcPp = 1 / 10 ∧
      θcRlmp = 1 / 4000 ∧
      d2q5BlendedMacroStep F0 F1 α a
        (fun p ↦ d2q5CombinedPpLimiterX F0 α a eps uDist p.1 p.2)
        (fun p ↦ d2q5CombinedPpLimiterY F1 α a eps uDist p.1 p.2) uDist 1 0 ∈
        CompressibleEuler.eulerAdmissibleSet 2 ∧
      d2q5BlendedMacroStep F0 F1 α a
        (fun p ↦ d2q5CombinedLmpLimiterX F0 F1 α a eps uDist p.1 p.2)
        (fun p ↦ d2q5CombinedLmpLimiterY F0 F1 α a eps uDist p.1 p.2) uDist 1 0 ∈
        CompressibleEuler.eulerAdmissibleSet 2 ∧
      d2q5BlendedMacroStep F0 F1 α a
        (fun p ↦ d2q5CombinedRlmpLimiterX F0 F1 α a eps uDist p.1 p.2)
        (fun p ↦ d2q5CombinedRlmpLimiterY F0 F1 α a eps uDist p.1 p.2) uDist 1 0 ∈
        CompressibleEuler.eulerAdmissibleSet 2 := by
  dsimp only
  rw [cwDistPaperForm_eq]
  have ha : (2 * (1 : ℝ) * 3 / (1 - 1 / 2) : ℝ) = 12 := by norm_num
  rw [ha]
  let F0 := CompressibleEuler.eulerFlux (5 / 3) (0 : Fin 2)
  let F1 := CompressibleEuler.eulerFlux (5 / 3) (1 : Fin 2)
  have hw := d2q5PressureGQL_euler_admissible_witness
  dsimp only at hw
  rw [ha, cwDistTwelve_eq] at hw
  have hnot : d2q5BlendedMacroStep F0 F1 (1 / 2) 12 1 1 cwDist 1 0 ∉
      CompressibleEuler.eulerAdmissibleSet 2 := hw.2.2.2.2.2.2.1
  have hκ : d2q5Kappa (1 / 2) 12 = 3 := by rw [d2q5Kappa_def]; norm_num
  have hdf : d2q5SecondOrderDeltaFluxX F0 (1 / 2) 12 cwDist 0 0 = (12 : ℝ) • cwPerturb := by
    rw [d2q5SecondOrderDeltaFluxX_def, funext cwMacro]
    have h00 : cwDist 0 (0, 0) =
        d2q5Maxwellian F0 F1 (1 / 2) 12 0 cwBase - cwPerturb := by simp [cwDist, F0, F1]
    have h10 : cwDist 1 ((0 : ℤ) + 1, 0) =
        d2q5Maxwellian F0 F1 (1 / 2) 12 1 cwBase := by simp [cwDist, F0, F1]
    have hm0 : d2q5Maxwellian F0 0 (1 / 2) 12 0 cwBase =
        d2q5Maxwellian F0 F1 (1 / 2) 12 0 cwBase := by simp
    have hm1 : d2q5Maxwellian F0 0 (1 / 2) 12 1 cwBase =
        d2q5Maxwellian F0 F1 (1 / 2) 12 1 cwBase := by simp
    rw [h00, h10, hm0, hm1]; congr 1; module
  have hdf1 : (d2q5SecondOrderDeltaFluxX F0 (1 / 2) 12 cwDist 0 0).1 = 12 := by
    rw [hdf]; simp [cwPerturb]
  have hstar : d2q5StarStateX F0 (1 / 2) 12 (d2q5MacroOfDist cwDist) 0 0 = cwBase := by
    rw [funext cwMacro, d2q5StarStateX_self]
  have hstar1 : (d2q5StarStateX F0 (1 / 2) 12 (d2q5MacroOfDist cwDist) 0 0).1 = 1 := by
    rw [hstar]; rfl
  have hlmp_all : ∀ q : ℤ × ℤ, d2q5LmpLower F0 F1 (1 / 2) 12 (d2q5MacroOfDist cwDist) q.1 q.2 = 1 ∧
      d2q5LmpUpper F0 F1 (1 / 2) 12 (d2q5MacroOfDist cwDist) q.1 q.2 = 1 := fun q ↦ by
    rw [funext cwMacro, d2q5LmpLower_def, d2q5LmpUpper_def,
      d2q5StarStateX_self, d2q5StarStateX_self, d2q5StarStateY_self, d2q5StarStateY_self]
    simp [cwBase]
  have hpl : d2q5PressureLimiterX F0 (1 / 2) 12 (1 / 20) cwDist 0 0 = 1 / 10 := hw.2.1
  have hppd : d2q5PpDensityLimiterX F0 (1 / 2) 12 (1 / 20) cwDist 0 0 = 1 / 5 := by
    rw [d2q5PpDensityLimiterX_def, hdf1, hstar1, hκ]; norm_num
  have hlmpd : d2q5LmpDensityLimiterX F0 F1 (1 / 2) 12 cwDist 0 0 = 0 := by
    rw [d2q5LmpDensityLimiterX_def, d2q5BoundDensityLimiterX_def, hdf1, hstar1, hκ,
      (hlmp_all (0, 0)).1, (hlmp_all (0 + 1, 0)).2]
    norm_num
  have hrlmpd : d2q5RlmpDensityLimiterX F0 F1 (1 / 2) 12 cwDist 0 0 = 1 / 4000 := by
    rw [d2q5RlmpDensityLimiterX_def, d2q5BoundDensityLimiterX_def, hdf1, hstar1, hκ,
      d2q5RlmpLower_def, d2q5RlmpUpper_def, (hlmp_all (0, 0)).1, (hlmp_all (0 + 1, 0)).2]
    norm_num
  have hcPp : d2q5CombinedPpLimiterX F0 (1 / 2) 12 (1 / 20) cwDist 0 0 = 1 / 10 := by
    rw [d2q5CombinedPpLimiterX_def, hppd, hpl]; norm_num
  have hcLmp : d2q5CombinedLmpLimiterX F0 F1 (1 / 2) 12 (1 / 20) cwDist 0 0 = 0 := by
    rw [d2q5CombinedLmpLimiterX_def, hlmpd, hpl]; norm_num
  have hcRlmp : d2q5CombinedRlmpLimiterX F0 F1 (1 / 2) 12 (1 / 20) cwDist 0 0 = 1 / 4000 := by
    rw [d2q5CombinedRlmpLimiterX_def, hrlmpd, hpl]; norm_num
  have hadm_all : ∀ q : ℤ × ℤ,
      d2q5MacroOfDist cwDist q ∈ CompressibleEuler.eulerAdmissibleSet 2 := fun q ↦ by
    rw [cwMacro]; exact cwBase_mem
  have hwx : ∀ q : ℤ × ℤ,
      |CompressibleEuler.velocityOfCons (d2q5MacroOfDist cwDist q) 0| +
        Real.sqrt (CompressibleEuler.polytropicSoundSpeedSq (5 / 3)
          (d2q5MacroOfDist cwDist q).1
          (CompressibleEuler.eulerPressureOfCons (5 / 3) (d2q5MacroOfDist cwDist q))) ≤ 3 :=
    fun q ↦ by rw [cwMacro]; exact cwBase_wave.1
  have hwy : ∀ q : ℤ × ℤ,
      |CompressibleEuler.velocityOfCons (d2q5MacroOfDist cwDist q) 1| +
        Real.sqrt (CompressibleEuler.polytropicSoundSpeedSq (5 / 3)
          (d2q5MacroOfDist cwDist q).1
          (CompressibleEuler.eulerPressureOfCons (5 / 3) (d2q5MacroOfDist cwDist q))) ≤ 3 :=
    fun q ↦ by rw [cwMacro]; exact cwBase_wave.2
  have h1 := d2q5BlendedMacroStep_combined_pp (γ := 5 / 3) (α := 1 / 2) (β := 1) (lam := 3)
    (eps := 1 / 20) (uDist := cwDist) (i := 1) (j := 0)
    (by norm_num) (le_refl _) (by norm_num) (le_refl _) (by norm_num)
    (hadm_all (1, 0)) (hadm_all (1 - 1, 0)) (hadm_all (1 + 1, 0))
    (hadm_all (1, 0 - 1)) (hadm_all (1, 0 + 1))
    (hwx (1, 0)) (hwy (1, 0)) (hwx (1 - 1, 0)) (hwx (1 + 1, 0))
    (hwy (1, 0 - 1)) (hwy (1, 0 + 1))
  have h2 := d2q5BlendedMacroStep_combined_lmp (γ := 5 / 3) (α := 1 / 2) (β := 1) (lam := 3)
    (eps := 1 / 20) (uDist := cwDist) (i := 1) (j := 0)
    (by norm_num) (le_refl _) (by norm_num) (le_refl _) (by norm_num)
    (hadm_all (1, 0)) (hadm_all (1 - 1, 0)) (hadm_all (1 + 1, 0))
    (hadm_all (1, 0 - 1)) (hadm_all (1, 0 + 1))
    (hwx (1, 0)) (hwy (1, 0)) (hwx (1 - 1, 0)) (hwx (1 + 1, 0))
    (hwy (1, 0 - 1)) (hwy (1, 0 + 1))
  have h3 := d2q5BlendedMacroStep_combined_rlmp (γ := 5 / 3) (α := 1 / 2) (β := 1) (lam := 3)
    (eps := 1 / 20) (uDist := cwDist) (i := 1) (j := 0)
    (by norm_num) (le_refl _) (by norm_num) (le_refl _) (by norm_num)
    (hadm_all (1, 0)) (hadm_all (1 - 1, 0)) (hadm_all (1 + 1, 0))
    (hadm_all (1, 0 - 1)) (hadm_all (1, 0 + 1))
    (hwx (1, 0)) (hwy (1, 0)) (hwx (1 - 1, 0)) (hwx (1 + 1, 0))
    (hwy (1, 0 - 1)) (hwy (1, 0 + 1))
    (by rw [ha, (hlmp_all (1 - 1, 0)).1]; norm_num)
    (by rw [ha, (hlmp_all (1 + 1, 0)).1]; norm_num)
    (by rw [ha, (hlmp_all (1, 0 - 1)).1]; norm_num)
    (by rw [ha, (hlmp_all (1, 0 + 1)).1]; norm_num)
  dsimp only at h1 h2 h3
  rw [ha] at h1 h2 h3
  refine ⟨hnot, hcLmp, ?_, ?_, ?_, hcPp, hcRlmp, h1.1, h2.1, h3.1⟩ <;> linarith

end CombinedWitness

end Papers.arxiv_2411_15001

