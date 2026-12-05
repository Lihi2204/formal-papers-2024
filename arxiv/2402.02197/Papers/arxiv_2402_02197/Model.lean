module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolás Ureña, Antonio M. Vargas,
   "Numerical solution to a Parabolic-ODE Solow model with spatial diffusion and
   technology-induced motility", arXiv:2402.02197, https://arxiv.org/abs/2402.02197. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Parabolic-ODE Spatial Solow Model and Differential Operators

Formalizes the continuous parabolic-ODE Solow model with spatial diffusion and
technology-induced motility from Section 1 together with the Capasso-type
non-concave production function, spatial differential operators on `EuclideanSpace ℝ (Fin 2)`,
and the Section 4 initial profiles.

## Main declarations

* `Papers.arxiv_2402_02197.solowProduction` and
  `Papers.arxiv_2402_02197.solowProductionNat`: production functions
  `k ↦ α₁ * k ^ p / (1 + α₂ * k ^ q)` together with nonnegativity and derivative formulas.
* `Papers.arxiv_2402_02197.partialX`, `Papers.arxiv_2402_02197.partialY`,
  `Papers.arxiv_2402_02197.laplacian2D`, `Papers.arxiv_2402_02197.grad2D`,
  `Papers.arxiv_2402_02197.div2D`, and `Papers.arxiv_2402_02197.div2D_smul_grad2D_eq`:
  2D spatial calculus operators and the divergence product rule
  `div (χ k ∇A) = χ (∇k · ∇A + k ΔA)`.
* `Papers.arxiv_2402_02197.IsSolowClassicalSolution1D` and
  `Papers.arxiv_2402_02197.IsSolowClassicalSolution2D`: classical PDE-ODE solution predicates
  for the system.
* `Papers.arxiv_2402_02197.k0Example1D`, `Papers.arxiv_2402_02197.gExample1D`, and
  `Papers.arxiv_2402_02197.gExample2D`: concrete initial capital and technology growth
  profiles from Section 4.

## Source correspondence

* `arxivODE.tex` (`arXiv:2402.02197`):
  - Section 1 (`\label{1}`, lines 71–85): `IsSolowClassicalSolution1D`,
    `IsSolowClassicalSolution2D`, `solowProduction`, `solowProductionNat`,
    `cobbDouglasProduction`.
  - Section 4 (lines 358–368, 513, 540): `k0Example1D`, `gExample1D`, `gExample2D`.

## Formalization Notes

None in Section 1; see `README.md#formalization-notes` for discrepancies in later sections.
-/

public section

namespace Papers.arxiv_2402_02197

noncomputable section

open Set

/-! ### 1. Production Functions and Section 4 Initial Profiles -/

/-- Non-concave Solow production function `k ↦ α₁ * k ^ p / (1 + α₂ * k ^ q)` using real
exponents `p, q : ℝ`. -/
def solowProduction (α₁ α₂ p q k : ℝ) : ℝ :=
  α₁ * k ^ p / (1 + α₂ * k ^ q)

/-- Definitional characterization of `solowProduction`. -/
theorem solowProduction_def (α₁ α₂ p q k : ℝ) :
    solowProduction α₁ α₂ p q k = α₁ * k ^ p / (1 + α₂ * k ^ q) := by
  rw [solowProduction]

@[simp]
theorem solowProduction_apply (α₁ α₂ p q k : ℝ) :
    solowProduction α₁ α₂ p q k = α₁ * k ^ p / (1 + α₂ * k ^ q) := by
  rw [solowProduction]

/-- Nonnegativity of `solowProduction` for nonnegative parameters and capital. -/
theorem solowProduction_nonneg {α₁ α₂ p q k : ℝ} (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂)
    (hk : 0 ≤ k) : 0 ≤ solowProduction α₁ α₂ p q k := by
  rw [solowProduction_def]
  have hkp : 0 ≤ k ^ p := Real.rpow_nonneg hk p
  have hkq : 0 ≤ k ^ q := Real.rpow_nonneg hk q
  positivity

/-- Denominator positivity for `solowProduction` when `0 ≤ α₂` and `0 ≤ k`. -/
theorem one_add_mul_rpow_pos {α₂ q k : ℝ} (hα₂ : 0 ≤ α₂) (hk : 0 ≤ k) :
    0 < 1 + α₂ * k ^ q := by
  have hkq : 0 ≤ k ^ q := Real.rpow_nonneg hk q
  linarith [mul_nonneg hα₂ hkq]

/-- Derivative of `solowProduction` at positive capital `0 < k`. -/
theorem hasDerivAt_solowProduction {α₁ α₂ p q k : ℝ} (hα₂ : 0 ≤ α₂) (hk : 0 < k) :
    HasDerivAt (solowProduction α₁ α₂ p q)
      (((α₁ * (p * k ^ (p - 1))) * (1 + α₂ * k ^ q) -
        (α₁ * k ^ p) * (α₂ * (q * k ^ (q - 1)))) / (1 + α₂ * k ^ q) ^ 2) k := by
  have hk_ne : k ≠ 0 := ne_of_gt hk
  have hnum : HasDerivAt (fun x ↦ α₁ * x ^ p) (α₁ * (p * k ^ (p - 1))) k :=
    (Real.hasDerivAt_rpow_const (Or.inl hk_ne)).const_mul α₁
  have hden : HasDerivAt (fun x ↦ 1 + α₂ * x ^ q) (α₂ * (q * k ^ (q - 1))) k := by
    simpa using ((Real.hasDerivAt_rpow_const (Or.inl hk_ne)).const_mul α₂).const_add 1
  have hden_ne : 1 + α₂ * k ^ q ≠ 0 := ne_of_gt (one_add_mul_rpow_pos hα₂ (le_of_lt hk))
  have hfun : solowProduction α₁ α₂ p q = fun x ↦ (α₁ * x ^ p) / (1 + α₂ * x ^ q) :=
    funext (solowProduction_def α₁ α₂ p q)
  rw [hfun]
  exact hnum.div hden hden_ne

/-- Non-concave Solow production function `k ↦ α₁ * k ^ p / (1 + α₂ * k ^ q)` for natural-number
exponents `p, q : ℕ`. -/
def solowProductionNat (α₁ α₂ : ℝ) (p q : ℕ) (k : ℝ) : ℝ :=
  α₁ * k ^ p / (1 + α₂ * k ^ q)

/-- Definitional characterization of `solowProductionNat`. -/
theorem solowProductionNat_def (α₁ α₂ : ℝ) (p q : ℕ) (k : ℝ) :
    solowProductionNat α₁ α₂ p q k = α₁ * k ^ p / (1 + α₂ * k ^ q) := by
  rw [solowProductionNat]

@[simp]
theorem solowProductionNat_apply (α₁ α₂ : ℝ) (p q : ℕ) (k : ℝ) :
    solowProductionNat α₁ α₂ p q k = α₁ * k ^ p / (1 + α₂ * k ^ q) := by
  rw [solowProductionNat]

/-- Nonnegativity of `solowProductionNat` for nonnegative parameters and capital. -/
theorem solowProductionNat_nonneg {α₁ α₂ : ℝ} (p q : ℕ) {k : ℝ} (hα₁ : 0 ≤ α₁)
    (hα₂ : 0 ≤ α₂) (hk : 0 ≤ k) : 0 ≤ solowProductionNat α₁ α₂ p q k := by
  rw [solowProductionNat_def]
  positivity

/-- Derivative of `solowProductionNat` away from roots of `1 + α₂ * k ^ q`. -/
theorem hasDerivAt_solowProductionNat {α₁ α₂ : ℝ} (p q : ℕ) {k : ℝ}
    (hden_ne : 1 + α₂ * k ^ q ≠ 0) :
    HasDerivAt (solowProductionNat α₁ α₂ p q)
      (((α₁ * ((p : ℝ) * k ^ (p - 1))) * (1 + α₂ * k ^ q) -
        (α₁ * k ^ p) * (α₂ * ((q : ℝ) * k ^ (q - 1)))) / (1 + α₂ * k ^ q) ^ 2) k := by
  have hnum : HasDerivAt (fun x ↦ α₁ * x ^ p) (α₁ * ((p : ℝ) * k ^ (p - 1))) k :=
    (hasDerivAt_pow p k).const_mul α₁
  have hden : HasDerivAt (fun x ↦ 1 + α₂ * x ^ q) (α₂ * ((q : ℝ) * k ^ (q - 1))) k := by
    simpa using ((hasDerivAt_pow q k).const_mul α₂).const_add 1
  have hfun : solowProductionNat α₁ α₂ p q = fun x ↦ (α₁ * x ^ p) / (1 + α₂ * x ^ q) :=
    funext (solowProductionNat_def α₁ α₂ p q)
  rw [hfun]
  exact hnum.div hden hden_ne

/-- Cobb-Douglas production function `k ↦ k ^ α`. -/
def cobbDouglasProduction (α k : ℝ) : ℝ :=
  k ^ α

/-- Definitional characterization of `cobbDouglasProduction`. -/
theorem cobbDouglasProduction_def (α k : ℝ) :
    cobbDouglasProduction α k = k ^ α := by
  rw [cobbDouglasProduction]

@[simp]
theorem cobbDouglasProduction_apply (α k : ℝ) :
    cobbDouglasProduction α k = k ^ α := by
  rw [cobbDouglasProduction]

/-- Derivative of `cobbDouglasProduction` at positive capital `0 < k`. -/
theorem hasDerivAt_cobbDouglasProduction {α k : ℝ} (hk : 0 < k) :
    HasDerivAt (cobbDouglasProduction α) (α * k ^ (α - 1)) k := by
  have hfun : cobbDouglasProduction α = fun x ↦ x ^ α :=
    funext (cobbDouglasProduction_def α)
  rw [hfun]
  exact Real.hasDerivAt_rpow_const (p := α) (Or.inl (ne_of_gt hk))

/-- Piecewise-linear 1D initial capital profile from Section 4.1 (`k₀(x)` on `[0, 1]`). -/
def k0Example1D (x : ℝ) : ℝ :=
  if x ≤ (0.25 : ℝ) then 5 else if x < (0.75 : ℝ) then 40 * x - 5 else 25

/-- Definitional characterization of `k0Example1D`. -/
theorem k0Example1D_def (x : ℝ) :
    k0Example1D x =
      if x ≤ (0.25 : ℝ) then 5 else if x < (0.75 : ℝ) then 40 * x - 5 else 25 := by
  rw [k0Example1D]

@[simp]
theorem k0Example1D_apply (x : ℝ) :
    k0Example1D x =
      if x ≤ (0.25 : ℝ) then 5 else if x < (0.75 : ℝ) then 40 * x - 5 else 25 := by
  rw [k0Example1D]

/-- Bounds `5 ≤ k0Example1D x ≤ 25` on all of `ℝ`. -/
theorem k0Example1D_bounds (x : ℝ) : 5 ≤ k0Example1D x ∧ k0Example1D x ≤ 25 := by
  rw [k0Example1D_def]
  split_ifs with h1 h2
  · norm_num
  · constructor <;> linarith
  · norm_num

/-- Continuity of `k0Example1D` on `ℝ`. -/
theorem continuous_k0Example1D : Continuous k0Example1D := by
  have heq : k0Example1D = fun x : ℝ ↦ min 25 (max 5 (40 * x - 5)) := by
    ext x
    rw [k0Example1D_def]
    split_ifs with h1 h2
    · have hlt : 40 * x - 5 ≤ 5 := by linarith
      rw [max_eq_left hlt, min_eq_right (by norm_num)]
    · have hlo : 5 ≤ 40 * x - 5 := by linarith
      have hhi : 40 * x - 5 ≤ 25 := by linarith
      rw [max_eq_right hlo, min_eq_right hhi]
    · have hlo : 5 ≤ 40 * x - 5 := by linarith
      have hhi : 25 ≤ 40 * x - 5 := by linarith
      rw [max_eq_right hlo, min_eq_left hhi]
  rw [heq]
  exact continuous_const.min (continuous_const.max ((continuous_const.mul continuous_id).sub
    continuous_const))

/-- Gaussian 1D technology growth rate `g(x) = 0.1 * exp(-(x - c)^2 / (2 * 0.2^2))` from
Section 4.1 (`c = 0.5` or `c = 0.1`). -/
def gExample1D (c x : ℝ) : ℝ :=
  (0.1 : ℝ) * Real.exp (-((x - c) ^ 2) / (2 * (0.2 : ℝ) ^ 2))

/-- Definitional characterization of `gExample1D`. -/
theorem gExample1D_def (c x : ℝ) :
    gExample1D c x = (0.1 : ℝ) * Real.exp (-((x - c) ^ 2) / (2 * (0.2 : ℝ) ^ 2)) := by
  rw [gExample1D]

@[simp]
theorem gExample1D_apply (c x : ℝ) :
    gExample1D c x = (0.1 : ℝ) * Real.exp (-((x - c) ^ 2) / (2 * (0.2 : ℝ) ^ 2)) := by
  rw [gExample1D]

/-- Positivity and uniform upper bound `0 < gExample1D c x ≤ 0.1`. -/
theorem gExample1D_bounds (c x : ℝ) : 0 < gExample1D c x ∧ gExample1D c x ≤ (0.1 : ℝ) := by
  rw [gExample1D_def]
  constructor
  · positivity
  · have hexp : Real.exp (-((x - c) ^ 2) / (2 * (0.2 : ℝ) ^ 2)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have hsq : 0 ≤ (x - c) ^ 2 := sq_nonneg _
      have hden : (0 : ℝ) < 2 * (0.2 : ℝ) ^ 2 := by norm_num
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hsq) (le_of_lt hden)
    nlinarith

/-- Smoothness of `gExample1D c`. -/
theorem contDiff_gExample1D (c : ℝ) (n : WithTop ℕ∞) : ContDiff ℝ n (gExample1D c) := by
  have heq : gExample1D c = fun x ↦
      (0.1 : ℝ) * Real.exp (-((x - c) ^ 2) / (2 * (0.2 : ℝ) ^ 2)) :=
    funext (gExample1D_def c)
  rw [heq]
  exact contDiff_const.mul (ContDiff.exp (((contDiff_id.sub contDiff_const).pow 2).neg.div_const
    _))

/-- Gaussian 2D technology growth rate from Section 4.2. -/
def gExample2D (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (0.1 : ℝ) *
    Real.exp ((-((p 0 - 0.5) ^ 2) - (p 1 - 0.5) ^ 2) / (2 * (0.2 : ℝ) ^ 2))

/-- Definitional characterization of `gExample2D`. -/
theorem gExample2D_def (p : EuclideanSpace ℝ (Fin 2)) :
    gExample2D p =
      (0.1 : ℝ) *
        Real.exp ((-((p 0 - 0.5) ^ 2) - (p 1 - 0.5) ^ 2) / (2 * (0.2 : ℝ) ^ 2)) := by
  rw [gExample2D]

@[simp]
theorem gExample2D_apply (p : EuclideanSpace ℝ (Fin 2)) :
    gExample2D p =
      (0.1 : ℝ) *
        Real.exp ((-((p 0 - 0.5) ^ 2) - (p 1 - 0.5) ^ 2) / (2 * (0.2 : ℝ) ^ 2)) := by
  rw [gExample2D]

/-- Positivity and uniform upper bound `0 < gExample2D p ≤ 0.1`. -/
theorem gExample2D_bounds (p : EuclideanSpace ℝ (Fin 2)) :
    0 < gExample2D p ∧ gExample2D p ≤ (0.1 : ℝ) := by
  rw [gExample2D_def]
  constructor
  · positivity
  · have hexp : Real.exp ((-((p 0 - 0.5) ^ 2) - (p 1 - 0.5) ^ 2) / (2 * (0.2 : ℝ) ^ 2)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have hnum : -((p 0 - 0.5) ^ 2) - (p 1 - 0.5) ^ 2 ≤ 0 := by
        linarith [sq_nonneg (p 0 - 0.5), sq_nonneg (p 1 - 0.5)]
      have hden : (0 : ℝ) < 2 * (0.2 : ℝ) ^ 2 := by norm_num
      exact div_nonpos_of_nonpos_of_nonneg hnum (le_of_lt hden)
    nlinarith

/-! ### 2. Spatial Differential Operators on `EuclideanSpace ℝ (Fin 2)` -/

/-- Canonical basis vector `e_i` in `EuclideanSpace ℝ (Fin 2)`. -/
def basisVec2D (i : Fin 2) : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.single i 1

/-- Definitional characterization of `basisVec2D`. -/
theorem basisVec2D_def (i : Fin 2) :
    basisVec2D i = EuclideanSpace.single i 1 := by
  rw [basisVec2D]

@[simp]
theorem basisVec2D_apply (i j : Fin 2) :
    basisVec2D i j = if j = i then 1 else 0 := by
  rw [basisVec2D_def]
  simp [EuclideanSpace.single]

/-- Basis decomposition `v = v 0 • e₀ + v 1 • e₁` in `EuclideanSpace ℝ (Fin 2)`. -/
theorem eq_coord_smul_basisVec2D (v : EuclideanSpace ℝ (Fin 2)) :
    v = v 0 • basisVec2D 0 + v 1 • basisVec2D 1 := by
  ext i
  fin_cases i <;> simp

/-- First spatial partial derivative `∂u/∂x` on `EuclideanSpace ℝ (Fin 2)`. -/
def partialX (u : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  fderiv ℝ u x (basisVec2D 0)

/-- Definitional characterization of `partialX`. -/
theorem partialX_def (u : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    partialX u x = fderiv ℝ u x (basisVec2D 0) := by
  rw [partialX]

/-- First spatial partial derivative `∂u/∂y` on `EuclideanSpace ℝ (Fin 2)`. -/
def partialY (u : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  fderiv ℝ u x (basisVec2D 1)

/-- Definitional characterization of `partialY`. -/
theorem partialY_def (u : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    partialY u x = fderiv ℝ u x (basisVec2D 1) := by
  rw [partialY]

/-- Second spatial partial derivative `∂²u/∂x²` on `EuclideanSpace ℝ (Fin 2)`. -/
def partialXX (u : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  fderiv ℝ (partialX u) x (basisVec2D 0)

/-- Definitional characterization of `partialXX`. -/
theorem partialXX_def (u : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    partialXX u x = fderiv ℝ (partialX u) x (basisVec2D 0) := by
  rw [partialXX]

/-- Second spatial partial derivative `∂²u/∂y²` on `EuclideanSpace ℝ (Fin 2)`. -/
def partialYY (u : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  fderiv ℝ (partialY u) x (basisVec2D 1)

/-- Definitional characterization of `partialYY`. -/
theorem partialYY_def (u : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    partialYY u x = fderiv ℝ (partialY u) x (basisVec2D 1) := by
  rw [partialYY]

/-- Mixed second spatial partial derivative `∂²u/∂x∂y` on `EuclideanSpace ℝ (Fin 2)`. -/
def partialXY (u : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  fderiv ℝ (partialX u) x (basisVec2D 1)

/-- Definitional characterization of `partialXY`. -/
theorem partialXY_def (u : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    partialXY u x = fderiv ℝ (partialX u) x (basisVec2D 1) := by
  rw [partialXY]

/-- Two-dimensional Laplacian `Δu = ∂²u/∂x² + ∂²u/∂y²`. -/
def laplacian2D (u : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  partialXX u x + partialYY u x

/-- Definitional characterization of `laplacian2D`. -/
theorem laplacian2D_def (u : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    laplacian2D u x = partialXX u x + partialYY u x := by
  rw [laplacian2D]

/-- Two-dimensional spatial gradient `∇u(x) = (∂u/∂x, ∂u/∂y)`. -/
def grad2D (u : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  partialX u x • basisVec2D 0 + partialY u x • basisVec2D 1

/-- Definitional characterization of `grad2D`. -/
theorem grad2D_def (u : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    grad2D u x = partialX u x • basisVec2D 0 + partialY u x • basisVec2D 1 := by
  rw [grad2D]

@[simp]
theorem grad2D_apply_zero (u : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    grad2D u x 0 = partialX u x := by
  rw [grad2D_def]
  simp

@[simp]
theorem grad2D_apply_one (u : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    grad2D u x 1 = partialY u x := by
  rw [grad2D_def]
  simp

/-- Two-dimensional spatial divergence `div F = ∂F₀/∂x + ∂F₁/∂y`. -/
def div2D (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  partialX (fun y ↦ F y 0) x + partialY (fun y ↦ F y 1) x

/-- Definitional characterization of `div2D`. -/
theorem div2D_def (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    div2D F x = partialX (fun y ↦ F y 0) x + partialY (fun y ↦ F y 1) x := by
  rw [div2D]

/-- Second-order partial derivative `∂²u/∂x²` expressed via the second Fréchet derivative. -/
theorem partialXX_eq_fderiv_two (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2))
    (hu : DifferentiableAt ℝ (fderiv ℝ u) x) :
    partialXX u x = fderiv ℝ (fderiv ℝ u) x (basisVec2D 0) (basisVec2D 0) := by
  rw [partialXX_def]
  have hfun : partialX u =
      fun y ↦ (ContinuousLinearMap.apply ℝ ℝ (basisVec2D 0)) (fderiv ℝ u y) :=
    funext (partialX_def u)
  rw [hfun]
  have hd : HasFDerivAt (fun y ↦ (ContinuousLinearMap.apply ℝ ℝ (basisVec2D 0)) (fderiv ℝ u y))
      ((ContinuousLinearMap.apply ℝ ℝ (basisVec2D 0)).comp (fderiv ℝ (fderiv ℝ u) x)) x :=
    (ContinuousLinearMap.apply ℝ ℝ (basisVec2D 0)).hasFDerivAt.comp x hu.hasFDerivAt
  rw [hd.fderiv]
  rfl

/-- Second-order partial derivative `∂²u/∂y²` expressed via the second Fréchet derivative. -/
theorem partialYY_eq_fderiv_two (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2))
    (hu : DifferentiableAt ℝ (fderiv ℝ u) x) :
    partialYY u x = fderiv ℝ (fderiv ℝ u) x (basisVec2D 1) (basisVec2D 1) := by
  rw [partialYY_def]
  have hfun : partialY u =
      fun y ↦ (ContinuousLinearMap.apply ℝ ℝ (basisVec2D 1)) (fderiv ℝ u y) :=
    funext (partialY_def u)
  rw [hfun]
  have hd : HasFDerivAt (fun y ↦ (ContinuousLinearMap.apply ℝ ℝ (basisVec2D 1)) (fderiv ℝ u y))
      ((ContinuousLinearMap.apply ℝ ℝ (basisVec2D 1)).comp (fderiv ℝ (fderiv ℝ u) x)) x :=
    (ContinuousLinearMap.apply ℝ ℝ (basisVec2D 1)).hasFDerivAt.comp x hu.hasFDerivAt
  rw [hd.fderiv]
  rfl

/-- Mixed partial derivative `∂²u/∂x∂y` expressed via the second Fréchet derivative. -/
theorem partialXY_eq_fderiv_two (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2))
    (hu : DifferentiableAt ℝ (fderiv ℝ u) x) :
    partialXY u x = fderiv ℝ (fderiv ℝ u) x (basisVec2D 1) (basisVec2D 0) := by
  rw [partialXY_def]
  have hfun : partialX u =
      fun y ↦ (ContinuousLinearMap.apply ℝ ℝ (basisVec2D 0)) (fderiv ℝ u y) :=
    funext (partialX_def u)
  rw [hfun]
  have hd : HasFDerivAt (fun y ↦ (ContinuousLinearMap.apply ℝ ℝ (basisVec2D 0)) (fderiv ℝ u y))
      ((ContinuousLinearMap.apply ℝ ℝ (basisVec2D 0)).comp (fderiv ℝ (fderiv ℝ u) x)) x :=
    (ContinuousLinearMap.apply ℝ ℝ (basisVec2D 0)).hasFDerivAt.comp x hu.hasFDerivAt
  rw [hd.fderiv]
  rfl

/-- Product rule expanding `div (χ k ∇A)` into `χ (∇k · ∇A + k ΔA)`. -/
theorem div2D_smul_grad2D_eq {k A : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (χ : ℝ)
    (hk : DifferentiableAt ℝ k x)
    (hAx : DifferentiableAt ℝ (partialX A) x)
    (hAy : DifferentiableAt ℝ (partialY A) x) :
    div2D (fun y ↦ (χ * k y) • grad2D A y) x =
      χ * (partialX k x * partialX A x + partialY k x * partialY A x) +
        χ * k x * laplacian2D A x := by
  rw [div2D_def, partialX_def, partialY_def]
  have hcomp0 : (fun y ↦ ((χ * k y) • grad2D A y) 0) =
      fun y ↦ (χ * k y) * partialX A y := by
    ext y
    simp
  have hcomp1 : (fun y ↦ ((χ * k y) • grad2D A y) 1) =
      fun y ↦ (χ * k y) * partialY A y := by
    ext y
    simp
  have hk_mul : HasFDerivAt (fun y ↦ χ * k y) (χ • fderiv ℝ k x) x :=
    (hk.hasFDerivAt).const_mul χ
  have hd0 : HasFDerivAt (fun y ↦ (χ * k y) * partialX A y)
      ((χ * k x) • fderiv ℝ (partialX A) x + partialX A x • (χ • fderiv ℝ k x)) x :=
    hk_mul.mul hAx.hasFDerivAt
  have hd1 : HasFDerivAt (fun y ↦ (χ * k y) * partialY A y)
      ((χ * k x) • fderiv ℝ (partialY A) x + partialY A x • (χ • fderiv ℝ k x)) x :=
    hk_mul.mul hAy.hasFDerivAt
  rw [hcomp0, hcomp1, hd0.fderiv, hd1.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]
  rw [← partialXX_def, ← partialYY_def, ← partialX_def, ← partialY_def, laplacian2D_def]
  ring

/-! ### 3. Continuous Parabolic-ODE Solow Model -/

/-- Closed square domain `[0, L] × [0, L] ⊂ ℝ²`. -/
def squareDomain (L : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Icc 0 L ∧ x 1 ∈ Icc 0 L}

/-- Definitional characterization of `squareDomain`. -/
theorem squareDomain_def (L : ℝ) :
    squareDomain L = {x | x 0 ∈ Icc 0 L ∧ x 1 ∈ Icc 0 L} := by
  rw [squareDomain]

@[simp]
theorem mem_squareDomain_iff (L : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ squareDomain L ↔ x 0 ∈ Icc 0 L ∧ x 1 ∈ Icc 0 L := by
  rw [squareDomain_def]
  rfl

/-- Open interior `(0, L) × (0, L) ⊂ ℝ²` of the square domain. -/
def squareInterior (L : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Ioo 0 L ∧ x 1 ∈ Ioo 0 L}

/-- Definitional characterization of `squareInterior`. -/
theorem squareInterior_def (L : ℝ) :
    squareInterior L = {x | x 0 ∈ Ioo 0 L ∧ x 1 ∈ Ioo 0 L} := by
  rw [squareInterior]

@[simp]
theorem mem_squareInterior_iff (L : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ squareInterior L ↔ x 0 ∈ Ioo 0 L ∧ x 1 ∈ Ioo 0 L := by
  rw [squareInterior_def]
  rfl

/-- Homogeneous Neumann boundary condition `∂u/∂ν = 0` on the four edges of `[0, L] × [0, L]`. -/
def HasHomogeneousNeumann2D (u : EuclideanSpace ℝ (Fin 2) → ℝ) (L : ℝ) : Prop :=
  (∀ x ∈ squareDomain L, (x 0 = 0 ∨ x 0 = L) → partialX u x = 0) ∧
  (∀ x ∈ squareDomain L, (x 1 = 0 ∨ x 1 = L) → partialY u x = 0)

/-- Definitional characterization of `HasHomogeneousNeumann2D`. -/
theorem hasHomogeneousNeumann2D_def (u : EuclideanSpace ℝ (Fin 2) → ℝ) (L : ℝ) :
    HasHomogeneousNeumann2D u L ↔
      (∀ x ∈ squareDomain L, (x 0 = 0 ∨ x 0 = L) → partialX u x = 0) ∧
      (∀ x ∈ squareDomain L, (x 1 = 0 ∨ x 1 = L) → partialY u x = 0) := by
  rw [HasHomogeneousNeumann2D]

/-- Classical solution predicate for the 1D parabolic-ODE Solow system on
`[0, L] × [0, T]`, allowing general technology growth `gA x (A x t)` (covering both `g_A(x)` and
`g(A)`). -/
def IsSolowClassicalSolution1D (L T χ δ : ℝ) (f : ℝ → ℝ) (gA : ℝ → ℝ → ℝ)
    (k₀ A₀ : ℝ → ℝ) (k A : ℝ → ℝ → ℝ) : Prop :=
  (∀ x ∈ Ioo 0 L, ∀ t ∈ Ioc 0 T,
    HasDerivAt (fun s ↦ k x s)
      (deriv (deriv (fun y ↦ k y t)) x -
        χ * (deriv (fun y ↦ k y t) x * deriv (fun y ↦ A y t) x +
          k x t * deriv (deriv (fun y ↦ A y t)) x) +
        A x t * f (k x t) - δ * k x t) t) ∧
  (∀ x ∈ Icc 0 L, ∀ t ∈ Ioc 0 T,
    HasDerivAt (fun s ↦ A x s) (A x t * gA x (A x t)) t) ∧
  (∀ x ∈ Icc 0 L, k x 0 = k₀ x ∧ A x 0 = A₀ x) ∧
  (∀ t ∈ Ioc 0 T,
    deriv (fun y ↦ k y t) 0 = 0 ∧ deriv (fun y ↦ k y t) L = 0 ∧
    deriv (fun y ↦ A y t) 0 = 0 ∧ deriv (fun y ↦ A y t) L = 0)

/-- Definitional characterization of `IsSolowClassicalSolution1D`. -/
theorem isSolowClassicalSolution1D_def (L T χ δ : ℝ) (f : ℝ → ℝ) (gA : ℝ → ℝ → ℝ)
    (k₀ A₀ : ℝ → ℝ) (k A : ℝ → ℝ → ℝ) :
    IsSolowClassicalSolution1D L T χ δ f gA k₀ A₀ k A ↔
      (∀ x ∈ Ioo 0 L, ∀ t ∈ Ioc 0 T,
        HasDerivAt (fun s ↦ k x s)
          (deriv (deriv (fun y ↦ k y t)) x -
            χ * (deriv (fun y ↦ k y t) x * deriv (fun y ↦ A y t) x +
              k x t * deriv (deriv (fun y ↦ A y t)) x) +
            A x t * f (k x t) - δ * k x t) t) ∧
      (∀ x ∈ Icc 0 L, ∀ t ∈ Ioc 0 T,
        HasDerivAt (fun s ↦ A x s) (A x t * gA x (A x t)) t) ∧
      (∀ x ∈ Icc 0 L, k x 0 = k₀ x ∧ A x 0 = A₀ x) ∧
      (∀ t ∈ Ioc 0 T,
        deriv (fun y ↦ k y t) 0 = 0 ∧ deriv (fun y ↦ k y t) L = 0 ∧
        deriv (fun y ↦ A y t) 0 = 0 ∧ deriv (fun y ↦ A y t) L = 0) := by
  rw [IsSolowClassicalSolution1D]

/-- Classical solution predicate for the 2D parabolic-ODE Solow system on
`([0, L] × [0, L]) × [0, T]`. -/
def IsSolowClassicalSolution2D (L T χ δ : ℝ) (f : ℝ → ℝ)
    (gA : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)
    (k₀ A₀ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (k A : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) : Prop :=
  (∀ x ∈ squareInterior L, ∀ t ∈ Ioc 0 T,
    DifferentiableAt ℝ (fun y ↦ k y t) x ∧
    DifferentiableAt ℝ (partialX (fun y ↦ A y t)) x ∧
    DifferentiableAt ℝ (partialY (fun y ↦ A y t)) x ∧
    HasDerivAt (fun s ↦ k x s)
      (laplacian2D (fun y ↦ k y t) x -
        div2D (fun y ↦ (χ * k y t) • grad2D (fun z ↦ A z t) y) x +
        A x t * f (k x t) - δ * k x t) t) ∧
  (∀ x ∈ squareDomain L, ∀ t ∈ Ioc 0 T,
    HasDerivAt (fun s ↦ A x s) (A x t * gA x (A x t)) t) ∧
  (∀ x ∈ squareDomain L, k x 0 = k₀ x ∧ A x 0 = A₀ x) ∧
  (∀ t ∈ Ioc 0 T,
    HasHomogeneousNeumann2D (fun y ↦ k y t) L ∧
    HasHomogeneousNeumann2D (fun y ↦ A y t) L)

/-- Definitional characterization of `IsSolowClassicalSolution2D`. -/
theorem isSolowClassicalSolution2D_def (L T χ δ : ℝ) (f : ℝ → ℝ)
    (gA : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)
    (k₀ A₀ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (k A : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) :
    IsSolowClassicalSolution2D L T χ δ f gA k₀ A₀ k A ↔
      (∀ x ∈ squareInterior L, ∀ t ∈ Ioc 0 T,
        DifferentiableAt ℝ (fun y ↦ k y t) x ∧
        DifferentiableAt ℝ (partialX (fun y ↦ A y t)) x ∧
        DifferentiableAt ℝ (partialY (fun y ↦ A y t)) x ∧
        HasDerivAt (fun s ↦ k x s)
          (laplacian2D (fun y ↦ k y t) x -
            div2D (fun y ↦ (χ * k y t) • grad2D (fun z ↦ A z t) y) x +
            A x t * f (k x t) - δ * k x t) t) ∧
      (∀ x ∈ squareDomain L, ∀ t ∈ Ioc 0 T,
        HasDerivAt (fun s ↦ A x s) (A x t * gA x (A x t)) t) ∧
      (∀ x ∈ squareDomain L, k x 0 = k₀ x ∧ A x 0 = A₀ x) ∧
      (∀ t ∈ Ioc 0 T,
        HasHomogeneousNeumann2D (fun y ↦ k y t) L ∧
        HasHomogeneousNeumann2D (fun y ↦ A y t) L) := by
  rw [IsSolowClassicalSolution2D]

private lemma partialX_const (c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    partialX (fun _ ↦ c) x = 0 := by
  rw [partialX_def]
  simp

private lemma partialY_const (c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    partialY (fun _ ↦ c) x = 0 := by
  rw [partialY_def]
  simp

private lemma laplacian2D_const (c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    laplacian2D (fun _ ↦ c) x = 0 := by
  rw [laplacian2D_def, partialXX_def, partialYY_def]
  have hpX : partialX (fun _ : EuclideanSpace ℝ (Fin 2) ↦ c) = 0 :=
    funext (partialX_const c)
  have hpY : partialY (fun _ : EuclideanSpace ℝ (Fin 2) ↦ c) = 0 :=
    funext (partialY_const c)
  rw [hpX, hpY]
  simp

/-- Spatially uniform steady-state capital and constant technology witness showing non-vacuity of
`IsSolowClassicalSolution2D` for nonzero `k₀` and `A₀` satisfying `A₀ * f k₀ = δ * k₀`. -/
theorem isSolowClassicalSolution2D_const_equilibrium (L T χ δ k₀ A₀ : ℝ)
    (f : ℝ → ℝ) (hf : A₀ * f k₀ = δ * k₀) :
    IsSolowClassicalSolution2D L T χ δ f (fun _ _ ↦ 0) (fun _ ↦ k₀) (fun _ ↦ A₀)
      (fun _ _ ↦ k₀) (fun _ _ ↦ A₀) := by
  rw [isSolowClassicalSolution2D_def]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x _ t _
    refine ⟨differentiableAt_const k₀, ?_, ?_, ?_⟩
    · have hpX : partialX (fun _ : EuclideanSpace ℝ (Fin 2) ↦ A₀) = 0 :=
        funext (partialX_const A₀)
      rw [hpX]
      exact differentiableAt_const 0
    · have hpY : partialY (fun _ : EuclideanSpace ℝ (Fin 2) ↦ A₀) = 0 :=
        funext (partialY_const A₀)
      rw [hpY]
      exact differentiableAt_const 0
    · have hdiv0 : div2D (fun y ↦ (χ * k₀) • grad2D (fun _ ↦ A₀) y) x = 0 := by
        have hgrad : ∀ y, grad2D (fun _ : EuclideanSpace ℝ (Fin 2) ↦ A₀) y = 0 := by
          intro y
          rw [grad2D_def, partialX_const, partialY_const]
          simp
        simp only [hgrad, smul_zero]
        rw [div2D_def, partialX_def, partialY_def]
        simp
      rw [laplacian2D_const k₀ x, hdiv0]
      have hrhs : (0 : ℝ) - 0 + A₀ * f k₀ - δ * k₀ = 0 := by linarith
      rw [hrhs]
      exact hasDerivAt_const t k₀
  · intro x _ t _
    simpa using hasDerivAt_const t A₀
  · intro x _
    exact ⟨rfl, rfl⟩
  · intro t _
    exact ⟨⟨fun x _ _ ↦ partialX_const k₀ x, fun x _ _ ↦ partialY_const k₀ x⟩,
      ⟨fun x _ _ ↦ partialX_const A₀ x, fun x _ _ ↦ partialY_const A₀ x⟩⟩

/-- Time-evolving 2D classical solution witness with exponential technology growth
`A(x, t) = A₀ * exp (g₀ * t)`. -/
theorem isSolowClassicalSolution2D_exp_tech (L T χ δ A₀ g₀ : ℝ)
    (f : ℝ → ℝ) (hf0 : f 0 = 0) :
    IsSolowClassicalSolution2D L T χ δ f (fun _ _ ↦ g₀) (fun _ ↦ 0) (fun _ ↦ A₀)
      (fun _ _ ↦ 0) (fun _ t ↦ A₀ * Real.exp (g₀ * t)) := by
  rw [isSolowClassicalSolution2D_def]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x _ t _
    refine ⟨differentiableAt_const 0, ?_, ?_, ?_⟩
    · have h : partialX (fun _ : EuclideanSpace ℝ (Fin 2) ↦ A₀ * Real.exp (g₀ * t)) = 0 :=
        funext (partialX_const (A₀ * Real.exp (g₀ * t)))
      rw [h]; exact differentiableAt_const 0
    · have h : partialY (fun _ : EuclideanSpace ℝ (Fin 2) ↦ A₀ * Real.exp (g₀ * t)) = 0 :=
        funext (partialY_const (A₀ * Real.exp (g₀ * t)))
      rw [h]; exact differentiableAt_const 0
    · have hdiv : div2D (fun y ↦ (χ * 0) • grad2D (fun _ ↦ A₀ * Real.exp (g₀ * t)) y) x = 0 := by
        simp only [mul_zero, zero_smul]
        rw [div2D_def, partialX_def, partialY_def]
        simp
      rw [laplacian2D_const 0 x, hdiv, hf0]
      simp only [sub_zero, mul_zero, add_zero]
      exact hasDerivAt_const t 0
  · intro x _ t _
    have hgt : HasDerivAt (fun s ↦ g₀ * s) g₀ t := by
      simpa using (hasDerivAt_id t).const_mul g₀
    have hexp : HasDerivAt (fun s ↦ A₀ * Real.exp (g₀ * s))
        (A₀ * (Real.exp (g₀ * t) * g₀)) t :=
      (hgt.exp).const_mul A₀
    simpa [mul_assoc] using hexp
  · intro x _
    simp
  · intro t _
    refine ⟨⟨fun x _ _ ↦ partialX_const 0 x, fun x _ _ ↦ partialY_const 0 x⟩,
      ⟨fun x _ _ ↦ partialX_const _ x, fun x _ _ ↦ partialY_const _ x⟩⟩

end

end Papers.arxiv_2402_02197
