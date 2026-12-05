module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis Sanz, Rafael Bravo de la Parra, Marcos
   Marvá, Eva Sánchez, "Non-linear population discrete models with two time scales: re-scaling
   of part of the slow process", arXiv:2402.04803, https://arxiv.org/abs/2402.04803, DOI:
   https://doi.org/10.1186/s13662-019-2303-1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Logic.Equiv.Fin.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Three-Stage, Two-Patch Metapopulation Models and Reduced Quantities

Formalization of the demographic matrices, survival factorization, rescaled survival matrices,
slow- and fast-survival aggregated 3-stage systems (`\eqref{mod41a}` and `\eqref{mod42a}`),
inherent net reproduction numbers (`\eqref{r0s}` and `\eqref{pr3-2}`), and reproductive
synchrony coefficients (`\eqref{pr2-1}`, `\eqref{pr2-2}`, `\eqref{pr2-3}`, and `\eqref{pr3-3}`)
from Section 4 (`\label{sec4}`, lines 839–1360) of Sanz, Bravo de la Parra, Marvá, and Sánchez,
*Non-linear population discrete models with two time scales: re-scaling of part of the slow
process* (`arXiv:2402.04803v1`, DOI `10.1186/s13662-019-2303-1`).

## Main declarations

- `Papers.arxiv_2402_04803.ThreeStageTwoPatchRates`, `withDispersal`, `withCommonFecundity`:
  three-stage, two-patch parameter record and parameter updaters.
- `Papers.arxiv_2402_04803.localFecundity`, `localActivation`, `localMatrix`: local vital
  rates and isolated-patch `3 × 3` projection matrix `\eqref{pr3-1}`.
- `Papers.arxiv_2402_04803.demographyMatrix`, `rescaledDemographyMatrix`, `survivalMatrix`,
  `rescaledSurvivalMatrix`, `toFin6Matrix`, `demographyMatrix_eq_mul_survivalMatrix`,
  `rescaledSurvivalMatrix_pow`: 6D matrices `\mathbf{D}, \tilde{\mathbf{D}}, \mathbf{S},
  \mathbf{S}_k` on `Fin 3 × Fin 2` (with `finProdFinEquiv` bridge to `Fin 6`) and identities.
- `Papers.arxiv_2402_04803.sBar`, `bBar`, `h1Bar`, `h2Bar`, `sTilde`, `bTilde`, `h1Tilde`,
  `h2Tilde`, `h1BarDeriv0`, `h2BarDeriv0`, `h1TildeDeriv0`, `h2TildeDeriv0`,
  `hasDerivAt_h1Bar_zero`, `hasDerivAt_h2Bar_zero`, `hasDerivAt_h1Tilde_zero`,
  `hasDerivAt_h2Tilde_zero`: aggregated coefficients, density-dependence maps, bounds, and exact
  derivatives at `0`.
- `Papers.arxiv_2402_04803.reducedThreeStageMatrix`, `reducedThreeStageMap`,
  `slowReducedMatrix`, `slowReducedMap`, `fastReducedMatrix`, `fastReducedMap`: shared 3-stage
  projection matrix and reduced maps `\eqref{mod41a}` and `\eqref{mod42a}`.
- `Papers.arxiv_2402_04803.localR0`, `slowR0`, `fastR0`, `cBarW`, `cBarB`, `aBarPlus`,
  `aBarMinus`, `cTildeW`, `cTildeB`, `aTildePlus`, `aTildeMinus`, `localAMinus`: inherent net
  reproduction numbers and synchrony bifurcation coefficients with closed-form formulas.

## Source correspondence

Corresponds to `ADE2019.tex`, Section 4 (`\label{sec4}`,
lines 839–1360, equations `\eqref{mod41}`–`\eqref{pr3-3}`).

## Formalization Notes

None in the parameter definitions and reduced formulas formalized in this module. (The transition
graph figure labels at lines 932 and 937 print `1 - g^1 s_3^1` and `1 - g^2 s_3^2`, whereas every
displayed matrix formula at lines 954–955, 968–969, 1047, 1072, 1337, and 1450 uses
`(1 - g^\alpha) s_3^\alpha`, which is followed here.)
-/

public section

noncomputable section

namespace Papers.arxiv_2402_04803

open Matrix

/-! ### 1. Parameter record and updaters -/

/-- Demographic and equilibrium dispersal parameters for the three-stage (juvenile, active adult,
inactive adult), two-patch metapopulation of Section 4. Stages `0, 1, 2`
index juveniles, active adults, and inactive adults; patches `0, 1` index patches 1 and 2. -/
@[ext]
structure ThreeStageTwoPatchRates where
  /-- Stage- and patch-specific survival probabilities `s_i^\alpha \in (0, 1)`. -/
  s : Fin 3 → Fin 2 → ℝ
  /-- Positivity of survival probabilities. -/
  hs_pos : ∀ i α, 0 < s i α
  /-- Upper bound `< 1` for survival probabilities. -/
  hs_lt_one : ∀ i α, s i α < 1
  /-- Inherent adult per-capita fecundity rates `\phi^\alpha > 0`. -/
  phi : Fin 2 → ℝ
  /-- Positivity of inherent fecundity rates. -/
  hphi_pos : ∀ α, 0 < phi α
  /-- Density-dependence coefficients `c^\alpha > 0` in fecundity. -/
  c : Fin 2 → ℝ
  /-- Positivity of fecundity density-dependence coefficients. -/
  hc_pos : ∀ α, 0 < c α
  /-- Density-dependence coefficients `d^\alpha > 0` in activation from inactivity. -/
  d : Fin 2 → ℝ
  /-- Positivity of activation density-dependence coefficients. -/
  hd_pos : ∀ α, 0 < d α
  /-- Equilibrium dispersal distributions `v_i^\alpha \in (0, 1)` for each stage `i`. -/
  v : Fin 3 → Fin 2 → ℝ
  /-- Positivity of equilibrium dispersal proportions. -/
  hv_pos : ∀ i α, 0 < v i α
  /-- Normalization `v_i^1 + v_i^2 = 1` of equilibrium dispersal distributions. -/
  hv_sum : ∀ i, v i 0 + v i 1 = 1

namespace ThreeStageTwoPatchRates

variable (p : ThreeStageTwoPatchRates)

/-- Nonnegativity of survival probabilities `0 ≤ s_i^\alpha`. -/
theorem hs_nonneg (i : Fin 3) (α : Fin 2) : 0 ≤ p.s i α := (p.hs_pos i α).le

/-- Nonzero survival probabilities `s_i^\alpha ≠ 0`. -/
theorem hs_ne_zero (i : Fin 3) (α : Fin 2) : p.s i α ≠ 0 := (p.hs_pos i α).ne'

/-- Nonzero inherent fecundity rates `\phi^\alpha ≠ 0`. -/
theorem hphi_ne_zero (α : Fin 2) : p.phi α ≠ 0 := (p.hphi_pos α).ne'

/-- Nonnegativity of fecundity density-dependence coefficients `0 ≤ c^\alpha`. -/
theorem hc_nonneg (α : Fin 2) : 0 ≤ p.c α := (p.hc_pos α).le

/-- Nonnegativity of activation density-dependence coefficients `0 ≤ d^\alpha`. -/
theorem hd_nonneg (α : Fin 2) : 0 ≤ p.d α := (p.hd_pos α).le

/-- Nonnegativity of equilibrium dispersal proportions `0 ≤ v_i^\alpha`. -/
theorem hv_nonneg (i : Fin 3) (α : Fin 2) : 0 ≤ p.v i α := (p.hv_pos i α).le

/-- Upper bound `v_i^\alpha < 1` from positivity and `v_i^1 + v_i^2 = 1`. -/
theorem hv_lt_one (i : Fin 3) (α : Fin 2) : p.v i α < 1 := by
  fin_cases α
  · change p.v i 0 < 1; linarith [p.hv_pos i 1, p.hv_sum i]
  · change p.v i 1 < 1; linarith [p.hv_pos i 0, p.hv_sum i]

/-- Complement relation `v_i^2 = 1 - v_i^1`. -/
theorem hv_one_eq (i : Fin 3) : p.v i 1 = 1 - p.v i 0 := by linarith [p.hv_sum i]

/-- Complement relation `v_i^1 = 1 - v_i^2`. -/
theorem hv_zero_eq (i : Fin 3) : p.v i 0 = 1 - p.v i 1 := by linarith [p.hv_sum i]

end ThreeStageTwoPatchRates

/-- Replace the equilibrium dispersal proportions `(v₁¹, v₂¹, v₃¹)` of `p` while preserving
all demographic rates `s, phi, c, d`. -/
def withDispersal (p : ThreeStageTwoPatchRates) (v₁ v₂ v₃ : ℝ)
    (hv₁₀ : 0 < v₁) (hv₁₁ : v₁ < 1) (hv₂₀ : 0 < v₂) (hv₂₁ : v₂ < 1)
    (hv₃₀ : 0 < v₃) (hv₃₁ : v₃ < 1) : ThreeStageTwoPatchRates where
  s := p.s
  hs_pos := p.hs_pos
  hs_lt_one := p.hs_lt_one
  phi := p.phi
  hphi_pos := p.hphi_pos
  c := p.c
  hc_pos := p.hc_pos
  d := p.d
  hd_pos := p.hd_pos
  v
    | 0, 0 => v₁
    | 0, 1 => 1 - v₁
    | 1, 0 => v₂
    | 1, 1 => 1 - v₂
    | 2, 0 => v₃
    | 2, 1 => 1 - v₃
  hv_pos i α := by fin_cases i <;> fin_cases α <;> dsimp only <;> linarith
  hv_sum i := by fin_cases i <;> dsimp only <;> ring

section WithDispersalAPI

variable (p : ThreeStageTwoPatchRates) {v₁ v₂ v₃ : ℝ}
  (hv₁₀ : 0 < v₁) (hv₁₁ : v₁ < 1) (hv₂₀ : 0 < v₂) (hv₂₁ : v₂ < 1)
  (hv₃₀ : 0 < v₃) (hv₃₁ : v₃ < 1)

@[simp] theorem withDispersal_s :
    (withDispersal p v₁ v₂ v₃ hv₁₀ hv₁₁ hv₂₀ hv₂₁ hv₃₀ hv₃₁).s = p.s := by rfl

@[simp] theorem withDispersal_phi :
    (withDispersal p v₁ v₂ v₃ hv₁₀ hv₁₁ hv₂₀ hv₂₁ hv₃₀ hv₃₁).phi = p.phi := by rfl

@[simp] theorem withDispersal_c :
    (withDispersal p v₁ v₂ v₃ hv₁₀ hv₁₁ hv₂₀ hv₂₁ hv₃₀ hv₃₁).c = p.c := by rfl

@[simp] theorem withDispersal_d :
    (withDispersal p v₁ v₂ v₃ hv₁₀ hv₁₁ hv₂₀ hv₂₁ hv₃₀ hv₃₁).d = p.d := by rfl

@[simp] theorem withDispersal_v_zero_zero :
    (withDispersal p v₁ v₂ v₃ hv₁₀ hv₁₁ hv₂₀ hv₂₁ hv₃₀ hv₃₁).v 0 0 = v₁ := by rfl

@[simp] theorem withDispersal_v_zero_one :
    (withDispersal p v₁ v₂ v₃ hv₁₀ hv₁₁ hv₂₀ hv₂₁ hv₃₀ hv₃₁).v 0 1 = 1 - v₁ := by rfl

@[simp] theorem withDispersal_v_one_zero :
    (withDispersal p v₁ v₂ v₃ hv₁₀ hv₁₁ hv₂₀ hv₂₁ hv₃₀ hv₃₁).v 1 0 = v₂ := by rfl

@[simp] theorem withDispersal_v_one_one :
    (withDispersal p v₁ v₂ v₃ hv₁₀ hv₁₁ hv₂₀ hv₂₁ hv₃₀ hv₃₁).v 1 1 = 1 - v₂ := by rfl

@[simp] theorem withDispersal_v_two_zero :
    (withDispersal p v₁ v₂ v₃ hv₁₀ hv₁₁ hv₂₀ hv₂₁ hv₃₀ hv₃₁).v 2 0 = v₃ := by rfl

@[simp] theorem withDispersal_v_two_one :
    (withDispersal p v₁ v₂ v₃ hv₁₀ hv₁₁ hv₂₀ hv₂₁ hv₃₀ hv₃₁).v 2 1 = 1 - v₃ := by rfl

end WithDispersalAPI

/-- Replace both patch inherent fecundity rates `\phi^1, \phi^2` with a common value `\phi > 0`. -/
def withCommonFecundity (p : ThreeStageTwoPatchRates) (φ : ℝ) (hφ : 0 < φ) :
    ThreeStageTwoPatchRates where
  s := p.s
  hs_pos := p.hs_pos
  hs_lt_one := p.hs_lt_one
  phi := fun _ => φ
  hphi_pos := fun _ => hφ
  c := p.c
  hc_pos := p.hc_pos
  d := p.d
  hd_pos := p.hd_pos
  v := p.v
  hv_pos := p.hv_pos
  hv_sum := p.hv_sum

/-- Definitional characterization of `withCommonFecundity`. -/
theorem withCommonFecundity_def (p : ThreeStageTwoPatchRates) (φ : ℝ) (hφ : 0 < φ) :
    withCommonFecundity p φ hφ = { p with phi := fun _ => φ, hphi_pos := fun _ => hφ } := by rfl

section WithCommonFecundityAPI

variable (p : ThreeStageTwoPatchRates) (φ : ℝ) (hφ : 0 < φ)

@[simp] theorem withCommonFecundity_s : (withCommonFecundity p φ hφ).s = p.s := by rfl

@[simp] theorem withCommonFecundity_phi (α : Fin 2) :
    (withCommonFecundity p φ hφ).phi α = φ := by rfl

@[simp] theorem withCommonFecundity_c : (withCommonFecundity p φ hφ).c = p.c := by rfl

@[simp] theorem withCommonFecundity_d : (withCommonFecundity p φ hφ).d = p.d := by rfl

@[simp] theorem withCommonFecundity_v : (withCommonFecundity p φ hφ).v = p.v := by rfl

end WithCommonFecundityAPI

/-! ### 2. Local vital rates and 3D / 6D projection matrices -/

/-- Local per-capita fecundity `f^\alpha(x) = \phi^\alpha / (1 + c^\alpha x)` in patch `\alpha`. -/
def localFecundity (p : ThreeStageTwoPatchRates) (α : Fin 2) (x : ℝ) : ℝ :=
  p.phi α / (1 + p.c α * x)

/-- Definitional characterization of `localFecundity`. -/
theorem localFecundity_def (p : ThreeStageTwoPatchRates) (α : Fin 2) (x : ℝ) :
    localFecundity p α x = p.phi α / (1 + p.c α * x) := by rfl

@[simp] theorem localFecundity_zero (p : ThreeStageTwoPatchRates) (α : Fin 2) :
    localFecundity p α 0 = p.phi α := by simp [localFecundity_def]

/-- Local fecundity is strictly positive for `x ≥ 0`. -/
theorem localFecundity_pos (p : ThreeStageTwoPatchRates) (α : Fin 2) {x : ℝ} (hx : 0 ≤ x) :
    0 < localFecundity p α x := by
  rw [localFecundity_def]
  exact div_pos (p.hphi_pos α) (by nlinarith [p.hc_pos α])

/-- Local activation fraction `g^\alpha(x) = 1 / (1 + d^\alpha x)` from inactive to active
adults in patch `\alpha`. -/
def localActivation (p : ThreeStageTwoPatchRates) (α : Fin 2) (x : ℝ) : ℝ :=
  1 / (1 + p.d α * x)

/-- Definitional characterization of `localActivation`. -/
theorem localActivation_def (p : ThreeStageTwoPatchRates) (α : Fin 2) (x : ℝ) :
    localActivation p α x = 1 / (1 + p.d α * x) := by rfl

@[simp] theorem localActivation_zero (p : ThreeStageTwoPatchRates) (α : Fin 2) :
    localActivation p α 0 = 1 := by simp [localActivation_def]

/-- Local activation fraction is strictly positive for `x ≥ 0`. -/
theorem localActivation_pos (p : ThreeStageTwoPatchRates) (α : Fin 2) {x : ℝ} (hx : 0 ≤ x) :
    0 < localActivation p α x := by
  rw [localActivation_def]
  exact div_pos one_pos (by nlinarith [p.hd_pos α])

/-- Local activation fraction is bounded above by `1` for `x ≥ 0`. -/
theorem localActivation_le_one (p : ThreeStageTwoPatchRates) (α : Fin 2) {x : ℝ} (hx : 0 ≤ x) :
    localActivation p α x ≤ 1 := by
  rw [localActivation_def, div_le_one (by nlinarith [p.hd_pos α])]
  nlinarith [p.hd_pos α]

/-- Local `3 × 3` projection matrix `\mathbf{D}^\alpha(y)` (`\eqref{pr3-1}`) for isolated patch
`\alpha`, evaluated at active adult density `y 1`. -/
def localMatrix (p : ThreeStageTwoPatchRates) (α : Fin 2) (y : Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j =>
    match i, j with
    | 0, 1 => p.s 1 α * localFecundity p α (y 1)
    | 1, 0 => p.s 0 α
    | 1, 2 => p.s 2 α * localActivation p α (y 1)
    | 2, 1 => p.s 1 α
    | 2, 2 => p.s 2 α * (1 - localActivation p α (y 1))
    | _, _ => 0

/-- Definitional characterization of `localMatrix`. -/
theorem localMatrix_def (p : ThreeStageTwoPatchRates) (α : Fin 2) (y : Fin 3 → ℝ) :
    localMatrix p α y = Matrix.of fun i j =>
      match i, j with
      | 0, 1 => p.s 1 α * localFecundity p α (y 1)
      | 1, 0 => p.s 0 α
      | 1, 2 => p.s 2 α * localActivation p α (y 1)
      | 2, 1 => p.s 1 α
      | 2, 2 => p.s 2 α * (1 - localActivation p α (y 1))
      | _, _ => 0 := by rfl

@[simp] theorem localMatrix_apply (p : ThreeStageTwoPatchRates) (α : Fin 2) (y : Fin 3 → ℝ)
    (i j : Fin 3) :
    localMatrix p α y i j =
      match i, j with
      | 0, 1 => p.s 1 α * localFecundity p α (y 1)
      | 1, 0 => p.s 0 α
      | 1, 2 => p.s 2 α * localActivation p α (y 1)
      | 2, 1 => p.s 1 α
      | 2, 2 => p.s 2 α * (1 - localActivation p α (y 1))
      | _, _ => 0 := by rfl

/-- Full `6 × 6` demographic projection matrix `\mathbf{D}(X)` on `Fin 3 × Fin 2`
(corresponding to `(x_1^1, x_1^2, x_2^1, x_2^2, x_3^1, x_3^2)` via `finProdFinEquiv`). -/
def demographyMatrix (p : ThreeStageTwoPatchRates) (X : Fin 3 × Fin 2 → ℝ) :
    Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) ℝ :=
  Matrix.of fun a b =>
    if a.2 = b.2 then
      match a.1, b.1 with
      | 0, 1 => localFecundity p a.2 (X (1, a.2)) * p.s 1 a.2
      | 1, 0 => p.s 0 a.2
      | 1, 2 => localActivation p a.2 (X (1, a.2)) * p.s 2 a.2
      | 2, 1 => p.s 1 a.2
      | 2, 2 => (1 - localActivation p a.2 (X (1, a.2))) * p.s 2 a.2
      | _, _ => 0
    else 0

/-- Definitional characterization of `demographyMatrix`. -/
theorem demographyMatrix_def (p : ThreeStageTwoPatchRates) (X : Fin 3 × Fin 2 → ℝ) :
    demographyMatrix p X = Matrix.of fun a b =>
      if a.2 = b.2 then
        match a.1, b.1 with
        | 0, 1 => localFecundity p a.2 (X (1, a.2)) * p.s 1 a.2
        | 1, 0 => p.s 0 a.2
        | 1, 2 => localActivation p a.2 (X (1, a.2)) * p.s 2 a.2
        | 2, 1 => p.s 1 a.2
        | 2, 2 => (1 - localActivation p a.2 (X (1, a.2))) * p.s 2 a.2
        | _, _ => 0
      else 0 := by rfl

@[simp] theorem demographyMatrix_apply (p : ThreeStageTwoPatchRates) (X : Fin 3 × Fin 2 → ℝ)
    (a b : Fin 3 × Fin 2) :
    demographyMatrix p X a b =
      if a.2 = b.2 then
        match a.1, b.1 with
        | 0, 1 => localFecundity p a.2 (X (1, a.2)) * p.s 1 a.2
        | 1, 0 => p.s 0 a.2
        | 1, 2 => localActivation p a.2 (X (1, a.2)) * p.s 2 a.2
        | 2, 1 => p.s 1 a.2
        | 2, 2 => (1 - localActivation p a.2 (X (1, a.2))) * p.s 2 a.2
        | _, _ => 0
      else 0 := by rfl

/-- Rescaled demographic matrix `\tilde{\mathbf{D}}(X)` obtained by factoring out survival
probabilities `\mathbf{S}` from `\mathbf{D}(X)`. -/
def rescaledDemographyMatrix (p : ThreeStageTwoPatchRates) (X : Fin 3 × Fin 2 → ℝ) :
    Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) ℝ :=
  Matrix.of fun a b =>
    if a.2 = b.2 then
      match a.1, b.1 with
      | 0, 1 => localFecundity p a.2 (X (1, a.2))
      | 1, 0 => 1
      | 1, 2 => localActivation p a.2 (X (1, a.2))
      | 2, 1 => 1
      | 2, 2 => 1 - localActivation p a.2 (X (1, a.2))
      | _, _ => 0
    else 0

/-- Definitional characterization of `rescaledDemographyMatrix`. -/
theorem rescaledDemographyMatrix_def (p : ThreeStageTwoPatchRates) (X : Fin 3 × Fin 2 → ℝ) :
    rescaledDemographyMatrix p X = Matrix.of fun a b =>
      if a.2 = b.2 then
        match a.1, b.1 with
        | 0, 1 => localFecundity p a.2 (X (1, a.2))
        | 1, 0 => 1
        | 1, 2 => localActivation p a.2 (X (1, a.2))
        | 2, 1 => 1
        | 2, 2 => 1 - localActivation p a.2 (X (1, a.2))
        | _, _ => 0
      else 0 := by rfl

@[simp] theorem rescaledDemographyMatrix_apply (p : ThreeStageTwoPatchRates)
    (X : Fin 3 × Fin 2 → ℝ) (a b : Fin 3 × Fin 2) :
    rescaledDemographyMatrix p X a b =
      if a.2 = b.2 then
        match a.1, b.1 with
        | 0, 1 => localFecundity p a.2 (X (1, a.2))
        | 1, 0 => 1
        | 1, 2 => localActivation p a.2 (X (1, a.2))
        | 2, 1 => 1
        | 2, 2 => 1 - localActivation p a.2 (X (1, a.2))
        | _, _ => 0
      else 0 := by rfl

/-- Diagonal survival matrix `\mathbf{S} = \mathrm{diag}(s_1^1, s_1^2, s_2^1, s_2^2, s_3^1,
s_3^2)`. -/
def survivalMatrix (p : ThreeStageTwoPatchRates) :
    Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) ℝ :=
  Matrix.diagonal fun x => p.s x.1 x.2

/-- Definitional characterization of `survivalMatrix`. -/
theorem survivalMatrix_def (p : ThreeStageTwoPatchRates) :
    survivalMatrix p = Matrix.diagonal fun x => p.s x.1 x.2 := by rfl

@[simp] theorem survivalMatrix_apply (p : ThreeStageTwoPatchRates) (a b : Fin 3 × Fin 2) :
    survivalMatrix p a b = if a = b then p.s a.1 a.2 else 0 := by
  simp [survivalMatrix_def, Matrix.diagonal_apply]

/-- Fast-timescale rescaled diagonal survival matrix
`\mathbf{S}_k = \mathrm{diag}((s_1^1)^{1/k}, (s_1^2)^{1/k}, \dots, (s_3^2)^{1/k})`. -/
def rescaledSurvivalMatrix (p : ThreeStageTwoPatchRates) (k : ℕ) :
    Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) ℝ :=
  Matrix.diagonal fun x => (p.s x.1 x.2) ^ ((1 : ℝ) / (k : ℝ))

/-- Definitional characterization of `rescaledSurvivalMatrix`. -/
theorem rescaledSurvivalMatrix_def (p : ThreeStageTwoPatchRates) (k : ℕ) :
    rescaledSurvivalMatrix p k = Matrix.diagonal fun x => (p.s x.1 x.2) ^ ((1 : ℝ) / (k : ℝ)) :=
  by rfl

@[simp] theorem rescaledSurvivalMatrix_apply (p : ThreeStageTwoPatchRates) (k : ℕ)
    (a b : Fin 3 × Fin 2) :
    rescaledSurvivalMatrix p k a b =
      if a = b then (p.s a.1 a.2) ^ ((1 : ℝ) / (k : ℝ)) else 0 := by
  simp [rescaledSurvivalMatrix_def, Matrix.diagonal_apply]

/-- Reindex a `Fin 3 × Fin 2` matrix to `Fin 6` along `finProdFinEquiv`, matching the state
vector ordering `X = (x_1^1, x_1^2, x_2^1, x_2^2, x_3^1, x_3^2)^T`. -/
def toFin6Matrix (M : Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  M.reindex finProdFinEquiv finProdFinEquiv

/-- Definitional characterization of `toFin6Matrix`. -/
theorem toFin6Matrix_def (M : Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) ℝ) :
    toFin6Matrix M = M.reindex finProdFinEquiv finProdFinEquiv := by rfl

@[simp] theorem toFin6Matrix_apply (M : Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) ℝ) (u w : Fin 6) :
    toFin6Matrix M u w = M (finProdFinEquiv.symm u) (finProdFinEquiv.symm w) := by rfl

/-- Survival factorization `\mathbf{D}(X) = \tilde{\mathbf{D}}(X) \mathbf{S}`. -/
theorem demographyMatrix_eq_mul_survivalMatrix (p : ThreeStageTwoPatchRates)
    (X : Fin 3 × Fin 2 → ℝ) :
    demographyMatrix p X = rescaledDemographyMatrix p X * survivalMatrix p := by
  ext a b
  rw [survivalMatrix_def, Matrix.mul_diagonal, demographyMatrix_apply,
    rescaledDemographyMatrix_apply]
  rcases a with ⟨i, α⟩
  rcases b with ⟨j, β⟩
  dsimp only
  by_cases hαβ : α = β
  · subst hαβ
    fin_cases i <;> fin_cases j <;> simp
  · simp [hαβ]

/-- Fast-timescale power identity `\mathbf{S}_k^k = \mathbf{S}` for `k > 0`. -/
theorem rescaledSurvivalMatrix_pow (p : ThreeStageTwoPatchRates) (k : ℕ) (hk : 0 < k) :
    rescaledSurvivalMatrix p k ^ k = survivalMatrix p := by
  rw [rescaledSurvivalMatrix_def, survivalMatrix_def, Matrix.diagonal_pow]
  ext a b
  simp only [Matrix.diagonal_apply, Pi.pow_apply]
  split_ifs with hab
  · have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
    rw [← Real.rpow_natCast, ← Real.rpow_mul (p.hs_nonneg a.1 a.2), one_div_mul_cancel hk0,
      Real.rpow_one]
  · rfl

/-! ### 3. Reduced parameters and density-dependence functions -/

/-- Aggregated slow-scale survival rate `\bar{s}_i = s_i^1 v_i^1 + s_i^2 v_i^2`. -/
def sBar (p : ThreeStageTwoPatchRates) (i : Fin 3) : ℝ :=
  p.s i 0 * p.v i 0 + p.s i 1 * p.v i 1

/-- Definitional characterization of `sBar`. -/
theorem sBar_def (p : ThreeStageTwoPatchRates) (i : Fin 3) :
    sBar p i = p.s i 0 * p.v i 0 + p.s i 1 * p.v i 1 := by rfl

theorem sBar_pos (p : ThreeStageTwoPatchRates) (i : Fin 3) : 0 < sBar p i := by
  rw [sBar_def]
  exact add_pos (mul_pos (p.hs_pos i 0) (p.hv_pos i 0)) (mul_pos (p.hs_pos i 1) (p.hv_pos i 1))

theorem sBar_lt_one (p : ThreeStageTwoPatchRates) (i : Fin 3) : sBar p i < 1 := by
  rw [sBar_def]
  nlinarith [p.hs_lt_one i 0, p.hs_lt_one i 1, p.hv_pos i 0, p.hv_pos i 1, p.hv_sum i]

@[simp] theorem sBar_withCommonFecundity (p : ThreeStageTwoPatchRates) (φ : ℝ) (hφ : 0 < φ)
    (i : Fin 3) : sBar (withCommonFecundity p φ hφ) i = sBar p i := by simp [sBar_def]

/-- Aggregated slow-scale fecundity coefficient
`\bar{b} = \phi^1 s_2^1 v_2^1 + \phi^2 s_2^2 v_2^2`. -/
def bBar (p : ThreeStageTwoPatchRates) : ℝ :=
  p.phi 0 * p.s 1 0 * p.v 1 0 + p.phi 1 * p.s 1 1 * p.v 1 1

/-- Definitional characterization of `bBar`. -/
theorem bBar_def (p : ThreeStageTwoPatchRates) :
    bBar p = p.phi 0 * p.s 1 0 * p.v 1 0 + p.phi 1 * p.s 1 1 * p.v 1 1 := by rfl

theorem bBar_pos (p : ThreeStageTwoPatchRates) : 0 < bBar p := by
  rw [bBar_def]
  exact add_pos (mul_pos (mul_pos (p.hphi_pos 0) (p.hs_pos 1 0)) (p.hv_pos 1 0))
    (mul_pos (mul_pos (p.hphi_pos 1) (p.hs_pos 1 1)) (p.hv_pos 1 1))

@[simp] theorem bBar_withCommonFecundity (p : ThreeStageTwoPatchRates) (φ : ℝ) (hφ : 0 < φ) :
    bBar (withCommonFecundity p φ hφ) = φ * sBar p 1 := by
  simp only [bBar_def, sBar_def, withCommonFecundity_phi, withCommonFecundity_s,
    withCommonFecundity_v]
  ring

/-- Slow-scale reduced fecundity density-dependence function `\bar{h}_1(y_2)`. -/
def h1Bar (p : ThreeStageTwoPatchRates) (y₂ : ℝ) : ℝ :=
  p.phi 0 * p.s 1 0 * p.v 1 0 / bBar p / (1 + p.c 0 * p.v 1 0 * y₂) +
    p.phi 1 * p.s 1 1 * p.v 1 1 / bBar p / (1 + p.c 1 * p.v 1 1 * y₂)

/-- Definitional characterization of `h1Bar`. -/
theorem h1Bar_def (p : ThreeStageTwoPatchRates) (y₂ : ℝ) :
    h1Bar p y₂ =
      p.phi 0 * p.s 1 0 * p.v 1 0 / bBar p / (1 + p.c 0 * p.v 1 0 * y₂) +
        p.phi 1 * p.s 1 1 * p.v 1 1 / bBar p / (1 + p.c 1 * p.v 1 1 * y₂) := by rfl

@[simp] theorem h1Bar_zero (p : ThreeStageTwoPatchRates) : h1Bar p 0 = 1 := by
  have hb : bBar p ≠ 0 := (bBar_pos p).ne'
  rw [h1Bar_def]
  simp only [mul_zero, add_zero, div_one]
  rw [← add_div, ← bBar_def, div_self hb]

/-- Slow-scale reduced activation density-dependence function `\bar{h}_2(y_2)`. -/
def h2Bar (p : ThreeStageTwoPatchRates) (y₂ : ℝ) : ℝ :=
  p.s 2 0 * p.v 2 0 / sBar p 2 / (1 + p.d 0 * p.v 1 0 * y₂) +
    p.s 2 1 * p.v 2 1 / sBar p 2 / (1 + p.d 1 * p.v 1 1 * y₂)

/-- Definitional characterization of `h2Bar`. -/
theorem h2Bar_def (p : ThreeStageTwoPatchRates) (y₂ : ℝ) :
    h2Bar p y₂ =
      p.s 2 0 * p.v 2 0 / sBar p 2 / (1 + p.d 0 * p.v 1 0 * y₂) +
        p.s 2 1 * p.v 2 1 / sBar p 2 / (1 + p.d 1 * p.v 1 1 * y₂) := by rfl

@[simp] theorem h2Bar_zero (p : ThreeStageTwoPatchRates) : h2Bar p 0 = 1 := by
  have hs : sBar p 2 ≠ 0 := (sBar_pos p 2).ne'
  rw [h2Bar_def]
  simp only [mul_zero, add_zero, div_one]
  rw [← add_div, ← sBar_def, div_self hs]

/-- Aggregated fast-scale survival rate `\tilde{s}_i = (s_i^1)^{v_i^1} (s_i^2)^{v_i^2}`. -/
def sTilde (p : ThreeStageTwoPatchRates) (i : Fin 3) : ℝ :=
  p.s i 0 ^ p.v i 0 * p.s i 1 ^ p.v i 1

/-- Definitional characterization of `sTilde`. -/
theorem sTilde_def (p : ThreeStageTwoPatchRates) (i : Fin 3) :
    sTilde p i = p.s i 0 ^ p.v i 0 * p.s i 1 ^ p.v i 1 := by rfl

theorem sTilde_pos (p : ThreeStageTwoPatchRates) (i : Fin 3) : 0 < sTilde p i := by
  rw [sTilde_def]
  exact mul_pos (Real.rpow_pos_of_pos (p.hs_pos i 0) _) (Real.rpow_pos_of_pos (p.hs_pos i 1) _)

theorem sTilde_lt_one (p : ThreeStageTwoPatchRates) (i : Fin 3) : sTilde p i < 1 := by
  rw [sTilde_def]
  have h0 : p.s i 0 ^ p.v i 0 < 1 :=
    Real.rpow_lt_one (p.hs_nonneg i 0) (p.hs_lt_one i 0) (p.hv_pos i 0)
  have h1 : p.s i 1 ^ p.v i 1 < 1 :=
    Real.rpow_lt_one (p.hs_nonneg i 1) (p.hs_lt_one i 1) (p.hv_pos i 1)
  have h0pos : 0 < p.s i 0 ^ p.v i 0 := Real.rpow_pos_of_pos (p.hs_pos i 0) _
  nlinarith

@[simp] theorem sTilde_withCommonFecundity (p : ThreeStageTwoPatchRates) (φ : ℝ) (hφ : 0 < φ)
    (i : Fin 3) : sTilde (withCommonFecundity p φ hφ) i = sTilde p i := by simp [sTilde_def]

/-- Aggregated fast-scale fecundity coefficient
`\tilde{b} = \tilde{s}_2 (\phi^1 v_2^1 + \phi^2 v_2^2)`. -/
def bTilde (p : ThreeStageTwoPatchRates) : ℝ :=
  sTilde p 1 * (p.phi 0 * p.v 1 0 + p.phi 1 * p.v 1 1)

/-- Definitional characterization of `bTilde`. -/
theorem bTilde_def (p : ThreeStageTwoPatchRates) :
    bTilde p = sTilde p 1 * (p.phi 0 * p.v 1 0 + p.phi 1 * p.v 1 1) := by rfl

theorem bTilde_pos (p : ThreeStageTwoPatchRates) : 0 < bTilde p := by
  rw [bTilde_def]
  exact mul_pos (sTilde_pos p 1)
    (add_pos (mul_pos (p.hphi_pos 0) (p.hv_pos 1 0)) (mul_pos (p.hphi_pos 1) (p.hv_pos 1 1)))

@[simp] theorem bTilde_withCommonFecundity (p : ThreeStageTwoPatchRates) (φ : ℝ) (hφ : 0 < φ) :
    bTilde (withCommonFecundity p φ hφ) = φ * sTilde p 1 := by
  simp only [bTilde_def, sTilde_withCommonFecundity, withCommonFecundity_phi,
    withCommonFecundity_v]
  have hsum : φ * p.v 1 0 + φ * p.v 1 1 = φ := by linear_combination φ * p.hv_sum 1
  rw [hsum, mul_comm]

/-- Fast-scale reduced fecundity density-dependence function `\tilde{h}_1(y_2)`. -/
def h1Tilde (p : ThreeStageTwoPatchRates) (y₂ : ℝ) : ℝ :=
  p.phi 0 * sTilde p 1 * p.v 1 0 / bTilde p / (1 + p.c 0 * sTilde p 1 * p.v 1 0 * y₂) +
    p.phi 1 * sTilde p 1 * p.v 1 1 / bTilde p / (1 + p.c 1 * sTilde p 1 * p.v 1 1 * y₂)

/-- Definitional characterization of `h1Tilde`. -/
theorem h1Tilde_def (p : ThreeStageTwoPatchRates) (y₂ : ℝ) :
    h1Tilde p y₂ =
      p.phi 0 * sTilde p 1 * p.v 1 0 / bTilde p / (1 + p.c 0 * sTilde p 1 * p.v 1 0 * y₂) +
        p.phi 1 * sTilde p 1 * p.v 1 1 / bTilde p / (1 + p.c 1 * sTilde p 1 * p.v 1 1 * y₂) :=
  by rfl

@[simp] theorem h1Tilde_zero (p : ThreeStageTwoPatchRates) : h1Tilde p 0 = 1 := by
  have hb : bTilde p ≠ 0 := (bTilde_pos p).ne'
  rw [h1Tilde_def]
  simp only [mul_zero, add_zero, div_one]
  rw [← add_div, bTilde_def]
  have hnum :
      p.phi 0 * sTilde p 1 * p.v 1 0 + p.phi 1 * sTilde p 1 * p.v 1 1 =
        sTilde p 1 * (p.phi 0 * p.v 1 0 + p.phi 1 * p.v 1 1) := by ring
  rw [hnum, ← bTilde_def, div_self hb]

/-- Fast-scale reduced activation density-dependence function `\tilde{h}_2(y_2)`. -/
def h2Tilde (p : ThreeStageTwoPatchRates) (y₂ : ℝ) : ℝ :=
  p.v 2 0 / (1 + p.d 0 * sTilde p 1 * p.v 1 0 * y₂) +
    p.v 2 1 / (1 + p.d 1 * sTilde p 1 * p.v 1 1 * y₂)

/-- Definitional characterization of `h2Tilde`. -/
theorem h2Tilde_def (p : ThreeStageTwoPatchRates) (y₂ : ℝ) :
    h2Tilde p y₂ =
      p.v 2 0 / (1 + p.d 0 * sTilde p 1 * p.v 1 0 * y₂) +
        p.v 2 1 / (1 + p.d 1 * sTilde p 1 * p.v 1 1 * y₂) := by rfl

@[simp] theorem h2Tilde_zero (p : ThreeStageTwoPatchRates) : h2Tilde p 0 = 1 := by
  rw [h2Tilde_def]
  simp only [mul_zero, add_zero, div_one]
  exact p.hv_sum 2

/-! ### 4. Exact derivatives at `0` for `h1Bar`, `h2Bar`, `h1Tilde`, `h2Tilde` -/

private lemma hasDerivAt_const_div_one_add_mul (A B : ℝ) :
    HasDerivAt (fun y : ℝ => A / (1 + B * y)) (-(A * B)) 0 := by
  have hlin : HasDerivAt (fun y : ℝ => 1 + B * y) B 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add ((hasDerivAt_id (0 : ℝ)).const_mul B)
  have h := (hasDerivAt_const (0 : ℝ) A).fun_div hlin (by norm_num)
  simpa using h

private lemma hasDerivAt_sum_inv_linear (A₀ B₀ A₁ B₁ : ℝ) :
    HasDerivAt (fun y : ℝ => A₀ / (1 + B₀ * y) + A₁ / (1 + B₁ * y))
      (-(A₀ * B₀ + A₁ * B₁)) 0 := by
  convert (hasDerivAt_const_div_one_add_mul A₀ B₀).fun_add
    (hasDerivAt_const_div_one_add_mul A₁ B₁) using 1
  ring

/-- Closed-form derivative `\bar{h}_1'(0)` at `y_2 = 0`. -/
def h1BarDeriv0 (p : ThreeStageTwoPatchRates) : ℝ :=
  -(p.phi 0 * p.s 1 0 * p.c 0 * p.v 1 0 ^ 2 + p.phi 1 * p.s 1 1 * p.c 1 * p.v 1 1 ^ 2) / bBar p

/-- Definitional characterization of `h1BarDeriv0`. -/
theorem h1BarDeriv0_def (p : ThreeStageTwoPatchRates) :
    h1BarDeriv0 p =
      -(p.phi 0 * p.s 1 0 * p.c 0 * p.v 1 0 ^ 2 + p.phi 1 * p.s 1 1 * p.c 1 * p.v 1 1 ^ 2) /
        bBar p := by rfl

theorem h1BarDeriv0_neg (p : ThreeStageTwoPatchRates) : h1BarDeriv0 p < 0 := by
  rw [h1BarDeriv0_def]
  refine div_neg_of_neg_of_pos ?_ (bBar_pos p)
  have ht0 : 0 < p.phi 0 * p.s 1 0 * p.c 0 * p.v 1 0 ^ 2 :=
    mul_pos (mul_pos (mul_pos (p.hphi_pos 0) (p.hs_pos 1 0)) (p.hc_pos 0))
      (sq_pos_of_pos (p.hv_pos 1 0))
  have ht1 : 0 < p.phi 1 * p.s 1 1 * p.c 1 * p.v 1 1 ^ 2 :=
    mul_pos (mul_pos (mul_pos (p.hphi_pos 1) (p.hs_pos 1 1)) (p.hc_pos 1))
      (sq_pos_of_pos (p.hv_pos 1 1))
  linarith

/-- Exact `HasDerivAt` for `\bar{h}_1` at `0`. -/
theorem hasDerivAt_h1Bar_zero (p : ThreeStageTwoPatchRates) :
    HasDerivAt (h1Bar p) (h1BarDeriv0 p) 0 := by
  have hfun : h1Bar p = fun y₂ =>
      (p.phi 0 * p.s 1 0 * p.v 1 0 / bBar p) / (1 + (p.c 0 * p.v 1 0) * y₂) +
      (p.phi 1 * p.s 1 1 * p.v 1 1 / bBar p) / (1 + (p.c 1 * p.v 1 1) * y₂) := by
    ext y₂; rw [h1Bar_def]
  rw [hfun]
  convert hasDerivAt_sum_inv_linear (p.phi 0 * p.s 1 0 * p.v 1 0 / bBar p) (p.c 0 * p.v 1 0)
    (p.phi 1 * p.s 1 1 * p.v 1 1 / bBar p) (p.c 1 * p.v 1 1) using 1
  rw [h1BarDeriv0_def]; ring

theorem deriv_h1Bar_zero (p : ThreeStageTwoPatchRates) :
    deriv (h1Bar p) 0 = h1BarDeriv0 p := (hasDerivAt_h1Bar_zero p).deriv

/-- Closed-form derivative `\bar{h}_2'(0)` at `y_2 = 0`. -/
def h2BarDeriv0 (p : ThreeStageTwoPatchRates) : ℝ :=
  -(p.s 2 0 * p.v 2 0 * p.d 0 * p.v 1 0 + p.s 2 1 * p.v 2 1 * p.d 1 * p.v 1 1) / sBar p 2

/-- Definitional characterization of `h2BarDeriv0`. -/
theorem h2BarDeriv0_def (p : ThreeStageTwoPatchRates) :
    h2BarDeriv0 p =
      -(p.s 2 0 * p.v 2 0 * p.d 0 * p.v 1 0 + p.s 2 1 * p.v 2 1 * p.d 1 * p.v 1 1) /
        sBar p 2 := by rfl

theorem h2BarDeriv0_neg (p : ThreeStageTwoPatchRates) : h2BarDeriv0 p < 0 := by
  rw [h2BarDeriv0_def]
  refine div_neg_of_neg_of_pos ?_ (sBar_pos p 2)
  have ht0 : 0 < p.s 2 0 * p.v 2 0 * p.d 0 * p.v 1 0 :=
    mul_pos (mul_pos (mul_pos (p.hs_pos 2 0) (p.hv_pos 2 0)) (p.hd_pos 0)) (p.hv_pos 1 0)
  have ht1 : 0 < p.s 2 1 * p.v 2 1 * p.d 1 * p.v 1 1 :=
    mul_pos (mul_pos (mul_pos (p.hs_pos 2 1) (p.hv_pos 2 1)) (p.hd_pos 1)) (p.hv_pos 1 1)
  linarith

/-- Exact `HasDerivAt` for `\bar{h}_2` at `0`. -/
theorem hasDerivAt_h2Bar_zero (p : ThreeStageTwoPatchRates) :
    HasDerivAt (h2Bar p) (h2BarDeriv0 p) 0 := by
  have hfun : h2Bar p = fun y₂ =>
      (p.s 2 0 * p.v 2 0 / sBar p 2) / (1 + (p.d 0 * p.v 1 0) * y₂) +
      (p.s 2 1 * p.v 2 1 / sBar p 2) / (1 + (p.d 1 * p.v 1 1) * y₂) := by
    ext y₂; rw [h2Bar_def]
  rw [hfun]
  convert hasDerivAt_sum_inv_linear (p.s 2 0 * p.v 2 0 / sBar p 2) (p.d 0 * p.v 1 0)
    (p.s 2 1 * p.v 2 1 / sBar p 2) (p.d 1 * p.v 1 1) using 1
  rw [h2BarDeriv0_def]; ring

theorem deriv_h2Bar_zero (p : ThreeStageTwoPatchRates) :
    deriv (h2Bar p) 0 = h2BarDeriv0 p := (hasDerivAt_h2Bar_zero p).deriv

/-- Closed-form derivative `\tilde{h}_1'(0)` at `y_2 = 0`. -/
def h1TildeDeriv0 (p : ThreeStageTwoPatchRates) : ℝ :=
  -(p.phi 0 * sTilde p 1 ^ 2 * p.c 0 * p.v 1 0 ^ 2 +
    p.phi 1 * sTilde p 1 ^ 2 * p.c 1 * p.v 1 1 ^ 2) / bTilde p

/-- Definitional characterization of `h1TildeDeriv0`. -/
theorem h1TildeDeriv0_def (p : ThreeStageTwoPatchRates) :
    h1TildeDeriv0 p =
      -(p.phi 0 * sTilde p 1 ^ 2 * p.c 0 * p.v 1 0 ^ 2 +
        p.phi 1 * sTilde p 1 ^ 2 * p.c 1 * p.v 1 1 ^ 2) / bTilde p := by rfl

theorem h1TildeDeriv0_neg (p : ThreeStageTwoPatchRates) : h1TildeDeriv0 p < 0 := by
  rw [h1TildeDeriv0_def]
  refine div_neg_of_neg_of_pos ?_ (bTilde_pos p)
  have hs2 : 0 < sTilde p 1 ^ 2 := sq_pos_of_pos (sTilde_pos p 1)
  have ht0 : 0 < p.phi 0 * sTilde p 1 ^ 2 * p.c 0 * p.v 1 0 ^ 2 :=
    mul_pos (mul_pos (mul_pos (p.hphi_pos 0) hs2) (p.hc_pos 0)) (sq_pos_of_pos (p.hv_pos 1 0))
  have ht1 : 0 < p.phi 1 * sTilde p 1 ^ 2 * p.c 1 * p.v 1 1 ^ 2 :=
    mul_pos (mul_pos (mul_pos (p.hphi_pos 1) hs2) (p.hc_pos 1)) (sq_pos_of_pos (p.hv_pos 1 1))
  linarith

/-- Exact `HasDerivAt` for `\tilde{h}_1` at `0`. -/
theorem hasDerivAt_h1Tilde_zero (p : ThreeStageTwoPatchRates) :
    HasDerivAt (h1Tilde p) (h1TildeDeriv0 p) 0 := by
  have hfun : h1Tilde p = fun y₂ =>
      (p.phi 0 * sTilde p 1 * p.v 1 0 / bTilde p) / (1 + (p.c 0 * sTilde p 1 * p.v 1 0) * y₂) +
      (p.phi 1 * sTilde p 1 * p.v 1 1 / bTilde p) / (1 + (p.c 1 * sTilde p 1 * p.v 1 1) * y₂) := by
    ext y₂; rw [h1Tilde_def]
  rw [hfun]
  convert hasDerivAt_sum_inv_linear (p.phi 0 * sTilde p 1 * p.v 1 0 / bTilde p)
    (p.c 0 * sTilde p 1 * p.v 1 0) (p.phi 1 * sTilde p 1 * p.v 1 1 / bTilde p)
    (p.c 1 * sTilde p 1 * p.v 1 1) using 1
  rw [h1TildeDeriv0_def]; ring

theorem deriv_h1Tilde_zero (p : ThreeStageTwoPatchRates) :
    deriv (h1Tilde p) 0 = h1TildeDeriv0 p := (hasDerivAt_h1Tilde_zero p).deriv

/-- Closed-form derivative `\tilde{h}_2'(0)` at `y_2 = 0`. -/
def h2TildeDeriv0 (p : ThreeStageTwoPatchRates) : ℝ :=
  -(p.v 2 0 * p.d 0 * sTilde p 1 * p.v 1 0 + p.v 2 1 * p.d 1 * sTilde p 1 * p.v 1 1)

/-- Definitional characterization of `h2TildeDeriv0`. -/
theorem h2TildeDeriv0_def (p : ThreeStageTwoPatchRates) :
    h2TildeDeriv0 p =
      -(p.v 2 0 * p.d 0 * sTilde p 1 * p.v 1 0 +
        p.v 2 1 * p.d 1 * sTilde p 1 * p.v 1 1) := by rfl

theorem h2TildeDeriv0_neg (p : ThreeStageTwoPatchRates) : h2TildeDeriv0 p < 0 := by
  rw [h2TildeDeriv0_def]
  have hs2 : 0 < sTilde p 1 := sTilde_pos p 1
  have ht0 : 0 < p.v 2 0 * p.d 0 * sTilde p 1 * p.v 1 0 :=
    mul_pos (mul_pos (mul_pos (p.hv_pos 2 0) (p.hd_pos 0)) hs2) (p.hv_pos 1 0)
  have ht1 : 0 < p.v 2 1 * p.d 1 * sTilde p 1 * p.v 1 1 :=
    mul_pos (mul_pos (mul_pos (p.hv_pos 2 1) (p.hd_pos 1)) hs2) (p.hv_pos 1 1)
  linarith

/-- Exact `HasDerivAt` for `\tilde{h}_2` at `0`. -/
theorem hasDerivAt_h2Tilde_zero (p : ThreeStageTwoPatchRates) :
    HasDerivAt (h2Tilde p) (h2TildeDeriv0 p) 0 := by
  have hfun : h2Tilde p = fun y₂ =>
      p.v 2 0 / (1 + (p.d 0 * sTilde p 1 * p.v 1 0) * y₂) +
      p.v 2 1 / (1 + (p.d 1 * sTilde p 1 * p.v 1 1) * y₂) := by
    ext y₂; rw [h2Tilde_def]
  rw [hfun]
  convert hasDerivAt_sum_inv_linear (p.v 2 0) (p.d 0 * sTilde p 1 * p.v 1 0)
    (p.v 2 1) (p.d 1 * sTilde p 1 * p.v 1 1) using 1
  rw [h2TildeDeriv0_def]; ring

theorem deriv_h2Tilde_zero (p : ThreeStageTwoPatchRates) :
    deriv (h2Tilde p) 0 = h2TildeDeriv0 p := (hasDerivAt_h2Tilde_zero p).deriv

/-! ### 5. Shared 3-stage reduced projection matrix and maps -/

/-- Common 3-stage projection matrix `H(y_2)` shared by `\eqref{mod41a}`, `\eqref{mod42a}`,
and isolated patches `\eqref{pr3-1}`. -/
def reducedThreeStageMatrix (b s₁ s₂ s₃ : ℝ) (h₁ h₂ : ℝ → ℝ) (y₂ : ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j =>
    match i, j with
    | 0, 1 => b * h₁ y₂
    | 1, 0 => s₁
    | 1, 2 => s₃ * h₂ y₂
    | 2, 1 => s₂
    | 2, 2 => s₃ * (1 - h₂ y₂)
    | _, _ => 0

/-- Definitional characterization of `reducedThreeStageMatrix`. -/
theorem reducedThreeStageMatrix_def (b s₁ s₂ s₃ : ℝ) (h₁ h₂ : ℝ → ℝ) (y₂ : ℝ) :
    reducedThreeStageMatrix b s₁ s₂ s₃ h₁ h₂ y₂ = Matrix.of fun i j =>
      match i, j with
      | 0, 1 => b * h₁ y₂
      | 1, 0 => s₁
      | 1, 2 => s₃ * h₂ y₂
      | 2, 1 => s₂
      | 2, 2 => s₃ * (1 - h₂ y₂)
      | _, _ => 0 := by rfl

@[simp] theorem reducedThreeStageMatrix_apply (b s₁ s₂ s₃ : ℝ) (h₁ h₂ : ℝ → ℝ) (y₂ : ℝ)
    (i j : Fin 3) :
    reducedThreeStageMatrix b s₁ s₂ s₃ h₁ h₂ y₂ i j =
      match i, j with
      | 0, 1 => b * h₁ y₂
      | 1, 0 => s₁
      | 1, 2 => s₃ * h₂ y₂
      | 2, 1 => s₂
      | 2, 2 => s₃ * (1 - h₂ y₂)
      | _, _ => 0 := by rfl

/-- Common 3-stage nonlinear map `Y ↦ reducedThreeStageMatrix b s₁ s₂ s₃ h₁ h₂ (Y 1) *ᵥ Y`. -/
def reducedThreeStageMap (b s₁ s₂ s₃ : ℝ) (h₁ h₂ : ℝ → ℝ) (Y : Fin 3 → ℝ) : Fin 3 → ℝ :=
  reducedThreeStageMatrix b s₁ s₂ s₃ h₁ h₂ (Y 1) *ᵥ Y

/-- Definitional characterization of `reducedThreeStageMap`. -/
theorem reducedThreeStageMap_def (b s₁ s₂ s₃ : ℝ) (h₁ h₂ : ℝ → ℝ) (Y : Fin 3 → ℝ) :
    reducedThreeStageMap b s₁ s₂ s₃ h₁ h₂ Y =
      reducedThreeStageMatrix b s₁ s₂ s₃ h₁ h₂ (Y 1) *ᵥ Y := by rfl

@[simp] theorem reducedThreeStageMap_zero (b s₁ s₂ s₃ : ℝ) (h₁ h₂ : ℝ → ℝ) (Y : Fin 3 → ℝ) :
    reducedThreeStageMap b s₁ s₂ s₃ h₁ h₂ Y 0 = b * h₁ (Y 1) * Y 1 := by
  simp [reducedThreeStageMap_def, mulVec, dotProduct, Fin.sum_univ_three]

@[simp] theorem reducedThreeStageMap_one (b s₁ s₂ s₃ : ℝ) (h₁ h₂ : ℝ → ℝ) (Y : Fin 3 → ℝ) :
    reducedThreeStageMap b s₁ s₂ s₃ h₁ h₂ Y 1 = s₁ * Y 0 + s₃ * h₂ (Y 1) * Y 2 := by
  simp [reducedThreeStageMap_def, mulVec, dotProduct, Fin.sum_univ_three]

@[simp] theorem reducedThreeStageMap_two (b s₁ s₂ s₃ : ℝ) (h₁ h₂ : ℝ → ℝ) (Y : Fin 3 → ℝ) :
    reducedThreeStageMap b s₁ s₂ s₃ h₁ h₂ Y 2 = s₂ * Y 1 + s₃ * (1 - h₂ (Y 1)) * Y 2 := by
  simp [reducedThreeStageMap_def, mulVec, dotProduct, Fin.sum_univ_three]

/-- Reduced projection matrix `\bar{H}(Y)` (`\eqref{mod41a}`) with slow-scale survival. -/
def slowReducedMatrix (p : ThreeStageTwoPatchRates) (Y : Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  reducedThreeStageMatrix (bBar p) (sBar p 0) (sBar p 1) (sBar p 2) (h1Bar p) (h2Bar p) (Y 1)

/-- Definitional characterization of `slowReducedMatrix`. -/
theorem slowReducedMatrix_def (p : ThreeStageTwoPatchRates) (Y : Fin 3 → ℝ) :
    slowReducedMatrix p Y =
      reducedThreeStageMatrix (bBar p) (sBar p 0) (sBar p 1) (sBar p 2)
        (h1Bar p) (h2Bar p) (Y 1) := by rfl

/-- Reduced 3D dynamical map `Y ↦ \bar{H}(Y) Y` (`\eqref{mod41a}`). -/
def slowReducedMap (p : ThreeStageTwoPatchRates) (Y : Fin 3 → ℝ) : Fin 3 → ℝ :=
  reducedThreeStageMap (bBar p) (sBar p 0) (sBar p 1) (sBar p 2) (h1Bar p) (h2Bar p) Y

/-- Definitional characterization of `slowReducedMap`. -/
theorem slowReducedMap_def (p : ThreeStageTwoPatchRates) (Y : Fin 3 → ℝ) :
    slowReducedMap p Y =
      reducedThreeStageMap (bBar p) (sBar p 0) (sBar p 1) (sBar p 2) (h1Bar p) (h2Bar p) Y :=
  by rfl

theorem slowReducedMap_eq_mulVec (p : ThreeStageTwoPatchRates) (Y : Fin 3 → ℝ) :
    slowReducedMap p Y = slowReducedMatrix p Y *ᵥ Y := by rfl

/-- Reduced projection matrix `\tilde{H}(Y)` (`\eqref{mod42a}`) with fast-scale survival. -/
def fastReducedMatrix (p : ThreeStageTwoPatchRates) (Y : Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  reducedThreeStageMatrix (bTilde p) (sTilde p 0) (sTilde p 1) (sTilde p 2)
    (h1Tilde p) (h2Tilde p) (Y 1)

/-- Definitional characterization of `fastReducedMatrix`. -/
theorem fastReducedMatrix_def (p : ThreeStageTwoPatchRates) (Y : Fin 3 → ℝ) :
    fastReducedMatrix p Y =
      reducedThreeStageMatrix (bTilde p) (sTilde p 0) (sTilde p 1) (sTilde p 2)
        (h1Tilde p) (h2Tilde p) (Y 1) := by rfl

/-- Reduced 3D dynamical map `Y ↦ \tilde{H}(Y) Y` (`\eqref{mod42a}`). -/
def fastReducedMap (p : ThreeStageTwoPatchRates) (Y : Fin 3 → ℝ) : Fin 3 → ℝ :=
  reducedThreeStageMap (bTilde p) (sTilde p 0) (sTilde p 1) (sTilde p 2) (h1Tilde p) (h2Tilde p) Y

/-- Definitional characterization of `fastReducedMap`. -/
theorem fastReducedMap_def (p : ThreeStageTwoPatchRates) (Y : Fin 3 → ℝ) :
    fastReducedMap p Y =
      reducedThreeStageMap (bTilde p) (sTilde p 0) (sTilde p 1) (sTilde p 2)
        (h1Tilde p) (h2Tilde p) Y := by rfl

theorem fastReducedMap_eq_mulVec (p : ThreeStageTwoPatchRates) (Y : Fin 3 → ℝ) :
    fastReducedMap p Y = fastReducedMatrix p Y *ᵥ Y := by rfl

/-- Local patch matrix `\mathbf{D}^\alpha(Y)` expressed as a `reducedThreeStageMatrix`. -/
theorem localMatrix_eq_reducedThreeStageMatrix (p : ThreeStageTwoPatchRates) (α : Fin 2)
    (y : Fin 3 → ℝ) :
    localMatrix p α y =
      reducedThreeStageMatrix (p.s 1 α * p.phi α) (p.s 0 α) (p.s 1 α) (p.s 2 α)
        (fun x => 1 / (1 + p.c α * x)) (localActivation p α) (y 1) := by
  ext i j
  rw [localMatrix_apply, reducedThreeStageMatrix_apply, localFecundity_def]
  fin_cases i <;> fin_cases j <;> simp [div_eq_mul_inv, mul_assoc]

/-! ### 6. Inherent net reproduction numbers and synchrony coefficients -/

/-- Local inherent net reproduction number `R_0^\alpha` (`\eqref{pr3-2}`) in isolated
patch `\alpha`. -/
def localR0 (p : ThreeStageTwoPatchRates) (α : Fin 2) : ℝ :=
  p.phi α * p.s 0 α * p.s 1 α / (1 - p.s 1 α * p.s 2 α)

/-- Definitional characterization of `localR0`. -/
theorem localR0_def (p : ThreeStageTwoPatchRates) (α : Fin 2) :
    localR0 p α = p.phi α * p.s 0 α * p.s 1 α / (1 - p.s 1 α * p.s 2 α) := by rfl

theorem localR0_pos (p : ThreeStageTwoPatchRates) (α : Fin 2) : 0 < localR0 p α := by
  rw [localR0_def]
  refine div_pos (mul_pos (mul_pos (p.hphi_pos α) (p.hs_pos 0 α)) (p.hs_pos 1 α)) ?_
  nlinarith [p.hs_pos 1 α, p.hs_lt_one 1 α, p.hs_pos 2 α, p.hs_lt_one 2 α]

/-- Slow-scale global inherent net reproduction number `\bar{R}_0` (`\eqref{r0s}`). -/
def slowR0 (p : ThreeStageTwoPatchRates) : ℝ :=
  bBar p * sBar p 0 / (1 - sBar p 1 * sBar p 2)

/-- Definitional characterization of `slowR0`. -/
theorem slowR0_def (p : ThreeStageTwoPatchRates) :
    slowR0 p = bBar p * sBar p 0 / (1 - sBar p 1 * sBar p 2) := by rfl

theorem slowR0_pos (p : ThreeStageTwoPatchRates) : 0 < slowR0 p := by
  rw [slowR0_def]
  refine div_pos (mul_pos (bBar_pos p) (sBar_pos p 0)) ?_
  nlinarith [sBar_pos p 1, sBar_lt_one p 1, sBar_pos p 2, sBar_lt_one p 2]

@[simp] theorem slowR0_withCommonFecundity (p : ThreeStageTwoPatchRates) (φ : ℝ) (hφ : 0 < φ) :
    slowR0 (withCommonFecundity p φ hφ) =
      φ * (sBar p 0 * sBar p 1 / (1 - sBar p 1 * sBar p 2)) := by
  rw [slowR0_def, bBar_withCommonFecundity, sBar_withCommonFecundity,
    sBar_withCommonFecundity, sBar_withCommonFecundity]
  ring

/-- Fast-scale global inherent net reproduction number `\tilde{R}_0` (`\eqref{r0s}`). -/
def fastR0 (p : ThreeStageTwoPatchRates) : ℝ :=
  bTilde p * sTilde p 0 / (1 - sTilde p 1 * sTilde p 2)

/-- Definitional characterization of `fastR0`. -/
theorem fastR0_def (p : ThreeStageTwoPatchRates) :
    fastR0 p = bTilde p * sTilde p 0 / (1 - sTilde p 1 * sTilde p 2) := by rfl

theorem fastR0_pos (p : ThreeStageTwoPatchRates) : 0 < fastR0 p := by
  rw [fastR0_def]
  refine div_pos (mul_pos (bTilde_pos p) (sTilde_pos p 0)) ?_
  nlinarith [sTilde_pos p 1, sTilde_lt_one p 1, sTilde_pos p 2, sTilde_lt_one p 2]

@[simp] theorem fastR0_withCommonFecundity (p : ThreeStageTwoPatchRates) (φ : ℝ) (hφ : 0 < φ) :
    fastR0 (withCommonFecundity p φ hφ) =
      φ * (sTilde p 0 * sTilde p 1 / (1 - sTilde p 1 * sTilde p 2)) := by
  rw [fastR0_def, bTilde_withCommonFecundity, sTilde_withCommonFecundity,
    sTilde_withCommonFecundity, sTilde_withCommonFecundity]
  ring

/-- Coefficient `\bar{c}_w = (1 - \bar{s}_2 \bar{s}_3) \bar{s}_1 \bar{h}_1'(0)`
(`\eqref{pr2-1}`). -/
def cBarW (p : ThreeStageTwoPatchRates) : ℝ :=
  (1 - sBar p 1 * sBar p 2) * sBar p 0 * deriv (h1Bar p) 0

/-- Definitional characterization of `cBarW`. -/
theorem cBarW_def (p : ThreeStageTwoPatchRates) :
    cBarW p = (1 - sBar p 1 * sBar p 2) * sBar p 0 * deriv (h1Bar p) 0 := by rfl

/-- Explicit rational formula for `cBarW` free of `deriv`. -/
theorem cBarW_eq (p : ThreeStageTwoPatchRates) :
    cBarW p =
      -(1 - sBar p 1 * sBar p 2) * sBar p 0 *
        ((p.phi 0 * p.s 1 0 * p.c 0 * p.v 1 0 ^ 2 +
          p.phi 1 * p.s 1 1 * p.c 1 * p.v 1 1 ^ 2) / bBar p) := by
  rw [cBarW_def, deriv_h1Bar_zero, h1BarDeriv0_def]; ring

theorem cBarW_neg (p : ThreeStageTwoPatchRates) : cBarW p < 0 := by
  rw [cBarW_def, deriv_h1Bar_zero]
  have hs12 : 0 < 1 - sBar p 1 * sBar p 2 := by
    nlinarith [sBar_pos p 1, sBar_lt_one p 1, sBar_pos p 2, sBar_lt_one p 2]
  exact mul_neg_of_pos_of_neg (mul_pos hs12 (sBar_pos p 0)) (h1BarDeriv0_neg p)

/-- Coefficient `\bar{c}_b = \bar{s}_1 \bar{s}_2 \bar{s}_3 (1 - \bar{s}_3) \bar{h}_2'(0)`
(`\eqref{pr2-1}`). -/
def cBarB (p : ThreeStageTwoPatchRates) : ℝ :=
  sBar p 0 * sBar p 1 * sBar p 2 * (1 - sBar p 2) * deriv (h2Bar p) 0

/-- Definitional characterization of `cBarB`. -/
theorem cBarB_def (p : ThreeStageTwoPatchRates) :
    cBarB p = sBar p 0 * sBar p 1 * sBar p 2 * (1 - sBar p 2) * deriv (h2Bar p) 0 := by rfl

/-- Explicit rational formula for `cBarB` free of `deriv`. -/
theorem cBarB_eq (p : ThreeStageTwoPatchRates) :
    cBarB p =
      -sBar p 0 * sBar p 1 * (1 - sBar p 2) *
        (p.s 2 0 * p.v 2 0 * p.d 0 * p.v 1 0 + p.s 2 1 * p.v 2 1 * p.d 1 * p.v 1 1) := by
  have hs : sBar p 2 ≠ 0 := (sBar_pos p 2).ne'
  rw [cBarB_def, deriv_h2Bar_zero, h2BarDeriv0_def]
  field_simp

theorem cBarB_neg (p : ThreeStageTwoPatchRates) : cBarB p < 0 := by
  rw [cBarB_def, deriv_h2Bar_zero]
  have hpref : 0 < sBar p 0 * sBar p 1 * sBar p 2 * (1 - sBar p 2) :=
    mul_pos (mul_pos (mul_pos (sBar_pos p 0) (sBar_pos p 1)) (sBar_pos p 2))
      (sub_pos.mpr (sBar_lt_one p 2))
  exact mul_neg_of_pos_of_neg hpref (h2BarDeriv0_neg p)

/-- Coefficient `\bar{a}_+ = \bar{c}_w + \bar{c}_b` (`\eqref{pr2-2}`). -/
def aBarPlus (p : ThreeStageTwoPatchRates) : ℝ := cBarW p + cBarB p

/-- Definitional characterization of `aBarPlus`. -/
theorem aBarPlus_def (p : ThreeStageTwoPatchRates) : aBarPlus p = cBarW p + cBarB p := by rfl

/-- Coefficient `\bar{a}_- = \bar{c}_w - \bar{c}_b` (`\eqref{pr2-2}`) governing reproductive
synchrony (`> 0`) vs asynchrony (`< 0`) in `\eqref{mod41a}`. -/
def aBarMinus (p : ThreeStageTwoPatchRates) : ℝ := cBarW p - cBarB p

/-- Definitional characterization of `aBarMinus`. -/
theorem aBarMinus_def (p : ThreeStageTwoPatchRates) : aBarMinus p = cBarW p - cBarB p := by rfl

/-- Explicit rational formula for `aBarMinus` free of `deriv`. -/
theorem aBarMinus_eq (p : ThreeStageTwoPatchRates) :
    aBarMinus p =
      -(1 - sBar p 1 * sBar p 2) * sBar p 0 *
          ((p.phi 0 * p.s 1 0 * p.c 0 * p.v 1 0 ^ 2 +
            p.phi 1 * p.s 1 1 * p.c 1 * p.v 1 1 ^ 2) / bBar p) +
        sBar p 0 * sBar p 1 * (1 - sBar p 2) *
          (p.s 2 0 * p.v 2 0 * p.d 0 * p.v 1 0 + p.s 2 1 * p.v 2 1 * p.d 1 * p.v 1 1) := by
  rw [aBarMinus_def, cBarW_eq, cBarB_eq]; ring

/-- Coefficient `\tilde{c}_w = (1 - \tilde{s}_2 \tilde{s}_3) \tilde{s}_1 \tilde{h}_1'(0)`. -/
def cTildeW (p : ThreeStageTwoPatchRates) : ℝ :=
  (1 - sTilde p 1 * sTilde p 2) * sTilde p 0 * deriv (h1Tilde p) 0

/-- Definitional characterization of `cTildeW`. -/
theorem cTildeW_def (p : ThreeStageTwoPatchRates) :
    cTildeW p = (1 - sTilde p 1 * sTilde p 2) * sTilde p 0 * deriv (h1Tilde p) 0 := by rfl

/-- Explicit formula for `cTildeW` free of `deriv`. -/
theorem cTildeW_eq (p : ThreeStageTwoPatchRates) :
    cTildeW p =
      -(1 - sTilde p 1 * sTilde p 2) * sTilde p 0 *
        ((p.phi 0 * sTilde p 1 ^ 2 * p.c 0 * p.v 1 0 ^ 2 +
          p.phi 1 * sTilde p 1 ^ 2 * p.c 1 * p.v 1 1 ^ 2) / bTilde p) := by
  rw [cTildeW_def, deriv_h1Tilde_zero, h1TildeDeriv0_def]; ring

theorem cTildeW_neg (p : ThreeStageTwoPatchRates) : cTildeW p < 0 := by
  rw [cTildeW_def, deriv_h1Tilde_zero]
  have hs12 : 0 < 1 - sTilde p 1 * sTilde p 2 := by
    nlinarith [sTilde_pos p 1, sTilde_lt_one p 1, sTilde_pos p 2, sTilde_lt_one p 2]
  exact mul_neg_of_pos_of_neg (mul_pos hs12 (sTilde_pos p 0)) (h1TildeDeriv0_neg p)

/-- Coefficient `\tilde{c}_b = \tilde{s}_1 \tilde{s}_2 \tilde{s}_3 (1 - \tilde{s}_3)
\tilde{h}_2'(0)`. -/
def cTildeB (p : ThreeStageTwoPatchRates) : ℝ :=
  sTilde p 0 * sTilde p 1 * sTilde p 2 * (1 - sTilde p 2) * deriv (h2Tilde p) 0

/-- Definitional characterization of `cTildeB`. -/
theorem cTildeB_def (p : ThreeStageTwoPatchRates) :
    cTildeB p =
      sTilde p 0 * sTilde p 1 * sTilde p 2 * (1 - sTilde p 2) * deriv (h2Tilde p) 0 := by rfl

/-- Explicit formula for `cTildeB` free of `deriv`. -/
theorem cTildeB_eq (p : ThreeStageTwoPatchRates) :
    cTildeB p =
      -sTilde p 0 * sTilde p 1 ^ 2 * sTilde p 2 * (1 - sTilde p 2) *
        (p.v 2 0 * p.d 0 * p.v 1 0 + p.v 2 1 * p.d 1 * p.v 1 1) := by
  rw [cTildeB_def, deriv_h2Tilde_zero, h2TildeDeriv0_def]; ring

theorem cTildeB_neg (p : ThreeStageTwoPatchRates) : cTildeB p < 0 := by
  rw [cTildeB_def, deriv_h2Tilde_zero]
  have hpref : 0 < sTilde p 0 * sTilde p 1 * sTilde p 2 * (1 - sTilde p 2) :=
    mul_pos (mul_pos (mul_pos (sTilde_pos p 0) (sTilde_pos p 1)) (sTilde_pos p 2))
      (sub_pos.mpr (sTilde_lt_one p 2))
  exact mul_neg_of_pos_of_neg hpref (h2TildeDeriv0_neg p)

/-- Coefficient `\tilde{a}_+ = \tilde{c}_w + \tilde{c}_b`. -/
def aTildePlus (p : ThreeStageTwoPatchRates) : ℝ := cTildeW p + cTildeB p

/-- Definitional characterization of `aTildePlus`. -/
theorem aTildePlus_def (p : ThreeStageTwoPatchRates) :
    aTildePlus p = cTildeW p + cTildeB p := by rfl

/-- Coefficient `\tilde{a}_- = \tilde{c}_w - \tilde{c}_b` (`\eqref{pr2-3}`) governing reproductive
synchrony (`> 0`) vs asynchrony (`< 0`) in `\eqref{mod42a}`. -/
def aTildeMinus (p : ThreeStageTwoPatchRates) : ℝ := cTildeW p - cTildeB p

/-- Definitional characterization of `aTildeMinus`. -/
theorem aTildeMinus_def (p : ThreeStageTwoPatchRates) :
    aTildeMinus p = cTildeW p - cTildeB p := by rfl

/-- Explicit formula for `aTildeMinus` free of `deriv`. -/
theorem aTildeMinus_eq (p : ThreeStageTwoPatchRates) :
    aTildeMinus p =
      -(1 - sTilde p 1 * sTilde p 2) * sTilde p 0 *
          ((p.phi 0 * sTilde p 1 ^ 2 * p.c 0 * p.v 1 0 ^ 2 +
            p.phi 1 * sTilde p 1 ^ 2 * p.c 1 * p.v 1 1 ^ 2) / bTilde p) +
        sTilde p 0 * sTilde p 1 ^ 2 * sTilde p 2 * (1 - sTilde p 2) *
          (p.v 2 0 * p.d 0 * p.v 1 0 + p.v 2 1 * p.d 1 * p.v 1 1) := by
  rw [aTildeMinus_def, cTildeW_eq, cTildeB_eq]; ring

/-- Local synchrony coefficient `a_-^\alpha` (`\eqref{pr3-3}`) for isolated patch `\alpha`. -/
def localAMinus (p : ThreeStageTwoPatchRates) (α : Fin 2) : ℝ :=
  -(1 - p.s 1 α * p.s 2 α) * p.s 0 α * p.c α +
    p.s 0 α * p.s 1 α * p.s 2 α * (1 - p.s 2 α) * p.d α

/-- Definitional characterization of `localAMinus`. -/
theorem localAMinus_def (p : ThreeStageTwoPatchRates) (α : Fin 2) :
    localAMinus p α =
      -(1 - p.s 1 α * p.s 2 α) * p.s 0 α * p.c α +
        p.s 0 α * p.s 1 α * p.s 2 α * (1 - p.s 2 α) * p.d α := by rfl

end Papers.arxiv_2402_04803
