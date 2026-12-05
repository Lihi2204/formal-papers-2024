module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marica Minucci, Rodrigo Panosso Macedo,
   "The Confluent Heun functions in Black Hole Perturbation Theory: a spacetime interpretation",
   arXiv:2411.19740 (v1), https://arxiv.org/abs/2411.19740v1, DOI:
   https://doi.org/10.1007/s10714-025-03364-7. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.QDifference.HeunODE
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# The Confluent Heun Equation: General, Canonical, and Compactified Forms

This module formalizes Section 2 of Minucci and Panosso Macedo (2024, `arXiv:2411.19740v1`),
covering:
- The generic confluent Heun equation (CHE) with two regular singular points `y₀, y₁` and
  irregular singularity at `∞`, together with its local and asymptotic characteristic exponents
  (`eq:GenConfHeun`–`eq:charc_exp_gen_eta`).
- Affine normalization `z = (y - y₀) / (y₁ - y₀)` paired with the `s`-homotopic gauge
  transformation `Y(y(z)) = exp (ν * z) * z ^ μ₀ * (z - 1) ^ μ₁ * Z(z)`, transforming the
  ODE coefficients and reducing `B_i^{(z)} = D^{(z)} = 0` for the eight root combinations
  `(±, ±, ±)` (`eq:change_coord_y_z`–`eq:CharExp_sigeta`).
- Equivalence with the upstream canonical CHE predicate `ODE.IsConfluentHeunODESolOn`.
- Compactification `σ = 1 / y` into the alternative CHE form and verification of the four
  regularity conditions at `σ = ∞` (`eq:compact_y_sig`–`eq:cond_Allternative_Heun`).

## Main declarations

* `Papers.arxiv_2411_19740.CanonicalCheCoeffs`, `Papers.arxiv_2411_19740.GenericCheCoeffs`,
  `Papers.arxiv_2411_19740.CompactCheCoeffs`.
* `Papers.arxiv_2411_19740.IsCanonicalCheSolOn`,
  `Papers.arxiv_2411_19740.isCanonicalCheSolOn_iff_paperLib`,
  `Papers.arxiv_2411_19740.IsGenericCheSolOn`,
  `Papers.arxiv_2411_19740.IsCompactCheSolOn`.
* `Papers.arxiv_2411_19740.shomotopicCoeffs`,
  `Papers.arxiv_2411_19740.isGenericCheSolOn_shomotopic_iff`,
  `Papers.arxiv_2411_19740.shomotopic_elim_B_D`,
  `Papers.arxiv_2411_19740.canonicalOfHomotopic_spec`.
* `Papers.arxiv_2411_19740.compactOfGeneric`,
  `Papers.arxiv_2411_19740.SatisfiesInfRegularity`,
  `Papers.arxiv_2411_19740.isGenericCheSolOn_inv_compact_iff`,
  `Papers.arxiv_2411_19740.compactOfGeneric_satisfiesInfRegularity`.
* `Papers.arxiv_2411_19740.eq416_printed_C_counterexample`,
  `Papers.arxiv_2411_19740.eq430_printed_alpha_counterexample`.

## Source correspondence

* `HypHeunC.tex` (`\label{eq:canonoical_CHE_intro}`, L320; Section 2 `\label{sec:CHE}`,
  L355–L468):
  - `eq:GenConfHeun` (L361): `GenericCheCoeffs`, `IsGenericCheSolOn`.
  - `eq:charc_exp_gen_rho`–`eq:charc_exp_gen_eta` (L378–L382): `rhoExp`, `sigmaExp`, `etaExp`.
  - `eq:change_coord_y_z`–`eq:CharExp_sigeta` (L398–L437): `shomotopicCoeffs`,
    `isGenericCheSolOn_shomotopic_iff`, `homotopicMu`, `homotopicNu`, `shomotopic_elim_B_D`,
    `canonicalOfHomotopic`, `canonicalRhoExp`, `canonicalSigmaExp`, `canonicalEtaExp`.
  - `eq:compact_y_sig`–`eq:cond_Allternative_Heun` (L449–L464): `CompactCheCoeffs`,
    `IsCompactCheSolOn`, `SatisfiesInfRegularity`, `compactOfGeneric`,
    `isGenericCheSolOn_inv_compact_iff`.

## Formalization Notes

* `eq:coef_trasfo` (L416): the printed sign `(-1)^i (μ_i A_j + μ_j A_i)` is negated; the exact
  coefficient requires `(-1)^{i+1} (μ_i A_j + μ_j A_i + 2 μ_i μ_j)`. Disproved by
  `eq416_printed_C_counterexample` and repaired in `shomotopicCoeffs`.
* `eq:canonical_par` (L430): prints `α = (C_0^{(z)} + C_1^{(z)}) / E^{(z)}`, whereas
  `eq:canonoical_CHE_intro` (L320), `eq:asymp_beh` (L330), `eq:CharExp_sigeta` (L437), and
  Table 1 all use `α = C_0^{(z)} + C_1^{(z)}`. Disproved by `eq430_printed_alpha_counterexample`
  and repaired in `canonicalOfHomotopic`.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2411_19740

/-! ### Canonical and Generic Confluent Heun Equations -/

/-- Parameter tuple `(γ, δ, ε, α, q)` of the non-symmetrical canonical confluent Heun
equation `Z'' + (γ/z + δ/(z-1) + ε) Z' + (α z - q)/(z(z-1)) Z = 0`. -/
@[ext]
structure CanonicalCheCoeffs where
  /-- Exponent parameter `γ` at the regular singular point `z = 0`. -/
  gamma : ℂ
  /-- Exponent parameter `δ` at the regular singular point `z = 1`. -/
  delta : ℂ
  /-- Exponential parameter `ε` at the irregular singular point `z → ∞`. -/
  epsilon : ℂ
  /-- Linear potential parameter `α` in `(α z - q) / (z (z - 1))`. -/
  alpha : ℂ
  /-- Accessory parameter `q` in `(α z - q) / (z (z - 1))`. -/
  q : ℂ

/-- Solution predicate for the non-symmetrical canonical CHE
`Z'' + (γ/z + δ/(z-1) + ε) Z' + (α z - q)/(z(z-1)) Z = 0` on `S \ {0, 1}`. -/
def IsCanonicalCheSolOn (p : CanonicalCheCoeffs) (Z : ℂ → ℂ) (S : Set ℂ) : Prop :=
  ODE.IsSecondOrderLinearODESolOn (fun _ ↦ 1)
    (fun z ↦ p.gamma / z + p.delta / (z - 1) + p.epsilon)
    (fun z ↦ (p.alpha * z - p.q) / (z * (z - 1)))
    Z (S \ {0, 1})

theorem isCanonicalCheSolOn_def (p : CanonicalCheCoeffs) (Z : ℂ → ℂ) (S : Set ℂ) :
    IsCanonicalCheSolOn p Z S =
      ODE.IsSecondOrderLinearODESolOn (fun _ ↦ 1)
        (fun z ↦ p.gamma / z + p.delta / (z - 1) + p.epsilon)
        (fun z ↦ (p.alpha * z - p.q) / (z * (z - 1)))
        Z (S \ {0, 1}) := rfl

@[simp, grind =]
theorem isCanonicalCheSolOn_iff (p : CanonicalCheCoeffs) (Z : ℂ → ℂ) (S : Set ℂ) :
    IsCanonicalCheSolOn p Z S ↔
      ODE.IsSecondOrderLinearODESolOn (fun _ ↦ 1)
        (fun z ↦ p.gamma / z + p.delta / (z - 1) + p.epsilon)
        (fun z ↦ (p.alpha * z - p.q) / (z * (z - 1)))
        Z (S \ {0, 1}) := Iff.rfl

/-- Exact equivalence between `IsCanonicalCheSolOn` (`Z'' + (γ/z + δ/(z-1) + ε) Z' +
(α z - q)/(z(z-1)) Z = 0`) and the canonical `PaperLib` predicate `ODE.IsConfluentHeunODESolOn`
whenever `p.epsilon ≠ 0`, via `α' = p.alpha / p.epsilon`, `β' = -p.epsilon`, `B' = -p.q`. -/
theorem isCanonicalCheSolOn_iff_paperLib (p : CanonicalCheCoeffs) (hε : p.epsilon ≠ 0)
    (Z : ℂ → ℂ) (S : Set ℂ) :
    IsCanonicalCheSolOn p Z S ↔
      ODE.IsConfluentHeunODESolOn (p.alpha / p.epsilon) (-p.epsilon) p.gamma p.delta (-p.q)
        Z S := by
  rw [isCanonicalCheSolOn_iff, ODE.isConfluentHeunODESolOn_def]
  refine forall₂_congr fun z hz ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  have hz0 : z ≠ 0 := fun h ↦ hz.2 (by simp [h])
  have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr fun h ↦ hz.2 (by simp [h])
  have h1 : (fun w ↦ p.gamma / w + p.delta / (w - 1) + p.epsilon) z =
      (fun w ↦ p.gamma / w + p.delta / (w - 1) - -p.epsilon) z := by
    dsimp only; ring
  have h2 : (fun w ↦ (p.alpha * w - p.q) / (w * (w - 1))) z =
      (fun w ↦ (-(p.alpha / p.epsilon) * -p.epsilon * w + -p.q) / (w * (w - 1))) z := by
    dsimp only
    field_simp [hε, hz0, hz1]
    ring
  rw [h1, h2]

/-- Parameter tuple for the generic confluent Heun equation with regular singular points `y₀, y₁`
and coefficients `A_i, B_i, C_i` (`i ∈ {0, 1}`), `D, E`. -/
@[ext]
structure GenericCheCoeffs where
  /-- Location of the first regular singular point `y₀`. -/
  y₀ : ℂ
  /-- Location of the second regular singular point `y₁`. -/
  y₁ : ℂ
  /-- First-order pole residue `A₀` at `y₀`. -/
  A₀ : ℂ
  /-- First-order pole residue `A₁` at `y₁`. -/
  A₁ : ℂ
  /-- Second-order pole coefficient `B₀` at `y₀`. -/
  B₀ : ℂ
  /-- Second-order pole coefficient `B₁` at `y₁`. -/
  B₁ : ℂ
  /-- First-order potential residue `C₀` at `y₀`. -/
  C₀ : ℂ
  /-- First-order potential residue `C₁` at `y₁`. -/
  C₁ : ℂ
  /-- Constant potential term `D`. -/
  D : ℂ
  /-- Constant damping coefficient `E`. -/
  E : ℂ

/-- Solution predicate for the generic CHE
`Y'' + (A₀/(y-y₀) + A₁/(y-y₁) + E) Y' +`
`(C₀/(y-y₀) + C₁/(y-y₁) + B₀/(y-y₀)^2 + B₁/(y-y₁)^2 + D) Y = 0` on `S \ {y₀, y₁}`. -/
def IsGenericCheSolOn (p : GenericCheCoeffs) (Y : ℂ → ℂ) (S : Set ℂ) : Prop :=
  ODE.IsSecondOrderLinearODESolOn (fun _ ↦ 1)
    (fun y ↦ p.A₀ / (y - p.y₀) + p.A₁ / (y - p.y₁) + p.E)
    (fun y ↦ p.C₀ / (y - p.y₀) + p.C₁ / (y - p.y₁) +
      p.B₀ / (y - p.y₀) ^ 2 + p.B₁ / (y - p.y₁) ^ 2 + p.D)
    Y (S \ {p.y₀, p.y₁})

theorem isGenericCheSolOn_def (p : GenericCheCoeffs) (Y : ℂ → ℂ) (S : Set ℂ) :
    IsGenericCheSolOn p Y S =
      ODE.IsSecondOrderLinearODESolOn (fun _ ↦ 1)
        (fun y ↦ p.A₀ / (y - p.y₀) + p.A₁ / (y - p.y₁) + p.E)
        (fun y ↦ p.C₀ / (y - p.y₀) + p.C₁ / (y - p.y₁) +
          p.B₀ / (y - p.y₀) ^ 2 + p.B₁ / (y - p.y₁) ^ 2 + p.D)
        Y (S \ {p.y₀, p.y₁}) := rfl

@[simp, grind =]
theorem isGenericCheSolOn_iff (p : GenericCheCoeffs) (Y : ℂ → ℂ) (S : Set ℂ) :
    IsGenericCheSolOn p Y S ↔
      ODE.IsSecondOrderLinearODESolOn (fun _ ↦ 1)
        (fun y ↦ p.A₀ / (y - p.y₀) + p.A₁ / (y - p.y₁) + p.E)
        (fun y ↦ p.C₀ / (y - p.y₀) + p.C₁ / (y - p.y₁) +
          p.B₀ / (y - p.y₀) ^ 2 + p.B₁ / (y - p.y₁) ^ 2 + p.D)
        Y (S \ {p.y₀, p.y₁}) := Iff.rfl

/-! ### Characteristic Exponents of the Generic CHE -/

/-- Sign choice (`+1` for `true`, `-1` for `false`) used in characteristic exponents and
`s`-homotopic branches. -/
def signVal (b : Bool) : ℂ := if b then 1 else -1

@[simp, grind =] theorem signVal_true : signVal true = 1 := rfl
@[simp, grind =] theorem signVal_false : signVal false = -1 := rfl
theorem signVal_sq (b : Bool) : signVal b ^ 2 = 1 := by cases b <;> norm_num [signVal]

/-- Characteristic indicial exponent `ϱ_i^± = (1 - A_i)/2 ± sqrt(((1 - A_i)/2)^2 - B_i)` given a
chosen square root `r_B` of `((1 - A)/2)^2 - B`. -/
noncomputable def rhoExp (A : ℂ) (r_B : ℂ) (sgn : Bool) : ℂ :=
  (1 - A) / 2 + signVal sgn * r_B

/-- Characteristic exponential rate `ς^± = (-E ± sqrt(E^2 - 4D)) / 2` given a chosen square root
`r_E` of `E^2 - 4D`. -/
noncomputable def sigmaExp (E r_E : ℂ) (sgn : Bool) : ℂ :=
  -E / 2 + signVal sgn * r_E / 2

/-- Characteristic algebraic asymptotic exponent `η^± = (A₀ + A₁)/2 ± (C₀ + C₁ - E(A₀ + A₁)/2)/r_E`
given a chosen square root `r_E` of `E^2 - 4D`. -/
noncomputable def etaExp (p : GenericCheCoeffs) (r_E : ℂ) (sgn : Bool) : ℂ :=
  (p.A₀ + p.A₁) / 2 + signVal sgn * (p.C₀ + p.C₁ - p.E * (p.A₀ + p.A₁) / 2) / r_E

theorem rhoExp_def (A r_B : ℂ) (sgn : Bool) :
    rhoExp A r_B sgn = (1 - A) / 2 + signVal sgn * r_B := rfl

theorem sigmaExp_def (E r_E : ℂ) (sgn : Bool) :
    sigmaExp E r_E sgn = -E / 2 + signVal sgn * r_E / 2 := rfl

theorem etaExp_def (p : GenericCheCoeffs) (r_E : ℂ) (sgn : Bool) :
    etaExp p r_E sgn =
      (p.A₀ + p.A₁) / 2 + signVal sgn * (p.C₀ + p.C₁ - p.E * (p.A₀ + p.A₁) / 2) / r_E := rfl

/-- Indicial quadratic identity: `(ϱ)^2 + (A - 1) ϱ + B = 0` whenever `r_B^2 = ((1-A)/2)^2 - B`. -/
theorem rhoExp_quad_eq_zero {A B r_B : ℂ} (hr : r_B ^ 2 = ((1 - A) / 2) ^ 2 - B) (sgn : Bool) :
    rhoExp A r_B sgn ^ 2 + (A - 1) * rhoExp A r_B sgn + B = 0 := by
  rw [rhoExp_def]
  have hsq : (signVal sgn * r_B) ^ 2 = ((1 - A) / 2) ^ 2 - B := by
    rw [mul_pow, signVal_sq, one_mul, hr]
  linear_combination hsq

/-- Exponential quadratic identity: `ς^2 + E ς + D = 0` whenever `r_E^2 = E^2 - 4D`. -/
theorem sigmaExp_quad_eq_zero {D E r_E : ℂ} (hr : r_E ^ 2 = E ^ 2 - 4 * D) (sgn : Bool) :
    sigmaExp E r_E sgn ^ 2 + E * sigmaExp E r_E sgn + D = 0 := by
  rw [sigmaExp_def]
  have hsq : (signVal sgn * r_E) ^ 2 = E ^ 2 - 4 * D := by
    rw [mul_pow, signVal_sq, one_mul, hr]
  linear_combination (1 / 4 : ℂ) * hsq

/-! ### Affine Change of Variables and `s`-Homotopic Transformation -/

/-- Exact generic CHE coefficients after `z = (y - y₀)/(y₁ - y₀)` and the `s`-homotopic gauge
`Y(y(z)) = exp (ν z) z^{μ₀} (z - 1)^{μ₁} Z(z)` (repairing the sign of `C_i^{(z)}` in
`eq:coef_trasfo`). -/
def shomotopicCoeffs (p : GenericCheCoeffs) (μ₀ μ₁ ν : ℂ) : GenericCheCoeffs where
  y₀ := 0
  y₁ := 1
  A₀ := p.A₀ + 2 * μ₀
  A₁ := p.A₁ + 2 * μ₁
  B₀ := p.B₀ + μ₀ * (p.A₀ + μ₀ - 1)
  B₁ := p.B₁ + μ₁ * (p.A₁ + μ₁ - 1)
  C₀ := (p.C₀ + μ₀ * p.E) * (p.y₁ - p.y₀) + ν * (p.A₀ + 2 * μ₀) -
    (μ₀ * p.A₁ + μ₁ * p.A₀ + 2 * μ₀ * μ₁)
  C₁ := (p.C₁ + μ₁ * p.E) * (p.y₁ - p.y₀) + ν * (p.A₁ + 2 * μ₁) +
    (μ₀ * p.A₁ + μ₁ * p.A₀ + 2 * μ₀ * μ₁)
  D := p.D * (p.y₁ - p.y₀) ^ 2 + ν * p.E * (p.y₁ - p.y₀) + ν ^ 2
  E := p.E * (p.y₁ - p.y₀) + 2 * ν

@[simp, grind =] theorem shomotopicCoeffs_y₀ (p : GenericCheCoeffs) (μ₀ μ₁ ν : ℂ) :
    (shomotopicCoeffs p μ₀ μ₁ ν).y₀ = 0 := rfl
@[simp, grind =] theorem shomotopicCoeffs_y₁ (p : GenericCheCoeffs) (μ₀ μ₁ ν : ℂ) :
    (shomotopicCoeffs p μ₀ μ₁ ν).y₁ = 1 := rfl
@[simp, grind =] theorem shomotopicCoeffs_A₀ (p : GenericCheCoeffs) (μ₀ μ₁ ν : ℂ) :
    (shomotopicCoeffs p μ₀ μ₁ ν).A₀ = p.A₀ + 2 * μ₀ := rfl
@[simp, grind =] theorem shomotopicCoeffs_A₁ (p : GenericCheCoeffs) (μ₀ μ₁ ν : ℂ) :
    (shomotopicCoeffs p μ₀ μ₁ ν).A₁ = p.A₁ + 2 * μ₁ := rfl
@[simp, grind =] theorem shomotopicCoeffs_B₀ (p : GenericCheCoeffs) (μ₀ μ₁ ν : ℂ) :
    (shomotopicCoeffs p μ₀ μ₁ ν).B₀ = p.B₀ + μ₀ * (p.A₀ + μ₀ - 1) := rfl
@[simp, grind =] theorem shomotopicCoeffs_B₁ (p : GenericCheCoeffs) (μ₀ μ₁ ν : ℂ) :
    (shomotopicCoeffs p μ₀ μ₁ ν).B₁ = p.B₁ + μ₁ * (p.A₁ + μ₁ - 1) := rfl
@[simp, grind =] theorem shomotopicCoeffs_C₀ (p : GenericCheCoeffs) (μ₀ μ₁ ν : ℂ) :
    (shomotopicCoeffs p μ₀ μ₁ ν).C₀ = (p.C₀ + μ₀ * p.E) * (p.y₁ - p.y₀) + ν * (p.A₀ + 2 * μ₀) -
      (μ₀ * p.A₁ + μ₁ * p.A₀ + 2 * μ₀ * μ₁) := rfl
@[simp, grind =] theorem shomotopicCoeffs_C₁ (p : GenericCheCoeffs) (μ₀ μ₁ ν : ℂ) :
    (shomotopicCoeffs p μ₀ μ₁ ν).C₁ = (p.C₁ + μ₁ * p.E) * (p.y₁ - p.y₀) + ν * (p.A₁ + 2 * μ₁) +
      (μ₀ * p.A₁ + μ₁ * p.A₀ + 2 * μ₀ * μ₁) := rfl
@[simp, grind =] theorem shomotopicCoeffs_D (p : GenericCheCoeffs) (μ₀ μ₁ ν : ℂ) :
    (shomotopicCoeffs p μ₀ μ₁ ν).D =
      p.D * (p.y₁ - p.y₀) ^ 2 + ν * p.E * (p.y₁ - p.y₀) + ν ^ 2 := rfl
@[simp, grind =] theorem shomotopicCoeffs_E (p : GenericCheCoeffs) (μ₀ μ₁ ν : ℂ) :
    (shomotopicCoeffs p μ₀ μ₁ ν).E = p.E * (p.y₁ - p.y₀) + 2 * ν := rfl

/-- Sum identity `C_0^{(z)} + C_1^{(z)} = (C_0^{(y)} + C_1^{(y)} + (μ₀ + μ₁) E^{(y)}) (y₁ - y₀) +
ν (A_0^{(y)} + A_1^{(y)} + 2 μ₀ + 2 μ₁)`, independent of the cross term `μ₀ A₁ + μ₁ A₀`. -/
theorem shomotopicCoeffs_C₀_add_C₁ (p : GenericCheCoeffs) (μ₀ μ₁ ν : ℂ) :
    (shomotopicCoeffs p μ₀ μ₁ ν).C₀ + (shomotopicCoeffs p μ₀ μ₁ ν).C₁ =
      (p.C₀ + p.C₁ + (μ₀ + μ₁) * p.E) * (p.y₁ - p.y₀) +
        ν * (p.A₀ + p.A₁ + 2 * μ₀ + 2 * μ₁) := by
  simp only [shomotopicCoeffs_C₀, shomotopicCoeffs_C₁]
  ring

private lemma hasDerivAt_shomotopic_factor (μ₀ μ₁ ν z : ℂ)
    (hz0 : z ∈ Complex.slitPlane) (hz1 : z - 1 ∈ Complex.slitPlane) :
    let F := fun t : ℂ ↦ Complex.exp (ν * t) * t ^ μ₀ * (t - 1) ^ μ₁
    let L := ν + μ₀ / z + μ₁ / (z - 1)
    HasDerivAt F (L * F z) z := by
  intro F L
  have hz0_ne : z ≠ 0 := Complex.slitPlane_ne_zero hz0
  have hz1_ne : z - 1 ≠ 0 := Complex.slitPlane_ne_zero hz1
  have h1 : HasDerivAt (fun t : ℂ ↦ Complex.exp (ν * t)) (ν * Complex.exp (ν * z)) z := by
    have hc : HasDerivAt (fun t : ℂ ↦ ν * t) (ν * 1) z := (hasDerivAt_id z).const_mul ν
    exact (hc.cexp).congr_deriv (by ring)
  have h2 : HasDerivAt (fun t : ℂ ↦ t ^ μ₀) (μ₀ * z ^ (μ₀ - 1)) z :=
    (Complex.hasStrictDerivAt_cpow_const hz0).hasDerivAt
  have h3 : HasDerivAt (fun t : ℂ ↦ (t - 1) ^ μ₁) (μ₁ * (z - 1) ^ (μ₁ - 1)) z := by
    have hs := (Complex.hasStrictDerivAt_cpow_const (c := μ₁) hz1).hasDerivAt
    have hsub : HasDerivAt (fun t : ℂ ↦ t - 1) 1 z := (hasDerivAt_id z).sub_const 1
    have hc := hs.comp z hsub
    exact hc.congr_deriv (mul_one _)
  have h12 : HasDerivAt (fun t : ℂ ↦ Complex.exp (ν * t) * t ^ μ₀)
      (ν * Complex.exp (ν * z) * z ^ μ₀ + Complex.exp (ν * z) * (μ₀ * z ^ (μ₀ - 1))) z :=
    h1.mul h2
  have h123 : HasDerivAt F
      ((ν * Complex.exp (ν * z) * z ^ μ₀ + Complex.exp (ν * z) * (μ₀ * z ^ (μ₀ - 1))) *
          (z - 1) ^ μ₁ +
        Complex.exp (ν * z) * z ^ μ₀ * (μ₁ * (z - 1) ^ (μ₁ - 1))) z :=
    h12.mul h3
  refine h123.congr_deriv ?_
  have hp0 : z ^ (μ₀ - 1) = z ^ μ₀ / z := by
    rw [Complex.cpow_sub _ _ hz0_ne, Complex.cpow_one]
  have hp1 : (z - 1) ^ (μ₁ - 1) = (z - 1) ^ μ₁ / (z - 1) := by
    rw [Complex.cpow_sub _ _ hz1_ne, Complex.cpow_one]
  rw [hp0, hp1]
  dsimp only [F, L]
  field_simp [hz0_ne, hz1_ne]

private lemma shomotopic_factor_ne_zero (μ₀ μ₁ ν z : ℂ) (hz0 : z ≠ 0) (hz1 : z - 1 ≠ 0) :
    Complex.exp (ν * z) * z ^ μ₀ * (z - 1) ^ μ₁ ≠ 0 :=
  mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (Complex.cpow_ne_zero_iff.mpr (Or.inl hz0)))
    (Complex.cpow_ne_zero_iff.mpr (Or.inl hz1))

private lemma hasDerivAt_log_deriv_L (μ₀ μ₁ ν z : ℂ) (hz0 : z ≠ 0) (hz1 : z - 1 ≠ 0) :
    HasDerivAt (fun t : ℂ ↦ ν + μ₀ / t + μ₁ / (t - 1)) (-μ₀ / z ^ 2 - μ₁ / (z - 1) ^ 2) z := by
  have hd1 : HasDerivAt (fun t : ℂ ↦ μ₀ / t) (-μ₀ / z ^ 2) z := by
    have hi : HasDerivAt (fun t : ℂ ↦ t) 1 z := hasDerivAt_id z
    have h := (hasDerivAt_const z μ₀).div hi hz0
    exact h.congr_deriv (by ring)
  have hd2 : HasDerivAt (fun t : ℂ ↦ μ₁ / (t - 1)) (-μ₁ / (z - 1) ^ 2) z := by
    have hsub : HasDerivAt (fun t : ℂ ↦ t - 1) 1 z := (hasDerivAt_id z).sub_const 1
    have h := (hasDerivAt_const z μ₁).div hsub hz1
    exact h.congr_deriv (by ring)
  have h12 := (hasDerivAt_const z ν).add hd1
  have h123 := h12.add hd2
  refine h123.congr_deriv ?_
  ring

private lemma shomotopic_forward (p : GenericCheCoeffs) (μ₀ μ₁ ν : ℂ)
    {Y Z : ℂ → ℂ} {S : Set ℂ} (hS : IsOpen S) (hdiff : p.y₁ - p.y₀ ≠ 0)
    (hSlit0 : ∀ z ∈ S, z ∈ Complex.slitPlane)
    (hSlit1 : ∀ z ∈ S, z - 1 ∈ Complex.slitPlane)
    (hYZ : ∀ z ∈ S, Y (p.y₀ + (p.y₁ - p.y₀) * z) =
      Complex.exp (ν * z) * z ^ μ₀ * (z - 1) ^ μ₁ * Z z)
    (hY : IsGenericCheSolOn p Y ((fun z ↦ p.y₀ + (p.y₁ - p.y₀) * z) '' S)) :
    IsGenericCheSolOn (shomotopicCoeffs p μ₀ μ₁ ν) Z S := by
  intro z hz
  have hzS : z ∈ S := hz.1
  have hy_mem : p.y₀ + (p.y₁ - p.y₀) * z ∈
      ((fun w ↦ p.y₀ + (p.y₁ - p.y₀) * w) '' S) \ {p.y₀, p.y₁} := by
    refine ⟨⟨z, hzS, rfl⟩, ?_⟩
    rw [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (hy0 | hy1)
    · have hz0 : z = 0 := by
        have hm : (p.y₁ - p.y₀) * z = 0 := by linear_combination hy0
        exact (mul_eq_zero.mp hm).resolve_left hdiff
      exact hz.2 (by simp [hz0])
    · have hz1 : z = 1 := by
        have hm : (p.y₁ - p.y₀) * (z - 1) = 0 := by linear_combination hy1
        exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left hdiff)
      exact hz.2 (by simp [hz1])
  obtain ⟨hY1, hY2, hYode⟩ := hY _ hy_mem
  have hz0_sl : z ∈ Complex.slitPlane := hSlit0 z hzS
  have hz1_sl : z - 1 ∈ Complex.slitPlane := hSlit1 z hzS
  have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero hz0_sl
  have hz1 : z - 1 ≠ 0 := Complex.slitPlane_ne_zero hz1_sl
  set Δy : ℂ := p.y₁ - p.y₀
  set F : ℂ → ℂ := fun t ↦ Complex.exp (ν * t) * t ^ μ₀ * (t - 1) ^ μ₁
  set Finv : ℂ → ℂ := fun t ↦ Complex.exp (-ν * t) * t ^ (-μ₀) * (t - 1) ^ (-μ₁)
  set L : ℂ → ℂ := fun t ↦ ν + μ₀ / t + μ₁ / (t - 1)
  have hFinv_mul : ∀ t ∈ S, Finv t * F t = 1 := fun t ht ↦ by
    have ht0 : t ≠ 0 := Complex.slitPlane_ne_zero (hSlit0 t ht)
    have ht1 : t - 1 ≠ 0 := Complex.slitPlane_ne_zero (hSlit1 t ht)
    dsimp only [Finv, F]
    calc (Complex.exp (-ν * t) * t ^ (-μ₀) * (t - 1) ^ (-μ₁)) *
          (Complex.exp (ν * t) * t ^ μ₀ * (t - 1) ^ μ₁)
        = (Complex.exp (-ν * t) * Complex.exp (ν * t)) * (t ^ (-μ₀) * t ^ μ₀) *
            ((t - 1) ^ (-μ₁) * (t - 1) ^ μ₁) := by ring
      _ = 1 := by
          rw [← Complex.exp_add, show -ν * t + ν * t = 0 by ring, Complex.exp_zero,
            ← Complex.cpow_add _ _ ht0, neg_add_cancel, Complex.cpow_zero,
            ← Complex.cpow_add _ _ ht1, neg_add_cancel, Complex.cpow_zero]; ring
  have hZ_eq : ∀ t ∈ S, Z t = Finv t * Y (p.y₀ + Δy * t) := fun t ht ↦ by
    rw [hYZ t ht]
    calc Z t = 1 * Z t := (one_mul _).symm
      _ = (Finv t * F t) * Z t := by rw [hFinv_mul t ht]
      _ = Finv t * (F t * Z t) := mul_assoc _ _ _
  have haff : ∀ t : ℂ, HasDerivAt (fun w : ℂ ↦ p.y₀ + Δy * w) Δy t := fun t ↦
    ((hasDerivAt_const t p.y₀).add ((hasDerivAt_id t).const_mul Δy)).congr_deriv (by ring)
  have hFinv_deriv : ∀ t ∈ S, HasDerivAt Finv ((-L t) * Finv t) t := fun t ht ↦ by
    have hd := hasDerivAt_shomotopic_factor (-μ₀) (-μ₁) (-ν) t (hSlit0 t ht) (hSlit1 t ht)
    refine hd.congr_deriv ?_
    dsimp only [L, Finv]
    ring
  have hZ_ev : Z =ᶠ[𝓝 z] fun t ↦ Finv t * Y (p.y₀ + Δy * t) :=
    Filter.eventually_of_mem (hS.mem_nhds hzS) hZ_eq
  have hdZ_at : HasDerivAt (fun t ↦ Finv t * Y (p.y₀ + Δy * t))
      ((-L z * Finv z) * Y (p.y₀ + Δy * z) + Finv z * (Δy * deriv Y (p.y₀ + Δy * z))) z :=
    (hFinv_deriv z hzS).mul ((hY1.hasDerivAt.comp z (haff z)).congr_deriv (mul_comm _ _))
  have hZ1 : HasDerivAt Z
      ((-L z * Finv z) * Y (p.y₀ + Δy * z) + Finv z * (Δy * deriv Y (p.y₀ + Δy * z))) z :=
    hdZ_at.congr_of_eventuallyEq hZ_ev
  have hdZ_ev : deriv Z =ᶠ[𝓝 z] fun t ↦
      (-L t * Finv t) * Y (p.y₀ + Δy * t) + Finv t * (Δy * deriv Y (p.y₀ + Δy * t)) := by
    have hev_mem : S ∩ {t | t ≠ 0 ∧ t ≠ 1} ∈ 𝓝 z :=
      ((hS.inter (isOpen_ne.inter isOpen_ne)).mem_nhds ⟨hzS, hz0, sub_ne_zero.mp hz1⟩)
    filter_upwards [hev_mem] with t ⟨htS, ht0, ht1⟩
    have htm : p.y₀ + Δy * t ∈ ((fun w ↦ p.y₀ + Δy * w) '' S) \ {p.y₀, p.y₁} := by
      refine ⟨⟨t, htS, rfl⟩, ?_⟩
      rw [Set.mem_insert_iff, Set.mem_singleton_iff]
      rintro (hy0 | hy1)
      · exact ht0 ((mul_eq_zero.mp (by linear_combination hy0 : Δy * t = 0)).resolve_left hdiff)
      · have hm : Δy * (t - 1) = 0 := by
          dsimp only [Δy]
          linear_combination hy1
        exact ht1 (sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left hdiff))
    have hYt := (hY _ htm).1
    have hZ_t : Z =ᶠ[𝓝 t] fun w ↦ Finv w * Y (p.y₀ + Δy * w) :=
      Filter.eventually_of_mem (hS.mem_nhds htS) hZ_eq
    have hd_t : HasDerivAt (fun w ↦ Finv w * Y (p.y₀ + Δy * w))
        ((-L t * Finv t) * Y (p.y₀ + Δy * t) + Finv t * (Δy * deriv Y (p.y₀ + Δy * t))) t :=
      (hFinv_deriv t htS).mul ((hYt.hasDerivAt.comp t (haff t)).congr_deriv (mul_comm _ _))
    exact (hd_t.congr_of_eventuallyEq hZ_t).deriv
  have hdL : HasDerivAt L (-μ₀ / z ^ 2 - μ₁ / (z - 1) ^ 2) z :=
    hasDerivAt_log_deriv_L μ₀ μ₁ ν z hz0 hz1
  have hd_prod1 : HasDerivAt (fun t ↦ -L t * Finv t)
      (-(-μ₀ / z ^ 2 - μ₁ / (z - 1) ^ 2) * Finv z + -L z * (-L z * Finv z)) z :=
    hdL.neg.mul (hFinv_deriv z hzS)
  have hd_Yc1 : HasDerivAt (fun t ↦ Y (p.y₀ + Δy * t)) (Δy * deriv Y (p.y₀ + Δy * z)) z :=
    (hY1.hasDerivAt.comp z (haff z)).congr_deriv (mul_comm _ _)
  have hd_dYc : HasDerivAt (fun t ↦ Δy * deriv Y (p.y₀ + Δy * t))
      (Δy ^ 2 * deriv (deriv Y) (p.y₀ + Δy * z)) z := by
    have hd_comp := (hY2.hasDerivAt.comp z (haff z)).const_mul Δy
    exact hd_comp.congr_deriv (by ring)
  have hddZ_aux : HasDerivAt
      (fun t ↦ (-L t * Finv t) * Y (p.y₀ + Δy * t) + Finv t * (Δy * deriv Y (p.y₀ + Δy * t)))
      ((-(-μ₀ / z ^ 2 - μ₁ / (z - 1) ^ 2) * Finv z + -L z * (-L z * Finv z)) *
          Y (p.y₀ + Δy * z) + (-L z * Finv z) * (Δy * deriv Y (p.y₀ + Δy * z)) +
        ((-L z * Finv z) * (Δy * deriv Y (p.y₀ + Δy * z)) +
          Finv z * (Δy ^ 2 * deriv (deriv Y) (p.y₀ + Δy * z)))) z :=
    (hd_prod1.mul hd_Yc1).add ((hFinv_deriv z hzS).mul hd_dYc)
  have hddZ : HasDerivAt (deriv Z)
      ((-(-μ₀ / z ^ 2 - μ₁ / (z - 1) ^ 2) * Finv z + -L z * (-L z * Finv z)) *
          Y (p.y₀ + Δy * z) + (-L z * Finv z) * (Δy * deriv Y (p.y₀ + Δy * z)) +
        ((-L z * Finv z) * (Δy * deriv Y (p.y₀ + Δy * z)) +
          Finv z * (Δy ^ 2 * deriv (deriv Y) (p.y₀ + Δy * z)))) z :=
    hddZ_aux.congr_of_eventuallyEq hdZ_ev
  refine ⟨hZ1.differentiableAt, hddZ.differentiableAt, ?_⟩
  rw [hZ_eq z hzS, hZ1.deriv, hddZ.deriv]
  set y := p.y₀ + Δy * z
  have hy0 : y - p.y₀ = Δy * z := by dsimp only [y]; ring
  have hy1 : y - p.y₁ = Δy * (z - 1) := by dsimp only [y, Δy]; ring
  dsimp only [shomotopicCoeffs] at *
  have hYode' : 1 * deriv (deriv Y) y +
      (p.A₀ / (Δy * z) + p.A₁ / (Δy * (z - 1)) + p.E) * deriv Y y +
      (p.C₀ / (Δy * z) + p.C₁ / (Δy * (z - 1)) + p.B₀ / (Δy * z) ^ 2 +
        p.B₁ / (Δy * (z - 1)) ^ 2 + p.D) * Y y = 0 := by
    simpa [hy0, hy1] using hYode
  dsimp only [L]
  have hid :
      1 * ((-(-μ₀ / z ^ 2 - μ₁ / (z - 1) ^ 2) * Finv z +
            -(ν + μ₀ / z + μ₁ / (z - 1)) * (-(ν + μ₀ / z + μ₁ / (z - 1)) * Finv z)) * Y y +
          -(ν + μ₀ / z + μ₁ / (z - 1)) * Finv z * (Δy * deriv Y y) +
        (-(ν + μ₀ / z + μ₁ / (z - 1)) * Finv z * (Δy * deriv Y y) +
          Finv z * (Δy ^ 2 * deriv (deriv Y) y))) +
      ((p.A₀ + 2 * μ₀) / (z - 0) + (p.A₁ + 2 * μ₁) / (z - 1) + (p.E * Δy + 2 * ν)) *
        (-(ν + μ₀ / z + μ₁ / (z - 1)) * Finv z * Y y + Finv z * (Δy * deriv Y y)) +
      (((p.C₀ + μ₀ * p.E) * Δy + ν * (p.A₀ + 2 * μ₀) - (μ₀ * p.A₁ + μ₁ * p.A₀ + 2 * μ₀ * μ₁)) /
          (z - 0) +
        ((p.C₁ + μ₁ * p.E) * Δy + ν * (p.A₁ + 2 * μ₁) + (μ₀ * p.A₁ + μ₁ * p.A₀ + 2 * μ₀ * μ₁)) /
          (z - 1) +
        (p.B₀ + μ₀ * (p.A₀ + μ₀ - 1)) / (z - 0) ^ 2 +
        (p.B₁ + μ₁ * (p.A₁ + μ₁ - 1)) / (z - 1) ^ 2 +
        (p.D * Δy ^ 2 + ν * p.E * Δy + ν ^ 2)) * (Finv z * Y y) =
      (Finv z * Δy ^ 2) *
        (1 * deriv (deriv Y) y +
          (p.A₀ / (Δy * z) + p.A₁ / (Δy * (z - 1)) + p.E) * deriv Y y +
          (p.C₀ / (Δy * z) + p.C₁ / (Δy * (z - 1)) + p.B₀ / (Δy * z) ^ 2 +
            p.B₁ / (Δy * (z - 1)) ^ 2 + p.D) * Y y) := by
    field_simp [hdiff, hz0, hz1]
    ring
  rw [hid, hYode', mul_zero]

private lemma shomotopic_backward (p : GenericCheCoeffs) (μ₀ μ₁ ν : ℂ)
    {Y Z : ℂ → ℂ} {S : Set ℂ} (hS : IsOpen S) (hdiff : p.y₁ - p.y₀ ≠ 0)
    (hSlit0 : ∀ z ∈ S, z ∈ Complex.slitPlane)
    (hSlit1 : ∀ z ∈ S, z - 1 ∈ Complex.slitPlane)
    (hYZ : ∀ z ∈ S, Y (p.y₀ + (p.y₁ - p.y₀) * z) =
      Complex.exp (ν * z) * z ^ μ₀ * (z - 1) ^ μ₁ * Z z)
    (hZ : IsGenericCheSolOn (shomotopicCoeffs p μ₀ μ₁ ν) Z S) :
    IsGenericCheSolOn p Y ((fun z ↦ p.y₀ + (p.y₁ - p.y₀) * z) '' S) := by
  rintro y ⟨⟨z, hzS, rfl⟩, hy_ne⟩
  have hz0_sl : z ∈ Complex.slitPlane := hSlit0 z hzS
  have hz1_sl : z - 1 ∈ Complex.slitPlane := hSlit1 z hzS
  have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero hz0_sl
  have hz1 : z - 1 ≠ 0 := Complex.slitPlane_ne_zero hz1_sl
  have hz_mem : z ∈ S \ {0, 1} :=
    ⟨hzS, by rintro (rfl | rfl) <;> [exact hz0 rfl; exact hz1 (sub_self 1)]⟩
  obtain ⟨hZ1, hZ2, hZode⟩ := hZ z hz_mem
  set Δy : ℂ := p.y₁ - p.y₀
  set F : ℂ → ℂ := fun t ↦ Complex.exp (ν * t) * t ^ μ₀ * (t - 1) ^ μ₁
  set L : ℂ → ℂ := fun t ↦ ν + μ₀ / t + μ₁ / (t - 1)
  set inv : ℂ → ℂ := fun w ↦ (w - p.y₀) / Δy
  have hinv_aff : ∀ w : ℂ, p.y₀ + Δy * inv w = w := fun w ↦ by
    dsimp only [inv]; field_simp [hdiff]; ring
  have hinv_z : inv (p.y₀ + Δy * z) = z := by
    dsimp only [inv]; field_simp [hdiff]; ring
  have hinv_cont : Continuous inv := (continuous_id.sub continuous_const).div_const Δy
  have hinv_deriv : ∀ w : ℂ, HasDerivAt inv (1 / Δy) w := fun w ↦
    ((hasDerivAt_id w).sub_const p.y₀).div_const Δy
  have hY_on : ∀ w ∈ inv ⁻¹' S, Y w = F (inv w) * Z (inv w) := fun w hw ↦ by
    simpa only [hinv_aff w] using hYZ (inv w) hw
  have hw_pre : p.y₀ + Δy * z ∈ inv ⁻¹' S := by simpa only [Set.mem_preimage, hinv_z] using hzS
  have hpre_open : IsOpen (inv ⁻¹' S) := hS.preimage hinv_cont
  have hY_ev : Y =ᶠ[𝓝 (p.y₀ + Δy * z)] fun w ↦ F (inv w) * Z (inv w) :=
    Filter.eventually_of_mem (hpre_open.mem_nhds hw_pre) hY_on
  have hF_deriv : ∀ t ∈ S, HasDerivAt F (L t * F t) t := fun t ht ↦
    hasDerivAt_shomotopic_factor μ₀ μ₁ ν t (hSlit0 t ht) (hSlit1 t ht)
  have hd_prod : HasDerivAt (fun t ↦ F t * Z t) (L z * F z * Z z + F z * deriv Z z) z :=
    (hF_deriv z hzS).mul hZ1.hasDerivAt
  have hd_prod_at : HasDerivAt (fun t ↦ F t * Z t)
      (L z * F z * Z z + F z * deriv Z z) (inv (p.y₀ + Δy * z)) :=
    hinv_z.symm ▸ hd_prod
  have hdY_at : HasDerivAt Y ((L z * F z * Z z + F z * deriv Z z) * (1 / Δy)) (p.y₀ + Δy * z) :=
    (hd_prod_at.comp (p.y₀ + Δy * z) (hinv_deriv (p.y₀ + Δy * z))).congr_of_eventuallyEq hY_ev
  have hdY_ev : deriv Y =ᶠ[𝓝 (p.y₀ + Δy * z)]
      fun w ↦ (L (inv w) * F (inv w) * Z (inv w) + F (inv w) * deriv Z (inv w)) * (1 / Δy) := by
    have hS01_open : IsOpen (S \ {0, 1}) :=
      hS.sdiff (Set.toFinite ({0, 1} : Set ℂ)).isClosed
    have hev_pre : inv ⁻¹' (S \ {0, 1}) ∈ 𝓝 (p.y₀ + Δy * z) :=
      (hS01_open.preimage hinv_cont).mem_nhds
        (by simpa only [Set.mem_preimage, hinv_z] using hz_mem)
    filter_upwards [hev_pre] with w hw_t
    have hZ_w := (hZ (inv w) hw_t).1
    have hY_w : Y =ᶠ[𝓝 w] fun u ↦ F (inv u) * Z (inv u) :=
      Filter.eventually_of_mem (hpre_open.mem_nhds hw_t.1) hY_on
    have hFz : HasDerivAt F (L (inv w) * F (inv w)) (inv w) := hF_deriv (inv w) hw_t.1
    have hc := (hFz.mul hZ_w.hasDerivAt).comp w (hinv_deriv w)
    exact (hc.congr_of_eventuallyEq hY_w).deriv
  have hdL : HasDerivAt L (-μ₀ / z ^ 2 - μ₁ / (z - 1) ^ 2) z :=
    hasDerivAt_log_deriv_L μ₀ μ₁ ν z hz0 hz1
  have hdd_t : HasDerivAt (fun t ↦ (L t * F t * Z t + F t * deriv Z t) * (1 / Δy))
      ((((-μ₀ / z ^ 2 - μ₁ / (z - 1) ^ 2) * F z + L z * (L z * F z)) * Z z +
          L z * F z * deriv Z z + (L z * F z * deriv Z z + F z * deriv (deriv Z) z)) * (1 / Δy))
      z :=
    (((hdL.mul (hF_deriv z hzS)).mul hZ1.hasDerivAt).add
      ((hF_deriv z hzS).mul hZ2.hasDerivAt)).mul_const (1 / Δy)
  have hdd_t_at : HasDerivAt (fun t ↦ (L t * F t * Z t + F t * deriv Z t) * (1 / Δy))
      ((((-μ₀ / z ^ 2 - μ₁ / (z - 1) ^ 2) * F z + L z * (L z * F z)) * Z z +
          L z * F z * deriv Z z + (L z * F z * deriv Z z + F z * deriv (deriv Z) z)) * (1 / Δy))
      (inv (p.y₀ + Δy * z)) :=
    hinv_z.symm ▸ hdd_t
  have hddY : HasDerivAt (deriv Y)
      (((((-μ₀ / z ^ 2 - μ₁ / (z - 1) ^ 2) * F z + L z * (L z * F z)) * Z z +
          L z * F z * deriv Z z + (L z * F z * deriv Z z + F z * deriv (deriv Z) z)) *
        (1 / Δy)) * (1 / Δy)) (p.y₀ + Δy * z) :=
    (hdd_t_at.comp (p.y₀ + Δy * z) (hinv_deriv (p.y₀ + Δy * z))).congr_of_eventuallyEq hdY_ev
  refine ⟨hdY_at.differentiableAt, hddY.differentiableAt, ?_⟩
  rw [hYZ z hzS, hdY_at.deriv, hddY.deriv]
  set y := p.y₀ + Δy * z
  have hy0 : y - p.y₀ = Δy * z := by dsimp only [y]; ring
  have hy1 : y - p.y₁ = Δy * (z - 1) := by dsimp only [y, Δy]; ring
  dsimp only
  rw [hy0, hy1]
  dsimp only [shomotopicCoeffs] at hZode
  have hZode' : 1 * deriv (deriv Z) z +
      ((p.A₀ + 2 * μ₀) / z + (p.A₁ + 2 * μ₁) / (z - 1) + (p.E * Δy + 2 * ν)) * deriv Z z +
      (((p.C₀ + μ₀ * p.E) * Δy + ν * (p.A₀ + 2 * μ₀) - (μ₀ * p.A₁ + μ₁ * p.A₀ + 2 * μ₀ * μ₁)) /
          z +
        ((p.C₁ + μ₁ * p.E) * Δy + ν * (p.A₁ + 2 * μ₁) + (μ₀ * p.A₁ + μ₁ * p.A₀ + 2 * μ₀ * μ₁)) /
          (z - 1) +
        (p.B₀ + μ₀ * (p.A₀ + μ₀ - 1)) / z ^ 2 +
        (p.B₁ + μ₁ * (p.A₁ + μ₁ - 1)) / (z - 1) ^ 2 +
        (p.D * Δy ^ 2 + ν * p.E * Δy + ν ^ 2)) * Z z = 0 := by
    simpa only [sub_zero] using hZode
  dsimp only [L]
  have hid :
      1 * ((((-μ₀ / z ^ 2 - μ₁ / (z - 1) ^ 2) * F z +
            (ν + μ₀ / z + μ₁ / (z - 1)) * ((ν + μ₀ / z + μ₁ / (z - 1)) * F z)) * Z z +
          (ν + μ₀ / z + μ₁ / (z - 1)) * F z * deriv Z z +
          ((ν + μ₀ / z + μ₁ / (z - 1)) * F z * deriv Z z + F z * deriv (deriv Z) z)) *
          (1 / Δy) * (1 / Δy)) +
      (p.A₀ / (Δy * z) + p.A₁ / (Δy * (z - 1)) + p.E) *
        (((ν + μ₀ / z + μ₁ / (z - 1)) * F z * Z z + F z * deriv Z z) * (1 / Δy)) +
      (p.C₀ / (Δy * z) + p.C₁ / (Δy * (z - 1)) + p.B₀ / (Δy * z) ^ 2 +
        p.B₁ / (Δy * (z - 1)) ^ 2 + p.D) * (F z * Z z) =
      (F z / Δy ^ 2) *
        (1 * deriv (deriv Z) z +
          ((p.A₀ + 2 * μ₀) / z + (p.A₁ + 2 * μ₁) / (z - 1) + (p.E * Δy + 2 * ν)) * deriv Z z +
          (((p.C₀ + μ₀ * p.E) * Δy + ν * (p.A₀ + 2 * μ₀) -
              (μ₀ * p.A₁ + μ₁ * p.A₀ + 2 * μ₀ * μ₁)) / z +
            ((p.C₁ + μ₁ * p.E) * Δy + ν * (p.A₁ + 2 * μ₁) +
              (μ₀ * p.A₁ + μ₁ * p.A₀ + 2 * μ₀ * μ₁)) / (z - 1) +
            (p.B₀ + μ₀ * (p.A₀ + μ₀ - 1)) / z ^ 2 +
            (p.B₁ + μ₁ * (p.A₁ + μ₁ - 1)) / (z - 1) ^ 2 +
            (p.D * Δy ^ 2 + ν * p.E * Δy + ν ^ 2)) * Z z) := by
    field_simp [hdiff, hz0, hz1]
    ring
  rw [hid, hZode', mul_zero]

/-- Under `z = (y - y₀) / (y₁ - y₀)` (`y₁ ≠ y₀`) and `Y(y(z)) = exp (ν z) z^{μ₀} (z-1)^{μ₁} Z(z)`
on an open set `S` where `z, z - 1 ∈ Complex.slitPlane`, `Y` solves the generic CHE (`p`) iff `Z`
solves the `s`-homotopic transformed CHE (`shomotopicCoeffs p μ₀ μ₁ ν`). -/
theorem isGenericCheSolOn_shomotopic_iff (p : GenericCheCoeffs) (μ₀ μ₁ ν : ℂ)
    {Y Z : ℂ → ℂ} {S : Set ℂ} (hS : IsOpen S) (hdiff : p.y₁ - p.y₀ ≠ 0)
    (hSlit0 : ∀ z ∈ S, z ∈ Complex.slitPlane)
    (hSlit1 : ∀ z ∈ S, z - 1 ∈ Complex.slitPlane)
    (hYZ : ∀ z ∈ S, Y (p.y₀ + (p.y₁ - p.y₀) * z) =
      Complex.exp (ν * z) * z ^ μ₀ * (z - 1) ^ μ₁ * Z z) :
    IsGenericCheSolOn p Y ((fun z ↦ p.y₀ + (p.y₁ - p.y₀) * z) '' S) ↔
      IsGenericCheSolOn (shomotopicCoeffs p μ₀ μ₁ ν) Z S :=
  ⟨shomotopic_forward p μ₀ μ₁ ν hS hdiff hSlit0 hSlit1 hYZ,
    shomotopic_backward p μ₀ μ₁ ν hS hdiff hSlit0 hSlit1 hYZ⟩

/-- Elimination choice `μ_i = (1 - A_i)/2 ± sqrt(((1 - A_i)/2)^2 - B_i)` (`eq:homo_coeff_fix`). -/
noncomputable def homotopicMu (A r_B : ℂ) (sgn : Bool) : ℂ := rhoExp A r_B sgn

/-- Elimination choice `ν = (y₁ - y₀)/2 * (-E ± sqrt(E^2 - 4D))` (`eq:homo_coeff_fix`). -/
noncomputable def homotopicNu (y₀ y₁ E r_E : ℂ) (sgn : Bool) : ℂ :=
  (y₁ - y₀) * sigmaExp E r_E sgn

/-- All 8 sign configurations `(s₀, s₁, s_ν)` eliminate `B_0^{(z)} = B_1^{(z)} = D^{(z)} = 0`. -/
theorem shomotopic_elim_B_D (p : GenericCheCoeffs) {r₀ r₁ r_E : ℂ}
    (hr₀ : r₀ ^ 2 = ((1 - p.A₀) / 2) ^ 2 - p.B₀)
    (hr₁ : r₁ ^ 2 = ((1 - p.A₁) / 2) ^ 2 - p.B₁)
    (hr_E : r_E ^ 2 = p.E ^ 2 - 4 * p.D) (s₀ s₁ s_ν : Bool) :
    let q := shomotopicCoeffs p (homotopicMu p.A₀ r₀ s₀) (homotopicMu p.A₁ r₁ s₁)
      (homotopicNu p.y₀ p.y₁ p.E r_E s_ν)
    q.B₀ = 0 ∧ q.B₁ = 0 ∧ q.D = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [shomotopicCoeffs_B₀, homotopicMu]
    linear_combination rhoExp_quad_eq_zero hr₀ s₀
  · simp only [shomotopicCoeffs_B₁, homotopicMu]
    linear_combination rhoExp_quad_eq_zero hr₁ s₁
  · simp only [shomotopicCoeffs_D, homotopicNu]
    linear_combination (p.y₁ - p.y₀) ^ 2 * sigmaExp_quad_eq_zero hr_E s_ν

/-- Canonical CHE parameter tuple extracted from an `s`-homotopic transformed CHE
(`eq:canonical_par` repaired so `α = C_0^{(z)} + C_1^{(z)}`). -/
def canonicalOfHomotopic (q : GenericCheCoeffs) : CanonicalCheCoeffs where
  gamma := q.A₀
  delta := q.A₁
  epsilon := q.E
  alpha := q.C₀ + q.C₁
  q := q.C₀

@[simp, grind =]
theorem canonicalOfHomotopic_gamma (q : GenericCheCoeffs) :
    (canonicalOfHomotopic q).gamma = q.A₀ := rfl
@[simp, grind =]
theorem canonicalOfHomotopic_delta (q : GenericCheCoeffs) :
    (canonicalOfHomotopic q).delta = q.A₁ := rfl
@[simp, grind =]
theorem canonicalOfHomotopic_epsilon (q : GenericCheCoeffs) :
    (canonicalOfHomotopic q).epsilon = q.E := rfl
@[simp, grind =]
theorem canonicalOfHomotopic_alpha (q : GenericCheCoeffs) :
    (canonicalOfHomotopic q).alpha = q.C₀ + q.C₁ := rfl
@[simp, grind =]
theorem canonicalOfHomotopic_q (q : GenericCheCoeffs) :
    (canonicalOfHomotopic q).q = q.C₀ := rfl

/-- When `y₀ = 0, y₁ = 1` and `B₀ = B₁ = D = 0`, `IsGenericCheSolOn` coincides identically with
`IsCanonicalCheSolOn (canonicalOfHomotopic q)` (`C₀/z + C₁/(z-1) = ((C₀+C₁) z - C₀)/(z(z-1))`). -/
theorem isGenericCheSolOn_iff_canonicalOfHomotopic (q : GenericCheCoeffs)
    (hy₀ : q.y₀ = 0) (hy₁ : q.y₁ = 1) (hB₀ : q.B₀ = 0) (hB₁ : q.B₁ = 0) (hD : q.D = 0)
    (Z : ℂ → ℂ) (S : Set ℂ) :
    IsGenericCheSolOn q Z S ↔ IsCanonicalCheSolOn (canonicalOfHomotopic q) Z S := by
  rw [isGenericCheSolOn_iff, isCanonicalCheSolOn_iff, hy₀, hy₁, hB₀, hB₁, hD]
  refine forall₂_congr fun z hz ↦ ?_
  have hz0 : z ≠ 0 := fun h ↦ hz.2 (by simp [h])
  have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr fun h ↦ hz.2 (by simp [h])
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  have h1 : (fun y ↦ q.A₀ / (y - 0) + q.A₁ / (y - 1) + q.E) z =
      (fun w ↦ (canonicalOfHomotopic q).gamma / w + (canonicalOfHomotopic q).delta / (w - 1) +
        (canonicalOfHomotopic q).epsilon) z := by
    dsimp only
    simp only [sub_zero, canonicalOfHomotopic_gamma, canonicalOfHomotopic_delta,
      canonicalOfHomotopic_epsilon]
  have h2 : (fun y ↦ q.C₀ / (y - 0) + q.C₁ / (y - 1) + 0 / (y - 0) ^ 2 + 0 / (y - 1) ^ 2 + 0) z =
      (fun w ↦ ((canonicalOfHomotopic q).alpha * w - (canonicalOfHomotopic q).q) /
        (w * (w - 1))) z := by
    dsimp only
    simp only [sub_zero, zero_div, add_zero, canonicalOfHomotopic_alpha, canonicalOfHomotopic_q]
    field_simp [hz0, hz1]
    ring
  rw [h1, h2]

/-- Combined elimination + canonical CHE equivalence for any of the 8 configurations `(s₀, s₁, s_ν)`
(`eq:homo_coeff_fix`–`eq:canonical_par`). -/
theorem canonicalOfHomotopic_spec (p : GenericCheCoeffs) {r₀ r₁ r_E : ℂ}
    (hr₀ : r₀ ^ 2 = ((1 - p.A₀) / 2) ^ 2 - p.B₀)
    (hr₁ : r₁ ^ 2 = ((1 - p.A₁) / 2) ^ 2 - p.B₁)
    (hr_E : r_E ^ 2 = p.E ^ 2 - 4 * p.D) (s₀ s₁ s_ν : Bool)
    {Y Z : ℂ → ℂ} {S : Set ℂ} (hS : IsOpen S) (hdiff : p.y₁ - p.y₀ ≠ 0)
    (hSlit0 : ∀ z ∈ S, z ∈ Complex.slitPlane)
    (hSlit1 : ∀ z ∈ S, z - 1 ∈ Complex.slitPlane)
    (hYZ : ∀ z ∈ S, Y (p.y₀ + (p.y₁ - p.y₀) * z) =
      Complex.exp (homotopicNu p.y₀ p.y₁ p.E r_E s_ν * z) *
        z ^ homotopicMu p.A₀ r₀ s₀ * (z - 1) ^ homotopicMu p.A₁ r₁ s₁ * Z z) :
    IsGenericCheSolOn p Y ((fun z ↦ p.y₀ + (p.y₁ - p.y₀) * z) '' S) ↔
      IsCanonicalCheSolOn
        (canonicalOfHomotopic (shomotopicCoeffs p (homotopicMu p.A₀ r₀ s₀)
          (homotopicMu p.A₁ r₁ s₁) (homotopicNu p.y₀ p.y₁ p.E r_E s_ν))) Z S := by
  have hBD := shomotopic_elim_B_D p hr₀ hr₁ hr_E s₀ s₁ s_ν
  rw [isGenericCheSolOn_shomotopic_iff p _ _ _ hS hdiff hSlit0 hSlit1 hYZ]
  exact isGenericCheSolOn_iff_canonicalOfHomotopic _ rfl rfl hBD.1 hBD.2.1 hBD.2.2 Z S

/-- Canonical characteristic exponents at `z = 0, 1` (`eq:CharExp_rho`):
`ϱ₀⁺ = 1 - γ, ϱ₁⁺ = 1 - δ, ϱ₀⁻ = ϱ₁⁻ = 0`. -/
theorem canonical_rhoExp (c : CanonicalCheCoeffs) :
    rhoExp c.gamma ((1 - c.gamma) / 2) true = 1 - c.gamma ∧
    rhoExp c.gamma ((1 - c.gamma) / 2) false = 0 ∧
    rhoExp c.delta ((1 - c.delta) / 2) true = 1 - c.delta ∧
    rhoExp c.delta ((1 - c.delta) / 2) false = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [rhoExp_def, signVal_true, one_mul]; ring
  · simp only [rhoExp_def, signVal_false]; ring
  · simp only [rhoExp_def, signVal_true, one_mul]; ring
  · simp only [rhoExp_def, signVal_false]; ring

/-- Canonical asymptotic exponents (`eq:CharExp_sigeta`): `ς⁺ = 0, ς⁻ = -ε`, and
`η⁺ = α/ε, η⁻ = γ + δ - α/ε` (choosing `r_E = ε` for `E = ε, D = 0`). -/
theorem canonical_sigma_eta_Exp (c : CanonicalCheCoeffs) (hε : c.epsilon ≠ 0) :
    let q : GenericCheCoeffs := ⟨0, 1, c.gamma, c.delta, 0, 0, c.q, c.alpha - c.q, 0, c.epsilon⟩
    sigmaExp q.E c.epsilon true = 0 ∧
    sigmaExp q.E c.epsilon false = -c.epsilon ∧
    etaExp q c.epsilon true = c.alpha / c.epsilon ∧
    etaExp q c.epsilon false = c.gamma + c.delta - c.alpha / c.epsilon := by
  intro q
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [q, sigmaExp_def, signVal_true, one_mul]; ring
  · simp only [q, sigmaExp_def, signVal_false]; ring
  · simp only [q, etaExp_def, signVal_true]
    field_simp [hε]
    ring
  · simp only [q, etaExp_def, signVal_false]
    field_simp [hε]
    ring

/-! ### Alternative Compactified Form (`σ = 1 / y`) and Regularity at Infinity -/

/-- Parameter tuple for the compactified confluent Heun form (`eq:CHE_compact`, L456–L457).
Note: `E_j, D_j` use `1`-based pole orders `(σ - σ₂)^{-j}` as in `eq:CHE_compact`. -/
@[ext]
structure CompactCheCoeffs where
  /-- First finite regular singular point `σ₀`. -/
  σ₀ : ℂ
  /-- Second finite regular singular point `σ₁`. -/
  σ₁ : ℂ
  /-- Compactified infinity point `σ₂`. -/
  σ₂ : ℂ
  /-- First-order pole residue `A₀^{(σ)}` at `σ₀`. -/
  A₀ : ℂ
  /-- First-order pole residue `A₁^{(σ)}` at `σ₁`. -/
  A₁ : ℂ
  /-- Second-order pole coefficient `B₀^{(σ)}` at `σ₀`. -/
  B₀ : ℂ
  /-- Second-order pole coefficient `B₁^{(σ)}` at `σ₁`. -/
  B₁ : ℂ
  /-- First-order potential residue `C₀^{(σ)}` at `σ₀`. -/
  C₀ : ℂ
  /-- First-order potential residue `C₁^{(σ)}` at `σ₁`. -/
  C₁ : ℂ
  /-- First-order damping pole coefficient `E₁^{(σ)}` at `σ₂`. -/
  E₁ : ℂ
  /-- Second-order damping pole coefficient `E₂^{(σ)}` at `σ₂`. -/
  E₂ : ℂ
  /-- First-order potential pole coefficient `D₁^{(σ)}` at `σ₂`. -/
  D₁ : ℂ
  /-- Second-order potential pole coefficient `D₂^{(σ)}` at `σ₂`. -/
  D₂ : ℂ
  /-- Third-order potential pole coefficient `D₃^{(σ)}` at `σ₂`. -/
  D₃ : ℂ
  /-- Fourth-order potential pole coefficient `D₄^{(σ)}` at `σ₂`. -/
  D₄ : ℂ

/-- Solution predicate for the alternative compactified CHE (`eq:CHE_compact`, L456–L457) on
`S \ {σ₀, σ₁, σ₂}`. -/
def IsCompactCheSolOn (p : CompactCheCoeffs) (Υ : ℂ → ℂ) (S : Set ℂ) : Prop :=
  ODE.IsSecondOrderLinearODESolOn (fun _ ↦ 1)
    (fun σ ↦ p.A₀ / (σ - p.σ₀) + p.A₁ / (σ - p.σ₁) +
      p.E₁ / (σ - p.σ₂) + p.E₂ / (σ - p.σ₂) ^ 2)
    (fun σ ↦ p.C₀ / (σ - p.σ₀) + p.B₀ / (σ - p.σ₀) ^ 2 +
      p.C₁ / (σ - p.σ₁) + p.B₁ / (σ - p.σ₁) ^ 2 +
      p.D₁ / (σ - p.σ₂) + p.D₂ / (σ - p.σ₂) ^ 2 +
      p.D₃ / (σ - p.σ₂) ^ 3 + p.D₄ / (σ - p.σ₂) ^ 4)
    Υ (S \ {p.σ₀, p.σ₁, p.σ₂})

theorem isCompactCheSolOn_def (p : CompactCheCoeffs) (Υ : ℂ → ℂ) (S : Set ℂ) :
    IsCompactCheSolOn p Υ S =
      ODE.IsSecondOrderLinearODESolOn (fun _ ↦ 1)
        (fun σ ↦ p.A₀ / (σ - p.σ₀) + p.A₁ / (σ - p.σ₁) +
          p.E₁ / (σ - p.σ₂) + p.E₂ / (σ - p.σ₂) ^ 2)
        (fun σ ↦ p.C₀ / (σ - p.σ₀) + p.B₀ / (σ - p.σ₀) ^ 2 +
          p.C₁ / (σ - p.σ₁) + p.B₁ / (σ - p.σ₁) ^ 2 +
          p.D₁ / (σ - p.σ₂) + p.D₂ / (σ - p.σ₂) ^ 2 +
          p.D₃ / (σ - p.σ₂) ^ 3 + p.D₄ / (σ - p.σ₂) ^ 4)
        Υ (S \ {p.σ₀, p.σ₁, p.σ₂}) := rfl

@[simp, grind =]
theorem isCompactCheSolOn_iff (p : CompactCheCoeffs) (Υ : ℂ → ℂ) (S : Set ℂ) :
    IsCompactCheSolOn p Υ S ↔
      ODE.IsSecondOrderLinearODESolOn (fun _ ↦ 1)
        (fun σ ↦ p.A₀ / (σ - p.σ₀) + p.A₁ / (σ - p.σ₁) +
          p.E₁ / (σ - p.σ₂) + p.E₂ / (σ - p.σ₂) ^ 2)
        (fun σ ↦ p.C₀ / (σ - p.σ₀) + p.B₀ / (σ - p.σ₀) ^ 2 +
          p.C₁ / (σ - p.σ₁) + p.B₁ / (σ - p.σ₁) ^ 2 +
          p.D₁ / (σ - p.σ₂) + p.D₂ / (σ - p.σ₂) ^ 2 +
          p.D₃ / (σ - p.σ₂) ^ 3 + p.D₄ / (σ - p.σ₂) ^ 4)
        Υ (S \ {p.σ₀, p.σ₁, p.σ₂}) := Iff.rfl

/-- Four algebraic regularity conditions (`eq:cond_Allternative_Heun`, L462–L464) ensuring `σ = ∞`
is an ordinary point of `IsCompactCheSolOn`. -/
def SatisfiesInfRegularity (p : CompactCheCoeffs) : Prop :=
  p.A₀ + p.A₁ + p.E₁ = 2 ∧
  p.C₀ + p.C₁ + p.D₁ = 0 ∧
  p.B₀ + p.B₁ + p.D₂ + p.C₀ * p.σ₀ + p.C₁ * p.σ₁ + p.σ₂ * p.D₁ = 0 ∧
  2 * p.B₀ * p.σ₀ + 2 * p.B₁ * p.σ₁ + p.C₀ * p.σ₀ ^ 2 + p.C₁ * p.σ₁ ^ 2 +
    p.σ₂ ^ 2 * p.D₁ + 2 * p.σ₂ * p.D₂ + p.D₃ = 0

@[simp, grind =]
theorem satisfiesInfRegularity_iff (p : CompactCheCoeffs) :
    SatisfiesInfRegularity p ↔
      p.A₀ + p.A₁ + p.E₁ = 2 ∧
      p.C₀ + p.C₁ + p.D₁ = 0 ∧
      p.B₀ + p.B₁ + p.D₂ + p.C₀ * p.σ₀ + p.C₁ * p.σ₁ + p.σ₂ * p.D₁ = 0 ∧
      2 * p.B₀ * p.σ₀ + 2 * p.B₁ * p.σ₁ + p.C₀ * p.σ₀ ^ 2 + p.C₁ * p.σ₁ ^ 2 +
        p.σ₂ ^ 2 * p.D₁ + 2 * p.σ₂ * p.D₂ + p.D₃ = 0 := Iff.rfl

/-- Exact compactified CHE coefficients induced from `GenericCheCoeffs` (`y₀, y₁ ≠ 0`) under the
inversion `σ = 1 / y` (`eq:compact_y_sig`–`eq:CHE_compact`). -/
noncomputable def compactOfGeneric (p : GenericCheCoeffs) : CompactCheCoeffs where
  σ₀ := 1 / p.y₀
  σ₁ := 1 / p.y₁
  σ₂ := 0
  A₀ := p.A₀
  A₁ := p.A₁
  B₀ := p.B₀
  B₁ := p.B₁
  C₀ := -p.C₀ * p.y₀ ^ 2 - 2 * p.B₀ * p.y₀
  C₁ := -p.C₁ * p.y₁ ^ 2 - 2 * p.B₁ * p.y₁
  E₁ := 2 - p.A₀ - p.A₁
  E₂ := -p.E
  D₁ := p.C₀ * p.y₀ ^ 2 + p.C₁ * p.y₁ ^ 2 + 2 * p.B₀ * p.y₀ + 2 * p.B₁ * p.y₁
  D₂ := p.C₀ * p.y₀ + p.C₁ * p.y₁ + p.B₀ + p.B₁
  D₃ := p.C₀ + p.C₁
  D₄ := p.D

@[simp, grind =] theorem compactOfGeneric_σ₀ (p : GenericCheCoeffs) :
    (compactOfGeneric p).σ₀ = 1 / p.y₀ := rfl
@[simp, grind =] theorem compactOfGeneric_σ₁ (p : GenericCheCoeffs) :
    (compactOfGeneric p).σ₁ = 1 / p.y₁ := rfl
@[simp, grind =] theorem compactOfGeneric_σ₂ (p : GenericCheCoeffs) :
    (compactOfGeneric p).σ₂ = 0 := rfl

/-- The compactified CHE obtained via `σ = 1 / y` automatically satisfies all four regularity
conditions (`eq:cond_Allternative_Heun`) at `σ = ∞`. -/
theorem compactOfGeneric_satisfiesInfRegularity (p : GenericCheCoeffs)
    (hy₀ : p.y₀ ≠ 0) (hy₁ : p.y₁ ≠ 0) :
    SatisfiesInfRegularity (compactOfGeneric p) := by
  simp only [satisfiesInfRegularity_iff, compactOfGeneric]
  refine ⟨by ring, by ring, ?_, ?_⟩
  · field_simp [hy₀, hy₁]; ring
  · field_simp [hy₀, hy₁]; ring

/-- Under `σ = 1 / y`, `Y(y) = Υ(1 / y)` solves `IsGenericCheSolOn p Y (Inv.inv '' S)` iff `Υ`
solves `IsCompactCheSolOn (compactOfGeneric p) Υ S` on open `S` (`y₀, y₁ ≠ 0`). -/
theorem isGenericCheSolOn_inv_compact_iff (p : GenericCheCoeffs)
    (hy₀ : p.y₀ ≠ 0) (hy₁ : p.y₁ ≠ 0) {Y Υ : ℂ → ℂ} {S : Set ℂ} (hS : IsOpen S)
    (hYΥ : ∀ σ ∈ S \ {1 / p.y₀, 1 / p.y₁, 0}, Y (1 / σ) = Υ σ) :
    IsGenericCheSolOn p Y ((fun σ : ℂ ↦ 1 / σ) '' (S \ {1 / p.y₀, 1 / p.y₁, 0})) ↔
      IsCompactCheSolOn (compactOfGeneric p) Υ S := by
  set S₀ : Set ℂ := S \ {1 / p.y₀, 1 / p.y₁, 0}
  have hS₀_open : IsOpen S₀ :=
    hS.sdiff (Set.toFinite ({1 / p.y₀, 1 / p.y₁, 0} : Set ℂ)).isClosed
  have hinv_diff : ∀ σ ∈ S₀, HasDerivAt (fun t : ℂ ↦ 1 / t) (-1 / σ ^ 2) σ := fun σ hσ ↦ by
    have hσ0 : σ ≠ 0 := fun h ↦ hσ.2 (by simp [h])
    have heq : (fun t : ℂ ↦ t⁻¹) = fun t : ℂ ↦ 1 / t := funext fun t ↦ (one_div t).symm
    have h := (hasDerivAt_inv hσ0).congr_deriv (show -(σ ^ 2)⁻¹ = -1 / σ ^ 2 by ring)
    exact heq ▸ h
  constructor
  · intro hY σ hσ
    have hσ0 : σ ≠ 0 := fun h ↦ hσ.2 (by simp [h])
    have hσs₀ : σ ≠ 1 / p.y₀ := fun h ↦ hσ.2 (by simp [h])
    have hσs₁ : σ ≠ 1 / p.y₁ := fun h ↦ hσ.2 (by simp [h])
    have hσS₀ : σ ∈ S₀ := ⟨hσ.1, fun h ↦ by
      rcases h with rfl | rfl | rfl <;> contradiction⟩
    have hy_mem : 1 / σ ∈ ((fun t : ℂ ↦ 1 / t) '' S₀) \ {p.y₀, p.y₁} := by
      refine ⟨⟨σ, hσS₀, rfl⟩, ?_⟩
      rintro (hy | hy)
      · exact hσs₀ (by rw [← hy, one_div_one_div])
      · exact hσs₁ (by rw [← hy, one_div_one_div])
    obtain ⟨hY1, hY2, hYode⟩ := hY (1 / σ) hy_mem
    have hΥ_ev : Υ =ᶠ[𝓝 σ] fun t ↦ Y (1 / t) :=
      Filter.eventually_of_mem (hS₀_open.mem_nhds hσS₀) fun t ht ↦ (hYΥ t ht).symm
    have hdΥ1 : HasDerivAt Υ ((-1 / σ ^ 2) * deriv Y (1 / σ)) σ := by
      have hc := (hY1.hasDerivAt.comp σ (hinv_diff σ hσS₀)).congr_deriv (mul_comm _ _)
      exact hc.congr_of_eventuallyEq hΥ_ev
    have hdΥ_ev : deriv Υ =ᶠ[𝓝 σ] fun t ↦ (-1 / t ^ 2) * deriv Y (1 / t) := by
      filter_upwards [hS₀_open.mem_nhds hσS₀] with t ht
      have hts₀ : t ≠ 1 / p.y₀ := fun h ↦ ht.2 (by simp [h])
      have hts₁ : t ≠ 1 / p.y₁ := fun h ↦ ht.2 (by simp [h])
      have hty : 1 / t ∈ ((fun w : ℂ ↦ 1 / w) '' S₀) \ {p.y₀, p.y₁} := by
        refine ⟨⟨t, ht, rfl⟩, ?_⟩
        rintro (hy | hy)
        · exact hts₀ (by rw [← hy, one_div_one_div])
        · exact hts₁ (by rw [← hy, one_div_one_div])
      have hYt := (hY (1 / t) hty).1
      have hΥ_t : Υ =ᶠ[𝓝 t] fun w ↦ Y (1 / w) :=
        Filter.eventually_of_mem (hS₀_open.mem_nhds ht) fun w hw ↦ (hYΥ w hw).symm
      exact ((hYt.hasDerivAt.comp t (hinv_diff t ht)).congr_deriv
        (mul_comm _ _) |>.congr_of_eventuallyEq hΥ_t).deriv
    have hd_inv2 : HasDerivAt (fun t : ℂ ↦ -1 / t ^ 2) (2 / σ ^ 3) σ := by
      have hsq : HasDerivAt (fun t : ℂ ↦ t ^ 2) (2 * σ) σ := by
        simpa using hasDerivAt_pow 2 σ
      have hq := (hasDerivAt_const σ (-1 : ℂ)).div hsq (pow_ne_zero 2 hσ0)
      refine hq.congr_deriv ?_
      field_simp [hσ0]
      ring
    have hdd_mul : HasDerivAt (fun t ↦ (-1 / t ^ 2) * deriv Y (1 / t))
        ((2 / σ ^ 3) * deriv Y (1 / σ) +
          (-1 / σ ^ 2) * ((-1 / σ ^ 2) * deriv (deriv Y) (1 / σ))) σ :=
      hd_inv2.mul ((hY2.hasDerivAt.comp σ (hinv_diff σ hσS₀)).congr_deriv (mul_comm _ _))
    have hddΥ : HasDerivAt (deriv Υ)
        ((2 / σ ^ 3) * deriv Y (1 / σ) +
          (-1 / σ ^ 2) * ((-1 / σ ^ 2) * deriv (deriv Y) (1 / σ))) σ :=
      hdd_mul.congr_of_eventuallyEq hdΥ_ev
    refine ⟨hdΥ1.differentiableAt, hddΥ.differentiableAt, ?_⟩
    rw [← hYΥ σ hσS₀, hdΥ1.deriv, hddΥ.deriv]
    have hyσ₀ : 1 / σ - p.y₀ ≠ 0 := sub_ne_zero.mpr fun h ↦ hσs₀ (by rw [← h, one_div_one_div])
    have hyσ₁ : 1 / σ - p.y₁ ≠ 0 := sub_ne_zero.mpr fun h ↦ hσs₁ (by rw [← h, one_div_one_div])
    have h1y0 : 1 - σ * p.y₀ ≠ 0 := fun h ↦ hyσ₀ (by
      calc 1 / σ - p.y₀ = (1 - σ * p.y₀) / σ := by field_simp [hσ0]
        _ = 0 := by rw [h, zero_div])
    have h1y1 : 1 - σ * p.y₁ ≠ 0 := fun h ↦ hyσ₁ (by
      calc 1 / σ - p.y₁ = (1 - σ * p.y₁) / σ := by field_simp [hσ0]
        _ = 0 := by rw [h, zero_div])
    have hσy0 : σ * p.y₀ - 1 ≠ 0 := fun h ↦ h1y0 (by linear_combination -h)
    have hσy1 : σ * p.y₁ - 1 ≠ 0 := fun h ↦ h1y1 (by linear_combination -h)
    have hr0 : 1 / σ - p.y₀ = (1 - σ * p.y₀) / σ := by field_simp [hσ0]
    have hr1 : 1 / σ - p.y₁ = (1 - σ * p.y₁) / σ := by field_simp [hσ0]
    have hs0 : σ - 1 / p.y₀ = (σ * p.y₀ - 1) / p.y₀ := by field_simp [hy₀]
    have hs1 : σ - 1 / p.y₁ = (σ * p.y₁ - 1) / p.y₁ := by field_simp [hy₁]
    dsimp only [compactOfGeneric]
    simp only [sub_zero]
    have hYode' :
        1 * deriv (deriv Y) (1 / σ) +
          (p.A₀ / ((1 - σ * p.y₀) / σ) + p.A₁ / ((1 - σ * p.y₁) / σ) + p.E) *
            deriv Y (1 / σ) +
          (p.C₀ / ((1 - σ * p.y₀) / σ) + p.C₁ / ((1 - σ * p.y₁) / σ) +
            p.B₀ / ((1 - σ * p.y₀) / σ) ^ 2 + p.B₁ / ((1 - σ * p.y₁) / σ) ^ 2 + p.D) *
            Y (1 / σ) = 0 := by
      dsimp only at hYode
      rwa [hr0, hr1] at hYode
    have hid :
        1 * ((2 / σ ^ 3) * deriv Y (1 / σ) +
            (-1 / σ ^ 2) * ((-1 / σ ^ 2) * deriv (deriv Y) (1 / σ))) +
          (p.A₀ / (σ - 1 / p.y₀) + p.A₁ / (σ - 1 / p.y₁) +
            (2 - p.A₀ - p.A₁) / σ + -p.E / σ ^ 2) *
            ((-1 / σ ^ 2) * deriv Y (1 / σ)) +
          ((-p.C₀ * p.y₀ ^ 2 - 2 * p.B₀ * p.y₀) / (σ - 1 / p.y₀) +
            p.B₀ / (σ - 1 / p.y₀) ^ 2 +
            (-p.C₁ * p.y₁ ^ 2 - 2 * p.B₁ * p.y₁) / (σ - 1 / p.y₁) +
            p.B₁ / (σ - 1 / p.y₁) ^ 2 +
            (p.C₀ * p.y₀ ^ 2 + p.C₁ * p.y₁ ^ 2 + 2 * p.B₀ * p.y₀ + 2 * p.B₁ * p.y₁) / σ +
            (p.C₀ * p.y₀ + p.C₁ * p.y₁ + p.B₀ + p.B₁) / σ ^ 2 +
            (p.C₀ + p.C₁) / σ ^ 3 + p.D / σ ^ 4) * Y (1 / σ) =
        (1 / σ ^ 4) *
          (1 * deriv (deriv Y) (1 / σ) +
            (p.A₀ / ((1 - σ * p.y₀) / σ) + p.A₁ / ((1 - σ * p.y₁) / σ) + p.E) *
              deriv Y (1 / σ) +
            (p.C₀ / ((1 - σ * p.y₀) / σ) + p.C₁ / ((1 - σ * p.y₁) / σ) +
              p.B₀ / ((1 - σ * p.y₀) / σ) ^ 2 + p.B₁ / ((1 - σ * p.y₁) / σ) ^ 2 + p.D) *
              Y (1 / σ)) := by
      rw [hs0, hs1]
      field_simp [hσ0, hy₀, hy₁, h1y0, h1y1, hσy0, hσy1]
      ring
    rw [hid, hYode', mul_zero]
  · rintro hΥ y ⟨⟨σ, hσS₀, rfl⟩, hy_ne⟩
    have hσ0 : σ ≠ 0 := fun h ↦ hσS₀.2 (by simp [h])
    have hσs₀ : σ ≠ 1 / p.y₀ := fun h ↦ hσS₀.2 (by simp [h])
    have hσs₁ : σ ≠ 1 / p.y₁ := fun h ↦ hσS₀.2 (by simp [h])
    obtain ⟨hΥ1, hΥ2, hΥode⟩ := hΥ σ hσS₀
    have hy0 : 1 / σ ≠ 0 := one_div_ne_zero hσ0
    have hinv_contAt : ∀ w : ℂ, w ≠ 0 → ContinuousAt (fun t : ℂ ↦ 1 / t) w := fun w hw ↦
      continuousAt_const.div continuousAt_id hw
    have hS_pre_open : IsOpen ((fun w : ℂ ↦ 1 / w) ⁻¹' S₀ \ {0}) := by
      refine isOpen_iff_mem_nhds.mpr fun w hw ↦ ?_
      have hmem : (fun t : ℂ ↦ 1 / t) ⁻¹' S₀ ∈ 𝓝 w :=
        (hinv_contAt w hw.2).preimage_mem_nhds (hS₀_open.mem_nhds hw.1)
      exact Filter.inter_mem hmem (isOpen_ne.mem_nhds hw.2)
    have hy_in_pre : 1 / σ ∈ (fun w : ℂ ↦ 1 / w) ⁻¹' S₀ \ {0} :=
      ⟨by simpa only [Set.mem_preimage, one_div_one_div] using hσS₀, hy0⟩
    have hY_ev : Y =ᶠ[𝓝 (1 / σ)] fun w ↦ Υ (1 / w) :=
      Filter.eventually_of_mem (hS_pre_open.mem_nhds hy_in_pre) fun w hw ↦
        by simpa only [one_div_one_div] using hYΥ (1 / w) hw.1
    have hd_y : ∀ w : ℂ, w ≠ 0 → HasDerivAt (fun t : ℂ ↦ 1 / t) (-1 / w ^ 2) w := fun w hw ↦ by
      have heq : (fun t : ℂ ↦ t⁻¹) = fun t : ℂ ↦ 1 / t := funext fun t ↦ (one_div t).symm
      have h := (hasDerivAt_inv hw).congr_deriv (show -(w ^ 2)⁻¹ = -1 / w ^ 2 by ring)
      exact heq ▸ h
    have h_inv_id : 1 / (1 / σ) = σ := one_div_one_div σ
    have hΥ1' : HasDerivAt Υ (deriv Υ σ) (1 / (1 / σ)) := h_inv_id.symm ▸ hΥ1.hasDerivAt
    have hdY1 : HasDerivAt Y ((-1 / (1 / σ) ^ 2) * deriv Υ σ) (1 / σ) := by
      have hc := (hΥ1'.comp (1 / σ) (hd_y (1 / σ) hy0)).congr_deriv (mul_comm _ _)
      exact hc.congr_of_eventuallyEq hY_ev
    have hdY_ev : deriv Y =ᶠ[𝓝 (1 / σ)] fun w ↦ (-1 / w ^ 2) * deriv Υ (1 / w) := by
      filter_upwards [hS_pre_open.mem_nhds hy_in_pre] with w ⟨hw, hw0⟩
      have hΥw := (hΥ (1 / w) hw).1
      have hYw : Y =ᶠ[𝓝 w] fun t ↦ Υ (1 / t) :=
        Filter.eventually_of_mem (hS_pre_open.mem_nhds ⟨hw, hw0⟩) fun t ht ↦
          by simpa only [one_div_one_div] using hYΥ (1 / t) ht.1
      exact ((hΥw.hasDerivAt.comp w (hd_y w hw0)).congr_deriv
        (mul_comm _ _) |>.congr_of_eventuallyEq hYw).deriv
    have hd_inv2 : HasDerivAt (fun t : ℂ ↦ -1 / t ^ 2) (2 / (1 / σ) ^ 3) (1 / σ) := by
      have hsq : HasDerivAt (fun t : ℂ ↦ t ^ 2) (2 * (1 / σ)) (1 / σ) := by
        simpa using hasDerivAt_pow 2 (1 / σ)
      have hq := (hasDerivAt_const (1 / σ) (-1 : ℂ)).div hsq (pow_ne_zero 2 hy0)
      refine hq.congr_deriv ?_
      field_simp [hy0]
      ring
    have hΥ2' : HasDerivAt (deriv Υ) (deriv (deriv Υ) σ) (1 / (1 / σ)) :=
      h_inv_id.symm ▸ hΥ2.hasDerivAt
    have hdd_mul : HasDerivAt (fun w ↦ (-1 / w ^ 2) * deriv Υ (1 / w))
        ((2 / (1 / σ) ^ 3) * deriv Υ σ +
          (-1 / (1 / σ) ^ 2) * ((-1 / (1 / σ) ^ 2) * deriv (deriv Υ) σ)) (1 / σ) := by
      have hc : HasDerivAt (fun w ↦ deriv Υ (1 / w)) ((-1 / (1 / σ) ^ 2) * deriv (deriv Υ) σ)
          (1 / σ) :=
        (hΥ2'.comp (1 / σ) (hd_y (1 / σ) hy0)).congr_deriv (mul_comm _ _)
      have hmul := (hd_inv2.mul hc).congr_deriv (by rw [h_inv_id])
      exact hmul
    have hddY : HasDerivAt (deriv Y)
        ((2 / (1 / σ) ^ 3) * deriv Υ σ +
          (-1 / (1 / σ) ^ 2) * ((-1 / (1 / σ) ^ 2) * deriv (deriv Υ) σ)) (1 / σ) :=
      hdd_mul.congr_of_eventuallyEq hdY_ev
    refine ⟨hdY1.differentiableAt, hddY.differentiableAt, ?_⟩
    rw [hYΥ σ hσS₀, hdY1.deriv, hddY.deriv]
    have hyσ₀ : 1 / σ - p.y₀ ≠ 0 := sub_ne_zero.mpr fun h ↦ hy_ne (by simp [h])
    have hyσ₁ : 1 / σ - p.y₁ ≠ 0 := sub_ne_zero.mpr fun h ↦ hy_ne (by simp [h])
    have h1y0 : 1 - σ * p.y₀ ≠ 0 := fun h ↦ hyσ₀ (by
      calc 1 / σ - p.y₀ = (1 - σ * p.y₀) / σ := by field_simp [hσ0]
        _ = 0 := by rw [h, zero_div])
    have h1y1 : 1 - σ * p.y₁ ≠ 0 := fun h ↦ hyσ₁ (by
      calc 1 / σ - p.y₁ = (1 - σ * p.y₁) / σ := by field_simp [hσ0]
        _ = 0 := by rw [h, zero_div])
    have hσy0 : σ * p.y₀ - 1 ≠ 0 := fun h ↦ h1y0 (by linear_combination -h)
    have hσy1 : σ * p.y₁ - 1 ≠ 0 := fun h ↦ h1y1 (by linear_combination -h)
    have hr0 : 1 / σ - p.y₀ = (1 - σ * p.y₀) / σ := by field_simp [hσ0]
    have hr1 : 1 / σ - p.y₁ = (1 - σ * p.y₁) / σ := by field_simp [hσ0]
    have hs0 : σ - 1 / p.y₀ = (σ * p.y₀ - 1) / p.y₀ := by field_simp [hy₀]
    have hs1 : σ - 1 / p.y₁ = (σ * p.y₁ - 1) / p.y₁ := by field_simp [hy₁]
    have hΥode' :
        1 * deriv (deriv Υ) σ +
          (p.A₀ / ((σ * p.y₀ - 1) / p.y₀) + p.A₁ / ((σ * p.y₁ - 1) / p.y₁) +
            (2 - p.A₀ - p.A₁) / σ + -p.E / σ ^ 2) * deriv Υ σ +
          ((-p.C₀ * p.y₀ ^ 2 - 2 * p.B₀ * p.y₀) / ((σ * p.y₀ - 1) / p.y₀) +
            p.B₀ / ((σ * p.y₀ - 1) / p.y₀) ^ 2 +
            (-p.C₁ * p.y₁ ^ 2 - 2 * p.B₁ * p.y₁) / ((σ * p.y₁ - 1) / p.y₁) +
            p.B₁ / ((σ * p.y₁ - 1) / p.y₁) ^ 2 +
            (p.C₀ * p.y₀ ^ 2 + p.C₁ * p.y₁ ^ 2 + 2 * p.B₀ * p.y₀ + 2 * p.B₁ * p.y₁) / σ +
            (p.C₀ * p.y₀ + p.C₁ * p.y₁ + p.B₀ + p.B₁) / σ ^ 2 +
            (p.C₀ + p.C₁) / σ ^ 3 + p.D / σ ^ 4) * Υ σ = 0 := by
      dsimp only [compactOfGeneric] at hΥode
      simp only [sub_zero] at hΥode
      rwa [hs0, hs1] at hΥode
    have hid :
        1 * ((2 / (1 / σ) ^ 3) * deriv Υ σ +
            (-1 / (1 / σ) ^ 2) * ((-1 / (1 / σ) ^ 2) * deriv (deriv Υ) σ)) +
          (p.A₀ / (1 / σ - p.y₀) + p.A₁ / (1 / σ - p.y₁) + p.E) *
            ((-1 / (1 / σ) ^ 2) * deriv Υ σ) +
          (p.C₀ / (1 / σ - p.y₀) + p.C₁ / (1 / σ - p.y₁) +
            p.B₀ / (1 / σ - p.y₀) ^ 2 + p.B₁ / (1 / σ - p.y₁) ^ 2 + p.D) * Υ σ =
        σ ^ 4 *
          (1 * deriv (deriv Υ) σ +
            (p.A₀ / ((σ * p.y₀ - 1) / p.y₀) + p.A₁ / ((σ * p.y₁ - 1) / p.y₁) +
              (2 - p.A₀ - p.A₁) / σ + -p.E / σ ^ 2) * deriv Υ σ +
            ((-p.C₀ * p.y₀ ^ 2 - 2 * p.B₀ * p.y₀) / ((σ * p.y₀ - 1) / p.y₀) +
              p.B₀ / ((σ * p.y₀ - 1) / p.y₀) ^ 2 +
              (-p.C₁ * p.y₁ ^ 2 - 2 * p.B₁ * p.y₁) / ((σ * p.y₁ - 1) / p.y₁) +
              p.B₁ / ((σ * p.y₁ - 1) / p.y₁) ^ 2 +
              (p.C₀ * p.y₀ ^ 2 + p.C₁ * p.y₁ ^ 2 + 2 * p.B₀ * p.y₀ + 2 * p.B₁ * p.y₁) / σ +
              (p.C₀ * p.y₀ + p.C₁ * p.y₁ + p.B₀ + p.B₁) / σ ^ 2 +
              (p.C₀ + p.C₁) / σ ^ 3 + p.D / σ ^ 4) * Υ σ) := by
      rw [hr0, hr1]
      field_simp [hσ0, hy₀, hy₁, h1y0, h1y1, hσy0, hσy1]
      ring
    rw [hid, hΥode', mul_zero]

/-! ### Source Discrepancy Witnesses and Genuine Non-Vacuity -/

/-- Counterexample refuting the printed sign `(-1)^i (μ_i A_j + μ_j A_i)` in `eq:coef_trasfo`
(L416): under `(y₀=0, y₁=1, A₀=0, A₁=1, C₀=0, C₁=-1, E=1)` and `(μ₀, μ₁, ν) = (1, 0, 0)`,
`Y(y) = y` solves `p` while `Z(z) = 1` fails the printed `eq:coef_trasfo` equation at `z = 2`. -/
theorem eq416_printed_C_counterexample :
    let p : GenericCheCoeffs := ⟨0, 1, 0, 1, 0, 0, 0, -1, 0, 1⟩
    let S : Set ℂ := {z : ℂ | 1 < z.re}
    let printedC₀ : ℂ := (p.C₀ + 1 * p.E) * (p.y₁ - p.y₀) + 0 * (p.A₀ + 2 * 1) +
      1 * (1 * p.A₁ + 0 * p.A₀) + (-1) * 2 * 1 * 0
    let printedC₁ : ℂ := (p.C₁ + 0 * p.E) * (p.y₁ - p.y₀) + 0 * (p.A₁ + 2 * 0) +
      (-1) * (0 * p.A₀ + 1 * p.A₁) + 1 * 2 * 0 * 1
    let qPrinted : GenericCheCoeffs :=
      ⟨0, 1, p.A₀ + 2, p.A₁, 0, 0, printedC₀, printedC₁, 0, p.E⟩
    IsGenericCheSolOn p id ((fun z ↦ p.y₀ + (p.y₁ - p.y₀) * z) '' S) ∧
      ¬ IsGenericCheSolOn qPrinted (fun _ ↦ 1) S := by
  intro p S printedC₀ printedC₁ qPrinted
  have hY : IsGenericCheSolOn p id ((fun z ↦ p.y₀ + (p.y₁ - p.y₀) * z) '' S) := by
    intro y hy
    refine ⟨differentiableAt_id, ?_, ?_⟩
    · have hdid : deriv (id : ℂ → ℂ) = fun _ ↦ 1 := by ext w; exact deriv_id w
      rw [hdid]; exact differentiableAt_const 1
    · have hdid : deriv (id : ℂ → ℂ) = fun _ ↦ 1 := by ext w; exact deriv_id w
      rw [hdid, deriv_const]
      have hy0 : y ≠ 0 := fun h ↦ hy.2 (Or.inl (by dsimp only [p]; exact h))
      have hy1 : y - 1 ≠ 0 := sub_ne_zero.mpr fun h ↦ hy.2 (Or.inr (by dsimp only [p]; exact h))
      dsimp only [p, id_eq]
      change 1 * 0 + (0 / (y - 0) + 1 / (y - 1) + 1) * 1 +
        (0 / (y - 0) + (-1) / (y - 1) + 0 / (y - 0) ^ 2 + 0 / (y - 1) ^ 2 + 0) * y = 0
      field_simp [hy0, hy1]
      ring
  refine ⟨hY, fun hq ↦ ?_⟩
  have h2_mem : (2 : ℂ) ∈ S \ {qPrinted.y₀, qPrinted.y₁} := by
    refine ⟨by simp [S], ?_⟩
    rintro (h | h) <;> norm_num [qPrinted] at h
  obtain ⟨_, _, hode⟩ := hq 2 h2_mem
  have hd0 : deriv (fun _ : ℂ ↦ (1 : ℂ)) = fun _ ↦ 0 := by
    ext w; exact deriv_const w 1
  rw [hd0, deriv_const] at hode
  dsimp only [qPrinted, printedC₀, printedC₁, p] at hode
  norm_num at hode

/-- Counterexample refuting the printed `α = (C_0^{(z)} + C_1^{(z)}) / E^{(z)}` in
`eq:canonical_par` (L430): for `q = (0, 1, 0, 0, 0, 0, -2, 0, 0, 2)` (`E = 2`, `C₀ + C₁ = -2`),
`Z(z) = z` solves `q` everywhere on `Set.univ \ {0, 1}`, while `pPrinted` with
`α = (C₀ + C₁)/E = -1` fails at `z = 2`. -/
theorem eq430_printed_alpha_counterexample :
    let q : GenericCheCoeffs := ⟨0, 1, 0, 0, 0, 0, -2, 0, 0, 2⟩
    let pPrinted : CanonicalCheCoeffs :=
      ⟨q.A₀, q.A₁, q.E, (q.C₀ + q.C₁) / q.E, q.C₀⟩
    IsGenericCheSolOn q id Set.univ ∧ ¬ IsCanonicalCheSolOn pPrinted id Set.univ := by
  intro q pPrinted
  refine ⟨fun z hz ↦ ⟨differentiableAt_id, ?_, ?_⟩, fun hp ↦ ?_⟩
  · have hdid : deriv (id : ℂ → ℂ) = fun _ ↦ 1 := by ext w; exact deriv_id w
    rw [hdid]; exact differentiableAt_const 1
  · have hdid : deriv (id : ℂ → ℂ) = fun _ ↦ 1 := by ext w; exact deriv_id w
    rw [hdid, deriv_const]
    have hz0 : z ≠ 0 := fun h ↦ hz.2 (Or.inl (by dsimp only [q]; exact h))
    dsimp only [q, id_eq]
    change 1 * 0 + (0 / (z - 0) + 0 / (z - 1) + 2) * 1 +
      ((-2) / (z - 0) + 0 / (z - 1) + 0 / (z - 0) ^ 2 + 0 / (z - 1) ^ 2 + 0) * z = 0
    field_simp [hz0]
    ring
  · have h2 : (2 : ℂ) ∈ Set.univ \ {0, 1} := by simp
    obtain ⟨_, _, hode⟩ := hp 2 h2
    have hdid : deriv (id : ℂ → ℂ) = fun _ ↦ 1 := by ext w; exact deriv_id w
    rw [hdid, deriv_const] at hode
    dsimp only [pPrinted, q, id_eq] at hode
    norm_num at hode

/-- Non-vacuity witness for `canonicalOfHomotopic_spec` on a nontrivial generic CHE with
`y₀ = 1, y₁ = 9, A₀ = A₁ = -1, B₀ = B₁ = 1, C₀ = C₁ = -1, D = -3, E = 2` (`r_E = 4`), yielding
a non-degenerate canonical CHE (`ε ≠ 0`) bridged to `ODE.IsConfluentHeunODESolOn`. -/
theorem confluentHeun_nonvacuity_witness :
    let p : GenericCheCoeffs := ⟨1, 9, -1, -1, 1, 1, -1, -1, -3, 2⟩
    let S : Set ℂ := {z : ℂ | 1 < z.re}
    (∀ z ∈ S, z ∈ Complex.slitPlane) ∧
    (∀ z ∈ S, z - 1 ∈ Complex.slitPlane) ∧
    (canonicalOfHomotopic (shomotopicCoeffs p (homotopicMu p.A₀ 0 true)
      (homotopicMu p.A₁ 0 false) (homotopicNu p.y₀ p.y₁ p.E 4 true))).epsilon ≠ 0 ∧
    (IsGenericCheSolOn p id ((fun z ↦ p.y₀ + (p.y₁ - p.y₀) * z) '' S) →
      ODE.IsConfluentHeunODESolOn
        ((canonicalOfHomotopic (shomotopicCoeffs p (homotopicMu p.A₀ 0 true)
          (homotopicMu p.A₁ 0 false) (homotopicNu p.y₀ p.y₁ p.E 4 true))).alpha /
          (canonicalOfHomotopic (shomotopicCoeffs p (homotopicMu p.A₀ 0 true)
            (homotopicMu p.A₁ 0 false) (homotopicNu p.y₀ p.y₁ p.E 4 true))).epsilon)
        (-(canonicalOfHomotopic (shomotopicCoeffs p (homotopicMu p.A₀ 0 true)
          (homotopicMu p.A₁ 0 false) (homotopicNu p.y₀ p.y₁ p.E 4 true))).epsilon)
        (canonicalOfHomotopic (shomotopicCoeffs p (homotopicMu p.A₀ 0 true)
          (homotopicMu p.A₁ 0 false) (homotopicNu p.y₀ p.y₁ p.E 4 true))).gamma
        (canonicalOfHomotopic (shomotopicCoeffs p (homotopicMu p.A₀ 0 true)
          (homotopicMu p.A₁ 0 false) (homotopicNu p.y₀ p.y₁ p.E 4 true))).delta
        (-(canonicalOfHomotopic (shomotopicCoeffs p (homotopicMu p.A₀ 0 true)
          (homotopicMu p.A₁ 0 false) (homotopicNu p.y₀ p.y₁ p.E 4 true))).q)
        (fun z ↦
          (Complex.exp (homotopicNu p.y₀ p.y₁ p.E 4 true * z) *
            z ^ homotopicMu p.A₀ 0 true * (z - 1) ^ homotopicMu p.A₁ 0 false)⁻¹ *
            (p.y₀ + (p.y₁ - p.y₀) * z)) S) := by
  intro p S
  have hS : IsOpen S := isOpen_lt continuous_const Complex.continuous_re
  have hSlit0 : ∀ z ∈ S, z ∈ Complex.slitPlane := fun z hz ↦
    Or.inl (by linarith [show (1 : ℝ) < z.re from hz])
  have hSlit1 : ∀ z ∈ S, z - 1 ∈ Complex.slitPlane := fun z hz ↦
    Or.inl (by
      have hre : (1 : ℝ) < z.re := hz
      simp only [Complex.sub_re, Complex.one_re]
      linarith)
  have heps : (canonicalOfHomotopic (shomotopicCoeffs p (homotopicMu p.A₀ 0 true)
      (homotopicMu p.A₁ 0 false) (homotopicNu p.y₀ p.y₁ p.E 4 true))).epsilon ≠ 0 := by
    simp only [canonicalOfHomotopic_epsilon, shomotopicCoeffs_E, homotopicNu, sigmaExp_def,
      signVal_true, one_mul, p]
    norm_num
  refine ⟨hSlit0, hSlit1, heps, fun hid ↦ ?_⟩
  have hcan := (canonicalOfHomotopic_spec p (r₀ := 0) (r₁ := 0) (r_E := 4)
    (by norm_num [p]) (by norm_num [p]) (by norm_num [p]) true false true hS
    (by norm_num [p]) hSlit0 hSlit1
    (Z := fun z ↦
      (Complex.exp (homotopicNu p.y₀ p.y₁ p.E 4 true * z) *
        z ^ homotopicMu p.A₀ 0 true * (z - 1) ^ homotopicMu p.A₁ 0 false)⁻¹ *
        (p.y₀ + (p.y₁ - p.y₀) * z))
    fun z hz ↦ by
      have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero (hSlit0 z hz)
      have hz1 : z - 1 ≠ 0 := Complex.slitPlane_ne_zero (hSlit1 z hz)
      have hF : Complex.exp (homotopicNu p.y₀ p.y₁ p.E 4 true * z) *
          z ^ homotopicMu p.A₀ 0 true * (z - 1) ^ homotopicMu p.A₁ 0 false ≠ 0 :=
        shomotopic_factor_ne_zero _ _ _ _ hz0 hz1
      dsimp only [id_eq]
      rw [← mul_assoc, mul_inv_cancel₀ hF, one_mul]).mp hid
  exact (isCanonicalCheSolOn_iff_paperLib _ heps _ S).mp hcan

end Papers.arxiv_2411_19740
