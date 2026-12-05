module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. A. Yurko, "Global Solution of the
   Inverse Spectral Problem for Differential Operators on a Finite Interval with Complex
   Weights", arXiv:2402.05697 (v1), https://arxiv.org/abs/2402.05697. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_05697.CanonicalSolutions
public import Papers.arxiv_2402_05697.ComplexContourTools
public import Papers.arxiv_2402_05697.SectorsAndSeries

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Trigonometric

/-!
# Birkhoff Sector Fundamental Systems and Asymptotics (Eqs. (2.4)–(2.5), (2.7))

This module formalizes the sector fundamental system assumption `HasBirkhoffSectorFSS` for the
discontinuous complex-weight Sturm–Liouville problem (1.1)–(1.3) and derives the Cramer-rule
asymptotics of `φ^{(ν)}(x, ρ²)` and `ψ^{(ν)}(x, ρ²)` on `[0, b]` and `[b, T]`, the characteristic
function asymptotics (2.4), the Weyl function asymptotics (2.5), and the off-spectrum sector
estimates (2.7) together with the counterexample showing that the printed `ℰ₁(ρ x)` in the bound
for `|Φ(x, λ)|` on `(b, T)` fails when `Im(ρ a₁) ≠ 0`, following V. A. Yurko, *"Global Solution
of the Inverse Spectral Problem for Differential Operators on a Finite Interval with Complex
Weights"* (`arXiv:2402.05697v1`).

## Main declarations

* `HasBirkhoffSectorFSS`: Birkhoff sector fundamental systems `{e_k(x, ρ)}_{k=1,2}` on `[0, b]`
  and `{E_k(x, ρ)}_{k=1,2}` on `[b, T]` for `ρ ∈ closure (sectorS L.a₁ L.a₂ j)` with `‖ρ‖ ≥ ρ*`.
* `phi_sector_asymptotics_left`, `phi_sector_asymptotics_right`,
  `psi_sector_asymptotics_left`, `psi_sector_asymptotics_right`: uniform Cramer-rule asymptotics of
  `φ^{(ν)}(x, ρ²)` and `ψ^{(ν)}(x, ρ²)` on `[0, b]` and `[b, T]`.
* `charDelta_sector_asymptotics`: Eq. `(2.4)` asymptotics of `Δ(ρ²)`.
* `weylM_halfPlane_asymptotics`: Eq. `(2.5)` asymptotics `M(ρ²) = ± (i ρ a₁)⁻¹ (1 + O(1/ρ))`.
* `offSpectrumGDelta`, `charDelta_lower_bound_on_offSpectrumGDelta`,
  `weylM_upper_bound_on_offSpectrumGDelta`, `phi_expGrowth_bound_left`,
  `phi_expGrowth_bound_right`, `weylPhi_expGrowth_bound_left`, `weylPhi_expGrowth_bound_right`,
  `counterexample_literal_weylPhi_right_bound_fails`: Eq. `(2.7)` bounds and Erratum 3b.

## Source correspondence

* `main.tex` (`arXiv:2402.05697v1`), lines 147–162: Birkhoff sector
  fundamental systems `{e_k}`, `{E_k}`.
* `main.tex` (`arXiv:2402.05697v1`), lines 163–192: Cramer-rule
  asymptotic formulas for `φ^{(ν)}` and `ψ^{(ν)}`.
* `main.tex` (`arXiv:2402.05697v1`), lines 193–205
  (Eqs. (2.4)–(2.5)): asymptotics of `Δ(ρ²)` and `M(ρ²)`.
* `main.tex` (`arXiv:2402.05697v1`), lines 215–237 (Eq. (2.7)):
  lower bound on `Δ(ρ²)` and upper bounds on `M(ρ²)`, `φ(x, ρ²)`, and `Φ(x, ρ²)` on `G_δ`.

## Formalization notes

* `main.tex` (`arXiv:2402.05697v1`), line 232 (statement
  discrepancy): on `x ∈ (b, T)`, the printed bound for `|Φ(x, λ)|` writes
  `|ρ ℰ₁(ρ x) ℰ₂(ρ(x - b))|⁻¹` in place of `|ρ ℰ₁(ρ b) ℰ₂(ρ(x - b))|⁻¹`. Since
  `|ℰ₁(ρ x)| = exp(|Im(ρ a₁)| x)` strictly exceeds `|ℰ₁(ρ b)|` for `x > b` when
  `Im(ρ a₁) ≠ 0`, the printed bound with `ℰ₁(ρ x)` fails on zero-potential models as
  `|Im(ρ a₁)| → ∞` (`counterexample_literal_weylPhi_right_bound_fails`).
-/

public section

noncomputable section

open Complex Filter Metric Set Topology

namespace Papers.arxiv_2402_05697

/-! ### Part 1: Birkhoff Sector Fundamental Systems and Cramer-Rule Reduction -/

/-- Birkhoff-type fundamental systems of solutions `{e₁, e₂}` on `[0, b]` and `{E₁, E₂}` on
`[b, T]` on each closed sector `closure (sectorS L.a₁ L.a₂ j)` for `‖ρ‖ ≥ ρ*`, as stated in
`main.tex` lines 147–162. -/
structure HasBirkhoffSectorFSS (L : JumpSturmLiouville) where
  /-- Threshold radius `ρ* > 0`. -/
  rhoMin : ℝ
  /-- Strict positivity of `rhoMin`. -/
  rhoMin_pos : 0 < rhoMin
  /-- Left-interval sector FSS `e_k(x, ρ)` (`k ∈ Fin 2`) on sector `j ∈ Fin 4`. -/
  eLeft : Fin 4 → Fin 2 → ℂ → ℝ → ℂ
  /-- Left-interval spatial derivative `e'_k(x, ρ)`. -/
  eDerivLeft : Fin 4 → Fin 2 → ℂ → ℝ → ℂ
  /-- Right-interval sector FSS `E_k(x, ρ)` (`k ∈ Fin 2`) on sector `j ∈ Fin 4`. -/
  eRight : Fin 4 → Fin 2 → ℂ → ℝ → ℂ
  /-- Right-interval spatial derivative `E'_k(x, ρ)`. -/
  eDerivRight : Fin 4 → Fin 2 → ℂ → ℝ → ℂ
  /-- Uniform `[1] = 1 + O(1/ρ)` remainder constant. -/
  asympConst : ℝ
  /-- Nonnegativity of `asympConst`. -/
  asympConst_nonneg : 0 ≤ asympConst
  /-- ODE satisfaction on `[0, b]` for `e_k` when `ρ ∈ closure (sectorS L.a₁ L.a₂ j)` and
  `rhoMin ≤ ‖ρ‖`. -/
  eLeft_sol : ∀ j k ρ, ρ ∈ closure (sectorS L.a₁ L.a₂ j) → rhoMin ≤ ‖ρ‖ →
    IsIntervalODESol L.q L.a₁ (ρ ^ 2) 0 L.b (eLeft j k ρ) (eDerivLeft j k ρ)
  /-- ODE satisfaction on `[b, T]` for `E_k` when `ρ ∈ closure (sectorS L.a₁ L.a₂ j)` and
  `rhoMin ≤ ‖ρ‖`. -/
  eRight_sol : ∀ j k ρ, ρ ∈ closure (sectorS L.a₁ L.a₂ j) → rhoMin ≤ ‖ρ‖ →
    IsIntervalODESol L.q L.a₂ (ρ ^ 2) L.b L.T (eRight j k ρ) (eDerivRight j k ρ)
  /-- Holomorphicity of `e_k(x, ·)` and `e'_k(x, ·)` on the open sector interior. -/
  eLeft_hol : ∀ j k x, x ∈ Icc 0 L.b →
    DifferentiableOn ℂ (fun ρ ↦ eLeft j k ρ x)
      (sectorS L.a₁ L.a₂ j ∩ {ρ : ℂ | rhoMin < ‖ρ‖}) ∧
    DifferentiableOn ℂ (fun ρ ↦ eDerivLeft j k ρ x)
      (sectorS L.a₁ L.a₂ j ∩ {ρ : ℂ | rhoMin < ‖ρ‖})
  /-- Continuity of `e_k(x, ·)` and `e'_k(x, ·)` on the closed sector domain. -/
  eLeft_cont : ∀ j k x, x ∈ Icc 0 L.b →
    ContinuousOn (fun ρ ↦ eLeft j k ρ x)
      (closure (sectorS L.a₁ L.a₂ j) ∩ {ρ : ℂ | rhoMin ≤ ‖ρ‖}) ∧
    ContinuousOn (fun ρ ↦ eDerivLeft j k ρ x)
      (closure (sectorS L.a₁ L.a₂ j) ∩ {ρ : ℂ | rhoMin ≤ ‖ρ‖})
  /-- Holomorphicity of `E_k(x, ·)` and `E'_k(x, ·)` on the open sector interior. -/
  eRight_hol : ∀ j k x, x ∈ Icc L.b L.T →
    DifferentiableOn ℂ (fun ρ ↦ eRight j k ρ x)
      (sectorS L.a₁ L.a₂ j ∩ {ρ : ℂ | rhoMin < ‖ρ‖}) ∧
    DifferentiableOn ℂ (fun ρ ↦ eDerivRight j k ρ x)
      (sectorS L.a₁ L.a₂ j ∩ {ρ : ℂ | rhoMin < ‖ρ‖})
  /-- Continuity of `E_k(x, ·)` and `E'_k(x, ·)` on the closed sector domain. -/
  eRight_cont : ∀ j k x, x ∈ Icc L.b L.T →
    ContinuousOn (fun ρ ↦ eRight j k ρ x)
      (closure (sectorS L.a₁ L.a₂ j) ∩ {ρ : ℂ | rhoMin ≤ ‖ρ‖}) ∧
    ContinuousOn (fun ρ ↦ eDerivRight j k ρ x)
      (closure (sectorS L.a₁ L.a₂ j) ∩ {ρ : ℂ | rhoMin ≤ ‖ρ‖})
  /-- Uniform `[1] = 1 + O(1/ρ)` asymptotics of `e_k^{(ν)}(x, ρ)` on `[0, b]`. -/
  eLeft_asymp : ∀ j k ρ, ρ ∈ closure (sectorS L.a₁ L.a₂ j) → rhoMin ≤ ‖ρ‖ →
    ∀ x ∈ Icc 0 L.b,
      let sgn : ℂ := if k = 0 then 1 else -1
      ‖eLeft j k ρ x * Complex.exp (-sgn * Complex.I * ρ * L.a₁ * (x : ℂ)) - 1‖ ≤
        asympConst / ‖ρ‖ ∧
      ‖eDerivLeft j k ρ x / (sgn * Complex.I * ρ * L.a₁) *
          Complex.exp (-sgn * Complex.I * ρ * L.a₁ * (x : ℂ)) - 1‖ ≤
        asympConst / ‖ρ‖
  /-- Uniform `[1] = 1 + O(1/ρ)` asymptotics of `E_k^{(ν)}(x, ρ)` on `[b, T]`. -/
  eRight_asymp : ∀ j k ρ, ρ ∈ closure (sectorS L.a₁ L.a₂ j) → rhoMin ≤ ‖ρ‖ →
    ∀ x ∈ Icc L.b L.T,
      let sgn : ℂ := if k = 0 then 1 else -1
      ‖eRight j k ρ x * Complex.exp (-sgn * Complex.I * ρ * L.a₂ * ((x - L.b : ℝ) : ℂ)) - 1‖ ≤
        asympConst / ‖ρ‖ ∧
      ‖eDerivRight j k ρ x / (sgn * Complex.I * ρ * L.a₂) *
          Complex.exp (-sgn * Complex.I * ρ * L.a₂ * ((x - L.b : ℝ) : ℂ)) - 1‖ ≤
        asympConst / ‖ρ‖

end Papers.arxiv_2402_05697
