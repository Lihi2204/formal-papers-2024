module

/- Source paper attribution (adapted work):
   Title: An anisotropic traffic flow model with look-ahead effect for mixed autonomy traffic
   Creators: Shouwei Hui, Michael Zhang
   Source: arXiv:2407.20554 (2024-07-30), https://arxiv.org/abs/2407.20554
   Copyright: Copyright © 2024 Shouwei Hui, Michael Zhang
   License: Creative Commons Attribution 4.0 International (CC BY 4.0),
            https://creativecommons.org/licenses/by/4.0/
            (https://creativecommons.org/licenses/by/4.0/legalcode)
   Warranty disclaimer: Adapted and provided without warranties (CC BY 4.0 Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
   Non-endorsement: The original authors do not endorse this adapted work. -/

public import PaperLib.Analysis.ODE.ComplexQuadratic
public import Papers.arxiv_2407_20554.MacroscopicModels
public import Papers.arxiv_2407_20554.NumericalScheme

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity

/-!
# Linear Wave-Perturbation Stability Analysis of the Look-Ahead ARZ Model

Formalization of the linear wave-perturbation stability analysis from Section 3
and its Section 5 parameter instantiation in Shouwei Hui and Michael Zhang,
*An anisotropic traffic flow model with look-ahead effect for mixed autonomy traffic*
(`arXiv:2407.20554`, `draftTRR.tex`).

## Main declarations

- **Linearized PDE & normal modes (lines 201–227)**: `lookAheadWeight`,
  `lookAheadWeight_eq`, `lookAheadWeight_eq_zero_of_period`,
  `linearizedLookAheadMassResidual`,
  `linearizedLookAheadMomentumResidual`,
  `hasDerivAt_complexLookAheadAvg_exp`,
  `wavePerturbationMatrix`,
  `linearizedLookAheadSystem_exp_iff`,
  `wavePerturbationDet`,
  `wavePerturbationDet_eq_quadratic`.
- **Exact Bilharz–Frank stability characterization & regimes**:
  `lookAheadStabilityNum`,
  `forall_re_neg_wavePerturbationDet_iff`,
  `forall_re_neg_wavePerturbationDet_of_sin_nonneg`,
  `strictAntiOn_sinDiv_Ioc_pi`,
  `lookAheadStabilityMargin_strictMonoOn_LD`,
  `tendsto_lookAheadStabilityNum_zero_right`,
  `classicalARZ_subcharacteristic_limit_iff`,
  `wavePerturbationDet_fullRing_iff`,
  `forall_re_nonpos_wavePerturbationDet_fullRing`.
- **Section 5 parameter stability theorems (`ρ₀ = 56, v_f = 20, ρ_f = 10, ρ_j = 140, τ = 3`)**:
  `sec5_localARZ_unstable_at_56`,
  `sec5_lookAhead_stable_Ld100`,
  `sec5_lookAhead_neutral_Ld1000`.
- **Erratum 3 disproofs (lines 231 & 233)**:
  `printedStabilityCriterion`,
  `errata_absSinDiv_not_antitone`,
  `errata_printedStabilityCriterion_sec5_unstable_Ld15`,
  `errata_printedStabilityCriterion_fails_large_tau`.

## Source correspondence

Anchored to `draftTRR.tex` (Section 3,
lines 198–237; Section 5, lines 269–287):
- Normal-mode perturbation expansion `(ρ₀ + R e^{ikx + σt}, V(ρ₀) + U e^{ikx + σt})` and 2×2
  dispersion matrix (lines 201–227): `linearizedLookAheadMassResidual`,
  `linearizedLookAheadMomentumResidual`, `wavePerturbationMatrix`,
  `linearizedLookAheadSystem_exp_iff`, `wavePerturbationDet_eq_quadratic`.
- Exact dispersion-root Hurwitz criterion, principal-lobe `L_D` monotonicity, and `L_D → 0^+`
  subcharacteristic limit (lines 229–233): `forall_re_neg_wavePerturbationDet_iff`,
  `strictAntiOn_sinDiv_Ioc_pi`, `lookAheadStabilityMargin_strictMonoOn_LD`,
  `classicalARZ_subcharacteristic_limit_iff`.
- Remark 2 full ring-road observation `L_D = L` (lines 234–236):
  `wavePerturbationDet_fullRing_iff`, `forall_re_nonpos_wavePerturbationDet_fullRing`.
- Section 5 (`ρ₀ = 56`, `L = 1000`, `L_D ∈ {0⁺, 15, 100, 1000}`):
  `sec5_localARZ_unstable_at_56`, `sec5_lookAhead_stable_Ld100`,
  `sec5_lookAhead_neutral_Ld1000`.

## Formalization Notes

Two related discrepancies in Section 3 (lines 231 & 233) of
`draftTRR.tex` are formalized with compiling counterexamples:
1. Line 233 asserts that `|\sin x| / x` is decreasing on `(0, ∞)`; in fact
   `|\sin π| / π = 0 < 2 / (3π) = |\sin(3π / 2)| / (3π / 2)` (`errata_absSinDiv_not_antitone`).
2. Line 231/233 states `h'(ρ₀) + (|\sin(k L_D)| / (k L_D)) V'(ρ₀) > 0` as a sufficient
   `τ`-independent stability condition. Whenever `\sin(k L_D) < 0` and `τ` is large enough—and
   in particular on Section 5's own model at `ρ₀ = 56, τ = 3, L_D = 15, k = π / 10`—the
   printed inequality holds strictly yet the dispersion matrix admits an eigenvalue `σ` with
   `σ.re > 0` (`errata_printedStabilityCriterion_sec5_unstable_Ld15`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2407_20554

open Complex Filter Topology
open scoped Matrix Topology

/-! ### 1. Complex Exponential Look-Ahead Factor & Linearized PDE System -/

section Linearization

/-- Complex look-ahead frequency response factor
`ζ(k, L_D, V') = (exp (I * k * L_D) - 1) * V' / (I * k * L_D)` from Section 3 (line 227). -/
def lookAheadWeight (k LD V' : ℝ) : ℂ :=
  (Complex.exp (Complex.I * (k : ℂ) * (LD : ℂ)) - 1) * (V' : ℂ) /
    (Complex.I * (k : ℂ) * (LD : ℂ))

theorem lookAheadWeight_def (k LD V' : ℝ) :
    lookAheadWeight k LD V' =
      (Complex.exp (Complex.I * (k : ℂ) * (LD : ℂ)) - 1) * (V' : ℂ) /
        (Complex.I * (k : ℂ) * (LD : ℂ)) := rfl

/-- Explicit real/imaginary decomposition of `lookAheadWeight` for `k ≠ 0` and `L_D ≠ 0`:
`ζ = ((sin(k L_D) / (k L_D)) + I * ((1 - cos(k L_D)) / (k L_D))) * V'`. -/
theorem lookAheadWeight_eq {k LD : ℝ} (hk : k ≠ 0) (hLD : LD ≠ 0) (V' : ℝ) :
    lookAheadWeight k LD V' =
      (((Real.sin (k * LD) / (k * LD) : ℝ) : ℂ) +
        (((1 - Real.cos (k * LD)) / (k * LD) : ℝ) : ℂ) * Complex.I) * (V' : ℂ) := by
  have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
  have hLDC : (LD : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hLD
  have hden : Complex.I * (k : ℂ) * (LD : ℂ) ≠ 0 := by
    simp [Complex.I_ne_zero, hkC, hLDC]
  rw [lookAheadWeight_def]
  have hexp : Complex.exp (Complex.I * (k : ℂ) * (LD : ℂ)) =
      ((Real.cos (k * LD) : ℝ) : ℂ) + ((Real.sin (k * LD) : ℝ) : ℂ) * Complex.I := by
    rw [show Complex.I * (k : ℂ) * (LD : ℂ) = ((k * LD : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_mul_I]
    simp
  rw [hexp]
  apply Complex.ext
  · simp [Complex.div_re, Complex.div_im]
    field_simp [hk, hLD]
    ring
  · simp [Complex.div_re, Complex.div_im]
    field_simp [hk, hLD]
    ring

/-- **Remark 2 vanishing (`k * L_D = 2π m`, line 235)**: whenever `k * L_D = 2π m` for an integer
`m`, `exp (I * k * L_D) = 1` and hence `lookAheadWeight k L_D V' = 0`. -/
theorem lookAheadWeight_eq_zero_of_period {k LD : ℝ} (V' : ℝ) (m : ℤ)
    (hm : k * LD = 2 * Real.pi * (m : ℝ)) :
    lookAheadWeight k LD V' = 0 := by
  rw [lookAheadWeight_def]
  have hexp : Complex.exp (Complex.I * (k : ℂ) * (LD : ℂ)) = 1 := by
    have hmC : Complex.I * (k : ℂ) * (LD : ℂ) = (m : ℂ) * (2 * Real.pi * Complex.I) := by
      have h1 : ((k * LD : ℝ) : ℂ) = ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) := congrArg _ hm
      push_cast at h1
      calc Complex.I * (k : ℂ) * (LD : ℂ) = (k : ℂ) * (LD : ℂ) * Complex.I := by ring
        _ = (2 * (Real.pi : ℂ) * (m : ℂ)) * Complex.I := by rw [h1]
        _ = (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by ring
    rw [hmC]
    exact Complex.exp_int_mul_two_pi_mul_I m
  simp [hexp]

/-- Exact integration of a spatial Fourier mode over the look-ahead window `[x, x + L_D]`
(`k ≠ 0`, `L_D ≠ 0`):
`(L_D⁻¹ : ℂ) * ∫_x^{x + L_D} V' R exp(i k ξ + σ t) dξ = lookAheadWeight k L_D V' *
R exp(i k x + σ t)`.
Proven directly via complex-valued FTC by decomposing into real and imaginary parts. -/
theorem hasDerivAt_complexLookAheadAvg_exp {k LD V' : ℝ} (hk : k ≠ 0) (hLD : LD ≠ 0)
    (R σ t x : ℂ) :
    ((LD : ℂ)⁻¹ *
      (∫ ξ in x.re..(x.re + LD),
        (V' : ℂ) * (R * Complex.exp (Complex.I * (k : ℂ) * (ξ : ℂ) + σ * t)))) =
      lookAheadWeight k LD V' *
        (R * Complex.exp (Complex.I * (k : ℂ) * ((x.re : ℂ)) + σ * t)) := by
  let c : ℂ := (V' : ℂ) * R * Complex.exp (σ * t)
  have hfn : ∀ ξ : ℝ, (V' : ℂ) * (R * Complex.exp (Complex.I * (k : ℂ) * (ξ : ℂ) + σ * t)) =
      c * Complex.exp (((k * ξ : ℝ) : ℂ) * Complex.I) := fun ξ ↦ by
    rw [Complex.exp_add]
    dsimp [c]
    push_cast
    ring_nf
  simp_rw [hfn]
  have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
  have hF : ∀ ξ ∈ Set.uIcc x.re (x.re + LD),
      HasDerivAt (fun u : ℝ ↦
        (c / (Complex.I * (k : ℂ))) * Complex.exp (((k * u : ℝ) : ℂ) * Complex.I))
        (c * Complex.exp (((k * ξ : ℝ) : ℂ) * Complex.I)) ξ := fun ξ _ ↦ by
    have harg : HasDerivAt (fun u : ℝ ↦ ((k * u : ℝ) : ℂ) * Complex.I)
        ((k : ℂ) * Complex.I) ξ := by
      have hid : HasDerivAt (fun u : ℝ ↦ (u : ℂ)) 1 ξ := Complex.ofRealCLM.hasDerivAt
      simpa using (hid.const_mul ((k : ℂ) * Complex.I)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun u ↦ by push_cast; ring)
    have hexp := harg.cexp
    refine (hexp.const_mul (c / (Complex.I * (k : ℂ)))).congr_deriv ?_
    have hden : Complex.I * (k : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero hkC
    field_simp [hden]
  have hint : IntervalIntegrable (fun u : ℝ ↦ c * Complex.exp (((k * u : ℝ) : ℂ) * Complex.I))
      MeasureTheory.volume x.re (x.re + LD) := by
    refine Continuous.intervalIntegrable ?_ _ _
    have hc_exp : Continuous (fun u : ℝ ↦ Complex.exp (((k * u : ℝ) : ℂ) * Complex.I)) := by
      have harg : Continuous (fun u : ℝ ↦ ((k * u : ℝ) : ℂ) * Complex.I) := by fun_prop
      exact Complex.continuous_exp.comp harg
    exact continuous_const.mul hc_exp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
  have hadd : Complex.exp (((k * (x.re + LD) : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((k * x.re : ℝ) : ℂ) * Complex.I) *
        Complex.exp (Complex.I * (k : ℂ) * (LD : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hLDC : (LD : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hLD
  rw [hadd, Complex.exp_add, lookAheadWeight_def]
  dsimp [c]
  have hcomm : ((k * x.re : ℝ) : ℂ) * Complex.I = Complex.I * (k : ℂ) * (x.re : ℂ) := by
    push_cast; ring
  rw [hcomm]
  field_simp [hkC, hLDC, Complex.I_ne_zero]

/-- Linearized continuity residual of `\eqref{modARZ}` around steady state `(ρ₀, V(ρ₀))`
for complex normal-mode perturbations `ρ̃(t, x)` and `ṽ(t, x)` with `ψ = V(ρ₀)`:
`∂_t ρ̃ + ψ ∂_x ρ̃ + ρ₀ ∂_x ṽ`. -/
def linearizedLookAheadMassResidual (ρ₀ ψ : ℝ) (ρTilde vTilde : ℝ × ℝ → ℂ) (t x : ℝ) : ℂ :=
  deriv (fun s ↦ ρTilde (s, x)) t + (ψ : ℂ) * deriv (fun y ↦ ρTilde (t, y)) x +
    (ρ₀ : ℂ) * deriv (fun y ↦ vTilde (t, y)) x

/-- Linearized momentum-relaxation residual of `\eqref{modARZ}` around `(ρ₀, V(ρ₀))` with
`ψ = V(ρ₀)`, `φ = h'(ρ₀)`, relaxation `τ`, and look-ahead length `L_D`:
`∂_t ṽ + ψ ∂_x ṽ + φ (∂_t ρ̃ + ψ ∂_x ρ̃) - ((V'/L_D) ∫_x^{x+L_D} ρ̃(t, ξ) dξ - ṽ) / τ`. -/
def linearizedLookAheadMomentumResidual (ψ φ V' τ LD : ℝ) (ρTilde vTilde : ℝ × ℝ → ℂ)
    (t x : ℝ) : ℂ :=
  deriv (fun s ↦ vTilde (s, x)) t + (ψ : ℂ) * deriv (fun y ↦ vTilde (t, y)) x +
    (φ : ℂ) * (deriv (fun s ↦ ρTilde (s, x)) t + (ψ : ℂ) * deriv (fun y ↦ ρTilde (t, y)) x) -
    (((V' : ℂ) * ((LD : ℂ)⁻¹ * ∫ ξ in x..(x + LD), ρTilde (t, ξ))) - vTilde (t, x)) / (τ : ℂ)

/-- The `2 × 2` wave-perturbation coefficient matrix `A(σ)` from Section 3 (lines 213–226):
`[[σ + i k ψ, i k ρ₀], [σ φ + i k ψ φ - ζ / τ, σ + i k ψ + 1 / τ]]`. -/
def wavePerturbationMatrix (ρ₀ ψ φ V' τ LD k : ℝ) (σ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let ikψ : ℂ := Complex.I * (k : ℂ) * (ψ : ℂ)
  let ζ : ℂ := lookAheadWeight k LD V'
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => σ + ikψ
    | 0, 1 => Complex.I * (k : ℂ) * (ρ₀ : ℂ)
    | 1, 0 => σ * (φ : ℂ) + ikψ * (φ : ℂ) - ζ / (τ : ℂ)
    | 1, 1 => σ + ikψ + 1 / (τ : ℂ)

theorem wavePerturbationMatrix_def (ρ₀ ψ φ V' τ LD k : ℝ) (σ : ℂ) :
    wavePerturbationMatrix ρ₀ ψ φ V' τ LD k σ =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => σ + Complex.I * (k : ℂ) * (ψ : ℂ)
        | 0, 1 => Complex.I * (k : ℂ) * (ρ₀ : ℂ)
        | 1, 0 => σ * (φ : ℂ) + Complex.I * (k : ℂ) * (ψ : ℂ) * (φ : ℂ) -
            lookAheadWeight k LD V' / (τ : ℂ)
        | 1, 1 => σ + Complex.I * (k : ℂ) * (ψ : ℂ) + 1 / (τ : ℂ) := rfl

private lemma hasDerivAt_normalMode_time (A : ℂ) (k : ℝ) (σ : ℂ) (t x : ℝ) :
    HasDerivAt (fun s : ℝ ↦ A * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ) + σ * (s : ℂ)))
      (σ * (A * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ) + σ * (t : ℂ)))) t := by
  have harg : HasDerivAt (fun s : ℝ ↦ Complex.I * (k : ℂ) * (x : ℂ) + σ * (s : ℂ)) σ t := by
    have hid : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
    simpa using (hid.const_mul σ).const_add (Complex.I * (k : ℂ) * (x : ℂ))
  refine (harg.cexp.const_mul A).congr_deriv ?_
  ring

private lemma hasDerivAt_normalMode_space (A : ℂ) (k : ℝ) (σ : ℂ) (t x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ A * Complex.exp (Complex.I * (k : ℂ) * (y : ℂ) + σ * (t : ℂ)))
      (Complex.I * (k : ℂ) * (A * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ) + σ * (t : ℂ))))
      x := by
  have harg : HasDerivAt (fun y : ℝ ↦ Complex.I * (k : ℂ) * (y : ℂ) + σ * (t : ℂ))
      (Complex.I * (k : ℂ)) x := by
    have hid : HasDerivAt (fun y : ℝ ↦ (y : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
    simpa using (hid.const_mul (Complex.I * (k : ℂ))).add_const (σ * (t : ℂ))
  refine (harg.cexp.const_mul A).congr_deriv ?_
  ring

/-- **Linearized PDE to matrix-eigenvalue equivalence (lines 207–226)**:
for normal modes `ρ̃(t, x) = R exp(i k x + σ t)` and `ṽ(t, x) = U exp(i k x + σ t)` with
`k ≠ 0`, `L_D ≠ 0`, `τ ≠ 0`, the linearized mass and momentum PDE residuals vanish identically if
and only if `wavePerturbationMatrix ρ₀ ψ φ V' τ L_D k σ *ᵥ ![R, U] = 0`. -/
theorem linearizedLookAheadSystem_exp_iff {k LD τ : ℝ} (hk : k ≠ 0) (hLD : LD ≠ 0) (hτ : τ ≠ 0)
    (ρ₀ ψ φ V' : ℝ) (σ R U : ℂ) :
    let ρTilde : ℝ × ℝ → ℂ :=
      fun p ↦ R * Complex.exp (Complex.I * (k : ℂ) * (p.2 : ℂ) + σ * (p.1 : ℂ))
    let vTilde : ℝ × ℝ → ℂ :=
      fun p ↦ U * Complex.exp (Complex.I * (k : ℂ) * (p.2 : ℂ) + σ * (p.1 : ℂ))
    (∀ t x, linearizedLookAheadMassResidual ρ₀ ψ ρTilde vTilde t x = 0 ∧
        linearizedLookAheadMomentumResidual ψ φ V' τ LD ρTilde vTilde t x = 0) ↔
      wavePerturbationMatrix ρ₀ ψ φ V' τ LD k σ *ᵥ ![R, U] = 0 := by
  intro ρTilde vTilde
  have hexp_eval : ∀ t x : ℝ,
      let E : ℂ := Complex.exp (Complex.I * (k : ℂ) * (x : ℂ) + σ * (t : ℂ))
      let Mv : Fin 2 → ℂ := wavePerturbationMatrix ρ₀ ψ φ V' τ LD k σ *ᵥ ![R, U]
      linearizedLookAheadMassResidual ρ₀ ψ ρTilde vTilde t x = Mv 0 * E ∧
      linearizedLookAheadMomentumResidual ψ φ V' τ LD ρTilde vTilde t x = Mv 1 * E := by
    intro t x E Mv
    have hρt := (hasDerivAt_normalMode_time R k σ t x).deriv
    have hρx := (hasDerivAt_normalMode_space R k σ t x).deriv
    have hvt := (hasDerivAt_normalMode_time U k σ t x).deriv
    have hvx := (hasDerivAt_normalMode_space U k σ t x).deriv
    have hint_eq : (V' : ℂ) * ((LD : ℂ)⁻¹ * ∫ ξ in x..(x + LD), ρTilde (t, ξ)) =
        lookAheadWeight k LD V' * (R * E) := by
      have hint_mul : (V' : ℂ) * ((LD : ℂ)⁻¹ * ∫ ξ in x..(x + LD), ρTilde (t, ξ)) =
          (LD : ℂ)⁻¹ * ∫ ξ in x..(x + LD), (V' : ℂ) * ρTilde (t, ξ) := by
        calc (V' : ℂ) * ((LD : ℂ)⁻¹ * ∫ ξ in x..(x + LD), ρTilde (t, ξ))
            = (LD : ℂ)⁻¹ * ((V' : ℂ) * ∫ ξ in x..(x + LD), ρTilde (t, ξ)) := by ring
          _ = (LD : ℂ)⁻¹ * ∫ ξ in x..(x + LD), (V' : ℂ) * ρTilde (t, ξ) := by
              rw [intervalIntegral.integral_const_mul (V' : ℂ) (fun ξ ↦ ρTilde (t, ξ))]
      rw [hint_mul]
      simpa [ρTilde, E] using hasDerivAt_complexLookAheadAvg_exp hk hLD R σ (t : ℂ) (x : ℂ)
    constructor
    · dsimp [linearizedLookAheadMassResidual, ρTilde, vTilde]
      rw [hρt, hρx, hvx]
      dsimp [Mv, wavePerturbationMatrix, Matrix.mulVec, dotProduct, E]
      simp [Fin.sum_univ_two]
      ring
    · rw [linearizedLookAheadMomentumResidual, hint_eq]
      dsimp [vTilde, ρTilde]
      rw [hvt, hvx, hρt, hρx]
      have hτC : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ
      dsimp [Mv, wavePerturbationMatrix, Matrix.mulVec, dotProduct, E]
      simp [Fin.sum_univ_two]
      field_simp [hτC]
      ring
  constructor
  · intro hall
    have h0 := hall 0 0
    have hev := hexp_eval 0 0
    have hne : Complex.exp (Complex.I * (k : ℂ) * ((0 : ℝ) : ℂ) + σ * ((0 : ℝ) : ℂ)) ≠ 0 :=
      Complex.exp_ne_zero _
    ext i
    fin_cases i
    · exact (mul_eq_zero.mp (hev.1.symm.trans h0.1)).resolve_right hne
    · exact (mul_eq_zero.mp (hev.2.symm.trans h0.2)).resolve_right hne
  · intro hmul t x
    have hev := hexp_eval t x
    have h0 : (wavePerturbationMatrix ρ₀ ψ φ V' τ LD k σ *ᵥ ![R, U]) 0 = 0 :=
      congrFun hmul 0
    have h1 : (wavePerturbationMatrix ρ₀ ψ φ V' τ LD k σ *ᵥ ![R, U]) 1 = 0 :=
      congrFun hmul 1
    exact ⟨hev.1.trans (by rw [h0, zero_mul]), hev.2.trans (by rw [h1, zero_mul])⟩

/-- Characteristic determinant `det (wavePerturbationMatrix ρ₀ ψ φ V' τ LD k σ)` of the 2×2
look-ahead wave-perturbation linear system. -/
def wavePerturbationDet (ρ₀ ψ φ V' τ LD k : ℝ) (σ : ℂ) : ℂ :=
  (wavePerturbationMatrix ρ₀ ψ φ V' τ LD k σ).det

theorem wavePerturbationDet_def (ρ₀ ψ φ V' τ LD k : ℝ) (σ : ℂ) :
    wavePerturbationDet ρ₀ ψ φ V' τ LD k σ =
      (wavePerturbationMatrix ρ₀ ψ φ V' τ LD k σ).det := rfl

/-- **Complex quadratic reduction of the dispersion relation (`k, L_D, τ ≠ 0`)**:
substituting `z = σ + i k ψ` reduces `wavePerturbationDet ρ₀ ψ φ V' τ L_D k σ` to the monic
complex quadratic `z ^ 2 + (a + b I) z + (c + d I)` with real coefficients:
- `a = τ⁻¹`
- `b = -(k * ρ₀ * φ)`
- `c = ρ₀ * V' * (Real.cos (k * L_D) - 1) / (τ * L_D)`
- `d = ρ₀ * V' * Real.sin (k * L_D) / (τ * L_D)`. -/
theorem wavePerturbationDet_eq_quadratic {k LD τ : ℝ} (hk : k ≠ 0) (hLD : LD ≠ 0) (hτ : τ ≠ 0)
    (ρ₀ ψ φ V' : ℝ) (σ : ℂ) :
    let z : ℂ := σ + Complex.I * (k : ℂ) * (ψ : ℂ)
    let a : ℝ := τ⁻¹
    let b : ℝ := -(k * ρ₀ * φ)
    let c : ℝ := ρ₀ * V' * (Real.cos (k * LD) - 1) / (τ * LD)
    let d : ℝ := ρ₀ * V' * Real.sin (k * LD) / (τ * LD)
    wavePerturbationDet ρ₀ ψ φ V' τ LD k σ =
      z ^ 2 + ((a : ℂ) + (b : ℂ) * Complex.I) * z + ((c : ℂ) + (d : ℂ) * Complex.I) := by
  intro z a b c d
  rw [wavePerturbationDet_def, wavePerturbationMatrix_def, Matrix.det_fin_two]
  dsimp only [Matrix.of_apply]
  rw [lookAheadWeight_eq hk hLD V']
  have hτC : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ
  have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
  have hLDC : (LD : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hLD
  dsimp only [z, a, b, c, d]
  push_cast
  field_simp [hτC, hkC, hLDC]
  ring_nf
  rw [Complex.I_sq]
  ring

end Linearization

/-! ### 2. Exact Bilharz–Frank Stability Criterion & Positive/Boundary Regimes -/

section StabilityCriteria

/-- Exact Bilharz–Frank stability numerator governing `∀ σ, det = 0 → σ.re < 0` for the
look-ahead ARZ dispersion polynomial (after dividing out the positive common factor
`k * ρ₀ ^ 2 * (-V') / (τ ^ 2 * L_D)` when `k, L_D, τ, ρ₀ > 0` and `V' < 0`):
`((1 - cos (k * L_D)) / (k * ρ₀ * τ)) + sin (k * L_D) * (φ + (sin (k * L_D) / (k * L_D)) * V')`. -/
def lookAheadStabilityNum (ρ₀ φ V' τ LD k : ℝ) : ℝ :=
  (1 - Real.cos (k * LD)) / (k * ρ₀ * τ) +
    Real.sin (k * LD) * (φ + (Real.sin (k * LD) / (k * LD)) * V')

theorem lookAheadStabilityNum_def (ρ₀ φ V' τ LD k : ℝ) :
    lookAheadStabilityNum ρ₀ φ V' τ LD k =
      (1 - Real.cos (k * LD)) / (k * ρ₀ * τ) +
        Real.sin (k * LD) * (φ + (Real.sin (k * LD) / (k * LD)) * V') := rfl

private lemma bilharz_determinant_factor {k LD τ ρ₀ φ V' : ℝ}
    (hk : k ≠ 0) (hLD : LD ≠ 0) (hτ : τ ≠ 0) (hρ₀ : ρ₀ ≠ 0) :
    let a : ℝ := τ⁻¹
    let b : ℝ := -(k * ρ₀ * φ)
    let c : ℝ := ρ₀ * V' * (Real.cos (k * LD) - 1) / (τ * LD)
    let d : ℝ := ρ₀ * V' * Real.sin (k * LD) / (τ * LD)
    a * b * d + a ^ 2 * c - d ^ 2 =
      (k * ρ₀ ^ 2 * (-V') / (τ ^ 2 * LD)) * lookAheadStabilityNum ρ₀ φ V' τ LD k := by
  intro a b c d
  dsimp only [a, b, c, d]
  rw [lookAheadStabilityNum_def]
  field_simp [hk, hLD, hτ, hρ₀]
  ring_nf

/-- **Exact Necessary and Sufficient Linear Stability Criterion (Section 3)**:
for positive density `ρ₀ > 0`, relaxation `τ > 0`, look-ahead distance `L_D > 0`, wave number
`k > 0`, and strictly decreasing fundamental diagram slope `V' < 0`, every dispersion root `σ` of
`wavePerturbationDet ρ₀ ψ φ V' τ L_D k σ = 0` has strictly negative real part (`σ.re < 0`) if and
only if `0 < lookAheadStabilityNum ρ₀ φ V' τ L_D k`. -/
theorem forall_re_neg_wavePerturbationDet_iff {k LD τ ρ₀ : ℝ}
    (hk : 0 < k) (hLD : 0 < LD) (hτ : 0 < τ) (hρ₀ : 0 < ρ₀)
    (ψ φ : ℝ) {V' : ℝ} (hV' : V' < 0) :
    (∀ σ : ℂ, wavePerturbationDet ρ₀ ψ φ V' τ LD k σ = 0 → σ.re < 0) ↔
      0 < lookAheadStabilityNum ρ₀ φ V' τ LD k := by
  let a : ℝ := τ⁻¹
  let b : ℝ := -(k * ρ₀ * φ)
  let c : ℝ := ρ₀ * V' * (Real.cos (k * LD) - 1) / (τ * LD)
  let d : ℝ := ρ₀ * V' * Real.sin (k * LD) / (τ * LD)
  have hshift :
      (∀ σ : ℂ, wavePerturbationDet ρ₀ ψ φ V' τ LD k σ = 0 → σ.re < 0) ↔
        (∀ z : ℂ, z ^ 2 + ((a : ℂ) + (b : ℂ) * Complex.I) * z +
          ((c : ℂ) + (d : ℂ) * Complex.I) = 0 → z.re < 0) := by
    constructor
    · intro hall z hz
      let σ : ℂ := z - Complex.I * (k : ℂ) * (ψ : ℂ)
      have hdet : wavePerturbationDet ρ₀ ψ φ V' τ LD k σ = 0 := by
        rw [wavePerturbationDet_eq_quadratic hk.ne' hLD.ne' hτ.ne' ρ₀ ψ φ V' σ]
        dsimp [σ]
        rw [sub_add_cancel]
        exact hz
      have hre := hall σ hdet
      simpa [σ] using hre
    · intro hall σ hσ
      rw [wavePerturbationDet_eq_quadratic hk.ne' hLD.ne' hτ.ne' ρ₀ ψ φ V' σ] at hσ
      have hre := hall (σ + Complex.I * (k : ℂ) * (ψ : ℂ)) hσ
      simpa using hre
  rw [hshift, ODE.forall_re_neg_of_complex_quadratic_iff a b c d]
  have ha_pos : 0 < a := inv_pos.mpr hτ
  rw [bilharz_determinant_factor hk.ne' hLD.ne' hτ.ne' hρ₀.ne']
  have hfac_pos : 0 < k * ρ₀ ^ 2 * (-V') / (τ ^ 2 * LD) := by
    have hnegV : 0 < -V' := neg_pos.mpr hV'
    positivity
  exact ⟨fun ⟨_, hdet⟩ ↦ pos_of_mul_pos_right hdet hfac_pos.le,
    fun hnum ↦ ⟨ha_pos, mul_pos hfac_pos hnum⟩⟩

/-- **First-branch sufficient condition (`sin(k L_D) ≥ 0` and `cos(k L_D) < 1`)**:
whenever `k, L_D, τ, ρ₀ > 0`, `V' < 0`, `sin(k L_D) ≥ 0`, `cos(k L_D) < 1`, and
`φ + (sin(k L_D) / (k L_D)) * V' ≥ 0`, the dispersion polynomial is Hurwitz stable for every `τ > 0`
(making this regime genuinely `τ`-independent, in contrast to `sin(k L_D) < 0`). -/
theorem forall_re_neg_wavePerturbationDet_of_sin_nonneg {k LD τ ρ₀ : ℝ}
    (hk : 0 < k) (hLD : 0 < LD) (hτ : 0 < τ) (hρ₀ : 0 < ρ₀)
    (ψ φ : ℝ) {V' : ℝ} (hV' : V' < 0)
    (hcos : Real.cos (k * LD) < 1) (hsin : 0 ≤ Real.sin (k * LD))
    (hcrit : 0 ≤ φ + (Real.sin (k * LD) / (k * LD)) * V') :
    ∀ σ : ℂ, wavePerturbationDet ρ₀ ψ φ V' τ LD k σ = 0 → σ.re < 0 := by
  rw [forall_re_neg_wavePerturbationDet_iff hk hLD hτ hρ₀ ψ φ hV', lookAheadStabilityNum_def]
  have hterm1 : 0 < (1 - Real.cos (k * LD)) / (k * ρ₀ * τ) :=
    div_pos (sub_pos.mpr hcos) (by positivity)
  have hterm2 : 0 ≤ Real.sin (k * LD) * (φ + (Real.sin (k * LD) / (k * LD)) * V') :=
    mul_nonneg hsin hcrit
  linarith

/-- **Principal-lobe monotonicity of `sin x / x` on `(0, π]` (line 233)**:
on the positive principal lobe `(0, π]`, `x ↦ Real.sin x / x` is strictly decreasing. -/
theorem strictAntiOn_sinDiv_Ioc_pi :
    StrictAntiOn (fun x : ℝ ↦ Real.sin x / x) (Set.Ioc 0 Real.pi) := by
  let g : ℝ → ℝ := fun t ↦ t * Real.cos t - Real.sin t
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (-t * Real.sin t) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ ↦ s * Real.cos s)
        (1 * Real.cos t + t * (-Real.sin t)) t :=
      (hasDerivAt_id t).mul (Real.hasDerivAt_cos t)
    refine (h1.sub (Real.hasDerivAt_sin t)).congr_deriv ?_
    ring
  have hg_anti : StrictAntiOn g (Set.Icc 0 Real.pi) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 Real.pi)
      (by dsimp [g]; fun_prop) fun t ht ↦ ?_
    rw [interior_Icc] at ht
    rw [(hg_deriv t).deriv]
    have hsin : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2
    nlinarith [ht.1]
  refine strictAntiOn_of_deriv_neg (convex_Ioc 0 Real.pi) ?_ ?_
  · refine Real.continuousOn_sin.div continuousOn_id fun x hx ↦ hx.1.ne'
  · intro x hx
    rw [interior_Ioc] at hx
    have hx_ne : x ≠ 0 := hx.1.ne'
    have hd : HasDerivAt (fun t : ℝ ↦ Real.sin t / t)
        ((Real.cos x * x - Real.sin x * 1) / x ^ 2) x :=
      (Real.hasDerivAt_sin x).div (hasDerivAt_id x) hx_ne
    rw [hd.deriv]
    have hgx : g x < g 0 := hg_anti ⟨le_rfl, Real.pi_pos.le⟩ ⟨hx.1.le, hx.2.le⟩ hx.1
    have hg0 : g 0 = 0 := by simp [g]
    have hnum : Real.cos x * x - Real.sin x * 1 < 0 := by
      dsimp [g] at hgx
      linarith
    exact div_neg_of_neg_of_pos hnum (sq_pos_of_ne_zero hx_ne)

/-- **Stability-margin widening with look-ahead distance `L_D` on `(0, π]` (line 233)**:
for `k > 0`, `V' < 0`, and `0 < L_D₁ < L_D₂` with `k * L_D₂ ≤ π`, the principal stability margin
`φ + (sin (k * L_D) / (k * L_D)) * V'` is strictly larger at `L_D₂` than at `L_D₁`. -/
theorem lookAheadStabilityMargin_strictMonoOn_LD {k LD₁ LD₂ : ℝ} (hk : 0 < k)
    (hLD₁ : 0 < LD₁) (hLT : LD₁ < LD₂) (hpi : k * LD₂ ≤ Real.pi)
    (φ : ℝ) {V' : ℝ} (hV' : V' < 0) :
    φ + (Real.sin (k * LD₁) / (k * LD₁)) * V' <
      φ + (Real.sin (k * LD₂) / (k * LD₂)) * V' := by
  have hx₁ : k * LD₁ ∈ Set.Ioc 0 Real.pi := ⟨mul_pos hk hLD₁, by nlinarith⟩
  have hx₂ : k * LD₂ ∈ Set.Ioc 0 Real.pi := ⟨mul_pos hk (hLD₁.trans hLT), hpi⟩
  have hlt_x : k * LD₁ < k * LD₂ := mul_lt_mul_of_pos_left hLT hk
  have hsin_lt : Real.sin (k * LD₂) / (k * LD₂) < Real.sin (k * LD₁) / (k * LD₁) :=
    strictAntiOn_sinDiv_Ioc_pi hx₁ hx₂ hlt_x
  nlinarith

/-- **Short-range asymptotic limit (`L_D → 0⁺`, line 233 / classical ARZ subcharacteristic)**:
for fixed `k, τ, ρ₀ > 0`, as `L_D → 0⁺`,
`lookAheadStabilityNum ρ₀ φ V' τ L_D k / (k * L_D) → φ + V' = h'(ρ₀) + V'(ρ₀)`. -/
theorem tendsto_lookAheadStabilityNum_zero_right {k τ ρ₀ : ℝ}
    (hk : 0 < k) (hτ : 0 < τ) (hρ₀ : 0 < ρ₀) (φ V' : ℝ) :
    Filter.Tendsto
      (fun LD ↦ lookAheadStabilityNum ρ₀ φ V' τ LD k / (k * LD))
      (𝓝[>] 0) (𝓝 (φ + V')) := by
  have hmul : Filter.Tendsto (fun LD : ℝ ↦ k * LD) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((by simpa using (tendsto_const_nhds (x := k)).mul (tendsto_id (x := 𝓝 (0 : ℝ))) :
        Filter.Tendsto (fun LD : ℝ ↦ k * LD) (𝓝 0) (𝓝 0)).mono_left nhdsWithin_le_nhds)
      (Filter.eventually_of_mem self_mem_nhdsWithin fun x (hx : 0 < x) ↦ mul_pos hk hx)
  have hsinc : Filter.Tendsto (fun x : ℝ ↦ Real.sin x / x) (𝓝[>] 0) (𝓝 1) := by
    have hs := (Real.hasDerivAt_sin 0).tendsto_slope_zero_right
    have heq : (fun x : ℝ ↦ x⁻¹ • (Real.sin (0 + x) - Real.sin 0)) =
        fun x ↦ Real.sin x / x := by
      ext x
      simp [smul_eq_mul, div_eq_inv_mul]
    rw [heq, Real.cos_zero] at hs
    exact hs
  have hcos_tend : Filter.Tendsto (fun x : ℝ ↦ (1 - Real.cos x) / x ^ 2) (𝓝[>] 0) (𝓝 (1 / 2)) := by
    have hcos_eq : (fun x : ℝ ↦ (1 - Real.cos x) / x ^ 2) =
        fun x : ℝ ↦ (1 / 2) * (Real.sin (x / 2) / (x / 2)) ^ 2 := by
      ext x
      have hhalf : Real.cos x = 1 - 2 * Real.sin (x / 2) ^ 2 := by
        have h := Real.cos_two_mul (x / 2)
        have hsq : Real.cos (x / 2) ^ 2 = 1 - Real.sin (x / 2) ^ 2 := by
          linarith [Real.sin_sq_add_cos_sq (x / 2)]
        rw [show 2 * (x / 2) = x by ring, hsq] at h
        linarith
      rw [hhalf]
      by_cases hx : x = 0
      · simp [hx]
      · field_simp [hx]
        ring
    have hhalf_tend : Filter.Tendsto (fun x : ℝ ↦ x / 2) (𝓝[>] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((by simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).div_const (2 : ℝ) :
          Filter.Tendsto (fun x : ℝ ↦ x / 2) (𝓝 0) (𝓝 0)).mono_left nhdsWithin_le_nhds)
        (Filter.eventually_of_mem self_mem_nhdsWithin fun x (hx : 0 < x) ↦
          div_pos hx (by norm_num))
    rw [hcos_eq]
    simpa using ((hsinc.comp hhalf_tend).pow 2).const_mul (1 / 2 : ℝ)
  have h1 : Filter.Tendsto (fun x : ℝ ↦ ((1 - Real.cos x) / x ^ 2) * x / (k * ρ₀ * τ))
      (𝓝[>] 0) (𝓝 (((1 / 2 : ℝ) * 0) / (k * ρ₀ * τ))) := by
    refine (((hcos_tend.mul (tendsto_id.mono_left nhdsWithin_le_nhds))).div_const
      (k * ρ₀ * τ))
  have h2 : Filter.Tendsto
      (fun x : ℝ ↦ (Real.sin x / x) * (φ + (Real.sin x / x) * V'))
      (𝓝[>] 0) (𝓝 (1 * (φ + 1 * V'))) :=
    hsinc.mul (tendsto_const_nhds.add (hsinc.mul tendsto_const_nhds))
  have heq : (fun LD : ℝ ↦ lookAheadStabilityNum ρ₀ φ V' τ LD k / (k * LD)) =
      fun LD : ℝ ↦
        (((1 - Real.cos (k * LD)) / (k * LD) ^ 2) * (k * LD) / (k * ρ₀ * τ) +
          (Real.sin (k * LD) / (k * LD)) * (φ + (Real.sin (k * LD) / (k * LD)) * V')) := by
    ext LD
    rw [lookAheadStabilityNum_def]
    by_cases hLD : LD = 0
    · simp [hLD]
    · have hkLD : k * LD ≠ 0 := mul_ne_zero hk.ne' hLD
      field_simp [hk.ne', hLD, hkLD, hρ₀.ne', hτ.ne']
  rw [heq]
  have hzero : ((1 / 2 : ℝ) * 0) / (k * ρ₀ * τ) + 1 * (φ + 1 * V') = φ + V' := by ring
  rw [← hzero]
  exact (h1.comp hmul).add (h2.comp hmul)

/-- **Classical ARZ subcharacteristic limit (`L_D → 0⁺`)**: if `k, τ, ρ₀ > 0` and `V' < 0`,
stability persists for all sufficiently small `L_D > 0` whenever `h'(ρ₀) + V'(ρ₀) > 0`, and
stability fails for all sufficiently small `L_D > 0` whenever `h'(ρ₀) + V'(ρ₀) < 0`. -/
theorem classicalARZ_subcharacteristic_limit_iff {k τ ρ₀ : ℝ}
    (hk : 0 < k) (hτ : 0 < τ) (hρ₀ : 0 < ρ₀)
    (ψ φ : ℝ) {V' : ℝ} (hV' : V' < 0) :
    (φ + V' > 0 → ∀ᶠ LD in 𝓝[>] 0,
      ∀ σ : ℂ, wavePerturbationDet ρ₀ ψ φ V' τ LD k σ = 0 → σ.re < 0) ∧
    (φ + V' < 0 → ∀ᶠ LD in 𝓝[>] 0,
      ¬ (∀ σ : ℂ, wavePerturbationDet ρ₀ ψ φ V' τ LD k σ = 0 → σ.re < 0)) := by
  have ht := tendsto_lookAheadStabilityNum_zero_right hk hτ hρ₀ φ V'
  constructor
  · intro hpos
    filter_upwards [ht.eventually (lt_mem_nhds hpos), self_mem_nhdsWithin] with LD hratio hLD
    have hnum : 0 < lookAheadStabilityNum ρ₀ φ V' τ LD k := by
      have hkLD : 0 < k * LD := mul_pos hk hLD
      exact (div_pos_iff_of_pos_right hkLD).mp hratio
    exact (forall_re_neg_wavePerturbationDet_iff hk hLD hτ hρ₀ ψ φ hV').mpr hnum
  · intro hneg
    filter_upwards [ht.eventually (gt_mem_nhds hneg), self_mem_nhdsWithin] with LD hratio hLD
    have hnum : ¬ 0 < lookAheadStabilityNum ρ₀ φ V' τ LD k := by
      have hkLD : 0 < k * LD := mul_pos hk hLD
      have hlt : lookAheadStabilityNum ρ₀ φ V' τ LD k < 0 :=
        (div_neg_iff.mp hratio).elim (fun h ↦ absurd hkLD h.2.not_gt) (fun h ↦ h.1)
      linarith
    rwa [forall_re_neg_wavePerturbationDet_iff hk hLD hτ hρ₀ ψ φ hV']

/-- **Remark 2 full ring-road dispersion roots (`L_D = L`, lines 234–236)**:
when `L_D = L` and the perturbation is `L`-periodic (`k * L = 2π m` for `m : ℤ`),
`lookAheadWeight = 0` and `wavePerturbationDet` factors explicitly into the neutral transport
mode `σ = -i k ψ` (`re = 0`) and the exponentially damped acoustic mode
`σ = -1/τ + i k (ρ₀ φ - ψ)` (`re = -1/τ`). -/
theorem wavePerturbationDet_fullRing_iff {L : ℝ} (m : ℤ)
    (hk : ℝ) (hkm : hk * L = 2 * Real.pi * (m : ℝ))
    (ρ₀ ψ φ V' τ : ℝ) (σ : ℂ) :
    wavePerturbationDet ρ₀ ψ φ V' τ L hk σ = 0 ↔
      σ = -(Complex.I * (hk : ℂ) * (ψ : ℂ)) ∨
        σ = -(1 / (τ : ℂ)) + Complex.I * (hk : ℂ) * ((ρ₀ * φ - ψ : ℝ) : ℂ) := by
  have hζ : lookAheadWeight hk L V' = 0 := lookAheadWeight_eq_zero_of_period V' m hkm
  rw [wavePerturbationDet_def, wavePerturbationMatrix_def, Matrix.det_fin_two]
  dsimp only [Matrix.of_apply]
  rw [hζ, zero_div, sub_zero]
  have halg : (σ + Complex.I * (hk : ℂ) * (ψ : ℂ)) *
        (σ + Complex.I * (hk : ℂ) * (ψ : ℂ) + 1 / (τ : ℂ)) -
      (Complex.I * (hk : ℂ) * (ρ₀ : ℂ)) *
        (σ * (φ : ℂ) + Complex.I * (hk : ℂ) * (ψ : ℂ) * (φ : ℂ)) =
      (σ + Complex.I * (hk : ℂ) * (ψ : ℂ)) *
        (σ - (-(1 / (τ : ℂ)) + Complex.I * (hk : ℂ) * ((ρ₀ * φ - ψ : ℝ) : ℂ))) := by
    push_cast
    ring
  rw [halg, mul_eq_zero, add_eq_zero_iff_eq_neg, sub_eq_zero]

/-- **Remark 2 full ring-road stability (`L_D = L`, lines 234–236)**:
for every `τ > 0` and every `L`-periodic Fourier mode `k` (`k * L = 2π m`), every dispersion
eigenvalue satisfies `σ.re ≤ 0` unconditionally (with neutral mode `σ.re = 0` and damped mode
`σ.re = -1/τ < 0`). -/
theorem forall_re_nonpos_wavePerturbationDet_fullRing {L τ : ℝ} (hτ : 0 < τ) (m : ℤ)
    (hk : ℝ) (hkm : hk * L = 2 * Real.pi * (m : ℝ))
    (ρ₀ ψ φ V' : ℝ) :
    ∀ σ : ℂ, wavePerturbationDet ρ₀ ψ φ V' τ L hk σ = 0 → σ.re ≤ 0 := by
  intro σ hσ
  rw [wavePerturbationDet_fullRing_iff m hk hkm] at hσ
  rcases hσ with rfl | rfl
  · simp
  · have hτinv : 0 ≤ (τ : ℝ)⁻¹ := (inv_pos.mpr hτ).le
    simp
    linarith

end StabilityCriteria

/-! ### 3. Section 5 Parameter Instantiation & Erratum 3 Disproofs -/

section Sec5AndErratum3

/-- Printed linear stability criterion from Section 3 (line 231):
`h'(ρ₀) + (|sin(k L_D)| / (k L_D)) * V'(ρ₀) > 0`. -/
def printedStabilityCriterion (φ V' LD k : ℝ) : Prop :=
  0 < φ + (|Real.sin (k * LD)| / (k * LD)) * V'

theorem printedStabilityCriterion_def (φ V' LD k : ℝ) :
    printedStabilityCriterion φ V' LD k =
      (0 < φ + (|Real.sin (k * LD)| / (k * LD)) * V') := rfl

/-- Exact parameters for Section 5's equilibrium state (`ρ₀ = 56`, `ρ_f = 10`, `ρ_j = 140`,
`v_f = 20`, `τ = 3`):
- equilibrium velocity `ψ = 168 / 13`,
- fundamental diagram slope `V'(56) = -2 / 13 < 0`,
- pressure derivative `φ = h'(56) = 4 * 130 / (√(23 / 42) * 84 ^ 2)`. -/
private lemma sec5_params_values :
    let V := greenshieldsTriangularFD 20 10 140
    let h := arzPressure 10 140
    let ρ₀ : ℝ := 56
    let V' : ℝ := -2 / 13
    let φ : ℝ := 4 * 130 / (Real.sqrt (23 / 42) * 84 ^ 2)
    HasDerivAt V V' ρ₀ ∧
      HasDerivAt h φ ρ₀ ∧
      V' < 0 ∧
      0 < φ ∧
      φ + V' < 0 := by
  intro V h ρ₀ V' φ
  have hVd : HasDerivAt V V' ρ₀ := by
    simpa [V, V', ρ₀, show (-20 : ℝ) / (140 - 10) = -2 / 13 by norm_num] using
      hasDerivAt_greenshieldsTriangularFD_of_mem_Ioo (vf := 20) (ρf := 10) (ρj := 140) (ρ := 56)
        (by norm_num) (by norm_num)
  have hhd : HasDerivAt h φ ρ₀ := by
    have h1 := (hasDerivAt_arzPressure_of_mem_Ioo (ρf := 10) (ρj := 140) (ρ := 56)
      (by norm_num) (by norm_num)).1
    have hnum : ((56 : ℝ) - 10) / ((140 : ℝ) - 56) = 23 / 42 := by norm_num
    have hspan : (140 : ℝ) - 10 = 130 := by norm_num
    have hrem : (140 : ℝ) - 56 = 84 := by norm_num
    rw [hnum, hspan, hrem] at h1
    exact h1
  have hsq : 0 < Real.sqrt (23 / 42) := Real.sqrt_pos.mpr (by norm_num)
  have hφ_pos : 0 < φ := by dsimp [φ]; positivity
  have hφ_lt : φ < 2 / 13 := by
    dsimp [φ]
    rw [div_lt_iff₀ (by positivity)]
    have hsqrt_gt : (73 / 100 : ℝ) < Real.sqrt (23 / 42) := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    have h84 : (84 : ℝ) ^ 2 = 7056 := by norm_num
    rw [h84]
    linarith
  have hlt_sum : φ + V' < 0 := by
    dsimp [V']
    linarith
  exact ⟨hVd, hhd, by norm_num, hφ_pos, hlt_sum⟩

/-- **Section 5 baseline instability of local ARZ (`L_D → 0⁺`, Figure \ref{SimuARZ})**:
at Section 5's equilibrium `ρ₀ = 56` (`v_f = 20, ρ_f = 10, ρ_j = 140, τ = 3`), the subcharacteristic
quantity `h'(56) + V'(56)` is strictly negative, so for any wave number `k > 0` the look-ahead
model is linearly unstable for all sufficiently small `L_D > 0`. -/
theorem sec5_localARZ_unstable_at_56 {k : ℝ} (hk : 0 < k) :
    let ψ := greenshieldsTriangularFD 20 10 140 56
    let V' : ℝ := -2 / 13
    let φ : ℝ := 4 * 130 / (Real.sqrt (23 / 42) * 84 ^ 2)
    HasDerivAt (greenshieldsTriangularFD 20 10 140) V' 56 ∧
      HasDerivAt (arzPressure 10 140) φ 56 ∧
      φ + V' < 0 ∧
      ∀ᶠ LD in 𝓝[>] 0,
        ¬ (∀ σ : ℂ, wavePerturbationDet 56 ψ φ V' 3 LD k σ = 0 → σ.re < 0) := by
  intro ψ V' φ
  obtain ⟨hVd, hhd, hV', _, hneg⟩ := sec5_params_values
  refine ⟨hVd, hhd, hneg, ?_⟩
  exact (classicalARZ_subcharacteristic_limit_iff hk (by norm_num) (by norm_num) ψ φ hV').2 hneg

/-- **Section 5 stability at `L_D = 100` m (`k = 2π / 1000`, Figure \ref{SimuLd100})**:
for the fundamental ring-road mode `k = 2π / 1000`, `L_D = 100`, `τ = 3`, `ρ₀ = 56`,
every root of `wavePerturbationDet` has strictly negative real part (`σ.re < 0`). -/
theorem sec5_lookAhead_stable_Ld100 :
    let ψ := greenshieldsTriangularFD 20 10 140 56
    let V' : ℝ := -2 / 13
    let φ : ℝ := 4 * 130 / (Real.sqrt (23 / 42) * 84 ^ 2)
    let k : ℝ := 2 * Real.pi / 1000
    ∀ σ : ℂ, wavePerturbationDet 56 ψ φ V' 3 100 k σ = 0 → σ.re < 0 := by
  intro ψ V' φ k
  obtain ⟨_, _, hV', hφ_pos, _⟩ := sec5_params_values
  have hk_pos : 0 < k := by dsimp [k]; positivity
  rw [forall_re_neg_wavePerturbationDet_iff hk_pos (by norm_num) (by norm_num) (by norm_num)
    ψ φ hV', lookAheadStabilityNum_def]
  have hkL : k * 100 = Real.pi / 5 := by dsimp [k]; ring
  rw [hkL]
  have hcos : Real.cos (Real.pi / 5) = (1 + Real.sqrt 5) / 4 := Real.cos_pi_div_five
  have hsin_sq : Real.sin (Real.pi / 5) ^ 2 = (10 - 2 * Real.sqrt 5) / 16 := by
    have h1 := Real.sin_sq_add_cos_sq (Real.pi / 5)
    rw [hcos] at h1
    have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    linarith
  have hsin_pos : 0 < Real.sin (Real.pi / 5) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hpi_gt : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi_lt : Real.pi < 4 := Real.pi_lt_four
  have hk_lt : k < 8 / 1000 := by dsimp [k]; linarith
  have hterm1 : (1 - Real.cos (Real.pi / 5)) / (k * 56 * 3) > (1 / 8 : ℝ) := by
    have hcos_lt : Real.cos (Real.pi / 5) < 81 / 100 := by
      rw [hcos]
      have h5 : Real.sqrt 5 < 224 / 100 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      linarith
    have hnum_gt : (1 - Real.cos (Real.pi / 5)) > 19 / 100 := by linarith
    have hden_lt : k * 56 * 3 < 1344 / 1000 := by nlinarith
    have hden_pos : 0 < k * 56 * 3 := by positivity
    rw [gt_iff_lt, lt_div_iff₀ hden_pos]
    linarith
  have hsin_sq_le : Real.sin (Real.pi / 5) ^ 2 < 277 / 800 := by
    rw [hsin_sq]
    have h5 : 223 / 100 < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith
  have hterm3 : Real.sin (Real.pi / 5) * ((Real.sin (Real.pi / 5) / (Real.pi / 5)) * V') >
      -(1 / 10 : ℝ) := by
    have hpi5_gt : (3 / 5 : ℝ) < Real.pi / 5 := by linarith
    have hrat_lt : Real.sin (Real.pi / 5) ^ 2 / (Real.pi / 5) < (277 / 800) / (3 / 5) :=
      div_lt_div₀ hsin_sq_le hpi5_gt.le (by positivity) (by positivity)
    have hrew : Real.sin (Real.pi / 5) * ((Real.sin (Real.pi / 5) / (Real.pi / 5)) * V') =
        (Real.sin (Real.pi / 5) ^ 2 / (Real.pi / 5)) * V' := by ring
    rw [hrew]
    dsimp [V']
    nlinarith
  have hterm2 : 0 < Real.sin (Real.pi / 5) * φ := mul_pos hsin_pos hφ_pos
  linarith

/-- **Section 5 full ring-road stability at `L_D = 1000 = L` (Figure \ref{SimuLdmax})**:
for every periodic wave number `k = 2π m / 1000` (`m : ℤ`), every root satisfies `σ.re ≤ 0`. -/
theorem sec5_lookAhead_neutral_Ld1000 (m : ℤ) :
    let ψ := greenshieldsTriangularFD 20 10 140 56
    let V' : ℝ := -2 / 13
    let φ : ℝ := 4 * 130 / (Real.sqrt (23 / 42) * 84 ^ 2)
    let k : ℝ := 2 * Real.pi * (m : ℝ) / 1000
    ∀ σ : ℂ, wavePerturbationDet 56 ψ φ V' 3 1000 k σ = 0 → σ.re ≤ 0 := by
  intro ψ V' φ k
  exact forall_re_nonpos_wavePerturbationDet_fullRing (by norm_num) m k
    (by dsimp [k]; ring) 56 ψ φ V'

/-- **Erratum 3 counterexample, Part 1 (line 233)**:
the function `x ↦ |Real.sin x| / x` is NOT antitone on `(0, ∞)`. Indeed,
`0 = |sin π| / π < 2 / (3π) = |sin (3π/2)| / (3π/2)`. -/
theorem errata_absSinDiv_not_antitone :
    ¬ AntitoneOn (fun x : ℝ ↦ |Real.sin x| / x) (Set.Ioi 0) := by
  intro hanti
  have hpi_mem : Real.pi ∈ Set.Ioi (0 : ℝ) := Real.pi_pos
  have h3_mem : 3 * Real.pi / 2 ∈ Set.Ioi (0 : ℝ) :=
    div_pos (mul_pos (by norm_num) Real.pi_pos) (by norm_num)
  have hle : Real.pi ≤ 3 * Real.pi / 2 := by linarith [Real.pi_pos]
  have hcomp : |Real.sin (3 * Real.pi / 2)| / (3 * Real.pi / 2) ≤
      |Real.sin Real.pi| / Real.pi := hanti hpi_mem h3_mem hle
  have hleft : |Real.sin Real.pi| / Real.pi = 0 := by simp [Real.sin_pi]
  have hright : |Real.sin (3 * Real.pi / 2)| / (3 * Real.pi / 2) = 2 / (3 * Real.pi) := by
    have hsin : Real.sin (3 * Real.pi / 2) = -1 := by
      rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi,
        Real.sin_pi_div_two]
    rw [hsin, abs_neg, abs_one]
    field_simp [Real.pi_ne_zero]
  rw [hleft, hright] at hcomp
  have hpos : 0 < 2 / (3 * Real.pi) := by positivity
  linarith

/-- **Erratum 3 counterexample, Part 2a (Section 5 instantiation at
`L_D = 15, τ = 3, k = π / 10`)**:
on Section 5's exact fundamental diagram `greenshieldsTriangularFD 20 10 140`, pressure
`arzPressure 10 140`, base density `ρ₀ = 56`, relaxation `τ = 3`, and look-ahead distance
`L_D = 15`, at wave number `k = π / 10` (so `k * L_D = 3π / 2`), the printed criterion
`printedStabilityCriterion φ V' 15 (π / 10)` holds strictly
(`h'(56) + |sin(3π/2)|/(3π/2) * V'(56) > 0`),
yet `wavePerturbationDet 56 ψ φ V' 3 15 (π / 10)` fails Hurwitz stability and admits an eigenvalue
`σ` with strictly positive real part `σ.re > 0`. -/
theorem errata_printedStabilityCriterion_sec5_unstable_Ld15 :
    let ψ := greenshieldsTriangularFD 20 10 140 56
    let V' : ℝ := -2 / 13
    let φ : ℝ := 4 * 130 / (Real.sqrt (23 / 42) * 84 ^ 2)
    let k : ℝ := Real.pi / 10
    printedStabilityCriterion φ V' 15 k ∧
      ∃ σ : ℂ, wavePerturbationDet 56 ψ φ V' 3 15 k σ = 0 ∧ 0 < σ.re := by
  intro ψ V' φ k
  obtain ⟨_, _, hV', hφ_pos, _⟩ := sec5_params_values
  have hk_pos : 0 < k := by dsimp [k]; positivity
  have hkL : k * 15 = 3 * Real.pi / 2 := by dsimp [k]; ring
  have hsin : Real.sin (3 * Real.pi / 2) = -1 := by
    rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi,
      Real.sin_pi_div_two]
  have hcos : Real.cos (3 * Real.pi / 2) = 0 := by
    rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi,
      Real.cos_pi_div_two, neg_zero]
  have hφ_gt : (9 / 100 : ℝ) < φ := by
    dsimp [φ]
    rw [lt_div_iff₀ (by positivity)]
    have hsqrt_lt : Real.sqrt (23 / 42) < 75 / 100 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    have h84 : (84 : ℝ) ^ 2 = 7056 := by norm_num
    rw [h84]
    linarith
  have hpi_gt : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hprinted : printedStabilityCriterion φ V' 15 k := by
    rw [printedStabilityCriterion_def, hkL, hsin, abs_neg, abs_one]
    have hbound : (1 / (3 * Real.pi / 2)) * V' > -(1 / 20 : ℝ) := by
      have h1 : (1 / (3 * Real.pi / 2)) < 2 / 9 := by
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]
        linarith
      dsimp [V']
      nlinarith
    linarith
  have hnum_neg : lookAheadStabilityNum 56 φ V' 3 15 k < 0 := by
    rw [lookAheadStabilityNum_def, hkL, hsin, hcos, sub_zero]
    have hpi_lt : Real.pi < 4 := Real.pi_lt_four
    have hterm1 : (1 : ℝ) / (k * 56 * 3) < 1 / 50 := by
      have hk_gt : (3 / 10 : ℝ) < k := by dsimp [k]; linarith
      have hden : 50 < k * 56 * 3 := by nlinarith
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      linarith
    have hrew2 : (-1 : ℝ) * (φ + (-1 / (3 * Real.pi / 2)) * V') =
        -φ + (1 / (3 * Real.pi / 2)) * V' := by ring
    have hneg_term : (1 / (3 * Real.pi / 2)) * V' < 0 := by
      have hpos1 : 0 < 1 / (3 * Real.pi / 2) := by positivity
      dsimp [V']
      nlinarith
    rw [hrew2]
    linarith
  have hnot_stable : ¬ (∀ σ : ℂ, wavePerturbationDet 56 ψ φ V' 3 15 k σ = 0 → σ.re < 0) := by
    rw [forall_re_neg_wavePerturbationDet_iff hk_pos (by norm_num) (by norm_num) (by norm_num)
      ψ φ hV']
    dsimp [V'] at hnum_neg ⊢
    linarith
  push Not at hnot_stable
  obtain ⟨σ, hσ, hre⟩ := hnot_stable
  have hre_ne : σ.re ≠ 0 := by
    intro hre0
    let z : ℂ := σ + Complex.I * (k : ℂ) * (ψ : ℂ)
    have hz_re : z.re = 0 := by simp [z, hre0]
    let a : ℝ := (3 : ℝ)⁻¹
    let b : ℝ := -(k * 56 * φ)
    let c : ℝ := 56 * V' * (Real.cos (k * 15) - 1) / (3 * 15)
    let d : ℝ := 56 * V' * Real.sin (k * 15) / (3 * 15)
    have hz_eq : z ^ 2 + ((a : ℂ) + (b : ℂ) * Complex.I) * z +
        ((c : ℂ) + (d : ℂ) * Complex.I) = 0 := by
      have hq := wavePerturbationDet_eq_quadratic hk_pos.ne' (by norm_num : (15 : ℝ) ≠ 0)
        (by norm_num : (3 : ℝ) ≠ 0) 56 ψ φ V' σ
      rw [← hq]
      exact hσ
    let y : ℝ := z.im
    have hz_form : z = (y : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [y, hz_re]
    rw [hz_form] at hz_eq
    have hre_part := congrArg Complex.re hz_eq
    have him_part := congrArg Complex.im hz_eq
    simp only [Complex.zero_re, Complex.zero_im, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, sq] at hre_part him_part
    have hy_eq : a * y + d = 0 := by linarith
    have hreal_eq : -y ^ 2 - b * y + c = 0 := by linarith
    have hbil : a * b * d + a ^ 2 * c - d ^ 2 = 0 := by
      have ha_ne : a ≠ 0 := by dsimp [a]; norm_num
      have hyd : y = -d / a := by
        rw [eq_div_iff ha_ne]
        linarith
      rw [hyd] at hreal_eq
      field_simp [ha_ne] at hreal_eq
      linarith
    rw [bilharz_determinant_factor hk_pos.ne' (by norm_num) (by norm_num) (by norm_num)] at hbil
    have hfac_pos : 0 < k * 56 ^ 2 * (-V') / (3 ^ 2 * 15) := by
      have hnegV : 0 < -V' := neg_pos.mpr hV'
      positivity
    have hnum_zero : lookAheadStabilityNum 56 φ V' 3 15 k = 0 :=
      (mul_eq_zero.mp hbil).resolve_left hfac_pos.ne'
    linarith
  exact ⟨hprinted, σ, hσ, lt_of_le_of_ne hre hre_ne.symm⟩

/-- **Erratum 3 counterexample, Part 2b (General `τ`-dependence failure for `sin(k L_D) < 0`)**:
for any `ρ₀, ψ, φ, LD, k > 0` with `V' < 0`, `k * LD = 3π/2`, and
`0 < φ + V' / (3π/2)`, the printed criterion holds strictly while for all
`τ > 1 / (k * ρ₀ * (φ + (-V') / (3π/2)))`, the system is linearly unstable. -/
theorem errata_printedStabilityCriterion_fails_large_tau {k LD ρ₀ φ V' : ℝ}
    (hk : 0 < k) (hLD : 0 < LD) (hρ₀ : 0 < ρ₀) (hV' : V' < 0)
    (hkL : k * LD = 3 * Real.pi / 2)
    (hlow : 0 < φ + (1 / (3 * Real.pi / 2)) * V') (ψ τ : ℝ)
    (hτ : 1 / (k * ρ₀ * (φ + (1 / (3 * Real.pi / 2)) * (-V'))) < τ) :
    printedStabilityCriterion φ V' LD k ∧
      ¬ (∀ σ : ℂ, wavePerturbationDet ρ₀ ψ φ V' τ LD k σ = 0 → σ.re < 0) := by
  have hsin : Real.sin (3 * Real.pi / 2) = -1 := by
    rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi,
      Real.sin_pi_div_two]
  have hcos : Real.cos (3 * Real.pi / 2) = 0 := by
    rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi,
      Real.cos_pi_div_two, neg_zero]
  have hprinted : printedStabilityCriterion φ V' LD k := by
    rw [printedStabilityCriterion_def, hkL, hsin, abs_neg, abs_one]
    exact hlow
  have hgap : 0 < φ + (1 / (3 * Real.pi / 2)) * (-V') := by
    have hpos1 : 0 < 1 / (3 * Real.pi / 2) := by positivity
    nlinarith
  have hden_pos : 0 < k * ρ₀ * (φ + (1 / (3 * Real.pi / 2)) * (-V')) := by positivity
  have hτ_pos : 0 < τ := lt_trans (one_div_pos.mpr hden_pos) hτ
  have hnot : ¬ (∀ σ : ℂ, wavePerturbationDet ρ₀ ψ φ V' τ LD k σ = 0 → σ.re < 0) := by
    rw [forall_re_neg_wavePerturbationDet_iff hk hLD hτ_pos hρ₀ ψ φ hV', lookAheadStabilityNum_def,
      hkL, hsin, hcos, sub_zero]
    have hinv : 1 / τ < k * ρ₀ * (φ + (1 / (3 * Real.pi / 2)) * (-V')) :=
      (one_div_lt hden_pos hτ_pos).mp hτ
    have hmul : 1 < k * ρ₀ * τ * (φ + (1 / (3 * Real.pi / 2)) * (-V')) := by
      have h2 := mul_lt_mul_of_pos_left hinv hτ_pos
      rw [mul_one_div_cancel hτ_pos.ne'] at h2
      linarith
    have hterm1 : (1 : ℝ) / (k * ρ₀ * τ) < φ + (1 / (3 * Real.pi / 2)) * (-V') := by
      rw [div_lt_iff₀ (by positivity)]
      linarith
    have halg : (1 - (0 : ℝ)) / (k * ρ₀ * τ) +
        (-1) * (φ + (-1 / (3 * Real.pi / 2)) * V') =
        (1 : ℝ) / (k * ρ₀ * τ) - (φ + (1 / (3 * Real.pi / 2)) * (-V')) := by ring
    linarith
  exact ⟨hprinted, hnot⟩

end Sec5AndErratum3

end Papers.arxiv_2407_20554
