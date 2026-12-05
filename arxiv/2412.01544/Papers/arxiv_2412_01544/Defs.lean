module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Håkan Andréasson, Markus Kunze, Gerhard
   Rein, "Steady states of the spherically symmetric Vlasov-Poisson system as fixed points of a
   mass-preserving algorithm", arXiv:2412.01544 (arXiv:2412.01544v1),
   https://arxiv.org/abs/2412.01544. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Basic

import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Potential

/-!
# Vlasov-Poisson Setup, Steady States, and Polytropic Ansatz

This module formalizes the foundational objects and setup from Sections 2 and 3 of Håkan
Andréasson, Markus Kunze, and Gerhard Rein, *Steady states of the spherically symmetric
Vlasov-Poisson system as fixed points of a mass-preserving algorithm* (`arXiv:2412.01544v1`),
under standard Lean axioms:

1. **Positive-part real power `(x)_+^k`**: `posPartRpow k x` defined as `x ^ k` for `0 < x` and
   `0` for `x ≤ 0`, avoiding `0 ^ (0 : ℝ) = 1` at `k = 0`.
2. **Section 2 general Vlasov-Poisson setup**: particle energy `particleEnergy`, angular momentum
   invariants (`sphericalAngMomSq`, `axialAngMomThird`), gravitational potential `gravPotential`
   (matching `-∫ ρ(y)/‖x - y‖ dy = -4π (G₃ ⋆ ρ)(x)`), induced density `inducedDensityGen`,
   amplitude `amplitudeGen`, fixed-point map `massPreservingOpGen`, distributional/classical
   steady-state predicates (`IsDistributionalVlasovSol`, `IsVlasovPoissonSteadyState`,
   `IsClassicalVlasovPoissonSteadyState`), the fixed-point-to-steady-state implication (using the
   corrected prefactor `amplitudeGen M ρ̃*` rather than `A(ρ*)⁻¹`), and an explicit counterexample
   for the Section 2 prefactor discrepancy.
3. **Section 3 polytropic ansatz and constant `c_k`**: `polytropicAnsatz`, `polytropicConst`,
   positivity `polytropicConst_pos` for `k > -1`, and exact evaluations `polytropicConst_zero` and
   `polytropicConst_neg_half`.

## Main declarations

* `Papers.«arxiv-2412.01544».posPartRpow`, `continuous_posPartRpow`, `measurable_posPartRpow`
* `Papers.«arxiv-2412.01544».particleEnergy`, `sphericalAngMomSq`, `axialAngMomThird`,
  `gravPotential`, `gravPotential_eq_neg_four_pi_mul_newtonianKernel_conv`,
  `inducedDensityGen`, `amplitudeGen`, `massPreservingOpGen`
* `Papers.«arxiv-2412.01544».IsDistributionalVlasovSol`, `IsVlasovPoissonSteadyState`,
  `IsClassicalVlasovPoissonSteadyState`, `isVlasovPoissonSteadyState_of_fixedPt`,
  `section2_prefactor_counterexample`
* `Papers.«arxiv-2412.01544».polytropicAnsatz`, `polytropicConst`, `polytropicConst_pos`,
  `polytropicConst_zero`, `polytropicConst_neg_half`

## Source correspondence

* `main.tex` (`arXiv:2412.01544v1`):
  * Section 2 (lines 152–198): `\label{ansatz}` (`particleEnergy`, `sphericalAngMomSq`,
    `axialAngMomThird`, `gravPotential`, `inducedDensityGen`, `amplitudeGen`,
    `massPreservingOpGen`, `IsVlasovPoissonSteadyState`, `isVlasovPoissonSteadyState_of_fixedPt`,
    `section2_prefactor_counterexample`).
  * Section 3 (lines 204–211, 247–251): `\label{polyansatz}`, `polytropicAnsatz`,
    `polytropicConst`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2412_01544

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set Topology
open scoped Convolution ENNReal NNReal RealInnerProductSpace

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-! ### 1. Positive-part real power `(x)_+^k` -/

section PosPartRpow

/-- Positive-part real power `(x)_+^k`: `x ^ k` for `0 < x` and `0` for `x ≤ 0`.
Defining `posPartRpow k 0 = 0` ensures `(x)_+^k` vanishes outside `{0 < x}` even at `k = 0`. -/
def posPartRpow (k x : ℝ) : ℝ :=
  if 0 < x then x ^ k else 0

theorem posPartRpow_def (k x : ℝ) :
    posPartRpow k x = if 0 < x then x ^ k else 0 := rfl

@[simp, grind =]
theorem posPartRpow_of_pos {k x : ℝ} (hx : 0 < x) : posPartRpow k x = x ^ k := by
  simp [posPartRpow, hx]

@[simp, grind =]
theorem posPartRpow_of_nonpos {k x : ℝ} (hx : x ≤ 0) : posPartRpow k x = 0 := by
  simp [posPartRpow, hx.not_gt]

@[grind =]
theorem posPartRpow_zero_arg (k : ℝ) : posPartRpow k 0 = 0 :=
  posPartRpow_of_nonpos le_rfl

theorem posPartRpow_nonneg (k x : ℝ) : 0 ≤ posPartRpow k x := by
  by_cases hx : 0 < x
  · rw [posPartRpow_of_pos hx]
    exact Real.rpow_nonneg hx.le k
  · rw [posPartRpow_of_nonpos (not_lt.mp hx)]

theorem posPartRpow_pos_iff {k x : ℝ} : 0 < posPartRpow k x ↔ 0 < x := by
  by_cases hx : 0 < x
  · simp [hx, Real.rpow_pos_of_pos hx]
  · rw [posPartRpow_of_nonpos (not_lt.mp hx)]
    simp [hx]

theorem posPartRpow_eq_max_rpow {k : ℝ} (hk : 0 < k) (x : ℝ) :
    posPartRpow k x = (max 0 x) ^ k := by
  by_cases hx : 0 < x
  · rw [posPartRpow_of_pos hx, max_eq_right hx.le]
  · have hx' : x ≤ 0 := not_lt.mp hx
    rw [posPartRpow_of_nonpos hx', max_eq_left hx', Real.zero_rpow hk.ne']

theorem monotone_posPartRpow {k : ℝ} (hk : 0 ≤ k) : Monotone (posPartRpow k) := by
  intro x y hxy
  by_cases hx : 0 < x
  · have hy : 0 < y := hx.trans_le hxy
    rw [posPartRpow_of_pos hx, posPartRpow_of_pos hy]
    exact Real.rpow_le_rpow hx.le hxy hk
  · rw [posPartRpow_of_nonpos (not_lt.mp hx)]
    exact posPartRpow_nonneg k y

theorem continuous_posPartRpow {k : ℝ} (hk : 0 < k) : Continuous (posPartRpow k) := by
  have heq : posPartRpow k = fun x : ℝ ↦ (max 0 x) ^ k := funext (posPartRpow_eq_max_rpow hk)
  rw [heq]
  exact (continuous_const.max continuous_id).rpow_const fun _ ↦ Or.inr hk.le

theorem measurable_posPartRpow (k : ℝ) : Measurable (posPartRpow k) := by
  rw [show posPartRpow k = fun x ↦ if 0 < x then x ^ k else 0 from funext (posPartRpow_def k)]
  exact Measurable.ite measurableSet_Ioi (measurable_id.pow_const k) measurable_const

theorem posPartRpow_mul_rpow_posPartRpow_of_pos {k a x : ℝ} (ha : 0 < a) :
    posPartRpow k (a * x) = a ^ k * posPartRpow k x := by
  by_cases hx : 0 < x
  · have hax : 0 < a * x := mul_pos ha hx
    rw [posPartRpow_of_pos hax, posPartRpow_of_pos hx, Real.mul_rpow ha.le hx.le]
  · have hax : a * x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha.le (not_lt.mp hx)
    rw [posPartRpow_of_nonpos hax, posPartRpow_of_nonpos (not_lt.mp hx), mul_zero]

end PosPartRpow

/-! ### 2. General Setup (Section 2) -/

section GeneralSetup

/-- Particle energy `E(x, v) = (1 / 2) |v|² + U(x)` on `ℝ³ × ℝ³`. -/
def particleEnergy (U : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (1 / 2 : ℝ) * ‖v‖ ^ 2 + U x

theorem particleEnergy_def (U : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x v : EuclideanSpace ℝ (Fin 3)) :
    particleEnergy U x v = (1 / 2 : ℝ) * ‖v‖ ^ 2 + U x := rfl

/-- Squared modulus of angular momentum `|x × v|² = |x|² |v|² - ⟨x, v⟩²` on `ℝ³ × ℝ³`. -/
def sphericalAngMomSq (x v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ‖x‖ ^ 2 * ‖v‖ ^ 2 - (⟪x, v⟫_ℝ) ^ 2

theorem sphericalAngMomSq_def (x v : EuclideanSpace ℝ (Fin 3)) :
    sphericalAngMomSq x v = ‖x‖ ^ 2 * ‖v‖ ^ 2 - (⟪x, v⟫_ℝ) ^ 2 := rfl

theorem sphericalAngMomSq_nonneg (x v : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ sphericalAngMomSq x v := by
  rw [sphericalAngMomSq_def, sub_nonneg, ← mul_pow]
  exact sq_le_sq.mpr (by
    rw [abs_of_nonneg (mul_nonneg (norm_nonneg x) (norm_nonneg v))]
    exact abs_real_inner_le_norm x v)

/-- Third component of angular momentum `x₁ v₂ - x₂ v₁` on `ℝ³ × ℝ³`. -/
def axialAngMomThird (x v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  x 0 * v 1 - x 1 * v 0

theorem axialAngMomThird_def (x v : EuclideanSpace ℝ (Fin 3)) :
    axialAngMomThird x v = x 0 * v 1 - x 1 * v 0 := rfl

/-- Gravitational potential `U_ρ(x) = - ∫_{ℝ³} ρ(y) / |x - y| dy`. -/
def gravPotential (ρ : EuclideanSpace ℝ (Fin 3) → ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  -∫ y : EuclideanSpace ℝ (Fin 3), ρ y / ‖x - y‖

theorem gravPotential_def (ρ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    gravPotential ρ x = -∫ y : EuclideanSpace ℝ (Fin 3), ρ y / ‖x - y‖ := rfl

/-- Equivalence between `gravPotential ρ` and `-(4π) * (G₃ ⋆ ρ)` where `G₃` is
`TauCeti.newtonianKernel 3`. -/
theorem gravPotential_eq_neg_four_pi_mul_newtonianKernel_conv
    (ρ : EuclideanSpace ℝ (Fin 3) → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    gravPotential ρ x = -(4 * Real.pi) * (TauCeti.newtonianKernel 3 ⋆ ρ) x := by
  rw [gravPotential_def, ← MeasureTheory.integral_sub_left_eq_self
    (fun y : E3 ↦ ρ y / ‖x - y‖) volume x]
  dsimp only [MeasureTheory.convolution]
  simp only [sub_sub_cancel, ContinuousLinearMap.lsmul_apply, smul_eq_mul,
    TauCeti.newtonianKernel_three]
  rw [← integral_const_mul (-(4 * Real.pi))
    (fun t : E3 ↦ (4 * Real.pi * ‖t‖)⁻¹ * ρ (x - t))]
  rw [← integral_neg]
  congr 1
  have hpi : (4 : ℝ) * Real.pi ≠ 0 := by positivity
  field_simp [hpi]

/-- Induced spatial density `ρ̃(x) = ∫_{ℝ³} Φ((1/2)|v|² + U(x), L(x, v)) dv`. -/
def inducedDensityGen (Φ : ℝ → ℝ → ℝ)
    (L : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (U : EuclideanSpace ℝ (Fin 3) → ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∫ v : EuclideanSpace ℝ (Fin 3), Φ (particleEnergy U x v) (L x v)

theorem inducedDensityGen_def (Φ : ℝ → ℝ → ℝ)
    (L : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (U : EuclideanSpace ℝ (Fin 3) → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    inducedDensityGen Φ L U x =
      ∫ v : EuclideanSpace ℝ (Fin 3), Φ (particleEnergy U x v) (L x v) := rfl

/-- Mass-normalizing amplitude `A(ρ̃) = M (∫ ρ̃(x) dx)⁻¹`. -/
def amplitudeGen (M : ℝ) (ρtilde : EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ :=
  M * (∫ x : EuclideanSpace ℝ (Fin 3), ρtilde x)⁻¹

theorem amplitudeGen_def (M : ℝ) (ρtilde : EuclideanSpace ℝ (Fin 3) → ℝ) :
    amplitudeGen M ρtilde = M * (∫ x : EuclideanSpace ℝ (Fin 3), ρtilde x)⁻¹ := rfl

theorem integral_amplitudeGen_mul {M : ℝ} {ρtilde : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hint : ∫ x : EuclideanSpace ℝ (Fin 3), ρtilde x ≠ 0) :
    ∫ x : EuclideanSpace ℝ (Fin 3), amplitudeGen M ρtilde * ρtilde x = M := by
  rw [integral_const_mul, amplitudeGen_def, mul_assoc, inv_mul_cancel₀ hint, mul_one]

/-- Mass-preserving fixed-point map `T(ρ) = A(ρ̃) ρ̃` on spatial densities. -/
def massPreservingOpGen (M : ℝ) (Φ : ℝ → ℝ → ℝ)
    (L : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (ρ : EuclideanSpace ℝ (Fin 3) → ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  amplitudeGen M (inducedDensityGen Φ L (gravPotential ρ)) *
    inducedDensityGen Φ L (gravPotential ρ) x

theorem massPreservingOpGen_def (M : ℝ) (Φ : ℝ → ℝ → ℝ)
    (L : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (ρ : EuclideanSpace ℝ (Fin 3) → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    massPreservingOpGen M Φ L ρ x =
      amplitudeGen M (inducedDensityGen Φ L (gravPotential ρ)) *
        inducedDensityGen Φ L (gravPotential ρ) x := rfl

/-- Prefactor counterexample: if `M = 1`, `∫ ρ* = 1`, and `ρ̃* = 2 • ρ*` (so `∫ ρ̃* = 2`),
then `ρ*` is a fixed point of `massPreservingOpGen` (`A(ρ̃*) ρ̃* = ρ*`), whereas neither
`A(ρ*)⁻¹ ρ̃*` nor `A(ρ̃*)⁻¹ ρ̃*` equals `ρ*`. -/
theorem section2_prefactor_counterexample
    {Φ : ℝ → ℝ → ℝ} {L : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ}
    {ρ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hρ_mass : ∫ x, ρ x = 1)
    (hρ_ne : ∃ x, ρ x ≠ 0)
    (hρtilde_eq : ∀ x, inducedDensityGen Φ L (gravPotential ρ) x = 2 * ρ x) :
    (∀ x, massPreservingOpGen 1 Φ L ρ x = ρ x) ∧
    (∃ x, (amplitudeGen 1 ρ)⁻¹ * inducedDensityGen Φ L (gravPotential ρ) x ≠ ρ x) ∧
    (∃ x, (amplitudeGen 1 (inducedDensityGen Φ L (gravPotential ρ)))⁻¹ *
      inducedDensityGen Φ L (gravPotential ρ) x ≠ ρ x) := by
  have hint_tilde : ∫ x, inducedDensityGen Φ L (gravPotential ρ) x = 2 := by
    simp_rw [hρtilde_eq]
    rw [integral_const_mul, hρ_mass, mul_one]
  refine ⟨fun x ↦ ?_, ?_, ?_⟩
  · rw [massPreservingOpGen_def, amplitudeGen_def, hint_tilde, hρtilde_eq x]
    ring
  · obtain ⟨x, hx⟩ := hρ_ne
    refine ⟨x, ?_⟩
    rw [amplitudeGen_def, hρ_mass, hρtilde_eq x]
    intro heq
    apply hx
    linarith
  · obtain ⟨x, hx⟩ := hρ_ne
    refine ⟨x, ?_⟩
    rw [amplitudeGen_def, hint_tilde, hρtilde_eq x]
    intro heq
    apply hx
    linarith

/-- Weak/distributional stationary Vlasov equation on `ℝ³ × ℝ³`:
`∫∫ f(x, v) (v · ∇_x ψ(x, v) - ∇_x U(x) · ∇_v ψ(x, v)) dv dx = 0` for every `ψ ∈ C_c¹(ℝ³ × ℝ³)`,
together with local integrability of `f` and `|v| |f|`. -/
def IsDistributionalVlasovSol
    (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (U : EuclideanSpace ℝ (Fin 3) → ℝ) : Prop :=
  LocallyIntegrable (Function.uncurry f) (volume.prod volume) ∧
  LocallyIntegrable (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
    ‖p.2‖ * |f p.1 p.2|) (volume.prod volume) ∧
  ∀ ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ,
    ContDiff ℝ 1 (Function.uncurry ψ) →
    HasCompactSupport (Function.uncurry ψ) →
    ∫ p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3),
      f p.1 p.2 * (fderiv ℝ (fun y ↦ ψ y p.2) p.1 p.2 -
        fderiv ℝ (fun w ↦ ψ p.1 w) p.2 (gradient U p.1)) ∂(volume.prod volume) = 0

theorem isDistributionalVlasovSol_def
    (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (U : EuclideanSpace ℝ (Fin 3) → ℝ) :
    IsDistributionalVlasovSol f U ↔
      LocallyIntegrable (Function.uncurry f) (volume.prod volume) ∧
      LocallyIntegrable (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
        ‖p.2‖ * |f p.1 p.2|) (volume.prod volume) ∧
      ∀ ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ,
        ContDiff ℝ 1 (Function.uncurry ψ) →
        HasCompactSupport (Function.uncurry ψ) →
        ∫ p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3),
          f p.1 p.2 * (fderiv ℝ (fun y ↦ ψ y p.2) p.1 p.2 -
            fderiv ℝ (fun w ↦ ψ p.1 w) p.2 (gradient U p.1)) ∂(volume.prod volume) = 0 := Iff.rfl

/-- Stationary Vlasov-Poisson steady state `(f, ρ, U)` of mass `M` on `ℝ³ × ℝ³`:
`f ≥ 0` integrable on `ℝ³ × ℝ³`, `ρ(x) = ∫ f(x, v) dv`, `∫ ρ(x) dx = M`, `U ∈ C²(ℝ³)` solves
`Δ U = 4π ρ` on `ℝ³` with `U(x) → 0` as `|x| → ∞`, and `f` satisfies the stationary Vlasov
equation weakly. -/
def IsVlasovPoissonSteadyState (M : ℝ)
    (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (ρ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (U : EuclideanSpace ℝ (Fin 3) → ℝ) : Prop :=
  (∀ x v, 0 ≤ f x v) ∧
  Integrable (Function.uncurry f) (volume.prod volume) ∧
  (∀ x, ρ x = ∫ v : EuclideanSpace ℝ (Fin 3), f x v) ∧
  ∫ x : EuclideanSpace ℝ (Fin 3), ρ x = M ∧
  ContDiff ℝ 2 U ∧
  (∀ x, Δ U x = 4 * Real.pi * ρ x) ∧
  Tendsto U (cocompact (EuclideanSpace ℝ (Fin 3))) (𝓝 0) ∧
  IsDistributionalVlasovSol f U

theorem isVlasovPoissonSteadyState_def (M : ℝ)
    (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (ρ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (U : EuclideanSpace ℝ (Fin 3) → ℝ) :
    IsVlasovPoissonSteadyState M f ρ U ↔
      (∀ x v, 0 ≤ f x v) ∧
      Integrable (Function.uncurry f) (volume.prod volume) ∧
      (∀ x, ρ x = ∫ v : EuclideanSpace ℝ (Fin 3), f x v) ∧
      ∫ x : EuclideanSpace ℝ (Fin 3), ρ x = M ∧
      ContDiff ℝ 2 U ∧
      (∀ x, Δ U x = 4 * Real.pi * ρ x) ∧
      Tendsto U (cocompact (EuclideanSpace ℝ (Fin 3))) (𝓝 0) ∧
      IsDistributionalVlasovSol f U := Iff.rfl

/-- Classical `C¹` stationary Vlasov-Poisson steady state `(f, ρ, U)` of mass `M` on `ℝ³ × ℝ³`. -/
def IsClassicalVlasovPoissonSteadyState (M : ℝ)
    (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (ρ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (U : EuclideanSpace ℝ (Fin 3) → ℝ) : Prop :=
  (∀ x v, 0 ≤ f x v) ∧
  Integrable (Function.uncurry f) (volume.prod volume) ∧
  LocallyIntegrable (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
    ‖p.2‖ * |f p.1 p.2|) (volume.prod volume) ∧
  ContDiff ℝ 1 (Function.uncurry f) ∧
  (∀ x, ρ x = ∫ v : EuclideanSpace ℝ (Fin 3), f x v) ∧
  ∫ x : EuclideanSpace ℝ (Fin 3), ρ x = M ∧
  ContDiff ℝ 2 U ∧
  (∀ x, Δ U x = 4 * Real.pi * ρ x) ∧
  Tendsto U (cocompact (EuclideanSpace ℝ (Fin 3))) (𝓝 0) ∧
  ∀ x v, fderiv ℝ (fun y ↦ f y v) x v -
    fderiv ℝ (fun w ↦ f x w) v (gradient U x) = 0

private lemma contDiff_slice_fst {h : E3 → E3 → ℝ} (hh : ContDiff ℝ 1 (Function.uncurry h))
    (v : E3) : ContDiff ℝ 1 (fun x ↦ h x v) :=
  hh.comp (contDiff_id.prodMk contDiff_const)

private lemma contDiff_slice_snd {h : E3 → E3 → ℝ} (hh : ContDiff ℝ 1 (Function.uncurry h))
    (x : E3) : ContDiff ℝ 1 (fun v ↦ h x v) :=
  hh.comp (contDiff_const.prodMk contDiff_id)

private lemma hasCompactSupport_slice_fst {h : E3 → E3 → ℝ}
    (hc : HasCompactSupport (Function.uncurry h)) (v : E3) :
    HasCompactSupport (fun x ↦ h x v) := by
  have hiso : Isometry (fun y : E3 ↦ (y, v)) := fun y₁ y₂ ↦ by simp [Prod.edist_eq]
  exact hc.comp_isClosedEmbedding hiso.isClosedEmbedding

private lemma hasCompactSupport_slice_snd {h : E3 → E3 → ℝ}
    (hc : HasCompactSupport (Function.uncurry h)) (x : E3) :
    HasCompactSupport (fun v ↦ h x v) := by
  have hiso : Isometry (fun w : E3 ↦ (x, w)) := fun w₁ w₂ ↦ by simp [Prod.edist_eq]
  exact hc.comp_isClosedEmbedding hiso.isClosedEmbedding

private lemma continuous_fderiv_slice_fst {h : E3 → E3 → ℝ}
    (hh : ContDiff ℝ 1 (Function.uncurry h)) :
    Continuous (fun p : E3 × E3 ↦ fderiv ℝ (fun y ↦ h y p.2) p.1 p.2) := by
  have hfd : ∀ p : E3 × E3,
      fderiv ℝ (fun y ↦ h y p.2) p.1 =
        (fderiv ℝ (Function.uncurry h) p).comp (ContinuousLinearMap.inl ℝ E3 E3) := fun p ↦ by
    have hcomp := ((hh.differentiable one_ne_zero (p.1, p.2)).hasFDerivAt).comp p.1
      ((hasFDerivAt_id (𝕜 := ℝ) p.1).prodMk (hasFDerivAt_const p.2 p.1))
    simpa only [Function.comp_def, id_eq, Function.uncurry_apply_pair,
      ContinuousLinearMap.inl] using hcomp.fderiv
  simp_rw [hfd]
  have hclm : Continuous fun p : E3 × E3 ↦
      (fderiv ℝ (Function.uncurry h) p).comp (ContinuousLinearMap.inl ℝ E3 E3) :=
    (hh.continuous_fderiv one_ne_zero).clm_comp continuous_const
  exact hclm.clm_apply continuous_snd

private lemma continuous_fderiv_slice_snd {h : E3 → E3 → ℝ}
    (hh : ContDiff ℝ 1 (Function.uncurry h)) (U : E3 → ℝ) (hU : ContDiff ℝ 2 U) :
    Continuous (fun p : E3 × E3 ↦ fderiv ℝ (fun w ↦ h p.1 w) p.2 (gradient U p.1)) := by
  have hfd : ∀ p : E3 × E3,
      fderiv ℝ (fun w ↦ h p.1 w) p.2 =
        (fderiv ℝ (Function.uncurry h) p).comp (ContinuousLinearMap.inr ℝ E3 E3) := fun p ↦ by
    have hcomp := ((hh.differentiable one_ne_zero (p.1, p.2)).hasFDerivAt).comp p.2
      ((hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id (𝕜 := ℝ) p.2))
    simpa only [Function.comp_def, id_eq, Function.uncurry_apply_pair,
      ContinuousLinearMap.inr] using hcomp.fderiv
  simp_rw [hfd]
  have hgrad : Continuous (gradient U) :=
    (InnerProductSpace.toDual ℝ E3).symm.continuous.comp
      ((hU.of_le (by norm_num)).continuous_fderiv one_ne_zero)
  have hclm : Continuous fun p : E3 × E3 ↦
      (fderiv ℝ (Function.uncurry h) p).comp (ContinuousLinearMap.inr ℝ E3 E3) :=
    (hh.continuous_fderiv one_ne_zero).clm_comp continuous_const
  exact hclm.clm_apply (hgrad.comp continuous_fst)

private lemma hasCompactSupport_fderiv_slice_fst {h : E3 → E3 → ℝ}
    (hc : HasCompactSupport (Function.uncurry h)) :
    HasCompactSupport (fun p : E3 × E3 ↦ fderiv ℝ (fun y ↦ h y p.2) p.1 p.2) := by
  refine HasCompactSupport.of_support_subset_isCompact hc.isCompact ?_
  intro ⟨x, v⟩ hne
  rw [Function.mem_support] at hne
  by_contra hx
  apply hne
  have hnbhd : (tsupport (Function.uncurry h))ᶜ ∈ nhds (x, v) :=
    (isClosed_tsupport _).isOpen_compl.mem_nhds hx
  have hslice : (fun y ↦ h y v) =ᶠ[nhds x] 0 := by
    have hp : ContinuousAt (fun y : E3 ↦ (y, v)) x := continuousAt_id.prodMk continuousAt_const
    filter_upwards [hp.preimage_mem_nhds hnbhd] with y hy
    exact image_eq_zero_of_notMem_tsupport (f := Function.uncurry h) hy
  simp [hslice.fderiv_eq]

private lemma hasCompactSupport_fderiv_slice_snd {h : E3 → E3 → ℝ}
    (hc : HasCompactSupport (Function.uncurry h)) (U : E3 → ℝ) :
    HasCompactSupport (fun p : E3 × E3 ↦ fderiv ℝ (fun w ↦ h p.1 w) p.2 (gradient U p.1)) := by
  refine HasCompactSupport.of_support_subset_isCompact hc.isCompact ?_
  intro ⟨x, v⟩ hne
  rw [Function.mem_support] at hne
  by_contra hx
  apply hne
  have hnbhd : (tsupport (Function.uncurry h))ᶜ ∈ nhds (x, v) :=
    (isClosed_tsupport _).isOpen_compl.mem_nhds hx
  have hslice : (fun w ↦ h x w) =ᶠ[nhds v] 0 := by
    have hp : ContinuousAt (fun w : E3 ↦ (x, w)) v := continuousAt_const.prodMk continuousAt_id
    filter_upwards [hp.preimage_mem_nhds hnbhd] with w hw
    exact image_eq_zero_of_notMem_tsupport (f := Function.uncurry h) hw
  simp [hslice.fderiv_eq]

/-- A classical `C¹` Vlasov-Poisson steady state is in particular a distributional steady state. -/
theorem IsClassicalVlasovPoissonSteadyState.toIsVlasovPoissonSteadyState {M : ℝ}
    {f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ}
    {ρ U : EuclideanSpace ℝ (Fin 3) → ℝ}
    (h : IsClassicalVlasovPoissonSteadyState M f ρ U) :
    IsVlasovPoissonSteadyState M f ρ U := by
  rcases h with ⟨hf_nn, hf_int, hf_loc_v, hf_cd, hρ, hmass, hU_cd, hΔ, hU_lim, hvp⟩
  refine ⟨hf_nn, hf_int, hρ, hmass, hU_cd, hΔ, hU_lim,
    hf_int.locallyIntegrable, hf_loc_v, fun ψ hψ_cd hψ_supp ↦ ?_⟩
  let hfun : E3 → E3 → ℝ := fun x v ↦ f x v * ψ x v
  have hh_cd : ContDiff ℝ 1 (Function.uncurry hfun) := hf_cd.mul hψ_cd
  have hh_supp : HasCompactSupport (Function.uncurry hfun) := hψ_supp.mul_left
  have h_eq : ∀ p : E3 × E3,
      f p.1 p.2 * (fderiv ℝ (fun y ↦ ψ y p.2) p.1 p.2 -
        fderiv ℝ (fun w ↦ ψ p.1 w) p.2 (gradient U p.1)) =
      fderiv ℝ (fun y ↦ hfun y p.2) p.1 p.2 -
        fderiv ℝ (fun w ↦ hfun p.1 w) p.2 (gradient U p.1) := fun p ↦ by
    have hfx : DifferentiableAt ℝ (fun y ↦ f y p.2) p.1 :=
      (contDiff_slice_fst hf_cd p.2).differentiable one_ne_zero p.1
    have hψx : DifferentiableAt ℝ (fun y ↦ ψ y p.2) p.1 :=
      (contDiff_slice_fst hψ_cd p.2).differentiable one_ne_zero p.1
    have hfv : DifferentiableAt ℝ (fun w ↦ f p.1 w) p.2 :=
      (contDiff_slice_snd hf_cd p.1).differentiable one_ne_zero p.2
    have hψv : DifferentiableAt ℝ (fun w ↦ ψ p.1 w) p.2 :=
      (contDiff_slice_snd hψ_cd p.1).differentiable one_ne_zero p.2
    have h1 : fderiv ℝ (fun y ↦ hfun y p.2) p.1 p.2 =
        f p.1 p.2 * fderiv ℝ (fun y ↦ ψ y p.2) p.1 p.2 +
          ψ p.1 p.2 * fderiv ℝ (fun y ↦ f y p.2) p.1 p.2 := by
      have hm := (hfx.hasFDerivAt.mul hψx.hasFDerivAt).fderiv
      change fderiv ℝ (fun y ↦ hfun y p.2) p.1 = _ at hm
      rw [hm]; simp only [add_apply, smul_apply, smul_eq_mul]
    have h2 : fderiv ℝ (fun w ↦ hfun p.1 w) p.2 (gradient U p.1) =
        f p.1 p.2 * fderiv ℝ (fun w ↦ ψ p.1 w) p.2 (gradient U p.1) +
          ψ p.1 p.2 * fderiv ℝ (fun w ↦ f p.1 w) p.2 (gradient U p.1) := by
      have hm := (hfv.hasFDerivAt.mul hψv.hasFDerivAt).fderiv
      change fderiv ℝ (fun w ↦ hfun p.1 w) p.2 = _ at hm
      rw [hm]; simp only [add_apply, smul_apply, smul_eq_mul]
    calc f p.1 p.2 * (fderiv ℝ (fun y ↦ ψ y p.2) p.1 p.2 -
            fderiv ℝ (fun w ↦ ψ p.1 w) p.2 (gradient U p.1))
        = (f p.1 p.2 * fderiv ℝ (fun y ↦ ψ y p.2) p.1 p.2 +
            ψ p.1 p.2 * fderiv ℝ (fun y ↦ f y p.2) p.1 p.2) -
          (f p.1 p.2 * fderiv ℝ (fun w ↦ ψ p.1 w) p.2 (gradient U p.1) +
            ψ p.1 p.2 * fderiv ℝ (fun w ↦ f p.1 w) p.2 (gradient U p.1)) -
          ψ p.1 p.2 * (fderiv ℝ (fun y ↦ f y p.2) p.1 p.2 -
            fderiv ℝ (fun w ↦ f p.1 w) p.2 (gradient U p.1)) := by ring
      _ = fderiv ℝ (fun y ↦ hfun y p.2) p.1 p.2 -
            fderiv ℝ (fun w ↦ hfun p.1 w) p.2 (gradient U p.1) := by
          rw [← h1, ← h2, hvp p.1 p.2]; ring
  simp_rw [h_eq]
  have hint1 : Integrable (fun p : E3 × E3 ↦ fderiv ℝ (fun y ↦ hfun y p.2) p.1 p.2)
      (volume.prod volume) :=
    (continuous_fderiv_slice_fst hh_cd).integrable_of_hasCompactSupport
      (hasCompactSupport_fderiv_slice_fst hh_supp)
  have hint2 : Integrable
      (fun p : E3 × E3 ↦ fderiv ℝ (fun w ↦ hfun p.1 w) p.2 (gradient U p.1))
      (volume.prod volume) :=
    (continuous_fderiv_slice_snd hh_cd U hU_cd).integrable_of_hasCompactSupport
      (hasCompactSupport_fderiv_slice_snd hh_supp U)
  have hz1 : ∫ p : E3 × E3, fderiv ℝ (fun y ↦ hfun y p.2) p.1 p.2 ∂(volume.prod volume) = 0 := by
    rw [integral_prod_symm _ hint1]
    simp_rw [fun v : E3 ↦ TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport
      (μ := volume) (contDiff_slice_fst hh_cd v) (hasCompactSupport_slice_fst hh_supp v) v]
    simp
  have hz2 : ∫ p : E3 × E3, fderiv ℝ (fun w ↦ hfun p.1 w) p.2 (gradient U p.1)
      ∂(volume.prod volume) = 0 := by
    rw [integral_prod _ hint2]
    simp_rw [fun x : E3 ↦ TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport
      (μ := volume) (contDiff_slice_snd hh_cd x) (hasCompactSupport_slice_snd hh_supp x)
      (gradient U x)]
    simp
  rw [integral_sub hint1 hint2, hz1, hz2, sub_zero]

/-- **Fixed-point-to-steady-state implication**:
if `ρ*` is a fixed point of `massPreservingOpGen M Φ L` (`ρ* = A(ρ̃*) ρ̃*`, where
`ρ̃* = inducedDensityGen Φ L (gravPotential ρ*)`) with `0 < ∫ ρ̃*`, `0 ≤ Φ`, and the
induced potential `U* = gravPotential ρ*` satisfies the Poisson equation and transport
compatibilities, then `(f*, ρ*, U*)` with `f* = A(ρ̃*) Φ(E, L)` is a steady state of the
Vlasov-Poisson system of mass `M`. -/
theorem isVlasovPoissonSteadyState_of_fixedPt {M : ℝ} {Φ : ℝ → ℝ → ℝ}
    {L : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ}
    {ρ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hfix : ∀ x, massPreservingOpGen M Φ L ρ x = ρ x)
    (hΦ_nn : ∀ e l, 0 ≤ Φ e l)
    (hM_pos : 0 < M)
    (hρtilde_pos : 0 < ∫ x : EuclideanSpace ℝ (Fin 3),
      inducedDensityGen Φ L (gravPotential ρ) x)
    (hf_int : Integrable (Function.uncurry fun x v ↦
      amplitudeGen M (inducedDensityGen Φ L (gravPotential ρ)) *
        Φ (particleEnergy (gravPotential ρ) x v) (L x v)))
    (hU_cd : ContDiff ℝ 2 (gravPotential ρ))
    (hΔ : ∀ x, Δ (gravPotential ρ) x = 4 * Real.pi * ρ x)
    (hU_lim : Tendsto (gravPotential ρ) (cocompact (EuclideanSpace ℝ (Fin 3))) (𝓝 0))
    (hvlasov : IsDistributionalVlasovSol (fun x v ↦
      Φ (particleEnergy (gravPotential ρ) x v) (L x v)) (gravPotential ρ)) :
    IsVlasovPoissonSteadyState M
      (fun x v ↦ amplitudeGen M (inducedDensityGen Φ L (gravPotential ρ)) *
        Φ (particleEnergy (gravPotential ρ) x v) (L x v))
      ρ (gravPotential ρ) := by
  set U := gravPotential ρ
  set ρtilde := inducedDensityGen Φ L U
  set A := amplitudeGen M ρtilde
  have hA_nn : 0 ≤ A := mul_nonneg hM_pos.le (inv_nonneg.mpr hρtilde_pos.le)
  refine ⟨fun x v ↦ mul_nonneg hA_nn (hΦ_nn _ _), hf_int, fun x ↦ ?_, ?_, hU_cd, hΔ, hU_lim, ?_⟩
  · rw [← hfix x, massPreservingOpGen_def, inducedDensityGen_def, integral_const_mul]
  · calc ∫ x : E3, ρ x
        = ∫ x : E3, A * ρtilde x := integral_congr_ae (ae_of_all _ fun x ↦ (hfix x).symm)
      _ = M := integral_amplitudeGen_mul hρtilde_pos.ne'
  · rcases hvlasov with ⟨hloc1, hloc2, hpair⟩
    refine ⟨hloc1.smul A, ?_, fun ψ hψ_cd hψ_supp ↦ ?_⟩
    · have hmul : (fun p : E3 × E3 ↦ ‖p.2‖ * |A * Φ (particleEnergy U p.1 p.2) (L p.1 p.2)|) =
          fun p ↦ A * (‖p.2‖ * |Φ (particleEnergy U p.1 p.2) (L p.1 p.2)|) :=
        funext fun p ↦ by rw [abs_mul, abs_of_nonneg hA_nn]; ring
      rw [hmul]
      exact hloc2.smul A
    · have hcongr : (fun p : E3 × E3 ↦
          (A * Φ (particleEnergy U p.1 p.2) (L p.1 p.2)) *
            (fderiv ℝ (fun y ↦ ψ y p.2) p.1 p.2 -
              fderiv ℝ (fun w ↦ ψ p.1 w) p.2 (gradient U p.1))) =
          fun p ↦ A * (Φ (particleEnergy U p.1 p.2) (L p.1 p.2) *
            (fderiv ℝ (fun y ↦ ψ y p.2) p.1 p.2 -
              fderiv ℝ (fun w ↦ ψ p.1 w) p.2 (gradient U p.1))) :=
        funext fun p ↦ by ring
      rw [hcongr, integral_const_mul, hpair ψ hψ_cd hψ_supp, mul_zero]

end GeneralSetup

/-! ### 3. Polytropic Ansatz and Constant `c_k` (Section 3) -/

section PolytropicAnsatz

/-- Polytropic distribution ansatz `f(x, v) = (E₀ - (1/2)|v|² - U(x))_+^k`. -/
def polytropicAnsatz (E₀ k : ℝ) (U : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  posPartRpow k (E₀ - particleEnergy U x v)

theorem polytropicAnsatz_def (E₀ k : ℝ) (U : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x v : EuclideanSpace ℝ (Fin 3)) :
    polytropicAnsatz E₀ k U x v = posPartRpow k (E₀ - particleEnergy U x v) := rfl

/-- Polytropic velocity integration constant
`c_k = 4π √2 ∫_0^1 η^k √(1 - η) dη`. -/
def polytropicConst (k : ℝ) : ℝ :=
  4 * Real.pi * Real.sqrt 2 * ∫ η in (0 : ℝ)..1, η ^ k * Real.sqrt (1 - η)

theorem polytropicConst_def (k : ℝ) :
    polytropicConst k =
      4 * Real.pi * Real.sqrt 2 * ∫ η in (0 : ℝ)..1, η ^ k * Real.sqrt (1 - η) := rfl

/-- The polytropic constant integrand `η ↦ η ^ k * √(1 - η)` is interval integrable on `[0, 1]`
for every `k > -1`. -/
theorem intervalIntegrable_polytropicIntegrand {k : ℝ} (hk : -1 < k) :
    IntervalIntegrable (fun η : ℝ ↦ η ^ k * Real.sqrt (1 - η)) volume 0 1 := by
  have hdom : IntervalIntegrable (fun η : ℝ ↦ η ^ k) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' hk
  refine hdom.mono_fun ?_ ?_
  · exact ((measurable_id.pow_const k).mul
      (measurable_const.sub measurable_id).sqrt).aestronglyMeasurable
  · refine ae_restrict_of_forall_mem measurableSet_uIoc fun η hη ↦ ?_
    rw [Set.uIoc_of_le zero_le_one] at hη
    have h0 : 0 ≤ η ^ k := Real.rpow_nonneg hη.1.le k
    have hsq : Real.sqrt (1 - η) ≤ 1 :=
      Real.sqrt_le_iff.mpr ⟨by positivity, by linarith [hη.1, hη.2]⟩
    dsimp only
    rw [Real.norm_of_nonneg (mul_nonneg h0 (Real.sqrt_nonneg _)), Real.norm_of_nonneg h0]
    exact mul_le_of_le_one_right h0 hsq

/-- For `k > -1`, `polytropicConst k > 0`. -/
theorem polytropicConst_pos {k : ℝ} (hk : -1 < k) : 0 < polytropicConst k := by
  rw [polytropicConst_def]
  have hc_pos : 0 < 4 * Real.pi * Real.sqrt 2 := by positivity
  refine mul_pos hc_pos ?_
  have hint := intervalIntegrable_polytropicIntegrand hk
  have hnonneg : ∀ η ∈ Set.Icc (0 : ℝ) 1, 0 ≤ η ^ k * Real.sqrt (1 - η) := fun η hη ↦
    mul_nonneg (Real.rpow_nonneg hη.1 k) (Real.sqrt_nonneg _)
  have h12 : IntervalIntegrable (fun η : ℝ ↦ η ^ k * Real.sqrt (1 - η)) volume (1 / 4) (3 / 4) :=
    hint.mono_set (Set.uIcc_subset_uIcc (by norm_num) (by norm_num))
  have h014 : IntervalIntegrable (fun η : ℝ ↦ η ^ k * Real.sqrt (1 - η)) volume 0 (1 / 4) :=
    hint.mono_set (Set.uIcc_subset_uIcc (by norm_num) (by norm_num))
  have h341 : IntervalIntegrable (fun η : ℝ ↦ η ^ k * Real.sqrt (1 - η)) volume (3 / 4) 1 :=
    hint.mono_set (Set.uIcc_subset_uIcc (by norm_num) (by norm_num))
  have hsub_pos : 0 < ∫ η in (1 / 4 : ℝ)..(3 / 4), η ^ k * Real.sqrt (1 - η) := by
    have hcont : ContinuousOn (fun η : ℝ ↦ η ^ k * Real.sqrt (1 - η))
        (Set.Icc (1 / 4) (3 / 4)) := by
      intro η hη
      have hη0 : η ≠ 0 := by linarith [hη.1]
      exact ((Real.continuousAt_rpow_const η k (Or.inl hη0)).mul
        ((continuousAt_const.sub continuousAt_id).sqrt)).continuousWithinAt
    refine intervalIntegral.integral_pos (by norm_num) hcont
      (fun η hη ↦ hnonneg η ⟨by linarith [hη.1], by linarith [hη.2]⟩)
      ⟨1 / 2, ⟨by norm_num, by norm_num⟩, mul_pos (Real.rpow_pos_of_pos (by norm_num) k)
        (Real.sqrt_pos.mpr (by norm_num))⟩
  have h014_nn : 0 ≤ ∫ η in (0 : ℝ)..(1 / 4), η ^ k * Real.sqrt (1 - η) :=
    intervalIntegral.integral_nonneg (by norm_num) fun η hη ↦
      hnonneg η ⟨hη.1, by linarith [hη.2]⟩
  have h341_nn : 0 ≤ ∫ η in (3 / 4 : ℝ)..1, η ^ k * Real.sqrt (1 - η) :=
    intervalIntegral.integral_nonneg (by norm_num) fun η hη ↦
      hnonneg η ⟨by linarith [hη.1], hη.2⟩
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals h014 h12
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals (h014.trans h12) h341
  linarith

/-- Exact value `polytropicConst 0 = 8 * √2 * π / 3`. -/
theorem polytropicConst_zero : polytropicConst 0 = 8 * Real.sqrt 2 * Real.pi / 3 := by
  rw [polytropicConst_def]
  have h1 : ∀ η ∈ Set.uIcc (0 : ℝ) 1,
      η ^ (0 : ℝ) * Real.sqrt (1 - η) = (1 - η) ^ (1 / 2 : ℝ) := fun η _ ↦ by
    simp [Real.sqrt_eq_rpow]
  rw [intervalIntegral.integral_congr h1]
  have h2 := intervalIntegral.integral_comp_sub_left (fun t : ℝ ↦ t ^ (1 / 2 : ℝ)) (1 : ℝ)
    (a := 0) (b := 1)
  simp only [sub_zero, sub_self] at h2
  rw [h2, integral_rpow (Or.inl (by norm_num))]
  norm_num
  ring

/-- Exact value `polytropicConst (-1 / 2) = 2 * √2 * π ^ 2`. -/
theorem polytropicConst_neg_half :
    polytropicConst (-1 / 2) = 2 * Real.sqrt 2 * Real.pi ^ 2 := by
  rw [polytropicConst_def]
  have h_even : ∫ t in (-1 : ℝ)..1, Real.sqrt (1 - t ^ 2) =
      2 * ∫ t in (0 : ℝ)..1, Real.sqrt (1 - t ^ 2) := by
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (μ := volume) (f := fun t : ℝ ↦ Real.sqrt (1 - t ^ 2)) (a := -1) (b := 0) (c := 1)
      ((by fun_prop : Continuous fun t : ℝ ↦ Real.sqrt (1 - t ^ 2)).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun t : ℝ ↦ Real.sqrt (1 - t ^ 2)).intervalIntegrable _ _)
    have hneg : ∫ t in (-1 : ℝ)..0, Real.sqrt (1 - t ^ 2) =
        ∫ t in (0 : ℝ)..1, Real.sqrt (1 - t ^ 2) := by
      have := intervalIntegral.integral_comp_neg
        (fun t : ℝ ↦ Real.sqrt (1 - t ^ 2)) (a := 0) (b := 1)
      simpa [neg_sq] using this.symm
    linarith [hsplit, hneg]
  have h01 : ∫ t in (0 : ℝ)..1, Real.sqrt (1 - t ^ 2) = Real.pi / 4 := by
    linarith [integral_sqrt_one_sub_sq, h_even]
  have hint_pos := intervalIntegrable_polytropicIntegrand (k := -1 / 2) (by norm_num)
  have h_sub : ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      ∫ η in (ε ^ 2)..1, η ^ (-1 / 2 : ℝ) * Real.sqrt (1 - η) =
        2 * ∫ t in ε..1, Real.sqrt (1 - t ^ 2) := by
    intro ε hε
    have himg : (fun x : ℝ ↦ x ^ 2) '' Set.uIcc ε 1 ⊆ Set.Icc (ε ^ 2) 1 := by
      rintro _ ⟨t, ht, rfl⟩
      rw [Set.uIcc_of_le hε.2.le] at ht
      exact ⟨by nlinarith [ht.1, hε.1], by nlinarith [ht.1, ht.2, hε.1]⟩
    have hderiv : ∀ t ∈ Set.uIcc ε 1, HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * t) t := fun t _ ↦ by
      simpa using (hasDerivAt_pow 2 t)
    have hcont : ContinuousOn (fun η : ℝ ↦ η ^ (-1 / 2 : ℝ) * Real.sqrt (1 - η))
        (Set.Icc (ε ^ 2) 1) := by
      intro η hη
      have hη0 : η ≠ 0 := (lt_of_lt_of_le (pow_pos hε.1 2) hη.1).ne'
      exact ((Real.continuousAt_rpow_const η (-1 / 2 : ℝ) (Or.inl hη0)).mul
        ((continuousAt_const.sub continuousAt_id).sqrt)).continuousWithinAt
    have hc := (intervalIntegral.integral_comp_mul_deriv' (f := fun x : ℝ ↦ x ^ 2)
      (f' := fun x : ℝ ↦ 2 * x) (g := fun η : ℝ ↦ η ^ (-1 / 2 : ℝ) * Real.sqrt (1 - η))
      hderiv (continuousOn_const.mul continuousOn_id) (hcont.mono himg))
    simp only [one_pow] at hc
    rw [← hc, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hε.2.le] at ht
    have ht0 : 0 < t := lt_of_lt_of_le hε.1 ht.1
    dsimp only [Function.comp_def]
    rw [show (t ^ 2) ^ (-1 / 2 : ℝ) = t⁻¹ by
      rw [← Real.rpow_natCast t 2, ← Real.rpow_mul ht0.le]
      norm_num [Real.rpow_neg_one]]
    field_simp [ht0.ne']
  have hIntOn : IntegrableOn (fun η : ℝ ↦ η ^ (-1 / 2 : ℝ) * Real.sqrt (1 - η)) (Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp hint_pos
  have hlimL : Tendsto (fun ε : ℝ ↦ ∫ η in (ε ^ 2)..1, η ^ (-1 / 2 : ℝ) * Real.sqrt (1 - η))
      (𝓝[>] 0) (𝓝 (∫ η in (0 : ℝ)..1, η ^ (-1 / 2 : ℝ) * Real.sqrt (1 - η))) := by
    have hcont_prim : ContinuousOn
        (fun a : ℝ ↦ ∫ η in a..1, η ^ (-1 / 2 : ℝ) * Real.sqrt (1 - η)) (Set.Icc 0 1) := by
      rw [← Set.uIcc_of_le zero_le_one]
      exact intervalIntegral.continuousOn_primitive_interval_left hIntOn
    have hsq_tend : Tendsto (fun ε : ℝ ↦ ε ^ 2) (𝓝[>] 0) (𝓝[Set.Icc 0 1] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hc : Continuous (fun ε : ℝ ↦ ε ^ 2) := continuous_pow 2
        simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
        exact ⟨sq_nonneg _, by nlinarith [hε.1, hε.2]⟩
    exact (hcont_prim 0 (Set.left_mem_Icc.mpr zero_le_one)).tendsto.comp hsq_tend
  have hlimR : Tendsto (fun ε : ℝ ↦ 2 * ∫ t in ε..1, Real.sqrt (1 - t ^ 2))
      (𝓝[>] 0) (𝓝 (2 * ∫ t in (0 : ℝ)..1, Real.sqrt (1 - t ^ 2))) := by
    have hcont_prim : Continuous (fun a : ℝ ↦ 2 * ∫ t in a..1, Real.sqrt (1 - t ^ 2)) := by
      have h1 : Continuous fun a : ℝ ↦ ∫ t in (1 : ℝ)..a, Real.sqrt (1 - t ^ 2) :=
        intervalIntegral.continuous_primitive (fun a b ↦
          (by fun_prop : Continuous fun t : ℝ ↦ Real.sqrt (1 - t ^ 2)).intervalIntegrable a b) 1
      have h2 : (fun a : ℝ ↦ 2 * ∫ t in a..1, Real.sqrt (1 - t ^ 2)) =
          fun a ↦ -(2 * ∫ t in (1 : ℝ)..a, Real.sqrt (1 - t ^ 2)) := funext fun a ↦ by
        rw [intervalIntegral.integral_symm 1 a]; ring
      rw [h2]; exact (continuous_const.mul h1).neg
    exact (hcont_prim.tendsto 0).mono_left nhdsWithin_le_nhds
  have heq : (fun ε : ℝ ↦ ∫ η in (ε ^ 2)..1, η ^ (-1 / 2 : ℝ) * Real.sqrt (1 - η)) =ᶠ[𝓝[>] 0]
      fun ε : ℝ ↦ 2 * ∫ t in ε..1, Real.sqrt (1 - t ^ 2) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
    exact h_sub ε hε
  have hval := tendsto_nhds_unique (hlimL.congr' heq) hlimR
  have hint_eq : ∫ η in (0 : ℝ)..1, η ^ (-1 / 2 : ℝ) * Real.sqrt (1 - η) = Real.pi / 2 := by
    linarith [hval, h01]
  rw [hint_eq]
  ring

end PolytropicAnsatz

end Papers.arxiv_2412_01544
