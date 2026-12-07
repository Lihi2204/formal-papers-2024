module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kolade Adjibi, Allan Martinez, Miguel
   Mascorro, Carlos Montes, Tamer Oraby, Rita Sandoval, Erwin Suazo, "Exact Solutions of
   Stochastic Burgers-KdV Equation with variable coefficients", arXiv:2403.19959 (v1),
   https://arxiv.org/abs/2403.19959. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.BrownianMotion.HermiteMartingale
public import PaperLib.Probability.FunctionalLimit.BrownianGluing
public import PaperLib.Probability.FunctionalLimit.Donsker
public import Papers.arxiv_2403_19959.Defs
public import Papers.arxiv_2403_19959.DeterministicIto
public import Papers.arxiv_2403_19959.GaussianSDE
public import Papers.arxiv_2403_19959.TravelingWaves

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2403_19959.AdditiveNoise
import Papers.arxiv_2403_19959.AdvectionNoise
import Papers.arxiv_2403_19959.ItoChainRule
import Papers.arxiv_2403_19959.ItoUniqueness
import Papers.arxiv_2403_19959.SpaceTimeIto
import TauCeti.MeasureTheory.Measure.NNReal

/-!
# Section 3 Examples 1 and 3: Advection-Noise KdV–Burgers and Variable-Coefficient Burgers

Formalization of Section 3 Example 1 (`main.tex` lines 550–601) and Example 3 (`main.tex` lines
744–797) of Adjibi et al., *Exact Solutions of Stochastic Burgers-KdV Equation with Variable
Coefficients* (`arXiv:2403.19959v1`), together with the stochastic counterexample on
`stdWienerInfinitePi` refuting Eq. (3.21). (Example 2 and its errata counterexamples live
in `Papers.arxiv_2403_19959.Example2`.)

## Main declarations

* **Example 1**: `example1_general_solution_on_Icc`, `example1RepairedWave`,
  `example1RepairedSolution`, `example1_repaired_solvesAdvectionKdVBurgersSPDEOn`,
  `example1PaperSolution`, `not_solvesAdvectionKdVBurgersSPDEOn_example1PaperSolution`.
* **Example 3**: `example3_position_ae_eq`, `example3Solution`,
  `example3Solution_solvesAdditiveKdVBurgersSPDEOn`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology ProbabilityTheory

namespace Papers.arxiv_2403_19959

/-! ### 1. Example 1: Advection-Noise KdV–Burgers (`main.tex` lines 550–601) -/

section Example1

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}

/-- Constant-coefficient advection-noise KdV–Burgers reduction on `[0, 1]`:
for real constants `δ, μ, β, σ`, `ContinuousOn α (Icc 0 1)`, and `U` solving the shifted
deterministic PDE `∂_t U = δ ∂_{xxx} U + (μ - σ²/2) ∂_{xx} U + β U ∂_x U`, the composed process
`u(t, z) = U(t, X_t(z))` solves `SolvesAdvectionKdVBurgersSPDEOn` on `[0, 1]` and agrees a.s. on
`[0, 1]` with `U(t, z + ∫_0^t α(s) ds + σ W_t)`. -/
theorem example1_general_solution_on_Icc (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (δ μ β σ : ℝ) {α : ℝ → ℝ}
    (hα : ContinuousOn α (Icc 0 1)) {U : ℝ → ℝ → ℝ}
    (hU : SolvesDetKdVBurgersOn 0 1 (fun _ ↦ δ) (fun _ ↦ μ - σ ^ 2 / 2) (fun _ ↦ β) 0 0 U) :
    let α_ext := restrictIcc 0 1 α
    let u : ℝ≥0 → ℝ → Ω → ℝ := fun t z ω ↦
      U (t : ℝ) (linearAdditiveSDE hW (fun s ↦ α_ext (s : ℝ)) (fun _ ↦ σ) (fun _ ↦ z) 0 t ω)
    SolvesAdvectionKdVBurgersSPDEOn ℱ W P 0 1 (fun _ ↦ δ) (fun _ ↦ μ) (fun _ ↦ β) α 0
        (fun _ ↦ σ) u ∧
      (∀ z ω, u 0 z ω = U 0 z) ∧
      ∀ z, ∀ᵐ ω ∂P, ∀ t ∈ Icc (0 : ℝ≥0) 1,
        u t z ω = U (t : ℝ) (z + (∫ s in (0 : ℝ)..(t : ℝ), α s) + σ * W t ω) := by
  have hμ_eq : (fun _ : ℝ ↦ μ - σ ^ 2 / 2) = fun t ↦ (fun _ ↦ μ) t - (1 / 2) * (fun _ ↦ σ) t ^ 2 :=
    funext fun _ ↦ by ring
  rw [hμ_eq] at hU
  have hsol := advectionKdVBurgers_solution_on_Icc hW hc zero_le_one
    (α := α) (σ := fun _ ↦ σ) hα continuousOn_const hU (φ := U 0) fun _ ↦ rfl
  have hrest : (fun s : ℝ≥0 ↦ restrictIcc 0 1 (fun _ ↦ σ) (s : ℝ)) = fun _ ↦ σ :=
    funext fun _ ↦ by simp [restrictIcc_apply]
  dsimp only at hsol
  rw [NNReal.coe_zero, NNReal.coe_one, hrest] at hsol
  refine ⟨hsol.1, hsol.2, fun z ↦ ?_⟩
  filter_upwards [deterministicItoIntegral_const_indist hW hc σ] with ω hω t ht
  have hint_eq : ∫ s in (0 : ℝ)..(t : ℝ), restrictIcc 0 1 α (s.toNNReal : ℝ) =
      ∫ s in (0 : ℝ)..(t : ℝ), α s :=
    intervalIntegral_congr_Ioc ht fun s hs ↦ by
      simp only [Real.toNNReal_coe]
      exact restrictIcc_eq_self ⟨NNReal.coe_le_coe.mpr hs.1.le, NNReal.coe_le_coe.mpr hs.2⟩
  simp only [linearAdditiveSDE_apply, NNReal.coe_zero, hint_eq, hω t]

/-- Repaired deterministic traveling-wave profile for unit dispersion and advection (`δ = β = 1`)
at effective viscosity `μ̃ = 1 - 1/2 = 1/2`, `kdvBurgersTravelingWave 1 (1 / 2) 1`. -/
@[nolint defsWithUnderscore]
def example1RepairedWave (t x : ℝ) : ℝ := kdvBurgersTravelingWave 1 (1 / 2) 1 t x

/-- Unapplied definitional characterization of `example1RepairedWave`. -/
theorem example1RepairedWave_def :
    example1RepairedWave = fun t x ↦ kdvBurgersTravelingWave 1 (1 / 2) 1 t x := by rfl

/-- Pointwise evaluation of `example1RepairedWave`. -/
@[simp]
theorem example1RepairedWave_apply (t x : ℝ) :
    example1RepairedWave t x = kdvBurgersTravelingWave 1 (1 / 2) 1 t x := by rfl

/-- Explicit `sech²`/`tanh` closed form of `example1RepairedWave`:
`(3 / 100) * sech(x / 20 + 3 t / 1000)^2 + (3 / 50) * tanh(x / 20 + 3 t / 1000) + 3 / 50`. -/
theorem example1RepairedWave_eq (t x : ℝ) :
    example1RepairedWave t x =
      (3 / 100) * sech (x / 20 + (3 / 1000) * t) ^ 2 +
        (3 / 50) * Real.tanh (x / 20 + (3 / 1000) * t) + 3 / 50 := by
  rw [example1RepairedWave_apply, kdvBurgersTravelingWave_apply,
    show (3 * (1 / 2 : ℝ) ^ 2 / (25 * 1 * 1)) = 3 / 100 by norm_num,
    show (6 * (1 / 2 : ℝ) ^ 2 / (25 * 1 * 1)) = 3 / 50 by norm_num,
    show (1 / 2 : ℝ) / (10 * 1) * x + 6 * (1 / 2 : ℝ) ^ 3 / (250 * 1 ^ 2) * t =
      x / 20 + (3 / 1000) * t by ring]

/-- Repaired unit-parameter exact stochastic wave (`δ = β = μ = α = σ = 1`):
`u(t, z) = example1RepairedWave t (z + t + W_t)`. -/
@[nolint defsWithUnderscore]
def example1RepairedSolution (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (z : ℝ) (ω : Ω) : ℝ :=
  example1RepairedWave (t : ℝ) (z + (t : ℝ) + W t ω)

/-- Unapplied definitional characterization of `example1RepairedSolution`. -/
theorem example1RepairedSolution_def (W : ℝ≥0 → Ω → ℝ) :
    example1RepairedSolution W =
      fun (t : ℝ≥0) z ω ↦ example1RepairedWave (t : ℝ) (z + (t : ℝ) + W t ω) := by rfl

/-- Pointwise evaluation of `example1RepairedSolution`. -/
@[simp]
theorem example1RepairedSolution_apply (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (z : ℝ) (ω : Ω) :
    example1RepairedSolution W t z ω =
      example1RepairedWave (t : ℝ) (z + (t : ℝ) + W t ω) := by rfl

/-- Exact unit-parameter advection-noise KdV–Burgers solution on `[0, 1]`: with effective
viscosity `μ̃ = 1 - 1²/2 = 1/2`, `example1RepairedSolution W` solves
`du = (∂_{zzz} u + u ∂_z u + ∂_{zz} u + ∂_z u) dt + ∂_z u dW_t`, matching `example1RepairedWave 0 z`
at `t = 0` almost surely (and everywhere when `∀ ω, W 0 ω = 0`). -/
theorem example1_repaired_solvesAdvectionKdVBurgersSPDEOn
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hWp : IsStronglyPredictable ℱ W) :
    SolvesAdvectionKdVBurgersSPDEOn ℱ W P 0 1 (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) 0
        (fun _ ↦ 1) (example1RepairedSolution W) ∧
      (∀ z, (fun ω ↦ example1RepairedSolution W 0 z ω) =ᵐ[P] fun _ ↦ example1RepairedWave 0 z) ∧
      ((∀ ω, W 0 ω = 0) → ∀ z ω, example1RepairedSolution W 0 z ω = example1RepairedWave 0 z) := by
  have hξ : IsItoProcess ℱ W P (fun t ω ↦ (t : ℝ) + W t ω)
      (fun t _ ↦ (fun _ : ℝ ↦ (1 : ℝ)) (t : ℝ)) (fun t _ ↦ (fun _ : ℝ ↦ (1 : ℝ)) (t : ℝ)) :=
    isItoProcess_time_add_brownian hW hc hWp
  have hU : SolvesDetKdVBurgers (fun _ ↦ 1) (fun t ↦ 1 - (1 / 2) * (fun _ : ℝ ↦ 1) t ^ 2)
      (fun _ ↦ 1) 0 0 example1RepairedWave := by
    rw [show (fun t : ℝ ↦ (1 : ℝ) - (1 / 2) * (1 : ℝ) ^ 2) = fun _ ↦ (1 : ℝ) - 1 ^ 2 / 2 from
      funext fun _ ↦ by ring]
    exact solvesDetKdVBurgers_example1_repaired
  have hglob := advectionKdVBurgers_of_detKdVBurgers_itoProcess (α := fun _ ↦ 1) hξ
    (X := fun z t ω ↦ z + ((t : ℝ) + W t ω)) (fun _ _ _ ↦ rfl) hU
  have heq_sol : (fun (t : ℝ≥0) z ω ↦ example1RepairedWave (t : ℝ) (z + ((t : ℝ) + W t ω))) =
      example1RepairedSolution W := by ext t z ω; simp [example1RepairedSolution_apply, add_assoc]
  rw [heq_sol] at hglob
  refine ⟨hglob.solvesAdvectionKdVBurgersSPDEOn_zero 1, fun z ↦ ?_, fun h0 z ω ↦ ?_⟩
  · filter_upwards [hW.toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω h0
    simp [example1RepairedSolution_apply, h0]
  · simp [example1RepairedSolution_apply, h0 ω]

/-- Negated-sign unit-viscosity candidate wave composed with `z + t + W_t`:
`kdvBurgersPaperWave 1 1 1 t (z + t + W_t)`. -/
@[nolint defsWithUnderscore]
def example1PaperSolution (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (z : ℝ) (ω : Ω) : ℝ :=
  kdvBurgersPaperWave 1 1 1 (t : ℝ) (z + (t : ℝ) + W t ω)

/-- Unapplied definitional characterization of `example1PaperSolution`. -/
theorem example1PaperSolution_def (W : ℝ≥0 → Ω → ℝ) :
    example1PaperSolution W =
      fun (t : ℝ≥0) z ω ↦ kdvBurgersPaperWave 1 1 1 (t : ℝ) (z + (t : ℝ) + W t ω) := by rfl

/-- Pointwise evaluation of `example1PaperSolution`. -/
@[simp]
theorem example1PaperSolution_apply (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (z : ℝ) (ω : Ω) :
    example1PaperSolution W t z ω =
      kdvBurgersPaperWave 1 1 1 (t : ℝ) (z + (t : ℝ) + W t ω) := by rfl

/-- Stochastic counterexample on standard Wiener space (`gluedWienerNaturalFiltration`,
`gluedWienerProcess`, `stdWienerInfinitePi`) showing that `example1PaperSolution gluedWienerProcess`
does not solve the unit-parameter advection-noise KdV–Burgers SPDE on `[0, 1]`. -/
theorem not_solvesAdvectionKdVBurgersSPDEOn_example1PaperSolution :
    ¬ SolvesAdvectionKdVBurgersSPDEOn gluedWienerNaturalFiltration gluedWienerProcess
        stdWienerInfinitePi 0 1 (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) 0
        (fun _ ↦ 1) (example1PaperSolution gluedWienerProcess) := by
  intro hsol
  have hW := isFilteredPreBrownianReal_gluedWienerProcess; have hc := gluedWiener_ae_continuous
  have hWp := gluedWiener_isStronglyPredictable; let V := kdvBurgersPaperWave 1 1 1
  obtain ⟨hVt_c, hVx_c, hVxx_c, hVxxx_c⟩ :=
    contDiff_partials_three (contDiff_kdvBurgersPaperWave 1 1 1)
  let X (t : ℝ≥0) (ω : ℕ → C(unitInterval, ℝ)) : ℝ := (t : ℝ) + gluedWienerProcess t ω
  have hX :
      IsItoProcess gluedWienerNaturalFiltration gluedWienerProcess stdWienerInfinitePi X 1 1 :=
    isItoProcess_time_add_brownian hW hc hWp
  have h_ito := isItoProcess_comp_spaceTime (contDiff_kdvBurgersPaperWave (n := 2) 1 1 1) hX
  rw [solvesAdvectionKdVBurgersSPDEOn_iff] at hsol
  obtain ⟨hW', _, _, hz⟩ := hsol; obtain ⟨_, _, _, _, hloc2, heq2⟩ := hz 0
  rw [show hW' = hW from Subsingleton.elim hW' hW] at heq2
  let μ₂ (s : ℝ≥0) (ω : ℕ → C(unitInterval, ℝ)) : ℝ :=
    deriv (deriv (deriv (V (s : ℝ)))) (X s ω) + deriv (deriv (V (s : ℝ))) (X s ω) +
      V (s : ℝ) (X s ω) * deriv (V (s : ℝ)) (X s ω) + deriv (V (s : ℝ)) (X s ω)
  have hsp (s : ℝ≥0) (ω : ℕ → C(unitInterval, ℝ)) :
      (fun y ↦ example1PaperSolution gluedWienerProcess s y ω) =
        fun y ↦ V (s : ℝ) (y + X s ω) := by
    ext y; simp [example1PaperSolution_apply, V, X, add_assoc]
  have hμ₂_eq (s : ℝ≥0) (ω : ℕ → C(unitInterval, ℝ)) :
      kdvBurgersSpatialOp (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) 0
        (fun y ↦ example1PaperSolution gluedWienerProcess s y ω) (s : ℝ) 0 = μ₂ s ω := by
    rw [hsp, kdvBurgersSpatialOp_apply, deriv_shift_add, deriv2_shift_add, deriv3_shift_add]
    simp only [zero_add, one_mul, Pi.zero_apply, zero_mul, add_zero, μ₂]; ring
  have hμ₂_int : ∀ᵐ ω ∂stdWienerInfinitePi, IntegrableOn (fun s ↦ μ₂ s ω) (Ioc 0 1) nnvolume := by
    filter_upwards [(hz 0).2.2.2.1] with ω hi
    exact hi.congr_fun (fun s _ ↦ hμ₂_eq s ω) measurableSet_Ioc
  have hσ_eq (s : ℝ≥0) (_ : s ∈ Ioc 0 1) (ω : ℕ → C(unitInterval, ℝ)) :
      (1 : ℝ≥0 → (ℕ → C(unitInterval, ℝ)) → ℝ) s ω *
          deriv (fun y ↦ Function.uncurry V ((s : ℝ), y)) (X s ω) =
        1 * deriv (fun y ↦ example1PaperSolution gluedWienerProcess s y ω) 0 := by
    rw [hsp, deriv_shift_add]; simp only [Pi.one_apply, Function.uncurry_apply_pair, zero_add]
  have hμ₁_cont : ∀ᵐ ω ∂stdWienerInfinitePi, ContinuousOn (fun s : ℝ ↦
      deriv (fun r ↦ Function.uncurry V (r, X s.toNNReal ω)) (s.toNNReal : ℝ) +
        (1 : ℝ≥0 → (ℕ → C(unitInterval, ℝ)) → ℝ) s.toNNReal ω *
          deriv (fun y ↦ Function.uncurry V ((s.toNNReal : ℝ), y)) (X s.toNNReal ω) +
        (1 / 2) * ((1 : ℝ≥0 → (ℕ → C(unitInterval, ℝ)) → ℝ) s.toNNReal ω) ^ 2 *
          deriv (fun y ↦ deriv (fun z ↦ Function.uncurry V ((s.toNNReal : ℝ), z)) y)
            (X s.toNNReal ω)) (Icc 0 1) :=
    hX.ae_continuous_X.mono fun ω hXc ↦ by
      have hp : Continuous (fun s : ℝ ↦ (s, X s.toNNReal ω)) :=
        continuous_id.prodMk (hXc.comp continuous_real_toNNReal)
      have hfn : Continuous (fun p : ℝ × ℝ ↦
          deriv (fun r ↦ V r p.2) p.1 + (1 : ℝ) * deriv (V p.1) p.2 +
            (1 / 2 : ℝ) * (1 : ℝ) ^ 2 * deriv (deriv (V p.1)) p.2) :=
        (hVt_c.add (continuous_const.mul hVx_c)).add (continuous_const.mul hVxx_c)
      exact (hfn.comp hp).continuousOn.congr fun s hs ↦ by
        simp only [Function.comp_apply, Real.coe_toNNReal s hs.1, Function.uncurry_apply_pair,
          Pi.one_apply]
  have hμ₂_cont : ∀ᵐ ω ∂stdWienerInfinitePi, ContinuousOn (fun s : ℝ ↦ μ₂ s.toNNReal ω) (Icc 0 1) :=
    hX.ae_continuous_X.mono fun ω hXc ↦ by
      have hp : Continuous (fun s : ℝ ↦ (s, X s.toNNReal ω)) :=
        continuous_id.prodMk (hXc.comp continuous_real_toNNReal)
      have hfn : Continuous (fun p : ℝ × ℝ ↦ deriv (deriv (deriv (V p.1))) p.2 +
          deriv (deriv (V p.1)) p.2 +
          Function.uncurry (kdvBurgersPaperWave 1 1 1) p * deriv (V p.1) p.2 +
          deriv (V p.1) p.2) :=
        ((hVxxx_c.add hVxx_c).add
          ((contDiff_kdvBurgersPaperWave (n := 0) 1 1 1).continuous.mul hVx_c)).add hVx_c
      exact (hfn.comp hp).continuousOn.congr fun s hs ↦ by
        simp only [μ₂, V, Function.comp_apply, Real.coe_toNNReal s hs.1,
          Function.uncurry_apply_pair]
  have heq2' : ∀ᵐ ω ∂stdWienerInfinitePi, ∀ t ∈ Icc (0 : ℝ≥0) 1,
      (fun (t : ℝ≥0) ω ↦ Function.uncurry V ((t : ℝ), X t ω)) t ω -
          (fun (t : ℝ≥0) ω ↦ Function.uncurry V ((t : ℝ), X t ω)) 0 ω =
        (∫ s in (0 : ℝ)..(t : ℝ), μ₂ s.toNNReal ω) +
          hW.localItoIntegral (fun s ω' ↦ if s ∈ Ioc 0 1 then
            1 * deriv (fun y ↦ example1PaperSolution gluedWienerProcess s y ω') 0 else 0) t ω :=
    heq2.mono fun ω hω t ht ↦ by
      have h1 := hω t ht
      rw [← (intervalIntegral.integral_congr fun s hs ↦ by
          rw [uIcc_of_le t.coe_nonneg] at hs
          rw [← hμ₂_eq s.toNNReal ω, Real.coe_toNNReal s hs.1] :
          (∫ s in (0 : ℝ)..(t : ℝ),
            kdvBurgersSpatialOp (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) 0
              (fun y ↦ example1PaperSolution gluedWienerProcess s.toNNReal y ω) s 0) =
            ∫ s in (0 : ℝ)..(t : ℝ), μ₂ s.toNNReal ω)]
      simpa only [Function.uncurry_apply_pair, example1PaperSolution_apply, V, X, add_assoc,
        zero_add, NNReal.coe_zero] using h1
  obtain ⟨ω, hω⟩ := (ae_drift_eq_of_ito_vs_decomp h_ito hμ₂_int hloc2 hσ_eq hμ₁_cont hμ₂_cont
    heq2').exists
  have h0 := hω 0 ⟨le_rfl, zero_le_one⟩
  have hX0 : X 0 ω = 0 := by simp [X, gluedWienerProcess_zero]
  simp only [Real.toNNReal_zero, NNReal.coe_zero, hX0, Pi.one_apply, one_mul, one_pow, mul_one,
    Function.uncurry_apply_pair, μ₂, V] at h0
  obtain ⟨hv0, ht0, hx0, hxx0, hxxx0⟩ := kdvBurgersPaperWave_one_eval_zero
  rw [hv0, ht0, hx0, hxx0, hxxx0] at h0; norm_num at h0

end Example1

/-! ### 2. Example 3: Variable-Coefficient Additive-Noise Burgers (`main.tex` lines 744–797) -/

section Example3

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}

/-- Langevin position identity via Wiener integration by parts for `B(t) = exp(t)` and `K(t) = 1`:
`langevinPositionPath hW (fun s ↦ exp s) 1 z 0 t` agrees `P`-almost surely uniformly on `[0, 1]`
with `z + exp(t) W_t - ∫_0^t exp(s) dW_s`. -/
theorem example3_position_ae_eq (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hWp : IsStronglyPredictable ℱ W) (z : ℝ) :
    ∀ᵐ ω ∂P, ∀ t ∈ Icc (0 : ℝ≥0) 1,
      langevinPositionPath hW (fun s ↦ Real.exp (s : ℝ)) 1 z 0 t ω =
        z + Real.exp (t : ℝ) * W t ω -
          deterministicItoIntegral hW (fun s ↦ Real.exp (s : ℝ)) 0 t ω := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hB_c : Continuous (fun s : ℝ≥0 ↦ Real.exp (s : ℝ)) :=
    Real.continuous_exp.comp NNReal.continuous_coe
  have hpt (t : ℝ≥0) : langevinPositionPath hW (fun s ↦ Real.exp (s : ℝ)) 1 z 0 t =ᵐ[P]
      fun ω ↦ z + Real.exp (t : ℝ) * W t ω -
        deterministicItoIntegral hW (fun s ↦ Real.exp (s : ℝ)) 0 t ω := by
    have hibp := itoIntegral_deterministic_ibp hW hc hWp Real.contDiff_exp
      (zero_le : (0 : ℝ≥0) ≤ t)
    have h_bi := brownianIntegrable_deterministic (ℱ := ℱ) (P := P) hB_c
    filter_upwards [deterministicItoIntegral_one_indist hW hc, hibp,
      hW.itoIntegral_zero_ae_eq hc h_bi, hW.toIsPreBrownianReal.eval_zero_ae_eq_zero] with
      ω h1ω hi h0e h0W
    have hint_eq : ∫ s in (0 : ℝ)..(t : ℝ),
          langevinVelocity hW (fun r ↦ Real.exp (r : ℝ)) 1 0 s.toNNReal ω =
        ∫ s in (0 : ℝ)..(t : ℝ), Real.exp s * W s.toNNReal ω :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le t.coe_nonneg] at hs
        have h1s : deterministicItoIntegral hW (fun _ ↦ 1) 0 s.toNNReal ω = W s.toNNReal ω :=
          h1ω s.toNNReal
        rw [langevinVelocity_apply, Real.coe_toNNReal s hs.1]
        exact congrArg (Real.exp s * ·) h1s
    have hI : deterministicItoIntegral hW (fun s ↦ Real.exp (s : ℝ)) 0 t ω =
        Real.exp (t : ℝ) * W t ω - ∫ s in (0 : ℝ)..(t : ℝ), Real.exp s * W s.toNNReal ω := by
      simp only [Pi.sub_apply, NNReal.coe_zero, Real.exp_zero, one_mul, h0W, sub_zero,
        Real.deriv_exp] at hi
      simpa only [deterministicItoIntegral_apply, h0e, Pi.zero_apply, sub_zero] using hi
    rw [langevinPositionPath_apply, NNReal.coe_zero, hint_eq, hI]; ring
  have hc_lhs := ae_continuousOn_langevinPositionPath hW hc (fun s ↦ Real.exp (s : ℝ)) 1
    hB_c continuous_const z
  have hc_rhs : ∀ᵐ ω ∂P, ContinuousOn (fun t : ℝ≥0 ↦
      z + Real.exp (t : ℝ) * W t ω -
        deterministicItoIntegral hW (fun s ↦ Real.exp (s : ℝ)) 0 t ω) (Icc 0 1) :=
    (hc.and (ae_continuous_deterministicItoIntegral hW hc hB_c.measurable
      (locallyBounded_of_continuous hB_c) 0)).mono fun _ ⟨hWc, hIc⟩ ↦
      ((continuous_const.add (hB_c.mul hWc)).sub hIc).continuousOn
  exact ae_forall_Icc_of_forall_ae_eq zero_le_one hc_lhs hc_rhs fun t _ ↦ hpt t

/-- Exponential additive-noise Burgers explicit process:
`u(t, z) = W_t + 2 / (1 + exp(-1 - z - exp(t) - exp(t) W_t + ∫_0^t exp(s) dW_s))`. -/
@[nolint defsWithUnderscore]
def example3Solution (hW : IsFilteredPreBrownianReal ℱ W P)
    (t : ℝ≥0) (z : ℝ) (ω : Ω) : ℝ :=
  W t ω + 2 / (1 + Real.exp (-1 - z - Real.exp (t : ℝ) -
    Real.exp (t : ℝ) * W t ω +
    deterministicItoIntegral hW (fun s ↦ Real.exp (s : ℝ)) 0 t ω))

/-- Unapplied definitional characterization of `example3Solution`. -/
theorem example3Solution_def (hW : IsFilteredPreBrownianReal ℱ W P) :
    example3Solution hW = fun (t : ℝ≥0) z ω ↦
      W t ω + 2 / (1 + Real.exp (-1 - z - Real.exp (t : ℝ) -
        Real.exp (t : ℝ) * W t ω +
        deterministicItoIntegral hW (fun s ↦ Real.exp (s : ℝ)) 0 t ω)) := by rfl

/-- Pointwise evaluation of `example3Solution`. -/
@[simp]
theorem example3Solution_apply (hW : IsFilteredPreBrownianReal ℱ W P)
    (t : ℝ≥0) (z : ℝ) (ω : Ω) :
    example3Solution hW t z ω =
      W t ω + 2 / (1 + Real.exp (-1 - z - Real.exp (t : ℝ) -
        Real.exp (t : ℝ) * W t ω +
        deterministicItoIntegral hW (fun s ↦ Real.exp (s : ℝ)) 0 t ω)) := by rfl

/-- `example3Solution hW` solves the variable-coefficient additive-noise Burgers SPDE
(`δ = 0, μ = exp, β = exp, α = 0, γ = 0, σ = 1`) on `[0, 1]`, matching initial profile
`2 / (1 + exp(-2 - z))` almost surely (and everywhere when `∀ ω, W 0 ω = 0`). -/
theorem example3Solution_solvesAdditiveKdVBurgersSPDEOn
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hWp : IsStronglyPredictable ℱ W) :
    SolvesAdditiveKdVBurgersSPDEOn ℱ W P 0 1 0 Real.exp Real.exp 0 0 (fun _ ↦ 1)
        (example3Solution hW) ∧
      (∀ z, (fun ω ↦ example3Solution hW 0 z ω) =ᵐ[P]
        fun _ ↦ 2 / (1 + Real.exp (-2 - z))) ∧
      ((∀ ω, W 0 ω = 0) → ∀ z ω, example3Solution hW 0 z ω = 2 / (1 + Real.exp (-2 - z))) := by
  have hB_c : Continuous (fun s : ℝ≥0 ↦ Real.exp (s : ℝ)) :=
    Real.continuous_exp.comp NNReal.continuous_coe
  let Z_tilde : ℝ≥0 → Ω → ℝ := fun t ω ↦
    Real.exp (t : ℝ) * W t ω - deterministicItoIntegral hW (fun s ↦ Real.exp (s : ℝ)) 0 t ω
  let N : ℝ≥0 → Ω → ℝ := fun t ω ↦ Real.exp (t : ℝ) * W t ω
  have hZ_tilde : IsItoProcess ℱ W P Z_tilde N 0 := by
    have h1 := isItoProcess_det_mul Real.contDiff_exp (IsItoProcess.of_brownian hW hc hWp)
    have h2 := isItoProcess_deterministicItoIntegral_zero hW hc hB_c.measurable
      (locallyBounded_of_continuous hB_c)
    refine isItoProcess_congr (isItoProcess_sub h1 h2) rfl (by ext t ω; simp [N])
      (by ext t ω; simp)
  have hN_div : IsItoProcess ℱ W P
      (fun t ω ↦ N t ω / scaledBurgersCoeff Real.exp 0 0 (t : ℝ)) 0
      (fun t _ ↦ (1 : ℝ) / dampingFactor (0 : ℝ → ℝ) 0 (t : ℝ)) := by
    refine isItoProcess_congr (IsItoProcess.of_brownian hW hc hWp) ?_ rfl ?_
    · ext t ω; simp [N, scaledBurgersCoeff_apply, dampingFactor_apply]
    · ext t ω; simp [dampingFactor_apply]
  have hV : SolvesDetKdVBurgers 0 Real.exp (scaledBurgersCoeff Real.exp 0 0) 0 0
      expBurgersWave := by
    rw [show scaledBurgersCoeff Real.exp 0 0 = Real.exp from by
      ext t; simp [scaledBurgersCoeff_apply, dampingFactor_apply]]
    exact expBurgersWave_solvesDetKdVBurgers
  have hglob := additiveKdVBurgers_of_detKdVBurgers_itoProcess 0 (γ := (0 : ℝ → ℝ))
    (σ := fun _ ↦ 1) continuous_zero (fun t ↦ (Real.exp_pos t).ne') hZ_tilde
    (Z := fun z t ω ↦ z + Z_tilde t ω) (fun _ _ _ ↦ rfl) hN_div hV
  have heq_u : (fun (t : ℝ≥0) z ω ↦ dampingFactor (0 : ℝ → ℝ) 0 (t : ℝ) *
      (expBurgersWave (t : ℝ) (z + Z_tilde t ω) +
        N t ω / scaledBurgersCoeff Real.exp 0 0 (t : ℝ))) = example3Solution hW := by
    ext t z ω
    simp only [dampingFactor_apply, scaledBurgersCoeff_apply, Pi.zero_apply,
      intervalIntegral.integral_zero, Real.exp_zero, mul_one, one_mul, expBurgersWave_apply,
      example3Solution_apply, N, Z_tilde, mul_div_cancel_left₀ (W t ω) (Real.exp_pos (t : ℝ)).ne']
    rw [add_comm]; congr 2; congr 2; ring
  rw [heq_u] at hglob
  refine ⟨hglob.solvesAdditiveKdVBurgersSPDEOn_zero 1, fun z ↦ ?_, fun h0 z ω ↦ ?_⟩
  · filter_upwards [hW.toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω h0
    simp [example3Solution_apply, h0]; ring_nf
  · simp [example3Solution_apply, h0 ω]; ring_nf

end Example3

end Papers.arxiv_2403_19959

end
end
