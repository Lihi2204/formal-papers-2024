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
public import Papers.arxiv_2403_19959.GaussianSDE
public import Papers.arxiv_2403_19959.TravelingWaves

import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2403_19959.AdditiveNoise
import Papers.arxiv_2403_19959.ItoChainRule
import Papers.arxiv_2403_19959.ItoUniqueness
import Papers.arxiv_2403_19959.SpaceTimeIto
import TauCeti.MeasureTheory.Measure.NNReal

/-!
# Section 3 Example 2: Additive-Noise KdV–Burgers Exact Solutions and Errata

Formalization of Section 3 Example 2 (`main.tex` lines 603–688) of Adjibi et al., *Exact
Solutions of Stochastic Burgers-KdV Equation with Variable Coefficients* (`arXiv:2403.19959v1`),
covering general continuous `σ`, `σ(t) = 1`, `σ(t) = t^n` (`n ≥ 1`), and compiling stochastic
counterexamples on `stdWienerInfinitePi` for Eq. (3.28) and the negated-displacement
formulas at `σ = 1` and `σ(t) = t^n` (`n ≥ 1`).

## Main declarations

* `example2_general_solution_on_Icc`: general continuous-`σ` additive-noise KdV–Burgers exact
  solution on `[0, 1]`.
* `example2_const_sigma_solution_on_Icc`: constant-diffusion `σ = 1` exact solution on `[0, 1]`.
* `example2_pow_sigma_position_ae_eq`, `example2_pow_sigma_solution_on_Icc`: power-weight
  `σ(t) = t^n` (`n ≥ 1`) Langevin position identities and exact solutions on `[0, 1]`.
* `not_solvesAdditiveKdVBurgersSPDEOn_example2_paperEq328`: counterexample to Eq. (3.28).
* `not_solvesAdditiveKdVBurgersSPDEOn_example2_negatedPosition`: counterexample to `main.tex`
  lines 645–655 (`σ = 1`, negated displacement paired with `+ \dot{Z}_t`).
* `not_solvesAdditiveKdVBurgersSPDEOn_example2_pow_negatedPosition`: counterexample to `main.tex`
  lines 661–678 (`σ(t) = t^n`, `n ≥ 1`, including `σ(t) = t` and `σ(t) = t^2`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology ProbabilityTheory

namespace Papers.arxiv_2403_19959

section Example2

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}

/-- General continuous-`σ` additive-noise KdV–Burgers traveling-wave solution on `[0, 1]`:
for any continuous `σ : ℝ → ℝ`, `Z_t = langevinPositionPath hW 1 (fun s ↦ σ (s : ℝ)) z 0 t` and
`\dot{Z}_t = langevinVelocity hW 1 (fun s ↦ σ (s : ℝ)) 0 t`, the process
`u(t, z) = kdvBurgersTravelingWave 1 1 1 t Z_t + \dot{Z}_t` solves `SolvesAdditiveKdVBurgersSPDEOn`
with `δ = μ = β = 1`, `α = γ = 0` on `[0, 1]` and matches
`(3 / 25) * sech (z / 10)^2 + (6 / 25) * tanh (z / 10) + 6 / 25` at `t = 0`. -/
theorem example2_general_solution_on_Icc (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {σ : ℝ → ℝ} (hσ : Continuous σ) :
    let u : ℝ≥0 → ℝ → Ω → ℝ := fun t z ω ↦
      kdvBurgersTravelingWave 1 1 1 (t : ℝ)
          (langevinPositionPath hW 1 (fun s ↦ σ (s : ℝ)) z 0 t ω) +
        langevinVelocity hW 1 (fun s ↦ σ (s : ℝ)) 0 t ω
    SolvesAdditiveKdVBurgersSPDEOn ℱ W P 0 1 (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) 0 0 σ u ∧
      ∀ z ω, u 0 z ω =
        (3 / 25) * sech (z / 10) ^ 2 + (6 / 25) * Real.tanh (z / 10) + 6 / 25 := by
  have hB_eq := scaledBurgersCoeff_one_zero
  have hR_eq : (fun t : ℝ ↦ dampingFactor 0 0 t) = fun _ ↦ (1 : ℝ) := by
    ext t; simp [dampingFactor_apply]
  have hV : SolvesDetKdVBurgersOn ((0 : ℝ≥0) : ℝ) ((1 : ℝ≥0) : ℝ) (fun _ ↦ 1) (fun _ ↦ 1)
      (scaledBurgersCoeff (fun _ ↦ 1) 0 ((0 : ℝ≥0) : ℝ)) 0 0 (kdvBurgersTravelingWave 1 1 1) := by
    rw [NNReal.coe_zero, hB_eq]
    exact (kdvBurgersTravelingWave_solvesDetKdVBurgers
      one_ne_zero one_ne_zero 1).solvesDetKdVBurgersOn 0 1
  have hsol := additiveKdVBurgers_solution_on_Icc_continuous hW hc zero_le_one
    (β := fun _ ↦ 1) (γ := 0) (σ := σ) continuous_const (fun _ _ ↦ one_pos)
    continuous_zero hσ hV (φ := kdvBurgersTravelingWave 1 1 1 0) fun _ ↦ rfl
  have heq_u : (fun (t : ℝ≥0) z ω ↦
      dampingFactor (0 : ℝ → ℝ) ((0 : ℝ≥0) : ℝ) (t : ℝ) *
        (kdvBurgersTravelingWave 1 1 1 (t : ℝ)
            (langevinPositionPath hW (fun (s : ℝ≥0) ↦ scaledBurgersCoeff (fun _ ↦ 1) 0
              ((0 : ℝ≥0) : ℝ) (s : ℝ)) (fun (s : ℝ≥0) ↦ σ (s : ℝ) / dampingFactor 0
              ((0 : ℝ≥0) : ℝ) (s : ℝ)) z 0 t ω) +
          langevinVelocity hW (fun (s : ℝ≥0) ↦ scaledBurgersCoeff (fun _ ↦ 1) 0
              ((0 : ℝ≥0) : ℝ) (s : ℝ)) (fun (s : ℝ≥0) ↦ σ (s : ℝ) / dampingFactor 0
              ((0 : ℝ≥0) : ℝ) (s : ℝ)) 0 t ω /
            scaledBurgersCoeff (fun _ ↦ 1) 0 ((0 : ℝ≥0) : ℝ) (t : ℝ))) =
      fun (t : ℝ≥0) z ω ↦
        kdvBurgersTravelingWave 1 1 1 (t : ℝ)
            (langevinPositionPath hW 1 (fun s ↦ σ (s : ℝ)) z 0 t ω) +
          langevinVelocity hW 1 (fun s ↦ σ (s : ℝ)) 0 t ω := by
    ext t z ω; simp only [NNReal.coe_zero, hR_eq, hB_eq, one_mul, div_one]; rfl
  dsimp only at hsol; rw [heq_u] at hsol
  refine ⟨hsol.1, fun z ω ↦ ?_⟩
  simp only [NNReal.coe_zero, langevinPositionPath_self, langevinVelocity_self, add_zero]
  exact kdvBurgersTravelingWave_one_zero z

/-- Constant-diffusion (`σ = 1`) additive-noise KdV–Burgers solution on `[0, 1]`:
`u(t, z) = kdvBurgersTravelingWave 1 1 1 t (z + ∫_0^t W_s ds) + W_t` solves
`du = (∂_{zzz} u + ∂_{zz} u + u ∂_z u) dt + dW_t` on `[0, 1]`, matching the initial profile a.s.
(and everywhere when `∀ ω, W 0 ω = 0`), and agrees uniformly on `[0, 1]` with
`langevinPositionPath`. -/
theorem example2_const_sigma_solution_on_Icc (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hWp : IsStronglyPredictable ℱ W) :
    let u : ℝ≥0 → ℝ → Ω → ℝ := fun t z ω ↦
      kdvBurgersTravelingWave 1 1 1 (t : ℝ)
          (z + ∫ s in (0 : ℝ)..(t : ℝ), W s.toNNReal ω) + W t ω
    SolvesAdditiveKdVBurgersSPDEOn ℱ W P 0 1 (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) 0 0
        (fun _ ↦ 1) u ∧
      (∀ z, (fun ω ↦ u 0 z ω) =ᵐ[P] fun _ ↦
        (3 / 25) * sech (z / 10) ^ 2 + (6 / 25) * Real.tanh (z / 10) + 6 / 25) ∧
      ((∀ ω, W 0 ω = 0) → ∀ z ω, u 0 z ω =
        (3 / 25) * sech (z / 10) ^ 2 + (6 / 25) * Real.tanh (z / 10) + 6 / 25) ∧
      ∀ z, ∀ᵐ ω ∂P, ∀ t ∈ Icc (0 : ℝ≥0) 1,
        langevinPositionPath hW 1 (fun _ ↦ 1) z 0 t ω =
          z + ∫ s in (0 : ℝ)..(t : ℝ), W s.toNNReal ω := by
  let Z_tilde : ℝ≥0 → Ω → ℝ := fun t ω ↦ ∫ s in (0 : ℝ)..(t : ℝ), W s.toNNReal ω
  have hZ_tilde : IsItoProcess ℱ W P Z_tilde W 0 :=
    isItoProcess_intervalIntegral_of_pred hW hc hWp hc
  have hN_div : IsItoProcess ℱ W P
      (fun t ω ↦ W t ω / scaledBurgersCoeff (fun _ ↦ 1) 0 0 (t : ℝ)) 0
      (fun t _ ↦ (1 : ℝ) / dampingFactor (0 : ℝ → ℝ) 0 (t : ℝ)) := by
    refine isItoProcess_congr (IsItoProcess.of_brownian hW hc hWp) ?_ rfl ?_ <;> ext t ω <;>
      simp [scaledBurgersCoeff_apply, dampingFactor_apply]
  have hV := kdvBurgersTravelingWave_one_solvesDet
  have hglob := additiveKdVBurgers_of_detKdVBurgers_itoProcess 0 (γ := (0 : ℝ → ℝ))
    (σ := fun _ ↦ 1) continuous_zero (fun _ ↦ one_ne_zero) hZ_tilde
    (Z := fun z t ω ↦ z + Z_tilde t ω) (fun _ _ _ ↦ rfl) hN_div hV
  have heq_u : (fun (t : ℝ≥0) z ω ↦ dampingFactor (0 : ℝ → ℝ) 0 (t : ℝ) *
      (kdvBurgersTravelingWave 1 1 1 (t : ℝ) (z + Z_tilde t ω) +
        W t ω / scaledBurgersCoeff (fun _ ↦ 1) 0 0 (t : ℝ))) =
      fun (t : ℝ≥0) z ω ↦ kdvBurgersTravelingWave 1 1 1 (t : ℝ) (z + Z_tilde t ω) + W t ω := by
    ext t z ω; simp [dampingFactor_apply, scaledBurgersCoeff_apply]
  rw [heq_u] at hglob
  refine ⟨hglob.solvesAdditiveKdVBurgersSPDEOn_zero 1, fun z ↦ ?_, fun h0 z ω ↦ ?_, fun z ↦ ?_⟩
  · filter_upwards [hW.toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω h0
    rw [NNReal.coe_zero, intervalIntegral.integral_same, add_zero, h0, add_zero]
    exact kdvBurgersTravelingWave_one_zero z
  · dsimp only; rw [NNReal.coe_zero, intervalIntegral.integral_same, add_zero, h0 ω, add_zero]
    exact kdvBurgersTravelingWave_one_zero z
  · filter_upwards [deterministicItoIntegral_one_indist hW hc] with ω hω t ht
    rw [langevinPositionPath_apply]; congr 1
    exact intervalIntegral_congr_Ioc ht fun s _ ↦ by
      simp only [Real.toNNReal_coe, langevinVelocity_apply, Pi.one_apply, one_mul, hω s]

/-- Power-weight (`σ(t) = t^n`, `n ≥ 1`) Langevin position identities: establishes the
stochastic-Fubini split `z + t ∫_0^t s^n dW_s - ∫_0^t s^{n+1} dW_s` for `langevinPosition` and,
via `itoIntegral_deterministic_ibp`, the pointwise and uniform-on-`[0, 1]` Wiener-IBP formula
`z - t ∫_0^t n s^{n-1} W_s ds + ∫_0^t (n + 1) s^n W_s ds` for `langevinPositionPath`. -/
theorem example2_pow_sigma_position_ae_eq (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hWp : IsStronglyPredictable ℱ W)
    {n : ℕ} (hn : 1 ≤ n) (z : ℝ) (t : ℝ≥0) :
    langevinPosition hW 1 (fun s ↦ (s : ℝ) ^ n) z 0 t =ᵐ[P]
      (fun ω ↦ z + (t : ℝ) * deterministicItoIntegral hW (fun s ↦ (s : ℝ) ^ n) 0 t ω -
        deterministicItoIntegral hW (fun s ↦ (s : ℝ) ^ (n + 1)) 0 t ω) ∧
    langevinPositionPath hW 1 (fun s ↦ (s : ℝ) ^ n) z 0 t =ᵐ[P]
      (fun ω ↦ z - (t : ℝ) * (∫ s in (0 : ℝ)..(t : ℝ), (n : ℝ) * s ^ (n - 1) * W s.toNNReal ω) +
        ∫ s in (0 : ℝ)..(t : ℝ), ((n + 1 : ℕ) : ℝ) * s ^ n * W s.toNNReal ω) ∧
    ∀ᵐ ω ∂P, ∀ u ∈ Icc (0 : ℝ≥0) 1,
      langevinPositionPath hW 1 (fun s ↦ (s : ℝ) ^ n) z 0 u ω =
        z - (u : ℝ) * (∫ s in (0 : ℝ)..(u : ℝ), (n : ℝ) * s ^ (n - 1) * W s.toNNReal ω) +
          ∫ s in (0 : ℝ)..(u : ℝ), ((n + 1 : ℕ) : ℝ) * s ^ n * W s.toNNReal ω := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hpow_c (k : ℕ) : Continuous (fun s : ℝ≥0 ↦ (s : ℝ) ^ k) :=
    (continuous_pow k).comp NNReal.continuous_coe
  have hsf (u : ℝ≥0) : langevinPosition hW 1 (fun s ↦ (s : ℝ) ^ n) z 0 u =ᵐ[P]
      fun ω ↦ z + (u : ℝ) * deterministicItoIntegral hW (fun s ↦ (s : ℝ) ^ n) 0 u ω -
        deterministicItoIntegral hW (fun s ↦ (s : ℝ) ^ (n + 1)) 0 u ω := by
    have hbi_n := brownianIntegrable_deterministic (ℱ := ℱ) (P := P) (hpow_c n)
    have hbi_n1 := brownianIntegrable_deterministic (ℱ := ℱ) (P := P) (hpow_c (n + 1))
    have heq_fn : (fun (s : ℝ≥0) (_ : Ω) ↦ langevinKernelWeight 1 u s * (s : ℝ) ^ n) =
        (fun (s : ℝ≥0) ω ↦ (u : ℝ) * (fun (r : ℝ≥0) (_ : Ω) ↦ (r : ℝ) ^ n) s ω) -
          (fun (s : ℝ≥0) (_ : Ω) ↦ (s : ℝ) ^ (n + 1)) := by
      ext s ω
      simp only [langevinKernelWeight_apply, Pi.one_apply, intervalIntegral.integral_const,
        smul_eq_mul, mul_one, Pi.sub_apply, pow_succ']
      ring
    have hbi_k : BrownianIntegrable ℱ P (fun s _ ↦ langevinKernelWeight 1 u s * (s : ℝ) ^ n) :=
      heq_fn ▸ (hbi_n.const_mul (u : ℝ)).sub hbi_n1
    filter_upwards [(hW.itoIntegral_sub_indist hc (hbi_n.const_mul (u : ℝ)) hbi_n1).ae_eq_eval u,
      (hW.itoIntegral_const_mul_indist hc hbi_n (u : ℝ)).ae_eq_eval u,
      hW.itoIntegral_zero_ae_eq hc hbi_k, hW.itoIntegral_zero_ae_eq hc hbi_n,
      hW.itoIntegral_zero_ae_eq hc hbi_n1] with ω hs hm h0k h0n h0n1
    simp only [langevinPosition_apply, deterministicItoIntegral_apply]
    have h0k' : hW.itoIntegral (fun s _ ↦ langevinKernelWeight 1 u s * (s : ℝ) ^ n) 0 ω = 0 := h0k
    have h0n' : hW.itoIntegral (fun s _ ↦ (s : ℝ) ^ n) 0 ω = 0 := h0n
    have h0n1' : hW.itoIntegral (fun s _ ↦ (s : ℝ) ^ (n + 1)) 0 ω = 0 := h0n1
    dsimp only [Pi.sub_apply] at hs
    rw [h0k', sub_zero, heq_fn, hs, hm, h0n', h0n1', sub_zero, sub_zero]
    ring
  have hibp_pt (u : ℝ≥0) :
      langevinPositionPath hW 1 (fun s ↦ (s : ℝ) ^ n) z 0 u =ᵐ[P]
        fun ω ↦ z - (u : ℝ) * (∫ s in (0 : ℝ)..(u : ℝ), (n : ℝ) * s ^ (n - 1) * W s.toNNReal ω) +
          ∫ s in (0 : ℝ)..(u : ℝ), ((n + 1 : ℕ) : ℝ) * s ^ n * W s.toNNReal ω := by
    have hibp1 := itoIntegral_deterministic_ibp hW hc hWp ((contDiff_id.pow n).of_le le_top)
      (zero_le : (0 : ℝ≥0) ≤ u)
    have hibp2 := itoIntegral_deterministic_ibp hW hc hWp ((contDiff_id.pow (n + 1)).of_le le_top)
      (zero_le : (0 : ℝ≥0) ≤ u)
    have hpos := langevinPosition_ae_eq_langevinPositionPath hW hc
      (B := (1 : ℝ≥0 → ℝ)) measurable_const (locallyBounded_of_continuous continuous_const)
      (hpow_c n).measurable (locallyBounded_of_continuous (hpow_c n)) z
      (zero_le : (0 : ℝ≥0) ≤ u)
    have hd1 : ∀ s : ℝ, deriv (fun r : ℝ ↦ r ^ n) s = (n : ℝ) * s ^ (n - 1) := fun s ↦
      (hasDerivAt_pow n s).deriv
    have hd2 : ∀ s : ℝ, deriv (fun r : ℝ ↦ r ^ (n + 1)) s = ((n + 1 : ℕ) : ℝ) * s ^ n :=
      fun s ↦ by simp
    filter_upwards [hpos, hsf u, hibp1, hibp2] with ω hp hf hi1 hi2
    simp only [Pi.sub_apply, id_eq, NNReal.coe_zero, zero_pow (by omega : n ≠ 0),
      zero_pow (Nat.succ_ne_zero n), zero_mul, sub_zero, hd1, hd2] at hi1 hi2 ⊢
    rw [← hp, hf, deterministicItoIntegral_apply, deterministicItoIntegral_apply, hi1, hi2,
      pow_succ']; ring
  refine ⟨hsf t, hibp_pt t, ?_⟩
  have hc_lhs := ae_continuousOn_langevinPositionPath hW hc 1 (fun s ↦ (s : ℝ) ^ n)
    continuous_const (hpow_c n) z
  have hc_rhs : ∀ᵐ ω ∂P, ContinuousOn (fun u : ℝ≥0 ↦
      z - (u : ℝ) * (∫ s in (0 : ℝ)..(u : ℝ), (n : ℝ) * s ^ (n - 1) * W s.toNNReal ω) +
        ∫ s in (0 : ℝ)..(u : ℝ), ((n + 1 : ℕ) : ℝ) * s ^ n * W s.toNNReal ω) (Icc 0 1) :=
    hc.mono fun ω hWc ↦ by
      have hW_r : Continuous (fun s : ℝ ↦ W s.toNNReal ω) := hWc.comp continuous_real_toNNReal
      have hf1 : Continuous (fun s : ℝ ↦ (n : ℝ) * s ^ (n - 1) * W s.toNNReal ω) :=
        (continuous_const.mul (continuous_pow (n - 1))).mul hW_r
      have hf2 : Continuous (fun s : ℝ ↦ ((n + 1 : ℕ) : ℝ) * s ^ n * W s.toNNReal ω) :=
        (continuous_const.mul (continuous_pow n)).mul hW_r
      have hp1 := (intervalIntegral.continuous_primitive (μ := volume)
        (fun a b ↦ hf1.intervalIntegrable a b) 0).comp NNReal.continuous_coe
      have hp2 := (intervalIntegral.continuous_primitive (μ := volume)
        (fun a b ↦ hf2.intervalIntegrable a b) 0).comp NNReal.continuous_coe
      exact ((continuous_const.sub (NNReal.continuous_coe.mul hp1)).add hp2).continuousOn
  exact ae_forall_Icc_of_forall_ae_eq zero_le_one hc_lhs hc_rhs fun u _ ↦ hibp_pt u

private lemma isItoProcess_integral_pow_mul_W (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hWp : IsStronglyPredictable ℱ W)
    (c : ℝ) (k : ℕ) :
    IsItoProcess ℱ W P
      (fun (t : ℝ≥0) ω ↦ ∫ s in (0 : ℝ)..(t : ℝ), c * s ^ k * W s.toNNReal ω)
      (fun t ω ↦ c * (t : ℝ) ^ k * W t ω) 0 := by
  let f : ℝ≥0 → Ω → ℝ := fun s ω ↦ c * (s : ℝ) ^ k * W s ω
  have hf_pred : IsStronglyPredictable ℱ f :=
    (((continuous_const.mul ((continuous_pow k).comp NNReal.continuous_coe)).measurable.comp
      ℱ.measurable_fst_predictable).stronglyMeasurable (β := ℝ)).mul hWp
  have hf_cont : ∀ᵐ ω ∂P, Continuous (fun s : ℝ≥0 ↦ f s ω) :=
    hc.mono fun _ hWc ↦ (continuous_const.mul ((continuous_pow k).comp NNReal.continuous_coe)).mul
      hWc
  refine isItoProcess_congr (isItoProcess_intervalIntegral_of_pred hW hc hf_pred hf_cont)
    (by ext t ω; refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le t.coe_nonneg] at hs; simp [f, Real.coe_toNNReal s hs.1]) rfl rfl

/-- Power-weight (`σ(t) = t^n`, `n ≥ 1`) additive-noise KdV–Burgers solutions on `[0, 1]`:
both the `(langevinPositionPath, langevinVelocity)` representation and the explicit Wiener-IBP
formula solve `du = (∂_{zzz} u + ∂_{zz} u + u ∂_z u) dt + t^n dW_t` on `[0, 1]` and match the
initial profile. -/
theorem example2_pow_sigma_solution_on_Icc (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hWp : IsStronglyPredictable ℱ W)
    {n : ℕ} (hn : 1 ≤ n) :
    let u_path : ℝ≥0 → ℝ → Ω → ℝ := fun t z ω ↦
      kdvBurgersTravelingWave 1 1 1 (t : ℝ)
          (langevinPositionPath hW 1 (fun s ↦ (s : ℝ) ^ n) z 0 t ω) +
        langevinVelocity hW 1 (fun s ↦ (s : ℝ) ^ n) 0 t ω
    let Z_ibp : ℝ → ℝ≥0 → Ω → ℝ := fun z t ω ↦
      z - (t : ℝ) * (∫ s in (0 : ℝ)..(t : ℝ), (n : ℝ) * s ^ (n - 1) * W s.toNNReal ω) +
        ∫ s in (0 : ℝ)..(t : ℝ), ((n + 1 : ℕ) : ℝ) * s ^ n * W s.toNNReal ω
    let N_ibp : ℝ≥0 → Ω → ℝ := fun t ω ↦
      (t : ℝ) ^ n * W t ω - ∫ s in (0 : ℝ)..(t : ℝ), (n : ℝ) * s ^ (n - 1) * W s.toNNReal ω
    let u_ibp : ℝ≥0 → ℝ → Ω → ℝ := fun t z ω ↦
      kdvBurgersTravelingWave 1 1 1 (t : ℝ) (Z_ibp z t ω) + N_ibp t ω
    SolvesAdditiveKdVBurgersSPDEOn ℱ W P 0 1 (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) 0 0
        (fun t ↦ t ^ n) u_path ∧
      SolvesAdditiveKdVBurgersSPDEOn ℱ W P 0 1 (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) 0 0
        (fun t ↦ t ^ n) u_ibp ∧
      ∀ z ω, u_ibp 0 z ω =
        (3 / 25) * sech (z / 10) ^ 2 + (6 / 25) * Real.tanh (z / 10) + 6 / 25 := by
  have hpath := example2_general_solution_on_Icc hW hc (σ := fun t : ℝ ↦ t ^ n) (continuous_pow n)
  let I₁ : ℝ≥0 → Ω → ℝ := fun t ω ↦ ∫ s in (0 : ℝ)..(t : ℝ), (n : ℝ) * s ^ (n - 1) * W s.toNNReal ω
  let I₂ : ℝ≥0 → Ω → ℝ := fun t ω ↦
    ∫ s in (0 : ℝ)..(t : ℝ), ((n + 1 : ℕ) : ℝ) * s ^ n * W s.toNNReal ω
  have hI₁ := isItoProcess_integral_pow_mul_W hW hc hWp (n : ℝ) (n - 1)
  have hI₂ := isItoProcess_integral_pow_mul_W hW hc hWp ((n + 1 : ℕ) : ℝ) n
  have htI₁ : IsItoProcess ℱ W P (fun t ω ↦ (t : ℝ) * I₁ t ω)
      (fun t ω ↦ I₁ t ω + (n : ℝ) * (t : ℝ) ^ n * W t ω) 0 := by
    refine isItoProcess_congr (isItoProcess_det_mul contDiff_id hI₁) rfl ?_ (by ext t ω; simp)
    ext t ω
    have hp : (t : ℝ) * (t : ℝ) ^ (n - 1) = (t : ℝ) ^ n := by
      rw [← pow_succ', Nat.sub_add_cancel hn]
    have hpow : (t : ℝ) * ((n : ℝ) * (t : ℝ) ^ (n - 1) * W t ω) =
        (n : ℝ) * (t : ℝ) ^ n * W t ω := by linear_combination (n : ℝ) * W t ω * hp
    simp [I₁, hpow]
  have hZ_tilde : IsItoProcess ℱ W P (fun t ω ↦ -(t : ℝ) * I₁ t ω + I₂ t ω)
      (fun t ω ↦ (t : ℝ) ^ n * W t ω - I₁ t ω) 0 := by
    refine isItoProcess_congr ((isItoProcess_smul (-1) htI₁).add hI₂) ?_ ?_ (by ext t ω; simp)
    · ext t ω; simp only [Pi.add_apply]; ring
    · ext t ω; simp only [Pi.add_apply, Nat.cast_add, Nat.cast_one]; ring
  have hN_ibp : IsItoProcess ℱ W P
      (fun t ω ↦ ((t : ℝ) ^ n * W t ω - I₁ t ω) / scaledBurgersCoeff (fun _ ↦ 1) 0 0 (t : ℝ)) 0
      (fun t _ ↦ (t : ℝ) ^ n / dampingFactor (0 : ℝ → ℝ) 0 (t : ℝ)) := by
    have hpow_W := isItoProcess_det_mul ((contDiff_id.pow n).of_le le_top)
      (IsItoProcess.of_brownian hW hc hWp)
    refine isItoProcess_congr (isItoProcess_sub hpow_W hI₁) ?_ ?_ ?_
    · ext t ω; dsimp only [I₁]; simp [scaledBurgersCoeff_apply, dampingFactor_apply]
    · ext t ω; simp [(hasDerivAt_pow n (t : ℝ)).deriv]
    · ext t ω; simp [dampingFactor_apply]
  have hV := kdvBurgersTravelingWave_one_solvesDet
  have hglob := additiveKdVBurgers_of_detKdVBurgers_itoProcess 0 (γ := (0 : ℝ → ℝ))
    (σ := fun t : ℝ ↦ t ^ n) continuous_zero (fun _ ↦ one_ne_zero) hZ_tilde
    (Z := fun z t ω ↦ z + (-(t : ℝ) * I₁ t ω + I₂ t ω)) (fun _ _ _ ↦ rfl) hN_ibp hV
  have heq_u : (fun (t : ℝ≥0) z ω ↦ dampingFactor (0 : ℝ → ℝ) 0 (t : ℝ) *
      (kdvBurgersTravelingWave 1 1 1 (t : ℝ) (z + (-(t : ℝ) * I₁ t ω + I₂ t ω)) +
        ((t : ℝ) ^ n * W t ω - I₁ t ω) / scaledBurgersCoeff (fun _ ↦ 1) 0 0 (t : ℝ))) =
      fun (t : ℝ≥0) z ω ↦ kdvBurgersTravelingWave 1 1 1 (t : ℝ) (z - (t : ℝ) * I₁ t ω + I₂ t ω) +
        ((t : ℝ) ^ n * W t ω - I₁ t ω) := by
    ext t z ω
    simp only [dampingFactor_apply, scaledBurgersCoeff_apply, Pi.zero_apply,
      intervalIntegral.integral_zero, Real.exp_zero, mul_one, one_mul, div_one]
    ring_nf
  rw [heq_u] at hglob
  refine ⟨hpath.1, hglob.solvesAdditiveKdVBurgersSPDEOn_zero 1, fun z ω ↦ ?_⟩
  dsimp only
  simp only [NNReal.coe_zero, intervalIntegral.integral_same, mul_zero, sub_zero, add_zero,
    zero_pow (by omega : n ≠ 0), zero_mul]
  exact kdvBurgersTravelingWave_one_zero z

private lemma additive_shifted_spde_setup {V : ℝ → ℝ → ℝ} (hV : ContDiff ℝ 3 (Function.uncurry V))
    {σ_fun : ℝ → ℝ} {Z μZ σZ N μN σN : ℝ≥0 → (ℕ → C(unitInterval, ℝ)) → ℝ}
    (hZ : IsItoProcess gluedWienerNaturalFiltration gluedWienerProcess stdWienerInfinitePi Z μZ σZ)
    (hN : IsItoProcess gluedWienerNaturalFiltration gluedWienerProcess stdWienerInfinitePi N μN σN)
    (hsol : SolvesAdditiveKdVBurgersSPDEOn gluedWienerNaturalFiltration gluedWienerProcess
      stdWienerInfinitePi 0 1 (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) 0 0 σ_fun
      (fun t z ω ↦ V (t : ℝ) (z + Z t ω) + N t ω)) :
    let hW := isFilteredPreBrownianReal_gluedWienerProcess
    let μ₁ : ℝ≥0 → (ℕ → C(unitInterval, ℝ)) → ℝ := fun t ω ↦
      deriv (fun s ↦ V s (Z t ω)) (t : ℝ) + μZ t ω * deriv (V (t : ℝ)) (Z t ω) +
        (1 / 2) * σZ t ω ^ 2 * deriv (deriv (V (t : ℝ))) (Z t ω) + μN t ω
    let σ₁ : ℝ≥0 → (ℕ → C(unitInterval, ℝ)) → ℝ := fun t ω ↦
      σZ t ω * deriv (V (t : ℝ)) (Z t ω) + σN t ω
    let μ₂ : ℝ≥0 → (ℕ → C(unitInterval, ℝ)) → ℝ := fun s ω ↦
      deriv (deriv (deriv (V (s : ℝ)))) (Z s ω) + deriv (deriv (V (s : ℝ))) (Z s ω) +
        (V (s : ℝ) (Z s ω) + N s ω) * deriv (V (s : ℝ)) (Z s ω)
    IsItoProcess gluedWienerNaturalFiltration gluedWienerProcess stdWienerInfinitePi
      (fun (t : ℝ≥0) ω ↦ V (t : ℝ) (Z t ω) + N t ω) μ₁ σ₁ ∧
      IsStronglyPredictable gluedWienerNaturalFiltration μ₂ ∧
      (∀ᵐ ω ∂stdWienerInfinitePi, IntegrableOn (fun s ↦ μ₂ s ω) (Ioc 0 1) nnvolume) ∧
      LocallyBrownianIntegrable gluedWienerNaturalFiltration stdWienerInfinitePi
        (fun s (_ : ℕ → C(unitInterval, ℝ)) ↦ if s ∈ Ioc 0 1 then σ_fun (s : ℝ) else 0) ∧
      (∀ᵐ ω ∂stdWienerInfinitePi, ∀ t ∈ Icc (0 : ℝ≥0) 1,
        (V (t : ℝ) (Z t ω) + N t ω) - (V 0 (Z 0 ω) + N 0 ω) =
          (∫ s in (0 : ℝ)..(t : ℝ), μ₂ s.toNNReal ω) +
            hW.localItoIntegral
              (fun s _ ↦ if s ∈ Ioc 0 1 then σ_fun (s : ℝ) else 0) t ω) ∧
      (∀ᵐ ω ∂stdWienerInfinitePi, ContinuousOn (fun s : ℝ ↦ μ₂ s.toNNReal ω) (Icc 0 1)) := by
  intro hW μ₁ σ₁ μ₂
  obtain ⟨_, hVx_c, hVxx_c, hVxxx_c⟩ := contDiff_partials_three hV
  have h_ito : IsItoProcess gluedWienerNaturalFiltration gluedWienerProcess stdWienerInfinitePi
      (fun (t : ℝ≥0) ω ↦ V (t : ℝ) (Z t ω) + N t ω) μ₁ σ₁ := by
    refine isItoProcess_congr ((isItoProcess_comp_spaceTime (hV.of_le (by norm_num)) hZ).add hN)
      (by ext t ω; simp) (by ext t ω; simp [μ₁, Function.uncurry_apply_pair])
      (by ext t ω; simp [σ₁, Function.uncurry_apply_pair])
  rw [solvesAdditiveKdVBurgersSPDEOn_iff] at hsol; obtain ⟨hW', _, _, hz⟩ := hsol
  obtain ⟨_, _, _, hint2, hloc2, heq2⟩ := hz 0
  rw [show hW' = hW from Subsingleton.elim hW' hW] at heq2
  have hμ₂_eq (s : ℝ≥0) (ω : ℕ → C(unitInterval, ℝ)) :
      kdvBurgersSpatialOp (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) 0 0
        (fun y ↦ V (s : ℝ) (y + Z s ω) + N s ω) (s : ℝ) 0 = μ₂ s ω := by
    have hsp : (fun y ↦ V (s : ℝ) (y + Z s ω) + N s ω) =
        fun y ↦ 1 * (V (s : ℝ) (y + Z s ω) + N s ω) := by ext y; rw [one_mul]
    rw [hsp, kdvBurgersSpatialOp_apply, deriv_const_mul_shift_add_const,
      deriv2_const_mul_shift_add_const, deriv3_const_mul_shift_add_const]
    simp only [one_mul, zero_add, Pi.zero_apply, zero_mul, add_zero, μ₂]; ring
  have hμ₂_fn : Continuous (fun p : ℝ × ℝ × ℝ ↦
      deriv (deriv (deriv (V p.1))) p.2.1 + deriv (deriv (V p.1)) p.2.1 +
        (V p.1 p.2.1 + p.2.2) * deriv (V p.1) p.2.1) :=
    ((hVxxx_c.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).add
      (hVxx_c.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))).add
      ((((hV.continuous.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).add
        (continuous_snd.comp continuous_snd))).mul
        (hVx_c.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))))
  refine ⟨h_ito,
    (hμ₂_fn.measurable.comp
      ((NNReal.continuous_coe.measurable.comp
        gluedWienerNaturalFiltration.measurable_fst_predictable).prodMk
        (hZ.isStronglyPredictable_X.measurable.prodMk
          hN.isStronglyPredictable_X.measurable))).stronglyMeasurable,
    hint2.mono (fun ω hi ↦ hi.congr_fun (fun s _ ↦ hμ₂_eq s ω) measurableSet_Ioc),
    by simpa using hloc2, heq2.mono fun ω hω t ht ↦ ?_,
    (hZ.ae_continuous_X.and hN.ae_continuous_X).mono fun ω ⟨hZc, hNc⟩ ↦
      (hμ₂_fn.comp (continuous_id.prodMk ((hZc.comp continuous_real_toNNReal).prodMk
        (hNc.comp continuous_real_toNNReal)))).continuousOn.congr fun s hs ↦ by
        simp [μ₂, Real.coe_toNNReal s hs.1]⟩
  have h1 := hω t ht
  rw [← (intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le t.coe_nonneg] at hs
      rw [← hμ₂_eq s.toNNReal ω, Real.coe_toNNReal s hs.1] :
      (∫ s in (0 : ℝ)..(t : ℝ), kdvBurgersSpatialOp (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) 0 0
        (fun y ↦ V (s.toNNReal : ℝ) (y + Z s.toNNReal ω) + N s.toNNReal ω) s 0) =
        ∫ s in (0 : ℝ)..(t : ℝ), μ₂ s.toNNReal ω)]
  simpa only [zero_add, NNReal.coe_zero] using h1

private lemma not_solvesAdditive_paperEq328_of_deriv_ne_zero {V : ℝ → ℝ → ℝ}
    (hV : ContDiff ℝ 3 (Function.uncurry V)) (hd : deriv (V 0) 0 ≠ 0) :
    ¬ SolvesAdditiveKdVBurgersSPDEOn gluedWienerNaturalFiltration gluedWienerProcess
        stdWienerInfinitePi 0 1 (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) 0 0 (fun _ ↦ 1)
        (fun t z ω ↦ V (t : ℝ) (z + gluedWienerProcess t ω) + gluedWienerProcess t ω) := by
  intro hsol
  have hW := isFilteredPreBrownianReal_gluedWienerProcess; have hc := gluedWiener_ae_continuous
  have hW_ito := IsItoProcess.of_brownian hW hc gluedWiener_isStronglyPredictable
  obtain ⟨h_ito, hμ₂_pred, hint2, hloc2, heq2', _⟩ :=
    additive_shifted_spde_setup hV hW_ito hW_ito hsol
  have hσ₁_cont : ∀ᵐ ω ∂stdWienerInfinitePi, ContinuousOn (fun s : ℝ ↦
      (1 : ℝ≥0 → (ℕ → C(unitInterval, ℝ)) → ℝ) s.toNNReal ω *
        deriv (V (s.toNNReal : ℝ)) (gluedWienerProcess s.toNNReal ω) +
      (1 : ℝ≥0 → (ℕ → C(unitInterval, ℝ)) → ℝ) s.toNNReal ω) (Icc 0 1) :=
    hc.mono fun ω hWc ↦ by
      obtain ⟨_, hVx_c, _, _⟩ := contDiff_partials_three hV
      exact ((hVx_c.comp (continuous_id.prodMk (hWc.comp continuous_real_toNNReal))).add
        (continuous_const : Continuous fun _ : ℝ ↦ (1 : ℝ))).continuousOn.congr fun s hs ↦ by
          simp only [Real.coe_toNNReal s hs.1, Pi.one_apply, one_mul, Pi.add_apply,
            Function.comp_apply, id_eq]
  obtain ⟨ω, hω⟩ := (ae_diff_eq_of_ito_vs_decomp h_ito hμ₂_pred hint2 hloc2 hσ₁_cont
    (.of_forall fun _ ↦ continuousOn_const) heq2').exists
  have h0 := hω 0 ⟨le_rfl, zero_le_one⟩
  simp only [Real.toNNReal_zero, NNReal.coe_zero, Pi.one_apply, one_mul, gluedWienerProcess_zero]
    at h0
  exact hd (by linarith)

/-- Stochastic counterexample to Eq. (3.28) on `stdWienerInfinitePi` at `σ = 1`:
substituting `z + W_t` instead of the integrated velocity displacement inside either
`kdvBurgersPaperWave 1 1 1` or `kdvBurgersTravelingWave 1 1 1` fails
`SolvesAdditiveKdVBurgersSPDEOn` on `[0, 1]`. -/
theorem not_solvesAdditiveKdVBurgersSPDEOn_example2_paperEq328 :
    ¬ SolvesAdditiveKdVBurgersSPDEOn gluedWienerNaturalFiltration gluedWienerProcess
        stdWienerInfinitePi 0 1 (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) 0 0 (fun _ ↦ 1)
        (fun t z ω ↦ kdvBurgersPaperWave 1 1 1 (t : ℝ) (z + gluedWienerProcess t ω) +
          gluedWienerProcess t ω) ∧
    ¬ SolvesAdditiveKdVBurgersSPDEOn gluedWienerNaturalFiltration gluedWienerProcess
        stdWienerInfinitePi 0 1 (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) 0 0 (fun _ ↦ 1)
        (fun t z ω ↦ kdvBurgersTravelingWave 1 1 1 (t : ℝ) (z + gluedWienerProcess t ω) +
          gluedWienerProcess t ω) := by
  refine ⟨not_solvesAdditive_paperEq328_of_deriv_ne_zero (contDiff_kdvBurgersPaperWave 1 1 1) ?_,
    not_solvesAdditive_paperEq328_of_deriv_ne_zero (contDiff_kdvBurgersTravelingWave 1 1 1) ?_⟩
  · rw [kdvBurgersPaperWave_one_eval_zero.2.2.1]; norm_num
  · exact (deriv_kdvBurgersTravelingWave_one_pos 0 0).ne'

private lemma additive_negatedPosition_drift_ae_eq {V : ℝ → ℝ → ℝ}
    (hV : ContDiff ℝ 3 (Function.uncurry V))
    (hsol : SolvesAdditiveKdVBurgersSPDEOn gluedWienerNaturalFiltration gluedWienerProcess
      stdWienerInfinitePi 0 1 (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) 0 0 (fun _ ↦ 1)
      (fun t z ω ↦
        V (t : ℝ) (z - ∫ s in (0 : ℝ)..(t : ℝ), gluedWienerProcess s.toNNReal ω) +
          gluedWienerProcess t ω)) :
    ∀ᵐ ω ∂stdWienerInfinitePi, ∀ t ∈ Icc (0 : ℝ) 1,
      let Zt := -(∫ s in (0 : ℝ)..(t.toNNReal : ℝ), gluedWienerProcess s.toNNReal ω)
      deriv (fun r ↦ V r Zt) t.toNNReal -
          gluedWienerProcess t.toNNReal ω * deriv (V t.toNNReal) Zt =
        deriv (deriv (deriv (V t.toNNReal))) Zt + deriv (deriv (V t.toNNReal)) Zt +
          (V t.toNNReal Zt + gluedWienerProcess t.toNNReal ω) * deriv (V t.toNNReal) Zt := by
  have hW := isFilteredPreBrownianReal_gluedWienerProcess; have hc := gluedWiener_ae_continuous
  have hWp := gluedWiener_isStronglyPredictable
  obtain ⟨hVt_c, hVx_c, _, _⟩ := contDiff_partials_three hV
  let Z_neg : ℝ≥0 → (ℕ → C(unitInterval, ℝ)) → ℝ :=
    fun t ω ↦ -(∫ s in (0 : ℝ)..(t : ℝ), gluedWienerProcess s.toNNReal ω)
  have hZ_neg : IsItoProcess gluedWienerNaturalFiltration gluedWienerProcess stdWienerInfinitePi
      Z_neg (-gluedWienerProcess) 0 :=
    isItoProcess_congr (isItoProcess_smul (-1) (isItoProcess_intervalIntegral_of_pred hW hc hWp hc))
      (by ext t ω; simp [Z_neg]) (by ext t ω; simp) (by ext t ω; simp)
  have hW_ito := IsItoProcess.of_brownian hW hc hWp
  have hsol' : SolvesAdditiveKdVBurgersSPDEOn gluedWienerNaturalFiltration gluedWienerProcess
      stdWienerInfinitePi 0 1 (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) 0 0 (fun _ ↦ 1)
      (fun t z ω ↦ V (t : ℝ) (z + Z_neg t ω) + gluedWienerProcess t ω) := by
    convert hsol using 4 with t z ω
  obtain ⟨h_ito, _, hint2, hloc2, heq2', hμ₂_cont⟩ :=
    additive_shifted_spde_setup hV hZ_neg hW_ito hsol'
  have hμ₁_cont : ∀ᵐ ω ∂stdWienerInfinitePi, ContinuousOn (fun s : ℝ ↦
      deriv (fun r ↦ V r (Z_neg s.toNNReal ω)) (s.toNNReal : ℝ) +
        (-gluedWienerProcess) s.toNNReal ω * deriv (V (s.toNNReal : ℝ)) (Z_neg s.toNNReal ω) +
        (1 / 2) * ((0 : ℝ≥0 → (ℕ → C(unitInterval, ℝ)) → ℝ) s.toNNReal ω) ^ 2 *
          deriv (deriv (V (s.toNNReal : ℝ))) (Z_neg s.toNNReal ω) +
        (0 : ℝ≥0 → (ℕ → C(unitInterval, ℝ)) → ℝ) s.toNNReal ω) (Icc 0 1) :=
    (hZ_neg.ae_continuous_X.and hc).mono fun ω ⟨hZc, hWc⟩ ↦ by
      have hp : Continuous (fun s : ℝ ↦ (s, Z_neg s.toNNReal ω)) :=
        continuous_id.prodMk (hZc.comp continuous_real_toNNReal)
      exact ((hVt_c.comp hp).sub
        ((hWc.comp continuous_real_toNNReal).mul (hVx_c.comp hp))).continuousOn.congr fun s hs ↦ by
          simp [Real.coe_toNNReal s hs.1, sub_eq_add_neg]
  have hae := ae_drift_eq_of_ito_vs_decomp h_ito hint2 hloc2 (fun _ _ _ ↦ by simp)
    hμ₁_cont hμ₂_cont heq2'
  exact hae.mono fun ω hω t ht ↦ by
    have ht' := hω t ht
    simp only [Z_neg, Pi.zero_apply, Pi.neg_apply, zero_pow two_ne_zero, mul_zero, zero_mul,
      add_zero] at ht'
    simpa only [sub_eq_add_neg, neg_mul] using ht'

/-- Stochastic counterexample on `stdWienerInfinitePi` at `σ = 1` showing that pairing the
negated displacement `z - ∫_0^t W_s ds` with `+ W_t` fails `SolvesAdditiveKdVBurgersSPDEOn` on
`[0, 1]` for both `kdvBurgersTravelingWave 1 1 1` and `kdvBurgersPaperWave 1 1 1`. -/
theorem not_solvesAdditiveKdVBurgersSPDEOn_example2_negatedPosition :
    ¬ SolvesAdditiveKdVBurgersSPDEOn gluedWienerNaturalFiltration gluedWienerProcess
        stdWienerInfinitePi 0 1 (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) 0 0 (fun _ ↦ 1)
        (fun t z ω ↦
          kdvBurgersTravelingWave 1 1 1 (t : ℝ)
              (z - ∫ s in (0 : ℝ)..(t : ℝ), gluedWienerProcess s.toNNReal ω) +
            gluedWienerProcess t ω) ∧
    ¬ SolvesAdditiveKdVBurgersSPDEOn gluedWienerNaturalFiltration gluedWienerProcess
        stdWienerInfinitePi 0 1 (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) 0 0 (fun _ ↦ 1)
        (fun t z ω ↦
          kdvBurgersPaperWave 1 1 1 (t : ℝ)
              (z - ∫ s in (0 : ℝ)..(t : ℝ), gluedWienerProcess s.toNNReal ω) +
            gluedWienerProcess t ω) := by
  refine ⟨fun hsol ↦ ?_, fun hsol ↦ ?_⟩
  · have hae := additive_negatedPosition_drift_ae_eq (contDiff_kdvBurgersTravelingWave 1 1 1) hsol
    have hV := kdvBurgersTravelingWave_solvesDetKdVBurgers one_ne_zero one_ne_zero 1
    have hW_zero : gluedWienerProcess (1 / 2 : ℝ≥0) =ᵐ[stdWienerInfinitePi] 0 := by
      filter_upwards [hae] with ω hω
      have h12 := hω (1 / 2 : ℝ) ⟨by norm_num, by norm_num⟩
      have hhalf : ((1 / 2 : ℝ).toNNReal : ℝ≥0) = (1 / 2 : ℝ≥0) := by ext; simp
      dsimp only at h12; rw [hhalf] at h12
      simp only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] at h12
      have hpde := hV.pde (1 / 2 : ℝ)
        (-(∫ s in (0 : ℝ)..(1 / 2 : ℝ), gluedWienerProcess s.toNNReal ω))
      simp only [Pi.zero_apply, zero_mul, add_zero] at hpde h12
      have hprod : 2 * gluedWienerProcess (1 / 2) ω *
          deriv (kdvBurgersTravelingWave 1 1 1 (1 / 2))
            (-(∫ s in (0 : ℝ)..(1 / 2 : ℝ), gluedWienerProcess s.toNNReal ω)) = 0 := by
        linarith
      rcases mul_eq_zero.mp hprod with h2W | hd0
      · exact (mul_eq_zero.mp h2W).resolve_left (by norm_num)
      · exact absurd hd0 (deriv_kdvBurgersTravelingWave_one_pos _ _).ne'
    exact not_ae_eq_zero_of_isPreBrownianReal isFilteredPreBrownianReal_gluedWienerProcess
      (by norm_num : (0 : ℝ≥0) < 1 / 2) hW_zero
  · obtain ⟨ω, hω⟩ := (additive_negatedPosition_drift_ae_eq (contDiff_kdvBurgersPaperWave 1 1 1)
      hsol).exists
    have h0 := hω 0 ⟨le_rfl, zero_le_one⟩
    dsimp only at h0
    simp only [Real.toNNReal_zero, NNReal.coe_zero, intervalIntegral.integral_same, neg_zero,
      gluedWienerProcess_zero, zero_mul, sub_zero, add_zero] at h0
    obtain ⟨hv0, ht0, hx0, hxx0, hxxx0⟩ := kdvBurgersPaperWave_one_eval_zero
    rw [hv0, ht0, hx0, hxx0, hxxx0] at h0; norm_num at h0

private lemma additive_pow_negatedPosition_drift_ae_eq {V : ℝ → ℝ → ℝ}
    (hV : ContDiff ℝ 3 (Function.uncurry V)) {n : ℕ} (hn : 1 ≤ n)
    (hsol : SolvesAdditiveKdVBurgersSPDEOn gluedWienerNaturalFiltration gluedWienerProcess
      stdWienerInfinitePi 0 1 (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) 0 0 (fun t ↦ t ^ n)
      (fun t z ω ↦
        let Zt := z - (t : ℝ) * ((t : ℝ) ^ n * gluedWienerProcess t ω -
            ∫ s in (0 : ℝ)..(t : ℝ),
              (n : ℝ) * s ^ (n - 1) * gluedWienerProcess s.toNNReal ω) +
          (t : ℝ) ^ (n + 1) * gluedWienerProcess t ω -
          ∫ s in (0 : ℝ)..(t : ℝ),
            ((n + 1 : ℕ) : ℝ) * s ^ n * gluedWienerProcess s.toNNReal ω
        let dZt := (t : ℝ) ^ n * gluedWienerProcess t ω -
          ∫ s in (0 : ℝ)..(t : ℝ), (n : ℝ) * s ^ (n - 1) * gluedWienerProcess s.toNNReal ω
        V (t : ℝ) Zt + dZt)) :
    let I₁ : ℝ≥0 → (ℕ → C(unitInterval, ℝ)) → ℝ := fun t ω ↦
      ∫ s in (0 : ℝ)..(t : ℝ), (n : ℝ) * s ^ (n - 1) * gluedWienerProcess s.toNNReal ω
    let I₂ : ℝ≥0 → (ℕ → C(unitInterval, ℝ)) → ℝ := fun t ω ↦
      ∫ s in (0 : ℝ)..(t : ℝ), ((n + 1 : ℕ) : ℝ) * s ^ n * gluedWienerProcess s.toNNReal ω
    let N_ibp : ℝ≥0 → (ℕ → C(unitInterval, ℝ)) → ℝ := fun t ω ↦
      (t : ℝ) ^ n * gluedWienerProcess t ω - I₁ t ω
    let Z_neg : ℝ≥0 → (ℕ → C(unitInterval, ℝ)) → ℝ := fun t ω ↦
      (t : ℝ) * I₁ t ω - I₂ t ω
    (∀ᵐ ω ∂stdWienerInfinitePi, ∀ t ∈ Icc (0 : ℝ) 1,
      let Zt := Z_neg t.toNNReal ω
      let Nt := N_ibp t.toNNReal ω
      deriv (fun r ↦ V r Zt) t.toNNReal - Nt * deriv (V t.toNNReal) Zt =
        deriv (deriv (deriv (V t.toNNReal))) Zt + deriv (deriv (V t.toNNReal)) Zt +
          (V t.toNNReal Zt + Nt) * deriv (V t.toNNReal) Zt) ∧
      IsItoProcess gluedWienerNaturalFiltration gluedWienerProcess stdWienerInfinitePi
        N_ibp 0 (fun t _ ↦ (t : ℝ) ^ n) := by
  have hW := isFilteredPreBrownianReal_gluedWienerProcess; have hc := gluedWiener_ae_continuous
  have hWp := gluedWiener_isStronglyPredictable
  obtain ⟨hVt_c, hVx_c, _, _⟩ := contDiff_partials_three hV
  let I₁ : ℝ≥0 → (ℕ → C(unitInterval, ℝ)) → ℝ := fun t ω ↦
    ∫ s in (0 : ℝ)..(t : ℝ), (n : ℝ) * s ^ (n - 1) * gluedWienerProcess s.toNNReal ω
  let I₂ : ℝ≥0 → (ℕ → C(unitInterval, ℝ)) → ℝ := fun t ω ↦
    ∫ s in (0 : ℝ)..(t : ℝ), ((n + 1 : ℕ) : ℝ) * s ^ n * gluedWienerProcess s.toNNReal ω
  let N_ibp : ℝ≥0 → (ℕ → C(unitInterval, ℝ)) → ℝ := fun t ω ↦
    (t : ℝ) ^ n * gluedWienerProcess t ω - I₁ t ω
  let Z_neg : ℝ≥0 → (ℕ → C(unitInterval, ℝ)) → ℝ := fun t ω ↦
    (t : ℝ) * I₁ t ω - I₂ t ω
  have hI₁ := isItoProcess_integral_pow_mul_W hW hc hWp (n : ℝ) (n - 1)
  have hI₂ := isItoProcess_integral_pow_mul_W hW hc hWp ((n + 1 : ℕ) : ℝ) n
  have htI₁ : IsItoProcess gluedWienerNaturalFiltration gluedWienerProcess stdWienerInfinitePi
      (fun t ω ↦ (t : ℝ) * I₁ t ω)
      (fun t ω ↦ I₁ t ω + (n : ℝ) * (t : ℝ) ^ n * gluedWienerProcess t ω) 0 := by
    refine isItoProcess_congr (isItoProcess_det_mul contDiff_id hI₁) rfl ?_ (by ext t ω; simp)
    ext t ω
    have hp : (t : ℝ) * (t : ℝ) ^ (n - 1) = (t : ℝ) ^ n := by
      rw [← pow_succ', Nat.sub_add_cancel hn]
    have hpow : (t : ℝ) * ((n : ℝ) * (t : ℝ) ^ (n - 1) * gluedWienerProcess t ω) =
        (n : ℝ) * (t : ℝ) ^ n * gluedWienerProcess t ω := by
      linear_combination (n : ℝ) * gluedWienerProcess t ω * hp
    simp [I₁, hpow]
  have hZ_neg : IsItoProcess gluedWienerNaturalFiltration gluedWienerProcess stdWienerInfinitePi
      Z_neg (-N_ibp) 0 := by
    refine isItoProcess_congr (isItoProcess_sub htI₁ hI₂) rfl ?_ (by ext t ω; simp)
    ext t ω; simp only [Pi.neg_apply, N_ibp, Nat.cast_add, Nat.cast_one]; ring
  have hN_ibp : IsItoProcess gluedWienerNaturalFiltration gluedWienerProcess stdWienerInfinitePi
      N_ibp 0 (fun t _ ↦ (t : ℝ) ^ n) := by
    have hpow_W := isItoProcess_det_mul ((contDiff_id.pow n).of_le le_top)
      (IsItoProcess.of_brownian hW hc hWp)
    refine isItoProcess_congr (isItoProcess_sub hpow_W hI₁) rfl ?_ (by ext t ω; simp)
    ext t ω; simp [(hasDerivAt_pow n (t : ℝ)).deriv]
  have hsol' : SolvesAdditiveKdVBurgersSPDEOn gluedWienerNaturalFiltration gluedWienerProcess
      stdWienerInfinitePi 0 1 (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) 0 0 (fun t ↦ t ^ n)
      (fun t z ω ↦ V (t : ℝ) (z + Z_neg t ω) + N_ibp t ω) := by
    have heq_fn : (fun (t : ℝ≥0) z ω ↦ V (t : ℝ) (z + Z_neg t ω) + N_ibp t ω) =
        fun (t : ℝ≥0) z ω ↦
          let Zt := z - (t : ℝ) * ((t : ℝ) ^ n * gluedWienerProcess t ω - I₁ t ω) +
            (t : ℝ) ^ (n + 1) * gluedWienerProcess t ω - I₂ t ω
          V (t : ℝ) Zt + N_ibp t ω := by
      ext t z ω; dsimp only [Z_neg]; rw [show (t : ℝ) ^ (n + 1) = (t : ℝ) * (t : ℝ) ^ n by
        rw [pow_succ']]; ring_nf
    rw [heq_fn]; exact hsol
  obtain ⟨h_ito, _, hint2, hloc2, heq2', hμ₂_cont⟩ :=
    additive_shifted_spde_setup hV hZ_neg hN_ibp hsol'
  have hμ₁_cont : ∀ᵐ ω ∂stdWienerInfinitePi, ContinuousOn (fun s : ℝ ↦
      deriv (fun r ↦ V r (Z_neg s.toNNReal ω)) (s.toNNReal : ℝ) +
        (-N_ibp) s.toNNReal ω * deriv (V (s.toNNReal : ℝ)) (Z_neg s.toNNReal ω) +
        (1 / 2) * ((0 : ℝ≥0 → (ℕ → C(unitInterval, ℝ)) → ℝ) s.toNNReal ω) ^ 2 *
          deriv (deriv (V (s.toNNReal : ℝ))) (Z_neg s.toNNReal ω) +
        (0 : ℝ≥0 → (ℕ → C(unitInterval, ℝ)) → ℝ) s.toNNReal ω) (Icc 0 1) :=
    (hZ_neg.ae_continuous_X.and hN_ibp.ae_continuous_X).mono fun ω ⟨hZc, hNc⟩ ↦ by
      have hp : Continuous (fun s : ℝ ↦ (s, Z_neg s.toNNReal ω)) :=
        continuous_id.prodMk (hZc.comp continuous_real_toNNReal)
      exact ((hVt_c.comp hp).sub
        ((hNc.comp continuous_real_toNNReal).mul (hVx_c.comp hp))).continuousOn.congr fun s hs ↦ by
          simp [Real.coe_toNNReal s hs.1, sub_eq_add_neg]
  have hae := ae_drift_eq_of_ito_vs_decomp h_ito hint2 hloc2 (fun _ _ _ ↦ by simp)
    hμ₁_cont hμ₂_cont heq2'
  refine ⟨hae.mono fun ω hω t ht ↦ ?_, hN_ibp⟩
  have ht' := hω t ht
  simp only [Pi.zero_apply, Pi.neg_apply, zero_pow two_ne_zero, mul_zero, zero_mul,
    add_zero] at ht'
  simpa only [Z_neg, N_ibp, sub_eq_add_neg, neg_mul] using ht'

/-- Stochastic counterexample on `stdWienerInfinitePi` for `σ(t) = t^n` (`n ≥ 1`, including
`σ(t) = t` at `n = 1` and `σ(t) = t^2` at `n = 2`) showing that the printed negated-displacement
formula in `main.tex` lines 661–678 paired with `+ \dot{Z}_t` fails
`SolvesAdditiveKdVBurgersSPDEOn` on `[0, 1]` for both `kdvBurgersTravelingWave 1 1 1` and
`kdvBurgersPaperWave 1 1 1`. -/
theorem not_solvesAdditiveKdVBurgersSPDEOn_example2_pow_negatedPosition
    {n : ℕ} (hn : 1 ≤ n) :
    ¬ SolvesAdditiveKdVBurgersSPDEOn gluedWienerNaturalFiltration gluedWienerProcess
        stdWienerInfinitePi 0 1 (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) 0 0 (fun t ↦ t ^ n)
        (fun t z ω ↦
          let Zt := z - (t : ℝ) * ((t : ℝ) ^ n * gluedWienerProcess t ω -
              ∫ s in (0 : ℝ)..(t : ℝ),
                (n : ℝ) * s ^ (n - 1) * gluedWienerProcess s.toNNReal ω) +
            (t : ℝ) ^ (n + 1) * gluedWienerProcess t ω -
            ∫ s in (0 : ℝ)..(t : ℝ),
              ((n + 1 : ℕ) : ℝ) * s ^ n * gluedWienerProcess s.toNNReal ω
          let dZt := (t : ℝ) ^ n * gluedWienerProcess t ω -
            ∫ s in (0 : ℝ)..(t : ℝ), (n : ℝ) * s ^ (n - 1) * gluedWienerProcess s.toNNReal ω
          kdvBurgersTravelingWave 1 1 1 (t : ℝ) Zt + dZt) ∧
    ¬ SolvesAdditiveKdVBurgersSPDEOn gluedWienerNaturalFiltration gluedWienerProcess
        stdWienerInfinitePi 0 1 (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) 0 0 (fun t ↦ t ^ n)
        (fun t z ω ↦
          let Zt := z - (t : ℝ) * ((t : ℝ) ^ n * gluedWienerProcess t ω -
              ∫ s in (0 : ℝ)..(t : ℝ),
                (n : ℝ) * s ^ (n - 1) * gluedWienerProcess s.toNNReal ω) +
            (t : ℝ) ^ (n + 1) * gluedWienerProcess t ω -
            ∫ s in (0 : ℝ)..(t : ℝ),
              ((n + 1 : ℕ) : ℝ) * s ^ n * gluedWienerProcess s.toNNReal ω
          let dZt := (t : ℝ) ^ n * gluedWienerProcess t ω -
            ∫ s in (0 : ℝ)..(t : ℝ), (n : ℝ) * s ^ (n - 1) * gluedWienerProcess s.toNNReal ω
          kdvBurgersPaperWave 1 1 1 (t : ℝ) Zt + dZt) := by
  refine ⟨fun hsol ↦ ?_, fun hsol ↦ ?_⟩
  · obtain ⟨hae, hN_ibp⟩ := additive_pow_negatedPosition_drift_ae_eq
      (contDiff_kdvBurgersTravelingWave 1 1 1) hn hsol
    have hV := kdvBurgersTravelingWave_solvesDetKdVBurgers one_ne_zero one_ne_zero 1
    let I₁ : ℝ≥0 → (ℕ → C(unitInterval, ℝ)) → ℝ := fun t ω ↦
      ∫ s in (0 : ℝ)..(t : ℝ), (n : ℝ) * s ^ (n - 1) * gluedWienerProcess s.toNNReal ω
    let I₂ : ℝ≥0 → (ℕ → C(unitInterval, ℝ)) → ℝ := fun t ω ↦
      ∫ s in (0 : ℝ)..(t : ℝ), ((n + 1 : ℕ) : ℝ) * s ^ n * gluedWienerProcess s.toNNReal ω
    let N_ibp : ℝ≥0 → (ℕ → C(unitInterval, ℝ)) → ℝ := fun t ω ↦
      (t : ℝ) ^ n * gluedWienerProcess t ω - I₁ t ω
    let z0 : ℝ≥0 → (ℕ → C(unitInterval, ℝ)) → ℝ := 0
    have hN_zero : ∀ᵐ ω ∂stdWienerInfinitePi, ∀ t ∈ Icc (0 : ℝ≥0) 1,
        N_ibp t ω - N_ibp 0 ω = (∫ s in (0 : ℝ)..(t : ℝ), z0 s.toNNReal ω) +
          isFilteredPreBrownianReal_gluedWienerProcess.localItoIntegral
            (fun s ω' ↦ if s ∈ Ioc 0 1 then z0 s ω' else 0) t ω := by
      have hloc0 := isFilteredPreBrownianReal_gluedWienerProcess.localItoIntegral_zero_indist
        gluedWiener_ae_continuous
      filter_upwards [hae, hloc0] with ω hω h0loc t ht
      have ht' := hω (t : ℝ) ⟨NNReal.coe_nonneg t, NNReal.coe_le_coe.mpr ht.2⟩
      simp only [Real.toNNReal_coe] at ht'
      have hpde_t := hV.pde (t : ℝ) ((t : ℝ) * I₁ t ω - I₂ t ω)
      simp only [Pi.zero_apply, zero_mul, add_zero] at hpde_t ht'
      have hNt : N_ibp t ω = 0 := by
        have hprod : 2 * N_ibp t ω *
            deriv (kdvBurgersTravelingWave 1 1 1 (t : ℝ)) ((t : ℝ) * I₁ t ω - I₂ t ω) = 0 := by
          linarith
        rcases mul_eq_zero.mp hprod with h2N | hd0
        · exact (mul_eq_zero.mp h2N).resolve_left (by norm_num)
        · exact absurd hd0 (deriv_kdvBurgersTravelingWave_one_pos _ _).ne'
      have hN0 : N_ibp 0 ω = 0 := by
        simp [N_ibp, I₁, zero_pow (by omega : n ≠ 0)]
      have hloc_t : isFilteredPreBrownianReal_gluedWienerProcess.localItoIntegral
          (fun s ω' ↦ if s ∈ Ioc 0 1 then z0 s ω' else 0) t ω = 0 := by
        convert h0loc t using 2; ext s _; simp only [z0, Pi.zero_apply]; split_ifs <;> rfl
      rw [hNt, hN0, hloc_t]; simp [z0]
    have hσ₁_cont : ∀ᵐ ω ∂stdWienerInfinitePi,
        ContinuousOn (fun s : ℝ ↦ (s.toNNReal : ℝ) ^ n) (Icc 0 1) :=
      .of_forall fun _ ↦
        ((continuous_pow n).comp (NNReal.continuous_coe.comp continuous_real_toNNReal)).continuousOn
    have h0_ite : (fun s ω' ↦ if s ∈ Ioc (0 : ℝ≥0) 1 then z0 s ω' else 0) = 0 := by
      ext s _; simp only [z0, Pi.zero_apply]; split_ifs <;> rfl
    have hloc2 : LocallyBrownianIntegrable gluedWienerNaturalFiltration stdWienerInfinitePi
        (fun s ω' ↦ if s ∈ Ioc 0 1 then z0 s ω' else 0) := by
      rw [h0_ite]
      exact (locallyBrownianIntegrable_const_iff (P := stdWienerInfinitePi)).mpr
        stronglyMeasurable_const
    obtain ⟨ω, hω⟩ := (ae_diff_eq_of_ito_vs_decomp (μ₂ := z0) (σ₂ := z0) hN_ibp
      hN_ibp.stronglyPredictable_drift
      (.of_forall fun _ ↦ integrableOn_zero) hloc2 hσ₁_cont
      (.of_forall fun _ ↦ continuousOn_const) hN_zero).exists
    have h1 := hω 1 ⟨zero_le_one, le_rfl⟩
    simp [z0] at h1
  · obtain ⟨hae, _⟩ := additive_pow_negatedPosition_drift_ae_eq
      (contDiff_kdvBurgersPaperWave 1 1 1) hn hsol
    obtain ⟨ω, hω⟩ := hae.exists
    have h0 := hω 0 ⟨le_rfl, zero_le_one⟩
    dsimp only at h0
    simp only [Real.toNNReal_zero, NNReal.coe_zero, intervalIntegral.integral_same, mul_zero,
      sub_zero, zero_pow (by omega : n ≠ 0), zero_mul, add_zero] at h0
    obtain ⟨hv0, ht0, hx0, hxx0, hxxx0⟩ := kdvBurgersPaperWave_one_eval_zero
    rw [hv0, ht0, hx0, hxx0, hxxx0] at h0; norm_num at h0

end Example2

end Papers.arxiv_2403_19959

end
end
