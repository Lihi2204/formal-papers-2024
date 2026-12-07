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

public import Papers.arxiv_2403_19959.Defs
public import Papers.arxiv_2403_19959.GaussianSDE
public import Papers.arxiv_2403_19959.TravelingWaves

import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Localization
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2403_19959.ItoChainRule
import Papers.arxiv_2403_19959.SpaceTimeIto

/-!
# Additive-Noise Stochastic KdV–Burgers Reduction

This module formalizes the additive-noise variable-coefficient stochastic KdV–Burgers reduction via
second-order Langevin SDEs on canonical `ProbabilityTheory.IsItoProcess` and
`TauCeti.Probability.IsFilteredPreBrownianReal` carriers:

1. **Exponential damping and scaled Burgers coefficient** (`dampingFactor`,
   `scaledBurgersCoeff`): regularity, derivative `R'(t) = γ(t) R(t)`, strict positivity, and
   nonvanishing of `R(t) = exp(∫_{t₀}^t γ(s) ds)` and `B(t) = β(t) R(t)`.
2. **Second-order Langevin reduction** (`isItoProcess_langevinVelocity_zero`,
   `itoProcess_comp_detKdVBurgers_position`, `isItoProcess_langevinVelocity_div`,
   `isItoProcess_langevinVelocity_div_continuous`, `additiveKdVBurgers_L_isItoProcess`,
   `additiveKdVBurgers_of_detKdVBurgers_itoProcess`,
   `additiveKdVBurgers_of_langevinSystem_itoProcess`): global reduction showing that
   `u(t, z) = R(t) (V(t, Z_t(z)) + N_t / B(t))` solves the additive-noise KdV–Burgers SPDE,
   including the direct continuous-`β` velocity quotient step avoiding `C¹` regularity on `β`.
3. **Exact global and interval solutions** (`additiveKdVBurgers_solution_zero`,
   `additiveKdVBurgers_solution_on_Icc`, `additiveKdVBurgers_solution_on_Icc_continuous`,
   `additiveKdVBurgers_langevinPosition_ae_eq_on_Icc`): exact solutions starting at `t₀ = 0` and on
   compact intervals `[t₀, T]` (`t₀ ≤ T`), together with the almost-everywhere bridge to the
   stochastic-Fubini `langevinPosition` representation.
4. **Initial-time-shift discrepancy check** (`expBurgersWave_initial_time_shift_ne`,
   `additiveKdVBurgers_initial_time_shift_discrepancy`): concrete verification on `[1, 2]` with
   `expBurgersWave` illustrating that initial data for `[t₀, T]` with `Z_{t₀} = z` is prescribed at
   `t = t₀` rather than `t = 0`.

## Main declarations

* `Papers.arxiv_2403_19959.dampingFactor`
* `Papers.arxiv_2403_19959.scaledBurgersCoeff`
* `Papers.arxiv_2403_19959.isItoProcess_langevinVelocity_zero`
* `Papers.arxiv_2403_19959.itoProcess_comp_detKdVBurgers_position`
* `Papers.arxiv_2403_19959.isItoProcess_langevinVelocity_div`
* `Papers.arxiv_2403_19959.isItoProcess_langevinVelocity_div_continuous`
* `Papers.arxiv_2403_19959.additiveKdVBurgers_L_isItoProcess`
* `Papers.arxiv_2403_19959.additiveKdVBurgers_of_detKdVBurgers_itoProcess`
* `Papers.arxiv_2403_19959.additiveKdVBurgers_of_langevinSystem_itoProcess`
* `Papers.arxiv_2403_19959.additiveKdVBurgers_solution_zero`
* `Papers.arxiv_2403_19959.additiveKdVBurgers_solution_on_Icc`
* `Papers.arxiv_2403_19959.additiveKdVBurgers_solution_on_Icc_continuous`
* `Papers.arxiv_2403_19959.additiveKdVBurgers_langevinPosition_ae_eq_on_Icc`
* `Papers.arxiv_2403_19959.expBurgersWave_initial_time_shift_ne`
* `Papers.arxiv_2403_19959.additiveKdVBurgers_initial_time_shift_discrepancy`

## Source correspondence

* `main.tex` (`arXiv:2403.19959v1`, Sections 1 and 3):
  Eq. (1.2) (lines 130–136), Lemma 3 part (2) (Eq. (3.3), Eq. (3.4), lines 332–352), and proof
  steps Eqs. (3.6), (3.7), and (3.10) (lines 383–464).

## Formalization Notes

* Initial-time notation on `[t₀, T]` in Eq. (1.2) (line 135) and Eq. (3.3) (line 340)
  writes `u(0, z) = \phi(z)` and `V(0, x) = \phi(x)` while solving on `[t₀, T]` with `Z_{t₀} = z`
  and `R(t₀) = 1`; the consistent initial condition at `t = t₀` is `V(t₀, x) = \phi(x)`
  (witnessed by `expBurgersWave_initial_time_shift_ne` and
  `additiveKdVBurgers_initial_time_shift_discrepancy`).
-/

public section

noncomputable section

namespace Papers.arxiv_2403_19959

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

/-! ### 1. Exponential Damping Factor and Scaled Burgers Coefficient -/

section DampingFactor

/-- Exponential damping factor `R(t) = exp(∫_{t₀}^t γ(s) ds)`. -/
@[nolint defsWithUnderscore]
def dampingFactor (γ : ℝ → ℝ) (t₀ t : ℝ) : ℝ :=
  Real.exp (∫ s in t₀..t, γ s)

/-- Unapplied definitional characterization of `dampingFactor`. -/
theorem dampingFactor_def (γ : ℝ → ℝ) (t₀ : ℝ) :
    dampingFactor γ t₀ = fun t ↦ Real.exp (∫ s in t₀..t, γ s) := by rfl

/-- Pointwise evaluation of `dampingFactor`. -/
theorem dampingFactor_apply (γ : ℝ → ℝ) (t₀ t : ℝ) :
    dampingFactor γ t₀ t = Real.exp (∫ s in t₀..t, γ s) := by rfl

/-- At `t = t₀`, `dampingFactor` equals `1`. -/
@[simp]
theorem dampingFactor_self (γ : ℝ → ℝ) (t₀ : ℝ) : dampingFactor γ t₀ t₀ = 1 := by
  simp [dampingFactor_apply]

/-- Strict positivity of `dampingFactor` everywhere. -/
theorem dampingFactor_pos (γ : ℝ → ℝ) (t₀ t : ℝ) : 0 < dampingFactor γ t₀ t :=
  Real.exp_pos _

/-- Nonvanishing of `dampingFactor` everywhere. -/
theorem dampingFactor_ne_zero (γ : ℝ → ℝ) (t₀ t : ℝ) : dampingFactor γ t₀ t ≠ 0 :=
  (dampingFactor_pos γ t₀ t).ne'

/-- Derivative `R'(t) = γ(t) * R(t)` of `dampingFactor` when `γ` is continuous. -/
theorem hasDerivAt_dampingFactor {γ : ℝ → ℝ} (hγ : Continuous γ) (t₀ t : ℝ) :
    HasDerivAt (dampingFactor γ t₀) (γ t * dampingFactor γ t₀ t) t := by
  have hprim : HasDerivAt (fun u ↦ ∫ s in t₀..u, γ s) (γ t) t :=
    intervalIntegral.integral_hasDerivAt_right (hγ.intervalIntegrable t₀ t)
      (hγ.stronglyMeasurableAtFilter volume (𝓝 t)) hγ.continuousAt
  exact (hprim.exp).congr_deriv (by rw [dampingFactor_apply, mul_comm])

/-- Pointwise `deriv` identity for `dampingFactor` when `γ` is continuous. -/
theorem deriv_dampingFactor {γ : ℝ → ℝ} (hγ : Continuous γ) (t₀ t : ℝ) :
    deriv (dampingFactor γ t₀) t = γ t * dampingFactor γ t₀ t :=
  (hasDerivAt_dampingFactor hγ t₀ t).deriv

/-- `C¹` regularity of `dampingFactor` when `γ` is continuous. -/
theorem contDiff_dampingFactor {γ : ℝ → ℝ} (hγ : Continuous γ) (t₀ : ℝ) :
    ContDiff ℝ 1 (dampingFactor γ t₀) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_dampingFactor hγ t₀ t).differentiableAt, ?_⟩
  have hR_c : Continuous (dampingFactor γ t₀) :=
    Real.continuous_exp.comp (intervalIntegral.continuous_primitive
      (fun a b ↦ hγ.intervalIntegrable a b) t₀)
  exact (hγ.mul hR_c).congr fun t ↦ (deriv_dampingFactor hγ t₀ t).symm

/-- Scaled Burgers coefficient `B(t) = β(t) * R(t)` with `R(t) = dampingFactor γ t₀ t`. -/
@[nolint defsWithUnderscore]
def scaledBurgersCoeff (β γ : ℝ → ℝ) (t₀ t : ℝ) : ℝ :=
  β t * dampingFactor γ t₀ t

/-- Unapplied definitional characterization of `scaledBurgersCoeff`. -/
theorem scaledBurgersCoeff_def (β γ : ℝ → ℝ) (t₀ : ℝ) :
    scaledBurgersCoeff β γ t₀ = fun t ↦ β t * dampingFactor γ t₀ t := by rfl

/-- Pointwise evaluation of `scaledBurgersCoeff`. -/
theorem scaledBurgersCoeff_apply (β γ : ℝ → ℝ) (t₀ t : ℝ) :
    scaledBurgersCoeff β γ t₀ t = β t * dampingFactor γ t₀ t := by rfl

/-- At `t = t₀`, `scaledBurgersCoeff` equals `β t₀`. -/
@[simp]
theorem scaledBurgersCoeff_self (β γ : ℝ → ℝ) (t₀ : ℝ) :
    scaledBurgersCoeff β γ t₀ t₀ = β t₀ := by
  simp [scaledBurgersCoeff_apply]

/-- Strict positivity of `scaledBurgersCoeff` whenever `0 < β t`. -/
theorem scaledBurgersCoeff_pos {β : ℝ → ℝ} (γ : ℝ → ℝ) {t₀ t : ℝ} (hβ : 0 < β t) :
    0 < scaledBurgersCoeff β γ t₀ t :=
  mul_pos hβ (dampingFactor_pos γ t₀ t)

/-- Nonvanishing of `scaledBurgersCoeff` whenever `β t ≠ 0`. -/
theorem scaledBurgersCoeff_ne_zero {β : ℝ → ℝ} (γ : ℝ → ℝ) {t₀ t : ℝ} (hβ : β t ≠ 0) :
    scaledBurgersCoeff β γ t₀ t ≠ 0 :=
  mul_ne_zero hβ (dampingFactor_ne_zero γ t₀ t)

private lemma continuous_scaledBurgersCoeff_nnreal {β γ : ℝ → ℝ} (hβ : Continuous β)
    (hγ : Continuous γ) (t₀ : ℝ) :
    Continuous (fun t : ℝ≥0 ↦ scaledBurgersCoeff β γ t₀ (t : ℝ)) :=
  (hβ.comp NNReal.continuous_coe).mul
    ((contDiff_dampingFactor hγ t₀).continuous.comp NNReal.continuous_coe)

private lemma continuous_langevinKernel_nnreal {γ σ : ℝ → ℝ} (hγ : Continuous γ)
    (hσ : Continuous σ) (t₀ : ℝ) :
    Continuous (fun t : ℝ≥0 ↦ σ (t : ℝ) / dampingFactor γ t₀ (t : ℝ)) :=
  (hσ.comp NNReal.continuous_coe).div
    ((contDiff_dampingFactor hγ t₀).continuous.comp NNReal.continuous_coe)
    fun t ↦ dampingFactor_ne_zero γ t₀ (t : ℝ)

end DampingFactor

/-! ### 2. Second-Order Langevin Itô Steps and Additive-Noise SPDE Reduction -/

section AdditiveReduction

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}

/-- First-order Itô SDE characterization of the second-order Langevin velocity process
`N_t = B(t) ∫_0^t K(r) dW_r` for `C¹` nonvanishing `B` and continuous `K`, satisfying
`dN_t = (B'(t) / B(t)) N_t dt + B(t) K(t) dW_t`. -/
theorem isItoProcess_langevinVelocity_zero (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {B : ℝ → ℝ} (hB_cd : ContDiff ℝ 1 B)
    (hB_ne : ∀ t : ℝ, B t ≠ 0) {K : ℝ≥0 → ℝ} (hK : Continuous K) :
    IsItoProcess ℱ W P (langevinVelocity hW (fun t ↦ B (t : ℝ)) K 0)
      (fun t ω ↦ (deriv B (t : ℝ) / B (t : ℝ)) *
        langevinVelocity hW (fun s ↦ B (s : ℝ)) K 0 t ω)
      (fun t _ ↦ B (t : ℝ) * K t) := by
  refine isItoProcess_congr
    (isItoProcess_det_mul hB_cd
      (isItoProcess_deterministicItoIntegral_zero hW hc hK.measurable
        (locallyBounded_of_continuous hK)))
    ?_ ?_ rfl
  · ext t ω; rw [langevinVelocity_apply]
  · ext t ω; simp only [Pi.zero_apply, mul_zero, add_zero, langevinVelocity_apply]
    have hne : B (t : ℝ) ≠ 0 := hB_ne (t : ℝ)
    field_simp [hne]

/-- Space-time chain-rule step for `V(t, Z_t(z))` when `Z_t(z) = z + Z̃_t` with `dZ̃_t = N_t dt`
and `V` solves the auxiliary deterministic KdV–Burgers equation with Burgers coefficient `B`. -/
theorem itoProcess_comp_detKdVBurgers_position {δ μ B α : ℝ → ℝ}
    {Z_tilde N : ℝ≥0 → Ω → ℝ} (hZ_tilde : IsItoProcess ℱ W P Z_tilde N 0)
    {Z : ℝ → ℝ≥0 → Ω → ℝ} (hZ : ∀ z t ω, Z z t ω = z + Z_tilde t ω)
    {V : ℝ → ℝ → ℝ} (hV : SolvesDetKdVBurgers δ μ B α 0 V) (z : ℝ) :
    IsItoProcess ℱ W P (fun t ω ↦ V (t : ℝ) (Z z t ω))
      (fun t ω ↦
        δ (t : ℝ) * deriv (deriv (deriv (V (t : ℝ)))) (Z z t ω) +
        μ (t : ℝ) * deriv (deriv (V (t : ℝ))) (Z z t ω) +
        B (t : ℝ) * V (t : ℝ) (Z z t ω) * deriv (V (t : ℝ)) (Z z t ω) +
        α (t : ℝ) * deriv (V (t : ℝ)) (Z z t ω) +
        deriv (V (t : ℝ)) (Z z t ω) * N t ω) 0 := by
  have hZz : IsItoProcess ℱ W P (fun t ω ↦ Z z t ω) N 0 := by
    have hadd := (IsItoProcess.const hZ_tilde.isFilteredPreBrownian hZ_tilde.ae_continuous_W
      (stronglyMeasurable_const (b := z))).add hZ_tilde
    exact isItoProcess_congr hadd (by ext t ω; simp [hZ])
      (by ext t ω; simp) (by ext t ω; simp)
  refine isItoProcess_congr (isItoProcess_comp_spaceTime hV.contDiff_uncurry hZz) rfl ?_ ?_
  · ext t ω; simp only [Function.uncurry_apply_pair, Pi.zero_apply]
    rw [hV.pde (t : ℝ) (Z z t ω)]; simp only [Pi.zero_apply]; ring
  · ext t ω; simp

/-- Quotient Itô step `d(N_t / B(t)) = (σ(t) / R(t)) dW_t` via deterministic `C¹` multiplication
for any first-order Langevin Itô velocity process `N` with `C¹` nonvanishing coefficient `B`. -/
theorem isItoProcess_langevinVelocity_div {B σ R : ℝ → ℝ}
    (hB_cd : ContDiff ℝ 1 B) (hB_ne : ∀ t : ℝ, B t ≠ 0) {N : ℝ≥0 → Ω → ℝ}
    (hN : IsItoProcess ℱ W P N (fun t ω ↦ (deriv B (t : ℝ) / B (t : ℝ)) * N t ω)
      (fun t _ ↦ B (t : ℝ) * σ (t : ℝ) / R (t : ℝ))) :
    IsItoProcess ℱ W P (fun t ω ↦ N t ω / B (t : ℝ)) 0
      (fun t _ ↦ σ (t : ℝ) / R (t : ℝ)) := by
  have hinv_cd : ContDiff ℝ 1 (fun t : ℝ ↦ 1 / B t) := contDiff_const.div hB_cd hB_ne
  have hinv_deriv (t : ℝ) : deriv (fun s : ℝ ↦ 1 / B s) t = -deriv B t / (B t) ^ 2 := by
    have hd := ((hasDerivAt_const t (1 : ℝ)).div
      ((hB_cd.differentiable one_ne_zero t).hasDerivAt) (hB_ne t))
    exact hd.deriv.trans (by ring)
  refine isItoProcess_congr (isItoProcess_det_mul hinv_cd hN) ?_ ?_ ?_
  · ext t ω; ring
  · ext t ω; simp only [Pi.zero_apply, hinv_deriv (t : ℝ)]
    have hne : B (t : ℝ) ≠ 0 := hB_ne (t : ℝ)
    field_simp [hne]; ring
  · ext t ω; have hne : B (t : ℝ) ≠ 0 := hB_ne (t : ℝ)
    field_simp [hne]

/-- Direct quotient Itô step `d(\dot{Z}_t / B(t)) = K(t) dW_t` for `langevinVelocity` when `B`
is merely nonvanishing (`B t ≠ 0`) and `K` is continuous, without requiring `B` to be `C¹`. -/
theorem isItoProcess_langevinVelocity_div_continuous (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {B K : ℝ≥0 → ℝ} (hB_ne : ∀ t : ℝ≥0, B t ≠ 0) (hK : Continuous K) :
    IsItoProcess ℱ W P (fun t ω ↦ langevinVelocity hW B K 0 t ω / B t) 0 (fun t _ ↦ K t) := by
  refine isItoProcess_congr
    (isItoProcess_deterministicItoIntegral_zero hW hc hK.measurable
      (locallyBounded_of_continuous hK)) ?_ rfl rfl
  ext t ω; rw [langevinVelocity_apply, mul_div_cancel_left₀ _ (hB_ne t)]

private lemma kdvBurgersSpatialOp_damping_scale {δ μ β α γ : ℝ → ℝ} {V : ℝ → ℝ → ℝ}
    {t z ξ R dR c N_val B_val : ℝ}
    (hV_pde : deriv (fun s ↦ V s (z + ξ)) t =
      δ t * deriv (deriv (deriv (V t))) (z + ξ) +
      μ t * deriv (deriv (V t)) (z + ξ) +
      B_val * V t (z + ξ) * deriv (V t) (z + ξ) +
      α t * deriv (V t) (z + ξ))
    (hdR : dR = γ t * R) (hB : B_val = β t * R) (hN : N_val = B_val * c) :
    kdvBurgersSpatialOp δ μ β α γ (fun y ↦ R * (V t (y + ξ) + c)) t z =
      dR * (V t (z + ξ) + c) +
        R * (deriv (fun s ↦ V s (z + ξ)) t + N_val * deriv (V t) (z + ξ)) := by
  rw [kdvBurgersSpatialOp_apply,
    deriv_const_mul_shift_add_const (V t) R ξ c z,
    deriv2_const_mul_shift_add_const (V t) R ξ c z,
    deriv3_const_mul_shift_add_const (V t) R ξ c z,
    hV_pde, hdR, hN, hB]
  ring

private lemma contDiff_shift_scaled {V : ℝ → ℝ → ℝ} {t : ℝ} (hV : ContDiff ℝ 3 (V t))
    {Z : ℝ → ℝ} {Z₀ : ℝ} (hZ : ∀ y, Z y = y + Z₀) (R c : ℝ) :
    ContDiff ℝ 3 (fun y ↦ R * (V t (Z y) + c)) := by
  have hsp : (fun y ↦ R * (V t (Z y) + c)) = fun y ↦ R * (V t (y + Z₀) + c) :=
    funext fun y ↦ by rw [hZ]
  rw [hsp]; exact contDiff_const_mul_shift_add_const hV R Z₀ c

/-- Drift-cancellation Itô step for `L(t, z) = V(t, Z_t(z)) + N_t / B(t)`: the advection term
`N_t ∂_z L` and Burgers shift term `-(N_t / B) B ∂_z L` cancel identically, yielding the
auxiliary additive-noise KdV–Burgers Itô process equation for `L`. -/
theorem additiveKdVBurgers_L_isItoProcess {δ μ B α σ R : ℝ → ℝ}
    {Z_tilde N : ℝ≥0 → Ω → ℝ} (hZ_tilde : IsItoProcess ℱ W P Z_tilde N 0)
    {Z : ℝ → ℝ≥0 → Ω → ℝ} (hZ : ∀ z t ω, Z z t ω = z + Z_tilde t ω)
    (hB_ne : ∀ t : ℝ, B t ≠ 0)
    (hN_div : IsItoProcess ℱ W P (fun t ω ↦ N t ω / B (t : ℝ)) 0
      (fun t _ ↦ σ (t : ℝ) / R (t : ℝ)))
    {V : ℝ → ℝ → ℝ} (hV : SolvesDetKdVBurgers δ μ B α 0 V) :
    let L : ℝ≥0 → ℝ → Ω → ℝ := fun t z ω ↦ V (t : ℝ) (Z z t ω) + N t ω / B (t : ℝ)
    (∀ᵐ ω ∂P, ∀ t : ℝ≥0, ContDiff ℝ 3 (fun z ↦ L t z ω)) ∧
      ∀ z : ℝ, IsItoProcess ℱ W P (fun t ω ↦ L t z ω)
        (fun t ω ↦
          δ (t : ℝ) * deriv (deriv (deriv (fun y ↦ L t y ω))) z +
          μ (t : ℝ) * deriv (deriv (fun y ↦ L t y ω)) z +
          B (t : ℝ) * L t z ω * deriv (fun y ↦ L t y ω) z +
          α (t : ℝ) * deriv (fun y ↦ L t y ω) z)
        (fun t _ ↦ σ (t : ℝ) / R (t : ℝ)) := by
  dsimp only
  refine ⟨.of_forall fun ω t ↦ ?_, fun z ↦ ?_⟩
  · have h1 := contDiff_shift_scaled (hV.contDiff_space (t : ℝ)) (fun y ↦ hZ y t ω) 1
      (N t ω / B (t : ℝ))
    simpa only [one_mul] using h1
  · refine isItoProcess_congr
      ((itoProcess_comp_detKdVBurgers_position hZ_tilde hZ hV z).add hN_div) rfl ?_ ?_
    · ext t ω
      have hsp : (fun y ↦ V (t : ℝ) (Z y t ω) + N t ω / B (t : ℝ)) =
          fun y ↦ 1 * (V (t : ℝ) (y + Z_tilde t ω) + N t ω / B (t : ℝ)) :=
        funext fun y ↦ by rw [hZ, one_mul]
      rw [hsp, deriv_const_mul_shift_add_const (V (t : ℝ)) 1 (Z_tilde t ω) (N t ω / B (t : ℝ)) z,
        deriv2_const_mul_shift_add_const (V (t : ℝ)) 1 (Z_tilde t ω) (N t ω / B (t : ℝ)) z,
        deriv3_const_mul_shift_add_const (V (t : ℝ)) 1 (Z_tilde t ω) (N t ω / B (t : ℝ)) z]
      simp only [one_mul, Pi.add_apply, Pi.zero_apply, add_zero]
      have hB : B (t : ℝ) ≠ 0 := hB_ne (t : ℝ)
      rw [hZ z t ω]; field_simp [hB]; ring
    · ext t ω; simp

/-- Multiplicative damping step: `u(t, z) = R(t) * (V(t, Z_t(z)) + N_t / B(t))` solves the
additive-noise stochastic KdV–Burgers equation globally on `ℝ≥0` via `isItoProcess_det_mul`. -/
theorem additiveKdVBurgers_of_detKdVBurgers_itoProcess (t₀ : ℝ)
    {δ μ β α γ σ : ℝ → ℝ} (hγ : Continuous γ) (hβ_ne : ∀ t : ℝ, β t ≠ 0)
    {Z_tilde N : ℝ≥0 → Ω → ℝ} (hZ_tilde : IsItoProcess ℱ W P Z_tilde N 0)
    {Z : ℝ → ℝ≥0 → Ω → ℝ} (hZ : ∀ z t ω, Z z t ω = z + Z_tilde t ω)
    (hN_div : IsItoProcess ℱ W P (fun t ω ↦ N t ω / scaledBurgersCoeff β γ t₀ (t : ℝ)) 0
      (fun t _ ↦ σ (t : ℝ) / dampingFactor γ t₀ (t : ℝ)))
    {V : ℝ → ℝ → ℝ} (hV : SolvesDetKdVBurgers δ μ (scaledBurgersCoeff β γ t₀) α 0 V) :
    SolvesAdditiveKdVBurgersSPDE ℱ W P δ μ β α γ σ
      (fun t z ω ↦ dampingFactor γ t₀ (t : ℝ) *
        (V (t : ℝ) (Z z t ω) + N t ω / scaledBurgersCoeff β γ t₀ (t : ℝ))) := by
  have hB_ne : ∀ t : ℝ, scaledBurgersCoeff β γ t₀ t ≠ 0 :=
    fun t ↦ scaledBurgersCoeff_ne_zero γ (hβ_ne t)
  obtain ⟨_, hL_ito⟩ := additiveKdVBurgers_L_isItoProcess hZ_tilde hZ hB_ne hN_div hV
  have hR_cd := contDiff_dampingFactor hγ t₀
  rw [solvesAdditiveKdVBurgersSPDE_iff]
  refine ⟨.of_forall fun ω t ↦
    contDiff_shift_scaled (hV.contDiff_space (t : ℝ)) (fun y ↦ hZ y t ω)
      (dampingFactor γ t₀ (t : ℝ)) (N t ω / scaledBurgersCoeff β γ t₀ (t : ℝ)), fun z ↦ ?_⟩
  refine isItoProcess_congr (isItoProcess_det_mul hR_cd (hL_ito z)) rfl ?_ ?_
  · ext t ω
    have hsp : (fun y ↦ dampingFactor γ t₀ (t : ℝ) *
          (V (t : ℝ) (Z y t ω) + N t ω / scaledBurgersCoeff β γ t₀ (t : ℝ))) =
        fun y ↦ dampingFactor γ t₀ (t : ℝ) *
          (V (t : ℝ) (y + Z_tilde t ω) + N t ω / scaledBurgersCoeff β γ t₀ (t : ℝ)) :=
      funext fun y ↦ by rw [hZ]
    have hV_pde : deriv (fun s ↦ V s (z + Z_tilde t ω)) (t : ℝ) =
        δ (t : ℝ) * deriv (deriv (deriv (V (t : ℝ)))) (z + Z_tilde t ω) +
        μ (t : ℝ) * deriv (deriv (V (t : ℝ))) (z + Z_tilde t ω) +
        scaledBurgersCoeff β γ t₀ (t : ℝ) * V (t : ℝ) (z + Z_tilde t ω) *
          deriv (V (t : ℝ)) (z + Z_tilde t ω) +
        α (t : ℝ) * deriv (V (t : ℝ)) (z + Z_tilde t ω) := by
      simpa only [Pi.zero_apply, zero_mul, add_zero] using hV.pde (t : ℝ) (z + Z_tilde t ω)
    have hN_id : N t ω = scaledBurgersCoeff β γ t₀ (t : ℝ) *
        (N t ω / scaledBurgersCoeff β γ t₀ (t : ℝ)) :=
      (mul_div_cancel₀ _ (hB_ne (t : ℝ))).symm
    have hkdv := kdvBurgersSpatialOp_damping_scale hV_pde (deriv_dampingFactor hγ t₀ (t : ℝ))
      (scaledBurgersCoeff_apply β γ t₀ (t : ℝ)) hN_id
    rw [← hsp] at hkdv
    rw [hkdv, hV_pde]
    have hspL : (fun y ↦ V (t : ℝ) (Z y t ω) + N t ω / scaledBurgersCoeff β γ t₀ (t : ℝ)) =
        fun y ↦ 1 * (V (t : ℝ) (y + Z_tilde t ω) + N t ω / scaledBurgersCoeff β γ t₀ (t : ℝ)) :=
      funext fun y ↦ by rw [hZ, one_mul]
    rw [hspL, deriv_const_mul_shift_add_const (V (t : ℝ)) 1 _ _ z,
      deriv2_const_mul_shift_add_const (V (t : ℝ)) 1 _ _ z,
      deriv3_const_mul_shift_add_const (V (t : ℝ)) 1 _ _ z]
    simp only [one_mul, scaledBurgersCoeff_apply, ← hZ z t ω]
    have hR0 : dampingFactor γ t₀ (t : ℝ) ≠ 0 := dampingFactor_ne_zero γ t₀ (t : ℝ)
    have hβ0 : β (t : ℝ) ≠ 0 := hβ_ne (t : ℝ)
    field_simp [hR0, hβ0]; ring
  · ext t ω; rw [mul_div_cancel₀ _ (dampingFactor_ne_zero γ t₀ (t : ℝ))]

/-- Additive-noise KdV–Burgers reduction for any `C¹` first-order Langevin Itô system `(Z, N)`
solving `dN_t = (B'(t)/B(t)) N_t dt + (B(t) σ(t)/R(t)) dW_t`, `dZ_t = N_t dt`. -/
theorem additiveKdVBurgers_of_langevinSystem_itoProcess (t₀ : ℝ)
    {δ μ β α γ σ : ℝ → ℝ} (hβ_cd : ContDiff ℝ 1 β) (hβ_ne : ∀ t : ℝ, β t ≠ 0)
    (hγ : Continuous γ)
    {Z_tilde N : ℝ≥0 → Ω → ℝ} (hZ_tilde : IsItoProcess ℱ W P Z_tilde N 0)
    {Z : ℝ → ℝ≥0 → Ω → ℝ} (hZ : ∀ z t ω, Z z t ω = z + Z_tilde t ω)
    (hN : IsItoProcess ℱ W P N
      (fun t ω ↦ (deriv (scaledBurgersCoeff β γ t₀) (t : ℝ) /
        scaledBurgersCoeff β γ t₀ (t : ℝ)) * N t ω)
      (fun t _ ↦ scaledBurgersCoeff β γ t₀ (t : ℝ) * σ (t : ℝ) / dampingFactor γ t₀ (t : ℝ)))
    {V : ℝ → ℝ → ℝ} (hV : SolvesDetKdVBurgers δ μ (scaledBurgersCoeff β γ t₀) α 0 V) :
    SolvesAdditiveKdVBurgersSPDE ℱ W P δ μ β α γ σ
      (fun t z ω ↦ dampingFactor γ t₀ (t : ℝ) *
        (V (t : ℝ) (Z z t ω) + N t ω / scaledBurgersCoeff β γ t₀ (t : ℝ))) := by
  have hB_cd : ContDiff ℝ 1 (scaledBurgersCoeff β γ t₀) :=
    hβ_cd.mul (contDiff_dampingFactor hγ t₀)
  have hB_ne : ∀ t : ℝ, scaledBurgersCoeff β γ t₀ t ≠ 0 :=
    fun t ↦ scaledBurgersCoeff_ne_zero γ (hβ_ne t)
  exact additiveKdVBurgers_of_detKdVBurgers_itoProcess t₀ hγ hβ_ne hZ_tilde hZ
    (isItoProcess_langevinVelocity_div hB_cd hB_ne hN) hV

end AdditiveReduction

/-! ### 3. Global and Compact-Interval Additive-Noise KdV–Burgers Solutions -/

section AdditiveSolutions

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}

/-- Exact additive-noise KdV–Burgers SPDE solution starting at `t₀ = 0` instantiated on the
pathwise second-order Langevin process `(langevinPositionPath, langevinVelocity)` without
requiring `β` to be `C¹`. -/
theorem additiveKdVBurgers_solution_zero (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {δ μ β α γ σ φ : ℝ → ℝ}
    (hβ_c : Continuous (fun s : ℝ≥0 ↦ β (s : ℝ))) (hβ_pos : ∀ t : ℝ, 0 < β t)
    (hγ : Continuous γ) (hσ : Continuous (fun s : ℝ≥0 ↦ σ (s : ℝ)))
    {V : ℝ → ℝ → ℝ} (hV : SolvesDetKdVBurgers δ μ (scaledBurgersCoeff β γ 0) α 0 V)
    (hinit : ∀ x : ℝ, V 0 x = φ x) :
    let B : ℝ≥0 → ℝ := fun t ↦ scaledBurgersCoeff β γ 0 (t : ℝ)
    let K : ℝ≥0 → ℝ := fun t ↦ σ (t : ℝ) / dampingFactor γ 0 (t : ℝ)
    let u : ℝ≥0 → ℝ → Ω → ℝ := fun t z ω ↦
      dampingFactor γ 0 (t : ℝ) *
        (V (t : ℝ) (langevinPositionPath hW B K z 0 t ω) +
          langevinVelocity hW B K 0 t ω / B t)
    SolvesAdditiveKdVBurgersSPDE ℱ W P δ μ β α γ σ u ∧ ∀ z ω, u 0 z ω = φ z := by
  dsimp only
  let B : ℝ≥0 → ℝ := fun t ↦ scaledBurgersCoeff β γ 0 (t : ℝ)
  let K : ℝ≥0 → ℝ := fun t ↦ σ (t : ℝ) / dampingFactor γ 0 (t : ℝ)
  have hR_c : Continuous (fun t : ℝ≥0 ↦ dampingFactor γ 0 (t : ℝ)) :=
    (contDiff_dampingFactor hγ 0).continuous.comp NNReal.continuous_coe
  have hB_c : Continuous B := hβ_c.mul hR_c
  have hK_c : Continuous K := hσ.div hR_c fun t ↦ dampingFactor_ne_zero γ 0 (t : ℝ)
  have hB_ne : ∀ t : ℝ, β t ≠ 0 := fun t ↦ (hβ_pos t).ne'
  have hB_ne_nn : ∀ t : ℝ≥0, B t ≠ 0 := fun t ↦ scaledBurgersCoeff_ne_zero γ (hB_ne (t : ℝ))
  have hZ_tilde := isItoProcess_langevinPositionPath_zero hW hc hB_c.measurable
    (locallyBounded_of_continuous hB_c) hK_c.measurable (locallyBounded_of_continuous hK_c) 0
  have hN_div := isItoProcess_langevinVelocity_div_continuous hW hc hB_ne_nn hK_c
  have hZ : ∀ z t ω, langevinPositionPath hW B K z 0 t ω =
      z + langevinPositionPath hW B K 0 0 t ω := fun z t ω ↦ by
    simp only [langevinPositionPath_apply, zero_add]
  refine ⟨additiveKdVBurgers_of_detKdVBurgers_itoProcess 0 hγ hB_ne hZ_tilde hZ hN_div hV,
    fun z ω ↦ ?_⟩
  simp only [NNReal.coe_zero, dampingFactor_self, langevinPositionPath_self,
    langevinVelocity_self, zero_div, add_zero, one_mul, hinit]

private lemma isStronglyPredictable_deterministicItoIntegral_ite
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (t₀ T : ℝ≥0) {K : ℝ≥0 → ℝ} (hK_c : Continuous K) :
    IsStronglyPredictable ℱ
      (fun s ω ↦ if s ∈ Ioc t₀ T then deterministicItoIntegral hW K t₀ s ω else 0) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hbi_K := brownianIntegrable_deterministic (ℱ := ℱ) (P := P) hK_c
  have hI_s := isStronglyPredictable_ite_mem_Ioc (t₀ := t₀) (T := T)
    (hW.isStronglyPredictable_itoIntegral hc hbi_K)
  have hI_t₀ := isStronglyPredictable_ite_mem_Ioc_const (t₀ := t₀) (T := T)
    ((hW.isStronglyPredictable_itoIntegral hc hbi_K).stronglyAdapted t₀)
  have heq : (fun s ω ↦ if s ∈ Ioc t₀ T then deterministicItoIntegral hW K t₀ s ω else 0) =
      fun s ω ↦ (if s ∈ Ioc t₀ T then hW.itoIntegral (fun r _ ↦ K r) s ω else 0) -
        (if s ∈ Ioc t₀ T then hW.itoIntegral (fun r _ ↦ K r) t₀ ω else 0) := by
    ext s ω; by_cases hs : s ∈ Ioc t₀ T <;> simp [hs, deterministicItoIntegral_apply]
  rw [heq]; exact hI_s.sub hI_t₀

private lemma isStronglyPredictable_langevinPositionPath_ite
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (t₀ T : ℝ≥0) {B K : ℝ≥0 → ℝ} (hB_c : Continuous B) (hK_c : Continuous K) (z : ℝ) :
    IsStronglyPredictable ℱ
      (fun s ω ↦ if s ∈ Ioc t₀ T then langevinPositionPath hW B K z t₀ s ω else 0) := by
  have hB_pred : IsStronglyPredictable ℱ (fun s (_ : Ω) ↦ B s) :=
    (hB_c.measurable.comp ℱ.measurable_fst_predictable).stronglyMeasurable
  have hM_pred := isStronglyPredictable_deterministicItoIntegral_ite hW hc t₀ T hK_c
  have hN_on_pred : IsStronglyPredictable ℱ
      (fun s ω ↦ if s ∈ Ioc t₀ T then langevinVelocity hW B K t₀ s ω else 0) := by
    have heq : (fun s ω ↦ if s ∈ Ioc t₀ T then langevinVelocity hW B K t₀ s ω else 0) =
        fun s ω ↦ B s * (if s ∈ Ioc t₀ T then deterministicItoIntegral hW K t₀ s ω else 0) := by
      ext s ω; by_cases hs : s ∈ Ioc t₀ T <;> simp [hs, langevinVelocity_apply]
    rw [heq]; exact hB_pred.mul hM_pred
  have hInt_pred := isStronglyPredictable_integral_Ioc hN_on_pred
  have hsum_pred : IsStronglyPredictable ℱ
      (fun s ω ↦ z + ∫ r in Ioc 0 s,
        (if r ∈ Ioc t₀ T then langevinVelocity hW B K t₀ r ω else 0) ∂nnvolume) :=
    stronglyMeasurable_const.add hInt_pred
  have heq : (fun s ω ↦ if s ∈ Ioc t₀ T then langevinPositionPath hW B K z t₀ s ω else 0) =
      fun s ω ↦ if s ∈ Ioc t₀ T then
        z + ∫ r in Ioc 0 s,
          (if r ∈ Ioc t₀ T then langevinVelocity hW B K t₀ r ω else 0) ∂nnvolume
      else 0 := by
    ext s ω; by_cases hs : s ∈ Ioc t₀ T
    · simp only [hs, ↓reduceIte, langevinPositionPath_apply]
      congr 1
      rw [← setIntegral_Ioc_nnvolume_eq_intervalIntegral hs.1.le
        (fun r ↦ langevinVelocity hW B K t₀ r.toNNReal ω),
        ← integral_Ioc_ite_mem_Ioc_eq ⟨hs.1.le, hs.2⟩]
      simp only [Real.toNNReal_coe]
    · simp [hs]
  rw [heq]; exact isStronglyPredictable_ite_mem_Ioc (t₀ := t₀) (T := T) hsum_pred

private lemma langevin_u_regularity_on_Icc (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {t₀ T : ℝ≥0} (ht : t₀ ≤ T)
    {δ μ B_pde α γ_d : ℝ → ℝ} (hγ_d : ContinuousOn γ_d (Icc (t₀ : ℝ) (T : ℝ)))
    {B K : ℝ≥0 → ℝ} (hB_c : Continuous B) (hB_ne_on : ∀ t ∈ Icc t₀ T, B t ≠ 0)
    (hK_c : Continuous K) {V : ℝ → ℝ → ℝ}
    (hV : SolvesDetKdVBurgersOn (t₀ : ℝ) (T : ℝ) δ μ B_pde α 0 V) :
    let u : ℝ≥0 → ℝ → Ω → ℝ := fun t z ω ↦
      dampingFactor γ_d (t₀ : ℝ) (t : ℝ) *
        (V (t : ℝ) (langevinPositionPath hW B K z t₀ t ω) +
          langevinVelocity hW B K t₀ t ω / B t)
    (∀ᵐ ω ∂P, ∀ t ∈ Icc t₀ T, ContDiff ℝ 3 (fun z ↦ u t z ω)) ∧
      ∀ z : ℝ,
        StronglyMeasurable[ℱ t₀] (fun ω ↦ u t₀ z ω) ∧
        IsStronglyPredictable ℱ (fun s ω ↦ if s ∈ Ioc t₀ T then u s z ω else 0) ∧
        ∀ᵐ ω ∂P, ContinuousOn (fun t : ℝ≥0 ↦ u t z ω) (Icc t₀ T) := by
  classical
  obtain ⟨V_ext, hV_ext_cd, hV_ext_eq, _⟩ := hV.exists_contDiff_extension
  let γ_ext := restrictIcc (t₀ : ℝ) (T : ℝ) γ_d
  have hγ_ext_c : Continuous γ_ext := continuous_restrictIcc (NNReal.coe_le_coe.mpr ht) hγ_d
  have hR_ext_c : Continuous (fun s : ℝ≥0 ↦ dampingFactor γ_ext (t₀ : ℝ) (s : ℝ)) :=
    (contDiff_dampingFactor hγ_ext_c (t₀ : ℝ)).continuous.comp NNReal.continuous_coe
  have hR_eq {s : ℝ≥0} (hs : s ∈ Icc t₀ T) :
      dampingFactor γ_d (t₀ : ℝ) (s : ℝ) = dampingFactor γ_ext (t₀ : ℝ) (s : ℝ) := by
    dsimp only [γ_ext]
    rw [dampingFactor_apply, dampingFactor_apply, intervalIntegral_congr_restrictIcc γ_d hs]
  refine ⟨.of_forall fun ω t ht' ↦ ?_, fun z ↦ ⟨?_, ?_, ?_⟩⟩
  · have hZ : ∀ y, langevinPositionPath hW B K y t₀ t ω =
        y + langevinPositionPath hW B K 0 t₀ t ω := fun y ↦ by
      simp [langevinPositionPath_apply]
    exact contDiff_shift_scaled
      (hV.contDiff_space ⟨NNReal.coe_le_coe.mpr ht'.1, NNReal.coe_le_coe.mpr ht'.2⟩) hZ
      (dampingFactor γ_d (t₀ : ℝ) (t : ℝ)) (langevinVelocity hW B K t₀ t ω / B t)
  · have hinit : (fun ω ↦ dampingFactor γ_d (t₀ : ℝ) (t₀ : ℝ) *
          (V (t₀ : ℝ) (langevinPositionPath hW B K z t₀ t₀ ω) +
            langevinVelocity hW B K t₀ t₀ ω / B t₀)) =
        fun _ ↦ V (t₀ : ℝ) z := by
      ext ω; simp
    rw [hinit]; exact stronglyMeasurable_const
  · have hR_pred : IsStronglyPredictable ℱ
        (fun s (_ : Ω) ↦ dampingFactor γ_ext (t₀ : ℝ) (s : ℝ)) :=
      (hR_ext_c.measurable.comp ℱ.measurable_fst_predictable).stronglyMeasurable
    have hZ_pred := isStronglyPredictable_langevinPositionPath_ite hW hc t₀ T hB_c hK_c z
    have hM_pred := isStronglyPredictable_deterministicItoIntegral_ite hW hc t₀ T hK_c
    have hpath_pred : IsStronglyPredictable ℱ
        (fun s ω ↦ ((s : ℝ), if s ∈ Ioc t₀ T then langevinPositionPath hW B K z t₀ s ω else 0)) :=
      ((NNReal.continuous_coe.measurable.comp ℱ.measurable_fst_predictable).prodMk
        hZ_pred.measurable).stronglyMeasurable
    have hV_pred : IsStronglyPredictable ℱ
        (fun s ω ↦
          V_ext (s : ℝ) (if s ∈ Ioc t₀ T then langevinPositionPath hW B K z t₀ s ω else 0)) :=
      (hV_ext_cd.continuous.measurable.comp hpath_pred.measurable).stronglyMeasurable
    have hprod_pred : IsStronglyPredictable ℱ (fun s ω ↦
        dampingFactor γ_ext (t₀ : ℝ) (s : ℝ) *
          (V_ext (s : ℝ) (if s ∈ Ioc t₀ T then langevinPositionPath hW B K z t₀ s ω else 0) +
            (if s ∈ Ioc t₀ T then deterministicItoIntegral hW K t₀ s ω else 0))) :=
      hR_pred.mul (hV_pred.add hM_pred)
    have heq_ite : (fun s ω ↦ if s ∈ Ioc t₀ T then
          dampingFactor γ_d (t₀ : ℝ) (s : ℝ) *
            (V (s : ℝ) (langevinPositionPath hW B K z t₀ s ω) +
              langevinVelocity hW B K t₀ s ω / B s) else 0) =
        fun s ω ↦ if s ∈ Ioc t₀ T then
          dampingFactor γ_ext (t₀ : ℝ) (s : ℝ) *
            (V_ext (s : ℝ) (if s ∈ Ioc t₀ T then langevinPositionPath hW B K z t₀ s ω else 0) +
              (if s ∈ Ioc t₀ T then deterministicItoIntegral hW K t₀ s ω else 0)) else 0 := by
      ext s ω; by_cases hs : s ∈ Ioc t₀ T
      · have hs_icc : s ∈ Icc t₀ T := Ioc_subset_Icc_self hs
        have hs_r : (s : ℝ) ∈ Icc (t₀ : ℝ) (T : ℝ) :=
          ⟨NNReal.coe_le_coe.mpr hs_icc.1, NNReal.coe_le_coe.mpr hs_icc.2⟩
        simp only [hs, ↓reduceIte, ← hR_eq hs_icc, langevinVelocity_apply,
          mul_div_cancel_left₀ _ (hB_ne_on s hs_icc), hV_ext_eq (s : ℝ) hs_r]
      · simp [hs]
    rw [heq_ite]
    exact isStronglyPredictable_ite_mem_Ioc (t₀ := t₀) (T := T) hprod_pred
  · filter_upwards [ae_continuous_langevinVelocity hW hc hB_c hK_c.measurable
        (locallyBounded_of_continuous hK_c) t₀,
      ae_continuous_deterministicItoIntegral hW hc hK_c.measurable
        (locallyBounded_of_continuous hK_c) t₀] with ω hcV hcM
    have hZ_cont : Continuous (fun s : ℝ≥0 ↦ langevinPositionPath hW B K z t₀ s ω) := by
      have hf : Continuous (fun s : ℝ ↦ langevinVelocity hW B K t₀ s.toNNReal ω) :=
        hcV.comp continuous_real_toNNReal
      have heq : (fun s : ℝ≥0 ↦ langevinPositionPath hW B K z t₀ s ω) = fun s : ℝ≥0 ↦
          z + ∫ r in (t₀ : ℝ)..(s : ℝ), langevinVelocity hW B K t₀ r.toNNReal ω :=
        funext fun s ↦ langevinPositionPath_apply hW B K z t₀ s ω
      rw [heq]
      exact continuous_const.add ((intervalIntegral.continuous_primitive
        (fun a b ↦ hf.intervalIntegrable a b) (t₀ : ℝ)).comp NNReal.continuous_coe)
    have hcont : Continuous (fun s : ℝ≥0 ↦
        dampingFactor γ_ext (t₀ : ℝ) (s : ℝ) *
          (V_ext (s : ℝ) (langevinPositionPath hW B K z t₀ s ω) +
            deterministicItoIntegral hW K t₀ s ω)) :=
      hR_ext_c.mul ((hV_ext_cd.continuous.comp
        (NNReal.continuous_coe.prodMk hZ_cont)).add hcM)
    refine hcont.continuousOn.congr fun s hs ↦ ?_
    have hs_r : (s : ℝ) ∈ Icc (t₀ : ℝ) (T : ℝ) :=
      ⟨NNReal.coe_le_coe.mpr hs.1, NNReal.coe_le_coe.mpr hs.2⟩
    simp only [hR_eq hs, langevinVelocity_apply, mul_div_cancel_left₀ _ (hB_ne_on s hs),
      hV_ext_eq (s : ℝ) hs_r]

private lemma solvesAdditiveKdVBurgersSPDEOn_of_ref
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {t₀ T : ℝ≥0} (ht : t₀ ≤ T) {δ μ β α γ σ : ℝ → ℝ}
    {u u_ref : ℝ≥0 → ℝ → Ω → ℝ} {drift_ref : ℝ → ℝ≥0 → Ω → ℝ}
    (hu_reg : (∀ᵐ ω ∂P, ∀ t ∈ Icc t₀ T, ContDiff ℝ 3 (fun z ↦ u t z ω)) ∧
      ∀ z : ℝ,
        StronglyMeasurable[ℱ t₀] (fun ω ↦ u t₀ z ω) ∧
        IsStronglyPredictable ℱ (fun s ω ↦ if s ∈ Ioc t₀ T then u s z ω else 0) ∧
        ∀ᵐ ω ∂P, ContinuousOn (fun t : ℝ≥0 ↦ u t z ω) (Icc t₀ T))
    (hσ_loc : LocallyBrownianIntegrable ℱ P
      (fun s (_ : Ω) ↦ if s ∈ Ioc t₀ T then σ (s : ℝ) else 0))
    (hu_eq : ∀ᵐ ω ∂P, ∀ t ∈ Icc t₀ T, ∀ z : ℝ, u_ref t z ω = u t z ω)
    (hdrift_eq : ∀ z : ℝ, ∀ᵐ ω ∂P, ∀ s ∈ Ioc t₀ T,
      kdvBurgersSpatialOp δ μ β α γ (fun y ↦ u s y ω) (s : ℝ) z = drift_ref z s ω)
    (href : ∀ z : ℝ,
      (∀ᵐ ω ∂P, IntegrableOn (fun s ↦ drift_ref z s ω) (Ioc t₀ T) nnvolume) ∧
      ∀ᵐ ω ∂P, ∀ t ∈ Icc t₀ T,
        u_ref t z ω - u_ref t₀ z ω =
          (∫ s in (t₀ : ℝ)..(t : ℝ), drift_ref z s.toNNReal ω) +
            hW.localItoIntegral
              (fun s _ ↦ if s ∈ Ioc t₀ T then σ (s : ℝ) else 0) t ω) :
    SolvesAdditiveKdVBurgersSPDEOn ℱ W P t₀ T δ μ β α γ σ u := by
  rw [solvesAdditiveKdVBurgersSPDEOn_iff]
  refine ⟨hW, hc, hu_reg.1, fun z ↦ ?_⟩
  obtain ⟨hint_ref, heq_ref⟩ := href z
  have hint_u : ∀ᵐ ω ∂P, IntegrableOn
      (fun s : ℝ≥0 ↦ kdvBurgersSpatialOp δ μ β α γ (fun y ↦ u s y ω) (s : ℝ) z)
      (Ioc t₀ T) nnvolume := by
    filter_upwards [hint_ref, hdrift_eq z] with ω hi heq_ω
    exact hi.congr_fun (fun s hs ↦ (heq_ω s hs).symm) measurableSet_Ioc
  refine ⟨(hu_reg.2 z).1, (hu_reg.2 z).2.1, (hu_reg.2 z).2.2, hint_u, hσ_loc, ?_⟩
  filter_upwards [hu_eq, heq_ref, hdrift_eq z] with ω hωu hrf hdeq t ht'
  have ht0_mem : t₀ ∈ Icc t₀ T := ⟨le_rfl, ht⟩
  rw [← hωu t ht' z, ← hωu t₀ ht0_mem z, hrf t ht']
  congr 1
  exact intervalIntegral_congr_Ioc ht' fun s hs ↦ by
    simpa only [Real.toNNReal_coe] using (hdeq s hs).symm

/-- Exact additive-noise KdV–Burgers integral SPDE solution on `[t₀, T]` (`t₀ ≤ T`) under
`ContinuousOn` hypotheses on `β, γ, σ` (and `0 < β` on `[t₀, T]`), instantiated on
`(langevinPositionPath, langevinVelocity)` with clamped `restrictIcc` SDE coefficients. -/
theorem additiveKdVBurgers_solution_on_Icc (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {t₀ T : ℝ≥0} (ht : t₀ ≤ T)
    {δ μ β α γ σ φ : ℝ → ℝ}
    (hβ_c : ContinuousOn β (Icc (t₀ : ℝ) (T : ℝ)))
    (hβ_pos : ∀ t ∈ Icc (t₀ : ℝ) (T : ℝ), 0 < β t)
    (hγ_c : ContinuousOn γ (Icc (t₀ : ℝ) (T : ℝ)))
    (hσ_c : ContinuousOn σ (Icc (t₀ : ℝ) (T : ℝ)))
    {V : ℝ → ℝ → ℝ}
    (hV : SolvesDetKdVBurgersOn (t₀ : ℝ) (T : ℝ) δ μ (scaledBurgersCoeff β γ (t₀ : ℝ)) α 0 V)
    (hinit : ∀ x : ℝ, V (t₀ : ℝ) x = φ x) :
    let β_ext := restrictIcc (t₀ : ℝ) (T : ℝ) β
    let γ_ext := restrictIcc (t₀ : ℝ) (T : ℝ) γ
    let σ_ext := restrictIcc (t₀ : ℝ) (T : ℝ) σ
    let B_ext : ℝ≥0 → ℝ := fun t ↦ scaledBurgersCoeff β_ext γ_ext (t₀ : ℝ) (t : ℝ)
    let K_ext : ℝ≥0 → ℝ := fun t ↦ σ_ext (t : ℝ) / dampingFactor γ_ext (t₀ : ℝ) (t : ℝ)
    let u : ℝ≥0 → ℝ → Ω → ℝ := fun t z ω ↦
      dampingFactor γ (t₀ : ℝ) (t : ℝ) *
        (V (t : ℝ) (langevinPositionPath hW B_ext K_ext z t₀ t ω) +
          langevinVelocity hW B_ext K_ext t₀ t ω / B_ext t)
    SolvesAdditiveKdVBurgersSPDEOn ℱ W P t₀ T δ μ β α γ σ u ∧ ∀ z ω, u t₀ z ω = φ z := by
  classical
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let β_ext := restrictIcc (t₀ : ℝ) (T : ℝ) β
  let γ_ext := restrictIcc (t₀ : ℝ) (T : ℝ) γ
  let σ_ext := restrictIcc (t₀ : ℝ) (T : ℝ) σ
  have hβ_ext_c : Continuous β_ext := continuous_restrictIcc (NNReal.coe_le_coe.mpr ht) hβ_c
  have hγ_ext_c : Continuous γ_ext := continuous_restrictIcc (NNReal.coe_le_coe.mpr ht) hγ_c
  have hσ_ext_c : Continuous σ_ext := continuous_restrictIcc (NNReal.coe_le_coe.mpr ht) hσ_c
  have hβ_ext_pos : ∀ t : ℝ, 0 < β_ext t := fun t ↦ by
    dsimp only [β_ext]; rw [restrictIcc_apply]
    exact hβ_pos _ ⟨le_max_left _ _, max_le (NNReal.coe_le_coe.mpr ht) (min_le_right _ _)⟩
  let B_ext : ℝ≥0 → ℝ := fun t ↦ scaledBurgersCoeff β_ext γ_ext (t₀ : ℝ) (t : ℝ)
  let K_ext : ℝ≥0 → ℝ := fun t ↦ σ_ext (t : ℝ) / dampingFactor γ_ext (t₀ : ℝ) (t : ℝ)
  have hR_ext_cd := contDiff_dampingFactor hγ_ext_c (t₀ : ℝ)
  have hB_ext_c : Continuous B_ext :=
    continuous_scaledBurgersCoeff_nnreal hβ_ext_c hγ_ext_c (t₀ : ℝ)
  have hK_ext_c : Continuous K_ext :=
    continuous_langevinKernel_nnreal hγ_ext_c hσ_ext_c (t₀ : ℝ)
  have hB_ext_ne : ∀ t : ℝ≥0, B_ext t ≠ 0 :=
    fun t ↦ scaledBurgersCoeff_ne_zero γ_ext (hβ_ext_pos (t : ℝ)).ne'
  let u : ℝ≥0 → ℝ → Ω → ℝ := fun t z ω ↦
    dampingFactor γ (t₀ : ℝ) (t : ℝ) *
      (V (t : ℝ) (langevinPositionPath hW B_ext K_ext z t₀ t ω) +
        langevinVelocity hW B_ext K_ext t₀ t ω / B_ext t)
  let K_on : ℝ≥0 → ℝ := fun s ↦ if s ∈ Ioc t₀ T then K_ext s else 0
  have hK_on_bi : BrownianIntegrable ℱ P (fun s _ ↦ K_on s) := by
    have heq : (fun s (_ : Ω) ↦ K_on s) =
        fun s _ ↦ if s ∈ Ioc t₀ T then (K_ext ∘ Real.toNNReal) (s : ℝ) else 0 := by
      ext s _; simp [K_on, Real.toNNReal_coe]
    rw [heq]
    exact brownianIntegrable_ite_mem_Ioc (ℱ := ℱ) (P := P) ht
      (hK_ext_c.comp continuous_real_toNNReal).continuousOn
  let M_fr : ℝ≥0 → Ω → ℝ := hW.itoIntegral (fun s _ ↦ K_on s)
  have hM_fr : IsItoProcess ℱ W P M_fr 0 (fun t _ ↦ K_on t) :=
    isItoProcess_itoIntegral_det hW hc hK_on_bi
  let N_fr : ℝ≥0 → Ω → ℝ := fun t ω ↦ B_ext t * M_fr t ω
  have hN_fr_pred : IsStronglyPredictable ℱ N_fr :=
    ((hB_ext_c.measurable.comp ℱ.measurable_fst_predictable).stronglyMeasurable).mul
      hM_fr.isStronglyPredictable_X
  have hN_fr_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ N_fr t ω) :=
    hM_fr.ae_continuous_X.mono fun _ hcM ↦ hB_ext_c.mul hcM
  have hN_fr_int : ∀ᵐ ω ∂P, ∀ S : ℝ≥0, IntegrableOn (fun s ↦ N_fr s ω) (Ioc 0 S) nnvolume :=
    hN_fr_cont.mono fun _ hcN S ↦
      (hcN.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  let Z_fr : ℝ≥0 → Ω → ℝ := fun t ω ↦ ∫ s in Ioc 0 t, N_fr s ω ∂nnvolume
  have hZ_fr : IsItoProcess ℱ W P Z_fr N_fr 0 := by
    have hZ_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ Z_fr t ω) :=
      hN_fr_int.mono fun _ hi ↦ continuous_integral_Ioc_of_forall_integrable hi
    refine ⟨hW, hc, isStronglyPredictable_integral_Ioc hN_fr_pred, hZ_cont, hN_fr_pred,
      hN_fr_int, (locallyBrownianIntegrable_const_iff (P := P)).mpr stronglyMeasurable_const, ?_⟩
    filter_upwards [hW.localItoIntegral_zero_indist hc] with ω h0 t
    simp [Z_fr, h0 t]
  have hZ_fr_eq : ∀ ω, ∀ t : ℝ≥0, Z_fr t ω = ∫ s in (0 : ℝ)..(t : ℝ), N_fr s.toNNReal ω := by
    intro ω t; dsimp only [Z_fr]
    simpa only [NNReal.coe_zero, Real.toNNReal_coe] using
      setIntegral_Ioc_nnvolume_eq_intervalIntegral (zero_le (a := t)) (fun s ↦ N_fr s.toNNReal ω)
  have hM_eq : ∀ᵐ ω ∂P, ∀ t ∈ Icc t₀ T,
      M_fr t ω = deterministicItoIntegral hW K_ext t₀ t ω :=
    itoIntegral_ite_mem_Ioc_indist hW hc ht hK_ext_c
  have hN_eq : ∀ᵐ ω ∂P, ∀ t ∈ Icc t₀ T, N_fr t ω = langevinVelocity hW B_ext K_ext t₀ t ω :=
    hM_eq.mono fun ω hω t ht' ↦ by simp only [N_fr, langevinVelocity_apply, hω t ht']
  have hM_zero : ∀ᵐ ω ∂P, ∀ s ≤ t₀, M_fr s ω = 0 := by
    have h0 := hW.itoIntegral_indicator_Iic_indist hc hK_on_bi t₀
    have h0_zero := hW.itoIntegral_zero_indist hc
    have hind : (fun s (_ : Ω) ↦ if s ≤ t₀ then K_on s else 0) = 0 := by
      ext s _; by_cases hs : s ≤ t₀
      · simp [K_on, hs, not_lt.mpr hs]
      · simp [hs]
    filter_upwards [h0, h0_zero] with ω h1 h2 s hs
    have h1s := h1 s; rw [min_eq_left hs, hind] at h1s
    dsimp only [M_fr]; rw [← h1s, h2 s]; rfl
  have hZ_eq : ∀ᵐ ω ∂P, ∀ t ∈ Icc t₀ T, ∀ z : ℝ,
      z + Z_fr t ω = langevinPositionPath hW B_ext K_ext z t₀ t ω := by
    filter_upwards [hN_eq, hM_zero, hN_fr_cont,
      ae_continuous_langevinVelocity hW hc hB_ext_c hK_ext_c.measurable
        (locallyBounded_of_continuous hK_ext_c) t₀] with ω hωN hω0 hNc _ t ht' z
    rw [hZ_fr_eq ω t, langevinPositionPath_apply]
    have hNi : ∀ a b : ℝ, IntervalIntegrable (fun s : ℝ ↦ N_fr s.toNNReal ω) volume a b :=
      fun a b ↦ (hNc.comp continuous_real_toNNReal).intervalIntegrable a b
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hNi 0 (t₀ : ℝ)) (hNi (t₀ : ℝ) (t : ℝ))
    have h0 : ∫ s in (0 : ℝ)..(t₀ : ℝ), N_fr s.toNNReal ω = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun s hs ↦ ?_,
        intervalIntegral.integral_zero]
      rw [uIcc_of_le t₀.coe_nonneg] at hs
      have hle : s.toNNReal ≤ t₀ := Real.toNNReal_le_iff_le_coe.mpr hs.2
      simp [N_fr, hω0 s.toNNReal hle]
    have h1 : ∫ s in (t₀ : ℝ)..(t : ℝ), N_fr s.toNNReal ω =
        ∫ s in (t₀ : ℝ)..(t : ℝ), langevinVelocity hW B_ext K_ext t₀ s.toNNReal ω :=
      intervalIntegral_congr_Ioc ht' fun s hs ↦ by
        simpa only [Real.toNNReal_coe] using hωN s (Ioc_subset_Icc_self hs)
    linarith
  have hR_eq {t : ℝ≥0} (ht' : t ∈ Icc t₀ T) :
      dampingFactor γ_ext (t₀ : ℝ) (t : ℝ) = dampingFactor γ (t₀ : ℝ) (t : ℝ) := by
    dsimp only [γ_ext]
    rw [dampingFactor_apply, dampingFactor_apply, intervalIntegral_congr_restrictIcc γ ht']
  have hB_eq {t : ℝ≥0} (ht' : t ∈ Icc t₀ T) :
      B_ext t = scaledBurgersCoeff β γ (t₀ : ℝ) (t : ℝ) := by
    dsimp only [B_ext, β_ext]
    rw [scaledBurgersCoeff_apply, scaledBurgersCoeff_apply,
      restrictIcc_eq_self ⟨NNReal.coe_le_coe.mpr ht'.1, NNReal.coe_le_coe.mpr ht'.2⟩, hR_eq ht']
  obtain ⟨V_ext, hV_ext_cd, hV_ext_eq, hV_ext_dt⟩ := hV.exists_contDiff_extension
  let u_fr : ℝ≥0 → ℝ → Ω → ℝ := fun t z ω ↦
    dampingFactor γ_ext (t₀ : ℝ) (t : ℝ) * (V_ext (t : ℝ) (z + Z_fr t ω) + N_fr t ω / B_ext t)
  have hu_eq : ∀ᵐ ω ∂P, ∀ t ∈ Icc t₀ T, ∀ z : ℝ, u_fr t z ω = u t z ω := by
    filter_upwards [hZ_eq, hN_eq] with ω hωZ hωN t ht' z
    have ht_r : (t : ℝ) ∈ Icc (t₀ : ℝ) (T : ℝ) :=
      ⟨NNReal.coe_le_coe.mpr ht'.1, NNReal.coe_le_coe.mpr ht'.2⟩
    simp only [u_fr, u, hR_eq ht', hωZ t ht' z, hωN t ht', hV_ext_eq (t : ℝ) ht_r]
  let drift_fr : ℝ → ℝ≥0 → Ω → ℝ := fun z t ω ↦
    deriv (dampingFactor γ_ext (t₀ : ℝ)) (t : ℝ) *
        (V_ext (t : ℝ) (z + Z_fr t ω) + M_fr t ω) +
      dampingFactor γ_ext (t₀ : ℝ) (t : ℝ) *
        (deriv (fun s ↦ V_ext s (z + Z_fr t ω)) (t : ℝ) +
          N_fr t ω * deriv (V_ext (t : ℝ)) (z + Z_fr t ω))
  have hu_fr_ito (z : ℝ) :
      IsItoProcess ℱ W P (fun t ω ↦ u_fr t z ω) (drift_fr z)
        (fun t _ ↦ dampingFactor γ_ext (t₀ : ℝ) (t : ℝ) * K_on t) := by
    have hZz_fr : IsItoProcess ℱ W P (fun t ω ↦ z + Z_fr t ω) N_fr 0 :=
      isItoProcess_congr ((IsItoProcess.const hW hc (stronglyMeasurable_const (b := z))).add hZ_fr)
        rfl (by ext t ω; simp) (by ext t ω; simp)
    have hV_fr : IsItoProcess ℱ W P (fun t ω ↦ V_ext (t : ℝ) (z + Z_fr t ω))
        (fun t ω ↦ deriv (fun s ↦ V_ext s (z + Z_fr t ω)) (t : ℝ) +
          N_fr t ω * deriv (V_ext (t : ℝ)) (z + Z_fr t ω)) 0 := by
      refine isItoProcess_congr (isItoProcess_comp_spaceTime hV_ext_cd hZz_fr) rfl ?_ ?_
      · ext t ω; simp only [Function.uncurry_apply_pair, Pi.zero_apply, ne_eq,
          OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul, add_zero]
      · ext t ω; simp
    have hL_fr : IsItoProcess ℱ W P (fun t ω ↦ V_ext (t : ℝ) (z + Z_fr t ω) + M_fr t ω)
        (fun t ω ↦ deriv (fun s ↦ V_ext s (z + Z_fr t ω)) (t : ℝ) +
          N_fr t ω * deriv (V_ext (t : ℝ)) (z + Z_fr t ω)) (fun t _ ↦ K_on t) :=
      isItoProcess_congr (hV_fr.add hM_fr) rfl (by ext t ω; simp) (by ext t ω; simp)
    refine isItoProcess_congr (isItoProcess_det_mul hR_ext_cd hL_fr) ?_ rfl rfl
    ext t ω; dsimp only [u_fr, N_fr]; rw [mul_div_cancel_left₀ _ (hB_ext_ne t)]
  have hdiff_eq :
      (fun s (_ : Ω) ↦ if s ∈ Ioc t₀ T then dampingFactor γ_ext (t₀ : ℝ) (s : ℝ) * K_on s else 0) =
      fun s _ ↦ if s ∈ Ioc t₀ T then σ (s : ℝ) else 0 := by
    ext s _; by_cases hs : s ∈ Ioc t₀ T
    · have hs_r : (s : ℝ) ∈ Icc (t₀ : ℝ) (T : ℝ) :=
        ⟨NNReal.coe_le_coe.mpr hs.1.le, NNReal.coe_le_coe.mpr hs.2⟩
      dsimp only [K_on, K_ext, σ_ext]
      simp only [hs, ↓reduceIte,
        mul_div_cancel₀ _ (dampingFactor_ne_zero γ_ext (t₀ : ℝ) (s : ℝ)),
        restrictIcc_eq_self hs_r]
    · simp [hs]
  have hdrift_eq (z : ℝ) : ∀ᵐ ω ∂P, ∀ s ∈ Ioc t₀ T,
      kdvBurgersSpatialOp δ μ β α γ (fun y ↦ u s y ω) (s : ℝ) z = drift_fr z s ω := by
    filter_upwards [hu_eq] with ω hωu s hs
    have hs_icc : s ∈ Icc t₀ T := Ioc_subset_Icc_self hs
    have hs_r : (s : ℝ) ∈ Icc (t₀ : ℝ) (T : ℝ) :=
      ⟨NNReal.coe_le_coe.mpr hs.1.le, NNReal.coe_le_coe.mpr hs.2⟩
    have hV_slice : V_ext (s : ℝ) = V (s : ℝ) := funext fun y ↦ hV_ext_eq (s : ℝ) hs_r y
    have hsp : (fun y ↦ u s y ω) = fun y ↦
        dampingFactor γ_ext (t₀ : ℝ) (s : ℝ) * (V (s : ℝ) (y + Z_fr s ω) + M_fr s ω) := by
      ext y; rw [← hωu s hs_icc y]; dsimp only [u_fr, N_fr]
      rw [mul_div_cancel_left₀ _ (hB_ext_ne s), hV_slice]
    have hV_pde : deriv (fun r ↦ V r (z + Z_fr s ω)) (s : ℝ) =
        δ (s : ℝ) * deriv (deriv (deriv (V (s : ℝ)))) (z + Z_fr s ω) +
        μ (s : ℝ) * deriv (deriv (V (s : ℝ))) (z + Z_fr s ω) +
        scaledBurgersCoeff β γ (t₀ : ℝ) (s : ℝ) * V (s : ℝ) (z + Z_fr s ω) *
          deriv (V (s : ℝ)) (z + Z_fr s ω) +
        α (s : ℝ) * deriv (V (s : ℝ)) (z + Z_fr s ω) := by
      simpa only [Pi.zero_apply, zero_mul, add_zero] using hV.pde hs_r (z + Z_fr s ω)
    have hdR : deriv (dampingFactor γ_ext (t₀ : ℝ)) (s : ℝ) =
        γ (s : ℝ) * dampingFactor γ_ext (t₀ : ℝ) (s : ℝ) := by
      have hγs : γ_ext (s : ℝ) = γ (s : ℝ) := by
        dsimp only [γ_ext]; exact restrictIcc_eq_self hs_r
      rw [deriv_dampingFactor hγ_ext_c (t₀ : ℝ) (s : ℝ), hγs]
    rw [hsp]
    have hkdv := kdvBurgersSpatialOp_damping_scale (c := M_fr s ω) (N_val := N_fr s ω) hV_pde hdR
      (by rw [scaledBurgersCoeff_apply, hR_eq hs_icc])
      (by dsimp only [N_fr]; rw [hB_eq hs_icc])
    rw [hkdv]
    dsimp only [drift_fr]
    rw [hV_slice, hV_ext_dt (s : ℝ) hs_r (z + Z_fr s ω)]
  have hu_reg := langevin_u_regularity_on_Icc hW hc ht hγ_c hB_ext_c
    (fun t _ ↦ hB_ext_ne t) hK_ext_c hV
  have hσ_loc : LocallyBrownianIntegrable ℱ P
      (fun s (_ : Ω) ↦ if s ∈ Ioc t₀ T then σ (s : ℝ) else 0) :=
    (brownianIntegrable_ite_mem_Ioc (ℱ := ℱ) (P := P) ht hσ_c).locallyBrownianIntegrable
  refine ⟨solvesAdditiveKdVBurgersSPDEOn_of_ref hW hc ht hu_reg hσ_loc hu_eq hdrift_eq
    fun z ↦ ?_, fun z ω ↦ ?_⟩
  · obtain ⟨hint_fr, _, heq_fr⟩ := isItoProcess_to_interval_eq (hu_fr_ito z) ht
    refine ⟨hint_fr, heq_fr.mono fun ω hfr t ht' ↦ ?_⟩
    have hfr' := hfr t ht'
    rw [hdiff_eq] at hfr'
    exact hfr'
  · simp only [dampingFactor_self, langevinPositionPath_self, langevinVelocity_self,
      zero_div, add_zero, one_mul, hinit]

/-- Exact additive-noise KdV–Burgers integral SPDE solution on `[t₀, T]` (`t₀ ≤ T`) for globally
continuous `β, γ, σ` (with `0 < β` on `[t₀, T]`), using the non-clamped coefficients directly inside
`langevinPositionPath` and `langevinVelocity`. -/
theorem additiveKdVBurgers_solution_on_Icc_continuous (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {t₀ T : ℝ≥0} (ht : t₀ ≤ T)
    {δ μ β α γ σ φ : ℝ → ℝ}
    (hβ_c : Continuous β) (hβ_pos : ∀ t ∈ Icc (t₀ : ℝ) (T : ℝ), 0 < β t)
    (hγ_c : Continuous γ) (hσ_c : Continuous σ)
    {V : ℝ → ℝ → ℝ}
    (hV : SolvesDetKdVBurgersOn (t₀ : ℝ) (T : ℝ) δ μ (scaledBurgersCoeff β γ (t₀ : ℝ)) α 0 V)
    (hinit : ∀ x : ℝ, V (t₀ : ℝ) x = φ x) :
    let B : ℝ≥0 → ℝ := fun t ↦ scaledBurgersCoeff β γ (t₀ : ℝ) (t : ℝ)
    let K : ℝ≥0 → ℝ := fun t ↦ σ (t : ℝ) / dampingFactor γ (t₀ : ℝ) (t : ℝ)
    let u : ℝ≥0 → ℝ → Ω → ℝ := fun t z ω ↦
      dampingFactor γ (t₀ : ℝ) (t : ℝ) *
        (V (t : ℝ) (langevinPositionPath hW B K z t₀ t ω) +
          langevinVelocity hW B K t₀ t ω / B t)
    SolvesAdditiveKdVBurgersSPDEOn ℱ W P t₀ T δ μ β α γ σ u ∧ ∀ z ω, u t₀ z ω = φ z := by
  classical
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let β_ext := restrictIcc (t₀ : ℝ) (T : ℝ) β
  let γ_ext := restrictIcc (t₀ : ℝ) (T : ℝ) γ
  let σ_ext := restrictIcc (t₀ : ℝ) (T : ℝ) σ
  let B_ext : ℝ≥0 → ℝ := fun t ↦ scaledBurgersCoeff β_ext γ_ext (t₀ : ℝ) (t : ℝ)
  let K_ext : ℝ≥0 → ℝ := fun t ↦ σ_ext (t : ℝ) / dampingFactor γ_ext (t₀ : ℝ) (t : ℝ)
  let B : ℝ≥0 → ℝ := fun t ↦ scaledBurgersCoeff β γ (t₀ : ℝ) (t : ℝ)
  let K : ℝ≥0 → ℝ := fun t ↦ σ (t : ℝ) / dampingFactor γ (t₀ : ℝ) (t : ℝ)
  let u_ext : ℝ≥0 → ℝ → Ω → ℝ := fun t z ω ↦
    dampingFactor γ (t₀ : ℝ) (t : ℝ) *
      (V (t : ℝ) (langevinPositionPath hW B_ext K_ext z t₀ t ω) +
        langevinVelocity hW B_ext K_ext t₀ t ω / B_ext t)
  let u : ℝ≥0 → ℝ → Ω → ℝ := fun t z ω ↦
    dampingFactor γ (t₀ : ℝ) (t : ℝ) *
      (V (t : ℝ) (langevinPositionPath hW B K z t₀ t ω) +
        langevinVelocity hW B K t₀ t ω / B t)
  obtain ⟨hsol_ext, _⟩ := additiveKdVBurgers_solution_on_Icc hW hc ht
    hβ_c.continuousOn hβ_pos hγ_c.continuousOn hσ_c.continuousOn hV hinit
  rw [solvesAdditiveKdVBurgersSPDEOn_iff] at hsol_ext
  rcases hsol_ext with ⟨hW', _, _, hz_ext⟩
  have hβ_ext_c := continuous_restrictIcc (NNReal.coe_le_coe.mpr ht) hβ_c.continuousOn
  have hγ_ext_c := continuous_restrictIcc (NNReal.coe_le_coe.mpr ht) hγ_c.continuousOn
  have hσ_ext_c := continuous_restrictIcc (NNReal.coe_le_coe.mpr ht) hσ_c.continuousOn
  have hK_ext_c := continuous_langevinKernel_nnreal hγ_ext_c hσ_ext_c (t₀ : ℝ)
  have hB_c := continuous_scaledBurgersCoeff_nnreal hβ_c hγ_c (t₀ : ℝ)
  have hK_c := continuous_langevinKernel_nnreal hγ_c hσ_c (t₀ : ℝ)
  have hB_ne_on : ∀ t ∈ Icc t₀ T, B t ≠ 0 := fun t ht' ↦
    scaledBurgersCoeff_ne_zero γ
      (hβ_pos (t : ℝ) ⟨NNReal.coe_le_coe.mpr ht'.1, NNReal.coe_le_coe.mpr ht'.2⟩).ne'
  have hBK_eq {s : ℝ≥0} (hs : s ∈ Icc t₀ T) : B_ext s = B s ∧ K_ext s = K s := by
    have hs_r : (s : ℝ) ∈ Icc (t₀ : ℝ) (T : ℝ) :=
      ⟨NNReal.coe_le_coe.mpr hs.1, NNReal.coe_le_coe.mpr hs.2⟩
    have hR : dampingFactor γ_ext (t₀ : ℝ) (s : ℝ) = dampingFactor γ (t₀ : ℝ) (s : ℝ) := by
      dsimp only [γ_ext]
      rw [dampingFactor_apply, dampingFactor_apply, intervalIntegral_congr_restrictIcc γ hs]
    refine ⟨?_, ?_⟩
    · dsimp only [B_ext, B, β_ext]
      rw [scaledBurgersCoeff_apply, scaledBurgersCoeff_apply, restrictIcc_eq_self hs_r, hR]
    · dsimp only [K_ext, K, σ_ext]
      rw [restrictIcc_eq_self hs_r, hR]
  have hN_eq : ∀ᵐ ω ∂P, ∀ t ∈ Icc t₀ T,
      langevinVelocity hW B_ext K_ext t₀ t ω = langevinVelocity hW B K t₀ t ω := by
    have h1 := itoIntegral_ite_mem_Ioc_indist hW hc ht hK_ext_c
    have h2 := itoIntegral_ite_mem_Ioc_indist hW hc ht hK_c
    have hite : (fun s (_ : Ω) ↦ if s ∈ Ioc t₀ T then K_ext s else 0) =
        fun s _ ↦ if s ∈ Ioc t₀ T then K s else 0 := by
      ext s _; by_cases hs : s ∈ Ioc t₀ T
      · simp only [hs, ↓reduceIte, (hBK_eq (Ioc_subset_Icc_self hs)).2]
      · simp [hs]
    filter_upwards [h1, h2] with ω hω1 hω2 t ht'
    dsimp only [K_ext, K] at hite ⊢
    rw [langevinVelocity_apply, langevinVelocity_apply, (hBK_eq ht').1, ← hω1 t ht', ← hω2 t ht']
    exact congrArg (fun f ↦ B t * hW.itoIntegral f t ω) hite
  have hu_eq : ∀ᵐ ω ∂P, ∀ t ∈ Icc t₀ T, ∀ z : ℝ, u_ext t z ω = u t z ω := by
    filter_upwards [hN_eq] with ω hωN t ht' z
    have hZ : langevinPositionPath hW B_ext K_ext z t₀ t ω =
        langevinPositionPath hW B K z t₀ t ω := by
      simp only [langevinPositionPath_apply]
      congr 1
      exact intervalIntegral_congr_Ioc ht' fun s hs ↦ by
        simpa only [Real.toNNReal_coe] using hωN s (Ioc_subset_Icc_self hs)
    simp only [u_ext, u, hZ, hωN t ht', (hBK_eq ht').1]
  have hdrift_eq (z : ℝ) : ∀ᵐ ω ∂P, ∀ s ∈ Ioc t₀ T,
      kdvBurgersSpatialOp δ μ β α γ (fun y ↦ u s y ω) (s : ℝ) z =
        kdvBurgersSpatialOp δ μ β α γ (fun y ↦ u_ext s y ω) (s : ℝ) z := by
    filter_upwards [hu_eq] with ω hωu s hs
    have hsp : (fun y ↦ u s y ω) = fun y ↦ u_ext s y ω :=
      funext fun y ↦ (hωu s (Ioc_subset_Icc_self hs) y).symm
    rw [hsp]
  have hu_reg := langevin_u_regularity_on_Icc hW hc ht hγ_c.continuousOn hB_c hB_ne_on hK_c hV
  have hσ_loc : LocallyBrownianIntegrable ℱ P
      (fun s (_ : Ω) ↦ if s ∈ Ioc t₀ T then σ (s : ℝ) else 0) :=
    (brownianIntegrable_ite_mem_Ioc (ℱ := ℱ) (P := P) ht
      hσ_c.continuousOn).locallyBrownianIntegrable
  refine ⟨solvesAdditiveKdVBurgersSPDEOn_of_ref hW hc ht hu_reg hσ_loc hu_eq hdrift_eq
    (u_ref := u_ext) fun z ↦ ⟨(hz_ext z).2.2.2.1, ?_⟩, fun z ω ↦ ?_⟩
  · refine (hz_ext z).2.2.2.2.2.mono fun ω hω t ht' ↦ ?_
    dsimp only [u_ext, B_ext, K_ext, β_ext, γ_ext, σ_ext]
    rw [hω t ht', show hW' = hW from Subsingleton.elim hW' hW]
    congr 1
    refine intervalIntegral_congr_Ioc ht' fun s _ ↦ ?_
    simp only [Real.toNNReal_coe]
  · simp only [dampingFactor_self, langevinPositionPath_self, langevinVelocity_self,
      zero_div, add_zero, one_mul, hinit]

/-- For globally continuous `β, γ, σ` and any `t ∈ [t₀, T]`, the additive-noise KdV–Burgers
solution constructed with `langevinPositionPath` agrees `P`-almost everywhere with the formula
expressed using the stochastic-Fubini `langevinPosition` process. -/
theorem additiveKdVBurgers_langevinPosition_ae_eq_on_Icc
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {t₀ T : ℝ≥0} {β γ σ : ℝ → ℝ} (hβ_c : Continuous β) (hγ_c : Continuous γ)
    (hσ_c : Continuous σ) (V : ℝ → ℝ → ℝ) (z : ℝ) {t : ℝ≥0} (ht : t ∈ Icc t₀ T) :
    let B : ℝ≥0 → ℝ := fun s ↦ scaledBurgersCoeff β γ (t₀ : ℝ) (s : ℝ)
    let K : ℝ≥0 → ℝ := fun s ↦ σ (s : ℝ) / dampingFactor γ (t₀ : ℝ) (s : ℝ)
    (fun ω ↦ dampingFactor γ (t₀ : ℝ) (t : ℝ) *
        (V (t : ℝ) (langevinPositionPath hW B K z t₀ t ω) +
          langevinVelocity hW B K t₀ t ω / B t)) =ᵐ[P]
      fun ω ↦ dampingFactor γ (t₀ : ℝ) (t : ℝ) *
        (V (t : ℝ) (langevinPosition hW B K z t₀ t ω) +
          langevinVelocity hW B K t₀ t ω / B t) := by
  have hB_c := continuous_scaledBurgersCoeff_nnreal hβ_c hγ_c (t₀ : ℝ)
  have hK_c := continuous_langevinKernel_nnreal hγ_c hσ_c (t₀ : ℝ)
  exact (langevinPosition_ae_eq_langevinPositionPath hW hc hB_c.measurable
    (locallyBounded_of_continuous hB_c) hK_c.measurable (locallyBounded_of_continuous hK_c)
    z ht.1).symm.mono fun ω hω ↦ by dsimp only; rw [hω]

end AdditiveSolutions

/-! ### 4. Initial-Time-Shift Discrepancy Check -/

section InitialTimeShift

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}

/-- At `x = 0`, the time-shifted wave value `expBurgersWave 1 0` differs from
`expBurgersWave 0 0`. -/
theorem expBurgersWave_initial_time_shift_ne : expBurgersWave 1 0 ≠ expBurgersWave 0 0 :=
  (expBurgersWave_strictMono_time 0 zero_lt_one).ne'

/-- Initial-time-shift discrepancy check on `[1, 2]`: with `δ = 0`, `μ = exp`, `β = exp`,
`α = 0`, `γ = 0`, continuous `σ`, and `V = expBurgersWave`, the additive-noise KdV–Burgers
solution on `[1, 2]` takes value `u 1 0 ω = expBurgersWave 1 0 ≠ expBurgersWave 0 0` at `t₀ = 1`,
showing that initial data on `[t₀, T]` with `Z_{t₀} = z` is prescribed at `t = t₀`. -/
theorem additiveKdVBurgers_initial_time_shift_discrepancy
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {σ : ℝ → ℝ} (hσ : Continuous σ) :
    let B : ℝ≥0 → ℝ := fun t ↦ scaledBurgersCoeff Real.exp 0 1 (t : ℝ)
    let K : ℝ≥0 → ℝ := fun t ↦ σ (t : ℝ) / dampingFactor 0 1 (t : ℝ)
    let u : ℝ≥0 → ℝ → Ω → ℝ := fun t z ω ↦
      dampingFactor 0 1 (t : ℝ) *
        (expBurgersWave (t : ℝ) (langevinPositionPath hW B K z 1 t ω) +
          langevinVelocity hW B K 1 t ω / B t)
    SolvesAdditiveKdVBurgersSPDEOn ℱ W P 1 2 0 Real.exp Real.exp 0 0 σ u ∧
      (∀ z ω, u 1 z ω = expBurgersWave 1 z) ∧
      ∀ ω, u 1 0 ω = expBurgersWave 1 0 ∧ u 1 0 ω ≠ expBurgersWave 0 0 := by
  have hB_eq : scaledBurgersCoeff Real.exp 0 ((1 : ℝ≥0) : ℝ) = Real.exp := by
    ext t; simp [scaledBurgersCoeff_apply, dampingFactor_apply]
  have hV : SolvesDetKdVBurgersOn ((1 : ℝ≥0) : ℝ) ((2 : ℝ≥0) : ℝ) 0 Real.exp
      (scaledBurgersCoeff Real.exp 0 ((1 : ℝ≥0) : ℝ)) 0 0 expBurgersWave := by
    rw [hB_eq]; exact expBurgersWave_solvesDetKdVBurgers.solvesDetKdVBurgersOn 1 2
  obtain ⟨hsol, hinit⟩ := additiveKdVBurgers_solution_on_Icc_continuous hW hc
    (by norm_num : (1 : ℝ≥0) ≤ 2) Real.continuous_exp (fun t _ ↦ Real.exp_pos t)
    continuous_const hσ hV fun _ ↦ rfl
  refine ⟨hsol, hinit, fun ω ↦ ⟨hinit 0 ω, ?_⟩⟩
  exact (hinit 0 ω).symm ▸ expBurgersWave_initial_time_shift_ne

end InitialTimeShift

end Papers.arxiv_2403_19959

end
end
