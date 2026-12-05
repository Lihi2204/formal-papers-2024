module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anastasios Papazafeiropoulos, Pandelis
   Kourtessis, Symeon Chatzinotas, Dimitra I. Kaklamani, Iakovos S. Venieris, "Achievable Rate
   Optimization for Large Stacked Intelligent Metasurfaces Based on Statistical CSI",
   arXiv:2405.18920 (v1), https://arxiv.org/abs/2405.18920v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Papers.arxiv_2405_18920.SimGradient

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# SIM Phase-Shift Optimization, Metric Projection, and Armijo PGA (Section IV.A–B)

Formalizes Section IV.A–B (`\label{PSConfig}`, Eqs. (12a)–(17)) of `arXiv:2405.18920v1` on
top of `DownlinkSINR.lean` and `SimGradient.lean` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Problem $(\mathcal{P})$, non-convexity, uniform upper bound, and AO convergence**:
   `IsFeasibleJointConfig`, phase parameterization `exists_phaseCoeff_Ico_of_norm_eq_one`,
   non-convexity `not_convex_isUnitModulusVec`, uniform bound `jointObjective_le_upperBound`,
   AO monotonicity (`ao_step_monotone`, `ao_sequence_monotone`), and convergence
   `ao_sequence_tendsto`.
2. **Phase subproblem $(\mathcal{P}1)$, metric projection $P_{\Phi_l}$, and PGA surrogate**:
   `unitModulusProjScalar` / `unitModulusProj` (Eq. (14)) with metric optimality
   `unitModulusProj_minimizes_normSq`, `pgaStep` (Eq. (15)), `complexVecInner` with exact
   Wirtinger pairing `complexVecInner_eq_wirtingerRealLinearMap`, `quadraticApprox` (Eq. (17)),
   `pgaStep_maximizes_quadraticApprox`, `quadraticApprox_pgaStep_ge`, and `armijo_ascent`.
3. **Armijo-Goldstein backtracking termination on `layerObjective`**:
   Descent-lemma bound from `contDiff_layerObjective` on the closed unit ball, proving
   existence of a minimal integer `m_i ≥ 1` satisfying `ArmijoCondition` (Eq. (16)) and
   monotonic PGA ascent (`exists_armijoCondition_layerObjective`,
   `exists_armijo_pga_ascent_layerObjective`).
-/

public section

namespace Papers.arxiv_2405_18920

open Matrix Complex
open scoped Matrix BigOperators ComplexOrder Topology

/-! ### 1. Section IV.A — Problem $(\mathcal{P})$, Non-Convexity, Bounds, and AO Convergence -/

/-- Joint feasibility constraint for problem $(\mathcal{P})$ (`LargeSIMRateDouble.tex:206-213`,
Eqs. (12d)–(12f)). -/
def IsFeasibleJointConfig {K L N : ℕ} (ϕ : Fin L → Fin N → ℂ) (p : Fin K → ℝ)
    (P_T : ℝ) : Prop :=
  IsUnitModulusSIM ϕ ∧ IsFeasiblePowerEq p P_T

@[simp]
theorem isFeasibleJointConfig_iff {K L N : ℕ} (ϕ : Fin L → Fin N → ℂ) (p : Fin K → ℝ)
    (P_T : ℝ) :
    IsFeasibleJointConfig ϕ p P_T ↔ IsUnitModulusSIM ϕ ∧ IsFeasiblePowerEq p P_T :=
  Iff.rfl

/-- Every unit-modulus complex number admits a phase representative $\theta \in [0, 2\pi)$
with $e^{j\theta} = z$ (`LargeSIMRateDouble.tex:110`). -/
theorem exists_phaseCoeff_Ico_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) :
    ∃ θ ∈ Set.Ico 0 (2 * Real.pi), phaseCoeff θ = z := by
  by_cases hnonneg : 0 ≤ z.arg
  · refine ⟨z.arg, ⟨hnonneg, ?_⟩, ?_⟩
    · linarith [Complex.arg_le_pi z, Real.pi_pos]
    · rw [phaseCoeff_def]
      simpa [hz] using Complex.norm_mul_exp_arg_mul_I z
  · push Not at hnonneg
    refine ⟨z.arg + 2 * Real.pi, ⟨by linarith [Complex.neg_pi_lt_arg z], by linarith⟩, ?_⟩
    rw [phaseCoeff_def, Complex.ofReal_add, add_mul, Complex.exp_add]
    have hperiod : Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
      simp [Complex.ofReal_mul]
    rw [hperiod, mul_one]
    simpa [hz] using Complex.norm_mul_exp_arg_mul_I z

/-- Every unit-modulus phase vector admits angles $\theta_n \in [0, 2\pi)$ with
$\phi_n = e^{j \theta_n}$. -/
theorem exists_phaseCoeff_Ico_of_isUnitModulusVec {N : ℕ} {ϕ_l : Fin N → ℂ}
    (hϕ : IsUnitModulusVec ϕ_l) :
    ∃ θ : Fin N → ℝ, (∀ n : Fin N, θ n ∈ Set.Ico 0 (2 * Real.pi)) ∧
      ϕ_l = fun n ↦ phaseCoeff (θ n) := by
  choose θ hθ using fun n ↦ exists_phaseCoeff_Ico_of_norm_eq_one (hϕ n)
  exact ⟨θ, fun n ↦ (hθ n).1, funext fun n ↦ (hθ n).2.symm⟩

/-- Non-convexity of the unit-modulus constraint set on $\mathbb{C}^N$ for $N > 0$
(`LargeSIMRateDouble.tex:220,236`). -/
theorem not_convex_isUnitModulusVec {N : ℕ} (hN : 0 < N) :
    ¬ Convex ℝ {ϕ : Fin N → ℂ | IsUnitModulusVec ϕ} := by
  intro hconv
  let ϕ₁ : Fin N → ℂ := fun _ ↦ 1
  let ϕ₂ : Fin N → ℂ := fun _ ↦ -1
  have h1 : ϕ₁ ∈ {ϕ : Fin N → ℂ | IsUnitModulusVec ϕ} := fun _ ↦ norm_one
  have h2 : ϕ₂ ∈ {ϕ : Fin N → ℂ | IsUnitModulusVec ϕ} := fun _ ↦ by simp [ϕ₂]
  have hmid := hconv h1 h2 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  have h0 := hmid ⟨0, hN⟩
  have hzero : ((1 / 2 : ℝ) • ϕ₁ + (1 / 2 : ℝ) • ϕ₂) ⟨0, hN⟩ = 0 := by
    simp [ϕ₁, ϕ₂, Complex.real_smul]
  rw [hzero, norm_zero] at h0
  exact one_ne_zero h0.symm

/-- Non-convexity of the joint unit-modulus SIM constraint set for $L, N > 0$
(`LargeSIMRateDouble.tex:220`). -/
theorem not_convex_isUnitModulusSIM {L N : ℕ} (hL : 0 < L) (hN : 0 < N) :
    ¬ Convex ℝ {ϕ : Fin L → Fin N → ℂ | IsUnitModulusSIM ϕ} := by
  intro hconv
  let ϕ₁ : Fin L → Fin N → ℂ := fun _ _ ↦ 1
  let ϕ₂ : Fin L → Fin N → ℂ := fun _ _ ↦ -1
  have h1 : ϕ₁ ∈ {ϕ : Fin L → Fin N → ℂ | IsUnitModulusSIM ϕ} := fun _ _ ↦ norm_one
  have h2 : ϕ₂ ∈ {ϕ : Fin L → Fin N → ℂ | IsUnitModulusSIM ϕ} := fun _ _ ↦ by simp [ϕ₂]
  have hmid := hconv h1 h2 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  have h0 := hmid ⟨0, hL⟩ ⟨0, hN⟩
  have hzero : ((1 / 2 : ℝ) • ϕ₁ + (1 / 2 : ℝ) • ϕ₂) ⟨0, hL⟩ ⟨0, hN⟩ = 0 := by
    simp [ϕ₁, ϕ₂, Complex.real_smul]
  rw [hzero, norm_zero] at h0
  exact one_ne_zero h0.symm

/-- Non-negativity of the SINR numerator $D_k$ when $p_k, \kappa_k \ge 0$. -/
theorem sinrNumerator_nonneg {K N : ℕ} {p κ : Fin K → ℝ} (h_LoS : Fin K → Fin N → ℂ)
    (G : Matrix (Fin N) (Fin N) ℂ) (w : Fin K → Fin N → ℂ) (k : Fin K)
    (hp : 0 ≤ p k) (hκ : 0 ≤ κ k) : 0 ≤ sinrNumerator p κ h_LoS G w k :=
  sinrNumerator_def .. ▸ mul_nonneg (mul_nonneg hp hκ) (Complex.normSq_nonneg _)

/-- Non-negative real part of the trace for any rank-one $\mathbf{R} = \mathbf{v}\mathbf{v}^H$. -/
theorem trace_beamOuterMatrix_vecMulVec_re_nonneg {N : ℕ}
    (G : Matrix (Fin N) (Fin N) ℂ) (w_i v : Fin N → ℂ) :
    0 ≤ ((beamOuterMatrix G w_i * Matrix.vecMulVec v (star v)).trace).re := by
  rw [← normSq_effectiveChannel_eq_trace, Complex.ofReal_re]
  exact Complex.normSq_nonneg _

/-- Non-negativity of the SINR denominator $I_k$. -/
theorem sinrDenominator_nonneg {K N : ℕ} {p β κ : Fin K → ℝ} (σ : Fin K → ℝ)
    (h_LoS : Fin K → Fin N → ℂ) (R G : Matrix (Fin N) (Fin N) ℂ) (w : Fin K → Fin N → ℂ)
    (k : Fin K) (hp : ∀ i : Fin K, 0 ≤ p i) (hβ : 0 < β k) (hκ : 0 ≤ κ k)
    (hR : ∀ i : Fin K, 0 ≤ ((beamOuterMatrix G (w i) * R).trace).re) :
    0 ≤ sinrDenominator p β κ σ h_LoS R G w k := by
  rw [sinrDenominator_def]
  have h1 : 0 ≤ ∑ i : Fin K, p i * ((beamOuterMatrix G (w i) * R).trace).re :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hp i) (hR i)
  have h2 : 0 ≤ ∑ i ∈ Finset.univ.erase k,
      p i * κ k * (star (h_LoS k) ⬝ᵥ (beamOuterMatrix G (w i) *ᵥ h_LoS k)).re :=
    Finset.sum_nonneg fun i _ ↦ by
      rw [quadraticForm_beamOuterMatrix_re]
      exact mul_nonneg (mul_nonneg (hp i) hκ) (Complex.normSq_nonneg _)
  have h3 : 0 ≤ (σ k ^ 2 * (1 + κ k)) / β k :=
    div_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) hβ.le
  linarith

/-- Strict positivity of the SINR denominator $I_k$ when $\sigma_k \ne 0$. -/
theorem sinrDenominator_pos {K N : ℕ} {p β κ σ : Fin K → ℝ}
    (h_LoS : Fin K → Fin N → ℂ) (R G : Matrix (Fin N) (Fin N) ℂ) (w : Fin K → Fin N → ℂ)
    (k : Fin K) (hp : ∀ i : Fin K, 0 ≤ p i) (hβ : 0 < β k) (hκ : 0 ≤ κ k) (hσ : σ k ≠ 0)
    (hR : ∀ i : Fin K, 0 ≤ ((beamOuterMatrix G (w i) * R).trace).re) :
    0 < sinrDenominator p β κ σ h_LoS R G w k := by
  have h0 := sinrDenominator_nonneg (fun _ ↦ 0) h_LoS R G w k hp hβ hκ hR
  rw [sinrDenominator_def] at h0 ⊢
  have h0' : 0 ≤ (∑ i : Fin K, p i * ((beamOuterMatrix G (w i) * R).trace).re) +
      (∑ i ∈ Finset.univ.erase k,
        p i * κ k * (star (h_LoS k) ⬝ᵥ (beamOuterMatrix G (w i) *ᵥ h_LoS k)).re) := by
    linarith [show (0 : ℝ) ^ 2 * (1 + κ k) / β k = 0 by ring]
  have h3 : 0 < (σ k ^ 2 * (1 + κ k)) / β k :=
    div_pos (mul_pos (sq_pos_of_ne_zero hσ) (by linarith)) hβ
  linarith

/-- Non-negativity of the closed-form SINR $\gamma_k = D_k / I_k$. -/
theorem closedFormSINR_nonneg {K N : ℕ} {p β κ : Fin K → ℝ} (σ : Fin K → ℝ)
    (h_LoS : Fin K → Fin N → ℂ) (R G : Matrix (Fin N) (Fin N) ℂ) (w : Fin K → Fin N → ℂ)
    (k : Fin K) (hp : ∀ i : Fin K, 0 ≤ p i) (hβ : 0 < β k) (hκ : 0 ≤ κ k)
    (hR : ∀ i : Fin K, 0 ≤ ((beamOuterMatrix G (w i) * R).trace).re) :
    0 ≤ closedFormSINR p β κ σ h_LoS R G w k :=
  closedFormSINR_def .. ▸ div_nonneg (sinrNumerator_nonneg h_LoS G w k (hp k) hκ)
    (sinrDenominator_nonneg σ h_LoS R G w k hp hβ hκ hR)

/-- Non-negativity of the joint objective $f(\boldsymbol{\phi}, \mathbf{p})$. -/
theorem jointObjective_nonneg {K L N : ℕ} {p β κ : Fin K → ℝ} (σ : Fin K → ℝ)
    (h_LoS : Fin K → Fin N → ℂ) (R : Matrix (Fin N) (Fin N) ℂ)
    (W : Fin L → Matrix (Fin N) (Fin N) ℂ) (w : Fin K → Fin N → ℂ) (ϕ : Fin L → Fin N → ℂ)
    (hp : ∀ i : Fin K, 0 ≤ p i) (hβ : ∀ k : Fin K, 0 < β k) (hκ : ∀ k : Fin K, 0 ≤ κ k)
    (hR : ∀ i : Fin K, 0 ≤ ((beamOuterMatrix (simMatrix ϕ W) (w i) * R).trace).re) :
    0 ≤ jointObjective β κ σ h_LoS R W w ϕ p := by
  rw [jointObjective_eq_sumSpectralEfficiency]
  exact sumSpectralEfficiency_nonneg fun k ↦
    closedFormSINR_nonneg σ h_LoS R (simMatrix ϕ W) w k hp (hβ k) (hκ k) hR

/-- Non-negativity of the joint objective $f(\boldsymbol{\phi}, \mathbf{p})$ when
$\mathbf{R} \succeq \mathbf{0}$. -/
theorem jointObjective_nonneg_of_posSemidef {K L N : ℕ} {p β κ : Fin K → ℝ} (σ : Fin K → ℝ)
    (h_LoS : Fin K → Fin N → ℂ) {R : Matrix (Fin N) (Fin N) ℂ}
    (W : Fin L → Matrix (Fin N) (Fin N) ℂ) (w : Fin K → Fin N → ℂ) (ϕ : Fin L → Fin N → ℂ)
    (hp : ∀ i : Fin K, 0 ≤ p i) (hβ : ∀ k : Fin K, 0 < β k) (hκ : ∀ k : Fin K, 0 ≤ κ k)
    (hR : R.PosSemidef) : 0 ≤ jointObjective β κ σ h_LoS R W w ϕ p :=
  jointObjective_nonneg σ h_LoS R W w ϕ hp hβ hκ
    fun i ↦ trace_beamOuterMatrix_mul_posSemidef_nonneg _ (w i) hR

/-- Uniform upper bound on `jointObjective` over all unit-modulus phase configurations
and feasible power vectors with total power $\le P_{\mathrm{T}}$ (`LargeSIMRateDouble.tex:221`). -/
noncomputable def jointObjectiveUpperBound {K L N : ℕ} (β κ σ : Fin K → ℝ)
    (h_LoS : Fin K → Fin N → ℂ) (W : Fin L → Matrix (Fin N) (Fin N) ℂ)
    (w : Fin K → Fin N → ℂ) (P_T : ℝ) : ℝ :=
  ∑ k : Fin K, Real.logb 2 (1 +
    (P_T * κ k * (vecNormSq (h_LoS k) * (simEnergyGainBound W * vecNormSq (w k)))) /
      ((σ k ^ 2 * (1 + κ k)) / β k))

theorem jointObjectiveUpperBound_def {K L N : ℕ} (β κ σ : Fin K → ℝ)
    (h_LoS : Fin K → Fin N → ℂ) (W : Fin L → Matrix (Fin N) (Fin N) ℂ)
    (w : Fin K → Fin N → ℂ) (P_T : ℝ) :
    jointObjectiveUpperBound β κ σ h_LoS W w P_T = ∑ k : Fin K, Real.logb 2 (1 +
      (P_T * κ k * (vecNormSq (h_LoS k) * (simEnergyGainBound W * vecNormSq (w k)))) /
        ((σ k ^ 2 * (1 + κ k)) / β k)) := by
  rw [jointObjectiveUpperBound]

private lemma effectiveChannel_normSq_le_bound {L N : ℕ} {ϕ : Fin L → Fin N → ℂ}
    (hϕ : IsUnitModulusSIM ϕ) (W : Fin L → Matrix (Fin N) (Fin N) ℂ) (h w : Fin N → ℂ) :
    Complex.normSq (effectiveChannel h (simMatrix ϕ W) w) ≤
      vecNormSq h * (simEnergyGainBound W * vecNormSq w) := by
  rw [effectiveChannel_def]
  calc Complex.normSq (star h ⬝ᵥ (simMatrix ϕ W *ᵥ w))
      ≤ vecNormSq (star h) * vecNormSq (simMatrix ϕ W *ᵥ w) := normSq_dotProduct_le _ _
    _ = vecNormSq h * vecNormSq (simMatrix ϕ W *ᵥ w) := by
        simp [vecNormSq_def, Complex.normSq_conj]
    _ ≤ vecNormSq h * (simEnergyGainBound W * vecNormSq w) :=
        mul_le_mul_of_nonneg_left (vecNormSq_simMatrix_mulVec_le hϕ W w) (vecNormSq_nonneg h)

/-- Uniform upper bound on each user's SINR $\gamma_k$ over `IsUnitModulusSIM ϕ` and
`IsFeasiblePowerLe p P_T`. -/
theorem closedFormSINR_le_upperBound {K L N : ℕ} {β κ σ : Fin K → ℝ}
    (h_LoS : Fin K → Fin N → ℂ) {R : Matrix (Fin N) (Fin N) ℂ}
    (W : Fin L → Matrix (Fin N) (Fin N) ℂ) (w : Fin K → Fin N → ℂ)
    {ϕ : Fin L → Fin N → ℂ} {p : Fin K → ℝ} {P_T : ℝ}
    (hϕ : IsUnitModulusSIM ϕ) (hp : IsFeasiblePowerLe p P_T)
    (hβ : ∀ k : Fin K, 0 < β k) (hκ : ∀ k : Fin K, 0 ≤ κ k)
    (hσ : ∀ k : Fin K, σ k ≠ 0) (hR : R.PosSemidef) (k : Fin K) :
    closedFormSINR p β κ σ h_LoS R (simMatrix ϕ W) w k ≤
      (P_T * κ k * (vecNormSq (h_LoS k) * (simEnergyGainBound W * vecNormSq (w k)))) /
        ((σ k ^ 2 * (1 + κ k)) / β k) := by
  have hpk : p k ≤ P_T :=
    (Finset.single_le_sum (fun i _ ↦ hp.2 i) (Finset.mem_univ k)).trans hp.1
  have hnum_le : sinrNumerator p κ h_LoS (simMatrix ϕ W) w k ≤
      P_T * κ k * (vecNormSq (h_LoS k) * (simEnergyGainBound W * vecNormSq (w k))) := by
    rw [sinrNumerator_def]
    refine mul_le_mul (mul_le_mul hpk le_rfl (hκ k) (by linarith [hp.2 k]))
      (effectiveChannel_normSq_le_bound hϕ W (h_LoS k) (w k))
      (Complex.normSq_nonneg _) (mul_nonneg (by linarith [hp.2 k]) (hκ k))
  have hnoise_pos : 0 < (σ k ^ 2 * (1 + κ k)) / β k :=
    div_pos (mul_pos (sq_pos_of_ne_zero (hσ k)) (by linarith [hκ k])) (hβ k)
  have hden_ge : (σ k ^ 2 * (1 + κ k)) / β k ≤
      sinrDenominator p β κ σ h_LoS R (simMatrix ϕ W) w k := by
    rw [sinrDenominator_def]
    have h1 : 0 ≤ ∑ i : Fin K, p i * ((beamOuterMatrix (simMatrix ϕ W) (w i) * R).trace).re :=
      Finset.sum_nonneg fun i _ ↦
        mul_nonneg (hp.2 i) (trace_beamOuterMatrix_mul_posSemidef_nonneg _ (w i) hR)
    have h2 : 0 ≤ ∑ i ∈ Finset.univ.erase k, p i * κ k *
        (star (h_LoS k) ⬝ᵥ (beamOuterMatrix (simMatrix ϕ W) (w i) *ᵥ h_LoS k)).re :=
      Finset.sum_nonneg fun i _ ↦ by
        rw [quadraticForm_beamOuterMatrix_re]
        exact mul_nonneg (mul_nonneg (hp.2 i) (hκ k)) (Complex.normSq_nonneg _)
    linarith
  rw [closedFormSINR_def]
  exact div_le_div₀
    (mul_nonneg (mul_nonneg (by linarith [hp.2 k]) (hκ k))
      (mul_nonneg (vecNormSq_nonneg _)
        (mul_nonneg (simEnergyGainBound_nonneg W) (vecNormSq_nonneg _))))
    hnum_le hnoise_pos hden_ge

/-- Uniform upper bound on the joint sum spectral efficiency `jointObjective` over all
unit-modulus phase shifts and feasible powers (`LargeSIMRateDouble.tex:221`). -/
theorem jointObjective_le_upperBound {K L N : ℕ} {β κ σ : Fin K → ℝ}
    (h_LoS : Fin K → Fin N → ℂ) {R : Matrix (Fin N) (Fin N) ℂ}
    (W : Fin L → Matrix (Fin N) (Fin N) ℂ) (w : Fin K → Fin N → ℂ)
    {ϕ : Fin L → Fin N → ℂ} {p : Fin K → ℝ} {P_T : ℝ}
    (hϕ : IsUnitModulusSIM ϕ) (hp : IsFeasiblePowerLe p P_T)
    (hβ : ∀ k : Fin K, 0 < β k) (hκ : ∀ k : Fin K, 0 ≤ κ k)
    (hσ : ∀ k : Fin K, σ k ≠ 0) (hR : R.PosSemidef) :
    jointObjective β κ σ h_LoS R W w ϕ p ≤
      jointObjectiveUpperBound β κ σ h_LoS W w P_T := by
  rw [jointObjective_eq_sumSpectralEfficiency, sumSpectralEfficiency_def,
    jointObjectiveUpperBound_def]
  refine Finset.sum_le_sum fun k _ ↦ Real.logb_le_logb_of_le one_lt_two ?_ ?_
  · have hsinr := closedFormSINR_nonneg σ h_LoS R (simMatrix ϕ W) w k hp.2 (hβ k) (hκ k)
      fun i ↦ trace_beamOuterMatrix_mul_posSemidef_nonneg _ (w i) hR
    linarith
  · linarith [closedFormSINR_le_upperBound h_LoS W w hϕ hp hβ hκ hσ hR k]

/-- Single-step monotonicity of Alternating Optimization (AO) (`LargeSIMRateDouble.tex:220-221`). -/
theorem ao_step_monotone {K L N : ℕ} (β κ σ : Fin K → ℝ) (h_LoS : Fin K → Fin N → ℂ)
    (R : Matrix (Fin N) (Fin N) ℂ) (W : Fin L → Matrix (Fin N) (Fin N) ℂ)
    (w : Fin K → Fin N → ℂ) {ϕ₀ ϕ₁ : Fin L → Fin N → ℂ} {p₀ p₁ : Fin K → ℝ}
    (h_sim : jointObjective β κ σ h_LoS R W w ϕ₀ p₀ ≤ jointObjective β κ σ h_LoS R W w ϕ₁ p₀)
    (h_pow : jointObjective β κ σ h_LoS R W w ϕ₁ p₀ ≤ jointObjective β κ σ h_LoS R W w ϕ₁ p₁) :
    jointObjective β κ σ h_LoS R W w ϕ₀ p₀ ≤ jointObjective β κ σ h_LoS R W w ϕ₁ p₁ :=
  le_trans h_sim h_pow

/-- Trajectory monotonicity of Alternating Optimization (`LargeSIMRateDouble.tex:220-221`). -/
theorem ao_sequence_monotone {K L N : ℕ} (β κ σ : Fin K → ℝ) (h_LoS : Fin K → Fin N → ℂ)
    (R : Matrix (Fin N) (Fin N) ℂ) (W : Fin L → Matrix (Fin N) (Fin N) ℂ)
    (w : Fin K → Fin N → ℂ) (ϕ_seq : ℕ → Fin L → Fin N → ℂ) (p_seq : ℕ → Fin K → ℝ)
    (h_sim : ∀ t : ℕ, jointObjective β κ σ h_LoS R W w (ϕ_seq t) (p_seq t) ≤
      jointObjective β κ σ h_LoS R W w (ϕ_seq (t + 1)) (p_seq t))
    (h_pow : ∀ t : ℕ, jointObjective β κ σ h_LoS R W w (ϕ_seq (t + 1)) (p_seq t) ≤
      jointObjective β κ σ h_LoS R W w (ϕ_seq (t + 1)) (p_seq (t + 1))) :
    Monotone (fun t ↦ jointObjective β κ σ h_LoS R W w (ϕ_seq t) (p_seq t)) :=
  monotone_nat_of_le_succ fun t ↦ ao_step_monotone β κ σ h_LoS R W w (h_sim t) (h_pow t)

/-- **AO convergence theorem (`LargeSIMRateDouble.tex:220-221`)**: any monotone sequence of
feasible AO iterates converges to a finite limit bounded above by `jointObjectiveUpperBound`. -/
theorem ao_sequence_tendsto {K L N : ℕ} {β κ σ : Fin K → ℝ} (h_LoS : Fin K → Fin N → ℂ)
    {R : Matrix (Fin N) (Fin N) ℂ} (W : Fin L → Matrix (Fin N) (Fin N) ℂ)
    (w : Fin K → Fin N → ℂ) (ϕ_seq : ℕ → Fin L → Fin N → ℂ) (p_seq : ℕ → Fin K → ℝ)
    {P_T : ℝ} (h_feas : ∀ t : ℕ, IsFeasibleJointConfig (ϕ_seq t) (p_seq t) P_T)
    (h_sim : ∀ t : ℕ, jointObjective β κ σ h_LoS R W w (ϕ_seq t) (p_seq t) ≤
      jointObjective β κ σ h_LoS R W w (ϕ_seq (t + 1)) (p_seq t))
    (h_pow : ∀ t : ℕ, jointObjective β κ σ h_LoS R W w (ϕ_seq (t + 1)) (p_seq t) ≤
      jointObjective β κ σ h_LoS R W w (ϕ_seq (t + 1)) (p_seq (t + 1)))
    (hβ : ∀ k : Fin K, 0 < β k) (hκ : ∀ k : Fin K, 0 ≤ κ k)
    (hσ : ∀ k : Fin K, σ k ≠ 0) (hR : R.PosSemidef) :
    ∃ f_lim : ℝ,
      Filter.Tendsto (fun t ↦ jointObjective β κ σ h_LoS R W w (ϕ_seq t) (p_seq t))
        Filter.atTop (𝓝 f_lim) ∧
      (∀ t : ℕ, jointObjective β κ σ h_LoS R W w (ϕ_seq t) (p_seq t) ≤ f_lim) ∧
      f_lim ≤ jointObjectiveUpperBound β κ σ h_LoS W w P_T := by
  let seq : ℕ → ℝ := fun t ↦ jointObjective β κ σ h_LoS R W w (ϕ_seq t) (p_seq t)
  let B : ℝ := jointObjectiveUpperBound β κ σ h_LoS W w P_T
  have hmono : Monotone seq := ao_sequence_monotone β κ σ h_LoS R W w ϕ_seq p_seq h_sim h_pow
  have hleB : ∀ t : ℕ, seq t ≤ B := fun t ↦
    jointObjective_le_upperBound h_LoS W w (h_feas t).1 (h_feas t).2.to_le hβ hκ hσ hR
  have hbdd : BddAbove (Set.range seq) := by
    refine ⟨B, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact hleB t
  refine ⟨⨆ t, seq t, tendsto_atTop_ciSup hmono hbdd, fun t ↦ le_ciSup hbdd t, ?_⟩
  exact ciSup_le hleB

/-! ### 2. Section IV.B — Metric Projection $P_{\Phi_l}$, PGA Step, and Quadratic Surrogate -/

/-- Scalar unit-modulus projection onto the unit circle (`LargeSIMRateDouble.tex:244`, Eq. (14)). -/
noncomputable def unitModulusProjScalar (θ_default : ℝ) (u : ℂ) : ℂ :=
  if u ≠ 0 then u / (‖u‖ : ℂ) else phaseCoeff θ_default

theorem unitModulusProjScalar_def (θ_default : ℝ) (u : ℂ) :
    unitModulusProjScalar θ_default u = if u ≠ 0 then u / (‖u‖ : ℂ) else phaseCoeff θ_default := by
  rw [unitModulusProjScalar]

@[simp]
theorem unitModulusProjScalar_zero (θ : ℝ) :
    unitModulusProjScalar θ 0 = phaseCoeff θ := by
  simp [unitModulusProjScalar_def]

theorem unitModulusProjScalar_of_ne_zero (θ : ℝ) {u : ℂ} (hu : u ≠ 0) :
    unitModulusProjScalar θ u = u / (‖u‖ : ℂ) := by
  simp [unitModulusProjScalar_def, hu]

/-- Every scalar output of the unit-modulus projection Eq. (14) lies on the unit circle. -/
@[simp]
theorem norm_unitModulusProjScalar (θ : ℝ) (u : ℂ) : ‖unitModulusProjScalar θ u‖ = 1 := by
  rw [unitModulusProjScalar_def]
  split_ifs with hu
  · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg u)]
    exact div_self (norm_ne_zero_iff.mpr hu)
  · exact norm_phaseCoeff θ

theorem unitModulusProjScalar_eq_self (θ : ℝ) {u : ℂ} (hu : ‖u‖ = 1) :
    unitModulusProjScalar θ u = u := by
  have hne : u ≠ 0 := by rw [← norm_ne_zero_iff, hu]; exact one_ne_zero
  rw [unitModulusProjScalar_of_ne_zero θ hne, hu, Complex.ofReal_one, div_one]

/-- Euclidean optimality of the scalar unit-modulus projection Eq. (14): for any $z \in \mathbb{C}$
with $|z| = 1$, $|P(u) - u|^2 \le |z - u|^2$. -/
theorem unitModulusProjScalar_minimizes_dist (θ_default : ℝ) (u : ℂ) {z : ℂ} (hz : ‖z‖ = 1) :
    Complex.normSq (unitModulusProjScalar θ_default u - u) ≤ Complex.normSq (z - u) := by
  have hexp (x : ℂ) (hx : ‖x‖ = 1) :
      Complex.normSq (x - u) = 1 + Complex.normSq u - 2 * (x * star u).re := by
    rw [show x - u = x + (-u) by ring, Complex.normSq_add, Complex.normSq_neg,
      Complex.normSq_eq_norm_sq x, hx, one_pow]
    simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, RCLike.star_def,
      Complex.conj_re, Complex.conj_im]
    ring
  rw [hexp (unitModulusProjScalar θ_default u) (norm_unitModulusProjScalar θ_default u), hexp z hz]
  have hre : (z * star u).re ≤ (unitModulusProjScalar θ_default u * star u).re := by
    by_cases hu : u = 0
    · simp [hu]
    · have hnorm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
      have hproj : (unitModulusProjScalar θ_default u * star u).re = ‖u‖ := by
        rw [unitModulusProjScalar_of_ne_zero θ_default hu, div_mul_eq_mul_div, RCLike.star_def,
          Complex.mul_conj, ← Complex.ofReal_div, Complex.ofReal_re, Complex.normSq_eq_norm_sq,
          sq, mul_div_cancel_right₀ _ hnorm_pos.ne']
      rw [hproj]
      exact (Complex.re_le_norm _).trans (by rw [norm_mul, norm_star, hz, one_mul])
  linarith

/-- Vector unit-modulus projection $P_{\Phi_l} : \mathbb{C}^N \to \Phi_l$
(`LargeSIMRateDouble.tex:244`, Eq. (14)). -/
noncomputable def unitModulusProj {N : ℕ} (θ_default : Fin N → ℝ) (u : Fin N → ℂ) : Fin N → ℂ :=
  fun n ↦ unitModulusProjScalar (θ_default n) (u n)

theorem unitModulusProj_def {N : ℕ} (θ_default : Fin N → ℝ) (u : Fin N → ℂ) :
    unitModulusProj θ_default u = fun n ↦ unitModulusProjScalar (θ_default n) (u n) := by
  funext n; rw [unitModulusProj]

@[simp]
theorem unitModulusProj_apply {N : ℕ} (θ_default : Fin N → ℝ) (u : Fin N → ℂ) (n : Fin N) :
    unitModulusProj θ_default u n = unitModulusProjScalar (θ_default n) (u n) := by
  rw [unitModulusProj]

/-- The vector projection $P_{\Phi_l}(\mathbf{u}_l)$ satisfies `IsUnitModulusVec`. -/
theorem isUnitModulusVec_unitModulusProj {N : ℕ} (θ_default : Fin N → ℝ) (u : Fin N → ℂ) :
    IsUnitModulusVec (unitModulusProj θ_default u) :=
  fun n ↦ norm_unitModulusProjScalar (θ_default n) (u n)

/-- The projection $P_{\Phi_l}$ fixes every vector already satisfying $|\phi_n^l| = 1$. -/
theorem unitModulusProj_eq_self {N : ℕ} (θ_default : Fin N → ℝ)
    {u : Fin N → ℂ} (hu : IsUnitModulusVec u) : unitModulusProj θ_default u = u :=
  funext fun n ↦ unitModulusProjScalar_eq_self (θ_default n) (hu n)

/-- Euclidean metric projection property of $P_{\Phi_l}$ (Eq. (14)): for any
$\mathbf{x} \in \Phi_l$, $\|P_{\Phi_l}(\mathbf{u}) - \mathbf{u}\|_2^2 \le
\|\mathbf{x} - \mathbf{u}\|_2^2$. -/
theorem unitModulusProj_minimizes_normSq {N : ℕ} (θ_default : Fin N → ℝ) (u : Fin N → ℂ)
    {x : Fin N → ℂ} (hx : IsUnitModulusVec x) :
    vecNormSq (unitModulusProj θ_default u - u) ≤ vecNormSq (x - u) :=
  Finset.sum_le_sum fun n _ ↦ unitModulusProjScalar_minimizes_dist (θ_default n) (u n) (hx n)

/-- Projected gradient ascent (PGA) step (`LargeSIMRateDouble.tex:255`, Eq. (15)). -/
noncomputable def pgaStep {N : ℕ} (θ_default : Fin N → ℝ)
    (ϕ_l grad_l : Fin N → ℂ) (μ : ℝ) : Fin N → ℂ :=
  unitModulusProj θ_default (ϕ_l + (μ : ℂ) • grad_l)

theorem pgaStep_def {N : ℕ} (θ_default : Fin N → ℝ)
    (ϕ_l grad_l : Fin N → ℂ) (μ : ℝ) :
    pgaStep θ_default ϕ_l grad_l μ = unitModulusProj θ_default (ϕ_l + (μ : ℂ) • grad_l) := by
  rw [pgaStep]

@[simp]
theorem pgaStep_apply {N : ℕ} (θ_default : Fin N → ℝ)
    (ϕ_l grad_l : Fin N → ℂ) (μ : ℝ) (n : Fin N) :
    pgaStep θ_default ϕ_l grad_l μ n =
      unitModulusProjScalar (θ_default n) (ϕ_l n + (μ : ℂ) * grad_l n) := by
  rw [pgaStep_def, unitModulusProj_apply]; rfl

/-- Every PGA update $\boldsymbol{\phi}_l^{i+1}$ satisfies `IsUnitModulusVec`. -/
theorem isUnitModulusVec_pgaStep {N : ℕ} (θ_default : Fin N → ℝ)
    (ϕ_l grad_l : Fin N → ℂ) (μ : ℝ) : IsUnitModulusVec (pgaStep θ_default ϕ_l grad_l μ) := by
  rw [pgaStep_def]; exact isUnitModulusVec_unitModulusProj θ_default _

/-- Updating layer $l$ via `pgaStep` preserves `IsUnitModulusSIM`. -/
theorem isUnitModulusSIM_update_pgaStep {L N : ℕ} {ϕ : Fin L → Fin N → ℂ}
    (hϕ : IsUnitModulusSIM ϕ) (l : Fin L) (θ_default : Fin N → ℝ) (grad_l : Fin N → ℂ) (μ : ℝ) :
    IsUnitModulusSIM (Function.update ϕ l (pgaStep θ_default (ϕ l) grad_l μ)) := by
  intro l'
  by_cases h : l' = l
  · subst h; rw [Function.update_self]; exact isUnitModulusVec_pgaStep θ_default (ϕ l') grad_l μ
  · rw [Function.update_of_ne h]; exact hϕ l'

/-- Armijo-Goldstein backtracking step size $\mu_i = L_i \kappa^{m_i}$
(`LargeSIMRateDouble.tex:257`). -/
def armijoStepSize (L_i κ : ℝ) (m_i : ℕ) : ℝ := L_i * κ ^ m_i

theorem armijoStepSize_def (L_i κ : ℝ) (m_i : ℕ) :
    armijoStepSize L_i κ m_i = L_i * κ ^ m_i := by
  rw [armijoStepSize]

theorem armijoStepSize_pos {L_i κ : ℝ} (hL : 0 < L_i) (hκ : 0 < κ) (m_i : ℕ) :
    0 < armijoStepSize L_i κ m_i := by
  rw [armijoStepSize_def]; exact mul_pos hL (pow_pos hκ m_i)

theorem armijoStepSize_anti {L_i κ : ℝ} (hL : 0 ≤ L_i) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) :
    Antitone (armijoStepSize L_i κ) :=
  fun _ _ hm ↦ by
    rw [armijoStepSize_def, armijoStepSize_def]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hκ0 hκ1 hm) hL

/-- Real Wirtinger inner product $\langle \mathbf{u}, \mathbf{v} \rangle =
2 \, \mathrm{Re}(\mathbf{u}^{\mathsf{H}} \mathbf{v})$ on $\mathbb{C}^N$ pairing the
conjugate-Wirtinger gradient $\nabla_{\boldsymbol{\phi}_l} f =
\frac{\partial f}{\partial \boldsymbol{\phi}_l^*}$ with the directional Fréchet differential
$df(\boldsymbol{\delta}) = 2\,\mathrm{Re}(\nabla_{\boldsymbol{\phi}_l} f^{\mathsf{T}}
\boldsymbol{\delta}^*)$ (`LargeSIMRateDouble.tex:264`, Eq. (17)). -/
def complexVecInner {N : ℕ} (u v : Fin N → ℂ) : ℝ := 2 * (star u ⬝ᵥ v).re

theorem complexVecInner_def {N : ℕ} (u v : Fin N → ℂ) :
    complexVecInner u v = 2 * (star u ⬝ᵥ v).re := by
  rw [complexVecInner]

@[simp]
theorem complexVecInner_zero_right {N : ℕ} (u : Fin N → ℂ) :
    complexVecInner u 0 = 0 := by simp [complexVecInner_def]

@[simp]
theorem complexVecInner_zero_left {N : ℕ} (v : Fin N → ℂ) :
    complexVecInner 0 v = 0 := by simp [complexVecInner_def]

/-- Exact equivalence between the Wirtinger inner product `complexVecInner g δ` and the real
Fréchet linear map `wirtingerRealLinearMap g δ`. -/
theorem complexVecInner_eq_wirtingerRealLinearMap {N : ℕ} (g δ : Fin N → ℂ) :
    complexVecInner g δ = wirtingerRealLinearMap g δ := by
  rw [complexVecInner_def, wirtingerRealLinearMap_apply]
  have hre : (star g ⬝ᵥ δ).re = (g ⬝ᵥ star δ).re := by
    rw [← Complex.conj_re (g ⬝ᵥ star δ), ← RCLike.star_def]
    congr 1
    simp only [dotProduct, star_sum, star_mul, star_star, Pi.star_apply, mul_comm]
  rw [hre]

/-- Quadratic approximation $Q_\mu(\boldsymbol{\phi}_l; \mathbf{x})$
(`LargeSIMRateDouble.tex:264`, Eq. (17)). -/
noncomputable def quadraticApprox {N : ℕ} (f_val : ℝ) (grad_l ϕ_l x : Fin N → ℂ)
    (μ : ℝ) : ℝ :=
  f_val + complexVecInner grad_l (x - ϕ_l) - (1 / μ) * vecNormSq (x - ϕ_l)

theorem quadraticApprox_def {N : ℕ} (f_val : ℝ) (grad_l ϕ_l x : Fin N → ℂ) (μ : ℝ) :
    quadraticApprox f_val grad_l ϕ_l x μ =
      f_val + complexVecInner grad_l (x - ϕ_l) - (1 / μ) * vecNormSq (x - ϕ_l) := by
  rw [quadraticApprox]

@[simp]
theorem quadraticApprox_self {N : ℕ} (f_val : ℝ) (grad_l ϕ_l : Fin N → ℂ) (μ : ℝ) :
    quadraticApprox f_val grad_l ϕ_l ϕ_l μ = f_val := by
  simp [quadraticApprox_def]

/-- Completing the square for the quadratic surrogate $Q_\mu(\boldsymbol{\phi}_l; \mathbf{x})$:
$$Q_\mu(\boldsymbol{\phi}_l; \mathbf{x}) = f(\boldsymbol{\phi}_l) +
\mu \|\nabla_{\boldsymbol{\phi}_l} f\|_2^2 - \frac{1}{\mu}
\|\mathbf{x} - (\boldsymbol{\phi}_l + \mu \nabla_{\boldsymbol{\phi}_l} f)\|_2^2.$$ -/
theorem quadraticApprox_eq_normSq_sub {N : ℕ} (f_val : ℝ) (grad_l ϕ_l x : Fin N → ℂ)
    {μ : ℝ} (hμ : μ ≠ 0) :
    quadraticApprox f_val grad_l ϕ_l x μ = f_val + μ * vecNormSq grad_l -
      (1 / μ) * vecNormSq (x - (ϕ_l + (μ : ℂ) • grad_l)) := by
  let d : Fin N → ℂ := x - ϕ_l
  have hdiff : x - (ϕ_l + (μ : ℂ) • grad_l) = d - (μ : ℂ) • grad_l := by dsimp [d]; abel
  have hnorm : vecNormSq (d - (μ : ℂ) • grad_l) =
      vecNormSq d - μ * complexVecInner grad_l d + μ ^ 2 * vecNormSq grad_l := by
    simp only [vecNormSq_def, complexVecInner_def, dotProduct, Pi.sub_apply, Pi.smul_apply,
      Pi.star_apply, smul_eq_mul, Complex.re_sum]
    have hterm (n : Fin N) :
        Complex.normSq (d n - (μ : ℂ) * grad_l n) = Complex.normSq (d n) -
          μ * (2 * (star (grad_l n) * d n).re) + μ ^ 2 * Complex.normSq (grad_l n) := by
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, RCLike.star_def,
        Complex.conj_re, Complex.conj_im]
      ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [quadraticApprox_def, hdiff, hnorm]
  change f_val + complexVecInner grad_l d - (1 / μ) * vecNormSq d = _
  field_simp [hμ]
  ring

/-- **Global surrogate optimality of the PGA step (`LargeSIMRateDouble.tex:255,264`)**:
for any $\mu > 0$, `pgaStep θ_default ϕ_l grad_l μ` maximizes `quadraticApprox f_val grad_l ϕ_l · μ`
over all $\mathbf{x} \in \Phi_l$. -/
theorem pgaStep_maximizes_quadraticApprox {N : ℕ} (f_val : ℝ) (θ_default : Fin N → ℝ)
    (grad_l ϕ_l x : Fin N → ℂ) {μ : ℝ} (hμ : 0 < μ) (hx : IsUnitModulusVec x) :
    quadraticApprox f_val grad_l ϕ_l x μ ≤
      quadraticApprox f_val grad_l ϕ_l (pgaStep θ_default ϕ_l grad_l μ) μ := by
  rw [quadraticApprox_eq_normSq_sub f_val grad_l ϕ_l x hμ.ne',
    quadraticApprox_eq_normSq_sub f_val grad_l ϕ_l (pgaStep θ_default ϕ_l grad_l μ) hμ.ne',
    pgaStep_def]
  have hproj := unitModulusProj_minimizes_normSq θ_default (ϕ_l + (μ : ℂ) • grad_l) hx
  have h1μ : 0 ≤ 1 / μ := div_nonneg zero_le_one hμ.le
  linarith [mul_le_mul_of_nonneg_left hproj h1μ]

/-- Every PGA candidate achieves surrogate value at least $f(\boldsymbol{\phi}_l)$ whenever
$\boldsymbol{\phi}_l \in \Phi_l$ and $\mu > 0$. -/
theorem quadraticApprox_pgaStep_ge {N : ℕ} (f_val : ℝ) (θ_default : Fin N → ℝ)
    (grad_l ϕ_l : Fin N → ℂ) {μ : ℝ} (hμ : 0 < μ) (hϕ : IsUnitModulusVec ϕ_l) :
    f_val ≤ quadraticApprox f_val grad_l ϕ_l (pgaStep θ_default ϕ_l grad_l μ) μ := by
  have h := pgaStep_maximizes_quadraticApprox f_val θ_default grad_l ϕ_l ϕ_l hμ hϕ
  simpa using h

/-- Armijo-Goldstein backtracking acceptance condition
(`LargeSIMRateDouble.tex:260`, Eq. (16)). -/
def ArmijoCondition {N : ℕ} (f : (Fin N → ℂ) → ℝ) (θ_default : Fin N → ℝ)
    (ϕ_l grad_l : Fin N → ℂ) (L_i κ : ℝ) (m_i : ℕ) : Prop :=
  let μ := armijoStepSize L_i κ m_i
  let ϕ_next := pgaStep θ_default ϕ_l grad_l μ
  quadraticApprox (f ϕ_l) grad_l ϕ_l ϕ_next μ ≤ f ϕ_next

theorem armijoCondition_def {N : ℕ} (f : (Fin N → ℂ) → ℝ) (θ_default : Fin N → ℝ)
    (ϕ_l grad_l : Fin N → ℂ) (L_i κ : ℝ) (m_i : ℕ) :
    ArmijoCondition f θ_default ϕ_l grad_l L_i κ m_i ↔
      quadraticApprox (f ϕ_l) grad_l ϕ_l
          (pgaStep θ_default ϕ_l grad_l (armijoStepSize L_i κ m_i)) (armijoStepSize L_i κ m_i) ≤
        f (pgaStep θ_default ϕ_l grad_l (armijoStepSize L_i κ m_i)) :=
  Iff.rfl

/-- **Armijo ascent theorem**: any step satisfying `ArmijoCondition` at a unit-modulus vector
$\boldsymbol{\phi}_l \in \Phi_l$ with $L_i, \kappa > 0$ satisfies $f(\boldsymbol{\phi}_l) \le
f(\boldsymbol{\phi}_l^{\mathrm{next}})$. -/
theorem armijo_ascent {N : ℕ} {f : (Fin N → ℂ) → ℝ} {θ_default : Fin N → ℝ}
    {ϕ_l grad_l : Fin N → ℂ} {L_i κ : ℝ} {m_i : ℕ}
    (hϕ : IsUnitModulusVec ϕ_l) (hL : 0 < L_i) (hκ : 0 < κ)
    (harm : ArmijoCondition f θ_default ϕ_l grad_l L_i κ m_i) :
    f ϕ_l ≤ f (pgaStep θ_default ϕ_l grad_l (armijoStepSize L_i κ m_i)) :=
  (quadraticApprox_pgaStep_ge (f ϕ_l) θ_default grad_l ϕ_l
    (armijoStepSize_pos hL hκ m_i) hϕ).trans ((armijoCondition_def ..).mp harm)

/-! ### 3. Armijo-Goldstein Backtracking Termination on `layerObjective` -/

private lemma norm_sq_le_vecNormSq {N : ℕ} (v : Fin N → ℂ) :
    ‖v‖ ^ 2 ≤ vecNormSq v := by
  have hcomp (n : Fin N) : ‖v n‖ ≤ Real.sqrt (vecNormSq v) := by
    rw [← Real.sqrt_sq (norm_nonneg (v n))]
    refine Real.sqrt_le_sqrt ?_
    rw [← Complex.normSq_eq_norm_sq, vecNormSq_def]
    exact Finset.single_le_sum (fun m _ ↦ Complex.normSq_nonneg (v m)) (Finset.mem_univ n)
  have hnorm : ‖v‖ ≤ Real.sqrt (vecNormSq v) :=
    (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr hcomp
  calc ‖v‖ ^ 2 ≤ (Real.sqrt (vecNormSq v)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    _ = vecNormSq v := Real.sq_sqrt (vecNormSq_nonneg v)

private lemma mem_closedBall_one_of_isUnitModulusVec {N : ℕ} {x : Fin N → ℂ}
    (hx : IsUnitModulusVec x) : x ∈ Metric.closedBall (0 : Fin N → ℂ) 1 := by
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
  exact fun n ↦ (hx n).le

private lemma norm_clm_real_le_sum_basis {N : ℕ} (T : (Fin N → ℂ) →L[ℝ] ℝ) :
    ‖T‖ ≤ ∑ n : Fin N, (‖T (Pi.single n 1)‖ + ‖T (Pi.single n Complex.I)‖) := by
  have hnonneg : 0 ≤ ∑ n : Fin N, (‖T (Pi.single n 1)‖ + ‖T (Pi.single n Complex.I)‖) :=
    Finset.sum_nonneg fun _ _ ↦ add_nonneg (norm_nonneg _) (norm_nonneg _)
  refine ContinuousLinearMap.opNorm_le_bound T hnonneg fun u ↦ ?_
  have hu : u = ∑ n : Fin N,
      ((u n).re • (Pi.single n (1 : ℂ) : Fin N → ℂ) +
        (u n).im • (Pi.single n Complex.I : Fin N → ℂ)) := by
    ext k
    simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, Complex.real_smul,
      Finset.sum_add_distrib]
    rw [Finset.sum_eq_single k (fun n _ hn ↦ by simp [hn])
          (fun hk ↦ absurd (Finset.mem_univ k) hk),
        Finset.sum_eq_single k (fun n _ hn ↦ by simp [hn])
          (fun hk ↦ absurd (Finset.mem_univ k) hk)]
    simp only [Pi.single_eq_same, mul_one]
    exact (Complex.re_add_im (u k)).symm
  have hTu : T u = ∑ n : Fin N,
      ((u n).re * T (Pi.single n 1) + (u n).im * T (Pi.single n Complex.I)) := by
    conv_lhs => rw [hu]
    simp only [map_sum, map_add, map_smul, smul_eq_mul]
  rw [hTu]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun n _ ↦ ?_
  have hre : ‖(u n).re‖ ≤ ‖u‖ :=
    (Complex.abs_re_le_norm (u n)).trans (norm_le_pi_norm u n)
  have him : ‖(u n).im‖ ≤ ‖u‖ :=
    (Complex.abs_im_le_norm (u n)).trans (norm_le_pi_norm u n)
  calc ‖(u n).re * T (Pi.single n 1) + (u n).im * T (Pi.single n Complex.I)‖
      ≤ ‖(u n).re * T (Pi.single n 1)‖ + ‖(u n).im * T (Pi.single n Complex.I)‖ :=
        norm_add_le _ _
    _ = ‖(u n).re‖ * ‖T (Pi.single n 1)‖ + ‖(u n).im‖ * ‖T (Pi.single n Complex.I)‖ := by
        rw [norm_mul, norm_mul]
    _ ≤ ‖u‖ * ‖T (Pi.single n 1)‖ + ‖u‖ * ‖T (Pi.single n Complex.I)‖ :=
        add_le_add (mul_le_mul_of_nonneg_right hre (norm_nonneg _))
          (mul_le_mul_of_nonneg_right him (norm_nonneg _))
    _ = (‖T (Pi.single n 1)‖ + ‖T (Pi.single n Complex.I)‖) * ‖u‖ := by ring

private lemma coord_lipschitzOn_of_contDiff_two {N : ℕ} {f : (Fin N → ℂ) → ℝ}
    (hf : ContDiff ℝ 2 f) (v : Fin N → ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ Metric.closedBall (0 : Fin N → ℂ) 1,
      ∀ z ∈ Metric.closedBall (0 : Fin N → ℂ) 1,
        ‖fderiv ℝ f z v - fderiv ℝ f y v‖ ≤ C * ‖z - y‖ := by
  let s : Set (Fin N → ℂ) := Metric.closedBall 0 1
  have hs_conv : Convex ℝ s := convex_closedBall 0 1
  have hs_comp : IsCompact s := isCompact_closedBall 0 1
  let φ : (Fin N → ℂ) → ℝ := fun z ↦ fderiv ℝ f z v
  have hdf_c1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (m := 1) (by decide)
  have hφ_c1 : ContDiff ℝ 1 φ := (ContinuousLinearMap.apply ℝ ℝ v).contDiff.comp hdf_c1
  have hφ_diff : Differentiable ℝ φ := hφ_c1.differentiable one_ne_zero
  have hdφ_cont : Continuous (fderiv ℝ φ) := hφ_c1.continuous_fderiv one_ne_zero
  have hbound_vec (w : Fin N → ℂ) : ∃ B : ℝ, ∀ z ∈ s, ‖fderiv ℝ φ z w‖ ≤ B := by
    have hcont : Continuous fun z ↦ fderiv ℝ φ z w :=
      (ContinuousLinearMap.apply ℝ ℝ w).continuous.comp hdφ_cont
    exact hs_comp.exists_bound_of_continuousOn hcont.continuousOn
  choose B hB using fun w ↦ hbound_vec w
  let C := ∑ m : Fin N, (max (B (Pi.single m 1)) 0 + max (B (Pi.single m Complex.I)) 0)
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ add_nonneg (le_max_right _ _) (le_max_right _ _)
  refine ⟨C, hC, fun y hy z hz ↦ hs_conv.norm_image_sub_le_of_norm_fderiv_le
    (fun w _ ↦ hφ_diff w) (fun w hw ↦ (norm_clm_real_le_sum_basis (fderiv ℝ φ w)).trans
      (Finset.sum_le_sum fun m _ ↦ add_le_add ((hB _ w hw).trans (le_max_left _ _))
        ((hB _ w hw).trans (le_max_left _ _)))) hy hz⟩

private lemma contDiff_two_quadratic_error_bound {N : ℕ} {f : (Fin N → ℂ) → ℝ}
    (hf : ContDiff ℝ 2 f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y ∈ Metric.closedBall (0 : Fin N → ℂ) 1,
      ∀ x ∈ Metric.closedBall (0 : Fin N → ℂ) 1,
        |f x - f y - fderiv ℝ f y (x - y)| ≤ M * ‖x - y‖ ^ 2 := by
  let s : Set (Fin N → ℂ) := Metric.closedBall 0 1
  have hs_conv : Convex ℝ s := convex_closedBall 0 1
  have hf_diff : Differentiable ℝ f := hf.differentiable (by decide)
  choose C hC using fun v ↦ coord_lipschitzOn_of_contDiff_two hf v
  let M := ∑ n : Fin N, (C (Pi.single n 1) + C (Pi.single n Complex.I))
  have hM_nonneg : 0 ≤ M := Finset.sum_nonneg fun n _ ↦ add_nonneg (hC _).1 (hC _).1
  have hlip : ∀ y ∈ s, ∀ z ∈ s, ‖fderiv ℝ f z - fderiv ℝ f y‖ ≤ M * ‖z - y‖ := by
    intro y hy z hz
    calc ‖fderiv ℝ f z - fderiv ℝ f y‖
        ≤ ∑ n : Fin N, (‖(fderiv ℝ f z - fderiv ℝ f y) (Pi.single n 1)‖ +
            ‖(fderiv ℝ f z - fderiv ℝ f y) (Pi.single n Complex.I)‖) :=
          norm_clm_real_le_sum_basis _
      _ ≤ ∑ n : Fin N, (C (Pi.single n 1) * ‖z - y‖ + C (Pi.single n Complex.I) * ‖z - y‖) := by
          simp only [sub_apply]
          exact Finset.sum_le_sum fun n _ ↦
            add_le_add ((hC _).2 y hy z hz) ((hC _).2 y hy z hz)
      _ = M * ‖z - y‖ := by dsimp only [M]; simp only [Finset.sum_mul, add_mul]
  refine ⟨M, hM_nonneg, fun y hy x hx ↦ ?_⟩
  have hseg_sub : segment ℝ y x ⊆ s := hs_conv.segment_subset hy hx
  have hseg_bound : ∀ z ∈ segment ℝ y x, ‖fderiv ℝ f z - fderiv ℝ f y‖ ≤ M * ‖x - y‖ := by
    intro z hz
    calc ‖fderiv ℝ f z - fderiv ℝ f y‖ ≤ M * ‖z - y‖ := hlip y hy z (hseg_sub hz)
      _ ≤ M * ‖x - y‖ := mul_le_mul_of_nonneg_left (norm_sub_le_of_mem_segment hz) hM_nonneg
  have hres := (convex_segment y x).norm_image_sub_le_of_norm_fderiv_le'
    (fun w _ ↦ hf_diff w) hseg_bound (left_mem_segment ℝ y x) (right_mem_segment ℝ y x)
  rw [Real.norm_eq_abs] at hres
  exact hres.trans_eq (by ring)

/-- **Armijo backtracking termination theorem (`LargeSIMRateDouble.tex:257-266`)**:
for any valid channel/power parameters and unit-modulus phase configuration, there exists a
positive integer $m_i \ge 1$ satisfying `ArmijoCondition` on `layerObjective`. -/
theorem exists_armijoCondition_layerObjective {K L N : ℕ} (β κ σ : Fin K → ℝ)
    (h_LoS : Fin K → Fin N → ℂ) (R : Matrix (Fin N) (Fin N) ℂ)
    (W : Fin L → Matrix (Fin N) (Fin N) ℂ) (w : Fin K → Fin N → ℂ)
    (ϕ : Fin L → Fin N → ℂ) (p : Fin K → ℝ) (l : Fin L) (θ_default : Fin N → ℝ)
    {L_i κ_step : ℝ} (hL : 0 < L_i) (hκ0 : 0 < κ_step) (hκ1 : κ_step < 1)
    (hp : ∀ i : Fin K, 0 ≤ p i) (hβ : ∀ k : Fin K, 0 < β k) (hκ : ∀ k : Fin K, 0 ≤ κ k)
    (hσ : ∀ k : Fin K, σ k ≠ 0) (hR_symm : Rᵀ = R) (hR : R.PosSemidef)
    (hϕ_l : IsUnitModulusVec (ϕ l)) :
    ∃ m_i : ℕ, 1 ≤ m_i ∧
      ArmijoCondition (layerObjective β κ σ h_LoS R W w ϕ p l) θ_default (ϕ l)
        (exactGradObjective p β κ σ h_LoS R (simMatrix ϕ W)
          (simUpperMatrix ϕ W l) (simLowerMatrix ϕ W l) w) L_i κ_step m_i := by
  let f := layerObjective β κ σ h_LoS R W w ϕ p l
  let g := exactGradObjective p β κ σ h_LoS R (simMatrix ϕ W)
    (simUpperMatrix ϕ W l) (simLowerMatrix ϕ W l) w
  have hf_c2 : ContDiff ℝ 2 f := contDiff_layerObjective β κ σ h_LoS R W w ϕ p l hp hβ hκ hσ hR
  have hI_pos : ∀ k : Fin K, 0 < sinrDenominator p β κ σ h_LoS R (simMatrix ϕ W) w k :=
    fun k ↦ sinrDenominator_pos_of_posSemidef h_LoS (simMatrix ϕ W) w k hp (hβ k) (hκ k)
      (hσ k) hR
  have hγ_pos : ∀ k : Fin K, 0 < 1 + closedFormSINR p β κ σ h_LoS R (simMatrix ϕ W) w k :=
    fun k ↦ by
      have h0 := closedFormSINR_nonneg σ h_LoS R (simMatrix ϕ W) w k hp (hβ k) (hκ k)
        fun i ↦ trace_beamOuterMatrix_mul_posSemidef_nonneg _ (w i) hR
      linarith
  have hf_fderiv : fderiv ℝ f (ϕ l) = wirtingerRealLinearMap g :=
    (hasFDerivAt_layerObjective β κ σ h_LoS R W w ϕ p l hR_symm hR.isHermitian.eq
      hI_pos hγ_pos).fderiv
  obtain ⟨M, hM_nonneg, hquad⟩ := contDiff_two_quadratic_error_bound hf_c2
  have h_tendsto : Filter.Tendsto (fun m : ℕ ↦ L_i * κ_step ^ m) Filter.atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hκ0.le hκ1).const_mul L_i
  have hev : ∀ᶠ m : ℕ in Filter.atTop, L_i * κ_step ^ m < 1 / (M + 1) :=
    h_tendsto.eventually (gt_mem_nhds (div_pos one_pos (by linarith)))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨m₀, hm₀⟩ := hev
  let m_i := max m₀ 1
  refine ⟨m_i, le_max_right m₀ 1, ?_⟩
  rw [armijoCondition_def]
  let μ := armijoStepSize L_i κ_step m_i
  let x := pgaStep θ_default (ϕ l) g μ
  have hμ_pos : 0 < μ := armijoStepSize_pos hL hκ0 m_i
  have hμ_le : μ ≤ 1 / (M + 1) := (hm₀ m_i (le_max_left m₀ 1)).le
  have hmul : μ * (M + 1) ≤ 1 := (le_div_iff₀ (by linarith)).mp hμ_le
  have hM_le_inv : M ≤ 1 / μ := by
    have hinv : M + 1 ≤ 1 / μ := (le_div_iff₀ hμ_pos).mpr (by linarith)
    linarith
  have herr := hquad (ϕ l) (mem_closedBall_one_of_isUnitModulusVec hϕ_l) x
    (mem_closedBall_one_of_isUnitModulusVec (isUnitModulusVec_pgaStep θ_default (ϕ l) g μ))
  have herr' : f (ϕ l) + complexVecInner g (x - ϕ l) - f x ≤ M * vecNormSq (x - ϕ l) := by
    have habs : f (ϕ l) + fderiv ℝ f (ϕ l) (x - ϕ l) - f x ≤ M * ‖x - ϕ l‖ ^ 2 := by
      have := (abs_le.mp herr).1; linarith
    rw [hf_fderiv, ← complexVecInner_eq_wirtingerRealLinearMap] at habs
    exact habs.trans (mul_le_mul_of_nonneg_left (norm_sq_le_vecNormSq (x - ϕ l)) hM_nonneg)
  have hstep : M * vecNormSq (x - ϕ l) ≤ (1 / μ) * vecNormSq (x - ϕ l) :=
    mul_le_mul_of_nonneg_right hM_le_inv (vecNormSq_nonneg (x - ϕ l))
  change quadraticApprox (f (ϕ l)) g (ϕ l) x μ ≤ f x
  rw [quadraticApprox_def]
  linarith

/-- **PGA Armijo backtracking ascent theorem on `layerObjective`**: selecting the minimal
integer $m_i \ge 1$ satisfying Eq. (16) produces a feasible unit-modulus update
$\boldsymbol{\phi}'$ with non-decreasing joint objective $f(\boldsymbol{\phi}, \mathbf{p}) \le
f(\boldsymbol{\phi}', \mathbf{p})$. -/
theorem exists_armijo_pga_ascent_layerObjective {K L N : ℕ} (β κ σ : Fin K → ℝ)
    (h_LoS : Fin K → Fin N → ℂ) (R : Matrix (Fin N) (Fin N) ℂ)
    (W : Fin L → Matrix (Fin N) (Fin N) ℂ) (w : Fin K → Fin N → ℂ)
    (ϕ : Fin L → Fin N → ℂ) (p : Fin K → ℝ) (l : Fin L) (θ_default : Fin N → ℝ)
    {L_i κ_step : ℝ} (hL : 0 < L_i) (hκ0 : 0 < κ_step) (hκ1 : κ_step < 1)
    (hp : ∀ i : Fin K, 0 ≤ p i) (hβ : ∀ k : Fin K, 0 < β k) (hκ : ∀ k : Fin K, 0 ≤ κ k)
    (hσ : ∀ k : Fin K, σ k ≠ 0) (hR_symm : Rᵀ = R) (hR : R.PosSemidef)
    (hϕ : IsUnitModulusSIM ϕ) :
    let g := exactGradObjective p β κ σ h_LoS R (simMatrix ϕ W)
      (simUpperMatrix ϕ W l) (simLowerMatrix ϕ W l) w
    ∃ m_i : ℕ, 1 ≤ m_i ∧
      ArmijoCondition (layerObjective β κ σ h_LoS R W w ϕ p l) θ_default (ϕ l) g
        L_i κ_step m_i ∧
      (∀ m' : ℕ, 1 ≤ m' → m' < m_i →
        ¬ ArmijoCondition (layerObjective β κ σ h_LoS R W w ϕ p l) θ_default (ϕ l) g
          L_i κ_step m') ∧
      IsUnitModulusSIM (Function.update ϕ l
        (pgaStep θ_default (ϕ l) g (armijoStepSize L_i κ_step m_i))) ∧
      jointObjective β κ σ h_LoS R W w ϕ p ≤
        jointObjective β κ σ h_LoS R W w (Function.update ϕ l
          (pgaStep θ_default (ϕ l) g (armijoStepSize L_i κ_step m_i))) p := by
  classical
  intro g
  let P : ℕ → Prop := fun m ↦ 1 ≤ m ∧
    ArmijoCondition (layerObjective β κ σ h_LoS R W w ϕ p l) θ_default (ϕ l) g L_i κ_step m
  have hex : ∃ m : ℕ, P m := exists_armijoCondition_layerObjective β κ σ h_LoS R W w ϕ p l
    θ_default hL hκ0 hκ1 hp hβ hκ hσ hR_symm hR (hϕ l)
  let m_i := Nat.find hex
  have hm_spec : P m_i := Nat.find_spec hex
  have hm_min : ∀ m' : ℕ, 1 ≤ m' → m' < m_i →
      ¬ ArmijoCondition (layerObjective β κ σ h_LoS R W w ϕ p l) θ_default (ϕ l) g L_i κ_step m' :=
    fun m' hm1 hmlt harm ↦ Nat.find_min hex hmlt ⟨hm1, harm⟩
  refine ⟨m_i, hm_spec.1, hm_spec.2, hm_min, isUnitModulusSIM_update_pgaStep hϕ l θ_default g _,
    ?_⟩
  have hasc := armijo_ascent (hϕ l) hL hκ0 hm_spec.2
  simpa only [layerObjective_def, layerObjective_self, Function.update_eq_self] using hasc

end Papers.arxiv_2405_18920
