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

public import Papers.arxiv_2405_18920.DownlinkSINR

import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# Transmit Power Optimization via Weighted MMSE (Section IV.C)

Formalizes Section IV.C ("Power Optimization", `LargeSIMRateDouble.tex:289-345`) of
`arXiv:2405.18920v1` under standard Lean axioms:

1. **Power Subproblem $(\mathcal{P}2)$, Yates Bridge, and Budget Equivalence**:
   `powerSignalCoeff`, `powerInterferenceCoeff`, `powerNoiseVar`, `linearFractionalSINR`
   Eqs. (22)–(23), equivalence to Eq. (8) (`closedFormSINR_eq_linearFractionalSINR`), genuine-SIM
   errata witness `counterexample_printedInterferenceCoeff_sinr_ne` for
   `printedPowerInterferenceCoeff`, Yates interference bridge (`simNormalizedInterference`,
   `linearFractionalSINR_eq_interferenceFunction_sinr`,
   `isStandardInterference_simNormalizedInterference`,
   `isStrictStandardInterference_simNormalizedInterference`), and equality-vs-inequality power
   budget equivalence (`isMax_sumSE_powerLe_implies_powerEq`, `sumSE_max_powerEq_iff_powerLe`).
2. **SISO Channel Eq. (24), Stochastic MSE Eq. (25), and MMSE Receiver Eq. (26)**:
   `sisoReceivedSignal`, `sisoEstimate`, `sisoMSEC`, `sisoMSE`, `Optimization.mmseAffine` bridge
   (`sisoMSEC_eq_mmseAffine`), stochastic derivation `integral_normSq_sisoEstimate_sub` under
   proper complex Gaussian noise, and `optimalReceiverCoeff` optimality.
3. **WMMSE Reformulation $(\mathcal{P}2.1)$ Eq. (27) and Sum-SE Equivalence**:
   `wmmseUserTerm` (`Optimization.wmseNat` bridge), `wmmseObjective`, `printedWmmseObjective`,
   `wmmse_min_iff_sumSE_max`, `wmmse_min_powerLe_iff_sumSE_max_powerEq`, and
   `printedWmmse_min_powerLe_iff_sumSE_max_powerEq`.
4. **Power Update Eq. (28), KKT Lagrange Multipliers, $K = 1$ Optimality, and Counterexample**:
   `wmmsePowerDenominator`, `unconstrainedPowerUpdate`, `closedFormPowerUpdate`,
   `unconstrainedPowerUpdate_minimizes_wmmse`, `lagrangePowerUpdate`, `wmmse_add_lam_sum_decomp`,
   `lagrangePowerUpdate_minimizes_wmmse_of_kkt`, `exists_lagrangePowerUpdate_optimal`,
   `closedFormPowerUpdate_k_one_minimizes_wmmse`, and genuine-SIM $K = 2$ counterexample
   `counterexample_closedFormPowerUpdate_sum_gt_totalPower`.
-/

public section

namespace Papers.arxiv_2405_18920

open Matrix Complex MeasureTheory ProbabilityTheory
open scoped Matrix BigOperators ComplexOrder

/-! ### 1. Power Subproblem $(\mathcal{P}2)$, Linear-Fractional SINR, and Yates Bridge -/

/-- Useful signal power coefficient $q_k = \kappa_k |\mathbf{h}_{k,\mathrm{LoS}}^{\mathsf{H}}
\mathbf{G} \mathbf{w}_k^1|^2$ of UE $k$ in Eq. (23) (`LargeSIMRateDouble.tex:304`). -/
noncomputable def powerSignalCoeff {K N : ℕ} (κ : Fin K → ℝ) (h_LoS : Fin K → Fin N → ℂ)
    (G : Matrix (Fin N) (Fin N) ℂ) (w : Fin K → Fin N → ℂ) (k : Fin K) : ℝ :=
  κ k * Complex.normSq (effectiveChannel (h_LoS k) G (w k))

theorem powerSignalCoeff_def {K N : ℕ} (κ : Fin K → ℝ) (h_LoS : Fin K → Fin N → ℂ)
    (G : Matrix (Fin N) (Fin N) ℂ) (w : Fin K → Fin N → ℂ) (k : Fin K) :
    powerSignalCoeff κ h_LoS G w k =
      κ k * Complex.normSq (effectiveChannel (h_LoS k) G (w k)) := by rw [powerSignalCoeff]

theorem powerSignalCoeff_nonneg {K N : ℕ} {κ : Fin K → ℝ} {k : Fin K} (hκ : 0 ≤ κ k)
    (h_LoS : Fin K → Fin N → ℂ) (G : Matrix (Fin N) (Fin N) ℂ) (w : Fin K → Fin N → ℂ) :
    0 ≤ powerSignalCoeff κ h_LoS G w k :=
  powerSignalCoeff_def .. ▸ mul_nonneg hκ (Complex.normSq_nonneg _)

/-- Normalized interference power coupling coefficient $c_{k,i}$ from stream $i$ to UE $k$
matching Proposition 1 Eq. (8) and Eq. (23) (`LargeSIMRateDouble.tex:178,304`). -/
noncomputable def powerInterferenceCoeff {K N : ℕ} (κ : Fin K → ℝ)
    (h_LoS : Fin K → Fin N → ℂ) (R G : Matrix (Fin N) (Fin N) ℂ)
    (w : Fin K → Fin N → ℂ) (k i : Fin K) : ℝ :=
  if i = k then ((beamOuterMatrix G (w k) * R).trace).re
  else ((beamOuterMatrix G (w i) * R).trace).re +
    κ k * (star (h_LoS k) ⬝ᵥ (beamOuterMatrix G (w i) *ᵥ h_LoS k)).re

theorem powerInterferenceCoeff_def {K N : ℕ} (κ : Fin K → ℝ)
    (h_LoS : Fin K → Fin N → ℂ) (R G : Matrix (Fin N) (Fin N) ℂ)
    (w : Fin K → Fin N → ℂ) (k i : Fin K) :
    powerInterferenceCoeff κ h_LoS R G w k i =
      if i = k then ((beamOuterMatrix G (w k) * R).trace).re
      else ((beamOuterMatrix G (w i) * R).trace).re +
        κ k * (star (h_LoS k) ⬝ᵥ (beamOuterMatrix G (w i) *ᵥ h_LoS k)).re := by
  rw [powerInterferenceCoeff]

@[simp]
theorem powerInterferenceCoeff_self {K N : ℕ} (κ : Fin K → ℝ)
    (h_LoS : Fin K → Fin N → ℂ) (R G : Matrix (Fin N) (Fin N) ℂ)
    (w : Fin K → Fin N → ℂ) (k : Fin K) :
    powerInterferenceCoeff κ h_LoS R G w k k = ((beamOuterMatrix G (w k) * R).trace).re := by
  simp [powerInterferenceCoeff_def]

theorem powerInterferenceCoeff_of_ne {K N : ℕ} (κ : Fin K → ℝ)
    (h_LoS : Fin K → Fin N → ℂ) (R G : Matrix (Fin N) (Fin N) ℂ)
    (w : Fin K → Fin N → ℂ) {k i : Fin K} (h : i ≠ k) :
    powerInterferenceCoeff κ h_LoS R G w k i =
      ((beamOuterMatrix G (w i) * R).trace).re +
        κ k * (star (h_LoS k) ⬝ᵥ (beamOuterMatrix G (w i) *ᵥ h_LoS k)).re := by
  simp [powerInterferenceCoeff_def, h]

theorem powerInterferenceCoeff_nonneg {K N : ℕ} {κ : Fin K → ℝ}
    (h_LoS : Fin K → Fin N → ℂ) {R : Matrix (Fin N) (Fin N) ℂ} (hR : R.PosSemidef)
    (G : Matrix (Fin N) (Fin N) ℂ) (w : Fin K → Fin N → ℂ) {k : Fin K} (hκ : 0 ≤ κ k)
    (i : Fin K) :
    0 ≤ powerInterferenceCoeff κ h_LoS R G w k i := by
  rw [powerInterferenceCoeff_def]; split_ifs
  · exact trace_beamOuterMatrix_mul_posSemidef_nonneg G (w k) hR
  · rw [quadraticForm_beamOuterMatrix_re]
    exact add_nonneg (trace_beamOuterMatrix_mul_posSemidef_nonneg G (w i) hR)
      (mul_nonneg hκ (Complex.normSq_nonneg _))

/-- Normalized effective noise variance $u_k^2 = t_k^2 = \sigma_k^2 (1 + \kappa_k) / \beta_k$
for UE $k$ (`LargeSIMRateDouble.tex:300,305`). -/
noncomputable def powerNoiseVar {K : ℕ} (β κ σ : Fin K → ℝ) (k : Fin K) : ℝ :=
  (σ k ^ 2 * (1 + κ k)) / β k

theorem powerNoiseVar_def {K : ℕ} (β κ σ : Fin K → ℝ) (k : Fin K) :
    powerNoiseVar β κ σ k = (σ k ^ 2 * (1 + κ k)) / β k := by rw [powerNoiseVar]

theorem powerNoiseVar_pos {K : ℕ} {β κ σ : Fin K → ℝ} {k : Fin K}
    (hβ : 0 < β k) (hκ : 0 ≤ κ k) (hσ : σ k ≠ 0) : 0 < powerNoiseVar β κ σ k :=
  powerNoiseVar_def .. ▸ div_pos (mul_pos (sq_pos_of_ne_zero hσ) (by linarith)) hβ

/-- Linear-fractional SINR Eq. (22) (`LargeSIMRateDouble.tex:300`):
$\gamma_k(\mathbf{p}) = p_k q_k / (\sum_{i=1}^K c_{k,i} p_i + u_k^2)$. -/
noncomputable def linearFractionalSINR {K : ℕ} (q : Fin K → ℝ)
    (c : Fin K → Fin K → ℝ) (u_sq p : Fin K → ℝ) (k : Fin K) : ℝ :=
  (p k * q k) / ((∑ i : Fin K, c k i * p i) + u_sq k)

theorem linearFractionalSINR_def {K : ℕ} (q : Fin K → ℝ)
    (c : Fin K → Fin K → ℝ) (u_sq p : Fin K → ℝ) (k : Fin K) :
    linearFractionalSINR q c u_sq p k =
      (p k * q k) / ((∑ i : Fin K, c k i * p i) + u_sq k) := by rw [linearFractionalSINR]

theorem linearFractionalSINR_nonneg {K : ℕ} {q : Fin K → ℝ} {c : Fin K → Fin K → ℝ}
    {u_sq p : Fin K → ℝ} {k : Fin K}
    (hp : 0 ≤ p k) (hq : 0 ≤ q k) (hI : 0 < (∑ i : Fin K, c k i * p i) + u_sq k) :
    0 ≤ linearFractionalSINR q c u_sq p k :=
  linearFractionalSINR_def .. ▸ div_nonneg (mul_nonneg hp hq) hI.le

theorem one_add_linearFractionalSINR_pos {K : ℕ} {q : Fin K → ℝ} {c : Fin K → Fin K → ℝ}
    {u_sq p : Fin K → ℝ} {k : Fin K}
    (hp : 0 ≤ p k) (hq : 0 ≤ q k) (hI : 0 < (∑ i : Fin K, c k i * p i) + u_sq k) :
    0 < 1 + linearFractionalSINR q c u_sq p k := by
  linarith [linearFractionalSINR_nonneg hp hq hI]

theorem inv_one_add_linearFractionalSINR_eq {K : ℕ} {q : Fin K → ℝ} {c : Fin K → Fin K → ℝ}
    {u_sq p : Fin K → ℝ} {k : Fin K}
    (hp : 0 ≤ p k) (hq : 0 ≤ q k) (hI : 0 < (∑ i : Fin K, c k i * p i) + u_sq k) :
    1 / (1 + linearFractionalSINR q c u_sq p k) =
      ((∑ i : Fin K, c k i * p i) + u_sq k) /
        (p k * q k + (∑ i : Fin K, c k i * p i) + u_sq k) := by
  have hpos : 0 < p k * q k + (∑ i : Fin K, c k i * p i) + u_sq k := by
    linarith [mul_nonneg hp hq]
  rw [linearFractionalSINR_def]; field_simp [hI.ne', hpos.ne']; ring

/-- The SINR numerator $D_k$ in Proposition 1 equals $p_k q_k$. -/
theorem sinrNumerator_eq_mul_powerSignalCoeff {K N : ℕ} (p κ : Fin K → ℝ)
    (h_LoS : Fin K → Fin N → ℂ) (G : Matrix (Fin N) (Fin N) ℂ)
    (w : Fin K → Fin N → ℂ) (k : Fin K) :
    sinrNumerator p κ h_LoS G w k = p k * powerSignalCoeff κ h_LoS G w k := by
  rw [sinrNumerator_def, powerSignalCoeff_def, mul_assoc]

/-- The SINR denominator $I_k$ in Proposition 1 equals $\sum_{i=1}^K c_{k,i} p_i + u_k^2$. -/
theorem sinrDenominator_eq_sum_powerInterferenceCoeff_add_noise {K N : ℕ}
    (p β κ σ : Fin K → ℝ) (h_LoS : Fin K → Fin N → ℂ)
    (R G : Matrix (Fin N) (Fin N) ℂ) (w : Fin K → Fin N → ℂ) (k : Fin K) :
    sinrDenominator p β κ σ h_LoS R G w k =
      (∑ i : Fin K, powerInterferenceCoeff κ h_LoS R G w k i * p i) + powerNoiseVar β κ σ k := by
  rw [sinrDenominator_def, powerNoiseVar_def,
    ← Finset.add_sum_erase _ (fun i ↦ p i * ((beamOuterMatrix G (w i) * R).trace).re)
      (Finset.mem_univ k),
    ← Finset.add_sum_erase _ (fun i ↦ powerInterferenceCoeff κ h_LoS R G w k i * p i)
      (Finset.mem_univ k), powerInterferenceCoeff_self]
  have herase :
      (∑ i ∈ Finset.univ.erase k, powerInterferenceCoeff κ h_LoS R G w k i * p i) =
        (∑ i ∈ Finset.univ.erase k, p i * ((beamOuterMatrix G (w i) * R).trace).re) +
          ∑ i ∈ Finset.univ.erase k,
            p i * κ k * (star (h_LoS k) ⬝ᵥ (beamOuterMatrix G (w i) *ᵥ h_LoS k)).re := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [powerInterferenceCoeff_of_ne κ h_LoS R G w (Finset.ne_of_mem_erase hi)]; ring
  rw [herase]; ring

/-- **Equivalence between Proposition 1 Eq. (8) and linear-fractional SINR Eqs. (22)–(23)**
(`LargeSIMRateDouble.tex:178,300-306`). -/
theorem closedFormSINR_eq_linearFractionalSINR {K N : ℕ}
    (p β κ σ : Fin K → ℝ) (h_LoS : Fin K → Fin N → ℂ)
    (R G : Matrix (Fin N) (Fin N) ℂ) (w : Fin K → Fin N → ℂ) (k : Fin K) :
    closedFormSINR p β κ σ h_LoS R G w k =
      linearFractionalSINR (powerSignalCoeff κ h_LoS G w)
        (powerInterferenceCoeff κ h_LoS R G w) (powerNoiseVar β κ σ) p k := by
  rw [closedFormSINR_def, sinrNumerator_eq_mul_powerSignalCoeff,
    sinrDenominator_eq_sum_powerInterferenceCoeff_add_noise, linearFractionalSINR_def]

/-- Interference coefficient $c_{k,i}^{\mathrm{printed}}$ containing the un-canceled factor
$\beta_k / (1 + \kappa_k)$ as printed in `LargeSIMRateDouble.tex:304-306` (Eq. (23)). -/
noncomputable def printedPowerInterferenceCoeff {K N : ℕ} (β κ : Fin K → ℝ)
    (h_LoS : Fin K → Fin N → ℂ) (R G : Matrix (Fin N) (Fin N) ℂ)
    (w : Fin K → Fin N → ℂ) (k i : Fin K) : ℝ :=
  (β k / (1 + κ k)) * powerInterferenceCoeff κ h_LoS R G w k i

theorem printedPowerInterferenceCoeff_def {K N : ℕ} (β κ : Fin K → ℝ)
    (h_LoS : Fin K → Fin N → ℂ) (R G : Matrix (Fin N) (Fin N) ℂ)
    (w : Fin K → Fin N → ℂ) (k i : Fin K) :
    printedPowerInterferenceCoeff β κ h_LoS R G w k i =
      (β k / (1 + κ k)) * powerInterferenceCoeff κ h_LoS R G w k i := by
  rw [printedPowerInterferenceCoeff]

theorem printedPowerInterferenceCoeff_self {K N : ℕ} (β κ : Fin K → ℝ)
    (h_LoS : Fin K → Fin N → ℂ) (R G : Matrix (Fin N) (Fin N) ℂ)
    (w : Fin K → Fin N → ℂ) (k : Fin K) :
    printedPowerInterferenceCoeff β κ h_LoS R G w k k =
      β k * (1 / (1 + κ k)) * ((beamOuterMatrix G (w k) * R).trace).re := by
  rw [printedPowerInterferenceCoeff_def, powerInterferenceCoeff_self]; ring

theorem printedPowerInterferenceCoeff_of_ne {K N : ℕ} (β κ : Fin K → ℝ)
    (h_LoS : Fin K → Fin N → ℂ) (R G : Matrix (Fin N) (Fin N) ℂ)
    (w : Fin K → Fin N → ℂ) {k i : Fin K} (h : i ≠ k) :
    printedPowerInterferenceCoeff β κ h_LoS R G w k i =
      β k * (1 / (1 + κ k)) * ((beamOuterMatrix G (w i) * R).trace).re +
        β k * (κ k / (1 + κ k)) *
          (star (h_LoS k) ⬝ᵥ (beamOuterMatrix G (w i) *ᵥ h_LoS k)).re := by
  rw [printedPowerInterferenceCoeff_def, powerInterferenceCoeff_of_ne κ h_LoS R G w h]; ring

/-- When $\beta_k = 1 + \kappa_k \ne 0$, `printedPowerInterferenceCoeff` agrees with
`powerInterferenceCoeff`. -/
theorem printedPowerInterferenceCoeff_eq_of_beta_eq {K N : ℕ} (β κ : Fin K → ℝ)
    (h_LoS : Fin K → Fin N → ℂ) (R G : Matrix (Fin N) (Fin N) ℂ)
    (w : Fin K → Fin N → ℂ) (k i : Fin K) (hβ : β k = 1 + κ k) (hκ : 1 + κ k ≠ 0) :
    printedPowerInterferenceCoeff β κ h_LoS R G w k i =
      powerInterferenceCoeff κ h_LoS R G w k i := by
  rw [printedPowerInterferenceCoeff_def, hβ, div_self hκ, one_mul]

/-- Genuine-SIM counterexample showing that when $\beta_k / (1 + \kappa_k) \ne 1$, substituting
`printedPowerInterferenceCoeff` into Eq. (22) alongside normalized $q_k$ and $u_k^2$ yields
$2/5 \ne 1/3$. -/
theorem counterexample_printedInterferenceCoeff_sinr_ne :
    let p : Fin 1 → ℝ := fun _ ↦ 1
    let β : Fin 1 → ℝ := fun _ ↦ 1
    let κ : Fin 1 → ℝ := fun _ ↦ 1
    let σ : Fin 1 → ℝ := fun _ ↦ 1
    let h_LoS : Fin 1 → Fin 1 → ℂ := fun _ _ ↦ 1
    let R := simCorrelationMatrixC 1 1 (1 / 4) (1 / 4) 1
    let ϕ : Fin 1 → Fin 1 → ℂ := fun _ _ ↦ phaseCoeff 0
    let W : Fin 1 → Matrix (Fin 1) (Fin 1) ℂ := fun _ ↦ 1
    let G := simMatrix ϕ W
    let w : Fin 1 → Fin 1 → ℂ := fun _ _ ↦ 1
    R.PosSemidef ∧ IsUnitModulusSIM ϕ ∧ IsFeasiblePowerEq p 1 ∧
      linearFractionalSINR (powerSignalCoeff κ h_LoS G w)
          (printedPowerInterferenceCoeff β κ h_LoS R G w) (powerNoiseVar β κ σ) p 0 ≠
        closedFormSINR p β κ σ h_LoS R G w 0 := by
  dsimp only
  refine ⟨posSemidef_simCorrelationMatrixC 1 1 (1 / 4) (1 / 4) 1,
    isUnitModulusSIM_phaseCoeff (fun _ _ ↦ (0 : ℝ)), ⟨by simp, fun _ ↦ zero_le_one⟩, ?_⟩
  have hG : simMatrix (fun (_ : Fin 1) (_ : Fin 1) ↦ phaseCoeff 0)
      (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℂ)) = 1 := by
    rw [simMatrix_fin_one, layerPhaseMatrix_def, phaseCoeff_zero]
    ext i j; fin_cases i; fin_cases j; simp
  have hR : simCorrelationMatrixC 1 1 (1 / 4) (1 / 4) 1 = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [simCorrelationMatrixC_apply]
  rw [closedFormSINR_eq_linearFractionalSINR, hG, hR, linearFractionalSINR_def,
    linearFractionalSINR_def, Fin.sum_univ_one, Fin.sum_univ_one, powerSignalCoeff_def,
    printedPowerInterferenceCoeff_self, powerInterferenceCoeff_self, powerNoiseVar_def]
  simp [effectiveChannel_def, beamOuterMatrix_apply, Matrix.trace, dotProduct, mulVec]

/-- Normalized Yates interference function $I_k(\mathbf{p}) =
(\sum_{i=1}^K c_{k,i} p_i + u_k^2) / q_k$ associated with Eq. (22). -/
noncomputable def simNormalizedInterference {K : ℕ} (q : Fin K → ℝ) (c : Fin K → Fin K → ℝ)
    (u_sq p : Fin K → ℝ) (k : Fin K) : ℝ :=
  ((∑ i : Fin K, c k i * p i) + u_sq k) / q k

theorem simNormalizedInterference_def {K : ℕ} (q : Fin K → ℝ) (c : Fin K → Fin K → ℝ)
    (u_sq p : Fin K → ℝ) (k : Fin K) :
    simNormalizedInterference q c u_sq p k =
      ((∑ i : Fin K, c k i * p i) + u_sq k) / q k := by rw [simNormalizedInterference]

@[simp]
theorem simNormalizedInterference_apply {K : ℕ} (q : Fin K → ℝ) (c : Fin K → Fin K → ℝ)
    (u_sq p : Fin K → ℝ) (k : Fin K) :
    simNormalizedInterference q c u_sq p k =
      ((∑ i : Fin K, c k i * p i) + u_sq k) / q k := by rw [simNormalizedInterference_def]

/-- Equivalence between `linearFractionalSINR` Eq. (22) and Yates interference SINR
`Optimization.InterferenceFunction.sinr (simNormalizedInterference q c u_sq) p k`. -/
theorem linearFractionalSINR_eq_interferenceFunction_sinr {K : ℕ} {q : Fin K → ℝ}
    (c : Fin K → Fin K → ℝ) (u_sq p : Fin K → ℝ) (hq : ∀ k : Fin K, q k ≠ 0) (k : Fin K) :
    linearFractionalSINR q c u_sq p k =
      Optimization.InterferenceFunction.sinr (simNormalizedInterference q c u_sq) p k := by
  rw [linearFractionalSINR_def, Optimization.InterferenceFunction.sinr_apply,
    simNormalizedInterference_apply]
  field_simp [hq k]

/-- `simNormalizedInterference q c u_sq` is a Yates standard interference function when `q k > 0`,
`c k i ≥ 0`, and `u_sq k > 0`. -/
theorem isStandardInterference_simNormalizedInterference {K : ℕ} {q : Fin K → ℝ}
    {c : Fin K → Fin K → ℝ} {u_sq : Fin K → ℝ} (hq : ∀ k, 0 < q k) (hc : ∀ k i, 0 ≤ c k i)
    (hu : ∀ k, 0 < u_sq k) :
    Optimization.InterferenceFunction.IsStandardInterference
      (simNormalizedInterference q c u_sq) where
  pos p hp k := by
    rw [simNormalizedInterference_apply]
    exact div_pos (add_pos_of_nonneg_of_pos
      (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hc k i) (hp i)) (hu k)) (hq k)
  mono p p' _ hpp' k := by
    rw [simNormalizedInterference_apply, simNormalizedInterference_apply]
    exact div_le_div_of_nonneg_right
      (add_le_add (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hpp' i) (hc k i))
        le_rfl) (hq k).le
  strictScalable p hp α hα k := by
    rw [simNormalizedInterference_apply, simNormalizedInterference_apply, mul_div_assoc']
    have hsum : (∑ i : Fin K, c k i * (α • p) i) = α * ∑ i : Fin K, c k i * p i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by simp [smul_eq_mul]; ring
    rw [hsum]
    exact div_lt_div_of_pos_right (by linarith [lt_mul_of_one_lt_left (hu k) hα]) (hq k)

/-- When `c k i > 0` for all `k, i` (with `q k > 0` and `u_sq k > 0`),
`simNormalizedInterference q c u_sq` is a Yates strict standard interference function. -/
theorem isStrictStandardInterference_simNormalizedInterference {K : ℕ} {q : Fin K → ℝ}
    {c : Fin K → Fin K → ℝ} {u_sq : Fin K → ℝ} (hq : ∀ k, 0 < q k) (hc : ∀ k i, 0 < c k i)
    (hu : ∀ k, 0 < u_sq k) :
    Optimization.InterferenceFunction.IsStrictStandardInterference
      (simNormalizedInterference q c u_sq) :=
  let hstd := isStandardInterference_simNormalizedInterference hq (fun k i ↦ (hc k i).le) hu
  { pos := hstd.pos
    strictScalable := hstd.strictScalable
    strictMono := fun p p' _ hpp' j hj k ↦ by
      rw [simNormalizedInterference_apply, simNormalizedInterference_apply]
      exact div_lt_div_of_pos_right (add_lt_add_of_lt_of_le (Finset.sum_lt_sum
        (fun i _ ↦ mul_le_mul_of_nonneg_left (hpp' i) (hc k i).le)
        ⟨j, Finset.mem_univ j, mul_lt_mul_of_pos_left hj (hc k j)⟩) le_rfl) (hq k) }

/-- Radial scaling monotonicity: any feasible power vector with strict budget slack can be
scaled to saturate `P_T` with strictly higher sum spectral efficiency. -/
theorem exists_isFeasiblePowerEq_sumSE_lt_of_sum_lt {K : ℕ} (hK : 0 < K) {P_T : ℝ}
    (hP : 0 < P_T) {q : Fin K → ℝ} {c : Fin K → Fin K → ℝ} {u_sq p : Fin K → ℝ}
    (hq : ∀ k, 0 < q k) (hc : ∀ k i, 0 ≤ c k i) (hu : ∀ k, 0 < u_sq k)
    (hp : IsFeasiblePowerLe p P_T) (hlt : ∑ i : Fin K, p i < P_T) :
    ∃ p' : Fin K → ℝ, IsFeasiblePowerEq p' P_T ∧
      sumSpectralEfficiency (linearFractionalSINR q c u_sq p) <
        sumSpectralEfficiency (linearFractionalSINR q c u_sq p') := by
  have hden : ∀ x : Fin K → ℝ, (∀ i, 0 ≤ x i) →
      ∀ k : Fin K, 0 < (∑ i : Fin K, c k i * x i) + u_sq k := fun x hx k ↦
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hc k i) (hx i)) (hu k)
  rcases eq_or_lt_of_le (Finset.sum_nonneg fun i _ ↦ hp.2 i) with hzero | hpos
  · have hp0 : ∀ i : Fin K, p i = 0 := fun i ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hp.2 j).mp hzero.symm i (Finset.mem_univ i)
    let k₀ : Fin K := ⟨0, hK⟩
    let p' : Fin K → ℝ := Function.update (fun _ ↦ 0) k₀ P_T
    have hp'_eq : IsFeasiblePowerEq p' P_T :=
      ⟨by simp [p', Finset.sum_update_of_mem (Finset.mem_univ k₀)],
        fun k ↦ by by_cases hk : k = k₀ <;> simp [p', hk, hP.le]⟩
    have hse0 : sumSpectralEfficiency (linearFractionalSINR q c u_sq p) = 0 := by
      rw [sumSpectralEfficiency_def]
      exact Finset.sum_eq_zero fun k _ ↦ by simp [linearFractionalSINR_def, hp0 k]
    have hγk₀ : 0 < linearFractionalSINR q c u_sq p' k₀ :=
      linearFractionalSINR_def .. ▸ div_pos (mul_pos (by simpa [p'] using hP) (hq k₀))
        (hden p' hp'_eq.2 k₀)
    refine ⟨p', hp'_eq, ?_⟩
    rw [hse0, sumSpectralEfficiency_def]
    exact Finset.sum_pos' (fun k _ ↦ Real.logb_nonneg one_lt_two
      (by linarith [linearFractionalSINR_nonneg (hp'_eq.2 k) (hq k).le (hden p' hp'_eq.2 k)]))
      ⟨k₀, Finset.mem_univ k₀, Real.logb_pos one_lt_two (by linarith)⟩
  · let α : ℝ := P_T / ∑ i : Fin K, p i
    have hα_gt : 1 < α := (one_lt_div hpos).mpr hlt
    have hα_pos : 0 < α := zero_lt_one.trans hα_gt
    let p' : Fin K → ℝ := fun i ↦ α * p i
    have hp'_eq : IsFeasiblePowerEq p' P_T := by
      refine ⟨?_, fun k ↦ mul_nonneg hα_pos.le (hp.2 k)⟩
      change (∑ i : Fin K, α * p i) = P_T
      rw [← Finset.mul_sum]; exact div_mul_cancel₀ P_T hpos.ne'
    obtain ⟨k₀, hk₀_pos⟩ : ∃ k₀ : Fin K, 0 < p k₀ := by
      by_contra hno; push Not at hno
      exact absurd (Finset.sum_nonpos fun i _ ↦ hno i) (not_le_of_gt hpos)
    have hden_lt : ∀ k : Fin K,
        (∑ i : Fin K, c k i * p' i) + u_sq k < α * ((∑ i : Fin K, c k i * p i) + u_sq k) := by
      intro k
      have hsum_α : (∑ i : Fin K, c k i * p' i) = α * ∑ i : Fin K, c k i * p i := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by dsimp [p']; ring
      linarith [lt_mul_of_one_lt_left (hu k) hα_gt]
    have hsinr_le : ∀ k : Fin K,
        linearFractionalSINR q c u_sq p k ≤ linearFractionalSINR q c u_sq p' k := fun k ↦ by
      rw [linearFractionalSINR_def, linearFractionalSINR_def,
        show p k * q k / ((∑ i, c k i * p i) + u_sq k) =
          p' k * q k / (α * ((∑ i, c k i * p i) + u_sq k)) by
          dsimp [p']; rw [mul_assoc, mul_div_mul_left _ _ hα_pos.ne']]
      exact div_le_div_of_nonneg_left (mul_nonneg (hp'_eq.2 k) (hq k).le)
        (hden p' hp'_eq.2 k) (hden_lt k).le
    have hsinr_lt : linearFractionalSINR q c u_sq p k₀ < linearFractionalSINR q c u_sq p' k₀ := by
      rw [linearFractionalSINR_def, linearFractionalSINR_def,
        show p k₀ * q k₀ / ((∑ i, c k₀ i * p i) + u_sq k₀) =
          p' k₀ * q k₀ / (α * ((∑ i, c k₀ i * p i) + u_sq k₀)) by
          dsimp [p']; rw [mul_assoc, mul_div_mul_left _ _ hα_pos.ne']]
      exact div_lt_div_of_pos_left (mul_pos (mul_pos hα_pos hk₀_pos) (hq k₀))
        (hden p' hp'_eq.2 k₀) (hden_lt k₀)
    refine ⟨p', hp'_eq, ?_⟩
    rw [sumSpectralEfficiency_def, sumSpectralEfficiency_def]
    exact Finset.sum_lt_sum (fun k _ ↦ Real.logb_le_logb_of_le one_lt_two
      (one_add_linearFractionalSINR_pos (hp.2 k) (hq k).le (hden p hp.2 k))
      (by linarith [hsinr_le k]))
      ⟨k₀, Finset.mem_univ k₀, Real.logb_lt_logb one_lt_two
        (one_add_linearFractionalSINR_pos (hp.2 k₀) (hq k₀).le (hden p hp.2 k₀)) (by linarith)⟩

/-- Any maximizer of the sum spectral efficiency over `IsFeasiblePowerLe · P_T` automatically
saturates the total power budget (`IsFeasiblePowerEq · P_T`). -/
theorem isMax_sumSE_powerLe_implies_powerEq {K : ℕ} (hK : 0 < K) {P_T : ℝ} (hP : 0 < P_T)
    {q : Fin K → ℝ} {c : Fin K → Fin K → ℝ} {u_sq p_star : Fin K → ℝ}
    (hq : ∀ k, 0 < q k) (hc : ∀ k i, 0 ≤ c k i) (hu : ∀ k, 0 < u_sq k)
    (hp_star : IsFeasiblePowerLe p_star P_T)
    (hmax : ∀ p : Fin K → ℝ, IsFeasiblePowerLe p P_T →
      sumSpectralEfficiency (linearFractionalSINR q c u_sq p) ≤
        sumSpectralEfficiency (linearFractionalSINR q c u_sq p_star)) :
    IsFeasiblePowerEq p_star P_T := by
  refine ⟨le_antisymm hp_star.1 ?_, hp_star.2⟩
  by_contra hlt; push Not at hlt
  obtain ⟨p', hp'_eq, hse⟩ :=
    exists_isFeasiblePowerEq_sumSE_lt_of_sum_lt hK hP hq hc hu hp_star hlt
  exact absurd (hmax p' hp'_eq.to_le) (not_le_of_gt hse)

/-- Equivalence of $(\mathcal{P}2)$ under equality vs. inequality power budget at any
equality-feasible vector `p_star`. -/
theorem sumSE_max_powerEq_iff_powerLe {K : ℕ} {P_T : ℝ}
    {q : Fin K → ℝ} {c : Fin K → Fin K → ℝ} {u_sq p_star : Fin K → ℝ}
    (hq : ∀ k, 0 < q k) (hc : ∀ k i, 0 ≤ c k i) (hu : ∀ k, 0 < u_sq k)
    (hp_star : IsFeasiblePowerEq p_star P_T) :
    (∀ p : Fin K → ℝ, IsFeasiblePowerEq p P_T →
      sumSpectralEfficiency (linearFractionalSINR q c u_sq p) ≤
        sumSpectralEfficiency (linearFractionalSINR q c u_sq p_star)) ↔
    (∀ p : Fin K → ℝ, IsFeasiblePowerLe p P_T →
      sumSpectralEfficiency (linearFractionalSINR q c u_sq p) ≤
        sumSpectralEfficiency (linearFractionalSINR q c u_sq p_star)) := by
  refine ⟨fun hmax p hp ↦ ?_, fun hmax p hp ↦ hmax p hp.to_le⟩
  rcases eq_or_lt_of_le hp.1 with heq | hlt
  · exact hmax p ⟨heq, hp.2⟩
  · have hP : 0 < P_T := lt_of_le_of_lt (Finset.sum_nonneg fun i _ ↦ hp.2 i) hlt
    have hK : 0 < K := by
      by_contra hK0
      have hKeq : K = 0 := Nat.eq_zero_of_not_pos hK0
      subst hKeq; have hPT0 : P_T = 0 := by simpa using hp_star.1.symm
      linarith
    obtain ⟨p', hp'_eq, hse⟩ := exists_isFeasiblePowerEq_sumSE_lt_of_sum_lt hK hP hq hc hu hp hlt
    exact le_trans hse.le (hmax p' hp'_eq)

/-! ### 2. SISO Channel Eq. (24), Stochastic MSE Eq. (25), and MMSE Receiver Eq. (26) -/

/-- Equivalent SISO received signal $\tilde{y}_k$ in Eq. (24) (`LargeSIMRateDouble.tex:311`):
$\tilde{y}_k = \sqrt{p_k q_k} s_k + \sum_{i=1}^K \sqrt{p_i c_{k,i}} s_i + n_k$. -/
noncomputable def sisoReceivedSignal {K : ℕ} (p q c_k : Fin K → ℝ)
    (s_desired : ℂ) (s_int : Fin K → ℂ) (n_k : ℂ) (k : Fin K) : ℂ :=
  ((Real.sqrt (p k * q k) : ℝ) : ℂ) * s_desired +
    (∑ i : Fin K, ((Real.sqrt (p i * c_k i) : ℝ) : ℂ) * s_int i) + n_k

theorem sisoReceivedSignal_def {K : ℕ} (p q c_k : Fin K → ℝ)
    (s_desired : ℂ) (s_int : Fin K → ℂ) (n_k : ℂ) (k : Fin K) :
    sisoReceivedSignal p q c_k s_desired s_int n_k k =
      ((Real.sqrt (p k * q k) : ℝ) : ℂ) * s_desired +
        (∑ i : Fin K, ((Real.sqrt (p i * c_k i) : ℝ) : ℂ) * s_int i) + n_k := by
  rw [sisoReceivedSignal]

/-- Linear SISO receiver symbol estimate $\hat{s}_k = v_k^* \tilde{y}_k$
(`LargeSIMRateDouble.tex:315`). -/
def sisoEstimate (v_k y_tilde_k : ℂ) : ℂ := star v_k * y_tilde_k

theorem sisoEstimate_def (v_k y_tilde_k : ℂ) :
    sisoEstimate v_k y_tilde_k = star v_k * y_tilde_k := by rw [sisoEstimate]

@[simp]
theorem sisoEstimate_apply (v_k y_tilde_k : ℂ) :
    sisoEstimate v_k y_tilde_k = star v_k * y_tilde_k := by rw [sisoEstimate_def]

theorem sisoEstimate_ofReal (v_k : ℝ) (y_tilde_k : ℂ) :
    sisoEstimate (v_k : ℂ) y_tilde_k = (v_k : ℂ) * y_tilde_k := by simp

/-- Complex-coefficient mean square error $e_k(\mathbf{p}, v_k)$ for $v_k \in \mathbb{C}$
(`LargeSIMRateDouble.tex:315-317`, Eq. (25)). -/
noncomputable def sisoMSEC {K : ℕ} (q : Fin K → ℝ) (c : Fin K → Fin K → ℝ)
    (u_sq p : Fin K → ℝ) (k : Fin K) (v_k : ℂ) : ℝ :=
  ‖v_k‖ ^ 2 * (p k * q k + (∑ i : Fin K, c k i * p i) + u_sq k) -
    2 * (star v_k * ((Real.sqrt (q k * p k) : ℝ) : ℂ)).re + 1

theorem sisoMSEC_def {K : ℕ} (q : Fin K → ℝ) (c : Fin K → Fin K → ℝ)
    (u_sq p : Fin K → ℝ) (k : Fin K) (v_k : ℂ) :
    sisoMSEC q c u_sq p k v_k =
      ‖v_k‖ ^ 2 * (p k * q k + (∑ i : Fin K, c k i * p i) + u_sq k) -
        2 * (star v_k * ((Real.sqrt (q k * p k) : ℝ) : ℂ)).re + 1 := by rw [sisoMSEC]

@[simp]
theorem sisoMSEC_zero_receiver {K : ℕ} (q : Fin K → ℝ) (c : Fin K → Fin K → ℝ)
    (u_sq p : Fin K → ℝ) (k : Fin K) : sisoMSEC q c u_sq p k 0 = 1 := by simp [sisoMSEC_def]

/-- Mean square error $e_k(\mathbf{p}, v_k) = \mathbb{E}[|\hat{s}_k - s_k|^2]$ of UE $k$ in
Eq. (25) (`LargeSIMRateDouble.tex:317`). -/
noncomputable def sisoMSE {K : ℕ} (q : Fin K → ℝ) (c : Fin K → Fin K → ℝ)
    (u_sq p : Fin K → ℝ) (k : Fin K) (v_k : ℝ) : ℝ :=
  v_k ^ 2 * (p k * q k + (∑ i : Fin K, c k i * p i) + u_sq k) -
    2 * v_k * Real.sqrt (q k * p k) + 1

theorem sisoMSE_def {K : ℕ} (q : Fin K → ℝ) (c : Fin K → Fin K → ℝ)
    (u_sq p : Fin K → ℝ) (k : Fin K) (v_k : ℝ) :
    sisoMSE q c u_sq p k v_k =
      v_k ^ 2 * (p k * q k + (∑ i : Fin K, c k i * p i) + u_sq k) -
        2 * v_k * Real.sqrt (q k * p k) + 1 := by rw [sisoMSE]

@[simp]
theorem sisoMSE_zero_receiver {K : ℕ} (q : Fin K → ℝ) (c : Fin K → Fin K → ℝ)
    (u_sq p : Fin K → ℝ) (k : Fin K) : sisoMSE q c u_sq p k 0 = 1 := by simp [sisoMSE_def]

/-- `sisoMSEC` restricts on real receiver coefficients to `sisoMSE`. -/
theorem sisoMSEC_ofReal {K : ℕ} (q : Fin K → ℝ) (c : Fin K → Fin K → ℝ)
    (u_sq p : Fin K → ℝ) (k : Fin K) (v_k : ℝ) :
    sisoMSEC q c u_sq p k (v_k : ℂ) = sisoMSE q c u_sq p k v_k := by
  rw [sisoMSEC_def, sisoMSE_def, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simp only [RCLike.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]; ring

/-- Bridge identifying `sisoMSEC` with `Optimization.mmseAffine` in `PaperLib`. -/
theorem sisoMSEC_eq_mmseAffine {K : ℕ} (q : Fin K → ℝ) (c : Fin K → Fin K → ℝ)
    (u_sq p : Fin K → ℝ) (k : Fin K) (v_k : ℂ) :
    sisoMSEC q c u_sq p k v_k =
      Optimization.mmseAffine (p k * q k + (∑ i : Fin K, c k i * p i) + u_sq k)
        ((Real.sqrt (q k * p k) : ℝ) : ℂ) (star v_k) := by
  rw [sisoMSEC_def, Optimization.mmseAffine_def, norm_star, RCLike.re_eq_complex_re]

private lemma posSemidef_matrix_fin_one {v : ℝ} (hv : 0 ≤ v) :
    (Matrix.of fun _ _ : Fin 1 ↦ (v : ℂ)).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun z ↦ ?_
  · ext i j; fin_cases i; fin_cases j; simp [Matrix.conjTranspose_apply]
  · have hnorm : star z ⬝ᵥ ((Matrix.of fun _ _ : Fin 1 ↦ (v : ℂ)) *ᵥ z) =
        ((v * Complex.normSq (z 0) : ℝ) : ℂ) := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, Fin.isValue, Matrix.of_apply,
        Pi.star_apply]
      rw [mul_comm (star (z 0)), Complex.star_def, mul_assoc, Complex.mul_conj,
        ← Complex.ofReal_mul]
    rw [hnorm]; exact Complex.zero_le_real.mpr (mul_nonneg hv (Complex.normSq_nonneg _))

private lemma integral_mul_star_add {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {A B : Ω → ℂ} (hA : MemLp A 2 μ) (hB : MemLp B 2 μ)
    (hAB : ∫ ω, A ω * star (B ω) ∂μ = 0) :
    ∫ ω, (A ω + B ω) * star (A ω + B ω) ∂μ =
      ∫ ω, A ω * star (A ω) ∂μ + ∫ ω, B ω * star (B ω) ∂μ := by
  have hint (X Y : Ω → ℂ) (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
      Integrable (fun ω ↦ X ω * star (Y ω)) μ := hX.integrable_mul hY.star
  have hBA : ∫ ω, B ω * star (A ω) ∂μ = 0 := by
    rw [show (fun ω ↦ B ω * star (A ω)) = fun ω ↦ (starRingEnd ℂ) (A ω * star (B ω)) from
      funext fun ω ↦ by simp [mul_comm], integral_conj, hAB, map_zero]
  have hfun : (fun ω ↦ (A ω + B ω) * star (A ω + B ω)) =
      fun ω ↦ ((A ω * star (A ω) + A ω * star (B ω)) + B ω * star (A ω)) +
        B ω * star (B ω) := funext fun ω ↦ by simp only [star_add]; ring
  have hint1 : Integrable (fun ω ↦ A ω * star (A ω) + A ω * star (B ω)) μ :=
    (hint A A hA hA).add (hint A B hA hB)
  have hint2 : Integrable (fun ω ↦ (A ω * star (A ω) + A ω * star (B ω)) + B ω * star (A ω)) μ :=
    hint1.add (hint B A hB hA)
  rw [hfun, integral_add hint2 (hint B B hB hB), integral_add hint1 (hint B A hB hA),
    integral_add (hint A A hA hA) (hint A B hA hB), hAB, hBA, add_zero, add_zero]

private lemma integral_const_mul_star {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (a : ℂ) {X : Ω → ℂ} :
    ∫ ω, (a * X ω) * star (a * X ω) ∂μ =
      (Complex.normSq a : ℂ) * ∫ ω, (Complex.normSq (X ω) : ℂ) ∂μ := by
  have hfun : (fun ω ↦ (a * X ω) * star (a * X ω)) =
      fun ω ↦ (Complex.normSq a : ℂ) * (Complex.normSq (X ω) : ℂ) := funext fun ω ↦ by
    rw [star_mul, mul_comm (star (X ω)), mul_mul_mul_comm, RCLike.star_def,
      Complex.mul_conj, Complex.mul_conj]
  rw [hfun, integral_const_mul]

/-- **Stochastic derivation of SISO MSE Eq. (25) from Eq. (24)**
(`LargeSIMRateDouble.tex:311-318`): under proper complex Gaussian noise
$n_k \sim \mathcal{CN}(0, u_k^2)$ and second-moment / orthogonality conditions on
$s_{\mathrm{des}}$ and $s_{\mathrm{int}}$,
$\mathbb{E}[|v_k^* \tilde{y}_k - s_k|^2] = \mathrm{sisoMSEC}\ q\ c\ u_{\mathrm{sq}}\ p\ k\ v_k$.
-/
theorem integral_normSq_sisoEstimate_sub {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {K : ℕ} {q : Fin K → ℝ} {c : Fin K → Fin K → ℝ} {u_sq p : Fin K → ℝ} {k : Fin K}
    (s_des : Ω → ℂ) (s_int : Fin K → Ω → ℂ) (n_k : Ω → ℂ) (v_k : ℂ)
    (hs_mem : MemLp s_des 2 μ) (hs_int_mem : ∀ i : Fin K, MemLp (s_int i) 2 μ)
    (hs_var : ∫ ω, Complex.normSq (s_des ω) ∂μ = 1)
    (hs_int_cov : ∀ i j : Fin K, ∫ ω, s_int i ω * star (s_int j ω) ∂μ = if i = j then 1 else 0)
    (hs_des_int_zero : ∀ i : Fin K, ∫ ω, s_des ω * star (s_int i ω) ∂μ = 0)
    (hs_des_n_zero : ∫ ω, s_des ω * star (n_k ω) ∂μ = 0)
    (hs_int_n_zero : ∀ i : Fin K, ∫ ω, s_int i ω * star (n_k ω) ∂μ = 0)
    (hn_law : HasLaw (fun ω (_ : Fin 1) ↦ n_k ω)
      (TauCeti.Probability.properComplexGaussianMeasure 0
        (Matrix.of fun _ _ : Fin 1 ↦ (u_sq k : ℂ))) μ)
    (hp : ∀ i : Fin K, 0 ≤ p i) (hq : 0 ≤ q k) (hc : ∀ i : Fin K, 0 ≤ c k i) (hu : 0 ≤ u_sq k) :
    ∫ ω, Complex.normSq (sisoEstimate v_k
        (sisoReceivedSignal p q (c k) (s_des ω) (fun i ↦ s_int i ω) (n_k ω) k) - s_des ω) ∂μ =
      sisoMSEC q c u_sq p k v_k := by
  let C : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun _ _ ↦ (u_sq k : ℂ)
  have hC : C.PosSemidef := posSemidef_matrix_fin_one hu
  have hn_mem : MemLp n_k 2 μ := by
    have hmem0 := TauCeti.Probability.memLp_apply_properComplexGaussianMeasure 0 C 0 2 (by simp)
    rw [← hn_law.map_eq] at hmem0
    exact (memLp_map_measure_iff
      (by fun_prop : Continuous fun z : Fin 1 → ℂ ↦ z 0).aestronglyMeasurable
      hn_law.aemeasurable).mp hmem0
  have hn_var : ∫ ω, Complex.normSq (n_k ω) ∂μ = u_sq k := by
    have hcomp : ∫ ω, ‖n_k ω‖ ^ 2 ∂μ =
        ∫ z : Fin 1 → ℂ, ‖z (0 : Fin 1) - (0 : Fin 1 → ℂ) (0 : Fin 1)‖ ^ 2
          ∂TauCeti.Probability.properComplexGaussianMeasure 0 C := by
      simpa only [Function.comp_def, Pi.zero_apply, sub_zero] using hn_law.integral_comp
        (by fun_prop : Continuous fun z : Fin 1 → ℂ ↦ ‖z 0‖ ^ 2).aestronglyMeasurable
    simpa only [Complex.normSq_eq_norm_sq, hcomp, C, Matrix.of_apply, Complex.ofReal_re] using
      TauCeti.Probability.integral_norm_sq_sub_eval_properComplexGaussianMeasure
        (0 : Fin 1 → ℂ) hC (0 : Fin 1)
  let α : ℂ := star v_k * ((Real.sqrt (p k * q k) : ℝ) : ℂ) - 1
  let β : Fin K → ℂ := fun i ↦ star v_k * ((Real.sqrt (p i * c k i) : ℝ) : ℂ)
  let γ : ℂ := star v_k
  let T1 : Ω → ℂ := fun ω ↦ α * s_des ω
  let T2 : Ω → ℂ := fun ω ↦ ∑ i : Fin K, β i * s_int i ω
  let T3 : Ω → ℂ := fun ω ↦ γ * n_k ω
  let T12 : Ω → ℂ := fun ω ↦ T1 ω + T2 ω
  have hT1 : MemLp T1 2 μ := hs_mem.const_mul α
  have hT2 : MemLp T2 2 μ := by
    convert memLp_finsetSum' Finset.univ fun i _ ↦ (hs_int_mem i).const_mul (β i) using 1
    ext ω; simp [T2]
  have hT3 : MemLp T3 2 μ := hn_mem.const_mul γ
  have hT12 : MemLp T12 2 μ := hT1.add hT2
  have herr_eq : (fun ω ↦ (Complex.normSq (sisoEstimate v_k
      (sisoReceivedSignal p q (c k) (s_des ω) (fun i ↦ s_int i ω) (n_k ω) k) - s_des ω) : ℂ)) =
      fun ω ↦ (T12 ω + T3 ω) * star (T12 ω + T3 ω) := funext fun ω ↦ by
    rw [← Complex.mul_conj, ← RCLike.star_def, sisoEstimate_apply, sisoReceivedSignal_def]
    congr 1 <;> [skip; congr 1] <;>
      (simp only [T12, T1, T2, T3, α, β, γ, mul_add, Finset.mul_sum]; ring_nf)
  have h12 : ∫ ω, T1 ω * star (T2 ω) ∂μ = 0 := by
    have hint : ∀ i : Fin K,
        Integrable (fun ω ↦ (α * star (β i)) * (s_des ω * star (s_int i ω))) μ := fun i ↦
      (hs_mem.integrable_mul (hs_int_mem i).star).const_mul _
    rw [show (fun ω ↦ T1 ω * star (T2 ω)) = fun ω ↦ ∑ i, (α * star (β i)) *
        (s_des ω * star (s_int i ω)) from funext fun ω ↦ by
        simp only [T1, T2, star_sum, star_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring,
      integral_finsetSum Finset.univ fun i _ ↦ hint i]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [integral_const_mul, hs_des_int_zero i, mul_zero]
  have h13 : ∫ ω, T1 ω * star (T3 ω) ∂μ = 0 := by
    rw [show (fun ω ↦ T1 ω * star (T3 ω)) = fun ω ↦ (α * star γ) * (s_des ω * star (n_k ω)) from
        funext fun ω ↦ by simp only [T1, T3, star_mul]; ring,
      integral_const_mul, hs_des_n_zero, mul_zero]
  have h23 : ∫ ω, T2 ω * star (T3 ω) ∂μ = 0 := by
    have hint : ∀ i : Fin K,
        Integrable (fun ω ↦ (β i * star γ) * (s_int i ω * star (n_k ω))) μ := fun i ↦
      ((hs_int_mem i).integrable_mul hn_mem.star).const_mul _
    rw [show (fun ω ↦ T2 ω * star (T3 ω)) = fun ω ↦ ∑ i, (β i * star γ) *
        (s_int i ω * star (n_k ω)) from funext fun ω ↦ by
        simp only [T2, T3, star_mul, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring,
      integral_finsetSum Finset.univ fun i _ ↦ hint i]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [integral_const_mul, hs_int_n_zero i, mul_zero]
  have hT12_T3 : ∫ ω, T12 ω * star (T3 ω) ∂μ = 0 := by
    have hint1 : Integrable (fun ω ↦ T1 ω * star (T3 ω)) μ := hT1.integrable_mul hT3.star
    have hint2 : Integrable (fun ω ↦ T2 ω * star (T3 ω)) μ := hT2.integrable_mul hT3.star
    rw [show (fun ω ↦ T12 ω * star (T3 ω)) = fun ω ↦ T1 ω * star (T3 ω) + T2 ω * star (T3 ω)
        from funext fun ω ↦ add_mul _ _ _, integral_add hint1 hint2, h13, h23, add_zero]
  have h11 : ∫ ω, T1 ω * star (T1 ω) ∂μ = (Complex.normSq α : ℂ) := by
    rw [show T1 = fun ω ↦ α * s_des ω from rfl, integral_const_mul_star,
      integral_complex_ofReal, hs_var, Complex.ofReal_one, mul_one]
  have h22 : ∫ ω, T2 ω * star (T2 ω) ∂μ = ∑ i : Fin K, (Complex.normSq (β i) : ℂ) := by
    have hint_ij : ∀ i j : Fin K, Integrable
        (fun ω ↦ (β i * star (β j)) * (s_int i ω * star (s_int j ω))) μ := fun i j ↦
      ((hs_int_mem i).integrable_mul (hs_int_mem j).star).const_mul _
    rw [show (fun ω ↦ T2 ω * star (T2 ω)) = fun ω ↦ ∑ i : Fin K, ∑ j : Fin K,
        (β i * star (β j)) * (s_int i ω * star (s_int j ω)) from funext fun ω ↦ by
        simp only [T2, star_sum, star_mul, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
      integral_finsetSum Finset.univ fun i _ ↦
        integrable_finsetSum Finset.univ fun j _ ↦ hint_ij i j]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun j _ ↦ hint_ij i j]
    have hinner : ∀ j : Fin K, ∫ ω, (β i * star (β j)) * (s_int i ω * star (s_int j ω)) ∂μ =
        if i = j then (Complex.normSq (β i) : ℂ) else 0 := fun j ↦ by
      rw [integral_const_mul, hs_int_cov i j]
      split_ifs with hij <;> [subst hij; simp]
      rw [mul_one, RCLike.star_def, Complex.mul_conj]
    simp_rw [hinner, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have h33 : ∫ ω, T3 ω * star (T3 ω) ∂μ = ((Complex.normSq γ * u_sq k : ℝ) : ℂ) := by
    rw [show T3 = fun ω ↦ γ * n_k ω from rfl, integral_const_mul_star,
      integral_complex_ofReal, hn_var, Complex.ofReal_mul]
  have hcomb : ∫ ω, (Complex.normSq (sisoEstimate v_k
      (sisoReceivedSignal p q (c k) (s_des ω) (fun i ↦ s_int i ω) (n_k ω) k) - s_des ω) : ℂ) ∂μ =
      (Complex.normSq α : ℂ) + (∑ i : Fin K, (Complex.normSq (β i) : ℂ)) +
        ((Complex.normSq γ * u_sq k : ℝ) : ℂ) := by
    rw [herr_eq, integral_mul_star_add hT12 hT3 hT12_T3,
      integral_mul_star_add hT1 hT2 h12, h11, h22, h33]
  have hre := congrArg Complex.re hcomb
  simp only [integral_complex_ofReal, Complex.add_re, Complex.ofReal_re, Complex.re_sum] at hre
  have hα : Complex.normSq α = ‖v_k‖ ^ 2 * (p k * q k) + 1 -
      2 * (star v_k * ((Real.sqrt (q k * p k) : ℝ) : ℂ)).re := by
    dsimp [α]
    rw [Complex.normSq_sub, Complex.normSq_one, map_mul, Complex.normSq_ofReal, ← sq,
      Real.sq_sqrt (mul_nonneg (hp k) hq), Complex.normSq_eq_norm_sq, Complex.norm_conj,
      map_one, mul_one, mul_comm (p k) (q k)]
  have hβ : (∑ i : Fin K, Complex.normSq (β i)) = ‖v_k‖ ^ 2 * ∑ i : Fin K, c k i * p i := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp [β]; rw [map_mul, Complex.normSq_ofReal, ← sq, Real.sq_sqrt (mul_nonneg (hp i) (hc i)),
      Complex.normSq_eq_norm_sq, Complex.norm_conj, mul_comm (p i) (c k i)]
  have hγ : Complex.normSq γ = ‖v_k‖ ^ 2 := by
    dsimp [γ]; rw [Complex.normSq_eq_norm_sq, Complex.norm_conj]
  rw [hre, sisoMSEC_def, hα, hβ, hγ]; ring

/-- Real-receiver corollary of `integral_normSq_sisoEstimate_sub` yielding Eq. (25)
(`sisoMSE`). -/
theorem integral_normSq_sisoEstimate_sub_ofReal {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {K : ℕ} {q : Fin K → ℝ} {c : Fin K → Fin K → ℝ} {u_sq p : Fin K → ℝ} {k : Fin K}
    (s_des : Ω → ℂ) (s_int : Fin K → Ω → ℂ) (n_k : Ω → ℂ) (v_k : ℝ)
    (hs_mem : MemLp s_des 2 μ) (hs_int_mem : ∀ i : Fin K, MemLp (s_int i) 2 μ)
    (hs_var : ∫ ω, Complex.normSq (s_des ω) ∂μ = 1)
    (hs_int_cov : ∀ i j : Fin K, ∫ ω, s_int i ω * star (s_int j ω) ∂μ = if i = j then 1 else 0)
    (hs_des_int_zero : ∀ i : Fin K, ∫ ω, s_des ω * star (s_int i ω) ∂μ = 0)
    (hs_des_n_zero : ∫ ω, s_des ω * star (n_k ω) ∂μ = 0)
    (hs_int_n_zero : ∀ i : Fin K, ∫ ω, s_int i ω * star (n_k ω) ∂μ = 0)
    (hn_law : HasLaw (fun ω (_ : Fin 1) ↦ n_k ω)
      (TauCeti.Probability.properComplexGaussianMeasure 0
        (Matrix.of fun _ _ : Fin 1 ↦ (u_sq k : ℂ))) μ)
    (hp : ∀ i : Fin K, 0 ≤ p i) (hq : 0 ≤ q k) (hc : ∀ i : Fin K, 0 ≤ c k i) (hu : 0 ≤ u_sq k) :
    ∫ ω, Complex.normSq (sisoEstimate (v_k : ℂ)
        (sisoReceivedSignal p q (c k) (s_des ω) (fun i ↦ s_int i ω) (n_k ω) k) - s_des ω) ∂μ =
      sisoMSE q c u_sq p k v_k := by
  rw [integral_normSq_sisoEstimate_sub μ s_des s_int n_k (v_k : ℂ) hs_mem hs_int_mem hs_var
    hs_int_cov hs_des_int_zero hs_des_n_zero hs_int_n_zero hn_law hp hq hc hu, sisoMSEC_ofReal]

/-- Optimal MMSE receiver coefficient $v_k^\star$ in Eq. (26) (`LargeSIMRateDouble.tex:322`):
$v_k = \sqrt{p_k q_k} / (p_k q_k + \sum_{i=1}^K p_i c_{k,i} + u_k^2)$. -/
noncomputable def optimalReceiverCoeff {K : ℕ} (q : Fin K → ℝ) (c : Fin K → Fin K → ℝ)
    (u_sq p : Fin K → ℝ) (k : Fin K) : ℝ :=
  Real.sqrt (p k * q k) / (p k * q k + (∑ i : Fin K, p i * c k i) + u_sq k)

theorem optimalReceiverCoeff_def {K : ℕ} (q : Fin K → ℝ) (c : Fin K → Fin K → ℝ)
    (u_sq p : Fin K → ℝ) (k : Fin K) :
    optimalReceiverCoeff q c u_sq p k =
      Real.sqrt (p k * q k) / (p k * q k + (∑ i : Fin K, p i * c k i) + u_sq k) := by
  rw [optimalReceiverCoeff]

theorem optimalReceiverCoeff_eq_div {K : ℕ} (q : Fin K → ℝ) (c : Fin K → Fin K → ℝ)
    (u_sq p : Fin K → ℝ) (k : Fin K) :
    optimalReceiverCoeff q c u_sq p k =
      Real.sqrt (p k * q k) / (p k * q k + (∑ i : Fin K, c k i * p i) + u_sq k) := by
  rw [optimalReceiverCoeff_def]; simp only [mul_comm (p _) (c k _)]

private lemma mmseOptEqualizer_siso_eq {K : ℕ} (q : Fin K → ℝ) (c : Fin K → Fin K → ℝ)
    (u_sq p : Fin K → ℝ) (k : Fin K) :
    Optimization.mmseOptEqualizer (p k * q k + (∑ i : Fin K, c k i * p i) + u_sq k)
        ((Real.sqrt (q k * p k) : ℝ) : ℂ) =
      ((optimalReceiverCoeff q c u_sq p k : ℝ) : ℂ) := by
  rw [Optimization.mmseOptEqualizer_def, optimalReceiverCoeff_eq_div]
  simp only [RCLike.star_def, Complex.conj_ofReal, Complex.ofReal_div, mul_comm (q k) (p k)]
  push_cast; rfl

private lemma mmseMin_siso_eq {K : ℕ} {q : Fin K → ℝ} {c : Fin K → Fin K → ℝ}
    {u_sq p : Fin K → ℝ} {k : Fin K}
    (hp : 0 ≤ p k) (hq : 0 ≤ q k) (hI : 0 < (∑ i : Fin K, c k i * p i) + u_sq k) :
    Optimization.mmseMin (p k * q k + (∑ i : Fin K, c k i * p i) + u_sq k)
        ((Real.sqrt (q k * p k) : ℝ) : ℂ) =
      1 / (1 + linearFractionalSINR q c u_sq p k) := by
  rw [Optimization.mmseMin_def, inv_one_add_linearFractionalSINR_eq hp hq hI,
    Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_comm (q k) (p k),
    Real.sq_sqrt (mul_nonneg hp hq)]
  ring_nf

/-- Global optimality of `optimalReceiverCoeff` over all complex receiver coefficients
`v_k : ℂ`, proved from `Optimization.mmseMin_le_mmseAffine`. -/
theorem sisoMSEC_optimalReceiverCoeff_le {K : ℕ} {q : Fin K → ℝ}
    {c : Fin K → Fin K → ℝ} {u_sq p : Fin K → ℝ} {k : Fin K}
    (hp : 0 ≤ p k) (hq : 0 ≤ q k) (hI : 0 < (∑ i : Fin K, c k i * p i) + u_sq k) (v_k : ℂ) :
    sisoMSEC q c u_sq p k (optimalReceiverCoeff q c u_sq p k : ℂ) ≤
      sisoMSEC q c u_sq p k v_k := by
  have hT : 0 < p k * q k + (∑ i : Fin K, c k i * p i) + u_sq k := by linarith [mul_nonneg hp hq]
  rw [sisoMSEC_eq_mmseAffine, sisoMSEC_eq_mmseAffine,
    show star (optimalReceiverCoeff q c u_sq p k : ℂ) =
        Optimization.mmseOptEqualizer (p k * q k + (∑ i : Fin K, c k i * p i) + u_sq k)
          ((Real.sqrt (q k * p k) : ℝ) : ℂ) by
      rw [mmseOptEqualizer_siso_eq, RCLike.star_def, Complex.conj_ofReal],
    Optimization.mmseAffine_mmseOptEqualizer hT.ne']
  exact Optimization.mmseMin_le_mmseAffine hT _ _

/-- **Completing-the-square identity for the SISO MSE Eq. (25)**
(`LargeSIMRateDouble.tex:317-325`). -/
theorem sisoMSE_eq_sq_add_inv_one_add_sinr {K : ℕ} {q : Fin K → ℝ}
    {c : Fin K → Fin K → ℝ} {u_sq p : Fin K → ℝ} {k : Fin K}
    (hp : 0 ≤ p k) (hq : 0 ≤ q k) (hI : 0 < (∑ i : Fin K, c k i * p i) + u_sq k) (v_k : ℝ) :
    sisoMSE q c u_sq p k v_k =
      (p k * q k + (∑ i : Fin K, c k i * p i) + u_sq k) *
        (v_k - optimalReceiverCoeff q c u_sq p k) ^ 2 +
      1 / (1 + linearFractionalSINR q c u_sq p k) := by
  have hT_ne : p k * q k + (∑ i : Fin K, c k i * p i) + u_sq k ≠ 0 := by
    linarith [mul_nonneg hp hq]
  rw [← sisoMSEC_ofReal, sisoMSEC_eq_mmseAffine,
    Optimization.mmseAffine_eq_mmseMin_add hT_ne, mmseMin_siso_eq hp hq hI,
    mmseOptEqualizer_siso_eq]
  simp only [RCLike.star_def, Complex.conj_ofReal, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, sq_abs]
  ring

/-- **Substitution identity (`LargeSIMRateDouble.tex:325`)**: inserting `optimalReceiverCoeff`
into Eq. (25) yields $e_k(\mathbf{p}, v_k^\star) = 1 / (1 + \gamma_k(\mathbf{p}))$. -/
theorem sisoMSE_optimalReceiverCoeff {K : ℕ} {q : Fin K → ℝ}
    {c : Fin K → Fin K → ℝ} {u_sq p : Fin K → ℝ} {k : Fin K}
    (hp : 0 ≤ p k) (hq : 0 ≤ q k) (hI : 0 < (∑ i : Fin K, c k i * p i) + u_sq k) :
    sisoMSE q c u_sq p k (optimalReceiverCoeff q c u_sq p k) =
      1 / (1 + linearFractionalSINR q c u_sq p k) := by
  rw [sisoMSE_eq_sq_add_inv_one_add_sinr hp hq hI]; simp

theorem sisoMSE_optimalReceiverCoeff_pos {K : ℕ} {q : Fin K → ℝ}
    {c : Fin K → Fin K → ℝ} {u_sq p : Fin K → ℝ} {k : Fin K}
    (hp : 0 ≤ p k) (hq : 0 ≤ q k) (hI : 0 < (∑ i : Fin K, c k i * p i) + u_sq k) :
    0 < sisoMSE q c u_sq p k (optimalReceiverCoeff q c u_sq p k) :=
  (sisoMSE_optimalReceiverCoeff hp hq hI).symm ▸
    div_pos one_pos (one_add_linearFractionalSINR_pos hp hq hI)

/-- **Global optimality of the MMSE receiver coefficient $v_k^\star$ in Eq. (26)**
(`LargeSIMRateDouble.tex:320-325`): $e_k(\mathbf{p}, v_k^\star) \le e_k(\mathbf{p}, v_k)$. -/
theorem sisoMSE_optimalReceiverCoeff_le {K : ℕ} {q : Fin K → ℝ}
    {c : Fin K → Fin K → ℝ} {u_sq p : Fin K → ℝ} {k : Fin K}
    (hp : 0 ≤ p k) (hq : 0 ≤ q k) (hI : 0 < (∑ i : Fin K, c k i * p i) + u_sq k) (v_k : ℝ) :
    sisoMSE q c u_sq p k (optimalReceiverCoeff q c u_sq p k) ≤ sisoMSE q c u_sq p k v_k := by
  rw [← sisoMSEC_ofReal, ← sisoMSEC_ofReal]
  exact sisoMSEC_optimalReceiverCoeff_le hp hq hI (v_k : ℂ)

theorem sisoMSE_pos {K : ℕ} {q : Fin K → ℝ}
    {c : Fin K → Fin K → ℝ} {u_sq p : Fin K → ℝ} {k : Fin K}
    (hp : 0 ≤ p k) (hq : 0 ≤ q k) (hI : 0 < (∑ i : Fin K, c k i * p i) + u_sq k) (v_k : ℝ) :
    0 < sisoMSE q c u_sq p k v_k :=
  lt_of_lt_of_le (sisoMSE_optimalReceiverCoeff_pos hp hq hI)
    (sisoMSE_optimalReceiverCoeff_le hp hq hI v_k)

/-- Uniqueness of the MMSE receiver coefficient $v_k^\star$. -/
theorem sisoMSE_eq_optimal_iff {K : ℕ} {q : Fin K → ℝ}
    {c : Fin K → Fin K → ℝ} {u_sq p : Fin K → ℝ} {k : Fin K}
    (hp : 0 ≤ p k) (hq : 0 ≤ q k) (hI : 0 < (∑ i : Fin K, c k i * p i) + u_sq k) (v_k : ℝ) :
    sisoMSE q c u_sq p k v_k =
        sisoMSE q c u_sq p k (optimalReceiverCoeff q c u_sq p k) ↔
      v_k = optimalReceiverCoeff q c u_sq p k := by
  rw [sisoMSE_optimalReceiverCoeff hp hq hI, sisoMSE_eq_sq_add_inv_one_add_sinr hp hq hI v_k]
  have hT : 0 < p k * q k + (∑ i : Fin K, c k i * p i) + u_sq k := by linarith [mul_nonneg hp hq]
  refine ⟨fun h ↦ ?_, fun hv ↦ by rw [hv]; ring⟩
  rcases mul_eq_zero.mp (by linarith : (p k * q k + (∑ i, c k i * p i) + u_sq k) *
      (v_k - optimalReceiverCoeff q c u_sq p k) ^ 2 = 0) with hT0 | hsq0
  · linarith
  · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)

/-! ### 3. Weighted MMSE Reformulation $(\mathcal{P}2.1)$ Eq. (27) and Sum-SE Equivalence -/

/-- Per-user weighted MMSE cost term $d_k e_k - \ln(d_k)$ (`LargeSIMRateDouble.tex:327`). -/
noncomputable def wmmseUserTerm (d_k e_k : ℝ) : ℝ := d_k * e_k - Real.log d_k

theorem wmmseUserTerm_def (d_k e_k : ℝ) :
    wmmseUserTerm d_k e_k = d_k * e_k - Real.log d_k := by rw [wmmseUserTerm]

/-- Bridge identifying `wmmseUserTerm` with `Optimization.wmseNat` in `PaperLib`. -/
theorem wmmseUserTerm_eq_wmseNat (d_k e_k : ℝ) :
    wmmseUserTerm d_k e_k = Optimization.wmseNat d_k e_k := by
  rw [wmmseUserTerm_def, Optimization.wmseNat_def]

/-- Optimal auxiliary WMMSE weight $d_k^\star = e_k^{-1} = 1 + \gamma_k$
(`LargeSIMRateDouble.tex:325-327`). -/
noncomputable def optimalWmmseWeight (e_k : ℝ) : ℝ := 1 / e_k

theorem optimalWmmseWeight_def (e_k : ℝ) :
    optimalWmmseWeight e_k = 1 / e_k := by rw [optimalWmmseWeight]

theorem optimalWmmseWeight_pos {e_k : ℝ} (he : 0 < e_k) : 0 < optimalWmmseWeight e_k := by
  rw [optimalWmmseWeight_def]; exact div_pos one_pos he

theorem wmmseUserTerm_optimalWmmseWeight {e_k : ℝ} (he : 0 < e_k) :
    wmmseUserTerm (optimalWmmseWeight e_k) e_k = 1 + Real.log e_k := by
  rw [wmmseUserTerm_def, optimalWmmseWeight_def, one_div_mul_cancel he.ne', one_div, Real.log_inv]
  ring

/-- Fundamental WMMSE inequality derived from `Optimization.one_add_log_le_wmseNat`. -/
theorem wmmseUserTerm_ge_one_add_log {d_k e_k : ℝ} (hd : 0 < d_k) (he : 0 < e_k) :
    1 + Real.log e_k ≤ wmmseUserTerm d_k e_k := by
  rw [wmmseUserTerm_eq_wmseNat]
  exact Optimization.one_add_log_le_wmseNat hd he

/-- Total WMMSE objective $\sum_{k=1}^K \left(d_k e_k(\mathbf{p}, v_k) - \ln(d_k)\right)$
underlying problem $(\mathcal{P}2.1)$ (`LargeSIMRateDouble.tex:327`). -/
noncomputable def wmmseObjective {K : ℕ} (q : Fin K → ℝ) (c : Fin K → Fin K → ℝ)
    (u_sq p v d : Fin K → ℝ) : ℝ :=
  ∑ k : Fin K, (d k * sisoMSE q c u_sq p k (v k) - Real.log (d k))

theorem wmmseObjective_def {K : ℕ} (q : Fin K → ℝ) (c : Fin K → Fin K → ℝ)
    (u_sq p v d : Fin K → ℝ) :
    wmmseObjective q c u_sq p v d =
      ∑ k : Fin K, (d k * sisoMSE q c u_sq p k (v k) - Real.log (d k)) := by rw [wmmseObjective]

/-- Printed WMMSE objective $K \sum_{k=1}^K \left(d_k e_k(\mathbf{p}, v_k) - \ln(d_k)\right)$
with the constant prefactor $K$ as written in Eq. (27) (`LargeSIMRateDouble.tex:327`). -/
noncomputable def printedWmmseObjective {K : ℕ} (q : Fin K → ℝ) (c : Fin K → Fin K → ℝ)
    (u_sq p v d : Fin K → ℝ) : ℝ :=
  (K : ℝ) * ∑ k : Fin K, (d k * sisoMSE q c u_sq p k (v k) - Real.log (d k))

theorem printedWmmseObjective_def {K : ℕ} (q : Fin K → ℝ) (c : Fin K → Fin K → ℝ)
    (u_sq p v d : Fin K → ℝ) :
    printedWmmseObjective q c u_sq p v d =
      (K : ℝ) * ∑ k : Fin K, (d k * sisoMSE q c u_sq p k (v k) - Real.log (d k)) := by
  rw [printedWmmseObjective]

theorem printedWmmseObjective_eq_mul_wmmseObjective {K : ℕ} (q : Fin K → ℝ)
    (c : Fin K → Fin K → ℝ) (u_sq p v d : Fin K → ℝ) :
    printedWmmseObjective q c u_sq p v d = (K : ℝ) * wmmseObjective q c u_sq p v d := by
  rw [printedWmmseObjective_def, wmmseObjective_def]

/-- Evaluating `wmmseObjective` at $v_k^\star(\mathbf{p})$ and
$d_k^\star(\mathbf{p}) = 1 + \gamma_k(\mathbf{p})$ yields
$K - \ln(2) \, \mathrm{SE}(\gamma(\mathbf{p}))$ (`LargeSIMRateDouble.tex:325-332`). -/
theorem wmmseObjective_at_optimal_v_d {K : ℕ} {q : Fin K → ℝ}
    {c : Fin K → Fin K → ℝ} {u_sq p : Fin K → ℝ}
    (hp : ∀ k : Fin K, 0 ≤ p k) (hq : ∀ k : Fin K, 0 ≤ q k)
    (hI : ∀ k : Fin K, 0 < (∑ i : Fin K, c k i * p i) + u_sq k) :
    wmmseObjective q c u_sq p (optimalReceiverCoeff q c u_sq p)
        (fun k ↦ 1 + linearFractionalSINR q c u_sq p k) =
      (K : ℝ) - Real.log 2 * sumSpectralEfficiency (linearFractionalSINR q c u_sq p) := by
  rw [wmmseObjective_def, sumSpectralEfficiency_def]
  have hlog2 : Real.log 2 ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num)
  have hterm : ∀ k : Fin K,
      (1 + linearFractionalSINR q c u_sq p k) *
          sisoMSE q c u_sq p k (optimalReceiverCoeff q c u_sq p k) -
        Real.log (1 + linearFractionalSINR q c u_sq p k) =
      1 - Real.log 2 * Real.logb 2 (1 + linearFractionalSINR q c u_sq p k) := fun k ↦ by
    rw [sisoMSE_optimalReceiverCoeff (hp k) (hq k) (hI k),
      mul_one_div_cancel (one_add_linearFractionalSINR_pos (hp k) (hq k) (hI k)).ne',
      Real.logb, mul_div_cancel₀ _ hlog2]
  rw [Finset.sum_congr rfl fun k _ ↦ hterm k, Finset.sum_sub_distrib, ← Finset.mul_sum]; simp

/-- **Universal WMMSE lower bound (`LargeSIMRateDouble.tex:325-332`)**: for any
$\mathbf{v} \in \mathbb{R}^K$ and $\mathbf{d} \in (0, \infty)^K$,
$K - \ln(2) \, \mathrm{SE}(\gamma(\mathbf{p})) \le
\mathrm{wmmseObjective}\ q\ c\ u_{\mathrm{sq}}\ \mathbf{p}\ \mathbf{v}\ \mathbf{d}$. -/
theorem wmmseObjective_lower_bound {K : ℕ} {q : Fin K → ℝ}
    {c : Fin K → Fin K → ℝ} {u_sq p : Fin K → ℝ}
    (hp : ∀ k : Fin K, 0 ≤ p k) (hq : ∀ k : Fin K, 0 ≤ q k)
    (hI : ∀ k : Fin K, 0 < (∑ i : Fin K, c k i * p i) + u_sq k)
    (v d : Fin K → ℝ) (hd : ∀ k : Fin K, 0 < d k) :
    (K : ℝ) - Real.log 2 * sumSpectralEfficiency (linearFractionalSINR q c u_sq p) ≤
      wmmseObjective q c u_sq p v d := by
  rw [← wmmseObjective_at_optimal_v_d hp hq hI, wmmseObjective_def, wmmseObjective_def]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have he_opt_pos := sisoMSE_optimalReceiverCoeff_pos (hp k) (hq k) (hI k)
  have he_pos := sisoMSE_pos (hp k) (hq k) (hI k) (v k)
  have he_le := sisoMSE_optimalReceiverCoeff_le (hp k) (hq k) (hI k) (v k)
  have hpos_sinr := one_add_linearFractionalSINR_pos (hp k) (hq k) (hI k)
  have h_opt_val : (1 + linearFractionalSINR q c u_sq p k) *
      sisoMSE q c u_sq p k (optimalReceiverCoeff q c u_sq p k) -
      Real.log (1 + linearFractionalSINR q c u_sq p k) =
      1 + Real.log (sisoMSE q c u_sq p k (optimalReceiverCoeff q c u_sq p k)) := by
    rw [sisoMSE_optimalReceiverCoeff (hp k) (hq k) (hI k),
      mul_one_div_cancel hpos_sinr.ne', one_div, Real.log_inv]; ring
  rw [h_opt_val]
  have hwmmse := wmmseUserTerm_ge_one_add_log (hd k) he_pos
  rw [wmmseUserTerm_def] at hwmmse
  linarith [Real.log_le_log he_opt_pos he_le]

/-- **Equivalence of Problems $(\mathcal{P}2)$ and $(\mathcal{P}2.1)$ over an arbitrary feasible
set $S$** (`LargeSIMRateDouble.tex:332`). -/
theorem wmmse_min_iff_sumSE_max {K : ℕ} {q : Fin K → ℝ}
    {c : Fin K → Fin K → ℝ} {u_sq : Fin K → ℝ}
    (S : Set (Fin K → ℝ)) (hpS : ∀ p ∈ S, ∀ k : Fin K, 0 ≤ p k) (hq : ∀ k : Fin K, 0 ≤ q k)
    (hIS : ∀ p ∈ S, ∀ k : Fin K, 0 < (∑ i : Fin K, c k i * p i) + u_sq k)
    {p_star : Fin K → ℝ} (hp_star : p_star ∈ S) :
    (∀ p ∈ S, sumSpectralEfficiency (linearFractionalSINR q c u_sq p) ≤
        sumSpectralEfficiency (linearFractionalSINR q c u_sq p_star)) ↔
    (∀ p ∈ S, ∀ (v d : Fin K → ℝ), (∀ k : Fin K, 0 < d k) →
      wmmseObjective q c u_sq p_star (optimalReceiverCoeff q c u_sq p_star)
          (fun k ↦ 1 + linearFractionalSINR q c u_sq p_star k) ≤
        wmmseObjective q c u_sq p v d) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [wmmseObjective_at_optimal_v_d (hpS p_star hp_star) hq (hIS p_star hp_star)]
  constructor
  · intro hmax p hp v d hd
    have hlb := wmmseObjective_lower_bound (hpS p hp) hq (hIS p hp) v d hd
    linarith [mul_le_mul_of_nonneg_left (hmax p hp) hlog2_pos.le]
  · intro hmin p hp
    have hd_pos : ∀ k : Fin K, 0 < 1 + linearFractionalSINR q c u_sq p k :=
      fun k ↦ one_add_linearFractionalSINR_pos (hpS p hp k) (hq k) (hIS p hp k)
    have hspec := hmin p hp (optimalReceiverCoeff q c u_sq p)
      (fun k ↦ 1 + linearFractionalSINR q c u_sq p k) hd_pos
    rw [wmmseObjective_at_optimal_v_d (hpS p hp) hq (hIS p hp)] at hspec
    exact le_of_mul_le_mul_left (by linarith) hlog2_pos

/-- **Full equivalence between $(\mathcal{P}2)$ (equality budget) and $(\mathcal{P}2.1)$
(inequality budget)** (`LargeSIMRateDouble.tex:293-332`). -/
theorem wmmse_min_powerLe_iff_sumSE_max_powerEq {K : ℕ} (hK : 0 < K) {P_T : ℝ} (hP : 0 < P_T)
    {q : Fin K → ℝ} {c : Fin K → Fin K → ℝ} {u_sq p_star : Fin K → ℝ}
    (hq : ∀ k, 0 < q k) (hc : ∀ k i, 0 ≤ c k i) (hu : ∀ k, 0 < u_sq k)
    (hp_star : IsFeasiblePowerLe p_star P_T) :
    (IsFeasiblePowerEq p_star P_T ∧
      ∀ p : Fin K → ℝ, IsFeasiblePowerEq p P_T →
        sumSpectralEfficiency (linearFractionalSINR q c u_sq p) ≤
          sumSpectralEfficiency (linearFractionalSINR q c u_sq p_star)) ↔
    (∀ p : Fin K → ℝ, IsFeasiblePowerLe p P_T → ∀ (v d : Fin K → ℝ), (∀ k : Fin K, 0 < d k) →
      wmmseObjective q c u_sq p_star (optimalReceiverCoeff q c u_sq p_star)
          (fun k ↦ 1 + linearFractionalSINR q c u_sq p_star k) ≤
        wmmseObjective q c u_sq p v d) := by
  let S_Le : Set (Fin K → ℝ) := {p | IsFeasiblePowerLe p P_T}
  have hpS : ∀ p ∈ S_Le, ∀ k : Fin K, 0 ≤ p k := fun _ hp k ↦ hp.2 k
  have hIS : ∀ p ∈ S_Le, ∀ k : Fin K, 0 < (∑ i : Fin K, c k i * p i) + u_sq k := fun _ hp k ↦
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hc k i) (hp.2 i)) (hu k)
  have h_wmmse := wmmse_min_iff_sumSE_max S_Le hpS (fun k ↦ (hq k).le) hIS hp_star
  constructor
  · rintro ⟨hp_eq, hmax_eq⟩
    exact h_wmmse.mp ((sumSE_max_powerEq_iff_powerLe hq hc hu hp_eq).mp hmax_eq)
  · intro hmin
    have hmax_le := h_wmmse.mpr hmin
    exact ⟨isMax_sumSE_powerLe_implies_powerEq hK hP hq hc hu hp_star hmax_le,
      fun p hp ↦ hmax_le p hp.to_le⟩

/-- Exact equivalence between $(\mathcal{P}2)$ and the printed WMMSE formulation $(\mathcal{P}2.1)$
in Eq. (27) (`LargeSIMRateDouble.tex:327`) including the positive constant prefactor $K > 0$. -/
theorem printedWmmse_min_powerLe_iff_sumSE_max_powerEq {K : ℕ} (hK : 0 < K) {P_T : ℝ}
    (hP : 0 < P_T) {q : Fin K → ℝ} {c : Fin K → Fin K → ℝ} {u_sq p_star : Fin K → ℝ}
    (hq : ∀ k, 0 < q k) (hc : ∀ k i, 0 ≤ c k i) (hu : ∀ k, 0 < u_sq k)
    (hp_star : IsFeasiblePowerLe p_star P_T) :
    (IsFeasiblePowerEq p_star P_T ∧
      ∀ p : Fin K → ℝ, IsFeasiblePowerEq p P_T →
        sumSpectralEfficiency (linearFractionalSINR q c u_sq p) ≤
          sumSpectralEfficiency (linearFractionalSINR q c u_sq p_star)) ↔
    (∀ p : Fin K → ℝ, IsFeasiblePowerLe p P_T → ∀ (v d : Fin K → ℝ), (∀ k : Fin K, 0 < d k) →
      printedWmmseObjective q c u_sq p_star (optimalReceiverCoeff q c u_sq p_star)
          (fun k ↦ 1 + linearFractionalSINR q c u_sq p_star k) ≤
        printedWmmseObjective q c u_sq p v d) := by
  rw [wmmse_min_powerLe_iff_sumSE_max_powerEq hK hP hq hc hu hp_star]
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  simp only [printedWmmseObjective_eq_mul_wmmseObjective]
  exact ⟨fun h p hp v d hd ↦ mul_le_mul_of_nonneg_left (h p hp v d hd) hKpos.le,
    fun h p hp v d hd ↦ le_of_mul_le_mul_left (h p hp v d hd) hKpos⟩

/-! ### 4. Closed-Form Power Update Eq. (28), KKT Lagrange Multipliers, and $K = 1$ Optimality -/

/-- Effective quadratic coefficient $A_k = q_k d_k v_k^2 + \sum_{i=1}^K d_i v_i^2 c_{i,k}$ of
$p_k$ in $\sum_{i=1}^K d_i e_i(\mathbf{p}, v_i)$ (`LargeSIMRateDouble.tex:334`). -/
noncomputable def wmmsePowerDenominator {K : ℕ} (q : Fin K → ℝ)
    (c : Fin K → Fin K → ℝ) (v d : Fin K → ℝ) (k : Fin K) : ℝ :=
  q k * d k * (v k) ^ 2 + ∑ i : Fin K, d i * (v i) ^ 2 * c i k

theorem wmmsePowerDenominator_def {K : ℕ} (q : Fin K → ℝ)
    (c : Fin K → Fin K → ℝ) (v d : Fin K → ℝ) (k : Fin K) :
    wmmsePowerDenominator q c v d k =
      q k * d k * (v k) ^ 2 + ∑ i : Fin K, d i * (v i) ^ 2 * c i k := by
  rw [wmmsePowerDenominator]

/-- Unconstrained stationary power update
$p_k^{\mathrm{unc}} = q_k d_k^2 v_k^2 / A_k^2$ (`LargeSIMRateDouble.tex:334`). -/
noncomputable def unconstrainedPowerUpdate {K : ℕ} (q : Fin K → ℝ)
    (c : Fin K → Fin K → ℝ) (v d : Fin K → ℝ) (k : Fin K) : ℝ :=
  (q k * (d k) ^ 2 * (v k) ^ 2) /
    (q k * d k * (v k) ^ 2 + ∑ i : Fin K, d i * (v i) ^ 2 * c i k) ^ 2

theorem unconstrainedPowerUpdate_def {K : ℕ} (q : Fin K → ℝ)
    (c : Fin K → Fin K → ℝ) (v d : Fin K → ℝ) (k : Fin K) :
    unconstrainedPowerUpdate q c v d k =
      (q k * (d k) ^ 2 * (v k) ^ 2) / (wmmsePowerDenominator q c v d k) ^ 2 := by
  rw [unconstrainedPowerUpdate, wmmsePowerDenominator]

theorem unconstrainedPowerUpdate_nonneg {K : ℕ} {q : Fin K → ℝ}
    (c : Fin K → Fin K → ℝ) (v d : Fin K → ℝ) {k : Fin K} (hq : 0 ≤ q k) :
    0 ≤ unconstrainedPowerUpdate q c v d k := by
  rw [unconstrainedPowerUpdate_def]; positivity

/-- Closed-form clipped power update $p_k = \min(P_{\mathrm{T}}, p_k^{\mathrm{unc}})$ in Eq. (28)
(`LargeSIMRateDouble.tex:334`). -/
noncomputable def closedFormPowerUpdate {K : ℕ} (P_T : ℝ) (q : Fin K → ℝ)
    (c : Fin K → Fin K → ℝ) (v d : Fin K → ℝ) (k : Fin K) : ℝ :=
  min P_T (unconstrainedPowerUpdate q c v d k)

theorem closedFormPowerUpdate_def {K : ℕ} (P_T : ℝ) (q : Fin K → ℝ)
    (c : Fin K → Fin K → ℝ) (v d : Fin K → ℝ) (k : Fin K) :
    closedFormPowerUpdate P_T q c v d k =
      min P_T (unconstrainedPowerUpdate q c v d k) := by rw [closedFormPowerUpdate]

theorem closedFormPowerUpdate_nonneg {K : ℕ} {P_T : ℝ} (hP : 0 ≤ P_T)
    {q : Fin K → ℝ} (c : Fin K → Fin K → ℝ) (v d : Fin K → ℝ) {k : Fin K} (hq : 0 ≤ q k) :
    0 ≤ closedFormPowerUpdate P_T q c v d k := by
  rw [closedFormPowerUpdate_def]; exact le_min hP (unconstrainedPowerUpdate_nonneg c v d hq)

theorem closedFormPowerUpdate_le_totalPower {K : ℕ} (P_T : ℝ) (q : Fin K → ℝ)
    (c : Fin K → Fin K → ℝ) (v d : Fin K → ℝ) (k : Fin K) :
    closedFormPowerUpdate P_T q c v d k ≤ P_T := by
  rw [closedFormPowerUpdate_def]; exact min_le_left P_T _

private lemma sum_interference_update_sub {K : ℕ} (c : Fin K → Fin K → ℝ)
    (p : Fin K → ℝ) (k : Fin K) (x y : ℝ) (i : Fin K) :
    (∑ j : Fin K, c i j * Function.update p k x j) -
        (∑ j : Fin K, c i j * Function.update p k y j) = c i k * (x - y) := by
  rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  simp only [Function.update_self]
  rw [Finset.sum_eq_zero fun j hj ↦ by
    simp [Function.update_of_ne (Finset.ne_of_mem_erase hj)], add_zero]; ring

private lemma wmmseObjective_update_sub {K : ℕ} (q : Fin K → ℝ)
    (c : Fin K → Fin K → ℝ) (u_sq p v d : Fin K → ℝ) (k : Fin K) (x y : ℝ) :
    wmmseObjective q c u_sq (Function.update p k x) v d -
        wmmseObjective q c u_sq (Function.update p k y) v d =
      wmmsePowerDenominator q c v d k * (x - y) -
        2 * d k * v k * (Real.sqrt (q k * x) - Real.sqrt (q k * y)) := by
  rw [wmmseObjective_def, wmmseObjective_def, wmmsePowerDenominator_def, ← Finset.sum_sub_distrib]
  have hterm : ∀ i : Fin K,
      (d i * sisoMSE q c u_sq (Function.update p k x) i (v i) - Real.log (d i)) -
          (d i * sisoMSE q c u_sq (Function.update p k y) i (v i) - Real.log (d i)) =
        d i * (v i) ^ 2 * c i k * (x - y) +
          (d i * (v i) ^ 2 * q i * (Function.update p k x i - Function.update p k y i) -
            2 * d i * v i * (Real.sqrt (q i * Function.update p k x i) -
              Real.sqrt (q i * Function.update p k y i))) := fun i ↦ by
    rw [sisoMSE_def, sisoMSE_def]
    have hsum : (∑ j : Fin K, c i j * Function.update p k x j) =
        (∑ j : Fin K, c i j * Function.update p k y j) + c i k * (x - y) := by
      linarith [sum_interference_update_sub c p k x y i]
    rw [hsum]; ring
  have hsecond : (∑ i : Fin K,
      (d i * (v i) ^ 2 * q i * (Function.update p k x i - Function.update p k y i) -
        2 * d i * v i * (Real.sqrt (q i * Function.update p k x i) -
          Real.sqrt (q i * Function.update p k y i)))) =
      d k * (v k) ^ 2 * q k * (x - y) -
        2 * d k * v k * (Real.sqrt (q k * x) - Real.sqrt (q k * y)) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]; simp only [Function.update_self]
    rw [Finset.sum_eq_zero fun i hi ↦ by
      simp [Function.update_of_ne (Finset.ne_of_mem_erase hi)], add_zero]
  simp_rw [hterm]; rw [Finset.sum_add_distrib, ← Finset.sum_mul, hsecond]; ring

private lemma sqrt_decomp_term {q_k d_k v_k B p_k : ℝ} (hq : 0 ≤ q_k) (hd : 0 ≤ d_k)
    (hv : 0 ≤ v_k) (hB : 0 < B) (hp_k : 0 ≤ p_k) :
    let p_opt := (q_k * d_k ^ 2 * v_k ^ 2) / B ^ 2
    B * (p_k - p_opt) - 2 * d_k * v_k * (Real.sqrt (q_k * p_k) - Real.sqrt (q_k * p_opt)) =
      B * (Real.sqrt p_k - (Real.sqrt q_k * d_k * v_k) / B) ^ 2 := by
  intro p_opt
  have hp_opt_eq : p_opt = ((Real.sqrt q_k * d_k * v_k) / B) ^ 2 := by
    dsimp [p_opt]; rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hq]
  have hS_nn : 0 ≤ (Real.sqrt q_k * d_k * v_k) / B := by positivity
  rw [hp_opt_eq, Real.sqrt_mul hq, Real.sqrt_mul hq, Real.sqrt_sq hS_nn,
    show p_k = (Real.sqrt p_k) ^ 2 from (Real.sq_sqrt hp_k).symm,
    Real.sqrt_sq (Real.sqrt_nonneg p_k)]
  field_simp [hB.ne']; ring

/-- **Completing-the-square decomposition of the WMMSE objective with respect to $\sqrt{p_k}$**
(`LargeSIMRateDouble.tex:333-335`). -/
theorem wmmse_sum_decomp_in_sqrt_p {K : ℕ} {q : Fin K → ℝ}
    {c : Fin K → Fin K → ℝ} (u_sq p v d : Fin K → ℝ) {k : Fin K}
    (hq : 0 ≤ q k) (hd : 0 ≤ d k) (hv : 0 ≤ v k)
    (hA : 0 < wmmsePowerDenominator q c v d k) {p_k : ℝ} (hp_k : 0 ≤ p_k) :
    wmmseObjective q c u_sq (Function.update p k p_k) v d -
        wmmseObjective q c u_sq
          (Function.update p k (unconstrainedPowerUpdate q c v d k)) v d =
      wmmsePowerDenominator q c v d k *
        (Real.sqrt p_k -
          (Real.sqrt (q k) * d k * v k) / wmmsePowerDenominator q c v d k) ^ 2 := by
  rw [wmmseObjective_update_sub, unconstrainedPowerUpdate_def]
  exact sqrt_decomp_term hq hd hv hA hp_k

/-- **Global coordinate optimality of `unconstrainedPowerUpdate`**
(`LargeSIMRateDouble.tex:333-335`). -/
theorem unconstrainedPowerUpdate_minimizes_wmmse {K : ℕ} {q : Fin K → ℝ}
    {c : Fin K → Fin K → ℝ} (u_sq p v d : Fin K → ℝ) {k : Fin K}
    (hq : 0 ≤ q k) (hd : 0 ≤ d k) (hv : 0 ≤ v k)
    (hA : 0 < wmmsePowerDenominator q c v d k) {p_k : ℝ} (hp_k : 0 ≤ p_k) :
    wmmseObjective q c u_sq
        (Function.update p k (unconstrainedPowerUpdate q c v d k)) v d ≤
      wmmseObjective q c u_sq (Function.update p k p_k) v d := by
  have hdiff := wmmse_sum_decomp_in_sqrt_p u_sq p v d hq hd hv hA hp_k
  linarith [mul_nonneg hA.le (sq_nonneg (Real.sqrt p_k -
    (Real.sqrt (q k) * d k * v k) / wmmsePowerDenominator q c v d k))]

/-- Lagrange-multiplier KKT power update
$p_k(\lambda) = q_k d_k^2 v_k^2 / (A_k + \lambda)^2$ for total power constraint
$\sum_{k=1}^K p_k \le P_{\mathrm{T}}$ (`LargeSIMRateDouble.tex:327-334`). -/
noncomputable def lagrangePowerUpdate {K : ℕ} (lam : ℝ) (q : Fin K → ℝ)
    (c : Fin K → Fin K → ℝ) (v d : Fin K → ℝ) (k : Fin K) : ℝ :=
  (q k * (d k) ^ 2 * (v k) ^ 2) / (wmmsePowerDenominator q c v d k + lam) ^ 2

theorem lagrangePowerUpdate_def {K : ℕ} (lam : ℝ) (q : Fin K → ℝ)
    (c : Fin K → Fin K → ℝ) (v d : Fin K → ℝ) (k : Fin K) :
    lagrangePowerUpdate lam q c v d k =
      (q k * (d k) ^ 2 * (v k) ^ 2) / (wmmsePowerDenominator q c v d k + lam) ^ 2 := by
  rw [lagrangePowerUpdate]

@[simp]
theorem lagrangePowerUpdate_zero {K : ℕ} (q : Fin K → ℝ) (c : Fin K → Fin K → ℝ)
    (v d : Fin K → ℝ) (k : Fin K) :
    lagrangePowerUpdate 0 q c v d k = unconstrainedPowerUpdate q c v d k := by
  simp [lagrangePowerUpdate_def, unconstrainedPowerUpdate_def]

theorem lagrangePowerUpdate_nonneg {K : ℕ} (lam : ℝ) {q : Fin K → ℝ}
    (c : Fin K → Fin K → ℝ) (v d : Fin K → ℝ) {k : Fin K} (hq : 0 ≤ q k) :
    0 ≤ lagrangePowerUpdate lam q c v d k := by
  rw [lagrangePowerUpdate_def]; positivity

/-- **Global separable decomposition of the WMMSE Lagrangian**
$L(\mathbf{p}, \lambda) = \mathrm{wmmseObjective}(\mathbf{p}) + \lambda \sum_k p_k$. -/
theorem wmmse_add_lam_sum_decomp {K : ℕ} {q : Fin K → ℝ} {c : Fin K → Fin K → ℝ}
    (u_sq p v d : Fin K → ℝ) (lam : ℝ) (hq : ∀ k : Fin K, 0 ≤ q k)
    (hd : ∀ k : Fin K, 0 ≤ d k) (hv : ∀ k : Fin K, 0 ≤ v k)
    (hA : ∀ k : Fin K, 0 < wmmsePowerDenominator q c v d k + lam) (hp : ∀ k : Fin K, 0 ≤ p k) :
    let p_lam := lagrangePowerUpdate lam q c v d
    (wmmseObjective q c u_sq p v d + lam * ∑ k : Fin K, p k) -
        (wmmseObjective q c u_sq p_lam v d + lam * ∑ k : Fin K, p_lam k) =
      ∑ k : Fin K, (wmmsePowerDenominator q c v d k + lam) *
        (Real.sqrt (p k) -
          (Real.sqrt (q k) * d k * v k) / (wmmsePowerDenominator q c v d k + lam)) ^ 2 := by
  intro p_lam
  have hobj_sub :
      wmmseObjective q c u_sq p v d - wmmseObjective q c u_sq p_lam v d =
        ∑ k : Fin K, (wmmsePowerDenominator q c v d k * (p k - p_lam k) -
          2 * d k * v k * (Real.sqrt (q k * p k) - Real.sqrt (q k * p_lam k))) := by
    rw [wmmseObjective_def, wmmseObjective_def, ← Finset.sum_sub_distrib]
    have hsplit : ∀ i : Fin K,
        (d i * sisoMSE q c u_sq p i (v i) - Real.log (d i)) -
            (d i * sisoMSE q c u_sq p_lam i (v i) - Real.log (d i)) =
          (q i * d i * (v i) ^ 2 * (p i - p_lam i) -
            2 * d i * v i * (Real.sqrt (q i * p i) - Real.sqrt (q i * p_lam i))) +
            ∑ k : Fin K, d i * (v i) ^ 2 * c i k * (p k - p_lam k) := fun i ↦ by
      rw [sisoMSE_def, sisoMSE_def]
      calc
        _ = (q i * d i * (v i) ^ 2 * (p i - p_lam i) -
              2 * d i * v i * (Real.sqrt (q i * p i) - Real.sqrt (q i * p_lam i))) +
              d i * (v i) ^ 2 * ((∑ k, c i k * p k) - ∑ k, c i k * p_lam k) := by ring
        _ = _ := by
          rw [← Finset.sum_sub_distrib, Finset.mul_sum]
          congr 1; exact Finset.sum_congr rfl fun k _ ↦ by ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [wmmsePowerDenominator_def, ← Finset.sum_mul]; ring
  have hlam_sub : lam * ∑ k : Fin K, p k - lam * ∑ k : Fin K, p_lam k =
      ∑ k : Fin K, lam * (p k - p_lam k) := by
    rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
  rw [show (wmmseObjective q c u_sq p v d + lam * ∑ k, p k) -
      (wmmseObjective q c u_sq p_lam v d + lam * ∑ k, p_lam k) =
      (wmmseObjective q c u_sq p v d - wmmseObjective q c u_sq p_lam v d) +
      (lam * ∑ k, p k - lam * ∑ k, p_lam k) by ring,
    hobj_sub, hlam_sub, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [show wmmsePowerDenominator q c v d k * (p k - p_lam k) -
      2 * d k * v k * (Real.sqrt (q k * p k) - Real.sqrt (q k * p_lam k)) +
      lam * (p k - p_lam k) =
      (wmmsePowerDenominator q c v d k + lam) * (p k - p_lam k) -
      2 * d k * v k * (Real.sqrt (q k * p k) - Real.sqrt (q k * p_lam k)) by ring]
  simpa [p_lam, lagrangePowerUpdate_def] using
    sqrt_decomp_term (hq k) (hd k) (hv k) (hA k) (hp k)

/-- **Global KKT optimality of `lagrangePowerUpdate`**: if $\lambda \ge 0$ satisfies
$\lambda (\sum_k p_k(\lambda) - P_{\mathrm{T}}) = 0$, then `lagrangePowerUpdate lam q c v d`
globally minimizes `wmmseObjective` over all `p` satisfying `IsFeasiblePowerLe p P_T`. -/
theorem lagrangePowerUpdate_minimizes_wmmse_of_kkt {K : ℕ} {q : Fin K → ℝ}
    {c : Fin K → Fin K → ℝ} (u_sq v d : Fin K → ℝ) {P_T lam : ℝ}
    (hlam : 0 ≤ lam) (hq : ∀ k : Fin K, 0 ≤ q k) (hd : ∀ k : Fin K, 0 ≤ d k)
    (hv : ∀ k : Fin K, 0 ≤ v k) (hA : ∀ k : Fin K, 0 < wmmsePowerDenominator q c v d k + lam)
    (hkkt : lam * (∑ k : Fin K, lagrangePowerUpdate lam q c v d k - P_T) = 0)
    {p : Fin K → ℝ} (hp : IsFeasiblePowerLe p P_T) :
    wmmseObjective q c u_sq (lagrangePowerUpdate lam q c v d) v d ≤
      wmmseObjective q c u_sq p v d := by
  have hnonneg : 0 ≤ (wmmseObjective q c u_sq p v d + lam * ∑ k : Fin K, p k) -
      (wmmseObjective q c u_sq (lagrangePowerUpdate lam q c v d) v d +
        lam * ∑ k : Fin K, lagrangePowerUpdate lam q c v d k) := by
    rw [wmmse_add_lam_sum_decomp u_sq p v d lam hq hd hv hA hp.2]
    exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hA k).le (sq_nonneg _)
  have hsum_lam : lam * ∑ k : Fin K, lagrangePowerUpdate lam q c v d k = lam * P_T := by linarith
  have hsum_p : lam * ∑ k : Fin K, p k ≤ lam * P_T := mul_le_mul_of_nonneg_left hp.1 hlam
  linarith

/-- **Existence of an optimal KKT Lagrange multiplier** for the fixed-$(\mathbf{v}, \mathbf{d})$
WMMSE power subproblem over `IsFeasiblePowerLe · P_T` when $P_{\mathrm{T}} > 0$. -/
theorem exists_lagrangePowerUpdate_optimal {K : ℕ} {q : Fin K → ℝ}
    {c : Fin K → Fin K → ℝ} (u_sq v d : Fin K → ℝ) {P_T : ℝ} (hP : 0 < P_T)
    (hq : ∀ k : Fin K, 0 ≤ q k) (hd : ∀ k : Fin K, 0 ≤ d k) (hv : ∀ k : Fin K, 0 ≤ v k)
    (hA : ∀ k : Fin K, 0 < wmmsePowerDenominator q c v d k) :
    ∃ lam : ℝ, 0 ≤ lam ∧
      IsFeasiblePowerLe (lagrangePowerUpdate lam q c v d) P_T ∧
      lam * (∑ k : Fin K, lagrangePowerUpdate lam q c v d k - P_T) = 0 ∧
      ∀ p : Fin K → ℝ, IsFeasiblePowerLe p P_T →
        wmmseObjective q c u_sq (lagrangePowerUpdate lam q c v d) v d ≤
          wmmseObjective q c u_sq p v d := by
  by_cases hle : ∑ k : Fin K, unconstrainedPowerUpdate q c v d k ≤ P_T
  · refine ⟨0, le_rfl, ⟨by simpa only [lagrangePowerUpdate_zero] using hle,
      fun k ↦ lagrangePowerUpdate_nonneg 0 c v d (hq k)⟩, zero_mul _, fun p hp ↦ ?_⟩
    exact lagrangePowerUpdate_minimizes_wmmse_of_kkt u_sq v d le_rfl hq hd hv
      (fun k ↦ by simpa using hA k) (zero_mul _) hp
  · push Not at hle
    have hK_pos : 0 < K := by
      by_contra hK0
      have hKeq : K = 0 := Nat.eq_zero_of_not_pos hK0
      subst hKeq; simp at hle; linarith
    let f : ℝ → ℝ := fun lam ↦ ∑ k : Fin K, lagrangePowerUpdate lam q c v d k
    let lam_hi : ℝ := ∑ k : Fin K, Real.sqrt ((K : ℝ) * (q k * d k ^ 2 * v k ^ 2) / P_T) + 1
    have hlam_hi_pos : 0 < lam_hi :=
      add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _) zero_lt_one
    have hf0 : P_T < f 0 := by simpa [f, lagrangePowerUpdate_zero] using hle
    have hf_hi : f lam_hi ≤ P_T := by
      have hterm : ∀ k : Fin K, lagrangePowerUpdate lam_hi q c v d k ≤ P_T / (K : ℝ) := fun k ↦ by
        rw [lagrangePowerUpdate_def]
        have hsqrt_le : Real.sqrt ((K : ℝ) * (q k * d k ^ 2 * v k ^ 2) / P_T) ≤
            wmmsePowerDenominator q c v d k + lam_hi := by
          have hle_sum := Finset.single_le_sum
            (f := fun i : Fin K ↦ Real.sqrt ((K : ℝ) * (q i * d i ^ 2 * v i ^ 2) / P_T))
            (fun _ _ ↦ Real.sqrt_nonneg _) (Finset.mem_univ k)
          linarith [hA k]
        have hsq_le : (K : ℝ) * (q k * d k ^ 2 * v k ^ 2) / P_T ≤
            (wmmsePowerDenominator q c v d k + lam_hi) ^ 2 := by
          have hq_k := hq k
          rw [← Real.sq_sqrt (show 0 ≤ (K : ℝ) * (q k * d k ^ 2 * v k ^ 2) / P_T by positivity)]
          exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
        rw [div_le_div_iff₀ (sq_pos_of_pos (add_pos (hA k) hlam_hi_pos))
          (Nat.cast_pos.mpr hK_pos)]
        linarith [(div_le_iff₀ hP).mp hsq_le]
      calc
        f lam_hi ≤ ∑ _ : Fin K, P_T / (K : ℝ) := Finset.sum_le_sum fun k _ ↦ hterm k
        _ = P_T := by
            simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin] using
              mul_div_cancel₀ P_T (Nat.cast_ne_zero.mpr hK_pos.ne' : (K : ℝ) ≠ 0)
    have hcont : ContinuousOn f (Set.Icc 0 lam_hi) := by
      refine continuousOn_finsetSum Finset.univ fun k _ ↦ ?_
      simp only [lagrangePowerUpdate_def]
      exact continuousOn_const.div ((continuous_const.add continuous_id).pow 2).continuousOn
        fun lam hlam ↦ (sq_pos_of_pos (by linarith [hA k, hlam.1])).ne'
    obtain ⟨lam, hlam_mem, hlam_eq⟩ :=
      intermediate_value_Icc' hlam_hi_pos.le hcont ⟨hf_hi, hf0.le⟩
    have hkkt : lam * (∑ k : Fin K, lagrangePowerUpdate lam q c v d k - P_T) = 0 := by
      rw [show ∑ k : Fin K, lagrangePowerUpdate lam q c v d k = P_T from hlam_eq,
        sub_self, mul_zero]
    refine ⟨lam, hlam_mem.1, ⟨hlam_eq.le, fun k ↦ lagrangePowerUpdate_nonneg lam c v d (hq k)⟩,
      hkkt, fun p hp ↦ lagrangePowerUpdate_minimizes_wmmse_of_kkt u_sq v d hlam_mem.1 hq hd hv
        (fun k ↦ by linarith [hA k, hlam_mem.1]) hkkt hp⟩

/-- **$K = 1$ constrained optimality of Eq. (28) (`closedFormPowerUpdate`)**
(`LargeSIMRateDouble.tex:334`). -/
theorem closedFormPowerUpdate_k_one_minimizes_wmmse {P_T : ℝ} (hP : 0 ≤ P_T)
    {q : Fin 1 → ℝ} {c : Fin 1 → Fin 1 → ℝ} (u_sq v d : Fin 1 → ℝ)
    (hq : 0 ≤ q 0) (hd : 0 ≤ d 0) (hv : 0 ≤ v 0)
    (hA : 0 < wmmsePowerDenominator q c v d 0) :
    let p_opt : Fin 1 → ℝ := fun _ ↦ closedFormPowerUpdate P_T q c v d 0
    IsFeasiblePowerLe p_opt P_T ∧
      ∀ p : Fin 1 → ℝ, IsFeasiblePowerLe p P_T →
        wmmseObjective q c u_sq p_opt v d ≤ wmmseObjective q c u_sq p v d := by
  intro p_opt
  have hp_opt_feas : IsFeasiblePowerLe p_opt P_T :=
    ⟨by simp [p_opt, closedFormPowerUpdate_le_totalPower],
      fun _ ↦ closedFormPowerUpdate_nonneg hP c v d hq⟩
  refine ⟨hp_opt_feas, fun p hp ↦ ?_⟩
  rcases eq_or_lt_of_le hP with rfl | hP_pos
  · have hp0 : p 0 = 0 := le_antisymm (by simpa using hp.1) (hp.2 0)
    have hopt0 : p_opt 0 = 0 :=
      le_antisymm (closedFormPowerUpdate_le_totalPower 0 q c v d 0) (hp_opt_feas.2 0)
    rw [show p_opt = p from funext fun k ↦ by rw [Fin.eq_zero k, hopt0, hp0]]
  · by_cases hunc : unconstrainedPowerUpdate q c v d 0 ≤ P_T
    · rw [show p_opt = lagrangePowerUpdate 0 q c v d from funext fun k ↦ by
        rw [Fin.eq_zero k]; simp [p_opt, closedFormPowerUpdate_def, min_eq_right hunc]]
      exact lagrangePowerUpdate_minimizes_wmmse_of_kkt u_sq v d le_rfl
        (fun k ↦ by rw [Fin.eq_zero k]; exact hq) (fun k ↦ by rw [Fin.eq_zero k]; exact hd)
        (fun k ↦ by rw [Fin.eq_zero k]; exact hv) (fun k ↦ by rw [Fin.eq_zero k]; simpa using hA)
        (zero_mul _) hp
    · push Not at hunc
      let A0 := wmmsePowerDenominator q c v d 0
      let B0 := Real.sqrt (q 0 * d 0 ^ 2 * v 0 ^ 2 / P_T)
      have hA_sq : A0 ^ 2 < q 0 * d 0 ^ 2 * v 0 ^ 2 / P_T := by
        rw [unconstrainedPowerUpdate_def] at hunc
        have h1 : P_T * A0 ^ 2 < q 0 * d 0 ^ 2 * v 0 ^ 2 :=
          (lt_div_iff₀ (sq_pos_of_pos hA)).mp hunc
        exact (lt_div_iff₀ hP_pos).mpr (by linarith)
      have hB_gt : A0 < B0 := by
        rw [← Real.sqrt_sq (show 0 ≤ A0 from hA.le)]; exact Real.sqrt_lt_sqrt (sq_nonneg _) hA_sq
      let lam : ℝ := B0 - A0
      have hB_pos : 0 < A0 + lam := by dsimp [lam]; linarith
      have hB_sq : (A0 + lam) ^ 2 = q 0 * d 0 ^ 2 * v 0 ^ 2 / P_T := by
        rw [show A0 + lam = B0 by dsimp [lam]; ring, Real.sq_sqrt (by positivity)]
      have hnum_pos : 0 < q 0 * d 0 ^ 2 * v 0 ^ 2 := by
        have : 0 < A0 ^ 2 * P_T := mul_pos (sq_pos_of_pos hA) hP_pos
        linarith [(lt_div_iff₀ hP_pos).mp hA_sq]
      have hlam_upd : lagrangePowerUpdate lam q c v d 0 = P_T := by
        rw [lagrangePowerUpdate_def]
        change (q 0 * d 0 ^ 2 * v 0 ^ 2) / (A0 + lam) ^ 2 = P_T
        rw [hB_sq, div_div_cancel₀ hnum_pos.ne']
      rw [show p_opt = lagrangePowerUpdate lam q c v d from funext fun k ↦ by
        rw [Fin.eq_zero k]; dsimp [p_opt]
        rw [closedFormPowerUpdate_def, min_eq_left hunc.le, hlam_upd]]
      exact lagrangePowerUpdate_minimizes_wmmse_of_kkt u_sq v d (sub_pos.mpr hB_gt).le
        (fun k ↦ by rw [Fin.eq_zero k]; exact hq) (fun k ↦ by rw [Fin.eq_zero k]; exact hd)
        (fun k ↦ by rw [Fin.eq_zero k]; exact hv) (fun k ↦ by rw [Fin.eq_zero k]; exact hB_pos)
        (by rw [Fin.sum_univ_one, hlam_upd, sub_self, mul_zero]) hp

/-- Genuine-SIM $K = 2, N = 2, L = 1$ counterexample on a non-diagonal correlated channel matrix
`simCorrelationMatrixC 2 2 (1 / 4) (1 / 4) 1` (`R 0 1 ≠ 0`) with feasible initial power
$\mathbf{p}_0 = (1/2, 1/2)$ (`IsFeasiblePowerEq p₀ 1`) and exact WMMSE-optimal $(v, d)$ at
$\mathbf{p}_0$, showing that componentwise clipping $p_k = \min(P_{\mathrm{T}}, p_k^{\mathrm{unc}})$
in Eq. (28) yields total power $2 > 1 = P_{\mathrm{T}}$, violating $(\mathcal{P}2.1)$. -/
theorem counterexample_closedFormPowerUpdate_sum_gt_totalPower :
    let P_T : ℝ := 1
    let R := simCorrelationMatrixC 2 2 (1 / 4) (1 / 4) 1
    let ϕ : Fin 1 → Fin 2 → ℂ := fun _ _ ↦ phaseCoeff 0
    let W : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ 1
    let G := simMatrix ϕ W
    let w : Fin 2 → Fin 2 → ℂ := fun k ↦ Pi.single k 1
    let h_LoS : Fin 2 → Fin 2 → ℂ := fun k ↦ Pi.single k 1
    let β : Fin 2 → ℝ := fun _ ↦ 1
    let κ : Fin 2 → ℝ := fun _ ↦ 1
    let σ : Fin 2 → ℝ := fun _ ↦ 1
    let p₀ : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let q := powerSignalCoeff κ h_LoS G w
    let c := powerInterferenceCoeff κ h_LoS R G w
    let u_sq := powerNoiseVar β κ σ
    let v := optimalReceiverCoeff q c u_sq p₀
    let d : Fin 2 → ℝ := fun k ↦ 1 + linearFractionalSINR q c u_sq p₀ k
    R.PosSemidef ∧ R 0 1 ≠ 0 ∧ IsUnitModulusSIM ϕ ∧ IsFeasiblePowerEq p₀ P_T ∧
      P_T < ∑ k : Fin 2, closedFormPowerUpdate P_T q c v d k := by
  dsimp only
  have hR01 : simCorrelationMatrixC 2 2 (1 / 4) (1 / 4) 1 0 1 ≠ 0 := by
    have hdiff : metaAtomPosition 2 (1 / 4 : ℝ) (1 / 4 : ℝ) (1 : Fin 2) -
        metaAtomPosition 2 (1 / 4 : ℝ) (1 / 4 : ℝ) (0 : Fin 2) =
        WithLp.toLp 2 (![0, 1 / 4, 0] : Fin 3 → ℝ) := by
      have h1h : metaAtomHorizIndex 2 (1 : Fin 2) = 1 := rfl
      have h0h : metaAtomHorizIndex 2 (0 : Fin 2) = 0 := rfl
      have h1v : metaAtomVertIndex 2 (1 : Fin 2) = 0 := rfl
      have h0v : metaAtomVertIndex 2 (0 : Fin 2) = 0 := rfl
      rw [metaAtomPosition_def, metaAtomPosition_def, h1h, h0h, h1v, h0v]
      ext i; fin_cases i <;> simp
    have hnorm : ‖WithLp.toLp 2 (![0, 1 / 4, 0] : Fin 3 → ℝ)‖ = 1 / 4 := by
      rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_three]
    have hentry :
        simCorrelationMatrix 2 2 (1 / 4) (1 / 4) 1 0 1 = Real.normalizedSinc (1 / 2) := by
      rw [simCorrelationMatrix_apply, hdiff, hnorm]; norm_num
    rw [simCorrelationMatrixC_apply, hentry]
    exact Complex.ofReal_ne_zero.mpr (Real.normalizedSinc_pos (by norm_num)).ne'
  have hG : simMatrix (fun (_ : Fin 1) (_ : Fin 2) ↦ phaseCoeff 0)
      (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 1 := by
    rw [simMatrix_fin_one, layerPhaseMatrix_def, phaseCoeff_zero]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hq : ∀ k : Fin 2, powerSignalCoeff (fun _ ↦ 1) (fun k ↦ Pi.single k 1) 1
      (fun k ↦ Pi.single k 1) k = 1 := fun k ↦ by
    fin_cases k <;> simp [powerSignalCoeff_def, effectiveChannel_def, dotProduct, mulVec]
  have hc : ∀ k i : Fin 2, powerInterferenceCoeff (fun _ ↦ 1) (fun k ↦ Pi.single k 1)
      (simCorrelationMatrixC 2 2 (1 / 4) (1 / 4) 1) 1 (fun k ↦ Pi.single k 1) k i = 1 := by
    intro k i
    have htr : ((beamOuterMatrix (1 : Matrix (Fin 2) (Fin 2) ℂ) (Pi.single i 1) *
        simCorrelationMatrixC 2 2 (1 / 4) (1 / 4) 1).trace).re = 1 := by
      rw [trace_beamOuterMatrix_mul_eq_dotProduct_mulVec]
      fin_cases i <;> simp [dotProduct, mulVec, simCorrelationMatrixC_apply]
    by_cases hik : i = k
    · subst hik; rw [powerInterferenceCoeff_self]; exact htr
    · rw [powerInterferenceCoeff_of_ne _ _ _ _ _ hik, htr, quadraticForm_beamOuterMatrix_re]
      have heff : effectiveChannel (Pi.single k 1) (1 : Matrix (Fin 2) (Fin 2) ℂ)
          (Pi.single i 1) = 0 := by
        fin_cases k <;> fin_cases i <;> simp_all [effectiveChannel_def, dotProduct, mulVec]
      simp [heff]
  have hu : ∀ k : Fin 2, powerNoiseVar (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) k = 2 := fun k ↦ by
    rw [powerNoiseVar_def]; norm_num
  have hsinr : ∀ k : Fin 2, linearFractionalSINR
      (powerSignalCoeff (fun _ ↦ 1) (fun k ↦ Pi.single k 1) 1 (fun k ↦ Pi.single k 1))
      (powerInterferenceCoeff (fun _ ↦ 1) (fun k ↦ Pi.single k 1)
        (simCorrelationMatrixC 2 2 (1 / 4) (1 / 4) 1) 1 (fun k ↦ Pi.single k 1))
      (powerNoiseVar (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1)) (fun _ ↦ 1 / 2) k = 1 / 6 := by
    intro k; rw [linearFractionalSINR_def]
    simp only [hq, hc, hu, Fin.sum_univ_two]; norm_num
  have hv_sq : ∀ k : Fin 2, (optimalReceiverCoeff
      (powerSignalCoeff (fun _ ↦ 1) (fun k ↦ Pi.single k 1) 1 (fun k ↦ Pi.single k 1))
      (powerInterferenceCoeff (fun _ ↦ 1) (fun k ↦ Pi.single k 1)
        (simCorrelationMatrixC 2 2 (1 / 4) (1 / 4) 1) 1 (fun k ↦ Pi.single k 1))
      (powerNoiseVar (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1)) (fun _ ↦ 1 / 2) k) ^ 2 =
      2 / 49 := by
    intro k; rw [optimalReceiverCoeff_def]
    simp only [hq, hc, hu, Fin.sum_univ_two, mul_one]
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  refine ⟨posSemidef_simCorrelationMatrixC 2 2 (1 / 4) (1 / 4) 1, hR01,
    isUnitModulusSIM_phaseCoeff (fun _ _ ↦ (0 : ℝ)),
    ⟨by simp, fun _ ↦ by norm_num⟩, ?_⟩
  rw [hG]
  simp only [closedFormPowerUpdate_def, unconstrainedPowerUpdate_def, wmmsePowerDenominator_def,
    hq, hc, hsinr, hv_sq, Fin.sum_univ_two]
  norm_num

end Papers.arxiv_2405_18920
