module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruy Coimbra Charão, Ryo Ikehata, "Fast
   energy decay for damped wave equations with a potential and rotational inertia terms",
   arXiv:2412.03091, https://arxiv.org/abs/2412.03091, DOI:
   https://doi.org/10.1016/j.jmaa.2025.129939. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_03091.SlowDecay

import PaperLib.Analysis.PseudoParabolic.EnergyIdentities1D
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Section 3 Higher-Order and Weighted Fast Decay Estimates

Section 3 weighted and higher-order energy estimates for `arXiv:2412.03091`
(`main.tex`):
1. `H³ → H²` compatibility lemmas for solutions, energies, and repaired constants.
2. Repaired Lemma 3.1 (`repaired_lemma31`, `repaired_lemma31_H3`).
3. Auxiliary functional `KtFun`, `(3.4)` (`estimate_3_4_weighted_u`), `(3.7)`
   (`estimate_3_7_weighted_grad_dt`), and repaired Lemma 3.2 (`repaired_lemma32`).
4. Uniform `‖Δu(t)‖²` bound `Lemma 3.3` on `W^{3,2}(ℝ)` (`repaired_lemma33`) and repaired
   Lemma 3.4 via `H⁴ → H³` frequency-truncation density (`repaired_lemma34`).
5. Repaired Lemma 3.5 (`repaired_lemma35`) and second-energy time-integral bound
   (`secondEnergy_integral_le_C2SqRep`).

## Main declarations

* `waveSol3_val_eq`, `waveSolDt3_val_eq`, `waveSol3_iterDeriv_eq`, `waveSolDt3_iterDeriv_eq`,
  `totalEnergy3_eq`, `integral_V_sq_le_of_isBC`, `integral_V_grad_sq_le_mul_K1Sq`.
* `repaired_lemma31`, `repaired_lemma31_H3`, `KtFun`, `KtFun_def`, `KtFun_le_J1SqRep`,
  `estimate_3_4_weighted_u`, `estimate_3_7_weighted_grad_dt`, `repaired_lemma32`.
* `repaired_lemma33`, `repaired_lemma34`, `repaired_lemma35`,
  `secondEnergy_integral_le_C2SqRep`.

## Source correspondence

* Section 3 (`main.tex:347–687`): Lemma 3.1 (`(3.1a)`–`\label{lem31}`), `(3.4)`–`\label{Kt}`,
  `(3.6)`–`(3.7)`, Lemma 3.2, Lemma 3.3, Lemma 3.4, Lemma 3.5, and `(3.22)`.

## Formalization Notes

* `repaired_lemma31` uses `K3SqRep` restoring `+ K₁²` (`main.tex:355`).
* `KtFun_le_J1SqRep` uses `J1SqRep = E_u(0) + J₀²` without the spurious `1/2` (`main.tex:470`).
* `repaired_lemma34` uses `L0SqRep` (`δ = 1/4`, squared `‖V''‖_∞²`, `4‖V'‖_∞²`, `K₁²`, and
  `1/2 ∫ V |Δu₀|²`, `main.tex:530, 582`).
* `repaired_lemma35` uses `L1SqRep` restoring the factor `2` and `‖V‖_∞` (`main.tex:600, 678`).
-/

public section
noncomputable section
namespace Papers.arxiv_2412_03091

open Filter MeasureTheory Set TauCeti
open scoped InnerProductSpace Real Topology

/-! ### 1. Elementary `L²` and `H³ → H²` Compatibility Helpers -/

private lemma integral_sq_lp_fast (f : Lp ℝ 2 (volume : Measure ℝ)) :
    ∫ x : ℝ, (f x) ^ 2 = ‖f‖ ^ 2 := by
  rw [← Lp.integral_norm_sq_eq_norm_sq]
  exact integral_congr_ae (.of_forall fun x ↦ by simp [Real.norm_eq_abs])

private lemma integrable_sq_lp_fast (f : Lp ℝ 2 (volume : Measure ℝ)) :
    Integrable (fun x : ℝ ↦ (f x) ^ 2) volume := by
  simpa [Real.norm_eq_abs, sq_abs] using
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)

private lemma integrable_V_sq_fast {V : ℝ → ℝ} (hV : IsBC V)
    (f : Lp ℝ 2 (volume : Measure ℝ)) : Integrable (fun x : ℝ ↦ V x * (f x) ^ 2) volume := by
  have hf_sq := integrable_sq_lp_fast f
  refine (hf_sq.const_mul (realSupNorm V)).mono'
    (hV.continuous.aestronglyMeasurable.mul hf_sq.aestronglyMeasurable) (.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (f x))]
  exact mul_le_mul_of_nonneg_right (hV.abs_le_realSupNorm x) (sq_nonneg _)

/-- Uniform potential-weighted `L²` bound `∫ V f² ≤ ‖V‖_∞ ‖f‖²` for `V ∈ BC(ℝ)`. -/
theorem integral_V_sq_le_of_isBC {V : ℝ → ℝ} (hV : IsBC V)
    (f : Lp ℝ 2 (volume : Measure ℝ)) :
    ∫ x : ℝ, V x * (f x) ^ 2 ≤ realSupNorm V * ‖f‖ ^ 2 := by
  have hf_sq := integrable_sq_lp_fast f
  have hVf := integrable_V_sq_fast hV f
  rw [← integral_sq_lp_fast f, ← integral_const_mul]
  exact integral_mono_ae hVf (hf_sq.const_mul (realSupNorm V)) (.of_forall fun x ↦
    mul_le_mul_of_nonneg_right ((le_abs_self (V x)).trans (hV.abs_le_realSupNorm x)) (sq_nonneg _))

private lemma integral_mul_V_sq_le_sq {V : ℝ → ℝ} (hV : IsBC V)
    (f : Lp ℝ 2 (volume : Measure ℝ)) :
    ∫ x : ℝ, (V x * f x) ^ 2 ≤ realSupNorm V ^ 2 * ‖f‖ ^ 2 := by
  have hnorm : ‖mulLp0L V hV f‖ ≤ realSupNorm V * ‖f‖ := norm_mulLp0L_le V hV f
  have hsq : ‖mulLp0L V hV f‖ ^ 2 ≤ (realSupNorm V * ‖f‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have heq : ∫ x : ℝ, (V x * f x) ^ 2 = ‖mulLp0L V hV f‖ ^ 2 := by
    rw [← integral_sq_lp_fast (mulLp0L V hV f)]
    refine integral_congr_ae ?_
    filter_upwards [mulLp0L_ae V hV f] with x hx
    rw [hx]
  rw [heq]; linarith [show (realSupNorm V * ‖f‖) ^ 2 = realSupNorm V ^ 2 * ‖f‖ ^ 2 by ring]

private lemma wkpLowerOrder1D_two_three_eq (u : Wkp (volume : Measure ℝ) ⊤ 2 3) :
    wkpLowerOrder1D 2 3 (by omega) u = Wkp.lowerOrder 2 u :=
  wkpValue1D_injective 2 (by rw [wkpValue1D_wkpLowerOrder1D, wkpValue1D_lowerOrder])

/-- `L²` value agreement between `H³` and `H²` solutions for `r ≥ 0`. -/
theorem waveSol3_val_eq (V : ℝ → ℝ) (hV : IsBC1 V)
    (u₀ u₁ : Wkp (volume : Measure ℝ) ⊤ 2 3) {r : ℝ} (hr : 0 ≤ r) :
    wkpValue1D 3 (waveSol 1 (mulWkp1L V hV) u₀ u₁ r) =
      wkpValue1D 2 (waveSol 0 (mulWkp0L V hV.isBC)
        (wkpLowerOrder1D 2 3 (by omega) u₀) (wkpLowerOrder1D 2 3 (by omega) u₁) r) := by
  rw [← (waveSol_three_lowerOrder_two V hV u₀ u₁ hr).1, wkpValue1D_wkpLowerOrder1D]

/-- `L²` time-derivative value agreement between `H³` and `H²` solutions for `r ≥ 0`. -/
theorem waveSolDt3_val_eq (V : ℝ → ℝ) (hV : IsBC1 V)
    (u₀ u₁ : Wkp (volume : Measure ℝ) ⊤ 2 3) {r : ℝ} (hr : 0 ≤ r) :
    wkpValue1D 3 (waveSolDt 1 (mulWkp1L V hV) u₀ u₁ r) =
      wkpValue1D 2 (waveSolDt 0 (mulWkp0L V hV.isBC)
        (wkpLowerOrder1D 2 3 (by omega) u₀) (wkpLowerOrder1D 2 3 (by omega) u₁) r) := by
  rw [← (waveSol_three_lowerOrder_two V hV u₀ u₁ hr).2, wkpValue1D_wkpLowerOrder1D]

/-- Weak spatial derivative (`j ≤ 2`) agreement between `H³` and `H²` solutions for `r ≥ 0`. -/
theorem waveSol3_iterDeriv_eq (V : ℝ → ℝ) (hV : IsBC1 V)
    (u₀ u₁ : Wkp (volume : Measure ℝ) ⊤ 2 3) {j : ℕ} (hj : j ≤ 2) {r : ℝ} (hr : 0 ≤ r) :
    wkpIterDeriv1D j 3 (by omega) (waveSol 1 (mulWkp1L V hV) u₀ u₁ r) =
      wkpIterDeriv1D j 2 hj (waveSol 0 (mulWkp0L V hV.isBC)
        (wkpLowerOrder1D 2 3 (by omega) u₀) (wkpLowerOrder1D 2 3 (by omega) u₁) r) := by
  rw [← (waveSol_three_lowerOrder_two V hV u₀ u₁ hr).1, wkpIterDeriv1D_wkpLowerOrder1D]

/-- Weak spatial derivative (`j ≤ 2`) agreement for time derivatives of `H³` and `H²` solutions. -/
theorem waveSolDt3_iterDeriv_eq (V : ℝ → ℝ) (hV : IsBC1 V)
    (u₀ u₁ : Wkp (volume : Measure ℝ) ⊤ 2 3) {j : ℕ} (hj : j ≤ 2) {r : ℝ} (hr : 0 ≤ r) :
    wkpIterDeriv1D j 3 (by omega) (waveSolDt 1 (mulWkp1L V hV) u₀ u₁ r) =
      wkpIterDeriv1D j 2 hj (waveSolDt 0 (mulWkp0L V hV.isBC)
        (wkpLowerOrder1D 2 3 (by omega) u₀) (wkpLowerOrder1D 2 3 (by omega) u₁) r) := by
  rw [← (waveSol_three_lowerOrder_two V hV u₀ u₁ hr).2, wkpIterDeriv1D_wkpLowerOrder1D]

/-- Total energy agreement between `H³` and projected `H²` solutions for `r ≥ 0`. -/
theorem totalEnergy3_eq (V : ℝ → ℝ) (hV : IsBC1 V)
    (u₀ u₁ : Wkp (volume : Measure ℝ) ⊤ 2 3) {r : ℝ} (hr : 0 ≤ r) :
    totalEnergy V (by omega) (waveSol 1 (mulWkp1L V hV) u₀ u₁ r)
        (waveSolDt 1 (mulWkp1L V hV) u₀ u₁ r) =
      totalEnergy V (by omega)
        (waveSol 0 (mulWkp0L V hV.isBC) (wkpLowerOrder1D 2 3 (by omega) u₀)
          (wkpLowerOrder1D 2 3 (by omega) u₁) r)
        (waveSolDt 0 (mulWkp0L V hV.isBC) (wkpLowerOrder1D 2 3 (by omega) u₀)
          (wkpLowerOrder1D 2 3 (by omega) u₁) r) := by
  rw [totalEnergy_def, totalEnergy_def, waveSolDt3_val_eq V hV u₀ u₁ hr,
    waveSolDt3_iterDeriv_eq V hV u₀ u₁ (by omega : 1 ≤ 2) hr,
    waveSol3_iterDeriv_eq V hV u₀ u₁ (by omega : 1 ≤ 2) hr, waveSol3_val_eq V hV u₀ u₁ hr]

/-- Invariance of `totalEnergy` under `wkpLowerOrder1D 2 3`. -/
theorem totalEnergy_low2 (V : ℝ → ℝ) (u₀ u₁ : Wkp (volume : Measure ℝ) ⊤ 2 3) :
    totalEnergy V (by omega) (wkpLowerOrder1D 2 3 (by omega) u₀)
        (wkpLowerOrder1D 2 3 (by omega) u₁) =
      totalEnergy V (by omega) u₀ u₁ := by
  rw [wkpLowerOrder1D_two_three_eq, wkpLowerOrder1D_two_three_eq, totalEnergy_lowerOrder]

/-- Invariance of `WeightedL2Condition` under `wkpLowerOrder1D 2 3`. -/
theorem weightedL2Condition_low2 {V : ℝ → ℝ} {u₀ u₁ : Wkp (volume : Measure ℝ) ⊤ 2 3}
    (hw : WeightedL2Condition V (by omega) u₀ u₁) :
    WeightedL2Condition V (by omega) (wkpLowerOrder1D 2 3 (by omega) u₀)
      (wkpLowerOrder1D 2 3 (by omega) u₁) := by
  rw [wkpLowerOrder1D_two_three_eq, wkpLowerOrder1D_two_three_eq, weightedL2Condition_lowerOrder]
  exact hw

/-- Invariance of `weightedL2NormSq` under `wkpLowerOrder1D 2 3`. -/
theorem weightedL2NormSq_low2 (V : ℝ → ℝ) (u₀ u₁ : Wkp (volume : Measure ℝ) ⊤ 2 3) :
    weightedL2NormSq V (by omega) (wkpLowerOrder1D 2 3 (by omega) u₀)
        (wkpLowerOrder1D 2 3 (by omega) u₁) =
      weightedL2NormSq V (by omega) u₀ u₁ := by
  rw [wkpLowerOrder1D_two_three_eq, wkpLowerOrder1D_two_three_eq, weightedL2NormSq_lowerOrder]

/-- Invariance of `J0Sq` under `wkpLowerOrder1D 2 3`. -/
theorem J0Sq_low2 (V : ℝ → ℝ) (u₀ u₁ : Wkp (volume : Measure ℝ) ⊤ 2 3) :
    J0Sq V (by omega) (wkpLowerOrder1D 2 3 (by omega) u₀)
        (wkpLowerOrder1D 2 3 (by omega) u₁) =
      J0Sq V (by omega) u₀ u₁ := by
  rw [J0Sq_def, J0Sq_def, wkpValue1D_wkpLowerOrder1D, wkpIterDeriv1D_wkpLowerOrder1D,
    weightedL2NormSq_low2]

/-- Invariance of `I1Sq` under `wkpLowerOrder1D 2 3`. -/
theorem I1Sq_low2 (u₀ u₁ : Wkp (volume : Measure ℝ) ⊤ 2 3) :
    I1Sq (by omega) (wkpLowerOrder1D 2 3 (by omega) u₀)
        (wkpLowerOrder1D 2 3 (by omega) u₁) =
      I1Sq (by omega) u₀ u₁ := by
  rw [I1Sq_def, I1Sq_def, wkpIterDeriv1D_wkpLowerOrder1D, wkpIterDeriv1D_wkpLowerOrder1D,
    wkpIterDeriv1D_wkpLowerOrder1D]

/-- Invariance of `K0Sq` under `wkpLowerOrder1D 2 3`. -/
theorem K0Sq_low2 (V : ℝ → ℝ) (u₀ u₁ : Wkp (volume : Measure ℝ) ⊤ 2 3) :
    K0Sq V (by omega) (wkpLowerOrder1D 2 3 (by omega) u₀)
        (wkpLowerOrder1D 2 3 (by omega) u₁) =
      K0Sq V (by omega) u₀ u₁ := by
  rw [K0Sq_def, K0Sq_def, I1Sq_low2, wkpIterDeriv1D_wkpLowerOrder1D, J0Sq_low2]

/-- Invariance of `K1Sq` under `wkpLowerOrder1D 2 3`. -/
theorem K1Sq_low2 (V : ℝ → ℝ) (u₀ u₁ : Wkp (volume : Measure ℝ) ⊤ 2 3) :
    K1Sq V (by omega) (wkpLowerOrder1D 2 3 (by omega) u₀)
        (wkpLowerOrder1D 2 3 (by omega) u₁) =
      K1Sq V (by omega) u₀ u₁ := by
  rw [K1Sq_def, K1Sq_def, I0Signed_def, I0Signed_def, totalEnergy_low2, I1Sq_low2, J0Sq_low2,
    wkpValue1D_wkpLowerOrder1D, wkpValue1D_wkpLowerOrder1D,
    wkpIterDeriv1D_wkpLowerOrder1D, wkpIterDeriv1D_wkpLowerOrder1D]

/-- Invariance of `K2Sq` under `wkpLowerOrder1D 2 3`. -/
theorem K2Sq_low2 (V : ℝ → ℝ) (u₀ u₁ : Wkp (volume : Measure ℝ) ⊤ 2 3) :
    K2Sq V (by omega) (wkpLowerOrder1D 2 3 (by omega) u₀)
        (wkpLowerOrder1D 2 3 (by omega) u₁) =
      K2Sq V (by omega) u₀ u₁ := by
  rw [K2Sq_def, K2Sq_def, K0Sq_low2]

/-- Invariance of `C1SqRep` under `wkpLowerOrder1D 2 3`. -/
theorem C1SqRep_low2 (V : ℝ → ℝ) (u₀ u₁ : Wkp (volume : Measure ℝ) ⊤ 2 3) :
    C1SqRep V (by omega) (wkpLowerOrder1D 2 3 (by omega) u₀)
        (wkpLowerOrder1D 2 3 (by omega) u₁) =
      C1SqRep V (by omega) u₀ u₁ := by
  rw [C1SqRep_def, C1SqRep_def, totalEnergy_low2, J0Sq_low2, K2Sq_low2, K1Sq_low2]

/-- Invariance of `K3SqRep` under `wkpLowerOrder1D 2 3`. -/
theorem K3SqRep_low2 (V : ℝ → ℝ) (u₀ u₁ : Wkp (volume : Measure ℝ) ⊤ 2 3) :
    K3SqRep V (by omega) (wkpLowerOrder1D 2 3 (by omega) u₀)
        (wkpLowerOrder1D 2 3 (by omega) u₁) =
      K3SqRep V (by omega) u₀ u₁ := by
  rw [K3SqRep_def, K3SqRep_def, totalEnergy_low2, J0Sq_low2, K2Sq_low2, K1Sq_low2]

/-- Invariance of `J1SqRep` under `wkpLowerOrder1D 2 3`. -/
theorem J1SqRep_low2 (V : ℝ → ℝ) (u₀ u₁ : Wkp (volume : Measure ℝ) ⊤ 2 3) :
    J1SqRep V (by omega) (wkpLowerOrder1D 2 3 (by omega) u₀)
        (wkpLowerOrder1D 2 3 (by omega) u₁) =
      J1SqRep V (by omega) u₀ u₁ := by
  rw [J1SqRep_def, J1SqRep_def, totalEnergy_low2, J0Sq_low2]

/-- Invariance of `J2Sq` under `wkpLowerOrder1D 2 3`. -/
theorem J2Sq_low2 (V : ℝ → ℝ) (u₀ u₁ : Wkp (volume : Measure ℝ) ⊤ 2 3) :
    J2Sq V (by omega) (wkpLowerOrder1D 2 3 (by omega) u₀)
        (wkpLowerOrder1D 2 3 (by omega) u₁) =
      J2Sq V (by omega) u₀ u₁ := by
  rw [j2Sq_eq_k0Sq, j2Sq_eq_k0Sq, K0Sq_low2]

/-- Invariance of `K0FastSigned` under `wkpLowerOrder1D 2 3`. -/
theorem K0FastSigned_low2 (u₀ u₁ : Wkp (volume : Measure ℝ) ⊤ 2 3) :
    K0FastSigned (by omega) (wkpLowerOrder1D 2 3 (by omega) u₀)
        (wkpLowerOrder1D 2 3 (by omega) u₁) =
      K0FastSigned (by omega) u₀ u₁ := by
  rw [K0FastSigned_def, K0FastSigned_def, wkpIterDeriv1D_wkpLowerOrder1D,
    wkpIterDeriv1D_wkpLowerOrder1D, wkpValue1D_wkpLowerOrder1D, wkpValue1D_wkpLowerOrder1D]

/-- Invariance of `C0Signed` under `wkpLowerOrder1D 2 3`. -/
theorem C0Signed_low2 (u₀ u₁ : Wkp (volume : Measure ℝ) ⊤ 2 3) :
    C0Signed (by omega) (wkpLowerOrder1D 2 3 (by omega) u₀)
        (wkpLowerOrder1D 2 3 (by omega) u₁) =
      C0Signed (by omega) u₀ u₁ := by
  rw [C0Signed_def, C0Signed_def, wkpIterDeriv1D_wkpLowerOrder1D,
    wkpIterDeriv1D_wkpLowerOrder1D, wkpIterDeriv1D_wkpLowerOrder1D,
    wkpIterDeriv1D_wkpLowerOrder1D]

private lemma E0SqRep_low2_eq (V : ℝ → ℝ) (u₀ u₁ : Wkp (volume : Measure ℝ) ⊤ 2 3) :
    K0FastSigned (by omega) (wkpLowerOrder1D 2 3 (by omega) u₀)
        (wkpLowerOrder1D 2 3 (by omega) u₁) +
      3 * C1SqRep V (by omega) (wkpLowerOrder1D 2 3 (by omega) u₀)
        (wkpLowerOrder1D 2 3 (by omega) u₁) +
      J1SqRep V (by omega) (wkpLowerOrder1D 2 3 (by omega) u₀)
        (wkpLowerOrder1D 2 3 (by omega) u₁) +
      2 * secondEnergy (wkpLowerOrder1D 2 3 (by omega) u₀)
        (wkpLowerOrder1D 2 3 (by omega) u₁) +
      (∫ x : ℝ, V x * (wkpIterDeriv1D 1 2 (by omega)
        (wkpLowerOrder1D 2 3 (by omega) u₀) x) ^ 2) +
      realSupNorm V * K1Sq V (by omega) (wkpLowerOrder1D 2 3 (by omega) u₀)
        (wkpLowerOrder1D 2 3 (by omega) u₁) +
      K3SqRep V (by omega) (wkpLowerOrder1D 2 3 (by omega) u₀)
        (wkpLowerOrder1D 2 3 (by omega) u₁) =
      E0SqRep V (by omega) u₀ u₁ := by
  rw [secondEnergy_def, E0SqRep_def, I1Sq_def, K0FastSigned_low2, C1SqRep_low2, J1SqRep_low2,
    K1Sq_low2, K3SqRep_low2, wkpIterDeriv1D_wkpLowerOrder1D, wkpIterDeriv1D_wkpLowerOrder1D,
    wkpIterDeriv1D_wkpLowerOrder1D, wkpIterDeriv1D_wkpLowerOrder1D]
  ring

private lemma integral_waveSol3_d2_eq (V : ℝ → ℝ) (hV : IsBC1 V)
    (u₀ u₁ : Wkp (volume : Measure ℝ) ⊤ 2 3) {t : ℝ} (ht : 0 ≤ t) :
    ∫ s in (0 : ℝ)..t, ‖wkpIterDeriv1D 2 3 (by omega) (waveSol 1 (mulWkp1L V hV) u₀ u₁ s)‖ ^ 2 =
      ∫ s in (0 : ℝ)..t, ‖wkpIterDeriv1D 2 2 le_rfl (waveSol 0 (mulWkp0L V hV.isBC)
        (wkpLowerOrder1D 2 3 (by omega) u₀) (wkpLowerOrder1D 2 3 (by omega) u₁) s)‖ ^ 2 :=
  intervalIntegral.integral_congr fun s hs ↦ by
    rw [Set.uIcc_of_le ht] at hs
    change ‖wkpIterDeriv1D 2 (1 + 2) (by omega)
      (waveSol 1 (mulWkp1L V hV) u₀ u₁ s)‖ ^ 2 = _
    rw [waveSol3_iterDeriv_eq V hV u₀ u₁ le_rfl hs.1]

private lemma integral_waveSolDt3_d2_eq (V : ℝ → ℝ) (hV : IsBC1 V)
    (u₀ u₁ : Wkp (volume : Measure ℝ) ⊤ 2 3) {t : ℝ} (ht : 0 ≤ t) :
    ∫ s in (0 : ℝ)..t,
        ‖wkpIterDeriv1D 2 3 (by omega) (waveSolDt 1 (mulWkp1L V hV) u₀ u₁ s)‖ ^ 2 =
      ∫ s in (0 : ℝ)..t, ‖wkpIterDeriv1D 2 2 le_rfl (waveSolDt 0 (mulWkp0L V hV.isBC)
        (wkpLowerOrder1D 2 3 (by omega) u₀) (wkpLowerOrder1D 2 3 (by omega) u₁) s)‖ ^ 2 :=
  intervalIntegral.integral_congr fun s hs ↦ by
    rw [Set.uIcc_of_le ht] at hs
    change ‖wkpIterDeriv1D 2 (1 + 2) (by omega)
      (waveSolDt 1 (mulWkp1L V hV) u₀ u₁ s)‖ ^ 2 = _
    rw [waveSolDt3_iterDeriv_eq V hV u₀ u₁ le_rfl hs.1]

/-- Bound `∫₀ᵗ ∫ V(x) |∇u(s,x)|² dx ds ≤ ‖V‖_∞ K₁²` for `W^{2,2}(ℝ)` solutions. -/
theorem integral_V_grad_sq_le_mul_K1Sq (V : ℝ → ℝ) (hV : IsBC1 V)
    (u₀ u₁ : Wkp (volume : Measure ℝ) ⊤ 2 2)
    (hw : WeightedL2Condition V (by omega) u₀ u₁) {t : ℝ} (ht : 0 ≤ t) :
    ∫ s in (0 : ℝ)..t, ∫ x : ℝ, V x * (wkpIterDeriv1D 1 2 (by omega)
        (waveSol 0 (mulWkp0L V hV.isBC) u₀ u₁ s) x) ^ 2 ≤
      realSupNorm V * K1Sq V (by omega) u₀ u₁ := by
  let P0 := mulWkp0L V hV.isBC
  let u := waveSol 0 P0 u₀ u₁
  have hK1_le := estimate_2_9_grad_integral_le V hV u₀ u₁ hw ht
  have hV_int_nn : 0 ≤ ∫ s in (0 : ℝ)..t, ∫ x : ℝ, V x * (wkpValue1D 2 (u s) x) ^ 2 :=
    intervalIntegral.integral_nonneg ht fun _ _ ↦
      integral_nonneg fun x ↦ mul_nonneg (hw.pos x).le (sq_nonneg _)
  have hgrad_le : ∫ s in (0 : ℝ)..t, ‖wkpIterDeriv1D 1 2 (by omega) (u s)‖ ^ 2 ≤
      K1Sq V (by omega) u₀ u₁ := by
    dsimp only [u, P0] at hV_int_nn ⊢; linarith
  have hu_c : ContinuousOn u (Set.Icc 0 t) :=
    (continuousOn_waveSol 0 P0 u₀ u₁).mono Set.Icc_subset_Ici_self
  have hcV : ContinuousOn (fun s ↦ ∫ x : ℝ, V x *
      (wkpIterDeriv1D 1 2 (by omega) (u s) x) ^ 2) (Set.Icc 0 t) :=
    (continuousOn_V_sq_comp V hV.isBC (continuousOn_waveSol 0 P0 u₀ u₁)
      (wkpIterDeriv1D 1 2 (by omega))).mono Set.Icc_subset_Ici_self
  have hcg : ContinuousOn (fun s ↦ realSupNorm V *
      ‖wkpIterDeriv1D 1 2 (by omega) (u s)‖ ^ 2) (Set.Icc 0 t) :=
    continuousOn_const.mul
      (((wkpIterDeriv1D 1 2 (by omega)).continuous.comp_continuousOn hu_c).norm.pow 2)
  have hmono : (∫ s in (0 : ℝ)..t, ∫ x : ℝ, V x *
        (wkpIterDeriv1D 1 2 (by omega) (u s) x) ^ 2) ≤
      ∫ s in (0 : ℝ)..t, realSupNorm V * ‖wkpIterDeriv1D 1 2 (by omega) (u s)‖ ^ 2 :=
    intervalIntegral.integral_mono_on ht (hcV.intervalIntegrable_of_Icc ht)
      (hcg.intervalIntegrable_of_Icc ht) fun s _ ↦
        integral_V_sq_le_of_isBC hV.isBC (wkpIterDeriv1D 1 2 (by omega) (u s))
  rw [intervalIntegral.integral_const_mul] at hmono
  exact hmono.trans (mul_le_mul_of_nonneg_left hgrad_le (realSupNorm_nonneg V))

/-! ### 2. Repaired Lemma 3.1 -/

/-- Repaired Lemma 3.1 (`H²` level): `∫₀ᵗ (1 + s) ‖u_s‖² ds ≤ K₃²` using the repaired constant
`K3SqRep = 2 E_u(0) + ‖V‖_∞ J₀² + K₂² + K₁²`. -/
theorem repaired_lemma31 (V : ℝ → ℝ) (hV : IsBC1 V)
    (u₀ u₁ : Wkp (volume : Measure ℝ) ⊤ 2 2)
    (hw : WeightedL2Condition V (by omega) u₀ u₁) {t : ℝ} (ht : 0 ≤ t) :
    ∫ s in (0 : ℝ)..t, (1 + s) * ‖wkpValue1D 2 (waveSolDt 0 (mulWkp0L V hV.isBC) u₀ u₁ s)‖ ^ 2 ≤
      K3SqRep V (by omega) u₀ u₁ := by
  let P := mulWkp0L V hV.isBC
  let u := waveSol 0 P u₀ u₁
  let u_t := waveSolDt 0 P u₀ u₁
  have hid := totalEnergy_weighted_identity V hV.isBC u₀ u₁ ht
  have hE0 := totalEnergy_identity V hV.isBC u₀ u₁ ht
  have hEt_nn := totalEnergy_nonneg (fun x ↦ (hw.pos x).le) (by omega : 1 ≤ 2) (u t) (u_t t)
  have hwt_nn : 0 ≤ (1 + t) * totalEnergy V (by omega) (u t) (u_t t) :=
    mul_nonneg (by linarith) hEt_nn
  have hK2 := remark22_grad_dt_integral_le V hV u₀ u₁ hw ht
  have hK1 := grad_integral_le_K1Sq V hV u₀ u₁ hw ht
  have hJ0 := lemma21_u_integral_le V hV.isBC u₀ u₁ hw ht
  have hu_c : ContinuousOn u (Set.Icc 0 t) :=
    (continuousOn_waveSol 0 P u₀ u₁).mono Set.Icc_subset_Ici_self
  have hut_c : ContinuousOn u_t (Set.Icc 0 t) :=
    (continuousOn_waveSolDt 0 P u₀ u₁).mono Set.Icc_subset_Ici_self
  have c0 : ContinuousOn (fun s ↦ ‖wkpValue1D 2 (u_t s)‖ ^ 2) (Set.Icc 0 t) :=
    ((wkpValue1D 2).continuous.comp_continuousOn hut_c).norm.pow 2
  have c1 : ContinuousOn (fun s ↦ ‖wkpIterDeriv1D 1 2 (by omega) (u_t s)‖ ^ 2) (Set.Icc 0 t) :=
    ((wkpIterDeriv1D 1 2 (by omega)).continuous.comp_continuousOn hut_c).norm.pow 2
  have c2 : ContinuousOn (fun s ↦ ‖wkpIterDeriv1D 1 2 (by omega) (u s)‖ ^ 2) (Set.Icc 0 t) :=
    ((wkpIterDeriv1D 1 2 (by omega)).continuous.comp_continuousOn hu_c).norm.pow 2
  have c3 : ContinuousOn (fun s ↦ ‖wkpValue1D 2 (u s)‖ ^ 2) (Set.Icc 0 t) :=
    ((wkpValue1D 2).continuous.comp_continuousOn hu_c).norm.pow 2
  have cV : ContinuousOn (fun s ↦ ∫ x : ℝ, V x * (wkpValue1D 2 (u s) x) ^ 2) (Set.Icc 0 t) :=
    (continuousOn_V_sq_comp V hV.isBC (continuousOn_waveSol 0 P u₀ u₁) (wkpValue1D 2)).mono
      Set.Icc_subset_Ici_self
  have cE : ContinuousOn (fun s ↦ totalEnergy V (by omega) (u s) (u_t s)) (Set.Icc 0 t) := by
    simp_rw [totalEnergy_def]
    exact continuousOn_const.mul (((c0.add c1).add c2).add cV)
  have i0 : IntervalIntegrable (fun s ↦ ‖wkpValue1D 2 (u_t s)‖ ^ 2) volume 0 t :=
    c0.intervalIntegrable_of_Icc ht
  have i1 : IntervalIntegrable (fun s ↦ ‖wkpIterDeriv1D 1 2 (by omega) (u_t s)‖ ^ 2)
      volume 0 t := c1.intervalIntegrable_of_Icc ht
  have i2 : IntervalIntegrable (fun s ↦ ‖wkpIterDeriv1D 1 2 (by omega) (u s)‖ ^ 2)
      volume 0 t := c2.intervalIntegrable_of_Icc ht
  have i3 : IntervalIntegrable (fun s ↦ realSupNorm V * ‖wkpValue1D 2 (u s)‖ ^ 2) volume 0 t :=
    ((continuousOn_const (c := realSupNorm V)).mul c3).intervalIntegrable_of_Icc ht
  have hE_le : ∫ s in (0 : ℝ)..t, totalEnergy V (by omega) (u s) (u_t s) ≤
      (∫ s in (0 : ℝ)..t, ‖wkpValue1D 2 (u_t s)‖ ^ 2) +
        (∫ s in (0 : ℝ)..t, ‖wkpIterDeriv1D 1 2 (by omega) (u_t s)‖ ^ 2) +
        (∫ s in (0 : ℝ)..t, ‖wkpIterDeriv1D 1 2 (by omega) (u s)‖ ^ 2) +
        realSupNorm V * ∫ s in (0 : ℝ)..t, ‖wkpValue1D 2 (u s)‖ ^ 2 := by
    have hmono := intervalIntegral.integral_mono_on ht (cE.intervalIntegrable_of_Icc ht)
      (((i0.add i1).add i2).add i3) fun s _ ↦ by
        rw [totalEnergy_def]
        have hVle := integral_V_sq_le_of_isBC hV.isBC (wkpValue1D 2 (u s))
        have hVnn : 0 ≤ ∫ x : ℝ, V x * (wkpValue1D 2 (u s) x) ^ 2 :=
          integral_nonneg fun x ↦ mul_nonneg (hw.pos x).le (sq_nonneg _)
        linarith [sq_nonneg ‖wkpValue1D 2 (u_t s)‖,
          sq_nonneg ‖wkpIterDeriv1D 1 2 (by omega) (u_t s)‖,
          sq_nonneg ‖wkpIterDeriv1D 1 2 (by omega) (u s)‖]
    rwa [intervalIntegral.integral_add ((i0.add i1).add i2) i3,
      intervalIntegral.integral_add (i0.add i1) i2,
      intervalIntegral.integral_add i0 i1, intervalIntegral.integral_const_mul] at hmono
  have hM : realSupNorm V * ∫ s in (0 : ℝ)..t, ‖wkpValue1D 2 (u s)‖ ^ 2 ≤
      realSupNorm V * J0Sq V (by omega) u₀ u₁ :=
    mul_le_mul_of_nonneg_left hJ0 (realSupNorm_nonneg V)
  rw [K3SqRep_def]
  dsimp only [u, u_t, P] at hid hwt_nn hE_le hM
  linarith

/-- Repaired Lemma 3.1 transferred to `W^{3,2}(ℝ)` solutions. -/
theorem repaired_lemma31_H3 (V : ℝ → ℝ) (hV : IsBC1 V)
    (u₀ u₁ : Wkp (volume : Measure ℝ) ⊤ 2 3)
    (hw : WeightedL2Condition V (by omega) u₀ u₁) {t : ℝ} (ht : 0 ≤ t) :
    ∫ s in (0 : ℝ)..t, (1 + s) * ‖wkpValue1D 3 (waveSolDt 1 (mulWkp1L V hV) u₀ u₁ s)‖ ^ 2 ≤
      K3SqRep V (by omega) u₀ u₁ := by
  have hcongr : ∫ s in (0 : ℝ)..t,
        (1 + s) * ‖wkpValue1D 3 (waveSolDt 1 (mulWkp1L V hV) u₀ u₁ s)‖ ^ 2 =
      ∫ s in (0 : ℝ)..t, (1 + s) * ‖wkpValue1D 2 (waveSolDt 0 (mulWkp0L V hV.isBC)
        (wkpLowerOrder1D 2 3 (by omega) u₀) (wkpLowerOrder1D 2 3 (by omega) u₁) s)‖ ^ 2 :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [Set.uIcc_of_le ht] at hs
      rw [waveSolDt3_val_eq V hV u₀ u₁ hs.1]
  rw [hcongr, ← K3SqRep_low2 V u₀ u₁]
  exact repaired_lemma31 V hV _ _ (weightedL2Condition_low2 hw) ht

/-! ### 3. Auxiliary `K(t)`, `(3.4)`, `(3.7)`, and Repaired Lemma 3.2 -/

/-- Auxiliary Section 3 quantity `K(t) = 1/2 ‖∇u(t)‖² + 1/2 ‖u(t)‖² + 1/2 ∫₀ᵗ ‖u(s)‖² ds`. -/
def KtFun (V : ℝ → ℝ) (hV : IsBC V) (u₀ u₁ : Wkp (volume : Measure ℝ) ⊤ 2 2) (t : ℝ) : ℝ :=
  (1 / 2) * ‖wkpIterDeriv1D 1 2 (by omega) (waveSol 0 (mulWkp0L V hV) u₀ u₁ t)‖ ^ 2 +
    (1 / 2) * ‖wkpValue1D 2 (waveSol 0 (mulWkp0L V hV) u₀ u₁ t)‖ ^ 2 +
    (1 / 2) * ∫ s in (0 : ℝ)..t, ‖wkpValue1D 2 (waveSol 0 (mulWkp0L V hV) u₀ u₁ s)‖ ^ 2

theorem KtFun_def (V : ℝ → ℝ) (hV : IsBC V) (u₀ u₁ : Wkp (volume : Measure ℝ) ⊤ 2 2)
    (t : ℝ) : KtFun V hV u₀ u₁ t =
    (1 / 2) * ‖wkpIterDeriv1D 1 2 (by omega) (waveSol 0 (mulWkp0L V hV) u₀ u₁ t)‖ ^ 2 +
      (1 / 2) * ‖wkpValue1D 2 (waveSol 0 (mulWkp0L V hV) u₀ u₁ t)‖ ^ 2 +
      (1 / 2) * ∫ s in (0 : ℝ)..t, ‖wkpValue1D 2 (waveSol 0 (mulWkp0L V hV) u₀ u₁ s)‖ ^ 2 := by
  unfold KtFun; rfl

/-- Uniform upper bound `K(t) ≤ J₁² = E_u(0) + J₀²` (`main.tex:470`). -/
theorem KtFun_le_J1SqRep (V : ℝ → ℝ) (hV : IsBC V)
    (u₀ u₁ : Wkp (volume : Measure ℝ) ⊤ 2 2)
    (hw : WeightedL2Condition V (by omega) u₀ u₁) {t : ℝ} (ht : 0 ≤ t) :
    KtFun V hV u₀ u₁ t ≤ J1SqRep V (by omega) u₀ u₁ := by
  have hE := totalEnergy_identity V hV u₀ u₁ ht
  have hEdef := totalEnergy_def V (by omega : 1 ≤ 2)
    (waveSol 0 (mulWkp0L V hV) u₀ u₁ t) (waveSolDt 0 (mulWkp0L V hV) u₀ u₁ t)
  have hlem := repaired_lemma21 V hV u₀ u₁ hw ht
  have hi_nn : 0 ≤ ∫ s in (0 : ℝ)..t,
      ‖wkpValue1D 2 (waveSol 0 (mulWkp0L V hV) u₀ u₁ s)‖ ^ 2 :=
    intervalIntegral.integral_nonneg ht fun _ _ ↦ sq_nonneg _
  have hd_nn : 0 ≤ ∫ s in (0 : ℝ)..t,
      ‖wkpValue1D 2 (waveSolDt 0 (mulWkp0L V hV) u₀ u₁ s)‖ ^ 2 :=
    intervalIntegral.integral_nonneg ht fun _ _ ↦ sq_nonneg _
  have hV_nn : 0 ≤ ∫ x : ℝ, V x * (wkpValue1D 2 (waveSol 0 (mulWkp0L V hV) u₀ u₁ t) x) ^ 2 :=
    integral_nonneg fun x ↦ mul_nonneg (hw.pos x).le (sq_nonneg _)
  rw [KtFun_def, J1SqRep_def]
  linarith [sq_nonneg ‖wkpValue1D 2 (waveSolDt 0 (mulWkp0L V hV) u₀ u₁ t)‖,
    sq_nonneg ‖wkpIterDeriv1D 1 2 (by omega) (waveSolDt 0 (mulWkp0L V hV) u₀ u₁ t)‖]

/-- Weighted `u`-multiplier inequality `(3.4)`:
`1/4 (1+t) ‖u(t)‖² + ∫₀ᵗ (1+s) ‖∇u‖² + ∫₀ᵗ (1+s) ∫ V u²
 ≤ K0FastSigned + 3 C₁² + K(t) + ∫₀ᵗ (1+s) ‖∇u_s‖² + ∫₀ᵗ (1+s) ‖u_s‖²`. -/
theorem estimate_3_4_weighted_u (V : ℝ → ℝ) (hV : IsBC1 V)
    (u₀ u₁ : Wkp (volume : Measure ℝ) ⊤ 2 2)
    (hw : WeightedL2Condition V (by omega) u₀ u₁) {t : ℝ} (ht : 0 ≤ t) :
    (1 / 4 : ℝ) * (1 + t) * ‖wkpValue1D 2 (waveSol 0 (mulWkp0L V hV.isBC) u₀ u₁ t)‖ ^ 2 +
      (∫ s in (0 : ℝ)..t, (1 + s) *
        ‖wkpIterDeriv1D 1 2 (by omega) (waveSol 0 (mulWkp0L V hV.isBC) u₀ u₁ s)‖ ^ 2) +
      (∫ s in (0 : ℝ)..t, (1 + s) *
        ∫ x : ℝ, V x * (wkpValue1D 2 (waveSol 0 (mulWkp0L V hV.isBC) u₀ u₁ s) x) ^ 2) ≤
      K0FastSigned (by omega) u₀ u₁ + 3 * C1SqRep V (by omega) u₀ u₁ +
        KtFun V hV.isBC u₀ u₁ t +
        (∫ s in (0 : ℝ)..t, (1 + s) *
          ‖wkpIterDeriv1D 1 2 (by omega) (waveSolDt 0 (mulWkp0L V hV.isBC) u₀ u₁ s)‖ ^ 2) +
        (∫ s in (0 : ℝ)..t, (1 + s) *
          ‖wkpValue1D 2 (waveSolDt 0 (mulWkp0L V hV.isBC) u₀ u₁ s)‖ ^ 2) := by
  let P := mulWkp0L V hV.isBC
  let ut := waveSol 0 P u₀ u₁ t
  let utt := waveSolDt 0 P u₀ u₁ t
  have hid := weighted_u_multiplier_identity V hV.isBC u₀ u₁ ht
  have h11 := repaired_estimate_2_11 V hV u₀ u₁ hw ht
  have hEdef := totalEnergy_def V (by omega : 1 ≤ 2) ut utt
  have hV_nn : 0 ≤ ∫ x : ℝ, V x * (wkpValue1D 2 ut x) ^ 2 :=
    integral_nonneg fun x ↦ mul_nonneg (hw.pos x).le (sq_nonneg _)
  have hwt : 0 ≤ 1 + t := by linarith
  have hcs1 : -((1 + t) * ⟪wkpValue1D 2 utt, wkpValue1D 2 ut⟫_ℝ) ≤
      (1 + t) * ‖wkpValue1D 2 utt‖ ^ 2 + (1 / 4 : ℝ) * (1 + t) * ‖wkpValue1D 2 ut‖ ^ 2 := by
    have h1 : -⟪wkpValue1D 2 utt, wkpValue1D 2 ut⟫_ℝ ≤
        ‖wkpValue1D 2 utt‖ ^ 2 + (1 / 4 : ℝ) * ‖wkpValue1D 2 ut‖ ^ 2 := by
      have hnorm := (neg_le_abs _).trans
        (abs_real_inner_le_norm (wkpValue1D 2 utt) (wkpValue1D 2 ut))
      nlinarith [sq_nonneg (‖wkpValue1D 2 utt‖ - (1 / 2 : ℝ) * ‖wkpValue1D 2 ut‖)]
    nlinarith [mul_le_mul_of_nonneg_left h1 hwt]
  have hcs2 : -((1 + t) * ⟪wkpIterDeriv1D 1 2 (by omega) utt,
        wkpIterDeriv1D 1 2 (by omega) ut⟫_ℝ) ≤
      (1 / 2 : ℝ) * (1 + t) * ‖wkpIterDeriv1D 1 2 (by omega) utt‖ ^ 2 +
        (1 / 2 : ℝ) * (1 + t) * ‖wkpIterDeriv1D 1 2 (by omega) ut‖ ^ 2 := by
    have h1 : -⟪wkpIterDeriv1D 1 2 (by omega) utt, wkpIterDeriv1D 1 2 (by omega) ut⟫_ℝ ≤
        (1 / 2 : ℝ) * ‖wkpIterDeriv1D 1 2 (by omega) utt‖ ^ 2 +
          (1 / 2 : ℝ) * ‖wkpIterDeriv1D 1 2 (by omega) ut‖ ^ 2 := by
      have hnorm := (neg_le_abs _).trans (abs_real_inner_le_norm
        (wkpIterDeriv1D 1 2 (by omega) utt) (wkpIterDeriv1D 1 2 (by omega) ut))
      nlinarith [sq_nonneg (‖wkpIterDeriv1D 1 2 (by omega) utt‖ -
        ‖wkpIterDeriv1D 1 2 (by omega) ut‖)]
    nlinarith [mul_le_mul_of_nonneg_left h1 hwt]
  have hb1 : (1 + t) * ‖wkpValue1D 2 utt‖ ^ 2 ≤ 2 * C1SqRep V (by omega) u₀ u₁ := by
    have hle : (1 / 2 : ℝ) * ‖wkpValue1D 2 utt‖ ^ 2 ≤ totalEnergy V (by omega) ut utt := by
      rw [hEdef]
      linarith [sq_nonneg ‖wkpIterDeriv1D 1 2 (by omega) utt‖,
        sq_nonneg ‖wkpIterDeriv1D 1 2 (by omega) ut‖]
    nlinarith [mul_le_mul_of_nonneg_left hle hwt]
  have hb2 : (1 / 2 : ℝ) * (1 + t) * ‖wkpIterDeriv1D 1 2 (by omega) utt‖ ^ 2 +
      (1 / 2 : ℝ) * (1 + t) * ‖wkpIterDeriv1D 1 2 (by omega) ut‖ ^ 2 ≤
      C1SqRep V (by omega) u₀ u₁ := by
    have hle : (1 / 2 : ℝ) * ‖wkpIterDeriv1D 1 2 (by omega) utt‖ ^ 2 +
        (1 / 2 : ℝ) * ‖wkpIterDeriv1D 1 2 (by omega) ut‖ ^ 2 ≤
        totalEnergy V (by omega) ut utt := by
      rw [hEdef]; linarith [sq_nonneg ‖wkpValue1D 2 utt‖]
    nlinarith [mul_le_mul_of_nonneg_left hle hwt]
  rw [KtFun_def]
  dsimp only [ut, utt, P] at hid hcs1 hcs2 hb1 hb2
  linarith

private lemma abs_integral_triple_V1_le {V : ℝ → ℝ} {α : ℝ} (hV : SatisfiesV1 V α)
    (f g : Lp ℝ 2 (volume : Measure ℝ)) :
    |∫ x : ℝ, f x * g x * deriv V x| ≤
      (α ^ 2 / 2 : ℝ) * realSupNorm V * (∫ x : ℝ, V x * (f x) ^ 2) + (1 / 2 : ℝ) * ‖g‖ ^ 2 := by
  have hint_l : Integrable (fun x : ℝ ↦ f x * g x * deriv V x) volume := by
    have h := (Lp.memLp (mulLp0L (deriv V) hV.isBC1.deriv_isBC f)).integrable_mul (Lp.memLp g)
    refine h.congr ((mulLp0L_ae (deriv V) hV.isBC1.deriv_isBC f).mono fun x hx ↦ ?_)
    dsimp only; rw [Pi.mul_apply, hx]; ring
  have hint1 : Integrable (fun x : ℝ ↦
      (α ^ 2 / 2 : ℝ) * realSupNorm V * (V x * (f x) ^ 2)) volume :=
    (integrable_V_sq_fast hV.isBC f).const_mul _
  have hint2 : Integrable (fun x : ℝ ↦ (1 / 2 : ℝ) * (g x) ^ 2) volume :=
    (integrable_sq_lp_fast g).const_mul _
  have hint_r : Integrable (fun x : ℝ ↦
      (α ^ 2 / 2 : ℝ) * realSupNorm V * (V x * (f x) ^ 2) + (1 / 2 : ℝ) * (g x) ^ 2) volume :=
    hint1.add hint2
  have hmono : ∫ x : ℝ, |f x * g x * deriv V x| ≤ ∫ x : ℝ,
      ((α ^ 2 / 2 : ℝ) * realSupNorm V * (V x * (f x) ^ 2) + (1 / 2 : ℝ) * (g x) ^ 2) := by
    refine integral_mono_ae hint_l.abs hint_r (.of_forall fun x ↦ ?_)
    have hV_le : V x ≤ realSupNorm V := (le_abs_self (V x)).trans (hV.isBC.abs_le_realSupNorm x)
    have hVx_nn : 0 ≤ V x := hV.nonneg x
    have hsq : 0 ≤ (α * V x * |f x| - |g x|) ^ 2 := sq_nonneg _
    have h1 : |f x * g x * deriv V x| ≤ α * V x * |f x| * |g x| := by
      rw [abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left (hV.abs_deriv_le x) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        |>.trans_eq (by ring)
    have h2 : α * V x * |f x| * |g x| ≤
        (α ^ 2 / 2 : ℝ) * V x * (V x * (f x) ^ 2) + (1 / 2 : ℝ) * (g x) ^ 2 := by
      rw [← sq_abs (f x), ← sq_abs (g x)]
      have hexp : (α * V x * |f x| - |g x|) ^ 2 = α ^ 2 * V x ^ 2 * |f x| ^ 2 -
          2 * (α * V x * |f x| * |g x|) + |g x| ^ 2 := by ring
      have hterm : (α ^ 2 / 2 : ℝ) * V x * (V x * |f x| ^ 2) =
          (1 / 2 : ℝ) * (α ^ 2 * V x ^ 2 * |f x| ^ 2) := by ring
      linarith [hsq]
    have h3 : (α ^ 2 / 2 : ℝ) * V x * (V x * (f x) ^ 2) ≤
        (α ^ 2 / 2 : ℝ) * realSupNorm V * (V x * (f x) ^ 2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hV_le (by positivity))
        (mul_nonneg hVx_nn (sq_nonneg _))
    linarith
  have heval : ∫ x : ℝ,
        ((α ^ 2 / 2 : ℝ) * realSupNorm V * (V x * (f x) ^ 2) + (1 / 2 : ℝ) * (g x) ^ 2) =
      (α ^ 2 / 2 : ℝ) * realSupNorm V * (∫ x : ℝ, V x * (f x) ^ 2) + (1 / 2 : ℝ) * ‖g‖ ^ 2 := by
    rw [integral_add hint1 hint2, integral_const_mul, integral_const_mul, integral_sq_lp_fast g]
  exact abs_integral_le_integral_abs.trans (hmono.trans_eq heval)

/-- Weighted gradient-dissipation estimate `(3.7)`:
`∫₀ᵗ (1+s) ‖∇u_s‖² ≤ 2 E*(0) + ∫ V |∇u₀|² + 2 ∫₀ᵗ E*(s) + ∫₀ᵗ ∫ V |∇u|²
  + α² ‖V‖_∞ ∫₀ᵗ (1+s) ∫ V u²`. -/
theorem estimate_3_7_weighted_grad_dt (V : ℝ → ℝ) (α : ℝ) (hV : SatisfiesV1 V α)
    (u₀ u₁ : Wkp (volume : Measure ℝ) ⊤ 2 2) {t : ℝ} (ht : 0 ≤ t) :
    ∫ s in (0 : ℝ)..t, (1 + s) *
        ‖wkpIterDeriv1D 1 2 (by omega) (waveSolDt 0 (mulWkp0L V hV.isBC) u₀ u₁ s)‖ ^ 2 ≤
      2 * secondEnergy u₀ u₁ + (∫ x : ℝ, V x * (wkpIterDeriv1D 1 2 (by omega) u₀ x) ^ 2) +
        2 * (∫ s in (0 : ℝ)..t, secondEnergy (waveSol 0 (mulWkp0L V hV.isBC) u₀ u₁ s)
          (waveSolDt 0 (mulWkp0L V hV.isBC) u₀ u₁ s)) +
        (∫ s in (0 : ℝ)..t, ∫ x : ℝ, V x * (wkpIterDeriv1D 1 2 (by omega)
          (waveSol 0 (mulWkp0L V hV.isBC) u₀ u₁ s) x) ^ 2) +
        α ^ 2 * realSupNorm V * ∫ s in (0 : ℝ)..t, (1 + s) *
          ∫ x : ℝ, V x * (wkpValue1D 2 (waveSol 0 (mulWkp0L V hV.isBC) u₀ u₁ s) x) ^ 2 := by
  let P := mulWkp0L V hV.isBC
  let u := waveSol 0 P u₀ u₁
  let u_t := waveSolDt 0 P u₀ u₁
  have hid := weighted_secondEnergy_identity V hV.isBC1 u₀ u₁ ht
  have hu_c : ContinuousOn u (Set.Icc 0 t) :=
    (continuousOn_waveSol 0 P u₀ u₁).mono Set.Icc_subset_Ici_self
  have hut_c : ContinuousOn u_t (Set.Icc 0 t) :=
    (continuousOn_waveSolDt 0 P u₀ u₁).mono Set.Icc_subset_Ici_self
  have hwc : ContinuousOn (fun r : ℝ ↦ 1 + r) (Set.Icc 0 t) :=
    continuousOn_const.add continuousOn_id
  have hcF : ContinuousOn (fun s ↦ (1 + s) * ∫ x : ℝ, wkpValue1D 2 (u s) x *
      wkpIterDeriv1D 1 2 (by omega) (u_t s) x * deriv V x) (Set.Icc 0 t) := by
    have heq : (fun s ↦ ∫ x : ℝ, wkpValue1D 2 (u s) x *
          wkpIterDeriv1D 1 2 (by omega) (u_t s) x * deriv V x) =
        fun s ↦ ⟪mulLp0L (deriv V) hV.isBC1.deriv_isBC (wkpValue1D 2 (u s)),
          wkpIterDeriv1D 1 2 (by omega) (u_t s)⟫_ℝ :=
      funext fun s ↦ by
        rw [L2_inner_mulLp0L_left]
        exact integral_congr_ae (.of_forall fun x ↦ by ring)
    have hleft : ContinuousOn
        (fun s ↦ mulLp0L (deriv V) hV.isBC1.deriv_isBC (wkpValue1D 2 (u s))) (Set.Icc 0 t) :=
      ((mulLp0L (deriv V) hV.isBC1.deriv_isBC).comp
        (wkpValue1D 2)).continuous.comp_continuousOn hu_c
    have hright : ContinuousOn (fun s ↦ wkpIterDeriv1D 1 2 (by omega) (u_t s)) (Set.Icc 0 t) :=
      (wkpIterDeriv1D 1 2 (by omega)).continuous.comp_continuousOn hut_c
    exact hwc.mul (by rw [heq]; exact hleft.inner hright)
  have hcV : ContinuousOn (fun s ↦ (1 + s) * ∫ x : ℝ, V x * (wkpValue1D 2 (u s) x) ^ 2)
      (Set.Icc 0 t) :=
    hwc.mul ((continuousOn_V_sq_comp V hV.isBC (continuousOn_waveSol 0 P u₀ u₁)
      (wkpValue1D 2)).mono Set.Icc_subset_Ici_self)
  have hcg : ContinuousOn (fun s ↦ (1 + s) *
      ‖wkpIterDeriv1D 1 2 (by omega) (u_t s)‖ ^ 2) (Set.Icc 0 t) :=
    hwc.mul (((wkpIterDeriv1D 1 2 (by omega)).continuous.comp_continuousOn hut_c).norm.pow 2)
  have i1 : IntervalIntegrable (fun s ↦ (α ^ 2 / 2 : ℝ) * realSupNorm V *
      ((1 + s) * ∫ x : ℝ, V x * (wkpValue1D 2 (u s) x) ^ 2)) volume 0 t :=
    (continuousOn_const.mul hcV).intervalIntegrable_of_Icc ht
  have i2 : IntervalIntegrable (fun s ↦ (1 / 2 : ℝ) * ((1 + s) *
      ‖wkpIterDeriv1D 1 2 (by omega) (u_t s)‖ ^ 2)) volume 0 t :=
    (continuousOn_const.mul hcg).intervalIntegrable_of_Icc ht
  have hF_bd : |∫ s in (0 : ℝ)..t, (1 + s) * ∫ x : ℝ, wkpValue1D 2 (u s) x *
        wkpIterDeriv1D 1 2 (by omega) (u_t s) x * deriv V x| ≤
      (α ^ 2 / 2 : ℝ) * realSupNorm V *
        (∫ s in (0 : ℝ)..t, (1 + s) * ∫ x : ℝ, V x * (wkpValue1D 2 (u s) x) ^ 2) +
      (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..t, (1 + s) *
        ‖wkpIterDeriv1D 1 2 (by omega) (u_t s)‖ ^ 2 := by
    refine (intervalIntegral.abs_integral_le_integral_abs ht).trans ?_
    have hmono := intervalIntegral.integral_mono_on ht (hcF.abs.intervalIntegrable_of_Icc ht)
      (i1.add i2) fun s hs ↦ by
        have hs0 : 0 ≤ 1 + s := by linarith [hs.1]
        rw [abs_mul, abs_of_nonneg hs0]
        have htri := abs_integral_triple_V1_le hV (wkpValue1D 2 (u s))
          (wkpIterDeriv1D 1 2 (by omega) (u_t s))
        nlinarith [mul_le_mul_of_nonneg_left htri hs0]
    rwa [intervalIntegral.integral_add i1 i2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at hmono
  have hneg := (neg_le_abs _).trans hF_bd
  have hEt_nn : 0 ≤ (1 + t) * secondEnergy (u t) (u_t t) :=
    mul_nonneg (by linarith) (secondEnergy_nonneg _ _)
  have hVt_nn : 0 ≤ (1 / 2 : ℝ) * (1 + t) * ∫ x : ℝ,
      V x * (wkpIterDeriv1D 1 2 (by omega) (u t) x) ^ 2 :=
    mul_nonneg (by linarith) (integral_nonneg fun x ↦ mul_nonneg (hV.nonneg x) (sq_nonneg _))
  dsimp only [u, u_t, P] at hid hneg hEt_nn hVt_nn
  linarith

/-- Repaired Lemma 3.2 (with `(3.8)`): weighted `L²`, `∇u`, and potential bounds on `H²`. -/
theorem repaired_lemma32 (V : ℝ → ℝ) (α : ℝ) (hV : SatisfiesV1 V α)
    (hSmall : α ^ 2 * realSupNorm V < 1)
    (u₀ u₁ : Wkp (volume : Measure ℝ) ⊤ 2 3)
    (hw : WeightedL2Condition V (by omega) u₀ u₁) {t : ℝ} (ht : 0 ≤ t) :
    let u₀2 := wkpLowerOrder1D 2 3 (by omega) u₀
    let u₁2 := wkpLowerOrder1D 2 3 (by omega) u₁
    let u := waveSol 0 (mulWkp0L V hV.isBC) u₀2 u₁2
    let u_t := waveSolDt 0 (mulWkp0L V hV.isBC) u₀2 u₁2
    let rhs := E0SqRep V (by omega) u₀ u₁ + 2 * ∫ s in (0 : ℝ)..t, secondEnergy (u s) (u_t s)
    (1 / 4 : ℝ) * (1 + t) * ‖wkpValue1D 2 (u t)‖ ^ 2 +
      (∫ s in (0 : ℝ)..t, (1 + s) * ‖wkpIterDeriv1D 1 2 (by omega) (u s)‖ ^ 2) +
      (1 - α ^ 2 * realSupNorm V) *
        (∫ s in (0 : ℝ)..t, (1 + s) * ∫ x : ℝ, V x * (wkpValue1D 2 (u s) x) ^ 2) ≤ rhs ∧
    (1 / 4 : ℝ) * (1 + t) * ‖wkpValue1D 2 (u t)‖ ^ 2 ≤ rhs ∧
    (∫ s in (0 : ℝ)..t, (1 + s) * ‖wkpIterDeriv1D 1 2 (by omega) (u s)‖ ^ 2) ≤ rhs ∧
    (∫ s in (0 : ℝ)..t, (1 + s) * ∫ x : ℝ, V x * (wkpValue1D 2 (u s) x) ^ 2) ≤
      CStar V α * rhs := by
  intro u₀2 u₁2 u u_t rhs
  have hw2 : WeightedL2Condition V (by omega) u₀2 u₁2 := weightedL2Condition_low2 hw
  have h34 := estimate_3_4_weighted_u V hV.isBC1 u₀2 u₁2 hw2 ht
  have h37 := estimate_3_7_weighted_grad_dt V α hV u₀2 u₁2 ht
  have hKt := KtFun_le_J1SqRep V hV.isBC u₀2 u₁2 hw2 ht
  have hK3 := repaired_lemma31 V hV.isBC1 u₀2 u₁2 hw2 ht
  have hV_grad_bd := integral_V_grad_sq_le_mul_K1Sq V hV.isBC1 u₀2 u₁2 hw2 ht
  have hcomb : (1 / 4 : ℝ) * (1 + t) * ‖wkpValue1D 2 (u t)‖ ^ 2 +
      (∫ s in (0 : ℝ)..t, (1 + s) * ‖wkpIterDeriv1D 1 2 (by omega) (u s)‖ ^ 2) +
      (1 - α ^ 2 * realSupNorm V) *
        (∫ s in (0 : ℝ)..t, (1 + s) * ∫ x : ℝ, V x * (wkpValue1D 2 (u s) x) ^ 2) ≤ rhs := by
    dsimp only [rhs]
    rw [← E0SqRep_low2_eq V u₀ u₁]
    dsimp only [u, u_t, u₀2, u₁2] at h34 h37 hKt hK3 hV_grad_bd ⊢
    linarith
  have h1_nn : 0 ≤ (1 / 4 : ℝ) * (1 + t) * ‖wkpValue1D 2 (u t)‖ ^ 2 := by positivity
  have h2_nn : 0 ≤ ∫ s in (0 : ℝ)..t, (1 + s) * ‖wkpIterDeriv1D 1 2 (by omega) (u s)‖ ^ 2 :=
    intervalIntegral.integral_nonneg ht fun s hs ↦ mul_nonneg (by linarith [hs.1]) (sq_nonneg _)
  have h3_nn : 0 ≤ ∫ s in (0 : ℝ)..t, (1 + s) *
      ∫ x : ℝ, V x * (wkpValue1D 2 (u s) x) ^ 2 :=
    intervalIntegral.integral_nonneg ht fun s hs ↦ mul_nonneg (by linarith [hs.1])
      (integral_nonneg fun x ↦ mul_nonneg (hV.nonneg x) (sq_nonneg _))
  have hpos : 0 < 1 - α ^ 2 * realSupNorm V := by linarith
  have h3_mul_nn : 0 ≤ (1 - α ^ 2 * realSupNorm V) *
      ∫ s in (0 : ℝ)..t, (1 + s) * ∫ x : ℝ, V x * (wkpValue1D 2 (u s) x) ^ 2 :=
    mul_nonneg hpos.le h3_nn
  refine ⟨hcomb, by linarith, by linarith, ?_⟩
  rw [CStar_def, ← div_eq_inv_mul, le_div_iff₀ hpos, mul_comm]
  linarith

/-! ### 4. Lemma 3.3 and Repaired Lemma 3.4 (`H⁴ → H³` Density) -/

/-- Lemma 3.3 on `W^{3,2}(ℝ)`: `(1/2) ‖Δu(t)‖² ≤ J₂²`. -/
theorem repaired_lemma33 (V : ℝ → ℝ) (hV : IsBC1 V)
    (u₀ u₁ : Wkp (volume : Measure ℝ) ⊤ 2 3)
    (hw : WeightedL2Condition V (by omega) u₀ u₁) {t : ℝ} (ht : 0 ≤ t) :
    (1 / 2 : ℝ) * ‖wkpIterDeriv1D 2 3 (by omega) (waveSol 1 (mulWkp1L V hV) u₀ u₁ t)‖ ^ 2 ≤
      J2Sq V (by omega) u₀ u₁ := by
  change (1 / 2 : ℝ) *
    ‖wkpIterDeriv1D 2 (1 + 2) (by omega) (waveSol 1 (mulWkp1L V hV) u₀ u₁ t)‖ ^ 2 ≤ _
  rw [waveSol3_iterDeriv_eq V hV u₀ u₁ le_rfl ht, ← J2Sq_low2 V u₀ u₁]
  exact lemma33_laplacian_bound V hV _ _ (weightedL2Condition_low2 hw) ht

private lemma abs_integral_biharmonic_V_le {W₁ W₂ : ℝ → ℝ} (hW₁ : IsBC W₁) (hW₂ : IsBC W₂)
    (f₀ f₁ g : Lp ℝ 2 (volume : Measure ℝ)) :
    |∫ x : ℝ, (W₁ x * f₀ x + 2 * W₂ x * f₁ x) * g x| ≤
      realSupNorm W₁ ^ 2 * ‖f₀‖ ^ 2 + 4 * realSupNorm W₂ ^ 2 * ‖f₁‖ ^ 2 +
        (1 / 2 : ℝ) * ‖g‖ ^ 2 := by
  let S : Lp ℝ 2 (volume : Measure ℝ) := mulLp0L W₁ hW₁ f₀ + (2 : ℝ) • mulLp0L W₂ hW₂ f₁
  have hint_l : Integrable (fun x : ℝ ↦ (W₁ x * f₀ x + 2 * W₂ x * f₁ x) * g x) volume := by
    have h := (Lp.memLp S).integrable_mul (Lp.memLp g)
    refine h.congr ?_
    filter_upwards [Lp.coeFn_add (mulLp0L W₁ hW₁ f₀) ((2 : ℝ) • mulLp0L W₂ hW₂ f₁),
      Lp.coeFn_smul (2 : ℝ) (mulLp0L W₂ hW₂ f₁), mulLp0L_ae W₁ hW₁ f₀,
      mulLp0L_ae W₂ hW₂ f₁] with x ha hs h1 h2
    change S x * g x = _
    rw [show S x = (mulLp0L W₁ hW₁ f₀ + (2 : ℝ) • mulLp0L W₂ hW₂ f₁) x from rfl,
      ha, Pi.add_apply, hs, Pi.smul_apply, smul_eq_mul, h1, h2]
    ring
  have hint1 : Integrable (fun x : ℝ ↦ realSupNorm W₁ ^ 2 * (f₀ x) ^ 2) volume :=
    (integrable_sq_lp_fast f₀).const_mul _
  have hint2 : Integrable (fun x : ℝ ↦ 4 * realSupNorm W₂ ^ 2 * (f₁ x) ^ 2) volume :=
    (integrable_sq_lp_fast f₁).const_mul _
  have hint12 : Integrable (fun x : ℝ ↦
      realSupNorm W₁ ^ 2 * (f₀ x) ^ 2 + 4 * realSupNorm W₂ ^ 2 * (f₁ x) ^ 2) volume :=
    hint1.add hint2
  have hint3 : Integrable (fun x : ℝ ↦ (1 / 2 : ℝ) * (g x) ^ 2) volume :=
    (integrable_sq_lp_fast g).const_mul _
  have hint_r : Integrable (fun x : ℝ ↦ realSupNorm W₁ ^ 2 * (f₀ x) ^ 2 +
      4 * realSupNorm W₂ ^ 2 * (f₁ x) ^ 2 + (1 / 2 : ℝ) * (g x) ^ 2) volume :=
    hint12.add hint3
  have hmono : ∫ x : ℝ, |(W₁ x * f₀ x + 2 * W₂ x * f₁ x) * g x| ≤
      ∫ x : ℝ, (realSupNorm W₁ ^ 2 * (f₀ x) ^ 2 +
        4 * realSupNorm W₂ ^ 2 * (f₁ x) ^ 2 + (1 / 2 : ℝ) * (g x) ^ 2) := by
    refine integral_mono_ae hint_l.abs hint_r (.of_forall fun x ↦ ?_)
    have h1 := pow_le_pow_left₀ (abs_nonneg (W₁ x)) (hW₁.abs_le_realSupNorm x) 2
    have h2 := pow_le_pow_left₀ (abs_nonneg (W₂ x)) (hW₂.abs_le_realSupNorm x) 2
    rw [sq_abs] at h1 h2
    have hy1 : |W₁ x * f₀ x * g x| ≤ (W₁ x) ^ 2 * (f₀ x) ^ 2 + (1 / 4 : ℝ) * (g x) ^ 2 := by
      have hmul : (W₁ x * f₀ x) ^ 2 = (W₁ x) ^ 2 * (f₀ x) ^ 2 := by ring
      nlinarith [sq_nonneg (|W₁ x * f₀ x| - (1 / 2 : ℝ) * |g x|), abs_mul (W₁ x * f₀ x) (g x),
        sq_abs (W₁ x * f₀ x), sq_abs (g x)]
    have hy2 : |2 * W₂ x * f₁ x * g x| ≤
        4 * (W₂ x) ^ 2 * (f₁ x) ^ 2 + (1 / 4 : ℝ) * (g x) ^ 2 := by
      nlinarith [sq_nonneg (|2 * W₂ x * f₁ x| - (1 / 2 : ℝ) * |g x|),
        abs_mul (2 * W₂ x * f₁ x) (g x), sq_abs (2 * W₂ x * f₁ x), sq_abs (g x),
        show (2 * W₂ x * f₁ x) ^ 2 = 4 * (W₂ x) ^ 2 * (f₁ x) ^ 2 by ring]
    have htri : |(W₁ x * f₀ x + 2 * W₂ x * f₁ x) * g x| ≤
        |W₁ x * f₀ x * g x| + |2 * W₂ x * f₁ x * g x| := by
      rw [show (W₁ x * f₀ x + 2 * W₂ x * f₁ x) * g x =
        W₁ x * f₀ x * g x + 2 * W₂ x * f₁ x * g x by ring]
      exact abs_add_le _ _
    have hs1 : (W₁ x) ^ 2 * (f₀ x) ^ 2 ≤ realSupNorm W₁ ^ 2 * (f₀ x) ^ 2 :=
      mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
    have hs2 : 4 * (W₂ x) ^ 2 * (f₁ x) ^ 2 ≤ 4 * realSupNorm W₂ ^ 2 * (f₁ x) ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by norm_num)) (sq_nonneg _)
    linarith
  have heval : ∫ x : ℝ, (realSupNorm W₁ ^ 2 * (f₀ x) ^ 2 +
        4 * realSupNorm W₂ ^ 2 * (f₁ x) ^ 2 + (1 / 2 : ℝ) * (g x) ^ 2) =
      realSupNorm W₁ ^ 2 * ‖f₀‖ ^ 2 + 4 * realSupNorm W₂ ^ 2 * ‖f₁‖ ^ 2 +
        (1 / 2 : ℝ) * ‖g‖ ^ 2 := by
    rw [integral_add hint12 hint3, integral_add hint1 hint2,
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_sq_lp_fast f₀, integral_sq_lp_fast f₁, integral_sq_lp_fast g]
  exact abs_integral_le_integral_abs.trans (hmono.trans_eq heval)

private lemma biharmonic_cutoff_bound (V : ℝ → ℝ) (hV : IsBC2 V) (hVnn : ∀ x : ℝ, 0 ≤ V x)
    (u₀ u₁ : Wkp (volume : Measure ℝ) ⊤ 2 4) {t : ℝ} (ht : 0 ≤ t) :
    (1 / 2 : ℝ) * ‖wkpIterDeriv1D 2 4 (by omega) (waveSolDt 2 (mulWkp2L V hV) u₀ u₁ t)‖ ^ 2 +
      (1 / 2 : ℝ) * (∫ s in (0 : ℝ)..t,
        ‖wkpIterDeriv1D 2 4 (by omega) (waveSolDt 2 (mulWkp2L V hV) u₀ u₁ s)‖ ^ 2) ≤
      E2Init (by omega) u₀ u₁ +
        (1 / 2 : ℝ) * (∫ x : ℝ, V x * (wkpIterDeriv1D 2 4 (by omega) u₀ x) ^ 2) +
        realSupNorm (iteratedDeriv 2 V) ^ 2 * (∫ s in (0 : ℝ)..t,
          ‖wkpValue1D 4 (waveSol 2 (mulWkp2L V hV) u₀ u₁ s)‖ ^ 2) +
        4 * realSupNorm (deriv V) ^ 2 * ∫ s in (0 : ℝ)..t,
          ‖wkpIterDeriv1D 1 4 (by omega) (waveSol 2 (mulWkp2L V hV) u₀ u₁ s)‖ ^ 2 := by
  let P := mulWkp2L V hV
  let u := waveSol 2 P u₀ u₁
  let u_t := waveSolDt 2 P u₀ u₁
  have hid := biharmonic_dt_multiplier_identity V hV u₀ u₁ ht
  have hu_c : ContinuousOn u (Set.Icc 0 t) :=
    (continuousOn_waveSol 2 P u₀ u₁).mono Set.Icc_subset_Ici_self
  have hut_c : ContinuousOn u_t (Set.Icc 0 t) :=
    (continuousOn_waveSolDt 2 P u₀ u₁).mono Set.Icc_subset_Ici_self
  have c0 : ContinuousOn (fun s ↦ ‖wkpValue1D 4 (u s)‖ ^ 2) (Set.Icc 0 t) :=
    ((wkpValue1D 4).continuous.comp_continuousOn hu_c).norm.pow 2
  have c1 : ContinuousOn (fun s ↦ ‖wkpIterDeriv1D 1 4 (by omega) (u s)‖ ^ 2) (Set.Icc 0 t) :=
    ((wkpIterDeriv1D 1 4 (by omega)).continuous.comp_continuousOn hu_c).norm.pow 2
  have c2t : ContinuousOn (fun s ↦ ‖wkpIterDeriv1D 2 4 (by omega) (u_t s)‖ ^ 2) (Set.Icc 0 t) :=
    ((wkpIterDeriv1D 2 4 (by omega)).continuous.comp_continuousOn hut_c).norm.pow 2
  have hcF : ContinuousOn (fun s ↦ ∫ x : ℝ, (iteratedDeriv 2 V x * wkpValue1D 4 (u s) x +
      2 * deriv V x * wkpIterDeriv1D 1 4 (by omega) (u s) x) *
      wkpIterDeriv1D 2 4 (by omega) (u_t s) x) (Set.Icc 0 t) := by
    let T1 : Wkp (volume : Measure ℝ) ⊤ 2 4 →L[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
      (mulLp0L (iteratedDeriv 2 V) hV.iteratedDeriv_two_isBC).comp (wkpValue1D 4)
    let T2 : Wkp (volume : Measure ℝ) ⊤ 2 4 →L[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
      (2 : ℝ) • ((mulLp0L (deriv V) hV.deriv_isBC).comp (wkpIterDeriv1D 1 4 (by omega)))
    have heq : (fun s ↦ ∫ x : ℝ, (iteratedDeriv 2 V x * wkpValue1D 4 (u s) x +
          2 * deriv V x * wkpIterDeriv1D 1 4 (by omega) (u s) x) *
          wkpIterDeriv1D 2 4 (by omega) (u_t s) x) =
        fun s ↦ ⟪(T1 + T2) (u s), wkpIterDeriv1D 2 4 (by omega) (u_t s)⟫_ℝ := funext fun s ↦ by
      rw [L2_inner_eq_integral_mul]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_add (T1 (u s)) (T2 (u s)),
        Lp.coeFn_smul (2 : ℝ) (mulLp0L (deriv V) hV.deriv_isBC
          (wkpIterDeriv1D 1 4 (by omega) (u s))),
        mulLp0L_ae (iteratedDeriv 2 V) hV.iteratedDeriv_two_isBC (wkpValue1D 4 (u s)),
        mulLp0L_ae (deriv V) hV.deriv_isBC (wkpIterDeriv1D 1 4 (by omega) (u s))]
        with x ha hs h1 h2
      rw [add_apply, ha, Pi.add_apply]
      dsimp only [T1, T2]
      rw [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.comp_apply, hs,
        Pi.smul_apply, smul_eq_mul, h1, h2]
      ring
    rw [heq]
    exact ((T1 + T2).continuous.comp_continuousOn hu_c).inner
      ((wkpIterDeriv1D 2 4 (by omega)).continuous.comp_continuousOn hut_c)
  have i0 : IntervalIntegrable (fun s ↦
      realSupNorm (iteratedDeriv 2 V) ^ 2 * ‖wkpValue1D 4 (u s)‖ ^ 2) volume 0 t :=
    (continuousOn_const.mul c0).intervalIntegrable_of_Icc ht
  have i1 : IntervalIntegrable (fun s ↦ 4 * realSupNorm (deriv V) ^ 2 *
      ‖wkpIterDeriv1D 1 4 (by omega) (u s)‖ ^ 2) volume 0 t :=
    (continuousOn_const.mul c1).intervalIntegrable_of_Icc ht
  have i2t : IntervalIntegrable (fun s ↦
      (1 / 2 : ℝ) * ‖wkpIterDeriv1D 2 4 (by omega) (u_t s)‖ ^ 2) volume 0 t :=
    (continuousOn_const.mul c2t).intervalIntegrable_of_Icc ht
  have hF_bd : |∫ s in (0 : ℝ)..t, ∫ x : ℝ, (iteratedDeriv 2 V x * wkpValue1D 4 (u s) x +
        2 * deriv V x * wkpIterDeriv1D 1 4 (by omega) (u s) x) *
        wkpIterDeriv1D 2 4 (by omega) (u_t s) x| ≤
      realSupNorm (iteratedDeriv 2 V) ^ 2 * (∫ s in (0 : ℝ)..t, ‖wkpValue1D 4 (u s)‖ ^ 2) +
        4 * realSupNorm (deriv V) ^ 2 *
          (∫ s in (0 : ℝ)..t, ‖wkpIterDeriv1D 1 4 (by omega) (u s)‖ ^ 2) +
        (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..t, ‖wkpIterDeriv1D 2 4 (by omega) (u_t s)‖ ^ 2 := by
    refine (intervalIntegral.abs_integral_le_integral_abs ht).trans ?_
    have hmono := intervalIntegral.integral_mono_on ht (hcF.abs.intervalIntegrable_of_Icc ht)
      ((i0.add i1).add i2t) fun s _ ↦ abs_integral_biharmonic_V_le hV.iteratedDeriv_two_isBC
        hV.deriv_isBC (wkpValue1D 4 (u s)) (wkpIterDeriv1D 1 4 (by omega) (u s))
        (wkpIterDeriv1D 2 4 (by omega) (u_t s))
    rwa [intervalIntegral.integral_add (i0.add i1) i2t, intervalIntegral.integral_add i0 i1,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at hmono
  have hneg := (neg_le_abs _).trans hF_bd
  have hVt : 0 ≤ ∫ x : ℝ, V x * (wkpIterDeriv1D 2 4 (by omega) (u t) x) ^ 2 :=
    integral_nonneg fun x ↦ mul_nonneg (hVnn x) (sq_nonneg _)
  dsimp only [u, u_t, P] at hid hneg hVt
  linarith [sq_nonneg ‖wkpIterDeriv1D 3 4 (by omega) (waveSolDt 2 (mulWkp2L V hV) u₀ u₁ t)‖,
    sq_nonneg ‖wkpIterDeriv1D 3 4 (by omega) (waveSol 2 (mulWkp2L V hV) u₀ u₁ t)‖]

private lemma tendsto_intervalIntegral_norm_sq_comp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) {u : ℝ → E} {uR : ℝ → ℝ → E} {t : ℝ} (ht : 0 ≤ t)
    (hu_cont : ContinuousOn u (Set.Icc 0 t))
    (huR_cont : ∀ R : ℝ, ContinuousOn (uR R) (Set.Icc 0 t))
    {δ : ℝ → ℝ} (hδ_tend : Tendsto δ atTop (𝓝 0))
    (hδ_bd : ∀ R : ℝ, ∀ s ∈ Set.Icc 0 t, ‖uR R s - u s‖ ≤ δ R) :
    Tendsto (fun R : ℝ ↦ ∫ s in (0 : ℝ)..t, ‖L (uR R s)‖ ^ 2) atTop
      (𝓝 (∫ s in (0 : ℝ)..t, ‖L (u s)‖ ^ 2)) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image (L.continuous.comp_continuousOn hu_cont).norm
  let M0 : ℝ := max M 0
  have hM0_nn : 0 ≤ M0 := le_max_right M 0
  have hu_bd : ∀ s ∈ Set.Icc 0 t, ‖L (u s)‖ ≤ M0 := fun s hs ↦
    (hM (Set.mem_image_of_mem _ hs)).trans (le_max_left M 0)
  have hδ_nn : ∀ R : ℝ, 0 ≤ δ R := fun R ↦
    (norm_nonneg _).trans (hδ_bd R 0 ⟨le_rfl, ht⟩)
  let ε : ℝ → ℝ := fun R ↦ t * ((‖L‖ * δ R) * (2 * M0 + ‖L‖ * δ R))
  have hε_tend : Tendsto ε atTop (𝓝 0) := by
    have h1 : Tendsto (fun R ↦ ‖L‖ * δ R) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := ‖L‖)).mul hδ_tend
    have h2 : Tendsto (fun R ↦ 2 * M0 + ‖L‖ * δ R) atTop (𝓝 (2 * M0)) := by
      simpa using (tendsto_const_nhds (x := 2 * M0)).add h1
    simpa [ε] using (tendsto_const_nhds (x := t)).mul (h1.mul h2)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun R ↦ ?_) hε_tend
  have icR : ContinuousOn (fun s ↦ ‖L (uR R s)‖ ^ 2) (Set.Icc 0 t) :=
    (L.continuous.comp_continuousOn (huR_cont R)).norm.pow 2
  have ic : ContinuousOn (fun s ↦ ‖L (u s)‖ ^ 2) (Set.Icc 0 t) :=
    (L.continuous.comp_continuousOn hu_cont).norm.pow 2
  rw [Real.norm_eq_abs, ← intervalIntegral.integral_sub (icR.intervalIntegrable_of_Icc ht)
    (ic.intervalIntegrable_of_Icc ht)]
  refine (intervalIntegral.abs_integral_le_integral_abs ht).trans ?_
  have hmono : ∫ s in (0 : ℝ)..t, |‖L (uR R s)‖ ^ 2 - ‖L (u s)‖ ^ 2| ≤
      ∫ _s in (0 : ℝ)..t, (‖L‖ * δ R) * (2 * M0 + ‖L‖ * δ R) :=
    intervalIntegral.integral_mono_on ht
      ((icR.sub ic).abs.intervalIntegrable_of_Icc ht) intervalIntegrable_const fun s hs ↦ by
        have hdiff : ‖L (uR R s) - L (u s)‖ ≤ ‖L‖ * δ R := by
          rw [← map_sub]
          exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hδ_bd R s hs) (norm_nonneg L))
        have hsub : |‖L (uR R s)‖ - ‖L (u s)‖| ≤ ‖L‖ * δ R :=
          (abs_norm_sub_norm_le _ _).trans hdiff
        have hsum : ‖L (uR R s)‖ + ‖L (u s)‖ ≤ 2 * M0 + ‖L‖ * δ R := by
          have h1 : ‖L (uR R s)‖ ≤ ‖L (u s)‖ + ‖L (uR R s) - L (u s)‖ := by
            linarith [norm_sub_rev (L (uR R s)) (L (u s)),
              norm_le_insert' (L (uR R s)) (L (u s))]
          linarith [hu_bd s hs]
        have hfac : |‖L (uR R s)‖ ^ 2 - ‖L (u s)‖ ^ 2| =
            |‖L (uR R s)‖ - ‖L (u s)‖| * (‖L (uR R s)‖ + ‖L (u s)‖) := by
          rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)),
            mul_comm]
        rw [hfac]
        exact mul_le_mul hsub hsum (add_nonneg (norm_nonneg _) (norm_nonneg _))
          (mul_nonneg (norm_nonneg L) (hδ_nn R))
  exact hmono.trans_eq (by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul])

/-- Repaired Lemma 3.4 (`H⁴ → H³` frequency-cutoff density without assuming `WeightedL2Condition`
on finite-`R` approximations): `(1/2) ‖Δu_t(t)‖² + (1/2) ∫₀ᵗ ‖Δu_s‖² ≤ L₀²`. -/
theorem repaired_lemma34 (V : ℝ → ℝ) (hV : IsBC2 V)
    (u₀ u₁ : Wkp (volume : Measure ℝ) ⊤ 2 3)
    (hw : WeightedL2Condition V (by omega) u₀ u₁) {t : ℝ} (ht : 0 ≤ t) :
    (1 / 2 : ℝ) * ‖wkpIterDeriv1D 2 3 (by omega) (waveSolDt 1 (mulWkp1L V hV.isBC1) u₀ u₁ t)‖ ^ 2 +
      (1 / 2 : ℝ) * (∫ s in (0 : ℝ)..t,
        ‖wkpIterDeriv1D 2 3 (by omega) (waveSolDt 1 (mulWkp1L V hV.isBC1) u₀ u₁ s)‖ ^ 2) ≤
      L0SqRep V (by omega) u₀ u₁ := by
  let P2 := mulWkp2L V hV
  let P1 := mulWkp1L V hV.isBC1
  let u := waveSol 1 P1 u₀ u₁
  let u_t := waveSolDt 1 P1 u₀ u₁
  let u₀4 : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 4 := fun R ↦ wkpFreqCutoff1D 3 1 R u₀
  let u₁4 : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 4 := fun R ↦ wkpFreqCutoff1D 3 1 R u₁
  let u₀3 : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 3 := fun R ↦ wkpFreqCutoff1D 3 0 R u₀
  let u₁3 : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 3 := fun R ↦ wkpFreqCutoff1D 3 0 R u₁
  let uR : ℝ → ℝ → Wkp (volume : Measure ℝ) ⊤ 2 3 := fun R ↦ waveSol 1 P1 (u₀3 R) (u₁3 R)
  let uR_t : ℝ → ℝ → Wkp (volume : Measure ℝ) ⊤ 2 3 := fun R ↦ waveSolDt 1 P1 (u₀3 R) (u₁3 R)
  have hlow0 (R : ℝ) : wkpLowerOrder1D 3 4 (by omega) (u₀4 R) = u₀3 R := by
    have h := wkpLowerOrder1D_wkpFreqCutoff1D (k₁ := 3) (m₁ := 0) (k₂ := 3) (m₂ := 1)
      le_rfl (by omega) R u₀
    rwa [wkpLowerOrder1D_self] at h
  have hlow1 (R : ℝ) : wkpLowerOrder1D 3 4 (by omega) (u₁4 R) = u₁3 R := by
    have h := wkpLowerOrder1D_wkpFreqCutoff1D (k₁ := 3) (m₁ := 0) (k₂ := 3) (m₂ := 1)
      le_rfl (by omega) R u₁
    rwa [wkpLowerOrder1D_self] at h
  have hsol_bd (R : ℝ) :
      (1 / 2 : ℝ) * ‖wkpIterDeriv1D 2 3 (by omega) (uR_t R t)‖ ^ 2 +
        (1 / 2 : ℝ) * (∫ s in (0 : ℝ)..t, ‖wkpIterDeriv1D 2 3 (by omega) (uR_t R s)‖ ^ 2) ≤
      E2Init (by omega) (u₀4 R) (u₁4 R) +
        (1 / 2 : ℝ) * (∫ x : ℝ, V x * (wkpIterDeriv1D 2 4 (by omega) (u₀4 R) x) ^ 2) +
        realSupNorm (iteratedDeriv 2 V) ^ 2 *
          (∫ s in (0 : ℝ)..t, ‖wkpValue1D 3 (uR R s)‖ ^ 2) +
        4 * realSupNorm (deriv V) ^ 2 *
          ∫ s in (0 : ℝ)..t, ‖wkpIterDeriv1D 1 3 (by omega) (uR R s)‖ ^ 2 := by
    have hb := biharmonic_cutoff_bound V hV (fun x ↦ (hw.pos x).le) (u₀4 R) (u₁4 R) ht
    have hval_t : wkpIterDeriv1D 2 4 (by omega) (waveSolDt 2 P2 (u₀4 R) (u₁4 R) t) =
        wkpIterDeriv1D 2 3 (by omega) (uR_t R t) := by
      have h := (waveSol_four_lowerOrder_three V hV (u₀4 R) (u₁4 R) ht).2
      rw [hlow0, hlow1] at h
      rw [← wkpIterDeriv1D_wkpLowerOrder1D (j := 2) (m := 3) (k := 4) (by omega) (by omega), h]
    have hi_ut : (∫ s in (0 : ℝ)..t,
          ‖wkpIterDeriv1D 2 4 (by omega) (waveSolDt 2 P2 (u₀4 R) (u₁4 R) s)‖ ^ 2) =
        ∫ s in (0 : ℝ)..t, ‖wkpIterDeriv1D 2 3 (by omega) (uR_t R s)‖ ^ 2 :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [Set.uIcc_of_le ht] at hs
        have h := (waveSol_four_lowerOrder_three V hV (u₀4 R) (u₁4 R) hs.1).2
        rw [hlow0, hlow1] at h
        rw [← wkpIterDeriv1D_wkpLowerOrder1D (j := 2) (m := 3) (k := 4) (by omega) (by omega), h]
    have hi_u0 : (∫ s in (0 : ℝ)..t, ‖wkpValue1D 4 (waveSol 2 P2 (u₀4 R) (u₁4 R) s)‖ ^ 2) =
        ∫ s in (0 : ℝ)..t, ‖wkpValue1D 3 (uR R s)‖ ^ 2 :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [Set.uIcc_of_le ht] at hs
        have h := (waveSol_four_lowerOrder_three V hV (u₀4 R) (u₁4 R) hs.1).1
        rw [hlow0, hlow1] at h
        rw [← wkpValue1D_wkpLowerOrder1D (m := 3) (k := 4) (by omega), h]
    have hi_u1 : (∫ s in (0 : ℝ)..t,
          ‖wkpIterDeriv1D 1 4 (by omega) (waveSol 2 P2 (u₀4 R) (u₁4 R) s)‖ ^ 2) =
        ∫ s in (0 : ℝ)..t, ‖wkpIterDeriv1D 1 3 (by omega) (uR R s)‖ ^ 2 :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [Set.uIcc_of_le ht] at hs
        have h := (waveSol_four_lowerOrder_three V hV (u₀4 R) (u₁4 R) hs.1).1
        rw [hlow0, hlow1] at h
        rw [← wkpIterDeriv1D_wkpLowerOrder1D (j := 1) (m := 3) (k := 4) (by omega) (by omega), h]
    rw [hval_t, hi_ut, hi_u0, hi_u1] at hb
    exact hb
  let δ : ℝ → ℝ := fun R ↦ Real.exp (‖waveTotalOp 1 P1‖ * t) * (‖u₀3 R - u₀‖ + ‖u₁3 R - u₁‖)
  have hδ_tend : Tendsto δ atTop (𝓝 0) := by
    have h0 := tendsto_iff_norm_sub_tendsto_zero.mp (tendsto_wkpFreqCutoff1D_self 3 u₀)
    have h1 := tendsto_iff_norm_sub_tendsto_zero.mp (tendsto_wkpFreqCutoff1D_self 3 u₁)
    simpa [δ] using (tendsto_const_nhds (x := Real.exp (‖waveTotalOp 1 P1‖ * t))).mul (h0.add h1)
  have hδ_u : ∀ R : ℝ, ∀ s ∈ Set.Icc 0 t, ‖uR R s - u s‖ ≤ δ R := fun R s hs ↦
    (norm_waveSol_sub_le 1 P1 (u₀3 R) (u₁3 R) u₀ u₁ hs.1 hs.2).1
  have hδ_ut : ∀ R : ℝ, ∀ s ∈ Set.Icc 0 t, ‖uR_t R s - u_t s‖ ≤ δ R := fun R s hs ↦
    (norm_waveSol_sub_le 1 P1 (u₀3 R) (u₁3 R) u₀ u₁ hs.1 hs.2).2
  have ht_d2t : Tendsto (fun R ↦ (1 / 2 : ℝ) * ‖wkpIterDeriv1D 2 3 (by omega) (uR_t R t)‖ ^ 2)
      atTop (𝓝 ((1 / 2 : ℝ) * ‖wkpIterDeriv1D 2 3 (by omega) (u_t t)‖ ^ 2)) := by
    have hu_t_lim : Tendsto (fun R ↦ uR_t R t) atTop (𝓝 (u_t t)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun R ↦ hδ_ut R t ⟨ht, le_rfl⟩) hδ_tend
    exact (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul
      ((((wkpIterDeriv1D 2 3 (by omega)).continuous.tendsto (u_t t)).comp hu_t_lim).norm.pow 2)
  have hi_ut_lim : Tendsto (fun R ↦ (1 / 2 : ℝ) *
        ∫ s in (0 : ℝ)..t, ‖wkpIterDeriv1D 2 3 (by omega) (uR_t R s)‖ ^ 2) atTop
      (𝓝 ((1 / 2 : ℝ) * ∫ s in (0 : ℝ)..t, ‖wkpIterDeriv1D 2 3 (by omega) (u_t s)‖ ^ 2)) :=
    (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul (tendsto_intervalIntegral_norm_sq_comp
      (wkpIterDeriv1D 2 3 (by omega)) ht
      ((continuousOn_waveSolDt 1 P1 u₀ u₁).mono Set.Icc_subset_Ici_self)
      (fun R ↦ (continuousOn_waveSolDt 1 P1 (u₀3 R) (u₁3 R)).mono Set.Icc_subset_Ici_self)
      hδ_tend hδ_ut)
  have hi_u0_lim : Tendsto (fun R ↦ realSupNorm (iteratedDeriv 2 V) ^ 2 *
        ∫ s in (0 : ℝ)..t, ‖wkpValue1D 3 (uR R s)‖ ^ 2) atTop
      (𝓝 (realSupNorm (iteratedDeriv 2 V) ^ 2 * ∫ s in (0 : ℝ)..t, ‖wkpValue1D 3 (u s)‖ ^ 2)) :=
    tendsto_const_nhds.mul (tendsto_intervalIntegral_norm_sq_comp (wkpValue1D 3) ht
      ((continuousOn_waveSol 1 P1 u₀ u₁).mono Set.Icc_subset_Ici_self)
      (fun R ↦ (continuousOn_waveSol 1 P1 (u₀3 R) (u₁3 R)).mono Set.Icc_subset_Ici_self)
      hδ_tend hδ_u)
  have hi_u1_lim : Tendsto (fun R ↦ 4 * realSupNorm (deriv V) ^ 2 *
        ∫ s in (0 : ℝ)..t, ‖wkpIterDeriv1D 1 3 (by omega) (uR R s)‖ ^ 2) atTop
      (𝓝 (4 * realSupNorm (deriv V) ^ 2 *
        ∫ s in (0 : ℝ)..t, ‖wkpIterDeriv1D 1 3 (by omega) (u s)‖ ^ 2)) :=
    tendsto_const_nhds.mul (tendsto_intervalIntegral_norm_sq_comp
      (wkpIterDeriv1D 1 3 (by omega)) ht
      ((continuousOn_waveSol 1 P1 u₀ u₁).mono Set.Icc_subset_Ici_self)
      (fun R ↦ (continuousOn_waveSol 1 P1 (u₀3 R) (u₁3 R)).mono Set.Icc_subset_Ici_self)
      hδ_tend hδ_u)
  have ht_d2u1 := ((tendsto_wkpIterDeriv1D_wkpFreqCutoff1D 2 3 1 (by omega) u₁).norm).pow 2
  have ht_d3u1 := ((tendsto_wkpIterDeriv1D_wkpFreqCutoff1D 3 3 1 le_rfl u₁).norm).pow 2
  have ht_d3u0 := ((tendsto_wkpIterDeriv1D_wkpFreqCutoff1D 3 3 1 le_rfl u₀).norm).pow 2
  have hE2_lim : Tendsto (fun R ↦ E2Init (by omega) (u₀4 R) (u₁4 R)) atTop
      (𝓝 (E2Init (by omega) u₀ u₁)) := by
    simp_rw [E2Init_def]
    exact (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul ((ht_d2u1.add ht_d3u1).add ht_d3u0)
  have hV0_lim : Tendsto (fun R ↦ (1 / 2 : ℝ) *
        ∫ x : ℝ, V x * (wkpIterDeriv1D 2 4 (by omega) (u₀4 R) x) ^ 2) atTop
      (𝓝 ((1 / 2 : ℝ) * ∫ x : ℝ, V x * (wkpIterDeriv1D 2 3 (by omega) u₀ x) ^ 2)) := by
    have heq (R : ℝ) : ∫ x : ℝ, V x * (wkpIterDeriv1D 2 4 (by omega) (u₀4 R) x) ^ 2 =
        ⟪wkpIterDeriv1D 2 4 (by omega) (u₀4 R),
          mulLp0L V hV.isBC (wkpIterDeriv1D 2 4 (by omega) (u₀4 R))⟫_ℝ :=
      (L2_inner_mulLp0L_self V hV.isBC _).symm
    have heq0 : ∫ x : ℝ, V x * (wkpIterDeriv1D 2 3 (by omega) u₀ x) ^ 2 =
        ⟪wkpIterDeriv1D 2 3 (by omega) u₀,
          mulLp0L V hV.isBC (wkpIterDeriv1D 2 3 (by omega) u₀)⟫_ℝ :=
      (L2_inner_mulLp0L_self V hV.isBC _).symm
    simp_rw [heq, heq0]
    have hcont : Continuous (fun f : Lp ℝ 2 (volume : Measure ℝ) ↦ ⟪f, mulLp0L V hV.isBC f⟫_ℝ) :=
      continuous_id.inner (mulLp0L V hV.isBC).continuous
    exact (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul
      ((hcont.tendsto _).comp (tendsto_wkpIterDeriv1D_wkpFreqCutoff1D 2 3 1 (by omega) u₀))
  have hlim_le : (1 / 2 : ℝ) * ‖wkpIterDeriv1D 2 3 (by omega) (u_t t)‖ ^ 2 +
      (1 / 2 : ℝ) * (∫ s in (0 : ℝ)..t, ‖wkpIterDeriv1D 2 3 (by omega) (u_t s)‖ ^ 2) ≤
      E2Init (by omega) u₀ u₁ +
        (1 / 2 : ℝ) * (∫ x : ℝ, V x * (wkpIterDeriv1D 2 3 (by omega) u₀ x) ^ 2) +
        realSupNorm (iteratedDeriv 2 V) ^ 2 * (∫ s in (0 : ℝ)..t, ‖wkpValue1D 3 (u s)‖ ^ 2) +
        4 * realSupNorm (deriv V) ^ 2 *
          ∫ s in (0 : ℝ)..t, ‖wkpIterDeriv1D 1 3 (by omega) (u s)‖ ^ 2 :=
    le_of_tendsto_of_tendsto' (ht_d2t.add hi_ut_lim)
      (((hE2_lim.add hV0_lim).add hi_u0_lim).add hi_u1_lim) hsol_bd
  have hJ0_u : ∫ s in (0 : ℝ)..t, ‖wkpValue1D 3 (u s)‖ ^ 2 ≤ J0Sq V (by omega) u₀ u₁ := by
    have hc : ∫ s in (0 : ℝ)..t, ‖wkpValue1D 3 (u s)‖ ^ 2 =
        ∫ s in (0 : ℝ)..t, ‖wkpValue1D 2 (waveSol 0 (mulWkp0L V hV.isBC)
          (wkpLowerOrder1D 2 3 (by omega) u₀) (wkpLowerOrder1D 2 3 (by omega) u₁) s)‖ ^ 2 :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [Set.uIcc_of_le ht] at hs
        rw [waveSol3_val_eq V hV.isBC1 u₀ u₁ hs.1]
    rw [hc, ← J0Sq_low2 V u₀ u₁]
    exact lemma21_u_integral_le V hV.isBC _ _ (weightedL2Condition_low2 hw) ht
  have hK1_u : ∫ s in (0 : ℝ)..t, ‖wkpIterDeriv1D 1 3 (by omega) (u s)‖ ^ 2 ≤
      K1Sq V (by omega) u₀ u₁ := by
    have hc : ∫ s in (0 : ℝ)..t, ‖wkpIterDeriv1D 1 3 (by omega) (u s)‖ ^ 2 =
        ∫ s in (0 : ℝ)..t, ‖wkpIterDeriv1D 1 2 (by omega) (waveSol 0 (mulWkp0L V hV.isBC)
          (wkpLowerOrder1D 2 3 (by omega) u₀) (wkpLowerOrder1D 2 3 (by omega) u₁) s)‖ ^ 2 :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [Set.uIcc_of_le ht] at hs; change ‖wkpIterDeriv1D 1 3 (by omega) (u s)‖ ^ 2 = _
        rw [waveSol3_iterDeriv_eq V hV.isBC1 u₀ u₁ (by omega : 1 ≤ 2) hs.1]
    rw [hc, ← K1Sq_low2 V u₀ u₁]
    exact grad_integral_le_K1Sq V hV.isBC1 _ _ (weightedL2Condition_low2 hw) ht
  have h0 := mul_le_mul_of_nonneg_left hJ0_u (sq_nonneg (realSupNorm (iteratedDeriv 2 V)))
  have h1 := mul_le_mul_of_nonneg_left hK1_u (by positivity : 0 ≤ 4 * realSupNorm (deriv V) ^ 2)
  rw [L0SqRep_def]
  dsimp only [u, u_t, P1] at hlim_le h0 h1
  linarith

/-! ### 5. Repaired Lemma 3.5 and `E*` Time-Integral Bound `(3.22)` -/

/-- Repaired Lemma 3.5 (`(3.19)`–`(3.21)`): `∫₀ᵗ ‖Δu(s)‖² ds ≤ L1SqRep` for `u₀, u₁ ∈ H³(ℝ)`. -/
theorem repaired_lemma35 (V : ℝ → ℝ) (hV : IsBC2 V)
    (u₀ u₁ : Wkp (volume : Measure ℝ) ⊤ 2 3)
    (hw : WeightedL2Condition V (by omega) u₀ u₁) {t : ℝ} (ht : 0 ≤ t) :
    ∫ s in (0 : ℝ)..t,
        ‖wkpIterDeriv1D 2 3 (by omega) (waveSol 1 (mulWkp1L V hV.isBC1) u₀ u₁ s)‖ ^ 2 ≤
      L1SqRep V (by omega) u₀ u₁ := by
  let u₀2 := wkpLowerOrder1D 2 3 (by omega) u₀
  let u₁2 := wkpLowerOrder1D 2 3 (by omega) u₁
  let P0 := mulWkp0L V hV.isBC
  let u2 := waveSol 0 P0 u₀2 u₁2
  let ut2 := waveSolDt 0 P0 u₀2 u₁2
  have hw2 : WeightedL2Condition V (by omega) u₀2 u₁2 := weightedL2Condition_low2 hw
  rw [integral_waveSol3_d2_eq V hV.isBC1 u₀ u₁ ht]
  have hid := neg_laplacian_u_multiplier_identity V hV.isBC u₀2 u₁2 ht
  have hraw := laplacian_dt_multiplier_raw_identity V hV.isBC u₀2 u₁2 ht
  have h34 := repaired_lemma34 V hV u₀ u₁ hw ht
  have h34_dt : (1 / 2 : ℝ) * ‖wkpIterDeriv1D 2 2 le_rfl (ut2 t)‖ ^ 2 +
      (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..t, ‖wkpIterDeriv1D 2 2 le_rfl (ut2 s)‖ ^ 2 ≤
      L0SqRep V (by omega) u₀ u₁ := by
    have ht_eq : wkpIterDeriv1D 2 3 (by omega)
        (waveSolDt 1 (mulWkp1L V hV.isBC1) u₀ u₁ t) = wkpIterDeriv1D 2 2 le_rfl (ut2 t) := by
      change wkpIterDeriv1D 2 (1 + 2) (by omega) _ = _
      exact waveSolDt3_iterDeriv_eq V hV.isBC1 u₀ u₁ le_rfl ht
    rw [ht_eq, integral_waveSolDt3_d2_eq V hV.isBC1 u₀ u₁ ht] at h34
    exact h34
  have h_dt_int : (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..t, ‖wkpIterDeriv1D 2 2 le_rfl (ut2 s)‖ ^ 2 ≤
      L0SqRep V (by omega) u₀ u₁ := by
    linarith [sq_nonneg ‖wkpIterDeriv1D 2 2 le_rfl (ut2 t)‖]
  have hK2 : ∫ s in (0 : ℝ)..t, ‖wkpIterDeriv1D 1 2 (by omega) (ut2 s)‖ ^ 2 ≤
      K2Sq V (by omega) u₀ u₁ := by
    rw [← K2Sq_low2 V u₀ u₁]; exact remark22_grad_dt_integral_le V hV.isBC1 u₀2 u₁2 hw2 ht
  have hJ0 : ∫ s in (0 : ℝ)..t, ‖wkpValue1D 2 (u2 s)‖ ^ 2 ≤ J0Sq V (by omega) u₀ u₁ := by
    rw [← J0Sq_low2 V u₀ u₁]; exact lemma21_u_integral_le V hV.isBC u₀2 u₁2 hw2 ht
  have hu_c : ContinuousOn u2 (Set.Icc 0 t) :=
    (continuousOn_waveSol 0 P0 u₀2 u₁2).mono Set.Icc_subset_Ici_self
  have hut_c : ContinuousOn ut2 (Set.Icc 0 t) :=
    (continuousOn_waveSolDt 0 P0 u₀2 u₁2).mono Set.Icc_subset_Ici_self
  have hc_u : ContinuousOn (fun s ↦ ‖wkpValue1D 2 (u2 s)‖ ^ 2) (Set.Icc 0 t) :=
    ((wkpValue1D 2).continuous.comp_continuousOn hu_c).norm.pow 2
  have hc_d2u : ContinuousOn (fun s ↦ ‖wkpIterDeriv1D 2 2 le_rfl (u2 s)‖ ^ 2) (Set.Icc 0 t) :=
    ((wkpIterDeriv1D 2 2 le_rfl).continuous.comp_continuousOn hu_c).norm.pow 2
  have hc_d2ut : ContinuousOn (fun s ↦ ‖wkpIterDeriv1D 2 2 le_rfl (ut2 s)‖ ^ 2) (Set.Icc 0 t) :=
    ((wkpIterDeriv1D 2 2 le_rfl).continuous.comp_continuousOn hut_c).norm.pow 2
  have hVu_d2u_c : ContinuousOn (fun s ↦ ∫ x : ℝ, (V x * wkpValue1D 2 (u2 s) x) *
      wkpIterDeriv1D 2 2 le_rfl (u2 s) x) (Set.Icc 0 t) := by
    have heq : (fun s ↦ ∫ x : ℝ, (V x * wkpValue1D 2 (u2 s) x) *
          wkpIterDeriv1D 2 2 le_rfl (u2 s) x) =
        fun s ↦ ⟪mulLp0L V hV.isBC (wkpValue1D 2 (u2 s)), wkpIterDeriv1D 2 2 le_rfl (u2 s)⟫_ℝ :=
      funext fun s ↦ by rw [L2_inner_mulLp0L_left]
    rw [heq]
    exact (((mulLp0L V hV.isBC).comp (wkpValue1D 2)).continuous.comp_continuousOn hu_c).inner
      ((wkpIterDeriv1D 2 2 le_rfl).continuous.comp_continuousOn hu_c)
  have hVu_d2ut_c : ContinuousOn (fun s ↦ ∫ x : ℝ, (V x * wkpValue1D 2 (u2 s) x) *
      (-wkpIterDeriv1D 2 2 le_rfl (ut2 s) x)) (Set.Icc 0 t) := by
    have heq : (fun s ↦ ∫ x : ℝ, (V x * wkpValue1D 2 (u2 s) x) *
          (-wkpIterDeriv1D 2 2 le_rfl (ut2 s) x)) =
        fun s ↦ -⟪mulLp0L V hV.isBC (wkpValue1D 2 (u2 s)), wkpIterDeriv1D 2 2 le_rfl (ut2 s)⟫_ℝ :=
      funext fun s ↦ by
        rw [L2_inner_mulLp0L_left, ← integral_neg]
        exact integral_congr_ae (.of_forall fun x ↦ by ring)
    rw [heq]
    exact ((((mulLp0L V hV.isBC).comp (wkpValue1D 2)).continuous.comp_continuousOn hu_c).inner
      ((wkpIterDeriv1D 2 2 le_rfl).continuous.comp_continuousOn hut_c)).neg
  have hraw_bd : (1 / 2 : ℝ) * ‖wkpIterDeriv1D 2 2 le_rfl (u2 t)‖ ^ 2 ≤
      I1Sq (by omega) u₀ u₁ + (1 / 2 : ℝ) * realSupNorm V *
        (J0Sq V (by omega) u₀ u₁ + 2 * L0SqRep V (by omega) u₀ u₁) := by
    have hV_term : -(∫ s in (0 : ℝ)..t, ∫ x : ℝ, (V x * wkpValue1D 2 (u2 s) x) *
          (-wkpIterDeriv1D 2 2 le_rfl (ut2 s) x)) ≤
        (1 / 2 : ℝ) * realSupNorm V * (∫ s in (0 : ℝ)..t, ‖wkpValue1D 2 (u2 s)‖ ^ 2) +
          (1 / 2 : ℝ) * realSupNorm V *
            ∫ s in (0 : ℝ)..t, ‖wkpIterDeriv1D 2 2 le_rfl (ut2 s)‖ ^ 2 := by
      have iA : IntervalIntegrable (fun s ↦ (1 / 2 : ℝ) * realSupNorm V *
          ‖wkpValue1D 2 (u2 s)‖ ^ 2) volume 0 t :=
        (continuousOn_const.mul hc_u).intervalIntegrable_of_Icc ht
      have iB : IntervalIntegrable (fun s ↦ (1 / 2 : ℝ) * realSupNorm V *
          ‖wkpIterDeriv1D 2 2 le_rfl (ut2 s)‖ ^ 2) volume 0 t :=
        (continuousOn_const.mul hc_d2ut).intervalIntegrable_of_Icc ht
      refine (neg_le_abs _).trans ((intervalIntegral.abs_integral_le_integral_abs ht).trans ?_)
      have hmono := intervalIntegral.integral_mono_on ht
        (hVu_d2ut_c.abs.intervalIntegrable_of_Icc ht) (iA.add iB) fun s _ ↦ by
          have heq : -(∫ x : ℝ, (V x * wkpValue1D 2 (u2 s) x) *
                (-wkpIterDeriv1D 2 2 le_rfl (ut2 s) x)) =
              ⟪mulLp0L V hV.isBC (wkpValue1D 2 (u2 s)), wkpIterDeriv1D 2 2 le_rfl (ut2 s)⟫_ℝ := by
            rw [L2_inner_mulLp0L_left, ← integral_neg]
            exact integral_congr_ae (.of_forall fun x ↦ by ring)
          rw [← abs_neg, heq]
          have hnorm := (abs_real_inner_le_norm
            (mulLp0L V hV.isBC (wkpValue1D 2 (u2 s)))
            (wkpIterDeriv1D 2 2 le_rfl (ut2 s))).trans (mul_le_mul_of_nonneg_right
              (norm_mulLp0L_le V hV.isBC (wkpValue1D 2 (u2 s))) (norm_nonneg _))
          nlinarith [sq_nonneg (‖wkpValue1D 2 (u2 s)‖ - ‖wkpIterDeriv1D 2 2 le_rfl (ut2 s)‖),
            realSupNorm_nonneg V]
      rwa [intervalIntegral.integral_add iA iB, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul] at hmono
    have hM0_nn : 0 ≤ (1 / 2 : ℝ) * realSupNorm V := by linarith [realSupNorm_nonneg V]
    have hm1 := mul_le_mul_of_nonneg_left hJ0 hM0_nn
    have hm2 := mul_le_mul_of_nonneg_left (show ∫ s in (0 : ℝ)..t,
        ‖wkpIterDeriv1D 2 2 le_rfl (ut2 s)‖ ^ 2 ≤ 2 * L0SqRep V (by omega) u₀ u₁ by linarith) hM0_nn
    have hi_dt_nn : 0 ≤ ∫ s in (0 : ℝ)..t, ‖wkpIterDeriv1D 1 2 (by omega) (ut2 s)‖ ^ 2 :=
      intervalIntegral.integral_nonneg ht fun _ _ ↦ sq_nonneg _
    rw [← I1Sq_low2 u₀ u₁]
    dsimp only [u2, ut2, P0] at hraw hV_term
    linarith [sq_nonneg ‖wkpIterDeriv1D 1 2 (by omega) (ut2 t)‖,
      sq_nonneg ‖wkpIterDeriv1D 2 2 le_rfl (ut2 t)‖]
  have hVu_d2u_bd : ∫ s in (0 : ℝ)..t, ∫ x : ℝ, (V x * wkpValue1D 2 (u2 s) x) *
        wkpIterDeriv1D 2 2 le_rfl (u2 s) x ≤
      (1 / 2 : ℝ) * realSupNorm V ^ 2 * J0Sq V (by omega) u₀ u₁ +
        (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..t, ‖wkpIterDeriv1D 2 2 le_rfl (u2 s)‖ ^ 2 := by
    have iA : IntervalIntegrable (fun s ↦
        (1 / 2 : ℝ) * realSupNorm V ^ 2 * ‖wkpValue1D 2 (u2 s)‖ ^ 2) volume 0 t :=
      (continuousOn_const.mul hc_u).intervalIntegrable_of_Icc ht
    have iB : IntervalIntegrable (fun s ↦
        (1 / 2 : ℝ) * ‖wkpIterDeriv1D 2 2 le_rfl (u2 s)‖ ^ 2) volume 0 t :=
      (continuousOn_const.mul hc_d2u).intervalIntegrable_of_Icc ht
    have hmono := intervalIntegral.integral_mono_on ht (hVu_d2u_c.intervalIntegrable_of_Icc ht)
      (iA.add iB) fun s _ ↦ by
        have hint_p : Integrable (fun x : ℝ ↦ (V x * wkpValue1D 2 (u2 s) x) *
            wkpIterDeriv1D 2 2 le_rfl (u2 s) x) volume :=
          (Lp.memLp (mulLp0L V hV.isBC (wkpValue1D 2 (u2 s)))).integrable_mul
            (Lp.memLp (wkpIterDeriv1D 2 2 le_rfl (u2 s))) |>.congr
            ((mulLp0L_ae V hV.isBC (wkpValue1D 2 (u2 s))).mono fun x hx ↦ by
              dsimp only; rw [Pi.mul_apply, hx])
        have hint_r : Integrable (fun x : ℝ ↦ (1 / 2 : ℝ) * (V x * wkpValue1D 2 (u2 s) x) ^ 2 +
            (1 / 2 : ℝ) * (wkpIterDeriv1D 2 2 le_rfl (u2 s) x) ^ 2) volume :=
          (((integrable_sq_lp_fast (mulLp0L V hV.isBC (wkpValue1D 2 (u2 s)))).congr
            ((mulLp0L_ae V hV.isBC (wkpValue1D 2 (u2 s))).mono fun x hx ↦ by
              dsimp only; rw [hx])).const_mul (1 / 2 : ℝ)).add
            ((integrable_sq_lp_fast (wkpIterDeriv1D 2 2 le_rfl (u2 s))).const_mul (1 / 2 : ℝ))
        have hsp := integral_mono_ae hint_p hint_r (.of_forall fun x ↦ by
          nlinarith [sq_nonneg (V x * wkpValue1D 2 (u2 s) x - wkpIterDeriv1D 2 2 le_rfl (u2 s) x)])
        have hV_sq_int : Integrable (fun x : ℝ ↦ (V x * wkpValue1D 2 (u2 s) x) ^ 2) volume :=
          (integrable_sq_lp_fast (mulLp0L V hV.isBC (wkpValue1D 2 (u2 s)))).congr
            ((mulLp0L_ae V hV.isBC (wkpValue1D 2 (u2 s))).mono fun x hx ↦ by
              dsimp only; rw [hx])
        rw [integral_add (hV_sq_int.const_mul _)
          ((integrable_sq_lp_fast (wkpIterDeriv1D 2 2 le_rfl (u2 s))).const_mul _),
          integral_const_mul, integral_const_mul, integral_sq_lp_fast] at hsp
        have hV_bd := integral_mul_V_sq_le_sq hV.isBC (wkpValue1D 2 (u2 s))
        linarith
    rw [intervalIntegral.integral_add iA iB, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at hmono
    have hM := mul_le_mul_of_nonneg_left hJ0 (by positivity : 0 ≤ (1 / 2 : ℝ) * realSupNorm V ^ 2)
    linarith
  have hE := totalEnergy_identity V hV.isBC u₀2 u₁2 ht
  have hEdef := totalEnergy_def V (by omega : 1 ≤ 2) (u2 t) (ut2 t)
  have hVt_nn : 0 ≤ ∫ x : ℝ, V x * (wkpValue1D 2 (u2 t) x) ^ 2 :=
    integral_nonneg fun x ↦ mul_nonneg (hw.pos x).le (sq_nonneg _)
  have hdt_nn : 0 ≤ ∫ s in (0 : ℝ)..t, ‖wkpValue1D 2 (ut2 s)‖ ^ 2 :=
    intervalIntegral.integral_nonneg ht fun _ _ ↦ sq_nonneg _
  have hcs1 : -⟪wkpIterDeriv1D 1 2 (by omega) (ut2 t), wkpIterDeriv1D 1 2 (by omega) (u2 t)⟫_ℝ ≤
      (1 / 2 : ℝ) * ‖wkpIterDeriv1D 1 2 (by omega) (ut2 t)‖ ^ 2 +
        (1 / 2 : ℝ) * ‖wkpIterDeriv1D 1 2 (by omega) (u2 t)‖ ^ 2 := by
    have h1 := (neg_le_abs _).trans (abs_real_inner_le_norm
      (wkpIterDeriv1D 1 2 (by omega) (ut2 t)) (wkpIterDeriv1D 1 2 (by omega) (u2 t)))
    nlinarith [sq_nonneg (‖wkpIterDeriv1D 1 2 (by omega) (ut2 t)‖ -
      ‖wkpIterDeriv1D 1 2 (by omega) (u2 t)‖)]
  have hcs2 : -⟪wkpIterDeriv1D 2 2 le_rfl (ut2 t), wkpIterDeriv1D 2 2 le_rfl (u2 t)⟫_ℝ ≤
      (1 / 2 : ℝ) * ‖wkpIterDeriv1D 2 2 le_rfl (ut2 t)‖ ^ 2 +
        (1 / 2 : ℝ) * ‖wkpIterDeriv1D 2 2 le_rfl (u2 t)‖ ^ 2 := by
    have h1 := (neg_le_abs _).trans (abs_real_inner_le_norm
      (wkpIterDeriv1D 2 2 le_rfl (ut2 t)) (wkpIterDeriv1D 2 2 le_rfl (u2 t)))
    nlinarith [sq_nonneg (‖wkpIterDeriv1D 2 2 le_rfl (ut2 t)‖ -
      ‖wkpIterDeriv1D 2 2 le_rfl (u2 t)‖)]
  have hsum_add : (∫ s in (0 : ℝ)..t, ‖wkpIterDeriv1D 1 2 (by omega) (ut2 s)‖ ^ 2) +
      ∫ s in (0 : ℝ)..t, ‖wkpIterDeriv1D 2 2 le_rfl (ut2 s)‖ ^ 2 =
      ∫ s in (0 : ℝ)..t, (‖wkpIterDeriv1D 1 2 (by omega) (ut2 s)‖ ^ 2 +
        ‖wkpIterDeriv1D 2 2 le_rfl (ut2 s)‖ ^ 2) := by
    have hd1t : ContinuousOn (fun s ↦ ‖wkpIterDeriv1D 1 2 (by omega) (ut2 s)‖ ^ 2)
        (Set.Icc 0 t) :=
      ((wkpIterDeriv1D 1 2 (by omega)).continuous.comp_continuousOn hut_c).norm.pow 2
    exact (intervalIntegral.integral_add (hd1t.intervalIntegrable_of_Icc ht)
      (hc_d2ut.intervalIntegrable_of_Icc ht)).symm
  rw [L1SqRep_def, ← C0Signed_low2 u₀ u₁, ← totalEnergy_low2 V u₀ u₁]
  dsimp only [u2, ut2, P0] at hid hE hEdef hVt_nn hdt_nn hcs1 hcs2 hsum_add
  linarith [sq_nonneg ‖wkpIterDeriv1D 1 2 (by omega) (u2 t)‖, sq_nonneg ‖wkpValue1D 2 (ut2 t)‖]

/-- Second energy time-integral bound `(3.22)`: `∫₀ᵗ E*(s) ds ≤ C₂² = K₂² + L₀² + L₁²`. -/
theorem secondEnergy_integral_le_C2SqRep (V : ℝ → ℝ) (hV : IsBC2 V)
    (u₀ u₁ : Wkp (volume : Measure ℝ) ⊤ 2 3)
    (hw : WeightedL2Condition V (by omega) u₀ u₁) {t : ℝ} (ht : 0 ≤ t) :
    let u₀2 := wkpLowerOrder1D 2 3 (by omega) u₀
    let u₁2 := wkpLowerOrder1D 2 3 (by omega) u₁
    ∫ s in (0 : ℝ)..t, secondEnergy (waveSol 0 (mulWkp0L V hV.isBC) u₀2 u₁2 s)
        (waveSolDt 0 (mulWkp0L V hV.isBC) u₀2 u₁2 s) ≤
      C2SqRep V (by omega) u₀ u₁ := by
  intro u₀2 u₁2
  let P0 := mulWkp0L V hV.isBC
  let u2 := waveSol 0 P0 u₀2 u₁2
  let ut2 := waveSolDt 0 P0 u₀2 u₁2
  have hw2 : WeightedL2Condition V (by omega) u₀2 u₁2 := weightedL2Condition_low2 hw
  have hK2 : ∫ s in (0 : ℝ)..t, ‖wkpIterDeriv1D 1 2 (by omega) (ut2 s)‖ ^ 2 ≤
      K2Sq V (by omega) u₀ u₁ := by
    rw [← K2Sq_low2 V u₀ u₁]; exact remark22_grad_dt_integral_le V hV.isBC1 u₀2 u₁2 hw2 ht
  have hL0_3 := repaired_lemma34 V hV u₀ u₁ hw ht
  have hL0 : (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..t, ‖wkpIterDeriv1D 2 2 le_rfl (ut2 s)‖ ^ 2 ≤
      L0SqRep V (by omega) u₀ u₁ := by
    rw [integral_waveSolDt3_d2_eq V hV.isBC1 u₀ u₁ ht] at hL0_3
    linarith [sq_nonneg ‖wkpIterDeriv1D 2 3 (by omega)
      (waveSolDt 1 (mulWkp1L V hV.isBC1) u₀ u₁ t)‖]
  have hL1_3 := repaired_lemma35 V hV u₀ u₁ hw ht
  have hL1 : ∫ s in (0 : ℝ)..t, ‖wkpIterDeriv1D 2 2 le_rfl (u2 s)‖ ^ 2 ≤
      L1SqRep V (by omega) u₀ u₁ := by
    rwa [integral_waveSol3_d2_eq V hV.isBC1 u₀ u₁ ht] at hL1_3
  have hu_c : ContinuousOn u2 (Set.Icc 0 t) :=
    (continuousOn_waveSol 0 P0 u₀2 u₁2).mono Set.Icc_subset_Ici_self
  have hut_c : ContinuousOn ut2 (Set.Icc 0 t) :=
    (continuousOn_waveSolDt 0 P0 u₀2 u₁2).mono Set.Icc_subset_Ici_self
  have i1 : IntervalIntegrable (fun s ↦
      (1 / 2 : ℝ) * ‖wkpIterDeriv1D 1 2 (by omega) (ut2 s)‖ ^ 2) volume 0 t :=
    (continuousOn_const.mul (((wkpIterDeriv1D 1 2 (by omega)).continuous.comp_continuousOn
      hut_c).norm.pow 2)).intervalIntegrable_of_Icc ht
  have i2 : IntervalIntegrable (fun s ↦
      (1 / 2 : ℝ) * ‖wkpIterDeriv1D 2 2 le_rfl (ut2 s)‖ ^ 2) volume 0 t :=
    (continuousOn_const.mul (((wkpIterDeriv1D 2 2 le_rfl).continuous.comp_continuousOn
      hut_c).norm.pow 2)).intervalIntegrable_of_Icc ht
  have i3 : IntervalIntegrable (fun s ↦
      (1 / 2 : ℝ) * ‖wkpIterDeriv1D 2 2 le_rfl (u2 s)‖ ^ 2) volume 0 t :=
    (continuousOn_const.mul (((wkpIterDeriv1D 2 2 le_rfl).continuous.comp_continuousOn
      hu_c).norm.pow 2)).intervalIntegrable_of_Icc ht
  have heq : (∫ s in (0 : ℝ)..t, secondEnergy (u2 s) (ut2 s)) =
      (1 / 2 : ℝ) * (∫ s in (0 : ℝ)..t, ‖wkpIterDeriv1D 1 2 (by omega) (ut2 s)‖ ^ 2) +
        (1 / 2 : ℝ) * (∫ s in (0 : ℝ)..t, ‖wkpIterDeriv1D 2 2 le_rfl (ut2 s)‖ ^ 2) +
        (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..t, ‖wkpIterDeriv1D 2 2 le_rfl (u2 s)‖ ^ 2 := by
    have hfn : (fun s ↦ secondEnergy (u2 s) (ut2 s)) = fun s ↦
        (1 / 2 : ℝ) * ‖wkpIterDeriv1D 1 2 (by omega) (ut2 s)‖ ^ 2 +
          (1 / 2 : ℝ) * ‖wkpIterDeriv1D 2 2 le_rfl (ut2 s)‖ ^ 2 +
          (1 / 2 : ℝ) * ‖wkpIterDeriv1D 2 2 le_rfl (u2 s)‖ ^ 2 :=
      funext fun s ↦ by rw [secondEnergy_def]; ring
    rw [hfn, intervalIntegral.integral_add (i1.add i2) i3, intervalIntegral.integral_add i1 i2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  have hK2_nn : 0 ≤ ∫ s in (0 : ℝ)..t, ‖wkpIterDeriv1D 1 2 (by omega) (ut2 s)‖ ^ 2 :=
    intervalIntegral.integral_nonneg ht fun _ _ ↦ sq_nonneg _
  have hL1_nn : 0 ≤ ∫ s in (0 : ℝ)..t, ‖wkpIterDeriv1D 2 2 le_rfl (u2 s)‖ ^ 2 :=
    intervalIntegral.integral_nonneg ht fun _ _ ↦ sq_nonneg _
  rw [C2SqRep_def]
  dsimp only [u2, ut2, P0] at heq hK2 hL0 hL1 hK2_nn hL1_nn
  linarith

end Papers.arxiv_2412_03091
