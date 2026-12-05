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

public import Papers.arxiv_2412_03091.FastDecay

import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Main Fast-Decay Theorem (`Theorem 1.1`), Compact-Support Corollary, and Witness

Main fast-decay theorem (`O((1 + t)⁻²)` total energy decay and `O((1 + t)⁻¹)` `L²` decay) for
`arXiv:2412.03091` (`main.tex`):
1. Explicit positive decay constant `fastDecayConst α ‖V‖_∞ ‖V'‖_∞ ‖V''‖_∞`.
2. Weighted energy and `L²` decay bounds (`theorem_1_1_energy_decay`, `theorem_1_1_L2_decay`,
   `theorem_1_1`).
3. Compactly supported `C³` corollary (`theorem_1_1_compact_support`, Remark 1.1) and joint
   intended-domain non-vacuity witness (`theorem_1_1_polyDecay_gaussian_witness`).

## Main declarations

* `fastDecayConst`, `fastDecayConst_def`, `fastDecayConst_pos`.
* `theorem_1_1_energy_decay`, `theorem_1_1_L2_decay`, `theorem_1_1`,
  `theorem_1_1_compact_support`, `theorem_1_1_polyDecay_gaussian_witness`.

## Source correspondence

* Section 1 (`main.tex:156–166`): Theorem 1.1 and Remark 1.1.
* Section 3 (`main.tex:682–721`): completion of Theorem 1.1 from `(3.1a)`, `(3.7)`, Lemma 3.1,
  Lemma 3.2, and `(3.22)`.

## Formalization Notes

* `fastDecayConst` incorporates the repaired constants `K3SqRep`, `C1SqRep`, `J1SqRep`, `L0SqRep`,
  `L1SqRep`, `C2SqRep`, and `E0SqRep` documented in `EnergyConstants.lean` and `FastDecay.lean`.
-/

public section
noncomputable section
namespace Papers.arxiv_2412_03091

open Filter MeasureTheory Set TauCeti
open scoped InnerProductSpace Real

/-! ### 1. Explicit Positive Constant and Weighted Energy Splitting -/

/-- Explicit positive decay constant `C(α, ‖V‖_∞, ‖V'‖_∞, ‖V''‖_∞) > 0` for Theorem 1.1. -/
def fastDecayConst (α M₀ M₁ M₂ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (1 + M₀) + (7 + 7 * M₀ + 4 * (1 + M₁) ^ 2) + 2 + M₀ +
    M₀ * (4 + 3 * M₀ + 2 * (1 + M₁) ^ 2) +
    2 * (2 * (1 + M₀ + (1 + M₁) ^ 2) +
      (1 + M₀ + M₂ ^ 2 + 4 * M₁ ^ 2 * (4 + 3 * M₀ + 2 * (1 + M₁) ^ 2)) +
      2 * (3 + 2 * M₀ + (1 / 2 : ℝ) * M₀ ^ 2 + 2 * (1 + M₀ + (1 + M₁) ^ 2) +
        (2 + M₀) * (1 + M₀ + M₂ ^ 2 + 4 * M₁ ^ 2 * (4 + 3 * M₀ + 2 * (1 + M₁) ^ 2)))) +
    (4 + 2 * (1 - α ^ 2 * M₀)⁻¹) *
      (33 + 34 * M₀ + 3 * M₀ ^ 2 + (16 + 2 * M₀) * (1 + M₁) ^ 2 +
        2 * (2 * (1 + M₀ + (1 + M₁) ^ 2) +
          (1 + M₀ + M₂ ^ 2 + 4 * M₁ ^ 2 * (4 + 3 * M₀ + 2 * (1 + M₁) ^ 2)) +
          2 * (3 + 2 * M₀ + (1 / 2 : ℝ) * M₀ ^ 2 + 2 * (1 + M₀ + (1 + M₁) ^ 2) +
            (2 + M₀) * (1 + M₀ + M₂ ^ 2 + 4 * M₁ ^ 2 * (4 + 3 * M₀ + 2 * (1 + M₁) ^ 2)))))

theorem fastDecayConst_def (α M₀ M₁ M₂ : ℝ) : fastDecayConst α M₀ M₁ M₂ =
    (1 / 2 : ℝ) * (1 + M₀) + (7 + 7 * M₀ + 4 * (1 + M₁) ^ 2) + 2 + M₀ +
      M₀ * (4 + 3 * M₀ + 2 * (1 + M₁) ^ 2) +
      2 * (2 * (1 + M₀ + (1 + M₁) ^ 2) +
        (1 + M₀ + M₂ ^ 2 + 4 * M₁ ^ 2 * (4 + 3 * M₀ + 2 * (1 + M₁) ^ 2)) +
        2 * (3 + 2 * M₀ + (1 / 2 : ℝ) * M₀ ^ 2 + 2 * (1 + M₀ + (1 + M₁) ^ 2) +
          (2 + M₀) * (1 + M₀ + M₂ ^ 2 + 4 * M₁ ^ 2 * (4 + 3 * M₀ + 2 * (1 + M₁) ^ 2)))) +
      (4 + 2 * (1 - α ^ 2 * M₀)⁻¹) *
        (33 + 34 * M₀ + 3 * M₀ ^ 2 + (16 + 2 * M₀) * (1 + M₁) ^ 2 +
          2 * (2 * (1 + M₀ + (1 + M₁) ^ 2) +
            (1 + M₀ + M₂ ^ 2 + 4 * M₁ ^ 2 * (4 + 3 * M₀ + 2 * (1 + M₁) ^ 2)) +
            2 * (3 + 2 * M₀ + (1 / 2 : ℝ) * M₀ ^ 2 + 2 * (1 + M₀ + (1 + M₁) ^ 2) +
              (2 + M₀) *
                (1 + M₀ + M₂ ^ 2 + 4 * M₁ ^ 2 * (4 + 3 * M₀ + 2 * (1 + M₁) ^ 2))))) := by
  unfold fastDecayConst; rfl

/-- Strict positivity of `fastDecayConst α M₀ M₁ M₂` when `0 ≤ M₀` and `α² M₀ < 1`. -/
theorem fastDecayConst_pos {α M₀ M₁ M₂ : ℝ} (hM₀ : 0 ≤ M₀)
    (hSmall : α ^ 2 * M₀ < 1) : 0 < fastDecayConst α M₀ M₁ M₂ := by
  rw [fastDecayConst_def]
  have hinv : 0 < (1 - α ^ 2 * M₀)⁻¹ := inv_pos.mpr (by linarith)
  positivity

private lemma weighted_totalEnergy_integral_split (V : ℝ → ℝ) (hV : IsBC V)
    (u₀ u₁ : Wkp (volume : Measure ℝ) ⊤ 2 2) {t : ℝ} (ht : 0 ≤ t) :
    2 * (∫ s in (0 : ℝ)..t, (1 + s) * totalEnergy V (by omega)
        (waveSol 0 (mulWkp0L V hV) u₀ u₁ s) (waveSolDt 0 (mulWkp0L V hV) u₀ u₁ s)) =
      (∫ s in (0 : ℝ)..t, (1 + s) * ‖wkpValue1D 2 (waveSolDt 0 (mulWkp0L V hV) u₀ u₁ s)‖ ^ 2) +
        (∫ s in (0 : ℝ)..t, (1 + s) *
          ‖wkpIterDeriv1D 1 2 (by omega) (waveSolDt 0 (mulWkp0L V hV) u₀ u₁ s)‖ ^ 2) +
        (∫ s in (0 : ℝ)..t, (1 + s) *
          ‖wkpIterDeriv1D 1 2 (by omega) (waveSol 0 (mulWkp0L V hV) u₀ u₁ s)‖ ^ 2) +
        ∫ s in (0 : ℝ)..t, (1 + s) *
          ∫ x : ℝ, V x * (wkpValue1D 2 (waveSol 0 (mulWkp0L V hV) u₀ u₁ s) x) ^ 2 := by
  let P := mulWkp0L V hV
  let u := waveSol 0 P u₀ u₁
  let u_t := waveSolDt 0 P u₀ u₁
  have hu_c : ContinuousOn u (Set.Icc 0 t) :=
    (continuousOn_waveSol 0 P u₀ u₁).mono Set.Icc_subset_Ici_self
  have hut_c : ContinuousOn u_t (Set.Icc 0 t) :=
    (continuousOn_waveSolDt 0 P u₀ u₁).mono Set.Icc_subset_Ici_self
  have hwc : ContinuousOn (fun r : ℝ ↦ 1 + r) (Set.Icc 0 t) :=
    continuousOn_const.add continuousOn_id
  have i0 : IntervalIntegrable (fun s ↦ (1 + s) * ‖wkpValue1D 2 (u_t s)‖ ^ 2) volume 0 t :=
    (hwc.mul (((wkpValue1D 2).continuous.comp_continuousOn hut_c).norm.pow 2)
      ).intervalIntegrable_of_Icc ht
  have i1 : IntervalIntegrable (fun s ↦ (1 + s) *
      ‖wkpIterDeriv1D 1 2 (by omega) (u_t s)‖ ^ 2) volume 0 t :=
    (hwc.mul (((wkpIterDeriv1D 1 2 (by omega)).continuous.comp_continuousOn hut_c).norm.pow 2)
      ).intervalIntegrable_of_Icc ht
  have i2 : IntervalIntegrable (fun s ↦ (1 + s) *
      ‖wkpIterDeriv1D 1 2 (by omega) (u s)‖ ^ 2) volume 0 t :=
    (hwc.mul (((wkpIterDeriv1D 1 2 (by omega)).continuous.comp_continuousOn hu_c).norm.pow 2)
      ).intervalIntegrable_of_Icc ht
  have i3 : IntervalIntegrable (fun s ↦ (1 + s) *
      ∫ x : ℝ, V x * (wkpValue1D 2 (u s) x) ^ 2) volume 0 t :=
    (hwc.mul ((continuousOn_V_sq_comp V hV (continuousOn_waveSol 0 P u₀ u₁)
      (wkpValue1D 2)).mono Set.Icc_subset_Ici_self)).intervalIntegrable_of_Icc ht
  have hfn : (fun s ↦ 2 * ((1 + s) * totalEnergy V (by omega) (u s) (u_t s))) =
      fun s ↦ (1 + s) * ‖wkpValue1D 2 (u_t s)‖ ^ 2 +
        (1 + s) * ‖wkpIterDeriv1D 1 2 (by omega) (u_t s)‖ ^ 2 +
        (1 + s) * ‖wkpIterDeriv1D 1 2 (by omega) (u s)‖ ^ 2 +
        (1 + s) * ∫ x : ℝ, V x * (wkpValue1D 2 (u s) x) ^ 2 := by
    ext s; rw [totalEnergy_def]; ring
  rw [← intervalIntegral.integral_const_mul, hfn,
    intervalIntegral.integral_add ((i0.add i1).add i2) i3,
    intervalIntegral.integral_add (i0.add i1) i2, intervalIntegral.integral_add i0 i1]

/-! ### 2. Theorem 1.1, Remark 1.1, and Non-Vacuity Witness -/

/-- Weighted total energy bound `(1 + t)² E_u(t) ≤ C Q` in Theorem 1.1 (`main.tex:160`). -/
theorem theorem_1_1_energy_decay (V : ℝ → ℝ) (α : ℝ) (hV : SatisfiesV1 V α)
    (hSmall : α ^ 2 * realSupNorm V < 1)
    (u₀ u₁ : Wkp (volume : Measure ℝ) ⊤ 2 3)
    (hw : WeightedL2Condition V (by omega) u₀ u₁) {t : ℝ} (ht : 0 ≤ t) :
    (1 + t) ^ 2 * totalEnergy V (by omega) (waveSol 1 (mulWkp1L V hV.isBC1) u₀ u₁ t)
        (waveSolDt 1 (mulWkp1L V hV.isBC1) u₀ u₁ t) ≤
      fastDecayConst α (realSupNorm V) (realSupNorm (deriv V))
          (realSupNorm (iteratedDeriv 2 V)) *
        (‖u₀‖ ^ 2 + ‖u₁‖ ^ 2 + weightedL2NormSq V (by omega) u₀ u₁) := by
  let u₀2 := wkpLowerOrder1D 2 3 (by omega) u₀
  let u₁2 := wkpLowerOrder1D 2 3 (by omega) u₁
  let P0 := mulWkp0L V hV.isBC
  let u2 := waveSol 0 P0 u₀2 u₁2
  let ut2 := waveSolDt 0 P0 u₀2 u₁2
  have hw2 : WeightedL2Condition V (by omega) u₀2 u₁2 := weightedL2Condition_low2 hw
  rw [totalEnergy3_eq V hV.isBC1 u₀ u₁ ht]
  have h31 := totalEnergy_sq_weighted_le V hV.isBC u₀2 u₁2 ht
  have hsplit := weighted_totalEnergy_integral_split V hV.isBC u₀2 u₁2 ht
  have hK3 : ∫ s in (0 : ℝ)..t, (1 + s) * ‖wkpValue1D 2 (ut2 s)‖ ^ 2 ≤
      K3SqRep V (by omega) u₀ u₁ := by
    rw [← K3SqRep_low2 V u₀ u₁]; exact repaired_lemma31 V hV.isBC1 u₀2 u₁2 hw2 ht
  obtain ⟨_, _, hgrad_w, hV_w⟩ := repaired_lemma32 V α hV hSmall u₀ u₁ hw ht
  have h37 := estimate_3_7_weighted_grad_dt V α hV u₀2 u₁2 ht
  have hC2 := secondEnergy_integral_le_C2SqRep V hV.isBC2 u₀ u₁ hw ht
  have hV_grad_bd : ∫ s in (0 : ℝ)..t, ∫ x : ℝ, V x *
      (wkpIterDeriv1D 1 2 (by omega) (u2 s) x) ^ 2 ≤
      realSupNorm V * K1Sq V (by omega) u₀ u₁ := by
    rw [← K1Sq_low2 V u₀ u₁]
    exact integral_V_grad_sq_le_mul_K1Sq V hV.isBC1 u₀2 u₁2 hw2 ht
  have hα_bd : α ^ 2 * realSupNorm V * (∫ s in (0 : ℝ)..t, (1 + s) *
        ∫ x : ℝ, V x * (wkpValue1D 2 (u2 s) x) ^ 2) ≤
      α ^ 2 * realSupNorm V * (CStar V α *
        (E0SqRep V (by omega) u₀ u₁ + 2 * C2SqRep V (by omega) u₀ u₁)) :=
    mul_le_mul_of_nonneg_left (hV_w.trans (mul_le_mul_of_nonneg_left (by linarith)
      (CStar_pos hSmall).le)) (mul_nonneg (sq_nonneg α) (realSupNorm_nonneg V))
  have h2E_init : 2 * secondEnergy u₀2 u₁2 = 2 * I1Sq (by omega) u₀ u₁ := by
    rw [secondEnergy_def, ← I1Sq_low2 u₀ u₁, I1Sq_def]; ring
  have hV_d1u0 : ∫ x : ℝ, V x * (wkpIterDeriv1D 1 2 (by omega) u₀2 x) ^ 2 ≤
      realSupNorm V * (‖u₀‖ ^ 2 + ‖u₁‖ ^ 2 + weightedL2NormSq V (by omega) u₀ u₁) := by
    rw [show wkpIterDeriv1D 1 2 (by omega) u₀2 = wkpIterDeriv1D 1 3 (by omega) u₀ by
      dsimp only [u₀2]; rw [wkpIterDeriv1D_wkpLowerOrder1D]]
    have h1 := integral_V_sq_le_of_isBC hV.isBC (wkpIterDeriv1D 1 3 (by omega) u₀)
    have h2 : ‖wkpIterDeriv1D 1 3 (by omega) u₀‖ ^ 2 ≤ ‖u₀‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_wkpIterDeriv1D_le 1 3 (by omega) u₀) 2
    have hW := weightedL2NormSq_nonneg V (by omega : 2 ≤ 3) u₀ u₁
    have hM0 := realSupNorm_nonneg V
    nlinarith [sq_nonneg ‖u₁‖]
  have hLHS_consts : (1 + t) ^ 2 * totalEnergy V (by omega) (u2 t) (ut2 t) ≤
      totalEnergy V (by omega) u₀ u₁ + K3SqRep V (by omega) u₀ u₁ +
        2 * I1Sq (by omega) u₀ u₁ +
        (∫ x : ℝ, V x * (wkpIterDeriv1D 1 2 (by omega) u₀2 x) ^ 2) +
        realSupNorm V * K1Sq V (by omega) u₀ u₁ + 2 * C2SqRep V (by omega) u₀ u₁ +
        (1 + α ^ 2 * realSupNorm V * CStar V α + CStar V α) *
          (E0SqRep V (by omega) u₀ u₁ + 2 * C2SqRep V (by omega) u₀ u₁) := by
    rw [← totalEnergy_low2 V u₀ u₁]
    have hCStar_nn := (CStar_pos hSmall).le
    have h1 := mul_le_mul_of_nonneg_left (by
      dsimp only [u2, ut2, u₀2, u₁2] at hC2 ⊢; linarith :
      E0SqRep V (by omega) u₀ u₁ + 2 * ∫ s in (0 : ℝ)..t, secondEnergy (u2 s) (ut2 s) ≤
        E0SqRep V (by omega) u₀ u₁ + 2 * C2SqRep V (by omega) u₀ u₁) hCStar_nn
    dsimp only [u2, ut2, P0, u₀2, u₁2] at h31 hsplit hK3 hgrad_w hV_w h37 hC2 hV_grad_bd hα_bd
    dsimp only [u2, ut2, P0, u₀2, u₁2] at h2E_init h1 ⊢
    linarith
  let Q := ‖u₀‖ ^ 2 + ‖u₁‖ ^ 2 + weightedL2NormSq V (by omega) u₀ u₁
  let M₀ := realSupNorm V
  let M₁ := realSupNorm (deriv V)
  let M₂ := realSupNorm (iteratedDeriv 2 V)
  let pK1 := 4 + 3 * M₀ + 2 * (1 + M₁) ^ 2
  let pL0 := 1 + M₀ + M₂ ^ 2 + 4 * M₁ ^ 2 * pK1
  let pC2 := 2 * (1 + M₀ + (1 + M₁) ^ 2) + pL0 + 2 * (3 + 2 * M₀ + (1 / 2 : ℝ) * M₀ ^ 2 +
    2 * (1 + M₀ + (1 + M₁) ^ 2) + (2 + M₀) * pL0)
  let pE0 := 33 + 34 * M₀ + 3 * M₀ ^ 2 + (16 + 2 * M₀) * (1 + M₁) ^ 2
  have hQ_nn : 0 ≤ Q := by
    have := weightedL2NormSq_nonneg V (by omega : 2 ≤ 3) u₀ u₁
    have := sq_nonneg ‖u₀‖; have := sq_nonneg ‖u₁‖; linarith
  have hE0_bd : totalEnergy V (by omega) u₀ u₁ ≤ (1 / 2 : ℝ) * (1 + M₀) * Q := by
    have h := totalEnergy_le hV.isBC (by omega : 1 ≤ 3) u₀ u₁
    have hM0_nn := realSupNorm_nonneg V
    have hW := weightedL2NormSq_nonneg V (by omega : 2 ≤ 3) u₀ u₁
    nlinarith
  have hK3_bd : K3SqRep V (by omega) u₀ u₁ ≤ (7 + 7 * M₀ + 4 * (1 + M₁) ^ 2) * Q :=
    K3SqRep_le hV.isBC (by omega : 2 ≤ 3) u₀ u₁
  have h2I1_bd : 2 * I1Sq (by omega) u₀ u₁ ≤ 2 * Q := by
    have h := I1Sq_le (by omega : 2 ≤ 3) u₀ u₁
    have hW := weightedL2NormSq_nonneg V (by omega : 2 ≤ 3) u₀ u₁
    linarith
  have hMK1_bd : M₀ * K1Sq V (by omega) u₀ u₁ ≤ M₀ * pK1 * Q := by
    have h := mul_le_mul_of_nonneg_left (K1Sq_le hV.isBC (by omega : 2 ≤ 3) u₀ u₁)
      (realSupNorm_nonneg V)
    linarith
  have hC2_bd : C2SqRep V (by omega) u₀ u₁ ≤ pC2 * Q :=
    C2SqRep_le hV.isBC (by omega : 3 ≤ 3) u₀ u₁
  have hEC2_bd : E0SqRep V (by omega) u₀ u₁ + 2 * C2SqRep V (by omega) u₀ u₁ ≤
      (pE0 + 2 * pC2) * Q := by
    linarith [E0SqRep_le hV.isBC (by omega : 3 ≤ 3) u₀ u₁]
  have hEC2_nn : 0 ≤ E0SqRep V (by omega) u₀ u₁ + 2 * C2SqRep V (by omega) u₀ u₁ :=
    add_nonneg (E0SqRep_nonneg hV.nonneg (by omega) u₀ u₁)
      (mul_nonneg two_pos.le (C2SqRep_nonneg hV.nonneg (by omega) u₀ u₁))
  have hcoef_le : 1 + α ^ 2 * M₀ * CStar V α + CStar V α ≤ 4 + 2 * (1 - α ^ 2 * M₀)⁻¹ := by
    have hcs : CStar V α = (1 - α ^ 2 * M₀)⁻¹ := CStar_def V α
    have hpos : 0 < (1 - α ^ 2 * M₀)⁻¹ := inv_pos.mpr (by linarith)
    have hm : α ^ 2 * M₀ * (1 - α ^ 2 * M₀)⁻¹ ≤ 1 * (1 - α ^ 2 * M₀)⁻¹ :=
      mul_le_mul_of_nonneg_right hSmall.le hpos.le
    rw [hcs]
    linarith
  have hmul_EC2 : (1 + α ^ 2 * M₀ * CStar V α + CStar V α) *
        (E0SqRep V (by omega) u₀ u₁ + 2 * C2SqRep V (by omega) u₀ u₁) ≤
      (4 + 2 * (1 - α ^ 2 * M₀)⁻¹) * ((pE0 + 2 * pC2) * Q) :=
    mul_le_mul hcoef_le hEC2_bd hEC2_nn (by
      have hpos : 0 < (1 - α ^ 2 * M₀)⁻¹ := inv_pos.mpr (by linarith); positivity)
  rw [fastDecayConst_def]
  change (1 + t) ^ 2 * totalEnergy V (by omega) (u2 t) (ut2 t) ≤ _
  dsimp only [Q, M₀, M₁, M₂, pK1, pL0, pC2, pE0] at hE0_bd hK3_bd h2I1_bd hMK1_bd hC2_bd hmul_EC2
  linarith

/-- Weighted `L²` bound `(1 + t) ‖u(t)‖² ≤ C Q` in Theorem 1.1 (`main.tex:161`). -/
theorem theorem_1_1_L2_decay (V : ℝ → ℝ) (α : ℝ) (hV : SatisfiesV1 V α)
    (hSmall : α ^ 2 * realSupNorm V < 1)
    (u₀ u₁ : Wkp (volume : Measure ℝ) ⊤ 2 3)
    (hw : WeightedL2Condition V (by omega) u₀ u₁) {t : ℝ} (ht : 0 ≤ t) :
    (1 + t) * ‖wkpValue1D 3 (waveSol 1 (mulWkp1L V hV.isBC1) u₀ u₁ t)‖ ^ 2 ≤
      fastDecayConst α (realSupNorm V) (realSupNorm (deriv V))
          (realSupNorm (iteratedDeriv 2 V)) *
        (‖u₀‖ ^ 2 + ‖u₁‖ ^ 2 + weightedL2NormSq V (by omega) u₀ u₁) := by
  let u₀2 := wkpLowerOrder1D 2 3 (by omega) u₀
  let u₁2 := wkpLowerOrder1D 2 3 (by omega) u₁
  let u2 := waveSol 0 (mulWkp0L V hV.isBC) u₀2 u₁2
  let ut2 := waveSolDt 0 (mulWkp0L V hV.isBC) u₀2 u₁2
  obtain ⟨_, hL2, _, _⟩ := repaired_lemma32 V α hV hSmall u₀ u₁ hw ht
  have hC2 := secondEnergy_integral_le_C2SqRep V hV.isBC2 u₀ u₁ hw ht
  let Q := ‖u₀‖ ^ 2 + ‖u₁‖ ^ 2 + weightedL2NormSq V (by omega) u₀ u₁
  let M₀ := realSupNorm V
  let M₁ := realSupNorm (deriv V)
  let M₂ := realSupNorm (iteratedDeriv 2 V)
  let pK1 := 4 + 3 * M₀ + 2 * (1 + M₁) ^ 2
  let pL0 := 1 + M₀ + M₂ ^ 2 + 4 * M₁ ^ 2 * pK1
  let pC2 := 2 * (1 + M₀ + (1 + M₁) ^ 2) + pL0 + 2 * (3 + 2 * M₀ + (1 / 2 : ℝ) * M₀ ^ 2 +
    2 * (1 + M₀ + (1 + M₁) ^ 2) + (2 + M₀) * pL0)
  let pE0 := 33 + 34 * M₀ + 3 * M₀ ^ 2 + (16 + 2 * M₀) * (1 + M₁) ^ 2
  let pBase := (1 / 2 : ℝ) * (1 + M₀) + (7 + 7 * M₀ + 4 * (1 + M₁) ^ 2) + 2 + M₀ + M₀ * pK1 +
    2 * pC2
  have hEC2_bd : E0SqRep V (by omega) u₀ u₁ + 2 * C2SqRep V (by omega) u₀ u₁ ≤
      (pE0 + 2 * pC2) * Q := by
    dsimp only [Q, M₀, M₁, M₂, pE0, pC2, pL0, pK1]
    linarith [E0SqRep_le hV.isBC (by omega : 3 ≤ 3) u₀ u₁,
      C2SqRep_le hV.isBC (by omega : 3 ≤ 3) u₀ u₁]
  have hval : ‖wkpValue1D 3 (waveSol 1 (mulWkp1L V hV.isBC1) u₀ u₁ t)‖ ^ 2 =
      ‖wkpValue1D 2 (u2 t)‖ ^ 2 := by
    change ‖wkpValue1D (1 + 2) (waveSol 1 (mulWkp1L V hV.isBC1) u₀ u₁ t)‖ ^ 2 = _
    rw [waveSol3_val_eq V hV.isBC1 u₀ u₁ ht]
  rw [hval, fastDecayConst_def]
  have hQ_nn : 0 ≤ Q := by
    have := weightedL2NormSq_nonneg V (by omega : 2 ≤ 3) u₀ u₁
    have := sq_nonneg ‖u₀‖; have := sq_nonneg ‖u₁‖; linarith
  have hM0 : 0 ≤ M₀ := realSupNorm_nonneg V
  have hM1 : 0 ≤ M₁ := realSupNorm_nonneg (deriv V)
  have hM2 : 0 ≤ M₂ := realSupNorm_nonneg (iteratedDeriv 2 V)
  have hinv : 0 < (1 - α ^ 2 * M₀)⁻¹ := inv_pos.mpr (by dsimp only [M₀]; linarith)
  have h4 : (4 : ℝ) ≤ 4 + 2 * (1 - α ^ 2 * M₀)⁻¹ := by linarith
  have hpoly_nn : 0 ≤ pE0 + 2 * pC2 := by
    dsimp only [pE0, pC2, pL0, pK1]; positivity
  have hmul : 4 * (E0SqRep V (by omega) u₀ u₁ + 2 * C2SqRep V (by omega) u₀ u₁) ≤
      (4 + 2 * (1 - α ^ 2 * M₀)⁻¹) * ((pE0 + 2 * pC2) * Q) := by
    calc 4 * (E0SqRep V (by omega) u₀ u₁ + 2 * C2SqRep V (by omega) u₀ u₁)
        ≤ 4 * ((pE0 + 2 * pC2) * Q) := by linarith
      _ ≤ (4 + 2 * (1 - α ^ 2 * M₀)⁻¹) * ((pE0 + 2 * pC2) * Q) :=
          mul_le_mul_of_nonneg_right h4 (mul_nonneg hpoly_nn hQ_nn)
  have hpBase_nn : 0 ≤ pBase := by
    dsimp only [pBase, pC2, pL0, pK1]; positivity
  have hpBaseQ_nn : 0 ≤ pBase * Q := mul_nonneg hpBase_nn hQ_nn
  dsimp only [u2, ut2, u₀2, u₁2] at hL2 hC2
  dsimp only [Q, M₀, M₁, M₂, pBase, pE0, pC2, pL0, pK1] at hmul hpBaseQ_nn
  linarith

/-- **Theorem 1.1** (`main.tex:156–163`): under `(V.1)` and `α² ‖V‖_∞ < 1`, for `u₀, u₁ ∈ H³(ℝ)`
satisfying `(u₀ + u₁ - Δu₁) / √V ∈ L²(ℝ)`, the strong solution `u` satisfies both
`E_u(t) ≤ C(α, ‖V‖_∞, ‖V'‖_∞, ‖V''‖_∞) Q (1 + t)⁻²` and
`‖u(t)‖² ≤ C(α, ‖V‖_∞, ‖V'‖_∞, ‖V''‖_∞) Q (1 + t)⁻¹` for all `t ≥ 0`. -/
theorem theorem_1_1 (V : ℝ → ℝ) (α : ℝ) (hV : SatisfiesV1 V α)
    (hSmall : α ^ 2 * realSupNorm V < 1)
    (u₀ u₁ : Wkp (volume : Measure ℝ) ⊤ 2 3)
    (hw : WeightedL2Condition V (by omega) u₀ u₁) :
    0 < fastDecayConst α (realSupNorm V) (realSupNorm (deriv V))
        (realSupNorm (iteratedDeriv 2 V)) ∧
      ∀ {t : ℝ}, 0 ≤ t →
        totalEnergy V (by omega) (waveSol 1 (mulWkp1L V hV.isBC1) u₀ u₁ t)
            (waveSolDt 1 (mulWkp1L V hV.isBC1) u₀ u₁ t) ≤
          fastDecayConst α (realSupNorm V) (realSupNorm (deriv V))
              (realSupNorm (iteratedDeriv 2 V)) *
            (‖u₀‖ ^ 2 + ‖u₁‖ ^ 2 + weightedL2NormSq V (by omega) u₀ u₁) *
            ((1 + t) ^ 2)⁻¹ ∧
        ‖wkpValue1D 3 (waveSol 1 (mulWkp1L V hV.isBC1) u₀ u₁ t)‖ ^ 2 ≤
          fastDecayConst α (realSupNorm V) (realSupNorm (deriv V))
              (realSupNorm (iteratedDeriv 2 V)) *
            (‖u₀‖ ^ 2 + ‖u₁‖ ^ 2 + weightedL2NormSq V (by omega) u₀ u₁) * (1 + t)⁻¹ := by
  refine ⟨fastDecayConst_pos (realSupNorm_nonneg V) hSmall, fun {t} ht ↦ ?_⟩
  have h1t : 0 < 1 + t := by linarith
  have h1t2 : 0 < (1 + t) ^ 2 := by positivity
  refine ⟨?_, ?_⟩
  · rw [le_mul_inv_iff₀ h1t2, mul_comm _ ((1 + t) ^ 2)]
    exact theorem_1_1_energy_decay V α hV hSmall u₀ u₁ hw ht
  · rw [le_mul_inv_iff₀ h1t, mul_comm _ (1 + t)]
    exact theorem_1_1_L2_decay V α hV hSmall u₀ u₁ hw ht

/-- **Remark 1.1** (`main.tex:165–166`): for compactly supported `C³(ℝ)` initial data
`(f₀, f₁)`, `WeightedL2Condition` holds automatically and both decay estimates of Theorem 1.1
hold for all `t ≥ 0`. -/
theorem theorem_1_1_compact_support (V : ℝ → ℝ) (α : ℝ) (hV : SatisfiesV1 V α)
    (hSmall : α ^ 2 * realSupNorm V < 1) {f₀ f₁ : ℝ → ℝ}
    (hf₀ : ContDiff ℝ 3 f₀) (hs₀ : HasCompactSupport f₀)
    (hf₁ : ContDiff ℝ 3 f₁) (hs₁ : HasCompactSupport f₁) :
    let u₀ := wkpOfContDiff1D 3 hf₀ (memLp_iteratedDeriv_of_contDiff_hasCompactSupport hf₀ hs₀)
    let u₁ := wkpOfContDiff1D 3 hf₁ (memLp_iteratedDeriv_of_contDiff_hasCompactSupport hf₁ hs₁)
    0 < fastDecayConst α (realSupNorm V) (realSupNorm (deriv V))
        (realSupNorm (iteratedDeriv 2 V)) ∧
      ∀ {t : ℝ}, 0 ≤ t →
        totalEnergy V (by omega) (waveSol 1 (mulWkp1L V hV.isBC1) u₀ u₁ t)
            (waveSolDt 1 (mulWkp1L V hV.isBC1) u₀ u₁ t) ≤
          fastDecayConst α (realSupNorm V) (realSupNorm (deriv V))
              (realSupNorm (iteratedDeriv 2 V)) *
            (‖u₀‖ ^ 2 + ‖u₁‖ ^ 2 + weightedL2NormSq V (by omega) u₀ u₁) *
            ((1 + t) ^ 2)⁻¹ ∧
        ‖wkpValue1D 3 (waveSol 1 (mulWkp1L V hV.isBC1) u₀ u₁ t)‖ ^ 2 ≤
          fastDecayConst α (realSupNorm V) (realSupNorm (deriv V))
              (realSupNorm (iteratedDeriv 2 V)) *
            (‖u₀‖ ^ 2 + ‖u₁‖ ^ 2 + weightedL2NormSq V (by omega) u₀ u₁) * (1 + t)⁻¹ :=
  theorem_1_1 V α hV hSmall _ _
    (weightedL2Condition_of_contDiff_hasCompactSupport hV.isBC.continuous
      hV.pos (by omega : 2 ≤ 3) hf₀ hs₀ hf₁ hs₁)

/-- Joint intended-domain non-vacuity witness for Theorem 1.1: the non-constant short-range
polynomial-decay potential `V(x) = (1/2) (1 + x²)^{-1/2}` (`α = 1`, `α² ‖V‖_∞ = 1/2 < 1`)
paired with the Gaussian initial data `u₀ = u₁ = exp (-x²) ∈ W^{3,2}(ℝ)` satisfies every
hypothesis of Theorem 1.1 simultaneously and obeys the fast decay conclusions for all `t ≥ 0`. -/
theorem theorem_1_1_polyDecay_gaussian_witness :
    let V := polyDecayPotential (1 / 2) 1
    let α : ℝ := 1
    let hV : SatisfiesV1 V α := satisfiesV1_polyDecayPotential (by norm_num) one_pos
    let u₀ := gaussianWkp 3
    let u₁ := gaussianWkp 3
    α ^ 2 * realSupNorm V < 1 ∧ WeightedL2Condition V (by omega) u₀ u₁ ∧
      u₀ ≠ 0 ∧ (∃ x y : ℝ, V x ≠ V y) ∧
      ∀ {t : ℝ}, 0 ≤ t →
        totalEnergy V (by omega) (waveSol 1 (mulWkp1L V hV.isBC1) u₀ u₁ t)
            (waveSolDt 1 (mulWkp1L V hV.isBC1) u₀ u₁ t) ≤
          fastDecayConst α (realSupNorm V) (realSupNorm (deriv V))
              (realSupNorm (iteratedDeriv 2 V)) *
            (‖u₀‖ ^ 2 + ‖u₁‖ ^ 2 + weightedL2NormSq V (by omega) u₀ u₁) *
            ((1 + t) ^ 2)⁻¹ ∧
        ‖wkpValue1D 3 (waveSol 1 (mulWkp1L V hV.isBC1) u₀ u₁ t)‖ ^ 2 ≤
          fastDecayConst α (realSupNorm V) (realSupNorm (deriv V))
              (realSupNorm (iteratedDeriv 2 V)) *
            (‖u₀‖ ^ 2 + ‖u₁‖ ^ 2 + weightedL2NormSq V (by omega) u₀ u₁) * (1 + t)⁻¹ := by
  let V := polyDecayPotential (1 / 2) 1
  have hV : SatisfiesV1 V 1 := satisfiesV1_polyDecayPotential (by norm_num) one_pos
  have hSmall : (1 : ℝ) ^ 2 * realSupNorm V < 1 := by
    rw [alpha_sq_realSupNorm_polyDecayPotential_lt_one_iff (by norm_num) zero_le_one]; norm_num
  have hw := weightedL2Condition_polyDecay_gaussian (by norm_num : (0 : ℝ) < 1 / 2) one_pos
  have hne_V : ∃ x y : ℝ, V x ≠ V y := ⟨0, 1, by
    dsimp only [V]
    rw [polyDecayPotential_def, polyDecayPotential_def]
    have hlt : (1 + (1 : ℝ) ^ 2) ^ (-(1 / 2 : ℝ)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
    have h0 : (1 / 2 : ℝ) * (1 + (0 : ℝ) ^ 2) ^ (-(1 / 2 : ℝ)) = 1 / 2 := by norm_num
    exact ne_of_gt (by linarith)⟩
  exact ⟨hSmall, hw, gaussianWkp_ne_zero 3, hne_V,
    (theorem_1_1 V 1 hV hSmall (gaussianWkp 3) (gaussianWkp 3) hw).2⟩

end Papers.arxiv_2412_03091
