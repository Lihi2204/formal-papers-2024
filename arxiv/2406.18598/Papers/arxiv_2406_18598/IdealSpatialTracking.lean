module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hossein Safi, Mohammad Taghi Dabiri, Julian
   Cheng, Iman Tavakkolnia, Harald Haas, "CubeSat-Enabled Free-Space Optics: Joint Data
   Communication and Fine Beam Tracking", arXiv:2406.18598 (v1),
   https://arxiv.org/abs/2406.18598v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_18598.ChannelModel

/-!
# Ideal Spatial Beam Tracking (`\eqref{f5}`–`\eqref{f8}`)

Formalizes Section III.A.2 of Safi, Dabiri, Cheng, Tavakkolnia, and Haas (`arXiv:2406.18598v1`)
under standard Lean axioms, covering the active-slot averaged tracking statistic `r''_{ij}`
(`\eqref{f6}`), its effective noise variance (`\eqref{f7}`), and the equivalence between joint
Gaussian maximum-likelihood angle-of-arrival estimation (`\eqref{f5}`) and negative
log-likelihood minimization (`\eqref{f8}`).

## Main declarations

- `Papers.arxiv_2406_18598.onesCount`: active-bit count `m = ∑_{k=1}^L s[k]`.
- `Papers.arxiv_2406_18598.idealTrackingStat`, `idealTrackingNoiseVar`,
  `idealTrackingStat_eq_signal_add_noise`, and `idealTrackingNoiseVar_eq`: active-slot tracking
  statistic `r''_{ij}` (`\eqref{f6}`) and noise variance (`\eqref{f7}`).
- `Papers.arxiv_2406_18598.idealTrackingLikelihood`, `idealTrackingObj`, and
  `ideal_spatial_tracking_ml_iff`: equivalence between maximizing the joint tracking likelihood
  (`\eqref{f5}`) and minimizing the negative log-likelihood objective (`\eqref{f8}`).

## Source correspondence

- `CubeSat_data_detection.tex` (`arXiv:2406.18598v1`), Section III.A.2 (`\subsubsection{Ideal
  Spatial Tracking}`), equations `\eqref{f5}`, `\eqref{f6}`, `\eqref{f7}`, and `\eqref{f8}`.
-/

namespace Papers.arxiv_2406_18598

open MeasureTheory ProbabilityTheory Real

public section

/-- Number of transmitted `"1"` bits `m = ∑_{k=1}^L s[k]` in an observation window of length `L`. -/
def onesCount {L : ℕ} (s : Fin L → ℝ) : ℝ :=
  ∑ k : Fin L, s k

theorem onesCount_def {L : ℕ} (s : Fin L → ℝ) :
    onesCount s = ∑ k : Fin L, s k := by
  unfold onesCount; rfl

/-- Sufficient tracking statistic `r''_{ij} = m⁻¹ ∑_{k=1}^L r_{ij}[k] s[k]` (`\eqref{f6}`). -/
noncomputable def idealTrackingStat {L : ℕ} (r : Fin L → ℝ) (s : Fin L → ℝ) : ℝ :=
  (onesCount s)⁻¹ * ∑ k : Fin L, r k * s k

theorem idealTrackingStat_def {L : ℕ} (r : Fin L → ℝ) (s : Fin L → ℝ) :
    idealTrackingStat r s = (onesCount s)⁻¹ * ∑ k : Fin L, r k * s k := by
  unfold idealTrackingStat; rfl

/-- Effective tracking noise variance `σ_{n_{ij}''}^2 = (σ_s^2 h_{ij} + σ_0^2) / m`
(`\eqref{f7}`). -/
noncomputable def idealTrackingNoiseVar (σ_s_sq σ_0_sq h_ij m : ℝ) : ℝ :=
  (σ_s_sq * h_ij + σ_0_sq) / m

theorem idealTrackingNoiseVar_def (σ_s_sq σ_0_sq h_ij m : ℝ) :
    idealTrackingNoiseVar σ_s_sq σ_0_sq h_ij m = (σ_s_sq * h_ij + σ_0_sq) / m := by
  unfold idealTrackingNoiseVar; rfl

/-- Signal-plus-noise decomposition `r''_{ij} = μ h_{ij} + n''_{ij}` (`\eqref{f6}`) for any
binary OOK symbol sequence `s[k] ∈ {0, 1}` with `m = ∑_k s[k] ≠ 0`. -/
theorem idealTrackingStat_eq_signal_add_noise {L : ℕ} {h_ij μ : ℝ}
    {s : Fin L → ℝ} (hs : ∀ k, s k = 0 ∨ s k = 1) (hm : onesCount s ≠ 0)
    (n : Fin L → ℝ) :
    idealTrackingStat (fun k ↦ receivedPhotocurrent h_ij μ (s k) (n k)) s =
      μ * h_ij + idealTrackingStat n s := by
  rw [idealTrackingStat_def, idealTrackingStat_def]
  have hsum : (∑ k : Fin L, receivedPhotocurrent h_ij μ (s k) (n k) * s k) =
      μ * h_ij * onesCount s + ∑ k : Fin L, n k * s k := by
    rw [onesCount_def, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [receivedPhotocurrent_def]
    rcases hs k with hk | hk <;> rw [hk] <;> ring
  rw [hsum, mul_add,
    show (onesCount s)⁻¹ * (μ * h_ij * onesCount s) =
      μ * h_ij * ((onesCount s)⁻¹ * onesCount s) by ring,
    inv_mul_cancel₀ hm, mul_one]

/-- Effective variance `(1 / m^2) ∑_k σ_{ij,k}^2 s[k]^2 = (σ_s^2 h_{ij} + σ_0^2) / m`
(`\eqref{f7}`) of the averaged tracking noise `n''_{ij}` for binary OOK symbols. -/
theorem idealTrackingNoiseVar_eq {L : ℕ} {σ_s_sq σ_0_sq h_ij : ℝ}
    {s : Fin L → ℝ} (hs : ∀ k, s k = 0 ∨ s k = 1) (hm : onesCount s ≠ 0) :
    (onesCount s)⁻¹ ^ 2 * ∑ k : Fin L, symbolNoiseVar σ_s_sq σ_0_sq h_ij (s k) * (s k) ^ 2 =
      idealTrackingNoiseVar σ_s_sq σ_0_sq h_ij (onesCount s) := by
  have hsum : (∑ k : Fin L, symbolNoiseVar σ_s_sq σ_0_sq h_ij (s k) * (s k) ^ 2) =
      (σ_s_sq * h_ij + σ_0_sq) * onesCount s := by
    rw [onesCount_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rcases hs k with hk | hk
    · rw [hk, symbolNoiseVar_zero]
      ring
    · rw [hk, symbolNoiseVar_one]
      ring
  rw [hsum, idealTrackingNoiseVar_def]
  field_simp [hm]

/-- Joint Gaussian likelihood `∏_{i=1}^{N_a} ∏_{j=1}^{N_a} p(r''_{ij} | h_{ij}, m; θ_x, θ_y)`
for ideal ML spatial beam tracking (`\eqref{f5}`). -/
noncomputable def idealTrackingLikelihood (N_a : ℕ) (w_a w_f σ_I f_c h_1 μ σ_s_sq σ_0_sq m : ℝ)
    (r'' : Fin N_a → Fin N_a → ℝ) (θ_x θ_y : ℝ) : ℝ :=
  ∏ i : Fin N_a, ∏ j : Fin N_a,
    gaussianPDFReal
      (μ * h_1 * apdCouplingCoeff N_a w_a w_f σ_I f_c θ_x θ_y (i.val + 1) (j.val + 1))
      (Real.toNNReal
        (idealTrackingNoiseVar σ_s_sq σ_0_sq
          (h_1 * apdCouplingCoeff N_a w_a w_f σ_I f_c θ_x θ_y (i.val + 1) (j.val + 1)) m))
      (r'' i j)

theorem idealTrackingLikelihood_def (N_a : ℕ) (w_a w_f σ_I f_c h_1 μ σ_s_sq σ_0_sq m : ℝ)
    (r'' : Fin N_a → Fin N_a → ℝ) (θ_x θ_y : ℝ) :
    idealTrackingLikelihood N_a w_a w_f σ_I f_c h_1 μ σ_s_sq σ_0_sq m r'' θ_x θ_y =
      ∏ i : Fin N_a, ∏ j : Fin N_a,
        gaussianPDFReal
          (μ * h_1 * apdCouplingCoeff N_a w_a w_f σ_I f_c θ_x θ_y (i.val + 1) (j.val + 1))
          (Real.toNNReal
            (idealTrackingNoiseVar σ_s_sq σ_0_sq
              (h_1 * apdCouplingCoeff N_a w_a w_f σ_I f_c θ_x θ_y (i.val + 1) (j.val + 1)) m))
          (r'' i j) := by
  unfold idealTrackingLikelihood; rfl

/-- Objective function minimized in `\eqref{f8}` for ideal ML spatial beam tracking. -/
noncomputable def idealTrackingObj (N_a : ℕ) (w_a w_f σ_I f_c h_1 μ σ_s_sq σ_0_sq m : ℝ)
    (r'' : Fin N_a → Fin N_a → ℝ) (θ_x θ_y : ℝ) : ℝ :=
  ∑ i : Fin N_a, ∑ j : Fin N_a,
    ((1 / m) *
        Real.log
          ((σ_s_sq * h_1 *
              apdCouplingCoeff N_a w_a w_f σ_I f_c θ_x θ_y (i.val + 1) (j.val + 1) +
            σ_0_sq) / m) +
      (r'' i j -
          μ * h_1 *
            apdCouplingCoeff N_a w_a w_f σ_I f_c θ_x θ_y (i.val + 1) (j.val + 1)) ^ 2 /
        (σ_s_sq * h_1 *
            apdCouplingCoeff N_a w_a w_f σ_I f_c θ_x θ_y (i.val + 1) (j.val + 1) +
          σ_0_sq))

theorem idealTrackingObj_def (N_a : ℕ) (w_a w_f σ_I f_c h_1 μ σ_s_sq σ_0_sq m : ℝ)
    (r'' : Fin N_a → Fin N_a → ℝ) (θ_x θ_y : ℝ) :
    idealTrackingObj N_a w_a w_f σ_I f_c h_1 μ σ_s_sq σ_0_sq m r'' θ_x θ_y =
      ∑ i : Fin N_a, ∑ j : Fin N_a,
        ((1 / m) *
            Real.log
              ((σ_s_sq * h_1 *
                  apdCouplingCoeff N_a w_a w_f σ_I f_c θ_x θ_y (i.val + 1) (j.val + 1) +
                σ_0_sq) / m) +
          (r'' i j -
              μ * h_1 *
                apdCouplingCoeff N_a w_a w_f σ_I f_c θ_x θ_y (i.val + 1) (j.val + 1)) ^ 2 /
            (σ_s_sq * h_1 *
                apdCouplingCoeff N_a w_a w_f σ_I f_c θ_x θ_y (i.val + 1) (j.val + 1) +
              σ_0_sq)) := by
  unfold idealTrackingObj; rfl

private lemma neg_two_mul_log_idealTrackingLikelihood {N_a : ℕ}
    {w_a w_f σ_I f_c h_1 μ σ_s_sq σ_0_sq m : ℝ}
    (hm : 0 < m) (hσ0 : 0 < σ_0_sq) (hσs : 0 ≤ σ_s_sq) (hh1 : 0 ≤ h_1)
    (hw : w_f ≤ w_a) (hσI : 0 < σ_I)
    (r'' : Fin N_a → Fin N_a → ℝ) (θ_x θ_y : ℝ) :
    -2 * Real.log (idealTrackingLikelihood N_a w_a w_f σ_I f_c h_1 μ σ_s_sq σ_0_sq m r'' θ_x θ_y) =
      (N_a : ℝ) ^ 2 * Real.log (2 * Real.pi) +
        m * idealTrackingObj N_a w_a w_f σ_I f_c h_1 μ σ_s_sq σ_0_sq m r'' θ_x θ_y := by
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have hfactor_pos : ∀ (i j : Fin N_a),
      0 < gaussianPDFReal
        (μ * h_1 * apdCouplingCoeff N_a w_a w_f σ_I f_c θ_x θ_y (i.val + 1) (j.val + 1))
        (Real.toNNReal
          (idealTrackingNoiseVar σ_s_sq σ_0_sq
            (h_1 * apdCouplingCoeff N_a w_a w_f σ_I f_c θ_x θ_y (i.val + 1) (j.val + 1)) m))
        (r'' i j) := by
    intro i j
    have hc2 : 0 ≤ apdCouplingCoeff N_a w_a w_f σ_I f_c θ_x θ_y (i.val + 1) (j.val + 1) :=
      apdCouplingCoeff_nonneg hw hσI (i.val + 1) (j.val + 1)
    have hvar_pos : 0 < idealTrackingNoiseVar σ_s_sq σ_0_sq
        (h_1 * apdCouplingCoeff N_a w_a w_f σ_I f_c θ_x θ_y (i.val + 1) (j.val + 1)) m := by
      rw [idealTrackingNoiseVar_def]
      apply div_pos _ hm
      nlinarith [mul_nonneg hh1 hc2]
    apply gaussianPDFReal_pos
    intro hv
    have : (Real.toNNReal (idealTrackingNoiseVar σ_s_sq σ_0_sq
        (h_1 * apdCouplingCoeff N_a w_a w_f σ_I f_c θ_x θ_y (i.val + 1) (j.val + 1)) m) : ℝ) =
        0 := congrArg NNReal.toReal hv
    rw [Real.coe_toNNReal _ hvar_pos.le] at this
    linarith
  have hlog_prod :
      Real.log (idealTrackingLikelihood N_a w_a w_f σ_I f_c h_1 μ σ_s_sq σ_0_sq m r'' θ_x θ_y) =
      ∑ i : Fin N_a, ∑ j : Fin N_a,
        Real.log (gaussianPDFReal
          (μ * h_1 * apdCouplingCoeff N_a w_a w_f σ_I f_c θ_x θ_y (i.val + 1) (j.val + 1))
          (Real.toNNReal
            (idealTrackingNoiseVar σ_s_sq σ_0_sq
              (h_1 * apdCouplingCoeff N_a w_a w_f σ_I f_c θ_x θ_y (i.val + 1) (j.val + 1)) m))
          (r'' i j)) := by
    rw [idealTrackingLikelihood_def,
      Real.log_prod fun i _ ↦ (Finset.prod_pos fun j _ ↦ hfactor_pos i j).ne']
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact Real.log_prod fun j _ ↦ (hfactor_pos i j).ne'
  rw [hlog_prod, Finset.mul_sum, idealTrackingObj_def, Finset.mul_sum]
  have hconst : (N_a : ℝ) ^ 2 * Real.log (2 * Real.pi) =
      ∑ _i : Fin N_a, ∑ _j : Fin N_a, Real.log (2 * Real.pi) := by
    simp [sq, mul_assoc]
  rw [hconst, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  set c2 : ℝ := apdCouplingCoeff N_a w_a w_f σ_I f_c θ_x θ_y (i.val + 1) (j.val + 1)
  have hc2 : 0 ≤ c2 := apdCouplingCoeff_nonneg hw hσI (i.val + 1) (j.val + 1)
  have hnum_pos : 0 < σ_s_sq * h_1 * c2 + σ_0_sq := by nlinarith [mul_nonneg hh1 hc2]
  have hvar_pos : 0 < idealTrackingNoiseVar σ_s_sq σ_0_sq (h_1 * c2) m := by
    rw [idealTrackingNoiseVar_def]
    have hmul : σ_s_sq * (h_1 * c2) + σ_0_sq = σ_s_sq * h_1 * c2 + σ_0_sq := by ring
    rw [hmul]
    exact div_pos hnum_pos hm
  rw [gaussianPDFReal_def, Real.coe_toNNReal _ hvar_pos.le]
  have hs_ne : Real.sqrt (2 * Real.pi * idealTrackingNoiseVar σ_s_sq σ_0_sq (h_1 * c2) m) ≠ 0 :=
    (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [Real.log_mul (inv_ne_zero hs_ne) (Real.exp_ne_zero _), Real.log_inv, Real.log_exp,
    Real.log_sqrt (by positivity), Real.log_mul h2pi_pos.ne' hvar_pos.ne',
    idealTrackingNoiseVar_def]
  have hmul_assoc : σ_s_sq * (h_1 * c2) + σ_0_sq = σ_s_sq * h_1 * c2 + σ_0_sq := by ring
  rw [hmul_assoc]
  have hquad : -2 * (-(r'' i j - μ * h_1 * c2) ^ 2 / (2 * ((σ_s_sq * h_1 * c2 + σ_0_sq) / m))) =
      m * ((r'' i j - μ * h_1 * c2) ^ 2 / (σ_s_sq * h_1 * c2 + σ_0_sq)) := by
    field_simp [hm.ne', hnum_pos.ne']
  have hlog_term : m * ((1 / m) * Real.log ((σ_s_sq * h_1 * c2 + σ_0_sq) / m)) =
      Real.log ((σ_s_sq * h_1 * c2 + σ_0_sq) / m) := by
    field_simp [hm.ne']
  linarith

/-- Equivalence between maximizing the joint tracking likelihood (`\eqref{f5}`) and minimizing the
negative log-likelihood objective (`\eqref{f8}`). -/
theorem ideal_spatial_tracking_ml_iff {N_a : ℕ} {w_a w_f σ_I f_c h_1 μ σ_s_sq σ_0_sq m : ℝ}
    (hm : 0 < m) (hσ0 : 0 < σ_0_sq) (hσs : 0 ≤ σ_s_sq) (hh1 : 0 ≤ h_1)
    (hw : w_f ≤ w_a) (hσI : 0 < σ_I)
    (r'' : Fin N_a → Fin N_a → ℝ) (θ_x1 θ_y1 θ_x2 θ_y2 : ℝ) :
    idealTrackingLikelihood N_a w_a w_f σ_I f_c h_1 μ σ_s_sq σ_0_sq m r'' θ_x1 θ_y1 ≤
      idealTrackingLikelihood N_a w_a w_f σ_I f_c h_1 μ σ_s_sq σ_0_sq m r'' θ_x2 θ_y2 ↔
    idealTrackingObj N_a w_a w_f σ_I f_c h_1 μ σ_s_sq σ_0_sq m r'' θ_x2 θ_y2 ≤
      idealTrackingObj N_a w_a w_f σ_I f_c h_1 μ σ_s_sq σ_0_sq m r'' θ_x1 θ_y1 := by
  have hlik_pos : ∀ θ_x θ_y,
      0 < idealTrackingLikelihood N_a w_a w_f σ_I f_c h_1 μ σ_s_sq σ_0_sq m r'' θ_x θ_y := by
    intro θ_x θ_y
    rw [idealTrackingLikelihood_def]
    refine Finset.prod_pos fun i _ ↦ Finset.prod_pos fun j _ ↦ ?_
    have hc2 : 0 ≤ apdCouplingCoeff N_a w_a w_f σ_I f_c θ_x θ_y (i.val + 1) (j.val + 1) :=
      apdCouplingCoeff_nonneg hw hσI (i.val + 1) (j.val + 1)
    have hvar_pos : 0 < idealTrackingNoiseVar σ_s_sq σ_0_sq
        (h_1 * apdCouplingCoeff N_a w_a w_f σ_I f_c θ_x θ_y (i.val + 1) (j.val + 1)) m := by
      rw [idealTrackingNoiseVar_def]
      apply div_pos _ hm
      nlinarith [mul_nonneg hh1 hc2]
    apply gaussianPDFReal_pos
    intro hv
    have : (Real.toNNReal (idealTrackingNoiseVar σ_s_sq σ_0_sq
        (h_1 * apdCouplingCoeff N_a w_a w_f σ_I f_c θ_x θ_y (i.val + 1) (j.val + 1)) m) : ℝ) =
        0 := congrArg NNReal.toReal hv
    rw [Real.coe_toNNReal _ hvar_pos.le] at this
    linarith
  rw [← Real.log_le_log_iff (hlik_pos θ_x1 θ_y1) (hlik_pos θ_x2 θ_y2)]
  have hid1 := neg_two_mul_log_idealTrackingLikelihood (f_c := f_c) (μ := μ)
    hm hσ0 hσs hh1 hw hσI r'' θ_x1 θ_y1
  have hid2 := neg_two_mul_log_idealTrackingLikelihood (f_c := f_c) (μ := μ)
    hm hσ0 hσs hh1 hw hσI r'' θ_x2 θ_y2
  constructor
  · intro hle
    have hmul_le : m * idealTrackingObj N_a w_a w_f σ_I f_c h_1 μ σ_s_sq σ_0_sq m r'' θ_x2 θ_y2 ≤
        m * idealTrackingObj N_a w_a w_f σ_I f_c h_1 μ σ_s_sq σ_0_sq m r'' θ_x1 θ_y1 := by
      linarith
    exact (mul_le_mul_iff_of_pos_left hm).mp hmul_le
  · intro hle
    have hmul_le : m * idealTrackingObj N_a w_a w_f σ_I f_c h_1 μ σ_s_sq σ_0_sq m r'' θ_x2 θ_y2 ≤
        m * idealTrackingObj N_a w_a w_f σ_I f_c h_1 μ σ_s_sq σ_0_sq m r'' θ_x1 θ_y1 :=
      mul_le_mul_of_nonneg_left hle hm.le
    linarith

end

end Papers.arxiv_2406_18598
