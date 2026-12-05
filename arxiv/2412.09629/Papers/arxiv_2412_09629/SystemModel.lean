module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guanghui Chen, Zheng Wang, Hongxin Lin,
   Pengguang Du, Yongming Huang, "Online Adaptive Real-Time Beamforming Design for Dynamic
   Environments in Cell-Free Systems", arXiv:2412.09629 (v1), https://arxiv.org/abs/2412.09629.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Cell-Free MIMO System Model, Convolutional Dimension Invariance & Power Projection

Formalizes Section II (System Model, Eqs. (1)–(3)), Section III-B (Convolution Unit spatial
dimension preservation, Eq. (31), Propositions 1–2, and multi-layer composition in Remark 4),
Section III-D (Output power projection, Eq. (14)), and Section IV (Batch Normalization
Eqs. (15)–(17) and information-entropy loss Eq. (18)) of Chen et al., *Online Adaptive
Real-Time Beamforming Design for Dynamic Environments in Cell-Free Systems* (`arXiv:2412.09629v1`).

## Main declarations

* `Papers.arxiv_2412_09629.receivedSignal`: received signal model of user `i` (Eq. (1)).
* `Papers.arxiv_2412_09629.achievableRate`, `Papers.arxiv_2412_09629.sumRate`: MIMO user
  achievable rate via `log det` (Eq. (2)) and system sum rate (Eq. (3)), with nonnegativity
  `achievableRate_nonneg`.
* `Papers.arxiv_2412_09629.SatisfiesPowerConstraint`, `Papers.arxiv_2412_09629.powerProject`:
  per-AP transmit power constraint (Eq. (3)) and output projection (Eq. (14)), with feasibility
  proof `satisfiesPowerConstraint_powerProject`.
* `Papers.arxiv_2412_09629.convOutDim_unit_stride`,
  `Papers.arxiv_2412_09629.convOutDim_general_stride`,
  `Papers.arxiv_2412_09629.hgnetOutDim_eq_of_unit_stride`: Propositions 1–2 and multi-layer
  spatial invariance.

## Source correspondence

* `Manuscript.tex`: Section II, Section III-B (`\label{eq31}`, Proposition 1, Proposition 2,
  Remark 4),
  Section III-D, Section IV.

## Formalization Notes

None for the statements formalized in this module.
-/

public section

namespace Papers.arxiv_2412_09629

open scoped Matrix ComplexOrder

section SystemModel

variable {Q M I N : ℕ}

/-- Received signal vector `y_{i,t} ∈ ℂ^N` of user `i` from `Q` access points with `M` antennas
each, under channel `H : Matrix (Fin N) (Fin Q × Fin M) ℂ`, beamforming vectors
`v : Fin I → Fin Q × Fin M → ℂ`, data symbols `s : Fin I → ℂ`, and additive noise `z : Fin N → ℂ`
(Eq. (1)). -/
noncomputable def receivedSignal (H : Matrix (Fin N) (Fin Q × Fin M) ℂ)
    (v : Fin I → Fin Q × Fin M → ℂ) (s : Fin I → ℂ) (z : Fin N → ℂ) (i : Fin I) :
    Fin N → ℂ :=
  s i • (H *ᵥ v i) + (∑ j ∈ Finset.univ.erase i, s j • (H *ᵥ v j)) + z

theorem receivedSignal_def (H : Matrix (Fin N) (Fin Q × Fin M) ℂ)
    (v : Fin I → Fin Q × Fin M → ℂ) (s : Fin I → ℂ) (z : Fin N → ℂ) (i : Fin I) :
    receivedSignal H v s z i =
      s i • (H *ᵥ v i) + (∑ j ∈ Finset.univ.erase i, s j • (H *ᵥ v j)) + z := by
  rfl

/-- Total received signal equals the sum of all user signal contributions plus noise. -/
theorem receivedSignal_eq_sum (H : Matrix (Fin N) (Fin Q × Fin M) ℂ)
    (v : Fin I → Fin Q × Fin M → ℂ) (s : Fin I → ℂ) (z : Fin N → ℂ) (i : Fin I) :
    receivedSignal H v s z i = (∑ j : Fin I, s j • (H *ᵥ v j)) + z := by
  rw [receivedSignal_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]

/-- Rank-one desired signal covariance `H_{i,t} v_{i,t} v_{i,t}^H H_{i,t}^H ∈ ℂ^{N × N}`
appearing in Eq. (2). -/
noncomputable def signalCov (H : Matrix (Fin N) (Fin Q × Fin M) ℂ)
    (v : Fin I → Fin Q × Fin M → ℂ) (i : Fin I) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.vecMulVec (H *ᵥ v i) (star (H *ᵥ v i))

theorem signalCov_def (H : Matrix (Fin N) (Fin Q × Fin M) ℂ)
    (v : Fin I → Fin Q × Fin M → ℂ) (i : Fin I) :
    signalCov H v i = Matrix.vecMulVec (H *ᵥ v i) (star (H *ᵥ v i)) := by
  rfl

/-- Desired signal covariance is positive semidefinite. -/
theorem posSemidef_signalCov (H : Matrix (Fin N) (Fin Q × Fin M) ℂ)
    (v : Fin I → Fin Q × Fin M → ℂ) (i : Fin I) :
    (signalCov H v i).PosSemidef := by
  rw [signalCov_def]
  exact Matrix.posSemidef_vecMulVec_self_star (H *ᵥ v i)

/-- Interference-plus-noise covariance matrix
`∑_{j ≠ i} H_{i,t} v_{j,t} v_{j,t}^H H_{i,t}^H + σ_{i,t}^2 I_N` in Eq. (2). -/
noncomputable def interferenceNoiseCov (H : Matrix (Fin N) (Fin Q × Fin M) ℂ)
    (v : Fin I → Fin Q × Fin M → ℂ) (σSq : ℝ) (i : Fin I) : Matrix (Fin N) (Fin N) ℂ :=
  (∑ j ∈ Finset.univ.erase i, signalCov H v j) + (σSq : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)

theorem interferenceNoiseCov_def (H : Matrix (Fin N) (Fin Q × Fin M) ℂ)
    (v : Fin I → Fin Q × Fin M → ℂ) (σSq : ℝ) (i : Fin I) :
    interferenceNoiseCov H v σSq i =
      (∑ j ∈ Finset.univ.erase i, signalCov H v j) +
        (σSq : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
  rfl

private theorem posSemidef_sum_signalCov (H : Matrix (Fin N) (Fin Q × Fin M) ℂ)
    (v : Fin I → Fin Q × Fin M → ℂ) (s : Finset (Fin I)) :
    (∑ j ∈ s, signalCov H v j).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using Matrix.PosSemidef.zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (posSemidef_signalCov H v a).add ih

/-- For positive noise variance `0 < σSq`, the interference-plus-noise covariance matrix in
Eq. (2) is strictly positive definite and hence invertible. -/
theorem posDef_interferenceNoiseCov (H : Matrix (Fin N) (Fin Q × Fin M) ℂ)
    (v : Fin I → Fin Q × Fin M → ℂ) {σSq : ℝ} (hσ : 0 < σSq) (i : Fin I) :
    (interferenceNoiseCov H v σSq i).PosDef := by
  rw [interferenceNoiseCov_def]
  have hsum : (∑ j ∈ Finset.univ.erase i, signalCov H v j).PosSemidef :=
    posSemidef_sum_signalCov H v _
  have hnoise : ((σSq : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)).PosDef := by
    have h1 : (1 : Matrix (Fin N) (Fin N) ℂ).PosDef := Matrix.PosDef.one
    simpa [RCLike.ofReal_alg] using h1.smul hσ
  exact hnoise.posSemidef_add hsum

/-- Achievable rate `R_{i,t}` of user `i` in Eq. (2):
`log |I + H_{i,t} v_{i,t} v_{i,t}^H H_{i,t}^H
(∑_{j ≠ i} H_{i,t} v_{j,t} v_{j,t}^H H_{i,t}^H + σ^2 I)^{-1}|`. -/
noncomputable def achievableRate (H : Matrix (Fin N) (Fin Q × Fin M) ℂ)
    (v : Fin I → Fin Q × Fin M → ℂ) (σSq : ℝ) (i : Fin I) : ℝ :=
  Real.log (Matrix.det (1 + signalCov H v i * (interferenceNoiseCov H v σSq i)⁻¹)).re

theorem achievableRate_def (H : Matrix (Fin N) (Fin Q × Fin M) ℂ)
    (v : Fin I → Fin Q × Fin M → ℂ) (σSq : ℝ) (i : Fin I) :
    achievableRate H v σSq i =
      Real.log (Matrix.det (1 + signalCov H v i * (interferenceNoiseCov H v σSq i)⁻¹)).re := by
  rfl

/-- System achievable sum rate `∑_{i=1}^{I_t} R_{i,t}` in Eq. (3). -/
noncomputable def sumRate (H : Fin I → Matrix (Fin N) (Fin Q × Fin M) ℂ)
    (v : Fin I → Fin Q × Fin M → ℂ) (σSq : Fin I → ℝ) : ℝ :=
  ∑ i : Fin I, achievableRate (H i) v (σSq i) i

theorem sumRate_def (H : Fin I → Matrix (Fin N) (Fin Q × Fin M) ℂ)
    (v : Fin I → Fin Q × Fin M → ℂ) (σSq : Fin I → ℝ) :
    sumRate H v σSq = ∑ i : Fin I, achievableRate (H i) v (σSq i) i := by
  rfl

/-- Sylvester determinant identity reducing the `N × N` determinant in Eq. (2) to the scalar
quadratic SINR expression `1 + (H v_i)^H W_i^{-1} (H v_i)`. -/
theorem det_one_add_signalCov_mul_inv_eq (H : Matrix (Fin N) (Fin Q × Fin M) ℂ)
    (v : Fin I → Fin Q × Fin M → ℂ) (σSq : ℝ) (i : Fin I) :
    Matrix.det (1 + signalCov H v i * (interferenceNoiseCov H v σSq i)⁻¹) =
      1 + star (H *ᵥ v i) ⬝ᵥ ((interferenceNoiseCov H v σSq i)⁻¹ *ᵥ (H *ᵥ v i)) := by
  let h : Fin N → ℂ := H *ᵥ v i
  let Winv : Matrix (Fin N) (Fin N) ℂ := (interferenceNoiseCov H v σSq i)⁻¹
  have hvec : signalCov H v i * Winv =
      Matrix.replicateCol Unit h * Matrix.replicateRow Unit (Winvᵀ *ᵥ star h) := by
    ext a b
    simp only [signalCov_def, Matrix.mul_apply, Matrix.vecMulVec_apply,
      Matrix.replicateCol_apply, Matrix.replicateRow_apply, Matrix.mulVec, Matrix.transpose_apply,
      dotProduct, Pi.star_apply, Fintype.univ_punit, Finset.sum_singleton, h, Winv]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hvec, Matrix.det_one_add_replicateCol_mul_replicateRow]
  congr 1
  change (Winvᵀ *ᵥ star h) ⬝ᵥ h = star h ⬝ᵥ (Winv *ᵥ h)
  simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct, Pi.star_apply]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- For positive noise variance `0 < σSq`, every user's achievable rate in Eq. (2) is
nonnegative. -/
theorem achievableRate_nonneg (H : Matrix (Fin N) (Fin Q × Fin M) ℂ)
    (v : Fin I → Fin Q × Fin M → ℂ) {σSq : ℝ} (hσ : 0 < σSq) (i : Fin I) :
    0 ≤ achievableRate H v σSq i := by
  rw [achievableRate_def, det_one_add_signalCov_mul_inv_eq]
  have hW : (interferenceNoiseCov H v σSq i).PosDef := posDef_interferenceNoiseCov H v hσ i
  have hWinv : (interferenceNoiseCov H v σSq i)⁻¹.PosDef := hW.inv
  have hquad : 0 ≤ (star (H *ᵥ v i) ⬝ᵥ ((interferenceNoiseCov H v σSq i)⁻¹ *ᵥ (H *ᵥ v i))).re :=
    hWinv.posSemidef.re_dotProduct_nonneg (H *ᵥ v i)
  refine Real.log_nonneg ?_
  simp only [Complex.add_re, Complex.one_re]
  linarith

/-- System achievable sum rate is nonnegative when all noise variances are positive. -/
theorem sumRate_nonneg (H : Fin I → Matrix (Fin N) (Fin Q × Fin M) ℂ)
    (v : Fin I → Fin Q × Fin M → ℂ) {σSq : Fin I → ℝ} (hσ : ∀ i, 0 < σSq i) :
    0 ≤ sumRate H v σSq :=
  Finset.sum_nonneg fun i _ ↦ achievableRate_nonneg (H i) v (hσ i) i

/-- Zero beamforming vector for user `i` yields zero achievable rate. -/
@[simp]
theorem achievableRate_zero (H : Matrix (Fin N) (Fin Q × Fin M) ℂ)
    (v : Fin I → Fin Q × Fin M → ℂ) (σSq : ℝ) (i : Fin I) (hv : v i = 0) :
    achievableRate H v σSq i = 0 := by
  simp [achievableRate_def, det_one_add_signalCov_mul_inv_eq, hv]

end SystemModel

section PowerConstraint

variable {Q M I : ℕ}

/-- Total transmit power `∑_{i=1}^{I_t} v_{i,t}^{q,H} v_{i,t}^q` at access point `q` in Eq. (3). -/
noncomputable def apTransmitPower (v : Fin I → Fin Q × Fin M → ℂ) (q : Fin Q) : ℝ :=
  ∑ i : Fin I, ∑ m : Fin M, ‖v i (q, m)‖ ^ 2

theorem apTransmitPower_def (v : Fin I → Fin Q × Fin M → ℂ) (q : Fin Q) :
    apTransmitPower v q = ∑ i : Fin I, ∑ m : Fin M, ‖v i (q, m)‖ ^ 2 := by
  rfl

theorem apTransmitPower_nonneg (v : Fin I → Fin Q × Fin M → ℂ) (q : Fin Q) :
    0 ≤ apTransmitPower v q := by
  rw [apTransmitPower_def]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Per-AP transmit power constraint `∑_{i=1}^{I_t} v_{i,t}^{q,H} v_{i,t}^q ≤ P_{max}` for all
`q ∈ {1, ..., Q_t}` in Eq. (3). -/
def SatisfiesPowerConstraint (Pmax : ℝ) (v : Fin I → Fin Q × Fin M → ℂ) : Prop :=
  ∀ q : Fin Q, apTransmitPower v q ≤ Pmax

theorem satisfiesPowerConstraint_iff (Pmax : ℝ) (v : Fin I → Fin Q × Fin M → ℂ) :
    SatisfiesPowerConstraint Pmax v ↔ ∀ q : Fin Q, apTransmitPower v q ≤ Pmax :=
  Iff.rfl

/-- Output power projection operator (Eq. (14)) scaling each AP's beamforming vectors when their
total power exceeds `P_{max}`. -/
noncomputable def powerProject (Pmax : ℝ) (v : Fin I → Fin Q × Fin M → ℂ) :
    Fin I → Fin Q × Fin M → ℂ :=
  fun i p ↦
    if apTransmitPower v p.1 ≤ Pmax then
      v i p
    else
      ((Pmax / apTransmitPower v p.1 : ℝ) : ℂ) * v i p

theorem powerProject_def (Pmax : ℝ) (v : Fin I → Fin Q × Fin M → ℂ) (i : Fin I)
    (p : Fin Q × Fin M) :
    powerProject Pmax v i p =
      if apTransmitPower v p.1 ≤ Pmax then v i p
      else ((Pmax / apTransmitPower v p.1 : ℝ) : ℂ) * v i p := by
  rfl

/-- For `0 ≤ Pmax`, the projected beamforming vectors at AP `q` always satisfy the power budget
`apTransmitPower (powerProject Pmax v) q ≤ Pmax`. -/
theorem apTransmitPower_powerProject_le {Pmax : ℝ} (hP : 0 ≤ Pmax)
    (v : Fin I → Fin Q × Fin M → ℂ) (q : Fin Q) :
    apTransmitPower (powerProject Pmax v) q ≤ Pmax := by
  by_cases hq : apTransmitPower v q ≤ Pmax
  · have heq : apTransmitPower (powerProject Pmax v) q = apTransmitPower v q := by
      rw [apTransmitPower_def, apTransmitPower_def]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
      simp only [powerProject_def, hq, ↓reduceIte]
    rw [heq]
    exact hq
  · push Not at hq
    have hS : 0 < apTransmitPower v q := lt_of_le_of_lt hP hq
    have hcalc : apTransmitPower (powerProject Pmax v) q =
        (Pmax / apTransmitPower v q) ^ 2 * apTransmitPower v q := by
      rw [apTransmitPower_def, apTransmitPower_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp only [powerProject_def, not_le.mpr hq, ↓reduceIte, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (div_nonneg hP hS.le), mul_pow]
      rw [← apTransmitPower_def]
    rw [hcalc]
    have hle : Pmax / apTransmitPower v q ≤ 1 := (div_le_one hS).mpr hq.le
    calc
      (Pmax / apTransmitPower v q) ^ 2 * apTransmitPower v q
          = (Pmax / apTransmitPower v q) * Pmax := by
            rw [sq, mul_assoc, div_mul_cancel₀ _ hS.ne']
      _ ≤ 1 * Pmax := mul_le_mul_of_nonneg_right hle hP
      _ = Pmax := one_mul Pmax

/-- Output power projection (Eq. (14)) produces a feasible beamforming configuration for Eq. (3)
whenever `0 ≤ Pmax`. -/
theorem satisfiesPowerConstraint_powerProject {Pmax : ℝ} (hP : 0 ≤ Pmax)
    (v : Fin I → Fin Q × Fin M → ℂ) :
    SatisfiesPowerConstraint Pmax (powerProject Pmax v) :=
  fun q ↦ apTransmitPower_powerProject_le hP v q

/-- Output power projection leaves already-feasible beamforming vectors unchanged. -/
theorem powerProject_eq_of_satisfies {Pmax : ℝ} {v : Fin I → Fin Q × Fin M → ℂ}
    (hv : SatisfiesPowerConstraint Pmax v) :
    powerProject Pmax v = v := by
  ext i p
  simp only [powerProject_def, hv p.1, ↓reduceIte]

end PowerConstraint

section ConvolutionDimensions

/-- Spatial output dimension `(w_in + 2 p - k) / s + 1` of a convolutional layer with input
dimension `w_in`, kernel size `k`, zero padding `p`, and stride `s` (Eq. (31)). -/
noncomputable def convOutDim (wIn k p s : ℝ) : ℝ :=
  (wIn + 2 * p - k) / s + 1

theorem convOutDim_def (wIn k p s : ℝ) :
    convOutDim wIn k p s = (wIn + 2 * p - k) / s + 1 := by
  rfl

/-- **Proposition 1** (unit-stride spatial invariance, Eq. (32)): when `s^w = 1`, `s^h = 1`,
`p^w = (k^w - 1) / 2`, and `p^h = (k^h - 1) / 2`, the output width and height of the convolution
unit equal the input width and height. -/
theorem convOutDim_unit_stride {wIn hIn kw kh pw ph sw sh : ℝ}
    (hsw : sw = 1) (hsh : sh = 1)
    (hpw : pw = (kw - 1) / 2) (hph : ph = (kh - 1) / 2) :
    convOutDim wIn kw pw sw = wIn ∧ convOutDim hIn kh ph sh = hIn := by
  constructor <;> simp only [convOutDim_def, hsw, hsh, hpw, hph] <;> ring

/-- **Proposition 2** (general-stride spatial invariance, Eq. (33)): when `s^w > 1`, `s^h > 1`,
`p^w = (w_in s^w - w_in - s^w + k^w) / 2`, and `p^h = (h_in s^h - h_in - s^h + k^h) / 2`, the
output width and height of the convolution unit equal the input width and height. -/
theorem convOutDim_general_stride {wIn hIn kw kh pw ph sw sh : ℝ}
    (hsw : 1 < sw) (hsh : 1 < sh)
    (hpw : pw = (wIn * sw - wIn - sw + kw) / 2)
    (hph : ph = (hIn * sh - hIn - sh + kh) / 2) :
    convOutDim wIn kw pw sw = wIn ∧ convOutDim hIn kh ph sh = hIn := by
  have hsw0 : sw ≠ 0 := by linarith
  have hsh0 : sh ≠ 0 := by linarith
  constructor
  · simp only [convOutDim_def, hpw]
    field_simp [hsw0]
    ring
  · simp only [convOutDim_def, hph]
    field_simp [hsh0]
    ring

/-- Recursive spatial dimension across an `L`-layer cascade of convolution units. -/
noncomputable def hgnetOutDim : ∀ {L : ℕ}, (Fin L → ℝ) → (Fin L → ℝ) → (Fin L → ℝ) → ℝ → ℝ
  | 0, _, _, _, w0 => w0
  | n + 1, k, p, s, w0 =>
    convOutDim (hgnetOutDim (fun i ↦ k i.castSucc) (fun i ↦ p i.castSucc) (fun i ↦ s i.castSucc) w0)
      (k (Fin.last n)) (p (Fin.last n)) (s (Fin.last n))

/-- Multi-layer dimension preservation (Remark 4): if every layer satisfies the unit-stride
padding condition of Proposition 1, the `L`-layer HGNet preserves arbitrary `(Q_t, I_t)` spatial
dimensions. -/
theorem hgnetOutDim_eq_of_unit_stride {L : ℕ} {kw kh pw ph sw sh : Fin L → ℝ}
    (hsw : ∀ l, sw l = 1) (hsh : ∀ l, sh l = 1)
    (hpw : ∀ l, pw l = (kw l - 1) / 2) (hph : ∀ l, ph l = (kh l - 1) / 2)
    (w0 h0 : ℝ) :
    hgnetOutDim kw pw sw w0 = w0 ∧ hgnetOutDim kh ph sh h0 = h0 := by
  induction L with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    obtain ⟨ihw, ihh⟩ := ih (fun i ↦ hsw i.castSucc) (fun i ↦ hsh i.castSucc)
      (fun i ↦ hpw i.castSucc) (fun i ↦ hph i.castSucc)
    simp only [hgnetOutDim, ihw, ihh]
    exact convOutDim_unit_stride (hsw (Fin.last n)) (hsh (Fin.last n))
      (hpw (Fin.last n)) (hph (Fin.last n))

end ConvolutionDimensions

section BatchNormAndEntropy

/-- Batch normalization transform `γ * ((x - μ) / √(σ^2 + ε)) + β` (Eqs. (15)–(17)). -/
noncomputable def batchNorm (x mean var eps gamma beta : ℝ) : ℝ :=
  gamma * ((x - mean) / Real.sqrt (var + eps)) + beta

theorem batchNorm_def (x mean var eps gamma beta : ℝ) :
    batchNorm x mean var eps gamma beta =
      gamma * ((x - mean) / Real.sqrt (var + eps)) + beta := by
  rfl

/-- Information entropy objective `L_{ie} = -∑_{q,i,c} |V[q,i,c] log V[q,i,c]|` used in the OAU
algorithm (Eq. (18)). -/
noncomputable def infoEntropyLoss {Q I M : ℕ} (V : Fin Q → Fin I → Fin M → ℝ) : ℝ :=
  -∑ q : Fin Q, ∑ i : Fin I, ∑ c : Fin M, |V q i c * Real.log (V q i c)|

theorem infoEntropyLoss_def {Q I M : ℕ} (V : Fin Q → Fin I → Fin M → ℝ) :
    infoEntropyLoss V =
      -∑ q : Fin Q, ∑ i : Fin I, ∑ c : Fin M, |V q i c * Real.log (V q i c)| := by
  rfl

/-- The information entropy loss in Eq. (18) is always nonpositive. -/
theorem infoEntropyLoss_nonpos {Q I M : ℕ} (V : Fin Q → Fin I → Fin M → ℝ) :
    infoEntropyLoss V ≤ 0 := by
  rw [infoEntropyLoss_def]
  simp only [Left.neg_nonpos_iff]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

end BatchNormAndEntropy

section NonVacuity

/-- Intended-domain sanity check: a 2-AP, 2-user, 2-antenna cell-free MIMO system with identity
channels, unit noise variance, and power budget `Pmax = 1` admits a strictly positive achievable
sum rate after output power projection. -/
theorem nonvacuity_beamforming_system :
    ∃ (H : Fin 2 → Matrix (Fin 2) (Fin 2 × Fin 2) ℂ)
      (v : Fin 2 → Fin 2 × Fin 2 → ℂ) (σSq : Fin 2 → ℝ),
      (∀ i, 0 < σSq i) ∧
      SatisfiesPowerConstraint 1 (powerProject 1 v) ∧
      0 < sumRate H (powerProject 1 v) σSq := by
  let H : Fin 2 → Matrix (Fin 2) (Fin 2 × Fin 2) ℂ :=
    fun _ ↦ Matrix.of fun r p ↦ if r = p.2 then 1 else 0
  let v : Fin 2 → Fin 2 × Fin 2 → ℂ :=
    fun i p ↦ if i = p.1 ∧ i = p.2 then 2 else 0
  let σSq : Fin 2 → ℝ := fun _ ↦ 1
  refine ⟨H, v, σSq, fun _ ↦ zero_lt_one, satisfiesPowerConstraint_powerProject zero_le_one v, ?_⟩
  have hpow0 : apTransmitPower v 0 = 4 := by
    rw [apTransmitPower_def]
    simp [v, Fin.sum_univ_two]
    norm_num
  have hpow1 : apTransmitPower v 1 = 4 := by
    rw [apTransmitPower_def]
    simp [v, Fin.sum_univ_two]
    norm_num
  have hv0 : H 0 *ᵥ powerProject 1 v 0 = fun r : Fin 2 ↦ if r = 0 then 1 / 2 else 0 := by
    ext r
    fin_cases r <;>
      simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
        powerProject_def, hpow0, hpow1, H, v];
      norm_num
  have hv1 : H 0 *ᵥ powerProject 1 v 1 = fun r : Fin 2 ↦ if r = 1 then 1 / 2 else 0 := by
    ext r
    fin_cases r <;>
      simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
        powerProject_def, hpow0, hpow1, H, v];
      norm_num
  have h0 : 0 < achievableRate (H 0) (powerProject 1 v) (σSq 0) 0 := by
    rw [achievableRate_def, det_one_add_signalCov_mul_inv_eq]
    have herase : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
    let W : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun r c ↦ if r = c then (if r = 0 then 1 else 5 / 4) else 0
    let Winv : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun r c ↦ if r = c then (if r = 0 then 1 else 4 / 5) else 0
    have hW : interferenceNoiseCov (H 0) (powerProject 1 v) (σSq 0) 0 = W := by
      rw [interferenceNoiseCov_def, herase, Finset.sum_singleton, signalCov_def, hv1]
      ext r c
      fin_cases r <;> fin_cases c <;>
        simp [W, σSq, Matrix.vecMulVec_apply, Matrix.of_apply];
        norm_num
    have hWinv : (interferenceNoiseCov (H 0) (powerProject 1 v) (σSq 0) 0)⁻¹ = Winv := by
      rw [hW]
      refine Matrix.inv_eq_right_inv ?_
      ext r c
      fin_cases r <;> fin_cases c <;>
        simp [W, Winv, Matrix.mul_apply]
    rw [hWinv, hv0]
    refine Real.log_pos ?_
    simp [Winv, Matrix.mulVec, dotProduct]
  have h1 : 0 ≤ achievableRate (H 1) (powerProject 1 v) (σSq 1) 1 :=
    achievableRate_nonneg (H 1) (powerProject 1 v) zero_lt_one 1
  rw [sumRate_def, Fin.sum_univ_two]
  linarith

end NonVacuity

end Papers.arxiv_2412_09629
