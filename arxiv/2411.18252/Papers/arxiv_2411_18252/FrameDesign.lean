module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gourab Ghatak, "Target Tracking: Statistics
   of Successive Successful Target Detection in Automotive Radar Networks", arXiv:2411.18252
   (v2), https://arxiv.org/abs/2411.18252. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_18252.TrackingStats
public import Papers.arxiv_2411_18252.SpatialMoments
public import Papers.arxiv_2411_18252.Eq8Divergence
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic

/-!
# QoS-Aware Optimal Frame Design, Spatial Instantiations, and Benchmarks (`arXiv:2411.18252`)

This module formalizes the latency-reliability frame design framework, the multi-block ALOHA
channel activation probability, the QoS-aware tracking optimization problem, the full-interference
single-block optimality theorem, the finite lookup-table existence guarantee, the zero-smuggling
spatial instantiations of Theorems 2–3, Corollary 1, and Section IV expectation factorization on
`(SpatialOmega, spatialProb, spatialCondDetectionProb, trueCondDetectionMoment)`, the
inhomogeneous Cox process decay models, and the joint physical benchmark verification from
Sections III–V of Gourab Ghatak, *Target Tracking: Statistics of Successive Successful Target
Detection in Automotive Radar Networks* (`arXiv:2411.18252v2`).

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), without external megatheorem axioms or unproven conjecture hypotheses.

## Main declarations

* `Papers.arxiv_2411_18252.accessBlockCount`, `Papers.arxiv_2411_18252.maxBlockCountBound`,
  `Papers.arxiv_2411_18252.blockLengthOfCount`: the number of access blocks
  $N = \lfloor \frac{T_{\mathrm{L}}}{T W} \rfloor$ within latency deadline $T_{\mathrm{L}}$ for
  block length $T$ and radar pulse width $W$, the reliability upper bound
  $\lfloor \frac{T_{\mathrm{L}}}{\nu W} \rfloor$, and the inverse block-length schedule.
* `Papers.arxiv_2411_18252.accessBlockCount_le_maxBlockCountBound`,
  `Papers.arxiv_2411_18252.accessBlockCount_laneChange_200ms`,
  `Papers.arxiv_2411_18252.accessBlockCount_aeb_60ms`: the feasibility bound of Equation (12)
  and the Section V-D block-count evaluations ($K = 50$ and $k = 15$).
* `Papers.arxiv_2411_18252.multiBlockAccessProb`,
  `Papers.arxiv_2411_18252.qosServiceTrackingProb`,
  `Papers.arxiv_2411_18252.plcpTrackingProb`,
  `Papers.arxiv_2411_18252.integral_multiBlockAccessProb_mul_condCCDF`,
  `Papers.arxiv_2411_18252.integral_multiBlockAccessProb_mul_deMoivreCCDF_eq`: multi-block
  activation probability $1 - (1 - \delta)^N$, QoS service tracking probability
  $(1 - (1 - \delta)^N) P_{\mathrm{t}}$, PLCP tracking probability $P_{\mathrm{t}}$ via
  `trueCondDetectionMoment`, and its zero-smuggling spatial expectation factorization.
* `Papers.arxiv_2411_18252.integral_spatial_deMoivreCCDF_eq_plcpTrackingProb`,
  `Papers.arxiv_2411_18252.plcpTrackingProb_bounds`,
  `Papers.arxiv_2411_18252.plcpTrackingProb_self`,
  `Papers.arxiv_2411_18252.qosServiceTrackingProb_min_blockLength`,
  `Papers.arxiv_2411_18252.plcpTrackingProb_eq_zero_of_lt`,
  `Papers.arxiv_2411_18252.plcpTrackingProb_mono_blockLength`,
  `Papers.arxiv_2411_18252.plcp_frame_design_access_vs_tracking_tradeoff`,
  `Papers.arxiv_2411_18252.full_interference_plcp_single_block_optimal`,
  `Papers.arxiv_2411_18252.full_interference_plcp_schedule_single_block_optimal`,
  `Papers.arxiv_2411_18252.exists_optimal_plcp_frame_design`,
  `Papers.arxiv_2411_18252.integral_spatial_expected_overlappingBurstCount`,
  `Papers.arxiv_2411_18252.integral_spatial_expected_maxRunLength_eq_sum`,
  `Papers.arxiv_2411_18252.integral_spatial_paperExpectedTrackingLength_lt_expected_maxRunLength`,
  `Papers.arxiv_2411_18252.tendsto_sum_trueCondDetectionMoments_atTop`: zero-smuggling spatial
  instantiations of Theorem 3, Theorem 2 (parts 1 and 2 + Clause-2 disproof), Corollary 1, and
  concrete Section IV frame-design monotonicity and optimality results on `plcpTrackingProb`.
* `Papers.arxiv_2411_18252.qosServiceTrackingProb_full_interference`,
  `Papers.arxiv_2411_18252.full_interference_single_block_optimal`,
  `Papers.arxiv_2411_18252.feasibleBlockCounts`,
  `Papers.arxiv_2411_18252.exists_optimal_frame_design`: Remarks 4 and 5.
* `Papers.arxiv_2411_18252.e1PlcpThinningWeight`,
  `Papers.arxiv_2411_18252.e2PlcpLineIntensity`,
  `Papers.arxiv_2411_18252.integral_e2PlcpLineIntensity_Ioi`,
  `Papers.arxiv_2411_18252.automotive_radar_system_benchmark`,
  `Papers.arxiv_2411_18252.benchmark_eq8_fails_at_alpha_two`: Section V-E models and Section V
  automotive radar benchmarks at $\alpha = 2$ ($R = 15$, $\Omega = \pi/18$, $\nu = 6$, $T = 20$).

## Source correspondence

* Section IV (`\label{sec:OFD}`, `main.tex`, lines 387–415,
  Equations (11)–(12), Remarks 4–5):
  `accessBlockCount`, `maxBlockCountBound`, `accessBlockCount_le_maxBlockCountBound`,
  `multiBlockAccessProb`, `qosServiceTrackingProb`, `integral_multiBlockAccessProb_mul_condCCDF`,
  `qosServiceTrackingProb_full_latency`, `frame_design_access_vs_tracking_tradeoff`,
  `qosServiceTrackingProb_full_interference`, `full_interference_single_block_optimal`,
  `full_interference_schedule_single_block_optimal`, `feasibleBlockCounts`,
  `accessBlockCount_mem_feasibleBlockCounts`, `exists_optimal_frame_design`.
* Section III–IV spatial instantiations (Theorems 2–3, Corollary 1, Section IV lines 395–415):
  `plcpTrackingProb`, `integral_spatial_deMoivreCCDF_eq_plcpTrackingProb`,
  `plcpTrackingProb_bounds`, `plcpTrackingProb_self`, `qosServiceTrackingProb_min_blockLength`,
  `plcpTrackingProb_eq_zero_of_lt`, `plcpTrackingProb_mono_blockLength`,
  `plcp_frame_design_access_vs_tracking_tradeoff`, `full_interference_plcp_single_block_optimal`,
  `full_interference_plcp_schedule_single_block_optimal`, `exists_optimal_plcp_frame_design`,
  `integral_multiBlockAccessProb_mul_deMoivreCCDF_eq`,
  `integral_spatial_expected_overlappingBurstCount`,
  `integral_spatial_expected_maxRunLength_eq_sum`,
  `integral_spatial_paperExpectedTrackingLength_lt_expected_maxRunLength`,
  `tendsto_sum_trueCondDetectionMoments_atTop`.
* Section V-D & V-E (`\label{sec:NRD}`, lines 418–558, Table II `\label{tab:tab1}`):
  `accessBlockCount_laneChange_200ms`, `accessBlockCount_aeb_60ms`, `accessBlockCount_10ms`,
  `e1PlcpThinningWeight`, `e2PlcpLineIntensity`, `integrableOn_e2PlcpLineIntensity_Ioi`,
  `integral_e2PlcpLineIntensity_Ioi`, `automotive_radar_system_benchmark`,
  `benchmark_eq8_fails_at_alpha_two`.

## Formalization Notes

* In Section V-D (`main.tex`, line 511), the prose mentions radio-link latency figures of
  $10\,\text{ms}$ for lane change assist and $1\text{--}3\,\text{ms}$ for automatic emergency
  braking, and then reports $K = 50$ blocks and $k = 15$ blocks for $T = 20$ slots and pulse
  width $W = 200\,\mu\text{s} = 0.2\,\text{ms}$ ($T W = 4\,\text{ms}$ per block). By
  Equation (11) ($N = \lfloor T_{\mathrm{L}} / (T W) \rfloor$), $K = 50$ blocks corresponds to
  $T_{\mathrm{L}} = 200\,\text{ms}$ (`accessBlockCount_laneChange_200ms`) and $k = 15$ blocks
  corresponds to $T_{\mathrm{L}} = 60\,\text{ms}$ (`accessBlockCount_aeb_60ms`), whereas
  $T_{\mathrm{L}} = 10\,\text{ms}$ yields $\lfloor 10 / 4 \rfloor = 2$ blocks
  (`accessBlockCount_10ms`).
* At $\alpha = 2$, the literal Equation (8) PLCP integral diverges and collapses to $1$
  (`benchmark_eq8_fails_at_alpha_two`), whereas the spatial derivation on
  `(SpatialOmega, spatialProb, spatialCondDetectionProb)` yields `trueCondDetectionMoment` with
  $0 < \zeta(6) < 1$ and $0 \le P_{\mathrm{t}}(20, 6) \le 1$ (`automotive_radar_system_benchmark`).
* On `(SpatialOmega, spatialProb, spatialCondDetectionProb)`, Theorem 2's literal formula
  `paperExpectedTrackingLength` is strictly smaller than $\mathbb{E}[L]$
  (`integral_spatial_paperExpectedTrackingLength_lt_expected_maxRunLength`), while the true
  expectation equals $\sum_{\nu=1}^T P_{\mathrm{t}}(T, \nu)$
  (`integral_spatial_expected_maxRunLength_eq_sum`).
-/

public section

namespace Papers.arxiv_2411_18252

open MeasureTheory

/-! ### 1. Access Block Count and Latency-Reliability Feasibility Constraints -/

/-- The number of channel access blocks $N = \lfloor \frac{T_{\mathrm{L}}}{T W} \rfloor$ available
within a use-case latency deadline $T_{\mathrm{L}}$ when each block consists of $T$ slots of radar
pulse width $W$ (Section IV, Equation (11)). -/
noncomputable def accessBlockCount (T_L W : ℝ) (T : ℕ) : ℕ :=
  ⌊T_L / ((T : ℝ) * W)⌋₊

/-- Unfolding identity for `accessBlockCount`. -/
theorem accessBlockCount_def (T_L W : ℝ) (T : ℕ) :
    accessBlockCount T_L W T = ⌊T_L / ((T : ℝ) * W)⌋₊ := by
  rfl

@[simp, grind =]
theorem accessBlockCount_apply (T_L W : ℝ) (T : ℕ) :
    accessBlockCount T_L W T = ⌊T_L / ((T : ℝ) * W)⌋₊ := by
  rfl

/-- The upper bound $\lfloor \frac{T_{\mathrm{L}}}{\nu W} \rfloor$ on the number of access blocks
imposed by the reliability requirement $T \ge \nu$ in Equation (12). -/
noncomputable def maxBlockCountBound (T_L W : ℝ) (ν : ℕ) : ℕ :=
  ⌊T_L / ((ν : ℝ) * W)⌋₊

/-- Unfolding identity for `maxBlockCountBound`. -/
theorem maxBlockCountBound_def (T_L W : ℝ) (ν : ℕ) :
    maxBlockCountBound T_L W ν = ⌊T_L / ((ν : ℝ) * W)⌋₊ := by
  rfl

@[simp, grind =]
theorem maxBlockCountBound_apply (T_L W : ℝ) (ν : ℕ) :
    maxBlockCountBound T_L W ν = ⌊T_L / ((ν : ℝ) * W)⌋₊ := by
  rfl

/-- At the minimum feasible block length $T = \nu$, `accessBlockCount` equals
`maxBlockCountBound`. -/
theorem accessBlockCount_eq_maxBlockCountBound (T_L W : ℝ) (ν : ℕ) :
    accessBlockCount T_L W ν = maxBlockCountBound T_L W ν := by
  rfl

/-- For $T_{\mathrm{L}} \ge 0$ and $W > 0$, increasing the block length from $T_1 \ge 1$ to
$T_2 \ge T_1$ decreases or preserves the number of access blocks $N$. -/
theorem accessBlockCount_anti_blockLength {T_L W : ℝ} {T₁ T₂ : ℕ}
    (hTL : 0 ≤ T_L) (hW : 0 < W) (hT₁ : 1 ≤ T₁) (hT : T₁ ≤ T₂) :
    accessBlockCount T_L W T₂ ≤ accessBlockCount T_L W T₁ := by
  rw [accessBlockCount_apply, accessBlockCount_apply]
  apply Nat.floor_mono
  have hT₁_pos : (0 : ℝ) < T₁ := by exact_mod_cast hT₁
  have hT_le : (T₁ : ℝ) * W ≤ (T₂ : ℝ) * W :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hT) hW.le
  exact div_le_div_of_nonneg_left hTL (mul_pos hT₁_pos hW) hT_le

/-- Feasibility constraint of Equation (12) (Section IV, line 403): for $T_{\mathrm{L}} \ge 0$,
$W > 0$, and $1 \le \nu \le T$, the block count satisfies
$N = \lfloor T_{\mathrm{L}} / (T W) \rfloor \le \lfloor T_{\mathrm{L}} / (\nu W) \rfloor$. -/
theorem accessBlockCount_le_maxBlockCountBound {T_L W : ℝ} {ν T : ℕ}
    (hTL : 0 ≤ T_L) (hW : 0 < W) (hν : 1 ≤ ν) (hνT : ν ≤ T) :
    accessBlockCount T_L W T ≤ maxBlockCountBound T_L W ν :=
  accessBlockCount_anti_blockLength hTL hW hν hνT

/-- Increasing the latency deadline $T_{\mathrm{L}}$ increases or preserves the number of access
blocks $N$. -/
theorem accessBlockCount_mono_deadline {T_L₁ T_L₂ W : ℝ} (T : ℕ)
    (hW : 0 ≤ W) (hTL : T_L₁ ≤ T_L₂) :
    accessBlockCount T_L₁ W T ≤ accessBlockCount T_L₂ W T := by
  rw [accessBlockCount_apply, accessBlockCount_apply]
  apply Nat.floor_mono
  exact div_le_div_of_nonneg_right hTL (by positivity)

/-- Whenever the block duration $T W$ fits within the latency deadline $T_{\mathrm{L}}$
($T \ge 1$, $W > 0$, and $T W \le T_{\mathrm{L}}$), at least one access block is available
($1 \le N$). -/
theorem one_le_accessBlockCount_of_le {T_L W : ℝ} {T : ℕ}
    (hW : 0 < W) (hT : 1 ≤ T) (hTL : (T : ℝ) * W ≤ T_L) :
    1 ≤ accessBlockCount T_L W T := by
  rw [accessBlockCount_apply, Nat.one_le_floor_iff]
  have hT_pos : (0 : ℝ) < T := by exact_mod_cast hT
  exact (one_le_div (mul_pos hT_pos hW)).mpr hTL

/-- Full-latency single-block boundary allocation (Section IV, line 397): setting
$T_{\mathrm{L}} = T W$ for $T \ge 1$ and $W > 0$ yields exactly $N = 1$ access block. -/
theorem accessBlockCount_full_latency {W : ℝ} {T : ℕ} (hW : 0 < W) (hT : 1 ≤ T) :
    accessBlockCount ((T : ℝ) * W) W T = 1 := by
  rw [accessBlockCount_apply]
  have hT_pos : (0 : ℝ) < T := by exact_mod_cast hT
  have hne : (T : ℝ) * W ≠ 0 := (mul_pos hT_pos hW).ne'
  rw [div_self hne, Nat.floor_one]

/-- Section V-D block-count evaluation (line 511): for block length $T = 20$ slots and radar pulse
width $W = 0.2\,\text{ms}$ ($200\,\mu\text{s}$), a $200\,\text{ms}$ latency budget yields
$K = 50$ access blocks. -/
theorem accessBlockCount_laneChange_200ms :
    accessBlockCount 200 (1 / 5) 20 = 50 := by
  rw [accessBlockCount_apply]
  norm_num

/-- Section V-D block-count evaluation (line 511): for block length $T = 20$ slots and radar pulse
width $W = 0.2\,\text{ms}$ ($200\,\mu\text{s}$), a $60\,\text{ms}$ latency budget yields
$k = 15$ access blocks. -/
theorem accessBlockCount_aeb_60ms :
    accessBlockCount 60 (1 / 5) 20 = 15 := by
  rw [accessBlockCount_apply]
  norm_num

/-- Section V-D block-count evaluation at $T_{\mathrm{L}} = 10\,\text{ms}$ with $T = 20$ slots and
$W = 0.2\,\text{ms}$ ($T W = 4\,\text{ms}$ per block): $\lfloor 10 / 4 \rfloor = 2$ blocks. -/
theorem accessBlockCount_10ms :
    accessBlockCount 10 (1 / 5) 20 = 2 := by
  rw [accessBlockCount_apply, Nat.floor_eq_iff (by norm_num)]
  norm_num

/-! ### 2. Multi-Block Channel Activation and QoS Service Tracking Probability -/

/-- The probability $1 - (1 - \delta)^N$ that the ego radar is activated in at least one of $N$
access blocks under independent block-ALOHA contention with parameter $\delta$ (Section IV,
line 395). -/
def multiBlockAccessProb (δ : ℝ) (N : ℕ) : ℝ :=
  1 - (1 - δ) ^ N

/-- Unfolding identity for `multiBlockAccessProb`. -/
theorem multiBlockAccessProb_def (δ : ℝ) (N : ℕ) :
    multiBlockAccessProb δ N = 1 - (1 - δ) ^ N := by
  rfl

@[simp, grind =]
theorem multiBlockAccessProb_apply (δ : ℝ) (N : ℕ) :
    multiBlockAccessProb δ N = 1 - (1 - δ) ^ N := by
  rfl

/-- With $N = 0$ access blocks, the multi-block activation probability is $0$. -/
theorem multiBlockAccessProb_zero_blocks (δ : ℝ) :
    multiBlockAccessProb δ 0 = 0 := by
  simp [multiBlockAccessProb_apply]

/-- With $N = 1$ access block, the multi-block activation probability equals the single-block
ALOHA access probability $\delta$. -/
theorem multiBlockAccessProb_one_block (δ : ℝ) :
    multiBlockAccessProb δ 1 = δ := by
  simp [multiBlockAccessProb_apply]

/-- When the ALOHA parameter is $\delta = 0$, the multi-block activation probability is $0$ for
every block count $N$. -/
theorem multiBlockAccessProb_zero_aloha (N : ℕ) :
    multiBlockAccessProb 0 N = 0 := by
  simp [multiBlockAccessProb_apply]

/-- When the ALOHA parameter is $\delta = 1$ (full interference / no MAC contention) and
$N \ge 1$, the ego radar is activated with probability $1$. -/
theorem multiBlockAccessProb_one_aloha {N : ℕ} (hN : 1 ≤ N) :
    multiBlockAccessProb 1 N = 1 := by
  have hne : N ≠ 0 := by omega
  simp [multiBlockAccessProb_apply, zero_pow hne]

/-- For $\delta \in [0, 1]$ and any $N \in \mathbb{N}$, `multiBlockAccessProb δ N` lies in
$[0, 1]$. -/
theorem multiBlockAccessProb_nonneg_and_le_one {δ : ℝ}
    (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (N : ℕ) :
    0 ≤ multiBlockAccessProb δ N ∧ multiBlockAccessProb δ N ≤ 1 := by
  rw [multiBlockAccessProb_apply]
  have h1 : 0 ≤ (1 - δ) ^ N := pow_nonneg (by linarith) N
  have h2 : (1 - δ) ^ N ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  constructor <;> linarith

/-- For $\delta \in (0, 1)$ and $N \ge 1$, `multiBlockAccessProb δ N` lies strictly in $(0, 1)$. -/
theorem multiBlockAccessProb_pos_and_lt_one {δ : ℝ} {N : ℕ}
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hN : 1 ≤ N) :
    0 < multiBlockAccessProb δ N ∧ multiBlockAccessProb δ N < 1 := by
  rw [multiBlockAccessProb_apply]
  have h1 : 0 < (1 - δ) ^ N := pow_pos (by linarith) N
  have h2 : (1 - δ) ^ N < 1 := pow_lt_one₀ (by linarith) (by linarith) (by omega)
  constructor <;> linarith

/-- For $\delta \in [0, 1]$, `multiBlockAccessProb δ N` is monotone non-decreasing in the number of
access blocks $N$. -/
theorem multiBlockAccessProb_mono_blocks {δ : ℝ} {N₁ N₂ : ℕ}
    (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hN : N₁ ≤ N₂) :
    multiBlockAccessProb δ N₁ ≤ multiBlockAccessProb δ N₂ := by
  rw [multiBlockAccessProb_apply, multiBlockAccessProb_apply]
  have hpow : (1 - δ) ^ N₂ ≤ (1 - δ) ^ N₁ :=
    pow_le_pow_of_le_one (by linarith) (by linarith) hN
  linarith

/-- For $\delta \in (0, 1)$, `multiBlockAccessProb δ N` is strictly increasing in the number of
access blocks $N$. -/
theorem multiBlockAccessProb_strictMono_blocks {δ : ℝ} {N₁ N₂ : ℕ}
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hN : N₁ < N₂) :
    multiBlockAccessProb δ N₁ < multiBlockAccessProb δ N₂ := by
  rw [multiBlockAccessProb_apply, multiBlockAccessProb_apply]
  have hpow : (1 - δ) ^ N₂ < (1 - δ) ^ N₁ :=
    pow_lt_pow_right_of_lt_one₀ (by linarith) (by linarith) hN
  linarith

/-- For $0 \le \delta_1 \le \delta_2 \le 1$, `multiBlockAccessProb δ N` is monotone non-decreasing
in the ALOHA access parameter $\delta$. -/
theorem multiBlockAccessProb_mono_aloha {δ₁ δ₂ : ℝ} (N : ℕ)
    (hδ : δ₁ ≤ δ₂) (hδ₂ : δ₂ ≤ 1) :
    multiBlockAccessProb δ₁ N ≤ multiBlockAccessProb δ₂ N := by
  rw [multiBlockAccessProb_apply, multiBlockAccessProb_apply]
  have hpow : (1 - δ₂) ^ N ≤ (1 - δ₁) ^ N :=
    pow_le_pow_left₀ (by linarith) (by linarith) N
  linarith

/-- The QoS service tracking probability $(1 - (1 - \delta)^N) P_{\mathrm{t}}$ that the target is
successfully tracked in at least one access attempt within the latency deadline (Section IV,
line 395 and Equation (12) objective). -/
def qosServiceTrackingProb (δ : ℝ) (N : ℕ) (P_t : ℝ) : ℝ :=
  multiBlockAccessProb δ N * P_t

/-- Unfolding identity for `qosServiceTrackingProb`. -/
theorem qosServiceTrackingProb_def (δ : ℝ) (N : ℕ) (P_t : ℝ) :
    qosServiceTrackingProb δ N P_t = multiBlockAccessProb δ N * P_t := by
  rfl

@[simp, grind =]
theorem qosServiceTrackingProb_apply (δ : ℝ) (N : ℕ) (P_t : ℝ) :
    qosServiceTrackingProb δ N P_t = (1 - (1 - δ) ^ N) * P_t := by
  rfl

/-- Spatial-correlation expectation factorization identity (Section IV, line 395): for a fixed
ALOHA access probability $\delta$ and block count $N$, the expectation of
$(1 - (1 - \delta)^N) F_L(\nu)$ over the spatial network realization equals
$(1 - (1 - \delta)^N) \mathbb{E}[F_L(\nu)]$. -/
theorem integral_multiBlockAccessProb_mul_condCCDF {Ω_p : Type*} [MeasurableSpace Ω_p]
    (μ : Measure Ω_p) (δ : ℝ) (N : ℕ) (F_L : Ω_p → ℝ) :
    (∫ ω, multiBlockAccessProb δ N * F_L ω ∂μ) =
      qosServiceTrackingProb δ N (∫ ω, F_L ω ∂μ) :=
  MeasureTheory.integral_const_mul (multiBlockAccessProb δ N) F_L

/-- For a single block ($N = 1$), the QoS service tracking probability reduces to
$\delta P_{\mathrm{t}}$ (matching the single-block objective plotted in Section V-A, line 422). -/
theorem qosServiceTrackingProb_one_block (δ P_t : ℝ) :
    qosServiceTrackingProb δ 1 P_t = δ * P_t := by
  simp [qosServiceTrackingProb_apply]

/-- Extreme boundary allocation 1 (Section IV, line 397): allotting the entire latency period to a
single block ($T_{\mathrm{L}} = T W$ with $T \ge 1, W > 0$) yields $N = 1$ and service tracking
probability $\delta P_{\mathrm{t}}$. -/
theorem qosServiceTrackingProb_full_latency {W : ℝ} {T : ℕ} (δ P_t : ℝ)
    (hW : 0 < W) (hT : 1 ≤ T) :
    qosServiceTrackingProb δ (accessBlockCount ((T : ℝ) * W) W T) P_t = δ * P_t := by
  rw [accessBlockCount_full_latency hW hT, qosServiceTrackingProb_one_block]

/-- Fundamental frame-design trade-off (Section IV, line 397): for $\delta \in [0, 1]$,
$T_{\mathrm{L}} \ge 0$, $W > 0$, and $1 \le T_2 \le T_1$, a shorter block length $T_2$ yields a
larger or equal multi-block activation probability
$1 - (1 - \delta)^{N(T_1)} \le 1 - (1 - \delta)^{N(T_2)}$, whereas a longer block length $T_1$
yields a larger or equal per-block tracking probability
$P_{\mathrm{t}}(T_2) \le P_{\mathrm{t}}(T_1)$ whenever $T \mapsto P_{\mathrm{t}}(T)$ is monotone
non-decreasing. -/
theorem frame_design_access_vs_tracking_tradeoff {T_L W δ : ℝ} {T₁ T₂ : ℕ} {P_t : ℕ → ℝ}
    (hTL : 0 ≤ T_L) (hW : 0 < W) (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (hT₂ : 1 ≤ T₂) (hT : T₂ ≤ T₁) (hPt : Monotone P_t) :
    multiBlockAccessProb δ (accessBlockCount T_L W T₁) ≤
        multiBlockAccessProb δ (accessBlockCount T_L W T₂) ∧
      P_t T₂ ≤ P_t T₁ :=
  ⟨multiBlockAccessProb_mono_blocks hδ₀ hδ₁ (accessBlockCount_anti_blockLength hTL hW hT₂ hT),
    hPt hT⟩

/-! ### 3. Remarks 4 and 5: Full-Interference Single-Block Optimality and Finite Search Space -/

/-- Remark 4 (`\label{remark:full_interference}`, lines 407–411): in the full-interference regime
$\delta = 1$ (no MAC contention), the QoS service tracking probability equals $P_{\mathrm{t}}$ for
every block count $N \ge 1$. -/
theorem qosServiceTrackingProb_full_interference {N : ℕ} (hN : 1 ≤ N) (P_t : ℝ) :
    qosServiceTrackingProb 1 N P_t = P_t := by
  rw [qosServiceTrackingProb_def, multiBlockAccessProb_one_aloha hN, one_mul]

/-- Remark 4 optimality (`\label{remark:full_interference}`, lines 407–411): when $\delta = 1$,
for any per-block tracking probability $T \mapsto P_{\mathrm{t}}(T)$ that is monotone
non-decreasing in the block length $T$ and any block-length schedule $N \mapsto T(N)$ with
$T(N) \le T(1)$, selecting $N = 1$ maximizes `qosServiceTrackingProb 1 N (P_t (T N))` over all
$N \ge 1$. -/
theorem full_interference_single_block_optimal {N : ℕ} {T : ℕ → ℕ} {P_t : ℕ → ℝ}
    (hN : 1 ≤ N) (hT : T N ≤ T 1) (hPt : Monotone P_t) :
    qosServiceTrackingProb 1 N (P_t (T N)) ≤ qosServiceTrackingProb 1 1 (P_t (T 1)) := by
  rw [qosServiceTrackingProb_full_interference hN,
    qosServiceTrackingProb_full_interference le_rfl]
  exact hPt hT

/-- The largest integer block length $T(N) = \lfloor \frac{T_{\mathrm{L}}}{N W} \rfloor$ fitting
$N$ blocks of pulse width $W$ into latency deadline $T_{\mathrm{L}}$. -/
noncomputable def blockLengthOfCount (T_L W : ℝ) (N : ℕ) : ℕ :=
  ⌊T_L / ((N : ℝ) * W)⌋₊

/-- Unfolding identity for `blockLengthOfCount`. -/
theorem blockLengthOfCount_def (T_L W : ℝ) (N : ℕ) :
    blockLengthOfCount T_L W N = ⌊T_L / ((N : ℝ) * W)⌋₊ := by
  rfl

@[simp, grind =]
theorem blockLengthOfCount_apply (T_L W : ℝ) (N : ℕ) :
    blockLengthOfCount T_L W N = ⌊T_L / ((N : ℝ) * W)⌋₊ := by
  rfl

/-- For $T_{\mathrm{L}} \ge 0$, $W > 0$, and $N \ge 1$, the block length
`blockLengthOfCount T_L W N` is maximized at $N = 1$. -/
theorem blockLengthOfCount_le_one {T_L W : ℝ} {N : ℕ}
    (hTL : 0 ≤ T_L) (hW : 0 < W) (hN : 1 ≤ N) :
    blockLengthOfCount T_L W N ≤ blockLengthOfCount T_L W 1 :=
  accessBlockCount_anti_blockLength hTL hW le_rfl hN

/-- Remark 4 applied to the canonical block-length schedule
`blockLengthOfCount T_L W N = ⌊T_L / (N * W)⌋₊`: in the full-interference regime $\delta = 1$,
$N = 1$ achieves the maximum QoS service tracking probability over all $N \ge 1$. -/
theorem full_interference_schedule_single_block_optimal {T_L W : ℝ} {N : ℕ} {P_t : ℕ → ℝ}
    (hTL : 0 ≤ T_L) (hW : 0 < W) (hN : 1 ≤ N) (hPt : Monotone P_t) :
    qosServiceTrackingProb 1 N (P_t (blockLengthOfCount T_L W N)) ≤
      qosServiceTrackingProb 1 1 (P_t (blockLengthOfCount T_L W 1)) :=
  full_interference_single_block_optimal hN (blockLengthOfCount_le_one hTL hW hN) hPt

/-- Remark 5 (lines 412–415): the finite set
$\{1, \dots, \lfloor T_{\mathrm{L}} / (\nu W) \rfloor\}$ of feasible block counts $N$ satisfying
the reliability constraint of Equation (12). -/
noncomputable def feasibleBlockCounts (T_L W : ℝ) (ν : ℕ) : Finset ℕ :=
  Finset.Icc 1 (maxBlockCountBound T_L W ν)

/-- Unfolding identity for `feasibleBlockCounts`. -/
theorem feasibleBlockCounts_def (T_L W : ℝ) (ν : ℕ) :
    feasibleBlockCounts T_L W ν = Finset.Icc 1 (maxBlockCountBound T_L W ν) := by
  rfl

@[simp, grind =]
theorem mem_feasibleBlockCounts_iff {N : ℕ} {T_L W : ℝ} {ν : ℕ} :
    N ∈ feasibleBlockCounts T_L W ν ↔ 1 ≤ N ∧ N ≤ maxBlockCountBound T_L W ν := by
  rw [feasibleBlockCounts_def]
  exact Finset.mem_Icc

/-- For any block length $T$ satisfying $1 \le \nu \le T$ and $T W \le T_{\mathrm{L}}$ (with
$W > 0$), the induced block count `accessBlockCount T_L W T` belongs to the finite search space
`feasibleBlockCounts T_L W ν`. -/
theorem accessBlockCount_mem_feasibleBlockCounts {T_L W : ℝ} {ν T : ℕ}
    (hW : 0 < W) (hν : 1 ≤ ν) (hνT : ν ≤ T) (hTL : (T : ℝ) * W ≤ T_L) :
    accessBlockCount T_L W T ∈ feasibleBlockCounts T_L W ν := by
  have hT : 1 ≤ T := le_trans hν hνT
  have hT_pos : (0 : ℝ) < T := by exact_mod_cast hT
  have hTL_nonneg : 0 ≤ T_L := le_trans (mul_pos hT_pos hW).le hTL
  rw [mem_feasibleBlockCounts_iff]
  exact ⟨one_le_accessBlockCount_of_le hW hT hTL,
    accessBlockCount_le_maxBlockCountBound hTL_nonneg hW hν hνT⟩

/-- Remark 5 lookup-table existence guarantee (lines 412–415): over any nonempty finite set of
candidate access probabilities $\Delta$ and any nonempty finite set of candidate block lengths
$\mathcal{T}$, there exists an optimal frame-design pair
$(\delta^*, T^*) \in \Delta \times \mathcal{T}$ maximizing the Equation (12) QoS objective
`qosServiceTrackingProb δ (accessBlockCount T_L W T) (P_t δ T)`. -/
theorem exists_optimal_frame_design {Δ : Finset ℝ} {𝓣 : Finset ℕ}
    (hΔ : Δ.Nonempty) (h𝓣 : 𝓣.Nonempty) (T_L W : ℝ) (P_t : ℝ → ℕ → ℝ) :
    ∃ δ_opt ∈ Δ, ∃ T_opt ∈ 𝓣,
      ∀ δ ∈ Δ, ∀ T ∈ 𝓣,
        qosServiceTrackingProb δ (accessBlockCount T_L W T) (P_t δ T) ≤
          qosServiceTrackingProb δ_opt (accessBlockCount T_L W T_opt) (P_t δ_opt T_opt) := by
  obtain ⟨⟨δ_opt, T_opt⟩, hmem, hmax⟩ :=
    Finset.exists_max_image (Δ ×ˢ 𝓣)
      (fun p : ℝ × ℕ ↦ qosServiceTrackingProb p.1 (accessBlockCount T_L W p.2) (P_t p.1 p.2))
      (hΔ.product h𝓣)
  rw [Finset.mem_product] at hmem
  refine ⟨δ_opt, hmem.1, T_opt, hmem.2, fun δ hδ T hT ↦ ?_⟩
  exact hmax (δ, T) (Finset.mem_product.mpr ⟨hδ, hT⟩)

/-! ### 4. Zero-Smuggling Spatial Instantiations of Theorems 2–3, Corollary 1, and QoS -/

/-- The unconditional per-block tracking probability $P_{\mathrm{t}}$ obtained by evaluating the
binomial moment expansion `trackingProb` of Theorem 3 on the exact spatial conditional detection
moment sequence `trueCondDetectionMoment` derived on `(SpatialOmega, spatialProb)` (Section III,
Equation (10), and Section IV, Equation (12)). -/
noncomputable def plcpTrackingProb (lam_L lam_v δ γ ξ_0 R α Ω : ℝ) (T ν : ℕ) : ℝ :=
  trackingProb T ν (trueCondDetectionMoment lam_L lam_v δ γ ξ_0 R α Ω)

/-- Unfolding identity for `plcpTrackingProb`. -/
theorem plcpTrackingProb_def (lam_L lam_v δ γ ξ_0 R α Ω : ℝ) (T ν : ℕ) :
    plcpTrackingProb lam_L lam_v δ γ ξ_0 R α Ω T ν =
      trackingProb T ν (trueCondDetectionMoment lam_L lam_v δ γ ξ_0 R α Ω) := by
  rfl

@[simp, grind =]
theorem plcpTrackingProb_apply (lam_L lam_v δ γ ξ_0 R α Ω : ℝ) (T ν : ℕ) :
    plcpTrackingProb lam_L lam_v δ γ ξ_0 R α Ω T ν =
      trackingProb T ν (trueCondDetectionMoment lam_L lam_v δ γ ξ_0 R α Ω) := by
  rfl

/-- Spatial instantiation of Theorem 3 (`\label{theo:cond_ccdf_burst}`, Equation (10)): integrating
de Moivre's conditional CCDF $F_L(\nu)$ of `spatialCondDetectionProb` over `(SpatialOmega,
spatialProb lam_L lam_v δ R)` equals `plcpTrackingProb lam_L lam_v δ γ ξ_0 R α Ω T ν`, with no
external moment hypothesis. -/
theorem integral_spatial_deMoivreCCDF_eq_plcpTrackingProb
    {lam_L lam_v δ γ ξ_0 R α Ω : ℝ} (hlamL : 0 ≤ lam_L) (hlamv : 0 ≤ lam_v)
    (hδ : 0 ≤ δ) (hγ : 0 ≤ γ) (hξ : 0 < ξ_0) (hR : 0 < R) (T ν : ℕ) :
    (∫ ω, deMoivreCCDF T ν (spatialCondDetectionProb γ ξ_0 R α Ω ω)
      ∂spatialProb lam_L lam_v δ R) =
      plcpTrackingProb lam_L lam_v δ γ ξ_0 R α Ω T ν := by
  rw [plcpTrackingProb_apply]
  exact integral_deMoivreCCDF_eq_trackingProb (spatialProb lam_L lam_v δ R)
    (spatialCondDetectionProb γ ξ_0 R α Ω)
    (trueCondDetectionMoment lam_L lam_v δ γ ξ_0 R α Ω) T ν
    (integrable_spatialCondDetectionProb_pow hγ hξ hR)
    (fun k ↦ (integral_spatialCondDetectionProb_pow_eq hlamL hlamv hδ hγ hξ hR k).symm)

private lemma integrable_spatial_deMoivreCCDF {lam_L lam_v δ γ ξ_0 R α Ω : ℝ}
    (hγ : 0 ≤ γ) (hξ : 0 < ξ_0) (hR : 0 < R) (T ν : ℕ) :
    Integrable (fun ω ↦ deMoivreCCDF T ν (spatialCondDetectionProb γ ξ_0 R α Ω ω))
      (spatialProb lam_L lam_v δ R) := by
  simp_rw [deMoivreCCDF_eq_trackingProb T ν, trackingProb_def]
  have hint := integrable_spatialCondDetectionProb_pow (lam_L := lam_L) (lam_v := lam_v)
    (δ := δ) (α := α) (Ω := Ω) hγ hξ hR
  refine integrable_finsetSum _ fun l _ ↦ ?_
  exact ((integrable_finsetSum _ fun _ _ ↦ (hint _).const_mul _).add
    ((integrable_finsetSum _ fun _ _ ↦ (hint _).const_mul _).const_mul _)).const_mul _

/-- Unit-interval probability bounds $0 \le P_{\mathrm{t}}(T, \nu) \le 1$ for `plcpTrackingProb`
whenever $1 \le \nu \le T$ and physical parameters are nonnegative ($0 < \xi_0, R$). -/
theorem plcpTrackingProb_bounds
    {lam_L lam_v δ γ ξ_0 R α Ω : ℝ} (hlamL : 0 ≤ lam_L) (hlamv : 0 ≤ lam_v)
    (hδ : 0 ≤ δ) (hγ : 0 ≤ γ) (hξ : 0 < ξ_0) (hR : 0 < R)
    {T ν : ℕ} (hν : 1 ≤ ν) (hT : ν ≤ T) :
    0 ≤ plcpTrackingProb lam_L lam_v δ γ ξ_0 R α Ω T ν ∧
      plcpTrackingProb lam_L lam_v δ γ ξ_0 R α Ω T ν ≤ 1 := by
  rw [plcpTrackingProb_apply]
  exact trackingProb_bounds_of_unit_interval (spatialProb lam_L lam_v δ R)
    (spatialCondDetectionProb γ ξ_0 R α Ω)
    (trueCondDetectionMoment lam_L lam_v δ γ ξ_0 R α Ω) hν hT
    (fun ω ↦ ⟨(spatialCondDetectionProb_nonneg_and_le hγ hξ hR ω).1,
      spatialCondDetectionProb_le_one hγ hξ hR ω⟩)
    (integrable_spatialCondDetectionProb_pow hγ hξ hR)
    (fun k ↦ (integral_spatialCondDetectionProb_pow_eq hlamL hlamv hδ hγ hξ hR k).symm)

/-- Exact evaluation of `plcpTrackingProb` at the minimum feasible block length $T = \nu \ge 1$:
$P_{\mathrm{t}}(\nu, \nu) = \zeta(\nu)$. -/
theorem plcpTrackingProb_self
    {lam_L lam_v δ γ ξ_0 R α Ω : ℝ} (hlamL : 0 ≤ lam_L) (hlamv : 0 ≤ lam_v)
    (hδ : 0 ≤ δ) (hγ : 0 ≤ γ) (hξ : 0 < ξ_0) (hR : 0 < R)
    {ν : ℕ} (hν : 1 ≤ ν) :
    plcpTrackingProb lam_L lam_v δ γ ξ_0 R α Ω ν ν =
      trueCondDetectionMoment lam_L lam_v δ γ ξ_0 R α Ω ν := by
  rw [← integral_spatial_deMoivreCCDF_eq_plcpTrackingProb hlamL hlamv hδ hγ hξ hR ν ν]
  simp_rw [deMoivreCCDF_self hν]
  exact integral_spatialCondDetectionProb_pow_eq hlamL hlamv hδ hγ hξ hR ν

/-- Extreme boundary allocation 2 (Section IV, line 397): setting the block length equal to the
reliability requirement ($T = \nu \ge 1$, where `plcpTrackingProb ... ν ν` equals
`trueCondDetectionMoment ... ν`) maximizes the block count at
$N = \lfloor T_{\mathrm{L}} / (\nu W) \rfloor$ and gives service tracking probability
$(1 - (1 - \delta)^{\lfloor T_{\mathrm{L}} / (\nu W) \rfloor}) \zeta(\nu)$. -/
theorem qosServiceTrackingProb_min_blockLength
    (T_L W : ℝ) {lam_L lam_v δ γ ξ_0 R α Ω : ℝ}
    (hlamL : 0 ≤ lam_L) (hlamv : 0 ≤ lam_v) (hδ : 0 ≤ δ)
    (hγ : 0 ≤ γ) (hξ : 0 < ξ_0) (hR : 0 < R) {ν : ℕ} (hν : 1 ≤ ν) :
    qosServiceTrackingProb δ (accessBlockCount T_L W ν)
        (plcpTrackingProb lam_L lam_v δ γ ξ_0 R α Ω ν ν) =
      (1 - (1 - δ) ^ ⌊T_L / ((ν : ℝ) * W)⌋₊) *
        trueCondDetectionMoment lam_L lam_v δ γ ξ_0 R α Ω ν := by
  rw [plcpTrackingProb_self hlamL hlamv hδ hγ hξ hR hν,
    qosServiceTrackingProb_apply, accessBlockCount_apply]

/-- Whenever the block length $T$ is strictly smaller than the required consecutive run length
$\nu$, `plcpTrackingProb` vanishes because the outer sum over `Finset.Icc 1 0` is empty. -/
theorem plcpTrackingProb_eq_zero_of_lt (lam_L lam_v δ γ ξ_0 R α Ω : ℝ)
    {T ν : ℕ} (hT : T < ν) :
    plcpTrackingProb lam_L lam_v δ γ ξ_0 R α Ω T ν = 0 := by
  rw [plcpTrackingProb_apply, trackingProb_apply, Nat.div_eq_of_lt (by omega : T + 1 < ν + 1)]
  simp

/-- Monotonicity of the unconditional per-block tracking probability `plcpTrackingProb` in the
block length $T$ for fixed $\nu \ge 1$ and nonnegative physical parameters ($0 < \xi_0, R$). -/
theorem plcpTrackingProb_mono_blockLength
    {lam_L lam_v δ γ ξ_0 R α Ω : ℝ} (hlamL : 0 ≤ lam_L) (hlamv : 0 ≤ lam_v)
    (hδ : 0 ≤ δ) (hγ : 0 ≤ γ) (hξ : 0 < ξ_0) (hR : 0 < R)
    {ν : ℕ} (hν : 1 ≤ ν) :
    Monotone (fun T ↦ plcpTrackingProb lam_L lam_v δ γ ξ_0 R α Ω T ν) := by
  intro T₁ T₂ hT
  dsimp only
  by_cases h₁ : T₁ < ν
  · rw [plcpTrackingProb_eq_zero_of_lt lam_L lam_v δ γ ξ_0 R α Ω h₁]
    by_cases h₂ : T₂ < ν
    · rw [plcpTrackingProb_eq_zero_of_lt lam_L lam_v δ γ ξ_0 R α Ω h₂]
    · exact (plcpTrackingProb_bounds hlamL hlamv hδ hγ hξ hR hν (not_lt.mp h₂)).1
  · have hνT₁ : ν ≤ T₁ := not_lt.mp h₁
    rw [← integral_spatial_deMoivreCCDF_eq_plcpTrackingProb hlamL hlamv hδ hγ hξ hR T₁ ν,
      ← integral_spatial_deMoivreCCDF_eq_plcpTrackingProb hlamL hlamv hδ hγ hξ hR T₂ ν]
    refine MeasureTheory.integral_mono
      (integrable_spatial_deMoivreCCDF hγ hξ hR T₁ ν)
      (integrable_spatial_deMoivreCCDF hγ hξ hR T₂ ν) fun ω ↦ ?_
    exact deMoivreCCDF_mono_left hν hνT₁ hT
      (spatialCondDetectionProb_nonneg_and_le hγ hξ hR ω).1
      (spatialCondDetectionProb_le_one hγ hξ hR ω)

/-- Concrete Section IV frame-design trade-off (line 397) instantiated directly on
`plcpTrackingProb`, without any abstract monotonicity hypothesis on $P_{\mathrm{t}}$. -/
theorem plcp_frame_design_access_vs_tracking_tradeoff
    {T_L W lam_L lam_v δ γ ξ_0 R α Ω : ℝ} {T₁ T₂ ν : ℕ}
    (hTL : 0 ≤ T_L) (hW : 0 < W) (hlamL : 0 ≤ lam_L) (hlamv : 0 ≤ lam_v)
    (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hγ : 0 ≤ γ) (hξ : 0 < ξ_0) (hR : 0 < R)
    (hν : 1 ≤ ν) (hT₂ : 1 ≤ T₂) (hT : T₂ ≤ T₁) :
    multiBlockAccessProb δ (accessBlockCount T_L W T₁) ≤
        multiBlockAccessProb δ (accessBlockCount T_L W T₂) ∧
      plcpTrackingProb lam_L lam_v δ γ ξ_0 R α Ω T₂ ν ≤
        plcpTrackingProb lam_L lam_v δ γ ξ_0 R α Ω T₁ ν :=
  frame_design_access_vs_tracking_tradeoff hTL hW hδ₀ hδ₁ hT₂ hT
    (plcpTrackingProb_mono_blockLength hlamL hlamv hδ₀ hγ hξ hR hν)

/-- Concrete Remark 4 single-block optimality (`\label{remark:full_interference}`, lines 407–411)
evaluated directly on `plcpTrackingProb` at $\delta = 1$, without any abstract monotonicity
hypothesis on $P_{\mathrm{t}}$. -/
theorem full_interference_plcp_single_block_optimal
    {lam_L lam_v γ ξ_0 R α Ω : ℝ} (hlamL : 0 ≤ lam_L) (hlamv : 0 ≤ lam_v)
    (hγ : 0 ≤ γ) (hξ : 0 < ξ_0) (hR : 0 < R)
    {N ν : ℕ} {T : ℕ → ℕ} (hN : 1 ≤ N) (hν : 1 ≤ ν) (hT : T N ≤ T 1) :
    qosServiceTrackingProb 1 N (plcpTrackingProb lam_L lam_v 1 γ ξ_0 R α Ω (T N) ν) ≤
      qosServiceTrackingProb 1 1 (plcpTrackingProb lam_L lam_v 1 γ ξ_0 R α Ω (T 1) ν) :=
  full_interference_single_block_optimal hN hT
    (plcpTrackingProb_mono_blockLength hlamL hlamv zero_le_one hγ hξ hR hν)

/-- Concrete Remark 4 optimality on `plcpTrackingProb` with the canonical block-length schedule
`blockLengthOfCount T_L W N = ⌊T_L / (N * W)⌋₊` at $\delta = 1$. -/
theorem full_interference_plcp_schedule_single_block_optimal
    {T_L W lam_L lam_v γ ξ_0 R α Ω : ℝ} (hTL : 0 ≤ T_L) (hW : 0 < W)
    (hlamL : 0 ≤ lam_L) (hlamv : 0 ≤ lam_v) (hγ : 0 ≤ γ) (hξ : 0 < ξ_0) (hR : 0 < R)
    {N ν : ℕ} (hN : 1 ≤ N) (hν : 1 ≤ ν) :
    qosServiceTrackingProb 1 N
        (plcpTrackingProb lam_L lam_v 1 γ ξ_0 R α Ω (blockLengthOfCount T_L W N) ν) ≤
      qosServiceTrackingProb 1 1
        (plcpTrackingProb lam_L lam_v 1 γ ξ_0 R α Ω (blockLengthOfCount T_L W 1) ν) :=
  full_interference_schedule_single_block_optimal hTL hW hN
    (plcpTrackingProb_mono_blockLength hlamL hlamv zero_le_one hγ hξ hR hν)

/-- Concrete Remark 5 lookup-table existence guarantee (lines 412–415) for the Equation (12)
QoS service tracking objective evaluated directly on `plcpTrackingProb`. -/
theorem exists_optimal_plcp_frame_design {Δ : Finset ℝ} {𝓣 : Finset ℕ}
    (hΔ : Δ.Nonempty) (h𝓣 : 𝓣.Nonempty) (T_L W lam_L lam_v γ ξ_0 R α Ω : ℝ) (ν : ℕ) :
    ∃ δ_opt ∈ Δ, ∃ T_opt ∈ 𝓣,
      ∀ δ ∈ Δ, ∀ T ∈ 𝓣,
        qosServiceTrackingProb δ (accessBlockCount T_L W T)
            (plcpTrackingProb lam_L lam_v δ γ ξ_0 R α Ω T ν) ≤
          qosServiceTrackingProb δ_opt (accessBlockCount T_L W T_opt)
            (plcpTrackingProb lam_L lam_v δ_opt γ ξ_0 R α Ω T_opt ν) :=
  exists_optimal_frame_design hΔ h𝓣 T_L W
    (fun δ T ↦ plcpTrackingProb lam_L lam_v δ γ ξ_0 R α Ω T ν)

/-- End-to-end zero-smuggling spatial expectation factorization for the multi-block QoS tracking
probability (Section IV, line 395): integrating
`(1 - (1 - δ)^N) * deMoivreCCDF T ν (spatialCondDetectionProb γ ξ_0 R α Ω ω)` against
`spatialProb lam_L lam_v δ R` equals `qosServiceTrackingProb δ N (plcpTrackingProb ...)`. -/
theorem integral_multiBlockAccessProb_mul_deMoivreCCDF_eq
    {lam_L lam_v δ γ ξ_0 R α Ω : ℝ} (hlamL : 0 ≤ lam_L) (hlamv : 0 ≤ lam_v)
    (hδ : 0 ≤ δ) (hγ : 0 ≤ γ) (hξ : 0 < ξ_0) (hR : 0 < R) (N T ν : ℕ) :
    (∫ ω, multiBlockAccessProb δ N *
        deMoivreCCDF T ν (spatialCondDetectionProb γ ξ_0 R α Ω ω)
      ∂spatialProb lam_L lam_v δ R) =
      qosServiceTrackingProb δ N (plcpTrackingProb lam_L lam_v δ γ ξ_0 R α Ω T ν) := by
  rw [integral_multiBlockAccessProb_mul_condCCDF,
    integral_spatial_deMoivreCCDF_eq_plcpTrackingProb hlamL hlamv hδ hγ hξ hR T ν]

/-- Spatial instantiation of Theorem 2 part 1 (`\label{prop:burstproperty}`, line 350): on
`(SpatialOmega, spatialProb)`, the expected number of overlapping length-$\nu$ tracking bursts in a
$T$-slot block ($\nu \le T$) equals `(T - ν + 1) * trueCondDetectionMoment ... ν`. -/
theorem integral_spatial_expected_overlappingBurstCount
    {lam_L lam_v δ γ ξ_0 R α Ω : ℝ} (hlamL : 0 ≤ lam_L) (hlamv : 0 ≤ lam_v)
    (hδ : 0 ≤ δ) (hγ : 0 ≤ γ) (hξ : 0 < ξ_0) (hR : 0 < R)
    {T ν : ℕ} (hT : ν ≤ T) :
    (∫ ω, (∑ c : Fin T → Bool,
        slotConfigProb (spatialCondDetectionProb γ ξ_0 R α Ω ω) c *
          (overlappingBurstCount c ν : ℝ)) ∂spatialProb lam_L lam_v δ R) =
      ((T - ν + 1 : ℕ) : ℝ) * trueCondDetectionMoment lam_L lam_v δ γ ξ_0 R α Ω ν :=
  (integral_expected_overlappingBurstCount (spatialProb lam_L lam_v δ R)
    (spatialCondDetectionProb γ ξ_0 R α Ω)
    (trueCondDetectionMoment lam_L lam_v δ γ ξ_0 R α Ω) hT
    (integral_spatialCondDetectionProb_pow_eq hlamL hlamv hδ hγ hξ hR ν).symm).1

/-- Spatial instantiation of the repaired Theorem 2 expected maximum run length: on
`(SpatialOmega, spatialProb)`, the unconditional expectation $\mathbb{E}[L]$ equals
$\sum_{\nu=1}^T P_{\mathrm{t}}(T, \nu)$. -/
theorem integral_spatial_expected_maxRunLength_eq_sum
    {lam_L lam_v δ γ ξ_0 R α Ω : ℝ} (hlamL : 0 ≤ lam_L) (hlamv : 0 ≤ lam_v)
    (hδ : 0 ≤ δ) (hγ : 0 ≤ γ) (hξ : 0 < ξ_0) (hR : 0 < R) (T : ℕ) :
    (∫ ω, (∑ c : Fin T → Bool,
        slotConfigProb (spatialCondDetectionProb γ ξ_0 R α Ω ω) c *
          (maxRunLength c : ℝ)) ∂spatialProb lam_L lam_v δ R) =
      ∑ ν ∈ Finset.Icc 1 T, plcpTrackingProb lam_L lam_v δ γ ξ_0 R α Ω T ν := by
  simp_rw [plcpTrackingProb_apply]
  exact integral_expected_maxRunLength_eq_sum_trackingProb (spatialProb lam_L lam_v δ R)
    (spatialCondDetectionProb γ ξ_0 R α Ω)
    (trueCondDetectionMoment lam_L lam_v δ γ ξ_0 R α Ω) T
    (integrable_spatialCondDetectionProb_pow hγ hξ hR)
    (fun k ↦ (integral_spatialCondDetectionProb_pow_eq hlamL hlamv hδ hγ hξ hR k).symm)

/-- Spatial instantiation of the Theorem 2 Clause-2 disproof (`\label{prop:burstproperty}`,
`main.tex:350`): directly on `(SpatialOmega, spatialProb, spatialCondDetectionProb,
trueCondDetectionMoment)`, for every block length $T \ge 1$, the paper's truncated formula
`paperExpectedTrackingLength T (trueCondDetectionMoment ...)` is strictly smaller than the
unconditional expected maximum run length $\mathbb{E}[L]$. -/
theorem integral_spatial_paperExpectedTrackingLength_lt_expected_maxRunLength
    {lam_L lam_v δ γ ξ_0 R α Ω : ℝ} (hlamL : 0 ≤ lam_L) (hlamv : 0 ≤ lam_v)
    (hδ : 0 ≤ δ) (hγ : 0 ≤ γ) (hξ : 0 < ξ_0) (hR : 0 < R)
    {T : ℕ} (hT : 1 ≤ T) :
    paperExpectedTrackingLength T (trueCondDetectionMoment lam_L lam_v δ γ ξ_0 R α Ω) <
      ∫ ω, (∑ c : Fin T → Bool,
        slotConfigProb (spatialCondDetectionProb γ ξ_0 R α Ω ω) c *
          (maxRunLength c : ℝ)) ∂spatialProb lam_L lam_v δ R := by
  have h_int_max : Integrable (fun ω ↦ ∑ c : Fin T → Bool,
      slotConfigProb (spatialCondDetectionProb γ ξ_0 R α Ω ω) c * (maxRunLength c : ℝ))
      (spatialProb lam_L lam_v δ R) := by
    simp_rw [expected_maxRunLength_eq_sum_deMoivreCCDF]
    exact integrable_finsetSum _ fun ν _ ↦ integrable_spatial_deMoivreCCDF hγ hξ hR T ν
  exact integral_paperExpectedTrackingLength_lt_expected_maxRunLength
    (spatialProb lam_L lam_v δ R) (spatialCondDetectionProb γ ξ_0 R α Ω)
    (trueCondDetectionMoment lam_L lam_v δ γ ξ_0 R α Ω) hT
    (fun ω ↦ ⟨(spatialCondDetectionProb_nonneg_and_le hγ hξ hR ω).1,
      spatialCondDetectionProb_le_one hγ hξ hR ω⟩)
    (fun l _ ↦ integrable_spatialCondDetectionProb_pow hγ hξ hR l)
    h_int_max
    (fun l _ ↦ (integral_spatialCondDetectionProb_pow_eq hlamL hlamv hδ hγ hξ hR l).symm)
    (trueCondDetectionMoment_pos_and_le_one hlamL hlamv hδ hγ hξ hR (T + 1)).1

/-- Spatial instantiation of Corollary 1 (`main.tex`, lines 357–359): for $\gamma > 0$,
$\xi_0 > 0$, and $R > 0$, the partial sum $\sum_{l=1}^T \zeta(l)$ of the true spatial moments
converges as $T \to \infty$ to the infinite series $\sum_{l=1}^\infty \zeta(l)$. -/
theorem tendsto_sum_trueCondDetectionMoments_atTop
    {lam_L lam_v δ γ ξ_0 R α Ω : ℝ} (hlamL : 0 ≤ lam_L) (hlamv : 0 ≤ lam_v)
    (hδ : 0 ≤ δ) (hγ : 0 < γ) (hξ : 0 < ξ_0) (hR : 0 < R) :
    Filter.Tendsto
      (fun T : ℕ ↦ ∑ l ∈ Finset.Icc 1 T, trueCondDetectionMoment lam_L lam_v δ γ ξ_0 R α Ω l)
      Filter.atTop
      (nhds (∑' l : ℕ, trueCondDetectionMoment lam_L lam_v δ γ ξ_0 R α Ω (l + 1))) :=
  tendsto_sum_moments_atTop
    ((summable_trueCondDetectionMoment (α := α) (Ω := Ω) hlamL hlamv hδ hγ hξ hR).comp_injective
      Nat.succ_injective)

/-! ### 5. Section V Non-Stationarity Models and Physical Network Benchmarks -/

/-- The exponential distance-thinning weight $f(x) = \exp(-\delta_{\mathrm{decay}} x)$ at distance
$x$ from the city center in the E1-PLCP inhomogeneous radar network model (Section V-E,
line 555). -/
noncomputable def e1PlcpThinningWeight (δ_decay x : ℝ) : ℝ :=
  Real.exp (-δ_decay * x)

/-- Unfolding identity for `e1PlcpThinningWeight`. -/
theorem e1PlcpThinningWeight_def (δ_decay x : ℝ) :
    e1PlcpThinningWeight δ_decay x = Real.exp (-δ_decay * x) := by
  rfl

@[simp, grind =]
theorem e1PlcpThinningWeight_apply (δ_decay x : ℝ) :
    e1PlcpThinningWeight δ_decay x = Real.exp (-δ_decay * x) := by
  rfl

/-- For $\delta_{\mathrm{decay}} \ge 0$ and $x \ge 0$, the E1-PLCP thinning weight lies in
$(0, 1]$. -/
theorem e1PlcpThinningWeight_pos_and_le_one {δ_decay x : ℝ}
    (hδ : 0 ≤ δ_decay) (hx : 0 ≤ x) :
    0 < e1PlcpThinningWeight δ_decay x ∧ e1PlcpThinningWeight δ_decay x ≤ 1 := by
  rw [e1PlcpThinningWeight_apply]
  refine ⟨Real.exp_pos _, ?_⟩
  rw [Real.exp_le_one_iff]
  nlinarith

/-- For $\delta_{\mathrm{decay}} > 0$, the E1-PLCP thinning weight is strictly decreasing in the
distance $x$ from the city center. -/
theorem e1PlcpThinningWeight_strictAnti {δ_decay : ℝ} (hδ : 0 < δ_decay) :
    StrictAnti (e1PlcpThinningWeight δ_decay) := by
  intro x₁ x₂ hlt
  rw [e1PlcpThinningWeight_apply, e1PlcpThinningWeight_apply, Real.exp_lt_exp]
  nlinarith

/-- The exponential line/point intensity function $\lambda(r) = \exp(-\delta_{\mathrm{decay}} r)$
at perpendicular distance $r$ from the origin in the E2-PLCP and E-BLCP inhomogeneous models
(Section V-E, line 555). -/
noncomputable def e2PlcpLineIntensity (δ_decay r : ℝ) : ℝ :=
  Real.exp (-δ_decay * r)

/-- Unfolding identity for `e2PlcpLineIntensity`. -/
theorem e2PlcpLineIntensity_def (δ_decay r : ℝ) :
    e2PlcpLineIntensity δ_decay r = Real.exp (-δ_decay * r) := by
  rfl

@[simp, grind =]
theorem e2PlcpLineIntensity_apply (δ_decay r : ℝ) :
    e2PlcpLineIntensity δ_decay r = Real.exp (-δ_decay * r) := by
  rfl

/-- For $\delta_{\mathrm{decay}} > 0$, the E2-PLCP radial line intensity
$r \mapsto \exp(-\delta_{\mathrm{decay}} r)$ is integrable over $(0, \infty)$. -/
theorem integrableOn_e2PlcpLineIntensity_Ioi {δ_decay : ℝ} (hδ : 0 < δ_decay) :
    IntegrableOn (e2PlcpLineIntensity δ_decay) (Set.Ioi 0) :=
  integrableOn_exp_mul_Ioi (by linarith) 0

/-- For $\delta_{\mathrm{decay}} > 0$, the total radial line intensity of the E2-PLCP model over
$r \in (0, \infty)$ is finite and equals
$\int_0^\infty \exp(-\delta_{\mathrm{decay}} r) \, \mathrm{d}r = 1 / \delta_{\mathrm{decay}}$. -/
theorem integral_e2PlcpLineIntensity_Ioi {δ_decay : ℝ} (hδ : 0 < δ_decay) :
    (∫ r in Set.Ioi (0 : ℝ), e2PlcpLineIntensity δ_decay r) = 1 / δ_decay := by
  change (∫ r in Set.Ioi (0 : ℝ), Real.exp (-δ_decay * r)) = 1 / δ_decay
  rw [integral_exp_mul_Ioi (by linarith) 0, mul_zero, Real.exp_zero, neg_div_neg_eq]

/-- Joint intended-domain benchmark verification on the physical automotive radar parameters of
Section V ($R = 15\,\text{m}$, $\alpha = 2$, $\Omega = \pi/18$,
$\theta = \pi/24 \in (\Omega/2, \Omega)$, $d = 15\,\text{m}$, $\lambda_v = 0.05\,\text{m}^{-1}$,
$\lambda_{\mathrm{L}} = 5 \times 10^{-4}\,\text{m}^{-1}$, $\delta = 0.5$, $\gamma = 1$,
$\xi_0 = 10^6$, $T_{\mathrm{L}} = 10\,\text{ms}$, $W = 0.2\,\text{ms}$, $T = 20$, $\nu = 6$):
verifies the active mutual-interference distance ordering $0 < a < d < b$, strict interiority of
the conditional detection probability $0 < P_{\mathrm{d}} < 1$, strict interiority of the true
spatial moment `trueCondDetectionMoment ... 6 ∈ (0, 1)`, probability bounds on
`plcpTrackingProb ... 20 6 ∈ [0, 1]`, feasibility of the block count $1 \le N \le N_{\max}$,
and strict interiority of the multi-block activation probability $1 - (1 - \delta)^N \in (0, 1)$. -/
theorem automotive_radar_system_benchmark {ι : Type*} (s : Finset ι) (d_w : ι → ℝ)
    (hd : ∀ w ∈ s, 0 < d_w w) :
    (0 < minInterferenceDist 15 (Real.pi / 24) (Real.pi / 18) ∧
      minInterferenceDist 15 (Real.pi / 24) (Real.pi / 18) < 15 ∧
      15 < maxInterferenceDist 15 (Real.pi / 24) (Real.pi / 18)) ∧
    (0 < condDetectionProb s 1 (10 ^ 6) 15 2 d_w ∧
      condDetectionProb s 1 (10 ^ 6) 15 2 d_w < 1) ∧
    (0 < trueCondDetectionMoment (5 / 10000) (5 / 100) (1 / 2) 1 (10 ^ 6) 15 2 (Real.pi / 18) 6 ∧
      trueCondDetectionMoment (5 / 10000) (5 / 100) (1 / 2) 1 (10 ^ 6) 15 2 (Real.pi / 18) 6 < 1) ∧
    (0 ≤ plcpTrackingProb (5 / 10000) (5 / 100) (1 / 2) 1 (10 ^ 6) 15 2 (Real.pi / 18) 20 6 ∧
      plcpTrackingProb (5 / 10000) (5 / 100) (1 / 2) 1 (10 ^ 6) 15 2 (Real.pi / 18) 20 6 ≤ 1) ∧
    (1 ≤ accessBlockCount 10 (1 / 5) 20 ∧
      accessBlockCount 10 (1 / 5) 20 ≤ maxBlockCountBound 10 (1 / 5) 6) ∧
    (0 < multiBlockAccessProb (1 / 2) (accessBlockCount 10 (1 / 5) 20) ∧
      multiBlockAccessProb (1 / 2) (accessBlockCount 10 (1 / 5) 20) < 1) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hchain :=
    active_interference_dist_chain (d := 15) (θ := Real.pi / 24) (Ω := Real.pi / 18)
      (by norm_num) (by linarith) (by linarith) (by linarith)
  have hpd_pos : 0 < condDetectionProb s 1 (10 ^ 6) 15 2 d_w :=
    (condDetectionProb_pos_and_le_one s (by norm_num) (by norm_num) (by norm_num) hd).1
  have hpd_lt_one : condDetectionProb s 1 (10 ^ 6) 15 2 d_w < 1 := by
    rw [condDetectionProb_apply]
    have hRpow : 0 < (15 : ℝ) ^ (-2 * (2 : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
    have hexp_lt : Real.exp (-1 / ((10 : ℝ) ^ 6 * (15 : ℝ) ^ (-2 * (2 : ℝ)))) < 1 := by
      rw [Real.exp_lt_one_iff]
      exact div_neg_of_neg_of_pos (by norm_num) (by positivity)
    have hprod_le : ∏ w ∈ s, interfererLaplaceFactor 1 15 2 (d_w w) ≤ 1 :=
      Finset.prod_le_one₀
        (fun w hw ↦
          (interfererLaplaceFactor_pos_and_le_one (α := 2)
            (by norm_num) (by norm_num) (hd w hw)).1.le)
        (fun w hw ↦
          (interfererLaplaceFactor_pos_and_le_one (α := 2)
            (by norm_num) (by norm_num) (hd w hw)).2)
    have hprod_nonneg : 0 ≤ ∏ w ∈ s, interfererLaplaceFactor 1 15 2 (d_w w) :=
      Finset.prod_nonneg fun w hw ↦
        (interfererLaplaceFactor_pos_and_le_one (α := 2)
          (by norm_num) (by norm_num) (hd w hw)).1.le
    nlinarith [Real.exp_pos (-1 / ((10 : ℝ) ^ 6 * (15 : ℝ) ^ (-2 * (2 : ℝ))))]
  have hmom_pos :
      0 < trueCondDetectionMoment (5 / 10000) (5 / 100) (1 / 2) 1 (10 ^ 6) 15 2
        (Real.pi / 18) 6 :=
    (trueCondDetectionMoment_pos_and_le_one (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) 6).1
  have hmom_lt :
      trueCondDetectionMoment (5 / 10000) (5 / 100) (1 / 2) 1 (10 ^ 6) 15 2
        (Real.pi / 18) 6 < 1 :=
    trueCondDetectionMoment_lt_one (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hpt_bounds :
      0 ≤ plcpTrackingProb (5 / 10000) (5 / 100) (1 / 2) 1 (10 ^ 6) 15 2
          (Real.pi / 18) 20 6 ∧
        plcpTrackingProb (5 / 10000) (5 / 100) (1 / 2) 1 (10 ^ 6) 15 2
          (Real.pi / 18) 20 6 ≤ 1 :=
    plcpTrackingProb_bounds (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega)
  have hN_low : 1 ≤ accessBlockCount 10 (1 / 5) 20 := by
    rw [accessBlockCount_10ms]
    omega
  have hN_high : accessBlockCount 10 (1 / 5) 20 ≤ maxBlockCountBound 10 (1 / 5) 6 :=
    accessBlockCount_le_maxBlockCountBound (by norm_num) (by norm_num) (by omega) (by omega)
  have hmb :=
    multiBlockAccessProb_pos_and_lt_one (δ := 1 / 2) (N := accessBlockCount 10 (1 / 5) 20)
      (by norm_num) (by norm_num) hN_low
  exact ⟨⟨hchain.1, hchain.2.1, hchain.2.2.1⟩, ⟨hpd_pos, hpd_lt_one⟩,
    ⟨hmom_pos, hmom_lt⟩, hpt_bounds, ⟨hN_low, hN_high⟩, hmb⟩

/-- Benchmark contrast at $\alpha = 2$ ($R = 15$, $\Omega = \pi/18$, $\theta = \pi/24$,
$\lambda_v = 0.05$, $\lambda_{\mathrm{L}} = 5 \times 10^{-4}$, $\delta = 0.5$, $\gamma = 1$,
$\xi_0 = 10^6$, $l = 6$): the radial integrand of literal Equation (8) fails to be integrable on
$(0, \infty)$ so its Bochner integral and `plcpStreetMomentFactor` collapse to $0$ and $1$
respectively (causing `condDetectionMoment` to drop the entire 2D PLCP interference factor),
whereas `trueCondDetectionMoment` stays strictly inside $(0, 1)$. -/
theorem benchmark_eq8_fails_at_alpha_two :
    (¬ IntegrableOn
        (fun x ↦ 1 - singleStreetPGFL (5 / 100) (1 / 2) 1 15 2 (Real.pi / 18) x (Real.pi / 24) 6)
        (Set.Ioi (0 : ℝ)) ∧
      (∫ x in Set.Ioi (0 : ℝ),
        (1 - singleStreetPGFL (5 / 100) (1 / 2) 1 15 2 (Real.pi / 18) x (Real.pi / 24) 6)) =
        0) ∧
    plcpStreetMomentFactor (2 * (5 / 10000)) (5 / 100) (1 / 2) 1 15 2 (Real.pi / 18) 6 = 1 ∧
    condDetectionMoment (5 / 10000) (5 / 100) (1 / 2) 1 (10 ^ 6) 15 2 (Real.pi / 18) 6 =
      noiseMomentFactor 1 (10 ^ 6) 15 2 6 *
        egoStreetMomentFactor (5 / 100) (1 / 2) 1 15 2 6 ∧
    (0 < trueCondDetectionMoment (5 / 10000) (5 / 100) (1 / 2) 1 (10 ^ 6) 15 2 (Real.pi / 18) 6 ∧
      trueCondDetectionMoment (5 / 10000) (5 / 100) (1 / 2) 1 (10 ^ 6) 15 2 (Real.pi / 18) 6 <
        1) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hplcp_one :
      plcpStreetMomentFactor (2 * (5 / 10000)) (5 / 100) (1 / 2) 1 15 2 (Real.pi / 18) 6 = 1 :=
    plcpStreetMomentFactor_eq_one_of_pos (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by linarith) (by linarith) (by norm_num)
  have hcond_collapse :
      condDetectionMoment (5 / 10000) (5 / 100) (1 / 2) 1 (10 ^ 6) 15 2 (Real.pi / 18) 6 =
        noiseMomentFactor 1 (10 ^ 6) 15 2 6 *
          egoStreetMomentFactor (5 / 100) (1 / 2) 1 15 2 6 := by
    rw [condDetectionMoment_apply, hplcp_one, mul_one]
  exact ⟨benchmark_eq8_radial_diverges, hplcp_one, hcond_collapse,
    (trueCondDetectionMoment_pos_and_le_one (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) 6).1,
    trueCondDetectionMoment_lt_one (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

/-- Explicit Case-2 refutation of Theorem 2, Clause 2 (`\label{prop:burstproperty}`,
`main.tex:350`, `arXiv:2411.18252v2`) on the genuine 1D PPP + 2D PLCP spatial probability space:
under all standing parameter hypotheses (`0 ≤ lam_L`, `0 ≤ lam_v`, `0 ≤ δ`, `0 ≤ γ`,
`0 < ξ_0`, `0 < R`, `1 ≤ T`), the claimed formula `paperExpectedTrackingLength T ζ` is never
equal to the unconditional expected maximum run length `𝔼[L]`. -/
theorem theorem2_clause2_counterexample
    {lam_L lam_v δ γ ξ_0 R α Ω : ℝ} (hlamL : 0 ≤ lam_L) (hlamv : 0 ≤ lam_v)
    (hδ : 0 ≤ δ) (hγ : 0 ≤ γ) (hξ : 0 < ξ_0) (hR : 0 < R)
    {T : ℕ} (hT : 1 ≤ T) :
    paperExpectedTrackingLength T (trueCondDetectionMoment lam_L lam_v δ γ ξ_0 R α Ω) ≠
      ∫ ω, (∑ c : Fin T → Bool,
        slotConfigProb (spatialCondDetectionProb γ ξ_0 R α Ω ω) c *
          (maxRunLength c : ℝ)) ∂spatialProb lam_L lam_v δ R :=
  ne_of_lt (integral_spatial_paperExpectedTrackingLength_lt_expected_maxRunLength
    hlamL hlamv hδ hγ hξ hR hT)

end Papers.arxiv_2411_18252

end
