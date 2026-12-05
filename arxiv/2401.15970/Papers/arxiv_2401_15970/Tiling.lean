module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianshi Xu, Meng Li, Runsheng Wang,
   "HEQuant: Marrying Homomorphic Encryption and Quantization for Communication-Efficient
   Private Inference", arXiv:2401.15970, https://arxiv.org/abs/2401.15970. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Data.Nat.CeilDiv
public import Mathlib.Data.Finset.Prod
public import Papers.arxiv_2401_15970.Defs
public import Papers.arxiv_2401_15970.OutputOpt
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# HEQuant: Communication Complexity and Quantization-Aware Operator Tiling

Formalizes the communication complexity tables, packing comparisons, and quantization-aware
operator tiling optimization of `arXiv:2401.15970` (Table 2 `main.tex:363`, Observation 3
`main.tex:523-525`, Table 3 `main.tex:690-697`, Section 4.3 Equation (1) `main.tex:796-811`, and
Section 5.3 `main.tex:960`).

## Main definitions

- `cheetahInputComm`, `cheetahOutputComm`, `packedInputComm`, `withinOutputComm`,
  `crossOutputComm`, `withinPlusOutputComm`, `crossPlusOutputComm`: exact communication cost
  formulas from Tables 2 and 3.
- `tilingComm`, `tilingCommOpt`: Equation (1) tiled convolution communication cost and its
  output-coefficient-optimized generalization (`main.tex:798-800`).
- `IsFeasibleTiling`, `feasibleTilings`, `optimalTiling`: feasibility predicate, finite search
  space, and global-optimal tiling search algorithm (`main.tex:805-811`).

## Main results

- `cheetah_output_gt_input`: input/output communication imbalance (Observation 3).
- `packedInputComm_le_cheetah`, `packedInputComm_half_of_dvd`, `withinOutputComm_le_cross`,
  `withinOutputComm_lt_cross`, `crossOutputComm_le_cheetah`, `withinOutputComm_half_of_dvd`:
  packing communication reductions (Table 3).
- `withinPlus_sub_crossPlus_eq`, `crossPlus_le_withinPlus_of_two_le_C`, `discardA_ge_discardB`:
  exact crossover between Within-Channel+ and Cross-Channel+ at `C ≥ 2` and dominance of
  "Discard a" over "Discard b" (`main.tex:960`).
- `mem_feasibleTilings_iff`, `card_feasibleTilings_le_sq`, `card_feasibleTilings_le_real_sq`,
  `optimalTiling_feasible`, `optimalTiling_isMin`: `O((N / (HW))²)` search-space bound and global
  optimality of exhaustive search (`main.tex:810-811`).
- `maxTile_minimizes_tilingComm`, `maxTile_minimizes_tilingCommOpt`,
  `tilingComm_le_cheetah_of_dvd`: closed-form optimality of `(⌊N / (HW)⌋, ⌊N / (HW)⌋)` for the
  literal Equation (1) objective and improvement over untiled Cheetah.
- `nonvacuity_table3_conv_setting`: unconditional non-degenerate witness at the paper's Table 3
  and Section 5.1 benchmark setting `(H, W, C, K, Rh, Rw) = (14, 14, 32, 32, 1, 1)`, `N = 4096`.
-/

public section

namespace Papers.arxiv_2401_15970

/-! ### Communication Complexity Definitions (Tables 2–3, Equation (1)) -/

/-- Baseline Cheetah input ciphertext communication `⌈HWC / N⌉ * N * q`
(Table 2, `main.tex:363`; Table 3, `main.tex:690`). -/
def cheetahInputComm (d : ConvDims) (N q : ℕ) : ℕ :=
  (d.inputSize ⌈/⌉ N) * N * q

/-- Baseline Cheetah output ciphertext communication `(⌈HWCK / N⌉ * N + HWK) * q`
(Table 2, `main.tex:363`; Table 3, `main.tex:690`). -/
def cheetahOutputComm (d : ConvDims) (N q : ℕ) : ℕ :=
  (((d.H * d.W * d.C * d.K) ⌈/⌉ N) * N + d.outputSize) * q

/-- Packed input ciphertext communication `⌈HWC / (2N)⌉ * N * q` shared by Within-Channel,
Cross-Channel, Within-Channel+, and Cross-Channel+ (Table 3, `main.tex:693-697`). -/
def packedInputComm (d : ConvDims) (N q : ℕ) : ℕ :=
  (d.inputSize ⌈/⌉ (2 * N)) * N * q

/-- Within-Channel output communication `(⌈HWCK / (2N)⌉ * N + HWK / 2) * q` in `ℝ`
(Table 3, `main.tex:693`). -/
noncomputable def withinOutputComm (d : ConvDims) (N q : ℕ) : ℝ :=
  ((((d.H * d.W * d.C * d.K) ⌈/⌉ (2 * N) : ℕ) : ℝ) * (N : ℝ) +
    (d.outputSize : ℝ) / 2) * (q : ℝ)

/-- Cross-Channel output communication `(⌈HWCK / (2N)⌉ * N + HWK) * q` in `ℝ`
(Table 3, `main.tex:694`). -/
noncomputable def crossOutputComm (d : ConvDims) (N q : ℕ) : ℝ :=
  ((((d.H * d.W * d.C * d.K) ⌈/⌉ (2 * N) : ℕ) : ℝ) * (N : ℝ) +
    (d.outputSize : ℝ)) * (q : ℝ)

/-- Within-Channel+ output communication `⌈HWCK / (2N)⌉ * N * (p + σ) + HWK * p / 2` in `ℝ`
(Table 3, `main.tex:696`). -/
noncomputable def withinPlusOutputComm (d : ConvDims) (N p σ : ℕ) : ℝ :=
  (((d.H * d.W * d.C * d.K) ⌈/⌉ (2 * N) : ℕ) : ℝ) * (N : ℝ) * ((p : ℝ) + (σ : ℝ)) +
    (d.outputSize : ℝ) * (p : ℝ) / 2

/-- Cross-Channel+ output communication `⌈HWCK / (2N)⌉ * N * (p/2 + σ) + HWK * p` in `ℝ`
(Table 3, `main.tex:697`). -/
noncomputable def crossPlusOutputComm (d : ConvDims) (N p σ : ℕ) : ℝ :=
  (((d.H * d.W * d.C * d.K) ⌈/⌉ (2 * N) : ℕ) : ℝ) * (N : ℝ) * ((p : ℝ) / 2 + (σ : ℝ)) +
    (d.outputSize : ℝ) * (p : ℝ)

/-- Equation (1) tiled convolution communication cost (`main.tex:798`, `main.tex:806`):
`⌈C / C_x⌉ * N * q + (⌈K / C_w⌉ * N + H * W * K) * q`. -/
def tilingComm (d : ConvDims) (N q Cx Cw : ℕ) : ℕ :=
  (d.C ⌈/⌉ Cx) * N * q + ((d.K ⌈/⌉ Cw) * N + d.outputSize) * q

/-- Generalized tiled communication cost with distinct input, `a`-polynomial, and `b`-scalar
bit widths `(qIn, qa, qb)` (`main.tex:800`). -/
noncomputable def tilingCommOpt (d : ConvDims) (N : ℕ) (qIn qa qb : ℝ) (Cx Cw : ℕ) : ℝ :=
  ((d.C ⌈/⌉ Cx : ℕ) : ℝ) * (N : ℝ) * qIn +
    ((d.K ⌈/⌉ Cw : ℕ) : ℝ) * (N : ℝ) * qa +
    (d.outputSize : ℝ) * qb

/-- Feasibility predicate for the quantization-aware operator tiling NLP (`main.tex:807-808`):
`C_x, C_w ≥ 1`, `C_x * H * W ≤ N`, and `C_x = k * C_w` for some positive integer `k`. -/
def IsFeasibleTiling (N H W Cx Cw : ℕ) : Prop :=
  0 < Cx ∧ 0 < Cw ∧ Cx * H * W ≤ N ∧ ∃ k : ℕ, 0 < k ∧ Cx = k * Cw

/-! ### Ceiling-Division Helpers -/

private theorem ceilDiv_mono_left {a₁ a₂ b : ℕ} (ha : a₁ ≤ a₂) (hb : 0 < b) :
    a₁ ⌈/⌉ b ≤ a₂ ⌈/⌉ b := by
  rw [Nat.ceilDiv_le_iff hb]
  exact le_trans ha (Nat.le_ceilDiv_mul hb)

private theorem ceilDiv_anti_right {a b₁ b₂ : ℕ} (hb₁ : 0 < b₁) (hb : b₁ ≤ b₂) :
    a ⌈/⌉ b₂ ≤ a ⌈/⌉ b₁ := by
  have hb₂ : 0 < b₂ := lt_of_lt_of_le hb₁ hb
  rw [Nat.ceilDiv_le_iff hb₂]
  calc a ≤ (a ⌈/⌉ b₁) * b₁ := Nat.le_ceilDiv_mul hb₁
    _ ≤ (a ⌈/⌉ b₁) * b₂ := Nat.mul_le_mul_left _ hb

private theorem ceilDiv_eq_div_of_dvd {a b : ℕ} (hb : 0 < b) (hdvd : b ∣ a) :
    a ⌈/⌉ b = a / b := by
  rcases hdvd with ⟨k, rfl⟩
  rw [Nat.mul_div_cancel_left k hb]
  apply le_antisymm
  · rw [Nat.ceilDiv_le_iff hb, Nat.mul_comm]
  · have hle : k * b ≤ ((b * k) ⌈/⌉ b) * b := by
      rw [Nat.mul_comm k b]
      exact Nat.le_ceilDiv_mul hb
    exact Nat.le_of_mul_le_mul_right hle hb

private theorem ceilDiv_mul_cancel_left {a b m : ℕ} (hb : 0 < b) (hm : 0 < m) :
    (m * a) ⌈/⌉ (m * b) = a ⌈/⌉ b := by
  have hmb : 0 < m * b := Nat.mul_pos hm hb
  apply le_antisymm
  · rw [Nat.ceilDiv_le_iff hmb]
    calc m * a ≤ m * ((a ⌈/⌉ b) * b) := Nat.mul_le_mul_left m (Nat.le_ceilDiv_mul hb)
      _ = (a ⌈/⌉ b) * (m * b) := by ring
  · rw [Nat.ceilDiv_le_iff hb]
    have h := Nat.le_ceilDiv_mul (a := m * a) hmb
    have h' : m * a ≤ m * (((m * a) ⌈/⌉ (m * b)) * b) := by
      calc m * a ≤ ((m * a) ⌈/⌉ (m * b)) * (m * b) := h
        _ = m * (((m * a) ⌈/⌉ (m * b)) * b) := by ring
    exact Nat.le_of_mul_le_mul_left h' hm

/-! ### Communication Complexity Theorems (Tables 2–3, Observations 2–3) -/

/-- Observation 3 (`main.tex:523-525`): in baseline Cheetah, output ciphertext communication is
strictly larger than input ciphertext communication for every valid convolution with `N, q > 0`. -/
theorem cheetah_output_gt_input (d : ConvDims) (hd : d.Valid) {N q : ℕ}
    (hN : 0 < N) (hq : 0 < q) :
    cheetahInputComm d N q < cheetahOutputComm d N q := by
  rcases d.valid_iff.mp hd with ⟨hH, hW, hC, hK, _, _, _, _⟩
  simp only [cheetahInputComm, cheetahOutputComm, ConvDims.inputSize_eq_mul,
    ConvDims.outputSize_eq_mul]
  have hle : d.H * d.W * d.C ≤ d.H * d.W * d.C * d.K :=
    Nat.le_mul_of_pos_right _ hK
  have hceil : (d.H * d.W * d.C) ⌈/⌉ N ≤ (d.H * d.W * d.C * d.K) ⌈/⌉ N :=
    ceilDiv_mono_left hle hN
  have hmul : ((d.H * d.W * d.C) ⌈/⌉ N) * N ≤ ((d.H * d.W * d.C * d.K) ⌈/⌉ N) * N :=
    Nat.mul_le_mul_right N hceil
  have hout_pos : 0 < d.H * d.W * d.K := Nat.mul_pos (Nat.mul_pos hH hW) hK
  have hlt : ((d.H * d.W * d.C) ⌈/⌉ N) * N <
      ((d.H * d.W * d.C * d.K) ⌈/⌉ N) * N + d.H * d.W * d.K := by omega
  exact Nat.mul_lt_mul_of_pos_right hlt hq

/-- Intra-coefficient packing never increases input ciphertext communication (`main.tex:665`,
`main.tex:675`, Table 3). -/
theorem packedInputComm_le_cheetah (d : ConvDims) {N : ℕ} (hN : 0 < N) (q : ℕ) :
    packedInputComm d N q ≤ cheetahInputComm d N q := by
  simp only [packedInputComm, cheetahInputComm]
  have hceil : d.inputSize ⌈/⌉ (2 * N) ≤ d.inputSize ⌈/⌉ N :=
    ceilDiv_anti_right hN (by omega)
  exact Nat.mul_le_mul_right q (Nat.mul_le_mul_right N hceil)

/-- Exact `2×` input communication reduction when `2N ∣ HWC` (`main.tex:665`, `main.tex:675`). -/
theorem packedInputComm_half_of_dvd (d : ConvDims) {N : ℕ} (hN : 0 < N) (q : ℕ)
    (hdvd : 2 * N ∣ d.inputSize) :
    2 * packedInputComm d N q = cheetahInputComm d N q := by
  simp only [packedInputComm, cheetahInputComm]
  have hN_dvd : N ∣ d.inputSize := dvd_trans (dvd_mul_left N 2) hdvd
  rw [ceilDiv_eq_div_of_dvd (by omega : 0 < 2 * N) hdvd, ceilDiv_eq_div_of_dvd hN hN_dvd]
  rcases hdvd with ⟨k, hk⟩
  rw [hk, Nat.mul_div_cancel_left k (by omega : 0 < 2 * N)]
  have h2 : 2 * N * k / N = 2 * k := by
    have : 2 * N * k = N * (2 * k) := by ring
    rw [this, Nat.mul_div_cancel_left _ hN]
  rw [h2]
  ring

/-- Within-Channel packing achieves smaller output communication than Cross-Channel packing
(`main.tex:711`, Table 3), strictly when `H * W * K > 0` and `q > 0`. -/
theorem withinOutputComm_le_cross (d : ConvDims) (N q : ℕ) :
    withinOutputComm d N q ≤ crossOutputComm d N q := by
  simp only [withinOutputComm, crossOutputComm]
  have h1 : (d.outputSize : ℝ) / 2 ≤ (d.outputSize : ℝ) := by
    have : (0 : ℝ) ≤ (d.outputSize : ℝ) := Nat.cast_nonneg _
    linarith
  exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg q)

/-- Strict inequality `withinOutputComm < crossOutputComm` whenever `HWK > 0` and `q > 0`. -/
theorem withinOutputComm_lt_cross (d : ConvDims) {N q : ℕ}
    (hout : 0 < d.outputSize) (hq : 0 < q) :
    withinOutputComm d N q < crossOutputComm d N q := by
  simp only [withinOutputComm, crossOutputComm]
  have hout' : (0 : ℝ) < (d.outputSize : ℝ) := Nat.cast_pos.mpr hout
  have hq' : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  nlinarith

/-- Cross-Channel output communication is at most baseline Cheetah output communication
(Table 3, `main.tex:690-694`). -/
theorem crossOutputComm_le_cheetah (d : ConvDims) {N : ℕ} (hN : 0 < N) (q : ℕ) :
    crossOutputComm d N q ≤ (cheetahOutputComm d N q : ℝ) := by
  simp only [crossOutputComm, cheetahOutputComm, Nat.cast_mul, Nat.cast_add]
  have hceil : (((d.H * d.W * d.C * d.K) ⌈/⌉ (2 * N) : ℕ) : ℝ) ≤
      (((d.H * d.W * d.C * d.K) ⌈/⌉ N : ℕ) : ℝ) := by
    exact_mod_cast ceilDiv_anti_right hN (by omega)
  have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hq_nn : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
  have hmul : (((d.H * d.W * d.C * d.K) ⌈/⌉ (2 * N) : ℕ) : ℝ) * (N : ℝ) ≤
      (((d.H * d.W * d.C * d.K) ⌈/⌉ N : ℕ) : ℝ) * (N : ℝ) :=
    mul_le_mul_of_nonneg_right hceil hN_nn
  exact mul_le_mul_of_nonneg_right (by linarith) hq_nn

/-- Exact `2×` output communication reduction of Within-Channel packing over Cheetah when
`2N ∣ HWCK` (`main.tex:665-666`, Table 3). -/
theorem withinOutputComm_half_of_dvd (d : ConvDims) {N : ℕ} (hN : 0 < N) (q : ℕ)
    (hdvd : 2 * N ∣ d.H * d.W * d.C * d.K) :
    2 * withinOutputComm d N q = (cheetahOutputComm d N q : ℝ) := by
  simp only [withinOutputComm, cheetahOutputComm, Nat.cast_mul, Nat.cast_add]
  have hN_dvd : N ∣ d.H * d.W * d.C * d.K := dvd_trans (dvd_mul_left N 2) hdvd
  rw [ceilDiv_eq_div_of_dvd (by omega : 0 < 2 * N) hdvd, ceilDiv_eq_div_of_dvd hN hN_dvd]
  rcases hdvd with ⟨k, hk⟩
  rw [hk, Nat.mul_div_cancel_left k (by omega : 0 < 2 * N)]
  have h2 : 2 * N * k / N = 2 * k := by
    have : 2 * N * k = N * (2 * k) := by ring
    rw [this, Nat.mul_div_cancel_left _ hN]
  rw [h2]
  push_cast
  ring

/-- Output coefficient optimization reduces Within-Channel output communication whenever
`p + σ ≤ q` (Table 3, `main.tex:693`, `main.tex:696`). -/
theorem withinPlusOutputComm_le_within (d : ConvDims) (N p σ q : ℕ) (hle : p + σ ≤ q) :
    withinPlusOutputComm d N p σ ≤ withinOutputComm d N q := by
  simp only [withinPlusOutputComm, withinOutputComm]
  have hle' : (p : ℝ) + (σ : ℝ) ≤ (q : ℝ) := by exact_mod_cast hle
  have hp_le : (p : ℝ) ≤ (q : ℝ) := by
    have : p ≤ q := by omega
    exact_mod_cast this
  have h1 : (0 : ℝ) ≤ (((d.H * d.W * d.C * d.K) ⌈/⌉ (2 * N) : ℕ) : ℝ) * (N : ℝ) := by
    positivity
  have h2 : (0 : ℝ) ≤ (d.outputSize : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- Output coefficient optimization reduces Cross-Channel output communication whenever
`p/2 + σ ≤ q` and `p ≤ q` (Table 3, `main.tex:694`, `main.tex:697`). -/
theorem crossPlusOutputComm_le_cross (d : ConvDims) (N p σ q : ℕ)
    (ha : (p : ℝ) / 2 + (σ : ℝ) ≤ (q : ℝ)) (hb : p ≤ q) :
    crossPlusOutputComm d N p σ ≤ crossOutputComm d N q := by
  simp only [crossPlusOutputComm, crossOutputComm]
  have hb' : (p : ℝ) ≤ (q : ℝ) := by exact_mod_cast hb
  have h1 : (0 : ℝ) ≤ (((d.H * d.W * d.C * d.K) ⌈/⌉ (2 * N) : ℕ) : ℝ) * (N : ℝ) := by
    positivity
  have h2 : (0 : ℝ) ≤ (d.outputSize : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- Exact difference identity between Within-Channel+ and Cross-Channel+ output communication
(Table 3, `main.tex:696-697`):
`withinPlusOutputComm - crossPlusOutputComm = (⌈HWCK / (2N)⌉ * N - HWK) * (p / 2)`. -/
theorem withinPlus_sub_crossPlus_eq (d : ConvDims) (N p σ : ℕ) :
    withinPlusOutputComm d N p σ - crossPlusOutputComm d N p σ =
      ((((d.H * d.W * d.C * d.K) ⌈/⌉ (2 * N) : ℕ) : ℝ) * (N : ℝ) - (d.outputSize : ℝ)) *
        ((p : ℝ) / 2) := by
  simp only [withinPlusOutputComm, crossPlusOutputComm]
  ring

/-- Cross-Channel+ achieves at most Within-Channel+ output communication for every convolution
with `C ≥ 2` and `N > 0` (Table 3, `main.tex:696-697`; strictly less whenever `C > 2` and
`H * W * K * p > 0`). -/
theorem crossPlus_le_withinPlus_of_two_le_C (d : ConvDims) {N : ℕ} (hN : 0 < N)
    (p σ : ℕ) (hC : 2 ≤ d.C) :
    crossPlusOutputComm d N p σ ≤ withinPlusOutputComm d N p σ := by
  have hdiff := withinPlus_sub_crossPlus_eq d N p σ
  have hcov : d.H * d.W * d.C * d.K ≤ ((d.H * d.W * d.C * d.K) ⌈/⌉ (2 * N)) * (2 * N) :=
    Nat.le_ceilDiv_mul (by omega : 0 < 2 * N)
  have h2out : 2 * d.outputSize ≤ d.H * d.W * d.C * d.K := by
    rw [ConvDims.outputSize_eq_mul]
    calc 2 * (d.H * d.W * d.K) = d.H * d.W * 2 * d.K := by ring
      _ ≤ d.H * d.W * d.C * d.K :=
          Nat.mul_le_mul_right d.K (Nat.mul_le_mul_left (d.H * d.W) hC)
  have hle_nat : d.outputSize ≤ ((d.H * d.W * d.C * d.K) ⌈/⌉ (2 * N)) * N := by
    have : 2 * d.outputSize ≤ 2 * (((d.H * d.W * d.C * d.K) ⌈/⌉ (2 * N)) * N) := by
      calc 2 * d.outputSize ≤ d.H * d.W * d.C * d.K := h2out
        _ ≤ ((d.H * d.W * d.C * d.K) ⌈/⌉ (2 * N)) * (2 * N) := hcov
        _ = 2 * (((d.H * d.W * d.C * d.K) ⌈/⌉ (2 * N)) * N) := by ring
    omega
  have hle_real : (d.outputSize : ℝ) ≤
      (((d.H * d.W * d.C * d.K) ⌈/⌉ (2 * N) : ℕ) : ℝ) * (N : ℝ) := by
    exact_mod_cast hle_nat
  have hp_nn : (0 : ℝ) ≤ (p : ℝ) / 2 := by positivity
  linarith [mul_nonneg (sub_nonneg.mpr hle_real) hp_nn]

/-- "Discard a" vs "Discard b" communication savings (Section 5.3, `main.tex:960`):
for any `C ≥ 2`, `N > 0`, and `Δ ≥ 0` discarded bits, discarding `Δ` bits per coefficient of `a`
saves at least as much communication as discarding `Δ` bits per scalar `b`. -/
theorem discardA_ge_discardB (d : ConvDims) {N : ℕ} (hN : 0 < N) (hC : 2 ≤ d.C)
    {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    (d.outputSize : ℝ) * Δ ≤
      (((d.H * d.W * d.C * d.K) ⌈/⌉ (2 * N) : ℕ) : ℝ) * (N : ℝ) * Δ := by
  have hcov : d.H * d.W * d.C * d.K ≤ ((d.H * d.W * d.C * d.K) ⌈/⌉ (2 * N)) * (2 * N) :=
    Nat.le_ceilDiv_mul (by omega : 0 < 2 * N)
  have h2out : 2 * d.outputSize ≤ d.H * d.W * d.C * d.K := by
    rw [ConvDims.outputSize_eq_mul]
    calc 2 * (d.H * d.W * d.K) = d.H * d.W * 2 * d.K := by ring
      _ ≤ d.H * d.W * d.C * d.K :=
          Nat.mul_le_mul_right d.K (Nat.mul_le_mul_left (d.H * d.W) hC)
  have hle_nat : d.outputSize ≤ ((d.H * d.W * d.C * d.K) ⌈/⌉ (2 * N)) * N := by
    have : 2 * d.outputSize ≤ 2 * (((d.H * d.W * d.C * d.K) ⌈/⌉ (2 * N)) * N) := by
      calc 2 * d.outputSize ≤ d.H * d.W * d.C * d.K := h2out
        _ ≤ ((d.H * d.W * d.C * d.K) ⌈/⌉ (2 * N)) * (2 * N) := hcov
        _ = 2 * (((d.H * d.W * d.C * d.K) ⌈/⌉ (2 * N)) * N) := by ring
    omega
  have hle_real : (d.outputSize : ℝ) ≤
      (((d.H * d.W * d.C * d.K) ⌈/⌉ (2 * N) : ℕ) : ℝ) * (N : ℝ) := by
    exact_mod_cast hle_nat
  exact mul_le_mul_of_nonneg_right hle_real hΔ

/-! ### Quantization-Aware Operator Tiling NLP (Section 4.3, `main.tex:796-811`) -/

/-- `tilingCommOpt` specializes to `tilingComm` when `qIn = qa = qb = q`. -/
theorem tilingCommOpt_eq_tilingComm (d : ConvDims) (N q Cx Cw : ℕ) :
    tilingCommOpt d N (q : ℝ) (q : ℝ) (q : ℝ) Cx Cw = (tilingComm d N q Cx Cw : ℝ) := by
  simp only [tilingCommOpt, tilingComm, Nat.cast_add, Nat.cast_mul]
  ring

/-- Equivalence of `IsFeasibleTiling` with divisibility `C_w ∣ C_x`. -/
theorem isFeasibleTiling_iff_dvd (N H W Cx Cw : ℕ) :
    IsFeasibleTiling N H W Cx Cw ↔ 0 < Cx ∧ 0 < Cw ∧ Cx * H * W ≤ N ∧ Cw ∣ Cx := by
  constructor
  · rintro ⟨hCx, hCw, hfit, k, _, hk⟩
    exact ⟨hCx, hCw, hfit, ⟨k, by rw [hk, Nat.mul_comm]⟩⟩
  · rintro ⟨hCx, hCw, hfit, ⟨k, hk⟩⟩
    have hk_pos : 0 < k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      subst hk0
      simp only [mul_zero] at hk
      omega
    exact ⟨hCx, hCw, hfit, ⟨k, hk_pos, by rw [hk, Nat.mul_comm]⟩⟩

/-- Existence of a feasible tiling holds if and only if `H * W ≤ N`. -/
theorem exists_feasibleTiling_iff (N H W : ℕ) :
    (∃ Cx Cw, IsFeasibleTiling N H W Cx Cw) ↔ H * W ≤ N := by
  constructor
  · rintro ⟨Cx, _, hCx, _, hfit, _⟩
    calc H * W = 1 * (H * W) := (Nat.one_mul _).symm
      _ ≤ Cx * (H * W) := Nat.mul_le_mul_right _ hCx
      _ = Cx * H * W := (Nat.mul_assoc _ _ _).symm
      _ ≤ N := hfit
  · intro hle
    exact ⟨1, 1, Nat.one_pos, Nat.one_pos, by simpa only [Nat.one_mul] using hle,
      ⟨1, Nat.one_pos, rfl⟩⟩

/-- Every feasible tiling `(Cx, Cw)` satisfies `1 ≤ Cw ≤ Cx ≤ N / (H * W)`. -/
theorem feasibleTiling_bounds {N H W Cx Cw : ℕ} (hHW : 0 < H * W)
    (h : IsFeasibleTiling N H W Cx Cw) :
    Cw ≤ Cx ∧ Cx ≤ N / (H * W) := by
  rcases h with ⟨_, hCw, hfit, k, hk_pos, hk⟩
  have hCw_le : Cw ≤ Cx := by
    rw [hk]
    exact Nat.le_mul_of_pos_left Cw hk_pos
  have hCx_le : Cx ≤ N / (H * W) := by
    rw [Nat.le_div_iff_mul_le hHW, ← Nat.mul_assoc]
    exact hfit
  exact ⟨hCw_le, hCx_le⟩

/-- Finite search space for the quantization-aware operator tiling NLP (`main.tex:810-811`):
all pairs `(Cx, Cw) ∈ [1, ⌊N / (HW)⌋]²` satisfying `Cx * H * W ≤ N` and `Cw ∣ Cx`. -/
def feasibleTilings (N H W : ℕ) : Finset (ℕ × ℕ) :=
  let M := N / (H * W)
  ((Finset.Icc 1 M) ×ˢ (Finset.Icc 1 M)).filter (fun p ↦ p.1 * H * W ≤ N ∧ p.2 ∣ p.1)

/-- Exact membership characterization of `feasibleTilings N H W` when `0 < H * W`. -/
theorem mem_feasibleTilings_iff {N H W : ℕ} (hHW : 0 < H * W) (p : ℕ × ℕ) :
    p ∈ feasibleTilings N H W ↔ IsFeasibleTiling N H W p.1 p.2 := by
  rw [isFeasibleTiling_iff_dvd]
  simp only [feasibleTilings, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨⟨h1, _⟩, ⟨h2, _⟩⟩, hfit, hdvd⟩
    exact ⟨h1, h2, hfit, hdvd⟩
  · rintro ⟨h1, h2, hfit, hdvd⟩
    have hb := feasibleTiling_bounds hHW ((isFeasibleTiling_iff_dvd N H W p.1 p.2).mpr
      ⟨h1, h2, hfit, hdvd⟩)
    exact ⟨⟨⟨h1, hb.2⟩, ⟨h2, le_trans hb.1 hb.2⟩⟩, hfit, hdvd⟩

/-- Nonemptiness of `feasibleTilings N H W` when `0 < H * W` and `H * W ≤ N`. -/
theorem feasibleTilings_nonempty {N H W : ℕ} (hHW : 0 < H * W) (hfit : H * W ≤ N) :
    (feasibleTilings N H W).Nonempty := by
  refine ⟨(1, 1), (mem_feasibleTilings_iff hHW (1, 1)).mpr ?_⟩
  exact ⟨Nat.one_pos, Nat.one_pos, by simpa only [Nat.one_mul] using hfit,
    ⟨1, Nat.one_pos, rfl⟩⟩

/-- Solution-space cardinality bound (`main.tex:810-811`):
`|feasibleTilings N H W| ≤ ⌊N / (H * W)⌋²`. -/
theorem card_feasibleTilings_le_sq (N H W : ℕ) :
    (feasibleTilings N H W).card ≤ (N / (H * W)) ^ 2 := by
  calc (feasibleTilings N H W).card
      ≤ ((Finset.Icc 1 (N / (H * W))) ×ˢ (Finset.Icc 1 (N / (H * W)))).card :=
        Finset.card_filter_le _ _
    _ = (Finset.Icc 1 (N / (H * W))).card * (Finset.Icc 1 (N / (H * W))).card :=
        Finset.card_product _ _
    _ = (N / (H * W)) ^ 2 := by
        simp only [Nat.card_Icc]
        have hsub : N / (H * W) + 1 - 1 = N / (H * W) := Nat.add_sub_cancel _ 1
        rw [hsub, sq]

/-- Real-valued solution-space bound (`main.tex:810-811`):
`|feasibleTilings N H W| ≤ (N / (H * W))²`, confirming `O((N / (HW))²)` exhaustive search. -/
theorem card_feasibleTilings_le_real_sq {N H W : ℕ} (hHW : 0 < H * W) :
    ((feasibleTilings N H W).card : ℝ) ≤ ((N : ℝ) / ((H : ℝ) * (W : ℝ))) ^ 2 := by
  have hnat : ((feasibleTilings N H W).card : ℝ) ≤ ((N / (H * W) : ℕ) : ℝ) ^ 2 := by
    exact_mod_cast card_feasibleTilings_le_sq N H W
  have hdiv : ((N / (H * W) : ℕ) : ℝ) ≤ (N : ℝ) / ((H : ℝ) * (W : ℝ)) := by
    have hmul : (N / (H * W)) * (H * W) ≤ N := Nat.div_mul_le_self N (H * W)
    have hmul' : ((N / (H * W) : ℕ) : ℝ) * ((H : ℝ) * (W : ℝ)) ≤ (N : ℝ) := by
      exact_mod_cast hmul
    have hHW' : (0 : ℝ) < (H : ℝ) * (W : ℝ) := by exact_mod_cast hHW
    exact (le_div_iff₀ hHW').mpr hmul'
  calc ((feasibleTilings N H W).card : ℝ)
      ≤ ((N / (H * W) : ℕ) : ℝ) ^ 2 := hnat
    _ ≤ ((N : ℝ) / ((H : ℝ) * (W : ℝ))) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hdiv 2

/-- Exhaustive-search solver over `feasibleTilings N H W` returning a global minimizer of any
cost objective `cost : ℕ → ℕ → ℝ` whenever `0 < H * W ≤ N` (`main.tex:810-811`). -/
noncomputable def optimalTiling (N H W : ℕ) (hHW : 0 < H * W) (hfit : H * W ≤ N)
    (cost : ℕ → ℕ → ℝ) : ℕ × ℕ :=
  Classical.choose
    (Finset.exists_min_image (feasibleTilings N H W) (fun p ↦ cost p.1 p.2)
      (feasibleTilings_nonempty hHW hfit))

/-- The pair returned by `optimalTiling` is always feasible. -/
theorem optimalTiling_feasible (N H W : ℕ) (hHW : 0 < H * W) (hfit : H * W ≤ N)
    (cost : ℕ → ℕ → ℝ) :
    IsFeasibleTiling N H W
      (optimalTiling N H W hHW hfit cost).1 (optimalTiling N H W hHW hfit cost).2 := by
  have hspec := Classical.choose_spec
    (Finset.exists_min_image (feasibleTilings N H W) (fun p ↦ cost p.1 p.2)
      (feasibleTilings_nonempty hHW hfit))
  exact (mem_feasibleTilings_iff hHW _).mp hspec.1

/-- Global optimality of `optimalTiling` over the entire feasible set `IsFeasibleTiling`
(`main.tex:810-811`). -/
theorem optimalTiling_isMin (N H W : ℕ) (hHW : 0 < H * W) (hfit : H * W ≤ N)
    (cost : ℕ → ℕ → ℝ) {Cx Cw : ℕ} (h : IsFeasibleTiling N H W Cx Cw) :
    cost (optimalTiling N H W hHW hfit cost).1 (optimalTiling N H W hHW hfit cost).2 ≤
      cost Cx Cw := by
  have hspec := Classical.choose_spec
    (Finset.exists_min_image (feasibleTilings N H W) (fun p ↦ cost p.1 p.2)
      (feasibleTilings_nonempty hHW hfit))
  exact hspec.2 (Cx, Cw) ((mem_feasibleTilings_iff hHW (Cx, Cw)).mpr h)

/-- Closed-form feasibility of the maximal square tile `(M, M)` where `M = ⌊N / (H * W)⌋`. -/
theorem maxTile_feasible {N H W : ℕ} (hHW : 0 < H * W) (hfit : H * W ≤ N) :
    IsFeasibleTiling N H W (N / (H * W)) (N / (H * W)) := by
  have hM_pos : 0 < N / (H * W) := Nat.div_pos hfit hHW
  have hmul : (N / (H * W)) * H * W ≤ N := by
    rw [Nat.mul_assoc]
    exact Nat.div_mul_le_self N (H * W)
  exact ⟨hM_pos, hM_pos, hmul, ⟨1, Nat.one_pos, (Nat.one_mul _).symm⟩⟩

/-- Closed-form global optimality of `(M, M)` (`M = ⌊N / (H * W)⌋`) for the literal Equation (1)
tiling objective (`main.tex:805-809`): every feasible `(Cx, Cw)` has communication cost at least
`tilingComm d N q M M`. -/
theorem maxTile_minimizes_tilingComm (d : ConvDims) {N : ℕ} (q : ℕ)
    (hHW : 0 < d.H * d.W) {Cx Cw : ℕ} (h : IsFeasibleTiling N d.H d.W Cx Cw) :
    tilingComm d N q (N / (d.H * d.W)) (N / (d.H * d.W)) ≤ tilingComm d N q Cx Cw := by
  have hb := feasibleTiling_bounds hHW h
  rcases h with ⟨hCx, hCw, _, _⟩
  simp only [tilingComm]
  have h1 : d.C ⌈/⌉ (N / (d.H * d.W)) ≤ d.C ⌈/⌉ Cx := ceilDiv_anti_right hCx hb.2
  have h2 : d.K ⌈/⌉ (N / (d.H * d.W)) ≤ d.K ⌈/⌉ Cw :=
    ceilDiv_anti_right hCw (le_trans hb.1 hb.2)
  have hm1 : (d.C ⌈/⌉ (N / (d.H * d.W))) * N * q ≤ (d.C ⌈/⌉ Cx) * N * q :=
    Nat.mul_le_mul_right q (Nat.mul_le_mul_right N h1)
  have hm2 : ((d.K ⌈/⌉ (N / (d.H * d.W))) * N + d.outputSize) * q ≤
      ((d.K ⌈/⌉ Cw) * N + d.outputSize) * q :=
    Nat.mul_le_mul_right q (Nat.add_le_add_right (Nat.mul_le_mul_right N h2) _)
  exact Nat.add_le_add hm1 hm2

/-- Closed-form global optimality of `(M, M)` for the output-coefficient-optimized objective
`tilingCommOpt` (`main.tex:800`, `main.tex:805-809`) whenever `0 ≤ qIn` and `0 ≤ qa`. -/
theorem maxTile_minimizes_tilingCommOpt (d : ConvDims) {N : ℕ} {qIn qa qb : ℝ}
    (hqIn : 0 ≤ qIn) (hqa : 0 ≤ qa) (hHW : 0 < d.H * d.W)
    {Cx Cw : ℕ} (h : IsFeasibleTiling N d.H d.W Cx Cw) :
    tilingCommOpt d N qIn qa qb (N / (d.H * d.W)) (N / (d.H * d.W)) ≤
      tilingCommOpt d N qIn qa qb Cx Cw := by
  have hb := feasibleTiling_bounds hHW h
  rcases h with ⟨hCx, hCw, _, _⟩
  simp only [tilingCommOpt]
  have h1 : ((d.C ⌈/⌉ (N / (d.H * d.W)) : ℕ) : ℝ) ≤ ((d.C ⌈/⌉ Cx : ℕ) : ℝ) := by
    exact_mod_cast ceilDiv_anti_right hCx hb.2
  have h2 : ((d.K ⌈/⌉ (N / (d.H * d.W)) : ℕ) : ℝ) ≤ ((d.K ⌈/⌉ Cw : ℕ) : ℝ) := by
    exact_mod_cast ceilDiv_anti_right hCw (le_trans hb.1 hb.2)
  have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hm1 : ((d.C ⌈/⌉ (N / (d.H * d.W)) : ℕ) : ℝ) * (N : ℝ) * qIn ≤
      ((d.C ⌈/⌉ Cx : ℕ) : ℝ) * (N : ℝ) * qIn :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hN_nn) hqIn
  have hm2 : ((d.K ⌈/⌉ (N / (d.H * d.W)) : ℕ) : ℝ) * (N : ℝ) * qa ≤
      ((d.K ⌈/⌉ Cw : ℕ) : ℝ) * (N : ℝ) * qa :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 hN_nn) hqa
  linarith

/-- Communication reduction of tiling over untiled Cheetah (`main.tex:811`):
whenever `H * W ∣ N` with `0 < H * W`, `0 < N`, and `1 ≤ C`, tiling at `M = N / (H * W)` matches
untiled input communication exactly and never exceeds untiled Cheetah total communication. -/
theorem tilingComm_le_cheetah_of_dvd (d : ConvDims) {N : ℕ} (q : ℕ)
    (hHW : 0 < d.H * d.W) (hN : 0 < N) (hdvd : d.H * d.W ∣ N) (hC : 1 ≤ d.C) :
    tilingComm d N q (N / (d.H * d.W)) (N / (d.H * d.W)) ≤
      cheetahInputComm d N q + cheetahOutputComm d N q := by
  set M := N / (d.H * d.W)
  have hNM : d.H * d.W * M = N := Nat.mul_div_cancel' hdvd
  have hM : 0 < M := Nat.div_pos (Nat.le_of_dvd hN hdvd) hHW
  have hin : d.C ⌈/⌉ M = d.inputSize ⌈/⌉ N := by
    rw [ConvDims.inputSize_eq_mul, ← hNM, ceilDiv_mul_cancel_left hM hHW]
  have hout : d.K ⌈/⌉ M ≤ (d.H * d.W * d.C * d.K) ⌈/⌉ N := by
    have h1 : d.K ⌈/⌉ M = (d.H * d.W * d.K) ⌈/⌉ N := by
      rw [← hNM, ceilDiv_mul_cancel_left hM hHW]
    rw [h1]
    have hle : d.H * d.W * d.K ≤ d.H * d.W * d.C * d.K := by
      calc d.H * d.W * d.K = d.H * d.W * 1 * d.K := by ring
        _ ≤ d.H * d.W * d.C * d.K :=
            Nat.mul_le_mul_right d.K (Nat.mul_le_mul_left (d.H * d.W) hC)
    exact ceilDiv_mono_left hle hN
  simp only [tilingComm, cheetahInputComm, cheetahOutputComm, hin]
  have hm : ((d.K ⌈/⌉ M) * N + d.outputSize) * q ≤
      (((d.H * d.W * d.C * d.K) ⌈/⌉ N) * N + d.outputSize) * q :=
    Nat.mul_le_mul_right q (Nat.add_le_add_right (Nat.mul_le_mul_right N hout) _)
  exact Nat.add_le_add_left hm _

/-! ### Unconditional Non-Degenerate Intended-Domain Joint Witnesses -/

/-- Unconditional non-degenerate witness at the paper's Table 3 (`main.tex:681`) and Section 5.1
(`main.tex:831`) benchmark parameters: `(H, W, C, K, Rh, Rw) = (14, 14, 32, 32, 1, 1)`,
`N = 4096`, `P = 2^16`, `Q = 2^48` (`p = 16`, `q = 48`), proving joint satisfiability of
`ConvDims.Valid`, `HEParams.Valid`, `IsFeasibleTiling`, and `IsTernarySecret`, together with
strict Cross-Channel+ dominance over Within-Channel+. -/
theorem nonvacuity_table3_conv_setting :
    ∃ (d : ConvDims) (hp : HEParams) (Cx Cw : ℕ) (s : Fin 4096 → ℤ),
      d.Valid ∧ hp.Valid ∧ IsFeasibleTiling hp.N d.H d.W Cx Cw ∧ IsTernarySecret s ∧
        crossPlusOutputComm d hp.N hp.p 7 < withinPlusOutputComm d hp.N hp.p 7 := by
  let d : ConvDims := ⟨14, 14, 32, 32, 1, 1⟩
  let hp : HEParams := ⟨4096, 2 ^ 16, 2 ^ 48, 16, 48⟩
  let s : Fin 4096 → ℤ := fun i ↦ if i.1 % 3 = 0 then -1 else if i.1 % 3 = 1 then 0 else 1
  refine ⟨d, hp, 20, 20, s, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ConvDims.valid_iff]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num⟩
  · rw [HEParams.valid_iff]
    refine ⟨by norm_num, by norm_num, by norm_num, ?_, ?_⟩
    · have hlog : Real.logb 2 ((2 ^ 16 : ℕ) : ℝ) = (16 : ℕ) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast,
          Real.logb_rpow (by norm_num) (by norm_num)]
      rw [hlog, Nat.ceil_natCast]
    · have hlog : Real.logb 2 ((2 ^ 48 : ℕ) : ℝ) = (48 : ℕ) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast,
          Real.logb_rpow (by norm_num) (by norm_num)]
      rw [hlog, Nat.ceil_natCast]
  · exact ⟨by norm_num, by norm_num, by norm_num, ⟨1, by norm_num, rfl⟩⟩
  · rw [isTernarySecret_iff]
    intro i
    simp only [s]
    split_ifs <;> simp
  · have hdiff := withinPlus_sub_crossPlus_eq d 4096 16 7
    have hceil : (14 * 14 * 32 * 32) ⌈/⌉ (2 * 4096) = 25 := by decide
    have hsub : ((((14 * 14 * 32 * 32) ⌈/⌉ (2 * 4096) : ℕ) : ℝ) * (4096 : ℝ) -
        ((14 * 14 * 32 : ℕ) : ℝ)) * ((16 : ℝ) / 2) > 0 := by
      rw [hceil]
      norm_num
    simp only [ConvDims.outputSize_eq_mul, d] at hdiff
    linarith

end Papers.arxiv_2401_15970
