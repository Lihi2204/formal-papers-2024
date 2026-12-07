module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keiyu Nosaka, Yamato Suetake, Yuichi
   Takano, Akiko Yoshise, "Data Collaboration Analysis with Orthonormal Basis Selection and
   Alignment", arXiv:2403.02780 (v9), https://arxiv.org/abs/2403.02780, DOI:
   https://doi.org/10.1016/j.compeleceng.2026.111192. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Rat.Init

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Computational Complexity, FLOP Counts, and Peak Memory Bounds

This module formalizes the floating-point operation (FLOP) counts, peak memory footprints, and
asymptotic complexity comparisons for Imakura-DC, Kawakami-DC, and Orthonormal Data Collaboration
(ODC) from `arXiv:2403.02780v9` (`main.tex:829-962`, `1024-1143`, `1386-1443`, `1451-1470`).

## Main declarations

- `Papers.arxiv_2403_02780.gemmFlops`, `Papers.arxiv_2403_02780.qrFlops`,
  `Papers.arxiv_2403_02780.svdFlops`, `Papers.arxiv_2403_02780.triInvFlops`:
  standard BLAS/LAPACK FLOP models (`tab:flopdef`).
- `Papers.arxiv_2403_02780.imakuraFlops`, `Papers.arxiv_2403_02780.kawakamiFlops`,
  `Papers.arxiv_2403_02780.odcFlops`: stepwise FLOP counts and algebraic closed forms
  (`eq:imakura-flops`, `eq:kawakami-flops-inverse`, `eq:odc-flops`).
- `Papers.arxiv_2403_02780.baselineScale`, `Papers.arxiv_2403_02780.odcScale`:
  exact `Θ`-bounds matching `O(min{a(cℓ)², a²cℓ})` for Imakura-DC and Kawakami-DC and
  `O(a c ℓ²)` for ODC.
- `Papers.arxiv_2403_02780.imakuraPeakMemory`, `Papers.arxiv_2403_02780.kawakamiPeakMemory`,
  `Papers.arxiv_2403_02780.odcPeakMemory`: `Θ(a c ℓ)` peak scalar memory bounds.
- `Papers.arxiv_2403_02780.odcScale_lt_baselineScale`,
  `Papers.arxiv_2403_02780.odcFlops_lt_baseline`: strict complexity dominance
  `a c ℓ² < min{a(cℓ)², a²cℓ}` under `2 ≤ c`, `1 ≤ ℓ ≤ m < a`, and exact FLOP separation in the
  regime `5 ≤ c`, `1 ≤ ℓ`, `5 * ℓ ≤ a`.

## Source correspondence

- `main.tex:832-903` (`tab:flopdef`, `subsubsec: Imakura FLOPs`, `eq:imakura-flops`):
  `gemmFlops`, `qrFlops`, `svdFlops`, `triInvFlops`, `imakuraFlops`, `imakuraFlops_eq`,
  `imakuraFlops_bounds`.
- `main.tex:906-962` (`subsubsec: Imakura memory`): `imakuraPeakMemory`,
  `imakuraPeakMemory_bounds`.
- `main.tex:1024-1143` (`subsubsec: Kawakami FLOPs`, `eq:kawakami-flops-inverse`,
  `subsubsec: Kawakami memory`): `kawakamiFlops`, `kawakamiFlops_eq`, `kawakamiFlops_bounds`,
  `kawakamiPeakMemory`, `kawakamiPeakMemory_bounds`.
- `main.tex:1386-1443` (`subsec: ODC FLOPs`, `eq:odc-flops`, `subsec: ODC memory`):
  `odcFlops`, `odcFlops_eq`, `odcFlops_bounds`, `odcPeakMemory`, `odcPeakMemory_bounds`.
- `main.tex:1451-1470` (`tab: bigo`, `sec:efficiency-eval`): `odcScale_le_baselineScale`,
  `odcScale_lt_baselineScale`, `odcFlops_lt_baseline`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_02780

/-! ### 1. Standard BLAS/LAPACK FLOP primitives (`tab:flopdef`) -/

section FlopPrimitives

/-- Approximate FLOP count `2 m k n` for multiplying an `m × k` real matrix by a `k × n` real
matrix (`tab:flopdef`, `main.tex:842`). -/
def gemmFlops (m k n : ℕ) : ℚ :=
  2 * (m : ℚ) * (k : ℚ) * (n : ℚ)

/-- Definitional expansion of `gemmFlops`. -/
theorem gemmFlops_def (m k n : ℕ) :
    gemmFlops m k n = 2 * (m : ℚ) * (k : ℚ) * (n : ℚ) := by rfl

/-- Approximate FLOP count `2 m n² - (2 / 3) n³` for Householder thin QR of an `m × n` matrix
(`tab:flopdef`, `main.tex:846`). -/
def qrFlops (m n : ℕ) : ℚ :=
  2 * (m : ℚ) * (n : ℚ) ^ 2 - (2 / 3 : ℚ) * (n : ℚ) ^ 3

/-- Definitional expansion of `qrFlops`. -/
theorem qrFlops_def (m n : ℕ) :
    qrFlops m n = 2 * (m : ℚ) * (n : ℚ) ^ 2 - (2 / 3 : ℚ) * (n : ℚ) ^ 3 := by rfl

/-- Approximate FLOP count `4 q p² + 8 p³` (`q = max m n`, `p = min m n`) for the SVD of an
`m × n` real matrix (`tab:flopdef`, `main.tex:850`, `main.tex:873`). -/
def svdFlops (m n : ℕ) : ℚ :=
  let q := ((max m n : ℕ) : ℚ)
  let p := ((min m n : ℕ) : ℚ)
  4 * q * p ^ 2 + 8 * p ^ 3

/-- Definitional expansion of `svdFlops`. -/
theorem svdFlops_def (m n : ℕ) :
    svdFlops m n =
      4 * ((max m n : ℕ) : ℚ) * ((min m n : ℕ) : ℚ) ^ 2 + 8 * ((min m n : ℕ) : ℚ) ^ 3 := by rfl

/-- Approximate FLOP count `(1 / 3) n³` for inverting an `n × n` upper triangular matrix
(`tab:flopdef`, `main.tex:854`). -/
def triInvFlops (n : ℕ) : ℚ :=
  (1 / 3 : ℚ) * (n : ℚ) ^ 3

/-- Definitional expansion of `triInvFlops`. -/
theorem triInvFlops_def (n : ℕ) : triInvFlops n = (1 / 3 : ℚ) * (n : ℚ) ^ 3 := by rfl

/-- Approximate FLOP count `ℓ³` for recovering `ℓ` columns of size `ℓ` via matrix-vector
products (`main.tex:1061`). -/
def matVecColsFlops (ℓ : ℕ) : ℚ :=
  (ℓ : ℚ) * (ℓ : ℚ) ^ 2

/-- Definitional expansion of `matVecColsFlops`. -/
theorem matVecColsFlops_def (ℓ : ℕ) :
    matVecColsFlops ℓ = (ℓ : ℚ) * (ℓ : ℚ) ^ 2 := by rfl

end FlopPrimitives

/-! ### 2. Stepwise FLOP formulas for Imakura-DC, Kawakami-DC, and ODC -/

section AlgorithmFlops

/-- Total approximate FLOP count of Imakura-DC (`Algorithm 2`, `eq:imakura-flops`,
`main.tex:869-898`). -/
def imakuraFlops (a c ℓ : ℕ) : ℚ :=
  svdFlops a (c * ℓ) + gemmFlops a ℓ ℓ + (c : ℚ) * (svdFlops a ℓ + gemmFlops a ℓ ℓ)

/-- Definitional expansion of `imakuraFlops`. -/
theorem imakuraFlops_def (a c ℓ : ℕ) :
    imakuraFlops a c ℓ =
      svdFlops a (c * ℓ) + gemmFlops a ℓ ℓ + (c : ℚ) * (svdFlops a ℓ + gemmFlops a ℓ ℓ) := by
  rfl

/-- Closed-form FLOP formula `eq:imakura-flops` (`main.tex:892-898`) under `ℓ ≤ a`:
`4 q p² + 8 p³ + (6 c + 2) a ℓ² + 8 c ℓ³`, where `p = min a (c ℓ)` and `q = max a (c ℓ)`. -/
theorem imakuraFlops_eq {a c ℓ : ℕ} (hℓa : ℓ ≤ a) :
    imakuraFlops a c ℓ =
      4 * ((max a (c * ℓ) : ℕ) : ℚ) * ((min a (c * ℓ) : ℕ) : ℚ) ^ 2 +
        8 * ((min a (c * ℓ) : ℕ) : ℚ) ^ 3 +
        (6 * (c : ℚ) + 2) * (a : ℚ) * (ℓ : ℚ) ^ 2 +
        8 * (c : ℚ) * (ℓ : ℚ) ^ 3 := by
  rw [imakuraFlops_def, svdFlops_def, svdFlops_def, gemmFlops_def,
    max_eq_left hℓa, min_eq_right hℓa]
  ring

/-- Total approximate FLOP count of Kawakami-DC (`Algorithm 3`, `eq:kawakami-flops-inverse`,
`main.tex:1039-1083`). -/
def kawakamiFlops (a c ℓ : ℕ) : ℚ :=
  (c : ℚ) * qrFlops a ℓ + svdFlops a (c * ℓ) +
    (c : ℚ) * (triInvFlops ℓ + matVecColsFlops ℓ)

/-- Definitional expansion of `kawakamiFlops`. -/
theorem kawakamiFlops_def (a c ℓ : ℕ) :
    kawakamiFlops a c ℓ =
      (c : ℚ) * qrFlops a ℓ + svdFlops a (c * ℓ) +
        (c : ℚ) * (triInvFlops ℓ + matVecColsFlops ℓ) := by rfl

/-- Closed-form FLOP formula `eq:kawakami-flops-inverse` (`main.tex:1074-1083`):
`4 q p² + 8 p³ + c (2 a ℓ² + (2 / 3) ℓ³)`. -/
theorem kawakamiFlops_eq (a c ℓ : ℕ) :
    kawakamiFlops a c ℓ =
      4 * ((max a (c * ℓ) : ℕ) : ℚ) * ((min a (c * ℓ) : ℕ) : ℚ) ^ 2 +
        8 * ((min a (c * ℓ) : ℕ) : ℚ) ^ 3 +
        (c : ℚ) * (2 * (a : ℚ) * (ℓ : ℚ) ^ 2 + (2 / 3 : ℚ) * (ℓ : ℚ) ^ 3) := by
  rw [kawakamiFlops_def, qrFlops_def, svdFlops_def, triInvFlops_def, matVecColsFlops_def]
  ring

/-- Total approximate FLOP count of ODC (`Algorithm 4`, `eq:odc-flops`, `main.tex:1397-1411`). -/
def odcFlops (a c ℓ : ℕ) : ℚ :=
  (c : ℚ) * (gemmFlops ℓ a ℓ + gemmFlops ℓ ℓ ℓ + svdFlops ℓ ℓ + gemmFlops ℓ ℓ ℓ)

/-- Definitional expansion of `odcFlops`. -/
theorem odcFlops_def (a c ℓ : ℕ) :
    odcFlops a c ℓ =
      (c : ℚ) * (gemmFlops ℓ a ℓ + gemmFlops ℓ ℓ ℓ + svdFlops ℓ ℓ + gemmFlops ℓ ℓ ℓ) := by rfl

/-- Closed-form FLOP formula `eq:odc-flops` (`main.tex:1405-1411`):
`2 c a ℓ² + 16 c ℓ³`. -/
theorem odcFlops_eq (a c ℓ : ℕ) :
    odcFlops a c ℓ = 2 * (c : ℚ) * (a : ℚ) * (ℓ : ℚ) ^ 2 + 16 * (c : ℚ) * (ℓ : ℚ) ^ 3 := by
  rw [odcFlops_def, gemmFlops_def, gemmFlops_def, svdFlops_def, max_self, min_self]
  ring

end AlgorithmFlops

/-! ### 3. Asymptotic complexity scales and strict ODC dominance -/

section ComplexityBounds

/-- Baseline complexity scale `min {a (c ℓ)², a² c ℓ}` (`main.tex:902`, `1088`, `1469`). -/
def baselineScale (a c ℓ : ℕ) : ℕ :=
  min (a * (c * ℓ) ^ 2) (a ^ 2 * c * ℓ)

/-- Definitional expansion of `baselineScale`. -/
theorem baselineScale_def (a c ℓ : ℕ) :
    baselineScale a c ℓ = min (a * (c * ℓ) ^ 2) (a ^ 2 * c * ℓ) := by rfl

/-- ODC complexity scale `a c ℓ²` (`main.tex:1415`, `1469`). -/
def odcScale (a c ℓ : ℕ) : ℕ :=
  a * c * ℓ ^ 2

/-- Definitional expansion of `odcScale`. -/
theorem odcScale_def (a c ℓ : ℕ) : odcScale a c ℓ = a * c * ℓ ^ 2 := by rfl

/-- Algebraic identity `(max a (c ℓ)) * (min a (c ℓ))² = min {a (c ℓ)², a² c ℓ}`. -/
theorem max_mul_min_sq_eq_baselineScale (a c ℓ : ℕ) :
    max a (c * ℓ) * (min a (c * ℓ)) ^ 2 = baselineScale a c ℓ := by
  rw [baselineScale_def]
  rcases le_total a (c * ℓ) with h | h
  · rw [max_eq_right h, min_eq_left h]
    have hle : a ^ 2 * c * ℓ ≤ a * (c * ℓ) ^ 2 := by
      have hmul := Nat.mul_le_mul_left (a * (c * ℓ)) h
      nlinarith
    rw [min_eq_right hle]
    ring
  · rw [max_eq_left h, min_eq_right h]
    have hle : a * (c * ℓ) ^ 2 ≤ a ^ 2 * c * ℓ := by
      have hmul := Nat.mul_le_mul_left (a * (c * ℓ)) h
      nlinarith
    rw [min_eq_left hle]

private lemma min_cube_le_baselineScale (a c ℓ : ℕ) :
    (min a (c * ℓ)) ^ 3 ≤ baselineScale a c ℓ := by
  rw [← max_mul_min_sq_eq_baselineScale, pow_succ']
  exact Nat.mul_le_mul_right _ ((min_le_left a (c * ℓ)).trans (le_max_left a (c * ℓ)))

private lemma mul_cube_le_odcScale {a c ℓ : ℕ} (hℓa : ℓ ≤ a) :
    c * ℓ ^ 3 ≤ odcScale a c ℓ := by
  rw [odcScale_def]
  calc c * ℓ ^ 3 = ℓ * c * ℓ ^ 2 := by ring
    _ ≤ a * c * ℓ ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hℓa)

/-- For `1 ≤ c` and `ℓ ≤ a`, the ODC scale is bounded by the baseline scale:
`a c ℓ² ≤ min {a (c ℓ)², a² c ℓ}`. -/
theorem odcScale_le_baselineScale {a c ℓ : ℕ} (hc : 1 ≤ c) (hℓa : ℓ ≤ a) :
    odcScale a c ℓ ≤ baselineScale a c ℓ := by
  rw [odcScale_def, baselineScale_def]
  refine le_min ?_ ?_
  · calc a * c * ℓ ^ 2 = a * (c * ℓ ^ 2) := by ring
      _ ≤ a * (c * c * ℓ ^ 2) := by
          refine Nat.mul_le_mul_left a (Nat.mul_le_mul_right (ℓ ^ 2) ?_)
          exact Nat.le_mul_of_pos_left c hc
      _ = a * (c * ℓ) ^ 2 := by ring
  · calc a * c * ℓ ^ 2 = (a * ℓ) * (c * ℓ) := by ring
      _ ≤ (a * a) * (c * ℓ) := Nat.mul_le_mul_right (c * ℓ) (Nat.mul_le_mul_left a hℓa)
      _ = a ^ 2 * c * ℓ := by ring

/-- Strict complexity separation (`main.tex:1469`): under `2 ≤ c`, `1 ≤ ℓ`, `ℓ ≤ m`, and `m < a`,
ODC has strictly smaller asymptotic scale than baseline DC methods:
`a c ℓ² < min {a (c ℓ)², a² c ℓ}`. -/
theorem odcScale_lt_baselineScale {a c ℓ m : ℕ} (hc : 2 ≤ c) (hℓ : 1 ≤ ℓ) (hℓm : ℓ ≤ m)
    (hma : m < a) : odcScale a c ℓ < baselineScale a c ℓ := by
  have hℓa : ℓ < a := lt_of_le_of_lt hℓm hma
  have ha : 1 ≤ a := Nat.le_trans hℓ hℓa.le
  rw [odcScale_def, baselineScale_def]
  refine lt_min ?_ ?_
  · have hcc : c < c * c := lt_mul_of_one_lt_right (by omega) hc
    have hpos : 0 < a * ℓ ^ 2 := Nat.mul_pos ha (pow_pos hℓ 2)
    have hlt : a * ℓ ^ 2 * c < a * ℓ ^ 2 * (c * c) := Nat.mul_lt_mul_of_pos_left hcc hpos
    simpa only [mul_assoc, mul_left_comm, mul_comm, pow_two] using hlt
  · have hpos : 0 < a * c * ℓ := Nat.mul_pos (Nat.mul_pos ha (by omega)) hℓ
    have hlt : a * c * ℓ * ℓ < a * c * ℓ * a := Nat.mul_lt_mul_of_pos_left hℓa hpos
    simpa only [pow_two, mul_assoc, mul_left_comm, mul_comm] using hlt

/-- Explicit `Θ(min{a (c ℓ)², a² c ℓ})` two-sided FLOP bounds for Imakura-DC (`1 ≤ c`, `ℓ ≤ a`,
`main.tex:900-903`). -/
theorem imakuraFlops_bounds {a c ℓ : ℕ} (hc : 1 ≤ c) (hℓa : ℓ ≤ a) :
    4 * (baselineScale a c ℓ : ℚ) ≤ imakuraFlops a c ℓ ∧
      imakuraFlops a c ℓ ≤ 28 * (baselineScale a c ℓ : ℚ) := by
  rw [imakuraFlops_eq hℓa]
  have hq : ((max a (c * ℓ) : ℕ) : ℚ) * ((min a (c * ℓ) : ℕ) : ℚ) ^ 2 =
      (baselineScale a c ℓ : ℚ) := by
    exact_mod_cast max_mul_min_sq_eq_baselineScale a c ℓ
  have hp : ((min a (c * ℓ) : ℕ) : ℚ) ^ 3 ≤ (baselineScale a c ℓ : ℚ) := by
    exact_mod_cast min_cube_le_baselineScale a c ℓ
  have hodc : (a : ℚ) * (c : ℚ) * (ℓ : ℚ) ^ 2 ≤ (baselineScale a c ℓ : ℚ) := by
    exact_mod_cast odcScale_le_baselineScale hc hℓa
  have h1c : (a : ℚ) * (ℓ : ℚ) ^ 2 ≤ (a : ℚ) * (c : ℚ) * (ℓ : ℚ) ^ 2 := by
    have hcQ : (1 : ℚ) ≤ (c : ℚ) := by exact_mod_cast hc
    nlinarith [show (0 : ℚ) ≤ (a : ℚ) * (ℓ : ℚ) ^ 2 by positivity]
  have hc3 : (c : ℚ) * (ℓ : ℚ) ^ 3 ≤ (a : ℚ) * (c : ℚ) * (ℓ : ℚ) ^ 2 := by
    exact_mod_cast mul_cube_le_odcScale hℓa
  have hnonneg : (0 : ℚ) ≤ (c : ℚ) * (a : ℚ) * (ℓ : ℚ) ^ 2 := by positivity
  have hpnonneg : (0 : ℚ) ≤ ((min a (c * ℓ) : ℕ) : ℚ) ^ 3 := by positivity
  have hcl3nonneg : (0 : ℚ) ≤ (c : ℚ) * (ℓ : ℚ) ^ 3 := by positivity
  have hbase_nn : (0 : ℚ) ≤ (baselineScale a c ℓ : ℚ) := by positivity
  refine ⟨?_, ?_⟩
  · nlinarith [hq]
  · calc
      4 * ((max a (c * ℓ) : ℕ) : ℚ) * ((min a (c * ℓ) : ℕ) : ℚ) ^ 2 +
          8 * ((min a (c * ℓ) : ℕ) : ℚ) ^ 3 +
          (6 * (c : ℚ) + 2) * (a : ℚ) * (ℓ : ℚ) ^ 2 +
          8 * (c : ℚ) * (ℓ : ℚ) ^ 3
        = 4 * (((max a (c * ℓ) : ℕ) : ℚ) * ((min a (c * ℓ) : ℕ) : ℚ) ^ 2) +
            8 * ((min a (c * ℓ) : ℕ) : ℚ) ^ 3 +
            6 * ((a : ℚ) * (c : ℚ) * (ℓ : ℚ) ^ 2) +
            2 * ((a : ℚ) * (ℓ : ℚ) ^ 2) +
            8 * ((c : ℚ) * (ℓ : ℚ) ^ 3) := by ring
      _ ≤ 4 * (baselineScale a c ℓ : ℚ) + 8 * (baselineScale a c ℓ : ℚ) +
            6 * (baselineScale a c ℓ : ℚ) + 2 * (baselineScale a c ℓ : ℚ) +
            8 * (baselineScale a c ℓ : ℚ) := by
          linarith [hq, hp, hodc, h1c, hc3]
      _ = 28 * (baselineScale a c ℓ : ℚ) := by ring

/-- Explicit `Θ(min{a (c ℓ)², a² c ℓ})` two-sided FLOP bounds for Kawakami-DC (`1 ≤ c`, `ℓ ≤ a`,
`main.tex:1086-1089`). -/
theorem kawakamiFlops_bounds {a c ℓ : ℕ} (hc : 1 ≤ c) (hℓa : ℓ ≤ a) :
    4 * (baselineScale a c ℓ : ℚ) ≤ kawakamiFlops a c ℓ ∧
      kawakamiFlops a c ℓ ≤ (44 / 3 : ℚ) * (baselineScale a c ℓ : ℚ) := by
  rw [kawakamiFlops_eq]
  have hq : ((max a (c * ℓ) : ℕ) : ℚ) * ((min a (c * ℓ) : ℕ) : ℚ) ^ 2 =
      (baselineScale a c ℓ : ℚ) := by
    exact_mod_cast max_mul_min_sq_eq_baselineScale a c ℓ
  have hp : ((min a (c * ℓ) : ℕ) : ℚ) ^ 3 ≤ (baselineScale a c ℓ : ℚ) := by
    exact_mod_cast min_cube_le_baselineScale a c ℓ
  have hodc : (a : ℚ) * (c : ℚ) * (ℓ : ℚ) ^ 2 ≤ (baselineScale a c ℓ : ℚ) := by
    exact_mod_cast odcScale_le_baselineScale hc hℓa
  have hc3 : (c : ℚ) * (ℓ : ℚ) ^ 3 ≤ (a : ℚ) * (c : ℚ) * (ℓ : ℚ) ^ 2 := by
    exact_mod_cast mul_cube_le_odcScale hℓa
  have hpnonneg : (0 : ℚ) ≤ ((min a (c * ℓ) : ℕ) : ℚ) ^ 3 := by positivity
  have hcl3nonneg : (0 : ℚ) ≤ (c : ℚ) * (ℓ : ℚ) ^ 3 := by positivity
  have hacnonneg : (0 : ℚ) ≤ (c : ℚ) * (a : ℚ) * (ℓ : ℚ) ^ 2 := by positivity
  refine ⟨?_, ?_⟩
  · have : 4 * ((max a (c * ℓ) : ℕ) : ℚ) * ((min a (c * ℓ) : ℕ) : ℚ) ^ 2 =
        4 * (baselineScale a c ℓ : ℚ) := by linarith [hq]
    nlinarith
  · calc
      4 * ((max a (c * ℓ) : ℕ) : ℚ) * ((min a (c * ℓ) : ℕ) : ℚ) ^ 2 +
          8 * ((min a (c * ℓ) : ℕ) : ℚ) ^ 3 +
          (c : ℚ) * (2 * (a : ℚ) * (ℓ : ℚ) ^ 2 + (2 / 3 : ℚ) * (ℓ : ℚ) ^ 3)
        = 4 * (((max a (c * ℓ) : ℕ) : ℚ) * ((min a (c * ℓ) : ℕ) : ℚ) ^ 2) +
            8 * ((min a (c * ℓ) : ℕ) : ℚ) ^ 3 +
            2 * ((a : ℚ) * (c : ℚ) * (ℓ : ℚ) ^ 2) +
            (2 / 3 : ℚ) * ((c : ℚ) * (ℓ : ℚ) ^ 3) := by ring
      _ ≤ 4 * (baselineScale a c ℓ : ℚ) + 8 * (baselineScale a c ℓ : ℚ) +
            2 * (baselineScale a c ℓ : ℚ) + (2 / 3 : ℚ) * (baselineScale a c ℓ : ℚ) := by
          linarith [hq, hp, hodc, hc3]
      _ = (44 / 3 : ℚ) * (baselineScale a c ℓ : ℚ) := by ring

/-- Explicit `Θ(a c ℓ²)` two-sided FLOP bounds for ODC (`ℓ ≤ a`, `main.tex:1413-1416`). -/
theorem odcFlops_bounds {a c ℓ : ℕ} (hℓa : ℓ ≤ a) :
    2 * (odcScale a c ℓ : ℚ) ≤ odcFlops a c ℓ ∧
      odcFlops a c ℓ ≤ 18 * (odcScale a c ℓ : ℚ) := by
  rw [odcFlops_eq]
  have hsc : (odcScale a c ℓ : ℚ) = (a : ℚ) * (c : ℚ) * (ℓ : ℚ) ^ 2 := by
    rw [odcScale_def]; push_cast; ring
  have hc3 : (c : ℚ) * (ℓ : ℚ) ^ 3 ≤ (odcScale a c ℓ : ℚ) := by
    exact_mod_cast mul_cube_le_odcScale hℓa
  have hnonneg : (0 : ℚ) ≤ (c : ℚ) * (ℓ : ℚ) ^ 3 := by positivity
  refine ⟨by linarith [hsc], by linarith [hsc, hc3]⟩

/-- Concrete FLOP dominance: for `5 ≤ c`, `1 ≤ ℓ`, and `5 * ℓ ≤ a`, ODC uses strictly fewer
FLOPs than both Imakura-DC and Kawakami-DC. -/
theorem odcFlops_lt_baseline {a c ℓ : ℕ} (hc : 5 ≤ c) (hℓ : 1 ≤ ℓ) (h5ℓ : 5 * ℓ ≤ a) :
    odcFlops a c ℓ < imakuraFlops a c ℓ ∧ odcFlops a c ℓ < kawakamiFlops a c ℓ := by
  have hℓa : ℓ ≤ a := by omega
  have h1c : 1 ≤ c := by omega
  have hodc_up : odcFlops a c ℓ ≤ 18 * (odcScale a c ℓ : ℚ) := (odcFlops_bounds hℓa).2
  have him_lo : 4 * (baselineScale a c ℓ : ℚ) ≤ imakuraFlops a c ℓ :=
    (imakuraFlops_bounds h1c hℓa).1
  have hkw_lo : 4 * (baselineScale a c ℓ : ℚ) ≤ kawakamiFlops a c ℓ :=
    (kawakamiFlops_bounds h1c hℓa).1
  have ha : 0 < a := by omega
  have hc0 : 0 < c := by omega
  have h18_lt : 18 * odcScale a c ℓ < 4 * baselineScale a c ℓ := by
    rw [odcScale_def, baselineScale_def]
    rcases le_total (a * (c * ℓ) ^ 2) (a ^ 2 * c * ℓ) with h | h
    · rw [min_eq_left h]
      have hc5 : 18 < 4 * c := by omega
      have hpos : 0 < a * c * ℓ ^ 2 := by positivity
      calc 18 * (a * c * ℓ ^ 2) < (4 * c) * (a * c * ℓ ^ 2) :=
            Nat.mul_lt_mul_of_pos_right hc5 hpos
        _ = 4 * (a * (c * ℓ) ^ 2) := by ring
    · rw [min_eq_right h]
      have ha5 : 18 * ℓ < 4 * a := by omega
      have hpos : 0 < a * c * ℓ := by positivity
      calc 18 * (a * c * ℓ ^ 2) = (18 * ℓ) * (a * c * ℓ) := by ring
        _ < (4 * a) * (a * c * ℓ) := Nat.mul_lt_mul_of_pos_right ha5 hpos
        _ = 4 * (a ^ 2 * c * ℓ) := by ring
  have h18_ltQ : 18 * (odcScale a c ℓ : ℚ) < 4 * (baselineScale a c ℓ : ℚ) := by
    exact_mod_cast h18_lt
  exact ⟨by linarith, by linarith⟩

end ComplexityBounds

/-! ### 4. Peak memory footprints (`Θ(a c ℓ)`) -/

section PeakMemory

/-- Peak memory footprint (in real scalars) of Imakura-DC across its three stages
(`main.tex:921-962`), with workspace constant `α ≥ 0`. -/
def imakuraPeakMemory (a c ℓ : ℕ) (α : ℝ) : ℝ :=
  let p := ((min a (c * ℓ) : ℕ) : ℝ)
  max ((a * c * ℓ : ℝ) + α * ((a * ℓ : ℝ) + p ^ 2))
    (max ((a * c * ℓ : ℝ) + 2 * (a * ℓ : ℝ) + (ℓ : ℝ) ^ 2)
      ((a * c * ℓ : ℝ) + α * ((a * ℓ : ℝ) + (ℓ : ℝ) ^ 2) + (c : ℝ) * (ℓ : ℝ) ^ 2))

/-- Definitional expansion of `imakuraPeakMemory`. -/
theorem imakuraPeakMemory_def (a c ℓ : ℕ) (α : ℝ) :
    imakuraPeakMemory a c ℓ α =
      max ((a * c * ℓ : ℝ) + α * ((a * ℓ : ℝ) + ((min a (c * ℓ) : ℕ) : ℝ) ^ 2))
        (max ((a * c * ℓ : ℝ) + 2 * (a * ℓ : ℝ) + (ℓ : ℝ) ^ 2)
          ((a * c * ℓ : ℝ) + α * ((a * ℓ : ℝ) + (ℓ : ℝ) ^ 2) + (c : ℝ) * (ℓ : ℝ) ^ 2)) := by
  rfl

/-- Peak memory footprint (in real scalars) of Kawakami-DC across its four stages
(`main.tex:1107-1143`), with workspace constant `α ≥ 0`. -/
def kawakamiPeakMemory (a c ℓ : ℕ) (α : ℝ) : ℝ :=
  let p := ((min a (c * ℓ) : ℕ) : ℝ)
  max ((a * c * ℓ : ℝ) + α * (a * ℓ : ℝ))
    (max ((a * c * ℓ : ℝ) + (c : ℝ) * (ℓ : ℝ) ^ 2)
      (max ((a * c * ℓ : ℝ) + α * p ^ 2)
        ((a * c * ℓ : ℝ) + (c : ℝ) * (ℓ : ℝ) ^ 2 + α * (ℓ : ℝ) ^ 2)))

/-- Definitional expansion of `kawakamiPeakMemory`. -/
theorem kawakamiPeakMemory_def (a c ℓ : ℕ) (α : ℝ) :
    kawakamiPeakMemory a c ℓ α =
      max ((a * c * ℓ : ℝ) + α * (a * ℓ : ℝ))
        (max ((a * c * ℓ : ℝ) + (c : ℝ) * (ℓ : ℝ) ^ 2)
          (max ((a * c * ℓ : ℝ) + α * ((min a (c * ℓ) : ℕ) : ℝ) ^ 2)
            ((a * c * ℓ : ℝ) + (c : ℝ) * (ℓ : ℝ) ^ 2 + α * (ℓ : ℝ) ^ 2))) := by
  rfl

/-- Peak memory footprint (in real scalars) of ODC (`main.tex:1436-1443`), with workspace
constant `α ≥ 0`. -/
def odcPeakMemory (a c ℓ : ℕ) (α : ℝ) : ℝ :=
  (a * c * ℓ : ℝ) + (c : ℝ) * (ℓ : ℝ) ^ 2 + (ℓ : ℝ) ^ 2 + α * (ℓ : ℝ) ^ 2

/-- Definitional expansion of `odcPeakMemory`. -/
theorem odcPeakMemory_def (a c ℓ : ℕ) (α : ℝ) :
    odcPeakMemory a c ℓ α =
      (a * c * ℓ : ℝ) + (c : ℝ) * (ℓ : ℝ) ^ 2 + (ℓ : ℝ) ^ 2 + α * (ℓ : ℝ) ^ 2 := by
  rfl

private lemma memory_dom_ineqs {a c ℓ : ℕ} (hc : 1 ≤ c) (hℓa : ℓ ≤ a) :
    (a * ℓ : ℝ) ≤ (a * c * ℓ : ℝ) ∧
      (ℓ : ℝ) ^ 2 ≤ (a * c * ℓ : ℝ) ∧
      (c : ℝ) * (ℓ : ℝ) ^ 2 ≤ (a * c * ℓ : ℝ) ∧
      ((min a (c * ℓ) : ℕ) : ℝ) ^ 2 ≤ (a * c * ℓ : ℝ) := by
  have h1 : a * ℓ ≤ a * c * ℓ := by
    calc a * ℓ = a * 1 * ℓ := by ring
      _ ≤ a * c * ℓ := Nat.mul_le_mul_right ℓ (Nat.mul_le_mul_left a hc)
  have h2 : c * ℓ ^ 2 ≤ a * c * ℓ := by
    calc c * ℓ ^ 2 = ℓ * c * ℓ := by ring
      _ ≤ a * c * ℓ := Nat.mul_le_mul_right ℓ (Nat.mul_le_mul_right c hℓa)
  have h3 : ℓ ^ 2 ≤ a * c * ℓ := le_trans (Nat.le_mul_of_pos_left (ℓ ^ 2) hc) h2
  have h4 : (min a (c * ℓ)) ^ 2 ≤ a * (c * ℓ) := by
    rw [pow_two]
    exact Nat.mul_le_mul (min_le_left a (c * ℓ)) (min_le_right a (c * ℓ))
  refine ⟨by exact_mod_cast h1, by exact_mod_cast h3, by exact_mod_cast h2, ?_⟩
  simpa only [mul_assoc] using (by exact_mod_cast h4 : (((min a (c * ℓ) : ℕ) : ℝ) ^ 2 ≤ _))

/-- Peak memory of Imakura-DC is `Θ(a c ℓ)` for `1 ≤ c`, `ℓ ≤ a` (`main.tex:961`). -/
theorem imakuraPeakMemory_bounds {a c ℓ : ℕ} (hc : 1 ≤ c) (hℓa : ℓ ≤ a) {α : ℝ} (hα : 0 ≤ α) :
    (a * c * ℓ : ℝ) ≤ imakuraPeakMemory a c ℓ α ∧
      imakuraPeakMemory a c ℓ α ≤ (4 + 2 * α) * (a * c * ℓ : ℝ) := by
  rw [imakuraPeakMemory_def]
  obtain ⟨h1, h2, h3, h4⟩ := memory_dom_ineqs hc hℓa
  have hnn : (0 : ℝ) ≤ (a * c * ℓ : ℝ) := by positivity
  have hws : 0 ≤ α * ((a * ℓ : ℝ) + ((min a (c * ℓ) : ℕ) : ℝ) ^ 2) := by positivity
  refine ⟨le_max_of_le_left (by linarith), max_le ?_ (max_le ?_ ?_)⟩
  · nlinarith
  · nlinarith
  · nlinarith

/-- Peak memory of Kawakami-DC is `Θ(a c ℓ)` for `1 ≤ c`, `ℓ ≤ a` (`main.tex:1141`). -/
theorem kawakamiPeakMemory_bounds {a c ℓ : ℕ} (hc : 1 ≤ c) (hℓa : ℓ ≤ a) {α : ℝ} (hα : 0 ≤ α) :
    (a * c * ℓ : ℝ) ≤ kawakamiPeakMemory a c ℓ α ∧
      kawakamiPeakMemory a c ℓ α ≤ (2 + α) * (a * c * ℓ : ℝ) := by
  rw [kawakamiPeakMemory_def]
  obtain ⟨h1, h2, h3, h4⟩ := memory_dom_ineqs hc hℓa
  have hnn : (0 : ℝ) ≤ (a * c * ℓ : ℝ) := by positivity
  have hws : 0 ≤ α * (a * ℓ : ℝ) := by positivity
  refine ⟨le_max_of_le_left (by linarith), max_le ?_ (max_le ?_ (max_le ?_ ?_))⟩
  · nlinarith
  · nlinarith
  · nlinarith
  · nlinarith

/-- Peak memory of ODC is `Θ(a c ℓ)` for `1 ≤ c`, `ℓ ≤ a` (`main.tex:1442`). -/
theorem odcPeakMemory_bounds {a c ℓ : ℕ} (hc : 1 ≤ c) (hℓa : ℓ ≤ a) {α : ℝ} (hα : 0 ≤ α) :
    (a * c * ℓ : ℝ) ≤ odcPeakMemory a c ℓ α ∧
      odcPeakMemory a c ℓ α ≤ (3 + α) * (a * c * ℓ : ℝ) := by
  rw [odcPeakMemory_def]
  obtain ⟨_, h2, h3, _⟩ := memory_dom_ineqs hc hℓa
  have hnn : (0 : ℝ) ≤ (a * c * ℓ : ℝ) := by positivity
  refine ⟨?_, ?_⟩
  · have hpos : (0 : ℝ) ≤ (c : ℝ) * (ℓ : ℝ) ^ 2 + (ℓ : ℝ) ^ 2 + α * (ℓ : ℝ) ^ 2 := by positivity
    linarith
  · nlinarith

end PeakMemory

end Papers.arxiv_2403_02780
