module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kahlil Dozier, Justin Beltran, Kylie Berg,
   Hugo Matousek, Loqman Salamatian, Ethan Katz-Bassett, Dan Rubenstein, "Technical Report:
   Toward Applying Quantum Computing to Network Verification", arXiv:2410.17184,
   https://arxiv.org/abs/2410.17184, DOI: https://doi.org/10.1145/3696348.3696891. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Data.BitString.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Log
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Quantum Circuit Qubit-Count Complexity Analysis

Formalization of Section 6 of `arXiv:2410.17184` (*Technical Report: Toward Applying Quantum
Computing to Network Verification*, `main.tex:366-409`):

- **Section 6.1 Data Plane Verification** (`main.tex:396-404`):
  - Exact qubit-count formulas `dataPlaneQubits` (without mid-circuit reset) and
    `dataPlaneQubitsReset` (with mid-circuit reset), paired with explicit register accounting
    (`DataPlaneRegisterBudget`) and injective bitstring encoding via `Cslib.BitString.indexBits`.
  - Exact mid-circuit reset qubit savings `(k - 1 + G * (2 * k - 1)) * ⌈log₂ P⌉`.
  - Exact affine-linear scaling in the header bit-width `⌈log₂ n⌉` (`Θ(log n)`, `main.tex:402`).
  - **Formalization note on router scaling (`main.tex:404`)**: under the paper's parameter regime
    `ℓ = P = R * r`, `k = R`, `G = 5` (`r ≥ 1`), both `dataPlaneQubits` and `dataPlaneQubitsReset`
    are NOT `O(R)` asymptotically (`dataPlaneQubits_not_isBigO_routers`,
    `dataPlaneQubitsReset_not_isBigO_routers`), because of the `P * ⌈log₂ P⌉` term; their sharp
    asymptotic growth is `Θ(R log R)` (`dataPlaneQubits_isTheta_mul_log_routers`,
    `dataPlaneQubitsReset_isTheta_mul_log_routers`).
- **Section 6.2 Control Plane Verification** (`main.tex:406-409`):
  - Exact integer qubit-count formulas `controlPlaneQubits` and `controlPlaneQubitsReset`.
  - Exact affine-linear scaling `Θ(e)` in the number of edges `e` under `d = r - 1`, `g = r`
    (`main.tex:409`).
  - Exact characterization of when mid-circuit reset reduces qubit count
    (`controlPlaneQubitsReset_le_iff`), always holding under `d = r - 1`, `g = r` for `r ≥ 2`,
    with a boundary counterexample when `g < r` (`controlPlaneQubitsReset_gt_counterexample`).

## Main definitions

- `Papers.arxiv_2410_17184.dataPlaneQubits`, `Papers.arxiv_2410_17184.dataPlaneQubitsReset`
- `Papers.arxiv_2410_17184.DataPlaneRegisterBudget`
- `Papers.arxiv_2410_17184.controlPlaneQubits`,
  `Papers.arxiv_2410_17184.controlPlaneQubitsReset`

## Main results

- `Papers.arxiv_2410_17184.dataPlaneQubits_eq_reset_add`
- `Papers.arxiv_2410_17184.dataPlaneQubits_headerBits_affine`
- `Papers.arxiv_2410_17184.dataPlaneQubits_isTheta_log_headers`
- `Papers.arxiv_2410_17184.dataPlaneQubits_not_isBigO_routers`
- `Papers.arxiv_2410_17184.dataPlaneQubits_isTheta_mul_log_routers`
- `Papers.arxiv_2410_17184.controlPlaneQubits_isTheta_edges`
- `Papers.arxiv_2410_17184.controlPlaneQubits_paperRegime_sub_reset`
- `Papers.arxiv_2410_17184.controlPlaneQubitsReset_gt_counterexample`
-/

public section

namespace Papers.arxiv_2410_17184

open Asymptotics Filter Real

/-! ### Section 6.1: Data Plane Qubit Formulas and Register Accounting -/

/-- Section 6.1 (`main.tex:400`) qubit count for Data Plane verification without mid-circuit
reset gates: `(1 + ℓ) ⌈log₂ n⌉ + (P + k + G(2k - 1)) ⌈log₂ P⌉ + 2 max(ℓ, P) + P + ℓ`. -/
def dataPlaneQubits (n ℓ P k G : ℕ) : ℕ :=
  (1 + ℓ) * Nat.clog 2 n + (P + k + G * (2 * k - 1)) * Nat.clog 2 P + 2 * max ℓ P + P + ℓ

/-- Section 6.1 (`main.tex:400`) qubit count for Data Plane verification with mid-circuit reset
gates: `(1 + ℓ) ⌈log₂ n⌉ + (1 + P) ⌈log₂ P⌉ + 2 max(ℓ, P) + P + ℓ`. -/
def dataPlaneQubitsReset (n ℓ P : ℕ) : ℕ :=
  (1 + ℓ) * Nat.clog 2 n + (1 + P) * Nat.clog 2 P + 2 * max ℓ P + P + ℓ

/-- Explicit qubit register decomposition for the Section 6.1 data plane Grover circuit
(`main.tex:400`). -/
@[ext]
structure DataPlaneRegisterBudget where
  /-- Input packet header register (`⌈log₂ n⌉` qubits). -/
  headerReg : ℕ
  /-- Wildcard-expression comparator registers (`ℓ ⌈log₂ n⌉` qubits). -/
  wildcardRegs : ℕ
  /-- Port-table encoding registers (`P ⌈log₂ P⌉` qubits). -/
  portTableRegs : ℕ
  /-- Per-hop and Grover-iterate location registers (`(k + G(2k - 1)) ⌈log₂ P⌉` without reset,
  or `⌈log₂ P⌉` with mid-circuit reset). -/
  hopLocationRegs : ℕ
  /-- Control and match-flag ancilla qubits (`2 max(ℓ, P) + P + ℓ` qubits). -/
  flagAncillas : ℕ

/-- Total qubits in a `DataPlaneRegisterBudget`. -/
def DataPlaneRegisterBudget.total (b : DataPlaneRegisterBudget) : ℕ :=
  b.headerReg + b.wildcardRegs + b.portTableRegs + b.hopLocationRegs + b.flagAncillas

/-- Register budget for the Section 6.1 data plane circuit without mid-circuit reset. -/
def dataPlaneBudget (n ℓ P k G : ℕ) : DataPlaneRegisterBudget where
  headerReg := Nat.clog 2 n
  wildcardRegs := ℓ * Nat.clog 2 n
  portTableRegs := P * Nat.clog 2 P
  hopLocationRegs := (k + G * (2 * k - 1)) * Nat.clog 2 P
  flagAncillas := 2 * max ℓ P + P + ℓ

/-- Register budget for the Section 6.1 data plane circuit with mid-circuit reset gates. -/
def dataPlaneBudgetReset (n ℓ P : ℕ) : DataPlaneRegisterBudget where
  headerReg := Nat.clog 2 n
  wildcardRegs := ℓ * Nat.clog 2 n
  portTableRegs := P * Nat.clog 2 P
  hopLocationRegs := Nat.clog 2 P
  flagAncillas := 2 * max ℓ P + P + ℓ

/-- The explicit register decomposition without reset totals `dataPlaneQubits n ℓ P k G`. -/
theorem dataPlaneBudget_total (n ℓ P k G : ℕ) :
    (dataPlaneBudget n ℓ P k G).total = dataPlaneQubits n ℓ P k G := by
  simp only [DataPlaneRegisterBudget.total, dataPlaneBudget, dataPlaneQubits]
  ring

/-- The explicit register decomposition with reset totals `dataPlaneQubitsReset n ℓ P`. -/
theorem dataPlaneBudgetReset_total (n ℓ P : ℕ) :
    (dataPlaneBudgetReset n ℓ P).total = dataPlaneQubitsReset n ℓ P := by
  simp only [DataPlaneRegisterBudget.total, dataPlaneBudgetReset, dataPlaneQubitsReset]
  ring

/-- `Nat.clog 2 n` header qubits and `Nat.clog 2 P` port qubits suffice to injectively encode
all `n` headers and all `P` ports via `Cslib.BitString.indexBits`. -/
theorem header_and_port_encoding_injective (n P : ℕ) :
    Function.Injective (Cslib.BitString.indexBits (n := n)) ∧
      Function.Injective (Cslib.BitString.indexBits (n := P)) :=
  ⟨Cslib.BitString.indexBits_injective, Cslib.BitString.indexBits_injective⟩

/-- **Exact qubit savings from mid-circuit reset in Data Plane verification** (`main.tex:400`):
for `k ≥ 1`, mid-circuit reset saves exactly `(k - 1 + G * (2 * k - 1)) * ⌈log₂ P⌉` qubits. -/
theorem dataPlaneQubits_eq_reset_add (n ℓ P k G : ℕ) (hk : 1 ≤ k) :
    dataPlaneQubits n ℓ P k G =
      dataPlaneQubitsReset n ℓ P + (k - 1 + G * (2 * k - 1)) * Nat.clog 2 P := by
  unfold dataPlaneQubits dataPlaneQubitsReset
  have hk' : P + k + G * (2 * k - 1) = (1 + P) + (k - 1 + G * (2 * k - 1)) := by omega
  rw [hk', add_mul]
  ring

/-- Mid-circuit reset never increases the Section 6.1 data plane qubit count for `k ≥ 1`. -/
theorem dataPlaneQubitsReset_le (n ℓ P k G : ℕ) (hk : 1 ≤ k) :
    dataPlaneQubitsReset n ℓ P ≤ dataPlaneQubits n ℓ P k G := by
  rw [dataPlaneQubits_eq_reset_add n ℓ P k G hk]
  exact Nat.le_add_right _ _

/-- Mid-circuit reset strictly reduces the Section 6.1 data plane qubit count whenever `P ≥ 2`,
`k ≥ 1`, and either `k ≥ 2` or `G ≥ 1`. -/
theorem dataPlaneQubitsReset_lt (n ℓ P k G : ℕ) (hP : 2 ≤ P) (hk : 1 ≤ k)
    (hstrict : 2 ≤ k ∨ 1 ≤ G) :
    dataPlaneQubitsReset n ℓ P < dataPlaneQubits n ℓ P k G := by
  rw [dataPlaneQubits_eq_reset_add n ℓ P k G hk]
  have hlog : 1 ≤ Nat.clog 2 P := by
    have hlt : 0 < Nat.clog 2 P := (Nat.lt_clog_iff_pow_lt (by norm_num)).mpr (by omega)
    omega
  have hcoeff : 1 ≤ k - 1 + G * (2 * k - 1) := by
    rcases hstrict with hk2 | hG1
    · omega
    · have h2k : 1 ≤ 2 * k - 1 := by omega
      have hmul : 1 ≤ G * (2 * k - 1) := Nat.mul_pos hG1 h2k
      omega
  have hpos : 0 < (k - 1 + G * (2 * k - 1)) * Nat.clog 2 P := Nat.mul_pos hcoeff hlog
  omega

/-- **Exact affine linearity in the number of header bits `b`** (Section 6.1, `main.tex:402`):
for `n = 2^b` headers, `dataPlaneQubits` is an exact affine function of `b` with slope `1 + ℓ`. -/
theorem dataPlaneQubits_headerBits_affine (b ℓ P k G : ℕ) :
    dataPlaneQubits (2 ^ b) ℓ P k G = (1 + ℓ) * b + dataPlaneQubits 1 ℓ P k G := by
  unfold dataPlaneQubits
  rw [Nat.clog_pow 2 b (by norm_num), Nat.clog_one_right]
  ring

/-- **Exact affine linearity in `b` with mid-circuit reset** (Section 6.1, `main.tex:402`). -/
theorem dataPlaneQubitsReset_headerBits_affine (b ℓ P : ℕ) :
    dataPlaneQubitsReset (2 ^ b) ℓ P = (1 + ℓ) * b + dataPlaneQubitsReset 1 ℓ P := by
  unfold dataPlaneQubitsReset
  rw [Nat.clog_pow 2 b (by norm_num), Nat.clog_one_right]
  ring

/-! ### Logarithmic bounds for `Nat.clog 2` and Section 6.1 asymptotics -/

private theorem clog_two_real_bounds {m : ℕ} (hm : 2 ≤ m) :
    Real.log (m : ℝ) / Real.log 2 ≤ (Nat.clog 2 m : ℝ) ∧
      (Nat.clog 2 m : ℝ) ≤ Real.log (m : ℝ) / Real.log 2 + 1 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hle_pow : m ≤ 2 ^ Nat.clog 2 m := Nat.le_pow_clog (by norm_num) m
  have hclog_pos : 1 ≤ Nat.clog 2 m :=
    (Nat.lt_clog_iff_pow_lt (by norm_num)).mpr (by omega)
  have hlt_pow : 2 ^ (Nat.clog 2 m - 1) < m := by
    by_contra h
    push Not at h
    have hle : Nat.clog 2 m ≤ Nat.clog 2 m - 1 := Nat.clog_le_of_le_pow h
    omega
  refine ⟨?_, ?_⟩
  · rw [div_le_iff₀ hlog2]
    have h1 : Real.log (m : ℝ) ≤ Real.log ((2 ^ Nat.clog 2 m : ℕ) : ℝ) :=
      Real.log_le_log hm0 (by exact_mod_cast hle_pow)
    simpa [Real.log_pow] using h1
  · have h1 : Real.log ((2 ^ (Nat.clog 2 m - 1) : ℕ) : ℝ) < Real.log (m : ℝ) :=
      Real.log_lt_log (by positivity) (by exact_mod_cast hlt_pow)
    simp only [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at h1
    have hsub : ((Nat.clog 2 m - 1 : ℕ) : ℝ) = (Nat.clog 2 m : ℝ) - 1 := by
      simpa using Nat.cast_sub (R := ℝ) hclog_pos
    rw [hsub] at h1
    have hdiv : (Nat.clog 2 m : ℝ) - 1 < Real.log (m : ℝ) / Real.log 2 :=
      (lt_div_iff₀ hlog2).mpr h1
    linarith

/-- **Logarithmic scaling in the total number of headers `n`** (Section 6.1, `main.tex:402`):
for any fixed network parameters `(ℓ, P, k, G)`, `dataPlaneQubits n ℓ P k G = Θ(log n)` as
`n → ∞`. -/
theorem dataPlaneQubits_isTheta_log_headers (ℓ P k G : ℕ) :
    (fun n : ℕ ↦ (dataPlaneQubits n ℓ P k G : ℝ)) =Θ[atTop] fun n : ℕ ↦ Real.log (n : ℝ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set C₀ : ℝ := (((P + k + G * (2 * k - 1)) * Nat.clog 2 P + 2 * max ℓ P + P + ℓ : ℕ) : ℝ)
  constructor
  · rw [Asymptotics.isBigO_iff]
    refine ⟨((1 + ℓ : ℕ) : ℝ) / Real.log 2 + (((1 + ℓ : ℕ) : ℝ) + C₀) / Real.log 2,
      Filter.eventually_atTop.mpr ⟨2, fun n hn => ?_⟩⟩
    have hlogn : Real.log 2 ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hn)
    have hone_le : 1 ≤ Real.log (n : ℝ) / Real.log 2 := (one_le_div hlog2).mpr hlogn
    have hclog := (clog_two_real_bounds hn).2
    have hval : (dataPlaneQubits n ℓ P k G : ℝ) =
        ((1 + ℓ : ℕ) : ℝ) * (Nat.clog 2 n : ℝ) + C₀ := by
      unfold dataPlaneQubits
      push_cast [C₀]
      ring
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by linarith), hval]
    have h1 : ((1 + ℓ : ℕ) : ℝ) * (Nat.clog 2 n : ℝ) ≤
        ((1 + ℓ : ℕ) : ℝ) * (Real.log (n : ℝ) / Real.log 2 + 1) :=
      mul_le_mul_of_nonneg_left hclog (Nat.cast_nonneg _)
    have hC0 : 0 ≤ C₀ := Nat.cast_nonneg _
    have hmul_one : (((1 + ℓ : ℕ) : ℝ) + C₀) * 1 ≤
        (((1 + ℓ : ℕ) : ℝ) + C₀) * (Real.log (n : ℝ) / Real.log 2) :=
      mul_le_mul_of_nonneg_left hone_le (by positivity)
    calc
      ((1 + ℓ : ℕ) : ℝ) * (Nat.clog 2 n : ℝ) + C₀
          ≤ ((1 + ℓ : ℕ) : ℝ) * (Real.log (n : ℝ) / Real.log 2 + 1) + C₀ := by linarith
      _ = ((1 + ℓ : ℕ) : ℝ) / Real.log 2 * Real.log (n : ℝ) +
            (((1 + ℓ : ℕ) : ℝ) + C₀) * 1 := by ring
      _ ≤ ((1 + ℓ : ℕ) : ℝ) / Real.log 2 * Real.log (n : ℝ) +
            (((1 + ℓ : ℕ) : ℝ) + C₀) * (Real.log (n : ℝ) / Real.log 2) := by linarith
      _ = (((1 + ℓ : ℕ) : ℝ) / Real.log 2 + (((1 + ℓ : ℕ) : ℝ) + C₀) / Real.log 2) *
            Real.log (n : ℝ) := by ring
  · rw [Asymptotics.isBigO_iff]
    refine ⟨Real.log 2, Filter.eventually_atTop.mpr ⟨2, fun n hn => ?_⟩⟩
    have hlogn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    have hclog := (clog_two_real_bounds hn).1
    have hle_dp : (Nat.clog 2 n : ℝ) ≤ (dataPlaneQubits n ℓ P k G : ℝ) := by
      have hnat : Nat.clog 2 n ≤ dataPlaneQubits n ℓ P k G := by
        unfold dataPlaneQubits
        have : Nat.clog 2 n ≤ (1 + ℓ) * Nat.clog 2 n :=
          Nat.le_mul_of_pos_left _ (by omega)
        omega
      exact_mod_cast hnat
    rw [Real.norm_of_nonneg hlogn, Real.norm_of_nonneg (Nat.cast_nonneg _)]
    have hmul : Real.log (n : ℝ) ≤ Real.log 2 * (Nat.clog 2 n : ℝ) := by
      rw [mul_comm]
      exact (div_le_iff₀ hlog2).mp hclog
    nlinarith

/-- **Closed form in the Section 6.1 router-scaling regime** (`main.tex:404`):
with `ℓ = P = R * r`, `k = R`, `G = 5` and `1 ≤ R`, `dataPlaneQubits` expands to
`(1 + R * r) ⌈log₂ n⌉ + (R * r + 11 * R - 5) ⌈log₂(R * r)⌉ + 4 * R * r`. -/
theorem dataPlaneQubits_paperRegime_eq (n R r : ℕ) (hR : 1 ≤ R) :
    dataPlaneQubits n (R * r) (R * r) R 5 =
      (1 + R * r) * Nat.clog 2 n + (R * r + 11 * R - 5) * Nat.clog 2 (R * r) + 4 * (R * r) := by
  unfold dataPlaneQubits
  have hcoeff : R * r + R + 5 * (2 * R - 1) = R * r + 11 * R - 5 := by omega
  rw [hcoeff, max_self]
  ring

/-- **Closed form with mid-circuit reset in the Section 6.1 regime** (`main.tex:404`):
with `ℓ = P = R * r`, `dataPlaneQubitsReset` expands to
`(1 + R * r) ⌈log₂ n⌉ + (1 + R * r) ⌈log₂(R * r)⌉ + 4 * R * r`. -/
theorem dataPlaneQubitsReset_paperRegime_eq (n R r : ℕ) :
    dataPlaneQubitsReset n (R * r) (R * r) =
      (1 + R * r) * Nat.clog 2 n + (1 + R * r) * Nat.clog 2 (R * r) + 4 * (R * r) := by
  unfold dataPlaneQubitsReset
  rw [max_self]
  ring

/-- **Superlinear router scaling with mid-circuit reset** (Formalization note on Section 6.1,
`main.tex:404`): for any fixed `n : ℕ` and `r ≥ 1`, and ANY linear slope `C : ℝ`, there exists
`R ≥ 1` such that `C * R < dataPlaneQubitsReset n (R * r) (R * r)`. -/
theorem dataPlaneQubitsReset_superlinear_routers (n r : ℕ) (hr : 1 ≤ r) (C : ℝ) :
    ∃ R : ℕ, 1 ≤ R ∧ C * (R : ℝ) < (dataPlaneQubitsReset n (R * r) (R * r) : ℝ) := by
  let k : ℕ := ⌈max C 0⌉₊ + 1
  refine ⟨2 ^ k, Nat.one_le_two_pow, ?_⟩
  have hk_gt : C < (k : ℝ) := by
    have h1 : max C 0 ≤ (⌈max C 0⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : C ≤ max C 0 := le_max_left _ _
    have h3 : (k : ℝ) = (⌈max C 0⌉₊ : ℝ) + 1 := by simp [k]
    linarith
  have hclog : k ≤ Nat.clog 2 (2 ^ k * r) := by
    calc
      k = Nat.clog 2 (2 ^ k) := (Nat.clog_pow 2 k (by norm_num)).symm
      _ ≤ Nat.clog 2 (2 ^ k * r) := Nat.clog_mono_right 2 (Nat.le_mul_of_pos_right _ hr)
  have hnat : 2 ^ k * k ≤ dataPlaneQubitsReset n (2 ^ k * r) (2 ^ k * r) := by
    rw [dataPlaneQubitsReset_paperRegime_eq]
    have h1 : 2 ^ k ≤ 1 + 2 ^ k * r := by
      have : 2 ^ k ≤ 2 ^ k * r := Nat.le_mul_of_pos_right _ hr
      omega
    have h2 : 2 ^ k * k ≤ (1 + 2 ^ k * r) * Nat.clog 2 (2 ^ k * r) := Nat.mul_le_mul h1 hclog
    omega
  have hreal : ((2 ^ k : ℕ) : ℝ) * (k : ℝ) ≤
      (dataPlaneQubitsReset n (2 ^ k * r) (2 ^ k * r) : ℝ) := by
    exact_mod_cast hnat
  have hpos : (0 : ℝ) < (2 ^ k : ℕ) := by positivity
  nlinarith

/-- **Disproof of asymptotic `O(R)` scaling for Data Plane qubits with mid-circuit reset**
(Formalization note on Section 6.1, `main.tex:404`): under `ℓ = P = R * r` (`r ≥ 1`),
`dataPlaneQubitsReset n (R * r) (R * r)` is NOT `O(R)`. -/
theorem dataPlaneQubitsReset_not_isBigO_routers (n r : ℕ) (hr : 1 ≤ r) :
    ¬ (fun R : ℕ ↦ (dataPlaneQubitsReset n (R * r) (R * r) : ℝ)) =O[atTop]
        fun R : ℕ ↦ (R : ℝ) := by
  intro hO
  rw [Asymptotics.isBigO_iff] at hO
  obtain ⟨C, hEv⟩ := hO
  rw [Filter.eventually_atTop] at hEv
  obtain ⟨R₀, hR₀⟩ := hEv
  let k : ℕ := max (⌈max C 0⌉₊ + 1) R₀
  have hpow_ge : R₀ ≤ 2 ^ k := by
    have hk_ge : R₀ ≤ k := le_max_right _ _
    exact hk_ge.trans (Nat.lt_two_pow_self.le)
  have hbound := hR₀ (2 ^ k) hpow_ge
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)] at hbound
  have hk_gt : C < (k : ℝ) := by
    have h1 : max C 0 ≤ (⌈max C 0⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : C ≤ max C 0 := le_max_left _ _
    have h3 : (⌈max C 0⌉₊ + 1 : ℕ) ≤ k := le_max_left _ _
    have h3' : ((⌈max C 0⌉₊ : ℝ) + 1) ≤ (k : ℝ) := by exact_mod_cast h3
    linarith
  have hclog : k ≤ Nat.clog 2 (2 ^ k * r) := by
    calc
      k = Nat.clog 2 (2 ^ k) := (Nat.clog_pow 2 k (by norm_num)).symm
      _ ≤ Nat.clog 2 (2 ^ k * r) := Nat.clog_mono_right 2 (Nat.le_mul_of_pos_right _ hr)
  have hnat : 2 ^ k * k ≤ dataPlaneQubitsReset n (2 ^ k * r) (2 ^ k * r) := by
    rw [dataPlaneQubitsReset_paperRegime_eq]
    have h1 : 2 ^ k ≤ 1 + 2 ^ k * r := by
      have : 2 ^ k ≤ 2 ^ k * r := Nat.le_mul_of_pos_right _ hr
      omega
    have h2 : 2 ^ k * k ≤ (1 + 2 ^ k * r) * Nat.clog 2 (2 ^ k * r) := Nat.mul_le_mul h1 hclog
    omega
  have hreal : ((2 ^ k : ℕ) : ℝ) * (k : ℝ) ≤
      (dataPlaneQubitsReset n (2 ^ k * r) (2 ^ k * r) : ℝ) := by
    exact_mod_cast hnat
  have hpos : (0 : ℝ) < (2 ^ k : ℕ) := by positivity
  nlinarith

/-- **Disproof of asymptotic `O(R)` scaling for Data Plane qubits without mid-circuit reset**
(Formalization note on Section 6.1, `main.tex:404`): under `ℓ = P = R * r`, `k = R`, `G = 5`
(`r ≥ 1`), `dataPlaneQubits n (R * r) (R * r) R 5` is NOT `O(R)`. -/
theorem dataPlaneQubits_not_isBigO_routers (n r : ℕ) (hr : 1 ≤ r) :
    ¬ (fun R : ℕ ↦ (dataPlaneQubits n (R * r) (R * r) R 5 : ℝ)) =O[atTop]
        fun R : ℕ ↦ (R : ℝ) := by
  intro hO
  apply dataPlaneQubitsReset_not_isBigO_routers n r hr
  have hle : (fun R : ℕ ↦ (dataPlaneQubitsReset n (R * r) (R * r) : ℝ)) =O[atTop]
      fun R : ℕ ↦ (dataPlaneQubits n (R * r) (R * r) R 5 : ℝ) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨1, Filter.eventually_atTop.mpr ⟨1, fun R hR => ?_⟩⟩
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _), one_mul]
    exact_mod_cast dataPlaneQubitsReset_le n (R * r) (R * r) R 5 hR
  exact hle.trans hO

/-- **Sharp asymptotic repair for Section 6.1 (`main.tex:404`) with mid-circuit reset**:
under `ℓ = P = R * r` (`r ≥ 1`), `dataPlaneQubitsReset n (R * r) (R * r) = Θ(R log R)` as
`R → ∞`. -/
theorem dataPlaneQubitsReset_isTheta_mul_log_routers (n r : ℕ) (hr : 1 ≤ r) :
    (fun R : ℕ ↦ (dataPlaneQubitsReset n (R * r) (R * r) : ℝ)) =Θ[atTop]
      fun R : ℕ ↦ (R : ℝ) * Real.log (R : ℝ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hrpos : (0 : ℝ) < r := by exact_mod_cast hr
  constructor
  · rw [Asymptotics.isBigO_iff]
    set B : ℝ :=
      ((1 + r : ℕ) : ℝ) * ((1 + Real.log (r : ℝ) / Real.log 2) / Real.log 2 + 1 / Real.log 2) +
        ((1 + r : ℕ) : ℝ) * (Nat.clog 2 n : ℝ) / Real.log 2 + 4 * (r : ℝ) / Real.log 2
    refine ⟨B, Filter.eventually_atTop.mpr ⟨2, fun R hR => ?_⟩⟩
    have hR1 : 1 ≤ R := by omega
    have hRpos : (0 : ℝ) < R := by exact_mod_cast hR1
    have hRr2 : 2 ≤ R * r := by
      have : R ≤ R * r := Nat.le_mul_of_pos_right R hr
      omega
    have hlogR : Real.log 2 ≤ Real.log (R : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hR)
    have hone_le : 1 ≤ Real.log (R : ℝ) / Real.log 2 := (one_le_div hlog2).mpr hlogR
    have hclog := (clog_two_real_bounds hRr2).2
    have hlog_mul : Real.log ((R * r : ℕ) : ℝ) = Real.log (R : ℝ) + Real.log (r : ℝ) := by
      rw [Nat.cast_mul, Real.log_mul hRpos.ne' hrpos.ne']
    have hlogr_nn : 0 ≤ Real.log (r : ℝ) := Real.log_nonneg (by exact_mod_cast hr)
    have hclog_le : (Nat.clog 2 (R * r) : ℝ) ≤
        ((1 + Real.log (r : ℝ) / Real.log 2) / Real.log 2 + 1 / Real.log 2) * Real.log (R : ℝ) := by
      rw [hlog_mul] at hclog
      have hlogr_le : Real.log (r : ℝ) ≤ (Real.log (r : ℝ) / Real.log 2) * Real.log (R : ℝ) := by
        have := mul_le_mul_of_nonneg_left hone_le hlogr_nn
        linarith [show Real.log (r : ℝ) * (Real.log (R : ℝ) / Real.log 2) =
          (Real.log (r : ℝ) / Real.log 2) * Real.log (R : ℝ) by ring]
      have h1 : Real.log (R : ℝ) + Real.log (r : ℝ) ≤
          (1 + Real.log (r : ℝ) / Real.log 2) * Real.log (R : ℝ) := by
        linarith
      have h2 : (Real.log (R : ℝ) + Real.log (r : ℝ)) / Real.log 2 ≤
          ((1 + Real.log (r : ℝ) / Real.log 2) / Real.log 2) * Real.log (R : ℝ) := by
        rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right h1 hlog2.le
      have h3 : (1 : ℝ) ≤ (1 / Real.log 2) * Real.log (R : ℝ) := by
        linarith [show (1 / Real.log 2) * Real.log (R : ℝ) = Real.log (R : ℝ) / Real.log 2 by ring]
      linarith
    have h1Rr : (1 + (R * r : ℕ) : ℝ) ≤ ((1 + r : ℕ) : ℝ) * (R : ℝ) := by
      have hnat : 1 + R * r ≤ (1 + r) * R := by
        have : 1 + R * r ≤ R + r * R := by nlinarith
        linarith
      exact_mod_cast hnat
    have hlogR_nn : 0 ≤ Real.log (R : ℝ) := by linarith
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity),
      dataPlaneQubitsReset_paperRegime_eq]
    push_cast
    have ht1 : (1 + (R : ℝ) * (r : ℝ)) * (Nat.clog 2 n : ℝ) ≤
        ((1 + r : ℕ) : ℝ) * (Nat.clog 2 n : ℝ) / Real.log 2 * ((R : ℝ) * Real.log (R : ℝ)) := by
      have ha : (1 + (R : ℝ) * (r : ℝ)) * (Nat.clog 2 n : ℝ) ≤
          (((1 + r : ℕ) : ℝ) * (R : ℝ)) * (Nat.clog 2 n : ℝ) :=
        mul_le_mul_of_nonneg_right (by simpa [Nat.cast_mul] using h1Rr) (Nat.cast_nonneg _)
      have hb : (((1 + r : ℕ) : ℝ) * (Nat.clog 2 n : ℝ) * (R : ℝ)) * 1 ≤
          (((1 + r : ℕ) : ℝ) * (Nat.clog 2 n : ℝ) * (R : ℝ)) * (Real.log (R : ℝ) / Real.log 2) :=
        mul_le_mul_of_nonneg_left hone_le (by positivity)
      have heq : (((1 + r : ℕ) : ℝ) * (Nat.clog 2 n : ℝ) * (R : ℝ)) *
            (Real.log (R : ℝ) / Real.log 2) =
          ((1 + r : ℕ) : ℝ) * (Nat.clog 2 n : ℝ) / Real.log 2 * ((R : ℝ) * Real.log (R : ℝ)) := by
        ring
      linarith
    have ht2 : (1 + (R : ℝ) * (r : ℝ)) * (Nat.clog 2 (R * r) : ℝ) ≤
        ((1 + r : ℕ) : ℝ) * ((1 + Real.log (r : ℝ) / Real.log 2) / Real.log 2 + 1 / Real.log 2) *
          ((R : ℝ) * Real.log (R : ℝ)) := by
      have ha : (1 + (R : ℝ) * (r : ℝ)) * (Nat.clog 2 (R * r) : ℝ) ≤
          (((1 + r : ℕ) : ℝ) * (R : ℝ)) *
            (((1 + Real.log (r : ℝ) / Real.log 2) / Real.log 2 + 1 / Real.log 2) *
              Real.log (R : ℝ)) :=
        mul_le_mul (by simpa [Nat.cast_mul] using h1Rr) hclog_le (Nat.cast_nonneg _) (by positivity)
      linarith
    have ht3 : 4 * ((R : ℝ) * (r : ℝ)) ≤
        4 * (r : ℝ) / Real.log 2 * ((R : ℝ) * Real.log (R : ℝ)) := by
      have hb : (4 * (r : ℝ) * (R : ℝ)) * 1 ≤
          (4 * (r : ℝ) * (R : ℝ)) * (Real.log (R : ℝ) / Real.log 2) :=
        mul_le_mul_of_nonneg_left hone_le (by positivity)
      have heq : (4 * (r : ℝ) * (R : ℝ)) * (Real.log (R : ℝ) / Real.log 2) =
          4 * (r : ℝ) / Real.log 2 * ((R : ℝ) * Real.log (R : ℝ)) := by ring
      linarith
    dsimp only [B]
    linarith
  · rw [Asymptotics.isBigO_iff]
    refine ⟨Real.log 2, Filter.eventually_atTop.mpr ⟨2, fun R hR => ?_⟩⟩
    have hlogR : 0 ≤ Real.log (R : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ R))
    have hclog_R : Real.log (R : ℝ) / Real.log 2 ≤ (Nat.clog 2 R : ℝ) :=
      (clog_two_real_bounds hR).1
    have hclog_le : Nat.clog 2 R ≤ Nat.clog 2 (R * r) :=
      Nat.clog_mono_right 2 (Nat.le_mul_of_pos_right R hr)
    have hnat : R * Nat.clog 2 R ≤ dataPlaneQubitsReset n (R * r) (R * r) := by
      rw [dataPlaneQubitsReset_paperRegime_eq]
      have h1 : R ≤ 1 + R * r := by
        have : R ≤ R * r := Nat.le_mul_of_pos_right R hr
        omega
      have h2 : R * Nat.clog 2 R ≤ (1 + R * r) * Nat.clog 2 (R * r) := Nat.mul_le_mul h1 hclog_le
      omega
    have hreal : (R : ℝ) * (Nat.clog 2 R : ℝ) ≤
        (dataPlaneQubitsReset n (R * r) (R * r) : ℝ) := by
      exact_mod_cast hnat
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Nat.cast_nonneg _)]
    have hmul : Real.log (R : ℝ) ≤ Real.log 2 * (Nat.clog 2 R : ℝ) := by
      rw [mul_comm]
      exact (div_le_iff₀ hlog2).mp hclog_R
    have hRnn : (0 : ℝ) ≤ R := Nat.cast_nonneg R
    nlinarith

/-- **Sharp asymptotic repair for Section 6.1 (`main.tex:404`) without mid-circuit reset**:
under `ℓ = P = R * r`, `k = R`, `G = 5` (`r ≥ 1`),
`dataPlaneQubits n (R * r) (R * r) R 5 = Θ(R log R)` as `R → ∞`. -/
theorem dataPlaneQubits_isTheta_mul_log_routers (n r : ℕ) (hr : 1 ≤ r) :
    (fun R : ℕ ↦ (dataPlaneQubits n (R * r) (R * r) R 5 : ℝ)) =Θ[atTop]
      fun R : ℕ ↦ (R : ℝ) * Real.log (R : ℝ) := by
  have hreset := dataPlaneQubitsReset_isTheta_mul_log_routers n r hr
  have hle_const : (fun R : ℕ ↦ (dataPlaneQubits n (R * r) (R * r) R 5 : ℝ)) =O[atTop]
      fun R : ℕ ↦ (dataPlaneQubitsReset n (R * r) (R * r) : ℝ) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨12, Filter.eventually_atTop.mpr ⟨1, fun R hR => ?_⟩⟩
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
    have hnat : dataPlaneQubits n (R * r) (R * r) R 5 ≤
        12 * dataPlaneQubitsReset n (R * r) (R * r) := by
      rw [dataPlaneQubits_paperRegime_eq n R r hR, dataPlaneQubitsReset_paperRegime_eq]
      have h1 : R * r + 11 * R - 5 ≤ 12 * (1 + R * r) := by
        have : R ≤ R * r := Nat.le_mul_of_pos_right R hr
        omega
      have h2 : (R * r + 11 * R - 5) * Nat.clog 2 (R * r) ≤
          12 * ((1 + R * r) * Nat.clog 2 (R * r)) := by
        calc
          (R * r + 11 * R - 5) * Nat.clog 2 (R * r)
              ≤ (12 * (1 + R * r)) * Nat.clog 2 (R * r) := Nat.mul_le_mul_right _ h1
          _ = 12 * ((1 + R * r) * Nat.clog 2 (R * r)) := by ring
      omega
    exact_mod_cast hnat
  have hge_const : (fun R : ℕ ↦ (dataPlaneQubitsReset n (R * r) (R * r) : ℝ)) =O[atTop]
      fun R : ℕ ↦ (dataPlaneQubits n (R * r) (R * r) R 5 : ℝ) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨1, Filter.eventually_atTop.mpr ⟨1, fun R hR => ?_⟩⟩
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _), one_mul]
    exact_mod_cast dataPlaneQubitsReset_le n (R * r) (R * r) R 5 hR
  exact ⟨hle_const.trans hreset.1, hreset.2.trans hge_const⟩

/-! ### Section 6.2: Control Plane Qubit Formulas and Linear Edge Scaling -/

/-- Section 6.2 (`main.tex:407`) integer qubit count for Control Plane verification without
mid-circuit reset gates: `⌈log₂ r⌉ + e * ((r - 1) * d) + g`, where `r` is the number of routers,
`e` the number of edges, `d` the network diameter, and `g` the number of Grover iterates. -/
def controlPlaneQubits (r e d g : ℕ) : ℕ :=
  Nat.clog 2 r + e * ((r - 1) * d) + g

/-- Section 6.2 (`main.tex:407`) integer qubit count for Control Plane verification with
mid-circuit reset gates: `⌈log₂ r⌉ + e + r`. -/
def controlPlaneQubitsReset (r e : ℕ) : ℕ :=
  Nat.clog 2 r + e + r

/-- **Closed form in the Section 6.2 plotting regime** (`main.tex:409`):
with `d = r - 1` and `g = r`, `controlPlaneQubits` is an exact affine-linear function of `e`
with slope `(r - 1) ^ 2`. -/
theorem controlPlaneQubits_paperRegime_eq (r e : ℕ) :
    controlPlaneQubits r e (r - 1) r = (r - 1) ^ 2 * e + (Nat.clog 2 r + r) := by
  unfold controlPlaneQubits
  ring

/-- **Linear scaling in the number of edges `e`** (Section 6.2, `main.tex:409`):
for any fixed `r ≥ 2`, `controlPlaneQubits r e (r - 1) r = Θ(e)` as `e → ∞`. -/
theorem controlPlaneQubits_isTheta_edges (r : ℕ) (hr : 2 ≤ r) :
    (fun e : ℕ ↦ (controlPlaneQubits r e (r - 1) r : ℝ)) =Θ[atTop] fun e : ℕ ↦ (e : ℝ) := by
  have hr1 : 1 ≤ (r - 1) ^ 2 := by
    have : 1 ≤ r - 1 := by omega
    nlinarith
  constructor
  · rw [Asymptotics.isBigO_iff]
    refine ⟨((r - 1) ^ 2 + Nat.clog 2 r + r : ℕ), Filter.eventually_atTop.mpr ⟨1, fun e he => ?_⟩⟩
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _),
      controlPlaneQubits_paperRegime_eq]
    have hnat : (r - 1) ^ 2 * e + (Nat.clog 2 r + r) ≤
        ((r - 1) ^ 2 + Nat.clog 2 r + r) * e := by
      have : Nat.clog 2 r + r ≤ (Nat.clog 2 r + r) * e := Nat.le_mul_of_pos_right _ he
      nlinarith
    exact_mod_cast hnat
  · rw [Asymptotics.isBigO_iff]
    refine ⟨1, Filter.eventually_atTop.mpr ⟨0, fun e _ => ?_⟩⟩
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _), one_mul,
      controlPlaneQubits_paperRegime_eq]
    have hnat : e ≤ (r - 1) ^ 2 * e + (Nat.clog 2 r + r) := by
      have : e ≤ (r - 1) ^ 2 * e := Nat.le_mul_of_pos_left e hr1
      omega
    exact_mod_cast hnat

/-- **Linear scaling in `e` with mid-circuit reset** (Section 6.2, `main.tex:409`):
for any fixed `r`, `controlPlaneQubitsReset r e = Θ(e)` as `e → ∞`. -/
theorem controlPlaneQubitsReset_isTheta_edges (r : ℕ) :
    (fun e : ℕ ↦ (controlPlaneQubitsReset r e : ℝ)) =Θ[atTop] fun e : ℕ ↦ (e : ℝ) := by
  constructor
  · rw [Asymptotics.isBigO_iff]
    refine ⟨(1 + Nat.clog 2 r + r : ℕ), Filter.eventually_atTop.mpr ⟨1, fun e he => ?_⟩⟩
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
    have hnat : controlPlaneQubitsReset r e ≤ (1 + Nat.clog 2 r + r) * e := by
      unfold controlPlaneQubitsReset
      have : Nat.clog 2 r + r ≤ (Nat.clog 2 r + r) * e := Nat.le_mul_of_pos_right _ he
      nlinarith
    exact_mod_cast hnat
  · rw [Asymptotics.isBigO_iff]
    refine ⟨1, Filter.eventually_atTop.mpr ⟨0, fun e _ => ?_⟩⟩
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _), one_mul]
    have hnat : e ≤ controlPlaneQubitsReset r e := by
      unfold controlPlaneQubitsReset
      omega
    exact_mod_cast hnat

/-- **Exact reset savings in the Section 6.2 plotting regime** (`main.tex:407, 409`):
for `r ≥ 2`, `d = r - 1`, `g = r`, mid-circuit reset saves `e * (r * (r - 2))` qubits. -/
theorem controlPlaneQubits_paperRegime_sub_reset (r e : ℕ) (hr : 2 ≤ r) :
    controlPlaneQubits r e (r - 1) r = controlPlaneQubitsReset r e + e * (r * (r - 2)) := by
  unfold controlPlaneQubits controlPlaneQubitsReset
  have hsq : (r - 1) * (r - 1) = 1 + r * (r - 2) := by
    zify [show 1 ≤ r by omega, hr]
    ring
  rw [hsq, mul_add]
  ring

/-- **Exact characterization of when control plane mid-circuit reset reduces qubits**
(`main.tex:407`): `controlPlaneQubitsReset r e ≤ controlPlaneQubits r e d g` iff
`e + r ≤ e * ((r - 1) * d) + g`. -/
theorem controlPlaneQubitsReset_le_iff (r e d g : ℕ) :
    controlPlaneQubitsReset r e ≤ controlPlaneQubits r e d g ↔
      e + r ≤ e * ((r - 1) * d) + g := by
  unfold controlPlaneQubitsReset controlPlaneQubits
  omega

/-- **Formalization note on Section 6.2 reset reduction** (`main.tex:407`):
without parameter conditions such as `d = r - 1, g = r` (with `r ≥ 2`), the unguarded reset
formula `⌈log₂ r⌉ + e + r` can strictly exceed `⌈log₂ r⌉ + e((r - 1)d) + g`, e.g. at
`r = 2, e = 1, d = 1, g = 1` where `3 < 4`. -/
theorem controlPlaneQubitsReset_gt_counterexample :
    controlPlaneQubits 2 1 1 1 = 3 ∧
      controlPlaneQubitsReset 2 1 = 4 ∧
      controlPlaneQubits 2 1 1 1 < controlPlaneQubitsReset 2 1 := by
  unfold controlPlaneQubits controlPlaneQubitsReset
  have h2 : Nat.clog 2 2 = 1 := by
    simpa using Nat.clog_pow 2 1 (by norm_num)
  omega

end Papers.arxiv_2410_17184
