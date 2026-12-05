module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianya Li, Yongpeng Wu, Junyuan Gao, Wenjun
   Zhang, Xiang-Gen Xia, Derrick Wing Kwan Ng, Chengshan Xiao, "Asynchronous MIMO-OFDM Massive
   Unsourced Random Access with Codeword Collisions", arXiv:2405.11883 (v1),
   https://arxiv.org/abs/2405.11883. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_11883.EncodingScheme
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.FinCases

/-!
# Complexity Analysis, Performance Metrics, and Table 1 Configurations

Formalization of Sections 5.3 and 6 of Tianya Li et al., "Asynchronous MIMO-OFDM Massive Unsourced
Random Access with Codeword Collisions" (`arXiv:2405.11883v1`), using standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence (`main.tex`)

* Sec. 5.3 (`ll. 498–505`, excluding `\mathbb{E}[C_{\mathrm{tree}}]` at `l. 503`):
  `alg1Line5Mults`, `alg1Line6Mults`, `alg1Line8Mults`, `alg1Line9Mults`, `alg1Line10Mults`,
  `alg1EpsilonMults`, `alg1GammaSingleMults`, `alg1GammaAllMults`, `alg1LambdaMults`,
  `alg1TotalMults`, `flatLmmseMults`, `fsfGbCr2Mults`, `flatGbCr2Mults`, `sgampComplexityRef`,
  and `Asymptotics.IsBigO` / `Asymptotics.IsLittleO` scaling theorems.
* Sec. 6 (`ll. 507–548`):
  `nmseDb`, `toEstError`, `cfoEstError`, `missedDetectionRate`, `falseAlarmRate`,
  `expectedFalseAlarmRate`, `bler`, `systemSnrDb`, `ebNo`, Table 1 parameter checks
  (`table1_flat_totalChannelUses`, `table1_fsf_totalChannelUses`, `table1_fsf_typo_ne`),
  and Scheme 1 and Scheme 2 `TreeCodeParams` witnesses.

## Source notes

* `main.tex:538` prints `L_{tot} = 6874` for `L_p = 1024, T_p = 4, L_c = 2688`,
  whereas `idmaTotalChannelUses 1024 4 2688 = 6784` (`table1_fsf_typo_ne`).
-/

public section

namespace Papers.arxiv_2405_11883

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Matrix Matrix.Norms.Frobenius Topology

/-! ### Section 1: Computational Complexity Operation Counts and Asymptotics (Sec. 5.3) -/

section ComplexityAnalysis

/-- Complex multiplications in Alg. 1 line 5 (`equ-12`–`equ-13`) via sum-minus-self. -/
def alg1Line5Mults (N L S M : ℕ) : ℕ := 4 * (N * L * S * M) + N * L * S
theorem alg1Line5Mults_def (N L S M : ℕ) :
    alg1Line5Mults N L S M = 4 * (N * L * S * M) + N * L * S := by rfl

/-- Complex multiplications in Alg. 1 line 6 (`equ-15`–`equ-16`) per iteration. -/
def alg1Line6Mults (N L S M : ℕ) : ℕ := 2 * (N * L * S * M) + 2 * (N * L * M)
theorem alg1Line6Mults_def (N L S M : ℕ) :
    alg1Line6Mults N L S M = 2 * (N * L * S * M) + 2 * (N * L * M) := by rfl

/-- Complex multiplications in Alg. 1 line 8 (`equ-21`–`equ-22`) per iteration. -/
def alg1Line8Mults (N L S M : ℕ) : ℕ := 4 * (N * L * S * M)
theorem alg1Line8Mults_def (N L S M : ℕ) :
    alg1Line8Mults N L S M = 4 * (N * L * S * M) := by rfl

/-- Complex multiplications in Alg. 1 line 9 (`equ-23`–`equ-24`) per iteration. -/
def alg1Line9Mults (N L S M : ℕ) : ℕ := 2 * (N * L * S * M)
theorem alg1Line9Mults_def (N L S M : ℕ) :
    alg1Line9Mults N L S M = 2 * (N * L * S * M) := by rfl

/-- Complex multiplications in Alg. 1 line 10 (`equ-26`–`equ-27`, `O(S * M)`). -/
def alg1Line10Mults (S M : ℕ) : ℕ := 5 * (S * M)
theorem alg1Line10Mults_def (S M : ℕ) : alg1Line10Mults S M = 5 * (S * M) := by rfl

/-- Complex multiplications for updating `ε̂` in `equ-20` (`O(N * L)`). -/
def alg1EpsilonMults (N L : ℕ) : ℕ := N * L + 2
theorem alg1EpsilonMults_def (N L : ℕ) : alg1EpsilonMults N L = N * L + 2 := by rfl

/-- Complex multiplications for updating a single `γ̂_n` in `equ-18` (`O(M)`). -/
def alg1GammaSingleMults (M : ℕ) : ℕ := M + 1
theorem alg1GammaSingleMults_def (M : ℕ) : alg1GammaSingleMults M = M + 1 := by rfl

/-- Complex multiplications for updating all `N * L` precision parameters `γ̂_n`. -/
def alg1GammaAllMults (N L M : ℕ) : ℕ := N * L * alg1GammaSingleMults M
theorem alg1GammaAllMults_def (N L M : ℕ) :
    alg1GammaAllMults N L M = N * L * alg1GammaSingleMults M := by rfl

/-- Complex multiplications for updating `λ̂` in `equ-29` (`O(S * M)`). -/
def alg1LambdaMults (S M : ℕ) : ℕ := 2 * (S * M) + 1
theorem alg1LambdaMults_def (S M : ℕ) : alg1LambdaMults S M = 2 * (S * M) + 1 := by rfl

/-- Total per-iteration complex multiplications of JADCE-MP-SBL (Alg. 1). -/
def alg1TotalMults (N L S M : ℕ) : ℕ :=
  alg1Line5Mults N L S M + alg1Line6Mults N L S M + alg1Line8Mults N L S M +
    alg1Line9Mults N L S M + alg1Line10Mults S M + alg1GammaAllMults N L M +
    alg1EpsilonMults N L + alg1LambdaMults S M
theorem alg1TotalMults_def (N L S M : ℕ) :
    alg1TotalMults N L S M =
      alg1Line5Mults N L S M + alg1Line6Mults N L S M + alg1Line8Mults N L S M +
        alg1Line9Mults N L S M + alg1Line10Mults S M + alg1GammaAllMults N L M +
        alg1EpsilonMults N L + alg1LambdaMults S M := by rfl

/-- Flat-fading ESOP LMMSE channel estimation complexity (`N * M`, `main.tex:499`). -/
def flatLmmseMults (N M : ℕ) : ℕ := N * M
theorem flatLmmseMults_def (N M : ℕ) : flatLmmseMults N M = N * M := by rfl

/-- FSF-channel GB-CR² complexity (`M * N * Q`, `main.tex:505`). -/
def fsfGbCr2Mults (M N Q : ℕ) : ℕ := M * N * Q
theorem fsfGbCr2Mults_def (M N Q : ℕ) : fsfGbCr2Mults M N Q = M * N * Q := by rfl

/-- Flat-fading GB-CR² complexity (`M * N * D * Q`, `main.tex:505`). -/
def flatGbCr2Mults (M N D Q : ℕ) : ℕ := M * N * D * Q
theorem flatGbCr2Mults_def (M N D Q : ℕ) : flatGbCr2Mults M N D Q = M * N * D * Q := by rfl

/-- S-GAMP reference complexity (`M² * N * D² * Q²`, `main.tex:505`). -/
def sgampComplexityRef (M N D Q : ℕ) : ℕ := M ^ 2 * N * D ^ 2 * Q ^ 2
theorem sgampComplexityRef_def (M N D Q : ℕ) :
    sgampComplexityRef M N D Q = M ^ 2 * N * D ^ 2 * Q ^ 2 := by rfl

/-- Exact algebraic bound: when `1 ≤ N, L, S, M`, `alg1TotalMults ≤ 28 * (N * L * S * M)`. -/
theorem alg1TotalMults_le {N L S M : ℕ} (hN : 1 ≤ N) (hL : 1 ≤ L) (hS : 1 ≤ S) (hM : 1 ≤ M) :
    alg1TotalMults N L S M ≤ 28 * (N * L * S * M) := by
  have h1 : 1 ≤ N * L * S * M := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hN hL) hS) hM
  have hNLS : N * L * S ≤ N * L * S * M := Nat.le_mul_of_pos_right _ hM
  have hNLM : N * L * M ≤ N * L * S * M := by
    calc N * L * M ≤ (N * L * M) * S := Nat.le_mul_of_pos_right _ hS
      _ = N * L * S * M := by ring
  have hNL : N * L ≤ N * L * S * M := (Nat.le_mul_of_pos_right (N * L) hS).trans hNLS
  have hSM : S * M ≤ N * L * S * M := by
    calc S * M ≤ (N * L) * (S * M) := Nat.le_mul_of_pos_left _ (Nat.mul_pos hN hL)
      _ = N * L * S * M := by ring
  have hgam : N * L * (M + 1) = N * L * M + N * L := by ring
  simp only [alg1TotalMults_def, alg1Line5Mults_def, alg1Line6Mults_def, alg1Line8Mults_def,
    alg1Line9Mults_def, alg1Line10Mults_def, alg1GammaAllMults_def, alg1GammaSingleMults_def,
    alg1EpsilonMults_def, alg1LambdaMults_def, hgam]
  linarith

/-- Alg. 1 lines 5–9 complexity is `O(N * L * S * M)` along `Filter.atTop`. -/
theorem isBigO_alg1Lines5to9Mults :
    (fun p : ℕ × ℕ × ℕ × ℕ ↦ ((alg1Line5Mults p.1 p.2.1 p.2.2.1 p.2.2.2 +
      alg1Line6Mults p.1 p.2.1 p.2.2.1 p.2.2.2 + alg1Line8Mults p.1 p.2.1 p.2.2.1 p.2.2.2 +
      alg1Line9Mults p.1 p.2.1 p.2.2.1 p.2.2.2 : ℕ) : ℝ)) =O[atTop]
      fun p : ℕ × ℕ × ℕ × ℕ ↦ ((p.1 * p.2.1 * p.2.2.1 * p.2.2.2 : ℕ) : ℝ) := by
  refine Asymptotics.isBigO_iff.mpr ⟨28, ?_⟩
  filter_upwards [eventually_ge_atTop (1, 1, 1, 1)] with p hp
  have hle : alg1Line5Mults p.1 p.2.1 p.2.2.1 p.2.2.2 +
      alg1Line6Mults p.1 p.2.1 p.2.2.1 p.2.2.2 + alg1Line8Mults p.1 p.2.1 p.2.2.1 p.2.2.2 +
      alg1Line9Mults p.1 p.2.1 p.2.2.1 p.2.2.2 ≤ 28 * (p.1 * p.2.1 * p.2.2.1 * p.2.2.2) := by
    have h1 := alg1TotalMults_le hp.1 hp.2.1 hp.2.2.1 hp.2.2.2
    rw [alg1TotalMults_def] at h1
    omega
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  exact_mod_cast hle

/-- Alg. 1 line 10 complexity is `O(S * M)` along `Filter.atTop`. -/
theorem isBigO_alg1Line10Mults :
    (fun p : ℕ × ℕ ↦ (alg1Line10Mults p.1 p.2 : ℝ)) =O[atTop]
      fun p : ℕ × ℕ ↦ ((p.1 * p.2 : ℕ) : ℝ) := by
  refine Asymptotics.isBigO_iff.mpr ⟨5, Filter.Eventually.of_forall fun p ↦ ?_⟩
  simp [alg1Line10Mults_def, Nat.cast_mul]

/-- Hyperparameter `ε̂` update complexity is `O(N * L)` along `Filter.atTop`. -/
theorem isBigO_alg1EpsilonMults :
    (fun p : ℕ × ℕ ↦ (alg1EpsilonMults p.1 p.2 : ℝ)) =O[atTop]
      fun p : ℕ × ℕ ↦ ((p.1 * p.2 : ℕ) : ℝ) := by
  refine Asymptotics.isBigO_iff.mpr ⟨3, ?_⟩
  filter_upwards [eventually_ge_atTop (1, 1)] with p hp
  have h1 : (1 : ℝ) ≤ (p.1 : ℝ) * p.2 := by
    exact_mod_cast Nat.mul_pos (lt_of_lt_of_le Nat.zero_lt_one hp.1)
      (lt_of_lt_of_le Nat.zero_lt_one hp.2)
  rw [alg1EpsilonMults_def, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity)]
  push_cast
  linarith

/-- Single-row `γ̂_n` update complexity is `O(M)` along `Filter.atTop`. -/
theorem isBigO_alg1GammaSingleMults :
    (fun M : ℕ ↦ (alg1GammaSingleMults M : ℝ)) =O[atTop] fun M : ℕ ↦ (M : ℝ) := by
  refine Asymptotics.isBigO_iff.mpr ⟨2, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with M hM
  have h1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  rw [alg1GammaSingleMults_def, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity)]
  push_cast
  linarith

/-- Hyperparameter `λ̂` update complexity is `O(S * M)` along `Filter.atTop`. -/
theorem isBigO_alg1LambdaMults :
    (fun p : ℕ × ℕ ↦ (alg1LambdaMults p.1 p.2 : ℝ)) =O[atTop]
      fun p : ℕ × ℕ ↦ ((p.1 * p.2 : ℕ) : ℝ) := by
  refine Asymptotics.isBigO_iff.mpr ⟨3, ?_⟩
  filter_upwards [eventually_ge_atTop (1, 1)] with p hp
  have h1 : (1 : ℝ) ≤ (p.1 : ℝ) * p.2 := by
    exact_mod_cast Nat.mul_pos (lt_of_lt_of_le Nat.zero_lt_one hp.1)
      (lt_of_lt_of_le Nat.zero_lt_one hp.2)
  rw [alg1LambdaMults_def, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity)]
  push_cast
  linarith

/-- Total per-iteration Alg. 1 complexity is `O(N * L * S * M)` along `Filter.atTop`. -/
theorem isBigO_alg1TotalMults :
    (fun p : ℕ × ℕ × ℕ × ℕ ↦ (alg1TotalMults p.1 p.2.1 p.2.2.1 p.2.2.2 : ℝ)) =O[atTop]
      fun p : ℕ × ℕ × ℕ × ℕ ↦ ((p.1 * p.2.1 * p.2.2.1 * p.2.2.2 : ℕ) : ℝ) := by
  refine Asymptotics.isBigO_iff.mpr ⟨28, ?_⟩
  filter_upwards [eventually_ge_atTop (1, 1, 1, 1)] with p hp
  have hle := alg1TotalMults_le hp.1 hp.2.1 hp.2.2.1 hp.2.2.2
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  exact_mod_cast hle

/-- Flat-fading ESOP LMMSE complexity is `O(N * M)` along `Filter.atTop`. -/
theorem isBigO_flatLmmseMults :
    (fun p : ℕ × ℕ ↦ (flatLmmseMults p.1 p.2 : ℝ)) =O[atTop]
      fun p : ℕ × ℕ ↦ ((p.1 * p.2 : ℕ) : ℝ) := by
  refine Asymptotics.isBigO_iff.mpr ⟨1, Filter.Eventually.of_forall fun p ↦ ?_⟩
  simp [flatLmmseMults_def]

/-- FSF GB-CR² complexity is `O(M * N * Q)` along `Filter.atTop`. -/
theorem isBigO_fsfGbCr2Mults :
    (fun p : ℕ × ℕ × ℕ ↦ (fsfGbCr2Mults p.1 p.2.1 p.2.2 : ℝ)) =O[atTop]
      fun p : ℕ × ℕ × ℕ ↦ ((p.1 * p.2.1 * p.2.2 : ℕ) : ℝ) := by
  refine Asymptotics.isBigO_iff.mpr ⟨1, Filter.Eventually.of_forall fun p ↦ ?_⟩
  simp [fsfGbCr2Mults_def]

/-- Flat-fading GB-CR² complexity is `O(M * N * D * Q)` along `Filter.atTop`. -/
theorem isBigO_flatGbCr2Mults :
    (fun p : ℕ × ℕ × ℕ × ℕ ↦ (flatGbCr2Mults p.1 p.2.1 p.2.2.1 p.2.2.2 : ℝ)) =O[atTop]
      fun p : ℕ × ℕ × ℕ × ℕ ↦ ((p.1 * p.2.1 * p.2.2.1 * p.2.2.2 : ℕ) : ℝ) := by
  refine Asymptotics.isBigO_iff.mpr ⟨1, Filter.Eventually.of_forall fun p ↦ ?_⟩
  simp [flatGbCr2Mults_def]

/-- FSF GB-CR² complexity is `o(M² * N * D² * Q²)` relative to S-GAMP (`main.tex:505`). -/
theorem isLittleO_fsfGbCr2_sgamp :
    (fun p : ℕ × ℕ × ℕ × ℕ ↦ (fsfGbCr2Mults p.1 p.2.1 p.2.2.2 : ℝ)) =o[atTop]
      fun p : ℕ × ℕ × ℕ × ℕ ↦ (sgampComplexityRef p.1 p.2.1 p.2.2.1 p.2.2.2 : ℝ) := by
  refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
  obtain ⟨K, hK⟩ := exists_nat_gt c⁻¹
  let K' := max K 1
  filter_upwards [eventually_ge_atTop (K', 1, 1, 1)] with p hp
  have hM : (K' : ℝ) ≤ p.1 := by exact_mod_cast hp.1
  have hcM : 1 ≤ c * (p.1 : ℝ) := by
    have hKc : c⁻¹ < K' := lt_of_lt_of_le hK (by exact_mod_cast le_max_left K 1)
    have h1 : 1 < c * (K' : ℝ) := mul_comm (K' : ℝ) c ▸ (inv_lt_iff_one_lt_mul₀ hc).mp hKc
    nlinarith
  have hD : (1 : ℝ) ≤ p.2.2.1 := by exact_mod_cast hp.2.2.1
  have hQ : (1 : ℝ) ≤ p.2.2.2 := by exact_mod_cast hp.2.2.2
  rw [fsfGbCr2Mults_def, sgampComplexityRef_def, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity)]
  push_cast
  have hDQ : 1 ≤ (p.2.2.1 : ℝ) ^ 2 * p.2.2.2 := by nlinarith
  have hbase : 0 ≤ (p.1 : ℝ) * p.2.1 * p.2.2.2 := by positivity
  have hscale : (p.1 : ℝ) * p.2.1 * p.2.2.2 ≤
      (c * (p.1 : ℝ)) * ((p.1 : ℝ) * p.2.1 * p.2.2.2) * ((p.2.2.1 : ℝ) ^ 2 * p.2.2.2) := by
    calc (p.1 : ℝ) * p.2.1 * p.2.2.2 ≤ (c * (p.1 : ℝ)) * ((p.1 : ℝ) * p.2.1 * p.2.2.2) := by
          nlinarith
      _ ≤ (c * (p.1 : ℝ)) * ((p.1 : ℝ) * p.2.1 * p.2.2.2) * ((p.2.2.1 : ℝ) ^ 2 * p.2.2.2) := by
          nlinarith [mul_nonneg (by positivity : 0 ≤ c * (p.1 : ℝ)) hbase]
  linarith

/-- Flat-fading GB-CR² complexity is `o(M² * N * D² * Q²)` relative to S-GAMP (`main.tex:505`). -/
theorem isLittleO_flatGbCr2_sgamp :
    (fun p : ℕ × ℕ × ℕ × ℕ ↦ (flatGbCr2Mults p.1 p.2.1 p.2.2.1 p.2.2.2 : ℝ)) =o[atTop]
      fun p : ℕ × ℕ × ℕ × ℕ ↦ (sgampComplexityRef p.1 p.2.1 p.2.2.1 p.2.2.2 : ℝ) := by
  refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
  obtain ⟨K, hK⟩ := exists_nat_gt c⁻¹
  let K' := max K 1
  filter_upwards [eventually_ge_atTop (K', 1, 1, 1)] with p hp
  have hM : (K' : ℝ) ≤ p.1 := by exact_mod_cast hp.1
  have hcM : 1 ≤ c * (p.1 : ℝ) := by
    have hKc : c⁻¹ < K' := lt_of_lt_of_le hK (by exact_mod_cast le_max_left K 1)
    have h1 : 1 < c * (K' : ℝ) := mul_comm (K' : ℝ) c ▸ (inv_lt_iff_one_lt_mul₀ hc).mp hKc
    nlinarith
  have hD : (1 : ℝ) ≤ p.2.2.1 := by exact_mod_cast hp.2.2.1
  have hQ : (1 : ℝ) ≤ p.2.2.2 := by exact_mod_cast hp.2.2.2
  rw [flatGbCr2Mults_def, sgampComplexityRef_def, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity)]
  push_cast
  have hDQ : 1 ≤ (p.2.2.1 : ℝ) * p.2.2.2 := by nlinarith
  have hbase : 0 ≤ (p.1 : ℝ) * p.2.1 * p.2.2.1 * p.2.2.2 := by positivity
  have hscale : (p.1 : ℝ) * p.2.1 * p.2.2.1 * p.2.2.2 ≤
      (c * (p.1 : ℝ)) * ((p.1 : ℝ) * p.2.1 * p.2.2.1 * p.2.2.2) *
        ((p.2.2.1 : ℝ) * p.2.2.2) := by
    calc (p.1 : ℝ) * p.2.1 * p.2.2.1 * p.2.2.2
          ≤ (c * (p.1 : ℝ)) * ((p.1 : ℝ) * p.2.1 * p.2.2.1 * p.2.2.2) := by nlinarith
      _ ≤ (c * (p.1 : ℝ)) * ((p.1 : ℝ) * p.2.1 * p.2.2.1 * p.2.2.2) *
            ((p.2.2.1 : ℝ) * p.2.2.2) := by
          nlinarith [mul_nonneg (by positivity : 0 ≤ c * (p.1 : ℝ)) hbase]
  linarith

end ComplexityAnalysis

/-! ### Section 2: Performance Metrics, Table 1, and Schemes 1–2 (Sec. 6) -/

section PerformanceMetrics

/-- Normalized mean-square error in dB: `10 * log₁₀(‖X̂ - X‖_F² / ‖X‖_F²)` (`main.tex:508`). -/
def nmseDb {κ : Type*} [Fintype κ] {M : ℕ} (Xhat X : Matrix κ (Fin M) ℂ) : ℝ :=
  10 * Real.logb 10 (‖Xhat - X‖ ^ 2 / ‖X‖ ^ 2)
theorem nmseDb_def {κ : Type*} [Fintype κ] {M : ℕ} (Xhat X : Matrix κ (Fin M) ℂ) :
    nmseDb Xhat X = 10 * Real.logb 10 (‖Xhat - X‖ ^ 2 / ‖X‖ ^ 2) := by rfl

/-- Nonpositivity of `nmseDb` whenever `0 < ‖Xhat - X‖ ≤ ‖X‖` (`X ≠ 0`). -/
theorem nmseDb_nonpos {κ : Type*} [Fintype κ] {M : ℕ} {Xhat X : Matrix κ (Fin M) ℂ}
    (hX : X ≠ 0) (herr : 0 < ‖Xhat - X‖) (hle : ‖Xhat - X‖ ≤ ‖X‖) : nmseDb Xhat X ≤ 0 := by
  have hXn : 0 < ‖X‖ := norm_pos_iff.mpr hX
  have hdiv : ‖Xhat - X‖ ^ 2 / ‖X‖ ^ 2 ≤ 1 := by rw [div_le_one (sq_pos_of_pos hXn)]; nlinarith
  rw [nmseDb_def]
  exact mul_nonpos_of_nonneg_of_nonpos (by norm_num)
    (Real.logb_nonpos (by norm_num) (by positivity) hdiv)

/-- Monotonicity of `nmseDb` in the Frobenius error `‖Xhat - X‖` (`0 < ‖Xhat₁ - X‖`, `X ≠ 0`). -/
theorem nmseDb_mono {κ : Type*} [Fintype κ] {M : ℕ} {Xhat₁ Xhat₂ X : Matrix κ (Fin M) ℂ}
    (hX : X ≠ 0) (herr₁ : 0 < ‖Xhat₁ - X‖) (hle : ‖Xhat₁ - X‖ ≤ ‖Xhat₂ - X‖) :
    nmseDb Xhat₁ X ≤ nmseDb Xhat₂ X := by
  have hXn : 0 < ‖X‖ := norm_pos_iff.mpr hX
  have hpos : 0 < ‖Xhat₁ - X‖ ^ 2 / ‖X‖ ^ 2 := div_pos (sq_pos_of_pos herr₁) (sq_pos_of_pos hXn)
  have hdiv : ‖Xhat₁ - X‖ ^ 2 / ‖X‖ ^ 2 ≤ ‖Xhat₂ - X‖ ^ 2 / ‖X‖ ^ 2 :=
    div_le_div_of_nonneg_right (by nlinarith [norm_nonneg (Xhat₁ - X)]) (sq_nonneg _)
  rw [nmseDb_def, nmseDb_def]
  exact mul_le_mul_of_nonneg_left (Real.logb_le_logb_of_le (by norm_num) hpos hdiv) (by norm_num)

/-- Timing offset estimation error `TEE = (∑ k, |τ̂_k - τ_k|) / K_a` (`main.tex:508`). -/
def toEstError {Ka : ℕ} (τHat τ : Fin Ka → ℝ) : ℝ := (∑ k : Fin Ka, |τHat k - τ k|) / (Ka : ℝ)
theorem toEstError_def {Ka : ℕ} (τHat τ : Fin Ka → ℝ) :
    toEstError τHat τ = (∑ k : Fin Ka, |τHat k - τ k|) / (Ka : ℝ) := by rfl
theorem toEstError_nonneg {Ka : ℕ} (τHat τ : Fin Ka → ℝ) : 0 ≤ toEstError τHat τ :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Nat.cast_nonneg _)
theorem toEstError_self {Ka : ℕ} (τ : Fin Ka → ℝ) : toEstError τ τ = 0 := by simp [toEstError_def]
theorem toEstError_eq_zero_iff {Ka : ℕ} (hKa : 0 < Ka) (τHat τ : Fin Ka → ℝ) :
    toEstError τHat τ = 0 ↔ ∀ k, τHat k = τ k := by
  rw [toEstError_def, div_eq_zero_iff, Nat.cast_eq_zero]
  simp only [hKa.ne', or_false]
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ abs_nonneg _)]
  simp [sub_eq_zero]

/-- CFO estimation error `FEE = (∑ k, |ε̂_k - ε_k|) / K_a` (`main.tex:508`). -/
def cfoEstError {Ka : ℕ} (εHat ε : Fin Ka → ℝ) : ℝ := (∑ k : Fin Ka, |εHat k - ε k|) / (Ka : ℝ)
theorem cfoEstError_def {Ka : ℕ} (εHat ε : Fin Ka → ℝ) :
    cfoEstError εHat ε = (∑ k : Fin Ka, |εHat k - ε k|) / (Ka : ℝ) := by rfl
theorem cfoEstError_nonneg {Ka : ℕ} (εHat ε : Fin Ka → ℝ) : 0 ≤ cfoEstError εHat ε :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Nat.cast_nonneg _)
theorem cfoEstError_self {Ka : ℕ} (ε : Fin Ka → ℝ) : cfoEstError ε ε = 0 := by
  simp [cfoEstError_def]
theorem cfoEstError_eq_zero_iff {Ka : ℕ} (hKa : 0 < Ka) (εHat ε : Fin Ka → ℝ) :
    cfoEstError εHat ε = 0 ↔ ∀ k, εHat k = ε k := by
  rw [cfoEstError_def, div_eq_zero_iff, Nat.cast_eq_zero]
  simp only [hKa.ne', or_false]
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ abs_nonneg _)]
  simp [sub_eq_zero]

/-- Missed detection rate `P_md = (1 / K_a) ∑_k P(v_k ∉ L)` (`equ-56`). -/
def missedDetectionRate {Ω α : Type*} [MeasurableSpace Ω] {Ka : ℕ} (P : Measure Ω)
    (v : Fin Ka → α) (L : Ω → Finset α) : ℝ :=
  (∑ k : Fin Ka, P.real {ω | v k ∉ L ω}) / (Ka : ℝ)
theorem missedDetectionRate_def {Ω α : Type*} [MeasurableSpace Ω] {Ka : ℕ} (P : Measure Ω)
    (v : Fin Ka → α) (L : Ω → Finset α) :
    missedDetectionRate P v L = (∑ k : Fin Ka, P.real {ω | v k ∉ L ω}) / (Ka : ℝ) := by rfl
theorem missedDetectionRate_nonneg {Ω α : Type*} [MeasurableSpace Ω] {Ka : ℕ} (P : Measure Ω)
    (v : Fin Ka → α) (L : Ω → Finset α) : 0 ≤ missedDetectionRate P v L :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg) (Nat.cast_nonneg _)
theorem missedDetectionRate_le_one {Ω α : Type*} [MeasurableSpace Ω] {Ka : ℕ} (P : Measure Ω)
    [IsProbabilityMeasure P] (v : Fin Ka → α) (L : Ω → Finset α) :
    missedDetectionRate P v L ≤ 1 := by
  by_cases hKa : Ka = 0
  · subst hKa; simp [missedDetectionRate_def]
  · rw [missedDetectionRate_def, div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hKa))]
    calc ∑ k : Fin Ka, P.real {ω | v k ∉ L ω} ≤ ∑ _k : Fin Ka, (1 : ℝ) :=
          Finset.sum_le_sum fun _ _ ↦ measureReal_le_one
      _ = (Ka : ℝ) := by simp
theorem missedDetectionRate_eq_zero {Ω α : Type*} [MeasurableSpace Ω] {Ka : ℕ} (P : Measure Ω)
    (v : Fin Ka → α) (L : Ω → Finset α) (h : ∀ ω k, v k ∈ L ω) :
    missedDetectionRate P v L = 0 := by
  have hemp (k : Fin Ka) : {ω | v k ∉ L ω} = ∅ := by ext ω; simp [h ω k]
  simp [missedDetectionRate_def, hemp]

/-- Per-realization false alarm rate `P_fa = |L \ {v_k}| / |L|` (`equ-56`). -/
def falseAlarmRate {α : Type*} [DecidableEq α] {Ka : ℕ} (v : Fin Ka → α) (L : Finset α) : ℝ :=
  ((L \ Finset.univ.image v).card : ℝ) / (L.card : ℝ)
theorem falseAlarmRate_def {α : Type*} [DecidableEq α] {Ka : ℕ} (v : Fin Ka → α) (L : Finset α) :
    falseAlarmRate v L = ((L \ Finset.univ.image v).card : ℝ) / (L.card : ℝ) := by rfl
theorem falseAlarmRate_nonneg {α : Type*} [DecidableEq α] {Ka : ℕ} (v : Fin Ka → α)
    (L : Finset α) : 0 ≤ falseAlarmRate v L :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
theorem falseAlarmRate_le_one {α : Type*} [DecidableEq α] {Ka : ℕ} (v : Fin Ka → α)
    {L : Finset α} (hL : L.Nonempty) : falseAlarmRate v L ≤ 1 := by
  rw [falseAlarmRate_def, div_le_one (Nat.cast_pos.mpr hL.card_pos)]
  exact_mod_cast Finset.card_le_card Finset.sdiff_subset
theorem falseAlarmRate_eq_zero {α : Type*} [DecidableEq α] {Ka : ℕ} (v : Fin Ka → α)
    {L : Finset α} (hsub : L ⊆ Finset.univ.image v) : falseAlarmRate v L = 0 := by
  rw [falseAlarmRate_def, Finset.sdiff_eq_empty_iff_subset.mpr hsub]; simp

/-- Expected false alarm rate `𝔼[|L \ {v_k}| / |L|]` over a probability space `(Ω, P)`. -/
def expectedFalseAlarmRate {Ω α : Type*} [MeasurableSpace Ω] [DecidableEq α] {Ka : ℕ}
    (P : Measure Ω) (v : Fin Ka → α) (L : Ω → Finset α) : ℝ :=
  ∫ ω, falseAlarmRate v (L ω) ∂P
theorem expectedFalseAlarmRate_def {Ω α : Type*} [MeasurableSpace Ω] [DecidableEq α] {Ka : ℕ}
    (P : Measure Ω) (v : Fin Ka → α) (L : Ω → Finset α) :
    expectedFalseAlarmRate P v L = ∫ ω, falseAlarmRate v (L ω) ∂P := by rfl
theorem expectedFalseAlarmRate_nonneg {Ω α : Type*} [MeasurableSpace Ω] [DecidableEq α] {Ka : ℕ}
    (P : Measure Ω) (v : Fin Ka → α) (L : Ω → Finset α) : 0 ≤ expectedFalseAlarmRate P v L :=
  integral_nonneg fun ω ↦ falseAlarmRate_nonneg v (L ω)
theorem expectedFalseAlarmRate_le_one {Ω α : Type*} [MeasurableSpace Ω] [DecidableEq α] {Ka : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P] (v : Fin Ka → α) (L : Ω → Finset α)
    (hL : ∀ᵐ ω ∂P, (L ω).Nonempty)
    (hInt : Integrable (fun ω ↦ falseAlarmRate v (L ω)) P) :
    expectedFalseAlarmRate P v L ≤ 1 := by
  have hle : (fun ω ↦ falseAlarmRate v (L ω)) ≤ᵐ[P] fun _ ↦ (1 : ℝ) := by
    filter_upwards [hL] with ω hω using falseAlarmRate_le_one v hω
  calc expectedFalseAlarmRate P v L ≤ ∫ _ω, (1 : ℝ) ∂P :=
        integral_mono_ae hInt (integrable_const 1) hle
    _ = 1 := by simp

/-- Block error rate `P_e = P_md + P_fa` (`main.tex:508`). -/
def bler (pmd pfa : ℝ) : ℝ := pmd + pfa
theorem bler_def (pmd pfa : ℝ) : bler pmd pfa = pmd + pfa := by rfl
theorem bler_nonneg {pmd pfa : ℝ} (hmd : 0 ≤ pmd) (hfa : 0 ≤ pfa) : 0 ≤ bler pmd pfa :=
  add_nonneg hmd hfa
theorem bler_le_two {pmd pfa : ℝ} (hmd : pmd ≤ 1) (hfa : pfa ≤ 1) : bler pmd pfa ≤ 2 := by
  rw [bler_def]; linarith

/-- System signal-to-noise ratio `SNR = 10 log₁₀(‖GX‖_F² / (L_p M σ_n²))` (`main.tex:513`). -/
def systemSnrDb {Lp S M : ℕ} (G : Matrix (Fin Lp) (Fin S) ℂ) (X : Matrix (Fin S) (Fin M) ℂ)
    (sigNSq : ℝ) : ℝ :=
  10 * Real.logb 10 (‖G * X‖ ^ 2 / ((Lp : ℝ) * (M : ℝ) * sigNSq))
theorem systemSnrDb_def {Lp S M : ℕ} (G : Matrix (Fin Lp) (Fin S) ℂ)
    (X : Matrix (Fin S) (Fin M) ℂ) (sigNSq : ℝ) :
    systemSnrDb G X sigNSq = 10 * Real.logb 10 (‖G * X‖ ^ 2 / ((Lp : ℝ) * (M : ℝ) * sigNSq)) := by
  rfl
theorem systemSnrDb_eq_zero {Lp S M : ℕ} (G : Matrix (Fin Lp) (Fin S) ℂ)
    (X : Matrix (Fin S) (Fin M) ℂ) {sigNSq : ℝ} (hLp : 0 < Lp) (hM : 0 < M) (hsig : 0 < sigNSq)
    (heq : ‖G * X‖ ^ 2 = (Lp : ℝ) * (M : ℝ) * sigNSq) : systemSnrDb G X sigNSq = 0 := by
  have hden : (Lp : ℝ) * (M : ℝ) * sigNSq ≠ 0 := by positivity
  rw [systemSnrDb_def, heq, div_self hden, Real.logb_one, mul_zero]
theorem systemSnrDb_anti_noise {Lp S M : ℕ} (G : Matrix (Fin Lp) (Fin S) ℂ)
    (X : Matrix (Fin S) (Fin M) ℂ) {sigNSq₁ sigNSq₂ : ℝ} (hLp : 0 < Lp) (hM : 0 < M)
    (h1 : 0 < sigNSq₁) (hle : sigNSq₁ ≤ sigNSq₂) (hGX : G * X ≠ 0) :
    systemSnrDb G X sigNSq₂ ≤ systemSnrDb G X sigNSq₁ := by
  have hsig₂ : 0 < sigNSq₂ := lt_of_lt_of_le h1 hle
  have hnorm : 0 < ‖G * X‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hGX)
  have hpos : 0 < ‖G * X‖ ^ 2 / ((Lp : ℝ) * (M : ℝ) * sigNSq₂) := by positivity
  have hden : (Lp : ℝ) * (M : ℝ) * sigNSq₁ ≤ (Lp : ℝ) * (M : ℝ) * sigNSq₂ :=
    mul_le_mul_of_nonneg_left hle (by positivity)
  have hdiv : ‖G * X‖ ^ 2 / ((Lp : ℝ) * (M : ℝ) * sigNSq₂) ≤
      ‖G * X‖ ^ 2 / ((Lp : ℝ) * (M : ℝ) * sigNSq₁) :=
    div_le_div_of_nonneg_left hnorm.le (by positivity) hden
  rw [systemSnrDb_def, systemSnrDb_def]
  exact mul_le_mul_of_nonneg_left (Real.logb_le_logb_of_le (by norm_num) hpos hdiv) (by norm_num)

/-- Energy per bit over noise PSD `E_b / N_0 = L_tot P / (B N_0)` (`main.tex:513`). -/
def ebNo (Ltot B : ℕ) (Ppow N₀ : ℝ) : ℝ := ((Ltot : ℝ) * Ppow) / ((B : ℝ) * N₀)
theorem ebNo_def (Ltot B : ℕ) (Ppow N₀ : ℝ) :
    ebNo Ltot B Ppow N₀ = ((Ltot : ℝ) * Ppow) / ((B : ℝ) * N₀) := by rfl
theorem ebNo_pos {Ltot B : ℕ} (hL : 0 < Ltot) (hB : 0 < B) {Ppow N₀ : ℝ}
    (hP : 0 < Ppow) (hN : 0 < N₀) : 0 < ebNo Ltot B Ppow N₀ := by
  rw [ebNo_def]; positivity

/-! #### Table 1 Identities and Tree-Coding Schemes 1 & 2 -/

/-- Table 1 flat-fading total channel uses: `idmaTotalChannelUses 128 4 2688 = 3200`. -/
theorem table1_flat_totalChannelUses :
    idmaTotalChannelUses 128 table1TreeParams.Tp 2688 = 3200 := by
  rw [idmaTotalChannelUses_def, table1TreeParams_Tp]

/-- Table 1 FSF total channel uses: `idmaTotalChannelUses 1024 4 2688 = 6784`. -/
theorem table1_fsf_totalChannelUses :
    idmaTotalChannelUses 1024 table1TreeParams.Tp 2688 = 6784 := by
  rw [idmaTotalChannelUses_def, table1TreeParams_Tp]

/-- Erratum witness (`main.tex:538`): Table 1 prints `L_tot = 6874` for the FSF setting, whereas
`1024 * 4 + 2688 = 6784 ≠ 6874`. -/
theorem table1_fsf_typo_ne :
    idmaTotalChannelUses 1024 table1TreeParams.Tp 2688 ≠ 6874 := by
  rw [table1_fsf_totalChannelUses]; decide

/-- Table 1 message-bit and coding-slot consistency: `B_p + B_c = 14 + 86 = 100` and
`N * T_c = 128 * 21 = 2688`. -/
theorem table1_message_and_coding_consistency :
    table1TreeParams.msgLen + 86 = 100 ∧ table1TreeParams.codewordSize * 21 = 2688 := by
  rw [table1TreeParams_msgLen, table1TreeParams_codewordSize]; decide

/-- Scheme 1 tree-code parameters (`[0, 0, J, J]` parity allocation, `B_p = 14`, `main.tex:548`). -/
def scheme1TreeParams : TreeCodeParams := table1TreeParams
theorem scheme1TreeParams_eq_table1TreeParams : scheme1TreeParams = table1TreeParams := by rfl
theorem scheme1TreeParams_Tp : scheme1TreeParams.Tp = 4 := table1TreeParams_Tp
theorem scheme1TreeParams_parityLen (t : Fin 4) :
    scheme1TreeParams.parityLen (t.cast scheme1TreeParams_Tp.symm) = ![0, 0, 7, 7] t := by
  change table1TreeParams.parityLen (t.cast table1TreeParams_Tp.symm) = ![0, 0, 7, 7] t
  rw [TreeCodeParams.parityLen_apply, table1TreeParams_J, table1TreeParams_b]
  fin_cases t <;> decide
theorem scheme1TreeParams_msgLen : scheme1TreeParams.msgLen = 14 := table1TreeParams_msgLen

/-- Scheme 2 tree-code parameters (`[0, 0, 0, J]` parity allocation, `B_p = 21`, `main.tex:548`). -/
def scheme2TreeParams : TreeCodeParams where
  Tp := 4; hTp := (by decide); J := 7; hJ := (by decide); b := ![7, 7, 7, 0]
  hb0 := (by decide); hb_le t := by fin_cases t <;> decide
theorem scheme2TreeParams_Tp : scheme2TreeParams.Tp = 4 := by rfl
theorem scheme2TreeParams_parityLen (t : Fin 4) :
    scheme2TreeParams.parityLen (t.cast scheme2TreeParams_Tp.symm) = ![0, 0, 0, 7] t := by
  rw [TreeCodeParams.parityLen_apply]
  fin_cases t <;> decide
theorem scheme2TreeParams_msgLen : scheme2TreeParams.msgLen = 21 := by
  rw [TreeCodeParams.msgLen_def]; decide
theorem scheme1_msgLen_lt_scheme2_msgLen :
    scheme1TreeParams.msgLen < scheme2TreeParams.msgLen := by
  rw [scheme1TreeParams_msgLen, scheme2TreeParams_msgLen]; decide

end PerformanceMetrics

end

end Papers.arxiv_2405_11883
