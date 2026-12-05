module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mason L. Rhodes, Sam Slezak, Anirban
   Chowdhury, Yiğit Subaşı, "Quantum Approximate Counting with Additive Error: Hardness and
   Optimality", arXiv:2411.02602, https://arxiv.org/abs/2411.02602. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_02602.Defs
public import Papers.arxiv_2411_02602.SpectralAndGap
public import Papers.arxiv_2411_02602.MarriottWatrous
public import Papers.arxiv_2411_02602.Theorem1BQP
public import Papers.arxiv_2411_02602.Theorem4ChebyshevDQC1
public import Papers.arxiv_2411_02602.Theorem4BernsteinCheb
public import Papers.arxiv_2411_02602.Theorem4ForwardDQC1

import CslibFrontier.Computability.Circuit.Quantum.Classical
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Theorem 4 (Reverse Inclusion `BPP^A ⊆ BPP^{DQC₁}`, Characterization, and Non-Vacuity Witnesses)

This module completes Theorem 4 of Rhodes, Slezak, Chowdhury, and Subaşı (`arXiv:2411.02602`,
Section 4.1, `main.tex:397-478`) on standard Lean axioms without any external QSVT black-box axiom:

1. **QSVT trace sandwich (`qsvt_trace_sandwich_eq431`) and singular-value threshold note
   (`theorem4_line421_singular_value_counterexample`)**: formalizes the spectral trace bound of
   Eq. (431) (`main.tex:431`) and exhibits `s = 1/4, c = 1/3` where `√s = 1/2 > c`, documenting
   the typo at `main.tex:421` (`t = (s + c) / 2` applied to singular values `ς_i = √λ_i` instead
   of `(√s + √c) / 2`).
2. **Chebyshev-Bernstein oracle simulator (`simLogAncillaApprox`)**: deterministically simulates
   any additive-error counting oracle `ValidLogAncillaApprox D c s` in polynomial time using
   normalized-trace queries to the log-ancilla Szegedy-walk circuit family `chebWalkFamily D`
   (`Theorem4ChebyshevDQC1`) weighted by exact Chebyshev coefficients `bernChebIntCoeffs`
   (`Theorem4BernsteinCheb`) and integer rounding (`exists_mem_Icc_abs_round_le`).
3. **Theorem 4 main characterization**:
   * `theorem4_BPP_oracle_subset_BPP_DQC1`: `⋃_{D log-ancilla} BPP^A ⊆ BPP^{DQC₁}`
   * `theorem4_BPP_oracle_eq_BPP_DQC1`: `BPP^{DQC₁} = ⋃_{D log-ancilla} BPP^A`
   * `theorem4_DQC1_eq_BPP_oracle_iff`: `DQC₁ = ⋃_{D log-ancilla} BPP^A ↔ BPP^{DQC₁} ⊆ DQC₁`
4. **Unconditional non-degenerate witnesses**: concrete non-trivial circuits (`w ≥ 1`, distinct
   eigenvalues, non-empty yes and no instances) establishing non-vacuity of the main definitions
   and complexity classes.

## Main definitions

* `Papers.arxiv_2411_02602.chebSimStep`
* `Papers.arxiv_2411_02602.simLogAncillaApprox`

## Main results

* `Papers.arxiv_2411_02602.qsvt_trace_sandwich_eq431`
* `Papers.arxiv_2411_02602.theorem4_line421_singular_value_counterexample`
* `Papers.arxiv_2411_02602.theorem4_BPP_oracle_subset_BPP_DQC1`
* `Papers.arxiv_2411_02602.theorem4_BPP_oracle_eq_BPP_DQC1`
* `Papers.arxiv_2411_02602.theorem4_DQC1_eq_BPP_oracle_iff`
* `Papers.arxiv_2411_02602.nonvacuous_PromiseDQC1_and_BPPWithDQC1`
-/

public section

namespace Papers.arxiv_2411_02602

open Cslib Cslib.Quantum Cslib.Complexity Cslib.Probability GateCode
open Turing.MultiTapeTM

/-! ### Part 1: QSVT Trace Inequality Eq. (431) and `main.tex:421` Counterexample -/

section QSVTTraceBound

/-- **QSVT trace sandwich (`main.tex`, Eq. (431), L431)**: for any finite spectrum `σ_i ∈ [0, 1]`
and transformed singular values `τ_i ∈ [0, 1]` satisfying `τ_i ≥ 1 - ε` when `σ_i ≥ c` and
`τ_i ≤ ε` when `σ_i ≤ s`, the squared-singular-value trace `∑ τ_i^2` satisfies
`N_{≥ c} - (2ε - ε^2) d ≤ ∑ τ_i^2 ≤ N_{≥ s} + ε^2 d`. -/
theorem qsvt_trace_sandwich_eq431 {ι : Type*} [Fintype ι]
    {c s ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    {σ τ : ι → ℝ} (hτ0 : ∀ i, 0 ≤ τ i) (hτ1 : ∀ i, τ i ≤ 1)
    (hhi : ∀ i, c ≤ σ i → 1 - ε ≤ τ i) (hlo : ∀ i, σ i ≤ s → τ i ≤ ε) :
    ((Finset.univ.filter fun i => c ≤ σ i).card : ℝ) -
        (2 * ε - ε ^ 2) * (Fintype.card ι : ℝ) ≤ ∑ i, (τ i) ^ 2 ∧
    ∑ i, (τ i) ^ 2 ≤
      ((Finset.univ.filter fun i => s ≤ σ i).card : ℝ) + ε ^ 2 * (Fintype.card ι : ℝ) := by
  have h1mε : 0 ≤ 1 - ε := by linarith
  have h2ε_nn : 0 ≤ 2 * ε - ε ^ 2 := by nlinarith
  constructor
  · have hsub : ∑ i ∈ Finset.univ.filter (fun i => c ≤ σ i), (τ i) ^ 2 ≤ ∑ i, (τ i) ^ 2 :=
      Finset.sum_le_univ_sum_of_nonneg fun i => sq_nonneg (τ i)
    have hlow : ((Finset.univ.filter fun i => c ≤ σ i).card : ℝ) * (1 - ε) ^ 2 ≤
        ∑ i ∈ Finset.univ.filter (fun i => c ≤ σ i), (τ i) ^ 2 := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun i hi => ?_
      have hτi := hhi i (Finset.mem_filter.mp hi).2; nlinarith
    have hcard_le : ((Finset.univ.filter fun i => c ≤ σ i).card : ℝ) ≤ (Fintype.card ι : ℝ) := by
      exact_mod_cast Finset.card_le_univ (Finset.univ.filter fun i => c ≤ σ i)
    nlinarith
  · rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => s ≤ σ i)]
    have hpart1 : ∑ i ∈ Finset.univ.filter (fun i => s ≤ σ i), (τ i) ^ 2 ≤
        ((Finset.univ.filter fun i => s ≤ σ i).card : ℝ) := by
      calc _ ≤ ∑ _i ∈ Finset.univ.filter (fun i => s ≤ σ i), (1 : ℝ) :=
            Finset.sum_le_sum fun i _ => by have := hτ0 i; have := hτ1 i; nlinarith
        _ = _ := by simp
    have hpart2 : ∑ i ∈ Finset.univ.filter (fun i => ¬ s ≤ σ i), (τ i) ^ 2 ≤
        ε ^ 2 * (Fintype.card ι : ℝ) := by
      calc _ ≤ ∑ _i ∈ Finset.univ.filter (fun i => ¬ s ≤ σ i), ε ^ 2 :=
            Finset.sum_le_sum fun i hi => by
              have hτi := hlo i (not_le.mp (Finset.mem_filter.mp hi).2).le
              have := hτ0 i; nlinarith
        _ = ((Finset.univ.filter fun i => ¬ s ≤ σ i).card : ℝ) * ε ^ 2 := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (Fintype.card ι : ℝ) * ε ^ 2 :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_univ _) (sq_nonneg ε)
        _ = ε ^ 2 * (Fintype.card ι : ℝ) := mul_comm _ _
    linarith

/-- **Counterexample to the literal singular-value threshold at `main.tex:421`**: for
`s = 1/4, c = 1/3`, we have `0 < s < c < 1`, yet a singular value `ς = √s = 1/2` of the block
encoding `U` (corresponding to eigenvalue `λ = s = 1/4` of `𝒟_x = U† U`) strictly exceeds `c = 1/3`
and therefore exceeds the literal threshold `t + Δ = c` of `main.tex:421` (which omits square roots
on `s` and `c`). -/
theorem theorem4_line421_singular_value_counterexample :
    ∃ (s c : ℝ), 0 < s ∧ s < c ∧ c < 1 ∧ c < Real.sqrt s := by
  refine ⟨1 / 4, 1 / 3, by norm_num, by norm_num, by norm_num, ?_⟩
  have hsqrt : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsqrt]
  norm_num

end QSVTTraceBound

/-! ### Part 2: Integer-Rounding Sandwich Lemma & Chebyshev-Bernstein Oracle Simulator -/

section ChebyshevOracleSimulator

/-- **Integer-rounding sandwich lemma**: if `a ≤ b ≤ W` are natural numbers, `0 ≤ E`,
`a - E ≤ r ≤ b + E`, and `n` is the nearest integer `⌊r + 1/2⌋` clamped to `[0, W]`, then there
exists `y ∈ [a, b]` with `|n - y| ≤ 2 * E`. Works uniformly for all `W ≥ 1` (including `w = 0`). -/
theorem exists_mem_Icc_abs_round_le {a b W : ℕ} (hab : a ≤ b) (hbW : b ≤ W) {E : ℝ} (hE : 0 ≤ E)
    (r : ℚ) (hlo : (a : ℝ) - E ≤ (r : ℝ)) (hhi : (r : ℝ) ≤ (b : ℝ) + E) :
    let rawInt : ℤ := Rat.floor (r + 1 / 2)
    let clamped : ℤ := if rawInt < 0 then 0 else if (W : ℤ) < rawInt then (W : ℤ) else rawInt
    ∃ y ∈ Set.Icc a b, |(clamped : ℝ) - (y : ℝ)| ≤ 2 * E := by
  intro rawInt clamped
  have hcl_nn : 0 ≤ clamped := by dsimp only [clamped]; split_ifs <;> omega
  have hcl_leW : clamped ≤ (W : ℤ) := by dsimp only [clamped]; split_ifs <;> omega
  have hfl_le : (rawInt : ℝ) ≤ (r : ℝ) + 1 / 2 := by
    have : ((rawInt : ℤ) : ℚ) ≤ r + 1 / 2 := Rat.floor_le _
    have hR : (((rawInt : ℤ) : ℚ) : ℝ) ≤ ((r + 1 / 2 : ℚ) : ℝ) := by exact_mod_cast this
    push_cast at hR; exact hR
  have hfl_gt : (r : ℝ) + 1 / 2 < (rawInt : ℝ) + 1 := by
    have : r + 1 / 2 < ((rawInt : ℤ) : ℚ) + 1 := by
      simpa only [Int.cast_add, Int.cast_one] using Rat.lt_floor_add_one (r + 1 / 2)
    have hR : ((r + 1 / 2 : ℚ) : ℝ) < ((((rawInt : ℤ) : ℚ) + 1 : ℚ) : ℝ) := by exact_mod_cast this
    push_cast at hR; exact hR
  by_cases hlt : clamped < (a : ℤ)
  · refine ⟨a, ⟨le_rfl, hab⟩, ?_⟩
    have hraw_le : rawInt ≤ clamped := by
      dsimp only [clamped]
      split_ifs with h1 h2
      · omega
      · exfalso; omega
      · exact le_rfl
    have hraw_lt : (rawInt : ℝ) ≤ (a : ℝ) - 1 := by
      have : rawInt ≤ (a : ℤ) - 1 := by omega
      exact_mod_cast this
    have hE_gt : 1 / 2 < E := by linarith
    have hcl_ge : (rawInt : ℝ) ≤ (clamped : ℝ) := by exact_mod_cast hraw_le
    have hcl_ltR : (clamped : ℝ) ≤ (a : ℝ) := by exact_mod_cast hlt.le
    rw [abs_of_nonpos (by linarith)]
    linarith
  · by_cases hgt : (b : ℤ) < clamped
    · refine ⟨b, ⟨hab, le_rfl⟩, ?_⟩
      have hcl_le_raw : clamped ≤ rawInt := by
        dsimp only [clamped]
        split_ifs with h1 h2
        · exfalso; omega
        · omega
        · exact le_rfl
      have hraw_ge : (b : ℝ) + 1 ≤ (rawInt : ℝ) := by
        have : (b : ℤ) + 1 ≤ rawInt := by omega
        exact_mod_cast this
      have hE_ge : 1 / 2 ≤ E := by linarith
      have hcl_leR : (clamped : ℝ) ≤ (rawInt : ℝ) := by exact_mod_cast hcl_le_raw
      have hcl_gtR : (b : ℝ) ≤ (clamped : ℝ) := by exact_mod_cast hgt.le
      rw [abs_of_nonneg (by linarith)]
      linarith
    · refine ⟨clamped.toNat, ⟨by omega, by omega⟩, ?_⟩
      have hnat : ((clamped.toNat : ℕ) : ℝ) = (clamped : ℝ) := by
        have : ((clamped.toNat : ℕ) : ℤ) = clamped := Int.toNat_of_nonneg hcl_nn
        exact_mod_cast this
      rw [hnat, sub_self, abs_zero]
      linarith

/-- Single deterministic query step of the Chebyshev-Bernstein counting simulator: queries the
`DQC₁` normalized-trace oracle for `chebWalkFamily D` at `(x, d)` with precision `precD`, decodes
and rescales `2 * est - 1`, floors at scale `2 * (precD + 1)`, clamps to `[-6 (precD + 1),
6 (precD + 1)]`, and adds `bernChebIntCoeffs k (T + 1)[d] * y` into the integer accumulator. -/
@[expose] def chebSimStep (c s : ℕ → ℚ) (q : Polynomial ℕ) (req : List Bool)
    (st : ℕ × ℤ) : WordQueryComp Unit (ℕ × ℤ) :=
  let x := unframe req
  let precDen := (dropFrame req).length
  let k : ℕ := 32 * (q.eval x.length + 1) ^ 2 * (precDen + 1)
  let T : ℕ := (Rat.floor ((k : ℚ) * ((c x.length + s x.length) / 2))).toNat
  let precD : ℕ := 20 * (k + 1) * (precDen + 1)
  let scaleD : ℕ := 2 * (precD + 1)
  let limitD : ℕ := 3 * precD + 16
  let qArg := encApproxQuery (encPair encBits encUnary (x, st.1), precD)
  do
    let reply ← List.take limitD <$> OracleComp.query ((), qArg)
    let est := decodeRat reply
    let raw := Rat.floor ((scaleD : ℚ) * (2 * est - 1))
    let y := clampInt (6 * ((precD + 1 : ℕ) : ℤ)) raw
    let coeff := (bernChebIntCoeffs k (T + 1)).getD st.1 0
    pure (st.1 + 1, st.2 + coeff * y)

/-- Deterministic polynomial-time oracle simulator turning a `ValidDQC1Trace (chebWalkFamily D)`
normalized-trace oracle into a `ValidLogAncillaApprox D c s` additive-error counting oracle. -/
def simLogAncillaApprox (D : InputGeneratedCircuitFamily) (c s : ℕ → ℚ)
    (q : Polynomial ℕ) (req : List Bool) : WordQueryComp Unit (List Bool) :=
  let x := unframe req
  let precDen := (dropFrame req).length
  let k : ℕ := 32 * (q.eval x.length + 1) ^ 2 * (1 + precDen)
  let precD : ℕ := 20 * (k + 1) * (precDen + 1)
  let scaleD : ℕ := 2 * (precD + 1)
  let w := D.witnessLength x
  do
    let st ← OracleComp.iterate (1 + k) (chebSimStep c s q req) (0, 0)
    let numQ : ℚ := ((2 : ℚ) ^ w) * (st.2 : ℚ)
    let denQ : ℚ := ((4 : ℚ) ^ k) * (scaleD : ℚ)
    let rawInt : ℤ := Rat.floor (numQ / denQ + 1 / 2)
    let W : ℤ := (2 : ℤ) ^ w
    let clamped : ℤ := if rawInt < 0 then 0 else if W < rawInt then W else rawInt
    pure (encRat (clamped : ℚ))

private theorem abs_bernChebIntCoeffs_le (k t d : ℕ) (hd : d ≤ k) :
    |(bernChebIntCoeffs k t).getD d 0| ≤ 2 * (4 : ℤ) ^ k := by
  have hrat := abs_bernChebRatCoeff_le_two k t d hd
  rw [cast_bernChebRatCoeff] at hrat
  have h4pos : (0 : ℝ) < (4 : ℝ) ^ k := by positivity
  rw [abs_div, abs_of_pos h4pos, div_le_iff₀ h4pos] at hrat
  have hR : (|((bernChebIntCoeffs k t).getD d 0 : ℤ)| : ℝ) ≤ ((2 * (4 : ℤ) ^ k : ℤ) : ℝ) := by
    push_cast; exact hrat
  exact_mod_cast hR

private theorem computableInPolyTime_simParams {c s : ℕ → ℚ} (hgap : HasInversePolyGap c s)
    (q : Polynomial ℕ) :
    let kFn : List Bool → ℕ := fun req =>
      32 * (q.eval (unframe req).length + 1) ^ 2 * ((dropFrame req).length + 1)
    ComputableInPolyTime kFn encBits encUnary ∧
    ComputableInPolyTime
        (fun req : List Bool =>
          (Rat.floor ((kFn req : ℚ) *
            ((c (unframe req).length + s (unframe req).length) / 2))).toNat)
        encBits encUnary ∧
    ComputableInPolyTime
        (fun req : List Bool => 20 * (kFn req + 1) * ((dropFrame req).length + 1))
        encBits encUnary := by
  dsimp only
  have hx : ComputableInPolyTime (fun req : List Bool => (unframe req).length) encBits encUnary :=
    ComputableInPolyTime.length_bits.comp ComputableInPolyTime.unframe
  have hpd : ComputableInPolyTime (fun req : List Bool => (dropFrame req).length)
      encBits encUnary :=
    ComputableInPolyTime.length_bits.comp ComputableInPolyTime.dropFrame
  have hq1 : ComputableInPolyTime (fun req : List Bool => q.eval (unframe req).length + 1)
      encBits encUnary :=
    ComputableInPolyTime.unary_add' ((computableInPolyTime_polyEval q).comp hx)
      (ComputableInPolyTime.const 1)
  have hqsq : ComputableInPolyTime (fun req : List Bool => (q.eval (unframe req).length + 1) ^ 2)
      encBits encUnary := by
    simpa only [sq] using ComputableInPolyTime.unary_mul' hq1 hq1
  have hk : ComputableInPolyTime
      (fun req : List Bool =>
        32 * (q.eval (unframe req).length + 1) ^ 2 * ((dropFrame req).length + 1))
      encBits encUnary :=
    ComputableInPolyTime.unary_mul'
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 32) hqsq)
      (ComputableInPolyTime.unary_add' hpd (ComputableInPolyTime.const 1))
  have hprecD : ComputableInPolyTime
      (fun req : List Bool =>
        20 * (32 * (q.eval (unframe req).length + 1) ^ 2 * ((dropFrame req).length + 1) + 1) *
          ((dropFrame req).length + 1))
      encBits encUnary :=
    ComputableInPolyTime.unary_mul'
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 20)
        (ComputableInPolyTime.unary_add' hk (ComputableInPolyTime.const 1)))
      (ComputableInPolyTime.unary_add' hpd (ComputableInPolyTime.const 1))
  refine ⟨hk, ?_, hprecD⟩
  have hkQ : ComputableInPolyTime
      (fun req : List Bool =>
        ((32 * (q.eval (unframe req).length + 1) ^ 2 * ((dropFrame req).length + 1) : ℕ) : ℚ))
      encBits encRat :=
    ComputableInPolyTime.rat_natCast.comp (ComputableInPolyTime.unary_to_binary.comp hk)
  have hmid : ComputableInPolyTime
      (fun req : List Bool => (c (unframe req).length + s (unframe req).length) / 2)
      encBits encRat :=
    ComputableInPolyTime.rat_div'
      (ComputableInPolyTime.rat_add' (hgap.computable_c.comp hx) (hgap.computable_s.comp hx))
      (ComputableInPolyTime.const (2 : ℚ))
  have hprod := ComputableInPolyTime.rat_mul' hkQ hmid
  have hfl_abs : ComputableInPolyTime
      (fun req : List Bool =>
        (Rat.floor (((32 * (q.eval (unframe req).length + 1) ^ 2 *
          ((dropFrame req).length + 1) : ℕ) : ℚ) *
            ((c (unframe req).length + s (unframe req).length) / 2))).natAbs)
      encBits encNat :=
    ComputableInPolyTime.intBin_natAbs.comp (ComputableInPolyTime.rat_floor' hprod)
  have hnonneg (req : List Bool) :
      0 ≤ ((32 * (q.eval (unframe req).length + 1) ^ 2 * ((dropFrame req).length + 1) : ℕ) : ℚ) *
        ((c (unframe req).length + s (unframe req).length) / 2) := by
    have hs0 := hgap.nonneg_s (unframe req).length
    have hsc : s (unframe req).length ≤ c (unframe req).length := by
      exact_mod_cast hgap.le (unframe req).length
    have hc0 : (0 : ℚ) ≤ c (unframe req).length := hs0.trans hsc
    positivity
  have hfl_nn (req : List Bool) :
      0 ≤ Rat.floor (((32 * (q.eval (unframe req).length + 1) ^ 2 *
        ((dropFrame req).length + 1) : ℕ) : ℚ) *
          ((c (unframe req).length + s (unframe req).length) / 2)) := by
    have hlt := lt_of_le_of_lt (hnonneg req) (Rat.lt_floor_add_one _)
    have hZ : (0 : ℤ) < Rat.floor (((32 * (q.eval (unframe req).length + 1) ^ 2 *
        ((dropFrame req).length + 1) : ℕ) : ℚ) *
          ((c (unframe req).length + s (unframe req).length) / 2)) + 1 := by exact_mod_cast hlt
    omega
  have heq : (fun req : List Bool =>
      (Rat.floor (((32 * (q.eval (unframe req).length + 1) ^ 2 *
        ((dropFrame req).length + 1) : ℕ) : ℚ) *
          ((c (unframe req).length + s (unframe req).length) / 2))).toNat) =
      fun req => (Rat.floor (((32 * (q.eval (unframe req).length + 1) ^ 2 *
        ((dropFrame req).length + 1) : ℕ) : ℚ) *
          ((c (unframe req).length + s (unframe req).length) / 2))).natAbs := by
    funext req; have := hfl_nn req; omega
  have hle_k (req : List Bool) :
      (Rat.floor (((32 * (q.eval (unframe req).length + 1) ^ 2 *
        ((dropFrame req).length + 1) : ℕ) : ℚ) *
          ((c (unframe req).length + s (unframe req).length) / 2))).toNat ≤
        32 * (q.eval (unframe req).length + 1) ^ 2 * ((dropFrame req).length + 1) := by
    have hc1 := hgap.le_one_c (unframe req).length
    have hsc : s (unframe req).length ≤ c (unframe req).length := by
      exact_mod_cast hgap.le (unframe req).length
    have hmid1 : (c (unframe req).length + s (unframe req).length) / 2 ≤ 1 := by linarith
    have hk_nn : (0 : ℚ) ≤
        ((32 * (q.eval (unframe req).length + 1) ^ 2 * ((dropFrame req).length + 1) : ℕ) : ℚ) := by
      positivity
    let val : ℚ := ((32 * (q.eval (unframe req).length + 1) ^ 2 *
        ((dropFrame req).length + 1) : ℕ) : ℚ) *
      ((c (unframe req).length + s (unframe req).length) / 2)
    have hprod_le : val ≤
        ((32 * (q.eval (unframe req).length + 1) ^ 2 * ((dropFrame req).length + 1) : ℕ) : ℚ) := by
      dsimp only [val]; nlinarith
    have hfl_le : (Rat.floor val : ℚ) ≤ _ := (Rat.floor_le val).trans hprod_le
    have hZ : Rat.floor val ≤
        ((32 * (q.eval (unframe req).length + 1) ^ 2 * ((dropFrame req).length + 1) : ℕ) : ℤ) := by
      exact_mod_cast hfl_le
    change (Rat.floor val).toNat ≤ _
    omega
  exact ComputableInPolyTime.binary_to_unary_bounded (heq ▸ hfl_abs) hk hle_k

private theorem isOraclePPTOn_chebSimStep {c s : ℕ → ℚ} (hgap : HasInversePolyGap c s)
    (q : Polynomial ℕ) :
    IsOraclePPTOn (encPair encBits (encPair encUnary encIntBin)) (encPair encUnary encIntBin)
      (fun p => OracleComp.interpret ProbOracleComp.query (chebSimStep c s q p.1 p.2)) := by
  let encSt := encPair encUnary encIntBin
  let EIn := encPair encBits encSt
  let kFn : List Bool → ℕ := fun req =>
    32 * (q.eval (unframe req).length + 1) ^ 2 * ((dropFrame req).length + 1)
  let TFn : List Bool → ℕ := fun req =>
    (Rat.floor ((kFn req : ℚ) * ((c (unframe req).length + s (unframe req).length) / 2))).toNat
  let precDFn : List Bool → ℕ := fun req => 20 * (kFn req + 1) * ((dropFrame req).length + 1)
  obtain ⟨hk_poly, hT_poly, hprecD_poly⟩ := computableInPolyTime_simParams hgap q
  have hp1 := ComputableInPolyTime.fst encBits encSt
  have hp2 := ComputableInPolyTime.snd encBits encSt
  have hidx : ComputableInPolyTime (fun p : List Bool × (ℕ × ℤ) => p.2.1) EIn encUnary :=
    (ComputableInPolyTime.fst encUnary encIntBin).comp hp2
  have hacc : ComputableInPolyTime (fun p : List Bool × (ℕ × ℤ) => p.2.2) EIn encIntBin :=
    (ComputableInPolyTime.snd encUnary encIntBin).comp hp2
  have hprecD := hprecD_poly.comp hp1
  have hlimit : ComputableInPolyTime (fun p : List Bool × (ℕ × ℤ) => 3 * precDFn p.1 + 16)
      EIn encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 3) hprecD)
      (ComputableInPolyTime.const 16)
  have hxq : ComputableInPolyTime
      (fun p : List Bool × (ℕ × ℤ) => encPair encBits encUnary (unframe p.1, p.2.1))
      EIn encBits :=
    ComputableInPolyTime.encoding_comp (output := encPair encBits encUnary)
      ((ComputableInPolyTime.unframe.comp hp1).prod hidx)
  have hreq : ComputableInPolyTime
      (fun p : List Bool × (ℕ × ℤ) =>
        encApproxQuery (encPair encBits encUnary (unframe p.1, p.2.1), precDFn p.1))
      EIn encBits :=
    ComputableInPolyTime.encoding_comp (output := encApproxQuery) (hxq.prod hprecD)
  have hquery : IsOraclePPTOn EIn encBits
      (fun p => List.take (3 * precDFn p.1 + 16) <$>
        ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
          ((), encApproxQuery (encPair encBits encUnary (unframe p.1, p.2.1), precDFn p.1))) :=
    IsOraclePPTOn.query_take () hreq hlimit
  let EPost := encPair EIn encBits
  have hpost : ComputableInPolyTime
      (fun z : (List Bool × (ℕ × ℤ)) × List Bool =>
        let precD := precDFn z.1.1
        let scaleD := 2 * (precD + 1)
        let est := decodeRat z.2
        let raw := Rat.floor ((scaleD : ℚ) * (2 * est - 1))
        let y := clampInt (6 * ((precD + 1 : ℕ) : ℤ)) raw
        let coeff := (bernChebIntCoeffs (kFn z.1.1) (TFn z.1.1 + 1)).getD z.1.2.1 0
        (z.1.2.1 + 1, z.1.2.2 + coeff * y)) EPost encSt := by
    have hz1 := ComputableInPolyTime.fst EIn encBits
    have hz2 := ComputableInPolyTime.snd EIn encBits
    have hreq' := hp1.comp hz1
    have hidx' := hidx.comp hz1
    have hacc' := hacc.comp hz1
    have hprecD' := hprecD_poly.comp hreq'
    have hprecD1 := ComputableInPolyTime.unary_add' hprecD' (ComputableInPolyTime.const 1)
    have hscaleD := ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hprecD1
    have hscaleDQ := ComputableInPolyTime.rat_natCast.comp
      (ComputableInPolyTime.unary_to_binary.comp hscaleD)
    have hest := computableInPolyTime_decodeRat.comp hz2
    have h2e1 := ComputableInPolyTime.rat_sub'
      (ComputableInPolyTime.rat_mul' (ComputableInPolyTime.const (2 : ℚ)) hest)
      (ComputableInPolyTime.const (1 : ℚ))
    have hraw := ComputableInPolyTime.rat_floor' (ComputableInPolyTime.rat_mul' hscaleDQ h2e1)
    have hB : ComputableInPolyTime
        (fun z : (List Bool × (ℕ × ℤ)) × List Bool => 6 * ((precDFn z.1.1 + 1 : ℕ) : ℤ))
        EPost encIntBin :=
      ComputableInPolyTime.intBin_mul' (ComputableInPolyTime.const (6 : ℤ))
        (ComputableInPolyTime.intBin_natCast.comp
          (ComputableInPolyTime.unary_to_binary.comp hprecD1))
    have hy := computableInPolyTime_clampInt hB hraw
    have hcoeffs := computableInPolyTime_bernChebIntCoeffs.comp
      ((hk_poly.comp hreq').prod
        (ComputableInPolyTime.unary_add' (hT_poly.comp hreq') (ComputableInPolyTime.const 1)))
    have hcoeff : ComputableInPolyTime
        (fun z : (List Bool × (ℕ × ℤ)) × List Bool =>
          (bernChebIntCoeffs (kFn z.1.1) (TFn z.1.1 + 1)).getD z.1.2.1 0) EPost encIntBin :=
      ComputableInPolyTime.listGetDWithInput hcoeffs hidx' (0 : ℤ)
    have hidx1 := ComputableInPolyTime.unary_add' hidx' (ComputableInPolyTime.const 1)
    exact hidx1.prod (ComputableInPolyTime.intBin_add' hacc'
      (ComputableInPolyTime.intBin_mul' hcoeff hy))
  have hmap := hquery.map_with
    (f := fun (p : List Bool × (ℕ × ℤ)) (reply : List Bool) =>
      let precD := precDFn p.1
      let scaleD := 2 * (precD + 1)
      let est := decodeRat reply
      let raw := Rat.floor ((scaleD : ℚ) * (2 * est - 1))
      let y := clampInt (6 * ((precD + 1 : ℕ) : ℤ)) raw
      let coeff := (bernChebIntCoeffs (kFn p.1) (TFn p.1 + 1)).getD p.2.1 0
      (p.2.1 + 1, p.2.2 + coeff * y)) hpost
  convert hmap using 1
  funext p
  simp only [chebSimStep, kFn, TFn, precDFn, OracleComp.interpret_bind, OracleComp.interpret_query,
    OracleComp.interpret_pure, Functor.map_map, bind_map_left]
  rfl

private theorem computableInPolyTime_simFinal (D : InputGeneratedCircuitFamily) {c s : ℕ → ℚ}
    (hgap : HasInversePolyGap c s) (q : Polynomial ℕ) :
    let encSt := encPair encUnary encIntBin
    let kFn : List Bool → ℕ := fun req =>
      32 * (q.eval (unframe req).length + 1) ^ 2 * ((dropFrame req).length + 1)
    let precDFn : List Bool → ℕ := fun req => 20 * (kFn req + 1) * ((dropFrame req).length + 1)
    ComputableInPolyTime
      (fun p : List Bool × (ℕ × ℤ) =>
        let k := kFn p.1
        let precD := precDFn p.1
        let scaleD := 2 * (precD + 1)
        let w := D.witnessLength (unframe p.1)
        let numQ : ℚ := ((2 : ℚ) ^ w) * (p.2.2 : ℚ)
        let denQ : ℚ := ((4 : ℚ) ^ k) * (scaleD : ℚ)
        let rawInt : ℤ := Rat.floor (numQ / denQ + 1 / 2)
        let W : ℤ := (2 : ℤ) ^ w
        let clamped : ℤ := if rawInt < 0 then 0 else if W < rawInt then W else rawInt
        encRat (clamped : ℚ))
      (encPair encBits encSt) encBits := by
  let encSt := encPair encUnary encIntBin
  let kFn : List Bool → ℕ := fun req =>
    32 * (q.eval (unframe req).length + 1) ^ 2 * ((dropFrame req).length + 1)
  let precDFn : List Bool → ℕ := fun req => 20 * (kFn req + 1) * ((dropFrame req).length + 1)
  obtain ⟨hk_poly, _, hprecD_poly⟩ := computableInPolyTime_simParams hgap q
  have hw_poly : ComputableInPolyTime (fun req : List Bool => D.witnessLength (unframe req))
      encBits encUnary :=
    D.computableInPolyTime_witnessLength.comp ComputableInPolyTime.unframe
  have hp1 := ComputableInPolyTime.fst encBits encSt
  have hp2 := ComputableInPolyTime.snd encBits encSt
  have hk' := hk_poly.comp hp1
  have hprecD' := hprecD_poly.comp hp1
  have hw' := hw_poly.comp hp1
  have hst2 := (ComputableInPolyTime.snd encUnary encIntBin).comp hp2
  have h2wBin := ComputableInPolyTime.binary_two_pow.comp hw'
  have h2wQ : ComputableInPolyTime
      (fun p : List Bool × (ℕ × ℤ) => ((2 : ℚ) ^ D.witnessLength (unframe p.1)))
      (encPair encBits encSt) encRat := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat, Function.comp_def] using
      ComputableInPolyTime.rat_natCast.comp h2wBin
  have h2wZ : ComputableInPolyTime
      (fun p : List Bool × (ℕ × ℤ) => ((2 : ℤ) ^ D.witnessLength (unframe p.1)))
      (encPair encBits encSt) encIntBin := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat, Function.comp_def] using
      ComputableInPolyTime.intBin_natCast.comp h2wBin
  have h4kQ : ComputableInPolyTime
      (fun p : List Bool × (ℕ × ℤ) => ((4 : ℚ) ^ kFn p.1))
      (encPair encBits encSt) encRat := by
    have h2k := ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hk'
    have hb := ComputableInPolyTime.rat_natCast.comp
      (ComputableInPolyTime.binary_two_pow.comp h2k)
    have heq : (fun p : List Bool × (ℕ × ℤ) => ((2 ^ (2 * kFn p.1) : ℕ) : ℚ)) =
        (fun p => (4 : ℚ) ^ kFn p.1) := by
      funext p
      rw [Nat.cast_pow, Nat.cast_ofNat, pow_mul, show ((2 : ℚ) ^ 2) = 4 by norm_num]
    simpa only [Function.comp_def] using heq ▸ hb
  have hscaleDQ : ComputableInPolyTime
      (fun p : List Bool × (ℕ × ℤ) => ((2 * (precDFn p.1 + 1) : ℕ) : ℚ))
      (encPair encBits encSt) encRat :=
    ComputableInPolyTime.rat_natCast.comp (ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2)
        (ComputableInPolyTime.unary_add' hprecD' (ComputableInPolyTime.const 1))))
  have hnumQ := ComputableInPolyTime.rat_mul' h2wQ (ComputableInPolyTime.rat_intCast.comp hst2)
  have hdenQ := ComputableInPolyTime.rat_mul' h4kQ hscaleDQ
  have hraw := ComputableInPolyTime.rat_floor'
    (ComputableInPolyTime.rat_add' (ComputableInPolyTime.rat_div' hnumQ hdenQ)
      (ComputableInPolyTime.const (1 / 2 : ℚ)))
  have hlt0 := ComputableInPolyTime.intBin_lt' hraw (ComputableInPolyTime.const (0 : ℤ))
  have hltW := ComputableInPolyTime.intBin_lt' h2wZ hraw
  have hcl : ComputableInPolyTime
      (fun p : List Bool × (ℕ × ℤ) =>
        let k := kFn p.1
        let precD := precDFn p.1
        let scaleD := 2 * (precD + 1)
        let w := D.witnessLength (unframe p.1)
        let rawInt : ℤ := Rat.floor
          ((((2 : ℚ) ^ w) * (p.2.2 : ℚ)) / (((4 : ℚ) ^ k) * (scaleD : ℚ)) + 1 / 2)
        let W : ℤ := (2 : ℤ) ^ w
        if rawInt < 0 then (0 : ℤ) else if W < rawInt then W else rawInt)
      (encPair encBits encSt) encIntBin := by
    simpa only [decide_eq_true_eq, Function.comp_apply] using
      ComputableInPolyTime.ite hlt0 (ComputableInPolyTime.const (0 : ℤ))
        (ComputableInPolyTime.ite hltW h2wZ hraw)
  exact ComputableInPolyTime.encoding_comp (output := encRat)
    (ComputableInPolyTime.rat_intCast.comp hcl)

/-- `simLogAncillaApprox` is strict oracle PPT (`IsOraclePPTOn encBits encBits`). -/
theorem isOraclePPTOn_simLogAncillaApprox (D : InputGeneratedCircuitFamily) {c s : ℕ → ℚ}
    (hgap : HasInversePolyGap c s) (q : Polynomial ℕ) :
    IsOraclePPTOn encBits encBits
      (fun req => OracleComp.interpret ProbOracleComp.query (simLogAncillaApprox D c s q req)) := by
  let encSt := encPair encUnary encIntBin
  let kFn : List Bool → ℕ := fun req =>
    32 * (q.eval (unframe req).length + 1) ^ 2 * ((dropFrame req).length + 1)
  let TFn : List Bool → ℕ := fun req =>
    (Rat.floor ((kFn req : ℚ) * ((c (unframe req).length + s (unframe req).length) / 2))).toNat
  let precDFn : List Bool → ℕ := fun req => 20 * (kFn req + 1) * ((dropFrame req).length + 1)
  obtain ⟨hk_poly, _, hprecD_poly⟩ := computableInPolyTime_simParams hgap q
  have hw_poly : ComputableInPolyTime (fun req : List Bool => D.witnessLength (unframe req))
      encBits encUnary :=
    D.computableInPolyTime_witnessLength.comp ComputableInPolyTime.unframe
  have hstep_ppt := isOraclePPTOn_chebSimStep hgap q
  -- Bounded-state invariant across `k + 1` iterations
  let inv : List Bool → ℕ → ℕ × ℤ → Prop := fun req i st =>
    st.1 = i ∧ st.2.natAbs ≤ i * (2 * 4 ^ kFn req * (6 * (precDFn req + 1)))
  have hiter_size : PolyBounded (fun req : List Bool => (encBits req).length)
      (fun req => 5 * kFn req + precDFn req + 12) := by
    have h1 : PolyBounded (fun req : List Bool => (encBits req).length) kFn := by
      simpa only [encUnary_apply, List.length_replicate] using hk_poly.polyBounded_length
    have h2 : PolyBounded (fun req : List Bool => (encBits req).length) precDFn := by
      simpa only [encUnary_apply, List.length_replicate] using hprecD_poly.polyBounded_length
    exact (((PolyBounded.const 5).mul h1).add h2).add (PolyBounded.const 12)
  have hiter := (IsOraclePPTOn.iterateWith_spec
    (input := encBits) (stateEncoding := encSt)
    (count := fun req => kFn req + 1)
    (initial := fun _ => (0, (0 : ℤ)))
    (step := fun req st => OracleComp.interpret ProbOracleComp.query (chebSimStep c s q req st))
    (ComputableInPolyTime.unary_add' hk_poly (ComputableInPolyTime.const 1))
    (ComputableInPolyTime.const (0, (0 : ℤ))) hstep_ppt inv
    (fun _ => ⟨rfl, by simp⟩)
    (fun req i st hi hinv next hnext => by
      simp only [chebSimStep, OracleComp.support, OracleComp.interpret_bind,
        OracleComp.interpret_map, OracleComp.interpret_query, OracleComp.interpret_pure,
        OracleComp.supportWith_bind, OracleComp.supportWith_map, OracleComp.supportWith_pure,
        Set.mem_iUnion, Set.mem_image, Set.mem_singleton_iff] at hnext
      obtain ⟨_, ⟨_, _, rfl⟩, rfl⟩ := hnext
      refine ⟨by omega, ?_⟩
      dsimp only
      set k := kFn req
      set precD := precDFn req
      have hi_le : st.1 ≤ k := by omega
      have hcoeff_abs : ((bernChebIntCoeffs k (TFn req + 1)).getD st.1 0).natAbs ≤ 2 * 4 ^ k := by
        have h1 := abs_bernChebIntCoeffs_le k (TFn req + 1) st.1 hi_le
        have h2 : (((bernChebIntCoeffs k (TFn req + 1)).getD st.1 0).natAbs : ℤ) ≤
            2 * (4 : ℤ) ^ k :=
          by simpa [Int.natCast_natAbs] using h1
        exact_mod_cast h2
      have hBnn : (0 : ℤ) ≤ 6 * ((precD + 1 : ℕ) : ℤ) := by positivity
      have hBabs : (6 * ((precD + 1 : ℕ) : ℤ)).natAbs = 6 * (precD + 1) := by
        zify; rw [abs_of_nonneg (by positivity)]
      have hcl : ∀ r : ℤ, (clampInt (6 * ((precD + 1 : ℕ) : ℤ)) r).natAbs ≤ 6 * (precD + 1) :=
        fun r => (natAbs_clampInt_le hBnn r).trans_eq hBabs
      have hmul_le : ∀ r : ℤ,
          ((bernChebIntCoeffs k (TFn req + 1)).getD st.1 0 *
            clampInt (6 * ((precD + 1 : ℕ) : ℤ)) r).natAbs ≤
          2 * 4 ^ k * (6 * (precD + 1)) := fun r => by
        rw [Int.natAbs_mul]
        exact Nat.mul_le_mul hcoeff_abs (hcl r)
      calc (st.2 + _).natAbs
          ≤ st.2.natAbs + Int.natAbs (_ * _) := Int.natAbs_add_le _ _
        _ ≤ i * (2 * 4 ^ k * (6 * (precD + 1))) + 2 * 4 ^ k * (6 * (precD + 1)) :=
            Nat.add_le_add hinv.2 (hmul_le _)
        _ = (i + 1) * (2 * 4 ^ k * (6 * (precD + 1))) := by ring)
    hiter_size
    (fun req i st hi hinv => by
      set k := kFn req
      set precD := precDFn req
      have hpair : (encSt st).length = 2 * st.1 + st.2.natAbs.size + 2 := by
        simp only [encSt, length_encPair, encUnary_apply, List.length_replicate, length_encIntBin]
        omega
      rw [hpair, hinv.1]
      have hpow_k1 : k + 1 ≤ 2 ^ (k + 1) := Nat.lt_two_pow_self.le
      have hpow_p1 : precD + 1 ≤ 2 ^ (precD + 1) := Nat.lt_two_pow_self.le
      have hmag : st.2.natAbs < 2 ^ (3 * k + precD + 7) := by
        calc st.2.natAbs ≤ i * (2 * 4 ^ k * (6 * (precD + 1))) := hinv.2
          _ ≤ (k + 1) * (12 * 4 ^ k * (precD + 1)) := by
              have hle : i ≤ k + 1 := hi
              have h1 := Nat.mul_le_mul_right (2 * 4 ^ k * (6 * (precD + 1))) hle
              calc i * (2 * 4 ^ k * (6 * (precD + 1)))
                  ≤ (k + 1) * (2 * 4 ^ k * (6 * (precD + 1))) := h1
                _ = (k + 1) * (12 * 4 ^ k * (precD + 1)) := by ring
          _ ≤ 2 ^ (k + 1) * (16 * 4 ^ k * 2 ^ (precD + 1)) := by
              refine Nat.mul_le_mul hpow_k1 ?_
              refine Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) hpow_p1
          _ = 2 ^ (3 * k + precD + 6) := by
              rw [show (16 : ℕ) = 2 ^ 4 by norm_num, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul,
                ← pow_add, ← pow_add, ← pow_add]
              exact congrArg (2 ^ ·) (by omega)
          _ < 2 ^ (3 * k + precD + 7) := Nat.pow_lt_pow_right (by omega) (by omega)
      have hsz : st.2.natAbs.size ≤ 3 * k + precD + 7 := Nat.size_le.mpr hmag
      omega)).1
  have hfin := computableInPolyTime_simFinal D hgap q
  have hfinal := hiter.map_with
    (f := fun (req : List Bool) (st : ℕ × ℤ) =>
      let k := kFn req
      let precD := precDFn req
      let scaleD := 2 * (precD + 1)
      let w := D.witnessLength (unframe req)
      let numQ : ℚ := ((2 : ℚ) ^ w) * (st.2 : ℚ)
      let denQ : ℚ := ((4 : ℚ) ^ k) * (scaleD : ℚ)
      let rawInt : ℤ := Rat.floor (numQ / denQ + 1 / 2)
      let W : ℤ := (2 : ℤ) ^ w
      let clamped : ℤ := if rawInt < 0 then 0 else if W < rawInt then W else rawInt
      encRat (clamped : ℚ)) hfin
  convert hfinal using 1
  funext req
  simp only [simLogAncillaApprox, kFn, precDFn, OracleComp.interpret_bind,
    OracleComp.interpret_pure, OracleComp.interpret_iterate, map_eq_bind_pure_comp,
    Function.comp_def]
  simp only [Nat.add_comm 1 (dropFrame req).length,
    Nat.add_comm 1 (32 * (q.eval (unframe req).length + 1) ^ 2 * ((dropFrame req).length + 1))]

private theorem bernstein_spectrum_sandwich (D : InputGeneratedCircuitFamily) {c s : ℕ → ℚ}
    (hgap : HasInversePolyGap c s) {q : Polynomial ℕ}
    (hq : ∀ n : ℕ, 1 / (((q.eval n : ℕ) : ℝ) + 1) ≤ (c n : ℝ) - (s n : ℝ))
    (x : List Bool) (precDen : ℕ) :
    let k : ℕ := 32 * (q.eval x.length + 1) ^ 2 * (precDen + 1)
    let T : ℕ := (Rat.floor ((k : ℚ) * ((c x.length + s x.length) / 2))).toNat
    let hS := (D.isPositive_acceptOp x).isSymmetric
    let P (lam : ℝ) : ℝ :=
      ∑ j ∈ Finset.Icc (T + 1) k, (k.choose j : ℝ) * lam ^ j * (1 - lam) ^ (k - j)
    let S_exact : ℝ :=
      ∑ i : Fin (Module.finrank ℂ (Qubits (D.witnessLength x))), P (hS.eigenvalues rfl i)
    (countEigenvaluesGe (D.acceptOp x) hS (c x.length) : ℝ) -
        (1 / (4 * ((precDen : ℝ) + 1))) * (2 : ℝ) ^ D.witnessLength x ≤ S_exact ∧
    S_exact ≤ (countEigenvaluesGe (D.acceptOp x) hS (s x.length) : ℝ) +
        (1 / (4 * ((precDen : ℝ) + 1))) * (2 : ℝ) ^ D.witnessLength x := by
  dsimp only
  set k : ℕ := 32 * (q.eval x.length + 1) ^ 2 * (precDen + 1)
  set T : ℕ := (Rat.floor ((k : ℚ) * ((c x.length + s x.length) / 2))).toNat
  set w : ℕ := D.witnessLength x
  have hpos := D.isPositive_acceptOp x
  have hS := hpos.isSymmetric
  have hq1_pos : (0 : ℝ) < ((q.eval x.length : ℕ) : ℝ) + 1 := by positivity
  have hlam_bounds (i : Fin (Module.finrank ℂ (Qubits w))) :
      0 ≤ hS.eigenvalues rfl i ∧ hS.eigenvalues rfl i ≤ 1 := by
    refine ⟨hpos.nonneg_eigenvalues rfl i, ?_⟩
    rw [hS.eigenvalues_eq_re_inner rfl i]
    exact inputGenerated_re_inner_acceptOp_le_one D x _ ((hS.eigenvectorBasis rfl).norm_eq_one i)
  let P (lam : ℝ) : ℝ :=
    ∑ j ∈ Finset.Icc (T + 1) k, (k.choose j : ℝ) * lam ^ j * (1 - lam) ^ (k - j)
  let S_exact : ℝ := ∑ i : Fin (Module.finrank ℂ (Qubits w)), P (hS.eigenvalues rfl i)
  have hP_filter (lam : ℝ) :
      P lam = ∑ j ∈ (Finset.range (k + 1)).filter (fun j : ℕ => T < j),
        (k.choose j : ℝ) * lam ^ j * (1 - lam) ^ (k - j) := by
    dsimp only [P]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext j; simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_range]; omega
  set δ : ℝ := ((c x.length : ℝ) - (s x.length : ℝ)) / 2
  have hcs : (s x.length : ℝ) < (c x.length : ℝ) := hgap.lt x.length
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
  have hT_nonneg : 0 ≤ (k : ℚ) * ((c x.length + s x.length) / 2) := by
    have hs0 := hgap.nonneg_s x.length
    have hsc : s x.length ≤ c x.length := by exact_mod_cast hcs.le
    have hc0 : (0 : ℚ) ≤ c x.length := hs0.trans hsc
    positivity
  have hfl_nn : 0 ≤ Rat.floor ((k : ℚ) * ((c x.length + s x.length) / 2)) := by
    have hlt := lt_of_le_of_lt hT_nonneg (Rat.lt_floor_add_one _)
    have hZ : (0 : ℤ) < Rat.floor ((k : ℚ) * ((c x.length + s x.length) / 2)) + 1 := by
      exact_mod_cast hlt
    omega
  have hT_cast : (T : ℝ) = ((Rat.floor ((k : ℚ) * ((c x.length + s x.length) / 2)) : ℤ) : ℝ) := by
    dsimp only [T]
    have h1 : ((Int.toNat (Rat.floor ((k : ℚ) * ((c x.length + s x.length) / 2))) : ℕ) : ℤ) =
        Rat.floor ((k : ℚ) * ((c x.length + s x.length) / 2)) := Int.toNat_of_nonneg hfl_nn
    exact_mod_cast h1
  have hTc : (T : ℝ) ≤ (k : ℝ) * ((c x.length : ℝ) - δ) := by
    rw [hT_cast]
    have h1 : ((Rat.floor ((k : ℚ) * ((c x.length + s x.length) / 2)) : ℤ) : ℚ) ≤
        (k : ℚ) * ((c x.length + s x.length) / 2) := Rat.floor_le _
    have hR : (((Rat.floor ((k : ℚ) * ((c x.length + s x.length) / 2)) : ℤ) : ℚ) : ℝ) ≤
        (((k : ℚ) * ((c x.length + s x.length) / 2) : ℚ) : ℝ) := by exact_mod_cast h1
    push_cast at hR; dsimp only [δ]; linarith
  have hTs : (k : ℝ) * ((s x.length : ℝ) + δ) ≤ (T : ℝ) + 1 := by
    rw [hT_cast]
    have h1 : (k : ℚ) * ((c x.length + s x.length) / 2) <
        ((Rat.floor ((k : ℚ) * ((c x.length + s x.length) / 2)) : ℤ) : ℚ) + 1 := by
      simpa only [Int.cast_add, Int.cast_one] using Rat.lt_floor_add_one _
    have hR : (((k : ℚ) * ((c x.length + s x.length) / 2) : ℚ) : ℝ) <
        ((((Rat.floor ((k : ℚ) * ((c x.length + s x.length) / 2)) : ℤ) : ℚ) + 1 : ℚ) : ℝ) := by
      exact_mod_cast h1
    push_cast at hR; dsimp only [δ]; linarith
  have hexp_le : Real.exp (-2 * (k : ℝ) * δ ^ 2) ≤ 1 / (4 * ((precDen : ℝ) + 1)) := by
    have hδ_lb : 1 / (2 * (((q.eval x.length : ℕ) : ℝ) + 1)) ≤ δ := by
      have h1 := hq x.length
      have hhalf : 1 / (2 * (((q.eval x.length : ℕ) : ℝ) + 1)) =
          (1 / (((q.eval x.length : ℕ) : ℝ) + 1)) / 2 := by field_simp [hq1_pos.ne']
      dsimp only [δ]; linarith
    have h2kd : 16 * ((precDen : ℝ) + 1) ≤ 2 * (k : ℝ) * δ ^ 2 := by
      have hkR : (k : ℝ) = 32 * ((((q.eval x.length : ℕ) : ℝ) + 1) ^ 2) * ((precDen : ℝ) + 1) := by
        dsimp only [k]; push_cast; ring
      have hsq : (1 / (2 * (((q.eval x.length : ℕ) : ℝ) + 1))) ^ 2 ≤ δ ^ 2 := by
        nlinarith [show (0 : ℝ) ≤ 1 / (2 * (((q.eval x.length : ℕ) : ℝ) + 1)) by positivity]
      have hmul : 2 * (k : ℝ) * (1 / (2 * (((q.eval x.length : ℕ) : ℝ) + 1))) ^ 2 =
          16 * ((precDen : ℝ) + 1) := by rw [hkR]; field_simp [hq1_pos.ne']; ring
      nlinarith
    have hexp_u : 4 * ((precDen : ℝ) + 1) ≤ Real.exp (2 * (k : ℝ) * δ ^ 2) := by
      have h1 := Real.add_one_le_exp (2 * (k : ℝ) * δ ^ 2); linarith
    rw [show -2 * (k : ℝ) * δ ^ 2 = -(2 * (k : ℝ) * δ ^ 2) by ring, Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) hexp_u
  have hP_Icc (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) : 0 ≤ P lam ∧ P lam ≤ 1 := by
    constructor
    · exact Finset.sum_nonneg fun j _ => by positivity
    · calc P lam ≤ ∑ j ∈ Finset.range (k + 1),
              (k.choose j : ℝ) * lam ^ j * (1 - lam) ^ (k - j) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => by
              simp only [Finset.mem_Icc, Finset.mem_range] at hj ⊢; omega)
              (fun j _ _ => by positivity)
        _ = (lam + (1 - lam)) ^ k := by
            rw [add_pow]; refine Finset.sum_congr rfl fun j _ => by ring
        _ = 1 := by ring_nf
  have hdim_eq : (Module.finrank ℂ (Qubits w) : ℝ) = (2 : ℝ) ^ w := by simp [Qubits]
  constructor
  · rw [countEigenvaluesGe_eq_card]
    have hsub : ∑ i ∈ Finset.univ.filter (fun i => (c x.length : ℝ) ≤ hS.eigenvalues rfl i),
          P (hS.eigenvalues rfl i) ≤ S_exact :=
      Finset.sum_le_univ_sum_of_nonneg fun i => (hP_Icc _ (hlam_bounds i).1 (hlam_bounds i).2).1
    have hcard_le : ((Finset.univ.filter (fun i => (c x.length : ℝ) ≤ hS.eigenvalues rfl i)).card :
        ℝ) ≤ (2 : ℝ) ^ w := by
      rw [← hdim_eq]
      have h1 : (Finset.univ.filter (fun i => (c x.length : ℝ) ≤ hS.eigenvalues rfl i)).card ≤
          Module.finrank ℂ (Qubits w) := by
        simpa using Finset.card_le_univ (Finset.univ.filter (fun i =>
          (c x.length : ℝ) ≤ hS.eigenvalues rfl i))
      exact_mod_cast h1
    have hterm_ge :
        ((Finset.univ.filter (fun i => (c x.length : ℝ) ≤ hS.eigenvalues rfl i)).card : ℝ) *
          (1 - 1 / (4 * ((precDen : ℝ) + 1))) ≤
        ∑ i ∈ Finset.univ.filter (fun i => (c x.length : ℝ) ≤ hS.eigenvalues rfl i),
          P (hS.eigenvalues rfl i) := by
      calc _ = ∑ _i ∈ Finset.univ.filter (fun i => (c x.length : ℝ) ≤ hS.eigenvalues rfl i),
                (1 - 1 / (4 * ((precDen : ℝ) + 1))) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ _ := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hci : (c x.length : ℝ) ≤ hS.eigenvalues rfl i := (Finset.mem_filter.mp hi).2
            rw [hP_filter]
            have h1 := strongAmplify_eigenvalue_ge (hlam_bounds i).1 (hlam_bounds i).2 hδ_pos.le
              (hTc.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg k)))
            linarith
    have hfrac_nn : (0 : ℝ) ≤ 1 / (4 * ((precDen : ℝ) + 1)) := by positivity
    nlinarith
  · rw [countEigenvaluesGe_eq_card]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i => (s x.length : ℝ) ≤ hS.eigenvalues rfl i)]
    have h1 : ∑ i ∈ Finset.univ.filter (fun i => (s x.length : ℝ) ≤ hS.eigenvalues rfl i),
          P (hS.eigenvalues rfl i) ≤
        ((Finset.univ.filter (fun i => (s x.length : ℝ) ≤ hS.eigenvalues rfl i)).card : ℝ) := by
      calc _ ≤ ∑ _i ∈ Finset.univ.filter (fun i => (s x.length : ℝ) ≤ hS.eigenvalues rfl i),
                (1 : ℝ) :=
            Finset.sum_le_sum fun i _ => (hP_Icc _ (hlam_bounds i).1 (hlam_bounds i).2).2
        _ = _ := by simp
    have h2 : ∑ i ∈ Finset.univ.filter (fun i => ¬ (s x.length : ℝ) ≤ hS.eigenvalues rfl i),
          P (hS.eigenvalues rfl i) ≤ (1 / (4 * ((precDen : ℝ) + 1))) * (2 : ℝ) ^ w := by
      calc _ ≤ ∑ _i ∈ Finset.univ.filter (fun i => ¬ (s x.length : ℝ) ≤ hS.eigenvalues rfl i),
                (1 / (4 * ((precDen : ℝ) + 1))) := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hlt : hS.eigenvalues rfl i < (s x.length : ℝ) :=
              not_le.mp (Finset.mem_filter.mp hi).2
            rw [hP_filter]
            have hge := strongAmplify_eigenvalue_le (hlam_bounds i).1 (hlam_bounds i).2 hδ_pos.le
              ((mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg k)).trans hTs)
            linarith
        _ = ((Finset.univ.filter (fun i => ¬ (s x.length : ℝ) ≤ hS.eigenvalues rfl i)).card : ℝ) *
              (1 / (4 * ((precDen : ℝ) + 1))) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 : ℝ) ^ w * (1 / (4 * ((precDen : ℝ) + 1))) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [← hdim_eq]
            have hle : (Finset.univ.filter (fun i =>
                ¬ (s x.length : ℝ) ≤ hS.eigenvalues rfl i)).card ≤ Module.finrank ℂ (Qubits w) := by
              simpa using Finset.card_le_univ (Finset.univ.filter (fun i =>
                ¬ (s x.length : ℝ) ≤ hS.eigenvalues rfl i))
            exact_mod_cast hle
        _ = (1 / (4 * ((precDen : ℝ) + 1))) * (2 : ℝ) ^ w := mul_comm _ _
    linarith

private theorem cheb_term_err_bound (D : InputGeneratedCircuitFamily)
    (O : Unit × List Bool → List Bool)
    (hO : AdmissibleOracle encApproxQuery (ValidDQC1Trace (chebWalkFamily D)) O)
    (x : List Bool) (k T precD d : ℕ) :
    let hS := (D.isPositive_acceptOp x).isSymmetric
    let scaleD : ℕ := 2 * (precD + 1)
    let reply := (O ((), encApproxQuery (encPair encBits encUnary (x, d), precD))).take
      (3 * precD + 16)
    let raw := Rat.floor ((scaleD : ℚ) * (2 * decodeRat reply - 1))
    let term : ℤ :=
      (bernChebIntCoeffs k (T + 1)).getD d 0 * clampInt (6 * ((precD + 1 : ℕ) : ℤ)) raw
    let μd : ℝ := (∑ i : Fin (Module.finrank ℂ (Qubits (D.witnessLength x))),
      (Polynomial.Chebyshev.T ℝ (d : ℤ)).eval (2 * hS.eigenvalues rfl i - 1)) /
        (2 : ℝ) ^ (D.witnessLength x)
    |((term : ℝ) / ((4 : ℝ) ^ k * (scaleD : ℝ))) -
        (bernChebRatCoeff k (T + 1) d : ℝ) * μd| ≤
      |(bernChebRatCoeff k (T + 1) d : ℝ)| * (5 / (2 * ((precD : ℝ) + 1))) := by
  intro hS scaleD reply raw term μd
  set w : ℕ := D.witnessLength x
  have hscD_pos : (0 : ℝ) < (scaleD : ℝ) := by exact_mod_cast (show 0 < scaleD by omega)
  have h4k_pos : (0 : ℝ) < (4 : ℝ) ^ k := by positivity
  have h2w_pos : (0 : ℝ) < (2 : ℝ) ^ w := by positivity
  have hμ_abs : |μd| ≤ 1 := by
    dsimp only [μd]
    rw [abs_div, abs_of_pos h2w_pos, div_le_one h2w_pos]
    calc |∑ i : Fin (Module.finrank ℂ (Qubits w)),
            (Polynomial.Chebyshev.T ℝ (d : ℤ)).eval (2 * hS.eigenvalues rfl i - 1)|
        ≤ ∑ i : Fin (Module.finrank ℂ (Qubits w)),
            |(Polynomial.Chebyshev.T ℝ (d : ℤ)).eval (2 * hS.eigenvalues rfl i - 1)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin (Module.finrank ℂ (Qubits w)), (1 : ℝ) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hlo : 0 ≤ hS.eigenvalues rfl i :=
            (D.isPositive_acceptOp x).nonneg_eigenvalues rfl i
          have hhi : hS.eigenvalues rfl i ≤ 1 := by
            rw [hS.eigenvalues_eq_re_inner rfl i]
            exact inputGenerated_re_inner_acceptOp_le_one D x _
              ((hS.eigenvectorBasis rfl).norm_eq_one i)
          have hu1 : -1 ≤ 2 * hS.eigenvalues rfl i - 1 := by linarith
          have hu2 : 2 * hS.eigenvalues rfl i - 1 ≤ 1 := by linarith
          rw [← Real.cos_arccos hu1 hu2, Polynomial.Chebyshev.T_real_cos]
          exact Real.abs_cos_le_one _
      _ = (2 : ℝ) ^ w := by simp [Qubits]
  have hv := admissibleOracle_iff.mp hO (encPair encBits encUnary (x, d), precD)
  have hlen := length_encRat_validDQC1Trace_le hv
  rw [validDQC1Trace_iff] at hv
  obtain ⟨est, hOeq, _, hdist⟩ := hv
  rw [normTrace_chebWalkFamily D x d] at hdist
  have hnorm_eq : (1 + (∑ i, (Polynomial.Chebyshev.T ℝ (d : ℤ)).eval
      (2 * hS.eigenvalues rfl i - 1)) / (2 : ℝ) ^ w) / 2 = (1 + μd) / 2 := rfl
  rw [hnorm_eq] at hdist
  have h2est_err : |(2 * (est : ℝ) - 1) - μd| ≤ 2 / ((precD : ℝ) + 1) := by
    have h1 : (2 * (est : ℝ) - 1) - μd = 2 * ((est : ℝ) - (1 + μd) / 2) := by ring
    have h2 : 2 * (1 / ((precD : ℝ) + 1)) = 2 / ((precD : ℝ) + 1) := by ring
    rw [h1, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have h2est_abs : |2 * (est : ℝ) - 1| ≤ 3 := by
    have hpd_ge : (1 : ℝ) ≤ (precD : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) precD]
    have hinv : 2 / ((precD : ℝ) + 1) ≤ 2 := by rw [div_le_iff₀ (by positivity)]; linarith
    have htri : |2 * (est : ℝ) - 1| ≤ |(2 * (est : ℝ) - 1) - μd| + |μd| := by
      simpa using abs_add_le ((2 * (est : ℝ) - 1) - μd) μd
    linarith [hμ_abs]
  set raw_d : ℤ := Rat.floor ((scaleD : ℚ) * (2 * est - 1))
  have hscR : (scaleD : ℝ) = 2 * ((precD : ℝ) + 1) := by dsimp only [scaleD]; push_cast; ring
  have hfl_le : (raw_d : ℝ) ≤ (scaleD : ℝ) * (2 * (est : ℝ) - 1) := by
    have : ((raw_d : ℤ) : ℚ) ≤ (scaleD : ℚ) * (2 * est - 1) := Rat.floor_le _
    have hR : (((raw_d : ℤ) : ℚ) : ℝ) ≤ (((scaleD : ℚ) * (2 * est - 1) : ℚ) : ℝ) := by
      exact_mod_cast this
    push_cast at hR; exact hR
  have hfl_gt : (scaleD : ℝ) * (2 * (est : ℝ) - 1) < (raw_d : ℝ) + 1 := by
    have : (scaleD : ℚ) * (2 * est - 1) < ((raw_d : ℤ) : ℚ) + 1 := by
      simpa only [Int.cast_add, Int.cast_one] using
        Rat.lt_floor_add_one ((scaleD : ℚ) * (2 * est - 1))
    have hR : (((scaleD : ℚ) * (2 * est - 1) : ℚ) : ℝ) <
        ((((raw_d : ℤ) : ℚ) + 1 : ℚ) : ℝ) := by exact_mod_cast this
    push_cast at hR; exact hR
  have hraw_abs : |raw_d| ≤ 6 * ((precD + 1 : ℕ) : ℤ) := by
    have hsc_abs : |(scaleD : ℝ) * (2 * (est : ℝ) - 1)| ≤ 6 * ((precD : ℝ) + 1) := by
      rw [abs_mul, abs_of_pos hscD_pos, hscR]
      nlinarith [show (0 : ℝ) < (precD : ℝ) + 1 by positivity]
    have hsc_le := abs_le.mp hsc_abs
    rw [abs_le]
    constructor
    · by_contra hlt; push Not at hlt
      have h1 : raw_d + 1 ≤ -(6 * ((precD + 1 : ℕ) : ℤ)) := by omega
      have h1R : (raw_d : ℝ) + 1 ≤ -(6 * ((precD : ℝ) + 1)) := by
        have : ((raw_d + 1 : ℤ) : ℝ) ≤ ((-(6 * ((precD + 1 : ℕ) : ℤ)) : ℤ) : ℝ) := by
          exact_mod_cast h1
        push_cast at this; linarith
      linarith
    · have h1R : (raw_d : ℝ) ≤ ((6 * ((precD + 1 : ℕ) : ℤ) : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast h1R
  have hreply_eq : decodeRat reply = est := by
    dsimp only [reply] at *
    rw [List.take_of_length_le hlen, hOeq, decodeRat_encRat]
  have hterm_eq : (term : ℝ) / ((4 : ℝ) ^ k * (scaleD : ℝ)) =
      (bernChebRatCoeff k (T + 1) d : ℝ) * ((raw_d : ℝ) / (scaleD : ℝ)) := by
    have hcl : clampInt (6 * ((precD + 1 : ℕ) : ℤ)) raw_d = raw_d :=
      clampInt_eq_of_abs_le hraw_abs
    have ht : term = (bernChebIntCoeffs k (T + 1)).getD d 0 * raw_d := by
      dsimp only [term, raw]; rw [hreply_eq, hcl]
    rw [ht, cast_bernChebRatCoeff]; push_cast
    field_simp [h4k_pos.ne', hscD_pos.ne']
  have hround : |(raw_d : ℝ) / (scaleD : ℝ) - (2 * (est : ℝ) - 1)| ≤ 1 / (scaleD : ℝ) := by
    rw [abs_le]
    constructor
    · rw [le_sub_iff_add_le, le_div_iff₀ hscD_pos]
      have : (-(1 / (scaleD : ℝ)) + (2 * (est : ℝ) - 1)) * (scaleD : ℝ) =
          -1 + (scaleD : ℝ) * (2 * (est : ℝ) - 1) := by field_simp [hscD_pos.ne']
      linarith
    · rw [sub_le_iff_le_add, div_le_iff₀ hscD_pos]
      have : (1 / (scaleD : ℝ) + (2 * (est : ℝ) - 1)) * (scaleD : ℝ) =
          1 + (scaleD : ℝ) * (2 * (est : ℝ) - 1) := by field_simp [hscD_pos.ne']
      linarith
  have htot : |(raw_d : ℝ) / (scaleD : ℝ) - μd| ≤ 5 / (2 * ((precD : ℝ) + 1)) := by
    calc |(raw_d : ℝ) / (scaleD : ℝ) - μd|
        = |((raw_d : ℝ) / (scaleD : ℝ) - (2 * (est : ℝ) - 1)) + ((2 * (est : ℝ) - 1) - μd)| :=
            by ring_nf
      _ ≤ |(raw_d : ℝ) / (scaleD : ℝ) - (2 * (est : ℝ) - 1)| + |(2 * (est : ℝ) - 1) - μd| :=
            abs_add_le _ _
      _ ≤ 1 / (scaleD : ℝ) + 2 / ((precD : ℝ) + 1) := add_le_add hround h2est_err
      _ = 5 / (2 * ((precD : ℝ) + 1)) := by
          have hpd1 : (precD : ℝ) + 1 ≠ 0 := by positivity
          rw [hscR]; field_simp [hpd1]; ring
  rw [hterm_eq, ← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left htot (abs_nonneg _)

/-- **Correctness of `simLogAncillaApprox`**: against any admissible `ValidDQC1Trace
(chebWalkFamily D)` oracle `O`, `simLogAncillaApprox D c s q (encApproxQuery (x, precDen))`
returns a valid `ValidLogAncillaApprox D c s` reply. -/
theorem simLogAncillaApprox_valid (D : InputGeneratedCircuitFamily) {c s : ℕ → ℚ}
    (hgap : HasInversePolyGap c s) {q : Polynomial ℕ}
    (hq : ∀ n : ℕ, 1 / (((q.eval n : ℕ) : ℝ) + 1) ≤ (c n : ℝ) - (s n : ℝ))
    (O : Unit × List Bool → List Bool)
    (hO : AdmissibleOracle encApproxQuery (ValidDQC1Trace (chebWalkFamily D)) O)
    (x : List Bool) (precDen : ℕ) :
    ValidLogAncillaApprox D c s (x, precDen)
      (Id.run (OracleComp.interpret (m := Id) O
        (simLogAncillaApprox D c s q (encApproxQuery (x, precDen))))) := by
  set req := encApproxQuery (x, precDen)
  have huf : unframe req = x := by simp [req]
  have hdf : (dropFrame req).length = precDen := by simp [req, encUnary_apply]
  set k : ℕ := 32 * (q.eval x.length + 1) ^ 2 * (precDen + 1)
  set T : ℕ := (Rat.floor ((k : ℚ) * ((c x.length + s x.length) / 2))).toNat
  set precD : ℕ := 20 * (k + 1) * (precDen + 1)
  set scaleD : ℕ := 2 * (precD + 1)
  set w : ℕ := D.witnessLength x
  have hcs : (s x.length : ℝ) < (c x.length : ℝ) := hgap.lt x.length
  have hscD_pos : (0 : ℝ) < (scaleD : ℝ) := by exact_mod_cast (show 0 < scaleD by omega)
  have h4k_pos : (0 : ℝ) < (4 : ℝ) ^ k := by positivity
  have h2w_pos : (0 : ℝ) < (2 : ℝ) ^ w := by positivity
  let termAt (d : ℕ) : ℤ :=
    let reply := (O ((), encApproxQuery (encPair encBits encUnary (x, d), precD))).take
      (3 * precD + 16)
    let raw := Rat.floor ((scaleD : ℚ) * (2 * decodeRat reply - 1))
    (bernChebIntCoeffs k (T + 1)).getD d 0 * clampInt (6 * ((precD + 1 : ℕ) : ℤ)) raw
  -- Track the Id-interpreted iteration state
  have hiter_eq : ∀ j ≤ k + 1,
      Id.run (OracleComp.interpret (m := Id) O
        (OracleComp.iterate j (chebSimStep c s q req) (0, 0))) =
      (j, ∑ d ∈ Finset.range j, termAt d) := by
    intro j hj
    induction j with
    | zero => simp [OracleComp.iterate_zero, OracleComp.interpret_pure]
    | succ j ih =>
      rw [OracleComp.iterate_succ, OracleComp.interpret_bind]
      change Id.run (OracleComp.interpret (m := Id) O
        (chebSimStep c s q req
          (Id.run (OracleComp.interpret (m := Id) O
            (OracleComp.iterate j (chebSimStep c s q req) (0, 0)))))) = _
      rw [ih (by omega)]
      have hstep : Id.run (OracleComp.interpret (m := Id) O
          (chebSimStep c s q req (j, ∑ d ∈ Finset.range j, termAt d))) =
          (j + 1, (∑ d ∈ Finset.range j, termAt d) + termAt j) := by
        simp only [chebSimStep, huf, hdf, OracleComp.interpret_bind, OracleComp.interpret_map,
          OracleComp.interpret_query, OracleComp.interpret_pure]
        rfl
      rw [hstep, Finset.sum_range_succ]
  set acc : ℤ := ∑ d ∈ Finset.range (k + 1), termAt d
  set rQ : ℚ := (((2 : ℚ) ^ w) * (acc : ℚ)) / (((4 : ℚ) ^ k) * (scaleD : ℚ))
  set rawInt : ℤ := Rat.floor (rQ + 1 / 2)
  set W : ℤ := (2 : ℤ) ^ w
  set clamped : ℤ := if rawInt < 0 then 0 else if W < rawInt then W else rawInt
  have hsim_eq : Id.run (OracleComp.interpret (m := Id) O (simLogAncillaApprox D c s q req)) =
      encRat (clamped : ℚ) := by
    have h1 : Id.run (OracleComp.interpret (m := Id) O (simLogAncillaApprox D c s q req)) =
        let st := Id.run (OracleComp.interpret (m := Id) O
          (OracleComp.iterate (k + 1) (chebSimStep c s q req) (0, 0)))
        let numQ : ℚ := ((2 : ℚ) ^ w) * (st.2 : ℚ)
        let denQ : ℚ := ((4 : ℚ) ^ k) * (scaleD : ℚ)
        let ri : ℤ := Rat.floor (numQ / denQ + 1 / 2)
        let cl : ℤ := if ri < 0 then 0 else if W < ri then W else ri
        encRat (cl : ℚ) := by
      simp only [simLogAncillaApprox, huf, hdf, OracleComp.interpret_bind,
        OracleComp.interpret_pure]
      rw [Nat.add_comm 1 precDen,
        show 1 + 32 * (q.eval x.length + 1) ^ 2 * (precDen + 1) = k + 1 from Nat.add_comm 1 k]
      rfl
    rw [h1, hiter_eq (k + 1) le_rfl]
  rw [hsim_eq, validLogAncillaApprox_iff]
  refine ⟨(clamped : ℚ), rfl, by simp only [Rat.den_intCast]; omega, ?_⟩
  -- Spectral analysis of D.acceptOp x
  set hS := (D.isPositive_acceptOp x).isSymmetric
  let P (lam : ℝ) : ℝ :=
    ∑ j ∈ Finset.Icc (T + 1) k, (k.choose j : ℝ) * lam ^ j * (1 - lam) ^ (k - j)
  let S_exact : ℝ := ∑ i : Fin (Module.finrank ℂ (Qubits w)), P (hS.eigenvalues rfl i)
  obtain ⟨hS_lo, hS_hi⟩ := bernstein_spectrum_sandwich D hgap hq x precDen
  have hS_lo' : (countEigenvaluesGe (D.acceptOp x) hS (c x.length) : ℝ) -
      (1 / (4 * ((precDen : ℝ) + 1))) * (2 : ℝ) ^ w ≤ S_exact := hS_lo
  have hS_hi' : S_exact ≤ (countEigenvaluesGe (D.acceptOp x) hS (s x.length) : ℝ) +
      (1 / (4 * ((precDen : ℝ) + 1))) * (2 : ℝ) ^ w := hS_hi
  let μ (d : ℕ) : ℝ :=
    (∑ i : Fin (Module.finrank ℂ (Qubits w)),
      (Polynomial.Chebyshev.T ℝ (d : ℤ)).eval (2 * hS.eigenvalues rfl i - 1)) / (2 : ℝ) ^ w
  have hS_cheb : S_exact = (2 : ℝ) ^ w *
      ∑ d ∈ Finset.range (k + 1), (bernChebRatCoeff k (T + 1) d : ℝ) * μ d := by
    have hP_eq (i : Fin (Module.finrank ℂ (Qubits w))) :
        P (hS.eigenvalues rfl i) =
          ∑ d ∈ Finset.range (k + 1),
            (bernChebRatCoeff k (T + 1) d : ℝ) *
              (Polynomial.Chebyshev.T ℝ (d : ℤ)).eval (2 * hS.eigenvalues rfl i - 1) := by
      have h1 := eval_bernChebRatCoeff k (T + 1) (2 * hS.eigenvalues rfl i - 1)
      have ha : (1 + (2 * hS.eigenvalues rfl i - 1)) / 2 = hS.eigenvalues rfl i := by ring
      have hb : (1 - (2 * hS.eigenvalues rfl i - 1)) / 2 = 1 - hS.eigenvalues rfl i := by ring
      rw [ha, hb] at h1
      exact h1.symm
    dsimp only [S_exact, μ]
    simp_rw [hP_eq]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← Finset.mul_sum]
    field_simp [h2w_pos.ne']
  have hterm_err : ∀ d ∈ Finset.range (k + 1),
      |((termAt d : ℝ) / ((4 : ℝ) ^ k * (scaleD : ℝ))) -
          (bernChebRatCoeff k (T + 1) d : ℝ) * μ d| ≤
        |(bernChebRatCoeff k (T + 1) d : ℝ)| * (5 / (2 * ((precD : ℝ) + 1))) :=
    fun d _ => cheb_term_err_bound D O hO x k T precD d
  have hrQ_err : |(rQ : ℝ) - S_exact| ≤ (1 / (4 * ((precDen : ℝ) + 1))) * (2 : ℝ) ^ w := by
    have hrQ_eq : (rQ : ℝ) = (2 : ℝ) ^ w *
        ∑ d ∈ Finset.range (k + 1), (termAt d : ℝ) / ((4 : ℝ) ^ k * (scaleD : ℝ)) := by
      dsimp only [rQ, acc]
      push_cast
      rw [← Finset.sum_div]
      field_simp [h4k_pos.ne', hscD_pos.ne']
    rw [hrQ_eq, hS_cheb, ← mul_sub, abs_mul, abs_of_pos h2w_pos, ← Finset.sum_sub_distrib]
    have hsum_err :
        |∑ d ∈ Finset.range (k + 1),
            ((termAt d : ℝ) / ((4 : ℝ) ^ k * (scaleD : ℝ)) -
              (bernChebRatCoeff k (T + 1) d : ℝ) * μ d)| ≤
        1 / (4 * ((precDen : ℝ) + 1)) := by
      calc |∑ d ∈ Finset.range (k + 1), _|
          ≤ ∑ d ∈ Finset.range (k + 1),
              |(termAt d : ℝ) / ((4 : ℝ) ^ k * (scaleD : ℝ)) -
                (bernChebRatCoeff k (T + 1) d : ℝ) * μ d| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ d ∈ Finset.range (k + 1),
              |(bernChebRatCoeff k (T + 1) d : ℝ)| * (5 / (2 * ((precD : ℝ) + 1))) :=
            Finset.sum_le_sum hterm_err
        _ = (∑ d ∈ Finset.range (k + 1), |(bernChebRatCoeff k (T + 1) d : ℝ)|) *
              (5 / (2 * ((precD : ℝ) + 1))) := (Finset.sum_mul _ _ _).symm
        _ ≤ (2 * ((k : ℝ) + 1)) * (5 / (2 * ((precD : ℝ) + 1))) :=
            mul_le_mul_of_nonneg_right (sum_abs_bernChebRatCoeff_le k (T + 1)) (by positivity)
        _ ≤ 1 / (4 * ((precDen : ℝ) + 1)) := by
            have hprecD_ge : 20 * ((k : ℝ) + 1) * ((precDen : ℝ) + 1) ≤ (precD : ℝ) + 1 := by
              dsimp only [precD]; push_cast; linarith
            have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
            have hpD1_pos : (0 : ℝ) < (precD : ℝ) + 1 := by positivity
            have hsimpl : (2 * ((k : ℝ) + 1)) * (5 / (2 * ((precD : ℝ) + 1))) =
                5 * ((k : ℝ) + 1) / ((precD : ℝ) + 1) := by field_simp [hpD1_pos.ne']
            rw [hsimpl, div_le_div_iff₀ hpD1_pos (by positivity)]
            nlinarith
    calc (2 : ℝ) ^ w * |∑ d ∈ Finset.range (k + 1), _|
        ≤ (2 : ℝ) ^ w * (1 / (4 * ((precDen : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_left hsum_err h2w_pos.le
      _ = (1 / (4 * ((precDen : ℝ) + 1))) * (2 : ℝ) ^ w := mul_comm _ _
  -- Apply integer-rounding sandwich lemma!
  have hab : countEigenvaluesGe (D.acceptOp x) hS (c x.length) ≤
      countEigenvaluesGe (D.acceptOp x) hS (s x.length) :=
    countEigenvaluesGe_anti (D.acceptOp x) hS hcs.le
  have hbW : countEigenvaluesGe (D.acceptOp x) hS (s x.length) ≤ 2 ^ w := by
    have h1 := countEigenvaluesGe_le_finrank (D.acceptOp x) hS (s x.length)
    simpa [Qubits] using h1
  have hrQ_bounds := abs_sub_le_iff.mp hrQ_err
  have hpd1_pos : (0 : ℝ) < (precDen : ℝ) + 1 := by positivity
  have hqtr : (1 / (4 * ((precDen : ℝ) + 1))) * (2 : ℝ) ^ w +
      (1 / (4 * ((precDen : ℝ) + 1))) * (2 : ℝ) ^ w =
      (1 / (2 * ((precDen : ℝ) + 1))) * (2 : ℝ) ^ w := by field_simp [hpd1_pos.ne']; ring
  have hlo_r : (countEigenvaluesGe (D.acceptOp x) hS (c x.length) : ℝ) -
      (1 / (2 * ((precDen : ℝ) + 1))) * (2 : ℝ) ^ w ≤ (rQ : ℝ) := by linarith
  have hhi_r : (rQ : ℝ) ≤ (countEigenvaluesGe (D.acceptOp x) hS (s x.length) : ℝ) +
      (1 / (2 * ((precDen : ℝ) + 1))) * (2 : ℝ) ^ w := by linarith
  obtain ⟨y, hy, hdist⟩ := exists_mem_Icc_abs_round_le hab hbW
    (E := (1 / (2 * ((precDen : ℝ) + 1))) * (2 : ℝ) ^ w) (by positivity) rQ hlo_r hhi_r
  refine ⟨y, (D.mem_sharpBQPInterval (c := c) (s := s)).mpr hy, ?_⟩
  have hcl_eq : clamped =
      (if Rat.floor (rQ + 1 / 2) < 0 then 0
       else if ((2 ^ w : ℕ) : ℤ) < Rat.floor (rQ + 1 / 2) then ((2 ^ w : ℕ) : ℤ)
       else Rat.floor (rQ + 1 / 2)) := by
    dsimp only [clamped, rawInt, W]
    rw [Nat.cast_pow, Nat.cast_ofNat]
  rw [Rat.cast_intCast, hcl_eq]
  have h2E : 2 * ((1 / (2 * ((precDen : ℝ) + 1))) * (2 : ℝ) ^ w) =
      (1 / ((precDen : ℝ) + 1)) * (2 : ℝ) ^ w := by field_simp [hpd1_pos.ne']
  exact hdist.trans_eq h2E

end ChebyshevOracleSimulator

/-! ### Part 3: Theorem 4 Main Results (`BPP^A = BPP^{DQC₁}` and `DQC₁` Collapse Criterion) -/

section Theorem4Main

private theorem length_encRat_clamp_le (w : ℕ) (r : ℤ) :
    (encRat ((if r < 0 then 0 else if (2 : ℤ) ^ w < r then (2 : ℤ) ^ w else r : ℤ) : ℚ)).length ≤
      2 * w + 16 := by
  set z : ℤ := if r < 0 then 0 else if (2 : ℤ) ^ w < r then (2 : ℤ) ^ w else r
  have hW0 : (0 : ℤ) ≤ (2 : ℤ) ^ w := by positivity
  have hz0 : 0 ≤ z := by dsimp only [z]; split_ifs <;> omega
  have hzW : z ≤ (2 : ℤ) ^ w := by dsimp only [z]; split_ifs <;> omega
  have habs : |((z : ℚ) : ℝ)| ≤ 2 * (2 : ℝ) ^ w := by
    have h1 : (0 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz0
    have h2 : (z : ℝ) ≤ (2 : ℝ) ^ w := by exact_mod_cast hzW
    rw [Rat.cast_intCast, abs_of_nonneg h1]; linarith
  have hden : (z : ℚ).den ≤ 2 * (0 + 1) := by simp only [Rat.den_intCast]; omega
  exact length_encRat_le_of_abs_le habs hden

private theorem simLogAncillaApprox_support_length_le (D : InputGeneratedCircuitFamily)
    (c s : ℕ → ℚ) (q : Polynomial ℕ) (req ans : List Bool)
    (hans : ans ∈ OracleComp.support
      (OracleComp.interpret ProbOracleComp.query (simLogAncillaApprox D c s q req))) :
    ans.length ≤ 2 * D.witnessLength (unframe req) + 16 := by
  simp only [simLogAncillaApprox, OracleComp.support, OracleComp.interpret_bind,
    OracleComp.interpret_pure, OracleComp.supportWith_bind, OracleComp.supportWith_pure,
    Set.mem_iUnion, Set.mem_singleton_iff] at hans
  rcases hans with ⟨st, _, hans_eq⟩
  rw [hans_eq]
  exact length_encRat_clamp_le (D.witnessLength (unframe req)) _

/-- **Theorem 4 (reverse inclusion, `BPP^A ⊆ BPP^{DQC₁}`, `main.tex:397-441`)**: for every
log-ancilla input-generated circuit family `D` and inverse-polynomial gap `(c, s)`, every promise
problem in `PromiseBPPWithOracle` relative to `ValidLogAncillaApprox D c s` belongs to
`PromiseBPPWithDQC1 enc` (via `chebWalkFamily D`). -/
theorem theorem4_BPP_oracle_subset_BPP_DQC1 {α : Type} {enc : α ↪ List Bool}
    (D : InputGeneratedCircuitFamily) (hlog : D.IsLogAncilla) {c s : ℕ → ℚ}
    (hgap : HasInversePolyGap c s) :
    PromiseBPPWithOracle enc encApproxQuery (ValidLogAncillaApprox D c s) ⊆
      PromiseBPPWithDQC1 enc := by
  intro Q hQ
  rw [mem_PromiseBPPWithDQC1]
  refine ⟨chebWalkFamily D, chebWalkFamily_isLogAncilla hlog, ?_⟩
  obtain ⟨q, hq⟩ := hgap.exists_gap
  obtain ⟨fw, hfw_pb, hfw_le⟩ := D.computableInPolyTime_witnessLength.polyBounded_length
  obtain ⟨cw, dw, hcw⟩ := polynomiallyBounded_iff_le.mp hfw_pb
  have hw_le (z : List Bool) : D.witnessLength z ≤ cw * (z.length + 1) ^ dw :=
    (show D.witnessLength z ≤ fw z.length by simpa [encUnary_apply] using hfw_le z).trans
      (hcw z.length)
  let res : ℕ → ℕ := fun n => 2 * (cw * (n + 1) ^ dw) + 16
  have hres : PolynomiallyBounded res :=
    polynomiallyBounded_iff_le.mpr ⟨2 * cw + 16, dw, fun n => by
      have hpow1 : 1 ≤ (n + 1) ^ dw := Nat.one_le_pow _ _ (by omega)
      dsimp only [res]; nlinarith⟩
  refine PromiseBPPWithOracle_of_detHandler (simLogAncillaApprox D c s q)
    (isOraclePPTOn_simLogAncillaApprox D hgap q) hres (fun req ans hans => ?_)
    (fun O hO p => by
      rcases p with ⟨x, precDen⟩
      exact simLogAncillaApprox_valid D hgap hq O hO x precDen) hQ
  have hlen1 := simLogAncillaApprox_support_length_le D c s q req ans hans
  have huf_le : (unframe req).length ≤ req.length := length_unframe_le req
  have hw_req : D.witnessLength (unframe req) ≤ cw * (req.length + 1) ^ dw :=
    (hw_le (unframe req)).trans (Nat.mul_le_mul_left cw (Nat.pow_le_pow_left (by omega) dw))
  dsimp only [res]; omega

/-- **Theorem 4 (`thm:DQC1-eq`, `main.tex:397-478`)**: `PromiseBPPWithDQC1 enc` equals the union of
`PromiseBPPWithOracle` over all additive-error `#BQP` counting oracles for log-ancilla
input-generated circuit families `D` with inverse-polynomial gap `(c, s)`. -/
theorem theorem4_BPP_oracle_eq_BPP_DQC1 {α : Type} (enc : α ↪ List Bool) :
    PromiseBPPWithDQC1 enc =
      ⋃ (D : InputGeneratedCircuitFamily) (_ : D.IsLogAncilla) (c : ℕ → ℚ) (s : ℕ → ℚ)
        (_ : HasInversePolyGap c s),
        PromiseBPPWithOracle enc encApproxQuery (ValidLogAncillaApprox D c s) := by
  refine Set.Subset.antisymm theorem4_BPP_DQC1_subset_BPP_oracle ?_
  intro Q hQ
  simp only [Set.mem_iUnion] at hQ
  obtain ⟨D, hlog, c, s, hgap, hQB⟩ := hQ
  exact theorem4_BPP_oracle_subset_BPP_DQC1 D hlog hgap hQB

/-- **Exact criterion for `DQC₁ = ⋃ BPP^A` (`main.tex:397-402`)**: the single-circuit class
`PromiseDQC1 enc` equals the union of `PromiseBPPWithOracle` over log-ancilla additive-error
counting oracles if and only if `PromiseBPPWithDQC1 enc ⊆ PromiseDQC1 enc` (i.e., `DQC₁` is closed
under adaptive `BPP` oracle reductions). -/
theorem theorem4_DQC1_eq_BPP_oracle_iff {α : Type} (enc : α ↪ List Bool) :
    (PromiseDQC1 enc =
      ⋃ (D : InputGeneratedCircuitFamily) (_ : D.IsLogAncilla) (c : ℕ → ℚ) (s : ℕ → ℚ)
        (_ : HasInversePolyGap c s),
        PromiseBPPWithOracle enc encApproxQuery (ValidLogAncillaApprox D c s)) ↔
    PromiseBPPWithDQC1 enc ⊆ PromiseDQC1 enc := by
  rw [← theorem4_BPP_oracle_eq_BPP_DQC1 enc]
  constructor
  · intro heq; rw [heq]
  · intro hsub
    refine Set.Subset.antisymm ?_ hsub
    rw [theorem4_BPP_oracle_eq_BPP_DQC1 enc]
    exact theorem4_DQC1_subset_BPP_oracle

end Theorem4Main

/-! ### Part 4: Unconditional Non-Degenerate Joint-Hypothesis Witnesses -/

section NonVacuityWitnesses

/-- Concrete non-trivial log-ancilla `InputGeneratedCircuitFamily` (`width = 2`,
`witnessLength = 1`, `ancillaLength = 1`): on inputs starting with `true`, flips the output qubit
otherwise applies `CNOT(1 → 0)` from the witness qubit to the output qubit (distinct eigenvalues
`0` and `1`, `normTrace = 1/2`). -/
private def witnessDQC1Family : InputGeneratedCircuitFamily where
  width _ := 2
  witnessLength _ := 1
  gates x := if x.getD 0 false then [(false, 0, [])] else [(false, 0, [1])]
  computableInPolyTime_width := ComputableInPolyTime.const 2
  computableInPolyTime_witnessLength := ComputableInPolyTime.const 1
  computableInPolyTime_gates := by
    have hbit : ComputableInPolyTime (fun x : List Bool => x.getD 0 false) encBits encBool :=
      ComputableInPolyTime.bitsGetDWithInput ComputableInPolyTime.id'
        (ComputableInPolyTime.const 0) false
    exact ComputableInPolyTime.ite hbit
      (ComputableInPolyTime.const [((false, 0, []) : GateCode)])
      (ComputableInPolyTime.const [((false, 0, [1]) : GateCode)])
  witnessLength_le_width _ := by omega
  width_pos _ := by omega
  wellFormed x g hg := by
    split_ifs at hg
    · simp only [List.mem_singleton] at hg; subst hg; exact ⟨by simp, by simp, by simp⟩
    · simp only [List.mem_singleton] at hg; subst hg; exact ⟨by simp, by simp, by simp⟩

private theorem witnessDQC1Family_isLogAncilla : witnessDQC1Family.IsLogAncilla := by
  rw [InputGeneratedCircuitFamily.isLogAncilla_iff]
  exact ⟨1, fun x => by
    change 2 - 1 ≤ 1 * (Nat.log 2 (x.length + 1) + 1)
    omega⟩

private theorem witnessDQC1Family_normTrace_true {x : List Bool} (hx : x.getD 0 false = true) :
    witnessDQC1Family.normTrace x = 1 := by
  have hcl : IsClassical 2 [(false, 0, [])] := by
    intro g hg; simp only [List.mem_singleton] at hg; subst hg
    exact ⟨rfl, by simp, by simp, by simp⟩
  have hket (z : Fin (witnessDQC1Family.witnessLength x) → Bool) :
      RCLike.re (inner ℂ (ket z) (witnessDQC1Family.acceptOp x (ket z))) = 1 := by
    rw [witnessDQC1Family.re_inner_acceptOp, witnessDQC1Family.acceptMap_ket,
      norm_restrictOutcomes_sq]
    have hg : witnessDQC1Family.gates x = [(false, 0, [])] := by
      change (if x.getD 0 false then _ else _) = _; rw [ite_eq_left hx]
    let u0 : Fin (witnessDQC1Family.width x) → Bool :=
      glue (witnessDQC1Family.witnessQubits x) z (fun _ => false)
    have hu0 : u0 ⟨0, by change 0 < 2; omega⟩ = false := by
      dsimp only [u0]
      rw [witnessDQC1Family.glue_witnessQubits_apply,
        dite_eq_right (by change ¬ (1 ≤ 0 ∧ _); omega)]
    let u : Fin 2 → Bool := u0
    change measureProb (Circuit.run (Circuit.ofCodes 2 (witnessDQC1Family.gates x)) u)
      (accepting 2) = 1
    rw [hg, Circuit.run_ofCodes hcl, measureProb_ket]
    have hacc : classicalRun [(false, 0, [])] u ∈ accepting 2 := by
      rw [mem_accepting (by omega : 0 < 2),
        ← readBit_fin (classicalRun [(false, 0, [])] u) ⟨0, by omega⟩,
        classicalRun_cons, classicalRun_nil, readBit_classicalStep]
      simp only [GateCode.target_mk, GateCode.controls_mk, List.all_nil, Bool.and_true,
        Nat.zero_lt_two, and_self, decide_true, Bool.xor_true]
      rw [readBit_of_lt u (by omega : 0 < 2)]
      change !u0 ⟨0, by change 0 < 2; omega⟩ = true
      rw [hu0]; rfl
    rw [ite_eq_left hacc]
  rw [InputGeneratedCircuitFamily.normTrace_eq]
  have htr : RCLike.re (LinearMap.trace ℂ (Qubits (witnessDQC1Family.witnessLength x))
      (witnessDQC1Family.acceptOp x)) = 2 := by
    let hbasis := EuclideanSpace.basisFun (Fin (witnessDQC1Family.witnessLength x) → Bool) ℂ
    have htrace := LinearMap.trace_eq_sum_inner (witnessDQC1Family.acceptOp x) hbasis
    rw [htrace, map_sum]
    have hterm : ∀ z : Fin (witnessDQC1Family.witnessLength x) → Bool,
        RCLike.re (inner ℂ (hbasis z) (witnessDQC1Family.acceptOp x (hbasis z))) = 1 := fun z => by
      have hbz : hbasis z = ket z := by
        ext u; simp [hbasis, ket_apply, EuclideanSpace.basisFun_apply, eq_comm]
      rw [hbz, hket z]
    simp_rw [hterm]
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    change (Fintype.card (Fin 1 → Bool) : ℝ) = 2
    simp
  rw [htr]
  change (2 : ℝ) / (2 : ℝ) ^ (1 : ℕ) = 1
  norm_num

private theorem witnessDQC1Family_normTrace_false {x : List Bool} (hx : x.getD 0 false = false) :
    witnessDQC1Family.normTrace x = 1 / 2 := by
  have hcl : IsClassical 2 [(false, 0, [1])] := by
    intro g hg; simp only [List.mem_singleton] at hg; subst hg
    exact ⟨rfl, by simp, by simp, by simp⟩
  have hket (z : Fin (witnessDQC1Family.witnessLength x) → Bool) :
      RCLike.re (inner ℂ (ket z) (witnessDQC1Family.acceptOp x (ket z))) =
        if z ⟨0, by change 0 < 1; omega⟩ = true then 1 else 0 := by
    rw [witnessDQC1Family.re_inner_acceptOp, witnessDQC1Family.acceptMap_ket,
      norm_restrictOutcomes_sq]
    have hg : witnessDQC1Family.gates x = [(false, 0, [1])] := by
      change (if x.getD 0 false then _ else _) = _; rw [ite_eq_right (by rw [hx]; decide)]
    let u0 : Fin (witnessDQC1Family.width x) → Bool :=
      glue (witnessDQC1Family.witnessQubits x) z (fun _ => false)
    have hu0 : u0 ⟨0, by change 0 < 2; omega⟩ = false := by
      dsimp only [u0]
      rw [witnessDQC1Family.glue_witnessQubits_apply,
        dite_eq_right (by change ¬ (1 ≤ 0 ∧ _); omega)]
    have hu1 : u0 ⟨1, by change 1 < 2; omega⟩ = z ⟨0, by change 0 < 1; omega⟩ := by
      dsimp only [u0]
      rw [witnessDQC1Family.glue_witnessQubits_apply,
        dite_eq_left (by change 1 ≤ 1 ∧ 1 < 1 + 1; omega)]
      exact congrArg z (Fin.ext rfl)
    let u : Fin 2 → Bool := u0
    change measureProb (Circuit.run (Circuit.ofCodes 2 (witnessDQC1Family.gates x)) u)
      (accepting 2) = _
    rw [hg, Circuit.run_ofCodes hcl, measureProb_ket]
    have hacc : classicalRun [(false, 0, [1])] u ∈ accepting 2 ↔
        z ⟨0, by change 0 < 1; omega⟩ = true := by
      rw [mem_accepting (by omega : 0 < 2),
        ← readBit_fin (classicalRun [(false, 0, [1])] u) ⟨0, by omega⟩, classicalRun_cons,
        classicalRun_nil, readBit_classicalStep]
      simp only [GateCode.target_mk, GateCode.controls_mk, List.all_cons, List.all_nil,
        Bool.and_true, Nat.zero_lt_two, and_self, decide_true, Bool.true_and]
      rw [readBit_of_lt u (by omega : 0 < 2), readBit_of_lt u (by omega : 1 < 2)]
      change (u0 ⟨0, by change 0 < 2; omega⟩ ^^ u0 ⟨1, by change 1 < 2; omega⟩) = true ↔ _
      rw [hu0, hu1, Bool.false_xor]
    simp only [hacc]
  rw [InputGeneratedCircuitFamily.normTrace_eq]
  have hsum : RCLike.re (LinearMap.trace ℂ (Qubits (witnessDQC1Family.witnessLength x))
      (witnessDQC1Family.acceptOp x)) = 1 := by
    let hbasis := EuclideanSpace.basisFun (Fin (witnessDQC1Family.witnessLength x) → Bool) ℂ
    have htrace := LinearMap.trace_eq_sum_inner (witnessDQC1Family.acceptOp x) hbasis
    rw [htrace, map_sum]
    have hterm : ∀ z : Fin (witnessDQC1Family.witnessLength x) → Bool,
        RCLike.re (inner ℂ (hbasis z) (witnessDQC1Family.acceptOp x (hbasis z))) =
          if z ⟨0, by change 0 < 1; omega⟩ = true then 1 else 0 := fun z => by
      have hbz : hbasis z = ket z := by
        ext u; simp [hbasis, ket_apply, EuclideanSpace.basisFun_apply, eq_comm]
      rw [hbz]; exact hket z
    simp_rw [hterm]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard : (Finset.univ.filter fun z : Fin (witnessDQC1Family.witnessLength x) → Bool =>
        z ⟨0, by change 0 < 1; omega⟩ = true).card = 1 := by
      change (Finset.univ.filter fun z : Fin 1 → Bool => z 0 = true).card = 1
      decide
    rw [hcard]; norm_num
  rw [hsum]
  change (1 : ℝ) / (2 : ℝ) ^ (1 : ℕ) = 1 / 2
  norm_num

/-- **Unconditional non-degenerate joint-hypothesis witness**: there exists a non-trivial promise
problem `Q` with both non-empty `Q.yes` (`[true]`) and non-empty `Q.no` (`[false]`) witnessing
`PromiseDQC1 encBits`, `PromiseBPPWithDQC1 encBits`, and `PromiseBPPWithOracle` on a genuine
2-qubit (`w = 1`, `a = 1`, non-`Subsingleton`) log-ancilla circuit family with inverse-polynomial
gap `(3/4, 2/3)`. -/
theorem nonvacuous_PromiseDQC1_and_BPPWithDQC1 :
    ∃ Q : PromiseProblem (List Bool),
      [true] ∈ Q.yes ∧ [false] ∈ Q.no ∧
      Q ∈ PromiseDQC1 encBits ∧ Q ∈ PromiseBPPWithDQC1 encBits ∧
      ∃ (D : InputGeneratedCircuitFamily) (_ : D.IsLogAncilla) (c s : ℕ → ℚ)
        (_ : HasInversePolyGap c s),
        D.witnessLength [false] = 1 ∧
        Q ∈ PromiseBPPWithOracle encBits encApproxQuery (ValidLogAncillaApprox D c s) := by
  let Q : PromiseProblem (List Bool) :=
    { yes := {x | x.getD 0 false = true}
      no := {x | x.getD 0 false = false}
      disjoint := Set.disjoint_left.2 fun x hy hn => by
        change x.getD 0 false = true at hy
        change x.getD 0 false = false at hn
        rw [hy] at hn; exact Bool.noConfusion hn }
  have hgap : HasInversePolyGap (fun _ => (3 / 4 : ℚ)) (fun _ => (2 / 3 : ℚ)) := by
    refine ⟨ComputableInPolyTime.const _, ComputableInPolyTime.const _,
      fun _ => by norm_num, fun _ => by norm_num, ⟨Polynomial.C 12, fun _ => by norm_num⟩⟩
  have hQ_DQC1 : Q ∈ PromiseDQC1 encBits := by
    rw [mem_PromiseDQC1]
    refine ⟨fun _ => (3 / 4 : ℚ), fun _ => (2 / 3 : ℚ), witnessDQC1Family, hgap,
      witnessDQC1Family_isLogAncilla, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
    · rw [encBits_apply, witnessDQC1Family_normTrace_true hx]; norm_num
    · rw [encBits_apply, witnessDQC1Family_normTrace_false hx]; norm_num
  have hQ_oracle := theorem4_DQC1_subset_BPP_oracle hQ_DQC1
  have hQ_BPPDQC1 : Q ∈ PromiseBPPWithDQC1 encBits := by
    rw [theorem4_BPP_oracle_eq_BPP_DQC1 encBits]; exact hQ_oracle
  refine ⟨Q, rfl, rfl, hQ_DQC1, hQ_BPPDQC1, ?_⟩
  have hw1 : (shiftAffineDQC1 witnessDQC1Family (dyadicExp (Polynomial.C 12))
      (computableInPolyTime_dyadicExp (Polynomial.C 12))).witnessLength [false] = 1 := rfl
  refine ⟨shiftAffineDQC1 witnessDQC1Family (dyadicExp (Polynomial.C 12))
      (computableInPolyTime_dyadicExp (Polynomial.C 12)),
    shiftAffineDQC1_dyadicExp_isLogAncilla witnessDQC1Family_isLogAncilla (Polynomial.C 12),
    fun _ => (1 / 2 : ℚ), shiftAffineGapS (Polynomial.C 12),
    hasInversePolyGap_shiftAffine (Polynomial.C 12), hw1, ?_⟩
  refine PromisePWithOracle_subset_PromiseBPPWithOracle ?_
  exact telescopingDecisionProg_mem_PromisePWithOracle hgap (q := Polynomial.C 12)
    (fun _ => by norm_num) witnessDQC1Family.witnessLength
    witnessDQC1Family.computableInPolyTime_witnessLength
    witnessDQC1Family.acceptOp witnessDQC1Family.isPositive_acceptOp
    (fun x ψ hψ => inputGenerated_re_inner_acceptOp_le_one witnessDQC1Family x ψ hψ)
    (fun x => ⟨fun hx => by
        rw [encBits_apply, ← InputGeneratedCircuitFamily.normTrace_eq,
          witnessDQC1Family_normTrace_true hx]
        norm_num,
      fun hx => by
        rw [encBits_apply, ← InputGeneratedCircuitFamily.normTrace_eq,
          witnessDQC1Family_normTrace_false hx]
        norm_num⟩)
    (fun x i hi reply hv => by
      have hlen := length_encRat_validLogAncillaApprox_le hv
      rw [shiftAffineDQC1_witnessLength witnessDQC1Family (computableInPolyTime_dyadicExp _)
        (dyadicExp_monotone _) x i] at hlen
      rw [validLogAncillaApprox_iff] at hv
      obtain ⟨est, rfl, _, y, hy, hdist⟩ := hv
      rw [InputGeneratedCircuitFamily.mem_sharpBQPInterval] at hy
      rw [shiftAffineDQC1_witnessLength witnessDQC1Family (computableInPolyTime_dyadicExp _)
        (dyadicExp_monotone _) x i] at hdist
      set M := 2 ^ dyadicExp (Polynomial.C 12) x.length
      have hM1 : 1 ≤ M := Nat.one_le_pow _ _ (by omega)
      have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
      have hi_lt : i < M := by simp only [Finset.mem_Icc] at hi; omega
      have hMcast : (2 : ℝ) ^ dyadicExp (Polynomial.C 12) x.length = (M : ℝ) := by
        dsimp only [M]; push_cast; rfl
      have hshift_c := countEigenvaluesGe_shiftAffineDQC1 witnessDQC1Family
        (computableInPolyTime_dyadicExp (Polynomial.C 12)) (dyadicExp_monotone (Polynomial.C 12))
        x hi_lt (((M - i : ℕ) : ℝ) / (M : ℝ))
      have hval_c : (1 / 2 : ℝ) * (((M - i : ℕ) : ℝ) / (M : ℝ)) +
          (i : ℝ) / (2 * (2 : ℝ) ^ dyadicExp (Polynomial.C 12) x.length) = ((1 / 2 : ℚ) : ℝ) := by
        have hsub : ((M - i : ℕ) : ℝ) = (M : ℝ) - (i : ℝ) := Nat.cast_sub (by omega)
        rw [hsub, hMcast]; push_cast; field_simp [hMpos.ne']; ring
      dsimp only at hshift_c; rw [hval_c] at hshift_c
      have hshift_s := countEigenvaluesGe_shiftAffineDQC1 witnessDQC1Family
        (computableInPolyTime_dyadicExp (Polynomial.C 12)) (dyadicExp_monotone (Polynomial.C 12))
        x hi_lt (((M - i : ℕ) : ℝ) / (M : ℝ) - 1 / (4 * (M : ℝ)))
      have hval_s : (1 / 2 : ℝ) * (((M - i : ℕ) : ℝ) / (M : ℝ) - 1 / (4 * (M : ℝ))) +
          (i : ℝ) / (2 * (2 : ℝ) ^ dyadicExp (Polynomial.C 12) x.length) =
          (shiftAffineGapS (Polynomial.C 12)
            (shiftAffineInput (dyadicExp (Polynomial.C 12)) x i).length : ℝ) := by
        rw [length_shiftAffineInput, shiftAffineGapS_apply]
        have hsub : ((M - i : ℕ) : ℝ) = (M : ℝ) - (i : ℝ) := Nat.cast_sub (by omega)
        rw [hsub]; push_cast; rw [hMcast]; field_simp [hMpos.ne']; ring
      dsimp only at hshift_s; rw [hval_s] at hshift_s
      rw [hshift_c, hshift_s] at hy
      have hprec : (((M - 1 : ℕ) : ℝ) + 1) = (M : ℝ) := by
        exact_mod_cast Nat.sub_add_cancel hM1
      rw [hprec] at hdist
      exact ⟨est, rfl, hlen, y, hy.1, hy.2, hdist⟩)

end NonVacuityWitnesses

end Papers.arxiv_2411_02602
