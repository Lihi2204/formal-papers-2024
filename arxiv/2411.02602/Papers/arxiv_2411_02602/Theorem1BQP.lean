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
public import Papers.arxiv_2411_02602.AffineShift
public import Papers.arxiv_2411_02602.AvgAcceptAndHardness
public import CslibFrontier.Computability.Probabilistic.Oracle.Composition

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimePrimitives
import CslibFrontier.Foundations.Quantum.Measurement.Restrict
import CslibFrontier.Languages.Probabilistic.Iteration
import CslibFrontier.Languages.Probabilistic.Oracle.Interaction
import CslibFrontier.Languages.Probabilistic.Semantics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Theorem 1 (Forward Direction) and Reusable Telescoping Trace-Estimation Engine

This module formalizes the forward inclusion `BQP ⊆ P^A ⊆ BPP^A` of Theorem 1 of Rhodes, Slezak,
Chowdhury, and Subaşı (`arXiv:2411.02602`, Section 2, `main.tex:202-204`, `304-334`), together with
the shared polynomial-time rational decoder and clamped integer-accumulated telescoping
trace-estimation oracle program reused in Theorem 4 (`DQC₁ ⊆ P^A ⊆ BPP^A`):

1. **Total polynomial-time rational decoder** (`decodeIntBin`, `decodeRat`) inverting `encIntBin`
   and `encRat`, together with reply-length bounds for `ValidSharpBQPApprox`,
   `ValidLogAncillaApprox`, and `ValidDQC1Trace`.
2. **Deterministic-to-probabilistic oracle inclusion**
   (`PromisePWithOracle_subset_PromiseBPPWithOracle`) and constant-gap `PromiseBQP` lifting
   (`mem_PromiseBQP_of_constant_gap`).
3. **Reusable dyadic grid & clamped telescoping oracle program** (`dyadicExp`, `shiftAffineGapS`,
   `telescopingTraceProg`, `telescopingDecisionProg`): estimates `Re(Tr[H]) / 2^w` within `3 / M`
   in deterministic polynomial time using `M - 1` queries to an affine-shifted counting oracle,
   with adversarial-safe clamping of the integer accumulator.
4. **Theorem 1 forward inclusion**:
   * `theorem1_avgAcceptProb_mem_PromiseP_oracle` (`AvgAcceptProb ∈ P^A`)
   * `theorem1_BQP_subset_P_oracle` (`PromiseBQP ⊆ ⋃ P^A`)
   * `theorem1_BQP_subset_BPP_oracle` (`PromiseBQP ⊆ ⋃ BPP^A`)

## Main definitions

* `Papers.arxiv_2411_02602.decodeIntBin`, `Papers.arxiv_2411_02602.decodeRat`
* `Papers.arxiv_2411_02602.dyadicExp`, `Papers.arxiv_2411_02602.shiftAffineGapS`
* `Papers.arxiv_2411_02602.clampInt`, `Papers.arxiv_2411_02602.telescopingTraceProg`,
  `Papers.arxiv_2411_02602.telescopingDecisionProg`
* `Papers.arxiv_2411_02602.circuitToVerifier`

## Main results

* `Papers.arxiv_2411_02602.PromisePWithOracle_subset_PromiseBPPWithOracle`
* `Papers.arxiv_2411_02602.isOraclePPTOn_telescopingTraceProg`
* `Papers.arxiv_2411_02602.telescopingTraceProg_error_le`
* `Papers.arxiv_2411_02602.theorem1_avgAcceptProb_mem_PromiseP_oracle`
* `Papers.arxiv_2411_02602.theorem1_BQP_subset_P_oracle`
* `Papers.arxiv_2411_02602.theorem1_BQP_subset_BPP_oracle`
-/

public section

namespace Papers.arxiv_2411_02602

open Cslib Cslib.Quantum Cslib.Complexity Cslib.Probability Turing.MultiTapeTM

/-! ### Part 1: Total polynomial-time rational decoding and oracle reply-length bounds -/

section RatDecoding

/-- Total polynomial-time decoder for `encIntBin`: reads the leading sign bit and decodes the
remaining little-endian binary magnitude via `ofBits`. -/
@[expose] def decodeIntBin (bs : List Bool) : ℤ :=
  if bs.getD 0 false then -((ofBits (bs.drop 1) : ℕ) : ℤ) else ((ofBits (bs.drop 1) : ℕ) : ℤ)

theorem decodeIntBin_encIntBin (z : ℤ) : decodeIntBin (encIntBin z) = z := by
  unfold decodeIntBin
  simp only [encIntBin_apply, List.getD_cons_zero, List.drop_succ_cons, List.drop_zero,
    ofBits_bits]
  by_cases hz : z < 0
  · simp only [hz, decide_true, ↓reduceIte]
    omega
  · simp only [hz, decide_false, Bool.false_eq_true, ↓reduceIte]
    omega

theorem computableInPolyTime_decodeIntBin :
    ComputableInPolyTime decodeIntBin encBits encIntBin := by
  have hsign : ComputableInPolyTime (fun bs : List Bool => bs.getD 0 false) encBits encBool :=
    ComputableInPolyTime.bitsGetDWithInput ComputableInPolyTime.id'
      (ComputableInPolyTime.const 0) false
  have htail : ComputableInPolyTime (fun bs : List Bool => bs.drop 1) encBits encBits :=
    ComputableInPolyTime.bitsDropWithInput ComputableInPolyTime.id' (ComputableInPolyTime.const 1)
  have hmag : ComputableInPolyTime (fun bs : List Bool => (ofBits (bs.drop 1) : ℤ))
      encBits encIntBin :=
    ComputableInPolyTime.intBin_natCast.comp (ComputableInPolyTime.bitsToNat.comp htail)
  have hneg : ComputableInPolyTime (fun bs : List Bool => -((ofBits (bs.drop 1) : ℕ) : ℤ))
      encBits encIntBin :=
    ComputableInPolyTime.intBin_neg.comp hmag
  unfold decodeIntBin
  exact ComputableInPolyTime.ite hsign hneg hmag

/-- Total polynomial-time decoder for `encRat`: unframes `(num, den)` and forms `Rat.divInt`. -/
@[expose] def decodeRat (bs : List Bool) : ℚ :=
  Rat.divInt (decodeIntBin (unframe bs)) ((ofBits (dropFrame bs) : ℕ) : ℤ)

theorem decodeRat_encRat (q : ℚ) : decodeRat (encRat q) = q := by
  unfold decodeRat
  rw [encRat_apply, encRatData, unframe_encPair, dropFrame_encPair, decodeIntBin_encIntBin]
  simp only [encNat_apply, ofBits_bits, Rat.num_divInt_den]

theorem computableInPolyTime_decodeRat :
    ComputableInPolyTime decodeRat encBits encRat := by
  have hnum : ComputableInPolyTime (fun bs : List Bool => decodeIntBin (unframe bs))
      encBits encIntBin :=
    computableInPolyTime_decodeIntBin.comp ComputableInPolyTime.unframe
  have hden : ComputableInPolyTime (fun bs : List Bool => ((ofBits (dropFrame bs) : ℕ) : ℤ))
      encBits encIntBin :=
    ComputableInPolyTime.intBin_natCast.comp
      (ComputableInPolyTime.bitsToNat.comp ComputableInPolyTime.dropFrame)
  unfold decodeRat
  exact ComputableInPolyTime.rat_divInt' hnum hden

/-- Auxiliary size bound: if `|(q : ℝ)| ≤ 2 * 2^w` and `q.den ≤ 2 * (precDen + 1)`, then
`(encRat q).length ≤ 2 * w + 3 * precDen + 16`. -/
theorem length_encRat_le_of_abs_le {q : ℚ} {w precDen : ℕ}
    (habs : |(q : ℝ)| ≤ 2 * (2 : ℝ) ^ w) (hden : q.den ≤ 2 * (precDen + 1)) :
    (encRat q).length ≤ 2 * w + 3 * precDen + 16 := by
  have hden_pos : (0 : ℝ) < (q.den : ℝ) := by exact_mod_cast q.pos
  have hnum_le_R : ((q.num.natAbs : ℕ) : ℝ) ≤ 4 * (2 : ℝ) ^ w * ((precDen : ℝ) + 1) := by
    have hqeq : |(q : ℝ)| = ((q.num.natAbs : ℕ) : ℝ) / (q.den : ℝ) := by
      rw [Rat.cast_def, abs_div, abs_of_pos hden_pos]
      simp [Int.cast_abs]
    rw [hqeq, div_le_iff₀ hden_pos] at habs
    have hdenR : (q.den : ℝ) ≤ 2 * ((precDen : ℝ) + 1) := by exact_mod_cast hden
    nlinarith
  have hnum_le : q.num.natAbs ≤ 4 * 2 ^ w * (precDen + 1) := by
    exact_mod_cast hnum_le_R
  have hpow_prec : precDen + 1 ≤ 2 ^ (precDen + 1) := (Nat.lt_two_pow_self).le
  have hnum_pow : q.num.natAbs < 2 ^ (w + precDen + 4) := by
    calc q.num.natAbs ≤ 4 * 2 ^ w * (precDen + 1) := hnum_le
      _ ≤ 4 * 2 ^ w * 2 ^ (precDen + 1) := Nat.mul_le_mul_left _ hpow_prec
      _ = 2 ^ (w + precDen + 3) := by rw [show 4 = 2 ^ 2 by norm_num]; ring
      _ < 2 ^ (w + precDen + 4) := Nat.pow_lt_pow_right (by omega) (by omega)
  have hden_pow : q.den < 2 ^ (precDen + 3) := by
    calc q.den ≤ 2 * (precDen + 1) := hden
      _ ≤ 2 * 2 ^ (precDen + 1) := Nat.mul_le_mul_left 2 hpow_prec
      _ = 2 ^ (precDen + 2) := by ring
      _ < 2 ^ (precDen + 3) := Nat.pow_lt_pow_right (by omega) (by omega)
  have hsz_num : q.num.natAbs.size ≤ w + precDen + 4 := Nat.size_le.mpr hnum_pow
  have hsz_den : q.den.size ≤ precDen + 3 := Nat.size_le.mpr hden_pow
  rw [length_encRat]
  omega

/-- Every valid `ValidSharpBQPApprox` reply has encoded length at most
`2 * V.witnessLength x.length + 3 * precDen + 16`. -/
theorem length_encRat_validSharpBQPApprox_le {V : UniformVerifierFamily} {c s : ℕ → ℚ}
    {q : List Bool × ℕ} {reply : List Bool} (hv : ValidSharpBQPApprox V c s q reply) :
    reply.length ≤ 2 * V.witnessLength q.1.length + 3 * q.2 + 16 := by
  rw [validSharpBQPApprox_iff] at hv
  obtain ⟨est, rfl, hden, happrox⟩ := hv
  rw [isAdditiveApprox_iff] at happrox
  obtain ⟨y, hy, hdist⟩ := happrox
  rw [mem_sharpBQPInterval] at hy
  have hy_le : y ≤ 2 ^ V.witnessLength q.1.length := by
    have h1 := hy.2.trans (countEigenvaluesGe_le_finrank _ _ _)
    simpa [Qubits] using h1
  have hyR : (y : ℝ) ≤ (2 : ℝ) ^ V.witnessLength q.1.length := by exact_mod_cast hy_le
  have hinv : (1 : ℝ) / ((q.2 : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) q.2]
  have hpow_nn : (0 : ℝ) ≤ (2 : ℝ) ^ V.witnessLength q.1.length := by positivity
  have habs : |(est : ℝ)| ≤ 2 * (2 : ℝ) ^ V.witnessLength q.1.length := by
    have hb := abs_sub_le_iff.mp hdist
    rw [abs_le]
    constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) y]
  exact length_encRat_le_of_abs_le habs hden

/-- Every valid `ValidLogAncillaApprox` reply has encoded length at most
`2 * D.witnessLength x + 3 * precDen + 16`. -/
theorem length_encRat_validLogAncillaApprox_le {D : InputGeneratedCircuitFamily} {c s : ℕ → ℚ}
    {q : List Bool × ℕ} {reply : List Bool} (hv : ValidLogAncillaApprox D c s q reply) :
    reply.length ≤ 2 * D.witnessLength q.1 + 3 * q.2 + 16 := by
  rw [validLogAncillaApprox_iff] at hv
  obtain ⟨est, rfl, hden, y, hy, hdist⟩ := hv
  rw [InputGeneratedCircuitFamily.mem_sharpBQPInterval] at hy
  have hy_le : y ≤ 2 ^ D.witnessLength q.1 := by
    have h1 := hy.2.trans (countEigenvaluesGe_le_finrank _ _ _)
    simpa [Qubits] using h1
  have hyR : (y : ℝ) ≤ (2 : ℝ) ^ D.witnessLength q.1 := by exact_mod_cast hy_le
  have hinv : (1 : ℝ) / ((q.2 : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) q.2]
  have hpow_nn : (0 : ℝ) ≤ (2 : ℝ) ^ D.witnessLength q.1 := by positivity
  have habs : |(est : ℝ)| ≤ 2 * (2 : ℝ) ^ D.witnessLength q.1 := by
    have hb := abs_sub_le_iff.mp hdist
    rw [abs_le]
    constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) y]
  exact length_encRat_le_of_abs_le habs hden

/-- Every valid `ValidDQC1Trace` reply has encoded length at most `3 * precDen + 16`. -/
theorem length_encRat_validDQC1Trace_le {D : InputGeneratedCircuitFamily}
    {q : List Bool × ℕ} {reply : List Bool} (hv : ValidDQC1Trace D q reply) :
    reply.length ≤ 3 * q.2 + 16 := by
  rw [validDQC1Trace_iff] at hv
  obtain ⟨est, rfl, hden, hdist⟩ := hv
  have htr0 : 0 ≤ D.normTrace q.1 := by
    rw [InputGeneratedCircuitFamily.normTrace_eq]
    have hpos := D.isPositive_acceptOp q.1
    have hS := hpos.isSymmetric
    have hsum : RCLike.re (LinearMap.trace ℂ _ (D.acceptOp q.1)) =
        ∑ i, hS.eigenvalues rfl i := by
      simpa using hS.re_trace_pow_eq_sum_eigenvalues rfl 1
    rw [hsum]
    exact div_nonneg (Finset.sum_nonneg fun i _ => hpos.nonneg_eigenvalues rfl i) (by positivity)
  have htr1 : D.normTrace q.1 ≤ 1 := by
    rw [InputGeneratedCircuitFamily.normTrace_eq]
    have hpos := D.isPositive_acceptOp q.1
    have hS := hpos.isSymmetric
    have hsum : RCLike.re (LinearMap.trace ℂ _ (D.acceptOp q.1)) =
        ∑ i, hS.eigenvalues rfl i := by
      simpa using hS.re_trace_pow_eq_sum_eigenvalues rfl 1
    rw [hsum, div_le_one (by positivity)]
    calc ∑ i, hS.eigenvalues rfl i
        ≤ ∑ _i : Fin (Module.finrank ℂ (Qubits (D.witnessLength q.1))), (1 : ℝ) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [hS.eigenvalues_eq_re_inner rfl i, D.re_inner_acceptOp]
          have hnorm := (hS.eigenvectorBasis rfl).norm_eq_one i
          have hmap : D.acceptMap q.1 (hS.eigenvectorBasis rfl i) =
              restrictOutcomes (accepting (D.width q.1))
                (Circuit.eval (Circuit.ofCodes (D.width q.1) (D.gates q.1))
                  (embedState (D.witnessQubits q.1) (fun _ => false)
                    (hS.eigenvectorBasis rfl i))) := by
            rw [← sum_smul_ket (hS.eigenvectorBasis rfl i), map_sum, map_sum, map_sum, map_sum]
            refine Finset.sum_congr rfl fun z _ => ?_
            rw [map_smul, map_smul, map_smul, map_smul, D.acceptMap_ket, embedState_ket]
            rfl
          rw [hmap, norm_restrictOutcomes_sq]
          set φ := Circuit.eval (Circuit.ofCodes (D.width q.1) (D.gates q.1))
              (embedState (D.witnessQubits q.1) (fun _ => false) (hS.eigenvectorBasis rfl i))
          have hunit : ‖φ‖ = 1 := by
            dsimp only [φ]
            rw [(Circuit.eval _).norm_map, (embedState _ _).norm_map, hnorm]
          calc measureProb φ (accepting (D.width q.1))
              = ∑ y ∈ accepting (D.width q.1), ‖φ.ofLp y‖ ^ 2 := rfl
            _ ≤ ∑ y : Fin (D.width q.1) → Bool, ‖φ.ofLp y‖ ^ 2 :=
                Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
            _ = ‖φ‖ ^ 2 := (EuclideanSpace.norm_sq_eq φ).symm
            _ = 1 := by rw [hunit]; norm_num
      _ = (2 : ℝ) ^ D.witnessLength q.1 := by simp [Qubits]
  have hinv : (1 : ℝ) / ((q.2 : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) q.2]
  have habs : |(est : ℝ)| ≤ 2 * (2 : ℝ) ^ (0 : ℕ) := by
    have hb := abs_sub_le_iff.mp hdist
    rw [abs_le]
    constructor <;> linarith
  simpa using length_encRat_le_of_abs_le habs hden

end RatDecoding

/-! ### Part 2: `P^A ⊆ BPP^A` and constant-gap `PromiseBQP` lifting -/

section OracleInclusion

/-- Running a deterministic `WordQueryComp` lifted via `ProbOracleComp.query` against a
deterministic oracle `O` yields the point mass at its `Id`-interpreted value. -/
theorem evalWordOracleComp_interpret_query {β : Type} (O : Unit × List Bool → List Bool)
    (p : WordQueryComp Unit β) :
    (ProbOracleComp.runWith (fun q => StateT.pure (O q))
      (OracleComp.interpret ProbOracleComp.query p) ()).map Prod.fst =
      PMF.pure (OracleComp.interpret (m := Id) O p) := by
  induction p using OracleComp.induction with
  | pure a =>
    simp only [OracleComp.interpret_pure, ProbOracleComp.runWith_pure, PMF.map, PMF.pure_bind]
    rfl
  | query_bind q k ih =>
    rw [PFunctor.FreeM.bind_eq_bind]
    simp only [OracleComp.interpret_bind, OracleComp.interpret_query,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, StateT.pure, PMF.map_bind]
    change (PMF.pure (O q, ())).bind _ = PMF.pure (OracleComp.interpret (m := Id) O (k (O q)))
    rw [PMF.pure_bind]
    exact ih (O q)

/-- Every deterministic oracle polynomial-time promise problem lies in `PromiseBPPWithOracle`. -/
theorem PromisePWithOracle_subset_PromiseBPPWithOracle {α Query : Type}
    {enc : α ↪ List Bool} {encQuery : Query ↪ List Bool}
    {Valid : Query → List Bool → Prop} :
    PromisePWithOracle enc encQuery Valid ⊆ PromiseBPPWithOracle enc encQuery Valid := by
  intro Q hQ
  rw [mem_PromisePWithOracle] at hQ
  rw [mem_PromiseBPPWithOracle]
  obtain ⟨M, hPPT, hdet⟩ := hQ
  refine ⟨fun a => OracleComp.interpret ProbOracleComp.query (M a), hPPT, fun O hO => ?_⟩
  obtain ⟨hyes, hno⟩ := hdet O hO
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩
  · rw [evalWordOracleComp_eq, evalWordOracleComp_interpret_query, hyes a ha]
    norm_num
  · rw [evalWordOracleComp_eq, evalWordOracleComp_interpret_query, hno a ha]
    norm_num

/-- Any uniform quantum circuit family with constant rational separation `0 ≤ s < c ≤ 1` decides
the promise problem in `PromiseBQP enc`. -/
theorem mem_PromiseBQP_of_constant_gap {α : Type} {enc : α ↪ List Bool} {Q : PromiseProblem α}
    (F : UniformCircuitFamily) {c s : ℚ} (hs0 : 0 ≤ s) (hsc : s < c) (hc1 : c ≤ 1)
    (hF : ∀ a, (a ∈ Q.yes → (c : ℝ) ≤ F.acceptProb (enc a)) ∧
      (a ∈ Q.no → F.acceptProb (enc a) ≤ (s : ℝ))) :
    Q ∈ PromiseBQP enc := by
  have hgap : HasInversePolyGap (fun _ => c) (fun _ => s) := by
    refine ⟨ComputableInPolyTime.const c, ComputableInPolyTime.const s,
      fun _ => hs0, fun _ => hc1, ?_⟩
    obtain ⟨K, hK⟩ := exists_nat_gt (1 / ((c : ℝ) - (s : ℝ)))
    refine ⟨Polynomial.C K, fun _ => ?_⟩
    simp only [Polynomial.eval_C]
    have hdiff : (0 : ℝ) < (c : ℝ) - (s : ℝ) := by exact_mod_cast sub_pos.mpr hsc
    have hKpos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
    rw [div_le_iff₀ hKpos]
    have h1 : (1 : ℝ) < ((c : ℝ) - (s : ℝ)) * (K : ℝ) := by
      have := (div_lt_iff₀ hdiff).mp hK
      linarith
    nlinarith
  exact mem_PromiseBQP.mpr ⟨fun _ => c, fun _ => s, hgap,
    mem_PromiseBQPWithGap.mpr ⟨F, hF⟩⟩

end OracleInclusion

/-! ### Part 3: Dyadic grid, affine-shift gap, and clamped telescoping trace engine -/

section TelescopingEngine

/-- Monotone dyadic exponent `k(n) = ⌈log₂(8 * (q(n) + 1))⌉` so `M(n) = 2^{k(n)}` satisfies
`8 * (q(n) + 1) ≤ M(n) ≤ 16 * (q(n) + 1)` and `3 ≤ k(n)`. -/
@[expose] def dyadicExp (q : Polynomial ℕ) (n : ℕ) : ℕ :=
  Nat.clog 2 (8 * (q.eval n + 1))

private theorem poly_eval_mono (q : Polynomial ℕ) : Monotone (fun n => q.eval n) := by
  intro a b hab
  simp only [Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun i _ =>
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hab i)

theorem dyadicExp_monotone (q : Polynomial ℕ) : Monotone (dyadicExp q) := by
  intro a b hab
  unfold dyadicExp
  have h := poly_eval_mono q hab
  dsimp only at h
  exact Nat.clog_mono_right 2 (by omega)

theorem eight_mul_le_two_pow_dyadicExp (q : Polynomial ℕ) (n : ℕ) :
    8 * (q.eval n + 1) ≤ 2 ^ dyadicExp q n :=
  Nat.le_pow_clog (by omega : 1 < 2) _

theorem two_pow_dyadicExp_le (q : Polynomial ℕ) (n : ℕ) :
    2 ^ dyadicExp q n ≤ 16 * (q.eval n + 1) := by
  unfold dyadicExp
  set m := 8 * (q.eval n + 1)
  have hm2 : 2 ≤ m := by omega
  have hpos : 1 ≤ Nat.clog 2 m := by
    have h1 : 1 = Nat.clog 2 2 := by decide
    rw [h1]
    exact Nat.clog_mono_right 2 hm2
  have hlt : 2 ^ (Nat.clog 2 m - 1) < m :=
    (Nat.lt_clog_iff_pow_lt (by omega : 1 < 2)).mp (by omega : Nat.clog 2 m - 1 < Nat.clog 2 m)
  have hpow : 2 ^ Nat.clog 2 m = 2 * 2 ^ (Nat.clog 2 m - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ, mul_comm]
  omega

theorem three_le_dyadicExp (q : Polynomial ℕ) (n : ℕ) : 3 ≤ dyadicExp q n := by
  have h := eight_mul_le_two_pow_dyadicExp q n
  by_contra hlt
  have hle : dyadicExp q n ≤ 2 := by omega
  have hpow : 2 ^ dyadicExp q n ≤ 4 := (Nat.pow_le_pow_right (by omega) hle).trans (by norm_num)
  omega

theorem computableInPolyTime_polyEval (q : Polynomial ℕ) :
    ComputableInPolyTime (fun n => q.eval n) encUnary encUnary := by
  induction q using Polynomial.induction_on' with
  | add p r ihp ihr =>
    simpa only [Polynomial.eval_add, Function.comp_def] using
      ComputableInPolyTime.unary_add.comp (ihp.prod ihr)
  | monomial k a =>
    have hpow : ComputableInPolyTime (fun n : ℕ => n ^ k) encUnary encUnary := by
      induction k with
      | zero => simpa using ComputableInPolyTime.const (encIn := encUnary) (encOut := encUnary) 1
      | succ k ih =>
        simpa only [pow_succ, Function.comp_def] using
          ComputableInPolyTime.unary_mul.comp (ih.prod ComputableInPolyTime.id')
    simpa only [Polynomial.eval_monomial, Function.comp_def] using
      ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const a).prod hpow)

theorem computableInPolyTime_dyadicExp (q : Polynomial ℕ) :
    ComputableInPolyTime (dyadicExp q) encUnary encUnary := by
  have hq := computableInPolyTime_polyEval q
  have harg : ComputableInPolyTime (fun n => 8 * (q.eval n + 1)) encUnary encUnary :=
    ComputableInPolyTime.unary_mul.comp
      ((ComputableInPolyTime.const 8).prod
        (ComputableInPolyTime.unary_add.comp (hq.prod (ComputableInPolyTime.const 1))))
  unfold dyadicExp
  exact (ComputableInPolyTime.unary_clog_const 2).comp harg

theorem computableInPolyTime_two_pow_dyadicExp (q : Polynomial ℕ) :
    ComputableInPolyTime (fun n => 2 ^ dyadicExp q n) encUnary encUnary := by
  have hbin : ComputableInPolyTime (fun n => 2 ^ dyadicExp q n) encUnary encNat :=
    ComputableInPolyTime.binary_two_pow.comp (computableInPolyTime_dyadicExp q)
  have hbound : ComputableInPolyTime (fun n => 16 * (q.eval n + 1)) encUnary encUnary :=
    ComputableInPolyTime.unary_mul.comp
      ((ComputableInPolyTime.const 16).prod
        (ComputableInPolyTime.unary_add.comp
          ((computableInPolyTime_polyEval q).prod (ComputableInPolyTime.const 1))))
  exact ComputableInPolyTime.binary_to_unary_bounded hbin hbound (two_pow_dyadicExp_le q)

/-- Soundness threshold `s_shift(N_in) = 1/2 - 1 / (8 * 2^{k(decodeMonotoneLen k N_in)})` paired
with completeness `c_shift = 1/2` for affine-shifted verifiers/circuits. -/
@[expose] def shiftAffineGapS (q : Polynomial ℕ) (N_in : ℕ) : ℚ :=
  (1 / 2 : ℚ) - 1 / (8 * ((2 ^ dyadicExp q (decodeMonotoneLen (dyadicExp q) N_in) : ℕ) : ℚ))

theorem shiftAffineGapS_apply (q : Polynomial ℕ) (n : ℕ) :
    shiftAffineGapS q (n + dyadicExp q n) =
      (1 / 2 : ℚ) - 1 / (8 * ((2 ^ dyadicExp q n : ℕ) : ℚ)) := by
  simp only [shiftAffineGapS, decodeMonotoneLen_add (dyadicExp_monotone q)]

theorem hasInversePolyGap_shiftAffine (q : Polynomial ℕ) :
    HasInversePolyGap (fun _ => (1 / 2 : ℚ)) (shiftAffineGapS q) := by
  have hdec := computableInPolyTime_decodeMonotoneLen (computableInPolyTime_dyadicExp q)
  have hM : ComputableInPolyTime
      (fun N_in => 2 ^ dyadicExp q (decodeMonotoneLen (dyadicExp q) N_in)) encUnary encUnary :=
    (computableInPolyTime_two_pow_dyadicExp q).comp hdec
  have hMQ : ComputableInPolyTime
      (fun N_in => ((2 ^ dyadicExp q (decodeMonotoneLen (dyadicExp q) N_in) : ℕ) : ℚ))
      encUnary encRat :=
    ComputableInPolyTime.rat_natCast.comp (ComputableInPolyTime.unary_to_binary.comp hM)
  have hs : ComputableInPolyTime (shiftAffineGapS q) encUnary encRat := by
    unfold shiftAffineGapS
    exact ComputableInPolyTime.rat_sub' (ComputableInPolyTime.const (1 / 2 : ℚ))
      (ComputableInPolyTime.rat_div' (ComputableInPolyTime.const (1 : ℚ))
        (ComputableInPolyTime.rat_mul' (ComputableInPolyTime.const (8 : ℚ)) hMQ))
  refine ⟨ComputableInPolyTime.const (1 / 2 : ℚ), hs, fun N_in => ?_, fun _ => by norm_num, ?_⟩
  · unfold shiftAffineGapS
    have hMge : (8 : ℚ) ≤ ((2 ^ dyadicExp q (decodeMonotoneLen (dyadicExp q) N_in) : ℕ) : ℚ) := by
      have := eight_mul_le_two_pow_dyadicExp q (decodeMonotoneLen (dyadicExp q) N_in)
      exact_mod_cast (show 8 ≤ 2 ^ dyadicExp q (decodeMonotoneLen (dyadicExp q) N_in) by omega)
    have hdiv : (1 : ℚ) / (8 * ((2 ^ dyadicExp q (decodeMonotoneLen (dyadicExp q) N_in) : ℕ) : ℚ))
        ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith
  · refine ⟨Polynomial.C 128 * (q + 1), fun N_in => ?_⟩
    simp only [shiftAffineGapS, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add,
      Polynomial.eval_one]
    push_cast
    set n0 := decodeMonotoneLen (dyadicExp q) N_in
    have hn0 : n0 ≤ N_in := decodeMonotoneLen_le (dyadicExp q) N_in
    have hq_le : q.eval n0 ≤ q.eval N_in := poly_eval_mono q hn0
    have hM_le : 2 ^ dyadicExp q n0 ≤ 16 * (q.eval N_in + 1) :=
      (two_pow_dyadicExp_le q n0).trans (by omega)
    have hM_pos : (0 : ℝ) < (2 : ℝ) ^ dyadicExp q n0 := by positivity
    have hden_le :
        (8 : ℝ) * (2 : ℝ) ^ dyadicExp q n0 ≤ 128 * (((q.eval N_in : ℕ) : ℝ) + 1) + 1 := by
      have hR : ((2 ^ dyadicExp q n0 : ℕ) : ℝ) ≤ 16 * (((q.eval N_in : ℕ) : ℝ) + 1) := by
        exact_mod_cast hM_le
      push_cast at hR
      linarith
    have hsub : (1 / 2 : ℝ) - (1 / 2 - 1 / (8 * (2 : ℝ) ^ dyadicExp q n0)) =
        1 / (8 * (2 : ℝ) ^ dyadicExp q n0) := by ring
    rw [hsub]
    exact one_div_le_one_div_of_le (by positivity) hden_le

/-- Symmetric clamping of an integer to `[-B, B]`. -/
@[expose] def clampInt (B x : ℤ) : ℤ :=
  if x < -B then -B else if B < x then B else x

theorem clampInt_eq_of_abs_le {B x : ℤ} (h : |x| ≤ B) : clampInt B x = x := by
  unfold clampInt
  rw [abs_le] at h
  split_ifs <;> omega

theorem natAbs_clampInt_le {B : ℤ} (hB : 0 ≤ B) (x : ℤ) :
    (clampInt B x).natAbs ≤ B.natAbs := by
  unfold clampInt
  split_ifs <;> omega

theorem computableInPolyTime_clampInt {γ : Type} {enc : γ ↪ List Bool} {B x : γ → ℤ}
    (hB : ComputableInPolyTime B enc encIntBin) (hx : ComputableInPolyTime x enc encIntBin) :
    ComputableInPolyTime (fun a => clampInt (B a) (x a)) enc encIntBin := by
  have hnegB := ComputableInPolyTime.intBin_neg.comp hB
  have hlt1 := ComputableInPolyTime.intBin_lt' hx hnegB
  have hlt2 := ComputableInPolyTime.intBin_lt' hB hx
  unfold clampInt
  simpa only [decide_eq_true_eq, Function.comp_def] using
    ComputableInPolyTime.ite hlt1 hnegB (ComputableInPolyTime.ite hlt2 hB hx)

theorem computableInPolyTime_shiftAffineInput {k : ℕ → ℕ}
    (hk : ComputableInPolyTime k encUnary encUnary) :
    ComputableInPolyTime (fun p : List Bool × ℕ => shiftAffineInput k p.1 p.2)
      (encPair encBits encUnary) encBits := by
  have hp1 : ComputableInPolyTime (fun p : List Bool × ℕ => p.1) (encPair encBits encUnary)
      encBits := ComputableInPolyTime.fst encBits encUnary
  have hp2 : ComputableInPolyTime (fun p : List Bool × ℕ => p.2) (encPair encBits encUnary)
      encUnary := ComputableInPolyTime.snd encBits encUnary
  have hkw : ComputableInPolyTime (fun p : List Bool × ℕ => k p.1.length)
      (encPair encBits encUnary) encUnary :=
    hk.comp (ComputableInPolyTime.length_bits.comp hp1)
  have hbin : ComputableInPolyTime (fun p : List Bool × ℕ => p.2)
      (encPair encBits encUnary) encNat :=
    ComputableInPolyTime.unary_to_binary.comp hp2
  have hlow := ComputableInPolyTime.bitsLow hkw hbin
  have happ := ComputableInPolyTime.bitsAppend hp1 hlow
  convert happ using 1
  funext ⟨x, i⟩
  rw [shiftAffineInput_eq_append]
  unfold Cslib.BitString.lowBits
  congr 1
  refine List.ext_getElem (by simp) fun r hr1 hr2 => by simp

/-- Single deterministic oracle query step of the telescoping trace estimator: queries the
affine-shifted oracle at `(shiftAffineInput k x st.1, M - 1)` with reply cap
`2 * w + 3 * (M - 1) + 16`, decodes the rational reply, scales by `2 M`, floors, clamps to
`[-4 M 2^w, 4 M 2^w]`, and accumulates into `st.2`. -/
@[expose] def telescopingStep (k : ℕ → ℕ) (wFn : List Bool → ℕ) (x : List Bool)
    (st : ℕ × ℤ) : WordQueryComp Unit (ℕ × ℤ) :=
  let M : ℕ := 2 ^ k x.length
  let w : ℕ := wFn x
  let precDen : ℕ := M - 1
  let limit : ℕ := 2 * w + 3 * precDen + 16
  let req := encApproxQuery (shiftAffineInput k x st.1, precDen)
  do
    let reply ← List.take limit <$> OracleComp.query ((), req)
    let est := decodeRat reply
    let raw := Rat.floor ((2 * (M : ℚ)) * est)
    let B : ℤ := 4 * (M : ℤ) * (2 : ℤ) ^ w
    pure (st.1 + 1, st.2 + clampInt B raw)

/-- Deterministic oracle program estimating `Re(Tr[H]) / 2^w` via `M - 1` queries to the
affine-shifted counting oracle (`main.tex`, Eq. (308)–(332) and Eq. (450)–(474)). -/
@[expose] def telescopingTraceProg (k : ℕ → ℕ) (wFn : List Bool → ℕ) (x : List Bool) :
    WordQueryComp Unit ℚ :=
  let M : ℕ := 2 ^ k x.length
  let w : ℕ := wFn x
  do
    let st ← OracleComp.iterate (M - 1) (telescopingStep k wFn x) (1, 0)
    pure (((M : ℚ) * (2 : ℚ) ^ w + (st.2 : ℚ)) / (2 * (M : ℚ) ^ 2 * (2 : ℚ) ^ w))

/-- Deterministic oracle decision program comparing `telescopingTraceProg` against `(c + s) / 2`. -/
@[expose] def telescopingDecisionProg (k : ℕ → ℕ) (wFn : List Bool → ℕ) (c s : ℕ → ℚ)
    (x : List Bool) : WordQueryComp Unit Bool :=
  do
    let est ← telescopingTraceProg k wFn x
    pure (decide ((c x.length + s x.length) / 2 ≤ est))

/-- The lifted deterministic `telescopingTraceProg` is strict oracle PPT (`IsOraclePPTOn`). -/
theorem isOraclePPTOn_telescopingTraceProg {k : ℕ → ℕ} {wFn : List Bool → ℕ}
    (hk : ComputableInPolyTime k encUnary encUnary)
    (hM_poly : ComputableInPolyTime (fun n => 2 ^ k n) encUnary encUnary)
    (hw : ComputableInPolyTime wFn encBits encUnary) :
    IsOraclePPTOn encBits encRat
      (fun x => OracleComp.interpret ProbOracleComp.query (telescopingTraceProg k wFn x)) := by
  let encSt := encPair encUnary encIntBin
  let EIn := encPair encBits encSt
  have hMx : ComputableInPolyTime (fun x : List Bool => 2 ^ k x.length) encBits encUnary :=
    hM_poly.comp ComputableInPolyTime.length_bits
  have hMsub : ComputableInPolyTime (fun x : List Bool => 2 ^ k x.length - 1) encBits encUnary :=
    ComputableInPolyTime.unary_sub.comp (hMx.prod (ComputableInPolyTime.const 1))
  -- Step is oracle PPT
  have hstep_ppt : IsOraclePPTOn EIn encSt
      (fun p => OracleComp.interpret ProbOracleComp.query (telescopingStep k wFn p.1 p.2)) := by
    have hp1 : ComputableInPolyTime (fun p : List Bool × (ℕ × ℤ) => p.1) EIn encBits :=
      ComputableInPolyTime.fst encBits encSt
    have hp2 : ComputableInPolyTime (fun p : List Bool × (ℕ × ℤ) => p.2) EIn encSt :=
      ComputableInPolyTime.snd encBits encSt
    have hidx : ComputableInPolyTime (fun p : List Bool × (ℕ × ℤ) => p.2.1) EIn encUnary :=
      (ComputableInPolyTime.fst encUnary encIntBin).comp hp2
    have hacc : ComputableInPolyTime (fun p : List Bool × (ℕ × ℤ) => p.2.2) EIn encIntBin :=
      (ComputableInPolyTime.snd encUnary encIntBin).comp hp2
    have hMp := hMx.comp hp1
    have hwp := hw.comp hp1
    have hprec := hMsub.comp hp1
    have hlimit : ComputableInPolyTime
        (fun p : List Bool × (ℕ × ℤ) => 2 * wFn p.1 + 3 * (2 ^ k p.1.length - 1) + 16)
        EIn encUnary :=
      ComputableInPolyTime.unary_add.comp
        ((ComputableInPolyTime.unary_add.comp
          ((ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 2).prod hwp)).prod
            (ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 3).prod hprec)))).prod
          (ComputableInPolyTime.const 16))
    have hshift : ComputableInPolyTime
        (fun p : List Bool × (ℕ × ℤ) => shiftAffineInput k p.1 p.2.1) EIn encBits :=
      (computableInPolyTime_shiftAffineInput hk).comp (hp1.prod hidx)
    have hreq : ComputableInPolyTime
        (fun p : List Bool × (ℕ × ℤ) =>
          encApproxQuery (shiftAffineInput k p.1 p.2.1, 2 ^ k p.1.length - 1)) EIn encBits :=
      ComputableInPolyTime.encoding_comp (output := encApproxQuery) (hshift.prod hprec)
    have hquery : IsOraclePPTOn EIn encBits
        (fun p => List.take (2 * wFn p.1 + 3 * (2 ^ k p.1.length - 1) + 16) <$>
          ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
            ((), encApproxQuery (shiftAffineInput k p.1 p.2.1, 2 ^ k p.1.length - 1))) :=
      IsOraclePPTOn.query_take () hreq hlimit
    -- Post-processing `(p, reply) ↦ (p.2.1 + 1, p.2.2 + clampInt B (floor (2*M*decodeRat reply)))`
    let EPost := encPair EIn encBits
    have hpost : ComputableInPolyTime
        (fun q : (List Bool × (ℕ × ℤ)) × List Bool =>
          let M : ℕ := 2 ^ k q.1.1.length
          let w : ℕ := wFn q.1.1
          let est := decodeRat q.2
          let raw := Rat.floor ((2 * (M : ℚ)) * est)
          let B : ℤ := 4 * (M : ℤ) * (2 : ℤ) ^ w
          (q.1.2.1 + 1, q.1.2.2 + clampInt B raw)) EPost encSt := by
      have hq1 := ComputableInPolyTime.fst EIn encBits
      have hq2 := ComputableInPolyTime.snd EIn encBits
      have hidx' := hidx.comp hq1
      have hacc' := hacc.comp hq1
      have hM' := hMp.comp hq1
      have hw' := hwp.comp hq1
      have hidx1 : ComputableInPolyTime (fun q : (List Bool × (ℕ × ℤ)) × List Bool => q.1.2.1 + 1)
          EPost encUnary :=
        ComputableInPolyTime.unary_add.comp (hidx'.prod (ComputableInPolyTime.const 1))
      have hest : ComputableInPolyTime (fun q : (List Bool × (ℕ × ℤ)) × List Bool => decodeRat q.2)
          EPost encRat :=
        computableInPolyTime_decodeRat.comp hq2
      have hMbin := ComputableInPolyTime.unary_to_binary.comp hM'
      have hMQ : ComputableInPolyTime
          (fun q : (List Bool × (ℕ × ℤ)) × List Bool => ((2 ^ k q.1.1.length : ℕ) : ℚ))
          EPost encRat :=
        ComputableInPolyTime.rat_natCast.comp hMbin
      have h2M : ComputableInPolyTime
          (fun q : (List Bool × (ℕ × ℤ)) × List Bool => (2 : ℚ) * ((2 ^ k q.1.1.length : ℕ) : ℚ))
          EPost encRat :=
        ComputableInPolyTime.rat_mul' (ComputableInPolyTime.const (2 : ℚ)) hMQ
      have hraw : ComputableInPolyTime
          (fun q : (List Bool × (ℕ × ℤ)) × List Bool =>
            Rat.floor ((2 * ((2 ^ k q.1.1.length : ℕ) : ℚ)) * decodeRat q.2)) EPost encIntBin :=
        ComputableInPolyTime.rat_floor' (ComputableInPolyTime.rat_mul' h2M hest)
      have hMInt : ComputableInPolyTime
          (fun q : (List Bool × (ℕ × ℤ)) × List Bool => ((2 ^ k q.1.1.length : ℕ) : ℤ))
          EPost encIntBin :=
        ComputableInPolyTime.intBin_natCast.comp hMbin
      have h2wInt : ComputableInPolyTime
          (fun q : (List Bool × (ℕ × ℤ)) × List Bool => ((2 : ℤ) ^ wFn q.1.1))
          EPost encIntBin := by
        have hb := ComputableInPolyTime.binary_two_pow.comp hw'
        simpa only [Nat.cast_pow, Nat.cast_ofNat, Function.comp_def] using
          ComputableInPolyTime.intBin_natCast.comp hb
      have hB : ComputableInPolyTime
          (fun q : (List Bool × (ℕ × ℤ)) × List Bool =>
            4 * ((2 ^ k q.1.1.length : ℕ) : ℤ) * (2 : ℤ) ^ wFn q.1.1) EPost encIntBin :=
        ComputableInPolyTime.intBin_mul'
          (ComputableInPolyTime.intBin_mul' (ComputableInPolyTime.const (4 : ℤ)) hMInt) h2wInt
      have hcl := computableInPolyTime_clampInt hB hraw
      exact hidx1.prod (ComputableInPolyTime.intBin_add' hacc' hcl)
    have hmap := hquery.map_with
      (f := fun (p : List Bool × (ℕ × ℤ)) (reply : List Bool) =>
        let M : ℕ := 2 ^ k p.1.length
        let w : ℕ := wFn p.1
        let est := decodeRat reply
        let raw := Rat.floor ((2 * (M : ℚ)) * est)
        let B : ℤ := 4 * (M : ℤ) * (2 : ℤ) ^ w
        (p.2.1 + 1, p.2.2 + clampInt B raw))
      hpost
    convert hmap using 1
    funext p
    simp only [telescopingStep, OracleComp.interpret_bind, OracleComp.interpret_map,
      OracleComp.interpret_query, OracleComp.interpret_pure, Functor.map_map]
    simp only [bind_map_left]
    rfl
  -- Bounded-state invariant across `M - 1` iterations
  let inv : List Bool → ℕ → ℕ × ℤ → Prop := fun x i st =>
    st.1 = i + 1 ∧ st.2.natAbs ≤ i * (4 * 2 ^ k x.length * 2 ^ wFn x)
  have hiter_size : PolyBounded (fun x : List Bool => (encBits x).length)
      (fun x => 4 * (2 ^ k x.length) + wFn x + 12) := by
    have h1 : PolyBounded (fun x : List Bool => (encBits x).length) (fun x => 2 ^ k x.length) := by
      simpa only [encUnary_apply, List.length_replicate] using hMx.polyBounded_length
    have h2 : PolyBounded (fun x : List Bool => (encBits x).length) wFn := by
      simpa only [encUnary_apply, List.length_replicate] using hw.polyBounded_length
    exact (((PolyBounded.const 4).mul h1).add h2).add (PolyBounded.const 12)
  have hiter := (IsOraclePPTOn.iterateWith_spec
    (input := encBits) (stateEncoding := encSt)
    (count := fun x => 2 ^ k x.length - 1)
    (initial := fun _ => (1, (0 : ℤ)))
    (step := fun x st => OracleComp.interpret ProbOracleComp.query (telescopingStep k wFn x st))
    hMsub (ComputableInPolyTime.const (1, (0 : ℤ))) hstep_ppt inv
    (fun x => ⟨rfl, by simp⟩)
    (fun x i st hi hinv next hnext => by
      simp only [telescopingStep, OracleComp.support, OracleComp.interpret_bind,
        OracleComp.interpret_map, OracleComp.interpret_query, OracleComp.interpret_pure,
        OracleComp.supportWith_bind, OracleComp.supportWith_map, OracleComp.supportWith_pure,
        Set.mem_iUnion, Set.mem_image, Set.mem_singleton_iff] at hnext
      obtain ⟨_, ⟨_, _, rfl⟩, rfl⟩ := hnext
      refine ⟨by omega, ?_⟩
      dsimp only
      set M : ℕ := 2 ^ k x.length
      set w : ℕ := wFn x
      set B : ℤ := 4 * (M : ℤ) * (2 : ℤ) ^ w
      have hBnn : 0 ≤ B := by positivity
      have hBabs : B.natAbs = 4 * M * 2 ^ w := by
        dsimp only [B]; zify; rw [abs_of_nonneg (by positivity)]
      have hcl : ∀ r : ℤ, (clampInt B r).natAbs ≤ 4 * M * 2 ^ w := fun r =>
        (natAbs_clampInt_le hBnn r).trans_eq hBabs
      have htri : ∀ r : ℤ, (st.2 + clampInt B r).natAbs ≤ st.2.natAbs + (clampInt B r).natAbs :=
        fun r => Int.natAbs_add_le _ _
      calc (st.2 + clampInt B _).natAbs
          ≤ st.2.natAbs + (clampInt B _).natAbs := htri _
        _ ≤ i * (4 * M * 2 ^ w) + 4 * M * 2 ^ w := Nat.add_le_add hinv.2 (hcl _)
        _ = (i + 1) * (4 * M * 2 ^ w) := by ring)
    hiter_size
    (fun x i st hi hinv => by
      set M : ℕ := 2 ^ k x.length
      set w : ℕ := wFn x
      have hM1 : 1 ≤ M := Nat.one_le_pow _ _ (by omega)
      have hiM : i ≤ M := by omega
      have hpair : (encSt st).length = 2 * st.1 + st.2.natAbs.size + 2 := by
        simp only [encSt, length_encPair, encUnary_apply, List.length_replicate, length_encIntBin]
        omega
      rw [hpair, hinv.1]
      have hpowM : M ≤ 2 ^ M := Nat.lt_two_pow_self.le
      have hmag : st.2.natAbs < 2 ^ (2 * M + w + 3) := by
        calc st.2.natAbs ≤ i * (4 * M * 2 ^ w) := hinv.2
          _ ≤ M * (4 * M * 2 ^ w) := Nat.mul_le_mul_right _ hiM
          _ ≤ 2 ^ M * (4 * 2 ^ M * 2 ^ w) :=
              Nat.mul_le_mul hpowM (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hpowM))
          _ = 2 ^ (2 * M + w + 2) := by rw [show 4 = 2 ^ 2 by norm_num]; ring
          _ < 2 ^ (2 * M + w + 3) := Nat.pow_lt_pow_right (by omega) (by omega)
      have hsz : st.2.natAbs.size ≤ 2 * M + w + 3 := Nat.size_le.mpr hmag
      omega)).1
  -- Final rational scaling `(M * 2^w + st.2) / (2 * M^2 * 2^w)`
  have hfin : ComputableInPolyTime
      (fun p : List Bool × (ℕ × ℤ) =>
        (((2 ^ k p.1.length : ℕ) : ℚ) * (2 : ℚ) ^ wFn p.1 + (p.2.2 : ℚ)) /
          (2 * ((2 ^ k p.1.length : ℕ) : ℚ) ^ 2 * (2 : ℚ) ^ wFn p.1))
      (encPair encBits encSt) encRat := by
    have hp1 := ComputableInPolyTime.fst encBits encSt
    have hp2 := ComputableInPolyTime.snd encBits encSt
    have hM' := hMx.comp hp1
    have hw' := hw.comp hp1
    have hMQ : ComputableInPolyTime
        (fun p : List Bool × (ℕ × ℤ) => ((2 ^ k p.1.length : ℕ) : ℚ))
        (encPair encBits encSt) encRat :=
      ComputableInPolyTime.rat_natCast.comp (ComputableInPolyTime.unary_to_binary.comp hM')
    have h2wQ : ComputableInPolyTime
        (fun p : List Bool × (ℕ × ℤ) => ((2 : ℚ) ^ wFn p.1))
        (encPair encBits encSt) encRat := by
      have hb := ComputableInPolyTime.binary_two_pow.comp hw'
      simpa only [Nat.cast_pow, Nat.cast_ofNat, Function.comp_def] using
        ComputableInPolyTime.rat_natCast.comp hb
    have hstQ : ComputableInPolyTime (fun p : List Bool × (ℕ × ℤ) => (p.2.2 : ℚ))
        (encPair encBits encSt) encRat :=
      ComputableInPolyTime.rat_intCast.comp ((ComputableInPolyTime.snd encUnary encIntBin).comp hp2)
    have hMsq : ComputableInPolyTime
        (fun p : List Bool × (ℕ × ℤ) => ((2 ^ k p.1.length : ℕ) : ℚ) ^ 2)
        (encPair encBits encSt) encRat := by
      simpa only [sq] using ComputableInPolyTime.rat_mul' hMQ hMQ
    exact ComputableInPolyTime.rat_div'
      (ComputableInPolyTime.rat_add' (ComputableInPolyTime.rat_mul' hMQ h2wQ) hstQ)
      (ComputableInPolyTime.rat_mul'
        (ComputableInPolyTime.rat_mul' (ComputableInPolyTime.const (2 : ℚ)) hMsq) h2wQ)
  have hfinal := hiter.map_with
    (f := fun (x : List Bool) (st : ℕ × ℤ) =>
      (((2 ^ k x.length : ℕ) : ℚ) * (2 : ℚ) ^ wFn x + (st.2 : ℚ)) /
        (2 * ((2 ^ k x.length : ℕ) : ℚ) ^ 2 * (2 : ℚ) ^ wFn x))
    hfin
  convert hfinal using 1
  funext x
  simp only [telescopingTraceProg, OracleComp.interpret_bind, OracleComp.interpret_pure,
    OracleComp.interpret_iterate, map_eq_bind_pure_comp, Function.comp_def]

/-- **Correctness of `telescopingTraceProg`**: for any positive operator `0 ≤ H ≤ I` on `Qubits w`
and any oracle `O` supplying valid `1 / M`-additive approximations to `[N_{≥ (M-i)/M}(H),
N_{≥ (M-i)/M - 1/(4M)}(H)]` with reply length `≤ 2 w + 3 (M - 1) + 16`, the deterministic oracle
program `telescopingTraceProg` estimates `Re(Tr[H]) / 2^w` within `3 / M`. -/
theorem telescopingTraceProg_error_le {k : ℕ → ℕ} {wFn : List Bool → ℕ} {x : List Bool}
    (H : Qubits (wFn x) →ₗ[ℂ] Qubits (wFn x)) (hH : H.IsPositive)
    (hle1 : ∀ ψ : Qubits (wFn x), ‖ψ‖ = 1 → RCLike.re (inner ℂ ψ (H ψ)) ≤ 1)
    (O : Unit × List Bool → List Bool)
    (hO : ∀ i ∈ Finset.Icc 1 (2 ^ k x.length - 1),
      ∃ est : ℚ,
        O ((), encApproxQuery (shiftAffineInput k x i, 2 ^ k x.length - 1)) = encRat est ∧
        (encRat est).length ≤ 2 * wFn x + 3 * (2 ^ k x.length - 1) + 16 ∧
        ∃ y : ℕ,
          countEigenvaluesGe H hH.isSymmetric
            (((2 ^ k x.length - i : ℕ) : ℝ) / ((2 ^ k x.length : ℕ) : ℝ)) ≤ y ∧
          y ≤ countEigenvaluesGe H hH.isSymmetric
            (((2 ^ k x.length - i : ℕ) : ℝ) / ((2 ^ k x.length : ℕ) : ℝ) -
              1 / (4 * ((2 ^ k x.length : ℕ) : ℝ))) ∧
          |(est : ℝ) - (y : ℝ)| ≤ (1 / ((2 ^ k x.length : ℕ) : ℝ)) * (2 : ℝ) ^ (wFn x)) :
    |((Id.run (OracleComp.interpret (m := Id) O (telescopingTraceProg k wFn x)) : ℚ) : ℝ) -
        RCLike.re (LinearMap.trace ℂ _ H) / (2 : ℝ) ^ (wFn x)| ≤
      3 / ((2 ^ k x.length : ℕ) : ℝ) := by
  set M : ℕ := 2 ^ k x.length
  have hM1 : 1 ≤ M := Nat.one_le_pow _ _ (by omega)
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
  have h2w_pos : (0 : ℝ) < (2 : ℝ) ^ (wFn x) := by positivity
  let replyVal (i : ℕ) : ℚ :=
    decodeRat ((O ((), encApproxQuery (shiftAffineInput k x i, M - 1))).take
      (2 * wFn x + 3 * (M - 1) + 16))
  let rawAt (i : ℕ) : ℤ := Rat.floor ((2 * (M : ℚ)) * replyVal i)
  let clampAt (i : ℕ) : ℤ := clampInt (4 * (M : ℤ) * (2 : ℤ) ^ (wFn x)) (rawAt i)
  -- Track the Id-interpreted iteration state
  have hiter_eq : ∀ j ≤ M - 1,
      Id.run (OracleComp.interpret (m := Id) O
        (OracleComp.iterate j (telescopingStep k wFn x) (1, 0))) =
      (j + 1, ∑ t ∈ Finset.Icc 1 j, clampAt t) := by
    intro j hj
    induction j with
    | zero =>
      simp only [OracleComp.iterate_zero, OracleComp.interpret_pure,
        Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0)]
      rfl
    | succ j ih =>
      rw [OracleComp.iterate_succ, OracleComp.interpret_bind]
      change Id.run (OracleComp.interpret (m := Id) O
        (telescopingStep k wFn x
          (Id.run (OracleComp.interpret (m := Id) O
            (OracleComp.iterate j (telescopingStep k wFn x) (1, 0)))))) = _
      rw [ih (by omega)]
      have hstep_val : Id.run (OracleComp.interpret (m := Id) O
          (telescopingStep k wFn x (j + 1, ∑ t ∈ Finset.Icc 1 j, clampAt t))) =
          (j + 1 + 1, (∑ t ∈ Finset.Icc 1 j, clampAt t) + clampAt (j + 1)) := by
        simp only [telescopingStep, OracleComp.interpret_bind, OracleComp.interpret_map,
          OracleComp.interpret_query, OracleComp.interpret_pure]
        rfl
      rw [hstep_val]
      have hIcc : Finset.Icc 1 (j + 1) = insert (j + 1) (Finset.Icc 1 j) := by
        ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp)]
      exact Prod.ext rfl (add_comm _ _)
  -- For every i ∈ [1..M-1], replyVal i = est and clamping is a no-op
  have hclamp_spec : ∀ i ∈ Finset.Icc 1 (M - 1),
      ∃ y : ℕ,
        countEigenvaluesGe H hH.isSymmetric (((M - i : ℕ) : ℝ) / (M : ℝ)) ≤ y ∧
        y ≤ countEigenvaluesGe H hH.isSymmetric
              (((M - i : ℕ) : ℝ) / (M : ℝ) - 1 / (4 * (M : ℝ))) ∧
        |((clampAt i : ℝ) / (2 * (M : ℝ))) - (y : ℝ)| ≤
          (3 / (2 * (M : ℝ))) * (2 : ℝ) ^ (wFn x) := by
    intro i hi
    obtain ⟨est, hOeq, hlen, y, hy1, hy2, hdist⟩ := hO i hi
    have hrv : replyVal i = est := by
      dsimp only [replyVal]
      rw [hOeq, List.take_of_length_le hlen, decodeRat_encRat]
    have hy_le : y ≤ 2 ^ wFn x := by
      have h1 := hy2.trans (countEigenvaluesGe_le_finrank H hH.isSymmetric _)
      simpa [Qubits] using h1
    have hyR : (y : ℝ) ≤ (2 : ℝ) ^ wFn x := by exact_mod_cast hy_le
    have hinv_le : (1 : ℝ) / (M : ℝ) ≤ 1 := by
      rw [div_le_one hMpos]; exact_mod_cast hM1
    have hest_abs : |(est : ℝ)| ≤ 2 * (2 : ℝ) ^ wFn x := by
      have hb := abs_sub_le_iff.mp hdist
      rw [abs_le]
      constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) y]
    have hraw_abs : |rawAt i| ≤ 4 * (M : ℤ) * (2 : ℤ) ^ wFn x := by
      rw [abs_le]
      have hscaled_abs : |((2 * (M : ℚ) * est : ℚ) : ℝ)| ≤ 4 * (M : ℝ) * (2 : ℝ) ^ wFn x := by
        push_cast
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hMpos]
        nlinarith
      have hscaled := abs_le.mp hscaled_abs
      have hfl_le : ((rawAt i : ℤ) : ℝ) ≤ ((2 * (M : ℚ) * est : ℚ) : ℝ) := by
        have : ((rawAt i : ℤ) : ℚ) ≤ 2 * (M : ℚ) * est := by
          dsimp only [rawAt]; rw [hrv]; exact Rat.floor_le _
        exact_mod_cast this
      have hfl_ge : (-(4 * (M : ℤ) * (2 : ℤ) ^ wFn x) : ℤ) ≤ rawAt i := by
        dsimp only [rawAt]; rw [hrv]
        by_contra hlt
        push Not at hlt
        have hlt_Z : Rat.floor (2 * (M : ℚ) * est) + 1 ≤ -(4 * (M : ℤ) * (2 : ℤ) ^ wFn x) := by
          omega
        have hlt_Q : ((Rat.floor (2 * (M : ℚ) * est) : ℤ) : ℚ) + 1 ≤
            (-(4 * (M : ℤ) * (2 : ℤ) ^ wFn x : ℤ) : ℚ) := by
          exact_mod_cast hlt_Z
        have hlt_R : (((Rat.floor (2 * (M : ℚ) * est) : ℤ) : ℝ) + 1) ≤
            -(4 * (M : ℝ) * (2 : ℝ) ^ wFn x) := by
          have : (((Rat.floor (2 * (M : ℚ) * est) : ℤ) : ℚ) + 1 : ℝ) ≤
              ((-(4 * (M : ℤ) * (2 : ℤ) ^ wFn x : ℤ) : ℚ) : ℝ) := by
            exact_mod_cast hlt_Q
          push_cast at this
          linarith
        have hgt : ((2 * (M : ℚ) * est : ℚ) : ℝ) <
            ((Rat.floor (2 * (M : ℚ) * est) : ℤ) : ℝ) + 1 := by
          have := Rat.lt_floor_add_one (2 * (M : ℚ) * est)
          have hR : ((2 * (M : ℚ) * est : ℚ) : ℝ) <
              (((Rat.floor (2 * (M : ℚ) * est) : ℤ) : ℚ) + 1 : ℝ) := by
            exact_mod_cast this
          push_cast at hR ⊢
          linarith
        linarith
      have hfl_hi : rawAt i ≤ 4 * (M : ℤ) * (2 : ℤ) ^ wFn x := by
        have h1 : ((rawAt i : ℤ) : ℝ) ≤ ((4 * (M : ℤ) * (2 : ℤ) ^ wFn x : ℤ) : ℝ) := by
          push_cast; linarith
        exact_mod_cast h1
      exact ⟨hfl_ge, hfl_hi⟩
    have hcl_eq : clampAt i = rawAt i := clampInt_eq_of_abs_le hraw_abs
    have hround : |((rawAt i : ℝ) / (2 * (M : ℝ))) - (est : ℝ)| ≤ 1 / (2 * (M : ℝ)) := by
      have hlo : (rawAt i : ℝ) ≤ 2 * (M : ℝ) * (est : ℝ) := by
        have : ((rawAt i : ℤ) : ℚ) ≤ 2 * (M : ℚ) * est := by
          dsimp only [rawAt]; rw [hrv]; exact Rat.floor_le _
        exact_mod_cast this
      have hhi : 2 * (M : ℝ) * (est : ℝ) < (rawAt i : ℝ) + 1 := by
        have : 2 * (M : ℚ) * est < ((rawAt i : ℤ) : ℚ) + 1 := by
          dsimp only [rawAt]; rw [hrv]
          simpa [Int.cast_add, Int.cast_one] using Rat.lt_floor_add_one (2 * (M : ℚ) * est)
        exact_mod_cast this
      rw [abs_le]
      have h2M : (0 : ℝ) < 2 * (M : ℝ) := by positivity
      constructor
      · rw [le_sub_iff_add_le, le_div_iff₀ h2M]
        have hmul : (-(1 / (2 * (M : ℝ))) + (est : ℝ)) * (2 * (M : ℝ)) =
            -1 + 2 * (M : ℝ) * (est : ℝ) := by field_simp [h2M.ne']
        linarith
      · rw [sub_le_iff_le_add, div_le_iff₀ h2M]
        have hmul : (1 / (2 * (M : ℝ)) + (est : ℝ)) * (2 * (M : ℝ)) =
            1 + 2 * (M : ℝ) * (est : ℝ) := by field_simp [h2M.ne']
        linarith
    have h1_le_2w : (1 : ℝ) ≤ (2 : ℝ) ^ wFn x := by
      exact_mod_cast Nat.one_le_pow (wFn x) 2 (by omega)
    refine ⟨y, hy1, hy2, ?_⟩
    rw [hcl_eq]
    calc |((rawAt i : ℝ) / (2 * (M : ℝ))) - (y : ℝ)|
        = |(((rawAt i : ℝ) / (2 * (M : ℝ))) - (est : ℝ)) + ((est : ℝ) - (y : ℝ))| := by ring_nf
      _ ≤ |((rawAt i : ℝ) / (2 * (M : ℝ))) - (est : ℝ)| + |(est : ℝ) - (y : ℝ)| := abs_add_le _ _
      _ ≤ 1 / (2 * (M : ℝ)) + (1 / (M : ℝ)) * (2 : ℝ) ^ wFn x := add_le_add hround hdist
      _ ≤ (1 / (2 * (M : ℝ))) * (2 : ℝ) ^ wFn x + (1 / (M : ℝ)) * (2 : ℝ) ^ wFn x := by
          gcongr; nlinarith [show (0 : ℝ) < 1 / (2 * (M : ℝ)) by positivity]
      _ = (3 / (2 * (M : ℝ))) * (2 : ℝ) ^ wFn x := by ring
  -- Apply telescoping_trace_approx_bound from SpectralAndGap
  have hdim : Module.finrank ℂ (Qubits (wFn x)) = 2 ^ wFn x := by simp [Qubits]
  have htel := telescoping_trace_approx_bound hH hle1 hM1
    (eps := 3 / (2 * (M : ℝ))) (by positivity)
    (fun i => (clampAt i : ℝ) / (2 * (M : ℝ)))
    (by
      intro i hi
      simpa only [hdim, Nat.cast_pow, Nat.cast_ofNat] using hclamp_spec i hi)
  rw [hdim, Nat.cast_pow, Nat.cast_ofNat] at htel
  have hprog_eq :
      ((Id.run (OracleComp.interpret (m := Id) O (telescopingTraceProg k wFn x)) : ℚ) : ℝ) =
      ((1 / (2 * (M : ℝ))) * (2 : ℝ) ^ wFn x +
        (1 / (M : ℝ)) * ∑ i ∈ Finset.Icc 1 (M - 1), ((clampAt i : ℝ) / (2 * (M : ℝ)))) /
      (2 : ℝ) ^ wFn x := by
    have hval : Id.run (OracleComp.interpret (m := Id) O (telescopingTraceProg k wFn x)) =
        (((M : ℚ) * (2 : ℚ) ^ wFn x +
          ((∑ t ∈ Finset.Icc 1 (M - 1), clampAt t : ℤ) : ℚ)) /
          (2 * (M : ℚ) ^ 2 * (2 : ℚ) ^ wFn x)) := by
      have h1 : Id.run (OracleComp.interpret (m := Id) O (telescopingTraceProg k wFn x)) =
          let st := Id.run (OracleComp.interpret (m := Id) O
            (OracleComp.iterate (M - 1) (telescopingStep k wFn x) (1, 0)))
          (((M : ℚ) * (2 : ℚ) ^ wFn x + (st.2 : ℚ)) /
            (2 * (M : ℚ) ^ 2 * (2 : ℚ) ^ wFn x)) := by
        simp only [telescopingTraceProg, OracleComp.interpret_bind, OracleComp.interpret_pure]
        rfl
      rw [h1, hiter_eq (M - 1) le_rfl]
    rw [hval]
    push_cast
    rw [← Finset.sum_div]
    field_simp [hMpos.ne', h2w_pos.ne']
  rw [hprog_eq, ← sub_div, abs_div, abs_of_pos h2w_pos, div_le_iff₀ h2w_pos]
  calc |(1 / (2 * (M : ℝ))) * (2 : ℝ) ^ wFn x +
          (1 / (M : ℝ)) * ∑ i ∈ Finset.Icc 1 (M - 1), (clampAt i : ℝ) / (2 * (M : ℝ)) -
          RCLike.re (LinearMap.trace ℂ (Qubits (wFn x)) H)|
      ≤ (2 : ℝ) ^ wFn x / (2 * (M : ℝ)) + (2 : ℝ) ^ wFn x / (M : ℝ) +
          3 / (2 * (M : ℝ)) * (2 : ℝ) ^ wFn x := by
        simpa only [M, Nat.cast_pow, Nat.cast_ofNat] using htel
    _ = 3 / (M : ℝ) * (2 : ℝ) ^ wFn x := by ring

/-- **Reusable decision-problem reduction**: any promise problem `Q` whose yes/no instances are
separated by `Re(Tr[H_x]) / 2^{w(x)} ≥ c(|x|)` vs. `≤ s(|x|)` (with inverse-polynomial gap `q`)
belongs to `PromisePWithOracle` given an admissible oracle for `shiftAffine` at `dyadicExp q`. -/
theorem telescopingDecisionProg_mem_PromisePWithOracle {α : Type} {enc : α ↪ List Bool}
    {Q : PromiseProblem α} {c s : ℕ → ℚ} (hgap : HasInversePolyGap c s)
    {Valid : (List Bool × ℕ) → List Bool → Prop}
    {q : Polynomial ℕ} (hq : ∀ n : ℕ, 1 / (((q.eval n : ℕ) : ℝ) + 1) ≤ (c n : ℝ) - (s n : ℝ))
    (wFn : List Bool → ℕ) (hw : ComputableInPolyTime wFn encBits encUnary)
    (H : ∀ x : List Bool, Qubits (wFn x) →ₗ[ℂ] Qubits (wFn x))
    (hHpos : ∀ x, (H x).IsPositive)
    (hHle1 : ∀ x, ∀ ψ : Qubits (wFn x), ‖ψ‖ = 1 → RCLike.re (inner ℂ ψ (H x ψ)) ≤ 1)
    (hsep : ∀ a,
      (a ∈ Q.yes → (c (enc a).length : ℝ) ≤
        RCLike.re (LinearMap.trace ℂ _ (H (enc a))) / (2 : ℝ) ^ (wFn (enc a))) ∧
      (a ∈ Q.no →
        RCLike.re (LinearMap.trace ℂ _ (H (enc a))) / (2 : ℝ) ^ (wFn (enc a)) ≤
          (s (enc a).length : ℝ)))
    (hValid_spec : ∀ x i, i ∈ Finset.Icc 1 (2 ^ dyadicExp q x.length - 1) →
      ∀ reply, Valid (shiftAffineInput (dyadicExp q) x i, 2 ^ dyadicExp q x.length - 1) reply →
        ∃ est : ℚ,
          reply = encRat est ∧
          (encRat est).length ≤ 2 * wFn x + 3 * (2 ^ dyadicExp q x.length - 1) + 16 ∧
          ∃ y : ℕ,
            countEigenvaluesGe (H x) (hHpos x).isSymmetric
              (((2 ^ dyadicExp q x.length - i : ℕ) : ℝ) / ((2 ^ dyadicExp q x.length : ℕ) : ℝ)) ≤
              y ∧
            y ≤ countEigenvaluesGe (H x) (hHpos x).isSymmetric
              (((2 ^ dyadicExp q x.length - i : ℕ) : ℝ) / ((2 ^ dyadicExp q x.length : ℕ) : ℝ) -
                1 / (4 * ((2 ^ dyadicExp q x.length : ℕ) : ℝ))) ∧
            |(est : ℝ) - (y : ℝ)| ≤
              (1 / ((2 ^ dyadicExp q x.length : ℕ) : ℝ)) * (2 : ℝ) ^ (wFn x)) :
    Q ∈ PromisePWithOracle enc encApproxQuery Valid := by
  let k := dyadicExp q
  have hk := computableInPolyTime_dyadicExp q
  have hM := computableInPolyTime_two_pow_dyadicExp q
  have htrace := isOraclePPTOn_telescopingTraceProg hk hM hw
  -- Build poly-time post-check `decide ((c x.length + s x.length) / 2 ≤ est)`
  have hdec_ppt : IsOraclePPTOn enc encBool
      (fun a => OracleComp.interpret ProbOracleComp.query
        (telescopingDecisionProg k wFn c s (enc a))) := by
    have hprep : ComputableInPolyTime (fun a : α => enc a) enc encBits :=
      ComputableInPolyTime.of_eq fun _ => rfl
    have htrace_a := htrace.preprocess hprep
    have hpost : ComputableInPolyTime
        (fun p : α × ℚ => decide ((c (enc p.1).length + s (enc p.1).length) / 2 ≤ p.2))
        (encPair enc encRat) encBool := by
      have hp1 := ComputableInPolyTime.fst enc encRat
      have hp2 := ComputableInPolyTime.snd enc encRat
      have hlen : ComputableInPolyTime (fun p : α × ℚ => (enc p.1).length)
          (encPair enc encRat) encUnary :=
        ComputableInPolyTime.length_bits.comp (hprep.comp hp1)
      have hmid : ComputableInPolyTime
          (fun p : α × ℚ => (c (enc p.1).length + s (enc p.1).length) / 2)
          (encPair enc encRat) encRat :=
        ComputableInPolyTime.rat_div'
          (ComputableInPolyTime.rat_add' (hgap.computable_c.comp hlen)
            (hgap.computable_s.comp hlen))
          (ComputableInPolyTime.const (2 : ℚ))
      exact ComputableInPolyTime.rat_le' hmid hp2
    have hmap := htrace_a.map_with
      (f := fun (a : α) (est : ℚ) => decide ((c (enc a).length + s (enc a).length) / 2 ≤ est))
      hpost
    convert hmap using 1
    funext a
    simp only [telescopingDecisionProg, OracleComp.interpret_bind, OracleComp.interpret_pure,
      map_eq_bind_pure_comp, Function.comp_def]
    rfl
  rw [mem_PromisePWithOracle]
  refine ⟨fun a => telescopingDecisionProg k wFn c s (enc a), hdec_ppt, fun O hO => ?_⟩
  have herr (x : List Bool) :
      |((Id.run (OracleComp.interpret (m := Id) O (telescopingTraceProg k wFn x)) : ℚ) : ℝ) -
          RCLike.re (LinearMap.trace ℂ _ (H x)) / (2 : ℝ) ^ (wFn x)| ≤
        3 / ((2 ^ k x.length : ℕ) : ℝ) :=
    telescopingTraceProg_error_le (H x) (hHpos x) (hHle1 x) O fun i hi =>
        hValid_spec x i hi _ (admissibleOracle_iff.mp hO (shiftAffineInput k x i, 2 ^ k x.length -
          1))
  have hmargin (n : ℕ) :
      3 / ((2 ^ k n : ℕ) : ℝ) < ((c n : ℝ) - (s n : ℝ)) / 2 := by
    have hMge : (8 : ℝ) * (((q.eval n : ℕ) : ℝ) + 1) ≤ ((2 ^ k n : ℕ) : ℝ) := by
      exact_mod_cast eight_mul_le_two_pow_dyadicExp q n
    have hMpos : (0 : ℝ) < ((2 ^ k n : ℕ) : ℝ) := by positivity
    have hqpos : (0 : ℝ) < ((q.eval n : ℕ) : ℝ) + 1 := by positivity
    have h1 : 3 / ((2 ^ k n : ℕ) : ℝ) ≤ 3 / (8 * (((q.eval n : ℕ) : ℝ) + 1)) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) hMge
    have h2 : 3 / (8 * (((q.eval n : ℕ) : ℝ) + 1)) <
        (1 / (((q.eval n : ℕ) : ℝ) + 1)) / 2 := by
      have : (1 / (((q.eval n : ℕ) : ℝ) + 1)) / 2 -
          3 / (8 * (((q.eval n : ℕ) : ℝ) + 1)) =
          1 / (8 * (((q.eval n : ℕ) : ℝ) + 1)) := by field_simp [hqpos.ne']; ring
      linarith [show (0 : ℝ) < 1 / (8 * (((q.eval n : ℕ) : ℝ) + 1)) by positivity]
    have h3 : (1 / (((q.eval n : ℕ) : ℝ) + 1)) / 2 ≤ ((c n : ℝ) - (s n : ℝ)) / 2 := by
      linarith [hq n]
    linarith
  have hdec_eq (a : α) :
      OracleComp.interpret (m := Id) O (telescopingDecisionProg k wFn c s (enc a)) =
        decide ((c (enc a).length + s (enc a).length) / 2 ≤
          Id.run (OracleComp.interpret (m := Id) O (telescopingTraceProg k wFn (enc a)))) := by
    simp only [telescopingDecisionProg, OracleComp.interpret_bind, OracleComp.interpret_pure]
    rfl
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩
  · rw [hdec_eq a, decide_eq_true_eq]
    have h1 := (abs_sub_le_iff.mp (herr (enc a))).2
    have h2 := (hsep a).1 ha
    have h3 := hmargin (enc a).length
    have hR : (((c (enc a).length + s (enc a).length) / 2 : ℚ) : ℝ) ≤
        ((Id.run (OracleComp.interpret (m := Id) O (telescopingTraceProg k wFn (enc a))) : ℚ) :
          ℝ) := by
      push_cast; linarith
    exact_mod_cast hR
  · rw [hdec_eq a, decide_eq_false_iff_not, not_le]
    have h1 := (abs_sub_le_iff.mp (herr (enc a))).1
    have h2 := (hsep a).2 ha
    have h3 := hmargin (enc a).length
    have hR :
        ((Id.run (OracleComp.interpret (m := Id) O (telescopingTraceProg k wFn (enc a))) : ℚ) :
          ℝ) <
        (((c (enc a).length + s (enc a).length) / 2 : ℚ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast hR

end TelescopingEngine

/-! ### Part 4: Theorem 1 forward inclusion (`AvgAcceptProb ∈ P^A`, `BQP ⊆ P^A ⊆ BPP^A`) -/

section Theorem1Forward

/-- **Theorem 1 forward core (`main.tex:304-334`)**: for every `UniformVerifierFamily V` and
inverse-polynomial gap `(c, s)`, `avgAcceptProb V c s hgap` lies in `PromisePWithOracle` for the
affine-shifted verifier `shiftAffineVerifier V (dyadicExp q) _`. -/
theorem theorem1_avgAcceptProb_mem_PromiseP_oracle (V : UniformVerifierFamily) (c s : ℕ → ℚ)
    (hgap : HasInversePolyGap c s) :
    ∃ (V' : UniformVerifierFamily) (c' s' : ℕ → ℚ) (_ : HasInversePolyGap c' s'),
      avgAcceptProb V c s hgap ∈
        PromisePWithOracle encBits encApproxQuery (ValidSharpBQPApprox V' c' s') := by
  obtain ⟨q, hq⟩ := hgap.exists_gap
  let k := dyadicExp q
  have hk := computableInPolyTime_dyadicExp q
  have hmono := dyadicExp_monotone q
  let V' := shiftAffineVerifier V k hk
  refine ⟨V', fun _ => (1 / 2 : ℚ), shiftAffineGapS q, hasInversePolyGap_shiftAffine q, ?_⟩
  refine telescopingDecisionProg_mem_PromisePWithOracle hgap hq
    (fun x => V.witnessLength x.length)
    (V.computableInPolyTime_witnessLength.comp ComputableInPolyTime.length_bits)
    (fun x => V.acceptOp x)
    (fun x => V.isPositive_acceptOp x)
    (fun x ψ hψ => by
      rw [V.re_inner_acceptOp]
      simpa [hψ] using V.acceptProb_le x ψ)
    (fun x => ⟨fun hx => by rw [mem_avgAcceptProb_yes, verifierAvgAcceptProb_eq] at hx; exact hx,
      fun hx => by rw [mem_avgAcceptProb_no, verifierAvgAcceptProb_eq] at hx; exact hx⟩)
    (fun x i hi reply hv => ?_)
  have hlen := length_encRat_validSharpBQPApprox_le hv
  rw [shiftAffineVerifier_witnessLength V hk hmono x i] at hlen
  rw [validSharpBQPApprox_iff] at hv
  obtain ⟨est, rfl, _, happrox⟩ := hv
  rw [isAdditiveApprox_iff] at happrox
  obtain ⟨y, hy, hdist⟩ := happrox
  rw [mem_sharpBQPInterval] at hy
  rw [shiftAffineVerifier_witnessLength V hk hmono x i] at hdist
  set M := 2 ^ k x.length
  have hM1 : 1 ≤ M := Nat.one_le_pow _ _ (by omega)
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
  have hi_lt : i < M := by simp only [Finset.mem_Icc] at hi; omega
  have hMcast : (2 : ℝ) ^ dyadicExp q x.length = (M : ℝ) := by dsimp only [M, k]; push_cast; rfl
  have hshift_c : countEigenvaluesGe (V'.acceptOp (shiftAffineInput k x i))
      (V'.isPositive_acceptOp _).isSymmetric ((1 / 2 : ℚ) : ℝ) =
      countEigenvaluesGe (V.acceptOp x) (V.isPositive_acceptOp x).isSymmetric
        (((M - i : ℕ) : ℝ) / (M : ℝ)) := by
    have hEq := countEigenvaluesGe_shiftAffineVerifier V hk hmono x hi_lt
      (((M - i : ℕ) : ℝ) / (M : ℝ))
    have hval : (1 / 2 : ℝ) * (((M - i : ℕ) : ℝ) / (M : ℝ)) +
        (i : ℝ) / (2 * (2 : ℝ) ^ dyadicExp q x.length) = ((1 / 2 : ℚ) : ℝ) := by
      have hsub : ((M - i : ℕ) : ℝ) = (M : ℝ) - (i : ℝ) := by
        rw [Nat.cast_sub (by omega)]
      rw [hsub, hMcast]; push_cast; field_simp [hMpos.ne']; ring
    dsimp only at hEq
    rw [hval] at hEq
    exact hEq
  have hshift_s : countEigenvaluesGe (V'.acceptOp (shiftAffineInput k x i))
      (V'.isPositive_acceptOp _).isSymmetric (shiftAffineGapS q (shiftAffineInput k x i).length) =
      countEigenvaluesGe (V.acceptOp x) (V.isPositive_acceptOp x).isSymmetric
        (((M - i : ℕ) : ℝ) / (M : ℝ) - 1 / (4 * (M : ℝ))) := by
    have hEq := countEigenvaluesGe_shiftAffineVerifier V hk hmono x hi_lt
      (((M - i : ℕ) : ℝ) / (M : ℝ) - 1 / (4 * (M : ℝ)))
    have hval : (1 / 2 : ℝ) * (((M - i : ℕ) : ℝ) / (M : ℝ) - 1 / (4 * (M : ℝ))) +
        (i : ℝ) / (2 * (2 : ℝ) ^ dyadicExp q x.length) =
        (shiftAffineGapS q (shiftAffineInput k x i).length : ℝ) := by
      rw [length_shiftAffineInput, shiftAffineGapS_apply]
      have hsub : ((M - i : ℕ) : ℝ) = (M : ℝ) - (i : ℝ) := by
        rw [Nat.cast_sub (by omega)]
      rw [hsub]
      push_cast
      rw [hMcast]
      field_simp [hMpos.ne']; ring
    dsimp only at hEq
    rw [hval] at hEq
    exact hEq
  rw [hshift_c, hshift_s] at hy
  have hprec_cast : (((M - 1 : ℕ) : ℝ) + 1) = (M : ℝ) := by
    exact_mod_cast Nat.sub_add_cancel hM1
  rw [hprec_cast] at hdist
  exact ⟨est, rfl, hlen, y, hy.1, hy.2, hdist⟩

/-- Embed any `UniformCircuitFamily` as a zero-witness `UniformVerifierFamily` whose average
acceptance probability equals `F.acceptProb`. -/
def circuitToVerifier (F : UniformCircuitFamily) : UniformVerifierFamily where
  width := F.width
  witnessLength _ := 0
  gates := F.gates
  computableInPolyTime_width := F.computableInPolyTime_width
  computableInPolyTime_witnessLength := ComputableInPolyTime.const 0
  computableInPolyTime_gates := F.computableInPolyTime_gates
  le_width := F.le_width
  width_pos := F.width_pos
  add_witnessLength_le n := by simpa using F.le_width n
  wellFormed := F.wellFormed

theorem verifierAvgAcceptProb_circuitToVerifier (F : UniformCircuitFamily) (x : List Bool) :
    verifierAvgAcceptProb (circuitToVerifier F) x = F.acceptProb x := by
  rw [verifierAvgAcceptProb_eq]
  set V := circuitToVerifier F
  have hw : V.witnessLength x.length = 0 := rfl
  let z0 : Fin (V.witnessLength x.length) → Bool := fun _ => false
  have hS := (V.isPositive_acceptOp x).isSymmetric
  have hsum : RCLike.re (LinearMap.trace ℂ _ (V.acceptOp x)) =
      ∑ i, hS.eigenvalues rfl i := by
    simpa using hS.re_trace_pow_eq_sum_eigenvalues rfl 1
  rw [hsum, show (2 : ℝ) ^ V.witnessLength x.length = 1 by rw [hw]; norm_num, div_one]
  have hcard : Module.finrank ℂ (Qubits (V.witnessLength x.length)) = 1 := by
    simp [Qubits, hw]
  have huniv : (Finset.univ : Finset (Fin (Module.finrank ℂ (Qubits (V.witnessLength x.length))))) =
      {⟨0, by omega⟩} := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact Fin.ext (by omega)
  rw [huniv, Finset.sum_singleton, hS.eigenvalues_eq_re_inner rfl, V.re_inner_acceptOp]
  set e0 := hS.eigenvectorBasis rfl ⟨0, by omega⟩
  have he0_norm : ‖e0‖ = 1 := (hS.eigenvectorBasis rfl).norm_eq_one ⟨0, by omega⟩
  have he0_eq : e0 = e0.ofLp z0 • ket z0 := by
    ext y
    have hy : y = z0 := by funext i; exact Fin.elim0 (hw ▸ i)
    subst hy
    simp [ket]
  have hc_norm : ‖e0.ofLp z0‖ = 1 := by
    have h1 : ‖e0‖ = ‖e0.ofLp z0‖ * ‖ket z0‖ := by
      conv_lhs => rw [he0_eq]
      exact norm_smul _ _
    rw [he0_norm, norm_ket, mul_one] at h1
    exact h1.symm
  rw [he0_eq, V.acceptProb_smul, hc_norm, one_pow, one_mul,
    V.acceptProb_ket_of_witnessLength_eq_zero x hw z0]
  rfl

/-- **Theorem 1 forward (`PromiseBQP ⊆ ⋃ P^A`)**: every problem in `PromiseBQP enc` is decided in
deterministic polynomial time with an additive-error `#BQP` approximation oracle. -/
theorem theorem1_BQP_subset_P_oracle {α : Type} {enc : α ↪ List Bool} :
    PromiseBQP enc ⊆
      ⋃ V : UniformVerifierFamily, ⋃ c : ℕ → ℚ, ⋃ s : ℕ → ℚ, ⋃ _ : HasInversePolyGap c s,
        PromisePWithOracle enc encApproxQuery (ValidSharpBQPApprox V c s) := by
  intro Q hQ
  rw [mem_PromiseBQP_iff_constant_gap, mem_PromiseBQPWithGap] at hQ
  obtain ⟨F, hF⟩ := hQ
  set V := circuitToVerifier F
  have havg := theorem1_avgAcceptProb_mem_PromiseP_oracle V
    (fun _ => (2 / 3 : ℚ)) (fun _ => (1 / 3 : ℚ)) hasInversePolyGap_two_thirds_one_third
  obtain ⟨V', c', s', hgap', hP⟩ := havg
  rw [Set.mem_iUnion]
  refine ⟨V', ?_⟩
  rw [Set.mem_iUnion]
  refine ⟨c', ?_⟩
  rw [Set.mem_iUnion]
  refine ⟨s', ?_⟩
  rw [Set.mem_iUnion]
  refine ⟨hgap', ?_⟩
  rw [mem_PromisePWithOracle] at hP ⊢
  obtain ⟨M, hPPT, hdet⟩ := hP
  refine ⟨fun a => M (enc a), hPPT.preprocess (ComputableInPolyTime.of_eq fun _ => rfl),
    fun O hO => ?_⟩
  obtain ⟨hyes, hno⟩ := hdet O hO
  refine ⟨fun a ha => hyes (enc a) ?_, fun a ha => hno (enc a) ?_⟩
  · rw [mem_avgAcceptProb_yes, verifierAvgAcceptProb_circuitToVerifier]
    exact (hF a).1 ha
  · rw [mem_avgAcceptProb_no, verifierAvgAcceptProb_circuitToVerifier]
    exact (hF a).2 ha

/-- **Theorem 1 forward (`PromiseBQP ⊆ ⋃ BPP^A`)**: immediate corollary of
`theorem1_BQP_subset_P_oracle` via `P^A ⊆ BPP^A`. -/
theorem theorem1_BQP_subset_BPP_oracle {α : Type} {enc : α ↪ List Bool} :
    PromiseBQP enc ⊆
      ⋃ V : UniformVerifierFamily, ⋃ c : ℕ → ℚ, ⋃ s : ℕ → ℚ, ⋃ _ : HasInversePolyGap c s,
        PromiseBPPWithOracle enc encApproxQuery (ValidSharpBQPApprox V c s) := by
  intro Q hQ
  have hP := theorem1_BQP_subset_P_oracle hQ
  simp only [Set.mem_iUnion] at hP ⊢
  obtain ⟨V, c, s, hgap, hmem⟩ := hP
  exact ⟨V, c, s, hgap, PromisePWithOracle_subset_PromiseBPPWithOracle hmem⟩

end Theorem1Forward

end Papers.arxiv_2411_02602
