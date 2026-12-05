module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Scott Aaronson, Sabee Grewal, Vishnu Iyer,
   Simon C. Marshall, Ronak Ramachandran, "PDQMA = DQMA = NEXP: QMA With Hidden Variables and
   Non-collapsing Measurements", arXiv:2403.02543, https://arxiv.org/abs/2403.02543. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Classical
public import CslibFrontier.Computability.Circuit.Quantum.Code
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import Papers.arxiv_2403_02543.Defs
public import Papers.arxiv_2403_02543.JuggleEscapeSweep
public import Papers.arxiv_2403_02543.PDQMALowerCore
public import Papers.arxiv_2403_02543.PDQMAProtocol

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Foundations.Data.BitString.List.Binary
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2403_02543.ReversibleClean

/-!
# Verifier Construction and Exact State Trajectory for `NEXP ⊆ DQMA`

Constructs the P-uniform `DQPVerifier` `dqmaLowerVerifier` for any 2-query constant-alphabet PCP
verifier via the interleaved conflict-escape and hash-juggling architecture, certifies its
polynomial-time uniformity and well-formedness, and proves exact post-initialization amplitudes,
checkpoint state invariance, gate-slice extraction, and fiber/block invariance lemmas.

## Main definitions

* `Papers.arxiv_2403_02543.dqmaHashK`, `dqmaJuggleRounds`, `dqmaConfSweeps`, `dqmaTotalWidth`:
  polynomial-time protocol parameters for `NEXP ⊆ DQMA`.
* `Papers.arxiv_2403_02543.dqmaLowerGates`, `dqmaLowerAcceptFn`, `dqmaLowerVerifier`:
  interleaved `DQP` verifier combining clean fiber projection, repeated `escapeSweep` conflict
  amplification on the `y`-register, and `hashJuggleStep` witness mixing.
* `Papers.arxiv_2403_02543.dqmaPostState`, `dqmaInitState`: exact basis states and superposition
  immediately after the initialization and fiber-projection prefix.

## Main results

* `Papers.arxiv_2403_02543.stateAt_dqmaLowerGates_init`: exact `stateAt` after the prefix.
* `Papers.arxiv_2403_02543.stateAt_dqmaLowerGates_sample`,
  `Papers.arxiv_2403_02543.stateAt_dqmaLowerGates_afterConf`: state restoration at every sample
  and post-escape checkpoint.
* `Papers.arxiv_2403_02543.isMatrixBlock_dqmaLowerGates_fiber`,
  `Papers.arxiv_2403_02543.isMatrixBlock_dqmaLowerGates_confBlock`: fiber and `y`-register block
  invariance across the entire post-prefix circuit.
-/

public section

namespace Papers.arxiv_2403_02543

open Cslib Cslib.BitString Cslib.Complexity Cslib.Quantum Cslib.Quantum.GateCode
open Turing.MultiTapeTM ComputableInPolyTime Matrix Finset Real
open scoped BigOperators

/-! ### Part 1: Protocol Parameters and Interleaved `DQP` Circuit -/

/-- Hash output bit-width `k = (2 * p^6).size` for juggling any fiber of size `≤ p^6`. -/
def dqmaHashK (K : ℕ) (N : ℕ → ℕ) (n : ℕ) : ℕ :=
  (2 * powCap6 (fiberPrime K N n) 6).size

/-- Number of interleaved super-rounds `16 * p^6 * (7 * b + 30)`. -/
def dqmaJuggleRounds (K : ℕ) (N : ℕ → ℕ) (n : ℕ) : ℕ :=
  16 * powCap6 (fiberPrime K N n) 6 * (7 * fiberElemBits K N n + 30)

/-- Number of consecutive phase-agnostic `escapeSweep` repetitions per conflict-check block. -/
def dqmaConfSweeps (K : ℕ) (N : ℕ → ℕ) (n : ℕ) : ℕ :=
  6400 * fiberElemBits K N n * (2 ^ 24 + 2 * fiberPrime K N n) * (7 * fiberElemBits K N n + 30)

theorem dqmaJuggleRounds_eq (K : ℕ) (N : ℕ → ℕ) (n : ℕ) :
    dqmaJuggleRounds K N n = 16 * (fiberPrime K N n) ^ 6 * (7 * fiberElemBits K N n + 30) := by
  unfold dqmaJuggleRounds; rw [powCap6_eq_pow le_rfl]

theorem dqmaConfSweeps_eq (K : ℕ) (N : ℕ → ℕ) (n : ℕ) :
    dqmaConfSweeps K N n =
      6400 * fiberElemBits K N n * (2 ^ 24 + 2 * fiberPrime K N n) *
        (7 * fiberElemBits K N n + 30) := by
  unfold dqmaConfSweeps; rfl

/-- Total qubit register width of `dqmaLowerVerifier`. -/
@[expose] def dqmaTotalWidth (K : ℕ) (N outStart hashOutStart : ℕ → ℕ) (n : ℕ) : ℕ :=
  let W := fiberWitLen K N n
  let b := fiberElemBits K N n
  let kW := dqmaHashK K N n
  let ancStart := outStart n + fiberOutLen K N n
  ancStart + (hashOutStart (W + kW) + (W + kW)) + (hashOutStart (b + (b + 1)) + (b + (b + 1)))

theorem dqmaTotalWidth_eq (K : ℕ) (N outStart hashOutStart : ℕ → ℕ) (n : ℕ) :
    dqmaTotalWidth K N outStart hashOutStart n =
      let W := fiberWitLen K N n
      let b := fiberElemBits K N n
      let kW := dqmaHashK K N n
      let ancStart := outStart n + fiberOutLen K N n
      ancStart + (hashOutStart (W + kW) + (W + kW)) +
        (hashOutStart (b + (b + 1)) + (b + (b + 1))) := rfl

/-- Conflict-check block: `dqmaConfSweeps` consecutive `escapeSweep`s on the `y`-register
`[N n * b, (N n + 1) * b)`. -/
@[expose] def dqmaLowerConfBlock (K : ℕ) (N outStart : ℕ → ℕ)
    (hashGen : List Bool → List GateCode) (n : ℕ) : List DQPGate :=
  let b := fiberElemBits K N n
  let ancStart := outStart n + fiberOutLen K N n
  repeatCircuit (dqmaConfSweeps K N n) (escapeSweep hashGen (N n * b) b ancStart)

theorem dqmaLowerConfBlock_eq (K : ℕ) (N outStart : ℕ → ℕ)
    (hashGen : List Bool → List GateCode) (n : ℕ) :
    dqmaLowerConfBlock K N outStart hashGen n =
      repeatCircuit (dqmaConfSweeps K N n)
        (escapeSweep hashGen (N n * fiberElemBits K N n) (fiberElemBits K N n)
          (outStart n + fiberOutLen K N n)) := rfl

/-- Single witness-juggling step on `[0, W)` with hash width `dqmaHashK`. -/
@[expose] def dqmaLowerJuggleStep (K : ℕ) (N outStart : ℕ → ℕ)
    (hashGen : List Bool → List GateCode) (n : ℕ) : List DQPGate :=
  hashJuggleStep hashGen 0 (fiberWitLen K N n) (dqmaHashK K N n) (outStart n + fiberOutLen K N n)

/-- One super-round: conflict-check block followed by one `hashJuggleStep`. -/
@[expose] def dqmaLowerSuperRound (K : ℕ) (N outStart : ℕ → ℕ)
    (hashGen : List Bool → List GateCode) (n : ℕ) : List DQPGate :=
  dqmaLowerConfBlock K N outStart hashGen n ++ dqmaLowerJuggleStep K N outStart hashGen n

theorem dqmaLowerSuperRound_eq (K : ℕ) (N outStart : ℕ → ℕ)
    (hashGen : List Bool → List GateCode) (n : ℕ) :
    dqmaLowerSuperRound K N outStart hashGen n =
      dqmaLowerConfBlock K N outStart hashGen n ++ dqmaLowerJuggleStep K N outStart hashGen n :=
  rfl

/-- Full `DQP` gate sequence for `NEXP ⊆ DQMA`:
`H^{\otimes R}` + clean fiber projection `gen x` + `R_juggle` super-rounds +
  final conflict block. -/
@[expose] def dqmaLowerGates (K : ℕ) (C N outStart : ℕ → ℕ)
    (gen hashGen : List Bool → List GateCode) (x : List Bool) : List DQPGate :=
  let n := x.length
  let W := fiberWitLen K N n
  let R := fiberCoinsLen K C N n
  (hadamardSeq W R ++ codesToDQPGates (gen x)) ++
    repeatCircuit (dqmaJuggleRounds K N n) (dqmaLowerSuperRound K N outStart hashGen n) ++
    dqmaLowerConfBlock K N outStart hashGen n

theorem dqmaLowerGates_eq (K : ℕ) (C N outStart : ℕ → ℕ)
    (gen hashGen : List Bool → List GateCode) (x : List Bool) :
    dqmaLowerGates K C N outStart gen hashGen x =
      (hadamardSeq (fiberWitLen K N x.length) (fiberCoinsLen K C N x.length) ++
        codesToDQPGates (gen x)) ++
      repeatCircuit (dqmaJuggleRounds K N x.length)
        (dqmaLowerSuperRound K N outStart hashGen x.length) ++
      dqmaLowerConfBlock K N outStart hashGen x.length := rfl

/-- Subround checkpoint offset list inside one `escapeSweep` on `[N n * b, (N n + 1) * b)`
(capped at `swLen` for polynomial-time unary encoding; equals `escapeSweepOffset` on `0 .. 8*b`). -/
@[expose] def dqmaSweepOffsets (K : ℕ) (N outStart : ℕ → ℕ)
    (hashGen : List Bool → List GateCode) (n : ℕ) : List ℕ :=
  let b := fiberElemBits K N n
  let ancStart := outStart n + fiberOutLen K N n
  let swLen := (escapeSweep hashGen (N n * b) b ancStart).length
  (List.range (8 * b + 1)).map fun idx =>
    min swLen (escapeSweepOffset hashGen (N n * b) b ancStart idx)

/-- Classical `y`-constancy check across all `R_juggle + 1` conflict-check blocks. -/
@[expose] def dqmaYConstOk (K : ℕ) (C N outStart : ℕ → ℕ)
    (gen hashGen : List Bool → List GateCode) (x : List Bool) (hist : List (List Bool)) : Bool :=
  let n := x.length
  let b := fiberElemBits K N n
  let NN := N n
  let R := fiberCoinsLen K C N n
  let ancStart := outStart n + fiberOutLen K N n
  let t0 := R + (gen x).length
  let swLen := (escapeSweep hashGen (NN * b) b ancStart).length
  let K_conf := dqmaConfSweeps K N n
  let L_sr := (dqmaLowerSuperRound K N outStart hashGen n).length
  let R_jug := dqmaJuggleRounds K N n
  let offs := dqmaSweepOffsets K N outStart hashGen n
  (List.range (R_jug + 1)).all fun r =>
    let base := t0 + r * L_sr
    let y0 := binaryValue (((hist.getD base []).drop (NN * b)).take b)
    (List.range K_conf).all fun j =>
      offs.all fun off =>
        decide (binaryValue (((hist.getD (base + j * swLen + off) []).drop (NN * b)).take b) = y0)

theorem dqmaYConstOk_eq (K : ℕ) (C N outStart : ℕ → ℕ)
    (gen hashGen : List Bool → List GateCode) (x : List Bool) (hist : List (List Bool)) :
    dqmaYConstOk K C N outStart gen hashGen x hist =
      let n := x.length
      let b := fiberElemBits K N n
      let NN := N n
      let R := fiberCoinsLen K C N n
      let ancStart := outStart n + fiberOutLen K N n
      let t0 := R + (gen x).length
      let swLen := (escapeSweep hashGen (NN * b) b ancStart).length
      let K_conf := dqmaConfSweeps K N n
      let L_sr := (dqmaLowerSuperRound K N outStart hashGen n).length
      let R_jug := dqmaJuggleRounds K N n
      let offs := dqmaSweepOffsets K N outStart hashGen n
      (List.range (R_jug + 1)).all fun r =>
        let base := t0 + r * L_sr
        let y0 := binaryValue (((hist.getD base []).drop (NN * b)).take b)
        (List.range K_conf).all fun j =>
          offs.all fun off =>
            decide (binaryValue (((hist.getD (base + j * swLen + off) []).drop (NN * b)).take b) =
              y0) := rfl

/-- Classical postprocessing algorithm `accept` for `dqmaLowerVerifier`. -/
@[expose] def dqmaLowerAcceptFn (K : ℕ) (hK : 0 < K)
    (V_pcp : PCPAlphaVerifier (List Bool) (Fin K)) (C N outStart : ℕ → ℕ)
    (gen hashGen : List Bool → List GateCode) (q : List Bool × List (List Bool)) : Bool :=
  let x := q.1
  let hist := q.2
  let n := x.length
  let p := fiberPrime K N n
  let b := fiberElemBits K N n
  let B := fiberRandBits K N n
  let NN := N n
  let W := fiberWitLen K N n
  let R := fiberCoinsLen K C N n
  let OS := outStart n
  let t0 := R + (gen x).length
  let L_sr := (dqmaLowerSuperRound K N outStart hashGen n).length
  let R_jug := dqmaJuggleRounds K N n
  let S := (List.range (R_jug + 1)).map fun r => hist.getD (t0 + r * L_sr) []
  let yConstOk := dqmaYConstOk K C N outStart gen hashGen x hist
  let s0 := S.getD 0 []
  let okBit := s0.getD OS false
  let ρ := (s0.drop W).take (min (C n) (V_pcp.coins x))
  let vBits := s0.drop (W + C n)
  let qs := V_pcp.queries (x, ρ)
  let w := queryToFieldVec NN (qs.getD 0 0)
  let w' := queryToFieldVec NN (qs.getD 1 0)
  let U := buildFiberBasisNat K V_pcp p B NN x ρ vBits
  let r := U.length
  let e := unpackRawUnaryList p b NN ((s0.drop (OS + 1)).take (NN * b))
  let eOk := e.all fun a => decide (a < p)
  let zyList := S.map (decodeSampleZY p b NN)
  let samplesOk := allSamplesInRange p zyList
  let built := pdqmaBuildTable p 1 U w e zyList
  let lowDegOk := checkLowDegOnPuncturedNat p r NN built.2
  let extTab := extFromUnitsNat p r built.2
  let valW := extTab.getD 0 0
  let idxW' := idxOfWPrimeNat p U w w'
  let valW' := extTab.getD idxW' 0
  let ans := evalTwoFin K hK qs valW valW'
  yConstOk && okBit && eOk && samplesOk && built.1 && lowDegOk &&
    decide (valW < K) && decide (valW' < K) && V_pcp.verdict ((x, ρ), ans)

theorem dqmaLowerAcceptFn_eq (K : ℕ) (hK : 0 < K)
    (V_pcp : PCPAlphaVerifier (List Bool) (Fin K)) (C N outStart : ℕ → ℕ)
    (gen hashGen : List Bool → List GateCode) (q : List Bool × List (List Bool)) :
    dqmaLowerAcceptFn K hK V_pcp C N outStart gen hashGen q =
      let x := q.1
      let hist := q.2
      let n := x.length
      let p := fiberPrime K N n
      let b := fiberElemBits K N n
      let B := fiberRandBits K N n
      let NN := N n
      let W := fiberWitLen K N n
      let R := fiberCoinsLen K C N n
      let OS := outStart n
      let t0 := R + (gen x).length
      let L_sr := (dqmaLowerSuperRound K N outStart hashGen n).length
      let R_jug := dqmaJuggleRounds K N n
      let S := (List.range (R_jug + 1)).map fun r => hist.getD (t0 + r * L_sr) []
      let yConstOk := dqmaYConstOk K C N outStart gen hashGen x hist
      let s0 := S.getD 0 []
      let okBit := s0.getD OS false
      let ρ := (s0.drop W).take (min (C n) (V_pcp.coins x))
      let vBits := s0.drop (W + C n)
      let qs := V_pcp.queries (x, ρ)
      let w := queryToFieldVec NN (qs.getD 0 0)
      let w' := queryToFieldVec NN (qs.getD 1 0)
      let U := buildFiberBasisNat K V_pcp p B NN x ρ vBits
      let r := U.length
      let e := unpackRawUnaryList p b NN ((s0.drop (OS + 1)).take (NN * b))
      let eOk := e.all fun a => decide (a < p)
      let zyList := S.map (decodeSampleZY p b NN)
      let samplesOk := allSamplesInRange p zyList
      let built := pdqmaBuildTable p 1 U w e zyList
      let lowDegOk := checkLowDegOnPuncturedNat p r NN built.2
      let extTab := extFromUnitsNat p r built.2
      let valW := extTab.getD 0 0
      let idxW' := idxOfWPrimeNat p U w w'
      let valW' := extTab.getD idxW' 0
      let ans := evalTwoFin K hK qs valW valW'
      yConstOk && okBit && eOk && samplesOk && built.1 && lowDegOk &&
        decide (valW < K) && decide (valW' < K) && V_pcp.verdict ((x, ρ), ans) := rfl

/-! ### Part 2: Parameter Bounds and Polynomial-Time Certificates -/

theorem two_pow_fiberElemBits_le (K : ℕ) (N : ℕ → ℕ) (n : ℕ) :
    2 ^ fiberElemBits K N n ≤ 2 ^ 24 + 2 * fiberPrime K N n := by
  have hp_pos : 0 < fiberPrime K N n := (fiberPrime_spec K N n).1.pos
  rw [fiberElemBits_eq]
  have hlt := Nat.lt_size_self (fiberPrime K N n)
  have hsz_pos : 0 < (fiberPrime K N n).size := by
    by_contra h0; have hz : (fiberPrime K N n).size = 0 := by omega
    rw [hz] at hlt; omega
  have h1 : 2 ^ ((fiberPrime K N n).size - 1) ≤ fiberPrime K N n := by
    by_contra hlt'
    have hle : (fiberPrime K N n).size ≤ (fiberPrime K N n).size - 1 := Nat.size_le.mpr (by omega)
    omega
  have h2 : 2 ^ (fiberPrime K N n).size = 2 * 2 ^ ((fiberPrime K N n).size - 1) := by
    conv_lhs => rw [show (fiberPrime K N n).size = ((fiberPrime K N n).size - 1) + 1 by omega,
      pow_succ']
  omega

theorem dqmaHashK_bounds (K : ℕ) (N : ℕ → ℕ) (n : ℕ) :
    2 * powCap6 (fiberPrime K N n) 6 ≤ 2 ^ dqmaHashK K N n ∧
    2 ^ dqmaHashK K N n ≤ 4 * powCap6 (fiberPrime K N n) 6 := by
  have hp_pos : 0 < fiberPrime K N n := (fiberPrime_spec K N n).1.pos
  have hM_pos : 1 ≤ powCap6 (fiberPrime K N n) 6 := by
    rw [powCap6_eq_pow le_rfl]; exact Nat.pow_pos hp_pos
  have hlt : 2 * powCap6 (fiberPrime K N n) 6 < 2 ^ dqmaHashK K N n := Nat.lt_size_self _
  have hsz_pos : 0 < dqmaHashK K N n := by
    by_contra h0; have hz : dqmaHashK K N n = 0 := by omega
    rw [hz] at hlt; omega
  refine ⟨le_of_lt hlt, ?_⟩
  have h1 : 2 ^ (dqmaHashK K N n - 1) ≤ 2 * powCap6 (fiberPrime K N n) 6 := by
    by_contra hlt'
    have hle : dqmaHashK K N n ≤ dqmaHashK K N n - 1 := Nat.size_le.mpr (by omega)
    omega
  calc 2 ^ dqmaHashK K N n = 2 * 2 ^ (dqmaHashK K N n - 1) := by
        conv_lhs => rw [show dqmaHashK K N n = (dqmaHashK K N n - 1) + 1 by omega, pow_succ']
    _ ≤ 2 * (2 * powCap6 (fiberPrime K N n) 6) := Nat.mul_le_mul_left 2 h1
    _ = 4 * powCap6 (fiberPrime K N n) 6 := by ring

theorem escapeSweepOffset_le_length (hashGen : List Bool → List GateCode)
    (xStart xLen ancStart : ℕ) {idx : ℕ} (hidx : idx ≤ 8 * xLen) :
    escapeSweepOffset hashGen xStart xLen ancStart idx ≤
      (escapeSweep hashGen xStart xLen ancStart).length := by
  rw [← escapeSweepOffset_end]
  have hmono : ∀ a b, a ≤ b →
      escapeSweepOffset hashGen xStart xLen ancStart a ≤
        escapeSweepOffset hashGen xStart xLen ancStart b := by
    intro a b hab
    induction hab with
    | refl => exact le_rfl
    | @step k _ ih => rw [escapeSweepOffset_succ]; omega
  exact hmono idx (8 * xLen) hidx

theorem mem_dqmaSweepOffsets_iff (K : ℕ) (N outStart : ℕ → ℕ)
    (hashGen : List Bool → List GateCode) (n off : ℕ) :
    off ∈ dqmaSweepOffsets K N outStart hashGen n ↔
      ∃ idx : Fin (8 * fiberElemBits K N n + 1),
        off = escapeSweepOffset hashGen (N n * fiberElemBits K N n) (fiberElemBits K N n)
          (outStart n + fiberOutLen K N n) idx.val := by
  simp only [dqmaSweepOffsets, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨idx, hidx, rfl⟩
    refine ⟨⟨idx, hidx⟩, ?_⟩
    exact Nat.min_eq_right (escapeSweepOffset_le_length _ _ _ _ (by omega))
  · rintro ⟨idx, rfl⟩
    exact ⟨idx.val, idx.isLt,
      Nat.min_eq_right (escapeSweepOffset_le_length _ _ _ _ (Nat.lt_succ_iff.mp idx.isLt))⟩

theorem computableInPolyTime_dqmaHashK (K : ℕ) {N : ℕ → ℕ}
    (hN : ComputableInPolyTime N encUnary encUnary) :
    ComputableInPolyTime (dqmaHashK K N) encUnary encUnary :=
  (computableInPolyTime_natSize.comp (unary_mul' (const 2)
    (computableInPolyTime_powCap6.comp
      ((computableInPolyTime_fiberPrime K hN).prod (const 6))))).of_enc_eq fun _ =>
    congrArg encUnary (by dsimp only [Function.comp_apply, dqmaHashK])

theorem computableInPolyTime_dqmaJuggleRounds (K : ℕ) {N : ℕ → ℕ}
    (hN : ComputableInPolyTime N encUnary encUnary) :
    ComputableInPolyTime (dqmaJuggleRounds K N) encUnary encUnary :=
  (unary_mul' (unary_mul' (const 16)
    (computableInPolyTime_powCap6.comp ((computableInPolyTime_fiberPrime K hN).prod (const 6))))
    (unary_add' (unary_mul' (const 7) (computableInPolyTime_fiberElemBits K hN))
      (const 30))).of_enc_eq fun _ =>
    congrArg encUnary (by dsimp only [Function.comp_apply, dqmaJuggleRounds])

theorem computableInPolyTime_dqmaConfSweeps (K : ℕ) {N : ℕ → ℕ}
    (hN : ComputableInPolyTime N encUnary encUnary) :
    ComputableInPolyTime (dqmaConfSweeps K N) encUnary encUnary :=
  (unary_mul'
    (unary_mul' (unary_mul' (const 6400) (computableInPolyTime_fiberElemBits K hN))
      (unary_add' (const (2 ^ 24)) (unary_mul' (const 2) (computableInPolyTime_fiberPrime K hN))))
    (unary_add' (unary_mul' (const 7) (computableInPolyTime_fiberElemBits K hN))
      (const 30))).of_enc_eq fun _ =>
    congrArg encUnary (by dsimp only [Function.comp_apply, dqmaConfSweeps])

theorem computableInPolyTime_dqmaTotalWidth (K : ℕ) {N outStart hashOutStart : ℕ → ℕ}
    (hN : ComputableInPolyTime N encUnary encUnary)
    (hOS : ComputableInPolyTime outStart encUnary encUnary)
    (hHOS : ComputableInPolyTime hashOutStart encUnary encUnary) :
    ComputableInPolyTime (dqmaTotalWidth K N outStart hashOutStart) encUnary encUnary := by
  have hW := computableInPolyTime_fiberWitLen K hN
  have hb := computableInPolyTime_fiberElemBits K hN
  have hkW := computableInPolyTime_dqmaHashK K hN
  have hanc := unary_add' hOS (computableInPolyTime_fiberOutLen K hN)
  have hWk := unary_add' hW hkW
  have hb2 := unary_add' hb (unary_add' hb (const 1))
  exact (unary_add' (unary_add' hanc (unary_add' (hHOS.comp hWk) hWk))
    (unary_add' (hHOS.comp hb2) hb2)).of_enc_eq fun _ =>
      congrArg encUnary (by dsimp only [Function.comp_apply, dqmaTotalWidth])

theorem computableInPolyTime_dqmaLowerConfBlock (K : ℕ) {N outStart : ℕ → ℕ}
    {hashGen : List Bool → List GateCode}
    (hN : ComputableInPolyTime N encUnary encUnary)
    (hOS : ComputableInPolyTime outStart encUnary encUnary)
    (hHgen : ComputableInPolyTime hashGen encBits (encList encGateCode)) :
    ComputableInPolyTime (dqmaLowerConfBlock K N outStart hashGen) encUnary (encList encDQPGate)
      := by
  have hb := computableInPolyTime_fiberElemBits K hN
  have hNb := unary_mul' hN hb
  have hanc := unary_add' hOS (computableInPolyTime_fiberOutLen K hN)
  have hsw := (computableInPolyTime_escapeSweep hHgen).comp ((hNb.prod hb).prod hanc)
  exact (computableInPolyTime_repeatCircuit (computableInPolyTime_dqmaConfSweeps K hN)
    hsw).of_enc_eq fun _ =>
      congrArg (encList encDQPGate) (by dsimp only [Function.comp_apply, dqmaLowerConfBlock])

theorem computableInPolyTime_dqmaLowerJuggleStep (K : ℕ) {N outStart : ℕ → ℕ}
    {hashGen : List Bool → List GateCode}
    (hN : ComputableInPolyTime N encUnary encUnary)
    (hOS : ComputableInPolyTime outStart encUnary encUnary)
    (hHgen : ComputableInPolyTime hashGen encBits (encList encGateCode)) :
    ComputableInPolyTime (dqmaLowerJuggleStep K N outStart hashGen) encUnary
      (encList encDQPGate) := by
  have hW := computableInPolyTime_fiberWitLen K hN
  have hkW := computableInPolyTime_dqmaHashK K hN
  have hanc := unary_add' hOS (computableInPolyTime_fiberOutLen K hN)
  exact ((computableInPolyTime_hashJuggleStep hHgen).comp
    (((const 0).prod hW).prod (hkW.prod hanc))).of_enc_eq fun _ =>
      congrArg (encList encDQPGate) (by dsimp only [Function.comp_apply, dqmaLowerJuggleStep])

theorem computableInPolyTime_dqmaLowerSuperRound (K : ℕ) {N outStart : ℕ → ℕ}
    {hashGen : List Bool → List GateCode}
    (hN : ComputableInPolyTime N encUnary encUnary)
    (hOS : ComputableInPolyTime outStart encUnary encUnary)
    (hHgen : ComputableInPolyTime hashGen encBits (encList encGateCode)) :
    ComputableInPolyTime (dqmaLowerSuperRound K N outStart hashGen) encUnary
      (encList encDQPGate) :=
  ((listAppend encDQPGate).comp
    ((computableInPolyTime_dqmaLowerConfBlock K hN hOS hHgen).prod
      (computableInPolyTime_dqmaLowerJuggleStep K hN hOS hHgen))).of_enc_eq fun _ =>
    congrArg (encList encDQPGate) (by dsimp only [Function.comp_apply, dqmaLowerSuperRound])

theorem computableInPolyTime_dqmaLowerGates (K : ℕ) {C N outStart : ℕ → ℕ}
    {gen hashGen : List Bool → List GateCode}
    (hC : ComputableInPolyTime C encUnary encUnary)
    (hN : ComputableInPolyTime N encUnary encUnary)
    (hOS : ComputableInPolyTime outStart encUnary encUnary)
    (hgen : ComputableInPolyTime gen encBits (encList encGateCode))
    (hHgen : ComputableInPolyTime hashGen encBits (encList encGateCode)) :
    ComputableInPolyTime (dqmaLowerGates K C N outStart gen hashGen) encBits
      (encList encDQPGate) := by
  have hn := length_bits
  have hW := (computableInPolyTime_fiberWitLen K hN).comp hn
  have hR := (computableInPolyTime_fiberCoinsLen K hC hN).comp hn
  have hhad := computableInPolyTime_hadamardSeq.comp (hW.prod hR)
  have hcode := computableInPolyTime_codesToDQPGates hgen
  have hinit := (listAppend encDQPGate).comp (hhad.prod hcode)
  have hrep := computableInPolyTime_repeatCircuit
    ((computableInPolyTime_dqmaJuggleRounds K hN).comp hn)
    ((computableInPolyTime_dqmaLowerSuperRound K hN hOS hHgen).comp hn)
  have hconf := (computableInPolyTime_dqmaLowerConfBlock K hN hOS hHgen).comp hn
  exact ((listAppend encDQPGate).comp
    (((listAppend encDQPGate).comp (hinit.prod hrep)).prod hconf)).of_enc_eq fun _ =>
      congrArg (encList encDQPGate) (by dsimp only [Function.comp_apply, dqmaLowerGates])

private theorem computableInPolyTime_dqmaSweepOffsets (K : ℕ) {N outStart : ℕ → ℕ}
    {hashGen : List Bool → List GateCode}
    (hN : ComputableInPolyTime N encUnary encUnary)
    (hOS : ComputableInPolyTime outStart encUnary encUnary)
    (hHgen : ComputableInPolyTime hashGen encBits (encList encGateCode)) :
    ComputableInPolyTime (dqmaSweepOffsets K N outStart hashGen) encUnary (encList encUnary) := by
  have hb := computableInPolyTime_fiberElemBits K hN
  have hNb := unary_mul' hN hb
  have hanc := unary_add' hOS (computableInPolyTime_fiberOutLen K hN)
  have hswLen : ComputableInPolyTime
      (fun n => (escapeSweep hashGen (N n * fiberElemBits K N n) (fiberElemBits K N n)
        (outStart n + fiberOutLen K N n)).length) encUnary encUnary :=
    ((length_list encDQPGate).comp
      ((computableInPolyTime_escapeSweep hHgen).comp ((hNb.prod hb).prod hanc))).of_enc_eq
      fun _ => congrArg encUnary (by dsimp only [Function.comp_apply])
  have hlen : ComputableInPolyTime (fun n => 8 * fiberElemBits K N n + 1) encUnary encUnary :=
    (unary_add' (unary_mul' (const 8) hb) (const 1)).of_enc_eq fun _ =>
      congrArg encUnary (by dsimp only [Function.comp_apply])
  have hn := fst encUnary encUnary
  have hidx := snd encUnary encUnary
  have hsubLens : ComputableInPolyTime
      (fun q : ℕ × ℕ => (List.range q.2).map fun i =>
        (hashEscapeStep hashGen (N q.1 * fiberElemBits K N q.1) (fiberElemBits K N q.1)
          (fiberElemBits K N q.1 + 1) (outStart q.1 + fiberOutLen K N q.1) (i / 8) (i % 8)).length)
      (encPair encUnary encUnary) (encList encNat) := by
    have hq := fst (encPair encUnary encUnary) encUnary
    have hi := snd (encPair encUnary encUnary) encUnary
    have hn' := hn.comp hq
    have hxs := hNb.comp hn'
    have hxl := hb.comp hn'
    have ha := hanc.comp hn'
    have hk := unary_add' hxl (const 1)
    have hdiv := binary_to_unary_bounded (binary_div' (unary_to_binary.comp hi) (const 8))
      hi (fun p => Nat.div_le_self p.2 8)
    have hmod := binary_to_unary_bounded (binary_mod' (unary_to_binary.comp hi) (const 8))
      (const 8) (fun p => (Nat.mod_lt p.2 (by norm_num)).le)
    have hitem : ComputableInPolyTime
        (fun p : (ℕ × ℕ) × ℕ =>
          (hashEscapeStep hashGen (N p.1.1 * fiberElemBits K N p.1.1) (fiberElemBits K N p.1.1)
            (fiberElemBits K N p.1.1 + 1) (outStart p.1.1 + fiberOutLen K N p.1.1)
            (p.2 / 8) (p.2 % 8)).length)
        (encPair (encPair encUnary encUnary) encUnary) encNat :=
      (unary_to_binary.comp ((length_list encDQPGate).comp
        ((computableInPolyTime_hashEscapeStep hHgen).comp
          (((hxs.prod hxl).prod (hk.prod ha)).prod (hdiv.prod hmod))))).of_enc_eq fun _ =>
            congrArg encNat (by dsimp only [Function.comp_apply])
    exact (mapWithInput (f := fun (q : ℕ × ℕ) (i : ℕ) =>
        (hashEscapeStep hashGen (N q.1 * fiberElemBits K N q.1) (fiberElemBits K N q.1)
          (fiberElemBits K N q.1 + 1) (outStart q.1 + fiberOutLen K N q.1) (i / 8) (i % 8)).length)
      (range.comp hidx) hitem).of_enc_eq fun _ =>
        congrArg (encList encNat) (by dsimp only [Function.comp_apply])
  have hsum := binary_sum.comp hsubLens
  have hcap := hswLen.comp hn
  have hbody : ComputableInPolyTime
      (fun q : ℕ × ℕ =>
        min (escapeSweep hashGen (N q.1 * fiberElemBits K N q.1) (fiberElemBits K N q.1)
              (outStart q.1 + fiberOutLen K N q.1)).length
          (escapeSweepOffset hashGen (N q.1 * fiberElemBits K N q.1) (fiberElemBits K N q.1)
            (outStart q.1 + fiberOutLen K N q.1) q.2))
      (encPair encUnary encUnary) encUnary :=
    (binary_min_unary' hcap hsum).of_enc_eq fun _ =>
      congrArg encUnary (by simp only [Function.comp_apply, escapeSweepOffset_eq])
  exact (mapWithInput (f := fun n idx =>
      min (escapeSweep hashGen (N n * fiberElemBits K N n) (fiberElemBits K N n)
            (outStart n + fiberOutLen K N n)).length
        (escapeSweepOffset hashGen (N n * fiberElemBits K N n) (fiberElemBits K N n)
          (outStart n + fiberOutLen K N n) idx)) (range.comp hlen) hbody).of_enc_eq fun _ =>
    congrArg (encList encUnary) (by dsimp only [Function.comp_apply, dqmaSweepOffsets])

private def dqmaSweepLen (K : ℕ) (N outStart : ℕ → ℕ)
    (hashGen : List Bool → List GateCode) (n : ℕ) : ℕ :=
  (escapeSweep hashGen (N n * fiberElemBits K N n) (fiberElemBits K N n)
    (outStart n + fiberOutLen K N n)).length

private def dqmaSuperRoundLen (K : ℕ) (N outStart : ℕ → ℕ)
    (hashGen : List Bool → List GateCode) (n : ℕ) : ℕ :=
  (dqmaLowerSuperRound K N outStart hashGen n).length

private def dqmaSamples (K : ℕ) (C N outStart : ℕ → ℕ)
    (gen hashGen : List Bool → List GateCode) (q : List Bool × List (List Bool)) :
    List (List Bool) :=
  let n := q.1.length
  let t0 := fiberCoinsLen K C N n + (gen q.1).length
  let L_sr := dqmaSuperRoundLen K N outStart hashGen n
  (List.range (dqmaJuggleRounds K N n + 1)).map fun r => q.2.getD (t0 + r * L_sr) []

private theorem computableInPolyTime_dqmaSweepLen (K : ℕ) {N outStart : ℕ → ℕ}
    {hashGen : List Bool → List GateCode}
    (hN : ComputableInPolyTime N encUnary encUnary)
    (hOS : ComputableInPolyTime outStart encUnary encUnary)
    (hHgen : ComputableInPolyTime hashGen encBits (encList encGateCode)) :
    ComputableInPolyTime (dqmaSweepLen K N outStart hashGen) encUnary encUnary := by
  have hb := computableInPolyTime_fiberElemBits K hN
  have hNb := unary_mul' hN hb
  have hanc := unary_add' hOS (computableInPolyTime_fiberOutLen K hN)
  exact ((length_list encDQPGate).comp
    ((computableInPolyTime_escapeSweep hHgen).comp ((hNb.prod hb).prod hanc))).of_enc_eq
      fun _ => congrArg encUnary (by dsimp only [Function.comp_apply, dqmaSweepLen])

private theorem computableInPolyTime_dqmaSuperRoundLen (K : ℕ) {N outStart : ℕ → ℕ}
    {hashGen : List Bool → List GateCode}
    (hN : ComputableInPolyTime N encUnary encUnary)
    (hOS : ComputableInPolyTime outStart encUnary encUnary)
    (hHgen : ComputableInPolyTime hashGen encBits (encList encGateCode)) :
    ComputableInPolyTime (dqmaSuperRoundLen K N outStart hashGen) encUnary encUnary :=
  ((length_list encDQPGate).comp
    (computableInPolyTime_dqmaLowerSuperRound K hN hOS hHgen)).of_enc_eq fun _ =>
      congrArg encUnary (by dsimp only [Function.comp_apply, dqmaSuperRoundLen])

private theorem computableInPolyTime_dqmaSamples (K : ℕ) {C N outStart : ℕ → ℕ}
    {gen hashGen : List Bool → List GateCode}
    (hC : ComputableInPolyTime C encUnary encUnary)
    (hN : ComputableInPolyTime N encUnary encUnary)
    (hOS : ComputableInPolyTime outStart encUnary encUnary)
    (hgen : ComputableInPolyTime gen encBits (encList encGateCode))
    (hHgen : ComputableInPolyTime hashGen encBits (encList encGateCode)) :
    ComputableInPolyTime (dqmaSamples K C N outStart gen hashGen)
      (encPair encBits (encList encBits)) (encList encBits) := by
  let encIn := encPair encBits (encList encBits)
  have hx : ComputableInPolyTime (fun q : List Bool × List (List Bool) => q.1) encIn encBits :=
    fst _ _
  have hhist : ComputableInPolyTime (fun q : List Bool × List (List Bool) => q.2)
      encIn (encList encBits) := snd _ _
  have hn := length_bits.comp hx
  have hR := (computableInPolyTime_fiberCoinsLen K hC hN).comp hn
  have ht0 : ComputableInPolyTime
      (fun q : List Bool × List (List Bool) => fiberCoinsLen K C N q.1.length + (gen q.1).length)
      encIn encUnary :=
    (unary_add' hR ((length_list encGateCode).comp (hgen.comp hx))).of_enc_eq fun _ =>
      congrArg encUnary (by dsimp only [Function.comp_apply])
  have hLsr : ComputableInPolyTime
      (fun q : List Bool × List (List Bool) => dqmaSuperRoundLen K N outStart hashGen q.1.length)
      encIn encUnary :=
    ((computableInPolyTime_dqmaSuperRoundLen K hN hOS hHgen).comp hn).of_enc_eq fun _ =>
      congrArg encUnary (by dsimp only [Function.comp_apply])
  have hlenR : ComputableInPolyTime
      (fun q : List Bool × List (List Bool) => dqmaJuggleRounds K N q.1.length + 1)
      encIn encUnary :=
    (unary_add' ((computableInPolyTime_dqmaJuggleRounds K hN).comp hn) (const 1)).of_enc_eq
      fun _ => congrArg encUnary (by dsimp only [Function.comp_apply])
  have hq := fst encIn encUnary
  have hr := snd encIn encUnary
  have hbody : ComputableInPolyTime
      (fun qr : (List Bool × List (List Bool)) × ℕ =>
        qr.1.2.getD ((fiberCoinsLen K C N qr.1.1.length + (gen qr.1.1).length) +
          qr.2 * dqmaSuperRoundLen K N outStart hashGen qr.1.1.length) [])
      (encPair encIn encUnary) encBits :=
    (listGetDWithInput (hhist.comp hq)
      (unary_add' (ht0.comp hq) (unary_mul' hr (hLsr.comp hq))) []).of_enc_eq fun _ =>
        congrArg encBits (by dsimp only [Function.comp_apply])
  exact (mapWithInput (f := fun (q : List Bool × List (List Bool)) (r : ℕ) =>
      q.2.getD ((fiberCoinsLen K C N q.1.length + (gen q.1).length) +
        r * dqmaSuperRoundLen K N outStart hashGen q.1.length) [])
    (range.comp hlenR) hbody).of_enc_eq fun _ =>
      congrArg (encList encBits) (by dsimp only [Function.comp_apply, dqmaSamples])

private theorem computableInPolyTime_dqmaYConstOk (K : ℕ) {C N outStart : ℕ → ℕ}
    {gen hashGen : List Bool → List GateCode}
    (hC : ComputableInPolyTime C encUnary encUnary)
    (hN : ComputableInPolyTime N encUnary encUnary)
    (hOS : ComputableInPolyTime outStart encUnary encUnary)
    (hgen : ComputableInPolyTime gen encBits (encList encGateCode))
    (hHgen : ComputableInPolyTime hashGen encBits (encList encGateCode)) :
    ComputableInPolyTime
      (fun q : List Bool × List (List Bool) => dqmaYConstOk K C N outStart gen hashGen q.1 q.2)
      (encPair encBits (encList encBits)) encBool := by
  let encIn := encPair encBits (encList encBits)
  let encR := encPair encIn encUnary
  let encRJ := encPair encR encUnary
  have hx : ComputableInPolyTime (fun q : List Bool × List (List Bool) => q.1) encIn encBits :=
    fst _ _
  have hhist : ComputableInPolyTime (fun q : List Bool × List (List Bool) => q.2)
      encIn (encList encBits) := snd _ _
  have hn := length_bits.comp hx
  have hb : ComputableInPolyTime
      (fun q : List Bool × List (List Bool) => fiberElemBits K N q.1.length) encIn encUnary :=
    ((computableInPolyTime_fiberElemBits K hN).comp hn).of_enc_eq fun _ =>
      congrArg encUnary (by dsimp only [Function.comp_apply])
  have hNb : ComputableInPolyTime
      (fun q : List Bool × List (List Bool) => N q.1.length * fiberElemBits K N q.1.length)
      encIn encUnary :=
    (unary_mul' (hN.comp hn) hb).of_enc_eq fun _ =>
      congrArg encUnary (by dsimp only [Function.comp_apply])
  have ht0 : ComputableInPolyTime
      (fun q : List Bool × List (List Bool) => fiberCoinsLen K C N q.1.length + (gen q.1).length)
      encIn encUnary :=
    (unary_add' ((computableInPolyTime_fiberCoinsLen K hC hN).comp hn)
      ((length_list encGateCode).comp (hgen.comp hx))).of_enc_eq fun _ =>
      congrArg encUnary (by dsimp only [Function.comp_apply])
  have hswLen : ComputableInPolyTime
      (fun q : List Bool × List (List Bool) => dqmaSweepLen K N outStart hashGen q.1.length)
      encIn encUnary :=
    ((computableInPolyTime_dqmaSweepLen K hN hOS hHgen).comp hn).of_enc_eq fun _ =>
      congrArg encUnary (by dsimp only [Function.comp_apply])
  have hKconf : ComputableInPolyTime
      (fun q : List Bool × List (List Bool) => dqmaConfSweeps K N q.1.length) encIn encUnary :=
    ((computableInPolyTime_dqmaConfSweeps K hN).comp hn).of_enc_eq fun _ =>
      congrArg encUnary (by dsimp only [Function.comp_apply])
  have hLsr : ComputableInPolyTime
      (fun q : List Bool × List (List Bool) => dqmaSuperRoundLen K N outStart hashGen q.1.length)
      encIn encUnary :=
    ((computableInPolyTime_dqmaSuperRoundLen K hN hOS hHgen).comp hn).of_enc_eq fun _ =>
      congrArg encUnary (by dsimp only [Function.comp_apply])
  have hRjug : ComputableInPolyTime
      (fun q : List Bool × List (List Bool) => dqmaJuggleRounds K N q.1.length) encIn encUnary :=
    ((computableInPolyTime_dqmaJuggleRounds K hN).comp hn).of_enc_eq fun _ =>
      congrArg encUnary (by dsimp only [Function.comp_apply])
  have hoffs : ComputableInPolyTime
      (fun q : List Bool × List (List Bool) => dqmaSweepOffsets K N outStart hashGen q.1.length)
      encIn (encList encUnary) :=
    ((computableInPolyTime_dqmaSweepOffsets K hN hOS hHgen).comp hn).of_enc_eq fun _ =>
      congrArg (encList encUnary) (by dsimp only [Function.comp_apply])
  have hinner : ComputableInPolyTime
      (fun p : ((List Bool × List (List Bool)) × ℕ) × ℕ =>
        let q := p.1.1
        let r := p.1.2
        let j := p.2
        let n := q.1.length
        let b := fiberElemBits K N n
        let NN := N n
        let base := (fiberCoinsLen K C N n + (gen q.1).length) +
          r * dqmaSuperRoundLen K N outStart hashGen n
        let swLen := dqmaSweepLen K N outStart hashGen n
        let y0 := binaryValue (((q.2.getD base []).drop (NN * b)).take b)
        (dqmaSweepOffsets K N outStart hashGen n).all fun off =>
          decide (binaryValue (((q.2.getD (base + j * swLen + off) []).drop (NN * b)).take b) =
            y0)) encRJ encBool := by
    have hp := fst encRJ encUnary
    have hoff := snd encRJ encUnary
    have hq := (fst encIn encUnary).comp ((fst encR encUnary).comp hp)
    have hr := (snd encIn encUnary).comp ((fst encR encUnary).comp hp)
    have hj := (snd encR encUnary).comp hp
    have hbase := unary_add' (ht0.comp hq) (unary_mul' hr (hLsr.comp hq))
    have ht := unary_add' (unary_add' hbase (unary_mul' hj (hswLen.comp hq))) hoff
    have hy0 := bitsBinaryValue.comp (bitsTakeWithInput
      (bitsDropWithInput (listGetDWithInput (hhist.comp hq) hbase []) (hNb.comp hq)) (hb.comp hq))
    have hyt := bitsBinaryValue.comp (bitsTakeWithInput
      (bitsDropWithInput (listGetDWithInput (hhist.comp hq) ht []) (hNb.comp hq)) (hb.comp hq))
    have hcmp : ComputableInPolyTime
        (fun po : (((List Bool × List (List Bool)) × ℕ) × ℕ) × ℕ =>
          let q := po.1.1.1
          let r := po.1.1.2
          let j := po.1.2
          let off := po.2
          let n := q.1.length
          let b := fiberElemBits K N n
          let NN := N n
          let base := (fiberCoinsLen K C N n + (gen q.1).length) +
            r * dqmaSuperRoundLen K N outStart hashGen n
          let swLen := dqmaSweepLen K N outStart hashGen n
          let y0 := binaryValue (((q.2.getD base []).drop (NN * b)).take b)
          decide (binaryValue (((q.2.getD (base + j * swLen + off) []).drop (NN * b)).take b) =
            y0))
        (encPair encRJ encUnary) encBool :=
      (ComputableInPolyTime.beq hyt hy0).of_enc_eq fun _ =>
        congrArg encBool (Bool.eq_iff_iff.mpr (by simp [Function.comp_apply]))
    exact (allWith hcmp id'
      (hoffs.comp ((fst encIn encUnary).comp (fst encR encUnary)))).of_enc_eq fun _ =>
        congrArg encBool (by dsimp only [Function.comp_apply])
  have hmid : ComputableInPolyTime
      (fun p : (List Bool × List (List Bool)) × ℕ =>
        let q := p.1
        let r := p.2
        let n := q.1.length
        let b := fiberElemBits K N n
        let NN := N n
        let base := (fiberCoinsLen K C N n + (gen q.1).length) +
          r * dqmaSuperRoundLen K N outStart hashGen n
        let swLen := dqmaSweepLen K N outStart hashGen n
        let y0 := binaryValue (((q.2.getD base []).drop (NN * b)).take b)
        (List.range (dqmaConfSweeps K N n)).all fun j =>
          (dqmaSweepOffsets K N outStart hashGen n).all fun off =>
            decide (binaryValue (((q.2.getD (base + j * swLen + off) []).drop (NN * b)).take b) =
              y0)) encR encBool :=
    (allWith hinner id' (range.comp (hKconf.comp (fst encIn encUnary)))).of_enc_eq fun _ =>
      congrArg encBool (by dsimp only [Function.comp_apply])
  exact (allWith hmid id' (range.comp (unary_add' hRjug (const 1)))).of_enc_eq fun _ =>
    congrArg encBool (by dsimp only [Function.comp_apply, dqmaYConstOk, dqmaSweepLen,
      dqmaSuperRoundLen])

private theorem dqma_computableInPolyTime_allLt {α : Type} {enc : α ↪ List Bool}
    {fp : α → ℕ} {fl : α → List ℕ}
    (hp : ComputableInPolyTime fp enc encUnary)
    (hl : ComputableInPolyTime fl enc (encList encUnary)) :
    ComputableInPolyTime (fun a => (fl a).all fun x => decide (x < fp a)) enc encBool :=
  allWith (test := fun r : ℕ × ℕ => decide (r.2 < r.1))
    (binary_lt' (unary_to_binary.comp (snd encUnary encUnary))
      (unary_to_binary.comp (fst encUnary encUnary)))
    hp hl

private theorem dqma_computableInPolyTime_decodeSampleZY :
    ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × ℕ) × List Bool => decodeSampleZY q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair encUnary encUnary) encUnary) encBits)
      (encPair (encList encUnary) encUnary) := by
  let encP := encPair (encPair (encPair encUnary encUnary) encUnary) encBits
  have h1 := fst (encPair (encPair encUnary encUnary) encUnary) encBits
  have hs := snd (encPair (encPair encUnary encUnary) encUnary) encBits
  have h11 := (fst (encPair encUnary encUnary) encUnary).comp h1
  have hp : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × List Bool => q.1.1.1) encP encUnary :=
    (fst encUnary encUnary).comp h11
  have hb : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × List Bool => q.1.1.2) encP encUnary :=
    (snd encUnary encUnary).comp h11
  have hNN : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × List Bool => q.1.2) encP encUnary :=
    (snd (encPair encUnary encUnary) encUnary).comp h1
  have hNb := unary_mul' hNN hb
  have hz := computableInPolyTime_unpackRawUnaryList hp hb hNN (bitsTakeWithInput hs hNb)
  have hy := binary_min_unary' hp
    (bitsBinaryValue.comp (bitsTakeWithInput (bitsDropWithInput hs hNb) hb))
  exact (hz.prod hy).of_enc_eq fun _ => by rw [decodeSampleZY_eq]; rfl

private theorem dqma_computableInPolyTime_allSamplesInRange :
    ComputableInPolyTime (fun q : ℕ × List (List ℕ × ℕ) => allSamplesInRange q.1 q.2)
      (encPair encUnary (encList (encPair (encList encUnary) encUnary))) encBool := by
  let encL := encList encUnary
  let encZY := encPair encL encUnary
  refine allWith (test := fun r : ℕ × (List ℕ × ℕ) =>
      (r.2.1.all fun a => decide (a < r.1)) && decide (r.2.2 < r.1)) ?_
    (fst encUnary (encList encZY)) (snd encUnary (encList encZY))
  have hpR := fst encUnary encZY
  have hzR := (fst encL encUnary).comp (snd encUnary encZY)
  have hyR := (snd encL encUnary).comp (snd encUnary encZY)
  exact bool_and' (dqma_computableInPolyTime_allLt hpR hzR)
    (binary_lt' (unary_to_binary.comp hyR) (unary_to_binary.comp hpR))

private abbrev DQMAGridIn : Type :=
  (((ℕ × ℕ) × List (ℕ × List ℕ)) × (List ℕ × List ℕ)) × List (List ℕ × ℕ)

private def encDQMAGridIn : DQMAGridIn ↪ List Bool :=
  let encL := encList encUnary
  encPair (encPair (encPair (encPair encUnary encUnary) encBasisNat) (encPair encL encL))
    (encList (encPair encL encUnary))

private def dqmaGridEntryNonzero (g : DQMAGridIn) (idx : ℕ) : Bool × ℕ :=
  let p := g.1.1.1.1
  let c0 := g.1.1.1.2
  let U := g.1.1.2
  let w := g.1.2.1
  let e := g.1.2.2
  let zyList := g.2
  let r := U.length
  let t := (List.range (r + 1)).map fun a => modUnary (idx / powCap6 p a) p
  let zPt := pointOfCoordsNat p U w e t
  let hits := zyList.filter fun zy => zy.1 == zPt
  let y0 := (hits.getD 0 ([], 0)).2
  (decide (c0 ≤ hits.length) && hits.all (fun zy => zy.2 == y0), y0)

private theorem dqma_computableInPolyTime_gridEntryNonzero :
    ComputableInPolyTime (fun q : DQMAGridIn × ℕ => dqmaGridEntryNonzero q.1 q.2)
      (encPair encDQMAGridIn encUnary) (encPair encBool encUnary) := by
  let encL := encList encUnary
  let encRow := encPair encUnary encL
  let encZY := encPair encL encUnary
  let encP := encPair encDQMAGridIn encUnary
  have hg : ComputableInPolyTime (fun q : DQMAGridIn × ℕ => q.1) encP encDQMAGridIn := fst _ _
  have hidx : ComputableInPolyTime (fun q : DQMAGridIn × ℕ => q.2) encP encUnary := snd _ _
  have hg1 := (fst _ _).comp hg
  have hg11 := (fst _ _).comp hg1
  have hp : ComputableInPolyTime (fun q : DQMAGridIn × ℕ => q.1.1.1.1.1) encP encUnary :=
    (fst _ _).comp ((fst _ _).comp hg11)
  have hc0 : ComputableInPolyTime (fun q : DQMAGridIn × ℕ => q.1.1.1.1.2) encP encUnary :=
    (snd _ _).comp ((fst _ _).comp hg11)
  have hU : ComputableInPolyTime (fun q : DQMAGridIn × ℕ => q.1.1.1.2) encP encBasisNat :=
    (snd _ _).comp hg11
  have hU' : ComputableInPolyTime (fun q : DQMAGridIn × ℕ => q.1.1.1.2) encP (encList encRow) :=
    hU.of_enc_eq fun _ => rfl
  have hw : ComputableInPolyTime (fun q : DQMAGridIn × ℕ => q.1.1.2.1) encP encL :=
    (fst _ _).comp ((snd _ _).comp hg1)
  have he : ComputableInPolyTime (fun q : DQMAGridIn × ℕ => q.1.1.2.2) encP encL :=
    (snd _ _).comp ((snd _ _).comp hg1)
  have hzy : ComputableInPolyTime (fun q : DQMAGridIn × ℕ => q.1.2) encP (encList encZY) :=
    (snd _ _).comp hg
  have hr1 := unary_add' ((length_list encRow).comp hU') (const 1)
  have ht : ComputableInPolyTime
      (fun q : DQMAGridIn × ℕ =>
        (List.range (q.1.1.1.2.length + 1)).map fun a =>
          modUnary (q.2 / powCap6 q.1.1.1.1.1 a) q.1.1.1.1.1) encP encL := by
    refine mapWithInput (f := fun q a => modUnary (q.2 / powCap6 q.1.1.1.1.1 a) q.1.1.1.1.1)
      (range.comp hr1) ?_
    have hq := fst encP encUnary
    have ha := snd encP encUnary
    have hpA := hp.comp hq
    have hpow := computableInPolyTime_powCap6.comp (hpA.prod ha)
    have hdiv := binary_div' (unary_to_binary.comp (hidx.comp hq)) (unary_to_binary.comp hpow)
    exact computableInPolyTime_modUnary_of_binary hdiv hpA
  have hzPt := computableInPolyTime_pointOfCoordsNat.comp (((hp.prod hU).prod (hw.prod he)).prod ht)
  have hhits : ComputableInPolyTime
      (fun q : DQMAGridIn × ℕ =>
        q.1.2.filter fun zy =>
          zy.1 == pointOfCoordsNat q.1.1.1.1.1 q.1.1.1.2 q.1.1.2.1 q.1.1.2.2
            ((List.range (q.1.1.1.2.length + 1)).map fun a =>
              modUnary (q.2 / powCap6 q.1.1.1.1.1 a) q.1.1.1.1.1))
      encP (encList encZY) := by
    refine filterWith (par := fun q : DQMAGridIn × ℕ =>
        pointOfCoordsNat q.1.1.1.1.1 q.1.1.1.2 q.1.1.2.1 q.1.1.2.2
          ((List.range (q.1.1.1.2.length + 1)).map fun a =>
            modUnary (q.2 / powCap6 q.1.1.1.1.1 a) q.1.1.1.1.1))
      (test := fun r : List ℕ × (List ℕ × ℕ) => r.2.1 == r.1) ?_ hzPt hzy
    have h1 := fst encL encZY
    have h2 := (fst encL encUnary).comp (snd encL encZY)
    exact ComputableInPolyTime.beq h2 h1
  have hhitsLen := (length_list encZY).comp hhits
  have hc0Ok := binary_le' (unary_to_binary.comp hc0) (unary_to_binary.comp hhitsLen)
  have hy0 : ComputableInPolyTime
      (fun q : DQMAGridIn × ℕ =>
        ((q.1.2.filter fun zy =>
          zy.1 == pointOfCoordsNat q.1.1.1.1.1 q.1.1.1.2 q.1.1.2.1 q.1.1.2.2
            ((List.range (q.1.1.1.2.length + 1)).map fun a =>
              modUnary (q.2 / powCap6 q.1.1.1.1.1 a) q.1.1.1.1.1)).getD 0 ([], 0)).2)
      encP encUnary :=
    (snd encL encUnary).comp (listGetDWithInput hhits (const 0) ([], 0))
  have hallSame := allWith
    (test := fun r : ℕ × (List ℕ × ℕ) => r.2.2 == r.1)
    (unary_beq ((snd encL encUnary).comp (snd encUnary encZY)) (fst encUnary encZY))
    hy0 hhits
  exact ((bool_and' hc0Ok hallSame).prod hy0).of_enc_eq fun _ =>
    congrArg (encPair encBool encUnary) (by simp only [Function.comp_apply]; rfl)

private theorem dqma_computableInPolyTime_pdqmaBuildTable :
    ComputableInPolyTime
      (fun g : DQMAGridIn => pdqmaBuildTable g.1.1.1.1 g.1.1.1.2 g.1.1.2 g.1.2.1 g.1.2.2 g.2)
      encDQMAGridIn (encPair encBool (encList encUnary)) := by
  let encL := encList encUnary
  let encRow := encPair encUnary encL
  have hg1 := fst (encPair (encPair (encPair encUnary encUnary) encBasisNat) (encPair encL encL))
    (encList (encPair encL encUnary))
  have hg11 := (fst _ _).comp hg1
  have hp : ComputableInPolyTime (fun g : DQMAGridIn => g.1.1.1.1) encDQMAGridIn encUnary :=
    (fst _ _).comp ((fst _ _).comp hg11)
  have hU : ComputableInPolyTime (fun g : DQMAGridIn => g.1.1.2) encDQMAGridIn (encList encRow) :=
    ((snd _ _).comp hg11).of_enc_eq fun _ => rfl
  have hr := (length_list encRow).comp hU
  have htot := computableInPolyTime_powCap6.comp (hp.prod (unary_add' hr (const 1)))
  have hrows : ComputableInPolyTime
      (fun g : DQMAGridIn => (List.range (powCap6 g.1.1.1.1 (g.1.1.2.length + 1))).map
        (pdqmaGridEntry g.1.1.1.1 g.1.1.1.2 g.1.1.2 g.1.2.1 g.1.2.2 g.2))
      encDQMAGridIn (encList (encPair encBool encUnary)) := by
    refine mapWithInput (f := fun g idx =>
        pdqmaGridEntry g.1.1.1.1 g.1.1.1.2 g.1.1.2 g.1.2.1 g.1.2.2 g.2 idx)
      (range.comp htot) ?_
    have hg' := fst encDQMAGridIn encUnary
    have hidx' := snd encDQMAGridIn encUnary
    have hstep := computableInPolyTime_powCap6.comp ((hp.comp hg').prod (hr.comp hg'))
    have hdiv0 := decide_eq'
      (binary_div' (unary_to_binary.comp hidx') (unary_to_binary.comp hstep)) (const 0)
    exact (hdiv0.ite' (const (true, 0)) dqma_computableInPolyTime_gridEntryNonzero).of_enc_eq
      fun _ => congrArg (encPair encBool encUnary)
        (by simp only [Function.comp_apply, decide_eq_true_eq, pdqmaGridEntry_eq,
              dqmaGridEntryNonzero])
  have hall := allWith (test := fun r : Unit × (Bool × ℕ) => r.2.1)
    ((fst encBool encUnary).comp (snd encUnit (encPair encBool encUnary))) (const ()) hrows
  have htab := mapWithInput (f := fun _ (r : Bool × ℕ) => r.2) hrows
    ((snd encBool encUnary).comp (snd encDQMAGridIn (encPair encBool encUnary)))
  exact (hall.prod htab).of_enc_eq fun _ =>
    congrArg (encPair encBool (encList encUnary)) rfl

theorem computableInPolyTime_dqmaLowerAcceptFn (K : ℕ) (hK : 0 < K)
    (V_pcp : PCPAlphaVerifier (List Bool) (Fin K)) (hV : V_pcp.PolyTime encBits (encFin K))
    {C N outStart : ℕ → ℕ} {gen hashGen : List Bool → List GateCode}
    (hC : ComputableInPolyTime C encUnary encUnary)
    (hN : ComputableInPolyTime N encUnary encUnary)
    (hOS : ComputableInPolyTime outStart encUnary encUnary)
    (hgen : ComputableInPolyTime gen encBits (encList encGateCode))
    (hHgen : ComputableInPolyTime hashGen encBits (encList encGateCode)) :
    ComputableInPolyTime (dqmaLowerAcceptFn K hK V_pcp C N outStart gen hashGen)
      (encPair encBits (encList encBits)) encBool := by
  let encL := encList encUnary
  let encRow := encPair encUnary encL
  let encZY := encPair encL encUnary
  let encIn := encPair encBits (encList encBits)
  have hx : ComputableInPolyTime (fun q : List Bool × List (List Bool) => q.1) encIn encBits :=
    fst _ _
  have hn := length_bits.comp hx
  have hp := (computableInPolyTime_fiberPrime K hN).comp hn
  have hb := (computableInPolyTime_fiberElemBits K hN).comp hn
  have hB := (computableInPolyTime_fiberRandBits K hN).comp hn
  have hNN := hN.comp hn
  have hW := (computableInPolyTime_fiberWitLen K hN).comp hn
  have hOSn := hOS.comp hn
  have hS := computableInPolyTime_dqmaSamples K hC hN hOS hgen hHgen
  have hyConst := computableInPolyTime_dqmaYConstOk K hC hN hOS hgen hHgen
  have hs0 := listGetDWithInput hS (const 0) []
  have hokBit := listGetDWithInput (bitsToList.comp hs0) hOSn false
  have hcoins := binary_min_unary' (hC.comp hn) (hV.coins.comp hx)
  have hρ := bitsTakeWithInput (bitsDropWithInput hs0 hW) hcoins
  have hvBits := bitsDropWithInput hs0 (unary_add' hW (hC.comp hn))
  have hqs := hV.queries.comp (hx.prod hρ)
  have hw := computableInPolyTime_queryToFieldVec hNN (listGetDWithInput hqs (const 0) 0)
  have hw' := computableInPolyTime_queryToFieldVec hNN (listGetDWithInput hqs (const 1) 0)
  have hU := computableInPolyTime_buildFiberBasisNat K V_pcp hV hp hB hNN hx hρ hvBits
  have hU' : ComputableInPolyTime
      (fun q : List Bool × List (List Bool) =>
        let s0 := (dqmaSamples K C N outStart gen hashGen q).getD 0 []
        buildFiberBasisNat K V_pcp (fiberPrime K N q.1.length) (fiberRandBits K N q.1.length)
          (N q.1.length) q.1
          ((s0.drop (fiberWitLen K N q.1.length)).take (min (C q.1.length) (V_pcp.coins q.1)))
          (s0.drop (fiberWitLen K N q.1.length + C q.1.length)))
      encIn (encList encRow) :=
    hU.of_enc_eq fun _ => congrArg (encList encRow) (by dsimp only [Function.comp_apply])
  have hr := (length_list encRow).comp hU'
  have hNb := unary_mul' hNN hb
  have he := computableInPolyTime_unpackRawUnaryList hp hb hNN
    (bitsTakeWithInput (bitsDropWithInput hs0 (unary_add' hOSn (const 1))) hNb)
  have heOk := dqma_computableInPolyTime_allLt hp he
  have hzyStep : ComputableInPolyTime
      (fun p : (List Bool × List (List Bool)) × List Bool =>
        decodeSampleZY (fiberPrime K N p.1.1.length) (fiberElemBits K N p.1.1.length)
          (N p.1.1.length) p.2) (encPair encIn encBits) encZY :=
    (dqma_computableInPolyTime_decodeSampleZY.comp
      ((((hp.prod hb).prod hNN).comp (fst encIn encBits)).prod (snd encIn encBits))).of_enc_eq
      fun _ => congrArg encZY (by dsimp only [Function.comp_apply])
  have hzyList := mapWithInput
    (f := fun (q : List Bool × List (List Bool)) (s : List Bool) =>
      decodeSampleZY (fiberPrime K N q.1.length) (fiberElemBits K N q.1.length) (N q.1.length) s)
    hS hzyStep
  have hsamplesOk := dqma_computableInPolyTime_allSamplesInRange.comp (hp.prod hzyList)
  have hbuilt := dqma_computableInPolyTime_pdqmaBuildTable.comp
    ((((hp.prod (const 1)).prod hU).prod (hw.prod he)).prod hzyList)
  have hbuiltOk := (fst encBool encL).comp hbuilt
  have htab := (snd encBool encL).comp hbuilt
  have hlowDeg := computableInPolyTime_checkLowDegOnPuncturedNat.comp
    (((hp.prod hr).prod hNN).prod htab)
  have hext := computableInPolyTime_extFromUnitsNat.comp ((hp.prod hr).prod htab)
  have hvalW := listGetDWithInput hext (const 0) 0
  have hidxW' := computableInPolyTime_idxOfWPrimeNat hp hU hw hw'
  have hvalW' := listGetDWithInput hext hidxW' 0
  have hans := computableInPolyTime_evalTwoFin K hK hqs hvalW hvalW'
  have hverd := hV.verdict.comp ((hx.prod hρ).prod hans)
  have hvalWOk := binary_lt' (unary_to_binary.comp hvalW) (const K)
  have hvalW'Ok := binary_lt' (unary_to_binary.comp hvalW') (const K)
  have hbody := bool_and' (bool_and' (bool_and' (bool_and' (bool_and' (bool_and' (bool_and'
    (bool_and' hyConst hokBit) heOk) hsamplesOk) hbuiltOk) hlowDeg) hvalWOk) hvalW'Ok) hverd
  exact hbody.of_enc_eq fun q => congrArg encBool <| by
    have hSeq : (List.range (dqmaJuggleRounds K N q.1.length + 1)).map
        (fun r => q.2.getD (fiberCoinsLen K C N q.1.length + (gen q.1).length +
          r * (dqmaLowerSuperRound K N outStart hashGen q.1.length).length) []) =
        dqmaSamples K C N outStart gen hashGen q := rfl
    unfold dqmaLowerAcceptFn
    dsimp only [Function.comp_apply]
    conv_lhs => rw [hSeq]

/-! ### Part 3: Well-Formedness and `dqmaLowerVerifier` -/

theorem wellFormed_dqmaLowerGates {K : ℕ} {C N outStart hashOutStart : ℕ → ℕ}
    {gen hashGen : List Bool → List GateCode}
    (hOS_ge : ∀ n, fiberInLen K C N n + n + 1 ≤ outStart n)
    (hgen_cls : ∀ x W, outStart x.length + fiberOutLen K N x.length ≤ W → IsClassical W (gen x))
    (hHOS_ge : ∀ n, hashInLen n + n + 1 ≤ hashOutStart n)
    (hHcls : ∀ x W, hashOutStart x.length + x.length ≤ W → IsClassical W (hashGen x))
    (x : List Bool) :
    ∀ g ∈ dqmaLowerGates K C N outStart gen hashGen x,
      g.WellFormed (dqmaTotalWidth K N outStart hashOutStart x.length) := by
  let n := x.length
  let W := fiberWitLen K N n
  let b := fiberElemBits K N n
  let R := fiberCoinsLen K C N n
  let ancStart := outStart n + fiberOutLen K N n
  let m := dqmaTotalWidth K N outStart hashOutStart n
  have hOS_in : W + R + n + 1 ≤ outStart n := hOS_ge n
  have hNb_le : N n * b + b ≤ ancStart := by
    have : W = (N n + 1) * b := rfl
    have : (N n + 1) * b = N n * b + b := by rw [Nat.succ_mul]
    omega
  have hconf_wf : ∀ g ∈ dqmaLowerConfBlock K N outStart hashGen n, g.WellFormed m :=
    wellFormed_repeatCircuit (wellFormed_escapeSweep hHOS_ge hHcls hNb_le
      (by dsimp only [m, dqmaTotalWidth, ancStart, b]; omega))
  have hjug_wf : ∀ g ∈ dqmaLowerJuggleStep K N outStart hashGen n, g.WellFormed m :=
    wellFormed_hashJuggleStep hHOS_ge hHcls (by omega)
      (by dsimp only [m, dqmaTotalWidth, ancStart, W]; omega)
  intro g hg
  unfold dqmaLowerGates at hg
  simp only [List.mem_append] at hg
  rcases hg with ((hg | hg) | hg) | hg
  · exact wellFormed_hadamardSeq (by
      dsimp only [W, R, n] at hOS_in
      dsimp only [m, dqmaTotalWidth, ancStart, W, R, n]; omega) g hg
  · exact wellFormed_codesToDQPGates
      (hgen_cls x m (by dsimp only [m, dqmaTotalWidth, ancStart, n]; omega)) g hg
  · refine wellFormed_repeatCircuit (fun g' hg' => ?_) g hg
    rcases List.mem_append.mp hg' with h1 | h2
    · exact hconf_wf g' h1
    · exact hjug_wf g' h2
  · exact hconf_wf g hg

theorem computableInPolyTime_dqmaAncillaLength (K : ℕ) {N outStart hashOutStart : ℕ → ℕ}
    (hN : ComputableInPolyTime N encUnary encUnary)
    (hOS : ComputableInPolyTime outStart encUnary encUnary)
    (hHOS : ComputableInPolyTime hashOutStart encUnary encUnary) :
    ComputableInPolyTime
      (fun n => dqmaTotalWidth K N outStart hashOutStart n - fiberWitLen K N n)
      encUnary encUnary :=
  unary_sub' (computableInPolyTime_dqmaTotalWidth K hN hOS hHOS)
    (computableInPolyTime_fiberWitLen K hN)

/-- The P-uniform `DQPVerifier` for `NEXP ⊆ DQMA`. -/
@[expose] def dqmaLowerVerifier (K : ℕ) (hK : 0 < K)
    (V_pcp : PCPAlphaVerifier (List Bool) (Fin K)) (hV_pt : V_pcp.PolyTime encBits (encFin K))
    (C N outStart hashOutStart : ℕ → ℕ) (gen hashGen : List Bool → List GateCode)
    (hC_pt : ComputableInPolyTime C encUnary encUnary)
    (hN_pt : ComputableInPolyTime N encUnary encUnary)
    (hOS_pt : ComputableInPolyTime outStart encUnary encUnary)
    (hHOS_pt : ComputableInPolyTime hashOutStart encUnary encUnary)
    (hgen_pt : ComputableInPolyTime gen encBits (encList encGateCode))
    (hHgen_pt : ComputableInPolyTime hashGen encBits (encList encGateCode))
    (hOS_ge : ∀ n, fiberInLen K C N n + n + 1 ≤ outStart n)
    (hgen_cls : ∀ x W, outStart x.length + fiberOutLen K N x.length ≤ W → IsClassical W (gen x))
    (hHOS_ge : ∀ n, hashInLen n + n + 1 ≤ hashOutStart n)
    (hHcls : ∀ x W, hashOutStart x.length + x.length ≤ W → IsClassical W (hashGen x)) :
    DQPVerifier where
  witnessLength := fiberWitLen K N
  ancillaLength := fun n => dqmaTotalWidth K N outStart hashOutStart n - fiberWitLen K N n
  gates := dqmaLowerGates K C N outStart gen hashGen
  accept := dqmaLowerAcceptFn K hK V_pcp C N outStart gen hashGen
  computableInPolyTime_witnessLength := computableInPolyTime_fiberWitLen K hN_pt
  computableInPolyTime_ancillaLength :=
    computableInPolyTime_dqmaAncillaLength K hN_pt hOS_pt hHOS_pt
  computableInPolyTime_gates := computableInPolyTime_dqmaLowerGates K hC_pt hN_pt hOS_pt hgen_pt
    hHgen_pt
  computableInPolyTime_accept := computableInPolyTime_dqmaLowerAcceptFn K hK V_pcp hV_pt hC_pt
    hN_pt hOS_pt hgen_pt hHgen_pt
  wellFormed := fun x g hg => by
    have hle : fiberWitLen K N x.length ≤ dqmaTotalWidth K N outStart hashOutStart x.length := by
      have h1 := hOS_ge x.length; rw [fiberInLen_eq] at h1
      unfold dqmaTotalWidth; dsimp only; omega
    rw [Nat.add_sub_of_le hle]
    exact wellFormed_dqmaLowerGates hOS_ge hgen_cls hHOS_ge hHcls x g hg

end Papers.arxiv_2403_02543
