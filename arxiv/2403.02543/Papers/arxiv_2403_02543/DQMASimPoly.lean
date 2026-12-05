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

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import Papers.arxiv_2403_02543.Defs
public import Papers.arxiv_2403_02543.DQMASimCore
public import Papers.arxiv_2403_02543.PDQMASimPoly

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2403_02543.PDQMASimCore

/-!
# Polynomial-Time Integer KKT & History Verifier for `DQMA`

Fixed-point integer verification of Aaronson's Flow hidden-variable trajectory and Markov history
acceptance probability on exponentially padded inputs for `DQPVerifier` circuits over
`{NOT, CNOT, Toffoli, H, T}`, together with `ComputableInPolyTime` certificates for
`dqmaPaddedCheck`.

## Main definitions

* `Papers.arxiv_2403_02543.DQMAStepWitness`, `Papers.arxiv_2403_02543.DQMAWitness`,
  `Papers.arxiv_2403_02543.encDQMAWitness`, `Papers.arxiv_2403_02543.dqmaWitnessDecoder`.
* `Papers.arxiv_2403_02543.dqmaStepCheck`: pure-integer `γ`-free KKT check at step `t`.
* `Papers.arxiv_2403_02543.dqmaHistoryTerm`: exact scaled floor of one history's weight.
* `Papers.arxiv_2403_02543.dqmaPaddedCheck`: full padded `NP` check for a `DQPVerifier`.

## Main results

* `Papers.arxiv_2403_02543.dqmaHistorySum_spec`: exact floor bounds comparing
  `((List.range (N ^ (T + 1))).map (dqmaHistoryTerm ...)).sum` to the Markov history acceptance
  probability.
* `Papers.arxiv_2403_02543.computableInPolyTime_dqmaPaddedCheck`: polynomial-time certificate for
  `dqmaPaddedCheck`.
-/

public section

namespace Papers.arxiv_2403_02543

open Cslib Cslib.Quantum Cslib.Complexity Cslib.BitString
open Turing.MultiTapeTM ComputableInPolyTime
open Finset Real
open scoped BigOperators

/-! ### Part 1: Witness Encoding, Integer KKT Step Check, and History Enumerator -/

/-- Per-step integer KKT witness `(P_num, α_raw, β_raw)` at gate step `t`. -/
abbrev DQMAStepWitness : Type :=
  List ℕ × List (Bool × ℕ) × List (Bool × ℕ)

/-- Full witness for the padded `NP` simulation of `DQMA`:
`(rNat, rawVec, steps)` certifying `1 / √2`, the `2^w` initial witness amplitudes, and the `T`
stepwise `γ`-free KKT triples. -/
abbrev DQMAWitness : Type :=
  ℕ × List ((Bool × ℕ) × (Bool × ℕ)) × List DQMAStepWitness

/-- Binary encoding of a per-step `DQMAStepWitness`. -/
@[expose] def encDQMAStepWitness : DQMAStepWitness ↪ List Bool :=
  encPair (encList encNat)
    (encPair (encList (encPair encBool encNat)) (encList (encPair encBool encNat)))

theorem encDQMAStepWitness_apply (st : DQMAStepWitness) :
    encDQMAStepWitness st =
      encPair (encList encNat)
        (encPair (encList (encPair encBool encNat)) (encList (encPair encBool encNat))) st := rfl

/-- Binary encoding of a full `DQMAWitness`. -/
@[expose] def encDQMAWitness : DQMAWitness ↪ List Bool :=
  encPair encNat
    (encPair (encList (encPair (encPair encBool encNat) (encPair encBool encNat)))
      (encList encDQMAStepWitness))

theorem encDQMAWitness_apply (b : DQMAWitness) :
    encDQMAWitness b =
      encPair encNat
        (encPair (encList (encPair (encPair encBool encNat) (encPair encBool encNat)))
          (encList encDQMAStepWitness)) b := rfl

/-- Polynomial-time decoder matching `encDQMAWitness`. -/
@[expose] def dqmaWitnessDecoder : Decoder encDQMAWitness :=
  Decoder.pair Decoder.nat
    (Decoder.pair
      (Decoder.list (Decoder.pair (Decoder.pair Decoder.bool Decoder.nat)
        (Decoder.pair Decoder.bool Decoder.nat)))
      (Decoder.list (Decoder.pair (Decoder.list Decoder.nat)
        (Decoder.pair (Decoder.list (Decoder.pair Decoder.bool Decoder.nat))
          (Decoder.list (Decoder.pair Decoder.bool Decoder.nat))))))

/-- Pure-integer `γ`-free KKT verification for step `t` with precision `D = 2 ^ P`. -/
@[expose] def dqmaStepCheck (N T P t : ℕ) (g : DQPGate) (pVec qVec : List (ℤ × ℤ))
    (st : DQMAStepWitness) : Bool :=
  let D := 2 ^ P
  let P_num := st.1
  let α_int := st.2.1.map decodeSigned
  let β_int := st.2.2.map decodeSigned
  let lenOk := decide (P_num.length = N * N) &&
    decide (α_int.length = N) && decide (β_int.length = N)
  let dualBound := 3 * N * D
  let dualsOk := (List.range N).all fun i =>
    decide ((α_int.getD i 0).natAbs ≤ dualBound) &&
    decide ((β_int.getD i 0).natAbs ≤ dualBound)
  let entriesOk := (List.range N).all fun i =>
    (List.range N).all fun j =>
      let pij := P_num.getD (i * N + j) 0
      decide (pij ≤ D) &&
      if dqpGateSupp g i j then
        decide (0 ≤ (pij : ℤ) + α_int.getD i 0 + β_int.getD j 0 + 3)
      else decide (pij = 0)
  let pNums := pVec.map normSqInt
  let qNums := qVec.map normSqInt
  let D2 := D * D
  let D_p1 := 2 ^ (P * (2 * t + 1))
  let D_p3 := 2 ^ (P * (2 * t + 3))
  let D_p4 := 2 ^ (P * (2 * t + 4))
  let rowErr := ((List.range N).map fun i =>
    let Ri := ((List.range N).map fun j => P_num.getD (i * N + j) 0).sum
    (((D_p1 * Ri : ℕ) : ℤ) - ((pNums.getD i 0 : ℕ) : ℤ)).natAbs).sum
  let colErr := ((List.range N).map fun j =>
    let Cj := ((List.range N).map fun i => P_num.getD (i * N + j) 0).sum
    (((D_p3 * Cj : ℕ) : ℤ) - ((qNums.getD j 0 : ℕ) : ℤ)).natAbs).sum
  let margBound := 64 * N * N * (T + 1)
  let margOk := decide (rowErr ≤ margBound * D_p1) && decide (colErr ≤ margBound * D_p3)
  let sumP2 := ((List.range N).map fun i =>
    ((List.range N).map fun j =>
      let pij := P_num.getD (i * N + j) 0
      pij * pij).sum).sum
  let sumαp := ((List.range N).map fun i =>
    α_int.getD i 0 * ((pNums.getD i 0 : ℕ) : ℤ)).sum
  let sumβq := ((List.range N).map fun j =>
    β_int.getD j 0 * ((qNums.getD j 0 : ℕ) : ℤ)).sum
  let gapLHS : ℤ := ((D_p3 * sumP2 : ℕ) : ℤ) + ((D2 : ℕ) : ℤ) * sumαp + sumβq
  let gapRHS : ℤ := ((256 * N * N * (T + 1) * D_p4 : ℕ) : ℤ)
  let gapOk := decide (gapLHS ≤ gapRHS)
  lenOk && dualsOk && entriesOk && margOk && gapOk

theorem dqmaStepCheck_eq_true_iff (N T P t : ℕ) (g : DQPGate) (pVec qVec : List (ℤ × ℤ))
    (st : DQMAStepWitness) :
    dqmaStepCheck N T P t g pVec qVec st = true ↔
      let D := 2 ^ P; let α_int := st.2.1.map decodeSigned; let β_int := st.2.2.map decodeSigned
      let pNums := pVec.map normSqInt; let qNums := qVec.map normSqInt
      let D_p1 := 2 ^ (P * (2 * t + 1)); let D_p3 := 2 ^ (P * (2 * t + 3))
      let D_p4 := 2 ^ (P * (2 * t + 4))
      st.1.length = N * N ∧ α_int.length = N ∧ β_int.length = N ∧
      (∀ i < N, (α_int.getD i 0).natAbs ≤ 3 * N * D ∧ (β_int.getD i 0).natAbs ≤ 3 * N * D) ∧
      (∀ i < N, ∀ j < N, let pij := st.1.getD (i * N + j) 0
        pij ≤ D ∧ if dqpGateSupp g i j then
          0 ≤ (pij : ℤ) + α_int.getD i 0 + β_int.getD j 0 + 3 else pij = 0) ∧
      ((List.range N).map fun i => let Ri := ((List.range N).map fun j =>
        st.1.getD (i * N + j) 0).sum
        (((D_p1 * Ri : ℕ) : ℤ) - ((pNums.getD i 0 : ℕ) : ℤ)).natAbs).sum ≤
          64 * N * N * (T + 1) * D_p1 ∧
      ((List.range N).map fun j => let Cj := ((List.range N).map fun i =>
        st.1.getD (i * N + j) 0).sum
        (((D_p3 * Cj : ℕ) : ℤ) - ((qNums.getD j 0 : ℕ) : ℤ)).natAbs).sum ≤
          64 * N * N * (T + 1) * D_p3 ∧
      (((D_p3 * ((List.range N).map fun i => ((List.range N).map fun j =>
        let pij := st.1.getD (i * N + j) 0; pij * pij).sum).sum : ℕ) : ℤ) +
        ((D * D : ℕ) : ℤ) * ((List.range N).map fun i =>
          α_int.getD i 0 * ((pNums.getD i 0 : ℕ) : ℤ)).sum +
        ((List.range N).map fun j =>
          β_int.getD j 0 * ((qNums.getD j 0 : ℕ) : ℤ)).sum) ≤
        ((256 * N * N * (T + 1) * D_p4 : ℕ) : ℤ) := by
  unfold dqmaStepCheck
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    apply_ite (· = true), and_assoc]

/-- Row sums of a flat `N × N` nonnegative integer table `P_num`. -/
@[expose] def flatRowSums (N : ℕ) (P_num : List ℕ) : List ℕ :=
  (List.range N).map fun i => ((List.range N).map fun j => P_num.getD (i * N + j) 0).sum

/-- Scaled integer floor of one history `idx < N ^ (T + 1)`'s approximate Markov probability. -/
@[expose] def dqmaHistoryTerm (A : List Bool × List (List Bool) → Bool) (x : List Bool)
    (m N T P P_div : ℕ) (p0Nums : List ℕ) (stepPNums : List (List ℕ))
    (stepRowSums : List (List ℕ)) (idx : ℕ) : ℕ :=
  let h := decodeTuple N (T + 1) idx
  let hBits := h.map (natToBits m)
  if A (x, hBits) then
    let D := 2 ^ P
    let h0 := h.getD 0 0
    let p0 := p0Nums.getD h0 0
    let numProd := (((List.range T).map fun t =>
      let ht := h.getD t 0
      let ht1 := h.getD (t + 1) 0
      (((stepPNums.getD t []).getD (ht * N + ht1) 0 : ℕ) : ℤ)).prod).natAbs
    let denProd := (((List.range T).map fun t =>
      let ht := h.getD t 0
      (((stepRowSums.getD t []).getD ht 0 : ℕ) : ℤ)).prod).natAbs
    let num := p0 * numProd
    let den := D * D * denProd
    if den = 0 then 0 else (2 ^ P_div * num) / den
  else 0

/-- Polynomial-time check on a padded instance `u` and witness `b` for a `DQPVerifier`. -/
@[expose] def dqmaPaddedCheck (V : DQPVerifier) (p : List Bool × DQMAWitness) : Bool :=
  let u := p.1
  let b := p.2
  let x := unframe u
  let n := x.length
  let w := V.witnessLength n
  let m := V.width n
  let gs := V.gates x
  let T := gs.length
  let P := 6 * m + 4 * T + 40
  let P_div := m * (T + 1) + 10
  let D := 2 ^ P
  let N_pow := 2 ^ m
  let Nw_pow := 2 ^ w
  let Nh_pow := N_pow ^ (T + 1)
  if decide (N_pow ≤ u.length) && decide (N_pow * N_pow ≤ u.length) &&
      decide (Nh_pow ≤ u.length) then
    let N := min u.length N_pow
    let Nw := min u.length Nw_pow
    let Nh := min u.length Nh_pow
    let rNat := b.1
    let rawVec := b.2.1
    let steps := b.2.2
    let φVec := rawVec.map decodeIntPair
    let N0 := (φVec.map normSqInt).sum
    let D2 := D * D
    let maxCoord := 2 * D
    let coordsOk := φVec.all fun z => decide (z.1.natAbs ≤ maxCoord ∧ z.2.natAbs ≤ maxCoord)
    let normOk := decide (N0 ≤ D2 + 8 * Nw_pow * D) && decide (D2 ≤ N0 + 8 * Nw_pow * D)
    if checkInvSqrt2Cert D rNat && decide (rawVec.length = Nw) && coordsOk && normOk &&
        decide (steps.length = T) then
      let v0 := initStateVec N Nw φVec
      let traj := simDQPTrajectory N (D : ℤ) (rNat : ℤ) gs v0
      let stepsOk := (List.range T).all fun t =>
        dqmaStepCheck N T P t (gs.getD t (.not 0)) (traj.getD t []) (traj.getD (t + 1) [])
          (steps.getD t ([], [], []))
      if stepsOk then
        let p0Nums := v0.map normSqInt
        let stepPNums := steps.map Prod.fst
        let stepRowSums := stepPNums.map (flatRowSums N)
        let totalScaled := ((List.range Nh).map fun idx =>
          dqmaHistoryTerm V.accept x m N T P P_div p0Nums stepPNums stepRowSums idx).sum
        decide (2 ^ P_div ≤ 2 * totalScaled)
      else false
    else false
  else false

theorem dqmaPaddedCheck_true_bounds (V : DQPVerifier) {u : List Bool} {b : DQMAWitness}
    (hb : dqmaPaddedCheck V (u, b) = true) :
    let x := unframe u; let w := V.witnessLength x.length; let m := V.width x.length
    let gs := V.gates x; let T := gs.length; let P := 6 * m + 4 * T + 40; let D : ℕ := 2 ^ P
    let φVec := b.2.1.map decodeIntPair
    let v0 := initStateVec (2 ^ m) (2 ^ w) φVec
    let traj := simDQPTrajectory (2 ^ m) (D : ℤ) (b.1 : ℤ) gs v0
    2 ^ m ≤ u.length ∧ 2 ^ m * 2 ^ m ≤ u.length ∧ (2 ^ m) ^ (T + 1) ≤ u.length ∧
      checkInvSqrt2Cert D b.1 = true ∧ b.2.1.length = 2 ^ w ∧
      (∀ z ∈ φVec, z.1.natAbs ≤ 2 * D ∧ z.2.natAbs ≤ 2 * D) ∧ b.2.2.length = T ∧
      (∀ t < T, dqmaStepCheck (2 ^ m) T P t (gs.getD t (.not 0)) (traj.getD t [])
        (traj.getD (t + 1) []) (b.2.2.getD t ([], [], [])) = true) := by
  simp only [dqmaPaddedCheck] at hb
  split_ifs at hb with h1 h2 h3
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h1 h2 h3
  have hNw : 2 ^ V.witnessLength (unframe u).length ≤ u.length :=
    (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right _ _)).trans h1.1.1
  rw [Nat.min_eq_right hNw] at h2
  rw [Nat.min_eq_right h1.1.1, Nat.min_eq_right hNw] at h3
  exact ⟨h1.1.1, h1.1.2, h1.2, h2.1.1.1.1, h2.1.1.1.2, h2.1.1.2, h2.2, h3⟩

theorem dqmaPaddedCheck_eq_true_of_padded (V : DQPVerifier) {u x : List Bool} {b : DQMAWitness}
    (hunf : unframe u = x) (hN : 2 ^ V.width x.length ≤ u.length)
    (hN2 : 2 ^ V.width x.length * 2 ^ V.width x.length ≤ u.length)
    (hNh : (2 ^ V.width x.length) ^ ((V.gates x).length + 1) ≤ u.length)
    (hNw : 2 ^ V.witnessLength x.length ≤ u.length) :
    dqmaPaddedCheck V (u, b) = true ↔
      let w := V.witnessLength x.length; let m := V.width x.length; let gs := V.gates x
      let T := gs.length; let P := 6 * m + 4 * T + 40; let P_div := m * (T + 1) + 10
      let D : ℕ := 2 ^ P; let φVec := b.2.1.map decodeIntPair; let N0 := (φVec.map normSqInt).sum
      let v0 := initStateVec (2 ^ m) (2 ^ w) φVec
      let traj := simDQPTrajectory (2 ^ m) (D : ℤ) (b.1 : ℤ) gs v0
      let stepsOk := (List.range T).all fun t => dqmaStepCheck (2 ^ m) T P t (gs.getD t (.not 0))
        (traj.getD t []) (traj.getD (t + 1) []) (b.2.2.getD t ([], [], []))
      let totalScaled := ((List.range ((2 ^ m) ^ (T + 1))).map fun idx =>
        dqmaHistoryTerm V.accept x m (2 ^ m) T P P_div (v0.map normSqInt) (b.2.2.map Prod.fst)
          ((b.2.2.map Prod.fst).map (flatRowSums (2 ^ m))) idx).sum
      checkInvSqrt2Cert D b.1 = true ∧ b.2.1.length = 2 ^ w ∧
      (∀ z ∈ φVec, z.1.natAbs ≤ 2 * D ∧ z.2.natAbs ≤ 2 * D) ∧
      N0 ≤ D * D + 8 * 2 ^ w * D ∧ D * D ≤ N0 + 8 * 2 ^ w * D ∧
      b.2.2.length = T ∧ stepsOk = true ∧ 2 ^ P_div ≤ 2 * totalScaled := by
  simp only [dqmaPaddedCheck, hunf]
  have hg1 : (decide (2 ^ V.width x.length ≤ u.length) &&
      decide (2 ^ V.width x.length * 2 ^ V.width x.length ≤ u.length) &&
      decide ((2 ^ V.width x.length) ^ ((V.gates x).length + 1) ≤ u.length)) = true := by
    simp [hN, hN2, hNh]
  rw [ite_eq_left_of_eq_true _ _ (eq_true hg1), Nat.min_eq_right hN, Nat.min_eq_right hNw,
    Nat.min_eq_right hNh]
  split_ifs with hg2 hstOk
  · simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hg2
    simp only [decide_eq_true_eq]
    exact ⟨fun h => ⟨hg2.1.1.1.1, hg2.1.1.1.2, hg2.1.1.2, hg2.1.2.1, hg2.1.2.2, hg2.2, hstOk, h⟩,
      fun h => h.2.2.2.2.2.2.2⟩
  · simp only [false_iff]; intro h; exact hstOk h.2.2.2.2.2.2.1
  · simp only [false_iff]; intro h; apply hg2
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    exact ⟨⟨⟨⟨h.1, h.2.1⟩, h.2.2.1⟩, h.2.2.2.1, h.2.2.2.2.1⟩, h.2.2.2.2.2.1⟩

/-! ### Part 2: Exact Floor Specification of the History Sum -/

private def tupleEquivFin (N q : ℕ) (hN : 0 < N) : Fin (N ^ q) ≃ (Fin q → Fin N) where
  toFun idx j := ⟨(idx.val / N ^ j.val) % N, Nat.mod_lt _ hN⟩
  invFun f := ⟨∑ j : Fin q, (f j).val * N ^ j.val, by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Fin.sum_univ_castSucc, pow_succ]
      have h1 := ih (fun j => f j.castSucc)
      have h2 := (f (Fin.last q)).isLt
      have h3 : (f (Fin.last q)).val * N ^ q ≤ (N - 1) * N ^ q :=
        Nat.mul_le_mul_right _ (by omega)
      have hsum_eq : N ^ q + (N - 1) * N ^ q = N ^ q * N := by
        cases N with
        | zero => omega
        | succ N' => simp; ring
      exact (Nat.add_lt_add_of_lt_of_le h1 h3).trans_eq hsum_eq⟩
  left_inv idx := by
    apply Fin.ext; dsimp only
    suffices ∀ (q a : ℕ), a < N ^ q → (∑ j : Fin q, (a / N ^ j.val % N) * N ^ j.val) = a from
      this q idx.val idx.isLt
    intro q; induction q with
    | zero => intro a ha; simp at ha ⊢; omega
    | succ q ih =>
      intro a ha; rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, Nat.div_one, Nat.mul_one, Fin.val_succ, pow_succ']
      have hmul : (∑ j : Fin q, (a / (N * N ^ j.val) % N) * (N * N ^ j.val)) =
          N * ∑ j : Fin q, ((a / N) / N ^ j.val % N) * N ^ j.val := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
        rw [Nat.div_div_eq_div_mul]; ring
      rw [hmul, ih (a / N) (by rw [Nat.div_lt_iff_lt_mul hN]; rw [pow_succ] at ha; exact ha)]
      have := Nat.div_add_mod a N; omega
  right_inv f := by
    funext j; apply Fin.ext; dsimp only
    suffices ∀ (q : ℕ) (f : Fin q → Fin N) (j : Fin q),
        (∑ i : Fin q, (f i).val * N ^ i.val) / N ^ j.val % N = (f j).val from this q f j
    intro q; induction q with
    | zero => intro f j; exact Fin.elim0 j
    | succ q ih =>
      intro f j; rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, Nat.mul_one, Fin.val_succ, pow_succ']
      have hsum : (∑ i : Fin q, (f i.succ).val * (N * N ^ i.val)) =
          N * ∑ i : Fin q, (f i.succ).val * N ^ i.val := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [hsum]
      refine Fin.cases ?_ (fun j' => ?_) j
      · simp only [Fin.val_zero, pow_zero, Nat.div_one]
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (f 0).isLt]
      · simp only [Fin.val_succ, pow_succ']
        rw [← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hN,
          Nat.div_eq_of_lt (f 0).isLt, zero_add]
        exact ih (fun i => f i.succ) j'

private theorem list_natAbs_prod_cast (l : List ℕ) :
    ((l.map fun (n : ℕ) => (n : ℤ)).prod).natAbs = l.prod := by
  have hcast : (l.map fun (n : ℕ) => (n : ℤ)).prod = ((l.prod : ℕ) : ℤ) := by
    induction l with
    | nil => simp
    | cons a ls ih => rw [List.map_cons, List.prod_cons, List.prod_cons, ih, Nat.cast_mul]
  rw [hcast, Int.natAbs_natCast]

/-- Exact floor bounds comparing the integer history sum to the real Markov acceptance probability
under `(p0hat, Shat)`. -/
theorem dqmaHistorySum_spec (A : List Bool × List (List Bool) → Bool) (x : List Bool)
    (m T P P_div : ℕ) (p0Nums : List ℕ) (stepPNums : List (List ℕ)) :
    let N := 2 ^ m
    let D : ℝ := (2 : ℝ) ^ P
    let stepRowSums := stepPNums.map (flatRowSums N)
    let p0hat : Fin N → ℝ := fun i => (p0Nums.getD i.val 0 : ℝ) / D ^ 2
    let Phat : Fin T → Matrix (Fin N) (Fin N) ℝ := fun t i j =>
      ((stepPNums.getD t.val []).getD (i.val * N + j.val) 0 : ℝ) / D
    let Shat : Fin T → Matrix (Fin N) (Fin N) ℝ := fun t i j =>
      if ∑ j' : Fin N, Phat t i j' = 0 then 0 else Phat t i j / ∑ j' : Fin N, Phat t i j'
    let totalScaled := ((List.range (N ^ (T + 1))).map fun idx =>
      dqmaHistoryTerm A x m N T P P_div p0Nums stepPNums stepRowSums idx).sum
    let approxProb : ℝ := ∑ h : Fin (T + 1) → Fin N,
      if A (x, DQPVerifier.decodeHistory m (T + 1) h) then
        p0hat (h 0) * ∏ t : Fin T, Shat t (h ⟨t.val, by omega⟩) (h ⟨t.val + 1, by omega⟩)
      else 0
    (totalScaled : ℝ) / (2 ^ P_div : ℝ) ≤ approxProb ∧
      approxProb ≤ (totalScaled : ℝ) / (2 ^ P_div : ℝ) + ((N ^ (T +
        1) : ℕ) : ℝ) / (2 ^ P_div : ℝ) := by
  intro N D stepRowSums p0hat Phat Shat totalScaled approxProb
  have hN_pos : 0 < N := Nat.pow_pos (by norm_num)
  have hD_pos : (0 : ℝ) < D := by positivity
  have h2P : (0 : ℝ) < (2 ^ P_div : ℝ) := by positivity
  let eqv : Fin (N ^ (T + 1)) ≃ (Fin (T + 1) → Fin N) := tupleEquivFin N (T + 1) hN_pos
  have hsum_fin : totalScaled = ∑ idx : Fin (N ^ (T + 1)),
      dqmaHistoryTerm A x m N T P P_div p0Nums stepPNums stepRowSums idx.val := by
    have hfn : ((List.range (N ^ (T + 1))).map fun idx =>
        dqmaHistoryTerm A x m N T P P_div p0Nums stepPNums stepRowSums idx) =
        List.ofFn fun idx : Fin (N ^ (T + 1)) =>
          dqmaHistoryTerm A x m N T P P_div p0Nums stepPNums stepRowSums idx.val := by
      apply List.ext_getElem (by simp)
      intro i hi _; simp
    dsimp only [totalScaled]; rw [hfn, List.sum_ofFn]
  have hterm (idx : Fin (N ^ (T + 1))) :
      let h := eqv idx
      let term := dqmaHistoryTerm A x m N T P P_div p0Nums stepPNums stepRowSums idx.val
      let w : ℝ := if A (x, DQPVerifier.decodeHistory m (T + 1) h) then
          p0hat (h 0) * ∏ t : Fin T, Shat t (h ⟨t.val, by omega⟩) (h ⟨t.val + 1, by omega⟩)
        else 0
      (term : ℝ) / (2 ^ P_div : ℝ) ≤ w ∧ w ≤ ((term : ℝ) + 1) / (2 ^ P_div : ℝ) := by
    intro h term w
    have hdec_get (k : Fin (T + 1)) : (decodeTuple N (T + 1) idx.val).getD k.val 0 = (h k).val := by
      rw [List.getD_eq_getElem _ _ (by simp [decodeTuple_eq, k.isLt])]
      simp [decodeTuple_eq, h, eqv, tupleEquivFin]
    have hbits : (decodeTuple N (T + 1) idx.val).map (natToBits m) =
        DQPVerifier.decodeHistory m (T + 1) h := by
      apply List.ext_getElem (by simp [decodeTuple_eq, DQPVerifier.decodeHistory_eq])
      intro k hk _
      simp only [List.length_map, decodeTuple_eq, List.length_range] at hk
      simp only [List.getElem_map, decodeTuple_eq, List.getElem_range,
        DQPVerifier.decodeHistory_eq, List.getElem_ofFn]
      have hlt : idx.val / N ^ k % N < 2 ^ m := Nat.mod_lt _ hN_pos
      have heq : (h ⟨k, hk⟩).val = idx.val / N ^ k % N := rfl
      have hfin : h ⟨k, hk⟩ = ⟨idx.val / N ^ k % N, hlt⟩ := Fin.ext heq
      rw [hfin]
      exact (list_ofFn_equivFin_symm hlt).symm
    have hrow_eq (t : Fin T) (i : Fin N) :
        ((stepRowSums.getD t.val []).getD i.val 0 : ℝ) / D = ∑ j' : Fin N, Phat t i j' := by
      have hsum_flat (L : List ℕ) :
          ((flatRowSums N L).getD i.val 0 : ℝ) / D =
            ∑ j' : Fin N, (L.getD (i.val * N + j'.val) 0 : ℝ) / D := by
        rw [List.getD_eq_getElem _ _ (by simp [flatRowSums, i.isLt])]
        simp only [flatRowSums, List.getElem_map, List.getElem_range]
        have hof : ((List.range N).map fun j => L.getD (i.val * N + j) 0) =
            List.ofFn fun j' : Fin N => L.getD (i.val * N + j'.val) 0 := by
          apply List.ext_getElem (by simp)
          intro j hj _; simp
        rw [hof, List.sum_ofFn, Nat.cast_sum, Finset.sum_div]
      by_cases ht : t.val < stepPNums.length
      · rw [List.getD_eq_getElem stepRowSums [] (by simp [stepRowSums, ht])]
        simp only [stepRowSums, List.getElem_map]
        rw [hsum_flat]
        refine Finset.sum_congr rfl fun j' _ => ?_
        simp only [Phat, List.getD_eq_getElem stepPNums [] ht]
      · rw [List.getD_eq_default stepRowSums [] (by simp [stepRowSums]; omega)]
        simp only [List.getD_nil, Nat.cast_zero, zero_div]
        symm
        refine Finset.sum_eq_zero fun j' _ => ?_
        simp only [Phat, List.getD_eq_default stepPNums [] (Nat.le_of_not_lt ht), List.getD_nil,
          Nat.cast_zero, zero_div]
    by_cases hacc : A (x, DQPVerifier.decodeHistory m (T + 1) h) = true
    · have hterm_eq : term =
          let numProd := ∏ t : Fin T, (stepPNums.getD t.val []).getD
            ((h ⟨t.val, by omega⟩).val * N + (h ⟨t.val + 1, by omega⟩).val) 0
          let denProd := ∏ t : Fin T, (stepRowSums.getD t.val []).getD
            (h ⟨t.val, by omega⟩).val 0
          let num := p0Nums.getD (h 0).val 0 * numProd
          let den := 2 ^ P * 2 ^ P * denProd
          if den = 0 then 0 else (2 ^ P_div * num) / den := by
        dsimp only [term, dqmaHistoryTerm]
        rw [hbits, ite_eq_left_of_eq_true _ _ (eq_true hacc)]
        have h0_eq : (decodeTuple N (T + 1) idx.val).getD 0 0 = (h 0).val := hdec_get 0
        have hnp : (((List.range T).map fun t =>
              (((stepPNums.getD t []).getD
                ((decodeTuple N (T + 1) idx.val).getD t 0 * N +
                  (decodeTuple N (T + 1) idx.val).getD (t + 1) 0) 0 : ℕ) : ℤ)).prod).natAbs =
            ∏ t : Fin T, (stepPNums.getD t.val []).getD
              ((h ⟨t.val, by omega⟩).val * N + (h ⟨t.val + 1, by omega⟩).val) 0 := by
          have hmap : ((List.range T).map fun t =>
              (((stepPNums.getD t []).getD
                ((decodeTuple N (T + 1) idx.val).getD t 0 * N +
                  (decodeTuple N (T + 1) idx.val).getD (t + 1) 0) 0 : ℕ) : ℤ)) =
              ((List.ofFn fun t : Fin T => (stepPNums.getD t.val []).getD
                ((h ⟨t.val, by omega⟩).val * N + (h ⟨t.val + 1, by omega⟩).val) 0).map
                fun (n : ℕ) => (n : ℤ)) := by
            apply List.ext_getElem (by simp)
            intro t ht _
            simp only [List.length_map, List.length_range] at ht
            simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
            rw [hdec_get ⟨t, by omega⟩, hdec_get ⟨t + 1, by omega⟩]
          rw [hmap, list_natAbs_prod_cast, List.prod_ofFn]
        have hdp : (((List.range T).map fun t =>
              (((stepRowSums.getD t []).getD
                ((decodeTuple N (T + 1) idx.val).getD t 0) 0 : ℕ) : ℤ)).prod).natAbs =
            ∏ t : Fin T, (stepRowSums.getD t.val []).getD (h ⟨t.val, by omega⟩).val 0 := by
          have hmap : ((List.range T).map fun t =>
              (((stepRowSums.getD t []).getD
                ((decodeTuple N (T + 1) idx.val).getD t 0) 0 : ℕ) : ℤ)) =
              ((List.ofFn fun t : Fin T => (stepRowSums.getD t.val []).getD
                (h ⟨t.val, by omega⟩).val 0).map fun (n : ℕ) => (n : ℤ)) := by
            apply List.ext_getElem (by simp)
            intro t ht _
            simp only [List.length_map, List.length_range] at ht
            simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
            rw [hdec_get ⟨t, by omega⟩]
          rw [hmap, list_natAbs_prod_cast, List.prod_ofFn]
        simp only [h0_eq, hnp, hdp]
      set numProd := ∏ t : Fin T, (stepPNums.getD t.val []).getD
        ((h ⟨t.val, by omega⟩).val * N + (h ⟨t.val + 1, by omega⟩).val) 0
      set denProd := ∏ t : Fin T, (stepRowSums.getD t.val []).getD
        (h ⟨t.val, by omega⟩).val 0
      set num := p0Nums.getD (h 0).val 0 * numProd
      set den := 2 ^ P * 2 ^ P * denProd
      have hw_eq : w = p0hat (h 0) * ∏ t : Fin T,
          Shat t (h ⟨t.val, by omega⟩) (h ⟨t.val + 1, by omega⟩) := by
        dsimp only [w]; rw [ite_eq_left_of_eq_true _ _ (eq_true hacc)]
      by_cases hden0 : den = 0
      · have hdp0 : denProd = 0 := by
          have h2p : 2 ^ P * 2 ^ P ≠ 0 := by positivity
          exact (mul_eq_zero.mp hden0).resolve_left h2p
        obtain ⟨t₀, _, ht₀⟩ := Finset.prod_eq_zero_iff.mp hdp0
        have hrow0 : ∑ j' : Fin N, Phat t₀ (h ⟨t₀.val, by omega⟩) j' = 0 := by
          rw [← hrow_eq t₀ (h ⟨t₀.val, by omega⟩), ht₀]; simp
        have hsh0 : Shat t₀ (h ⟨t₀.val, by omega⟩) (h ⟨t₀.val + 1, by omega⟩) = 0 := by
          simp [Shat, hrow0]
        have hw0 : w = 0 := by
          rw [hw_eq, Finset.prod_eq_zero (Finset.mem_univ t₀) hsh0, mul_zero]
        have ht0 : term = 0 := by rw [hterm_eq, ite_eq_left_of_eq_true _ _ (eq_true hden0)]
        rw [hw0, ht0]; exact ⟨by simp, by positivity⟩
      · have hden_pos : 0 < den := Nat.pos_of_ne_zero hden0
        have hdp_ne : denProd ≠ 0 := fun h0 => hden0 (by simp [den, h0])
        have hw_frac : w = (num : ℝ) / (den : ℝ) := by
          rw [hw_eq]
          have hstep (t : Fin T) :
              Shat t (h ⟨t.val, by omega⟩) (h ⟨t.val + 1, by omega⟩) =
                ((stepPNums.getD t.val []).getD
                  ((h ⟨t.val, by omega⟩).val * N + (h ⟨t.val + 1, by omega⟩).val) 0 : ℝ) /
                ((stepRowSums.getD t.val []).getD (h ⟨t.val, by omega⟩).val 0 : ℝ) := by
            have hrt_ne : (stepRowSums.getD t.val []).getD (h ⟨t.val, by omega⟩).val 0 ≠ 0 :=
              fun h0 => hdp_ne (Finset.prod_eq_zero (Finset.mem_univ t) h0)
            have hrow_ne : ∑ j' : Fin N, Phat t (h ⟨t.val, by omega⟩) j' ≠ 0 := by
              rw [← hrow_eq t (h ⟨t.val, by omega⟩)]
              exact div_ne_zero (Nat.cast_ne_zero.mpr hrt_ne) hD_pos.ne'
            dsimp only [Shat]
            rw [ite_eq_right_of_eq_false _ _ (eq_false hrow_ne),
              ← hrow_eq t (h ⟨t.val, by omega⟩)]
            dsimp only [Phat]
            rw [div_div_div_cancel_right₀ hD_pos.ne']
          simp_rw [hstep, Finset.prod_div_distrib]
          dsimp only [p0hat, num, den, numProd, denProd, D]
          push_cast; field_simp
        rw [hterm_eq, ite_eq_right_of_eq_false _ _ (eq_false hden0), hw_frac]
        have hdenr : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden_pos
        have hlo : (2 ^ P_div * num) / den * den ≤ 2 ^ P_div * num := Nat.div_mul_le_self _ _
        have hhi : 2 ^ P_div * num ≤ ((2 ^ P_div * num) / den + 1) * den := by
          have := Nat.div_add_mod (2 ^ P_div * num) den
          have := Nat.mod_lt (2 ^ P_div * num) hden_pos
          nlinarith
        have hlor : (((2 ^ P_div * num) / den : ℕ) : ℝ) * (den : ℝ) ≤ (2 ^ P_div : ℝ) * (num : ℝ) :=
          by exact_mod_cast hlo
        have hhir : (2 ^ P_div : ℝ) * (num : ℝ) ≤
            ((((2 ^ P_div * num) / den : ℕ) : ℝ) + 1) * (den : ℝ) := by exact_mod_cast hhi
        exact ⟨(div_le_div_iff₀ h2P hdenr).mpr (by linarith),
          (div_le_div_iff₀ hdenr h2P).mpr (by linarith)⟩
    · have hterm0 : term = 0 := by
        dsimp only [term, dqmaHistoryTerm]; rw [hbits, ite_eq_right_of_eq_false _ _ (eq_false hacc)]
      have hw0 : w = 0 := by dsimp only [w]; rw [ite_eq_right_of_eq_false _ _ (eq_false hacc)]
      rw [hterm0, hw0]; exact ⟨by simp, by positivity⟩
  rw [hsum_fin, Nat.cast_sum, Finset.sum_div]
  have happ : approxProb = ∑ idx : Fin (N ^ (T + 1)),
      if A (x, DQPVerifier.decodeHistory m (T + 1) (eqv idx)) then
        p0hat (eqv idx 0) * ∏ t : Fin T,
          Shat t (eqv idx ⟨t.val, by omega⟩) (eqv idx ⟨t.val + 1, by omega⟩)
      else 0 :=
    (Fintype.sum_equiv eqv _ _ fun _ => rfl).symm
  rw [happ]
  constructor
  · exact Finset.sum_le_sum fun idx _ => (hterm idx).1
  · calc ∑ idx : Fin (N ^ (T + 1)), _
        ≤ ∑ idx : Fin (N ^ (T + 1)),
            (((dqmaHistoryTerm A x m N T P P_div p0Nums stepPNums stepRowSums idx.val : ℝ) + 1) /
              (2 ^ P_div : ℝ)) := Finset.sum_le_sum fun idx _ => (hterm idx).2
      _ = (∑ idx : Fin (N ^ (T + 1)),
            (dqmaHistoryTerm A x m N T P P_div p0Nums stepPNums stepRowSums idx.val : ℝ) /
              (2 ^ P_div : ℝ)) + ((N ^ (T + 1) : ℕ) : ℝ) / (2 ^ P_div : ℝ) := by
          simp_rw [add_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, mul_one_div]

/-! ### Part 3: Polynomial-Time Certificates for `dqmaPaddedCheck` -/

private theorem mapWithInput' {α β γ : Type} {encIn : γ ↪ List Bool} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {list : γ → List α} {f : γ × α → β}
    (hlist : ComputableInPolyTime list encIn (encList encA))
    (hf : ComputableInPolyTime f (encPair encIn encA) encB) :
    ComputableInPolyTime (fun x => (list x).map fun a => f (x, a)) encIn (encList encB) :=
  mapWithInput hlist hf

private theorem computableInPolyTime_decodeSigned' :
    ComputableInPolyTime decodeSigned (encPair encBool encNat) encIntBin := intBin_signMagnitude

private theorem computableInPolyTime_decodeIntPair' :
    ComputableInPolyTime decodeIntPair
      (encPair (encPair encBool encNat) (encPair encBool encNat))
      (encPair encIntBin encIntBin) :=
  (computableInPolyTime_decodeSigned'.comp (fst _ _)).prod
    (computableInPolyTime_decodeSigned'.comp (snd _ _))

private theorem computableInPolyTime_normSqInt' :
    ComputableInPolyTime normSqInt (encPair encIntBin encIntBin) encNat :=
  let ha := intBin_natAbs.comp (fst encIntBin encIntBin)
  let hb := intBin_natAbs.comp (snd encIntBin encIntBin)
  binary_add' (binary_mul.comp (ha.prod ha)) (binary_mul.comp (hb.prod hb))

private theorem computableInPolyTime_decodeTuple' :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => decodeTuple p.1.1 p.1.2 p.2)
      (encPair (encPair encNat encUnary) encNat) (encList encNat) := by
  let encIn := encPair (encPair encNat encUnary) encNat
  have hN := (fst encNat encUnary).comp (fst (encPair encNat encUnary) encNat)
  have hq := (snd encNat encUnary).comp (fst (encPair encNat encUnary) encNat)
  have hidx := snd (encPair encNat encUnary) encNat
  exact mapWithInput (range.comp hq) (binary_mod' (binary_div' (hidx.comp (fst encIn encUnary))
    (binary_pow' (hN.comp (fst encIn encUnary)) (snd encIn encUnary)))
    (hN.comp (fst encIn encUnary)))

private theorem computableInPolyTime_natToBits' :
    ComputableInPolyTime (fun p : ℕ × ℕ => natToBits p.1 p.2)
      (encPair encUnary encNat) encBits :=
  (bits_encList_polyTime encBool).2.comp (mapWithInput (range.comp (fst encUnary encNat))
    (binary_pos.comp (binary_and' ((snd encUnary encNat).comp (fst _ _))
      (binary_two_pow.comp (snd _ _)))))

private theorem computableInPolyTime_dqpgate_aux :
    ComputableInPolyTime encDQPGateAux encDQPGate
      (encPair encUnary (encPair encUnary (encPair encUnary encUnary))) :=
  ComputableInPolyTime.of_eq fun _ => rfl

private theorem computableInPolyTime_dqpgate_tag :
    ComputableInPolyTime (fun g : DQPGate => (encDQPGateAux g).1) encDQPGate encUnary :=
  (fst _ _).comp computableInPolyTime_dqpgate_aux
private theorem computableInPolyTime_dqpgate_arg1 :
    ComputableInPolyTime (fun g : DQPGate => (encDQPGateAux g).2.1) encDQPGate encUnary :=
  ((fst _ _).comp (snd _ _)).comp computableInPolyTime_dqpgate_aux
private theorem computableInPolyTime_dqpgate_arg2 :
    ComputableInPolyTime (fun g : DQPGate => (encDQPGateAux g).2.2.1) encDQPGate encUnary :=
  ((fst _ _).comp ((snd _ _).comp (snd _ _))).comp computableInPolyTime_dqpgate_aux
private theorem computableInPolyTime_dqpgate_arg3 :
    ComputableInPolyTime (fun g : DQPGate => (encDQPGateAux g).2.2.2) encDQPGate encUnary :=
  ((snd _ _).comp ((snd _ _).comp (snd _ _))).comp computableInPolyTime_dqpgate_aux

private theorem computableInPolyTime_checkInvSqrt2Cert :
    ComputableInPolyTime (fun p : ℕ × ℕ => checkInvSqrt2Cert p.1 p.2)
      (encPair encNat encNat) encBool :=
  let hD := fst encNat encNat; let hr := snd encNat encNat
  let hD2 := binary_mul.comp (hD.prod hD)
  let h2r2 := binary_mul.comp ((binary_mul.comp ((const 2).prod hr)).prod hr)
  let hr1 := binary_add' hr (const 1)
  let h2r12 := binary_mul.comp ((binary_mul.comp ((const 2).prod hr1)).prod hr1)
  (bool_and' (bool_and' (bool_and' (binary_lt' (const 0) hD) (binary_le' h2r2 hD2))
    (binary_le' hD2 h2r12)) (binary_le' hr hD)).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_dqpGateSupp :
    ComputableInPolyTime (fun p : DQPGate × ℕ × ℕ => dqpGateSupp p.1 p.2.1 p.2.2)
      (encPair encDQPGate (encPair encUnary encUnary)) encBool := by
  let encIn := encPair encDQPGate (encPair encUnary encUnary)
  have hg := fst encDQPGate (encPair encUnary encUnary)
  have hi := unary_to_binary.comp
    ((fst encUnary encUnary).comp (snd encDQPGate (encPair encUnary encUnary)))
  have hj := unary_to_binary.comp
    ((snd encUnary encUnary).comp (snd encDQPGate (encPair encUnary encUnary)))
  have htag := computableInPolyTime_dqpgate_tag.comp hg
  have ha1 := computableInPolyTime_dqpgate_arg1.comp hg
  have ha2 := computableInPolyTime_dqpgate_arg2.comp hg
  have ha3 := computableInPolyTime_dqpgate_arg3.comp hg
  have hpow1 := binary_two_pow.comp ha1
  have hpow2 := binary_two_pow.comp ha2
  have hpow3 := binary_two_pow.comp ha3
  have hbit1 := binary_pos.comp (binary_and' hi hpow1)
  have hbit2 := binary_pos.comp (binary_and' hi hpow2)
  have hxor1 := binary_xor' hi hpow1
  have hxor2 := binary_xor' hi hpow2
  have hxor3 := binary_xor' hi hpow3
  have hnot := decide_eq' hj hxor1
  have hcnot := decide_eq' hj (hbit1.ite' hxor2 hi)
  have htoff := decide_eq' hj ((bool_and' hbit1 hbit2).ite' hxor3 hi)
  have hhad := bool_or' (decide_eq' hj hi) (decide_eq' hj hxor1)
  have hph := decide_eq' hj hi
  have hcomb :=
    (unary_beq htag (const 0)).ite' hnot
    ((unary_beq htag (const 1)).ite' hcnot
    ((unary_beq htag (const 2)).ite' htoff
    ((unary_beq htag (const 3)).ite' hhad hph)))
  refine hcomb.of_enc_eq fun ⟨g, i, j⟩ => congrArg encBool ?_
  cases g with
  | not t =>
    rw [Bool.eq_iff_iff]; simp only [dqpGateSupp_not, encDQPGateAux_not, Function.comp_apply,
      beq_self_eq_true, ↓reduceIte, beq_iff_eq]
    by_cases h : j = i ^^^ 2 ^ t <;> simp [h]
  | cnot c t =>
    rw [Bool.eq_iff_iff]; simp only [dqpGateSupp_cnot, encDQPGateAux_cnot, Function.comp_apply,
      beq_self_eq_true, Nat.reduceBEq, ↓reduceIte, Bool.false_eq_true]
    by_cases h : 0 < (i &&& 2 ^ c) <;> simp [h, beq_iff_eq]
  | toffoli c₁ c₂ t =>
    rw [Bool.eq_iff_iff]; simp only [dqpGateSupp_toffoli, encDQPGateAux_toffoli,
      Function.comp_apply, beq_self_eq_true, Nat.reduceBEq, ↓reduceIte, Bool.false_eq_true,
      decide_eq_true_eq, Bool.and_eq_true]
    by_cases h1 : 0 < (i &&& 2 ^ c₁) <;> by_cases h2 : 0 < (i &&& 2 ^ c₂) <;>
      simp [h1, h2, beq_iff_eq]
  | hadamard t =>
    rw [Bool.eq_iff_iff]; simp only [dqpGateSupp_hadamard, encDQPGateAux_hadamard,
      Function.comp_apply, beq_self_eq_true, Nat.reduceBEq, ↓reduceIte, Bool.false_eq_true,
      Bool.or_eq_true, beq_iff_eq]
    by_cases h : j = i ^^^ 2 ^ t <;> simp [h]
  | phaseT t =>
    rw [Bool.eq_iff_iff]; simp [dqpGateSupp_phaseT, encDQPGateAux_phaseT, beq_iff_eq,
      decide_eq_true_eq]

private abbrev DQPSimPar : Type := ℕ × ℤ × ℤ × List (ℤ × ℤ)

private def encDQPSimPar : DQPSimPar ↪ List Bool :=
  encPair encUnary (encPair encIntBin (encPair encIntBin (encList (encPair encIntBin encIntBin))))

private theorem computableInPolyTime_simDQPGateStep :
    ComputableInPolyTime
      (fun p : ((ℕ × ℤ × ℤ) × List (ℤ × ℤ)) × DQPGate =>
        simDQPGateStep p.1.1.1 p.1.1.2.1 p.1.1.2.2 p.1.2 p.2)
      (encPair (encPair (encPair encUnary (encPair encIntBin encIntBin))
        (encList (encPair encIntBin encIntBin))) encDQPGate)
      (encList (encPair encIntBin encIntBin)) := by
  let encAll := encPair (encPair (encPair encUnary (encPair encIntBin encIntBin))
    (encList (encPair encIntBin encIntBin))) encDQPGate
  have hN : ComputableInPolyTime (fun p : ((ℕ × ℤ × ℤ) × List (ℤ × ℤ)) × DQPGate => p.1.1.1)
      encAll encUnary := (fst _ _).comp ((fst _ _).comp (fst _ _))
  have hD : ComputableInPolyTime (fun p : ((ℕ × ℤ × ℤ) × List (ℤ × ℤ)) × DQPGate => p.1.1.2.1)
      encAll encIntBin := (fst _ _).comp ((snd _ _).comp ((fst _ _).comp (fst _ _)))
  have hr : ComputableInPolyTime (fun p : ((ℕ × ℤ × ℤ) × List (ℤ × ℤ)) × DQPGate => p.1.1.2.2)
      encAll encIntBin := (snd _ _).comp ((snd _ _).comp ((fst _ _).comp (fst _ _)))
  have hv : ComputableInPolyTime (fun p : ((ℕ × ℤ × ℤ) × List (ℤ × ℤ)) × DQPGate => p.1.2)
      encAll (encList (encPair encIntBin encIntBin)) := (snd _ _).comp (fst _ _)
  have hg := snd (encPair (encPair encUnary (encPair encIntBin encIntBin))
    (encList (encPair encIntBin encIntBin))) encDQPGate
  have htag := computableInPolyTime_dqpgate_tag.comp hg
  have ha1 := computableInPolyTime_dqpgate_arg1.comp hg
  have ha2 := computableInPolyTime_dqpgate_arg2.comp hg
  have ha3 := computableInPolyTime_dqpgate_arg3.comp hg
  have hyU := snd encAll encUnary
  have hyB := unary_to_binary.comp hyU
  have hP := fst encAll encUnary
  have hN' := hN.comp hP
  have hD' := hD.comp hP
  have hr' := hr.comp hP
  have hv' := hv.comp hP
  have hpow1 := binary_two_pow.comp (ha1.comp hP)
  have hpow2 := binary_two_pow.comp (ha2.comp hP)
  have hpow3 := binary_two_pow.comp (ha3.comp hP)
  have hbit1 := binary_pos.comp (binary_and' hyB hpow1)
  have hbit2 := binary_pos.comp (binary_and' hyB hpow2)
  have hflip1 := binary_min_unary' hN' (binary_xor' hyB hpow1)
  have hflip2 := binary_min_unary' hN' (binary_xor' hyB hpow2)
  have hflip3 := binary_min_unary' hN' (binary_xor' hyB hpow3)
  have hvy := listGetDWithInput hv' hyU (0, 0)
  have hvf1 := listGetDWithInput hv' hflip1 (0, 0)
  have hvf2 := listGetDWithInput hv' hflip2 (0, 0)
  have hvf3 := listGetDWithInput hv' hflip3 (0, 0)
  have scaleD {f : (((ℕ × ℤ × ℤ) × List (ℤ × ℤ)) × DQPGate) × ℕ → ℤ × ℤ}
      (hf : ComputableInPolyTime f (encPair encAll encUnary)
        (encPair encIntBin encIntBin)) :
      ComputableInPolyTime (fun p => (p.1.1.1.2.1 * (f p).1, p.1.1.1.2.1 * (f p).2))
        (encPair encAll encUnary) (encPair encIntBin encIntBin) :=
    (intBin_mul' hD' ((fst encIntBin encIntBin).comp hf)).prod
      (intBin_mul' hD' ((snd encIntBin encIntBin).comp hf))
  have hnot := mapWithInput' (range.comp hN) (scaleD hvf1)
  have hcnot := mapWithInput' (range.comp hN) (scaleD (hbit1.ite' hvf2 hvy))
  have htoff := mapWithInput' (range.comp hN) (scaleD ((bool_and' hbit1 hbit2).ite' hvf3 hvy))
  have hp1 := (fst encIntBin encIntBin).comp hvy
  have hp2 := (snd encIntBin encIntBin).comp hvy
  have hp1' := (fst encIntBin encIntBin).comp hvf1
  have hp2' := (snd encIntBin encIntBin).comp hvf1
  have hhadT := (intBin_mul' hr' (intBin_sub' hp1' hp1)).prod
    (intBin_mul' hr' (intBin_sub' hp2' hp2))
  have hhadF := (intBin_mul' hr' (intBin_add' hp1 hp1')).prod
    (intBin_mul' hr' (intBin_add' hp2 hp2'))
  have hhad := mapWithInput' (range.comp hN) (hbit1.ite' hhadT hhadF)
  have hphT := (intBin_mul' hr' (intBin_sub' hp1 hp2)).prod
    (intBin_mul' hr' (intBin_add' hp1 hp2))
  have hph := mapWithInput' (range.comp hN) (hbit1.ite' hphT (scaleD hvy))
  have hcomb :=
    (unary_beq htag (const 0)).ite' hnot
    ((unary_beq htag (const 1)).ite' hcnot
    ((unary_beq htag (const 2)).ite' htoff
    ((unary_beq htag (const 3)).ite' hhad hph)))
  refine hcomb.of_enc_eq fun ⟨⟨⟨N, D, rInt⟩, v⟩, g⟩ =>
    congrArg (encList (encPair encIntBin encIntBin)) ?_
  cases g with
  | not t => simp [simDQPGateStep_not, encDQPGateAux_not]
  | cnot c t =>
    simp only [simDQPGateStep_cnot, encDQPGateAux_cnot, Function.comp_apply, beq_self_eq_true,
      Nat.reduceBEq, ↓reduceIte, Bool.false_eq_true]
    refine List.map_congr_left fun y _ => ?_
    by_cases hc : 0 < (y &&& 2 ^ c) <;> simp [hc]
  | toffoli c₁ c₂ t =>
    simp only [simDQPGateStep_toffoli, encDQPGateAux_toffoli, Function.comp_apply,
      beq_self_eq_true, Nat.reduceBEq, ↓reduceIte, Bool.false_eq_true]
    refine List.map_congr_left fun y _ => ?_
    by_cases h1 : 0 < (y &&& 2 ^ c₁) <;> by_cases h2 : 0 < (y &&& 2 ^ c₂) <;> simp [h1, h2]
  | hadamard t =>
    simp only [simDQPGateStep_hadamard, encDQPGateAux_hadamard, Function.comp_apply,
      beq_self_eq_true, Nat.reduceBEq, ↓reduceIte, Bool.false_eq_true]
    refine List.map_congr_left fun y _ => ?_
    by_cases ht : 0 < (y &&& 2 ^ t) <;> simp [ht]
  | phaseT t =>
    simp only [simDQPGateStep_phaseT, encDQPGateAux_phaseT, Function.comp_apply,
      Nat.reduceBEq, ↓reduceIte, Bool.false_eq_true]
    refine List.map_congr_left fun y _ => ?_
    by_cases ht : 0 < (y &&& 2 ^ t) <;> simp [ht]

private theorem length_encPair_intBin_le' (z : ℤ × ℤ) {B : ℕ}
    (h1 : z.1.natAbs.size ≤ B) (h2 : z.2.natAbs.size ≤ B) :
    (encPair encIntBin encIntBin z).length ≤ 3 * B + 4 := by
  simp only [encPair_apply, List.length_append, length_frame, length_encIntBin]; omega

private theorem simDQPGateStep_size_bound (N : ℕ) (D rInt : ℤ) (v : List (ℤ × ℤ)) (g : DQPGate)
    {B Bc : ℕ} (hB : ∀ z ∈ v, z.1.natAbs.size ≤ B ∧ z.2.natAbs.size ≤ B)
    (hD : D.natAbs.size ≤ Bc) (hr : rInt.natAbs.size ≤ Bc) :
    ∀ z ∈ simDQPGateStep N D rInt v g,
      z.1.natAbs.size ≤ B + Bc + 1 ∧ z.2.natAbs.size ≤ B + Bc + 1 := by
  have hgetD (i : ℕ) : (v.getD i (0, 0)).1.natAbs.size ≤ B ∧
      (v.getD i (0, 0)).2.natAbs.size ≤ B := by
    by_cases hi : i < v.length
    · rw [List.getD_eq_getElem _ _ hi]; exact hB _ (List.getElem_mem hi)
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hi)]; simp
  have hmulD (p : ℤ × ℤ) (hp : p.1.natAbs.size ≤ B ∧ p.2.natAbs.size ≤ B) :
      (D * p.1).natAbs.size ≤ B + Bc + 1 ∧ (D * p.2).natAbs.size ≤ B + Bc + 1 := by
    have := Int.size_natAbs_mul_le D p.1; have := Int.size_natAbs_mul_le D p.2; omega
  have hmulR_sub (a b : ℤ) (ha : a.natAbs.size ≤ B) (hb : b.natAbs.size ≤ B) :
      (rInt * (a - b)).natAbs.size ≤ B + Bc + 1 := by
    have := Int.size_natAbs_mul_le rInt (a - b); have := Int.size_natAbs_sub_le a b
    have : max a.natAbs.size b.natAbs.size ≤ B := max_le ha hb; omega
  have hmulR_add (a b : ℤ) (ha : a.natAbs.size ≤ B) (hb : b.natAbs.size ≤ B) :
      (rInt * (a + b)).natAbs.size ≤ B + Bc + 1 := by
    have := Int.size_natAbs_mul_le rInt (a + b); have := Int.size_natAbs_add_le a b
    have : max a.natAbs.size b.natAbs.size ≤ B := max_le ha hb; omega
  cases g with
  | not t => intro z hz; obtain ⟨y, -, rfl⟩ := List.mem_map.mp hz; exact hmulD _ (hgetD _)
  | cnot c t =>
    intro z hz; obtain ⟨y, -, rfl⟩ := List.mem_map.mp hz
    dsimp only; split_ifs <;> exact hmulD _ (hgetD _)
  | toffoli c₁ c₂ t =>
    intro z hz; obtain ⟨y, -, rfl⟩ := List.mem_map.mp hz
    dsimp only; split_ifs <;> exact hmulD _ (hgetD _)
  | hadamard t =>
    intro z hz; obtain ⟨y, -, rfl⟩ := List.mem_map.mp hz
    have hp := hgetD y; have hp' := hgetD (min N (y ^^^ 2 ^ t)); dsimp only; split_ifs
    · exact ⟨hmulR_sub _ _ hp'.1 hp.1, hmulR_sub _ _ hp'.2 hp.2⟩
    · exact ⟨hmulR_add _ _ hp.1 hp'.1, hmulR_add _ _ hp.2 hp'.2⟩
  | phaseT t =>
    intro z hz; obtain ⟨y, -, rfl⟩ := List.mem_map.mp hz; have hp := hgetD y; dsimp only; split_ifs
    · exact ⟨hmulR_sub _ _ hp.1 hp.2, hmulR_add _ _ hp.1 hp.2⟩
    · exact hmulD _ hp

private abbrev TrajInput : Type := (ℕ × ℤ × ℤ) × (List DQPGate × List (ℤ × ℤ))

private def encTrajInput : TrajInput ↪ List Bool :=
  encPair (encPair encUnary (encPair encIntBin encIntBin))
    (encPair (encList encDQPGate) (encList (encPair encIntBin encIntBin)))

private theorem computableInPolyTime_simDQPTrajectory :
    ComputableInPolyTime
      (fun inp : TrajInput =>
        simDQPTrajectory inp.1.1 inp.1.2.1 inp.1.2.2 inp.2.1 inp.2.2)
      encTrajInput (encList (encList (encPair encIntBin encIntBin))) := by
  let encVec := encList (encPair encIntBin encIntBin)
  let encTraj := encList encVec
  let par : TrajInput → DQPSimPar := fun inp => (inp.1.1, inp.1.2.1, inp.1.2.2, inp.2.2)
  let list : TrajInput → List DQPGate := fun inp => inp.2.1
  let init : TrajInput → List (List (ℤ × ℤ)) := fun inp => [inp.2.2]
  have hpar : ComputableInPolyTime par encTrajInput encDQPSimPar :=
    ((fst _ _).comp (fst _ _)).prod
      (((fst _ _).comp ((snd _ _).comp (fst _ _))).prod
        (((snd _ _).comp ((snd _ _).comp (fst _ _))).prod ((snd _ _).comp (snd _ _))))
  have hlist : ComputableInPolyTime list encTrajInput (encList encDQPGate) :=
    (fst _ _).comp (snd _ _)
  have hinit : ComputableInPolyTime init encTrajInput encTraj :=
    (ComputableInPolyTime.cons encVec).comp (((snd _ _).comp (snd _ _)).prod (const []))
  have hstep : ComputableInPolyTime
      (fun p : (DQPSimPar × List (List (ℤ × ℤ))) × DQPGate =>
        p.1.2 ++ [simDQPGateStep p.1.1.1 p.1.1.2.1 p.1.1.2.2.1
          (p.1.2.getD (p.1.2.length - 1) p.1.1.2.2.2) p.2])
      (encPair (encPair encDQPSimPar encTraj) encDQPGate) encTraj := by
    let encS := encPair (encPair encDQPSimPar encTraj) encDQPGate
    have hparS : ComputableInPolyTime (fun p : (DQPSimPar × List (List (ℤ × ℤ))) × DQPGate =>
        p.1.1) encS encDQPSimPar :=
      (fst encDQPSimPar encTraj).comp (fst (encPair encDQPSimPar encTraj) encDQPGate)
    have hacc : ComputableInPolyTime (fun p : (DQPSimPar × List (List (ℤ × ℤ))) × DQPGate =>
        p.1.2) encS encTraj :=
      (snd encDQPSimPar encTraj).comp (fst (encPair encDQPSimPar encTraj) encDQPGate)
    have hg := snd (encPair encDQPSimPar encTraj) encDQPGate
    have hN := (fst _ _).comp hparS
    have hD := (fst _ _).comp ((snd _ _).comp hparS)
    have hr := (fst _ _).comp ((snd _ _).comp ((snd _ _).comp hparS))
    have hv0 := (snd _ _).comp ((snd _ _).comp ((snd _ _).comp hparS))
    have hidx := unary_sub' ((length_list encVec).comp hacc) (const 1)
    have hprev : ComputableInPolyTime (fun p : (DQPSimPar × List (List (ℤ × ℤ))) × DQPGate =>
        p.1.2.getD (p.1.2.length - 1) p.1.1.2.2.2) encS encVec := by
      refine (((listIsEmpty' encVec).comp hacc).ite' hv0 (listGetDWithInput hacc hidx [])).of_enc_eq
        fun ⟨⟨par, acc⟩, g⟩ => congrArg encVec ?_
      dsimp only [Function.comp_apply]
      cases acc with
      | nil => simp
      | cons a as =>
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
        have hlt : (a :: as).length - 1 < (a :: as).length := by simp
        rw [List.getD_eq_getElem _ _ hlt, List.getD_eq_getElem _ _ hlt]
    have hnxt := computableInPolyTime_simDQPGateStep.comp
      (((hN.prod (hD.prod hr)).prod hprev).prod hg)
    exact (listAppend encVec).comp
      (hacc.prod ((ComputableInPolyTime.cons encVec).comp (hnxt.prod (const []))))
  let inv : TrajInput → List DQPGate → List (List (ℤ × ℤ)) → Prop := fun inp consumed acc =>
    let L := (encTrajInput inp).length
    acc.length ≤ consumed.length + 1 ∧
      ∀ v ∈ acc, v.length ≤ L ∧
        ∀ z ∈ v, z.1.natAbs.size ≤ L + consumed.length * (L + 1) ∧
          z.2.natAbs.size ≤ L + consumed.length * (L + 1)
  let enc1 := encPair encUnary (encPair encIntBin encIntBin)
  let enc2 := encPair (encList encDQPGate) encVec
  have hlen_D (inp : TrajInput) : inp.1.2.1.natAbs.size ≤ (encTrajInput inp).length := by
    have hle : (encIntBin inp.1.2.1).length ≤ (encTrajInput inp).length :=
      (length_le_encPair_left encIntBin encIntBin inp.1.2).trans
        ((length_le_encPair_right encUnary _ inp.1).trans (length_le_encPair_left enc1 enc2 inp))
    rw [length_encIntBin] at hle; omega
  have hlen_r (inp : TrajInput) : inp.1.2.2.natAbs.size ≤ (encTrajInput inp).length := by
    have hle : (encIntBin inp.1.2.2).length ≤ (encTrajInput inp).length :=
      (length_le_encPair_right encIntBin encIntBin inp.1.2).trans
        ((length_le_encPair_right encUnary _ inp.1).trans (length_le_encPair_left enc1 enc2 inp))
    rw [length_encIntBin] at hle; omega
  have hlen_N (inp : TrajInput) : inp.1.1 ≤ (encTrajInput inp).length := by
    have hle : (encUnary inp.1.1).length ≤ (encTrajInput inp).length :=
      (length_le_encPair_left encUnary _ inp.1).trans (length_le_encPair_left enc1 enc2 inp)
    simpa [encUnary_apply] using hle
  have hlen_gs (inp : TrajInput) : inp.2.1.length ≤ (encTrajInput inp).length :=
    (length_le_length_encList encDQPGate inp.2.1).trans
      ((length_le_encPair_left (encList encDQPGate) encVec inp.2).trans
        (length_le_encPair_right enc1 enc2 inp))
  have hv0_ok (inp : TrajInput) : inp.2.2.length ≤ (encTrajInput inp).length ∧
      ∀ z ∈ inp.2.2, z.1.natAbs.size ≤ (encTrajInput inp).length ∧
        z.2.natAbs.size ≤ (encTrajInput inp).length := by
    have h21 := (length_le_encPair_right (encList encDQPGate) encVec inp.2).trans
      (length_le_encPair_right enc1 enc2 inp)
    refine ⟨(length_le_length_encList _ _).trans h21, fun z hz => ?_⟩
    have h3 := (length_le_encList_of_mem (encPair encIntBin encIntBin) hz).trans h21
    have h4 : (encIntBin z.1).length ≤ (encTrajInput inp).length :=
      (length_le_encPair_left encIntBin encIntBin z).trans h3
    have h5 : (encIntBin z.2).length ≤ (encTrajInput inp).length :=
      (length_le_encPair_right encIntBin encIntBin z).trans h3
    rw [length_encIntBin] at h4 h5; exact ⟨by omega, by omega⟩
  have hbase : ∀ inp, inv inp [] [inp.2.2] := fun inp =>
    ⟨by simp, fun v hv => by obtain rfl := List.mem_singleton.mp hv; simpa using hv0_ok inp⟩
  have hpres : ∀ inp consumed acc g, consumed ++ [g] <+: list inp → inv inp consumed acc →
      inv inp (consumed ++ [g])
        (acc ++ [simDQPGateStep inp.1.1 inp.1.2.1 inp.1.2.2
          (acc.getD (acc.length - 1) inp.2.2) g]) := by
    intro inp consumed acc g _ ⟨hlen, hv⟩
    refine ⟨by simp; omega, fun v hvm => ?_⟩
    rcases List.mem_append.mp hvm with hm | hm
    · obtain ⟨hvl, hvz⟩ := hv v hm
      refine ⟨hvl, fun z hz => ?_⟩
      have := hvz z hz
      simp only [List.length_append, List.length_singleton, Nat.add_mul, Nat.one_mul]; omega
    · obtain rfl := List.mem_singleton.mp hm
      refine ⟨by rw [simDQPGateStep_length]; exact hlen_N inp, fun z hz => ?_⟩
      have hprev_ok : ∀ z' ∈ acc.getD (acc.length - 1) inp.2.2,
          z'.1.natAbs.size ≤ (encTrajInput inp).length + consumed.length *
            ((encTrajInput inp).length + 1) ∧
          z'.2.natAbs.size ≤ (encTrajInput inp).length + consumed.length *
            ((encTrajInput inp).length + 1) := by
        by_cases hne : acc.length - 1 < acc.length
        · rw [List.getD_eq_getElem _ _ hne]; exact (hv _ (List.getElem_mem hne)).2
        · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hne)]
          intro z' hz'; have := (hv0_ok inp).2 z' hz'; omega
      have hstep := simDQPGateStep_size_bound inp.1.1 inp.1.2.1 inp.1.2.2 _ g hprev_ok
        (hlen_D inp) (hlen_r inp) z hz
      simp only [List.length_append, List.length_singleton, Nat.add_mul, Nat.one_mul]; omega
  let size : TrajInput → ℕ := fun inp =>
    let L := (encTrajInput inp).length
    (L + 1) * (2 * (L * (2 * (3 * (L + L * (L + 1)) + 4) + 1)) + 1)
  have hsize : PolyBounded (fun inp => (encTrajInput inp).length) size :=
    let hL : PolyBounded (fun inp : TrajInput => (encTrajInput inp).length) _ := .self
    (hL.add (.const 1)).mul (((PolyBounded.const 2).mul (hL.mul (((PolyBounded.const 2).mul
      (((PolyBounded.const 3).mul (hL.add (hL.mul (hL.add (.const 1))))).add (.const 4))).add
      (.const 1)))).add (.const 1))
  have hbound : ∀ inp consumed acc, consumed <+: list inp → inv inp consumed acc →
      (encTraj acc).length ≤ size inp := by
    intro inp consumed acc hpre ⟨hlen, hv⟩
    set L := (encTrajInput inp).length
    have hcL : consumed.length ≤ L := hpre.length_le.trans (hlen_gs inp)
    have hle := length_encList_le encVec acc
      (b := L * (2 * (3 * (L + L * (L + 1)) + 4) + 1)) (fun v hvm => by
        obtain ⟨hvl, hvz⟩ := hv v hvm
        have hv1 := length_encList_le (encPair encIntBin encIntBin) v
          (b := 3 * (L + L * (L + 1)) + 4) (fun z hzm => by
            have ⟨h1, h2⟩ := hvz z hzm
            have hc1 : consumed.length * (L + 1) ≤ L * (L + 1) := Nat.mul_le_mul_right _ hcL
            exact length_encPair_intBin_le' z (by omega) (by omega))
        exact hv1.trans (Nat.mul_le_mul_right _ hvl))
    exact hle.trans (Nat.mul_le_mul_right _ (by omega : acc.length ≤ L + 1))
  exact (foldlWith_spec (encA := encDQPGate)
    (step := fun (par : DQPSimPar) (acc : List (List (ℤ × ℤ))) (g : DQPGate) =>
      acc ++ [simDQPGateStep par.1 par.2.1 par.2.2.1 (acc.getD (acc.length - 1) par.2.2.2) g])
    hpar hlist hinit hstep inv hbase hpres hsize hbound).1

private theorem computableInPolyTime_flatRowSums :
    ComputableInPolyTime (fun p : ℕ × List ℕ => flatRowSums p.1 p.2)
      (encPair encUnary (encList encNat)) (encList encNat) := by
  let encIn := encPair encUnary (encList encNat)
  have hN := fst encUnary (encList encNat)
  have hP := snd encUnary (encList encNat)
  let enc1 := encPair encIn encUnary
  let enc2 := encPair enc1 encUnary
  have hN2 := hN.comp ((fst encIn encUnary).comp (fst enc1 encUnary))
  have hP2 := hP.comp ((fst encIn encUnary).comp (fst enc1 encUnary))
  have hi2 := (snd encIn encUnary).comp (fst enc1 encUnary)
  have hj2 := snd enc1 encUnary
  have hidx := unary_add' (unary_mul' hi2 hN2) hj2
  have hget := listGetDWithInput hP2 hidx 0
  have hrow := binary_sum.comp (mapWithInput' (range.comp (hN.comp (fst encIn encUnary))) hget)
  exact mapWithInput' (range.comp hN) hrow

private abbrev StepCheckIn : Type :=
  (((ℕ × ℕ × ℕ × ℕ) × DQPGate) × (List (ℤ × ℤ) × List (ℤ × ℤ))) × DQMAStepWitness

private def encStepCheckIn : StepCheckIn ↪ List Bool :=
  encPair
    (encPair
      (encPair (encPair encUnary (encPair encUnary (encPair encUnary encUnary))) encDQPGate)
      (encPair (encList (encPair encIntBin encIntBin)) (encList (encPair encIntBin encIntBin))))
    encDQMAStepWitness

private theorem computableInPolyTime_dqmaStepCheck :
    ComputableInPolyTime
      (fun p : StepCheckIn =>
        dqmaStepCheck p.1.1.1.1 p.1.1.1.2.1 p.1.1.1.2.2.1 p.1.1.1.2.2.2 p.1.1.2
          p.1.2.1 p.1.2.2 p.2)
      encStepCheckIn encBool := by
  let encU4 := encPair encUnary (encPair encUnary (encPair encUnary encUnary))
  let encL := encPair encU4 encDQPGate
  let encV := encList (encPair encIntBin encIntBin)
  let encIn := encStepCheckIn
  have h1 := fst (encPair encL (encPair encV encV)) encDQMAStepWitness
  have h11 := (fst encL (encPair encV encV)).comp h1
  have hA := (fst encU4 encDQPGate).comp h11
  have hN := (fst encUnary _).comp hA
  have hA1 := (snd encUnary _).comp hA
  have hT := (fst encUnary _).comp hA1
  have hA2 := (snd encUnary _).comp hA1
  have hP := (fst encUnary encUnary).comp hA2
  have ht := (snd encUnary encUnary).comp hA2
  have hg := (snd encU4 encDQPGate).comp h11
  have h12 := (snd encL (encPair encV encV)).comp h1
  have hpVec := (fst encV encV).comp h12
  have hqVec := (snd encV encV).comp h12
  have hst := snd (encPair encL (encPair encV encV)) encDQMAStepWitness
  have hPnum := (fst (encList encNat) _).comp hst
  have hst2 := (snd (encList encNat) _).comp hst
  have hαRaw := (fst (encList (encPair encBool encNat)) _).comp hst2
  have hβRaw := (snd (encList (encPair encBool encNat)) _).comp hst2
  have hα := mapWithInput (f := fun _ z => decodeSigned z) hαRaw
    (computableInPolyTime_decodeSigned'.comp (snd encIn _))
  have hβ := mapWithInput (f := fun _ z => decodeSigned z) hβRaw
    (computableInPolyTime_decodeSigned'.comp (snd encIn _))
  have hD := binary_two_pow.comp hP
  have hNB := unary_to_binary.comp hN
  have hTB := unary_to_binary.comp hT
  have hlenOk := bool_and'
    (bool_and' (decide_eq' ((length_list encNat).comp hPnum) (unary_mul' hN hN))
      (decide_eq' ((length_list encIntBin).comp hα) hN))
    (decide_eq' ((length_list encIntBin).comp hβ) hN)
  have hdualBound := binary_mul.comp ((binary_mul.comp ((const 3).prod hNB)).prod hD)
  have hdualsOk :=
    let hαi := intBin_natAbs.comp (listGetDWithInput (hα.comp (fst encIn encUnary))
      (snd encIn encUnary) 0)
    let hβi := intBin_natAbs.comp (listGetDWithInput (hβ.comp (fst encIn encUnary))
      (snd encIn encUnary) 0)
    let hdb := hdualBound.comp (fst encIn encUnary)
    allWith (bool_and' (binary_le' hαi hdb) (binary_le' hβi hdb)) id' (range.comp hN)
  have hentriesOk : ComputableInPolyTime
      (fun p : StepCheckIn => (List.range p.1.1.1.1).all fun i =>
        (List.range p.1.1.1.1).all fun j =>
          let pij := p.2.1.getD (i * p.1.1.1.1 + j) 0
          decide (pij ≤ 2 ^ p.1.1.1.2.2.1) &&
          if dqpGateSupp p.1.1.2 i j then
            decide (0 ≤ (pij : ℤ) + (p.2.2.1.map decodeSigned).getD i 0 +
              (p.2.2.2.map decodeSigned).getD j 0 + 3)
          else decide (pij = 0)) encIn encBool := by
    let enc1 := encPair encIn encUnary
    have hp2 := (fst encIn encUnary).comp (fst enc1 encUnary)
    have hi2 := (snd encIn encUnary).comp (fst enc1 encUnary); have hj2 := snd enc1 encUnary
    have hpij := listGetDWithInput (hPnum.comp hp2)
      (unary_add' (unary_mul' hi2 (hN.comp hp2)) hj2) 0
    have hαi := listGetDWithInput (hα.comp hp2) hi2 0
    have hβj := listGetDWithInput (hβ.comp hp2) hj2 0
    have hsupp := computableInPolyTime_dqpGateSupp.comp ((hg.comp hp2).prod (hi2.prod hj2))
    have hfeas := intBin_le' (const 0)
      (intBin_add' (intBin_add' (intBin_add' (intBin_natCast.comp hpij) hαi) hβj) (const 3))
    have hcell := bool_and' (binary_le' hpij (hD.comp hp2))
      (hsupp.ite' hfeas (decide_eq' hpij (const 0)))
    exact (allWith (allWith hcell id' (range.comp (hN.comp (fst encIn encUnary)))) id'
      (range.comp hN)).of_enc_eq fun _ => congrArg encBool (by simp)
  have hpNums := mapWithInput (f := fun _ z => normSqInt z) hpVec
    (computableInPolyTime_normSqInt'.comp (snd encIn _))
  have hqNums := mapWithInput (f := fun _ z => normSqInt z) hqVec
    (computableInPolyTime_normSqInt'.comp (snd encIn _))
  have hD2 := binary_mul.comp (hD.prod hD); have h2t := unary_mul' (const 2) ht
  have hDp1 := binary_two_pow.comp (unary_mul' hP (unary_add' h2t (const 1)))
  have hDp3 := binary_two_pow.comp (unary_mul' hP (unary_add' h2t (const 3)))
  have hDp4 := binary_two_pow.comp (unary_mul' hP (unary_add' h2t (const 4)))
  have hrowErr : ComputableInPolyTime
      (fun p : StepCheckIn => ((List.range p.1.1.1.1).map fun i =>
        let Ri := ((List.range p.1.1.1.1).map fun j => p.2.1.getD (i * p.1.1.1.1 + j) 0).sum
        (((2 ^ (p.1.1.1.2.2.1 * (2 * p.1.1.1.2.2.2 + 1)) * Ri : ℕ) : ℤ) -
          (((p.1.2.1.map normSqInt).getD i 0 : ℕ) : ℤ)).natAbs).sum) encIn encNat := by
    have hRi := listGetDWithInput ((computableInPolyTime_flatRowSums.comp (hN.prod hPnum)).comp
      (fst encIn encUnary)) (snd encIn encUnary) 0
    have hpi := listGetDWithInput (hpNums.comp (fst encIn encUnary)) (snd encIn encUnary) 0
    have hterm := intBin_natAbs.comp (intBin_sub'
      (intBin_natCast.comp (binary_mul.comp ((hDp1.comp (fst encIn encUnary)).prod hRi)))
      (intBin_natCast.comp hpi))
    refine (binary_sum.comp (mapWithInput' (range.comp hN) hterm)).of_enc_eq fun p =>
      congrArg encNat <| congrArg List.sum <| List.map_congr_left fun i hi => ?_
    dsimp only [Function.comp_apply]
    rw [List.getD_eq_getElem (flatRowSums p.1.1.1.1 p.2.1) 0
      (by simp [flatRowSums, List.mem_range.mp hi])]; simp [flatRowSums]
  have hcolErr :=
    let enc1 := encPair encIn encUnary
    let hp2 := (fst encIn encUnary).comp (fst enc1 encUnary)
    let hj2 := (snd encIn encUnary).comp (fst enc1 encUnary); let hi2 := snd enc1 encUnary
    let hCj := binary_sum.comp (mapWithInput' (range.comp (hN.comp (fst encIn encUnary)))
      (listGetDWithInput (hPnum.comp hp2) (unary_add' (unary_mul' hi2 (hN.comp hp2)) hj2) 0))
    let hqj := listGetDWithInput (hqNums.comp (fst encIn encUnary)) (snd encIn encUnary) 0
    binary_sum.comp (mapWithInput' (range.comp hN) (intBin_natAbs.comp (intBin_sub'
      (intBin_natCast.comp (binary_mul.comp ((hDp3.comp (fst encIn encUnary)).prod hCj)))
      (intBin_natCast.comp hqj))))
  have hmargBound := binary_mul.comp
    ((binary_mul.comp ((binary_mul.comp ((const 64).prod hNB)).prod hNB)).prod
      (binary_add' hTB (const 1)))
  have hmargOk := bool_and'
    (binary_le' hrowErr (binary_mul.comp (hmargBound.prod hDp1)))
    (binary_le' hcolErr (binary_mul.comp (hmargBound.prod hDp3)))
  have hsumP2 :=
    let enc1 := encPair encIn encUnary
    let hp2 := (fst encIn encUnary).comp (fst enc1 encUnary)
    let hi2 := (snd encIn encUnary).comp (fst enc1 encUnary); let hj2 := snd enc1 encUnary
    let hpij := listGetDWithInput (hPnum.comp hp2) (unary_add' (unary_mul' hi2 (hN.comp hp2)) hj2) 0
    binary_sum.comp (mapWithInput' (range.comp hN) (binary_sum.comp
      (mapWithInput' (range.comp (hN.comp (fst encIn encUnary)))
        (binary_mul.comp (hpij.prod hpij)))))
  have hsumαp := intBin_sum.comp (mapWithInput' (range.comp hN)
    (intBin_mul' (listGetDWithInput (hα.comp (fst encIn encUnary)) (snd encIn encUnary) 0)
      (intBin_natCast.comp (listGetDWithInput (hpNums.comp (fst encIn encUnary))
        (snd encIn encUnary) 0))))
  have hsumβq := intBin_sum.comp (mapWithInput' (range.comp hN)
    (intBin_mul' (listGetDWithInput (hβ.comp (fst encIn encUnary)) (snd encIn encUnary) 0)
      (intBin_natCast.comp (listGetDWithInput (hqNums.comp (fst encIn encUnary))
        (snd encIn encUnary) 0))))
  have hgapLHS := intBin_add'
    (intBin_add' (intBin_natCast.comp (binary_mul.comp (hDp3.prod hsumP2)))
      (intBin_mul' (intBin_natCast.comp hD2) hsumαp)) hsumβq
  have hgapRHS := intBin_natCast.comp (binary_mul.comp
    ((binary_mul.comp ((binary_mul.comp ((binary_mul.comp ((const 256).prod hNB)).prod hNB)).prod
      (binary_add' hTB (const 1)))).prod hDp4))
  have hgapOk := intBin_le' hgapLHS hgapRHS
  exact (bool_and' (bool_and' (bool_and' (bool_and' hlenOk hdualsOk) hentriesOk) hmargOk)
    hgapOk).of_enc_eq fun _ => rfl

private abbrev HistIn : Type :=
  (((List Bool × (ℕ × ℕ × ℕ × ℕ × ℕ)) × List ℕ) × (List (List ℕ) × List (List ℕ))) × ℕ

private def encHistIn : HistIn ↪ List Bool :=
  encPair
    (encPair
      (encPair
        (encPair encBits
          (encPair encUnary (encPair encUnary (encPair encUnary (encPair encUnary encUnary)))))
        (encList encNat))
      (encPair (encList (encList encNat)) (encList (encList encNat))))
    encUnary

private theorem getD_min_length {α : Type*} (l : List α) (k : ℕ) (d : α) :
    l.getD (min l.length k) d = l.getD k d := by
  by_cases h : k < l.length
  · rw [Nat.min_eq_right h.le]
  · rw [Nat.min_eq_left (Nat.le_of_not_lt h), List.getD_eq_default _ _ le_rfl,
      List.getD_eq_default _ _ (Nat.le_of_not_lt h)]

private theorem computableInPolyTime_dqmaHistoryTerm
    (A : List Bool × List (List Bool) → Bool)
    (hA : ComputableInPolyTime A (encPair encBits (encList encBits)) encBool) :
    ComputableInPolyTime
      (fun q : HistIn =>
        dqmaHistoryTerm A q.1.1.1.1 q.1.1.1.2.1 q.1.1.1.2.2.1 q.1.1.1.2.2.2.1
          q.1.1.1.2.2.2.2.1 q.1.1.1.2.2.2.2.2 q.1.1.2 q.1.2.1 q.1.2.2 q.2)
      encHistIn encNat := by
  let encU5 := encPair encUnary (encPair encUnary (encPair encUnary (encPair encUnary encUnary)))
  let encQ11 := encPair (encPair encBits encU5) (encList encNat)
  let encQ12 := encPair (encList (encList encNat)) (encList (encList encNat))
  let encQ := encHistIn
  have hq1 := fst (encPair encQ11 encQ12) encUnary
  have hq11 := (fst encQ11 encQ12).comp hq1
  have hp1 := (fst (encPair encBits encU5) (encList encNat)).comp hq11
  have hx := (fst encBits encU5).comp hp1
  have hpars := (snd encBits encU5).comp hp1
  have hm := (fst encUnary _).comp hpars; have hp2 := (snd encUnary _).comp hpars
  have hN := (fst encUnary _).comp hp2; have hp3 := (snd encUnary _).comp hp2
  have hT := (fst encUnary _).comp hp3; have hp4 := (snd encUnary _).comp hp3
  have hP := (fst encUnary encUnary).comp hp4; have hPdiv := (snd encUnary encUnary).comp hp4
  have hp0Nums := (snd (encPair encBits encU5) (encList encNat)).comp hq11
  have hq12 := (snd encQ11 encQ12).comp hq1
  have hstepP := (fst (encList (encList encNat)) _).comp hq12
  have hstepR := (snd (encList (encList encNat)) _).comp hq12
  have hidx := snd (encPair encQ11 encQ12) encUnary
  have hh := computableInPolyTime_decodeTuple'.comp
    (((unary_to_binary.comp hN).prod (unary_add' hT (const 1))).prod (unary_to_binary.comp hidx))
  have hbits := mapWithInput' hh
    (computableInPolyTime_natToBits'.comp ((hm.comp (fst encQ encNat)).prod (snd encQ encNat)))
  have hacc := hA.comp (hx.prod hbits); have hD := binary_two_pow.comp hP
  have hh0 := listGetDWithInput hh (const 0) 0
  have hp0 : ComputableInPolyTime (fun q : HistIn =>
      q.1.1.2.getD ((decodeTuple q.1.1.1.2.2.1 (q.1.1.1.2.2.2.1 + 1) q.2).getD 0 0) 0)
      encQ encNat :=
    (listGetDWithInput hp0Nums
      (binary_min_unary' ((length_list encNat).comp hp0Nums) hh0) 0).of_enc_eq
      fun q => congrArg encNat (getD_min_length _ _ 0).symm
  have hnumList : ComputableInPolyTime (fun q : HistIn =>
      (List.range q.1.1.1.2.2.2.1).map fun t =>
        let h := decodeTuple q.1.1.1.2.2.1 (q.1.1.1.2.2.2.1 + 1) q.2
        (((q.1.2.1.getD t []).getD (h.getD t 0 * q.1.1.1.2.2.1 + h.getD (t + 1) 0) 0 : ℕ) : ℤ))
      encQ (encList encIntBin) := by
    have hqF := fst encQ encUnary; have htS := snd encQ encUnary
    have hrow := listGetDWithInput (hstepP.comp hqF) htS []
    have hht := listGetDWithInput (hh.comp hqF) htS 0
    have hht1 := listGetDWithInput (hh.comp hqF) (unary_add' htS (const 1)) 0
    have hflat := binary_add' (binary_mul.comp (hht.prod (unary_to_binary.comp (hN.comp hqF)))) hht1
    have hval := intBin_natCast.comp
      (listGetDWithInput hrow (binary_min_unary' ((length_list encNat).comp hrow) hflat) 0)
    exact (mapWithInput' (range.comp hT) hval).of_enc_eq fun q =>
      congrArg (encList encIntBin) (List.map_congr_left fun t _ =>
        congrArg Nat.cast (getD_min_length _ _ 0).symm)
  have hdenList : ComputableInPolyTime (fun q : HistIn =>
      (List.range q.1.1.1.2.2.2.1).map fun t =>
        let h := decodeTuple q.1.1.1.2.2.1 (q.1.1.1.2.2.2.1 + 1) q.2
        (((q.1.2.2.getD t []).getD (h.getD t 0) 0 : ℕ) : ℤ))
      encQ (encList encIntBin) := by
    have hqF := fst encQ encUnary; have htS := snd encQ encUnary
    have hrow := listGetDWithInput (hstepR.comp hqF) htS []
    have hht := listGetDWithInput (hh.comp hqF) htS 0
    have hval := intBin_natCast.comp
      (listGetDWithInput hrow (binary_min_unary' ((length_list encNat).comp hrow) hht) 0)
    exact (mapWithInput' (range.comp hT) hval).of_enc_eq fun q =>
      congrArg (encList encIntBin) (List.map_congr_left fun t _ =>
        congrArg Nat.cast (getD_min_length _ _ 0).symm)
  have hnum := binary_mul.comp (hp0.prod (intBin_natAbs.comp (intBin_prod.comp hnumList)))
  have hden := binary_mul.comp ((binary_mul.comp (hD.prod hD)).prod
    (intBin_natAbs.comp (intBin_prod.comp hdenList)))
  have hquot := binary_div' (binary_mul.comp ((binary_two_pow.comp hPdiv).prod hnum)) hden
  exact (hacc.ite' ((decide_eq' hden (const 0)).ite' (const 0) hquot) (const 0)).of_enc_eq fun q =>
    congrArg encNat <| by unfold dqmaHistoryTerm; simp [decide_eq_true_eq]

private def dqmaGuard1 (V : DQPVerifier) (p : List Bool × DQMAWitness) : Bool :=
  let x := unframe p.1; let m := V.width x.length; let T := (V.gates x).length
  decide (2 ^ m ≤ p.1.length) && decide (2 ^ m * 2 ^ m ≤ p.1.length) &&
    decide ((2 ^ m) ^ (T + 1) ≤ p.1.length)

private def dqmaGuard2 (V : DQPVerifier) (p : List Bool × DQMAWitness) : Bool :=
  let x := unframe p.1; let w := V.witnessLength x.length; let m := V.width x.length
  let T := (V.gates x).length; let D := 2 ^ (6 * m + 4 * T + 40); let Nw_pow := 2 ^ w
  let Nw := min p.1.length Nw_pow; let φVec := p.2.2.1.map decodeIntPair
  let N0 := (φVec.map normSqInt).sum; let D2 := D * D; let maxCoord := 2 * D
  let coordsOk := φVec.all fun z => decide (z.1.natAbs ≤ maxCoord ∧ z.2.natAbs ≤ maxCoord)
  let normOk := decide (N0 ≤ D2 + 8 * Nw_pow * D) && decide (D2 ≤ N0 + 8 * Nw_pow * D)
  checkInvSqrt2Cert D p.2.1 && decide (p.2.2.1.length = Nw) && coordsOk && normOk &&
    decide (p.2.2.2.length = T)

private def dqmaInitVec (V : DQPVerifier) (p : List Bool × DQMAWitness) : List (ℤ × ℤ) :=
  initStateVec (min p.1.length (2 ^ V.width (unframe p.1).length))
    (min p.1.length (2 ^ V.witnessLength (unframe p.1).length)) (p.2.2.1.map decodeIntPair)

private def dqmaTraj (V : DQPVerifier) (p : List Bool × DQMAWitness) : List (List (ℤ × ℤ)) :=
  let x := unframe p.1; let m := V.width x.length; let gs := V.gates x
  simDQPTrajectory (min p.1.length (2 ^ m)) ((2 ^ (6 * m + 4 * gs.length + 40) : ℕ) : ℤ)
    (p.2.1 : ℤ) gs (dqmaInitVec V p)

private def dqmaStepsOk (V : DQPVerifier) (p : List Bool × DQMAWitness) : Bool :=
  let x := unframe p.1
  let m := V.width x.length
  let gs := V.gates x
  let T := gs.length
  let P := 6 * m + 4 * T + 40
  let N := min p.1.length (2 ^ m)
  let traj := dqmaTraj V p
  (List.range T).all fun t =>
    dqmaStepCheck N T P t (gs.getD t (.not 0)) (traj.getD t []) (traj.getD (t + 1) [])
      (p.2.2.2.getD t ([], [], []))

private def dqmaTotalOk (V : DQPVerifier) (p : List Bool × DQMAWitness) : Bool :=
  let x := unframe p.1
  let m := V.width x.length
  let T := (V.gates x).length
  let P := 6 * m + 4 * T + 40
  let P_div := m * (T + 1) + 10
  let N := min p.1.length (2 ^ m)
  let Nh := min p.1.length ((2 ^ m) ^ (T + 1))
  let p0Nums := (dqmaInitVec V p).map normSqInt
  let stepPNums := p.2.2.2.map Prod.fst
  let stepRowSums := stepPNums.map (flatRowSums N)
  let totalScaled := ((List.range Nh).map fun idx =>
    dqmaHistoryTerm V.accept x m N T P P_div p0Nums stepPNums stepRowSums idx).sum
  decide (2 ^ P_div ≤ 2 * totalScaled)

private theorem computableInPolyTime_dqmaWidth (V : DQPVerifier) :
    ComputableInPolyTime (fun p : List Bool × DQMAWitness => V.width (unframe p.1).length)
      (encPair encBits encDQMAWitness) encUnary :=
  let hn := length_bits.comp (unframe.comp (fst encBits encDQMAWitness))
  unary_add' (V.computableInPolyTime_witnessLength.comp hn)
    (V.computableInPolyTime_ancillaLength.comp hn)

private theorem computableInPolyTime_dqmaGates (V : DQPVerifier) :
    ComputableInPolyTime (fun p : List Bool × DQMAWitness => V.gates (unframe p.1))
      (encPair encBits encDQMAWitness) (encList encDQPGate) :=
  V.computableInPolyTime_gates.comp (unframe.comp (fst encBits encDQMAWitness))

private theorem computableInPolyTime_dqmaPrec (V : DQPVerifier) :
    ComputableInPolyTime (fun p : List Bool × DQMAWitness =>
        6 * V.width (unframe p.1).length + 4 * (V.gates (unframe p.1)).length + 40)
      (encPair encBits encDQMAWitness) encUnary :=
  unary_add' (unary_add' (unary_mul' (const 6) (computableInPolyTime_dqmaWidth V))
    (unary_mul' (const 4) ((length_list encDQPGate).comp (computableInPolyTime_dqmaGates V))))
    (const 40)

private theorem computableInPolyTime_dqmaN (V : DQPVerifier) :
    ComputableInPolyTime (fun p : List Bool × DQMAWitness =>
        min p.1.length (2 ^ V.width (unframe p.1).length))
      (encPair encBits encDQMAWitness) encUnary :=
  binary_min_unary' (length_bits.comp (fst encBits encDQMAWitness))
    (binary_two_pow.comp (computableInPolyTime_dqmaWidth V))

private theorem computableInPolyTime_dqmaSteps :
    ComputableInPolyTime (fun p : List Bool × DQMAWitness => p.2.2.2)
      (encPair encBits encDQMAWitness) (encList encDQMAStepWitness) :=
  (snd _ _).comp ((snd _ _).comp (snd encBits encDQMAWitness))

private theorem computableInPolyTime_dqmaGuard1 (V : DQPVerifier) :
    ComputableInPolyTime (dqmaGuard1 V) (encPair encBits encDQMAWitness) encBool := by
  have huLenB := unary_to_binary.comp (length_bits.comp (fst encBits encDQMAWitness))
  have hT := (length_list encDQPGate).comp (computableInPolyTime_dqmaGates V)
  have hNpow := binary_two_pow.comp (computableInPolyTime_dqmaWidth V)
  have hNhpow := binary_pow' hNpow (unary_add' hT (const 1))
  exact (bool_and' (bool_and' (binary_le' hNpow huLenB)
    (binary_le' (binary_mul.comp (hNpow.prod hNpow)) huLenB))
    (binary_le' hNhpow huLenB)).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_dqmaGuard2 (V : DQPVerifier) :
    ComputableInPolyTime (dqmaGuard2 V) (encPair encBits encDQMAWitness) encBool := by
  let encIn := encPair encBits encDQMAWitness
  have hu := fst encBits encDQMAWitness; have hb := snd encBits encDQMAWitness
  have hw := V.computableInPolyTime_witnessLength.comp (length_bits.comp (unframe.comp hu))
  have hT := (length_list encDQPGate).comp (computableInPolyTime_dqmaGates V)
  have hD := binary_two_pow.comp (computableInPolyTime_dqmaPrec V)
  have hNwpow := binary_two_pow.comp hw
  have hNw := binary_min_unary' (length_bits.comp hu) hNwpow
  have hrNat : ComputableInPolyTime (fun p : List Bool × DQMAWitness => p.2.1) encIn encNat :=
    (fst _ _).comp hb
  have hrawVec : ComputableInPolyTime (fun p : List Bool × DQMAWitness => p.2.2.1) encIn
      (encList (encPair (encPair encBool encNat) (encPair encBool encNat))) :=
    (fst _ _).comp ((snd _ _).comp hb)
  have hφVec := mapWithInput (f := fun _ z => decodeIntPair z) hrawVec
    (computableInPolyTime_decodeIntPair'.comp (snd encIn _))
  have hN0 := binary_sum.comp (mapWithInput (f := fun _ z => normSqInt z) hφVec
    (computableInPolyTime_normSqInt'.comp (snd encIn _)))
  have hD2 := binary_mul.comp (hD.prod hD); have hmaxCoord := binary_mul.comp ((const 2).prod hD)
  have hcoordsOk : ComputableInPolyTime
      (fun p : List Bool × DQMAWitness => (p.2.2.1.map decodeIntPair).all fun z =>
        decide (z.1.natAbs ≤ 2 * 2 ^ (6 * V.width (unframe p.1).length +
          4 * (V.gates (unframe p.1)).length + 40) ∧
          z.2.natAbs ≤ 2 * 2 ^ (6 * V.width (unframe p.1).length +
          4 * (V.gates (unframe p.1)).length + 40))) encIn encBool := by
    have htest := bool_and'
      (binary_le' (intBin_natAbs.comp ((fst encIntBin encIntBin).comp
        (snd encIn (encPair encIntBin encIntBin))))
        (hmaxCoord.comp (fst encIn (encPair encIntBin encIntBin))))
      (binary_le' (intBin_natAbs.comp ((snd encIntBin encIntBin).comp
        (snd encIn (encPair encIntBin encIntBin))))
        (hmaxCoord.comp (fst encIn (encPair encIntBin encIntBin))))
    exact (allWith htest id' hφVec).of_enc_eq fun p => congrArg encBool <| by
      rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
      exact forall_congr' fun z => imp_congr_right fun _ => by simp [Function.comp_apply]
  have h8NwD := binary_mul.comp ((binary_mul.comp ((const 8).prod hNwpow)).prod hD)
  have hnormOk := bool_and'
    (binary_le' hN0 (binary_add' hD2 h8NwD)) (binary_le' hD2 (binary_add' hN0 h8NwD))
  have hcert := computableInPolyTime_checkInvSqrt2Cert.comp (hD.prod hrNat)
  exact (bool_and' (bool_and' (bool_and' (bool_and' hcert
    (decide_eq' ((length_list _).comp hrawVec) hNw)) hcoordsOk) hnormOk)
    (decide_eq' ((length_list encDQMAStepWitness).comp computableInPolyTime_dqmaSteps)
      hT)).of_enc_eq fun p =>
      congrArg encBool (by unfold dqmaGuard2; dsimp only [Function.comp_apply])

private theorem computableInPolyTime_dqmaInitVec (V : DQPVerifier) :
    ComputableInPolyTime (dqmaInitVec V) (encPair encBits encDQMAWitness)
      (encList (encPair encIntBin encIntBin)) := by
  let encIn := encPair encBits encDQMAWitness
  have hu := fst encBits encDQMAWitness; have hb := snd encBits encDQMAWitness
  have hw := V.computableInPolyTime_witnessLength.comp (length_bits.comp (unframe.comp hu))
  have hNw := binary_min_unary' (length_bits.comp hu) (binary_two_pow.comp hw)
  have hrawVec : ComputableInPolyTime (fun p : List Bool × DQMAWitness => p.2.2.1) encIn
      (encList (encPair (encPair encBool encNat) (encPair encBool encNat))) :=
    (fst _ _).comp ((snd _ _).comp hb)
  have hφVec := mapWithInput (f := fun _ z => decodeIntPair z) hrawVec
    (computableInPolyTime_decodeIntPair'.comp (snd encIn _))
  have hp := fst encIn encUnary; have hy := snd encIn encUnary
  have hlt := binary_lt' (unary_to_binary.comp hy) (unary_to_binary.comp (hNw.comp hp))
  have hstep := hlt.ite' (listGetDWithInput (hφVec.comp hp) hy (0, 0)) (const (0, 0))
  refine (mapWithInput' (range.comp (computableInPolyTime_dqmaN V)) hstep).of_enc_eq fun p =>
    congrArg (encList (encPair encIntBin encIntBin)) <| by
      unfold dqmaInitVec; rw [initStateVec_eq]
      refine List.map_congr_left fun y _ => ?_
      dsimp only [Function.comp_apply]
      by_cases h : y < min p.1.length (2 ^ V.witnessLength (unframe p.1).length) <;> simp [h]

private theorem computableInPolyTime_dqmaTraj (V : DQPVerifier) :
    ComputableInPolyTime (dqmaTraj V) (encPair encBits encDQMAWitness)
      (encList (encList (encPair encIntBin encIntBin))) := by
  let encIn := encPair encBits encDQMAWitness
  have hD := binary_two_pow.comp (computableInPolyTime_dqmaPrec V)
  have hrNat : ComputableInPolyTime (fun p : List Bool × DQMAWitness => p.2.1) encIn encNat :=
    (fst _ _).comp (snd encBits encDQMAWitness)
  exact (computableInPolyTime_simDQPTrajectory.comp
    (((computableInPolyTime_dqmaN V).prod ((intBin_natCast.comp hD).prod
      (intBin_natCast.comp hrNat))).prod
      ((computableInPolyTime_dqmaGates V).prod (computableInPolyTime_dqmaInitVec V)))).of_enc_eq
    fun _ => rfl

private theorem computableInPolyTime_dqmaStepsOk (V : DQPVerifier) :
    ComputableInPolyTime (dqmaStepsOk V) (encPair encBits encDQMAWitness) encBool := by
  let encIn := encPair encBits encDQMAWitness
  have hgs := computableInPolyTime_dqmaGates V
  have hT := (length_list encDQPGate).comp hgs
  have hP := computableInPolyTime_dqmaPrec V; have hN := computableInPolyTime_dqmaN V
  have htraj := computableInPolyTime_dqmaTraj V
  have hp := fst encIn encUnary; have htS := snd encIn encUnary
  have hgt := listGetDWithInput (hgs.comp hp) htS (.not 0)
  have hpt := listGetDWithInput (htraj.comp hp) htS []
  have hqt := listGetDWithInput (htraj.comp hp) (unary_add' htS (const 1)) []
  have hstt := listGetDWithInput (computableInPolyTime_dqmaSteps.comp hp) htS ([], [], [])
  have harg := ((((hN.comp hp).prod ((hT.comp hp).prod ((hP.comp hp).prod htS))).prod hgt).prod
    (hpt.prod hqt)).prod hstt
  exact (allWith (computableInPolyTime_dqmaStepCheck.comp harg) id' (range.comp hT)).of_enc_eq
    fun _ => rfl

private theorem computableInPolyTime_dqmaTotalOk (V : DQPVerifier) :
    ComputableInPolyTime (dqmaTotalOk V) (encPair encBits encDQMAWitness) encBool := by
  let encIn := encPair encBits encDQMAWitness
  have hu := fst encBits encDQMAWitness; have hx := unframe.comp hu
  have hm := computableInPolyTime_dqmaWidth V
  have hT := (length_list encDQPGate).comp (computableInPolyTime_dqmaGates V)
  have hP := computableInPolyTime_dqmaPrec V
  have hPdiv := unary_add' (unary_mul' hm (unary_add' hT (const 1))) (const 10)
  have hNpow := binary_two_pow.comp hm; have hN := computableInPolyTime_dqmaN V
  have hNh := binary_min_unary' (length_bits.comp hu) (binary_pow' hNpow (unary_add' hT (const 1)))
  have hp0Nums := mapWithInput' (computableInPolyTime_dqmaInitVec V)
    (computableInPolyTime_normSqInt'.comp (snd encIn (encPair encIntBin encIntBin)))
  have hstepPNums := mapWithInput' computableInPolyTime_dqmaSteps
    ((fst (encList encNat) _).comp (snd encIn encDQMAStepWitness))
  have hstepRowSums := mapWithInput' hstepPNums
    (computableInPolyTime_flatRowSums.comp ((hN.comp (fst encIn (encList encNat))).prod
      (snd encIn (encList encNat))))
  have hp := fst encIn encUnary; have hidx := snd encIn encUnary
  have hpars := (hm.comp hp).prod
    ((hN.comp hp).prod ((hT.comp hp).prod ((hP.comp hp).prod (hPdiv.comp hp))))
  have harg := ((((hx.comp hp).prod hpars).prod (hp0Nums.comp hp)).prod
    ((hstepPNums.comp hp).prod (hstepRowSums.comp hp))).prod hidx
  have hsum := binary_sum.comp (mapWithInput' (range.comp hNh)
    ((computableInPolyTime_dqmaHistoryTerm V.accept V.computableInPolyTime_accept).comp harg))
  exact (binary_le' (binary_two_pow.comp hPdiv)
    (binary_mul.comp ((const 2).prod hsum))).of_enc_eq fun _ => rfl

theorem computableInPolyTime_dqmaPaddedCheck (V : DQPVerifier) :
    ComputableInPolyTime (dqmaPaddedCheck V) (encPair encBits encDQMAWitness) encBool :=
  ((computableInPolyTime_dqmaGuard1 V).ite'
    ((computableInPolyTime_dqmaGuard2 V).ite'
      ((computableInPolyTime_dqmaStepsOk V).ite'
        (computableInPolyTime_dqmaTotalOk V) (const false))
      (const false))
    (const false)).of_enc_eq fun _ => rfl

end Papers.arxiv_2403_02543
