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


public import CslibFrontier.Computability.Circuit.Boolean.SuccinctVerifier
public import CslibFrontier.Computability.Complexity.Classes.EXP
public import CslibFrontier.Computability.Complexity.Classes.MIP.Arithmetization
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import Papers.arxiv_2403_02543.PCPOuterCodec

import CslibFrontier.Foundations.BooleanAnalysis.MultilinearExtension
import CslibFrontier.Foundations.Data.BitString.List.Binary
import CslibFrontier.Foundations.Data.MvPolynomial.AffineLine
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2403_02543.PCPAlgebra

/-!
# Outer PCP Verifier Core Definitions and Completeness

This module defines the seven-query outer PCP verifier interface (`OuterPCP`), its per-instance
configuration (`OuterCfg`), query/verdict evaluators (`outerQueriesCfg`, `outerVerdictCfg`),
coin-string decomposition lemmas, and perfect completeness for satisfiable succinct 3CNF formulas.

## Main definitions

* `Papers.arxiv_2403_02543.OuterPCP`: interface for a fixed-width seven-query outer PCP.
* `Papers.arxiv_2403_02543.OuterCfg`: fixed-instance configuration parameters.

## Main results

* `Papers.arxiv_2403_02543.outer_complete_of_satisfiable`: perfect completeness of the
  seven-query outer verifier for any satisfiable succinct 3CNF formula.
-/

public section

namespace Papers.arxiv_2403_02543

open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean Cslib.Circuits.Boolean.Tableau
open Cslib.Complexity Cslib.Complexity.MIP Turing.MultiTapeTM MvPolynomial
open scoped BigOperators

/-- A fixed-width seven-query outer PCP verifier for a language `A ⊆ List Bool` with polynomial
randomness `R_out(n)`, polynomial symbol bit-width `W_out(n)`, perfect completeness, and
soundness at most `799 / 800`. -/
structure OuterPCP (A : Set (List Bool)) where
  /-- Number of random bits as a function of input length `n`. -/
  R_out : ℕ → ℕ
  /-- Symbol bit-width as a function of input length `n`. -/
  W_out : ℕ → ℕ
  /-- `R_out` is polynomial-time computable in unary. -/
  R_out_pt : ComputableInPolyTime R_out encUnary encUnary
  /-- `W_out` is polynomial-time computable in unary. -/
  W_out_pt : ComputableInPolyTime W_out encUnary encUnary
  /-- Seven oracle query addresses computed from `(a, ρ)`. -/
  queries : List Bool × List Bool → List ℕ
  /-- `queries` is polynomial-time computable. -/
  queries_pt : ComputableInPolyTime queries (encPair encBits encBits) (encList encNat)
  /-- Every execution makes exactly seven oracle queries. -/
  length_queries : ∀ a ρ, (queries (a, ρ)).length = 7
  /-- Boolean verdict given `(a, ρ)` and the seven returned `W_out`-bit symbols. -/
  verdict : (List Bool × List Bool) × List (List Bool) → Bool
  /-- `verdict` is polynomial-time computable. -/
  verdict_pt : ComputableInPolyTime verdict
    (encPair (encPair encBits encBits) (encList encBits)) encBool
  /-- Perfect completeness with fixed-width `W_out a.length`-bit oracle entries. -/
  complete : ∀ a ∈ A, ∃ pf : ℕ → List Bool,
    (∀ i, (pf i).length = W_out a.length) ∧
    ∀ ρ : List Bool, ρ.length = R_out a.length →
      verdict ((a, ρ), (queries (a, ρ)).map pf) = true
  /-- Soundness at most `799 / 800` against all fixed-width oracles. -/
  sound : ∀ a ∉ A, ∀ pf : ℕ → List Bool, (∀ i, (pf i).length = W_out a.length) →
    (((Finset.univ : Finset (Fin (R_out a.length) → Bool)).filter fun r =>
        verdict ((a, List.ofFn r), (queries (a, List.ofFn r)).map pf) = true).card : ℝ) /
      (2 : ℝ) ^ (R_out a.length) ≤ 799 / 800

/-! ### Outer verifier queries and verdict for fixed instance parameters -/

/-- Parameter configuration for the 7-query algebraic outer PCP verifier. -/
structure OuterCfg where
  /-- Encoded 3SAT circuit gates and literal wire indices. -/
  code : List (Op × List ℕ) × List ℕ
  /-- Number of gates in the succinct 3SAT circuit. -/
  Q : ℕ
  /-- Variable address dimension `L`. -/
  L : ℕ
  /-- Clause index dimension `S`. -/
  S : ℕ
  /-- Total algebraic polynomial dimension `N`. -/
  N : ℕ
  /-- Total degree bound `D_Q` for the bundled quotient polynomial. -/
  D_Q : ℕ
  /-- Prime modulus `p` of the base finite field `ZMod p`. -/
  p : ℕ
  /-- Bit-width `b` per field element in oracle answers. -/
  b : ℕ
  /-- Coin bit-width `κ` per sampled field coordinate. -/
  κ : ℕ
  /-- Number of field coordinates unpacked from the coin string. -/
  M_elem : ℕ

/-- Extract the `r`-th literal address vector of length `cfg.L` from assignment vector `z`. -/
@[expose] def addrVecOf (cfg : OuterCfg) (z : List ℕ) (r : ℕ) : List ℕ :=
  (List.range cfg.L).map fun i => z.getD (cfg.code.2.getD (r * (cfg.L + 1) + i) 0) 0

theorem addrVecOf_eq (cfg : OuterCfg) (z : List ℕ) (r : ℕ) :
    addrVecOf cfg z r =
      (List.range cfg.L).map fun i => z.getD (cfg.code.2.getD (r * (cfg.L + 1) + i) 0) 0 := rfl

/-- Three sign-bit wire indices extracted from `cfg.code.2`. -/
@[expose] def signWiresOf (cfg : OuterCfg) : List ℕ :=
  [cfg.code.2.getD cfg.L 0, cfg.code.2.getD (2 * cfg.L + 1) 0, cfg.code.2.getD (3 * cfg.L + 2) 0]

theorem signWiresOf_eq (cfg : OuterCfg) :
    signWiresOf cfg =
      [cfg.code.2.getD cfg.L 0, cfg.code.2.getD (2 * cfg.L + 1) 0,
        cfg.code.2.getD (3 * cfg.L + 2) 0] := rfl

/-- Seven oracle query addresses issued by the outer PCP verifier on coins `ρ`. -/
@[expose] def outerQueriesCfg (cfg : OuterCfg) (ρ : List Bool) : List ℕ :=
  let s0 := ρ.getD 0 false
  let s1 := ρ.getD 1 false
  let xs := unpackNatList cfg.p cfg.κ cfg.M_elem (ρ.drop 2)
  if !s0 && !s1 then
    let u := xs.take cfg.L
    let v := (xs.drop cfg.L).take cfg.L
    let t := xs.getD (2 * cfg.L) 0
    let qA := encTableAddr 0 cfg.p cfg.b (vecAddSmulMod cfg.p t u v)
    let qGA := encTableAddr 1 cfg.p cfg.b (u ++ v)
    [qA, qGA, qA, qA, qA, qA, qA]
  else if !s0 && s1 then
    let u := xs.take (cfg.N + 1)
    let v := (xs.drop (cfg.N + 1)).take (cfg.N + 1)
    let s := xs.getD (2 * (cfg.N + 1)) 0
    let zt := vecAddSmulMod cfg.p s u v
    let z' := zt.take cfg.N
    let qB := encTableAddr 2 cfg.p cfg.b z'
    let qGQ := encTableAddr 3 cfg.p cfg.b (u ++ v)
    [qB, qGQ, qB, qB, qB, qB, qB]
  else
    let z := xs.take cfg.N
    let v0 := (xs.drop cfg.N).take cfg.L
    let v1 := (xs.drop (cfg.N + cfg.L)).take cfg.L
    let v2 := (xs.drop (cfg.N + 2 * cfg.L)).take cfg.L
    let t0 := xs.getD (cfg.N + 3 * cfg.L) 0
    let t1 := xs.getD (cfg.N + 3 * cfg.L + 1) 0
    let t2 := xs.getD (cfg.N + 3 * cfg.L + 2) 0
    let u0 := addrVecOf cfg z 0
    let u1 := addrVecOf cfg z 1
    let u2 := addrVecOf cfg z 2
    [encTableAddr 2 cfg.p cfg.b z,
     encTableAddr 1 cfg.p cfg.b (u0 ++ v0),
     encTableAddr 1 cfg.p cfg.b (u1 ++ v1),
     encTableAddr 1 cfg.p cfg.b (u2 ++ v2),
     encTableAddr 0 cfg.p cfg.b (vecAddSmulMod cfg.p t0 u0 v0),
     encTableAddr 0 cfg.p cfg.b (vecAddSmulMod cfg.p t1 u1 v1),
     encTableAddr 0 cfg.p cfg.b (vecAddSmulMod cfg.p t2 u2 v2)]

theorem length_outerQueriesCfg (cfg : OuterCfg) (ρ : List Bool) :
    (outerQueriesCfg cfg ρ).length = 7 := by
  unfold outerQueriesCfg
  dsimp only
  split_ifs <;> rfl

theorem outerQueriesCfg_eq (cfg : OuterCfg) (ρ : List Bool) :
    outerQueriesCfg cfg ρ =
      let s0 := ρ.getD 0 false
      let s1 := ρ.getD 1 false
      let xs := unpackNatList cfg.p cfg.κ cfg.M_elem (ρ.drop 2)
      if !s0 && !s1 then
        let u := xs.take cfg.L
        let v := (xs.drop cfg.L).take cfg.L
        let t := xs.getD (2 * cfg.L) 0
        let qA := encTableAddr 0 cfg.p cfg.b (vecAddSmulMod cfg.p t u v)
        let qGA := encTableAddr 1 cfg.p cfg.b (u ++ v)
        [qA, qGA, qA, qA, qA, qA, qA]
      else if !s0 && s1 then
        let u := xs.take (cfg.N + 1)
        let v := (xs.drop (cfg.N + 1)).take (cfg.N + 1)
        let s := xs.getD (2 * (cfg.N + 1)) 0
        let zt := vecAddSmulMod cfg.p s u v
        let z' := zt.take cfg.N
        let qB := encTableAddr 2 cfg.p cfg.b z'
        let qGQ := encTableAddr 3 cfg.p cfg.b (u ++ v)
        [qB, qGQ, qB, qB, qB, qB, qB]
      else
        let z := xs.take cfg.N
        let v0 := (xs.drop cfg.N).take cfg.L
        let v1 := (xs.drop (cfg.N + cfg.L)).take cfg.L
        let v2 := (xs.drop (cfg.N + 2 * cfg.L)).take cfg.L
        let t0 := xs.getD (cfg.N + 3 * cfg.L) 0
        let t1 := xs.getD (cfg.N + 3 * cfg.L + 1) 0
        let t2 := xs.getD (cfg.N + 3 * cfg.L + 2) 0
        let u0 := addrVecOf cfg z 0
        let u1 := addrVecOf cfg z 1
        let u2 := addrVecOf cfg z 2
        [encTableAddr 2 cfg.p cfg.b z,
         encTableAddr 1 cfg.p cfg.b (u0 ++ v0),
         encTableAddr 1 cfg.p cfg.b (u1 ++ v1),
         encTableAddr 1 cfg.p cfg.b (u2 ++ v2),
         encTableAddr 0 cfg.p cfg.b (vecAddSmulMod cfg.p t0 u0 v0),
         encTableAddr 0 cfg.p cfg.b (vecAddSmulMod cfg.p t1 u1 v1),
         encTableAddr 0 cfg.p cfg.b (vecAddSmulMod cfg.p t2 u2 v2)] := rfl

/-- Acceptance verdict of the outer PCP verifier on coins `ρ` and 7 oracle answers `syms`. -/
@[expose] def outerVerdictCfg (cfg : OuterCfg) (ρ : List Bool) (syms : List (List Bool)) : Bool :=
  let s0 := ρ.getD 0 false
  let s1 := ρ.getD 1 false
  let xs := unpackNatList cfg.p cfg.κ cfg.M_elem (ρ.drop 2)
  if !s0 && !s1 then
    let v := (xs.drop cfg.L).take cfg.L
    let t := xs.getD (2 * cfg.L) 0
    if v.all (· == 0) then true
    else
      let valA := (unpackNatList cfg.p cfg.b 1 (syms.getD 0 [])).getD 0 0
      let cGA := unpackNatList cfg.p cfg.b (cfg.L + 1) (syms.getD 1 [])
      valA == hornerMod cfg.p t cGA
  else if !s0 && s1 then
    let u := xs.take (cfg.N + 1)
    let v := (xs.drop (cfg.N + 1)).take (cfg.N + 1)
    let s := xs.getD (2 * (cfg.N + 1)) 0
    if v.all (· == 0) then true
    else
      let zt := vecAddSmulMod cfg.p s u v
      let t' := zt.getD cfg.N 0
      let bVec := unpackNatList cfg.p cfg.b cfg.N (syms.getD 0 [])
      let cGQ := unpackNatList cfg.p cfg.b (cfg.D_Q + 1) (syms.getD 1 [])
      hornerMod cfg.p t' bVec == hornerMod cfg.p s cGQ
  else
    let z := xs.take cfg.N
    let v0 := (xs.drop cfg.N).take cfg.L
    let v1 := (xs.drop (cfg.N + cfg.L)).take cfg.L
    let v2 := (xs.drop (cfg.N + 2 * cfg.L)).take cfg.L
    let t0 := xs.getD (cfg.N + 3 * cfg.L) 0
    let t1 := xs.getD (cfg.N + 3 * cfg.L + 1) 0
    let t2 := xs.getD (cfg.N + 3 * cfg.L + 2) 0
    if v0.all (· == 0) || v1.all (· == 0) || v2.all (· == 0) ||
        (t0 == 0) || (t1 == 0) || (t2 == 0) then true
    else
      let bVec := unpackNatList cfg.p cfg.b cfg.N (syms.getD 0 [])
      let c0 := unpackNatList cfg.p cfg.b (cfg.L + 1) (syms.getD 1 [])
      let c1 := unpackNatList cfg.p cfg.b (cfg.L + 1) (syms.getD 2 [])
      let c2 := unpackNatList cfg.p cfg.b (cfg.L + 1) (syms.getD 3 [])
      let a0 := (unpackNatList cfg.p cfg.b 1 (syms.getD 4 [])).getD 0 0
      let a1 := (unpackNatList cfg.p cfg.b 1 (syms.getD 5 [])).getD 0 0
      let a2 := (unpackNatList cfg.p cfg.b 1 (syms.getD 6 [])).getD 0 0
      let scOk := (hornerMod cfg.p t0 c0 == a0) &&
        (hornerMod cfg.p t1 c1 == a1) && (hornerMod cfg.p t2 c2 == a2)
      let litVals := [c0.getD 0 0, c1.getD 0 0, c2.getD 0 0]
      let lhs := mulMod cfg.p (evalGateTraceMod cfg.p cfg.Q z cfg.code.1)
        (evalClauseUnsatMod cfg.p z (signWiresOf cfg) litVals)
      let rhs := vanishingSumMod cfg.p z bVec
      scOk && (lhs == rhs)

theorem outerVerdictCfg_eq (cfg : OuterCfg) (ρ : List Bool) (syms : List (List Bool)) :
    outerVerdictCfg cfg ρ syms =
      let s0 := ρ.getD 0 false
      let s1 := ρ.getD 1 false
      let xs := unpackNatList cfg.p cfg.κ cfg.M_elem (ρ.drop 2)
      if !s0 && !s1 then
        let v := (xs.drop cfg.L).take cfg.L
        let t := xs.getD (2 * cfg.L) 0
        if v.all (· == 0) then true
        else
          let valA := (unpackNatList cfg.p cfg.b 1 (syms.getD 0 [])).getD 0 0
          let cGA := unpackNatList cfg.p cfg.b (cfg.L + 1) (syms.getD 1 [])
          valA == hornerMod cfg.p t cGA
      else if !s0 && s1 then
        let u := xs.take (cfg.N + 1)
        let v := (xs.drop (cfg.N + 1)).take (cfg.N + 1)
        let s := xs.getD (2 * (cfg.N + 1)) 0
        if v.all (· == 0) then true
        else
          let zt := vecAddSmulMod cfg.p s u v
          let t' := zt.getD cfg.N 0
          let bVec := unpackNatList cfg.p cfg.b cfg.N (syms.getD 0 [])
          let cGQ := unpackNatList cfg.p cfg.b (cfg.D_Q + 1) (syms.getD 1 [])
          hornerMod cfg.p t' bVec == hornerMod cfg.p s cGQ
      else
        let z := xs.take cfg.N
        let v0 := (xs.drop cfg.N).take cfg.L
        let v1 := (xs.drop (cfg.N + cfg.L)).take cfg.L
        let v2 := (xs.drop (cfg.N + 2 * cfg.L)).take cfg.L
        let t0 := xs.getD (cfg.N + 3 * cfg.L) 0
        let t1 := xs.getD (cfg.N + 3 * cfg.L + 1) 0
        let t2 := xs.getD (cfg.N + 3 * cfg.L + 2) 0
        if v0.all (· == 0) || v1.all (· == 0) || v2.all (· == 0) ||
            (t0 == 0) || (t1 == 0) || (t2 == 0) then true
        else
          let bVec := unpackNatList cfg.p cfg.b cfg.N (syms.getD 0 [])
          let c0 := unpackNatList cfg.p cfg.b (cfg.L + 1) (syms.getD 1 [])
          let c1 := unpackNatList cfg.p cfg.b (cfg.L + 1) (syms.getD 2 [])
          let c2 := unpackNatList cfg.p cfg.b (cfg.L + 1) (syms.getD 3 [])
          let a0 := (unpackNatList cfg.p cfg.b 1 (syms.getD 4 [])).getD 0 0
          let a1 := (unpackNatList cfg.p cfg.b 1 (syms.getD 5 [])).getD 0 0
          let a2 := (unpackNatList cfg.p cfg.b 1 (syms.getD 6 [])).getD 0 0
          let scOk := (hornerMod cfg.p t0 c0 == a0) &&
            (hornerMod cfg.p t1 c1 == a1) && (hornerMod cfg.p t2 c2 == a2)
          let litVals := [c0.getD 0 0, c1.getD 0 0, c2.getD 0 0]
          let lhs := mulMod cfg.p (evalGateTraceMod cfg.p cfg.Q z cfg.code.1)
            (evalClauseUnsatMod cfg.p z (signWiresOf cfg) litVals)
          let rhs := vanishingSumMod cfg.p z bVec
          scOk && (lhs == rhs) := rfl

/-! ### Coin-string decomposition lemma -/

theorem unpackNatList_of_chunks {p κ M R : ℕ} (hp : 0 < p) (hR : 2 + M * κ ≤ R)
    (sel : Bool × Bool) (x : Fin M → Fin (2 ^ κ)) (tail : Fin (R - (2 + M * κ)) → Bool) :
    let bits : List Bool := [sel.1, sel.2] ++
      (List.ofFn x).flatMap (fun v => binaryWord κ v.val) ++ List.ofFn tail
    bits.length = R ∧
    bits.getD 0 false = sel.1 ∧
    bits.getD 1 false = sel.2 ∧
    unpackNatList p κ M (bits.drop 2) = List.ofFn fun i : Fin M => (x i).val % p := by
  have hflat_len : ((List.ofFn x).flatMap (fun v => binaryWord κ v.val)).length = M * κ := by
    have hmap : ∀ v ∈ List.ofFn x, (binaryWord κ v.val).length = κ :=
      fun v _ => length_binaryWord v.isLt
    rw [List.length_flatMap, List.map_congr_left hmap, List.map_const', List.sum_replicate,
      smul_eq_mul, List.length_ofFn]
  refine ⟨?_, by simp, by simp, ?_⟩
  · simp only [List.length_append, List.length_cons, List.length_nil, hflat_len, List.length_ofFn]
    omega
  · have hdrop : ([sel.1, sel.2] ++
        (List.ofFn x).flatMap (fun v => binaryWord κ v.val) ++ List.ofFn tail).drop 2 =
        (List.ofFn x).flatMap (fun v => binaryWord κ v.val) ++ List.ofFn tail := by
      simp
    rw [hdrop]
    refine List.ext_getElem (by simp [unpackNatList_eq]) fun i hi _ => ?_
    have hiM : i < M := by simpa [unpackNatList_eq] using hi
    simp only [unpackNatList_eq, List.getElem_map, List.getElem_range, List.getElem_ofFn, hp.ne',
      ↓reduceIte]
    have hsplit : (List.ofFn x).flatMap (fun v => binaryWord κ v.val) =
        ((List.ofFn x).take i).flatMap (fun v => binaryWord κ v.val) ++
          (binaryWord κ (x ⟨i, hiM⟩).val ++
            ((List.ofFn x).drop (i + 1)).flatMap (fun v => binaryWord κ v.val)) := by
      have hl : List.ofFn x = (List.ofFn x).take i ++
          (x ⟨i, hiM⟩ :: (List.ofFn x).drop (i + 1)) := by
        have h := (List.take_append_drop i (List.ofFn x)).symm
        rw [List.drop_eq_getElem_cons (by simp [hiM])] at h
        simpa using h
      have hfl := congrArg (List.flatMap fun v => binaryWord κ v.val) hl
      simpa only [List.flatMap_append, List.flatMap_cons] using hfl
    have hpre_len : (((List.ofFn x).take i).flatMap (fun v => binaryWord κ v.val)).length =
        i * κ := by
      have hmap : ∀ v ∈ (List.ofFn x).take i, (binaryWord κ v.val).length = κ :=
        fun v _ => length_binaryWord v.isLt
      rw [List.length_flatMap, List.map_congr_left hmap, List.map_const', List.sum_replicate,
        smul_eq_mul, List.length_take, List.length_ofFn, Nat.min_eq_left hiM.le]
    have hmid_len : (binaryWord κ (x ⟨i, hiM⟩).val).length = κ :=
      length_binaryWord (x ⟨i, hiM⟩).isLt
    rw [hsplit, List.append_assoc, List.append_assoc, List.drop_left' hpre_len,
      List.take_left' hmid_len, binaryValue_binaryWord]

private def coinsEncBits (κ M R : ℕ)
    (d : (Bool × Bool) × (Fin M → Fin (2 ^ κ)) × (Fin (R - (2 + M * κ)) → Bool)) : List Bool :=
  [d.1.1, d.1.2] ++ (List.ofFn d.2.1).flatMap (fun v => binaryWord κ v.val) ++ List.ofFn d.2.2

private theorem length_coinsEncBits {κ M R : ℕ} (hR : 2 + M * κ ≤ R)
    (d : (Bool × Bool) × (Fin M → Fin (2 ^ κ)) × (Fin (R - (2 + M * κ)) → Bool)) :
    (coinsEncBits κ M R d).length = R :=
  (unpackNatList_of_chunks (p := 1) Nat.one_pos hR d.1 d.2.1 d.2.2).1

private def coinsEncFin {κ M R : ℕ} (hR : 2 + M * κ ≤ R)
    (d : (Bool × Bool) × (Fin M → Fin (2 ^ κ)) × (Fin (R - (2 + M * κ)) → Bool)) : Fin R → Bool :=
  fun j => (coinsEncBits κ M R d)[j.val]'(by rw [length_coinsEncBits hR d]; exact j.isLt)

private theorem coinsEncFin_bijective {κ M R : ℕ} (hR : 2 + M * κ ≤ R) :
    Function.Bijective (coinsEncFin hR) := by
  refine (Fintype.bijective_iff_injective_and_card (coinsEncFin hR)).mpr ⟨?_, ?_⟩
  · intro d₁ d₂ hEq
    have hlist : coinsEncBits κ M R d₁ = coinsEncBits κ M R d₂ :=
      List.ext_getElem ((length_coinsEncBits hR d₁).trans (length_coinsEncBits hR d₂).symm)
        fun j hj _ => congrFun hEq ⟨j, (length_coinsEncBits hR d₁).symm ▸ hj⟩
    have hs0 : d₁.1.1 = d₂.1.1 := by
      have := congrArg (fun l => l.getD 0 false) hlist; simpa [coinsEncBits] using this
    have hs1 : d₁.1.2 = d₂.1.2 := by
      have := congrArg (fun l => l.getD 1 false) hlist; simpa [coinsEncBits] using this
    have hdrop : (coinsEncBits κ M R d₁).drop 2 = (coinsEncBits κ M R d₂).drop 2 :=
      congrArg (List.drop 2) hlist
    simp only [coinsEncBits, List.append_assoc] at hdrop
    have hdrop' : (List.ofFn d₁.2.1).flatMap (fun v => binaryWord κ v.val) ++ List.ofFn d₁.2.2 =
        (List.ofFn d₂.2.1).flatMap (fun v => binaryWord κ v.val) ++ List.ofFn d₂.2.2 := by
      simpa using hdrop
    have hfl1 : ((List.ofFn d₁.2.1).flatMap (fun v => binaryWord κ v.val)).length = M * κ := by
      rw [List.length_flatMap, List.map_congr_left fun v _ => length_binaryWord v.isLt,
        List.map_const', List.sum_replicate, smul_eq_mul, List.length_ofFn]
    have hfl2 : ((List.ofFn d₂.2.1).flatMap (fun v => binaryWord κ v.val)).length = M * κ := by
      rw [List.length_flatMap, List.map_congr_left fun v _ => length_binaryWord v.isLt,
        List.map_const', List.sum_replicate, smul_eq_mul, List.length_ofFn]
    obtain ⟨_, htail⟩ := List.append_inj hdrop' (hfl1.trans hfl2.symm)
    have hx : d₁.2.1 = d₂.2.1 := by
      funext i
      have hu1 := (unpackNatList_of_chunks (p := 2 ^ κ) (by positivity) hR
        d₁.1 d₁.2.1 d₁.2.2).2.2.2
      have hu2 := (unpackNatList_of_chunks (p := 2 ^ κ) (by positivity) hR
        d₂.1 d₂.2.1 d₂.2.2).2.2.2
      have heq_u : unpackNatList (2 ^ κ) κ M ((coinsEncBits κ M R d₁).drop 2) =
          unpackNatList (2 ^ κ) κ M ((coinsEncBits κ M R d₂).drop 2) := by rw [hlist]
      change unpackNatList (2 ^ κ) κ M ((coinsEncBits κ M R d₁).drop 2) = _ at hu1
      change unpackNatList (2 ^ κ) κ M ((coinsEncBits κ M R d₂).drop 2) = _ at hu2
      rw [hu1, hu2] at heq_u
      have hget := congrArg (fun l : List ℕ => l[i.val]?) heq_u
      simp only [List.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.some.injEq,
        Nat.mod_eq_of_lt (d₁.2.1 i).isLt, Nat.mod_eq_of_lt (d₂.2.1 i).isLt] at hget
      exact Fin.ext hget
    have ht : d₁.2.2 = d₂.2.2 := List.ofFn_injective htail
    exact Prod.ext (Prod.ext hs0 hs1) (Prod.ext hx ht)
  · simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fun, Fintype.card_fin]
    rw [← pow_mul, show 2 * 2 = 2 ^ 2 by norm_num, ← pow_add, ← pow_add]
    have hcomm : κ * M = M * κ := Nat.mul_comm κ M
    congr 1; omega

theorem card_filter_coins_eq_sum_sel {κ M R : ℕ} (hR : 2 + M * κ ≤ R)
    (P : (Bool × Bool) → (Fin M → Fin (2 ^ κ)) → Prop) [∀ sel, DecidablePred (P sel)]
    (Qpred : (Fin R → Bool) → Prop) [DecidablePred Qpred]
    (hPQ : ∀ (sel : Bool × Bool) (x : Fin M → Fin (2 ^ κ)) (tail : Fin (R - (2 + M * κ)) → Bool),
      let bits := [sel.1, sel.2] ++
        (List.ofFn x).flatMap (fun v => binaryWord κ v.val) ++ List.ofFn tail
      ∀ hlen : bits.length = R,
        Qpred (fun j => bits[j.val]'(hlen.symm ▸ j.isLt)) ↔ P sel x) :
    ((Finset.univ.filter fun r : Fin R → Bool => Qpred r).card : ℝ) / (2 : ℝ) ^ R =
      (∑ sel : Bool × Bool,
        ((Finset.univ.filter fun x : Fin M → Fin (2 ^ κ) => P sel x).card : ℝ) /
          ((2 ^ κ : ℝ) ^ M)) / 4 := by
  have hbij := coinsEncFin_bijective hR
  have hcard : (Finset.univ.filter fun r : Fin R → Bool => Qpred r).card =
      (∑ sel : Bool × Bool, (Finset.univ.filter fun x : Fin M → Fin (2 ^ κ) => P sel x).card) *
        2 ^ (R - (2 + M * κ)) := by
    have h1 : (Finset.univ.filter fun
          d : (Bool × Bool) × (Fin M → Fin (2 ^ κ)) × (Fin (R - (2 + M * κ)) → Bool) =>
            P d.1 d.2.1).card =
        (Finset.univ.filter fun r : Fin R → Bool => Qpred r).card := by
      refine Finset.card_bij (fun d _ => coinsEncFin hR d)
        (fun d hd => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (hPQ d.1 d.2.1 d.2.2 (length_coinsEncBits hR d)).mpr (Finset.mem_filter.mp hd).2⟩)
        (fun d₁ _ d₂ _ h => hbij.1 h)
        (fun r hr => by
          obtain ⟨d, rfl⟩ := hbij.2 r
          exact ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (hPQ d.1 d.2.1 d.2.2 (length_coinsEncBits hR d)).mp
              (Finset.mem_filter.mp hr).2⟩, rfl⟩)
    rw [← h1, Finset.card_filter, Fintype.sum_prod_type]
    have hinner (sel : Bool × Bool) :
        (∑ p : (Fin M → Fin (2 ^ κ)) × (Fin (R - (2 + M * κ)) → Bool),
          if P sel p.1 then 1 else 0) =
        (Finset.univ.filter fun x : Fin M → Fin (2 ^ κ) => P sel x).card *
          2 ^ (R - (2 + M * κ)) := by
      rw [Fintype.sum_prod_type, Finset.card_filter, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : P sel x
      · simp only [hx, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
          Fintype.card_bool, Fintype.card_fin, smul_eq_mul, mul_one, one_mul]
      · simp only [hx, ↓reduceIte, Finset.sum_const_zero, zero_mul]
    simp_rw [hinner, ← Finset.sum_mul]
  rw [hcard, Nat.cast_mul, Nat.cast_sum, Nat.cast_pow, Nat.cast_ofNat]
  have hpow : (2 : ℝ) ^ R = 4 * ((2 ^ κ : ℝ) ^ M) * (2 : ℝ) ^ (R - (2 + M * κ)) := by
    rw [← pow_mul, show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_add, ← pow_add]
    have hcomm : κ * M = M * κ := Nat.mul_comm κ M
    congr 1; omega
  have h2m : (2 : ℝ) ^ (R - (2 + M * κ)) ≠ 0 := by positivity
  rw [hpow, ← Finset.sum_div, mul_div_mul_right _ _ h2m, div_div, mul_comm ((2 ^ κ : ℝ) ^ M) 4]

/-! ### Completeness and Soundness for a Fixed Instance -/

theorem outer_complete_of_satisfiable {Q L S R_pad W_pad : ℕ}
    (c : Circuit signature Q (3 * (L + 1))) (hS : c.size = S)
    (hsat : (SuccinctVerifier.toCNF c).Satisfiable)
    {p b κ : ℕ} (hp_prime : p.Prime)
    (_hD_Q_lt : 30000 * (Q + S + (3 * S + 3 * (L + 1)) + L + 2) + 100 < p)
    (hb : p < 2 ^ b) (hW : (Q + S + (3 * S + 3 * (L + 1)) + 1) * b ≤ W_pad) :
    let N := Q + S
    let D_Q := N + (3 * S + 3 * (L + 1))
    let cfg : OuterCfg := ⟨c.code, Q, L, S, N, D_Q, p, b, κ, 2 * N + 3 * L + 3⟩
    ∃ pf : ℕ → List Bool, (∀ i, (pf i).length = W_pad) ∧
      ∀ ρ : List Bool, ρ.length = R_pad →
        outerVerdictCfg cfg ρ ((outerQueriesCfg cfg ρ).map pf) = true := by
  classical
  have : Fact p.Prime := ⟨hp_prime⟩
  have hp_pos : 0 < p := hp_prime.pos
  set N := Q + S
  set D_P := 3 * S + 3 * (L + 1)
  set D_Q := N + D_P
  set cfg : OuterCfg := ⟨c.code, Q, L, S, N, D_Q, p, b, κ, 2 * N + 3 * L + 3⟩
  have hc_size : Q + c.size = N := by omega
  obtain ⟨Ap, hAp_mem, hAp_zero⟩ :=
    (satisfiable_toCNF_iff_forall_eval_base_eq_zero (F := ZMod p) c).mp hsat
  have hAp_deg : Ap.totalDegree ≤ L := by
    refine Finset.sup_le fun s hs => ?_
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    calc ∑ i : Fin L, s i ≤ ∑ _i : Fin L, 1 :=
          Finset.sum_le_sum fun i _ => (mem_restrictDegree _ _ 1).mp hAp_mem s hs i
      _ = L := by simp
  let P_raw : MvPolynomial (Fin (Q + c.size)) (ZMod p) :=
    gateTracePoly (ZMod p) c * clauseUnsatPoly c Ap
  have hP_deg : P_raw.totalDegree ≤ D_P := by
    have h1 := gateTracePoly_totalDegree_le (ZMod p) c
    have h2 := clauseUnsatPoly_totalDegree_le c hAp_mem
    exact (totalDegree_mul _ _).trans (by omega)
  obtain ⟨B_raw, hB_deg, hP_eq⟩ := boolean_cube_nullstellensatz P_raw hAp_zero
  -- Cast between `Fin (Q + c.size)` and `Fin N` using `hc_size`.
  let eN : Fin (Q + c.size) ≃ Fin N := Fin.castOrderIso hc_size |>.toEquiv
  let Bpoly : Fin N → MvPolynomial (Fin N) (ZMod p) :=
    fun i => rename eN (B_raw (eN.symm i))
  have hBpoly_deg (i : Fin N) : (Bpoly i).totalDegree ≤ D_P :=
    (totalDegree_rename_le eN _).trans ((hB_deg _).trans hP_deg)
  let Qpoly : MvPolynomial (Fin (N + 1)) (ZMod p) :=
    ∑ i : Fin N, rename Fin.castSucc (Bpoly i) * X (Fin.last N) ^ i.val
  have hQpoly_deg : Qpoly.totalDegree ≤ D_Q := by
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
    refine (totalDegree_mul _ _).trans ?_
    have h1 : (rename Fin.castSucc (Bpoly i)).totalDegree ≤ D_P :=
      (totalDegree_rename_le _ _).trans (hBpoly_deg i)
    have h2 : ((X (Fin.last N) : MvPolynomial (Fin (N + 1)) (ZMod p)) ^ i.val).totalDegree ≤ N := by
      rw [totalDegree_X_pow]; exact i.isLt.le
    omega
  -- Helper to pad a packed residue list to exact length `W_pad`.
  let padSym (xs : List ℕ) (hlen : xs.length ≤ D_Q + 1) : List Bool :=
    packNatList p b xs ++ List.replicate (W_pad - (packNatList p b xs).length) false
  have hpad_len (xs : List ℕ) (hlen : xs.length ≤ D_Q + 1) : (padSym xs hlen).length = W_pad := by
    have hpl : (packNatList p b xs).length ≤ W_pad := by
      rw [length_packNatList hp_pos hb]
      exact (Nat.mul_le_mul_right b hlen).trans hW
    simp [padSym, hpl]
  -- Define the four canonical tables as functions on `List ℕ` of the matching lengths.
  let symA (x : List ℕ) : List Bool :=
    let xv : Fin L → ZMod p := fun i => (x.getD i.val 0 : ZMod p)
    padSym [(MvPolynomial.eval xv Ap).val] (by simp)
  let symGA (uv : List ℕ) : List Bool :=
    let u : Fin L → ZMod p := fun i => (uv.getD i.val 0 : ZMod p)
    let v : Fin L → ZMod p := fun i => (uv.getD (L + i.val) 0 : ZMod p)
    let g := restrictAffineLine Ap u v
    padSym (List.ofFn fun j : Fin (L + 1) => (g.coeff j.val).val) (by simp [D_Q, D_P]; omega)
  let symB (z : List ℕ) : List Bool :=
    let zv : Fin N → ZMod p := fun i => (z.getD i.val 0 : ZMod p)
    padSym (List.ofFn fun i : Fin N => (MvPolynomial.eval zv (Bpoly i)).val) (by simp [D_Q]; omega)
  let symGQ (uv : List ℕ) : List Bool :=
    let u : Fin (N + 1) → ZMod p := fun i => (uv.getD i.val 0 : ZMod p)
    let v : Fin (N + 1) → ZMod p := fun i => (uv.getD (N + 1 + i.val) 0 : ZMod p)
    let g := restrictAffineLine Qpoly u v
    padSym (List.ofFn fun j : Fin (D_Q + 1) => (g.coeff j.val).val) (by rw [List.length_ofFn])
  -- Assemble the single oracle `pf : ℕ → List Bool` by inverting `encTableAddr`.
  let pf : ℕ → List Bool := fun addr =>
    if h0 : ∃ xs, (∀ x ∈ xs, x < p) ∧ encTableAddr 0 p b xs = addr then
      symA (Classical.choose h0)
    else if h1 : ∃ xs, (∀ x ∈ xs, x < p) ∧ encTableAddr 1 p b xs = addr then
      symGA (Classical.choose h1)
    else if h2 : ∃ xs, (∀ x ∈ xs, x < p) ∧ encTableAddr 2 p b xs = addr then
      symB (Classical.choose h2)
    else if h3 : ∃ xs, (∀ x ∈ xs, x < p) ∧ encTableAddr 3 p b xs = addr then
      symGQ (Classical.choose h3)
    else List.replicate W_pad false
  have hpf_len (addr : ℕ) : (pf addr).length = W_pad := by
    dsimp only [pf, symA, symGA, symB, symGQ]
    split_ifs
    · exact hpad_len _ (by simp)
    · exact hpad_len _ (by simp [D_Q, D_P]; omega)
    · exact hpad_len _ (by simp [D_Q]; omega)
    · exact hpad_len _ (by rw [List.length_ofFn])
    · simp
  have hpf0 (xs : List ℕ) (hxs : ∀ x ∈ xs, x < p) :
      pf (encTableAddr 0 p b xs) = symA xs := by
    have h0 : ∃ ys, (∀ y ∈ ys, y < p) ∧ encTableAddr 0 p b ys = encTableAddr 0 p b xs :=
      ⟨xs, hxs, rfl⟩
    simp only [pf, h0, ↓reduceDIte]
    have hspec := Classical.choose_spec h0
    have heq := (encTableAddr_injective hp_pos hb (by omega) (by omega) hspec.1 hxs hspec.2).2
    rw [heq]
  have hpf1 (xs : List ℕ) (hxs : ∀ x ∈ xs, x < p) :
      pf (encTableAddr 1 p b xs) = symGA xs := by
    have h0 : ¬ ∃ ys, (∀ y ∈ ys, y < p) ∧ encTableAddr 0 p b ys = encTableAddr 1 p b xs := by
      rintro ⟨ys, hys, heq⟩
      have := (encTableAddr_injective hp_pos hb (by omega) (by omega) hys hxs heq).1
      omega
    have h1 : ∃ ys, (∀ y ∈ ys, y < p) ∧ encTableAddr 1 p b ys = encTableAddr 1 p b xs :=
      ⟨xs, hxs, rfl⟩
    simp only [pf, h0, h1, ↓reduceDIte]
    have hspec := Classical.choose_spec h1
    have heq := (encTableAddr_injective hp_pos hb (by omega) (by omega) hspec.1 hxs hspec.2).2
    rw [heq]
  have hpf2 (xs : List ℕ) (hxs : ∀ x ∈ xs, x < p) :
      pf (encTableAddr 2 p b xs) = symB xs := by
    have h0 : ¬ ∃ ys, (∀ y ∈ ys, y < p) ∧ encTableAddr 0 p b ys = encTableAddr 2 p b xs := by
      rintro ⟨ys, hys, heq⟩
      have := (encTableAddr_injective hp_pos hb (by omega) (by omega) hys hxs heq).1; omega
    have h1 : ¬ ∃ ys, (∀ y ∈ ys, y < p) ∧ encTableAddr 1 p b ys = encTableAddr 2 p b xs := by
      rintro ⟨ys, hys, heq⟩
      have := (encTableAddr_injective hp_pos hb (by omega) (by omega) hys hxs heq).1; omega
    have h2 : ∃ ys, (∀ y ∈ ys, y < p) ∧ encTableAddr 2 p b ys = encTableAddr 2 p b xs :=
      ⟨xs, hxs, rfl⟩
    simp only [pf, h0, h1, h2, ↓reduceDIte]
    have hspec := Classical.choose_spec h2
    have heq := (encTableAddr_injective hp_pos hb (by omega) (by omega) hspec.1 hxs hspec.2).2
    rw [heq]
  have hpf3 (xs : List ℕ) (hxs : ∀ x ∈ xs, x < p) :
      pf (encTableAddr 3 p b xs) = symGQ xs := by
    have h0 : ¬ ∃ ys, (∀ y ∈ ys, y < p) ∧ encTableAddr 0 p b ys = encTableAddr 3 p b xs := by
      rintro ⟨ys, hys, heq⟩
      have := (encTableAddr_injective hp_pos hb (by omega) (by omega) hys hxs heq).1; omega
    have h1 : ¬ ∃ ys, (∀ y ∈ ys, y < p) ∧ encTableAddr 1 p b ys = encTableAddr 3 p b xs := by
      rintro ⟨ys, hys, heq⟩
      have := (encTableAddr_injective hp_pos hb (by omega) (by omega) hys hxs heq).1; omega
    have h2 : ¬ ∃ ys, (∀ y ∈ ys, y < p) ∧ encTableAddr 2 p b ys = encTableAddr 3 p b xs := by
      rintro ⟨ys, hys, heq⟩
      have := (encTableAddr_injective hp_pos hb (by omega) (by omega) hys hxs heq).1; omega
    have h3 : ∃ ys, (∀ y ∈ ys, y < p) ∧ encTableAddr 3 p b ys = encTableAddr 3 p b xs :=
      ⟨xs, hxs, rfl⟩
    simp only [pf, h0, h1, h2, h3, ↓reduceDIte]
    have hspec := Classical.choose_spec h3
    have heq := (encTableAddr_injective hp_pos hb (by omega) (by omega) hspec.1 hxs hspec.2).2
    rw [heq]
  -- Unpacking lemmas for the four canonical symbol encoders.
  have hunpack_pad (k : ℕ) (xs : List ℕ) (hk : xs.length = k) (hxs : ∀ x ∈ xs, x < p)
      (hlen : xs.length ≤ D_Q + 1) :
      unpackNatList p b k (padSym xs hlen) = xs := by
    subst hk
    exact unpackNatList_packNatList_append hp_pos hb xs hxs _
  have hhorner_restrict {m d : ℕ} (P : MvPolynomial (Fin m) (ZMod p)) (hPd : P.totalDegree ≤ d)
      (u v : Fin m → ZMod p) (t : ℕ) :
      hornerMod p t (List.ofFn fun j : Fin (d + 1) =>
        ((restrictAffineLine P u v).coeff j.val).val) =
      (MvPolynomial.eval (u + (t : ZMod p) • v) P).val := by
    have hlhs_lt : hornerMod p t (List.ofFn fun j : Fin (d + 1) =>
        ((restrictAffineLine P u v).coeff j.val).val) < p := hornerMod_lt hp_pos _
    have hrhs_lt : (MvPolynomial.eval (u + (t : ZMod p) • v) P).val < p := ZMod.val_lt _
    have hcast : ((hornerMod p t (List.ofFn fun j : Fin (d + 1) =>
        ((restrictAffineLine P u v).coeff j.val).val) : ℕ) : ZMod p) =
        (((MvPolynomial.eval (u + (t : ZMod p) • v) P).val : ℕ) : ZMod p) := by
      rw [natCast_hornerMod hp_pos, ZMod.natCast_zmod_val,
        ← eval_restrictAffineLine P u v (t : ZMod p)]
      set g := restrictAffineLine P u v
      have hgd : g.natDegree ≤ d := (natDegree_restrictAffineLine_le P u v).trans hPd
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hgd), ← Fin.sum_univ_eq_sum_range]
      refine Fintype.sum_equiv (finCongr List.length_ofFn) _ _ fun j => ?_
      simp only [finCongr_apply, Fin.val_cast, Fin.getElem_fin, List.getElem_ofFn,
        ZMod.natCast_zmod_val]
    have hval := congrArg ZMod.val hcast
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlhs_lt,
      Nat.mod_eq_of_lt hrhs_lt] at hval
    exact hval
  refine ⟨pf, hpf_len, fun ρ _ => ?_⟩
  unfold outerVerdictCfg outerQueriesCfg
  set s0 := ρ.getD 0 false
  set s1 := ρ.getD 1 false
  set xs := unpackNatList p κ cfg.M_elem (ρ.drop 2)
  have hxs_len : xs.length = cfg.M_elem := length_unpackNatList _ _ _ _
  have hxs_lt : ∀ x ∈ xs, x < p := fun x hx => mem_unpackNatList_lt hp_pos _ hx
  by_cases h00 : (!s0 && !s1) = true
  · simp only [h00, ↓reduceIte, List.map_cons, List.map_nil, List.getD_cons_zero,
    List.getD_cons_succ]
    set u := xs.take L
    set v := (xs.drop L).take L
    set t := xs.getD (2 * L) 0
    split_ifs with hv0
    · rfl
    · have hu_len : u.length = L := by simp [u, hxs_len, cfg]; omega
      have hv_len : v.length = L := by simp [v, hxs_len, cfg]; omega
      have hu_lt : ∀ x ∈ u, x < p := fun x hx => hxs_lt x (List.mem_of_mem_take hx)
      have hv_lt : ∀ x ∈ v, x < p := fun x hx =>
        hxs_lt x (List.mem_of_mem_drop (List.mem_of_mem_take hx))
      have huv_lt : ∀ x ∈ u ++ v, x < p := fun x hx =>
        (List.mem_append.mp hx).elim (hu_lt x) (hv_lt x)
      have hvec_lt : ∀ x ∈ vecAddSmulMod p t u v, x < p :=
        fun x hx => mem_vecAddSmulMod_lt hp_pos _ _ hx
      rw [hpf0 _ hvec_lt, hpf1 _ huv_lt]
      dsimp only [symA, symGA]
      have h1 : unpackNatList p b 1 (padSym [(MvPolynomial.eval
          (fun i : Fin L => ((vecAddSmulMod p t u v).getD i.val 0 : ZMod p)) Ap).val] (by simp)) =
          [(MvPolynomial.eval
            (fun i : Fin L => ((vecAddSmulMod p t u v).getD i.val 0 : ZMod p)) Ap).val] :=
        hunpack_pad 1 _ rfl (by simp [ZMod.val_lt]) (by simp)
      have h2 : unpackNatList p b (L + 1) (padSym
          (List.ofFn fun j : Fin (L + 1) =>
            ((restrictAffineLine Ap (fun i : Fin L => ((u ++ v).getD i.val 0 : ZMod p))
              (fun i : Fin L => ((u ++ v).getD (L + i.val) 0 : ZMod p))).coeff j.val).val)
          (by simp [D_Q, D_P]; omega)) =
          List.ofFn fun j : Fin (L + 1) =>
            ((restrictAffineLine Ap (fun i : Fin L => ((u ++ v).getD i.val 0 : ZMod p))
              (fun i : Fin L => ((u ++ v).getD (L + i.val) 0 : ZMod p))).coeff j.val).val :=
        hunpack_pad (L + 1) _ List.length_ofFn
          (by intro x hx; simp only [List.mem_ofFn] at hx; obtain ⟨j, rfl⟩ := hx
              exact ZMod.val_lt _)
          (by simp [D_Q, D_P]; omega)
      rw [h1, h2, List.getD_cons_zero, hhorner_restrict Ap hAp_deg]
      rw [beq_iff_eq]
      congr 1
      refine congrArg (fun z => MvPolynomial.eval z Ap) (funext fun i => ?_)
      have hil : i.val < (vecAddSmulMod p t u v).length := by
        rw [length_vecAddSmulMod, hu_len, hv_len, min_self]; exact i.isLt
      rw [List.getD_eq_getElem _ _ hil]
      simp only [vecAddSmulMod_eq, List.getElem_map, List.getElem_zip,
        hp_pos.ne', ↓reduceIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ZMod.natCast_mod,
        Nat.cast_add, Nat.cast_mul]
      have hget_u : (u ++ v).getD i.val 0 = u[i.val]'(by omega) := by
        rw [List.getD_eq_getElem _ _ (by simp [hu_len]; omega),
          List.getElem_append_left (by omega)]
      have hget_v : (u ++ v).getD (L + i.val) 0 = v[i.val]'(by omega) := by
        rw [List.getD_eq_getElem _ _ (by simp [hu_len, hv_len]),
          List.getElem_append_right (by omega)]
        simp [hu_len]
      rw [hget_u, hget_v]
  · by_cases h01 : (!s0 && s1) = true
    · simp only [h00, h01, ↓reduceIte, Bool.false_eq_true, List.map_cons, List.map_nil,
        List.getD_cons_zero, List.getD_cons_succ]
      set u := xs.take (N + 1)
      set v := (xs.drop (N + 1)).take (N + 1)
      set s := xs.getD (2 * (N + 1)) 0
      split_ifs with hv0
      · rfl
      · have hu_len : u.length = N + 1 := by simp [u, hxs_len, cfg]; omega
        have hv_len : v.length = N + 1 := by simp [v, hxs_len, cfg]; omega
        have hu_lt : ∀ x ∈ u, x < p := fun x hx => hxs_lt x (List.mem_of_mem_take hx)
        have hv_lt : ∀ x ∈ v, x < p := fun x hx =>
          hxs_lt x (List.mem_of_mem_drop (List.mem_of_mem_take hx))
        have huv_lt : ∀ x ∈ u ++ v, x < p := fun x hx =>
          (List.mem_append.mp hx).elim (hu_lt x) (hv_lt x)
        set zt := vecAddSmulMod p s u v
        have hzt_len : zt.length = N + 1 := by simp [zt, length_vecAddSmulMod, hu_len, hv_len]
        have hzt_lt : ∀ x ∈ zt, x < p := fun x hx => mem_vecAddSmulMod_lt hp_pos _ _ hx
        have hz'_lt : ∀ x ∈ zt.take N, x < p := fun x hx => hzt_lt x (List.mem_of_mem_take hx)
        rw [hpf2 _ hz'_lt, hpf3 _ huv_lt]
        dsimp only [symB, symGQ]
        have h1 : unpackNatList p b N (padSym
            (List.ofFn fun i : Fin N =>
              (MvPolynomial.eval (fun j : Fin N => ((zt.take N).getD j.val 0 : ZMod p))
                (Bpoly i)).val) (by simp [D_Q]; omega)) =
            List.ofFn fun i : Fin N =>
              (MvPolynomial.eval (fun j : Fin N => ((zt.take N).getD j.val 0 : ZMod p))
                (Bpoly i)).val :=
          hunpack_pad N _ (by simp)
            (by intro x hx; simp only [List.mem_ofFn] at hx; obtain ⟨j, rfl⟩ := hx
                exact ZMod.val_lt _)
            (by simp [D_Q]; omega)
        have h2 : unpackNatList p b (D_Q + 1) (padSym
            (List.ofFn fun j : Fin (D_Q + 1) =>
              ((restrictAffineLine Qpoly (fun i : Fin (N + 1) => ((u ++ v).getD i.val 0 : ZMod p))
                (fun i : Fin (N + 1) => ((u ++ v).getD (N + 1 + i.val) 0 : ZMod p))).coeff
                  j.val).val) (by rw [List.length_ofFn])) =
            List.ofFn fun j : Fin (D_Q + 1) =>
              ((restrictAffineLine Qpoly (fun i : Fin (N + 1) => ((u ++ v).getD i.val 0 : ZMod p))
                (fun i : Fin (N + 1) => ((u ++ v).getD (N + 1 + i.val) 0 : ZMod p))).coeff
                  j.val).val :=
          hunpack_pad (D_Q + 1) _ List.length_ofFn
            (by intro x hx; simp only [List.mem_ofFn] at hx; obtain ⟨j, rfl⟩ := hx
                exact ZMod.val_lt _)
            (by rw [List.length_ofFn])
        rw [h1, h2, hhorner_restrict Qpoly hQpoly_deg, beq_iff_eq]
        have hlhs_lt : hornerMod p (zt.getD N 0)
            (List.ofFn fun i : Fin N =>
              (MvPolynomial.eval (fun j : Fin N => ((zt.take N).getD j.val 0 : ZMod p))
                (Bpoly i)).val) < p := hornerMod_lt hp_pos _
        have hrhs_lt : (MvPolynomial.eval
            ((fun i : Fin (N + 1) => ((u ++ v).getD i.val 0 : ZMod p)) +
              (s : ZMod p) • fun i : Fin (N + 1) => ((u ++ v).getD (N + 1 + i.val) 0 : ZMod p))
            Qpoly).val < p := ZMod.val_lt _
        have hcast : ((hornerMod p (zt.getD N 0)
            (List.ofFn fun i : Fin N =>
              (MvPolynomial.eval (fun j : Fin N => ((zt.take N).getD j.val 0 : ZMod p))
                (Bpoly i)).val) : ℕ) : ZMod p) =
            (((MvPolynomial.eval
              ((fun i : Fin (N + 1) => ((u ++ v).getD i.val 0 : ZMod p)) +
                (s : ZMod p) • fun i : Fin (N + 1) => ((u ++ v).getD (N + 1 + i.val) 0 : ZMod p))
              Qpoly).val : ℕ) : ZMod p) := by
          rw [natCast_hornerMod hp_pos, ZMod.natCast_zmod_val]
          have hpt_eq :
              (fun i : Fin (N + 1) => ((u ++ v).getD i.val 0 : ZMod p)) +
                (s : ZMod p) • (fun i : Fin (N + 1) => ((u ++ v).getD (N + 1 + i.val) 0 : ZMod p)) =
              Fin.snoc (fun j : Fin N => ((zt.take N).getD j.val 0 : ZMod p))
                ((zt.getD N 0 : ZMod p)) := by
            have hzt_i (i : Fin (N + 1)) : ((zt.getD i.val 0 : ℕ) : ZMod p) =
                ((u ++ v).getD i.val 0 : ZMod p) +
                  (s : ZMod p) * ((u ++ v).getD (N + 1 + i.val) 0 : ZMod p) := by
              rw [List.getD_eq_getElem _ _ (by omega : i.val < zt.length)]
              simp only [zt, vecAddSmulMod_eq, List.getElem_map, List.getElem_zip, hp_pos.ne',
                ↓reduceIte, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul]
              have hgu : (u ++ v).getD i.val 0 = u[i.val]'(by omega) := by
                rw [List.getD_eq_getElem _ _ (by simp [hu_len]; omega),
                  List.getElem_append_left (by omega)]
              have hgv : (u ++ v).getD (N + 1 + i.val) 0 = v[i.val]'(by omega) := by
                rw [List.getD_eq_getElem _ _ (by simp [hu_len, hv_len]; omega),
                  List.getElem_append_right (by omega)]
                simp [hu_len]
              rw [hgu, hgv]
            funext i
            refine Fin.lastCases ?_ (fun j => ?_) i
            · simp only [Fin.snoc_last, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
              exact (hzt_i (Fin.last N)).symm
            · simp only [Fin.snoc_castSucc, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
              rw [← hzt_i j.castSucc]
              congr 1
              rw [List.getD_eq_getElem zt 0 (by omega),
                List.getD_eq_getElem (zt.take N) 0 (by simp [hzt_len]), List.getElem_take]
              rfl
          rw [hpt_eq, map_sum]
          simp only [map_mul, map_pow, eval_rename, eval_X, Fin.snoc_last]
          refine Fintype.sum_equiv (finCongr List.length_ofFn) _ _ fun i => ?_
          simp only [finCongr_apply, Fin.val_cast, Fin.getElem_fin, List.getElem_ofFn,
            ZMod.natCast_zmod_val]
          congr 1
          refine congrArg (fun z => MvPolynomial.eval z (Bpoly _)) (funext fun j => ?_)
          simp
        have hval := congrArg ZMod.val hcast
        rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlhs_lt,
          Nat.mod_eq_of_lt hrhs_lt] at hval
        exact hval
    · -- Sub-test 2/3: arithmetization + 3 self-corrections
      simp only [h00, h01, ↓reduceIte, Bool.false_eq_true, List.map_cons, List.map_nil,
        List.getD_cons_zero, List.getD_cons_succ]
      set z := xs.take N
      set v0 := (xs.drop N).take L
      set v1 := (xs.drop (N + L)).take L
      set v2 := (xs.drop (N + 2 * L)).take L
      set t0 := xs.getD (N + 3 * L) 0
      set t1 := xs.getD (N + 3 * L + 1) 0
      set t2 := xs.getD (N + 3 * L + 2) 0
      split_ifs with hdeg
      · rfl
      · have hz_len : z.length = N := by simp [z, hxs_len, cfg]; omega
        have hz_lt : ∀ x ∈ z, x < p := fun x hx => hxs_lt x (List.mem_of_mem_take hx)
        have hv_lt (k0 : ℕ) : ∀ x ∈ (xs.drop k0).take L, x < p :=
          fun x hx => hxs_lt x (List.mem_of_mem_drop (List.mem_of_mem_take hx))
        have hu_lt (r : ℕ) : ∀ x ∈ addrVecOf cfg z r, x < p := by
          intro x hx
          simp only [addrVecOf, List.mem_map, List.mem_range] at hx
          obtain ⟨i, _, rfl⟩ := hx
          by_cases hlt : cfg.code.2.getD (r * (L + 1) + i) 0 < z.length
          · rw [List.getD_eq_getElem _ _ hlt]; exact hz_lt _ (List.getElem_mem hlt)
          · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)]; exact hp_pos
        have hu_len (r : ℕ) : (addrVecOf cfg z r).length = L := by simp [addrVecOf, cfg]
        have hv0_len : v0.length = L := by simp [v0, hxs_len, cfg]; omega
        have hv1_len : v1.length = L := by simp [v1, hxs_len, cfg]; omega
        have hv2_len : v2.length = L := by simp [v2, hxs_len, cfg]; omega
        have hsc (r : ℕ) (vr : List ℕ) (hvr_len : vr.length = L) (hvr_lt : ∀ x ∈ vr, x < p)
            (tr : ℕ) :
            let ur := addrVecOf cfg z r
            let cr := unpackNatList p b (L + 1) (pf (encTableAddr 1 p b (ur ++ vr)))
            let ar := (unpackNatList p b 1
              (pf (encTableAddr 0 p b (vecAddSmulMod p tr ur vr)))).getD 0 0
            hornerMod p tr cr = ar ∧
            cr.getD 0 0 = (MvPolynomial.eval
              (fun i : Fin L => (ur.getD i.val 0 : ZMod p)) Ap).val := by
          intro ur cr ar
          have hur_len : ur.length = L := hu_len r
          have huv_lt : ∀ x ∈ ur ++ vr, x < p := fun x hx =>
            (List.mem_append.mp hx).elim (hu_lt r x) (hvr_lt x)
          have hvec_lt : ∀ x ∈ vecAddSmulMod p tr ur vr, x < p :=
            fun x hx => mem_vecAddSmulMod_lt hp_pos _ _ hx
          have hcr_eq : cr = List.ofFn fun j : Fin (L + 1) =>
              ((restrictAffineLine Ap (fun i : Fin L => ((ur ++ vr).getD i.val 0 : ZMod p))
                (fun i : Fin L => ((ur ++ vr).getD (L + i.val) 0 : ZMod p))).coeff j.val).val := by
            simp only [cr, hpf1 _ huv_lt, symGA]
            exact hunpack_pad (L + 1) _ List.length_ofFn
              (by intro x hx; simp only [List.mem_ofFn] at hx; obtain ⟨j, rfl⟩ := hx
                  exact ZMod.val_lt _)
              (by simp [D_Q, D_P]; omega)
          have har_eq : ar = (MvPolynomial.eval
              (fun i : Fin L => ((vecAddSmulMod p tr ur vr).getD i.val 0 : ZMod p)) Ap).val := by
            simp only [ar, hpf0 _ hvec_lt, symA]
            have h1 := hunpack_pad 1 [(MvPolynomial.eval
              (fun i : Fin L => ((vecAddSmulMod p tr ur vr).getD i.val 0 : ZMod p)) Ap).val]
              rfl (by simp [ZMod.val_lt]) (by simp)
            rw [h1]; rfl
          constructor
          · rw [hcr_eq, har_eq, hhorner_restrict Ap hAp_deg]
            congr 1
            refine congrArg (fun x => MvPolynomial.eval x Ap) (funext fun i => ?_)
            have hil : i.val < (vecAddSmulMod p tr ur vr).length := by
              rw [length_vecAddSmulMod, hur_len, hvr_len, min_self]; exact i.isLt
            rw [List.getD_eq_getElem _ _ hil]
            simp only [vecAddSmulMod_eq, List.getElem_map, List.getElem_zip, hp_pos.ne', ↓reduceIte,
              Pi.add_apply, Pi.smul_apply, smul_eq_mul, ZMod.natCast_mod, Nat.cast_add,
              Nat.cast_mul]
            have hgu : (ur ++ vr).getD i.val 0 = ur[i.val]'(by omega) := by
              rw [List.getD_eq_getElem _ _ (by simp [hur_len]; omega),
                List.getElem_append_left (by omega)]
            have hgv : (ur ++ vr).getD (L + i.val) 0 = vr[i.val]'(by omega) := by
              rw [List.getD_eq_getElem _ _ (by simp [hur_len, hvr_len]),
                List.getElem_append_right (by omega)]
              simp [hur_len]
            rw [hgu, hgv]
          · rw [hcr_eq, List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn,
              Polynomial.coeff_zero_eq_eval_zero, eval_restrictAffineLine, zero_smul, add_zero]
            congr 1
            refine congrArg (fun x => MvPolynomial.eval x Ap) (funext fun i => ?_)
            have hgu : (ur ++ vr).getD i.val 0 = ur.getD i.val 0 := by
              rw [List.getD_eq_getElem _ _ (by simp [hur_len]; omega),
                List.getD_eq_getElem _ _ (by omega),
                List.getElem_append_left (by omega)]
            rw [hgu]
        obtain ⟨hsc0, hlit0⟩ := hsc 0 v0 hv0_len (hv_lt _) t0
        obtain ⟨hsc1, hlit1⟩ := hsc 1 v1 hv1_len (hv_lt _) t1
        obtain ⟨hsc2, hlit2⟩ := hsc 2 v2 hv2_len (hv_lt _) t2
        simp only [Bool.and_eq_true, beq_iff_eq]
        refine ⟨⟨⟨hsc0, hsc1⟩, hsc2⟩, ?_⟩
        -- Both `lhs` and `rhs` are `< p`, so compare them in `ZMod p`!
        have hlhs_lt : mulMod p (evalGateTraceMod p Q z cfg.code.1)
            (evalClauseUnsatMod p z (signWiresOf cfg)
              [(unpackNatList p b (L + 1) (pf (encTableAddr 1 p b (addrVecOf cfg z 0 ++ v0)))).getD
                0 0,
               (unpackNatList p b (L + 1) (pf (encTableAddr 1 p b (addrVecOf cfg z 1 ++ v1)))).getD
                0 0,
               (unpackNatList p b (L + 1) (pf (encTableAddr 1 p b (addrVecOf cfg z 2 ++ v2)))).getD
                0 0]) < p := by
          unfold mulMod; simp [hp_pos.ne', Nat.mod_lt _ hp_pos]
        have hrhs_lt : vanishingSumMod p z
            (unpackNatList p b N (pf (encTableAddr 2 p b z))) < p :=
          vanishingSumMod_lt hp_pos _ _
        have hcast : ((mulMod p (evalGateTraceMod p Q z cfg.code.1)
            (evalClauseUnsatMod p z (signWiresOf cfg)
              [(unpackNatList p b (L + 1) (pf (encTableAddr 1 p b (addrVecOf cfg z 0 ++ v0)))).getD
                0 0,
               (unpackNatList p b (L + 1) (pf (encTableAddr 1 p b (addrVecOf cfg z 1 ++ v1)))).getD
                0 0,
               (unpackNatList p b (L + 1) (pf (encTableAddr 1 p b (addrVecOf cfg z 2 ++ v2)))).getD
                0 0]) : ℕ) : ZMod p) =
            ((vanishingSumMod p z
              (unpackNatList p b N (pf (encTableAddr 2 p b z))) : ℕ) : ZMod p) := by
          let zFin : Fin (Q + c.size) → ℕ := fun i => z.getD i.val 0
          have hz_ofFn : List.ofFn zFin = z := List.ext_getElem (by simp [hz_len, hc_size])
            fun i _ hiz => by simp only [List.getElem_ofFn, zFin, List.getD_eq_getElem _ _ hiz]
          let zFinN : Fin N → ℕ := fun i => z.getD i.val 0
          have hzN_ofFn : List.ofFn zFinN = z := List.ext_getElem (by simp [hz_len])
            fun i _ hiz => by simp only [List.getElem_ofFn, zFinN, List.getD_eq_getElem _ _ hiz]
          have hb_eq : unpackNatList p b N (pf (encTableAddr 2 p b z)) =
              List.ofFn fun i : Fin N =>
                (MvPolynomial.eval (fun j : Fin N => (zFinN j : ZMod p)) (Bpoly i)).val := by
            simp only [hpf2 _ hz_lt, symB]
            exact hunpack_pad N _ List.length_ofFn
              (by intro x hx; simp only [List.mem_ofFn] at hx; obtain ⟨j, rfl⟩ := hx
                  exact ZMod.val_lt _)
              (by simp [D_Q]; omega)
          have hsign_eq : signWiresOf cfg =
              List.ofFn fun r : Fin 3 => (c.outputs (SuccinctVerifier.signWire L r)).toNat := by
            have hout (j : Fin (3 * (L + 1))) : cfg.code.2.getD j.val 0 = (c.outputs j).toNat := by
              have hcode2 : cfg.code.2 = List.ofFn fun k => (c.outputs k).toNat := rfl
              rw [hcode2, List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact j.isLt),
                List.getElem_ofFn]
            simp only [signWiresOf, List.ofFn_succ, List.ofFn_zero]
            have h0 := hout (SuccinctVerifier.signWire L 0)
            have h1 := hout (SuccinctVerifier.signWire L (Fin.succ 0))
            have h2 := hout (SuccinctVerifier.signWire L (Fin.succ (Fin.succ 0)))
            have hs0 : (SuccinctVerifier.signWire L 0).val = L := by
              simp [SuccinctVerifier.signWire]
            have hs1 : (SuccinctVerifier.signWire L (Fin.succ 0)).val = 2 * L + 1 := by
              simp [SuccinctVerifier.signWire]; omega
            have hs2 : (SuccinctVerifier.signWire L (Fin.succ (Fin.succ 0))).val = 3 * L + 2 := by
              simp [SuccinctVerifier.signWire]; omega
            rw [hs0] at h0; rw [hs1] at h1; rw [hs2] at h2
            rw [h0, h1, h2]
          let litFn : Fin 3 → ℕ := fun r =>
            (MvPolynomial.eval (fun i : Fin L =>
              (zFin ⟨(c.outputs (SuccinctVerifier.addressWire L r i)).toNat, Wire.toNat_lt _⟩ :
                ZMod p)) Ap).val
          have hlit_eq :
              [(unpackNatList p b (L + 1) (pf (encTableAddr 1 p b (addrVecOf cfg z 0 ++ v0)))).getD
                0 0,
               (unpackNatList p b (L + 1) (pf (encTableAddr 1 p b (addrVecOf cfg z 1 ++ v1)))).getD
                0 0,
               (unpackNatList p b (L + 1) (pf (encTableAddr 1 p b (addrVecOf cfg z 2 ++ v2)))).getD
                0 0] = List.ofFn litFn := by
            have haddr_eq (r : Fin 3) (i : Fin L) :
                (addrVecOf cfg z r.val).getD i.val 0 =
                  zFin ⟨(c.outputs (SuccinctVerifier.addressWire L r i)).toNat,
                    Wire.toNat_lt _⟩ := by
              have hcode2 : cfg.code.2 = List.ofFn fun k => (c.outputs k).toNat := rfl
              have hidx : r.val * (L + 1) + i.val < 3 * (L + 1) :=
                (SuccinctVerifier.addressWire L r i).isLt
              rw [addrVecOf, List.getD_eq_getElem _ _ (by simp [cfg]), List.getElem_map,
                List.getElem_range]
              dsimp only [zFin]
              congr 1
              rw [hcode2, List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact hidx),
                List.getElem_ofFn]
              rfl
            rw [hlit0, hlit1, hlit2]
            simp only [List.ofFn_succ, List.ofFn_zero, litFn]
            refine List.cons.injEq .. |>.mpr ⟨?_, List.cons.injEq .. |>.mpr ⟨?_,
              List.cons.injEq .. |>.mpr ⟨?_, rfl⟩⟩⟩
            · congr 1; exact congrArg (fun x => MvPolynomial.eval x Ap) (funext fun i => by
                simpa using congrArg ((↑) : ℕ → ZMod p) (haddr_eq 0 i))
            · congr 1; exact congrArg (fun x => MvPolynomial.eval x Ap) (funext fun i => by
                simpa using congrArg ((↑) : ℕ → ZMod p) (haddr_eq (Fin.succ 0) i))
            · congr 1; exact congrArg (fun x => MvPolynomial.eval x Ap) (funext fun i => by
                simpa using congrArg ((↑) : ℕ → ZMod p) (haddr_eq (Fin.succ (Fin.succ 0)) i))
          simp only [mulMod, hp_pos.ne', ↓reduceIte, ZMod.natCast_mod, Nat.cast_mul]
          rw [hlit_eq, hsign_eq, ← hz_ofFn, show cfg.code.1 = c.code.1 from rfl,
            natCast_evalGateTraceMod hp_pos c zFin,
            natCast_evalClauseUnsatMod hp_pos c Ap zFin litFn (fun r => by
              simp [litFn]),
            hz_ofFn, hb_eq, ← hzN_ofFn, natCast_vanishingSumMod hp_pos]
          have hP_eval := congrArg (MvPolynomial.eval fun i : Fin (Q + c.size) => (zFin i : ZMod p))
            hP_eq
          simp only [P_raw, map_mul, map_sum, map_sub, map_pow, eval_X] at hP_eval
          rw [hP_eval]
          refine Fintype.sum_equiv eN _ _ fun i => ?_
          simp only [ZMod.natCast_zmod_val, Bpoly, eval_rename]
          have hzi : (zFin i : ZMod p) = (zFinN (eN i) : ZMod p) := rfl
          rw [hzi, eN.symm_apply_apply]
          rfl
        have hval := congrArg ZMod.val hcast
        rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlhs_lt,
          Nat.mod_eq_of_lt hrhs_lt] at hval
        exact hval


end Papers.arxiv_2403_02543
