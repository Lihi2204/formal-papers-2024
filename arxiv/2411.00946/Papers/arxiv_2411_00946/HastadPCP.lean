module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harry Buhrman, François Le Gall, Jordi
   Weggemans, "Classical versus quantum queries in quantum PCPs with classical proofs",
   arXiv:2411.00946, https://arxiv.org/abs/2411.00946. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_00946.ComplexityClasses
public import CslibFrontier.Computability.Complexity.Classes.PCP.Robustness

import Papers.arxiv_2411_00946.CircuitCombinators
import CslibFrontier.Computability.PCP.Approximation.Hastad.Hardness
import CslibFrontier.Computability.PolyTime.CSP.ToCNF
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListLookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Basic
import CslibFrontier.Foundations.Data.BitString.Enumeration
import CslibFrontier.Logics.Propositional.CSP.UnsatVal
import CslibFrontier.Logics.Propositional.CSP.Boolean
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Håstad's 3-Query PCP Verifier (`lem:hastad_PCP`)

This module derives Håstad's 3-query PCP theorem (`lem:hastad_PCP`, `main.tex:748`) directly from
`Cslib.Complexity.GapExactThreeLin_npHard` under standard Lean axioms, producing both a classical
`Cslib.Complexity.PCPVerifier` (for any encoded type `enc : α ↪ List Bool`, with fixed logarithmic
coin length `c_r * (Nat.log 2 ((enc a).length + 1) + 1)` and polynomial proof length) and a
non-adaptive 3-query oracle-free `QCPCP` verifier using uniform random bits (`rem:unif_PCP`).

## Main results

* `Papers.arxiv_2411_00946.lem_hastad_PCP_encoded`: Håstad's 3-query PCP for any `D ∈ NP enc`
  over any encoded type `enc : α ↪ List Bool`.
* `Papers.arxiv_2411_00946.lem_hastad_PCP`: specialization to `encBits` (`lem:hastad_PCP`,
  `main.tex:748`), yielding both a 3-query `PCPVerifier` and membership in
  `PCPWith (1 - δ) (1 / 2 + δ) (fun n => Nat.log 2 n + 1) (fun _ => 3) encBits`.
* `Papers.arxiv_2411_00946.nonAdaptiveQCPCP_of_pcpVerifier`: compiles any fixed-coin-length
  `PCPVerifier` into an oracle-free `NonAdaptiveQCPCPVerifier` using `ofUniformBits`.
* `Papers.arxiv_2411_00946.lem_hastad_PCP_QCPCP`: `PromiseProblem.ofSet D ∈ QCPCP 3 (1-δ) (1/2+δ)`
  for every `D ∈ NP encBits` and `δ > 0`.
-/

public section

namespace Papers.arxiv_2411_00946

open Cslib.Complexity Cslib.Logic.PL Cslib.BitString Turing.MultiTapeTM

/-! ### Variable Compression via First-Occurrence Indexing -/

/-- Compress variable identifiers in a Boolean CSP to indices `< F.vars.length` using `List.idxOf`
on `F.vars`. -/
private def relabelIdx (F : CSP Bool ℕ) : CSP Bool ℕ :=
  F.relabel F.vars.idxOf

private theorem length_relabelIdx (F : CSP Bool ℕ) : (relabelIdx F).length = F.length := by
  simp [relabelIdx, CSP.relabel]

private theorem scope_length_relabelIdx {F : CSP Bool ℕ} {k : ℕ}
    (hF : ∀ c ∈ F, c.scope.length = k) : ∀ c ∈ relabelIdx F, c.scope.length = k := by
  intro c hc
  obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
  simpa [Constraint.relabel] using hF c₀ hc₀

private theorem mem_scope_relabelIdx_lt {F : CSP Bool ℕ} {c : Constraint Bool ℕ}
    (hc : c ∈ relabelIdx F) {v : ℕ} (hv : v ∈ c.scope) : v < F.vars.length := by
  obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
  exact List.idxOf_lt_length_iff.mpr (List.mem_flatMap.mpr ⟨c₀, hc₀, hw⟩)

private theorem unsatVal_relabelIdx (sem : Bool → List Bool → Bool) (F : CSP Bool ℕ) :
    (relabelIdx F).unsatVal sem = F.unsatVal sem := by
  refine le_antisymm ?_ ?_
  · obtain ⟨σ, hσ⟩ := CSP.exists_countUnsat_div_eq_unsatVal sem F
    let τ : ℕ → Bool := fun j => σ (F.vars.getD j 0)
    have hcnt : (relabelIdx F).countP (fun c => !c.eval sem τ) =
        F.countP (fun c => !c.eval sem σ) := by
      rw [relabelIdx, CSP.relabel, List.countP_map]
      refine List.countP_congr fun c hc => ?_
      simp only [Function.comp_apply]
      have hmap : c.scope.map (τ ∘ F.vars.idxOf) = c.scope.map σ := by
        refine List.map_congr_left fun w hw => ?_
        have hwv : w ∈ F.vars := List.mem_flatMap.mpr ⟨c, hc, hw⟩
        have hidx : F.vars.idxOf w < F.vars.length := List.idxOf_lt_length_iff.mpr hwv
        simp only [Function.comp_apply, τ, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hidx, Option.getD_some, List.getElem_idxOf]
      simp [Constraint.eval, Constraint.relabel, List.map_map, hmap]
    calc (relabelIdx F).unsatVal sem
        ≤ ((relabelIdx F).countP (fun c => !c.eval sem τ) : ℝ) / (relabelIdx F).length :=
          CSP.unsatVal_le sem (relabelIdx F) τ
      _ = (F.countP (fun c => !c.eval sem σ) : ℝ) / F.length := by
          rw [hcnt, length_relabelIdx]
      _ = F.unsatVal sem := hσ
  · refine (CSP.le_unsatVal_iff sem (relabelIdx F)).mpr fun τ => ?_
    have hcnt : (relabelIdx F).countP (fun c => !c.eval sem τ) =
        F.countP (fun c => !c.eval sem (τ ∘ F.vars.idxOf)) := by
      rw [relabelIdx, CSP.relabel, List.countP_map]
      refine List.countP_congr fun c _ => ?_
      simp [Constraint.eval, Constraint.relabel, List.map_map, Function.comp_def]
    rw [hcnt, length_relabelIdx]
    exact CSP.unsatVal_le sem F (τ ∘ F.vars.idxOf)

/-- `relabelIdx` is polynomial-time computable on `encCSP encBool encNat`. -/
private theorem computableInPolyTime_relabelIdx :
    ComputableInPolyTime relabelIdx (encCSP encBool encNat) (encCSP encBool encNat) := by
  have hscope : ComputableInPolyTime (fun c : Constraint Bool ℕ => c.scope)
      (encConstraint encBool encNat) (encList encNat) :=
    encConstraint_scope_polyTime .id'
  have hvars : ComputableInPolyTime (fun F : CSP Bool ℕ => F.vars)
      (encCSP encBool encNat) (encList encNat) := by
    change ComputableInPolyTime (fun F : List (Constraint Bool ℕ) => F.flatMap fun c => c.scope)
      (encList (encConstraint encBool encNat)) (encList encNat)
    exact ComputableInPolyTime.flatMapWithInput .id'
      (hscope.comp (ComputableInPolyTime.snd (encList (encConstraint encBool encNat))
        (encConstraint encBool encNat)))
  have hF1 : ComputableInPolyTime (fun p : CSP Bool ℕ × Constraint Bool ℕ => p.1)
      (encPair (encCSP encBool encNat) (encConstraint encBool encNat)) (encCSP encBool encNat) :=
    ComputableInPolyTime.fst _ _
  have hc1 : ComputableInPolyTime (fun p : CSP Bool ℕ × Constraint Bool ℕ => p.2)
      (encPair (encCSP encBool encNat) (encConstraint encBool encNat))
      (encConstraint encBool encNat) :=
    ComputableInPolyTime.snd _ _
  have hrel : ComputableInPolyTime (fun p : CSP Bool ℕ × Constraint Bool ℕ => p.2.rel)
      (encPair (encCSP encBool encNat) (encConstraint encBool encNat)) encBool :=
    encConstraint_rel_polyTime hc1
  have hsc : ComputableInPolyTime (fun p : CSP Bool ℕ × Constraint Bool ℕ => p.2.scope)
      (encPair (encCSP encBool encNat) (encConstraint encBool encNat)) (encList encNat) :=
    encConstraint_scope_polyTime hc1
  have hvs : ComputableInPolyTime (fun p : CSP Bool ℕ × Constraint Bool ℕ => p.1.vars)
      (encPair (encCSP encBool encNat) (encConstraint encBool encNat)) (encList encNat) :=
    hvars.comp hF1
  have hmapIdx : ComputableInPolyTime
      (fun p : CSP Bool ℕ × Constraint Bool ℕ => p.2.scope.map p.1.vars.idxOf)
      (encPair (encCSP encBool encNat) (encConstraint encBool encNat)) (encList encNat) := by
    refine ComputableInPolyTime.mapWithInput hsc ?_
    have hvs' := hvs.comp
      (ComputableInPolyTime.fst
        (encPair (encCSP encBool encNat) (encConstraint encBool encNat)) encNat)
    have hw' := ComputableInPolyTime.snd
      (encPair (encCSP encBool encNat) (encConstraint encBool encNat)) encNat
    have hidx := ComputableInPolyTime.idxOfWithInput hvs' hw'
    exact ComputableInPolyTime.unary_to_binary.comp hidx
  have hstep : ComputableInPolyTime
      (fun p : CSP Bool ℕ × Constraint Bool ℕ => p.2.relabel p.1.vars.idxOf)
      (encPair (encCSP encBool encNat) (encConstraint encBool encNat))
      (encConstraint encBool encNat) :=
    encConstraint_mk_polyTime hrel hmapIdx
  change ComputableInPolyTime
    (fun F : CSP Bool ℕ => F.map fun c => c.relabel F.vars.idxOf)
    (encList (encConstraint encBool encNat)) (encList (encConstraint encBool encNat))
  exact ComputableInPolyTime.mapWithInput .id' hstep

/-! ### Logarithmic Coin Length & Mod-`m` Counting -/

/-- The binary bit-length of `n + 1` is exactly `Nat.log 2 (n + 1) + 1`. -/
theorem length_encNat_succ (n : ℕ) : (encNat (n + 1)).length = Nat.log 2 (n + 1) + 1 := by
  rw [encNat_apply]
  have hsz : (n + 1).bits.length = (n + 1).size := Nat.size_eq_bits_len (n + 1)
  rw [hsz]
  have hpos : 0 < (n + 1).size := Nat.size_pos.mpr (Nat.succ_pos n)
  have hlt : n + 1 < 2 ^ (n + 1).size := Nat.size_le.mp le_rfl
  have hle : 2 ^ ((n + 1).size - 1) ≤ n + 1 := by
    by_contra h
    have h1 := Nat.size_le.mpr (not_le.mp h)
    omega
  have hlog : Nat.log 2 (n + 1) = (n + 1).size - 1 :=
    Nat.log_eq_of_pow_le_of_lt_pow hle (by rwa [Nat.sub_add_cancel hpos])
  omega

/-- `fun n => Nat.log 2 (n + 1) + 1` is polynomial-time computable in unary. -/
theorem computableInPolyTime_log_succ_unary :
    ComputableInPolyTime (fun n : ℕ => Nat.log 2 (n + 1) + 1) encUnary encUnary := by
  have hsucc : ComputableInPolyTime (fun n : ℕ => n + 1) encUnary encUnary :=
    ComputableInPolyTime.unary_add' .id' (.const 1)
  have hbin : ComputableInPolyTime (fun n : ℕ => n + 1) encUnary encNat :=
    ComputableInPolyTime.unary_to_binary.comp hsucc
  have hraw : ComputableInPolyTime (fun n : ℕ => encNat (n + 1)) encUnary encBits :=
    (ComputableInPolyTime.of_eq (f := fun k : ℕ => encNat k) (encIn := encNat) (encOut := encBits)
      fun _ => rfl).comp hbin
  exact (ComputableInPolyTime.length_bits.comp hraw).of_enc_eq fun n =>
    congrArg encUnary (length_encNat_succ n).symm

/-- `Nat.log 2 (n + 1) + 1 ≤ 2 * (Nat.log 2 n + 1)` for all `n : ℕ`. -/
theorem log_succ_add_one_le (n : ℕ) : Nat.log 2 (n + 1) + 1 ≤ 2 * (Nat.log 2 n + 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have h1 : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self one_lt_two n
    have h2 : n + 1 < 2 ^ (Nat.log 2 n + 2) := by
      have : 2 ^ (Nat.log 2 n + 2) = 2 * 2 ^ (Nat.log 2 n + 1) := by ring
      omega
    have h3 : Nat.log 2 (n + 1) < Nat.log 2 n + 2 :=
      (Nat.log_lt_iff_lt_pow one_lt_two (Nat.succ_ne_zero n)).mpr h2
    omega

/-- Counting a predicate evaluated modulo `m > 0` over `0 .. R - 1`: every residue class appears
either `R / m` or `R / m + 1` times. -/
theorem countP_range_mod_bounds {m : ℕ} (hm : 0 < m) (P : ℕ → Bool) (R : ℕ) :
    (R / m) * (List.range m).countP P ≤ (List.range R).countP (fun u => P (u % m)) ∧
    (List.range R).countP (fun u => P (u % m)) ≤ (R / m + 1) * (List.range m).countP P := by
  have haux : ∀ q r, r < m →
      q * (List.range m).countP P ≤ (List.range (q * m + r)).countP (fun u => P (u % m)) ∧
      (List.range (q * m + r)).countP (fun u => P (u % m)) ≤ (q + 1) * (List.range m).countP P := by
    intro q
    induction q with
    | zero =>
      intro r hr
      simp only [Nat.zero_mul, zero_add, one_mul, zero_le, true_and]
      have hsub : (List.range r).countP (fun u => P (u % m)) = (List.range r).countP P :=
        List.countP_congr fun u hu => by
          rw [Nat.mod_eq_of_lt ((List.mem_range.mp hu).trans hr)]
      rw [hsub]
      have hsplit : List.range m = List.range r ++ (List.range (m - r)).map (r + ·) := by
        rw [← List.range_add, Nat.add_sub_cancel' hr.le]
      rw [hsplit, List.countP_append]
      omega
    | succ q ih =>
      intro r hr
      have hsplit : List.range ((q + 1) * m + r) =
          List.range m ++ (List.range (q * m + r)).map (m + ·) := by
        have heq : (q + 1) * m + r = m + (q * m + r) := by ring
        rw [heq, List.range_add]
      rw [hsplit, List.countP_append, List.countP_map]
      have h1 : (List.range m).countP (fun u => P (u % m)) = (List.range m).countP P :=
        List.countP_congr fun u hu => by rw [Nat.mod_eq_of_lt (List.mem_range.mp hu)]
      have h2 : (List.range (q * m + r)).countP ((fun u => P (u % m)) ∘ (m + ·)) =
          (List.range (q * m + r)).countP (fun u => P (u % m)) :=
        List.countP_congr fun u _ => by simp [Nat.add_mod_left]
      rw [h1, h2]
      obtain ⟨hlo, hhi⟩ := ih r hr
      constructor <;> nlinarith
  have hdiv : (R / m) * m + R % m = R := by
    rw [mul_comm]; exact Nat.div_add_mod R m
  have := haux (R / m) (R % m) (Nat.mod_lt R hm)
  rwa [hdiv] at this

/-- `binaryValue` is a bijection from `enumList k` onto `List.range (2 ^ k)`. -/
private theorem countP_enumList_binaryValue (k : ℕ) (f : ℕ → Bool) :
    (enumList k).countP (fun ρ => f (binaryValue ρ)) = (List.range (2 ^ k)).countP f := by
  have hnd : (enumList k).Nodup := by
    rw [enumList_eq_ofFn]
    refine List.nodup_ofFn.mpr fun i j hij => ?_
    exact (equivFin k).symm.injective (List.ofFn_injective hij)
  have hperm : ((enumList k).map binaryValue).Perm (List.range (2 ^ k)) := by
    refine (List.perm_ext_iff_of_nodup ?_ List.nodup_range).mpr fun a => ?_
    · refine hnd.map_on fun u hu v hv heq => ?_
      exact binaryValue_injective_of_length_eq
        ((mem_enumList.mp hu).trans (mem_enumList.mp hv).symm) heq
    · simp only [List.mem_map, mem_enumList, List.mem_range]
      constructor
      · rintro ⟨w, rfl, rfl⟩; exact binaryValue_lt_two_pow w
      · intro ha
        exact ⟨binaryWord k a, length_binaryWord ha, binaryValue_binaryWord k a⟩
  change (enumList k).countP (f ∘ binaryValue) = (List.range (2 ^ k)).countP f
  rw [← List.countP_map, hperm.countP_eq]

/-- Counting a predicate on `List.range F.length` agrees with `F.countP`. -/
private theorem countP_range_getD {α : Type*} (F : List α) (d : α) (P : α → Bool) :
    (List.range F.length).countP (fun i => P (F.getD i d)) = F.countP P := by
  have hmap : (List.range F.length).map (fun i => F.getD i d) = F := by
    apply List.ext_getElem (by simp)
    intro i hi₁ hi₂
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₂]
  conv_rhs => rw [← hmap]
  rw [List.countP_map]
  rfl

/-- `countP P` and `countP (!P)` sum to `F.length`. -/
private theorem countP_add_countP_not {α : Type*} (F : List α) (P : α → Bool) :
    F.countP P + F.countP (fun c => !P c) = F.length := by
  induction F with
  | nil => simp
  | cons a l ih =>
    simp only [List.countP_cons, List.length_cons]
    cases P a <;> simp <;> omega

/-! ### Compiling a Fixed-Coin-Length `PCPVerifier` to a `NonAdaptiveQCPCPVerifier` -/

/-- Compile any fixed-coin-length `PCPVerifier` (`V.coins x = rLen x.length`) with query bound `q`
into an oracle-free `NonAdaptiveQCPCPVerifier` whose sampler draws uniform random bits via
`UniformDualOracleCircuit.ofUniformBits`. -/
theorem nonAdaptiveQCPCP_of_pcpVerifier {p q rLen : ℕ → ℕ}
    (hrLen : ComputableInPolyTime rLen encUnary encUnary)
    (V : PCPVerifier (List Bool)) (hVpt : V.PolyTime encBits)
    (hcoins : ∀ x, V.coins x = rLen x.length)
    (hq : ∀ x ρ, ρ.length = rLen x.length → (V.queries (x, ρ)).length ≤ q x.length) :
    ∃ W : NonAdaptiveQCPCPVerifier p q,
      W.sampler.IsOracleFree ∧ W.verifier.IsOracleFree ∧
      W.sampler = UniformDualOracleCircuit.ofUniformBits rLen hrLen ∧
      ∀ O y x, W.acceptProb O y x = V.acceptProb x y := by
  let decIdx : List Bool × List Bool → List ℕ := fun p =>
    if p.2.length = rLen p.1.length then V.queries p else []
  have hdecIdx_pt : ComputableInPolyTime decIdx (encPair encBits encBits) (encList encNat) := by
    have hx : ComputableInPolyTime (fun p : List Bool × List Bool => p.1)
        (encPair encBits encBits) encBits := ComputableInPolyTime.fst _ _
    have hr : ComputableInPolyTime (fun p : List Bool × List Bool => p.2)
        (encPair encBits encBits) encBits := ComputableInPolyTime.snd _ _
    have hcond : ComputableInPolyTime
        (fun p : List Bool × List Bool => decide (p.2.length = rLen p.1.length))
        (encPair encBits encBits) encBool :=
      ComputableInPolyTime.unary_eq'
        (ComputableInPolyTime.length_bits.comp hr)
        (hrLen.comp (ComputableInPolyTime.length_bits.comp hx))
    exact (hcond.ite' hVpt.queries (.const [])).of_enc_eq fun p =>
      congrArg (encList encNat) (by simp [decIdx])
  have hdecIdx_len : ∀ x r, (decIdx (x, r)).length ≤ q x.length := by
    intro x r
    dsimp only [decIdx]
    split_ifs with h
    · exact hq x r h
    · simp
  let verFun : List Bool → Bool := fun w =>
    V.verdict ((Decoder.pair (Decoder.pair Decoder.bits Decoder.bits) Decoder.bits).decode w)
  have hverFun_pt : ComputableInPolyTime verFun encBits encBool :=
    hVpt.verdict.comp
      (Decoder.pair (Decoder.pair Decoder.bits Decoder.bits) Decoder.bits).computableInPolyTime
  obtain ⟨verCirc, hvo, hvp, hvout, hvacc⟩ :=
    UniformDualOracleCircuit.exists_ofPolyTimeBool hverFun_pt
  let W : NonAdaptiveQCPCPVerifier p q :=
    { sampler := UniformDualOracleCircuit.ofUniformBits rLen hrLen
      sampler_proofFree := UniformDualOracleCircuit.isProofFree_ofUniformBits rLen hrLen
      decodeIndices := decIdx
      computableInPolyTime_decodeIndices := hdecIdx_pt
      indices_length_le := hdecIdx_len
      verifier := verCirc
      verifier_proofFree := hvp
      verifier_outLen_pos := fun n => by rw [(hvout n).2]; exact Nat.one_pos }
  refine ⟨W, UniformDualOracleCircuit.isOracleFree_ofUniformBits rLen hrLen, hvo, rfl,
    fun O y x => ?_⟩
  rw [NonAdaptiveQCPCPVerifier.acceptProb_eq_tsum]
  have hterm (ρ : List Bool) :
      (W.sampler.outputDist O [] x ρ).toReal *
        W.verifier.acceptProb O []
          (encPair (encPair encBits encBits) encBits
            ((x, ρ), (W.decodeIndices (x, ρ)).map fun i => y.getD i false)) =
      if ρ.length = rLen x.length then
        ((2 : ℝ) ^ rLen x.length)⁻¹ * (if V.accepts x y ρ then 1 else 0)
      else 0 := by
    dsimp only [W]
    rw [UniformDualOracleCircuit.outputDist_ofUniformBits, hvacc]
    by_cases hlen : ρ.length = rLen x.length
    · rw [ite_eq_left hlen, ite_eq_left hlen]
      have hpow : (((2 : ENNReal) ^ rLen x.length)⁻¹).toReal = ((2 : ℝ) ^ rLen x.length)⁻¹ := by
        rw [ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat]
      rw [hpow]
      congr 1
      have hdec : verFun (encPair (encPair encBits encBits) encBits
          ((x, ρ), (decIdx (x, ρ)).map fun i => y.getD i false)) = V.accepts x y ρ := by
        dsimp only [verFun, decIdx]
        rw [(Decoder.pair (Decoder.pair Decoder.bits Decoder.bits) Decoder.bits).decode_enc,
          ite_eq_left hlen]
        rfl
      rw [hdec]
    · rw [ite_eq_right hlen, ite_eq_right hlen, ENNReal.toReal_zero, zero_mul]
  simp_rw [hterm]
  have hnd : (enumList (rLen x.length)).Nodup := by
    rw [enumList_eq_ofFn]
    refine List.nodup_ofFn.mpr fun i j hij => ?_
    exact (equivFin _).symm.injective (List.ofFn_injective hij)
  rw [tsum_eq_sum (s := (enumList (rLen x.length)).toFinset) fun ρ hρ => by
    have hne : ρ.length ≠ rLen x.length := fun h =>
      hρ (List.mem_toFinset.mpr (mem_enumList.mpr h))
    rw [ite_eq_right hne]]
  have hsum : (∑ ρ ∈ (enumList (rLen x.length)).toFinset,
      if ρ.length = rLen x.length then
        ((2 : ℝ) ^ rLen x.length)⁻¹ * (if V.accepts x y ρ then 1 else 0) else 0) =
      ((2 : ℝ) ^ rLen x.length)⁻¹ *
        ((enumList (rLen x.length)).countP fun ρ => V.accepts x y ρ : ℕ) := by
    rw [Finset.sum_congr rfl fun ρ hρ =>
        ite_eq_left (mem_enumList.mp (List.mem_toFinset.mp hρ)),
      ← Finset.mul_sum]
    congr 1
    rw [List.sum_toFinset (fun ρ => if V.accepts x y ρ then (1 : ℝ) else 0) hnd,
      List.countP_eq_length_filter]
    induction (enumList (rLen x.length)) with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, List.filter_cons]
      cases V.accepts x y a
      · simp only [Bool.false_eq_true, ↓reduceIte, zero_add]; exact ih
      · simp only [↓reduceIte, List.length_cons, Nat.cast_add, Nat.cast_one]; rw [ih, add_comm]
  rw [hsum, PCPVerifier.acceptProb, PCPVerifier.acceptCount, Cslib.Complexity.acceptCount]
  dsimp only
  rw [← countP_enumList, hcoins x, div_eq_inv_mul]

/-! ### `lem:hastad_PCP`: Håstad's 3-Query PCP for Any Language in `NP` -/

/-- Boolean XOR of three bits compared against a target bit. -/
private def checkThreeParity (rel : Bool) (ans : List Bool) : Bool :=
  ((ans.getD 0 false ^^ ans.getD 1 false ^^ ans.getD 2 false) == rel)

private theorem checkThreeParity_eq_paritySem (rel b₀ b₁ b₂ : Bool) :
    checkThreeParity rel [b₀, b₁, b₂] = CSP.paritySem rel [b₀, b₁, b₂] := by
  simp [checkThreeParity, CSP.paritySem_three]

private theorem computableInPolyTime_checkThreeParity :
    ComputableInPolyTime (fun p : Bool × List Bool => checkThreeParity p.1 p.2)
      (encPair encBool encBits) encBool := by
  have hr : ComputableInPolyTime (fun p : Bool × List Bool => p.1)
      (encPair encBool encBits) encBool := ComputableInPolyTime.fst _ _
  have ha : ComputableInPolyTime (fun p : Bool × List Bool => p.2)
      (encPair encBool encBits) encBits := ComputableInPolyTime.snd _ _
  have hb0 := ComputableInPolyTime.bitsGetDWithInput ha (.const 0) false
  have hb1 := ComputableInPolyTime.bitsGetDWithInput ha (.const 1) false
  have hb2 := ComputableInPolyTime.bitsGetDWithInput ha (.const 2) false
  have hxor1 := ComputableInPolyTime.bool_xor.comp (hb0.prod hb1)
  have hxor2 := ComputableInPolyTime.bool_xor.comp (hxor1.prod hb2)
  have hbeq : ComputableInPolyTime (fun p : Bool × Bool => p.1 == p.2)
      (encPair encBool encBool) encBool :=
    ((ComputableInPolyTime.fst encBool encBool).ite'
      (ComputableInPolyTime.snd encBool encBool)
      (ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.snd encBool encBool))).of_enc_eq
        fun p => congrArg encBool (by rcases p with ⟨a, b⟩; cases a <;> cases b <;> rfl)
  exact (hbeq.comp (hxor2.prod hr)).of_enc_eq fun p => congrArg encBool rfl

/-- **`lem:hastad_PCP` (general encoded type)**: for every encoded type `enc : α ↪ List Bool`,
every `D ∈ NP enc`, and every `δ > 0`, there exists a polynomial-time 3-query `PCPVerifier α`
with fixed logarithmic coin length `c_r * (Nat.log 2 ((enc a).length + 1) + 1)`, polynomial
proof-index bound `p_H`, completeness `1 - δ` (witnessed by proofs of length
`p_H.eval (enc a).length`), and soundness `1 / 2 + δ`. -/
theorem lem_hastad_PCP_encoded {α : Type} {enc : α ↪ List Bool}
    {D : Set α} (hD : D ∈ NP enc) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (V : PCPVerifier α) (c_r : ℕ) (p_H : Polynomial ℕ),
      V.PolyTime enc ∧
      (∀ x, V.coins x = c_r * (Nat.log 2 ((enc x).length + 1) + 1)) ∧
      (∀ x ρ, (V.queries (x, ρ)).length ≤ 3) ∧
      (∀ x ρ, ∀ i ∈ V.queries (x, ρ), i < p_H.eval (enc x).length) ∧
      (∀ x ∈ D, ∃ π : List Bool, π.length = p_H.eval (enc x).length ∧ 1 - δ ≤ V.acceptProb x π) ∧
      (∀ x ∉ D, ∀ π : List Bool, V.acceptProb x π ≤ 1 / 2 + δ) ∧
      D ∈ PCPWith (1 - δ) (1 / 2 + δ) (fun n => Nat.log 2 n + 1) (fun _ => 3) enc := by
  let δ' : ℝ := min δ (1 / 8)
  have hδ'_pos : 0 < δ' := lt_min hδ (by norm_num)
  have hδ'_le : δ' ≤ δ := min_le_left _ _
  have hδ'_le8 : δ' ≤ 1 / 8 := min_le_right _ _
  have hgap : 1 / 2 + δ' / 2 < 1 - δ' / 2 := by linarith
  have hhard := GapExactThreeLin_npHard (δ := δ' / 2) (ε := δ' / 2)
    (by positivity) (by positivity) hgap
  obtain ⟨f, hf_pt, hf_yes, hf_no⟩ := hhard enc D hD
  let F : α → CSP Bool ℕ := fun x => relabelIdx (f x)
  have hF_pt : ComputableInPolyTime F enc (encCSP encBool encNat) :=
    computableInPolyTime_relabelIdx.comp hf_pt
  have hFlen_pt : ComputableInPolyTime (fun x => (F x).length) enc encUnary :=
    (ComputableInPolyTime.length_list (encConstraint encBool encNat)).comp hF_pt
  have hFvars_pt : ComputableInPolyTime (fun x => (f x).vars.length) enc encUnary := by
    have hvars : ComputableInPolyTime (fun G : CSP Bool ℕ => G.vars)
        (encCSP encBool encNat) (encList encNat) := by
      change ComputableInPolyTime (fun G : List (Constraint Bool ℕ) => G.flatMap fun c => c.scope)
        (encList (encConstraint encBool encNat)) (encList encNat)
      exact ComputableInPolyTime.flatMapWithInput .id'
        ((encConstraint_scope_polyTime .id').comp (ComputableInPolyTime.snd _ _))
    exact (ComputableInPolyTime.length_list encNat).comp (hvars.comp hf_pt)
  obtain ⟨C_m, D_m, hB_m⟩ := hFlen_pt.polyBounded_length.exists_le
  obtain ⟨C_v, D_v, hB_v⟩ := hFvars_pt.polyBounded_length.exists_le
  let p_H : Polynomial ℕ := Polynomial.C C_v * (Polynomial.X + 1) ^ D_v
  have hp_H_ge (x : α) : (f x).vars.length ≤ p_H.eval (enc x).length := by
    have h1 := hB_v x
    simp only [p_H, encUnary_apply, List.length_replicate, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_one] at h1 ⊢
    exact h1
  have hlen_le (x : α) : (F x).length ≤ C_m * ((enc x).length + 1) ^ D_m := by
    have h1 := hB_m x
    simpa only [encUnary_apply, List.length_replicate] using h1
  let M_δ : ℕ := Nat.ceil (4 / δ') + 1
  have hMδ_pos : 0 < M_δ := Nat.succ_pos _
  have hinv_Mδ : (1 : ℝ) / (M_δ : ℝ) ≤ δ' / 4 := by
    have hge : 4 / δ' ≤ (M_δ : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < M_δ)]
    rw [div_le_iff₀ hδ'_pos] at hge
    linarith
  let c₀ : ℕ := Nat.clog 2 ((C_m + 1) * M_δ + 1)
  let c_r : ℕ := c₀ + D_m + 1
  have hpow_ge (x : α) :
      (F x).length * M_δ ≤ 2 ^ (c_r * (Nat.log 2 ((enc x).length + 1) + 1)) := by
    have hbase : (enc x).length + 1 ≤ 2 ^ (Nat.log 2 ((enc x).length + 1) + 1) :=
      (Nat.lt_pow_succ_log_self one_lt_two ((enc x).length + 1)).le
    have hc0 : (C_m + 1) * M_δ + 1 ≤ 2 ^ c₀ := Nat.le_pow_clog one_lt_two _
    have hlog1 : 1 ≤ Nat.log 2 ((enc x).length + 1) + 1 := Nat.succ_pos _
    have hc0_le : 2 ^ c₀ ≤ 2 ^ (c₀ * (Nat.log 2 ((enc x).length + 1) + 1)) :=
      Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right c₀ hlog1)
    have hpowD : ((enc x).length + 1) ^ D_m ≤ 2 ^ (D_m * (Nat.log 2 ((enc x).length + 1) + 1)) := by
      rw [mul_comm, pow_mul]
      exact Nat.pow_le_pow_left hbase D_m
    calc (F x).length * M_δ
        ≤ (C_m * ((enc x).length + 1) ^ D_m) * M_δ := Nat.mul_le_mul_right M_δ (hlen_le x)
      _ ≤ ((C_m + 1) * M_δ + 1) * ((enc x).length + 1) ^ D_m := by
          have : C_m * M_δ ≤ (C_m + 1) * M_δ + 1 := by nlinarith
          calc (C_m * ((enc x).length + 1) ^ D_m) * M_δ
              = (C_m * M_δ) * ((enc x).length + 1) ^ D_m := by ring
            _ ≤ ((C_m + 1) * M_δ + 1) * ((enc x).length + 1) ^ D_m :=
                Nat.mul_le_mul_right _ this
      _ ≤ 2 ^ c₀ * 2 ^ (D_m * (Nat.log 2 ((enc x).length + 1) + 1)) :=
          Nat.mul_le_mul hc0 hpowD
      _ ≤ 2 ^ (c₀ * (Nat.log 2 ((enc x).length + 1) + 1)) *
            2 ^ (D_m * (Nat.log 2 ((enc x).length + 1) + 1)) :=
          Nat.mul_le_mul_right _ hc0_le
      _ = 2 ^ ((c₀ + D_m) * (Nat.log 2 ((enc x).length + 1) + 1)) := by
          rw [← pow_add, ← add_mul]
      _ ≤ 2 ^ (c_r * (Nat.log 2 ((enc x).length + 1) + 1)) :=
          Nat.pow_le_pow_right (by omega)
            (Nat.mul_le_mul_right _ (by dsimp only [c_r]; omega))
  -- Define the 3-query verifier `V`.
  let pickConstraint (p : α × List Bool) : Constraint Bool ℕ :=
    let Fp := F p.1
    if Fp.length = 0 then ⟨false, []⟩
    else Fp.getD (binaryValue p.2 % Fp.length) ⟨false, []⟩
  let V : PCPVerifier α :=
    { coins := fun x => c_r * (Nat.log 2 ((enc x).length + 1) + 1)
      queries := fun p =>
        if (F p.1).length = 0 then [] else (pickConstraint p).scope.take 3
      verdict := fun q =>
        if (F q.1.1).length = 0 then true else checkThreeParity (pickConstraint q.1).rel q.2 }
  have hpick_pt : ComputableInPolyTime pickConstraint (encPair enc encBits)
      (encConstraint encBool encNat) := by
    have hx : ComputableInPolyTime (fun p : α × List Bool => p.1)
        (encPair enc encBits) enc := ComputableInPolyTime.fst _ _
    have hr : ComputableInPolyTime (fun p : α × List Bool => p.2)
        (encPair enc encBits) encBits := ComputableInPolyTime.snd _ _
    have hFp := hF_pt.comp hx
    have hm_u : ComputableInPolyTime (fun p : α × List Bool => (F p.1).length)
        (encPair enc encBits) encUnary :=
      (ComputableInPolyTime.length_list (encConstraint encBool encNat)).comp hFp
    have hm_b : ComputableInPolyTime (fun p : α × List Bool => (F p.1).length)
        (encPair enc encBits) encNat :=
      ComputableInPolyTime.unary_to_binary.comp hm_u
    have hbv : ComputableInPolyTime (fun p : α × List Bool => binaryValue p.2)
        (encPair enc encBits) encNat :=
      ComputableInPolyTime.bitsBinaryValue.comp hr
    have hmod_b : ComputableInPolyTime
        (fun p : α × List Bool => binaryValue p.2 % (F p.1).length)
        (encPair enc encBits) encNat :=
      ComputableInPolyTime.binary_mod' hbv hm_b
    have hmod_u : ComputableInPolyTime
        (fun p : α × List Bool =>
          if (F p.1).length = 0 then 0 else binaryValue p.2 % (F p.1).length)
        (encPair enc encBits) encUnary := by
      have hzero : ComputableInPolyTime
          (fun p : α × List Bool => decide ((F p.1).length = 0))
          (encPair enc encBits) encBool :=
        ComputableInPolyTime.unary_eq' hm_u (.const 0)
      have hrg : ComputableInPolyTime (fun p : α × List Bool => List.range (F p.1).length)
          (encPair enc encBits) (encList encNat) :=
        ((ComputableInPolyTime.map ComputableInPolyTime.unary_to_binary).comp
          (ComputableInPolyTime.range.comp hm_u)).of_enc_eq fun p => by simp
      have hfind := ComputableInPolyTime.idxOfWithInput hrg hmod_b
      exact (hzero.ite' (.const 0) hfind).of_enc_eq fun p => congrArg encUnary (by
        by_cases h0 : (F p.1).length = 0
        · simp [h0]
        · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte]
          have hlt : binaryValue p.2 % (F p.1).length < (F p.1).length :=
            Nat.mod_lt _ (Nat.pos_of_ne_zero h0)
          have hidx := List.Nodup.idxOf_getElem List.nodup_range
            (binaryValue p.2 % (F p.1).length) (by simpa using hlt)
          rw [List.getElem_range] at hidx
          exact hidx.symm)
    have hzero : ComputableInPolyTime (fun p : α × List Bool => decide ((F p.1).length = 0))
        (encPair enc encBits) encBool :=
      ComputableInPolyTime.unary_eq' hm_u (.const 0)
    have hget := ComputableInPolyTime.listGetDWithInput hFp hmod_u ⟨false, []⟩
    exact (hzero.ite' (.const ⟨false, []⟩) hget).of_enc_eq fun p =>
      congrArg (encConstraint encBool encNat) (by
        by_cases h0 : (F p.1).length = 0
        · simp only [pickConstraint, h0, decide_true, ↓reduceIte]
        · simp only [pickConstraint, Function.comp_apply, h0, decide_false,
            Bool.false_eq_true, ↓reduceIte])
  have hVpt : V.PolyTime enc := by
    refine ⟨?_, ?_, ?_⟩
    · have hencBits : ComputableInPolyTime (fun x : α => enc x) enc encBits :=
        ComputableInPolyTime.of_eq (f := fun x : α => enc x) (encIn := enc) (encOut := encBits)
          fun _ => rfl
      have hlog : ComputableInPolyTime (fun x : α => c_r * (Nat.log 2 ((enc x).length + 1) + 1))
          enc encUnary :=
        ComputableInPolyTime.unary_mul' (.const c_r)
          (computableInPolyTime_log_succ_unary.comp
            (ComputableInPolyTime.length_bits.comp hencBits))
      exact ComputableInPolyTime.unary_to_binary.comp hlog
    · have hzero : ComputableInPolyTime
          (fun p : α × List Bool => decide ((F p.1).length = 0))
          (encPair enc encBits) encBool :=
        ComputableInPolyTime.unary_eq'
          ((ComputableInPolyTime.length_list (encConstraint encBool encNat)).comp
            (hF_pt.comp (ComputableInPolyTime.fst _ _))) (.const 0)
      have hsc := encConstraint_scope_polyTime hpick_pt
      have htake := ComputableInPolyTime.listTakeWithInput hsc (.const 3)
      exact (hzero.ite' (.const []) htake).of_enc_eq fun p =>
        congrArg (encList encNat) (by by_cases h0 : (F p.1).length = 0 <;> simp [V, h0])
    · have hzero : ComputableInPolyTime
          (fun q : (α × List Bool) × List Bool => decide ((F q.1.1).length = 0))
          (encPair (encPair enc encBits) encBits) encBool :=
        ComputableInPolyTime.unary_eq'
          ((ComputableInPolyTime.length_list (encConstraint encBool encNat)).comp
            (hF_pt.comp ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))))
          (.const 0)
      have hrel := encConstraint_rel_polyTime
        (hpick_pt.comp (ComputableInPolyTime.fst (encPair enc encBits) encBits))
      have hans := ComputableInPolyTime.snd (encPair enc encBits) encBits
      have hchk := computableInPolyTime_checkThreeParity.comp (hrel.prod hans)
      exact (hzero.ite' (.const true) hchk).of_enc_eq fun q =>
        congrArg encBool (by by_cases h0 : (F q.1.1).length = 0 <;> simp [V, h0])
  have hq_le : ∀ x ρ, (V.queries (x, ρ)).length ≤ 3 := fun x ρ => by
    dsimp only [V]
    split_ifs <;> simp
  have hq_lt : ∀ x ρ, ∀ i ∈ V.queries (x, ρ), i < p_H.eval (enc x).length := by
    intro x ρ i hi
    dsimp only [V] at hi
    split_ifs at hi with h0
    · simp at hi
    · have hlt : binaryValue ρ % (F x).length < (F x).length :=
        Nat.mod_lt _ (Nat.pos_of_ne_zero h0)
      have hc_mem : pickConstraint (x, ρ) ∈ F x := by
        dsimp only [pickConstraint]
        rw [ite_eq_right h0, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt,
          Option.getD_some]
        exact List.getElem_mem hlt
      have hi' : i ∈ (pickConstraint (x, ρ)).scope := List.mem_of_mem_take hi
      exact (mem_scope_relabelIdx_lt hc_mem hi').trans_le (hp_H_ge x)
  -- Bound `V.acceptProb x π` via `F x` when all scopes have length 3 and `0 < (F x).length`.
  have hprob_bounds (x : α) (π : List Bool) (h3 : ∀ c ∈ F x, c.scope.length = 3)
      (hm_pos : 0 < (F x).length) :
      let m := (F x).length
      let sat := (F x).countP fun c => c.eval CSP.paritySem (fun i => π.getD i false)
      (sat : ℝ) / (m : ℝ) - δ' / 4 ≤ V.acceptProb x π ∧
      V.acceptProb x π ≤ (sat : ℝ) / (m : ℝ) + δ' / 4 := by
    intro m sat
    have hm_ne : m ≠ 0 := hm_pos.ne'
    have hm_posR : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
    let k := V.coins x
    let R := 2 ^ k
    have hR_pos : 0 < R := pow_pos (by omega) k
    have hR_posR : (0 : ℝ) < R := Nat.cast_pos.mpr hR_pos
    have hacc_eq (ρ : List Bool) :
        V.accepts x π ρ =
          ((F x).getD (binaryValue ρ % m) ⟨false, []⟩).eval CSP.paritySem
            (fun i => π.getD i false) := by
      simp only [PCPVerifier.accepts, V, pickConstraint, hm_pos.ne', ↓reduceIte]
      set c := (F x).getD (binaryValue ρ % m) ⟨false, []⟩
      have hlt : binaryValue ρ % m < m := Nat.mod_lt _ hm_pos
      have hc_mem : c ∈ F x := by
        dsimp only [c]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
        exact List.getElem_mem hlt
      have hsc3 : c.scope.length = 3 := h3 c hc_mem
      rw [List.take_of_length_le hsc3.le]
      rcases hcs : c.scope with _ | ⟨v₀, _ | ⟨v₁, _ | ⟨v₂, _ | _⟩⟩⟩
      · simp [hcs] at hsc3
      · simp [hcs] at hsc3
      · simp [hcs] at hsc3
      · simp [PCPVerifier.answers, Constraint.eval, hcs, checkThreeParity_eq_paritySem]
      · simp [hcs] at hsc3
    have hcnt : V.acceptCount x π =
        (List.range R).countP (fun u =>
          ((F x).getD (u % m) ⟨false, []⟩).eval CSP.paritySem (fun i => π.getD i false)) := by
      rw [PCPVerifier.acceptCount, Cslib.Complexity.acceptCount]
      dsimp only
      rw [← countP_enumList]
      change (enumList k).countP (fun ρ => V.accepts x π ρ) = _
      simp_rw [hacc_eq]
      exact countP_enumList_binaryValue k (fun u =>
        ((F x).getD (u % m) ⟨false, []⟩).eval CSP.paritySem (fun i => π.getD i false))
    have hsat_eq : (List.range m).countP
        (fun i => ((F x).getD i ⟨false, []⟩).eval CSP.paritySem (fun i => π.getD i false)) = sat :=
      countP_range_getD (F x) ⟨false, []⟩ _
    obtain ⟨hloN, hhiN⟩ := countP_range_mod_bounds hm_pos
      (fun i => ((F x).getD i ⟨false, []⟩).eval CSP.paritySem (fun i => π.getD i false)) R
    rw [hsat_eq] at hloN hhiN
    have hsat_le : sat ≤ m := List.countP_le_length
    have hm_le_R : (m : ℝ) / (R : ℝ) ≤ δ' / 4 := by
      have h1 : (m : ℝ) * (M_δ : ℝ) ≤ (R : ℝ) := by exact_mod_cast hpow_ge x
      have h2 : (m : ℝ) / (R : ℝ) ≤ 1 / (M_δ : ℝ) := by
        rw [div_le_div_iff₀ hR_posR (by positivity : (0 : ℝ) < M_δ), one_mul]
        exact h1
      exact h2.trans hinv_Mδ
    have hdivmod : ((R / m : ℕ) : ℝ) * (m : ℝ) + ((R % m : ℕ) : ℝ) = (R : ℝ) := by
      exact_mod_cast (by rw [mul_comm]; exact Nat.div_add_mod R m : R / m * m + R % m = R)
    have hrem_lt : ((R % m : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Nat.mod_lt R hm_pos).le
    have hprob_eq : V.acceptProb x π = (V.acceptCount x π : ℝ) / (R : ℝ) := by
      rw [PCPVerifier.acceptProb]; push_cast [R, k]; rfl
    rw [hprob_eq, hcnt]
    have hloR : ((R / m : ℕ) : ℝ) * (sat : ℝ) ≤
        ((List.range R).countP (fun u =>
          ((F x).getD (u % m) ⟨false, []⟩).eval CSP.paritySem (fun i => π.getD i false)) : ℝ) := by
      exact_mod_cast hloN
    have hhiR : ((List.range R).countP (fun u =>
          ((F x).getD (u % m) ⟨false, []⟩).eval CSP.paritySem (fun i => π.getD i false)) : ℝ) ≤
        (((R / m : ℕ) : ℝ) + 1) * (sat : ℝ) := by
      exact_mod_cast hhiN
    have hsat_div_le1 : (sat : ℝ) / (m : ℝ) ≤ 1 := by
      rw [div_le_one hm_posR]; exact_mod_cast hsat_le
    have hsat_nonneg : (0 : ℝ) ≤ (sat : ℝ) / (m : ℝ) := by positivity
    constructor
    · have h1 : ((R / m : ℕ) : ℝ) * (sat : ℝ) / (R : ℝ) =
          (1 - ((R % m : ℕ) : ℝ) / (R : ℝ)) * ((sat : ℝ) / (m : ℝ)) := by
        field_simp
        nlinarith [hdivmod]
      have h2 : ((R % m : ℕ) : ℝ) / (R : ℝ) * ((sat : ℝ) / (m : ℝ)) ≤ (m : ℝ) / (R : ℝ) := by
        calc ((R % m : ℕ) : ℝ) / (R : ℝ) * ((sat : ℝ) / (m : ℝ))
            ≤ ((R % m : ℕ) : ℝ) / (R : ℝ) * 1 :=
              mul_le_mul_of_nonneg_left hsat_div_le1 (by positivity)
          _ = ((R % m : ℕ) : ℝ) / (R : ℝ) := mul_one _
          _ ≤ (m : ℝ) / (R : ℝ) := div_le_div_of_nonneg_right hrem_lt hR_posR.le
      calc (sat : ℝ) / (m : ℝ) - δ' / 4
          ≤ (sat : ℝ) / (m : ℝ) - (m : ℝ) / (R : ℝ) := by linarith
        _ ≤ (1 - ((R % m : ℕ) : ℝ) / (R : ℝ)) * ((sat : ℝ) / (m : ℝ)) := by linarith
        _ = ((R / m : ℕ) : ℝ) * (sat : ℝ) / (R : ℝ) := h1.symm
        _ ≤ _ := div_le_div_of_nonneg_right hloR hR_posR.le
    · have h1 : (((R / m : ℕ) : ℝ) + 1) * (sat : ℝ) / (R : ℝ) =
          (((R / m : ℕ) : ℝ) * (m : ℝ) / (R : ℝ)) * ((sat : ℝ) / (m : ℝ)) +
            (sat : ℝ) / (R : ℝ) := by
        field_simp
      have hqm_le1 : ((R / m : ℕ) : ℝ) * (m : ℝ) / (R : ℝ) ≤ 1 := by
        rw [div_le_one hR_posR]; linarith [show (0 : ℝ) ≤ ((R % m : ℕ) : ℝ) by positivity]
      have hsat_R : (sat : ℝ) / (R : ℝ) ≤ (m : ℝ) / (R : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hsat_le) hR_posR.le
      calc _ ≤ (((R / m : ℕ) : ℝ) + 1) * (sat : ℝ) / (R : ℝ) :=
            div_le_div_of_nonneg_right hhiR hR_posR.le
        _ = (((R / m : ℕ) : ℝ) * (m : ℝ) / (R : ℝ)) * ((sat : ℝ) / (m : ℝ)) +
              (sat : ℝ) / (R : ℝ) := h1
        _ ≤ 1 * ((sat : ℝ) / (m : ℝ)) + (m : ℝ) / (R : ℝ) := by
            have := mul_le_mul_of_nonneg_right hqm_le1 hsat_nonneg
            linarith
        _ ≤ (sat : ℝ) / (m : ℝ) + δ' / 4 := by linarith
  have hcomp : ∀ x ∈ D, ∃ π : List Bool,
      π.length = p_H.eval (enc x).length ∧ 1 - δ ≤ V.acceptProb x π := by
    intro x hx
    have hfx : f x ∈ (GapExactThreeLin (1 - δ' / 2) (1 / 2 + δ' / 2)).yes := hf_yes hx
    rw [mem_yes_GapExactThreeLin] at hfx
    by_cases hm0 : (F x).length = 0
    · refine ⟨List.replicate (p_H.eval (enc x).length) false, List.length_replicate, ?_⟩
      have h1 : V.acceptProb x (List.replicate (p_H.eval (enc x).length) false) = 1 := by
        have hle1 := V.acceptProb_le_one x (List.replicate (p_H.eval (enc x).length) false)
        have hge1 : 1 ≤ V.acceptProb x (List.replicate (p_H.eval (enc x).length) false) := by
          rw [V.one_le_acceptProb_iff]
          intro ρ _
          simp [PCPVerifier.accepts, V, hm0]
        linarith
      linarith
    · have hm_pos : 0 < (F x).length := Nat.pos_of_ne_zero hm0
      have h3 : ∀ c ∈ F x, c.scope.length = 3 :=
        scope_length_relabelIdx fun c hc => (hfx.1 c hc).1
      obtain ⟨σ, hσ⟩ := CSP.exists_countUnsat_div_eq_unsatVal CSP.paritySem (F x)
      let π : List Bool := List.ofFn fun i : Fin (p_H.eval (enc x).length) => σ i.1
      refine ⟨π, by simp [π], ?_⟩
      have hagree : ∀ c ∈ F x, c.eval CSP.paritySem (fun i => π.getD i false) =
          c.eval CSP.paritySem σ := fun c hc => by
        simp only [Constraint.eval]
        congr 1
        refine List.map_congr_left fun v hv => ?_
        have hvlt : v < p_H.eval (enc x).length :=
          (mem_scope_relabelIdx_lt hc hv).trans_le (hp_H_ge x)
        simp [π, List.getD_eq_getElem?_getD, hvlt]
      have hsat_sum : ((F x).countP fun c => c.eval CSP.paritySem (fun i => π.getD i false)) +
          ((F x).countP fun c => !c.eval CSP.paritySem σ) = (F x).length := by
        have h1 : ((F x).countP fun c => c.eval CSP.paritySem (fun i => π.getD i false)) =
            (F x).countP fun c => c.eval CSP.paritySem σ :=
          List.countP_congr fun c hc => by rw [hagree c hc]
        rw [h1]
        exact countP_add_countP_not (F x) (fun c => c.eval CSP.paritySem σ)
      have hsat_val : (((F x).countP fun c =>
            c.eval CSP.paritySem (fun i => π.getD i false) : ℕ) : ℝ) / ((F x).length : ℝ) =
          1 - (f x).unsatVal CSP.paritySem := by
        rw [← unsatVal_relabelIdx, ← hσ]
        have hmR : ((F x).length : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm_pos).ne'
        have hcast :
            (((F x).countP fun c => c.eval CSP.paritySem (fun i => π.getD i false) : ℕ) : ℝ) +
            (((F x).countP fun c => !c.eval CSP.paritySem σ : ℕ) : ℝ) = ((F x).length : ℝ) := by
          exact_mod_cast hsat_sum
        field_simp
        linarith
      have hlo := (hprob_bounds x π h3 hm_pos).1
      rw [hsat_val] at hlo
      linarith [hfx.2]
  have hsound : ∀ x ∉ D, ∀ π : List Bool, V.acceptProb x π ≤ 1 / 2 + δ := by
    intro x hx π
    have hfx : f x ∈ (GapExactThreeLin (1 - δ' / 2) (1 / 2 + δ' / 2)).no := hf_no hx
    rw [mem_no_GapExactThreeLin hgap] at hfx
    have hm_pos : 0 < (F x).length := by
      by_contra h0
      have hnil : f x = [] := List.eq_nil_of_length_eq_zero (by
        have := length_relabelIdx (f x); dsimp only [F] at h0; omega)
      have huns : (f x).unsatVal CSP.paritySem = 0 := by
        rw [hnil]; exact CSP.unsatVal_nil CSP.paritySem
      linarith [hfx.2]
    have h3 : ∀ c ∈ F x, c.scope.length = 3 :=
      scope_length_relabelIdx fun c hc => (hfx.1 c hc).1
    have hsat_sum := countP_add_countP_not (F x)
      (fun c => c.eval CSP.paritySem (fun i => π.getD i false))
    have huns_ge : (f x).unsatVal CSP.paritySem ≤
        (((F x).countP fun c => !c.eval CSP.paritySem (fun i => π.getD i false) : ℕ) : ℝ) /
          ((F x).length : ℝ) := by
      rw [← unsatVal_relabelIdx]
      exact CSP.unsatVal_le CSP.paritySem (F x) (fun i => π.getD i false)
    have hsat_le : (((F x).countP fun c =>
          c.eval CSP.paritySem (fun i => π.getD i false) : ℕ) : ℝ) / ((F x).length : ℝ) ≤
        1 - (f x).unsatVal CSP.paritySem := by
      have hmR : (0 : ℝ) < (F x).length := Nat.cast_pos.mpr hm_pos
      have hcast :
          (((F x).countP fun c => c.eval CSP.paritySem (fun i => π.getD i false) : ℕ) : ℝ) +
          (((F x).countP fun c => !c.eval CSP.paritySem (fun i => π.getD i false) : ℕ) : ℝ) =
          ((F x).length : ℝ) := by exact_mod_cast hsat_sum
      have hdiv : (((F x).countP fun c => c.eval CSP.paritySem (fun i => π.getD i false) : ℕ) : ℝ) /
          ((F x).length : ℝ) = 1 -
          (((F x).countP fun c => !c.eval CSP.paritySem (fun i => π.getD i false) : ℕ) : ℝ) /
            ((F x).length : ℝ) := by
        field_simp; linarith
      linarith
    have hhi := (hprob_bounds x π h3 hm_pos).2
    linarith [hfx.2]
  refine ⟨V, c_r, p_H, hVpt, fun _ => rfl, hq_le, hq_lt, hcomp, hsound, ?_⟩
  refine ⟨V, 2 * c_r, 1, hVpt, ?_⟩
  refine ⟨fun x => ?_, fun x ρ _ => by simpa using hq_le x ρ,
    fun x hx => let ⟨π, _, hπ⟩ := hcomp x hx; ⟨π, hπ⟩, hsound⟩
  have := log_succ_add_one_le (enc x).length
  calc V.coins x = c_r * (Nat.log 2 ((enc x).length + 1) + 1) := rfl
    _ ≤ c_r * (2 * (Nat.log 2 (enc x).length + 1)) := Nat.mul_le_mul_left c_r this
    _ = 2 * c_r * (Nat.log 2 (enc x).length + 1) := by ring

/-- **`lem:hastad_PCP`** (`main.tex:748`): for every `δ > 0` and every decision problem
`D ∈ NP encBits`, there exists a polynomial-time 3-query `PCPVerifier` with fixed logarithmic coin
length `rLen |x| = c_r * (Nat.log 2 (|x| + 1) + 1)`, polynomial proof-index bound `p_H`,
completeness `1 - δ` (witnessed by proofs of exact length `p_H.eval |x|`), and soundness
`1 / 2 + δ`. -/
theorem lem_hastad_PCP {D : Set (List Bool)} (hD : D ∈ NP encBits) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (V : PCPVerifier (List Bool)) (c_r : ℕ) (p_H : Polynomial ℕ),
      V.PolyTime encBits ∧
      (∀ x, V.coins x = c_r * (Nat.log 2 (x.length + 1) + 1)) ∧
      (∀ x ρ, (V.queries (x, ρ)).length ≤ 3) ∧
      (∀ x ρ, ∀ i ∈ V.queries (x, ρ), i < p_H.eval x.length) ∧
      (∀ x ∈ D, ∃ π : List Bool, π.length = p_H.eval x.length ∧ 1 - δ ≤ V.acceptProb x π) ∧
      (∀ x ∉ D, ∀ π : List Bool, V.acceptProb x π ≤ 1 / 2 + δ) ∧
      D ∈ PCPWith (1 - δ) (1 / 2 + δ) (fun n => Nat.log 2 n + 1) (fun _ => 3) encBits := by
  simpa [encBits] using lem_hastad_PCP_encoded hD hδ

/-- **`lem:hastad_PCP` as a 3-query `QCPCP` verifier** (also witnessing `rem:unif_PCP` for `NP`):
for every `D ∈ NP encBits` and `δ > 0`, `PromiseProblem.ofSet D` belongs to
`QCPCP (fun _ => 3) (fun _ => 1 - δ) (fun _ => 1 / 2 + δ)` via a uniform coin sampler. -/
theorem lem_hastad_PCP_QCPCP {D : Set (List Bool)} (hD : D ∈ NP encBits) {δ : ℝ} (hδ : 0 < δ) :
    PromiseProblem.ofSet D ∈ QCPCP (fun _ => 3) (fun _ => 1 - δ) (fun _ => 1 / 2 + δ) := by
  obtain ⟨V, c_r, p_H, hVpt, hcoins, hq_le, _, hcomp, hsound, _⟩ := lem_hastad_PCP hD hδ
  have hrLen_pt : ComputableInPolyTime (fun n => c_r * (Nat.log 2 (n + 1) + 1)) encUnary encUnary :=
    ComputableInPolyTime.unary_mul' (.const c_r) computableInPolyTime_log_succ_unary
  obtain ⟨W, hWo, hVo, _, hWacc⟩ := nonAdaptiveQCPCP_of_pcpVerifier
    (p := fun n => p_H.eval n) (q := fun _ => 3) hrLen_pt V hVpt hcoins (fun x ρ _ => hq_le x ρ)
  exact Set.mem_iUnion.mpr ⟨p_H, W, hWo, hVo,
    fun x hx => let ⟨π, hlen, hacc⟩ := hcomp x hx; ⟨π, hlen, by simpa [hWacc] using hacc⟩,
    fun x hx π _ => by simpa [hWacc] using hsound x hx π⟩

end Papers.arxiv_2411_00946
