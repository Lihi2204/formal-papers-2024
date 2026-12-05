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

public import Papers.arxiv_2411_00946.ClassicalToQuantumQuery
public import Papers.arxiv_2411_00946.OracleBBBV
public import CslibFrontier.Computability.QueryComplexity.Quantum.BernsteinVazirani

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LinearSpaceArith
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.BinaryWord
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Foundations.BooleanAnalysis.HadamardRectangles
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bernstein–Vazirani String Hiding, Advice Lower Bound, and Polylog `QCPCP_Q` Upper Bound

Core lemmas and upper-bound construction for Section 5.2 of Buhrman–Le Gall–Weggemans
(`arXiv:2411.00946`):

* **`lem:BV_string_hiding`** (`lem_BV_string_hiding`, `main.tex:880-887`): extracting an
  `O(log n)`-bit secret string from a polynomially sized classical proof in a single quantum query
  via the Bernstein–Vazirani algorithm (both abstract query model via
  `Cslib.Quantum.regProb_run_bernsteinVazirani` and explicit 1-proof-query `{H, X}` circuit
  `bvExtractGates`).
* **`lem:lb_classical_proof`** (`lem_lb_classical_proof`, `main.tex:891-913`): any `T`-query
  quantum algorithm deciding `OR` on `2^n` items with `q` bits of classical advice and bias `ε`
  requires `(ε / 4) * √(2^n / 2^q) ≤ T`.
* **`logQueryProblem_mem_QCPCP_Q_O`**: the unary oracle-length promise problem at length
  `⌈log₂(n+1)⌉^(c+1)` lies in `QCPCP_Q[⌈log₂(n+1)⌉^c]^O` for every oracle `O`.

## Main definitions

* `Papers.arxiv_2411_00946.bvExtractGates`, `bvProofChunk`: 1-proof-query Bernstein–Vazirani
  circuit extractor and classical truth-table proof block.
* `Papers.arxiv_2411_00946.logQueryProblem`: unary oracle length promise problem at length
  `⌈log₂(n+1)⌉^(c+1)`.

## Main results

* `Papers.arxiv_2411_00946.lem_BV_string_hiding` (`lem:BV_string_hiding`)
* `Papers.arxiv_2411_00946.lem_lb_classical_proof` (`lem:lb_classical_proof`)
* `Papers.arxiv_2411_00946.logQueryProblem_mem_QCPCP_Q_O`
-/

public section

namespace Papers.arxiv_2411_00946

open Finset Cslib Cslib.Quantum Cslib.BitString Cslib.Complexity Turing.MultiTapeTM
open scoped BigOperators

/-! ### Helper: `Nat.clog 2 (n + 1) = (encNat n).length` and Polynomial-Time Computability -/

/-- Exact identity `Nat.clog 2 (n + 1) = (encNat n).length` for all `n : ℕ`. -/
theorem clog_two_succ_eq_length_encNat (n : ℕ) : Nat.clog 2 (n + 1) = (encNat n).length := by
  rw [length_encNat_eq_size]
  by_cases hn : n = 0
  · subst hn; simp
  · have hpos : 0 < n := Nat.pos_of_ne_zero hn
    have hlo : 2 ^ (n.size - 1) ≤ n := by
      have h1 : 0 < n.size := Nat.size_pos.mpr hpos
      exact Nat.lt_size.mp (show n.size - 1 < n.size by omega)
    have hhi : n < 2 ^ n.size := Nat.lt_size_self n
    have hle : Nat.clog 2 (n + 1) ≤ n.size :=
      (Nat.clog_le_iff_le_pow (by omega)).mpr (by omega)
    have hge : n.size ≤ Nat.clog 2 (n + 1) := by
      by_contra hlt
      push Not at hlt
      have h1 : Nat.clog 2 (n + 1) ≤ n.size - 1 := by omega
      have h2 : n + 1 ≤ 2 ^ (n.size - 1) :=
        (Nat.clog_le_iff_le_pow (by omega)).mp h1
      omega
    omega

private theorem getD_eq_getElem_lt {α : Type*} (l : List α) (i : ℕ) (d : α) (h : i < l.length) :
    l.getD i d = l[i]'h := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

/-- `n ↦ Nat.clog 2 (n + 1)` is polynomial-time computable in unary. -/
theorem computableInPolyTime_clog_two_succ :
    ComputableInPolyTime (fun n => Nat.clog 2 (n + 1)) encUnary encUnary :=
  (ComputableInPolyTime.length_bits.comp ComputableInPolyTime.unary_to_binary).of_enc_eq fun n =>
    congrArg encUnary (clog_two_succ_eq_length_encNat n)

/-- `n ↦ (Nat.clog 2 (n + 1)) ^ c` is polynomial-time computable in unary for every constant `c`. -/
theorem computableInPolyTime_clog_pow (c : ℕ) :
    ComputableInPolyTime (fun n => (Nat.clog 2 (n + 1)) ^ c) encUnary encUnary := by
  induction c with
  | zero => simpa using ComputableInPolyTime.const (encIn := encUnary) (encOut := encUnary) 1
  | succ c ih =>
    exact (ComputableInPolyTime.unary_mul' ih computableInPolyTime_clog_two_succ).of_enc_eq
      fun n => congrArg encUnary (pow_succ _ _)

/-! ### Lemma `lem:BV_string_hiding`: 1-Query Bernstein–Vazirani Proof Extraction -/

/-- Classical proof truth table of length `2 ^ l` encoding the linear function `a ↦ s ⬝ᵥ a`. -/
def bvProofChunk {l : ℕ} (s : Fin l → Bool) : List Bool :=
  List.ofFn fun i : Fin (2 ^ l) =>
    s ⬝ᵥ (fun j : Fin l => (binaryWord l i.1).getD j.1 false)

@[simp] theorem length_bvProofChunk {l : ℕ} (s : Fin l → Bool) :
    (bvProofChunk s).length = 2 ^ l := by
  simp [bvProofChunk]

theorem getD_bvProofChunk {l : ℕ} (s a : Fin l → Bool) :
    (bvProofChunk s).getD (binaryValue (List.ofFn a)) false = s ⬝ᵥ a := by
  have hlt : binaryValue (List.ofFn a) < 2 ^ l := by
    simpa [List.length_ofFn] using binaryValue_lt_two_pow (List.ofFn a)
  rw [bvProofChunk, getD_eq_getElem_lt _ _ _ (by simp [hlt]), List.getElem_ofFn]
  congr 1
  have hbw : binaryWord l (binaryValue (List.ofFn a)) = List.ofFn a :=
    binaryValue_injective_of_length_eq (by rw [length_binaryWord hlt, List.length_ofFn])
      (by simp)
  funext j
  rw [hbw, getD_eq_getElem_lt _ _ _ (by simp), List.getElem_ofFn]

/-- Explicit 1-proof-query Bernstein–Vazirani extractor on query register `[qOff, qOff + l)`,
phase-kickback ancilla `tWire`, and read-only prefix wires `prefWires` selecting the chunk offset
in the classical proof `y`. -/
def bvExtractGates (prefWires : List ℕ) (qOff tWire l : ℕ) : List DualOracleGateCode :=
  (hadamardCodes qOff l).map .elem ++
  [.elem (false, tWire, []), .elem (true, tWire, [])] ++
  [.proofQuery (prefWires ++ List.range' qOff l) tWire] ++
  (hadamardCodes qOff l).map .elem ++
  [.elem (true, tWire, []), .elem (false, tWire, [])]

@[simp] theorem proofQueryCount_bvExtractGates (prefWires : List ℕ) (qOff tWire l : ℕ) :
    DualOracleGateCode.proofQueryCount (bvExtractGates prefWires qOff tWire l) = 1 := by
  simp only [bvExtractGates, DualOracleGateCode.proofQueryCount_append,
    DualOracleGateCode.proofQueryCount_map_elem]
  rfl

@[simp] theorem extQueryCount_bvExtractGates (prefWires : List ℕ) (qOff tWire l : ℕ) :
    DualOracleGateCode.extQueryCount (bvExtractGates prefWires qOff tWire l) = 0 := by
  simp only [bvExtractGates, DualOracleGateCode.extQueryCount_append,
    DualOracleGateCode.extQueryCount_map_elem]
  rfl

theorem wellFormed_bvExtractGates {W qOff tWire l : ℕ} {prefWires : List ℕ}
    (hpref_nd : prefWires.Nodup) (hpref_lt : ∀ i ∈ prefWires, i < W)
    (hpref_disj_q : ∀ i ∈ prefWires, ¬ (qOff ≤ i ∧ i < qOff + l))
    (hpref_t : tWire ∉ prefWires)
    (hq_le : qOff + l ≤ W) (ht_lt : tWire < W)
    (ht_disj_q : ¬ (qOff ≤ tWire ∧ tWire < qOff + l)) :
    ∀ g ∈ bvExtractGates prefWires qOff tWire l, g.WellFormed W := by
  have haddr_nd : (tWire :: (prefWires ++ List.range' qOff l)).Nodup := by
    rw [List.nodup_cons]
    refine ⟨?_, ?_⟩
    · simp only [List.mem_append, List.mem_range', not_or]
      exact ⟨hpref_t, fun ⟨i, hi, heq⟩ => ht_disj_q ⟨by omega, by omega⟩⟩
    · rw [List.nodup_append]
      refine ⟨hpref_nd, List.nodup_range', fun a ha b hb heq => ?_⟩
      subst heq
      obtain ⟨i, hi, heq'⟩ := List.mem_range'.mp hb
      exact hpref_disj_q a ha ⟨by omega, by omega⟩
  have haddr_lt : ∀ i ∈ tWire :: (prefWires ++ List.range' qOff l), i < W := by
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact ht_lt
    · rcases List.mem_append.mp hi with hi | hi
      · exact hpref_lt i hi
      · obtain ⟨j, hj, heq⟩ := List.mem_range'.mp hi; omega
  intro g hg
  simp only [bvExtractGates, List.mem_append, List.mem_map, List.mem_cons,
    List.not_mem_nil, or_false] at hg
  rcases hg with ((((⟨c, hc, rfl⟩ | (rfl | rfl)) | rfl) | ⟨c, hc, rfl⟩) | (rfl | rfl))
  · exact wellFormed_hadamardCodes hq_le c hc
  · simp [GateCode.WellFormed, ht_lt]
  · simp [GateCode.WellFormed, ht_lt]
  · exact ⟨haddr_nd, haddr_lt⟩
  · exact wellFormed_hadamardCodes hq_le c hc
  · simp [GateCode.WellFormed, ht_lt]
  · simp [GateCode.WellFormed, ht_lt]

/-- Binary value of concatenated bit lists:
`binaryValue (u ++ v) = binaryValue u * 2^|v| + binaryValue v`. -/
theorem binaryValue_append (u v : List Bool) :
    binaryValue (u ++ v) = binaryValue u * 2 ^ v.length + binaryValue v := by
  induction v using List.reverseRecOn with
  | nil => simp [binaryValue]
  | append_singleton v b ih =>
    rw [← List.append_assoc, binaryValue_snoc, binaryValue_snoc, ih, List.length_append,
      List.length_singleton, pow_succ]
    ring

/-- **Exact deterministic extraction of `s : Fin l → Bool` by `bvExtractGates`**:
when the proof slice starting at `binaryValue (prefWires.map (readBit X)) * 2^l` encodes
`a ↦ s ⬝ᵥ a`, running `bvExtractGates` on `ket X` cleanly places `s` onto `[qOff, qOff + l)` and
restores `tWire` to `false`. -/
theorem eval_bvExtractGates_ket {W qOff tWire l : ℕ} {prefWires : List ℕ}
    (O : Set (List Bool)) (y : List Bool) (X : Fin W → Bool) (s : Fin l → Bool)
    (hpref_nd : prefWires.Nodup) (hpref_lt : ∀ i ∈ prefWires, i < W)
    (hpref_disj_q : ∀ i ∈ prefWires, ¬ (qOff ≤ i ∧ i < qOff + l))
    (hpref_t : tWire ∉ prefWires)
    (hq_le : qOff + l ≤ W) (ht_lt : tWire < W)
    (ht_disj_q : ¬ (qOff ≤ tWire ∧ tWire < qOff + l))
    (hXq : ∀ i : Fin l, X (blockEmb qOff hq_le i) = false)
    (hXt : X ⟨tWire, ht_lt⟩ = false)
    (hy : ∀ a : Fin l → Bool,
      y.getD (binaryValue (prefWires.map (readBit X)) * 2 ^ l + binaryValue (List.ofFn a)) false =
        s ⬝ᵥ a) :
    Circuit.eval
        (DualOracleGateCode.toCircuit W O y (bvExtractGates prefWires qOff tWire l)) (ket X) =
      ket (glue (blockEmb qOff hq_le) s X) := by
  let hwf := wellFormed_bvExtractGates hpref_nd hpref_lt hpref_disj_q hpref_t hq_le ht_lt ht_disj_q
  have haddr_wf : (tWire :: (prefWires ++ List.range' qOff l)).Nodup ∧
      ∀ i ∈ tWire :: (prefWires ++ List.range' qOff l), i < W := by
    have hmem : DualOracleGateCode.proofQuery (prefWires ++ List.range' qOff l) tWire ∈
        bvExtractGates prefWires qOff tWire l := by simp [bvExtractGates]
    exact hwf _ hmem
  let tF : Fin W := ⟨tWire, ht_lt⟩
  have htq (i : Fin l) : blockEmb qOff hq_le i ≠ tF := fun h => by
    have hv := congrArg Fin.val h; simp only [blockEmb_apply_val, tF] at hv
    exact ht_disj_q ⟨by omega, by omega⟩
  let st (v : Fin l → Bool) (t : Bool) : Fin W → Bool :=
    Function.update (glue (blockEmb qOff hq_le) v X) tF t
  have hst_f (v : Fin l → Bool) : st v false = glue (blockEmb qOff hq_le) v X := by
    funext i; dsimp only [st]
    by_cases hi : i = tF
    · subst hi
      rw [Function.update_self, glue_blockEmb_apply, dite_eq_right (by simpa [tF] using ht_disj_q)]
      exact hXt.symm
    · rw [Function.update_of_ne hi]
  let ketM (v : Fin l → Bool) : Qubits W :=
    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (ket (st v false) - ket (st v true))
  have hprep_t (v : Fin l → Bool) :
      Circuit.eval (Circuit.ofCodes W [(false, tWire, []), (true, tWire, [])])
        (ket (glue (blockEmb qOff hq_le) v X)) = ketM v := by
    rw [show [(false, tWire, []), (true, tWire, [])] =
        [(false, tWire, [])] ++ [(true, tWire, [])] from rfl,
      Circuit.ofCodes_append, Circuit.eval_append, eval_notCode_ket ht_lt]
    obtain ⟨g, hg⟩ : ∃ g, GateCode.toPlacedGate? W (true, tWire, []) = some g :=
      Option.isSome_iff_exists.mp (GateCode.isSome_toPlacedGate?_iff.mpr ⟨ht_lt, rfl⟩)
    have hC : Circuit.ofCodes W [(true, tWire, [])] = [g] := by simp [Circuit.ofCodes, hg]
    rw [hC, Circuit.eval_cons, Circuit.eval_nil, GateCode.eval_toPlacedGate_hadamard_ket hg ht_lt,
      Fintype.sum_bool]
    have hXt_g : glue (blockEmb qOff hq_le) v X tF = false := by
      rw [glue_blockEmb_apply, dite_eq_right (by simpa [tF] using ht_disj_q)]; exact hXt
    have hupd_eq (c : Bool) :
        Function.update (Function.update (glue (blockEmb qOff hq_le) v X) tF true) tF c =
          st v c := by
      dsimp only [st]; rw [Function.update_idem]
    simp only [tF, hXt_g, Bool.not_false, Function.update_self, Bool.true_and, Bool.false_eq_true,
      ite_true, ite_false, one_mul, neg_one_mul, hupd_eq, ketM, smul_sub]
    rw [neg_smul, sub_eq_add_neg, add_comm]
  have huncomp_t (v : Fin l → Bool) :
      Circuit.eval (Circuit.ofCodes W [(true, tWire, []), (false, tWire, [])])
        (ketM v) = ket (glue (blockEmb qOff hq_le) v X) := by
    rw [show [(true, tWire, []), (false, tWire, [])] =
        [(true, tWire, [])] ++ [(false, tWire, [])] from rfl,
      Circuit.ofCodes_append, Circuit.eval_append]
    obtain ⟨g, hg⟩ : ∃ g, GateCode.toPlacedGate? W (true, tWire, []) = some g :=
      Option.isSome_iff_exists.mp (GateCode.isSome_toPlacedGate?_iff.mpr ⟨ht_lt, rfl⟩)
    have hC : Circuit.ofCodes W [(true, tWire, [])] = [g] := by simp [Circuit.ofCodes, hg]
    have hH : Circuit.eval [g] (ketM v) = ket (st v true) := by
      dsimp only [ketM]
      rw [map_smul, map_sub, Circuit.eval_cons, Circuit.eval_nil, Circuit.eval_cons,
        Circuit.eval_nil, GateCode.eval_toPlacedGate_hadamard_ket hg ht_lt,
        GateCode.eval_toPlacedGate_hadamard_ket hg ht_lt, Fintype.sum_bool, Fintype.sum_bool]
      have hu (b c : Bool) : Function.update (st v b) tF c = st v c := by
        dsimp only [st]; rw [Function.update_idem]
      have hst_t (b : Bool) : st v b tF = b := by dsimp only [st]; rw [Function.update_self]
      simp only [tF, hst_t, hu, Bool.false_and, Bool.true_and, Bool.false_eq_true, ite_false,
        ite_true, one_mul, neg_one_mul]
      have hinv2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) +
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) = 1 := by
        have h1 : (Real.sqrt 2)⁻¹ * ((Real.sqrt 2)⁻¹ + (Real.sqrt 2)⁻¹) = 1 := by
          have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
          have hne : Real.sqrt 2 ≠ 0 := by positivity
          field_simp [hne]; linarith
        exact_mod_cast h1
      have hsub : ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • ket (st v true) +
            (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • ket (st v false)) -
          ((-(((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) • ket (st v true) +
            (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • ket (st v false)) =
          ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) + (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) • ket (st v true) := by
        rw [neg_smul, add_smul]; abel
      rw [hsub, smul_smul, hinv2, one_smul]
    rw [hC, hH, eval_notCode_ket ht_lt, ← hst_f v]
    congr 1; dsimp only [st, tF]; rw [Function.update_self, Function.update_idem]; rfl
  have hH_ketM (v : Fin l → Bool) :
      Circuit.eval (Circuit.ofCodes W (hadamardCodes qOff l)) (ketM v) =
        ∑ u : Fin l → Bool,
          ((((Real.sqrt 2)⁻¹ : ℝ) ^ l * signVal (v ⬝ᵥ u) : ℝ) : ℂ) • ketM u := by
    have hH_st (t : Bool) :
        Circuit.eval (Circuit.ofCodes W (hadamardCodes qOff l)) (ket (st v t)) =
          ∑ u : Fin l → Bool,
            ((((Real.sqrt 2)⁻¹ : ℝ) ^ l * signVal (v ⬝ᵥ u) : ℝ) : ℂ) • ket (st u t) := by
      rw [eval_hadamardCodes_ket_any hq_le (st v t)]
      refine Finset.sum_congr rfl fun u _ => ?_
      have hread : (fun i : Fin l => st v t (blockEmb qOff hq_le i)) = v := funext fun i => by
        dsimp only [st]
        rw [Function.update_of_ne (htq i), glue_blockEmb_apply]
        have hi : qOff ≤ (blockEmb qOff hq_le i : ℕ) ∧ (blockEmb qOff hq_le i : ℕ) < qOff + l := by
          simp [blockEmb_apply_val]; omega
        rw [dite_eq_left hi]; congr 1; ext; simp [blockEmb_apply_val]
      have hglue : glue (blockEmb qOff hq_le) u (st v t) = st u t := by
        funext i; dsimp only [st]
        by_cases hi : qOff ≤ (i : ℕ) ∧ (i : ℕ) < qOff + l
        · have hne_t : i ≠ tF := fun h => by subst h; exact ht_disj_q hi
          rw [glue_blockEmb_apply, dite_eq_left hi, Function.update_of_ne hne_t,
            glue_blockEmb_apply, dite_eq_left hi]
        · rw [glue_blockEmb_apply, dite_eq_right hi]
          by_cases h1 : i = tF
          · subst h1; simp
          · rw [Function.update_of_ne h1, Function.update_of_ne h1,
              glue_blockEmb_apply, dite_eq_right hi, glue_blockEmb_apply, dite_eq_right hi]
      rw [hread, hglue]
    dsimp only [ketM]
    rw [map_smul, map_sub, hH_st false, hH_st true, ← Finset.sum_sub_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun u _ => by rw [← smul_sub, smul_comm]
  have hQ_ketM (v : Fin l → Bool) :
      Circuit.eval (DualOracleGateCode.toCircuit W O y
          [.proofQuery (prefWires ++ List.range' qOff l) tWire]) (ketM v) =
        ((signVal (s ⬝ᵥ v) : ℝ) : ℂ) • ketM v := by
    have hread_addr (t : Bool) :
        (prefWires ++ List.range' qOff l).map (readBit (st v t)) =
          prefWires.map (readBit X) ++ List.ofFn v := by
      rw [List.map_append]
      congr 1
      · refine List.map_congr_left fun i hi => ?_
        have hilt : i < W := hpref_lt i hi
        rw [readBit_of_lt _ hilt, readBit_of_lt _ hilt]
        have hne_t : (⟨i, hilt⟩ : Fin W) ≠ tF := fun h => by
          have hv : i = tWire := congrArg Fin.val h
          subst hv; exact hpref_t hi
        dsimp only [st]
        rw [Function.update_of_ne hne_t, glue_blockEmb_apply, dite_eq_right (hpref_disj_q i hi)]
      · refine List.ext_getElem (by simp) fun i hi _ => ?_
        have hil : i < l := by simpa using hi
        simp only [List.getElem_map, List.getElem_range', List.getElem_ofFn]
        rw [readBit_of_lt _ (by omega)]
        have heq_emb : (⟨qOff + 1 * i, by omega⟩ : Fin W) = blockEmb qOff hq_le ⟨i, hil⟩ :=
          Fin.ext (by simp; omega)
        rw [heq_emb]; dsimp only [st]
        rw [Function.update_of_ne (htq ⟨i, hil⟩), glue_blockEmb_apply]
        have hiq : qOff ≤ (blockEmb qOff hq_le ⟨i, hil⟩ : ℕ) ∧
            (blockEmb qOff hq_le ⟨i, hil⟩ : ℕ) < qOff + l := by
          simp [blockEmb_apply_val]; omega
        rw [dite_eq_left hiq]; congr 1; ext; simp [blockEmb_apply_val]
    have hQ_st (t : Bool) :
        Circuit.eval (DualOracleGateCode.toCircuit W O y
            [.proofQuery (prefWires ++ List.range' qOff l) tWire]) (ket (st v t)) =
          ket (st v (t ^^ (s ⬝ᵥ v))) := by
      rw [DualOracleGateCode.toCircuit_singleton_proofQuery _ _ _ _ haddr_wf,
        Circuit.eval_cons, Circuit.eval_nil,
        DualOracleGateCode.eval_xorQuery_wireEmb_ket (f := fun w => y.getD (binaryValue w) false),
        hread_addr t, binaryValue_append, List.length_ofFn, hy v]
      congr 1; dsimp only [st, tF]; rw [Function.update_self, Function.update_idem]
    dsimp only [ketM]
    rw [map_smul, map_sub, hQ_st false, hQ_st true]
    cases hs : s ⬝ᵥ v
    · simp
    · simp only [Bool.xor_true, Bool.not_false, Bool.not_true, signVal_true,
        Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul, ← smul_neg, neg_sub]
  simp only [bvExtractGates, DualOracleGateCode.toCircuit_append,
    show [DualOracleGateCode.elem (false, tWire, []), DualOracleGateCode.elem (true, tWire, [])] =
      [(false, tWire, []), (true, tWire, [])].map DualOracleGateCode.elem from rfl,
    show [DualOracleGateCode.elem (true, tWire, []), DualOracleGateCode.elem (false, tWire, [])] =
      [(true, tWire, []), (false, tWire, [])].map DualOracleGateCode.elem from rfl,
    DualOracleGateCode.toCircuit_map_elem, Circuit.eval_append]
  rw [eval_hadamardCodes_ket hq_le X hXq]
  simp only [map_sum, map_smul, hprep_t, hQ_ketM, hH_ketM, huncomp_t, smul_sum, smul_smul]
  rw [Finset.sum_comm]
  have hnorm_fac : ((Real.sqrt 2)⁻¹ : ℝ) ^ l * ((Real.sqrt 2)⁻¹ : ℝ) ^ l = ((2 : ℝ) ^ l)⁻¹ := by
    rw [← mul_pow, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2), inv_pow]
  have hcoeff (u : Fin l → Bool) :
      (∑ v : Fin l → Bool,
        ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ l *
          ((signVal (s ⬝ᵥ v) : ℝ) : ℂ) *
            ((((Real.sqrt 2)⁻¹ : ℝ) ^ l * signVal (v ⬝ᵥ u) : ℝ) : ℂ))) =
      if s = u then 1 else 0 := by
    have hre (v : Fin l → Bool) :
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ l *
          ((signVal (s ⬝ᵥ v) : ℝ) : ℂ) *
            ((((Real.sqrt 2)⁻¹ : ℝ) ^ l * signVal (v ⬝ᵥ u) : ℝ) : ℂ) =
        ((((2 : ℝ) ^ l)⁻¹ * (signVal (s ⬝ᵥ v) * signVal (u ⬝ᵥ v)) : ℝ) : ℂ) := by
      rw [dotProduct_comm v u, ← hnorm_fac]; push_cast; ring
    simp_rw [hre, ← Complex.ofReal_sum, ← Finset.mul_sum,
      Cslib.BitString.sum_signVal_dotProduct_mul_signVal_dotProduct, Fintype.card_fin]
    split_ifs
    · rw [inv_mul_cancel₀ (by positivity), Complex.ofReal_one]
    · simp
  calc ∑ u : Fin l → Bool, ∑ v : Fin l → Bool,
        ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ l *
          ((signVal (s ⬝ᵥ v) : ℝ) : ℂ) *
            ((((Real.sqrt 2)⁻¹ : ℝ) ^ l * signVal (v ⬝ᵥ u) : ℝ) : ℂ)) •
          ket (glue (blockEmb qOff hq_le) u X)
      = ∑ u : Fin l → Bool, (if s = u then (1 : ℂ) else 0) •
          ket (glue (blockEmb qOff hq_le) u X) := by
        refine Finset.sum_congr rfl fun u _ => by rw [← Finset.sum_smul, hcoeff u]
    _ = ket (glue (blockEmb qOff hq_le) s X) := by
        rw [Finset.sum_eq_single s]
        · simp
        · intro u _ hu; simp [Ne.symm hu]
        · intro h; exact absurd (Finset.mem_univ _) h

/-- **Lemma `lem:BV_string_hiding`** (`main.tex:880-887`):
for any `l : ℕ` (e.g. `l = O(log n)` so `2^l = poly(n)`), any `l`-bit string `s : Fin l → Bool`
admits a classical proof `y = bvProofChunk s` of length `2^l` from which both the abstract 1-query
Bernstein–Vazirani algorithm (`Cslib.Quantum.regProb_run_bernsteinVazirani`) and the explicit
1-proof-query circuit `bvExtractGates [] 0 l l` recover `s` with probability `1`. -/
theorem lem_BV_string_hiding (l : ℕ) (s : Fin l → Bool) :
    let e : Fin (2 ^ l) ≃ (Fin l → Bool) := (equivFin l).symm
    regProb
      (run (bernsteinVazirani e) (bernsteinVaziraniInit e) (QueryComplexity.linearTable e s) 1)
      (e.symm s) = 1 ∧
    (bvProofChunk s).length = 2 ^ l ∧
    DualOracleGateCode.proofQueryCount (bvExtractGates [] 0 l l) = 1 ∧
    ∀ O : Set (List Bool),
      Circuit.eval (DualOracleGateCode.toCircuit (l + 1) O (bvProofChunk s)
        (bvExtractGates [] 0 l l)) (ket (fun _ : Fin (l + 1) => false)) =
        ket (glue (blockEmb 0 (by omega : 0 + l ≤ l + 1)) s (fun _ : Fin (l + 1) => false)) := by
  refine ⟨regProb_run_bernsteinVazirani _ s, length_bvProofChunk s,
    proofQueryCount_bvExtractGates [] 0 l l, fun O => ?_⟩
  exact eval_bvExtractGates_ket O (bvProofChunk s) (fun _ => false) s
    List.nodup_nil (fun _ h => by simp at h) (fun _ h => by simp at h) (by simp)
    (by omega) (Nat.lt_succ_self l) (by omega)
    (fun _ => rfl) rfl (fun a => by simpa [binaryValue] using getD_bvProofChunk s a)

/-! ### Lemma `lem:lb_classical_proof`: Quantum Query Lower Bound for OR with `q`-Bit Advice -/

/-- General measurement probability perturbation bound for arbitrary finite index type `ι`. -/
private theorem abs_measureProb_sub_le_gen {ι : Type*} [Fintype ι]
    {ψ φ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) (E : Finset ι) :
    |measureProb ψ E - measureProb φ E| ≤ 2 * ‖ψ - φ‖ := by
  classical
  let projE (v : EuclideanSpace ℂ ι) : EuclideanSpace ℂ ι :=
    WithLp.toLp 2 fun z => if z ∈ E then v.ofLp z else 0
  have hnorm_sq (v : EuclideanSpace ℂ ι) : ‖projE v‖ ^ 2 = measureProb v E := by
    rw [EuclideanSpace.norm_sq_eq, measureProb]
    have hpt (z : ι) : ‖(projE v).ofLp z‖ ^ 2 = if z ∈ E then ‖v.ofLp z‖ ^ 2 else 0 := by
      by_cases hz : z ∈ E <;> simp [projE, hz]
    simp_rw [hpt, ← Finset.sum_filter]
    have hflt : Finset.univ.filter (· ∈ E) = E := by ext z; simp
    rw [hflt]
  have hle_norm (v : EuclideanSpace ℂ ι) : ‖projE v‖ ≤ ‖v‖ := by
    have hsq : ‖projE v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      exact Finset.sum_le_sum fun z _ => by simp only [projE]; split_ifs <;> simp
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hsub : projE ψ - projE φ = projE (ψ - φ) := by
    ext z; simp only [projE, PiLp.sub_apply]; split_ifs <;> simp
  have h1 : |‖projE ψ‖ - ‖projE φ‖| ≤ ‖ψ - φ‖ :=
    (abs_norm_sub_norm_le _ _).trans (by rw [hsub]; exact hle_norm (ψ - φ))
  have h2 : ‖projE ψ‖ + ‖projE φ‖ ≤ 2 := by linarith [hle_norm ψ, hle_norm φ]
  rw [← hnorm_sq ψ, ← hnorm_sq φ,
    show ‖projE ψ‖ ^ 2 - ‖projE φ‖ ^ 2 = (‖projE ψ‖ + ‖projE φ‖) * (‖projE ψ‖ - ‖projE φ‖) by ring,
    abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact mul_le_mul h2 h1 (abs_nonneg _) (by norm_num)

/-- **Lemma `lem:lb_classical_proof`** (`main.tex:891-913`):
any `T`-query quantum algorithm deciding between a single marked `n`-bit string (`marked z`) and
the all-zero oracle (`0`) with `q` classical advice bits (`ψ₀ : (Fin q → Bool) → State (2^n) W`)
and acceptance gap at least `ε ≥ 0` satisfies `(ε / 4) * √(2^n / 2^q) ≤ T`. -/
theorem lem_lb_classical_proof {W : Type*} [Fintype W] (n q T : ℕ)
    (U : ℕ → State (2 ^ n) W →ₗᵢ[ℂ] State (2 ^ n) W)
    (ψ₀ : (Fin q → Bool) → State (2 ^ n) W) (hψ₀ : ∀ y, ‖ψ₀ y‖ = 1)
    (Acc : Finset (Fin (2 ^ n) × Bool × W)) {ε : ℝ} (hε : 0 ≤ ε)
    (hdist : ∀ z : Fin (2 ^ n), ∃ y : Fin q → Bool,
      ε ≤ |measureProb (run U (ψ₀ y) (marked z) T) Acc -
        measureProb (run U (ψ₀ y) (fun _ => false) T) Acc|) :
    (ε / 4) * Real.sqrt ((2 : ℝ) ^ n / (2 : ℝ) ^ q) ≤ (T : ℝ) := by
  let D (y : Fin q → Bool) (z : Fin (2 ^ n)) : ℝ :=
    ‖run U (ψ₀ y) (marked z) T - run U (ψ₀ y) (fun _ => false) T‖ ^ 2
  have hsq_z : ∀ z : Fin (2 ^ n), ε ^ 2 / 4 ≤ ∑ y : Fin q → Bool, D y z := fun z => by
    obtain ⟨y, hy⟩ := hdist z
    have h1 : ε ≤ 2 * ‖run U (ψ₀ y) (marked z) T - run U (ψ₀ y) (fun _ => false) T‖ :=
      hy.trans (abs_measureProb_sub_le_gen (by rw [norm_run, hψ₀]) (by rw [norm_run, hψ₀]) Acc)
    have h2 : ε ^ 2 ≤ (2 * ‖run U (ψ₀ y) (marked z) T - run U (ψ₀ y) (fun _ => false) T‖) ^ 2 :=
      pow_le_pow_left₀ hε h1 2
    have h3 : ε ^ 2 / 4 ≤ D y z := by
      dsimp only [D]
      nlinarith
    exact h3.trans (Finset.single_le_sum (f := fun y' : Fin q → Bool => D y' z)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ y))
  have hsum_lo : (2 : ℝ) ^ n * (ε ^ 2 / 4) ≤ ∑ z : Fin (2 ^ n), ∑ y : Fin q → Bool, D y z := by
    calc (2 : ℝ) ^ n * (ε ^ 2 / 4)
        = ∑ _z : Fin (2 ^ n), (ε ^ 2 / 4) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_pow, Nat.cast_ofNat]
      _ ≤ ∑ z : Fin (2 ^ n), ∑ y : Fin q → Bool, D y z := Finset.sum_le_sum fun z _ => hsq_z z
  have hsum_hi : ∑ y : Fin q → Bool, ∑ z : Fin (2 ^ n), D y z ≤
      (2 : ℝ) ^ q * (4 * (T : ℝ) ^ 2) := by
    calc ∑ y : Fin q → Bool, ∑ z : Fin (2 ^ n), D y z
        ≤ ∑ _y : Fin q → Bool, (4 * (T : ℝ) ^ 2) :=
          Finset.sum_le_sum fun y _ => sum_sq_norm_run_sub_le U (hψ₀ y) T
      _ = (2 : ℝ) ^ q * (4 * (T : ℝ) ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hsum_le : (2 : ℝ) ^ n * (ε ^ 2 / 4) ≤ (2 : ℝ) ^ q * (4 * (T : ℝ) ^ 2) :=
    hsum_lo.trans (Finset.sum_comm.le.trans hsum_hi)
  have hsq_goal : ((ε / 4) * Real.sqrt ((2 : ℝ) ^ n / (2 : ℝ) ^ q)) ^ 2 ≤ (T : ℝ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), div_pow,
      show ε ^ 2 / 4 ^ 2 * ((2 : ℝ) ^ n / (2 : ℝ) ^ q) =
        ((2 : ℝ) ^ n * (ε ^ 2 / 4)) / (4 * (2 : ℝ) ^ q) by ring,
      div_le_iff₀ (by positivity)]
    exact hsum_le.trans_eq (by ring)
  exact (sq_le_sq₀ (by positivity) (Nat.cast_nonneg T)).mp hsq_goal

/-! ### Unary Oracle-Length Problem and `QCPCP_Q[log^c n]^O` Upper Bound -/

/-- Unary oracle length promise problem at length `L(n) = (Nat.clog 2 (n + 1)) ^ (c + 1)`. -/
@[expose] def logQueryProblem (c : ℕ) (O : Set (List Bool)) : PromiseProblem (List Bool) where
  yes := {x | (∀ b ∈ x, b = false) ∧ ∃ w ∈ O, w.length = (Nat.clog 2 (x.length + 1)) ^ (c + 1)}
  no := {x | (∀ b ∈ x, b = false) ∧ ∀ w ∈ O, w.length ≠ (Nat.clog 2 (x.length + 1)) ^ (c + 1)}
  disjoint := Set.disjoint_left.mpr fun _ ⟨_, w, hw, hlen⟩ ⟨_, hno⟩ => hno w hw hlen

/-- Set `b` prefix wires `[pOff, pOff + b)` to `binaryWord b j` using NOT gates. -/
private def setPrefixGates (pOff b j : ℕ) : List DualOracleGateCode :=
  (List.range b).filterMap fun i =>
    if (binaryWord b j).getD i false then some (.elem (false, pOff + i, [])) else none

private theorem proofQueryCount_setPrefixGates (pOff b j : ℕ) :
    DualOracleGateCode.proofQueryCount (setPrefixGates pOff b j) = 0 := by
  rw [DualOracleGateCode.proofQueryCount_eq_countP, List.countP_eq_zero]
  intro g hg
  obtain ⟨i, _, hi⟩ := List.mem_filterMap.mp hg
  split_ifs at hi
  cases hi; simp

private theorem wellFormed_setPrefixGates {W pOff b j : ℕ} (h : pOff + b ≤ W) :
    ∀ g ∈ setPrefixGates pOff b j, g.WellFormed W := by
  intro g hg
  obtain ⟨i, hi, hEq⟩ := List.mem_filterMap.mp hg
  have hil := List.mem_range.mp hi
  split_ifs at hEq
  cases hEq; simp [GateCode.WellFormed]; omega

private theorem eval_setPrefixGates_ket {W pOff b j : ℕ} (h : pOff + b ≤ W)
    (O : Set (List Bool)) (y : List Bool) (X : Fin W → Bool) :
    Circuit.eval (DualOracleGateCode.toCircuit W O y (setPrefixGates pOff b j)) (ket X) =
      ket (fun idx : Fin W =>
        if pOff ≤ idx.1 ∧ idx.1 < pOff + b then
          X idx ^^ (binaryWord b j).getD (idx.1 - pOff) false
        else X idx) := by
  have haux : ∀ k : ℕ, k ≤ b →
      Circuit.eval (DualOracleGateCode.toCircuit W O y
        ((List.range k).filterMap fun i =>
          if (binaryWord b j).getD i false then some (.elem (false, pOff + i, [])) else none))
        (ket X) =
      ket (fun idx : Fin W =>
        if pOff ≤ idx.1 ∧ idx.1 < pOff + k then
          X idx ^^ (binaryWord b j).getD (idx.1 - pOff) false
        else X idx) := by
    intro k hk
    induction k with
    | zero =>
      simp only [List.range_zero, List.filterMap_nil, DualOracleGateCode.toCircuit_nil,
        Circuit.eval_nil]
      congr 1; funext idx; simp
    | succ k ih =>
      rw [List.range_succ, List.filterMap_append, DualOracleGateCode.toCircuit_append,
        Circuit.eval_append, ih (by omega)]
      by_cases hb : (binaryWord b j).getD k false = true
      · simp only [List.filterMap_cons, List.filterMap_nil, hb, ↓reduceIte]
        rw [show [DualOracleGateCode.elem (false, pOff + k, [])] =
            [(false, pOff + k, [])].map .elem from rfl,
          DualOracleGateCode.toCircuit_map_elem, eval_notCode_ket (by omega)]
        congr 1; funext idx
        by_cases hidx : idx.1 = pOff + k
        · have heq : idx = ⟨pOff + k, by omega⟩ := Fin.ext hidx
          rw [heq, Function.update_self]
          have h1 : ¬ (pOff ≤ pOff + k ∧ pOff + k < pOff + k) := by omega
          have h2 : pOff ≤ pOff + k ∧ pOff + k < pOff + (k + 1) := by omega
          rw [ite_eq_right h1, ite_eq_left h2, Nat.add_sub_cancel_left, hb, Bool.xor_true]
        · have hne : idx ≠ ⟨pOff + k, by omega⟩ := fun h => hidx (congrArg Fin.val h)
          rw [Function.update_of_ne hne]
          have hiff : (pOff ≤ idx.1 ∧ idx.1 < pOff + k) ↔
              (pOff ≤ idx.1 ∧ idx.1 < pOff + (k + 1)) := by omega
          simp [hiff]
      · have hbf : (binaryWord b j).getD k false = false := Bool.eq_false_iff.mpr hb
        simp only [List.filterMap_cons, List.filterMap_nil, hbf, Bool.false_eq_true, ↓reduceIte,
          DualOracleGateCode.toCircuit_nil, Circuit.eval_nil]
        congr 1; funext idx
        by_cases hidx : idx.1 = pOff + k
        · have h1 : ¬ (pOff ≤ idx.1 ∧ idx.1 < pOff + k) := by omega
          have h2 : pOff ≤ idx.1 ∧ idx.1 < pOff + (k + 1) := by omega
          have hbf' : (binaryWord b j).getD (idx.1 - pOff) false = false := by
            rw [show idx.1 - pOff = k by omega]; exact hbf
          rw [ite_eq_right h1, ite_eq_left h2, hbf', Bool.xor_false]
        · have hiff : (pOff ≤ idx.1 ∧ idx.1 < pOff + k) ↔
              (pOff ≤ idx.1 ∧ idx.1 < pOff + (k + 1)) := by omega
          simp [hiff]
  exact haux b le_rfl

/-- **Upper bound for `thm:3_ext`**: for every `c > 0` and every oracle `O`,
`logQueryProblem c O ∈ QCPCP_Q[(Nat.clog 2 (n + 1)) ^ c]^O`. -/
theorem logQueryProblem_mem_QCPCP_Q_O {c : ℕ} (_hc : 0 < c) (O : Set (List Bool)) :
    logQueryProblem c O ∈ QCPCP_Q_O (fun n => (Nat.clog 2 (n + 1)) ^ c) O := by
  let l (n : ℕ) : ℕ := Nat.clog 2 (n + 1)
  let k (n : ℕ) : ℕ := (l n) ^ c
  let L (n : ℕ) : ℕ := k n * l n
  let b (n : ℕ) : ℕ := Nat.clog 2 (k n + 1)
  have hL_eq (n : ℕ) : L n = (l n) ^ (c + 1) := by dsimp only [L, k]; rw [pow_succ]
  have hl_pt : ComputableInPolyTime l encUnary encUnary := computableInPolyTime_clog_two_succ
  have hk_pt : ComputableInPolyTime k encUnary encUnary := computableInPolyTime_clog_pow c
  have hL_pt : ComputableInPolyTime L encUnary encUnary :=
    ComputableInPolyTime.unary_mul' hk_pt hl_pt
  have hb_pt : ComputableInPolyTime b encUnary encUnary := hl_pt.comp hk_pt
  -- Proof length polynomial: `p(n) = (n + 1)^c * (2 * (n + 1)) ≥ k n * 2^(l n)`.
  let p_proof : Polynomial ℕ := (Polynomial.X + 1) ^ c * (2 * (Polynomial.X + 1))
  have hp_ge (n : ℕ) : k n * 2 ^ l n ≤ p_proof.eval n := by
    have hl_le : l n ≤ n := by
      dsimp only [l]; rw [clog_two_succ_eq_length_encNat]; exact length_encNat_le_self n
    have h2l : 2 ^ l n ≤ 2 * (n + 1) := by
      dsimp only [l]; rw [clog_two_succ_eq_length_encNat]; exact two_pow_length_encNat_le n
    have hk_le : k n ≤ (n + 1) ^ c := Nat.pow_le_pow_left (by omega) c
    have hev : p_proof.eval n = (n + 1) ^ c * (2 * (n + 1)) := by simp [p_proof]
    rw [hev]
    exact Nat.mul_le_mul hk_le h2l
  -- Construct the `UniformDualOracleCircuit` `V` making `k n` proof queries and 1 external query.
  let widthFn (n : ℕ) : ℕ := n + 2 + b n + L n
  let chunkGates (n j : ℕ) : List DualOracleGateCode :=
    let pOff := n + 2
    let xOff := n + 2 + b n
    setPrefixGates pOff (b n) j ++
    bvExtractGates (List.range' pOff (b n)) (xOff + j * l n) (n + 1) (l n) ++
    setPrefixGates pOff (b n) j
  let gatesFn (n : ℕ) : List DualOracleGateCode :=
    ((List.range (k n)).flatMap (chunkGates n)) ++
    [.extQuery (List.range' (n + 2 + b n) (L n)) n]
  -- Poly-time computability of `setPrefixGates`, `chunkGates`, and `gatesFn`.
  have hsetPref_pt : ComputableInPolyTime
      (fun u : (ℕ × ℕ) × ℕ => setPrefixGates u.1.1 u.1.2 u.2)
      (encPair (encPair encUnary encUnary) encUnary) (encList DualOracleGateCode.enc) := by
    have hpOff : ComputableInPolyTime (fun u : (ℕ × ℕ) × ℕ => u.1.1)
        (encPair (encPair encUnary encUnary) encUnary) encUnary :=
      (ComputableInPolyTime.fst encUnary encUnary).comp
        (ComputableInPolyTime.fst (encPair encUnary encUnary) encUnary)
    have hb_u : ComputableInPolyTime (fun u : (ℕ × ℕ) × ℕ => u.1.2)
        (encPair (encPair encUnary encUnary) encUnary) encUnary :=
      (ComputableInPolyTime.snd encUnary encUnary).comp
        (ComputableInPolyTime.fst (encPair encUnary encUnary) encUnary)
    have hj_u := ComputableInPolyTime.snd (encPair encUnary encUnary) encUnary
    have hbw := binaryWord_polyTime hb_u (ComputableInPolyTime.unary_to_binary.comp hj_u)
    have hrange := ComputableInPolyTime.range.comp hb_u
    have hstep : ComputableInPolyTime
        (fun v : ((ℕ × ℕ) × ℕ) × ℕ =>
          if (binaryWord v.1.1.2 v.1.2).getD v.2 false then
            [DualOracleGateCode.elem (false, v.1.1.1 + v.2, [])]
          else [])
        (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary)
        (encList DualOracleGateCode.enc) := by
      have hcond := ComputableInPolyTime.bitsGetDWithInput
        (hbw.comp (ComputableInPolyTime.fst
          (encPair (encPair encUnary encUnary) encUnary) encUnary))
        (ComputableInPolyTime.snd (encPair (encPair encUnary encUnary) encUnary) encUnary) false
      have hwire := ComputableInPolyTime.unary_add'
        (hpOff.comp (ComputableInPolyTime.fst
          (encPair (encPair encUnary encUnary) encUnary) encUnary))
        (ComputableInPolyTime.snd (encPair (encPair encUnary encUnary) encUnary) encUnary)
      have hgate := DualOracleGateCode.computableInPolyTime_elem
        ((ComputableInPolyTime.const false).prod (hwire.prod (.const [])))
      have hsing := (ComputableInPolyTime.cons DualOracleGateCode.enc).comp (hgate.prod (.const []))
      exact ComputableInPolyTime.ite hcond hsing (.const [])
    refine (ComputableInPolyTime.flatMapWithInput
      (f := fun (u : (ℕ × ℕ) × ℕ) (i : ℕ) =>
        if (binaryWord u.1.2 u.2).getD i false then
          [DualOracleGateCode.elem (false, u.1.1 + i, [])]
        else [])
      hrange hstep).of_enc_eq fun u => ?_
    congr 1
    dsimp only [setPrefixGates, Function.comp_apply]
    induction List.range u.1.2 with
    | nil => rfl
    | cons i is ih =>
      simp only [List.filterMap_cons, List.flatMap_cons]
      split_ifs <;> simp only [List.nil_append, List.singleton_append, ih]
  have hrange'_pt : ComputableInPolyTime (fun p : ℕ × ℕ => List.range' p.1 p.2)
      (encPair encUnary encUnary) (encList encUnary) := by
    have hs := ComputableInPolyTime.fst encUnary encUnary
    have hm := ComputableInPolyTime.snd encUnary encUnary
    have hadd : ComputableInPolyTime (fun v : (ℕ × ℕ) × ℕ => v.1.1 + v.2)
        (encPair (encPair encUnary encUnary) encUnary) encUnary :=
      (ComputableInPolyTime.unary_add'
        (hs.comp (ComputableInPolyTime.fst (encPair encUnary encUnary) encUnary))
        (ComputableInPolyTime.snd (encPair encUnary encUnary) encUnary)).of_enc_eq fun _ => rfl
    refine (ComputableInPolyTime.mapWithInput (f := fun (p : ℕ × ℕ) (i : ℕ) => p.1 + i)
      (ComputableInPolyTime.range.comp hm) hadd).of_enc_eq fun p => ?_
    congr 1; dsimp only [Function.comp_apply]
    exact List.ext_getElem (by simp) fun i hi _ => by simp
  have hchunk_pt : ComputableInPolyTime (fun p : ℕ × ℕ => chunkGates p.1 p.2)
      (encPair encUnary encUnary) (encList DualOracleGateCode.enc) := by
    have hn := ComputableInPolyTime.fst encUnary encUnary
    have hj := ComputableInPolyTime.snd encUnary encUnary
    have hpOff := ComputableInPolyTime.unary_add' hn (.const 2)
    have hbn := hb_pt.comp hn
    have hln := hl_pt.comp hn
    have hxOff := ComputableInPolyTime.unary_add' hpOff hbn
    have hqOff := ComputableInPolyTime.unary_add' hxOff (ComputableInPolyTime.unary_mul' hj hln)
    have htW := ComputableInPolyTime.unary_add' hn (.const 1)
    have hsp := hsetPref_pt.comp ((hpOff.prod hbn).prod hj)
    have hprefW := hrange'_pt.comp (hpOff.prod hbn)
    have hqW := hrange'_pt.comp (hqOff.prod hln)
    have hH := (ComputableInPolyTime.map (DualOracleGateCode.computableInPolyTime_elem .id')).comp
      (computableInPolyTime_hadamardCodes hqOff hln)
    have hX := DualOracleGateCode.computableInPolyTime_elem
      ((ComputableInPolyTime.const false).prod (htW.prod (.const [])))
    have hH1 := DualOracleGateCode.computableInPolyTime_elem
      ((ComputableInPolyTime.const true).prod (htW.prod (.const [])))
    have hQ := DualOracleGateCode.computableInPolyTime_proofQuery
      ((ComputableInPolyTime.listAppend encUnary).comp (hprefW.prod hqW)) htW
    have hlistApp := @ComputableInPolyTime.listAppend _ DualOracleGateCode.enc
    have hcons := @ComputableInPolyTime.cons _ DualOracleGateCode.enc
    have hbv : ComputableInPolyTime
        (fun p : ℕ × ℕ => bvExtractGates (List.range' (p.1 + 2) (b p.1))
          (p.1 + 2 + b p.1 + p.2 * l p.1) (p.1 + 1) (l p.1))
        (encPair encUnary encUnary) (encList DualOracleGateCode.enc) := by
      have h1 := hcons.comp (hX.prod (hcons.comp (hH1.prod (.const []))))
      have h2 := hcons.comp (hQ.prod (.const []))
      have h3 := hcons.comp (hH1.prod (hcons.comp (hX.prod (.const []))))
      exact (hlistApp.comp ((hlistApp.comp ((hlistApp.comp ((hlistApp.comp
        (hH.prod h1)).prod h2)).prod hH)).prod h3)).of_enc_eq fun _ => rfl
    exact (hlistApp.comp ((hlistApp.comp (hsp.prod hbv)).prod hsp)).of_enc_eq fun _ => rfl
  have hgates_pt : ComputableInPolyTime gatesFn encUnary (encList DualOracleGateCode.enc) := by
    have hbody := ComputableInPolyTime.flatMapWithInput
      (ComputableInPolyTime.range.comp hk_pt) hchunk_pt
    have hxOff := ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add' .id' (.const 2)) hb_pt
    have haddr := hrange'_pt.comp (hxOff.prod hL_pt)
    have hfinal := DualOracleGateCode.computableInPolyTime_extQuery haddr .id'
    have hsing := (ComputableInPolyTime.cons DualOracleGateCode.enc).comp (hfinal.prod (.const []))
    exact ((ComputableInPolyTime.listAppend DualOracleGateCode.enc).comp
      (hbody.prod hsing)).of_enc_eq fun _ => rfl
  have hV_wf (n : ℕ) : ∀ g ∈ gatesFn n, g.WellFormed (widthFn n) := by
    intro g hg
    rcases List.mem_append.mp hg with h1 | h2
    · obtain ⟨j, hj, hgj⟩ := List.mem_flatMap.mp h1
      have hjk : j < k n := List.mem_range.mp hj
      have hjl : j * l n + l n ≤ L n := by
        dsimp only [L]
        calc j * l n + l n = (j + 1) * l n := by ring
          _ ≤ k n * l n := Nat.mul_le_mul_right (l n) hjk
      rcases List.mem_append.mp hgj with h12 | h3
      · rcases List.mem_append.mp h12 with ha | hbv
        · exact wellFormed_setPrefixGates (by dsimp only [widthFn]; omega) g ha
        · exact wellFormed_bvExtractGates List.nodup_range'
            (fun i hi => by
              obtain ⟨j, hj, heq⟩ := List.mem_range'.mp hi; dsimp only [widthFn]; omega)
            (fun i hi => by obtain ⟨j, hj, heq⟩ := List.mem_range'.mp hi; omega)
            (fun hi => by obtain ⟨j, hj, heq⟩ := List.mem_range'.mp hi; omega)
            (by dsimp only [widthFn]; omega)
            (by dsimp only [widthFn]; omega)
            (by omega) g hbv
      · exact wellFormed_setPrefixGates (by dsimp only [widthFn]; omega) g h3
    · rw [List.mem_singleton.mp h2]
      refine ⟨?_, ?_⟩
      · rw [List.nodup_cons]
        exact ⟨fun h => by obtain ⟨j, hj, heq⟩ := List.mem_range'.mp h; omega, List.nodup_range'⟩
      · intro i hi
        rcases List.mem_cons.mp hi with rfl | hi
        · dsimp only [widthFn]; omega
        · obtain ⟨j, hj, heq⟩ := List.mem_range'.mp hi; dsimp only [widthFn]; omega
  let V : UniformDualOracleCircuit := {
    width := widthFn
    outStart := fun n => n
    outLen := fun _ => 1
    gates := gatesFn
    computableInPolyTime_width :=
      ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_add' .id' (.const 2)) hb_pt) hL_pt
    computableInPolyTime_outStart := .id'
    computableInPolyTime_outLen := .const 1
    computableInPolyTime_gates := hgates_pt
    le_width := fun n => by dsimp only [widthFn]; omega
    out_le_width := fun n => by dsimp only [widthFn]; omega
    width_pos := fun n => by dsimp only [widthFn]; omega
    wellFormed := hV_wf
  }
  have hV_pq : V.ProofQueryBound (fun n => (Nat.clog 2 (n + 1)) ^ c) := fun n => by
    dsimp only [V, gatesFn]
    rw [DualOracleGateCode.proofQueryCount_append]
    have hfinal : DualOracleGateCode.proofQueryCount
        [.extQuery (List.range' (n + 2 + b n) (L n)) n] = 0 := by
      simp
    have hflat : ∀ (js : List ℕ),
        DualOracleGateCode.proofQueryCount (js.flatMap (chunkGates n)) = js.length := by
      intro js
      induction js with
      | nil => simp
      | cons j js ih =>
        rw [List.flatMap_cons, DualOracleGateCode.proofQueryCount_append, ih, List.length_cons]
        dsimp only [chunkGates]
        rw [DualOracleGateCode.proofQueryCount_append, DualOracleGateCode.proofQueryCount_append,
          proofQueryCount_setPrefixGates, proofQueryCount_bvExtractGates]
        omega
    rw [hfinal, hflat, List.length_range, add_zero]
  refine Set.mem_iUnion.mpr ⟨p_proof, V, hV_pq, fun _ => by norm_num, ?_, ?_⟩
  · -- Completeness: given `w ∈ O` with `w.length = L n`, concatenate `k n` BV truth-table chunks.
    intro x ⟨hx0, w, hwO, hwlen⟩
    let n := x.length
    have hwlen' : w.length = L n := hwlen.trans (hL_eq n).symm
    let chunkStr (j : ℕ) : Fin (l n) → Bool := fun i => w.getD (j * l n + i.1) false
    let yRaw : List Bool := (List.range (k n)).flatMap fun j => bvProofChunk (chunkStr j)
    have hyRaw_len : yRaw.length = k n * 2 ^ l n := by
      simp [yRaw, List.length_flatMap, List.map_const', List.sum_replicate, smul_eq_mul]
    let y : List Bool := yRaw ++ List.replicate (p_proof.eval n - yRaw.length) false
    have hy_len : y.length = p_proof.eval n := by
      simp only [y, List.length_append, List.length_replicate]
      have := hp_ge n; omega
    refine ⟨y, hy_len, ?_⟩
    -- Prove `y` encodes `chunkStr j` at offset `j * 2^(l n)` for every `j < k n`.
    have hy_chunk (j : ℕ) (hj : j < k n) (a : Fin (l n) → Bool) :
        y.getD (j * 2 ^ l n + binaryValue (List.ofFn a)) false = chunkStr j ⬝ᵥ a := by
      have ha_lt : binaryValue (List.ofFn a) < 2 ^ l n := by
        simpa [List.length_ofFn] using binaryValue_lt_two_pow (List.ofFn a)
      have hidx_lt : j * 2 ^ l n + binaryValue (List.ofFn a) < yRaw.length := by
        rw [hyRaw_len]
        have h1 : (j + 1) * 2 ^ l n ≤ k n * 2 ^ l n := Nat.mul_le_mul_right _ hj
        have h2 : j * 2 ^ l n + 2 ^ l n = (j + 1) * 2 ^ l n := by ring
        omega
      dsimp only [y]
      rw [getD_eq_getElem_lt _ _ _ (by simp; omega), List.getElem_append_left hidx_lt]
      have hsplit : List.range (k n) =
          List.range j ++ j :: (List.range' (j + 1) (k n - j - 1)) := by
        refine List.ext_getElem (by simp; omega) fun i hi _ => ?_
        rw [List.getElem_range]
        by_cases hij : i < j
        · rw [List.getElem_append_left (by simp [hij]), List.getElem_range]
        · rw [List.getElem_append_right (by simp; omega)]
          by_cases heq : i = j
          · subst heq; simp
          · have hpos : i - (List.range j).length = (i - j - 1) + 1 := by simp; omega
            simp only [hpos, List.getElem_cons_succ, List.getElem_range']
            omega
      have hyRaw_eq : yRaw =
          ((List.range j).flatMap fun i => bvProofChunk (chunkStr i)) ++
            bvProofChunk (chunkStr j) ++
            ((List.range' (j + 1) (k n - j - 1)).flatMap fun i => bvProofChunk (chunkStr i)) := by
        dsimp only [yRaw]; rw [hsplit]
        simp [List.flatMap_append, List.flatMap_cons, List.append_assoc]
      have hpre_len : ((List.range j).flatMap fun i => bvProofChunk (chunkStr i)).length =
          j * 2 ^ l n := by
        simp [List.length_flatMap, List.map_const', List.sum_replicate, smul_eq_mul]
      have hget : yRaw[j * 2 ^ l n + binaryValue (List.ofFn a)]'hidx_lt =
          (bvProofChunk (chunkStr j)).getD (binaryValue (List.ofFn a)) false := by
        conv_lhs => simp only [hyRaw_eq, List.append_assoc]
        rw [List.getElem_append_right (by omega),
          List.getElem_append_left (by rw [hpre_len]; simp; omega),
          getD_eq_getElem_lt _ _ _ (by simp [ha_lt])]
        congr 1; omega
      rw [hget, getD_bvProofChunk]
    -- Trace state across `r ≤ k n` chunks.
    let xOff := n + 2 + b n
    let stAfter (r : ℕ) : Fin (widthFn n) → Bool := fun idx =>
      if xOff ≤ idx.1 ∧ idx.1 < xOff + r * l n then
        w.getD (idx.1 - xOff) false
      else false
    have hinit : inputState (widthFn n) x = stAfter 0 := by
      funext idx
      simp only [inputState, stAfter, zero_mul, add_zero,
        show ¬ (xOff ≤ idx.1 ∧ idx.1 < xOff) by omega, ↓reduceIte]
      by_cases hi : idx.1 < x.length
      · simp [hi, hx0 x[idx.1] (List.getElem_mem hi)]
      · simp [hi]
    have hchunks (r : ℕ) (hr : r ≤ k n) :
        Circuit.eval (DualOracleGateCode.toCircuit (widthFn n) O y
          ((List.range r).flatMap (chunkGates n))) (ket (stAfter 0)) = ket (stAfter r) := by
      induction r with
      | zero => simp
      | succ r ih =>
        rw [List.range_succ, List.flatMap_append, DualOracleGateCode.toCircuit_append,
          Circuit.eval_append, ih (by omega), List.flatMap_cons, List.flatMap_nil, List.append_nil]
        dsimp only [chunkGates]
        rw [DualOracleGateCode.toCircuit_append, DualOracleGateCode.toCircuit_append,
          Circuit.eval_append, Circuit.eval_append]
        have hb_le_W : n + 2 + b n ≤ widthFn n := by dsimp only [widthFn]; omega
        rw [eval_setPrefixGates_ket hb_le_W]
        set X1 : Fin (widthFn n) → Bool := fun idx =>
          if n + 2 ≤ idx.1 ∧ idx.1 < n + 2 + b n then
            stAfter r idx ^^ (binaryWord (b n) r).getD (idx.1 - (n + 2)) false
          else stAfter r idx
        have hpref_read : (List.range' (n + 2) (b n)).map (readBit X1) = binaryWord (b n) r := by
          have hr_lt_2b : r < 2 ^ b n := by
            have h1 : k n + 1 ≤ 2 ^ b n := Nat.le_pow_clog (by omega) (k n + 1)
            omega
          refine List.ext_getElem (by rw [List.length_map, List.length_range',
            length_binaryWord hr_lt_2b]) fun i hi _ => ?_
          have hib : i < b n := by simpa using hi
          simp only [List.getElem_map, List.getElem_range']
          rw [readBit_of_lt _ (by dsimp only [widthFn]; omega)]
          dsimp only [X1, stAfter]
          have h1 : n + 2 ≤ n + 2 + 1 * i ∧ n + 2 + 1 * i < n + 2 + b n := by omega
          have h2 : ¬ (xOff ≤ n + 2 + 1 * i ∧ n + 2 + 1 * i < xOff + r * l n) := by
            dsimp only [xOff]; omega
          rw [ite_eq_left h1, ite_eq_right h2, Bool.false_xor,
            show n + 2 + 1 * i - (n + 2) = i by omega,
            getD_eq_getElem_lt _ _ _ (by rw [length_binaryWord hr_lt_2b]; exact hib)]
        have hq_le : xOff + r * l n + l n ≤ widthFn n := by
          have h1 : (r + 1) * l n ≤ k n * l n := Nat.mul_le_mul_right (l n) hr
          have h2 : r * l n + l n = (r + 1) * l n := by ring
          dsimp only [widthFn, xOff, L]; omega
        rw [eval_bvExtractGates_ket O y X1 (chunkStr r) List.nodup_range'
          (fun i hi => by obtain ⟨j, hj, heq⟩ := List.mem_range'.mp hi; dsimp only [widthFn]; omega)
          (fun i hi => by obtain ⟨j, hj, heq⟩ := List.mem_range'.mp hi; dsimp only [xOff]; omega)
          (fun hi => by obtain ⟨j, hj, heq⟩ := List.mem_range'.mp hi; omega)
          hq_le (by dsimp only [widthFn]; omega) (by dsimp only [xOff]; omega)
          (fun i => by
            dsimp only [X1, stAfter]
            have hv : (blockEmb (xOff + r * l n) hq_le i : ℕ) = xOff + r * l n + i.1 := by
              simp [blockEmb_apply_val]; omega
            rw [hv]
            have h1 : ¬ (n + 2 ≤ xOff + r * l n + i.1 ∧ xOff + r * l n + i.1 < n + 2 + b n) := by
              dsimp only [xOff]; omega
            have h2 : ¬ (xOff ≤ xOff + r * l n + i.1 ∧ xOff + r * l n + i.1 < xOff + r * l n) := by
              omega
            rw [ite_eq_right h1, ite_eq_right h2])
          (by
            dsimp only [X1, stAfter]
            have h1 : ¬ (n + 2 ≤ n + 1 ∧ n + 1 < n + 2 + b n) := by omega
            have h2 : ¬ (xOff ≤ n + 1 ∧ n + 1 < xOff + r * l n) := by dsimp only [xOff]; omega
            rw [ite_eq_right h1, ite_eq_right h2])
          (fun a => by rw [hpref_read, binaryValue_binaryWord]; exact hy_chunk r (by omega) a)]
        rw [eval_setPrefixGates_ket hb_le_W]
        congr 1; funext idx
        by_cases h1 : n + 2 ≤ idx.1 ∧ idx.1 < n + 2 + b n
        · have h2 : ¬ (xOff + r * l n ≤ idx.1 ∧ idx.1 < xOff + r * l n + l n) := by
            dsimp only [xOff]; omega
          have h3 : ¬ (xOff ≤ idx.1 ∧ idx.1 < xOff + (r + 1) * l n) := by
            dsimp only [xOff]; omega
          have h4 : ¬ (xOff ≤ idx.1 ∧ idx.1 < xOff + r * l n) := by dsimp only [xOff]; omega
          rw [ite_eq_left h1, glue_blockEmb_apply, dite_eq_right h2]
          dsimp only [X1, stAfter]
          rw [ite_eq_left h1, ite_eq_right h4, ite_eq_right h3, Bool.false_xor, Bool.xor_self]
        · rw [ite_eq_right h1, glue_blockEmb_apply]
          by_cases h2 : xOff + r * l n ≤ idx.1 ∧ idx.1 < xOff + r * l n + l n
          · have hmul : (r + 1) * l n = r * l n + l n := by ring
            have h3 : xOff ≤ idx.1 ∧ idx.1 < xOff + (r + 1) * l n := by omega
            rw [dite_eq_left h2]
            dsimp only [stAfter, chunkStr]
            rw [ite_eq_left h3]
            congr 1; dsimp only [xOff] at h2 ⊢; omega
          · rw [dite_eq_right h2]
            dsimp only [X1, stAfter]
            rw [ite_eq_right h1]
            have hmul : (r + 1) * l n = r * l n + l n := by ring
            have hiff : (xOff ≤ idx.1 ∧ idx.1 < xOff + r * l n) ↔
                (xOff ≤ idx.1 ∧ idx.1 < xOff + (r + 1) * l n) := by omega
            simp [hiff]
    -- Final `.extQuery` flips output qubit `n` from `false` to `true` since `w ∈ O`!
    have hn_lt : n < widthFn n := by dsimp only [widthFn]; omega
    have hrun : V.runState O y x = ket (Function.update (stAfter (k n)) ⟨n, hn_lt⟩ true) := by
      rw [UniformDualOracleCircuit.runState_eq_run]
      dsimp only [V, gatesFn, Circuit.run]
      rw [hinit, DualOracleGateCode.toCircuit_append, Circuit.eval_append, hchunks (k n) le_rfl]
      have hwf_q : (n :: List.range' xOff (L n)).Nodup ∧
          ∀ i ∈ n :: List.range' xOff (L n), i < widthFn n := by
        have hmem : DualOracleGateCode.extQuery (List.range' xOff (L n)) n ∈ gatesFn n := by
          simp [gatesFn, xOff]
        exact hV_wf n _ hmem
      rw [DualOracleGateCode.toCircuit_singleton_extQuery _ _ _ _ hwf_q,
        Circuit.eval_cons, Circuit.eval_nil,
        DualOracleGateCode.eval_xorQuery_wireEmb_ket (f := fun s =>
          let _ := Classical.decPred (· ∈ O); decide (s ∈ O))]
      have hread_w : (List.range' xOff (L n)).map (readBit (stAfter (k n))) = w := by
        refine List.ext_getElem
          (by rw [List.length_map, List.length_range', hwlen']) fun i hi _ => ?_
        have hiL : i < L n := by simpa using hi
        simp only [List.getElem_map, List.getElem_range']
        rw [readBit_of_lt _ (by dsimp only [widthFn, xOff]; omega)]
        dsimp only [stAfter]
        have hin : xOff ≤ xOff + 1 * i ∧ xOff + 1 * i < xOff + k n * l n := by
          dsimp only [L] at hiL; omega
        rw [ite_eq_left hin, show xOff + 1 * i - xOff = i by omega,
          getD_eq_getElem_lt _ _ _ (by omega)]
      have hout0 : stAfter (k n) ⟨n, hwf_q.2 n (List.mem_cons_self ..)⟩ = false := by
        dsimp only [stAfter]
        have : ¬ (xOff ≤ n ∧ n < xOff + k n * l n) := by dsimp only [xOff]; omega
        simp [this]
      congr 1
      rw [hout0, hread_w]
      simp [hwO]
    have hacc1 : V.acceptProb O y x = 1 := by
      rw [UniformDualOracleCircuit.acceptProb_eq_measureProb]
      rw [hrun, measureProb_ket]
      have hmem : Function.update (stAfter (k n)) ⟨n, hn_lt⟩ true ∈
          onesAt (V.width x.length) [V.outStart x.length] := by
        simp only [onesAt, V, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_singleton,
          forall_eq]
        exact ⟨hn_lt, by
          change Function.update (stAfter (k n)) ⟨n, hn_lt⟩ true ⟨n, hn_lt⟩ = true
          rw [Function.update_self]⟩
      simp [hmem]
    linarith
  · -- Soundness: if no string of length `L n` is in `O`, then `outWire = n` is never flipped!
    intro x ⟨hx0, hnoO⟩ y _
    let n := x.length
    let xOff := n + 2 + b n
    have hn_lt : n < widthFn n := by dsimp only [widthFn]; omega
    have hpre_zero : ∀ ψ : Qubits (widthFn n),
        (∀ z : Fin (widthFn n) → Bool, z ⟨n, hn_lt⟩ = true → ψ.ofLp z = 0) →
        ∀ cs : List DualOracleGateCode,
          (∀ g ∈ cs, g.WellFormed (widthFn n)) →
          (∀ g ∈ cs, match g with
            | .elem (_, t, _) => t ≠ n
            | .proofQuery _ t => t ≠ n
            | .extQuery _ t => t ≠ n) →
          ∀ z : Fin (widthFn n) → Bool, z ⟨n, hn_lt⟩ = true →
            (Circuit.eval (DualOracleGateCode.toCircuit (widthFn n) O y cs) ψ).ofLp z = 0 := by
      intro ψ hψ cs hcs hne
      induction cs generalizing ψ with
      | nil => intro z hz; simpa using hψ z hz
      | cons g cs ih =>
        rw [DualOracleGateCode.toCircuit_cons, Circuit.eval_append]
        have hg := hcs g (List.mem_cons_self ..)
        have hgn := hne g (List.mem_cons_self ..)
        refine ih _ ?_ (fun g' hg' => hcs g' (List.mem_cons_of_mem _ hg'))
          (fun g' hg' => hne g' (List.mem_cons_of_mem _ hg'))
        have hdecomp : ψ = ∑ z ∈ Finset.univ.filter (fun z : Fin (widthFn n) → Bool =>
            z ⟨n, hn_lt⟩ = false), (ψ.ofLp z) • ket z := by
          ext u
          simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
            ket_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
          by_cases hu : u ⟨n, hn_lt⟩ = false
          · rw [Finset.sum_eq_single u]
            · simp
            · intro z _ hzu; simp [Ne.symm hzu]
            · intro h; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩) h
          · have hut : u ⟨n, hn_lt⟩ = true := by
              cases h : u ⟨n, hn_lt⟩ <;> simp_all
            rw [hψ u hut]
            symm
            exact Finset.sum_eq_zero fun z hz => by
              have hzf := (Finset.mem_filter.mp hz).2
              have hne_zu : u ≠ z := fun heq => by rw [heq, hzf] at hut; cases hut
              simp [hne_zu]
        intro z hz
        rw [hdecomp, map_sum, WithLp.ofLp_sum, Finset.sum_apply]
        refine Finset.sum_eq_zero fun u hu => ?_
        rw [map_smul, WithLp.ofLp_smul, Pi.smul_apply]
        have huf : u ⟨n, hn_lt⟩ = false := (Finset.mem_filter.mp hu).2
        have h0 : (Circuit.eval (DualOracleGateCode.toCircuit (widthFn n) O y [g]) (ket u)).ofLp z =
            0 := by
          cases g with
          | elem c =>
            rcases c with ⟨isH, t, ctrls⟩
            have htn : t ≠ n := hgn
            rw [show [DualOracleGateCode.elem (isH, t, ctrls)] =
                [(isH, t, ctrls)].map .elem from rfl, DualOracleGateCode.toCircuit_map_elem]
            obtain ⟨pg, hpg⟩ : ∃ pg,
                GateCode.toPlacedGate? (widthFn n) (isH, t, ctrls) = some pg :=
              Option.isSome_iff_exists.mp (GateCode.isSome_toPlacedGate?_iff.mpr hg)
            have hC : Circuit.ofCodes (widthFn n) [(isH, t, ctrls)] = [pg] := by
              simp [Circuit.ofCodes, hpg]
            rw [hC, Circuit.eval_cons, Circuit.eval_nil]
            cases isH
            · have ht_lt : t < widthFn n := hg.2.2 t (List.mem_cons_self ..)
              rw [GateCode.eval_toPlacedGate_ket hpg ht_lt u, ket_apply]
              have hne_z : ∀ val : Bool, z ≠ Function.update u ⟨t, ht_lt⟩ val := fun val heq => by
                have := congrFun heq ⟨n, hn_lt⟩
                rw [Function.update_of_ne (fun h => htn (congrArg Fin.val h.symm)),
                  huf, hz] at this
                cases this
              simp [hne_z]
            · have ht_lt : t < widthFn n := hg.1
              have hcnil : ctrls = [] := hg.2
              subst hcnil
              rw [GateCode.eval_toPlacedGate_hadamard_ket hpg ht_lt u, WithLp.ofLp_sum,
                Finset.sum_apply]
              refine Finset.sum_eq_zero fun c _ => ?_
              rw [WithLp.ofLp_smul, Pi.smul_apply, ket_apply]
              have hne_z : z ≠ Function.update u ⟨t, ht_lt⟩ c := fun heq => by
                have := congrFun heq ⟨n, hn_lt⟩
                rw [Function.update_of_ne (fun h => htn (congrArg Fin.val h.symm)),
                  huf, hz] at this
                cases this
              simp [hne_z]
          | proofQuery as t =>
            have htn : t ≠ n := hgn
            have hg' : (t :: as).Nodup ∧ ∀ i ∈ t :: as, i < widthFn n := hg
            rw [DualOracleGateCode.toCircuit_singleton_proofQuery _ _ as t hg',
              Circuit.eval_cons, Circuit.eval_nil,
              DualOracleGateCode.eval_xorQuery_wireEmb_ket (f := fun w =>
                y.getD (binaryValue w) false), ket_apply]
            have hne_z : ∀ val : Bool,
                z ≠ Function.update u ⟨t, hg'.2 t (List.mem_cons_self ..)⟩ val :=
              fun val heq => by
                have := congrFun heq ⟨n, hn_lt⟩
                rw [Function.update_of_ne (fun h => htn (congrArg Fin.val h.symm)), huf, hz] at this
                cases this
            simp [hne_z]
          | extQuery as t =>
            have htn : t ≠ n := hgn
            have hg' : (t :: as).Nodup ∧ ∀ i ∈ t :: as, i < widthFn n := hg
            rw [DualOracleGateCode.toCircuit_singleton_extQuery _ _ as t hg',
              Circuit.eval_cons, Circuit.eval_nil,
              DualOracleGateCode.eval_xorQuery_wireEmb_ket (f := fun s =>
                let _ := Classical.decPred (· ∈ O); decide (s ∈ O)), ket_apply]
            have hne_z : ∀ val : Bool,
                z ≠ Function.update u ⟨t, hg'.2 t (List.mem_cons_self ..)⟩ val :=
              fun val heq => by
                have := congrFun heq ⟨n, hn_lt⟩
                rw [Function.update_of_ne (fun h => htn (congrArg Fin.val h.symm)), huf, hz] at this
                cases this
            simp [hne_z]
        rw [h0, smul_eq_mul, mul_zero]
    have hloop_ne : ∀ g ∈ (List.range (k n)).flatMap (chunkGates n),
        match g with
        | .elem (_, t, _) => t ≠ n
        | .proofQuery _ t => t ≠ n
        | .extQuery _ t => t ≠ n := by
      intro g hg
      obtain ⟨j, _, hgj⟩ := List.mem_flatMap.mp hg
      dsimp only [chunkGates] at hgj
      have hsp_ne : ∀ g' ∈ setPrefixGates (n + 2) (b n) j,
          match g' with
          | .elem (_, t, _) => t ≠ n
          | .proofQuery _ t => t ≠ n
          | .extQuery _ t => t ≠ n := by
        intro g' hg'
        obtain ⟨i, _, hi⟩ := List.mem_filterMap.mp hg'
        split_ifs at hi
        cases hi; dsimp only; omega
      rcases List.mem_append.mp hgj with h12 | h3
      · rcases List.mem_append.mp h12 with h1 | hbv
        · exact hsp_ne g h1
        · simp only [bvExtractGates, List.mem_append, List.mem_map, List.mem_cons,
            List.not_mem_nil, or_false] at hbv
          rcases hbv with ((((⟨c, hc, rfl⟩ | (rfl | rfl)) | rfl) | ⟨c, hc, rfl⟩) | (rfl | rfl))
          · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc; dsimp only; omega
          · dsimp only; omega
          · dsimp only; omega
          · dsimp only; omega
          · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc; dsimp only; omega
          · dsimp only; omega
          · dsimp only; omega
      · exact hsp_ne g h3
    have hfinal_id : ∀ ψ : Qubits (widthFn n),
        Circuit.eval (DualOracleGateCode.toCircuit (widthFn n) O y
          [.extQuery (List.range' xOff (L n)) n]) ψ = ψ := by
      intro ψ
      have hwf_q : (n :: List.range' xOff (L n)).Nodup ∧
          ∀ i ∈ n :: List.range' xOff (L n), i < widthFn n := by
        have hmem : DualOracleGateCode.extQuery (List.range' xOff (L n)) n ∈ gatesFn n := by
          simp [gatesFn, xOff]
        exact hV_wf n _ hmem
      have hdecomp : ψ = ∑ z : Fin (widthFn n) → Bool, (ψ.ofLp z) • ket z := by
        ext u; simp [ket_apply, Finset.sum_apply]
      conv_lhs => rw [hdecomp, map_sum]
      conv_rhs => rw [hdecomp]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [map_smul]
      congr 1
      rw [DualOracleGateCode.toCircuit_singleton_extQuery _ _ _ _ hwf_q,
        Circuit.eval_cons, Circuit.eval_nil,
        DualOracleGateCode.eval_xorQuery_wireEmb_ket (f := fun s =>
          let _ := Classical.decPred (· ∈ O); decide (s ∈ O))]
      have hnot : (List.range' xOff (L n)).map (readBit z) ∉ O := fun hmem =>
        hnoO _ hmem (by rw [List.length_map, List.length_range', hL_eq n])
      simp [hnot]
    have hacc0 : V.acceptProb O y x = 0 := by
      rw [UniformDualOracleCircuit.acceptProb_eq_measureProb]; unfold measureProb
      refine Finset.sum_eq_zero fun z hz => ?_
      have hzt : z ⟨n, hn_lt⟩ = true := by
        have h1 : ∃ h : n < widthFn n, z ⟨n, h⟩ = true := by
          simpa [V, n] using (Finset.mem_filter.mp hz).2
        exact h1.choose_spec
      have h0 : (V.runState O y x).ofLp z = 0 := by
        rw [UniformDualOracleCircuit.runState_eq_run]
        dsimp only [V, gatesFn, Circuit.run]
        rw [DualOracleGateCode.toCircuit_append, Circuit.eval_append, hfinal_id]
        exact hpre_zero (ket (inputState (widthFn n) x)) (fun u hu => by
          rw [ket_apply]
          have hne : u ≠ inputState (widthFn n) x := fun heq => by
            have hval := congrFun heq ⟨n, hn_lt⟩
            rw [hu] at hval
            simp [inputState, n] at hval
          simp [hne]) _ (fun g hg => hV_wf n g (List.mem_append_left _ hg)) hloop_ne z hzt
      rw [h0, norm_zero, zero_pow (by norm_num)]
    linarith

end Papers.arxiv_2411_00946
