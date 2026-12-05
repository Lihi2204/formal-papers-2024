module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Bouaziz--Ermann, Garazi Muguruza,
   "Quantum Pseudorandomness Cannot Be Shrunk In a Black-Box Way", arXiv:2402.13324,
   https://arxiv.org/abs/2402.13324. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
public import Papers.arxiv_2402_13324.Concentration
public import Papers.arxiv_2402_13324.Defs

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.ListCollision
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder

/-!
# Compositional QPT Algorithm Combinators

Polynomial-time uniform combinators for hybrid quantum oracle algorithms (`QPTAlgorithm`) and
pure-state generators (`QPTStateGenerator`):

* `maxUpTo`: polynomial-time prefix maximum of a unary-polytime schedule.
* `sanitizeOp`: replaces malformed gates, oracle wire lists, or out-of-range measurements by
  `.noop`, enabling register-width embedding (`stepBranch_sanitizeOp_embedState`) without extra
  well-formedness hypotheses.
* `runSteps` and `resetOp`: generic transcript-driven step evaluator and computational-basis
  measure-and-reset subroutine (`runSteps_resetOp_full`, `runSteps_resetOp_embedState`).
* `measureInputThenRun`: measure and reset `qWidth` quantum input qubits, then run a classical-input
  `QPTAlgorithm` on `(x, measuredBits)` (`acceptProb_measureInputThenRun`).
* `repeatCall` and `amplifyBQP`: `R(n)` independent reset repetitions of a classical-input
  `QPTAlgorithm`, with exact i.i.d. distribution and exponential majority-vote error reduction
  (`amplifyBQP_yes`, `amplifyBQP_no`).
* `seqTwoCalls`: two sequential classical-input `QPTAlgorithm` calls with reset (`outputPMF` equals
  exact `PMF.bind`).
* `adaptiveBitLoop`: `R(n)` adaptive single-bit-returning calls to a classical-input `QPTAlgorithm`
  with reset (`classicalOutputPMF_adaptiveBitLoop`), supporting Algorithm 2 prefix search.
* `singleSampleGen`: compiles any `QPTStateGenerator` into a classical-input `QPTAlgorithm`
  sampling a computational-basis outcome from `|φ_k⟩` (`classicalOutputPMF_singleSampleGen`).
-/

public section

namespace Papers.arxiv_2402_13324

open Cslib.Quantum Turing.MultiTapeTM Finset
open scoped NNReal BigOperators

/-! ### Prefix maximum of a unary-polytime function -/

/-- Maximum of `f k` over `0 ≤ k ≤ n`. -/
def maxUpTo (f : ℕ → ℕ) (n : ℕ) : ℕ :=
  (List.range (n + 1)).foldl (fun acc k => max acc (f k)) 0

private theorem foldl_max_ge_init (f : ℕ → ℕ) (l : List ℕ) (a : ℕ) :
    a ≤ l.foldl (fun acc k => max acc (f k)) a := by
  induction l generalizing a with
  | nil => exact le_rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    exact (le_max_left a (f x)).trans (ih _)

private theorem foldl_max_ge_mem (f : ℕ → ℕ) (l : List ℕ) (a : ℕ) {k : ℕ} (hk : k ∈ l) :
    f k ≤ l.foldl (fun acc j => max acc (f j)) a := by
  induction l generalizing a with
  | nil => simp at hk
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hk with rfl | hmem
    · exact (le_max_right a (f k)).trans (foldl_max_ge_init f xs _)
    · exact ih _ hmem

private theorem foldl_max_le (f : ℕ → ℕ) (l : List ℕ) (a B : ℕ) (ha : a ≤ B)
    (hl : ∀ k ∈ l, f k ≤ B) :
    l.foldl (fun acc j => max acc (f j)) a ≤ B := by
  induction l generalizing a with
  | nil => exact ha
  | cons x xs ih =>
    simp only [List.foldl_cons]
    exact ih _ (max_le ha (hl x List.mem_cons_self)) fun k hk =>
      hl k (List.mem_cons_of_mem x hk)

theorem le_maxUpTo (f : ℕ → ℕ) {k n : ℕ} (h : k ≤ n) : f k ≤ maxUpTo f n :=
  foldl_max_ge_mem f (List.range (n + 1)) 0 (List.mem_range.mpr (by omega))

theorem maxUpTo_mono (f : ℕ → ℕ) {a b : ℕ} (h : a ≤ b) : maxUpTo f a ≤ maxUpTo f b :=
  foldl_max_le f (List.range (a + 1)) 0 (maxUpTo f b) (Nat.zero_le _) fun k hk =>
    le_maxUpTo f (by have := List.mem_range.mp hk; omega)

@[fun_prop]
theorem computableInPolyTime_maxUpTo {f : ℕ → ℕ}
    (hf : ComputableInPolyTime f encUnary encUnary) :
    ComputableInPolyTime (maxUpTo f) encUnary encUnary := by
  obtain ⟨c, d, hbound⟩ := hf.polyBounded.exists_le
  have hbound' : ∀ k, f k ≤ c * (k + 1) ^ d := by
    intro k
    simpa [encUnary_apply] using hbound k
  have hstep : ComputableInPolyTime (fun p : ℕ × ℕ => max p.1 (f p.2))
      (encPair encUnary encUnary) encUnary := by
    have h1 : ComputableInPolyTime (fun p : ℕ × ℕ => if p.1 ≤ f p.2 then f p.2 else p.1)
        (encPair encUnary encUnary) encUnary := by
      have hf2 : ComputableInPolyTime (fun p : ℕ × ℕ => f p.2)
          (encPair encUnary encUnary) encUnary := hf.comp (ComputableInPolyTime.snd _ _)
      have hp1 : ComputableInPolyTime (fun p : ℕ × ℕ => p.1)
          (encPair encUnary encUnary) encUnary := ComputableInPolyTime.fst _ _
      exact ComputableInPolyTime.ite_decide
        (ComputableInPolyTime.unary_le.comp (hp1.prod hf2)) hf2 hp1
    refine h1.of_enc_eq fun p => ?_
    by_cases h : p.1 ≤ f p.2
    · simp [h]
    · simp [h, max_eq_left (Nat.le_of_not_ge h)]
  have hB : PolyBounded (fun n : ℕ => (encUnary n).length) (fun n => c * (n + 1) ^ d) := by
    refine ⟨fun n => c * (n + 1) ^ d, by fun_prop, fun n => ?_⟩
    simp [encUnary_apply]
  unfold maxUpTo
  refine ComputableInPolyTime.foldl' (encA := encUnary) (encB := encUnary)
    (encL := encList encUnary)
    (list := fun n => List.range (n + 1))
    (init := fun _ => 0)
    (step := fun acc k => max acc (f k))
    (by fun_prop) (ComputableInPolyTime.const 0) hstep hB fun n i _ => ?_
  simp only [encUnary_apply, List.length_replicate]
  refine foldl_max_le f ((List.range (n + 1)).take i) 0 (c * (n + 1) ^ d) (Nat.zero_le _) ?_
  intro k hk
  have hk' : k < n + 1 := List.mem_range.mp (List.mem_of_mem_take hk)
  exact (hbound' k).trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) d))

/-! ### Operation sanitization for register-width embedding -/

/-- Decidable Boolean check for `PhaseGateCode.WellFormed w g`. -/
def isWellFormedPhaseGateBool (w : ℕ) (g : PhaseGateCode) : Bool :=
  let flag := g.1
  let hflag := g.2.1
  let t := g.2.2.1
  let cs := g.2.2.2
  if !flag then
    if hflag then
      decide (cs.length = 0) && decide (t < w)
    else
      (decide (cs.length = 0) && decide (t < w)) ||
      (decide (cs.length = 1) && decide (cs.getD 0 0 < w) && decide (t < w) &&
        decide (cs.getD 0 0 ≠ t)) ||
      (decide (cs.length = 2) && decide (cs.getD 0 0 < w) && decide (cs.getD 1 0 < w) &&
        decide (t < w) && decide (cs.getD 0 0 ≠ cs.getD 1 0) &&
        decide (cs.getD 0 0 ≠ t) && decide (cs.getD 1 0 ≠ t))
  else
    (decide (cs.length = 0) && decide (t < w)) ||
    (decide (cs.length = 1) && decide (cs.getD 0 0 < w) && decide (t < w) &&
      decide (cs.getD 0 0 ≠ t))

theorem isWellFormedPhaseGateBool_iff (w : ℕ) (g : PhaseGateCode) :
    isWellFormedPhaseGateBool w g = true ↔ g.WellFormed w := by
  rcases g with ⟨flag, hflag, t, cs⟩
  cases flag
  · cases hflag
    · rcases cs with _ | ⟨c₁, _ | ⟨c₂, _ | ⟨c₃, rest⟩⟩⟩
      · simp [isWellFormedPhaseGateBool, PhaseGateCode.WellFormed, GateCode.WellFormed]
      · simp only [isWellFormedPhaseGateBool, PhaseGateCode.WellFormed, GateCode.WellFormed,
          Bool.not_false, ↓reduceIte, List.length_cons, List.length_nil, Nat.zero_add,
          List.getD_cons_zero, List.nodup_cons, List.nodup_nil,
          List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        constructor <;> intro h <;> simp_all [ne_comm]
      · simp only [isWellFormedPhaseGateBool, PhaseGateCode.WellFormed, GateCode.WellFormed,
          Bool.not_false, ↓reduceIte, List.length_cons, List.length_nil, Nat.zero_add,
          List.getD_cons_zero, List.getD_cons_succ, List.nodup_cons, List.mem_cons,
          List.nodup_nil, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        constructor <;> intro h <;> simp_all [ne_comm]
      · simp [isWellFormedPhaseGateBool, PhaseGateCode.WellFormed, GateCode.WellFormed]
    · rcases cs with _ | ⟨c, rest⟩
      · simp [isWellFormedPhaseGateBool, PhaseGateCode.WellFormed, GateCode.WellFormed]
      · simp [isWellFormedPhaseGateBool, PhaseGateCode.WellFormed, GateCode.WellFormed]
  · rcases cs with _ | ⟨c, _ | ⟨c₂, rest⟩⟩
    · simp [isWellFormedPhaseGateBool, PhaseGateCode.WellFormed]
    · simp only [isWellFormedPhaseGateBool, PhaseGateCode.WellFormed, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil, Nat.zero_add,
        List.getD_cons_zero, List.nodup_cons, List.nodup_nil,
        List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      constructor <;> intro h <;> simp_all [ne_comm]
    · simp [isWellFormedPhaseGateBool, PhaseGateCode.WellFormed]

/-- Decidable Boolean check that an oracle wire list has no duplicates and all entries `< w`. -/
def isValidOracleWires (w : ℕ) (ws : List ℕ) : Bool :=
  !Cslib.hasDistinctCollision ws.zipIdx && ws.all (fun i => decide (i < w))

theorem isValidOracleWires_iff (w : ℕ) (ws : List ℕ) :
    isValidOracleWires w ws = true ↔ ws.Nodup ∧ ∀ i ∈ ws, i < w := by
  unfold isValidOracleWires Cslib.hasDistinctCollision
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, List.all_eq_true,
    decide_eq_true_eq, List.any_eq_true, not_exists, not_and, beq_iff_eq, bne_iff_ne]
  constructor
  · rintro ⟨hnd, hlt⟩
    refine ⟨List.nodup_iff_injective_get.mpr fun i j hij => ?_, hlt⟩
    by_contra hne
    have hi : (ws[i.val], i.val) ∈ ws.zipIdx := by
      simp [List.mem_zipIdx_iff_getElem?]
    have hj : (ws[j.val], j.val) ∈ ws.zipIdx := by
      simp [List.mem_zipIdx_iff_getElem?]
    have hval : i.val ≠ j.val := fun h => hne (Fin.ext h)
    exact hnd _ hi _ hj hij hval
  · rintro ⟨hnd, hlt⟩
    refine ⟨fun p hp q hq hpeq hne => ?_, hlt⟩
    rw [List.mem_zipIdx_iff_getElem?] at hp hq
    have hp' : p.2 < ws.length ∧ ws[p.2]? = some p.1 := by
      refine ⟨?_, hp⟩
      by_contra hge
      rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hp
      simp at hp
    have hq' : q.2 < ws.length ∧ ws[q.2]? = some q.1 := by
      refine ⟨?_, hq⟩
      by_contra hge
      rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hq
      simp at hq
    have hget : ws[p.2]'(hp'.1) = ws[q.2]'(hq'.1) := by
      have hp1 := hp'.2
      have hq1 := hq'.2
      rw [List.getElem?_eq_getElem hp'.1, Option.some.injEq] at hp1
      rw [List.getElem?_eq_getElem hq'.1, Option.some.injEq] at hq1
      rw [hp1, hq1, hpeq]
    have hinj := List.nodup_iff_injective_get.mp hnd
    have hfin : (⟨p.2, hp'.1⟩ : Fin ws.length) = ⟨q.2, hq'.1⟩ := hinj hget
    exact hne (congrArg Fin.val hfin)

/-- Replace any operation invalid on an `w`-qubit register with `.noop`. -/
def sanitizeOp (w : ℕ) (op : QOp) : QOp :=
  match op with
  | .gate g => if isWellFormedPhaseGateBool w g then .gate g else .noop
  | .oracle ws => if isValidOracleWires w ws then .oracle ws else .noop
  | .measure wire => if wire < w then .measure wire else .noop
  | .noop => .noop

@[fun_prop]
theorem computableInPolyTime_isWellFormedPhaseGateBool :
    ComputableInPolyTime (fun p : ℕ × PhaseGateCode => isWellFormedPhaseGateBool p.1 p.2)
      (encPair encUnary encPhaseGateCode) encBool := by
  unfold isWellFormedPhaseGateBool
  fun_prop

@[fun_prop]
theorem computableInPolyTime_isValidOracleWires :
    ComputableInPolyTime (fun p : ℕ × List ℕ => isValidOracleWires p.1 p.2)
      (encPair encUnary (encList encUnary)) encBool := by
  unfold isValidOracleWires
  have h1 : ComputableInPolyTime (fun p : ℕ × List ℕ => !Cslib.hasDistinctCollision p.2.zipIdx)
      (encPair encUnary (encList encUnary)) encBool := by
    have hcol := Cslib.polyTime_hasDistinctCollision encUnary encUnary
    have hzip : ComputableInPolyTime (fun p : ℕ × List ℕ => p.2.zipIdx)
        (encPair encUnary (encList encUnary)) (encList (encPair encUnary encUnary)) :=
      (ComputableInPolyTime.zipIdx encUnary).comp (ComputableInPolyTime.snd _ _)
    exact ComputableInPolyTime.bool_not.comp (hcol.comp hzip)
  have h2 : ComputableInPolyTime (fun p : ℕ × List ℕ => p.2.all (fun i => decide (i < p.1)))
      (encPair encUnary (encList encUnary)) encBool := by
    refine ComputableInPolyTime.allWithInput
      (ComputableInPolyTime.snd encUnary (encList encUnary)) ?_
    have hlt : ComputableInPolyTime
        (fun q : (ℕ × List ℕ) × ℕ => decide (q.2 < q.1.1))
        (encPair (encPair encUnary (encList encUnary)) encUnary) encBool := by fun_prop
    exact hlt
  exact ComputableInPolyTime.bool_and.comp (h1.prod h2)

@[fun_prop]
theorem computableInPolyTime_sanitizeOp :
    ComputableInPolyTime (fun p : ℕ × QOp => sanitizeOp p.1 p.2)
      (encPair encUnary encQOp) encQOp := by
  let E_inner := encSum encPhaseGateCode (encList encUnary)
  let E_sum := encSum E_inner (encOption encUnary)
  have hconv : ComputableInPolyTime (fun p : ℕ × QOp => qOpEquiv p.2)
      (encPair encUnary encQOp) E_sum :=
    (ComputableInPolyTime.of_eq (f := qOpEquiv) (encIn := encQOp) (encOut := E_sum)
      fun op => (encQOp_eq op).symm).comp (ComputableInPolyTime.snd encUnary encQOp)
  have hleft : ComputableInPolyTime
      (fun q : (ℕ × QOp) × (PhaseGateCode ⊕ List ℕ) =>
        q.2.elim
          (fun g => if isWellFormedPhaseGateBool q.1.1 g then QOp.gate g else QOp.noop)
          (fun ws => if isValidOracleWires q.1.1 ws then QOp.oracle ws else QOp.noop))
      (encPair (encPair encUnary encQOp) E_inner) encQOp := by
    refine ComputableInPolyTime.sumElimWithInput
      (ComputableInPolyTime.snd (encPair encUnary encQOp) E_inner) ?_ ?_
    · have hw : ComputableInPolyTime
          (fun r : ((ℕ × QOp) × (PhaseGateCode ⊕ List ℕ)) × PhaseGateCode =>
            isWellFormedPhaseGateBool r.1.1.1 r.2)
          (encPair (encPair (encPair encUnary encQOp) E_inner) encPhaseGateCode) encBool := by
        fun_prop
      exact ComputableInPolyTime.ite hw (by fun_prop) (ComputableInPolyTime.const QOp.noop)
    · have hw : ComputableInPolyTime
          (fun r : ((ℕ × QOp) × (PhaseGateCode ⊕ List ℕ)) × List ℕ =>
            isValidOracleWires r.1.1.1 r.2)
          (encPair (encPair (encPair encUnary encQOp) E_inner) (encList encUnary)) encBool := by
        fun_prop
      exact ComputableInPolyTime.ite hw (by fun_prop) (ComputableInPolyTime.const QOp.noop)
  have hright : ComputableInPolyTime
      (fun q : (ℕ × QOp) × Option ℕ =>
        q.2.elim QOp.noop (fun wire => if wire < q.1.1 then QOp.measure wire else QOp.noop))
      (encPair (encPair encUnary encQOp) (encOption encUnary)) encQOp := by
    refine ComputableInPolyTime.optionElimWithInput
      (ComputableInPolyTime.snd (encPair encUnary encQOp) (encOption encUnary))
      (ComputableInPolyTime.const QOp.noop) ?_
    have hlt : ComputableInPolyTime
        (fun r : ((ℕ × QOp) × Option ℕ) × ℕ => decide (r.2 < r.1.1.1))
        (encPair (encPair (encPair encUnary encQOp) (encOption encUnary)) encUnary) encBool := by
      fun_prop
    exact ComputableInPolyTime.ite_decide hlt (by fun_prop) (ComputableInPolyTime.const QOp.noop)
  have hmain := ComputableInPolyTime.sumElimWithInput
    (left := fun (p : ℕ × QOp) (s : PhaseGateCode ⊕ List ℕ) =>
      s.elim
        (fun g => if isWellFormedPhaseGateBool p.1 g then QOp.gate g else QOp.noop)
        (fun ws => if isValidOracleWires p.1 ws then QOp.oracle ws else QOp.noop))
    (right := fun (p : ℕ × QOp) (o : Option ℕ) =>
      o.elim QOp.noop (fun wire => if wire < p.1 then QOp.measure wire else QOp.noop))
    hconv hleft hright
  refine hmain.of_enc_eq fun p => ?_
  rcases p with ⟨w, op⟩
  cases op <;> rfl

theorem stepBranch_sanitizeOp (O : QuantumOracle) (w : ℕ) (op : QOp) (b : Bool) (v : Qubits w) :
    QPTAlgorithm.stepBranch O w (sanitizeOp w op) b v = QPTAlgorithm.stepBranch O w op b v := by
  cases op with
  | gate g =>
    dsimp only [sanitizeOp]
    split_ifs with h
    · rfl
    · have hnot : ¬ g.WellFormed w := by
        intro hwf
        exact h ((isWellFormedPhaseGateBool_iff w g).mpr hwf)
      have hnone : g.toPlacedGate? w = none := by
        cases hopt : g.toPlacedGate? w with
        | none => rfl
        | some p =>
          exfalso
          exact hnot (PhaseGateCode.isSome_toPlacedGate?_iff.mp (by simp [hopt]))
      simp [QPTAlgorithm.stepBranch_noop, QPTAlgorithm.stepBranch_gate,
        applyPhaseGate_eq_refl_of_none hnone]
  | oracle ws =>
    dsimp only [sanitizeOp]
    split_ifs with h
    · rfl
    · have hnot : ¬ (ws.Nodup ∧ ∀ i ∈ ws, i < w) := by
        intro hval
        exact h ((isValidOracleWires_iff w ws).mpr hval)
      simp [QPTAlgorithm.stepBranch_noop, QPTAlgorithm.stepBranch_oracle,
        applyOracle_eq_refl_of_not O hnot]
  | measure wire =>
    dsimp only [sanitizeOp]
    split_ifs with h
    · rfl
    · simp [QPTAlgorithm.stepBranch_noop, QPTAlgorithm.stepBranch_measure,
        projectWire_of_ge (Nat.le_of_not_lt h)]
  | noop => rfl

theorem stepBranch_sanitizeOp_embedState (O : QuantumOracle) {w W : ℕ} (hw : w ≤ W) (op : QOp)
    (b : Bool) (z : Fin W → Bool) (v : Qubits w) :
    QPTAlgorithm.stepBranch O W (sanitizeOp w op) b
        (embedState (blockEmb 0 (by simpa using hw)) z v) =
      embedState (blockEmb 0 (by simpa using hw)) z (QPTAlgorithm.stepBranch O w op b v) := by
  cases op with
  | gate g =>
    dsimp only [sanitizeOp]
    split_ifs with h
    · have hwf : g.WellFormed w := (isWellFormedPhaseGateBool_iff w g).mp h
      cases b
      · simp [QPTAlgorithm.stepBranch_gate, applyPhaseGate_embedState hw hwf]
      · simp [QPTAlgorithm.stepBranch_gate]
    · have hnot : ¬ g.WellFormed w := fun hwf =>
        h ((isWellFormedPhaseGateBool_iff w g).mpr hwf)
      have hnone : g.toPlacedGate? w = none := by
        cases hopt : g.toPlacedGate? w with
        | none => rfl
        | some p =>
          exfalso
          exact hnot (PhaseGateCode.isSome_toPlacedGate?_iff.mp (by simp [hopt]))
      cases b <;> simp [QPTAlgorithm.stepBranch_noop, QPTAlgorithm.stepBranch_gate,
        applyPhaseGate_eq_refl_of_none hnone]
  | oracle ws =>
    dsimp only [sanitizeOp]
    split_ifs with h
    · obtain ⟨hnd, hlt⟩ := (isValidOracleWires_iff w ws).mp h
      cases b
      · simp [QPTAlgorithm.stepBranch_oracle, applyOracle_embedState O hw hnd hlt]
      · simp [QPTAlgorithm.stepBranch_oracle]
    · have hnot : ¬ (ws.Nodup ∧ ∀ i ∈ ws, i < w) := fun hval =>
        h ((isValidOracleWires_iff w ws).mpr hval)
      cases b <;> simp [QPTAlgorithm.stepBranch_noop, QPTAlgorithm.stepBranch_oracle,
        applyOracle_eq_refl_of_not O hnot]
  | measure wire =>
    dsimp only [sanitizeOp]
    split_ifs with h
    · simp [QPTAlgorithm.stepBranch_measure, projectWire_embedState hw h]
    · cases b <;> simp [QPTAlgorithm.stepBranch_noop, QPTAlgorithm.stepBranch_measure,
        projectWire_of_ge (Nat.le_of_not_lt h)]
  | noop =>
    dsimp only [sanitizeOp]
    cases b <;> simp [QPTAlgorithm.stepBranch_noop]

/-! ### Generic transcript step evaluator `runSteps` and bit-concatenation helpers -/

/-- Concatenate two finite Boolean transcripts `Fin a → Bool` and `Fin b → Bool`. -/
def appendBits {a b : ℕ} (h₁ : Fin a → Bool) (h₂ : Fin b → Bool) : Fin (a + b) → Bool :=
  Fin.append h₁ h₂

@[simp]
theorem appendBits_castAdd {a b : ℕ} (h₁ : Fin a → Bool) (h₂ : Fin b → Bool) (i : Fin a) :
    appendBits h₁ h₂ (Fin.castAdd b i) = h₁ i := by
  simp [appendBits, Fin.append_left]

@[simp]
theorem appendBits_natAdd {a b : ℕ} (h₁ : Fin a → Bool) (h₂ : Fin b → Bool) (j : Fin b) :
    appendBits h₁ h₂ (Fin.natAdd a j) = h₂ j := by
  simp [appendBits, Fin.append_right]

/-- Equivalence splitting `Fin (a + b) → Bool` into `(Fin a → Bool) × (Fin b → Bool)`. -/
def appendBitsEquiv (a b : ℕ) : (Fin a → Bool) × (Fin b → Bool) ≃ (Fin (a + b) → Bool) where
  toFun p := appendBits p.1 p.2
  invFun h := (fun i => h (Fin.castAdd b i), fun j => h (Fin.natAdd a j))
  left_inv p := by
    ext i
    · simp [appendBits, Fin.append_left]
    · simp [appendBits, Fin.append_right]
  right_inv h := by
    funext k
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · simp [appendBits, Fin.append_left]
    · simp [appendBits, Fin.append_right]

@[simp]
theorem appendBitsEquiv_apply {a b : ℕ} (p : (Fin a → Bool) × (Fin b → Bool)) :
    appendBitsEquiv a b p = appendBits p.1 p.2 := by
  rfl

theorem listOfFn_appendBits {a b : ℕ} (h₁ : Fin a → Bool) (h₂ : Fin b → Bool) :
    List.ofFn (appendBits h₁ h₂) = List.ofFn h₁ ++ List.ofFn h₂ := by
  apply List.ext_getElem
  · simp
  · intro i hi₁ hi₂
    have hi' : i < a + b := by simpa using hi₁
    simp only [List.getElem_ofFn, List.getElem_append, List.length_ofFn]
    split_ifs with hlt
    · have : (⟨i, hi'⟩ : Fin (a + b)) = Fin.castAdd b ⟨i, hlt⟩ := rfl
      rw [this, appendBits, Fin.append_left]
    · have hsub : i - a < b := by omega
      have : (⟨i, hi'⟩ : Fin (a + b)) = Fin.natAdd a ⟨i - a, hsub⟩ := by
        ext; dsimp; omega
      rw [this, appendBits, Fin.append_right]

/-- Generic transcript-driven execution of `t` operations from initial vector `v : Qubits W`. -/
noncomputable def runSteps (O : QuantumOracle) (W : ℕ) (step : List Bool → QOp) (v : Qubits W) :
    (t : ℕ) → (Fin t → Bool) → Qubits W
  | 0, _ => v
  | t + 1, h =>
    let h' : Fin t → Bool := fun i => h i.castSucc
    QPTAlgorithm.stepBranch O W (step (List.ofFn h')) (h (Fin.last t))
      (runSteps O W step v t h')

theorem runSteps_zero (O : QuantumOracle) (W : ℕ) (step : List Bool → QOp) (v : Qubits W)
    (h : Fin 0 → Bool) : runSteps O W step v 0 h = v := by
  rfl

theorem runSteps_succ (O : QuantumOracle) (W : ℕ) (step : List Bool → QOp) (v : Qubits W)
    (t : ℕ) (h : Fin (t + 1) → Bool) :
    runSteps O W step v (t + 1) h =
      QPTAlgorithm.stepBranch O W (step (List.ofFn fun i : Fin t => h i.castSucc))
        (h (Fin.last t)) (runSteps O W step v t fun i => h i.castSucc) := by
  rfl

theorem runSteps_smul (O : QuantumOracle) (W : ℕ) (step : List Bool → QOp) (c : ℂ) (v : Qubits W)
    (t : ℕ) (h : Fin t → Bool) :
    runSteps O W step (c • v) t h = c • runSteps O W step v t h := by
  induction t with
  | zero => rfl
  | succ t ih => rw [runSteps_succ, runSteps_succ, ih, QPTAlgorithm.stepBranch_smul]

theorem runSteps_add (O : QuantumOracle) (W : ℕ) (step : List Bool → QOp) (u v : Qubits W)
    (t : ℕ) (h : Fin t → Bool) :
    runSteps O W step (u + v) t h = runSteps O W step u t h + runSteps O W step v t h := by
  induction t with
  | zero => rfl
  | succ t ih => rw [runSteps_succ, runSteps_succ, runSteps_succ, ih, QPTAlgorithm.stepBranch_add]

theorem runSteps_zero_vec (O : QuantumOracle) (W : ℕ) (step : List Bool → QOp)
    (t : ℕ) (h : Fin t → Bool) :
    runSteps O W step 0 t h = 0 := by
  induction t with
  | zero => rfl
  | succ t ih => rw [runSteps_succ, ih, QPTAlgorithm.stepBranch_zero]

theorem runSteps_sum {ι : Type*} (s : Finset ι) (O : QuantumOracle) (W : ℕ)
    (step : List Bool → QOp) (f : ι → Qubits W) (t : ℕ) (h : Fin t → Bool) :
    runSteps O W step (∑ i ∈ s, f i) t h = ∑ i ∈ s, runSteps O W step (f i) t h := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [runSteps_zero_vec]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, runSteps_add, ih]

theorem runSteps_congr (O : QuantumOracle) (W : ℕ) {step₁ step₂ : List Bool → QOp} (v : Qubits W)
    {t : ℕ} (hstep : ∀ l : List Bool, l.length < t → step₁ l = step₂ l) (h : Fin t → Bool) :
    runSteps O W step₁ v t h = runSteps O W step₂ v t h := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [runSteps_succ, runSteps_succ]
    rw [ih (fun l hl => hstep l (Nat.lt_succ_of_lt hl))]
    rw [hstep (List.ofFn fun i : Fin t => h i.castSucc) (by simp)]

theorem runSteps_append (O : QuantumOracle) (W : ℕ) (step : List Bool → QOp) (v : Qubits W)
    {a b : ℕ} (h₁ : Fin a → Bool) (h₂ : Fin b → Bool) :
    runSteps O W step v (a + b) (appendBits h₁ h₂) =
      runSteps O W (fun l => step (List.ofFn h₁ ++ l)) (runSteps O W step v a h₁) b h₂ := by
  induction b with
  | zero =>
    have hfun : appendBits h₁ h₂ = h₁ := by
      funext i
      exact Fin.append_left h₁ h₂ i
    rw [runSteps_zero]
    exact congrArg (runSteps O W step v a) hfun
  | succ b ih =>
    change runSteps O W step v ((a + b) + 1) (appendBits (a := a) (b := b + 1) h₁ h₂) = _
    rw [runSteps_succ, runSteps_succ]
    have hcast : (fun i : Fin (a + b) => appendBits h₁ h₂ i.castSucc) =
        appendBits h₁ (fun j : Fin b => h₂ j.castSucc) := by
      funext k
      refine Fin.addCases (fun i => ?_) (fun j => ?_) k
      · have h1 : (Fin.castAdd b i).castSucc = Fin.castAdd (b + 1) i := rfl
        simp only [appendBits, h1, Fin.append_left]
      · have h2 : (Fin.natAdd a j).castSucc = Fin.natAdd a j.castSucc := rfl
        simp only [appendBits, h2, Fin.append_right]
    have hlast : appendBits h₁ h₂ (Fin.last (a + b)) = h₂ (Fin.last b) := by
      have : Fin.last (a + b) = Fin.natAdd a (Fin.last b) := by ext; simp
      rw [this, appendBits, Fin.append_right]
    rw [hcast, hlast, listOfFn_appendBits, ih]

theorem runSteps_noop (O : QuantumOracle) (W : ℕ) (step : List Bool → QOp) (v : Qubits W)
    {t : ℕ} (hnoop : ∀ l : List Bool, l.length < t → step l = .noop) (h : Fin t → Bool) :
    runSteps O W step v t h = if ∀ i : Fin t, h i = false then v else 0 := by
  induction t with
  | zero => simp [runSteps_zero]
  | succ t ih =>
    rw [runSteps_succ, hnoop _ (by simp), ih (fun l hl => hnoop l (Nat.lt_succ_of_lt hl))]
    by_cases hlast : h (Fin.last t) = false
    · simp only [QPTAlgorithm.stepBranch_noop, hlast, ↓reduceIte]
      have hiff : (∀ i : Fin (t + 1), h i = false) ↔ (∀ i : Fin t, h i.castSucc = false) := by
        constructor
        · intro hall i; exact hall i.castSucc
        · intro hall i
          refine Fin.lastCases hlast hall i
      simp only [hiff]
    · have hall : ¬ ∀ i : Fin (t + 1), h i = false := fun H => hlast (H (Fin.last t))
      simp [QPTAlgorithm.stepBranch_noop, hlast, hall]

theorem runSteps_evalBranch (A : QPTAlgorithm) (O : QuantumOracle) (x : List Bool)
    (ψ : Qubits (A.qWidth x.length)) (t : ℕ) (h : Fin t → Bool) :
    A.evalBranch O x ψ t h =
      runSteps O (A.width x.length) (fun l => A.stepOp (x, l)) (A.initState x.length ψ) t h := by
  induction t with
  | zero => rw [QPTAlgorithm.evalBranch_zero, runSteps_zero]
  | succ t ih => rw [QPTAlgorithm.evalBranch_succ, runSteps_succ, ih]

theorem runSteps_cast (O : QuantumOracle) (W : ℕ) (step : List Bool → QOp) (v : Qubits W)
    {a b : ℕ} (hab : a = b) (h : Fin b → Bool) :
    runSteps O W step v b h = runSteps O W step v a (h ∘ Fin.cast hab) := by
  subst hab
  rfl

theorem evalBranch_cast (A : QPTAlgorithm) (O : QuantumOracle) (x : List Bool)
    (ψ : Qubits (A.qWidth x.length)) {a b : ℕ} (hab : a = b) (h : Fin b → Bool) :
    A.evalBranch O x ψ b h = A.evalBranch O x ψ a (h ∘ Fin.cast hab) := by
  subst hab
  rfl

theorem runSteps_sanitize_embedState (O : QuantumOracle) {w W : ℕ} (hw : w ≤ W)
    (step : List Bool → QOp) (z : Fin W → Bool) (v : Qubits w) (t : ℕ) (h : Fin t → Bool) :
    runSteps O W (fun l => sanitizeOp w (step l))
        (embedState (blockEmb 0 (by simpa using hw)) z v) t h =
      embedState (blockEmb 0 (by simpa using hw)) z (runSteps O w step v t h) := by
  induction t with
  | zero => rw [runSteps_zero, runSteps_zero]
  | succ t ih =>
    rw [runSteps_succ, runSteps_succ, ih, stepBranch_sanitizeOp_embedState O hw]

/-! ### Computational-basis measure-and-reset subroutine -/

/-- Step function that measures qubit `i` at step `2 * i` and flips it back to `|0⟩` at step
`2 * i + 1` if the outcome was `true`. -/
def resetOp (h : List Bool) : QOp :=
  if h.length % 2 = 0 then
    .measure (h.length / 2)
  else if h.getD (h.length - 1) false then
    .gate (false, false, h.length / 2, [])
  else
    .noop

@[fun_prop]
theorem computableInPolyTime_resetOp :
    ComputableInPolyTime resetOp encBits encQOp := by
  unfold resetOp
  have hmod : ComputableInPolyTime (fun h : List Bool => decide (h.length % 2 = 0))
      encBits encBool := by fun_prop
  have hdiv : ComputableInPolyTime (fun h : List Bool => h.length / 2)
      encBits encUnary := by fun_prop
  have hlast : ComputableInPolyTime (fun h : List Bool => h.getD (h.length - 1) false)
      encBits encBool := by fun_prop
  have hgate : ComputableInPolyTime
      (fun h : List Bool => QOp.gate (false, false, h.length / 2, []))
      encBits encQOp := by
    apply computableInPolyTime_qOp_gate
    have hgc : ComputableInPolyTime (fun h : List Bool => (false, h.length / 2, ([] : List ℕ)))
        encBits encGateCode := by
      have hpair : ComputableInPolyTime
          (fun h : List Bool => (false, (h.length / 2, ([] : List ℕ))))
          encBits (encPair encBool (encPair encUnary (encList encUnary))) := by fun_prop
      exact hpair.of_enc_eq fun _ => rfl
    have hpg : ComputableInPolyTime
        (fun h : List Bool => (false, (false, h.length / 2, ([] : List ℕ))))
        encBits (encPair encBool encGateCode) :=
      (ComputableInPolyTime.const false).prod hgc
    exact hpg.of_enc_eq fun _ => rfl
  exact ComputableInPolyTime.ite_decide hmod
    (computableInPolyTime_qOp_measure hdiv)
    (ComputableInPolyTime.ite hlast hgate (ComputableInPolyTime.const QOp.noop))

/-- Extract the `m` measurement outcomes at even positions `0, 2, …, 2m - 2`. -/
def evenBits (m : ℕ) (u : Fin (2 * m) → Bool) : Fin m → Bool :=
  fun i => u ⟨2 * i.val, by omega⟩

/-- Extract the `m` control-step bits at odd positions `1, 3, …, 2m - 1`. -/
def oddBits (m : ℕ) (u : Fin (2 * m) → Bool) : Fin m → Bool :=
  fun i => u ⟨2 * i.val + 1, by omega⟩

/-- Equivalence decomposing a `2m`-bit reset transcript into its even (measurement) and odd bits. -/
def evenOddEquiv (m : ℕ) : (Fin (2 * m) → Bool) ≃ (Fin m → Bool) × (Fin m → Bool) where
  toFun u := (evenBits m u, oddBits m u)
  invFun p := fun k =>
    if h : k.val % 2 = 0 then p.1 ⟨k.val / 2, by omega⟩ else p.2 ⟨k.val / 2, by omega⟩
  left_inv u := by
    funext k
    dsimp only
    split_ifs with h
    · simp only [evenBits]
      congr 1; ext; dsimp; omega
    · simp only [oddBits]
      congr 1; ext; dsimp; omega
  right_inv p := by
    ext i
    · simp [evenBits]
    · simp only [oddBits]
      have hdiv : (2 * i.val + 1) / 2 = i.val := by omega
      simp [hdiv]

theorem evenBits_evenOddEquiv_symm (m : ℕ) (ev od : Fin m → Bool) :
    evenBits m ((evenOddEquiv m).symm (ev, od)) = ev := by
  exact congrArg Prod.fst ((evenOddEquiv m).apply_symm_apply (ev, od))

theorem oddBits_evenOddEquiv_symm (m : ℕ) (ev od : Fin m → Bool) :
    oddBits m ((evenOddEquiv m).symm (ev, od)) = od := by
  exact congrArg Prod.snd ((evenOddEquiv m).apply_symm_apply (ev, od))

theorem listRange_evenBits (m : ℕ) (u : Fin (2 * m) → Bool) :
    (List.range m).map (fun i => (List.ofFn u).getD (2 * i) false) =
      List.ofFn (evenBits m u) := by
  apply List.ext_getElem
  · simp
  · intro i hi₁ hi₂
    simp only [List.length_map, List.length_range] at hi₁
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, evenBits,
      List.getD, List.getElem?_ofFn, show 2 * i < 2 * m by omega, ↓reduceDIte,
      Option.getD_some]

/-- Action of `2m` steps of `resetOp` on a basis state `|x⟩` (`m ≤ W`): measures and zeros
qubits `0, …, m - 1`, leaving qubits `≥ m` untouched. -/
theorem runSteps_resetOp_ket (O : QuantumOracle) {W : ℕ} (x : Fin W → Bool) :
    ∀ {m : ℕ} (hm : m ≤ W) (u : Fin (2 * m) → Bool),
      runSteps O W resetOp (ket x) (2 * m) u =
        if (∀ i : Fin m, oddBits m u i = false) ∧
            ∀ i : Fin m, x ⟨i.val, lt_of_lt_of_le i.isLt hm⟩ = evenBits m u i then
          ket fun j => if j.val < m then false else x j
        else 0
  | 0, _, u => by simp [runSteps_zero]
  | m + 1, hm, u => by
    have h2 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    let u₁ : Fin (2 * m + 1) → Bool := fun i => u ⟨i.val, by omega⟩
    let u₀ : Fin (2 * m) → Bool := fun i => u ⟨i.val, by omega⟩
    have hstep2 : runSteps O W resetOp (ket x) (2 * (m + 1)) u =
        QPTAlgorithm.stepBranch O W (resetOp (List.ofFn u₁)) (u ⟨2 * m + 1, by omega⟩)
          (QPTAlgorithm.stepBranch O W (resetOp (List.ofFn u₀)) (u ⟨2 * m, by omega⟩)
            (runSteps O W resetOp (ket x) (2 * m) u₀)) := by
      rw [show runSteps O W resetOp (ket x) (2 * (m + 1)) u =
          runSteps O W resetOp (ket x) ((2 * m + 1) + 1) u from rfl]
      rw [runSteps_succ, runSteps_succ]
      rfl
    rw [hstep2, runSteps_resetOp_ket O x (Nat.le_of_succ_le hm) u₀]
    have hrop0 : resetOp (List.ofFn u₀) = .measure m := by
      simp [resetOp]
    have hrop1 : resetOp (List.ofFn u₁) =
        if u ⟨2 * m, by omega⟩ then .gate (false, false, m, []) else .noop := by
      have hmod : (2 * m + 1) % 2 ≠ 0 := by omega
      have hdiv : (2 * m + 1) / 2 = m := by omega
      have hget : (List.ofFn u₁).getD (2 * m) false = u ⟨2 * m, by omega⟩ := by
        rw [List.getD, List.getElem?_eq_getElem (by simp), Option.getD_some, List.getElem_ofFn]
      unfold resetOp
      rw [List.length_ofFn, Nat.add_sub_cancel, ite_eq_right hmod, hdiv, hget]
    rw [hrop0, hrop1]
    have hmW : m < W := hm
    have heven_lt : ∀ i : Fin m, evenBits m u₀ i = evenBits (m + 1) u i.castSucc := fun _ => rfl
    have hodd_lt : ∀ i : Fin m, oddBits m u₀ i = oddBits (m + 1) u i.castSucc := fun _ => rfl
    have heven_last : u ⟨2 * m, by omega⟩ = evenBits (m + 1) u (Fin.last m) := rfl
    have hodd_last : u ⟨2 * m + 1, by omega⟩ = oddBits (m + 1) u (Fin.last m) := rfl
    by_cases hprev : (∀ i : Fin m, oddBits m u₀ i = false) ∧
        ∀ i : Fin m, x ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_succ_le hm)⟩ = evenBits m u₀ i
    · rw [ite_eq_left hprev]
      simp only [QPTAlgorithm.stepBranch_measure, projectWire_ket hmW, lt_irrefl, ↓reduceIte]
      by_cases hcur : x ⟨m, hmW⟩ = u ⟨2 * m, by omega⟩
      · rw [ite_eq_left hcur]
        by_cases hodd_cur : u ⟨2 * m + 1, by omega⟩ = false
        · have hall : (∀ i : Fin (m + 1), oddBits (m + 1) u i = false) ∧
              ∀ i : Fin (m + 1), x ⟨i.val, lt_of_lt_of_le i.isLt hm⟩ = evenBits (m + 1) u i := by
            constructor
            · intro i
              exact Fin.lastCases (by rw [← hodd_last]; exact hodd_cur)
                (fun j => by rw [← hodd_lt]; exact hprev.1 j) i
            · intro i
              exact Fin.lastCases (by rw [← heven_last]; exact hcur)
                (fun j => by rw [← heven_lt]; exact hprev.2 j) i
          rw [ite_eq_left hall]
          cases hb : u ⟨2 * m, by omega⟩
          · simp only [Bool.false_eq_true, ↓reduceIte, QPTAlgorithm.stepBranch_noop, hodd_cur]
            congr 1; funext j
            by_cases hj : j.val < m
            · simp [hj, Nat.lt_succ_of_lt hj]
            · by_cases hjm : j.val = m
              · have hjeq : j = ⟨m, hmW⟩ := Fin.ext hjm
                subst hjeq
                simp [hcur, hb]
              · have h1 : ¬ j.val < m + 1 := by omega
                simp [hj, h1]
          · simp only [↓reduceIte, QPTAlgorithm.stepBranch_gate, hodd_cur,
              applyPhaseGate_not_ket hmW]
            congr 1; funext j
            by_cases hj : j.val < m
            · have hjne : j ≠ ⟨m, hmW⟩ := fun h => by subst h; dsimp at hj; omega
              simp [Function.update_of_ne hjne, hj, Nat.lt_succ_of_lt hj]
            · by_cases hjm : j.val = m
              · have hjeq : j = ⟨m, hmW⟩ := Fin.ext hjm
                subst hjeq
                simp [hcur, hb]
              · have hjne : j ≠ ⟨m, hmW⟩ := fun h => hjm (congrArg Fin.val h)
                have h1 : ¬ j.val < m + 1 := by omega
                simp [Function.update_of_ne hjne, hj, h1]
        · have hnotall : ¬ ((∀ i : Fin (m + 1), oddBits (m + 1) u i = false) ∧
              ∀ i : Fin (m + 1), x ⟨i.val, lt_of_lt_of_le i.isLt hm⟩ = evenBits (m + 1) u i) :=
            fun H => hodd_cur (by rw [hodd_last]; exact H.1 (Fin.last m))
          rw [ite_eq_right hnotall]
          cases u ⟨2 * m, by omega⟩ <;>
            simp [QPTAlgorithm.stepBranch_noop, QPTAlgorithm.stepBranch_gate, hodd_cur]
      · have hnotall : ¬ ((∀ i : Fin (m + 1), oddBits (m + 1) u i = false) ∧
            ∀ i : Fin (m + 1), x ⟨i.val, lt_of_lt_of_le i.isLt hm⟩ = evenBits (m + 1) u i) :=
          fun H => hcur (by rw [heven_last]; exact H.2 (Fin.last m))
        rw [ite_eq_right hcur, ite_eq_right hnotall, QPTAlgorithm.stepBranch_zero]
    · have hnotall : ¬ ((∀ i : Fin (m + 1), oddBits (m + 1) u i = false) ∧
          ∀ i : Fin (m + 1), x ⟨i.val, lt_of_lt_of_le i.isLt hm⟩ = evenBits (m + 1) u i) := by
        intro H
        exact hprev ⟨fun j => by rw [hodd_lt]; exact H.1 j.castSucc,
          fun j => by rw [heven_lt]; exact H.2 j.castSucc⟩
      rw [ite_eq_right hprev, ite_eq_right hnotall, QPTAlgorithm.stepBranch_zero,
        QPTAlgorithm.stepBranch_zero]

private theorem vector_eq_sum_ket {W : ℕ} (v : Qubits W) :
    v = ∑ x : Fin W → Bool, v.ofLp x • ket x := by
  ext y
  rw [WithLp.ofLp_sum]
  simp only [Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ket_apply,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Full-register measure-and-reset maps any vector `v : Qubits W` to a scalar multiple of `|0^W⟩`
whose amplitude is `v.ofLp (evenBits W u)` when all odd bits are `false`. -/
theorem runSteps_resetOp_full (O : QuantumOracle) {W : ℕ} (v : Qubits W) (u : Fin (2 * W) → Bool) :
    runSteps O W resetOp v (2 * W) u =
      if ∀ i : Fin W, oddBits W u i = false then
        v.ofLp (evenBits W u) • ket (fun _ => false)
      else 0 := by
  conv_lhs => rw [vector_eq_sum_ket v]
  rw [runSteps_sum]
  have hterm : ∀ x : Fin W → Bool,
      runSteps O W resetOp (v.ofLp x • ket x) (2 * W) u =
        if (∀ i : Fin W, oddBits W u i = false) ∧ x = evenBits W u then
          v.ofLp x • ket (fun _ => false)
        else 0 := fun x => by
    rw [runSteps_smul, runSteps_resetOp_ket O x le_rfl u]
    have hiff : (∀ i : Fin W, x ⟨i.val, i.isLt⟩ = evenBits W u i) ↔ x = evenBits W u := by
      constructor
      · intro h; funext i; exact h i
      · intro h i; rw [h]
    have hzero : (fun j : Fin W => if j.val < W then false else x j) = fun _ => false := by
      funext j; simp [j.isLt]
    simp only [hiff, hzero, smul_ite, smul_zero]
  simp_rw [hterm]
  by_cases hodd : ∀ i : Fin W, oddBits W u i = false
  · simp [hodd]
  · simp [hodd]

/-- Measure-and-reset of the `q` quantum-input qubits of an embedded state `|ψ⟩ ⊗ |0^{W-q}⟩`
extracts the amplitude `ψ.ofLp (evenBits q u)` and resets the register to `|0^W⟩`. -/
theorem runSteps_resetOp_embedState (O : QuantumOracle) {q W : ℕ} (hq : q ≤ W) (ψ : Qubits q)
    (u : Fin (2 * q) → Bool) :
    runSteps O W resetOp (embedState (blockEmb 0 (by simpa using hq)) (fun _ => false) ψ)
        (2 * q) u =
      if ∀ i : Fin q, oddBits q u i = false then
        ψ.ofLp (evenBits q u) • ket (fun _ => false)
      else 0 := by
  let emb := blockEmb 0 (by simpa using hq)
  let pad : (Fin q → Bool) → (Fin W → Bool) := fun z j =>
    if h : j.val < q then z ⟨j.val, h⟩ else false
  have hembed_ket : ∀ z : Fin q → Bool,
      embedState emb (fun _ => false) (ket z) = ket (pad z) := fun z => by
    ext y
    rw [embedState_apply, ket_apply]
    by_cases hy : AgreeOff emb y (fun _ => false)
    · rw [ite_eq_left hy, ket_apply]
      have hiff : (y ∘ emb = z) ↔ y = pad z := by
        constructor
        · intro heq
          funext j
          by_cases hj : j.val < q
          · have : y j = (y ∘ emb) ⟨j.val, hj⟩ := by simp [emb, blockEmb]
            rw [this, heq]; simp [pad, hj]
          · have hnot : ∀ k : Fin q, emb k ≠ j := by
              intro k hk
              have : k.val = j.val := by simpa [emb, blockEmb, Fin.ext_iff] using hk
              omega
            rw [hy j hnot]; simp [pad, hj]
        · intro heq
          funext i
          rw [heq]; simp [pad, emb, blockEmb, i.isLt]
      simp [hiff]
    · rw [ite_eq_right hy]
      have hne : y ≠ pad z := by
        intro heq
        apply hy
        intro j hj
        have hge : ¬ j.val < q := fun hlt => hj ⟨j.val, hlt⟩ (by ext; simp [emb, blockEmb])
        rw [heq]; simp [pad, hge]
      simp [hne]
  have hv : embedState emb (fun _ => false) ψ =
      ∑ z : Fin q → Bool, ψ.ofLp z • ket (pad z) := by
    conv_lhs => rw [vector_eq_sum_ket ψ]
    rw [map_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [map_smul, hembed_ket]
  rw [hv, runSteps_sum]
  have hterm : ∀ z : Fin q → Bool,
      runSteps O W resetOp (ψ.ofLp z • ket (pad z)) (2 * q) u =
        if (∀ i : Fin q, oddBits q u i = false) ∧ z = evenBits q u then
          ψ.ofLp z • ket (fun _ => false)
        else 0 := fun z => by
    rw [runSteps_smul, runSteps_resetOp_ket O (pad z) hq u]
    have hiff : (∀ i : Fin q, pad z ⟨i.val, lt_of_lt_of_le i.isLt hq⟩ = evenBits q u i) ↔
        z = evenBits q u := by
      constructor
      · intro h; funext i; simpa [pad, i.isLt] using h i
      · intro h i; simp [pad, i.isLt, h]
    have hzero : (fun j : Fin W => if j.val < q then false else pad z j) = fun _ => false := by
      funext j; by_cases hj : j.val < q <;> simp [pad, hj]
    simp only [hiff, hzero, smul_ite, smul_zero]
  simp_rw [hterm]
  by_cases hodd : ∀ i : Fin q, oddBits q u i = false
  · simp [hodd]
  · simp [hodd]

/-! ### Helper: `embedState` of `|0^w⟩` is `|0^W⟩` -/

theorem embedState_ket_false {w W : ℕ} (hw : w ≤ W) :
    embedState (blockEmb 0 (by simpa using hw)) (fun _ => false)
        (ket (fun _ : Fin w => false)) =
      ket (fun _ : Fin W => false) := by
  ext y
  rw [embedState_apply, ket_apply]
  by_cases hy : AgreeOff (blockEmb 0 (by simpa using hw)) y (fun _ => false)
  · rw [ite_eq_left hy, ket_apply]
    have hiff : (y ∘ blockEmb 0 (by simpa using hw) = fun _ => false) ↔ y = fun _ => false := by
      constructor
      · intro heq
        funext j
        by_cases hj : j.val < w
        · have := congrFun heq ⟨j.val, hj⟩
          simpa [blockEmb] using this
        · exact hy j fun k hk => by
            have : k.val = j.val := by simpa [blockEmb, Fin.ext_iff] using hk
            omega
      · intro heq; funext i; rw [heq]; rfl
    simp [hiff]
  · rw [ite_eq_right hy]
    have hne : y ≠ fun _ => false := fun heq => hy fun j _ => by rw [heq]
    simp [hne]

theorem initState_ket_false (A : QPTAlgorithm) (n : ℕ) :
    A.initState n (ket fun _ => false) = ket (fun _ => false) := by
  rw [QPTAlgorithm.initState_eq]
  exact embedState_ket_false (A.qWidth_le_width n)

/-! ### Combinator 1: `measureInputThenRun` -/

/-- Prepend a measure-and-reset phase on `qWidth x.length` quantum-input qubits, then execute a
classical-input algorithm `C` on `encPair encBits encBits (x, measuredBits)`. -/
def measureInputThenRun (qWidth : ℕ → ℕ)
    (hq : ComputableInPolyTime qWidth encUnary encUnary) (C : QPTAlgorithm) : QPTAlgorithm where
  width n := max (qWidth n) (C.width (2 * n + 1 + qWidth n))
  qWidth := qWidth
  steps n := 2 * qWidth n + C.steps (2 * n + 1 + qWidth n)
  stepOp p :=
    let x := p.1
    let h := p.2
    let q := qWidth x.length
    if h.length < 2 * q then
      resetOp h
    else
      let w := (List.range q).map fun i => h.getD (2 * i) false
      let cx := encPair encBits encBits (x, w)
      sanitizeOp (C.width (2 * x.length + 1 + q)) (C.stepOp (cx, h.drop (2 * q)))
  finish p :=
    let x := p.1
    let h := p.2
    let q := qWidth x.length
    let w := (List.range q).map fun i => h.getD (2 * i) false
    let cx := encPair encBits encBits (x, w)
    C.finish (cx, h.drop (2 * q))
  computableInPolyTime_width := by
    have h1 : ComputableInPolyTime (fun n => C.width (2 * n + 1 + qWidth n)) encUnary encUnary :=
      C.computableInPolyTime_width.comp (by fun_prop)
    have h2 : ComputableInPolyTime
        (fun n => if qWidth n ≤ C.width (2 * n + 1 + qWidth n) then
          C.width (2 * n + 1 + qWidth n) else qWidth n) encUnary encUnary :=
      ComputableInPolyTime.ite_decide
        (ComputableInPolyTime.unary_le.comp (hq.prod h1)) h1 hq
    refine h2.of_enc_eq fun n => ?_
    by_cases h : qWidth n ≤ C.width (2 * n + 1 + qWidth n)
    · simp [h]
    · simp [h, max_eq_left (Nat.le_of_not_ge h)]
  computableInPolyTime_qWidth := hq
  computableInPolyTime_steps := by
    have h1 : ComputableInPolyTime (fun n => C.steps (2 * n + 1 + qWidth n)) encUnary encUnary :=
      C.computableInPolyTime_steps.comp (by fun_prop)
    have h2 : ComputableInPolyTime (fun n => 2 * qWidth n) encUnary encUnary := by fun_prop
    exact ComputableInPolyTime.unary_add.comp (h2.prod h1)
  computableInPolyTime_stepOp := by
    have hq_len : ComputableInPolyTime (fun p : List Bool × List Bool => qWidth p.1.length)
        (encPair encBits encBits) encUnary :=
      hq.comp (by fun_prop)
    have hlt : ComputableInPolyTime
        (fun p : List Bool × List Bool => decide (p.2.length < 2 * qWidth p.1.length))
        (encPair encBits encBits) encBool := by fun_prop
    have hw : ComputableInPolyTime
        (fun p : List Bool × List Bool =>
          (List.range (qWidth p.1.length)).map fun i => p.2.getD (2 * i) false)
        (encPair encBits encBits) encBits := by
      refine ComputableInPolyTime.mapToBitsWithInput
        (ComputableInPolyTime.range.comp hq_len) ?_
      have hidx : ComputableInPolyTime
          (fun r : (List Bool × List Bool) × ℕ => 2 * r.2)
          (encPair (encPair encBits encBits) encUnary) encUnary := by fun_prop
      have hh : ComputableInPolyTime
          (fun r : (List Bool × List Bool) × ℕ => r.1.2)
          (encPair (encPair encBits encBits) encUnary) encBits := by fun_prop
      exact ComputableInPolyTime.bitsGetDWithInput hh hidx false
    have hcx : ComputableInPolyTime
        (fun p : List Bool × List Bool =>
          encPair encBits encBits
            (p.1, (List.range (qWidth p.1.length)).map fun i => p.2.getD (2 * i) false))
        (encPair encBits encBits) encBits := by
      have hp : ComputableInPolyTime
          (fun p : List Bool × List Bool =>
            (p.1, (List.range (qWidth p.1.length)).map fun i => p.2.getD (2 * i) false))
          (encPair encBits encBits) (encPair encBits encBits) :=
        (ComputableInPolyTime.fst encBits encBits).prod hw
      exact (ComputableInPolyTime.of_eq (f := encPair encBits encBits)
        (encIn := encPair encBits encBits) (encOut := encBits) fun _ => rfl).comp hp
    have hdrop : ComputableInPolyTime
        (fun p : List Bool × List Bool => p.2.drop (2 * qWidth p.1.length))
        (encPair encBits encBits) encBits := by fun_prop
    have hCstep : ComputableInPolyTime
        (fun p : List Bool × List Bool =>
          C.stepOp (encPair encBits encBits
            (p.1, (List.range (qWidth p.1.length)).map fun i => p.2.getD (2 * i) false),
            p.2.drop (2 * qWidth p.1.length)))
        (encPair encBits encBits) encQOp :=
      C.computableInPolyTime_stepOp.comp (hcx.prod hdrop)
    have hCw : ComputableInPolyTime
        (fun p : List Bool × List Bool => C.width (2 * p.1.length + 1 + qWidth p.1.length))
        (encPair encBits encBits) encUnary :=
      C.computableInPolyTime_width.comp (by fun_prop)
    have hbranch2 : ComputableInPolyTime
        (fun p : List Bool × List Bool =>
          sanitizeOp (C.width (2 * p.1.length + 1 + qWidth p.1.length))
            (C.stepOp (encPair encBits encBits
              (p.1, (List.range (qWidth p.1.length)).map fun i => p.2.getD (2 * i) false),
              p.2.drop (2 * qWidth p.1.length))))
        (encPair encBits encBits) encQOp :=
      computableInPolyTime_sanitizeOp.comp (hCw.prod hCstep)
    have hbranch1 : ComputableInPolyTime
        (fun p : List Bool × List Bool => resetOp p.2)
        (encPair encBits encBits) encQOp :=
      computableInPolyTime_resetOp.comp (ComputableInPolyTime.snd encBits encBits)
    exact ComputableInPolyTime.ite_decide hlt hbranch1 hbranch2
  computableInPolyTime_finish := by
    have hq_len : ComputableInPolyTime (fun p : List Bool × List Bool => qWidth p.1.length)
        (encPair encBits encBits) encUnary :=
      hq.comp (by fun_prop)
    have hw : ComputableInPolyTime
        (fun p : List Bool × List Bool =>
          (List.range (qWidth p.1.length)).map fun i => p.2.getD (2 * i) false)
        (encPair encBits encBits) encBits := by
      refine ComputableInPolyTime.mapToBitsWithInput
        (ComputableInPolyTime.range.comp hq_len) ?_
      have hidx : ComputableInPolyTime
          (fun r : (List Bool × List Bool) × ℕ => 2 * r.2)
          (encPair (encPair encBits encBits) encUnary) encUnary := by fun_prop
      have hh : ComputableInPolyTime
          (fun r : (List Bool × List Bool) × ℕ => r.1.2)
          (encPair (encPair encBits encBits) encUnary) encBits := by fun_prop
      exact ComputableInPolyTime.bitsGetDWithInput hh hidx false
    have hcx : ComputableInPolyTime
        (fun p : List Bool × List Bool =>
          encPair encBits encBits
            (p.1, (List.range (qWidth p.1.length)).map fun i => p.2.getD (2 * i) false))
        (encPair encBits encBits) encBits := by
      have hp : ComputableInPolyTime
          (fun p : List Bool × List Bool =>
            (p.1, (List.range (qWidth p.1.length)).map fun i => p.2.getD (2 * i) false))
          (encPair encBits encBits) (encPair encBits encBits) :=
        (ComputableInPolyTime.fst encBits encBits).prod hw
      exact (ComputableInPolyTime.of_eq (f := encPair encBits encBits)
        (encIn := encPair encBits encBits) (encOut := encBits) fun _ => rfl).comp hp
    have hdrop : ComputableInPolyTime
        (fun p : List Bool × List Bool => p.2.drop (2 * qWidth p.1.length))
        (encPair encBits encBits) encBits := by fun_prop
    exact C.computableInPolyTime_finish.comp (hcx.prod hdrop)
  qWidth_le_width n := le_max_left _ _

@[simp]
theorem measureInputThenRun_qWidth (qWidth : ℕ → ℕ)
    (hq : ComputableInPolyTime qWidth encUnary encUnary) (C : QPTAlgorithm) (n : ℕ) :
    (measureInputThenRun qWidth hq C).qWidth n = qWidth n := by
  rfl

private theorem embedState_runSteps_evalBranch (C : QPTAlgorithm) (O : QuantumOracle)
    (cx : List Bool) {m W : ℕ} (hm : cx.length = m) (hW : C.width m ≤ W)
    (v : Fin (C.steps m) → Bool) :
    embedState (blockEmb 0 (by simpa using hW)) (fun _ => false)
        (runSteps O (C.width m) (fun l => C.stepOp (cx, l))
          (ket fun _ => false) (C.steps m) v) =
      embedState (blockEmb 0 (by simpa using (by rw [hm]; exact hW : C.width cx.length ≤ W)))
        (fun _ => false)
        (C.evalBranch O cx (ket fun _ => false) (C.steps cx.length)
          (v ∘ Fin.cast (congrArg C.steps hm))) := by
  subst hm
  rw [runSteps_evalBranch, initState_ket_false C cx.length]
  rfl

/-- Exact acceptance probability of `measureInputThenRun qWidth hq C`: measuring the quantum input
collapses `ψ` to a convex combination of classical executions of `C` weighted by
`‖ψ.ofLp w‖ ^ 2`. -/
theorem acceptProb_measureInputThenRun (qWidth : ℕ → ℕ)
    (hq : ComputableInPolyTime qWidth encUnary encUnary) (C : QPTAlgorithm)
    (O : QuantumOracle) (x : List Bool)
    (ψ : Qubits (qWidth x.length)) :
    (measureInputThenRun qWidth hq C).acceptProb O x
        (castQubits (measureInputThenRun_qWidth qWidth hq C x.length).symm ψ) =
      ∑ w : Fin (qWidth x.length) → Bool,
        ‖ψ.ofLp w‖ ^ 2 *
          C.classicalAcceptProb O (encPair encBits encBits (x, List.ofFn w)) := by
  let M := measureInputThenRun qWidth hq C
  let q := qWidth x.length
  let plen := 2 * x.length + 1 + q
  let S := C.steps plen
  let W := M.width x.length
  let WC := C.width plen
  have hqW : q ≤ W := le_max_left _ _
  have hWCW : WC ≤ W := le_max_right _ _
  have hcx_len : ∀ w : Fin q → Bool, (encPair encBits encBits (x, List.ofFn w)).length = plen :=
    fun w => by
      simp [plen, encBits_apply]
  let ψM : Qubits (M.qWidth x.length) := ψ
  rw [QPTAlgorithm.acceptProb_eq_sum]
  rw [show castQubits (measureInputThenRun_qWidth qWidth hq C x.length).symm ψ = ψM from
    castQubits_refl _ ψ]
  change ∑ h : Fin (2 * q + S) → Bool,
      (if (M.finish (x, List.ofFn h)).headD false then
        ‖M.evalBranch O x ψM (2 * q + S) h‖ ^ 2
      else 0) = _
  rw [← (appendBitsEquiv (2 * q) S).sum_comp, Fintype.sum_prod_type]
  have hbranch : ∀ (u : Fin (2 * q) → Bool) (v : Fin S → Bool),
      M.evalBranch O x ψM (2 * q + S) (appendBits u v) =
        if ∀ i : Fin q, oddBits q u i = false then
          let w := evenBits q u
          let cx := encPair encBits encBits (x, List.ofFn w)
          ψ.ofLp w • embedState
            (blockEmb 0 (by simpa using (show C.width cx.length ≤ W by rw [hcx_len w]; exact hWCW)))
            (fun _ => false)
            (C.evalBranch O cx (ket fun _ => false) (C.steps cx.length)
              (v ∘ Fin.cast (congrArg C.steps (hcx_len w))))
        else 0 := fun u v => by
    rw [runSteps_evalBranch, runSteps_append]
    have hp1 : runSteps O W (fun l => M.stepOp (x, l)) (M.initState x.length ψM) (2 * q) u =
        if ∀ i : Fin q, oddBits q u i = false then
          ψ.ofLp (evenBits q u) • ket (fun _ => false)
        else 0 := by
      rw [runSteps_congr O W (step₂ := resetOp) _ (fun l hl => by
        simp [M, measureInputThenRun, q, hl])]
      rw [QPTAlgorithm.initState_eq]
      exact runSteps_resetOp_embedState O hqW ψ u
    rw [hp1]
    split_ifs with hodd
    · rw [runSteps_smul, ← embedState_ket_false hWCW]
      let w := evenBits q u
      let cx := encPair encBits encBits (x, List.ofFn w)
      have hlen : cx.length = plen := hcx_len w
      have hmap : ∀ l : List Bool,
          (List.range q).map (fun i => (List.ofFn u ++ l).getD (2 * i) false) = List.ofFn w := by
        intro l
        have : ∀ i ∈ List.range q,
            (List.ofFn u ++ l).getD (2 * i) false = (List.ofFn u).getD (2 * i) false := by
          intro i hi
          have hiq : i < q := List.mem_range.mp hi
          have hlt : 2 * i < (List.ofFn u).length := by simp; omega
          simp [List.getD, List.getElem?_append_left hlt]
        rw [List.map_congr_left this, listRange_evenBits]
      have hstep2 : ∀ l : List Bool, l.length < S →
          M.stepOp (x, List.ofFn u ++ l) = sanitizeOp WC (C.stepOp (cx, l)) := fun l _ => by
        have hnotlt : ¬ (List.ofFn u ++ l).length < 2 * q := by simp
        have hdrop : (List.ofFn u ++ l).drop (2 * q) = l := by
          rw [List.drop_append_of_le_length (by simp)]
          simp
        simp only [M, measureInputThenRun, q, WC, plen, hnotlt, ↓reduceIte, hmap l, hdrop, cx]
      rw [runSteps_congr O W _ hstep2, runSteps_sanitize_embedState O hWCW]
      congr 1
      exact embedState_runSteps_evalBranch C O cx hlen hWCW v
    · rw [runSteps_zero_vec]
  have hfin : ∀ (u : Fin (2 * q) → Bool) (v : Fin S → Bool),
      M.finish (x, List.ofFn (appendBits u v)) =
        C.finish (encPair encBits encBits (x, List.ofFn (evenBits q u)), List.ofFn v) := by
    intro u v
    rw [listOfFn_appendBits]
    have hmap : (List.range q).map (fun i => (List.ofFn u ++ List.ofFn v).getD (2 * i) false) =
        List.ofFn (evenBits q u) := by
      have : ∀ i ∈ List.range q,
          (List.ofFn u ++ List.ofFn v).getD (2 * i) false =
            (List.ofFn u).getD (2 * i) false := fun i hi => by
        have hiq : i < q := List.mem_range.mp hi
        have hlt : 2 * i < (List.ofFn u).length := by simp; omega
        simp [List.getD, List.getElem?_append_left hlt]
      rw [List.map_congr_left this, listRange_evenBits]
    have hdrop : (List.ofFn u ++ List.ofFn v).drop (2 * q) = List.ofFn v := by
      rw [List.drop_append_of_le_length (by simp)]
      simp
    simp only [M, measureInputThenRun, q, hmap, hdrop]
  have hrew : ∀ u : Fin (2 * q) → Bool,
      (∑ v : Fin S → Bool,
        if (M.finish (x, List.ofFn (appendBits u v))).headD false then
          ‖M.evalBranch O x ψM (2 * q + S) (appendBits u v)‖ ^ 2
        else 0) =
      if ∀ i : Fin q, oddBits q u i = false then
        ‖ψ.ofLp (evenBits q u)‖ ^ 2 *
          C.classicalAcceptProb O (encPair encBits encBits (x, List.ofFn (evenBits q u)))
      else 0 := fun u => by
    by_cases hodd : ∀ i : Fin q, oddBits q u i = false
    · rw [ite_eq_left hodd]
      let w := evenBits q u
      let cx := encPair encBits encBits (x, List.ofFn w)
      have hsteps_eq : C.steps cx.length = S := congrArg C.steps (hcx_len w)
      rw [QPTAlgorithm.classicalAcceptProb_eq, QPTAlgorithm.acceptProb_eq_sum, Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.arrowCongr (finCongr hsteps_eq.symm) (Equiv.refl Bool)) _ _
        fun v => ?_
      rw [hfin u v, hbranch u v, ite_eq_left hodd]
      have hv_fn : List.ofFn (v ∘ Fin.cast hsteps_eq) = List.ofFn v := by
        apply List.ext_getElem
        · simp [hsteps_eq]
        · intro i hi₁ hi₂
          simp
      have heq_equiv : Equiv.arrowCongr (finCongr hsteps_eq.symm) (Equiv.refl Bool) v =
          v ∘ Fin.cast hsteps_eq := by
        funext i; rfl
      rw [heq_equiv, hv_fn]
      split_ifs
      · rw [norm_smul, LinearIsometry.norm_map, mul_pow]
      · simp
    · rw [ite_eq_right hodd]
      refine Finset.sum_eq_zero fun v _ => ?_
      rw [hbranch u v, ite_eq_right hodd]
      simp
  have hsum_rew :
      (∑ u : Fin (2 * q) → Bool, ∑ v : Fin S → Bool,
        if (M.finish (x, List.ofFn (appendBitsEquiv (2 * q) S (u, v)))).headD false then
          ‖M.evalBranch O x ψM (2 * q + S) (appendBitsEquiv (2 * q) S (u, v))‖ ^ 2
        else 0) =
      ∑ u : Fin (2 * q) → Bool,
        if ∀ i : Fin q, oddBits q u i = false then
          ‖ψ.ofLp (evenBits q u)‖ ^ 2 *
            C.classicalAcceptProb O (encPair encBits encBits (x, List.ofFn (evenBits q u)))
        else 0 :=
    Finset.sum_congr rfl fun u _ => hrew u
  rw [hsum_rew]
  rw [← (evenOddEquiv q).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hodd_iff : ∀ o : Fin q → Bool,
      (∀ i : Fin q, oddBits q ((evenOddEquiv q).symm (w, o)) i = false) ↔
        o = fun _ => false := fun o => by
    have h1 : oddBits q ((evenOddEquiv q).symm (w, o)) = o := by
      have := (evenOddEquiv q).apply_symm_apply (w, o)
      exact congrArg Prod.snd this
    rw [h1, funext_iff]
  have heven_eq : ∀ o : Fin q → Bool, evenBits q ((evenOddEquiv q).symm (w, o)) = w := fun o => by
    have := (evenOddEquiv q).apply_symm_apply (w, o)
    exact congrArg Prod.fst this
  simp_rw [hodd_iff, heven_eq]
  simp

private theorem castQubits_ofLp {a b : ℕ} (h : a = b) (v : Qubits a) (w : Fin b → Bool) :
    (castQubits h v).ofLp w = v.ofLp (w ∘ Fin.cast h) := by
  subst h
  rw [castQubits_refl]
  rfl

private theorem castQubits_trans {a b c : ℕ} (h₁ : a = b) (h₂ : b = c) (v : Qubits a) :
    castQubits (h₁.trans h₂) v = castQubits h₂ (castQubits h₁ v) := by
  subst h₁
  subst h₂
  rw [castQubits_refl, castQubits_refl]

/-- Specialized form of `acceptProb_measureInputThenRun` on a tensor-power state `|ν⟩^{⊗ t}`:
measuring the `t * n` input qubits produces `t` i.i.d. computational-basis samples from `|ν⟩`. -/
theorem acceptProb_measureInputThenRun_tensorPow (qWidth : ℕ → ℕ)
    (hq : ComputableInPolyTime qWidth encUnary encUnary) (C : QPTAlgorithm)
    (O : QuantumOracle) (x : List Bool) {t n : ℕ}
    (htn : (measureInputThenRun qWidth hq C).qWidth x.length = t * n) (ν : Qubits n) :
    (measureInputThenRun qWidth hq C).acceptProb O x
        (castQubits htn.symm (stateTensorPow t ν)) =
      ∑ zs : Fin t → Fin n → Bool,
        (∏ r : Fin t, ‖ν.ofLp (zs r)‖ ^ 2) *
          C.classicalAcceptProb O
            (encPair encBits encBits
              (x, List.ofFn ((blockSplitEquiv t n).symm zs ∘ Fin.cast htn))) := by
  have htn' : qWidth x.length = t * n := by
    simpa [measureInputThenRun_qWidth] using htn
  have hcast_eq0 : castQubits htn.symm (stateTensorPow t ν) =
      castQubits (measureInputThenRun_qWidth qWidth hq C x.length).symm
        (castQubits htn'.symm (stateTensorPow t ν)) :=
    castQubits_trans htn'.symm (measureInputThenRun_qWidth qWidth hq C x.length).symm _
  rw [hcast_eq0, acceptProb_measureInputThenRun qWidth hq C O x]
  let e : (Fin (qWidth x.length) → Bool) ≃ (Fin t → Fin n → Bool) :=
    (Equiv.arrowCongr (finCongr htn') (Equiv.refl Bool)).trans (blockSplitEquiv t n)
  refine Fintype.sum_equiv e _ _ fun w => ?_
  have hcast_eq : List.ofFn ((blockSplitEquiv t n).symm (e w) ∘ Fin.cast htn) = List.ofFn w := by
    have hcomp : (blockSplitEquiv t n).symm (e w) = w ∘ Fin.cast htn'.symm := by
      funext j
      simp [e]
    apply List.ext_getElem
    · simp [measureInputThenRun_qWidth]
    · intro i hi₁ hi₂
      simp only [List.getElem_ofFn, Function.comp_apply]
      have hidx : i < t * n := by
        simp only [List.length_ofFn, htn] at hi₁
        exact hi₁
      have h1 := congrFun hcomp ⟨i, hidx⟩
      simpa [Fin.cast] using h1
  rw [hcast_eq]
  congr 1
  rw [castQubits_ofLp, stateTensorPow_ofLp, norm_prod, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun r _ => ?_
  have harg : blockSplit t n (w ∘ Fin.cast htn'.symm) r = e w r :=
    funext fun i => (blockSplitEquiv_apply t n (w ∘ Fin.cast htn'.symm) r i).symm
  rw [harg]


end Papers.arxiv_2402_13324
