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
public import Papers.arxiv_2403_02543.GFHash
public import Papers.arxiv_2403_02543.JuggleEscape
public import Papers.arxiv_2403_02543.ReversibleClean

import CslibFrontier.Computability.Circuit.Boolean.Encoding
import CslibFrontier.Computability.Circuit.Boolean.EvaluationTime
import CslibFrontier.Computability.Circuit.Quantum.Reversible
import CslibFrontier.Computability.Complexity.Problems.CircuitValue.Compilation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimePrimitives
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2403_02543.PDQMASimCore

/-!
# Wire Remapping, Classical Gate Determinism, and Clean Reversible `gfHash3` Compilation

Provides wire-remapping for classical `GateCode` circuits (`remapGateCode`), deterministic
hidden-variable transitions for classical circuits on functional states
(`hvTrans_codesToDQPGates_eq_one_of_functional`), Hadamard-layer zero-seed transitions
(`hvTrans_hadamardSeq_zero_eq`, `hvTrans_hadamardSeq_rev_zero_eq_one`), and P-uniform zero-garbage
reversible compilation of the `3`-wise independent hash family `gfHash3Bits`
(`exists_cleanHashCircuitFamily`).

## Main definitions

* `Papers.arxiv_2403_02543.remapGateCode`: relabel wire indices of a `GateCode`.
* `Papers.arxiv_2403_02543.hashParamBits`, `hashInLen`, `hashMapBits`:
  parameterized P-time `3`-wise independent hash family interface.

## Main results

* `Papers.arxiv_2403_02543.hvTrans_codesToDQPGates_eq_one_of_functional`: every classical gate
  list targeting wires outside a functional register induces deterministic transition `= 1`.
* `Papers.arxiv_2403_02543.exists_cleanHashCircuitFamily`: P-uniform zero-garbage compilation of
  `gfHash3Bits` never targeting input or seed wires.
-/

public section

namespace Papers.arxiv_2403_02543

open Cslib Cslib.Quantum Cslib.Quantum.GateCode Cslib.BitString Cslib.Probability
open Cslib.Circuits Cslib.Circuits.Boolean Turing.MultiTapeTM ComputableInPolyTime
open Matrix Finset Real
open scoped BigOperators

/-! ### Part 1: Wire Remapping and Classical Circuit Determinism -/

/-- Relabel all wire indices of a `GateCode` by a wire map `σ : ℕ → ℕ`. -/
@[expose] def remapGateCode (σ : ℕ → ℕ) (g : GateCode) : GateCode :=
  (g.1, σ g.2.1, g.2.2.map σ)

theorem remapGateCode_target (σ : ℕ → ℕ) (g : GateCode) :
    target (remapGateCode σ g) = σ (target g) := rfl

theorem remapGateCode_controls (σ : ℕ → ℕ) (g : GateCode) :
    controls (remapGateCode σ g) = (controls g).map σ := rfl

theorem isClassical_remapGateCode {W₀ m : ℕ} {σ : ℕ → ℕ}
    (hσ_lt : ∀ p < W₀, σ p < m)
    (hσ_inj : ∀ p₁ < W₀, ∀ p₂ < W₀, σ p₁ = σ p₂ → p₁ = p₂)
    {gs : List GateCode} (hgs : IsClassical W₀ gs) :
    IsClassical m (gs.map (remapGateCode σ)) := by
  intro g hg
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hg
  have ⟨h1, hwf⟩ := hgs c hc
  rcases c with ⟨b, t, cs⟩
  subst h1
  rcases hwf with ⟨hlen, hnd, hlt⟩
  refine ⟨rfl, by simp [hlen], ?_, ?_⟩
  · have hmap : σ t :: cs.map σ = (t :: cs).map σ := rfl
    dsimp only [remapGateCode]
    rw [hmap]
    exact hnd.map_on fun a ha b hb hab => hσ_inj a (hlt a ha) b (hlt b hb) hab
  · intro q hq
    have hmap : σ t :: cs.map σ = (t :: cs).map σ := rfl
    dsimp only [remapGateCode] at hq
    rw [hmap, List.mem_map] at hq
    obtain ⟨p, hp, rfl⟩ := hq
    exact hσ_lt p (hlt p hp)

/-- Pull back an `m`-qubit basis bitstring along `σ : [0, W₀) → [0, m)`. -/
@[expose] def pullbackBits {W₀ m : ℕ} (σ : ℕ → ℕ) (hσ_lt : ∀ p < W₀, σ p < m)
    (X : Fin m → Bool) : Fin W₀ → Bool :=
  fun i => X ⟨σ i.val, hσ_lt i.val i.isLt⟩

theorem pullbackBits_apply {W₀ m : ℕ} (σ : ℕ → ℕ) (hσ_lt : ∀ p < W₀, σ p < m)
    (X : Fin m → Bool) (i : Fin W₀) :
    pullbackBits σ hσ_lt X i = X ⟨σ i.val, hσ_lt i.val i.isLt⟩ := rfl

theorem classicalStep_remapGateCode {W₀ m : ℕ} {σ : ℕ → ℕ}
    (hσ_lt : ∀ p < W₀, σ p < m)
    (hσ_inj : ∀ p₁ < W₀, ∀ p₂ < W₀, σ p₁ = σ p₂ → p₁ = p₂)
    {c : GateCode} (hc1 : c.1 = false) (hc : c.WellFormed W₀) (X : Fin m → Bool) :
    (∀ i : Fin W₀, classicalStep (remapGateCode σ c) X ⟨σ i.val, hσ_lt i.val i.isLt⟩ =
      classicalStep c (pullbackBits σ hσ_lt X) i) ∧
    (∀ j : Fin m, (∀ i : Fin W₀, σ i.val ≠ j.val) →
      classicalStep (remapGateCode σ c) X j = X j) := by
  rcases c with ⟨b, t, cs⟩
  subst hc1
  rcases hc with ⟨_, _, hlt⟩
  have ht_lt : target (false, t, cs) < W₀ := hlt t List.mem_cons_self
  have hctrls : (controls (remapGateCode σ (false, t, cs))).all (readBit X) =
      (controls (false, t, cs)).all (readBit (pullbackBits σ hσ_lt X)) := by
    rw [remapGateCode_controls, List.all_map]
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true, Function.comp_apply]
    refine forall_congr' fun q => imp_congr_right fun hq => ?_
    have hq_lt : q < W₀ := hlt q (List.mem_cons_of_mem _ hq)
    rw [readBit_of_lt X (hσ_lt q hq_lt), readBit_of_lt (pullbackBits σ hσ_lt X) hq_lt]
    rfl
  constructor
  · intro i
    have h1 := readBit_classicalStep (remapGateCode σ (false, t, cs)) X (σ i.val)
    have h2 := readBit_classicalStep (false, t, cs) (pullbackBits σ hσ_lt X) i.val
    rw [readBit_of_lt _ (hσ_lt i.val i.isLt), readBit_of_lt _ (hσ_lt i.val i.isLt)] at h1
    rw [readBit_of_lt _ i.isLt, readBit_of_lt _ i.isLt] at h2
    rw [h1, h2, hctrls, remapGateCode_target]
    have hiff : (σ i.val = σ (target (false, t, cs)) ∧ σ (target (false, t, cs)) < m) ↔
        (i.val = target (false, t, cs) ∧ target (false, t, cs) < W₀) :=
      ⟨fun h => ⟨hσ_inj i.val i.isLt (target (false, t, cs)) ht_lt h.1, ht_lt⟩,
       fun h => ⟨congrArg σ h.1, hσ_lt (target (false, t, cs)) ht_lt⟩⟩
    rw [decide_eq_decide.mpr hiff]
    rfl
  · intro j hnot
    have h1 := readBit_classicalStep (remapGateCode σ (false, t, cs)) X j.val
    rw [readBit_of_lt _ j.isLt, readBit_of_lt _ j.isLt, remapGateCode_target] at h1
    have hne : ¬ (j.val = σ (target (false, t, cs)) ∧ σ (target (false, t, cs)) < m) := fun h =>
      hnot ⟨target (false, t, cs), ht_lt⟩ h.1.symm
    rw [h1, decide_eq_false hne, Bool.false_and, Bool.xor_false]

theorem classicalRun_remapGateCode {W₀ m : ℕ} {σ : ℕ → ℕ}
    (hσ_lt : ∀ p < W₀, σ p < m)
    (hσ_inj : ∀ p₁ < W₀, ∀ p₂ < W₀, σ p₁ = σ p₂ → p₁ = p₂)
    {gs : List GateCode} (hgs : IsClassical W₀ gs) (X : Fin m → Bool) :
    (∀ i : Fin W₀, classicalRun (gs.map (remapGateCode σ)) X ⟨σ i.val, hσ_lt i.val i.isLt⟩ =
      classicalRun gs (pullbackBits σ hσ_lt X) i) ∧
    (∀ j : Fin m, (∀ i : Fin W₀, σ i.val ≠ j.val) →
      classicalRun (gs.map (remapGateCode σ)) X j = X j) := by
  induction gs generalizing X with
  | nil => exact ⟨fun _ => rfl, fun _ _ => rfl⟩
  | cons c cs ih =>
    have hc := hgs c List.mem_cons_self
    have hcs : IsClassical W₀ cs := fun g hg => hgs g (List.mem_cons_of_mem _ hg)
    have hstep := classicalStep_remapGateCode hσ_lt hσ_inj hc.1 hc.2 X
    have hpb : pullbackBits σ hσ_lt (classicalStep (remapGateCode σ c) X) =
        classicalStep c (pullbackBits σ hσ_lt X) := funext hstep.1
    have ⟨h1, h2⟩ := ih hcs (classicalStep (remapGateCode σ c) X)
    rw [List.map_cons, classicalRun_cons, classicalRun_cons, ← hpb]
    exact ⟨h1, fun j hj => (h2 j hj).trans (hstep.2 j hj)⟩

theorem cleanCodes_target_ge (inLen outLen : ℕ) (x : List Bool)
    (code : List (Op × List ℕ) × List ℕ) :
    ∀ c ∈ cleanCodes inLen outLen x code, inLen ≤ target c := by
  have hload : ∀ c ∈ loadBitsCodes inLen x, inLen ≤ target c := by
    intro c hc
    rw [loadBitsCodes_eq] at hc
    rw [List.mem_flatMap] at hc
    obtain ⟨i, _, hci⟩ := hc
    split_ifs at hci with h
    · simp only [List.mem_singleton] at hci; subst hci; simp [target_mk]
    · simp at hci
  have hfwd : ∀ c ∈ Reversible.codes (inLen + x.length)
      (inLen + x.length + code.1.length) code.1, inLen ≤ target c := by
    intro c hc
    unfold Reversible.codes at hc
    rw [List.mem_flatMap] at hc
    obtain ⟨⟨g, idx⟩, _, hgc⟩ := hc
    rcases g with ⟨op, args⟩
    cases op <;> simp only [Reversible.gateCodes] at hgc <;> (try split_ifs at hgc) <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hgc <;>
      rcases hgc with rfl | rfl | rfl <;>
      simp only [target_mk] <;> omega
  have hcopy : ∀ c ∈ copyOutCodes (inLen + x.length + code.1.length)
      (inLen + x.length + code.1.length + 1) code.2 outLen, inLen ≤ target c := by
    intro c hc
    rw [copyOutCodes_eq] at hc
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc
    simp only [target_mk]; omega
  intro c hc
  rw [cleanCodes_eq] at hc
  simp only [List.mem_append, List.mem_reverse] at hc
  rcases hc with ((((hc | hc) | hc) | hc) | hc)
  · exact hload c hc
  · exact hfwd c hc
  · exact hcopy c hc
  · exact hfwd c hc
  · exact hload c hc

theorem dqpGate_eval_add (m : ℕ) (g : DQPGate) (u v : Qubits m) :
    g.eval m (u + v) = g.eval m u + g.eval m v := by
  simp only [DQPGate.eval_eq]
  cases g.toPlacedGate m with
  | none => rfl
  | some p => exact map_add _ u v

theorem dqpGate_eval_smul (m : ℕ) (g : DQPGate) (c : ℂ) (u : Qubits m) :
    g.eval m (c • u) = c • g.eval m u := by
  simp only [DQPGate.eval_eq]
  cases g.toPlacedGate m with
  | none => rfl
  | some p => exact map_smul _ c u

theorem stateAt_add (m : ℕ) (gs : List DQPGate) (u v : Qubits m) (t : ℕ) :
    stateAt m gs (u + v) t = stateAt m gs u t + stateAt m gs v t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [stateAt_succ, ih]
    cases gs[t]? with
    | none => rfl
    | some g => exact dqpGate_eval_add m g _ _

theorem stateAt_smul (m : ℕ) (gs : List DQPGate) (c : ℂ) (u : Qubits m) (t : ℕ) :
    stateAt m gs (c • u) t = c • stateAt m gs u t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [stateAt_succ, ih]
    cases gs[t]? with
    | none => rfl
    | some g => exact dqpGate_eval_smul m g c _

theorem stateAt_sum {ι : Type*} (s : Finset ι) (m : ℕ) (gs : List DQPGate)
    (f : ι → Qubits m) (t : ℕ) :
    stateAt m gs (∑ i ∈ s, f i) t = ∑ i ∈ s, stateAt m gs (f i) t := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : ∀ k, stateAt m gs 0 k = 0 := fun k => by
      have := stateAt_smul m gs 0 0 k; simpa using this
    simp [h0]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, stateAt_add, ih]

theorem stateAt_codesToDQPGates_apply {m : ℕ} {cs : List GateCode} (hcs : IsClassical m cs)
    (ψ : Qubits m) (y : Fin m → Bool) :
    (stateAt m (codesToDQPGates cs) ψ cs.length).ofLp y = ψ.ofLp (classicalRun cs.reverse y) := by
  have hexp : ψ = ∑ x : Fin m → Bool, ψ.ofLp x • ket x := by
    ext z; rw [WithLp.ofLp_sum]; simp [ket, Pi.single_apply]
  conv_lhs => rw [hexp]
  rw [stateAt_sum]
  simp_rw [stateAt_smul, stateAt_codesToDQPGates_ket hcs]
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  have hbij (x : Fin m → Bool) : classicalRun cs x = y ↔ x = classicalRun cs.reverse y := by
    rw [classicalRun_reverse_eq_classicalUnrun]
    exact ⟨fun h => by rw [← h, classicalUnrun_classicalRun hcs],
      fun h => by rw [h, classicalRun_classicalUnrun hcs]⟩
  rw [Finset.sum_eq_single (classicalRun cs.reverse y)]
  · simp [ket, (hbij _).mpr rfl]
  · intro x _ hne
    have hneq : classicalRun cs x ≠ y := fun h => hne ((hbij x).mp h)
    simp [ket, hneq.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem stateAt_codesToDQPGates_rev_cancel {m : ℕ} {cs : List GateCode} (hcs : IsClassical m cs)
    (ψ : Qubits m) :
    stateAt m (codesToDQPGates cs.reverse)
      (stateAt m (codesToDQPGates cs) ψ cs.length) cs.length = ψ := by
  ext y
  have hlen : cs.reverse.length = cs.length := List.length_reverse
  rw [← hlen, stateAt_codesToDQPGates_apply (isClassical_reverse hcs), List.reverse_reverse, hlen,
    stateAt_codesToDQPGates_apply hcs, classicalRun_reverse_eq_classicalUnrun,
    classicalUnrun_classicalRun hcs]

/-- Single classical gate determinism: if `c` is a well-formed classical gate with target `t`
and `ψ_a` has no amplitude on the `t`-flipped partner of `x`, then `hvStep` deterministically moves
`x` to `classicalStep c x` with probability `1`. -/
theorem hvStep_classical_eq_one_of_unique {T : HiddenVariableTheory}
    (hM : MarginalizationAxiom T) (hI : IndifferenceAxiom T)
    (m : ℕ) (gs : List DQPGate) {ψ₀ : Qubits m} (hψ₀ : ‖ψ₀‖ = 1)
    {a : ℕ} (ha : a < gs.length) {c : GateCode} (hc1 : c.1 = false) (hc2 : c.WellFormed m)
    (hga : gs[a]'ha = gateCodeToDQPGate c)
    (x : Fin m → Bool)
    (hx_pos : 0 < ‖(stateAt m gs ψ₀ a).ofLp x‖ ^ 2)
    (ht_lt : target c < m)
    (hflip0 : (stateAt m gs ψ₀ a).ofLp (Function.update x ⟨target c, ht_lt⟩
      (!x ⟨target c, ht_lt⟩)) = 0) :
    hvStep T m gs ψ₀ a (BitString.equivFin m x) (BitString.equivFin m (classicalStep c x)) = 1 := by
  let x' : Fin m → Bool := Function.update x ⟨target c, ht_lt⟩ (!x ⟨target c, ht_lt⟩)
  let P : Set (Fin (2 ^ m)) := {BitString.equivFin m x, BitString.equivFin m x'}
  have hwf : (gateCodeToDQPGate c).WellFormed m := wellFormed_gateCodeToDQPGate hc1 hc2
  have htw : (gateCodeToDQPGate c).targetWire = target c := by
    rcases c with ⟨b, t, cs⟩; subst hc1
    rcases cs with _ | ⟨c₁, _ | ⟨c₂, _ | _⟩⟩ <;> rfl
  have hP_inv : ∀ z : Fin m → Bool, BitString.equivFin m z ∈ P ↔
      BitString.equivFin m (Function.update z ⟨(gateCodeToDQPGate c).targetWire, by omega⟩
        (!z ⟨(gateCodeToDQPGate c).targetWire, by omega⟩)) ∈ P := by
    intro z
    have hidx : (⟨(gateCodeToDQPGate c).targetWire, by omega⟩ : Fin m) = ⟨target c, ht_lt⟩ :=
      Fin.ext htw
    rw [hidx]
    have hxx' : Function.update x' ⟨target c, ht_lt⟩ (!x' ⟨target c, ht_lt⟩) = x := by
      simp [x', Function.update_idem]
    simp only [P, Set.mem_insert_iff, Set.mem_singleton_iff, Equiv.apply_eq_iff_eq]
    constructor
    · rintro (rfl | rfl)
      · exact Or.inr rfl
      · exact Or.inl hxx'
    · intro hor
      have hz : z = Function.update (Function.update z ⟨target c, ht_lt⟩ (!z ⟨target c, ht_lt⟩))
          ⟨target c, ht_lt⟩ (!(Function.update z ⟨target c, ht_lt⟩ (!z ⟨target c, ht_lt⟩))
            ⟨target c, ht_lt⟩) := by simp [Function.update_idem]
      rcases hor with h | h
      · exact Or.inr (by rw [hz, h])
      · exact Or.inl (by rw [hz, h, hxx'])
  have hP_blk : IsMatrixBlock (hvTrans T m gs ψ₀ a 1) P := by
    rw [hvTrans_one]
    refine isMatrixBlock_hvStep hI m gs hψ₀ ha ?_
    rw [hga]
    exact isMatrixBlock_dqpGate_of_invariant hwf hP_inv
  have hcs_mem : classicalStep c x = x ∨ classicalStep c x = x' := by
    by_cases hctrl : (controls c).all (readBit x) = true
    · right; funext i
      have h1 := readBit_classicalStep c x i.val
      rw [readBit_of_lt _ i.isLt, readBit_of_lt _ i.isLt, hctrl, Bool.and_true] at h1
      rw [h1]
      by_cases hi : i.val = target c
      · have hieq : i = ⟨target c, ht_lt⟩ := Fin.ext hi
        dsimp only [x']; rw [hieq, Function.update_self]; simp [ht_lt]
      · have hine : i ≠ ⟨target c, ht_lt⟩ := Fin.ne_of_val_ne hi
        dsimp only [x']; rw [Function.update_of_ne hine]; simp [hi]
    · left; funext i
      have h1 := readBit_classicalStep c x i.val
      rw [readBit_of_lt _ i.isLt, readBit_of_lt _ i.isLt,
        Bool.eq_false_iff.mpr hctrl, Bool.and_false, Bool.xor_false] at h1
      exact h1
  have hnext_apply (y : Fin m → Bool) :
      (stateAt m gs ψ₀ (a + 1)).ofLp y = (stateAt m gs ψ₀ a).ofLp (classicalStep c y) := by
    have h1 : stateAt m gs ψ₀ (a + 1) = (gateCodeToDQPGate c).eval m (stateAt m gs ψ₀ a) := by
      simp [stateAt_succ, ha, hga]
    rw [h1]
    have h2 := stateAt_codesToDQPGates_apply (cs := [c]) (fun g hg => by
      simp only [List.mem_singleton] at hg; subst hg; exact ⟨hc1, hc2⟩) (stateAt m gs ψ₀ a) y
    simpa [codesToDQPGates_eq, stateAt_succ, stateAt_zero, classicalRun] using h2
  have hcs_invol (z : Fin m → Bool) : classicalStep c (classicalStep c z) = z := by
    have hcl : IsClassical m [c] := fun g hg => by
      simp only [List.mem_singleton] at hg; subst hg; exact ⟨hc1, hc2⟩
    simpa [classicalRun, classicalUnrun] using classicalUnrun_classicalRun hcl z
  have hcs_in_P : BitString.equivFin m (classicalStep c x) ∈ P := by
    rcases hcs_mem with h | h
    · left; exact congrArg (BitString.equivFin m) h
    · right; exact congrArg (BitString.equivFin m) h
  have hres := hvTrans_unique_output_eq hM m gs hψ₀ (by omega) hP_blk hcs_in_P
    (fun j hj hjne => by
      rw [hnext_apply]
      have hne_cs : (BitString.equivFin m).symm j ≠ classicalStep c x :=
        fun h => hjne ((BitString.equivFin m).symm.injective (by
          simpa [Equiv.symm_apply_apply] using h))
      rcases hj with rfl | rfl
      · simp only [Equiv.symm_apply_apply] at hne_cs ⊢
        rcases hcs_mem with h | h
        · exact absurd h.symm hne_cs
        · rw [h]; exact hflip0
      · simp only [Equiv.symm_apply_apply] at hne_cs ⊢
        rcases hcs_mem with h | h
        · have hcs_x' : classicalStep c x' = x' := by
            by_contra hne
            have hinv : classicalStep c (classicalStep c x') = x' := hcs_invol x'
            have hcases : classicalStep c x' = x' ∨ classicalStep c x' = x := by
              by_cases hctrl : (controls c).all (readBit x') = true
              · right; funext i
                have h1 := readBit_classicalStep c x' i.val
                rw [readBit_of_lt _ i.isLt, readBit_of_lt _ i.isLt, hctrl, Bool.and_true] at h1
                rw [h1]
                by_cases hi : i.val = target c
                · have hieq : i = ⟨target c, ht_lt⟩ := Fin.ext hi
                  rw [hieq]; simp [x', ht_lt]
                · have hine : i ≠ ⟨target c, ht_lt⟩ := Fin.ne_of_val_ne hi
                  simp [x', hi, Function.update_of_ne hine]
              · left; funext i
                have h1 := readBit_classicalStep c x' i.val
                rw [readBit_of_lt _ i.isLt, readBit_of_lt _ i.isLt,
                  Bool.eq_false_iff.mpr hctrl, Bool.and_false, Bool.xor_false] at h1
                exact h1
            rcases hcases with h' | h'
            · exact hne h'
            · have : x' = x := by rw [← hinv, h', h]
              have hne_xx' : x' ≠ x := fun heq => by
                have := congrFun heq ⟨target c, ht_lt⟩; simp [x'] at this
              exact hne_xx' this
          rw [hcs_x']; exact hflip0
        · exact absurd h.symm hne_cs)
    (Or.inl rfl) (by simpa using hx_pos)
  rwa [hvTrans_one] at hres

/-- **Universal Classical Determinism Theorem**: if `cs` is any classical gate list on `m` qubits
whose target wires are disjoint from an input wire set `InSet`, and the state `ψ_a` at step `a` is
functional on `InSet` (basis states in `supp(ψ_a)` are uniquely determined by their `InSet` bits),
then every `x ∈ supp(ψ_a)` transitions deterministically to `classicalRun cs x` with probability
`1`. -/
theorem hvTrans_codesToDQPGates_eq_one_of_functional {T : HiddenVariableTheory}
    (hM : MarginalizationAxiom T) (hI : IndifferenceAxiom T)
    (m : ℕ) (gs : List DQPGate) {ψ₀ : Qubits m} (hψ₀ : ‖ψ₀‖ = 1)
    (InSet : Set (Fin m))
    (cs : List GateCode) (hcs : IsClassical m cs)
    (hdisj : ∀ c ∈ cs, ∀ i ∈ InSet, target c ≠ i.val)
    {a : ℕ}
    (hslice : ∀ s : ℕ, (hs : s < cs.length) →
      ∃ hlt : a + s < gs.length, gs[a + s]'hlt = gateCodeToDQPGate (cs[s]'hs))
    (hfunc : ∀ u v : Fin m → Bool,
      (stateAt m gs ψ₀ a).ofLp u ≠ 0 → (stateAt m gs ψ₀ a).ofLp v ≠ 0 →
      (∀ i ∈ InSet, u i = v i) → u = v)
    (x : Fin m → Bool) (hx_pos : 0 < ‖(stateAt m gs ψ₀ a).ofLp x‖ ^ 2) :
    hvTrans T m gs ψ₀ a cs.length (BitString.equivFin m x)
      (BitString.equivFin m (classicalRun cs x)) = 1 := by
  induction cs generalizing a x with
  | nil => simp [hvTrans_zero, classicalRun]
  | cons c cs ih =>
    have hc := hcs c List.mem_cons_self
    have hcs' : IsClassical m cs := fun g hg => hcs g (List.mem_cons_of_mem _ hg)
    have ht_lt : target c < m := by
      rcases c with ⟨b, t, ctrls⟩
      have h1 := hc.1; subst h1
      exact hc.2.2.2 t List.mem_cons_self
    obtain ⟨ha_lt, hga⟩ := hslice 0 (Nat.zero_lt_succ _)
    simp only [Nat.add_zero, List.getElem_cons_zero] at ha_lt hga
    have hflip0 : (stateAt m gs ψ₀ a).ofLp (Function.update x ⟨target c, ht_lt⟩
        (!x ⟨target c, ht_lt⟩)) = 0 := by
      by_contra hne
      have hx_ne : (stateAt m gs ψ₀ a).ofLp x ≠ 0 := fun h0 => by
        rw [h0, norm_zero, zero_pow two_ne_zero] at hx_pos; exact lt_irrefl 0 hx_pos
      have heq := hfunc x _ hx_ne hne fun i hi => by
        have hne_i : i ≠ ⟨target c, ht_lt⟩ :=
          Fin.ne_of_val_ne (Ne.symm (hdisj c List.mem_cons_self i hi))
        exact (Function.update_of_ne hne_i _ _).symm
      have hbit := congrFun heq ⟨target c, ht_lt⟩
      simp at hbit
    have hstep1 : hvStep T m gs ψ₀ a (BitString.equivFin m x)
        (BitString.equivFin m (classicalStep c x)) = 1 :=
      hvStep_classical_eq_one_of_unique hM hI m gs hψ₀ ha_lt hc.1 hc.2 hga x hx_pos ht_lt hflip0
    have hnext_apply (y : Fin m → Bool) :
        (stateAt m gs ψ₀ (a + 1)).ofLp y = (stateAt m gs ψ₀ a).ofLp (classicalStep c y) := by
      have h1 : stateAt m gs ψ₀ (a + 1) = (gateCodeToDQPGate c).eval m (stateAt m gs ψ₀ a) := by
        simp [stateAt_succ, ha_lt, hga]
      rw [h1]
      have h2 := stateAt_codesToDQPGates_apply (cs := [c]) (fun g hg => by
        simp only [List.mem_singleton] at hg; subst hg; exact hc) (stateAt m gs ψ₀ a) y
      simpa [codesToDQPGates_eq, stateAt_succ, stateAt_zero, classicalRun] using h2
    have hcs_invol (z : Fin m → Bool) : classicalStep c (classicalStep c z) = z := by
      have hcl : IsClassical m [c] := fun g hg => by
        simp only [List.mem_singleton] at hg; subst hg; exact hc
      simpa [classicalRun, classicalUnrun] using classicalUnrun_classicalRun hcl z
    have hcs_in (z : Fin m → Bool) (i : Fin m) (hi : i ∈ InSet) :
        classicalStep c z i = z i := by
      have h1 := readBit_classicalStep c z i.val
      rw [readBit_of_lt _ i.isLt, readBit_of_lt _ i.isLt] at h1
      have hne : ¬ (i.val = target c ∧ target c < m) :=
        fun h => hdisj c List.mem_cons_self i hi h.1.symm
      rw [h1, decide_eq_false hne, Bool.false_and, Bool.xor_false]
    have hfunc1 : ∀ u v : Fin m → Bool,
        (stateAt m gs ψ₀ (a + 1)).ofLp u ≠ 0 → (stateAt m gs ψ₀ (a + 1)).ofLp v ≠ 0 →
        (∀ i ∈ InSet, u i = v i) → u = v := by
      intro u v hu hv hag
      rw [hnext_apply] at hu hv
      have heq := hfunc (classicalStep c u) (classicalStep c v) hu hv fun i hi => by
        rw [hcs_in u i hi, hcs_in v i hi]; exact hag i hi
      rw [← hcs_invol u, ← hcs_invol v, heq]
    have hx1_pos : 0 < ‖(stateAt m gs ψ₀ (a + 1)).ofLp (classicalStep c x)‖ ^ 2 := by
      rw [hnext_apply, hcs_invol]; exact hx_pos
    have hrest : hvTrans T m gs ψ₀ (a + 1) cs.length
        (BitString.equivFin m (classicalStep c x))
        (BitString.equivFin m (classicalRun cs (classicalStep c x))) = 1 :=
      ih hcs' (fun g hg => hdisj g (List.mem_cons_of_mem _ hg))
        (fun s hs => by
          obtain ⟨hlt, hge⟩ := hslice (s + 1) (Nat.succ_lt_succ hs)
          refine ⟨by omega, ?_⟩
          have hidx : gs[a + 1 + s]'(by omega) = gs[a + (s + 1)]'hlt := by congr 1; omega
          exact hidx.trans hge)
        hfunc1 (classicalStep c x) hx1_pos
    rw [List.length_cons, show cs.length + 1 = 1 + cs.length by omega, hvTrans_add,
      Matrix.mul_apply, classicalRun_cons]
    have hst1 := isRowStochastic_hvTrans T m gs hψ₀ a 1
    have hst2 := isRowStochastic_hvTrans T m gs hψ₀ (a + 1) cs.length
    have hzero : ∀ k : Fin (2 ^ m), k ≠ BitString.equivFin m (classicalStep c x) →
        hvTrans T m gs ψ₀ a 1 (BitString.equivFin m x) k = 0 := by
      intro k hne
      have htot := hst1.2 (BitString.equivFin m x)
      rw [hvTrans_one] at htot ⊢
      have hsum_er : ∑ j ∈ Finset.univ.erase (BitString.equivFin m (classicalStep c x)),
          hvStep T m gs ψ₀ a (BitString.equivFin m x) j = 0 := by
        have := Finset.add_sum_erase Finset.univ
          (fun j => hvStep T m gs ψ₀ a (BitString.equivFin m x) j)
          (Finset.mem_univ (BitString.equivFin m (classicalStep c x)))
        linarith
      exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
        (isRowStochastic_hvStep T m gs hψ₀ a).1 _ j).mp hsum_er k
        (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ k⟩)
    rw [Finset.sum_eq_single (BitString.equivFin m (classicalStep c x))
      (fun k _ hne => by rw [hzero k hne, zero_mul]) (fun h => absurd (Finset.mem_univ _) h),
      hvTrans_one, hstep1, one_mul, hrest]

/-- Applying `hadamardSeq seedStart seedLen` when all qubits in `[seedStart, seedStart + seedLen)`
are initially `false` transitions each basis state `x` uniformly to `patchBits ... x s` with
probability `(1 / 2) ^ seedLen`. -/
theorem hvTrans_hadamardSeq_zero_eq {T : HiddenVariableTheory}
    (hM : MarginalizationAxiom T) (hI : IndifferenceAxiom T)
    (m seedStart seedLen : ℕ) (hseed : seedStart + seedLen ≤ m)
    (gs : List DQPGate) {ψ₀ : Qubits m} (hψ₀ : ‖ψ₀‖ = 1) {a : ℕ}
    (hslice : ∀ r : ℕ, (hr : r < seedLen) →
      ∃ hlt : a + r < gs.length, gs[a + r]'hlt = .hadamard (seedStart + r))
    (hzero : ∀ z : Fin m → Bool, (stateAt m gs ψ₀ a).ofLp z ≠ 0 →
      ∀ j : Fin seedLen, z ⟨seedStart + j.val, by omega⟩ = false)
    (x : Fin m → Bool) (hx_pos : 0 < ‖(stateAt m gs ψ₀ a).ofLp x‖ ^ 2)
    (s : Fin seedLen → Bool) :
    hvTrans T m gs ψ₀ a seedLen (BitString.equivFin m x)
      (BitString.equivFin m (patchBits seedStart seedLen hseed x s)) = (1 / 2 : ℝ) ^ seedLen := by
  by_cases h0 : seedLen = 0
  · subst h0
    have hp : patchBits seedStart 0 hseed x s = x := funext fun i => by simp [patchBits_apply]
    rw [hp]; simp [hvTrans_zero, Matrix.one_apply_eq]
  have ha_le : a + seedLen ≤ gs.length := by
    obtain ⟨hlt, _⟩ := hslice (seedLen - 1) (by omega); omega
  let Bx : Set (Fin (2 ^ m)) :=
    {i | ∀ k : Fin m, (k.val < seedStart ∨ seedStart + seedLen ≤ k.val) →
      (BitString.equivFin m).symm i k = x k}
  have hBx_blk : IsMatrixBlock (hvTrans T m gs ψ₀ a seedLen) Bx := by
    refine isMatrixBlock_hvTrans hI m gs hψ₀ ha_le fun r hr => ?_
    obtain ⟨_, hgr⟩ := hslice r hr
    rw [hgr]
    refine isMatrixBlock_dqpGate_of_invariant
      (by rw [DQPGate.wellFormed_hadamard]; omega) fun z => ?_
    simp only [Bx, Set.mem_ofPred_eq, Equiv.symm_apply_apply]
    refine forall_congr' fun k => imp_congr_right fun hk => ?_
    have hne : k ≠ ⟨seedStart + r, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
    simp only [DQPGate.targetWire_hadamard]
    rw [Function.update_of_ne hne]
  have hx_ne : (stateAt m gs ψ₀ a).ofLp x ≠ 0 := fun h0 => by
    rw [h0, norm_zero, zero_pow two_ne_zero] at hx_pos; exact lt_irrefl 0 hx_pos
  have hx_zero := hzero x hx_ne
  have huniq : ∀ i ∈ Bx, i ≠ BitString.equivFin m x →
      (stateAt m gs ψ₀ a).ofLp ((BitString.equivFin m).symm i) = 0 := by
    intro i hi hine
    by_contra hne
    apply hine
    apply (BitString.equivFin m).symm.injective
    rw [Equiv.symm_apply_apply]
    funext k
    by_cases hk : seedStart ≤ k.val ∧ k.val < seedStart + seedLen
    · have h1 := hzero _ hne ⟨k.val - seedStart, by omega⟩
      have h2 := hx_zero ⟨k.val - seedStart, by omega⟩
      have hke : (⟨seedStart + (k.val - seedStart), by omega⟩ : Fin m) = k :=
        Fin.ext (by dsimp; omega)
      rw [hke] at h1 h2; rw [h1, h2]
    · exact hi k (by omega)
  have hxs_in : BitString.equivFin m (patchBits seedStart seedLen hseed x s) ∈ Bx := by
    intro k hk; simp only [Equiv.symm_apply_apply, patchBits_apply]
    rw [dite_eq_right (by omega)]
  have heq := hvTrans_unique_input_eq hM m gs hψ₀ ha_le hBx_blk
    (fun k _ => by simp) (by simpa using hx_pos) huniq hxs_in
  rw [heq]; simp only [Equiv.symm_apply_apply]
  have hst : stateAt m gs ψ₀ (a + seedLen) =
      stateAt m (hadamardSeq seedStart seedLen) (stateAt m gs ψ₀ a) seedLen := by
    have haux : ∀ k ≤ seedLen, stateAt m gs ψ₀ (a + k) =
        stateAt m (hadamardSeq seedStart seedLen) (stateAt m gs ψ₀ a) k := by
      intro k; induction k with
      | zero => intro _; simp [stateAt_zero]
      | succ k ih =>
        intro hk
        rw [show a + (k + 1) = (a + k) + 1 by omega]
        obtain ⟨hlt, hgk⟩ := hslice k (by omega)
        have h1 : gs[a + k]? = some (.hadamard (seedStart + k)) := by
          rw [List.getElem?_eq_getElem hlt, hgk]
        have h2 : (hadamardSeq seedStart seedLen)[k]? = some (.hadamard (seedStart + k)) := by
          rw [List.getElem?_eq_getElem (by rw [length_hadamardSeq]; omega)]
          simp [hadamardSeq_eq]
        simp only [stateAt_succ, h1, h2, ih (by omega)]
    exact haux seedLen le_rfl
  rw [hst, stateAt_hadamardSeq_apply hseed]
  have hsum : (∑ u : Fin seedLen → Bool,
      hadSign seedStart seedLen hseed (patchBits seedStart seedLen hseed x s) u *
        (stateAt m gs ψ₀ a).ofLp
          (patchBits seedStart seedLen hseed (patchBits seedStart seedLen hseed x s) u)) =
      (stateAt m gs ψ₀ a).ofLp x := by
    rw [Finset.sum_eq_single (fun _ => false)]
    · have hp : patchBits seedStart seedLen hseed (patchBits seedStart seedLen hseed x s)
          (fun _ => false) = x := by
        funext k; rw [patchBits_apply, patchBits_apply]
        by_cases hk : seedStart ≤ k.val ∧ k.val < seedStart + seedLen
        · rw [dite_eq_left hk]
          have h2 := hx_zero ⟨k.val - seedStart, by omega⟩
          have hke : (⟨seedStart + (k.val - seedStart), by omega⟩ : Fin m) = k :=
            Fin.ext (by dsimp; omega)
          rw [hke] at h2; exact h2.symm
        · rw [dite_eq_right hk, dite_eq_right hk]
      have hsg : hadSign seedStart seedLen hseed (patchBits seedStart seedLen hseed x s)
          (fun _ => false) = 1 := by
        rw [hadSign_eq]; exact Finset.prod_eq_one fun _ _ => by simp
      rw [hp, hsg, one_mul]
    · intro u _ hne
      have h0 : (stateAt m gs ψ₀ a).ofLp
          (patchBits seedStart seedLen hseed (patchBits seedStart seedLen hseed x s) u) = 0 := by
        by_contra hamp
        apply hne; funext j
        have h1 := hzero _ hamp j
        simpa [patchBits_apply, j.isLt] using h1
      rw [h0, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    ← pow_mul, mul_comm seedLen 2, pow_mul, inv_pow, Real.sq_sqrt (by norm_num), one_div,
    mul_div_cancel_right₀ _ hx_pos.ne']

/-- Reversing `hadamardSeq seedStart seedLen` back to an all-zero seed register transitions every
seeded state `(x, s)` deterministically back to `(x, 0)` with probability `1`. -/
theorem hvTrans_hadamardSeq_rev_zero_eq_one {T : HiddenVariableTheory}
    (hM : MarginalizationAxiom T) (hI : IndifferenceAxiom T)
    (m seedStart seedLen : ℕ) (hseed : seedStart + seedLen ≤ m)
    (gs : List DQPGate) {ψ₀ : Qubits m} (hψ₀ : ‖ψ₀‖ = 1) {a : ℕ}
    (hslice : ∀ r : ℕ, (hr : r < seedLen) →
      ∃ hlt : a + r < gs.length, gs[a + r]'hlt = .hadamard (seedStart + (seedLen - 1 - r)))
    (hzero_end : ∀ z : Fin m → Bool, (stateAt m gs ψ₀ (a + seedLen)).ofLp z ≠ 0 →
      ∀ j : Fin seedLen, z ⟨seedStart + j.val, by omega⟩ = false)
    (x : Fin m → Bool) (hx_zero : ∀ j : Fin seedLen, x ⟨seedStart + j.val, by omega⟩ = false)
    (s : Fin seedLen → Bool)
    (hxs_pos : 0 < ‖(stateAt m gs ψ₀ a).ofLp (patchBits seedStart seedLen hseed x s)‖ ^ 2) :
    hvTrans T m gs ψ₀ a seedLen
      (BitString.equivFin m (patchBits seedStart seedLen hseed x s))
      (BitString.equivFin m x) = 1 := by
  by_cases h0 : seedLen = 0
  · subst h0
    have hp : patchBits seedStart 0 hseed x s = x := funext fun i => by simp [patchBits_apply]
    rw [hp]; simp [hvTrans_zero, Matrix.one_apply_eq]
  have ha_le : a + seedLen ≤ gs.length := by
    obtain ⟨hlt, _⟩ := hslice (seedLen - 1) (by omega); omega
  let Bx : Set (Fin (2 ^ m)) :=
    {i | ∀ k : Fin m, (k.val < seedStart ∨ seedStart + seedLen ≤ k.val) →
      (BitString.equivFin m).symm i k = x k}
  have hBx_blk : IsMatrixBlock (hvTrans T m gs ψ₀ a seedLen) Bx := by
    refine isMatrixBlock_hvTrans hI m gs hψ₀ ha_le fun r hr => ?_
    obtain ⟨_, hgr⟩ := hslice r hr
    rw [hgr]
    refine isMatrixBlock_dqpGate_of_invariant
      (by rw [DQPGate.wellFormed_hadamard]; omega) fun z => ?_
    simp only [Bx, Set.mem_ofPred_eq, Equiv.symm_apply_apply]
    refine forall_congr' fun k => imp_congr_right fun hk => ?_
    have hne : k ≠ ⟨seedStart + (seedLen - 1 - r), by omega⟩ :=
      Fin.ne_of_val_ne (by dsimp; omega)
    simp only [DQPGate.targetWire_hadamard]
    rw [Function.update_of_ne hne]
  have hxs_in : BitString.equivFin m (patchBits seedStart seedLen hseed x s) ∈ Bx := by
    intro k hk; simp only [Equiv.symm_apply_apply, patchBits_apply]
    rw [dite_eq_right (by omega)]
  refine hvTrans_unique_output_eq hM m gs hψ₀ ha_le hBx_blk (fun k _ => by simp) ?_ hxs_in
    (by simpa using hxs_pos)
  intro j hj hjne
  by_contra hne
  apply hjne
  apply (BitString.equivFin m).symm.injective
  rw [Equiv.symm_apply_apply]
  funext k
  by_cases hk : seedStart ≤ k.val ∧ k.val < seedStart + seedLen
  · have h1 := hzero_end _ hne ⟨k.val - seedStart, by omega⟩
    have h2 := hx_zero ⟨k.val - seedStart, by omega⟩
    have hke : (⟨seedStart + (k.val - seedStart), by omega⟩ : Fin m) = k :=
      Fin.ext (by dsimp; omega)
    rw [hke] at h1 h2; rw [h1, h2]
  · exact hj k (by omega)

/-! ### Part 2: P-Uniform Zero-Garbage Compilation of `gfHash3Bits` -/

/-- Unary-unary parameter word encoding `(xLen, k)` as `1^{xLen} 0^k` of length `xLen + k`. -/
@[expose] def hashParamBits (xLen k : ℕ) : List Bool :=
  List.replicate xLen true ++ List.replicate k false

theorem length_hashParamBits (xLen k : ℕ) : (hashParamBits xLen k).length = xLen + k := by
  simp [hashParamBits]

theorem count_true_hashParamBits (xLen k : ℕ) :
    (hashParamBits xLen k).count true = xLen := by
  simp [hashParamBits, List.count_append, List.count_replicate]

/-- Quantum input width `n + 6 * gfHalfDeg n` for parameter length `n = xLen + k`. -/
@[expose] def hashInLen (n : ℕ) : ℕ := n + 6 * gfHalfDeg n

theorem hashInLen_eq (n : ℕ) : hashInLen n = n + 6 * gfHalfDeg n := rfl

/-- Classical bit-level hash function compiled into a clean reversible circuit family:
takes `(n, inp ++ paramBits)` where `paramBits = 1^{xLen} 0^k` (`n = xLen + k`), reads `x` from
`inp[0..xLen)` and the `6 * gfHalfDeg n`-bit seed from `inp[n..n + 6 * gfHalfDeg n)`, and outputs
`gfHash3Bits (gfHalfDeg n) k seed x`. -/
@[expose] def hashMapBits (p : ℕ × List Bool) : List Bool :=
  let n := p.1
  let bits := p.2
  let inp := bits.take (hashInLen n)
  let xLen := (bits.drop (hashInLen n)).count true
  let k := n - xLen
  gfHash3Bits (gfHalfDeg n) k (inp.drop n) (inp.take xLen)

theorem computableInPolyTime_hashInLen :
    ComputableInPolyTime hashInLen encUnary encUnary :=
  unary_add' id' (unary_mul' (const 6) computableInPolyTime_gfHalfDeg)

theorem computableInPolyTime_hashParamBits :
    ComputableInPolyTime (fun p : ℕ × ℕ => hashParamBits p.1 p.2)
      (encPair encUnary encUnary) encBits := by
  have h1 := fst encUnary encUnary
  have h2 := snd encUnary encUnary
  have hb1 : ComputableInPolyTime (fun p : ℕ × ℕ => List.replicate p.1 true)
      (encPair encUnary encUnary) (encList encBool) :=
    ComputableInPolyTime.replicate h1 (const true)
  have hb2 : ComputableInPolyTime (fun p : ℕ × ℕ => List.replicate p.2 false)
      (encPair encUnary encUnary) (encList encBool) :=
    ComputableInPolyTime.replicate h2 (const false)
  exact ((bits_encList_polyTime encBool).2.comp
    ((listAppend encBool).comp (hb1.prod hb2))).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_countTrue :
    ComputableInPolyTime (fun l : List Bool => l.count true) encBits encUnary := by
  let encL := encList encBool
  have hL : ComputableInPolyTime (fun l : List Bool => l) encBits encL :=
    (bits_encList_polyTime encBool).1
  have hmap : ComputableInPolyTime (fun l : List Bool => l.map fun b => if b then (1 : ℕ) else 0)
      encBits (encList encNat) :=
    mapWithInput hL ((snd encBits encBool).ite' (const 1) (const 0))
  have hsum := binary_min_unary' length_bits (binary_sum.comp hmap)
  refine hsum.of_enc_eq fun l => congrArg encUnary ?_
  have hsum_eq : (l.map fun b => if b then (1 : ℕ) else 0).sum = l.count true := by
    induction l with
    | nil => rfl
    | cons b bs ih =>
      cases b <;> simp [ih]; omega
  dsimp only [Function.comp_apply]
  rw [hsum_eq]
  exact (Nat.min_eq_right (List.count_le_length (a := true) (l := l))).symm

theorem computableInPolyTime_hashMapBits :
    ComputableInPolyTime hashMapBits (encPair encUnary encBits) encBits := by
  have hn := fst encUnary encBits
  have hbits := snd encUnary encBits
  have hinLen := computableInPolyTime_hashInLen.comp hn
  have hinp := bitsTakeWithInput hbits hinLen
  have hparam := bitsDropWithInput hbits hinLen
  have hxLen := computableInPolyTime_countTrue.comp hparam
  have hk := unary_sub' hn hxLen
  have hh := computableInPolyTime_gfHalfDeg.comp hn
  have hseed := bitsDropWithInput hinp hn
  have hx := bitsTakeWithInput hinp hxLen
  exact (computableInPolyTime_gfHash3Bits.comp ((hh.prod hk).prod (hseed.prod hx))).of_enc_eq
    fun _ => rfl

/-- End-to-end P-uniform zero-garbage reversible compilation of `gfHash3Bits`:
returns `hashOutStart : ℕ → ℕ` and `hashGen : List Bool → List GateCode` whose gates NEVER target
any input or seed wire `< hashInLen x.length`. -/
theorem exists_cleanHashCircuitFamily :
    ∃ (hashOutStart : ℕ → ℕ) (hashGen : List Bool → List GateCode),
      ComputableInPolyTime hashOutStart encUnary encUnary ∧
      ComputableInPolyTime hashGen encBits (encList encGateCode) ∧
      (∀ n, hashInLen n + n + 1 ≤ hashOutStart n) ∧
      (∀ x W, hashOutStart x.length + x.length ≤ W → IsClassical W (hashGen x)) ∧
      (∀ x c, c ∈ hashGen x → hashInLen x.length ≤ target c) ∧
      (∀ (xLen k W : ℕ),
        let n := xLen + k
        hashOutStart n + n ≤ W →
        ∀ (X : Fin W → Bool),
        (∀ p, hashInLen n ≤ p → p < hashOutStart n → readBit X p = false) →
        (∀ p, xLen ≤ p → p < n → readBit X p = false) →
        let xBits := (List.range xLen).map (readBit X)
        let seedBits := (List.range (6 * gfHalfDeg n)).map fun j => readBit X (n + j)
        ∀ p, readBit (classicalRun (hashGen (hashParamBits xLen k)) X) p =
          if hashOutStart n ≤ p ∧ p < hashOutStart n + k then
            readBit X p ^^
              (gfHash3Bits (gfHalfDeg n) k seedBits xBits).getD (p - hashOutStart n) false
          else readBit X p) := by
  have hnIn : ComputableInPolyTime (fun n => hashInLen n + n) encUnary encUnary :=
    unary_add' computableInPolyTime_hashInLen id'
  obtain ⟨circuits, hcode, heval⟩ :=
    Cslib.Complexity.CircuitValue.exists_uniformCircuitFamily hnIn id'
      computableInPolyTime_hashMapBits
  let hashOutStart (n : ℕ) : ℕ := cleanOutStart (hashInLen n) n (circuits n).code.1.length
  let hashGen (x : List Bool) : List GateCode :=
    cleanCodes (hashInLen x.length) x.length x (circuits x.length).code
  have hcode_len : ComputableInPolyTime (fun n => (circuits n).code.1.length) encUnary encUnary :=
    (length_list encGate).comp ((fst (encList encGate) (encList encNat)).comp hcode)
  have hOS_pt : ComputableInPolyTime hashOutStart encUnary encUnary :=
    unary_add' (unary_add' hnIn hcode_len) (const 1)
  have hgen_pt : ComputableInPolyTime hashGen encBits (encList encGateCode) :=
    computableInPolyTime_cleanCodes (computableInPolyTime_hashInLen.comp length_bits)
      length_bits id' (hcode.comp length_bits)
  refine ⟨hashOutStart, hashGen, hOS_pt, hgen_pt,
    fun n => by simp [hashOutStart, cleanOutStart_eq],
    fun x W hW => isClassical_cleanCodes x (circuits x.length).code hW,
    fun x c hc =>
      cleanCodes_target_ge (hashInLen x.length) x.length x (circuits x.length).code c hc,
    ?_⟩
  intro xLen k W n hW X hzero_scr hzero_pad xBits seedBits p
  set x := hashParamBits xLen k
  have hx_len : x.length = n := length_hashParamBits xLen k
  have hW' : cleanWidth (hashInLen x.length) x.length (circuits x.length).code.1.length x.length ≤
      W := by
    rw [hx_len]; exact hW
  have hzero' : ∀ q, hashInLen x.length ≤ q →
      q < cleanOutStart (hashInLen x.length) x.length (circuits x.length).code.1.length →
      readBit X q = false := by
    rw [hx_len]; exact hzero_scr
  have hclean := readBit_classicalRun_cleanCodes x (circuits x.length).code hW' hzero' p
  dsimp only [hashGen]
  rw [hclean]
  have hcode_eq : (circuits x.length).code = (circuits n).code := by rw [hx_len]
  rw [hcode_eq]
  simp only [hx_len]
  have hOS_eq : cleanOutStart (hashInLen n) n (circuits n).code.1.length = hashOutStart n := rfl
  rw [hOS_eq]
  set inp := (List.range (hashInLen n)).map (readBit X)
  have hlen_inp : inp.length = hashInLen n := by simp [inp]
  have hlen_all : (inp ++ x).length = hashInLen n + n := by simp [hlen_inp, hx_len]
  have heval_eq (j : Fin n) :
      evalOutput (inp ++ x) (circuits n).code.1 ((circuits n).code.2.getD j.val 0) =
        (gfHash3Bits (gfHalfDeg n) k seedBits xBits).getD j.val false := by
    let xs : Fin (hashInLen n + n) → Bool := fun i => (inp ++ x)[i.val]'(by omega)
    have hxs_eq : List.ofFn xs = inp ++ x := by
      apply List.ext_getElem (by simp [hlen_all])
      intro i hi _; simp [xs]
    have hj_out : (circuits n).code.2.getD j.val 0 = ((circuits n).outputs j).toNat := by
      have hlen2 : (circuits n).code.2.length = n := by simp [Circuit.code]
      rw [List.getD_eq_getElem (circuits n).code.2 0 (by omega)]; simp [Circuit.code]
    have hev := heval n xs j
    have hce := Circuit.eval_eq_evalOutput (circuits n) xs j
    rw [hxs_eq] at hev hce
    rw [hj_out, ← hce, hev]
    unfold hashMapBits; dsimp only
    rw [List.take_left' hlen_inp, List.drop_left' hlen_inp, count_true_hashParamBits,
      show n - xLen = k by omega]
    have htake : inp.take xLen = xBits := by
      apply List.ext_getElem (by simp [inp, xBits, hashInLen]; omega)
      intro i hi _; simp [inp, xBits]
    have hdrop : inp.drop n = seedBits := by
      apply List.ext_getElem (by simp [inp, seedBits, hashInLen])
      intro i hi _; simp [inp, seedBits]
    rw [htake, hdrop]
  by_cases hin : hashOutStart n ≤ p ∧ p < hashOutStart n + n
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hin)]
    have hev := heval_eq ⟨p - hashOutStart n, by omega⟩
    rw [hev]
    by_cases hink : hashOutStart n ≤ p ∧ p < hashOutStart n + k
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hink)]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hink)]
      have hge : (gfHash3Bits (gfHalfDeg n) k seedBits xBits).length ≤ p - hashOutStart n := by
        have hdeg := (gfHalfDeg_spec n).2.1
        rw [gfHash3Bits_length _ _ (by omega)]; omega
      rw [List.getD_eq_default _ _ hge, Bool.xor_false]
  · have hnotk : ¬ (hashOutStart n ≤ p ∧ p < hashOutStart n + k) := by omega
    rw [ite_eq_right_of_eq_false _ _ (eq_false hin),
      ite_eq_right_of_eq_false _ _ (eq_false hnotk)]


end Papers.arxiv_2403_02543
