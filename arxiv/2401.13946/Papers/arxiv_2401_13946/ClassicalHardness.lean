module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhong-Xia Shang, Zi-Han Chen, Chao-Yang Lu,
   Jian-Wei Pan, Ming-Cheng Chen, "A polynomial-time dissipation-based quantum algorithm for
   solving the ground states of a class of classically hard Hamiltonians", arXiv:2401.13946,
   https://arxiv.org/abs/2401.13946. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.BQP.Classical
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import Papers.arxiv_2401_13946.CircuitEncoding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import Mathlib.Tactic.Linarith

/-!
# Classical Hardness of VWC Steady-State Readout Assuming `P ≠ BQP` (`Sec. III.B`)

This module connects the Verstraete–Wolf–Cirac circuit-to-LME encoding in
`Papers.arxiv_2401_13946.CircuitEncoding` (`Eqs. (de10)`–`(de13)`) directly to
`Cslib.Quantum.UniformCircuitFamily`, `Cslib.Complexity.P`, and `Cslib.Complexity.BQP`:

- Given any `GateCode` circuit `gs` on `m` qubits, `circuitUnitaries m gs` extracts its unitary
  gate sequence `U : Fin T → unitaryGroup (Fin m → Bool) ℂ` whose final state `|ψ_T⟩` equals
  `Circuit.run (Circuit.ofCodes m gs) (fun _ ↦ false)`.
- Given an input bitstring `x : List Bool` (`x.length ≤ m`), `inputPrepGates x` prepares
  `|inputState m x⟩` from `|0⟩^{⊗ m}` in polynomial time using `≤ |x|` single-qubit `NOT` gates.
- Appending two cancelling `NOT` gates on qubit `0` preserves the acceptance probability while
  ensuring `T ≥ 2` (`T ≠ 1`), placing every encoded circuit in the strict uniqueness regime of
  `vwcSteadyState_unique`.
- Consequently (`not_exists_polyTime_vwc_expect_estimator`), assuming
  `Cslib.Complexity.P encBits ≠ Cslib.Complexity.BQP encBits`, no classical polynomial-time
  algorithm can estimate `⟨ρ_ss | O | ρ_ss⟩` for well-formed circuit-encoded Lindbladians
  (`0 < m`, `T ≠ 1`) within additive error `< 1 / (3 (T + 1))`.

## Main definitions

* `Papers.arxiv_2401_13946.circuitUnitaries`: unitary sequence of `Circuit.ofCodes m gs`.
* `Papers.arxiv_2401_13946.inputPrepGates`: polynomial-time `NOT`-gate input preparation layer.

## Main results

* `Papers.arxiv_2401_13946.circuitState_circuitUnitaries_last`: `|ψ_T⟩` equals `Circuit.run`.
* `Papers.arxiv_2401_13946.eval_inputPrepGates`: `inputPrepGates x` prepares `|inputState m x⟩`.
* `Papers.arxiv_2401_13946.not_exists_polyTime_vwc_expect_estimator`: classical hardness of
  estimating `⟨ρ_ss | O | ρ_ss⟩` assuming `P ≠ BQP`.
-/

public section

namespace Papers.arxiv_2401_13946

open Matrix Cslib.Quantum Cslib.Complexity Turing.MultiTapeTM

/-- The sequence of `m`-qubit unitaries corresponding to the well-formed gates of `gs`. -/
noncomputable def circuitUnitaries (m : ℕ) (gs : List GateCode) :
    Fin (Circuit.ofCodes m gs).length → unitaryGroup (Fin m → Bool) ℂ :=
  fun i ↦ ((Circuit.ofCodes m gs)[i.1]).matrix

private theorem circuitState_of_circuit {m : ℕ} (C : Circuit m) (k : ℕ) (hk : k ≤ C.length) :
    circuitState (fun i : Fin C.length ↦ C[i.1].matrix) ⟨k, Nat.lt_succ_of_le hk⟩ =
      Circuit.eval (C.take k) (ket fun _ ↦ false) := by
  induction k with
  | zero =>
    simpa [List.take_zero, Circuit.eval_nil] using
      circuitState_zero (fun i : Fin C.length ↦ C[i.1].matrix)
  | succ k ih =>
    have hlt : k < C.length := hk
    have hsucc : (⟨k + 1, Nat.lt_succ_of_le hk⟩ : Fin (C.length + 1)) =
        (⟨k, hlt⟩ : Fin C.length).succ := rfl
    have hcast : (⟨k, hlt⟩ : Fin C.length).castSucc =
        (⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩ : Fin (C.length + 1)) := rfl
    rw [hsucc, circuitState_succ, hcast, ih (Nat.le_of_succ_le hk),
      List.take_succ_eq_append_getElem hlt, Circuit.eval_append, Circuit.eval_cons,
      Circuit.eval_nil]
    rfl

/-- The final state `|ψ_T⟩` of `circuitUnitaries m gs` equals the circuit output starting from
`|0⟩^{⊗ m}`. -/
theorem circuitState_circuitUnitaries_last (m : ℕ) (gs : List GateCode) :
    circuitState (circuitUnitaries m gs) (Fin.last (Circuit.ofCodes m gs).length) =
      Circuit.run (Circuit.ofCodes m gs) (fun _ ↦ false) := by
  have h := circuitState_of_circuit (Circuit.ofCodes m gs)
    (Circuit.ofCodes m gs).length (le_refl _)
  rw [List.take_length] at h
  exact h

/-- Polynomial-time gate layer of single-qubit `NOT` gates preparing `|inputState m x⟩` from
`|0⟩^{⊗ m}`. -/
def inputPrepGates (x : List Bool) : List GateCode :=
  (x.zipIdx.filter Prod.fst).map fun p ↦ (false, p.2, [])

/-- Every gate in `inputPrepGates x` is well-formed on `m ≥ x.length` qubits. -/
theorem wellFormed_inputPrepGates {m : ℕ} {x : List Bool} (hx : x.length ≤ m) :
    ∀ g ∈ inputPrepGates x, g.WellFormed m := by
  intro g hg
  simp only [inputPrepGates, List.mem_map, List.mem_filter] at hg
  obtain ⟨⟨b, idx⟩, ⟨hmem, _⟩, rfl⟩ := hg
  have hlt : idx < x.length := by
    have h := List.mem_zipIdx hmem
    omega
  simp [GateCode.WellFormed, lt_of_lt_of_le hlt hx]

private theorem eval_inputPrepGates_aux {m : ℕ} (l : List Bool) (k : ℕ) (hkm : k + l.length ≤ m)
    (y : Fin m → Bool) (hy : ∀ j : Fin m, k ≤ j.1 → y j = false) :
    Circuit.eval (Circuit.ofCodes m (((l.zipIdx k).filter Prod.fst).map fun p ↦ (false, p.2, [])))
      (ket y) =
      ket (fun j : Fin m ↦
        if k ≤ j.1 ∧ j.1 < k + l.length then l.getD (j.1 - k) false else y j) := by
  induction l generalizing k y with
  | nil =>
    simp only [List.zipIdx_nil, List.filter_nil, List.map_nil, Circuit.ofCodes_nil,
      Circuit.eval_nil, List.length_nil, add_zero]
    congr 1
    funext j
    have hfalse : ¬(k ≤ j.1 ∧ j.1 < k) := by omega
    simp [hfalse]
  | cons b rest ih =>
    have hkm' : (k + 1) + rest.length ≤ m := by
      simp only [List.length_cons] at hkm; omega
    have hk_lt : k < m := by simp only [List.length_cons] at hkm; omega
    simp only [List.zipIdx_cons]
    cases b
    · simp only [List.filter_cons_of_neg (by simp : ¬(false, k).1 = true)]
      rw [ih (k + 1) hkm' y (fun j hj ↦ hy j (by omega))]
      congr 1
      funext j
      by_cases hjk : j.1 = k
      · have h1 : k ≤ j.1 ∧ j.1 < k + (false :: rest).length := by
          simp only [List.length_cons]; omega
        have h2 : ¬(k + 1 ≤ j.1 ∧ j.1 < k + 1 + rest.length) := by omega
        rw [ite_eq_right h2, ite_eq_left h1, hjk, Nat.sub_self]
        simpa [List.getD_eq_getElem?_getD] using hy j (by omega)
      · by_cases hlt : k ≤ j.1 ∧ j.1 < k + (false :: rest).length
        · have hlt' : k + 1 ≤ j.1 ∧ j.1 < k + 1 + rest.length := by
            simp only [List.length_cons] at hlt; omega
          rw [ite_eq_left hlt', ite_eq_left hlt]
          have hsub : j.1 - k = (j.1 - (k + 1)) + 1 := by omega
          rw [hsub]
          simp [List.getD_eq_getElem?_getD]
        · have hlt' : ¬(k + 1 ≤ j.1 ∧ j.1 < k + 1 + rest.length) := by
            simp only [List.length_cons] at hlt; omega
          rw [ite_eq_right hlt', ite_eq_right hlt]
    · simp only [List.filter_cons_of_pos (by simp : (true, k).1 = true), List.map_cons]
      obtain ⟨g, hg⟩ : ∃ g, GateCode.toPlacedGate? m (false, k, []) = some g :=
        Option.isSome_iff_exists.mp (GateCode.isSome_toPlacedGate?_iff.mpr
          (by simp [GateCode.WellFormed, hk_lt]))
      have hof : Circuit.ofCodes m ((false, k, []) ::
          ((rest.zipIdx (k + 1)).filter Prod.fst).map fun p ↦ (false, p.2, [])) =
          g :: Circuit.ofCodes m
            (((rest.zipIdx (k + 1)).filter Prod.fst).map fun p ↦ (false, p.2, [])) := by
        simp [Circuit.ofCodes, hg]
      rw [hof, Circuit.eval_cons, GateCode.eval_toPlacedGate_ket hg hk_lt y]
      have hyk : y ⟨k, hk_lt⟩ = false := hy ⟨k, hk_lt⟩ (le_refl k)
      simp only [List.all_nil, hyk, Bool.false_xor]
      set y' := Function.update y ⟨k, hk_lt⟩ true
      have hy' : ∀ j : Fin m, k + 1 ≤ j.1 → y' j = false := fun j hj ↦ by
        have hjne : j ≠ ⟨k, hk_lt⟩ := fun h ↦ by have := congrArg Fin.val h; simp at this; omega
        simp [y', Function.update_of_ne hjne, hy j (by omega)]
      rw [ih (k + 1) hkm' y' hy']
      congr 1
      funext j
      by_cases hjk : j.1 = k
      · have hjeq : j = ⟨k, hk_lt⟩ := Fin.ext hjk
        have h1 : k ≤ j.1 ∧ j.1 < k + (true :: rest).length := by
          simp only [List.length_cons]; omega
        have h2 : ¬(k + 1 ≤ j.1 ∧ j.1 < k + 1 + rest.length) := by omega
        rw [ite_eq_right h2, ite_eq_left h1, hjk, Nat.sub_self]
        simp [List.getD_eq_getElem?_getD, y', hjeq]
      · have hjne : j ≠ ⟨k, hk_lt⟩ := fun h ↦ hjk (congrArg Fin.val h)
        by_cases hlt : k ≤ j.1 ∧ j.1 < k + (true :: rest).length
        · have hlt' : k + 1 ≤ j.1 ∧ j.1 < k + 1 + rest.length := by
            simp only [List.length_cons] at hlt; omega
          rw [ite_eq_left hlt', ite_eq_left hlt]
          have hsub : j.1 - k = (j.1 - (k + 1)) + 1 := by omega
          rw [hsub]
          simp [List.getD_eq_getElem?_getD]
        · have hlt' : ¬(k + 1 ≤ j.1 ∧ j.1 < k + 1 + rest.length) := by
            simp only [List.length_cons] at hlt; omega
          rw [ite_eq_right hlt', ite_eq_right hlt]
          simp [y', Function.update_of_ne hjne]

/-- Applying `inputPrepGates x` to `|0⟩^{⊗ m}` prepares `|inputState m x⟩`. -/
theorem eval_inputPrepGates {m : ℕ} {x : List Bool} (hx : x.length ≤ m) :
    Circuit.run (Circuit.ofCodes m (inputPrepGates x)) (fun _ ↦ false) =
      ket (inputState m x) := by
  have h := eval_inputPrepGates_aux (m := m) x 0 (by omega) (fun _ ↦ false) (fun _ _ ↦ rfl)
  change Circuit.eval (Circuit.ofCodes m (inputPrepGates x)) (ket fun _ ↦ false) =
    ket (inputState m x)
  rw [inputPrepGates, show x.zipIdx = x.zipIdx 0 from rfl, h]
  congr 1
  funext j
  by_cases hj : j.1 < x.length
  · simp [inputState, hj]
  · simp only [zero_add, Nat.zero_le, true_and, hj, ↓reduceIte, inputState,
      List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_none (by omega)]
    rfl

private theorem eval_append_not_not {m : ℕ} (hm : 0 < m) (gs : List GateCode) (ψ : Qubits m) :
    Circuit.eval (Circuit.ofCodes m (gs ++ [(false, 0, []), (false, 0, [])])) ψ =
      Circuit.eval (Circuit.ofCodes m gs) ψ := by
  obtain ⟨g, hg⟩ : ∃ g, GateCode.toPlacedGate? m (false, 0, []) = some g :=
    Option.isSome_iff_exists.mp (GateCode.isSome_toPlacedGate?_iff.mpr
      (by simp [GateCode.WellFormed, hm]))
  let flip : (Fin m → Bool) → Fin m → Bool := fun y ↦ Function.update y ⟨0, hm⟩ (!y ⟨0, hm⟩)
  have hflip : Function.Involutive flip := by
    intro y; funext j
    by_cases hj : j = ⟨0, hm⟩ <;> simp [flip, hj]
  have hket (z : Fin m → Bool) : g.eval (ket z) = ket (flip z) := by
    rw [GateCode.eval_toPlacedGate_ket hg hm z]
    simp only [List.all_nil, Bool.xor_true]
    rfl
  rw [Circuit.ofCodes_append, Circuit.eval_append]
  have hpair : Circuit.ofCodes m [(false, 0, []), (false, 0, [])] = [g, g] := by
    simp [Circuit.ofCodes, hg]
  rw [hpair, Circuit.eval_cons, Circuit.eval_cons, Circuit.eval_nil]
  ext y
  rw [g.eval_apply_of_involutive hflip hket, g.eval_apply_of_involutive hflip hket, hflip y]

private theorem length_ofCodes_append_not_not_ge_two {m : ℕ} (hm : 0 < m) (gs : List GateCode) :
    2 ≤ (Circuit.ofCodes m (gs ++ [(false, 0, []), (false, 0, [])])).length := by
  obtain ⟨g, hg⟩ : ∃ g, GateCode.toPlacedGate? m (false, 0, []) = some g :=
    Option.isSome_iff_exists.mp (GateCode.isSome_toPlacedGate?_iff.mpr
      (by simp [GateCode.WellFormed, hm]))
  rw [Circuit.ofCodes_append, List.length_append]
  have hpair : (Circuit.ofCodes m [(false, 0, []), (false, 0, [])]).length = 2 := by
    simp [Circuit.ofCodes, hg]
  omega

/-- `inputPrepGates` is computable in deterministic polynomial time. -/
theorem computableInPolyTime_inputPrepGates :
    ComputableInPolyTime inputPrepGates encBits (encList encGateCode) := by
  have htoList : ComputableInPolyTime (fun x : List Bool ↦ x) encBits (encList encBool) :=
    (bits_encList_polyTime encBool).1
  have hzip : ComputableInPolyTime (fun x : List Bool ↦ x.zipIdx) encBits
      (encList (encPair encBool encUnary)) :=
    (ComputableInPolyTime.zipIdx encBool).comp htoList
  have hfilt : ComputableInPolyTime (fun x : List Bool ↦ x.zipIdx.filter Prod.fst) encBits
      (encList (encPair encBool encUnary)) :=
    (ComputableInPolyTime.filter (ComputableInPolyTime.fst encBool encUnary)).comp hzip
  have hstep : ComputableInPolyTime
      (fun q : Bool × (Bool × ℕ) ↦ ((false, q.2.2, ([] : List ℕ)) : GateCode))
      (encPair encBool (encPair encBool encUnary)) encGateCode := by
    have hidx : ComputableInPolyTime (fun q : Bool × (Bool × ℕ) ↦ q.2.2)
        (encPair encBool (encPair encBool encUnary)) encUnary :=
      (ComputableInPolyTime.snd encBool encUnary).comp
        (ComputableInPolyTime.snd encBool (encPair encBool encUnary))
    have hrhs : ComputableInPolyTime (fun q : Bool × (Bool × ℕ) ↦ (q.2.2, ([] : List ℕ)))
        (encPair encBool (encPair encBool encUnary)) (encPair encUnary (encList encUnary)) :=
      hidx.prod (ComputableInPolyTime.const [])
    exact (ComputableInPolyTime.const false).prod hrhs
  exact ComputableInPolyTime.mapWith hstep (ComputableInPolyTime.const true) hfilt

/-- **Classical hardness of estimating VWC steady-state expectations assuming `P ≠ BQP`
(`Sec. III.B`)**:
assuming `Cslib.Complexity.P encBits ≠ Cslib.Complexity.BQP encBits`, there is no deterministic
polynomial-time algorithm `est : ℕ × List GateCode → ℚ` that, for every well-formed quantum
circuit `(m, gs)` with `0 < m` and `T = (Circuit.ofCodes m gs).length ≠ 1`, estimates the
steady-state expectation value `⟨ρ_ss | O | ρ_ss⟩` of `vwcObservable m T hm` on the unique
steady state `ρ_ss = vwcSteadyState (circuitUnitaries m gs)` to additive error `< (3 (T + 1))⁻¹`. -/
theorem not_exists_polyTime_vwc_expect_estimator
    (hPBQP : Cslib.Complexity.P encBits ≠ Cslib.Complexity.BQP encBits) :
    ¬ ∃ est : ℕ × List GateCode → ℚ,
      ComputableInPolyTime est (encPair encUnary (encList encGateCode)) encRat ∧
      ∀ (m : ℕ) (hm : 0 < m) (gs : List GateCode),
        (∀ g ∈ gs, g.WellFormed m) →
        (Circuit.ofCodes m gs).length ≠ 1 →
        let U := circuitUnitaries m gs
        let ρ_ss := vwcSteadyState U
        let O := vwcObservable m (Circuit.ofCodes m gs).length hm
        |(est (m, gs) : ℝ) -
          (inner ℂ (dmState ρ_ss) (Matrix.toEuclideanCLM (𝕜 := ℂ) O (dmState ρ_ss))).re| <
          (3 * ((Circuit.ofCodes m gs).length + 1 : ℝ))⁻¹ := by
  rintro ⟨est, hest_poly, hest_acc⟩
  have hex : ∃ A : Set (List Bool), A ∈ BQP encBits ∧ A ∉ P encBits := by
    by_contra hall
    push Not at hall
    exact hPBQP (Set.Subset.antisymm P_subset_BQP fun A hA ↦ hall A hA)
  obtain ⟨A, hA_bqp, hA_notP⟩ := hex
  obtain ⟨F, hF⟩ := (mem_BQP (enc := encBits)).mp hA_bqp
  let encInst : List Bool → ℕ × List GateCode := fun x ↦
    (F.width x.length, inputPrepGates x ++ F.gates x.length ++ [(false, 0, []), (false, 0, [])])
  let decider : List Bool → Bool := fun x ↦ decide (est (encInst x) ≤ 0)
  have hdec_poly : ComputableInPolyTime decider encBits encBool := by
    have hlen : ComputableInPolyTime (fun x : List Bool ↦ x.length) encBits encUnary :=
      ComputableInPolyTime.length_bits
    have hw : ComputableInPolyTime (fun x : List Bool ↦ F.width x.length) encBits encUnary :=
      F.computableInPolyTime_width.comp hlen
    have hgF : ComputableInPolyTime (fun x : List Bool ↦ F.gates x.length) encBits
        (encList encGateCode) :=
      F.computableInPolyTime_gates.comp hlen
    have hprep_F : ComputableInPolyTime
        (fun x : List Bool ↦ inputPrepGates x ++ F.gates x.length) encBits (encList encGateCode) :=
      (ComputableInPolyTime.listAppend encGateCode).comp
        (computableInPolyTime_inputPrepGates.prod hgF)
    have hgates : ComputableInPolyTime
        (fun x : List Bool ↦ inputPrepGates x ++ F.gates x.length ++
          [(false, 0, []), (false, 0, [])]) encBits (encList encGateCode) :=
      (ComputableInPolyTime.listAppend encGateCode).comp
        (hprep_F.prod (ComputableInPolyTime.const [(false, 0, []), (false, 0, [])]))
    have hinst : ComputableInPolyTime encInst encBits (encPair encUnary (encList encGateCode)) :=
      hw.prod hgates
    have hest_x : ComputableInPolyTime (fun x : List Bool ↦ est (encInst x)) encBits encRat :=
      hest_poly.comp hinst
    exact ComputableInPolyTime.rat_le' hest_x (ComputableInPolyTime.const 0)
  have hA_in_P : A ∈ P encBits := by
    rw [mem_P]
    refine ⟨decider, hdec_poly, fun x ↦ ?_⟩
    set m := F.width x.length
    have hm : 0 < m := F.width_pos x.length
    set gs := inputPrepGates x ++ F.gates x.length ++ [(false, 0, []), (false, 0, [])]
    have hwf : ∀ g ∈ gs, g.WellFormed m := by
      intro g hg
      simp only [gs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with (hg | hg) | (rfl | rfl)
      · exact wellFormed_inputPrepGates (F.le_width x.length) g hg
      · exact F.wellFormed x.length g hg
      · simp [GateCode.WellFormed, hm]
      · simp [GateCode.WellFormed, hm]
    have hT_ge2 : 2 ≤ (Circuit.ofCodes m gs).length :=
      length_ofCodes_append_not_not_ge_two hm (inputPrepGates x ++ F.gates x.length)
    have hT_ne1 : (Circuit.ofCodes m gs).length ≠ 1 := by omega
    set T := (Circuit.ofCodes m gs).length
    set U := circuitUnitaries m gs
    set ρ_ss := vwcSteadyState U
    set O := vwcObservable m T hm
    set expVal : ℝ :=
      (inner ℂ (dmState ρ_ss) (Matrix.toEuclideanCLM (𝕜 := ℂ) O (dmState ρ_ss))).re
    have herr : |(est (m, gs) : ℝ) - expVal| < (3 * ((T : ℝ) + 1))⁻¹ :=
      hest_acc m hm gs hwf hT_ne1
    have hstate_eq : circuitState U (Fin.last T) =
        Circuit.run (Circuit.ofCodes m (F.gates x.length)) (inputState m x) := by
      rw [circuitState_circuitUnitaries_last m gs]
      simp only [Circuit.run, gs]
      rw [eval_append_not_not hm, Circuit.ofCodes_append, Circuit.eval_append]
      have hprep : Circuit.eval (Circuit.ofCodes m (inputPrepGates x)) (ket fun _ ↦ false) =
          ket (inputState m x) := eval_inputPrepGates (F.le_width x.length)
      rw [hprep]
    have hacc : F.acceptProb x = (1 - ((T : ℝ) + 1) * expVal) / 2 := by
      have h := vwc_acceptProb_eq hm U
      rw [hstate_eq] at h
      exact h
    have hTpos : (0 : ℝ) < (T : ℝ) + 1 := by positivity
    have hexp_eq : expVal = (1 - 2 * F.acceptProb x) / ((T : ℝ) + 1) := by
      have h1 : ((T : ℝ) + 1) * expVal = 1 - 2 * F.acceptProb x := by linarith
      rw [← h1, mul_div_cancel_left₀ _ (ne_of_gt hTpos)]
    have hbounds := hF x
    simp only [encBits, Function.Embedding.refl_apply] at hbounds
    have hdec_eq : decider x = decide (est (m, gs) ≤ 0) := rfl
    constructor
    · intro hxA
      have hp : 2 / 3 ≤ F.acceptProb x := hbounds.1 hxA
      have hexp_le : expVal ≤ -(3 * ((T : ℝ) + 1))⁻¹ := by
        rw [hexp_eq, show -(3 * ((T : ℝ) + 1))⁻¹ = (-1 / 3) / ((T : ℝ) + 1) by field_simp]
        exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hTpos)
      have hest_lt : (est (m, gs) : ℝ) < 0 := by
        have := (abs_lt.mp herr).2
        linarith
      have hq : est (m, gs) ≤ 0 := by
        exact_mod_cast le_of_lt hest_lt
      rw [hdec_eq]
      exact decide_eq_true hq
    · intro hdec
      by_contra hxnotA
      have hp : F.acceptProb x ≤ 1 / 3 := hbounds.2 hxnotA
      have hexp_ge : (3 * ((T : ℝ) + 1))⁻¹ ≤ expVal := by
        rw [hexp_eq, show (3 * ((T : ℝ) + 1))⁻¹ = (1 / 3) / ((T : ℝ) + 1) by field_simp]
        exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hTpos)
      have hest_pos : 0 < (est (m, gs) : ℝ) := by
        have := (abs_lt.mp herr).1
        linarith
      have hq : est (m, gs) ≤ 0 := by
        rw [hdec_eq] at hdec
        exact of_decide_eq_true hdec
      have hqr : (est (m, gs) : ℝ) ≤ 0 := by exact_mod_cast hq
      linarith
  exact hA_notP hA_in_P

end Papers.arxiv_2401_13946
