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

public import Papers.arxiv_2411_02602.ReversibleBlocks

import CslibFrontier.Computability.Circuit.Quantum.Reversible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListLookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform Quantum Simulator Wire Layout (`SimLayout`)

Defines the concrete wire layout `SimLayout` for the reverse Theorem 1 (`BPP^A ⊆ BQP`) quantum
simulator, proves well-formedness and polynomial-time uniformity of
`SimLayout.toUniformCircuitFamily`, and establishes exact history-extraction and replay-step
alignment lemmas.

## Main definitions

* `Papers.arxiv_2411_02602.SimLayout`
* `Papers.arxiv_2411_02602.SimLayout.toUniformCircuitFamily`

## Main results

* `Papers.arxiv_2411_02602.SimLayout.replayHistory_succ_histWires`
-/

public section

namespace Papers.arxiv_2411_02602

open Cslib Cslib.Quantum Cslib.Complexity Cslib.Probability
open Turing Turing.MultiTapeMachine Turing.MultiTapeTM
open Circuits Circuits.Boolean GateCode
open Finset

/-! ### Part 3: Uniform quantum simulator and exact memoized-oracle equivalence -/

section OracleSimCircuit

/-- Concrete layout parameters and uniform quantum simulator family built from a fixed
`MultiTapePTM`
`(machine, cM, dM)`, verifier `(V, c, s, qV)`, and compiled reversible circuits `(prepCirc,
  outCirc)`. -/
structure SimLayout (k : ℕ) (Control : Type) where
  /-- Underlying multi-tape probabilistic Turing machine. -/
  machine : MultiTapePTM k Bool Control Unit
  /-- Time-bound polynomial coefficient. -/ cM : ℕ
  /-- Time-bound polynomial degree. -/ dM : ℕ
  /-- Target uniform verifier family. -/ V : UniformVerifierFamily
  /-- Completeness threshold function. -/ c : ℕ → ℚ
  /-- Soundness threshold function. -/ s : ℕ → ℚ
  /-- Inverse-gap witness polynomial. -/ qV : Polynomial ℕ
  hgap : HasInversePolyGap c s
  /-- Compiled input-preparation Boolean circuits. -/
  prepCirc : (p : ℕ × ℕ) →
    Circuit signature (p.1 + p.2 * (1 + (cM * (p.1 + 1) ^ dM + 1) *
      sampleCount (cM * (p.1 + 1) ^ dM)) + 1) (cM * (p.1 + 1) ^ dM)
  hprepCode : ComputableInPolyTime (fun p => (prepCirc p).code)
    (encPair encUnary encUnary) encCode
  hprepEval : ∀ p x j,
    (prepCirc p).eval interpretation x j =
      (prepXBufFn machine V cM dM (p, List.ofFn x)).getD j.1 false
  /-- Compiled final output-decision Boolean circuits. -/
  outCirc : (n : ℕ) →
    Circuit signature (n + (cM * (n + 1) ^ dM) * (1 + (cM * (n + 1) ^ dM + 1) *
      sampleCount (cM * (n + 1) ^ dM))) 1
  houtCode : ComputableInPolyTime (fun n => (outCirc n).code) encUnary encCode
  houtEval : ∀ n x j,
    (outCirc n).eval interpretation x j =
      (outAcceptFn machine V cM dM (n, List.ofFn x)).getD j.1 false

namespace SimLayout

variable {k : ℕ} {Control : Type} (L : SimLayout k Control)

/-- Step bound. -/ @[expose] def T (n : ℕ) : ℕ := L.cM * (n + 1) ^ L.dM
/-- Samples per step. -/ @[expose] def S (n : ℕ) : ℕ := sampleCount (L.T n)
/-- Sample bits per step. -/ @[expose] def B (n : ℕ) : ℕ := (L.T n + 1) * L.S n
/-- History length at step `t`. -/ @[expose] def histLen (n t : ℕ) : ℕ := n + t * (1 + L.B n)
/-- Compiled prep circuit code. -/
@[expose] def prepCode (n t : ℕ) : List (Op × List ℕ) × List ℕ := (L.prepCirc (n, t)).code
/-- Compiled output circuit code. -/
@[expose] def outCode (n : ℕ) : List (Op × List ℕ) × List ℕ := (L.outCirc n).code
/-- Width of the prep block. -/
@[expose] def prepWidth (n t : ℕ) : ℕ := L.histLen n t + 1 + (L.prepCode n t).1.length + 1 + L.T n
/-- Width of a length-`m` oracle block. -/
@[expose] def blkW (n m : ℕ) : ℕ := (ampAvgCircuit L.V L.c L.s L.qV (L.T n) m).width m
/-- Gate list of a length-`m` oracle block. -/
@[expose] def blkGates (n m : ℕ) : List GateCode :=
  (ampAvgCircuit L.V L.c L.s L.qV (L.T n) m).gates m
/-- Offset of the length-`m` block group. -/
@[expose] def mGroupOff (n m : ℕ) : ℕ := ((List.range m).map fun m' => L.S n * L.blkW n m').sum
/-- Total width of all oracle blocks in one step. -/
@[expose] def allBlksW (n : ℕ) : ℕ := L.mGroupOff n (L.T n + 1)
/-- Width of one simulation step. -/
@[expose] def stepW (n t : ℕ) : ℕ := 1 + L.prepWidth n t + L.allBlksW n
/-- Starting wire of step `t`. -/
@[expose] def stepOff (n t : ℕ) : ℕ := n + ((List.range t).map fun u => L.stepW n u).sum
/-- Coin wire of step `t`. -/ @[expose] def coinWire (n t : ℕ) : ℕ := L.stepOff n t
/-- Prep base wire of step `t`. -/ @[expose] def prepBase (n t : ℕ) : ℕ := L.stepOff n t + 1
/-- Query buffer base wire of step `t`. -/
@[expose] def xBufBase (n t : ℕ) : ℕ :=
  L.prepBase n t + (L.histLen n t + 1) + (L.prepCode n t).1.length + 1
/-- Starting wire of block `(m, j)` at step `t`. -/
@[expose] def blkOff (n t m j : ℕ) : ℕ :=
  L.prepBase n t + L.prepWidth n t + L.mGroupOff n m + j * L.blkW n m
/-- Output block base wire. -/ @[expose] def outBase (n : ℕ) : ℕ := L.stepOff n (L.T n)
/-- Final answer wire. -/
@[expose] def ansWire (n : ℕ) : ℕ := L.outBase n + L.histLen n (L.T n) + (L.outCode n).1.length + 1
/-- Total circuit width. -/ @[expose] def totalWidth (n : ℕ) : ℕ := L.ansWire n + 1

/-- Output wires recorded at step `u`. -/
@[expose] def stepOutWires (n u : ℕ) : List ℕ :=
  L.coinWire n u ::
    (List.range (L.T n + 1)).flatMap fun m =>
      (List.range (L.S n)).map fun j => L.blkOff n u m j

/-- History wires read before step `t`. -/
@[expose] def histWires (n t : ℕ) : List ℕ :=
  List.range n ++ (List.range t).flatMap (L.stepOutWires n)

/-- Reversible prep gates at step `t`. -/
@[expose] def stepPrepGates (n t : ℕ) : List GateCode :=
  shiftedReversibleBlock (L.histWires n t ++ [L.coinWire n t]) (L.prepBase n t) (L.T n)
    (L.prepCode n t)

/-- Block specifications `(m, off, width, gates)` at step `t`. -/
@[expose] def stepBlockSpecs (n t : ℕ) : List (ℕ × ℕ × ℕ × List GateCode) :=
  (List.range (L.T n + 1)).flatMap fun m =>
    (List.range (L.S n)).map fun j => (m, L.blkOff n t m j, L.blkW n m, L.blkGates n m)

/-- All gates executed at step `t`. -/
@[expose] def stepGates (n t : ℕ) : List GateCode :=
  (true, L.coinWire n t, []) ::
    L.stepPrepGates n t ++
    (L.stepBlockSpecs n t).flatMap fun b => qBlockGates (L.xBufBase n t) b.1 b.2.1 b.2.2.2

/-- Reversible output decision gates. -/
@[expose] def outGates (n : ℕ) : List GateCode :=
  shiftedReversibleBlock (L.histWires n (L.T n)) (L.outBase n) 1 (L.outCode n)

/-- Main simulation body gates (all steps plus output). -/
@[expose] def simBodyGates (n : ℕ) : List GateCode :=
  (List.range (L.T n)).flatMap (L.stepGates n) ++ L.outGates n

/-- Full simulation circuit gates (swapping answer wire to wire 0). -/
@[expose] def simGates (n : ℕ) : List GateCode :=
  L.simBodyGates n ++ swapCodes (L.ansWire n)

theorem T_eq (n : ℕ) : L.T n = L.cM * (n + 1) ^ L.dM := rfl
theorem S_eq (n : ℕ) : L.S n = sampleCount (L.T n) := rfl
theorem S_pos (n : ℕ) : 0 < L.S n := sampleCount_pos (L.T n)
theorem B_eq (n : ℕ) : L.B n = (L.T n + 1) * L.S n := rfl
theorem histLen_eq (n t : ℕ) : L.histLen n t = n + t * (1 + L.B n) := rfl
theorem prepCode_eq (n t : ℕ) : L.prepCode n t = (L.prepCirc (n, t)).code := rfl
theorem outCode_eq (n : ℕ) : L.outCode n = (L.outCirc n).code := rfl
theorem prepWidth_eq (n t : ℕ) :
    L.prepWidth n t = L.histLen n t + 1 + (L.prepCode n t).1.length + 1 + L.T n := rfl
theorem allBlksW_eq (n : ℕ) : L.allBlksW n = L.mGroupOff n (L.T n + 1) := rfl
theorem stepW_eq (n t : ℕ) : L.stepW n t = 1 + L.prepWidth n t + L.allBlksW n := rfl
theorem stepOff_eq (n t : ℕ) :
    L.stepOff n t = n + ((List.range t).map fun u => L.stepW n u).sum := rfl
theorem coinWire_eq (n t : ℕ) : L.coinWire n t = L.stepOff n t := rfl
theorem prepBase_eq (n t : ℕ) : L.prepBase n t = L.stepOff n t + 1 := rfl
theorem xBufBase_eq (n t : ℕ) :
    L.xBufBase n t = L.prepBase n t + (L.histLen n t + 1) + (L.prepCode n t).1.length + 1 := rfl
theorem blkOff_eq (n t m j : ℕ) :
    L.blkOff n t m j = L.prepBase n t + L.prepWidth n t + L.mGroupOff n m + j * L.blkW n m := rfl
theorem outBase_eq (n : ℕ) : L.outBase n = L.stepOff n (L.T n) := rfl
theorem ansWire_eq (n : ℕ) :
    L.ansWire n = L.outBase n + L.histLen n (L.T n) + (L.outCode n).1.length + 1 := rfl
theorem totalWidth_eq (n : ℕ) : L.totalWidth n = L.ansWire n + 1 := rfl
theorem histWires_eq (n t : ℕ) :
    L.histWires n t = List.range n ++ (List.range t).flatMap (L.stepOutWires n) := rfl
theorem stepBlockSpecs_eq (n t : ℕ) :
    L.stepBlockSpecs n t = (List.range (L.T n + 1)).flatMap fun m =>
      (List.range (L.S n)).map fun j => (m, L.blkOff n t m j, L.blkW n m, L.blkGates n m) := rfl
theorem stepGates_eq (n t : ℕ) :
    L.stepGates n t = (true, L.coinWire n t, []) :: L.stepPrepGates n t ++
      (L.stepBlockSpecs n t).flatMap fun b => qBlockGates (L.xBufBase n t) b.1 b.2.1 b.2.2.2 := rfl

theorem blkW_pos (n m : ℕ) : 0 < L.blkW n m :=
  (ampAvgCircuit L.V L.c L.s L.qV (L.T n) m).width_pos m

theorem le_blkW (n m : ℕ) : m ≤ L.blkW n m :=
  (ampAvgCircuit L.V L.c L.s L.qV (L.T n) m).le_width m

theorem mGroupOff_succ (n m : ℕ) :
    L.mGroupOff n (m + 1) = L.mGroupOff n m + L.S n * L.blkW n m := by
  simp [mGroupOff, List.range_succ]

theorem mGroupOff_mono (n : ℕ) : Monotone (L.mGroupOff n) := by
  intro a b hab
  induction hab with
  | refl => exact le_rfl
  | step _ ih => rw [mGroupOff_succ]; omega

theorem stepOff_succ (n t : ℕ) : L.stepOff n (t + 1) = L.stepOff n t + L.stepW n t := by
  simp [stepOff, List.range_succ, Nat.add_assoc]

theorem stepOff_mono (n : ℕ) : Monotone (L.stepOff n) := by
  intro a b hab
  induction hab with
  | refl => exact le_rfl
  | step _ ih => rw [stepOff_succ]; omega

theorem length_stepOutWires (n u : ℕ) : (L.stepOutWires n u).length = 1 + L.B n := by
  simp only [stepOutWires, List.length_cons, List.length_flatMap, List.length_map,
    List.length_range, List.map_const', List.sum_replicate, smul_eq_mul, B]
  omega

theorem length_histWires (n t : ℕ) : (L.histWires n t).length = L.histLen n t := by
  simp only [histWires, List.length_append, List.length_range, List.length_flatMap,
    length_stepOutWires, List.map_const', List.sum_replicate, smul_eq_mul, histLen]

theorem blkOff_end_le_stepOff_succ {n t m j : ℕ} (hm : m < L.T n + 1) (hj : j < L.S n) :
    L.blkOff n t m j + L.blkW n m ≤ L.stepOff n (t + 1) := by
  have h1 : (j + 1) * L.blkW n m ≤ L.S n * L.blkW n m := Nat.mul_le_mul_right _ (by omega)
  rw [Nat.add_mul, one_mul] at h1
  have h2 : L.mGroupOff n (m + 1) ≤ L.allBlksW n := L.mGroupOff_mono n (by omega)
  rw [mGroupOff_succ] at h2
  rw [stepOff_succ]
  dsimp only [blkOff, stepW, prepBase]
  omega

theorem mem_histWires_lt {n t u : ℕ} (hu : u ∈ L.histWires n t) : u < L.stepOff n t := by
  rcases List.mem_append.mp hu with hu | hu
  · have := List.mem_range.mp hu
    have h0 : n ≤ L.stepOff n t := by dsimp only [stepOff]; omega
    omega
  · obtain ⟨s, hs, hu⟩ := List.mem_flatMap.mp hu
    have hs := List.mem_range.mp hs
    have hstep := L.stepOff_mono n (show s + 1 ≤ t by omega)
    rcases List.mem_cons.mp hu with rfl | hu
    · rw [stepOff_succ] at hstep; dsimp only [coinWire, stepW] at *; omega
    · obtain ⟨m, hm, hu⟩ := List.mem_flatMap.mp hu
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hu
      have hm := List.mem_range.mp hm; have hj := List.mem_range.mp hj
      have hpos := L.blkW_pos n m
      have hend := L.blkOff_end_le_stepOff_succ (t := s) hm hj
      omega

theorem mem_histWires_not_internal {n t s m j u : ℕ} (hm : m < L.T n + 1) (hj : j < L.S n)
    (hu : u ∈ L.histWires n t) :
    ¬ (L.blkOff n s m j + 1 ≤ u ∧ u < L.blkOff n s m j + L.blkW n m) := by
  intro ⟨hlo, hhi⟩
  rcases List.mem_append.mp hu with hu | hu
  · have := List.mem_range.mp hu
    have : n ≤ L.blkOff n s m j := by dsimp only [blkOff, prepBase, stepOff]; omega
    omega
  · obtain ⟨s', _, hu⟩ := List.mem_flatMap.mp hu
    rcases lt_trichotomy s' s with hlt | rfl | hgt
    · have hst := L.stepOff_mono n (show s' + 1 ≤ s by omega)
      rcases List.mem_cons.mp hu with rfl | hu
      · rw [stepOff_succ] at hst; dsimp only [coinWire, blkOff, prepBase, stepW] at *; omega
      · obtain ⟨m', hm', hu⟩ := List.mem_flatMap.mp hu
        obtain ⟨j', hj', rfl⟩ := List.mem_map.mp hu
        have hm' := List.mem_range.mp hm'; have hj' := List.mem_range.mp hj'
        have hend := L.blkOff_end_le_stepOff_succ (t := s') hm' hj'
        have hpos := L.blkW_pos n m'
        dsimp only [blkOff, prepBase] at *; omega
    · rcases List.mem_cons.mp hu with rfl | hu
      · dsimp only [coinWire, blkOff, prepBase] at *; omega
      · obtain ⟨m', hm', hu⟩ := List.mem_flatMap.mp hu
        obtain ⟨j', hj', rfl⟩ := List.mem_map.mp hu
        have hm' := List.mem_range.mp hm'; have hj' := List.mem_range.mp hj'
        rcases lt_trichotomy m' m with hm_lt | rfl | hm_gt
        · have h1 : (j' + 1) * L.blkW n m' ≤ L.S n * L.blkW n m' :=
            Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, one_mul] at h1
          have h2 := L.mGroupOff_mono n (show m' + 1 ≤ m by omega)
          rw [mGroupOff_succ] at h2
          have hpos := L.blkW_pos n m'
          dsimp only [blkOff] at *; omega
        · rcases lt_trichotomy j' j with hj_lt | rfl | hj_gt
          · have : (j' + 1) * L.blkW n m' ≤ j * L.blkW n m' := Nat.mul_le_mul_right _ (by omega)
            rw [Nat.add_mul, one_mul] at this
            have hpos := L.blkW_pos n m'
            dsimp only [blkOff] at *; omega
          · omega
          · have : (j + 1) * L.blkW n m' ≤ j' * L.blkW n m' := Nat.mul_le_mul_right _ (by omega)
            rw [Nat.add_mul, one_mul] at this
            dsimp only [blkOff] at *; omega
        · have h1 : (j + 1) * L.blkW n m ≤ L.S n * L.blkW n m :=
            Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, one_mul] at h1
          have h2 := L.mGroupOff_mono n (show m + 1 ≤ m' by omega)
          rw [mGroupOff_succ] at h2
          dsimp only [blkOff] at *; omega
    · have hst := L.stepOff_mono n (show s + 1 ≤ s' by omega)
      have hend := L.blkOff_end_le_stepOff_succ (t := s) hm hj
      rcases List.mem_cons.mp hu with rfl | hu
      · dsimp only [coinWire] at *; omega
      · obtain ⟨m', _, hu⟩ := List.mem_flatMap.mp hu
        obtain ⟨j', _, rfl⟩ := List.mem_map.mp hu
        dsimp only [blkOff, prepBase] at *; omega

theorem stepGates_wellFormed {n t : ℕ} (ht : t < L.T n) (g : GateCode) (hg : g ∈ L.stepGates n t) :
    GateCode.WellFormed (L.totalWidth n) g := by
  have hst_le : L.stepOff n (t + 1) ≤ L.outBase n := L.stepOff_mono n (by omega)
  have hout_lt : L.outBase n < L.totalWidth n := by dsimp only [totalWidth, ansWire]; omega
  rcases List.mem_cons.mp hg with rfl | hg
  · refine ⟨?_, rfl⟩
    rw [stepOff_succ] at hst_le; dsimp only [coinWire, stepW] at *; omega
  · rcases List.mem_append.mp hg with hg | hg
    · exact (isClassical_shiftedReversibleBlock (N := L.totalWidth n)
        (fun u hu => by
          rcases List.mem_append.mp hu with hu | hu
          · have := L.mem_histWires_lt hu; dsimp only [prepBase]; omega
          · simp only [List.mem_singleton] at hu; subst hu; dsimp only [coinWire, prepBase]; omega)
        (by
          rw [List.length_append, List.length_singleton, L.length_histWires]
          rw [stepOff_succ] at hst_le
          dsimp only [prepBase, stepW, prepWidth, totalWidth, ansWire] at *; omega)
        g hg).2
    · obtain ⟨b, hb, hg⟩ := List.mem_flatMap.mp hg
      obtain ⟨m, hm, hb⟩ := List.mem_flatMap.mp hb
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hb
      have hm := List.mem_range.mp hm; have hj := List.mem_range.mp hj
      have hend := L.blkOff_end_le_stepOff_succ (t := t) hm hj
      rcases List.mem_append.mp hg with hg | hg
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
        have hi := List.mem_range.mp hi
        have hmW := L.le_blkW n m
        have hxbuf_le : L.xBufBase n t + m ≤ L.blkOff n t m j := by
          dsimp only [xBufBase, blkOff, prepWidth]; omega
        refine ⟨by simp, ?_, ?_⟩ <;> simp <;> omega
      · obtain ⟨g0, hg0, rfl⟩ := List.mem_map.mp hg
        have hwf0 := (ampAvgCircuit L.V L.c L.s L.qV (L.T n) m).wellFormed m g0 hg0
        exact hwf0.shift (by dsimp only [blkW] at hend ⊢; omega)

theorem simGates_wellFormed (n : ℕ) (g : GateCode) (hg : g ∈ L.simGates n) :
    GateCode.WellFormed (L.totalWidth n) g := by
  rcases List.mem_append.mp hg with hg | hg
  · rcases List.mem_append.mp hg with hg | hg
    · obtain ⟨t, ht, hg⟩ := List.mem_flatMap.mp hg
      exact L.stepGates_wellFormed (List.mem_range.mp ht) g hg
    · exact (isClassical_shiftedReversibleBlock (N := L.totalWidth n)
        (fun u hu => L.mem_histWires_lt hu)
        (by rw [L.length_histWires]; dsimp only [totalWidth, ansWire, outBase, outCode]; omega)
        g hg).2
  · exact (isClassical_swapCodes (by dsimp only [ansWire]; omega)
      (by dsimp only [totalWidth]; omega) g hg).2

private theorem computableInPolyTime_T : ComputableInPolyTime L.T encUnary encUnary := by
  unfold T; fun_prop

private theorem computableInPolyTime_S : ComputableInPolyTime L.S encUnary encUnary := by
  have hT := L.computableInPolyTime_T
  change ComputableInPolyTime (fun n => sampleCount (L.T n)) encUnary encUnary
  exact computableInPolyTime_sampleCount.comp hT

private theorem computableInPolyTime_B : ComputableInPolyTime L.B encUnary encUnary := by
  have hT := L.computableInPolyTime_T
  have hS := L.computableInPolyTime_S
  unfold B
  exact ComputableInPolyTime.unary_mul'
    (ComputableInPolyTime.unary_add' hT (ComputableInPolyTime.const 1)) hS

private theorem computableInPolyTime_blkW :
    ComputableInPolyTime (fun p : ℕ × ℕ => L.blkW p.1 p.2)
      (encPair encUnary encUnary) encUnary := by
  have harg : ComputableInPolyTime (fun p : ℕ × ℕ => (L.T p.1, p.2))
      (encPair encUnary encUnary) (encPair encUnary encUnary) :=
    (L.computableInPolyTime_T.comp (ComputableInPolyTime.fst encUnary encUnary)).prod
      (ComputableInPolyTime.snd encUnary encUnary)
  have hcomp := (computableInPolyTime_ampAvgCircuit_width L.V L.hgap L.qV).comp harg
  simpa only [Function.comp_def, blkW] using hcomp

private theorem computableInPolyTime_blkGates :
    ComputableInPolyTime (fun p : ℕ × ℕ => L.blkGates p.1 p.2)
      (encPair encUnary encUnary) (encList encGateCode) := by
  have harg : ComputableInPolyTime (fun p : ℕ × ℕ => (L.T p.1, p.2))
      (encPair encUnary encUnary) (encPair encUnary encUnary) :=
    (L.computableInPolyTime_T.comp (ComputableInPolyTime.fst encUnary encUnary)).prod
      (ComputableInPolyTime.snd encUnary encUnary)
  have hcomp := (computableInPolyTime_ampAvgCircuit_gates L.V L.hgap L.qV).comp harg
  simpa only [Function.comp_def, blkGates] using hcomp

private theorem computableInPolyTime_listSumUnary {γ : Type} {enc : γ ↪ List Bool}
    {l : γ → List ℕ} (hl : ComputableInPolyTime l enc (encList encUnary)) :
    ComputableInPolyTime (fun c => (l c).sum) enc encUnary := by
  have hstep : ComputableInPolyTime (fun p : ℕ × ℕ => p.1 + p.2)
      (encPair encUnary encUnary) encUnary :=
    ComputableInPolyTime.unary_add' (ComputableInPolyTime.fst encUnary encUnary)
      (ComputableInPolyTime.snd encUnary encUnary)
  have heq : (fun c => (l c).sum) = fun c => (l c).foldl (· + ·) 0 := by
    funext c; exact List.sum_eq_foldl
  rw [heq]
  have hsum_le : ∀ (xs : List ℕ), xs.sum ≤ (encList encUnary xs).length := by
    intro xs
    induction xs with
    | nil => simp
    | cons a as ih =>
      simp only [List.sum_cons, encList_cons, List.length_append, length_frame,
        encUnary_apply, List.length_replicate]
      omega
  refine (ComputableInPolyTime.foldl_spec hl (ComputableInPolyTime.const 0) hstep
    (fun _ consumed acc => acc = consumed.sum)
    (fun _ => rfl)
    (fun _ consumed acc v _ hinv => by simp [hinv])
    (size := fun c => (encList encUnary (l c)).length)
    hl.polyBounded_length
    (fun c consumed acc hpref hinv => by
      subst hinv
      have hsub : consumed.sum ≤ (l c).sum := by
        obtain ⟨rest, hr⟩ := hpref
        rw [← hr, List.sum_append]; omega
      simpa [encUnary_apply] using hsub.trans (hsum_le (l c)))).1

private theorem computableInPolyTime_mGroupOff :
    ComputableInPolyTime (fun p : ℕ × ℕ => L.mGroupOff p.1 p.2)
      (encPair encUnary encUnary) encUnary := by
  let encQ := encPair (encPair encUnary encUnary) encUnary
  have hq11 : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => q.1.1) encQ encUnary :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hq2 : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => q.2) encQ encUnary :=
    ComputableInPolyTime.snd _ _
  have hf : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => L.S q.1.1 * L.blkW q.1.1 q.2)
      encQ encUnary :=
    ComputableInPolyTime.unary_mul' (L.computableInPolyTime_S.comp hq11)
      (L.computableInPolyTime_blkW.comp (hq11.prod hq2))
  have hlist : ComputableInPolyTime
      (fun p : ℕ × ℕ => (List.range p.2).map fun m' => L.S p.1 * L.blkW p.1 m')
      (encPair encUnary encUnary) (encList encUnary) :=
    ComputableInPolyTime.mapWith hf ComputableInPolyTime.id'
      (ComputableInPolyTime.range.comp (ComputableInPolyTime.snd encUnary encUnary))
  unfold mGroupOff
  exact computableInPolyTime_listSumUnary hlist

private theorem computableInPolyTime_histLen :
    ComputableInPolyTime (fun p : ℕ × ℕ => L.histLen p.1 p.2)
      (encPair encUnary encUnary) encUnary := by
  have hp1 := ComputableInPolyTime.fst encUnary encUnary
  have hp2 := ComputableInPolyTime.snd encUnary encUnary
  unfold histLen
  exact ComputableInPolyTime.unary_add' hp1
    (ComputableInPolyTime.unary_mul' hp2
      (ComputableInPolyTime.unary_add' (ComputableInPolyTime.const 1)
        (L.computableInPolyTime_B.comp hp1)))

private theorem computableInPolyTime_prepWidth :
    ComputableInPolyTime (fun p : ℕ × ℕ => L.prepWidth p.1 p.2)
      (encPair encUnary encUnary) encUnary := by
  have hp1 := ComputableInPolyTime.fst encUnary encUnary
  have hhl := L.computableInPolyTime_histLen
  have hpglen : ComputableInPolyTime (fun p : ℕ × ℕ => (L.prepCode p.1 p.2).1.length)
      (encPair encUnary encUnary) encUnary := by
    unfold prepCode
    exact (ComputableInPolyTime.length_list encGate).comp
      ((ComputableInPolyTime.fst _ _).comp L.hprepCode)
  unfold prepWidth
  exact ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_add' hhl (ComputableInPolyTime.const 1)) hpglen)
      (ComputableInPolyTime.const 1))
    (L.computableInPolyTime_T.comp hp1)

private theorem computableInPolyTime_stepOff :
    ComputableInPolyTime (fun p : ℕ × ℕ => L.stepOff p.1 p.2)
      (encPair encUnary encUnary) encUnary := by
  have hp1 := ComputableInPolyTime.fst encUnary encUnary
  have hp2 := ComputableInPolyTime.snd encUnary encUnary
  have hT := L.computableInPolyTime_T
  have hmg := L.computableInPolyTime_mGroupOff
  have hall : ComputableInPolyTime (fun p : ℕ × ℕ => L.allBlksW p.1)
      (encPair encUnary encUnary) encUnary := by
    unfold allBlksW
    exact hmg.comp (hp1.prod
      (ComputableInPolyTime.unary_add' (hT.comp hp1) (ComputableInPolyTime.const 1)))
  have hstepW : ComputableInPolyTime (fun p : ℕ × ℕ => L.stepW p.1 p.2)
      (encPair encUnary encUnary) encUnary := by
    unfold stepW
    exact ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add' (ComputableInPolyTime.const 1)
        L.computableInPolyTime_prepWidth) hall
  let encQ := encPair (encPair encUnary encUnary) encUnary
  have hq11 : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => q.1.1) encQ encUnary :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hlist : ComputableInPolyTime
      (fun p : ℕ × ℕ => (List.range p.2).map fun u => L.stepW p.1 u)
      (encPair encUnary encUnary) (encList encUnary) :=
    ComputableInPolyTime.mapWith
      (hstepW.comp (hq11.prod (ComputableInPolyTime.snd _ _)))
      ComputableInPolyTime.id' (ComputableInPolyTime.range.comp hp2)
  have hsum := computableInPolyTime_listSumUnary hlist
  unfold stepOff
  exact ComputableInPolyTime.unary_add' hp1 hsum

private theorem computableInPolyTime_blkOff :
    ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × ℕ => L.blkOff p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) encUnary := by
  let encP := encPair (encPair (encPair encUnary encUnary) encUnary) encUnary
  let PTy := ((ℕ × ℕ) × ℕ) × ℕ
  have hp11 : ComputableInPolyTime (fun p : PTy => p.1.1) encP (encPair encUnary encUnary) :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hpn : ComputableInPolyTime (fun p : PTy => p.1.1.1) encP encUnary :=
    (ComputableInPolyTime.fst encUnary encUnary).comp hp11
  have hpm : ComputableInPolyTime (fun p : PTy => p.1.2) encP encUnary :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hpj : ComputableInPolyTime (fun p : PTy => p.2) encP encUnary :=
    ComputableInPolyTime.snd _ _
  have h1 := L.computableInPolyTime_stepOff.comp hp11
  have h2 := L.computableInPolyTime_prepWidth.comp hp11
  have h3 := L.computableInPolyTime_mGroupOff.comp (hpn.prod hpm)
  have h4 := L.computableInPolyTime_blkW.comp (hpn.prod hpm)
  unfold blkOff prepBase
  exact ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_add' h1 (ComputableInPolyTime.const 1)) h2) h3)
    (ComputableInPolyTime.unary_mul' hpj h4)

private theorem computableInPolyTime_histWires :
    ComputableInPolyTime (fun p : ℕ × ℕ => L.histWires p.1 p.2)
      (encPair encUnary encUnary) (encList encUnary) := by
  have hp1 := ComputableInPolyTime.fst encUnary encUnary
  have hp2 := ComputableInPolyTime.snd encUnary encUnary
  have hT := L.computableInPolyTime_T
  have hS := L.computableInPolyTime_S
  have hst := L.computableInPolyTime_stepOff
  have hbo := L.computableInPolyTime_blkOff
  have hid2 : ComputableInPolyTime (fun p : ℕ × ℕ => p)
      (encPair encUnary encUnary) (encPair encUnary encUnary) := ComputableInPolyTime.id'
  have hid3 : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => q)
      (encPair (encPair encUnary encUnary) encUnary)
      (encPair (encPair encUnary encUnary) encUnary) := ComputableInPolyTime.id'
  have hstepOut : ComputableInPolyTime (fun p : ℕ × ℕ => L.stepOutWires p.1 p.2)
      (encPair encUnary encUnary) (encList encUnary) := by
    have hq11 : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => q.1.1)
        (encPair (encPair encUnary encUnary) encUnary) encUnary :=
      (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
    have hrangeS : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => List.range (L.S q.1.1))
        (encPair (encPair encUnary encUnary) encUnary) (encList encUnary) := by
      simpa only [Function.comp_def] using ComputableInPolyTime.range.comp (hS.comp hq11)
    have hinner : ComputableInPolyTime
        (fun q : (ℕ × ℕ) × ℕ => (List.range (L.S q.1.1)).map fun j => L.blkOff q.1.1 q.1.2 q.2 j)
        (encPair (encPair encUnary encUnary) encUnary) (encList encUnary) :=
      ComputableInPolyTime.mapWith hbo hid3 hrangeS
    have hrangeT : ComputableInPolyTime (fun p : ℕ × ℕ => List.range (L.T p.1 + 1))
        (encPair encUnary encUnary) (encList encUnary) := by
      simpa only [Function.comp_def] using ComputableInPolyTime.range.comp
        (ComputableInPolyTime.unary_add' (hT.comp hp1) (ComputableInPolyTime.const 1))
    have hflat : ComputableInPolyTime
        (fun p : ℕ × ℕ => (List.range (L.T p.1 + 1)).flatMap fun m =>
          (List.range (L.S p.1)).map fun j => L.blkOff p.1 p.2 m j)
        (encPair encUnary encUnary) (encList encUnary) :=
      ComputableInPolyTime.flatMapWithInput hrangeT hinner
    unfold stepOutWires coinWire
    exact (ComputableInPolyTime.cons encUnary).comp (hst.prod hflat)
  have hq11 : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => q.1.1)
      (encPair (encPair encUnary encUnary) encUnary) encUnary :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hrange2 : ComputableInPolyTime (fun p : ℕ × ℕ => List.range p.2)
      (encPair encUnary encUnary) (encList encUnary) := by
    simpa only [Function.comp_def] using ComputableInPolyTime.range.comp hp2
  have hstepOut_q : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => L.stepOutWires q.1.1 q.2)
      (encPair (encPair encUnary encUnary) encUnary) (encList encUnary) := by
    simpa only [Function.comp_def] using hstepOut.comp (hq11.prod (ComputableInPolyTime.snd _ _))
  have hflat : ComputableInPolyTime
      (fun p : ℕ × ℕ => (List.range p.2).flatMap (L.stepOutWires p.1))
      (encPair encUnary encUnary) (encList encUnary) :=
    ComputableInPolyTime.flatMapWithInput hrange2 hstepOut_q
  unfold histWires
  exact (ComputableInPolyTime.listAppend encUnary).comp
    ((ComputableInPolyTime.range.comp hp1).prod hflat)

private theorem computableInPolyTime_ansWire :
    ComputableInPolyTime L.ansWire encUnary encUnary := by
  have hT := L.computableInPolyTime_T
  have hst := L.computableInPolyTime_stepOff
  have houtBase : ComputableInPolyTime L.outBase encUnary encUnary := by
    unfold outBase
    exact hst.comp (ComputableInPolyTime.id'.prod hT)
  have hhl : ComputableInPolyTime (fun n => L.histLen n (L.T n)) encUnary encUnary :=
    L.computableInPolyTime_histLen.comp (ComputableInPolyTime.id'.prod hT)
  have houtLen : ComputableInPolyTime (fun n => (L.outCode n).1.length) encUnary encUnary := by
    unfold outCode
    exact (ComputableInPolyTime.length_list encGate).comp
      ((ComputableInPolyTime.fst _ _).comp L.houtCode)
  unfold ansWire
  exact ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add' houtBase hhl) houtLen)
    (ComputableInPolyTime.const 1)

theorem computableInPolyTime_totalWidth :
    ComputableInPolyTime L.totalWidth encUnary encUnary := by
  unfold totalWidth
  exact ComputableInPolyTime.unary_add' L.computableInPolyTime_ansWire
    (ComputableInPolyTime.const 1)

theorem computableInPolyTime_simGates :
    ComputableInPolyTime L.simGates encUnary (encList encGateCode) := by
  have hp1 := ComputableInPolyTime.fst encUnary encUnary
  have hT := L.computableInPolyTime_T
  have hS := L.computableInPolyTime_S
  have hst := L.computableInPolyTime_stepOff
  have hbo := L.computableInPolyTime_blkOff
  have hhw := L.computableInPolyTime_histWires
  have hbg := L.computableInPolyTime_blkGates
  have hprepCode := L.hprepCode
  have houtCode := L.houtCode
  have hprepGates : ComputableInPolyTime (fun p : ℕ × ℕ => L.stepPrepGates p.1 p.2)
      (encPair encUnary encUnary) (encList encGateCode) := by
    have hsrcs : ComputableInPolyTime
        (fun p : ℕ × ℕ => L.histWires p.1 p.2 ++ [L.coinWire p.1 p.2])
        (encPair encUnary encUnary) (encList encUnary) := by
      unfold coinWire
      exact (ComputableInPolyTime.listAppend encUnary).comp
        (hhw.prod ((ComputableInPolyTime.cons encUnary).comp
          (hst.prod (ComputableInPolyTime.const []))))
    have hbase : ComputableInPolyTime (fun p : ℕ × ℕ => L.prepBase p.1 p.2)
        (encPair encUnary encUnary) encUnary := by
      unfold prepBase
      exact ComputableInPolyTime.unary_add' hst (ComputableInPolyTime.const 1)
    unfold stepPrepGates prepCode
    exact computableInPolyTime_shiftedReversibleBlock hsrcs hbase (hT.comp hp1) hprepCode
  have hstepBlks : ComputableInPolyTime
      (fun p : ℕ × ℕ => (L.stepBlockSpecs p.1 p.2).flatMap
        fun b => qBlockGates (L.xBufBase p.1 p.2) b.1 b.2.1 b.2.2.2)
      (encPair encUnary encUnary) (encList encGateCode) := by
    have heq : (fun p : ℕ × ℕ => (L.stepBlockSpecs p.1 p.2).flatMap
          fun b => qBlockGates (L.xBufBase p.1 p.2) b.1 b.2.1 b.2.2.2) =
        fun p => (List.range (L.T p.1 + 1)).flatMap fun m =>
          (List.range (L.S p.1)).flatMap fun j =>
            qBlockGates (L.xBufBase p.1 p.2) m (L.blkOff p.1 p.2 m j) (L.blkGates p.1 m) := by
      funext p
      simp [stepBlockSpecs, List.flatMap_assoc, List.flatMap_map]
    rw [heq]
    have hxbuf : ComputableInPolyTime (fun p : ℕ × ℕ => L.xBufBase p.1 p.2)
        (encPair encUnary encUnary) encUnary := by
      have hpglen : ComputableInPolyTime (fun p : ℕ × ℕ => (L.prepCode p.1 p.2).1.length)
          (encPair encUnary encUnary) encUnary := by
        unfold prepCode
        exact (ComputableInPolyTime.length_list encGate).comp
          ((ComputableInPolyTime.fst _ _).comp hprepCode)
      unfold xBufBase prepBase
      exact ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_add'
            (ComputableInPolyTime.unary_add' hst (ComputableInPolyTime.const 1))
            (ComputableInPolyTime.unary_add' L.computableInPolyTime_histLen
              (ComputableInPolyTime.const 1))) hpglen)
        (ComputableInPolyTime.const 1)
    let encR := encPair (encPair (encPair encUnary encUnary) encUnary) encUnary
    let RTy := ((ℕ × ℕ) × ℕ) × ℕ
    have hr11 : ComputableInPolyTime (fun r : RTy => r.1.1) encR (encPair encUnary encUnary) :=
      (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
    have hrn : ComputableInPolyTime (fun r : RTy => r.1.1.1) encR encUnary :=
      (ComputableInPolyTime.fst encUnary encUnary).comp hr11
    have hrm : ComputableInPolyTime (fun r : RTy => r.1.2) encR encUnary :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
    have hqblk : ComputableInPolyTime
        (fun r : RTy =>
          qBlockGates (L.xBufBase r.1.1.1 r.1.1.2) r.1.2 (L.blkOff r.1.1.1 r.1.1.2 r.1.2 r.2)
            (L.blkGates r.1.1.1 r.1.2))
        encR (encList encGateCode) := by
      let encQ := encPair encR encUnary
      have hq1 : ComputableInPolyTime (fun q : RTy × ℕ => q.1) encQ encR :=
        ComputableInPolyTime.fst _ _
      have hq2 : ComputableInPolyTime (fun q : RTy × ℕ => q.2) encQ encUnary :=
        ComputableInPolyTime.snd _ _
      have hcopy : ComputableInPolyTime
          (fun r : RTy => (List.range r.1.2).map fun i =>
            ((false, L.blkOff r.1.1.1 r.1.1.2 r.1.2 r.2 + i,
              [L.xBufBase r.1.1.1 r.1.1.2 + i]) : GateCode))
          encR (encList encGateCode) := by
        have htgt : ComputableInPolyTime (fun q : RTy × ℕ =>
            L.blkOff q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2 + q.2) encQ encUnary :=
          ComputableInPolyTime.unary_add' (hbo.comp hq1) hq2
        have hctrl : ComputableInPolyTime (fun q : RTy × ℕ =>
            [L.xBufBase q.1.1.1.1 q.1.1.1.2 + q.2]) encQ (encList encUnary) :=
          (ComputableInPolyTime.cons encUnary).comp
            ((ComputableInPolyTime.unary_add' (hxbuf.comp (hr11.comp hq1)) hq2).prod
              (ComputableInPolyTime.const []))
        have hf : ComputableInPolyTime
            (fun q : RTy × ℕ =>
              ((false, L.blkOff q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2 + q.2,
                [L.xBufBase q.1.1.1.1 q.1.1.1.2 + q.2]) : GateCode))
            encQ encGateCode :=
          (ComputableInPolyTime.const false).prod (htgt.prod hctrl)
        exact ComputableInPolyTime.mapWith hf
          (ComputableInPolyTime.id' : ComputableInPolyTime (fun r : RTy => r) encR encR)
          (ComputableInPolyTime.range.comp hrm)
      have hsh : ComputableInPolyTime
          (fun r : RTy =>
            (L.blkGates r.1.1.1 r.1.2).map (GateCode.shift (L.blkOff r.1.1.1 r.1.1.2 r.1.2 r.2)))
          encR (encList encGateCode) :=
        computableInPolyTime_shiftGates hbo (hbg.comp (hrn.prod hrm))
      simp_rw [qBlockGates_eq]
      exact (ComputableInPolyTime.listAppend encGateCode).comp (hcopy.prod hsh)
    have hq11 : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => q.1.1)
        (encPair (encPair encUnary encUnary) encUnary) encUnary :=
      (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
    have hrangeS : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => List.range (L.S q.1.1))
        (encPair (encPair encUnary encUnary) encUnary) (encList encUnary) := by
      simpa only [Function.comp_def] using ComputableInPolyTime.range.comp (hS.comp hq11)
    have hinner : ComputableInPolyTime
        (fun q : (ℕ × ℕ) × ℕ => (List.range (L.S q.1.1)).flatMap fun j =>
          qBlockGates (L.xBufBase q.1.1 q.1.2) q.2 (L.blkOff q.1.1 q.1.2 q.2 j)
            (L.blkGates q.1.1 q.2))
        (encPair (encPair encUnary encUnary) encUnary) (encList encGateCode) :=
      ComputableInPolyTime.flatMapWithInput hrangeS hqblk
    have hrangeT : ComputableInPolyTime (fun p : ℕ × ℕ => List.range (L.T p.1 + 1))
        (encPair encUnary encUnary) (encList encUnary) := by
      simpa only [Function.comp_def] using ComputableInPolyTime.range.comp
        (ComputableInPolyTime.unary_add' (hT.comp hp1) (ComputableInPolyTime.const 1))
    exact ComputableInPolyTime.flatMapWithInput hrangeT hinner
  have hstep : ComputableInPolyTime (fun p : ℕ × ℕ => L.stepGates p.1 p.2)
      (encPair encUnary encUnary) (encList encGateCode) := by
    unfold stepGates coinWire
    have htail := (ComputableInPolyTime.listAppend encGateCode).comp (hprepGates.prod hstepBlks)
    have hhd : ComputableInPolyTime (fun p : ℕ × ℕ => ((true, L.stepOff p.1 p.2, []) : GateCode))
        (encPair encUnary encUnary) encGateCode :=
      (ComputableInPolyTime.const true).prod (hst.prod (ComputableInPolyTime.const []))
    exact (ComputableInPolyTime.cons encGateCode).comp (hhd.prod htail)
  have hallSteps : ComputableInPolyTime
      (fun n : ℕ => (List.range (L.T n)).flatMap (L.stepGates n))
      encUnary (encList encGateCode) :=
    ComputableInPolyTime.flatMapWith hstep ComputableInPolyTime.id'
      (ComputableInPolyTime.range.comp hT)
  have houtGates : ComputableInPolyTime L.outGates encUnary (encList encGateCode) := by
    unfold outGates outBase outCode
    exact computableInPolyTime_shiftedReversibleBlock
      (hhw.comp (ComputableInPolyTime.id'.prod hT))
      (hst.comp (ComputableInPolyTime.id'.prod hT))
      (ComputableInPolyTime.const 1) houtCode
  have hsw : ComputableInPolyTime (fun n => swapCodes (L.ansWire n))
      encUnary (encList encGateCode) := by
    have hans := L.computableInPolyTime_ansWire
    unfold swapCodes swapWireCodes
    have hg1 : ComputableInPolyTime (fun n => ((false, 0, [L.ansWire n]) : GateCode))
        encUnary encGateCode :=
      (ComputableInPolyTime.const false).prod ((ComputableInPolyTime.const 0).prod
        ((ComputableInPolyTime.cons encUnary).comp (hans.prod (ComputableInPolyTime.const []))))
    have hg2 : ComputableInPolyTime (fun n => ((false, L.ansWire n, [0]) : GateCode))
        encUnary encGateCode :=
      (ComputableInPolyTime.const false).prod (hans.prod (ComputableInPolyTime.const [0]))
    exact (ComputableInPolyTime.cons encGateCode).comp (hg1.prod
      ((ComputableInPolyTime.cons encGateCode).comp (hg2.prod
        ((ComputableInPolyTime.cons encGateCode).comp (hg1.prod (ComputableInPolyTime.const []))))))
  unfold simGates simBodyGates
  have hbody := (ComputableInPolyTime.listAppend encGateCode).comp (hallSteps.prod houtGates)
  exact (ComputableInPolyTime.listAppend encGateCode).comp (hbody.prod hsw)

/-- Uniform quantum circuit family simulating `L.machine` with `memOracle (quantumSampler ...)`. -/
@[expose] def toUniformCircuitFamily : UniformCircuitFamily where
  width := L.totalWidth
  gates := L.simGates
  computableInPolyTime_width := L.computableInPolyTime_totalWidth
  computableInPolyTime_gates := L.computableInPolyTime_simGates
  le_width n := by
    have h0 : n ≤ L.outBase n := by dsimp only [outBase, stepOff]; omega
    dsimp only [totalWidth, ansWire]; omega
  width_pos n := by dsimp only [totalWidth]; omega
  wellFormed := L.simGates_wellFormed

/-- Circuit suffix from step `t` through `L.outGates n` (before the final `swapCodes`). -/
@[expose] def suffix (n t : ℕ) : List GateCode :=
  ((List.range (L.T n - t)).map (· + t)).flatMap (L.stepGates n) ++ L.outGates n

theorem suffix_zero (n : ℕ) : L.suffix n 0 = L.simBodyGates n := by
  simp [suffix, simBodyGates]

theorem suffix_T (n : ℕ) : L.suffix n (L.T n) = L.outGates n := by
  simp [suffix]

theorem suffix_eq_cons {n t : ℕ} (ht : t < L.T n) :
    L.suffix n t = L.stepGates n t ++ L.suffix n (t + 1) := by
  have hsub : L.T n - t = (L.T n - (t + 1)) + 1 := by omega
  unfold suffix
  rw [hsub, List.range_succ_eq_map, List.map_cons, List.map_map, List.flatMap_cons,
    List.append_assoc]
  simp only [Nat.zero_add, Function.comp_def]
  congr 2
  exact congrArg (fun l => List.flatMap (L.stepGates n) l)
    (List.map_congr_left fun u _ => by omega)

theorem suffix_targets_ge {n t : ℕ} (ht : t ≤ L.T n) (g : GateCode) (hg : g ∈ L.suffix n t) :
    L.stepOff n t ≤ g.2.1 := by
  rcases List.mem_append.mp hg with hg | hg
  · obtain ⟨s, hs, hg⟩ := List.mem_flatMap.mp hg
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hs
    have hst : L.stepOff n t ≤ L.stepOff n (u + t) := L.stepOff_mono n (by omega)
    rcases List.mem_cons.mp hg with rfl | hg
    · dsimp only [coinWire]; omega
    · rcases List.mem_append.mp hg with hg | hg
      · have := (wire_bounds_shiftedReversibleBlock g hg).1
        dsimp only [prepBase] at this; omega
      · obtain ⟨b, hb, hg⟩ := List.mem_flatMap.mp hg
        obtain ⟨m, _, hb⟩ := List.mem_flatMap.mp hb
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hb
        rcases List.mem_append.mp hg with hg | hg
        · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hg; dsimp only [blkOff, prepBase]; omega
        · obtain ⟨g0, _, rfl⟩ := List.mem_map.mp hg
          simp only [GateCode.shift, blkOff, prepBase]; omega
  · have := (wire_bounds_shiftedReversibleBlock g hg).1
    have hst : L.stepOff n t ≤ L.outBase n := L.stepOff_mono n ht
    omega

theorem suffix_ignores_internal {n t s m j : ℕ} (hst : s < t) (ht : t ≤ L.T n)
    (hm : m < L.T n + 1) (hj : j < L.S n) (g : GateCode) (hg : g ∈ L.suffix n t)
    (u : ℕ) (hu1 : L.blkOff n s m j + 1 ≤ u) (hu2 : u < L.blkOff n s m j + L.blkW n m) :
    g.2.1 ≠ u ∧ u ∉ g.2.2 := by
  have hend := L.blkOff_end_le_stepOff_succ (t := s) hm hj
  have hst_off : L.stepOff n (s + 1) ≤ L.stepOff n t := L.stepOff_mono n (by omega)
  have htgt : L.stepOff n t ≤ g.2.1 := L.suffix_targets_ge ht g hg
  refine ⟨by omega, ?_⟩
  rcases List.mem_append.mp hg with hg | hg
  · obtain ⟨s', hs', hg⟩ := List.mem_flatMap.mp hg
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hs'
    have hs'_off : L.stepOff n t ≤ L.stepOff n (r + t) := L.stepOff_mono n (by omega)
    rcases List.mem_cons.mp hg with rfl | hg
    · simp
    · rcases List.mem_append.mp hg with hg | hg
      · intro hmem
        rcases (wire_bounds_shiftedReversibleBlock g hg).2 u hmem with hsrc | hblk
        · rcases List.mem_append.mp hsrc with hsrc | hsrc
          · exact L.mem_histWires_not_internal hm hj hsrc ⟨hu1, hu2⟩
          · simp only [List.mem_singleton] at hsrc; subst hsrc
            dsimp only [coinWire] at *; omega
        · dsimp only [prepBase] at hblk; omega
      · obtain ⟨b, hb, hg⟩ := List.mem_flatMap.mp hg
        obtain ⟨m', _, hb⟩ := List.mem_flatMap.mp hb
        obtain ⟨j', _, rfl⟩ := List.mem_map.mp hb
        rcases List.mem_append.mp hg with hg | hg
        · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hg
          simp only [List.mem_singleton]; dsimp only [xBufBase, prepBase]; omega
        · obtain ⟨g0, _, rfl⟩ := List.mem_map.mp hg
          intro hmem; obtain ⟨v, _, hv⟩ := List.mem_map.mp hmem
          dsimp only [blkOff, prepBase] at hv; omega
  · intro hmem
    rcases (wire_bounds_shiftedReversibleBlock g hg).2 u hmem with hsrc | hblk
    · exact L.mem_histWires_not_internal hm hj hsrc ⟨hu1, hu2⟩
    · have : L.stepOff n t ≤ L.outBase n := L.stepOff_mono n ht
      omega

theorem extractStepBits_histWires (n t u : ℕ) (hu : u < t) (y : Fin (L.totalWidth n) → Bool) :
    extractStepBits n (L.B n) ((L.histWires n t).map (readBit y)) u =
      (readBit y (L.coinWire n u),
        (List.range (L.T n + 1)).flatMap fun m =>
          (List.range (L.S n)).map fun j => readBit y (L.blkOff n u m j)) := by
  have hprefix : (L.histWires n t).map (readBit y) =
      ((L.histWires n u).map (readBit y)) ++
        ((L.stepOutWires n u).map (readBit y)) ++
        (((List.range (t - (u + 1))).map (· + (u + 1))).flatMap (L.stepOutWires n)).map
          (readBit y) := by
    have hsplit : List.range t =
        List.range u ++ [u] ++ (List.range (t - (u + 1))).map (· + (u + 1)) := by
      have h1 : List.range t =
        List.range (u + 1) ++ (List.range (t - (u + 1))).map (· + (u + 1)) := by
        refine List.ext_getElem (by simp; omega) fun i hi1 hi2 => ?_
        by_cases hiu : i < u + 1
        · rw [List.getElem_append_left (by simp; omega)]; simp
        · rw [List.getElem_append_right (by simp; omega)]; simp; omega
      rw [h1, List.range_succ]
    simp only [histWires, hsplit, List.flatMap_append, List.flatMap_singleton, List.map_append,
      List.append_assoc]
  have hlen_u : ((L.histWires n u).map (readBit y)).length = n + u * (1 + L.B n) := by
    rw [List.length_map, L.length_histWires]; rfl
  have hstep_map : (L.stepOutWires n u).map (readBit y) =
      readBit y (L.coinWire n u) ::
        ((List.range (L.T n + 1)).flatMap fun m =>
          (List.range (L.S n)).map fun j => readBit y (L.blkOff n u m j)) := by
    simp [stepOutWires, List.map_flatMap, List.map_map, Function.comp_def]
  have houts_len : ((List.range (L.T n + 1)).flatMap fun m =>
      (List.range (L.S n)).map fun j => readBit y (L.blkOff n u m j)).length = L.B n := by
    simp only [List.length_flatMap, List.length_map, List.length_range, List.map_const',
      List.sum_replicate, smul_eq_mul, B]
  rw [extractStepBits_eq, hprefix, List.append_assoc, hstep_map]
  refine Prod.ext ?_ ?_
  · dsimp only
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
    simp [hlen_u]
  · dsimp only
    rw [show n + u * (1 + L.B n) + 1 = ((L.histWires n u).map (readBit y)).length + 1 by
        rw [hlen_u],
      ← List.drop_drop, List.drop_left]
    simp only [List.cons_append, List.drop_succ_cons, List.drop_zero,
      List.take_append_of_le_length houts_len.ge, List.take_of_length_le houts_len.le]

theorem replayHistory_succ_histWires (n t : ℕ) (y : Fin (L.totalWidth n) → Bool) :
    replayHistory L.machine L.V n (L.T n) (t + 1) ((L.histWires n (t + 1)).map (readBit y)) =
      replayStep L.machine L.V (L.T n)
        (replayHistory L.machine L.V n (L.T n) t ((L.histWires n t).map (readBit y)))
        (readBit y (L.coinWire n t),
          (List.range (L.T n + 1)).flatMap fun m =>
            (List.range (L.S n)).map fun j => readBit y (L.blkOff n t m j)) := by
  have htake : ((L.histWires n (t + 1)).map (readBit y)).take n =
      ((L.histWires n t).map (readBit y)).take n := by
    simp only [histWires, List.map_append, List.take_append_of_le_length
      (by simp : ((List.range n).map (readBit y)).length ≥ n)]
  rw [replayHistory_eq_foldl, replayHistory_eq_foldl]
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, htake]
  have hBeq : (L.T n + 1) * sampleCount (L.T n) = L.B n := rfl
  rw [hBeq]
  have hprev : (List.range t).foldl
      (fun st u => replayStep L.machine L.V (L.T n) st
        (extractStepBits n (L.B n) ((L.histWires n (t + 1)).map (readBit y)) u))
      (FiniteConfig.init L.machine.initial (((L.histWires n t).map (readBit y)).take n), []) =
      (List.range t).foldl
      (fun st u => replayStep L.machine L.V (L.T n) st
        (extractStepBits n (L.B n) ((L.histWires n t).map (readBit y)) u))
      (FiniteConfig.init L.machine.initial (((L.histWires n t).map (readBit y)).take n), []) := by
    refine List.foldl_ext _ _ _ fun st u hu => ?_
    have hu := List.mem_range.mp hu
    rw [L.extractStepBits_histWires n (t + 1) u (by omega) y,
      L.extractStepBits_histWires n t u hu y]
  rw [hprev, L.extractStepBits_histWires n (t + 1) t (by omega) y]

end SimLayout

end OracleSimCircuit

end Papers.arxiv_2411_02602
