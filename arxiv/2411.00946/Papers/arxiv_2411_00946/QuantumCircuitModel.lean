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

public import Papers.arxiv_2411_00946.DualOracleCircuit
public import CslibFrontier.Computability.Complexity.Classes.BQP
public import CslibFrontier.Foundations.Quantum.Measurement.Readout
public import CslibFrontier.Probability.Product

import CslibFrontier.Computability.Circuit.Quantum.HadamardLayer
import CslibFrontier.Computability.Circuit.Quantum.Input
import CslibFrontier.Computability.Circuit.Quantum.Reversible
import CslibFrontier.Computability.Circuit.Quantum.Reversible.Circuit
import CslibFrontier.Computability.Complexity.Classes.BQP.Classical
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Foundations.Data.Nat.Div
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform Dual-Oracle Quantum Circuit Families and Combinators

Polynomial-time uniform dual-oracle quantum circuits (`UniformDualOracleCircuit`) with designated
output registers, supporting exact parallel repetition (`parallel`), deferred-measurement
sequential composition (`bindPair`), uniform random bit generation (`ofUniformBits`), and classical
compilation (`exists_ofPolyTimeBool`).

## Main definitions

* `Papers.arxiv_2411_00946.UniformDualOracleCircuit`: uniform quantum oracle circuit families.
* `Papers.arxiv_2411_00946.UniformDualOracleCircuit.parallel`, `.bindPair`: parallel repetition
  and sequential composition combinators.

## Main results

* `Papers.arxiv_2411_00946.UniformDualOracleCircuit.outputDist_parallel`: independent product
  distribution law (`PMF.pi`).
* `Papers.arxiv_2411_00946.UniformDualOracleCircuit.outputDist_bindPair`: deferred-measurement
  composition law (`PMF.bind`).
-/

public section

namespace Papers.arxiv_2411_00946

open Finset Cslib.Quantum Cslib.BitString Cslib.Complexity Turing.MultiTapeTM
open scoped BigOperators

/-! ### Uniform Dual-Oracle Quantum Circuit Families -/

/-- A polynomial-time uniform family of quantum circuits with designated output block
`[outStart n, outStart n + outLen n)` and coherent access to an external oracle and a classical
proof oracle. -/
@[ext]
structure UniformDualOracleCircuit where
  /-- Total number of qubits on inputs of length `n`. -/
  width : ℕ → ℕ
  /-- Starting wire index of the measured classical output block. -/
  outStart : ℕ → ℕ
  /-- Number of bits in the measured classical output block. -/
  outLen : ℕ → ℕ
  /-- Dual-oracle instruction list in execution order. -/
  gates : ℕ → List DualOracleGateCode
  computableInPolyTime_width : ComputableInPolyTime width encUnary encUnary
  computableInPolyTime_outStart : ComputableInPolyTime outStart encUnary encUnary
  computableInPolyTime_outLen : ComputableInPolyTime outLen encUnary encUnary
  computableInPolyTime_gates :
    ComputableInPolyTime gates encUnary (encList DualOracleGateCode.enc)
  le_width : ∀ n, n ≤ width n
  out_le_width : ∀ n, outStart n + outLen n ≤ width n
  width_pos : ∀ n, 0 < width n
  wellFormed : ∀ n, ∀ g ∈ gates n, g.WellFormed (width n)

namespace UniformDualOracleCircuit

/-- The family makes no external oracle calls. -/
@[expose] def IsOracleFree (F : UniformDualOracleCircuit) : Prop :=
  ∀ n, DualOracleGateCode.extQueryCount (F.gates n) = 0

/-- The family makes no proof oracle calls. -/
@[expose] def IsProofFree (F : UniformDualOracleCircuit) : Prop :=
  ∀ n, DualOracleGateCode.proofQueryCount (F.gates n) = 0

/-- The family makes at most `q n` proof oracle calls on inputs of length `n`. -/
@[expose] def ProofQueryBound (F : UniformDualOracleCircuit) (q : ℕ → ℕ) : Prop :=
  ∀ n, DualOracleGateCode.proofQueryCount (F.gates n) ≤ q n

/-- The final quantum state of `F` on input `x`, relative to external oracle `O` and proof `y`. -/
@[expose] noncomputable def runState (F : UniformDualOracleCircuit) (O : Set (List Bool))
    (y x : List Bool) : Qubits (F.width x.length) :=
  Circuit.run (DualOracleGateCode.toCircuit (F.width x.length) O y (F.gates x.length))
    (inputState (F.width x.length) x)

/-- Characterization of `runState` as `Circuit.run` on the compiled gate list. -/
theorem runState_eq_run (F : UniformDualOracleCircuit) (O : Set (List Bool)) (y x : List Bool) :
    F.runState O y x =
      Circuit.run (DualOracleGateCode.toCircuit (F.width x.length) O y (F.gates x.length))
        (inputState (F.width x.length) x) := rfl

theorem norm_runState (F : UniformDualOracleCircuit) (O : Set (List Bool)) (y x : List Bool) :
    ‖F.runState O y x‖ = 1 :=
  Circuit.norm_run _ _

/-- The readout map extracting the declared output block `[outStart, outStart + outLen)` from a
basis string. -/
@[expose] def readout (F : UniformDualOracleCircuit) (n : ℕ) (z : Fin (F.width n) → Bool) :
    List Bool :=
  List.ofFn fun i : Fin (F.outLen n) =>
    z ⟨F.outStart n + i.1, by have := F.out_le_width n; omega⟩

/-- Characterization of `readout` as `List.ofFn` over the output register block. -/
theorem readout_eq_ofFn (F : UniformDualOracleCircuit) (n : ℕ) (z : Fin (F.width n) → Bool) :
    F.readout n z = List.ofFn fun i : Fin (F.outLen n) =>
      z ⟨F.outStart n + i.1, by have := F.out_le_width n; omega⟩ := rfl

@[simp] theorem length_readout (F : UniformDualOracleCircuit) (n : ℕ)
    (z : Fin (F.width n) → Bool) : (F.readout n z).length = F.outLen n :=
  List.length_ofFn

/-- Output bitstring distribution on input `x`, external oracle `O`, and proof `y`. -/
@[expose] noncomputable def outputDist (F : UniformDualOracleCircuit) (O : Set (List Bool))
    (y x : List Bool) : PMF (List Bool) :=
  measureOut (F.runState O y x) (F.norm_runState O y x) (F.readout x.length)

/-- Characterization of `outputDist` via `measureOut` on `runState`. -/
theorem outputDist_eq_measureOut (F : UniformDualOracleCircuit) (O : Set (List Bool))
    (y x : List Bool) :
    F.outputDist O y x =
      measureOut (F.runState O y x) (F.norm_runState O y x) (F.readout x.length) := rfl

/-- Output distribution as a finite PMF on `Fin (F.outLen |x|) → Bool`. -/
@[expose] noncomputable def outputVecDist (F : UniformDualOracleCircuit) (O : Set (List Bool))
    (y x : List Bool) : PMF (Fin (F.outLen x.length) → Bool) :=
  measureOut (F.runState O y x) (F.norm_runState O y x)
    (fun z i => z ⟨F.outStart x.length + i.1, by have := F.out_le_width x.length; omega⟩)

theorem outputDist_eq_map_outputVecDist (F : UniformDualOracleCircuit) (O : Set (List Bool))
    (y x : List Bool) : F.outputDist O y x = (F.outputVecDist O y x).map List.ofFn := by
  simp only [outputDist, outputVecDist, measureOut, PMF.map_comp]
  rfl

/-- Every supported output word has length `F.outLen x.length`. -/
theorem length_of_mem_support_outputDist (F : UniformDualOracleCircuit) (O : Set (List Bool))
    (y x : List Bool) {z : List Bool} (hz : z ∈ (F.outputDist O y x).support) :
    z.length = F.outLen x.length := by
  rw [outputDist, measureOut, PMF.mem_support_map_iff] at hz
  obtain ⟨w, _, rfl⟩ := hz
  exact F.length_readout x.length w

/-- Acceptance probability: probability that wire `outStart |x|` measures `1`. -/
@[expose] noncomputable def acceptProb (F : UniformDualOracleCircuit) (O : Set (List Bool))
    (y x : List Bool) : ℝ :=
  measureProb (F.runState O y x) (onesAt (F.width x.length) [F.outStart x.length])

/-- Characterization of `acceptProb` via `measureProb` on the first output wire. -/
theorem acceptProb_eq_measureProb (F : UniformDualOracleCircuit) (O : Set (List Bool))
    (y x : List Bool) :
    F.acceptProb O y x =
      measureProb (F.runState O y x) (onesAt (F.width x.length) [F.outStart x.length]) := rfl

theorem acceptProb_nonneg (F : UniformDualOracleCircuit) (O : Set (List Bool)) (y x : List Bool) :
    0 ≤ F.acceptProb O y x :=
  measureProb_nonneg _ _

theorem acceptProb_le_one (F : UniformDualOracleCircuit) (O : Set (List Bool)) (y x : List Bool) :
    F.acceptProb O y x ≤ 1 := by
  have h := measureProb_le_measureProb_univ (F.runState O y x)
    (onesAt (F.width x.length) [F.outStart x.length])
  rwa [measureProb_univ, F.norm_runState, one_pow] at h

/-- When `IsOracleFree`, `outputDist` and `acceptProb` do not depend on `O`. -/
theorem runState_congr_oracle (F : UniformDualOracleCircuit) (hF : F.IsOracleFree)
    (O₁ O₂ : Set (List Bool)) (y x : List Bool) :
    F.runState O₁ y x = F.runState O₂ y x := by
  unfold runState
  rw [DualOracleGateCode.toCircuit_congr_of_extQueryCount_eq_zero _ O₁ O₂ y (hF x.length)]

/-- When `IsProofFree`, `outputDist` and `acceptProb` do not depend on `y`. -/
theorem runState_congr_proof (F : UniformDualOracleCircuit) (hF : F.IsProofFree)
    (O : Set (List Bool)) (y₁ y₂ x : List Bool) :
    F.runState O y₁ x = F.runState O y₂ x := by
  unfold runState
  rw [DualOracleGateCode.toCircuit_congr_of_proofQueryCount_eq_zero _ O y₁ y₂ (hF x.length)]

/-- Embed an ordinary `UniformCircuitFamily` as an oracle-free, proof-free
`UniformDualOracleCircuit` with `outStart = 0`, `outLen = 1`. -/
def ofCircuitFamily (F : UniformCircuitFamily) : UniformDualOracleCircuit where
  width := F.width
  outStart _ := 0
  outLen _ := 1
  gates n := (F.gates n).map .elem
  computableInPolyTime_width := F.computableInPolyTime_width
  computableInPolyTime_outStart := .const 0
  computableInPolyTime_outLen := .const 1
  computableInPolyTime_gates := by
    have := F.computableInPolyTime_gates
    fun_prop
  le_width := F.le_width
  out_le_width n := by have := F.width_pos n; omega
  width_pos := F.width_pos
  wellFormed n g hg := by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hg
    exact F.wellFormed n c hc

theorem isOracleFree_ofCircuitFamily (F : UniformCircuitFamily) :
    (ofCircuitFamily F).IsOracleFree := fun _ =>
  DualOracleGateCode.extQueryCount_map_elem _

theorem isProofFree_ofCircuitFamily (F : UniformCircuitFamily) :
    (ofCircuitFamily F).IsProofFree := fun _ =>
  DualOracleGateCode.proofQueryCount_map_elem _

theorem acceptProb_ofCircuitFamily (F : UniformCircuitFamily) (O : Set (List Bool))
    (y x : List Bool) : (ofCircuitFamily F).acceptProb O y x = F.acceptProb x := by
  simp [acceptProb, runState, ofCircuitFamily, DualOracleGateCode.toCircuit_map_elem,
    UniformCircuitFamily.acceptProb, Cslib.Quantum.acceptProb, accepting]

/-- Flip the output bit `outStart n` with a final NOT gate. -/
def appendNot (F : UniformDualOracleCircuit) (hpos : ∀ n, 0 < F.outLen n) :
    UniformDualOracleCircuit where
  width := F.width
  outStart := F.outStart
  outLen := F.outLen
  gates n := F.gates n ++ [.elem (false, F.outStart n, [])]
  computableInPolyTime_width := F.computableInPolyTime_width
  computableInPolyTime_outStart := F.computableInPolyTime_outStart
  computableInPolyTime_outLen := F.computableInPolyTime_outLen
  computableInPolyTime_gates := by
    have h1 := F.computableInPolyTime_gates
    have h2 := F.computableInPolyTime_outStart
    fun_prop
  le_width := F.le_width
  out_le_width := F.out_le_width
  width_pos := F.width_pos
  wellFormed n g hg := by
    rcases List.mem_append.mp hg with hg | hg
    · exact F.wellFormed n g hg
    · obtain rfl := List.mem_singleton.mp hg
      have h1 := F.out_le_width n
      have h2 := hpos n
      simp [GateCode.WellFormed]; omega

theorem acceptProb_appendNot (F : UniformDualOracleCircuit) (hpos : ∀ n, 0 < F.outLen n)
    (O : Set (List Bool)) (y x : List Bool) :
    (F.appendNot hpos).acceptProb O y x = 1 - F.acceptProb O y x := by
  have hlt : F.outStart x.length < F.width x.length := by
    have := F.out_le_width x.length; have := hpos x.length; omega
  have hcl : GateCode.IsClassical (F.width x.length) [(false, F.outStart x.length, [])] := by
    intro g hg; obtain rfl := List.mem_singleton.mp hg
    exact ⟨rfl, by simp [GateCode.WellFormed, hlt]⟩
  have hrun : ((F.appendNot hpos).runState O y x : Qubits (F.width x.length)) =
      (Circuit.ofCodes (F.width x.length) [(false, F.outStart x.length, [])]).eval
        (F.runState O y x) := by
    unfold runState appendNot
    dsimp only
    rw [DualOracleGateCode.toCircuit_append, Circuit.run, Circuit.eval_append]
    have hmap : [DualOracleGateCode.elem (false, F.outStart x.length, [])] =
        [(false, F.outStart x.length, [])].map DualOracleGateCode.elem := rfl
    rw [hmap, DualOracleGateCode.toCircuit_map_elem]
    rfl
  change measureProb (ι := Fin (F.width x.length) → Bool) ((F.appendNot hpos).runState O y x)
    (onesAt (F.width x.length) [F.outStart x.length]) = 1 - F.acceptProb O y x
  rw [hrun, Circuit.measureProb_eval_ofCodes hcl]
  have hcompl := measureProb_compl (F.runState O y x)
    (onesAt (F.width x.length) [F.outStart x.length])
  rw [F.norm_runState, one_pow] at hcompl
  have hmem (z : Fin (F.width x.length) → Bool) :
      GateCode.classicalRun [(false, F.outStart x.length, [])] z ∈
        onesAt (F.width x.length) [F.outStart x.length] ↔
      z ∉ onesAt (F.width x.length) [F.outStart x.length] := by
    have hstep : GateCode.classicalStep (false, F.outStart x.length, []) z
        ⟨F.outStart x.length, hlt⟩ = !z ⟨F.outStart x.length, hlt⟩ := by
      rw [← readBit_fin (GateCode.classicalStep _ z), GateCode.readBit_classicalStep, readBit_fin]
      simp [hlt]
    simp only [onesAt, mem_filter, mem_univ, true_and, List.forall_mem_singleton,
      GateCode.classicalRun_cons, GateCode.classicalRun_nil, hstep]
    cases hz : z ⟨F.outStart x.length, hlt⟩ <;> simp [hlt, hz]
  simp_rw [hmem]
  rw [← sum_filter]
  have hfilt : (univ.filter fun z => z ∉ onesAt (F.width x.length) [F.outStart x.length]) =
      (onesAt (F.width x.length) [F.outStart x.length])ᶜ := by
    ext z; simp
  rw [hfilt]
  exact hcompl

/-- Uniform random bitstring sampler: prepares `p n` uniform bits via Hadamard gates after the
input register (oracle-free and proof-free). -/
def ofUniformBits (p : ℕ → ℕ) (hp : ComputableInPolyTime p encUnary encUnary) :
    UniformDualOracleCircuit where
  width n := n + p n + 1
  outStart n := n
  outLen := p
  gates n := (hadamardCodes n (p n)).map .elem
  computableInPolyTime_width := by fun_prop
  computableInPolyTime_outStart := by fun_prop
  computableInPolyTime_outLen := hp
  computableInPolyTime_gates := by
    have hh := computableInPolyTime_hadamardCodes (enc := encUnary) (o := id) (p := p)
      (by fun_prop) hp
    fun_prop
  le_width n := by omega
  out_le_width n := by omega
  width_pos n := by omega
  wellFormed n g hg := by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hg
    exact wellFormed_hadamardCodes (by omega) c hc

theorem isOracleFree_ofUniformBits (p : ℕ → ℕ) (hp : ComputableInPolyTime p encUnary encUnary) :
    (ofUniformBits p hp).IsOracleFree := fun _ =>
  DualOracleGateCode.extQueryCount_map_elem _

theorem isProofFree_ofUniformBits (p : ℕ → ℕ) (hp : ComputableInPolyTime p encUnary encUnary) :
    (ofUniformBits p hp).IsProofFree := fun _ =>
  DualOracleGateCode.proofQueryCount_map_elem _

/-- `ofUniformBits p` outputs the uniform distribution on bitstrings of length `p |x|`. -/
theorem outputDist_ofUniformBits (p : ℕ → ℕ) (hp : ComputableInPolyTime p encUnary encUnary)
    (O : Set (List Bool)) (y x : List Bool) (z : List Bool) :
    (ofUniformBits p hp).outputDist O y x z =
      if z.length = p x.length then ((2 : ENNReal) ^ p x.length)⁻¹ else 0 := by
  classical
  set n := x.length
  set m := p n
  set W := n + m + 1
  have hnm : n + m ≤ W := by omega
  have hstate : (ofUniformBits p hp).runState O y x =
      ∑ r : Fin m → Bool, (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ m •
        ket (glue (blockEmb n hnm) r (inputState W x)) := by
    unfold runState ofUniformBits
    rw [DualOracleGateCode.toCircuit_map_elem, Circuit.run]
    exact eval_hadamardCodes_ket hnm (inputState W x) fun i => by
      simp [inputState, blockEmb_apply_val,
        List.getElem?_eq_none (show x.length ≤ i.1 + n by omega)]
  have hread (r : Fin m → Bool) :
      (ofUniformBits p hp).readout n (glue (blockEmb n hnm) r (inputState W x)) = List.ofFn r := by
    apply List.ext_getElem (by simp [ofUniformBits, m])
    intro i hi₁ hi₂
    simp only [readout, ofUniformBits, List.getElem_ofFn]
    have hi : i < m := by simpa using hi₂
    have heq : (⟨n + i, by omega⟩ : Fin W) = blockEmb n hnm ⟨i, hi⟩ := by
      ext; simp [blockEmb_apply_val]; omega
    rw [heq, glue_apply_emb]
  rw [outputDist, measureOut_eq_ofReal_measureProb]
  by_cases hlen : z.length = m
  · rw [ite_eq_left hlen]
    let r₀ : Fin m → Bool := fun i => z[i.1]'(by omega)
    have hr₀ : List.ofFn r₀ = z := List.ext_getElem (by simp [hlen]) fun i _ _ => by simp [r₀]
    have hprob : measureProb (ι := Fin W → Bool) ((ofUniformBits p hp).runState O y x)
        {w : Fin W → Bool | (ofUniformBits p hp).readout n w = z} = (2 ^ m : ℝ)⁻¹ := by
      have hstate' : ((ofUniformBits p hp).runState O y x : Qubits W) =
          ∑ r : Fin m → Bool, (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ m •
            ket (glue (blockEmb n hnm) r (inputState W x)) := hstate
      rw [hstate']
      simp only [measureProb]
      have hamp (w : Fin W → Bool) :
          (∑ r : Fin m → Bool, (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ m •
            ket (glue (blockEmb n hnm) r (inputState W x))).ofLp w =
          if AgreeOff (blockEmb n hnm) w (inputState W x) then
            (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ m else 0 := by
        simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
          ket_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
        by_cases ha : AgreeOff (blockEmb n hnm) w (inputState W x)
        · rw [ite_eq_left ha, sum_eq_single (w ∘ blockEmb n hnm)]
          · rw [glue_comp_of_agreeOff ha, ite_eq_left rfl]
          · intro r _ hr
            rw [ite_eq_right (show w ≠ glue (blockEmb n hnm) r (inputState W x) from
              fun h => hr (by rw [h, glue_comp]))]
          · exact fun h => absurd (mem_univ _) h
        · rw [ite_eq_right ha]
          refine sum_eq_zero fun r _ => ?_
          rw [ite_eq_right (show w ≠ glue (blockEmb n hnm) r (inputState W x) from
            fun h => ha (h ▸ agreeOff_glue _ _ _))]
      have hsing : ∑ w ∈ univ.filter (fun w : Fin W → Bool =>
            (ofUniformBits p hp).readout n w = z),
          ‖(∑ r : Fin m → Bool, (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ m •
            ket (glue (blockEmb n hnm) r (inputState W x))).ofLp w‖ ^ 2 =
          ‖(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ m‖ ^ 2 := by
        rw [sum_eq_single (glue (blockEmb n hnm) r₀ (inputState W x))]
        · rw [hamp, ite_eq_left (agreeOff_glue _ _ _)]
        · intro w hw hne
          rw [hamp]
          by_cases ha : AgreeOff (blockEmb n hnm) w (inputState W x)
          · exfalso; apply hne
            rw [← glue_comp_of_agreeOff ha]
            congr 1
            have hwz : (ofUniformBits p hp).readout n w = z := (mem_filter.mp hw).2
            funext i
            have hi := congrArg (fun l => l[i.1]?) hwz
            simp only [readout, ofUniformBits, List.getElem?_ofFn,
              List.getElem?_eq_getElem (show i.1 < z.length by omega)] at hi
            rw [dite_eq_left (show i.1 < p n from i.2)] at hi
            have heq : blockEmb n hnm i = ⟨n + i.1, by omega⟩ := by
              ext; simp [blockEmb_apply_val]; omega
            rw [Function.comp_apply, heq]
            exact Option.some.inj hi
          · simp [ha]
        · intro hnot
          exfalso; apply hnot
          exact mem_filter.mpr ⟨mem_univ _, (hread r₀).trans hr₀⟩
      rw [hsing, norm_pow, ← pow_mul, mul_comm, pow_mul, Complex.norm_real, Real.norm_eq_abs,
        sq_abs, inv_pow, Real.sq_sqrt (by norm_num), ← inv_pow]
    have hmp : measureProb ((ofUniformBits p hp).runState O y x)
        {w | (ofUniformBits p hp).readout x.length w = z} =
        measureProb (ι := Fin W → Bool) ((ofUniformBits p hp).runState O y x)
          {w : Fin W → Bool | (ofUniformBits p hp).readout n w = z} := by
      have hfilt (s : Finset (Fin W → Bool)) {p q : (Fin W → Bool) → Prop}
          {d1 : DecidablePred p} {d2 : DecidablePred q} (h : ∀ a, p a ↔ q a) :
          @Finset.filter _ p d1 s = @Finset.filter _ q d2 s := by
        ext a
        simp only [@Finset.mem_filter _ p d1 s a, @Finset.mem_filter _ q d2 s a, h a]
      dsimp only [measureProb]
      exact sum_congr (hfilt _ fun _ => Iff.rfl) fun _ _ => rfl
    rw [hmp, hprob, ENNReal.ofReal_inv_of_pos (by positivity)]
    norm_cast
  · rw [ite_eq_right hlen]
    have hemp : (univ.filter fun w : Fin ((ofUniformBits p hp).width x.length) → Bool =>
        (ofUniformBits p hp).readout x.length w = z) = ∅ := by
      ext w
      simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
      intro h
      exact hlen (h ▸ (ofUniformBits p hp).length_readout x.length w)
    rw [show measureProb ((ofUniformBits p hp).runState O y x)
        {w | (ofUniformBits p hp).readout x.length w = z} = 0 by
      simp only [measureProb, hemp, sum_empty], ENNReal.ofReal_zero]

/-- Exact reversible compilation of a polynomial-time Boolean function `f : List Bool → Bool` as an
oracle-free, proof-free `UniformDualOracleCircuit` with `outStart = 0`, `outLen = 1`. -/
theorem exists_ofPolyTimeBool {f : List Bool → Bool}
    (hf : ComputableInPolyTime f encBits encBool) :
    ∃ F : UniformDualOracleCircuit, F.IsOracleFree ∧ F.IsProofFree ∧
      (∀ n, F.outStart n = 0 ∧ F.outLen n = 1) ∧
      ∀ O y x, F.acceptProb O y x = if f x then 1 else 0 := by
  obtain ⟨U, hU⟩ := exists_uniformCircuitFamily hf
  refine ⟨ofCircuitFamily U, isOracleFree_ofCircuitFamily U, isProofFree_ofCircuitFamily U,
    fun _ => ⟨rfl, rfl⟩, fun O y x => ?_⟩
  rw [acceptProb_ofCircuitFamily]
  simpa [encBits] using hU x

/-! ### Parallel Repetition of `UniformDualOracleCircuit` -/

/-- Run `k n` independent copies of `F` in parallel on disjoint blocks and concatenate their
`k n` output strings of length `F.outLen n` into a contiguous output block. -/
def parallel (F : UniformDualOracleCircuit) (k : ℕ → ℕ)
    (hk : ComputableInPolyTime k encUnary encUnary) : UniformDualOracleCircuit where
  width n := n + k n * F.width n + k n * F.outLen n + 1
  outStart n := n + k n * F.width n
  outLen n := k n * F.outLen n
  gates n :=
    let w := F.width n
    let r := F.outLen n
    let outB := n + k n * w
    let copies := (List.range (k n)).flatMap fun j =>
      (copyBlockCodes 0 (n + j * w) n).map .elem
    let runs := (List.range (k n)).flatMap fun j =>
      (F.gates n).map (DualOracleGateCode.shift (n + j * w))
    let readOuts := (List.range (k n)).flatMap fun j =>
      (copyBlockCodes (n + j * w + F.outStart n) (outB + j * r) r).map .elem
    copies ++ runs ++ readOuts
  computableInPolyTime_width := by
    have h1 := F.computableInPolyTime_width
    have h2 := F.computableInPolyTime_outLen
    fun_prop
  computableInPolyTime_outStart := by
    have h1 := F.computableInPolyTime_width
    fun_prop
  computableInPolyTime_outLen := by
    have h2 := F.computableInPolyTime_outLen
    fun_prop
  computableInPolyTime_gates := by
    have hw := F.computableInPolyTime_width
    have hos := F.computableInPolyTime_outStart
    have hol := F.computableInPolyTime_outLen
    have hg := F.computableInPolyTime_gates
    fun_prop
  le_width n := by omega
  out_le_width n := by omega
  width_pos n := by omega
  wellFormed n g hg := by
    have hnw := F.le_width n
    have how := F.out_le_width n
    have hblock (j : ℕ) (hj : j < k n) : n + j * F.width n + F.width n ≤ n + k n * F.width n := by
      have : (j + 1) * F.width n ≤ k n * F.width n := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, Nat.one_mul] at this; omega
    have houtb (j : ℕ) (hj : j < k n) : j * F.outLen n + F.outLen n ≤ k n * F.outLen n := by
      have : (j + 1) * F.outLen n ≤ k n * F.outLen n := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, Nat.one_mul] at this; omega
    rcases List.mem_append.mp hg with hg | hg
    · rcases List.mem_append.mp hg with hg | hg
      · obtain ⟨j, hj, hg⟩ := List.mem_flatMap.mp hg
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hg
        have hj' := List.mem_range.mp hj
        have hbl := hblock j hj'
        exact (isClassical_copyBlockCodes (W := n + k n * F.width n + k n * F.outLen n + 1)
          (Or.inl (by omega)) (by omega) (by omega) c hc).2
      · obtain ⟨j, hj, hg⟩ := List.mem_flatMap.mp hg
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hg
        have hj' := List.mem_range.mp hj
        have hbl := hblock j hj'
        exact (F.wellFormed n c hc).shift (by omega)
    · obtain ⟨j, hj, hg⟩ := List.mem_flatMap.mp hg
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hg
      have hj' := List.mem_range.mp hj
      have hbl := hblock j hj'
      have hob := houtb j hj'
      exact (isClassical_copyBlockCodes (W := n + k n * F.width n + k n * F.outLen n + 1)
        (Or.inl (by omega)) (by omega) (by omega) c hc).2

theorem isOracleFree_parallel (F : UniformDualOracleCircuit) (hF : F.IsOracleFree)
    (k : ℕ → ℕ) (hk : ComputableInPolyTime k encUnary encUnary) :
    (F.parallel k hk).IsOracleFree := by
  intro n
  simp only [parallel, DualOracleGateCode.extQueryCount_append]
  have h1 : DualOracleGateCode.extQueryCount ((List.range (k n)).flatMap fun j =>
      (copyBlockCodes 0 (n + j * F.width n) n).map DualOracleGateCode.elem) = 0 := by
    rw [DualOracleGateCode.extQueryCount_eq_countP, List.countP_eq_zero]
    intro g hg; obtain ⟨_, _, hg⟩ := List.mem_flatMap.mp hg
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hg; simp
  have h2 : DualOracleGateCode.extQueryCount ((List.range (k n)).flatMap fun j =>
      (F.gates n).map (DualOracleGateCode.shift (n + j * F.width n))) = 0 := by
    rw [DualOracleGateCode.extQueryCount_eq_countP, List.countP_eq_zero]
    intro g hg; obtain ⟨_, _, hg⟩ := List.mem_flatMap.mp hg
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hg
    have hc0 := List.countP_eq_zero.mp (hF n) c hc
    cases c <;> simp at hc0 ⊢
  have h3 : DualOracleGateCode.extQueryCount ((List.range (k n)).flatMap fun j =>
      (copyBlockCodes (n + j * F.width n + F.outStart n)
        (n + k n * F.width n + j * F.outLen n) (F.outLen n)).map DualOracleGateCode.elem) = 0 := by
    rw [DualOracleGateCode.extQueryCount_eq_countP, List.countP_eq_zero]
    intro g hg; obtain ⟨_, _, hg⟩ := List.mem_flatMap.mp hg
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hg; simp
  omega

theorem isProofFree_parallel (F : UniformDualOracleCircuit) (hF : F.IsProofFree)
    (k : ℕ → ℕ) (hk : ComputableInPolyTime k encUnary encUnary) :
    (F.parallel k hk).IsProofFree := by
  intro n
  simp only [parallel, DualOracleGateCode.proofQueryCount_append]
  have h1 : DualOracleGateCode.proofQueryCount ((List.range (k n)).flatMap fun j =>
      (copyBlockCodes 0 (n + j * F.width n) n).map DualOracleGateCode.elem) = 0 := by
    rw [DualOracleGateCode.proofQueryCount_eq_countP, List.countP_eq_zero]
    intro g hg; obtain ⟨_, _, hg⟩ := List.mem_flatMap.mp hg
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hg; simp
  have h2 : DualOracleGateCode.proofQueryCount ((List.range (k n)).flatMap fun j =>
      (F.gates n).map (DualOracleGateCode.shift (n + j * F.width n))) = 0 := by
    rw [DualOracleGateCode.proofQueryCount_eq_countP, List.countP_eq_zero]
    intro g hg; obtain ⟨_, _, hg⟩ := List.mem_flatMap.mp hg
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hg
    have hc0 := List.countP_eq_zero.mp (hF n) c hc
    cases c <;> simp at hc0 ⊢
  have h3 : DualOracleGateCode.proofQueryCount ((List.range (k n)).flatMap fun j =>
      (copyBlockCodes (n + j * F.width n + F.outStart n)
        (n + k n * F.width n + j * F.outLen n) (F.outLen n)).map DualOracleGateCode.elem) = 0 := by
    rw [DualOracleGateCode.proofQueryCount_eq_countP, List.countP_eq_zero]
    intro g hg; obtain ⟨_, _, hg⟩ := List.mem_flatMap.mp hg
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hg; simp
  omega

/-- Helper: grouping a product sum over `Fin K → α` by an output readout map `φ : α → β`. -/
private theorem sum_prod_fiber {α β : Type*} [Fintype α] [DecidableEq β] {K : ℕ}
    (φ : α → β) (f : α → ℝ) (zs : Fin K → β) :
    (∑ u : Fin K → α with (fun j => φ (u j)) = zs, ∏ j, f (u j)) =
      ∏ j : Fin K, ∑ a ∈ univ.filter (fun a => φ a = zs j), f a := by
  rw [prod_univ_sum]
  have hset : Fintype.piFinset (fun j : Fin K => univ.filter fun a => φ a = zs j) =
      univ.filter fun u : Fin K → α => (fun j => φ (u j)) = zs := by
    ext u
    simp [Fintype.mem_piFinset, funext_iff]
  rw [hset]

/-- **Exact product distribution of `parallel`**: the output of `F.parallel k hk` is the
concatenation of `k |x|` independent samples from `F.outputVecDist O y x`. -/
theorem outputDist_parallel (F : UniformDualOracleCircuit) (k : ℕ → ℕ)
    (hk : ComputableInPolyTime k encUnary encUnary) (O : Set (List Bool)) (y x : List Bool) :
    (F.parallel k hk).outputDist O y x =
      (Cslib.Probability.PMF.pi fun _ : Fin (k x.length) => F.outputVecDist O y x).map
        (fun zs => (List.finRange (k x.length)).flatMap fun j => List.ofFn (zs j)) := by
  classical
  set n := x.length
  set K := k n
  set w := F.width n
  set r := F.outLen n
  set outB := n + K * w
  set N := outB + K * r + 1
  have hnw : n ≤ w := F.le_width n
  have how : F.outStart n + r ≤ w := F.out_le_width n
  have hbl' (j : ℕ) (hj : j < K) : n + j * w + w ≤ outB := by
    have : (j + 1) * w ≤ K * w := Nat.mul_le_mul_right _ hj
    rw [Nat.add_mul, Nat.one_mul] at this; omega
  have hob' (j : ℕ) (hj : j < K) : j * r + r ≤ K * r := by
    have : (j + 1) * r ≤ K * r := Nat.mul_le_mul_right _ hj
    rw [Nat.add_mul, Nat.one_mul] at this; omega
  have hbl (j : Fin K) : n + j.1 * w + w ≤ outB := hbl' j.1 j.2
  have hob (j : Fin K) : j.1 * r + r ≤ K * r := hob' j.1 j.2
  -- Disjointness & embeddings of the K working blocks
  let blk (j : Fin K) : Fin w ↪ Fin N := blockEmb (n + j.1 * w) (by have := hbl j; omega)
  let blks : Fin K × Fin w ↪ Fin N :=
    ⟨fun p => blk p.1 p.2, fun p q hpq => by
      have hval : p.2.1 + (n + p.1.1 * w) = q.2.1 + (n + q.1.1 * w) := congrArg Fin.val hpq
      have hdiv := Nat.eq_of_add_mul_eq p.2.2 q.2.2 (show p.2.1 + p.1.1 * w = q.2.1 + q.1.1 * w by
        omega)
      exact Prod.ext (Fin.ext hdiv.2) (Fin.ext hdiv.1)⟩
  have hpair_blk : ((List.finRange K).map blk).Pairwise (fun e e' => ∀ i i', e i ≠ e' i') := by
    rw [List.pairwise_map]
    refine (List.nodup_finRange K).imp fun {j j'} hne i i' h => hne ?_
    exact congrArg Prod.fst (blks.injective (show blks (j, i) = blks (j', i') from h))
  -- Stage 1: input copy
  let copyGs : List GateCode := (List.range K).flatMap fun j => copyBlockCodes 0 (n + j * w) n
  have hcopy_cl : GateCode.IsClassical N copyGs :=
    GateCode.IsClassical.flatMap fun j hj =>
      isClassical_copyBlockCodes (Or.inl (by omega)) (by omega)
        (by have := hbl' j (List.mem_range.mp hj); omega)
  have hcopy_read : ∀ p, readBit (GateCode.classicalRun copyGs (inputState N x)) p =
      if ∃ j < K, n + j * w ≤ p ∧ p < n + j * w + n then x.getD ((p - n) % w) false
      else readBit (inputState N x) p := by
    intro p
    have hread : ∀ g ∈ copyGs, ∀ g' ∈ copyGs, g.2.1 ∉ g'.2.2 := by
      intro g hg g' hg'
      obtain ⟨j, hj, hg⟩ := List.mem_flatMap.mp hg
      obtain ⟨j', hj', hg'⟩ := List.mem_flatMap.mp hg'
      obtain ⟨i, hi, rfl⟩ := mem_copyBlockCodes.mp hg
      obtain ⟨i', hi', rfl⟩ := mem_copyBlockCodes.mp hg'
      simp; omega
    rw [GateCode.readBit_classicalRun_of_forall_notMem hcopy_cl hread]
    dsimp only [copyGs]
    rw [List.foldl_flatMap]
    have hinner (b : Bool) (j : ℕ) :
        (copyBlockCodes 0 (n + j * w) n).foldl
          (fun b g => b ^^ (decide (p = g.target) && g.controls.all (readBit (inputState N x)))) b =
        (b ^^ (decide (n + j * w ≤ p ∧ p < n + j * w + n) && x.getD (p - (n + j * w)) false)) := by
      rw [copyBlockCodes_eq, List.foldl_map]
      by_cases hp : n + j * w ≤ p ∧ p < n + j * w + n
      · rw [GateCode.foldl_xor_range n (p - (n + j * w)) _ _ fun i hi hne => by
          simp [show p ≠ n + j * w + i by omega]]
        have hpeq : decide (p = n + j * w + (p - (n + j * w))) = true := decide_eq_true (by omega)
        simp only [hp, and_self, decide_true, Bool.true_and, show p - (n + j * w) < n by omega,
          GateCode.target_mk, GateCode.controls_mk, hpeq, List.all_cons, List.all_nil,
          Bool.and_true, Nat.zero_add, readBit_inputState (show x.length ≤ N by omega)]
      · rw [GateCode.foldl_xor_range n n _ _ fun i hi _ => by
          simp [show p ≠ n + j * w + i by omega]]
        simp [hp]
    simp only [hinner]
    by_cases hp : ∃ j < K, n + j * w ≤ p ∧ p < n + j * w + n
    · obtain ⟨j₀, hj₀, hlo, hhi⟩ := hp
      rw [ite_eq_left ⟨j₀, hj₀, hlo, hhi⟩, GateCode.foldl_xor_range K j₀ _ _ fun j hj hne => ?_]
      · have h0 : readBit (inputState N x) p = false :=
          readBit_inputState_of_le (show x.length ≤ p by omega)
        have hmod : (p - n) % w = p - (n + j₀ * w) := by
          have : p - n = (p - (n + j₀ * w)) + j₀ * w := by omega
          rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        simp [hj₀, hlo, hhi, h0, hmod]
      · simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, not_and]
        left
        intro h1 h2
        have hw0 : 0 < w := F.width_pos n
        have : (p - n) / w = j₀ := by
          have : p - n = (p - (n + j₀ * w)) + j₀ * w := by omega
          rw [this, Nat.add_mul_div_right _ _ hw0, Nat.div_eq_of_lt (by omega), Nat.zero_add]
        have : (p - n) / w = j := by
          have : p - n = (p - (n + j * w)) + j * w := by omega
          rw [this, Nat.add_mul_div_right _ _ hw0, Nat.div_eq_of_lt (by omega), Nat.zero_add]
        omega
    · rw [ite_eq_right hp, GateCode.foldl_xor_range K K _ _ fun j hj _ => by
        simp [show ¬ (n + j * w ≤ p ∧ p < n + j * w + n) from fun h => hp ⟨j, hj, h⟩]]
      simp
  set X := GateCode.classicalRun copyGs (inputState N x)
  have hX_blk (j : Fin K) : X ∘ blk j = inputState w x := by
    funext i
    rw [Function.comp_apply, ← readBit_fin X, show (blk j i : ℕ) = i.1 + (n + j.1 * w) from rfl,
      hcopy_read]
    by_cases hin : i.1 < n
    · rw [ite_eq_left ⟨j.1, j.2, by omega, by omega⟩]
      have hmod : (i.1 + (n + j.1 * w) - n) % w = i.1 := by
        have : i.1 + (n + j.1 * w) - n = i.1 + j.1 * w := by omega
        rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.2]
      rw [hmod]; rfl
    · rw [ite_eq_right (by
        rintro ⟨j', hj', h1, h2⟩
        have hw0 : 0 < w := F.width_pos n
        have hdiv1 : (i.1 + (n + j.1 * w) - n) / w = j.1 := by
          have : i.1 + (n + j.1 * w) - n = i.1 + j.1 * w := by omega
          rw [this, Nat.add_mul_div_right _ _ hw0, Nat.div_eq_of_lt i.2, Nat.zero_add]
        have hdiv2 : (i.1 + (n + j.1 * w) - n) / w = j' := by
          have : i.1 + (n + j.1 * w) - n = (i.1 + (n + j.1 * w) - (n + j' * w)) + j' * w := by omega
          rw [this, Nat.add_mul_div_right _ _ hw0, Nat.div_eq_of_lt (by omega), Nat.zero_add]
        have hjj : j.1 = j' := by omega
        subst hjj; omega), readBit_inputState_of_le (show x.length ≤ i.1 + (n + j.1 * w) by omega)]
      symm
      exact List.getD_eq_default _ _ (show x.length ≤ i.1 by omega)
  have hX_out_zero (p : ℕ) (hp : outB ≤ p) : readBit X p = false := by
    rw [hcopy_read, ite_eq_right, readBit_inputState_of_le (show x.length ≤ p by omega)]
    rintro ⟨j, hj, _, h2⟩
    have := hbl' j hj; omega
  -- Stage 3: readout copy
  let outGs : List GateCode := (List.range K).flatMap fun j =>
    copyBlockCodes (n + j * w + F.outStart n) (outB + j * r) r
  have hout_cl : GateCode.IsClassical N outGs :=
    GateCode.IsClassical.flatMap fun j hj =>
      isClassical_copyBlockCodes (Or.inl (by have := hbl' j (List.mem_range.mp hj); omega))
        (by have := hbl' j (List.mem_range.mp hj); omega)
        (by have := hob' j (List.mem_range.mp hj); omega)
  have hout_read (Y : Fin N → Bool) (hY : ∀ p, outB ≤ p → readBit Y p = false) :
      (F.parallel k hk).readout n (GateCode.classicalRun outGs Y) =
        (List.finRange K).flatMap fun j => F.readout n (Y ∘ blk j) := by
    have hread : ∀ g ∈ outGs, ∀ g' ∈ outGs, g.2.1 ∉ g'.2.2 := by
      intro g hg g' hg'
      obtain ⟨j, hj, hg⟩ := List.mem_flatMap.mp hg
      obtain ⟨j', hj', hg'⟩ := List.mem_flatMap.mp hg'
      obtain ⟨i, hi, rfl⟩ := mem_copyBlockCodes.mp hg
      obtain ⟨i', hi', rfl⟩ := mem_copyBlockCodes.mp hg'
      have := hbl' j' (List.mem_range.mp hj')
      simp; omega
    have hbit (j : Fin K) (i : Fin r) :
        readBit (GateCode.classicalRun outGs Y) (outB + j.1 * r + i.1) =
          readBit Y (n + j.1 * w + F.outStart n + i.1) := by
      rw [GateCode.readBit_classicalRun_of_forall_notMem hout_cl hread]
      dsimp only [outGs]
      rw [List.foldl_flatMap]
      have hinner (b : Bool) (j' : ℕ) :
          (copyBlockCodes (n + j' * w + F.outStart n) (outB + j' * r) r).foldl
            (fun b g => b ^^ (decide (outB + j.1 * r + i.1 = g.target) &&
              g.controls.all (readBit Y))) b =
          (b ^^ (decide (j' = j.1) && readBit Y (n + j.1 * w + F.outStart n + i.1))) := by
        rw [copyBlockCodes_eq, List.foldl_map]
        by_cases hjj : j' = j.1
        · subst hjj
          rw [GateCode.foldl_xor_range r i.1 _ _ fun i' hi' hne => by
            simp [GateCode.target_mk, hne.symm]]
          simp [GateCode.target_mk, GateCode.controls_mk, i.2]
        · rw [GateCode.foldl_xor_range r r _ _ fun i' hi' _ => ?_]
          · simp [hjj]
          · simp only [GateCode.target_mk, Bool.and_eq_false_iff, decide_eq_false_iff_not]
            left
            intro heq
            have := Nat.eq_of_add_mul_eq i.2 hi' (show i.1 + j.1 * r = i' + j' * r by omega)
            exact hjj this.2.symm
      rw [hY (outB + j.1 * r + i.1) (by omega)]
      simp only [hinner]
      rw [GateCode.foldl_xor_range K j.1 _ _ fun j' _ hne => by simp [hne]]
      simp [j.2]
    have hlen_rhs :
        ((List.finRange K).flatMap fun j => F.readout n (Y ∘ blk j)).length = K * r := by
      simp [List.length_flatMap, r]
    apply List.ext_getElem (by simp [parallel, hlen_rhs, K, r])
    intro idx h1 h2
    have hidx : idx < K * r := by simpa [parallel, K, r] using h1
    have hr0 : 0 < r := by
      by_contra hr0; simp [show r = 0 by omega] at hidx
    set j0 := idx / r
    set i0 := idx % r
    have hj0 : j0 < K := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
    have hi0 : i0 < r := Nat.mod_lt idx hr0
    have hdecomp : idx = j0 * r + i0 := by
      have hdm := (Nat.div_add_mod idx r).symm
      rw [mul_comm] at hdm
      exact hdm
    have hlhs : ((F.parallel k hk).readout n (GateCode.classicalRun outGs Y))[idx]'h1 =
        readBit Y (n + j0 * w + F.outStart n + i0) := by
      simp only [readout, parallel, List.getElem_ofFn]
      rw [← readBit_fin (GateCode.classicalRun outGs Y)]
      simpa [outB, K, w, hdecomp, Nat.add_assoc] using hbit ⟨j0, hj0⟩ ⟨i0, hi0⟩
    rw [hlhs]
    -- Compute RHS element at `j0 * r + i0`
    have hrhs_aux : ∀ (l : List (Fin K)) (a b : ℕ) (ha : a < l.length) (hb : b < r),
        (l.flatMap fun j => F.readout n (Y ∘ blk j))[a * r + b]'(by
          simp only [List.length_flatMap, length_readout, List.map_const', List.sum_replicate,
            smul_eq_mul]
          have : (a + 1) * r ≤ l.length * r := Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, Nat.one_mul] at this
          dsimp only [r] at this hb ⊢; omega) =
        (F.readout n (Y ∘ blk (l[a]'ha)))[b]'(by simpa [r] using hb) := by
      intro l
      induction l with
      | nil => intro a _ ha; simp at ha
      | cons j l ih =>
        intro a b ha hb
        cases a with
        | zero =>
          simp only [List.flatMap_cons, Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
          rw [List.getElem_append_left (by simpa [r] using hb)]
        | succ a' =>
          simp only [List.flatMap_cons]
          have hge : (F.readout n (Y ∘ blk j)).length ≤ (a' + 1) * r + b := by
            simp only [length_readout, Nat.add_mul, Nat.one_mul]; dsimp only [r]; omega
          rw [List.getElem_append_right hge]
          have hsub : (a' + 1) * r + b - (F.readout n (Y ∘ blk j)).length = a' * r + b := by
            simp only [length_readout, Nat.add_mul, Nat.one_mul]; dsimp only [r]; omega
          have hstep := ih a' b (by simpa using ha) hb
          simp only [List.getElem_cons_succ]
          refine Eq.trans ?_ hstep
          congr 1
    have hrhs := hrhs_aux (List.finRange K) j0 i0 (by simpa using hj0) hi0
    have h2' : j0 * r + i0 < ((List.finRange K).flatMap fun j => F.readout n (Y ∘ blk j)).length :=
      hdecomp ▸ h2
    have hidx_eq : ((List.finRange K).flatMap fun j => F.readout n (Y ∘ blk j))[idx]'h2 =
        ((List.finRange K).flatMap fun j => F.readout n (Y ∘ blk j))[j0 * r + i0]'h2' := by
      congr 1
    rw [hidx_eq, hrhs]
    simp only [readout, List.getElem_ofFn, List.getElem_finRange, Function.comp_apply]
    rw [← readBit_fin Y]
    congr 1
    simp only [blk, blockEmb_apply_val, Fin.val_cast]
    omega
  -- Combine the 3 stages via `matrix_flatMap_mapWires`
  set C := DualOracleGateCode.toCircuit w O y (F.gates n)
  set a : (Fin w → Bool) → ℂ := fun z => (Circuit.run C (inputState w x)).ofLp z
  have hcopy_toC : DualOracleGateCode.toCircuit N O y
      ((List.range K).flatMap fun j => (copyBlockCodes 0 (n + j * w) n).map .elem) =
      Circuit.ofCodes N copyGs := by
    rw [← DualOracleGateCode.toCircuit_map_elem N O y copyGs, List.map_flatMap]
  have hout_toC : DualOracleGateCode.toCircuit N O y
      ((List.range K).flatMap fun j =>
        (copyBlockCodes (n + j * w + F.outStart n) (outB + j * r) r).map .elem) =
      Circuit.ofCodes N outGs := by
    rw [← DualOracleGateCode.toCircuit_map_elem N O y outGs, List.map_flatMap]
  have hruns_eval : (DualOracleGateCode.toCircuit N O y
      ((List.range K).flatMap fun j => (F.gates n).map (DualOracleGateCode.shift (n + j * w)))).eval
      = Circuit.eval (((List.finRange K).map blk).flatMap (Circuit.mapWires · C)) := by
    simp only [Circuit.eval]
    congr 1
    rw [← List.map_coe_finRange_eq_range, List.flatMap_map]
    have hmat := DualOracleGateCode.matrix_toCircuit_flatMap_shift (N := N) O y (F.wellFormed n)
      (List.finRange K) (fun j : Fin K => n + j.1 * w) (fun j _ => by have := hbl j; omega)
    rw [hmat]
    congr 1
    rw [List.flatMap_map]
    have hattach (l : List (Fin K)) :
        l.attach.flatMap
          (fun j => C.mapWires (blockEmb (n + j.1.1 * w) (by have := hbl j.1; omega))) =
        l.flatMap (fun j => C.mapWires (blk j)) := by
      induction l with
      | nil => rfl
      | cons hd tl ih =>
        rw [List.attach_cons, List.flatMap_cons, List.flatMap_cons, List.flatMap_map]
        exact congrArg (_ ++ ·) ih
    exact hattach (List.finRange K)
  have hamp (Y : Fin N → Bool) :
      (Circuit.eval (((List.finRange K).map blk).flatMap (Circuit.mapWires · C)) (ket X)).ofLp Y =
        if AgreeOff blks Y X then ∏ j : Fin K, a (Y ∘ blk j) else 0 := by
    rw [Circuit.eval_ket_apply, Circuit.matrix_flatMap_mapWires C _ hpair_blk]
    have hcond : (∀ p, (∀ e ∈ (List.finRange K).map blk, ∀ i, e i ≠ p) → Y p = X p) ↔
        AgreeOff blks Y X := by
      simp only [List.mem_map, List.mem_finRange, true_and, forall_exists_index,
        forall_apply_eq_imp_iff, AgreeOff, Prod.forall]
      rfl
    rw [if_congr hcond rfl rfl, List.map_map, ← Fin.prod_univ_def]
    refine if_congr Iff.rfl (prod_congr rfl fun j _ => ?_) rfl
    simp only [Function.comp_apply, hX_blk, a, Circuit.run, Circuit.eval_ket_apply]
  -- Evaluate PMF on any target string `word`
  refine PMF.ext fun word => ?_
  rw [outputDist, measureOut_eq_ofReal_measureProb, PMF.map_apply, tsum_fintype]
  have hrun_par : ((F.parallel k hk).runState O y x : Qubits N) =
      Circuit.eval (Circuit.ofCodes N outGs)
        (Circuit.eval (((List.finRange K).map blk).flatMap (Circuit.mapWires · C)) (ket X)) := by
    unfold runState parallel
    rw [DualOracleGateCode.toCircuit_append, DualOracleGateCode.toCircuit_append, hcopy_toC,
      hout_toC, Circuit.run, Circuit.eval_append, Circuit.eval_append, hruns_eval,
      Circuit.eval_ofCodes_ket hcopy_cl]
  let S_word : Finset (Fin N → Bool) :=
    univ.filter fun w' : Fin N → Bool => (F.parallel k hk).readout n w' = word
  have hmp : measureProb ((F.parallel k hk).runState O y x)
      {a | (F.parallel k hk).readout x.length a = word} =
      measureProb (ι := Fin N → Bool) ((F.parallel k hk).runState O y x) S_word := by
    dsimp only [measureProb]
    refine sum_congr ?_ fun _ _ => rfl
    have hfilt (s : Finset (Fin N → Bool)) {p q : (Fin N → Bool) → Prop}
        {d1 : DecidablePred p} {d2 : DecidablePred q} (h : ∀ a, p a ↔ q a) :
        @Finset.filter _ p d1 s = @Finset.filter _ q d2 s := by
      ext a
      simp only [@Finset.mem_filter _ p d1 s a, @Finset.mem_filter _ q d2 s a, h a]
    exact hfilt _ fun _ => Iff.rfl
  rw [hmp, hrun_par, Circuit.measureProb_eval_ofCodes hout_cl]
  have hnorm (Y : Fin N → Bool) :
      ‖(if AgreeOff blks Y X then ∏ j : Fin K, a (Y ∘ blk j) else 0)‖ ^ 2 =
      if AgreeOff blks Y X then ∏ j : Fin K, ‖a (Y ∘ blk j)‖ ^ 2 else 0 := by
    split_ifs <;> simp [norm_prod, ← prod_pow]
  simp_rw [hamp, hnorm]
  have hsum_lhs : (∑ Y : Fin N → Bool,
      if GateCode.classicalRun outGs Y ∈ S_word then
        if AgreeOff blks Y X then ∏ j : Fin K, ‖a (Y ∘ blk j)‖ ^ 2 else 0
      else 0) =
      ∑ u : Fin K → Fin w → Bool,
        if (List.finRange K).flatMap (fun j => F.readout n (u j)) = word then
          ∏ j : Fin K, ‖a (u j)‖ ^ 2 else 0 := by
    refine Eq.trans ?_ (Fintype.sum_equiv (Equiv.curry (Fin K) (Fin w) Bool) _ _ fun _ => rfl)
    refine Eq.trans (sum_congr rfl fun Y _ => ?_) (sum_agreeOff_comp blks X _)
    by_cases hY : AgreeOff blks Y X
    · have hY_out (p : ℕ) (hp : outB ≤ p) : readBit Y p = false := by
        rw [← hX_out_zero p hp]
        by_cases hpN : p < N
        · rw [readBit_of_lt _ hpN, readBit_of_lt _ hpN]
          refine hY _ fun q hq => ?_
          have hv : q.2.1 + (n + q.1.1 * w) = p := congrArg Fin.val hq
          have := hbl q.1; omega
        · rw [readBit_of_le _ (not_lt.mp hpN), readBit_of_le _ (not_lt.mp hpN)]
      simp only [hY, ite_true, S_word, mem_filter, mem_univ, true_and]
      have hreadY : (F.parallel k hk).readout n (GateCode.classicalRun outGs Y) =
          (List.finRange K).flatMap (fun j => F.readout n
            (Equiv.curry (Fin K) (Fin w) Bool (Y ∘ blks) j)) := hout_read Y hY_out
      exact if_congr (congrArg (· = word) hreadY).to_iff rfl rfl
    · simp [hY]
  rw [hsum_lhs]
  -- Partition `u` by `zs = fun j => φ (u j)`
  let φ : (Fin w → Bool) → (Fin r → Bool) := fun z i => z ⟨F.outStart n + i.1, by omega⟩
  have hpart : (∑ u : Fin K → Fin w → Bool,
      if (List.finRange K).flatMap (fun j => F.readout n (u j)) = word then
        ∏ j : Fin K, ‖a (u j)‖ ^ 2 else 0) =
      ∑ zs : Fin K → (Fin r → Bool),
        if (List.finRange K).flatMap (fun j => List.ofFn (zs j)) = word then
          ∏ j : Fin K, measureProb (F.runState O y x) {z | φ z = zs j} else 0 := by
    have hread_eq (z : Fin w → Bool) : F.readout n z = List.ofFn (φ z) := rfl
    simp_rw [hread_eq]
    rw [← sum_fiberwise univ (fun u : Fin K → Fin w → Bool => fun j => φ (u j))]
    refine sum_congr rfl fun zs _ => ?_
    by_cases hw : (List.finRange K).flatMap (fun j => List.ofFn (zs j)) = word
    · rw [ite_eq_left hw]
      have hcongr : ∑ u ∈ univ.filter (fun u : Fin K → Fin w → Bool => (fun j => φ (u j)) = zs),
          (if (List.finRange K).flatMap (fun j => List.ofFn (φ (u j))) = word then
            ∏ j : Fin K, ‖a (u j)‖ ^ 2 else 0) =
          ∑ u ∈ univ.filter (fun u : Fin K → Fin w → Bool => (fun j => φ (u j)) = zs),
            ∏ j : Fin K, ‖a (u j)‖ ^ 2 := by
        refine sum_congr rfl fun u hu => ?_
        have hu' : ∀ j, φ (u j) = zs j := congrFun (mem_filter.mp hu).2
        simp only [hu', ite_eq_left hw]
      rw [hcongr]
      refine Eq.trans (sum_prod_fiber φ (fun z => ‖a z‖ ^ 2) zs) ?_
      refine prod_congr rfl fun j _ => ?_
      simp only [measureProb]
      rfl
    · rw [ite_eq_right hw]
      refine sum_eq_zero fun u hu => ?_
      have hu' : ∀ j, φ (u j) = zs j := congrFun (mem_filter.mp hu).2
      simp only [hu', ite_eq_right hw]
  rw [hpart, ENNReal.ofReal_sum_of_nonneg fun _ _ => by
    split_ifs
    · exact prod_nonneg fun _ _ => measureProb_nonneg _ _
    · exact le_rfl]
  refine sum_congr rfl fun zs _ => ?_
  by_cases hw : (List.finRange K).flatMap (fun j => List.ofFn (zs j)) = word
  · rw [ite_eq_left hw, ite_eq_left hw.symm, Cslib.Probability.PMF.pi_apply,
      ENNReal.ofReal_prod_of_nonneg fun _ _ => measureProb_nonneg _ _]
    refine prod_congr rfl fun j _ => ?_
    rw [outputVecDist, measureOut_eq_ofReal_measureProb]
  · rw [ite_eq_right hw, ite_eq_right (Ne.symm hw), ENNReal.ofReal_zero]

/-! ### Sequential Composition of `UniformDualOracleCircuit` (`bindPair`) -/

/-- Sequential composition of two uniform dual-oracle quantum circuits:
runs `F₁` on `x` to produce `y₁` of length `F₁.outLen |x|`, feeds `encPair encBits encBits (x, y₁)`
into `F₂` to produce `y₂`, and outputs `encPair encBits encBits (y₁, y₂)` (`frame y₁ ++ y₂`). -/
def bindPair (F₁ F₂ : UniformDualOracleCircuit) : UniformDualOracleCircuit where
  width n :=
    let m₁ := F₁.outLen n
    let n₂ := 2 * n + 1 + m₁
    let b₂ := n + F₁.width n
    let outB := b₂ + F₂.width n₂
    outB + (2 * m₁ + 1 + F₂.outLen n₂) + 1
  outStart n :=
    let m₁ := F₁.outLen n
    let n₂ := 2 * n + 1 + m₁
    n + F₁.width n + F₂.width n₂
  outLen n :=
    let m₁ := F₁.outLen n
    let n₂ := 2 * n + 1 + m₁
    2 * m₁ + 1 + F₂.outLen n₂
  gates n :=
    let m₁ := F₁.outLen n
    let n₂ := 2 * n + 1 + m₁
    let b₂ := n + F₁.width n
    let outB := b₂ + F₂.width n₂
    let c1 := (copyBlockCodes 0 n n).map .elem
    let r1 := (F₁.gates n).map (DualOracleGateCode.shift n)
    let prep2 := (frameCopyCodes 0 b₂ n ++
      copyBlockCodes (n + F₁.outStart n) (b₂ + 2 * n + 1) m₁).map .elem
    let r2 := (F₂.gates n₂).map (DualOracleGateCode.shift b₂)
    let outCopy := (frameCopyCodes (n + F₁.outStart n) outB m₁ ++
      copyBlockCodes (b₂ + F₂.outStart n₂) (outB + 2 * m₁ + 1) (F₂.outLen n₂)).map .elem
    c1 ++ r1 ++ prep2 ++ r2 ++ outCopy
  computableInPolyTime_width := by
    have := F₁.computableInPolyTime_width; have := F₁.computableInPolyTime_outLen
    have := F₂.computableInPolyTime_width; have := F₂.computableInPolyTime_outLen
    fun_prop
  computableInPolyTime_outStart := by
    have := F₁.computableInPolyTime_width; have := F₁.computableInPolyTime_outLen
    have := F₂.computableInPolyTime_width
    fun_prop
  computableInPolyTime_outLen := by
    have := F₁.computableInPolyTime_outLen; have := F₂.computableInPolyTime_outLen
    fun_prop
  computableInPolyTime_gates := by
    have := F₁.computableInPolyTime_width; have := F₁.computableInPolyTime_outStart
    have := F₁.computableInPolyTime_outLen; have := F₁.computableInPolyTime_gates
    have := F₂.computableInPolyTime_width; have := F₂.computableInPolyTime_outStart
    have := F₂.computableInPolyTime_outLen; have := F₂.computableInPolyTime_gates
    fun_prop
  le_width n := by dsimp only; omega
  out_le_width n := by dsimp only; omega
  width_pos n := by dsimp only; omega
  wellFormed n g hg := by
    have h1w := F₁.le_width n
    have h1o := F₁.out_le_width n
    have h2w := F₂.le_width (2 * n + 1 + F₁.outLen n)
    have h2o := F₂.out_le_width (2 * n + 1 + F₁.outLen n)
    dsimp only at hg ⊢
    rcases List.mem_append.mp hg with hg | hg
    · rcases List.mem_append.mp hg with hg | hg
      · rcases List.mem_append.mp hg with hg | hg
        · rcases List.mem_append.mp hg with hg | hg
          · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hg
            exact (isClassical_copyBlockCodes (Or.inl (by omega)) (by omega) (by omega) c hc).2
          · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hg
            exact (F₁.wellFormed n c hc).shift (by omega)
        · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hg
          rcases List.mem_append.mp hc with hc | hc
          · exact (isClassical_frameCopyCodes (Or.inl (by omega)) (by omega) (by omega) c hc).2
          · exact (isClassical_copyBlockCodes (Or.inl (by omega)) (by omega) (by omega) c hc).2
      · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hg
        exact (F₂.wellFormed (2 * n + 1 + F₁.outLen n) c hc).shift (by omega)
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hg
      rcases List.mem_append.mp hc with hc | hc
      · exact (isClassical_frameCopyCodes (Or.inl (by omega)) (by omega) (by omega) c hc).2
      · exact (isClassical_copyBlockCodes (Or.inl (by omega)) (by omega) (by omega) c hc).2

theorem isOracleFree_bindPair {F₁ F₂ : UniformDualOracleCircuit}
    (h₁ : F₁.IsOracleFree) (h₂ : F₂.IsOracleFree) : (F₁.bindPair F₂).IsOracleFree := by
  intro n
  simp only [bindPair, DualOracleGateCode.extQueryCount_append,
    DualOracleGateCode.extQueryCount_map_elem, DualOracleGateCode.extQueryCount_map_shift,
    h₁ n, h₂ _, add_zero]

theorem isProofFree_bindPair {F₁ F₂ : UniformDualOracleCircuit}
    (h₁ : F₁.IsProofFree) (h₂ : F₂.IsProofFree) : (F₁.bindPair F₂).IsProofFree := by
  intro n
  simp only [bindPair, DualOracleGateCode.proofQueryCount_append,
    DualOracleGateCode.proofQueryCount_map_elem, DualOracleGateCode.proofQueryCount_map_shift,
    h₁ n, h₂ _, add_zero]

/-- **Exact deferred-measurement composition law for `bindPair`**:
`(F₁.bindPair F₂).outputDist O y x` samples `y₁ ~ F₁.outputDist O y x`, then samples
`y₂ ~ F₂.outputDist O y (encPair encBits encBits (x, y₁))`, and returns
`encPair encBits encBits (y₁, y₂)`. -/
theorem outputDist_bindPair (F₁ F₂ : UniformDualOracleCircuit) (O : Set (List Bool))
    (y x : List Bool) :
    (F₁.bindPair F₂).outputDist O y x =
      (F₁.outputDist O y x).bind fun y₁ =>
        (F₂.outputDist O y (encPair encBits encBits (x, y₁))).map fun y₂ =>
          encPair encBits encBits (y₁, y₂) := by
  classical
  set n := x.length
  set w₁ := F₁.width n
  set m₁ := F₁.outLen n
  set n₂ := 2 * n + 1 + m₁
  set w₂ := F₂.width n₂
  set m₂ := F₂.outLen n₂
  set b₂ := n + w₁
  set outB := b₂ + w₂
  set W := outB + (2 * m₁ + 1 + m₂) + 1
  have h1w : n ≤ w₁ := F₁.le_width n
  have h1o : F₁.outStart n + m₁ ≤ w₁ := F₁.out_le_width n
  have h2w : n₂ ≤ w₂ := F₂.le_width n₂
  have h2o : F₂.outStart n₂ + m₂ ≤ w₂ := F₂.out_le_width n₂
  let emb₁ : Fin w₁ ↪ Fin W := blockEmb n (by omega)
  let emb₂ : Fin w₂ ↪ Fin W := blockEmb b₂ (by omega)
  let C₁ := DualOracleGateCode.toCircuit w₁ O y (F₁.gates n)
  let C₂ := DualOracleGateCode.toCircuit w₂ O y (F₂.gates n₂)
  have hc1_cl : GateCode.IsClassical W (copyBlockCodes 0 n n) :=
    isClassical_copyBlockCodes (Or.inl (by omega)) (by omega) (by omega)
  let prep2Gs := frameCopyCodes 0 b₂ n ++ copyBlockCodes (n + F₁.outStart n) (b₂ + 2 * n + 1) m₁
  have hprep2_cl : GateCode.IsClassical W prep2Gs :=
    GateCode.IsClassical.append.mpr
      ⟨isClassical_frameCopyCodes (Or.inl (by omega)) (by omega) (by omega),
       isClassical_copyBlockCodes (Or.inl (by omega)) (by omega) (by omega)⟩
  let outGs := frameCopyCodes (n + F₁.outStart n) outB m₁ ++
    copyBlockCodes (b₂ + F₂.outStart n₂) (outB + 2 * m₁ + 1) m₂
  have hout_cl : GateCode.IsClassical W outGs :=
    GateCode.IsClassical.append.mpr
      ⟨isClassical_frameCopyCodes (Or.inl (by omega)) (by omega) (by omega),
       isClassical_copyBlockCodes (Or.inl (by omega)) (by omega) (by omega)⟩
  -- After c1: wires `0..n-1` hold `x`, wires `n..n+w₁-1` hold `inputState w₁ x`, rest `false`
  set X₁ := GateCode.classicalRun (copyBlockCodes 0 n n) (inputState W x)
  have hX₁_eq : X₁ = glue emb₁ (inputState w₁ x) (inputState W x) := by
    apply funext_readBit
    intro p
    rw [readBit_classicalRun_copyBlockCodes (Or.inl (by omega)) (by omega) (by omega)]
    by_cases hp : n ≤ p ∧ p < n + n
    · rw [ite_eq_left hp, readBit_inputState_of_le (show x.length ≤ p by omega), Bool.false_xor,
        readBit_inputState (show x.length ≤ W by omega)]
      have hfin : (⟨p, by omega⟩ : Fin W) = emb₁ ⟨p - n, by omega⟩ := by
        ext; simp [emb₁, blockEmb_apply_val]; omega
      rw [readBit_of_lt _ (show p < W by omega), hfin, glue_apply_emb]
      simp [inputState]
    · rw [ite_eq_right hp]
      by_cases hp1 : n ≤ p ∧ p < n + w₁
      · have hfin : (⟨p, by omega⟩ : Fin W) = emb₁ ⟨p - n, by omega⟩ := by
          ext; simp [emb₁, blockEmb_apply_val]; omega
        rw [readBit_of_lt (glue emb₁ (inputState w₁ x) (inputState W x)) (show p < W by omega),
          hfin, glue_apply_emb, readBit_inputState_of_le (show x.length ≤ p by omega)]
        symm
        exact List.getD_eq_default _ _ (show x.length ≤ p - n by omega)
      · rw [GateCode.readBit_glue_of_forall_ne emb₁ _ _ fun i => by
          simp only [emb₁, blockEmb_apply_val]; omega]
  -- After r1: state is `embedState emb₁ (inputState W x) (F₁.runState O y x)`
  set ψ₁ := F₁.runState O y x
  have hstage1 : Circuit.eval (DualOracleGateCode.toCircuit W O y
      ((copyBlockCodes 0 n n).map .elem ++ (F₁.gates n).map (DualOracleGateCode.shift n)))
      (ket (inputState W x)) =
      embedState emb₁ (inputState W x) ψ₁ := by
    rw [DualOracleGateCode.toCircuit_append, DualOracleGateCode.toCircuit_map_elem,
      Circuit.eval_append,
      DualOracleGateCode.eval_toCircuit_map_shift (show n + w₁ ≤ W by omega) O y (F₁.wellFormed n),
      Circuit.eval_ofCodes_ket hc1_cl]
    change (Circuit.mapWires emb₁ C₁).eval (ket X₁) = embedState emb₁ (inputState W x) ψ₁
    rw [hX₁_eq, ← embedState_ket, Circuit.eval_mapWires_embedState]
    rfl
  -- For each `z₁ : Fin w₁ → Bool`, `prep2Gs` prepares `encPair (x, F₁.readout n z₁)` on `emb₂`
  let baseZ (z₁ : Fin w₁ → Bool) : Fin W → Bool := glue emb₁ z₁ (inputState W x)
  have hprep2_action (z₁ : Fin w₁ → Bool) :
      GateCode.classicalRun prep2Gs (baseZ z₁) =
        glue emb₂ (inputState w₂ (encPair encBits encBits (x, F₁.readout n z₁))) (baseZ z₁) := by
    have hbase_low (p : ℕ) (hp : p < n) : readBit (baseZ z₁) p = x.getD p false := by
      rw [GateCode.readBit_glue_of_forall_ne emb₁ _ _ fun i => by
        simp only [emb₁, blockEmb_apply_val]; omega,
        readBit_inputState (show x.length ≤ W by omega)]
    have hbase_mid (j : ℕ) (hj : j < w₁) : readBit (baseZ z₁) (n + j) = z₁ ⟨j, hj⟩ := by
      rw [readBit_of_lt _ (by omega),
        show (⟨n + j, by omega⟩ : Fin W) = emb₁ ⟨j, hj⟩ from Fin.ext (by simp [emb₁]; omega)]
      exact glue_apply_emb emb₁ z₁ (inputState W x) ⟨j, hj⟩
    have hbase_hi (p : ℕ) (hp : b₂ ≤ p) : readBit (baseZ z₁) p = false := by
      rw [GateCode.readBit_glue_of_forall_ne emb₁ _ _ fun i => by
        simp only [emb₁, blockEmb_apply_val]; omega,
        readBit_inputState_of_le (show x.length ≤ p by omega)]
    have hframe_eq : (List.range n).map (fun i => readBit (baseZ z₁) i) = x := by
      apply List.ext_getElem (by simp [n])
      intro i hi₁ hi₂
      simp [hbase_low i (by simpa using hi₁), List.getD_eq_getElem?_getD, hi₂]
    apply funext_readBit
    intro p
    rw [GateCode.classicalRun_append,
      readBit_classicalRun_copyBlockCodes (Or.inl (by omega)) (by omega) (by omega)]
    have hmid_read (q : ℕ) :
        readBit (GateCode.classicalRun (frameCopyCodes 0 b₂ n) (baseZ z₁)) q =
          if b₂ ≤ q ∧ q < b₂ + 2 * n + 1 then (frame x).getD (q - b₂) false
          else readBit (baseZ z₁) q := by
      rw [readBit_classicalRun_frameCopyCodes (Or.inl (by omega)) (by omega) (by omega) _
        (fun j _ => hbase_hi _ (by omega))]
      simp only [Nat.zero_add, hframe_eq]
    by_cases hp : b₂ ≤ p ∧ p < b₂ + w₂
    · have hfin : (⟨p, by omega⟩ : Fin W) = emb₂ ⟨p - b₂, by omega⟩ := by
        ext; simp [emb₂, blockEmb_apply_val]; omega
      conv_rhs => rw [readBit_of_lt _ (show p < W by omega), hfin, glue_apply_emb]
      change _ = (frame x ++ F₁.readout n z₁).getD (p - b₂) false
      by_cases h1 : p < b₂ + 2 * n + 1
      · rw [ite_eq_right (by omega), hmid_read, ite_eq_left ⟨hp.1, h1⟩,
          List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_append_left (by simp; omega)]
      · by_cases h2 : p < b₂ + 2 * n + 1 + m₁
        · rw [ite_eq_left ⟨by omega, h2⟩, hmid_read p, ite_eq_right (by omega), hbase_hi p hp.1,
            Bool.false_xor, hmid_read, ite_eq_right (by omega),
            show n + F₁.outStart n + (p - (b₂ + 2 * n + 1)) =
              n + (F₁.outStart n + (p - (b₂ + 2 * n + 1))) by omega,
            hbase_mid _ (by omega)]
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp; omega)]
          simp only [readout, List.getElem?_ofFn]
          have hfl : (frame x).length = 2 * n + 1 := length_frame x
          rw [dite_eq_left (by simp only [hfl, n, m₁] at *; omega)]
          simp only [Option.getD_some]
          congr 1; ext; simp only [hfl, n] at *; omega
        · rw [ite_eq_right (by omega), hmid_read, ite_eq_right (by omega), hbase_hi p hp.1]
          symm
          exact List.getD_eq_default _ _ (by
            simp only [List.length_append, length_frame, length_readout]
            dsimp only [n, m₁] at *; omega)
    · rw [ite_eq_right (by omega), hmid_read, ite_eq_right (by omega),
        GateCode.readBit_glue_of_forall_ne emb₂ _ _ fun i => by
          simp only [emb₂, blockEmb_apply_val]; omega]
  -- After stage 2: `∑ z₁, ψ₁(z₁) • embedState emb₂ (baseZ z₁) (F₂.runState O y (x, readout z₁))`
  have hlen_pair (z₁ : Fin w₁ → Bool) :
      (encPair encBits encBits (x, F₁.readout n z₁)).length = n₂ := by
    simp [n₂, m₁, n]
  have hstage2 : Circuit.eval (DualOracleGateCode.toCircuit W O y
      ((copyBlockCodes 0 n n).map .elem ++ (F₁.gates n).map (DualOracleGateCode.shift n) ++
        prep2Gs.map .elem ++ (F₂.gates n₂).map (DualOracleGateCode.shift b₂)))
      (ket (inputState W x)) =
      ∑ z₁ : Fin w₁ → Bool, ψ₁.ofLp z₁ •
        embedState emb₂ (baseZ z₁) (Circuit.run C₂
          (inputState w₂ (encPair encBits encBits (x, F₁.readout n z₁)))) := by
    rw [DualOracleGateCode.toCircuit_append, DualOracleGateCode.toCircuit_append,
      DualOracleGateCode.toCircuit_map_elem, Circuit.eval_append, Circuit.eval_append,
      DualOracleGateCode.eval_toCircuit_map_shift (show b₂ + w₂ ≤ W by omega) O y
        (F₂.wellFormed n₂),
      hstage1, embedState_eq_sum, map_sum, map_sum]
    refine sum_congr rfl fun z₁ _ => ?_
    rw [map_smul, map_smul, Circuit.eval_ofCodes_ket hprep2_cl, hprep2_action z₁,
      ← embedState_ket, Circuit.eval_mapWires_embedState]
    rfl
  -- Stage 3 (`outGs`): on `glue emb₂ z₂ (baseZ z₁)`, readout is `encPair (readout₁, readout₂)`
  have hout_action (z₁ : Fin w₁ → Bool) (z₂ : Fin w₂ → Bool) :
      (F₁.bindPair F₂).readout n (GateCode.classicalRun outGs (glue emb₂ z₂ (baseZ z₁))) =
        encPair encBits encBits (F₁.readout n z₁, F₂.readout n₂ z₂) := by
    set Y := glue emb₂ z₂ (baseZ z₁)
    have hY_hi (p : ℕ) (hp : outB ≤ p) : readBit Y p = false := by
      rw [GateCode.readBit_glue_of_forall_ne emb₂ _ _ fun i => by
        simp only [emb₂, blockEmb_apply_val]; omega,
        GateCode.readBit_glue_of_forall_ne emb₁ _ _ fun i => by
        simp only [emb₁, blockEmb_apply_val]; omega,
        readBit_inputState_of_le (show x.length ≤ p by omega)]
    have hY_1 (i : ℕ) (hi : i < m₁) : readBit Y (n + F₁.outStart n + i) =
        z₁ ⟨F₁.outStart n + i, by omega⟩ := by
      rw [GateCode.readBit_glue_of_forall_ne emb₂ _ _ fun j => by
        simp only [emb₂, blockEmb_apply_val]; omega,
        readBit_of_lt _ (by omega),
        show (⟨n + F₁.outStart n + i, by omega⟩ : Fin W) = emb₁ ⟨F₁.outStart n + i, by omega⟩ from
          Fin.ext (by simp [emb₁]; omega)]
      exact glue_apply_emb emb₁ z₁ (inputState W x) ⟨F₁.outStart n + i, by omega⟩
    have hY_2 (i : ℕ) (hi : i < m₂) : readBit Y (b₂ + F₂.outStart n₂ + i) =
        z₂ ⟨F₂.outStart n₂ + i, by omega⟩ := by
      rw [readBit_of_lt _ (by omega),
        show (⟨b₂ + F₂.outStart n₂ + i, by omega⟩ : Fin W) = emb₂ ⟨F₂.outStart n₂ + i, by omega⟩
          from Fin.ext (by simp [emb₂]; omega)]
      exact glue_apply_emb emb₂ z₂ (baseZ z₁) ⟨F₂.outStart n₂ + i, by omega⟩
    have hread1 : (List.range m₁).map (fun i => readBit Y (n + F₁.outStart n + i)) =
        F₁.readout n z₁ := by
      apply List.ext_getElem (by simp [m₁])
      intro i hi₁ hi₂
      simp [readout, hY_1 i (by simpa using hi₁)]
    apply List.ext_getElem (by simp [bindPair, encPair_apply, m₁, n₂])
    intro idx h1 h2
    simp only [readout, bindPair, List.getElem_ofFn]
    rw [← readBit_fin (GateCode.classicalRun outGs Y)]
    change readBit (GateCode.classicalRun outGs Y) (outB + idx) = _
    rw [GateCode.classicalRun_append,
      readBit_classicalRun_copyBlockCodes (Or.inl (by omega)) (by omega) (by omega)]
    have hmid (q : ℕ) :
        readBit (GateCode.classicalRun (frameCopyCodes (n + F₁.outStart n) outB m₁) Y) q =
          if outB ≤ q ∧ q < outB + 2 * m₁ + 1 then (frame (F₁.readout n z₁)).getD (q - outB) false
          else readBit Y q := by
      rw [readBit_classicalRun_frameCopyCodes (Or.inl (by omega)) (by omega) (by omega) _
        (fun j _ => hY_hi _ (by omega)), hread1]
    simp only [encPair_apply, encBits_apply]
    by_cases hlt : idx < 2 * m₁ + 1
    · rw [ite_eq_right (by omega), hmid, ite_eq_left ⟨by omega, by omega⟩, Nat.add_sub_cancel_left,
        List.getElem_append_left (by simp; omega), List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by simp; omega)]
      rfl
    · have hidx2 : idx < 2 * m₁ + 1 + m₂ := by simpa [bindPair, m₁, m₂, n₂] using h1
      rw [ite_eq_left ⟨by omega, by omega⟩, hmid (outB + idx), ite_eq_right (by omega),
        hY_hi _ (by omega), Bool.false_xor, hmid, ite_eq_right (by omega),
        show outB + idx - (outB + 2 * m₁ + 1) = idx - (2 * m₁ + 1) by omega,
        hY_2 _ (by omega), List.getElem_append_right (by simp; omega)]
      simp [m₁]
  -- Compute exact probability of each output word `word`
  refine PMF.ext fun word => ?_
  rw [outputDist, measureOut_eq_ofReal_measureProb, PMF.bind_apply]
  have hrun_full : ((F₁.bindPair F₂).runState O y x : Qubits W) =
      Circuit.eval (Circuit.ofCodes W outGs)
        (∑ z₁ : Fin w₁ → Bool, ψ₁.ofLp z₁ •
          embedState emb₂ (baseZ z₁) (Circuit.run C₂
            (inputState w₂ (encPair encBits encBits (x, F₁.readout n z₁))))) := by
    unfold runState bindPair
    rw [DualOracleGateCode.toCircuit_append, DualOracleGateCode.toCircuit_map_elem,
      Circuit.run, Circuit.eval_append, hstage2]
  let S_word : Finset (Fin W → Bool) :=
    univ.filter fun w' : Fin W → Bool => (F₁.bindPair F₂).readout n w' = word
  have hmp : measureProb ((F₁.bindPair F₂).runState O y x)
      {a | (F₁.bindPair F₂).readout x.length a = word} =
      measureProb (ι := Fin W → Bool) ((F₁.bindPair F₂).runState O y x) S_word := by
    dsimp only [measureProb]
    refine sum_congr ?_ fun _ _ => rfl
    have hfilt (s : Finset (Fin W → Bool)) {p q : (Fin W → Bool) → Prop}
        {d1 : DecidablePred p} {d2 : DecidablePred q} (h : ∀ a, p a ↔ q a) :
        @Finset.filter _ p d1 s = @Finset.filter _ q d2 s := by
      ext a
      simp only [@Finset.mem_filter _ p d1 s a, @Finset.mem_filter _ q d2 s a, h a]
    exact hfilt _ fun _ => Iff.rfl
  rw [hmp, hrun_full, Circuit.measureProb_eval_ofCodes hout_cl]
  -- Basis strings `glue emb₂ z₂ (baseZ z₁)` are distinct across `(z₁, z₂)`!
  have hglue_inj : Function.Injective (fun p : (Fin w₁ → Bool) × (Fin w₂ → Bool) =>
      glue emb₂ p.2 (baseZ p.1)) := by
    rintro ⟨z₁, z₂⟩ ⟨z₁', z₂'⟩ h
    have h2 : z₂ = z₂' := by simpa using congrArg (· ∘ emb₂) h
    have h1 : z₁ = z₁' := by
      funext i
      have hne : ∀ j : Fin w₂, emb₂ j ≠ emb₁ i := fun j heq => by
        have := congrArg Fin.val heq
        simp only [emb₁, emb₂, blockEmb_apply_val] at this; omega
      have hi := congrFun h (emb₁ i)
      dsimp only at hi
      rw [glue_of_not _ _ _ hne, glue_of_not _ _ _ hne] at hi
      dsimp only [baseZ] at hi
      rwa [glue_apply_emb, glue_apply_emb] at hi
    exact Prod.ext h1 h2
  let a₂ (z₁ : Fin w₁ → Bool) (z₂ : Fin w₂ → Bool) : ℂ :=
    (Circuit.run C₂ (inputState w₂ (encPair encBits encBits (x, F₁.readout n z₁)))).ofLp z₂
  let gMap : (Fin w₁ → Bool) × (Fin w₂ → Bool) → Fin W → Bool :=
    fun p => glue emb₂ p.2 (baseZ p.1)
  have hstate_sum :
      (∑ z₁ : Fin w₁ → Bool, ψ₁.ofLp z₁ •
        embedState emb₂ (baseZ z₁) (Circuit.run C₂
          (inputState w₂ (encPair encBits encBits (x, F₁.readout n z₁))))) =
      ∑ p : (Fin w₁ → Bool) × (Fin w₂ → Bool), (ψ₁.ofLp p.1 * a₂ p.1 p.2) • ket (gMap p) := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun z₁ _ => ?_
    rw [embedState_eq_sum, smul_sum]
    exact sum_congr rfl fun z₂ _ => by rw [smul_smul]
  have hamp_sum (Y : Fin W → Bool) :
      (∑ p : (Fin w₁ → Bool) × (Fin w₂ → Bool),
        (ψ₁.ofLp p.1 * a₂ p.1 p.2) • ket (gMap p)).ofLp Y =
      ∑ p : (Fin w₁ → Bool) × (Fin w₂ → Bool),
        if gMap p = Y then ψ₁.ofLp p.1 * a₂ p.1 p.2 else 0 := by
    simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
      ket_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, eq_comm]
  have hnorm_sum (Y : Fin W → Bool) :
      ‖(∑ p : (Fin w₁ → Bool) × (Fin w₂ → Bool),
        (ψ₁.ofLp p.1 * a₂ p.1 p.2) • ket (gMap p)).ofLp Y‖ ^ 2 =
      ∑ p : (Fin w₁ → Bool) × (Fin w₂ → Bool),
        if gMap p = Y then ‖ψ₁.ofLp p.1‖ ^ 2 * ‖a₂ p.1 p.2‖ ^ 2 else 0 := by
    rw [hamp_sum]
    by_cases hex : ∃ p, gMap p = Y
    · obtain ⟨p₀, hp₀⟩ := hex
      rw [sum_eq_single p₀ (fun p _ hp => ite_eq_right fun h => hp (hglue_inj (h.trans hp₀.symm)))
          (fun h => absurd (mem_univ p₀) h),
        sum_eq_single p₀ (fun p _ hp => ite_eq_right fun h => hp (hglue_inj (h.trans hp₀.symm)))
          (fun h => absurd (mem_univ p₀) h),
        ite_eq_left hp₀, ite_eq_left hp₀, norm_mul, mul_pow]
    · push Not at hex
      simp [hex]
  rw [hstate_sum]
  simp_rw [hnorm_sum]
  have hpush : (∑ Y : Fin W → Bool,
      if GateCode.classicalRun outGs Y ∈ S_word then
        ∑ p : (Fin w₁ → Bool) × (Fin w₂ → Bool),
          if gMap p = Y then ‖ψ₁.ofLp p.1‖ ^ 2 * ‖a₂ p.1 p.2‖ ^ 2 else 0
      else 0) =
      ∑ Y : Fin W → Bool, ∑ p : (Fin w₁ → Bool) × (Fin w₂ → Bool),
        if GateCode.classicalRun outGs Y ∈ S_word then
          if gMap p = Y then ‖ψ₁.ofLp p.1‖ ^ 2 * ‖a₂ p.1 p.2‖ ^ 2 else 0
        else 0 :=
    sum_congr rfl fun Y _ => by
      by_cases hY : GateCode.classicalRun outGs Y ∈ S_word <;> simp [hY]
  rw [hpush, sum_comm]
  have hcollapse : (∑ p : (Fin w₁ → Bool) × (Fin w₂ → Bool),
      ∑ Y : Fin W → Bool,
        if GateCode.classicalRun outGs Y ∈ S_word then
          if gMap p = Y then ‖ψ₁.ofLp p.1‖ ^ 2 * ‖a₂ p.1 p.2‖ ^ 2 else 0
        else 0) =
      ∑ z₁ : Fin w₁ → Bool, ∑ z₂ : Fin w₂ → Bool,
        if encPair encBits encBits (F₁.readout n z₁, F₂.readout n₂ z₂) = word then
          ‖ψ₁.ofLp z₁‖ ^ 2 * ‖a₂ z₁ z₂‖ ^ 2 else 0 := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun z₁ _ => sum_congr rfl fun z₂ _ => ?_
    rw [sum_eq_single (gMap (z₁, z₂))
      (fun Y _ hY => by
        split_ifs with h1 h2
        · exact absurd h2.symm hY
        · rfl
        · rfl) (fun h => absurd (mem_univ _) h)]
    simp only [ite_true, S_word, mem_filter, mem_univ, true_and, gMap]
    exact if_congr (congrArg (· = word) (hout_action z₁ z₂)).to_iff rfl rfl
  rw [hcollapse]
  by_cases hpair : ∃ y₁ y₂ : List Bool, word = encPair encBits encBits (y₁, y₂)
  · obtain ⟨y₁, y₂, rfl⟩ := hpair
    have hrhs : (∑' a : List Bool, F₁.outputDist O y x a *
        ((F₂.outputDist O y (encPair encBits encBits (x, a))).map
          fun b => encPair encBits encBits (a, b)) (encPair encBits encBits (y₁, y₂))) =
        F₁.outputDist O y x y₁ *
          F₂.outputDist O y (encPair encBits encBits (x, y₁)) y₂ := by
      rw [tsum_eq_single y₁]
      · congr 1
        rw [PMF.map_apply, tsum_eq_single y₂]
        · simp
        · intro b hb
          rw [ite_eq_right fun h =>
            hb (Prod.mk.inj ((encPair encBits encBits).injective h)).2.symm]
      · intro a ha
        rw [PMF.map_apply, mul_eq_zero]
        right
        rw [tsum_eq_zero_iff]
        intro b
        exact ite_eq_right fun h =>
          ha (Prod.mk.inj ((encPair encBits encBits).injective h)).1.symm
    rw [hrhs]
    by_cases hlen₁ : y₁.length = m₁
    · have heq_pair (z₁ : Fin w₁ → Bool) (z₂ : Fin w₂ → Bool) :
          (encPair encBits encBits (F₁.readout n z₁, F₂.readout n₂ z₂) =
            encPair encBits encBits (y₁, y₂)) ↔
          (F₁.readout n z₁ = y₁ ∧ F₂.readout n₂ z₂ = y₂) := by
        constructor
        · intro h; exact Prod.mk.inj ((encPair encBits encBits).injective h)
        · rintro ⟨h1, h2⟩; rw [h1, h2]
      have hlen_xy : (encPair encBits encBits (x, y₁)).length = n₂ := by
        simp [hlen₁, n, n₂]
      have hprob_eq : (∑ z₁ : Fin w₁ → Bool, ∑ z₂ : Fin w₂ → Bool,
          if encPair encBits encBits (F₁.readout n z₁, F₂.readout n₂ z₂) =
            encPair encBits encBits (y₁, y₂) then
            ‖ψ₁.ofLp z₁‖ ^ 2 * ‖a₂ z₁ z₂‖ ^ 2 else 0) =
          measureProb ψ₁ {z₁ | F₁.readout n z₁ = y₁} *
            measureProb (F₂.runState O y (encPair encBits encBits (x, y₁)))
              {z₂ | F₂.readout (encPair encBits encBits (x, y₁)).length z₂ = y₂} := by
        simp_rw [heq_pair]
        have h1 : (∑ z₁ : Fin w₁ → Bool, ∑ z₂ : Fin w₂ → Bool,
            if F₁.readout n z₁ = y₁ ∧ F₂.readout n₂ z₂ = y₂ then
              ‖ψ₁.ofLp z₁‖ ^ 2 * ‖a₂ z₁ z₂‖ ^ 2 else 0) =
            ∑ z₁ : Fin w₁ → Bool,
              (if F₁.readout n z₁ = y₁ then ‖ψ₁.ofLp z₁‖ ^ 2 else 0) *
                (∑ z₂ : Fin w₂ → Bool,
                  if F₂.readout n₂ z₂ = y₂ then
                    ‖(Circuit.run C₂
                      (inputState w₂ (encPair encBits encBits (x, y₁)))).ofLp z₂‖ ^ 2 else 0) := by
          refine sum_congr rfl fun z₁ _ => ?_
          by_cases hz₁ : F₁.readout n z₁ = y₁
          · rw [ite_eq_left hz₁, mul_sum]
            refine sum_congr rfl fun z₂ _ => ?_
            simp [hz₁, a₂]
          · simp [hz₁]
        rw [h1, ← sum_mul]
        congr 1
        · rw [measureProb, sum_filter]
        · have hcast : ∀ (m : ℕ) (hm : m = n₂),
              (∑ z₂ : Fin (F₂.width m) → Bool,
                if F₂.readout m z₂ = y₂ then
                  ‖(Circuit.run (DualOracleGateCode.toCircuit (F₂.width m) O y (F₂.gates m))
                    (inputState (F₂.width m) (encPair encBits encBits (x, y₁)))).ofLp z₂‖ ^ 2
                else 0) =
              ∑ z₂ : Fin w₂ → Bool,
                if F₂.readout n₂ z₂ = y₂ then
                  ‖(Circuit.run C₂ (inputState w₂ (encPair encBits encBits (x, y₁)))).ofLp z₂‖ ^ 2
                else 0 := by
            rintro _ rfl; rfl
          rw [measureProb, sum_filter, ← hcast (encPair encBits encBits (x, y₁)).length hlen_xy]
          refine sum_congr rfl fun z₂ _ => ?_
          by_cases h : F₂.readout (encPair encBits encBits (x, y₁)).length z₂ = y₂
          · simp only [ite_eq_left h, runState]
          · simp only [ite_eq_right h]
      rw [hprob_eq, ENNReal.ofReal_mul (measureProb_nonneg _ _), outputDist, outputDist,
        measureOut_eq_ofReal_measureProb, measureOut_eq_ofReal_measureProb]
    · have hlhs0 : (∑ z₁ : Fin w₁ → Bool, ∑ z₂ : Fin w₂ → Bool,
          if encPair encBits encBits (F₁.readout n z₁, F₂.readout n₂ z₂) =
            encPair encBits encBits (y₁, y₂) then
            ‖ψ₁.ofLp z₁‖ ^ 2 * ‖a₂ z₁ z₂‖ ^ 2 else 0) = 0 := by
        refine sum_eq_zero fun z₁ _ => sum_eq_zero fun z₂ _ => ?_
        refine ite_eq_right fun h => ?_
        have h1 : F₁.readout n z₁ = y₁ := (Prod.mk.inj ((encPair encBits encBits).injective h)).1
        exact hlen₁ (h1 ▸ F₁.length_readout n z₁)
      have hrhs0 : F₁.outputDist O y x y₁ = 0 := by
        by_contra hnz
        exact hlen₁ (F₁.length_of_mem_support_outputDist O y x ((PMF.mem_support_iff _ _).mpr hnz))
      rw [hlhs0, ENNReal.ofReal_zero, hrhs0, zero_mul]
  · have hlhs0 : (∑ z₁ : Fin w₁ → Bool, ∑ z₂ : Fin w₂ → Bool,
        if encPair encBits encBits (F₁.readout n z₁, F₂.readout n₂ z₂) = word then
          ‖ψ₁.ofLp z₁‖ ^ 2 * ‖a₂ z₁ z₂‖ ^ 2 else 0) = 0 := by
      refine sum_eq_zero fun z₁ _ => sum_eq_zero fun z₂ _ => ?_
      rw [ite_eq_right fun h => hpair ⟨_, _, h.symm⟩]
    have hrhs0 : (∑' a : List Bool, F₁.outputDist O y x a *
        ((F₂.outputDist O y (encPair encBits encBits (x, a))).map
          fun b => encPair encBits encBits (a, b)) word) = 0 := by
      rw [tsum_eq_zero_iff]
      intro a
      rw [PMF.map_apply, mul_eq_zero]
      right
      rw [tsum_eq_zero_iff]
      intro b
      exact ite_eq_right fun h => hpair ⟨a, b, h⟩
    rw [hlhs0, ENNReal.ofReal_zero, hrhs0]

end UniformDualOracleCircuit

end Papers.arxiv_2411_00946
