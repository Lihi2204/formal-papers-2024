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

public import Papers.arxiv_2411_00946.QuantumCircuitModel

import CslibFrontier.Computability.Circuit.Quantum.Input
import CslibFrontier.Computability.Circuit.Quantum.Parallel
import CslibFrontier.Computability.Circuit.Quantum.Reversible.Circuit
import CslibFrontier.Computability.Complexity.Problems.CircuitValue.Completeness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Foundations.Data.Nat.Div
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Combinators and Reversible Compilation for Uniform Dual-Oracle Quantum Circuits

Sequential composition (`UniformDualOracleCircuit.comp`), constant output circuits (`ofConst`),
and exact reversible compilation of fixed-length polynomial-time bitstring functions
(`exists_ofPolyTimeList`), together with their output-distribution and acceptance-probability laws.

## Main definitions

* `Papers.arxiv_2411_00946.UniformDualOracleCircuit.ofConst`: constant output circuit family.
* `Papers.arxiv_2411_00946.UniformDualOracleCircuit.comp`: sequential composition `F₁ ↦ F₂`.

## Main results

* `Papers.arxiv_2411_00946.UniformDualOracleCircuit.acceptProb_eq_tsum_outputDist`:
  expresses acceptance probability directly as a sum over `outputDist`.
* `Papers.arxiv_2411_00946.UniformDualOracleCircuit.outputDist_comp`, `.acceptProb_comp`:
  exact deferred-measurement laws for sequential composition.
* `Papers.arxiv_2411_00946.UniformDualOracleCircuit.exists_ofPolyTimeList`:
  exact classical reversible compilation of fixed-length polynomial-time functions.
-/

public section

namespace Papers.arxiv_2411_00946

open Finset Cslib.Quantum Cslib.BitString Cslib.Complexity Turing.MultiTapeTM

namespace UniformDualOracleCircuit

/-! ### Bridge between `acceptProb` and `outputDist` -/

/-- Acceptance probability equals the probability under `outputDist` that the first output bit is
`true`. -/
theorem acceptProb_eq_tsum_outputDist (F : UniformDualOracleCircuit)
    (O : Set (List Bool)) (y x : List Bool) (hpos : 0 < F.outLen x.length) :
    F.acceptProb O y x =
      ∑' r : List Bool, if r.headD false = true then (F.outputDist O y x r).toReal else 0 := by
  classical
  let n := x.length
  let w := F.width n
  let m := F.outLen n
  let ψ : Qubits w := F.runState O y x
  have hlt : F.outStart n < w := by
    have := F.out_le_width n
    dsimp only [n, w] at *; omega
  have hfin : (∑' r : List Bool,
      if r.headD false = true then (F.outputDist O y x r).toReal else 0) =
      ∑ v : Fin m → Bool,
        if (List.ofFn v).headD false = true then
          (F.outputDist O y x (List.ofFn v)).toReal
        else 0 := by
    rw [tsum_eq_sum (s := univ.image (fun v : Fin m → Bool => List.ofFn v))]
    · rw [sum_image fun v₁ _ v₂ _ h => List.ofFn_injective h]
    · intro r hr
      by_cases hmem : r ∈ (F.outputDist O y x).support
      · exfalso
        have hlen : r.length = m := F.length_of_mem_support_outputDist O y x hmem
        apply hr
        exact mem_image.mpr ⟨fun i => r[i.1]'(by omega), mem_univ _,
          List.ext_getElem (by simp [hlen]) fun i hi _ => by simp⟩
      · have h0 : F.outputDist O y x r = 0 := (PMF.apply_eq_zero_iff _ _).mpr hmem
        simp [h0]
  rw [hfin]
  have hterm (v : Fin m → Bool) :
      (F.outputDist O y x (List.ofFn v)).toReal =
        measureProb ψ (univ.filter fun z : Fin w → Bool => F.readout n z = List.ofFn v) := by
    rw [outputDist_eq_measureOut, measureOut_eq_ofReal_measureProb,
      ENNReal.toReal_ofReal (measureProb_nonneg _ _)]
  simp_rw [hterm]
  have hhead (v : Fin m → Bool) : (List.ofFn v).headD false = v ⟨0, hpos⟩ := by
    rw [List.headD_eq_head?_getD, List.head?_eq_getElem?, List.getElem?_ofFn,
      dite_eq_left hpos, Option.getD_some]
  simp_rw [hhead]
  have hones : F.acceptProb O y x =
      ∑ z : Fin w → Bool, if z ⟨F.outStart n, hlt⟩ = true then ‖ψ.ofLp z‖ ^ 2 else 0 := by
    change measureProb ψ (onesAt w [F.outStart n]) = _
    rw [measureProb, onesAt, sum_filter]
    refine sum_congr rfl fun z _ => ?_
    refine if_congr ?_ rfl rfl
    simp only [List.forall_mem_singleton]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hlt, h⟩⟩
  rw [hones, ← sum_fiberwise univ (fun z : Fin w → Bool =>
    (fun i : Fin m => z ⟨F.outStart n + i.1, by have := F.out_le_width n; omega⟩))]
  refine sum_congr rfl fun v _ => ?_
  by_cases hv : v ⟨0, hpos⟩ = true
  · rw [ite_eq_left hv, measureProb]
    refine sum_congr ?_ fun z hz => ?_
    · have hfilt (s : Finset (Fin w → Bool)) {p q : (Fin w → Bool) → Prop}
          {d1 : DecidablePred p} {d2 : DecidablePred q} (h : ∀ a, p a ↔ q a) :
          @Finset.filter _ p d1 s = @Finset.filter _ q d2 s := by
        ext a; simp only [@Finset.mem_filter _ p d1 s a, @Finset.mem_filter _ q d2 s a, h a]
      exact hfilt _ fun z =>
        ⟨fun h => by rw [readout_eq_ofFn, h], fun h => List.ofFn_injective h⟩
    · have hz' : (fun i : Fin m =>
          z ⟨F.outStart n + i.1, by have := F.out_le_width n; omega⟩) = v :=
        List.ofFn_injective (mem_filter.mp hz).2
      have h0 : z ⟨F.outStart n, hlt⟩ = v ⟨0, hpos⟩ := by
        simpa [Nat.add_zero] using congrFun hz' ⟨0, hpos⟩
      rw [h0, ite_eq_left hv]
  · rw [ite_eq_right hv]
    refine sum_eq_zero fun z hz => ?_
    have hz' : (fun i : Fin m => z ⟨F.outStart n + i.1, by have := F.out_le_width n; omega⟩) = v :=
      (mem_filter.mp hz).2
    have h0 : z ⟨F.outStart n, hlt⟩ = v ⟨0, hpos⟩ := by
      simpa [Nat.add_zero] using congrFun hz' ⟨0, hpos⟩
    rw [h0, ite_eq_right hv]

/-- Acceptance probability is also
`((outputDist O y x).toOuterMeasure {r | r.headD false = true}).toReal`. -/
theorem acceptProb_eq_toOuterMeasure_outputDist (F : UniformDualOracleCircuit)
    (O : Set (List Bool)) (y x : List Bool) (hpos : 0 < F.outLen x.length) :
    F.acceptProb O y x =
      ((F.outputDist O y x).toOuterMeasure {r | r.headD false = true}).toReal := by
  classical
  rw [acceptProb_eq_tsum_outputDist F O y x hpos, PMF.toOuterMeasure_apply]
  have hfin : Set.Finite (F.outputDist O y x).support := by
    refine Set.Finite.subset ((Set.finite_univ (α := Fin (F.outLen x.length) → Bool)).image
      List.ofFn) fun r hr => ?_
    have hlen := F.length_of_mem_support_outputDist O y x hr
    exact ⟨fun i => r[i.1]'(by omega), Set.mem_univ _,
      List.ext_getElem (by simp [hlen]) fun i hi _ => by simp⟩
  have hsupp_eq : (∑' r : List Bool,
      ({r | r.headD false = true}).indicator (F.outputDist O y x) r) =
      ∑ r ∈ hfin.toFinset, if r.headD false = true then F.outputDist O y x r else 0 := by
    rw [tsum_eq_sum (s := hfin.toFinset)]
    · refine sum_congr rfl fun r _ => ?_
      by_cases hr : r.headD false = true <;> simp [Set.indicator]
    · intro r hr
      have h0 : F.outputDist O y x r = 0 :=
        (PMF.apply_eq_zero_iff _ _).mpr fun h => hr (hfin.mem_toFinset.mpr h)
      simp [Set.indicator, h0]
  rw [hsupp_eq, ENNReal.toReal_sum fun r _ => by
    split_ifs
    · exact PMF.apply_ne_top _ _
    · exact ENNReal.zero_ne_top]
  rw [tsum_eq_sum (s := hfin.toFinset)]
  · refine sum_congr rfl fun r _ => by split_ifs <;> simp
  · intro r hr
    have h0 : F.outputDist O y x r = 0 :=
      (PMF.apply_eq_zero_iff _ _).mpr fun h => hr (hfin.mem_toFinset.mpr h)
    simp [h0]

/-! ### Constant Output Circuit (`ofConst`) -/

/-- Oracle-free, proof-free circuit family outputting a fixed bitstring `b` on every input. -/
def ofConst (b : List Bool) : UniformDualOracleCircuit where
  width n := n + b.length + 1
  outStart n := n
  outLen _ := b.length
  gates n :=
    ((List.range b.length).filter (fun i => b.getD i false)).map fun i =>
      DualOracleGateCode.elem (false, n + i, [])
  computableInPolyTime_width := by fun_prop
  computableInPolyTime_outStart := by fun_prop
  computableInPolyTime_outLen := by fun_prop
  computableInPolyTime_gates := by
    refine ComputableInPolyTime.mapConst ((List.range b.length).filter fun i => b.getD i false)
      fun i _ => ?_
    fun_prop
  le_width n := by omega
  out_le_width n := by omega
  width_pos n := by omega
  wellFormed n c hc := by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hc
    have hi' : i < b.length := List.mem_range.mp (List.mem_filter.mp hi).1
    exact ⟨by simp, by simp, fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; omega⟩

@[simp] theorem outLen_ofConst (b : List Bool) (n : ℕ) : (ofConst b).outLen n = b.length := by
  simp [ofConst]

theorem isOracleFree_ofConst (b : List Bool) : (ofConst b).IsOracleFree := by
  intro n
  rw [DualOracleGateCode.extQueryCount_eq_countP, List.countP_eq_zero]
  intro c hc; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hc; simp

theorem isProofFree_ofConst (b : List Bool) : (ofConst b).IsProofFree := by
  intro n
  rw [DualOracleGateCode.proofQueryCount_eq_countP, List.countP_eq_zero]
  intro c hc; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hc; simp

/-- Helper: when `runState` is a computational basis state `ket Z`, `outputDist` is `PMF.pure`. -/
private theorem outputDist_of_runState_eq_ket (F : UniformDualOracleCircuit)
    (O : Set (List Bool)) (y x : List Bool) (Z : Fin (F.width x.length) → Bool)
    (hrun : F.runState O y x = ket Z) :
    F.outputDist O y x = PMF.pure (F.readout x.length Z) := by
  refine PMF.ext fun z => ?_
  rw [outputDist_eq_measureOut, measureOut_eq_ofReal_measureProb, hrun, measureProb_ket,
    PMF.pure_apply]
  by_cases h : z = F.readout x.length Z
  · subst h; simp
  · have hne : F.readout x.length Z ≠ z := Ne.symm h
    simp [h, hne]

theorem outputDist_ofConst (b : List Bool) (O : Set (List Bool)) (y x : List Bool) :
    (ofConst b).outputDist O y x = PMF.pure b := by
  let n := x.length
  let W := n + b.length + 1
  let gs : List GateCode :=
    ((List.range b.length).filter (fun i => b.getD i false)).map fun i => (false, n + i, [])
  have hcl : GateCode.IsClassical W gs := by
    intro g hg
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
    have hi' : i < b.length := List.mem_range.mp (List.mem_filter.mp hi).1
    exact ⟨rfl, by simp, by simp, fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; omega⟩
  have hrun : ((ofConst b).runState O y x : Qubits W) =
      ket (GateCode.classicalRun gs (inputState W x)) := by
    rw [runState_eq_run]; unfold ofConst
    dsimp only
    have hmap : (((List.range b.length).filter fun i => b.getD i false).map fun i =>
        DualOracleGateCode.elem (false, n + i, [])) = gs.map DualOracleGateCode.elem := by
      simp [gs]
    rw [hmap, DualOracleGateCode.toCircuit_map_elem]
    exact Circuit.run_ofCodes hcl (inputState W x)
  have hread : (ofConst b).readout n (GateCode.classicalRun gs (inputState W x)) = b := by
    apply List.ext_getElem (by simp [ofConst])
    intro i hi₁ hi₂
    have hi : i < b.length := hi₂
    change (List.ofFn fun k : Fin b.length =>
      (GateCode.classicalRun gs (inputState W x)) ⟨n + k.1, by omega⟩)[i]'(by simp [hi]) = b[i]
    rw [List.getElem_ofFn, ← readBit_fin (GateCode.classicalRun gs (inputState W x))]
    change readBit (GateCode.classicalRun gs (inputState W x)) (n + i) = b[i]
    have hread_no : ∀ g ∈ gs, ∀ g' ∈ gs, g.target ∉ g'.controls := by
      intro g _ g' hg'; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hg'; simp
    rw [GateCode.readBit_classicalRun_of_forall_notMem hcl hread_no]
    have h0 : readBit (inputState W x) (n + i) = false :=
      readBit_inputState_of_le (show x.length ≤ n + i by omega)
    rw [h0]
    dsimp only [gs]
    rw [List.foldl_map]
    have hfold : ∀ (l : List ℕ) (acc : Bool), l.Nodup →
        l.foldl (fun acc j => acc ^^ (decide (n + i = n + j) && true)) acc =
        (acc ^^ decide (i ∈ l)) := by
      intro l
      induction l with
      | nil => intro acc _; simp
      | cons a l ih =>
        intro acc hnd
        rw [List.nodup_cons] at hnd
        rw [List.foldl_cons, ih _ hnd.2]
        by_cases hia : i = a
        · subst hia; simp [hnd.1]
        · simp [hia]
    have hnd : ((List.range b.length).filter fun j => b.getD j false).Nodup :=
      (List.nodup_range (n := b.length)).filter _
    have := hfold _ false hnd
    simp only [Bool.false_xor, List.mem_filter, List.mem_range, hi, true_and,
      List.getD_eq_getElem _ _ hi] at this
    simpa [GateCode.target_mk, GateCode.controls_mk] using this
  exact (outputDist_of_runState_eq_ket (ofConst b) O y x _ hrun).trans (congrArg PMF.pure hread)

/-! ### Sequential Composition (`comp`) -/

/-- Sequential composition of two uniform dual-oracle quantum circuits:
runs `F₁` on `x` to produce `y₁` of length `F₁.outLen |x|`, copies `y₁` into `F₂`'s input
register, runs `F₂` on `y₁`, and outputs `F₂`'s output `y₂`. -/
def comp (F₁ F₂ : UniformDualOracleCircuit) : UniformDualOracleCircuit where
  width n := n + F₁.width n + F₂.width (F₁.outLen n) + F₂.outLen (F₁.outLen n) + 1
  outStart n := n + F₁.width n + F₂.width (F₁.outLen n)
  outLen n := F₂.outLen (F₁.outLen n)
  gates n :=
    let w₁ := F₁.width n
    let m₁ := F₁.outLen n
    let w₂ := F₂.width m₁
    let m₂ := F₂.outLen m₁
    let b₂ := n + w₁
    let outB := b₂ + w₂
    (copyBlockCodes 0 n n).map DualOracleGateCode.elem ++
      (F₁.gates n).map (DualOracleGateCode.shift n) ++
      (copyBlockCodes (n + F₁.outStart n) b₂ m₁).map DualOracleGateCode.elem ++
      (F₂.gates m₁).map (DualOracleGateCode.shift b₂) ++
      (copyBlockCodes (b₂ + F₂.outStart m₁) outB m₂).map DualOracleGateCode.elem
  computableInPolyTime_width := by
    have := F₁.computableInPolyTime_width
    have := F₁.computableInPolyTime_outLen
    have := F₂.computableInPolyTime_width
    have := F₂.computableInPolyTime_outLen
    fun_prop
  computableInPolyTime_outStart := by
    have := F₁.computableInPolyTime_width
    have := F₁.computableInPolyTime_outLen
    have := F₂.computableInPolyTime_width
    fun_prop
  computableInPolyTime_outLen := by
    have := F₁.computableInPolyTime_outLen
    have := F₂.computableInPolyTime_outLen
    fun_prop
  computableInPolyTime_gates := by
    have := F₁.computableInPolyTime_width
    have := F₁.computableInPolyTime_outStart
    have := F₁.computableInPolyTime_outLen
    have := F₁.computableInPolyTime_gates
    have := F₂.computableInPolyTime_width
    have := F₂.computableInPolyTime_outStart
    have := F₂.computableInPolyTime_outLen
    have := F₂.computableInPolyTime_gates
    have hs₁ : ComputableInPolyTime
        (fun n => (F₁.gates n).map (DualOracleGateCode.shift n)) encUnary
        (encList DualOracleGateCode.enc) :=
      ComputableInPolyTime.mapWithInput F₁.computableInPolyTime_gates (by fun_prop)
    have hs₂ : ComputableInPolyTime
        (fun n => (F₂.gates (F₁.outLen n)).map (DualOracleGateCode.shift (n + F₁.width n)))
        encUnary (encList DualOracleGateCode.enc) :=
      ComputableInPolyTime.mapWithInput
        (F₂.computableInPolyTime_gates.comp F₁.computableInPolyTime_outLen) (by fun_prop)
    fun_prop
  le_width n := by omega
  out_le_width n := by omega
  width_pos n := by omega
  wellFormed n c hc := by
    have h1w := F₁.le_width n
    have h1o := F₁.out_le_width n
    have h2w := F₂.le_width (F₁.outLen n)
    have h2o := F₂.out_le_width (F₁.outLen n)
    simp only [List.mem_append] at hc
    rcases hc with (((hc | hc) | hc) | hc) | hc
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hc
      exact (isClassical_copyBlockCodes (Or.inl (by omega)) (by omega) (by omega) g hg).2
    · obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
      exact (F₁.wellFormed n c' hc').shift (by omega)
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hc
      exact (isClassical_copyBlockCodes (Or.inl (by omega)) (by omega) (by omega) g hg).2
    · obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
      exact (F₂.wellFormed (F₁.outLen n) c' hc').shift (by omega)
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hc
      exact (isClassical_copyBlockCodes (Or.inl (by omega)) (by omega) (by omega) g hg).2

@[simp] theorem outLen_comp (F₁ F₂ : UniformDualOracleCircuit) (n : ℕ) :
    (F₁.comp F₂).outLen n = F₂.outLen (F₁.outLen n) := by
  simp [comp]

theorem isOracleFree_comp {F₁ F₂ : UniformDualOracleCircuit}
    (h₁ : F₁.IsOracleFree) (h₂ : F₂.IsOracleFree) : (F₁.comp F₂).IsOracleFree := by
  intro n
  have hElem (gs : List GateCode) :
      DualOracleGateCode.extQueryCount (gs.map DualOracleGateCode.elem) = 0 := by
    rw [DualOracleGateCode.extQueryCount_eq_countP, List.countP_eq_zero]
    intro c hc; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hc; simp
  have hShift (o : ℕ) (cs : List DualOracleGateCode) (h : DualOracleGateCode.extQueryCount cs = 0) :
      DualOracleGateCode.extQueryCount (cs.map (DualOracleGateCode.shift o)) = 0 := by
    rw [DualOracleGateCode.extQueryCount_eq_countP, List.countP_eq_zero] at h ⊢
    intro c hc; obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
    have := h c' hc'
    cases c' <;> simp at this ⊢
  simp only [comp, DualOracleGateCode.extQueryCount_append, hElem, hShift _ _ (h₁ _),
    hShift _ _ (h₂ _)]

theorem isProofFree_comp {F₁ F₂ : UniformDualOracleCircuit}
    (h₁ : F₁.IsProofFree) (h₂ : F₂.IsProofFree) : (F₁.comp F₂).IsProofFree := by
  intro n
  have hElem (gs : List GateCode) :
      DualOracleGateCode.proofQueryCount (gs.map DualOracleGateCode.elem) = 0 := by
    rw [DualOracleGateCode.proofQueryCount_eq_countP, List.countP_eq_zero]
    intro c hc; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hc; simp
  have hShift (o : ℕ) (cs : List DualOracleGateCode)
      (h : DualOracleGateCode.proofQueryCount cs = 0) :
      DualOracleGateCode.proofQueryCount (cs.map (DualOracleGateCode.shift o)) = 0 := by
    rw [DualOracleGateCode.proofQueryCount_eq_countP, List.countP_eq_zero] at h ⊢
    intro c hc; obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
    have := h c' hc'
    cases c' <;> simp at this ⊢
  simp only [comp, DualOracleGateCode.proofQueryCount_append, hElem, hShift _ _ (h₁ _),
    hShift _ _ (h₂ _)]

theorem proofQueryCount_comp (F₁ F₂ : UniformDualOracleCircuit) (n : ℕ) :
    DualOracleGateCode.proofQueryCount ((F₁.comp F₂).gates n) =
      DualOracleGateCode.proofQueryCount (F₁.gates n) +
        DualOracleGateCode.proofQueryCount (F₂.gates (F₁.outLen n)) := by
  have hElem (gs : List GateCode) :
      DualOracleGateCode.proofQueryCount (gs.map DualOracleGateCode.elem) = 0 := by
    rw [DualOracleGateCode.proofQueryCount_eq_countP, List.countP_eq_zero]
    intro c hc; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hc; simp
  have hShift (o : ℕ) (cs : List DualOracleGateCode) :
      DualOracleGateCode.proofQueryCount (cs.map (DualOracleGateCode.shift o)) =
        DualOracleGateCode.proofQueryCount cs := by
    rw [DualOracleGateCode.proofQueryCount_eq_countP, DualOracleGateCode.proofQueryCount_eq_countP,
      List.countP_map]
    refine List.countP_congr fun c _ => ?_
    cases c <;> rfl
  simp only [comp, DualOracleGateCode.proofQueryCount_append, hElem, hShift]
  omega

/-- Deferred-measurement composition law for `F₁.comp F₂`: the output distribution equals
`F₁.outputDist O y x >>= F₂.outputDist O y`. -/
theorem outputDist_comp (F₁ F₂ : UniformDualOracleCircuit)
    (O : Set (List Bool)) (y x : List Bool) :
    (F₁.comp F₂).outputDist O y x = (F₁.outputDist O y x).bind (F₂.outputDist O y) := by
  classical
  let n := x.length
  let w₁ := F₁.width n
  let m₁ := F₁.outLen n
  let w₂ := F₂.width m₁
  let m₂ := F₂.outLen m₁
  let b₂ := n + w₁
  let outB := b₂ + w₂
  let W := outB + m₂ + 1
  have h1w : n ≤ w₁ := F₁.le_width n
  have h1o : F₁.outStart n + m₁ ≤ w₁ := F₁.out_le_width n
  have h2w : m₁ ≤ w₂ := F₂.le_width m₁
  have h2o : F₂.outStart m₁ + m₂ ≤ w₂ := F₂.out_le_width m₁
  let emb₁ : Fin w₁ ↪ Fin W := blockEmb n (by omega)
  let emb₂ : Fin w₂ ↪ Fin W := blockEmb b₂ (by omega)
  let C₁ : Circuit w₁ := DualOracleGateCode.toCircuit w₁ O y (F₁.gates n)
  let C₂ : Circuit w₂ := DualOracleGateCode.toCircuit w₂ O y (F₂.gates m₁)
  have hc1_cl : GateCode.IsClassical W (copyBlockCodes 0 n n) :=
    isClassical_copyBlockCodes (Or.inl (by omega)) (by omega) (by omega)
  let prep2Gs := copyBlockCodes (n + F₁.outStart n) b₂ m₁
  have hprep2_cl : GateCode.IsClassical W prep2Gs :=
    isClassical_copyBlockCodes (Or.inl (by omega)) (by omega) (by omega)
  let outGs := copyBlockCodes (b₂ + F₂.outStart m₁) outB m₂
  have hout_cl : GateCode.IsClassical W outGs :=
    isClassical_copyBlockCodes (Or.inl (by omega)) (by omega) (by omega)
  let X₁ := GateCode.classicalRun (copyBlockCodes 0 n n) (inputState W x)
  have hX₁_eq : X₁ = glue emb₁ (inputState w₁ x) (inputState W x) := by
    apply funext_readBit
    intro p
    rw [readBit_classicalRun_copyBlockCodes (Or.inl (by omega)) (by omega) (by omega)]
    by_cases hp : n ≤ p ∧ p < n + w₁
    · have hfin : (⟨p, by omega⟩ : Fin W) = emb₁ ⟨p - n, by omega⟩ := by
        ext; simp [emb₁, blockEmb_apply_val]; omega
      conv_rhs => rw [readBit_of_lt _ (show p < W by omega), hfin, glue_apply_emb]
      change _ = x.getD (p - n) false
      by_cases hp2 : p < n + n
      · rw [ite_eq_left ⟨hp.1, hp2⟩, readBit_inputState_of_le (show x.length ≤ p by omega),
          Bool.false_xor, Nat.zero_add, readBit_inputState (show x.length ≤ W by omega)]
      · rw [ite_eq_right (by omega), readBit_inputState_of_le (show x.length ≤ p by omega)]
        symm
        exact List.getD_eq_default _ _ (by dsimp only [n] at *; omega)
    · rw [ite_eq_right (by omega), GateCode.readBit_glue_of_forall_ne emb₁ _ _ fun i => by
        simp only [emb₁, blockEmb_apply_val]; omega]
  let ψ₁ := F₁.runState O y x
  have hstage1 : Circuit.eval (DualOracleGateCode.toCircuit W O y
      ((copyBlockCodes 0 n n).map .elem ++ (F₁.gates n).map (DualOracleGateCode.shift n)))
      (ket (inputState W x)) = embedState emb₁ (inputState W x) ψ₁ := by
    rw [DualOracleGateCode.toCircuit_append, DualOracleGateCode.toCircuit_map_elem,
      Circuit.eval_append, Circuit.eval_ofCodes_ket hc1_cl, show GateCode.classicalRun _ _ = X₁ from
        rfl, hX₁_eq, ← embedState_ket,
      DualOracleGateCode.eval_toCircuit_map_shift (show n + w₁ ≤ W by omega) O y (F₁.wellFormed n),
      Circuit.eval_mapWires_embedState]
    rfl
  let baseZ (z₁ : Fin w₁ → Bool) : Fin W → Bool := glue emb₁ z₁ (inputState W x)
  have hprep2_action (z₁ : Fin w₁ → Bool) :
      GateCode.classicalRun prep2Gs (baseZ z₁) =
        glue emb₂ (inputState w₂ (F₁.readout n z₁)) (baseZ z₁) := by
    have hbase_mid (j : ℕ) (hj : j < w₁) : readBit (baseZ z₁) (n + j) = z₁ ⟨j, hj⟩ := by
      rw [readBit_of_lt _ (by omega),
        show (⟨n + j, by omega⟩ : Fin W) = emb₁ ⟨j, hj⟩ from Fin.ext (by simp [emb₁]; omega)]
      exact glue_apply_emb emb₁ z₁ (inputState W x) ⟨j, hj⟩
    have hbase_hi (p : ℕ) (hp : b₂ ≤ p) : readBit (baseZ z₁) p = false := by
      rw [GateCode.readBit_glue_of_forall_ne emb₁ _ _ fun i => by
        simp only [emb₁, blockEmb_apply_val]; omega,
        readBit_inputState_of_le (show x.length ≤ p by omega)]
    apply funext_readBit
    intro p
    rw [readBit_classicalRun_copyBlockCodes (Or.inl (by omega)) (by omega) (by omega)]
    by_cases hp : b₂ ≤ p ∧ p < b₂ + w₂
    · have hfin : (⟨p, by omega⟩ : Fin W) = emb₂ ⟨p - b₂, by omega⟩ := by
        ext; simp [emb₂, blockEmb_apply_val]; omega
      conv_rhs => rw [readBit_of_lt _ (show p < W by omega), hfin, glue_apply_emb]
      change _ = (F₁.readout n z₁).getD (p - b₂) false
      by_cases h1 : p < b₂ + m₁
      · rw [ite_eq_left ⟨hp.1, h1⟩, hbase_hi p hp.1, Bool.false_xor,
          show n + F₁.outStart n + (p - b₂) = n + (F₁.outStart n + (p - b₂)) by omega,
          hbase_mid _ (by omega)]
        simp only [readout_eq_ofFn, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
        rw [dite_eq_left (show p - b₂ < m₁ by omega), Option.getD_some]
      · rw [ite_eq_right (by omega), hbase_hi p hp.1]
        symm
        exact List.getD_eq_default _ _ (by simp only [length_readout]; dsimp only [m₁] at *; omega)
    · rw [ite_eq_right (by omega), GateCode.readBit_glue_of_forall_ne emb₂ _ _ fun i => by
        simp only [emb₂, blockEmb_apply_val]; omega]
  have hstage2 : Circuit.eval (DualOracleGateCode.toCircuit W O y
      ((copyBlockCodes 0 n n).map .elem ++ (F₁.gates n).map (DualOracleGateCode.shift n) ++
        prep2Gs.map .elem ++ (F₂.gates m₁).map (DualOracleGateCode.shift b₂)))
      (ket (inputState W x)) =
      ∑ z₁ : Fin w₁ → Bool, ψ₁.ofLp z₁ •
        embedState emb₂ (baseZ z₁) (Circuit.run C₂ (inputState w₂ (F₁.readout n z₁))) := by
    rw [DualOracleGateCode.toCircuit_append, DualOracleGateCode.toCircuit_append,
      DualOracleGateCode.toCircuit_map_elem, Circuit.eval_append, Circuit.eval_append,
      DualOracleGateCode.eval_toCircuit_map_shift (show b₂ + w₂ ≤ W by omega) O y
        (F₂.wellFormed m₁),
      hstage1, embedState_eq_sum, map_sum, map_sum]
    refine sum_congr rfl fun z₁ _ => ?_
    rw [map_smul, map_smul, Circuit.eval_ofCodes_ket hprep2_cl, hprep2_action z₁,
      ← embedState_ket, Circuit.eval_mapWires_embedState]
    rfl
  have hout_action (z₁ : Fin w₁ → Bool) (z₂ : Fin w₂ → Bool) :
      (F₁.comp F₂).readout n (GateCode.classicalRun outGs (glue emb₂ z₂ (baseZ z₁))) =
        F₂.readout m₁ z₂ := by
    set Y := glue emb₂ z₂ (baseZ z₁)
    have hY_hi (p : ℕ) (hp : outB ≤ p) : readBit Y p = false := by
      rw [GateCode.readBit_glue_of_forall_ne emb₂ _ _ fun i => by
        simp only [emb₂, blockEmb_apply_val]; omega,
        GateCode.readBit_glue_of_forall_ne emb₁ _ _ fun i => by
          simp only [emb₁, blockEmb_apply_val]; omega,
        readBit_inputState_of_le (show x.length ≤ p by omega)]
    have hY_2 (j : ℕ) (hj : j < w₂) : readBit Y (b₂ + j) = z₂ ⟨j, hj⟩ := by
      rw [readBit_of_lt _ (by omega),
        show (⟨b₂ + j, by omega⟩ : Fin W) = emb₂ ⟨j, hj⟩ from Fin.ext (by simp [emb₂]; omega)]
      exact glue_apply_emb emb₂ z₂ (baseZ z₁) ⟨j, hj⟩
    apply List.ext_getElem (by simp [comp, m₁])
    intro idx h1 h2
    have hidx : idx < m₂ := by simpa [m₂] using h2
    simp only [readout_eq_ofFn, comp, List.getElem_ofFn]
    rw [← readBit_fin (GateCode.classicalRun outGs Y),
      readBit_classicalRun_copyBlockCodes (Or.inl (by omega)) (by omega) (by omega)]
    have hbound : outB ≤ outB + idx ∧ outB + idx < outB + m₂ := by omega
    change (if outB ≤ outB + idx ∧ outB + idx < outB + m₂ then
      readBit Y (outB + idx) ^^ readBit Y (b₂ + F₂.outStart m₁ + (outB + idx - outB))
      else readBit Y (outB + idx)) = _
    rw [ite_eq_left hbound, hY_hi _ (by omega), Bool.false_xor, Nat.add_sub_cancel_left,
      show b₂ + F₂.outStart m₁ + idx = b₂ + (F₂.outStart m₁ + idx) by omega,
      hY_2 _ (by omega)]
  refine PMF.ext fun word => ?_
  rw [outputDist_eq_measureOut, measureOut_eq_ofReal_measureProb, PMF.bind_apply]
  have hrun_full : ((F₁.comp F₂).runState O y x : Qubits W) =
      Circuit.eval (Circuit.ofCodes W outGs)
        (∑ z₁ : Fin w₁ → Bool, ψ₁.ofLp z₁ •
          embedState emb₂ (baseZ z₁) (Circuit.run C₂ (inputState w₂ (F₁.readout n z₁)))) := by
    rw [runState_eq_run]; unfold comp
    rw [DualOracleGateCode.toCircuit_append, DualOracleGateCode.toCircuit_map_elem,
      Circuit.run, Circuit.eval_append, hstage2]
  let S_word : Finset (Fin W → Bool) :=
    univ.filter fun w' : Fin W → Bool => (F₁.comp F₂).readout n w' = word
  have hmp : measureProb ((F₁.comp F₂).runState O y x)
      {a | (F₁.comp F₂).readout x.length a = word} =
      measureProb (ι := Fin W → Bool) ((F₁.comp F₂).runState O y x) S_word := by
    dsimp only [measureProb]
    refine sum_congr ?_ fun _ _ => rfl
    have hfilt (s : Finset (Fin W → Bool)) {p q : (Fin W → Bool) → Prop}
        {d1 : DecidablePred p} {d2 : DecidablePred q} (h : ∀ a, p a ↔ q a) :
        @Finset.filter _ p d1 s = @Finset.filter _ q d2 s := by
      ext a
      simp only [@Finset.mem_filter _ p d1 s a, @Finset.mem_filter _ q d2 s a, h a]
    exact hfilt _ fun _ => Iff.rfl
  rw [hmp, hrun_full, Circuit.measureProb_eval_ofCodes hout_cl]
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
    (Circuit.run C₂ (inputState w₂ (F₁.readout n z₁))).ofLp z₂
  let gMap : (Fin w₁ → Bool) × (Fin w₂ → Bool) → Fin W → Bool :=
    fun p => glue emb₂ p.2 (baseZ p.1)
  have hstate_sum :
      (∑ z₁ : Fin w₁ → Bool, ψ₁.ofLp z₁ •
        embedState emb₂ (baseZ z₁) (Circuit.run C₂ (inputState w₂ (F₁.readout n z₁)))) =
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
        if F₂.readout m₁ z₂ = word then ‖ψ₁.ofLp z₁‖ ^ 2 * ‖a₂ z₁ z₂‖ ^ 2 else 0 := by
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
  -- Group `z₁` by its readout `v : Fin m₁ → Bool`
  have hgroup : (∑ z₁ : Fin w₁ → Bool, ∑ z₂ : Fin w₂ → Bool,
      if F₂.readout m₁ z₂ = word then ‖ψ₁.ofLp z₁‖ ^ 2 * ‖a₂ z₁ z₂‖ ^ 2 else 0) =
      ∑ v : Fin m₁ → Bool,
        measureProb ψ₁ (univ.filter fun z₁ : Fin w₁ → Bool => F₁.readout n z₁ = List.ofFn v) *
          measureProb (F₂.runState O y (List.ofFn v))
            (univ.filter fun z₂ => F₂.readout (List.ofFn v).length z₂ = word) := by
    rw [← sum_fiberwise univ (fun z₁ : Fin w₁ → Bool =>
      (fun i : Fin m₁ => z₁ ⟨F₁.outStart n + i.1, by omega⟩))]
    refine sum_congr rfl fun v _ => ?_
    have hv_len : (List.ofFn v).length = m₁ := List.length_ofFn
    have hcongr : ∑ z₁ ∈ univ.filter (fun z₁ : Fin w₁ → Bool =>
          (fun i : Fin m₁ => z₁ ⟨F₁.outStart n + i.1, by omega⟩) = v),
        ∑ z₂ : Fin w₂ → Bool,
          (if F₂.readout m₁ z₂ = word then ‖ψ₁.ofLp z₁‖ ^ 2 * ‖a₂ z₁ z₂‖ ^ 2 else 0) =
        (∑ z₁ ∈ univ.filter (fun z₁ : Fin w₁ → Bool =>
          (fun i : Fin m₁ => z₁ ⟨F₁.outStart n + i.1, by omega⟩) = v), ‖ψ₁.ofLp z₁‖ ^ 2) *
          (∑ z₂ : Fin w₂ → Bool,
            if F₂.readout m₁ z₂ = word then
              ‖(Circuit.run C₂ (inputState w₂ (List.ofFn v))).ofLp z₂‖ ^ 2 else 0) := by
      rw [sum_mul]
      refine sum_congr rfl fun z₁ hz₁ => ?_
      have hrz : F₁.readout n z₁ = List.ofFn v := by
        rw [readout_eq_ofFn, (mem_filter.mp hz₁).2]
      rw [mul_sum]
      refine sum_congr rfl fun z₂ _ => ?_
      by_cases hw : F₂.readout m₁ z₂ = word <;> simp [hw, a₂, hrz]
    rw [hcongr]
    congr 1
    · rw [measureProb]
      refine sum_congr ?_ fun _ _ => rfl
      have hfilt (s : Finset (Fin w₁ → Bool)) {p q : (Fin w₁ → Bool) → Prop}
          {d1 : DecidablePred p} {d2 : DecidablePred q} (h : ∀ a, p a ↔ q a) :
          @Finset.filter _ p d1 s = @Finset.filter _ q d2 s := by
        ext a; simp only [@Finset.mem_filter _ p d1 s a, @Finset.mem_filter _ q d2 s a, h a]
      exact hfilt _ fun z₁ =>
        ⟨fun h => by rw [readout_eq_ofFn, h], fun h => List.ofFn_injective h⟩
    · have hcast : ∀ (k : ℕ) (hk : k = m₁),
          (∑ z₂ : Fin (F₂.width k) → Bool,
            if F₂.readout k z₂ = word then
              ‖(Circuit.run (DualOracleGateCode.toCircuit (F₂.width k) O y (F₂.gates k))
                (inputState (F₂.width k) (List.ofFn v))).ofLp z₂‖ ^ 2 else 0) =
          ∑ z₂ : Fin w₂ → Bool,
            if F₂.readout m₁ z₂ = word then
              ‖(Circuit.run C₂ (inputState w₂ (List.ofFn v))).ofLp z₂‖ ^ 2 else 0 := by
        rintro _ rfl; rfl
      rw [measureProb, sum_filter, ← hcast (List.ofFn v).length hv_len]
      refine sum_congr rfl fun z₂ _ => ?_
      by_cases h : F₂.readout (List.ofFn v).length z₂ = word
      · simp only [ite_eq_left h, runState_eq_run]
      · simp only [ite_eq_right h]
  rw [hgroup, ENNReal.ofReal_sum_of_nonneg fun _ _ =>
    mul_nonneg (measureProb_nonneg _ _) (measureProb_nonneg _ _)]
  rw [tsum_eq_sum (s := univ.image (fun v : Fin m₁ → Bool => List.ofFn v))]
  · rw [sum_image fun v₁ _ v₂ _ h => List.ofFn_injective h]
    refine sum_congr rfl fun v _ => ?_
    rw [ENNReal.ofReal_mul (measureProb_nonneg _ _), outputDist_eq_measureOut,
      outputDist_eq_measureOut,
      measureOut_eq_ofReal_measureProb, measureOut_eq_ofReal_measureProb]
  · intro a ha
    by_cases hmem : a ∈ (F₁.outputDist O y x).support
    · exfalso
      have hlen : a.length = m₁ := F₁.length_of_mem_support_outputDist O y x hmem
      exact ha (mem_image.mpr ⟨fun i => a[i.1]'(by omega), mem_univ _,
        List.ext_getElem (by simp [hlen]) fun i hi _ => by simp⟩)
    · rw [(PMF.apply_eq_zero_iff _ _).mpr hmem, zero_mul]

/-- Acceptance probability of sequential composition `F₁.comp F₂`. -/
theorem acceptProb_comp (F₁ F₂ : UniformDualOracleCircuit)
    (hpos : ∀ n, 0 < F₂.outLen n) (O : Set (List Bool)) (y x : List Bool) :
    (F₁.comp F₂).acceptProb O y x =
      ∑' r : List Bool, (F₁.outputDist O y x r).toReal * F₂.acceptProb O y r := by
  classical
  rw [acceptProb_eq_tsum_outputDist (F₁.comp F₂) O y x (hpos _), outputDist_comp]
  have hfin₁ : Set.Finite (F₁.outputDist O y x).support := by
    refine Set.Finite.subset ((Set.finite_univ (α := Fin (F₁.outLen x.length) → Bool)).image
      List.ofFn) fun r hr => ?_
    have hlen := F₁.length_of_mem_support_outputDist O y x hr
    exact ⟨fun i => r[i.1]'(by omega), Set.mem_univ _,
      List.ext_getElem (by simp [hlen]) fun i hi _ => by simp⟩
  have hfin₂ (r : List Bool) : Set.Finite (F₂.outputDist O y r).support := by
    refine Set.Finite.subset ((Set.finite_univ (α := Fin (F₂.outLen r.length) → Bool)).image
      List.ofFn) fun s hs => ?_
    have hlen := F₂.length_of_mem_support_outputDist O y r hs
    exact ⟨fun i => s[i.1]'(by omega), Set.mem_univ _,
      List.ext_getElem (by simp [hlen]) fun i hi _ => by simp⟩
  let S₂ : Finset (List Bool) := hfin₁.toFinset.biUnion fun r => (hfin₂ r).toFinset
  rw [tsum_eq_sum (s := S₂)]
  · rw [tsum_eq_sum (s := hfin₁.toFinset)]
    · have hexpand (s : List Bool) :
          (((F₁.outputDist O y x).bind (F₂.outputDist O y)) s).toReal =
            ∑ r ∈ hfin₁.toFinset,
              (F₁.outputDist O y x r).toReal * (F₂.outputDist O y r s).toReal := by
        rw [PMF.bind_apply, tsum_eq_sum (s := hfin₁.toFinset)]
        · rw [ENNReal.toReal_sum fun r _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
            (PMF.apply_ne_top _ _)]
          exact sum_congr rfl fun r _ => ENNReal.toReal_mul
        · intro r hr
          rw [(PMF.apply_eq_zero_iff _ _).mpr fun h => hr (hfin₁.mem_toFinset.mpr h), zero_mul]
      simp_rw [hexpand]
      have hpush (s : List Bool) :
          (if s.headD false = true then
            ∑ r ∈ hfin₁.toFinset,
              (F₁.outputDist O y x r).toReal * (F₂.outputDist O y r s).toReal
          else 0) =
          ∑ r ∈ hfin₁.toFinset,
            (F₁.outputDist O y x r).toReal *
              (if s.headD false = true then (F₂.outputDist O y r s).toReal else 0) := by
        by_cases hs : s.headD false = true
        · simp only [ite_eq_left hs]
        · simp only [ite_eq_right hs, mul_zero, sum_const_zero]
      simp_rw [hpush]
      rw [sum_comm]
      refine sum_congr rfl fun r hr => ?_
      rw [← mul_sum, acceptProb_eq_tsum_outputDist F₂ O y r (hpos _), tsum_eq_sum (s := S₂)]
      intro s hs
      have h0 : F₂.outputDist O y r s = 0 :=
        (PMF.apply_eq_zero_iff _ _).mpr fun h =>
          hs (mem_biUnion.mpr ⟨r, hr, (hfin₂ r).mem_toFinset.mpr h⟩)
      simp [h0]
    · intro r hr
      rw [(PMF.apply_eq_zero_iff _ _).mpr fun h => hr (hfin₁.mem_toFinset.mpr h),
        ENNReal.toReal_zero, zero_mul]
  · intro s hs
    have h0 : ((F₁.outputDist O y x).bind (F₂.outputDist O y)) s = 0 := by
      rw [PMF.bind_apply, tsum_eq_zero_iff]
      intro r
      by_cases hr : r ∈ (F₁.outputDist O y x).support
      · have hs' : s ∉ (F₂.outputDist O y r).support := fun h =>
          hs (mem_biUnion.mpr ⟨r, hfin₁.mem_toFinset.mpr hr, (hfin₂ r).mem_toFinset.mpr h⟩)
        rw [(PMF.apply_eq_zero_iff _ _).mpr hs', mul_zero]
      · rw [(PMF.apply_eq_zero_iff _ _).mpr hr, zero_mul]
    simp [h0]

/-! ### Exact Reversible Compilation of Fixed-Length Polynomial-Time Functions -/

/-- Exact classical reversible compilation of a polynomial-time bitstring function
`f : List Bool → List Bool` whose output length depends only on input length via a unary
polynomial-time function `m : ℕ → ℕ`. -/
theorem exists_ofPolyTimeList {f : List Bool → List Bool} {m : ℕ → ℕ}
    (hf : ComputableInPolyTime f encBits encBits)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hlen : ∀ x, (f x).length = m x.length) :
    ∃ F : UniformDualOracleCircuit, F.IsOracleFree ∧ F.IsProofFree ∧
      F.outLen = m ∧ ∀ O y x, F.outputDist O y x = PMF.pure (f x) := by
  let g : List Bool × List Bool → Bool := fun p => (f p.1).getD (p.2.count true) false
  have hg : ComputableInPolyTime g (encPair encBits encBits) encBool :=
    ComputableInPolyTime.listGetDWithInput
      (ComputableInPolyTime.bitsToList.comp (hf.comp (.fst encBits encBits)))
      (ComputableInPolyTime.bitsCountWithInput (.snd encBits encBits) (.const true)) false
  obtain ⟨circuits, hcode, hcorrect⟩ := CircuitValue.exists_uniformCircuits hg
  let L (n : ℕ) : ℕ := 2 * n + 1 + m n
  let code (n : ℕ) := (circuits (L n)).code
  let bw (n : ℕ) : ℕ := L n + (code n).1.length + 1
  let outB (n : ℕ) : ℕ := n + m n * bw n
  let W (n : ℕ) : ℕ := outB n + m n + 1
  let copyPrep (n : ℕ) : List GateCode :=
    (List.range (m n)).flatMap fun j =>
      frameCopyCodes 0 (n + j * bw n) n ++
        (List.range j).map fun t => (false, n + j * bw n + (2 * n + 1) + t, [])
  let evalBlocks (n : ℕ) : List GateCode :=
    (List.range (m n)).flatMap fun j =>
      (Reversible.circuitCodes (L n) (code n)).map (GateCode.shift (n + j * bw n))
  let outCopy (n : ℕ) : List GateCode :=
    (List.range (m n)).map fun j => (false, outB n + j, [n + j * bw n])
  have uAdd {γ : Type} {enc : γ ↪ List Bool} {a b : γ → ℕ}
      (ha : ComputableInPolyTime a enc encUnary) (hb : ComputableInPolyTime b enc encUnary) :
      ComputableInPolyTime (fun x => a x + b x) enc encUnary :=
    ComputableInPolyTime.unary_add.comp (ha.prod hb)
  have uMul {γ : Type} {enc : γ ↪ List Bool} {a b : γ → ℕ}
      (ha : ComputableInPolyTime a enc encUnary) (hb : ComputableInPolyTime b enc encUnary) :
      ComputableInPolyTime (fun x => a x * b x) enc encUnary :=
    ComputableInPolyTime.unary_mul.comp (ha.prod hb)
  have hL : ComputableInPolyTime L encUnary encUnary :=
    uAdd (uAdd (uMul (.const 2) .id') (.const 1)) hm
  have hcode' : ComputableInPolyTime code encUnary Cslib.Circuits.Boolean.encCode :=
    hcode.comp hL
  have hcode1_len : ComputableInPolyTime (fun n => (code n).1.length) encUnary encUnary :=
    (ComputableInPolyTime.length
      (Cslib.Circuits.Circuit.encGate Cslib.Circuits.Boolean.encOp)).comp
      ((ComputableInPolyTime.fst _ _).comp hcode')
  have hbw : ComputableInPolyTime bw encUnary encUnary :=
    uAdd (uAdd hL hcode1_len) (.const 1)
  have houtB : ComputableInPolyTime outB encUnary encUnary :=
    uAdd ComputableInPolyTime.id' (uMul hm hbw)
  have hW : ComputableInPolyTime W encUnary encUnary :=
    uAdd (uAdd houtB hm) (.const 1)
  have hrev : ComputableInPolyTime (fun n => Reversible.circuitCodes (L n) (code n))
      encUnary (encList encGateCode) :=
    Reversible.computableInPolyTime_circuitCodes hL hcode'
  have hcopy_pt : ComputableInPolyTime copyPrep encUnary (encList encGateCode) := by
    dsimp only [copyPrep]
    refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hm) ?_
    have hbw_p : ComputableInPolyTime (fun p : ℕ × ℕ => bw p.1)
        (encPair encUnary encUnary) encUnary := hbw.comp (.fst encUnary encUnary)
    have hdst : ComputableInPolyTime (fun p : ℕ × ℕ => p.1 + p.2 * bw p.1)
        (encPair encUnary encUnary) encUnary :=
      uAdd (.fst encUnary encUnary) (uMul (.snd encUnary encUnary) hbw_p)
    have hfc : ComputableInPolyTime
        (fun p : ℕ × ℕ => frameCopyCodes 0 (p.1 + p.2 * bw p.1) p.1)
        (encPair encUnary encUnary) (encList encGateCode) :=
      computableInPolyTime_frameCopyCodes (.const 0) hdst (.fst encUnary encUnary)
    have htag : ComputableInPolyTime
        (fun p : ℕ × ℕ => (List.range p.2).map fun t =>
          ((false, p.1 + p.2 * bw p.1 + (2 * p.1 + 1) + t, []) : GateCode))
        (encPair encUnary encUnary) (encList encGateCode) := by
      have hbase : ComputableInPolyTime (fun p : ℕ × ℕ => p.1 + p.2 * bw p.1 + (2 * p.1 + 1))
          (encPair encUnary encUnary) encUnary :=
        uAdd hdst (uAdd (uMul (.const 2) (.fst encUnary encUnary)) (.const 1))
      refine ComputableInPolyTime.mapWithInput
        (ComputableInPolyTime.range.comp (.snd encUnary encUnary)) ?_
      have htarget : ComputableInPolyTime
          (fun q : (ℕ × ℕ) × ℕ => q.1.1 + q.1.2 * bw q.1.1 + (2 * q.1.1 + 1) + q.2)
          (encPair (encPair encUnary encUnary) encUnary) encUnary :=
        uAdd (hbase.comp (.fst _ _)) (.snd _ _)
      exact (ComputableInPolyTime.const false).prod (htarget.prod (.const ([] : List ℕ)))
    exact (ComputableInPolyTime.listAppend encGateCode).comp (hfc.prod htag)
  have heval_pt : ComputableInPolyTime evalBlocks encUnary (encList encGateCode) := by
    dsimp only [evalBlocks]
    refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hm) ?_
    have hshift : ∀ o : ℕ, GateCode.shift o = fun c => (c.1, c.2.1 + o, c.2.2.map (· + o)) :=
      fun _ => rfl
    simp only [hshift]
    have hbw_p : ComputableInPolyTime (fun p : ℕ × ℕ => bw p.1)
        (encPair encUnary encUnary) encUnary := hbw.comp (.fst encUnary encUnary)
    have hoff : ComputableInPolyTime (fun p : ℕ × ℕ => p.1 + p.2 * bw p.1)
        (encPair encUnary encUnary) encUnary :=
      uAdd (.fst encUnary encUnary) (uMul (.snd encUnary encUnary) hbw_p)
    refine ComputableInPolyTime.mapWithInput (hrev.comp (.fst encUnary encUnary)) ?_
    have h1 : ComputableInPolyTime (fun q : (ℕ × ℕ) × GateCode => q.2.1)
        (encPair (encPair encUnary encUnary) encGateCode) encBool :=
      (ComputableInPolyTime.fst _ _).comp (.snd _ _)
    have h2 : ComputableInPolyTime
        (fun q : (ℕ × ℕ) × GateCode => q.2.2.1 + (q.1.1 + q.1.2 * bw q.1.1))
        (encPair (encPair encUnary encUnary) encGateCode) encUnary :=
      uAdd ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp (.snd _ _)))
        (hoff.comp (.fst _ _))
    have h3 : ComputableInPolyTime
        (fun q : (ℕ × ℕ) × GateCode => q.2.2.2.map (· + (q.1.1 + q.1.2 * bw q.1.1)))
        (encPair (encPair encUnary encUnary) encGateCode) (encList encUnary) :=
      ComputableInPolyTime.mapWithInput
        ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp (.snd _ _)))
        (uAdd (.snd _ _) (hoff.comp ((ComputableInPolyTime.fst _ _).comp (.fst _ _))))
    exact h1.prod (h2.prod h3)
  have hout_pt : ComputableInPolyTime outCopy encUnary (encList encGateCode) := by
    dsimp only [outCopy]
    refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hm) ?_
    have ht : ComputableInPolyTime (fun p : ℕ × ℕ => outB p.1 + p.2)
        (encPair encUnary encUnary) encUnary :=
      uAdd (houtB.comp (.fst _ _)) (.snd _ _)
    have hc : ComputableInPolyTime (fun p : ℕ × ℕ => [p.1 + p.2 * bw p.1])
        (encPair encUnary encUnary) (encList encUnary) :=
      (ComputableInPolyTime.cons encUnary).comp
        ((uAdd (.fst _ _) (uMul (.snd _ _) (hbw.comp (.fst _ _)))).prod (.const []))
    exact (ComputableInPolyTime.const false).prod (ht.prod hc)
  have hbl (n j : ℕ) (hj : j < m n) : n + j * bw n + bw n ≤ outB n := by
    have : (j + 1) * bw n ≤ m n * bw n := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at this
    dsimp only [outB]; omega
  have hcopy_cl (n : ℕ) : GateCode.IsClassical (W n) (copyPrep n) := by
    refine GateCode.IsClassical.flatMap fun j hj => ?_
    have hj' := List.mem_range.mp hj
    have := hbl n j hj'
    have hle_bw : 2 * n + 1 ≤ bw n := by dsimp only [bw, L]; omega
    have hle_W : n + j * bw n + (2 * n + 1) ≤ W n := by dsimp only [W] at *; omega
    have hn_W : 0 + n ≤ W n := by dsimp only [W, outB]; omega
    refine GateCode.IsClassical.append.mpr
      ⟨isClassical_frameCopyCodes (Or.inl (by omega)) hn_W hle_W, fun g hg => ?_⟩
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hg
    have ht' := List.mem_range.mp ht
    have hlt_bw : 2 * n + 1 + t < bw n := by dsimp only [bw, L]; omega
    exact ⟨rfl, by simp, by simp, fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      dsimp only [W] at *; omega⟩
  have heval_cl (n : ℕ) : GateCode.IsClassical (W n) (evalBlocks n) := by
    refine GateCode.IsClassical.flatMap fun j hj => ?_
    have hj' := List.mem_range.mp hj
    have := hbl n j hj'
    intro g hg
    obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg
    have hcl' := Reversible.isClassical_circuitCodes (L n) (code n) g' hg'
    exact ⟨hcl'.1, hcl'.2.shift (by dsimp only [W, bw] at *; omega)⟩
  have hout_cl (n : ℕ) : GateCode.IsClassical (W n) (outCopy n) := by
    intro g hg
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
    have hj' := List.mem_range.mp hj
    have := hbl n j hj'
    have hbw0 : 0 < bw n := by dsimp only [bw]; omega
    refine ⟨rfl, by simp, ?_, ?_⟩
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
        not_false_eq_true, and_true]; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      dsimp only [W] at *; omega
  let F : UniformDualOracleCircuit := {
    width := W
    outStart := outB
    outLen := m
    gates n := (copyPrep n ++ evalBlocks n ++ outCopy n).map DualOracleGateCode.elem
    computableInPolyTime_width := hW
    computableInPolyTime_outStart := houtB
    computableInPolyTime_outLen := hm
    computableInPolyTime_gates :=
      (ComputableInPolyTime.map (DualOracleGateCode.computableInPolyTime_elem .id')).comp
        ((ComputableInPolyTime.listAppend encGateCode).comp
          (((ComputableInPolyTime.listAppend encGateCode).comp
            (hcopy_pt.prod heval_pt)).prod hout_pt))
    le_width n := by dsimp only [W, outB]; omega
    out_le_width n := by dsimp only [W]; omega
    width_pos n := by dsimp only [W]; omega
    wellFormed n c hc := by
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hc
      simp only [List.mem_append] at hg
      rcases hg with (hg | hg) | hg
      · exact (hcopy_cl n g hg).2
      · exact (heval_cl n g hg).2
      · exact (hout_cl n g hg).2
  }
  refine ⟨F, ?_, ?_, rfl, fun O y x => ?_⟩
  · intro n
    rw [DualOracleGateCode.extQueryCount_eq_countP, List.countP_eq_zero]
    intro c hc; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hc; simp
  · intro n
    rw [DualOracleGateCode.proofQueryCount_eq_countP, List.countP_eq_zero]
    intro c hc; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hc; simp
  · let n := x.length
    have hfull_cl : GateCode.IsClassical (W n) (copyPrep n ++ evalBlocks n ++ outCopy n) :=
      GateCode.IsClassical.append.mpr
        ⟨GateCode.IsClassical.append.mpr ⟨hcopy_cl n, heval_cl n⟩, hout_cl n⟩
    have hrun : (F.runState O y x : Qubits (W n)) =
        ket (GateCode.classicalRun (copyPrep n ++ evalBlocks n ++ outCopy n)
          (inputState (W n) x)) := by
      rw [runState_eq_run]
      dsimp only [F]
      rw [DualOracleGateCode.toCircuit_map_elem]
      exact Circuit.run_ofCodes hfull_cl (inputState (W n) x)
    -- Step 1: after `copyPrep n`, each block `j` holds `inputState (bw n) (encPair (x, tag j))`
    let tag (j : ℕ) : List Bool := List.replicate j true ++ List.replicate (m n - j) false
    let u (j : ℕ) : List Bool := encPair encBits encBits (x, tag j)
    have hu_len (j : ℕ) (hj : j < m n) : (u j).length = L n := by
      simp only [u, tag, encPair_apply, encBits_apply, List.length_append, length_frame,
        List.length_replicate, L]
      dsimp only [n] at *; omega
    let X₁ := GateCode.classicalRun (copyPrep n) (inputState (W n) x)
    have hX₁_block (j : ℕ) (hj : j < m n) (k : ℕ) (hk : k < bw n) :
        readBit X₁ (n + j * bw n + k) = (u j).getD k false := by
      have hread_no : ∀ g ∈ copyPrep n, ∀ g' ∈ copyPrep n, g.target ∉ g'.controls := by
        intro g hg g' hg'
        obtain ⟨j₁, hj₁, hg⟩ := List.mem_flatMap.mp hg
        obtain ⟨j₂, hj₂, hg'⟩ := List.mem_flatMap.mp hg'
        have h1 : n ≤ g.target := by
          rcases List.mem_append.mp hg with hg | hg
          · exact (mem_frameCopyCodes_target_ge hg).trans' (by omega)
          · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hg; simp; omega
        rcases List.mem_append.mp hg' with hg' | hg'
        · intro hmem
          have := mem_frameCopyCodes_control_lt hg' hmem
          omega
        · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hg'; simp
      have h0 : readBit (inputState (W n) x) (n + j * bw n + k) = false :=
        readBit_inputState_of_le (show x.length ≤ n + j * bw n + k by omega)
      rw [show X₁ = GateCode.classicalRun (copyPrep n) (inputState (W n) x) from rfl,
        GateCode.readBit_classicalRun_of_forall_notMem (hcopy_cl n) hread_no, h0]
      dsimp only [copyPrep]
      rw [List.foldl_flatMap]
      have hblock_in (j' : ℕ) (hj' : j' < m n) (g : GateCode)
          (hg : g ∈ frameCopyCodes 0 (n + j' * bw n) n ++
            (List.range j').map fun t => (false, n + j' * bw n + (2 * n + 1) + t, [])) :
          n + j' * bw n ≤ g.target ∧ g.target < n + j' * bw n + bw n := by
        have hle_bw : 2 * n + 1 ≤ bw n := by dsimp only [bw, L]; omega
        rcases List.mem_append.mp hg with hg | hg
        · have h1 := mem_frameCopyCodes_target_ge hg
          have h2 := mem_frameCopyCodes_target_lt hg
          omega
        · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hg
          have ht' := List.mem_range.mp ht
          have hlt_bw : 2 * n + 1 + t < bw n := by dsimp only [bw, L]; omega
          simp; omega
      have hinner_ne (b : Bool) (j' : ℕ) (hj' : j' < m n) (hne : j' ≠ j) :
          (frameCopyCodes 0 (n + j' * bw n) n ++
            (List.range j').map fun t => (false, n + j' * bw n + (2 * n + 1) + t, [])).foldl
              (fun (acc : Bool) (g : GateCode) =>
                acc ^^ (decide (n + j * bw n + k = g.target) &&
                  g.controls.all (readBit (inputState (W n) x)))) b = b := by
        have hnone : ∀ g ∈ frameCopyCodes 0 (n + j' * bw n) n ++
            (List.range j').map fun t => (false, n + j' * bw n + (2 * n + 1) + t, []),
            n + j * bw n + k ≠ g.target := by
          intro g hg heq
          have ⟨hlo, hhi⟩ := hblock_in j' hj' g hg
          have : k + j * bw n = (g.target - (n + j' * bw n)) + j' * bw n := by omega
          exact hne (Nat.eq_of_add_mul_eq hk (by omega) this).2.symm
        generalize hl : (frameCopyCodes 0 (n + j' * bw n) n ++
            (List.range j').map fun t =>
              (false, n + j' * bw n + (2 * n + 1) + t, [])) = l at hnone ⊢
        clear hl
        induction l generalizing b with
        | nil => rfl
        | cons g gs ih =>
          simp only [List.foldl_cons, decide_eq_false (hnone g (List.mem_cons_self ..)),
            Bool.false_and, Bool.xor_false]
          exact ih b fun g' hg' => hnone g' (List.mem_cons_of_mem _ hg')
      have hstep_fold (b : Bool) :
          (List.range (m n)).foldl (fun acc j' =>
            (frameCopyCodes 0 (n + j' * bw n) n ++
              (List.range j').map fun t => (false, n + j' * bw n + (2 * n + 1) + t, [])).foldl
              (fun (acc : Bool) (g : GateCode) =>
                acc ^^ (decide (n + j * bw n + k = g.target) &&
                  g.controls.all (readBit (inputState (W n) x)))) acc) b =
          (frameCopyCodes 0 (n + j * bw n) n ++
            (List.range j).map fun t => (false, n + j * bw n + (2 * n + 1) + t, [])).foldl
            (fun (acc : Bool) (g : GateCode) =>
              acc ^^ (decide (n + j * bw n + k = g.target) &&
                g.controls.all (readBit (inputState (W n) x)))) b := by
        have hsplit : List.range (m n) = List.range j ++ j :: (List.range (m n - j - 1)).map
            (· + (j + 1)) := by
          conv_lhs => rw [show m n = (j + 1) + (m n - j - 1) by omega]
          rw [List.range_add, List.range_succ, List.append_assoc, List.singleton_append]
          congr 2
          exact List.map_congr_left fun t _ => Nat.add_comm _ _
        rw [hsplit, List.foldl_append, List.foldl_cons]
        have hleft : ∀ (l : List ℕ) (acc : Bool), (∀ j' ∈ l, j' < m n ∧ j' ≠ j) →
            l.foldl (fun acc j' =>
              (frameCopyCodes 0 (n + j' * bw n) n ++
                (List.range j').map fun t => (false, n + j' * bw n + (2 * n + 1) + t, [])).foldl
                (fun (acc : Bool) (g : GateCode) =>
                  acc ^^ (decide (n + j * bw n + k = g.target) &&
                    g.controls.all (readBit (inputState (W n) x)))) acc) acc = acc := by
          intro l
          induction l with
          | nil => intro acc _; rfl
          | cons a l ih =>
            intro acc hl
            have ⟨ha1, ha2⟩ := hl a (List.mem_cons_self ..)
            simp only [List.foldl_cons, hinner_ne acc a ha1 ha2]
            exact ih acc fun j' hj' => hl j' (List.mem_cons_of_mem _ hj')
        rw [hleft (List.range j) b fun j' hj' => ⟨by have := List.mem_range.mp hj'; omega,
            by have := List.mem_range.mp hj'; omega⟩,
          hleft ((List.range (m n - j - 1)).map (· + (j + 1))) _ fun j' hj' => by
            obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hj'
            have := List.mem_range.mp ht; omega]
      rw [hstep_fold, List.foldl_append]
      -- Compute the two sub-folds on block `j`
      have hsub1 : (frameCopyCodes 0 (n + j * bw n) n).foldl
          (fun (acc : Bool) (g : GateCode) => acc ^^ (decide (n + j * bw n + k = g.target) &&
            g.controls.all (readBit (inputState (W n) x)))) false =
          if k < 2 * n + 1 then (frame x).getD k false else false := by
        have hle_bw : 2 * n + 1 ≤ bw n := by dsimp only [bw, L]; omega
        have hle_W : n + j * bw n + (2 * n + 1) ≤ W n := by
          have := hbl n j hj; dsimp only [W] at *; omega
        have hn_W : 0 + n ≤ W n := by dsimp only [W, outB]; omega
        have hfc := readBit_classicalRun_frameCopyCodes (W := W n) (src := 0)
          (dst := n + j * bw n) (len := n) (Or.inl (by omega)) hn_W hle_W
          (inputState (W n) x)
          (fun t _ => readBit_inputState_of_le (show x.length ≤ n + j * bw n + t by omega))
          (n + j * bw n + k)
        have hfc_cl : GateCode.IsClassical (W n) (frameCopyCodes 0 (n + j * bw n) n) :=
          isClassical_frameCopyCodes (Or.inl (by omega)) hn_W hle_W
        have hfc_no : ∀ g ∈ frameCopyCodes 0 (n + j * bw n) n,
            ∀ g' ∈ frameCopyCodes 0 (n + j * bw n) n, g.target ∉ g'.controls := by
          intro g hg g' hg' hmem
          have := mem_frameCopyCodes_target_ge hg
          have := mem_frameCopyCodes_control_lt hg' hmem
          omega
        rw [GateCode.readBit_classicalRun_of_forall_notMem hfc_cl hfc_no, h0] at hfc
        have hlist : (List.range n).map (fun i => readBit (inputState (W n) x) (0 + i)) = x := by
          apply List.ext_getElem (by simp [n])
          intro i hi₁ hi₂
          simp [readBit_inputState (show x.length ≤ W n by dsimp only [W, outB]; omega), hi₂]
        rw [hlist, Nat.add_sub_cancel_left] at hfc
        by_cases hk1 : k < 2 * n + 1
        · simpa [hk1, show k ≤ 2 * n by omega, h0] using hfc
        · simpa [hk1, show ¬ k ≤ 2 * n by omega, h0] using hfc
      rw [hsub1, List.foldl_map]
      have hsub2 (acc : Bool) :
          (List.range j).foldl (fun acc t =>
            acc ^^ (decide (n + j * bw n + k =
              GateCode.target (false, n + j * bw n + (2 * n + 1) + t, [])) &&
              (GateCode.controls (false, n + j * bw n + (2 * n + 1) + t, [])).all
                (readBit (inputState (W n) x)))) acc =
          (acc ^^ decide (2 * n + 1 ≤ k ∧ k < 2 * n + 1 + j)) := by
        by_cases hk2 : 2 * n + 1 ≤ k ∧ k < 2 * n + 1 + j
        · rw [GateCode.foldl_xor_range j (k - (2 * n + 1)) _ _ fun t _ hne => by
            simp only [GateCode.target_mk, GateCode.controls_mk, List.all_nil, Bool.and_true]
            simp [show n + j * bw n + k ≠ n + j * bw n + (2 * n + 1) + t by omega]]
          have hlt : k - (2 * n + 1) < j := by omega
          have heq : n + j * bw n + k = n + j * bw n + (2 * n + 1) + (k - (2 * n + 1)) := by omega
          rw [decide_eq_true hlt, GateCode.target_mk, GateCode.controls_mk, List.all_nil,
            Bool.and_true, decide_eq_true heq, decide_eq_true hk2, Bool.true_and]
        · rw [GateCode.foldl_xor_range j j _ _ fun t ht _ => by
            simp only [GateCode.target_mk, GateCode.controls_mk, List.all_nil, Bool.and_true]
            simp [show n + j * bw n + k ≠ n + j * bw n + (2 * n + 1) + t by omega]]
          rw [decide_eq_false (lt_irrefl j), Bool.false_and, decide_eq_false hk2]
      rw [hsub2]
      dsimp only [u, tag]
      rw [encPair_apply, encBits_apply, encBits_apply]
      dsimp only
      by_cases hk1 : k < 2 * n + 1
      · have hk2 : ¬ (2 * n + 1 ≤ k ∧ k < 2 * n + 1 + j) := by omega
        rw [ite_eq_left hk1, decide_eq_false hk2, Bool.xor_false,
          List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_append_left (by rw [length_frame]; omega)]
      · rw [ite_eq_right hk1, Bool.false_xor, List.getD_eq_getElem?_getD,
          List.getElem?_append_right (by rw [length_frame]; omega),
          length_frame]
        by_cases hk2 : k < 2 * n + 1 + j
        · have hcond : 2 * n + 1 ≤ k ∧ k < 2 * n + 1 + j := by omega
          rw [decide_eq_true hcond,
            List.getElem?_append_left (by simp only [List.length_replicate]; omega),
            List.getElem?_replicate, ite_eq_left (by omega), Option.getD_some]
        · have hcond : ¬ (2 * n + 1 ≤ k ∧ k < 2 * n + 1 + j) := by omega
          rw [decide_eq_false hcond,
            List.getElem?_append_right (by simp only [List.length_replicate]; omega),
            List.length_replicate, List.getElem?_replicate]
          split_ifs <;> rfl
    have hX₁_out (j : ℕ) (hj : j < m n) : readBit X₁ (outB n + j) = false := by
      have hread_no : ∀ g ∈ copyPrep n, ∀ g' ∈ copyPrep n, g.target ∉ g'.controls := by
        intro g hg g' hg'
        obtain ⟨j₁, hj₁, hg⟩ := List.mem_flatMap.mp hg
        obtain ⟨j₂, hj₂, hg'⟩ := List.mem_flatMap.mp hg'
        have h1 : n ≤ g.target := by
          rcases List.mem_append.mp hg with hg | hg
          · exact (mem_frameCopyCodes_target_ge hg).trans' (by omega)
          · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hg; simp; omega
        rcases List.mem_append.mp hg' with hg' | hg'
        · intro hmem; have := mem_frameCopyCodes_control_lt hg' hmem; omega
        · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hg'; simp
      rw [show X₁ = GateCode.classicalRun (copyPrep n) (inputState (W n) x) from rfl,
        GateCode.readBit_classicalRun_of_forall_notMem (hcopy_cl n) hread_no,
        readBit_inputState_of_le (show x.length ≤ outB n + j by dsimp only [outB]; omega)]
      have hnone : ∀ g ∈ copyPrep n, outB n + j ≠ g.target := by
        intro g hg heq
        obtain ⟨j', hj', hg⟩ := List.mem_flatMap.mp hg
        have hj'' := List.mem_range.mp hj'
        have := hbl n j' hj''
        have hle_bw : 2 * n + 1 ≤ bw n := by dsimp only [bw, L]; omega
        rcases List.mem_append.mp hg with hg | hg
        · have := mem_frameCopyCodes_target_lt hg; omega
        · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hg
          have := List.mem_range.mp ht
          have hlt_bw : 2 * n + 1 + t < bw n := by dsimp only [bw, L]; omega
          simp at heq; omega
      have hfold_nil : ∀ (l : List GateCode), (∀ g ∈ l, outB n + j ≠ g.target) →
          l.foldl (fun (acc : Bool) (g : GateCode) => acc ^^ (decide (outB n + j = g.target) &&
            g.controls.all (readBit (inputState (W n) x)))) false = false := by
        intro l
        induction l with
        | nil => intro _; rfl
        | cons g gs ih =>
          intro hl
          simp only [List.foldl_cons, decide_eq_false (hl g (List.mem_cons_self ..)),
            Bool.false_and, Bool.xor_false]
          exact ih fun g' hg' => hl g' (List.mem_cons_of_mem _ hg')
      exact hfold_nil _ hnone
    -- Step 2: `evalBlocks n` evaluates each block `j` classically to bit `0 = (f x).getD j false`
    let X₂ := GateCode.classicalRun (evalBlocks n) X₁
    have hX₂_bit (j : ℕ) (hj : j < m n) :
        readBit X₂ (n + j * bw n) = (f x).getD j false := by
      let C_rev := Circuit.ofCodes (bw n) (Reversible.circuitCodes (L n) (code n))
      let blk (j' : Fin (m n)) : Fin (bw n) ↪ Fin (W n) :=
        blockEmb (n + j'.1 * bw n) (by have := hbl n j'.1 j'.2; dsimp only [W]; omega)
      let blks : Fin (m n) × Fin (bw n) ↪ Fin (W n) := {
        toFun p := blk p.1 p.2
        inj' p₁ p₂ h := by
          have hv : p₁.2.1 + p₁.1.1 * bw n = p₂.2.1 + p₂.1.1 * bw n := by
            have := congrArg Fin.val h
            simp only [blk, blockEmb_apply_val] at this; omega
          have := Nat.eq_of_add_mul_eq p₁.2.2 p₂.2.2 hv
          exact Prod.ext (Fin.ext this.2) (Fin.ext this.1)
      }
      have hpair : ((List.finRange (m n)).map blk).Pairwise
          (fun e e' => ∀ i i', e i ≠ e' i') := by
        rw [List.pairwise_map]
        refine (List.nodup_finRange _).imp fun {a b} hab i i' heq => hab ?_
        exact congrArg Prod.fst (blks.injective (a₁ := (a, i)) (a₂ := (b, i')) heq)
      have heval_eq : Circuit.ofCodes (W n) (evalBlocks n) =
          ((List.finRange (m n)).map blk).flatMap (Circuit.mapWires · C_rev) := by
        dsimp only [evalBlocks]
        rw [Circuit.ofCodes_flatMap, ← List.map_coe_finRange_eq_range, List.flatMap_map,
          List.flatMap_map]
        congr 1 with j' : 1
        exact Circuit.ofCodes_map_shift _ (fun g hg =>
          (Reversible.isClassical_circuitCodes (L n) (code n) g hg).2)
      have hstate : Circuit.eval (Circuit.ofCodes (W n) (evalBlocks n)) (ket X₁) = ket X₂ :=
        Circuit.eval_ofCodes_ket (heval_cl n) X₁
      have hamp := congrArg (fun ψ : Qubits (W n) => ψ.ofLp X₂) hstate
      rw [ket_apply, ite_eq_left rfl, heval_eq, Circuit.eval_ket_apply,
        Circuit.matrix_flatMap_mapWires _ _ hpair] at hamp
      have hcomp_eq : ∀ j' : Fin (m n), X₁ ∘ blk j' = inputState (bw n) (u j'.1) := fun j' => by
        funext i
        rw [Function.comp_apply, ← readBit_fin X₁, ← readBit_fin (inputState (bw n) (u j'.1)),
          blockEmb_apply_val,
          readBit_inputState (by rw [hu_len j'.1 j'.2]; dsimp only [bw]; omega)]
        simpa [add_comm] using hX₁_block j'.1 j'.2 i.1 i.2
      have hprod_ne : (∏ j' : Fin (m n),
          (Circuit.run C_rev (inputState (bw n) (u j'.1))).ofLp (X₂ ∘ blk j')) ≠ 0 := by
        intro h0
        rw [List.map_map, ← Fin.prod_univ_def] at hamp
        have heq0 : (∏ j' : Fin (m n),
            (Circuit.matrix C_rev) (X₂ ∘ blk j') (X₁ ∘ blk j')) = 0 := by
          refine Eq.trans (prod_congr rfl fun j' _ => ?_) h0
          rw [hcomp_eq j', Circuit.run, Circuit.eval_ket_apply]
        split_ifs at hamp
        · exact one_ne_zero (hamp.symm.trans heq0)
        · exact one_ne_zero hamp.symm
      have hj_ne := (Finset.prod_ne_zero_iff.mp hprod_ne) ⟨j, hj⟩ (mem_univ _)
      rw [Circuit.run_ofCodes (Reversible.isClassical_circuitCodes (L n) (code n)), ket_apply]
        at hj_ne
      have hblk_eq : X₂ ∘ blk ⟨j, hj⟩ =
          GateCode.classicalRun (Reversible.circuitCodes (L n) (code n))
            (inputState (bw n) (u j)) := by
        by_contra hne; exact hj_ne (ite_eq_right hne)
      have hacc_eq : Cslib.Quantum.acceptProb (bw n) (Reversible.circuitCodes (L n) (code n))
          (u j) = if (f x).getD j false then 1 else 0 := by
        have hacc := Reversible.acceptProb_circuitCodes (n := L n) (code n) (hu_len j hj)
        have hev := Cslib.Circuits.Circuit.eval_eq_evalOutput (circuits (L n))
          (fun i => (u j)[i]'(by rw [hu_len j hj]; exact i.2))
        have hlist_eq : List.ofFn (fun i : Fin (L n) =>
            (u j)[i]'(by rw [hu_len j hj]; exact i.2)) = u j := by
          apply List.ext_getElem (by simp [hu_len j hj])
          intro i hi₁ hi₂; simp
        rw [hlist_eq] at hev
        have hcorr := hcorrect (x, tag j)
        have hcount : (tag j).count true = j := by
          simp only [tag, List.count_append, List.count_replicate]
          simp
        have hcorr' : (circuits (L n)).eval Cslib.Circuits.Boolean.interpretation
            (fun i => (u j)[i]'(by rw [hu_len j hj]; exact i.2)) 0 = (f x).getD j false := by
          have hlen_u : (encPair encBits encBits (x, tag j)).length = L n := hu_len j hj
          have hcast : ∀ (k : ℕ) (hk : k = L n),
              (circuits k).eval Cslib.Circuits.Boolean.interpretation
                (fun i => (u j)[i]'(by rw [hu_len j hj, ← hk]; exact i.2)) 0 =
              (circuits (L n)).eval Cslib.Circuits.Boolean.interpretation
                (fun i => (u j)[i]'(by rw [hu_len j hj]; exact i.2)) 0 := by
            rintro _ rfl; rfl
          rw [← hcast _ hlen_u]
          simpa only [u, g, hcount] using hcorr
        rw [hacc, ← hcorr', hev 0]
        rfl
      have hacc_bit : Cslib.Quantum.acceptProb (bw n) (Reversible.circuitCodes (L n) (code n))
          (u j) =
          if (GateCode.classicalRun (Reversible.circuitCodes (L n) (code n))
              (inputState (bw n) (u j))) ⟨0, by dsimp only [bw]; omega⟩ = true then 1 else 0 := by
        rw [Cslib.Quantum.acceptProb, Circuit.run_ofCodes (Reversible.isClassical_circuitCodes _ _),
          measureProb_ket]
        refine if_congr ?_ rfl rfl
        exact mem_accepting (by dsimp only [bw]; omega)
      have hbit0 : (GateCode.classicalRun (Reversible.circuitCodes (L n) (code n))
          (inputState (bw n) (u j))) ⟨0, by dsimp only [bw]; omega⟩ = (f x).getD j false := by
        have hval := hacc_bit.symm.trans hacc_eq
        cases hb1 : (GateCode.classicalRun (Reversible.circuitCodes (L n) (code n))
            (inputState (bw n) (u j))) ⟨0, by dsimp only [bw]; omega⟩ <;>
          cases hb2 : (f x).getD j false
        · rfl
        · rw [hb1, hb2] at hval; norm_num at hval
        · rw [hb1, hb2] at hval; norm_num at hval
        · rfl
      have := congrFun hblk_eq ⟨0, by dsimp only [bw]; omega⟩
      rw [Function.comp_apply, ← readBit_fin X₂] at this
      simpa only [blk, blockEmb_apply_val, Nat.zero_add, hbit0] using this
    have hX₂_out (j : ℕ) (hj : j < m n) : readBit X₂ (outB n + j) = false := by
      have hnone : ∀ g ∈ evalBlocks n, outB n + j ≠ g.target := by
        intro g hg heq
        obtain ⟨j', hj', hg⟩ := List.mem_flatMap.mp hg
        obtain ⟨⟨b', t', cs'⟩, hg', rfl⟩ := List.mem_map.mp hg
        have hj'' := List.mem_range.mp hj'
        obtain ⟨rfl, -, -, hlt'⟩ :=
          Reversible.isClassical_circuitCodes (L n) (code n) (b', t', cs') hg'
        have h1 := hlt' t' (List.mem_cons_self ..)
        have := hbl n j' hj''
        simp only [GateCode.shift, GateCode.target_mk] at heq
        have hbw_eq : bw n = L n + (code n).1.length + 1 := rfl
        omega
      have hX₂_unch : ∀ (l : List GateCode) (Z : Fin (W n) → Bool),
          GateCode.IsClassical (W n) l → (∀ g ∈ l, outB n + j ≠ g.target) →
          readBit (GateCode.classicalRun l Z) (outB n + j) = readBit Z (outB n + j) := by
        intro l
        induction l with
        | nil => intro Z _ _; rfl
        | cons g gs ih =>
          intro Z hcl hl
          rw [GateCode.classicalRun_cons,
            ih _ (fun g' hg' => hcl g' (List.mem_cons_of_mem _ hg'))
              (fun g' hg' => hl g' (List.mem_cons_of_mem _ hg')),
            GateCode.readBit_classicalStep]
          simp [hl g (List.mem_cons_self ..)]
      rw [show X₂ = GateCode.classicalRun (evalBlocks n) X₁ from rfl,
        hX₂_unch _ _ (heval_cl n) hnone, hX₁_out j hj]
    -- Step 3: `outCopy n` copies `n + j * bw n` into `outB n + j`
    have hread_final : F.readout n
        (GateCode.classicalRun (copyPrep n ++ evalBlocks n ++ outCopy n)
          (inputState (W n) x)) = f x := by
      rw [GateCode.classicalRun_append, GateCode.classicalRun_append]
      apply List.ext_getElem (by simp [readout_eq_ofFn, F, hlen, n])
      intro j hj₁ hj₂
      have hj : j < m n := by simpa [readout_eq_ofFn, F] using hj₁
      change (List.ofFn fun k : Fin (m n) =>
        (GateCode.classicalRun (outCopy n) X₂)
          ⟨outB n + k.1, by dsimp only [W]; omega⟩)[j]'(by simp [hj]) = (f x)[j]
      rw [List.getElem_ofFn, ← readBit_fin (GateCode.classicalRun (outCopy n) X₂)]
      change readBit (GateCode.classicalRun (outCopy n) X₂) (outB n + j) = (f x)[j]
      have hout_no : ∀ g ∈ outCopy n, ∀ g' ∈ outCopy n, g.target ∉ g'.controls := by
        intro g hg g' hg' hmem
        obtain ⟨j₁, hj₁, rfl⟩ := List.mem_map.mp hg
        obtain ⟨j₂, hj₂, rfl⟩ := List.mem_map.mp hg'
        have := hbl n j₂ (List.mem_range.mp hj₂)
        have hbw0 : 0 < bw n := by dsimp only [bw]; omega
        simp only [GateCode.target_mk, GateCode.controls_mk, List.mem_cons, List.not_mem_nil,
          or_false] at hmem
        omega
      rw [GateCode.readBit_classicalRun_of_forall_notMem (hout_cl n) hout_no, hX₂_out j hj]
      dsimp only [outCopy]
      rw [List.foldl_map, GateCode.foldl_xor_range (m n) j _ _ fun j' _ hne => by
        simp only [GateCode.target_mk, GateCode.controls_mk, List.all_cons, List.all_nil,
          Bool.and_true]
        rw [decide_eq_false (by omega), Bool.false_and]]
      rw [decide_eq_true hj, Bool.true_and, GateCode.target_mk, GateCode.controls_mk,
        decide_eq_true rfl, Bool.true_and, List.all_cons, List.all_nil, Bool.and_true,
        Bool.false_xor, hX₂_bit j hj, List.getD_eq_getElem _ _ hj₂]
    exact (outputDist_of_runState_eq_ket F O y x _ hrun).trans (congrArg PMF.pure hread_final)

end UniformDualOracleCircuit

end Papers.arxiv_2411_00946
