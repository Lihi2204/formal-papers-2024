module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pei Yuan, Shengyu Zhang, "Full
   Characterization of the Depth Overhead for Quantum Circuit Compilation with Arbitrary Qubit
   Connectivity Constraint", arXiv:2402.02403, https://arxiv.org/abs/2402.02403, DOI:
   https://doi.org/10.22331/q-2025-05-28-1757. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_02403.HardnessDepthDefs
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Depth Overhead Decision Problem: Witness Verifier and Polynomial-Time Certificate

This module defines the NP witness encoding, decoder, and polynomial-time verification algorithm
`checkDepthWitness` for `DepthOverheadDecision` (Theorem 11, `thm:depthoverhead_npc`, Appendix A
of arXiv:2402.02403), together with `layer_swapPerm_mul_self` and
`exists_compliant_swapEquiv_of_connected`.
-/

public section

namespace Papers.arxiv_2402_02403

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime SimpleGraph

/-! ### Involution Property of Arbitrary Layers and Existence of Compliant Compilations -/

/-- Every parallel layer induces an involutive SWAP permutation (`L.swapPerm * L.swapPerm = 1`). -/
theorem layer_swapPerm_mul_self {n : ℕ} (L : Layer n) :
    L.swapPerm * L.swapPerm = 1 := by
  have haux : ∀ (gs : List (GateOp n))
      (hpw : gs.Pairwise fun g₁ g₂ ↦ Disjoint g₁.wires g₂.wires),
      (Layer.mk gs hpw).swapPerm * (Layer.mk gs hpw).swapPerm = 1 ∧
      ∀ v, (Layer.mk gs hpw).swapPerm v ≠ v → ∃ g ∈ gs, v ∈ g.wires := by
    intro gs
    induction gs with
    | nil =>
      intro hpw
      have h1 : (Layer.mk [] hpw).swapPerm = 1 := Layer.swapPerm_eq_one_of_gates_nil rfl
      refine ⟨by rw [h1, mul_one], fun v hv ↦ ?_⟩
      rw [h1] at hv
      exact absurd rfl hv
    | cons g rest ih =>
      intro hpw
      rcases List.pairwise_cons.mp hpw with ⟨hg_disj, hrest_pw⟩
      obtain ⟨hrest_inv, hrest_supp⟩ := ih hrest_pw
      have hcons_eq : Layer.mk (g :: rest) hpw =
          Layer.mk ((Layer.singleton g).gates ++ (Layer.mk rest hrest_pw).gates)
            (by simpa using hpw) :=
        Layer.ext (by simp)
      have hsp_cons : (Layer.mk (g :: rest) hpw).swapPerm =
          (Layer.mk rest hrest_pw).swapPerm * g.swapPerm := by
        rw [hcons_eq, Layer.swapPerm_mk_append, Layer.swapPerm_singleton]
      have hg_inv : g.swapPerm * g.swapPerm = 1 := by
        cases g with
        | single _ _ => simp
        | two _ _ _ _ => simp
        | swap p q _ => ext x; simp
      have hcomm :
          (Layer.mk rest hrest_pw).swapPerm * g.swapPerm =
            g.swapPerm * (Layer.mk rest hrest_pw).swapPerm := by
        ext v
        simp only [Equiv.Perm.mul_apply]
        by_cases hv : v ∈ g.wires
        · have hgv : g.swapPerm v ∈ g.wires := by
            cases g with
            | single _ _ => simpa using hv
            | two _ _ _ _ => simpa using hv
            | swap p q _ =>
              simp only [GateOp.wires_swap, GateOp.swapPerm_swap, Finset.mem_insert,
                Finset.mem_singleton] at hv ⊢
              rcases hv with rfl | rfl
              · exact Or.inr (by simp)
              · exact Or.inl (by simp)
          have hfix1 : (Layer.mk rest hrest_pw).swapPerm v = v := by
            by_contra hne
            obtain ⟨g', hg', hvg'⟩ := hrest_supp v hne
            exact Finset.disjoint_left.mp (hg_disj g' hg') hv hvg'
          have hfix2 : (Layer.mk rest hrest_pw).swapPerm (g.swapPerm v) = g.swapPerm v := by
            by_contra hne
            obtain ⟨g', hg', hvg'⟩ := hrest_supp (g.swapPerm v) hne
            exact Finset.disjoint_left.mp (hg_disj g' hg') hgv hvg'
          rw [hfix1, hfix2]
        · have hgv : g.swapPerm v = v := GateOp.swapPerm_apply_of_notMem hv
          have hr_not : (Layer.mk rest hrest_pw).swapPerm v ∉ g.wires := by
            by_cases hr : (Layer.mk rest hrest_pw).swapPerm v = v
            · rwa [hr]
            · intro hmem
              have hne' : (Layer.mk rest hrest_pw).swapPerm ((Layer.mk rest hrest_pw).swapPerm v) ≠
                  (Layer.mk rest hrest_pw).swapPerm v := by
                have hinv := DFunLike.congr_fun hrest_inv v
                simp only [Equiv.Perm.mul_apply, Equiv.Perm.coe_one, id_eq] at hinv
                rw [hinv]; exact Ne.symm hr
              obtain ⟨g', hg', hvg'⟩ := hrest_supp ((Layer.mk rest hrest_pw).swapPerm v) hne'
              exact Finset.disjoint_left.mp (hg_disj g' hg') hmem hvg'
          rw [hgv, GateOp.swapPerm_apply_of_notMem hr_not]
      refine ⟨?_, ?_⟩
      · rw [hsp_cons]
        calc (Layer.mk rest hrest_pw).swapPerm * g.swapPerm *
              ((Layer.mk rest hrest_pw).swapPerm * g.swapPerm)
            = (Layer.mk rest hrest_pw).swapPerm *
                (g.swapPerm * (Layer.mk rest hrest_pw).swapPerm) * g.swapPerm := by
                simp [mul_assoc]
          _ = (Layer.mk rest hrest_pw).swapPerm *
                ((Layer.mk rest hrest_pw).swapPerm * g.swapPerm) * g.swapPerm := by
                rw [← hcomm]
          _ = ((Layer.mk rest hrest_pw).swapPerm * (Layer.mk rest hrest_pw).swapPerm) *
                (g.swapPerm * g.swapPerm) := by
                simp [mul_assoc]
          _ = 1 := by rw [hrest_inv, hg_inv, mul_one]
      · intro v hv
        by_cases hgv : v ∈ g.wires
        · exact ⟨g, List.mem_cons_self, hgv⟩
        · have hgf : g.swapPerm v = v := GateOp.swapPerm_apply_of_notMem hgv
          rw [hsp_cons, Equiv.Perm.mul_apply, hgf] at hv
          obtain ⟨g', hg', hvg'⟩ := hrest_supp v hv
          exact ⟨g', List.mem_cons_of_mem _ hg', hvg'⟩
  rcases L with ⟨gs, hpw⟩
  exact (haux gs hpw).1

private theorem exists_adj_of_walk_ne {V : Type*} {G : SimpleGraph V} {a b : V}
    (w : G.Walk a b) (hne : a ≠ b) : ∃ v, G.Adj a v := by
  cases w with
  | nil => exact absurd rfl hne
  | @cons _ v _ hadj _ => exact ⟨v, hadj⟩

/-- Every circuit on a connected `n`-vertex graph admits a `G`-compliant `SwapEquiv` compilation. -/
theorem exists_compliant_swapEquiv_of_connected {n : ℕ} {G : SimpleGraph (Fin n)}
    (hG : G.Connected) (C : LayeredCircuit n) :
    ∃ C' : LayeredCircuit n, LayeredCircuit.IsCompliant G C' ∧ LayeredCircuit.SwapEquiv C' C := by
  by_cases hn2 : 2 ≤ n
  · let u₀ : Fin n := ⟨0, by omega⟩
    let u₁ : Fin n := ⟨1, by omega⟩
    have hne01 : u₀ ≠ u₁ := by intro h; have := congrArg Fin.val h; dsimp [u₀, u₁] at this; omega
    obtain ⟨w⟩ := hG u₀ u₁
    obtain ⟨v, hadj⟩ := exists_adj_of_walk_ne w hne01
    have hne_uv : u₀ ≠ v := hadj.ne
    let U : Finset (Fin n) := {u₀, v}
    have hU_card : U.card = 2 := Finset.card_pair hne_uv
    have hU_ed1 : (G.induce (U : Set (Fin n))).ediam ≤ 1 := by
      refine SimpleGraph.ediam_le_of_edist_le fun a b ↦ ?_
      rcases Finset.mem_insert.mp a.2 with ha | ha <;>
        rcases Finset.mem_insert.mp b.2 with hb | hb
      · have : a = b := Subtype.ext (ha.trans hb.symm); simp [this]
      · have hb' : b.1 = v := Finset.mem_singleton.mp hb
        have hab : (G.induce (U : Set (Fin n))).Adj a b := by
          change G.Adj a.1 b.1; rw [ha, hb']; exact hadj
        exact (SimpleGraph.edist_le (SimpleGraph.Walk.cons hab .nil)).trans (by simp)
      · have ha' : a.1 = v := Finset.mem_singleton.mp ha
        have hab : (G.induce (U : Set (Fin n))).Adj a b := by
          change G.Adj a.1 b.1; rw [ha', hb]; exact hadj.symm
        exact (SimpleGraph.edist_le (SimpleGraph.Walk.cons hab .nil)).trans (by simp)
      · have ha' : a.1 = v := Finset.mem_singleton.mp ha
        have hb' : b.1 = v := Finset.mem_singleton.mp hb
        have : a = b := Subtype.ext (ha'.trans hb'.symm); simp [this]
    induction C with
    | nil => exact ⟨[], LayeredCircuit.isCompliant_nil G, LayeredCircuit.SwapEquiv.refl []⟩
    | cons L rest ih =>
      obtain ⟨C₁', _, hc₁, hsim₁⟩ := compile_layer_via_clusters hG [U]
        (List.pairwise_singleton _ _)
        (fun V hV ↦ by rw [List.mem_singleton.mp hV]; exact hU_ed1.trans (by norm_num))
        1 (fun V hV ↦ by rw [List.mem_singleton.mp hV]; simp [hU_ed1])
        1 (fun V hV ↦ by rw [List.mem_singleton.mp hV, hU_card])
        (by simp [hU_card]) L
      obtain ⟨C₂', hc₂, heq₂⟩ := ih
      exact ⟨C₁' ++ C₂', LayeredCircuit.isCompliant_append.mpr ⟨hc₁, hc₂⟩,
        LayeredCircuit.SwapEquiv.append (LayeredCircuit.SwapEquiv.of_compiledLayerSim hsim₁) heq₂⟩
  · refine ⟨C, LayeredCircuit.isCompliant_of_forall fun L _ ↦
      Layer.IsCompliant.of_forall fun g _ ↦ ?_, LayeredCircuit.SwapEquiv.refl C⟩
    cases g with
    | single _ _ => simp
    | two _ p q hne => exfalso; omega
    | swap p q hne => exfalso; omega

/-! ### Raw Witness Type, Decoder, and Executable Verifier -/

/-- Raw tuple representation `(tag, (q₁, q₂))` of a `GateCode` for NP witness decoding. -/
abbrev RawGate := ℕ × ℕ × ℕ

/-- Raw representation of a parallel gate layer. -/
abbrev RawLayer := List RawGate

/-- Raw representation of a layered quantum circuit. -/
abbrev RawCircuit := List RawLayer

/-- NP witness for `DepthOverheadDecision`: `(segments, tailSwaps)`. -/
abbrev DepthWitness := List RawCircuit × RawCircuit

/-- Unary-coordinate binary encoding of `RawGate`. -/
abbrev encRawGate : RawGate ↪ List Bool :=
  encPair encUnary (encPair encUnary encUnary)

/-- Binary encoding of `RawLayer`. -/
abbrev encRawLayer : RawLayer ↪ List Bool :=
  encList encRawGate

/-- Binary encoding of `RawCircuit`. -/
abbrev encRawCircuit : RawCircuit ↪ List Bool :=
  encList encRawLayer

/-- Binary encoding of `DepthWitness`. -/
abbrev encDepthWitness : DepthWitness ↪ List Bool :=
  encPair (encList encRawCircuit) encRawCircuit

/-- Polynomial-time decoder for `RawGate`. -/
def rawGateDecoder : Decoder encRawGate :=
  Decoder.pair Decoder.unary (Decoder.pair Decoder.unary Decoder.unary)

/-- Polynomial-time decoder for `DepthWitness`. -/
def depthWitnessDecoder : Decoder encDepthWitness :=
  Decoder.pair (Decoder.list (Decoder.list (Decoder.list rawGateDecoder)))
    (Decoder.list (Decoder.list rawGateDecoder))

/-- Convert a `GateCode` to a `RawGate`. -/
@[expose] def gateToRaw (g : GateCode) : RawGate := (g.tag, g.q₁, g.q₂)

/-- Convert a `RawGate` to a `GateCode`. -/
@[expose] def rawToGate (g : RawGate) : GateCode := ⟨g.1, g.2.1, g.2.2⟩

/-- `rawToGate (gateToRaw g) = g`. -/
@[simp]
theorem rawToGate_gateToRaw (g : GateCode) : rawToGate (gateToRaw g) = g := rfl

/-- `gateToRaw (rawToGate g) = g`. -/
@[simp]
theorem gateToRaw_rawToGate (g : RawGate) : gateToRaw (rawToGate g) = g := rfl

/-- Tag projection of `rawToGate`. -/
@[simp]
theorem rawToGate_tag (g : RawGate) : (rawToGate g).tag = g.1 := rfl

/-- First qubit projection of `rawToGate`. -/
@[simp]
theorem rawToGate_q₁ (g : RawGate) : (rawToGate g).q₁ = g.2.1 := rfl

/-- Second qubit projection of `rawToGate`. -/
@[simp]
theorem rawToGate_q₂ (g : RawGate) : (rawToGate g).q₂ = g.2.2 := rfl

/-- Tag projection of `gateToRaw`. -/
@[simp]
theorem gateToRaw_fst (g : GateCode) : (gateToRaw g).1 = g.tag := rfl

/-- First qubit projection of `gateToRaw`. -/
@[simp]
theorem gateToRaw_snd_fst (g : GateCode) : (gateToRaw g).2.1 = g.q₁ := rfl

/-- Second qubit projection of `gateToRaw`. -/
@[simp]
theorem gateToRaw_snd_snd (g : GateCode) : (gateToRaw g).2.2 = g.q₂ := rfl

/-- Encoding length of `RawGate`. -/
theorem length_encRawGate_eq (g : RawGate) :
    (encRawGate g).length = 2 * g.1 + 1 + (2 * g.2.1 + 1 + g.2.2) := by
  simp only [encRawGate, length_encPair, encUnary_apply, List.length_replicate]

/-- Encoding of the empty `RawLayer`. -/
theorem encRawLayer_nil : encRawLayer [] = [] := rfl

/-- Encoding of a cons `RawLayer`. -/
theorem encRawLayer_cons (g : RawGate) (t : RawLayer) :
    encRawLayer (g :: t) = frame (encRawGate g) ++ encRawLayer t :=
  encList_cons g t

/-- Encoding of the empty `RawCircuit`. -/
theorem encRawCircuit_nil : encRawCircuit [] = [] := rfl

/-- Encoding of a cons `RawCircuit`. -/
theorem encRawCircuit_cons (R : RawLayer) (t : RawCircuit) :
    encRawCircuit (R :: t) = frame (encRawLayer R) ++ encRawCircuit t :=
  encList_cons R t

/-- Encoding length of `DepthWitness`. -/
theorem length_encDepthWitness_eq (w : DepthWitness) :
    (encDepthWitness w).length =
      2 * (encList encRawCircuit w.1).length + 1 + (encRawCircuit w.2).length :=
  length_encPair w

/-- `gateToRaw` is polynomial-time (identity on bit encodings). -/
theorem computableInPolyTime_gateToRaw :
    ComputableInPolyTime gateToRaw encGateCode encRawGate :=
  ComputableInPolyTime.of_eq (f := gateToRaw) (encIn := encGateCode) (encOut := encRawGate)
    fun _ ↦ rfl

/-- Executable quadratic duplicate test on `List ℕ`. -/
@[expose] def nodupNatBool (l : List ℕ) : Bool :=
  (List.range l.length).all fun i ↦
    (List.range l.length).all fun j ↦
      decide (i = j) || decide (l.getD i 0 ≠ l.getD j 0)

/-- `nodupNatBool l = true ↔ l.Nodup`. -/
theorem nodupNatBool_eq_true_iff (l : List ℕ) :
    nodupNatBool l = true ↔ l.Nodup := by
  simp only [nodupNatBool, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq]
  rw [List.nodup_iff_injective_get]
  constructor
  · intro h i j hij
    rcases h i.1 i.2 j.1 j.2 with heq | hne
    · exact Fin.ext heq
    · rw [List.getD_eq_getElem _ _ i.2, List.getD_eq_getElem _ _ j.2] at hne
      exact absurd hij hne
  · intro hinj i hi j hj
    by_cases heq : i = j
    · exact Or.inl heq
    · right
      rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj]
      intro hval
      exact heq (congrArg Fin.val (hinj (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) hval))

/-- Wire indices touched by a `RawGate`. -/
@[expose] def rawGateWires (g : RawGate) : List ℕ :=
  if g.1 < 3 then [g.2.1] else [g.2.1, g.2.2]

/-- `rawGateWires` of a single-qubit raw gate (`g.1 < 3`). -/
theorem rawGateWires_of_lt {g : RawGate} (h : g.1 < 3) : rawGateWires g = [g.2.1] := by
  simp [rawGateWires, h]

/-- `rawGateWires` of a two-qubit raw gate (`¬ g.1 < 3`). -/
theorem rawGateWires_of_ge {g : RawGate} (h : ¬ g.1 < 3) : rawGateWires g = [g.2.1, g.2.2] := by
  simp [rawGateWires, h]

/-- Every raw gate touches at least one wire. -/
theorem one_le_length_rawGateWires (g : RawGate) : 1 ≤ (rawGateWires g).length := by
  unfold rawGateWires; split_ifs <;> simp

/-- `gateCodeWires (rawToGate g) = rawGateWires g`. -/
theorem gateCodeWires_rawToGate (g : RawGate) :
    gateCodeWires (rawToGate g) = rawGateWires g := rfl

/-- Executable well-formedness test for a `RawGate` on `n` qubits. -/
@[expose] def validGateBool (n : ℕ) (g : RawGate) : Bool :=
  (decide (g.1 < 3) && decide (g.2.1 < n) && decide (g.2.2 = 0)) ||
    ((decide (g.1 = 3) || decide (g.1 = 4)) &&
      decide (g.2.1 < n) && decide (g.2.2 < n) && decide (g.2.1 ≠ g.2.2))

/-- `validGateBool n g = true ↔ ValidGateCode n (rawToGate g)`. -/
theorem validGateBool_eq_true_iff (n : ℕ) (g : RawGate) :
    validGateBool n g = true ↔ ValidGateCode n (rawToGate g) := by
  rw [validGateCode_iff]
  simp [validGateBool, rawToGate, and_assoc]

/-- Executable well-formedness test for a `RawLayer` on `n` qubits. -/
@[expose] def validLayerBool (n : ℕ) (L : RawLayer) : Bool :=
  L.all (validGateBool n) && nodupNatBool (L.flatMap rawGateWires)

/-- `validLayerBool n L = true ↔ ValidLayerCode n (L.map rawToGate)`. -/
theorem validLayerBool_eq_true_iff (n : ℕ) (L : RawLayer) :
    validLayerBool n L = true ↔ ValidLayerCode n (L.map rawToGate) := by
  rw [validLayerCode_iff]
  simp only [validLayerBool, Bool.and_eq_true, List.all_eq_true, validGateBool_eq_true_iff,
    nodupNatBool_eq_true_iff, List.mem_map, List.flatMap_map]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun g hg ↦ ?_, ?_⟩
    · rcases hg with ⟨r, hr, rfl⟩; exact h1 r hr
    · exact h2
  · rintro ⟨h1, h2⟩
    exact ⟨fun r hr ↦ h1 (rawToGate r) ⟨r, hr, rfl⟩, h2⟩

/-- Executable well-formedness test for a `RawCircuit` on `n` qubits. -/
@[expose] def validCircuitBool (n : ℕ) (C : RawCircuit) : Bool :=
  C.all (validLayerBool n)

/-- `validCircuitBool n C = true ↔ ValidCircuitCode n (C.map (List.map rawToGate))`. -/
theorem validCircuitBool_eq_true_iff (n : ℕ) (C : RawCircuit) :
    validCircuitBool n C = true ↔ ValidCircuitCode n (C.map (List.map rawToGate)) := by
  rw [validCircuitCode_iff]
  simp only [validCircuitBool, List.all_eq_true, validLayerBool_eq_true_iff, List.mem_map]
  constructor
  · rintro h L ⟨R, hR, rfl⟩; exact h R hR
  · intro h R hR; exact h (R.map rawToGate) ⟨R, hR, rfl⟩

/-- Executable validity and `G`-compliance test for a `RawLayer`. -/
@[expose] def compliantLayerBool (G : Cslib.Complexity.Graph) (L : RawLayer) : Bool :=
  validLayerBool G.distinctVertices.length L &&
    L.all fun g ↦
      decide (g.1 < 3) ||
        G.adjBool (G.distinctVertices.getD g.2.1 0) (G.distinctVertices.getD g.2.2 0)

/-- `compliantLayerBool G L = true` iff `L` decodes to a valid `(graphOnFin G)`-compliant layer. -/
theorem compliantLayerBool_eq_true_iff (G : Cslib.Complexity.Graph) (L : RawLayer) :
    compliantLayerBool G L = true ↔
      ∃ hL : ValidLayerCode G.distinctVertices.length (L.map rawToGate),
        (LayerCode.toLayer (L.map rawToGate) hL).IsCompliant (graphOnFin G) := by
  simp only [compliantLayerBool, Bool.and_eq_true, validLayerBool_eq_true_iff, List.all_eq_true,
    Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hL, hcomp⟩
    refine ⟨hL, (LayerCode.isCompliant_toLayer_iff hL).mpr ?_⟩
    intro g hg
    rcases List.mem_map.mp hg with ⟨r, hr, rfl⟩
    exact hcomp r hr
  · rintro ⟨hL, hcomp⟩
    refine ⟨hL, fun r hr ↦ ?_⟩
    exact (LayerCode.isCompliant_toLayer_iff hL).mp hcomp (rawToGate r)
      (List.mem_map.mpr ⟨r, hr, rfl⟩)

/-- Executable test that every gate in a `RawLayer` is a SWAP gate (`tag = 4`). -/
@[expose] def swapOnlyLayerBool (L : RawLayer) : Bool :=
  L.all fun g ↦ decide (g.1 = 4)

/-- `swapOnlyLayerBool L = true` iff every raw gate in `L` has tag `4`. -/
theorem swapOnlyLayerBool_eq_true_iff (L : RawLayer) :
    swapOnlyLayerBool L = true ↔ ∀ g ∈ L, g.1 = 4 := by
  simp [swapOnlyLayerBool]

/-- Apply the SWAP permutation of `L : RawLayer` to wire index `x`, clamped to `< n`. -/
@[expose] def applyRawLayerSwap (n : ℕ) (L : RawLayer) (x : ℕ) : ℕ :=
  let y := (L.find? fun g ↦
    decide (g.1 = 4) && (decide (g.2.1 = x) || decide (g.2.2 = x))).elim x
      fun g ↦ if g.2.1 = x then g.2.2 else g.2.1
  if y < n then y else 0

/-- `applyRawLayerSwap` on the empty layer fixes `x < n`. -/
theorem applyRawLayerSwap_nil {n x : ℕ} (hx : x < n) :
    applyRawLayerSwap n [] x = x := by
  simp [applyRawLayerSwap, hx]

/-- `applyRawLayerSwap` hitting the first wire of a leading SWAP gate. -/
theorem applyRawLayerSwap_cons_hit_left {n x : ℕ} {g : RawGate} {rest : RawLayer}
    (hg4 : g.1 = 4) (h1 : g.2.1 = x) (hq2 : g.2.2 < n) :
    applyRawLayerSwap n (g :: rest) x = g.2.2 := by
  unfold applyRawLayerSwap; simp [hg4, h1, hq2]

/-- `applyRawLayerSwap` hitting the second wire of a leading SWAP gate. -/
theorem applyRawLayerSwap_cons_hit_right {n x : ℕ} {g : RawGate} {rest : RawLayer}
    (hg4 : g.1 = 4) (h2 : g.2.2 = x) (hne : g.2.1 ≠ x) (hq1 : g.2.1 < n) :
    applyRawLayerSwap n (g :: rest) x = g.2.1 := by
  unfold applyRawLayerSwap; simp [hg4, h2, hne, hq1]

/-- `applyRawLayerSwap` skipping a leading non-matching gate. -/
theorem applyRawLayerSwap_cons_miss {n x : ℕ} {g : RawGate} {rest : RawLayer}
    (hnot : (decide (g.1 = 4) && (decide (g.2.1 = x) || decide (g.2.2 = x))) = false) :
    applyRawLayerSwap n (g :: rest) x = applyRawLayerSwap n rest x := by
  unfold applyRawLayerSwap; simp [hnot]

/-- Propagate qubit layout table `σ` forward through all SWAP gates of `seg : RawCircuit`. -/
@[expose] def evalSegPerm (n : ℕ) (seg : RawCircuit) (σ : List ℕ) : List ℕ :=
  seg.foldl (fun cur L' ↦ cur.map (applyRawLayerSwap n L')) σ

/-- `evalSegPerm` on the empty segment leaves the layout unchanged. -/
theorem evalSegPerm_nil (n : ℕ) (σ : List ℕ) : evalSegPerm n [] σ = σ := rfl

/-- `evalSegPerm` on `L' :: rest`. -/
theorem evalSegPerm_cons (n : ℕ) (L' : RawLayer) (rest : RawCircuit) (σ : List ℕ) :
    evalSegPerm n (L' :: rest) σ = evalSegPerm n rest (σ.map (applyRawLayerSwap n L')) := rfl

/-- Pull back a `RawGate`'s physical wires to logical wires via `σ.idxOf`. -/
@[expose] def pullBackRawGate (σ : List ℕ) (g : RawGate) : RawGate :=
  if g.1 < 3 then (g.1, σ.idxOf g.2.1, 0) else (g.1, σ.idxOf g.2.1, σ.idxOf g.2.2)

/-- `pullBackRawGate` on a single-qubit raw gate (`g.1 < 3`). -/
theorem pullBackRawGate_of_lt {σ : List ℕ} {g : RawGate} (h : g.1 < 3) :
    pullBackRawGate σ g = (g.1, σ.idxOf g.2.1, 0) := by
  simp [pullBackRawGate, h]

/-- `pullBackRawGate` on a two-qubit raw gate (`¬ g.1 < 3`). -/
theorem pullBackRawGate_of_ge {σ : List ℕ} {g : RawGate} (h : ¬ g.1 < 3) :
    pullBackRawGate σ g = (g.1, σ.idxOf g.2.1, σ.idxOf g.2.2) := by
  simp [pullBackRawGate, h]

/-- Extract all non-SWAP gates of `seg` pulled back to logical coordinates from incoming layout `σ`.
-/
@[expose] def extractSegNonSwap (n : ℕ) (seg : RawCircuit) (σ : List ℕ) : List RawGate :=
  (List.range seg.length).flatMap fun t ↦
    let cur := evalSegPerm n (seg.take t) σ
    ((seg.getD t []).filter fun g ↦ decide (g.1 < 4)).map (pullBackRawGate cur)

/-- `extractSegNonSwap` on the empty segment is `[]`. -/
theorem extractSegNonSwap_nil (n : ℕ) (σ : List ℕ) : extractSegNonSwap n [] σ = [] := rfl

/-- `extractSegNonSwap` on `L' :: rest`. -/
theorem extractSegNonSwap_cons (n : ℕ) (L' : RawLayer) (rest : RawCircuit) (σ : List ℕ) :
    extractSegNonSwap n (L' :: rest) σ =
      ((L'.filter fun g ↦ decide (g.1 < 4)).map (pullBackRawGate σ)) ++
        extractSegNonSwap n rest (σ.map (applyRawLayerSwap n L')) := by
  unfold extractSegNonSwap
  rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
  simp [evalSegPerm]

/-- Executable permutation equality test on `List RawGate`. -/
@[expose] def permRawListBool (l₁ l₂ : List RawGate) : Bool :=
  l₁.all (fun g ↦ decide (l₁.count g = l₂.count g)) &&
    l₂.all (fun g ↦ decide (l₁.count g = l₂.count g))

/-- `permRawListBool l₁ l₂ = true ↔ l₁.Perm l₂`. -/
theorem permRawListBool_eq_true_iff (l₁ l₂ : List RawGate) :
    permRawListBool l₁ l₂ = true ↔ l₁.Perm l₂ := by
  simp only [permRawListBool, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    List.perm_iff_count]
  constructor
  · rintro ⟨h1, h2⟩ g
    by_cases hg1 : g ∈ l₁
    · exact h1 g hg1
    · by_cases hg2 : g ∈ l₂
      · exact h2 g hg2
      · rw [List.count_eq_zero.mpr hg1, List.count_eq_zero.mpr hg2]
  · intro h
    exact ⟨fun g _ ↦ h g, fun g _ ↦ h g⟩

/-- Advance the layout table across one logical layer / compiled segment pair `(L, seg)` via
`σ_mid = swapPerm seg * σ_in * L.swapPerm`. -/
@[expose] def stepOuterPerm (n : ℕ) (cur : List ℕ) (p : RawLayer × RawCircuit) : List ℕ :=
  let σ_end := evalSegPerm n p.2 cur
  (List.range n).map fun j ↦
    let y := σ_end.getD (applyRawLayerSwap n p.1 j) 0
    if y < n then y else 0

/-- `stepOuterPerm n cur p` always has length `n`. -/
theorem length_stepOuterPerm (n : ℕ) (cur : List ℕ) (p : RawLayer × RawCircuit) :
    (stepOuterPerm n cur p).length = n := by
  simp [stepOuterPerm]

/-- Entrywise lookup in `stepOuterPerm n cur p` for `j < n`. -/
theorem getD_stepOuterPerm {n j : ℕ} (hj : j < n) (cur : List ℕ) (p : RawLayer × RawCircuit) :
    (stepOuterPerm n cur p).getD j 0 =
      let y := (evalSegPerm n p.2 cur).getD (applyRawLayerSwap n p.1 j) 0
      if y < n then y else 0 := by
  unfold stepOuterPerm
  dsimp only
  rw [List.getD_eq_getElem _ _ (by simp [hj]), List.getElem_map, List.getElem_range]

/-- Layout table after executing a prefix of logical layer / compiled segment pairs. -/
@[expose] def layoutAfter (n : ℕ) (pairs : List (RawLayer × RawCircuit)) : List ℕ :=
  pairs.foldl (stepOuterPerm n) (List.range n)

/-- Polynomial-time NP verifier for `DepthOverheadDecision`. -/
@[expose] def checkDepthWitness (xw : DepthOverheadInstance × DepthWitness) : Bool :=
  let G := xw.1.graph
  let n := G.distinctVertices.length
  let C := xw.1.circuit.map (List.map gateToRaw)
  let segs := xw.2.1
  let tail := xw.2.2
  let pairs := C.zip segs
  let totalDepth := segs.flatten.length + tail.length
  isConnectedBool G &&
    validCircuitBool n C &&
    decide (0 < C.length) &&
    decide (segs.length = C.length) &&
    segs.all (fun seg ↦ seg.all (compliantLayerBool G)) &&
    tail.all (fun L' ↦ compliantLayerBool G L' && swapOnlyLayerBool L') &&
    (List.range C.length).all (fun i ↦
      let σ_in := layoutAfter n (pairs.take i)
      permRawListBool (extractSegNonSwap n (segs.getD i []) σ_in)
        ((C.getD i []).filter fun g ↦ decide (g.1 < 4))) &&
    decide (evalSegPerm n tail (layoutAfter n pairs) = List.range n) &&
    decide (((totalDepth : ℚ) / (C.length : ℚ)) ≤ xw.1.alpha)

/-- Characterization of `checkDepthWitness (x, (segs, tail)) = true`. -/
theorem checkDepthWitness_eq_true_iff (x : DepthOverheadInstance)
    (segs : List RawCircuit) (tail : RawCircuit) :
    let G := x.graph
    let n := G.distinctVertices.length
    let C := x.circuit.map (List.map gateToRaw)
    checkDepthWitness (x, (segs, tail)) = true ↔
      G.induced.Connected ∧
      ValidCircuitCode n (C.map (List.map rawToGate)) ∧
      0 < C.length ∧
      segs.length = C.length ∧
      (∀ seg ∈ segs, ∀ L' ∈ seg,
        ∃ hL : ValidLayerCode n (L'.map rawToGate),
          (LayerCode.toLayer (L'.map rawToGate) hL).IsCompliant (graphOnFin G)) ∧
      (∀ L' ∈ tail,
        (∃ hL : ValidLayerCode n (L'.map rawToGate),
          (LayerCode.toLayer (L'.map rawToGate) hL).IsCompliant (graphOnFin G)) ∧
          swapOnlyLayerBool L' = true) ∧
      (∀ i < C.length,
        (extractSegNonSwap n (segs.getD i []) (layoutAfter n ((C.zip segs).take i))).Perm
          ((C.getD i []).filter fun g ↦ decide (g.1 < 4))) ∧
      evalSegPerm n tail (layoutAfter n (C.zip segs)) = List.range n ∧
      (((segs.flatten.length + tail.length : ℕ) : ℚ) / (C.length : ℚ)) ≤ x.alpha := by
  simp only [checkDepthWitness, Bool.and_eq_true, isConnectedBool_eq_true_iff,
    validCircuitBool_eq_true_iff, decide_eq_true_eq, List.all_eq_true,
    compliantLayerBool_eq_true_iff, permRawListBool_eq_true_iff, List.mem_range, and_assoc]

/-! ### Polynomial-Time Certificate for `checkDepthWitness` -/

private theorem applyRawLayerSwap_lt {n : ℕ} (hn : 0 < n) (L : RawLayer) (x : ℕ) :
    applyRawLayerSwap n L x < n := by
  unfold applyRawLayerSwap
  dsimp only
  split_ifs <;> omega

private theorem length_evalSegPerm (n : ℕ) (seg : RawCircuit) (σ : List ℕ) :
    (evalSegPerm n seg σ).length = σ.length := by
  unfold evalSegPerm
  induction seg generalizing σ with
  | nil => rfl
  | cons L' rest ih => simp [ih]

private theorem mem_evalSegPerm_lt {n : ℕ} (hn : 0 < n) (seg : RawCircuit) (σ : List ℕ)
    (hσ : ∀ y ∈ σ, y < n) :
    ∀ y ∈ evalSegPerm n seg σ, y < n := by
  unfold evalSegPerm
  induction seg generalizing σ with
  | nil => exact hσ
  | cons L' rest ih =>
    exact ih _ fun z hz ↦ by
      rcases List.mem_map.mp hz with ⟨w, _, rfl⟩
      exact applyRawLayerSwap_lt hn L' w

private theorem length_layoutAfter (n : ℕ) (pairs : List (RawLayer × RawCircuit)) :
    (layoutAfter n pairs).length = n := by
  unfold layoutAfter
  have haux : ∀ (l : List (RawLayer × RawCircuit)) (cur : List ℕ),
      cur.length = n → (l.foldl (stepOuterPerm n) cur).length = n := by
    intro l
    induction l with
    | nil => intro cur h; exact h
    | cons p rest ih =>
      intro cur _
      exact ih _ (by simp [stepOuterPerm])
  exact haux pairs (List.range n) List.length_range

private theorem mem_layoutAfter_lt {n : ℕ} (pairs : List (RawLayer × RawCircuit)) :
    ∀ y ∈ layoutAfter n pairs, y < n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · intro y hy
    rw [List.length_eq_zero_iff.mp (length_layoutAfter 0 pairs)] at hy
    cases hy
  · unfold layoutAfter
    have haux : ∀ (l : List (RawLayer × RawCircuit)) (cur : List ℕ),
        (∀ y ∈ cur, y < n) → ∀ y ∈ l.foldl (stepOuterPerm n) cur, y < n := by
      intro l
      induction l with
      | nil => intro cur h; exact h
      | cons p rest ih =>
        intro cur _
        refine ih _ fun y hy ↦ ?_
        rcases List.mem_map.mp hy with ⟨j, _, rfl⟩
        dsimp only
        split_ifs <;> omega
    exact haux pairs (List.range n) fun y hy ↦ List.mem_range.mp hy

private theorem length_encList_unary_bound {l : List ℕ} {n : ℕ} (h : ∀ y ∈ l, y < n) :
    (encList encUnary l).length ≤ l.length * (2 * n + 1) := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    have ha : a < n := h a List.mem_cons_self
    have hrest := ih fun y hy ↦ h y (List.mem_cons_of_mem _ hy)
    simp only [encList_cons, List.length_append, length_frame, encUnary_apply,
      List.length_replicate, List.length_cons]
    nlinarith

private theorem computableInPolyTime_nodupNatBool :
    ComputableInPolyTime nodupNatBool (encList encUnary) encBool := by
  unfold nodupNatBool
  fun_prop

private theorem computableInPolyTime_rawGateWires :
    ComputableInPolyTime rawGateWires encRawGate (encList encUnary) := by
  unfold rawGateWires
  fun_prop

private theorem computableInPolyTime_validGateBool :
    ComputableInPolyTime (fun p : ℕ × RawGate ↦ validGateBool p.1 p.2)
      (encPair encUnary encRawGate) encBool := by
  unfold validGateBool
  fun_prop

private theorem computableInPolyTime_validLayerBool :
    ComputableInPolyTime (fun p : ℕ × RawLayer ↦ validLayerBool p.1 p.2)
      (encPair encUnary encRawLayer) encBool := by
  have h1 : ComputableInPolyTime (fun p : ℕ × RawLayer ↦ p.2.all (validGateBool p.1))
      (encPair encUnary encRawLayer) encBool :=
    allWithInput (snd encUnary encRawLayer)
      (computableInPolyTime_validGateBool.comp ((fst _ _).comp (fst _ _) |>.prod (snd _ _)))
  have h2 : ComputableInPolyTime
      (fun p : ℕ × RawLayer ↦ nodupNatBool (p.2.flatMap rawGateWires))
      (encPair encUnary encRawLayer) encBool :=
    computableInPolyTime_nodupNatBool.comp
      ((flatMapWithInput (snd encUnary encRawLayer)
        (computableInPolyTime_rawGateWires.comp (snd _ _))))
  exact bool_and' h1 h2

private theorem computableInPolyTime_validCircuitBool :
    ComputableInPolyTime (fun p : ℕ × RawCircuit ↦ validCircuitBool p.1 p.2)
      (encPair encUnary encRawCircuit) encBool :=
  allWithInput (snd encUnary encRawCircuit)
    (computableInPolyTime_validLayerBool.comp ((fst _ _).comp (fst _ _) |>.prod (snd _ _)))

private theorem computableInPolyTime_compliantLayerBool :
    ComputableInPolyTime (fun p : Cslib.Complexity.Graph × RawLayer ↦ compliantLayerBool p.1 p.2)
      (encPair encGraph encRawLayer) encBool := by
  have h1 : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × RawLayer ↦ validLayerBool p.1.distinctVertices.length p.2)
      (encPair encGraph encRawLayer) encBool :=
    computableInPolyTime_validLayerBool.comp ((by fun_prop :
      ComputableInPolyTime (fun p : Cslib.Complexity.Graph × RawLayer ↦
        p.1.distinctVertices.length) (encPair encGraph encRawLayer) encUnary).prod (snd _ _))
  have h2 : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × RawLayer ↦
        p.2.all fun g ↦
          decide (g.1 < 3) ||
            p.1.adjBool (p.1.distinctVertices.getD g.2.1 0)
              (p.1.distinctVertices.getD g.2.2 0))
      (encPair encGraph encRawLayer) encBool := by
    fun_prop
  exact bool_and' h1 h2

private theorem computableInPolyTime_swapOnlyLayerBool :
    ComputableInPolyTime swapOnlyLayerBool encRawLayer encBool := by
  unfold swapOnlyLayerBool
  fun_prop

private theorem computableInPolyTime_applyRawLayerSwap :
    ComputableInPolyTime (fun p : (ℕ × RawLayer) × ℕ ↦ applyRawLayerSwap p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encRawLayer) encUnary) encUnary := by
  unfold applyRawLayerSwap
  fun_prop

private theorem polyBounded_unaryList_of_len {α : Type} {enc : α ↪ List Bool}
    {f : α → ℕ} (hf : ComputableInPolyTime f enc encUnary) :
    PolyBounded (fun a ↦ (enc a).length) (fun a ↦ f a * (2 * f a + 1)) := by
  obtain ⟨c, d, hcd⟩ := hf.polyBounded.exists_le
  refine PolyBounded.of_forall_le (3 * c * c + c) (2 * d) fun a ↦ ?_
  have hn := hcd a
  have h1 : 1 ≤ ((enc a).length + 1) ^ d := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hpow : ((enc a).length + 1) ^ (2 * d) =
      ((enc a).length + 1) ^ d * ((enc a).length + 1) ^ d := by
    rw [two_mul, pow_add]
  rw [hpow]
  nlinarith

private theorem computableInPolyTime_evalSegPerm {α : Type} {enc : α ↪ List Bool}
    {fn : α → ℕ} {fseg : α → RawCircuit} {fσ : α → List ℕ}
    (hn : ComputableInPolyTime fn enc encUnary)
    (hseg : ComputableInPolyTime fseg enc encRawCircuit)
    (hσ : ComputableInPolyTime fσ enc (encList encUnary))
    (hσ_len : ∀ a, (fσ a).length ≤ fn a)
    (hσ_lt : ∀ a, ∀ y ∈ fσ a, y < fn a) :
    ComputableInPolyTime (fun a ↦ evalSegPerm (fn a) (fseg a) (fσ a)) enc (encList encUnary) := by
  have hstep : ComputableInPolyTime
      (fun p : (ℕ × List ℕ) × RawLayer ↦ p.1.2.map (applyRawLayerSwap p.1.1 p.2))
      (encPair (encPair encUnary (encList encUnary)) encRawLayer) (encList encUnary) :=
    mapWithInput ((snd _ _).comp (fst _ _))
      (computableInPolyTime_applyRawLayerSwap.comp
        ((((fst _ _).comp (fst _ _)).comp (fst _ _)).prod ((snd _ _).comp (fst _ _)) |>.prod
          (snd _ _)))
  refine foldlWith (encA := encRawLayer) (encB := encList encUnary)
    (step := fun n cur L' ↦ cur.map (applyRawLayerSwap n L'))
    hn hseg hσ hstep (polyBounded_unaryList_of_len hn) fun a i _ ↦ ?_
  change (encList encUnary (evalSegPerm (fn a) ((fseg a).take i) (fσ a))).length ≤ _
  rcases Nat.eq_zero_or_pos (fn a) with h0 | hpos
  · have hl0 : (fσ a).length = 0 := Nat.le_zero.mp (h0 ▸ hσ_len a)
    have hlen : (evalSegPerm (fn a) ((fseg a).take i) (fσ a)).length = 0 := by
      rw [length_evalSegPerm, hl0]
    rw [List.length_eq_zero_iff.mp hlen]; simp
  · have hlt := mem_evalSegPerm_lt hpos ((fseg a).take i) (fσ a) (hσ_lt a)
    refine (length_encList_unary_bound hlt).trans ?_
    rw [length_evalSegPerm]
    exact Nat.mul_le_mul_right _ (hσ_len a)

private theorem computableInPolyTime_stepOuterPerm :
    ComputableInPolyTime
      (fun p : (ℕ × List ℕ) × (RawLayer × RawCircuit) ↦ stepOuterPerm p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary (encList encUnary)) (encPair encRawLayer encRawCircuit))
      (encList encUnary) := by
  have hstep_inner : ComputableInPolyTime
      (fun q : (ℕ × List ℕ) × RawLayer ↦ q.1.2.map (applyRawLayerSwap q.1.1 q.2))
      (encPair (encPair encUnary (encList encUnary)) encRawLayer) (encList encUnary) :=
    mapWithInput ((snd _ _).comp (fst _ _))
      (computableInPolyTime_applyRawLayerSwap.comp
        ((((fst _ _).comp (fst _ _)).comp (fst _ _)).prod ((snd _ _).comp (fst _ _)) |>.prod
          (snd _ _)))
  let encP := encPair (encPair encUnary (encList encUnary)) (encPair encRawLayer encRawCircuit)
  have hbound : PolyBounded (fun p : (ℕ × List ℕ) × (RawLayer × RawCircuit) ↦ (encP p).length)
      (fun p ↦ (encList encUnary p.1.2).length + p.1.2.length * (2 * p.1.1 + 1)) := by
    have h2 : ComputableInPolyTime (fun p : (ℕ × List ℕ) × (RawLayer × RawCircuit) ↦ p.1.1)
        encP encUnary := by fun_prop
    have hlen : ComputableInPolyTime
        (fun p : (ℕ × List ℕ) × (RawLayer × RawCircuit) ↦ p.1.2.length) encP encUnary := by
      fun_prop
    obtain ⟨c2, d2, hc2⟩ := h2.polyBounded.exists_le
    obtain ⟨c3, d3, hc3⟩ := hlen.polyBounded.exists_le
    refine PolyBounded.of_forall_le (1 + c3 * (2 * c2 + 1)) (1 + d2 + d3) fun p ↦ ?_
    have hA : (encList encUnary p.1.2).length ≤ (encP p).length :=
      (length_le_encPair_right encUnary (encList encUnary) p.1).trans
        (length_le_encPair_left (encPair encUnary (encList encUnary))
          (encPair encRawLayer encRawCircuit) p)
    have hB := hc2 p
    have hC := hc3 p
    have hbase : 1 ≤ (encP p).length + 1 := Nat.succ_pos _
    have hp1 : (encP p).length + 1 ≤ ((encP p).length + 1) ^ (1 + d2 + d3) := by
      simpa using Nat.pow_le_pow_right hbase (show 1 ≤ 1 + d2 + d3 by omega)
    have hp23 : ((encP p).length + 1) ^ d3 * ((encP p).length + 1) ^ d2 ≤
        ((encP p).length + 1) ^ (1 + d2 + d3) := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right hbase (by omega)
    have hp3 : ((encP p).length + 1) ^ d3 ≤ ((encP p).length + 1) ^ (1 + d2 + d3) :=
      Nat.pow_le_pow_right hbase (by omega)
    have hmul : p.1.2.length * p.1.1 ≤ c3 * c2 * ((encP p).length + 1) ^ (1 + d2 + d3) := by
      calc p.1.2.length * p.1.1
          ≤ (c3 * ((encP p).length + 1) ^ d3) * (c2 * ((encP p).length + 1) ^ d2) :=
            Nat.mul_le_mul hC hB
        _ = c3 * c2 * (((encP p).length + 1) ^ d3 * ((encP p).length + 1) ^ d2) := by ring
        _ ≤ c3 * c2 * ((encP p).length + 1) ^ (1 + d2 + d3) := Nat.mul_le_mul_left _ hp23
    have hC' : p.1.2.length ≤ c3 * ((encP p).length + 1) ^ (1 + d2 + d3) :=
      hC.trans (Nat.mul_le_mul_left _ hp3)
    linarith
  have heval : ComputableInPolyTime
      (fun p : (ℕ × List ℕ) × (RawLayer × RawCircuit) ↦ evalSegPerm p.1.1 p.2.2 p.1.2)
      encP (encList encUnary) := by
    refine foldlWith (encA := encRawLayer) (encB := encList encUnary)
      (step := fun n cur L' ↦ cur.map (applyRawLayerSwap n L'))
      (by fun_prop) (by fun_prop) (by fun_prop) hstep_inner hbound fun p i _ ↦ ?_
    change (encList encUnary (evalSegPerm p.1.1 (p.2.2.take i) p.1.2)).length ≤ _
    cases htake : p.2.2.take i with
    | nil =>
      simp only [evalSegPerm, List.foldl_nil]
      omega
    | cons L' rest =>
      rcases Nat.eq_zero_or_pos p.1.1 with h0 | hpos
      · have hzero : ∀ y ∈ evalSegPerm 0 (L' :: rest) p.1.2, y < 1 := by
          have hfirst : ∀ y ∈ p.1.2.map (applyRawLayerSwap 0 L'), y < 1 := by
            intro y hy
            rcases List.mem_map.mp hy with ⟨w, _, rfl⟩
            unfold applyRawLayerSwap; dsimp only; split_ifs <;> omega
          have hfold : ∀ (l : RawCircuit) (c : List ℕ), (∀ y ∈ c, y < 1) →
              ∀ y ∈ l.foldl (fun cur L'' ↦ cur.map (applyRawLayerSwap 0 L'')) c, y < 1 := by
            intro l
            induction l with
            | nil => intro c hc; exact hc
            | cons L'' t ih =>
              intro c _
              exact ih _ fun y hy ↦ by
                rcases List.mem_map.mp hy with ⟨w, _, rfl⟩
                unfold applyRawLayerSwap; dsimp only; split_ifs <;> omega
          exact hfold rest _ hfirst
        rw [h0]
        have h1 : ∀ y ∈ evalSegPerm 0 (L' :: rest) p.1.2, y = 0 := fun y hy ↦
          Nat.lt_one_iff.mp (hzero y hy)
        have hle0 : (encList encUnary (evalSegPerm 0 (L' :: rest) p.1.2)).length ≤
            (evalSegPerm 0 (L' :: rest) p.1.2).length := by
          have haux : ∀ l : List ℕ, (∀ y ∈ l, y = 0) → (encList encUnary l).length ≤ l.length := by
            intro l hl
            induction l with
            | nil => simp
            | cons a t ih =>
              have ha := hl a List.mem_cons_self
              have ht := ih fun y hy ↦ hl y (List.mem_cons_of_mem _ hy)
              subst ha
              simp only [encList_cons, List.length_append, length_frame, encUnary_apply,
                List.length_replicate, List.length_cons]
              omega
          exact haux _ h1
        rw [length_evalSegPerm] at hle0
        omega
      · have hfirst : ∀ y ∈ p.1.2.map (applyRawLayerSwap p.1.1 L'), y < p.1.1 := by
          intro y hy
          rcases List.mem_map.mp hy with ⟨w, _, rfl⟩
          exact applyRawLayerSwap_lt hpos L' w
        have hlt := mem_evalSegPerm_lt hpos rest _ hfirst
        have hle := length_encList_unary_bound hlt
        simp only [evalSegPerm, List.foldl_cons] at hle ⊢
        rw [show (rest.foldl (fun cur L' ↦ cur.map (applyRawLayerSwap p.1.1 L'))
              (p.1.2.map (applyRawLayerSwap p.1.1 L'))).length = p.1.2.length by
            simpa [evalSegPerm] using length_evalSegPerm p.1.1 rest
              (p.1.2.map (applyRawLayerSwap p.1.1 L'))] at hle
        omega
  have hbody : ComputableInPolyTime
      (fun q : ((ℕ × List ℕ) × (RawLayer × RawCircuit)) × ℕ ↦
        let y := (evalSegPerm q.1.1.1 q.1.2.2 q.1.1.2).getD
          (applyRawLayerSwap q.1.1.1 q.1.2.1 q.2) 0
        if y < q.1.1.1 then y else 0)
      (encPair encP encUnary) encUnary := by
    have hev' : ComputableInPolyTime
        (fun q : ((ℕ × List ℕ) × (RawLayer × RawCircuit)) × ℕ ↦
          evalSegPerm q.1.1.1 q.1.2.2 q.1.1.2)
        (encPair encP encUnary) (encList encUnary) := heval.comp (fst _ _)
    have happ' : ComputableInPolyTime
        (fun q : ((ℕ × List ℕ) × (RawLayer × RawCircuit)) × ℕ ↦
          applyRawLayerSwap q.1.1.1 q.1.2.1 q.2)
        (encPair encP encUnary) encUnary :=
      computableInPolyTime_applyRawLayerSwap.comp
        (((by fun_prop : ComputableInPolyTime
          (fun q : ((ℕ × List ℕ) × (RawLayer × RawCircuit)) × ℕ ↦ (q.1.1.1, q.1.2.1))
          (encPair encP encUnary) (encPair encUnary encRawLayer))).prod (snd _ _))
    have hy : ComputableInPolyTime
        (fun q : ((ℕ × List ℕ) × (RawLayer × RawCircuit)) × ℕ ↦
          (evalSegPerm q.1.1.1 q.1.2.2 q.1.1.2).getD
            (applyRawLayerSwap q.1.1.1 q.1.2.1 q.2) 0)
        (encPair encP encUnary) encUnary :=
      listGetDWithInput hev' happ' 0
    fun_prop
  exact mapWithInput (by fun_prop) hbody

private theorem computableInPolyTime_layoutAfter {α : Type} {enc : α ↪ List Bool}
    {fn : α → ℕ} {fp : α → List (RawLayer × RawCircuit)}
    (hn : ComputableInPolyTime fn enc encUnary)
    (hp : ComputableInPolyTime fp enc (encList (encPair encRawLayer encRawCircuit))) :
    ComputableInPolyTime (fun a ↦ layoutAfter (fn a) (fp a)) enc (encList encUnary) := by
  refine foldlWith (encA := encPair encRawLayer encRawCircuit) (encB := encList encUnary)
    (step := stepOuterPerm) hn hp (by fun_prop) computableInPolyTime_stepOuterPerm
    (polyBounded_unaryList_of_len hn) fun a i _ ↦ ?_
  change (encList encUnary (layoutAfter (fn a) ((fp a).take i))).length ≤ _
  have hlt := mem_layoutAfter_lt (n := fn a) ((fp a).take i)
  exact (length_encList_unary_bound hlt).trans (by rw [length_layoutAfter])

private theorem computableInPolyTime_pullBackRawGate :
    ComputableInPolyTime (fun p : List ℕ × RawGate ↦ pullBackRawGate p.1 p.2)
      (encPair (encList encUnary) encRawGate) encRawGate := by
  unfold pullBackRawGate
  fun_prop

private theorem computableInPolyTime_extractSegNonSwap {α : Type} {enc : α ↪ List Bool}
    {fn : α → ℕ} {fseg : α → RawCircuit} {fσ : α → List ℕ}
    (hn : ComputableInPolyTime fn enc encUnary)
    (hseg : ComputableInPolyTime fseg enc encRawCircuit)
    (hσ : ComputableInPolyTime fσ enc (encList encUnary))
    (hσ_len : ∀ a, (fσ a).length ≤ fn a)
    (hσ_lt : ∀ a, ∀ y ∈ fσ a, y < fn a) :
    ComputableInPolyTime (fun a ↦ extractSegNonSwap (fn a) (fseg a) (fσ a))
      enc (encList encRawGate) := by
  unfold extractSegNonSwap
  have hcur : ComputableInPolyTime
      (fun q : α × ℕ ↦ evalSegPerm (fn q.1) ((fseg q.1).take q.2) (fσ q.1))
      (encPair enc encUnary) (encList encUnary) :=
    computableInPolyTime_evalSegPerm
      (hn.comp (fst _ _))
      (listTakeWithInput (hseg.comp (fst _ _)) (snd _ _))
      (hσ.comp (fst _ _))
      (fun q ↦ hσ_len q.1) (fun q ↦ hσ_lt q.1)
  have hfilt : ComputableInPolyTime
      (fun q : α × ℕ ↦ ((fseg q.1).getD q.2 []).filter fun g ↦ decide (g.1 < 4))
      (encPair enc encUnary) (encList encRawGate) :=
    filterWithInput (listGetDWithInput (hseg.comp (fst _ _)) (snd _ _) []) (by fun_prop)
  have hstep : ComputableInPolyTime
      (fun q : α × ℕ ↦
        (((fseg q.1).getD q.2 []).filter fun g ↦ decide (g.1 < 4)).map
          (pullBackRawGate (evalSegPerm (fn q.1) ((fseg q.1).take q.2) (fσ q.1))))
      (encPair enc encUnary) (encList encRawGate) :=
    mapWithInput hfilt (computableInPolyTime_pullBackRawGate.comp
      ((hcur.comp (fst _ _)).prod (snd _ _)))
  exact flatMapWithInput (by fun_prop) hstep

private theorem computableInPolyTime_permRawListBool :
    ComputableInPolyTime (fun p : List RawGate × List RawGate ↦ permRawListBool p.1 p.2)
      (encPair (encList encRawGate) (encList encRawGate)) encBool := by
  unfold permRawListBool
  fun_prop

/-- `checkDepthWitness` is computable in polynomial time. -/
theorem computableInPolyTime_checkDepthWitness :
    ComputableInPolyTime checkDepthWitness
      (encPair encDepthOverheadInstance encDepthWitness) encBool := by
  let encIn := encPair encDepthOverheadInstance encDepthWitness
  have hG : ComputableInPolyTime (fun xw : DepthOverheadInstance × DepthWitness ↦ xw.1.graph)
      encIn encGraph := by fun_prop
  have hn : ComputableInPolyTime
      (fun xw : DepthOverheadInstance × DepthWitness ↦ xw.1.graph.distinctVertices.length)
      encIn encUnary := by fun_prop
  have hC : ComputableInPolyTime
      (fun xw : DepthOverheadInstance × DepthWitness ↦ xw.1.circuit.map (List.map gateToRaw))
      encIn encRawCircuit := by
    have h1 : ComputableInPolyTime (fun xw : DepthOverheadInstance × DepthWitness ↦ xw.1.circuit)
        encIn encCircuitCode := by fun_prop
    exact mapWithInput h1 (mapWithInput (snd _ _) (computableInPolyTime_gateToRaw.comp (snd _ _)))
  have hsegs : ComputableInPolyTime (fun xw : DepthOverheadInstance × DepthWitness ↦ xw.2.1)
      encIn (encList encRawCircuit) := by fun_prop
  have htail : ComputableInPolyTime (fun xw : DepthOverheadInstance × DepthWitness ↦ xw.2.2)
      encIn encRawCircuit := by fun_prop
  have hpairs : ComputableInPolyTime
      (fun xw : DepthOverheadInstance × DepthWitness ↦
        (xw.1.circuit.map (List.map gateToRaw)).zip xw.2.1)
      encIn (encList (encPair encRawLayer encRawCircuit)) :=
    (zip encRawLayer encRawCircuit).comp (hC.prod hsegs)
  have h1 : ComputableInPolyTime
      (fun xw : DepthOverheadInstance × DepthWitness ↦ isConnectedBool xw.1.graph)
      encIn encBool := by fun_prop
  have h2 : ComputableInPolyTime
      (fun xw : DepthOverheadInstance × DepthWitness ↦
        validCircuitBool xw.1.graph.distinctVertices.length
          (xw.1.circuit.map (List.map gateToRaw)))
      encIn encBool :=
    computableInPolyTime_validCircuitBool.comp (hn.prod hC)
  have h3 : ComputableInPolyTime
      (fun xw : DepthOverheadInstance × DepthWitness ↦
        decide (0 < (xw.1.circuit.map (List.map gateToRaw)).length))
      encIn encBool := by fun_prop
  have h4 : ComputableInPolyTime
      (fun xw : DepthOverheadInstance × DepthWitness ↦
        decide (xw.2.1.length = (xw.1.circuit.map (List.map gateToRaw)).length))
      encIn encBool := by fun_prop
  have h5 : ComputableInPolyTime
      (fun xw : DepthOverheadInstance × DepthWitness ↦
        xw.2.1.all fun seg ↦ seg.all (compliantLayerBool xw.1.graph))
      encIn encBool :=
    allWithInput hsegs
      (allWithInput (snd _ _)
        (computableInPolyTime_compliantLayerBool.comp
          (((hG.comp (fst _ _)).comp (fst _ _)).prod (snd _ _))))
  have h6 : ComputableInPolyTime
      (fun xw : DepthOverheadInstance × DepthWitness ↦
        xw.2.2.all fun L' ↦ compliantLayerBool xw.1.graph L' && swapOnlyLayerBool L')
      encIn encBool :=
    allWithInput htail
      (bool_and'
        (computableInPolyTime_compliantLayerBool.comp ((hG.comp (fst _ _)).prod (snd _ _)))
        (computableInPolyTime_swapOnlyLayerBool.comp (snd _ _)))
  have hσ_in : ComputableInPolyTime
      (fun q : (DepthOverheadInstance × DepthWitness) × ℕ ↦
        layoutAfter q.1.1.graph.distinctVertices.length
          (((q.1.1.circuit.map (List.map gateToRaw)).zip q.1.2.1).take q.2))
      (encPair encIn encUnary) (encList encUnary) :=
    computableInPolyTime_layoutAfter (hn.comp (fst _ _))
      (listTakeWithInput (hpairs.comp (fst _ _)) (snd _ _))
  have hextract : ComputableInPolyTime
      (fun q : (DepthOverheadInstance × DepthWitness) × ℕ ↦
        extractSegNonSwap q.1.1.graph.distinctVertices.length
          (q.1.2.1.getD q.2 [])
          (layoutAfter q.1.1.graph.distinctVertices.length
            (((q.1.1.circuit.map (List.map gateToRaw)).zip q.1.2.1).take q.2)))
      (encPair encIn encUnary) (encList encRawGate) :=
    computableInPolyTime_extractSegNonSwap (hn.comp (fst _ _))
      (listGetDWithInput (hsegs.comp (fst _ _)) (snd _ _) []) hσ_in
      (fun q ↦ (length_layoutAfter _ _).le)
      (fun q ↦ mem_layoutAfter_lt _)
  have hC_ns : ComputableInPolyTime
      (fun q : (DepthOverheadInstance × DepthWitness) × ℕ ↦
        ((q.1.1.circuit.map (List.map gateToRaw)).getD q.2 []).filter fun g ↦ decide (g.1 < 4))
      (encPair encIn encUnary) (encList encRawGate) :=
    filterWithInput (listGetDWithInput (hC.comp (fst _ _)) (snd _ _) []) (by fun_prop)
  have h7 : ComputableInPolyTime
      (fun xw : DepthOverheadInstance × DepthWitness ↦
        (List.range (xw.1.circuit.map (List.map gateToRaw)).length).all fun i ↦
          permRawListBool
            (extractSegNonSwap xw.1.graph.distinctVertices.length
              (xw.2.1.getD i [])
              (layoutAfter xw.1.graph.distinctVertices.length
                (((xw.1.circuit.map (List.map gateToRaw)).zip xw.2.1).take i)))
            (((xw.1.circuit.map (List.map gateToRaw)).getD i []).filter fun g ↦ decide (g.1 < 4)))
      encIn encBool :=
    allWithInput (by fun_prop) (computableInPolyTime_permRawListBool.comp (hextract.prod hC_ns))
  have hlayout_end : ComputableInPolyTime
      (fun xw : DepthOverheadInstance × DepthWitness ↦
        layoutAfter xw.1.graph.distinctVertices.length
          ((xw.1.circuit.map (List.map gateToRaw)).zip xw.2.1))
      encIn (encList encUnary) :=
    computableInPolyTime_layoutAfter hn hpairs
  have h8 : ComputableInPolyTime
      (fun xw : DepthOverheadInstance × DepthWitness ↦
        decide (evalSegPerm xw.1.graph.distinctVertices.length xw.2.2
          (layoutAfter xw.1.graph.distinctVertices.length
            ((xw.1.circuit.map (List.map gateToRaw)).zip xw.2.1)) =
          List.range xw.1.graph.distinctVertices.length))
      encIn encBool := by
    have hev := computableInPolyTime_evalSegPerm hn htail hlayout_end
      (fun xw ↦ (length_layoutAfter _ _).le) (fun xw ↦ mem_layoutAfter_lt _)
    exact hev.decide_eq' (by fun_prop)
  have htot_unary : ComputableInPolyTime
      (fun xw : DepthOverheadInstance × DepthWitness ↦ xw.2.1.flatten.length + xw.2.2.length)
      encIn encUnary := by
    have hflat : ComputableInPolyTime
        (fun xw : DepthOverheadInstance × DepthWitness ↦ xw.2.1.flatten)
        encIn encRawCircuit := (flatten encRawLayer).comp hsegs
    have hl1 : ComputableInPolyTime
        (fun xw : DepthOverheadInstance × DepthWitness ↦ xw.2.1.flatten.length)
        encIn encUnary := (length encRawLayer).comp hflat
    have hl2 : ComputableInPolyTime
        (fun xw : DepthOverheadInstance × DepthWitness ↦ xw.2.2.length)
        encIn encUnary := (length encRawLayer).comp htail
    fun_prop
  have hClen_bin : ComputableInPolyTime
      (fun xw : DepthOverheadInstance × DepthWitness ↦
        (xw.1.circuit.map (List.map gateToRaw)).length)
      encIn encNat :=
    unary_to_binary.comp ((length encRawLayer).comp hC)
  have htot_bin : ComputableInPolyTime
      (fun xw : DepthOverheadInstance × DepthWitness ↦ xw.2.1.flatten.length + xw.2.2.length)
      encIn encNat :=
    unary_to_binary.comp htot_unary
  have h9 : ComputableInPolyTime
      (fun xw : DepthOverheadInstance × DepthWitness ↦
        decide ((((xw.2.1.flatten.length + xw.2.2.length : ℕ) : ℚ) /
          (((xw.1.circuit.map (List.map gateToRaw)).length : ℕ) : ℚ)) ≤ xw.1.alpha))
      encIn encBool :=
    rat_le' (rat_div' (rat_natCast.comp htot_bin) (rat_natCast.comp hClen_bin)) (by fun_prop)
  exact bool_and' (bool_and' (bool_and' (bool_and' (bool_and' (bool_and' (bool_and'
    (bool_and' h1 h2) h3) h4) h5) h6) h7) h8) h9

end Papers.arxiv_2402_02403
