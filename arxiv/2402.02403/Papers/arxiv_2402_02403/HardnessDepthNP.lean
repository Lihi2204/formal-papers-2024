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

public import Papers.arxiv_2402_02403.HardnessDepthVerifier

import Mathlib.Data.List.GetD
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2402_02403.Characterization

/-!
# Depth Overhead Decision Problem: Membership in NP

This module proves soundness, completeness, and polynomial witness size bounds for
`checkDepthWitness` (`HardnessDepthVerifier.lean`), establishing
`depthOverheadDecision_mem_NP : DepthOverheadDecision ∈ NP encDepthOverheadInstance`
(first half of **Theorem 11**, `thm:depthoverhead_npc`, Appendix A of arXiv:2402.02403).
-/

public section

namespace Papers.arxiv_2402_02403

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime SimpleGraph

/-! ### Semantic Correspondence Between Raw Operations and `LayeredCircuit` -/

private def EncodesPerm {n : ℕ} (σ : List ℕ) (π : Equiv.Perm (Fin n)) : Prop :=
  σ.length = n ∧ ∀ i : Fin n, σ.getD i.1 0 = (π i).1

private theorem encodesPerm_range (n : ℕ) :
    EncodesPerm (List.range n) (1 : Equiv.Perm (Fin n)) :=
  ⟨List.length_range, fun i ↦ by
    rw [List.getD_eq_getElem _ _ (by simp [i.2]), List.getElem_range]; rfl⟩

private theorem encodesPerm_idxOf {n : ℕ} {σ : List ℕ} {π : Equiv.Perm (Fin n)}
    (hσ : EncodesPerm σ π) (w : Fin n) :
    σ.idxOf w.1 = (π⁻¹ w).1 := by
  have hlen : σ.length = n := hσ.1
  have hget : ∀ i : Fin n, σ[i.1]'(by omega) = (π i).1 := fun i ↦ by
    rw [← List.getD_eq_getElem _ 0 (by omega)]; exact hσ.2 i
  have hmem : w.1 ∈ σ := by
    have hidx : (π⁻¹ w).1 < σ.length := by rw [hlen]; exact (π⁻¹ w).2
    rw [← show σ[(π⁻¹ w).1]'hidx = w.1 by simpa using hget (π⁻¹ w)]
    exact List.getElem_mem hidx
  have hlt : σ.idxOf w.1 < n := by
    have hlt' := List.idxOf_lt_length_of_mem hmem
    omega
  have hval : (π ⟨σ.idxOf w.1, hlt⟩).1 = w.1 := by
    rw [← hget ⟨σ.idxOf w.1, hlt⟩]
    exact List.getElem_idxOf (List.idxOf_lt_length_of_mem hmem)
  have hfin : (⟨σ.idxOf w.1, hlt⟩ : Fin n) = π⁻¹ w := by
    apply π.injective
    have hinv : π (π⁻¹ w) = w := by simp
    rw [hinv]
    exact Fin.ext hval
  exact congrArg Fin.val hfin

private theorem toLayer_congr {n : ℕ} {L₁ L₂ : LayerCode} (h : L₁ = L₂)
    (h1 : ValidLayerCode n L₁) (h2 : ValidLayerCode n L₂) :
    LayerCode.toLayer L₁ h1 = LayerCode.toLayer L₂ h2 := by
  subst h; rfl

private theorem toLayeredCircuit_congr {n : ℕ} {C₁ C₂ : CircuitCode} (h : C₁ = C₂)
    (h1 : ValidCircuitCode n C₁) (h2 : ValidCircuitCode n C₂) :
    CircuitCode.toLayeredCircuit C₁ h1 = CircuitCode.toLayeredCircuit C₂ h2 := by
  subst h; rfl

private theorem attach_map_toGateOp_eq {n : ℕ} {l₁ l₂ : List RawGate} (heq : l₁ = l₂)
    (h1 : ∀ r ∈ l₁, ValidGateCode n (rawToGate r))
    (h2 : ∀ r ∈ l₂, ValidGateCode n (rawToGate r)) :
    (l₁.attach.map fun ⟨r, hr⟩ ↦ (rawToGate r).toGateOp (h1 r hr)) =
      l₂.attach.map fun ⟨r, hr⟩ ↦ (rawToGate r).toGateOp (h2 r hr) := by
  subst heq; rfl

private theorem flatMap_gateCodeWires_map_rawToGate (L : RawLayer) :
    (L.map rawToGate).flatMap gateCodeWires = L.flatMap rawGateWires := by
  rw [List.flatMap_map]
  rfl

private theorem toLayer_map_rawToGate_gates {n : ℕ} (R : RawLayer)
    (hR : ValidLayerCode n (R.map rawToGate)) :
    (LayerCode.toLayer (R.map rawToGate) hR).gates =
      R.attach.map fun ⟨r, hr⟩ ↦
        (rawToGate r).toGateOp (hR.1 (rawToGate r) (List.mem_map.mpr ⟨r, hr, rfl⟩)) := by
  induction R with
  | nil =>
    change (LayerCode.toLayer [] hR).gates = _
    rw [LayerCode.toLayer_nil, Layer.gates_empty]
    rfl
  | cons r rest ih =>
    have hrest : ValidLayerCode n (rest.map rawToGate) :=
      ⟨fun x hx ↦ hR.1 x (List.mem_cons_of_mem _ hx),
        (List.nodup_append.mp (by simpa [List.flatMap_cons] using hR.2)).2.1⟩
    change (LayerCode.toLayer (rawToGate r :: rest.map rawToGate) hR).gates = _
    rw [LayerCode.toLayer_cons_gates (rawToGate r) (rest.map rawToGate) hR hrest,
      ih hrest, List.attach_cons, List.map_cons, List.map_map]
    rfl

private theorem applyRawLayerSwap_eq_swapPerm {n : ℕ} {L : RawLayer}
    (hL : ValidLayerCode n (L.map rawToGate)) (i : Fin n) :
    applyRawLayerSwap n L i.1 = ((LayerCode.toLayer (L.map rawToGate) hL).swapPerm i).1 := by
  have haux : ∀ (R : RawLayer) (hR : ValidLayerCode n (R.map rawToGate)),
      applyRawLayerSwap n R i.1 = ((LayerCode.toLayer (R.map rawToGate) hR).swapPerm i).1 := by
    intro R
    induction R with
    | nil =>
      intro hR
      have h1 : (LayerCode.toLayer ([] : LayerCode) hR).swapPerm = 1 := by
        rw [LayerCode.toLayer_nil]
        exact Layer.swapPerm_eq_one_of_gates_nil (Layer.gates_empty n)
      simp only [List.map_nil, h1, Equiv.Perm.coe_one, id_eq]
      exact applyRawLayerSwap_nil i.2
    | cons g rest ih =>
      intro hR
      have hrest : ValidLayerCode n (rest.map rawToGate) :=
        ⟨fun x hx ↦ hR.1 x (List.mem_cons_of_mem _ hx),
          (List.nodup_append.mp (by simpa [List.flatMap_cons] using hR.2)).2.1⟩
      have hdisj_g : ∀ r ∈ rest, ∀ x ∈ rawGateWires g, x ∉ rawGateWires r := by
        intro r hr x hxg hxr
        have hnd := (List.nodup_append.mp
          (by simpa [flatMap_gateCodeWires_map_rawToGate] using hR.2)).2.2
        exact hnd x hxg x (List.mem_flatMap.mpr ⟨r, hr, hxr⟩) rfl
      have hg_valid : ValidGateCode n (rawToGate g) := hR.1 (rawToGate g) List.mem_cons_self
      have hsp_cons :
          (LayerCode.toLayer ((g :: rest).map rawToGate) hR).swapPerm =
            (LayerCode.toLayer (rest.map rawToGate) hrest).swapPerm *
              ((rawToGate g).toGateOp hg_valid).swapPerm :=
        LayerCode.toLayer_cons_swapPerm (rawToGate g) (rest.map rawToGate) hR hrest
      rw [hsp_cons, Equiv.Perm.mul_apply]
      by_cases hhit :
          (decide (g.1 = 4) && (decide (g.2.1 = i.1) || decide (g.2.2 = i.1))) = true
      · simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hhit
        rcases hhit with ⟨hg4, h1 | h2⟩
        · have hq1_lt : g.2.1 < n := by
            rcases hg_valid with h | h <;>
              simp only [rawToGate_tag, rawToGate_q₁, rawToGate_q₂] at h <;> omega
          have hq2_lt : g.2.2 < n := by
            rcases hg_valid with h | h <;>
              simp only [rawToGate_tag, rawToGate_q₁, rawToGate_q₂] at h <;> omega
          have hne_fin : (⟨g.2.1, hq1_lt⟩ : Fin n) ≠ ⟨g.2.2, hq2_lt⟩ := by
            rcases hg_valid with h | h
            · simp only [rawToGate_tag] at h; omega
            · simp only [rawToGate_q₁, rawToGate_q₂] at h
              intro heq; exact h.2.2.2 (congrArg Fin.val heq)
          have hg_op : (rawToGate g).toGateOp hg_valid =
              GateOp.swap ⟨g.2.1, hq1_lt⟩ ⟨g.2.2, hq2_lt⟩ hne_fin :=
            GateCode.toGateOp_tag4 hg_valid hg4 hq1_lt hq2_lt hne_fin
          have hi_eq : (⟨g.2.1, hq1_lt⟩ : Fin n) = i := Fin.ext h1
          have hsw_i : ((rawToGate g).toGateOp hg_valid).swapPerm i = ⟨g.2.2, hq2_lt⟩ := by
            rw [hg_op, GateOp.swapPerm_swap, hi_eq, Equiv.swap_apply_left]
          have hfix_rest : (LayerCode.toLayer (rest.map rawToGate) hrest).swapPerm ⟨g.2.2, hq2_lt⟩ =
              ⟨g.2.2, hq2_lt⟩ := by
            refine Layer.swapPerm_apply_of_forall_notMem fun op hop ↦ ?_
            rcases (LayerCode.mem_gates_toLayer_iff hrest op).mp hop with ⟨gc, hgc, rfl⟩
            rcases List.mem_map.mp hgc with ⟨r, hr, rfl⟩
            rw [GateCode.mem_wires_toGateOp_iff]
            exact hdisj_g r hr g.2.2 (by rw [rawGateWires_of_ge (by omega)]; simp)
          rw [hsw_i, hfix_rest]
          exact applyRawLayerSwap_cons_hit_left hg4 h1 hq2_lt
        · have hq1_lt : g.2.1 < n := by
            rcases hg_valid with h | h <;>
              simp only [rawToGate_tag, rawToGate_q₁, rawToGate_q₂] at h <;> omega
          have hq2_lt : g.2.2 < n := by
            rcases hg_valid with h | h <;>
              simp only [rawToGate_tag, rawToGate_q₁, rawToGate_q₂] at h <;> omega
          have hne_fin : (⟨g.2.1, hq1_lt⟩ : Fin n) ≠ ⟨g.2.2, hq2_lt⟩ := by
            rcases hg_valid with h | h
            · simp only [rawToGate_tag] at h; omega
            · simp only [rawToGate_q₁, rawToGate_q₂] at h
              intro heq; exact h.2.2.2 (congrArg Fin.val heq)
          have hg_op : (rawToGate g).toGateOp hg_valid =
              GateOp.swap ⟨g.2.1, hq1_lt⟩ ⟨g.2.2, hq2_lt⟩ hne_fin :=
            GateCode.toGateOp_tag4 hg_valid hg4 hq1_lt hq2_lt hne_fin
          have hne_g : g.2.1 ≠ i.1 := by
            rcases hg_valid with h | h <;>
              simp only [rawToGate_tag, rawToGate_q₁, rawToGate_q₂] at h <;> omega
          have hi_eq : (⟨g.2.2, hq2_lt⟩ : Fin n) = i := Fin.ext h2
          have hsw_i : ((rawToGate g).toGateOp hg_valid).swapPerm i = ⟨g.2.1, hq1_lt⟩ := by
            rw [hg_op, GateOp.swapPerm_swap, hi_eq, Equiv.swap_apply_right]
          have hfix_rest : (LayerCode.toLayer (rest.map rawToGate) hrest).swapPerm ⟨g.2.1, hq1_lt⟩ =
              ⟨g.2.1, hq1_lt⟩ := by
            refine Layer.swapPerm_apply_of_forall_notMem fun op hop ↦ ?_
            rcases (LayerCode.mem_gates_toLayer_iff hrest op).mp hop with ⟨gc, hgc, rfl⟩
            rcases List.mem_map.mp hgc with ⟨r, hr, rfl⟩
            rw [GateCode.mem_wires_toGateOp_iff]
            exact hdisj_g r hr g.2.1 (by rw [rawGateWires_of_ge (by omega)]; simp)
          rw [hsw_i, hfix_rest]
          exact applyRawLayerSwap_cons_hit_right hg4 h2 hne_g hq1_lt
      · have hnot :
            (decide (g.1 = 4) && (decide (g.2.1 = i.1) || decide (g.2.2 = i.1))) = false :=
          Bool.eq_false_iff.mpr hhit
        have hg_fix : ((rawToGate g).toGateOp hg_valid).swapPerm i = i := by
          by_cases hg4 : g.1 = 4
          · simp only [hg4, decide_true, Bool.true_and, Bool.or_eq_false_iff,
              decide_eq_false_iff_not] at hnot
            refine GateOp.swapPerm_apply_of_notMem ?_
            rw [GateCode.mem_wires_toGateOp_iff, gateCodeWires_of_ge (by simp [hg4])]
            simp [Ne.symm hnot.1, Ne.symm hnot.2]
          · have hns : ((rawToGate g).toGateOp hg_valid).isSwap = false := by
              rw [GateCode.isSwap_toGateOp]; simp [hg4]
            cases hop : (rawToGate g).toGateOp hg_valid with
            | single _ _ => simp
            | two _ _ _ _ => simp
            | swap _ _ _ => rw [hop] at hns; simp at hns
        rw [hg_fix, ← ih hrest]
        exact applyRawLayerSwap_cons_miss hnot
  exact haux L hL

private theorem evalSegPerm_encodesPerm {n : ℕ} {seg : RawCircuit}
    (hseg : ValidCircuitCode n (seg.map (List.map rawToGate)))
    {σ : List ℕ} {π : Equiv.Perm (Fin n)} (hσ : EncodesPerm σ π) :
    EncodesPerm (evalSegPerm n seg σ)
      (LayeredCircuit.swapPerm (CircuitCode.toLayeredCircuit (seg.map (List.map rawToGate)) hseg) *
        π) := by
  induction seg generalizing σ π with
  | nil =>
    simpa [evalSegPerm_nil, CircuitCode.toLayeredCircuit_nil] using hσ
  | cons L' rest ih =>
    have hL' : ValidLayerCode n (L'.map rawToGate) := hseg _ List.mem_cons_self
    have hrest : ValidCircuitCode n (rest.map (List.map rawToGate)) := fun M hM ↦
      hseg M (List.mem_cons_of_mem _ hM)
    have hσ' : EncodesPerm (σ.map (applyRawLayerSwap n L'))
        ((LayerCode.toLayer (L'.map rawToGate) hL').swapPerm * π) := by
      refine ⟨by rw [List.length_map, hσ.1], fun i ↦ ?_⟩
      have hi : i.1 < σ.length := by rw [hσ.1]; exact i.2
      rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_map,
        ← List.getD_eq_getElem _ 0 hi, hσ.2 i]
      exact applyRawLayerSwap_eq_swapPerm hL' (π i)
    have hrec := ih hrest hσ'
    have hcc : CircuitCode.toLayeredCircuit ((L' :: rest).map (List.map rawToGate)) hseg =
        LayerCode.toLayer (L'.map rawToGate) hL' ::
          CircuitCode.toLayeredCircuit (rest.map (List.map rawToGate)) hrest :=
      CircuitCode.toLayeredCircuit_cons (L'.map rawToGate) (rest.map (List.map rawToGate))
        hseg hrest
    rw [evalSegPerm_cons, hcc, LayeredCircuit.swapPerm_cons, mul_assoc]
    exact hrec

private theorem stepOuterPerm_encodesPerm {n : ℕ} {L : RawLayer} {seg : RawCircuit}
    (hL : ValidLayerCode n (L.map rawToGate))
    (hseg : ValidCircuitCode n (seg.map (List.map rawToGate)))
    {σ : List ℕ} {π : Equiv.Perm (Fin n)} (hσ : EncodesPerm σ π) :
    EncodesPerm (stepOuterPerm n σ (L, seg))
      (LayeredCircuit.swapPerm (CircuitCode.toLayeredCircuit (seg.map (List.map rawToGate)) hseg) *
        π * (LayerCode.toLayer (L.map rawToGate) hL).swapPerm) := by
  have hend := evalSegPerm_encodesPerm hseg hσ
  refine ⟨length_stepOuterPerm n σ (L, seg), fun j ↦ ?_⟩
  rw [getD_stepOuterPerm j.2 σ (L, seg)]
  dsimp only
  rw [applyRawLayerSwap_eq_swapPerm hL j]
  have hget := hend.2 ((LayerCode.toLayer (L.map rawToGate) hL).swapPerm j)
  rw [hget, ite_eq_left (Fin.isLt _)]
  rfl

private theorem pullBackRawGate_valid_and_eq {n : ℕ} {σ : List ℕ} {π : Equiv.Perm (Fin n)}
    (hσ : EncodesPerm σ π) {g : RawGate} (hg : ValidGateCode n (rawToGate g)) :
    ∃ hpb : ValidGateCode n (rawToGate (pullBackRawGate σ g)),
      (rawToGate (pullBackRawGate σ g)).toGateOp hpb =
        ((rawToGate g).toGateOp hg).mapWires π⁻¹ := by
  have hpb_eq : rawToGate (pullBackRawGate σ g) = (rawToGate g).mapWires π⁻¹ hg := by
    have hg' := hg
    rcases hg' with ⟨ht, h1, h2⟩ | ⟨ht, h1, h2, _⟩
    · simp only [rawToGate_tag, rawToGate_q₁, rawToGate_q₂] at ht h1 h2
      rw [pullBackRawGate_of_lt ht, GateCode.mapWires_of_lt π⁻¹ hg (by simp [ht]) (by simp [h1])]
      exact GateCode.ext rfl (encodesPerm_idxOf hσ ⟨g.2.1, h1⟩) rfl
    · simp only [rawToGate_tag, rawToGate_q₁, rawToGate_q₂] at ht h1 h2
      have hnlt : ¬ g.1 < 3 := by omega
      rw [pullBackRawGate_of_ge hnlt,
        GateCode.mapWires_of_ge π⁻¹ hg (by simp [hnlt]) (by simp [h1]) (by simp [h2])]
      exact GateCode.ext rfl (encodesPerm_idxOf hσ ⟨g.2.1, h1⟩)
        (encodesPerm_idxOf hσ ⟨g.2.2, h2⟩)
  refine ⟨hpb_eq ▸ GateCode.valid_mapWires π⁻¹ hg, ?_⟩
  simpa [hpb_eq] using GateCode.toGateOp_mapWires π⁻¹ hg

private theorem layer_nonSwapGates_eq_filter {n : ℕ} {L : RawLayer}
    (hL : ValidLayerCode n (L.map rawToGate)) :
    (LayerCode.toLayer (L.map rawToGate) hL).nonSwapGates =
      (L.filter fun g ↦ decide (g.1 < 4)).attach.map fun ⟨r, hr⟩ ↦
        (rawToGate r).toGateOp (hL.1 (rawToGate r)
          (List.mem_map.mpr ⟨r, (List.mem_filter.mp hr).1, rfl⟩)) := by
  induction L with
  | nil =>
    change (LayerCode.toLayer [] hL).nonSwapGates = _
    rw [LayerCode.toLayer_nil,
      (Layer.nonSwapGates_eq_nil_iff (Layer.empty n)).mpr Layer.isSwapLayer_empty]
    rfl
  | cons r rest ih =>
    have hrest : ValidLayerCode n (rest.map rawToGate) :=
      ⟨fun x hx ↦ hL.1 x (List.mem_cons_of_mem _ hx),
        (List.nodup_append.mp (by simpa [List.flatMap_cons] using hL.2)).2.1⟩
    have hr_v : ValidGateCode n (rawToGate r) := hL.1 (rawToGate r) List.mem_cons_self
    change (LayerCode.toLayer (rawToGate r :: rest.map rawToGate) hL).nonSwapGates = _
    rw [LayerCode.toLayer_cons_nonSwapGates (rawToGate r) (rest.map rawToGate) hL hrest,
      ih hrest]
    have hcases : (r.1 = 4 ∧ decide (r.1 < 4) = false) ∨ (r.1 ≠ 4 ∧ decide (r.1 < 4) = true) := by
      rcases hr_v with ⟨ht, _, _⟩ | ⟨ht, _, _, _⟩ <;> simp only [rawToGate_tag] at ht
      · exact Or.inr ⟨by omega, decide_eq_true (by omega)⟩
      · rcases ht with h3 | h4
        · exact Or.inr ⟨by omega, decide_eq_true (by omega)⟩
        · exact Or.inl ⟨h4, decide_eq_false (by omega)⟩
    rcases hcases with ⟨h4, hf⟩ | ⟨h4, ht⟩
    · have hfilt : (r :: rest).filter (fun g ↦ decide (g.1 < 4)) =
          rest.filter fun g ↦ decide (g.1 < 4) := by
        rw [List.filter_cons, hf]; rfl
      have htag : (rawToGate r).tag = 4 := h4
      rw [ite_eq_left htag, List.nil_append]
      refine List.ext_getElem (by simp [hfilt]) fun k hk1 hk2 ↦ ?_
      simp only [List.getElem_map, List.getElem_attach]
      have hge : (rest.filter fun g ↦ decide (g.1 < 4))[k]'(by simpa using hk1) =
          ((r :: rest).filter fun g ↦ decide (g.1 < 4))[k]'(by simpa using hk2) := by
        simp [hfilt]
      congr 1
      exact congrArg rawToGate hge
    · have hfilt : (r :: rest).filter (fun g ↦ decide (g.1 < 4)) =
          r :: rest.filter fun g ↦ decide (g.1 < 4) := by
        rw [List.filter_cons, ht]; rfl
      have htag : (rawToGate r).tag ≠ 4 := h4
      rw [ite_eq_right htag, List.singleton_append]
      refine List.ext_getElem (by simp [hfilt]) fun k hk1 hk2 ↦ ?_
      cases k with
      | zero =>
        simp only [List.getElem_cons_zero, List.getElem_map, List.getElem_attach]
        have hge : r = ((r :: rest).filter fun g ↦ decide (g.1 < 4))[0]'(by simpa using hk2) := by
          simp [hfilt]
        congr 1
        exact congrArg rawToGate hge
      | succ j =>
        simp only [List.getElem_cons_succ, List.getElem_map, List.getElem_attach]
        have hge : (rest.filter fun g ↦ decide (g.1 < 4))[j]'(by simpa using hk1) =
            ((r :: rest).filter fun g ↦ decide (g.1 < 4))[j + 1]'(by simpa using hk2) := by
          simp [hfilt]
        congr 1
        exact congrArg rawToGate hge

private theorem extractSegNonSwap_valid_and_eq {n : ℕ} {seg : RawCircuit}
    (hseg : ValidCircuitCode n (seg.map (List.map rawToGate)))
    {σ : List ℕ} {π : Equiv.Perm (Fin n)} (hσ : EncodesPerm σ π) :
    ∃ hval : ∀ r ∈ extractSegNonSwap n seg σ, ValidGateCode n (rawToGate r),
      ((extractSegNonSwap n seg σ).attach.map fun ⟨r, hr⟩ ↦
          (rawToGate r).toGateOp (hval r hr)) =
        (LayeredCircuit.extractNonSwap π
          (CircuitCode.toLayeredCircuit (seg.map (List.map rawToGate)) hseg)).1 := by
  induction seg generalizing σ π with
  | nil =>
    refine ⟨(fun _ h ↦ nomatch h), ?_⟩
    have hnil : CircuitCode.toLayeredCircuit (([] : RawCircuit).map (List.map rawToGate)) hseg =
        [] := CircuitCode.toLayeredCircuit_nil hseg
    rw [hnil, LayeredCircuit.extractNonSwap_nil_fst]
    rfl
  | cons L' rest ih =>
    have hL' : ValidLayerCode n (L'.map rawToGate) := hseg _ List.mem_cons_self
    have hrest : ValidCircuitCode n (rest.map (List.map rawToGate)) := fun M hM ↦
      hseg M (List.mem_cons_of_mem _ hM)
    have hσ' : EncodesPerm (σ.map (applyRawLayerSwap n L'))
        ((LayerCode.toLayer (L'.map rawToGate) hL').swapPerm * π) := by
      refine ⟨by rw [List.length_map, hσ.1], fun i ↦ ?_⟩
      have hi : i.1 < σ.length := by rw [hσ.1]; exact i.2
      rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_map,
        ← List.getD_eq_getElem _ 0 hi, hσ.2 i]
      exact applyRawLayerSwap_eq_swapPerm hL' (π i)
    obtain ⟨hrest_v, hrest_eq⟩ := ih hrest hσ'
    have hex_cons : extractSegNonSwap n (L' :: rest) σ =
        ((L'.filter fun g ↦ decide (g.1 < 4)).map (pullBackRawGate σ)) ++
          extractSegNonSwap n rest (σ.map (applyRawLayerSwap n L')) :=
      extractSegNonSwap_cons n L' rest σ
    have hhead_v : ∀ r ∈ (L'.filter fun g ↦ decide (g.1 < 4)).map (pullBackRawGate σ),
        ValidGateCode n (rawToGate r) := by
      intro r hr
      rcases List.mem_map.mp hr with ⟨g, hg, rfl⟩
      have hg_v : ValidGateCode n (rawToGate g) :=
        hL'.1 (rawToGate g) (List.mem_map.mpr ⟨g, (List.mem_filter.mp hg).1, rfl⟩)
      exact (pullBackRawGate_valid_and_eq hσ hg_v).1
    have hall_v : ∀ r ∈ extractSegNonSwap n (L' :: rest) σ, ValidGateCode n (rawToGate r) := by
      rw [hex_cons]
      intro r hr
      rcases List.mem_append.mp hr with h1 | h2
      · exact hhead_v r h1
      · exact hrest_v r h2
    refine ⟨hall_v, ?_⟩
    have hmap_append : ∀ (l₁ l₂ : List RawGate) (h1 : ∀ r ∈ l₁, ValidGateCode n (rawToGate r))
        (h2 : ∀ r ∈ l₂, ValidGateCode n (rawToGate r))
        (h12 : ∀ r ∈ l₁ ++ l₂, ValidGateCode n (rawToGate r)),
        (l₁ ++ l₂).attach.map (fun ⟨r, hr⟩ ↦ (rawToGate r).toGateOp (h12 r hr)) =
          l₁.attach.map (fun ⟨r, hr⟩ ↦ (rawToGate r).toGateOp (h1 r hr)) ++
          l₂.attach.map (fun ⟨r, hr⟩ ↦ (rawToGate r).toGateOp (h2 r hr)) := by
      intro l₁ l₂ h1 h2 h12
      induction l₁ with
      | nil => simp
      | cons a t ih1 =>
        simp only [List.cons_append, List.attach_cons, List.map_cons, List.map_map]
        congr 1
        exact ih1 (fun r hr ↦ h1 r (List.mem_cons_of_mem _ hr))
          (fun r hr ↦ h12 r (List.mem_cons_of_mem _ hr))
    have hhead_eq :
        ((L'.filter fun g ↦ decide (g.1 < 4)).map (pullBackRawGate σ)).attach.map
            (fun ⟨r, hr⟩ ↦ (rawToGate r).toGateOp (hhead_v r hr)) =
          (LayerCode.toLayer (L'.map rawToGate) hL').nonSwapGates.map (GateOp.mapWires π⁻¹) := by
      rw [layer_nonSwapGates_eq_filter hL', List.map_map]
      have haux : ∀ (R : List RawGate) (hR : ∀ r ∈ R, ValidGateCode n (rawToGate r))
          (hRm : ∀ r ∈ R.map (pullBackRawGate σ), ValidGateCode n (rawToGate r)),
          (R.map (pullBackRawGate σ)).attach.map
              (fun ⟨r, hr⟩ ↦ (rawToGate r).toGateOp (hRm r hr)) =
            R.attach.map fun ⟨r, hr⟩ ↦ ((rawToGate r).toGateOp (hR r hr)).mapWires π⁻¹ := by
        intro R
        induction R with
        | nil => intro _ _; rfl
        | cons r t ihr =>
          intro hR hRm
          change ((pullBackRawGate σ r :: t.map (pullBackRawGate σ)).attach.map
            fun ⟨x, hx⟩ ↦ (rawToGate x).toGateOp (hRm x hx)) = _
          rw [List.attach_cons, List.attach_cons, List.map_cons, List.map_cons, List.map_map,
            List.map_map]
          congr 1
          · exact (pullBackRawGate_valid_and_eq hσ (hR r List.mem_cons_self)).2
          · exact ihr (fun x hx ↦ hR x (List.mem_cons_of_mem _ hx))
              (fun x hx ↦ hRm x (List.mem_cons_of_mem _ hx))
      simpa [Function.comp_def] using haux (L'.filter fun g ↦ decide (g.1 < 4))
        (fun r hr ↦ hL'.1 (rawToGate r) (List.mem_map.mpr ⟨r, (List.mem_filter.mp hr).1, rfl⟩))
        hhead_v
    have hall_v' : ∀ r ∈ ((L'.filter fun g ↦ decide (g.1 < 4)).map (pullBackRawGate σ)) ++
        extractSegNonSwap n rest (σ.map (applyRawLayerSwap n L')),
        ValidGateCode n (rawToGate r) := fun r hr ↦ hall_v r (hex_cons.symm ▸ hr)
    have hrew := attach_map_toGateOp_eq hex_cons hall_v hall_v'
    have hcc : CircuitCode.toLayeredCircuit ((L' :: rest).map (List.map rawToGate)) hseg =
        LayerCode.toLayer (L'.map rawToGate) hL' ::
          CircuitCode.toLayeredCircuit (rest.map (List.map rawToGate)) hrest :=
      CircuitCode.toLayeredCircuit_cons (L'.map rawToGate) (rest.map (List.map rawToGate))
        hseg hrest
    rw [hrew, hmap_append _ _ hhead_v hrest_v, hhead_eq, hrest_eq, hcc,
      LayeredCircuit.extractNonSwap_cons_fst]

/-! ### Soundness of `checkDepthWitness` -/

private theorem checkDepthWitness_sound (x : DepthOverheadInstance) (w : DepthWitness)
    (h : checkDepthWitness (x, w) = true) :
    x ∈ DepthOverheadDecision := by
  rcases w with ⟨segs, tail⟩
  set G := x.graph
  set n := G.distinctVertices.length
  set C := x.circuit.map (List.map gateToRaw)
  have hC_back : C.map (List.map rawToGate) = x.circuit := by
    simp only [C, List.map_map]
    conv_rhs => rw [← List.map_id x.circuit]
    refine List.map_congr_left fun L _ ↦ ?_
    simp [Function.comp_def, rawToGate_gateToRaw]
  rcases (checkDepthWitness_eq_true_iff x segs tail).mp h with
    ⟨hconn, hvalid_raw, hposC, hlen_segs, hsegs_comp, htail_comp, hmatch_segs, htail_id, hratio_q⟩
  have hvalid : ValidCircuitCode n x.circuit := hC_back ▸ hvalid_raw
  have hpos : 0 < x.circuit.length := by simpa [C] using hposC
  rw [mem_depthOverheadDecision_iff]
  refine ⟨hconn, hvalid, hpos, ?_⟩
  have hsegs_valid : ∀ seg ∈ segs, ValidCircuitCode n (seg.map (List.map rawToGate)) := by
    intro seg hseg M hM
    rcases List.mem_map.mp hM with ⟨L', hL', rfl⟩
    exact (hsegs_comp seg hseg L' hL').1
  have htail_valid : ValidCircuitCode n (tail.map (List.map rawToGate)) := by
    intro M hM
    rcases List.mem_map.mp hM with ⟨L', hL', rfl⟩
    exact (htail_comp L' hL').1.1
  have htail_comp_lc :
      LayeredCircuit.IsCompliant (graphOnFin G)
        (CircuitCode.toLayeredCircuit (tail.map (List.map rawToGate)) htail_valid) := by
    refine LayeredCircuit.isCompliant_of_forall fun L hL ↦ ?_
    rcases (CircuitCode.mem_toLayeredCircuit_iff htail_valid L).mp hL with ⟨M, hM, rfl⟩
    rcases List.mem_map.mp hM with ⟨L', hL', rfl⟩
    exact (htail_comp L' hL').1.2
  have htail_sw :
      LayeredCircuit.IsSwapCircuit
        (CircuitCode.toLayeredCircuit (tail.map (List.map rawToGate)) htail_valid) := by
    rw [CircuitCode.isSwapCircuit_toLayeredCircuit_iff]
    intro M hM g hg
    rcases List.mem_map.mp hM with ⟨L', hL', rfl⟩
    rcases List.mem_map.mp hg with ⟨r, hr, rfl⟩
    exact (swapOnlyLayerBool_eq_true_iff L').mp (htail_comp L' hL').2 r hr
  have hbuild : ∀ (l₁ : RawCircuit) (l₂ : List RawCircuit),
      l₁.length = l₂.length →
      ∀ (hl₁ : ValidCircuitCode n (l₁.map (List.map rawToGate)))
        (hl₂ : ∀ seg ∈ l₂,
          ∃ hseg : ValidCircuitCode n (seg.map (List.map rawToGate)),
            LayeredCircuit.IsCompliant (graphOnFin G)
              (CircuitCode.toLayeredCircuit (seg.map (List.map rawToGate)) hseg))
        (σ : List ℕ) (π : Equiv.Perm (Fin n)),
      EncodesPerm σ π →
      (∀ i (hi : i < l₁.length),
        (extractSegNonSwap n (l₂.getD i [])
          ((l₁.zip l₂).take i |>.foldl (stepOuterPerm n) σ)).Perm
          ((l₁.getD i []).filter fun g ↦ decide (g.1 < 4))) →
      evalSegPerm n tail ((l₁.zip l₂).foldl (stepOuterPerm n) σ) = List.range n →
      ∃ C' : LayeredCircuit n,
        LayeredCircuit.depth C' = l₂.flatten.length + tail.length ∧
        LayeredCircuit.IsCompliant (graphOnFin G) C' ∧
        LayeredCircuit.SwapSim π 1 C'
          (CircuitCode.toLayeredCircuit (l₁.map (List.map rawToGate)) hl₁) := by
    intro l₁
    induction l₁ with
    | nil =>
      intro l₂ hlen hl₁ _ σ π hσ _ ht_eq
      cases l₂ with
      | nil =>
        refine ⟨CircuitCode.toLayeredCircuit (tail.map (List.map rawToGate)) htail_valid,
          by simp [CircuitCode.depth_toLayeredCircuit], htail_comp_lc, ?_⟩
        have hnil_l : CircuitCode.toLayeredCircuit (([] : RawCircuit).map (List.map rawToGate))
            hl₁ = [] := CircuitCode.toLayeredCircuit_nil hl₁
        rw [hnil_l, LayeredCircuit.SwapSim.nil_iff]
        refine ⟨htail_sw, ?_⟩
        have ht_enc := evalSegPerm_encodesPerm htail_valid hσ
        simp only [List.zip_nil_left, List.foldl_nil] at ht_eq
        rw [ht_eq] at ht_enc
        ext i
        have h1 := ht_enc.2 i
        rw [(encodesPerm_range n).2 i] at h1
        exact h1.symm
      | cons _ _ => simp at hlen
    | cons L rest₁ ih =>
      intro l₂ hlen hl₁ hl₂ σ π hσ hmatch ht_eq
      cases l₂ with
      | nil => simp at hlen
      | cons seg rest₂ =>
        have hlen_r : rest₁.length = rest₂.length := Nat.succ.inj hlen
        have hL_v : ValidLayerCode n (L.map rawToGate) := hl₁ _ List.mem_cons_self
        have hrest₁_v : ValidCircuitCode n (rest₁.map (List.map rawToGate)) := fun M hM ↦
          hl₁ M (List.mem_cons_of_mem _ hM)
        obtain ⟨hseg_v, hseg_comp⟩ := hl₂ seg List.mem_cons_self
        have hrest₂_v : ∀ s ∈ rest₂,
            ∃ hs : ValidCircuitCode n (s.map (List.map rawToGate)),
              LayeredCircuit.IsCompliant (graphOnFin G)
                (CircuitCode.toLayeredCircuit (s.map (List.map rawToGate)) hs) :=
          fun s hs ↦ hl₂ s (List.mem_cons_of_mem _ hs)
        let σ_mid_l := stepOuterPerm n σ (L, seg)
        let π_mid : Equiv.Perm (Fin n) :=
          LayeredCircuit.swapPerm
              (CircuitCode.toLayeredCircuit (seg.map (List.map rawToGate)) hseg_v) * π *
            (LayerCode.toLayer (L.map rawToGate) hL_v).swapPerm
        have hσ_mid : EncodesPerm σ_mid_l π_mid := stepOuterPerm_encodesPerm hL_v hseg_v hσ
        have hmatch0 := hmatch 0 (Nat.succ_pos _)
        simp only [List.getD_cons_zero, List.take_zero, List.foldl_nil] at hmatch0
        have hmatch_r : ∀ i < rest₁.length,
            (extractSegNonSwap n (rest₂.getD i [])
              ((rest₁.zip rest₂).take i |>.foldl (stepOuterPerm n) σ_mid_l)).Perm
              ((rest₁.getD i []).filter fun g ↦ decide (g.1 < 4)) := by
          intro i hi
          simpa [σ_mid_l, List.zip_cons_cons, List.take_succ_cons, List.foldl_cons] using
            hmatch (i + 1) (Nat.succ_lt_succ hi)
        have ht_r : evalSegPerm n tail ((rest₁.zip rest₂).foldl (stepOuterPerm n) σ_mid_l) =
            List.range n := by
          simpa [σ_mid_l, List.zip_cons_cons, List.foldl_cons] using ht_eq
        obtain ⟨C₂', hd₂, hcp₂, hsim₂⟩ :=
          ih rest₂ hlen_r hrest₁_v hrest₂_v σ_mid_l π_mid hσ_mid hmatch_r ht_r
        let C₁' := CircuitCode.toLayeredCircuit (seg.map (List.map rawToGate)) hseg_v
        refine ⟨C₁' ++ C₂', ?_, LayeredCircuit.isCompliant_append.mpr ⟨hseg_comp, hcp₂⟩, ?_⟩
        · simp only [LayeredCircuit.depth_append, C₁', CircuitCode.depth_toLayeredCircuit,
            List.length_map, hd₂, List.flatten_cons, List.length_append]
          omega
        · have hcc : CircuitCode.toLayeredCircuit ((L :: rest₁).map (List.map rawToGate)) hl₁ =
              LayerCode.toLayer (L.map rawToGate) hL_v ::
                CircuitCode.toLayeredCircuit (rest₁.map (List.map rawToGate)) hrest₁_v :=
            CircuitCode.toLayeredCircuit_cons (L.map rawToGate) (rest₁.map (List.map rawToGate))
              hl₁ hrest₁_v
          rw [hcc, LayeredCircuit.SwapSim.cons_iff]
          refine ⟨C₁', C₂', π_mid, rfl, LayeredCircuit.CompiledLayerSim.mk ?_ ?_, hsim₂⟩
          · classical
            obtain ⟨hex_v, hex_eq⟩ := extractSegNonSwap_valid_and_eq hseg_v hσ
            rw [← hex_eq, layer_nonSwapGates_eq_filter hL_v]
            let f : RawGate → Option (GateOp n) := fun r ↦
              if hr : ValidGateCode n (rawToGate r) then some ((rawToGate r).toGateOp hr)
              else none
            have hperm_opt := hmatch0.map f
            have hmap_some : ∀ (l : List RawGate) (hl : ∀ r ∈ l, ValidGateCode n (rawToGate r)),
                l.map f =
                  (l.attach.map fun ⟨r, hr⟩ ↦ (rawToGate r).toGateOp (hl r hr)).map some := by
              intro l hl
              induction l with
              | nil => rfl
              | cons a t ihl =>
                rw [List.map_cons, List.attach_cons, List.map_cons, List.map_cons]
                congr 1
                · simp [f, hl a List.mem_cons_self]
                · rw [ihl fun r hr ↦ hl r (List.mem_cons_of_mem _ hr)]
                  simp only [List.map_map]
                  rfl
            rw [hmap_some _ hex_v,
              hmap_some _ (fun r hr ↦ hL_v.1 (rawToGate r)
                (List.mem_map.mpr ⟨r, (List.mem_filter.mp hr).1, rfl⟩))] at hperm_opt
            rw [List.perm_iff_count]
            intro op
            have hcnt := List.perm_iff_count.mp hperm_opt (some op)
            have hcs : ∀ l : List (GateOp n), (l.map some).count (some op) = l.count op := by
              intro l
              induction l with
              | nil => rfl
              | cons x t ihx => simp [List.count_cons, ihx]
            rwa [hcs, hcs] at hcnt
          · simp only [π_mid, C₁', mul_assoc, layer_swapPerm_mul_self, mul_one]
  have hsegs_pack : ∀ seg ∈ segs,
      ∃ hseg : ValidCircuitCode n (seg.map (List.map rawToGate)),
        LayeredCircuit.IsCompliant (graphOnFin G)
          (CircuitCode.toLayeredCircuit (seg.map (List.map rawToGate)) hseg) := by
    intro seg hseg
    refine ⟨hsegs_valid seg hseg, LayeredCircuit.isCompliant_of_forall fun L hL ↦ ?_⟩
    rcases (CircuitCode.mem_toLayeredCircuit_iff (hsegs_valid seg hseg) L).mp hL with ⟨M, hM, rfl⟩
    rcases List.mem_map.mp hM with ⟨L', hL', rfl⟩
    exact (hsegs_comp seg hseg L' hL').2
  obtain ⟨C', hd', hcp', hsim'⟩ := hbuild C segs hlen_segs.symm hvalid_raw hsegs_pack
    (List.range n) 1 (encodesPerm_range n) hmatch_segs htail_id
  have heq_C : CircuitCode.toLayeredCircuit (C.map (List.map rawToGate)) hvalid_raw =
      CircuitCode.toLayeredCircuit x.circuit hvalid :=
    toLayeredCircuit_congr hC_back hvalid_raw hvalid
  rw [heq_C] at hsim'
  have hmin : LayeredCircuit.minCompliantDepth (graphOnFin G)
      (CircuitCode.toLayeredCircuit x.circuit hvalid) ≤ segs.flatten.length + tail.length :=
    hd' ▸ LayeredCircuit.minCompliantDepth_le hcp' (LayeredCircuit.SwapEquiv.iff_swapSim.mpr hsim')
  have hdepth_eq : LayeredCircuit.depth (CircuitCode.toLayeredCircuit x.circuit hvalid) =
      C.length := by
    simp [C]
  have hpos_r : (0 : ℝ) < (C.length : ℝ) := Nat.cast_pos.mpr (by simpa [C] using hpos)
  rw [LayeredCircuit.depthOverheadCircuit_eq, hdepth_eq]
  have hle_q : ((segs.flatten.length + tail.length : ℕ) : ℝ) / (C.length : ℝ) ≤ (x.alpha : ℝ) := by
    have hq := (Rat.cast_le (K := ℝ)).mpr hratio_q
    rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast] at hq
    exact hq
  calc (LayeredCircuit.minCompliantDepth (graphOnFin G)
          (CircuitCode.toLayeredCircuit x.circuit hvalid) : ℝ) / (C.length : ℝ)
      ≤ ((segs.flatten.length + tail.length : ℕ) : ℝ) / (C.length : ℝ) :=
        div_le_div_of_nonneg_right (Nat.cast_le.mpr hmin) (le_of_lt hpos_r)
    _ ≤ (x.alpha : ℝ) := hle_q

/-! ### Completeness and Polynomial Witness Size Bound -/

/-- Recover a syntactic `RawGate` from any `GateOp n` in the universal Clifford+T+SWAP gate set. -/
private noncomputable def gateOpToRaw {n : ℕ} : GateOp n → RawGate
  | .swap p q _ => (4, p.1, q.1)
  | .two _ p q _ => (3, p.1, q.1)
  | .single U q =>
    if U = Cslib.Quantum.Gate.hadamard then (0, q.1, 0)
    else if U = Cslib.Quantum.Gate.not then (1, q.1, 0)
    else (2, q.1, 0)

private theorem gateOpToRaw_toGateOp {n : ℕ} {g : GateCode} (hg : ValidGateCode n g) :
    gateOpToRaw (g.toGateOp hg) = gateToRaw g := by
  have hg' := hg
  rcases hg' with ⟨ht, h1, h2⟩ | ⟨ht, h1, h2, hne⟩
  · have hcases : g.tag = 0 ∨ g.tag = 1 ∨ g.tag = 2 := by omega
    rcases hcases with h0 | h1' | h2'
    · rw [GateCode.toGateOp_tag0 hg h0 h1]
      apply Prod.ext
      · simp [gateOpToRaw, h0]
      · exact Prod.ext (by simp [gateOpToRaw]) (by simp [gateOpToRaw, h2])
    · rw [GateCode.toGateOp_tag1 hg h1' h1]
      apply Prod.ext
      · simp [gateOpToRaw, h1', hadamard_ne_not.symm]
      · exact Prod.ext (by simp [gateOpToRaw, hadamard_ne_not.symm])
          (by simp [gateOpToRaw, h2, hadamard_ne_not.symm])
    · rw [GateCode.toGateOp_tag2 hg h2' h1]
      apply Prod.ext
      · simp [gateOpToRaw, h2', hadamard_ne_tGate.symm, not_ne_tGate.symm]
      · exact Prod.ext (by simp [gateOpToRaw, hadamard_ne_tGate.symm, not_ne_tGate.symm])
          (by simp [gateOpToRaw, h2, hadamard_ne_tGate.symm, not_ne_tGate.symm])
  · have hne_f : (⟨g.q₁, h1⟩ : Fin n) ≠ ⟨g.q₂, h2⟩ := fun h ↦ hne (congrArg Fin.val h)
    rcases ht with h3 | h4
    · rw [GateCode.toGateOp_tag3 hg h3 h1 h2 hne_f]
      apply Prod.ext
      · simp [gateOpToRaw, h3]
      · exact Prod.ext (by simp [gateOpToRaw]) (by simp [gateOpToRaw])
    · rw [GateCode.toGateOp_tag4 hg h4 h1 h2 hne_f]
      apply Prod.ext
      · simp [gateOpToRaw, h4]
      · exact Prod.ext (by simp [gateOpToRaw]) (by simp [gateOpToRaw])

private theorem gateOpToRaw_of_mem_code {n : ℕ} {op : GateOp n}
    (hcode : ∃ (g : GateCode) (hg : ValidGateCode n g), g.toGateOp hg = op) :
    ∃ hval : ValidGateCode n (rawToGate (gateOpToRaw op)),
      (rawToGate (gateOpToRaw op)).toGateOp hval = op := by
  rcases hcode with ⟨g, hg, rfl⟩
  rw [gateOpToRaw_toGateOp hg]
  exact ⟨hg, rfl⟩

private theorem layerToRaw_spec {G : Cslib.Complexity.Graph}
    {L : Layer G.distinctVertices.length}
    (hcomp : L.IsCompliant (graphOnFin G))
    (hcode : ∀ op ∈ L.gates,
      ∃ (g : GateCode) (hg : ValidGateCode G.distinctVertices.length g), g.toGateOp hg = op) :
    let R : RawLayer := L.gates.map gateOpToRaw
    compliantLayerBool G R = true ∧
      ∃ hR : ValidLayerCode G.distinctVertices.length (R.map rawToGate),
        LayerCode.toLayer (R.map rawToGate) hR = L := by
  let R : RawLayer := L.gates.map gateOpToRaw
  have hval_r : ∀ r ∈ R, ValidGateCode G.distinctVertices.length (rawToGate r) := by
    intro r hr
    rcases List.mem_map.mp hr with ⟨op, hop, rfl⟩
    exact (gateOpToRaw_of_mem_code (hcode op hop)).1
  have hwires_eq : ∀ op (hop : op ∈ L.gates),
      (rawGateWires (gateOpToRaw op)).Nodup ∧
        ∀ v : Fin G.distinctVertices.length,
          v.1 ∈ rawGateWires (gateOpToRaw op) ↔ v ∈ op.wires := by
    intro op hop
    obtain ⟨hv, heq⟩ := gateOpToRaw_of_mem_code (hcode op hop)
    refine ⟨?_, fun v ↦ ?_⟩
    · rcases hv with ⟨ht, _, _⟩ | ⟨ht, _, _, hne⟩
      · simp only [rawToGate_tag] at ht
        rw [rawGateWires_of_lt ht]; simp
      · simp only [rawToGate_tag, rawToGate_q₁, rawToGate_q₂] at ht hne
        rw [rawGateWires_of_ge (by omega)]; simp [hne]
    · conv_rhs => rw [← heq]
      rw [GateCode.mem_wires_toGateOp_iff]
      rfl
  have hnd_wires : (R.flatMap rawGateWires).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun r hr ↦ ?_, ?_⟩
    · rcases List.mem_map.mp hr with ⟨op, hop, rfl⟩
      exact (hwires_eq op hop).1
    · rw [List.pairwise_map]
      refine L.pairwise_disjoint.imp_of_mem fun {op₁ op₂} h1 h2 hdisj x hx1 hx2 ↦ ?_
      have hx_lt : x < G.distinctVertices.length := by
        have hv1 := hval_r (gateOpToRaw op₁) (List.mem_map.mpr ⟨op₁, h1, rfl⟩)
        rcases hv1 with ⟨ht, hq1, _⟩ | ⟨ht, hq1, hq2, _⟩
        · simp only [rawToGate_tag, rawToGate_q₁] at ht hq1
          rw [rawGateWires_of_lt ht] at hx1
          simp only [List.mem_singleton] at hx1
          omega
        · simp only [rawToGate_tag, rawToGate_q₁, rawToGate_q₂] at ht hq1 hq2
          rw [rawGateWires_of_ge (by omega)] at hx1
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx1
          rcases hx1 with rfl | rfl <;> omega
      have h1' := (hwires_eq op₁ h1).2 ⟨x, hx_lt⟩ |>.mp hx1
      have h2' := (hwires_eq op₂ h2).2 ⟨x, hx_lt⟩ |>.mp hx2
      exact Finset.disjoint_left.mp hdisj h1' h2'
  have hR_v : ValidLayerCode G.distinctVertices.length (R.map rawToGate) :=
    ⟨fun g hg ↦ by rcases List.mem_map.mp hg with ⟨r, hr, rfl⟩; exact hval_r r hr,
      by rw [flatMap_gateCodeWires_map_rawToGate]; exact hnd_wires⟩
  have hL_eq : LayerCode.toLayer (R.map rawToGate) hR_v = L := by
    apply Layer.ext
    rw [toLayer_map_rawToGate_gates R hR_v]
    have haux : ∀ (ops : List (GateOp G.distinctVertices.length))
        (hc : ∀ op ∈ ops,
          ∃ (g : GateCode) (hg : ValidGateCode G.distinctVertices.length g), g.toGateOp hg = op)
        (hv : ∀ r ∈ ops.map gateOpToRaw, ValidGateCode G.distinctVertices.length (rawToGate r)),
        (ops.map gateOpToRaw).attach.map
          (fun ⟨r, hr⟩ ↦ (rawToGate r).toGateOp (hv r hr)) = ops := by
      intro ops
      induction ops with
      | nil => intro _ _; rfl
      | cons op rest ih =>
        intro hc hv
        change ((gateOpToRaw op :: rest.map gateOpToRaw).attach.map
          fun ⟨r, hr⟩ ↦ (rawToGate r).toGateOp (hv r hr)) = op :: rest
        rw [List.attach_cons, List.map_cons, List.map_map]
        congr 1
        · exact (gateOpToRaw_of_mem_code (hc op List.mem_cons_self)).2
        · exact ih (fun x hx ↦ hc x (List.mem_cons_of_mem _ hx))
            (fun r hr ↦ hv r (List.mem_cons_of_mem _ hr))
    exact haux L.gates hcode fun r hr ↦ hR_v.1 (rawToGate r) (List.mem_map.mpr ⟨r, hr, rfl⟩)
  refine ⟨(compliantLayerBool_eq_true_iff G R).mpr ⟨hR_v, hL_eq.symm ▸ hcomp⟩, hR_v, hL_eq⟩

private theorem length_encRawGate_le {n : ℕ} {g : RawGate} (hg : ValidGateCode n (rawToGate g)) :
    (encRawGate g).length ≤ 6 * n + 15 := by
  have htag : g.1 ≤ 4 := by
    rcases hg with ⟨ht, _, _⟩ | ⟨ht, _, _, _⟩ <;> simp only [rawToGate_tag] at ht <;> omega
  have hq1 : g.2.1 ≤ n := by
    rcases hg with ⟨_, h1, _⟩ | ⟨_, h1, _, _⟩ <;> simp only [rawToGate_q₁] at h1 <;> omega
  have hq2 : g.2.2 ≤ n := by
    rcases hg with ⟨_, _, h2⟩ | ⟨_, _, h2, _⟩ <;> simp only [rawToGate_q₂] at h2 <;> omega
  rw [length_encRawGate_eq]
  omega

private theorem length_rawLayer_le {n : ℕ} {R : RawLayer}
    (hR : ValidLayerCode n (R.map rawToGate)) :
    R.length ≤ n := by
  have hnd : (R.flatMap rawGateWires).Nodup := by
    rw [← flatMap_gateCodeWires_map_rawToGate]; exact hR.2
  have hsub : ∀ x ∈ R.flatMap rawGateWires, x < n := by
    intro x hx
    rcases List.mem_flatMap.mp hx with ⟨g, hg, hxg⟩
    have hv := hR.1 (rawToGate g) (List.mem_map.mpr ⟨g, hg, rfl⟩)
    rcases hv with ⟨ht, h1, _⟩ | ⟨ht, h1, h2, _⟩
    · simp only [rawToGate_tag, rawToGate_q₁] at ht h1
      rw [rawGateWires_of_lt ht] at hxg
      simp only [List.mem_singleton] at hxg
      omega
    · simp only [rawToGate_tag, rawToGate_q₁, rawToGate_q₂] at ht h1 h2
      rw [rawGateWires_of_ge (by omega)] at hxg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hxg
      rcases hxg with rfl | rfl <;> omega
  have hcard : (R.flatMap rawGateWires).length ≤ n := by
    rw [← List.toFinset_card_of_nodup hnd]
    calc (R.flatMap rawGateWires).toFinset.card
        ≤ (Finset.range n).card := Finset.card_le_card fun x hx ↦
          Finset.mem_range.mpr (hsub x (List.mem_toFinset.mp hx))
      _ = n := Finset.card_range n
  have hge : R.length ≤ (R.flatMap rawGateWires).length := by
    have hlen : ∀ l : RawLayer, l.length ≤ (l.flatMap rawGateWires).length := by
      intro l
      induction l with
      | nil => simp
      | cons g t ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons]
        have h1 : 1 ≤ (rawGateWires g).length := one_le_length_rawGateWires g
        omega
    exact hlen R
  exact hge.trans hcard

private theorem length_encRawLayer_le {n : ℕ} {R : RawLayer}
    (hR : ValidLayerCode n (R.map rawToGate)) :
    (encRawLayer R).length ≤ n * (12 * n + 31) := by
  have haux : ∀ l : RawLayer, (∀ g ∈ l, ValidGateCode n (rawToGate g)) →
      (encRawLayer l).length ≤ l.length * (12 * n + 31) := by
    intro l hl
    induction l with
    | nil => rw [encRawLayer_nil]; simp
    | cons g t ih =>
      have hg := length_encRawGate_le (hl g List.mem_cons_self)
      have ht := ih fun x hx ↦ hl x (List.mem_cons_of_mem _ hx)
      rw [encRawLayer_cons]
      simp only [List.length_append, length_frame, List.length_cons]
      nlinarith
  exact (haux R fun g hg ↦ hR.1 (rawToGate g) (List.mem_map.mpr ⟨g, hg, rfl⟩)).trans
    (Nat.mul_le_mul_right _ (length_rawLayer_le hR))

private theorem length_encRawCircuit_le {n : ℕ} {S : RawCircuit}
    (hS : ValidCircuitCode n (S.map (List.map rawToGate))) :
    (encRawCircuit S).length ≤ S.length * (2 * (n * (12 * n + 31)) + 1) := by
  induction S with
  | nil => rw [encRawCircuit_nil]; simp
  | cons R t ih =>
    have hR := length_encRawLayer_le (hS _ List.mem_cons_self)
    have ht := ih fun M hM ↦ hS M (List.mem_cons_of_mem _ hM)
    rw [encRawCircuit_cons]
    simp only [List.length_append, length_frame, List.length_cons]
    nlinarith

private theorem length_encList_rawCircuit_le {n : ℕ} {segs : List RawCircuit}
    (hsegs : ∀ S ∈ segs, ValidCircuitCode n (S.map (List.map rawToGate))) :
    (encList encRawCircuit segs).length ≤
      segs.flatten.length * (4 * (n * (12 * n + 31)) + 2) + segs.length := by
  induction segs with
  | nil => simp
  | cons S rest ih =>
    have hS := length_encRawCircuit_le (hsegs S List.mem_cons_self)
    have hr := ih fun T hT ↦ hsegs T (List.mem_cons_of_mem _ hT)
    simp only [encList_cons, List.length_append, length_frame, List.flatten_cons, List.length_cons]
    nlinarith

private theorem isCompliant_mem_layer {n : ℕ} {G : SimpleGraph (Fin n)} {C : LayeredCircuit n}
    (hC : LayeredCircuit.IsCompliant G C) {L : Layer n} (hL : L ∈ C) :
    L.IsCompliant G := by
  induction C with
  | nil => cases hL
  | cons M ms ih =>
    obtain ⟨hM, hms⟩ := LayeredCircuit.isCompliant_cons.mp hC
    rcases List.mem_cons.mp hL with rfl | hmem
    · exact hM
    · exact ih hms hmem

private theorem isSwap_mem_gate_of_isSwapCircuit {n : ℕ} {C : LayeredCircuit n}
    (hC : LayeredCircuit.IsSwapCircuit C) {L : Layer n} (hL : L ∈ C)
    {op : GateOp n} (hop : op ∈ L.gates) :
    op.isSwap = true := by
  have hLsw : L.IsSwapLayer := by
    induction C with
    | nil => cases hL
    | cons M ms ih =>
      obtain ⟨hM, hms⟩ := LayeredCircuit.isSwapCircuit_cons.mp hC
      rcases List.mem_cons.mp hL with rfl | hmem
      · exact hM
      · exact ih hms hmem
  have hnil : L.nonSwapGates = [] := (Layer.nonSwapGates_eq_nil_iff L).mpr hLsw
  cases hsw : op.isSwap
  · have hmem : op ∈ L.nonSwapGates := Layer.mem_nonSwapGates_iff.mpr ⟨hop, hsw⟩
    rw [hnil] at hmem
    cases hmem
  · rfl

private theorem depth_eq_length {n : ℕ} (C : LayeredCircuit n) :
    LayeredCircuit.depth C = C.length := by
  induction C with
  | nil => simp
  | cons L rest ih => simp [ih]

private theorem checkDepthWitness_complete (x : DepthOverheadInstance)
    (hx : x ∈ DepthOverheadDecision) :
    ∃ w : DepthWitness,
      checkDepthWitness (x, w) = true ∧
      (encDepthWitness w).length ≤
        (let N := (encDepthOverheadInstance x).length
         2 * ((88 * N ^ 2 + 1) * N * (4 * (N * (12 * N + 31)) + 2) + N) +
           (88 * N ^ 2 + 1) * N * (2 * (N * (12 * N + 31)) + 1) + 1) := by
  rcases mem_depthOverheadDecision_iff.mp hx with ⟨hconn, hvalid, hpos, hdoh⟩
  set G := x.graph
  set n := G.distinctVertices.length
  set C_lc := CircuitCode.toLayeredCircuit x.circuit hvalid
  have hconnF : (graphOnFin G).Connected := (graphOnFin_connected_iff G).mpr hconn
  obtain ⟨C', hd', hcp', heq'⟩ :=
    LayeredCircuit.exists_compliant_eq_minCompliantDepth
      (exists_compliant_swapEquiv_of_connected hconnF C_lc)
  have hdepth_bound : LayeredCircuit.depth C' ≤ (88 * n ^ 2 + 1) * x.circuit.length := by
    rw [hd']
    by_cases hn2 : 2 ≤ n
    · have h44 := depthOverheadCircuit_le_44 hconnF hn2 C_lc (by simpa [C_lc] using hpos)
      have hrt : routingNumber (graphOnFin G) ≤ 2 * n ^ 2 := by
        simpa [Fintype.card_fin, sq, mul_assoc] using routingNumber_le_two_mul_sq hconnF
      have hdpos : (0 : ℝ) < (x.circuit.length : ℝ) := Nat.cast_pos.mpr hpos
      rw [LayeredCircuit.depthOverheadCircuit_eq,
        CircuitCode.depth_toLayeredCircuit, div_le_iff₀ hdpos] at h44
      have hnat : LayeredCircuit.minCompliantDepth (graphOnFin G) C_lc ≤
          44 * routingNumber (graphOnFin G) * x.circuit.length := by
        exact_mod_cast h44
      nlinarith
    · have hcp_self : LayeredCircuit.IsCompliant (graphOnFin G) C_lc :=
        LayeredCircuit.isCompliant_of_forall fun L _ ↦ Layer.IsCompliant.of_forall fun g _ ↦ by
          cases g with
          | single _ _ => simp
          | two _ p q hne => exfalso; omega
          | swap p q hne => exfalso; omega
      have hle := LayeredCircuit.minCompliantDepth_le hcp_self (LayeredCircuit.SwapEquiv.refl C_lc)
      rw [CircuitCode.depth_toLayeredCircuit] at hle
      nlinarith
  have hextract_w : ∀ (C_code : CircuitCode) (hCc : ValidCircuitCode n C_code)
      (C_rem : LayeredCircuit n) (σ : List ℕ) (π : Equiv.Perm (Fin n)),
      EncodesPerm σ π →
      LayeredCircuit.IsCompliant (graphOnFin G) C_rem →
      LayeredCircuit.SwapSim π 1 C_rem (CircuitCode.toLayeredCircuit C_code hCc) →
      ∃ (segs : List RawCircuit) (tail : RawCircuit),
        segs.length = C_code.length ∧
        segs.flatten.length + tail.length = LayeredCircuit.depth C_rem ∧
        (∀ seg ∈ segs, ∀ L' ∈ seg, compliantLayerBool G L' = true) ∧
        (∀ L' ∈ tail, compliantLayerBool G L' = true ∧ swapOnlyLayerBool L' = true) ∧
        (∀ i < C_code.length,
          permRawListBool
            (extractSegNonSwap n (segs.getD i [])
              (((C_code.map (List.map gateToRaw)).zip segs).take i |>.foldl (stepOuterPerm n) σ))
            (((C_code.map (List.map gateToRaw)).getD i []).filter fun g ↦ decide (g.1 < 4)) =
              true) ∧
        evalSegPerm n tail
          (((C_code.map (List.map gateToRaw)).zip segs).foldl (stepOuterPerm n) σ) =
            List.range n := by
    intro C_code
    induction C_code with
    | nil =>
      intro _ C_rem σ π hσ hcp_r hsim
      rw [CircuitCode.toLayeredCircuit_nil, LayeredCircuit.SwapSim.nil_iff] at hsim
      rcases hsim with ⟨hsw_r, hsp_r⟩
      let tail : RawCircuit := C_rem.map fun L' ↦ L'.gates.map gateOpToRaw
      have htail_code : ∀ L' ∈ C_rem, ∀ op ∈ L'.gates,
          ∃ (g : GateCode) (hg : ValidGateCode n g), g.toGateOp hg = op := by
        intro L' hL' op hop
        have hsw_op := isSwap_mem_gate_of_isSwapCircuit hsw_r hL' hop
        cases op with
        | single _ _ => simp at hsw_op
        | two _ _ _ _ => simp at hsw_op
        | swap p q hne =>
          have hv : ValidGateCode n ⟨4, p.1, q.1⟩ :=
            Or.inr ⟨Or.inr rfl, p.2, q.2, fun h ↦ hne (Fin.ext h)⟩
          exact ⟨⟨4, p.1, q.1⟩, hv, GateCode.toGateOp_tag4 hv rfl p.2 q.2 hne⟩
      have htail_comp : ∀ R ∈ tail, compliantLayerBool G R = true ∧ swapOnlyLayerBool R = true := by
        intro R hR
        rcases List.mem_map.mp hR with ⟨L', hL', rfl⟩
        refine ⟨(layerToRaw_spec (isCompliant_mem_layer hcp_r hL') (htail_code L' hL')).1, ?_⟩
        rw [swapOnlyLayerBool_eq_true_iff]
        intro r hr
        rcases List.mem_map.mp hr with ⟨op, hop, rfl⟩
        have hsw_op := isSwap_mem_gate_of_isSwapCircuit hsw_r hL' hop
        cases op with
        | single _ _ => simp at hsw_op
        | two _ _ _ _ => simp at hsw_op
        | swap _ _ _ => rfl
      have htail_v : ValidCircuitCode n (tail.map (List.map rawToGate)) := by
        intro M hM
        rcases List.mem_map.mp hM with ⟨R, hR, rfl⟩
        exact ((compliantLayerBool_eq_true_iff G R).mp (htail_comp R hR).1).1
      have htail_eq : CircuitCode.toLayeredCircuit (tail.map (List.map rawToGate)) htail_v =
          C_rem := by
        have haux : ∀ (cs : LayeredCircuit n)
            (hc : LayeredCircuit.IsCompliant (graphOnFin G) cs)
            (hcd : ∀ L' ∈ cs, ∀ op ∈ L'.gates,
              ∃ (g : GateCode) (hg : ValidGateCode n g), g.toGateOp hg = op)
            (hv : ValidCircuitCode n ((cs.map fun L' ↦ L'.gates.map gateOpToRaw).map
              (List.map rawToGate))),
            CircuitCode.toLayeredCircuit
              ((cs.map fun L' ↦ L'.gates.map gateOpToRaw).map (List.map rawToGate)) hv = cs := by
          intro cs
          induction cs with
          | nil => intro _ _ hv; exact CircuitCode.toLayeredCircuit_nil hv
          | cons L' rest ihc =>
            intro hc hcd hv
            obtain ⟨hL'c, hrc⟩ := LayeredCircuit.isCompliant_cons.mp hc
            have hv_r : ValidCircuitCode n ((rest.map fun M ↦ M.gates.map gateOpToRaw).map
                (List.map rawToGate)) := fun M hM ↦ hv M (List.mem_cons_of_mem _ hM)
            refine (CircuitCode.toLayeredCircuit_cons _ _ hv hv_r).trans ?_
            congr 1
            · exact (layerToRaw_spec hL'c (hcd L' List.mem_cons_self)).2.2
            · exact ihc hrc (fun M hM ↦ hcd M (List.mem_cons_of_mem _ hM)) hv_r
        exact haux C_rem hcp_r htail_code htail_v
      refine ⟨[], tail, rfl, by simp [tail, depth_eq_length], (fun _ h ↦ nomatch h), htail_comp,
        (fun _ h ↦ absurd h (Nat.not_lt_zero _)), ?_⟩
      have hev := evalSegPerm_encodesPerm htail_v hσ
      rw [htail_eq, hsp_r] at hev
      simp only [List.map_nil, List.zip_nil_left, List.foldl_nil]
      apply List.ext_getElem (by rw [hev.1, List.length_range])
      intro idx hi1 hi2
      have hi : idx < n := by rwa [List.length_range] at hi2
      rw [← List.getD_eq_getElem _ 0 hi1, hev.2 ⟨idx, hi⟩, List.getElem_range]
      rfl
    | cons L rest ih =>
      intro hCc C_rem σ π hσ hcp_r hsim
      have hL_v : ValidLayerCode n L := hCc L List.mem_cons_self
      have hrest_v : ValidCircuitCode n rest := fun M hM ↦ hCc M (List.mem_cons_of_mem _ hM)
      rw [CircuitCode.toLayeredCircuit_cons L rest hCc hrest_v,
        LayeredCircuit.SwapSim.cons_iff] at hsim
      rcases hsim with ⟨C₁', C₂', π_mid, rfl, hcls, hsim₂⟩
      obtain ⟨hperm₁, hsp₁⟩ := LayeredCircuit.CompiledLayerSim.iff.mp hcls
      obtain ⟨hcp₁, hcp₂⟩ := LayeredCircuit.isCompliant_append.mp hcp_r
      have hC₁_code : ∀ L' ∈ C₁', ∀ op ∈ L'.gates,
          ∃ (g : GateCode) (hg : ValidGateCode n g), g.toGateOp hg = op := by
        have haux : ∀ (cs : LayeredCircuit n) (ρ : Equiv.Perm (Fin n)),
            (∀ op ∈ (LayeredCircuit.extractNonSwap ρ cs).1,
              op ∈ (LayerCode.toLayer L hL_v).nonSwapGates) →
            ∀ L' ∈ cs, ∀ op ∈ L'.gates,
              ∃ (g : GateCode) (hg : ValidGateCode n g), g.toGateOp hg = op := by
          intro cs
          induction cs with
          | nil => intro _ _ _ h; cases h
          | cons M ms ihc =>
            intro ρ hsub L' hL' op hop
            rcases List.mem_cons.mp hL' with rfl | hms
            · cases op with
              | swap p q hne =>
                have hv : ValidGateCode n ⟨4, p.1, q.1⟩ :=
                  Or.inr ⟨Or.inr rfl, p.2, q.2, fun h ↦ hne (Fin.ext h)⟩
                exact ⟨⟨4, p.1, q.1⟩, hv, GateCode.toGateOp_tag4 hv rfl p.2 q.2 hne⟩
              | single U q =>
                have hns : GateOp.single U q ∈ L'.nonSwapGates :=
                  Layer.mem_nonSwapGates_iff.mpr ⟨hop, by simp⟩
                have hmem : (GateOp.single U q).mapWires ρ⁻¹ ∈
                    (LayerCode.toLayer L hL_v).nonSwapGates :=
                  hsub _ (by
                    rw [LayeredCircuit.extractNonSwap_cons_fst]
                    exact List.mem_append_left _ (List.mem_map.mpr ⟨_, hns, rfl⟩))
                have hmemG := (Layer.mem_nonSwapGates_iff.mp hmem).1
                rcases (LayerCode.mem_gates_toLayer_iff hL_v _).mp hmemG with ⟨g, hg, heq⟩
                refine ⟨g.mapWires ρ (hL_v.1 g hg), g.valid_mapWires ρ (hL_v.1 g hg), ?_⟩
                rw [GateCode.toGateOp_mapWires, heq, ← GateOp.mapWires_mul, mul_inv_cancel,
                  GateOp.mapWires_one]
              | two U p q hne =>
                have hns : GateOp.two U p q hne ∈ L'.nonSwapGates :=
                  Layer.mem_nonSwapGates_iff.mpr ⟨hop, by simp⟩
                have hmem : (GateOp.two U p q hne).mapWires ρ⁻¹ ∈
                    (LayerCode.toLayer L hL_v).nonSwapGates :=
                  hsub _ (by
                    rw [LayeredCircuit.extractNonSwap_cons_fst]
                    exact List.mem_append_left _ (List.mem_map.mpr ⟨_, hns, rfl⟩))
                have hmemG := (Layer.mem_nonSwapGates_iff.mp hmem).1
                rcases (LayerCode.mem_gates_toLayer_iff hL_v _).mp hmemG with ⟨g, hg, heq⟩
                refine ⟨g.mapWires ρ (hL_v.1 g hg), g.valid_mapWires ρ (hL_v.1 g hg), ?_⟩
                rw [GateCode.toGateOp_mapWires, heq, ← GateOp.mapWires_mul, mul_inv_cancel,
                  GateOp.mapWires_one]
            · exact ihc (M.swapPerm * ρ)
                (fun x hx ↦ hsub x (by
                  rw [LayeredCircuit.extractNonSwap_cons_fst]
                  exact List.mem_append_right _ hx)) L' hms op hop
        exact haux C₁' π (fun op hop ↦ hperm₁.subset hop)
      let seg : RawCircuit := C₁'.map fun L' ↦ L'.gates.map gateOpToRaw
      have hseg_comp : ∀ R ∈ seg, compliantLayerBool G R = true := by
        intro R hR
        rcases List.mem_map.mp hR with ⟨L', hL', rfl⟩
        exact (layerToRaw_spec (isCompliant_mem_layer hcp₁ hL') (hC₁_code L' hL')).1
      have hseg_v : ValidCircuitCode n (seg.map (List.map rawToGate)) := by
        intro M hM
        rcases List.mem_map.mp hM with ⟨R, hR, rfl⟩
        exact ((compliantLayerBool_eq_true_iff G R).mp (hseg_comp R hR)).1
      have hseg_eq : CircuitCode.toLayeredCircuit (seg.map (List.map rawToGate)) hseg_v = C₁' := by
        have haux : ∀ (cs : LayeredCircuit n)
            (hc : LayeredCircuit.IsCompliant (graphOnFin G) cs)
            (hcd : ∀ L' ∈ cs, ∀ op ∈ L'.gates,
              ∃ (g : GateCode) (hg : ValidGateCode n g), g.toGateOp hg = op)
            (hv : ValidCircuitCode n ((cs.map fun L' ↦ L'.gates.map gateOpToRaw).map
              (List.map rawToGate))),
            CircuitCode.toLayeredCircuit
              ((cs.map fun L' ↦ L'.gates.map gateOpToRaw).map (List.map rawToGate)) hv = cs := by
          intro cs
          induction cs with
          | nil => intro _ _ hv; exact CircuitCode.toLayeredCircuit_nil hv
          | cons L' cs' ihc =>
            intro hc hcd hv
            obtain ⟨hL'c, hrc⟩ := LayeredCircuit.isCompliant_cons.mp hc
            have hv_r : ValidCircuitCode n ((cs'.map fun M ↦ M.gates.map gateOpToRaw).map
                (List.map rawToGate)) := fun M hM ↦ hv M (List.mem_cons_of_mem _ hM)
            refine (CircuitCode.toLayeredCircuit_cons _ _ hv hv_r).trans ?_
            congr 1
            · exact (layerToRaw_spec hL'c (hcd L' List.mem_cons_self)).2.2
            · exact ihc hrc (fun M hM ↦ hcd M (List.mem_cons_of_mem _ hM)) hv_r
        exact haux C₁' hcp₁ hC₁_code hseg_v
      have hL_raw_back : (L.map gateToRaw).map rawToGate = L := by
        simp [List.map_map, Function.comp_def, rawToGate_gateToRaw]
      have hL_raw_v : ValidLayerCode n ((L.map gateToRaw).map rawToGate) :=
        hL_raw_back.symm ▸ hL_v
      have hL_same : LayerCode.toLayer ((L.map gateToRaw).map rawToGate) hL_raw_v =
          LayerCode.toLayer L hL_v :=
        toLayer_congr hL_raw_back hL_raw_v hL_v
      have hπ_mid_eq : π_mid =
          LayeredCircuit.swapPerm
              (CircuitCode.toLayeredCircuit (seg.map (List.map rawToGate)) hseg_v) * π *
            (LayerCode.toLayer ((L.map gateToRaw).map rawToGate) hL_raw_v).swapPerm := by
        rw [hseg_eq, hL_same, hsp₁, mul_assoc, layer_swapPerm_mul_self, mul_one]
      let σ_mid := stepOuterPerm n σ (L.map gateToRaw, seg)
      have hσ_mid : EncodesPerm σ_mid π_mid := by
        rw [hπ_mid_eq]
        exact stepOuterPerm_encodesPerm hL_raw_v hseg_v hσ
      obtain ⟨rest_segs, tail, hrl, hrd, hrc, htc, hrm, htid⟩ :=
        ih hrest_v C₂' σ_mid π_mid hσ_mid hcp₂ hsim₂
      refine ⟨seg :: rest_segs, tail, by simp [hrl], ?_, ?_, htc, ?_, ?_⟩
      · rw [LayeredCircuit.depth_append]
        simp only [List.flatten_cons, List.length_append, seg, List.length_map,
          depth_eq_length] at hrd ⊢
        omega
      · intro s hs
        rcases List.mem_cons.mp hs with rfl | ht
        · exact hseg_comp
        · exact hrc s ht
      · intro i hi
        cases i with
        | zero =>
          classical
          simp only [List.map_cons, List.zip_cons_cons, List.take_zero, List.foldl_nil,
            List.getD_cons_zero, permRawListBool_eq_true_iff]
          obtain ⟨hex_v, hex_eq⟩ := extractSegNonSwap_valid_and_eq hseg_v hσ
          rw [hseg_eq] at hex_eq
          have hns_eq := layer_nonSwapGates_eq_filter hL_raw_v
          rw [hL_same] at hns_eq
          rw [← hex_eq, hns_eq] at hperm₁
          let f : RawGate → Option (GateOp n) := fun r ↦
            if hr : ValidGateCode n (rawToGate r) then some ((rawToGate r).toGateOp hr) else none
          have hmap_some : ∀ (l : List RawGate) (hl : ∀ r ∈ l, ValidGateCode n (rawToGate r)),
              l.map f = (l.attach.map fun ⟨r, hr⟩ ↦ (rawToGate r).toGateOp (hl r hr)).map some := by
            intro l hl
            induction l with
            | nil => rfl
            | cons a t ihl =>
              rw [List.map_cons, List.attach_cons, List.map_cons, List.map_cons]
              congr 1
              · simp [f, hl a List.mem_cons_self]
              · rw [ihl fun r hr ↦ hl r (List.mem_cons_of_mem _ hr)]
                simp only [List.map_map]
                rfl
          have hperm_f :
              (extractSegNonSwap n seg σ).map f |>.Perm
                (((L.map gateToRaw).filter fun g ↦ decide (g.1 < 4)).map f) := by
            rw [hmap_some _ hex_v,
              hmap_some _ (fun r hr ↦ hL_raw_v.1 (rawToGate r)
                (List.mem_map.mpr ⟨r, (List.mem_filter.mp hr).1, rfl⟩))]
            exact hperm₁.map some
          rw [List.perm_iff_count]
          intro r
          have hcnt := List.perm_iff_count.mp hperm_f (f r)
          have hcount_eq : ∀ (l : List RawGate) (hl : ∀ x ∈ l, ValidGateCode n (rawToGate x)),
              (l.map f).count (f r) = if ValidGateCode n (rawToGate r) then l.count r else 0 := by
            intro l hl
            induction l with
            | nil => simp
            | cons a t ihl =>
              have ha := hl a List.mem_cons_self
              have ht := ihl fun x hx ↦ hl x (List.mem_cons_of_mem _ hx)
              simp only [List.map_cons, List.count_cons, ht]
              by_cases hr : ValidGateCode n (rawToGate r)
              · simp only [hr, ite_true]
                have hbeq : (f a == f r) = (a == r) := by
                  rw [Bool.eq_iff_iff]
                  simp only [beq_iff_eq, f, ha, hr, dite_true, Option.some.injEq]
                  exact ⟨fun h ↦ by
                    have hgc := GateCode.toGateOp_injective ha hr h
                    exact (gateToRaw_rawToGate a).symm.trans
                      (congrArg gateToRaw hgc |>.trans (gateToRaw_rawToGate r)),
                    fun h ↦ by subst h; rfl⟩
                rw [hbeq]
              · simp only [hr, ite_false]
                have hne : (f a == f r) = false := by
                  simp [f, ha, hr]
                rw [hne]; simp
          rw [hcount_eq _ hex_v,
            hcount_eq _ (fun x hx ↦ hL_raw_v.1 (rawToGate x)
              (List.mem_map.mpr ⟨x, (List.mem_filter.mp hx).1, rfl⟩))] at hcnt
          by_cases hr : ValidGateCode n (rawToGate r)
          · simpa [hr] using hcnt
          · rw [List.count_eq_zero.mpr (fun hm ↦ hr (hex_v r hm)),
              List.count_eq_zero.mpr (fun hm ↦ hr (hL_raw_v.1 (rawToGate r)
                (List.mem_map.mpr ⟨r, (List.mem_filter.mp hm).1, rfl⟩)))]
        | succ k =>
          simpa [σ_mid, List.map_cons, List.zip_cons_cons, List.take_succ_cons, List.foldl_cons]
            using hrm k (Nat.lt_of_succ_lt_succ hi)
      · simpa [σ_mid, List.map_cons, List.zip_cons_cons, List.foldl_cons] using htid
  obtain ⟨segs, tail, hsegs_len, htot_d, hsegs_comp, htail_comp, hmatch, htail_id⟩ :=
    hextract_w x.circuit hvalid C' (List.range n) 1 (encodesPerm_range n) hcp'
      (LayeredCircuit.SwapEquiv.iff_swapSim.mp heq')
  refine ⟨(segs, tail), ?_, ?_⟩
  · refine (checkDepthWitness_eq_true_iff x segs tail).mpr ?_
    have hback : (x.circuit.map (List.map gateToRaw)).map (List.map rawToGate) = x.circuit := by
      simp only [List.map_map]
      conv_rhs => rw [← List.map_id x.circuit]
      refine List.map_congr_left fun L _ ↦ by simp [Function.comp_def, rawToGate_gateToRaw]
    have hratio_q : (((segs.flatten.length + tail.length : ℕ) : ℚ) /
        (((x.circuit.map (List.map gateToRaw)).length : ℕ) : ℚ)) ≤ x.alpha := by
      have hreal : (((segs.flatten.length + tail.length : ℕ) : ℝ) /
          (((x.circuit.map (List.map gateToRaw)).length : ℕ) : ℝ)) ≤ (x.alpha : ℝ) := by
        rw [htot_d, hd', List.length_map]
        simpa [LayeredCircuit.depthOverheadCircuit_eq, C_lc] using hdoh
      have hcast :
          (((((segs.flatten.length + tail.length : ℕ) : ℚ) /
            (((x.circuit.map (List.map gateToRaw)).length : ℕ) : ℚ)) : ℚ) : ℝ) =
          ((segs.flatten.length + tail.length : ℕ) : ℝ) /
            (((x.circuit.map (List.map gateToRaw)).length : ℕ) : ℝ) := by
        rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast]
      exact (Rat.cast_le (K := ℝ)).mp (hcast.symm ▸ hreal)
    refine ⟨hconn, hback.symm ▸ hvalid, by simpa using hpos, by simpa using hsegs_len,
      fun seg hseg L' hL' ↦ (compliantLayerBool_eq_true_iff G L').mp (hsegs_comp seg hseg L' hL'),
      fun L' hL' ↦ ⟨(compliantLayerBool_eq_true_iff G L').mp (htail_comp L' hL').1,
        (htail_comp L' hL').2⟩,
      fun i hi ↦ (permRawListBool_eq_true_iff _ _).mp (hmatch i (by simpa using hi)),
      htail_id, hratio_q⟩
  · set N := (encDepthOverheadInstance x).length
    have hn_le : n ≤ N :=
      G.length_distinctVertices_le.trans
        (length_le_encPair_left encGraph (encPair encCircuitCode encRat)
          (x.graph, x.circuit, x.alpha))
    have hC_le : x.circuit.length ≤ N := by
      have h1 : x.circuit.length ≤ (encCircuitCode x.circuit).length :=
        length_le_length_encList _ x.circuit
      have h2 : (encCircuitCode x.circuit).length ≤
          (encPair encCircuitCode encRat (x.circuit, x.alpha)).length :=
        length_le_encPair_left encCircuitCode encRat (x.circuit, x.alpha)
      have h3 : (encPair encCircuitCode encRat (x.circuit, x.alpha)).length ≤ N :=
        length_le_encPair_right encGraph (encPair encCircuitCode encRat)
          (x.graph, x.circuit, x.alpha)
      exact h1.trans (h2.trans h3)
    have hsegs_v : ∀ S ∈ segs, ValidCircuitCode n (S.map (List.map rawToGate)) := by
      intro S hS M hM
      rcases List.mem_map.mp hM with ⟨R, hR, rfl⟩
      exact ((compliantLayerBool_eq_true_iff G R).mp (hsegs_comp S hS R hR)).1
    have htail_v : ValidCircuitCode n (tail.map (List.map rawToGate)) := by
      intro M hM
      rcases List.mem_map.mp hM with ⟨R, hR, rfl⟩
      exact ((compliantLayerBool_eq_true_iff G R).mp (htail_comp R hR).1).1
    have h1 := length_encList_rawCircuit_le hsegs_v
    have h2 := length_encRawCircuit_le htail_v
    have htot_le : segs.flatten.length + tail.length ≤ (88 * N ^ 2 + 1) * N := by
      rw [htot_d]
      refine hdepth_bound.trans (Nat.mul_le_mul ?_ hC_le)
      nlinarith
    have hsf_le : segs.flatten.length ≤ (88 * N ^ 2 + 1) * N := by omega
    have ht_le : tail.length ≤ (88 * N ^ 2 + 1) * N := by omega
    have hsl_le : segs.length ≤ N := hsegs_len ▸ hC_le
    have hinner1 : n * (12 * n + 31) ≤ N * (12 * N + 31) := by nlinarith
    have h1' : (encList encRawCircuit segs).length ≤
        (88 * N ^ 2 + 1) * N * (4 * (N * (12 * N + 31)) + 2) + N := by
      have hm := Nat.mul_le_mul hsf_le (show 4 * (n * (12 * n + 31)) + 2 ≤
        4 * (N * (12 * N + 31)) + 2 by omega)
      omega
    have h2' : (encRawCircuit tail).length ≤
        (88 * N ^ 2 + 1) * N * (2 * (N * (12 * N + 31)) + 1) :=
      h2.trans (Nat.mul_le_mul ht_le (by omega))
    rw [length_encDepthWitness_eq]
    dsimp only
    omega

/-- `DepthOverheadDecision` belongs to `Cslib.Complexity.NP encDepthOverheadInstance`
(first half of **Theorem 11**, `thm:depthoverhead_npc`). -/
theorem depthOverheadDecision_mem_NP :
    DepthOverheadDecision ∈ NP encDepthOverheadInstance := by
  let p : Polynomial ℕ :=
    2 * ((88 * Polynomial.X ^ 2 + 1) * Polynomial.X *
        (4 * (Polynomial.X * (12 * Polynomial.X + 31)) + 2) + Polynomial.X) +
      (88 * Polynomial.X ^ 2 + 1) * Polynomial.X *
        (2 * (Polynomial.X * (12 * Polynomial.X + 31)) + 1) + 1
  refine mem_NP_of_check depthWitnessDecoder computableInPolyTime_checkDepthWitness
    checkDepthWitness_sound (p := p) fun x hx ↦ ?_
  obtain ⟨w, hok, hlen⟩ := checkDepthWitness_complete x hx
  refine ⟨w, hok, ?_⟩
  simpa [p, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_ofNat, Polynomial.eval_one] using hlen

end Papers.arxiv_2402_02403
