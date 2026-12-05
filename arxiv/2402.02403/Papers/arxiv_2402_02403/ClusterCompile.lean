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

public import Papers.arxiv_2402_02403.GraphPartition
public import Papers.arxiv_2402_02403.SwapEquiv

import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Parallel Cluster Compilation for Bounded-Diameter Subgraphs

This module implements the shared layer-compilation engine used in both Lemma 2
(`lem:ub-by-matching`) and Theorem 5 (`thm:depthoverhead_ub`) of arXiv:2402.02403:

* `extractNonSwap_mul_right`: shifting the initial qubit layout on the right pulls back all
  extracted logical gates by `τ⁻¹`.
* Parallel merging (`zipCircuit`) of disjoint-support circuits whose wires lie in pairwise
  disjoint vertex subsets `U_i ⊆ Fin n`.
* `compile_layer_via_clusters`: given any pairwise-disjoint family `clusters` of diameter-`≤ 2`
  subgraphs with per-cluster pair capacity `≤ capBound` and total capacity `totalCap ≥ 1`, compiles
  any single circuit layer `L` into a `G`-compliant `CompiledLayerSim 1 1` circuit of depth at most
  `1 + ⌈k / totalCap⌉ * (rt(G) + dGate * capBound) + rt(G)`, where `dGate = 1` when every cluster
  has `ediam ≤ 1` and `dGate = 3` when every cluster has `ediam ≤ 2`.
-/

public section

namespace Papers.arxiv_2402_02403

open SimpleGraph Finset LayeredCircuit

/-! ### Auxiliary Identities for `extractNonSwap` and Disjoint-Support Parallel Circuits -/

/-- Shifting the starting layout of `extractNonSwap` on the right pulls back all extracted gates
by `τ⁻¹`. -/
theorem extractNonSwap_mul_right {n : ℕ} (σ τ : Equiv.Perm (Fin n)) (C : LayeredCircuit n) :
    (extractNonSwap (σ * τ) C).1 = (extractNonSwap σ C).1.map (GateOp.mapWires τ⁻¹) := by
  induction C generalizing σ with
  | nil => simp
  | cons L C ih =>
    simp only [extractNonSwap_cons_fst, List.map_append, List.map_map, mul_inv_rev]
    congr 1
    · refine List.map_congr_left fun g _ ↦ ?_
      simp [Function.comp_apply, GateOp.mapWires_mul]
    · rw [← mul_assoc]
      exact ih (L.swapPerm * σ)

private def LayerWiresIn {n : ℕ} (U : Finset (Fin n)) (L : Layer n) : Prop :=
  ∀ g ∈ L.gates, g.wires ⊆ U

private def CircuitWiresIn {n : ℕ} (U : Finset (Fin n)) (C : LayeredCircuit n) : Prop :=
  ∀ L ∈ C, LayerWiresIn U L

private theorem layer_swapPerm_eq_of_notMem {n : ℕ} {U : Finset (Fin n)} {L : Layer n}
    (hU : LayerWiresIn U L) {v : Fin n} (hv : v ∉ U) :
    L.swapPerm v = v :=
  Layer.swapPerm_apply_of_forall_notMem fun g hg hgv ↦ hv (hU g hg hgv)

private theorem perm_comm_of_disjoint_support {n : ℕ} {U₁ U₂ : Finset (Fin n)}
    (hdisj : Disjoint U₁ U₂) {σ₁ σ₂ : Equiv.Perm (Fin n)}
    (h₁ : ∀ v, v ∉ U₁ → σ₁ v = v) (h₂ : ∀ v, v ∉ U₂ → σ₂ v = v) :
    σ₁ * σ₂ = σ₂ * σ₁ := by
  ext v
  simp only [Equiv.Perm.mul_apply]
  by_cases hv1 : v ∈ U₁
  · have hv2 : v ∉ U₂ := Finset.disjoint_left.mp hdisj hv1
    have hσ1v_mem : σ₁ v ∈ U₁ := by
      by_contra hnot
      have heq := σ₁.injective (h₁ (σ₁ v) hnot)
      exact hnot (heq.symm ▸ hv1)
    rw [h₂ v hv2, h₂ (σ₁ v) (Finset.disjoint_left.mp hdisj hσ1v_mem)]
  · rw [h₁ v hv1]
    by_cases hv2 : v ∈ U₂
    · have hσ2v_mem : σ₂ v ∈ U₂ := by
        by_contra hnot
        have heq := σ₂.injective (h₂ (σ₂ v) hnot)
        exact hnot (heq.symm ▸ hv2)
      rw [h₁ (σ₂ v) (Finset.disjoint_right.mp hdisj hσ2v_mem)]
    · rw [h₂ v hv2, h₁ v hv1]

private theorem mapWires_eq_of_eqOn_wires {n : ℕ} {g : GateOp n} {σ₁ σ₂ : Equiv.Perm (Fin n)}
    (h : ∀ v ∈ g.wires, σ₁ v = σ₂ v) :
    g.mapWires σ₁ = g.mapWires σ₂ := by
  cases g with
  | single U q =>
    have hq : σ₁ q = σ₂ q := h q (by simp)
    simp [hq]
  | two U p q hne =>
    have hp : σ₁ p = σ₂ p := h p (by simp)
    have hq : σ₁ q = σ₂ q := h q (by simp)
    simp [hp, hq]
  | swap p q hne =>
    have hp : σ₁ p = σ₂ p := h p (by simp)
    have hq : σ₁ q = σ₂ q := h q (by simp)
    simp [hp, hq]

private theorem inv_support {n : ℕ} {U : Finset (Fin n)} {σ : Equiv.Perm (Fin n)}
    (h : ∀ v, v ∉ U → σ v = v) :
    ∀ v, v ∉ U → σ⁻¹ v = v := by
  intro v hv
  apply σ.injective
  rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply, h v hv]

private theorem mul_support {n : ℕ} {U : Finset (Fin n)} {σ₁ σ₂ : Equiv.Perm (Fin n)}
    (h₁ : ∀ v, v ∉ U → σ₁ v = v) (h₂ : ∀ v, v ∉ U → σ₂ v = v) :
    ∀ v, v ∉ U → (σ₁ * σ₂) v = v := by
  intro v hv
  simp [Equiv.Perm.mul_apply, h₁ v hv, h₂ v hv]

private def mergeLayer {n : ℕ} {U₁ U₂ : Finset (Fin n)} (hdisj : Disjoint U₁ U₂)
    (L₁ L₂ : Layer n) (h₁ : LayerWiresIn U₁ L₁) (h₂ : LayerWiresIn U₂ L₂) : Layer n where
  gates := L₁.gates ++ L₂.gates
  pairwise_disjoint := by
    rw [List.pairwise_append]
    refine ⟨L₁.pairwise_disjoint, L₂.pairwise_disjoint, fun g₁ hg₁ g₂ hg₂ ↦ ?_⟩
    exact hdisj.mono (h₁ g₁ hg₁) (h₂ g₂ hg₂)

private theorem mergeLayer_wiresIn {n : ℕ} {U₁ U₂ : Finset (Fin n)} (hdisj : Disjoint U₁ U₂)
    (L₁ L₂ : Layer n) (h₁ : LayerWiresIn U₁ L₁) (h₂ : LayerWiresIn U₂ L₂) :
    LayerWiresIn (U₁ ∪ U₂) (mergeLayer hdisj L₁ L₂ h₁ h₂) := by
  intro g hg
  rcases List.mem_append.mp hg with h | h
  · exact (h₁ g h).trans Finset.subset_union_left
  · exact (h₂ g h).trans Finset.subset_union_right

private theorem mergeLayer_isCompliant {n : ℕ} {G : SimpleGraph (Fin n)}
    {U₁ U₂ : Finset (Fin n)} (hdisj : Disjoint U₁ U₂)
    (L₁ L₂ : Layer n) (h₁ : LayerWiresIn U₁ L₁) (h₂ : LayerWiresIn U₂ L₂)
    (hc₁ : L₁.IsCompliant G) (hc₂ : L₂.IsCompliant G) :
    (mergeLayer hdisj L₁ L₂ h₁ h₂).IsCompliant G :=
  Layer.IsCompliant.of_forall fun g hg ↦ by
    rcases List.mem_append.mp hg with h | h
    · exact hc₁.mem h
    · exact hc₂.mem h

private theorem mergeLayer_swapPerm {n : ℕ} {U₁ U₂ : Finset (Fin n)} (hdisj : Disjoint U₁ U₂)
    (L₁ L₂ : Layer n) (h₁ : LayerWiresIn U₁ L₁) (h₂ : LayerWiresIn U₂ L₂) :
    (mergeLayer hdisj L₁ L₂ h₁ h₂).swapPerm = L₂.swapPerm * L₁.swapPerm :=
  Layer.swapPerm_mk_append _

private theorem mergeLayer_nonSwapGates {n : ℕ} {U₁ U₂ : Finset (Fin n)} (hdisj : Disjoint U₁ U₂)
    (L₁ L₂ : Layer n) (h₁ : LayerWiresIn U₁ L₁) (h₂ : LayerWiresIn U₂ L₂) :
    (mergeLayer hdisj L₁ L₂ h₁ h₂).nonSwapGates = L₁.nonSwapGates ++ L₂.nonSwapGates :=
  Layer.nonSwapGates_mk_append _

private def zipCircuit {n : ℕ} {U₁ U₂ : Finset (Fin n)} (hdisj : Disjoint U₁ U₂) :
    (C₁ C₂ : LayeredCircuit n) → CircuitWiresIn U₁ C₁ → CircuitWiresIn U₂ C₂ → LayeredCircuit n
  | [], C₂, _, _ => C₂
  | C₁, [], _, _ => C₁
  | L₁ :: C₁, L₂ :: C₂, h₁, h₂ =>
    mergeLayer hdisj L₁ L₂ (h₁ L₁ List.mem_cons_self) (h₂ L₂ List.mem_cons_self) ::
      zipCircuit hdisj C₁ C₂
        (fun L hL ↦ h₁ L (List.mem_cons_of_mem _ hL))
        (fun L hL ↦ h₂ L (List.mem_cons_of_mem _ hL))

private theorem zipCircuit_spec {n : ℕ} {G : SimpleGraph (Fin n)}
    {U₁ U₂ : Finset (Fin n)} (hdisj : Disjoint U₁ U₂)
    (C₁ C₂ : LayeredCircuit n) (h₁ : CircuitWiresIn U₁ C₁) (h₂ : CircuitWiresIn U₂ C₂)
    (hc₁ : IsCompliant G C₁) (hc₂ : IsCompliant G C₂) :
    let Z := zipCircuit hdisj C₁ C₂ h₁ h₂
    depth Z = max (depth C₁) (depth C₂) ∧
    CircuitWiresIn (U₁ ∪ U₂) Z ∧
    IsCompliant G Z ∧
    swapPerm Z = swapPerm C₁ * swapPerm C₂ ∧
    ∀ σ₁ σ₂ : Equiv.Perm (Fin n),
      (∀ v, v ∉ U₁ → σ₁ v = v) → (∀ v, v ∉ U₂ → σ₂ v = v) →
      (extractNonSwap (σ₁ * σ₂) Z).1.Perm
        ((extractNonSwap σ₁ C₁).1 ++ (extractNonSwap σ₂ C₂).1) := by
  induction C₁ generalizing C₂ with
  | nil =>
    cases C₂ with
    | nil =>
      refine ⟨by simp [zipCircuit], (fun _ h ↦ nomatch h), isCompliant_nil G, by simp [zipCircuit],
        fun _ _ _ _ ↦ by simp [zipCircuit]⟩
    | cons L₂ C₂ =>
      refine ⟨by simp [zipCircuit],
        fun L hL g hg ↦ (h₂ L hL g hg).trans Finset.subset_union_right,
        hc₂, by simp [zipCircuit], fun σ₁ σ₂ hσ₁ hσ₂ ↦ ?_⟩
      simp only [zipCircuit, extractNonSwap_nil_fst, List.nil_append]
      have hfix : ∀ (C : LayeredCircuit n), CircuitWiresIn U₂ C →
          ∀ (τ : Equiv.Perm (Fin n)), (∀ v, v ∉ U₂ → τ v = v) →
          (extractNonSwap (σ₁ * τ) C).1 = (extractNonSwap τ C).1 := by
        intro C hC
        induction C with
        | nil => intro _ _; simp
        | cons L Cs ihC =>
          intro τ hτ
          simp only [extractNonSwap_cons_fst]
          congr 1
          · refine List.map_congr_left fun g hg ↦ ?_
            have hgL : g ∈ L.gates := (Layer.mem_nonSwapGates_iff.mp hg).1
            refine mapWires_eq_of_eqOn_wires fun v hv ↦ ?_
            have hvnot1 : v ∉ U₁ :=
              Finset.disjoint_right.mp hdisj (hC L List.mem_cons_self g hgL hv)
            rw [mul_inv_rev, Equiv.Perm.mul_apply, inv_support hσ₁ v hvnot1]
          · have hcomm : L.swapPerm * σ₁ = σ₁ * L.swapPerm :=
              perm_comm_of_disjoint_support hdisj.symm
                (fun v hv ↦ layer_swapPerm_eq_of_notMem (hC L List.mem_cons_self) hv) hσ₁
            rw [← mul_assoc, hcomm, mul_assoc]
            exact ihC (fun L' hL' ↦ hC L' (List.mem_cons_of_mem _ hL')) (L.swapPerm * τ)
              (mul_support (fun v hv ↦ layer_swapPerm_eq_of_notMem (hC L List.mem_cons_self) hv) hτ)
      rw [hfix (L₂ :: C₂) h₂ σ₂ hσ₂]
  | cons L₁ C₁ ih =>
    cases C₂ with
    | nil =>
      refine ⟨by simp [zipCircuit],
        fun L hL g hg ↦ (h₁ L hL g hg).trans Finset.subset_union_left,
        hc₁, by simp [zipCircuit], fun σ₁ σ₂ hσ₁ hσ₂ ↦ ?_⟩
      simp only [zipCircuit, extractNonSwap_nil_fst, List.append_nil]
      have hfix : ∀ (C : LayeredCircuit n), CircuitWiresIn U₁ C →
          ∀ (τ : Equiv.Perm (Fin n)), (∀ v, v ∉ U₁ → τ v = v) →
          (extractNonSwap (τ * σ₂) C).1 = (extractNonSwap τ C).1 := by
        intro C hC
        induction C with
        | nil => intro _ _; simp
        | cons L Cs ihC =>
          intro τ hτ
          simp only [extractNonSwap_cons_fst]
          congr 1
          · refine List.map_congr_left fun g hg ↦ ?_
            have hgL : g ∈ L.gates := (Layer.mem_nonSwapGates_iff.mp hg).1
            refine mapWires_eq_of_eqOn_wires fun v hv ↦ ?_
            have hvU1 : v ∈ U₁ := hC L List.mem_cons_self g hgL hv
            have hτinv_mem : τ⁻¹ v ∈ U₁ := by
              by_contra hnot
              have h1 : τ (τ⁻¹ v) = τ⁻¹ v := hτ (τ⁻¹ v) hnot
              rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at h1
              exact hnot (h1 ▸ hvU1)
            rw [mul_inv_rev, Equiv.Perm.mul_apply,
              inv_support hσ₂ (τ⁻¹ v) (Finset.disjoint_left.mp hdisj hτinv_mem)]
          · rw [← mul_assoc]
            exact ihC (fun L' hL' ↦ hC L' (List.mem_cons_of_mem _ hL')) (L.swapPerm * τ)
              (mul_support (fun v hv ↦ layer_swapPerm_eq_of_notMem (hC L List.mem_cons_self) hv) hτ)
      rw [hfix (L₁ :: C₁) h₁ σ₁ hσ₁]
    | cons L₂ C₂ =>
      have hL₁ := h₁ L₁ List.mem_cons_self
      have hL₂ := h₂ L₂ List.mem_cons_self
      have hC₁ : CircuitWiresIn U₁ C₁ := fun L hL ↦ h₁ L (List.mem_cons_of_mem _ hL)
      have hC₂ : CircuitWiresIn U₂ C₂ := fun L hL ↦ h₂ L (List.mem_cons_of_mem _ hL)
      obtain ⟨hcL₁, hcC₁⟩ := isCompliant_cons.mp hc₁
      obtain ⟨hcL₂, hcC₂⟩ := isCompliant_cons.mp hc₂
      obtain ⟨hdep, hwire, hcomp, hsp, hex⟩ := ih C₂ hC₁ hC₂ hcC₁ hcC₂
      have hL₁_supp : ∀ v, v ∉ U₁ → L₁.swapPerm v = v :=
        fun v hv ↦ layer_swapPerm_eq_of_notMem hL₁ hv
      have hL₂_supp : ∀ v, v ∉ U₂ → L₂.swapPerm v = v :=
        fun v hv ↦ layer_swapPerm_eq_of_notMem hL₂ hv
      have hC₂_supp : ∀ v, v ∉ U₂ → swapPerm C₂ v = v := by
        have haux : ∀ (C : LayeredCircuit n), CircuitWiresIn U₂ C →
            ∀ v, v ∉ U₂ → swapPerm C v = v := by
          intro C hC v hv
          induction C with
          | nil => simp
          | cons L Cs ihC =>
            simp only [swapPerm_cons, Equiv.Perm.mul_apply]
            rw [layer_swapPerm_eq_of_notMem (hC L List.mem_cons_self) hv,
              ihC (fun L' hL' ↦ hC L' (List.mem_cons_of_mem _ hL'))]
        exact haux C₂ hC₂
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simp only [zipCircuit, depth_cons, hdep]
        omega
      · intro L hL
        rcases List.mem_cons.mp hL with rfl | htail
        · exact mergeLayer_wiresIn hdisj L₁ L₂ hL₁ hL₂
        · exact hwire L htail
      · exact isCompliant_cons.mpr ⟨mergeLayer_isCompliant hdisj L₁ L₂ hL₁ hL₂ hcL₁ hcL₂, hcomp⟩
      · simp only [zipCircuit, swapPerm_cons, hsp, mergeLayer_swapPerm]
        have hcomm1 : L₂.swapPerm * L₁.swapPerm = L₁.swapPerm * L₂.swapPerm :=
          perm_comm_of_disjoint_support hdisj.symm hL₂_supp hL₁_supp
        have hcomm2 : swapPerm C₂ * L₁.swapPerm = L₁.swapPerm * swapPerm C₂ :=
          perm_comm_of_disjoint_support hdisj.symm hC₂_supp hL₁_supp
        calc swapPerm C₁ * swapPerm C₂ * (L₂.swapPerm * L₁.swapPerm)
            = swapPerm C₁ * (swapPerm C₂ * L₁.swapPerm) * L₂.swapPerm := by
              rw [hcomm1]; simp only [mul_assoc]
          _ = swapPerm C₁ * (L₁.swapPerm * swapPerm C₂) * L₂.swapPerm := by rw [hcomm2]
          _ = swapPerm C₁ * L₁.swapPerm * (swapPerm C₂ * L₂.swapPerm) := by simp only [mul_assoc]
      · intro σ₁ σ₂ hσ₁ hσ₂
        simp only [zipCircuit, extractNonSwap_cons_fst, mergeLayer_nonSwapGates, List.map_append,
          mergeLayer_swapPerm]
        have hmap1 :
            L₁.nonSwapGates.map (GateOp.mapWires (σ₁ * σ₂)⁻¹) =
              L₁.nonSwapGates.map (GateOp.mapWires σ₁⁻¹) := by
          refine List.map_congr_left fun g hg ↦ ?_
          have hgL : g ∈ L₁.gates := (Layer.mem_nonSwapGates_iff.mp hg).1
          refine mapWires_eq_of_eqOn_wires fun v hv ↦ ?_
          have hvU1 : v ∈ U₁ := hL₁ g hgL hv
          have hσ1_mem : σ₁⁻¹ v ∈ U₁ := by
            by_contra hnot
            have h1 : σ₁ (σ₁⁻¹ v) = σ₁⁻¹ v := hσ₁ (σ₁⁻¹ v) hnot
            rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at h1
            exact hnot (h1 ▸ hvU1)
          rw [mul_inv_rev, Equiv.Perm.mul_apply,
            inv_support hσ₂ (σ₁⁻¹ v) (Finset.disjoint_left.mp hdisj hσ1_mem)]
        have hmap2 :
            L₂.nonSwapGates.map (GateOp.mapWires (σ₁ * σ₂)⁻¹) =
              L₂.nonSwapGates.map (GateOp.mapWires σ₂⁻¹) := by
          refine List.map_congr_left fun g hg ↦ ?_
          have hgL : g ∈ L₂.gates := (Layer.mem_nonSwapGates_iff.mp hg).1
          refine mapWires_eq_of_eqOn_wires fun v hv ↦ ?_
          rw [mul_inv_rev, Equiv.Perm.mul_apply,
            inv_support hσ₁ v (Finset.disjoint_right.mp hdisj (hL₂ g hgL hv))]
        have hperm_next :
            L₂.swapPerm * L₁.swapPerm * (σ₁ * σ₂) = (L₁.swapPerm * σ₁) * (L₂.swapPerm * σ₂) := by
          have hc1 : L₂.swapPerm * L₁.swapPerm = L₁.swapPerm * L₂.swapPerm :=
            perm_comm_of_disjoint_support hdisj.symm hL₂_supp hL₁_supp
          have hc2 : L₂.swapPerm * σ₁ = σ₁ * L₂.swapPerm :=
            perm_comm_of_disjoint_support hdisj.symm hL₂_supp hσ₁
          calc L₂.swapPerm * L₁.swapPerm * (σ₁ * σ₂)
              = L₁.swapPerm * (L₂.swapPerm * σ₁) * σ₂ := by rw [hc1]; simp only [mul_assoc]
            _ = L₁.swapPerm * (σ₁ * L₂.swapPerm) * σ₂ := by rw [hc2]
            _ = L₁.swapPerm * σ₁ * (L₂.swapPerm * σ₂) := by simp only [mul_assoc]
        rw [hmap1, hmap2, hperm_next]
        have hrest := hex (L₁.swapPerm * σ₁) (L₂.swapPerm * σ₂)
          (mul_support hL₁_supp hσ₁) (mul_support hL₂_supp hσ₂)
        have hstep1 := List.Perm.append_left
          (L₁.nonSwapGates.map (GateOp.mapWires σ₁⁻¹) ++
            L₂.nonSwapGates.map (GateOp.mapWires σ₂⁻¹)) hrest
        refine hstep1.trans ?_
        simp only [List.append_assoc]
        refine List.Perm.append_left _ ?_
        rw [← List.append_assoc, ← List.append_assoc]
        exact List.Perm.append_right _ List.perm_append_comm

/-! ### Executing 2-Qubit Gates inside a Bounded-Diameter Cluster -/

private theorem adj_or_common_neighbor_of_ediam_le_two {n : ℕ} {G : SimpleGraph (Fin n)}
    {U : Finset (Fin n)} (hed : (G.induce (U : Set (Fin n))).ediam ≤ 2)
    {p q : Fin n} (hp : p ∈ U) (hq : q ∈ U) (hne : p ≠ q) :
    G.Adj p q ∨ ∃ r ∈ U, r ≠ p ∧ r ≠ q ∧ G.Adj p r ∧ G.Adj r q := by
  by_cases hadj : G.Adj p q
  · exact Or.inl hadj
  · right
    have hdist : (G.induce (U : Set (Fin n))).edist ⟨p, hp⟩ ⟨q, hq⟩ ≤ 2 :=
      SimpleGraph.edist_le_ediam.trans hed
    have hne_top : (G.induce (U : Set (Fin n))).edist ⟨p, hp⟩ ⟨q, hq⟩ ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt hdist (ENat.natCast_lt_top 2))
    obtain ⟨w, hwlen⟩ := SimpleGraph.exists_walk_of_edist_ne_top hne_top
    have hlen : w.length ≤ 2 := by
      have hcast : (w.length : ℕ∞) ≤ 2 := hwlen ▸ hdist
      exact_mod_cast hcast
    cases w with
    | nil => exact absurd rfl hne
    | @cons _ r _ hpr w' =>
      cases w' with
      | nil => exact absurd hpr hadj
      | @cons _ s _ hrs w'' =>
        cases w'' with
        | nil =>
          exact ⟨r.1, r.2, Subtype.coe_ne_coe.mpr hpr.ne.symm, Subtype.coe_ne_coe.mpr hrs.ne,
            hpr, hrs⟩
        | cons _ _ =>
          simp only [SimpleGraph.Walk.length_cons] at hlen
          omega

private theorem compile_single_twoGate_in_cluster {n : ℕ} {G : SimpleGraph (Fin n)}
    {U : Finset (Fin n)} (hed : (G.induce (U : Set (Fin n))).ediam ≤ 2)
    (M : Cslib.Quantum.Gate 2) {p q : Fin n} (hp : p ∈ U) (hq : q ∈ U) (hne : p ≠ q) :
    ∃ C : LayeredCircuit n,
      depth C ≤ (if (G.induce (U : Set (Fin n))).ediam ≤ 1 then 1 else 3) ∧
      CircuitWiresIn U C ∧
      IsCompliant G C ∧
      swapPerm C = 1 ∧
      (extractNonSwap 1 C).1 = [GateOp.two M p q hne] := by
  have h1_case : G.Adj p q →
      ∃ C : LayeredCircuit n,
        depth C ≤ 1 ∧
        CircuitWiresIn U C ∧
        IsCompliant G C ∧
        swapPerm C = 1 ∧
        (extractNonSwap 1 C).1 = [GateOp.two M p q hne] := by
    intro hadj
    refine ⟨[Layer.singleton (GateOp.two M p q hne)], by simp, ?_, ?_, ?_, ?_⟩
    · intro L hL g hg
      rcases List.mem_singleton.mp hL with rfl
      rw [Layer.gates_singleton] at hg
      rcases List.mem_singleton.mp hg with rfl
      intro x hx
      simp only [GateOp.wires_two, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    · exact isCompliant_cons.mpr
        ⟨(Layer.isCompliant_singleton G _).mpr (by simpa using hadj), isCompliant_nil G⟩
    · simp
    · simp
  split_ifs with hed1
  · have hdist : (G.induce (U : Set (Fin n))).edist ⟨p, hp⟩ ⟨q, hq⟩ ≤ 1 :=
      SimpleGraph.edist_le_ediam.trans hed1
    have hadj : G.Adj p q := by
      rcases SimpleGraph.edist_le_one_iff_adj_or_eq.mp hdist with h | h
      · exact h
      · exact absurd (congrArg Subtype.val h) hne
    exact h1_case hadj
  · rcases adj_or_common_neighbor_of_ediam_le_two hed hp hq hne with
        hadj | ⟨r, hr, hrp, hrq, hpr, hrq_adj⟩
    · obtain ⟨C, hd, hw, hc, hsp, hex⟩ := h1_case hadj
      exact ⟨C, by omega, hw, hc, hsp, hex⟩
    · let sw : GateOp n := GateOp.swap p r hrp.symm
      let gt : GateOp n := GateOp.two M r q hrq
      let L₁ : Layer n := Layer.singleton sw
      let L₂ : Layer n := Layer.singleton gt
      refine ⟨[L₁, L₂, L₁], by simp, ?_, ?_, ?_, ?_⟩
      · intro L hL g hg
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
        rcases hL with rfl | rfl | rfl
        · rw [Layer.gates_singleton] at hg
          rcases List.mem_singleton.mp hg with rfl
          intro x hx
          simp only [sw, GateOp.wires_swap, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        · rw [Layer.gates_singleton] at hg
          rcases List.mem_singleton.mp hg with rfl
          intro x hx
          simp only [gt, GateOp.wires_two, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        · rw [Layer.gates_singleton] at hg
          rcases List.mem_singleton.mp hg with rfl
          intro x hx
          simp only [sw, GateOp.wires_swap, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
      · refine isCompliant_cons.mpr
          ⟨(Layer.isCompliant_singleton G _).mpr (by simpa [sw] using hpr),
          isCompliant_cons.mpr
          ⟨(Layer.isCompliant_singleton G _).mpr (by simpa [gt] using hrq_adj),
          isCompliant_cons.mpr
          ⟨(Layer.isCompliant_singleton G _).mpr (by simpa [sw] using hpr),
            isCompliant_nil G⟩⟩⟩
      · simp [L₁, L₂, sw, gt]
      · simp [L₁, L₂, sw, gt, Equiv.swap_apply_of_ne_of_ne hne.symm hrq.symm]

private theorem compile_twoGates_in_cluster {n : ℕ} {G : SimpleGraph (Fin n)}
    {U : Finset (Fin n)} (hed : (G.induce (U : Set (Fin n))).ediam ≤ 2)
    (dGate : ℕ) (hdG : (if (G.induce (U : Set (Fin n))).ediam ≤ 1 then 1 else 3) ≤ dGate)
    (gs : List (GateOp n))
    (hgs : ∀ g ∈ gs, (∃ M p q hne, g = GateOp.two M p q hne) ∧ g.wires ⊆ U) :
    ∃ C : LayeredCircuit n,
      depth C ≤ dGate * gs.length ∧
      CircuitWiresIn U C ∧
      IsCompliant G C ∧
      swapPerm C = 1 ∧
      (extractNonSwap 1 C).1 = gs := by
  induction gs with
  | nil =>
    exact ⟨[], by simp, (fun _ h ↦ nomatch h), isCompliant_nil G, by simp, by simp⟩
  | cons g gs ih =>
    obtain ⟨⟨M, p, q, hne, rfl⟩, hgw⟩ := hgs g List.mem_cons_self
    have hp : p ∈ U := hgw (by simp)
    have hq : q ∈ U := hgw (by simp)
    obtain ⟨C₁, hd₁, hw₁, hc₁, hsp₁, hex₁⟩ :=
      compile_single_twoGate_in_cluster hed M hp hq hne
    obtain ⟨C₂, hd₂, hw₂, hc₂, hsp₂, hex₂⟩ :=
      ih fun g' hg' ↦ hgs g' (List.mem_cons_of_mem _ hg')
    refine ⟨C₁ ++ C₂, ?_, ?_, isCompliant_append.mpr ⟨hc₁, hc₂⟩, ?_, ?_⟩
    · simp only [depth_append, List.length_cons]
      have : depth C₁ ≤ dGate := hd₁.trans hdG
      nlinarith
    · intro L hL
      rcases List.mem_append.mp hL with h | h
      · exact hw₁ L h
      · exact hw₂ L h
    · simp [hsp₁, hsp₂]
    · rw [extractNonSwap_append, hsp₁, mul_one, hex₁, hex₂]
      rfl

/-! ### Batch Assignment and Cluster Compilation -/

private theorem exists_disjoint_pairs_in_finset {n : ℕ} (U : Finset (Fin n)) :
    ∃ ps : List (Fin n × Fin n),
      ps.length = U.card / 2 ∧
      (∀ e ∈ ps, e.1 ≠ e.2 ∧ e.1 ∈ U ∧ e.2 ∈ U) ∧
      (ps.Pairwise fun e₁ e₂ ↦ Disjoint ({e₁.1, e₁.2} : Finset (Fin n)) {e₂.1, e₂.2}) := by
  have haux : ∀ (k : ℕ) (S : Finset (Fin n)), S.card = k →
      ∃ ps : List (Fin n × Fin n),
        ps.length = k / 2 ∧
        (∀ e ∈ ps, e.1 ≠ e.2 ∧ e.1 ∈ S ∧ e.2 ∈ S) ∧
        (ps.Pairwise fun e₁ e₂ ↦ Disjoint ({e₁.1, e₁.2} : Finset (Fin n)) {e₂.1, e₂.2}) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro S hS
      by_cases hk : k < 2
      · refine ⟨[], by simp; omega, (fun _ h ↦ nomatch h), List.Pairwise.nil⟩
      · have h2 : 1 < S.card := by omega
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h2
        let S' := (S.erase a).erase b
        have hb' : b ∈ S.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
        have hS'card : S'.card = k - 2 := by
          rw [Finset.card_erase_of_mem hb', Finset.card_erase_of_mem ha, hS]
          omega
        obtain ⟨ps, hlen, hmem, hpw⟩ := ih (k - 2) (by omega) S' hS'card
        refine ⟨(a, b) :: ps, by simp [hlen]; omega, ?_, ?_⟩
        · intro e he
          rcases List.mem_cons.mp he with rfl | htail
          · exact ⟨hab, ha, hb⟩
          · obtain ⟨hne, h1, h2⟩ := hmem e htail
            exact ⟨hne,
              Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h1),
              Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h2)⟩
        · refine List.pairwise_cons.mpr ⟨fun e he ↦ ?_, hpw⟩
          obtain ⟨_, h1, h2⟩ := hmem e he
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
          rcases hx1 with rfl | rfl <;> rcases hx2 with rfl | rfl
          · exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase h1)).1 rfl
          · exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase h2)).1 rfl
          · exact (Finset.mem_erase.mp h1).1 rfl
          · exact (Finset.mem_erase.mp h2).1 rfl
  exact haux U.card U rfl

private theorem exists_perm_map_eq {n : ℕ} {xs ys : List (Fin n)}
    (hlen : xs.length = ys.length) (hx : xs.Nodup) (hy : ys.Nodup) :
    ∃ π : Equiv.Perm (Fin n), ∀ (i : ℕ) (hi : i < xs.length),
      π xs[i] = ys[i]'(hlen ▸ hi) := by
  classical
  let s : Finset (Fin n) := xs.toFinset
  let t : Finset (Fin n) := ys.toFinset
  have hscard : s.card = xs.length := List.toFinset_card_of_nodup hx
  have htcard : t.card = ys.length := List.toFinset_card_of_nodup hy
  have hcard_eq : s.card = t.card := by omega
  let e_s : Fin xs.length ≃ {x // x ∈ s} :=
    { toFun := fun i ↦ ⟨xs[i.1], List.mem_toFinset.mpr (List.getElem_mem i.2)⟩
      invFun := fun x ↦ ⟨xs.idxOf x.1, List.idxOf_lt_length_of_mem (List.mem_toFinset.mp x.2)⟩
      left_inv := fun i ↦ by ext; exact List.Nodup.idxOf_getElem hx i.1 i.2
      right_inv := fun x ↦ Subtype.ext
        (List.getElem_idxOf (List.idxOf_lt_length_of_mem (List.mem_toFinset.mp x.2))) }
  let e_t : Fin xs.length ≃ {y // y ∈ t} :=
    { toFun := fun i ↦ ⟨ys[i.1]'(hlen ▸ i.2), List.mem_toFinset.mpr (List.getElem_mem _)⟩
      invFun := fun y ↦
        ⟨ys.idxOf y.1, hlen ▸ List.idxOf_lt_length_of_mem (List.mem_toFinset.mp y.2)⟩
      left_inv := fun i ↦ by ext; exact List.Nodup.idxOf_getElem hy i.1 (hlen ▸ i.2)
      right_inv := fun y ↦ Subtype.ext
        (List.getElem_idxOf (List.idxOf_lt_length_of_mem (List.mem_toFinset.mp y.2))) }
  let f : {x // x ∈ s} ≃ {y // y ∈ t} := e_s.symm.trans e_t
  have hcompl_type : Fintype.card {x : Fin n // x ∉ s} = Fintype.card {y : Fin n // y ∉ t} := by
    simp [Fintype.card_subtype_compl, hcard_eq]
  let g : {x : Fin n // x ∉ s} ≃ {y : Fin n // y ∉ t} := Fintype.equivOfCardEq hcompl_type
  let π : Equiv.Perm (Fin n) :=
    (Equiv.sumCompl (· ∈ s)).symm.trans ((Equiv.sumCongr f g).trans (Equiv.sumCompl (· ∈ t)))
  refine ⟨π, fun i hi ↦ ?_⟩
  have hmem : xs[i] ∈ s := List.mem_toFinset.mpr (List.getElem_mem hi)
  have heq : e_s.symm ⟨xs[i], hmem⟩ = ⟨i, hi⟩ := e_s.symm_apply_eq.mpr rfl
  change (Equiv.sumCompl (· ∈ t))
    ((Equiv.sumCongr f g) ((Equiv.sumCompl (· ∈ s)).symm xs[i])) = ys[i]'(hlen ▸ hi)
  simp [Equiv.sumCompl_symm_apply_of_pos hmem, f, heq, e_t]

private def twoGateVerts {n : ℕ} : List (GateOp n) → List (Fin n)
  | [] => []
  | .two _ p q _ :: gs => p :: q :: twoGateVerts gs
  | _ :: gs => twoGateVerts gs

private theorem twoGateVerts_length {n : ℕ} {gs : List (GateOp n)}
    (htwo : ∀ g ∈ gs, ∃ M p q hne, g = GateOp.two M p q hne) :
    (twoGateVerts gs).length = 2 * gs.length := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    obtain ⟨M, p, q, hne, rfl⟩ := htwo g List.mem_cons_self
    simp only [twoGateVerts, List.length_cons]
    have := ih fun g' hg' ↦ htwo g' (List.mem_cons_of_mem _ hg')
    omega

private theorem mem_twoGateVerts_iff {n : ℕ} {gs : List (GateOp n)}
    (htwo : ∀ g ∈ gs, ∃ M p q hne, g = GateOp.two M p q hne) (v : Fin n) :
    v ∈ twoGateVerts gs ↔ ∃ g ∈ gs, v ∈ g.wires := by
  induction gs with
  | nil => simp [twoGateVerts]
  | cons g gs ih =>
    obtain ⟨M, p, q, hne, rfl⟩ := htwo g List.mem_cons_self
    simp only [twoGateVerts, List.mem_cons, exists_eq_or_imp, GateOp.wires_two,
      Finset.mem_insert, Finset.mem_singleton]
    rw [ih fun g' hg' ↦ htwo g' (List.mem_cons_of_mem _ hg')]
    tauto

private theorem twoGateVerts_nodup {n : ℕ} {gs : List (GateOp n)}
    (htwo : ∀ g ∈ gs, ∃ M p q hne, g = GateOp.two M p q hne)
    (hpw : gs.Pairwise fun g₁ g₂ ↦ Disjoint g₁.wires g₂.wires) :
    (twoGateVerts gs).Nodup := by
  induction gs with
  | nil => exact List.nodup_nil
  | cons g gs ih =>
    obtain ⟨M, p, q, hne, rfl⟩ := htwo g List.mem_cons_self
    rcases List.pairwise_cons.mp hpw with ⟨hg_disj, hgs_pw⟩
    have hgs_two : ∀ g' ∈ gs, ∃ M p q hne, g' = GateOp.two M p q hne :=
      fun g' hg' ↦ htwo g' (List.mem_cons_of_mem _ hg')
    simp only [twoGateVerts, List.nodup_cons, List.mem_cons, not_or]
    refine ⟨⟨hne, ?_⟩, ?_, ih hgs_two hgs_pw⟩
    · rw [mem_twoGateVerts_iff hgs_two]
      rintro ⟨g', hg', hpg'⟩
      exact Finset.disjoint_left.mp (hg_disj g' hg') (by simp) hpg'
    · rw [mem_twoGateVerts_iff hgs_two]
      rintro ⟨g', hg', hqg'⟩
      exact Finset.disjoint_left.mp (hg_disj g' hg') (by simp) hqg'

private def pairVerts {n : ℕ} : List (Fin n × Fin n) → List (Fin n)
  | [] => []
  | (a, b) :: ps => a :: b :: pairVerts ps

private theorem pairVerts_length {n : ℕ} (ps : List (Fin n × Fin n)) :
    (pairVerts ps).length = 2 * ps.length := by
  induction ps with
  | nil => rfl
  | cons e ps ih =>
    rcases e with ⟨a, b⟩
    simp only [pairVerts, List.length_cons]
    omega

private theorem mem_pairVerts_iff {n : ℕ} (ps : List (Fin n × Fin n)) (v : Fin n) :
    v ∈ pairVerts ps ↔ ∃ e ∈ ps, v = e.1 ∨ v = e.2 := by
  induction ps with
  | nil => simp [pairVerts]
  | cons e ps ih =>
    rcases e with ⟨a, b⟩
    simp only [pairVerts, List.mem_cons, exists_eq_or_imp, ih, or_assoc]

private theorem pairVerts_nodup {n : ℕ} {ps : List (Fin n × Fin n)}
    (hne : ∀ e ∈ ps, e.1 ≠ e.2)
    (hpw : ps.Pairwise fun e₁ e₂ ↦ Disjoint ({e₁.1, e₁.2} : Finset (Fin n)) {e₂.1, e₂.2}) :
    (pairVerts ps).Nodup := by
  induction ps with
  | nil => exact List.nodup_nil
  | cons e ps ih =>
    rcases e with ⟨a, b⟩
    rcases List.pairwise_cons.mp hpw with ⟨he_disj, hps_pw⟩
    have hab : a ≠ b := hne (a, b) List.mem_cons_self
    simp only [pairVerts, List.nodup_cons, List.mem_cons, not_or]
    refine ⟨⟨hab, ?_⟩, ?_, ih (fun e' he' ↦ hne e' (List.mem_cons_of_mem _ he')) hps_pw⟩
    · rw [mem_pairVerts_iff]
      rintro ⟨e', he', ha'⟩
      have ha1 : a ∈ ({a, b} : Finset (Fin n)) := by simp
      have ha2 : a ∈ ({e'.1, e'.2} : Finset (Fin n)) := by
        rcases ha' with rfl | rfl <;> simp
      exact Finset.disjoint_left.mp (he_disj e' he') ha1 ha2
    · rw [mem_pairVerts_iff]
      rintro ⟨e', he', hb'⟩
      have hb1 : b ∈ ({a, b} : Finset (Fin n)) := by simp
      have hb2 : b ∈ ({e'.1, e'.2} : Finset (Fin n)) := by
        rcases hb' with rfl | rfl <;> simp
      exact Finset.disjoint_left.mp (he_disj e' he') hb1 hb2

private theorem exists_cluster_target_verts {n : ℕ} (cs : List (Finset (Fin n)))
    (hdisj : cs.Pairwise Disjoint) :
    ∃ ys : List (Fin n),
      ys.length = 2 * (cs.map fun U ↦ U.card / 2).sum ∧
      ys.Nodup ∧
      (∀ v ∈ ys, v ∈ unionList cs) ∧
      (∀ (cs_pre : List (Finset (Fin n))) (U : Finset (Fin n)) (cs_suf : List (Finset (Fin n))),
        cs = cs_pre ++ U :: cs_suf →
        ∀ v ∈ (ys.drop (2 * (cs_pre.map fun V ↦ V.card / 2).sum)).take (2 * (U.card / 2)),
          v ∈ U) := by
  induction cs with
  | nil =>
    refine ⟨[], by simp, List.nodup_nil, (fun _ h ↦ nomatch h), fun cs_pre U cs_suf heq ↦ ?_⟩
    have := congrArg List.length heq
    simp at this
  | cons U Us ih =>
    rcases List.pairwise_cons.mp hdisj with ⟨hU_disj, hUs_disj⟩
    obtain ⟨ysUs, hlenUs, hndUs, hmemUs, hsegUs⟩ := ih hUs_disj
    obtain ⟨psU, hps_len, hps_mem, hps_pw⟩ := exists_disjoint_pairs_in_finset U
    let ysU := pairVerts psU
    have hysU_len : ysU.length = 2 * (U.card / 2) := by
      rw [pairVerts_length, hps_len]
    have hysU_nd : ysU.Nodup := pairVerts_nodup (fun e he ↦ (hps_mem e he).1) hps_pw
    have hysU_mem : ∀ v ∈ ysU, v ∈ U := by
      intro v hv
      rcases (mem_pairVerts_iff psU v).mp hv with ⟨e, he, rfl | rfl⟩
      · exact (hps_mem e he).2.1
      · exact (hps_mem e he).2.2
    have hdisj_U_Us : Disjoint U (unionList Us) := by
      rw [Finset.disjoint_left]
      intro x hxU hxUs
      obtain ⟨V, hV, hxV⟩ := mem_unionList.mp hxUs
      exact Finset.disjoint_left.mp (hU_disj V hV) hxU hxV
    refine ⟨ysU ++ ysUs, ?_, ?_, ?_, ?_⟩
    · simp only [List.length_append, hysU_len, hlenUs, List.map_cons, List.sum_cons]
      ring
    · rw [List.nodup_append]
      refine ⟨hysU_nd, hndUs, fun a ha b hb hab ↦ ?_⟩
      subst hab
      exact Finset.disjoint_left.mp hdisj_U_Us (hysU_mem a ha) (hmemUs a hb)
    · intro v hv
      rcases List.mem_append.mp hv with h | h
      · exact mem_unionList.mpr ⟨U, List.mem_cons_self, hysU_mem v h⟩
      · obtain ⟨V, hV, hxV⟩ := mem_unionList.mp (hmemUs v h)
        exact mem_unionList.mpr ⟨V, List.mem_cons_of_mem _ hV, hxV⟩
    · intro cs_pre V cs_suf heq v hv
      cases cs_pre with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at heq
        rcases heq with ⟨rfl, rfl⟩
        simp only [List.map_nil, List.sum_nil, mul_zero, List.drop_zero] at hv
        rw [← hysU_len, List.take_left] at hv
        exact hysU_mem v hv
      | cons W Ws =>
        simp only [List.cons_append, List.cons.injEq] at heq
        rcases heq with ⟨rfl, htail⟩
        simp only [List.map_cons, List.sum_cons, mul_add] at hv
        rw [← hysU_len, List.drop_append, List.drop_of_length_le (by omega),
          List.nil_append, Nat.add_sub_cancel_left] at hv
        exact hsegUs Ws V cs_suf htail v hv

private theorem compile_batch_via_clusters {n : ℕ} {G : SimpleGraph (Fin n)}
    (clusters : List (Finset (Fin n)))
    (hdisj : clusters.Pairwise Disjoint)
    (hclust : ∀ U ∈ clusters, (G.induce (U : Set (Fin n))).ediam ≤ 2)
    (dGate : ℕ)
    (hdG : ∀ U ∈ clusters, (if (G.induce (U : Set (Fin n))).ediam ≤ 1 then 1 else 3) ≤ dGate)
    (capBound : ℕ) (hcap : ∀ U ∈ clusters, U.card / 2 ≤ capBound)
    (batch : List (GateOp n))
    (htwo : ∀ g ∈ batch, ∃ M p q hne, g = GateOp.two M p q hne)
    (hpw : batch.Pairwise fun g₁ g₂ ↦ Disjoint g₁.wires g₂.wires)
    (hlen : batch.length ≤ (clusters.map fun U ↦ U.card / 2).sum) :
    ∃ (π : Equiv.Perm (Fin n)) (C : LayeredCircuit n),
      depth C ≤ dGate * capBound ∧
      IsCompliant G C ∧
      swapPerm C = 1 ∧
      (extractNonSwap π C).1.Perm batch := by
  obtain ⟨ys, hys_len, hys_nd, _, hys_seg⟩ := exists_cluster_target_verts clusters hdisj
  let xs := twoGateVerts batch
  have hxs_len : xs.length = 2 * batch.length := twoGateVerts_length htwo
  have hxs_nd : xs.Nodup := twoGateVerts_nodup htwo hpw
  let ys_pref := ys.take xs.length
  have hys_pref_len : xs.length = ys_pref.length := by
    simp only [ys_pref, List.length_take]
    omega
  have hys_pref_nd : ys_pref.Nodup := hys_nd.take
  obtain ⟨π, hπ⟩ := exists_perm_map_eq hys_pref_len hxs_nd hys_pref_nd
  have hslice_mem : ∀ (cs_pre : List (Finset (Fin n))) (U : Finset (Fin n))
      (cs_suf : List (Finset (Fin n))),
      clusters = cs_pre ++ U :: cs_suf →
      let k := (cs_pre.map fun V ↦ V.card / 2).sum
      let sub := (batch.drop k).take (U.card / 2)
      ∀ g ∈ sub, (g.mapWires π).wires ⊆ U := by
    intro cs_pre U cs_suf heq k sub g hg
    obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hg
    have hg_batch : g ∈ batch := List.mem_of_mem_drop (List.mem_of_mem_take hg)
    obtain ⟨M, p, q, hne, rfl⟩ := htwo g hg_batch
    have hk_idx_lt : k + idx < batch.length := by
      have hdrop_len : idx < (batch.drop k).length :=
        lt_of_lt_of_le hidx_lt (List.length_take_le' _ _)
      rw [List.length_drop] at hdrop_len
      omega
    have hidx_cap : idx < U.card / 2 := lt_of_lt_of_le hidx_lt (List.length_take_le _ _)
    have hbatch_get : batch[k + idx] = GateOp.two M p q hne := by
      rw [← hidx_eq, List.getElem_take, List.getElem_drop]
    have hverts_eq : ∀ (bs : List (GateOp n)) (j : ℕ) (hj : j < bs.length)
        (M p q hne) (hbt : ∀ g' ∈ bs, ∃ M' p' q' hne', g' = GateOp.two M' p' q' hne'),
        bs[j] = GateOp.two M p q hne →
        (twoGateVerts bs)[2 * j]'(by rw [twoGateVerts_length hbt]; omega) = p ∧
        (twoGateVerts bs)[2 * j + 1]'(by rw [twoGateVerts_length hbt]; omega) = q := by
      intro bs
      induction bs with
      | nil => intro j hj; exact nomatch hj
      | cons g₀ bs₀ ihb =>
        intro j hj M₀ p₀ q₀ hne₀ hbt hget
        obtain ⟨M₁, p₁, q₁, hne₁, rfl⟩ := hbt g₀ List.mem_cons_self
        cases j with
        | zero =>
          simp only [List.getElem_cons_zero, GateOp.two.injEq] at hget
          rcases hget with ⟨_, rfl, rfl⟩
          simp [twoGateVerts]
        | succ j' =>
          have hgt' : bs₀[j']'(by simpa using hj) = GateOp.two M₀ p₀ q₀ hne₀ := hget
          have hih := ihb j' (by simpa using hj) M₀ p₀ q₀ hne₀
            (fun g' hg' ↦ hbt g' (List.mem_cons_of_mem _ hg')) hgt'
          simpa [twoGateVerts, Nat.mul_succ, Nat.add_assoc] using hih
    obtain ⟨hp_xs, hq_xs⟩ := hverts_eq batch (k + idx) hk_idx_lt M p q hne htwo hbatch_get
    have h2ki_lt : 2 * (k + idx) < xs.length := by omega
    have h2ki1_lt : 2 * (k + idx) + 1 < xs.length := by omega
    have hπp : π p = ys[2 * (k + idx)]'(by omega) := by
      have h1 := hπ (2 * (k + idx)) h2ki_lt
      rw [hp_xs] at h1
      simpa [ys_pref] using h1
    have hπq : π q = ys[2 * (k + idx) + 1]'(by omega) := by
      have h1 := hπ (2 * (k + idx) + 1) h2ki1_lt
      rw [hq_xs] at h1
      simpa [ys_pref] using h1
    have hys_k : 2 * k + 2 * (U.card / 2) ≤ ys.length := by
      have hsum : (clusters.map fun V ↦ V.card / 2).sum =
          k + U.card / 2 + (cs_suf.map fun V ↦ V.card / 2).sum := by
        rw [heq]; simp [k, Nat.add_assoc]
      omega
    have hpU : π p ∈ U := by
      rw [hπp]
      refine hys_seg cs_pre U cs_suf heq _ ?_
      have hlt_sub : 2 * idx < ((ys.drop (2 * k)).take (2 * (U.card / 2))).length := by
        simp only [List.length_take, List.length_drop]
        omega
      have hget : ((ys.drop (2 * k)).take (2 * (U.card / 2)))[2 * idx]'hlt_sub =
          ys[2 * (k + idx)]'(by omega) := by
        simp [Nat.mul_add]
      rw [← hget]
      exact List.getElem_mem hlt_sub
    have hqU : π q ∈ U := by
      rw [hπq]
      refine hys_seg cs_pre U cs_suf heq _ ?_
      have hlt_sub : 2 * idx + 1 < ((ys.drop (2 * k)).take (2 * (U.card / 2))).length := by
        simp only [List.length_take, List.length_drop]
        omega
      have hget : ((ys.drop (2 * k)).take (2 * (U.card / 2)))[2 * idx + 1]'hlt_sub =
          ys[2 * (k + idx) + 1]'(by omega) := by
        simp [Nat.mul_add, Nat.add_assoc]
      rw [← hget]
      exact List.getElem_mem hlt_sub
    intro x hx
    simp only [GateOp.mapWires_two, GateOp.wires_two, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hpU
    · exact hqU
  have hcomp_suf : ∀ (cs_pre cs_suf : List (Finset (Fin n))),
      clusters = cs_pre ++ cs_suf →
      let k := (cs_pre.map fun V ↦ V.card / 2).sum
      ∃ C : LayeredCircuit n,
        depth C ≤ dGate * capBound ∧
        CircuitWiresIn (unionList cs_suf) C ∧
        IsCompliant G C ∧
        swapPerm C = 1 ∧
        (extractNonSwap 1 C).1.Perm ((batch.drop k).map (GateOp.mapWires π)) := by
    intro cs_pre cs_suf
    induction cs_suf generalizing cs_pre with
    | nil =>
      intro heq
      have hkeq :
          (cs_pre.map fun V ↦ V.card / 2).sum = (clusters.map fun V ↦ V.card / 2).sum := by
        rw [heq, List.append_nil]
      have hdrop_nil : batch.drop (cs_pre.map fun V ↦ V.card / 2).sum = [] :=
        List.drop_eq_nil_of_le (by omega)
      refine ⟨[], by simp, (fun _ h ↦ nomatch h), isCompliant_nil G, by simp, ?_⟩
      simp [hdrop_nil]
    | cons U Us ih =>
      intro heq
      set k := (cs_pre.map fun V ↦ V.card / 2).sum
      have hUmem : U ∈ clusters := by rw [heq]; simp
      have hU_ed : (G.induce (U : Set (Fin n))).ediam ≤ 2 := hclust U hUmem
      have hU_dG := hdG U hUmem
      have hU_cap := hcap U hUmem
      let sub := (batch.drop k).take (U.card / 2)
      have hsub_wires : ∀ g ∈ sub.map (GateOp.mapWires π),
          (∃ M p q hne, g = GateOp.two M p q hne) ∧ g.wires ⊆ U := by
        intro g hg
        rcases List.mem_map.mp hg with ⟨g₀, hg₀, rfl⟩
        obtain ⟨M, p, q, hne, rfl⟩ := htwo g₀ (List.mem_of_mem_drop (List.mem_of_mem_take hg₀))
        exact ⟨⟨M, π p, π q, π.injective.ne hne, GateOp.mapWires_two π M p q hne⟩,
          hslice_mem cs_pre U Us heq _ hg₀⟩
      obtain ⟨C₁, hd₁, hw₁, hc₁, hsp₁, hex₁⟩ :=
        compile_twoGates_in_cluster hU_ed dGate hU_dG (sub.map (GateOp.mapWires π)) hsub_wires
      have hd₁' : depth C₁ ≤ dGate * capBound := by
        have hlen_sub : (sub.map (GateOp.mapWires π)).length ≤ capBound := by
          rw [List.length_map]
          exact (List.length_take_le _ _).trans hU_cap
        exact hd₁.trans (Nat.mul_le_mul_left dGate hlen_sub)
      have heq_next : clusters = (cs_pre ++ [U]) ++ Us := by
        rw [heq, List.append_assoc]; rfl
      obtain ⟨C₂, hd₂, hw₂, hc₂, hsp₂, hex₂⟩ := ih (cs_pre ++ [U]) heq_next
      have hk_next : ((cs_pre ++ [U]).map fun V ↦ V.card / 2).sum = k + U.card / 2 := by
        simp [k]
      rw [hk_next] at hex₂
      have hdisj_U_Us : Disjoint U (unionList Us) := by
        have hpw_suf : (U :: Us).Pairwise Disjoint := by
          have hpw_app := hdisj
          rw [heq, List.pairwise_append] at hpw_app
          exact hpw_app.2.1
        rcases List.pairwise_cons.mp hpw_suf with ⟨hU_d, _⟩
        rw [Finset.disjoint_left]
        intro x hxU hxUs
        obtain ⟨V, hV, hxV⟩ := mem_unionList.mp hxUs
        exact Finset.disjoint_left.mp (hU_d V hV) hxU hxV
      obtain ⟨hz_dep, hz_wire, hz_comp, hz_sp, hz_ex⟩ :=
        zipCircuit_spec hdisj_U_Us C₁ C₂ hw₁ hw₂ hc₁ hc₂
      refine ⟨zipCircuit hdisj_U_Us C₁ C₂ hw₁ hw₂, ?_, ?_, hz_comp, ?_, ?_⟩
      · rw [hz_dep]
        exact max_le hd₁' hd₂
      · intro L hL g hg x hx
        rcases Finset.mem_union.mp (hz_wire L hL g hg hx) with h | h
        · exact mem_unionList.mpr ⟨U, List.mem_cons_self, h⟩
        · obtain ⟨V, hV, hxV⟩ := mem_unionList.mp h
          exact mem_unionList.mpr ⟨V, List.mem_cons_of_mem _ hV, hxV⟩
      · rw [hz_sp, hsp₁, hsp₂, mul_one]
      · have hex_one := hz_ex 1 1 (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
        rw [mul_one, hex₁] at hex_one
        have hsplit : batch.drop k = sub ++ batch.drop (k + U.card / 2) := by
          simp [sub, Nat.add_comm]
        rw [hsplit, List.map_append]
        exact hex_one.trans (List.Perm.append_left _ hex₂)
  obtain ⟨C, hd, _, hc, hsp, hex⟩ := hcomp_suf [] clusters rfl
  simp only [List.map_nil, List.sum_nil, List.drop_zero] at hex
  refine ⟨π, C, hd, hc, hsp, ?_⟩
  have hpull : (extractNonSwap π C).1 = (extractNonSwap 1 C).1.map (GateOp.mapWires π⁻¹) := by
    simpa using extractNonSwap_mul_right 1 π C
  rw [hpull]
  have hback : (batch.map (GateOp.mapWires π)).map (GateOp.mapWires π⁻¹) = batch := by
    rw [List.map_map]
    have hcomp : GateOp.mapWires π⁻¹ ∘ GateOp.mapWires π = id := by
      funext g
      simp [Function.comp_apply, ← GateOp.mapWires_mul]
    simp [hcomp]
  exact (hex.map (GateOp.mapWires π⁻¹)).trans (by rw [hback])

/-- Compile any single layer `L` using a family of disjoint diameter-`≤ 2` clusters with total
pair capacity `totalCap = ∑ U.card / 2 ≥ 1` and per-cluster capacity `≤ capBound`. -/
theorem compile_layer_via_clusters {n : ℕ} {G : SimpleGraph (Fin n)} (hG : G.Connected)
    (clusters : List (Finset (Fin n)))
    (hdisj : clusters.Pairwise Disjoint)
    (hclust : ∀ U ∈ clusters, (G.induce (U : Set (Fin n))).ediam ≤ 2)
    (dGate : ℕ)
    (hdG : ∀ U ∈ clusters, (if (G.induce (U : Set (Fin n))).ediam ≤ 1 then 1 else 3) ≤ dGate)
    (capBound : ℕ) (hcap : ∀ U ∈ clusters, U.card / 2 ≤ capBound)
    (htot_pos : 0 < (clusters.map fun U ↦ U.card / 2).sum)
    (L : Layer n) :
    let totalCap := (clusters.map fun U ↦ U.card / 2).sum
    let twoGates := L.nonSwapGates.filter fun g ↦ match g with | .two _ _ _ _ => true | _ => false
    let numBatches := (twoGates.length + totalCap - 1) / totalCap
    ∃ C' : LayeredCircuit n,
      depth C' ≤ 1 + numBatches * (routingNumber G + dGate * capBound) + routingNumber G ∧
      IsCompliant G C' ∧
      CompiledLayerSim 1 1 C' L := by
  set totalCap := (clusters.map fun U ↦ U.card / 2).sum
  set isTwo : GateOp n → Bool := fun g ↦ match g with | .two _ _ _ _ => true | _ => false
  set singleGates := L.nonSwapGates.filter fun g ↦ !isTwo g
  set twoGates := L.nonSwapGates.filter isTwo
  have hsingle_comp : ∀ g ∈ singleGates, g.IsCompliant G := by
    intro g hg
    have hg_ns : g ∈ L.nonSwapGates := (List.mem_filter.mp hg).1
    have hnot_sw : g.isSwap = false := (Layer.mem_nonSwapGates_iff.mp hg_ns).2
    have hnot_two : isTwo g = false := by
      have := (List.mem_filter.mp hg).2
      simpa using this
    cases g with
    | single U q => simp
    | two _ _ _ _ => simp [isTwo] at hnot_two
    | swap _ _ _ => simp at hnot_sw
  have hsingle_nonSwap : ∀ g ∈ singleGates, g.isSwap = false :=
    fun g hg ↦ (Layer.mem_nonSwapGates_iff.mp (List.mem_filter.mp hg).1).2
  let L_single : Layer n :=
    { gates := singleGates
      pairwise_disjoint := L.nonSwapGates_pairwise_disjoint.filter _ }
  have hLs_comp : L_single.IsCompliant G := Layer.IsCompliant.of_forall hsingle_comp
  have hLs_sp : L_single.swapPerm = 1 :=
    Layer.swapPerm_eq_one_of_forall_not_isSwap hsingle_nonSwap
  have hLs_ns : L_single.nonSwapGates = singleGates :=
    Layer.nonSwapGates_eq_gates_of_forall_not_isSwap hsingle_nonSwap
  have hbatches : ∀ (k : ℕ) (gs : List (GateOp n)) (σ_in : Equiv.Perm (Fin n)),
      gs.length ≤ k * totalCap →
      (∀ g ∈ gs, ∃ M p q hne, g = GateOp.two M p q hne) →
      (gs.Pairwise fun g₁ g₂ ↦ Disjoint g₁.wires g₂.wires) →
      ∃ (σ_out : Equiv.Perm (Fin n)) (C : LayeredCircuit n),
        depth C ≤ k * (routingNumber G + dGate * capBound) ∧
        IsCompliant G C ∧
        swapPerm C * σ_in = σ_out ∧
        (extractNonSwap σ_in C).1.Perm gs := by
    intro k
    induction k with
    | zero =>
      intro gs σ_in hlen _ _
      have hnil : gs = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
      subst hnil
      exact ⟨σ_in, [], by simp, isCompliant_nil G, by simp, by simp⟩
    | succ k ih =>
      intro gs σ_in hlen htwo hpw
      let b1 := gs.take totalCap
      let b2 := gs.drop totalCap
      have hb1_len : b1.length ≤ totalCap := List.length_take_le _ _
      have hb1_two : ∀ g ∈ b1, ∃ M p q hne, g = GateOp.two M p q hne :=
        fun g hg ↦ htwo g (List.mem_of_mem_take hg)
      have hb1_pw : b1.Pairwise fun g₁ g₂ ↦ Disjoint g₁.wires g₂.wires := hpw.take
      obtain ⟨π, C_b, hCb_dep, hCb_comp, hCb_sp, hCb_ex⟩ :=
        compile_batch_via_clusters clusters hdisj hclust dGate hdG capBound hcap
          b1 hb1_two hb1_pw hb1_len
      obtain ⟨p_route, hp_len, hp_perm⟩ :=
        exists_protocol_eq_routingDist_of_connected hG (π * σ_in⁻¹)
      have hp_le : p_route.length ≤ routingNumber G :=
        hp_len ▸ routingDist_le_routingNumber G (π * σ_in⁻¹)
      let C_route := ofRoutingProtocol p_route
      have hCr_comp : IsCompliant G C_route := isCompliant_ofRoutingProtocol p_route
      have hCr_sw : IsSwapCircuit C_route := isSwapCircuit_ofRoutingProtocol p_route
      have hCr_sp : swapPerm C_route = π * σ_in⁻¹ := by
        rw [swapPerm_ofRoutingProtocol, hp_perm]
      have hb2_len : b2.length ≤ k * totalCap := by
        simp only [b2, List.length_drop]
        have : (k + 1) * totalCap = k * totalCap + totalCap := by ring
        omega
      have hb2_two : ∀ g ∈ b2, ∃ M p q hne, g = GateOp.two M p q hne :=
        fun g hg ↦ htwo g (List.mem_of_mem_drop hg)
      have hb2_pw : b2.Pairwise fun g₁ g₂ ↦ Disjoint g₁.wires g₂.wires := hpw.drop
      obtain ⟨σ_out, C_rest, hRest_dep, hRest_comp, hRest_sp, hRest_ex⟩ :=
        ih b2 π hb2_len hb2_two hb2_pw
      refine ⟨σ_out, C_route ++ C_b ++ C_rest, ?_, ?_, ?_, ?_⟩
      · simp only [depth_append, C_route, depth_ofRoutingProtocol]
        have : (k + 1) * (routingNumber G + dGate * capBound) =
            routingNumber G + dGate * capBound + k * (routingNumber G + dGate * capBound) := by ring
        omega
      · exact isCompliant_append.mpr ⟨isCompliant_append.mpr ⟨hCr_comp, hCb_comp⟩, hRest_comp⟩
      · simp only [swapPerm_append, hCr_sp, hCb_sp, one_mul, mul_assoc]
        simpa [mul_assoc] using hRest_sp
      · rw [extractNonSwap_append, extractNonSwap_append, extractNonSwap_of_isSwapCircuit hCr_sw,
          List.nil_append, hCr_sp, swapPerm_append, hCb_sp, hCr_sp, one_mul, mul_assoc,
          inv_mul_cancel, mul_one]
        have hgs_eq : gs = b1 ++ b2 := (List.take_append_drop totalCap gs).symm
        rw [hgs_eq]
        exact List.Perm.append hCb_ex hRest_ex
  set numBatches := (twoGates.length + totalCap - 1) / totalCap
  have htwo_le_batches : twoGates.length ≤ numBatches * totalCap := by
    have hdm : totalCap * numBatches + (twoGates.length + totalCap - 1) % totalCap =
        twoGates.length + totalCap - 1 := Nat.div_add_mod _ _
    have hmod := Nat.mod_lt (twoGates.length + totalCap - 1) htot_pos
    have hcomm : numBatches * totalCap = totalCap * numBatches := Nat.mul_comm _ _
    omega
  have htwo_spec : ∀ g ∈ twoGates, ∃ M p q hne, g = GateOp.two M p q hne := by
    intro g hg
    have hflag : isTwo g = true := (List.mem_filter.mp hg).2
    cases g with
    | single _ _ => simp [isTwo] at hflag
    | two M p q hne => exact ⟨M, p, q, hne, rfl⟩
    | swap _ _ _ => simp [isTwo] at hflag
  have htwo_pw : twoGates.Pairwise fun g₁ g₂ ↦ Disjoint g₁.wires g₂.wires :=
    L.nonSwapGates_pairwise_disjoint.filter _
  obtain ⟨σ_mid, C_two, hCt_dep, hCt_comp, hCt_sp, hCt_ex⟩ :=
    hbatches numBatches twoGates 1 htwo_le_batches htwo_spec htwo_pw
  obtain ⟨p_fin, hpf_len, hpf_perm⟩ :=
    exists_protocol_eq_routingDist_of_connected hG (L.swapPerm * σ_mid⁻¹)
  have hpf_le : p_fin.length ≤ routingNumber G :=
    hpf_len ▸ routingDist_le_routingNumber G (L.swapPerm * σ_mid⁻¹)
  let C_fin := ofRoutingProtocol p_fin
  have hCf_comp : IsCompliant G C_fin := isCompliant_ofRoutingProtocol p_fin
  have hCf_sw : IsSwapCircuit C_fin := isSwapCircuit_ofRoutingProtocol p_fin
  have hCf_sp : swapPerm C_fin = L.swapPerm * σ_mid⁻¹ := by
    rw [swapPerm_ofRoutingProtocol, hpf_perm]
  refine ⟨[L_single] ++ C_two ++ C_fin, ?_, ?_, CompiledLayerSim.mk ?_ ?_⟩
  · change depth ([L_single] ++ C_two ++ C_fin) ≤
      1 + numBatches * (routingNumber G + dGate * capBound) + routingNumber G
    simp only [depth_append, depth_cons, depth_nil, C_fin, depth_ofRoutingProtocol]
    omega
  · exact isCompliant_append.mpr
      ⟨isCompliant_append.mpr ⟨isCompliant_cons.mpr ⟨hLs_comp, isCompliant_nil G⟩, hCt_comp⟩,
        hCf_comp⟩
  · rw [extractNonSwap_append, extractNonSwap_append, extractNonSwap_of_isSwapCircuit hCf_sw,
      List.append_nil]
    have hL1_ex : (extractNonSwap 1 [L_single]).1 = singleGates := by
      have hmap : GateOp.mapWires (1 : Equiv.Perm (Fin n)) = id := funext GateOp.mapWires_one
      simp [hLs_ns, hmap]
    have hL1_sp : swapPerm [L_single] = 1 := by simp [swapPerm_cons, hLs_sp]
    rw [hL1_ex, hL1_sp, mul_one]
    have hperm_split : (singleGates ++ twoGates).Perm L.nonSwapGates := by
      have haux : ∀ gs : List (GateOp n),
          (gs.filter (fun g ↦ !isTwo g) ++ gs.filter isTwo).Perm gs := by
        intro gs
        induction gs with
        | nil => exact List.Perm.nil
        | cons g gs ih =>
          cases hg : isTwo g
          · simp only [List.filter_cons, hg, Bool.not_false, ite_true, Bool.false_eq_true,
              ite_false, List.cons_append]
            exact ih.cons g
          · simp only [List.filter_cons, hg, Bool.not_true, Bool.false_eq_true, ite_false,
              ite_true]
            exact List.perm_middle.trans (ih.cons g)
      exact haux L.nonSwapGates
    exact (List.Perm.append_left singleGates hCt_ex).trans hperm_split
  · simp only [swapPerm_append, swapPerm_cons, swapPerm_nil, one_mul, hLs_sp, hCf_sp, mul_one]
    rw [mul_one] at hCt_sp
    rw [hCt_sp, mul_assoc, inv_mul_cancel, mul_one]

/-- Every layer of pairwise-disjoint gates has at most `n / 2` non-SWAP 2-qubit gates. -/
theorem twoGates_length_le_half {n : ℕ} (L : Layer n) :
    (L.nonSwapGates.filter fun g ↦ match g with | .two _ _ _ _ => true | _ => false).length * 2 ≤
      n := by
  set isTwo : GateOp n → Bool := fun g ↦ match g with | .two _ _ _ _ => true | _ => false
  set gs := L.nonSwapGates.filter isTwo
  have htwo : ∀ g ∈ gs, ∃ M p q hne, g = GateOp.two M p q hne := by
    intro g hg
    have hf : isTwo g = true := (List.mem_filter.mp hg).2
    cases g with
    | single _ _ => simp [isTwo] at hf
    | two M p q hne => exact ⟨M, p, q, hne, rfl⟩
    | swap _ _ _ => simp [isTwo] at hf
  have hpw : gs.Pairwise fun g₁ g₂ ↦ Disjoint g₁.wires g₂.wires :=
    L.nonSwapGates_pairwise_disjoint.filter _
  have hnd : (twoGateVerts gs).Nodup := twoGateVerts_nodup htwo hpw
  have hlen : (twoGateVerts gs).length = 2 * gs.length := twoGateVerts_length htwo
  have hcard : (twoGateVerts gs).length ≤ n := by
    rw [← List.toFinset_card_of_nodup hnd]
    calc (twoGateVerts gs).toFinset.card
        ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = n := by simp
  change gs.length * 2 ≤ n
  omega

/-- Lift a uniform per-layer compilation depth bound `B` to `depthOverheadCircuit G C ≤ B` for
every positive-depth circuit `C`. -/
theorem depthOverheadCircuit_le_of_layer_bound {n : ℕ} {G : SimpleGraph (Fin n)} (B : ℝ)
    (hB : ∀ L : Layer n, ∃ C' : LayeredCircuit n,
      (depth C' : ℝ) ≤ B ∧ IsCompliant G C' ∧ CompiledLayerSim 1 1 C' L) :
    ∀ C : LayeredCircuit n, 0 < depth C → depthOverheadCircuit G C ≤ B := by
  have hcircuit : ∀ C : LayeredCircuit n, ∃ C' : LayeredCircuit n,
      (depth C' : ℝ) ≤ B * (depth C : ℝ) ∧ IsCompliant G C' ∧ SwapEquiv C' C := by
    intro C
    induction C with
    | nil =>
      exact ⟨[], by simp, isCompliant_nil G, SwapEquiv.refl []⟩
    | cons L Ls ih =>
      obtain ⟨C₁', hd₁, hc₁, hsim₁⟩ := hB L
      obtain ⟨C₂', hd₂, hc₂, heq₂⟩ := ih
      refine ⟨C₁' ++ C₂', ?_, isCompliant_append.mpr ⟨hc₁, hc₂⟩,
        SwapEquiv.append (SwapEquiv.of_compiledLayerSim hsim₁) heq₂⟩
      simp only [depth_append, depth_cons, Nat.cast_add, Nat.cast_one]
      nlinarith
  intro C hpos
  obtain ⟨C', hd, hc, heq⟩ := hcircuit C
  have hmin : (minCompliantDepth G C : ℝ) ≤ (depth C' : ℝ) :=
    Nat.cast_le.mpr (minCompliantDepth_le hc heq)
  have hdpos : (0 : ℝ) < (depth C : ℝ) := Nat.cast_pos.mpr hpos
  rw [depthOverheadCircuit_eq, div_le_iff₀ hdpos]
  exact hmin.trans hd

end Papers.arxiv_2402_02403
