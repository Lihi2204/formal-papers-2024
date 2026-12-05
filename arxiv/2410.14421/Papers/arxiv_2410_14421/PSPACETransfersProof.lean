module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harish Chandramouleeswaran, Prajakta
   Nimbhorkar, Nidhi Rathi, "Fair Division in a Variable Setting", arXiv:2410.14421,
   https://arxiv.org/abs/2410.14421. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_14421.PSPACETransfers
import Mathlib.Data.List.GetD

/-!
# PSPACE-Completeness Proof for Transfers-Only EF1-Restoration (Problem 3.4)

This module completes the unconditional proof (under standard Lean axioms) that Problem 3.4
(`EF1RestorationLang`) is `PSPACEComplete` via the polynomial-time reduction `andOrNCLEdgeToEF1`
defined and certified polynomial-time in `Papers.arxiv_2410_14421.PSPACETransfers`.

## Main results

* `mem_andOrNCLEdgeToEF1_iff`: exact yes/no equivalence with `Cslib.Complexity.NCL.AndOrNCLEdge`.
* `polyTimeReducible_AndOrNCLEdge_EF1Restoration`: `PolyTimeReducible` certificate.
* `thm_pspace_transfers`: `PSPACEComplete encMonotoneBinaryInstance EF1RestorationLang`.
-/

public section

namespace Papers.arxiv_2410_14421

open Cslib.GameTheory.FairDivision.Indivisible
open Cslib.Complexity
open Cslib.Complexity.NCL
open _root_.Turing.MultiTapeTM

section CleanEquiv

variable (x : AndOrNCLEdge.Instance)

private abbrev trN : ℕ := x.graph.vertices.length + 4
private abbrev trM : ℕ := 2 * trN x + x.initial.length

private theorem buildTransferInst_numAgents :
    (buildTransferInst x).numAgents = trN x := by
  rw [MonotoneBinaryInstance.numAgents_eq, buildTransferInst_generators]
  simp [trN]

private theorem buildTransferInst_numItems :
    (buildTransferInst x).numItems = trM x := by
  have htag : ((List.range (trN x)).flatMap fun a => [a, a]).length = 2 * trN x := by
    rw [List.length_flatMap]
    simp [List.map_const', List.sum_replicate, Nat.mul_comm]
  rw [MonotoneBinaryInstance.numItems_eq, buildTransferInst_initial]
  simp [trM, trN, htag]

private theorem initTags_getElem (n k : ℕ) (hk : k < 2 * n) :
    ((List.range n).flatMap fun a => [a, a])[k]'(by
      rw [List.length_flatMap]; simp [List.map_const', List.sum_replicate]; omega) = k / 2 := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    have hlen : ((List.range n).flatMap fun a => [a, a]).length = 2 * n := by
      rw [List.length_flatMap]; simp [List.map_const', List.sum_replicate, Nat.mul_comm]
    have hsplit : (List.range (n + 1)).flatMap (fun a => [a, a]) =
        ((List.range n).flatMap fun a => [a, a]) ++ [n, n] := by
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil]
    simp_rw [hsplit]
    by_cases hkn : k < 2 * n
    · rw [List.getElem_append_left (by omega)]
      exact ih k hkn
    · rw [List.getElem_append_right (by omega)]
      have hdiff : k - 2 * n = 0 ∨ k - 2 * n = 1 := by omega
      rcases hdiff with h0 | h1
      · simp [hlen, h0]; omega
      · simp [hlen, h1]; omega

private theorem buildTransferInst_generators_getElem
    (i : ℕ) (hi : i < (buildTransferInst x).generators.length) :
    (buildTransferInst x).generators[i] =
      if i = 0 then
        let vStart := if x.initial.getD x.edge false then nclEndOfDir x.graph x.edge true
          else nclEndOfDir x.graph x.edge false
        [[2 * (1 + vStart), 2 * (1 + vStart) + 1], [2 * trN x + x.edge]]
      else if i < 1 + x.graph.vertices.length then
        nclVertexGens x.graph (i - 1)
      else if i = 1 + x.graph.vertices.length then
        []
      else if i = 2 + x.graph.vertices.length then
        nclPoliceGens x.graph x.initial.length (x.graph.vertices.length + 2)
      else
        nclPoliceGens x.graph x.initial.length (x.graph.vertices.length + 3) := by
  have hi' : i < x.graph.vertices.length + 4 := by
    have := buildTransferInst_numAgents x
    rw [MonotoneBinaryInstance.numAgents_eq] at this
    dsimp only [trN] at this
    omega
  cases i with
  | zero =>
    simp [buildTransferInst_generators, trN]
  | succ j =>
    have hstep : (buildTransferInst x).generators[j + 1] =
        ((List.range x.graph.vertices.length).map (nclVertexGens x.graph) ++
          [[], nclPoliceGens x.graph x.initial.length (x.graph.vertices.length + 2),
            nclPoliceGens x.graph x.initial.length (x.graph.vertices.length + 3)])[j]'(by
        simp; omega) := rfl
    rw [hstep]
    by_cases hj : j < x.graph.vertices.length
    · rw [List.getElem_append_left (by simp [hj])]
      simp [show j + 1 < 1 + x.graph.vertices.length by omega]
    · rw [List.getElem_append_right (by simp; omega)]
      have hlen : ((List.range x.graph.vertices.length).map (nclVertexGens x.graph)).length =
          x.graph.vertices.length := by simp
      have hcases : j = x.graph.vertices.length ∨ j = x.graph.vertices.length + 1 ∨
          j = x.graph.vertices.length + 2 := by omega
      rcases hcases with rfl | rfl | rfl
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
        simp [hlen]
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_left (by omega)]
        simp [hlen]
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega)]
        simp [hlen]

private theorem buildTransferInst_generators_fin (i : Fin (buildTransferInst x).numAgents) :
    (buildTransferInst x).generators[i.val] =
      if i.val = 0 then
        let vStart := if x.initial.getD x.edge false then nclEndOfDir x.graph x.edge true
          else nclEndOfDir x.graph x.edge false
        [[2 * (1 + vStart), 2 * (1 + vStart) + 1], [2 * trN x + x.edge]]
      else if i.val < 1 + x.graph.vertices.length then
        nclVertexGens x.graph (i.val - 1)
      else if i.val = 1 + x.graph.vertices.length then
        []
      else if i.val = 2 + x.graph.vertices.length then
        nclPoliceGens x.graph x.initial.length (x.graph.vertices.length + 2)
      else
        nclPoliceGens x.graph x.initial.length (x.graph.vertices.length + 3) :=
  buildTransferInst_generators_getElem x i.val i.isLt

/-- Structural validity of `buildTransferInst x` whenever `x` is a valid NCL edge instance. -/
private theorem buildTransferInst_wellFormed
    (hv : x.graph.Valid) (he : x.edge < x.graph.edgeCount)
    (hlen : x.initial.length = x.graph.edgeCount) :
    (buildTransferInst x).WellFormed := by
  refine ⟨by rw [buildTransferInst_numAgents, buildTransferInst_unhappy]; simp [trN], ?_, ?_⟩
  · intro gens hgens G hG
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hgens
    rw [buildTransferInst_generators_getElem x idx hidx] at hG
    have hM : (buildTransferInst x).numItems = 2 * trN x + x.graph.edgeCount := by
      rw [buildTransferInst_numItems]; simp [trM, hlen]
    by_cases h0 : idx = 0
    · rw [ite_eq_left h0] at hG
      obtain ⟨hltF, _, _, _⟩ := nclEndOfDir_spec hv he false
      obtain ⟨hltT, _, _, _⟩ := nclEndOfDir_spec hv he true
      have hvLt : (if x.initial.getD x.edge false then nclEndOfDir x.graph x.edge true
          else nclEndOfDir x.graph x.edge false) < x.graph.vertices.length := by
        split_ifs <;> assumption
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hG
      rcases hG with rfl | rfl
      · refine ⟨by simp, fun g hg => ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl <;> (rw [hM]; unfold trN; omega)
      · refine ⟨by simp, fun g hg => ?_⟩
        simp only [List.mem_singleton] at hg; subst hg; rw [hM]; omega
    · rw [ite_eq_right h0] at hG
      by_cases h1 : idx < 1 + x.graph.vertices.length
      · rw [ite_eq_left h1] at hG
        rw [nclVertexGens_eq] at hG
        rw [List.mem_append] at hG
        rcases hG with hG | hG
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hG
          rcases hG with rfl | rfl <;>
            refine ⟨by simp, fun g hg => by
              simp only [List.mem_singleton] at hg; subst hg; rw [hM]; unfold trN; omega⟩
        · obtain ⟨m, _, hGm⟩ := List.mem_flatMap.1 hG
          dsimp only at hGm
          split_ifs at hGm with hle
          · simp only [List.mem_singleton] at hGm; subst hGm
            have hvlt : idx - 1 < x.graph.vertices.length := by omega
            refine ⟨by simp, fun g hg => ?_⟩
            simp only [List.mem_append, List.mem_singleton] at hg
            have hportLt : ∀ (k : ℕ) (sel : Bool),
                g ∈ portSelItem x.graph (2 * (x.graph.vertices.length + 4)) sel
                  ((x.graph.vertices.getD (idx - 1) ⟨[], 0⟩).ports.getD k ⟨⟨0, false⟩, 0⟩) →
                g < (buildTransferInst x).numItems := by
              intro k sel hgk
              rw [portSelItem_eq] at hgk
              split_ifs at hgk with hsel
              · simp only [List.mem_singleton] at hgk; subst hgk
                rw [List.getD_eq_getElem _ _ hvlt]
                have hpe : ((x.graph.vertices[idx - 1].ports.getD k ⟨⟨0, false⟩, 0⟩).port.edge) <
                    x.graph.edgeCount := by
                  by_cases hk : k < x.graph.vertices[idx - 1].ports.length
                  · rw [List.getD_eq_getElem _ _ hk]
                    exact hv.1 _ (List.getElem_mem hvlt) _ (List.getElem_mem hk)
                  · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hk)]; dsimp; omega
                rw [hM]; unfold trN; omega
              · simp at hgk
            rcases hg with ((rfl | h) | h) | h
            · rw [hM]; unfold trN; omega
            · exact hportLt 0 m.1 h
            · exact hportLt 1 m.2.1 h
            · exact hportLt 2 m.2.2 h
          · simp at hGm
      · rw [ite_eq_right h1] at hG
        by_cases h2 : idx = 1 + x.graph.vertices.length
        · rw [ite_eq_left h2] at hG; simp at hG
        · rw [ite_eq_right h2] at hG
          have hPolOk : ∀ p, G ∈ nclPoliceGens x.graph x.initial.length p →
              G ≠ [] ∧ ∀ g ∈ G, g < (buildTransferInst x).numItems := by
            intro p hGp
            rw [nclPoliceGens_eq] at hGp
            obtain ⟨u, hu, hGu⟩ := List.mem_flatMap.1 hGp
            have huLt : u < trN x := List.mem_range.1 hu
            split_ifs at hGu with hup
            · simp at hGu
            · obtain ⟨gIdx, hgIdx, hGg⟩ := List.mem_flatMap.1 hGu
              have hgLt : gIdx < (buildTransferInst x).numItems := by
                rw [buildTransferInst_numItems]; exact List.mem_range.1 hgIdx
              split_ifs at hGg with hall
              · simp at hGg
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at hGg
                rcases hGg with rfl | rfl | rfl <;>
                  refine ⟨by simp, fun g hg => ?_⟩ <;>
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg <;>
                  rcases hg with rfl | rfl <;> (try exact hgLt) <;> (rw [hM]; omega)
          split_ifs at hG
          · exact hPolOk _ hG
          · exact hPolOk _ hG
  · refine ⟨rfl, fun a ha => ?_⟩
    rw [buildTransferInst_numAgents]
    rw [buildTransferInst_initial] at ha
    simp only [List.mem_append, List.mem_flatMap, List.mem_range,
      List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at ha
    rcases ha with ⟨u, hu, rfl | rfl⟩ | ⟨e, he', rfl⟩
    · exact hu
    · exact hu
    · have heLt : e < x.graph.edgeCount := by omega
      obtain ⟨hltF, _, _, _⟩ := nclEndOfDir_spec hv heLt false
      obtain ⟨hltT, _, _, _⟩ := nclEndOfDir_spec hv heLt true
      unfold trN; split_ifs <;> omega

/-- Clean-allocation invariant for `buildTransferInst x`: complete allocation in which every
agent `u` holds both of its tag items `{2u, 2u+1}`, and every edge item `2N + e` is held by one
of the two endpoint vertex agents `1 + nclEndOfDir g e false` or `1 + nclEndOfDir g e true`. -/
private def IsCleanTransferAlloc
    (A : BundleAllocation (buildTransferInst x).numAgents (buildTransferInst x).numItems) : Prop :=
  A.IsComplete ∧
  (∀ (u : Fin (buildTransferInst x).numAgents),
    (∃ h0 : 2 * u.val < (buildTransferInst x).numItems, ⟨2 * u.val, h0⟩ ∈ A.bundle u) ∧
    (∃ h1 : 2 * u.val + 1 < (buildTransferInst x).numItems,
      ⟨2 * u.val + 1, h1⟩ ∈ A.bundle u)) ∧
  (∀ (e : Fin x.graph.edgeCount)
      (heM : 2 * trN x + e.val < (buildTransferInst x).numItems),
    ∃ d : Bool, ∃ hu : 1 + nclEndOfDir x.graph e.val d < (buildTransferInst x).numAgents,
      ⟨2 * trN x + e.val, heM⟩ ∈ A.bundle ⟨1 + nclEndOfDir x.graph e.val d, hu⟩)

/-- Canonical ownership list for an NCL configuration `s` in `buildTransferInst x`. -/
private def ownerOfConfig (s : Fin x.graph.edgeCount → Bool) : List ℕ :=
  ((List.range (trN x)).flatMap fun a => [a, a]) ++
    (List.range x.graph.edgeCount).map fun e =>
      1 + if h : e < x.graph.edgeCount then
        (if s ⟨e, h⟩ then nclEndOfDir x.graph e true else nclEndOfDir x.graph e false)
      else 0

private theorem ownerOfConfig_initial (hlen : x.initial.length = x.graph.edgeCount) :
    ownerOfConfig x (x.graph.config x.initial) = (buildTransferInst x).initial := by
  rw [buildTransferInst_initial]
  simp only [ownerOfConfig, trN, hlen]
  congr 1
  refine List.map_congr_left fun e he => ?_
  have heLt : e < x.graph.edgeCount := List.mem_range.1 he
  simp [heLt, AndOrGraph.config]

private theorem ownerOfConfig_valid (hv : x.graph.Valid)
    (hlen : x.initial.length = x.graph.edgeCount) (s : Fin x.graph.edgeCount → Bool) :
    (buildTransferInst x).ValidOwner (ownerOfConfig x s) := by
  refine ⟨?_, ?_⟩
  · have htag : ((List.range (trN x)).flatMap fun a => [a, a]).length = 2 * trN x := by
      rw [List.length_flatMap]; simp [List.map_const', List.sum_replicate, Nat.mul_comm]
    rw [buildTransferInst_numItems, ownerOfConfig, List.length_append, htag, List.length_map,
      List.length_range, trM, hlen]
  · intro a ha
    rw [buildTransferInst_numAgents]
    simp only [ownerOfConfig, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons,
      List.not_mem_nil, or_false, List.mem_map] at ha
    rcases ha with ⟨u, hu, rfl | rfl⟩ | ⟨e, he, rfl⟩
    · exact hu
    · exact hu
    · obtain ⟨hltF, _, _, _⟩ := nclEndOfDir_spec hv he false
      obtain ⟨hltT, _, _, _⟩ := nclEndOfDir_spec hv he true
      simp only [he, ↓reduceDIte]
      unfold trN; split_ifs <;> omega

/-- Allocation associated to an NCL configuration `s`. -/
private def allocOfConfig (hv : x.graph.Valid) (hlen : x.initial.length = x.graph.edgeCount)
    (s : Fin x.graph.edgeCount → Bool) :
    BundleAllocation (buildTransferInst x).numAgents (buildTransferInst x).numItems :=
  (buildTransferInst x).ownerToAlloc (ownerOfConfig x s) (ownerOfConfig_valid x hv hlen s)

private theorem allocOfConfig_clean (hv : x.graph.Valid)
    (hlen : x.initial.length = x.graph.edgeCount) (s : Fin x.graph.edgeCount → Bool) :
    IsCleanTransferAlloc x (allocOfConfig x hv hlen s) := by
  have hN := buildTransferInst_numAgents x
  have hM := buildTransferInst_numItems x
  have htagLen : ((List.range (trN x)).flatMap fun a => [a, a]).length = 2 * trN x := by
    rw [List.length_flatMap]; simp [List.map_const', List.sum_replicate, Nat.mul_comm]
  refine ⟨(buildTransferInst x).ownerToAlloc_isComplete _ _, fun u => ?_, fun e heM => ?_⟩
  · have huLt : u.val < trN x := hN ▸ u.isLt
    have h0 : 2 * u.val < (buildTransferInst x).numItems := by rw [hM]; unfold trM; omega
    have h1 : 2 * u.val + 1 < (buildTransferInst x).numItems := by rw [hM]; unfold trM; omega
    refine ⟨⟨h0, ?_⟩, ⟨h1, ?_⟩⟩
    · unfold allocOfConfig
      rw [MonotoneBinaryInstance.mem_ownerToAlloc_iff]
      simp only [ownerOfConfig]
      rw [List.getElem_append_left (by omega), initTags_getElem (trN x) (2 * u.val) (by omega)]
      omega
    · unfold allocOfConfig
      rw [MonotoneBinaryInstance.mem_ownerToAlloc_iff]
      simp only [ownerOfConfig]
      rw [List.getElem_append_left (by omega), initTags_getElem (trN x) (2 * u.val + 1) (by omega)]
      omega
  · obtain ⟨hltF, _, _, _⟩ := nclEndOfDir_spec hv e.isLt false
    obtain ⟨hltT, _, _, _⟩ := nclEndOfDir_spec hv e.isLt true
    refine ⟨s e, by rw [hN]; unfold trN; cases s e <;> omega, ?_⟩
    unfold allocOfConfig
    rw [MonotoneBinaryInstance.mem_ownerToAlloc_iff]
    simp only [ownerOfConfig]
    rw [List.getElem_append_right (by omega)]
    simp only [htagLen, Nat.add_sub_cancel_left, List.getElem_map, List.getElem_range, e.isLt,
      ↓reduceDIte]
    cases s e <;> rfl

/-- Extract the NCL configuration encoded by a clean allocation `A` (assigning `true` to
self-loops, whose direction does not affect vertex inflows). -/
private def cleanConfig (hv : x.graph.Valid) (hlen : x.initial.length = x.graph.edgeCount)
    (A : BundleAllocation (buildTransferInst x).numAgents (buildTransferInst x).numItems) :
    Fin x.graph.edgeCount → Bool := fun e =>
  let hM : 2 * trN x + e.val < (buildTransferInst x).numItems := by
    rw [buildTransferInst_numItems]; unfold trM; omega
  let hT : 1 + nclEndOfDir x.graph e.val true < (buildTransferInst x).numAgents := by
    obtain ⟨hlt, _, _, _⟩ := nclEndOfDir_spec hv e.isLt true
    rw [buildTransferInst_numAgents]; unfold trN; omega
  decide (⟨2 * trN x + e.val, hM⟩ ∈ A.bundle ⟨1 + nclEndOfDir x.graph e.val true, hT⟩)

private theorem clean_mem_edge_iff {hv : x.graph.Valid}
    {hlen : x.initial.length = x.graph.edgeCount}
    {A : BundleAllocation (buildTransferInst x).numAgents (buildTransferInst x).numItems}
    (hClean : IsCleanTransferAlloc x A) (e : Fin x.graph.edgeCount)
    (hNL : nclIsLoop x.graph e.val = false) (d : Bool)
    (heM : 2 * trN x + e.val < (buildTransferInst x).numItems)
    (hu : 1 + nclEndOfDir x.graph e.val d < (buildTransferInst x).numAgents) :
    ⟨2 * trN x + e.val, heM⟩ ∈ A.bundle ⟨1 + nclEndOfDir x.graph e.val d, hu⟩ ↔
      cleanConfig x hv hlen A e = d := by
  have hneEnd : nclEndOfDir x.graph e.val false ≠ nclEndOfDir x.graph e.val true := by
    intro hEq; simp [nclIsLoop_eq, hEq] at hNL
  obtain ⟨d', hu', hmem'⟩ := hClean.2.2 e heM
  cases d
  · simp only [cleanConfig, decide_eq_false_iff_not]
    constructor
    · intro hF hT
      have hEq : 1 + nclEndOfDir x.graph e.val false = 1 + nclEndOfDir x.graph e.val true :=
        congrArg Fin.val (A.eq_of_mem_bundle hF hT)
      exact hneEnd (by omega)
    · intro hNotT
      cases d'
      · exact hmem'
      · exact absurd hmem' hNotT
  · simp only [cleanConfig, decide_eq_true_iff]

/-- Every item in a clean bundle `A.bundle u` satisfies `nclIsAllowed`. -/
private theorem clean_mem_isAllowed
    {hlen : x.initial.length = x.graph.edgeCount}
    {A : BundleAllocation (buildTransferInst x).numAgents (buildTransferInst x).numItems}
    (hClean : IsCleanTransferAlloc x A) (u : Fin (buildTransferInst x).numAgents)
    {g : Fin (buildTransferInst x).numItems} (hg : g ∈ A.bundle u) :
    nclIsAllowed x.graph x.initial.length u.val g.val = true := by
  have hN := buildTransferInst_numAgents x
  have hM := buildTransferInst_numItems x
  by_cases hlt : g.val < 2 * trN x
  · let w : Fin (buildTransferInst x).numAgents := ⟨g.val / 2, by rw [hN]; omega⟩
    have hmemW : g ∈ A.bundle w := by
      have hdiv := Nat.div_add_mod g.val 2
      have hmod : g.val % 2 = 0 ∨ g.val % 2 = 1 := by omega
      rcases hmod with h0 | h1
      · obtain ⟨⟨hu0, hmu0⟩, _⟩ := hClean.2.1 w
        have hgEq : g = ⟨2 * w.val, hu0⟩ := Fin.ext (by dsimp [w]; omega)
        exact hgEq ▸ hmu0
      · obtain ⟨_, ⟨hu1, hmu1⟩⟩ := hClean.2.1 w
        have hgEq : g = ⟨2 * w.val + 1, hu1⟩ := Fin.ext (by dsimp [w]; omega)
        exact hgEq ▸ hmu1
    have huw : u = w := A.eq_of_mem_bundle hg hmemW
    have hval : g.val = 2 * u.val ∨ g.val = 2 * u.val + 1 := by
      have := congrArg Fin.val huw; dsimp only [w] at this; omega
    rw [nclIsAllowed_eq]
    rcases hval with h | h <;> simp [h]
  · have hge : 2 * trN x ≤ g.val := by omega
    have hgLtM : g.val < trM x := lt_of_lt_of_eq g.isLt hM
    have heLt : g.val - 2 * trN x < x.graph.edgeCount := by unfold trM at hgLtM; omega
    let ef : Fin x.graph.edgeCount := ⟨g.val - 2 * trN x, heLt⟩
    have heM : 2 * trN x + ef.val < (buildTransferInst x).numItems := by
      have := g.isLt; dsimp only [ef]; omega
    obtain ⟨d, hu', hmem'⟩ := hClean.2.2 ef heM
    have hgEq : g = ⟨2 * trN x + ef.val, heM⟩ := Fin.ext (by dsimp only [ef]; omega)
    have huEq : u = ⟨1 + nclEndOfDir x.graph ef.val d, hu'⟩ :=
      A.eq_of_mem_bundle (hgEq ▸ hg) hmem'
    have huVal : u.val = 1 + nclEndOfDir x.graph (g.val - 2 * trN x) d := congrArg Fin.val huEq
    rw [nclIsAllowed_eq]
    have hgM : g.val < 2 * (x.graph.vertices.length + 4) + x.initial.length := by
      unfold trM trN at hgLtM; exact hgLtM
    cases d <;> simp only [trN] at hge huVal ⊢ <;> simp [hge, hgM, huVal]

private theorem val_eq_one_iff (I : MonotoneBinaryInstance) (i : Fin I.numAgents)
    (S : Finset (Fin I.numItems)) :
    I.valuation.val i S = 1 ↔
      ∃ G ∈ I.generators[i.val], G ≠ [] ∧ ∀ g ∈ G, ∃ h : g < I.numItems, ⟨g, h⟩ ∈ S :=
  I.val_eq_one_iff i S

private theorem val_eq_zero_iff (I : MonotoneBinaryInstance) (i : Fin I.numAgents)
    (S : Finset (Fin I.numItems)) :
    I.valuation.val i S = 0 ↔
      ¬ ∃ G ∈ I.generators[i.val], G ≠ [] ∧ ∀ g ∈ G, ∃ h : g < I.numItems, ⟨g, h⟩ ∈ S := by
  rw [← I.val_eq_one_iff i S]
  rcases I.valuation_zero_or_one i S with h0 | h1
  · simp [h0]
  · simp [h1]

/-- In a clean allocation, police agents `P1 = nv + 2` and `P2 = nv + 3` are always EF1-happy. -/
private theorem clean_police_ef1Happy
    {hlen : x.initial.length = x.graph.edgeCount}
    {A : BundleAllocation (buildTransferInst x).numAgents (buildTransferInst x).numItems}
    (hClean : IsCleanTransferAlloc x A) (p : Fin (buildTransferInst x).numAgents)
    (hp : p.val = x.graph.vertices.length + 2 ∨ p.val = x.graph.vertices.length + 3) :
    IsEF1Happy (buildTransferInst x).valuation A p := by
  intro j ⟨_, hlt⟩
  obtain ⟨⟨h0, hm0⟩, _⟩ := hClean.2.1 j
  have h1 := hlt ⟨2 * j.val, h0⟩ hm0
  have hval0 : (buildTransferInst x).valuation.val p (A.bundle j \ {⟨2 * j.val, h0⟩}) = 0 := by
    rw [val_eq_zero_iff]
    rintro ⟨G, hG, _, hsub⟩
    rw [buildTransferInst_generators_fin x p] at hG
    have hpGen : G ∈ nclPoliceGens x.graph x.initial.length p.val := by
      rcases hp with hp2 | hp3
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_left (by omega)] at hG
        rwa [hp2]
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega)] at hG
        rwa [hp3]
    rw [nclPoliceGens_eq] at hpGen
    obtain ⟨u, hu, hGu⟩ := List.mem_flatMap.1 hpGen
    have huLt : u < (buildTransferInst x).numAgents := by
      rw [buildTransferInst_numAgents]; exact List.mem_range.1 hu
    split_ifs at hGu with hup
    · simp at hGu
    · obtain ⟨gIdx, _, hGg⟩ := List.mem_flatMap.1 hGu
      split_ifs at hGg with hall
      · simp at hGg
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hGg
        have hEqJ_of_tag : ∀ {t : ℕ}, (t = 2 * u ∨ t = 2 * u + 1) → t ∈ G → u = j.val := by
          intro t ht htG
          obtain ⟨htLt, htMem⟩ := hsub t htG
          have htInJ : ⟨t, htLt⟩ ∈ A.bundle j := (Finset.mem_sdiff.1 htMem).1
          obtain ⟨⟨hu0, hmu0⟩, ⟨hu1, hmu1⟩⟩ := hClean.2.1 ⟨u, huLt⟩
          rcases ht with rfl | rfl
          · exact congrArg Fin.val (A.eq_of_mem_bundle hmu0 htInJ)
          · exact congrArg Fin.val (A.eq_of_mem_bundle hmu1 htInJ)
        rcases hGg with rfl | rfl | rfl
        · have huj := hEqJ_of_tag (Or.inl rfl) (by simp)
          obtain ⟨_, hm⟩ := hsub (2 * u) (by simp)
          exact (Finset.mem_sdiff.1 hm).2 (Finset.mem_singleton.2 (Fin.ext (by simp [huj])))
        · have huj := hEqJ_of_tag (Or.inl rfl) (by simp)
          obtain ⟨_, hm⟩ := hsub (2 * u) (by simp)
          exact (Finset.mem_sdiff.1 hm).2 (Finset.mem_singleton.2 (Fin.ext (by simp [huj])))
        · have huj := hEqJ_of_tag (Or.inr rfl) (by simp)
          obtain ⟨hgLt, hm⟩ := hsub gIdx (by simp)
          have hAll := clean_mem_isAllowed x (hlen := hlen) hClean j (Finset.mem_sdiff.1 hm).1
          exact hall (huj ▸ hAll)
  have hge0 : 0 ≤ (buildTransferInst x).valuation.val p (A.bundle p) := by
    rcases (buildTransferInst x).valuation_zero_or_one p (A.bundle p) with h | h <;> omega
  omega

/-- In a clean allocation, `val (1 + v) (A.bundle (1 + v)) = 1 ↔ minInflow ≤ inflow`. -/
private theorem clean_val_vertex_iff {hv : x.graph.Valid}
    {hlen : x.initial.length = x.graph.edgeCount}
    {A : BundleAllocation (buildTransferInst x).numAgents (buildTransferInst x).numItems}
    (hClean : IsCleanTransferAlloc x A) (v : Fin x.graph.vertices.length)
    (hvA : 1 + v.val < (buildTransferInst x).numAgents) :
    (buildTransferInst x).valuation.val ⟨1 + v.val, hvA⟩ (A.bundle ⟨1 + v.val, hvA⟩) = 1 ↔
      (x.graph.graph v).minInflow ≤ (x.graph.graph v).inflow (cleanConfig x hv hlen A) := by
  let s := cleanConfig x hv hlen A
  let aV : Fin (buildTransferInst x).numAgents := ⟨1 + v.val, hvA⟩
  let lockA : Fin (buildTransferInst x).numAgents :=
    ⟨x.graph.vertices.length + 1, by rw [buildTransferInst_numAgents]; unfold trN; omega⟩
  have hneLock : aV ≠ lockA := fun h => by
    have := congrArg Fin.val h; simp only [aV, lockA] at this; omega
  have hdecomp := ncl_inflow_eq_decomp hv v s
  dsimp only at hdecomp
  let vRec := x.graph.vertices[v.val]
  let dummy : WeightedPort ℕ := ⟨⟨0, false⟩, 0⟩
  let p0 := vRec.ports.getD 0 dummy
  let p1 := vRec.ports.getD 1 dummy
  let p2 := vRec.ports.getD 2 dummy
  let sel (p : WeightedPort ℕ) : Bool :=
    if h : p.port.edge < x.graph.edgeCount then decide (s ⟨p.port.edge, h⟩ = p.port.dir) else false
  have hMinEq : (x.graph.graph v).minInflow = vRec.minInflow := by
    have hMap : x.graph.vertices[v.val] = (x.graph.graph v).map Fin.val := by
      have := congrFun (AndOrGraph.graph_map_val x.graph hv.1) v
      simpa [ConstraintGraph.map] using this.symm
    change (x.graph.graph v).minInflow = x.graph.vertices[v.val].minInflow
    rw [hMap]; rfl
  have hPortBridge : ∀ (k : ℕ), k < 3 →
      nclIsLoop x.graph (vRec.ports.getD k dummy).port.edge = false →
      ∃ (heM : 2 * trN x + (vRec.ports.getD k dummy).port.edge < (buildTransferInst x).numItems),
        (⟨2 * trN x + (vRec.ports.getD k dummy).port.edge, heM⟩ ∈ A.bundle aV ↔
          sel (vRec.ports.getD k dummy) = true) := by
    intro k hk hNL
    let p := vRec.ports.getD k dummy
    have hLen3 : vRec.ports.length = 3 := by
      have hMap : x.graph.vertices[v.val] = (x.graph.graph v).map Fin.val := by
        have := congrFun (AndOrGraph.graph_map_val x.graph hv.1) v
        simpa [ConstraintGraph.map] using this.symm
      change x.graph.vertices[v.val].ports.length = 3
      rw [hMap, Vertex.map]; simp [(hv.2.1 v).shape.1]
    have hpMem : p ∈ x.graph.vertices[v.val].ports := by
      dsimp only [p, vRec]
      have hk' : k < x.graph.vertices[v.val].ports.length := by
        change k < vRec.ports.length; omega
      rw [List.getD_eq_getElem _ _ hk']; exact List.getElem_mem hk'
    have hpLt : p.port.edge < x.graph.edgeCount := hv.1 _ (List.getElem_mem v.isLt) p hpMem
    have heM : 2 * trN x + p.port.edge < (buildTransferInst x).numItems := by
      rw [buildTransferInst_numItems]; unfold trM; omega
    obtain ⟨_, _, _, huniq⟩ := nclEndOfDir_spec hv hpLt p.port.dir
    have hvEnd : nclEndOfDir x.graph p.port.edge p.port.dir = v.val :=
      (huniq v p.weight hpMem).1.symm
    have hEqA : (⟨1 + nclEndOfDir x.graph p.port.edge p.port.dir, by
        rw [hvEnd]; exact hvA⟩ : Fin (buildTransferInst x).numAgents) = aV :=
      Fin.ext (by simp [aV, hvEnd])
    refine ⟨heM, ?_⟩
    change ⟨2 * trN x + p.port.edge, heM⟩ ∈ A.bundle aV ↔ sel p = true
    rw [← hEqA, clean_mem_edge_iff x (hv := hv) (hlen := hlen) hClean ⟨p.port.edge, hpLt⟩
      hNL p.port.dir heM (by rw [hvEnd]; exact hvA)]
    dsimp only [sel, s]
    rw [dite_eq_left hpLt]
    simp
  rw [val_eq_one_iff, buildTransferInst_generators_fin x ⟨1 + v.val, hvA⟩]
  simp only [show 1 + v.val ≠ 0 by omega, show 1 + v.val < 1 + x.graph.vertices.length by omega,
    ↓reduceIte, Nat.add_sub_cancel_left]
  rw [nclVertexGens_eq]
  have hvRecEq : x.graph.vertices.getD v.val ⟨[], 0⟩ = vRec :=
    List.getD_eq_getElem _ _ v.isLt
  rw [hvRecEq]
  constructor
  · rintro ⟨G, hG, _, hsub⟩
    rw [List.mem_append] at hG
    rcases hG with hLock | hMask
    · exfalso
      obtain ⟨⟨hl0, hml0⟩, ⟨hl1, hml1⟩⟩ := hClean.2.1 lockA
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hLock
      rcases hLock with rfl | rfl
      · obtain ⟨_, hm⟩ := hsub (2 * (x.graph.vertices.length + 1)) (by simp)
        exact hneLock (A.eq_of_mem_bundle hm hml0)
      · obtain ⟨_, hm⟩ := hsub (2 * (x.graph.vertices.length + 1) + 1) (by simp)
        exact hneLock (A.eq_of_mem_bundle hm hml1)
    · obtain ⟨m, _, hGm⟩ := List.mem_flatMap.1 hMask
      dsimp only at hGm
      split_ifs at hGm with hle
      · simp only [List.mem_singleton] at hGm; subst hGm
        have hSelLe : ∀ (k : ℕ) (hk : k < 3) (b : Bool),
            (∀ g ∈ portSelItem x.graph (2 * trN x) b (vRec.ports.getD k dummy),
              ∃ h : g < (buildTransferInst x).numItems, ⟨g, h⟩ ∈ A.bundle aV) →
            portSelWeight x.graph b (vRec.ports.getD k dummy) ≤
              portSelWeight x.graph (sel (vRec.ports.getD k dummy)) (vRec.ports.getD k dummy) := by
          intro k hk b hmem
          let pk := vRec.ports.getD k dummy
          change portSelWeight x.graph b pk ≤ portSelWeight x.graph (sel pk) pk
          rw [portSelWeight_eq, portSelWeight_eq]
          by_cases hcond : b = true ∧ nclIsLoop x.graph pk.port.edge = false
          · obtain ⟨rfl, hNL⟩ := hcond
            obtain ⟨heM, hiff⟩ := hPortBridge k hk hNL
            have hIn : 2 * trN x + pk.port.edge ∈ portSelItem x.graph (2 * trN x) true pk := by
              rw [portSelItem_eq, hNL]; simp
            obtain ⟨_, hm⟩ := hmem _ hIn
            have hselT : sel pk = true := hiff.1 hm
            rw [hselT, hNL]
          · have hbf : (b && !nclIsLoop x.graph pk.port.edge) = false := by
              cases hb : b <;> cases hl : nclIsLoop x.graph pk.port.edge <;> simp_all
            rw [hbf]; simp
        have h0 := hSelLe 0 (by omega) m.1 fun g hg => hsub g (by simp [trN] at hg ⊢; tauto)
        have h1 := hSelLe 1 (by omega) m.2.1 fun g hg => hsub g (by simp [trN] at hg ⊢; tauto)
        have h2 := hSelLe 2 (by omega) m.2.2 fun g hg => hsub g (by simp [trN] at hg ⊢; tauto)
        rw [hMinEq, hdecomp]
        change vRec.minInflow ≤ portLoopWeight x.graph p0 + portLoopWeight x.graph p1 +
          portLoopWeight x.graph p2 + portSelWeight x.graph (sel p0) p0 +
          portSelWeight x.graph (sel p1) p1 + portSelWeight x.graph (sel p2) p2
        change vRec.minInflow ≤ portLoopWeight x.graph p0 + portLoopWeight x.graph p1 +
          portLoopWeight x.graph p2 + portSelWeight x.graph m.1 p0 +
          portSelWeight x.graph m.2.1 p1 + portSelWeight x.graph m.2.2 p2 at hle
        change portSelWeight x.graph m.1 p0 ≤ portSelWeight x.graph (sel p0) p0 at h0
        change portSelWeight x.graph m.2.1 p1 ≤ portSelWeight x.graph (sel p1) p1 at h1
        change portSelWeight x.graph m.2.2 p2 ≤ portSelWeight x.graph (sel p2) p2 at h2
        omega
      · simp at hGm
  · intro hSat
    rw [hMinEq, hdecomp] at hSat
    let m : Bool × Bool × Bool := (sel p0, sel p1, sel p2)
    have hmMem : m ∈ masks3 := by
      cases hs0 : sel p0 <;> cases hs1 : sel p1 <;> cases hs2 : sel p2 <;>
        simp [m, masks3_eq, hs0, hs1, hs2]
    refine ⟨[2 * (1 + v.val)] ++
      portSelItem x.graph (2 * trN x) m.1 p0 ++
      portSelItem x.graph (2 * trN x) m.2.1 p1 ++
      portSelItem x.graph (2 * trN x) m.2.2 p2, ?_, by simp, ?_⟩
    · rw [List.mem_append]; right
      refine List.mem_flatMap.2 ⟨m, hmMem, ?_⟩
      dsimp only [m, trN]
      rw [ite_eq_left hSat]
      exact List.mem_singleton_self _
    · intro g hg
      have hportOk (k : ℕ) (hk : k < 3)
          (hgk : g ∈ portSelItem x.graph (2 * trN x) (sel (vRec.ports.getD k dummy))
            (vRec.ports.getD k dummy)) :
          ∃ h : g < (buildTransferInst x).numItems, ⟨g, h⟩ ∈ A.bundle aV := by
        rw [portSelItem_eq] at hgk
        split_ifs at hgk with hc
        · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
          simp only [List.mem_singleton] at hgk; subst hgk
          obtain ⟨heM, hiff⟩ := hPortBridge k hk hc.2
          exact ⟨heM, hiff.2 hc.1⟩
        · simp at hgk
      simp only [List.mem_append, List.mem_singleton] at hg
      rcases hg with ((rfl | h) | h) | h
      · exact (hClean.2.1 aV).1
      · exact hportOk 0 (by omega) h
      · exact hportOk 1 (by omega) h
      · exact hportOk 2 (by omega) h

/-- In a clean allocation, `IsEF1Happy` for vertex agent `1 + v` is equivalent to satisfaction of
vertex `v` in `cleanConfig`. -/
private theorem clean_vertex_ef1Happy_iff {hv : x.graph.Valid}
    {hlen : x.initial.length = x.graph.edgeCount}
    {A : BundleAllocation (buildTransferInst x).numAgents (buildTransferInst x).numItems}
    (hClean : IsCleanTransferAlloc x A) (v : Fin x.graph.vertices.length)
    (hvA : 1 + v.val < (buildTransferInst x).numAgents) :
    IsEF1Happy (buildTransferInst x).valuation A ⟨1 + v.val, hvA⟩ ↔
      (x.graph.graph v).minInflow ≤ (x.graph.graph v).inflow (cleanConfig x hv hlen A) := by
  let aV : Fin (buildTransferInst x).numAgents := ⟨1 + v.val, hvA⟩
  let lockA : Fin (buildTransferInst x).numAgents :=
    ⟨x.graph.vertices.length + 1, by rw [buildTransferInst_numAgents]; unfold trN; omega⟩
  rw [← clean_val_vertex_iff x hClean v hvA]
  constructor
  · intro hHappy
    by_contra hne1
    have hval0 : (buildTransferInst x).valuation.val aV (A.bundle aV) = 0 := by
      rcases (buildTransferInst x).valuation_zero_or_one aV (A.bundle aV) with h | h
      · exact h
      · exact absurd h hne1
    obtain ⟨⟨hl0, hml0⟩, ⟨hl1, hml1⟩⟩ := hClean.2.1 lockA
    apply hHappy lockA
    refine ⟨⟨⟨2 * lockA.val, hl0⟩, hml0⟩, fun g _ => ?_⟩
    rw [hval0]
    have hval1 : (buildTransferInst x).valuation.val ⟨1 + v.val, hvA⟩
        (A.bundle lockA \ {g}) = 1 := by
      rw [val_eq_one_iff, buildTransferInst_generators_fin x ⟨1 + v.val, hvA⟩]
      simp only [show 1 + v.val ≠ 0 by omega,
        show 1 + v.val < 1 + x.graph.vertices.length by omega, ↓reduceIte,
        Nat.add_sub_cancel_left]
      by_cases hg0 : g = ⟨2 * lockA.val, hl0⟩
      · refine ⟨[2 * lockA.val + 1], by simp [nclVertexGens_eq, lockA], by simp, fun y hy => ?_⟩
        simp only [List.mem_singleton] at hy; subst hy
        refine ⟨hl1, Finset.mem_sdiff.2 ⟨hml1, ?_⟩⟩
        rw [Finset.mem_singleton, hg0, Fin.ext_iff]; dsimp only [lockA]; omega
      · refine ⟨[2 * lockA.val], by simp [nclVertexGens_eq, lockA], by simp, fun y hy => ?_⟩
        simp only [List.mem_singleton] at hy; subst hy
        exact ⟨hl0, Finset.mem_sdiff.2 ⟨hml0, fun h => hg0 (Finset.mem_singleton.1 h).symm⟩⟩
    rw [hval1]; omega
  · intro hval1 j ⟨⟨g, hg⟩, hlt⟩
    have hle := hlt g hg
    rw [hval1] at hle
    rcases (buildTransferInst x).valuation_zero_or_one ⟨1 + v.val, hvA⟩
      (A.bundle j \ {g}) with h | h <;> omega

/-- In a clean allocation, near-EF1 with unhappy agent `0` holds iff `cleanConfig` is legal. -/
private theorem clean_isNearEF1_iff {hv : x.graph.Valid}
    {hlen : x.initial.length = x.graph.edgeCount}
    {A : BundleAllocation (buildTransferInst x).numAgents (buildTransferInst x).numItems}
    (hClean : IsCleanTransferAlloc x A)
    (h0 : 0 < (buildTransferInst x).numAgents) :
    IsNearEF1 (buildTransferInst x).valuation ⟨0, h0⟩ A ↔
      x.graph.graph.Legal (cleanConfig x hv hlen A) := by
  constructor
  · intro hNear v
    have hvA : 1 + v.val < (buildTransferInst x).numAgents := by
      rw [buildTransferInst_numAgents]; unfold trN; omega
    exact (clean_vertex_ef1Happy_iff x hClean v hvA).1
      (hNear ⟨1 + v.val, hvA⟩ (fun h => by have := congrArg Fin.val h; simp at this))
  · intro hLeg i hi0
    have hiLt : i.val < x.graph.vertices.length + 4 :=
      lt_of_lt_of_eq i.isLt (buildTransferInst_numAgents x)
    have hiPos : 0 < i.val := by
      by_contra h
      apply hi0; apply Fin.ext; dsimp only; omega
    by_cases hV : i.val < 1 + x.graph.vertices.length
    · let v : Fin x.graph.vertices.length := ⟨i.val - 1, by omega⟩
      have hiEq : i = ⟨1 + v.val, by
          rw [show 1 + v.val = i.val by dsimp [v]; omega]; exact i.isLt⟩ :=
        Fin.ext (by dsimp [v]; omega)
      rw [hiEq]
      exact (clean_vertex_ef1Happy_iff x hClean v _).2 (hLeg v)
    · by_cases hL : i.val = x.graph.vertices.length + 1
      · intro j ⟨⟨g, hg⟩, hlt⟩
        have h1 := hlt g hg
        have hval0 : (buildTransferInst x).valuation.val i (A.bundle j \ {g}) = 0 := by
          rw [val_eq_zero_iff, buildTransferInst_generators_fin x i]
          rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
          simp
        have hge0 : 0 ≤ (buildTransferInst x).valuation.val i (A.bundle i) := by
          rcases (buildTransferInst x).valuation_zero_or_one i (A.bundle i) with h | h <;> omega
        omega
      · exact clean_police_ef1Happy x (hlen := hlen) hClean i (by omega)

/-- Exact formula for agent `0`'s EF1-envy toward every agent `j` in a clean allocation. -/
private theorem clean_agent0_envy {hv : x.graph.Valid} (he : x.edge < x.graph.edgeCount)
    {hlen : x.initial.length = x.graph.edgeCount} (hNL : nclIsLoop x.graph x.edge = false)
    {A : BundleAllocation (buildTransferInst x).numAgents (buildTransferInst x).numItems}
    (hClean : IsCleanTransferAlloc x A) (h0 : 0 < (buildTransferInst x).numAgents)
    (j : Fin (buildTransferInst x).numAgents) :
    let aStart := 1 + if x.initial.getD x.edge false then nclEndOfDir x.graph x.edge true
      else nclEndOfDir x.graph x.edge false
    ef1EnvyAmount (buildTransferInst x).valuation A ⟨0, h0⟩ j =
      if cleanConfig x hv hlen A ⟨x.edge, he⟩ = x.graph.config x.initial ⟨x.edge, he⟩ ∧
          j.val = aStart then 1 else 0 := by
  dsimp only
  let aStart := 1 + if x.initial.getD x.edge false then nclEndOfDir x.graph x.edge true
    else nclEndOfDir x.graph x.edge false
  have haStartLt : aStart < (buildTransferInst x).numAgents := by
    obtain ⟨hltF, _, _, _⟩ := nclEndOfDir_spec hv he false
    obtain ⟨hltT, _, _, _⟩ := nclEndOfDir_spec hv he true
    rw [buildTransferInst_numAgents]; unfold trN; dsimp only [aStart]; split_ifs <;> omega
  have heM : 2 * trN x + x.edge < (buildTransferInst x).numItems := by
    rw [buildTransferInst_numItems]; unfold trM; omega
  have hgen0 : (buildTransferInst x).generators[0]'(h0) =
      [[2 * aStart, 2 * aStart + 1], [2 * trN x + x.edge]] := by
    rw [buildTransferInst_generators_getElem x 0 h0]; simp [aStart]
  have hval0Self : (buildTransferInst x).valuation.val ⟨0, h0⟩ (A.bundle ⟨0, h0⟩) = 0 := by
    rw [val_eq_zero_iff]; change ¬ ∃ G ∈ (buildTransferInst x).generators[0]'(h0), _; rw [hgen0]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro ⟨G, rfl | rfl, _, hsub⟩
    · obtain ⟨_, hm⟩ := hsub (2 * aStart) (by simp)
      have hEq := congrArg Fin.val (A.eq_of_mem_bundle hm (hClean.2.1 ⟨aStart, haStartLt⟩).1.2)
      dsimp only [aStart] at hEq; omega
    · obtain ⟨_, hm⟩ := hsub (2 * trN x + x.edge) (by simp)
      obtain ⟨d, hu, hme⟩ := hClean.2.2 ⟨x.edge, he⟩ heM
      have hEq := congrArg Fin.val (A.eq_of_mem_bundle hm hme)
      dsimp only at hEq; omega
  have hEdgeInStart :
      ⟨2 * trN x + x.edge, heM⟩ ∈ A.bundle ⟨aStart, haStartLt⟩ ↔
        cleanConfig x hv hlen A ⟨x.edge, he⟩ = x.graph.config x.initial ⟨x.edge, he⟩ := by
    have hcfg : x.graph.config x.initial ⟨x.edge, he⟩ = x.initial.getD x.edge false := rfl
    rw [hcfg]
    by_cases hb : x.initial.getD x.edge false = true
    · rw [hb]
      have haEqVal : aStart = 1 + nclEndOfDir x.graph x.edge true := by
        dsimp only [aStart]; rw [hb]; rfl
      have haEq : (⟨aStart, haStartLt⟩ : Fin (buildTransferInst x).numAgents) =
          ⟨1 + nclEndOfDir x.graph x.edge true, haEqVal ▸ haStartLt⟩ := Fin.ext haEqVal
      rw [haEq]
      exact clean_mem_edge_iff x hClean ⟨x.edge, he⟩ hNL true heM _
    · have hbF : x.initial.getD x.edge false = false := by
        cases h : x.initial.getD x.edge false <;> simp_all
      rw [hbF]
      have haEqVal : aStart = 1 + nclEndOfDir x.graph x.edge false := by
        dsimp only [aStart]; rw [hbF]; rfl
      have haEq : (⟨aStart, haStartLt⟩ : Fin (buildTransferInst x).numAgents) =
          ⟨1 + nclEndOfDir x.graph x.edge false, haEqVal ▸ haStartLt⟩ := Fin.ext haEqVal
      rw [haEq]
      exact clean_mem_edge_iff x hClean ⟨x.edge, he⟩ hNL false heM _
  rw [ef1EnvyAmount_eq, hval0Self, sub_zero]
  obtain ⟨⟨hj0, hmj0⟩, ⟨hj1, hmj1⟩⟩ := hClean.2.1 j
  by_cases hcond : cleanConfig x hv hlen A ⟨x.edge, he⟩ = x.graph.config x.initial ⟨x.edge, he⟩ ∧
      j.val = aStart
  · rw [ite_eq_left hcond]
    obtain ⟨hEqDir, hjStart⟩ := hcond
    have hjEq : j = ⟨aStart, haStartLt⟩ := Fin.ext hjStart
    have hmeJ : ⟨2 * trN x + x.edge, heM⟩ ∈ A.bundle j := hjEq ▸ hEdgeInStart.2 hEqDir
    have hAll1 : ∀ g ∈ A.bundle j,
        (buildTransferInst x).valuation.val ⟨0, h0⟩ (A.bundle j \ {g}) = 1 := by
      intro g _
      rw [val_eq_one_iff]; change ∃ G ∈ (buildTransferInst x).generators[0]'(h0), _; rw [hgen0]
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      by_cases hgE : g = ⟨2 * trN x + x.edge, heM⟩
      · refine ⟨[2 * aStart, 2 * aStart + 1], Or.inl rfl, by simp, fun y hy => ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl
        · refine ⟨by rw [← hjStart]; exact hj0,
            Finset.mem_sdiff.2 ⟨by simpa [hjStart] using hmj0, ?_⟩⟩
          rw [Finset.mem_singleton, hgE, Fin.ext_iff]; dsimp only
          have : aStart < trN x := by rw [← buildTransferInst_numAgents]; exact haStartLt
          omega
        · refine ⟨by rw [← hjStart]; exact hj1,
            Finset.mem_sdiff.2 ⟨by simpa [hjStart] using hmj1, ?_⟩⟩
          rw [Finset.mem_singleton, hgE, Fin.ext_iff]; dsimp only
          have : aStart < trN x := by rw [← buildTransferInst_numAgents]; exact haStartLt
          omega
      · refine ⟨[2 * trN x + x.edge], Or.inr rfl, by simp, fun y hy => ?_⟩
        simp only [List.mem_singleton] at hy; subst hy
        exact ⟨heM, Finset.mem_sdiff.2 ⟨hmeJ, fun h => hgE (Finset.mem_singleton.1 h).symm⟩⟩
    obtain ⟨g, hg, hEqMin⟩ :=
      exists_mem_valMinusBest_eq (v := (buildTransferInst x).valuation.val ⟨0, h0⟩)
        ⟨⟨2 * j.val, hj0⟩, hmj0⟩
    rw [← hEqMin, hAll1 g hg]
  · rw [ite_eq_right hcond]
    have hZero0 (S : Finset (Fin (buildTransferInst x).numItems))
        (h1 : ¬ ∃ h, ⟨2 * aStart, h⟩ ∈ S) (h2 : ¬ ∃ h, ⟨2 * trN x + x.edge, h⟩ ∈ S) :
        (buildTransferInst x).valuation.val ⟨0, h0⟩ S = 0 := by
      rw [val_eq_zero_iff]
      change ¬ ∃ G ∈ (buildTransferInst x).generators[0]'(h0), _
      rw [hgen0]
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro ⟨G, rfl | rfl, _, hsub⟩
      · exact h1 (hsub (2 * aStart) (by simp))
      · exact h2 (hsub (2 * trN x + x.edge) (by simp))
    have hKill : ∃ g ∈ A.bundle j,
        (buildTransferInst x).valuation.val ⟨0, h0⟩ (A.bundle j \ {g}) = 0 := by
      by_cases hjS : j.val = aStart
      · refine ⟨⟨2 * j.val, hj0⟩, hmj0, hZero0 _
          (fun ⟨_, hm⟩ =>
            (Finset.mem_sdiff.1 hm).2 (Finset.mem_singleton.2 (Fin.ext (by simp [hjS]))))
          (fun ⟨_, hm⟩ => hcond ⟨hEdgeInStart.1 ((Fin.ext hjS : j = ⟨aStart, haStartLt⟩) ▸
            (Finset.mem_sdiff.1 hm).1), hjS⟩)⟩
      · have hNoTag : ∀ g, ¬ ∃ h, ⟨2 * aStart, h⟩ ∈ A.bundle j \ {g} := fun _ ⟨_, hm⟩ =>
          hjS (congrArg Fin.val
            (A.eq_of_mem_bundle (Finset.mem_sdiff.1 hm).1 (hClean.2.1 ⟨aStart, haStartLt⟩).1.2))
        by_cases hmE : ⟨2 * trN x + x.edge, heM⟩ ∈ A.bundle j
        · exact ⟨⟨2 * trN x + x.edge, heM⟩, hmE, hZero0 _ (hNoTag _)
            (fun ⟨_, hm⟩ => (Finset.mem_sdiff.1 hm).2 (Finset.mem_singleton.2 rfl))⟩
        · exact ⟨⟨2 * j.val, hj0⟩, hmj0, hZero0 _ (hNoTag _)
            (fun ⟨_, hm⟩ => hmE (Finset.mem_sdiff.1 hm).1)⟩
    obtain ⟨g, hg, hval0⟩ := hKill
    have hle : valMinusBest ((buildTransferInst x).valuation.val ⟨0, h0⟩) (A.bundle j) ≤ 0 := by
      rw [← hval0]; exact valMinusBest_le hg
    have hge : 0 ≤ valMinusBest ((buildTransferInst x).valuation.val ⟨0, h0⟩) (A.bundle j) := by
      obtain ⟨g', _, hEq⟩ :=
        exists_mem_valMinusBest_eq (v := (buildTransferInst x).valuation.val ⟨0, h0⟩)
          ⟨⟨2 * j.val, hj0⟩, hmj0⟩
      rw [← hEq]
      rcases (buildTransferInst x).valuation_zero_or_one ⟨0, h0⟩ (A.bundle j \ {g'}) with h | h <;>
        omega
    omega

/-- Any valid transfer from a clean allocation preserves cleanliness and flips at most one edge
(inducing either equality or a legal NCL `Step` on `cleanConfig`). -/
private theorem validTransfer_preserves_clean {hv : x.graph.Valid}
    {hlen : x.initial.length = x.graph.edgeCount}
    {A B : BundleAllocation (buildTransferInst x).numAgents (buildTransferInst x).numItems}
    (hClean : IsCleanTransferAlloc x A) (h0 : 0 < (buildTransferInst x).numAgents)
    (hStep : IsValidTransfer (buildTransferInst x).valuation ⟨0, h0⟩ A B) :
    IsCleanTransferAlloc x B ∧
      Relation.ReflTransGen x.graph.graph.Step (cleanConfig x hv hlen A)
        (cleanConfig x hv hlen B) := by
  obtain ⟨hNearA, ⟨a, b, g, hg, hab, rfl⟩, hNearB, _⟩ := hStep
  have hAllowedB : nclIsAllowed x.graph x.initial.length b.val g.val = true := by
    by_contra hNotAll
    have hNotAllF : nclIsAllowed x.graph x.initial.length b.val g.val = false := by
      cases h : nclIsAllowed x.graph x.initial.length b.val g.val <;> simp_all
    let p1 : Fin (buildTransferInst x).numAgents :=
      ⟨x.graph.vertices.length + 2, by rw [buildTransferInst_numAgents]; unfold trN; omega⟩
    let p2 : Fin (buildTransferInst x).numAgents :=
      ⟨x.graph.vertices.length + 3, by rw [buildTransferInst_numAgents]; unfold trN; omega⟩
    let p : Fin (buildTransferInst x).numAgents := if b = p1 then p2 else p1
    have hpb : p ≠ b := by
      dsimp only [p]; split_ifs with hb1
      · rw [hb1]; intro h; have := congrArg Fin.val h; simp [p1, p2] at this
      · exact Ne.symm hb1
    have hp0 : p ≠ ⟨0, h0⟩ := by
      dsimp only [p]; split_ifs <;> (intro h; have := congrArg Fin.val h; simp [p1, p2] at this)
    have hpPol : (buildTransferInst x).generators[p.val] =
        nclPoliceGens x.graph x.initial.length p.val := by
      rw [buildTransferInst_generators_fin x p]
      by_cases hb1 : b = p1
      · have hpEq : p.val = x.graph.vertices.length + 3 := by simp [p, hb1, p2]
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega), hpEq]
      · have hpEq : p.val = x.graph.vertices.length + 2 := by simp [p, hb1, p1]
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_left (by omega), hpEq]
    have hBpSub : (A.transferGood a b g hg).bundle p ⊆ A.bundle p := by
      rcases eq_or_ne p a with rfl | hpa
      · rw [BundleAllocation.transferGood_bundle_source _ _ hg hab]; exact Finset.sdiff_subset
      · rw [BundleAllocation.transferGood_bundle_other _ _ hg hpb hpa]
    have hvalP0 : (buildTransferInst x).valuation.val p
        ((A.transferGood a b g hg).bundle p) = 0 := by
      rw [val_eq_zero_iff, hpPol]
      rintro ⟨G, hG, _, hsub⟩
      rw [nclPoliceGens_eq] at hG
      obtain ⟨u, hu, hGu⟩ := List.mem_flatMap.1 hG
      have huLt : u < (buildTransferInst x).numAgents := by
        rw [buildTransferInst_numAgents]; exact List.mem_range.1 hu
      split_ifs at hGu with hup
      · simp at hGu
      · obtain ⟨gIdx, _, hGg⟩ := List.mem_flatMap.1 hGu
        split_ifs at hGg with _
        · simp at hGg
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hGg
          have hcontra : ∀ {t : ℕ}, (t = 2 * u ∨ t = 2 * u + 1) → t ∈ G → False := by
            intro t ht htG
            obtain ⟨htLt, htMem⟩ := hsub t htG
            have htInP : ⟨t, htLt⟩ ∈ A.bundle p := hBpSub htMem
            obtain ⟨⟨hu0, hmu0⟩, ⟨hu1, hmu1⟩⟩ := hClean.2.1 ⟨u, huLt⟩
            rcases ht with rfl | rfl
            · exact hup (congrArg Fin.val (A.eq_of_mem_bundle hmu0 htInP))
            · exact hup (congrArg Fin.val (A.eq_of_mem_bundle hmu1 htInP))
          rcases hGg with rfl | rfl | rfl
          · exact hcontra (Or.inl rfl) (by simp)
          · exact hcontra (Or.inl rfl) (by simp)
          · exact hcontra (Or.inr rfl) (by simp)
    obtain ⟨⟨hb0, hmb0⟩, ⟨hb1, hmb1⟩⟩ := hClean.2.1 b
    have hgNotB : g ∉ A.bundle b := fun hgb => hab (A.eq_of_mem_bundle hg hgb)
    have hgb0 : g ≠ ⟨2 * b.val, hb0⟩ := fun h => hgNotB (h ▸ hmb0)
    have hgb1 : g ≠ ⟨2 * b.val + 1, hb1⟩ := fun h => hgNotB (h ▸ hmb1)
    have hMemB : ∀ {y : Fin (buildTransferInst x).numItems},
        (y = ⟨2 * b.val, hb0⟩ ∨ y = ⟨2 * b.val + 1, hb1⟩ ∨ y = g) →
          y ∈ (A.transferGood a b g hg).bundle b := by
      intro y hy
      rw [BundleAllocation.transferGood_bundle_target]
      rcases hy with rfl | rfl | rfl
      · exact Finset.mem_insert_of_mem hmb0
      · exact Finset.mem_insert_of_mem hmb1
      · exact Finset.mem_insert_self _ _
    have hGenInP : ∀ G ∈ [[2 * b.val, 2 * b.val + 1], [2 * b.val, g.val], [2 * b.val + 1, g.val]],
        G ∈ (buildTransferInst x).generators[p.val] := by
      intro G hG
      rw [hpPol, nclPoliceGens_eq]
      have hbLtN : b.val < x.graph.vertices.length + 4 :=
        lt_of_lt_of_eq b.isLt (buildTransferInst_numAgents x)
      have hgLtM : g.val < 2 * (x.graph.vertices.length + 4) + x.initial.length :=
        lt_of_lt_of_eq g.isLt (buildTransferInst_numItems x)
      refine List.mem_flatMap.2 ⟨b.val, List.mem_range.2 hbLtN, ?_⟩
      rw [ite_eq_right (fun h => hpb (Fin.ext h.symm))]
      refine List.mem_flatMap.2 ⟨g.val, List.mem_range.2 hgLtM, ?_⟩
      simpa [hNotAllF] using hG
    apply hNearB p hp0 b
    refine ⟨⟨g, hMemB (Or.inr (Or.inr rfl))⟩, fun z _ => ?_⟩
    rw [hvalP0]
    have hval1 : (buildTransferInst x).valuation.val p
        ((A.transferGood a b g hg).bundle b \ {z}) = 1 := by
      rw [val_eq_one_iff]
      by_cases hz0 : z = ⟨2 * b.val, hb0⟩
      · refine ⟨[2 * b.val + 1, g.val], hGenInP _ (by simp), by simp, fun y hy => ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl
        · exact ⟨hb1, Finset.mem_sdiff.2 ⟨hMemB (Or.inr (Or.inl rfl)),
            by rw [Finset.mem_singleton, hz0, Fin.ext_iff]; dsimp; omega⟩⟩
        · exact ⟨g.isLt, Finset.mem_sdiff.2 ⟨hMemB (Or.inr (Or.inr rfl)),
            by rw [Finset.mem_singleton, hz0]; exact hgb0⟩⟩
      · by_cases hz1 : z = ⟨2 * b.val + 1, hb1⟩
        · refine ⟨[2 * b.val, g.val], hGenInP _ (by simp), by simp, fun y hy => ?_⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl
          · exact ⟨hb0, Finset.mem_sdiff.2 ⟨hMemB (Or.inl rfl),
              by rw [Finset.mem_singleton, hz1, Fin.ext_iff]; dsimp; omega⟩⟩
          · exact ⟨g.isLt, Finset.mem_sdiff.2 ⟨hMemB (Or.inr (Or.inr rfl)),
              by rw [Finset.mem_singleton, hz1]; exact hgb1⟩⟩
        · refine ⟨[2 * b.val, 2 * b.val + 1], hGenInP _ (by simp), by simp, fun y hy => ?_⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl
          · exact ⟨hb0, Finset.mem_sdiff.2 ⟨hMemB (Or.inl rfl),
              fun h => hz0 (Finset.mem_singleton.1 h).symm⟩⟩
          · exact ⟨hb1, Finset.mem_sdiff.2 ⟨hMemB (Or.inr (Or.inl rfl)),
              fun h => hz1 (Finset.mem_singleton.1 h).symm⟩⟩
    omega
  obtain ⟨⟨hb0, hmb0⟩, ⟨hb1, hmb1⟩⟩ := hClean.2.1 b
  have hgNotB : g ∉ A.bundle b := fun hgb => hab (A.eq_of_mem_bundle hg hgb)
  have hgb0 : g.val ≠ 2 * b.val := fun h => hgNotB ((Fin.ext h : g = ⟨2 * b.val, hb0⟩) ▸ hmb0)
  have hgb1 : g.val ≠ 2 * b.val + 1 :=
    fun h => hgNotB ((Fin.ext h : g = ⟨2 * b.val + 1, hb1⟩) ▸ hmb1)
  rw [nclIsAllowed_eq] at hAllowedB
  simp only [hgb0, hgb1, decide_false, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq,
    Bool.or_eq_true] at hAllowedB
  obtain ⟨⟨hge2N, hltM⟩, hbEnd⟩ := hAllowedB
  have hgeN : 2 * trN x ≤ g.val := hge2N
  have heLt : g.val - 2 * trN x < x.graph.edgeCount := by unfold trN at hgeN ⊢; omega
  let e0 : Fin x.graph.edgeCount := ⟨g.val - 2 * trN x, heLt⟩
  have hCleanB : IsCleanTransferAlloc x (A.transferGood a b g hg) := by
    refine ⟨BundleAllocation.isComplete_transferGood a b g hg hClean.1,
      fun u => ?_, fun e heM => ?_⟩
    · obtain ⟨⟨hu0, hmu0⟩, ⟨hu1, hmu1⟩⟩ := hClean.2.1 u
      have huN : u.val < trN x := lt_of_lt_of_eq u.isLt (buildTransferInst_numAgents x)
      have hne0 : (⟨2 * u.val, hu0⟩ : Fin (buildTransferInst x).numItems) ≠ g := by
        intro h; have hvEq : 2 * u.val = g.val := congrArg Fin.val h; omega
      have hne1 : (⟨2 * u.val + 1, hu1⟩ : Fin (buildTransferInst x).numItems) ≠ g := by
        intro h; have hvEq : 2 * u.val + 1 = g.val := congrArg Fin.val h; omega
      have hKeep : ∀ {y : Fin (buildTransferInst x).numItems}, y ∈ A.bundle u → y ≠ g →
          y ∈ (A.transferGood a b g hg).bundle u := by
        intro y hy hne
        rcases eq_or_ne u b with rfl | hub
        · rw [BundleAllocation.transferGood_bundle_target]; exact Finset.mem_insert_of_mem hy
        · rcases eq_or_ne u a with rfl | hua
          · rw [BundleAllocation.transferGood_bundle_source _ _ hg hab]
            exact Finset.mem_sdiff.2 ⟨hy, by simp [hne]⟩
          · rw [BundleAllocation.transferGood_bundle_other _ _ hg hub hua]; exact hy
      exact ⟨⟨hu0, hKeep hmu0 hne0⟩, ⟨hu1, hKeep hmu1 hne1⟩⟩
    · by_cases heEq : e = e0
      · have heVal : e.val = g.val - 2 * (x.graph.vertices.length + 4) := by rw [heEq]
        have hgEq : g = ⟨2 * trN x + e.val, heM⟩ := Fin.ext (by
          dsimp only [trN]; omega)
        rcases hbEnd with hbF | hbT
        · have hbLt : 1 + nclEndOfDir x.graph e.val false < (buildTransferInst x).numAgents := by
            rw [heVal, ← hbF]; exact b.isLt
          refine ⟨false, hbLt, ?_⟩
          have hbEq : (⟨1 + nclEndOfDir x.graph e.val false, hbLt⟩ : Fin _) = b :=
            Fin.ext (by dsimp only; rw [heVal, ← hbF])
          rw [hbEq, ← hgEq, BundleAllocation.transferGood_bundle_target]
          exact Finset.mem_insert_self _ _
        · have hbLt : 1 + nclEndOfDir x.graph e.val true < (buildTransferInst x).numAgents := by
            rw [heVal, ← hbT]; exact b.isLt
          refine ⟨true, hbLt, ?_⟩
          have hbEq : (⟨1 + nclEndOfDir x.graph e.val true, hbLt⟩ : Fin _) = b :=
            Fin.ext (by dsimp only; rw [heVal, ← hbT])
          rw [hbEq, ← hgEq, BundleAllocation.transferGood_bundle_target]
          exact Finset.mem_insert_self _ _
      · obtain ⟨d, hu, hme⟩ := hClean.2.2 e heM
        have hne : (⟨2 * trN x + e.val, heM⟩ : Fin (buildTransferInst x).numItems) ≠ g := by
          intro h; apply heEq; apply Fin.ext
          have hvEq : 2 * trN x + e.val = g.val := congrArg Fin.val h
          dsimp only [e0]; omega
        refine ⟨d, hu, ?_⟩
        let u : Fin (buildTransferInst x).numAgents := ⟨1 + nclEndOfDir x.graph e.val d, hu⟩
        rcases eq_or_ne u b with hub | hub
        · rw [show (⟨1 + nclEndOfDir x.graph e.val d, hu⟩ : Fin _) = b from hub,
            BundleAllocation.transferGood_bundle_target]
          exact Finset.mem_insert_of_mem (hub ▸ hme)
        · rcases eq_or_ne u a with hua | hua
          · rw [show (⟨1 + nclEndOfDir x.graph e.val d, hu⟩ : Fin _) = a from hua,
              BundleAllocation.transferGood_bundle_source _ _ hg hab]
            exact Finset.mem_sdiff.2 ⟨hua ▸ hme, by simp [hne]⟩
          · rw [BundleAllocation.transferGood_bundle_other _ _ hg hub hua]; exact hme
  refine ⟨hCleanB, ?_⟩
  have hLegA := (clean_isNearEF1_iff x (hv := hv) (hlen := hlen) hClean h0).1 hNearA
  have hLegB := (clean_isNearEF1_iff x (hv := hv) (hlen := hlen) hCleanB h0).1 hNearB
  have hOther : ∀ e : Fin x.graph.edgeCount, e ≠ e0 →
      cleanConfig x hv hlen (A.transferGood a b g hg) e = cleanConfig x hv hlen A e := by
    intro e heNe
    unfold cleanConfig
    have heM : 2 * trN x + e.val < (buildTransferInst x).numItems := by
      rw [buildTransferInst_numItems]; unfold trM; omega
    have hne : (⟨2 * trN x + e.val, heM⟩ : Fin (buildTransferInst x).numItems) ≠ g := by
      intro h; apply heNe; apply Fin.ext
      have hvEq : 2 * trN x + e.val = g.val := congrArg Fin.val h
      dsimp only [e0]; omega
    dsimp only
    rw [decide_eq_decide]
    let u : Fin (buildTransferInst x).numAgents := ⟨1 + nclEndOfDir x.graph e.val true, by
      obtain ⟨hlt, _, _, _⟩ := nclEndOfDir_spec hv e.isLt true
      rw [buildTransferInst_numAgents]; unfold trN; omega⟩
    rcases eq_or_ne u b with hub | hub
    · rw [show (⟨1 + nclEndOfDir x.graph e.val true, _⟩ : Fin _) = b from hub,
        BundleAllocation.transferGood_bundle_target, Finset.mem_insert]
      simp [hne]
    · rcases eq_or_ne u a with hua | hua
      · rw [show (⟨1 + nclEndOfDir x.graph e.val true, _⟩ : Fin _) = a from hua,
          BundleAllocation.transferGood_bundle_source _ _ hg hab, Finset.mem_sdiff]
        simp [hne]
      · rw [BundleAllocation.transferGood_bundle_other _ _ hg hub hua]
  by_cases hFlip : cleanConfig x hv hlen (A.transferGood a b g hg) e0 =
      cleanConfig x hv hlen A e0
  · have hEq : cleanConfig x hv hlen (A.transferGood a b g hg) = cleanConfig x hv hlen A := by
      funext e
      by_cases he : e = e0
      · exact he ▸ hFlip
      · exact hOther e he
    rw [hEq]
  · refine Relation.ReflTransGen.single ⟨hLegA, hLegB, e0, ?_⟩
    funext e
    unfold reverse
    by_cases he : e = e0
    · subst he
      rw [Function.update_self]
      cases h1 : cleanConfig x hv hlen (A.transferGood a b g hg) e0 <;>
        cases h2 : cleanConfig x hv hlen A e0 <;> simp_all
    · rw [Function.update_of_ne he]
      exact hOther e he

/-- Any two legal NCL configurations agreeing on all non-loop edges are mutually reachable (by
flipping differing self-loops one by one). -/
private theorem ncl_reachable_of_eq_nonLoop {hv : x.graph.Valid}
    {s t : Fin x.graph.edgeCount → Bool} (hLegS : x.graph.graph.Legal s)
    (hEqNL : ∀ e : Fin x.graph.edgeCount, nclIsLoop x.graph e.val = false → s e = t e) :
    x.graph.graph.Reachable s t := by
  have haux : ∀ (k : ℕ) (hk : k ≤ x.graph.edgeCount) (cur : Fin x.graph.edgeCount → Bool),
      x.graph.graph.Legal cur →
      (∀ e : Fin x.graph.edgeCount, k ≤ e.val → cur e = t e) →
      (∀ e : Fin x.graph.edgeCount, nclIsLoop x.graph e.val = false → cur e = t e) →
      x.graph.graph.Reachable cur t := by
    intro k
    induction k with
    | zero =>
      intro _ cur _ hge _
      have hEq : cur = t := funext fun e => hge e (Nat.zero_le _)
      rw [hEq]
    | succ k ih =>
      intro hk cur hLegCur hge hNL
      let ek : Fin x.graph.edgeCount := ⟨k, by omega⟩
      by_cases hcurK : cur ek = t ek
      · exact ih (by omega) cur hLegCur (fun e he => by
          by_cases hek : e.val = k
          · exact (Fin.ext hek : e = ek) ▸ hcurK
          · exact hge e (by omega)) hNL
      · have hLoop : nclIsLoop x.graph k = true := by
          cases hl : nclIsLoop x.graph k
          · exact absurd (hNL ek hl) hcurK
          · rfl
        let cur' := Function.update cur ek (!cur ek)
        have hSame : ∀ v : Fin x.graph.vertices.length,
            (x.graph.graph v).inflow cur' = (x.graph.graph v).inflow cur := by
          intro v
          rw [ncl_inflow_eq_decomp hv v cur', ncl_inflow_eq_decomp hv v cur]
          have hP (p : WeightedPort ℕ) :
              portSelWeight x.graph (if h : p.port.edge < x.graph.edgeCount then
                decide (cur' ⟨p.port.edge, h⟩ = p.port.dir) else false) p =
              portSelWeight x.graph (if h : p.port.edge < x.graph.edgeCount then
                decide (cur ⟨p.port.edge, h⟩ = p.port.dir) else false) p := by
            by_cases hpe : p.port.edge = k
            · simp [portSelWeight_eq, hpe, hLoop]
            · simp only [portSelWeight_eq]
              by_cases hlt : p.port.edge < x.graph.edgeCount
              · have hne : (⟨p.port.edge, hlt⟩ : Fin x.graph.edgeCount) ≠ ek :=
                  fun h => hpe (congrArg Fin.val h)
                simp [hlt, cur', Function.update_of_ne hne]
              · simp [hlt]
          rw [hP, hP, hP]
        have hLeg' : x.graph.graph.Legal cur' := fun v => by
          change (x.graph.graph v).minInflow ≤ (x.graph.graph v).inflow cur'
          rw [hSame v]; exact hLegCur v
        have hStep : x.graph.graph.Step cur cur' := ⟨hLegCur, hLeg', ek, rfl⟩
        refine Relation.ReflTransGen.head hStep (ih (by omega) cur' hLeg'
          (fun e he => ?_) (fun e heNL => ?_))
        · by_cases hek : e.val = k
          · have heEq : e = ek := Fin.ext hek
            dsimp only [cur']
            rw [heEq, Function.update_self]
            cases hc1 : cur ek <;> cases hc2 : t ek <;> simp_all
          · have hne : e ≠ ek := fun h => hek (congrArg Fin.val h)
            dsimp only [cur']
            rw [Function.update_of_ne hne]
            exact hge e (by omega)
        · have hne : e ≠ ek := fun h => by
            have hev : e.val = k := congrArg Fin.val h
            rw [hev, hLoop] at heNL; cases heNL
          dsimp only [cur']
          rw [Function.update_of_ne hne]; exact hNL e heNL
  exact haux x.graph.edgeCount le_rfl s hLegS (fun e he => absurd e.isLt (by omega)) hEqNL

/-- On a clean allocation built from configuration `s`, `cleanConfig` agrees with `s` on every
non-loop edge. -/
private theorem cleanConfig_allocOfConfig_nonLoop {hv : x.graph.Valid}
    {hlen : x.initial.length = x.graph.edgeCount}
    (s : Fin x.graph.edgeCount → Bool) (e : Fin x.graph.edgeCount)
    (hNL : nclIsLoop x.graph e.val = false) :
    cleanConfig x hv hlen (allocOfConfig x hv hlen s) e = s e := by
  have hneEnd : nclEndOfDir x.graph e.val false ≠ nclEndOfDir x.graph e.val true := by
    intro hEq; simp [nclIsLoop_eq, hEq] at hNL
  have htagLen : ((List.range (trN x)).flatMap fun a => [a, a]).length = 2 * trN x := by
    rw [List.length_flatMap]; simp [List.map_const', List.sum_replicate, Nat.mul_comm]
  unfold cleanConfig allocOfConfig
  dsimp only
  simp only [MonotoneBinaryInstance.mem_ownerToAlloc_iff]
  simp only [ownerOfConfig, List.getElem_append_right (by omega :
    ((List.range (trN x)).flatMap fun a => [a, a]).length ≤ 2 * trN x + e.val),
    htagLen, Nat.add_sub_cancel_left, List.getElem_map, List.getElem_range, e.isLt, ↓reduceDIte]
  cases s e
  · simp [hneEnd]
  · simp

/-- `cleanConfig (allocOfConfig c)` has the exact same vertex inflows as `c`, hence preserves
legality. -/
private theorem cleanConfig_allocOfConfig_legal {hv : x.graph.Valid}
    {hlen : x.initial.length = x.graph.edgeCount}
    {c : Fin x.graph.edgeCount → Bool} (hLeg : x.graph.graph.Legal c) :
    x.graph.graph.Legal (cleanConfig x hv hlen (allocOfConfig x hv hlen c)) := by
  intro v
  have hSame : (x.graph.graph v).inflow
      (cleanConfig x hv hlen (allocOfConfig x hv hlen c)) = (x.graph.graph v).inflow c := by
    rw [ncl_inflow_eq_decomp hv v, ncl_inflow_eq_decomp hv v]
    have hP (p : WeightedPort ℕ) :
        portSelWeight x.graph (if h : p.port.edge < x.graph.edgeCount then
          decide (cleanConfig x hv hlen (allocOfConfig x hv hlen c) ⟨p.port.edge, h⟩ = p.port.dir)
          else false) p =
        portSelWeight x.graph (if h : p.port.edge < x.graph.edgeCount then
          decide (c ⟨p.port.edge, h⟩ = p.port.dir) else false) p := by
      cases hL : nclIsLoop x.graph p.port.edge
      · by_cases hlt : p.port.edge < x.graph.edgeCount
        · simp [portSelWeight_eq, hL, hlt,
            cleanConfig_allocOfConfig_nonLoop x c ⟨p.port.edge, hlt⟩ hL]
        · simp [portSelWeight_eq, hL, hlt]
      · simp [portSelWeight_eq, hL]
    rw [hP, hP, hP]
  change (x.graph.graph v).minInflow ≤ _; rw [hSame]; exact hLeg v

/-- Reversing one edge in an NCL `Step` induces either equality (self-loop) or a valid single-item
transfer on `allocOfConfig` (non-loop), provided the target edge `x.edge` has not yet flipped. -/
private theorem nclStep_to_validTransfer {hv : x.graph.Valid} (he : x.edge < x.graph.edgeCount)
    {hlen : x.initial.length = x.graph.edgeCount} (hNL0 : nclIsLoop x.graph x.edge = false)
    {s t : Fin x.graph.edgeCount → Bool} (hStep : x.graph.graph.Step s t)
    (hUnflipped : s ⟨x.edge, he⟩ = x.graph.config x.initial ⟨x.edge, he⟩)
    (h0 : 0 < (buildTransferInst x).numAgents) :
    Relation.ReflTransGen (IsValidTransfer (buildTransferInst x).valuation ⟨0, h0⟩)
      (allocOfConfig x hv hlen s) (allocOfConfig x hv hlen t) := by
  obtain ⟨hLegS, hLegT, eFlip, rfl⟩ := hStep
  have htagLen : ((List.range (trN x)).flatMap fun a => [a, a]).length = 2 * trN x := by
    rw [List.length_flatMap]; simp [List.map_const', List.sum_replicate, Nat.mul_comm]
  by_cases hLoop : nclIsLoop x.graph eFlip.val = true
  · have hEqEnd : nclEndOfDir x.graph eFlip.val false = nclEndOfDir x.graph eFlip.val true :=
      of_decide_eq_true hLoop
    have hEqOwner : ownerOfConfig x (Function.update s eFlip (!s eFlip)) = ownerOfConfig x s := by
      unfold ownerOfConfig; congr 1
      refine List.map_congr_left fun e heR => ?_
      have heLt : e < x.graph.edgeCount := List.mem_range.1 heR
      simp only [heLt, ↓reduceDIte]
      by_cases hEq : (⟨e, heLt⟩ : Fin x.graph.edgeCount) = eFlip
      · subst hEq; cases s ⟨e, heLt⟩ <;> simp [hEqEnd]
      · rw [Function.update_of_ne hEq]
    have hEqA : allocOfConfig x hv hlen (Function.update s eFlip (!s eFlip)) =
        allocOfConfig x hv hlen s := by
      ext i g
      simp only [allocOfConfig, MonotoneBinaryInstance.mem_ownerToAlloc_iff, hEqOwner]
    change Relation.ReflTransGen _ (allocOfConfig x hv hlen s)
      (allocOfConfig x hv hlen (Function.update s eFlip (!s eFlip)))
    rw [hEqA]
  · have hNLF : nclIsLoop x.graph eFlip.val = false := by
      cases h : nclIsLoop x.graph eFlip.val <;> simp_all
    have hneEnd : nclEndOfDir x.graph eFlip.val false ≠ nclEndOfDir x.graph eFlip.val true := by
      intro hEq; simp [nclIsLoop_eq, hEq] at hNLF
    let A := allocOfConfig x hv hlen s
    let B := allocOfConfig x hv hlen (Function.update s eFlip (!s eFlip))
    have hCleanA := allocOfConfig_clean x hv hlen s
    have hCleanB := allocOfConfig_clean x hv hlen (Function.update s eFlip (!s eFlip))
    have hLegCleanA : x.graph.graph.Legal (cleanConfig x hv hlen A) :=
      cleanConfig_allocOfConfig_legal x hLegS
    have hLegCleanB : x.graph.graph.Legal (cleanConfig x hv hlen B) :=
      cleanConfig_allocOfConfig_legal x hLegT
    have hNearA := (clean_isNearEF1_iff x hCleanA h0).2 hLegCleanA
    have hNearB := (clean_isNearEF1_iff x hCleanB h0).2 hLegCleanB
    obtain ⟨hltF, _, _, _⟩ := nclEndOfDir_spec hv eFlip.isLt false
    obtain ⟨hltT, _, _, _⟩ := nclEndOfDir_spec hv eFlip.isLt true
    let src : Fin (buildTransferInst x).numAgents :=
      ⟨1 + if s eFlip then nclEndOfDir x.graph eFlip.val true
        else nclEndOfDir x.graph eFlip.val false,
        by rw [buildTransferInst_numAgents]; unfold trN; split_ifs <;> omega⟩
    let dst : Fin (buildTransferInst x).numAgents :=
      ⟨1 + if !s eFlip then nclEndOfDir x.graph eFlip.val true
        else nclEndOfDir x.graph eFlip.val false,
        by rw [buildTransferInst_numAgents]; unfold trN; split_ifs <;> omega⟩
    have hneSD : src ≠ dst := by
      intro h; have := congrArg Fin.val h; simp only [src, dst] at this
      cases hs : s eFlip
      · simp only [hs, Bool.false_eq_true, Bool.not_false, ↓reduceIte,
          Nat.add_left_cancel_iff] at this
        exact hneEnd this
      · simp only [hs, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          Nat.add_left_cancel_iff] at this
        exact hneEnd this.symm
    let gItem : Fin (buildTransferInst x).numItems :=
      ⟨2 * trN x + eFlip.val, by rw [buildTransferInst_numItems]; unfold trM; omega⟩
    have hgSrc : gItem ∈ A.bundle src := by
      dsimp only [A, allocOfConfig]
      rw [MonotoneBinaryInstance.mem_ownerToAlloc_iff]
      simp only [ownerOfConfig, gItem, src]
      rw [List.getElem_append_right (by omega)]
      simp [htagLen, eFlip.isLt]
    have hSingle : IsSingleTransfer A B := by
      refine ⟨src, dst, gItem, hgSrc, hneSD, ?_⟩
      ext i y
      have hA_iff := (buildTransferInst x).mem_ownerToAlloc_iff (ownerOfConfig x s)
        (ownerOfConfig_valid x hv hlen s)
      have hB_iff := (buildTransferInst x).mem_ownerToAlloc_iff
        (ownerOfConfig x (Function.update s eFlip (!s eFlip)))
        (ownerOfConfig_valid x hv hlen _)
      by_cases hy : y = gItem
      · subst hy
        have hBd : gItem ∈ B.bundle dst := by
          dsimp only [B, allocOfConfig]
          rw [hB_iff]; simp only [ownerOfConfig, gItem, dst]
          rw [List.getElem_append_right (by omega)]
          simp [htagLen, eFlip.isLt]
        rcases eq_or_ne i dst with rfl | hid
        · rw [BundleAllocation.transferGood_bundle_target]; simp [hBd]
        · rcases eq_or_ne i src with rfl | his
          · rw [BundleAllocation.transferGood_bundle_source _ _ hgSrc hneSD]
            simp only [Finset.mem_sdiff, Finset.mem_singleton, not_true_eq_false, and_false,
              iff_false]
            exact fun h => hid (B.eq_of_mem_bundle h hBd)
          · rw [BundleAllocation.transferGood_bundle_other _ _ hgSrc hid his]
            have h1 : gItem ∉ B.bundle i := fun h => hid (B.eq_of_mem_bundle h hBd)
            have h2 : gItem ∉ A.bundle i := fun h => his (A.eq_of_mem_bundle h hgSrc)
            simp [h1, h2]
      · have hSameY : y ∈ B.bundle i ↔ y ∈ A.bundle i := by
          dsimp only [A, B, allocOfConfig]
          rw [hB_iff, hA_iff]
          simp only [ownerOfConfig]
          by_cases hyl : y.val < 2 * trN x
          · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
          · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
            have hyM : y.val < trM x := lt_of_lt_of_eq y.isLt (buildTransferInst_numItems x)
            have heY : y.val - 2 * trN x < x.graph.edgeCount := by unfold trM at hyM; omega
            have hneE : (⟨y.val - 2 * trN x, heY⟩ : Fin x.graph.edgeCount) ≠ eFlip := by
              intro h; apply hy; apply Fin.ext
              have hvEq : y.val - 2 * trN x = eFlip.val := congrArg Fin.val h
              dsimp only [gItem]; omega
            simp [htagLen, heY, Function.update_of_ne hneE]
        rcases eq_or_ne i dst with rfl | hid
        · rw [BundleAllocation.transferGood_bundle_target, Finset.mem_insert]
          simp [hy, hSameY]
        · rcases eq_or_ne i src with rfl | his
          · rw [BundleAllocation.transferGood_bundle_source _ _ hgSrc hneSD, Finset.mem_sdiff]
            simp [hy, hSameY]
          · rw [BundleAllocation.transferGood_bundle_other _ _ hgSrc hid his, hSameY]
    have hMono : ∀ j : Fin (buildTransferInst x).numAgents, j ≠ ⟨0, h0⟩ →
        ef1EnvyAmount (buildTransferInst x).valuation B ⟨0, h0⟩ j ≤
          ef1EnvyAmount (buildTransferInst x).valuation A ⟨0, h0⟩ j := by
      intro j _
      rw [clean_agent0_envy x (hv := hv) he (hlen := hlen) hNL0 hCleanB h0 j,
        clean_agent0_envy x (hv := hv) he (hlen := hlen) hNL0 hCleanA h0 j]
      have hEqA : cleanConfig x hv hlen A ⟨x.edge, he⟩ =
          x.graph.config x.initial ⟨x.edge, he⟩ := by
        rw [cleanConfig_allocOfConfig_nonLoop x s ⟨x.edge, he⟩ hNL0, hUnflipped]
      rw [hEqA]
      let aS := 1 + if x.initial.getD x.edge false then nclEndOfDir x.graph x.edge true
        else nclEndOfDir x.graph x.edge false
      change (if cleanConfig x hv hlen B ⟨x.edge, he⟩ =
          x.graph.config x.initial ⟨x.edge, he⟩ ∧ j.val = aS then (1 : ℤ) else 0) ≤
        (if x.graph.config x.initial ⟨x.edge, he⟩ =
          x.graph.config x.initial ⟨x.edge, he⟩ ∧ j.val = aS then 1 else 0)
      by_cases hj : j.val = aS
      · simp only [hj, and_true, ↓reduceIte]
        split_ifs <;> omega
      · rw [ite_eq_right (fun h => hj h.2), ite_eq_right (fun h => hj h.2)]
    exact Relation.ReflTransGen.single ⟨hNearA, hSingle, hNearB, hMono⟩

/-- Exact yes/no equivalence of the transfers-only reduction `andOrNCLEdgeToEF1`. -/
theorem mem_andOrNCLEdgeToEF1_iff (x : AndOrNCLEdge.Instance) :
    x ∈ AndOrNCLEdge ↔ andOrNCLEdgeToEF1 x ∈ EF1RestorationLang := by
  rw [andOrNCLEdgeToEF1_eq]
  by_cases hIn : checkNCLEdgeInput x = true
  · simp only [hIn, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨hv, he, hlen, hLeg0⟩ := (checkNCLEdgeInput_eq_true_iff x).1 hIn
    by_cases hLoop : nclIsLoop x.graph x.edge = true
    · simp only [hLoop, ↓reduceIte]
      exact ⟨fun _ => yesEF1TransferInst_mem,
        fun _ => ⟨he, hv, hlen, hLeg0, ncl_selfLoop_canReverse hv he hLoop hLeg0⟩⟩
    · have hNL : nclIsLoop x.graph x.edge = false := by
        cases h : nclIsLoop x.graph x.edge <;> simp_all
      simp only [hNL, Bool.false_eq_true, ↓reduceIte]
      have hWF := buildTransferInst_wellFormed x hv he hlen
      have h0 : 0 < (buildTransferInst x).numAgents := hWF.1
      have hInitV : (buildTransferInst x).ValidOwner (buildTransferInst x).initial := hWF.2.2
      have hInitEq : (buildTransferInst x).ownerToAlloc (buildTransferInst x).initial hInitV =
          allocOfConfig x hv hlen (x.graph.config x.initial) := by
        ext i g
        simp only [allocOfConfig, MonotoneBinaryInstance.mem_ownerToAlloc_iff,
          ownerOfConfig_initial x hlen]
      have hClean0 : IsCleanTransferAlloc x (allocOfConfig x hv hlen (x.graph.config x.initial)) :=
        allocOfConfig_clean x hv hlen _
      have hLegClean0 : x.graph.graph.Legal
          (cleanConfig x hv hlen (allocOfConfig x hv hlen (x.graph.config x.initial))) :=
        cleanConfig_allocOfConfig_legal x hLeg0
      have hNear0 : IsNearEF1 (buildTransferInst x).valuation ⟨0, h0⟩
          ((buildTransferInst x).ownerToAlloc (buildTransferInst x).initial hInitV) := by
        rw [hInitEq]; exact (clean_isNearEF1_iff x hClean0 h0).2 hLegClean0
      constructor
      · rintro ⟨_, _, _, _, t, hReach, hFlip⟩
        refine ⟨h0, hInitV, hWF.2.1, hNear0, ?_⟩
        rw [hInitEq]
        have hFirst : ∀ {s}, x.graph.graph.Reachable (x.graph.config x.initial) s →
            (s ⟨x.edge, he⟩ ≠ x.graph.config x.initial ⟨x.edge, he⟩ →
              ∃ u, x.graph.graph.Legal u ∧
                u ⟨x.edge, he⟩ ≠ x.graph.config x.initial ⟨x.edge, he⟩ ∧
                Relation.ReflTransGen (IsValidTransfer (buildTransferInst x).valuation ⟨0, h0⟩)
                  (allocOfConfig x hv hlen (x.graph.config x.initial))
                  (allocOfConfig x hv hlen u)) ∧
            (s ⟨x.edge, he⟩ = x.graph.config x.initial ⟨x.edge, he⟩ →
              (∃ u, x.graph.graph.Legal u ∧
                u ⟨x.edge, he⟩ ≠ x.graph.config x.initial ⟨x.edge, he⟩ ∧
                Relation.ReflTransGen (IsValidTransfer (buildTransferInst x).valuation ⟨0, h0⟩)
                  (allocOfConfig x hv hlen (x.graph.config x.initial))
                  (allocOfConfig x hv hlen u)) ∨
              Relation.ReflTransGen (IsValidTransfer (buildTransferInst x).valuation ⟨0, h0⟩)
                (allocOfConfig x hv hlen (x.graph.config x.initial))
                (allocOfConfig x hv hlen s)) := by
          intro s hr
          induction hr with
          | refl => exact ⟨fun h => absurd rfl h, fun _ => Or.inr .refl⟩
          | @tail a b _ hab ih =>
            by_cases ha : a ⟨x.edge, he⟩ = x.graph.config x.initial ⟨x.edge, he⟩
            · rcases ih.2 ha with hDone | hToA
              · exact ⟨fun _ => hDone, fun _ => Or.inl hDone⟩
              · have hStep := nclStep_to_validTransfer x (hv := hv) he (hlen := hlen) hNL hab ha h0
                have hToB := hToA.trans hStep
                exact ⟨fun hb => ⟨b, hab.2.1, hb, hToB⟩, fun _ => Or.inr hToB⟩
            · have hDone := ih.1 ha
              exact ⟨fun _ => hDone, fun _ => Or.inl hDone⟩
        obtain ⟨u, hLegU, hFlipU, hPath⟩ := (hFirst hReach).1 hFlip
        refine ⟨allocOfConfig x hv hlen u, hPath, ?_⟩
        have hCleanU := allocOfConfig_clean x hv hlen u
        have hLegCleanU :
            x.graph.graph.Legal (cleanConfig x hv hlen (allocOfConfig x hv hlen u)) :=
          cleanConfig_allocOfConfig_legal x hLegU
        have hNearU := (clean_isNearEF1_iff x hCleanU h0).2 hLegCleanU
        rw [isEF1_iff_forall_isEF1Happy]
        intro i
        by_cases hi0 : i = ⟨0, h0⟩
        · subst hi0
          intro j hEnv
          have hpos := (ef1EnvyAmount_pos_iff _ _ _ _).2 hEnv
          rw [clean_agent0_envy x (hv := hv) he (hlen := hlen) hNL hCleanU h0 j,
            cleanConfig_allocOfConfig_nonLoop x u ⟨x.edge, he⟩ hNL] at hpos
          simp only [hFlipU, false_and, ↓reduceIte] at hpos
          omega
        · exact hNearU i hi0
      · rintro ⟨hu, hInit', _, _, B, hPath, hEF1⟩
        have huEq : (⟨(buildTransferInst x).unhappy, hu⟩ : Fin _) = ⟨0, h0⟩ := Fin.ext rfl
        have hA0Eq : (buildTransferInst x).ownerToAlloc (buildTransferInst x).initial hInit' =
            allocOfConfig x hv hlen (x.graph.config x.initial) := by
          ext i g
          simp only [allocOfConfig, MonotoneBinaryInstance.mem_ownerToAlloc_iff,
            ownerOfConfig_initial x hlen]
        rw [huEq, hA0Eq] at hPath
        have hInv : ∀ {C},
            Relation.ReflTransGen (IsValidTransfer (buildTransferInst x).valuation ⟨0, h0⟩)
              (allocOfConfig x hv hlen (x.graph.config x.initial)) C →
            IsCleanTransferAlloc x C ∧
              x.graph.graph.Reachable
                (cleanConfig x hv hlen (allocOfConfig x hv hlen (x.graph.config x.initial)))
                (cleanConfig x hv hlen C) := by
          intro C hr
          induction hr with
          | refl => exact ⟨hClean0, .refl⟩
          | @tail X Y _ hXY ih =>
            obtain ⟨hCX, hRX⟩ := ih
            obtain ⟨hCY, hStepXY⟩ := validTransfer_preserves_clean x hCX h0 hXY
            exact ⟨hCY, hRX.trans hStepXY⟩
        obtain ⟨hCleanB, hReachClean⟩ := hInv hPath
        have hReachInit : x.graph.graph.Reachable (x.graph.config x.initial)
            (cleanConfig x hv hlen (allocOfConfig x hv hlen (x.graph.config x.initial))) :=
          ncl_reachable_of_eq_nonLoop x (hv := hv) hLeg0 fun e heNL =>
            (cleanConfig_allocOfConfig_nonLoop x (x.graph.config x.initial) e heNL).symm
        have hFlipB : cleanConfig x hv hlen B ⟨x.edge, he⟩ ≠
            x.graph.config x.initial ⟨x.edge, he⟩ := by
          intro hEq
          let aStart := 1 + if x.initial.getD x.edge false then nclEndOfDir x.graph x.edge true
            else nclEndOfDir x.graph x.edge false
          have haStartLt : aStart < (buildTransferInst x).numAgents := by
            obtain ⟨hltF, _, _, _⟩ := nclEndOfDir_spec hv he false
            obtain ⟨hltT, _, _, _⟩ := nclEndOfDir_spec hv he true
            rw [buildTransferInst_numAgents]; unfold trN; dsimp only [aStart]; split_ifs <;> omega
          have hle0 := (isEF1_iff_ef1EnvyAmount_le_zero _ _).1 hEF1 ⟨0, h0⟩ ⟨aStart, haStartLt⟩
          rw [clean_agent0_envy x (hv := hv) he (hlen := hlen) hNL hCleanB h0
            ⟨aStart, haStartLt⟩] at hle0
          simp only [hEq, aStart, and_self, ↓reduceIte] at hle0
          omega
        exact ⟨he, hv, hlen, hLeg0, cleanConfig x hv hlen B, hReachInit.trans hReachClean, hFlipB⟩
  · have hInF : checkNCLEdgeInput x = false := by cases h : checkNCLEdgeInput x <;> simp_all
    simp only [hInF, Bool.not_false, ↓reduceIte]
    constructor
    · rintro ⟨he, hv, hlen, hLeg0, _⟩
      have hT : checkNCLEdgeInput x = true :=
        (checkNCLEdgeInput_eq_true_iff x).2 ⟨hv, he, hlen, hLeg0⟩
      rw [hInF] at hT; exact Bool.noConfusion hT
    · intro hMem; exact absurd hMem noEF1TransferInst_not_mem

end CleanEquiv

/-! ### Main PSPACE-Completeness Theorem for Transfers-Only EF1-Restoration -/

/-- `AndOrNCLEdge` polynomial-time reduces to transfers-only `EF1RestorationLang`. -/
theorem polyTimeReducible_AndOrNCLEdge_EF1Restoration :
    PolyTimeReducible encAndOrNCLEdge encMonotoneBinaryInstance
      AndOrNCLEdge EF1RestorationLang :=
  ⟨andOrNCLEdgeToEF1, computableInPolyTime_andOrNCLEdgeToEF1, mem_andOrNCLEdgeToEF1_iff⟩

/-- **PSPACE-Completeness of Transfers-Only `EF1-Restoration` (Problem 3.4 / Theorem 3.7)**:
deciding whether a monotone binary near-EF1 instance can reach an EF1 allocation via valid
single-item transfers (maintaining near-EF1 and pointwise non-increasing EF1-envy of the unhappy
agent) is `PSPACEComplete`. -/
theorem thm_pspace_transfers :
    PSPACEComplete encMonotoneBinaryInstance EF1RestorationLang :=
  ⟨ef1RestorationLang_mem_PSPACE,
    AndOrNCLEdge_pspaceHard.trans polyTimeReducible_AndOrNCLEdge_EF1Restoration⟩

end Papers.arxiv_2410_14421
