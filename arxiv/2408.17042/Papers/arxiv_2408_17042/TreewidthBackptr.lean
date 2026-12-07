module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Glenn Sun, Yihong Zhang, Haobin Ni,
   "E-Graphs as Circuits, and Optimal Extraction via Treewidth", arXiv:2408.17042,
   https://arxiv.org/abs/2408.17042. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_17042.TreewidthDP

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Linarith

/-!
# Backpointer Witness Reconstruction for Treewidth Dynamic Programming

This module formalizes witness evaluation recovery via DP backpointers from Section 3.2 of
"E-Graphs as Circuits, and Optimal Extraction via Treewidth" (`arXiv:2408.17042`,
`main.tex:295, 303`). At every nice-tree node `T` and bag summary `s`, `dpBackptr` records the
child summary pointer(s) attaining the optimal cost in `dpTable`, and `recoverEval` walks back
down `T` along these pointers to reconstruct a full optimal acyclic circuit evaluation (and hence
an optimal acyclic e-graph extraction via `dpOptimalExtraction`).

## Main definitions

* `Papers.arxiv_2408_17042.BagBackptr`: local backpointer stored at a DP entry `(T, s)`.
* `Papers.arxiv_2408_17042.dpBackptr`, `recoverEval`: backpointer extraction and top-down
  evaluation recovery (`main.tex:303`).
* `Papers.arxiv_2408_17042.dpOptimalEval`, `dpOptimalExtraction`: optimal cost + reconstructed
  witness evaluation / e-graph extraction at the root of a `NiceTreeDecomposition`.

## Main results

* `Papers.arxiv_2408_17042.recoverEval_spec`: soundness and optimality of backpointer recovery at
  every subtree of a `NiceTreeDecomposition`.
* `Papers.arxiv_2408_17042.dpOptimalEval_spec`: `dpOptimalEval` returns an `IsOptimalAcyclicEval`
  witness of exact cost `c` whenever any acyclic satisfying evaluation exists.
* `Papers.arxiv_2408_17042.dpOptimalExtraction_spec`,
  `Papers.arxiv_2408_17042.egraph_optimal_extraction_witness_via_treewidth`: end-to-end witness
  reconstruction of an `IsOptimalAcyclicExtraction` for finite e-graphs with nonnegative costs.
-/

public section

namespace Papers.arxiv_2408_17042

/-- Local backpointer stored at a DP entry `(T, s)` pointing to the child summary (or pair of
child summaries) producing the optimal cost (`main.tex:303`). -/
inductive BagBackptr (V : Type*) [DecidableEq V] : SimpleGraph.NiceTree V → Type _
  | leaf : BagBackptr V .leaf
  | introduce {v : V} {child : SimpleGraph.NiceTree V}
      (s' : BagSummary child.bag) (b : Bool) : BagBackptr V (.introduce v child)
  | forget {v : V} {child : SimpleGraph.NiceTree V}
      (s' : BagSummary child.bag) : BagBackptr V (.forget v child)
  | join {left right : SimpleGraph.NiceTree V}
      (sL sR : BagSummary left.bag) : BagBackptr V (.join left right)

section Backptr

variable {V : Type*} [DecidableEq V]

/-- Backpointer table entry at `(T, s)`: selects the child summary pointer(s) attaining the
optimal cost `dpTable G T s = some c` (`main.tex:303`). -/
noncomputable def dpBackptr (G : WeightedCircuit V) :
    (T : SimpleGraph.NiceTree V) → BagSummary T.bag → Option (BagBackptr V T)
  | .leaf, _ => some .leaf
  | .introduce v child, s => by
      classical
      exact
        if h : ∃ p : BagSummary child.bag × Bool, ∃ c' c : ℝ,
            dpTable G (.introduce v child) s = some c ∧
            introduceStepValid G child.bag v p.1 p.2 ∧
            introduceSummary G child.bag v p.1 p.2 = s ∧
            dpTable G child p.1 = some c' ∧
            c' + (if G.IsInput v ∧ p.2 = true then G.cost v else 0) = c then
          some (.introduce h.choose.1 h.choose.2)
        else none
  | .forget v child, s => by
      classical
      exact
        if h : ∃ s' : BagSummary child.bag, ∃ c : ℝ,
            dpTable G (.forget v child) s = some c ∧
            (∀ hmem : v ∈ child.bag, s'.justified ⟨v, hmem⟩ = true) ∧
            forgetSummary child.bag v s' = s ∧
            dpTable G child s' = some c then
          some (.forget h.choose)
        else none
  | .join left right, s => by
      classical
      exact
        if h : ∃ (hbag : left.bag = right.bag) (p : BagSummary left.bag × BagSummary left.bag)
            (cL cR c : ℝ),
            dpTable G (.join left right) s = some c ∧
            p.1.val = p.2.val ∧
            Relation.Acyclic (joinStepRel p.1 p.2) ∧
            joinSummary p.1 p.2 = s ∧
            dpTable G left p.1 = some cL ∧
            dpTable G right (castSummary hbag p.2) = some cR ∧
            cL + cR - bagInputCost G left.bag p.1.val = c then
          let p := h.choose_spec.choose
          some (.join p.1 p.2)
        else none

/-- Walk back down the nice tree `T` using the stored `dpBackptr` pointers to recover the full
partial evaluation `α : V → Bool` realizing `(T, s)` (`main.tex:303`). -/
noncomputable def recoverEval (G : WeightedCircuit V) :
    (T : SimpleGraph.NiceTree V) → BagSummary T.bag → V → Bool
  | .leaf, _, _ => false
  | .introduce v child, s, u =>
      match dpBackptr G (.introduce v child) s with
      | some (.introduce s' b) => if u = v then b else recoverEval G child s' u
      | _ => false
  | .forget v child, s, u =>
      match dpBackptr G (.forget v child) s with
      | some (.forget s') => recoverEval G child s' u
      | _ => false
  | .join left right, s, u =>
      if hbag : left.bag = right.bag then
        match dpBackptr G (.join left right) s with
        | some (.join sL sR) =>
            if u ∈ left.subtreeVerts then recoverEval G left sL u
            else recoverEval G right (castSummary hbag sR) u
        | _ => false
      else false

private theorem dpBackptr_introduce_exists (G : WeightedCircuit V) {v : V}
    {child : SimpleGraph.NiceTree V} {s : BagSummary (SimpleGraph.NiceTree.introduce v child).bag}
    {c : ℝ} [DecidablePred fun b : Bool ↦ G.IsInput v ∧ b = true]
    (hc : dpTable G (.introduce v child) s = some c) :
    ∃ p : BagSummary child.bag × Bool, ∃ c' : ℝ,
      dpBackptr G (.introduce v child) s = some (.introduce p.1 p.2) ∧
      introduceStepValid G child.bag v p.1 p.2 ∧
      introduceSummary G child.bag v p.1 p.2 = s ∧
      dpTable G child p.1 = some c' ∧
      c' + (if G.IsInput v ∧ p.2 = true then G.cost v else 0) = c := by
  classical
  obtain ⟨p, c', hvalid0, hsum0, hdp0, hadd0⟩ := dpTable_introduce_eq_some G hc
  unfold dpBackptr
  dsimp only
  split_ifs with hbp
  · obtain ⟨c₀', c₁, hc₁, hvalid, hsum, hdp₀, hadd⟩ := hbp.choose_spec
    rw [hc, Option.some.injEq] at hc₁
    subst hc₁
    refine ⟨hbp.choose, c₀', rfl, hvalid, hsum, hdp₀, ?_⟩
    split_ifs at hadd ⊢ <;> exact hadd
  · exfalso
    apply hbp
    refine ⟨p, c', c, hc, hvalid0, hsum0, hdp0, ?_⟩
    split_ifs at hadd0 ⊢ <;> exact hadd0

private theorem dpBackptr_forget_exists (G : WeightedCircuit V) {v : V}
    {child : SimpleGraph.NiceTree V} {s : BagSummary (SimpleGraph.NiceTree.forget v child).bag}
    {c : ℝ} (hc : dpTable G (.forget v child) s = some c) :
    ∃ s' : BagSummary child.bag,
      dpBackptr G (.forget v child) s = some (.forget s') ∧
      (∀ hmem : v ∈ child.bag, s'.justified ⟨v, hmem⟩ = true) ∧
      forgetSummary child.bag v s' = s ∧
      dpTable G child s' = some c := by
  classical
  obtain ⟨s', hjust0, hsum0, hdp0⟩ := dpTable_forget_eq_some G hc
  unfold dpBackptr
  dsimp only
  split_ifs with hbp
  · obtain ⟨c₀, hc₀, hjust, hsum, hdp₀⟩ := hbp.choose_spec
    rw [hc, Option.some.injEq] at hc₀
    subst hc₀
    exact ⟨hbp.choose, rfl, hjust, hsum, hdp₀⟩
  · exact absurd ⟨s', c, hc, hjust0, hsum0, hdp0⟩ hbp

private theorem dpBackptr_join_exists (G : WeightedCircuit V)
    {left right : SimpleGraph.NiceTree V} (hbag : left.bag = right.bag)
    {s : BagSummary (SimpleGraph.NiceTree.join left right).bag} {c : ℝ}
    (hc : dpTable G (.join left right) s = some c) :
    ∃ p : BagSummary left.bag × BagSummary left.bag, ∃ cL cR : ℝ,
      dpBackptr G (.join left right) s = some (.join p.1 p.2) ∧
      p.1.val = p.2.val ∧
      Relation.Acyclic (joinStepRel p.1 p.2) ∧
      joinSummary p.1 p.2 = s ∧
      dpTable G left p.1 = some cL ∧
      dpTable G right (castSummary hbag p.2) = some cR ∧
      cL + cR - bagInputCost G left.bag p.1.val = c := by
  classical
  obtain ⟨p, cL, cR, hval0, hjac0, hsum0, hdpL0, hdpR0, hadd0⟩ := dpTable_join_eq_some G hbag hc
  unfold dpBackptr
  dsimp only
  split_ifs with hbp
  · obtain ⟨cL₀, cR₀, c₀, hc₀, hval, hjac, hsum, hdpL₀, hdpR₀, hadd⟩ :=
      hbp.choose_spec.choose_spec
    rw [hc, Option.some.injEq] at hc₀
    subst hc₀
    have hcast_eq : castSummary hbp.choose hbp.choose_spec.choose.2 =
        castSummary hbag hbp.choose_spec.choose.2 := rfl
    exact ⟨hbp.choose_spec.choose, cL₀, cR₀, rfl, hval, hjac, hsum, hdpL₀,
      hcast_eq ▸ hdpR₀, hadd⟩
  · exact absurd ⟨hbag, p, cL, cR, c, hc, hval0, hjac0, hsum0, hdpL0, hdpR0, hadd0⟩ hbp

/-- **Backpointer Recovery Correctness (`main.tex:303`)**: whenever `dpTable G T s = some c` at an
edge-separated subtree `T`, walking the backpointers via `recoverEval G T s` produces a
`SubtreeValid` partial evaluation realizing summary `s` and exact cost `c`. -/
theorem recoverEval_spec {G : WeightedCircuit V} (T : SimpleGraph.NiceTree V)
    (hsep : SubtreeEdgeSep G.underlyingGraph T) (s : BagSummary T.bag) {c : ℝ}
    (hc : dpTable G T s = some c) :
    let α := recoverEval G T s
    SubtreeValid G T α ∧ summaryOf G T α = s ∧ partialCost G T.subtreeVerts α = c := by
  classical
  induction T generalizing c with
  | leaf =>
    rw [dpTable_leaf, Option.some.injEq] at hc
    subst hc
    refine ⟨subtreeValid_leaf G _, ?_, ?_⟩
    · apply BagSummary.ext
      · funext x; exact (Finset.notMem_empty _ x.2).elim
      · funext x; exact (Finset.notMem_empty _ x.2).elim
      · funext x y; exact (Finset.notMem_empty _ x.2).elim
    · simp [SimpleGraph.NiceTree.subtreeVerts, partialCost_empty]
  | introduce v child ih =>
    have hsepC := subtreeEdgeSep_introduce_child hsep
    have hv_not : v ∉ child.subtreeVerts := ((subtreeEdgeSep_iff _ _).mp hsep).1.1
    obtain ⟨⟨s', b⟩, c', hbp, hstepV, hsumEq, hdpC, hcost_eq⟩ := dpBackptr_introduce_exists G hc
    obtain ⟨hα₀V, hα₀S, hα₀C⟩ := ih hsepC s' hdpC
    have hrec : recoverEval G (.introduce v child) s =
        fun u ↦ if u = v then b else recoverEval G child s' u := by
      funext u
      simp [recoverEval, hbp]
    have hag : ∀ u ∈ child.subtreeVerts,
        recoverEval G (.introduce v child) s u = recoverEval G child s' u := fun u hu ↦ by
      rw [hrec]
      simp [show u ≠ v from fun heq ↦ hv_not (heq ▸ hu)]
    obtain ⟨hViff, hSeq, hCeq⟩ := subtree_congr_on child hag
    have hαVC : SubtreeValid G child (recoverEval G (.introduce v child) s) := hViff.mpr hα₀V
    have hαSC : summaryOf G child (recoverEval G (.introduce v child) s) = s' :=
      hSeq.trans hα₀S
    have hαv : recoverEval G (.introduce v child) s v = b := by rw [hrec]; simp
    have hspec := introduce_step_spec hsep hαVC
    have hαV : SubtreeValid G (.introduce v child) (recoverEval G (.introduce v child) s) :=
      hspec.1.mpr (by rwa [hαSC, hαv])
    refine ⟨hαV, by rw [hspec.2 hαV, hαSC, hαv, hsumEq], ?_⟩
    change partialCost G (insert v child.subtreeVerts) (recoverEval G (.introduce v child) s) = c
    rw [partialCost_insert G hv_not, hCeq, hα₀C, hαv, hcost_eq]
  | forget v child ih =>
    have hsepC := subtreeEdgeSep_forget_child hsep
    obtain ⟨s', hbp, hjust, hsumEq, hdpC⟩ := dpBackptr_forget_exists G hc
    obtain ⟨hαV, hαS, hαC⟩ := ih hsepC s' hdpC
    have hrec : recoverEval G (.forget v child) s = recoverEval G child s' := by
      funext u
      simp [recoverEval, hbp]
    rw [hrec]
    have hspec := forget_step_spec hsep (α := recoverEval G child s')
    refine ⟨hspec.1.mpr ⟨hαV, ?_⟩, hspec.2.trans ?_, hαC⟩
    · intro h
      rw [hαS]
      exact hjust h
    · rw [hαS, hsumEq]
  | join left right ihL ihR =>
    have hsepL := subtreeEdgeSep_join_left hsep
    have hsepR := subtreeEdgeSep_join_right hsep
    have hloc := ((subtreeEdgeSep_iff _ _).mp hsep).1
    obtain ⟨hbag, hdisj, _, _⟩ := hloc
    obtain ⟨⟨sL, sR⟩, cL, cR, hbp, hvalEq, hJac, hsumEq, hdpL, hdpR, hcost_eq⟩ :=
      dpBackptr_join_exists G hbag hc
    obtain ⟨hαLV, hαLS, hαLC⟩ := ihL hsepL sL hdpL
    obtain ⟨hαRV, hαRS, hαRC⟩ := ihR hsepR (castSummary hbag sR) hdpR
    have hrec : recoverEval G (.join left right) s =
        fun u ↦ if u ∈ left.subtreeVerts then recoverEval G left sL u
          else recoverEval G right (castSummary hbag sR) u := by
      funext u
      simp [recoverEval, hbag, hbp]
    have hinter : left.subtreeVerts ∩ right.subtreeVerts = left.bag := by
      ext u
      simp only [Finset.mem_inter]
      constructor
      · rintro ⟨huL, huR⟩
        by_contra huNB
        exact Finset.disjoint_left.mp hdisj (Finset.mem_sdiff.mpr ⟨huL, huNB⟩) huR
      · intro huB
        exact ⟨left.bag_subset_subtreeVerts huB, right.bag_subset_subtreeVerts (hbag ▸ huB)⟩
    have hag_bag : ∀ x : left.bag,
        recoverEval G left sL x.1 = recoverEval G right (castSummary hbag sR) x.1 := by
      intro x
      have h1 : recoverEval G left sL x.1 = sL.val x := by
        rw [← summaryOf_val G left (recoverEval G left sL) x, hαLS]
      have h2 : sR.val x = recoverEval G right (castSummary hbag sR) x.1 := by
        have h3 := congrFun (congrArg BagSummary.val hαRS) ⟨x.1, hbag ▸ x.2⟩
        rw [summaryOf_val, castSummary_val] at h3
        exact h3.symm
      rw [h1, hvalEq, h2]
    have hagL : ∀ u ∈ left.subtreeVerts,
        recoverEval G (.join left right) s u = recoverEval G left sL u := fun u hu ↦ by
      rw [hrec]
      simp [hu]
    have hagR : ∀ u ∈ right.subtreeVerts,
        recoverEval G (.join left right) s u = recoverEval G right (castSummary hbag sR) u := by
      intro u hu
      rw [hrec]
      by_cases huL : u ∈ left.subtreeVerts
      · simp only [huL, ↓reduceIte]
        exact hag_bag ⟨u, hinter ▸ Finset.mem_inter.mpr ⟨huL, hu⟩⟩
      · simp [huL]
    obtain ⟨hVL, hSL, hCL⟩ := subtree_congr_on left hagL
    obtain ⟨hVR, hSR, hCR⟩ := subtree_congr_on right hagR
    have hαVL := hVL.mpr hαLV
    have hαVR := hVR.mpr hαRV
    have hαSL : summaryOf G left (recoverEval G (.join left right) s) = sL := hSL.trans hαLS
    have hαSR :
        castSummary hbag.symm (summaryOf G right (recoverEval G (.join left right) s)) = sR := by
      rw [hSR, hαRS, castSummary_castSummary]
    have hspec := join_step_spec hsep hαVL hαVR
    have hαV : SubtreeValid G (.join left right) (recoverEval G (.join left right) s) :=
      hspec.1.mpr (by rwa [hαSL, hαSR])
    refine ⟨hαV, by rw [hspec.2 hαV, hαSL, hαSR, hsumEq], ?_⟩
    change partialCost G (left.subtreeVerts ∪ right.subtreeVerts)
      (recoverEval G (.join left right) s) = c
    have hval : (summaryOf G left (recoverEval G (.join left right) s)).val =
        fun x ↦ recoverEval G (.join left right) s x.1 := by
      funext x
      exact summaryOf_val G left _ x
    have hsum_ui := partialCost_union_inter G left.subtreeVerts right.subtreeVerts
      (recoverEval G (.join left right) s)
    rw [hinter] at hsum_ui
    have hcost_join :
        partialCost G (left.subtreeVerts ∪ right.subtreeVerts)
            (recoverEval G (.join left right) s) =
          partialCost G left.subtreeVerts (recoverEval G (.join left right) s) +
            partialCost G right.subtreeVerts (recoverEval G (.join left right) s) -
            bagInputCost G left.bag
              (summaryOf G left (recoverEval G (.join left right) s)).val := by
      rw [hval, bagInputCost_eq_partialCost]
      linarith
    rw [hcost_join, hCL, hαLC, hCR, hαRC, hαSL, hcost_eq]

/-- Optimal acyclic evaluation together with its exact cost reconstructed via DP backpointers
at the root of a nice tree decomposition `N` (Section 3.2, Step 5 & pointer recovery,
`main.tex:295, 303`). -/
noncomputable def dpOptimalEval (G : WeightedCircuit V)
    (N : G.underlyingGraph.NiceTreeDecomposition) : Option (ℝ × (V → Bool)) :=
  (dpOptimalCost G N).map fun c ↦
    (c, recoverEval G N.tree (emptyBagSummary N.tree.bag N.bag_root))

/-- Exact specification of `dpOptimalEval`: it returns `some (c, α)` with `α` an optimal acyclic
satisfying evaluation of `G` of cost `c` whenever any acyclic satisfying evaluation exists, and
its cost component agrees with `dpOptimalCost G N`. -/
theorem dpOptimalEval_spec [Fintype V] {G : WeightedCircuit V}
    (N : G.underlyingGraph.NiceTreeDecomposition) :
    (dpOptimalEval G N).map Prod.fst = dpOptimalCost G N ∧
    ((dpOptimalEval G N).isSome ↔ ∃ α : V → Bool, G.IsSatisfyingEval α ∧ G.IsAcyclicEval α) ∧
    (∀ (c : ℝ) (α : V → Bool), dpOptimalEval G N = some (c, α) →
      G.IsOptimalAcyclicEval α ∧ G.evalCost α = c) := by
  refine ⟨by unfold dpOptimalEval; cases dpOptimalCost G N <;> rfl, ?_, ?_⟩
  · have hsome : (dpOptimalEval G N).isSome ↔ (dpOptimalCost G N).isSome := by
      unfold dpOptimalEval
      cases dpOptimalCost G N <;> simp
    rw [hsome, Option.isSome_iff_exists]
    constructor
    · rintro ⟨c, hc⟩
      obtain ⟨α, hopt, _⟩ := (dpOptimalCost_eq_some_iff N c).mp hc
      rw [WeightedCircuit.isOptimalAcyclicEval_iff] at hopt
      exact ⟨α, hopt.1, hopt.2.1⟩
    · rintro ⟨α, hsat, hacyc⟩
      classical
      let S : Finset (V → Bool) := Finset.univ.filter fun β ↦
        G.IsSatisfyingEval β ∧ G.IsAcyclicEval β
      have hSne : S.Nonempty := ⟨α, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsat, hacyc⟩⟩
      obtain ⟨β, hβS, hβmin⟩ := S.exists_min_image G.evalCost hSne
      have hβmem := Finset.mem_filter.mp hβS
      refine ⟨G.evalCost β, (dpOptimalCost_eq_some_iff N (G.evalCost β)).mpr ?_⟩
      exact ⟨β, (WeightedCircuit.isOptimalAcyclicEval_iff G β).mpr
        ⟨hβmem.2.1, hβmem.2.2, fun γ hγsat hγacyc ↦
          hβmin γ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hγsat, hγacyc⟩)⟩, rfl⟩
  · intro c α hdp
    unfold dpOptimalEval at hdp
    cases hopt : dpOptimalCost G N with
    | none => simp [hopt] at hdp
    | some c₀ =>
      simp only [hopt, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hdp
      obtain ⟨hc₀, hα⟩ := hdp
      subst hc₀
      subst hα
      have htable : dpTable G N.tree (emptyBagSummary N.tree.bag N.bag_root) = some c₀ := by
        rw [← dpOptimalCost_eq G N]
        exact hopt
      obtain ⟨hsubV, _, hcost_eq⟩ := recoverEval_spec N.tree
        (subtreeEdgeSep_of_niceTreeDecomposition N) (emptyBagSummary N.tree.bag N.bag_root) htable
      obtain ⟨hαsat, hαacyc⟩ := (subtreeValid_root_iff N _).mp hsubV
      have hαc := (partialCost_root N _).symm.trans hcost_eq
      obtain ⟨β, hβopt, hβc⟩ := (dpOptimalCost_eq_some_iff N c₀).mp hopt
      rw [WeightedCircuit.isOptimalAcyclicEval_iff] at hβopt
      refine ⟨(WeightedCircuit.isOptimalAcyclicEval_iff G _).mpr
        ⟨hαsat, hαacyc, fun γ hγsat hγacyc ↦ ?_⟩, hαc⟩
      rw [hαc, ← hβc]
      exact hβopt.2.2 γ hγsat hγacyc

end Backptr

section EGraphWitness

variable {N C : Type*} [Fintype N] [DecidableEq N] [DecidableEq C]

omit [Fintype N] in
/-- Reconstruct an optimal acyclic e-graph extraction and its cost via treewidth DP
backpointers (`main.tex:205, 295, 303`). -/
noncomputable def dpOptimalExtraction (G : EGraph N C)
    (D : G.toCircuit.underlyingGraph.NiceTreeDecomposition) : Option (ℝ × (C → Option N)) :=
  (dpOptimalEval G.toCircuit D).map fun p ↦ (p.1, G.evalToExtraction p.2)

omit [DecidableEq N] [DecidableEq C] in
private theorem evalToExtraction_optimal_of_circuit_optimal [Fintype C] {G : EGraph N C}
    (hcost : ∀ u : N, 0 ≤ G.cost u) {α : EGraphCircuitVertex N C → Bool}
    (hopt : G.toCircuit.IsOptimalAcyclicEval α) :
    G.IsOptimalAcyclicExtraction (G.evalToExtraction α) ∧
      G.extractionCost (G.evalToExtraction α) = G.toCircuit.evalCost α := by
  classical
  obtain ⟨hopt_sat, hopt_acyc, _⟩ :=
    (WeightedCircuit.isOptimalAcyclicEval_iff G.toCircuit α).mp hopt
  let φ := G.evalToExtraction α
  have hφ_mem : ∀ c u, φ c = some u → G.eclass u = c ∧ α (.andGate u) = true :=
    fun c u hcu ↦ G.evalToExtraction_mem_of_eq_some α hcu
  have hclass_some : ∀ c : C, α (.orGate c) = true → (φ c).isSome := by
    intro c hc
    obtain ⟨w, hw, hwt⟩ :=
      (hopt_sat.valid.or_iff (G.toCircuit_not_isInput_orGate c)
        (G.toCircuit_gate_orGate c)).mp hc
    obtain ⟨u, rfl, huc⟩ := (G.toCircuit_adj_orGate_iff w c).mp hw
    exact (G.evalToExtraction_isSome_iff α c).mpr ⟨u, huc, hwt⟩
  have hφext : G.IsExtraction φ := by
    rw [G.isExtraction_iff]
    refine ⟨fun c u hcu ↦ (hφ_mem c u hcu).1, fun c u c' hcu hedge ↦ ?_⟩
    have hau : α (.andGate u) = true := (hφ_mem c u hcu).2
    have hvc' : α (.orGate c') = true :=
      (hopt_sat.valid.and_iff (G.toCircuit_not_isInput_andGate u)
        (G.toCircuit_gate_andGate u)).mp hau (.orGate c')
        ((G.toCircuit_adj_or_and_iff c' u).mpr hedge)
    exact EGraph.mem_extractionDom_iff.mpr (Option.isSome_iff_exists.mp (hclass_some c' hvc'))
  have hφsat : G.IsSatisfyingExtraction φ := by
    rw [G.isSatisfyingExtraction_iff]
    refine ⟨hφext, fun c hc ↦ ?_⟩
    exact EGraph.mem_extractionDom_iff.mpr
      (Option.isSome_iff_exists.mp (hclass_some c
        ((WeightedCircuit.satisfies_iff _ _).mp hopt_sat.satisfies
          (.orGate c) (G.toCircuit_mem_outputs_orGate hc))))
  have hφacyc : G.IsAcyclicExtraction φ := by
    rw [EGraph.isAcyclicExtraction_iff]
    intro c hcyc
    have hlift : ∀ a b : C, Relation.TransGen (G.selectedEdge φ) a b →
        Relation.TransGen (G.toCircuit.inducedEdge α) (.orGate b) (.orGate a) := by
      intro a b h
      induction h with
      | @single b h1 =>
        obtain ⟨u, hfu, hedge⟩ := (G.selectedEdge_iff φ).mp h1
        obtain ⟨huc, hau⟩ := hφ_mem a u hfu
        have hvc : α (.orGate a) = true :=
          (hopt_sat.valid.or_iff (G.toCircuit_not_isInput_orGate a)
            (G.toCircuit_gate_orGate a)).mpr
            ⟨.andGate u, (G.toCircuit_adj_orGate_iff _ a).mpr ⟨u, rfl, huc⟩, hau⟩
        have hadj_ba : G.toCircuit.graph.Adj (.orGate b) (.andGate u) :=
          (G.toCircuit_adj_or_and_iff b u).mpr hedge
        have hvb : α (.orGate b) = true :=
          (hopt_sat.valid.and_iff (G.toCircuit_not_isInput_andGate u)
            (G.toCircuit_gate_andGate u)).mp hau (.orGate b) hadj_ba
        exact Relation.TransGen.head
          ((WeightedCircuit.inducedEdge_iff _ _).mpr ⟨hvb, hau, hadj_ba⟩)
          (Relation.TransGen.single ((WeightedCircuit.inducedEdge_iff _ _).mpr
            ⟨hau, hvc, (G.toCircuit_adj_orGate_iff _ a).mpr ⟨u, rfl, huc⟩⟩))
      | @tail b d _ hbd ih =>
        obtain ⟨u, hfu, hedge⟩ := (G.selectedEdge_iff φ).mp hbd
        obtain ⟨huc, hau⟩ := hφ_mem b u hfu
        have hvb : α (.orGate b) = true :=
          (hopt_sat.valid.or_iff (G.toCircuit_not_isInput_orGate b)
            (G.toCircuit_gate_orGate b)).mpr
            ⟨.andGate u, (G.toCircuit_adj_orGate_iff _ b).mpr ⟨u, rfl, huc⟩, hau⟩
        have hadj_db : G.toCircuit.graph.Adj (.orGate d) (.andGate u) :=
          (G.toCircuit_adj_or_and_iff d u).mpr hedge
        have hvd : α (.orGate d) = true :=
          (hopt_sat.valid.and_iff (G.toCircuit_not_isInput_andGate u)
            (G.toCircuit_gate_andGate u)).mp hau (.orGate d) hadj_db
        exact Relation.TransGen.trans
          (Relation.TransGen.head
            ((WeightedCircuit.inducedEdge_iff _ _).mpr ⟨hvd, hau, hadj_db⟩)
            (Relation.TransGen.single ((WeightedCircuit.inducedEdge_iff _ _).mpr
              ⟨hau, hvb, (G.toCircuit_adj_orGate_iff _ b).mpr ⟨u, rfl, huc⟩⟩))) ih
    exact (WeightedCircuit.isAcyclicEval_iff _ _).mp hopt_acyc (.orGate c) (hlift c c hcyc)
  have hle_cost : G.extractionCost φ ≤ G.toCircuit.evalCost α := by
    rw [G.extractionCost_eq_sum, G.toCircuit.evalCost_eq_sum_ite]
    have hsub :
        (∑ u : N, if φ (G.eclass u) = some u then G.cost u else 0) ≤
        ∑ v ∈ Finset.univ.image (EGraphCircuitVertex.input (C := C)),
          if G.toCircuit.IsInput v ∧ α v = true then G.toCircuit.cost v else 0 := by
      rw [Finset.sum_image (fun _ _ _ _ h ↦ EGraphCircuitVertex.input.inj h)]
      refine Finset.sum_le_sum fun u _ ↦ ?_
      have hin : G.toCircuit.IsInput (.input u) := (G.toCircuit_isInput_iff _).mpr ⟨u, rfl⟩
      simp only [hin, true_and]
      by_cases hfu : φ (G.eclass u) = some u
      · have hau : α (.andGate u) = true := (hφ_mem _ u hfu).2
        have hiu : α (.input u) = true :=
          (hopt_sat.valid.and_iff (G.toCircuit_not_isInput_andGate u)
            (G.toCircuit_gate_andGate u)).mp hau (.input u) (G.toCircuit_adj_input_and u)
        simp [hfu, hiu, G.toCircuit_cost_input u]
      · simp only [hfu, ↓reduceIte]
        split_ifs
        · rw [G.toCircuit_cost_input u]
          exact hcost u
        · exact le_rfl
    refine hsub.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun v _ _ ↦ ?_)
    split_ifs with hv
    · obtain ⟨u, rfl⟩ := (G.toCircuit_isInput_iff v).mp hv.1
      rw [G.toCircuit_cost_input u]
      exact hcost u
    · exact le_rfl
  obtain ⟨ψ, hψopt, hψc⟩ :=
    (G.exists_optimalAcyclicExtraction_iff_circuit hcost).mpr ⟨α, hopt, rfl⟩
  obtain ⟨_, _, hψle⟩ := (G.isOptimalAcyclicExtraction_iff ψ).mp hψopt
  have hge_cost : G.toCircuit.evalCost α ≤ G.extractionCost φ := by
    rw [← hψc]
    exact hψle φ hφsat hφacyc
  have heq_cost : G.extractionCost φ = G.toCircuit.evalCost α := le_antisymm hle_cost hge_cost
  refine ⟨(G.isOptimalAcyclicExtraction_iff φ).mpr ⟨hφsat, hφacyc, fun χ hχsat hχacyc ↦ ?_⟩,
    heq_cost⟩
  rw [heq_cost, ← hψc]
  exact hψle χ hχsat hχacyc

/-- Exact specification of `dpOptimalExtraction`: for any finite e-graph `G` with nonnegative
node costs and any nice tree decomposition `D` of `G.toCircuit.underlyingGraph`,
`dpOptimalExtraction G D` returns `some (c, φ)` with `φ` an optimal acyclic extraction of `G`
of cost `c` whenever any acyclic satisfying extraction exists. -/
theorem dpOptimalExtraction_spec [Finite C] (G : EGraph N C) (hcost : ∀ u : N, 0 ≤ G.cost u)
    (D : G.toCircuit.underlyingGraph.NiceTreeDecomposition) :
    (dpOptimalExtraction G D).map Prod.fst = dpOptimalCost G.toCircuit D ∧
    ((dpOptimalExtraction G D).isSome ↔
      ∃ φ : C → Option N, G.IsSatisfyingExtraction φ ∧ G.IsAcyclicExtraction φ) ∧
    (∀ (c : ℝ) (φ : C → Option N), dpOptimalExtraction G D = some (c, φ) →
      G.IsOptimalAcyclicExtraction φ ∧ G.extractionCost φ = c) := by
  have _ : Fintype C := Fintype.ofFinite C
  have hspec := dpOptimalEval_spec D
  refine ⟨?_, ?_, ?_⟩
  · unfold dpOptimalExtraction
    rw [← hspec.1]
    cases dpOptimalEval G.toCircuit D <;> rfl
  · have hsome : (dpOptimalExtraction G D).isSome ↔ (dpOptimalEval G.toCircuit D).isSome := by
      unfold dpOptimalExtraction
      cases dpOptimalEval G.toCircuit D <;> simp
    rw [hsome, hspec.2.1]
    constructor
    · rintro ⟨α, hsat, hacyc⟩
      obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp (hspec.2.1.mpr ⟨α, hsat, hacyc⟩)
      obtain ⟨hφsat, hφacyc, _⟩ := (G.isOptimalAcyclicExtraction_iff _).mp
        (evalToExtraction_optimal_of_circuit_optimal hcost (hspec.2.2 c.1 c.2 hc).1).1
      exact ⟨G.evalToExtraction c.2, hφsat, hφacyc⟩
    · rintro ⟨φ, hφsat, hφacyc⟩
      obtain ⟨A, _, hAmin⟩ := EGraph.exists_minimalSatisfyingExtraction_le hφsat
      let φ' := EGraph.extractionRestrict φ A
      have hφ'acyc : G.IsAcyclicExtraction φ' :=
        hφacyc.mono fun _ _ h ↦ (EGraph.extractionRestrict_eq_some_iff.mp h).2
      have hAmin_sat := ((G.isMinimalSatisfyingExtraction_iff φ').mp hAmin).1
      have hAmin_ext := ((G.isSatisfyingExtraction_iff φ').mp hAmin_sat).1
      exact ⟨G.extractionToEval φ',
        (G.extractionToEval_minimalSatisfying hAmin).satisfying,
        (G.extractionToEval_acyclic_iff hAmin_ext).mpr hφ'acyc⟩
  · intro c φ hdp
    unfold dpOptimalExtraction at hdp
    cases hev : dpOptimalEval G.toCircuit D with
    | none => simp [hev] at hdp
    | some p =>
      simp only [hev, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hdp
      obtain ⟨rfl, rfl⟩ := hdp
      obtain ⟨hopt, hcost_eq⟩ := hspec.2.2 p.1 p.2 hev
      obtain ⟨hφopt, hφcost⟩ := evalToExtraction_optimal_of_circuit_optimal hcost hopt
      exact ⟨hφopt, hφcost.trans hcost_eq⟩

/-- **End-to-End Witness Theorem (Sections 2–3)**: for any finite e-graph `G` with nonnegative
node costs, there exists a nice tree decomposition `D` of its circuit's underlying graph of width
`w ≤ treewidth` and size at most `(3 * w + 5) * (|V| + 1)`, with at most
`2 ^ ((w + 1) ^ 2 + 2 * (w + 1))` summaries per bag, such that `dpOptimalExtraction G D`
computes both the optimal acyclic extraction cost and a concrete optimal acyclic extraction `φ`
via DP backpointers. -/
theorem egraph_optimal_extraction_witness_via_treewidth [Fintype C] (G : EGraph N C)
    (hcost : ∀ u : N, 0 ≤ G.cost u) :
    ∃ D : G.toCircuit.underlyingGraph.NiceTreeDecomposition,
      D.width ≤ G.toCircuit.underlyingGraph.treewidth ∧
      D.size ≤ (3 * G.toCircuit.underlyingGraph.treewidth + 5) *
        (Fintype.card (EGraphCircuitVertex N C) + 1) ∧
      (∀ X : Finset (EGraphCircuitVertex N C), X.card ≤ D.width + 1 →
        Fintype.card (BagSummary X) ≤ 2 ^ ((D.width + 1) ^ 2 + 2 * (D.width + 1))) ∧
      ((dpOptimalExtraction G D).isSome ↔
        ∃ φ : C → Option N, G.IsSatisfyingExtraction φ ∧ G.IsAcyclicExtraction φ) ∧
      (∀ (c : ℝ) (φ : C → Option N), dpOptimalExtraction G D = some (c, φ) →
        G.IsOptimalAcyclicExtraction φ ∧ G.extractionCost φ = c) := by
  obtain ⟨D, hDw, hDs⟩ := G.toCircuit.exists_niceTreeDecomposition_of_treewidth
  have hspec := dpOptimalExtraction_spec G hcost D
  exact ⟨D, hDw, hDs, fun _ hX ↦ card_bagSummary_le hX, hspec.2.1, hspec.2.2⟩

end EGraphWitness

end Papers.arxiv_2408_17042
