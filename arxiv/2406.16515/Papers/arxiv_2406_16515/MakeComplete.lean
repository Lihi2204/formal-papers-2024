module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kuldeep S. Meel, Alexis de Colnet, "An
   FPRAS for Model Counting for Non-Deterministic Read-Once Branching Programs",
   arXiv:2406.16515, https://arxiv.org/abs/2406.16515. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_16515.NormalizeBuilder
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Normalization of nFBDDs (`makeComplete`, Lemma 1)

Formalizes Lemma 1 (`lemma:makeComplete`, `main.tex:170-181`) of Meel and de Colnet
(`arXiv:2406.16515`): every satisfiable nFBDD `B` over `n ≥ 1` variables can be transformed into an
equivalent `1`-complete, `0`-reduced, alternating nFBDD of size `O(n |B|²)` in time `O(n |B|²)`.

## Main definitions

* `Papers.arxiv_2406_16515.NBDD.makeComplete`: constructs an equivalent `NormalNFBDD n` from any
  satisfiable free `NBDD n` (`n ≥ 1`).
* `Papers.arxiv_2406_16515.NBDD.makeCompleteSteps`: operation count of the four-stage
  normalization procedure (`0`-reduction, `∨`-flattening, `1`-completion, alternation).

## Main results

* `Papers.arxiv_2406_16515.NBDD.eval_makeComplete`: `makeComplete` preserves the Boolean function
  computed by `B`.
* `Papers.arxiv_2406_16515.NBDD.modelCount_makeComplete`: `makeComplete` preserves `|B⁻¹(1)|`.
* `Papers.arxiv_2406_16515.NBDD.size_makeComplete_le`: `|makeComplete B| ≤ 18 * n * (|B| + 1)²`
  (explicit `O(n |B|²)` edge bound).
* `Papers.arxiv_2406_16515.NBDD.makeCompleteSteps_le`: explicit `O(n |B|²)` time bound.
-/

public section

namespace Papers.arxiv_2406_16515

open Finset

namespace NBDD

open RawDAG

variable {n : ℕ}

/-! ### Pure bottom-up compilation into `RawDAG n` -/

private def compileDecChild (B : NBDD n) (G : RawDAG n) (nodeMap : Fin B.numNodes → ℕ)
    (q : Fin B.numNodes) (Vsub : Finset (Fin n)) : RawDAG n × ℕ :=
  if B.isLive q = true then
    let u := nodeMap q
    let miss : List (Fin n) := (Vsub \ G.varAt u).sort (· ≤ ·)
    G.ensureOrAndPad u miss
  else
    (G, 0)

private def compilePrefix (B : NBDD n) : ℕ → RawDAG n × (Fin B.numNodes → ℕ)
  | 0 => (RawDAG.init n, fun _ => 0)
  | k + 1 =>
    let st := compilePrefix B k
    if hk : k < B.numNodes then
      let v : Fin B.numNodes := ⟨k, hk⟩
      if v ∈ B.reachableSet ∧ B.isLive v = true then
        if B.orHitsOne v = true then
          (st.1, Function.update st.2 v 1)
        else
          match B.kind v with
          | .sink0 => st
          | .sink1 => st
          | .decision x q1 q0 =>
            let V1 : Finset (Fin n) := if B.isLive q1 = true then st.1.varAt (st.2 q1) else ∅
            let V0 : Finset (Fin n) := if B.isLive q0 = true then st.1.varAt (st.2 q0) else ∅
            let Vsub : Finset (Fin n) := V1 ∪ V0
            let r1 := compileDecChild B st.1 st.2 q1 Vsub
            let r0 := compileDecChild B r1.1 st.2 q0 Vsub
            let dIdx := r0.1.nodes.length
            (r0.1.pushDecision x r1.2 r0.2 Vsub, Function.update st.2 v dIdx)
          | .orNode _ =>
            let ds := B.orDecChildren v
            let mappedDs := ds.map st.2
            let V : Finset (Fin n) := mappedDs.foldr (fun u acc => st.1.varAt u ∪ acc) ∅
            let rPad := st.1.padDecisionList V mappedDs
            let oIdx := rPad.1.nodes.length
            (rPad.1.pushOr rPad.2 V, Function.update st.2 v oIdx)
      else st
    else st

/-! ### Invariant proofs for `compileDecChild` and `compilePrefix` -/

private structure CompileInv (B : NBDD n) (k : ℕ) (G : RawDAG n)
    (nodeMap : Fin B.numNodes → ℕ) : Prop where
  valid : G.IsValid
  mapped_ok : ∀ v : Fin B.numNodes, v.val < k → v ∈ B.reachableSet → B.isLive v = true →
    nodeMap v < G.nodes.length ∧
    nodeMap v ≠ 0 ∧
    ((B.kind v).isDecision = true → (G.kindAt (nodeMap v)).isDecision = true) ∧
    G.varAt (nodeMap v) ⊆ B.var v ∧
    (∀ α, G.evalRaw (nodeMap v) α = B.evalNode v α)
  edge_bound : G.edgeCount ≤
    (Finset.univ.filter fun v : Fin B.numNodes =>
      v.val < k ∧ v ∈ B.reachableSet ∧ B.isLive v = true).card *
      ((B.size + 1) * (3 * n + 1) + 6 * n + 4)

private theorem compileDecChild_spec (B : NBDD n) (hfree : B.IsFree) {k : ℕ}
    {G0 G : RawDAG n} {nodeMap : Fin B.numNodes → ℕ}
    (hInv : CompileInv B k G0 nodeMap) (hG : G.IsValid) (hExt : G0.Extends G)
    (q : Fin B.numNodes) (hq_lt : q.val < k) (hq_reach : q ∈ B.reachableSet)
    (Vsub : Finset (Fin n))
    (hV_sub : B.isLive q = true → G0.varAt (nodeMap q) ⊆ Vsub) :
    let res := compileDecChild B G nodeMap q Vsub
    res.1.IsValid ∧ G.Extends res.1 ∧ res.2 < res.1.nodes.length ∧
    (res.2 = 0 ↔ B.isLive q = false) ∧
    ((res.1.kindAt res.2).isOr = true ∨ (res.1.kindAt res.2).isSink = true) ∧
    (res.2 ≠ 0 → res.1.varAt res.2 = Vsub) ∧
    (∀ α, res.1.evalRaw res.2 α = B.evalNode q α) ∧
    res.1.edgeCount ≤ G.edgeCount + 3 * n + 1 := by
  dsimp only [compileDecChild]
  split_ifs with hl
  · obtain ⟨hu0, hu_ne0, _, _, hu_eval⟩ := hInv.mapped_ok q hq_lt hq_reach hl
    have hu : nodeMap q < G.nodes.length := hu0.trans_le hExt.len_le
    have hV_sub' : G.varAt (nodeMap q) ⊆ Vsub := by
      rw [hExt.varAt_eq (nodeMap q) hu0]; exact hV_sub hl
    let miss : List (Fin n) := (Vsub \ G.varAt (nodeMap q)).sort (· ≤ ·)
    have hnodup : miss.Nodup := Finset.sort_nodup _ _
    have hmem : ∀ y, y ∈ miss ↔ y ∈ Vsub \ G.varAt (nodeMap q) := fun y => Finset.mem_sort _
    have hdisj : ∀ y ∈ miss, y ∉ G.varAt (nodeMap q) :=
      fun y hy => (Finset.mem_sdiff.mp ((hmem y).mp hy)).2
    have hlen : miss.length ≤ n := by
      rw [Finset.length_sort]
      simpa [Fintype.card_fin] using Finset.card_le_univ (Vsub \ G.varAt (nodeMap q))
    obtain ⟨hGv, hExtR, hltR, hne0R, haltR, hvarR, hevalR, hedgeR⟩ :=
      ensureOrAndPad_spec G (nodeMap q) miss hG hu hu_ne0 hnodup hdisj
    refine ⟨hGv, hExtR, hltR,
      ⟨fun h0 => absurd h0 hne0R, fun hf => by rw [hl] at hf; cases hf⟩,
      haltR, fun _ => ?_, fun α => ?_, ?_⟩
    · rw [hvarR]
      ext y
      simp only [Finset.mem_union, List.mem_toFinset, hmem, Finset.mem_sdiff]
      constructor
      · rintro (hy | ⟨hyV, _⟩)
        · exact hV_sub' hy
        · exact hyV
      · intro hyV
        by_cases hyu : y ∈ G.varAt (nodeMap q)
        · exact Or.inl hyu
        · exact Or.inr ⟨hyV, hyu⟩
    · rw [hevalR α, hExt.evalRaw_eq hInv.valid hG (nodeMap q) hu0 α, hu_eval α]
    · exact hedgeR.trans (by omega)
  · have hdead : B.isLive q = false := Bool.eq_false_iff.mpr hl
    refine ⟨hG, Extends.refl G, by change 0 < G.nodes.length; have := hG.two_le; omega,
      ⟨fun _ => hdead, fun _ => rfl⟩,
      Or.inr (by rw [hG.h0]; rfl),
      fun h => absurd rfl h,
      fun α => by rw [evalRaw_zero hG, B.evalNode_eq_false_of_not_isLive hfree hdead α],
      by change G.edgeCount ≤ G.edgeCount + 3 * n + 1; omega⟩

private theorem mem_foldr_union_iff {α β : Type*} [DecidableEq β]
    (l : List α) (f : α → Finset β) (x : β) :
    x ∈ l.foldr (fun u acc => f u ∪ acc) ∅ ↔ ∃ u ∈ l, x ∈ f u := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldr_cons, Finset.mem_union, ih, List.mem_cons]
    constructor
    · rintro (h | ⟨u, hu, hx⟩)
      · exact ⟨a, Or.inl rfl, h⟩
      · exact ⟨u, Or.inr hu, hx⟩
    · rintro ⟨u, rfl | hu, hx⟩
      · exact Or.inl hx
      · exact Or.inr ⟨u, hu, hx⟩

private theorem compilePrefix_inv (B : NBDD n) (hfree : B.IsFree) :
    ∀ k ≤ B.numNodes, CompileInv B k (compilePrefix B k).1 (compilePrefix B k).2
  | 0, _ =>
    ⟨isValid_init n, fun _ hv => absurd hv (Nat.not_lt_zero _), by simp [compilePrefix]⟩
  | k + 1, hk => by
    have hlt : k < B.numNodes := hk
    have hInv := compilePrefix_inv B hfree k (Nat.le_of_succ_le hk)
    change CompileInv B (k + 1) (compilePrefix B (k + 1)).1 (compilePrefix B (k + 1)).2
    simp only [compilePrefix, hlt, ↓reduceDIte]
    set st := compilePrefix B k
    set v : Fin B.numNodes := ⟨k, hlt⟩
    split_ifs with hcond h1
    · obtain ⟨hv_reach, hv_live⟩ := hcond
      have hcard_succ :
          (Finset.univ.filter fun u : Fin B.numNodes =>
            u.val < k + 1 ∧ u ∈ B.reachableSet ∧ B.isLive u = true).card =
          (Finset.univ.filter fun u : Fin B.numNodes =>
            u.val < k ∧ u ∈ B.reachableSet ∧ B.isLive u = true).card + 1 := by
        have hEq :
            (Finset.univ.filter fun u : Fin B.numNodes =>
              u.val < k + 1 ∧ u ∈ B.reachableSet ∧ B.isLive u = true) =
            insert v (Finset.univ.filter fun u : Fin B.numNodes =>
              u.val < k ∧ u ∈ B.reachableSet ∧ B.isLive u = true) := by
          ext u
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · rintro ⟨hu, hr, hl⟩
            by_cases hu' : u.val < k
            · exact Or.inr ⟨hu', hr, hl⟩
            · left; ext; simp only [v]; omega
          · rintro (rfl | ⟨hu', hr, hl⟩)
            · exact ⟨Nat.lt_succ_self k, hv_reach, hv_live⟩
            · exact ⟨Nat.lt_succ_of_lt hu', hr, hl⟩
        rw [hEq, Finset.card_insert_of_notMem]
        simp [v]
      refine ⟨hInv.valid, fun u hu hru hlu => ?_, ?_⟩
      · by_cases huv : u = v
        · subst huv
          simp only [Function.update_self]
          refine ⟨by have := hInv.valid.two_le; omega, by omega, ?_, ?_, ?_⟩
          · intro hdec
            cases hkv : B.kind v with
            | decision x q1 q0 => rw [B.orHitsOne_decision hkv] at h1; cases h1
            | sink0 => simp [hkv] at hdec
            | sink1 => simp [hkv] at hdec
            | orNode _ => simp [hkv] at hdec
          · rw [hInv.valid.var1]; exact Finset.empty_subset _
          · intro α; rw [evalRaw_one hInv.valid, B.evalNode_eq_true_of_orHitsOne v h1 α]
        · simp only [Function.update_of_ne huv]
          have hu' : u.val < k := by
            have hne : u.val ≠ k := fun h => huv (Fin.ext h)
            omega
          exact hInv.mapped_ok u hu' hru hlu
      · change st.1.edgeCount ≤ _
        rw [hcard_succ, Nat.succ_mul]
        have := hInv.edge_bound
        omega
    · obtain ⟨hv_reach, hv_live⟩ := hcond
      have hno1 : B.orHitsOne v = false := Bool.eq_false_iff.mpr h1
      have hcard_succ :
          (Finset.univ.filter fun u : Fin B.numNodes =>
            u.val < k + 1 ∧ u ∈ B.reachableSet ∧ B.isLive u = true).card =
          (Finset.univ.filter fun u : Fin B.numNodes =>
            u.val < k ∧ u ∈ B.reachableSet ∧ B.isLive u = true).card + 1 := by
        have hEq :
            (Finset.univ.filter fun u : Fin B.numNodes =>
              u.val < k + 1 ∧ u ∈ B.reachableSet ∧ B.isLive u = true) =
            insert v (Finset.univ.filter fun u : Fin B.numNodes =>
              u.val < k ∧ u ∈ B.reachableSet ∧ B.isLive u = true) := by
          ext u
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · rintro ⟨hu, hr, hl⟩
            by_cases hu' : u.val < k
            · exact Or.inr ⟨hu', hr, hl⟩
            · left; ext; simp only [v]; omega
          · rintro (rfl | ⟨hu', hr, hl⟩)
            · exact ⟨Nat.lt_succ_self k, hv_reach, hv_live⟩
            · exact ⟨Nat.lt_succ_of_lt hu', hr, hl⟩
        rw [hEq, Finset.card_insert_of_notMem]
        simp [v]
      cases hkv : B.kind v with
      | sink0 =>
        exfalso
        have := (B.sink0_iff v).mp hkv
        rw [this, B.isLive_zeroSink] at hv_live
        cases hv_live
      | sink1 =>
        exfalso
        have := (B.sink1_iff v).mp hkv
        rw [this, B.orHitsOne_oneSink] at hno1
        cases hno1
      | decision x q1 q0 =>
        have hq1_lt : q1.val < k := B.isDag v q1 (by rw [hkv]; simp)
        have hq0_lt : q0.val < k := B.isDag v q0 (by rw [hkv]; simp)
        have hq1_reach : q1 ∈ B.reachableSet :=
          B.mem_reachableSet_of_child hv_reach (by rw [hkv]; simp)
        have hq0_reach : q0 ∈ B.reachableSet :=
          B.mem_reachableSet_of_child hv_reach (by rw [hkv]; simp)
        have hlive_or : B.isLive q1 = true ∨ B.isLive q0 = true := by
          rw [B.isLive_decision hkv, Bool.or_eq_true] at hv_live
          exact hv_live
        have ⟨hx1, hx0⟩ := hfree v x q1 q0 hkv
        let V1 : Finset (Fin n) := if B.isLive q1 = true then st.1.varAt (st.2 q1) else ∅
        let V0 : Finset (Fin n) := if B.isLive q0 = true then st.1.varAt (st.2 q0) else ∅
        let Vsub : Finset (Fin n) := V1 ∪ V0
        have hV1_sub : V1 ⊆ B.var q1 := by
          dsimp only [V1]; split_ifs with hl1
          · exact (hInv.mapped_ok q1 hq1_lt hq1_reach hl1).2.2.2.1
          · exact Finset.empty_subset _
        have hV0_sub : V0 ⊆ B.var q0 := by
          dsimp only [V0]; split_ifs with hl0
          · exact (hInv.mapped_ok q0 hq0_lt hq0_reach hl0).2.2.2.1
          · exact Finset.empty_subset _
        have hxVsub : x ∉ Vsub := by
          intro hx
          rcases Finset.mem_union.mp hx with hx' | hx'
          · exact hx1 (hV1_sub hx')
          · exact hx0 (hV0_sub hx')
        let r1 := compileDecChild B st.1 st.2 q1 Vsub
        obtain ⟨hG1, hExt1, hlt1, hz1, halt1, hvar1, heval1, hedge1⟩ :=
          compileDecChild_spec B hfree hInv hInv.valid (Extends.refl _) q1 hq1_lt hq1_reach Vsub
            (fun hl1 => by
              have : st.1.varAt (st.2 q1) = V1 := by simp only [V1, hl1, ↓reduceIte]
              rw [this]; exact Finset.subset_union_left)
        let r0 := compileDecChild B r1.1 st.2 q0 Vsub
        obtain ⟨hG0, hExt0, hlt0, hz0, halt0, hvar0, heval0, hedge0⟩ :=
          compileDecChild_spec B hfree hInv hG1 hExt1 q0 hq0_lt hq0_reach Vsub
            (fun hl0 => by
              have : st.1.varAt (st.2 q0) = V0 := by simp only [V0, hl0, ↓reduceIte]
              rw [this]; exact Finset.subset_union_right)
        have hc1_G0 : r1.2 < r0.1.nodes.length := hlt1.trans_le hExt0.len_le
        have hne_c : ¬(r1.2 = 0 ∧ r0.2 = 0) := by
          rintro ⟨h1z, h0z⟩
          have hf1 := hz1.mp h1z
          have hf0 := hz0.mp h0z
          rcases hlive_or with hl | hl <;> simp [hf1, hf0] at hl
        have halt1_G0 : (r0.1.kindAt r1.2).isOr = true ∨ (r0.1.kindAt r1.2).isSink = true := by
          rw [hExt0.kindAt_eq r1.2 hlt1]; exact halt1
        have hV1_G0 : r1.2 ≠ 0 → r0.1.varAt r1.2 = Vsub := by
          intro hne1; rw [hExt0.varAt_eq r1.2 hlt1]; exact hvar1 hne1
        let dIdx := r0.1.nodes.length
        let G3 := r0.1.pushDecision x r1.2 r0.2 Vsub
        obtain ⟨hExt3, hlen3, hd_kind, hd_var, hd_edge⟩ :=
          pushDecision_props hG0 x r1.2 r0.2 Vsub
        have hG3 : G3.IsValid :=
          isValid_pushDecision hG0 x r1.2 r0.2 hc1_G0 hlt0 hne_c halt1_G0 halt0
            Vsub hxVsub hV1_G0 hvar0
        have hExtAll : st.1.Extends G3 := (hExt1.trans hExt0).trans hExt3
        have hd_lt : dIdx < G3.nodes.length := by
          change r0.1.nodes.length < (r0.1.pushDecision x r1.2 r0.2 Vsub).nodes.length
          rw [hlen3]; exact Nat.lt_succ_self _
        refine ⟨hG3, fun u hu hru hlu => ?_, ?_⟩
        · by_cases huv : u = v
          · subst huv
            simp only [Function.update_self]
            have hd_ne0 : dIdx ≠ 0 := by
              have : 2 ≤ r0.1.nodes.length := hG0.two_le
              change r0.1.nodes.length ≠ 0
              omega
            refine ⟨hd_lt, hd_ne0,
              fun _ => by rw [hd_kind]; rfl, ?_, ?_⟩
            · rw [hd_var, B.var_decision hkv]
              exact Finset.insert_subset_insert x (Finset.union_subset_union hV1_sub hV0_sub)
            · intro α
              rw [evalRaw_decision hG3 hd_lt hd_kind, hExt3.evalRaw_eq hG0 hG3 r1.2 hc1_G0 α,
                hExt0.evalRaw_eq hG1 hG0 r1.2 hlt1 α, heval1 α,
                hExt3.evalRaw_eq hG0 hG3 r0.2 hlt0 α, heval0 α, B.evalNode_decision hkv α]
          · simp only [Function.update_of_ne huv]
            have hu' : u.val < k := by
              have hne : u.val ≠ k := fun h => huv (Fin.ext h)
              omega
            obtain ⟨hu_lt, hu0, hudec, huvar, hueval⟩ := hInv.mapped_ok u hu' hru hlu
            refine ⟨hu_lt.trans_le hExtAll.len_le, hu0, ?_, ?_, ?_⟩
            · intro hdu; rw [hExtAll.kindAt_eq _ hu_lt]; exact hudec hdu
            · rw [hExtAll.varAt_eq _ hu_lt]; exact huvar
            · intro α; rw [hExtAll.evalRaw_eq hInv.valid hG3 _ hu_lt α, hueval α]
        · change G3.edgeCount ≤ _
          have hest : st.1.edgeCount ≤ _ := hInv.edge_bound
          have hG3e : G3.edgeCount = r0.1.edgeCount + 2 := hd_edge
          have hr0e : r0.1.edgeCount ≤ r1.1.edgeCount + 3 * n + 1 := hedge0
          have hr1e : r1.1.edgeCount ≤ st.1.edgeCount + 3 * n + 1 := hedge1
          rw [hcard_succ, Nat.succ_mul]
          omega
      | orNode cs =>
        let ds := B.orDecChildren v
        have ⟨hds_ne, hds_eval⟩ := B.orDecChildren_eval_and_nonempty hfree v hv_live hno1
        have hds_spec : ∀ d ∈ ds, d.val < k ∧ d ∈ B.reachableSet ∧ B.isLive d = true ∧
            (B.kind d).isDecision = true ∧ B.var d ⊆ B.var v := fun d hd => by
          have hdesc := B.mem_descendants_of_mem_orDecChildren_orNode hkv hd
          have hlt_d : d.val < k := B.lt_of_mem_descendants hdesc
          have hreach : d ∈ B.reachableSet :=
            B.mem_reachableSet_of_descendant hv_reach hdesc
          obtain ⟨hl, hdec, _, hvar⟩ := B.mem_orDecChildren_spec v d hd
          exact ⟨hlt_d, hreach, hl, hdec, hvar⟩
        let mappedDs : List ℕ := ds.map st.2
        have hmds_bound : ∀ u ∈ mappedDs, u < st.1.nodes.length := by
          intro u hu
          obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hu
          obtain ⟨hlt_d, hreach, hl, _, _⟩ := hds_spec d hd
          exact (hInv.mapped_ok d hlt_d hreach hl).1
        have hmds_dec : ∀ u ∈ mappedDs, (st.1.kindAt u).isDecision = true := by
          intro u hu
          obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hu
          obtain ⟨hlt_d, hreach, hl, hdec, _⟩ := hds_spec d hd
          exact (hInv.mapped_ok d hlt_d hreach hl).2.2.1 hdec
        let V : Finset (Fin n) := mappedDs.foldr (fun u acc => st.1.varAt u ∪ acc) ∅
        have hV_sub_m : ∀ u ∈ mappedDs, st.1.varAt u ⊆ V := fun u hu x hx =>
          (mem_foldr_union_iff mappedDs st.1.varAt x).mpr ⟨u, hu, hx⟩
        have hV_sub_B : V ⊆ B.var v := by
          intro x hx
          obtain ⟨u, hu, hxu⟩ := (mem_foldr_union_iff mappedDs st.1.varAt x).mp hx
          obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hu
          obtain ⟨hlt_d, hreach, hl, _, hvar⟩ := hds_spec d hd
          exact hvar ((hInv.mapped_ok d hlt_d hreach hl).2.2.2.1 hxu)
        let rPad := st.1.padDecisionList V mappedDs
        obtain ⟨hGpad, hExtPad, hlenPad, hboundPad, hdecPad, hvarPad, hevalPad, hedgePad⟩ :=
          padDecisionList_spec mappedDs st.1 V hInv.valid hmds_bound hmds_dec hV_sub_m
        have hcs1_ne : rPad.2 ≠ [] := by
          intro he
          have hm0 : mappedDs.length = 0 := by rw [← hlenPad, he]; rfl
          have hd0 : ds.length = 0 := by simpa [mappedDs] using hm0
          exact hds_ne (List.length_eq_zero_iff.mp hd0)
        let oIdx := rPad.1.nodes.length
        let G2 := rPad.1.pushOr rPad.2 V
        obtain ⟨hExt2, hlen2, ho_kind, ho_var, ho_edge⟩ := pushOr_props hGpad rPad.2 V
        have hG2 : G2.IsValid :=
          isValid_pushOr hGpad rPad.2 hcs1_ne hboundPad hdecPad V hvarPad
        have hExtAll : st.1.Extends G2 := hExtPad.trans hExt2
        have ho_lt : oIdx < G2.nodes.length := by
          change rPad.1.nodes.length < (rPad.1.pushOr rPad.2 V).nodes.length
          rw [hlen2]; exact Nat.lt_succ_self _
        refine ⟨hG2, fun u hu hru hlu => ?_, ?_⟩
        · by_cases huv : u = v
          · subst huv
            simp only [Function.update_self]
            have ho_ne0 : oIdx ≠ 0 := by
              have : 2 ≤ rPad.1.nodes.length := hGpad.two_le
              change rPad.1.nodes.length ≠ 0
              omega
            refine ⟨ho_lt, ho_ne0,
              fun hdec => by simp [hkv] at hdec,
              by rw [ho_var]; exact hV_sub_B, ?_⟩
            intro α
            rw [evalRaw_orNode hG2 ho_lt ho_kind, hds_eval α]
            apply Bool.eq_iff_iff.mpr
            rw [List.any_eq_true, List.any_eq_true]
            constructor
            · rintro ⟨c, hc, hcev⟩
              rw [hExt2.evalRaw_eq hGpad hG2 c (hboundPad c hc) α] at hcev
              obtain ⟨y, hy, hyev⟩ := (hevalPad α).mpr ⟨c, hc, hcev⟩
              obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hy
              obtain ⟨hlt_d, hreach, hl, _, _⟩ := hds_spec d hd
              rw [(hInv.mapped_ok d hlt_d hreach hl).2.2.2.2 α] at hyev
              exact ⟨d, hd, hyev⟩
            · rintro ⟨d, hd, hdev⟩
              obtain ⟨hlt_d, hreach, hl, _, _⟩ := hds_spec d hd
              have hyev : st.1.evalRaw (st.2 d) α = true := by
                rw [(hInv.mapped_ok d hlt_d hreach hl).2.2.2.2 α]; exact hdev
              obtain ⟨c, hc, hcev⟩ := (hevalPad α).mp
                ⟨st.2 d, List.mem_map.mpr ⟨d, hd, rfl⟩, hyev⟩
              exact ⟨c, hc, by rw [hExt2.evalRaw_eq hGpad hG2 c (hboundPad c hc) α, hcev]⟩
          · simp only [Function.update_of_ne huv]
            have hu' : u.val < k := by
              have hne : u.val ≠ k := fun h => huv (Fin.ext h)
              omega
            obtain ⟨hu_lt, hu0, hudec, huvar, hueval⟩ := hInv.mapped_ok u hu' hru hlu
            refine ⟨hu_lt.trans_le hExtAll.len_le, hu0, ?_, ?_, ?_⟩
            · intro hdu; rw [hExtAll.kindAt_eq _ hu_lt]; exact hudec hdu
            · rw [hExtAll.varAt_eq _ hu_lt]; exact huvar
            · intro α; rw [hExtAll.evalRaw_eq hInv.valid hG2 _ hu_lt α, hueval α]
        · change G2.edgeCount ≤ _
          have hds_len : ds.length ≤ B.size + 1 :=
            (B.length_orDecChildren_le hkv hv_reach).trans B.card_reachableSet_le_size_add_one
          have hmlen : mappedDs.length = ds.length := List.length_map _
          have hest : st.1.edgeCount ≤ _ := hInv.edge_bound
          have hG2e : G2.edgeCount = rPad.1.edgeCount + rPad.2.length := ho_edge
          have hrpe : rPad.1.edgeCount ≤ st.1.edgeCount + 3 * n * mappedDs.length := hedgePad
          have hrplen : rPad.2.length = mappedDs.length := hlenPad
          rw [hcard_succ, Nat.succ_mul]
          have hmul : (3 * n + 1) * ds.length ≤ (3 * n + 1) * (B.size + 1) :=
            Nat.mul_le_mul_left _ hds_len
          calc G2.edgeCount
              = rPad.1.edgeCount + rPad.2.length := hG2e
            _ ≤ st.1.edgeCount + 3 * n * ds.length + ds.length := by
                rw [hrplen]; rw [hmlen] at hrpe ⊢; omega
            _ = st.1.edgeCount + (3 * n + 1) * ds.length := by ring
            _ ≤ st.1.edgeCount + (3 * n + 1) * (B.size + 1) := by omega
            _ ≤ _ := by
                have : (3 * n + 1) * (B.size + 1) = (B.size + 1) * (3 * n + 1) := Nat.mul_comm _ _
                omega
    · have hcard_eq :
          (Finset.univ.filter fun u : Fin B.numNodes =>
            u.val < k + 1 ∧ u ∈ B.reachableSet ∧ B.isLive u = true).card =
          (Finset.univ.filter fun u : Fin B.numNodes =>
            u.val < k ∧ u ∈ B.reachableSet ∧ B.isLive u = true).card := by
        congr 1
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hu, hr, hl⟩
          refine ⟨?_, hr, hl⟩
          by_contra hge
          have heq : u = v := Fin.ext (by simp only [v]; omega)
          subst heq
          exact hcond ⟨hr, hl⟩
        · rintro ⟨hu, hr, hl⟩
          exact ⟨Nat.lt_succ_of_lt hu, hr, hl⟩
      refine ⟨hInv.valid, fun u hu hru hlu => ?_, by rw [hcard_eq]; exact hInv.edge_bound⟩
      have hu' : u.val < k := by
        by_contra hge
        have heq : u = v := Fin.ext (by simp only [v]; omega)
        subst heq
        exact hcond ⟨hru, hlu⟩
      exact hInv.mapped_ok u hu' hru hlu

/-! ### Sealing a valid `RawDAG` into a `NormalNFBDD n` -/

private def toNormalNFBDD (G : RawDAG n) (hG : G.IsValid) (hn : 0 < n) (src : ℕ)
    (hsrc : src < G.nodes.length) (hsrcOr : (G.kindAt src).isOr = true)
    (hsrcVar : G.varAt src = Finset.univ) : NormalNFBDD n :=
  let kindFn : Fin G.nodes.length → NodeKind n G.nodes.length := fun v =>
    match hk : G.kindAt v.val with
    | .sink0 => .sink0
    | .sink1 => .sink1
    | .decision x q1 q0 =>
      have h1 : q1 < v.val := hG.isDag v.val v.isLt q1 (by rw [hk]; simp)
      have h0 : q0 < v.val := hG.isDag v.val v.isLt q0 (by rw [hk]; simp)
      .decision x ⟨q1, h1.trans v.isLt⟩ ⟨q0, h0.trans v.isLt⟩
    | .orNode cs =>
      .orNode (cs.attach.map fun ⟨c, hc⟩ =>
        have hlt : c < v.val := hG.isDag v.val v.isLt c (by rw [hk]; exact hc)
        ⟨c, hlt.trans v.isLt⟩)
  let nbdd : NBDD n :=
    { numNodes := G.nodes.length
      source := ⟨src, hsrc⟩
      zeroSink := ⟨0, by have := hG.two_le; omega⟩
      oneSink := ⟨1, by have := hG.two_le; omega⟩
      kind := kindFn
      isDag := by
        intro v c hc
        dsimp only [kindFn] at hc
        split at hc <;> rename_i hk
        · simp at hc
        · simp at hc
        · rename_i x q1 q0
          simp only [NodeKind.children_decision, List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl
          · exact hG.isDag v.val v.isLt q1 (by rw [hk]; simp)
          · exact hG.isDag v.val v.isLt q0 (by rw [hk]; simp)
        · rename_i cs
          simp only [NodeKind.children_orNode, List.mem_map] at hc
          obtain ⟨⟨d, hd⟩, -, rfl⟩ := hc
          exact hG.isDag v.val v.isLt d (by rw [hk]; exact hd)
      sink0_iff := by
        intro v
        dsimp only [kindFn]
        split <;> rename_i hk
        · simp only [true_iff]; exact Fin.ext ((hG.sink0_only v.val v.isLt).mp hk)
        · simp only [reduceCtorEq, false_iff]
          intro h; have hv0 : v.val = 0 := congrArg Fin.val h
          have : G.kindAt v.val = .sink0 := (hG.sink0_only v.val v.isLt).mpr hv0
          rw [this] at hk; cases hk
        · simp only [reduceCtorEq, false_iff]
          intro h; have hv0 : v.val = 0 := congrArg Fin.val h
          have : G.kindAt v.val = .sink0 := (hG.sink0_only v.val v.isLt).mpr hv0
          rw [this] at hk; cases hk
        · simp only [reduceCtorEq, false_iff]
          intro h; have hv0 : v.val = 0 := congrArg Fin.val h
          have : G.kindAt v.val = .sink0 := (hG.sink0_only v.val v.isLt).mpr hv0
          rw [this] at hk; cases hk
      sink1_iff := by
        intro v
        dsimp only [kindFn]
        split <;> rename_i hk
        · simp only [reduceCtorEq, false_iff]
          intro h; have hv1 : v.val = 1 := congrArg Fin.val h
          have : G.kindAt v.val = .sink1 := (hG.sink1_only v.val v.isLt).mpr hv1
          rw [this] at hk; cases hk
        · simp only [true_iff]; exact Fin.ext ((hG.sink1_only v.val v.isLt).mp hk)
        · simp only [reduceCtorEq, false_iff]
          intro h; have hv1 : v.val = 1 := congrArg Fin.val h
          have : G.kindAt v.val = .sink1 := (hG.sink1_only v.val v.isLt).mpr hv1
          rw [this] at hk; cases hk
        · simp only [reduceCtorEq, false_iff]
          intro h; have hv1 : v.val = 1 := congrArg Fin.val h
          have : G.kindAt v.val = .sink1 := (hG.sink1_only v.val v.isLt).mpr hv1
          rw [this] at hk; cases hk }
  have hvar_eq : ∀ v : Fin nbdd.numNodes, nbdd.var v = G.varAt v.val := by
    intro v
    induction hv : v.val using Nat.strong_induction_on generalizing v with
    | ind k ih =>
      subst hv
      cases hk : G.kindAt v.val with
      | sink0 =>
        have hv0 : v = nbdd.zeroSink := Fin.ext ((hG.sink0_only v.val v.isLt).mp hk)
        rw [hv0, nbdd.var_zeroSink]; exact hG.var0.symm
      | sink1 =>
        have hv1 : v = nbdd.oneSink := Fin.ext ((hG.sink1_only v.val v.isLt).mp hk)
        rw [hv1, nbdd.var_oneSink]; exact hG.var1.symm
      | decision x q1 q0 =>
        have h1 : q1 < v.val := hG.isDag v.val v.isLt q1 (by rw [hk]; simp)
        have h0 : q0 < v.val := hG.isDag v.val v.isLt q0 (by rw [hk]; simp)
        have hkn : nbdd.kind v = .decision x ⟨q1, h1.trans v.isLt⟩ ⟨q0, h0.trans v.isLt⟩ := by
          change kindFn v = _; dsimp only [kindFn]
          split <;> rename_i h <;> rw [hk] at h <;> cases h; rfl
        rw [nbdd.var_decision hkn, ih q1 h1 ⟨q1, h1.trans v.isLt⟩ rfl,
          ih q0 h0 ⟨q0, h0.trans v.isLt⟩ rfl]
        exact (hG.localVar.1 v.val v.isLt x q1 q0 hk).1.symm
      | orNode cs =>
        have hkn : nbdd.kind v = .orNode (cs.attach.map fun ⟨c, hc⟩ =>
            ⟨c, (hG.isDag v.val v.isLt c (by rw [hk]; exact hc)).trans v.isLt⟩) := by
          change kindFn v = _; dsimp only [kindFn]
          split <;> rename_i h <;> rw [hk] at h <;> cases h; rfl
        have hne : cs ≠ [] := (hG.localZeroRed.2 v.val v.isLt cs hk).1
        ext y
        rw [nbdd.mem_var_orNode hkn]
        constructor
        · rintro ⟨c, hc, hy⟩
          obtain ⟨⟨d, hd⟩, -, rfl⟩ := List.mem_map.mp hc
          have hlt : d < v.val := hG.isDag v.val v.isLt d (by rw [hk]; exact hd)
          rw [ih d hlt ⟨d, hlt.trans v.isLt⟩ rfl, hG.localVar.2 v.val v.isLt cs hk d hd] at hy
          exact hy
        · intro hy
          obtain ⟨d, ds', hcs⟩ := List.exists_cons_of_ne_nil hne
          have hd : d ∈ cs := by rw [hcs]; exact List.mem_cons_self
          have hlt : d < v.val := hG.isDag v.val v.isLt d (by rw [hk]; exact hd)
          refine ⟨⟨d, hlt.trans v.isLt⟩, List.mem_map.mpr ⟨⟨d, hd⟩, List.mem_attach _ _, rfl⟩, ?_⟩
          rw [ih d hlt ⟨d, hlt.trans v.isLt⟩ rfl, hG.localVar.2 v.val v.isLt cs hk d hd]
          exact hy
  have hkind_isOr : ∀ v : Fin nbdd.numNodes, (nbdd.kind v).isOr = (G.kindAt v.val).isOr := by
    intro v; change (kindFn v).isOr = _; dsimp only [kindFn]
    split <;> rename_i hk <;> (conv_rhs => rw [hk]) <;> rfl
  have hkind_isDec : ∀ v : Fin nbdd.numNodes,
      (nbdd.kind v).isDecision = (G.kindAt v.val).isDecision := by
    intro v; change (kindFn v).isDecision = _; dsimp only [kindFn]
    split <;> rename_i hk <;> (conv_rhs => rw [hk]) <;> rfl
  have hkind_isSink : ∀ v : Fin nbdd.numNodes,
      (nbdd.kind v).isSink = (G.kindAt v.val).isSink := by
    intro v; change (kindFn v).isSink = _; dsimp only [kindFn]
    split <;> rename_i hk <;> (conv_rhs => rw [hk]) <;> rfl
  { toNBDD := nbdd
    n_pos := hn
    isFree := by
      intro q x q1 q0 hk
      change kindFn q = _ at hk; dsimp only [kindFn] at hk
      split at hk <;> rename_i hG' <;> cases hk
      rw [hvar_eq, hvar_eq]
      exact hG.localFree q.val q.isLt x _ _ hG'
    isZeroReduced := ⟨by
      intro q x q1 q0 hk
      change kindFn q = _ at hk; dsimp only [kindFn] at hk
      split at hk <;> rename_i hG' <;> cases hk
      rintro ⟨h1, h0⟩
      exact hG.localZeroRed.1 q.val q.isLt x _ _ hG'
        ⟨congrArg Fin.val h1, congrArg Fin.val h0⟩,
      by
      intro q cs hk
      change kindFn q = _ at hk; dsimp only [kindFn] at hk
      split at hk <;> rename_i hG' <;> cases hk
      rename_i rcs
      have ⟨hne, hno0⟩ := hG.localZeroRed.2 q.val q.isLt rcs hG'
      refine ⟨?_, ?_⟩
      · intro hempty
        have : rcs.length = 0 := by simpa using congrArg List.length hempty
        exact hne (List.length_eq_zero_iff.mp this)
      · intro hmem
        obtain ⟨⟨d, hd⟩, -, hEq⟩ := List.mem_map.mp hmem
        have hd0 : d = 0 := congrArg Fin.val hEq
        exact hno0 (hd0 ▸ hd)⟩
    isAlternating := ⟨by
      rw [hkind_isOr]; exact hsrcOr,
      by
      intro q cs hk c hc
      change kindFn q = _ at hk; dsimp only [kindFn] at hk
      split at hk <;> rename_i hG' <;> cases hk
      obtain ⟨⟨d, hd⟩, -, rfl⟩ := List.mem_map.mp hc
      rw [hkind_isDec]; exact hG.localAlt.1 q.val q.isLt _ hG' d hd,
      by
      intro q x q1 q0 hk
      change kindFn q = _ at hk; dsimp only [kindFn] at hk
      split at hk <;> rename_i hG' <;> cases hk
      rw [hkind_isOr, hkind_isSink, hkind_isOr, hkind_isSink]
      exact hG.localAlt.2 q.val q.isLt x _ _ hG'⟩
    isOneComplete := ⟨by
      rw [hvar_eq]; exact hsrcVar,
      by
      intro q x q1 q0 hk
      change kindFn q = _ at hk; dsimp only [kindFn] at hk
      split at hk <;> rename_i hG' <;> cases hk
      rw [hvar_eq, hvar_eq, hvar_eq]
      refine ⟨fun h1 => ?_, fun h0 => ?_⟩
      · exact (hG.localVar.1 q.val q.isLt x _ _ hG').2.1 fun h => h1 (Fin.ext h)
      · exact (hG.localVar.1 q.val q.isLt x _ _ hG').2.2 fun h => h0 (Fin.ext h),
      by
      intro q cs hk c hc
      change kindFn q = _ at hk; dsimp only [kindFn] at hk
      split at hk <;> rename_i hG' <;> cases hk
      obtain ⟨⟨d, hd⟩, -, rfl⟩ := List.mem_map.mp hc
      rw [hvar_eq, hvar_eq]
      exact hG.localVar.2 q.val q.isLt _ hG' d hd⟩ }

private theorem evalNode_toNormalNFBDD (G : RawDAG n) (hG : G.IsValid) (hn : 0 < n) (src : ℕ)
    (hsrc : src < G.nodes.length) (hsrcOr : (G.kindAt src).isOr = true)
    (hsrcVar : G.varAt src = Finset.univ)
    (v : Fin (toNormalNFBDD G hG hn src hsrc hsrcOr hsrcVar).numNodes) (α : Fin n → Bool) :
    (toNormalNFBDD G hG hn src hsrc hsrcOr hsrcVar).evalNode v α = G.evalRaw v.val α := by
  induction hv : v.val using Nat.strong_induction_on generalizing v with
  | ind k ih =>
    subst hv
    cases hk : G.kindAt v.val with
    | sink0 =>
      have hv0 : v.val = 0 := (hG.sink0_only v.val v.isLt).mp hk
      have hveq : v = (toNormalNFBDD G hG hn src hsrc hsrcOr hsrcVar).zeroSink := Fin.ext hv0
      rw [hv0, evalRaw_zero hG, hveq, NBDD.evalNode_zeroSink]
    | sink1 =>
      have hv1 : v.val = 1 := (hG.sink1_only v.val v.isLt).mp hk
      have hveq : v = (toNormalNFBDD G hG hn src hsrc hsrcOr hsrcVar).oneSink := Fin.ext hv1
      rw [hv1, evalRaw_one hG, hveq, NBDD.evalNode_oneSink]
    | decision x q1 q0 =>
      have h1 : q1 < v.val := hG.isDag v.val v.isLt q1 (by rw [hk]; simp)
      have h0 : q0 < v.val := hG.isDag v.val v.isLt q0 (by rw [hk]; simp)
      have hkn : (toNormalNFBDD G hG hn src hsrc hsrcOr hsrcVar).kind v =
          .decision x ⟨q1, h1.trans v.isLt⟩ ⟨q0, h0.trans v.isLt⟩ := by
        dsimp only [toNormalNFBDD]
        split <;> rename_i h <;> rw [hk] at h <;> cases h; rfl
      rw [NBDD.evalNode_decision _ hkn, evalRaw_decision hG v.isLt hk,
        ih q1 h1 ⟨q1, h1.trans v.isLt⟩ rfl, ih q0 h0 ⟨q0, h0.trans v.isLt⟩ rfl]
    | orNode cs =>
      have hkn : (toNormalNFBDD G hG hn src hsrc hsrcOr hsrcVar).kind v =
          .orNode (cs.attach.map fun ⟨c, hc⟩ =>
            ⟨c, (hG.isDag v.val v.isLt c (by rw [hk]; exact hc)).trans v.isLt⟩) := by
        dsimp only [toNormalNFBDD]
        split <;> rename_i h <;> rw [hk] at h <;> cases h; rfl
      rw [NBDD.evalNode_orNode _ hkn, evalRaw_orNode hG v.isLt hk]
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true, List.mem_map]
      constructor
      · rintro ⟨_, ⟨⟨c, hc⟩, -, rfl⟩, hcev⟩
        have hlt : c < v.val := hG.isDag v.val v.isLt c (by rw [hk]; exact hc)
        rw [ih c hlt ⟨c, hlt.trans v.isLt⟩ rfl] at hcev
        exact ⟨c, hc, hcev⟩
      · rintro ⟨c, hc, hcev⟩
        have hlt : c < v.val := hG.isDag v.val v.isLt c (by rw [hk]; exact hc)
        refine ⟨⟨c, hlt.trans v.isLt⟩, ⟨⟨c, hc⟩, List.mem_attach _ _, rfl⟩, ?_⟩
        rw [ih c hlt ⟨c, hlt.trans v.isLt⟩ rfl]
        exact hcev

private theorem size_toNormalNFBDD (G : RawDAG n) (hG : G.IsValid) (hn : 0 < n) (src : ℕ)
    (hsrc : src < G.nodes.length) (hsrcOr : (G.kindAt src).isOr = true)
    (hsrcVar : G.varAt src = Finset.univ) :
    (toNormalNFBDD G hG hn src hsrc hsrcOr hsrcVar).size = G.edgeCount := by
  have hout : ∀ v : Fin G.nodes.length,
      ((toNormalNFBDD G hG hn src hsrc hsrcOr hsrcVar).kind v).outDegree =
        (G.nodes[v.val]'v.isLt).outDegree := by
    intro v
    have hget : G.kindAt v.val = G.nodes[v.val]'v.isLt := by
      simp [kindAt, List.getD_eq_getElem?_getD, v.isLt]
    dsimp only [toNormalNFBDD]
    split <;> rename_i hk <;> rw [hget] at hk <;> rw [hk] <;> simp
  change (∑ v : Fin G.nodes.length,
    ((toNormalNFBDD G hG hn src hsrc hsrcOr hsrcVar).kind v).outDegree) = _
  rw [G.edgeCount_eq_sum_fin]
  exact Finset.sum_congr rfl fun v _ => hout v

/-! ### Main normalization function (`makeComplete`) and Lemma 1 -/

private def makeCompleteRaw (B : NBDD n) : RawDAG n × ℕ :=
  let st := compilePrefix B B.numNodes
  let u := st.2 B.source
  let miss : List (Fin n) := (Finset.univ \ st.1.varAt u).sort (· ≤ ·)
  st.1.ensureOrAndPad u miss

private theorem makeCompleteRaw_spec (B : NBDD n) (hn : 0 < n) (hfree : B.IsFree)
    (hsat : 0 < B.modelCount) :
    let r := makeCompleteRaw B
    r.1.IsValid ∧ r.2 < r.1.nodes.length ∧
    (r.1.kindAt r.2).isOr = true ∧
    r.1.varAt r.2 = Finset.univ ∧
    (∀ α, r.1.evalRaw r.2 α = B.eval α) ∧
    r.1.edgeCount ≤ 18 * n * (B.size + 1) ^ 2 := by
  have hlive_src : B.isLive B.source = true := by
    obtain ⟨α, hα⟩ := Finset.card_pos.mp hsat
    rw [Finset.mem_filter] at hα
    exact (B.isLive_eq_true_iff hfree B.source).mpr ⟨α, hα.2⟩
  have hInv := compilePrefix_inv B hfree B.numNodes le_rfl
  let st := compilePrefix B B.numNodes
  obtain ⟨hu_lt, hu_ne0, _, _, hu_eval⟩ :=
    hInv.mapped_ok B.source B.source.isLt (Finset.mem_insert_self _ _) hlive_src
  let miss : List (Fin n) := (Finset.univ \ st.1.varAt (st.2 B.source)).sort (· ≤ ·)
  have hnodup : miss.Nodup := Finset.sort_nodup _ _
  have hmem : ∀ x, x ∈ miss ↔ x ∈ Finset.univ \ st.1.varAt (st.2 B.source) :=
    fun x => Finset.mem_sort _
  have hdisj : ∀ x ∈ miss, x ∉ st.1.varAt (st.2 B.source) :=
    fun x hx => (Finset.mem_sdiff.mp ((hmem x).mp hx)).2
  have hmiss_len : miss.length ≤ n := by
    rw [Finset.length_sort]
    simpa [Fintype.card_fin] using Finset.card_le_univ (Finset.univ \ st.1.varAt (st.2 B.source))
  obtain ⟨hGv, hExt, hlt, hne0, halt, hvar, heval, hedge⟩ :=
    ensureOrAndPad_spec st.1 (st.2 B.source) miss hInv.valid hu_lt hu_ne0 hnodup hdisj
  have hsrcVar : (makeCompleteRaw B).1.varAt (makeCompleteRaw B).2 = Finset.univ := by
    dsimp only [makeCompleteRaw]
    rw [hvar]
    ext x
    simp only [Finset.mem_union, List.mem_toFinset, hmem, Finset.mem_sdiff, Finset.mem_univ,
      true_and, iff_true]
    exact em _
  have hsrcOr : ((makeCompleteRaw B).1.kindAt (makeCompleteRaw B).2).isOr = true := by
    dsimp only [makeCompleteRaw] at hsrcVar ⊢
    cases hks : (st.1.ensureOrAndPad (st.2 B.source) miss).1.kindAt
        (st.1.ensureOrAndPad (st.2 B.source) miss).2 with
    | orNode _ => rfl
    | sink0 => exact absurd ((hGv.sink0_only _ hlt).mp hks) hne0
    | sink1 =>
      have hs1 := (hGv.sink1_only _ hlt).mp hks
      have hemp : (st.1.ensureOrAndPad (st.2 B.source) miss).1.varAt
          (st.1.ensureOrAndPad (st.2 B.source) miss).2 = ∅ := by
        simpa [hs1] using hGv.var1
      rw [hsrcVar] at hemp
      have h0 : (⟨0, hn⟩ : Fin n) ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
      rw [hemp] at h0
      simp at h0
    | decision _ _ _ => simp [hks] at halt
  have hcard_live :
      (Finset.univ.filter fun v : Fin B.numNodes =>
        v.val < B.numNodes ∧ v ∈ B.reachableSet ∧ B.isLive v = true).card ≤ B.size + 1 := by
    have hsub : (Finset.univ.filter fun v : Fin B.numNodes =>
        v.val < B.numNodes ∧ v ∈ B.reachableSet ∧ B.isLive v = true) ⊆ B.reachableSet :=
      fun v hv => (Finset.mem_filter.mp hv).2.2.1
    exact (Finset.card_le_card hsub).trans B.card_reachableSet_le_size_add_one
  have h1 : st.1.edgeCount ≤ (B.size + 1) * ((B.size + 1) * (3 * n + 1) + 6 * n + 4) :=
    hInv.edge_bound.trans (Nat.mul_le_mul_right _ hcard_live)
  have hS : 1 ≤ B.size + 1 := Nat.succ_le_succ (Nat.zero_le _)
  have hn1 : 1 ≤ n := hn
  refine ⟨hGv, hlt, hsrcOr, hsrcVar, fun α => ?_, ?_⟩
  · dsimp only [makeCompleteRaw, eval]
    exact (heval α).trans (hu_eval α)
  · dsimp only [makeCompleteRaw]
    have h3 : 3 * miss.length ≤ 3 * n := Nat.mul_le_mul_left 3 hmiss_len
    have hsq : (B.size + 1) ^ 2 ≤ n * (B.size + 1) ^ 2 := Nat.le_mul_of_pos_left _ hn
    have hns : n * (B.size + 1) ≤ n * (B.size + 1) ^ 2 := by nlinarith
    have hs1 : B.size + 1 ≤ n * (B.size + 1) ^ 2 := by nlinarith
    have hn_le : n ≤ n * (B.size + 1) ^ 2 := by nlinarith
    calc (st.1.ensureOrAndPad (st.2 B.source) miss).1.edgeCount
        ≤ st.1.edgeCount + 3 * n + 1 := by omega
      _ ≤ (B.size + 1) * ((B.size + 1) * (3 * n + 1) + 6 * n + 4) + 3 * n + 1 := by omega
      _ ≤ 18 * n * (B.size + 1) ^ 2 := by nlinarith

/-- Construct an equivalent `1`-complete, `0`-reduced, alternating `NormalNFBDD n` from any
satisfiable free `NBDD n` over `n ≥ 1` variables (Lemma 1, `lemma:makeComplete`). -/
def makeComplete (B : NBDD n) (hn : 0 < n) (hfree : B.IsFree) (hsat : 0 < B.modelCount) :
    NormalNFBDD n :=
  let r := makeCompleteRaw B
  let h := makeCompleteRaw_spec B hn hfree hsat
  toNormalNFBDD r.1 h.1 hn r.2 h.2.1 h.2.2.1 h.2.2.2.1

/-- `makeComplete B` computes the exact same Boolean function as `B` on every assignment. -/
theorem eval_makeComplete (B : NBDD n) (hn : 0 < n) (hfree : B.IsFree) (hsat : 0 < B.modelCount)
    (α : Fin n → Bool) : (B.makeComplete hn hfree hsat).eval α = B.eval α := by
  dsimp only [makeComplete, eval]
  rw [evalNode_toNormalNFBDD]
  exact (makeCompleteRaw_spec B hn hfree hsat).2.2.2.2.1 α

/-- `makeComplete B` preserves the exact model count `|B⁻¹(1)|`. -/
theorem modelCount_makeComplete (B : NBDD n) (hn : 0 < n) (hfree : B.IsFree)
    (hsat : 0 < B.modelCount) : (B.makeComplete hn hfree hsat).modelCount = B.modelCount :=
  (B.makeComplete hn hfree hsat).toNBDD.modelCount_eq_of_eval_eq (B.eval_makeComplete hn hfree hsat)

/-- **Lemma 1 size bound (`lemma:makeComplete`)**: the normalized nFBDD has `O(n |B|²)` edges
(specifically `≤ 18 * n * (|B| + 1)²`). -/
theorem size_makeComplete_le (B : NBDD n) (hn : 0 < n) (hfree : B.IsFree)
    (hsat : 0 < B.modelCount) :
    (B.makeComplete hn hfree hsat).size ≤ 18 * n * (B.size + 1) ^ 2 := by
  dsimp only [makeComplete]
  rw [size_toNormalNFBDD]
  exact (makeCompleteRaw_spec B hn hfree hsat).2.2.2.2.2

/-- Explicit operation count of the four-stage normalization procedure (Lemma 1). -/
@[expose]
def makeCompleteSteps (B : NBDD n) (hn : 0 < n) (hfree : B.IsFree) (hsat : 0 < B.modelCount) : ℕ :=
  (B.size + 1) + (B.size + 1) ^ 2 + (B.makeComplete hn hfree hsat).size

/-- **Lemma 1 runtime bound (`lemma:makeComplete`)**: `makeComplete` runs in `O(n |B|²)` steps
(specifically `≤ 20 * n * (|B| + 1)²`). -/
theorem makeCompleteSteps_le (B : NBDD n) (hn : 0 < n) (hfree : B.IsFree)
    (hsat : 0 < B.modelCount) :
    B.makeCompleteSteps hn hfree hsat ≤ 20 * n * (B.size + 1) ^ 2 := by
  have hsize := B.size_makeComplete_le hn hfree hsat
  have hS : 1 ≤ B.size + 1 := Nat.succ_le_succ (Nat.zero_le _)
  have hn1 : 1 ≤ n := hn
  unfold makeCompleteSteps
  nlinarith

end NBDD

end Papers.arxiv_2406_16515
