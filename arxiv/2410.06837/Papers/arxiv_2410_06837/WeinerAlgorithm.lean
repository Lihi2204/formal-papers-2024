module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shunsuke Inenaga, "Faster and Simpler
   Online Computation of String Net Frequency", arXiv:2410.06837,
   https://arxiv.org/abs/2410.06837. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_06837.WeinerTreeNoSplit
public import Papers.arxiv_2410_06837.WeinerTreeSoft

/-!
# Online Weiner Net-Frequency Maintenance Step (`prependStep`)

This module assembles the complete single-character online prepend algorithm for Problem 1
(`prob:online_NF_right_to_left`, `main.tex`, Sections 3 and 4): given a valid online suffix-tree
state for `S` and a prepended character `a ≠ sentinel`, `prependStep st a` climbs from the current
leaf to `v = lowestWeinerAncestor S a`, dispatches across the three Weiner suffix-tree transition
cases (`prependTreeNone`, `prependTreeHard`, `prependTreeSoft`), identifies the Type (i), Type (ii),
Type (iii)-1, and Type (iii)-2 net-frequency update targets in `O(log σ)` worst-case time, applies
the `O(1)` updates via `applyNFUpdates`, and emits the exact symmetric difference
`PNF(aS) Δ PNF(S)` via `computeNFDelta`.

## Main definitions

* `PrependResult`: output record `(state, delta, cost)` of one online prepend step.
* `weinerPotential`: amortized potential `Φ_σ(S) = 2 B(σ) · depth(S) + (3|S| - |WLinks(S)|)`.
* `prependCharge`: explicit `O(log σ)` amortized charge `13 B(σ) + 5` per character.
* `prependStep`: executable, cost-instrumented online prepend step `S ↦ a :: S`.

## Main results

* `prependStep_spec`: simultaneous proof of `ValidState` preservation, duplicate-free Problem-1
  symmetric-difference correctness, and the exact potential inequality
  `cost + Φ_σ(a :: S) ≤ prependCharge σ + Φ_σ(S)`.
* `prependStep_valid`, `prependStep_delta_spec`, `prependStep_potential_le`: individual projections
  of `prependStep_spec`.
-/

public section

namespace Papers.arxiv_2410_06837

open Cslib.DataStructure

variable {α : Type} [LinearOrder α]

/-- Result of a single online prepend step `S ↦ a :: S` in Weiner's algorithm with net-frequency
maintenance (`Problem 1`, `Theorem 1`). -/
structure PrependResult (α : Type) where
  /-- Updated online state representing `a :: S`. -/
  state : WeinerNFState α
  /-- Symmetric-difference entries `(startPos, len, freq)` decoding to
  `symmDiff (posNetFreq (a :: S)) (posNetFreq S)`. -/
  delta : List (ℕ × ℕ × ℕ)
  /-- Exact comparison + structural step cost incurred during this prepend. -/
  cost : ℕ

/-- Amortized potential function for Weiner's online algorithm over an alphabet of size at most `σ`:
`Φ_σ(S) = 2 * B(σ) * treeDepth(S, S) + (3 * |S| - |weinerLinks(S)|)`. -/
@[expose] def weinerPotential (σ : ℕ) (S : List α) : ℕ :=
  2 * btreeOpBound σ * treeDepth S S + (3 * S.length - (weinerLinks S).card)

/-- Explicit `O(log σ)` amortized charge per prepended character: `13 * B(σ) + 5`. -/
@[expose] def prependCharge (σ : ℕ) : ℕ :=
  13 * btreeOpBound σ + 5

/-- Executes one online prepend step `S ↦ a :: S` in Weiner's algorithm with net-frequency
maintenance and Problem-1 symmetric-difference output. -/
def prependStep (st : WeinerNFState α) (a : α) : PrependResult α :=
  let (pathToV, vOpt, cClimbV) := climbToV st a
  let uOpt : Option ℕ :=
    if hcur : st.currLeaf < st.nodes.size then (st.nodes[st.currLeaf]'hcur).parent else none
  let inc1 : Option ℕ :=
    match uOpt, vOpt with
    | some uId, none => some uId
    | some uId, some (vId, _, _) => if vId == uId then none else some uId
    | none, _ => none
  match vOpt with
  | none =>
    let (stTree, cTree) := prependTreeNone st a pathToV
    let stFinal := applyNFUpdates stTree inc1 none none none
    let delta := computeNFDelta stTree stFinal inc1 none none none
    ⟨stFinal, delta, cClimbV + cTree + 1⟩
  | some (vId, tgtId, true) =>
    let (stTree, cTree) := prependTreeHard st a pathToV vId tgtId
    let stFinal := applyNFUpdates stTree inc1 none none none
    let delta := computeNFDelta stTree stFinal inc1 none none none
    ⟨stFinal, delta, cClimbV + cTree + 1⟩
  | some (vId, axId, false) =>
    if hax : axId < st.nodes.size then
      let axNd := st.nodes[axId]'hax
      let p_axId := axNd.parent.getD 0
      let avId := st.nodes.size
      let inc2 : Option ℕ := if axNd.isLeaf then some avId else none
      let dec1 : Option ℕ :=
        if axNd.isLeaf then
          match axNd.slink with
          | some xId =>
            if hx : xId < st.nodes.size then
              if (st.nodes[xId]'hx).parent == some vId then some vId else none
            else none
          | none => none
        else none
      let (dec2, cIII2) : Option ℕ × ℕ :=
        if axNd.isLeaf then
          if hlt : axNd.suffixLen < st.revText.size then
            let d := st.revText[axNd.suffixLen]'hlt
            let lq1 := BTree.lookupQ d axNd.wlinks
            let c1 := lq1.countQueries BTree.orderOracle + 1
            match lq1.eval BTree.orderOracle with
            | some (daxId, _) =>
              if hpax : p_axId < st.nodes.size then
                let lq2 := BTree.lookupQ d (st.nodes[p_axId]'hpax).wlinks
                let c2 := lq2.countQueries BTree.orderOracle + 1
                match lq2.eval BTree.orderOracle with
                | some (tId, _) =>
                  if tId == daxId then (some p_axId, c1 + c2) else (none, c1 + c2)
                | none => (none, c1 + c2)
              else (none, c1)
            | none => (none, c1)
          else (none, 0)
        else (none, 0)
      let (pathVtoZ, _, cClimbZ) := climbVtoZ st a vId
      let (stTree, cTree) := prependTreeSoft st a pathToV pathVtoZ vId axId p_axId
      let stFinal := applyNFUpdates stTree inc1 inc2 dec1 dec2
      let delta := computeNFDelta stTree stFinal inc1 inc2 dec1 dec2
      ⟨stFinal, delta, cClimbV + cIII2 + cClimbZ + cTree + 1⟩
    else ⟨st, [], cClimbV + 1⟩

private theorem inc1_spec_of_u {sentinel a : α} {S : List α} {st stTree : WeinerNFState α}
    {uId : ℕ} {inc1 : Option ℕ}
    (hv : ValidState sentinel st S)
    (huId : uId < st.nodes.size)
    (huPar : parentNode S S = some (nodeStr st.revText (st.nodes[uId]'huId)))
    (hszLe : st.nodes.size ≤ stTree.nodes.size)
    (hstr : ∀ i (hi : i < st.nodes.size) (hi' : i < stTree.nodes.size),
      nodeStr stTree.revText (stTree.nodes[i]'hi') = nodeStr st.revText (st.nodes[i]'hi))
    (hnewNotNode : ∀ i (hi : i < stTree.nodes.size), st.nodes.size ≤ i →
      ¬ IsSuffixTreeNode S (nodeStr stTree.revText (stTree.nodes[i]'hi)))
    (hcase : (inc1 = some uId ∧ weinerLink S a (nodeStr st.revText (st.nodes[uId]'huId)) = none) ∨
      (inc1 = none ∧ weinerLink S a (nodeStr st.revText (st.nodes[uId]'huId)) ≠ none)) :
    (∀ i (hi : i < stTree.nodes.size),
      inc1 = some i ↔ typeICond S a (nodeStr stTree.revText (stTree.nodes[i]'hi))) ∧
    (∀ i, inc1 = some i → i < stTree.nodes.size) := by
  refine ⟨fun i hi => ?_, fun i hEq => by
    rcases hcase with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · simp only [Option.some.injEq] at hEq; subst hEq; omega
    · simp at hEq⟩
  rcases hcase with ⟨rfl, hnone⟩ | ⟨rfl, hne⟩
  · constructor
    · intro hEq
      have hiEq : i = uId := (Option.some.inj hEq).symm
      subst i
      rw [hstr uId huId hi, typeICond_iff]
      exact ⟨huPar, hnone⟩
    · intro hI
      obtain ⟨hI1, _⟩ := typeICond_iff.mp hI
      have hstrEq : nodeStr stTree.revText (stTree.nodes[i]'hi) =
          nodeStr st.revText (st.nodes[uId]'huId) :=
        Option.some.inj (hI1.symm.trans huPar)
      by_cases hiLt : i < st.nodes.size
      · rw [hstr i hiLt hi] at hstrEq
        exact congrArg some (hv.node_inj uId huId i hiLt hstrEq.symm)
      · exact absurd (hstrEq ▸ hv.isNode uId huId) (hnewNotNode i hi (by omega))
  · simp only [reduceCtorEq, false_iff]
    intro hI
    obtain ⟨hI1, hI2⟩ := typeICond_iff.mp hI
    have hstrEq : nodeStr stTree.revText (stTree.nodes[i]'hi) =
        nodeStr st.revText (st.nodes[uId]'huId) :=
      Option.some.inj (hI1.symm.trans huPar)
    exact hne (hstrEq ▸ hI2)

/-- Combined master verification theorem for `prependStep st a`:
1. Preserves `ValidState sentinel _ (a :: S)`.
2. Produces a duplicate-free Problem-1 delta decoding to
   `symmDiff (posNetFreq (a :: S)) (posNetFreq S)`.
3. Satisfies the exact `O(log σ)` amortized potential inequality
   `cost + weinerPotential σ (a :: S) ≤ prependCharge σ + weinerPotential σ S`. -/
theorem prependStep_spec {sentinel a : α} {S : List α} {st : WeinerNFState α} {σ : ℕ}
    (hv : ValidState sentinel st S) (ha : a ≠ sentinel) (hσ : S.toFinset.card ≤ σ) :
    let res := prependStep st a
    ValidState sentinel res.state (a :: S) ∧
    (res.delta.map fun t => (decodeSpan (a :: S) t.1 t.2.1, t.2.2)).Nodup ∧
    (res.delta.map fun t => (decodeSpan (a :: S) t.1 t.2.1, t.2.2)).toFinset =
      symmDiff (posNetFreq (a :: S)) (posNetFreq S) ∧
    res.cost + weinerPotential σ (a :: S) ≤ prependCharge σ + weinerPotential σ S := by
  have hS := hv.sentinel_ok
  have hCons : EndsWithUniqueSentinel sentinel (a :: S) := endsWithUniqueSentinel_cons hS ha
  have hcurPos : 0 < st.currLeaf := by
    by_contra h0
    have hc0 : st.currLeaf = 0 := by omega
    have hEq : S = [] := hv.currLeaf_str.symm.trans (by simp [hc0, hv.root_str])
    exact hS.ne_nil hEq
  obtain ⟨uId, huId, huParEq, huParStr⟩ := hv.parent_spec st.currLeaf hv.currLeaf_lt hcurPos
  rw [hv.currLeaf_str] at huParStr
  obtain ⟨huNode, huPre, huNe, huMax⟩ := parentNode_eq_some_iff.mp huParStr
  have hclimb := climbToV_spec hv ha hσ
  rcases hclimbEq : climbToV st a with ⟨pathToV, vOpt, cClimbV⟩
  rw [hclimbEq] at hclimb
  dsimp only at hclimb
  rcases hclimb with ⟨hpathNodup, hpathLt, hpathIff, hpathLen, hnoneIff, hsomeSpec, hclimbCost⟩
  have hdepthPot := climbedNodes_add_treeDepth_le hS ha
  have hwlBoundS : (weinerLinks S).card ≤ 3 * S.length :=
    card_weinerLinks_le_three_mul hS
  have hwlBoundCons : (weinerLinks (a :: S)).card ≤ 3 * (a :: S).length :=
    card_weinerLinks_le_three_mul hCons
  have hwlSub : (weinerLinks S).card ≤ (weinerLinks (a :: S)).card :=
    Finset.card_le_card (weinerLinks_subset_cons hS ha)
  dsimp only
  unfold prependStep
  rw [hclimbEq]
  dsimp only
  simp only [hv.currLeaf_lt, ↓reduceDIte, huParEq]
  cases hvOpt : vOpt with
  | none =>
    have hnone : lowestWeinerAncestor S a = none := hnoneIff.mp hvOpt
    have hocc0 : occ S [a] = 0 := (lowestWeinerAncestor_eq_none_iff hS).mp hnone
    have huNone : weinerLink S a (nodeStr st.revText (st.nodes[uId]'huId)) = none := by
      by_contra hne
      have hocc := (weinerLink_isSome_iff.mp (Option.isSome_iff_ne_none.mpr hne)).2
      have hle : occ S (a :: nodeStr st.revText (st.nodes[uId]'huId)) ≤ occ S [a] :=
        occ_le_of_prefix ⟨_, rfl⟩
      omega
    have htreeSpec := prependTreeNone_spec hv ha hσ hnone hpathNodup hpathLt hpathIff hpathLen
    rcases htreeEq : prependTreeNone st a pathToV with ⟨stTree, cTree⟩
    rw [htreeEq] at htreeSpec
    dsimp only at htreeSpec ⊢
    obtain ⟨hpreState, hszEq, hstrEq, htreeCost⟩ := htreeSpec
    have hnewNotNode : ∀ i (hi : i < stTree.nodes.size), st.nodes.size ≤ i →
        ¬ IsSuffixTreeNode S (nodeStr stTree.revText (stTree.nodes[i]'hi)) := by
      intro i hi hge hnode
      have hiCur : i = stTree.currLeaf := by
        have h := hpreState.currLeaf_lt; have hs := hpreState.currLeaf_str
        have hlenEq : stTree.currLeaf = st.nodes.size := by
          by_contra hne
          have hlt : stTree.currLeaf < st.nodes.size := by omega
          rw [hstrEq _ hlt h] at hs
          have := (isInfix_of_isSuffixTreeNode (hv.isNode _ hlt)).length_le
          rw [hs] at this; simp at this
        omega
      subst hiCur; rw [hpreState.currLeaf_str] at hnode
      have := (isInfix_of_isSuffixTreeNode hnode).length_le; simp at this
    obtain ⟨hinc1Iff, hinc1Lt⟩ := inc1_spec_of_u hv huId huParStr (by omega) hstrEq hnewNotNode
      (Or.inl ⟨rfl, huNone⟩)
    have htgt : NFTargetsSpec stTree S a (some uId) none none none :=
      { inc1_iff := hinc1Iff, inc1_lt := hinc1Lt
        inc2_iff := fun _ _ => ⟨fun h => by simp at h, fun h => by
          obtain ⟨_, _, hv', _, _, _⟩ := typeIICond_iff.mp h
          rw [hnone] at hv'; simp at hv'⟩
        inc2_lt := fun _ h => by simp at h
        dec1_iff := fun _ _ => ⟨fun h => by simp at h, fun h => by
          obtain ⟨hv', _⟩ := typeIII1Cond_iff.mp h
          rw [hnone] at hv'; simp at hv'⟩
        dec1_lt := fun _ h => by simp at h
        dec2_iff := fun _ _ => ⟨fun h => by simp at h, fun h => by
          obtain ⟨_, _, hv', _, _, _, _⟩ := typeIII2Cond_iff.mp h
          rw [hnone] at hv'; simp at hv'⟩
        dec2_lt := fun _ h => by simp at h }
    obtain ⟨hvFin, hnodup, hfinset⟩ := applyNFAndDelta_spec hS ha hpreState htgt
    refine ⟨hvFin, hnodup, hfinset, ?_⟩
    unfold weinerPotential prependCharge
    have h1 : cClimbV + cTree + 1 ≤
        2 * (climbedToV S a).card * btreeOpBound σ + 2 * btreeOpBound σ + 1 := by
      have hm : ((climbedToV S a).card + 1) * btreeOpBound σ =
          (climbedToV S a).card * btreeOpBound σ + btreeOpBound σ := by
        rw [Nat.add_mul, Nat.one_mul]
      rw [hm] at hclimbCost htreeCost
      have h2m : 2 * (climbedToV S a).card * btreeOpBound σ =
          (climbedToV S a).card * btreeOpBound σ + (climbedToV S a).card * btreeOpBound σ := by
        rw [Nat.two_mul, Nat.add_mul]
      omega
    have h2 : 2 * btreeOpBound σ * (climbedToV S a).card +
        2 * btreeOpBound σ * treeDepth (a :: S) (a :: S) ≤
        2 * btreeOpBound σ * treeDepth S S + 6 * btreeOpBound σ := by
      have := Nat.mul_le_mul_left (2 * btreeOpBound σ)
        (show (climbedToV S a).card + treeDepth (a :: S) (a :: S) ≤ treeDepth S S + 3 by omega)
      rw [Nat.mul_add, Nat.mul_add] at this
      have h6 : 2 * btreeOpBound σ * 3 = 6 * btreeOpBound σ := by omega
      omega
    have hcomm : 2 * (climbedToV S a).card * btreeOpBound σ =
        2 * btreeOpBound σ * (climbedToV S a).card := by
      rw [Nat.mul_right_comm]
    simp only [List.length_cons] at hwlBoundCons ⊢
    omega
  | some triple =>
    rcases triple with ⟨vId, tgtId, isHard⟩
    obtain ⟨hvId, hTgt, hvEq, hwlV, hhardIff⟩ := hsomeSpec vId tgtId isHard hvOpt
    have hinc1Case : ((if vId == uId then none else some uId) = some uId ∧
          weinerLink S a (nodeStr st.revText (st.nodes[uId]'huId)) = none) ∨
        ((if vId == uId then none else some uId) = none ∧
          weinerLink S a (nodeStr st.revText (st.nodes[uId]'huId)) ≠ none) := by
      by_cases hvu : vId = uId
      · subst hvu
        right; refine ⟨by simp, by rw [hwlV]; simp⟩
      · left
        have hbeq : (vId == uId) = false := beq_false_of_ne hvu
        refine ⟨by simp [hbeq], ?_⟩
        obtain ⟨hvPre, hvOcc, hvMax⟩ := (lowestWeinerAncestor_eq_some_iff hS ha).mp hvEq
        have hvNeS : nodeStr st.revText (st.nodes[vId]'hvId) ≠ S := by
          intro hEq; rw [hEq] at hvOcc
          obtain ⟨i, _, hpre⟩ := occ_pos_iff.mp hvOcc
          have := hpre.length_le; rw [List.length_cons, List.length_drop] at this; omega
        have hv_u : nodeStr st.revText (st.nodes[vId]'hvId) <+:
            nodeStr st.revText (st.nodes[uId]'huId) := by
          by_contra hnot
          have hlt : (nodeStr st.revText (st.nodes[uId]'huId)).length <
              (nodeStr st.revText (st.nodes[vId]'hvId)).length := by
            by_contra hle
            have h1 := List.prefix_iff_eq_take.mp hvPre
            have h2 := List.prefix_iff_eq_take.mp huPre
            exact hnot (by rw [List.prefix_iff_eq_take, h2, List.take_take,
              Nat.min_eq_left (by omega)]; exact h1)
          have hu_v : nodeStr st.revText (st.nodes[uId]'huId) <+:
              nodeStr st.revText (st.nodes[vId]'hvId) := by
            have h1 := List.prefix_iff_eq_take.mp huPre
            have h2 := List.prefix_iff_eq_take.mp hvPre
            rw [List.prefix_iff_eq_take, h2, List.take_take, Nat.min_eq_left (Nat.le_of_lt hlt)]
            exact h1
          rcases huMax _ (hv.isNode vId hvId) hu_v hvPre with hEq | hEq
          · exact hvu (hv.node_inj vId hvId uId huId hEq)
          · exact hvNeS hEq
        have hvNeU : nodeStr st.revText (st.nodes[vId]'hvId) ≠
            nodeStr st.revText (st.nodes[uId]'huId) :=
          fun hEq => hvu (hv.node_inj vId hvId uId huId hEq)
        by_contra hne
        have huOcc := (weinerLink_isSome_iff.mp (Option.isSome_iff_ne_none.mpr hne)).2
        have hu_v := hvMax _ huPre huOcc
        exact hvNeU (hv_u.eq_of_length (Nat.le_antisymm hv_u.length_le hu_v.length_le))
    cases isHard with
    | true =>
      dsimp only
      have hhard : IsHardWeinerLink S a (nodeStr st.revText (st.nodes[vId]'hvId))
          (nodeStr st.revText (st.nodes[tgtId]'hTgt)) := hhardIff.mp rfl
      have hnoSoft : ∀ ax, ¬ IsSoftWeinerLink S a (nodeStr st.revText (st.nodes[vId]'hvId)) ax := by
        intro ax hsoft
        have hEq := Option.some.inj ((isSoftWeinerLink_iff.mp hsoft).1.symm.trans hwlV)
        exact (isSoftWeinerLink_iff.mp hsoft).2 (hEq.trans (isHardWeinerLink_eq_iff.mp hhard).2)
      have htreeSpec :=
        prependTreeHard_spec hv ha hσ hvId hTgt hvEq hhard hpathNodup hpathLt hpathIff hpathLen
      rcases htreeEq : prependTreeHard st a pathToV vId tgtId with ⟨stTree, cTree⟩
      rw [htreeEq] at htreeSpec
      dsimp only at htreeSpec ⊢
      obtain ⟨hpreState, hszEq, hstrEq, htreeCost⟩ := htreeSpec
      have hnewNotNode : ∀ i (hi : i < stTree.nodes.size), st.nodes.size ≤ i →
          ¬ IsSuffixTreeNode S (nodeStr stTree.revText (stTree.nodes[i]'hi)) := by
        intro i hi hge hnode
        have hiCur : i = stTree.currLeaf := by
          have h := hpreState.currLeaf_lt; have hs := hpreState.currLeaf_str
          have hcurEq : stTree.currLeaf = st.nodes.size := by
            by_contra hne
            have hlt : stTree.currLeaf < st.nodes.size := by omega
            rw [hstrEq _ hlt h] at hs
            have := (isInfix_of_isSuffixTreeNode (hv.isNode _ hlt)).length_le
            rw [hs] at this; simp at this
          omega
        subst hiCur; rw [hpreState.currLeaf_str] at hnode
        have := (isInfix_of_isSuffixTreeNode hnode).length_le; simp at this
      obtain ⟨hinc1Iff, hinc1Lt⟩ := inc1_spec_of_u hv huId huParStr (by omega) hstrEq hnewNotNode
        hinc1Case
      have htgt : NFTargetsSpec stTree S a
          (if vId == uId then none else some uId) none none none :=
        { inc1_iff := hinc1Iff, inc1_lt := hinc1Lt
          inc2_iff := fun _ _ => ⟨fun h => by simp at h, fun h => by
            obtain ⟨v', ax, hv', hsoft, _, _⟩ := typeIICond_iff.mp h
            have hEq := Option.some.inj (hv'.symm.trans hvEq)
            rw [hEq] at hsoft
            exact (hnoSoft ax hsoft).elim⟩
          inc2_lt := fun _ h => by simp at h
          dec1_iff := fun _ _ => ⟨fun h => by simp at h, fun h => by
            obtain ⟨hv', ax, hsoft, _, _⟩ := typeIII1Cond_iff.mp h
            have hEq := Option.some.inj (hv'.symm.trans hvEq)
            rw [hEq] at hsoft
            exact (hnoSoft ax hsoft).elim⟩
          dec1_lt := fun _ h => by simp at h
          dec2_iff := fun _ _ => ⟨fun h => by simp at h, fun h => by
            obtain ⟨v', ax, hv', hsoft, _, _, _⟩ := typeIII2Cond_iff.mp h
            have hEq := Option.some.inj (hv'.symm.trans hvEq)
            rw [hEq] at hsoft
            exact (hnoSoft ax hsoft).elim⟩
          dec2_lt := fun _ h => by simp at h }
      obtain ⟨hvFin, hnodup, hfinset⟩ := applyNFAndDelta_spec hS ha hpreState htgt
      refine ⟨hvFin, hnodup, hfinset, ?_⟩
      unfold weinerPotential prependCharge
      have h1 : cClimbV + cTree + 1 ≤
          2 * (climbedToV S a).card * btreeOpBound σ + 2 * btreeOpBound σ + 1 := by
        have hm : ((climbedToV S a).card + 1) * btreeOpBound σ =
            (climbedToV S a).card * btreeOpBound σ + btreeOpBound σ := by
          rw [Nat.add_mul, Nat.one_mul]
        rw [hm] at hclimbCost htreeCost
        have h2m : 2 * (climbedToV S a).card * btreeOpBound σ =
            (climbedToV S a).card * btreeOpBound σ + (climbedToV S a).card * btreeOpBound σ := by
          rw [Nat.two_mul, Nat.add_mul]
        omega
      have h2 : 2 * btreeOpBound σ * (climbedToV S a).card +
          2 * btreeOpBound σ * treeDepth (a :: S) (a :: S) ≤
          2 * btreeOpBound σ * treeDepth S S + 6 * btreeOpBound σ := by
        have := Nat.mul_le_mul_left (2 * btreeOpBound σ)
          (show (climbedToV S a).card + treeDepth (a :: S) (a :: S) ≤ treeDepth S S + 3 by omega)
        rw [Nat.mul_add, Nat.mul_add] at this
        have h6 : 2 * btreeOpBound σ * 3 = 6 * btreeOpBound σ := by omega
        omega
      have hcomm : 2 * (climbedToV S a).card * btreeOpBound σ =
          2 * btreeOpBound σ * (climbedToV S a).card := by
        rw [Nat.mul_right_comm]
      simp only [List.length_cons] at hwlBoundCons ⊢
      omega
    | false =>
      simp only [hTgt, ↓reduceDIte]
      have hsoft : IsSoftWeinerLink S a (nodeStr st.revText (st.nodes[vId]'hvId))
          (nodeStr st.revText (st.nodes[tgtId]'hTgt)) := by
        rw [isSoftWeinerLink_iff]
        refine ⟨hwlV, fun hEq => ?_⟩
        have hh : IsHardWeinerLink S a (nodeStr st.revText (st.nodes[vId]'hvId))
            (nodeStr st.revText (st.nodes[tgtId]'hTgt)) :=
          isHardWeinerLink_eq_iff.mpr ⟨hwlV, hEq⟩
        have := hhardIff.mpr hh; simp at this
      have haxPos : 0 < tgtId := by
        by_contra h0
        have ht0 : tgtId = 0 := by omega
        have hpre := (weinerLink_eq_some_iff.mp hwlV).2.2.1
        rw [show nodeStr st.revText (st.nodes[tgtId]'hTgt) = [] by simp [ht0, hv.root_str]] at hpre
        simp at hpre
      obtain ⟨p_axId, hpaxId, hpaxEq, hpaxPar⟩ := hv.parent_spec tgtId hTgt haxPos
      have hgetD : (st.nodes[tgtId]'hTgt).parent.getD 0 = p_axId := by simp [hpaxEq]
      simp only [hgetD]
      have hclimbZ := climbVtoZ_spec hv ha hσ hvId hvEq
      rcases hclimbZEq : climbVtoZ st a vId with ⟨pathVtoZ, zOpt, cClimbZ⟩
      rw [hclimbZEq] at hclimbZ
      dsimp only at hclimbZ ⊢
      rcases hclimbZ with ⟨hzNodup, hzLt, hzIff, hzLen, _, _, hclimbZCost⟩
      have htreeSpec :=
        prependTreeSoft_spec hv ha hσ hvId hTgt hpaxId hvEq hsoft hpaxPar
          hpathNodup hpathLt hpathIff hpathLen hzNodup hzLt hzIff hzLen
      rcases htreeEq : prependTreeSoft st a pathToV pathVtoZ vId tgtId p_axId with ⟨stTree, cTree⟩
      rw [htreeEq] at htreeSpec
      dsimp only at htreeSpec ⊢
      obtain ⟨hpreState, hszEq, hstrEq, havStrEq, htreeCost⟩ := htreeSpec
      have hnewNotNode : ∀ i (hi : i < stTree.nodes.size), st.nodes.size ≤ i →
          ¬ IsSuffixTreeNode S (nodeStr stTree.revText (stTree.nodes[i]'hi)) := by
        intro i hi hge hnode
        by_cases hiAv : i = st.nodes.size
        · subst hiAv; rw [havStrEq hi] at hnode
          exact not_isSuffixTreeNode_of_soft_weinerLink hsoft hnode
        · have hiCur : i = stTree.currLeaf := by
            have h := hpreState.currLeaf_lt; have hs := hpreState.currLeaf_str
            have hcurEq : stTree.currLeaf = st.nodes.size + 1 := by
              by_contra hne
              by_cases hlt : stTree.currLeaf < st.nodes.size
              · rw [hstrEq _ hlt h] at hs
                have := (isInfix_of_isSuffixTreeNode (hv.isNode _ hlt)).length_le
                rw [hs] at this; simp at this
              · have hcurAv : stTree.currLeaf = st.nodes.size := by omega
                have hAvLt : st.nodes.size < stTree.nodes.size := by omega
                have hs' : nodeStr stTree.revText (stTree.nodes[st.nodes.size]'hAvLt) = a :: S := by
                  simp only [← hcurAv]; exact hs
                rw [havStrEq hAvLt] at hs'
                have hlen := congrArg List.length hs'
                have h1 := (weinerLink_eq_some_iff.mp hwlV).2.2.1.length_le
                have h2 := (isInfix_of_isSuffixTreeNode (hv.isNode tgtId hTgt)).length_le
                simp only [List.length_cons] at hlen h1; omega
            omega
          subst hiCur; rw [hpreState.currLeaf_str] at hnode
          have := (isInfix_of_isSuffixTreeNode hnode).length_le; simp at this
      obtain ⟨hinc1Iff, hinc1Lt⟩ := inc1_spec_of_u hv huId huParStr (by omega) hstrEq hnewNotNode
        hinc1Case
      set axNd := st.nodes[tgtId]'hTgt
      set inc2 : Option ℕ := if axNd.isLeaf then some st.nodes.size else none
      set dec1 : Option ℕ :=
        if axNd.isLeaf then
          match axNd.slink with
          | some xId =>
            if hx : xId < st.nodes.size then
              if (st.nodes[xId]'hx).parent == some vId then some vId else none
            else none
          | none => none
        else none
      set pIII2 : Option ℕ × ℕ :=
        if axNd.isLeaf then
          if hlt : axNd.suffixLen < st.revText.size then
            let d := st.revText[axNd.suffixLen]'hlt
            let lq1 := BTree.lookupQ d axNd.wlinks
            let c1 := lq1.countQueries BTree.orderOracle + 1
            match lq1.eval BTree.orderOracle with
            | some (daxId, _) =>
              if hpax : p_axId < st.nodes.size then
                let lq2 := BTree.lookupQ d (st.nodes[p_axId]'hpax).wlinks
                let c2 := lq2.countQueries BTree.orderOracle + 1
                match lq2.eval BTree.orderOracle with
                | some (tId, _) =>
                  if tId == daxId then (some p_axId, c1 + c2) else (none, c1 + c2)
                | none => (none, c1 + c2)
              else (none, c1)
            | none => (none, c1)
          else (none, 0)
        else (none, 0)
      have hinc2_iff : ∀ i (hi : i < stTree.nodes.size),
          inc2 = some i ↔ typeIICond S a (nodeStr stTree.revText (stTree.nodes[i]'hi)) := by
        intro i hi
        by_cases hlf : axNd.isLeaf = true
        · have haxLeaf : IsLeafNode S (nodeStr st.revText axNd) := (hv.isLeaf_iff tgtId hTgt).mp hlf
          simp only [inc2, hlf, ↓reduceIte, Option.some.injEq, typeIICond_iff]
          constructor
          · rintro rfl
            rw [havStrEq hi]
            exact ⟨_, _, hvEq, hsoft, haxLeaf, rfl⟩
          · rintro ⟨v', ax', hv', _, _, hwEq⟩
            have hv'Eq : v' = nodeStr st.revText (st.nodes[vId]'hvId) :=
              Option.some.inj (hv'.symm.trans hvEq)
            subst hv'Eq
            exact (hpreState.node_inj i hi st.nodes.size (by omega)
              (hwEq.trans (havStrEq (by omega)).symm)).symm
        · have hlfF : axNd.isLeaf = false := by cases h : axNd.isLeaf <;> simp_all
          have hnotLeaf : ¬ IsLeafNode S (nodeStr st.revText axNd) := by
            intro h; exact hlf ((hv.isLeaf_iff tgtId hTgt).mpr h)
          simp only [inc2, hlfF, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_iff,
            typeIICond_iff]
          rintro ⟨v', ax', hv', hsoft', haxLeaf', _⟩
          have hv'Eq : v' = nodeStr st.revText (st.nodes[vId]'hvId) :=
            Option.some.inj (hv'.symm.trans hvEq)
          subst hv'Eq
          have haxEq : ax' = nodeStr st.revText axNd :=
            Option.some.inj ((isSoftWeinerLink_iff.mp hsoft').1.symm.trans hwlV)
          exact hnotLeaf (haxEq ▸ haxLeaf')
      have hinc2_lt : ∀ i, inc2 = some i → i < stTree.nodes.size := by
        intro i hEq; dsimp only [inc2] at hEq
        split_ifs at hEq
        simp only [Option.some.injEq] at hEq; omega
      have hdec1_iff : ∀ i (hi : i < stTree.nodes.size),
          dec1 = some i ↔ typeIII1Cond S a (nodeStr stTree.revText (stTree.nodes[i]'hi)) := by
        intro i hi
        by_cases hlf : axNd.isLeaf = true
        · have haxLeaf : IsLeafNode S (nodeStr st.revText axNd) := (hv.isLeaf_iff tgtId hTgt).mp hlf
          obtain ⟨xId, hxId, hslEq, htailEq⟩ := hv.leaf_slink_spec tgtId hTgt hlf
          have hxPos : 0 < xId := by
            by_contra h0
            have hx0 : xId = 0 := by omega
            have htailNil : (nodeStr st.revText axNd).tail = [] :=
              htailEq.symm.trans (by simp [hx0, hv.root_str])
            have h1 := (weinerLink_eq_some_iff.mp hwlV).2.2.1.length_le
            have hlt : (a :: nodeStr st.revText (st.nodes[vId]'hvId)).length <
                (nodeStr st.revText axNd).length :=
              Nat.lt_of_le_of_ne h1 fun hEq =>
                (isSoftWeinerLink_iff.mp hsoft).2
                  ((weinerLink_eq_some_iff.mp hwlV).2.2.1.eq_of_length hEq).symm
            have hlenTail : (nodeStr st.revText axNd).tail.length =
                (nodeStr st.revText axNd).length - 1 := List.length_tail
            rw [htailNil, List.length_nil] at hlenTail
            simp only [List.length_cons] at hlt; omega
          obtain ⟨pxId, hpxId, hpxEq, hpxPar⟩ := hv.parent_spec xId hxId hxPos
          rw [htailEq] at hpxPar
          change axNd.slink = some xId at hslEq
          simp only [dec1, hlf, ↓reduceIte, hslEq, hxId, ↓reduceDIte, hpxEq, typeIII1Cond_iff]
          by_cases hpxV : pxId = vId
          · subst pxId
            simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq]
            constructor
            · rintro rfl
              rw [hstrEq vId hvId hi]
              exact ⟨hvEq, _, hsoft, haxLeaf, hpxPar⟩
            · rintro ⟨hv', _⟩
              have hEq : nodeStr stTree.revText (stTree.nodes[i]'hi) =
                  nodeStr st.revText (st.nodes[vId]'hvId) :=
                Option.some.inj (hv'.symm.trans hvEq)
              exact (hpreState.node_inj i hi vId (by omega)
                (hEq.trans (hstrEq vId hvId (by omega)).symm)).symm
          · have hbeq : ((some pxId : Option ℕ) == some vId) = false :=
              beq_false_of_ne (fun h => hpxV (Option.some.inj h))
            simp only [hbeq, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_iff]
            rintro ⟨hv', ax', hsoft', _, hpar'⟩
            have hwV : nodeStr stTree.revText (stTree.nodes[i]'hi) =
                nodeStr st.revText (st.nodes[vId]'hvId) :=
              Option.some.inj (hv'.symm.trans hvEq)
            rw [hwV] at hsoft' hpar'
            have haxEq : ax' = nodeStr st.revText axNd :=
              Option.some.inj ((isSoftWeinerLink_iff.mp hsoft').1.symm.trans hwlV)
            rw [haxEq] at hpar'
            exact hpxV (hv.node_inj pxId hpxId vId hvId (Option.some.inj (hpxPar.symm.trans hpar')))
        · have hlfF : axNd.isLeaf = false := by cases h : axNd.isLeaf <;> simp_all
          have hnotLeaf : ¬ IsLeafNode S (nodeStr st.revText axNd) := by
            intro h; exact hlf ((hv.isLeaf_iff tgtId hTgt).mpr h)
          simp only [dec1, hlfF, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_iff,
            typeIII1Cond_iff]
          rintro ⟨hv', ax', hsoft', haxLeaf', _⟩
          have hwV : nodeStr stTree.revText (stTree.nodes[i]'hi) =
              nodeStr st.revText (st.nodes[vId]'hvId) :=
            Option.some.inj (hv'.symm.trans hvEq)
          rw [hwV] at hsoft'
          have haxEq : ax' = nodeStr st.revText axNd :=
            Option.some.inj ((isSoftWeinerLink_iff.mp hsoft').1.symm.trans hwlV)
          exact hnotLeaf (haxEq ▸ haxLeaf')
      have hdec1_lt : ∀ i, dec1 = some i → i < stTree.nodes.size := by
        intro i hEq; dsimp only [dec1] at hEq
        split_ifs at hEq
        cases h : axNd.slink with
        | none => rw [h] at hEq; simp at hEq
        | some xId =>
          rw [h] at hEq; dsimp only at hEq
          split_ifs at hEq
          simp only [Option.some.injEq] at hEq; omega
      have hpIII2_spec :
          (∀ i (hi : i < stTree.nodes.size),
            pIII2.1 = some i ↔ typeIII2Cond S a (nodeStr stTree.revText (stTree.nodes[i]'hi))) ∧
          (∀ i, pIII2.1 = some i → i < stTree.nodes.size) ∧
          pIII2.2 ≤ 2 * btreeOpBound σ := by
        by_cases hlf : axNd.isLeaf = true
        · have haxLeaf : IsLeafNode S (nodeStr st.revText axNd) := (hv.isLeaf_iff tgtId hTgt).mp hlf
          have haxSufEq : axNd.suffixLen = axNd.depth := hv.leaf_suffixLen tgtId hTgt hlf
          have haxStrEq : nodeStr st.revText axNd =
              (st.revText.toList.take axNd.suffixLen).reverse :=
            nodeStr_of_suffixLen_eq_depth haxSufEq
          by_cases hlt : axNd.suffixLen < st.revText.size
          · set d := st.revText[axNd.suffixLen]'hlt
            have hdSuf : d :: nodeStr st.revText axNd <:+ S := by
              rw [haxStrEq]
              exact (revText_getElem_cons_suffix hv.revText_eq hlt).2
            have hdaxLeaf : IsLeafNode S (d :: nodeStr st.revText axNd) :=
              isLeafNode_iff.mpr ⟨hdSuf, List.cons_ne_nil d _⟩
            have hdaxNode : IsSuffixTreeNode S (d :: nodeStr st.revText axNd) :=
              isSuffixTreeNode_iff.mpr (Or.inr (Or.inr hdaxLeaf))
            have hwl_d_ax : weinerLink S d (nodeStr st.revText axNd) =
                some (d :: nodeStr st.revText axNd) :=
              (isHardWeinerLink_eq_iff.mp (isHardWeinerLink_iff.mpr hdaxNode)).1
            obtain ⟨daxId, hdaxId, hdaxStr⟩ := hv.node_surj _ hdaxNode
            have hlook1 : BTree.lookup d axNd.wlinks = some (daxId, true) := by
              rw [hv.wlinks_spec tgtId hTgt d daxId true]
              refine ⟨hdaxId, by rw [hdaxStr]; exact hwl_d_ax, ?_⟩
              simp only [true_iff, hdaxStr]; exact isHardWeinerLink_iff.mpr hdaxNode
            have hc1 : (BTree.lookupQ d axNd.wlinks).countQueries BTree.orderOracle + 1 ≤
                btreeOpBound σ :=
              btree_lookupQ_cost_le (hv.wlinks_wf tgtId hTgt)
                ((hv.wlinks_size_le_alphabet hTgt).trans hσ) d
            have hc2 : (BTree.lookupQ d (st.nodes[p_axId]'hpaxId).wlinks).countQueries
                BTree.orderOracle + 1 ≤ btreeOpBound σ :=
              btree_lookupQ_cost_le (hv.wlinks_wf p_axId hpaxId)
                ((hv.wlinks_size_le_alphabet hpaxId).trans hσ) d
            have huniqD : ∀ d', d' :: nodeStr st.revText axNd <:+ S → d' = d := by
              intro d' hd'
              obtain ⟨p1, hp1⟩ := hd'
              obtain ⟨p2, hp2⟩ := hdSuf
              have hlen : p1.length = p2.length := by
                have h1 := congrArg List.length hp1
                have h2 := congrArg List.length hp2
                simp only [List.length_append, List.length_cons] at h1 h2; omega
              have hdrop := congrArg (List.drop p1.length) (hp1.trans hp2.symm)
              rw [List.drop_left, hlen, List.drop_left] at hdrop
              exact (List.cons.inj hdrop).1
            dsimp only [pIII2]
            simp only [hlf, ↓reduceIte, hlt, ↓reduceDIte, BTree.eval_lookupQ]
            rw [show BTree.lookup (st.revText[axNd.suffixLen]'hlt) axNd.wlinks =
              some (daxId, true) from hlook1]
            simp only [hpaxId, ↓reduceDIte]
            dsimp only [d] at hc1 hc2
            cases hlook2 : BTree.lookup (st.revText[axNd.suffixLen]'hlt)
                (st.nodes[p_axId]'hpaxId).wlinks with
            | none =>
              dsimp only
              have hwlPaxNone : weinerLink S d (nodeStr st.revText (st.nodes[p_axId]'hpaxId)) =
                  none := by
                by_contra hne
                obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.mp hne
                obtain ⟨j, hj, hjStr⟩ := hv.node_surj y (weinerLink_eq_some_iff.mp hy).2.1
                have hlk : BTree.lookup d (st.nodes[p_axId]'hpaxId).wlinks =
                    some (j, decide (y = d :: nodeStr st.revText (st.nodes[p_axId]'hpaxId))) := by
                  rw [hv.wlinks_spec p_axId hpaxId d j]
                  refine ⟨hj, by rw [hjStr]; exact hy, ?_⟩
                  rw [hjStr, isHardWeinerLink_eq_iff, decide_eq_true_eq]
                  exact ⟨fun h => ⟨hy, h⟩, fun h => h.2⟩
                change BTree.lookup d (st.nodes[p_axId]'hpaxId).wlinks = none at hlook2
                rw [hlook2] at hlk; simp at hlk
              refine ⟨fun i hi => ?_, fun _ h => by simp at h, by omega⟩
              simp only [reduceCtorEq, false_iff, typeIII2Cond_iff]
              rintro ⟨v', ax', hv', hsoft', _, hpar', d', hd', hwl'⟩
              have hv'Eq : v' = nodeStr st.revText (st.nodes[vId]'hvId) :=
                Option.some.inj (hv'.symm.trans hvEq)
              subst hv'Eq
              have haxEq : ax' = nodeStr st.revText axNd :=
                Option.some.inj ((isSoftWeinerLink_iff.mp hsoft').1.symm.trans hwlV)
              subst haxEq
              have hwEq : nodeStr stTree.revText (stTree.nodes[i]'hi) =
                  nodeStr st.revText (st.nodes[p_axId]'hpaxId) :=
                Option.some.inj (hpar'.symm.trans hpaxPar)
              have hdEq : d' = d := huniqD d' hd'
              subst hdEq
              rw [hwEq, hwlPaxNone] at hwl'; simp at hwl'
            | some pair2 =>
              dsimp only
              rcases pair2 with ⟨tId, h2⟩
              change BTree.lookup d (st.nodes[p_axId]'hpaxId).wlinks = some (tId, h2) at hlook2
              obtain ⟨htId, hwl2, _⟩ := (hv.wlinks_spec p_axId hpaxId d tId h2).mp hlook2
              by_cases htEq : tId = daxId
              · subst htEq
                simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq, typeIII2Cond_iff]
                refine ⟨fun i hi => ?_, fun i hEq => by omega, by omega⟩
                constructor
                · rintro rfl
                  rw [hstrEq p_axId hpaxId hi]
                  exact ⟨_, _, hvEq, hsoft, haxLeaf, hpaxPar, d, hdSuf, hdaxStr ▸ hwl2⟩
                · rintro ⟨v', ax', hv', hsoft', _, hpar', _⟩
                  have hv'Eq : v' = nodeStr st.revText (st.nodes[vId]'hvId) :=
                    Option.some.inj (hv'.symm.trans hvEq)
                  subst hv'Eq
                  have haxEq : ax' = nodeStr st.revText axNd :=
                    Option.some.inj ((isSoftWeinerLink_iff.mp hsoft').1.symm.trans hwlV)
                  subst haxEq
                  have hwEq : nodeStr stTree.revText (stTree.nodes[i]'hi) =
                      nodeStr st.revText (st.nodes[p_axId]'hpaxId) :=
                    Option.some.inj (hpar'.symm.trans hpaxPar)
                  exact (hpreState.node_inj i hi p_axId (by omega)
                    (hwEq.trans (hstrEq p_axId hpaxId (by omega)).symm)).symm
              · have hbeq : (tId == daxId) = false := beq_false_of_ne htEq
                simp only [hbeq, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_iff,
                  typeIII2Cond_iff]
                refine ⟨fun i hi => ?_, fun _ h => by simp at h, by omega⟩
                rintro ⟨v', ax', hv', hsoft', _, hpar', d', hd', hwl'⟩
                have hv'Eq : v' = nodeStr st.revText (st.nodes[vId]'hvId) :=
                  Option.some.inj (hv'.symm.trans hvEq)
                subst hv'Eq
                have haxEq : ax' = nodeStr st.revText axNd :=
                  Option.some.inj ((isSoftWeinerLink_iff.mp hsoft').1.symm.trans hwlV)
                subst haxEq
                have hwEq : nodeStr stTree.revText (stTree.nodes[i]'hi) =
                    nodeStr st.revText (st.nodes[p_axId]'hpaxId) :=
                  Option.some.inj (hpar'.symm.trans hpaxPar)
                have hdEq : d' = d := huniqD d' hd'
                subst hdEq
                rw [hwEq, hwl2] at hwl'
                exact htEq (hv.node_inj tId htId daxId hdaxId
                  ((Option.some.inj hwl').trans hdaxStr.symm))
          · dsimp only [pIII2]
            simp only [hlf, ↓reduceIte, hlt, ↓reduceDIte]
            refine ⟨fun i hi => ?_, fun _ h => by simp at h, by omega⟩
            simp only [reduceCtorEq, false_iff, typeIII2Cond_iff]
            rintro ⟨v', ax', hv', hsoft', _, _, d', hd', _⟩
            have hv'Eq : v' = nodeStr st.revText (st.nodes[vId]'hvId) :=
              Option.some.inj (hv'.symm.trans hvEq)
            subst hv'Eq
            have haxEq : ax' = nodeStr st.revText axNd :=
              Option.some.inj ((isSoftWeinerLink_iff.mp hsoft').1.symm.trans hwlV)
            subst haxEq
            have h1 := hd'.length_le
            have h2 : (nodeStr st.revText axNd).length = axNd.depth :=
              length_nodeStr (hv.depth_le_suffixLen tgtId hTgt) (hv.suffixLen_le tgtId hTgt)
            have h3 := hv.revText_size_eq
            simp only [List.length_cons] at h1; omega
        · have hlfF : axNd.isLeaf = false := by cases h : axNd.isLeaf <;> simp_all
          have hnotLeaf : ¬ IsLeafNode S (nodeStr st.revText axNd) := by
            intro h; exact hlf ((hv.isLeaf_iff tgtId hTgt).mpr h)
          dsimp only [pIII2]
          simp only [hlfF, Bool.false_eq_true, ↓reduceIte]
          refine ⟨fun i hi => ?_, fun _ h => by simp at h, by omega⟩
          simp only [reduceCtorEq, false_iff, typeIII2Cond_iff]
          rintro ⟨v', ax', hv', hsoft', haxLeaf', _, _⟩
          have hv'Eq : v' = nodeStr st.revText (st.nodes[vId]'hvId) :=
            Option.some.inj (hv'.symm.trans hvEq)
          subst hv'Eq
          have haxEq : ax' = nodeStr st.revText axNd :=
            Option.some.inj ((isSoftWeinerLink_iff.mp hsoft').1.symm.trans hwlV)
          exact hnotLeaf (haxEq ▸ haxLeaf')
      have htgt : NFTargetsSpec stTree S a
          (if vId == uId then none else some uId) inc2 dec1 pIII2.1 :=
        { inc1_iff := hinc1Iff, inc1_lt := hinc1Lt
          inc2_iff := hinc2_iff, inc2_lt := hinc2_lt
          dec1_iff := hdec1_iff, dec1_lt := hdec1_lt
          dec2_iff := hpIII2_spec.1, dec2_lt := hpIII2_spec.2.1 }
      obtain ⟨hvFin, hnodup, hfinset⟩ := applyNFAndDelta_spec hS ha hpreState htgt
      refine ⟨hvFin, hnodup, hfinset, ?_⟩
      unfold weinerPotential prependCharge
      have hwlCopy := card_weinerLinks_cons_ge_soft hS ha hvEq hsoft
      have hclimb1 : cClimbV ≤ (climbedToV S a).card * btreeOpBound σ + btreeOpBound σ := by
        simpa [Nat.add_mul, Nat.one_mul] using hclimbCost
      have hclimb2 : cClimbZ ≤ (climbedVtoZ S a).card * btreeOpBound σ + btreeOpBound σ := by
        simpa [Nat.add_mul, Nat.one_mul] using hclimbZCost
      have htree' : cTree ≤
          (climbedToV S a).card * btreeOpBound σ + (climbedVtoZ S a).card * btreeOpBound σ +
            3 * btreeOpBound σ +
            ((a :: S).toFinset.filter fun d =>
              (weinerLink (a :: S) d (nodeStr st.revText axNd)).isSome).card +
            1 := by
        simpa [Nat.add_mul, Nat.add_assoc] using htreeCost
      have hdepthMul : 2 * btreeOpBound σ * (climbedToV S a).card +
          2 * btreeOpBound σ * (climbedVtoZ S a).card +
          2 * btreeOpBound σ * treeDepth (a :: S) (a :: S) ≤
          2 * btreeOpBound σ * treeDepth S S + 6 * btreeOpBound σ := by
        have := Nat.mul_le_mul_left (2 * btreeOpBound σ) hdepthPot
        simp only [Nat.mul_add] at this
        have h6 : 2 * btreeOpBound σ * 3 = 6 * btreeOpBound σ := by omega
        omega
      have hcomm1 : 2 * btreeOpBound σ * (climbedToV S a).card =
          (climbedToV S a).card * btreeOpBound σ + (climbedToV S a).card * btreeOpBound σ := by
        rw [Nat.two_mul, Nat.add_mul, Nat.mul_comm]
      have hcomm2 : 2 * btreeOpBound σ * (climbedVtoZ S a).card =
          (climbedVtoZ S a).card * btreeOpBound σ + (climbedVtoZ S a).card * btreeOpBound σ := by
        rw [Nat.two_mul, Nat.add_mul, Nat.mul_comm]
      have hcIII2 := hpIII2_spec.2.2
      simp only [List.length_cons] at hwlBoundCons ⊢
      omega

/-- `prependStep` preserves `ValidState sentinel _ (a :: S)`. -/
theorem prependStep_valid {sentinel a : α} {S : List α} {st : WeinerNFState α}
    (hv : ValidState sentinel st S) (ha : a ≠ sentinel) :
    ValidState sentinel (prependStep st a).state (a :: S) :=
  (prependStep_spec hv ha le_rfl).1

/-- `(prependStep st a).delta` decodes to a duplicate-free listing of
`symmDiff (posNetFreq (a :: S)) (posNetFreq S)` (Problem 1, `prob:online_NF_right_to_left`). -/
theorem prependStep_delta_spec {sentinel a : α} {S : List α} {st : WeinerNFState α}
    (hv : ValidState sentinel st S) (ha : a ≠ sentinel) :
    let decoded := (prependStep st a).delta.map fun t => (decodeSpan (a :: S) t.1 t.2.1, t.2.2)
    decoded.Nodup ∧ decoded.toFinset = symmDiff (posNetFreq (a :: S)) (posNetFreq S) :=
  ⟨(prependStep_spec hv ha le_rfl).2.1, (prependStep_spec hv ha le_rfl).2.2.1⟩

/-- Exact single-step amortized potential inequality for `prependStep st a` (`lem:Weiner_time` and
`Theorem 1`): `cost + Φ_σ(a :: S) ≤ (13 * B(σ) + 5) + Φ_σ(S)`. -/
theorem prependStep_potential_le {sentinel a : α} {S : List α} {st : WeinerNFState α} {σ : ℕ}
    (hv : ValidState sentinel st S) (ha : a ≠ sentinel) (hσ : S.toFinset.card ≤ σ) :
    (prependStep st a).cost + weinerPotential σ (a :: S) ≤
      prependCharge σ + weinerPotential σ S :=
  (prependStep_spec hv ha hσ).2.2.2

/-- Explicit `O(log σ)` amortized per-character charge bound: for `σ ≥ 1`,
`prependCharge σ ≤ 52 * Nat.log 2 σ + 70`. -/
theorem prependCharge_le_log {σ : ℕ} (hσ : 1 ≤ σ) :
    prependCharge σ ≤ 52 * Nat.log 2 σ + 70 := by
  unfold prependCharge
  have := btreeOpBound_le_log hσ
  omega

/-- The tree depth of the single-character sentinel leaf `[sentinel]` is `1`. -/
theorem treeDepth_singleton (sentinel : α) :
    treeDepth [sentinel] [sentinel] = 1 := by
  have hpar : parentNode [sentinel] [sentinel] = some [] := by
    rw [parentNode_eq_some_iff]
    refine ⟨isSuffixTreeNode_nil _, List.nil_prefix, by simp, fun x hx _ _ => ?_⟩
    rcases isSuffixTreeNode_iff.mp hx with rfl | hint | hleaf
    · exact Or.inl rfl
    · have h2 : 2 ≤ occ [sentinel] x :=
        (isInternalBranchingNode_iff.mp hint).trans (card_rightExt_le_occ [sentinel] x)
      have h1 : occ [sentinel] x ≤ 1 := by
        rw [occ_eq_card]
        have hsub : occPositions [sentinel] x ⊆ Finset.range 1 := fun i hi =>
          Finset.mem_range.mpr (mem_occPositions_iff.mp hi).1
        exact (Finset.card_le_card hsub).trans (by rw [Finset.card_range])
      omega
    · obtain ⟨hsuf, hne⟩ := isLeafNode_iff.mp hleaf
      rw [List.suffix_cons_iff] at hsuf
      rcases hsuf with rfl | hnil
      · exact Or.inr rfl
      · exact absurd (List.suffix_nil.mp hnil) hne
  have hedge : IsEdge [sentinel] [] [sentinel] :=
    isEdge_iff_parentNode.mpr
      ⟨isSuffixTreeNode_iff.mpr (Or.inr (Or.inr (isLeafNode_iff.mpr ⟨List.suffix_rfl, by simp⟩))),
       hpar⟩
  rw [treeDepth_eq_succ_of_isEdge hedge, treeDepth_nil]

/-- Initial amortized potential on `[sentinel]`: `Φ_σ([sentinel]) ≤ 2 * B(σ) + 3`. -/
theorem weinerPotential_singleton_le (σ : ℕ) (sentinel : α) :
    weinerPotential σ [sentinel] ≤ 2 * btreeOpBound σ + 3 := by
  unfold weinerPotential
  rw [treeDepth_singleton, List.length_singleton]
  omega

end Papers.arxiv_2410_06837
