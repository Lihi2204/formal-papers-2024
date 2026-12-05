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

public import Papers.arxiv_2410_06837.WeinerState

import Mathlib.Tactic.Linarith

/-!
# Online Net-Frequency Query Operations (`Single-NF`, `All-NF`, `All-NF-Extract`)

This module implements and verifies the three query operations of Section 4.5 (Corollaries 2–4,
`main.tex:1127-1154`) on `WeinerNFState α`:

* `singleNFStep`: answers `Single-NF` for any pattern `P` of length `m` in worst-case
  `O(m log σ)` time (`≤ (btreeOpBound σ + 1) * m + 1`).
* `allNFStep`: reports all pairs `(w, φ_S(w)) ∈ NF^+(S)` as `(startPos, len, nf)` spans in
  output-optimal time `|NF^+(S)| + 1`.
* `allNFExtractStep`: reports all extracted pairs `(w, |w| · φ_S(w))` as
  `(startPos, len, len * nf)` spans in output-optimal time `|NF^+(S)| + 1`.

## Main definitions

* `matchEdgeChars`, `singleNFWalk`, `singleNFStep`
* `allNFStep`, `allNFExtractStep`

## Main results

* `singleNFStep_spec` (`Corollary 2`, `main.tex:1127-1132`).
* `allNFStep_spec` (`Corollary 3`, `main.tex:1136-1141`).
* `allNFExtractStep_spec` (`Corollary 4`, `main.tex:1149-1154`).
-/

public section

namespace Papers.arxiv_2410_06837

open Cslib.DataStructure

/-! ### `Single-NF` query (`Corollary 2`, `main.tex:1127-1132`) -/

/-- Compares `rem` characters of pattern `P` starting at `pos` against the suffix of length
`suffixLen` starting at depth `baseDepth`, returning `(allMatched, comparisonsUsed)`. -/
def matchEdgeChars {α : Type} [DecidableEq α] (revText : Array α)
    (suffixLen baseDepth : ℕ) (P : List α) : ℕ → ℕ → Bool × ℕ
  | _, 0 => (true, 0)
  | pos, rem + 1 =>
    if hpos : pos < P.length then
      if hrev : suffixLen - 1 - baseDepth < revText.size then
        if P[pos]'hpos == revText[suffixLen - 1 - baseDepth]'hrev then
          let r := matchEdgeChars revText suffixLen (baseDepth + 1) P (pos + 1) rem
          (r.1, r.2 + 1)
        else (false, 1)
      else (false, 1)
    else (false, 1)

private theorem matchEdgeChars_cost_le {α : Type} [DecidableEq α] (revText : Array α)
    (suffixLen baseDepth : ℕ) (P : List α) (pos rem : ℕ) :
    (matchEdgeChars revText suffixLen baseDepth P pos rem).2 ≤ rem := by
  induction rem generalizing baseDepth pos with
  | zero => simp [matchEdgeChars]
  | succ rem ih =>
    unfold matchEdgeChars
    split_ifs
    · dsimp only; have := ih (baseDepth + 1) (pos + 1); omega
    · dsimp only; omega
    · dsimp only; omega
    · dsimp only; omega

private theorem matchEdgeChars_spec {α : Type} [DecidableEq α] {revText : Array α} {S : List α}
    {nd : STNode α} (hrev : revText.toList.reverse = S)
    (hd : nd.depth ≤ nd.suffixLen) (hk : nd.suffixLen ≤ revText.size)
    {P : List α} {pos baseDepth rem : ℕ}
    (hremP : pos + rem ≤ P.length) (hremD : baseDepth + rem ≤ nd.depth) :
    (matchEdgeChars revText nd.suffixLen baseDepth P pos rem).1 = true ↔
      ∀ k (hklt : k < rem), P[pos + k]'(by omega) =
        (nodeStr revText nd)[baseDepth + k]'(by rw [length_nodeStr hd hk]; omega) := by
  induction rem generalizing baseDepth pos with
  | zero => simp [matchEdgeChars]
  | succ rem ih =>
    have hpos : pos < P.length := by omega
    have hrev_lt : nd.suffixLen - 1 - baseDepth < revText.size := by omega
    have hget : revText[nd.suffixLen - 1 - baseDepth]'hrev_lt =
        (nodeStr revText nd)[baseDepth]'(by rw [length_nodeStr hd hk]; omega) := by
      have hSlen : S.length = revText.size := by rw [← hrev, List.length_reverse]; simp
      have hch := revText_getElem_eq_suffix_getElem hrev hk (by omega : baseDepth < nd.suffixLen)
      have hstr := nodeStr_eq_decodeSpan (nd := nd) hrev (by omega)
      rw [hch]
      have hget' : (decodeSpan S (S.length - nd.suffixLen) nd.depth)[baseDepth]'(by
          rw [← hstr, length_nodeStr hd hk]; omega) =
          (S.drop (S.length - nd.suffixLen))[baseDepth]'(by rw [List.length_drop]; omega) :=
        getElem_decodeSpan _
      simpa only [hstr] using hget'.symm
    unfold matchEdgeChars
    simp only [hpos, hrev_lt, ↓reduceDIte]
    by_cases hEq : P[pos]'hpos = revText[nd.suffixLen - 1 - baseDepth]'hrev_lt
    · simp only [hEq, beq_self_eq_true, ↓reduceIte]
      rw [ih (by omega) (by omega)]
      constructor
      · intro h k hk
        cases k with
        | zero => simpa only [Nat.add_zero, ← hget] using hEq
        | succ k' =>
          have := h k' (by omega)
          simpa only [Nat.add_assoc, Nat.add_comm 1 k'] using this
      · intro h k hk
        have := h (k + 1) (by omega)
        simpa only [Nat.add_assoc, Nat.add_comm 1 k] using this
    · have hbeq : (P[pos]'hpos == revText[nd.suffixLen - 1 - baseDepth]'hrev_lt) = false :=
        beq_false_of_ne hEq
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, false_iff, not_forall]
      refine ⟨0, by omega, ?_⟩
      simpa only [Nat.add_zero, ← hget] using hEq

/-- Recursive suffix-tree traversal for `Single-NF` queries, counting exact `BTree.lookupQ`
comparisons and edge character comparisons. -/
def singleNFWalk {α : Type} [LinearOrder α] (st : WeinerNFState α) (P : List α) :
    ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | cur, pos, accCost, 0 =>
    if hcur : cur < st.nodes.size then
      if pos == P.length then ((st.nodes[cur]'hcur).nf, accCost + 1) else (0, accCost + 1)
    else (0, accCost + 1)
  | cur, pos, accCost, fuel + 1 =>
    if hcur : cur < st.nodes.size then
      if hpos : pos < P.length then
        let nd := st.nodes[cur]'hcur
        let c := P[pos]'hpos
        let q := BTree.lookupQ c nd.children
        let qCost := q.countQueries BTree.orderOracle + 1
        match q.eval BTree.orderOracle with
        | none => (0, accCost + qCost)
        | some childId =>
          if hch : childId < st.nodes.size then
            let ch := st.nodes[childId]'hch
            let edgeLen := ch.depth - nd.depth
            let rem := min edgeLen (P.length - pos)
            let mr := matchEdgeChars st.revText ch.suffixLen nd.depth P pos rem
            if !mr.1 then
              (0, accCost + qCost + mr.2)
            else if pos + edgeLen < P.length then
              singleNFWalk st P childId (pos + edgeLen) (accCost + qCost + mr.2) fuel
            else if pos + edgeLen == P.length then
              (ch.nf, accCost + qCost + mr.2 + 1)
            else
              (0, accCost + qCost + mr.2 + 1)
          else (0, accCost + qCost)
      else
        ((st.nodes[cur]'hcur).nf, accCost + 1)
    else (0, accCost + 1)

/-- Executable `Single-NF` query (`Corollary 2`, `main.tex:1127-1132`): returns `(φ_S(P), cost)`. -/
def singleNFStep {α : Type} [LinearOrder α] (st : WeinerNFState α) (P : List α) : ℕ × ℕ :=
  singleNFWalk st P 0 0 0 P.length

private theorem netFreq_eq_zero_of_not_node {α : Type} [DecidableEq α] {sentinel : α}
    {S P : List α} (hS : EndsWithUniqueSentinel sentinel S) (hnot : ¬ IsSuffixTreeNode S P) :
    netFreq S P = 0 := by
  by_contra hne
  have hmr := isMaximalRepeat_of_netFreq_pos (by omega : 0 < netFreq S P)
  have hint : IsInternalBranchingNode S P :=
    isInternalBranchingNode_iff.mpr
      (hS.isRightMaximal_iff_two_le_card_rightExt.mp (isMaximalRepeat_iff.mp hmr).2)
  exact hnot (isSuffixTreeNode_iff.mpr (Or.inr (Or.inl hint)))

private theorem singleNFWalk_spec {α : Type} [LinearOrder α] {sentinel : α}
    {st : WeinerNFState α} {S P : List α} {σ : ℕ}
    (hv : ValidState sentinel st S) (hσ : S.toFinset.card ≤ σ) :
    ∀ fuel cur (hcur : cur < st.nodes.size) pos accCost,
      pos ≤ P.length →
      P.length - pos ≤ fuel →
      nodeStr st.revText (st.nodes[cur]'hcur) = P.take pos →
      let res := singleNFWalk st P cur pos accCost fuel
      res.1 = netFreq S P ∧
        res.2 ≤ accCost + (btreeOpBound σ + 1) * (P.length - pos) + 1 := by
  intro fuel
  induction fuel with
  | zero =>
    intro cur hcur pos accCost hle hfuel hstr
    have hposEq : pos = P.length := by omega
    subst hposEq
    have hstrP : nodeStr st.revText (st.nodes[cur]'hcur) = P := by
      simpa only [List.take_length] using hstr
    simp only [singleNFWalk, hcur, ↓reduceDIte, beq_self_eq_true, ↓reduceIte,
      hv.nf_eq cur hcur, hstrP, Nat.sub_self, Nat.mul_zero, Nat.add_zero]
    exact ⟨trivial, le_rfl⟩
  | succ fuel ih =>
    intro cur hcur pos accCost hle hfuel hstr
    unfold singleNFWalk
    simp only [hcur, ↓reduceDIte]
    by_cases hpos : pos < P.length
    · simp only [hpos, ↓reduceDIte]
      set nd := st.nodes[cur]'hcur
      set c := P[pos]'hpos
      set q := BTree.lookupQ c nd.children
      have hqEval : q.eval BTree.orderOracle = BTree.lookup c nd.children := BTree.eval_lookupQ c
      have hqCost : q.countQueries BTree.orderOracle + 1 ≤ btreeOpBound σ :=
        btree_lookupQ_cost_le (hv.children_wf cur hcur)
          ((hv.children_size_le_alphabet hcur).trans hσ) c
      have hndDepth : nd.depth = pos := by
        have hlen := length_nodeStr (hv.depth_le_suffixLen cur hcur) (hv.suffixLen_le cur hcur)
        rw [hstr, List.length_take, Nat.min_eq_left hle] at hlen
        exact hlen.symm
      have hwc_pre : nodeStr st.revText nd ++ [c] <+: P := by
        rw [hstr, ← List.take_succ_eq_append_getElem hpos]
        exact List.take_prefix (pos + 1) P
      have hBmul : btreeOpBound σ + (P.length - pos) ≤
          (btreeOpBound σ + 1) * (P.length - pos) := by
        have h1 : btreeOpBound σ * 1 ≤ btreeOpBound σ * (P.length - pos) :=
          Nat.mul_le_mul_left _ (by omega)
        rw [Nat.add_mul, Nat.one_mul]; omega
      rw [hqEval]
      cases hlook : BTree.lookup c nd.children with
      | none =>
        refine ⟨?_, ?_⟩
        · symm
          apply netFreq_eq_zero_of_not_node hv.sentinel_ok
          intro hPnode
          have hocc_P : 0 < occ S P :=
            occ_pos_of_isInfix (fun h0 => by simp [h0] at hpos) (isInfix_of_isSuffixTreeNode hPnode)
          have hocc_wc : 0 < occ S (nodeStr st.revText nd ++ [c]) :=
            (occ_le_of_prefix hwc_pre).trans' hocc_P
          obtain ⟨l, hloc⟩ := Option.isSome_iff_exists.mp
            ((locus_isSome_iff_occ_pos (S := S)
              (List.append_ne_nil_of_right_ne_nil _ (by simp))).mpr hocc_wc)
          obtain ⟨hlNode, hwc_l, hlMin⟩ := locus_eq_some_iff.mp hloc
          have hwl : nodeStr st.revText nd <+: l := (List.prefix_append _ [c]).trans hwc_l
          have hw_ne_l : nodeStr st.revText nd ≠ l := by
            intro hEq; have := hwc_l.length_le; rw [← hEq] at this; simp at this
          have hedge : IsEdge S (nodeStr st.revText nd) l := by
            rw [isEdge_iff]
            refine ⟨hv.isNode cur hcur, hlNode, hwl, hw_ne_l, fun x hx hwx hxl => ?_⟩
            by_cases hEq : x = nodeStr st.revText nd
            · exact Or.inl hEq
            · right
              have hlt : (nodeStr st.revText nd).length < x.length := by
                have := hwx.length_le; by_contra hge
                exact hEq (hwx.eq_of_length (by omega)).symm
              have hwc_x : nodeStr st.revText nd ++ [c] <+: x := by
                have h1 := List.prefix_iff_eq_take.mp hwc_l
                have h2 := List.prefix_iff_eq_take.mp hxl
                rw [List.prefix_iff_eq_take, h2, List.take_take,
                  Nat.min_eq_left (by simp only [List.length_append, List.length_singleton]; omega)]
                exact h1
              have hlx := hlMin x hx hwc_x
              exact hxl.eq_of_length (Nat.le_antisymm hxl.length_le hlx.length_le)
          obtain ⟨j, hj, hjStr⟩ := hv.node_surj l hlNode
          have hjLook : BTree.lookup c nd.children = some j :=
            (hv.children_spec cur hcur c j).mpr
              ⟨hj, by rw [hjStr]; exact outEdgeChar_iff.mpr ⟨hedge, hwc_l⟩⟩
          rw [hlook] at hjLook; simp at hjLook
        · dsimp only; omega
      | some childId =>
        obtain ⟨hch, hout⟩ := (hv.children_spec cur hcur c childId).mp hlook
        simp only [hch, ↓reduceDIte]
        set ch := st.nodes[childId]'hch
        obtain ⟨hedge, hwc_ch⟩ := outEdgeChar_iff.mp hout
        obtain ⟨_, hchNode, hw_ch, hw_ne_ch, hchMax⟩ := isEdge_iff.mp hedge
        have hndLen : (nodeStr st.revText nd).length = nd.depth :=
          length_nodeStr (hv.depth_le_suffixLen cur hcur) (hv.suffixLen_le cur hcur)
        have hchLen : (nodeStr st.revText ch).length = ch.depth :=
          length_nodeStr (hv.depth_le_suffixLen childId hch) (hv.suffixLen_le childId hch)
        have hchGt : nd.depth < ch.depth := by
          have hle' := hw_ch.length_le
          rw [hchLen, hndLen] at hle'
          by_contra hge
          exact hw_ne_ch (hw_ch.eq_of_length (by rw [hchLen, hndLen]; omega))
        set edgeLen := ch.depth - nd.depth
        set rem := min edgeLen (P.length - pos)
        have hrem_le1 : rem ≤ edgeLen := Nat.min_le_left _ _
        have hrem_le2 : rem ≤ P.length - pos := Nat.min_le_right _ _
        set mr := matchEdgeChars st.revText ch.suffixLen nd.depth P pos rem
        have hmrCost : mr.2 ≤ rem := matchEdgeChars_cost_le _ _ _ _ _ _
        have hmrSpec := matchEdgeChars_spec (nd := ch) hv.revText_eq
          (hv.depth_le_suffixLen childId hch) (hv.suffixLen_le childId hch)
          (P := P) (pos := pos) (baseDepth := nd.depth) (rem := rem) (by omega) (by omega)
        have hloc_ch : locus S (nodeStr st.revText nd ++ [c]) = some (nodeStr st.revText ch) := by
          rw [locus_eq_some_iff]
          refine ⟨hchNode, hwc_ch, fun x hxNode hwc_x => ?_⟩
          have hlcp := isSuffixTreeNode_take_lcpLen hchNode hxNode
          set z := (nodeStr st.revText ch).take (List.lcpLen (nodeStr st.revText ch) x)
          have hle_lcp : (nodeStr st.revText nd ++ [c]).length ≤
              List.lcpLen (nodeStr st.revText ch) x := by
            rw [List.le_lcpLen_iff]
            exact ⟨hwc_ch.length_le, hwc_x.length_le,
              (List.prefix_iff_eq_take.mp hwc_ch).symm.trans (List.prefix_iff_eq_take.mp hwc_x)⟩
          have hwz : nodeStr st.revText nd <+: z := by
            rw [List.prefix_iff_eq_take, List.take_take,
              Nat.min_eq_left (by
                have := hwc_ch.length_le
                simp only [List.length_append, List.length_singleton] at hle_lcp ⊢; omega)]
            exact List.prefix_iff_eq_take.mp hw_ch
          have hzne : z ≠ nodeStr st.revText nd := by
            intro hEq
            have hlen := congrArg List.length hEq
            rw [List.length_take, Nat.min_eq_left (List.lcpLen_le_length_left _ _)] at hlen
            simp only [List.length_append, List.length_singleton] at hle_lcp; omega
          have hzCh : z = nodeStr st.revText ch :=
            (hchMax z hlcp hwz (List.take_prefix _ _)).resolve_left hzne
          have htake : (nodeStr st.revText ch).take (List.lcpLen (nodeStr st.revText ch) x) =
              x.take (List.lcpLen (nodeStr st.revText ch) x) :=
            (List.le_lcpLen_iff.mp (le_refl _)).2.2
          rw [← hzCh]; simp only [z, htake]; exact List.take_prefix _ x
        by_cases hmatch : mr.1 = true
        · simp only [hmatch, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have hall := hmrSpec.mp hmatch
          have hprefix_agree : ∀ k (hk : k < pos + rem),
              P[k]'(by omega) = (nodeStr st.revText ch)[k]'(by rw [hchLen]; omega) := by
            intro k hk
            by_cases hkpos : k < pos
            · have hknd : k < (nodeStr st.revText nd).length := by rw [hndLen]; omega
              have h1 : (nodeStr st.revText nd)[k]'hknd = P[k]'(by omega) := by
                simp only [hstr, List.getElem_take]
              have h2 : (nodeStr st.revText nd)[k]'hknd =
                  (nodeStr st.revText ch)[k]'(by rw [hchLen]; omega) :=
                List.IsPrefix.getElem hw_ch hknd
              rw [← h1, h2]
            · have h3 := hall (k - pos) (by omega)
              have hk1 : pos + (k - pos) = k := by omega
              have hk2 : nd.depth + (k - pos) = k := by omega
              simpa only [hk1, hk2] using h3
          by_cases hlt : pos + edgeLen < P.length
          · simp only [hlt, ↓reduceIte]
            have hremEq : rem = edgeLen := Nat.min_eq_left (by omega)
            have hchStr : nodeStr st.revText ch = P.take (pos + edgeLen) := by
              apply List.ext_getElem
              · rw [hchLen, List.length_take, Nat.min_eq_left (by omega)]; omega
              · intro k hk₁ hk₂
                rw [List.getElem_take]
                exact (hprefix_agree k (by omega)).symm
            have hrec := ih childId hch (pos + edgeLen)
              (accCost + (q.countQueries BTree.orderOracle + 1) + mr.2)
              (by omega) (by omega) hchStr
            refine ⟨hrec.1, ?_⟩
            have h1 : (btreeOpBound σ + 1) * edgeLen +
                (btreeOpBound σ + 1) * (P.length - (pos + edgeLen)) =
                (btreeOpBound σ + 1) * (P.length - pos) := by
              rw [← Nat.mul_add]; congr 1; omega
            have h2 : btreeOpBound σ + edgeLen ≤ (btreeOpBound σ + 1) * edgeLen := by
              have : btreeOpBound σ * 1 ≤ btreeOpBound σ * edgeLen :=
                Nat.mul_le_mul_left _ (by omega)
              rw [Nat.add_mul, Nat.one_mul]; omega
            omega
          · simp only [hlt, ↓reduceIte]
            by_cases hEqLen : pos + edgeLen = P.length
            · simp only [hEqLen, beq_self_eq_true, ↓reduceIte]
              have hremEq : rem = edgeLen := Nat.min_eq_left (by omega)
              have hchEqP : nodeStr st.revText ch = P := by
                apply List.ext_getElem
                · rw [hchLen]; omega
                · intro k hk₁ hk₂
                  exact (hprefix_agree k (by omega)).symm
              refine ⟨by rw [hv.nf_eq childId hch, hchEqP], ?_⟩
              omega
            · have hbeq : (pos + edgeLen == P.length) = false := beq_false_of_ne hEqLen
              simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
              have hremEq : rem = P.length - pos := Nat.min_eq_right (by omega)
              have hP_pre_ch : P <+: nodeStr st.revText ch := by
                rw [List.prefix_iff_eq_take]
                apply List.ext_getElem
                · rw [List.length_take, hchLen, Nat.min_eq_left (by omega)]
                · intro k hk₁ hk₂
                  rw [List.getElem_take]
                  exact hprefix_agree k (by omega)
              refine ⟨?_, ?_⟩
              · symm
                apply netFreq_eq_zero_of_not_node hv.sentinel_ok
                intro hPnode
                have hw_P : nodeStr st.revText nd <+: P := by
                  rw [hstr]; exact List.take_prefix pos P
                rcases hchMax P hPnode hw_P hP_pre_ch with h1 | h2
                · have := congrArg List.length h1
                  rw [hndLen, hndDepth] at this; omega
                · have := congrArg List.length h2; rw [hchLen] at this; omega
              · omega
        · have hfalse : mr.1 = false := by cases h : mr.1 <;> simp_all
          simp only [hfalse, Bool.not_false, ↓reduceIte]
          refine ⟨?_, ?_⟩
          · symm
            apply netFreq_eq_zero_of_not_node hv.sentinel_ok
            intro hPnode
            have hch_P : nodeStr st.revText ch <+: P :=
              (locus_eq_some_iff.mp hloc_ch).2.2 P hPnode hwc_pre
            have htrue : mr.1 = true := hmrSpec.mpr fun k hk => by
              have h2 : (nodeStr st.revText ch)[nd.depth + k]'(by rw [hchLen]; omega) =
                  P[nd.depth + k]'(by have := hch_P.length_le; rw [hchLen] at this; omega) :=
                List.IsPrefix.getElem hch_P (by rw [hchLen]; omega)
              have hk' : nd.depth + k = pos + k := by omega
              simpa only [hk'] using h2.symm
            rw [hfalse] at htrue; simp at htrue
          · omega
    · simp only [hpos, ↓reduceDIte]
      have hposEq : pos = P.length := by omega
      subst hposEq
      have hstrP : nodeStr st.revText (st.nodes[cur]'hcur) = P := by
        simpa only [List.take_length] using hstr
      refine ⟨by rw [hv.nf_eq cur hcur, hstrP], by omega⟩

/-- **Correctness and `O(m log σ)` Worst-Case Complexity of `Single-NF` (`Corollary 2`,
`main.tex:1127-1132`)**: for any valid state representing `S` over an alphabet of size `≤ σ`
and any query pattern `P` of length `m`, `singleNFStep st P` returns `φ_S(P)` in at most
`(btreeOpBound σ + 1) * P.length + 1` steps. -/
theorem singleNFStep_spec {α : Type} [LinearOrder α] {sentinel : α}
    {st : WeinerNFState α} {S P : List α} {σ : ℕ}
    (hv : ValidState sentinel st S) (hσ : S.toFinset.card ≤ σ) :
    (singleNFStep st P).1 = netFreq S P ∧
      (singleNFStep st P).2 ≤ (btreeOpBound σ + 1) * P.length + 1 := by
  have h := singleNFWalk_spec (P := P) hv hσ P.length 0 hv.nodes_pos 0 0
    (Nat.zero_le _) (by omega) (by rw [hv.root_str]; rfl)
  simpa only [singleNFStep, Nat.sub_zero, Nat.zero_add] using h

/-! ### `All-NF` and `All-NF-Extract` queries (`Corollaries 3–4`, `main.tex:1136-1154`) -/

/-- Executable `All-NF` query (`Corollary 3`, `main.tex:1136-1141`): returns
`(list of (startPos, len, nf), cost)` in output-optimal `O(|NF^+(S)|)` time. -/
def allNFStep {α : Type} (st : WeinerNFState α) : List (ℕ × ℕ × ℕ) × ℕ :=
  let entries := st.active.toList.map fun id =>
    if h : id < st.nodes.size then
      let nd := st.nodes[id]'h
      (st.revText.size - nd.suffixLen, nd.depth, nd.nf)
    else (0, 0, 0)
  (entries, st.active.size + 1)

/-- Executable `All-NF-Extract` query (`Corollary 4`, `main.tex:1149-1154`): returns
`(list of (startPos, len, len * nf), cost)` in output-optimal `O(|NF^+(S)|)` time. -/
def allNFExtractStep {α : Type} (st : WeinerNFState α) : List (ℕ × ℕ × ℕ) × ℕ :=
  let entries := st.active.toList.map fun id =>
    if h : id < st.nodes.size then
      let nd := st.nodes[id]'h
      (st.revText.size - nd.suffixLen, nd.depth, nd.depth * nd.nf)
    else (0, 0, 0)
  (entries, st.active.size + 1)

/-- **Correctness and Output-Optimal `O(|NF^+(S)|)` Complexity of `All-NF` (`Corollary 3`,
`main.tex:1136-1141`)**: decoding the `(startPos, len, nf)` list returned by `allNFStep st`
yields a duplicate-free enumeration of `posNetFreq S`, in exact time `(posNetFreq S).card + 1`. -/
theorem allNFStep_spec {α : Type} [LinearOrder α] {sentinel : α}
    {st : WeinerNFState α} {S : List α} (hv : ValidState sentinel st S) :
    let res := allNFStep st
    let decoded := res.1.map fun e => (decodeSpan S e.1 e.2.1, e.2.2)
    decoded.Nodup ∧ decoded.toFinset = posNetFreq S ∧ res.2 = (posNetFreq S).card + 1 := by
  dsimp only
  have hcost : (allNFStep st).2 = (posNetFreq S).card + 1 := by
    simp only [allNFStep, hv.active_size_eq]
  have hSlen : st.revText.size = S.length := hv.revText_size_eq
  have hdec_eq : (allNFStep st).1.map (fun e => (decodeSpan S e.1 e.2.1, e.2.2)) =
      List.ofFn fun slot : Fin st.active.size =>
        let id := st.active[slot.1]'slot.2
        let hid := hv.active_lt slot.1 slot.2
        (nodeStr st.revText (st.nodes[id]'hid), (st.nodes[id]'hid).nf) := by
    unfold allNFStep
    rw [List.map_map]
    apply List.ext_getElem
    · simp
    · intro k hk₁ hk₂
      simp only [List.length_map, Array.length_toList] at hk₁
      simp only [List.getElem_map, Array.getElem_toList, Function.comp_apply, List.getElem_ofFn]
      have hid := hv.active_lt k hk₁
      simp only [hid, ↓reduceDIte]
      have hstr := nodeStr_eq_decodeSpan hv.revText_eq (hSlen ▸ hv.suffixLen_le _ hid)
      rw [← hSlen] at hstr
      exact Prod.ext hstr.symm rfl
  have hnodup : ((allNFStep st).1.map fun e => (decodeSpan S e.1 e.2.1, e.2.2)).Nodup := by
    rw [hdec_eq, List.nodup_ofFn]
    intro s₁ s₂ hEq
    have hstrEq : nodeStr st.revText (st.nodes[st.active[s₁.1]'s₁.2]'(hv.active_lt s₁.1 s₁.2)) =
        nodeStr st.revText (st.nodes[st.active[s₂.1]'s₂.2]'(hv.active_lt s₂.1 s₂.2)) :=
      (Prod.mk.inj hEq).1
    have hidEq := hv.node_inj _ (hv.active_lt s₁.1 s₁.2) _ (hv.active_lt s₂.1 s₂.2) hstrEq
    have hslot1 := (hv.active_inv s₁.1 s₁.2).1
    have hslot2 := (hv.active_inv s₂.1 s₂.2).1
    simp only [hidEq] at hslot1
    exact Fin.ext (Option.some.inj (hslot1.symm.trans hslot2))
  have htoFinset : ((allNFStep st).1.map fun e => (decodeSpan S e.1 e.2.1, e.2.2)).toFinset =
      posNetFreq S := by
    rw [hdec_eq]
    ext ⟨w, k⟩
    rw [List.mem_toFinset, List.mem_ofFn, mem_posNetFreq_iff]
    constructor
    · rintro ⟨slot, hEq⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
      have hid := hv.active_lt slot.1 slot.2
      have hpos := (hv.active_inv slot.1 slot.2).2
      rw [hv.nf_eq _ hid] at hpos ⊢
      exact ⟨isMaximalRepeat_of_netFreq_pos hpos, by omega, rfl⟩
    · rintro ⟨hmr, hge1, rfl⟩
      have hwNode : IsSuffixTreeNode S w :=
        isSuffixTreeNode_iff.mpr (Or.inr (Or.inl (isInternalBranchingNode_iff.mpr
          (hv.sentinel_ok.isRightMaximal_iff_two_le_card_rightExt.mp
            (isMaximalRepeat_iff.mp hmr).2))))
      obtain ⟨i, hi, hiStr⟩ := hv.node_surj w hwNode
      have hnfPos : 0 < (st.nodes[i]'hi).nf := by rw [hv.nf_eq i hi, hiStr]; omega
      obtain ⟨slot, hslot, _, hactEq⟩ := hv.activeSlot_some i hi hnfPos
      refine ⟨⟨slot, hslot⟩, ?_⟩
      simp only [hactEq, hiStr, hv.nf_eq i hi]
  exact ⟨hnodup, htoFinset, hcost⟩

/-- **Correctness and Output-Optimal `O(|NF^+(S)|)` Complexity of `All-NF-Extract` (`Corollary 4`,
`main.tex:1149-1154`)**: decoding the `(startPos, len, len * nf)` list returned by
`allNFExtractStep st` yields a duplicate-free enumeration of
`{(w, w.length * φ_S(w)) | (w, φ_S(w)) ∈ posNetFreq S}`, in exact time
`(posNetFreq S).card + 1`. -/
theorem allNFExtractStep_spec {α : Type} [LinearOrder α] {sentinel : α}
    {st : WeinerNFState α} {S : List α} (hv : ValidState sentinel st S) :
    let res := allNFExtractStep st
    let decoded := res.1.map fun e => (decodeSpan S e.1 e.2.1, e.2.2)
    decoded.Nodup ∧
      decoded.toFinset = (posNetFreq S).image (fun p => (p.1, p.1.length * p.2)) ∧
      res.2 = (posNetFreq S).card + 1 := by
  dsimp only
  have hAll := allNFStep_spec hv
  have hSlen : st.revText.size = S.length := hv.revText_size_eq
  have hmap : (allNFExtractStep st).1.map (fun e => (decodeSpan S e.1 e.2.1, e.2.2)) =
      ((allNFStep st).1.map fun e => (decodeSpan S e.1 e.2.1, e.2.2)).map
        fun p => (p.1, p.1.length * p.2) := by
    unfold allNFExtractStep allNFStep
    rw [List.map_map, List.map_map, List.map_map]
    refine List.map_congr_left fun id hidMem => ?_
    simp only [Function.comp_apply]
    have hidLt : id < st.nodes.size := by
      obtain ⟨slot, hslot, hEq⟩ := List.mem_iff_getElem.mp hidMem
      simp only [Array.length_toList] at hslot
      simp only [Array.getElem_toList] at hEq
      rw [← hEq]; exact hv.active_lt slot hslot
    simp only [hidLt, ↓reduceDIte]
    have hstr := nodeStr_eq_decodeSpan hv.revText_eq (hSlen ▸ hv.suffixLen_le id hidLt)
    have hlen := length_nodeStr (hv.depth_le_suffixLen id hidLt) (hv.suffixLen_le id hidLt)
    rw [← hSlen] at hstr
    rw [← hstr, hlen]
  have hnodup : ((allNFExtractStep st).1.map fun e => (decodeSpan S e.1 e.2.1, e.2.2)).Nodup := by
    rw [hmap]
    refine List.Nodup.map_on ?_ hAll.1
    intro p₁ hp₁ p₂ hp₂ hEq
    have hwEq : p₁.1 = p₂.1 := (Prod.mk.inj hEq).1
    have h1 := (mem_posNetFreq_iff.mp (hAll.2.1 ▸ List.mem_toFinset.mpr hp₁)).2.2
    have h2 := (mem_posNetFreq_iff.mp (hAll.2.1 ▸ List.mem_toFinset.mpr hp₂)).2.2
    exact Prod.ext hwEq (by rw [h1, h2, hwEq])
  have hfin : ((allNFExtractStep st).1.map fun e => (decodeSpan S e.1 e.2.1, e.2.2)).toFinset =
      (posNetFreq S).image (fun p => (p.1, p.1.length * p.2)) := by
    rw [hmap]
    ext q
    rw [List.mem_toFinset, List.mem_map, Finset.mem_image]
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p, hAll.2.1 ▸ List.mem_toFinset.mpr hp, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p, List.mem_toFinset.mp (hAll.2.1.symm ▸ hp), rfl⟩
  exact ⟨hnodup, hfin, by simp only [allNFExtractStep, hv.active_size_eq]⟩

end Papers.arxiv_2410_06837
