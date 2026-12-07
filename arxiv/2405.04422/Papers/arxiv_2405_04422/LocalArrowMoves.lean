module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emmanuel Graff, "Homotopy braid groups are
   torsion-free", arXiv:2405.04422 (v1), https://arxiv.org/abs/2405.04422 (DOI:
   https://doi.org/10.1093/imrn/rnaf275). Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_04422.RepeatedVanishing

import Mathlib.Tactic.Group

/-!
# Local Tail and Head Exchanges on Immersed $w$-Tree Unions

This module establishes the adjacent-tails and adjacent-heads endpoint exchange moves of Lemma 1.9
of Graff's `Homotopybraidtorsion.tex` on valid `WTreeUnion n` diagrams,
with zero global strand-disjointness restrictions:

1. **`WTreeUnion.tailsExchange` & `homotopySurgery_tailsExchange`**: swapping two adjacent tails
   on strand `s` preserves `Valid` and `homotopySurgery`.
2. **`mergedTreeMid`, `WTreeUnion.headsExchange`, & `homotopySurgery_headsExchange`**: swapping two
   adjacent heads on strand `s` introduces the explicit commutator tree `mergedTreeMid T₁ T₂`
   between them and preserves `Valid` and `homotopySurgery`.
-/

public section

namespace Papers.arxiv_2405_04422

namespace HomotopyWeldedBraidGroup

open _root_.HomotopyWeldedBraidGroup ReducedFreeGroup

section LocalExchanges

namespace WTreeUnion

private lemma strandTailAcc?_of_no_head {n : ℕ} (U : WTreeUnion n)
    (env : ℕ → ℕ → ReducedFreeGroup n) (k idx : ℕ) (acc : ReducedFreeGroup n) :
    ∀ l : List WTreeEndpoint, (∀ e ∈ l, ∃ r j, e = .tail r j) →
      strandTailAcc? U env k idx acc l = if .tail k idx ∈ l then some acc else none
  | [], _ => by simp [strandTailAcc?_eq_none_of_isEmpty]
  | e :: rest, hl => by
      rcases hl e List.mem_cons_self with ⟨r, j, rfl⟩
      rw [strandTailAcc?_tail]
      simp only [List.mem_cons]
      by_cases hkj : r = k ∧ j = idx
      · rcases hkj with ⟨rfl, rfl⟩; simp
      · have hne : WTreeEndpoint.tail k idx ≠ .tail r j := fun h ↦ by
          cases h; exact hkj ⟨rfl, rfl⟩
        simp only [hkj, hne, false_or, ↓reduceIte]
        exact strandTailAcc?_of_no_head U env k idx acc rest fun e' he' ↦
          hl e' (List.mem_cons_of_mem _ he')

private lemma strandBotAcc_of_no_head {n : ℕ} (U : WTreeUnion n)
    (env : ℕ → ℕ → ReducedFreeGroup n) (acc : ReducedFreeGroup n) :
    ∀ l : List WTreeEndpoint, (∀ e ∈ l, ∃ r j, e = .tail r j) →
      strandBotAcc U env acc l = acc
  | [], _ => strandBotAcc_nil U env acc
  | e :: rest, hl => by
      rcases hl e List.mem_cons_self with ⟨r, j, rfl⟩
      rw [strandBotAcc_tail]
      exact strandBotAcc_of_no_head U env acc rest fun e' he' ↦ hl e' (List.mem_cons_of_mem _ he')

/-- Swaps two adjacent tail endpoints `.tail k₁ idx₁` and `.tail k₂ idx₂` along strand `s`. -/
def tailsExchange {n : ℕ} (U : WTreeUnion n) (s : Fin n) (pre : List WTreeEndpoint)
    (k₁ idx₁ k₂ idx₂ : ℕ) (post : List WTreeEndpoint) : WTreeUnion n where
  trees := U.trees
  strands := fun t ↦ if t = s then pre ++ .tail k₂ idx₂ :: .tail k₁ idx₁ :: post else U.strands t

private lemma tailsExchange_trees {n : ℕ} (U : WTreeUnion n) (s : Fin n)
    (pre : List WTreeEndpoint) (k₁ idx₁ k₂ idx₂ : ℕ) (post : List WTreeEndpoint) :
    (U.tailsExchange s pre k₁ idx₁ k₂ idx₂ post).trees = U.trees := rfl

private lemma tailsExchange_strands {n : ℕ} (U : WTreeUnion n) (s : Fin n)
    (pre : List WTreeEndpoint) (k₁ idx₁ k₂ idx₂ : ℕ) (post : List WTreeEndpoint) (t : Fin n) :
    (U.tailsExchange s pre k₁ idx₁ k₂ idx₂ post).strands t =
      if t = s then pre ++ .tail k₂ idx₂ :: .tail k₁ idx₁ :: post else U.strands t := rfl

/-- Exchanging two adjacent tails on strand `s` preserves `Valid`. -/
theorem valid_tailsExchange {n : ℕ} {U : WTreeUnion n} (hU : U.Valid) {s : Fin n}
    {pre : List WTreeEndpoint} {k₁ idx₁ k₂ idx₂ : ℕ} {post : List WTreeEndpoint}
    (hstr : U.strands s = pre ++ .tail k₁ idx₁ :: .tail k₂ idx₂ :: post) :
    (U.tailsExchange s pre k₁ idx₁ k₂ idx₂ post).Valid := by
  rw [valid_iff] at hU ⊢
  have hcnt : ∀ t e, ((U.tailsExchange s pre k₁ idx₁ k₂ idx₂ post).strands t).count e =
      (U.strands t).count e := by
    intro t e
    rw [tailsExchange_strands]
    split_ifs with hts
    · subst hts
      rw [hstr, List.count_append, List.count_append, List.count_cons, List.count_cons,
        List.count_cons, List.count_cons]
      omega
    · rfl
  have hmem : ∀ t e, e ∈ (U.tailsExchange s pre k₁ idx₁ k₂ idx₂ post).strands t ↔ e ∈ U.strands t :=
    fun t e ↦ by simp only [← List.count_pos_iff, hcnt]
  refine ⟨fun k hk t ↦ ?_, fun k hk idx hidx t ↦ ?_, fun t e he ↦ ?_⟩
  · rw [hcnt]; exact hU.1 k hk t
  · rw [hcnt]; exact hU.2.1 k hk idx hidx t
  · exact hU.2.2 t e ((hmem t e).mp he)

/-- Exchanging two adjacent tails on strand `s` preserves `homotopySurgery` (Lemma 1.9). -/
theorem homotopySurgery_tailsExchange {n : ℕ} {U : WTreeUnion n} {s : Fin n}
    {pre : List WTreeEndpoint} {k₁ idx₁ k₂ idx₂ : ℕ} {post : List WTreeEndpoint}
    (hstr : U.strands s = pre ++ .tail k₁ idx₁ :: .tail k₂ idx₂ :: post) :
    (U.tailsExchange s pre k₁ idx₁ k₂ idx₂ post).homotopySurgery = U.homotopySurgery := by
  let U' := U.tailsExchange s pre k₁ idx₁ k₂ idx₂ post
  have hU'_trees : U'.trees = U.trees := rfl
  have hstep : ∀ env, unionStep U' env = unionStep U env := by
    intro env
    funext m idx
    have heval : ∀ r, evalTreeAt U' env r = evalTreeAt U env r := fun r ↦ by
      simp [evalTreeAt_def, hU'_trees]
    have htail_eq : ∀ k i l acc,
        strandTailAcc? U' env k i acc l = strandTailAcc? U env k i acc l := by
      intro k i l acc
      induction l generalizing acc with
      | nil => simp [strandTailAcc?_eq_none_of_isEmpty]
      | cons e rest ih =>
          cases e with
          | head r => simp [strandTailAcc?_head, heval r, ih]
          | tail r j => simp only [strandTailAcc?_tail]; split_ifs <;> simp [ih]
    have hswap_tail : ∀ k i acc,
        strandTailAcc? U env k i acc (pre ++ .tail k₂ idx₂ :: .tail k₁ idx₁ :: post) =
          strandTailAcc? U env k i acc (pre ++ .tail k₁ idx₁ :: .tail k₂ idx₂ :: post) := by
      intro k i acc
      rw [strandTailAcc?_append, strandTailAcc?_append]
      cases strandTailAcc? U env k i acc pre with
      | some res => rfl
      | none =>
          dsimp only
          simp only [strandTailAcc?_tail]
          split_ifs <;> rfl
    simp only [unionStep_def, hU'_trees]
    cases U.trees[m]? with
    | none => rfl
    | some T =>
        dsimp only
        split_ifs with hidx
        · set t := T.tailAt idx
          by_cases hts : t = s
          · subst hts
            simp only [U', tailsExchange_strands, ↓reduceIte, htail_eq, hstr]
            rw [hswap_tail]
          · simp only [U', tailsExchange_strands, hts, ↓reduceIte, htail_eq]
        · rfl
  have hfixed : fixedEnv U' = fixedEnv U := by
    apply Eq.symm (eq_fixedEnv_of_unionStep_eq _)
    rw [hstep, unionStep_fixedEnv]
  apply homotopySurgery_eq_of_strandBotAcc_eq
  intro t
  rw [hfixed]
  have heval : ∀ r, evalTreeAt U' (fixedEnv U) r = evalTreeAt U (fixedEnv U) r := fun r ↦ by
    simp [evalTreeAt_def, hU'_trees]
  have hbot_congr : ∀ l acc, strandBotAcc U' (fixedEnv U) acc l =
      strandBotAcc U (fixedEnv U) acc l := fun l acc ↦ by
    induction l generalizing acc with
    | nil => simp [strandBotAcc_nil]
    | cons e rest ih =>
        cases e with
        | head r => simp [strandBotAcc_head, heval r, ih]
        | tail r j => simp [strandBotAcc_tail, ih]
  rw [hbot_congr]
  by_cases hts : t = s
  · subst hts
    simp only [tailsExchange_strands, ↓reduceIte, hstr, strandBotAcc_append, strandBotAcc_tail]
  · simp only [tailsExchange_strands, hts, ↓reduceIte]

/-- Explicit commutator $w$-tree $\tilde{T}$ for `headsExchange` of `T₁` followed by `T₂`
sharing the same head strand (`c₂⁻¹ * c₁ * c₂ * c₁⁻¹`). -/
def mergedTreeMid {n : ℕ} (T₁ T₂ : ImmersedWTree n) : ImmersedWTree n :=
  let normT₁ := match T₁.headSide with | .left => T₁.body | .right => .twist T₁.body
  let normT₂ := match T₂.headSide with | .left => T₂.body | .right => .twist T₂.body
  ⟨T₂.head, .left, .branch (.twist normT₂) (.twist normT₁) 0⟩

@[simp] theorem head_mergedTreeMid {n : ℕ} (T₁ T₂ : ImmersedWTree n) :
    (mergedTreeMid T₁ T₂).head = T₂.head := by unfold mergedTreeMid; rfl

theorem tails_mergedTreeMid {n : ℕ} (T₁ T₂ : ImmersedWTree n) :
    (mergedTreeMid T₁ T₂).tails = T₂.tails ++ T₁.tails := by
  have hnorm : ∀ (T : ImmersedWTree n),
      ((match T.headSide with | .left => T.body | .right => .twist T.body).toWTreeBranch 1
        false).tails = T.tails := fun T ↦ by
    cases T.headSide <;>
      simp [ImmersedWTree.tails_eq_toWTree, ImmersedWTree.body_toWTree, WTree.tails_def]
  simp only [mergedTreeMid, ImmersedWTree.tails_eq_toWTree, ImmersedWTree.body_toWTree,
    WTree.tails_def, ImmersedWTreeBranch.toWTreeBranch_branch, WTreeBranch.tails_branch,
    ImmersedWTreeBranch.toWTreeBranch_twist, ImmersedWTreeBranch.tails_toWTreeBranch_neg, hnorm]

theorem degree_mergedTreeMid {n : ℕ} (T₁ T₂ : ImmersedWTree n) :
    (mergedTreeMid T₁ T₂).degree = T₁.degree + T₂.degree := by
  simp only [ImmersedWTree.degree_eq_toWTree, ← WTree.length_tails_eq_degree,
    ← ImmersedWTree.tails_eq_toWTree, tails_mergedTreeMid, List.length_append]
  omega

private lemma evalBranch_toWTreeBranch_perm {n : ℕ} (env : ℕ → ReducedFreeGroup n)
    (b : ImmersedWTreeBranch n) (τ : Equiv.Perm (Fin n)) (neg : Bool) (off : ℕ) :
    evalBranch env off (b.toWTreeBranch τ neg) =
      if neg then (evalBranch env off (b.toWTreeBranch τ false))⁻¹
      else evalBranch env off (b.toWTreeBranch τ false) := by
  induction b generalizing τ neg off with
  | leaf tail side twists =>
      simp only [ImmersedWTreeBranch.toWTreeBranch_leaf, evalBranch_leaf]
      cases neg
      · simp
      · have hmod : (twists + 1) % 2 = 0 ↔ twists % 2 ≠ 0 := by omega
        by_cases h : twists % 2 = 0 <;> simp_all
  | branch l r twists _ _ =>
      simp only [ImmersedWTreeBranch.toWTreeBranch_branch, evalBranch_branch]
      cases neg
      · simp
      · have hmod : (twists + 1) % 2 = 0 ↔ twists % 2 ≠ 0 := by omega
        by_cases h : twists % 2 = 0 <;> simp_all
  | twist s ihs =>
      cases neg
      · rfl
      · simp [ImmersedWTreeBranch.toWTreeBranch_twist, ihs τ true off]
  | virtConj ρ s ihs =>
      simp only [ImmersedWTreeBranch.toWTreeBranch_virtConj]
      exact ihs (τ * ρ) neg off

private lemma evalBranch_toWTreeBranch_true {n : ℕ} (env : ℕ → ReducedFreeGroup n)
    (offset : ℕ) (b : ImmersedWTreeBranch n) :
    evalBranch env offset (b.toWTreeBranch 1 true) =
      (evalBranch env offset (b.toWTreeBranch 1 false))⁻¹ := by
  simpa using evalBranch_toWTreeBranch_perm env b 1 true offset

private lemma evalTree_mergedTreeMid {n : ℕ} (T₁ T₂ : ImmersedWTree n)
    (env : ℕ → ReducedFreeGroup n) :
    evalTree (mergedTreeMid T₁ T₂) env =
      (evalTree T₂ env)⁻¹ * evalTree T₁ (fun j ↦ env (T₂.tails.length + j)) *
        evalTree T₂ env * (evalTree T₁ (fun j ↦ env (T₂.tails.length + j)))⁻¹ := by
  have heval_twist_norm : ∀ (T : ImmersedWTree n) (off : ℕ),
      evalBranch env off ((ImmersedWTreeBranch.twist (match T.headSide with
        | .left => T.body | .right => .twist T.body)).toWTreeBranch 1 false) =
        (evalTree T (fun j ↦ env (off + j)))⁻¹ := by
    intro T off
    have hshift : ∀ (b : WTreeBranch n) (k m : ℕ),
        evalBranch env (k + m) b = evalBranch (fun j ↦ env (k + j)) m b := by
      intro b k m
      clear T off
      induction b generalizing m with
      | leaf _ _ _ => simp [evalBranch_leaf]
      | branch l r _ ihl ihr =>
          simp only [evalBranch_branch, ihl m]
          rw [add_assoc k m l.tails.length, ihr (m + l.tails.length)]
    rw [evalTree_def]
    cases hs : T.headSide
    · simp only [ImmersedWTreeBranch.toWTreeBranch_twist, Bool.not_false,
        evalBranch_toWTreeBranch_true, ImmersedWTree.body_toWTree]
      congr 1; simpa using hshift (T.body.toWTreeBranch 1 false) off 0
    · simp only [ImmersedWTreeBranch.toWTreeBranch_twist, Bool.not_false, Bool.not_true,
        ImmersedWTree.body_toWTree, inv_inv]
      simpa using hshift (T.body.toWTreeBranch 1 false) off 0
  have hlen : ((ImmersedWTreeBranch.twist (match T₂.headSide with
      | .left => T₂.body | .right => .twist T₂.body)).toWTreeBranch 1 false).tails.length =
      T₂.tails.length := by
    cases T₂.headSide <;>
      simp [ImmersedWTree.tails_eq_toWTree, ImmersedWTree.body_toWTree, WTree.tails_def]
  rw [evalTree_def]
  simp only [mergedTreeMid, ImmersedWTree.body_toWTree,
    ImmersedWTreeBranch.toWTreeBranch_branch, evalBranch_branch, zero_add, hlen,
    heval_twist_norm T₂ 0, heval_twist_norm T₁ T₂.tails.length, inv_inv]
  norm_num [evalTree_def]

private def insertHeadsTails (k₁ k₂ m len₁ len₂ : ℕ) : WTreeEndpoint → List WTreeEndpoint
  | .head r => [.head r]
  | .tail r j =>
      [.tail r j] ++ (if r = k₂ ∧ j < len₂ then [.tail m j] else []) ++
        (if r = k₁ ∧ j < len₁ then [.tail m (len₂ + j)] else [])

/-- Swaps two adjacent heads `.head k₁` and `.head k₂` on strand `s` by inserting the higher-degree
tree `mergedTreeMid U.trees[k₁] U.trees[k₂]` immediately between them. -/
def headsExchange {n : ℕ} (U : WTreeUnion n) (k₁ k₂ : ℕ) (s : Fin n)
    (pre post : List WTreeEndpoint) : WTreeUnion n :=
  let dflt : ImmersedWTree n := ⟨s, .left, .leaf s .left 0⟩
  let T₁ := U.trees.getD k₁ dflt
  let T₂ := U.trees.getD k₂ dflt
  let m := U.trees.length
  let exp := insertHeadsTails k₁ k₂ m T₁.tails.length T₂.tails.length
  { trees := U.trees ++ [mergedTreeMid T₁ T₂]
    strands := fun t ↦
      if t = s then pre.flatMap exp ++ .head k₂ :: .head m :: .head k₁ :: post.flatMap exp
      else (U.strands t).flatMap exp }

private lemma headsExchange_trees {n : ℕ} (U : WTreeUnion n) (k₁ k₂ : ℕ) (s : Fin n)
    (pre post : List WTreeEndpoint) :
    (U.headsExchange k₁ k₂ s pre post).trees =
      U.trees ++ [mergedTreeMid (U.trees.getD k₁ ⟨s, .left, .leaf s .left 0⟩)
        (U.trees.getD k₂ ⟨s, .left, .leaf s .left 0⟩)] := rfl

private lemma headsExchange_strands {n : ℕ} (U : WTreeUnion n) (k₁ k₂ : ℕ) (s : Fin n)
    (pre post : List WTreeEndpoint) (t : Fin n) :
    (U.headsExchange k₁ k₂ s pre post).strands t =
      let dflt : ImmersedWTree n := ⟨s, .left, .leaf s .left 0⟩
      let exp := insertHeadsTails k₁ k₂ U.trees.length
        (U.trees.getD k₁ dflt).tails.length (U.trees.getD k₂ dflt).tails.length
      if t = s then pre.flatMap exp ++ .head k₂ :: .head U.trees.length :: .head k₁ ::
        post.flatMap exp
      else (U.strands t).flatMap exp := rfl

private lemma count_flatMap_insertHeads (k₁ k₂ m len₁ len₂ : ℕ)
    (l : List WTreeEndpoint) (e : WTreeEndpoint) :
    (l.flatMap (insertHeadsTails k₁ k₂ m len₁ len₂)).count e =
      match e with
      | .head r => l.count (.head r)
      | .tail r j =>
          l.count (.tail r j) +
            (if r = m ∧ j < len₂ then l.count (.tail k₂ j) else 0) +
            (if r = m ∧ len₂ ≤ j ∧ j < len₂ + len₁ then l.count (.tail k₁ (j - len₂)) else 0) := by
  induction l with
  | nil => cases e <;> simp
  | cons a rest ih =>
      rw [List.flatMap_cons, List.count_append, ih]
      cases a with
      | head r' =>
          cases e with
          | head r => simp [insertHeadsTails, List.count_cons, add_comm]
          | tail r j =>
              have h0 : ([WTreeEndpoint.head r']).count (.tail r j) = 0 :=
                List.count_cons_of_ne (by simp)
              have hht : ∀ q l, (WTreeEndpoint.head r' :: rest).count (.tail q l) =
                  rest.count (.tail q l) := fun q l ↦ List.count_cons_of_ne (by simp)
              simp only [insertHeadsTails, h0, hht, zero_add]
      | tail r' j' =>
          cases e with
          | head r =>
              have h0 : ([WTreeEndpoint.tail r' j']).count (.head r) = 0 :=
                List.count_cons_of_ne (by simp)
              have h1 : (if r' = k₂ ∧ j' < len₂ then [WTreeEndpoint.tail m j'] else []).count
                  (.head r) = 0 := by split_ifs <;> simp [List.count_cons_of_ne]
              have h2 : (if r' = k₁ ∧ j' < len₁ then
                  [WTreeEndpoint.tail m (len₂ + j')] else []).count (.head r) = 0 := by
                split_ifs <;> simp [List.count_cons_of_ne]
              simp only [insertHeadsTails, List.count_append, h0, h1, h2, add_zero, zero_add]
              rw [List.count_cons_of_ne (by simp)]
          | tail r j =>
              have hk2 : (if r' = k₂ ∧ j' < len₂ then [WTreeEndpoint.tail m j'] else []).count
                  (.tail r j) = if r = m ∧ j < len₂ then
                    if r' = k₂ ∧ j' = j then 1 else 0 else 0 := by
                by_cases h1 : r' = k₂ ∧ j' < len₂ <;> by_cases h2 : r = m ∧ j < len₂
                all_goals simp [h1, h2, List.count_cons, List.count_nil, beq_iff_eq,
                  WTreeEndpoint.tail.injEq]
                all_goals omega
              have hk1 : (if r' = k₁ ∧ j' < len₁ then
                    [WTreeEndpoint.tail m (len₂ + j')] else []).count (.tail r j) =
                  if r = m ∧ len₂ ≤ j ∧ j < len₂ + len₁ then
                    if r' = k₁ ∧ j' = j - len₂ then 1 else 0 else 0 := by
                by_cases h1 : r' = k₁ ∧ j' < len₁ <;>
                  by_cases h2 : r = m ∧ len₂ ≤ j ∧ j < len₂ + len₁
                all_goals simp [h1, h2, List.count_cons, List.count_nil, beq_iff_eq,
                  WTreeEndpoint.tail.injEq]
                all_goals try split_ifs
                all_goals omega
              simp only [insertHeadsTails, List.count_append, hk2, hk1, List.count_cons,
                List.count_nil, beq_iff_eq, WTreeEndpoint.tail.injEq, zero_add]
              split_ifs <;> omega

/-- Exchanging two adjacent heads preserves `Valid` (Lemma 1.9). -/
theorem valid_headsExchange {n : ℕ} {U : WTreeUnion n} (hU : U.Valid) {k₁ k₂ : ℕ} {s : Fin n}
    {pre post : List WTreeEndpoint}
    (hstr : U.strands s = pre ++ .head k₁ :: .head k₂ :: post) :
    (U.headsExchange k₁ k₂ s pre post).Valid := by
  rw [valid_iff] at hU ⊢
  have hk1_mem : WTreeEndpoint.head k₁ ∈ U.strands s := by simp [hstr]
  have hk2_mem : WTreeEndpoint.head k₂ ∈ U.strands s := by simp [hstr]
  have hk1 : k₁ < U.trees.length := hU.2.2 s (.head k₁) hk1_mem
  have hk2 : k₂ < U.trees.length := hU.2.2 s (.head k₂) hk2_mem
  have hne : k₁ ≠ k₂ := by
    intro heq
    have h1 := hU.1 k₁ hk1 s
    have hcnt : 2 ≤ (U.strands s).count (.head k₁) := by
      rw [hstr, heq, List.count_append, List.count_cons_self, List.count_cons_self]
      omega
    split_ifs at h1 <;> omega
  have hs2 : U.trees[k₂].head = s := by
    have h2 := hU.1 k₂ hk2 s
    have hpos : 0 < (U.strands s).count (.head k₂) := List.count_pos_iff.mpr hk2_mem
    by_contra h
    have h' : s ≠ U.trees[k₂].head := Ne.symm h
    simp [h'] at h2; omega
  set U' := U.headsExchange k₁ k₂ s pre post
  set m := U.trees.length
  have hm : U.trees.length = m := rfl
  set T₁ := U.trees[k₁]
  set T₂ := U.trees[k₂]
  have hT1 : U.trees.getD k₁ ⟨s, .left, .leaf s .left 0⟩ = T₁ := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk1, T₁]
  have hT2 : U.trees.getD k₂ ⟨s, .left, .leaf s .left 0⟩ = T₂ := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk2, T₂]
  have hlenU' : U'.trees.length = m + 1 := by simp [U', headsExchange_trees, m]
  have hm_head : ∀ t, (U.strands t).count (.head m) = 0 := fun t ↦
    List.count_eq_zero.mpr fun hmem ↦ (hU.2.2 t (.head m) hmem).ne rfl
  have hm_tail : ∀ t j, (U.strands t).count (.tail m j) = 0 := fun t j ↦
    List.count_eq_zero.mpr fun hmem ↦ (hU.2.2 t (.tail m j) hmem).1.ne rfl
  have hm_pre_head : pre.count (.head m) = 0 :=
    List.count_eq_zero.mpr fun hmem ↦
      (hU.2.2 s (.head m) (by simp [hstr, hmem])).ne rfl
  have hm_post_head : post.count (.head m) = 0 :=
    List.count_eq_zero.mpr fun hmem ↦
      (hU.2.2 s (.head m) (by simp [hstr, hmem])).ne rfl
  have hm_pre_tail : ∀ j, pre.count (.tail m j) = 0 := fun j ↦
    List.count_eq_zero.mpr fun hmem ↦
      (hU.2.2 s (.tail m j) (by simp [hstr, hmem])).1.ne rfl
  have hm_post_tail : ∀ j, post.count (.tail m j) = 0 := fun j ↦
    List.count_eq_zero.mpr fun hmem ↦
      (hU.2.2 s (.tail m j) (by simp [hstr, hmem])).1.ne rfl
  have hcount_head : ∀ t r, (U'.strands t).count (.head r) =
      if r = m then (if t = s then 1 else 0) else (U.strands t).count (.head r) := by
    intro t r
    by_cases hts : t = s
    · subst hts
      simp only [U', headsExchange_strands, hT1, hT2, hm, ↓reduceIte, List.count_append]
      rw [count_flatMap_insertHeads, List.count_cons, List.count_cons, List.count_cons,
        count_flatMap_insertHeads]
      conv_rhs => rw [hstr, List.count_append, List.count_cons, List.count_cons]
      simp only [beq_iff_eq, WTreeEndpoint.head.injEq]
      by_cases hrm : r = m
      · subst hrm
        simp [hm_pre_head, hm_post_head, hk1.ne, hk2.ne]
      · simp only [hrm, ↓reduceIte]
        by_cases hr1 : k₁ = r <;> by_cases hr2 : k₂ = r <;> simp [hr1, hr2, eq_comm] <;> omega
    · simp only [U', headsExchange_strands, hT1, hT2, hm, hts, ↓reduceIte,
        count_flatMap_insertHeads]
      split_ifs with hrm
      · subst hrm; exact hm_head t
      · rfl
  have hsplit_tail : ∀ q j', (U.strands s).count (.tail q j') =
      pre.count (.tail q j') + post.count (.tail q j') := fun q j' ↦ by
    rw [hstr, List.count_append, List.count_cons_of_ne (by simp), List.count_cons_of_ne (by simp)]
  have hcount_tail : ∀ t r j, (U'.strands t).count (.tail r j) =
      if r = m then
        (if j < T₂.tails.length then (U.strands t).count (.tail k₂ j) else 0) +
          (if T₂.tails.length ≤ j ∧ j < T₂.tails.length + T₁.tails.length then
            (U.strands t).count (.tail k₁ (j - T₂.tails.length)) else 0)
      else (U.strands t).count (.tail r j) := by
    intro t r j
    by_cases hts : t = s
    · subst hts
      simp only [U', headsExchange_strands, hT1, hT2, hm, ↓reduceIte, List.count_append]
      rw [List.count_cons_of_ne (by simp), List.count_cons_of_ne (by simp),
        List.count_cons_of_ne (by simp), count_flatMap_insertHeads, count_flatMap_insertHeads]
      simp only [hsplit_tail]
      by_cases hrm : r = m
      · subst hrm
        simp only [hm_pre_tail, hm_post_tail, zero_add, ↓reduceIte, true_and]
        split_ifs <;> omega
      · simp [hrm]
    · simp only [U', headsExchange_strands, hT1, hT2, hm, hts, ↓reduceIte,
        count_flatMap_insertHeads]
      by_cases hrm : r = m
      · subst hrm
        simp only [hm_tail, zero_add, ↓reduceIte, true_and]
      · simp [hrm]
  refine ⟨?_, ?_, ?_⟩
  · intro r hr t
    rw [hlenU'] at hr
    rw [hcount_head t r]
    by_cases hrm : r = m
    · subst hrm
      have hget : U'.trees[m]'(by rw [hlenU']; omega) = mergedTreeMid T₁ T₂ := by
        simp only [U', headsExchange_trees, hT1, hT2, m, List.getElem_append_right (le_refl _),
          Nat.sub_self, List.getElem_cons_zero]
      rw [hget, head_mergedTreeMid, hs2]
      simp
    · have hrm' : r < m := by omega
      have hget : U'.trees[r]'(by rw [hlenU']; omega) = U.trees[r] := by
        simp only [U', headsExchange_trees, List.getElem_append_left hrm']
      simp only [hrm, ↓reduceIte, hget]
      exact hU.1 r hrm' t
  · intro r hr j hj t
    rw [hlenU'] at hr
    rw [hcount_tail t r j]
    by_cases hrm : r = m
    · subst hrm
      have hget : U'.trees[m]'(by rw [hlenU']; omega) = mergedTreeMid T₁ T₂ := by
        simp only [U', headsExchange_trees, hT1, hT2, m, List.getElem_append_right (le_refl _),
          Nat.sub_self, List.getElem_cons_zero]
      simp only [hget, tails_mergedTreeMid, List.length_append] at hj ⊢
      by_cases hj2 : j < T₂.tails.length
      · have hc := hU.2.1 k₂ hk2 j hj2 t
        have hnone : ¬ (T₂.tails.length ≤ j ∧ j < T₂.tails.length + T₁.tails.length) := by omega
        simp only [↓reduceIte, hj2, hnone, add_zero, List.getElem_append_left hj2]
        exact hc
      · have hj1 : j - T₂.tails.length < T₁.tails.length := by omega
        have hc := hU.2.1 k₁ hk1 (j - T₂.tails.length) hj1 t
        have hcond : T₂.tails.length ≤ j ∧ j < T₂.tails.length + T₁.tails.length := ⟨by omega, hj⟩
        simp only [↓reduceIte, hj2, hcond, zero_add,
          List.getElem_append_right (by omega : T₂.tails.length ≤ j)]
        exact hc
    · have hrm' : r < m := by omega
      have hget : U'.trees[r]'(by rw [hlenU']; omega) = U.trees[r] := by
        simp only [U', headsExchange_trees, List.getElem_append_left hrm']
      have hj' : j < U.trees[r].tails.length := by simpa [hget] using hj
      simp only [hrm, ↓reduceIte]
      simpa [hget] using hU.2.1 r hrm' j hj' t
  · intro t e he
    have hpos : 0 < (U'.strands t).count e := List.count_pos_iff.mpr he
    cases e with
    | head r =>
        rw [hcount_head] at hpos
        dsimp only
        split_ifs at hpos with hrm hts
        · rw [hlenU']; omega
        · exact absurd hpos (by omega)
        · exact Nat.lt_trans (hU.2.2 t (.head r) (List.count_pos_iff.mp hpos))
            (by rw [hlenU']; omega)
    | tail r j =>
        rw [hcount_tail] at hpos
        by_cases hrm : r = m
        · subst hrm
          simp only [↓reduceIte] at hpos
          refine ⟨by rw [hlenU']; omega, ?_⟩
          have hget : U'.trees[m]'(by rw [hlenU']; omega) = mergedTreeMid T₁ T₂ := by
            simp only [U', headsExchange_trees, hT1, hT2, m, List.getElem_append_right (le_refl _),
              Nat.sub_self, List.getElem_cons_zero]
          rw [hget, tails_mergedTreeMid, List.length_append]
          split_ifs at hpos <;> omega
        · simp only [hrm, ↓reduceIte] at hpos
          rcases hU.2.2 t (.tail r j) (List.count_pos_iff.mp hpos) with ⟨hr, hj⟩
          refine ⟨by rw [hlenU']; omega, ?_⟩
          have hget : U'.trees[r]'(by rw [hlenU']; omega) = U.trees[r] := by
            simp only [U', headsExchange_trees, List.getElem_append_left hr]
          rwa [hget]

/-- Exchanging two adjacent heads on strand `s` preserves `homotopySurgery` (Lemma 1.9). -/
theorem homotopySurgery_headsExchange {n : ℕ} {U : WTreeUnion n} (hU : U.Valid) {k₁ k₂ : ℕ}
    {s : Fin n} {pre post : List WTreeEndpoint}
    (hstr : U.strands s = pre ++ .head k₁ :: .head k₂ :: post) :
    (U.headsExchange k₁ k₂ s pre post).homotopySurgery = U.homotopySurgery := by
  rw [valid_iff] at hU
  have hk1_mem : WTreeEndpoint.head k₁ ∈ U.strands s := by simp [hstr]
  have hk2_mem : WTreeEndpoint.head k₂ ∈ U.strands s := by simp [hstr]
  have hk1 : k₁ < U.trees.length := hU.2.2 s (.head k₁) hk1_mem
  have hk2 : k₂ < U.trees.length := hU.2.2 s (.head k₂) hk2_mem
  have hne : k₁ ≠ k₂ := by
    intro heq
    have h1 := hU.1 k₁ hk1 s
    have hcnt : 2 ≤ (U.strands s).count (.head k₁) := by
      rw [hstr, heq, List.count_append, List.count_cons_self, List.count_cons_self]
      omega
    split_ifs at h1 <;> omega
  set U' := U.headsExchange k₁ k₂ s pre post
  set m := U.trees.length
  have hm : U.trees.length = m := rfl
  set T₁ := U.trees[k₁]
  set T₂ := U.trees[k₂]
  have hT1 : U.trees.getD k₁ ⟨s, .left, .leaf s .left 0⟩ = T₁ := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk1, T₁]
  have hT2 : U.trees.getD k₂ ⟨s, .left, .leaf s .left 0⟩ = T₂ := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk2, T₂]
  let env' : ℕ → ℕ → ReducedFreeGroup n := fun r j ↦
    if r = m then
      if j < T₂.tails.length then fixedEnv U k₂ j else fixedEnv U k₁ (j - T₂.tails.length)
    else fixedEnv U r j
  have heval_lt : ∀ r < m, evalTreeAt U' env' r = evalTreeAt U (fixedEnv U) r := by
    intro r hr
    simp only [evalTreeAt_def, U', headsExchange_trees, List.getElem?_append_left hr]
    cases U.trees[r]? with
    | none => rfl
    | some T =>
        exact evalTree_congr fun j _ ↦ by simp [env', hr.ne]
  have heval_m : evalTreeAt U' env' m =
      (evalTreeAt U (fixedEnv U) k₂)⁻¹ * evalTreeAt U (fixedEnv U) k₁ *
        evalTreeAt U (fixedEnv U) k₂ * (evalTreeAt U (fixedEnv U) k₁)⁻¹ := by
    simp only [evalTreeAt_def, U', headsExchange_trees, hT1, hT2]
    have hm_get : (U.trees ++ [mergedTreeMid T₁ T₂])[m]? = some (mergedTreeMid T₁ T₂) := by
      rw [← hm, List.getElem?_append_right (le_refl _), Nat.sub_self]; rfl
    rw [hm_get, List.getElem?_eq_getElem hk1, List.getElem?_eq_getElem hk2]
    dsimp only
    rw [evalTree_mergedTreeMid]
    have h2 : evalTree T₂ (env' m) = evalTree T₂ (fixedEnv U k₂) := by
      apply evalTree_congr
      intro j hj; simp [env', hj]
    have h1 : evalTree T₁ (fun j ↦ env' m (T₂.tails.length + j)) = evalTree T₁ (fixedEnv U k₁) := by
      apply evalTree_congr
      intro j _
      have hnot : ¬ T₂.tails.length + j < T₂.tails.length := by omega
      simp [env', hnot]
    rw [h2, h1]
  have hmid_conj : ∀ acc : ReducedFreeGroup n,
      (evalTreeAt U' env' k₁)⁻¹ * ((evalTreeAt U' env' m)⁻¹ * ((evalTreeAt U' env' k₂)⁻¹ *
          acc * evalTreeAt U' env' k₂) * evalTreeAt U' env' m) * evalTreeAt U' env' k₁ =
        (evalTreeAt U (fixedEnv U) k₂)⁻¹ * ((evalTreeAt U (fixedEnv U) k₁)⁻¹ * acc *
          evalTreeAt U (fixedEnv U) k₁) * evalTreeAt U (fixedEnv U) k₂ := by
    intro acc
    rw [heval_lt k₁ hk1, heval_lt k₂ hk2, heval_m]
    group
  have hbot_flat : ∀ (l : List WTreeEndpoint) (acc : ReducedFreeGroup n),
      (∀ e ∈ l, e.treeIdx < m) →
      strandBotAcc U' env' acc
          (l.flatMap (insertHeadsTails k₁ k₂ m T₁.tails.length T₂.tails.length)) =
        strandBotAcc U (fixedEnv U) acc l := by
    intro l acc hl
    induction l generalizing acc with
    | nil => simp [strandBotAcc_nil]
    | cons a rest ih =>
        have hrest : ∀ e ∈ rest, e.treeIdx < m := fun e he ↦ hl e (List.mem_cons_of_mem _ he)
        cases a with
        | head r =>
            have hr : r < m := by simpa using hl (.head r) List.mem_cons_self
            simp only [List.flatMap_cons, insertHeadsTails, List.singleton_append,
              strandBotAcc_head, heval_lt r hr]
            exact ih _ hrest
        | tail r j =>
            simp only [List.flatMap_cons, insertHeadsTails, List.append_assoc, strandBotAcc_append,
              strandBotAcc_tail, strandBotAcc_nil]
            have hno1 : strandBotAcc U' env' acc
                (if r = k₂ ∧ j < T₂.tails.length then [.tail m j] else []) = acc :=
              strandBotAcc_of_no_head U' env' acc _ (fun e he ↦ by split_ifs at he <;> simp_all)
            have hno2 : strandBotAcc U' env' acc
                (if r = k₁ ∧ j < T₁.tails.length then [.tail m (T₂.tails.length + j)] else []) =
                acc :=
              strandBotAcc_of_no_head U' env' acc _ (fun e he ↦ by split_ifs at he <;> simp_all)
            rw [hno1, hno2]
            exact ih acc hrest
  have htail_flat_lt : ∀ (r i : ℕ) (hr : r < m) (l : List WTreeEndpoint) (acc : ReducedFreeGroup n),
      (∀ e ∈ l, e.treeIdx < m) →
      strandTailAcc? U' env' r i acc
          (l.flatMap (insertHeadsTails k₁ k₂ m T₁.tails.length T₂.tails.length)) =
        strandTailAcc? U (fixedEnv U) r i acc l := by
    intro r i hr l acc hl
    induction l generalizing acc with
    | nil => simp [strandTailAcc?_eq_none_of_isEmpty]
    | cons a rest ih =>
        have hrest : ∀ e ∈ rest, e.treeIdx < m := fun e he ↦ hl e (List.mem_cons_of_mem _ he)
        cases a with
        | head q =>
            have hq : q < m := by simpa using hl (.head q) List.mem_cons_self
            simp only [List.flatMap_cons, insertHeadsTails, List.singleton_append,
              strandTailAcc?_head, heval_lt q hq]
            exact ih _ hrest
        | tail q j =>
            simp only [List.flatMap_cons, insertHeadsTails, List.append_assoc,
              strandTailAcc?_append, strandTailAcc?_tail]
            by_cases hmatch : q = r ∧ j = i
            · simp [hmatch]
            · have hnone1 : ∀ a, strandTailAcc? U' env' r i a
                  (if q = k₂ ∧ j < T₂.tails.length then [.tail m j] else []) = none := by
                intro a
                by_cases h1 : q = k₂ ∧ j < T₂.tails.length
                · simp [h1, strandTailAcc?_eq_none_of_isEmpty, strandTailAcc?_tail, hr.ne.symm]
                · simp [h1, strandTailAcc?_eq_none_of_isEmpty]
              have hnone2 : ∀ a, strandTailAcc? U' env' r i a
                  (if q = k₁ ∧ j < T₁.tails.length then [.tail m (T₂.tails.length + j)] else []) =
                  none := by
                intro a
                by_cases h1 : q = k₁ ∧ j < T₁.tails.length
                · simp [h1, strandTailAcc?_eq_none_of_isEmpty, strandTailAcc?_tail, hr.ne.symm]
                · simp [h1, strandTailAcc?_eq_none_of_isEmpty]
              have hnohead1 : ∀ a, strandBotAcc U' env' a
                  (if q = k₂ ∧ j < T₂.tails.length then [.tail m j] else []) = a :=
                fun a ↦ strandBotAcc_of_no_head U' env' a _
                  (fun e he ↦ by split_ifs at he <;> simp_all)
              have hnohead2 : ∀ a, strandBotAcc U' env' a
                  (if q = k₁ ∧ j < T₁.tails.length then [.tail m (T₂.tails.length + j)] else []) =
                  a :=
                fun a ↦ strandBotAcc_of_no_head U' env' a _
                  (fun e he ↦ by split_ifs at he <;> simp_all)
              simp only [hmatch, ↓reduceIte, strandTailAcc?_eq_none_of_isEmpty, List.isEmpty_nil,
                strandBotAcc_tail, strandBotAcc_nil]
              rw [hnone1, hnohead1, hnone2, hnohead2]
              exact ih acc hrest
  have htail_flat_m : ∀ (i : ℕ) (hi : i < T₂.tails.length + T₁.tails.length)
      (l : List WTreeEndpoint) (acc : ReducedFreeGroup n), (∀ e ∈ l, e.treeIdx < m) →
      strandTailAcc? U' env' m i acc
          (l.flatMap (insertHeadsTails k₁ k₂ m T₁.tails.length T₂.tails.length)) =
        if i < T₂.tails.length then strandTailAcc? U (fixedEnv U) k₂ i acc l
        else strandTailAcc? U (fixedEnv U) k₁ (i - T₂.tails.length) acc l := by
    intro i hi l acc hl
    set target := if i < T₂.tails.length then k₂ else k₁
    set tidx := if i < T₂.tails.length then i else i - T₂.tails.length
    have hgoal : strandTailAcc? U' env' m i acc
          (l.flatMap (insertHeadsTails k₁ k₂ m T₁.tails.length T₂.tails.length)) =
        strandTailAcc? U (fixedEnv U) target tidx acc l := by
      induction l generalizing acc with
      | nil => simp [strandTailAcc?_eq_none_of_isEmpty]
      | cons a rest ih =>
          have hrest : ∀ e ∈ rest, e.treeIdx < m := fun e he ↦ hl e (List.mem_cons_of_mem _ he)
          cases a with
          | head q =>
              have hq : q < m := by simpa using hl (.head q) List.mem_cons_self
              simp only [List.flatMap_cons, insertHeadsTails, List.singleton_append,
                strandTailAcc?_head, heval_lt q hq]
              exact ih _ hrest
          | tail q j =>
              have hq : q < m := by simpa using hl (.tail q j) List.mem_cons_self
              simp only [List.flatMap_cons, insertHeadsTails, List.append_assoc,
                strandTailAcc?_append, strandTailAcc?_tail, hq.ne, false_and, ↓reduceIte]
              have hiff1 : (q = k₂ ∧ j < T₂.tails.length ∧ j = i) ↔
                  (i < T₂.tails.length ∧ q = target ∧ j = tidx) := by
                by_cases h : i < T₂.tails.length <;> simp [target, tidx, h] <;> omega
              have hiff2 : (q = k₁ ∧ j < T₁.tails.length ∧ T₂.tails.length + j = i) ↔
                  (¬ i < T₂.tails.length ∧ q = target ∧ j = tidx) := by
                by_cases h : i < T₂.tails.length <;> simp [target, tidx, h] <;> omega
              by_cases hmatch : q = target ∧ j = tidx
              · rcases hmatch with ⟨rfl, rfl⟩
                by_cases hi2 : i < T₂.tails.length
                · have h1 : target = k₂ ∧ tidx < T₂.tails.length := by simp [target, tidx, hi2]
                  simp [h1, hi2, tidx, strandTailAcc?_eq_none_of_isEmpty, strandTailAcc?_tail,
                    strandBotAcc_nil, strandBotAcc_tail]
                · have h2 : target = k₁ ∧ tidx < T₁.tails.length := by
                    simp only [target, tidx, hi2, ↓reduceIte]; exact ⟨trivial, by omega⟩
                  have hj : T₂.tails.length + tidx = i := by
                    simp only [tidx, hi2, ↓reduceIte]; omega
                  simp [hne, h2, hj, strandTailAcc?_eq_none_of_isEmpty, strandTailAcc?_tail,
                    strandBotAcc_nil, strandBotAcc_tail]
              · have hnone1 : ∀ a, strandTailAcc? U' env' m i a
                    (if q = k₂ ∧ j < T₂.tails.length then [.tail m j] else []) = none := by
                  intro a
                  split_ifs with h1
                  · simp only [strandTailAcc?_tail]
                    split_ifs with h2
                    · exact absurd (hiff1.mp ⟨h1.1, h1.2, h2.2⟩).2 hmatch
                    · simp [strandTailAcc?_eq_none_of_isEmpty]
                  · simp [strandTailAcc?_eq_none_of_isEmpty]
                have hnone2 : ∀ a, strandTailAcc? U' env' m i a
                    (if q = k₁ ∧ j < T₁.tails.length then [.tail m (T₂.tails.length + j)] else []) =
                    none := by
                  intro a
                  split_ifs with h1
                  · simp only [strandTailAcc?_tail]
                    split_ifs with h2
                    · exact absurd (hiff2.mp ⟨h1.1, h1.2, h2.2⟩).2 hmatch
                    · simp [strandTailAcc?_eq_none_of_isEmpty]
                  · simp [strandTailAcc?_eq_none_of_isEmpty]
                have hnohead1 : ∀ a, strandBotAcc U' env' a
                    (if q = k₂ ∧ j < T₂.tails.length then [.tail m j] else []) = a :=
                  fun a ↦ strandBotAcc_of_no_head U' env' a _
                    (fun e he ↦ by split_ifs at he <;> simp_all)
                have hnohead2 : ∀ a, strandBotAcc U' env' a
                    (if q = k₁ ∧ j < T₁.tails.length then [.tail m (T₂.tails.length + j)] else []) =
                    a :=
                  fun a ↦ strandBotAcc_of_no_head U' env' a _
                    (fun e he ↦ by split_ifs at he <;> simp_all)
                simp only [strandTailAcc?_eq_none_of_isEmpty, List.isEmpty_nil,
                  strandBotAcc_tail, strandBotAcc_nil]
                rw [hnone1, hnohead1, hnone2, hnohead2]
                simp only [hmatch, ↓reduceIte]
                exact ih acc hrest
    rw [hgoal]
    by_cases hi2 : i < T₂.tails.length <;> simp [target, tidx, hi2]
  have hbound : ∀ t e, e ∈ U.strands t → e.treeIdx < m := fun t e he ↦ by
    have hb := hU.2.2 t e he
    cases e with
    | head r => simpa using hb
    | tail r _ => simpa using hb.1
  have hbound_pre : ∀ e ∈ pre, e.treeIdx < m := fun e he ↦
    hbound s e (by simp [hstr, he])
  have hbound_post : ∀ e ∈ post, e.treeIdx < m := fun e he ↦
    hbound s e (by simp [hstr, he])
  have hU'_s : U'.strands s =
      pre.flatMap (insertHeadsTails k₁ k₂ m T₁.tails.length T₂.tails.length) ++
        .head k₂ :: .head m :: .head k₁ ::
        post.flatMap (insertHeadsTails k₁ k₂ m T₁.tails.length T₂.tails.length) := by
    simp only [U', headsExchange_strands, hT1, hT2, hm, ↓reduceIte]
  have hU'_ne : ∀ t, t ≠ s → U'.strands t =
      (U.strands t).flatMap (insertHeadsTails k₁ k₂ m T₁.tails.length T₂.tails.length) := by
    intro t hts
    simp only [U', headsExchange_strands, hT1, hT2, hm, hts, ↓reduceIte]
  have hbot_s : ∀ acc, strandBotAcc U' env' acc (U'.strands s) =
      strandBotAcc U (fixedEnv U) acc (U.strands s) := fun acc ↦ by
    rw [hU'_s, hstr]
    simp only [strandBotAcc_append, hbot_flat pre acc hbound_pre, strandBotAcc_head,
      hmid_conj, hbot_flat post _ hbound_post]
  have htail_s_lt : ∀ r i acc (hr : r < m),
      strandTailAcc? U' env' r i acc (U'.strands s) =
        strandTailAcc? U (fixedEnv U) r i acc (U.strands s) := fun r i acc hr ↦ by
    rw [hU'_s, hstr]
    simp only [strandTailAcc?_append, htail_flat_lt r i hr pre acc hbound_pre,
      hbot_flat pre acc hbound_pre]
    cases strandTailAcc? U (fixedEnv U) r i acc pre with
    | some _ => rfl
    | none =>
        simp only [strandTailAcc?_head, hmid_conj]
        exact htail_flat_lt r i hr post _ hbound_post
  have htail_s_m : ∀ i acc (hi : i < T₂.tails.length + T₁.tails.length),
      strandTailAcc? U' env' m i acc (U'.strands s) =
        if i < T₂.tails.length then strandTailAcc? U (fixedEnv U) k₂ i acc (U.strands s)
        else strandTailAcc? U (fixedEnv U) k₁ (i - T₂.tails.length) acc (U.strands s) :=
    fun i acc hi ↦ by
      rw [hU'_s, hstr]
      simp only [strandTailAcc?_append, htail_flat_m i hi pre acc hbound_pre,
        hbot_flat pre acc hbound_pre]
      by_cases hi2 : i < T₂.tails.length
      · simp only [hi2, ↓reduceIte]
        cases strandTailAcc? U (fixedEnv U) k₂ i acc pre with
        | some _ => rfl
        | none =>
            simp only [strandTailAcc?_head, hmid_conj]
            simpa [hi2] using htail_flat_m i hi post _ hbound_post
      · simp only [hi2, ↓reduceIte]
        cases strandTailAcc? U (fixedEnv U) k₁ (i - T₂.tails.length) acc pre with
        | some _ => rfl
        | none =>
            simp only [strandTailAcc?_head, hmid_conj]
            simpa [hi2] using htail_flat_m i hi post _ hbound_post
  have hstep : unionStep U' env' = env' := by
    funext r i
    by_cases hrm : r = m
    · subst hrm
      have hget : U'.trees[m]? = some (mergedTreeMid T₁ T₂) := by
        simp only [U', headsExchange_trees, hT1, hT2]
        rw [show m = U.trees.length from rfl, List.getElem?_append_right (le_refl _),
          Nat.sub_self]; rfl
      simp only [unionStep_def, hget, tails_mergedTreeMid, List.length_append]
      split_ifs with hi
      · by_cases hi2 : i < T₂.tails.length
        · have htail_eq : (mergedTreeMid T₁ T₂).tailAt i = T₂.tailAt i := by
            simp [ImmersedWTree.tailAt_eq, tails_mergedTreeMid, List.getElem?_append_left hi2,
              List.getElem?_eq_getElem hi2]
          rw [htail_eq]
          set t := T₂.tailAt i
          have hst_eq : strandTailAcc? U' env' m i (of t) (U'.strands t) =
              strandTailAcc? U (fixedEnv U) k₂ i (of t) (U.strands t) := by
            by_cases hts : t = s
            · subst hts; simpa [hi2] using htail_s_m i (of t) hi
            · rw [hU'_ne t hts]
              simpa [hi2] using htail_flat_m i hi (U.strands t) (of t) (hbound t)
          have hrhs : env' m i =
              (strandTailAcc? U (fixedEnv U) k₂ i (of t) (U.strands t)).getD (of t) := by
            simp only [env', ↓reduceIte, hi2]
            have hfix : fixedEnv U k₂ i = unionStep U (fixedEnv U) k₂ i :=
              (congrFun (congrFun (unionStep_fixedEnv U) k₂) i).symm
            rw [hfix, unionStep_def, List.getElem?_eq_getElem hk2]
            change (if i < T₂.tails.length then _ else 1) = _
            simp only [hi2, ↓reduceIte]; rfl
          rw [hst_eq, ← hrhs]
        · have hi1 : i - T₂.tails.length < T₁.tails.length := by omega
          have htail_eq : (mergedTreeMid T₁ T₂).tailAt i = T₁.tailAt (i - T₂.tails.length) := by
            simp [ImmersedWTree.tailAt_eq, tails_mergedTreeMid,
              List.getElem?_append_right (by omega : T₂.tails.length ≤ i),
              List.getElem?_eq_getElem hi1]
          rw [htail_eq]
          set t := T₁.tailAt (i - T₂.tails.length)
          have hst_eq : strandTailAcc? U' env' m i (of t) (U'.strands t) =
              strandTailAcc? U (fixedEnv U) k₁ (i - T₂.tails.length) (of t) (U.strands t) := by
            by_cases hts : t = s
            · subst hts; simpa [hi2] using htail_s_m i (of t) hi
            · rw [hU'_ne t hts]
              simpa [hi2] using htail_flat_m i hi (U.strands t) (of t) (hbound t)
          have hrhs : env' m i =
              (strandTailAcc? U (fixedEnv U) k₁ (i - T₂.tails.length) (of t)
                (U.strands t)).getD (of t) := by
            simp only [env', ↓reduceIte, hi2]
            have hfix : fixedEnv U k₁ (i - T₂.tails.length) =
                unionStep U (fixedEnv U) k₁ (i - T₂.tails.length) :=
              (congrFun (congrFun (unionStep_fixedEnv U) k₁) (i - T₂.tails.length)).symm
            rw [hfix, unionStep_def, List.getElem?_eq_getElem hk1]
            change (if i - T₂.tails.length < T₁.tails.length then _ else 1) = _
            simp only [hi1, ↓reduceIte]; rfl
          rw [hst_eq, ← hrhs]
      · have hi2 : ¬ i < T₂.tails.length := by omega
        have hi1 : ¬ i - T₂.tails.length < T₁.tails.length := by omega
        change 1 = env' m i
        simp only [env', ↓reduceIte, hi2]
        have hfix : fixedEnv U k₁ (i - T₂.tails.length) =
            unionStep U (fixedEnv U) k₁ (i - T₂.tails.length) :=
          (congrFun (congrFun (unionStep_fixedEnv U) k₁) (i - T₂.tails.length)).symm
        rw [hfix, unionStep_def, List.getElem?_eq_getElem hk1]
        change _ = if i - T₂.tails.length < T₁.tails.length then _ else 1
        simp [hi1]
    · by_cases hrlt : r < m
      · have hget : U'.trees[r]? = U.trees[r]? := by
          simp [U', headsExchange_trees, List.getElem?_append_left hrlt]
        have hstep_r : unionStep U (fixedEnv U) r i = fixedEnv U r i := by
          rw [unionStep_fixedEnv]
        conv_rhs => simp only [env', hrm, ↓reduceIte]; rw [← hstep_r]
        simp only [unionStep_def, hget]
        cases U.trees[r]? with
        | none => rfl
        | some Tr =>
            dsimp only
            split_ifs with hi
            · set t := Tr.tailAt i
              by_cases hts : t = s
              · subst hts; rw [htail_s_lt r i (of t) hrlt]
              · rw [hU'_ne t hts, htail_flat_lt r i hrlt (U.strands t) (of t) (hbound t)]
            · rfl
      · have hgt : m < r := by omega
        have hget : U'.trees[r]? = none := List.getElem?_eq_none (by
          simp only [U', headsExchange_trees, List.length_append, List.length_singleton]; omega)
        have hget0 : U.trees[r]? = none := List.getElem?_eq_none (by omega : U.trees.length ≤ r)
        have hstep_r : unionStep U (fixedEnv U) r i = fixedEnv U r i := by
          rw [unionStep_fixedEnv]
        conv_rhs => simp only [env', hrm, ↓reduceIte]; rw [← hstep_r]
        simp [unionStep_def, hget, hget0]
  have hfixed : fixedEnv U' = env' := (eq_fixedEnv_of_unionStep_eq hstep).symm
  apply homotopySurgery_eq_of_strandBotAcc_eq
  intro t
  rw [hfixed]
  by_cases hts : t = s
  · subst hts; exact hbot_s (of t)
  · rw [hU'_ne t hts]; exact hbot_flat (U.strands t) (of t) (hbound t)

end WTreeUnion

end LocalExchanges

end HomotopyWeldedBraidGroup

end Papers.arxiv_2405_04422
