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

public import Papers.arxiv_2405_04422.Grafting

import Mathlib.Tactic.Group

/-!
# Local Head/Tail Exchange on Immersed $w$-Tree Unions

This module establishes the adjacent head/tail endpoint exchange moves of Lemma 1.9
of Graff's `Homotopybraidtorsion.tex` (`endsexchange.pdf`)
on valid `WTreeUnion n` diagrams, with zero global strand-disjointness restrictions:

1. **`ImmersedWTree.twistRoot`**: adds a root twist without flipping `headSide`, inverting
   `evalTree` while preserving `head`, `tails`, and `degree`.
2. **`WTreeUnion.headTailExchange` & `homotopySurgery_headTailExchange`**: commuting `.head k₁`
   past an adjacent `.tail k₂ idx` on strand `s` moves `.tail k₂ idx` above `.head k₁` while
   inserting the grafted error tree `ImmersedWTree.graftTreeAt idx T₁ T₂`.
3. **`WTreeUnion.tailHeadExchange` & `valid_tailHeadExchange`**: the reverse adjacent
   `.tail k₂ idx :: .head k₁` exchange using `(ImmersedWTree.graftTreeAt idx T₁ T₂).twistRoot`
   (whose `homotopySurgery` invariance and witness appear in `TailHeadExchange.lean`).
-/

public section

namespace Papers.arxiv_2405_04422

namespace HomotopyWeldedBraidGroup

open _root_.HomotopyWeldedBraidGroup ReducedFreeGroup

section HeadTailExchangeSection

/-! ### 1. Root-Twisted Immersed $w$-Tree -/

/-- Adds one root twist to `T` without changing `head` or `headSide`, inverting `evalTree`. -/
def ImmersedWTree.twistRoot {n : ℕ} (T : ImmersedWTree n) : ImmersedWTree n :=
  ⟨T.head, T.headSide, .twist T.body⟩

@[simp] theorem head_twistRoot {n : ℕ} (T : ImmersedWTree n) :
    T.twistRoot.head = T.head := by rfl

@[simp] theorem tails_twistRoot {n : ℕ} (T : ImmersedWTree n) :
    T.twistRoot.tails = T.tails := by
  rw [ImmersedWTree.tails_eq_toWTree, ImmersedWTree.tails_eq_toWTree, WTree.tails_def,
    WTree.tails_def, ImmersedWTree.body_toWTree, ImmersedWTree.body_toWTree,
    show T.twistRoot.body = .twist T.body from rfl, ImmersedWTreeBranch.toWTreeBranch_twist,
    Bool.not_false, ImmersedWTreeBranch.tails_toWTreeBranch_neg]

@[simp] theorem degree_twistRoot {n : ℕ} (T : ImmersedWTree n) :
    T.twistRoot.degree = T.degree := by
  rw [ImmersedWTree.degree_eq_toWTree T.twistRoot, ImmersedWTree.degree_eq_toWTree T,
    ← WTree.length_tails_eq_degree, ← WTree.length_tails_eq_degree,
    ← ImmersedWTree.tails_eq_toWTree, ← ImmersedWTree.tails_eq_toWTree, tails_twistRoot]

private lemma evalBranch_twistRoot_aux {n : ℕ} (env : ℕ → ReducedFreeGroup n)
    (off : ℕ) (b : ImmersedWTreeBranch n) (π : Equiv.Perm (Fin n)) :
    evalBranch env off (b.toWTreeBranch π true) =
      (evalBranch env off (b.toWTreeBranch π false))⁻¹ := by
  induction b generalizing off π with
  | leaf tail side twists =>
      simp only [ImmersedWTreeBranch.toWTreeBranch_leaf, evalBranch_leaf]
      have hmod : (twists + 1) % 2 = 0 ↔ twists % 2 ≠ 0 := by omega
      by_cases h : twists % 2 = 0 <;> simp_all
  | branch l r twists _ _ =>
      simp only [ImmersedWTreeBranch.toWTreeBranch_branch, evalBranch_branch]
      have hmod : (twists + 1) % 2 = 0 ↔ twists % 2 ≠ 0 := by omega
      by_cases h : twists % 2 = 0 <;> simp_all
  | twist s ihs =>
      rw [ImmersedWTreeBranch.toWTreeBranch_twist, Bool.not_true,
        ImmersedWTreeBranch.toWTreeBranch_twist, Bool.not_false, ihs off π, inv_inv]
  | virtConj σ s ihs =>
      simpa only [ImmersedWTreeBranch.toWTreeBranch_virtConj] using ihs off (π * σ)

theorem evalTree_twistRoot {n : ℕ} (T : ImmersedWTree n) (env : ℕ → ReducedFreeGroup n) :
    evalTree T.twistRoot env = (evalTree T env)⁻¹ := by
  rw [evalTree_def T.twistRoot, evalTree_def T]
  simp only [ImmersedWTree.twistRoot, ImmersedWTree.body_toWTree,
    ImmersedWTreeBranch.toWTreeBranch_twist, Bool.not_false, evalBranch_twistRoot_aux]
  cases T.headSide <;> simp

/-! ### 2. `WTreeUnion.headTailExchange` and `WTreeUnion.tailHeadExchange` -/

namespace WTreeUnion

/-- Endpoint expansion map for adjacent head/tail exchange. -/
def insertHTEndpoints (k₁ k₂ m len₁ len₂ idx : ℕ) :
    WTreeEndpoint → List WTreeEndpoint
  | .head r => if r = k₂ then [.head k₂, .head m] else [.head r]
  | .tail r j =>
      [.tail r j] ++
        (if r = k₂ ∧ j < len₂ then [.tail m (if j < idx then j else j + len₁)] else []) ++
        (if r = k₁ ∧ j < len₁ then [.tail m (idx + j)] else [])

/-- Exchanges an adjacent head `.head k₁` and tail `.tail k₂ idx` on strand `s` (`pre ++ .head k₁
:: .tail k₂ idx :: post`), moving the tail above the head and introducing the grafted error tree
`ImmersedWTree.graftTreeAt idx T₁ T₂`. -/
def headTailExchange {n : ℕ} (U : WTreeUnion n) (k₁ k₂ idx : ℕ) (s : Fin n)
    (pre post : List WTreeEndpoint) : WTreeUnion n :=
  let dflt : ImmersedWTree n := ⟨s, .left, .leaf s .left 0⟩
  let T₁ := U.trees.getD k₁ dflt
  let T₂ := U.trees.getD k₂ dflt
  let m := U.trees.length
  let exp := insertHTEndpoints k₁ k₂ m T₁.tails.length T₂.tails.length idx
  let mid : List WTreeEndpoint :=
    [.tail k₂ idx, .tail m (idx + T₁.tails.length)] ++
      (if k₁ = k₂ then [.tail m (idx + idx)] else []) ++
      [.head k₁] ++
      (if k₁ = k₂ then [.head m] else [])
  { trees := U.trees ++ [ImmersedWTree.graftTreeAt idx T₁ T₂]
    strands := fun t ↦
      if t = s then pre.flatMap exp ++ mid ++ post.flatMap exp
      else (U.strands t).flatMap exp }

/-- Exchanges an adjacent tail `.tail k₂ idx` and head `.head k₁` on strand `s` (`pre ++ .tail k₂
idx :: .head k₁ :: post`), moving the head above the tail and introducing the twisted grafted tree
`(ImmersedWTree.graftTreeAt idx T₁ T₂).twistRoot`. -/
def tailHeadExchange {n : ℕ} (U : WTreeUnion n) (k₂ idx k₁ : ℕ) (s : Fin n)
    (pre post : List WTreeEndpoint) : WTreeUnion n :=
  let dflt : ImmersedWTree n := ⟨s, .left, .leaf s .left 0⟩
  let T₁ := U.trees.getD k₁ dflt
  let T₂ := U.trees.getD k₂ dflt
  let m := U.trees.length
  let exp := insertHTEndpoints k₁ k₂ m T₁.tails.length T₂.tails.length idx
  let mid : List WTreeEndpoint :=
    [.tail m (idx + T₁.tails.length)] ++
      (if k₁ = k₂ then [.tail m (idx + idx)] else []) ++
      [.head k₁, .tail k₂ idx] ++
      (if k₁ = k₂ then [.head m] else [])
  { trees := U.trees ++ [(ImmersedWTree.graftTreeAt idx T₁ T₂).twistRoot]
    strands := fun t ↦
      if t = s then pre.flatMap exp ++ mid ++ post.flatMap exp
      else (U.strands t).flatMap exp }

lemma headTailExchange_trees {n : ℕ} (U : WTreeUnion n) (k₁ k₂ idx : ℕ) (s : Fin n)
    (pre post : List WTreeEndpoint) :
    (U.headTailExchange k₁ k₂ idx s pre post).trees =
      U.trees ++ [ImmersedWTree.graftTreeAt idx
        (U.trees.getD k₁ ⟨s, .left, .leaf s .left 0⟩)
        (U.trees.getD k₂ ⟨s, .left, .leaf s .left 0⟩)] := by rfl

lemma headTailExchange_strands {n : ℕ} (U : WTreeUnion n) (k₁ k₂ idx : ℕ) (s : Fin n)
    (pre post : List WTreeEndpoint) (t : Fin n) :
    (U.headTailExchange k₁ k₂ idx s pre post).strands t =
      let dflt : ImmersedWTree n := ⟨s, .left, .leaf s .left 0⟩
      let T₁ := U.trees.getD k₁ dflt
      let T₂ := U.trees.getD k₂ dflt
      let m := U.trees.length
      let exp := insertHTEndpoints k₁ k₂ m T₁.tails.length T₂.tails.length idx
      let mid : List WTreeEndpoint :=
        [.tail k₂ idx, .tail m (idx + T₁.tails.length)] ++
          (if k₁ = k₂ then [.tail m (idx + idx)] else []) ++
          [.head k₁] ++
          (if k₁ = k₂ then [.head m] else [])
      if t = s then pre.flatMap exp ++ mid ++ post.flatMap exp
      else (U.strands t).flatMap exp := by
  unfold headTailExchange; rfl

lemma tailHeadExchange_trees {n : ℕ} (U : WTreeUnion n) (k₂ idx k₁ : ℕ) (s : Fin n)
    (pre post : List WTreeEndpoint) :
    (U.tailHeadExchange k₂ idx k₁ s pre post).trees =
      U.trees ++ [(ImmersedWTree.graftTreeAt idx
        (U.trees.getD k₁ ⟨s, .left, .leaf s .left 0⟩)
        (U.trees.getD k₂ ⟨s, .left, .leaf s .left 0⟩)).twistRoot] := by rfl

lemma tailHeadExchange_strands {n : ℕ} (U : WTreeUnion n) (k₂ idx k₁ : ℕ) (s : Fin n)
    (pre post : List WTreeEndpoint) (t : Fin n) :
    (U.tailHeadExchange k₂ idx k₁ s pre post).strands t =
      let dflt : ImmersedWTree n := ⟨s, .left, .leaf s .left 0⟩
      let T₁ := U.trees.getD k₁ dflt
      let T₂ := U.trees.getD k₂ dflt
      let m := U.trees.length
      let exp := insertHTEndpoints k₁ k₂ m T₁.tails.length T₂.tails.length idx
      let mid : List WTreeEndpoint :=
        [.tail m (idx + T₁.tails.length)] ++
          (if k₁ = k₂ then [.tail m (idx + idx)] else []) ++
          [.head k₁, .tail k₂ idx] ++
          (if k₁ = k₂ then [.head m] else [])
      if t = s then pre.flatMap exp ++ mid ++ post.flatMap exp
      else (U.strands t).flatMap exp := by
  unfold tailHeadExchange; rfl

private lemma count_flatMap_insertHTEndpoints (k₁ k₂ m len₁ len₂ idx : ℕ) (hidx : idx < len₂)
    (l : List WTreeEndpoint) (e : WTreeEndpoint) :
    (l.flatMap (insertHTEndpoints k₁ k₂ m len₁ len₂ idx)).count e =
      match e with
      | .head r => l.count (.head r) + if r = m then l.count (.head k₂) else 0
      | .tail r j =>
          l.count (.tail r j) +
            (if r = m ∧ j < idx then l.count (.tail k₂ j) else 0) +
            (if r = m ∧ idx ≤ j ∧ j < idx + len₁ then l.count (.tail k₁ (j - idx)) else 0) +
            (if r = m ∧ idx + len₁ ≤ j ∧ j < len₂ + len₁ then
              l.count (.tail k₂ (j - len₁)) else 0) := by
  induction l with
  | nil => cases e <;> simp
  | cons a rest ih =>
      rw [List.flatMap_cons, List.count_append, ih]
      cases a with
      | head r' =>
          cases e with
          | head r =>
              simp only [insertHTEndpoints]
              by_cases hr2 : r' = k₂
              all_goals simp [hr2, List.count_cons, List.count_nil, beq_iff_eq,
                WTreeEndpoint.head.injEq]
              all_goals split_ifs
              all_goals omega
          | tail r j =>
              have hht : ∀ q l', (WTreeEndpoint.head r' :: rest).count (.tail q l') =
                  rest.count (.tail q l') := fun q l' ↦ List.count_cons_of_ne (by simp)
              have h0 : (if r' = k₂ then [WTreeEndpoint.head k₂, .head m] else [.head r']).count
                  (.tail r j) = 0 := by split_ifs <;> simp [List.count_cons_of_ne]
              simp only [insertHTEndpoints, hht, h0, zero_add]
      | tail r' j' =>
          cases e with
          | head r =>
              have h0 : ([WTreeEndpoint.tail r' j']).count (.head r) = 0 :=
                List.count_cons_of_ne (by simp)
              have h1 : (if r' = k₂ ∧ j' < len₂ then
                  [WTreeEndpoint.tail m (if j' < idx then j' else j' + len₁)] else []).count
                  (.head r) = 0 := by split_ifs <;> simp [List.count_cons_of_ne]
              have h2 : (if r' = k₁ ∧ j' < len₁ then
                  [WTreeEndpoint.tail m (idx + j')] else []).count (.head r) = 0 := by
                split_ifs <;> simp [List.count_cons_of_ne]
              simp only [insertHTEndpoints, List.count_append, h0, h1, h2, add_zero, zero_add]
              rw [List.count_cons_of_ne (by simp), List.count_cons_of_ne (by simp)]
          | tail r j =>
              have hk2a : (if r' = k₂ ∧ j' < len₂ then
                    [WTreeEndpoint.tail m (if j' < idx then j' else j' + len₁)] else []).count
                    (.tail r j) =
                  (if r = m ∧ j < idx then if r' = k₂ ∧ j' = j then 1 else 0 else 0) +
                  (if r = m ∧ idx + len₁ ≤ j ∧ j < len₂ + len₁ then
                    if r' = k₂ ∧ j' = j - len₁ then 1 else 0 else 0) := by
                by_cases h1 : r' = k₂ ∧ j' < len₂ <;>
                  by_cases h2 : r = m ∧ j < idx <;>
                  by_cases h3 : r = m ∧ idx + len₁ ≤ j ∧ j < len₂ + len₁
                all_goals simp [h1, h2, h3, List.count_cons, List.count_nil, beq_iff_eq,
                  WTreeEndpoint.tail.injEq]
                all_goals split_ifs
                all_goals omega
              have hk1 : (if r' = k₁ ∧ j' < len₁ then
                    [WTreeEndpoint.tail m (idx + j')] else []).count (.tail r j) =
                  if r = m ∧ idx ≤ j ∧ j < idx + len₁ then
                    if r' = k₁ ∧ j' = j - idx then 1 else 0 else 0 := by
                by_cases h1 : r' = k₁ ∧ j' < len₁ <;>
                  by_cases h2 : r = m ∧ idx ≤ j ∧ j < idx + len₁
                all_goals simp [h1, h2, List.count_cons, List.count_nil, beq_iff_eq,
                  WTreeEndpoint.tail.injEq]
                all_goals try split_ifs
                all_goals omega
              simp only [insertHTEndpoints, List.count_append, hk2a, hk1, List.count_cons,
                List.count_nil, beq_iff_eq, WTreeEndpoint.tail.injEq, zero_add]
              split_ifs <;> omega

private lemma valid_ht_core {n : ℕ} {U : WTreeUnion n} (hU : U.Valid)
    {k₁ k₂ idx : ℕ} {s : Fin n} {pre post mid0 mid' : List WTreeEndpoint}
    (hstr_mid0 : U.strands s = pre ++ mid0 ++ post)
    (hk1 : k₁ < U.trees.length) (hk2 : k₂ < U.trees.length)
    (hidx : idx < U.trees[k₂].tails.length)
    {Tnew : ImmersedWTree n}
    (hTnew_head : Tnew.head = U.trees[k₂].head)
    (hTnew_tails : Tnew.tails =
      U.trees[k₂].tails.take idx ++ U.trees[k₁].tails ++ U.trees[k₂].tails.drop idx)
    (U' : WTreeUnion n)
    (hU'_trees : U'.trees = U.trees ++ [Tnew])
    (hU'_strands : ∀ t, U'.strands t =
      let m := U.trees.length
      let T₁ := U.trees[k₁]
      let T₂ := U.trees[k₂]
      let exp := insertHTEndpoints k₁ k₂ m T₁.tails.length T₂.tails.length idx
      if t = s then pre.flatMap exp ++ mid' ++ post.flatMap exp
      else (U.strands t).flatMap exp)
    (hmid'_cnt : ∀ e, mid'.count e = mid0.count e +
      (if k₁ = k₂ then [WTreeEndpoint.head U.trees.length,
        .tail U.trees.length (idx + idx)] else []).count e +
      ([WTreeEndpoint.tail U.trees.length (idx + U.trees[k₁].tails.length)]).count e)
    (hmid0_sub : ∀ e ∈ mid0, e = .head k₁ ∨ e = .tail k₂ idx)
    (hmid0_k2 : mid0.count (.head k₂) = if k₁ = k₂ then 1 else 0)
    (hmid0_tail : mid0.count (.tail k₂ idx) = 1) :
    U'.Valid := by
  rw [valid_iff] at hU ⊢
  set m := U.trees.length
  set T₁ := U.trees[k₁]
  set T₂ := U.trees[k₂]
  have hlenU' : U'.trees.length = m + 1 := by simp [hU'_trees, m]
  have hm_head : ∀ t, (U.strands t).count (.head m) = 0 := fun t ↦
    List.count_eq_zero.mpr fun hmem ↦ (hU.2.2 t (.head m) hmem).ne rfl
  have hm_tail : ∀ t j, (U.strands t).count (.tail m j) = 0 := fun t j ↦
    List.count_eq_zero.mpr fun hmem ↦ (hU.2.2 t (.tail m j) hmem).1.ne rfl
  have hsplit_cnt : ∀ e, (U.strands s).count e =
      pre.count e + mid0.count e + post.count e := fun e ↦ by
    rw [hstr_mid0, List.count_append, List.count_append]
  have hm_pre_head : pre.count (.head m) = 0 := by
    have := hm_head s; rw [hsplit_cnt] at this; omega
  have hm_post_head : post.count (.head m) = 0 := by
    have := hm_head s; rw [hsplit_cnt] at this; omega
  have hm_mid0_head : mid0.count (.head m) = 0 := by
    have := hm_head s; rw [hsplit_cnt] at this; omega
  have hm_pre_tail : ∀ j, pre.count (.tail m j) = 0 := fun j ↦ by
    have := hm_tail s j; rw [hsplit_cnt] at this; omega
  have hm_post_tail : ∀ j, post.count (.tail m j) = 0 := fun j ↦ by
    have := hm_tail s j; rw [hsplit_cnt] at this; omega
  have hm_mid0_tail : ∀ j, mid0.count (.tail m j) = 0 := fun j ↦ by
    have := hm_tail s j; rw [hsplit_cnt] at this; omega
  have hcount_head : ∀ t r, (U'.strands t).count (.head r) =
      if r = m then (U.strands t).count (.head k₂) else (U.strands t).count (.head r) := by
    intro t r
    by_cases hts : t = s
    · subst hts
      simp only [hU'_strands, ↓reduceIte, List.count_append,
        count_flatMap_insertHTEndpoints _ _ _ _ _ _ hidx, hmid'_cnt]
      have hnone1 : ([WTreeEndpoint.tail m (idx + T₁.tails.length)]).count (.head r) = 0 :=
        List.count_cons_of_ne (by simp)
      have hnone2 : (if k₁ = k₂ then [WTreeEndpoint.head m, .tail m (idx + idx)] else []).count
          (.head r) = if k₁ = k₂ ∧ r = m then 1 else 0 := by
        by_cases heq : k₁ = k₂
        · by_cases hrm : r = m
          · subst hrm; simp [heq]
          · simp [heq, hrm, Ne.symm hrm]
        · simp [heq]
      rw [hnone1, hnone2, hsplit_cnt]
      by_cases hrm : r = m
      · subst hrm; simp [hm_pre_head, hm_post_head, hm_mid0_head, hmid0_k2]
      · have hsp := hsplit_cnt (.head r); simp [hrm]; omega
    · rw [hU'_strands t]
      simp only [hts, ↓reduceIte, count_flatMap_insertHTEndpoints _ _ _ _ _ _ hidx]
      split_ifs with hrm
      · subst hrm; simp [hm_head t]
      · rfl
  have hmid0_tail_other : ∀ r j, ¬ (r = k₂ ∧ j = idx) → mid0.count (.tail r j) = 0 := by
    intro r j hne
    rw [List.count_eq_zero]
    intro hmem
    rcases hmid0_sub (.tail r j) hmem with h1 | h2
    · cases h1
    · cases h2; exact hne ⟨rfl, rfl⟩
  have hcount_tail : ∀ t r j, (U'.strands t).count (.tail r j) =
      if r = m then
        (if j < idx then (U.strands t).count (.tail k₂ j) else 0) +
        (if idx ≤ j ∧ j < idx + T₁.tails.length then
          (U.strands t).count (.tail k₁ (j - idx)) else 0) +
        (if idx + T₁.tails.length ≤ j ∧ j < T₂.tails.length + T₁.tails.length then
          (U.strands t).count (.tail k₂ (j - T₁.tails.length)) else 0)
      else (U.strands t).count (.tail r j) := by
    intro t r j
    by_cases hts : t = s
    · subst hts
      simp only [hU'_strands, ↓reduceIte, List.count_append,
        count_flatMap_insertHTEndpoints _ _ _ _ _ _ hidx, hmid'_cnt]
      have hc1 : (if k₁ = k₂ then [WTreeEndpoint.head m, .tail m (idx + idx)] else []).count
          (.tail r j) = if k₁ = k₂ ∧ r = m ∧ j = idx + idx then 1 else 0 := by
        by_cases heq : k₁ = k₂
        · by_cases hrm : r = m
          · subst hrm
            by_cases hj : j = idx + idx
            · subst hj; simp [heq]
            · simp [heq, hj, Ne.symm hj]
          · simp [heq, hrm, Ne.symm hrm]
        · simp [heq]
      have hc2 : ([WTreeEndpoint.tail m (idx + T₁.tails.length)]).count (.tail r j) =
          if r = m ∧ j = idx + T₁.tails.length then 1 else 0 := by
        by_cases hrm : r = m
        · subst hrm
          by_cases hj : j = idx + T₁.tails.length
          · subst hj; simp
          · simp [hj, Ne.symm hj]
        · simp [hrm, Ne.symm hrm]
      rw [hc1, hc2]
      by_cases hrm : r = m
      · subst hrm
        simp only [hm_pre_tail, hm_post_tail, hm_mid0_tail, zero_add, ↓reduceIte, true_and]
        have hlen1_pos : 0 < T₁.tails.length := by
          rw [ImmersedWTree.tails_eq_toWTree, WTree.tails_def, WTreeBranch.length_tails]
          exact Nat.succ_pos _
        rw [hsplit_cnt (.tail k₂ j), hsplit_cnt (.tail k₁ (j - idx)),
          hsplit_cnt (.tail k₂ (j - T₁.tails.length))]
        suffices hmid_eq :
            (if k₁ = k₂ ∧ j = idx + idx then 1 else 0) +
              (if j = idx + T₁.tails.length then 1 else 0) =
            (if j < idx then mid0.count (.tail k₂ j) else 0) +
              (if idx ≤ j ∧ j < idx + T₁.tails.length then
                mid0.count (.tail k₁ (j - idx)) else 0) +
              (if idx + T₁.tails.length ≤ j ∧ j < T₂.tails.length + T₁.tails.length then
                mid0.count (.tail k₂ (j - T₁.tails.length)) else 0) by
          split_ifs at hmid_eq ⊢ <;> omega
        by_cases hj1 : j < idx
        · have hne1 : ¬ (k₁ = k₂ ∧ j = idx + idx) := by omega
          have hne2 : j ≠ idx + T₁.tails.length := by omega
          have hne3 : ¬ (idx ≤ j ∧ j < idx + T₁.tails.length) := by omega
          have hne4 : ¬ (idx + T₁.tails.length ≤ j ∧ j < T₂.tails.length + T₁.tails.length) := by
            omega
          simp only [hne1, hne2, hj1, hne3, hne4, ↓reduceIte, hmid0_tail_other k₂ j (by omega)]
        · by_cases hj2 : idx ≤ j ∧ j < idx + T₁.tails.length
          · have hne2 : j ≠ idx + T₁.tails.length := by omega
            have hne4 : ¬ (idx + T₁.tails.length ≤ j ∧ j < T₂.tails.length + T₁.tails.length) := by
              omega
            simp only [hne2, hj1, hj2, hne4, and_self, ↓reduceIte]
            by_cases hself : k₁ = k₂ ∧ j = idx + idx
            · simp [hself.1, hself.2, hmid0_tail]
            · have hne_pair : ¬ (k₁ = k₂ ∧ j - idx = idx) := fun ⟨h1, h2⟩ ↦ hself ⟨h1, by omega⟩
              simp [hself, hmid0_tail_other k₁ (j - idx) hne_pair]
          · have hne1 : ¬ (k₁ = k₂ ∧ j = idx + idx) := fun ⟨heq, hj_eq⟩ ↦ by
              have hlen12 : T₁.tails.length = T₂.tails.length := by simp [T₁, T₂, heq]
              omega
            simp only [hne1, hj1, hj2, ↓reduceIte]
            by_cases hj3 : j = idx + T₁.tails.length
            · simp [hj3, hidx, hmid0_tail]
            · simp only [hj3, ↓reduceIte]
              by_cases hj4 : idx + T₁.tails.length ≤ j ∧ j < T₂.tails.length + T₁.tails.length
              · have hm0 := hmid0_tail_other k₂ (j - T₁.tails.length) (by omega)
                simp [hj4, hm0]
              · simp only [hj4, ↓reduceIte]
      · have hsp := hsplit_cnt (.tail r j); simp [hrm]; omega
    · rw [hU'_strands t]
      simp only [hts, ↓reduceIte, count_flatMap_insertHTEndpoints _ _ _ _ _ _ hidx]
      by_cases hrm : r = m
      · subst hrm; simp [hm_tail t]
      · simp [hrm]
  refine ⟨?_, ?_, ?_⟩
  · intro r hr t
    rw [hlenU'] at hr
    rw [hcount_head t r]
    by_cases hrm : r = m
    · subst hrm
      have hget : U'.trees[m]'(by rw [hlenU']; omega) = Tnew := by simp [hU'_trees, m]
      simp only [↓reduceIte, hget, hTnew_head]
      simpa [T₂] using hU.1 k₂ hk2 t
    · have hrm' : r < m := by omega
      have hget : U'.trees[r]'(by rw [hlenU']; omega) = U.trees[r] := by
        simp [hU'_trees, List.getElem_append_left hrm']
      simp only [hrm, ↓reduceIte, hget]
      exact hU.1 r hrm' t
  · intro r hr j hj t
    rw [hlenU'] at hr
    rw [hcount_tail t r j]
    by_cases hrm : r = m
    · subst hrm
      have hget : U'.trees[m]'(by rw [hlenU']; omega) = Tnew := by simp [hU'_trees, m]
      have hlen_new : Tnew.tails.length = T₂.tails.length + T₁.tails.length := by
        rw [hTnew_tails, List.length_append, List.length_append, List.length_take,
          List.length_drop]
        omega
      have hj' : j < T₂.tails.length + T₁.tails.length := by simpa [hget, hlen_new] using hj
      have htake : (T₂.tails.take idx).length = idx := List.length_take_of_le hidx.le
      simp only [↓reduceIte]
      by_cases hj1 : j < idx
      · have hne2 : ¬ (idx ≤ j ∧ j < idx + T₁.tails.length) := by omega
        have hne3 : ¬ (idx + T₁.tails.length ≤ j ∧ j < T₂.tails.length + T₁.tails.length) := by
          omega
        have htail_eq : (U'.trees[m]'(by rw [hlenU']; omega)).tails[j] = T₂.tails[j] := by
          simp only [hget, hTnew_tails]
          rw [List.getElem_append_left (by simp [htake]; omega),
            List.getElem_append_left (by simp [htake]; omega), List.getElem_take]
        simp only [hj1, hne2, hne3, htail_eq]
        exact hU.2.1 k₂ hk2 j (show j < T₂.tails.length by omega) t
      · by_cases hj2 : idx ≤ j ∧ j < idx + T₁.tails.length
        · have hne3 : ¬ (idx + T₁.tails.length ≤ j ∧ j < T₂.tails.length + T₁.tails.length) := by
            omega
          have htail_eq : (U'.trees[m]'(by rw [hlenU']; omega)).tails[j] =
              T₁.tails[j - idx]'(by omega) := by
            simp only [hget, hTnew_tails]
            rw [List.getElem_append_left (by simp [htake]; omega),
              List.getElem_append_right (by simp [htake]; omega)]
            congr 1; rw [htake]
          simp only [hj1, hj2, hne3, htail_eq]
          simpa [T₁] using hU.2.1 k₁ hk1 (j - idx) (show j - idx < U.trees[k₁].tails.length by
            simpa [T₁] using (by omega : j - idx < T₁.tails.length)) t
        · have hj3 : idx + T₁.tails.length ≤ j ∧ j < T₂.tails.length + T₁.tails.length := by
            omega
          have htail_eq : (U'.trees[m]'(by rw [hlenU']; omega)).tails[j] =
              T₂.tails[j - T₁.tails.length]'(by omega) := by
            simp only [hget, hTnew_tails]
            rw [List.getElem_append_right (by simp [htake]; omega), List.getElem_drop]
            congr 1; simp [List.length_append, htake]; omega
          simp only [hj1, hj2, hj3, htail_eq]
          simpa [T₂] using hU.2.1 k₂ hk2 (j - T₁.tails.length)
            (show j - T₁.tails.length < U.trees[k₂].tails.length by
              simpa [T₂] using (by omega : j - T₁.tails.length < T₂.tails.length)) t
    · have hrm' : r < m := by omega
      have hget : U'.trees[r]'(by rw [hlenU']; omega) = U.trees[r] := by
        simp [hU'_trees, List.getElem_append_left hrm']
      have hj' : j < U.trees[r].tails.length := by simpa [hget] using hj
      simp only [hrm, ↓reduceIte]
      simpa [hget] using hU.2.1 r hrm' j hj' t
  · intro t e he
    have hpos : 0 < (U'.strands t).count e := List.count_pos_iff.mpr he
    cases e with
    | head r =>
        dsimp only
        rw [hcount_head] at hpos
        split_ifs at hpos with hrm
        · rw [hlenU']; omega
        · exact Nat.lt_trans (hU.2.2 t (.head r) (List.count_pos_iff.mp hpos))
            (by rw [hlenU']; omega)
    | tail r j =>
        rw [hcount_tail] at hpos
        by_cases hrm : r = m
        · subst hrm
          simp only [↓reduceIte] at hpos
          refine ⟨by rw [hlenU']; omega, ?_⟩
          have hget : U'.trees[m]'(by rw [hlenU']; omega) = Tnew := by simp [hU'_trees, m]
          have hlen_new : Tnew.tails.length = T₂.tails.length + T₁.tails.length := by
            rw [hTnew_tails, List.length_append, List.length_append, List.length_take,
              List.length_drop]
            omega
          rw [hget, hlen_new]
          split_ifs at hpos <;> omega
        · simp only [hrm, ↓reduceIte] at hpos
          rcases hU.2.2 t (.tail r j) (List.count_pos_iff.mp hpos) with ⟨hr, hj⟩
          refine ⟨by rw [hlenU']; omega, ?_⟩
          have hget : U'.trees[r]'(by rw [hlenU']; omega) = U.trees[r] := by
            simp [hU'_trees, List.getElem_append_left hr]
          rwa [hget]

/-- Exchanging an adjacent head `.head k₁` and tail `.tail k₂ idx` preserves `Valid` (Lemma 1.9).
-/
theorem valid_headTailExchange {n : ℕ} {U : WTreeUnion n} (hU : U.Valid) {k₁ k₂ idx : ℕ}
    {s : Fin n} {pre post : List WTreeEndpoint}
    (hstr : U.strands s = pre ++ .head k₁ :: .tail k₂ idx :: post) :
    (U.headTailExchange k₁ k₂ idx s pre post).Valid := by
  have hUv := (valid_iff).mp hU
  have hk1 : k₁ < U.trees.length := hUv.2.2 s (.head k₁) (by simp [hstr])
  rcases hUv.2.2 s (.tail k₂ idx) (by simp [hstr]) with ⟨hk2, hidx⟩
  have hT1 : U.trees[k₁]?.getD ⟨s, .left, .leaf s .left 0⟩ = U.trees[k₁] := by
    simp [List.getElem?_eq_getElem hk1]
  have hT2 : U.trees[k₂]?.getD ⟨s, .left, .leaf s .left 0⟩ = U.trees[k₂] := by
    simp [List.getElem?_eq_getElem hk2]
  refine valid_ht_core hU (mid0 := [.head k₁, .tail k₂ idx])
    (mid' := [.tail k₂ idx, .tail U.trees.length (idx + U.trees[k₁].tails.length)] ++
      (if k₁ = k₂ then [.tail U.trees.length (idx + idx)] else []) ++ [.head k₁] ++
      (if k₁ = k₂ then [.head U.trees.length] else []))
    (by simpa [List.append_assoc] using hstr) hk1 hk2 hidx
    (head_graftTreeAt idx U.trees[k₁] U.trees[k₂])
    (tails_graftTreeAt _ _ hidx)
    (U.headTailExchange k₁ k₂ idx s pre post)
    (by simp [headTailExchange_trees, hT1, hT2])
    (fun t ↦ by simp [headTailExchange_strands, hT1, hT2])
    (fun e ↦ by
      by_cases heq : k₁ = k₂ <;> simp [heq, List.count_cons, List.count_nil] <;> omega)
    (fun e he ↦ by simpa using he)
    (by by_cases heq : k₁ = k₂ <;> simp [heq])
    (by simp)

/-- Exchanging an adjacent tail `.tail k₂ idx` and head `.head k₁` preserves `Valid` (Lemma 1.9).
-/
theorem valid_tailHeadExchange {n : ℕ} {U : WTreeUnion n} (hU : U.Valid) {k₂ idx k₁ : ℕ}
    {s : Fin n} {pre post : List WTreeEndpoint}
    (hstr : U.strands s = pre ++ .tail k₂ idx :: .head k₁ :: post) :
    (U.tailHeadExchange k₂ idx k₁ s pre post).Valid := by
  have hUv := (valid_iff).mp hU
  have hk1 : k₁ < U.trees.length := hUv.2.2 s (.head k₁) (by simp [hstr])
  rcases hUv.2.2 s (.tail k₂ idx) (by simp [hstr]) with ⟨hk2, hidx⟩
  have hT1 : U.trees[k₁]?.getD ⟨s, .left, .leaf s .left 0⟩ = U.trees[k₁] := by
    simp [List.getElem?_eq_getElem hk1]
  have hT2 : U.trees[k₂]?.getD ⟨s, .left, .leaf s .left 0⟩ = U.trees[k₂] := by
    simp [List.getElem?_eq_getElem hk2]
  refine valid_ht_core hU (mid0 := [.tail k₂ idx, .head k₁])
    (mid' := [.tail U.trees.length (idx + U.trees[k₁].tails.length)] ++
      (if k₁ = k₂ then [.tail U.trees.length (idx + idx)] else []) ++
      [.head k₁, .tail k₂ idx] ++
      (if k₁ = k₂ then [.head U.trees.length] else []))
    (by simpa [List.append_assoc] using hstr) hk1 hk2 hidx
    (Tnew := (ImmersedWTree.graftTreeAt idx U.trees[k₁] U.trees[k₂]).twistRoot)
    (by simp) (by simp [tails_graftTreeAt _ _ hidx])
    (U.tailHeadExchange k₂ idx k₁ s pre post)
    (by simp [tailHeadExchange_trees, hT1, hT2])
    (fun t ↦ by simp [tailHeadExchange_strands, hT1, hT2])
    (fun e ↦ by
      by_cases heq : k₁ = k₂ <;> simp [heq, List.count_cons, List.count_nil] <;> omega)
    (fun e he ↦ by simpa [or_comm] using he)
    (by by_cases heq : k₁ = k₂ <;> simp [heq])
    (by simp)

lemma strandTailAcc?_eq_none_of_not_mem {n : ℕ} (U : WTreeUnion n)
    (env : ℕ → ℕ → ReducedFreeGroup n) (k idx : ℕ) :
    ∀ (l : List WTreeEndpoint) (acc : ReducedFreeGroup n),
      .tail k idx ∉ l → strandTailAcc? U env k idx acc l = none
  | [], _, _ => by simp [strandTailAcc?_eq_none_of_isEmpty]
  | .head q :: rest, acc, hnot => by
      rw [strandTailAcc?_head]
      exact strandTailAcc?_eq_none_of_not_mem U env k idx rest _
        fun h ↦ hnot (List.mem_cons_of_mem _ h)
  | .tail q j :: rest, acc, hnot => by
      have hnp : ¬ (q = k ∧ j = idx) := fun ⟨h1, h2⟩ ↦
        hnot (by subst h1 h2; exact List.mem_cons_self)
      rw [strandTailAcc?_tail, ite_eq_right_iff.mpr fun h ↦ False.elim (hnp h)]
      exact strandTailAcc?_eq_none_of_not_mem U env k idx rest acc
        fun h ↦ hnot (List.mem_cons_of_mem _ h)

lemma ht_flat_core {n : ℕ} (U U' : WTreeUnion n) (env' : ℕ → ℕ → ReducedFreeGroup n)
    (k₁ k₂ m len₁ len₂ idx : ℕ) (hidx : idx < len₂) (hlen1 : 0 < len₁)
    (heval_lt : ∀ r < m, r ≠ k₂ → evalTreeAt U' env' r = evalTreeAt U (fixedEnv U) r)
    (heval_k2m : evalTreeAt U' env' k₂ * evalTreeAt U' env' m = evalTreeAt U (fixedEnv U) k₂) :
    (∀ (l : List WTreeEndpoint) (acc : ReducedFreeGroup n), (∀ e ∈ l, e.treeIdx < m) →
      strandBotAcc U' env' acc (l.flatMap (insertHTEndpoints k₁ k₂ m len₁ len₂ idx)) =
        strandBotAcc U (fixedEnv U) acc l) ∧
    (∀ (r i : ℕ) (_hr : r < m) (l : List WTreeEndpoint) (acc : ReducedFreeGroup n),
      (∀ e ∈ l, e.treeIdx < m) →
      strandTailAcc? U' env' r i acc (l.flatMap (insertHTEndpoints k₁ k₂ m len₁ len₂ idx)) =
        strandTailAcc? U (fixedEnv U) r i acc l) ∧
    (∀ (l : List WTreeEndpoint) (acc : ReducedFreeGroup n),
      (∀ e ∈ l, e.treeIdx < m) → .tail k₂ idx ∉ l →
      strandTailAcc? U' env' m (idx + len₁) acc
        (l.flatMap (insertHTEndpoints k₁ k₂ m len₁ len₂ idx)) = none) ∧
    (∀ (i : ℕ) (_hi : i < len₂ + len₁) (_hne_idx : i ≠ idx + len₁)
      (l : List WTreeEndpoint) (acc : ReducedFreeGroup n),
      (∀ e ∈ l, e.treeIdx < m) → (k₁ = k₂ → .tail k₂ idx ∉ l) →
      strandTailAcc? U' env' m i acc (l.flatMap (insertHTEndpoints k₁ k₂ m len₁ len₂ idx)) =
        if i < idx then strandTailAcc? U (fixedEnv U) k₂ i acc l
        else if i < idx + len₁ then strandTailAcc? U (fixedEnv U) k₁ (i - idx) acc l
        else strandTailAcc? U (fixedEnv U) k₂ (i - len₁) acc l) := by
  have hnohead : ∀ (acc : ReducedFreeGroup n) (l : List WTreeEndpoint),
      (∀ e ∈ l, ∃ r j, e = .tail r j) → strandBotAcc U' env' acc l = acc := by
    intro acc l hl
    induction l generalizing acc with
    | nil => simp [strandBotAcc_nil]
    | cons a rest ih =>
        rcases hl a List.mem_cons_self with ⟨r, j, rfl⟩
        rw [strandBotAcc_tail]
        exact ih acc fun e he ↦ hl e (List.mem_cons_of_mem _ he)
  have hconj_k2 : ∀ acc, (evalTreeAt U' env' m)⁻¹ *
      ((evalTreeAt U' env' k₂)⁻¹ * acc * evalTreeAt U' env' k₂) * evalTreeAt U' env' m =
      (evalTreeAt U (fixedEnv U) k₂)⁻¹ * acc * evalTreeAt U (fixedEnv U) k₂ := fun acc ↦ by
    rw [← heval_k2m]; group
  have hbot : ∀ (l : List WTreeEndpoint) (acc : ReducedFreeGroup n), (∀ e ∈ l, e.treeIdx < m) →
      strandBotAcc U' env' acc (l.flatMap (insertHTEndpoints k₁ k₂ m len₁ len₂ idx)) =
        strandBotAcc U (fixedEnv U) acc l := by
    intro l acc hl
    induction l generalizing acc with
    | nil => simp [strandBotAcc_nil]
    | cons a rest ih =>
        have hrest : ∀ e ∈ rest, e.treeIdx < m := fun e he ↦ hl e (List.mem_cons_of_mem _ he)
        cases a with
        | head r =>
            have hr : r < m := by simpa using hl (.head r) List.mem_cons_self
            simp only [List.flatMap_cons, insertHTEndpoints]
            by_cases hr2 : r = k₂
            · subst hr2
              simp only [↓reduceIte, List.cons_append, List.nil_append, strandBotAcc_head,
                hconj_k2]
              exact ih _ hrest
            · simp only [hr2, ↓reduceIte, List.cons_append, List.nil_append, strandBotAcc_head,
                heval_lt r hr hr2]
              exact ih _ hrest
        | tail r j =>
            simp only [List.flatMap_cons, insertHTEndpoints, List.append_assoc, strandBotAcc_append,
              strandBotAcc_tail, strandBotAcc_nil]
            have h1 := hnohead acc
              (if r = k₂ ∧ j < len₂ then [.tail m (if j < idx then j else j + len₁)] else [])
              (fun e he ↦ by split_ifs at he <;> simp_all)
            have h2 := hnohead acc
              (if r = k₁ ∧ j < len₁ then [.tail m (idx + j)] else [])
              (fun e he ↦ by split_ifs at he <;> simp_all)
            rw [h1, h2]; exact ih acc hrest
  refine ⟨hbot, ?_, ?_, ?_⟩
  · intro r i hr l acc hl
    induction l generalizing acc with
    | nil => simp [strandTailAcc?_eq_none_of_isEmpty]
    | cons a rest ih =>
        have hrest : ∀ e ∈ rest, e.treeIdx < m := fun e he ↦ hl e (List.mem_cons_of_mem _ he)
        cases a with
        | head q =>
            have hq : q < m := by simpa using hl (.head q) List.mem_cons_self
            simp only [List.flatMap_cons, insertHTEndpoints]
            by_cases hq2 : q = k₂
            · subst hq2
              simp only [↓reduceIte, List.cons_append, List.nil_append, strandTailAcc?_head,
                hconj_k2]
              exact ih _ hrest
            · simp only [hq2, ↓reduceIte, List.cons_append, List.nil_append, strandTailAcc?_head,
                heval_lt q hq hq2]
              exact ih _ hrest
        | tail q j =>
            simp only [List.flatMap_cons, insertHTEndpoints, List.append_assoc,
              strandTailAcc?_append, strandTailAcc?_tail]
            by_cases hmatch : q = r ∧ j = i
            · simp [hmatch]
            · have hnone1 : ∀ a, strandTailAcc? U' env' r i a
                  (if q = k₂ ∧ j < len₂ then [.tail m (if j < idx then j else j + len₁)] else []) =
                  none := fun a ↦ by
                by_cases h1 : q = k₂ ∧ j < len₂
                · simp [h1, strandTailAcc?_eq_none_of_isEmpty, strandTailAcc?_tail, hr.ne.symm]
                · simp [h1, strandTailAcc?_eq_none_of_isEmpty]
              have hnone2 : ∀ a, strandTailAcc? U' env' r i a
                  (if q = k₁ ∧ j < len₁ then [.tail m (idx + j)] else []) = none := fun a ↦ by
                by_cases h1 : q = k₁ ∧ j < len₁
                · simp [h1, strandTailAcc?_eq_none_of_isEmpty, strandTailAcc?_tail, hr.ne.symm]
                · simp [h1, strandTailAcc?_eq_none_of_isEmpty]
              have h1 := fun a ↦ hnohead a
                (if q = k₂ ∧ j < len₂ then [.tail m (if j < idx then j else j + len₁)] else [])
                (fun e he ↦ by split_ifs at he <;> simp_all)
              have h2 := fun a ↦ hnohead a
                (if q = k₁ ∧ j < len₁ then [.tail m (idx + j)] else [])
                (fun e he ↦ by split_ifs at he <;> simp_all)
              simp only [hmatch, ↓reduceIte, strandTailAcc?_eq_none_of_isEmpty, List.isEmpty_nil,
                strandBotAcc_tail, strandBotAcc_nil]
              rw [hnone1, h1, hnone2, h2]; exact ih acc hrest
  · intro l acc hl hnot
    induction l generalizing acc with
    | nil => simp [strandTailAcc?_eq_none_of_isEmpty]
    | cons a rest ih =>
        have hrest : ∀ e ∈ rest, e.treeIdx < m := fun e he ↦ hl e (List.mem_cons_of_mem _ he)
        have hnot' : .tail k₂ idx ∉ rest := fun hmem ↦ hnot (List.mem_cons_of_mem _ hmem)
        cases a with
        | head q =>
            have hq : q < m := by simpa using hl (.head q) List.mem_cons_self
            simp only [List.flatMap_cons, insertHTEndpoints]
            by_cases hq2 : q = k₂
            · subst hq2
              simp only [↓reduceIte, List.cons_append, List.nil_append, strandTailAcc?_head]
              exact ih _ hrest hnot'
            · simp only [hq2, ↓reduceIte, List.cons_append, List.nil_append, strandTailAcc?_head]
              exact ih _ hrest hnot'
        | tail q j =>
            have hq : q < m := by simpa using hl (.tail q j) List.mem_cons_self
            have hne_pair : ¬ (q = k₂ ∧ j = idx) := fun ⟨h1, h2⟩ ↦ by
              subst h1 h2; exact hnot List.mem_cons_self
            simp only [List.flatMap_cons, insertHTEndpoints, List.append_assoc,
              strandTailAcc?_append, strandTailAcc?_tail, hq.ne, false_and, ↓reduceIte,
              strandTailAcc?_eq_none_of_isEmpty, List.isEmpty_nil, strandBotAcc_tail,
              strandBotAcc_nil]
            have hnone1 : ∀ a, strandTailAcc? U' env' m (idx + len₁) a
                (if q = k₂ ∧ j < len₂ then [.tail m (if j < idx then j else j + len₁)] else []) =
                none := fun a ↦ by
              by_cases h1 : q = k₂ ∧ j < len₂
              · have hne_j : (if j < idx then j else j + len₁) ≠ idx + len₁ := by
                  split_ifs with hj
                  · omega
                  · intro heq; exact hne_pair ⟨h1.1, by omega⟩
                simp [h1, strandTailAcc?_eq_none_of_isEmpty, strandTailAcc?_tail, hne_j]
              · simp [h1, strandTailAcc?_eq_none_of_isEmpty]
            have hnone2 : ∀ a, strandTailAcc? U' env' m (idx + len₁) a
                (if q = k₁ ∧ j < len₁ then [.tail m (idx + j)] else []) = none := fun a ↦ by
              by_cases h1 : q = k₁ ∧ j < len₁
              · have hne_j : j ≠ len₁ := by omega
                simp [h1, strandTailAcc?_eq_none_of_isEmpty, strandTailAcc?_tail, hne_j]
              · simp [h1, strandTailAcc?_eq_none_of_isEmpty]
            have h1 := fun a ↦ hnohead a
              (if q = k₂ ∧ j < len₂ then [.tail m (if j < idx then j else j + len₁)] else [])
              (fun e he ↦ by split_ifs at he <;> simp_all)
            have h2 := fun a ↦ hnohead a
              (if q = k₁ ∧ j < len₁ then [.tail m (idx + j)] else [])
              (fun e he ↦ by split_ifs at he <;> simp_all)
            rw [hnone1, h1, hnone2, h2]; exact ih acc hrest hnot'
  · intro i hi hne_idx l acc hl hnot
    set target := if i < idx then k₂ else if i < idx + len₁ then k₁ else k₂
    set tidx := if i < idx then i else if i < idx + len₁ then i - idx else i - len₁
    have hgoal : strandTailAcc? U' env' m i acc
          (l.flatMap (insertHTEndpoints k₁ k₂ m len₁ len₂ idx)) =
        strandTailAcc? U (fixedEnv U) target tidx acc l := by
      induction l generalizing acc with
      | nil => simp [strandTailAcc?_eq_none_of_isEmpty]
      | cons a rest ih =>
          have hrest : ∀ e ∈ rest, e.treeIdx < m := fun e he ↦ hl e (List.mem_cons_of_mem _ he)
          have hnot' : k₁ = k₂ → .tail k₂ idx ∉ rest := fun heq hmem ↦
            hnot heq (List.mem_cons_of_mem _ hmem)
          cases a with
          | head q =>
              have hq : q < m := by simpa using hl (.head q) List.mem_cons_self
              simp only [List.flatMap_cons, insertHTEndpoints]
              by_cases hq2 : q = k₂
              · subst hq2
                simp only [↓reduceIte, List.cons_append, List.nil_append, strandTailAcc?_head,
                  hconj_k2]
                exact ih _ hrest hnot'
              · simp only [hq2, ↓reduceIte, List.cons_append, List.nil_append, strandTailAcc?_head,
                  heval_lt q hq hq2]
                exact ih _ hrest hnot'
          | tail q j =>
              have hq : q < m := by simpa using hl (.tail q j) List.mem_cons_self
              simp only [List.flatMap_cons, insertHTEndpoints, List.append_assoc,
                strandTailAcc?_append, strandTailAcc?_tail, strandTailAcc?_eq_none_of_isEmpty,
                List.isEmpty_nil, hq.ne, false_and, ↓reduceIte]
              by_cases hmatch : q = target ∧ j = tidx
              · rcases hmatch with ⟨rfl, rfl⟩
                by_cases h1 : i < idx
                · have hlt2 : i < len₂ := by omega
                  simp [target, tidx, h1, hlt2, strandTailAcc?_tail,
                    strandBotAcc_tail, strandBotAcc_nil]
                · by_cases h2 : i < idx + len₁
                  · have hnone1 : strandTailAcc? U' env' m i acc
                        (if k₁ = k₂ ∧ i - idx < len₂ then
                          [.tail m (if i - idx < idx then i - idx else i - idx + len₁)] else []) =
                        none := by
                      split_ifs with hc hcmp
                      · simp [strandTailAcc?_eq_none_of_isEmpty, strandTailAcc?_tail]; omega
                      · simp [strandTailAcc?_eq_none_of_isEmpty, strandTailAcc?_tail]; omega
                      · simp [strandTailAcc?_eq_none_of_isEmpty]
                    have hbot1 : strandBotAcc U' env' acc
                        (if k₁ = k₂ ∧ i - idx < len₂ then
                          [.tail m (if i - idx < idx then i - idx else i - idx + len₁)] else []) =
                        acc := by
                      split_ifs <;> simp [strandBotAcc_nil, strandBotAcc_tail]
                    have hsub_lt : i - idx < len₁ := by omega
                    have hadd_eq : idx + (i - idx) = i := by omega
                    simp only [target, tidx, h1, h2, ↓reduceIte, strandBotAcc_tail,
                      strandBotAcc_nil]
                    rw [hnone1, hbot1]
                    simp [hsub_lt, hadd_eq, strandTailAcc?_tail]
                  · have hsub_lt : i - len₁ < len₂ := by omega
                    have hsub_nlt : ¬ i - len₁ < idx := by omega
                    have hsub_add : i - len₁ + len₁ = i := by omega
                    simp [target, tidx, h1, h2, hsub_lt, hsub_nlt, hsub_add,
                      strandTailAcc?_tail, strandBotAcc_tail, strandBotAcc_nil]
              · have hnone1 : ∀ a, strandTailAcc? U' env' m i a
                    (if q = k₂ ∧ j < len₂ then
                      [.tail m (if j < idx then j else j + len₁)] else []) = none := fun a ↦ by
                  by_cases h1 : q = k₂ ∧ j < len₂
                  · have hne_val : (if j < idx then j else j + len₁) ≠ i := by
                      intro heq
                      by_cases hi1 : i < idx <;> by_cases hi2 : i < idx + len₁ <;>
                        by_cases hj : j < idx <;>
                        simp only [hj, ↓reduceIte] at heq <;>
                        simp [target, tidx, hi1, hi2] at hmatch <;> omega
                    simp [h1, strandTailAcc?_eq_none_of_isEmpty, strandTailAcc?_tail, hne_val]
                  · simp [h1, strandTailAcc?_eq_none_of_isEmpty]
                have hnone2 : ∀ a, strandTailAcc? U' env' m i a
                    (if q = k₁ ∧ j < len₁ then [.tail m (idx + j)] else []) = none := fun a ↦ by
                  by_cases h1 : q = k₁ ∧ j < len₁
                  · have hne_val : idx + j ≠ i := by
                      intro heq
                      by_cases hi1 : i < idx <;> by_cases hi2 : i < idx + len₁ <;>
                        simp [target, tidx, hi1, hi2] at hmatch <;> omega
                    simp [h1, strandTailAcc?_eq_none_of_isEmpty, strandTailAcc?_tail, hne_val]
                  · simp [h1, strandTailAcc?_eq_none_of_isEmpty]
                have h1 := fun a ↦ hnohead a
                  (if q = k₂ ∧ j < len₂ then
                    [.tail m (if j < idx then j else j + len₁)] else [])
                  (fun e he ↦ by split_ifs at he <;> simp_all)
                have h2 := fun a ↦ hnohead a
                  (if q = k₁ ∧ j < len₁ then [.tail m (idx + j)] else [])
                  (fun e he ↦ by split_ifs at he <;> simp_all)
                simp only [strandBotAcc_tail, strandBotAcc_nil]
                rw [hnone1, h1, hnone2, h2]
                simp only [hmatch, ↓reduceIte]
                exact ih acc hrest hnot'
    rw [hgoal]
    by_cases h1 : i < idx <;> by_cases h2 : i < idx + len₁ <;>
      simp [target, tidx, h1, h2]

lemma unionStep_fixed_some {n : ℕ} (U : WTreeUnion n) (k idx : ℕ)
    (hk : k < U.trees.length) (hidx : idx < U.trees[k].tails.length)
    (val : ReducedFreeGroup n)
    (hsome : strandTailAcc? U (fixedEnv U) k idx (of (U.trees[k].tails[idx]))
      (U.strands (U.trees[k].tails[idx])) = some val) :
    fixedEnv U k idx = val := by
  have hfix : fixedEnv U k idx = unionStep U (fixedEnv U) k idx :=
    (congrFun (congrFun (unionStep_fixedEnv U) k) idx).symm
  have htail : U.trees[k].tailAt idx = U.trees[k].tails[idx] := by
    simp [ImmersedWTree.tailAt_eq, List.getElem?_eq_getElem hidx]
  rw [hfix, unionStep_def, List.getElem?_eq_getElem hk]
  dsimp only
  simp only [hidx, ↓reduceIte, htail, hsome, Option.getD_some]

/-- Exchanging an adjacent head `.head k₁` and tail `.tail k₂ idx` on strand `s` preserves
`homotopySurgery` in `HomotopyWeldedBraidGroup n` (Lemma 1.9). -/
theorem homotopySurgery_headTailExchange {n : ℕ} {U : WTreeUnion n} (hU : U.Valid)
    {k₁ k₂ idx : ℕ} {s : Fin n} {pre post : List WTreeEndpoint}
    (hstr : U.strands s = pre ++ .head k₁ :: .tail k₂ idx :: post) :
    (U.headTailExchange k₁ k₂ idx s pre post).homotopySurgery = U.homotopySurgery := by
  have hUv := (valid_iff).mp hU
  have hk1 : k₁ < U.trees.length := hUv.2.2 s (.head k₁) (by simp [hstr])
  rcases hUv.2.2 s (.tail k₂ idx) (by simp [hstr]) with ⟨hk2, hidx⟩
  set U' := U.headTailExchange k₁ k₂ idx s pre post
  set m := U.trees.length
  set T₁ := U.trees[k₁]
  set T₂ := U.trees[k₂]
  have hT1 : U.trees[k₁]?.getD ⟨s, .left, .leaf s .left 0⟩ = T₁ := by
    simp [List.getElem?_eq_getElem hk1, T₁]
  have hT2 : U.trees[k₂]?.getD ⟨s, .left, .leaf s .left 0⟩ = T₂ := by
    simp [List.getElem?_eq_getElem hk2, T₂]
  have hs_tail : T₂.tails[idx] = s := by
    have hcnt := hUv.2.1 k₂ hk2 idx hidx s
    have hpos : 0 < (U.strands s).count (.tail k₂ idx) := List.count_pos_iff.mpr (by simp [hstr])
    by_contra hne
    have hne' : s ≠ U.trees[k₂].tails[idx] := fun h ↦ hne (by simpa [T₂] using h.symm)
    rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hne' h)] at hcnt; omega
  have hnot_tail_pre : .tail k₂ idx ∉ pre := by
    intro hmem
    have hcnt := hUv.2.1 k₂ hk2 idx hidx s
    have h2 : 2 ≤ (U.strands s).count (.tail k₂ idx) := by
      rw [hstr, List.count_append, List.count_cons, List.count_cons_self]
      have hp := List.count_pos_iff.mpr hmem
      omega
    split_ifs at hcnt <;> omega
  have hnot_tail_post : .tail k₂ idx ∉ post := by
    intro hmem
    have hcnt := hUv.2.1 k₂ hk2 idx hidx s
    have h2 : 2 ≤ (U.strands s).count (.tail k₂ idx) := by
      rw [hstr, List.count_append, List.count_cons_of_ne (by simp), List.count_cons_self]
      have hp := List.count_pos_iff.mpr hmem
      omega
    split_ifs at hcnt <;> omega
  set acc_pre := strandBotAcc U (fixedEnv U) (of s) pre
  set c₁ := evalTreeAt U (fixedEnv U) k₁
  have hacc_pre_cl : acc_pre ∈ conjClosure s :=
    strandBotAcc_mem_conjClosure U (fixedEnv U) s pre (of s) (of_mem_conjClosure s)
  have hfixed_k2_idx : fixedEnv U k₂ idx = c₁⁻¹ * acc_pre * c₁ := by
    have hacc : strandTailAcc? U (fixedEnv U) k₂ idx (of s) (U.strands s) =
        some (c₁⁻¹ * acc_pre * c₁) := by
      rw [hstr, strandTailAcc?_append,
        strandTailAcc?_eq_none_of_not_mem U (fixedEnv U) k₂ idx pre (of s) hnot_tail_pre]
      simp [strandTailAcc?_head, strandTailAcc?_tail, acc_pre, c₁]
    have hs_tail' : U.trees[k₂].tails[idx] = s := hs_tail
    simpa [hs_tail'] using unionStep_fixed_some U k₂ idx hk2 hidx (c₁⁻¹ * acc_pre * c₁)
      (by simpa [hs_tail'] using hacc)
  let env' : ℕ → ℕ → ReducedFreeGroup n := fun r j ↦
    if r = m then
      if j < idx then fixedEnv U k₂ j
      else if j < idx + T₁.tails.length then fixedEnv U k₁ (j - idx)
      else if j = idx + T₁.tails.length then acc_pre
      else fixedEnv U k₂ (j - T₁.tails.length)
    else if r = k₂ ∧ j = idx then acc_pre
    else fixedEnv U r j
  have heval_lt : ∀ r < m, r ≠ k₂ → evalTreeAt U' env' r = evalTreeAt U (fixedEnv U) r := by
    intro r hr hne
    have hget' : U'.trees[r]? = some U.trees[r] := by
      simp [U', headTailExchange_trees, List.getElem?_append_left hr, List.getElem?_eq_getElem hr]
    have hget0 : U.trees[r]? = some U.trees[r] := List.getElem?_eq_getElem hr
    simp only [evalTreeAt_def, hget', hget0]
    apply evalTree_congr
    intro j _
    simp [env', hr.ne, hne]
  have heval_k2m : evalTreeAt U' env' k₂ * evalTreeAt U' env' m = evalTreeAt U (fixedEnv U) k₂ := by
    have hget_k2' : U'.trees[k₂]? = some T₂ := by
      simp [U', headTailExchange_trees, List.getElem?_append_left hk2, List.getElem?_eq_getElem hk2,
        T₂]
    have hget_k2 : U.trees[k₂]? = some T₂ := List.getElem?_eq_getElem hk2
    have hget_m' : U'.trees[m]? = some (ImmersedWTree.graftTreeAt idx T₁ T₂) := by
      simp only [U', headTailExchange_trees]
      rw [show m = U.trees.length from rfl, List.getElem?_append_right (le_refl _),
        Nat.sub_self, List.getElem?_cons_zero]
      simp [hT1, hT2]
    have hnorm_k1 : evalTreeAt U (fixedEnv U) k₁ = evalTree T₁ (fixedEnv U k₁) := by
      simp [evalTreeAt_def, List.getElem?_eq_getElem hk1, T₁]
    have hgraft := evalTree_graftTreeAt T₁ T₂ idx hidx (fixedEnv U k₁) (env' k₂) (fixedEnv U k₂)
      (fun j hj ↦ fixedEnv_mem_conjClosure U k₁ j hk1 hj)
      (fun j _ hji ↦ by simp [env', hk2.ne, hji])
      (fun j hj ↦ by
        by_cases hji : j = idx
        · subst hji; simpa [env', hk2.ne, hs_tail] using hacc_pre_cl
        · simpa [env', hk2.ne, hji] using fixedEnv_mem_conjClosure U k₂ j hk2 hj)
      (by simp [env', hk2.ne, hfixed_k2_idx, hnorm_k1, c₁])
    have hm_eq : evalBranch (env' m) 0 ((ImmersedWTree.graftTreeAt idx T₁ T₂).toWTree.body) =
        evalBranch (fun j ↦
          if j < idx then env' k₂ j
          else if j < idx + T₁.tails.length then fixedEnv U k₁ (j - idx)
          else env' k₂ (j - T₁.tails.length)) 0
          ((ImmersedWTree.graftTreeAt idx T₁ T₂).toWTree.body) := by
      apply evalBranch_congr
      intro j _ _
      simp only [env', hk2.ne, ↓reduceIte]
      by_cases h1 : j < idx
      · have hne_j : j ≠ idx := by omega
        simp [h1, hne_j]
      · by_cases h2 : j < idx + T₁.tails.length
        · simp [h1, h2]
        · by_cases h3 : j = idx + T₁.tails.length
          · subst h3; simp [h1]
          · have hne_j : j - T₁.tails.length ≠ idx := by omega
            simp [h1, h2, h3, hne_j]
    have heval_m_eq : evalTree (ImmersedWTree.graftTreeAt idx T₁ T₂) (env' m) =
        (evalTree T₂ (env' k₂))⁻¹ * evalTree T₂ (fixedEnv U k₂) := by
      rw [← hgraft, evalTree_def, evalTree_def, hm_eq]
    simp only [evalTreeAt_def, hget_k2', hget_k2, hget_m']
    rw [heval_m_eq]
    group
  have hbound : ∀ t (e : WTreeEndpoint), e ∈ U.strands t → e.treeIdx < m := fun t e he ↦ by
    have h := hUv.2.2 t e he
    cases e with
    | head r => simpa using h
    | tail r j => simpa using h.1
  have hbound_pre : ∀ e ∈ pre, e.treeIdx < m := fun e he ↦
    hbound s e (by simp [hstr, he])
  have hbound_post : ∀ e ∈ post, e.treeIdx < m := fun e he ↦
    hbound s e (by simp [hstr, he])
  have hlen1_pos : 0 < T₁.tails.length := by
    rw [ImmersedWTree.tails_eq_toWTree, WTree.tails_def, WTreeBranch.length_tails]
    exact Nat.succ_pos _
  rcases ht_flat_core U U' env' k₁ k₂ m T₁.tails.length T₂.tails.length idx hidx hlen1_pos
      heval_lt heval_k2m with
    ⟨hbot_flat, htail_flat_lt, htail_flat_m_idx, htail_flat_m⟩
  set mid : List WTreeEndpoint :=
    [.tail k₂ idx, .tail m (idx + T₁.tails.length)] ++
      (if k₁ = k₂ then [.tail m (idx + idx)] else []) ++ [.head k₁] ++
      (if k₁ = k₂ then [.head m] else [])
  have hU'_s : U'.strands s =
      pre.flatMap (insertHTEndpoints k₁ k₂ m T₁.tails.length T₂.tails.length idx) ++ mid ++
      post.flatMap (insertHTEndpoints k₁ k₂ m T₁.tails.length T₂.tails.length idx) := by
    simp [U', headTailExchange_strands, hT1, hT2, m, mid]
  have hU'_ne : ∀ t, t ≠ s → U'.strands t =
      (U.strands t).flatMap (insertHTEndpoints k₁ k₂ m T₁.tails.length T₂.tails.length idx) :=
    fun t hts ↦ by simp [U', headTailExchange_strands, hT1, hT2, m, hts]
  have hmid_bot : ∀ acc, strandBotAcc U' env' acc mid = c₁⁻¹ * acc * c₁ := by
    intro acc
    by_cases heq : k₁ = k₂
    · subst heq
      simp only [mid, ↓reduceIte, strandBotAcc_append, strandBotAcc_tail, strandBotAcc_head,
        strandBotAcc_nil]
      calc (evalTreeAt U' env' m)⁻¹ *
            ((evalTreeAt U' env' k₁)⁻¹ * acc * evalTreeAt U' env' k₁) * evalTreeAt U' env' m
          = (evalTreeAt U' env' k₁ * evalTreeAt U' env' m)⁻¹ * acc *
              (evalTreeAt U' env' k₁ * evalTreeAt U' env' m) := by group
        _ = (evalTreeAt U (fixedEnv U) k₁)⁻¹ * acc * evalTreeAt U (fixedEnv U) k₁ := by
              rw [heval_k2m]
        _ = c₁⁻¹ * acc * c₁ := rfl
    · simp only [mid, heq, ↓reduceIte, strandBotAcc_append, strandBotAcc_tail, strandBotAcc_head,
        strandBotAcc_nil, heval_lt k₁ hk1 heq, c₁]
  have hmid_tail_lt : ∀ r i acc (hr : r < m) (hne : ¬ (r = k₂ ∧ i = idx)),
      strandTailAcc? U' env' r i acc mid = none := by
    intro r i acc hr hne
    have hne' : ¬ (k₂ = r ∧ idx = i) := fun ⟨h1, h2⟩ ↦ hne ⟨h1.symm, h2.symm⟩
    by_cases heq : k₁ = k₂ <;>
      simp [mid, heq, strandTailAcc?_tail, strandTailAcc?_head,
        strandTailAcc?_eq_none_of_isEmpty, hne', hr.ne.symm]
  have hbot_s : ∀ acc, strandBotAcc U' env' acc (U'.strands s) =
      strandBotAcc U (fixedEnv U) acc (U.strands s) := fun acc ↦ by
    rw [hU'_s, hstr]
    simp only [strandBotAcc_append, hbot_flat pre acc hbound_pre, hmid_bot, strandBotAcc_head,
      strandBotAcc_tail, hbot_flat post _ hbound_post, c₁]
  have htail_s_lt : ∀ r i acc (hr : r < m),
      strandTailAcc? U' env' r i acc (U'.strands s) =
        if r = k₂ ∧ i = idx then some (strandBotAcc U (fixedEnv U) acc pre)
        else strandTailAcc? U (fixedEnv U) r i acc (U.strands s) := by
    intro r i acc hr
    rw [hU'_s, hstr]
    by_cases hmatch : r = k₂ ∧ i = idx
    · rw [hmatch.1, hmatch.2]
      have hr_k2 : k₂ < m := hk2
      simp only [strandTailAcc?_append, strandBotAcc_append,
        htail_flat_lt k₂ idx hr_k2 pre acc hbound_pre, hbot_flat pre acc hbound_pre,
        strandTailAcc?_eq_none_of_not_mem U (fixedEnv U) k₂ idx pre acc hnot_tail_pre]
      simp [mid, strandTailAcc?_tail]
    · simp only [hmatch, strandTailAcc?_append, strandBotAcc_append,
        htail_flat_lt r i hr pre acc hbound_pre, hbot_flat pre acc hbound_pre]
      cases strandTailAcc? U (fixedEnv U) r i acc pre with
      | some _ => rfl
      | none =>
          have hne' : ¬ (k₂ = r ∧ idx = i) := fun ⟨h1, h2⟩ ↦ hmatch ⟨h1.symm, h2.symm⟩
          rw [hmid_tail_lt r i _ hr hmatch, hmid_bot]
          simp only [strandTailAcc?_head, strandTailAcc?_tail, hne', ↓reduceIte]
          exact htail_flat_lt r i hr post _ hbound_post
  have htail_s_m_idx : strandTailAcc? U' env' m (idx + T₁.tails.length) (of s) (U'.strands s) =
      some acc_pre := by
    rw [hU'_s]
    simp only [strandTailAcc?_append,
      htail_flat_m_idx pre (of s) hbound_pre hnot_tail_pre,
      hbot_flat pre (of s) hbound_pre]
    simp [mid, acc_pre, strandTailAcc?_tail]
  have htail_s_m : ∀ i (hi : i < T₂.tails.length + T₁.tails.length)
      (hne_idx : i ≠ idx + T₁.tails.length),
      strandTailAcc? U' env' m i (of s) (U'.strands s) =
        if k₁ = k₂ ∧ i = idx + idx then some acc_pre
        else if i < idx then strandTailAcc? U (fixedEnv U) k₂ i (of s) (U.strands s)
        else if i < idx + T₁.tails.length then
          strandTailAcc? U (fixedEnv U) k₁ (i - idx) (of s) (U.strands s)
        else strandTailAcc? U (fixedEnv U) k₂ (i - T₁.tails.length) (of s) (U.strands s) := by
    intro i hi hne_idx
    have hnot_pre : k₁ = k₂ → .tail k₂ idx ∉ pre := fun _ ↦ hnot_tail_pre
    have hnot_post : k₁ = k₂ → .tail k₂ idx ∉ post := fun _ ↦ hnot_tail_post
    rw [hU'_s]
    by_cases hself : k₁ = k₂ ∧ i = idx + idx
    · rcases hself with ⟨heq, rfl⟩
      have hlen12 : T₁.tails.length = T₂.tails.length := by simp [T₁, T₂, heq]
      have hi1 : ¬ idx + idx < idx := by omega
      have hi2 : idx + idx < idx + T₁.tails.length := by omega
      rw [strandTailAcc?_append, strandTailAcc?_append,
        htail_flat_m (idx + idx) hi hne_idx pre (of s) hbound_pre hnot_pre,
        hbot_flat pre (of s) hbound_pre]
      simp only [heq, hi1, hi2, ↓reduceIte, Nat.add_sub_cancel,
        strandTailAcc?_eq_none_of_not_mem U (fixedEnv U) k₂ idx pre (of s) hnot_tail_pre]
      simp [mid, heq, acc_pre, strandTailAcc?_tail, hk2.ne]
    · simp only [hself, ↓reduceIte, strandTailAcc?_append, strandBotAcc_append,
        htail_flat_m i hi hne_idx pre (of s) hbound_pre hnot_pre,
        hbot_flat pre (of s) hbound_pre]
      have hmid_none : ∀ a, strandTailAcc? U' env' m i a mid = none := fun a ↦ by
        by_cases heq : k₁ = k₂
        · have hne2 : idx + idx ≠ i := fun h ↦ hself ⟨heq, h.symm⟩
          simp [mid, heq, strandTailAcc?_tail, strandTailAcc?_head,
            strandTailAcc?_eq_none_of_isEmpty, hk2.ne, hne_idx.symm, hne2]
        · simp [mid, heq, strandTailAcc?_tail, strandTailAcc?_head,
            strandTailAcc?_eq_none_of_isEmpty, hk2.ne, hne_idx.symm]
      by_cases h1 : i < idx
      · have hne_i : idx ≠ i := by omega
        simp only [h1, ↓reduceIte]
        rw [hmid_none, hmid_bot, hstr, strandTailAcc?_append]
        cases strandTailAcc? U (fixedEnv U) k₂ i (of s) pre with
        | some _ => rfl
        | none =>
            simp only [strandTailAcc?_head, strandTailAcc?_tail, hne_i, and_false, ↓reduceIte, c₁]
            simpa [h1] using htail_flat_m i hi hne_idx post _ hbound_post hnot_post
      · by_cases h2 : i < idx + T₁.tails.length
        · have hne_pair : ¬ (k₂ = k₁ ∧ idx = i - idx) := fun ⟨hA, hB⟩ ↦
            hself ⟨hA.symm, by omega⟩
          simp only [h1, h2, ↓reduceIte]
          rw [hmid_none, hmid_bot, hstr, strandTailAcc?_append]
          cases strandTailAcc? U (fixedEnv U) k₁ (i - idx) (of s) pre with
          | some _ => rfl
          | none =>
              simp only [strandTailAcc?_head, strandTailAcc?_tail, hne_pair, ↓reduceIte, c₁]
              simpa [h1, h2] using htail_flat_m i hi hne_idx post _ hbound_post hnot_post
        · have hne_sub : idx ≠ i - T₁.tails.length := fun hB ↦ hne_idx (by omega)
          simp only [h1, h2, ↓reduceIte]
          rw [hmid_none, hmid_bot, hstr, strandTailAcc?_append]
          cases strandTailAcc? U (fixedEnv U) k₂ (i - T₁.tails.length) (of s) pre with
          | some _ => rfl
          | none =>
              simp only [strandTailAcc?_head, strandTailAcc?_tail, hne_sub, and_false, ↓reduceIte,
                c₁]
              simpa [h1, h2] using htail_flat_m i hi hne_idx post _ hbound_post hnot_post
  have hstep : unionStep U' env' = env' := by
    funext r i
    by_cases hrm : r = m
    · subst hrm
      set Tnew := ImmersedWTree.graftTreeAt idx T₁ T₂
      have hget : U'.trees[m]? = some Tnew := by
        simp only [U', headTailExchange_trees, Tnew]
        rw [show m = U.trees.length from rfl, List.getElem?_append_right (le_refl _),
          Nat.sub_self, List.getElem?_cons_zero]
        simp [hT1, hT2]
      simp only [unionStep_def, hget]
      split_ifs with hi
      · have hi' : i < T₂.tails.length + T₁.tails.length := by
          simpa [Tnew, length_tails_graftTreeAt T₁ T₂ hidx] using hi
        by_cases h1 : i < idx
        · have htail_eq : Tnew.tailAt i = T₂.tailAt i := by
            have hlt : i < (T₂.tails.take idx).length := by simp [List.length_take]; omega
            simp only [ImmersedWTree.tailAt_eq, Tnew, tails_graftTreeAt T₁ T₂ hidx]
            rw [List.getElem?_append_left (by simp [List.length_append]; omega),
              List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt,
              List.getElem?_eq_getElem (by omega : i < T₂.tails.length), List.getElem_take,
              Option.getD_some, Option.getD_some]
          rw [htail_eq]
          set t := T₂.tailAt i
          have hst_eq : strandTailAcc? U' env' m i (of t) (U'.strands t) =
              strandTailAcc? U (fixedEnv U) k₂ i (of t) (U.strands t) := by
            by_cases hts : t = s
            · subst hts
              have hne_idx : i ≠ idx + T₁.tails.length := by omega
              have hns : ¬ (k₁ = k₂ ∧ i = idx + idx) := by omega
              rw [htail_s_m i hi' hne_idx]; simp [hns, h1]
            · rw [hU'_ne t hts]
              have hne_idx : i ≠ idx + T₁.tails.length := by omega
              have hnot_t : k₁ = k₂ → .tail k₂ idx ∉ U.strands t := fun _ hmem ↦ by
                have hne_st : t ≠ T₂.tails[idx] := by rw [hs_tail]; exact hts
                have hcnt : (U.strands t).count (.tail k₂ idx) = 0 := by
                  simpa [T₂, hne_st] using hUv.2.1 k₂ hk2 idx hidx t
                have hp := List.count_pos_iff.mpr hmem
                omega
              rw [htail_flat_m i hi' hne_idx (U.strands t) (of t) (hbound t) hnot_t]; simp [h1]
          have hrhs : env' m i =
              (strandTailAcc? U (fixedEnv U) k₂ i (of t) (U.strands t)).getD (of t) := by
            simp only [env', ↓reduceIte, h1]
            have hfix : fixedEnv U k₂ i = unionStep U (fixedEnv U) k₂ i :=
              (congrFun (congrFun (unionStep_fixedEnv U) k₂) i).symm
            rw [hfix, unionStep_def, List.getElem?_eq_getElem hk2]
            change (if i < T₂.tails.length then _ else 1) = _
            simp only [(by omega : i < T₂.tails.length), ↓reduceIte]; rfl
          rw [hst_eq, ← hrhs]
        · by_cases h2 : i < idx + T₁.tails.length
          · have htail_eq : Tnew.tailAt i = T₁.tailAt (i - idx) := by
              have htake : (T₂.tails.take idx).length = idx := List.length_take_of_le hidx.le
              simp only [ImmersedWTree.tailAt_eq, Tnew, tails_graftTreeAt T₁ T₂ hidx]
              rw [List.getElem?_append_left (by simp [List.length_append, htake]; omega),
                List.getElem?_append_right (by rw [htake]; omega), htake]
              simp only [List.getElem?_eq_getElem (by omega : i - idx < T₁.tails.length),
                Option.getD_some]
            rw [htail_eq]
            set t := T₁.tailAt (i - idx)
            by_cases hself : k₁ = k₂ ∧ i = idx + idx
            · have hi_self : i = idx + idx := hself.2
              subst hi_self
              have ht_s : t = s := by
                have heq := hself.1
                have hi_eq : idx + idx - idx = idx := Nat.add_sub_cancel idx idx
                have hidx1 : idx < T₁.tails.length := by simpa [T₁, T₂, heq] using hidx
                rw [show t = T₁.tailAt (idx + idx - idx) from rfl, hi_eq,
                  ImmersedWTree.tailAt_eq, List.getElem?_eq_getElem hidx1, Option.getD_some]
                simp only [T₁, heq]
                exact hs_tail
              rw [ht_s]
              have hne_idx : idx + idx ≠ idx + T₁.tails.length := by omega
              have hst := htail_s_m (idx + idx) hi' hne_idx
              simp only [hself, true_and, ↓reduceIte] at hst
              rw [hst, Option.getD_some]
              simp only [env', ↓reduceIte, h1, h2]
              have hsub_eq : idx + idx - idx = idx := Nat.add_sub_cancel idx idx
              rw [hsub_eq, hself.1, hfixed_k2_idx]
              have hc1_cl : c₁ ∈ conjClosure s := by
                have hmem : s ∈ T₁.tails := by
                  simp only [T₁, hself.1]; rw [← hs_tail]; exact List.getElem_mem hidx
                simpa [c₁, evalTreeAt_def, List.getElem?_eq_getElem hk1, T₁] using
                  evalTree_mem_conjClosure T₁ (fixedEnv U k₁)
                    (fun j hj ↦ fixedEnv_mem_conjClosure U k₁ j hk1 hj) s hmem
              have hcomm : c₁ * acc_pre = acc_pre * c₁ :=
                commute_of_mem_conjClosure s hc1_cl hacc_pre_cl
              calc acc_pre = c₁⁻¹ * (c₁ * acc_pre) := by group
                _ = c₁⁻¹ * acc_pre * c₁ := by rw [hcomm]; group
            · have hne_idx : i ≠ idx + T₁.tails.length := by omega
              have hst_eq : strandTailAcc? U' env' m i (of t) (U'.strands t) =
                  strandTailAcc? U (fixedEnv U) k₁ (i - idx) (of t) (U.strands t) := by
                by_cases hts : t = s
                · subst hts
                  rw [htail_s_m i hi' hne_idx]; simp [hself, h1, h2]
                · rw [hU'_ne t hts]
                  have hnot_t : k₁ = k₂ → .tail k₂ idx ∉ U.strands t := fun _ hmem ↦ by
                    have hne_st : t ≠ T₂.tails[idx] := by rw [hs_tail]; exact hts
                    have hcnt : (U.strands t).count (.tail k₂ idx) = 0 := by
                      simpa [T₂, hne_st] using hUv.2.1 k₂ hk2 idx hidx t
                    have hp := List.count_pos_iff.mpr hmem
                    omega
                  rw [htail_flat_m i hi' hne_idx (U.strands t) (of t) (hbound t) hnot_t]
                  simp [h1, h2]
              have hrhs : env' m i =
                  (strandTailAcc? U (fixedEnv U) k₁ (i - idx) (of t)
                    (U.strands t)).getD (of t) := by
                simp only [env', ↓reduceIte, h1, h2]
                have hfix : fixedEnv U k₁ (i - idx) = unionStep U (fixedEnv U) k₁ (i - idx) :=
                  (congrFun (congrFun (unionStep_fixedEnv U) k₁) (i - idx)).symm
                rw [hfix, unionStep_def, List.getElem?_eq_getElem hk1]
                change (if i - idx < T₁.tails.length then _ else 1) = _
                simp only [(by omega : i - idx < T₁.tails.length), ↓reduceIte]; rfl
              rw [hst_eq, ← hrhs]
          · by_cases h3 : i = idx + T₁.tails.length
            · subst h3
              have htail_eq : Tnew.tailAt (idx + T₁.tails.length) = s := by
                have htake : (T₂.tails.take idx).length = idx := List.length_take_of_le hidx.le
                simp only [ImmersedWTree.tailAt_eq, Tnew, tails_graftTreeAt T₁ T₂ hidx]
                rw [List.getElem?_append_right (by simp [List.length_append, htake])]
                simp only [List.length_append, htake]
                rw [List.getElem?_drop, Nat.sub_self, Nat.add_zero,
                  List.getElem?_eq_getElem hidx, hs_tail]
                rfl
              rw [htail_eq, htail_s_m_idx, Option.getD_some]
              simp [env', h1]
            · have htail_eq : Tnew.tailAt i = T₂.tailAt (i - T₁.tails.length) := by
                have htake : (T₂.tails.take idx).length = idx := List.length_take_of_le hidx.le
                simp only [ImmersedWTree.tailAt_eq, Tnew, tails_graftTreeAt T₁ T₂ hidx]
                rw [List.getElem?_append_right (by simp [List.length_append, htake]; omega),
                  List.getElem?_drop]
                simp only [List.length_append, htake]
                have hsub : idx + (i - (idx + T₁.tails.length)) = i - T₁.tails.length := by omega
                rw [hsub]
                have hlt_len2 : i - T₁.tails.length < T₂.tails.length := by omega
                simp only [List.getElem?_eq_getElem hlt_len2, Option.getD_some]
              rw [htail_eq]
              set t := T₂.tailAt (i - T₁.tails.length)
              have hst_eq : strandTailAcc? U' env' m i (of t) (U'.strands t) =
                  strandTailAcc? U (fixedEnv U) k₂ (i - T₁.tails.length) (of t) (U.strands t) := by
                by_cases hts : t = s
                · subst hts
                  have hns : ¬ (k₁ = k₂ ∧ i = idx + idx) := fun ⟨heq, hi_eq⟩ ↦ by
                    have hlen12 : T₁.tails.length = T₂.tails.length := by simp [T₁, T₂, heq]
                    omega
                  rw [htail_s_m i hi' h3]; simp [hns, h1, h2]
                · rw [hU'_ne t hts]
                  have hnot_t : k₁ = k₂ → .tail k₂ idx ∉ U.strands t := fun _ hmem ↦ by
                    have hne_st : t ≠ T₂.tails[idx] := by rw [hs_tail]; exact hts
                    have hcnt : (U.strands t).count (.tail k₂ idx) = 0 := by
                      simpa [T₂, hne_st] using hUv.2.1 k₂ hk2 idx hidx t
                    have hp := List.count_pos_iff.mpr hmem
                    omega
                  rw [htail_flat_m i hi' h3 (U.strands t) (of t) (hbound t) hnot_t]; simp [h1, h2]
              have hrhs : env' m i =
                  (strandTailAcc? U (fixedEnv U) k₂ (i - T₁.tails.length) (of t)
                    (U.strands t)).getD (of t) := by
                simp only [env', ↓reduceIte, h1, h2, h3]
                have hfix : fixedEnv U k₂ (i - T₁.tails.length) =
                    unionStep U (fixedEnv U) k₂ (i - T₁.tails.length) :=
                  (congrFun (congrFun (unionStep_fixedEnv U) k₂) (i - T₁.tails.length)).symm
                rw [hfix, unionStep_def, List.getElem?_eq_getElem hk2]
                change (if i - T₁.tails.length < T₂.tails.length then _ else 1) = _
                simp only [(by omega : i - T₁.tails.length < T₂.tails.length), ↓reduceIte, T₂]
                rfl
              rw [hst_eq, ← hrhs]
      · have hi' : ¬ i < T₂.tails.length + T₁.tails.length := by
          simpa [Tnew, length_tails_graftTreeAt T₁ T₂ hidx] using hi
        have h1 : ¬ i < idx := by omega
        have h2 : ¬ i < idx + T₁.tails.length := by omega
        have h3 : i ≠ idx + T₁.tails.length := by omega
        change 1 = env' m i
        simp only [env', ↓reduceIte, h1, h2, h3]
        have hfix : fixedEnv U k₂ (i - T₁.tails.length) =
            unionStep U (fixedEnv U) k₂ (i - T₁.tails.length) :=
          (congrFun (congrFun (unionStep_fixedEnv U) k₂) (i - T₁.tails.length)).symm
        rw [hfix, unionStep_def, List.getElem?_eq_getElem hk2]
        change _ = if i - T₁.tails.length < T₂.tails.length then _ else 1
        split_ifs
        · omega
        · rfl
    · by_cases hrlt : r < m
      · have hget : U'.trees[r]? = U.trees[r]? := by
          simp [U', headTailExchange_trees, List.getElem?_append_left hrlt]
        have hstep_r : unionStep U (fixedEnv U) r i = fixedEnv U r i := by
          rw [unionStep_fixedEnv]
        by_cases hmatch : r = k₂ ∧ i = idx
        · rw [hmatch.1, hmatch.2]
          have htail_eq : T₂.tailAt idx = s := by
            simp [ImmersedWTree.tailAt_eq, List.getElem?_eq_getElem hidx, hs_tail]
          have hget_k2' : U'.trees[k₂]? = some T₂ := by
            simp [U', headTailExchange_trees, List.getElem?_append_left hk2,
              List.getElem?_eq_getElem hk2, T₂]
          rw [unionStep_def, hget_k2']
          dsimp only
          simp only [hidx, ↓reduceIte, htail_eq, htail_s_lt k₂ idx (of s) hk2,
            env', hk2.ne, acc_pre, and_self, Option.getD_some]
        · conv_rhs => simp only [env', hrm, hmatch, ↓reduceIte]; rw [← hstep_r]
          simp only [unionStep_def, hget]
          cases hTr : U.trees[r]? with
          | none => rfl
          | some Tr =>
              dsimp only
              split_ifs with hi
              · set t := Tr.tailAt i
                by_cases hts : t = s
                · subst hts
                  rw [htail_s_lt r i (of t) hrlt,
                    ite_eq_right_iff.mpr fun h ↦ False.elim (hmatch h)]
                · rw [hU'_ne t hts, htail_flat_lt r i hrlt (U.strands t) (of t) (hbound t)]
              · rfl
      · have hgt : m < r := by omega
        have hrk2 : r ≠ k₂ := by omega
        have hget : U'.trees[r]? = none := List.getElem?_eq_none (by
          simp only [U', headTailExchange_trees, List.length_append, List.length_singleton]; omega)
        have hget0 : U.trees[r]? = none := List.getElem?_eq_none (by omega : U.trees.length ≤ r)
        have hstep_r : unionStep U (fixedEnv U) r i = fixedEnv U r i := by
          rw [unionStep_fixedEnv]
        conv_rhs => simp only [env', hrm, hrk2, false_and, ↓reduceIte]; rw [← hstep_r]
        simp [unionStep_def, hget, hget0]
  have hfixed : fixedEnv U' = env' := (eq_fixedEnv_of_unionStep_eq hstep).symm
  apply homotopySurgery_eq_of_strandBotAcc_eq
  intro t
  rw [hfixed]
  by_cases hts : t = s
  · subst hts; exact hbot_s (of t)
  · rw [hU'_ne t hts]; exact hbot_flat (U.strands t) (of t) (hbound t)

end WTreeUnion

end HeadTailExchangeSection

end HomotopyWeldedBraidGroup

end Papers.arxiv_2405_04422
