module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Palash Dey, Ashlesha Hota, Sudeshna Kolay,
   Sipra Singh, "Knapsack with Vertex Cover, Set Cover, and Hitting Set", arXiv:2406.01057,
   https://arxiv.org/abs/2406.01057, DOI: https://doi.org/10.1016/j.tcs.2026.116321. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_01057.ParameterizedDP
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Amortized Parameterized DP for Budgeted Vertex Cover Knapsack on Trees

Formalization of Corollary `\label{tree-pseudo-poly}` (Section 5, lines 1217–1221) of Dey, Hota,
Kolay, and Singh, *Knapsack with Vertex Cover, Set Cover, and Hitting Set* (`arXiv:2406.01057`).

By tracking forgotten-vertex cardinality `j ≤ |T.subtreeVerts \ T.bag|` and proving the
disjoint-pair amortization `joinCardPairs T ≤ |T.subtreeVerts \ T.bag|^2 ≤ n^2` across all join
nodes of any `LocalValid` nice tree, we decide `\vcknapsackbudget` on finite trees in
`O((|V| + 1)^2 · (min{s, α(V)} + 1)^2)` operations.

## Main definitions

* `joinPairSet`, `joinCardPairs`: cross-branch forgotten-vertex pair counting at join nodes.
* `vckBudgetWeightTable`, `vckBudgetValueTable`, `vckBudgetTreeDPSolve`, `vckBudgetDPOps`:
  cardinality-tracking dual DP for `\vcknapsackbudget`.

## Main results

* `joinCardPairs_le_sq`: pairwise disjointness of join pairs yielding `joinCardPairs T ≤ n^2`.
* `vckBudgetTreeDPSolve_eq_true_iff`, `vckBudgetDPOps_le`, `vckBudget_tree_algorithm`:
  Corollary `\label{tree-pseudo-poly}`.
-/

public section

namespace Papers.arxiv_2406_01057

open SimpleGraph SimpleGraph.NiceTree

/-! ### Section 4: Corollary `\label{tree-pseudo-poly}` (`\vcknapsackbudget` on Trees) -/

section VCKBudgetTreeDP

variable {V : Type*} [DecidableEq V]

/-- Set of cross-branch forgotten-vertex pairs across all join nodes of `T`. -/
@[expose] def joinPairSet : NiceTree V → Finset (V × V)
  | .leaf => ∅
  | .introduce _ child => joinPairSet child
  | .forget _ child => joinPairSet child
  | .join left right =>
    joinPairSet left ∪ joinPairSet right ∪
      ((left.subtreeVerts \ left.bag) ×ˢ (right.subtreeVerts \ right.bag))

/-- Sum of `|L \ B| * |R \ B|` across all join nodes of `T`. -/
@[expose] def joinCardPairs : NiceTree V → ℕ
  | .leaf => 0
  | .introduce _ child => joinCardPairs child
  | .forget _ child => joinCardPairs child
  | .join left right =>
    joinCardPairs left + joinCardPairs right +
      (left.subtreeVerts \ left.bag).card * (right.subtreeVerts \ right.bag).card

/-- Every cross-branch pair lies inside `(T.subtreeVerts \ T.bag) ×ˢ (T.subtreeVerts \ T.bag)`,
and the join pairs across distinct join nodes are pairwise disjoint, giving
`joinCardPairs T ≤ (T.subtreeVerts \ T.bag).card ^ 2`. -/
theorem joinCardPairs_le_sq {T : NiceTree V} (h : T.LocalValid) :
    joinPairSet T ⊆ (T.subtreeVerts \ T.bag) ×ˢ (T.subtreeVerts \ T.bag) ∧
      (joinPairSet T).card = joinCardPairs T := by
  induction T with
  | leaf => exact ⟨Finset.empty_subset _, rfl⟩
  | introduce v child ih =>
    obtain ⟨hv, hloc⟩ := h
    obtain ⟨hsub, hcard⟩ := ih hloc
    rw [joinPairSet, joinCardPairs, subtreeVerts, bag, subtreeVerts_sdiff_bag_introduce hv]
    exact ⟨hsub, hcard⟩
  | forget v child ih =>
    obtain ⟨_, hloc⟩ := h
    obtain ⟨hsub, hcard⟩ := ih hloc
    have hmon : child.subtreeVerts \ child.bag ⊆ child.subtreeVerts \ child.bag.erase v :=
      Finset.sdiff_subset_sdiff le_rfl (Finset.erase_subset v _)
    exact ⟨hsub.trans (Finset.product_subset_product hmon hmon), hcard⟩
  | join left right ihL ihR =>
    obtain ⟨hbag, hdisj, hlocL, hlocR⟩ := h
    obtain ⟨hsubL, hcardL⟩ := ihL hlocL
    obtain ⟨hsubR, hcardR⟩ := ihR hlocR
    have hdisjLR := disjoint_sdiff_join hdisj
    have hd1 : Disjoint (joinPairSet left) (joinPairSet right) :=
      (Finset.disjoint_left.mpr fun p h1 h2 ↦
        Finset.disjoint_left.mp hdisjLR (Finset.mem_product.mp h1).1
          (Finset.mem_product.mp h2).1).mono hsubL hsubR
    have hd2 : Disjoint (joinPairSet left ∪ joinPairSet right)
        ((left.subtreeVerts \ left.bag) ×ˢ (right.subtreeVerts \ right.bag)) := by
      refine Finset.disjoint_union_left.mpr ⟨?_, ?_⟩
      · exact (Finset.disjoint_left.mpr fun p h1 h2 ↦
          Finset.disjoint_left.mp hdisjLR (Finset.mem_product.mp h1).2
            (Finset.mem_product.mp h2).2).mono_left hsubL
      · exact (Finset.disjoint_left.mpr fun p h1 h2 ↦
          Finset.disjoint_left.mp hdisjLR (Finset.mem_product.mp h2).1
            (Finset.mem_product.mp h1).1).mono_left hsubR
    have hmonL :
        left.subtreeVerts \ left.bag ⊆ (left.subtreeVerts ∪ right.subtreeVerts) \ left.bag :=
      Finset.sdiff_subset_sdiff Finset.subset_union_left le_rfl
    have hmonR : right.subtreeVerts \ right.bag ⊆
        (left.subtreeVerts ∪ right.subtreeVerts) \ left.bag := by
      rw [hbag]; exact Finset.sdiff_subset_sdiff Finset.subset_union_right le_rfl
    refine ⟨Finset.union_subset (Finset.union_subset
        (hsubL.trans (Finset.product_subset_product hmonL hmonL))
        (hsubR.trans (Finset.product_subset_product hmonR hmonR)))
        (Finset.product_subset_product hmonL hmonR), ?_⟩
    rw [joinPairSet, joinCardPairs, Finset.card_union_of_disjoint hd2,
      Finset.card_union_of_disjoint hd1, hcardL, hcardR, Finset.card_product]

/-- Weight-indexed DP table for `\vcknapsackbudget` tracking forgotten cardinality `j ≤ |T \ B|`. -/
@[expose] def vckBudgetWeightTable (G : SimpleGraph V) [DecidableRel G.Adj] (w α : V → ℕ) (s : ℕ) :
    (T : NiceTree V) → Finset V → Fin ((T.subtreeVerts \ T.bag).card + 1) → Fin (s + 1) → Option ℕ
  | .leaf, S, j, b => if S = ∅ ∧ j.1 = 0 ∧ b.1 = 0 then some 0 else none
  | .introduce v child, S, j, b =>
    let childTbl := vckBudgetWeightTable G w α s child
    if h : j.1 ≤ (child.subtreeVerts \ child.bag).card ∧
        (v ∈ S ∨ ∀ u ∈ child.bag, G.Adj v u → u ∈ S) then
      childTbl (S.erase v) ⟨j.1, Nat.lt_succ_of_le h.1⟩ b
    else none
  | .forget v child, S, j, b =>
    let childTbl := vckBudgetWeightTable G w α s child
    let b0 :=
      if hj : j.1 ≤ (child.subtreeVerts \ child.bag).card then
        childTbl S ⟨j.1, Nat.lt_succ_of_le hj⟩ b
      else none
    let b1 :=
      if h : 1 ≤ j.1 ∧ j.1 - 1 ≤ (child.subtreeVerts \ child.bag).card ∧ w v ≤ b.1 then
        (childTbl (insert v S) ⟨j.1 - 1, by omega⟩ ⟨b.1 - w v, by omega⟩).map (· + α v)
      else none
    optMax b0 b1
  | .join left right, S, j, b =>
    let tblL := vckBudgetWeightTable G w α s left S
    let tblR := vckBudgetWeightTable G w α s right S
    let nL := (left.subtreeVerts \ left.bag).card
    let nR := (right.subtreeVerts \ right.bag).card
    Fin.foldl (min j.1 nL + 1)
      (fun acc (c₁ : Fin (min j.1 nL + 1)) ↦
        if hc₂ : j.1 - c₁.1 ≤ nR then
          optMax acc (Fin.foldl (b.1 + 1)
            (fun acc' (i : Fin (b.1 + 1)) ↦
              optMax acc' (optAdd (tblL ⟨c₁.1, by omega⟩ ⟨i.1, by omega⟩)
                (tblR ⟨j.1 - c₁.1, Nat.lt_succ_of_le hc₂⟩ ⟨b.1 - i.1, by omega⟩)))
            none)
        else acc)
      none

/-- Value-indexed DP table for `\vcknapsackbudget` tracking forgotten cardinality `j ≤ |T \ B|`. -/
@[expose] def vckBudgetValueTable (G : SimpleGraph V) [DecidableRel G.Adj] (w α : V → ℕ) (d : ℕ) :
    (T : NiceTree V) → Finset V → Fin ((T.subtreeVerts \ T.bag).card + 1) → Fin (d + 1) → Option ℕ
  | .leaf, S, j, c => if S = ∅ ∧ j.1 = 0 ∧ c.1 = 0 then some 0 else none
  | .introduce v child, S, j, c =>
    let childTbl := vckBudgetValueTable G w α d child
    if h : j.1 ≤ (child.subtreeVerts \ child.bag).card ∧
        (v ∈ S ∨ ∀ u ∈ child.bag, G.Adj v u → u ∈ S) then
      childTbl (S.erase v) ⟨j.1, Nat.lt_succ_of_le h.1⟩ c
    else none
  | .forget v child, S, j, c =>
    let childTbl := vckBudgetValueTable G w α d child
    let b0 :=
      if hj : j.1 ≤ (child.subtreeVerts \ child.bag).card then
        childTbl S ⟨j.1, Nat.lt_succ_of_le hj⟩ c
      else none
    let b1 :=
      if h : 1 ≤ j.1 ∧ j.1 - 1 ≤ (child.subtreeVerts \ child.bag).card then
        let cTbl := childTbl (insert v S) ⟨j.1 - 1, by omega⟩
        if c.1 < d then
          if hα : α v ≤ c.1 then (cTbl ⟨c.1 - α v, by omega⟩).map (· + w v) else none
        else
          (sufMin d cTbl ⟨d - α v, by omega⟩).map (· + w v)
      else none
    optMin b0 b1
  | .join left right, S, j, c =>
    let tblL := vckBudgetValueTable G w α d left S
    let tblR := vckBudgetValueTable G w α d right S
    let nL := (left.subtreeVerts \ left.bag).card
    let nR := (right.subtreeVerts \ right.bag).card
    Fin.foldl (min j.1 nL + 1)
      (fun acc (c₁ : Fin (min j.1 nL + 1)) ↦
        if hc₂ : j.1 - c₁.1 ≤ nR then
          let rTbl := tblR ⟨j.1 - c₁.1, Nat.lt_succ_of_le hc₂⟩
          let lTbl := tblL ⟨c₁.1, by omega⟩
          optMin acc (if c.1 < d then
            Fin.foldl (c.1 + 1)
              (fun acc' (i : Fin (c.1 + 1)) ↦
                optMin acc' (optAdd (lTbl ⟨i.1, by omega⟩) (rTbl ⟨c.1 - i.1, by omega⟩)))
              none
          else
            let sufR := sufMin d rTbl
            Fin.foldl (d + 1)
              (fun acc' (i : Fin (d + 1)) ↦
                optMin acc' (optAdd (lTbl i) (sufR ⟨d - i.1, by omega⟩)))
              none)
        else acc)
      none

/-- Exact specification of `vckBudgetWeightTable`. -/
theorem vckBudgetWeightTable_spec {G : SimpleGraph V} [DecidableRel G.Adj] (w α : V → ℕ) (s : ℕ)
    {T : NiceTree V} (hT : SubtreeValid G T) :
    ∀ S ⊆ T.bag, ∀ (j : Fin ((T.subtreeVerts \ T.bag).card + 1)) (b : Fin (s + 1)),
      IsOptMax (fun val ↦ ∃ U : Finset V, IsSubgraphVC G T.subtreeVerts U ∧ U ∩ T.bag = S ∧
        (U \ T.bag).card = j.1 ∧ ∑ u ∈ U \ T.bag, w u = b.1 ∧ ∑ u ∈ U \ T.bag, α u = val)
        (vckBudgetWeightTable G w α s T S j b) := by
  induction T with
  | leaf =>
    intro S hS j b
    have hS0 : S = ∅ := Finset.subset_empty.mp hS
    subst hS0
    simp only [vckBudgetWeightTable, bag, subtreeVerts, true_and]
    split_ifs with hjb
    · refine (isOptMax_singleton 0).congr fun val ↦ ?_
      exact ⟨fun h ↦ ⟨∅, ⟨Finset.Subset.rfl, fun _ hx ↦ by simp at hx⟩, by simp,
          by simp [hjb.1], by simp [hjb.2], by simpa using h.symm⟩,
        fun ⟨U, hU, _, _, _, hUv⟩ ↦ by simp [Finset.subset_empty.mp hU.1] at hUv; exact hUv.symm⟩
    · refine isOptMax_false.congr fun val ↦ ?_
      simp only [false_iff, not_exists, not_and]
      rintro U hU _ hUc hUw _
      have hU0 : U = ∅ := Finset.subset_empty.mp hU.1
      simp [hU0] at hUc hUw; exact hjb ⟨hUc.symm, hUw.symm⟩
  | introduce v child ih =>
    obtain ⟨hv, hsep, hchild⟩ := hT.introduce_elim
    intro S hS j b
    have hS' : S.erase v ⊆ child.bag := fun x hx ↦
      (Finset.mem_insert.mp (hS (Finset.mem_of_mem_erase hx))).resolve_left
        (Finset.mem_erase.mp hx).1
    have hj_eq : (insert v child.subtreeVerts \ insert v child.bag).card =
        (child.subtreeVerts \ child.bag).card := by
      rw [subtreeVerts_sdiff_bag_introduce hv]
    have hj_le : j.1 ≤ (child.subtreeVerts \ child.bag).card := by
      have := Nat.le_of_lt_succ j.2; simp only [subtreeVerts, bag, hj_eq] at this; exact this
    simp only [vckBudgetWeightTable, hj_le, true_and]
    split_ifs with hcov
    · refine (ih hchild (S.erase v) hS' ⟨j.1, Nat.lt_succ_of_le hj_le⟩ b).congr fun val ↦ ?_
      constructor
      · rintro ⟨U', hU', hU'bag, hU'c, hU'w, hU'v⟩
        have hvU' : v ∉ U' := fun h ↦ hv (hU'.1 h)
        let U := if v ∈ S then insert v U' else U'
        have hUerase : U.erase v = U' := by
          dsimp [U]; split_ifs
          · exact Finset.erase_insert hvU'
          · exact Finset.erase_eq_of_notMem hvU'
        have hUbag : U ∩ insert v child.bag = S := by
          ext x; simp only [Finset.mem_inter, Finset.mem_insert, U]
          split_ifs with hvS
          · simp only [Finset.mem_insert]
            constructor
            · rintro ⟨hx | hxU', hx' | hxB⟩
              · exact hx ▸ hvS
              · exact hx ▸ hvS
              · exact hx' ▸ hvS
              · exact Finset.mem_of_mem_erase (hU'bag ▸ Finset.mem_inter.mpr ⟨hxU', hxB⟩)
            · intro hxS
              by_cases hxv : x = v
              · exact ⟨Or.inl hxv, Or.inl hxv⟩
              · have hxE : x ∈ U' ∩ child.bag := hU'bag ▸ Finset.mem_erase.mpr ⟨hxv, hxS⟩
                exact ⟨Or.inr (Finset.mem_inter.mp hxE).1, Or.inr (Finset.mem_inter.mp hxE).2⟩
          · constructor
            · rintro ⟨hxU', rfl | hxB⟩
              · exact (hvU' hxU').elim
              · exact Finset.mem_of_mem_erase (hU'bag ▸ Finset.mem_inter.mpr ⟨hxU', hxB⟩)
            · intro hxS
              have hxv : x ≠ v := fun h ↦ hvS (h ▸ hxS)
              have hxE : x ∈ U' ∩ child.bag := hU'bag ▸ Finset.mem_erase.mpr ⟨hxv, hxS⟩
              exact ⟨(Finset.mem_inter.mp hxE).1, Or.inr (Finset.mem_inter.mp hxE).2⟩
        have hUsdiff : U \ insert v child.bag = U' \ child.bag := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, U]
          split_ifs
          · simp only [Finset.mem_insert]
            exact ⟨fun ⟨hx, hn⟩ ↦ ⟨hx.resolve_left (fun h ↦ hn (Or.inl h)), fun h ↦ hn (Or.inr h)⟩,
              fun ⟨hx, hn⟩ ↦ ⟨Or.inr hx, fun h ↦ h.elim (fun hxv ↦ hvU' (hxv ▸ hx)) hn⟩⟩
          · exact ⟨fun ⟨hx, hn⟩ ↦ ⟨hx, fun h ↦ hn (Or.inr h)⟩,
              fun ⟨hx, hn⟩ ↦ ⟨hx, fun h ↦ h.elim (fun hxv ↦ hvU' (hxv ▸ hx)) hn⟩⟩
        have hUvc : IsSubgraphVC G (insert v child.subtreeVerts) U := by
          rw [isSubgraphVC_introduce_iff hv hsep, hUerase]
          refine ⟨hU', hcov.imp (fun hvS ↦ by simp [U, hvS]) fun hall u hu hvu ↦ ?_⟩
          have huv : u ≠ v := fun h ↦ hv (h ▸ child.bag_subset_subtreeVerts hu)
          have huE : u ∈ U' ∩ child.bag := hU'bag ▸ Finset.mem_erase.mpr ⟨huv, hall u hu hvu⟩
          dsimp [U]; split_ifs
          · exact Finset.mem_insert_of_mem (Finset.mem_inter.mp huE).1
          · exact (Finset.mem_inter.mp huE).1
        simp only [bag, subtreeVerts]
        exact ⟨U, hUvc, hUbag, by rwa [hUsdiff], by rwa [hUsdiff], by rwa [hUsdiff]⟩
      · rintro ⟨U, hU, hUbag, hUc, hUw, hUv⟩
        simp only [bag, subtreeVerts] at hU hUbag hUc hUw hUv
        rw [isSubgraphVC_introduce_iff hv hsep] at hU
        have hU'bag : U.erase v ∩ child.bag = S.erase v := by
          ext x; simp only [Finset.mem_inter, Finset.mem_erase]
          constructor
          · rintro ⟨⟨hxv, hxU⟩, hxB⟩
            exact ⟨hxv, hUbag ▸ Finset.mem_inter.mpr ⟨hxU, Finset.mem_insert_of_mem hxB⟩⟩
          · rintro ⟨hxv, hxS⟩
            rw [← hUbag] at hxS
            exact ⟨⟨hxv, (Finset.mem_inter.mp hxS).1⟩,
              (Finset.mem_insert.mp (Finset.mem_inter.mp hxS).2).resolve_left hxv⟩
        have hUsdiff : U.erase v \ child.bag = U \ insert v child.bag := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]
          exact ⟨fun ⟨⟨hxv, hxU⟩, hxB⟩ ↦ ⟨hxU, fun h ↦ h.elim hxv hxB⟩,
            fun ⟨hxU, hn⟩ ↦ ⟨⟨fun h ↦ hn (Or.inl h), hxU⟩, fun h ↦ hn (Or.inr h)⟩⟩
        exact ⟨U.erase v, hU.1, hU'bag, by rwa [hUsdiff], by rwa [hUsdiff], by rwa [hUsdiff]⟩
    · refine isOptMax_false.congr fun val ↦ ?_
      simp only [false_iff, not_exists, not_and]
      rintro U hU hUbag _ _ _
      simp only [bag, subtreeVerts] at hU hUbag
      rw [isSubgraphVC_introduce_iff hv hsep] at hU
      apply hcov
      rcases hU.2 with hvU | hall
      · exact Or.inl (hUbag ▸ Finset.mem_inter.mpr ⟨hvU, Finset.mem_insert_self v _⟩)
      · exact Or.inr fun u hu hvu ↦
          hUbag ▸ Finset.mem_inter.mpr ⟨hall u hu hvu, Finset.mem_insert_of_mem hu⟩
  | forget v child ih =>
    obtain ⟨hv, hchild⟩ := hT.forget_elim
    intro S hS j b
    have hS0 : S ⊆ child.bag := hS.trans (Finset.erase_subset v _)
    have hS1 : insert v S ⊆ child.bag := Finset.insert_subset hv hS0
    have hvS : v ∉ S := fun h ↦ (Finset.mem_erase.mp (hS h)).1 rfl
    have h0 : IsOptMax (fun val ↦ ∃ U, IsSubgraphVC G child.subtreeVerts U ∧ U ∩ child.bag = S ∧
        (U \ child.bag).card = j.1 ∧ ∑ u ∈ U \ child.bag, w u = b.1 ∧
        ∑ u ∈ U \ child.bag, α u = val)
        (if hj : j.1 ≤ (child.subtreeVerts \ child.bag).card then
          vckBudgetWeightTable G w α s child S ⟨j.1, Nat.lt_succ_of_le hj⟩ b
        else none) := by
      split_ifs with hj
      · exact ih hchild S hS0 ⟨j.1, Nat.lt_succ_of_le hj⟩ b
      · refine isOptMax_false.congr fun val ↦ ?_
        simp only [false_iff, not_exists, not_and]
        rintro U hU _ hUc _ _
        exact hj (hUc ▸ Finset.card_le_card (Finset.sdiff_subset_sdiff hU.1 le_rfl))
    have h1 : IsOptMax (fun val ↦ ∃ U, IsSubgraphVC G child.subtreeVerts U ∧
        U ∩ child.bag = insert v S ∧ (U \ child.bag).card + 1 = j.1 ∧
        ∑ u ∈ U \ child.bag, w u + w v = b.1 ∧ ∑ u ∈ U \ child.bag, α u + α v = val)
        (if h : 1 ≤ j.1 ∧ j.1 - 1 ≤ (child.subtreeVerts \ child.bag).card ∧ w v ≤ b.1 then
          (vckBudgetWeightTable G w α s child (insert v S) ⟨j.1 - 1, by omega⟩
            ⟨b.1 - w v, by omega⟩).map (· + α v)
        else none) := by
      split_ifs with h
      · refine ((ih hchild (insert v S) hS1 ⟨j.1 - 1, by omega⟩ ⟨b.1 - w v, by omega⟩).map_add
          (α v)).congr fun val ↦ ?_
        constructor
        · rintro ⟨y, ⟨U, hU, hUbag, hUc, hUw, rfl⟩, rfl⟩
          exact ⟨U, hU, hUbag, by dsimp only at *; omega, by dsimp only at *; omega, rfl⟩
        · rintro ⟨U, hU, hUbag, hUc, hUw, rfl⟩
          exact ⟨∑ u ∈ U \ child.bag, α u,
            ⟨U, hU, hUbag, by dsimp only at *; omega, by dsimp only at *; omega, rfl⟩, rfl⟩
      · refine isOptMax_false.congr fun val ↦ ?_
        simp only [false_iff, not_exists, not_and]
        rintro U hU _ hUc hUw _
        have hle : (U \ child.bag).card ≤ (child.subtreeVerts \ child.bag).card :=
          Finset.card_le_card (Finset.sdiff_subset_sdiff hU.1 le_rfl)
        exact h ⟨by omega, by omega, by omega⟩
    refine (h0.optMax h1).congr fun val ↦ ?_
    simp only [bag, subtreeVerts]
    constructor
    · rintro (⟨U, hU, hUbag, hUc, hUw, hUv⟩ | ⟨U, hU, hUbag, hUc, hUw, hUv⟩)
      · have hvU : v ∉ U := fun h ↦ hvS (hUbag ▸ Finset.mem_inter.mpr ⟨h, hv⟩)
        have hbag' : U ∩ child.bag.erase v = S := by
          rw [← hUbag]; ext x; simp only [Finset.mem_inter, Finset.mem_erase]
          exact ⟨fun ⟨hxU, _, hxB⟩ ↦ ⟨hxU, hxB⟩,
            fun ⟨hxU, hxB⟩ ↦ ⟨hxU, fun h ↦ hvU (h ▸ hxU), hxB⟩⟩
        have hsdiff' : U \ child.bag.erase v = U \ child.bag := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_erase]
          exact ⟨fun ⟨hxU, hn⟩ ↦ ⟨hxU, fun hxB ↦ hn ⟨fun h ↦ hvU (h ▸ hxU), hxB⟩⟩,
            fun ⟨hxU, hn⟩ ↦ ⟨hxU, fun h ↦ hn h.2⟩⟩
        exact ⟨U, hU, hbag', by rwa [hsdiff'], by rwa [hsdiff'], by rwa [hsdiff']⟩
      · have hvU : v ∈ U := (Finset.mem_inter.mp (hUbag ▸ Finset.mem_insert_self v S)).1
        have hbag' : U ∩ child.bag.erase v = S := by
          ext x; simp only [Finset.mem_inter, Finset.mem_erase]
          constructor
          · rintro ⟨hxU, hxv, hxB⟩
            exact (Finset.mem_insert.mp (hUbag ▸ Finset.mem_inter.mpr ⟨hxU, hxB⟩)).resolve_left hxv
          · intro hxS
            have hxv : x ≠ v := fun h ↦ hvS (h ▸ hxS)
            have : x ∈ U ∩ child.bag := hUbag ▸ Finset.mem_insert_of_mem hxS
            exact ⟨(Finset.mem_inter.mp this).1, hxv, (Finset.mem_inter.mp this).2⟩
        have hsdiff' : U \ child.bag.erase v = insert v (U \ child.bag) := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]
          constructor
          · rintro ⟨hxU, hn⟩
            by_cases hxv : x = v
            · exact Or.inl hxv
            · exact Or.inr ⟨hxU, fun hxB ↦ hn ⟨hxv, hxB⟩⟩
          · rintro (rfl | ⟨hxU, hxB⟩)
            · exact ⟨hvU, fun h ↦ h.1 rfl⟩
            · exact ⟨hxU, fun h ↦ hxB h.2⟩
        have hvnot : v ∉ U \ child.bag := fun h ↦ (Finset.mem_sdiff.mp h).2 hv
        refine ⟨U, hU, hbag', ?_, ?_, ?_⟩
        · rw [hsdiff', Finset.card_insert_of_notMem hvnot]; omega
        · rw [hsdiff', Finset.sum_insert hvnot]; omega
        · rw [hsdiff', Finset.sum_insert hvnot]; omega
    · rintro ⟨U, hU, hUbag, hUc, hUw, hUv⟩
      by_cases hvU : v ∈ U
      · right
        have hbag' : U ∩ child.bag = insert v S := by
          ext x; simp only [Finset.mem_inter, Finset.mem_insert]
          constructor
          · rintro ⟨hxU, hxB⟩
            by_cases hxv : x = v
            · exact Or.inl hxv
            · exact Or.inr (hUbag ▸ Finset.mem_inter.mpr ⟨hxU, Finset.mem_erase.mpr ⟨hxv, hxB⟩⟩)
          · rintro (rfl | hxS)
            · exact ⟨hvU, hv⟩
            · rw [← hUbag] at hxS
              exact ⟨(Finset.mem_inter.mp hxS).1,
                Finset.mem_of_mem_erase (Finset.mem_inter.mp hxS).2⟩
        have hsdiff' : U \ child.bag.erase v = insert v (U \ child.bag) := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]
          constructor
          · rintro ⟨hxU, hn⟩
            by_cases hxv : x = v
            · exact Or.inl hxv
            · exact Or.inr ⟨hxU, fun hxB ↦ hn ⟨hxv, hxB⟩⟩
          · rintro (rfl | ⟨hxU, hxB⟩)
            · exact ⟨hvU, fun h ↦ h.1 rfl⟩
            · exact ⟨hxU, fun h ↦ hxB h.2⟩
        have hvnot : v ∉ U \ child.bag := fun h ↦ (Finset.mem_sdiff.mp h).2 hv
        rw [hsdiff', Finset.card_insert_of_notMem hvnot] at hUc
        rw [hsdiff', Finset.sum_insert hvnot] at hUw hUv
        exact ⟨U, hU, hbag', by omega, by omega, by omega⟩
      · left
        have hbag' : U ∩ child.bag = S := by
          rw [← hUbag]; ext x; simp only [Finset.mem_inter, Finset.mem_erase]
          exact ⟨fun ⟨hxU, hxB⟩ ↦ ⟨hxU, fun h ↦ hvU (h ▸ hxU), hxB⟩,
            fun ⟨hxU, _, hxB⟩ ↦ ⟨hxU, hxB⟩⟩
        have hsdiff' : U \ child.bag.erase v = U \ child.bag := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_erase]
          exact ⟨fun ⟨hxU, hn⟩ ↦ ⟨hxU, fun hxB ↦ hn ⟨fun h ↦ hvU (h ▸ hxU), hxB⟩⟩,
            fun ⟨hxU, hn⟩ ↦ ⟨hxU, fun h ↦ hn h.2⟩⟩
        exact ⟨U, hU, hbag', hsdiff' ▸ hUc, hsdiff' ▸ hUw, hsdiff' ▸ hUv⟩
  | join left right ihL ihR =>
    obtain ⟨hbag, hdisj, hno, hL, hR⟩ := hT.join_elim
    intro S hS j b
    simp only [vckBudgetWeightTable, bag, subtreeVerts]
    let nL := (left.subtreeVerts \ left.bag).card
    let nR := (right.subtreeVerts \ right.bag).card
    have houter : ∀ c₁ : Fin (min j.1 nL + 1),
        IsOptMax (fun val ↦ j.1 - c₁.1 ≤ nR ∧ ∃ i : Fin (b.1 + 1), ∃ a₁ a₂,
          (∃ U₁, IsSubgraphVC G left.subtreeVerts U₁ ∧ U₁ ∩ left.bag = S ∧
            (U₁ \ left.bag).card = c₁.1 ∧ ∑ u ∈ U₁ \ left.bag, w u = i.1 ∧
            ∑ u ∈ U₁ \ left.bag, α u = a₁) ∧
          (∃ U₂, IsSubgraphVC G right.subtreeVerts U₂ ∧ U₂ ∩ right.bag = S ∧
            (U₂ \ right.bag).card = j.1 - c₁.1 ∧ ∑ u ∈ U₂ \ right.bag, w u = b.1 - i.1 ∧
            ∑ u ∈ U₂ \ right.bag, α u = a₂) ∧ val = a₁ + a₂)
          (if hc₂ : j.1 - c₁.1 ≤ nR then
            Fin.foldl (b.1 + 1)
              (fun acc' (i : Fin (b.1 + 1)) ↦
                optMax acc' (optAdd
                  (vckBudgetWeightTable G w α s left S ⟨c₁.1, by omega⟩ ⟨i.1, by omega⟩)
                  (vckBudgetWeightTable G w α s right S ⟨j.1 - c₁.1, Nat.lt_succ_of_le hc₂⟩
                    ⟨b.1 - i.1, by omega⟩))) none
          else none) := by
      intro c₁
      split_ifs with hc₂
      · refine (isOptMax_foldl_fin (k := b.1 + 1) _ _ fun i ↦
          (ihL hL S hS ⟨c₁.1, by omega⟩ ⟨i.1, by omega⟩).optAdd
            (ihR hR S (hbag ▸ hS) ⟨j.1 - c₁.1, Nat.lt_succ_of_le hc₂⟩
              ⟨b.1 - i.1, by omega⟩)).congr fun val ↦ ?_
        exact ⟨fun h ↦ ⟨hc₂, h⟩, fun h ↦ h.2⟩
      · exact isOptMax_false.congr fun _ ↦ ⟨False.elim, fun h ↦ hc₂ h.1⟩
    have hrewrite :
        Fin.foldl (min j.1 nL + 1)
          (fun acc (c₁ : Fin (min j.1 nL + 1)) ↦
            if hc₂ : j.1 - c₁.1 ≤ nR then
              optMax acc (Fin.foldl (b.1 + 1)
                (fun acc' (i : Fin (b.1 + 1)) ↦
                  optMax acc' (optAdd
                    (vckBudgetWeightTable G w α s left S ⟨c₁.1, by omega⟩ ⟨i.1, by omega⟩)
                    (vckBudgetWeightTable G w α s right S ⟨j.1 - c₁.1, Nat.lt_succ_of_le hc₂⟩
                      ⟨b.1 - i.1, by omega⟩))) none)
            else acc) none =
        Fin.foldl (min j.1 nL + 1)
          (fun acc (c₁ : Fin (min j.1 nL + 1)) ↦
            optMax acc (if hc₂ : j.1 - c₁.1 ≤ nR then
              Fin.foldl (b.1 + 1)
                (fun acc' (i : Fin (b.1 + 1)) ↦
                  optMax acc' (optAdd
                    (vckBudgetWeightTable G w α s left S ⟨c₁.1, by omega⟩ ⟨i.1, by omega⟩)
                    (vckBudgetWeightTable G w α s right S ⟨j.1 - c₁.1, Nat.lt_succ_of_le hc₂⟩
                      ⟨b.1 - i.1, by omega⟩))) none
            else none)) none := by
      congr 1; funext acc c₁; split_ifs <;> cases acc <;> simp [optMax]
    rw [hrewrite]
    refine (isOptMax_foldl_fin (k := min j.1 nL + 1) _ _ houter).congr fun val ↦ ?_
    constructor
    · rintro ⟨c₁, hc₂, i, a₁, a₂, ⟨U₁, hU₁, hU₁b, hU₁c, hU₁w, rfl⟩,
        ⟨U₂, hU₂, hU₂b, hU₂c, hU₂w, rfl⟩, rfl⟩
      obtain ⟨hUb, hUs, hUdisj⟩ := join_inter_bag_eq hbag hdisj hU₁.1 hU₂.1 (hU₁b.trans hU₂b.symm)
      refine ⟨U₁ ∪ U₂, isSubgraphVC_join_union hbag hno hU₁ hU₂, hUb.trans hU₁b, ?_, ?_, ?_⟩
      · rw [hUs, Finset.card_union_of_disjoint hUdisj, hU₁c, hU₂c]; omega
      · rw [hUs, Finset.sum_union hUdisj, hU₁w, hU₂w]; omega
      · rw [hUs, Finset.sum_union hUdisj]
    · rintro ⟨U, hU, hUb, hUc, hUw, hUv⟩
      obtain ⟨hU₁, hU₂⟩ := isSubgraphVC_join_mp hU
      have hU₁b : (U ∩ left.subtreeVerts) ∩ left.bag = S := by
        rw [Finset.inter_assoc, Finset.inter_eq_right.mpr left.bag_subset_subtreeVerts, hUb]
      have hU₂b : (U ∩ right.subtreeVerts) ∩ right.bag = S := by
        rw [Finset.inter_assoc,
          Finset.inter_eq_right.mpr right.bag_subset_subtreeVerts, ← hbag, hUb]
      have hUs : U \ left.bag =
          ((U ∩ left.subtreeVerts) \ left.bag) ∪ ((U ∩ right.subtreeVerts) \ right.bag) := by
        have hUe : U = (U ∩ left.subtreeVerts) ∪ (U ∩ right.subtreeVerts) := by
          rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hU.1]
        conv_lhs => rw [hUe]
        rw [Finset.union_sdiff_distrib, hbag]
      have hUdisj : Disjoint ((U ∩ left.subtreeVerts) \ left.bag)
          ((U ∩ right.subtreeVerts) \ right.bag) :=
        (disjoint_sdiff_join hdisj).mono
          (Finset.sdiff_subset_sdiff Finset.inter_subset_right le_rfl)
          (Finset.sdiff_subset_sdiff Finset.inter_subset_right le_rfl)
      have hcard_sum : ((U ∩ left.subtreeVerts) \ left.bag).card +
          ((U ∩ right.subtreeVerts) \ right.bag).card = j.1 := by
        rw [← Finset.card_union_of_disjoint hUdisj, ← hUs, hUc]
      have hleL : ((U ∩ left.subtreeVerts) \ left.bag).card ≤ nL :=
        Finset.card_le_card (Finset.sdiff_subset_sdiff Finset.inter_subset_right le_rfl)
      have hleR : ((U ∩ right.subtreeVerts) \ right.bag).card ≤ nR :=
        Finset.card_le_card (Finset.sdiff_subset_sdiff Finset.inter_subset_right le_rfl)
      have hsum_w : ∑ u ∈ (U ∩ left.subtreeVerts) \ left.bag, w u +
          ∑ u ∈ (U ∩ right.subtreeVerts) \ right.bag, w u = b.1 := by
        rw [← Finset.sum_union hUdisj, ← hUs, hUw]
      refine ⟨⟨((U ∩ left.subtreeVerts) \ left.bag).card, by omega⟩, by dsimp only; omega,
        ⟨∑ u ∈ (U ∩ left.subtreeVerts) \ left.bag, w u, by omega⟩,
        ∑ u ∈ (U ∩ left.subtreeVerts) \ left.bag, α u,
        ∑ u ∈ (U ∩ right.subtreeVerts) \ right.bag, α u,
        ⟨U ∩ left.subtreeVerts, hU₁, hU₁b, rfl, rfl, rfl⟩,
        ⟨U ∩ right.subtreeVerts, hU₂, hU₂b, by dsimp only; omega, by dsimp only; omega, rfl⟩, ?_⟩
      rw [← hUv, hUs, Finset.sum_union hUdisj]

/-- Exact specification of `vckBudgetValueTable`. -/
theorem vckBudgetValueTable_spec {G : SimpleGraph V} [DecidableRel G.Adj] (w α : V → ℕ) (d : ℕ)
    {T : NiceTree V} (hT : SubtreeValid G T) :
    ∀ S ⊆ T.bag, ∀ (j : Fin ((T.subtreeVerts \ T.bag).card + 1)) (c : Fin (d + 1)),
      IsOptMin (fun wt ↦ ∃ U : Finset V, IsSubgraphVC G T.subtreeVerts U ∧ U ∩ T.bag = S ∧
        (U \ T.bag).card = j.1 ∧ min d (∑ u ∈ U \ T.bag, α u) = c.1 ∧
        ∑ u ∈ U \ T.bag, w u = wt)
        (vckBudgetValueTable G w α d T S j c) := by
  induction T with
  | leaf =>
    intro S hS j c
    have hS0 : S = ∅ := Finset.subset_empty.mp hS
    subst hS0
    simp only [vckBudgetValueTable, bag, subtreeVerts, true_and]
    split_ifs with hjc
    · refine (isOptMin_singleton 0).congr fun wt ↦ ?_
      exact ⟨fun h ↦ ⟨∅, ⟨Finset.Subset.rfl, fun _ hx ↦ by simp at hx⟩, by simp,
          by simp [hjc.1], by simp [hjc.2], by simpa using h.symm⟩,
        fun ⟨U, hU, _, _, _, hUv⟩ ↦ by simp [Finset.subset_empty.mp hU.1] at hUv; exact hUv.symm⟩
    · refine isOptMin_false.congr fun wt ↦ ?_
      simp only [false_iff, not_exists, not_and]
      rintro U hU _ hUc hUv _
      have hU0 : U = ∅ := Finset.subset_empty.mp hU.1
      simp [hU0] at hUc hUv; exact hjc ⟨hUc.symm, hUv.symm⟩
  | introduce v child ih =>
    obtain ⟨hv, hsep, hchild⟩ := hT.introduce_elim
    intro S hS j c
    have hS' : S.erase v ⊆ child.bag := fun x hx ↦
      (Finset.mem_insert.mp (hS (Finset.mem_of_mem_erase hx))).resolve_left
        (Finset.mem_erase.mp hx).1
    have hj_eq : (insert v child.subtreeVerts \ insert v child.bag).card =
        (child.subtreeVerts \ child.bag).card := by
      rw [subtreeVerts_sdiff_bag_introduce hv]
    have hj_le : j.1 ≤ (child.subtreeVerts \ child.bag).card := by
      have := Nat.le_of_lt_succ j.2; simp only [subtreeVerts, bag, hj_eq] at this; exact this
    simp only [vckBudgetValueTable, hj_le, true_and]
    split_ifs with hcov
    · refine (ih hchild (S.erase v) hS' ⟨j.1, Nat.lt_succ_of_le hj_le⟩ c).congr fun wt ↦ ?_
      constructor
      · rintro ⟨U', hU', hU'bag, hU'c, hU'v, hU'w⟩
        have hvU' : v ∉ U' := fun h ↦ hv (hU'.1 h)
        let U := if v ∈ S then insert v U' else U'
        have hUerase : U.erase v = U' := by
          dsimp [U]; split_ifs
          · exact Finset.erase_insert hvU'
          · exact Finset.erase_eq_of_notMem hvU'
        have hUbag : U ∩ insert v child.bag = S := by
          ext x; simp only [Finset.mem_inter, Finset.mem_insert, U]
          split_ifs with hvS
          · simp only [Finset.mem_insert]
            constructor
            · rintro ⟨hx | hxU', hx' | hxB⟩
              · exact hx ▸ hvS
              · exact hx ▸ hvS
              · exact hx' ▸ hvS
              · exact Finset.mem_of_mem_erase (hU'bag ▸ Finset.mem_inter.mpr ⟨hxU', hxB⟩)
            · intro hxS
              by_cases hxv : x = v
              · exact ⟨Or.inl hxv, Or.inl hxv⟩
              · have hxE : x ∈ U' ∩ child.bag := hU'bag ▸ Finset.mem_erase.mpr ⟨hxv, hxS⟩
                exact ⟨Or.inr (Finset.mem_inter.mp hxE).1, Or.inr (Finset.mem_inter.mp hxE).2⟩
          · constructor
            · rintro ⟨hxU', rfl | hxB⟩
              · exact (hvU' hxU').elim
              · exact Finset.mem_of_mem_erase (hU'bag ▸ Finset.mem_inter.mpr ⟨hxU', hxB⟩)
            · intro hxS
              have hxv : x ≠ v := fun h ↦ hvS (h ▸ hxS)
              have hxE : x ∈ U' ∩ child.bag := hU'bag ▸ Finset.mem_erase.mpr ⟨hxv, hxS⟩
              exact ⟨(Finset.mem_inter.mp hxE).1, Or.inr (Finset.mem_inter.mp hxE).2⟩
        have hUsdiff : U \ insert v child.bag = U' \ child.bag := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, U]
          split_ifs
          · simp only [Finset.mem_insert]
            exact ⟨fun ⟨hx, hn⟩ ↦ ⟨hx.resolve_left (fun h ↦ hn (Or.inl h)), fun h ↦ hn (Or.inr h)⟩,
              fun ⟨hx, hn⟩ ↦ ⟨Or.inr hx, fun h ↦ h.elim (fun hxv ↦ hvU' (hxv ▸ hx)) hn⟩⟩
          · exact ⟨fun ⟨hx, hn⟩ ↦ ⟨hx, fun h ↦ hn (Or.inr h)⟩,
              fun ⟨hx, hn⟩ ↦ ⟨hx, fun h ↦ h.elim (fun hxv ↦ hvU' (hxv ▸ hx)) hn⟩⟩
        have hUvc : IsSubgraphVC G (insert v child.subtreeVerts) U := by
          rw [isSubgraphVC_introduce_iff hv hsep, hUerase]
          refine ⟨hU', hcov.imp (fun hvS ↦ by simp [U, hvS]) fun hall u hu hvu ↦ ?_⟩
          have huv : u ≠ v := fun h ↦ hv (h ▸ child.bag_subset_subtreeVerts hu)
          have huE : u ∈ U' ∩ child.bag := hU'bag ▸ Finset.mem_erase.mpr ⟨huv, hall u hu hvu⟩
          dsimp [U]; split_ifs
          · exact Finset.mem_insert_of_mem (Finset.mem_inter.mp huE).1
          · exact (Finset.mem_inter.mp huE).1
        simp only [bag, subtreeVerts]
        exact ⟨U, hUvc, hUbag, by rwa [hUsdiff], by rwa [hUsdiff], by rwa [hUsdiff]⟩
      · rintro ⟨U, hU, hUbag, hUc, hUv, hUw⟩
        simp only [bag, subtreeVerts] at hU hUbag hUc hUv hUw
        rw [isSubgraphVC_introduce_iff hv hsep] at hU
        have hU'bag : U.erase v ∩ child.bag = S.erase v := by
          ext x; simp only [Finset.mem_inter, Finset.mem_erase]
          constructor
          · rintro ⟨⟨hxv, hxU⟩, hxB⟩
            exact ⟨hxv, hUbag ▸ Finset.mem_inter.mpr ⟨hxU, Finset.mem_insert_of_mem hxB⟩⟩
          · rintro ⟨hxv, hxS⟩
            rw [← hUbag] at hxS
            exact ⟨⟨hxv, (Finset.mem_inter.mp hxS).1⟩,
              (Finset.mem_insert.mp (Finset.mem_inter.mp hxS).2).resolve_left hxv⟩
        have hUsdiff : U.erase v \ child.bag = U \ insert v child.bag := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]
          exact ⟨fun ⟨⟨hxv, hxU⟩, hxB⟩ ↦ ⟨hxU, fun h ↦ h.elim hxv hxB⟩,
            fun ⟨hxU, hn⟩ ↦ ⟨⟨fun h ↦ hn (Or.inl h), hxU⟩, fun h ↦ hn (Or.inr h)⟩⟩
        exact ⟨U.erase v, hU.1, hU'bag, by rwa [hUsdiff], by rwa [hUsdiff], by rwa [hUsdiff]⟩
    · refine isOptMin_false.congr fun wt ↦ ?_
      simp only [false_iff, not_exists, not_and]
      rintro U hU hUbag _ _ _
      simp only [bag, subtreeVerts] at hU hUbag
      rw [isSubgraphVC_introduce_iff hv hsep] at hU
      apply hcov
      rcases hU.2 with hvU | hall
      · exact Or.inl (hUbag ▸ Finset.mem_inter.mpr ⟨hvU, Finset.mem_insert_self v _⟩)
      · exact Or.inr fun u hu hvu ↦
          hUbag ▸ Finset.mem_inter.mpr ⟨hall u hu hvu, Finset.mem_insert_of_mem hu⟩
  | forget v child ih =>
    obtain ⟨hv, hchild⟩ := hT.forget_elim
    intro S hS j c
    have hS0 : S ⊆ child.bag := hS.trans (Finset.erase_subset v _)
    have hS1 : insert v S ⊆ child.bag := Finset.insert_subset hv hS0
    have hvS : v ∉ S := fun h ↦ (Finset.mem_erase.mp (hS h)).1 rfl
    have h0 : IsOptMin (fun wt ↦ ∃ U, IsSubgraphVC G child.subtreeVerts U ∧ U ∩ child.bag = S ∧
        (U \ child.bag).card = j.1 ∧ min d (∑ u ∈ U \ child.bag, α u) = c.1 ∧
        ∑ u ∈ U \ child.bag, w u = wt)
        (if hj : j.1 ≤ (child.subtreeVerts \ child.bag).card then
          vckBudgetValueTable G w α d child S ⟨j.1, Nat.lt_succ_of_le hj⟩ c
        else none) := by
      split_ifs with hj
      · exact ih hchild S hS0 ⟨j.1, Nat.lt_succ_of_le hj⟩ c
      · refine isOptMin_false.congr fun wt ↦ ?_
        simp only [false_iff, not_exists, not_and]
        rintro U hU _ hUc _ _
        exact hj (hUc ▸ Finset.card_le_card (Finset.sdiff_subset_sdiff hU.1 le_rfl))
    have h1 : IsOptMin (fun wt ↦ ∃ U, IsSubgraphVC G child.subtreeVerts U ∧
        U ∩ child.bag = insert v S ∧ (U \ child.bag).card + 1 = j.1 ∧
        min d (∑ u ∈ U \ child.bag, α u + α v) = c.1 ∧ ∑ u ∈ U \ child.bag, w u + w v = wt)
        (if h : 1 ≤ j.1 ∧ j.1 - 1 ≤ (child.subtreeVerts \ child.bag).card then
          if c.1 < d then
            if hα : α v ≤ c.1 then
              (vckBudgetValueTable G w α d child (insert v S) ⟨j.1 - 1, by omega⟩
                ⟨c.1 - α v, by omega⟩).map (· + w v)
            else none
          else
            (sufMin d (vckBudgetValueTable G w α d child (insert v S) ⟨j.1 - 1, by omega⟩)
              ⟨d - α v, by omega⟩).map (· + w v)
        else none) := by
      split_ifs with h hcd hα
      · refine ((ih hchild (insert v S) hS1 ⟨j.1 - 1, by omega⟩ ⟨c.1 - α v, by omega⟩).map_add
          (w v)).congr fun wt ↦ ?_
        constructor
        · rintro ⟨y, ⟨U, hU, hUbag, hUc, hUv, rfl⟩, rfl⟩
          exact ⟨U, hU, hUbag, by dsimp only at *; omega, by dsimp only at *; omega, rfl⟩
        · rintro ⟨U, hU, hUbag, hUc, hUv, rfl⟩
          exact ⟨∑ u ∈ U \ child.bag, w u,
            ⟨U, hU, hUbag, by dsimp only at *; omega, by dsimp only at *; omega, rfl⟩, rfl⟩
      · refine isOptMin_false.congr fun wt ↦ ?_
        simp only [false_iff, not_exists, not_and]; intro _ _ _ _ hUv _; omega
      · have hsuf := isOptMin_sufMin
          (vckBudgetValueTable G w α d child (insert v S) ⟨j.1 - 1, by omega⟩) _
          (ih hchild (insert v S) hS1 ⟨j.1 - 1, by omega⟩) ⟨d - α v, by omega⟩
        refine (hsuf.map_add (w v)).congr fun wt ↦ ?_
        constructor
        · rintro ⟨y, ⟨m, hm, U, hU, hUbag, hUc, hUv, rfl⟩, rfl⟩
          exact ⟨U, hU, hUbag, by dsimp only at *; omega, by dsimp only at *; omega, rfl⟩
        · rintro ⟨U, hU, hUbag, hUc, hUv, rfl⟩
          exact ⟨∑ u ∈ U \ child.bag, w u,
            ⟨⟨min d (∑ u ∈ U \ child.bag, α u), Nat.lt_succ_of_le (min_le_left _ _)⟩,
              by dsimp only at *; omega, U, hU, hUbag, by dsimp only at *; omega, rfl, rfl⟩, rfl⟩
      · refine isOptMin_false.congr fun wt ↦ ?_
        simp only [false_iff, not_exists, not_and]
        rintro U hU _ hUc _ _
        have hle : (U \ child.bag).card ≤ (child.subtreeVerts \ child.bag).card :=
          Finset.card_le_card (Finset.sdiff_subset_sdiff hU.1 le_rfl)
        exact h ⟨by omega, by omega⟩
    refine (h0.optMin h1).congr fun wt ↦ ?_
    simp only [bag, subtreeVerts]
    constructor
    · rintro (⟨U, hU, hUbag, hUc, hUv, hUw⟩ | ⟨U, hU, hUbag, hUc, hUv, hUw⟩)
      · have hvU : v ∉ U := fun h ↦ hvS (hUbag ▸ Finset.mem_inter.mpr ⟨h, hv⟩)
        have hbag' : U ∩ child.bag.erase v = S := by
          rw [← hUbag]; ext x; simp only [Finset.mem_inter, Finset.mem_erase]
          exact ⟨fun ⟨hxU, _, hxB⟩ ↦ ⟨hxU, hxB⟩,
            fun ⟨hxU, hxB⟩ ↦ ⟨hxU, fun h ↦ hvU (h ▸ hxU), hxB⟩⟩
        have hsdiff' : U \ child.bag.erase v = U \ child.bag := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_erase]
          exact ⟨fun ⟨hxU, hn⟩ ↦ ⟨hxU, fun hxB ↦ hn ⟨fun h ↦ hvU (h ▸ hxU), hxB⟩⟩,
            fun ⟨hxU, hn⟩ ↦ ⟨hxU, fun h ↦ hn h.2⟩⟩
        exact ⟨U, hU, hbag', by rwa [hsdiff'], by rwa [hsdiff'], by rwa [hsdiff']⟩
      · have hvU : v ∈ U := (Finset.mem_inter.mp (hUbag ▸ Finset.mem_insert_self v S)).1
        have hbag' : U ∩ child.bag.erase v = S := by
          ext x; simp only [Finset.mem_inter, Finset.mem_erase]
          constructor
          · rintro ⟨hxU, hxv, hxB⟩
            exact (Finset.mem_insert.mp (hUbag ▸ Finset.mem_inter.mpr ⟨hxU, hxB⟩)).resolve_left hxv
          · intro hxS
            have hxv : x ≠ v := fun h ↦ hvS (h ▸ hxS)
            have : x ∈ U ∩ child.bag := hUbag ▸ Finset.mem_insert_of_mem hxS
            exact ⟨(Finset.mem_inter.mp this).1, hxv, (Finset.mem_inter.mp this).2⟩
        have hsdiff' : U \ child.bag.erase v = insert v (U \ child.bag) := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]
          constructor
          · rintro ⟨hxU, hn⟩
            by_cases hxv : x = v
            · exact Or.inl hxv
            · exact Or.inr ⟨hxU, fun hxB ↦ hn ⟨hxv, hxB⟩⟩
          · rintro (rfl | ⟨hxU, hxB⟩)
            · exact ⟨hvU, fun h ↦ h.1 rfl⟩
            · exact ⟨hxU, fun h ↦ hxB h.2⟩
        have hvnot : v ∉ U \ child.bag := fun h ↦ (Finset.mem_sdiff.mp h).2 hv
        refine ⟨U, hU, hbag', ?_, ?_, ?_⟩
        · rw [hsdiff', Finset.card_insert_of_notMem hvnot]; omega
        · rw [hsdiff', Finset.sum_insert hvnot]; omega
        · rw [hsdiff', Finset.sum_insert hvnot]; omega
    · rintro ⟨U, hU, hUbag, hUc, hUv, hUw⟩
      by_cases hvU : v ∈ U
      · right
        have hbag' : U ∩ child.bag = insert v S := by
          ext x; simp only [Finset.mem_inter, Finset.mem_insert]
          constructor
          · rintro ⟨hxU, hxB⟩
            by_cases hxv : x = v
            · exact Or.inl hxv
            · exact Or.inr (hUbag ▸ Finset.mem_inter.mpr ⟨hxU, Finset.mem_erase.mpr ⟨hxv, hxB⟩⟩)
          · rintro (rfl | hxS)
            · exact ⟨hvU, hv⟩
            · rw [← hUbag] at hxS
              exact ⟨(Finset.mem_inter.mp hxS).1,
                Finset.mem_of_mem_erase (Finset.mem_inter.mp hxS).2⟩
        have hsdiff' : U \ child.bag.erase v = insert v (U \ child.bag) := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]
          constructor
          · rintro ⟨hxU, hn⟩
            by_cases hxv : x = v
            · exact Or.inl hxv
            · exact Or.inr ⟨hxU, fun hxB ↦ hn ⟨hxv, hxB⟩⟩
          · rintro (rfl | ⟨hxU, hxB⟩)
            · exact ⟨hvU, fun h ↦ h.1 rfl⟩
            · exact ⟨hxU, fun h ↦ hxB h.2⟩
        have hvnot : v ∉ U \ child.bag := fun h ↦ (Finset.mem_sdiff.mp h).2 hv
        rw [hsdiff', Finset.card_insert_of_notMem hvnot] at hUc
        rw [hsdiff', Finset.sum_insert hvnot] at hUv hUw
        exact ⟨U, hU, hbag', by omega, by omega, by omega⟩
      · left
        have hbag' : U ∩ child.bag = S := by
          rw [← hUbag]; ext x; simp only [Finset.mem_inter, Finset.mem_erase]
          exact ⟨fun ⟨hxU, hxB⟩ ↦ ⟨hxU, fun h ↦ hvU (h ▸ hxU), hxB⟩,
            fun ⟨hxU, _, hxB⟩ ↦ ⟨hxU, hxB⟩⟩
        have hsdiff' : U \ child.bag.erase v = U \ child.bag := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_erase]
          exact ⟨fun ⟨hxU, hn⟩ ↦ ⟨hxU, fun hxB ↦ hn ⟨fun h ↦ hvU (h ▸ hxU), hxB⟩⟩,
            fun ⟨hxU, hn⟩ ↦ ⟨hxU, fun h ↦ hn h.2⟩⟩
        exact ⟨U, hU, hbag', hsdiff' ▸ hUc, hsdiff' ▸ hUv, hsdiff' ▸ hUw⟩
  | join left right ihL ihR =>
    obtain ⟨hbag, hdisj, hno, hL, hR⟩ := hT.join_elim
    intro S hS j c
    simp only [vckBudgetValueTable, bag, subtreeVerts]
    let nL := (left.subtreeVerts \ left.bag).card
    let nR := (right.subtreeVerts \ right.bag).card
    have hrewrite :
        Fin.foldl (min j.1 nL + 1)
          (fun acc (c₁ : Fin (min j.1 nL + 1)) ↦
            if hc₂ : j.1 - c₁.1 ≤ nR then
              optMin acc (if c.1 < d then
                Fin.foldl (c.1 + 1) (fun acc' (i : Fin (c.1 + 1)) ↦
                  optMin acc' (optAdd
                    (vckBudgetValueTable G w α d left S ⟨c₁.1, by omega⟩ ⟨i.1, by omega⟩)
                    (vckBudgetValueTable G w α d right S ⟨j.1 - c₁.1, Nat.lt_succ_of_le hc₂⟩
                      ⟨c.1 - i.1, by omega⟩))) none
              else
                let sufR := sufMin d
                  (vckBudgetValueTable G w α d right S ⟨j.1 - c₁.1, Nat.lt_succ_of_le hc₂⟩)
                Fin.foldl (d + 1) (fun acc' (i : Fin (d + 1)) ↦
                  optMin acc' (optAdd
                    (vckBudgetValueTable G w α d left S ⟨c₁.1, by omega⟩ i)
                    (sufR ⟨d - i.1, by omega⟩))) none)
            else acc) none =
        Fin.foldl (min j.1 nL + 1)
          (fun acc (c₁ : Fin (min j.1 nL + 1)) ↦
            optMin acc (if hc₂ : j.1 - c₁.1 ≤ nR then
              if c.1 < d then
                Fin.foldl (c.1 + 1) (fun acc' (i : Fin (c.1 + 1)) ↦
                  optMin acc' (optAdd
                    (vckBudgetValueTable G w α d left S ⟨c₁.1, by omega⟩ ⟨i.1, by omega⟩)
                    (vckBudgetValueTable G w α d right S ⟨j.1 - c₁.1, Nat.lt_succ_of_le hc₂⟩
                      ⟨c.1 - i.1, by omega⟩))) none
              else
                let sufR := sufMin d
                  (vckBudgetValueTable G w α d right S ⟨j.1 - c₁.1, Nat.lt_succ_of_le hc₂⟩)
                Fin.foldl (d + 1) (fun acc' (i : Fin (d + 1)) ↦
                  optMin acc' (optAdd
                    (vckBudgetValueTable G w α d left S ⟨c₁.1, by omega⟩ i)
                    (sufR ⟨d - i.1, by omega⟩))) none
            else none)) none := by
      congr 1; funext acc c₁; dsimp only; split_ifs <;> cases acc <;> simp [optMin]
    rw [hrewrite]
    have houter : ∀ c₁ : Fin (min j.1 nL + 1),
        IsOptMin (fun wt ↦ j.1 - c₁.1 ≤ nR ∧ ∃ a₁ a₂,
          (∃ U₁, IsSubgraphVC G left.subtreeVerts U₁ ∧ U₁ ∩ left.bag = S ∧
            (U₁ \ left.bag).card = c₁.1 ∧ ∑ u ∈ U₁ \ left.bag, w u = a₁ ∧
            ∃ U₂, IsSubgraphVC G right.subtreeVerts U₂ ∧ U₂ ∩ right.bag = S ∧
              (U₂ \ right.bag).card = j.1 - c₁.1 ∧ ∑ u ∈ U₂ \ right.bag, w u = a₂ ∧
              min d (∑ u ∈ U₁ \ left.bag, α u + ∑ u ∈ U₂ \ right.bag, α u) = c.1) ∧
          wt = a₁ + a₂)
          (if hc₂ : j.1 - c₁.1 ≤ nR then
            if c.1 < d then
              Fin.foldl (c.1 + 1) (fun acc' (i : Fin (c.1 + 1)) ↦
                optMin acc' (optAdd
                  (vckBudgetValueTable G w α d left S ⟨c₁.1, by omega⟩ ⟨i.1, by omega⟩)
                  (vckBudgetValueTable G w α d right S ⟨j.1 - c₁.1, Nat.lt_succ_of_le hc₂⟩
                    ⟨c.1 - i.1, by omega⟩))) none
            else
              let sufR := sufMin d
                (vckBudgetValueTable G w α d right S ⟨j.1 - c₁.1, Nat.lt_succ_of_le hc₂⟩)
              Fin.foldl (d + 1) (fun acc' (i : Fin (d + 1)) ↦
                optMin acc' (optAdd
                  (vckBudgetValueTable G w α d left S ⟨c₁.1, by omega⟩ i)
                  (sufR ⟨d - i.1, by omega⟩))) none
          else none) := by
      intro c₁
      split_ifs with hc₂ hcd
      · refine (isOptMin_foldl_fin (k := c.1 + 1) _ _ fun i ↦
          (ihL hL S hS ⟨c₁.1, by omega⟩ ⟨i.1, by omega⟩).optAdd
            (ihR hR S (hbag ▸ hS) ⟨j.1 - c₁.1, Nat.lt_succ_of_le hc₂⟩
              ⟨c.1 - i.1, by omega⟩)).congr fun wt ↦ ?_
        constructor
        · rintro ⟨i, a₁, a₂, ⟨U₁, hU₁, hU₁b, hU₁c, hU₁v, rfl⟩,
            ⟨U₂, hU₂, hU₂b, hU₂c, hU₂v, rfl⟩, rfl⟩
          exact ⟨hc₂, _, _, ⟨U₁, hU₁, hU₁b, hU₁c, rfl, U₂, hU₂, hU₂b, hU₂c, rfl,
            by dsimp only at *; omega⟩, rfl⟩
        · rintro ⟨_, a₁, a₂, ⟨U₁, hU₁, hU₁b, hU₁c, rfl, U₂, hU₂, hU₂b, hU₂c, rfl, hsum⟩, rfl⟩
          exact ⟨⟨∑ u ∈ U₁ \ left.bag, α u, by omega⟩, _, _,
            ⟨U₁, hU₁, hU₁b, hU₁c, by dsimp only at *; omega, rfl⟩,
            ⟨U₂, hU₂, hU₂b, hU₂c, by dsimp only at *; omega, rfl⟩, rfl⟩
      · refine (isOptMin_foldl_fin (k := d + 1) _ _ fun i ↦
          (ihL hL S hS ⟨c₁.1, by omega⟩ i).optAdd
            (isOptMin_sufMin _ _ (ihR hR S (hbag ▸ hS) ⟨j.1 - c₁.1, Nat.lt_succ_of_le hc₂⟩)
              ⟨d - i.1, by omega⟩)).congr fun wt ↦ ?_
        constructor
        · rintro ⟨i, a₁, a₂, ⟨U₁, hU₁, hU₁b, hU₁c, hU₁v, rfl⟩,
            ⟨m, hm, U₂, hU₂, hU₂b, hU₂c, hU₂v, rfl⟩, rfl⟩
          exact ⟨hc₂, _, _, ⟨U₁, hU₁, hU₁b, hU₁c, rfl, U₂, hU₂, hU₂b, hU₂c, rfl,
            by dsimp only at *; omega⟩, rfl⟩
        · rintro ⟨_, a₁, a₂, ⟨U₁, hU₁, hU₁b, hU₁c, rfl, U₂, hU₂, hU₂b, hU₂c, rfl, hsum⟩, rfl⟩
          exact ⟨⟨min d (∑ u ∈ U₁ \ left.bag, α u), Nat.lt_succ_of_le (min_le_left _ _)⟩, _, _,
            ⟨U₁, hU₁, hU₁b, hU₁c, rfl, rfl⟩,
            ⟨⟨min d (∑ u ∈ U₂ \ right.bag, α u), Nat.lt_succ_of_le (min_le_left _ _)⟩,
              by dsimp only at *; omega, U₂, hU₂, hU₂b, hU₂c, rfl, rfl⟩, rfl⟩
      · exact isOptMin_false.congr fun _ ↦ ⟨False.elim, fun h ↦ hc₂ h.1⟩
    refine (isOptMin_foldl_fin (k := min j.1 nL + 1) _ _ houter).congr fun wt ↦ ?_
    constructor
    · rintro ⟨c₁, hc₂, a₁, a₂, ⟨U₁, hU₁, hU₁b, hU₁c, rfl, U₂, hU₂, hU₂b, hU₂c, rfl, hsum⟩, rfl⟩
      obtain ⟨hUb, hUs, hUdisj⟩ := join_inter_bag_eq hbag hdisj hU₁.1 hU₂.1 (hU₁b.trans hU₂b.symm)
      refine ⟨U₁ ∪ U₂, isSubgraphVC_join_union hbag hno hU₁ hU₂, hUb.trans hU₁b, ?_, ?_, ?_⟩
      · rw [hUs, Finset.card_union_of_disjoint hUdisj, hU₁c, hU₂c]; omega
      · rw [hUs, Finset.sum_union hUdisj]; exact hsum
      · rw [hUs, Finset.sum_union hUdisj]
    · rintro ⟨U, hU, hUb, hUc, hUv, hUw⟩
      obtain ⟨hU₁, hU₂⟩ := isSubgraphVC_join_mp hU
      have hU₁b : (U ∩ left.subtreeVerts) ∩ left.bag = S := by
        rw [Finset.inter_assoc, Finset.inter_eq_right.mpr left.bag_subset_subtreeVerts, hUb]
      have hU₂b : (U ∩ right.subtreeVerts) ∩ right.bag = S := by
        rw [Finset.inter_assoc,
          Finset.inter_eq_right.mpr right.bag_subset_subtreeVerts, ← hbag, hUb]
      have hUs : U \ left.bag =
          ((U ∩ left.subtreeVerts) \ left.bag) ∪ ((U ∩ right.subtreeVerts) \ right.bag) := by
        have hUe : U = (U ∩ left.subtreeVerts) ∪ (U ∩ right.subtreeVerts) := by
          rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hU.1]
        conv_lhs => rw [hUe]
        rw [Finset.union_sdiff_distrib, hbag]
      have hUdisj : Disjoint ((U ∩ left.subtreeVerts) \ left.bag)
          ((U ∩ right.subtreeVerts) \ right.bag) :=
        (disjoint_sdiff_join hdisj).mono
          (Finset.sdiff_subset_sdiff Finset.inter_subset_right le_rfl)
          (Finset.sdiff_subset_sdiff Finset.inter_subset_right le_rfl)
      have hcard_sum : ((U ∩ left.subtreeVerts) \ left.bag).card +
          ((U ∩ right.subtreeVerts) \ right.bag).card = j.1 := by
        rw [← Finset.card_union_of_disjoint hUdisj, ← hUs, hUc]
      have hleL : ((U ∩ left.subtreeVerts) \ left.bag).card ≤ nL :=
        Finset.card_le_card (Finset.sdiff_subset_sdiff Finset.inter_subset_right le_rfl)
      have hleR : ((U ∩ right.subtreeVerts) \ right.bag).card ≤ nR :=
        Finset.card_le_card (Finset.sdiff_subset_sdiff Finset.inter_subset_right le_rfl)
      rw [hUs, Finset.sum_union hUdisj] at hUv hUw
      exact ⟨⟨((U ∩ left.subtreeVerts) \ left.bag).card, by omega⟩, by dsimp only; omega,
        ∑ u ∈ (U ∩ left.subtreeVerts) \ left.bag, w u,
        ∑ u ∈ (U ∩ right.subtreeVerts) \ right.bag, w u,
        ⟨U ∩ left.subtreeVerts, hU₁, hU₁b, rfl, rfl, U ∩ right.subtreeVerts, hU₂, hU₂b,
          by dsimp only; omega, rfl, hUv⟩, hUw.symm⟩

/-- Combined dual DP solver for `\vcknapsackbudget` with cardinality budget `k`. Note that if
`d > ∑ v, α v` no vertex subset achieves value `d`, so the DP always runs with parameter
`M = min s (min d (∑ v, α v)) + 1 ≤ min s (∑ v, α v) + 1`. -/
@[expose] def vckBudgetTreeDPSolve [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (N : G.NiceTreeDecomposition) (w α : V → ℕ) (s d k : ℕ) : Bool :=
  if ∑ v : V, α v < d then false
  else if s ≤ d then
    (List.finRange ((N.tree.subtreeVerts \ N.tree.bag).card + 1)).any fun j ↦
      decide (j.1 ≤ k) &&
        (List.finRange (s + 1)).any fun b ↦
          match vckBudgetWeightTable G w α s N.tree ∅ j b with
          | some val => decide (d ≤ val)
          | none => false
  else
    (List.finRange ((N.tree.subtreeVerts \ N.tree.bag).card + 1)).any fun j ↦
      decide (j.1 ≤ k) &&
        match vckBudgetValueTable G w α d N.tree ∅ j ⟨d, Nat.lt_succ_self d⟩ with
        | some wt => decide (wt ≤ s)
        | none => false

/-- Exact soundness and completeness of `vckBudgetTreeDPSolve`
(Corollary `\label{tree-pseudo-poly}`). -/
theorem vckBudgetTreeDPSolve_eq_true_iff [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (N : G.NiceTreeDecomposition) (w α : V → ℕ) (s d k : ℕ) :
    vckBudgetTreeDPSolve G N w α s d k = true ↔ ∃ U : Finset V, IsVCKBudgetSol G w α s d k U := by
  unfold vckBudgetTreeDPSolve
  split_ifs with htot hsd
  · simp only [false_iff, not_exists]
    rintro U ⟨_, _, _, hUv⟩
    have hle : ∑ u ∈ U, α u ≤ ∑ v : V, α v :=
      Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
    omega
  · simp only [List.any_eq_true, List.mem_finRange, Bool.and_eq_true, decide_eq_true_eq, true_and]
    have hspec := fun j b ↦
      vckBudgetWeightTable_spec w α s (subtreeValid_of_niceTree N) ∅ (by simp [N.bag_root]) j b
    constructor
    · rintro ⟨j, hjk, b, hb⟩
      cases heq : vckBudgetWeightTable G w α s N.tree ∅ j b with
      | none => simp [heq] at hb
      | some val =>
        simp only [heq, decide_eq_true_eq] at hb
        have h := hspec j b; rw [heq] at h
        obtain ⟨U, hU, _, hUc, hUw, hUv⟩ := h.1
        have hUc' : U.card = j.1 := by simpa [N.bag_root] using hUc
        rw [N.bag_root, Finset.sdiff_empty] at hUw hUv
        exact ⟨U, (isSubgraphVC_root_iff N).mp hU, hUc' ▸ hjk, hUw.le.trans (Nat.le_of_lt_succ b.2),
          hUv ▸ hb⟩
    · rintro ⟨U, hU, hUk, hUw, hUv⟩
      have hcard_lt : U.card < (N.tree.subtreeVerts \ N.tree.bag).card + 1 := by
        rw [N.bag_root, Finset.sdiff_empty,
          Finset.eq_univ_iff_forall.mpr N.exists_mem_bag, Finset.card_univ]
        exact Nat.lt_succ_of_le (Finset.card_le_univ U)
      let j : Fin ((N.tree.subtreeVerts \ N.tree.bag).card + 1) := ⟨U.card, hcard_lt⟩
      let b : Fin (s + 1) := ⟨∑ u ∈ U, w u, Nat.lt_succ_of_le hUw⟩
      obtain ⟨val, hval, hdval⟩ := (isOptMax_ge_iff (hspec j b) d).mp ⟨∑ u ∈ U, α u,
        ⟨U, (isSubgraphVC_root_iff N).mpr hU, by simp [N.bag_root], by simp [N.bag_root, j],
          by simp [N.bag_root, b], by simp [N.bag_root]⟩, hUv⟩
      exact ⟨j, hUk, b, by simp [hval, hdval]⟩
  · simp only [List.any_eq_true, List.mem_finRange, Bool.and_eq_true, decide_eq_true_eq, true_and]
    have hspec := fun j ↦
      vckBudgetValueTable_spec w α d (subtreeValid_of_niceTree N) ∅ (by simp [N.bag_root]) j
        ⟨d, Nat.lt_succ_self d⟩
    constructor
    · rintro ⟨j, hjk, hj⟩
      cases heq : vckBudgetValueTable G w α d N.tree ∅ j ⟨d, Nat.lt_succ_self d⟩ with
      | none => simp [heq] at hj
      | some wt =>
        simp only [heq, decide_eq_true_eq] at hj
        have h := hspec j; rw [heq] at h
        obtain ⟨U, hU, _, hUc, hUv, hUw⟩ := h.1
        have hUc' : U.card = j.1 := by simpa [N.bag_root] using hUc
        rw [N.bag_root, Finset.sdiff_empty] at hUv hUw
        exact ⟨U, (isSubgraphVC_root_iff N).mp hU, hUc' ▸ hjk, hUw ▸ hj,
          by dsimp only at hUv; omega⟩
    · rintro ⟨U, hU, hUk, hUw, hUv⟩
      have hcard_lt : U.card < (N.tree.subtreeVerts \ N.tree.bag).card + 1 := by
        rw [N.bag_root, Finset.sdiff_empty,
          Finset.eq_univ_iff_forall.mpr N.exists_mem_bag, Finset.card_univ]
        exact Nat.lt_succ_of_le (Finset.card_le_univ U)
      let j : Fin ((N.tree.subtreeVerts \ N.tree.bag).card + 1) := ⟨U.card, hcard_lt⟩
      obtain ⟨wt, hwt, hwts⟩ := (isOptMin_le_iff (hspec j) s).mp ⟨∑ u ∈ U, w u,
        ⟨U, (isSubgraphVC_root_iff N).mpr hU, by simp [N.bag_root], by simp [N.bag_root, j],
          by simp [N.bag_root, min_eq_left hUv], by simp [N.bag_root]⟩, hUw⟩
      exact ⟨j, hUk, by simp [hwt, hwts]⟩

/-- Bottom-up operation count for `vckBudgetWeightTable` / `vckBudgetValueTable` using subtree-size
join amortization. -/
@[expose] def vckBudgetDPOps (M : ℕ) : NiceTree V → ℕ
  | .leaf => M
  | .introduce v child =>
    vckBudgetDPOps M child +
      2 ^ (insert v child.bag).card * ((insert v child.bag).card + 1) *
        ((child.subtreeVerts \ child.bag).card + 1) * M
  | .forget v child =>
    vckBudgetDPOps M child +
      2 ^ (child.bag.erase v).card * ((child.subtreeVerts \ child.bag.erase v).card + 1) * (2 * M)
  | .join left right =>
    vckBudgetDPOps M left + vckBudgetDPOps M right +
      2 ^ left.bag.card *
        (((left.subtreeVerts \ left.bag).card + 1) * ((right.subtreeVerts \ right.bag).card + 1)) *
        (2 * M * M)

/-- Amortized operation bound for `vckBudgetDPOps` on any `LocalValid` nice tree of width `≤ tw`:
join nodes contribute `joinCardPairs T ≤ n^2` quadratic cardinality pairs plus linear overhead. -/
theorem vckBudgetDPOps_le [Fintype V] (M : ℕ) (hM : 1 ≤ M) {T : NiceTree V} (hloc : T.LocalValid)
    {B : ℕ} (hB : T.maxBagCard ≤ B) :
    vckBudgetDPOps M T ≤
      T.size * (2 ^ B * (B + 3) * (Fintype.card V + 1) * (2 * M * M)) +
        2 ^ B * (joinCardPairs T) * (2 * M * M) := by
  have hleV : ∀ A : NiceTree V, (A.subtreeVerts \ A.bag).card ≤ Fintype.card V := fun A ↦
    Finset.card_le_univ _
  induction T with
  | leaf =>
    simp only [vckBudgetDPOps, size_leaf, joinCardPairs, mul_zero, one_mul]
    have h1 : 1 ≤ 2 ^ B * (B + 3) * (Fintype.card V + 1) * (2 * M) :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.two_pow_pos B) (by omega)) (by omega)) (by omega)
    calc M = 1 * M := (one_mul M).symm
      _ ≤ 2 ^ B * (B + 3) * (Fintype.card V + 1) * (2 * M) * M := Nat.mul_le_mul_right M h1
      _ = _ := by ring
  | introduce v child ih =>
    have hc1 : (insert v child.bag).card ≤ B := (le_max_left _ _).trans hB
    have hc2 : child.maxBagCard ≤ B := (le_max_right _ _).trans hB
    have hih := ih hloc.2 hc2
    have hpow : 2 ^ (insert v child.bag).card ≤ 2 ^ B := Nat.pow_le_pow_right (by omega) hc1
    have hv1 := hleV child
    simp only [vckBudgetDPOps, size_introduce, joinCardPairs]
    have hnode : 2 ^ (insert v child.bag).card * ((insert v child.bag).card + 1) *
        ((child.subtreeVerts \ child.bag).card + 1) * M ≤
        2 ^ B * (B + 3) * (Fintype.card V + 1) * (2 * M * M) := by
      have ha : 2 ^ (insert v child.bag).card * ((insert v child.bag).card + 1) ≤
          2 ^ B * (B + 3) := Nat.mul_le_mul hpow (by omega)
      have hb : ((child.subtreeVerts \ child.bag).card + 1) * M ≤
          (Fintype.card V + 1) * (2 * M * M) :=
        Nat.mul_le_mul (by omega) (by nlinarith)
      calc 2 ^ (insert v child.bag).card * ((insert v child.bag).card + 1) *
            ((child.subtreeVerts \ child.bag).card + 1) * M
          = (2 ^ (insert v child.bag).card * ((insert v child.bag).card + 1)) *
              (((child.subtreeVerts \ child.bag).card + 1) * M) := by ring
        _ ≤ (2 ^ B * (B + 3)) * ((Fintype.card V + 1) * (2 * M * M)) := Nat.mul_le_mul ha hb
        _ = 2 ^ B * (B + 3) * (Fintype.card V + 1) * (2 * M * M) := by ring
    linarith
  | forget v child ih =>
    have hc1 : (child.bag.erase v).card ≤ B := (le_max_left _ _).trans hB
    have hc2 : child.maxBagCard ≤ B := (le_max_right _ _).trans hB
    have hih := ih hloc.2 hc2
    have hpow : 2 ^ (child.bag.erase v).card ≤ 2 ^ B := Nat.pow_le_pow_right (by omega) hc1
    have hv1 : (child.subtreeVerts \ child.bag.erase v).card ≤ Fintype.card V :=
      Finset.card_le_univ _
    simp only [vckBudgetDPOps, size_forget, joinCardPairs]
    have hnode : 2 ^ (child.bag.erase v).card *
        ((child.subtreeVerts \ child.bag.erase v).card + 1) * (2 * M) ≤
        2 ^ B * (B + 3) * (Fintype.card V + 1) * (2 * M * M) := by
      have ha : 2 ^ (child.bag.erase v).card ≤ 2 ^ B * (B + 3) := by
        calc 2 ^ (child.bag.erase v).card ≤ 2 ^ B := hpow
          _ ≤ 2 ^ B * (B + 3) := Nat.le_mul_of_pos_right _ (by omega)
      have hb : ((child.subtreeVerts \ child.bag.erase v).card + 1) * (2 * M) ≤
          (Fintype.card V + 1) * (2 * M * M) :=
        Nat.mul_le_mul (by omega) (by nlinarith)
      calc 2 ^ (child.bag.erase v).card *
              ((child.subtreeVerts \ child.bag.erase v).card + 1) * (2 * M)
          = 2 ^ (child.bag.erase v).card *
              (((child.subtreeVerts \ child.bag.erase v).card + 1) * (2 * M)) := by ring
        _ ≤ (2 ^ B * (B + 3)) * ((Fintype.card V + 1) * (2 * M * M)) := Nat.mul_le_mul ha hb
        _ = 2 ^ B * (B + 3) * (Fintype.card V + 1) * (2 * M * M) := by ring
    linarith
  | join left right ihL ihR =>
    obtain ⟨_, _, hlocL, hlocR⟩ := hloc
    have hBb : left.bag.card ≤ B := (le_max_left _ _).trans hB
    have hBL : left.maxBagCard ≤ B := ((le_max_left _ _).trans (le_max_right _ _)).trans hB
    have hBR : right.maxBagCard ≤ B := ((le_max_right _ _).trans (le_max_right _ _)).trans hB
    have h1 := ihL hlocL hBL
    have h2 := ihR hlocR hBR
    have hpow : 2 ^ left.bag.card ≤ 2 ^ B := Nat.pow_le_pow_right (by omega) hBb
    have hL := hleV left
    have hR := hleV right
    simp only [vckBudgetDPOps, size_join, joinCardPairs]
    set a := (left.subtreeVerts \ left.bag).card
    set b := (right.subtreeVerts \ right.bag).card
    have hnode : 2 ^ left.bag.card * ((a + 1) * (b + 1)) * (2 * M * M) ≤
        2 ^ B * (B + 3) * (Fintype.card V + 1) * (2 * M * M) +
          2 ^ B * (a * b) * (2 * M * M) := by
      have hab : (a + 1) * (b + 1) ≤ a * b + 3 * (Fintype.card V + 1) := by nlinarith
      have hmul : 2 ^ left.bag.card * ((a + 1) * (b + 1)) * (2 * M * M) ≤
          2 ^ B * (a * b + 3 * (Fintype.card V + 1)) * (2 * M * M) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul hpow hab)
      have h3 : 2 ^ B * (3 * (Fintype.card V + 1)) * (2 * M * M) ≤
          2 ^ B * (B + 3) * (Fintype.card V + 1) * (2 * M * M) := by
        have : 3 ≤ B + 3 := by omega
        calc 2 ^ B * (3 * (Fintype.card V + 1)) * (2 * M * M)
            = 2 ^ B * 3 * (Fintype.card V + 1) * (2 * M * M) := by ring
          _ ≤ 2 ^ B * (B + 3) * (Fintype.card V + 1) * (2 * M * M) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
              (Nat.mul_le_mul_left _ this))
      nlinarith
    nlinarith

/-- **Corollary**: On any finite tree `G`, `\vcknapsackbudget` is
decided in `O((|V| + 1)^2 · (min{s, α(V)} + 1)^2)` operations. -/
theorem vckBudget_tree_algorithm [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsTree) (w α : V → ℕ) (s d k : ℕ) :
    ∃ N : G.NiceTreeDecomposition,
      N.width ≤ 1 ∧
      (vckBudgetTreeDPSolve G N w α s d k = true ↔
        ∃ U : Finset V, IsVCKBudgetSol G w α s d k U) ∧
      vckBudgetDPOps (min s (min d (∑ v : V, α v)) + 1) N.tree ≤
        328 * (Fintype.card V + 1) ^ 2 * (min s (∑ v : V, α v) + 1) ^ 2 := by
  obtain ⟨_, D, hD⟩ := exists_width_eq_treewidth (G := G)
  obtain ⟨N, hNw, hNs⟩ := D.exists_niceTreeDecomposition
  rw [hD] at hNw hNs
  have htw : G.treewidth ≤ 1 := hG.treewidth_le_one
  have hmax : N.tree.maxBagCard ≤ 2 := (N.width_le_iff).mp (hNw.trans htw)
  have hNsz : N.tree.size ≤ 8 * (Fintype.card V + 1) := by
    refine hNs.trans (Nat.mul_le_mul_right _ (by omega))
  set M := min s (min d (∑ v : V, α v)) + 1
  set M₀ := min s (∑ v : V, α v) + 1
  have hMM₀ : M ≤ M₀ := by dsimp [M, M₀]; omega
  have hjp : joinCardPairs N.tree ≤ (Fintype.card V + 1) ^ 2 := by
    obtain ⟨hsub, hcard⟩ := joinCardPairs_le_sq N.localValid
    have h1 : joinCardPairs N.tree ≤ ((N.tree.subtreeVerts \ N.tree.bag).card) ^ 2 := by
      rw [← hcard]
      calc (joinPairSet N.tree).card
          ≤ ((N.tree.subtreeVerts \ N.tree.bag) ×ˢ (N.tree.subtreeVerts \ N.tree.bag)).card :=
            Finset.card_le_card hsub
        _ = (N.tree.subtreeVerts \ N.tree.bag).card ^ 2 := by rw [Finset.card_product, sq]
    have h2 : (N.tree.subtreeVerts \ N.tree.bag).card ≤ Fintype.card V + 1 :=
      (Finset.card_le_univ _).trans (Nat.le_succ _)
    exact h1.trans (Nat.pow_le_pow_left h2 2)
  refine ⟨N, hNw.trans htw, vckBudgetTreeDPSolve_eq_true_iff N w α s d k, ?_⟩
  have hbase := vckBudgetDPOps_le M (by omega) N.localValid hmax
  have hpow : 2 ^ 2 = 4 := by norm_num
  rw [hpow] at hbase
  have hM2 : M * M ≤ M₀ * M₀ := Nat.mul_le_mul hMM₀ hMM₀
  calc vckBudgetDPOps M N.tree
      ≤ N.tree.size * (4 * (2 + 3) * (Fintype.card V + 1) * (2 * M * M)) +
          4 * joinCardPairs N.tree * (2 * M * M) := hbase
    _ ≤ (8 * (Fintype.card V + 1)) * (20 * (Fintype.card V + 1) * (2 * M₀ * M₀)) +
          4 * (Fintype.card V + 1) ^ 2 * (2 * M₀ * M₀) := by
        refine Nat.add_le_add ?_ ?_
        · exact Nat.mul_le_mul hNsz (Nat.mul_le_mul_left _ (by nlinarith))
        · exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hjp) (by nlinarith)
    _ = 328 * (Fintype.card V + 1) ^ 2 * M₀ ^ 2 := by ring

end VCKBudgetTreeDP


end Papers.arxiv_2406_01057
