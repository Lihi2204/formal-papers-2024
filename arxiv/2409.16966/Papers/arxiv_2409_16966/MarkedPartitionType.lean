module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Brindle, "Combinatorial
   interpretation of the Schlesinger–Zudilin stuffle product", arXiv:2409.16966,
   https://arxiv.org/abs/2409.16966, DOI: https://doi.org/10.1016/j.jcta.2025.106103. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2409_16966/README.md.
-/

public import Papers.arxiv_2409_16966.MarkedPartitions

/-!
# Marked Partition Conjugation Duality and Block-Counting Cardinality

This module proves that conjugation on `MarkedPartition` corresponds to Schlesinger–Zudilin
duality $\tau$ on word types, defines the type fibers $\mathcal{MP}_W$, and establishes the exact
finite partition-block binomial formula for $\#\{\widehat{p} \in \mathcal{MP}_W \mid |\widehat{p}|
= N\}$, in Lean with standard axioms.

## Main declarations

- `Papers.arxiv_2409_16966.rowMarkType_conjugate`,
  `Papers.arxiv_2409_16966.colMarkType_conjugate`,
  `Papers.arxiv_2409_16966.mpType_conjugate`:
  conjugation reverses row/column marking types and applies the duality involution $\tau$ to the
  word type $W(\widehat{p})$.
- `Papers.arxiv_2409_16966.markedPartitionsOfType`,
  `Papers.arxiv_2409_16966.partitionBlockTuples`,
  `Papers.arxiv_2409_16966.nextBlockWidth`,
  `Papers.arxiv_2409_16966.finite_markedPartitionsOfType_size`,
  `Papers.arxiv_2409_16966.card_markedPartitionsOfType_size`:
  the type fiber $\mathcal{MP}_W$ and the exact finite partition-block binomial formula for the
  number of marked partitions of word type $W$ and size $N$.

## Source correspondence

Corresponds to `Brindle_Rev2_Paper.tex` (`arXiv:2409.16966v2`,
Section 1):
- Section 1 marking-type prose (`rowMarkType_conjugate`, `colMarkType_conjugate`,
  `mpType_conjugate`)
- Definition 1.3 & Proposition 1.4 (`markedPartitionsOfType`, `card_markedPartitionsOfType_size`)

## Formalization Notes

None in the results formalized in this module.
-/

@[expose] public section

namespace Papers.arxiv_2409_16966

open SchlesingerZudilin

/-! ### Conjugation vs. Word Duality -/

private def addWidthBlock (h : ℕ) (b : HorizontalBlock) : HorizontalBlock where
  len := h + b.len
  height := b.height
  rowMarks := b.rowMarks
  len_pos := Nat.add_pos_right h b.len_pos
  height_pos := b.height_pos
  rowMarks_lt := b.rowMarks_lt
  bottom_mem := b.bottom_mem

private lemma colLen_markedPartitionOfBlocks (d : MarkedPartitionBlockData) (j : ℕ) :
    (markedPartitionOfBlocks d).diagram.colLen j =
      ((d.blocks.filter fun b ↦ j < b.len).map HorizontalBlock.height).sum := by
  let μ := (markedPartitionOfBlocks d).diagram
  have hrl : μ.rowLens = blocksRowLens d.blocks :=
    YoungDiagram.rowLens_ofRowLens_eq_self (hw := blocksRowLens_sortedGE d.chain_len)
      (blocksRowLens_pos d.blocks)
  have hcard : μ.colLen j = ((μ.rowLens : Multiset ℕ).filter (j < ·)).card := by
    rw [YoungDiagram.card_filter_coe_rowLens]
    have hsub : (Finset.range (μ.colLen 0)).filter (fun i ↦ j < μ.rowLen i) =
        Finset.range (μ.colLen j) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, ← YoungDiagram.mem_iff_lt_rowLen,
        ← YoungDiagram.mem_iff_lt_colLen]
      exact ⟨And.right, fun hij ↦ ⟨μ.up_left_mem le_rfl (Nat.zero_le j) hij, hij⟩⟩
    rw [hsub, Finset.card_range]
  change μ.colLen j = _
  rw [hcard, hrl, Multiset.filter_coe, Multiset.coe_card]
  clear μ hrl hcard
  induction d.blocks with
  | nil => simp
  | cons b bs ih =>
    rw [blocksRowLens_cons, List.filter_append, List.length_append, ih, List.filter_cons]
    by_cases hj : j < b.len <;> simp [hj]

private lemma cutColMarks_corner {b : HorizontalBlock} {bs : List HorizontalBlock} {C : Finset ℕ}
    (hch : (b :: bs).IsChain (fun b₁ b₂ ↦ b₂.len < b₁.len))
    (hC_cor : ∀ b' ∈ b :: bs, b'.len - 1 ∈ C) :
    ∀ b' ∈ bs, b'.len - 1 ∈ C.filter (· < blocksTopWidth bs) := by
  intro b' hb'
  refine Finset.mem_filter.mpr ⟨hC_cor b' (List.mem_cons_of_mem b hb'), ?_⟩
  cases bs with
  | nil => cases hb'
  | cons b₂ bs' =>
    rcases List.mem_cons.mp hb' with rfl | hb''
    · exact Nat.sub_lt b'.len_pos Nat.one_pos
    · have hpw := (isChain_len_iff_pairwise (b₂ :: bs')).mp hch.tail
      exact lt_of_lt_of_le (Nat.sub_lt b'.len_pos Nat.one_pos)
        (le_of_lt ((List.pairwise_cons.mp hpw).1 b' hb''))

private lemma transpose_blocks_decomp (b : HorizontalBlock) (bs : List HorizontalBlock)
    (C : Finset ℕ) (hch : (b :: bs).IsChain (fun b₁ b₂ ↦ b₂.len < b₁.len))
    (hC_lt : ∀ j ∈ C, j < b.len)
    (hC_cor : ∀ b' ∈ b :: bs, b'.len - 1 ∈ C) :
    let d : MarkedPartitionBlockData := ⟨b :: bs, C, hch, hC_lt, hC_cor⟩
    let d' : MarkedPartitionBlockData :=
      ⟨bs, C.filter (· < blocksTopWidth bs), hch.tail,
        fun _ hj ↦ (Finset.mem_filter.mp hj).2, cutColMarks_corner hch hC_cor⟩
    let m' := blocksTopWidth bs
    have hm'_lt : m' < b.len := blocksTopWidth_lt_of_chain hch
    let b_bot : HorizontalBlock :=
      { len := b.height
        height := b.len - m'
        rowMarks := (unshiftFinset m' C).filter (· < b.len - m')
        len_pos := b.height_pos
        height_pos := Nat.sub_pos_of_lt hm'_lt
        rowMarks_lt := fun _ hr ↦ (Finset.mem_filter.mp hr).2
        bottom_mem := Finset.mem_filter.mpr ⟨mem_unshiftFinset.mpr (by
          rw [show m' + (b.len - m' - 1) = b.len - 1 by omega]
          exact hC_cor b List.mem_cons_self), by omega⟩ }
    toHorizontalBlocks (conjugateMarkedPartition (markedPartitionOfBlocks d)) =
      (toHorizontalBlocks (conjugateMarkedPartition (markedPartitionOfBlocks d'))).map
        (addWidthBlock b.height) ++ [b_bot] := by
  intro d d' m' hm'_lt b_bot
  let q := conjugateMarkedPartition (markedPartitionOfBlocks d)
  let q' := conjugateMarkedPartition (markedPartitionOfBlocks d')
  let targetBlocks := (toHorizontalBlocks q').map (addWidthBlock b.height) ++ [b_bot]
  have hch_target : targetBlocks.IsChain (fun b₁ b₂ ↦ b₂.len < b₁.len) := by
    rw [isChain_len_iff_pairwise]
    have hpw' := (isChain_len_iff_pairwise _).mp (chain_len_toHorizontalBlocks q')
    rw [List.pairwise_append]
    refine ⟨List.Pairwise.map (addWidthBlock b.height)
        (fun x y hxy ↦ Nat.add_lt_add_left hxy b.height) hpw',
      List.pairwise_singleton _ _, fun x hx y hy ↦ ?_⟩
    rw [List.mem_singleton] at hy; subst hy
    rcases List.mem_map.mp hx with ⟨x₀, _, rfl⟩
    exact Nat.lt_add_of_pos_right x₀.len_pos
  have hheight_q' : blocksHeight (toHorizontalBlocks q') = m' := by
    rw [blocksHeight_toHorizontalBlocks, conjugateMarkedPartition_diagram,
      YoungDiagram.colLen_transpose, ← blocksTopWidth_toHorizontalBlocks,
      toHorizontalBlocks_markedPartitionOfBlocks]
  have hrl_eq : blocksRowLens targetBlocks = q.diagram.rowLens := by
    have hlen_q : q.diagram.rowLens.length = b.len := by
      rw [YoungDiagram.length_rowLens, conjugateMarkedPartition_diagram,
        YoungDiagram.colLen_transpose, ← blocksTopWidth_toHorizontalBlocks,
        toHorizontalBlocks_markedPartitionOfBlocks]; rfl
    have hlen_q' : q'.diagram.rowLens.length = m' := by
      rw [YoungDiagram.length_rowLens, conjugateMarkedPartition_diagram,
        YoungDiagram.colLen_transpose, ← blocksTopWidth_toHorizontalBlocks,
        toHorizontalBlocks_markedPartitionOfBlocks]
    have hmap_rl : blocksRowLens ((toHorizontalBlocks q').map (addWidthBlock b.height)) =
        q'.diagram.rowLens.map (b.height + ·) := by
      rw [← blocksRowLens_toHorizontalBlocks]
      induction toHorizontalBlocks q' with
      | nil => rfl
      | cons x xs ih => simp [addWidthBlock, List.map_replicate, ih]
    have hexpand : blocksRowLens targetBlocks =
        q'.diagram.rowLens.map (b.height + ·) ++ List.replicate (b.len - m') b.height := by
      rw [blocksRowLens_append, hmap_rl, blocksRowLens_cons, blocksRowLens_nil, List.append_nil]
    rw [hexpand]
    refine List.ext_getElem (by simp [hlen_q', hlen_q, Nat.add_sub_of_le (le_of_lt hm'_lt)])
      fun j hj₁ hj₂ ↦ ?_
    have hrhs : q.diagram.rowLens[j]'hj₂ =
        ((d.blocks.filter fun x ↦ j < x.len).map HorizontalBlock.height).sum := by
      rw [YoungDiagram.get_rowLens, conjugateMarkedPartition_diagram,
        YoungDiagram.rowLen_transpose, colLen_markedPartitionOfBlocks]
    rw [hrhs]
    by_cases hj_m : j < m'
    · rw [List.getElem_append_left (by simp [hlen_q', hj_m]), List.getElem_map,
        YoungDiagram.get_rowLens, conjugateMarkedPartition_diagram,
        YoungDiagram.rowLen_transpose, colLen_markedPartitionOfBlocks]
      simp [d, d', show j < b.len by omega]
    · rw [List.getElem_append_right (by simp [hlen_q']; omega), List.getElem_replicate]
      have hnone : bs.filter (fun x ↦ decide (j < x.len)) = [] := by
        refine List.filter_eq_nil_iff.mpr fun x hx ↦ ?_
        simp only [decide_eq_true_eq]
        intro hjx
        cases bs with
        | nil => cases hx
        | cons b₂ bs' =>
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact hj_m hjx
          · have hpw := (isChain_len_iff_pairwise (b₂ :: bs')).mp hch.tail
            exact hj_m (lt_trans hjx ((List.pairwise_cons.mp hpw).1 x hx'))
      simp [d, show j < b.len from by rwa [hlen_q] at hj₂, hnone]
  have hrm_eq : blocksGlobalRowMarks targetBlocks = q.rowMarks := by
    have hgm_map : ∀ xs : List HorizontalBlock,
        blocksGlobalRowMarks (xs.map (addWidthBlock b.height)) = blocksGlobalRowMarks xs := by
      intro xs; induction xs with
      | nil => rfl
      | cons x xs ih =>
        rw [List.map_cons, blocksGlobalRowMarks_cons, blocksGlobalRowMarks_cons, ih]; rfl
    have hgm_append : ∀ xs ys : List HorizontalBlock,
        blocksGlobalRowMarks (xs ++ ys) =
          blocksGlobalRowMarks xs ∪ shiftFinset (blocksHeight xs) (blocksGlobalRowMarks ys) := by
      intro xs ys; induction xs with
      | nil => simp
      | cons x xs ih =>
        rw [List.cons_append, blocksGlobalRowMarks_cons, blocksGlobalRowMarks_cons, ih,
          shiftFinset_union, shiftFinset_shiftFinset, blocksHeight_cons, Finset.union_assoc]
    have hheight_map : blocksHeight ((toHorizontalBlocks q').map (addWidthBlock b.height)) =
        m' := by
      rw [blocksHeight_map_of_height (f := addWidthBlock b.height) (fun _ ↦ rfl), hheight_q']
    rw [hgm_append, hgm_map, blocksGlobalRowMarks_toHorizontalBlocks, hheight_map,
      blocksGlobalRowMarks_cons, blocksGlobalRowMarks_nil, shiftFinset_empty, Finset.union_empty]
    change C.filter (· < m') ∪ shiftFinset m' ((unshiftFinset m' C).filter (· < b.len - m')) = C
    have hfilt_eq : (unshiftFinset m' C).filter (· < b.len - m') = unshiftFinset m' C :=
      Finset.filter_true_of_mem fun x hx ↦ by
        have := hC_lt (m' + x) (mem_unshiftFinset.mp hx); omega
    rw [hfilt_eq]
    exact filter_lt_union_shift_unshift m' C
  apply blocks_eq_of_rowLens_rowMarks (chain_len_toHorizontalBlocks q) hch_target
  · rw [blocksRowLens_toHorizontalBlocks, hrl_eq]
  · rw [blocksGlobalRowMarks_toHorizontalBlocks, hrm_eq]

/-- The row-marking type of the conjugate marked partition is the reversal of the column-marking
type of the original marked partition. -/
theorem rowMarkType_conjugate (p : MarkedPartition) :
    rowMarkType (conjugateMarkedPartition p) = (colMarkType p).reverse := by
  obtain ⟨d, rfl⟩ := markedPartitionBlocksEquiv.symm.surjective p
  change rowMarkType (conjugateMarkedPartition (markedPartitionOfBlocks d)) =
    (colMarkType (markedPartitionOfBlocks d)).reverse
  rcases d with ⟨bs, C, hch, hC_lt, hC_cor⟩
  induction bs generalizing C with
  | nil =>
    have hC : C = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦ Nat.not_lt_zero x (hC_lt x hx)
    subst hC
    have hemp : markedPartitionOfBlocks ⟨[], ∅, hch, hC_lt, hC_cor⟩ = ∅ := by
      refine MarkedPartition.ext ?_ rfl rfl
      ext ⟨i, j⟩
      simp [YoungDiagram.ofRowLens, YoungDiagram.cellsOfRowLens]
    simp [hemp]
  | cons b bs ih =>
    have hdecomp := transpose_blocks_decomp b bs C hch hC_lt hC_cor
    dsimp only at hdecomp
    rw [rowMarkType_def, hdecomp, List.map_append, List.map_map, List.map_singleton]
    have hcard_add : ((fun blk : HorizontalBlock ↦ blk.rowMarks.card) ∘ addWidthBlock b.height) =
        fun blk : HorizontalBlock ↦ blk.rowMarks.card := rfl
    rw [hcard_add, ← rowMarkType_def]
    have hih := ih (C.filter (· < blocksTopWidth bs)) hch.tail
      (fun _ hj ↦ (Finset.mem_filter.mp hj).2) (cutColMarks_corner hch hC_cor)
    rw [hih, colMarkType_def, toHorizontalBlocks_markedPartitionOfBlocks]
    change (colMarkCounts ({x ∈ C | x < blocksTopWidth bs}) bs).reverse ++
        [{x ∈ unshiftFinset (blocksTopWidth bs) C | x < b.len - blocksTopWidth bs}.card] =
      (colMarkCounts C (toHorizontalBlocks
        (markedPartitionOfBlocks ⟨b :: bs, C, hch, hC_lt, hC_cor⟩))).reverse
    rw [toHorizontalBlocks_markedPartitionOfBlocks, colMarkCounts_cons, List.reverse_cons]
    congr 1
    · congr 1
      clear hdecomp hih ih
      have haux : ∀ (bs' : List HorizontalBlock) (M : ℕ),
          blocksTopWidth bs' ≤ M →
          bs'.IsChain (fun b₁ b₂ ↦ b₂.len < b₁.len) →
          colMarkCounts (C.filter (· < M)) bs' = colMarkCounts C bs' := by
        intro bs' M hM hch'
        induction bs' with
        | nil => rfl
        | cons x xs ihx =>
          rw [colMarkCounts_cons, colMarkCounts_cons]
          have hxs_le : blocksTopWidth xs ≤ M :=
            le_trans (le_of_lt (blocksTopWidth_lt_of_chain hch')) hM
          congr 1
          · congr 1; ext j
            simp only [Finset.mem_filter]
            exact ⟨fun ⟨⟨hj, _⟩, h1, h2⟩ ↦ ⟨hj, h1, h2⟩,
              fun ⟨hj, h1, h2⟩ ↦ ⟨⟨hj, lt_of_lt_of_le h2 hM⟩, h1, h2⟩⟩
          · exact ihx hxs_le hch'.tail
      exact haux bs (blocksTopWidth bs) le_rfl hch.tail
    · congr 1
      have hbij : ((unshiftFinset (blocksTopWidth bs) C).filter
          (· < b.len - blocksTopWidth bs)).image (blocksTopWidth bs + ·) =
          C.filter (fun j ↦ blocksTopWidth bs ≤ j ∧ j < b.len) := by
        ext j
        simp only [Finset.mem_image, Finset.mem_filter, mem_unshiftFinset]
        refine ⟨?_, ?_⟩
        · rintro ⟨x, ⟨hx, hlt⟩, rfl⟩
          exact ⟨hx, by omega, by omega⟩
        · rintro ⟨hj, hle, hlt⟩
          exact ⟨j - blocksTopWidth bs, ⟨by rwa [Nat.add_sub_of_le hle], by omega⟩,
            Nat.add_sub_of_le hle⟩
      rw [← Finset.card_image_of_injective _ (fun _ _ h ↦ Nat.add_left_cancel h), hbij]

/-- The column-marking type of the conjugate marked partition is the reversal of the row-marking
type of the original marked partition. -/
theorem colMarkType_conjugate (p : MarkedPartition) :
    colMarkType (conjugateMarkedPartition p) = (rowMarkType p).reverse := by
  have h := congrArg List.reverse (rowMarkType_conjugate (conjugateMarkedPartition p))
  rwa [conjugateMarkedPartition_conjugateMarkedPartition, List.reverse_reverse, eq_comm] at h

/-- Conjugating a marked partition applies the Schlesinger–Zudilin duality involution $\tau$ to its
word type. -/
theorem mpType_conjugate (p : MarkedPartition) :
    mpType (conjugateMarkedPartition p) =
      (szDualWord ⟨mpType p, isAdmissibleSZWord_mpType p⟩).1 := by
  have hwb : mpWordBlocks (conjugateMarkedPartition p) = szDualBlocks (mpWordBlocks p) := by
    have hf : (szDualBlocks (mpWordBlocks p)).map (fun kz ↦ kz.1.val) =
        rowMarkType (conjugateMarkedPartition p) := by
      rw [szDualBlocks_def, List.map_map, List.map_reverse]
      have hfn : ((fun kz : ℕ+ × ℕ ↦ kz.1.val) ∘
          fun kz : ℕ+ × ℕ ↦ (⟨kz.2 + 1, Nat.succ_pos kz.2⟩, kz.1.val - 1)) =
          fun kz : ℕ+ × ℕ ↦ kz.2 + 1 := rfl
      rw [hfn, map_snd_succ_mpWordBlocks, rowMarkType_conjugate]
    have hs : (szDualBlocks (mpWordBlocks p)).map (fun kz ↦ kz.2 + 1) =
        colMarkType (conjugateMarkedPartition p) := by
      rw [szDualBlocks_def, List.map_map, List.map_reverse]
      have hfn : ((fun kz : ℕ+ × ℕ ↦ kz.2 + 1) ∘
          fun kz : ℕ+ × ℕ ↦ (⟨kz.2 + 1, Nat.succ_pos kz.2⟩, kz.1.val - 1)) =
          fun kz : ℕ+ × ℕ ↦ kz.1.val - 1 + 1 := rfl
      have hsub : (mpWordBlocks p).map (fun x ↦ x.1.val - 1 + 1) =
          (mpWordBlocks p).map (fun x ↦ x.1.val) :=
        List.map_congr_left fun x _ ↦ Nat.sub_add_cancel x.1.pos
      rw [hfn, hsub, map_fst_mpWordBlocks, colMarkType_conjugate]
    have hf' := (map_fst_mpWordBlocks (conjugateMarkedPartition p)).trans hf.symm
    have hs' := (map_snd_succ_mpWordBlocks (conjugateMarkedPartition p)).trans hs.symm
    have hlen : (mpWordBlocks (conjugateMarkedPartition p)).length =
        (szDualBlocks (mpWordBlocks p)).length := by
      have := congrArg List.length hf'; simpa using this
    refine List.ext_getElem hlen fun i h₁ h₂ ↦ ?_
    have hfi := congrArg (·[i]?) hf'
    simp only [List.getElem?_map, List.getElem?_eq_getElem h₁, List.getElem?_eq_getElem h₂,
      Option.map_some, Option.some.injEq] at hfi
    have hsi := congrArg (·[i]?) hs'
    simp only [List.getElem?_map, List.getElem?_eq_getElem h₁, List.getElem?_eq_getElem h₂,
      Option.map_some, Option.some.injEq] at hsi
    exact Prod.ext (PNat.eq hfi) (Nat.succ.inj hsi)
  have hsub : (⟨mpType p, isAdmissibleSZWord_mpType p⟩ : {w // IsAdmissibleSZWord w}) =
      szBlockEquiv (mpWordBlocks p) := rfl
  rw [hsub, szDualWord_szBlockEquiv, szBlockEquiv_apply, mpType_def, hwb]

/-! ### Marked Partitions of Fixed Type and Exact Partition-Block Cardinality -/

/-- The set $\mathcal{MP}_w$ of all marked partitions of word type `w`. -/
def markedPartitionsOfType (w : SZWord) : Set MarkedPartition :=
  {p : MarkedPartition | mpType p = w}

@[simp, grind =]
lemma mem_markedPartitionsOfType {w : SZWord} {p : MarkedPartition} :
    p ∈ markedPartitionsOfType w ↔ mpType p = w := Iff.rfl

@[simp]
theorem markedPartitionsOfType_one : markedPartitionsOfType 1 = {∅} := by
  ext p; simp [markedPartitionsOfType, mpType_eq_one_iff]

theorem iUnion_markedPartitionsOfType :
    (⋃ w : {w : SZWord // IsAdmissibleSZWord w}, markedPartitionsOfType w.1) = Set.univ := by
  ext p
  simp only [Set.mem_iUnion, mem_markedPartitionsOfType, Set.mem_univ, iff_true]
  exact ⟨⟨mpType p, isAdmissibleSZWord_mpType p⟩, rfl⟩

/-- Finite index set of strictly decreasing positive block-width tuples `m : Fin d → ℕ` and
positive block-multiplicity tuples `n : Fin d → ℕ` partitioning `N` (`∑ j, m j * n j = N`). -/
def partitionBlockTuples (d N : ℕ) : Finset ((Fin d → ℕ) × (Fin d → ℕ)) :=
  ((Finset.univ : Finset ((Fin d → Fin (N + 1)) × (Fin d → Fin (N + 1)))).map
    ⟨fun fg ↦ (fun j ↦ (fg.1 j).val, fun j ↦ (fg.2 j).val),
      fun fg₁ fg₂ h ↦ by
        injection h with h₁ h₂
        exact Prod.ext (funext fun j ↦ Fin.ext (congrFun h₁ j))
          (funext fun j ↦ Fin.ext (congrFun h₂ j))⟩).filter
    fun mn ↦ StrictAnti mn.1 ∧ (∀ j, 0 < mn.1 j) ∧ (∀ j, 0 < mn.2 j) ∧ ∑ j, mn.1 j * mn.2 j = N

@[simp]
lemma mem_partitionBlockTuples {d N : ℕ} {mn : (Fin d → ℕ) × (Fin d → ℕ)} :
    mn ∈ partitionBlockTuples d N ↔
      StrictAnti mn.1 ∧ (∀ j, 0 < mn.1 j) ∧ (∀ j, 0 < mn.2 j) ∧ ∑ j, mn.1 j * mn.2 j = N := by
  simp only [partitionBlockTuples, Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and]
  refine ⟨fun ⟨_, h⟩ ↦ h, fun ⟨hsa, hm_pos, hn_pos, hsum⟩ ↦ ⟨?_, hsa, hm_pos, hn_pos, hsum⟩⟩
  have hle : ∀ j : Fin d, mn.1 j * mn.2 j ≤ N := fun j ↦ by
    rw [← hsum]
    exact Finset.single_le_sum (f := fun i ↦ mn.1 i * mn.2 i)
      (fun i _ ↦ Nat.zero_le _) (Finset.mem_univ j)
  have hm_lt : ∀ j : Fin d, mn.1 j < N + 1 := fun j ↦ by
    have := le_trans (Nat.le_mul_of_pos_right (mn.1 j) (hn_pos j)) (hle j); omega
  have hn_lt : ∀ j : Fin d, mn.2 j < N + 1 := fun j ↦ by
    have := le_trans (Nat.le_mul_of_pos_left (mn.2 j) (hm_pos j)) (hle j); omega
  exact ⟨(fun j ↦ ⟨mn.1 j, hm_lt j⟩, fun j ↦ ⟨mn.2 j, hn_lt j⟩), rfl⟩

/-- Next block width $m_{j+1}$ for `j : Fin d` (with boundary convention $m_d = 0$). -/
def nextBlockWidth {d : ℕ} (m : Fin d → ℕ) (j : Fin d) : ℕ :=
  if h : j.val + 1 < d then m ⟨j.val + 1, h⟩ else 0

theorem finite_markedPartitionsOfType_size (w : SZWord) (N : ℕ) :
    {p : MarkedPartition | mpType p = w ∧ p.size = N}.Finite :=
  (finite_markedPartitions_size_eq N).subset fun _ hp ↦ hp.2

private lemma nextBlockWidth_lt {d : ℕ} {m : Fin d → ℕ} (hsa : StrictAnti m)
    (hm_pos : ∀ j, 0 < m j) (j : Fin d) : nextBlockWidth m j < m j := by
  rw [nextBlockWidth]
  split_ifs with h
  · exact hsa (Nat.lt_succ_self j.val)
  · exact hm_pos j

private lemma intervals_disjoint {d : ℕ} {m : Fin d → ℕ} (hsa : StrictAnti m)
    {i j : Fin d} (hij : i ≠ j) {c : ℕ}
    (hci : nextBlockWidth m i ≤ c ∧ c < m i)
    (hcj : nextBlockWidth m j ≤ c ∧ c < m j) : False := by
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · have h1 : i.val + 1 ≤ j.val := hlt
    have hi_succ : i.val + 1 < d := lt_of_le_of_lt h1 j.isLt
    have hmi : nextBlockWidth m i = m ⟨i.val + 1, hi_succ⟩ := dite_eq_left hi_succ
    have hmj_le : m j ≤ m ⟨i.val + 1, hi_succ⟩ := by
      rcases eq_or_lt_of_le h1 with heq | hgt'
      · exact le_of_eq (congrArg m (Fin.ext heq.symm))
      · exact le_of_lt (hsa hgt')
    omega
  · exact hij rfl
  · have h1 : j.val + 1 ≤ i.val := hgt
    have hj_succ : j.val + 1 < d := lt_of_le_of_lt h1 i.isLt
    have hmj : nextBlockWidth m j = m ⟨j.val + 1, hj_succ⟩ := dite_eq_left hj_succ
    have hmi_le : m i ≤ m ⟨j.val + 1, hj_succ⟩ := by
      rcases eq_or_lt_of_le h1 with heq | hgt'
      · exact le_of_eq (congrArg m (Fin.ext heq.symm))
      · exact le_of_lt (hsa hgt')
    omega

private lemma blocksTopWidth_ofFn_drop {d : ℕ} (f : Fin d → HorizontalBlock) (j : Fin d) :
    blocksTopWidth ((List.ofFn f).drop (j.val + 1)) =
      nextBlockWidth (fun i ↦ (f i).len) j := by
  rw [nextBlockWidth]
  split_ifs with h
  · have hdrop : (List.ofFn f).drop (j.val + 1) =
        f ⟨j.val + 1, h⟩ :: (List.ofFn f).drop (j.val + 2) := by
      rw [← List.getElem_cons_drop (by simp [h])]; simp
    rw [hdrop, blocksTopWidth_cons]
  · rw [List.drop_eq_nil_of_le (by simp; omega), blocksTopWidth_nil]

private def defaultHBlock : HorizontalBlock :=
  ⟨1, 1, {0}, Nat.one_pos, Nat.one_pos, by simp, by simp⟩

/-- Exact finite partition-block binomial formula for the number of marked partitions of admissible
word type `w = (szBlockEquiv bs).1` and size `N`. -/
theorem card_markedPartitionsOfType_size (bs : List (ℕ+ × ℕ)) (N : ℕ) :
    (finite_markedPartitionsOfType_size (szBlockEquiv bs).1 N).toFinset.card =
      ∑ mn ∈ partitionBlockTuples bs.length N,
        ∏ j : Fin bs.length,
          Nat.choose (mn.1 j - nextBlockWidth mn.1 j - 1) bs[j].2 *
            Nat.choose (mn.2 j - 1) (bs[j].1.val - 1) := by
  let S_fin := (markedPartitionsOfSizeFinset N).filter fun p ↦ mpType p = (szBlockEquiv bs).1
  have htoFin : (finite_markedPartitionsOfType_size (szBlockEquiv bs).1 N).toFinset = S_fin := by
    ext p
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, S_fin, Finset.mem_filter,
      mem_markedPartitionsOfSizeFinset, and_comm]
  rw [htoFin]
  let shapeOf : MarkedPartition → (Fin bs.length → ℕ) × (Fin bs.length → ℕ) := fun p ↦
    (fun j ↦ ((toHorizontalBlocks p).getD j.val defaultHBlock).len,
     fun j ↦ ((toHorizontalBlocks p).getD j.val defaultHBlock).height)
  have hmaps : ∀ p ∈ S_fin, shapeOf p ∈ partitionBlockTuples bs.length N := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpN, hpT⟩
    rw [mem_markedPartitionsOfSizeFinset] at hpN
    have hd_eq : (toHorizontalBlocks p).length = bs.length := by
      have := congrArg wordDepth hpT
      rwa [wordDepth_mpType, szBlockEquiv_apply, wordDepth_szWordOfBlocks] at this
    rw [mem_partitionBlockTuples]
    have hpw := (isChain_len_iff_pairwise _).mp (chain_len_toHorizontalBlocks p)
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i j hij
      have hi : i.val < (toHorizontalBlocks p).length := by rw [hd_eq]; exact i.isLt
      have hj : j.val < (toHorizontalBlocks p).length := by rw [hd_eq]; exact j.isLt
      simp only [shapeOf, List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj]
      exact List.pairwise_iff_getElem.mp hpw i.val j.val hi hj hij
    · intro j
      have hj : j.val < (toHorizontalBlocks p).length := by rw [hd_eq]; exact j.isLt
      simp only [shapeOf, List.getD_eq_getElem _ _ hj]
      exact ((toHorizontalBlocks p)[j.val]'hj).len_pos
    · intro j
      have hj : j.val < (toHorizontalBlocks p).length := by rw [hd_eq]; exact j.isLt
      simp only [shapeOf, List.getD_eq_getElem _ _ hj]
      exact ((toHorizontalBlocks p)[j.val]'hj).height_pos
    · rw [← hpN, size_eq_sum_blocks]
      conv_rhs => rw [← List.ofFn_getElem (xs := toHorizontalBlocks p)]
      rw [List.map_ofFn, List.sum_ofFn]
      refine Fintype.sum_equiv (finCongr hd_eq.symm) _ _ fun j ↦ ?_
      have hj : j.val < (toHorizontalBlocks p).length := by rw [hd_eq]; exact j.isLt
      simp only [Function.comp_def, finCongr_apply, Fin.val_cast]
      change ((toHorizontalBlocks p).getD j.val defaultHBlock).len *
          ((toHorizontalBlocks p).getD j.val defaultHBlock).height =
        ((toHorizontalBlocks p)[j.val]'hj).len * ((toHorizontalBlocks p)[j.val]'hj).height
      rw [List.getD_eq_getElem _ _ hj]
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun mn hmn ↦ ?_
  rcases mem_partitionBlockTuples.mp hmn with ⟨hsa, hm_pos, hn_pos, hsum⟩
  let colFam : Fin bs.length → Finset (Finset ℕ) := fun j ↦
    (Finset.Ico (nextBlockWidth mn.1 j) (mn.1 j - 1)).powersetCard bs[j].2
  let rowFam : Fin bs.length → Finset (Finset ℕ) := fun j ↦
    (Finset.range (mn.2 j - 1)).powersetCard (bs[j].1.val - 1)
  have hprod_card : (Fintype.piFinset colFam ×ˢ Fintype.piFinset rowFam).card =
      ∏ j : Fin bs.length,
        Nat.choose (mn.1 j - nextBlockWidth mn.1 j - 1) bs[j].2 *
          Nat.choose (mn.2 j - 1) (bs[j].1.val - 1) := by
    rw [Finset.card_product, Fintype.card_piFinset, Fintype.card_piFinset,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp only [colFam, rowFam, Finset.card_powersetCard, Nat.card_Ico, Finset.card_range]
    rw [show mn.1 j - 1 - nextBlockWidth mn.1 j = mn.1 j - nextBlockWidth mn.1 j - 1 by omega]
  rw [← hprod_card]
  let buildBlock (R_f : ∀ j : Fin bs.length, Finset ℕ) (hR : ∀ j, R_f j ∈ rowFam j)
      (j : Fin bs.length) : HorizontalBlock :=
    { len := mn.1 j
      height := mn.2 j
      rowMarks := insert (mn.2 j - 1) (R_f j)
      len_pos := hm_pos j
      height_pos := hn_pos j
      rowMarks_lt := fun r hr ↦ by
        rcases Finset.mem_insert.mp hr with rfl | hr'
        · exact Nat.sub_lt (hn_pos j) Nat.one_pos
        · have := Finset.mem_range.mp ((Finset.mem_powersetCard.mp (hR j)).1 hr'); omega
      bottom_mem := Finset.mem_insert_self _ _ }
  let buildMP (cr : (∀ j : Fin bs.length, Finset ℕ) × (∀ j : Fin bs.length, Finset ℕ))
      (hcr : cr ∈ Fintype.piFinset colFam ×ˢ Fintype.piFinset rowFam) : MarkedPartition :=
    let hcol : ∀ j, cr.1 j ∈ colFam j := Fintype.mem_piFinset.mp (Finset.mem_product.mp hcr).1
    let hrow : ∀ j, cr.2 j ∈ rowFam j := Fintype.mem_piFinset.mp (Finset.mem_product.mp hcr).2
    let blks := List.ofFn (buildBlock cr.2 hrow)
    let C := Finset.univ.biUnion fun j : Fin bs.length ↦ insert (mn.1 j - 1) (cr.1 j)
    have hch : blks.IsChain (fun b₁ b₂ ↦ b₂.len < b₁.len) := by
      rw [isChain_len_iff_pairwise, List.pairwise_iff_getElem]
      intro i j hi hj hij
      simp only [blks, List.getElem_ofFn, buildBlock]
      exact hsa hij
    markedPartitionOfBlocks
      { blocks := blks
        colMarks := C
        chain_len := hch
        colMarks_lt := fun c hc ↦ by
          rcases Finset.mem_biUnion.mp hc with ⟨j, _, hcj⟩
          have hd_pos : 0 < bs.length := Fin.pos j
          have htop : blocksTopWidth blks = mn.1 ⟨0, hd_pos⟩ := by
            have hne : blks ≠ [] := by simp [blks, hd_pos.ne']
            obtain ⟨b₀, bs₀, hcons⟩ := List.exists_cons_of_ne_nil hne
            have hb₀ : b₀ = buildBlock cr.2 hrow ⟨0, hd_pos⟩ := by
              have h0 := congrArg (·[0]?) hcons
              simp only [blks, List.getElem?_ofFn, hd_pos, ↓reduceDIte,
                List.getElem?_cons_zero, Option.some.injEq] at h0
              exact h0.symm
            rw [hcons, blocksTopWidth_cons, hb₀]
          have hmj_le : mn.1 j ≤ blocksTopWidth blks := by
            rw [htop]
            rcases Nat.eq_zero_or_pos j.val with hj0 | hjp
            · exact le_of_eq (congrArg mn.1 (Fin.ext hj0))
            · exact le_of_lt (hsa hjp)
          rcases Finset.mem_insert.mp hcj with rfl | hcj'
          · exact lt_of_lt_of_le (Nat.sub_lt (hm_pos j) Nat.one_pos) hmj_le
          · have := Finset.mem_Ico.mp ((Finset.mem_powersetCard.mp (hcol j)).1 hcj'); omega
        colMarks_corner := fun b hb ↦ by
          rcases List.mem_ofFn.mp hb with ⟨j, rfl⟩
          exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_insert_self _ _⟩ }
  have hcol_filt_gen : ∀ (cr : (∀ j : Fin bs.length, Finset ℕ) × (∀ j : Fin bs.length, Finset ℕ))
      (hcr : cr ∈ Fintype.piFinset colFam ×ˢ Fintype.piFinset rowFam) (j : Fin bs.length),
      ((buildMP cr hcr).colMarks.filter fun c ↦ nextBlockWidth mn.1 j ≤ c ∧ c < mn.1 j) =
        insert (mn.1 j - 1) (cr.1 j) := by
    intro cr hcr j
    have hcol : ∀ i, cr.1 i ∈ colFam i := Fintype.mem_piFinset.mp (Finset.mem_product.mp hcr).1
    ext c
    simp only [buildMP, markedPartitionOfBlocks_colMarks, Finset.mem_filter, Finset.mem_biUnion,
      Finset.mem_univ, true_and, Finset.mem_insert]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨i, rfl | hci⟩, h1, h2⟩
      · by_cases hij : i = j
        · subst hij; exact Or.inl rfl
        · have := nextBlockWidth_lt hsa hm_pos i
          exact False.elim (intervals_disjoint hsa hij ⟨by omega, by omega⟩ ⟨h1, h2⟩)
      · have hci_ico := Finset.mem_Ico.mp ((Finset.mem_powersetCard.mp (hcol i)).1 hci)
        by_cases hij : i = j
        · subst hij; exact Or.inr hci
        · exact False.elim (intervals_disjoint hsa hij ⟨hci_ico.1, by omega⟩ ⟨h1, h2⟩)
    · rintro (rfl | hcj)
      · have := nextBlockWidth_lt hsa hm_pos j
        exact ⟨⟨j, Or.inl rfl⟩, by omega, Nat.sub_lt (hm_pos j) Nat.one_pos⟩
      · have hcj_ico := Finset.mem_Ico.mp ((Finset.mem_powersetCard.mp (hcol j)).1 hcj)
        exact ⟨⟨j, Or.inr hcj⟩, hcj_ico.1, by omega⟩
  symm
  refine Finset.card_bij (fun cr hcr ↦ buildMP cr hcr) (fun cr hcr ↦ ?_)
    (fun cr₁ hcr₁ cr₂ hcr₂ heq ↦ ?_) (fun p hp ↦ ?_)
  · have hcol : ∀ j, cr.1 j ∈ colFam j := Fintype.mem_piFinset.mp (Finset.mem_product.mp hcr).1
    have hrow : ∀ j, cr.2 j ∈ rowFam j := Fintype.mem_piFinset.mp (Finset.mem_product.mp hcr).2
    have hblks : toHorizontalBlocks (buildMP cr hcr) = List.ofFn (buildBlock cr.2 hrow) :=
      toHorizontalBlocks_markedPartitionOfBlocks _
    refine Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨mem_markedPartitionsOfSizeFinset.mpr ?_, ?_⟩, ?_⟩
    · rw [size_eq_sum_blocks, hblks, List.map_ofFn, List.sum_ofFn]
      exact hsum
    · rw [mpType_def, szBlockEquiv_apply]
      congr 1
      have haux_ofFn : ∀ k ≤ bs.length,
          mpWordBlocksAux (buildMP cr hcr).colMarks
            ((List.ofFn (buildBlock cr.2 hrow)).drop k) = bs.drop k := by
        intro k hk
        induction hd_sub : bs.length - k generalizing k with
        | zero =>
          have hk_eq : k = bs.length := by omega
          subst hk_eq
          rw [List.drop_eq_nil_of_le (by simp), List.drop_length, mpWordBlocksAux_nil]
        | succ s ih =>
          have hk_lt : k < bs.length := by omega
          let j : Fin bs.length := ⟨k, hk_lt⟩
          have hdrop_l : (List.ofFn (buildBlock cr.2 hrow)).drop k =
              buildBlock cr.2 hrow j :: (List.ofFn (buildBlock cr.2 hrow)).drop (k + 1) := by
            rw [← List.getElem_cons_drop (by simp [hk_lt])]; simp [j]
          have hdrop_r : bs.drop k = bs[k] :: bs.drop (k + 1) :=
            (List.getElem_cons_drop hk_lt).symm
          rw [hdrop_l, hdrop_r, mpWordBlocksAux_cons, ih (k + 1) (by omega) (by omega)]
          congr 1
          have htop_eq := blocksTopWidth_ofFn_drop (buildBlock cr.2 hrow) j
          have hlen_eq : (buildBlock cr.2 hrow j).len = mn.1 j := rfl
          have hfn_len : (fun i ↦ (buildBlock cr.2 hrow i).len) = mn.1 := rfl
          rw [htop_eq, hfn_len, hlen_eq, hcol_filt_gen cr hcr j]
          have hnot_r : mn.2 j - 1 ∉ cr.2 j := fun hm ↦ by
            have := Finset.mem_range.mp ((Finset.mem_powersetCard.mp (hrow j)).1 hm); omega
          have hnot_c : mn.1 j - 1 ∉ cr.1 j := fun hm ↦ by
            have := Finset.mem_Ico.mp ((Finset.mem_powersetCard.mp (hcol j)).1 hm); omega
          have hcr_card := (Finset.mem_powersetCard.mp (hrow j)).2
          have hcc_card := (Finset.mem_powersetCard.mp (hcol j)).2
          have hrm_card : (buildBlock cr.2 hrow j).rowMarks.card = bs[k].1.val := by
            change (insert (mn.2 j - 1) (cr.2 j)).card = bs[k].1.val
            rw [Finset.card_insert_of_notMem hnot_r, hcr_card]
            exact Nat.sub_add_cancel bs[k].1.pos
          have hcm_card : (insert (mn.1 j - 1) (cr.1 j)).card - 1 = bs[k].2 := by
            rw [Finset.card_insert_of_notMem hnot_c, hcc_card]
            rfl
          exact Prod.ext (PNat.eq hrm_card) hcm_card
      rw [mpWordBlocks_def, hblks]
      simpa using haux_ofFn 0 (Nat.zero_le _)
    · refine Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_)
      · dsimp only [shapeOf]
        rw [hblks, List.getD_eq_getElem _ _ (by simp [j.isLt]), List.getElem_ofFn]
      · dsimp only [shapeOf]
        rw [hblks, List.getD_eq_getElem _ _ (by simp [j.isLt]), List.getElem_ofFn]
  · have hcol₁ : ∀ j, cr₁.1 j ∈ colFam j := Fintype.mem_piFinset.mp (Finset.mem_product.mp hcr₁).1
    have hrow₁ : ∀ j, cr₁.2 j ∈ rowFam j := Fintype.mem_piFinset.mp (Finset.mem_product.mp hcr₁).2
    have hcol₂ : ∀ j, cr₂.1 j ∈ colFam j := Fintype.mem_piFinset.mp (Finset.mem_product.mp hcr₂).1
    have hrow₂ : ∀ j, cr₂.2 j ∈ rowFam j := Fintype.mem_piFinset.mp (Finset.mem_product.mp hcr₂).2
    have hblks_eq : List.ofFn (buildBlock cr₁.2 hrow₁) = List.ofFn (buildBlock cr₂.2 hrow₂) := by
      have := congrArg toHorizontalBlocks heq
      simpa [buildMP, toHorizontalBlocks_markedPartitionOfBlocks] using this
    have hC_eq : (buildMP cr₁ hcr₁).colMarks = (buildMP cr₂ hcr₂).colMarks :=
      congrArg MarkedPartition.colMarks heq
    refine Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_)
    · have hfilt_eq := congrArg (fun C : Finset ℕ ↦
        (C.filter fun c ↦ nextBlockWidth mn.1 j ≤ c ∧ c < mn.1 j).erase (mn.1 j - 1)) hC_eq
      have hnot₁ : mn.1 j - 1 ∉ cr₁.1 j := fun hm ↦ by
        have := Finset.mem_Ico.mp ((Finset.mem_powersetCard.mp (hcol₁ j)).1 hm); omega
      have hnot₂ : mn.1 j - 1 ∉ cr₂.1 j := fun hm ↦ by
        have := Finset.mem_Ico.mp ((Finset.mem_powersetCard.mp (hcol₂ j)).1 hm); omega
      rwa [hcol_filt_gen cr₁ hcr₁ j, hcol_filt_gen cr₂ hcr₂ j,
        Finset.erase_insert hnot₁, Finset.erase_insert hnot₂] at hfilt_eq
    · have hget := congrArg (fun l : List HorizontalBlock ↦
        (l[j.val]?.map HorizontalBlock.rowMarks)) hblks_eq
      simp only [List.getElem?_ofFn, j.isLt, ↓reduceDIte, Option.map_some, Option.some.injEq,
        buildBlock] at hget
      have hnot₁ : mn.2 j - 1 ∉ cr₁.2 j := fun hm ↦ by
        have := Finset.mem_range.mp ((Finset.mem_powersetCard.mp (hrow₁ j)).1 hm); omega
      have hnot₂ : mn.2 j - 1 ∉ cr₂.2 j := fun hm ↦ by
        have := Finset.mem_range.mp ((Finset.mem_powersetCard.mp (hrow₂ j)).1 hm); omega
      have her := congrArg (fun s : Finset ℕ ↦ s.erase (mn.2 j - 1)) hget
      rwa [Finset.erase_insert hnot₁, Finset.erase_insert hnot₂] at her
  · rcases Finset.mem_filter.mp hp with ⟨hpS, hsh⟩
    rcases Finset.mem_filter.mp hpS with ⟨_, htype⟩
    have hw_eq : mpWordBlocks p = bs :=
      szBlockEquiv.injective (Subtype.ext (htype.trans (szBlockEquiv_apply bs)))
    have hd_len : (toHorizontalBlocks p).length = bs.length := by
      rw [← length_mpWordBlocksAux p.colMarks, ← mpWordBlocks_def, hw_eq]
    let pBlk (j : Fin bs.length) : HorizontalBlock :=
      (toHorizontalBlocks p)[j.val]'(by omega)
    have hmn_len : ∀ j : Fin bs.length, (pBlk j).len = mn.1 j := fun j ↦ by
      have := congrFun (congrArg Prod.fst hsh) j
      dsimp only [shapeOf] at this
      rwa [List.getD_eq_getElem _ _ (by omega)] at this
    have hmn_ht : ∀ j : Fin bs.length, (pBlk j).height = mn.2 j := fun j ↦ by
      have := congrFun (congrArg Prod.snd hsh) j
      dsimp only [shapeOf] at this
      rwa [List.getD_eq_getElem _ _ (by omega)] at this
    let cChoice : ∀ j : Fin bs.length, Finset ℕ := fun j ↦
      (p.colMarks.filter fun c ↦ nextBlockWidth mn.1 j ≤ c ∧ c < mn.1 j).erase (mn.1 j - 1)
    let rChoice : ∀ j : Fin bs.length, Finset ℕ := fun j ↦
      (pBlk j).rowMarks.erase (mn.2 j - 1)
    have hwb_get : ∀ j : Fin bs.length,
        ((pBlk j).rowMarks.card = bs[j].1.val) ∧
          ((p.colMarks.filter fun c ↦ nextBlockWidth mn.1 j ≤ c ∧ c < mn.1 j).card - 1 =
            bs[j].2) := by
      intro j
      have hdrop_wb : ∀ (xs : List HorizontalBlock) (k : ℕ) (hk : k < xs.length),
          (mpWordBlocksAux p.colMarks xs)[k]'(by simp [hk]) =
            (⟨xs[k].rowMarks.card, xs[k].card_rowMarks_pos⟩,
             (p.colMarks.filter fun c ↦
               blocksTopWidth (xs.drop (k + 1)) ≤ c ∧ c < xs[k].len).card - 1) := by
        intro xs k hk
        induction xs generalizing k with
        | nil => cases hk
        | cons x xs ih =>
          cases k with
          | zero => simp
          | succ k => simp [ih k (Nat.lt_of_succ_lt_succ hk)]
      have helem : (mpWordBlocksAux p.colMarks (toHorizontalBlocks p))[j.val]'(by simp [hd_len]) =
          bs[j.val]'(j.isLt) := by
        change (mpWordBlocks p)[j.val]'(by simp [mpWordBlocks_def, hd_len]) = bs[j.val]
        simp [hw_eq]
      have hlt_len : j.val < (toHorizontalBlocks p).length := by omega
      rw [hdrop_wb (toHorizontalBlocks p) j.val hlt_len] at helem
      have hfn_eq : toHorizontalBlocks p = List.ofFn pBlk :=
        List.ext_getElem (by simp [hd_len]) fun i _ _ ↦ by simp [pBlk]
      have htop_j : blocksTopWidth ((toHorizontalBlocks p).drop (j.val + 1)) =
          nextBlockWidth mn.1 j := by
        conv_lhs => rw [hfn_eq]
        rw [blocksTopWidth_ofFn_drop pBlk j]
        simp [nextBlockWidth, hmn_len]
      change _ = bs[j] at helem
      rw [htop_j] at helem
      have hlen_j : ((toHorizontalBlocks p)[j.val]'hlt_len).len = mn.1 j := hmn_len j
      rw [hlen_j] at helem
      exact ⟨congrArg (fun x : ℕ+ × ℕ ↦ x.1.val) helem, congrArg Prod.snd helem⟩
    have hc_mem : ∀ j : Fin bs.length, cChoice j ∈ colFam j := fun j ↦ by
      have hcor_in : mn.1 j - 1 ∈ p.colMarks.filter
          fun c ↦ nextBlockWidth mn.1 j ≤ c ∧ c < mn.1 j := by
        refine Finset.mem_filter.mpr ⟨?_, ?_, Nat.sub_lt (hm_pos j) Nat.one_pos⟩
        · rw [← hmn_len j]
          exact (markedPartitionBlocksEquiv p).colMarks_corner _ (List.getElem_mem _)
        · have := nextBlockWidth_lt hsa hm_pos j; omega
      rw [Finset.mem_powersetCard]
      refine ⟨fun c hc ↦ ?_, by rw [Finset.card_erase_of_mem hcor_in, (hwb_get j).2]⟩
      rcases Finset.mem_erase.mp hc with ⟨_, hcf⟩
      rcases Finset.mem_filter.mp hcf with ⟨_, h1, h2⟩
      exact Finset.mem_Ico.mpr ⟨h1, by omega⟩
    have hr_mem : ∀ j : Fin bs.length, rChoice j ∈ rowFam j := fun j ↦ by
      have hbot_in : mn.2 j - 1 ∈ (pBlk j).rowMarks := hmn_ht j ▸ (pBlk j).bottom_mem
      rw [Finset.mem_powersetCard]
      refine ⟨fun r hr ↦ ?_, by rw [Finset.card_erase_of_mem hbot_in, (hwb_get j).1]⟩
      rcases Finset.mem_erase.mp hr with ⟨_, hrm⟩
      have hlt := hmn_ht j ▸ (pBlk j).rowMarks_lt r hrm
      exact Finset.mem_range.mpr (by omega)
    have hcr_in : (cChoice, rChoice) ∈ Fintype.piFinset colFam ×ˢ Fintype.piFinset rowFam :=
      Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr hc_mem, Fintype.mem_piFinset.mpr hr_mem⟩
    refine ⟨(cChoice, rChoice), hcr_in, ?_⟩
    apply markedPartitionBlocksEquiv.injective
    refine MarkedPartitionBlockData.ext ?_ ?_
    · change toHorizontalBlocks (buildMP (cChoice, rChoice) hcr_in) = toHorizontalBlocks p
      rw [toHorizontalBlocks_markedPartitionOfBlocks]
      refine List.ext_getElem (by simp [hd_len]) fun i hi₁ hi₂ ↦ ?_
      let j : Fin bs.length := ⟨i, by simpa using hi₁⟩
      simp only [List.getElem_ofFn, buildBlock]
      refine HorizontalBlock.ext (hmn_len j).symm (hmn_ht j).symm ?_
      have hbot_in : mn.2 j - 1 ∈ (pBlk j).rowMarks := hmn_ht j ▸ (pBlk j).bottom_mem
      exact Finset.insert_erase hbot_in
    · change (buildMP (cChoice, rChoice) hcr_in).colMarks = p.colMarks
      ext c
      simp only [buildMP, markedPartitionOfBlocks_colMarks, Finset.mem_biUnion, Finset.mem_univ,
        true_and]
      refine ⟨?_, ?_⟩
      · rintro ⟨j, hcj⟩
        have hcor_in : mn.1 j - 1 ∈ p.colMarks.filter
            fun x ↦ nextBlockWidth mn.1 j ≤ x ∧ x < mn.1 j := by
          refine Finset.mem_filter.mpr ⟨?_, ?_, Nat.sub_lt (hm_pos j) Nat.one_pos⟩
          · rw [← hmn_len j]
            exact (markedPartitionBlocksEquiv p).colMarks_corner _ (List.getElem_mem _)
          · have := nextBlockWidth_lt hsa hm_pos j; omega
        rw [Finset.insert_erase hcor_in] at hcj
        exact (Finset.mem_filter.mp hcj).1
      · intro hcp
        have hlt_top : c < blocksTopWidth (toHorizontalBlocks p) :=
          (markedPartitionBlocksEquiv p).colMarks_lt c hcp
        have hex : ∃ j : Fin bs.length, nextBlockWidth mn.1 j ≤ c ∧ c < mn.1 j := by
          by_contra! hno
          have hd_pos : 0 < bs.length := by
            by_contra hd0
            have hnil : toHorizontalBlocks p = [] := List.length_eq_zero_iff.mp (by omega)
            rw [hnil, blocksTopWidth_nil] at hlt_top
            exact Nat.not_lt_zero c hlt_top
          have htop_m0 : blocksTopWidth (toHorizontalBlocks p) = mn.1 ⟨0, hd_pos⟩ := by
            rw [← hmn_len ⟨0, hd_pos⟩]
            have hcons : toHorizontalBlocks p =
                pBlk ⟨0, hd_pos⟩ :: (toHorizontalBlocks p).drop 1 :=
              (List.getElem_cons_drop (by omega : 0 < (toHorizontalBlocks p).length)).symm
            conv_lhs => rw [hcons, blocksTopWidth_cons]
          have hstep : ∀ k : ℕ, (hk : k < bs.length) → c < mn.1 ⟨k, hk⟩ → False := by
            intro k
            induction hd_k : bs.length - 1 - k generalizing k with
            | zero =>
              intro hk hck
              by_cases hk_last : k + 1 < bs.length
              · omega
              · have hnb : nextBlockWidth mn.1 ⟨k, hk⟩ = 0 := dite_eq_right hk_last
                have := hno ⟨k, hk⟩ (by omega); omega
            | succ s ih =>
              intro hk hck
              have hk_succ : k + 1 < bs.length := by omega
              have hnb : nextBlockWidth mn.1 ⟨k, hk⟩ = mn.1 ⟨k + 1, hk_succ⟩ :=
                dite_eq_left hk_succ
              by_cases hge : mn.1 ⟨k + 1, hk_succ⟩ ≤ c
              · exact absurd hck (not_lt_of_ge (hno ⟨k, hk⟩ (by rwa [hnb])))
              · exact ih (k + 1) (by omega) hk_succ (lt_of_not_ge hge)
          exact hstep 0 hd_pos (htop_m0 ▸ hlt_top)
        obtain ⟨j, h1, h2⟩ := hex
        have hcor_in : mn.1 j - 1 ∈ p.colMarks.filter
            fun x ↦ nextBlockWidth mn.1 j ≤ x ∧ x < mn.1 j := by
          refine Finset.mem_filter.mpr ⟨?_, ?_, Nat.sub_lt (hm_pos j) Nat.one_pos⟩
          · rw [← hmn_len j]
            exact (markedPartitionBlocksEquiv p).colMarks_corner _ (List.getElem_mem _)
          · have := nextBlockWidth_lt hsa hm_pos j; omega
        refine ⟨j, ?_⟩
        rw [Finset.insert_erase hcor_in]
        exact Finset.mem_filter.mpr ⟨hcp, h1, h2⟩

end Papers.arxiv_2409_16966
