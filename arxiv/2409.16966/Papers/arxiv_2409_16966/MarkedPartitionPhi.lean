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

public import Papers.arxiv_2409_16966.MarkedPartitionType
public import Papers.arxiv_2409_16966.StuffleRecursion
import Mathlib.Tactic.Ring

/-!
# Pairing $\Phi$, Stuffle Multiplicity on Marked Partitions, and Minimal-Block Decomposition

This module formalizes the horizontal-block pairing $\Phi\colon \mathcal{MP} \times \mathcal{MP}
\to \mathcal{MP}$, the partition stuffle multiplicity $m_{W_1, W_2; \widehat{p}}$, and the
minimal-block peeling operations $(\widehat{p})_{-1}$ and $(\widehat{p})_1$, in Lean with standard
axioms.

## Main declarations

- `Papers.arxiv_2409_16966.phi`:
  noncommutative associative pairing $\Phi(\widehat{p}_1, \widehat{p}_2)$ gluing horizontal blocks
  sorted by descending width (with blocks of $\widehat{p}_1$ placed above equal-width blocks of
  $\widehat{p}_2$) and taking the union of column markings.
- `Papers.arxiv_2409_16966.phi_empty_left`, `Papers.arxiv_2409_16966.phi_empty_right`,
  `Papers.arxiv_2409_16966.phi_assoc`, `Papers.arxiv_2409_16966.phi_size`,
  `Papers.arxiv_2409_16966.phi_eq_empty_iff`,
  `Papers.arxiv_2409_16966.phi_diagram_comm`, `Papers.arxiv_2409_16966.phi_colMarks_comm`,
  `Papers.arxiv_2409_16966.phi_noncomm_witness`:
  algebraic properties of $\Phi$ including associativity, size additivity, and non-commutativity.
- `Papers.arxiv_2409_16966.partitionStuffleMult`:
  the finite preimage count $m_{W_1, W_2; \widehat{p}}$ of pairs
  $(\widehat{p}_1, \widehat{p}_2) \in \mathcal{MP}_{W_1} \times \mathcal{MP}_{W_2}$ satisfying
  $\Phi(\widehat{p}_1, \widehat{p}_2) = \widehat{p}$.
- `Papers.arxiv_2409_16966.smPart`, `Papers.arxiv_2409_16966.minColMarks`,
  `Papers.arxiv_2409_16966.dropMinBlock`, `Papers.arxiv_2409_16966.minBlock`,
  `Papers.arxiv_2409_16966.eraseColMarks`:
  minimal block length $\mathrm{sm}(\widehat{p})$, minimal-block column markings
  $\mathcal{C}(\widehat{p})$, peeling operations $(\widehat{p})_{-1}$ and $(\widehat{p})_1$,
  reconstruction $\Phi((\widehat{p})_{-1}, (\widehat{p})_1) = \widehat{p}$, and right-block word
  compatibility $(\widehat{p})_{-1} \in \mathcal{MP}_{W'}$.

## Source correspondence

Corresponds to `Brindle_Rev2_Paper.tex` (`arXiv:2409.16966v2`):
- Section 1: Definition 1.5 & Remark 1.6 (`phi`, `phi_assoc`, `phi_diagram_comm`,
  `phi_noncomm_witness`), Definition 1.8 (`partitionStuffleMult`)
- Section 3: Definition 3.1 (`smPart`, `minColMarks`, `dropMinBlock`, `minBlock`), Remark 3.3
  (`phi_dropMinBlock_minBlock`, `mpType_dropMinBlock`, `mpType_minBlock`)

## Formalization Notes

None in the definitions, remarks, and lemmas formalized in this module.
-/

@[expose] public section

namespace Papers.arxiv_2409_16966

open SchlesingerZudilin

/-! ### Section 1: Block-Merging Pairing `phi` (Definition 1.5 & Remark 1.6) -/

/-- Glue two horizontal blocks of equal width by stacking `b₁` above `b₂` and preserving all row
markings. -/
def glueEqualWidthBlocks (b₁ b₂ : HorizontalBlock) :
    HorizontalBlock where
  len := b₁.len
  height := b₁.height + b₂.height
  rowMarks := b₁.rowMarks ∪ shiftFinset b₁.height b₂.rowMarks
  len_pos := b₁.len_pos
  height_pos := Nat.add_pos_left b₁.height_pos b₂.height
  rowMarks_lt := fun i hi ↦ by
    simp only [Finset.mem_union, mem_shiftFinset] at hi
    rcases hi with h₁ | ⟨y, hy, rfl⟩
    · exact lt_of_lt_of_le (b₁.rowMarks_lt i h₁) (Nat.le_add_right _ _)
    · exact Nat.add_lt_add_left (b₂.rowMarks_lt y hy) b₁.height
  bottom_mem := Finset.mem_union.mpr (Or.inr (mem_shiftFinset.mpr
    ⟨b₂.height - 1, b₂.bottom_mem, by have := b₂.height_pos; omega⟩))

@[simp] lemma glueEqualWidthBlocks_len (b₁ b₂ : HorizontalBlock) :
    (glueEqualWidthBlocks b₁ b₂).len = b₁.len := rfl

@[simp] lemma glueEqualWidthBlocks_height (b₁ b₂ : HorizontalBlock) :
    (glueEqualWidthBlocks b₁ b₂).height = b₁.height + b₂.height := rfl

@[simp] lemma glueEqualWidthBlocks_rowMarks (b₁ b₂ : HorizontalBlock) :
    (glueEqualWidthBlocks b₁ b₂).rowMarks =
      b₁.rowMarks ∪ shiftFinset b₁.height b₂.rowMarks := rfl

private lemma glueEqualWidthBlocks_assoc (b₁ b₂ b₃ : HorizontalBlock) :
    glueEqualWidthBlocks (glueEqualWidthBlocks b₁ b₂) b₃ =
      glueEqualWidthBlocks b₁ (glueEqualWidthBlocks b₂ b₃) := by
  refine HorizontalBlock.ext rfl (Nat.add_assoc _ _ _) ?_
  dsimp only [glueEqualWidthBlocks]
  rw [shiftFinset_union, shiftFinset_shiftFinset, Finset.union_assoc]

/-- Merge two strictly width-decreasing lists of `HorizontalBlock`s into a strictly
width-decreasing list by gluing equal-width blocks with `b₁` placed above `b₂`. -/
def mergeHorizontalBlocks :
    List HorizontalBlock → List HorizontalBlock → List HorizontalBlock
  | [], bs₂ => bs₂
  | b₁ :: bs₁, [] => b₁ :: bs₁
  | b₁ :: bs₁, b₂ :: bs₂ =>
      if b₂.len < b₁.len then
        b₁ :: mergeHorizontalBlocks bs₁ (b₂ :: bs₂)
      else if b₁.len < b₂.len then
        b₂ :: mergeHorizontalBlocks (b₁ :: bs₁) bs₂
      else
        glueEqualWidthBlocks b₁ b₂ :: mergeHorizontalBlocks bs₁ bs₂
termination_by bs₁ bs₂ => bs₁.length + bs₂.length

@[simp] lemma mergeHorizontalBlocks_nil_left (bs₂ : List HorizontalBlock) :
    mergeHorizontalBlocks [] bs₂ = bs₂ := by
  rw [mergeHorizontalBlocks]

@[simp] lemma mergeHorizontalBlocks_nil_right :
    ∀ bs₁ : List HorizontalBlock, mergeHorizontalBlocks bs₁ [] = bs₁
  | [] => by rw [mergeHorizontalBlocks]
  | b₁ :: bs₁ => by rw [mergeHorizontalBlocks]

lemma mergeHorizontalBlocks_cons_cons (b₁ b₂ : HorizontalBlock)
    (bs₁ bs₂ : List HorizontalBlock) :
    mergeHorizontalBlocks (b₁ :: bs₁) (b₂ :: bs₂) =
      if b₂.len < b₁.len then
        b₁ :: mergeHorizontalBlocks bs₁ (b₂ :: bs₂)
      else if b₁.len < b₂.len then
        b₂ :: mergeHorizontalBlocks (b₁ :: bs₁) bs₂
      else
        glueEqualWidthBlocks b₁ b₂ :: mergeHorizontalBlocks bs₁ bs₂ := by
  rw [mergeHorizontalBlocks]

private lemma mem_mergeHorizontalBlocks_len :
    ∀ (bs₁ bs₂ : List HorizontalBlock) {b : HorizontalBlock},
      b ∈ mergeHorizontalBlocks bs₁ bs₂ →
      ∃ b' ∈ bs₁ ++ bs₂, b.len = b'.len
  | [], bs₂, b, hb => by
    rw [mergeHorizontalBlocks_nil_left] at hb
    exact ⟨b, hb, rfl⟩
  | b₁ :: bs₁, [], b, hb => by
    rw [mergeHorizontalBlocks_nil_right] at hb
    exact ⟨b, by simpa using hb, rfl⟩
  | b₁ :: bs₁, b₂ :: bs₂, b, hb => by
    rw [mergeHorizontalBlocks_cons_cons] at hb
    split_ifs at hb with h₁ h₂
    · rcases List.mem_cons.mp hb with rfl | hb'
      · exact ⟨b, List.mem_append_left _ List.mem_cons_self, rfl⟩
      · obtain ⟨x, hx, hlen⟩ := mem_mergeHorizontalBlocks_len bs₁ (b₂ :: bs₂) hb'
        exact ⟨x, List.mem_append.mpr ((List.mem_append.mp hx).imp
          (fun h ↦ List.mem_cons_of_mem _ h) id), hlen⟩
    · rcases List.mem_cons.mp hb with rfl | hb'
      · exact ⟨b, List.mem_append_right _ List.mem_cons_self, rfl⟩
      · obtain ⟨x, hx, hlen⟩ := mem_mergeHorizontalBlocks_len (b₁ :: bs₁) bs₂ hb'
        exact ⟨x, List.mem_append.mpr ((List.mem_append.mp hx).imp
          id (fun h ↦ List.mem_cons_of_mem _ h)), hlen⟩
    · rcases List.mem_cons.mp hb with rfl | hb'
      · exact ⟨b₁, List.mem_append_left _ List.mem_cons_self, rfl⟩
      · obtain ⟨x, hx, hlen⟩ := mem_mergeHorizontalBlocks_len bs₁ bs₂ hb'
        exact ⟨x, List.mem_append.mpr ((List.mem_append.mp hx).imp
          (fun h ↦ List.mem_cons_of_mem _ h) (fun h ↦ List.mem_cons_of_mem _ h)), hlen⟩
termination_by bs₁ bs₂ => bs₁.length + bs₂.length

private lemma pairwise_mergeHorizontalBlocks :
    ∀ (bs₁ bs₂ : List HorizontalBlock),
      bs₁.Pairwise (fun b₁ b₂ ↦ b₂.len < b₁.len) →
      bs₂.Pairwise (fun b₁ b₂ ↦ b₂.len < b₁.len) →
      (mergeHorizontalBlocks bs₁ bs₂).Pairwise (fun b₁ b₂ ↦ b₂.len < b₁.len)
  | [], bs₂, _, h₂ => by rw [mergeHorizontalBlocks_nil_left]; exact h₂
  | b₁ :: bs₁, [], h₁, _ => by rw [mergeHorizontalBlocks_nil_right]; exact h₁
  | b₁ :: bs₁, b₂ :: bs₂, h₁, h₂ => by
    rw [mergeHorizontalBlocks_cons_cons]
    split_ifs with hlt₁ hlt₂
    · rw [List.pairwise_cons]
      refine ⟨fun x hx ↦ ?_, pairwise_mergeHorizontalBlocks bs₁ (b₂ :: bs₂)
        (List.pairwise_cons.mp h₁).2 h₂⟩
      obtain ⟨y, hy, hlen⟩ := mem_mergeHorizontalBlocks_len bs₁ (b₂ :: bs₂) hx
      rw [hlen]
      rcases List.mem_append.mp hy with hy₁ | hy₂
      · exact (List.pairwise_cons.mp h₁).1 y hy₁
      · rcases List.mem_cons.mp hy₂ with rfl | hy₂'
        · exact hlt₁
        · exact lt_trans ((List.pairwise_cons.mp h₂).1 y hy₂') hlt₁
    · rw [List.pairwise_cons]
      refine ⟨fun x hx ↦ ?_, pairwise_mergeHorizontalBlocks (b₁ :: bs₁) bs₂
        h₁ (List.pairwise_cons.mp h₂).2⟩
      obtain ⟨y, hy, hlen⟩ := mem_mergeHorizontalBlocks_len (b₁ :: bs₁) bs₂ hx
      rw [hlen]
      rcases List.mem_append.mp hy with hy₁ | hy₂
      · rcases List.mem_cons.mp hy₁ with rfl | hy₁'
        · exact hlt₂
        · exact lt_trans ((List.pairwise_cons.mp h₁).1 y hy₁') hlt₂
      · exact (List.pairwise_cons.mp h₂).1 y hy₂
    · have heq : b₁.len = b₂.len := by omega
      rw [List.pairwise_cons]
      refine ⟨fun x hx ↦ ?_, pairwise_mergeHorizontalBlocks bs₁ bs₂
        (List.pairwise_cons.mp h₁).2 (List.pairwise_cons.mp h₂).2⟩
      obtain ⟨y, hy, hlen⟩ := mem_mergeHorizontalBlocks_len bs₁ bs₂ hx
      rw [hlen]
      rcases List.mem_append.mp hy with hy₁ | hy₂
      · exact (List.pairwise_cons.mp h₁).1 y hy₁
      · exact heq ▸ (List.pairwise_cons.mp h₂).1 y hy₂
termination_by bs₁ bs₂ => bs₁.length + bs₂.length

lemma isChain_mergeHorizontalBlocks {bs₁ bs₂ : List HorizontalBlock}
    (h₁ : bs₁.IsChain (fun b₁ b₂ ↦ b₂.len < b₁.len))
    (h₂ : bs₂.IsChain (fun b₁ b₂ ↦ b₂.len < b₁.len)) :
    (mergeHorizontalBlocks bs₁ bs₂).IsChain (fun b₁ b₂ ↦ b₂.len < b₁.len) := by
  rw [isChain_len_iff_pairwise] at h₁ h₂ ⊢
  exact pairwise_mergeHorizontalBlocks bs₁ bs₂ h₁ h₂

lemma blocksTopWidth_mergeHorizontalBlocks (bs₁ bs₂ : List HorizontalBlock) :
    blocksTopWidth (mergeHorizontalBlocks bs₁ bs₂) =
      max (blocksTopWidth bs₁) (blocksTopWidth bs₂) := by
  cases bs₁ with
  | nil => simp
  | cons b₁ bs₁ =>
    cases bs₂ with
    | nil => simp
    | cons b₂ bs₂ =>
      rw [mergeHorizontalBlocks_cons_cons]
      split_ifs with h₁ h₂
      · simp; omega
      · simp; omega
      · change b₁.len = max b₁.len b₂.len; omega

lemma mergeHorizontalBlocks_corner {bs₁ bs₂ : List HorizontalBlock}
    {C₁ C₂ : Finset ℕ}
    (hcor₁ : ∀ b ∈ bs₁, b.len - 1 ∈ C₁) (hcor₂ : ∀ b ∈ bs₂, b.len - 1 ∈ C₂) :
    ∀ b ∈ mergeHorizontalBlocks bs₁ bs₂, b.len - 1 ∈ C₁ ∪ C₂ := by
  intro b hb
  obtain ⟨x, hx, hlen⟩ := mem_mergeHorizontalBlocks_len bs₁ bs₂ hb
  rw [hlen]
  rcases List.mem_append.mp hx with hx₁ | hx₂
  · exact Finset.mem_union_left C₂ (hcor₁ x hx₁)
  · exact Finset.mem_union_right C₁ (hcor₂ x hx₂)

lemma sum_area_mergeHorizontalBlocks :
    ∀ bs₁ bs₂ : List HorizontalBlock,
      ((mergeHorizontalBlocks bs₁ bs₂).map fun b ↦ b.len * b.height).sum =
        (bs₁.map fun b ↦ b.len * b.height).sum + (bs₂.map fun b ↦ b.len * b.height).sum
  | [], bs₂ => by simp
  | b₁ :: bs₁, [] => by simp
  | b₁ :: bs₁, b₂ :: bs₂ => by
    rw [mergeHorizontalBlocks_cons_cons]
    by_cases h₁ : b₂.len < b₁.len
    · rw [ite_eq_left h₁, List.map_cons, List.sum_cons,
        sum_area_mergeHorizontalBlocks bs₁ (b₂ :: bs₂)]
      simp only [List.map_cons, List.sum_cons]; ring
    · by_cases h₂ : b₁.len < b₂.len
      · rw [ite_eq_right h₁, ite_eq_left h₂, List.map_cons, List.sum_cons,
          sum_area_mergeHorizontalBlocks (b₁ :: bs₁) bs₂]
        simp only [List.map_cons, List.sum_cons]; ring
      · have heq : b₁.len = b₂.len := by omega
        rw [ite_eq_right h₁, ite_eq_right h₂, List.map_cons, List.sum_cons,
          sum_area_mergeHorizontalBlocks bs₁ bs₂]
        change b₁.len * (b₁.height + b₂.height) + _ = _
        simp only [List.map_cons, List.sum_cons, heq]; ring
termination_by bs₁ bs₂ => bs₁.length + bs₂.length

lemma mergeHorizontalBlocks_assoc :
    ∀ (bs₁ bs₂ bs₃ : List HorizontalBlock),
      mergeHorizontalBlocks (mergeHorizontalBlocks bs₁ bs₂) bs₃ =
        mergeHorizontalBlocks bs₁ (mergeHorizontalBlocks bs₂ bs₃)
  | [], bs₂, bs₃ => by simp
  | b₁ :: bs₁, [], bs₃ => by simp
  | b₁ :: bs₁, b₂ :: bs₂, [] => by simp
  | b₁ :: bs₁, b₂ :: bs₂, b₃ :: bs₃ => by
    rw [mergeHorizontalBlocks_cons_cons b₁ b₂, mergeHorizontalBlocks_cons_cons b₂ b₃]
    by_cases h₁₂ : b₂.len < b₁.len
    · rw [ite_eq_left h₁₂]
      by_cases h₂₃ : b₃.len < b₂.len
      · rw [ite_eq_left h₂₃, mergeHorizontalBlocks_cons_cons b₁ b₃, ite_eq_left (lt_trans h₂₃ h₁₂),
          mergeHorizontalBlocks_cons_cons b₁ b₂, ite_eq_left h₁₂]
        congr 1
        have hih := mergeHorizontalBlocks_assoc bs₁ (b₂ :: bs₂) (b₃ :: bs₃)
        rwa [mergeHorizontalBlocks_cons_cons b₂ b₃, ite_eq_left h₂₃] at hih
      · by_cases h₃₂ : b₂.len < b₃.len
        · rw [ite_eq_right h₂₃, ite_eq_left h₃₂, mergeHorizontalBlocks_cons_cons b₁ b₃,
            mergeHorizontalBlocks_cons_cons b₁ b₃]
          by_cases h₁₃ : b₃.len < b₁.len
          · rw [ite_eq_left h₁₃, ite_eq_left h₁₃]
            congr 1
            have hih := mergeHorizontalBlocks_assoc bs₁ (b₂ :: bs₂) (b₃ :: bs₃)
            rwa [mergeHorizontalBlocks_cons_cons b₂ b₃, ite_eq_right h₂₃, ite_eq_left h₃₂] at hih
          · by_cases h₃₁ : b₁.len < b₃.len
            · rw [ite_eq_right h₁₃, ite_eq_left h₃₁, ite_eq_right h₁₃, ite_eq_left h₃₁]
              congr 1
              have hih := mergeHorizontalBlocks_assoc (b₁ :: bs₁) (b₂ :: bs₂) bs₃
              rwa [mergeHorizontalBlocks_cons_cons b₁ b₂, ite_eq_left h₁₂] at hih
            · rw [ite_eq_right h₁₃, ite_eq_right h₃₁, ite_eq_right h₁₃, ite_eq_right h₃₁]
              congr 1
              exact mergeHorizontalBlocks_assoc bs₁ (b₂ :: bs₂) bs₃
        · have heq : b₂.len = b₃.len := by omega
          rw [ite_eq_right h₂₃, ite_eq_right h₃₂, mergeHorizontalBlocks_cons_cons b₁ b₃,
            ite_eq_left (heq ▸ h₁₂),
            mergeHorizontalBlocks_cons_cons b₁ (glueEqualWidthBlocks b₂ b₃),
            ite_eq_left (by change b₂.len < b₁.len; exact h₁₂)]
          congr 1
          have hih := mergeHorizontalBlocks_assoc bs₁ (b₂ :: bs₂) (b₃ :: bs₃)
          rwa [mergeHorizontalBlocks_cons_cons b₂ b₃, ite_eq_right h₂₃, ite_eq_right h₃₂] at hih
    · by_cases h₂₁ : b₁.len < b₂.len
      · rw [ite_eq_right h₁₂, ite_eq_left h₂₁]
        by_cases h₂₃ : b₃.len < b₂.len
        · rw [ite_eq_left h₂₃, mergeHorizontalBlocks_cons_cons b₂ b₃, ite_eq_left h₂₃,
            mergeHorizontalBlocks_cons_cons b₁ b₂, ite_eq_right h₁₂, ite_eq_left h₂₁,
            mergeHorizontalBlocks_assoc (b₁ :: bs₁) bs₂ (b₃ :: bs₃)]
        · by_cases h₃₂ : b₂.len < b₃.len
          · rw [ite_eq_right h₂₃, ite_eq_left h₃₂, mergeHorizontalBlocks_cons_cons b₂ b₃,
              ite_eq_right h₂₃, ite_eq_left h₃₂, mergeHorizontalBlocks_cons_cons b₁ b₃,
              ite_eq_right (by omega : ¬ b₃.len < b₁.len), ite_eq_left (lt_trans h₂₁ h₃₂)]
            congr 1
            have hih := mergeHorizontalBlocks_assoc (b₁ :: bs₁) (b₂ :: bs₂) bs₃
            rwa [mergeHorizontalBlocks_cons_cons b₁ b₂, ite_eq_right h₁₂, ite_eq_left h₂₁] at hih
          · rw [ite_eq_right h₂₃, ite_eq_right h₃₂, mergeHorizontalBlocks_cons_cons b₂ b₃,
              ite_eq_right h₂₃, ite_eq_right h₃₂,
              mergeHorizontalBlocks_cons_cons b₁ (glueEqualWidthBlocks b₂ b₃),
              ite_eq_right (by change ¬ b₂.len < b₁.len; exact h₁₂),
              ite_eq_left (by change b₁.len < b₂.len; exact h₂₁),
              mergeHorizontalBlocks_assoc (b₁ :: bs₁) bs₂ bs₃]
      · have heq₁₂ : b₁.len = b₂.len := by omega
        rw [ite_eq_right h₁₂, ite_eq_right h₂₁]
        by_cases h₂₃ : b₃.len < b₂.len
        · rw [ite_eq_left h₂₃, mergeHorizontalBlocks_cons_cons (glueEqualWidthBlocks b₁ b₂) b₃,
            ite_eq_left (by change b₃.len < b₁.len; omega),
            mergeHorizontalBlocks_cons_cons b₁ b₂, ite_eq_right h₁₂, ite_eq_right h₂₁,
            mergeHorizontalBlocks_assoc bs₁ bs₂ (b₃ :: bs₃)]
        · by_cases h₃₂ : b₂.len < b₃.len
          · rw [ite_eq_right h₂₃, ite_eq_left h₃₂,
              mergeHorizontalBlocks_cons_cons (glueEqualWidthBlocks b₁ b₂) b₃,
              ite_eq_right (by change ¬ b₃.len < b₁.len; omega),
              ite_eq_left (by change b₁.len < b₃.len; omega),
              mergeHorizontalBlocks_cons_cons b₁ b₃,
              ite_eq_right (by omega : ¬ b₃.len < b₁.len), ite_eq_left (heq₁₂ ▸ h₃₂)]
            congr 1
            have hih := mergeHorizontalBlocks_assoc (b₁ :: bs₁) (b₂ :: bs₂) bs₃
            rwa [mergeHorizontalBlocks_cons_cons b₁ b₂, ite_eq_right h₁₂, ite_eq_right h₂₁] at hih
          · rw [ite_eq_right h₂₃, ite_eq_right h₃₂,
              mergeHorizontalBlocks_cons_cons (glueEqualWidthBlocks b₁ b₂) b₃,
              ite_eq_right (by change ¬ b₃.len < b₁.len; omega),
              ite_eq_right (by change ¬ b₁.len < b₃.len; omega),
              mergeHorizontalBlocks_cons_cons b₁ (glueEqualWidthBlocks b₂ b₃),
              ite_eq_right (by change ¬ b₂.len < b₁.len; exact h₁₂),
              ite_eq_right (by change ¬ b₁.len < b₂.len; exact h₂₁)]
            congr 1
            · exact glueEqualWidthBlocks_assoc b₁ b₂ b₃
            · exact mergeHorizontalBlocks_assoc bs₁ bs₂ bs₃

/-- The horizontal-block pairing $\Phi \colon \mathcal{MP} \times \mathcal{MP} \to \mathcal{MP}$
of Definition 1.5: glue horizontal blocks in descending order of width (placing blocks of `p₁`
above equal-width blocks of `p₂`), keeping row markings in each block, and taking the union of
column markings. -/
def phi (p₁ p₂ : MarkedPartition) : MarkedPartition :=
  markedPartitionOfBlocks
    { blocks := mergeHorizontalBlocks (toHorizontalBlocks p₁) (toHorizontalBlocks p₂)
      colMarks := p₁.colMarks ∪ p₂.colMarks
      chain_len := isChain_mergeHorizontalBlocks
        (chain_len_toHorizontalBlocks p₁) (chain_len_toHorizontalBlocks p₂)
      colMarks_lt := fun j hj ↦ by
        rw [blocksTopWidth_mergeHorizontalBlocks, blocksTopWidth_toHorizontalBlocks,
          blocksTopWidth_toHorizontalBlocks]
        rcases Finset.mem_union.mp hj with hj₁ | hj₂
        · exact lt_of_lt_of_le ((isDistinctColMarking_iff.mp p₁.isDistinctCol).1 j hj₁)
            (le_max_left _ _)
        · exact lt_of_lt_of_le ((isDistinctColMarking_iff.mp p₂.isDistinctCol).1 j hj₂)
            (le_max_right _ _)
      colMarks_corner := mergeHorizontalBlocks_corner
        (markedPartitionBlocksEquiv p₁).colMarks_corner
        (markedPartitionBlocksEquiv p₂).colMarks_corner }

lemma toHorizontalBlocks_phi (p₁ p₂ : MarkedPartition) :
    toHorizontalBlocks (phi p₁ p₂) =
      mergeHorizontalBlocks (toHorizontalBlocks p₁) (toHorizontalBlocks p₂) := by
  dsimp only [phi]
  exact toHorizontalBlocks_markedPartitionOfBlocks _

@[simp]
lemma colMarks_phi (p₁ p₂ : MarkedPartition) :
    (phi p₁ p₂).colMarks = p₁.colMarks ∪ p₂.colMarks := rfl

@[simp]
lemma phi_empty_left (p : MarkedPartition) : phi ∅ p = p := by
  apply markedPartitionBlocksEquiv.injective
  refine MarkedPartitionBlockData.ext ?_ ?_
  · change toHorizontalBlocks (phi ∅ p) = toHorizontalBlocks p
    rw [toHorizontalBlocks_phi, toHorizontalBlocks_empty, mergeHorizontalBlocks_nil_left]
  · change (phi ∅ p).colMarks = p.colMarks
    rw [colMarks_phi, empty_colMarks, Finset.empty_union]

@[simp]
lemma phi_empty_right (p : MarkedPartition) : phi p ∅ = p := by
  apply markedPartitionBlocksEquiv.injective
  refine MarkedPartitionBlockData.ext ?_ ?_
  · change toHorizontalBlocks (phi p ∅) = toHorizontalBlocks p
    rw [toHorizontalBlocks_phi, toHorizontalBlocks_empty, mergeHorizontalBlocks_nil_right]
  · change (phi p ∅).colMarks = p.colMarks
    rw [colMarks_phi, empty_colMarks, Finset.union_empty]

theorem phi_assoc (p₁ p₂ p₃ : MarkedPartition) :
    phi (phi p₁ p₂) p₃ = phi p₁ (phi p₂ p₃) := by
  apply markedPartitionBlocksEquiv.injective
  refine MarkedPartitionBlockData.ext ?_ ?_
  · change toHorizontalBlocks (phi (phi p₁ p₂) p₃) = toHorizontalBlocks (phi p₁ (phi p₂ p₃))
    simp only [toHorizontalBlocks_phi]
    exact mergeHorizontalBlocks_assoc _ _ _
  · change (phi (phi p₁ p₂) p₃).colMarks = (phi p₁ (phi p₂ p₃)).colMarks
    simp [Finset.union_assoc]

@[simp]
theorem phi_size (p₁ p₂ : MarkedPartition) :
    (phi p₁ p₂).size = p₁.size + p₂.size := by
  rw [size_eq_sum_blocks, toHorizontalBlocks_phi, sum_area_mergeHorizontalBlocks,
    ← size_eq_sum_blocks, ← size_eq_sum_blocks]

theorem phi_eq_empty_iff {p₁ p₂ : MarkedPartition} :
    phi p₁ p₂ = ∅ ↔ p₁ = ∅ ∧ p₂ = ∅ := by
  refine ⟨fun h ↦ ?_, fun ⟨h₁, h₂⟩ ↦ by simp [h₁, h₂]⟩
  have hsz : p₁.size + p₂.size = 0 := by
    rw [← phi_size, h, size_empty]
  have hp₁ : p₁.size = 0 := by omega
  have hp₂ : p₂.size = 0 := by omega
  exact ⟨size_eq_zero_iff.mp hp₁, size_eq_zero_iff.mp hp₂⟩

private lemma blocksRowLens_mergeHorizontalBlocks_comm :
    ∀ bs₁ bs₂ : List HorizontalBlock,
      blocksRowLens (mergeHorizontalBlocks bs₁ bs₂) =
        blocksRowLens (mergeHorizontalBlocks bs₂ bs₁)
  | [], bs₂ => by simp
  | b₁ :: bs₁, [] => by simp
  | b₁ :: bs₁, b₂ :: bs₂ => by
    rw [mergeHorizontalBlocks_cons_cons b₁ b₂, mergeHorizontalBlocks_cons_cons b₂ b₁]
    by_cases h₁₂ : b₂.len < b₁.len
    · rw [ite_eq_left h₁₂, ite_eq_right (by omega : ¬ b₁.len < b₂.len),
        ite_eq_left h₁₂, blocksRowLens_cons, blocksRowLens_cons,
        blocksRowLens_mergeHorizontalBlocks_comm bs₁ (b₂ :: bs₂)]
    · by_cases h₂₁ : b₁.len < b₂.len
      · rw [ite_eq_right h₁₂, ite_eq_left h₂₁, ite_eq_left h₂₁,
          blocksRowLens_cons, blocksRowLens_cons,
          blocksRowLens_mergeHorizontalBlocks_comm (b₁ :: bs₁) bs₂]
      · have heq : b₁.len = b₂.len := by omega
        rw [ite_eq_right h₁₂, ite_eq_right h₂₁, ite_eq_right h₂₁, ite_eq_right h₁₂,
          blocksRowLens_cons, blocksRowLens_cons]
        change List.replicate (b₁.height + b₂.height) b₁.len ++
            blocksRowLens (mergeHorizontalBlocks bs₁ bs₂) =
          List.replicate (b₂.height + b₁.height) b₂.len ++
            blocksRowLens (mergeHorizontalBlocks bs₂ bs₁)
        rw [heq, Nat.add_comm b₁.height b₂.height,
          blocksRowLens_mergeHorizontalBlocks_comm bs₁ bs₂]
termination_by bs₁ bs₂ => bs₁.length + bs₂.length

theorem phi_diagram_comm (p₁ p₂ : MarkedPartition) :
    (phi p₁ p₂).diagram = (phi p₂ p₁).diagram := by
  apply YoungDiagram.equivListRowLens.injective
  apply Subtype.ext
  change (phi p₁ p₂).diagram.rowLens = (phi p₂ p₁).diagram.rowLens
  rw [← blocksRowLens_toHorizontalBlocks, ← blocksRowLens_toHorizontalBlocks,
    toHorizontalBlocks_phi, toHorizontalBlocks_phi]
  exact blocksRowLens_mergeHorizontalBlocks_comm _ _

theorem phi_colMarks_comm (p₁ p₂ : MarkedPartition) :
    (phi p₁ p₂).colMarks = (phi p₂ p₁).colMarks := by
  simp [Finset.union_comm]

theorem phi_noncomm_witness :
    ∃ p₁ p₂ : MarkedPartition, phi p₁ p₂ ≠ phi p₂ p₁ := by
  let b₁ : HorizontalBlock := ⟨1, 1, {0}, Nat.one_pos, Nat.one_pos, by decide, by decide⟩
  let b₂ : HorizontalBlock := ⟨1, 2, {1}, Nat.one_pos, Nat.two_pos, by decide, by decide⟩
  let p₁ : MarkedPartition := markedPartitionOfBlocks
    ⟨[b₁], {0}, List.isChain_singleton _, by decide, by decide⟩
  let p₂ : MarkedPartition := markedPartitionOfBlocks
    ⟨[b₂], {0}, List.isChain_singleton _, by decide, by decide⟩
  refine ⟨p₁, p₂, fun h ↦ ?_⟩
  have hrm := congrArg MarkedPartition.rowMarks h
  simp only [phi, markedPartitionOfBlocks_rowMarks] at hrm
  rw [toHorizontalBlocks_markedPartitionOfBlocks, toHorizontalBlocks_markedPartitionOfBlocks,
    mergeHorizontalBlocks_cons_cons, ite_eq_right (lt_irrefl 1), ite_eq_right (lt_irrefl 1),
    mergeHorizontalBlocks_nil_left, mergeHorizontalBlocks_cons_cons, ite_eq_right (lt_irrefl 1),
    ite_eq_right (lt_irrefl 1), mergeHorizontalBlocks_nil_left, blocksGlobalRowMarks_cons,
    blocksGlobalRowMarks_nil, blocksGlobalRowMarks_cons, blocksGlobalRowMarks_nil,
    shiftFinset_empty, Finset.union_empty, shiftFinset_empty, Finset.union_empty] at hrm
  dsimp only [glueEqualWidthBlocks] at hrm
  have h0 : (0 : ℕ) ∈ b₁.rowMarks ∪ shiftFinset b₁.height b₂.rowMarks := by decide
  rw [hrm] at h0
  revert h0
  decide

/-! ### Section 2: Partition Stuffle Multiplicity (Definition 1.8) -/

/-- Set of pairs `(p₁, p₂) ∈ MP_{w₁} × MP_{w₂}` such that `phi p₁ p₂ = p`. -/
def partitionStufflePreimage (w₁ w₂ : SZWord) (p : MarkedPartition) :
    Set (MarkedPartition × MarkedPartition) :=
  {q | mpType q.1 = w₁ ∧ mpType q.2 = w₂ ∧ phi q.1 q.2 = p}

@[simp, grind =]
lemma mem_partitionStufflePreimage {w₁ w₂ : SZWord} {p : MarkedPartition}
    {q : MarkedPartition × MarkedPartition} :
    q ∈ partitionStufflePreimage w₁ w₂ p ↔ mpType q.1 = w₁ ∧ mpType q.2 = w₂ ∧ phi q.1 q.2 = p :=
  Iff.rfl

lemma finite_partitionStufflePreimage (w₁ w₂ : SZWord) (p : MarkedPartition) :
    (partitionStufflePreimage w₁ w₂ p).Finite := by
  have hsub : partitionStufflePreimage w₁ w₂ p ⊆
      ({q | q.size ≤ p.size} ×ˢ {q | q.size ≤ p.size}) := by
    rintro ⟨p₁, p₂⟩ ⟨_, _, hphi⟩
    have hsz : p₁.size + p₂.size = p.size := by rw [← phi_size, hphi]
    exact ⟨Nat.le.intro (by exact hsz), Nat.le.intro (by rw [Nat.add_comm]; exact hsz)⟩
  exact ((finite_markedPartitions_size_le p.size).prod
    (finite_markedPartitions_size_le p.size)).subset hsub

/-- Combinatorial stuffle multiplicity $m_{w_1, w_2; \widehat{p}}$ counting pairs
$(\widehat{p}_1, \widehat{p}_2) \in \mathcal{MP}_{w_1} \times \mathcal{MP}_{w_2}$ with
$\Phi(\widehat{p}_1, \widehat{p}_2) = \widehat{p}$. -/
noncomputable def partitionStuffleMult (w₁ w₂ : SZWord) (p : MarkedPartition) : ℕ :=
  (finite_partitionStufflePreimage w₁ w₂ p).toFinset.card

lemma partitionStuffleMult_def (w₁ w₂ : SZWord) (p : MarkedPartition) :
    partitionStuffleMult w₁ w₂ p =
      (finite_partitionStufflePreimage w₁ w₂ p).toFinset.card := rfl

lemma partitionStuffleMult_eq_ncard (w₁ w₂ : SZWord) (p : MarkedPartition) :
    partitionStuffleMult w₁ w₂ p = (partitionStufflePreimage w₁ w₂ p).ncard := by
  rw [partitionStuffleMult_def, Set.ncard_def, Set.Finite.encard_eq_coe_toFinset_card,
    ENat.toNat_natCast]

lemma partitionStuffleMult_empty_left {w₁ : SZWord} (w₂ : SZWord) (p : MarkedPartition)
    (hw₁ : w₁ = 1) :
    partitionStuffleMult w₁ w₂ p = kroneckerDelta (mpType p = w₂) := by
  subst hw₁
  rw [partitionStuffleMult_def, kroneckerDelta_def]
  by_cases h : mpType p = w₂
  · rw [ite_eq_left h]
    have hsing : (finite_partitionStufflePreimage 1 w₂ p).toFinset = {(∅, p)} := by
      ext ⟨p₁, p₂⟩
      simp only [Set.Finite.mem_toFinset, partitionStufflePreimage, Set.mem_ofPred_eq,
        mpType_eq_one_iff, Finset.mem_singleton, Prod.mk.injEq]
      refine ⟨?_, ?_⟩
      · rintro ⟨rfl, _, hphi⟩
        rw [phi_empty_left] at hphi
        exact ⟨rfl, hphi⟩
      · rintro ⟨rfl, rfl⟩
        exact ⟨rfl, h, phi_empty_left _⟩
    rw [hsing, Finset.card_singleton]
  · rw [ite_eq_right h]
    have hemp : (finite_partitionStufflePreimage 1 w₂ p).toFinset = ∅ := by
      ext ⟨p₁, p₂⟩
      simp only [Set.Finite.mem_toFinset, partitionStufflePreimage, Set.mem_ofPred_eq,
        mpType_eq_one_iff, Finset.notMem_empty, iff_false]
      rintro ⟨rfl, hw₂, hphi⟩
      rw [phi_empty_left] at hphi
      exact h (hphi ▸ hw₂)
    rw [hemp, Finset.card_empty]

lemma partitionStuffleMult_empty_right (w₁ : SZWord) {w₂ : SZWord} (p : MarkedPartition)
    (hw₂ : w₂ = 1) :
    partitionStuffleMult w₁ w₂ p = kroneckerDelta (mpType p = w₁) := by
  subst hw₂
  rw [partitionStuffleMult_def, kroneckerDelta_def]
  by_cases h : mpType p = w₁
  · rw [ite_eq_left h]
    have hsing : (finite_partitionStufflePreimage w₁ 1 p).toFinset = {(p, ∅)} := by
      ext ⟨p₁, p₂⟩
      simp only [Set.Finite.mem_toFinset, partitionStufflePreimage, Set.mem_ofPred_eq,
        mpType_eq_one_iff, Finset.mem_singleton, Prod.mk.injEq]
      refine ⟨?_, ?_⟩
      · rintro ⟨_, rfl, hphi⟩
        rw [phi_empty_right] at hphi
        exact ⟨hphi, rfl⟩
      · rintro ⟨rfl, rfl⟩
        exact ⟨h, rfl, phi_empty_right _⟩
    rw [hsing, Finset.card_singleton]
  · rw [ite_eq_right h]
    have hemp : (finite_partitionStufflePreimage w₁ 1 p).toFinset = ∅ := by
      ext ⟨p₁, p₂⟩
      simp only [Set.Finite.mem_toFinset, partitionStufflePreimage, Set.mem_ofPred_eq,
        mpType_eq_one_iff, Finset.notMem_empty, iff_false]
      rintro ⟨hw₁, rfl, hphi⟩
      rw [phi_empty_right] at hphi
      exact h (hphi ▸ hw₁)
    rw [hemp, Finset.card_empty]

lemma partitionStuffleMult_empty_target (w₁ w₂ : SZWord) :
    partitionStuffleMult w₁ w₂ ∅ = kroneckerDelta (w₁ = 1 ∧ w₂ = 1) := by
  rw [partitionStuffleMult_def, kroneckerDelta_def]
  by_cases h : w₁ = 1 ∧ w₂ = 1
  · rcases h with ⟨rfl, rfl⟩
    rw [ite_eq_left ⟨rfl, rfl⟩]
    have hsing : (finite_partitionStufflePreimage 1 1 ∅).toFinset = {(∅, ∅)} := by
      ext ⟨p₁, p₂⟩
      simp only [Set.Finite.mem_toFinset, partitionStufflePreimage, Set.mem_ofPred_eq,
        mpType_eq_one_iff, phi_eq_empty_iff, Finset.mem_singleton, Prod.mk.injEq]
      tauto
    rw [hsing, Finset.card_singleton]
  · rw [ite_eq_right h]
    have hemp : (finite_partitionStufflePreimage w₁ w₂ ∅).toFinset = ∅ := by
      ext ⟨p₁, p₂⟩
      simp only [Set.Finite.mem_toFinset, partitionStufflePreimage, Set.mem_ofPred_eq,
        phi_eq_empty_iff, Finset.notMem_empty, iff_false]
      rintro ⟨h₁, h₂, rfl, rfl⟩
      exact h ⟨by simpa using h₁.symm, by simpa using h₂.symm⟩
    rw [hemp, Finset.card_empty]

/-! ### Section 3: Minimal-Block Peeling Operations (Definition 3.1 & Remark 3.3) -/

/-- Minimal part (minimal horizontal-block width) $\mathrm{sm}(\widehat{p})$ of `p`
(`0` if `p = ∅`). -/
def smPart (p : MarkedPartition) : ℕ :=
  match (toHorizontalBlocks p).getLast? with
  | none => 0
  | some b => b.len

lemma smPart_def (p : MarkedPartition) :
    smPart p = match (toHorizontalBlocks p).getLast? with | none => 0 | some b => b.len := rfl

@[simp] lemma smPart_empty : smPart ∅ = 0 := by simp [smPart_def]

lemma smPart_pos_iff {p : MarkedPartition} : 0 < smPart p ↔ p ≠ ∅ := by
  rw [smPart_def, ne_eq, ← toHorizontalBlocks_eq_nil_iff]
  cases h : toHorizontalBlocks p with
  | nil => simp
  | cons b bs =>
    have hne : b :: bs ≠ [] := List.cons_ne_nil b bs
    rw [List.getLast?_eq_some_getLast hne]
    simpa [hne] using (List.getLast (b :: bs) hne).len_pos

lemma smPart_eq_zero_iff {p : MarkedPartition} : smPart p = 0 ↔ p = ∅ := by
  have h := not_congr (@smPart_pos_iff p)
  simpa using h

/-- Minimal-block column markings
$\mathcal{C}(\widehat{p}) = \{j \in C(\widehat{p}) \mid j < \mathrm{sm}(\widehat{p})\}$
(using 0-indexed coordinates `{0, ..., sm(p) - 1}`). -/
def minColMarks (p : MarkedPartition) : Finset ℕ :=
  p.colMarks.filter (· < smPart p)

lemma minColMarks_def (p : MarkedPartition) :
    minColMarks p = p.colMarks.filter (· < smPart p) := rfl

@[simp] lemma minColMarks_empty : minColMarks ∅ = ∅ := by simp [minColMarks_def]

private lemma smPart_eq_getLast_len {p : MarkedPartition} (hne : toHorizontalBlocks p ≠ []) :
    smPart p = ((toHorizontalBlocks p).getLast hne).len := by
  rw [smPart_def, List.getLast?_eq_some_getLast hne]

/-- Block-level data for `(p)₋₁` obtained by dropping the minimal horizontal block of `p` and
keeping only column markings `≥ smPart p`. -/
def dropMinBlockData (p : MarkedPartition) (hne : toHorizontalBlocks p ≠ []) :
    MarkedPartitionBlockData where
  blocks := (toHorizontalBlocks p).dropLast
  colMarks := p.colMarks.filter (smPart p ≤ ·)
  chain_len := by
    have hch := chain_len_toHorizontalBlocks p
    rw [isChain_len_iff_pairwise] at hch ⊢
    exact hch.sublist (List.dropLast_sublist _)
  colMarks_lt := fun j hj ↦ by
    have hj₁ := (Finset.mem_filter.mp hj).1
    have hlt := (markedPartitionBlocksEquiv p).colMarks_lt j hj₁
    have hlt' : j < blocksTopWidth (toHorizontalBlocks p) := hlt
    have hsm_eq : smPart p = ((toHorizontalBlocks p).getLast hne).len :=
      smPart_eq_getLast_len hne
    rcases hcons : toHorizontalBlocks p with _ | ⟨b, bs⟩
    · exact absurd hcons hne
    · cases bs with
      | nil =>
        have hj₂ := (Finset.mem_filter.mp hj).2
        have hlast_eq : (toHorizontalBlocks p).getLast hne = b := by simp [hcons]
        have hjlt : j < b.len := by simpa [hcons] using hlt'
        rw [hsm_eq, hlast_eq] at hj₂
        omega
      | cons b₂ bs' =>
        have htop : blocksTopWidth (b :: b₂ :: bs').dropLast = b.len := rfl
        rw [htop]
        simpa [hcons, blocksTopWidth_cons] using hlt'
  colMarks_corner := fun b' hb' ↦ by
    have hmem : b' ∈ toHorizontalBlocks p := (List.dropLast_sublist _).mem hb'
    refine Finset.mem_filter.mpr
      ⟨(markedPartitionBlocksEquiv p).colMarks_corner b' hmem, ?_⟩
    have happ : (toHorizontalBlocks p).dropLast ++ [(toHorizontalBlocks p).getLast hne] =
        toHorizontalBlocks p := List.dropLast_append_getLast hne
    have hpw := (isChain_len_iff_pairwise _).mp (chain_len_toHorizontalBlocks p)
    rw [← happ, List.pairwise_append] at hpw
    have hlast_lt : ((toHorizontalBlocks p).getLast hne).len < b'.len :=
      hpw.2.2 b' hb' ((toHorizontalBlocks p).getLast hne) List.mem_cons_self
    rw [smPart_eq_getLast_len hne]
    omega

/-- Remove the minimal horizontal block and its column markings $\mathcal{C}(\widehat{p})$
to form $(\widehat{p})_{-1}$. -/
def dropMinBlock (p : MarkedPartition) : MarkedPartition :=
  if h : toHorizontalBlocks p = [] then ∅
  else markedPartitionOfBlocks (dropMinBlockData p h)

/-- Block-level data for `(p)₁` consisting of the minimal horizontal block of `p` together with its
column markings `minColMarks p`. -/
def minBlockData (p : MarkedPartition) (hne : toHorizontalBlocks p ≠ []) :
    MarkedPartitionBlockData where
  blocks := [(toHorizontalBlocks p).getLast hne]
  colMarks := minColMarks p
  chain_len := List.isChain_singleton _
  colMarks_lt := fun j hj ↦ by
    have hj₂ := (Finset.mem_filter.mp hj).2
    rw [smPart_eq_getLast_len hne] at hj₂
    simpa [blocksTopWidth_cons] using hj₂
  colMarks_corner := fun b' hb' ↦ by
    rw [List.mem_singleton] at hb'; subst hb'
    refine Finset.mem_filter.mpr ⟨?_, ?_⟩
    · exact (markedPartitionBlocksEquiv p).colMarks_corner _ (List.getLast_mem hne)
    · rw [smPart_eq_getLast_len hne]
      exact Nat.sub_lt ((toHorizontalBlocks p).getLast hne).len_pos Nat.one_pos

/-- Extract the minimal horizontal block together with its column markings
$\mathcal{C}(\widehat{p})$ to form $(\widehat{p})_1$. -/
def minBlock (p : MarkedPartition) : MarkedPartition :=
  if h : toHorizontalBlocks p = [] then ∅
  else markedPartitionOfBlocks (minBlockData p h)

@[simp] lemma dropMinBlock_empty : dropMinBlock ∅ = ∅ := by
  rw [dropMinBlock, dite_eq_left toHorizontalBlocks_empty]

@[simp] lemma minBlock_empty : minBlock ∅ = ∅ := by
  rw [minBlock, dite_eq_left toHorizontalBlocks_empty]

/-- Remove column markings belonging to a given finite set `S` from `p` (keeping diagram,
row markings, and remaining column markings), assuming all corners of `p` stay marked. -/
def eraseColMarks (p : MarkedPartition) (S : Finset ℕ)
    (hcor : ∀ b ∈ toHorizontalBlocks p, b.len - 1 ∈ p.colMarks \ S) : MarkedPartition :=
  markedPartitionOfBlocks
    { blocks := toHorizontalBlocks p
      colMarks := p.colMarks \ S
      chain_len := chain_len_toHorizontalBlocks p
      colMarks_lt := fun j hj ↦
        (markedPartitionBlocksEquiv p).colMarks_lt j (Finset.mem_sdiff.mp hj).1
      colMarks_corner := hcor }

@[simp]
lemma toHorizontalBlocks_eraseColMarks (p : MarkedPartition) (S : Finset ℕ)
    (hcor : ∀ b ∈ toHorizontalBlocks p, b.len - 1 ∈ p.colMarks \ S) :
    toHorizontalBlocks (eraseColMarks p S hcor) = toHorizontalBlocks p :=
  toHorizontalBlocks_markedPartitionOfBlocks _

@[simp]
lemma colMarks_eraseColMarks (p : MarkedPartition) (S : Finset ℕ)
    (hcor : ∀ b ∈ toHorizontalBlocks p, b.len - 1 ∈ p.colMarks \ S) :
    (eraseColMarks p S hcor).colMarks = p.colMarks \ S := rfl

lemma toHorizontalBlocks_dropMinBlock (p : MarkedPartition) :
    toHorizontalBlocks (dropMinBlock p) = (toHorizontalBlocks p).dropLast := by
  rw [dropMinBlock]
  split_ifs with h
  · rw [h, toHorizontalBlocks_empty, List.dropLast_nil]
  · rw [toHorizontalBlocks_markedPartitionOfBlocks]; rfl

lemma colMarks_dropMinBlock (p : MarkedPartition) :
    (dropMinBlock p).colMarks = p.colMarks.filter (smPart p ≤ ·) := by
  rw [dropMinBlock]
  split_ifs with h
  · have hp : p = ∅ := toHorizontalBlocks_eq_nil_iff.mp h
    subst hp; simp
  · rfl

lemma toHorizontalBlocks_minBlock (p : MarkedPartition) :
    toHorizontalBlocks (minBlock p) =
      match (toHorizontalBlocks p).getLast? with | none => [] | some b => [b] := by
  rw [minBlock]
  split_ifs with h
  · rw [h, toHorizontalBlocks_empty, List.getLast?_nil]
  · rw [toHorizontalBlocks_markedPartitionOfBlocks, List.getLast?_eq_some_getLast h]; rfl

@[simp]
lemma colMarks_minBlock (p : MarkedPartition) :
    (minBlock p).colMarks = minColMarks p := by
  rw [minBlock]
  split_ifs with h
  · have hp : p = ∅ := toHorizontalBlocks_eq_nil_iff.mp h
    subst hp; simp
  · rfl

private lemma mergeHorizontalBlocks_append_last :
    ∀ (bs : List HorizontalBlock) (lastB : HorizontalBlock),
      (bs ++ [lastB]).IsChain (fun b₁ b₂ ↦ b₂.len < b₁.len) →
      mergeHorizontalBlocks bs [lastB] = bs ++ [lastB]
  | [], lastB, _ => by simp
  | b :: bs, lastB, hch => by
    have hpw := (isChain_len_iff_pairwise _).mp hch
    rw [List.cons_append, List.pairwise_cons] at hpw
    have hlt : lastB.len < b.len := hpw.1 lastB (List.mem_append_right _ List.mem_cons_self)
    rw [mergeHorizontalBlocks_cons_cons, ite_eq_left hlt, List.cons_append]
    congr 1
    exact mergeHorizontalBlocks_append_last bs lastB
      ((isChain_len_iff_pairwise _).mpr hpw.2)

/-- Remark 3.3(i): Every marked partition reconstructs as `Φ((p)₋₁, (p)₁) = p`. -/
theorem phi_dropMinBlock_minBlock (p : MarkedPartition) :
    phi (dropMinBlock p) (minBlock p) = p := by
  cases h : toHorizontalBlocks p with
  | nil =>
    have hp : p = ∅ := toHorizontalBlocks_eq_nil_iff.mp h
    subst hp; simp
  | cons b bs =>
    apply markedPartitionBlocksEquiv.injective
    refine MarkedPartitionBlockData.ext ?_ ?_
    · change toHorizontalBlocks (phi (dropMinBlock p) (minBlock p)) = toHorizontalBlocks p
      rw [toHorizontalBlocks_phi, toHorizontalBlocks_dropMinBlock, toHorizontalBlocks_minBlock, h]
      have hne : b :: bs ≠ [] := List.cons_ne_nil b bs
      have hgl : (b :: bs).getLast? = some ((b :: bs).getLast hne) :=
        List.getLast?_eq_some_getLast hne
      rw [hgl]
      have happ : (b :: bs).dropLast ++ [(b :: bs).getLast hne] = b :: bs :=
        List.dropLast_append_getLast hne
      have hch := chain_len_toHorizontalBlocks p
      rw [h, ← happ] at hch
      rw [mergeHorizontalBlocks_append_last _ _ hch, happ]
    · change (phi (dropMinBlock p) (minBlock p)).colMarks = p.colMarks
      rw [colMarks_phi, colMarks_dropMinBlock, colMarks_minBlock, minColMarks_def]
      ext j
      simp only [Finset.mem_union, Finset.mem_filter]
      refine ⟨?_, ?_⟩
      · rintro (h1 | h2)
        · exact h1.1
        · exact h2.1
      · intro hj
        rcases lt_or_ge j (smPart p) with hlt | hge
        · exact Or.inr ⟨hj, hlt⟩
        · exact Or.inl ⟨hj, hge⟩

private lemma mpWordBlocksAux_append_last (C₁ C₂ : Finset ℕ) (lastB : HorizontalBlock)
    (hC₂_lt : ∀ x ∈ C₂, x < lastB.len) :
    ∀ (bs : List HorizontalBlock),
      (∀ b ∈ bs, lastB.len < b.len) →
      (∀ x ∈ C₁, lastB.len ≤ x) →
      mpWordBlocksAux (C₁ ∪ C₂) (bs ++ [lastB]) =
        mpWordBlocksAux C₁ bs ++
          [(⟨lastB.rowMarks.card, lastB.card_rowMarks_pos⟩,
            (C₂.filter fun j ↦ j < lastB.len).card - 1)]
  | [], _, hC₁ => by
    simp only [List.nil_append, mpWordBlocksAux_cons, mpWordBlocksAux_nil,
      blocksTopWidth_nil, List.cons.injEq, and_true]
    have hfilt0 : ((C₁ ∪ C₂).filter fun j ↦ 0 ≤ j ∧ j < lastB.len) =
        C₂.filter fun j ↦ j < lastB.len := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_union, Nat.zero_le, true_and]
      refine ⟨?_, fun ⟨hj₂, hlt⟩ ↦ ⟨Or.inr hj₂, hlt⟩⟩
      rintro ⟨hj₁ | hj₂, hlt⟩
      · exact absurd (hC₁ j hj₁) (not_le_of_gt hlt)
      · exact ⟨hj₂, hlt⟩
    have hcard0 : ((C₁ ∪ C₂).filter fun j ↦ 0 ≤ j ∧ j < lastB.len).card =
        (C₂.filter fun j ↦ j < lastB.len).card := congrArg Finset.card hfilt0
    exact Prod.ext rfl (congrArg (· - 1) hcard0)
  | b :: bs, hgt, hC₁ => by
    rw [List.cons_append, mpWordBlocksAux_cons, mpWordBlocksAux_cons,
      mpWordBlocksAux_append_last C₁ C₂ lastB hC₂_lt bs
        (fun x hx ↦ hgt x (List.mem_cons_of_mem _ hx)) hC₁]
    congr 2
    have hfilt : (C₁ ∪ C₂).filter (fun j ↦ blocksTopWidth (bs ++ [lastB]) ≤ j ∧ j < b.len) =
        C₁.filter (fun j ↦ blocksTopWidth bs ≤ j ∧ j < b.len) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_union]
      cases bs with
      | nil =>
        simp only [List.nil_append, blocksTopWidth_cons, blocksTopWidth_nil, Nat.zero_le, true_and]
        refine ⟨?_, ?_⟩
        · rintro ⟨hj₁ | hj₂, h1, h2⟩
          · exact ⟨hj₁, h2⟩
          · exact absurd (hC₂_lt j hj₂) (not_lt_of_ge h1)
        · rintro ⟨hj₁, hlt⟩
          exact ⟨Or.inl hj₁, hC₁ j hj₁, hlt⟩
      | cons b₂ bs' =>
        simp only [List.cons_append, blocksTopWidth_cons]
        refine ⟨?_, ?_⟩
        · rintro ⟨hj₁ | hj₂, h1, h2⟩
          · exact ⟨hj₁, h1, h2⟩
          · have hlast_lt : lastB.len < b₂.len :=
              hgt b₂ (List.mem_cons_of_mem b List.mem_cons_self)
            have hj_lt : j < lastB.len := hC₂_lt j hj₂
            exact absurd (lt_trans hj_lt hlast_lt) (not_lt_of_ge h1)
        · rintro ⟨hj₁, h1, h2⟩
          exact ⟨Or.inl hj₁, h1, h2⟩
    rw [hfilt]

lemma mpType_dropMinBlock_minBlock {p : MarkedPartition} (hp : p ≠ ∅) :
    mpType p =
      szSnoc (mpType (dropMinBlock p))
        (mpWordBlocks (minBlock p)).head!.1.val
        (mpWordBlocks (minBlock p)).head!.2 := by
  cases h : toHorizontalBlocks p with
  | nil => exact absurd (toHorizontalBlocks_eq_nil_iff.mp h) hp
  | cons b bs =>
    have hne : b :: bs ≠ [] := List.cons_ne_nil b bs
    let lastB := (b :: bs).getLast hne
    have happ : (b :: bs).dropLast ++ [lastB] = b :: bs := List.dropLast_append_getLast hne
    have hch := chain_len_toHorizontalBlocks p
    rw [h, ← happ, isChain_len_iff_pairwise, List.pairwise_append] at hch
    have hC_split : p.colMarks.filter (smPart p ≤ ·) ∪ minColMarks p = p.colMarks := by
      ext j
      simp only [Finset.mem_union, Finset.mem_filter, minColMarks_def]
      refine ⟨?_, ?_⟩
      · rintro (h1 | h2)
        · exact h1.1
        · exact h2.1
      · intro hj
        rcases lt_or_ge j (smPart p) with hlt | hge
        · exact Or.inr ⟨hj, hlt⟩
        · exact Or.inl ⟨hj, hge⟩
    have hgl : (b :: bs).getLast? = some lastB := List.getLast?_eq_some_getLast hne
    have hsm : smPart p = lastB.len := by rw [smPart_def, h, hgl]
    have hC₂_lt : ∀ x ∈ minColMarks p, x < lastB.len := fun x hx ↦ by
      rw [minColMarks_def, hsm] at hx; exact (Finset.mem_filter.mp hx).2
    have hC₁_ge : ∀ x ∈ p.colMarks.filter (smPart p ≤ ·), lastB.len ≤ x := fun x hx ↦ by
      rw [hsm] at hx; exact (Finset.mem_filter.mp hx).2
    let lastBlockWord : ℕ+ × ℕ :=
      ((⟨lastB.rowMarks.card, lastB.card_rowMarks_pos⟩ : ℕ+),
        ((minColMarks p).filter fun j ↦ j < lastB.len).card - 1)
    have hmin_wb : mpWordBlocks (minBlock p) = [lastBlockWord] := by
      rw [mpWordBlocks_def, toHorizontalBlocks_minBlock, h, hgl,
        colMarks_minBlock, mpWordBlocksAux_cons, mpWordBlocksAux_nil, blocksTopWidth_nil]
      refine List.cons.injEq _ _ _ _ |>.mpr ⟨Prod.ext rfl ?_, rfl⟩
      exact congrArg (fun S : Finset ℕ ↦ S.card - 1) (by ext j; simp)
    have hwb_eq : mpWordBlocks p =
        mpWordBlocks (dropMinBlock p) ++ mpWordBlocks (minBlock p) := by
      rw [mpWordBlocks_def, mpWordBlocks_def, toHorizontalBlocks_dropMinBlock,
        colMarks_dropMinBlock, h, hmin_wb]
      conv_lhs => rw [← hC_split, ← happ]
      exact mpWordBlocksAux_append_last (p.colMarks.filter (smPart p ≤ ·)) (minColMarks p)
        lastB hC₂_lt (b :: bs).dropLast (fun b' hb' ↦ hch.2.2 b' hb' lastB List.mem_cons_self)
        hC₁_ge
    rw [mpType_def, hwb_eq, szWordOfBlocks_append, ← mpType_def, hmin_wb]
    change mpType (dropMinBlock p) * szWordOfBlocks [lastBlockWord] =
      szSnoc (mpType (dropMinBlock p)) lastBlockWord.1.val lastBlockWord.2
    rw [szWordOfBlocks_cons lastBlockWord.1 lastBlockWord.2 [], szWordOfBlocks_nil, mul_one,
      szSnoc_def, mul_assoc]

/-- Remark 3.3(ii): If `W = W' u_j u_0^n` is the unique right-block decomposition of `mpType p`
(`p ≠ ∅`), then `(p)₋₁` has word type `W'` and `(p)₁` has word type `u_j u_0^n`. -/
theorem mpType_dropMinBlock {p : MarkedPartition} (hp : p ≠ ∅) :
    mpType (dropMinBlock p) = admissibleInit (mpType p) := by
  have h1 := mpType_dropMinBlock_minBlock hp
  have hmin_wb : (mpWordBlocks (minBlock p)).length = 1 := by
    rw [mpWordBlocks_def, length_mpWordBlocksAux, toHorizontalBlocks_minBlock]
    cases h : toHorizontalBlocks p with
    | nil => exact absurd (toHorizontalBlocks_eq_nil_iff.mp h) hp
    | cons b bs =>
      rw [List.getLast?_eq_some_getLast (List.cons_ne_nil b bs)]; rfl
  obtain ⟨kz, hkz⟩ := List.length_eq_one_iff.mp hmin_wb
  have hhead : (mpWordBlocks (minBlock p)).head! = kz := by rw [hkz]; rfl
  rw [hhead] at h1
  have hne : mpType p ≠ 1 := fun h0 ↦ hp (mpType_eq_one_iff.mp h0)
  have h2 := eq_szSnoc_admissibleInit (isAdmissibleSZWord_mpType p) hne
  have hsz := szSnoc_inj kz.1.pos (admissibleLastPos_pos (isAdmissibleSZWord_mpType p) hne)
    (h1.symm.trans h2)
  exact hsz.1

theorem mpType_minBlock {p : MarkedPartition} (hp : p ≠ ∅) :
    mpType (minBlock p) =
      szLetter (admissibleLastPos (mpType p)) *
        szLetter 0 ^ (admissibleTrailingZeros (mpType p)) := by
  have h1 := mpType_dropMinBlock_minBlock hp
  have hmin_wb : (mpWordBlocks (minBlock p)).length = 1 := by
    rw [mpWordBlocks_def, length_mpWordBlocksAux, toHorizontalBlocks_minBlock]
    cases h : toHorizontalBlocks p with
    | nil => exact absurd (toHorizontalBlocks_eq_nil_iff.mp h) hp
    | cons b bs => rw [List.getLast?_eq_some_getLast (List.cons_ne_nil b bs)]; rfl
  obtain ⟨kz, hkz⟩ := List.length_eq_one_iff.mp hmin_wb
  have hhead : (mpWordBlocks (minBlock p)).head! = kz := by rw [hkz]; rfl
  rw [hhead] at h1
  have hne : mpType p ≠ 1 := fun h0 ↦ hp (mpType_eq_one_iff.mp h0)
  have h2 := eq_szSnoc_admissibleInit (isAdmissibleSZWord_mpType p) hne
  have hsz := szSnoc_inj kz.1.pos (admissibleLastPos_pos (isAdmissibleSZWord_mpType p) hne)
    (h1.symm.trans h2)
  rw [mpType_def, hkz, szWordOfBlocks_cons]
  simp only [hsz.2.1, hsz.2.2, szWordOfBlocks_nil, mul_one]

theorem smPart_eraseColMarks (p : MarkedPartition) (S : Finset ℕ)
    (hcor : ∀ b ∈ toHorizontalBlocks p, b.len - 1 ∈ p.colMarks \ S) :
    smPart (eraseColMarks p S hcor) = smPart p := by
  simp [smPart_def]

theorem dropMinBlock_eraseColMarks (p : MarkedPartition) (S : Finset ℕ)
    (hcor : ∀ b ∈ toHorizontalBlocks p, b.len - 1 ∈ p.colMarks \ S)
    (hS : ∀ j ∈ S, j < smPart p) :
    dropMinBlock (eraseColMarks p S hcor) = dropMinBlock p := by
  cases h : toHorizontalBlocks p with
  | nil =>
    have hp : p = ∅ := toHorizontalBlocks_eq_nil_iff.mp h
    subst hp
    have hpe : eraseColMarks ∅ S hcor = ∅ := by
      rw [← toHorizontalBlocks_eq_nil_iff, toHorizontalBlocks_eraseColMarks,
        toHorizontalBlocks_empty]
    rw [hpe]
  | cons b bs =>
    apply markedPartitionBlocksEquiv.injective
    refine MarkedPartitionBlockData.ext ?_ ?_
    · change toHorizontalBlocks (dropMinBlock (eraseColMarks p S hcor)) =
        toHorizontalBlocks (dropMinBlock p)
      rw [toHorizontalBlocks_dropMinBlock, toHorizontalBlocks_dropMinBlock,
        toHorizontalBlocks_eraseColMarks]
    · change (dropMinBlock (eraseColMarks p S hcor)).colMarks = (dropMinBlock p).colMarks
      rw [colMarks_dropMinBlock, colMarks_dropMinBlock, colMarks_eraseColMarks,
        smPart_eraseColMarks]
      ext j
      simp only [Finset.mem_filter, Finset.mem_sdiff]
      exact ⟨fun ⟨⟨hj, _⟩, hge⟩ ↦ ⟨hj, hge⟩,
        fun ⟨hj, hge⟩ ↦ ⟨⟨hj, fun hjs ↦ absurd (hS j hjs) (not_lt_of_ge hge)⟩, hge⟩⟩

end Papers.arxiv_2409_16966
